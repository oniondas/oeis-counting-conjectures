import Mathlib

/-!
# A334386: equilateral triangles in a tetrahedral grid touching all four faces

The tetrahedral grid with `n` points per side is `P n = {x ∈ ℕ⁴ : x₀ + x₁ + x₂ + x₃ = n - 1}`
(barycentric coordinates, the regular tetrahedron realised as the standard simplex in `ℝ⁴`,
so Euclidean distance in `ℝ⁴` is the distance in the tetrahedron). `a n` counts the 3-element
subsets of `P n` forming an equilateral triangle that meets each face `{xᵢ = 0}`.

Conjecture (P. Kagey, 2020): `a n ≡ 4 (n - 1) (mod 12)` for `n ≥ 1`.

Proof: the half-turns `(01)(23)`, `(02)(13)`, `(03)(12)` act on the triangles without fixed
points (a fixed triangle would give `2X² = 3(Y² + Z²)` with `(Y, Z) ≠ 0`), so `4 ∣ a n`;
the rotation `(012)` fixes exactly `n - 1` triangles, so `a n ≡ n - 1 (mod 3)`.
-/

namespace A334386

open Finset

abbrev Pt := Fin 4 → ℕ

/-- Grid points. -/
def pts (n : ℕ) : Finset Pt :=
  (Fintype.piFinset fun _ => range n).filter fun x => x 0 + x 1 + x 2 + x 3 = n - 1

/-- Squared Euclidean distance. -/
def d2 (x y : Pt) : ℤ :=
  ((x 0 : ℤ) - y 0) ^ 2 + ((x 1 : ℤ) - y 1) ^ 2 + ((x 2 : ℤ) - y 2) ^ 2 + ((x 3 : ℤ) - y 3) ^ 2

/-- Equilateral and touching all four faces. -/
def Good (T : Finset Pt) : Prop :=
  (∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, ∀ w ∈ T, x ≠ y → z ≠ w → d2 x y = d2 z w) ∧
    ∀ i, ∃ x ∈ T, x i = 0

instance : DecidablePred Good := fun _ => by unfold Good; infer_instance

/-- The triangles counted by A334386. -/
def tri (n : ℕ) : Finset (Finset Pt) := ((pts n).powersetCard 3).filter Good

/-- `a n` = A334386(n). -/
def a (n : ℕ) : ℕ := (tri n).card

lemma mem_pts {n : ℕ} {x : Pt} :
    x ∈ pts n ↔ (∀ i, x i < n) ∧ x 0 + x 1 + x 2 + x 3 = n - 1 := by
  simp [pts, Fintype.mem_piFinset]

lemma mem_tri {n : ℕ} {T : Finset Pt} :
    T ∈ tri n ↔ T ⊆ pts n ∧ T.card = 3 ∧ Good T := by
  simp [tri, mem_powersetCard, and_assoc]

/-! ### Coordinate permutations -/

/-- A coordinate map induced by a permutation `π` of `Fin 4` (`φ x i = x (π i)`). -/
structure IsPerm (φ : Pt → Pt) : Prop where
  inj : Function.Injective φ
  sum : ∀ x, φ x 0 + φ x 1 + φ x 2 + φ x 3 = x 0 + x 1 + x 2 + x 3
  dist : ∀ x y, d2 (φ x) (φ y) = d2 x y
  face : ∀ i, ∃ j, ∀ x, φ x i = x j

lemma image_mem_tri {φ : Pt → Pt} (hφ : IsPerm φ) {n : ℕ} {T : Finset Pt} (hT : T ∈ tri n) :
    T.image φ ∈ tri n := by
  rw [mem_tri] at hT ⊢
  obtain ⟨hsub, hcard, heq, hface⟩ := hT
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    have hx' := mem_pts.mp (hsub hx)
    refine mem_pts.mpr ⟨fun i => ?_, by rw [hφ.sum]; exact hx'.2⟩
    obtain ⟨j, hj⟩ := hφ.face i
    rw [hj]; exact hx'.1 j
  · rw [card_image_of_injective _ hφ.inj, hcard]
  · intro x' hx' y' hy' z' hz' w' hw' hxy hzw
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hx'
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hy'
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hz'
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hw'
    rw [hφ.dist, hφ.dist]
    exact heq x hx y hy z hz w hw (fun h => hxy (h ▸ rfl)) (fun h => hzw (h ▸ rfl))
  · intro i
    obtain ⟨j, hj⟩ := hφ.face i
    obtain ⟨x, hx, h0⟩ := hface j
    exact ⟨φ x, mem_image_of_mem _ hx, by rw [hj]; exact h0⟩

/-- The half-turn `(01)(23)`. -/
def h1 (x : Pt) : Pt := ![x 1, x 0, x 3, x 2]
/-- The half-turn `(02)(13)`. -/
def h2 (x : Pt) : Pt := ![x 2, x 3, x 0, x 1]
/-- The half-turn `(03)(12)`. -/
def h3 (x : Pt) : Pt := ![x 3, x 2, x 1, x 0]
/-- The rotation `(012)`. -/
def rot (x : Pt) : Pt := ![x 2, x 0, x 1, x 3]
/-- The transposition `(12)` (conjugates `h1` to `h2`). -/
def c2 (x : Pt) : Pt := ![x 0, x 2, x 1, x 3]
/-- The transposition `(13)` (conjugates `h1` to `h3`). -/
def c3 (x : Pt) : Pt := ![x 0, x 3, x 2, x 1]

@[simp] lemma h1_0 (x : Pt) : h1 x 0 = x 1 := rfl
@[simp] lemma h1_1 (x : Pt) : h1 x 1 = x 0 := rfl
@[simp] lemma h1_2 (x : Pt) : h1 x 2 = x 3 := rfl
@[simp] lemma h1_3 (x : Pt) : h1 x 3 = x 2 := rfl
@[simp] lemma h2_0 (x : Pt) : h2 x 0 = x 2 := rfl
@[simp] lemma h2_1 (x : Pt) : h2 x 1 = x 3 := rfl
@[simp] lemma h2_2 (x : Pt) : h2 x 2 = x 0 := rfl
@[simp] lemma h2_3 (x : Pt) : h2 x 3 = x 1 := rfl
@[simp] lemma h3_0 (x : Pt) : h3 x 0 = x 3 := rfl
@[simp] lemma h3_1 (x : Pt) : h3 x 1 = x 2 := rfl
@[simp] lemma h3_2 (x : Pt) : h3 x 2 = x 1 := rfl
@[simp] lemma h3_3 (x : Pt) : h3 x 3 = x 0 := rfl
@[simp] lemma rot_0 (x : Pt) : rot x 0 = x 2 := rfl
@[simp] lemma rot_1 (x : Pt) : rot x 1 = x 0 := rfl
@[simp] lemma rot_2 (x : Pt) : rot x 2 = x 1 := rfl
@[simp] lemma rot_3 (x : Pt) : rot x 3 = x 3 := rfl
@[simp] lemma c2_0 (x : Pt) : c2 x 0 = x 0 := rfl
@[simp] lemma c2_1 (x : Pt) : c2 x 1 = x 2 := rfl
@[simp] lemma c2_2 (x : Pt) : c2 x 2 = x 1 := rfl
@[simp] lemma c2_3 (x : Pt) : c2 x 3 = x 3 := rfl
@[simp] lemma c3_0 (x : Pt) : c3 x 0 = x 0 := rfl
@[simp] lemma c3_1 (x : Pt) : c3 x 1 = x 3 := rfl
@[simp] lemma c3_2 (x : Pt) : c3 x 2 = x 2 := rfl
@[simp] lemma c3_3 (x : Pt) : c3 x 3 = x 1 := rfl

lemma pt_ext {x y : Pt} (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2) (h3 : x 3 = y 3) :
    x = y := by
  funext i; fin_cases i <;> assumption

/-- Generic constructor for `IsPerm` from the four images of the coordinates. -/
lemma isPerm_of (φ : Pt → Pt) (ψ : Pt → Pt) (hψ : ∀ x, ψ (φ x) = x)
    (hsum : ∀ x, φ x 0 + φ x 1 + φ x 2 + φ x 3 = x 0 + x 1 + x 2 + x 3)
    (hdist : ∀ x y, d2 (φ x) (φ y) = d2 x y) (hface : ∀ i, ∃ j, ∀ x, φ x i = x j) :
    IsPerm φ :=
  ⟨fun x y h => by rw [← hψ x, ← hψ y, h], hsum, hdist, hface⟩

lemma isPerm_h1 : IsPerm h1 :=
  isPerm_of h1 h1 (fun x => pt_ext rfl rfl rfl rfl) (fun x => by simp [h1]; ring)
    (fun x y => by simp [h1, d2]; ring)
    (fun i => by fin_cases i <;> [exact ⟨1, fun _ => rfl⟩; exact ⟨0, fun _ => rfl⟩;
      exact ⟨3, fun _ => rfl⟩; exact ⟨2, fun _ => rfl⟩])

lemma isPerm_c2 : IsPerm c2 :=
  isPerm_of c2 c2 (fun x => pt_ext rfl rfl rfl rfl) (fun x => by simp [c2]; ring)
    (fun x y => by simp [c2, d2]; ring)
    (fun i => by fin_cases i <;> [exact ⟨0, fun _ => rfl⟩; exact ⟨2, fun _ => rfl⟩;
      exact ⟨1, fun _ => rfl⟩; exact ⟨3, fun _ => rfl⟩])

lemma isPerm_c3 : IsPerm c3 :=
  isPerm_of c3 c3 (fun x => pt_ext rfl rfl rfl rfl) (fun x => by simp [c3]; ring)
    (fun x y => by simp [c3, d2]; ring)
    (fun i => by fin_cases i <;> [exact ⟨0, fun _ => rfl⟩; exact ⟨3, fun _ => rfl⟩;
      exact ⟨2, fun _ => rfl⟩; exact ⟨1, fun _ => rfl⟩])

lemma rot3 (x : Pt) : rot (rot (rot x)) = x := pt_ext rfl rfl rfl rfl

lemma isPerm_rot : IsPerm rot :=
  isPerm_of rot (fun x => rot (rot x)) rot3 (fun x => by simp [rot]; ring)
    (fun x y => by simp [rot, d2]; ring)
    (fun i => by fin_cases i <;> [exact ⟨2, fun _ => rfl⟩; exact ⟨0, fun _ => rfl⟩;
      exact ⟨1, fun _ => rfl⟩; exact ⟨3, fun _ => rfl⟩])

/-! ### Two counting lemmas -/

/-- Two commuting involutions such that `f`, `g`, `f ∘ g` have no fixed points in `S`:
then `4 ∣ |S|`. -/
lemma four_dvd_card {β : Type*} [DecidableEq β] (f g : β → β)
    (hff : ∀ x, f (f x) = x) (hgg : ∀ x, g (g x) = x) (hfg : ∀ x, f (g x) = g (f x)) :
    ∀ S : Finset β, (∀ x ∈ S, f x ∈ S) → (∀ x ∈ S, g x ∈ S) →
      (∀ x ∈ S, f x ≠ x) → (∀ x ∈ S, g x ≠ x) → (∀ x ∈ S, f (g x) ≠ x) → 4 ∣ S.card := by
  intro S
  induction S using Finset.strongInduction with
  | H S ih =>
    intro hf hg nf ng nfg
    rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp
    set O : Finset β := {x, f x, g x, f (g x)} with hO
    have hOS : O ⊆ S := by
      intro y hy
      simp only [hO, mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl | rfl | rfl
      · exact hx
      · exact hf _ hx
      · exact hg _ hx
      · exact hf _ (hg _ hx)
    have hgx := hg _ hx
    have hOc : O.card = 4 := by
      have a1 : x ≠ f x := (nf x hx).symm
      have a2 : x ≠ g x := (ng x hx).symm
      have a3 : x ≠ f (g x) := (nfg x hx).symm
      have a4 : f x ≠ g x := fun h => nfg x hx (by rw [← h, hff])
      have a5 : f x ≠ f (g x) := fun h => a2 (by have := congrArg f h; rwa [hff, hff] at this)
      have a6 : g x ≠ f (g x) := fun h => nf (g x) hgx h.symm
      rw [hO, card_insert_of_notMem, card_insert_of_notMem, card_pair a6]
      · simp [a4, a5]
      · simp [a1, a2, a3]
    have hclosed : ∀ y, y ∈ O ↔ f y ∈ O := by
      intro y
      simp only [hO, mem_insert, mem_singleton]
      constructor
      · rintro (rfl | rfl | rfl | rfl)
        · simp
        · simp [hff]
        · simp
        · simp [hff]
      · rintro (h | h | h | h)
        · right; left; rw [← h, hff]
        · left; rw [← hff y, h, hff]
        · right; right; right; rw [← h, hff]
        · right; right; left; rw [← hff y, h, hff]
    have hclosedg : ∀ y, y ∈ O ↔ g y ∈ O := by
      intro y
      simp only [hO, mem_insert, mem_singleton]
      constructor
      · rintro (rfl | rfl | rfl | rfl)
        · simp
        · simp [hfg]
        · simp [hgg]
        · simp [hfg, hgg]
      · rintro (h | h | h | h)
        · right; right; left; rw [← h, hgg]
        · right; right; right; rw [← hgg y, h, hfg]
        · left; rw [← hgg y, h, hgg]
        · right; left; rw [← hgg y, h, hfg, hgg]
    have hlt : S \ O ⊂ S := by
      refine ⟨sdiff_subset, fun h => ?_⟩
      have := h hx
      simp [hO] at this
    have h4 := ih (S \ O) hlt
      (fun y hy => by
        rw [mem_sdiff] at hy ⊢; exact ⟨hf _ hy.1, fun h => hy.2 ((hclosed y).mpr h)⟩)
      (fun y hy => by
        rw [mem_sdiff] at hy ⊢; exact ⟨hg _ hy.1, fun h => hy.2 ((hclosedg y).mpr h)⟩)
      (fun y hy => nf y (mem_sdiff.mp hy).1) (fun y hy => ng y (mem_sdiff.mp hy).1)
      (fun y hy => nfg y (mem_sdiff.mp hy).1)
    rw [card_sdiff_of_subset hOS, hOc] at h4
    have : 4 ≤ S.card := hOc ▸ card_le_card hOS
    omega

/-- A map of order dividing 3: `|S| ≡ |fixed points| (mod 3)`. -/
lemma card_mod_three {β : Type*} [DecidableEq β] (r : β → β) (hr : ∀ x, r (r (r x)) = x) :
    ∀ S : Finset β, (∀ x ∈ S, r x ∈ S) →
      S.card % 3 = (S.filter fun x => r x = x).card % 3 := by
  intro S
  induction S using Finset.strongInduction with
  | H S ih =>
    intro hS
    by_cases hall : ∀ x ∈ S, r x = x
    · rw [filter_true_of_mem hall]
    push Not at hall
    obtain ⟨x, hx, hrx⟩ := hall
    have h2 : r (r x) ≠ x := fun h => hrx (by have := congrArg r h; rw [hr] at this; exact this.symm)
    have h3 : r (r x) ≠ r x := fun h => h2 (by
      have := congrArg r h; rw [hr] at this; exact this.symm)
    set O : Finset β := {x, r x, r (r x)} with hO
    have hOS : O ⊆ S := by
      intro y hy
      simp only [hO, mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl | rfl
      · exact hx
      · exact hS _ hx
      · exact hS _ (hS _ hx)
    have hOc : O.card = 3 := by
      rw [hO, card_insert_of_notMem, card_pair h3.symm]
      simp [Ne.symm hrx, Ne.symm h2]
    have hclosed : ∀ y, r y ∈ O → y ∈ O := by
      intro y
      simp only [hO, mem_insert, mem_singleton]
      rintro (h | h | h)
      · right; right; rw [← hr y, h]
      · left; rw [← hr y, h, hr]
      · right; left; rw [← hr y, h, hr]
    have hfix : ∀ y ∈ O, r y ≠ y := by
      intro y
      simp only [hO, mem_insert, mem_singleton]
      rintro (rfl | rfl | rfl)
      · exact hrx
      · exact h3
      · rw [hr]; exact Ne.symm h2
    have hlt : S \ O ⊂ S := by
      refine ⟨sdiff_subset, fun h => ?_⟩
      have := h hx
      simp [hO] at this
    have key := ih (S \ O) hlt (fun y hy => by
      rw [mem_sdiff] at hy ⊢
      exact ⟨hS _ hy.1, fun h => hy.2 (hclosed y h)⟩)
    have hf : (S \ O).filter (fun y => r y = y) = S.filter (fun y => r y = y) := by
      ext y
      simp only [mem_filter, mem_sdiff]
      constructor
      · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨h1, fun hy => hfix y hy h2⟩, h2⟩
    rw [hf, card_sdiff_of_subset hOS, hOc] at key
    have : 3 ≤ S.card := hOc ▸ card_le_card hOS
    omega

/-! ### Basic facts about `d2` -/

lemma d2_comm (x y : Pt) : d2 x y = d2 y x := by unfold d2; ring

lemma eq_of_d2_eq_zero {x y : Pt} (h : d2 x y = 0) : x = y := by
  unfold d2 at h
  have a0 := sq_nonneg ((x 0 : ℤ) - y 0)
  have a1 := sq_nonneg ((x 1 : ℤ) - y 1)
  have a2 := sq_nonneg ((x 2 : ℤ) - y 2)
  have a3 := sq_nonneg ((x 3 : ℤ) - y 3)
  have h0 : ((x 0 : ℤ) - y 0) ^ 2 = 0 := by linarith
  have h1 : ((x 1 : ℤ) - y 1) ^ 2 = 0 := by linarith
  have h2 : ((x 2 : ℤ) - y 2) ^ 2 = 0 := by linarith
  have h3 : ((x 3 : ℤ) - y 3) ^ 2 = 0 := by linarith
  simp only [pow_eq_zero_iff, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, sub_eq_zero,
    Nat.cast_inj] at h0 h1 h2 h3
  exact pt_ext h0 h1 h2 h3

/-- Three pairwise distinct points with equal mutual distances. -/
lemma equi_three {p q r : Pt} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (heq : ∀ x ∈ ({p, q, r} : Finset Pt), ∀ y ∈ ({p, q, r} : Finset Pt),
      ∀ z ∈ ({p, q, r} : Finset Pt), ∀ w ∈ ({p, q, r} : Finset Pt),
      x ≠ y → z ≠ w → d2 x y = d2 z w) :
    d2 p q = d2 q r ∧ d2 p q = d2 p r :=
  ⟨heq p (by simp) q (by simp) q (by simp) r (by simp) hpq hqr,
   heq p (by simp) q (by simp) p (by simp) r (by simp) hpq hpr⟩

lemma equi_of_three {p q r : Pt} (h1 : d2 p q = d2 q r) (h2 : d2 p q = d2 p r) :
    ∀ x ∈ ({p, q, r} : Finset Pt), ∀ y ∈ ({p, q, r} : Finset Pt),
      ∀ z ∈ ({p, q, r} : Finset Pt), ∀ w ∈ ({p, q, r} : Finset Pt),
      x ≠ y → z ≠ w → d2 x y = d2 z w := by
  have key : ∀ x ∈ ({p, q, r} : Finset Pt), ∀ y ∈ ({p, q, r} : Finset Pt), x ≠ y →
      d2 x y = d2 p q := by
    intro x hx y hy hxy
    simp only [mem_insert, mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      first | exact absurd rfl hxy | skip
    all_goals first | rfl | (rw [d2_comm]; done) | (rw [h1]; done) | (rw [h2]; done) |
      (rw [d2_comm, h1]; done) | (rw [d2_comm, h2]; done) | skip
    all_goals first | (rw [h1, d2_comm]) | (rw [h2, d2_comm])
  intro x hx y hy z hz w hw hxy hzw
  rw [key x hx y hy hxy, key z hz w hw hzw]

/-! ### Half-turns fix no equilateral triangle -/

/-- `2X² = 3(Y² + Z²)` has no solution with `(Y, Z) ≠ 0`. -/
lemma descent : ∀ (k : ℕ) (X Y Z : ℤ), X.natAbs = k → 2 * X ^ 2 = 3 * (Y ^ 2 + Z ^ 2) →
    Y = 0 ∧ Z = 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro X Y Z hk h
    by_cases hX : X = 0
    · subst hX
      constructor <;> nlinarith [sq_nonneg Y, sq_nonneg Z]
    have h3X : (3 : ℤ) ∣ X := by
      have hz : ((2 * X ^ 2 : ℤ) : ZMod 3) = ((3 * (Y ^ 2 + Z ^ 2) : ℤ) : ZMod 3) := by rw [h]
      push_cast at hz
      have : ((X : ℤ) : ZMod 3) = 0 := by
        have h3 : (3 : ZMod 3) = 0 := rfl
        rw [h3, zero_mul] at hz
        generalize ((X : ℤ) : ZMod 3) = t at hz ⊢
        revert t; decide
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd X 3).mp this
    obtain ⟨X', rfl⟩ := h3X
    have hYZ : Y ^ 2 + Z ^ 2 = 6 * X' ^ 2 := by nlinarith
    have hY3 : (3 : ℤ) ∣ Y ∧ (3 : ℤ) ∣ Z := by
      have hz : ((Y ^ 2 + Z ^ 2 : ℤ) : ZMod 3) = ((6 * X' ^ 2 : ℤ) : ZMod 3) := by rw [hYZ]
      push_cast at hz
      have h6 : (6 : ZMod 3) = 0 := rfl
      rw [h6, zero_mul] at hz
      have : ((Y : ℤ) : ZMod 3) = 0 ∧ ((Z : ℤ) : ZMod 3) = 0 := by
        generalize ((Y : ℤ) : ZMod 3) = s at hz ⊢
        generalize ((Z : ℤ) : ZMod 3) = t at hz ⊢
        revert s t; decide
      exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd Y 3).mp this.1,
        (ZMod.intCast_zmod_eq_zero_iff_dvd Z 3).mp this.2⟩
    obtain ⟨⟨Y', rfl⟩, ⟨Z', rfl⟩⟩ := hY3
    have hX' : X' ≠ 0 := by rintro rfl; simp at hX
    have hlt : X'.natAbs < k := by
      rw [← hk, Int.natAbs_mul]; have := Int.natAbs_pos.mpr hX'; simp; omega
    have := ih _ hlt X' Y' Z' rfl (by nlinarith)
    exact ⟨by rw [this.1]; ring, by rw [this.2]; ring⟩

lemma h1h1 (x : Pt) : h1 (h1 x) = x := pt_ext rfl rfl rfl rfl

/-- Core computation: a point `u` fixed by `h1`, a point `v ≠ u` with the same coordinate sum,
and `|uv| = |v h1(v)|` is impossible. -/
lemma core {u v : Pt} (hu : h1 u = u) (huv : u ≠ v)
    (hs : u 0 + u 1 + u 2 + u 3 = v 0 + v 1 + v 2 + v 3) (hd : d2 u v = d2 v (h1 v)) : False := by
  have hu1 : u 1 = u 0 := by have := congrFun hu 0; simpa using this
  have hu3 : u 3 = u 2 := by have := congrFun hu 2; simpa using this
  have hs' : (2 * u 0 + 2 * u 2 : ℤ) = v 0 + v 1 + v 2 + v 3 := by
    have : ((u 0 + u 1 + u 2 + u 3 : ℕ) : ℤ) = ((v 0 + v 1 + v 2 + v 3 : ℕ) : ℤ) := by rw [hs]
    push_cast at this; rw [hu1, hu3] at this; linarith
  unfold d2 at hd
  simp only [h1_0, h1_1, h1_2, h1_3] at hd
  rw [hu1, hu3] at hd
  have key : 2 * (2 * (u 0 : ℤ) - v 0 - v 1) ^ 2 =
      3 * (((v 0 : ℤ) - v 1) ^ 2 + ((v 2 : ℤ) - v 3) ^ 2) := by
    linear_combination 2 * hd - (2 * (u 2 : ℤ) + ((v 0 : ℤ) + v 1 + v 2 + v 3 - 2 * u 0)
      - 2 * ((v 2 : ℤ) + v 3)) * hs'
  obtain ⟨hY, hZ⟩ := descent _ _ _ _ rfl key
  have e1 : (v 0 : ℤ) = v 1 := by linarith
  have e2 : (v 2 : ℤ) = v 3 := by linarith
  have : d2 u v = 0 := by
    unfold d2
    rw [hu1, hu3]
    rw [e1, e2] at hd ⊢; nlinarith
  exact huv (eq_of_d2_eq_zero this)

/-- Three distinct points on a line, parametrised so that the squared distances are
`c A²`, `c B²`, `c (A + B)²`, cannot be equidistant. -/
lemma line_aux {A B c D1 D2 D3 : ℤ} (hc : 0 < c) (h1 : D1 = c * A ^ 2) (h2 : D2 = c * B ^ 2)
    (h3 : D3 = c * (A + B) ^ 2) (e1 : D1 = D2) (e2 : D1 = D3) : A = 0 := by
  have hAB : A ^ 2 = B ^ 2 := by
    have : c * (A ^ 2 - B ^ 2) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · omega
    · linarith
  have hAB2 : B * (2 * A + B) = 0 := by
    have : c * (B * (2 * A + B)) = 0 := by linear_combination -h3 + h1 - e2
    rcases mul_eq_zero.mp this with h | h
    · omega
    · exact h
  rcases mul_eq_zero.mp hAB2 with h | h
  · rw [h] at hAB; exact pow_eq_zero_iff (two_ne_zero) |>.mp (by simpa using hAB)
  · have : B = -2 * A := by linarith
    rw [this] at hAB
    have : 3 * A ^ 2 = 0 := by linarith
    have : A ^ 2 = 0 := by linarith
    exact pow_eq_zero_iff two_ne_zero |>.mp this

lemma collinear_h1 {p q r : Pt} (hp : h1 p = p) (hq : h1 q = q) (hr : h1 r = r) (hpq : p ≠ q)
    (spq : p 0 + p 1 + p 2 + p 3 = q 0 + q 1 + q 2 + q 3)
    (sqr : q 0 + q 1 + q 2 + q 3 = r 0 + r 1 + r 2 + r 3)
    (e1 : d2 p q = d2 q r) (e2 : d2 p q = d2 p r) : False := by
  have p1 : p 1 = p 0 := by simpa using congrFun hp 0
  have p3 : p 3 = p 2 := by simpa using congrFun hp 2
  have q1 : q 1 = q 0 := by simpa using congrFun hq 0
  have q3 : q 3 = q 2 := by simpa using congrFun hq 2
  have r1 : r 1 = r 0 := by simpa using congrFun hr 0
  have r3 : r 3 = r 2 := by simpa using congrFun hr 2
  have ep : (p 2 : ℤ) - q 2 = -((p 0 : ℤ) - q 0) := by omega
  have eq' : (q 2 : ℤ) - r 2 = -((q 0 : ℤ) - r 0) := by omega
  have hA := line_aux (A := (p 0 : ℤ) - q 0) (B := (q 0 : ℤ) - r 0) (c := 4) (by norm_num)
    (D1 := d2 p q) (D2 := d2 q r) (D3 := d2 p r)
    (by unfold d2; rw [p1, p3, q1, q3]; have : (p 2 : ℤ) = q 2 - (p 0 - q 0) := by linarith
        rw [this]; ring)
    (by unfold d2; rw [q1, q3, r1, r3]; have : (q 2 : ℤ) = r 2 - (q 0 - r 0) := by linarith
        rw [this]; ring)
    (by unfold d2; rw [p1, p3, r1, r3]
        have : (p 2 : ℤ) = r 2 - (p 0 - r 0) := by linarith
        rw [this]; ring) e1 e2
  exact hpq (pt_ext (by omega) (by omega) (by omega) (by omega))

lemma sum_of_mem {n : ℕ} {T : Finset Pt} {x : Pt} (hT : T ∈ tri n) (hx : x ∈ T) :
    x 0 + x 1 + x 2 + x 3 = n - 1 :=
  (mem_pts.mp ((mem_tri.mp hT).1 hx)).2

lemma no_fix_h1 {n : ℕ} {T : Finset Pt} (hT : T ∈ tri n) (hfix : T.image h1 = T) : False := by
  have hT' := hT
  obtain ⟨hsub, hcard, heq, _⟩ := mem_tri.mp hT
  obtain ⟨p, q, r, hpq, hpr, hqr, rfl⟩ := card_eq_three.mp hcard
  have hm : ∀ x ∈ ({p, q, r} : Finset Pt), h1 x ∈ ({p, q, r} : Finset Pt) :=
    fun x hx => hfix ▸ mem_image_of_mem h1 hx
  have sp := sum_of_mem hT' (by simp : p ∈ ({p, q, r} : Finset Pt))
  have sq := sum_of_mem hT' (by simp : q ∈ ({p, q, r} : Finset Pt))
  have sr := sum_of_mem hT' (by simp : r ∈ ({p, q, r} : Finset Pt))
  have inj := isPerm_h1.inj
  obtain ⟨e1, e2⟩ := equi_three hpq hpr hqr heq
  have hp := hm p (by simp)
  have hq := hm q (by simp)
  have hr := hm r (by simp)
  simp only [mem_insert, mem_singleton] at hp hq hr
  rcases hp with hp | hp | hp
  · rcases hq with hq | hq | hq
    · exact hpq (inj (hq.trans hp.symm)).symm
    · rcases hr with hr | hr | hr
      · exact hpr (inj (hr.trans hp.symm)).symm
      · exact hqr (inj (hr.trans hq.symm)).symm
      · exact collinear_h1 hp hq hr hpq (by omega) (by omega) e1 e2
    · exact core hp hpq (by omega) (by rw [hq]; exact e1)
  · have hq' : h1 q = p := by rw [← hp, h1h1]
    rcases hr with hr | hr | hr
    · exact hqr (inj (hr.trans hq'.symm)).symm
    · exact hpr (inj (hr.trans hp.symm)).symm
    · exact core hr (Ne.symm hpr) (by omega) (by rw [hp, d2_comm r p]; exact e2.symm)
  · have hr' : h1 r = p := by rw [← hp, h1h1]
    rcases hq with hq | hq | hq
    · exact hqr (inj (hq.trans hr'.symm))
    · exact core hq (Ne.symm hpq) (by omega) (by rw [hp, d2_comm q p]; exact e2)
    · exact hpq (inj (hq.trans hp.symm)).symm

lemma h1c2 (x : Pt) : h1 (c2 x) = c2 (h2 x) := pt_ext rfl rfl rfl rfl
lemma h1c3 (x : Pt) : h1 (c3 x) = c3 (h3 x) := pt_ext rfl rfl rfl rfl

lemma no_fix_h2 {n : ℕ} {T : Finset Pt} (hT : T ∈ tri n) (hfix : T.image h2 = T) : False := by
  apply no_fix_h1 (image_mem_tri isPerm_c2 hT)
  rw [image_image]
  conv_lhs => rw [show h1 ∘ c2 = c2 ∘ h2 from funext h1c2]
  rw [← image_image, hfix]

lemma no_fix_h3 {n : ℕ} {T : Finset Pt} (hT : T ∈ tri n) (hfix : T.image h3 = T) : False := by
  apply no_fix_h1 (image_mem_tri isPerm_c3 hT)
  rw [image_image]
  conv_lhs => rw [show h1 ∘ c3 = c3 ∘ h3 from funext h1c3]
  rw [← image_image, hfix]

lemma isPerm_h2 : IsPerm h2 :=
  isPerm_of h2 h2 (fun x => pt_ext rfl rfl rfl rfl) (fun x => by simp; ring)
    (fun x y => by simp [d2]; ring)
    (fun i => by fin_cases i <;> [exact ⟨2, fun _ => rfl⟩; exact ⟨3, fun _ => rfl⟩;
      exact ⟨0, fun _ => rfl⟩; exact ⟨1, fun _ => rfl⟩])

theorem four_dvd (n : ℕ) : 4 ∣ a n := by
  have hh1 : ∀ x, h1 (h1 x) = x := h1h1
  have hh2 : ∀ x : Pt, h2 (h2 x) = x := fun x => pt_ext rfl rfl rfl rfl
  have h12 : ∀ x : Pt, h1 (h2 x) = h3 x := fun x => pt_ext rfl rfl rfl rfl
  have h21 : ∀ x : Pt, h2 (h1 x) = h3 x := fun x => pt_ext rfl rfl rfl rfl
  refine four_dvd_card (fun T : Finset Pt => T.image h1) (fun T => T.image h2)
    (fun T => by simp [image_image, Function.comp_def, hh1])
    (fun T => by simp [image_image, Function.comp_def, hh2])
    (fun T => by simp [image_image, Function.comp_def, h12, h21])
    (tri n) (fun T hT => image_mem_tri isPerm_h1 hT) (fun T hT => image_mem_tri isPerm_h2 hT)
    (fun T hT h => no_fix_h1 hT h) (fun T hT h => no_fix_h2 hT h) (fun T hT h => ?_)
  apply no_fix_h3 hT
  have e : T.image h3 = (T.image h2).image h1 := by
    rw [image_image]; simp [Function.comp_def, h12]
  rw [e, h]

/-! ### The rotation `(012)` fixes exactly `n - 1` triangles -/

/-- The orbit of `v` under the rotation. -/
def T3 (v : Pt) : Finset Pt := {v, rot v, rot (rot v)}

/-- `(k, m - k, 0, 0)`. -/
def Ta (m k : ℕ) : Pt := ![k, m - k, 0, 0]

@[simp] lemma Ta_0 (m k : ℕ) : Ta m k 0 = k := rfl
@[simp] lemma Ta_1 (m k : ℕ) : Ta m k 1 = m - k := rfl
@[simp] lemma Ta_2 (m k : ℕ) : Ta m k 2 = 0 := rfl
@[simp] lemma Ta_3 (m k : ℕ) : Ta m k 3 = 0 := rfl

lemma rot_inj : Function.Injective rot := isPerm_rot.inj

lemma image_rot_T3 (v : Pt) : (T3 v).image rot = T3 v := by
  ext x; simp only [T3, image_insert, image_singleton, mem_insert, mem_singleton, rot3]; tauto

lemma T3_eq_of_mem {p v : Pt} (hp : p ∈ T3 v) : T3 p = T3 v := by
  simp only [T3, mem_insert, mem_singleton] at hp
  rcases hp with rfl | rfl | rfl
  · rfl
  · ext x; simp only [T3, mem_insert, mem_singleton, rot3]; tauto
  · ext x; simp only [T3, mem_insert, mem_singleton, rot3]; tauto

lemma collinear_rot {p q r : Pt} (hp : rot p = p) (hq : rot q = q) (hr : rot r = r) (hpq : p ≠ q)
    (spq : p 0 + p 1 + p 2 + p 3 = q 0 + q 1 + q 2 + q 3)
    (sqr : q 0 + q 1 + q 2 + q 3 = r 0 + r 1 + r 2 + r 3)
    (e1 : d2 p q = d2 q r) (e2 : d2 p q = d2 p r) : False := by
  have p0 : p 2 = p 0 := by simpa using congrFun hp 0
  have p1 : p 0 = p 1 := by simpa using congrFun hp 1
  have q0 : q 2 = q 0 := by simpa using congrFun hq 0
  have q1 : q 0 = q 1 := by simpa using congrFun hq 1
  have r0 : r 2 = r 0 := by simpa using congrFun hr 0
  have r1 : r 0 = r 1 := by simpa using congrFun hr 1
  have hA := line_aux (A := (p 0 : ℤ) - q 0) (B := (q 0 : ℤ) - r 0) (c := 12) (by norm_num)
    (D1 := d2 p q) (D2 := d2 q r) (D3 := d2 p r)
    (by unfold d2; rw [p0, ← p1, q0, ← q1]
        have : (p 3 : ℤ) = q 3 - 3 * (p 0 - q 0) := by omega
        rw [this]; ring)
    (by unfold d2; rw [q0, ← q1, r0, ← r1]
        have : (q 3 : ℤ) = r 3 - 3 * (q 0 - r 0) := by omega
        rw [this]; ring)
    (by unfold d2; rw [p0, ← p1, r0, ← r1]
        have : (p 3 : ℤ) = r 3 - 3 * (p 0 - r 0) := by omega
        rw [this]; ring) e1 e2
  exact hpq (pt_ext (by omega) (by omega) (by omega) (by omega))

lemma fixed_eq {n : ℕ} {T : Finset Pt} (hT : T ∈ tri n) (hfix : T.image rot = T) :
    ∃ k < n - 1, T3 (Ta (n - 1) k) = T := by
  have hT' := hT
  obtain ⟨hsub, hcard, heq, hface⟩ := mem_tri.mp hT
  obtain ⟨p, q, r, hpq, hpr, hqr, rfl⟩ := card_eq_three.mp hcard
  have hm : ∀ x ∈ ({p, q, r} : Finset Pt), rot x ∈ ({p, q, r} : Finset Pt) :=
    fun x hx => hfix ▸ mem_image_of_mem rot hx
  have sp := sum_of_mem hT' (by simp : p ∈ ({p, q, r} : Finset Pt))
  have sq := sum_of_mem hT' (by simp : q ∈ ({p, q, r} : Finset Pt))
  have sr := sum_of_mem hT' (by simp : r ∈ ({p, q, r} : Finset Pt))
  obtain ⟨e1, e2⟩ := equi_three hpq hpr hqr heq
  -- Step 1: `rot` moves `p`.
  have hp1 : rot p ≠ p := by
    intro hp
    have hq := hm q (by simp)
    have hr := hm r (by simp)
    simp only [mem_insert, mem_singleton] at hq hr
    rcases hq with hq | hq | hq
    · exact hpq (rot_inj (hq.trans hp.symm)).symm
    · rcases hr with hr | hr | hr
      · exact hpr (rot_inj (hr.trans hp.symm)).symm
      · exact hqr (rot_inj (hr.trans hq.symm)).symm
      · exact collinear_rot hp hq hr hpq (by omega) (by omega) e1 e2
    · rcases hr with hr | hr | hr
      · exact hpr (rot_inj (hr.trans hp.symm)).symm
      · have := rot3 q; rw [hq, hr, hq] at this; exact hqr this.symm
      · exact hqr (rot_inj (hq.trans hr.symm))
  have hp2 : rot (rot p) ≠ p := fun h => hp1 (by have := congrArg rot h; rwa [rot3] at this ▸ rfl)
  have hp3 : rot (rot p) ≠ rot p := fun h => hp1 (rot_inj h)
  -- Step 2: `T = T3 p`.
  have hrp := hm p (by simp)
  have hrrp := hm _ hrp
  have hT3 : T3 p = {p, q, r} := by
    apply eq_of_subset_of_card_le
    · intro x hx
      simp only [T3, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · simp
      · exact hrp
      · exact hrrp
    · rw [hcard, T3, card_insert_of_notMem, card_pair hp3.symm]
      simp [Ne.symm hp1, Ne.symm hp2]
  rw [← hT3] at hface hT' ⊢
  -- Step 3: the shape of `p`.
  have hm1 : 1 ≤ n - 1 := by
    by_contra h0
    exact hpq (pt_ext (by omega) (by omega) (by omega) (by omega))
  obtain ⟨x3, hx3, hx3'⟩ := hface 3
  have p3 : p 3 = 0 := by
    simp only [T3, mem_insert, mem_singleton] at hx3
    rcases hx3 with rfl | rfl | rfl <;> simpa using hx3'
  obtain ⟨x0, hx0, hx0'⟩ := hface 0
  have h0 : p 0 = 0 ∨ p 2 = 0 ∨ p 1 = 0 := by
    simp only [T3, mem_insert, mem_singleton] at hx0
    rcases hx0 with rfl | rfl | rfl
    · left; exact hx0'
    · right; left; simpa using hx0'
    · right; right; simpa using hx0'
  -- Step 4: `p` lies on the orbit of some `Ta (n - 1) k`.
  suffices H : ∃ k < n - 1, p ∈ T3 (Ta (n - 1) k) by
    obtain ⟨k, hk, hpk⟩ := H
    exact ⟨k, hk, (T3_eq_of_mem hpk).symm⟩
  simp only [T3, mem_insert, mem_singleton]
  rcases h0 with h | h | h
  · by_cases h2 : p 2 = 0
    · exact ⟨0, by omega, Or.inl (pt_ext (by first | omega | (simp <;> omega)) (by first | omega | (simp <;> omega)) (by first | omega | (simp <;> omega))
        (by first | omega | (simp <;> omega)))⟩
    · exact ⟨p 1, by omega, Or.inr (Or.inl (pt_ext (by first | omega | (simp <;> omega)) (by first | omega | (simp <;> omega))
        (by first | omega | (simp <;> omega)) (by first | omega | (simp <;> omega))))⟩
  · by_cases h1 : p 1 = 0
    · exact ⟨0, by omega, Or.inr (Or.inr (pt_ext (by first | omega | (simp <;> omega)) (by first | omega | (simp <;> omega))
        (by first | omega | (simp <;> omega)) (by first | omega | (simp <;> omega))))⟩
    · exact ⟨p 0, by omega, Or.inl (pt_ext (by first | omega | (simp <;> omega)) (by first | omega | (simp <;> omega)) (by first | omega | (simp <;> omega))
        (by first | omega | (simp <;> omega)))⟩
  · by_cases h0' : p 0 = 0
    · exact ⟨0, by omega, Or.inr (Or.inl (pt_ext (by first | omega | (simp <;> omega)) (by first | omega | (simp <;> omega))
        (by first | omega | (simp <;> omega)) (by first | omega | (simp <;> omega))))⟩
    · exact ⟨p 2, by omega, Or.inr (Or.inr (pt_ext (by first | omega | (simp <;> omega)) (by first | omega | (simp <;> omega))
        (by first | omega | (simp <;> omega)) (by first | omega | (simp <;> omega))))⟩

lemma rot_mem_pts {n : ℕ} {x : Pt} (hx : x ∈ pts n) : rot x ∈ pts n := by
  rw [mem_pts] at hx ⊢
  refine ⟨fun i => ?_, by simp; omega⟩
  fin_cases i <;> simp [hx.1]

lemma T3_Ta_mem {m k : ℕ} (hk : k < m) : T3 (Ta m k) ∈ tri (m + 1) := by
  set v := Ta m k
  have hv : v ∈ pts (m + 1) := by
    rw [mem_pts]
    refine ⟨fun i => ?_, by simp [v]; omega⟩
    fin_cases i <;> simp [v] <;> omega
  have hv1 : v ≠ rot v := fun h => by have := congrFun h 2; simp [v] at this; omega
  have hv2 : v ≠ rot (rot v) := fun h => by have := congrFun h 1; simp [v] at this; omega
  have hv3 : rot v ≠ rot (rot v) := fun h => hv1 (rot_inj h)
  rw [mem_tri]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx
    simp only [T3, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact hv
    · exact rot_mem_pts hv
    · exact rot_mem_pts (rot_mem_pts hv)
  · rw [T3, card_insert_of_notMem, card_pair hv3]
    simp [hv1, hv2]
  · apply equi_of_three
    · rw [isPerm_rot.dist]
    · conv_rhs => rw [← isPerm_rot.dist, rot3, d2_comm]
  · intro i
    fin_cases i
    · exact ⟨rot v, by simp [T3], by simp [v]⟩
    · exact ⟨rot (rot v), by simp [T3], by simp [v]⟩
    · exact ⟨v, by simp [T3], by simp [v]⟩
    · exact ⟨v, by simp [T3], by simp [v]⟩

lemma Ta_inj {m k k' : ℕ} (hk : k < m) (hk' : k' < m) (h : T3 (Ta m k) = T3 (Ta m k')) :
    k = k' := by
  have hmem : Ta m k ∈ T3 (Ta m k') := h ▸ (by simp [T3])
  simp only [T3, mem_insert, mem_singleton] at hmem
  rcases hmem with h' | h' | h'
  · simpa using congrFun h' 0
  · have := congrFun h' 2; simp at this; omega
  · have := congrFun h' 1; simp at this; omega

theorem card_fixed (n : ℕ) :
    ((tri n).filter fun T => T.image rot = T).card = n - 1 := by
  have e : (tri n).filter (fun T => T.image rot = T) =
      (range (n - 1)).image fun k => T3 (Ta (n - 1) k) := by
    ext T
    simp only [mem_filter, mem_image, mem_range]
    constructor
    · rintro ⟨hT, hfix⟩; exact fixed_eq hT hfix
    · rintro ⟨k, hk, rfl⟩
      have hn : n - 1 + 1 = n := by omega
      exact ⟨hn ▸ T3_Ta_mem hk, image_rot_T3 _⟩
  rw [e, card_image_of_injOn, card_range]
  intro k hk k' hk' h
  exact Ta_inj (mem_range.mp hk) (mem_range.mp hk') h

theorem mod_three (n : ℕ) : a n % 3 = (n - 1) % 3 := by
  rw [a, card_mod_three (fun T : Finset Pt => T.image rot)
    (fun T => by simp [image_image, Function.comp_def, rot3]) (tri n)
    (fun T hT => image_mem_tri isPerm_rot hT), card_fixed]

/-- Kagey's conjecture (A334386): `a(n) ≡ 4(n - 1) (mod 12)` for `n ≥ 1`. -/
theorem main (n : ℕ) (hn : 1 ≤ n) : a n % 12 = 4 * (n - 1) % 12 := by
  have h4 := four_dvd n
  have h3 := mod_three n
  omega

end A334386
