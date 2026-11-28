import Mathlib

/-!
# Sums of cubes modulo `n`

`S m n` is the number of `x ∈ (ℤ/nℤ)^m` with `x₁³ + ⋯ + xₘ³ = 1`.

* A087412 (`m = 2`): `S 2 n = n ↔ 3 ∤ φ(n)`.
* A254073 (`m = 3`): `S 3 n = n^2 ↔ 3 ∤ φ(n)`, and `S 3 p ≠ p^2` for primes `p ≡ 1 (mod 3)`.
* A276919 (`m = 4`): `S 4 n = n^3` whenever `3 ∤ φ(n)`.
-/

namespace CubeSums

open Finset

/-- Number of solutions of `x₁³ + ⋯ + xₘ³ = 1` in `ℤ/nℤ`. -/
noncomputable def S (m n : ℕ) : ℕ := Nat.card {x : Fin m → ZMod n // ∑ i, x i ^ 3 = 1}

/-- The box `[0, N)^m` of integer representatives. -/
def box (m N : ℕ) : Finset (Fin m → ℕ) := Fintype.piFinset fun _ => range N

lemma card_box (m N : ℕ) : (box m N).card = N ^ m := by
  simp [box, Fintype.card_piFinset]

/-- Splitting `[0, ab)^m` as `x + a s` with `x ∈ [0,a)^m`, `s ∈ [0,b)^m`. -/
lemma sum_box_mul {m a b : ℕ} (ha : 0 < a) (g : (Fin m → ℕ) → ℕ) :
    ∑ y ∈ box m (a * b), g y =
      ∑ x ∈ box m a, ∑ s ∈ box m b, g (fun i => x i + a * s i) := by
  rw [← sum_product']
  symm
  refine sum_nbij' (fun xs => fun i => xs.1 i + a * xs.2 i)
    (fun y => (fun i => y i % a, fun i => y i / a)) ?_ ?_ ?_ ?_ ?_
  · intro xs hxs
    simp only [box, mem_product, Fintype.mem_piFinset, mem_range] at hxs ⊢
    intro i
    have h1 := hxs.1 i
    have h2 := hxs.2 i
    have : a * (xs.2 i + 1) ≤ a * b := Nat.mul_le_mul_left a h2
    nlinarith
  · intro y hy
    simp only [box, mem_product, Fintype.mem_piFinset, mem_range] at hy ⊢
    refine ⟨fun i => Nat.mod_lt _ ha, fun i => ?_⟩
    rw [Nat.div_lt_iff_lt_mul ha]
    have := hy i
    linarith [mul_comm a b]
  · intro xs hxs
    simp only [box, mem_product, Fintype.mem_piFinset, mem_range] at hxs
    ext i
    · simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hxs.1 i)]
    · simp [Nat.add_mul_div_left _ _ ha, Nat.div_eq_of_lt (hxs.1 i)]
  · intro y _
    funext i
    exact Nat.mod_add_div (y i) a
  · intro _ _
    rfl

/-- Integer representatives versus residues. -/
lemma card_box_filter (m N : ℕ) [NeZero N] (P : (Fin m → ℕ) → Prop) [DecidablePred P] :
    ((box m N).filter P).card = Fintype.card {x : Fin m → ZMod N // P (fun i => (x i).val)} := by
  rw [Fintype.card_subtype]
  symm
  refine card_nbij' (fun x i => (x i).val) (fun y i => (y i : ZMod N)) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, box, Fintype.mem_piFinset,
      mem_range] at hx ⊢
    exact ⟨fun i => ZMod.val_lt _, hx⟩
  · intro y hy
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, box, Fintype.mem_piFinset,
      mem_range] at hy ⊢
    have : (fun i => ((y i : ZMod N)).val) = y := funext fun i => ZMod.val_cast_of_lt (hy.1 i)
    rw [this]; exact hy.2
  · intro x _
    funext i
    simp
  · intro y hy
    simp only [coe_filter, Set.mem_ofPred_eq, box, Fintype.mem_piFinset, mem_range] at hy
    funext i
    exact ZMod.val_cast_of_lt (hy.1 i)

/-- A nonzero linear form over `𝔽_p` in `m` variables takes each value `p^(m-1)` times. -/
lemma card_fiber (p : ℕ) [Fact p.Prime] (m : ℕ) (b : Fin m → ZMod p) (j : Fin m)
    (hj : b j ≠ 0) (t : ZMod p) :
    Fintype.card {s : Fin m → ZMod p // ∑ i, b i * s i = t} = p ^ (m - 1) := by
  classical
  let f : (Fin m → ZMod p) →ₗ[ZMod p] ZMod p :=
    { toFun := fun s => ∑ i, b i * s i
      map_add' := by intro x y; simp [mul_add, sum_add_distrib]
      map_smul' := by intro c x; simp [mul_sum, mul_left_comm] }
  have hf : ∀ s, f s = ∑ i, b i * s i := fun s => rfl
  have hsurj : Function.Surjective f := by
    intro t
    refine ⟨Pi.single j (t / b j), ?_⟩
    rw [hf]
    simp [Pi.single_apply, mul_div_cancel₀ _ hj]
  obtain ⟨s0, hs0⟩ := hsurj t
  have e : {s : Fin m → ZMod p // ∑ i, b i * s i = t} ≃ LinearMap.ker f :=
    { toFun := fun s => ⟨s.1 - s0, by
        rw [LinearMap.mem_ker, map_sub, hs0, hf, s.2, sub_self]⟩
      invFun := fun k => ⟨k.1 + s0, by rw [← hf, map_add, LinearMap.mem_ker.mp k.2, hs0,
        zero_add]⟩
      left_inv := fun s => by ext; simp
      right_inv := fun k => by ext; simp }
  rw [Fintype.card_congr e, Module.card_eq_pow_finrank (K := ZMod p), ZMod.card]
  congr 1
  have h1 := LinearMap.finrank_range_add_finrank_ker f
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self,
    Module.finrank_fin_fun] at h1
  omega

/-- Counting solutions of a linear congruence modulo a prime, with integer representatives. -/
lemma count_linear (p : ℕ) [hp : Fact p.Prime] (m : ℕ) (u : ℤ) (b : Fin m → ℤ)
    (hb : ∃ i, ¬ (p : ℤ) ∣ b i) :
    ((box m p).filter fun s => (p : ℤ) ∣ u + ∑ i, b i * s i).card = p ^ (m - 1) := by
  classical
  have : NeZero p := ⟨hp.out.ne_zero⟩
  rw [card_box_filter]
  obtain ⟨j, hj⟩ := hb
  rw [← card_fiber p m (fun i => (b i : ZMod p)) j ?_ (-(u : ZMod p))]
  · apply Fintype.card_congr
    apply Equiv.subtypeEquivRight
    intro s
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    simp only [ZMod.natCast_val, ZMod.cast_id', id]
    constructor <;> intro h <;> linear_combination h
  · rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]

/-- The Hensel step: lifting a solution modulo `q` to one modulo `qp`. -/
lemma hensel_count (p : ℕ) [hp : Fact p.Prime] (m : ℕ) (q c : ℤ) (hq : q ≠ 0) (b : Fin m → ℤ)
    (r : (Fin m → ℕ) → ℤ) (hb : q ∣ c → ∃ i, ¬ (p : ℤ) ∣ b i) :
    ((box m p).filter fun s => q * p ∣ c + q * ∑ i, b i * s i + q * p * r s).card =
      if q ∣ c then p ^ (m - 1) else 0 := by
  split_ifs with hc
  · obtain ⟨u, rfl⟩ := hc
    rw [← count_linear p m u b (hb ⟨u, rfl⟩)]
    congr 1
    apply filter_congr
    intro s _
    rw [show q * u + q * ∑ i, b i * (s i : ℤ) + q * p * r s =
      q * ((u + ∑ i, b i * s i) + p * r s) by ring, mul_dvd_mul_iff_left hq,
      dvd_add_left (dvd_mul_right _ _)]
  · rw [card_eq_zero, filter_eq_empty_iff]
    intro s _ h
    apply hc
    have h' : q ∣ c + q * ∑ i, b i * (s i : ℤ) + q * p * r s := (dvd_mul_right q p).trans h
    rw [add_assoc, mul_assoc, ← mul_add] at h'
    exact (dvd_add_left (dvd_mul_right q _)).mp h'

/-- When the condition only sees the lift through a multiple of `q`. -/
lemma same_count (p m : ℕ) (q c : ℤ) (r : (Fin m → ℕ) → ℤ) :
    ((box m p).filter fun s => q ∣ c + q * r s).card = if q ∣ c then p ^ m else 0 := by
  split_ifs with hc
  · rw [filter_true_of_mem, card_box]
    intro s _
    exact dvd_add hc (dvd_mul_right _ _)
  · rw [card_eq_zero, filter_eq_empty_iff]
    intro s _ h
    exact hc ((dvd_add_left (dvd_mul_right _ _)).mp h)

/-! ### Counting with integer representatives modulo prime powers -/

/-- Number of `x ∈ [0, p^j)^m` with `p^k ∣ x₁³ + ⋯ + xₘ³ - 1`. -/
def G (p m k j : ℕ) : ℕ :=
  ((box m (p ^ j)).filter fun x => (p : ℤ) ^ k ∣ ∑ i, (x i : ℤ) ^ 3 - 1).card

lemma G_succ (p m k j : ℕ) (hp : 0 < p) :
    G p m k (j + 1) = ∑ x ∈ box m (p ^ j), ((box m p).filter fun s =>
      (p : ℤ) ^ k ∣ ∑ i, ((x i + p ^ j * s i : ℕ) : ℤ) ^ 3 - 1).card := by
  unfold G
  rw [card_filter, pow_succ, sum_box_mul (pow_pos hp j)]
  exact sum_congr rfl fun x _ => (card_filter _ _).symm

lemma expand (m : ℕ) (P : ℤ) (x s : Fin m → ℤ) :
    ∑ i, (x i + P * s i) ^ 3 - 1 = (∑ i, x i ^ 3 - 1) + P * ∑ i, (3 * x i ^ 2) * s i +
      P ^ 2 * ∑ i, (3 * x i * s i ^ 2 + P * s i ^ 3) := by
  have h : ∀ i, (x i + P * s i) ^ 3 =
      x i ^ 3 + P * ((3 * x i ^ 2) * s i) + P ^ 2 * (3 * x i * s i ^ 2 + P * s i ^ 3) := by
    intro i; ring
  simp only [h, mul_add, sum_add_distrib, mul_sum]
  ring

/-- If `p^k ∣ Σ xᵢ³ - 1` with `k ≥ 1`, some `xᵢ` is prime to `p`, and so is `c · xᵢ²` for
`c` prime to `p`. -/
lemma exists_coprime (p : ℕ) [hp : Fact p.Prime] (m k : ℕ) (hk : 1 ≤ k) (c : ℤ)
    (hc : ¬ (p : ℤ) ∣ c) (x : Fin m → ℕ) (hx : (p : ℤ) ^ k ∣ ∑ i, (x i : ℤ) ^ 3 - 1) :
    ∃ i, ¬ (p : ℤ) ∣ c * (x i : ℤ) ^ 2 := by
  by_contra h
  push Not at h
  have hx' : (p : ℤ) ∣ ∑ i, (x i : ℤ) ^ 3 - 1 := (dvd_pow_self _ (by omega)).trans hx
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hx' hc
  have h0 : ∀ i, ((x i : ℤ) : ZMod p) = 0 := by
    intro i
    have := h i
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at this
    push_cast at this
    rcases mul_eq_zero.mp this with h1 | h1
    · exact absurd (by exact_mod_cast h1) hc
    · exact_mod_cast pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h1
  push_cast at hx' h0
  simp [h0] at hx'

lemma three_ne_dvd (p : ℕ) (hp : p.Prime) (h3 : p ≠ 3) : ¬ (p : ℤ) ∣ 3 := by
  intro h
  have : p ∣ 3 := by exact_mod_cast h
  rcases (Nat.dvd_prime Nat.prime_three).mp this with h1 | h1
  · exact hp.one_lt.ne' h1
  · exact h3 h1

/-- Lifting for `p ≠ 3`: `G(j+1, j+1) = p^(m-1) G(j, j)`. -/
lemma G_lift (p : ℕ) [hp : Fact p.Prime] (h3 : p ≠ 3) (m j : ℕ) (hj : 1 ≤ j) :
    G p m (j + 1) (j + 1) = p ^ (m - 1) * G p m j j := by
  obtain ⟨d, rfl⟩ : ∃ d, j = d + 1 := ⟨j - 1, by omega⟩
  rw [G_succ _ _ _ _ hp.out.pos]
  unfold G
  rw [card_filter, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  have key := hensel_count p m ((p : ℤ) ^ (d + 1)) (∑ i, (x i : ℤ) ^ 3 - 1)
    (pow_ne_zero _ (by exact_mod_cast hp.out.ne_zero)) (fun i => 3 * (x i : ℤ) ^ 2)
    (fun s => (p : ℤ) ^ d * ∑ i, (3 * (x i : ℤ) * (s i : ℤ) ^ 2 + (p : ℤ) ^ (d + 1) * (s i : ℤ) ^ 3))
    (fun hc => exists_coprime p m (d + 1) (by omega) 3 (three_ne_dvd p hp.out h3) x hc)
  rw [mul_ite, mul_one, mul_zero, ← key]
  congr 1
  apply filter_congr
  intro s _
  push_cast
  rw [expand m ((p : ℤ) ^ (d + 1)) (fun i => (x i : ℤ)) (fun i => (s i : ℤ))]
  ring_nf

/-- For `p = 3`, the level-`(j+1)` condition only sees `x mod 3^j`. -/
lemma G_three_same (m j : ℕ) (hj : 1 ≤ j) :
    G 3 m (j + 1) (j + 1) = 3 ^ m * G 3 m (j + 1) j := by
  obtain ⟨d, rfl⟩ : ∃ d, j = d + 1 := ⟨j - 1, by omega⟩
  rw [G_succ _ _ _ _ (by norm_num)]
  unfold G
  rw [card_filter, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  have key := same_count 3 m (((3 : ℕ) : ℤ) ^ (d + 1 + 1)) (∑ i, (x i : ℤ) ^ 3 - 1)
    (fun s => ∑ i, (x i : ℤ) ^ 2 * (s i : ℤ) +
      (3 : ℤ) ^ d * ∑ i, (3 * (x i : ℤ) * (s i : ℤ) ^ 2 + (3 : ℤ) ^ (d + 1) * (s i : ℤ) ^ 3))
  rw [mul_ite, mul_one, mul_zero, ← key]
  congr 1
  apply filter_congr
  intro s _
  push_cast
  rw [expand m ((3 : ℤ) ^ (d + 1)) (fun i => (x i : ℤ)) (fun i => (s i : ℤ))]
  simp only [mul_add, mul_sum, sum_add_distrib]
  ring_nf

/-- For `p = 3`, the Hensel step one level higher. -/
lemma G_three_lift (m j : ℕ) (hj : 1 ≤ j) :
    G 3 m (j + 2) (j + 1) = 3 ^ (m - 1) * G 3 m (j + 1) j := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨d, rfl⟩ : ∃ d, j = d + 1 := ⟨j - 1, by omega⟩
  rw [G_succ _ _ _ _ (by norm_num)]
  unfold G
  rw [card_filter, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  have key := hensel_count 3 m (((3 : ℕ) : ℤ) ^ (d + 1 + 1)) (∑ i, (x i : ℤ) ^ 3 - 1)
    (by positivity) (fun i => (x i : ℤ) ^ 2)
    (fun s => (3 : ℤ) ^ d * ∑ i, (x i : ℤ) * (s i : ℤ) ^ 2 +
      (3 : ℤ) ^ (2 * d) * ∑ i, (s i : ℤ) ^ 3)
    (fun hc => by
      obtain ⟨i, hi⟩ := exists_coprime 3 m (d + 2) (by omega) 1 (by norm_num) x hc
      exact ⟨i, by simpa using hi⟩)
  rw [mul_ite, mul_one, mul_zero, ← key]
  congr 1
  apply filter_congr
  intro s _
  push_cast
  rw [expand m ((3 : ℤ) ^ (d + 1)) (fun i => (x i : ℤ)) (fun i => (s i : ℤ))]
  simp only [mul_add, mul_sum, sum_add_distrib]
  ring_nf

lemma G_pow (p : ℕ) [Fact p.Prime] (h3 : p ≠ 3) (m k : ℕ) (hk : 1 ≤ k) :
    G p m k k = p ^ ((m - 1) * (k - 1)) * G p m 1 1 := by
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [G_lift p h3 m n hn, ih, ← mul_assoc, ← pow_add]
    congr 2
    obtain ⟨c, rfl⟩ : ∃ c, n = c + 1 := ⟨n - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    ring

lemma G_three_off (m e : ℕ) (he : 1 ≤ e) :
    G 3 m (e + 1) e = 3 ^ ((m - 1) * (e - 1)) * G 3 m 2 1 := by
  induction e, he using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [G_three_lift m n hn, ih, ← mul_assoc, ← pow_add]
    congr 2
    obtain ⟨c, rfl⟩ : ∃ c, n = c + 1 := ⟨n - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    ring

lemma G_three (m e : ℕ) (he : 2 ≤ e) :
    G 3 m e e = 3 ^ m * 3 ^ ((m - 1) * (e - 2)) * G 3 m 2 1 := by
  obtain ⟨d, rfl⟩ : ∃ d, e = d + 1 := ⟨e - 1, by omega⟩
  rw [G_three_same m d (by omega), G_three_off m d (by omega), mul_assoc]
  rfl

/-- Residue count equals the integer-representative count. -/
lemma S_prime_pow (p m k : ℕ) (hp : 0 < p) : S m (p ^ k) = G p m k k := by
  have : NeZero (p ^ k) := ⟨by positivity⟩
  unfold S G
  rw [Nat.card_eq_fintype_card, card_box_filter]
  apply Fintype.card_congr
  apply Equiv.subtypeEquivRight
  intro x
  have h : ((∑ i, ((x i).val : ℤ) ^ 3 - 1 : ℤ) : ZMod (p ^ k)) = ∑ i, x i ^ 3 - 1 := by
    push_cast; simp
  rw [← sub_eq_zero, ← h, ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rfl

/-! ### Values at primes -/

/-- Cubing is a bijection of `𝔽_p` when `p = 3` or `p ≡ 2 (mod 3)`. -/
lemma cube_injective (p : ℕ) [hp : Fact p.Prime] (h : p = 3 ∨ p % 3 = 2) :
    Function.Injective (fun x : ZMod p => x ^ 3) := by
  rcases h with rfl | h
  · intro x y hxy
    simpa [ZMod.pow_card] using hxy
  · have hpow : ∀ x : ZMod p, x ^ (2 * p - 1) = x := by
      intro x
      have h2 : 2 * p - 1 = p + (p - 1) := by have := hp.out.two_le; omega
      rw [h2, pow_add, ZMod.pow_card, ← pow_succ', Nat.sub_add_cancel hp.out.one_le,
        ZMod.pow_card]
    have hinv : Function.LeftInverse (fun y : ZMod p => y ^ ((2 * p - 1) / 3))
        (fun x : ZMod p => x ^ 3) := by
      intro x
      simp only
      rw [← pow_mul, Nat.mul_div_cancel' (by omega), hpow]
    exact hinv.injective

/-- For `p = 3` or `p ≡ 2 (mod 3)`, `S m p = p^(m-1)`. -/
lemma S_prime_good (p : ℕ) [hp : Fact p.Prime] (h : p = 3 ∨ p % 3 = 2) (m : ℕ) (hm : 1 ≤ m) :
    S m p = p ^ (m - 1) := by
  have hbij : Function.Bijective (fun x : ZMod p => x ^ 3) :=
    (Finite.injective_iff_bijective).mp (cube_injective p h)
  let e := Equiv.ofBijective _ hbij
  have eq : {x : Fin m → ZMod p // ∑ i, x i ^ 3 = 1} ≃
      {y : Fin m → ZMod p // ∑ i, (1 : ZMod p) * y i = 1} :=
    Equiv.subtypeEquiv (Equiv.piCongrRight fun _ => e) (fun x => by simp [e])
  unfold S
  rw [Nat.card_congr eq, Nat.card_eq_fintype_card]
  exact card_fiber p m (fun _ => 1) ⟨0, hm⟩ one_ne_zero 1

/-- Cyclic shift `x₁ ↦ ω x₁` on the solution set. -/
def rot {p m : ℕ} (ω : ZMod p) (hω : ω ^ 3 = 1)
    (x : {x : Fin (m + 1) → ZMod p // ∑ i, x i ^ 3 = 1}) :
    {x : Fin (m + 1) → ZMod p // ∑ i, x i ^ 3 = 1} :=
  ⟨Fin.cons (ω * x.1 0) (Fin.tail x.1), by
    have := x.2
    rw [Fin.sum_univ_succ] at this ⊢
    simpa [mul_pow, hω, Fin.tail] using this⟩

lemma rot_iterate {p m : ℕ} (ω : ZMod p) (hω : ω ^ 3 = 1) (n : ℕ)
    (x : {x : Fin (m + 1) → ZMod p // ∑ i, x i ^ 3 = 1}) :
    ((rot ω hω)^[n] x).1 = Fin.cons (ω ^ n * x.1 0) (Fin.tail x.1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    simp only [rot]
    rw [ih]
    simp only [Fin.cons_zero, Fin.tail_cons]
    rw [pow_succ', mul_assoc]

/-- Removing the fixed points of `rot` changes the count by a multiple of `3`. -/
lemma S_succ_modEq (p : ℕ) [hp : Fact p.Prime] (ω : ZMod p) (hω : ω ^ 3 = 1) (hω1 : ω ≠ 1)
    (m : ℕ) : S (m + 1) p ≡ S m p [MOD 3] := by
  classical
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hit : (rot (m := m) ω hω)^[3 ^ 1] = id := by
    funext x
    apply Subtype.ext
    rw [rot_iterate, pow_one, hω, one_mul, Fin.cons_self_tail]
    rfl
  have key := Equiv.Perm.card_fixedPoints_modEq (p := 3) (n := 1) hit
  have E : ↑(Function.fixedPoints (rot (m := m) ω hω)) ≃
      {y : Fin m → ZMod p // ∑ i, y i ^ 3 = 1} := by
    refine
     { toFun := fun x => ⟨Fin.tail x.1.1, ?_⟩
       invFun := fun y => ⟨⟨Fin.cons 0 y.1, ?_⟩, ?_⟩
       left_inv := ?_
       right_inv := ?_ }
    · have h0 : x.1.1 0 = 0 := by
        have hx : rot ω hω x.1 = x.1 := x.2
        have := congrArg (fun z => z.1 0) hx
        simp only [rot, Fin.cons_zero] at this
        have : (ω - 1) * x.1.1 0 = 0 := by linear_combination this
        exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hω1)
      have := x.1.2
      rw [Fin.sum_univ_succ, h0] at this
      simpa [Fin.tail] using this
    · rw [Fin.sum_univ_succ]
      simpa using y.2
    · apply Subtype.ext
      simp [rot]
    · intro x
      have h0 : x.1.1 0 = 0 := by
        have hx : rot ω hω x.1 = x.1 := x.2
        have := congrArg (fun z => z.1 0) hx
        simp only [rot, Fin.cons_zero] at this
        have : (ω - 1) * x.1.1 0 = 0 := by linear_combination this
        exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hω1)
      apply Subtype.ext; apply Subtype.ext
      simp only
      rw [← h0, Fin.cons_self_tail]
    · intro y
      rfl
  unfold S
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← Fintype.card_congr E]
  exact key

lemma S_zero (p : ℕ) [hp : Fact p.Prime] : S 0 p = 0 := by
  unfold S
  have : IsEmpty {x : Fin 0 → ZMod p // ∑ i, x i ^ 3 = 1} :=
    ⟨fun x => by have := x.2; simp at this⟩
  exact Nat.card_of_isEmpty

/-- For `p ≡ 1 (mod 3)`, `3 ∣ S m p`. -/
lemma three_dvd_S_prime (p : ℕ) [hp : Fact p.Prime] (h : p % 3 = 1) (m : ℕ) : 3 ∣ S m p := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hcard : 3 ∣ Fintype.card (ZMod p)ˣ := by
    rw [ZMod.card_units p]; have := hp.out.two_le; omega
  obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card 3 hcard
  have hω : (u : ZMod p) ^ 3 = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← hu, pow_orderOf_eq_one, Units.val_one]
  have hω1 : (u : ZMod p) ≠ 1 := by
    intro h1
    have : u = 1 := Units.ext h1
    rw [this, orderOf_one] at hu
    omega
  induction m with
  | zero => rw [S_zero]; exact dvd_zero 3
  | succ m ih =>
    exact (Nat.modEq_zero_iff_dvd.mp ((S_succ_modEq p _ hω hω1 m).trans
      (Nat.modEq_zero_iff_dvd.mpr ih)))

/-! ### Multiplicativity -/

lemma S_mul (m a b : ℕ) (h : a.Coprime b) : S m (a * b) = S m a * S m b := by
  let cr := ZMod.chineseRemainder h
  let e1 : (Fin m → ZMod (a * b)) ≃ (Fin m → ZMod a) × (Fin m → ZMod b) :=
    (Equiv.piCongrRight fun _ => cr.toEquiv).trans (Equiv.arrowProdEquivProdArrow _ _ _)
  have e2 : {x : Fin m → ZMod (a * b) // ∑ i, x i ^ 3 = 1} ≃
      {y : (Fin m → ZMod a) × (Fin m → ZMod b) // (∑ i, y.1 i ^ 3 = 1) ∧ ∑ i, y.2 i ^ 3 = 1} := by
    refine Equiv.subtypeEquiv e1 (fun x => ?_)
    rw [← cr.injective.eq_iff, map_sum, map_one, Prod.ext_iff]
    simp [e1, Prod.fst_sum, Prod.snd_sum, map_pow]
  unfold S
  rw [Nat.card_congr (e2.trans (Equiv.subtypeProdEquivProd
    (p := fun y : Fin m → ZMod a => ∑ i, y i ^ 3 = 1)
    (q := fun y : Fin m → ZMod b => ∑ i, y i ^ 3 = 1))), Nat.card_prod]

lemma S_one (m : ℕ) : S m 1 = 1 := by
  unfold S
  rw [Nat.card_eq_one_iff_unique]
  exact ⟨inferInstance, ⟨⟨0, Subsingleton.elim _ _⟩⟩⟩

/-! ### Prime powers -/

lemma S_prime_pow_eq (p : ℕ) [hp : Fact p.Prime] (h3 : p ≠ 3) (m k : ℕ) (hk : 1 ≤ k) :
    S m (p ^ k) = p ^ ((m - 1) * (k - 1)) * S m p := by
  rw [S_prime_pow p m k hp.out.pos, G_pow p h3 m k hk, ← S_prime_pow p m 1 hp.out.pos, pow_one]

lemma G_three_two_one : G 3 2 2 1 = 2 := by decide
lemma G_three_three_one : G 3 3 2 1 = 6 := by decide

lemma S_three_pow (m : ℕ) (hm : m = 2 ∨ m = 3) (e : ℕ) :
    S m (3 ^ e) = (if 2 ≤ e then 2 else 1) * (3 ^ e) ^ (m - 1) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  rcases Nat.lt_or_ge e 2 with he | he
  · simp only [show ¬ 2 ≤ e by omega, ↓reduceIte, one_mul]
    interval_cases e
    · simp [S_one]
    · rw [pow_one, S_prime_good 3 (Or.inl rfl) m (by omega)]
  · simp only [he, ↓reduceIte]
    rw [S_prime_pow 3 m e (by norm_num), G_three m e he]
    obtain ⟨c, rfl⟩ : ∃ c, e = c + 2 := ⟨e - 2, by omega⟩
    simp only [Nat.add_sub_cancel]
    rcases hm with rfl | rfl
    · rw [G_three_two_one]; ring
    · rw [G_three_three_one]; ring

/-! ### The main theorems -/

/-- `n` has no prime factor `≡ 1 (mod 3)` and is not divisible by `9`. -/
def Good (n : ℕ) : Prop := ¬ 9 ∣ n ∧ ∀ p, p.Prime → p ∣ n → p % 3 ≠ 1

lemma mod_three_of_ne (p : ℕ) (hp : p.Prime) (h3 : p ≠ 3) (h1 : p % 3 ≠ 1) : p % 3 = 2 := by
  have : p % 3 ≠ 0 := by
    intro h0
    have : 3 ∣ p := Nat.dvd_of_mod_eq_zero h0
    exact h3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp this).symm
  omega

lemma S_good_prime_pow (p k m : ℕ) (hp : p.Prime) (hk : 0 < k) (hm : 1 ≤ m) (hg : Good (p ^ k)) :
    S m (p ^ k) = (p ^ k) ^ (m - 1) := by
  have : Fact p.Prime := ⟨hp⟩
  by_cases h3 : p = 3
  · subst h3
    have hk1 : k = 1 := by
      by_contra hk1
      exact hg.1 ((by norm_num : 9 ∣ 3 ^ 2).trans (pow_dvd_pow 3 (by omega : 2 ≤ k)))
    subst hk1
    rw [pow_one, S_prime_good 3 (Or.inl rfl) m hm]
  · have h2 := mod_three_of_ne p hp h3 (hg.2 p hp (dvd_pow_self p hk.ne'))
    rw [S_prime_pow_eq p h3 m k hk, S_prime_good p (Or.inr h2) m hm, ← pow_add, ← pow_mul]
    congr 1
    obtain ⟨c, rfl⟩ : ∃ c, k = c + 1 := ⟨k - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    ring

/-- **Part (a).** If `9 ∤ n` and no prime `≡ 1 (mod 3)` divides `n`, then `S m n = n^(m-1)`. -/
theorem S_eq_of_good (m : ℕ) (hm : 1 ≤ m) (n : ℕ) (hn : n ≠ 0) (hg : Good n) :
    S m n = n ^ (m - 1) := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | prime_pow p k hp hk => exact S_good_prime_pow p k m hp hk hm hg
  | zero => exact absurd rfl hn
  | one => rw [S_one, one_pow]
  | coprime a b _ _ hab iha ihb =>
    have ga : Good a := ⟨fun h => hg.1 (h.trans (dvd_mul_right a b)),
      fun p hp hpa => hg.2 p hp (hpa.trans (dvd_mul_right a b))⟩
    have gb : Good b := ⟨fun h => hg.1 (h.trans (dvd_mul_left b a)),
      fun p hp hpb => hg.2 p hp (hpb.trans (dvd_mul_left b a))⟩
    rw [S_mul m a b hab, iha (left_ne_zero_of_mul hn) ga, ihb (right_ne_zero_of_mul hn) gb,
      mul_pow]

/-- **Part (c).** For a prime `p ≡ 1 (mod 3)` and `m ≥ 1`, `S m p ≠ p^(m-1)`. -/
theorem S_prime_ne (p : ℕ) (hp : p.Prime) (h : p % 3 = 1) (m : ℕ) : S m p ≠ p ^ (m - 1) := by
  have : Fact p.Prime := ⟨hp⟩
  intro heq
  have h3 := three_dvd_S_prime p h m
  rw [heq] at h3
  have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.prime_three.dvd_of_dvd_pow h3)
  omega

lemma three_dvd_S_of_dvd (m n p : ℕ) (hn : n ≠ 0) (hp : p.Prime) (h1 : p % 3 = 1) (hpn : p ∣ n) :
    3 ∣ S m n := by
  have : Fact p.Prime := ⟨hp⟩
  have hcop : (p ^ n.factorization p).Coprime (n / p ^ n.factorization p) :=
    (Nat.coprime_ordCompl hp hn).pow_left _
  rw [← Nat.ordProj_mul_ordCompl_eq_self n p, S_mul m _ _ hcop,
    S_prime_pow_eq p (by omega) m _ (hp.factorization_pos_of_dvd hn hpn)]
  exact Dvd.dvd.mul_right (Dvd.dvd.mul_left (three_dvd_S_prime p h1 m) _) _

/-- **Part (b).** For `m ∈ {2, 3}`, if `9 ∣ n` or some prime `≡ 1 (mod 3)` divides `n`, then
`S m n ≠ n^(m-1)`. -/
theorem S_ne_of_not_good (m : ℕ) (hm : m = 2 ∨ m = 3) (n : ℕ) (hn : n ≠ 0) (hg : ¬ Good n) :
    S m n ≠ n ^ (m - 1) := by
  set e := n.factorization 3
  set n' := n / 3 ^ e
  have hn' : n' ≠ 0 := by
    intro h0
    have := Nat.ordProj_mul_ordCompl_eq_self n 3
    rw [← this] at hn
    exact hn (by simp [n', e, h0])
  have h3n' : ¬ 3 ∣ n' :=
    (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mp (Nat.coprime_ordCompl Nat.prime_three hn)
  have hcop : (3 ^ e).Coprime n' := (Nat.coprime_ordCompl Nat.prime_three hn).pow_left _
  have hsplit : n = 3 ^ e * n' := (Nat.ordProj_mul_ordCompl_eq_self n 3).symm
  intro heq
  rw [hsplit, S_mul m _ _ hcop, S_three_pow m hm, mul_pow, mul_comm (_ : ℕ) ((3 ^ e) ^ (m - 1)),
    mul_assoc] at heq
  have hc := Nat.eq_of_mul_eq_mul_left (by positivity) heq
  by_cases hp : ∃ p, p.Prime ∧ p ∣ n ∧ p % 3 = 1
  · obtain ⟨p, hp, hpn, h1⟩ := hp
    have hpn' : p ∣ n' := by
      rw [hsplit] at hpn
      refine (Nat.Coprime.dvd_of_dvd_mul_left ?_ hpn)
      apply Nat.Coprime.pow_right
      rw [Nat.coprime_primes hp Nat.prime_three]
      omega
    have : 3 ∣ n' ^ (m - 1) := by
      rw [← hc]
      exact Dvd.dvd.mul_left (three_dvd_S_of_dvd m n' p hn' hp h1 hpn') _
    exact h3n' (Nat.prime_three.dvd_of_dvd_pow this)
  · push Not at hp
    have h9 : 9 ∣ n := by
      by_contra h9
      exact hg ⟨h9, fun p hp' hpn => hp p hp' hpn⟩
    have he : 2 ≤ e := (Nat.prime_three.pow_dvd_iff_le_factorization hn).mp (by simpa using h9)
    have gn' : Good n' := by
      refine ⟨fun h => h3n' ((by norm_num : 3 ∣ 9).trans h), fun p hp' hpn => hp p hp' ?_⟩
      exact hpn.trans (Nat.div_dvd_of_dvd (Nat.ordProj_dvd n 3))
    simp only [he, ↓reduceIte] at hc
    rw [S_eq_of_good m (by omega) n' hn' gn'] at hc
    have : 0 < n' ^ (m - 1) := by positivity
    omega

lemma G_three_four_one : G 3 4 2 1 = 16 := by decide

lemma S4_three_pow (e : ℕ) (he : 2 ≤ e) : 9 * S 4 (3 ^ e) = 16 * (3 ^ e) ^ 3 := by
  rw [S_prime_pow 3 4 e (by norm_num), G_three 4 e he, G_three_four_one]
  obtain ⟨c, rfl⟩ : ∃ c, e = c + 2 := ⟨e - 2, by omega⟩
  simp only [Nat.add_sub_cancel]
  ring

lemma S_two_pow (m f : ℕ) (hm : 1 ≤ m) : S m (2 ^ f) = (2 ^ f) ^ (m - 1) := by
  rcases Nat.eq_zero_or_pos f with rfl | hf
  · simp [S_one]
  · refine S_good_prime_pow 2 f m Nat.prime_two hf hm ⟨fun h => ?_, fun p hp hpd => ?_⟩
    · have : 3 ∣ 2 := Nat.prime_three.dvd_of_dvd_pow ((by norm_num : 3 ∣ 9).trans h)
      omega
    · have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hpd)
      omega

/-- **Part (b) for `m = 4`.** Here `S 4 (3^e) = (16/9) · 27^e` for `e ≥ 2`, and a parity
argument finishes. -/
theorem S4_ne_of_not_good (n : ℕ) (hn : n ≠ 0) (hg : ¬ Good n) : S 4 n ≠ n ^ 3 := by
  set e := n.factorization 3
  set n' := n / 3 ^ e
  have hn' : n' ≠ 0 := by
    intro h0
    have := Nat.ordProj_mul_ordCompl_eq_self n 3
    rw [← this] at hn
    exact hn (by simp [n', e, h0])
  have h3n' : ¬ 3 ∣ n' :=
    (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mp (Nat.coprime_ordCompl Nat.prime_three hn)
  have hcop : (3 ^ e).Coprime n' := (Nat.coprime_ordCompl Nat.prime_three hn).pow_left _
  have hsplit : n = 3 ^ e * n' := (Nat.ordProj_mul_ordCompl_eq_self n 3).symm
  intro heq
  rw [hsplit, S_mul 4 _ _ hcop, mul_pow] at heq
  rcases Nat.lt_or_ge e 2 with he | he
  · have h3e : S 4 (3 ^ e) = (3 ^ e) ^ 3 := by
      have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
      interval_cases e
      · simp [S_one]
      · rw [pow_one, S_prime_good 3 (Or.inl rfl) 4 (by norm_num)]
    rw [h3e] at heq
    have hc := Nat.eq_of_mul_eq_mul_left (by positivity) heq
    have hp : ∃ p, p.Prime ∧ p ∣ n ∧ p % 3 = 1 := by
      by_contra hp
      push Not at hp
      refine hg ⟨fun h9 => ?_, fun p hp' hpn => hp p hp' hpn⟩
      have : 2 ≤ e := (Nat.prime_three.pow_dvd_iff_le_factorization hn).mp (by simpa using h9)
      omega
    obtain ⟨p, hp, hpn, h1⟩ := hp
    have hpn' : p ∣ n' := by
      rw [hsplit] at hpn
      refine (Nat.Coprime.dvd_of_dvd_mul_left ?_ hpn)
      apply Nat.Coprime.pow_right
      rw [Nat.coprime_primes hp Nat.prime_three]
      omega
    have : 3 ∣ n' ^ 3 := hc ▸ three_dvd_S_of_dvd 4 n' p hn' hp h1 hpn'
    exact h3n' (Nat.prime_three.dvd_of_dvd_pow this)
  · have h9 := S4_three_pow e he
    set f := n'.factorization 2
    set n'' := n' / 2 ^ f
    have hcop2 : (2 ^ f).Coprime n'' := (Nat.coprime_ordCompl Nat.prime_two hn').pow_left _
    have hodd : n'' % 2 = 1 := by
      have := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mp
        (Nat.coprime_ordCompl Nat.prime_two hn')
      exact Nat.two_dvd_ne_zero.mp this
    have hsplit2 : n' = 2 ^ f * n'' := (Nat.ordProj_mul_ordCompl_eq_self n' 2).symm
    rw [hsplit2, S_mul 4 _ _ hcop2, S_two_pow 4 f (by norm_num)] at heq
    have key : ((3 ^ e) ^ 3 * (2 ^ f) ^ 3) * (16 * S 4 n'') =
        ((3 ^ e) ^ 3 * (2 ^ f) ^ 3) * (9 * n'' ^ 3) := by
      calc ((3 ^ e) ^ 3 * (2 ^ f) ^ 3) * (16 * S 4 n'')
          = (16 * (3 ^ e) ^ 3) * (2 ^ f) ^ 3 * S 4 n'' := by ring
        _ = 9 * (S 4 (3 ^ e) * ((2 ^ f) ^ (4 - 1) * S 4 n'')) := by rw [← h9]; ring
        _ = 9 * ((3 ^ e) ^ 3 * (2 ^ f * n'') ^ 3) := by rw [heq]
        _ = ((3 ^ e) ^ 3 * (2 ^ f) ^ 3) * (9 * n'' ^ 3) := by ring
    have h := Nat.eq_of_mul_eq_mul_left (by positivity) key
    have h2 : (9 * n'' ^ 3) % 2 = 1 := by
      rw [Nat.mul_mod, Nat.pow_mod, hodd]
    omega

/-- `Good n` is the same as `3 ∤ φ(n)`. -/
theorem good_iff (n : ℕ) (hn : n ≠ 0) : Good n ↔ ¬ 3 ∣ n.totient := by
  constructor
  · rintro ⟨h9, hp⟩ h3
    rw [Nat.totient_eq_prod_factorization hn, Finsupp.prod,
      Prime.dvd_finsetProd_iff Nat.prime_three.prime] at h3
    obtain ⟨p, hmem, hdvd⟩ := h3
    rw [Nat.support_factorization] at hmem
    have hpp := Nat.prime_of_mem_primeFactors hmem
    have hpn := Nat.dvd_of_mem_primeFactors hmem
    rcases (Nat.Prime.dvd_mul Nat.prime_three).mp hdvd with h | h
    · have h3p := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hpp).mp
        (Nat.prime_three.dvd_of_dvd_pow h)
      subst h3p
      have hk : 1 ≤ n.factorization 3 - 1 := by
        by_contra hk
        rw [show n.factorization 3 - 1 = 0 by omega, pow_zero] at h
        omega
      have h9' := (pow_dvd_pow 3 (by omega : 2 ≤ n.factorization 3)).trans (Nat.ordProj_dvd n 3)
      exact h9 (by simpa using h9')
    · have := hpp.two_le
      exact hp p hpp hpn (by omega)
  · intro h
    by_contra hg
    unfold Good at hg
    rw [not_and_or] at hg
    rcases hg with h9 | hp
    · push Not at h9
      exact h ((by decide : 3 ∣ Nat.totient 9).trans (Nat.totient_dvd_of_dvd h9))
    · push Not at hp
      obtain ⟨p, hpp, hpn, h1⟩ := hp
      have : 3 ∣ p.totient := by
        rw [Nat.totient_prime hpp]; have := hpp.two_le; omega
      exact h (this.trans (Nat.totient_dvd_of_dvd hpn))

/-- **General statement.** If `3 ∤ φ(n)` then `S m n = n^(m-1)` for every `m ≥ 1`. -/
theorem S_eq_of_totient (m : ℕ) (hm : 1 ≤ m) (n : ℕ) (hn : n ≠ 0) (h : ¬ 3 ∣ n.totient) :
    S m n = n ^ (m - 1) :=
  S_eq_of_good m hm n hn ((good_iff n hn).mpr h)

/-- **A087412.** `x³ + y³ ≡ 1 (mod n)` has exactly `n` solutions iff `3 ∤ φ(n)`. -/
theorem A087412 (n : ℕ) (hn : n ≠ 0) : S 2 n = n ↔ ¬ 3 ∣ n.totient := by
  constructor
  · intro h h3
    exact S_ne_of_not_good 2 (Or.inl rfl) n hn (fun hg => (good_iff n hn).mp hg h3)
      (by rw [h]; ring)
  · intro h
    rw [S_eq_of_totient 2 (by norm_num) n hn h]; ring

/-- **A254073 (Marcus's first conjecture).** `x³ + y³ + z³ ≡ 1 (mod n)` has exactly `n²`
solutions iff `3 ∤ φ(n)`. -/
theorem A254073 (n : ℕ) (hn : n ≠ 0) : S 3 n = n ^ 2 ↔ ¬ 3 ∣ n.totient := by
  constructor
  · intro h h3
    exact S_ne_of_not_good 3 (Or.inr rfl) n hn (fun hg => (good_iff n hn).mp hg h3) h
  · exact S_eq_of_totient 3 (by norm_num) n hn

/-- **A254073 (Marcus's second conjecture).** For primes `p ≡ 1 (mod 3)`, `a(p) ≠ p²`. -/
theorem A254073_prime (p : ℕ) (hp : p.Prime) (h : p % 3 = 1) : S 3 p ≠ p ^ 2 :=
  S_prime_ne p hp h 3

/-- **A276919.** `x³ + y³ + z³ + t³ ≡ 1 (mod n)` has exactly `n³` solutions when `3 ∤ φ(n)`. -/
theorem A276919 (n : ℕ) (hn : n ≠ 0) (h : ¬ 3 ∣ n.totient) : S 4 n = n ^ 3 :=
  S_eq_of_totient 4 (by norm_num) n hn h

/-- **A276919, converse.** The count is `n³` only when `3 ∤ φ(n)`. -/
theorem A276919_iff (n : ℕ) (hn : n ≠ 0) : S 4 n = n ^ 3 ↔ ¬ 3 ∣ n.totient := by
  refine ⟨fun h h3 => S4_ne_of_not_good n hn (fun hg => (good_iff n hn).mp hg h3) h,
    A276919 n hn⟩

end CubeSums
