import Mathlib

/-!
# A087726: square-zero `2 × 2` matrices over `ZMod n`

`a(n)` is the number of `X ∈ M₂(ℤ/nℤ)` with `X² = 0`.
Conjecture (B. Branman, 2013): `a(n) = n²` iff `n` is squarefree.
We prove this, together with `a(n) ≥ n²` for all `n ≥ 1`.
-/

namespace A087726

open Matrix

/-- Square-zero `2 × 2` matrices over `R`. -/
abbrev Nil (R : Type*) [Ring R] := {X : Matrix (Fin 2) (Fin 2) R // X * X = 0}

/-- `a(n)`. -/
noncomputable def a (n : ℕ) : ℕ := Nat.card (Nil (ZMod n))

lemma card_congr {R S : Type*} [Ring R] [Ring S] (e : R ≃+* S) :
    Nat.card (Nil R) = Nat.card (Nil S) := by
  refine Nat.card_congr (e.mapMatrix.toEquiv.subtypeEquiv fun X => ?_)
  change X * X = 0 ↔ e.mapMatrix X * e.mapMatrix X = 0
  rw [← map_mul, map_eq_zero_iff _ e.mapMatrix.injective]

universe u in
lemma card_prod (R S : Type u) [Ring R] [Ring S] :
    Nat.card (Nil (R × S)) = Nat.card (Nil R) * Nat.card (Nil S) := by
  rw [← Nat.card_prod]
  refine Nat.card_congr (((prodRingEquiv (Fin 2) R S).toEquiv.subtypeEquiv
    (q := fun Y => Y.1 * Y.1 = 0 ∧ Y.2 * Y.2 = 0) fun X => ?_).trans
    (Equiv.subtypeProdEquivProd (p := fun X : Matrix (Fin 2) (Fin 2) R => X * X = 0)
      (q := fun X : Matrix (Fin 2) (Fin 2) S => X * X = 0)))
  change X * X = 0 ↔ _
  have h : prodRingEquiv (Fin 2) R S (X * X) =
      prodRingEquiv (Fin 2) R S X * prodRingEquiv (Fin 2) R S X := map_mul _ _ _
  rw [← map_eq_zero_iff _ (prodRingEquiv (Fin 2) R S).injective, h, Prod.ext_iff]
  simp only [RingEquiv.toEquiv_eq_coe, EquivLike.coe_coe, Prod.fst_mul, Prod.snd_mul,
    Prod.fst_zero, Prod.snd_zero]

/-- Multiplicativity of `a`. -/
lemma a_mul {m n : ℕ} (h : m.Coprime n) : a (m * n) = a m * a n := by
  unfold a
  rw [card_congr (ZMod.chineseRemainder h), card_prod]

lemma a_one : a 1 = 1 := by
  unfold a
  rw [Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun x y => Subtype.ext (Subsingleton.elim _ _)⟩, ⟨⟨0, by simp⟩⟩⟩

lemma sq_zero_iff {R : Type*} [CommRing R] (X : Matrix (Fin 2) (Fin 2) R) :
    X * X = 0 ↔ X 0 0 * X 0 0 + X 0 1 * X 1 0 = 0 ∧ X 0 0 * X 0 1 + X 0 1 * X 1 1 = 0 ∧
      X 1 0 * X 0 0 + X 1 1 * X 1 0 = 0 ∧ X 1 0 * X 0 1 + X 1 1 * X 1 1 = 0 := by
  rw [← Matrix.ext_iff]
  simp only [Fin.forall_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.zero_apply]
  tauto

/-- Over a field, the square-zero matrices are in bijection with `F × F`. -/
noncomputable def nilEquivField (F : Type*) [Field F] [DecidableEq F] : Nil F ≃ F × F where
  toFun X := if X.1 0 1 ≠ 0 then (X.1 0 0, X.1 0 1) else (X.1 1 0, 0)
  invFun uv := if h : uv.2 ≠ 0 then
      ⟨!![uv.1, uv.2; -uv.1 ^ 2 / uv.2, -uv.1], by
        rw [sq_zero_iff]; simp; field_simp; ring_nf; simp⟩
    else ⟨!![0, 0; uv.1, 0], by rw [sq_zero_iff]; simp⟩
  left_inv X := by
    obtain ⟨X, hX⟩ := X
    have h := (sq_zero_iff X).mp hX
    obtain ⟨h1, h2, h3, h4⟩ := h
    by_cases hb : X 0 1 = 0
    · have ha : X 0 0 = 0 := by simpa [hb] using h1
      have hd : X 1 1 = 0 := by simpa [hb] using h4
      simp only [hb, ne_eq, not_true_eq_false, ↓reduceIte, ↓reduceDIte]
      apply Subtype.ext
      ext i j; fin_cases i <;> fin_cases j <;> simp [ha, hb, hd]
    · have hsum : X 0 0 + X 1 1 = 0 := by
        have : X 0 1 * (X 0 0 + X 1 1) = 0 := by linear_combination h2
        exact (mul_eq_zero.mp this).resolve_left hb
      have hc : X 1 0 = -X 0 0 ^ 2 / X 0 1 := by
        field_simp; linear_combination h1
      simp only [ne_eq, hb, not_false_eq_true, ↓reduceIte, ↓reduceDIte]
      apply Subtype.ext
      ext i j; fin_cases i <;> fin_cases j <;> simp [hc]
      linear_combination (-1 : F) * hsum
  right_inv uv := by
    obtain ⟨u, v⟩ := uv
    by_cases hv : v = 0
    · subst hv; simp
    · simp [hv]

lemma a_prime {p : ℕ} (hp : p.Prime) : a p = p ^ 2 := by
  have := Fact.mk hp
  classical
  unfold a
  rw [Nat.card_congr (nilEquivField (ZMod p)), Nat.card_prod, Nat.card_zmod, sq]

/-- The key lifting inequality: `q⁴ a(m) + 1 ≤ a(q² m)` for `q ≥ 2`, `m ≥ 1`. -/
lemma lift_le (q m : ℕ) (hq : 2 ≤ q) (hm : 1 ≤ m) : q ^ 4 * a m + 1 ≤ a (q ^ 2 * m) := by
  have hm0 : NeZero m := ⟨by omega⟩
  have hq0 : NeZero q := ⟨by omega⟩
  set N := q ^ 2 * m with hN
  have hN1 : 1 < N := by
    have : 4 ≤ q ^ 2 := by nlinarith
    nlinarith
  have hNz : NeZero N := ⟨by omega⟩
  have hfact : Fact (1 < N) := ⟨hN1⟩
  -- the entrywise lift
  let E : ZMod m → ZMod q → ℕ := fun x z => x.val + m * z.val
  have hE : ∀ x z, E x z < q * m := by
    intro x z
    have h1 := ZMod.val_lt x
    have h2 := ZMod.val_lt z
    have : z.val + 1 ≤ q := h2
    simp only [E]; nlinarith
  let W : Nil (ZMod m) × (Fin 2 → Fin 2 → ZMod q) → Nil (ZMod N) := fun XZ =>
    ⟨Matrix.of fun i j => ((q * E (XZ.1.1 i j) (XZ.2 i j) : ℕ) : ZMod N), by
      ext i j
      simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply]
      have hX := congrFun (congrFun XZ.1.2 i) j
      simp only [Matrix.mul_apply, Matrix.zero_apply] at hX
      have hdiv : m ∣ ∑ l, E (XZ.1.1 i l) (XZ.2 i l) * E (XZ.1.1 l j) (XZ.2 l j) := by
        rw [← ZMod.natCast_eq_zero_iff]
        push_cast
        simp only [E, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero,
          ZMod.natCast_val, ZMod.cast_id', id]
        exact hX
      obtain ⟨c, hc⟩ := hdiv
      have : (∑ l, ((q * E (XZ.1.1 i l) (XZ.2 i l) : ℕ) : ZMod N) *
          ((q * E (XZ.1.1 l j) (XZ.2 l j) : ℕ) : ZMod N)) =
          ((q ^ 2 * (∑ l, E (XZ.1.1 i l) (XZ.2 i l) * E (XZ.1.1 l j) (XZ.2 l j)) : ℕ) : ZMod N) := by
        push_cast
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => by ring
      rw [this, hc, ← mul_assoc, ← hN]
      push_cast
      rw [ZMod.natCast_self, zero_mul]⟩
  let N0 : Nil (ZMod N) := ⟨!![0, 1; 0, 0], by rw [sq_zero_iff]; simp⟩
  let G : (Nil (ZMod m) × (Fin 2 → Fin 2 → ZMod q)) ⊕ Unit → Nil (ZMod N) :=
    Sum.elim W (fun _ => N0)
  have hval : ∀ x z, ((q * E x z : ℕ) : ZMod N).val = q * E x z := by
    intro x z
    rw [ZMod.val_natCast_of_lt]
    have := hE x z
    rw [hN]; nlinarith
  have hinj : Function.Injective G := by
    rintro (⟨X, Z⟩ | _) (⟨X', Z'⟩ | _) h
    · simp only [G, Sum.elim_inl] at h
      have hent : ∀ i j, E (X.1 i j) (Z i j) = E (X'.1 i j) (Z' i j) := by
        intro i j
        have := congrArg (fun Y : Nil (ZMod N) => (Y.1 i j).val) h
        simp only [W, Matrix.of_apply] at this
        rw [hval, hval] at this
        exact Nat.eq_of_mul_eq_mul_left (by omega) this
      have hx : ∀ i j, X.1 i j = X'.1 i j := by
        intro i j
        have := congrArg (· % m) (hent i j)
        simp only [E, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ZMod.val_lt _)] at this
        exact ZMod.val_injective _ this
      have hz : ∀ i j, Z i j = Z' i j := by
        intro i j
        have := congrArg (· / m) (hent i j)
        simp only [E] at this
        rw [Nat.add_mul_div_left _ _ (by omega), Nat.add_mul_div_left _ _ (by omega),
          Nat.div_eq_of_lt (ZMod.val_lt _), Nat.div_eq_of_lt (ZMod.val_lt _)] at this
        exact ZMod.val_injective _ (by simpa using this)
      congr 1
      ext1
      · exact Subtype.ext (Matrix.ext hx)
      · funext i j; exact hz i j
    · exfalso
      simp only [G, Sum.elim_inl, Sum.elim_inr] at h
      have := congrArg (fun Y : Nil (ZMod N) => (Y.1 0 1).val) h
      simp only [W, N0, Matrix.of_apply] at this
      rw [hval] at this
      simp [ZMod.val_one] at this
      exact absurd this.1 (by omega)
    · exfalso
      simp only [G, Sum.elim_inl, Sum.elim_inr] at h
      have := congrArg (fun Y : Nil (ZMod N) => (Y.1 0 1).val) h
      simp only [W, N0, Matrix.of_apply] at this
      rw [hval] at this
      simp [ZMod.val_one] at this
      have h' : q ∣ 1 := ⟨_, this⟩
      have := Nat.le_of_dvd one_pos h'
      omega
    · rfl
  have hfin : Finite (Nil (ZMod N)) := Subtype.finite
  have := Nat.card_le_card_of_injective G hinj
  rw [Nat.card_sum, Nat.card_prod, Nat.card_fun, Nat.card_fun, Nat.card_zmod,
    Nat.card_eq_fintype_card (α := Unit), Fintype.card_unit,
    Nat.card_eq_fintype_card (α := Fin 2), Fintype.card_fin] at this
  unfold a
  calc q ^ 4 * Nat.card (Nil (ZMod m)) + 1 = Nat.card (Nil (ZMod m)) * (q ^ 2) ^ 2 + 1 := by
        ring
    _ ≤ _ := this

lemma a_squarefree : ∀ n : ℕ, Squarefree n → a n = n ^ 2 := by
  intro n
  induction n using Nat.recOnPosPrimePosCoprime with
  | prime_pow p k hp hk =>
    intro hsq
    have hk1 : k = 1 := by
      by_contra hne
      have : p * p ∣ p ^ k := by
        rw [← pow_two]; exact pow_dvd_pow p (by omega)
      exact hp.one_lt.ne' (Nat.isUnit_iff.mp (hsq p this))
    subst hk1
    rw [pow_one, a_prime hp]
  | zero => intro h; exact absurd h not_squarefree_zero
  | one => intro; simp [a_one]
  | coprime x y _ _ hxy ihx ihy =>
    intro hsq
    rw [a_mul hxy, ihx (Squarefree.of_mul_left hsq), ihy (Squarefree.of_mul_right hsq)]
    ring

lemma a_lower : ∀ n : ℕ, n ≠ 0 → n ^ 2 ≤ a n ∧ (¬ Squarefree n → n ^ 2 < a n) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    by_cases hsq : Squarefree n
    · exact ⟨(a_squarefree n hsq).ge, fun h => absurd hsq h⟩
    · obtain ⟨q, hq, hqn⟩ : ∃ q, Nat.Prime q ∧ q * q ∣ n := by
        by_contra hc
        push Not at hc
        exact hsq (Nat.squarefree_iff_prime_squarefree.mpr hc)
      obtain ⟨m, rfl⟩ := hqn
      have hq2 : 2 ≤ q := hq.two_le
      have hm : m ≠ 0 := by rintro rfl; simp at hn
      have hmn : m < q * q * m := by
        have : 4 ≤ q * q := by nlinarith
        have : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
        nlinarith
      have h1 := (ih m hmn hm).1
      have h2 := lift_le q m hq2 (Nat.one_le_iff_ne_zero.mpr hm)
      rw [← pow_two] at *
      have : (q ^ 2 * m) ^ 2 < a (q ^ 2 * m) := by
        calc (q ^ 2 * m) ^ 2 = q ^ 4 * m ^ 2 := by ring
          _ < q ^ 4 * a m + 1 := by
            have := Nat.mul_le_mul_left (q ^ 4) h1
            omega
          _ ≤ _ := h2
      exact ⟨this.le, fun _ => this⟩

/-- **A087726 (Branman's conjecture).** For `n ≥ 1`, the number of `X ∈ M₂(ℤ/nℤ)` with
`X² = 0` equals `n²` iff `n` is squarefree. -/
theorem a_eq_sq_iff (n : ℕ) (hn : n ≠ 0) : a n = n ^ 2 ↔ Squarefree n := by
  constructor
  · intro h
    by_contra hsq
    have := (a_lower n hn).2 hsq
    omega
  · exact a_squarefree n

end A087726
