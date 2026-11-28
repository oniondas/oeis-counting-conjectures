import OeisConjectures.A087726

/-!
# A087726: the exact value of `a(p^k)`

R. Israel observed in the OEIS entry that, apparently,
`a(p^k) = (1 + 3p² + 2k(p² - 1) + (-1)^k (p² - 1)) p^(2k-2) / 4` for `k ≥ 1`.
We prove this, via the recursion `a(p^(k+2)) = p⁴ a(p^k) + (p² - 1) p^(2k+2)`.

* A matrix is *primitive* if one of its entries is a unit. Over any commutative ring,
  a primitive `X` has `X² = 0` iff `X = !![a, b; c, -a]` with `a² + bc = 0`
  (`prim_sq_zero_iff`), and these are counted by `primEquiv`.
* Over `ZMod (q² m)`, the square-zero matrices with all entries divisible by `q`
  are in bijection with `Nil (ZMod m) × M₂(ZMod q)` (`card_divisible`).
-/

namespace A087726

open Matrix

section Prim

variable {R : Type*} [CommRing R]

/-- A matrix is primitive if one of its entries is a unit. -/
def Prim (X : Matrix (Fin 2) (Fin 2) R) : Prop := ∃ i j, IsUnit (X i j)

lemma not_isUnit_mul' {x y : R} (hx : ¬ IsUnit x) : ¬ IsUnit (x * y) :=
  fun h => hx (isUnit_of_mul_isUnit_left h)

lemma not_isUnit_of_sq {x y : R} (h : x * x + y = 0) (hy : ¬ IsUnit y) : ¬ IsUnit x := by
  intro hx
  apply hy
  have : y = -(x * x) := by linear_combination h
  rw [this]
  exact (hx.mul hx).neg

lemma prim_sq_zero_iff (X : Matrix (Fin 2) (Fin 2) R) (hX : Prim X) :
    X * X = 0 ↔ X 1 1 = -X 0 0 ∧ X 0 0 * X 0 0 + X 0 1 * X 1 0 = 0 := by
  rw [sq_zero_iff]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨?_, h1⟩
    suffices hs : X 0 0 + X 1 1 = 0 by linear_combination hs
    by_cases hb : IsUnit (X 0 1)
    · exact hb.mul_right_eq_zero.mp (by linear_combination h2)
    by_cases hc : IsUnit (X 1 0)
    · exact hc.mul_right_eq_zero.mp (by linear_combination h3)
    exfalso
    have hbc : ¬ IsUnit (X 0 1 * X 1 0) := not_isUnit_mul' hb
    have ha := not_isUnit_of_sq h1 hbc
    have hd : ¬ IsUnit (X 1 1) :=
      not_isUnit_of_sq (y := X 0 1 * X 1 0) (by linear_combination h4) hbc
    obtain ⟨i, j, hij⟩ := hX
    fin_cases i <;> fin_cases j
    · exact ha hij
    · exact hb hij
    · exact hc hij
    · exact hd hij
  · rintro ⟨hd, h1⟩
    rw [hd]
    exact ⟨h1, by ring, by ring, by linear_combination h1⟩

lemma prim_aux {X : Matrix (Fin 2) (Fin 2) R} (hX : Prim X) (h0 : X * X = 0)
    (hb : ¬ IsUnit (X 0 1)) : ¬ IsUnit (X 0 0) ∧ IsUnit (X 1 0) := by
  obtain ⟨hd, h1⟩ := (prim_sq_zero_iff X hX).mp h0
  have ha : ¬ IsUnit (X 0 0) := not_isUnit_of_sq h1 (not_isUnit_mul' hb)
  refine ⟨ha, ?_⟩
  by_contra hc
  obtain ⟨i, j, hij⟩ := hX
  fin_cases i <;> fin_cases j
  · exact ha hij
  · exact hb hij
  · exact hc hij
  · exact ha (by have := hij.neg; simpa [hd] using this)

lemma mk_sq_zero (x b c : R) (h : x * x + b * c = 0) :
    !![x, b; c, -x] * !![x, b; c, -x] = 0 := by
  rw [sq_zero_iff]
  show x * x + b * c = 0 ∧ x * b + b * -x = 0 ∧ c * x + -x * c = 0 ∧ c * b + -x * -x = 0
  exact ⟨h, by ring, by ring, by linear_combination h⟩

open Classical in
/-- Primitive square-zero matrices `!![a, b; c, -a]`: either `b` is a unit (and `a` is free),
or `b` is not a unit, and then `a` is not a unit and `c` is a unit. -/
noncomputable def primEquiv : {X : Nil R // Prim X.1} ≃
    (Rˣ × R) ⊕ ({x : R // ¬ IsUnit x} × Rˣ) where
  toFun X := if h : IsUnit (X.1.1 0 1) then Sum.inl (h.unit, X.1.1 0 0)
    else Sum.inr (⟨X.1.1 0 0, (prim_aux X.2 X.1.2 h).1⟩, (prim_aux X.2 X.1.2 h).2.unit)
  invFun := Sum.elim
    (fun ux => ⟨⟨!![ux.2, (ux.1 : R); -(ux.2 * ux.2 * ↑ux.1⁻¹), -ux.2],
      mk_sq_zero _ _ _ (by linear_combination (-(ux.2 * ux.2)) * ux.1.mul_inv)⟩,
      ⟨0, 1, ux.1.isUnit⟩⟩)
    (fun xu => ⟨⟨!![xu.1.1, -(xu.1.1 * xu.1.1 * ↑xu.2⁻¹); (xu.2 : R), -xu.1.1],
      mk_sq_zero _ _ _ (by linear_combination (-(xu.1.1 * xu.1.1)) * xu.2.inv_mul)⟩,
      ⟨1, 0, xu.2.isUnit⟩⟩)
  left_inv := by
    rintro ⟨⟨X, h0⟩, hX⟩
    obtain ⟨hd, h1⟩ := (prim_sq_zero_iff X hX).mp h0
    dsimp only
    split_ifs with hb
    · have hinv : X 0 1 * ↑hb.unit⁻¹ = 1 := by
        have := hb.unit.mul_inv; rwa [hb.unit_spec] at this
      apply Subtype.ext; apply Subtype.ext
      ext i j; fin_cases i <;> fin_cases j
      · rfl
      · exact hb.unit_spec
      · show -(X 0 0 * X 0 0 * ↑hb.unit⁻¹) = X 1 0
        linear_combination (-(↑hb.unit⁻¹ : R)) * h1 + X 1 0 * hinv
      · show -X 0 0 = X 1 1
        exact hd.symm
    · have hc := (prim_aux hX h0 hb).2
      have hinv : X 1 0 * ↑hc.unit⁻¹ = 1 := by
        have := hc.unit.mul_inv; rwa [hc.unit_spec] at this
      apply Subtype.ext; apply Subtype.ext
      ext i j; fin_cases i <;> fin_cases j
      · rfl
      · show -(X 0 0 * X 0 0 * ↑hc.unit⁻¹) = X 0 1
        linear_combination (-(↑hc.unit⁻¹ : R)) * h1 + X 0 1 * hinv
      · exact hc.unit_spec
      · show -X 0 0 = X 1 1
        exact hd.symm
  right_inv := by
    rintro (⟨u, x⟩ | ⟨⟨x, hx⟩, u⟩)
    · dsimp only [Sum.elim_inl]
      split
      next h =>
        apply congrArg Sum.inl
        apply Prod.ext
        · apply Units.ext; exact h.unit_spec
        · rfl
      next h => exact absurd u.isUnit h
    · dsimp only [Sum.elim_inr]
      split
      next h =>
        exfalso
        have : ¬ IsUnit (-(x * x * ↑u⁻¹)) := by
          intro h'
          have h'' := h'.neg
          rw [neg_neg, mul_assoc] at h''
          exact not_isUnit_mul' hx h''
        exact this h
      next h =>
        apply congrArg Sum.inr
        apply Prod.ext
        · rfl
        · apply Units.ext; exact IsUnit.unit_spec _

variable [Finite R]

lemma card_nonunits :
    Nat.card {x : R // ¬ IsUnit x} + Nat.card Rˣ = Nat.card R := by
  classical
  have e : Rˣ ≃ {x : R // IsUnit x} :=
    Equiv.mk (fun u : Rˣ => (⟨u, u.isUnit⟩ : {x : R // IsUnit x})) (fun x => x.2.unit)
      (fun u => Units.ext (IsUnit.unit_spec u.isUnit)) (fun x => Subtype.ext (IsUnit.unit_spec x.2))
  rw [Nat.card_congr e, add_comm, ← Nat.card_sum]
  exact Nat.card_congr (Equiv.sumCompl _)

lemma card_prim :
    Nat.card {X : Nil R // Prim X.1} =
      Nat.card Rˣ * (Nat.card R + Nat.card {x : R // ¬ IsUnit x}) := by
  rw [Nat.card_congr primEquiv, Nat.card_sum, Nat.card_prod, Nat.card_prod]
  ring

end Prim

/-- Over `ZMod (q² m)`, the square-zero matrices all of whose entries are divisible by `q`
are exactly the matrices `q (X̂ + m Ẑ)` with `X² = 0` over `ZMod m` and `Z` over `ZMod q`. -/
lemma card_divisible (q m N : ℕ) (hq : 0 < q) (hm : 0 < m) (hN : N = q ^ 2 * m) :
    Nat.card {X : Nil (ZMod N) // ∀ i j, q ∣ (X.1 i j).val} = q ^ 4 * a m := by
  subst hN
  have hm0 : NeZero m := ⟨by omega⟩
  have hq0 : NeZero q := ⟨by omega⟩
  set N := q ^ 2 * m with hN
  have hNz : NeZero N := ⟨by positivity⟩
  let E : ZMod m → ZMod q → ℕ := fun x z => x.val + m * z.val
  have hE : ∀ x z, E x z < q * m := by
    intro x z
    have h1 := ZMod.val_lt x
    have h2 := ZMod.val_lt z
    have : z.val + 1 ≤ q := h2
    simp only [E]; nlinarith
  have hval : ∀ x z, ((q * E x z : ℕ) : ZMod N).val = q * E x z := by
    intro x z
    rw [ZMod.val_natCast_of_lt]
    have := hE x z
    rw [hN]; nlinarith
  let W : Nil (ZMod m) × (Fin 2 → Fin 2 → ZMod q) →
      {X : Nil (ZMod N) // ∀ i j, q ∣ (X.1 i j).val} := fun XZ =>
    ⟨⟨Matrix.of fun i j => ((q * E (XZ.1.1 i j) (XZ.2 i j) : ℕ) : ZMod N), by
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
          ((q ^ 2 * (∑ l, E (XZ.1.1 i l) (XZ.2 i l) * E (XZ.1.1 l j) (XZ.2 l j)) : ℕ) :
            ZMod N) := by
        push_cast
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => by ring
      rw [this, hc, ← mul_assoc, ← hN]
      push_cast
      rw [ZMod.natCast_self, zero_mul]⟩, fun i j => by
        simp only [Matrix.of_apply]
        rw [hval]
        exact dvd_mul_right _ _⟩
  have hinj : Function.Injective W := by
    rintro ⟨X, Z⟩ ⟨X', Z'⟩ h
    have hent : ∀ i j, E (X.1 i j) (Z i j) = E (X'.1 i j) (Z' i j) := by
      intro i j
      have := congrArg (fun Y : {X : Nil (ZMod N) // ∀ i j, q ∣ (X.1 i j).val} =>
        (Y.1.1 i j).val) h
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
    · exact Matrix.ext hx
    · funext i j; exact hz i j
  have hsurj : Function.Surjective W := by
    rintro ⟨⟨X, hX⟩, hdiv⟩
    have hdiv' : ∀ i j, q ∣ (X i j).val := hdiv
    choose t ht using hdiv'
    have htlt : ∀ i j, t i j < m * q := by
      intro i j
      have h1 := ZMod.val_lt (X i j)
      rw [ht, hN] at h1
      have h2 : q * t i j < q * (m * q) := by
        calc q * t i j < q ^ 2 * m := h1
          _ = q * (m * q) := by ring
      exact Nat.lt_of_mul_lt_mul_left h2
    have hXt : ∀ i j, X i j = ((q * t i j : ℕ) : ZMod N) := by
      intro i j; rw [← ht, ZMod.natCast_zmod_val]
    have hY : (Matrix.of fun i j => ((t i j : ℕ) : ZMod m)) *
        (Matrix.of fun i j => ((t i j : ℕ) : ZMod m)) = 0 := by
      ext i j
      have hX' := congrFun (congrFun hX i) j
      simp only [Matrix.mul_apply, Matrix.zero_apply, Matrix.of_apply] at hX' ⊢
      simp_rw [hXt] at hX'
      have h1 : N ∣ q ^ 2 * ∑ l, t i l * t l j := by
        rw [← ZMod.natCast_eq_zero_iff, ← hX']
        push_cast
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => by ring
      rw [hN] at h1
      have h2 : m ∣ ∑ l, t i l * t l j := Nat.dvd_of_mul_dvd_mul_left (by positivity) h1
      have h3 := (ZMod.natCast_eq_zero_iff _ m).mpr h2
      push_cast at h3
      exact h3
    refine ⟨(⟨Matrix.of fun i j => ((t i j : ℕ) : ZMod m), hY⟩,
      fun i j => ((t i j / m : ℕ) : ZMod q)), ?_⟩
    apply Subtype.ext; apply Subtype.ext
    ext i j
    simp only [W, Matrix.of_apply, E]
    rw [hXt, ZMod.val_natCast, ZMod.val_natCast,
      Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (htlt i j)), Nat.mod_add_div]
  have := Nat.card_eq_of_bijective W ⟨hinj, hsurj⟩
  rw [← this, Nat.card_prod, Nat.card_fun, Nat.card_fun, Nat.card_zmod,
    Nat.card_eq_fintype_card (α := Fin 2), Fintype.card_fin]
  unfold a
  ring

/-- In `ZMod (p^n)` (`n ≥ 1`), `x` is a unit iff `p ∤ x`. -/
lemma isUnit_iff_not_dvd {p : ℕ} (hp : p.Prime) {n : ℕ} (hn : 0 < n) (x : ZMod (p ^ n)) :
    IsUnit x ↔ ¬ p ∣ x.val := by
  have : NeZero (p ^ n) := ⟨pow_ne_zero _ hp.ne_zero⟩
  conv_lhs => rw [← ZMod.natCast_zmod_val x]
  rw [ZMod.isUnit_iff_coprime, Nat.coprime_pow_right_iff hn, Nat.coprime_comm,
    hp.coprime_iff_not_dvd]

/-- The recursion `a(p^(k+2)) = p⁴ a(p^k) + (p² - 1) p^(2k+2)`. -/
lemma a_rec {p : ℕ} (hp : p.Prime) (k : ℕ) :
    a (p ^ (k + 2)) = p ^ 4 * a (p ^ k) + (p ^ 2 - 1) * p ^ (2 * k + 2) := by
  classical
  set R := ZMod (p ^ (k + 2))
  have : NeZero (p ^ (k + 2)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hsplit : a (p ^ (k + 2)) =
      Nat.card {X : Nil R // Prim X.1} + Nat.card {X : Nil R // ¬ Prim X.1} := by
    unfold a
    rw [← Nat.card_sum]
    exact (Nat.card_congr (Equiv.sumCompl _)).symm
  have hnp : Nat.card {X : Nil R // ¬ Prim X.1} = p ^ 4 * a (p ^ k) := by
    rw [← card_divisible p (p ^ k) (p ^ (k + 2)) hp.pos (pow_pos hp.pos k) (by ring)]
    refine Nat.card_congr (Equiv.subtypeEquivRight fun X => ?_)
    simp only [Prim, not_exists, isUnit_iff_not_dvd hp (by omega : 0 < k + 2), not_not]
  have hu : Nat.card Rˣ = p ^ (k + 1) * (p - 1) := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime_pow_succ hp]
  have hn : Nat.card R = p ^ (k + 2) := Nat.card_zmod _
  have hc := card_nonunits (R := R)
  rw [hsplit, hnp, card_prim, hu, hn]
  rw [hu, hn] at hc
  obtain ⟨r, rfl⟩ : ∃ r, p = r + 1 := ⟨p - 1, by have := hp.pos; omega⟩
  have hc' : Nat.card {x : R // ¬ IsUnit x} = (r + 1) ^ (k + 1) := by
    have : (r + 1) ^ (k + 2) = (r + 1) ^ (k + 1) * r + (r + 1) ^ (k + 1) := by ring
    simp only [Nat.add_sub_cancel] at hc
    omega
  have hs : (r + 1) ^ 2 - 1 = r * (r + 2) := Nat.sub_eq_of_eq_add (by ring)
  rw [hc', hs, Nat.add_sub_cancel]
  ring

/-- **A087726, prime powers.** `a(p^k) = p^(4⌊k/2⌋) + ⌈k/2⌉ (p² - 1) p^(2k-2)`. -/
theorem a_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) :
    a (p ^ k) = p ^ (4 * (k / 2)) + (k + 1) / 2 * (p ^ 2 - 1) * p ^ (2 * k - 2) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k with
    | 0 => simp [a_one]
    | 1 =>
      have : 1 ≤ p ^ 2 := Nat.one_le_pow _ _ hp.pos
      simp [a_prime hp]
      omega
    | k + 2 =>
      rw [a_rec hp, ih k (by omega)]
      have e1 : (k + 2) / 2 = k / 2 + 1 := by omega
      have e2 : (k + 2 + 1) / 2 = (k + 1) / 2 + 1 := by omega
      have e3 : 2 * (k + 2) - 2 = 2 * k + 2 := by omega
      have hT : p ^ 4 * p ^ (2 * k - 2) * ((k + 1) / 2) = p ^ (2 * k + 2) * ((k + 1) / 2) := by
        rcases Nat.eq_zero_or_pos k with rfl | hk
        · simp
        · rw [← pow_add]; congr 2; omega
      rw [e1, e2, e3]
      generalize p ^ 2 - 1 = s at *
      calc p ^ 4 * (p ^ (4 * (k / 2)) + (k + 1) / 2 * s * p ^ (2 * k - 2)) + s * p ^ (2 * k + 2)
          = p ^ (4 * (k / 2 + 1)) + s * (p ^ 4 * p ^ (2 * k - 2) * ((k + 1) / 2))
              + s * p ^ (2 * k + 2) := by ring
        _ = p ^ (4 * (k / 2 + 1)) + ((k + 1) / 2 + 1) * s * p ^ (2 * k + 2) := by
              rw [hT]; ring

/-- **A087726, R. Israel's formula.** For `k ≥ 1`,
`4 a(p^k) = (1 + 3p² + 2k(p² - 1) + (-1)^k (p² - 1)) p^(2k-2)`. -/
theorem israel {p : ℕ} (hp : p.Prime) (k : ℕ) (hk : 1 ≤ k) :
    (4 * a (p ^ k) : ℤ) =
      (1 + 3 * p ^ 2 + 2 * k * (p ^ 2 - 1) + (-1) ^ k * (p ^ 2 - 1)) * p ^ (2 * k - 2) := by
  rw [a_prime_pow hp]
  have hp1 : 1 ≤ p ^ 2 := Nat.one_le_pow _ _ hp.pos
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' k
  · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    have e1 : 2 * (i + 1) / 2 = i + 1 := by omega
    have e2 : (2 * (i + 1) + 1) / 2 = i + 1 := by omega
    have e3 : 2 * (2 * (i + 1)) - 2 = 4 * i + 2 := by omega
    have e4 : ((-1 : ℤ)) ^ (2 * (i + 1)) = 1 := by rw [pow_mul]; simp
    rw [e1, e2, e3, e4]
    push_cast [Nat.cast_sub hp1]
    ring
  · have e1 : (2 * j + 1) / 2 = j := by omega
    have e2 : (2 * j + 1 + 1) / 2 = j + 1 := by omega
    have e3 : 2 * (2 * j + 1) - 2 = 4 * j := by omega
    have e4 : ((-1 : ℤ)) ^ (2 * j + 1) = -1 := by rw [pow_succ, pow_mul]; simp
    rw [e1, e2, e3, e4]
    push_cast [Nat.cast_sub hp1]
    ring

end A087726
