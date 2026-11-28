import Mathlib

/-!
# A227781: the level (stufe) of `ZMod n`

`a(n)` is the least number of squares summing to `-1` modulo `n`.
Conjecture (OEIS): `a(n) = 4 ↔ 8 ∣ n` and `a(n) = 3 ↔ n ≡ 4 (mod 8)`.
-/

namespace A227781

/-- `-1` is a sum of `s` squares in `ZMod n`. -/
def IsSumSq (n s : ℕ) : Prop := ∃ x : Fin s → ZMod n, ∑ i, x i ^ 2 = -1

lemma IsSumSq.succ {n s : ℕ} (h : IsSumSq n s) : IsSumSq n (s + 1) := by
  obtain ⟨x, hx⟩ := h
  exact ⟨Fin.cons 0 x, by simp [Fin.sum_univ_succ, hx]⟩

lemma IsSumSq.mono {n s t : ℕ} (h : IsSumSq n s) (hst : s ≤ t) : IsSumSq n t := by
  induction hst with
  | refl => exact h
  | step _ ih => exact ih.succ

/-- Lagrange: `-1` is always a sum of four squares mod `n`. -/
lemma isSumSq_four (n : ℕ) [NeZero n] : IsSumSq n 4 := by
  obtain ⟨a, b, c, d, h⟩ := Nat.sum_four_squares (n - 1)
  refine ⟨![a, b, c, d], ?_⟩
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
  have : ((n - 1 : ℕ) : ZMod n) = -1 := by
    rw [Nat.cast_sub hn, ZMod.natCast_self]; ring
  rw [← this, ← h]
  simp [Fin.sum_univ_four]

lemma not_isSumSq_three {n : ℕ} (h : 8 ∣ n) : ¬ IsSumSq n 3 := by
  rintro ⟨x, hx⟩
  have key : ∀ a b c : ZMod 8, a ^ 2 + b ^ 2 + c ^ 2 ≠ -1 := by decide
  apply key (ZMod.castHom h (ZMod 8) (x 0)) (ZMod.castHom h (ZMod 8) (x 1))
    (ZMod.castHom h (ZMod 8) (x 2))
  have := congrArg (ZMod.castHom h (ZMod 8)) hx
  simp only [map_neg, map_one, Fin.sum_univ_three] at this
  rw [map_add, map_add, map_pow, map_pow, map_pow] at this
  exact this

lemma not_isSumSq_two {n : ℕ} (h : 4 ∣ n) : ¬ IsSumSq n 2 := by
  rintro ⟨x, hx⟩
  have key : ∀ a b : ZMod 4, a ^ 2 + b ^ 2 ≠ -1 := by decide
  apply key (ZMod.castHom h (ZMod 4) (x 0)) (ZMod.castHom h (ZMod 4) (x 1))
  have := congrArg (ZMod.castHom h (ZMod 4)) hx
  simp only [map_neg, map_one, Fin.sum_univ_two] at this
  rw [map_add, map_pow, map_pow] at this
  exact this

/-- For odd `m` there is a prime `p ≡ 1 (mod 4)` with `2m ∣ p + 1`
(Dirichlet, residue class `2m - 1 (mod 4m)`). -/
lemma exists_prime (m : ℕ) (hm : Odd m) :
    ∃ p : ℕ, p.Prime ∧ p % 4 = 1 ∧ 2 * m ∣ p + 1 := by
  have hm0 : m ≠ 0 := by rintro rfl; simp at hm
  have hcop : IsCoprime (2 * (m : ℤ) - 1) ((4 * m : ℕ) : ℤ) :=
    ⟨-(2 * m + 1), m, by push_cast; ring⟩
  obtain ⟨p, -, hp, hpm⟩ :=
    Nat.forall_exists_prime_gt_and_zmodEq 0 (by omega : 4 * m ≠ 0) hcop
  obtain ⟨j, rfl⟩ := hm
  have h1 : (4 * ((2 * j + 1 : ℕ) : ℤ)) ∣ (p : ℤ) - (2 * (2 * j + 1 : ℕ) - 1) :=
    by simpa using (Int.ModEq.dvd hpm.symm)
  obtain ⟨t, ht⟩ := h1
  refine ⟨p, hp, ?_, ?_⟩
  · have : (p : ℤ) = 4 * ((2 * j + 1) * t + j) + 1 := by push_cast at ht; linarith
    omega
  · have : ((p + 1 : ℕ) : ℤ) = (2 * (2 * j + 1 : ℕ) : ℕ) * (2 * t + 1) := by
      push_cast at ht ⊢; linarith
    exact Int.natCast_dvd_natCast.mp ⟨_, this⟩

/-- If `4 ∤ n` then `-1` is a sum of two squares mod `n`. -/
lemma isSumSq_two {n : ℕ} [NeZero n] (h : ¬ 4 ∣ n) : IsSumSq n 2 := by
  obtain ⟨m, hm, hnm⟩ : ∃ m, Odd m ∧ n ∣ 2 * m := by
    rcases Nat.even_or_odd n with ⟨k, hk⟩ | hn
    · refine ⟨k, ?_, ⟨1, by omega⟩⟩
      rcases Nat.even_or_odd k with ⟨l, hl⟩ | hk'
      · exact absurd ⟨l, by omega⟩ h
      · exact hk'
    · exact ⟨n, hn, dvd_mul_left _ _⟩
  obtain ⟨p, hp, hp4, hpm⟩ := exists_prime m hm
  have := Fact.mk hp
  obtain ⟨a, b, hab⟩ := Nat.Prime.sq_add_sq (p := p) (by omega)
  refine ⟨![a, b], ?_⟩
  have : ((p + 1 : ℕ) : ZMod n) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr (hnm.trans hpm)
  rw [← hab] at this
  simp [Fin.sum_univ_two]
  push_cast at this
  linear_combination this

/-- If `n ≡ 4 (mod 8)` then `-1` is a sum of three squares mod `n`. -/
lemma isSumSq_three {n : ℕ} (h : n % 8 = 4) : IsSumSq n 3 := by
  obtain ⟨m, hm, rfl⟩ : ∃ m, Odd m ∧ n = 4 * m := ⟨n / 4, ⟨n / 8, by omega⟩, by omega⟩
  obtain ⟨p, hp, hp4, hpm⟩ := exists_prime m hm
  have := Fact.mk hp
  obtain ⟨a, b, hab⟩ := Nat.Prime.sq_add_sq (p := p) (by omega)
  refine ⟨![(a : ZMod (4 * m)) + b, (a : ZMod (4 * m)) - b, 1], ?_⟩
  have : ((2 * (p + 1) : ℕ) : ZMod (4 * m)) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr (by
      obtain ⟨c, hc⟩ := hpm; exact ⟨c, by rw [hc]; ring⟩)
  rw [← hab] at this
  simp [Fin.sum_univ_three]
  push_cast at this
  linear_combination this

open Classical in
/-- The level `a(n)` of `ZMod n`: least `s` with `-1` a sum of `s` squares. -/
noncomputable def stufe (n : ℕ) [NeZero n] : ℕ :=
  Nat.find (⟨4, isSumSq_four n⟩ : ∃ s, IsSumSq n s)

lemma stufe_le_iff (n : ℕ) [NeZero n] (s : ℕ) : stufe n ≤ s ↔ IsSumSq n s := by
  classical
  unfold stufe
  rw [Nat.find_le_iff]
  exact ⟨fun ⟨t, hts, ht⟩ => ht.mono hts, fun h => ⟨s, le_rfl, h⟩⟩

theorem stufe_le_four (n : ℕ) [NeZero n] : stufe n ≤ 4 :=
  (stufe_le_iff n 4).mpr (isSumSq_four n)

theorem stufe_le_two {n : ℕ} [NeZero n] (h : ¬ 4 ∣ n) : stufe n ≤ 2 :=
  (stufe_le_iff n 2).mpr (isSumSq_two h)

/-- **A227781, first part.** `a(n) = 4` iff `8 ∣ n`. -/
theorem stufe_eq_four_iff (n : ℕ) [NeZero n] : stufe n = 4 ↔ 8 ∣ n := by
  constructor
  · intro h
    by_contra h8
    by_cases h4 : 4 ∣ n
    · have : stufe n ≤ 3 := (stufe_le_iff n 3).mpr (isSumSq_three (by omega))
      omega
    · have := stufe_le_two h4
      omega
  · intro h8
    have h1 := stufe_le_four n
    have h2 : ¬ stufe n ≤ 3 := fun h => not_isSumSq_three h8 ((stufe_le_iff n 3).mp h)
    omega

/-- **A227781, second part.** `a(n) = 3` iff `n ≡ 4 (mod 8)`. -/
theorem stufe_eq_three_iff (n : ℕ) [NeZero n] : stufe n = 3 ↔ n % 8 = 4 := by
  constructor
  · intro h
    by_contra h84
    by_cases h8 : 8 ∣ n
    · have := (stufe_eq_four_iff n).mpr h8; omega
    · by_cases h4 : 4 ∣ n
      · omega
      · have := stufe_le_two h4; omega
  · intro h
    have h1 : stufe n ≤ 3 := (stufe_le_iff n 3).mpr (isSumSq_three h)
    have h2 : ¬ stufe n ≤ 2 :=
      fun h' => not_isSumSq_two (by omega : 4 ∣ n) ((stufe_le_iff n 2).mp h')
    omega

end A227781
