import Mathlib

/-!
# A087412: solutions of `x^3 + y^3 ≡ 1 (mod 3^e)`

Conjecture (A. Howroyd, 2018): `a(3^e) = 2 · 3^e` for `e > 1`.
-/

namespace A087412

open Finset

/-- Indicator of `3^k ∣ x^3 + y^3 - 1`. -/
def ind (k x y : ℕ) : ℕ := if (3 : ℤ) ^ k ∣ (x : ℤ) ^ 3 + (y : ℤ) ^ 3 - 1 then 1 else 0

/-- Number of `(x, y) ∈ [0, 3^j)^2` with `x^3 + y^3 ≡ 1 (mod 3^k)`. -/
def F (k j : ℕ) : ℕ := ∑ x ∈ range (3 ^ j), ∑ y ∈ range (3 ^ j), ind k x y

lemma sum_range_three_mul (a : ℕ) (g : ℕ → ℕ) :
    ∑ x ∈ range (3 * a), g x = ∑ x ∈ range a, ∑ s ∈ range 3, g (x + a * s) := by
  rw [show 3 * a = a + a + a by ring, sum_range_add, sum_range_add]
  simp only [sum_range_succ, sum_range_zero, zero_add, sum_add_distrib, mul_zero, add_zero,
    mul_one]
  refine congrArg₂ _ (congrArg₂ _ rfl ?_) ?_ <;>
    exact sum_congr rfl fun x _ => by ring_nf

lemma F_succ (k j : ℕ) :
    F k (j + 1) = ∑ x ∈ range (3 ^ j), ∑ y ∈ range (3 ^ j),
      ∑ s ∈ range 3, ∑ t ∈ range 3, ind k (x + 3 ^ j * s) (y + 3 ^ j * t) := by
  unfold F
  have h1 : ∀ x, ∑ y ∈ range (3 * 3 ^ j), ind k x y =
      ∑ y ∈ range (3 ^ j), ∑ t ∈ range 3, ind k x (y + 3 ^ j * t) :=
    fun x => sum_range_three_mul _ _
  simp_rw [pow_succ', h1]
  rw [sum_range_three_mul (3 ^ j)
    (fun x => ∑ y ∈ range (3 ^ j), ∑ t ∈ range 3, ind k x (y + 3 ^ j * t))]
  exact sum_congr rfl fun x _ => sum_comm

/-- `(x + 3^e s)^3 ≡ x^3 + 3^{e+1} x^2 s (mod 3^{e+2})` for `e ≥ 1`; we record the remainder. -/
lemma cube_expand (e : ℕ) (he : 1 ≤ e) (x s : ℤ) :
    ∃ r : ℤ, (x + 3 ^ e * s) ^ 3 = x ^ 3 + 3 ^ (e + 1) * (x ^ 2 * s) + 3 ^ (e + 2) * r := by
  obtain ⟨d, rfl⟩ : ∃ d, e = d + 1 := ⟨e - 1, by omega⟩
  refine ⟨3 ^ d * x * s ^ 2 + 3 ^ (2 * d) * s ^ 3, ?_⟩
  ring

lemma ind_lift_same (e : ℕ) (he : 1 ≤ e) (x y s t : ℕ) :
    ind (e + 1) (x + 3 ^ e * s) (y + 3 ^ e * t) = ind (e + 1) x y := by
  unfold ind
  obtain ⟨r1, h1⟩ := cube_expand e he x s
  obtain ⟨r2, h2⟩ := cube_expand e he y t
  push_cast
  rw [h1, h2]
  have : (x : ℤ) ^ 3 + 3 ^ (e + 1) * (x ^ 2 * s) + 3 ^ (e + 2) * r1 +
      ((y : ℤ) ^ 3 + 3 ^ (e + 1) * (y ^ 2 * t) + 3 ^ (e + 2) * r2) - 1 =
      ((x : ℤ) ^ 3 + y ^ 3 - 1) + 3 ^ (e + 1) * (x ^ 2 * s + y ^ 2 * t + 3 * (r1 + r2)) := by
    ring
  rw [this]
  congr 1
  exact propext (dvd_add_left (dvd_mul_right _ _))

/-- Counting solutions of a linear congruence `u + X s + Y t ≡ 0 (mod 3)`. -/
lemma count_mod_three (U X Y : ZMod 3) (h : ¬ (X = 0 ∧ Y = 0)) :
    (∑ s ∈ range 3, ∑ t ∈ range 3,
      if U + X ^ 2 * (s : ZMod 3) + Y ^ 2 * (t : ZMod 3) = 0 then 1 else 0) = 3 := by
  simp only [sum_range_succ, sum_range_zero]
  revert U X Y
  decide

lemma ind_lift_count (e : ℕ) (he : 1 ≤ e) (x y : ℕ) :
    ∑ s ∈ range 3, ∑ t ∈ range 3, ind (e + 2) (x + 3 ^ e * s) (y + 3 ^ e * t) =
      3 * ind (e + 1) x y := by
  have key : ∀ s t : ℕ, ((3 : ℤ) ^ (e + 2) ∣ ((x + 3 ^ e * s : ℕ) : ℤ) ^ 3 +
      ((y + 3 ^ e * t : ℕ) : ℤ) ^ 3 - 1) ↔
      (3 : ℤ) ^ (e + 2) ∣ ((x : ℤ) ^ 3 + y ^ 3 - 1) + 3 ^ (e + 1) * (x ^ 2 * s + y ^ 2 * t) := by
    intro s t
    obtain ⟨r1, h1⟩ := cube_expand e he x s
    obtain ⟨r2, h2⟩ := cube_expand e he y t
    push_cast
    rw [h1, h2]
    have : (x : ℤ) ^ 3 + 3 ^ (e + 1) * (x ^ 2 * s) + 3 ^ (e + 2) * r1 +
        ((y : ℤ) ^ 3 + 3 ^ (e + 1) * (y ^ 2 * t) + 3 ^ (e + 2) * r2) - 1 =
        (((x : ℤ) ^ 3 + y ^ 3 - 1) + 3 ^ (e + 1) * (x ^ 2 * s + y ^ 2 * t)) +
          3 ^ (e + 2) * (r1 + r2) := by ring
    rw [this]
    exact dvd_add_left (dvd_mul_right _ _)
  unfold ind
  simp only [key]
  by_cases hD : (3 : ℤ) ^ (e + 1) ∣ (x : ℤ) ^ 3 + y ^ 3 - 1
  · obtain ⟨u, hu⟩ := hD
    rw [ite_eq_left_iff.mpr (fun h => absurd ⟨u, hu⟩ h), hu]
    have hiff : ∀ s t : ℕ, ((3 : ℤ) ^ (e + 2) ∣ 3 ^ (e + 1) * u + 3 ^ (e + 1) *
        (x ^ 2 * s + y ^ 2 * t)) ↔
        ((u : ZMod 3) + (x : ZMod 3) ^ 2 * (s : ZMod 3) + (y : ZMod 3) ^ 2 * (t : ZMod 3) = 0) := by
      intro s t
      rw [← mul_add, pow_succ _ (e + 1), mul_dvd_mul_iff_left (by positivity)]
      rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      constructor <;> intro h <;> linear_combination h
    simp only [hiff]
    rw [count_mod_three]
    rintro ⟨hx, hy⟩
    have h3 : ((x : ℤ) ^ 3 + y ^ 3 - 1 : ℤ) = 3 ^ (e + 1) * u := hu
    have := congrArg (fun z : ℤ => (z : ZMod 3)) h3
    simp only [Int.cast_sub, Int.cast_add, Int.cast_pow, Int.cast_natCast, Int.cast_one,
      Int.cast_mul] at this
    rw [hx, hy] at this
    have h30 : ((3 : ℤ) : ZMod 3) = 0 := by decide
    rw [h30, zero_pow (by omega : e + 1 ≠ 0), zero_mul] at this
    revert this; decide
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hD)]
    simp only [mul_zero]
    apply sum_eq_zero; intro s _; apply sum_eq_zero; intro t _
    rw [ite_eq_right_iff]
    intro h
    exfalso
    apply hD
    have h' : (3 : ℤ) ^ (e + 1) ∣ ((x : ℤ) ^ 3 + y ^ 3 - 1) + 3 ^ (e + 1) * (x ^ 2 * s + y ^ 2 * t) :=
      (pow_dvd_pow 3 (by omega)).trans h
    exact (dvd_add_left (dvd_mul_right _ _)).mp h'

lemma F_diag_succ (e : ℕ) (he : 1 ≤ e) : F (e + 1) (e + 1) = 9 * F (e + 1) e := by
  rw [F_succ]
  simp only [ind_lift_same e he]
  unfold F
  simp only [sum_const, card_range, smul_eq_mul, mul_sum]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  ring

lemma F_off_succ (e : ℕ) (he : 1 ≤ e) : F (e + 2) (e + 1) = 3 * F (e + 1) e := by
  rw [F_succ]
  simp only [ind_lift_count e he]
  unfold F
  simp only [mul_sum]

lemma F_two_one : F 2 1 = 2 := by decide

lemma F_off (e : ℕ) (he : 1 ≤ e) : F (e + 1) e = 2 * 3 ^ (e - 1) := by
  induction e, he using Nat.le_induction with
  | base => simpa using F_two_one
  | succ n hn ih =>
    rw [F_off_succ n hn, ih]
    obtain ⟨d, rfl⟩ : ∃ d, n = d + 1 := ⟨n - 1, by omega⟩
    simp [pow_succ]; ring

/-- **A087412 (Howroyd's conjecture), integer form.** -/
theorem F_diag (e : ℕ) (he : 2 ≤ e) : F e e = 2 * 3 ^ e := by
  obtain ⟨d, rfl⟩ : ∃ d, e = d + 1 := ⟨e - 1, by omega⟩
  rw [F_diag_succ d (by omega), F_off d (by omega)]
  obtain ⟨c, rfl⟩ : ∃ c, d = c + 1 := ⟨d - 1, by omega⟩
  simp [pow_succ]; ring

lemma F_eq_card (k j : ℕ) : F k j = ((range (3 ^ j) ×ˢ range (3 ^ j)).filter
    (fun q : ℕ × ℕ => (3 : ℤ) ^ k ∣ (q.1 : ℤ) ^ 3 + (q.2 : ℤ) ^ 3 - 1)).card := by
  unfold F ind
  rw [card_filter, sum_product]

/-- The number of solutions of `x^3 + y^3 = 1` in `ZMod (3^e)` equals the integer count. -/
lemma card_eq_F (e : ℕ) :
    Fintype.card {q : ZMod (3 ^ e) × ZMod (3 ^ e) // q.1 ^ 3 + q.2 ^ 3 = 1} = F e e := by
  have hn : NeZero (3 ^ e) := ⟨by positivity⟩
  rw [Fintype.card_subtype, F_eq_card]
  refine Finset.card_nbij' (fun q => (q.1.val, q.2.val)) (fun q => ((q.1 : ZMod (3 ^ e)),
    (q.2 : ZMod (3 ^ e)))) ?_ ?_ ?_ ?_
  · intro q hq
    simp only [coe_filter, Set.mem_ofPred_eq, mem_univ, true_and] at hq
    simp only [coe_filter, mem_product, mem_range, Set.mem_ofPred_eq]
    refine ⟨⟨ZMod.val_lt _, ZMod.val_lt _⟩, ?_⟩
    have : (((q.1.val : ℤ) ^ 3 + (q.2.val : ℤ) ^ 3 - 1 : ℤ) : ZMod (3 ^ e)) = 0 := by
      push_cast; simp [hq]
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at this
    exact_mod_cast this
  · intro q hq
    simp only [coe_filter, mem_product, mem_range, Set.mem_ofPred_eq] at hq
    simp only [coe_filter, Set.mem_ofPred_eq, mem_univ, true_and]
    have h := hq.2
    have : (((q.1 : ℤ) ^ 3 + (q.2 : ℤ) ^ 3 - 1 : ℤ) : ZMod (3 ^ e)) = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; exact_mod_cast h
    push_cast at this
    linear_combination this
  · intro q _
    simp
  · intro q hq
    simp only [coe_filter, mem_product, mem_range, Set.mem_ofPred_eq] at hq
    simp [ZMod.val_cast_of_lt hq.1.1, ZMod.val_cast_of_lt hq.1.2]

/-- **A087412 (Howroyd's conjecture).** For `e ≥ 2`, the congruence `x^3 + y^3 ≡ 1 (mod 3^e)`
has exactly `2 · 3^e` solutions. -/
theorem card_solutions (e : ℕ) (he : 2 ≤ e) :
    Fintype.card {q : ZMod (3 ^ e) × ZMod (3 ^ e) // q.1 ^ 3 + q.2 ^ 3 = 1} = 2 * 3 ^ e := by
  rw [card_eq_F, F_diag e he]

end A087412
