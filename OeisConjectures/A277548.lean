import Mathlib

/-!
# A277548: numbers whose last nonzero base-5 digit is 4

`A277548` lists the `k ≥ 1` with `k / 5^m ≡ 4 (mod 5)`, where `5^m` is the largest power of 5
dividing `k`; equivalently, the last nonzero base-5 digit of `k` is 4.

Conjecture (D. A. Corneth, 2016): `a(n) = 4n` iff `n` is in A033042, i.e. iff every base-5
digit of `n` is 0 or 1.

Key identity: if `C(x)` is the number of terms `≤ x`, `s(x)` the base-5 digit sum and
`N(x)` the number of base-5 digits equal to 4, then `4 C(x) + s(x) = x + 4 N(x)`.
-/

namespace A277548

open Finset

/-- The OEIS predicate. -/
def P (k : ℕ) : Prop := 0 < k ∧ k / 5 ^ multiplicity 5 k % 5 = 4

open Classical in
noncomputable instance : DecidablePred P := fun _ => Classical.dec _

/-- `a(n)`, offset 1. -/
noncomputable def a (n : ℕ) : ℕ := Nat.nth P (n - 1)

lemma P_iff (k : ℕ) : P k ↔ (k % 5 = 4 ∨ (k % 5 = 0 ∧ 0 < k ∧ P (k / 5))) := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [P]
  by_cases h5 : k % 5 = 0
  · obtain ⟨j, rfl⟩ : 5 ∣ k := Nat.dvd_of_mod_eq_zero h5
    have hj : 0 < j := by omega
    have hv : multiplicity 5 (5 * j) = multiplicity 5 j + 1 := by
      rw [Nat.multiplicity_mul (by norm_num) hj.ne', Nat.multiplicity_self (by norm_num)]; ring
    have hdiv : 5 * j / 5 ^ (multiplicity 5 j + 1) = j / 5 ^ multiplicity 5 j := by
      rw [pow_succ, mul_comm (5 ^ _) 5, Nat.mul_div_mul_left _ _ (by norm_num)]
    have e : 5 * j / 5 = j := Nat.mul_div_cancel_left j (by norm_num)
    unfold P
    rw [hv, hdiv, e]
    constructor
    · rintro ⟨_, h⟩; exact Or.inr ⟨h5, hk, hj, h⟩
    · rintro (h | ⟨_, _, h⟩)
      · omega
      · exact ⟨hk, h.2⟩
  · have hv : multiplicity 5 k = 0 :=
      multiplicity_eq_zero_of_not_dvd (fun h => h5 (Nat.mod_eq_zero_of_dvd h))
    unfold P
    rw [hv, pow_zero, Nat.div_one]
    constructor
    · rintro ⟨_, h⟩; exact Or.inl h
    · rintro (h | ⟨h, _⟩)
      · exact ⟨hk, h⟩
      · omega

/-- Number of terms `≤ x`. -/
noncomputable def cnt (x : ℕ) : ℕ := ((range (x + 1)).filter P).card

lemma cnt_succ (x : ℕ) : cnt (x + 1) = cnt x + if P (x + 1) then 1 else 0 := by
  unfold cnt
  rw [range_add_one, filter_insert]
  split_ifs with h
  · rw [card_insert_of_notMem (by simp)]
  · rfl

lemma cnt_zero : cnt 0 = 0 := by
  unfold cnt; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro x hx; simp at hx; subst hx; simp [P]

lemma ind_pos {p : Prop} [Decidable p] (h : p) : (if p then 1 else 0 : ℕ) = 1 := if_pos h
lemma ind_neg {p : Prop} [Decidable p] (h : ¬ p) : (if p then 1 else 0 : ℕ) = 0 := if_neg h

lemma cnt_rec (x : ℕ) : cnt x = cnt (x / 5) + x / 5 + if x % 5 = 4 then 1 else 0 := by
  induction x with
  | zero => simp [cnt_zero]
  | succ x ih =>
    rw [cnt_succ, ih]
    by_cases h : (x + 1) % 5 = 0
    · have e : (x + 1) / 5 = x / 5 + 1 := by omega
      have hx : x % 5 = 4 := by omega
      have hp : P (x + 1) ↔ P (x / 5 + 1) := by
        rw [P_iff (x + 1), e]
        constructor
        · rintro (h' | ⟨_, _, h'⟩)
          · omega
          · exact h'
        · intro h'; exact Or.inr ⟨h, by omega, h'⟩
      rw [e, cnt_succ (x / 5), ind_pos hx, ind_neg (show ¬ (x + 1) % 5 = 4 by omega)]
      by_cases hP : P (x / 5 + 1)
      · rw [ind_pos (hp.mpr hP), ind_pos hP]; ring
      · rw [ind_neg (fun h => hP (hp.mp h)), ind_neg hP]; ring
    · have e : (x + 1) / 5 = x / 5 := by omega
      have hp : P (x + 1) ↔ (x + 1) % 5 = 4 := by
        rw [P_iff (x + 1)]
        constructor
        · rintro (h' | ⟨h', _⟩)
          · exact h'
          · omega
        · intro h'; exact Or.inl h'
      rw [e]
      by_cases h4 : (x + 1) % 5 = 4
      · rw [ind_pos (hp.mpr h4), ind_pos h4, ind_neg (show ¬ x % 5 = 4 by omega)]
      · rw [ind_neg (fun h => h4 (hp.mp h)), ind_neg h4, ind_neg (show ¬ x % 5 = 4 by omega)]

/-- `4 C(x) + s(x) = x + 4 N(x)`. -/
theorem key (x : ℕ) :
    4 * cnt x + (Nat.digits 5 x).sum = x + 4 * (Nat.digits 5 x).count 4 := by
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    rcases Nat.eq_zero_or_pos x with rfl | hx
    · simp [cnt_zero]
    have hd := Nat.digits_def' (by norm_num : 1 < 5) hx
    have ih' := ih (x / 5) (Nat.div_lt_self hx (by norm_num))
    have hc : (Nat.digits 5 x).count 4 = (Nat.digits 5 (x / 5)).count 4 + if x % 5 = 4 then 1 else 0 := by
      rw [hd, List.count_cons]; simp
    have hs : (Nat.digits 5 x).sum = x % 5 + (Nat.digits 5 (x / 5)).sum := by
      rw [hd, List.sum_cons]
    rw [hc, hs, cnt_rec x]
    have hmod := Nat.mod_add_div x 5
    by_cases h4 : x % 5 = 4
    · rw [ind_pos h4]; omega
    · rw [ind_neg h4]; omega

lemma four_count_le (L : List ℕ) : 4 * L.count 4 ≤ L.sum ∧
    (4 * L.count 4 = L.sum ↔ ∀ d ∈ L, d = 0 ∨ d = 4) := by
  induction L with
  | nil => simp
  | cons d L ih =>
    have hc : (d :: L).count 4 = L.count 4 + if d = 4 then 1 else 0 := by
      rw [List.count_cons]; simp
    rw [hc, List.sum_cons, List.forall_mem_cons]
    by_cases h : d = 4
    · rw [ind_pos h]; subst h
      refine ⟨by omega, ?_⟩
      constructor
      · intro e; exact ⟨Or.inr rfl, ih.2.mp (by omega)⟩
      · rintro ⟨_, h2⟩; have := ih.2.mpr h2; omega
    · rw [ind_neg h]
      constructor
      · omega
      · constructor
        · intro e; exact ⟨by omega, ih.2.mp (by omega)⟩
        · rintro ⟨h1, h2⟩; have := ih.2.mpr h2; omega

lemma digits_four_mul (n : ℕ) :
    (∀ d ∈ Nat.digits 5 (4 * n), d = 0 ∨ d = 4) ↔ ∀ d ∈ Nat.digits 5 n, d ≤ 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    rw [Nat.digits_def' (by norm_num : 1 < 5) (by omega : 0 < 4 * n),
      Nat.digits_def' (by norm_num : 1 < 5) hn, List.forall_mem_cons, List.forall_mem_cons]
    by_cases h : n % 5 ≤ 1
    · have e : 4 * n / 5 = 4 * (n / 5) := by omega
      rw [e, ih (n / 5) (Nat.div_lt_self hn (by norm_num))]
      constructor
      · rintro ⟨_, h2⟩; exact ⟨h, h2⟩
      · rintro ⟨_, h2⟩; exact ⟨by omega, h2⟩
    · constructor
      · rintro ⟨h1, _⟩; omega
      · rintro ⟨h1, _⟩; omega

lemma P_four_mul (n : ℕ) (hn : 0 < n) (hd : ∀ d ∈ Nat.digits 5 n, d ≤ 1) : P (4 * n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [Nat.digits_def' (by norm_num : 1 < 5) hn, List.forall_mem_cons] at hd
    rw [P_iff]
    rcases (by omega : n % 5 = 0 ∨ n % 5 = 1) with h | h
    · right
      have hpos : 0 < n / 5 := by omega
      refine ⟨by omega, by omega, ?_⟩
      have e : 4 * n / 5 = 4 * (n / 5) := by omega
      rw [e]; exact ih _ (Nat.div_lt_self hn (by norm_num)) hpos hd.2
    · left; omega

lemma P_infinite : (Set.ofPred P).Infinite :=
  Set.infinite_of_forall_exists_gt fun m => ⟨5 * m + 4, (P_iff _).mpr (Or.inl (by omega)), by omega⟩

/-- Corneth's conjecture: `a(n) = 4n` iff the base-5 digits of `n` are all 0 or 1. -/
theorem main (n : ℕ) (hn : 1 ≤ n) : a n = 4 * n ↔ ∀ d ∈ Nat.digits 5 n, d ≤ 1 := by
  have hcount : ∀ x, Nat.count P (x + 1) = cnt x := fun x => by
    rw [Nat.count_eq_card_filter_range]; rfl
  have hkey := key (4 * n)
  have hle := four_count_le (Nat.digits 5 (4 * n))
  constructor
  · intro h
    have hP : P (4 * n) := by rw [← h]; exact Nat.nth_mem_of_infinite P_infinite _
    have hc : Nat.count P (4 * n) = n - 1 := by
      rw [← h]; exact Nat.count_nth_of_infinite P_infinite _
    have : Nat.count P (4 * n + 1) = n := by rw [Nat.count_succ, hc, if_pos hP]; omega
    rw [hcount] at this
    rw [← digits_four_mul]
    exact hle.2.mp (by omega)
  · intro hd
    have hP := P_four_mul n (by omega) hd
    have h0 := (digits_four_mul n).mpr hd
    have he := hle.2.mpr h0
    have hc : cnt (4 * n) = n := by omega
    have : Nat.count P (4 * n) = n - 1 := by
      have := hcount (4 * n); rw [Nat.count_succ, if_pos hP, hc] at this; omega
    unfold a; rw [← this]; exact Nat.nth_count hP

end A277548
