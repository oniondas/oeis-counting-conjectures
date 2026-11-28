import Mathlib

/-!
# A008578: Gerasimova's conjecture

Conjecture (I. Gerasimova, 2013): `σ(k) > k · Ω(k)` iff `k` is `1` or a prime.
-/

namespace A008578

open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma ArithmeticFunction.Omega ArithmeticFunction.omega

lemma card_add_two_le (s : Finset ℕ) (a : ℕ) (ha2 : 2 ≤ a)
    (hs : ∀ x ∈ s, 2 ≤ x ∧ x < a) : s.card + 2 ≤ a := by
  have : s ⊆ Finset.Ico 2 a := fun x hx => Finset.mem_Ico.mpr (hs x hx)
  have := Finset.card_le_card this
  simp at this
  omega

/-- `∏_{p ∈ S} p ≤ (|S| + 1) ∏_{p ∈ S} (p - 1)` for a finite set of integers `≥ 2`. -/
lemma prod_le_card_succ_mul (S : Finset ℕ) :
    (∀ p ∈ S, 2 ≤ p) →
      (∏ p ∈ S, (p : ℝ)) ≤ (S.card + 1) * ∏ p ∈ S, ((p : ℝ) - 1) := by
  induction S using Finset.induction_on_max with
  | empty => intro; simp
  | insert a s ha ih =>
    intro hS
    have has : a ∉ s := fun h => lt_irrefl a (ha a h)
    have ha2 := hS a (mem_insert_self _ _)
    have hc : s.card + 2 ≤ a :=
      card_add_two_le s a ha2 (fun x hx => ⟨hS x (mem_insert_of_mem hx), ha x hx⟩)
    have ih' := ih (fun p hp => hS p (mem_insert_of_mem hp))
    have hQ : 0 ≤ ∏ p ∈ s, ((p : ℝ) - 1) := prod_nonneg fun p hp => by
      have : (2 : ℝ) ≤ p := by exact_mod_cast hS p (mem_insert_of_mem hp)
      linarith
    have hc' : (s.card : ℝ) + 2 ≤ a := by exact_mod_cast hc
    rw [prod_insert has, prod_insert has, card_insert_of_notMem has]
    push_cast
    have h1 := mul_le_mul_of_nonneg_left ih' (by linarith : (0 : ℝ) ≤ a)
    have h2 := mul_nonneg (sub_nonneg.2 hc') hQ
    nlinarith

/-- `2 ∏_{p ∈ S} (p + 1) ≤ (|S| + 2) ∏_{p ∈ S} p` for a finite set of integers `≥ 2`. -/
lemma two_mul_prod_succ_le (S : Finset ℕ) :
    (∀ p ∈ S, 2 ≤ p) →
      2 * (∏ p ∈ S, ((p : ℝ) + 1)) ≤ (S.card + 2) * ∏ p ∈ S, (p : ℝ) := by
  induction S using Finset.induction_on_max with
  | empty => intro; simp
  | insert a s ha ih =>
    intro hS
    have has : a ∉ s := fun h => lt_irrefl a (ha a h)
    have ha2 := hS a (mem_insert_self _ _)
    have hc : s.card + 2 ≤ a :=
      card_add_two_le s a ha2 (fun x hx => ⟨hS x (mem_insert_of_mem hx), ha x hx⟩)
    have ih' := ih (fun p hp => hS p (mem_insert_of_mem hp))
    have hQ : 0 ≤ ∏ p ∈ s, (p : ℝ) := prod_nonneg fun p _ => by positivity
    have hc' : (s.card : ℝ) + 2 ≤ a := by exact_mod_cast hc
    rw [prod_insert has, prod_insert has, card_insert_of_notMem has]
    push_cast
    have h1 := mul_le_mul_of_nonneg_left ih' (by positivity : (0 : ℝ) ≤ a + 1)
    have h2 := mul_nonneg (by linarith : (0 : ℝ) ≤ a - s.card - 1) hQ
    nlinarith

/-- `σ(p^e) (p - 1) ≤ p^e · p`. -/
lemma sigma_prime_pow_mul_le {p : ℕ} (hp : p.Prime) (e : ℕ) :
    (σ 1 (p ^ e) : ℝ) * ((p : ℝ) - 1) ≤ (p : ℝ) ^ e * p := by
  rw [sigma_one_apply_prime_pow hp]
  push_cast
  rw [geom_sum_mul]
  rw [← pow_succ]
  linarith

lemma omega_le_Omega {k : ℕ} : ω k ≤ Ω k := by
  rw [cardDistinctFactors_eq_card_primeFactors, cardFactors_eq_sum_factorization,
    Finsupp.sum, Nat.support_factorization, card_eq_sum_ones]
  apply sum_le_sum
  intro p hp
  have := (Nat.mem_primeFactors.mp hp)
  exact (this.1.dvd_iff_one_le_factorization this.2.2).1 this.2.1

/-- The key inequality: for composite `k`, `σ(k) ≤ k · Ω(k)`. -/
theorem sigma_le_mul_Omega {k : ℕ} (hk : 2 ≤ k) (hkp : ¬ k.Prime) :
    σ 1 k ≤ k * Ω k := by
  have hk0 : k ≠ 0 := by omega
  set S := k.primeFactors with hSdef
  have hS2 : ∀ p ∈ S, 2 ≤ p := fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
  have hσ : (σ 1 k : ℝ) = ∏ p ∈ S, (σ 1 (p ^ k.factorization p) : ℝ) := by
    rw [isMultiplicative_sigma.multiplicative_factorization _ hk0, Finsupp.prod,
      Nat.support_factorization]
    push_cast; rfl
  have hkprod : (k : ℝ) = ∏ p ∈ S, (p : ℝ) ^ k.factorization p := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hk0]
    rw [Finsupp.prod, Nat.support_factorization]
    push_cast; rfl
  have hω : (ω k : ℝ) = S.card := by rw [cardDistinctFactors_eq_card_primeFactors]
  have hΩ1 : Ω k ≠ 1 := fun h => hkp (cardFactors_eq_one_iff_prime.mp h)
  have hΩ0 : Ω k ≠ 0 := by
    rw [Ne, cardFactors_eq_zero_iff_eq_zero_or_one]; omega
  suffices (σ 1 k : ℝ) ≤ k * Ω k by exact_mod_cast this
  by_cases hsq : Squarefree k
  · -- squarefree: σ(k) = ∏ (p+1), k = ∏ p
    have he : ∀ p ∈ S, k.factorization p = 1 := fun p hp =>
      Nat.factorization_eq_one_of_squarefree hsq (Nat.prime_of_mem_primeFactors hp)
        (Nat.dvd_of_mem_primeFactors hp)
    have hσ' : (σ 1 k : ℝ) = ∏ p ∈ S, ((p : ℝ) + 1) := by
      rw [hσ]; refine prod_congr rfl fun p hp => ?_
      have h1 := sigma_one_apply_prime_pow (i := 1) (Nat.prime_of_mem_primeFactors hp)
      rw [pow_one] at h1
      rw [he p hp, pow_one, h1]
      simp [sum_range_succ]; ring
    have hk' : (k : ℝ) = ∏ p ∈ S, (p : ℝ) := by
      rw [hkprod]; exact prod_congr rfl fun p hp => by rw [he p hp, pow_one]
    have hωΩ : ω k = Ω k := (cardDistinctFactors_eq_cardFactors_iff_squarefree hk0).mpr hsq
    have hc2 : (2 : ℝ) ≤ S.card := by
      have : 2 ≤ Ω k := by omega
      rw [← hω, hωΩ]; exact_mod_cast this
    have key := two_mul_prod_succ_le S hS2
    rw [hσ', ← hk'] at *
    rw [← hωΩ, hω]
    have : (0 : ℝ) ≤ k := by positivity
    nlinarith
  · -- not squarefree: Ω ≥ ω + 1
    have hlt : ω k + 1 ≤ Ω k := by
      have h1 := omega_le_Omega (k := k)
      have h2 : ω k ≠ Ω k :=
        fun h => hsq ((cardDistinctFactors_eq_cardFactors_iff_squarefree hk0).mp h)
      omega
    have hlt' : (S.card : ℝ) + 1 ≤ Ω k := by rw [← hω]; exact_mod_cast hlt
    have hQpos : 0 < ∏ p ∈ S, ((p : ℝ) - 1) := prod_pos fun p hp => by
      have : (2 : ℝ) ≤ p := by exact_mod_cast hS2 p hp
      linarith
    have hmain : (σ 1 k : ℝ) * ∏ p ∈ S, ((p : ℝ) - 1) ≤
        (k : ℝ) * ∏ p ∈ S, (p : ℝ) := by
      rw [hσ, hkprod, ← prod_mul_distrib, ← prod_mul_distrib]
      refine prod_le_prod₀ (fun p hp => ?_) (fun p hp =>
        sigma_prime_pow_mul_le (Nat.prime_of_mem_primeFactors hp) _)
      have : (2 : ℝ) ≤ p := by exact_mod_cast hS2 p hp
      have : (0 : ℝ) ≤ σ 1 (p ^ k.factorization p) := by positivity
      nlinarith
    have hb := prod_le_card_succ_mul S hS2
    have hk0' : (0 : ℝ) ≤ k := by positivity
    have h3 : (σ 1 k : ℝ) * ∏ p ∈ S, ((p : ℝ) - 1) ≤
        (k * Ω k) * ∏ p ∈ S, ((p : ℝ) - 1) := by
      calc _ ≤ (k : ℝ) * ∏ p ∈ S, (p : ℝ) := hmain
        _ ≤ k * ((S.card + 1) * ∏ p ∈ S, ((p : ℝ) - 1)) :=
          mul_le_mul_of_nonneg_left hb hk0'
        _ ≤ (k * Ω k) * ∏ p ∈ S, ((p : ℝ) - 1) := by
          rw [← mul_assoc]
          apply mul_le_mul_of_nonneg_right _ hQpos.le
          exact mul_le_mul_of_nonneg_left hlt' hk0'
    exact le_of_mul_le_mul_right h3 hQpos

/-- **A008578 (Gerasimova's conjecture).** `σ(k) > k Ω(k)` iff `k = 1` or `k` is prime. -/
theorem gerasimova (k : ℕ) : k * Ω k < σ 1 k ↔ k = 1 ∨ k.Prime := by
  constructor
  · intro h
    by_contra hc
    push Not at hc
    rcases Nat.lt_or_ge k 2 with hk | hk
    · interval_cases k
      · simp at h
      · exact hc.1 rfl
    · exact absurd (sigma_le_mul_Omega hk hc.2) (not_le.mpr h)
  · rintro (rfl | hp)
    · simp
    · have h1 := sigma_one_apply_prime_pow (i := 1) hp
      rw [pow_one] at h1
      rw [cardFactors_apply_prime hp, h1]
      simp [sum_range_succ]

/-- `σ(p^e) (p - 1) < p^e · p`. -/
lemma sigma_prime_pow_mul_lt {p : ℕ} (hp : p.Prime) (e : ℕ) :
    (σ 1 (p ^ e) : ℝ) * ((p : ℝ) - 1) < (p : ℝ) ^ e * p := by
  rw [sigma_one_apply_prime_pow hp]
  push_cast
  rw [geom_sum_mul, ← pow_succ]
  linarith

/-- **Equality case.** For `k ≥ 1`, `σ(k) = k · Ω(k)` holds only for `k = 6`. -/
theorem sigma_eq_mul_Omega_iff {k : ℕ} (hk1 : 1 ≤ k) : σ 1 k = k * Ω k ↔ k = 6 := by
  constructor
  swap
  · rintro rfl
    have hΩ : Ω 6 = 2 := by
      rw [show (6:ℕ) = 2 * 3 by rfl, cardFactors_mul (by norm_num) (by norm_num),
        cardFactors_apply_prime Nat.prime_two, cardFactors_apply_prime Nat.prime_three]
    rw [hΩ]; decide
  intro heq
  have hk : 2 ≤ k := by
    by_contra h
    have : k = 1 := by omega
    subst this; simp at heq
  have hkp : ¬ k.Prime := by
    intro hp
    have := (gerasimova k).mpr (Or.inr hp)
    omega
  have hk0 : k ≠ 0 := by omega
  set S := k.primeFactors with hSdef
  have hS2 : ∀ p ∈ S, 2 ≤ p := fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
  have hσ : (σ 1 k : ℝ) = ∏ p ∈ S, (σ 1 (p ^ k.factorization p) : ℝ) := by
    rw [isMultiplicative_sigma.multiplicative_factorization _ hk0, Finsupp.prod,
      Nat.support_factorization]
    push_cast; rfl
  have hkprod : (k : ℝ) = ∏ p ∈ S, (p : ℝ) ^ k.factorization p := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hk0]
    rw [Finsupp.prod, Nat.support_factorization]
    push_cast; rfl
  have hω : (ω k : ℝ) = S.card := by rw [cardDistinctFactors_eq_card_primeFactors]
  have hΩ1 : Ω k ≠ 1 := fun h => hkp (cardFactors_eq_one_iff_prime.mp h)
  have hΩ0 : Ω k ≠ 0 := by
    rw [Ne, cardFactors_eq_zero_iff_eq_zero_or_one]; omega
  have heqR : (σ 1 k : ℝ) = k * Ω k := by exact_mod_cast heq
  by_cases hsq : Squarefree k
  · have he : ∀ p ∈ S, k.factorization p = 1 := fun p hp =>
      Nat.factorization_eq_one_of_squarefree hsq (Nat.prime_of_mem_primeFactors hp)
        (Nat.dvd_of_mem_primeFactors hp)
    have hσ' : (σ 1 k : ℝ) = ∏ p ∈ S, ((p : ℝ) + 1) := by
      rw [hσ]; refine prod_congr rfl fun p hp => ?_
      have h1 := sigma_one_apply_prime_pow (i := 1) (Nat.prime_of_mem_primeFactors hp)
      rw [pow_one] at h1
      rw [he p hp, pow_one, h1]
      simp [sum_range_succ]; ring
    have hk' : (k : ℝ) = ∏ p ∈ S, (p : ℝ) := by
      rw [hkprod]; exact prod_congr rfl fun p hp => by rw [he p hp, pow_one]
    have hωΩ : ω k = Ω k := (cardDistinctFactors_eq_cardFactors_iff_squarefree hk0).mpr hsq
    have hc2 : 2 ≤ S.card := by
      have h2 : 2 ≤ Ω k := by omega
      rw [← hωΩ, cardDistinctFactors_eq_card_primeFactors] at h2; exact h2
    have hΩc : (Ω k : ℝ) = S.card := by rw [← hωΩ, hω]
    rcases Nat.lt_or_ge 2 S.card with h3 | h3
    · -- three or more primes: strict inequality
      have key := two_mul_prod_succ_le S hS2
      rw [← hσ', ← hk'] at key
      have h3' : (3 : ℝ) ≤ S.card := by exact_mod_cast h3
      have hkpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
      rw [hΩc] at heqR
      nlinarith
    · -- exactly two primes p < q with (p+1)(q+1) = 2pq
      have hc : S.card = 2 := le_antisymm h3 hc2
      obtain ⟨p, q, hpq, hS⟩ := Finset.card_eq_two.mp hc
      have hp2 := hS2 p (by rw [hS]; simp)
      have hq2 := hS2 q (by rw [hS]; simp)
      rw [hS, prod_pair hpq] at hσ' hk'
      have hkn : k = p * q := by exact_mod_cast hk'
      rw [hΩc, hc, hσ', hk'] at heqR
      have hp2' : (2 : ℝ) ≤ p := by exact_mod_cast hp2
      have hq2' : (2 : ℝ) ≤ q := by exact_mod_cast hq2
      push_cast at heqR
      have hpR : (p : ℝ) ≤ 3 := by
        by_contra h
        push Not at h
        nlinarith [mul_pos (sub_pos.2 h) (by linarith : (0:ℝ) < q - 1)]
      have hqR : (q : ℝ) ≤ 3 := by
        by_contra h
        push Not at h
        nlinarith [mul_pos (sub_pos.2 h) (by linarith : (0:ℝ) < p - 1)]
      have hp3 : p ≤ 3 := by exact_mod_cast hpR
      have hq3 : q ≤ 3 := by exact_mod_cast hqR
      rw [hkn]
      interval_cases p <;> interval_cases q <;> simp_all
  · exfalso
    have hlt : ω k + 1 ≤ Ω k := by
      have h1 := omega_le_Omega (k := k)
      have h2 : ω k ≠ Ω k :=
        fun h => hsq ((cardDistinctFactors_eq_cardFactors_iff_squarefree hk0).mp h)
      omega
    have hlt' : (S.card : ℝ) + 1 ≤ Ω k := by rw [← hω]; exact_mod_cast hlt
    have hQpos : 0 < ∏ p ∈ S, ((p : ℝ) - 1) := prod_pos fun p hp => by
      have : (2 : ℝ) ≤ p := by exact_mod_cast hS2 p hp
      linarith
    have hne : S.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
    have hmain : (σ 1 k : ℝ) * ∏ p ∈ S, ((p : ℝ) - 1) <
        (k : ℝ) * ∏ p ∈ S, (p : ℝ) := by
      rw [hσ, hkprod, ← prod_mul_distrib, ← prod_mul_distrib]
      refine prod_lt_prod_of_nonempty₀ (fun p hp => ?_) (fun p hp =>
        sigma_prime_pow_mul_lt (Nat.prime_of_mem_primeFactors hp) _) hne
      have : (2 : ℝ) ≤ p := by exact_mod_cast hS2 p hp
      have : (0 : ℝ) < σ 1 (p ^ k.factorization p) := by
        have : 0 < σ 1 (p ^ k.factorization p) :=
          by
            rw [sigma_one_apply_prime_pow (Nat.prime_of_mem_primeFactors hp)]
            exact Finset.sum_pos (fun i _ => pow_pos (by have := hS2 p hp; omega) i) (by simp)
        exact_mod_cast this
      nlinarith
    have hb := prod_le_card_succ_mul S hS2
    have hk0' : (0 : ℝ) ≤ k := by positivity
    have h3 : (σ 1 k : ℝ) * ∏ p ∈ S, ((p : ℝ) - 1) <
        (k * Ω k) * ∏ p ∈ S, ((p : ℝ) - 1) := by
      calc _ < (k : ℝ) * ∏ p ∈ S, (p : ℝ) := hmain
        _ ≤ k * ((S.card + 1) * ∏ p ∈ S, ((p : ℝ) - 1)) :=
          mul_le_mul_of_nonneg_left hb hk0'
        _ ≤ (k * Ω k) * ∏ p ∈ S, ((p : ℝ) - 1) := by
          rw [← mul_assoc]
          apply mul_le_mul_of_nonneg_right _ hQpos.le
          exact mul_le_mul_of_nonneg_left hlt' hk0'
    rw [heqR] at h3
    exact lt_irrefl _ h3

end A008578
