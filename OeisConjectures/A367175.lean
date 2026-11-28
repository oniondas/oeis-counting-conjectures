import Mathlib

/-!
# A367175: `a(n) = Σ_{d ∣ n} (-1)^[d prime] d`

OEIS conjecture (entry A367175, 2023): `{k : a(k) ∣ σ(k)} = {1, 2, 3, 6, 14, 15, 35}`.

We prove it. Write `s(k)` for the sum of the distinct primes dividing `k`. Then
`a(k) = σ(k) - 2 s(k)`, so `a(k) ∣ σ(k)` iff `a(k) ∣ 2 s(k)`. For `k > 50` we show this
never happens: for primes directly, for `k = 2q` and `k = 3q` (q prime) by a small
divisibility computation, and for every other composite `k` because `σ(k) > 4 s(k)`, which
forces `2 s(k) < a(k)`. The cases `k ≤ 50` are checked by `decide`.
-/

namespace A367175

open Finset

/-- The OEIS definition: `a(n) = Σ_{d ∣ n} (-1)^[d is prime] · d`. -/
def a (n : ℕ) : ℤ := ∑ d ∈ n.divisors, if d.Prime then -(d : ℤ) else d

/-- Sum of divisors. -/
def sig (n : ℕ) : ℕ := ∑ d ∈ n.divisors, d

/-- Sum of the distinct prime factors (A008472). -/
def sopf (n : ℕ) : ℕ := ∑ p ∈ n.primeFactors, p

lemma primeFactors_eq_filter (n : ℕ) : n.primeFactors = n.divisors.filter Nat.Prime := by
  ext p
  simp only [Nat.mem_primeFactors, mem_filter, Nat.mem_divisors]
  tauto

lemma a_eq (n : ℕ) : a n = (sig n : ℤ) - 2 * (sopf n : ℤ) := by
  have h : ∀ d : ℕ, (if d.Prime then -(d : ℤ) else d) = d - 2 * (if d.Prime then (d : ℤ) else 0) := by
    intro d; split_ifs <;> ring
  unfold a sig sopf
  rw [primeFactors_eq_filter]
  simp_rw [h, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_filter]
  push_cast
  ring

/-! ### Elementary bounds on `sopf` and `sig` -/

lemma sum_le_prod (S : Finset ℕ) (hS : ∀ x ∈ S, 2 ≤ x) : ∑ x ∈ S, x ≤ ∏ x ∈ S, x := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert b t hb ih =>
    rw [sum_insert hb, prod_insert hb]
    have h2 := hS b (mem_insert_self _ _)
    have ih' := ih (fun x hx => hS x (mem_insert_of_mem hx))
    rcases Finset.eq_empty_or_nonempty t with ht | ht
    · subst ht; simp
    obtain ⟨c, hc⟩ := ht
    have hP : 2 ≤ ∏ x ∈ t, x :=
      le_trans (hS c (mem_insert_of_mem hc))
        (Nat.le_of_dvd (Nat.pos_of_ne_zero (by
          rw [Finset.prod_ne_zero_iff]; intro x hx; have := hS x (mem_insert_of_mem hx); omega))
          (Finset.dvd_prod_of_mem _ hc))
    nlinarith

lemma sopf_le (n : ℕ) : sopf n ≤ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [sopf]
  calc sopf n ≤ ∏ p ∈ n.primeFactors, p :=
        sum_le_prod _ (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
    _ ≤ n := Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)

lemma sopf_prime {p : ℕ} (hp : p.Prime) : sopf p = p := by
  simp [sopf, hp.primeFactors]

lemma sopf_mul_le {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) : sopf (x * y) ≤ sopf x + sopf y := by
  unfold sopf
  rw [Nat.primeFactors_mul hx hy]
  have := Finset.sum_union_inter (s₁ := x.primeFactors) (s₂ := y.primeFactors) (f := fun p => p)
  omega

lemma sopf_pos {n : ℕ} (hn : 1 < n) : 0 < sopf n := by
  obtain ⟨p, hp⟩ := Nat.nonempty_primeFactors.mpr hn
  exact lt_of_lt_of_le (Nat.prime_of_mem_primeFactors hp).pos
    (Finset.single_le_sum (f := fun p => p) (fun _ _ => Nat.zero_le _) hp)

/-- If `1 < m < k` and `m ∣ k` then `σ(k) ≥ 1 + m + k`. -/
lemma sig_ge {k m : ℕ} (hm1 : 1 < m) (hmk : m < k) (hdvd : m ∣ k) : 1 + m + k ≤ sig k := by
  have hk : k ≠ 0 := by omega
  have hsub : ({1, m, k} : Finset ℕ) ⊆ k.divisors := by
    intro d hd
    simp only [mem_insert, mem_singleton] at hd
    rcases hd with rfl | rfl | rfl <;> simp [Nat.mem_divisors, hk, hdvd]
  have := Finset.sum_le_sum_of_subset (f := fun d => d) hsub
  rw [sum_insert (by simp; omega), sum_insert (by simp; omega), sum_singleton] at this
  unfold sig; omega

lemma sig_prime {p : ℕ} (hp : p.Prime) : sig p = p + 1 := by
  rw [sig, Nat.Prime.divisors hp, sum_insert (by simp; exact hp.one_lt.ne), sum_singleton]
  ring

/-! ### The large range -/

/-- Core contradiction: if `4 s < σ` and `0 < s`, then `a ∤ σ`. -/
lemma not_dvd_of_big {k : ℕ} (hs : 0 < sopf k) (hbig : 4 * sopf k < sig k) : ¬ a k ∣ (sig k : ℤ) := by
  intro h
  rw [a_eq] at h
  have h2 : ((sig k : ℤ) - 2 * sopf k) ∣ 2 * (sopf k : ℤ) := by
    have := dvd_sub h (dvd_refl ((sig k : ℤ) - 2 * sopf k))
    simpa using this
  have := Int.le_of_dvd (by positivity) h2
  have : (4 * sopf k : ℤ) < sig k := by exact_mod_cast hbig
  linarith

lemma not_dvd_large (k : ℕ) (hk : 50 < k) : ¬ a k ∣ (sig k : ℤ) := by
  by_cases hpk : k.Prime
  · -- prime: a = 1 - k, σ = k + 1
    intro h
    rw [a_eq, sig_prime hpk, sopf_prime hpk] at h
    have h2 : ((k + 1 : ℕ) - 2 * (k : ℤ)) ∣ 2 := by
      have := dvd_sub (dvd_mul_of_dvd_left (dvd_refl ((k + 1 : ℕ) - 2 * (k : ℤ))) (-1)) h
      push_cast at this ⊢
      have e : (((k : ℤ) + 1 - 2 * k) * -1 - (k + 1)) = -2 := by ring
      rw [e] at this
      exact (dvd_neg).mp this
    have := Int.natAbs_dvd_natAbs.mpr h2
    have := Nat.le_of_dvd (by norm_num) this
    push_cast at this
    omega
  -- composite
  have hk0 : 0 < k := by omega
  set p := k.minFac with hp_def
  have hpp : p.Prime := Nat.minFac_prime (by omega)
  have hpd : p ∣ k := Nat.minFac_dvd k
  obtain ⟨m, hkm⟩ := hpd
  have hsq : p ^ 2 ≤ k := Nat.minFac_sq_le_self hk0 hpk
  have hp2 := hpp.two_le
  have hpm : p ≤ m := by
    rw [hkm, pow_two] at hsq; exact Nat.le_of_mul_le_mul_left hsq (by omega)
  have hm1 : 1 < m := by omega
  have hmk : m < k := by rw [hkm]; nlinarith
  have hsig : 1 + m + k ≤ sig k := sig_ge hm1 hmk ⟨p, by rw [hkm]; ring⟩
  have hs_pos : 0 < sopf k := sopf_pos (by omega)
  have hs1 : sopf k ≤ p + sopf m := by
    rw [hkm]
    calc sopf (p * m) ≤ sopf p + sopf m := sopf_mul_le hpp.ne_zero (by omega)
      _ = p + sopf m := by rw [sopf_prime hpp]
  by_cases hp5 : 5 ≤ p
  · apply not_dvd_of_big hs_pos
    have := sopf_le m
    have hkpm : k = p * m := hkm
    have : 50 < p * m := by omega
    by_cases hp7 : 7 ≤ p
    · nlinarith
    · have : p = 5 ∨ p = 6 := by omega
      rcases this with h | h <;> rw [h] at hs1 hkpm this <;> omega
  have hp23 : p = 2 ∨ p = 3 := by
    have : p = 2 ∨ p = 3 ∨ p = 4 := by omega
    rcases this with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · rw [h] at hpp; norm_num at hpp
  by_cases hmp : m.Prime
  · -- k = p * m with m prime, m ≠ p
    have hmne : m ≠ p := by
      intro h; rcases hp23 with h' | h' <;> rw [h, h'] at hkm <;> omega
    have hcop : Nat.Coprime p m := (Nat.coprime_primes hpp hmp).mpr hmne.symm
    have hsigk : sig k = (p + 1) * (m + 1) := by
      rw [hkm, sig, Nat.Coprime.sum_divisors_mul hcop, ← sig, ← sig, sig_prime hpp, sig_prime hmp]
    have hsopfk : sopf k = p + m := by
      rw [hkm, sopf, Nat.Coprime.primeFactors_mul hcop, Finset.sum_union
        (Nat.Coprime.disjoint_primeFactors hcop), ← sopf, ← sopf, sopf_prime hpp, sopf_prime hmp]
    intro h
    rw [a_eq, hsigk, hsopfk] at h
    push_cast at h
    set A : ℤ := ((p : ℤ) + 1) * ((m : ℤ) + 1) - 2 * ((p : ℤ) + m) with hA
    have h2 : A ∣ 2 * ((p : ℤ) + m) := by
      have := dvd_sub h (dvd_refl A)
      have e : ((p : ℤ) + 1) * ((m : ℤ) + 1) - A = 2 * ((p : ℤ) + m) := by rw [hA]; ring
      rwa [e] at this
    have hkZ : (k : ℤ) = (p : ℤ) * m := by exact_mod_cast hkm
    rcases hp23 with h' | h'
    · have hpZ : (p : ℤ) = 2 := by exact_mod_cast h'
      have h6 : A ∣ 6 := by
        have := dvd_sub h2 (dvd_mul_left A 2)
        have e : 2 * ((p : ℤ) + m) - 2 * A = 6 := by rw [hA, hpZ]; ring
        rwa [e] at this
      have := Int.le_of_dvd (by norm_num) h6
      rw [hA, hpZ] at this
      have : (50 : ℤ) < k := by exact_mod_cast hk
      rw [hkZ, hpZ] at this
      linarith
    · have hpZ : (p : ℤ) = 3 := by exact_mod_cast h'
      have h8 : A ∣ 8 := by
        have := dvd_sub h2 (dvd_mul_left A 1)
        have e : 2 * ((p : ℤ) + m) - 1 * A = 8 := by rw [hA, hpZ]; ring
        rwa [e] at this
      have := Int.le_of_dvd (by norm_num) h8
      rw [hA, hpZ] at this
      have : (50 : ℤ) < k := by exact_mod_cast hk
      rw [hkZ, hpZ] at this
      linarith
  · -- m composite: m = q * r with p ≤ q ≤ r
    apply not_dvd_of_big hs_pos
    have hm0 : 0 < m := by omega
    set q := m.minFac with hq_def
    have hqp : q.Prime := Nat.minFac_prime (by omega)
    obtain ⟨r, hmr⟩ := Nat.minFac_dvd m
    have hsqm : q ^ 2 ≤ m := Nat.minFac_sq_le_self hm0 hmp
    have hq2 := hqp.two_le
    have hqr : q ≤ r := by
      rw [hmr, pow_two] at hsqm; exact Nat.le_of_mul_le_mul_left hsqm (by omega)
    have hpq : p ≤ q := by
      rw [hp_def]
      exact Nat.minFac_le_of_dvd hq2 (Dvd.dvd.mul_left (Nat.minFac_dvd m) p |>.trans (by rw [hkm]))
    have hsm : sopf m ≤ q + r := by
      rw [hmr]
      calc sopf (q * r) ≤ sopf q + sopf r := sopf_mul_le hqp.ne_zero (by omega)
        _ ≤ q + r := by rw [sopf_prime hqp]; have := sopf_le r; omega
    have hk' : k = p * (q * r) := by rw [hkm, hmr]
    have hmqr : m = q * r := hmr
    rcases hp23 with h' | h' <;> rw [h'] at hk' hpq hs1
    · -- p = 2
      by_cases hq4 : 4 ≤ q
      · nlinarith
      · have : q = 2 ∨ q = 3 := by omega
        rcases this with h | h <;> rw [h] at hk' hmqr hsm <;> nlinarith
    · -- p = 3
      nlinarith

/-! ### Main theorem -/

theorem main (k : ℕ) (hk : 1 ≤ k) :
    a k ∣ (sig k : ℤ) ↔ k ∈ ({1, 2, 3, 6, 14, 15, 35} : Finset ℕ) := by
  by_cases h50 : 50 < k
  · constructor
    · intro h; exact absurd h (not_dvd_large k h50)
    · intro h; simp at h; omega
  · interval_cases k <;> decide

/-- The statement with `σ` from Mathlib. -/
theorem main_sigma (k : ℕ) (hk : 1 ≤ k) :
    a k ∣ (ArithmeticFunction.sigma 1 k : ℤ) ↔ k ∈ ({1, 2, 3, 6, 14, 15, 35} : Finset ℕ) := by
  rw [ArithmeticFunction.sigma_one_apply]; exact main k hk

end A367175
