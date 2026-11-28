import Mathlib

/-!
# A227784: least number of fourth powers summing to `-1` modulo `n`

Conjecture (OEIS, read with the evident typo `9 mod 16` corrected to `0 mod 16`, as the data
show): `a(n) = 15` if `16 ∣ n`, `a(n) = 7` if `n ≡ 8 (mod 16)`, and otherwise `a(n) ≤ 4`.

Proof outline.
* Odd prime `p`: the set `A` of fourth powers in `ZMod p` has `|A| ≥ ⌈(p-1)/4⌉ + 1`, so
  Cauchy–Davenport gives `A + A + A + A = ZMod p`; Hensel lifting (derivative `4x³`) carries a
  solution to every `p^k`.
* `2^k`: `-1 = 14·1⁴ + y⁴` where `y⁴ ≡ -15 (mod 2^k)` is solvable (lift from `3⁴ + 15 = 96`).
* CRT glues the prime powers; fourth powers mod `16` (resp. `8`) are `0, 1`, giving the
  lower bounds `15` (resp. `7`).
-/

namespace A227784

open Finset Pointwise

/-- `-1` is a sum of `s` fourth powers in `ZMod n`. -/
def IsSum4 (n s : ℕ) : Prop := ∃ x : Fin s → ZMod n, ∑ i, x i ^ 4 = -1

lemma IsSum4.succ {n s : ℕ} (h : IsSum4 n s) : IsSum4 n (s + 1) := by
  obtain ⟨x, hx⟩ := h
  exact ⟨Fin.cons 0 x, by simp [Fin.sum_univ_succ, hx]⟩

lemma IsSum4.mono {n s t : ℕ} (h : IsSum4 n s) (hst : s ≤ t) : IsSum4 n t := by
  induction hst with
  | refl => exact h
  | step _ ih => exact ih.succ

lemma IsSum4.of_dvd {m n s : ℕ} (hmn : m ∣ n) (h : IsSum4 n s) : IsSum4 m s := by
  obtain ⟨x, hx⟩ := h
  refine ⟨fun i => ZMod.castHom hmn (ZMod m) (x i), ?_⟩
  have := congrArg (ZMod.castHom hmn (ZMod m)) hx
  simp only [map_sum, map_pow, map_neg, map_one] at this
  exact this

lemma IsSum4.mul {m k s : ℕ} (hmk : m.Coprime k) (hm : IsSum4 m s) (hk : IsSum4 k s) :
    IsSum4 (m * k) s := by
  obtain ⟨x, hx⟩ := hm
  obtain ⟨y, hy⟩ := hk
  let e := ZMod.chineseRemainder hmk
  refine ⟨fun i => e.symm (x i, y i), ?_⟩
  apply e.injective
  rw [map_sum, map_neg, map_one]
  simp only [map_pow, RingEquiv.apply_symm_apply]
  ext <;> simp [Prod.fst_sum, Prod.snd_sum, hx, hy]

lemma IsSum4.of_int {n s : ℕ} (x : Fin s → ℤ) (h : (n : ℤ) ∣ ∑ i, x i ^ 4 + 1) :
    IsSum4 n s := by
  refine ⟨fun i => (x i : ZMod n), ?_⟩
  have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).2 h
  push_cast at this
  linear_combination this

lemma isSum4_pred (n : ℕ) [NeZero n] : IsSum4 n (n - 1) := by
  refine ⟨fun _ => 1, ?_⟩
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
  simp only [one_pow, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  rw [Nat.cast_sub hn, ZMod.natCast_self]; ring

/-! ### Odd primes: Cauchy–Davenport -/

lemma card_fourth_powers (p : ℕ) [hp : Fact p.Prime] :
    p ≤ 4 * (univ.image (fun x : ZMod p => x ^ 4)).card - 3 := by
  set A := univ.image (fun x : ZMod p => x ^ 4)
  set U := (univ : Finset (ZMod p)).filter (· ≠ 0)
  set B := U.image (fun x : ZMod p => x ^ 4)
  have hU : U.card = p - 1 := by
    rw [show U = univ.erase 0 by ext; simp [U], card_erase_of_mem (mem_univ _), card_univ,
      ZMod.card]
  have hfib : U.card ≤ 4 * B.card := by
    apply card_le_mul_card_image
    intro b _
    classical
    calc (U.filter fun x => x ^ 4 = b).card
        ≤ ((Polynomial.X ^ 4 - Polynomial.C b : Polynomial (ZMod p)).roots.toFinset).card := by
          apply card_le_card
          intro x hx
          rw [Multiset.mem_toFinset, Polynomial.mem_roots (Polynomial.X_pow_sub_C_ne_zero
            (by norm_num) b)]
          simp [(mem_filter.1 hx).2]
      _ ≤ (Polynomial.X ^ 4 - Polynomial.C b : Polynomial (ZMod p)).roots.card :=
          Multiset.toFinset_card_le _
      _ ≤ (Polynomial.X ^ 4 - Polynomial.C b : Polynomial (ZMod p)).natDegree :=
          Polynomial.card_roots' _
      _ = 4 := Polynomial.natDegree_X_pow_sub_C _
  have hBA : insert 0 B ⊆ A := by
    intro y hy
    rcases mem_insert.1 hy with rfl | hy
    · exact mem_image.2 ⟨0, mem_univ _, by ring⟩
    · obtain ⟨x, -, rfl⟩ := mem_image.1 hy
      exact mem_image.2 ⟨x, mem_univ _, rfl⟩
  have h0B : (0 : ZMod p) ∉ B := by
    intro h
    obtain ⟨x, hx, hx0⟩ := mem_image.1 h
    exact (mem_filter.1 hx).2 (pow_eq_zero_iff (by norm_num) |>.1 hx0)
  have := card_le_card hBA
  rw [card_insert_of_notMem h0B] at this
  have := hp.out.two_le
  omega

lemma exists_four (p : ℕ) [hp : Fact p.Prime] : ∃ x : Fin 4 → ZMod p, ∑ i, x i ^ 4 = -1 := by
  set A := univ.image (fun x : ZMod p => x ^ 4)
  have hA : A.Nonempty := univ_nonempty.image _
  have hc : p ≤ 4 * A.card - 3 := card_fourth_powers p
  have h2 := ZMod.cauchy_davenport hp.out hA hA
  have h3 := ZMod.cauchy_davenport hp.out (hA.add hA) hA
  have h4 := ZMod.cauchy_davenport hp.out ((hA.add hA).add hA) hA
  have hcard : p ≤ (A + A + A + A).card := by
    have hA1 : 1 ≤ A.card := hA.card_pos
    omega
  have huniv : A + A + A + A = univ := by
    apply eq_univ_of_card
    apply le_antisymm (card_le_univ _)
    rw [ZMod.card]; exact hcard
  have hm : (-1 : ZMod p) ∈ A + A + A + A := huniv ▸ mem_univ _
  obtain ⟨u, hu, d, hd, hud⟩ := mem_add.1 hm
  obtain ⟨v, hv, c, hc', hvc⟩ := mem_add.1 hu
  obtain ⟨a, ha, b, hb, hab⟩ := mem_add.1 hv
  obtain ⟨a', -, ha'⟩ := mem_image.1 ha
  obtain ⟨b', -, hb'⟩ := mem_image.1 hb
  obtain ⟨c'', -, hc''⟩ := mem_image.1 hc'
  obtain ⟨d', -, hd'⟩ := mem_image.1 hd
  refine ⟨![a', b', c'', d'], ?_⟩
  simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  rw [ha', hb', hc'', hd', hab, hvc, hud]

/-! ### Hensel lifting over `ℤ` -/

lemma hensel (p : ℕ) (hp : p.Prime) (C y₀ : ℤ) (hu : ¬ (p : ℤ) ∣ 4 * y₀ ^ 3)
    (h0 : (p : ℤ) ∣ y₀ ^ 4 + C) :
    ∀ k : ℕ, ∃ y : ℤ, (p : ℤ) ^ (k + 1) ∣ y ^ 4 + C ∧ (p : ℤ) ∣ y - y₀ := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  intro k
  induction k with
  | zero => exact ⟨y₀, by simpa using h0, by simp⟩
  | succ k ih =>
    obtain ⟨y, ⟨w, hw⟩, hyy⟩ := ih
    have hu' : ¬ (p : ℤ) ∣ 4 * y ^ 3 := by
      intro h
      apply hu
      have : (p : ℤ) ∣ 4 * y ^ 3 - 4 * y₀ ^ 3 := by
        obtain ⟨c, hc⟩ := hyy
        refine ⟨4 * c * (y ^ 2 + y * y₀ + y₀ ^ 2), ?_⟩
        linear_combination 4 * (y ^ 2 + y * y₀ + y₀ ^ 2) * hc
      have := dvd_sub h this
      simpa using this
    obtain ⟨u, v, huv⟩ := (Prime.coprime_iff_not_dvd hpZ).2 hu'
    set t := -w * v
    refine ⟨y + t * (p : ℤ) ^ (k + 1), ⟨w * u + (p : ℤ) ^ k *
      (6 * y ^ 2 * t ^ 2 + 4 * y * t ^ 3 * (p : ℤ) ^ (k + 1) + t ^ 4 * (p : ℤ) ^ (2 * k + 2)), ?_⟩,
      ?_⟩
    · linear_combination hw - (p : ℤ) ^ (k + 1) * w * huv
    · obtain ⟨c, hc⟩ := hyy
      exact ⟨c + t * (p : ℤ) ^ k, by linear_combination hc⟩

lemma odd_prime_pow (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (k : ℕ) : IsSum4 (p ^ (k + 1)) 4 := by
  have := Fact.mk hp
  obtain ⟨x, hx⟩ := exists_four p
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra h
    push_neg at h
    simp [h] at hx
  set y : Fin 4 → ℤ := fun j => ((x j).val : ℤ)
  have hy : ∀ j, ((y j : ℤ) : ZMod p) = x j := fun j => by simp [y]
  set C : ℤ := ∑ j ∈ univ.erase i, y j ^ 4 + 1
  have h0 : (p : ℤ) ∣ y i ^ 4 + C := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast [C, hy]
    rw [← add_assoc, add_sum_erase univ (fun j => x j ^ 4) (mem_univ i), hx]; ring
  have hu : ¬ (p : ℤ) ∣ 4 * y i ^ 3 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast [hy]
    have h4 : (4 : ZMod p) ≠ 0 := by
      intro h
      have : p ∣ 4 := (ZMod.natCast_eq_zero_iff 4 p).1 (by exact_mod_cast h)
      have h2 : p ∣ 2 ^ 2 := by simpa using this
      exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (hp.dvd_of_dvd_pow h2))
    exact mul_ne_zero h4 (pow_ne_zero _ hi)
  obtain ⟨z, hz, -⟩ := hensel p hp C (y i) hu h0 k
  apply IsSum4.of_int (fun j => if j = i then z else y j)
  push_cast
  have : ∑ j, (if j = i then z else y j) ^ 4 = z ^ 4 + ∑ j ∈ univ.erase i, y j ^ 4 := by
    rw [← add_sum_erase _ _ (mem_univ i)]
    simp only [if_pos rfl]
    congr 1
    apply sum_congr rfl
    intro j hj
    rw [if_neg (ne_of_mem_erase hj)]
  rw [this, add_assoc]
  exact hz

lemma odd (m : ℕ) (hm : Odd m) : IsSum4 m 4 := by
  induction m using Nat.recOnPosPrimePosCoprime with
  | prime_pow p n hp hn =>
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    refine odd_prime_pow p hp ?_ k
    rintro rfl
    simp [pow_succ, Nat.odd_iff] at hm
  | zero => simp at hm
  | one => exact ⟨0, Subsingleton.elim _ _⟩
  | coprime a b _ _ hab ha hb =>
    have := Nat.odd_mul.1 hm
    exact (ha this.1).mul hab (hb this.2)

/-! ### Powers of two -/

lemma two_lift : ∀ k : ℕ, ∃ y : ℤ, (2 : ℤ) ^ (k + 5) ∣ y ^ 4 + 15 ∧ Odd y := by
  intro k
  induction k with
  | zero => exact ⟨3, ⟨3, by norm_num⟩, by decide⟩
  | succ k ih =>
    obtain ⟨y, ⟨w, hw⟩, hy⟩ := ih
    rcases Int.even_or_odd w with ⟨r, hr⟩ | hwo
    · exact ⟨y, ⟨r, by rw [hw, hr]; ring⟩, hy⟩
    · have hsum : Even (w + y ^ 3) := hwo.add_odd (hy.pow)
      obtain ⟨r, hr⟩ := hsum
      refine ⟨y + 2 ^ (k + 3), ⟨r + 3 * y ^ 2 * 2 ^ (k + 1) + y * 2 ^ (2 * k + 5) +
        2 ^ (3 * k + 6), ?_⟩, ?_⟩
      · linear_combination hw + 2 ^ (k + 5) * hr
      · exact hy.add_even ⟨2 ^ (k + 2), by ring⟩

lemma two_pow (a : ℕ) : IsSum4 (2 ^ a) 15 := by
  by_cases ha : a ≤ 4
  · have h16 : IsSum4 16 15 := ⟨fun _ => 1, by decide⟩
    exact h16.of_dvd (by
      have : 2 ^ a ∣ 2 ^ 4 := Nat.pow_dvd_pow 2 ha
      simpa using this)
  · obtain ⟨k, rfl⟩ : ∃ k, a = k + 5 := ⟨a - 5, by omega⟩
    obtain ⟨y, hy, -⟩ := two_lift k
    apply IsSum4.of_int (Fin.cons y (fun _ => 1))
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, one_pow, sum_const, card_univ,
      Fintype.card_fin]
    push_cast
    convert hy using 1; ring

/-! ### Lower bounds -/

lemma not_isSum4_of_16 {n s : ℕ} (h : 16 ∣ n) (hs : s ≤ 14) : ¬ IsSum4 n s := by
  rintro ⟨x, hx⟩
  set y : Fin s → ZMod 16 := fun i => ZMod.castHom h (ZMod 16) (x i)
  have hy : ∑ i, y i ^ 4 = -1 := by
    have := congrArg (ZMod.castHom h (ZMod 16)) hx
    simp only [map_sum, map_pow, map_neg, map_one] at this
    exact this
  have key : ∀ z : ZMod 16, z ^ 4 = if z ^ 4 = 1 then 1 else 0 := by decide
  rw [sum_congr rfl (fun i _ => key (y i)), sum_boole] at hy
  set c := (univ.filter fun i => y i ^ 4 = 1).card
  have hc : c ≤ s := (card_filter_le _ _).trans (by simp)
  have : ((c + 1 : ℕ) : ZMod 16) = 0 := by push_cast; rw [hy]; ring
  rw [ZMod.natCast_eq_zero_iff] at this
  omega

lemma not_isSum4_of_8 {n s : ℕ} (h : 8 ∣ n) (hs : s ≤ 6) : ¬ IsSum4 n s := by
  rintro ⟨x, hx⟩
  set y : Fin s → ZMod 8 := fun i => ZMod.castHom h (ZMod 8) (x i)
  have hy : ∑ i, y i ^ 4 = -1 := by
    have := congrArg (ZMod.castHom h (ZMod 8)) hx
    simp only [map_sum, map_pow, map_neg, map_one] at this
    exact this
  have key : ∀ z : ZMod 8, z ^ 4 = if z ^ 4 = 1 then 1 else 0 := by decide
  rw [sum_congr rfl (fun i _ => key (y i)), sum_boole] at hy
  set c := (univ.filter fun i => y i ^ 4 = 1).card
  have hc : c ≤ s := (card_filter_le _ _).trans (by simp)
  have : ((c + 1 : ℕ) : ZMod 8) = 0 := by push_cast; rw [hy]; ring
  rw [ZMod.natCast_eq_zero_iff] at this
  omega

/-! ### The level -/

open Classical in
/-- `a(n)`: the least `s` such that `-1` is a sum of `s` fourth powers in `ZMod n`. -/
noncomputable def level (n : ℕ) [NeZero n] : ℕ :=
  Nat.find (⟨n - 1, isSum4_pred n⟩ : ∃ s, IsSum4 n s)

lemma level_le_iff (n : ℕ) [NeZero n] (s : ℕ) : level n ≤ s ↔ IsSum4 n s := by
  classical
  unfold level
  rw [Nat.find_le_iff]
  exact ⟨fun ⟨t, hts, ht⟩ => ht.mono hts, fun h => ⟨s, le_rfl, h⟩⟩

lemma decomp (n : ℕ) [NeZero n] : ∃ a m, Odd m ∧ n = 2 ^ a * m := by
  obtain ⟨a, m, hm, h⟩ := Nat.exists_eq_two_pow_mul_odd (NeZero.ne n)
  exact ⟨a, m, hm, h⟩

lemma glue {a m s : ℕ} (hm : Odd m) (h2 : IsSum4 (2 ^ a) s) (hs : 4 ≤ s) :
    IsSum4 (2 ^ a * m) s :=
  h2.mul (Nat.Coprime.pow_left _ (Nat.coprime_two_left.2 hm)) ((odd m hm).mono hs)

theorem level_le_fifteen (n : ℕ) [NeZero n] : level n ≤ 15 := by
  obtain ⟨a, m, hm, rfl⟩ := decomp n
  exact (level_le_iff _ 15).2 (glue hm (two_pow a) (by norm_num))

lemma two_part {a m : ℕ} (hm : Odd m) :
    (16 ∣ 2 ^ a * m ↔ 4 ≤ a) ∧ ((2 ^ a * m) % 16 = 8 ↔ a = 3) := by
  obtain ⟨j, rfl⟩ := hm
  rcases Nat.lt_or_ge a 4 with ha | ha
  · interval_cases a <;> omega
  · obtain ⟨b, rfl⟩ : ∃ b, a = b + 4 := ⟨a - 4, by omega⟩
    rw [pow_add]
    constructor
    · exact ⟨fun _ => ha, fun _ => ⟨2 ^ b * (2 * j + 1), by ring⟩⟩
    · constructor
      · intro h; exfalso
        have : 2 ^ b * 2 ^ 4 * (2 * j + 1) = 16 * (2 ^ b * (2 * j + 1)) := by ring
        omega
      · intro h; omega

/-- **A227784, part 1.** `a(n) = 15` iff `16 ∣ n`. -/
theorem level_eq_fifteen_iff (n : ℕ) [NeZero n] : level n = 15 ↔ 16 ∣ n := by
  obtain ⟨a, m, hm, hn⟩ := decomp n
  have h15 := level_le_fifteen n
  constructor
  · intro h
    by_contra h16
    have ha : a ≤ 3 := by
      by_contra ha; exact h16 (hn ▸ (two_part hm).1.2 (by omega))
    have : IsSum4 n 7 := hn ▸ glue hm ((show IsSum4 8 7 from ⟨fun _ => 1, by decide⟩).of_dvd
      (by simpa using Nat.pow_dvd_pow 2 ha)) (by norm_num)
    have := (level_le_iff n 7).2 this
    omega
  · intro h16
    have : ¬ level n ≤ 14 := fun h => not_isSum4_of_16 h16 le_rfl ((level_le_iff n 14).1 h)
    omega

/-- **A227784, part 2.** `a(n) = 7` iff `n ≡ 8 (mod 16)`. -/
theorem level_eq_seven_iff (n : ℕ) [NeZero n] : level n = 7 ↔ n % 16 = 8 := by
  obtain ⟨a, m, hm, hn⟩ := decomp n
  constructor
  · intro h
    by_contra h8
    by_cases h16 : 16 ∣ n
    · have := (level_eq_fifteen_iff n).2 h16; omega
    · have ha : a ≤ 2 := by
        by_contra ha
        rcases (show a = 3 ∨ 4 ≤ a by omega) with h3 | h4
        · exact h8 (hn ▸ (two_part hm).2.2 h3)
        · exact h16 (hn ▸ (two_part hm).1.2 h4)
      have : IsSum4 n 4 := hn ▸ glue hm (((show IsSum4 4 3 from ⟨fun _ => 1, by decide⟩).of_dvd
        (by simpa using Nat.pow_dvd_pow 2 ha)).mono (by norm_num)) le_rfl
      have := (level_le_iff n 4).2 this
      omega
  · intro h8
    have h3 : a = 3 := (two_part hm).2.1 (hn ▸ h8)
    subst h3
    have : IsSum4 n 7 := hn ▸ glue hm ⟨fun _ => 1, by decide⟩ (by norm_num)
    have h1 := (level_le_iff n 7).2 this
    have h2 : ¬ level n ≤ 6 := fun h =>
      not_isSum4_of_8 ⟨2 * (n / 16) + 1, by omega⟩ le_rfl ((level_le_iff n 6).1 h)
    omega

/-- **A227784, part 3.** Otherwise `a(n) ≤ 4`. -/
theorem level_le_four (n : ℕ) [NeZero n] (h16 : ¬ 16 ∣ n) (h8 : n % 16 ≠ 8) : level n ≤ 4 := by
  obtain ⟨a, m, hm, hn⟩ := decomp n
  have ha : a ≤ 2 := by
    by_contra ha
    rcases (show a = 3 ∨ 4 ≤ a by omega) with h3 | h4
    · exact h8 (hn ▸ (two_part hm).2.2 h3)
    · exact h16 (hn ▸ (two_part hm).1.2 h4)
  exact (level_le_iff n 4).2 (hn ▸ glue hm (((show IsSum4 4 3 from ⟨fun _ => 1, by decide⟩).of_dvd
    (by simpa using Nat.pow_dvd_pow 2 ha)).mono (by norm_num)) le_rfl)

end A227784
