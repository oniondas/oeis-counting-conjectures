import Mathlib

/-!
# A216971: `n` divides every entry of row `n`

`T(n,k)` is the number of maps `f : [n] → [n]` with exactly `k` non-recurrent points `x`
such that `f x` is recurrent. (A point is recurrent if it lies on a cycle of `f`, i.e. it is
a periodic point.) Conjecture (J. Perry, 2012): `n ∣ T(n,k)` for all `n ≥ 1`, `k`.
-/

namespace A216971

open Function Finset Classical

set_option linter.deprecated false

variable {n : ℕ}

/-- The set of recurrent (periodic) points of `f`. -/
noncomputable def recSet (f : Fin n → Fin n) : Finset (Fin n) :=
  univ.filter (· ∈ periodicPts f)

/-- The statistic: number of non-recurrent `x` with `f x` recurrent. -/
noncomputable def stat (f : Fin n → Fin n) : ℕ :=
  (univ.filter fun x => x ∉ periodicPts f ∧ f x ∈ periodicPts f).card

/-- `T(n, k)`. -/
noncomputable def T (n k : ℕ) : ℕ := (univ.filter fun f : Fin n → Fin n => stat f = k).card

lemma mem_recSet {f : Fin n → Fin n} {x : Fin n} : x ∈ recSet f ↔ x ∈ periodicPts f := by
  simp [recSet]

/-! ### Conjugation invariance -/

section conj

variable (σ : Equiv.Perm (Fin n)) (f : Fin n → Fin n)

/-- Conjugate of `f` by `σ`. -/
def conj : Fin n → Fin n := σ ∘ f ∘ σ.symm

lemma conj_iterate (j : ℕ) (x : Fin n) : (conj σ f)^[j] (σ x) = σ (f^[j] x) := by
  have : Semiconj σ f (conj σ f) := fun y => by simp [conj]
  exact (this.iterate_right j x).symm

lemma mem_periodicPts_conj (x : Fin n) :
    σ x ∈ periodicPts (conj σ f) ↔ x ∈ periodicPts f := by
  constructor
  · rintro ⟨p, hp, hpx⟩
    refine ⟨p, hp, ?_⟩
    have : σ (f^[p] x) = σ x := by rw [← conj_iterate]; exact hpx
    exact σ.injective this
  · rintro ⟨p, hp, hpx⟩
    refine ⟨p, hp, ?_⟩
    change (conj σ f)^[p] (σ x) = σ x
    rw [conj_iterate, hpx.eq]

lemma recSet_conj : recSet (conj σ f) = (recSet f).map σ.toEmbedding := by
  ext y
  obtain ⟨x, rfl⟩ := σ.surjective y
  simp [mem_recSet, mem_periodicPts_conj]

lemma stat_conj : stat (conj σ f) = stat f := by
  unfold stat
  symm
  refine card_nbij' σ σ.symm ?_ ?_ ?_ ?_
  · intro x hx
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx ⊢
    have : conj σ f (σ x) = σ (f x) := by simp [conj]
    rw [mem_periodicPts_conj, this, mem_periodicPts_conj]
    exact hx
  · intro y hy
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hy ⊢
    obtain ⟨x, rfl⟩ := σ.surjective y
    have : conj σ f (σ x) = σ (f x) := by simp [conj]
    rw [mem_periodicPts_conj, this, mem_periodicPts_conj] at hy
    simpa using hy
  · intro x _; simp
  · intro y _; simp

lemma conj_conj_symm : conj σ.symm (conj σ f) = f := by
  funext x; simp [conj]

end conj

/-- `A(R)`: number of maps with statistic `k` and recurrent set exactly `R`. -/
noncomputable def A (k : ℕ) (R : Finset (Fin n)) : ℕ :=
  (univ.filter fun f : Fin n → Fin n => stat f = k ∧ recSet f = R).card

lemma A_map (k : ℕ) (R : Finset (Fin n)) (σ : Equiv.Perm (Fin n)) :
    A k (R.map σ.toEmbedding) = A k R := by
  unfold A
  symm
  refine card_nbij' (conj σ) (conj σ.symm) ?_ ?_ ?_ ?_
  · intro f hf
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hf ⊢
    rw [stat_conj, recSet_conj, hf.2]; exact ⟨hf.1, rfl⟩
  · intro g hg
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hg ⊢
    rw [stat_conj, recSet_conj, hg.2]
    refine ⟨hg.1, ?_⟩
    ext x; simp
  · intro f _; exact conj_conj_symm σ f
  · intro g _
    have := conj_conj_symm σ.symm g
    simpa using this

lemma A_eq_of_card_eq (k : ℕ) {R R' : Finset (Fin n)} (h : R.card = R'.card) :
    A k R = A k R' := by
  have e : {x // x ∈ R} ≃ {x // x ∈ R'} := Fintype.equivOfCardEq (by simpa using h)
  let σ : Equiv.Perm (Fin n) := e.extendSubtype
  have hmap : R.map σ.toEmbedding = R' := by
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      simp only [mem_map, Equiv.coe_toEmbedding] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      exact Equiv.extendSubtype_mem e x hx
    · simp [h]
  rw [← hmap, A_map]

/-! ### Modifying `f` on its recurrent set -/

section modify

variable (f : Fin n → Fin n) (R : Finset (Fin n)) (τ : Equiv.Perm (Fin n))

/-- Post-compose `f` with `τ` on `R`. -/
def modify : Fin n → Fin n := fun x => if x ∈ R then τ (f x) else f x

variable {f R τ}

lemma maps_periodicPts {x : Fin n} (hx : x ∈ periodicPts f) : f x ∈ periodicPts f :=
  (bijOn_periodicPts (f := f)).mapsTo hx

lemma modify_mem_periodicPts (hR : ∀ x, x ∈ R ↔ x ∈ periodicPts f)
    (hτ : ∀ y ∈ R, τ y ∈ R) (x : Fin n) : x ∈ periodicPts (modify f R τ) ↔ x ∈ R := by
  have hinv : ∀ y ∈ R, modify f R τ y ∈ R := fun y hy => by
    simp only [modify, if_pos hy]
    exact hτ _ ((hR _).mpr (maps_periodicPts ((hR y).mp hy)))
  constructor
  · rintro ⟨p, hp, hpx⟩
    by_contra hxR
    -- the orbit of x never enters R
    have hout : ∀ j, (modify f R τ)^[j] x ∉ R := by
      intro j hj
      have hstay : ∀ i, (modify f R τ)^[i + j] x ∈ R := by
        intro i
        induction i with
        | zero => simpa using hj
        | succ i ih =>
          rw [show i + 1 + j = (i + j) + 1 by ring, iterate_succ_apply']
          exact hinv _ ih
      have : (modify f R τ)^[p * j] x = x := (hpx.mul_const j).eq
      have hpj : p * j = (p * j - j) + j := by
        have : j ≤ p * j := Nat.le_mul_of_pos_left j hp
        omega
      have := hstay (p * j - j)
      rw [← hpj, ‹(modify f R τ)^[p * j] x = x›] at this
      exact hxR this
    have hagree : ∀ j, (modify f R τ)^[j] x = f^[j] x := by
      intro j
      induction j with
      | zero => rfl
      | succ j ih =>
        rw [iterate_succ_apply', iterate_succ_apply', ← ih]
        simp only [modify, if_neg (hout j)]
    have : IsPeriodicPt f p x := by
      unfold IsPeriodicPt IsFixedPt
      rw [← hagree]; exact hpx
    exact hxR ((hR x).mpr ⟨p, hp, this⟩)
  · intro hx
    -- restrict to R
    let g' : R → R := fun y => ⟨modify f R τ y, hinv y y.2⟩
    have hinjf : Set.InjOn f (periodicPts f) := (bijOn_periodicPts (f := f)).injOn
    have hg' : Injective g' := by
      rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
      simp only [g', modify, if_pos ha, if_pos hb, Subtype.mk.injEq] at hab
      have := τ.injective hab
      exact Subtype.ext (hinjf ((hR a).mp ha) ((hR b).mp hb) this)
    obtain ⟨p, hp, hpx⟩ := hg'.mem_periodicPts ⟨x, hx⟩
    have hval : ∀ j (y : R), ((g'^[j]) y).1 = (modify f R τ)^[j] y.1 := by
      intro j
      induction j with
      | zero => intro y; rfl
      | succ j ih =>
        intro y
        rw [iterate_succ_apply', iterate_succ_apply', ← ih]
    refine ⟨p, hp, ?_⟩
    have := congrArg Subtype.val hpx.eq
    rw [hval] at this
    exact this

lemma stat_modify (hR : ∀ x, x ∈ R ↔ x ∈ periodicPts f) (hτ : ∀ y ∈ R, τ y ∈ R) :
    stat (modify f R τ) = stat f := by
  unfold stat
  congr 1
  ext x
  simp only [mem_filter, mem_univ, true_and, modify_mem_periodicPts hR hτ, ← hR]
  constructor
  · rintro ⟨h1, h2⟩
    simp only [modify, if_neg h1] at h2
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    simp only [modify, if_neg h1]
    exact ⟨h1, h2⟩

lemma recSet_modify (hR : ∀ x, x ∈ R ↔ x ∈ periodicPts f) (hτ : ∀ y ∈ R, τ y ∈ R) :
    recSet (modify f R τ) = R := by
  ext x; rw [mem_recSet, modify_mem_periodicPts hR hτ]

lemma modify_modify_swap (v w : Fin n) :
    modify (modify f R (Equiv.swap v w)) R (Equiv.swap v w) = f := by
  funext x
  by_cases hx : x ∈ R <;> simp [modify, hx]

end modify

/-- `|R|` divides `A(R)` for nonempty `R`. -/
lemma card_dvd_A (k : ℕ) {R : Finset (Fin n)} (hR : R.Nonempty) : R.card ∣ A k R := by
  obtain ⟨r, hr⟩ := hR
  set S := univ.filter fun f : Fin n → Fin n => stat f = k ∧ recSet f = R with hS
  have hmem : ∀ f ∈ S, ∀ x, x ∈ R ↔ x ∈ periodicPts f := by
    intro f hf x
    simp only [hS, mem_filter, mem_univ, true_and] at hf
    rw [← hf.2, mem_recSet]
  have hmaps : ∀ f ∈ S, f r ∈ R := by
    intro f hf
    rw [hmem f hf] at hr ⊢
    exact maps_periodicPts hr
  have hsum := card_eq_sum_card_fiberwise (f := fun f : Fin n → Fin n => f r) hmaps
  have hconst : ∀ v ∈ R, (S.filter fun f => f r = v).card = (S.filter fun f => f r = r).card := by
    intro v hv
    have hsw : ∀ y ∈ R, Equiv.swap v r y ∈ R := by
      intro y hy
      rcases eq_or_ne y v with rfl | h1
      · simpa using hr
      rcases eq_or_ne y r with rfl | h2
      · simpa using hv
      rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; exact hy
    have hmodS : ∀ f ∈ S, modify f R (Equiv.swap v r) ∈ S := by
      intro f hf
      have := hmem f hf
      simp only [hS, mem_filter, mem_univ, true_and] at hf ⊢
      rw [stat_modify this hsw, recSet_modify this hsw]
      exact ⟨hf.1, rfl⟩
    refine card_nbij' (fun f => modify f R (Equiv.swap v r))
      (fun f => modify f R (Equiv.swap v r)) ?_ ?_ ?_ ?_
    · intro f hf
      simp only [coe_filter, Set.mem_ofPred_eq] at hf ⊢
      refine ⟨hmodS f hf.1, ?_⟩
      simp [modify, hr, hf.2]
    · intro f hf
      simp only [coe_filter, Set.mem_ofPred_eq] at hf ⊢
      refine ⟨hmodS f hf.1, ?_⟩
      simp [modify, hr, hf.2]
    · intro f _; exact modify_modify_swap v r
    · intro f _; exact modify_modify_swap v r
  rw [sum_const_nat hconst] at hsum
  unfold A
  rw [← hS, hsum]
  exact dvd_mul_right _ _

/-- Every self-map of a nonempty finite type has a periodic point. -/
lemma exists_periodicPt (hn : 0 < n) (f : Fin n → Fin n) : ∃ x, x ∈ periodicPts f := by
  let x0 : Fin n := ⟨0, hn⟩
  obtain ⟨i, j, hij, hne⟩ : ∃ i j, f^[i] x0 = f^[j] x0 ∧ i ≠ j := by
    simpa [Injective] using not_injective_infinite_finite (fun i : ℕ => f^[i] x0)
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · refine ⟨f^[i] x0, mk_mem_periodicPts (n := j - i) (by omega) ?_⟩
    unfold IsPeriodicPt IsFixedPt
    rw [← iterate_add_apply, Nat.sub_add_cancel hlt.le, hij]
  · refine ⟨f^[j] x0, mk_mem_periodicPts (n := i - j) (by omega) ?_⟩
    unfold IsPeriodicPt IsFixedPt
    rw [← iterate_add_apply, Nat.sub_add_cancel hlt.le, hij]

lemma A_empty (hn : 0 < n) (k : ℕ) : A k (∅ : Finset (Fin n)) = 0 := by
  unfold A
  rw [card_eq_zero, filter_eq_empty_iff]
  rintro f - ⟨-, h⟩
  obtain ⟨x, hx⟩ := exists_periodicPt hn f
  have : x ∈ recSet f := mem_recSet.mpr hx
  rw [h] at this
  simp at this

/-- **A216971 (Perry's conjecture).** For `n ≥ 1`, `n` divides `T(n,k)`. -/
theorem dvd_T (hn : 0 < n) (k : ℕ) : n ∣ T n k := by
  -- representative value of `A` on sets of each size
  let A' : ℕ → ℕ := fun m =>
    if h : ∃ R : Finset (Fin n), R.card = m then A k (Classical.choose h) else 0
  have hA' : ∀ R : Finset (Fin n), A k R = A' R.card := by
    intro R
    have h : ∃ R' : Finset (Fin n), R'.card = R.card := ⟨R, rfl⟩
    simp only [A', dif_pos h]
    exact A_eq_of_card_eq k (Classical.choose_spec h).symm
  have hT : T n k = ∑ R ∈ (univ : Finset (Fin n)).powerset, A' R.card := by
    unfold T
    rw [card_eq_sum_card_fiberwise (f := recSet) (t := (univ : Finset (Fin n)).powerset)
      (fun f _ => by simp)]
    refine sum_congr rfl fun R _ => ?_
    rw [← hA']
    unfold A
    congr 1
    ext f; simp [and_comm]
  rw [hT, sum_powerset_apply_card, card_univ, Fintype.card_fin]
  apply dvd_sum
  intro m hm
  rw [smul_eq_mul]
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · have : A' 0 = 0 := by
      have h0 := hA' (∅ : Finset (Fin n))
      rw [A_empty hn k, card_empty] at h0
      exact h0.symm
    simp [this]
  · -- pick a set of size m
    have hmn : m ≤ n := by simpa [Nat.lt_succ_iff] using hm
    obtain ⟨R, -, hRc⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n)))
      (by simpa using hmn)
    have hRne : R.Nonempty := card_pos.mp (by omega)
    obtain ⟨c, hc⟩ := card_dvd_A k hRne
    rw [hA', hRc] at hc
    rw [hc]
    -- n ∣ C(n,m) * m
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have key := Nat.add_one_mul_choose_eq n' m'
    exact ⟨Nat.choose n' m' * c, by rw [← mul_assoc, ← key]; ring⟩

end A216971
