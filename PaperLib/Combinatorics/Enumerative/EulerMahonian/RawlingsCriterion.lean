module

public import PaperLib.Combinatorics.Enumerative.EulerMahonian.ActiveInsertion

/-!
# Rawlings's Step-Bijection Criteria and Mahonianity of the $r$-Major Index

This module proves the unconditional step-summation recurrence for Rawlings's
`(rDescentCount r, rMajorIndex r)` statistics over `Equiv.Perm (Fin (n + 1))` and deduces
Rawlings's step-bijection equidistribution criteria together with the Mahonianity and $[n]_q!$
generating identities for `rMajorIndex` and `majorIndex` under standard Lean axioms.

## Main declarations

* `Equiv.Perm.sum_perm_succ_rDescentCount_rMajorIndex`: unconditional step summation recurrence
  over `Perm (Fin (n + 1))` for `1 ≤ r`.
* `Equiv.Perm.isREulerMahonian_of_step_bijection`,
  `Equiv.Perm.isREulerMahonian_of_step_bijection_forall`,
  `Equiv.Perm.isEulerMahonian_of_step_bijection`, `Equiv.Perm.isMahonian_of_step_bijection`:
  Rawlings step-bijection equidistribution criteria.
* `Equiv.Perm.rMajorIndex_isMahonian`, `Equiv.Perm.majorIndex_isMahonian`,
  `Equiv.Perm.sum_pow_rMajorIndex_eq_qFactorial`, `Equiv.Perm.sum_pow_majorIndex_qFactorial`,
  `Equiv.Perm.rawlingsCriterion_witness`: Mahonian equidistribution, $[n]_q!$ generating
  identities, and concrete witness.

## References

* Shao-Hua Liu, *New $r$-Euler--Mahonian statistics involving Denert's statistic*,
  arXiv:2508.12717 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Equiv.Perm

/-! ### Step summation recurrence and Rawlings step-bijection criteria -/

section StepCriterion

private def activeSlotIndex {k : ℕ} (A : Finset (Fin k)) (p : Fin k) : Fin k :=
  if hp : p ∈ A then
    ⟨(A.filter fun q ↦ p < q).card, by
      have hlt : (A.filter fun q ↦ p < q).card < A.card :=
        Finset.card_lt_card
          ((Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)).mpr ⟨p, hp, by simp⟩)
      have hA_le : A.card ≤ k := (Finset.card_le_univ A).trans_eq (Fintype.card_fin k)
      omega⟩
  else
    ⟨A.card + (Aᶜ.filter fun q ↦ q < p).card, by
      have hp_compl : p ∈ Aᶜ := Finset.mem_compl.mpr hp
      have hlt : (Aᶜ.filter fun q ↦ q < p).card < Aᶜ.card :=
        Finset.card_lt_card
          ((Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)).mpr ⟨p, hp_compl, by simp⟩)
      have hcompl : Aᶜ.card = k - A.card := by rw [Finset.card_compl, Fintype.card_fin]
      have hA_le : A.card ≤ k := (Finset.card_le_univ A).trans_eq (Fintype.card_fin k)
      omega⟩

private lemma activeSlotIndex_injective {k : ℕ} (A : Finset (Fin k)) :
    Function.Injective (activeSlotIndex A) := by
  have hgt_card {B : Finset (Fin k)} {a b : Fin k} (hb : b ∈ B) (hab : a < b) :
      (B.filter fun q ↦ b < q).card < (B.filter fun q ↦ a < q).card := by
    refine Finset.card_lt_card (Finset.ssubset_iff_of_subset (fun q hq ↦ ?_) |>.mpr
      ⟨b, Finset.mem_filter.mpr ⟨hb, hab⟩, by simp⟩)
    rw [Finset.mem_filter] at hq ⊢
    exact ⟨hq.1, hab.trans hq.2⟩
  have hlt_card {B : Finset (Fin k)} {a b : Fin k} (ha : a ∈ B) (hab : a < b) :
      (B.filter fun q ↦ q < a).card < (B.filter fun q ↦ q < b).card := by
    refine Finset.card_lt_card (Finset.ssubset_iff_of_subset (fun q hq ↦ ?_) |>.mpr
      ⟨a, Finset.mem_filter.mpr ⟨ha, hab⟩, by simp⟩)
    rw [Finset.mem_filter] at hq ⊢
    exact ⟨hq.1, hq.2.trans hab⟩
  intro p₁ p₂ heq
  have hval := congrArg Fin.val heq
  by_cases hp₁ : p₁ ∈ A <;> by_cases hp₂ : p₂ ∈ A
  · simp only [activeSlotIndex, hp₁, ↓reduceDIte, hp₂] at hval
    rcases lt_trichotomy p₁ p₂ with h | rfl | h
    · exact absurd hval (hgt_card hp₂ h).ne'
    · rfl
    · exact absurd hval (hgt_card hp₁ h).ne
  · simp only [activeSlotIndex, hp₁, ↓reduceDIte, hp₂] at hval
    have hlt1 : (A.filter fun q ↦ p₁ < q).card < A.card :=
      Finset.card_lt_card
        (Finset.ssubset_iff_of_subset (Finset.filter_subset _ _) |>.mpr ⟨p₁, hp₁, by simp⟩)
    omega
  · simp only [activeSlotIndex, hp₁, ↓reduceDIte, hp₂] at hval
    have hlt2 : (A.filter fun q ↦ p₂ < q).card < A.card :=
      Finset.card_lt_card
        (Finset.ssubset_iff_of_subset (Finset.filter_subset _ _) |>.mpr ⟨p₂, hp₂, by simp⟩)
    omega
  · simp only [activeSlotIndex, hp₁, ↓reduceDIte, hp₂] at hval
    have hcard_eq : (Aᶜ.filter fun q ↦ q < p₁).card = (Aᶜ.filter fun q ↦ q < p₂).card := by
      omega
    rcases lt_trichotomy p₁ p₂ with h | rfl | h
    · exact absurd hcard_eq (hlt_card (Finset.mem_compl.mpr hp₁) h).ne
    · rfl
    · exact absurd hcard_eq (hlt_card (Finset.mem_compl.mpr hp₂) h).ne'

private lemma sum_perm_succ_rDescentCount_rMajorIndex_of_le {M : Type*} [AddCommMonoid M]
    {n r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n) (f : ℕ × ℕ → M) :
    (∑ σ : Perm (Fin (n + 1)), f (σ.rDescentCount r, σ.rMajorIndex r)) =
      ∑ τ : Perm (Fin n), ∑ c : Fin (n + 1),
        f (if (c : ℕ) < τ.rDescentCount r + r then τ.rDescentCount r else τ.rDescentCount r + 1,
          τ.rMajorIndex r + (c : ℕ)) := by
  rcases n with _ | m
  · omega
  · rw [← (insertMaxPermEquiv (m + 1)).sum_comp, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    simp only [insertMaxPermEquiv_apply]
    let A : Finset (Fin (m + 2)) := Finset.univ.filter (τ.IsActiveInsertPos r)
    have hA : A.card = τ.rDescentCount r + r := card_filter_isActiveInsertPos τ hr hrn
    let g := activeSlotIndex A
    let e : Fin (m + 2) ≃ Fin (m + 2) :=
      Equiv.ofBijective g (Finite.injective_iff_bijective.mp (activeSlotIndex_injective A))
    conv_rhs => rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    change f ((insertMaxPerm p τ).rDescentCount r, (insertMaxPerm p τ).rMajorIndex r) =
      f (if (g p : ℕ) < τ.rDescentCount r + r then τ.rDescentCount r
        else τ.rDescentCount r + 1, τ.rMajorIndex r + (g p : ℕ))
    by_cases hp : p ∈ A
    · have hp_act : τ.IsActiveInsertPos r p := (Finset.mem_filter.mp hp).2
      have hg_lt : (g p : ℕ) < τ.rDescentCount r + r := by
        rw [← hA]
        simp only [g, activeSlotIndex, hp, ↓reduceDIte]
        exact Finset.card_lt_card
          (Finset.ssubset_iff_of_subset (Finset.filter_subset _ _) |>.mpr ⟨p, hp, by simp⟩)
      have hg_val :
          (g p : ℕ) =
            (Finset.univ.filter fun q : Fin (m + 2) ↦ p < q ∧ τ.IsActiveInsertPos r q).card := by
        simp only [g, activeSlotIndex, hp, ↓reduceDIte]
        congr 1; ext q; simp [A, and_comm]
      simp only [hg_lt, ↓reduceIte]
      rw [hg_val, rDescentCount_insertMaxPerm_of_isActiveInsertPos τ hp_act,
        rMajorIndex_insertMaxPerm_of_isActiveInsertPos τ hr hrn hp_act]
    · have hp_not : ¬ τ.IsActiveInsertPos r p := fun h ↦
        hp (Finset.mem_filter.mpr ⟨Finset.mem_univ p, h⟩)
      have hg_nlt : ¬ (g p : ℕ) < τ.rDescentCount r + r := by
        rw [← hA]
        simp only [g, activeSlotIndex, hp, ↓reduceDIte]
        exact Nat.not_lt_of_ge (Nat.le_add_right _ _)
      have hg_val :
          (g p : ℕ) =
            (τ.rDescentCount r + r) +
              (Finset.univ.filter fun q : Fin (m + 2) ↦
                q < p ∧ ¬ τ.IsActiveInsertPos r q).card := by
        simp only [g, activeSlotIndex, hp, ↓reduceDIte, hA]
        congr 2; ext q; simp [A, and_comm]
      simp only [hg_nlt, ↓reduceIte]
      rw [hg_val, rDescentCount_insertMaxPerm_of_not_isActiveInsertPos τ hp_not,
        rMajorIndex_insertMaxPerm_of_not_isActiveInsertPos τ hr hrn hp_not, add_assoc]

private lemma sum_perm_succ_card_inversionsSet {M : Type*} [AddCommMonoid M] (n : ℕ)
    (g : ℕ → M) :
    (∑ σ : Perm (Fin (n + 1)), g σ.inversionsSet.card) =
      ∑ τ : Perm (Fin n), ∑ c : Fin (n + 1), g (τ.inversionsSet.card + (c : ℕ)) := by
  rw [← (insertMaxPermEquiv n).sum_comp, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  simp only [insertMaxPermEquiv_apply]
  rw [← Equiv.sum_comp (Fin.revPerm : Fin (n + 1) ≃ Fin (n + 1))]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [card_inversionsSet_insertMaxPerm, Fin.revPerm_apply, Fin.val_rev]
  exact congrArg (fun k ↦ g (τ.inversionsSet.card + k)) (by omega)

/-- Step summation recurrence for any additive-monoid-valued function of
`(rDescentCount r, rMajorIndex r)` over `Perm (Fin (n + 1))`, for `1 ≤ r`. -/
theorem sum_perm_succ_rDescentCount_rMajorIndex {M : Type*} [AddCommMonoid M] {n r : ℕ}
    (hr : 1 ≤ r) (f : ℕ × ℕ → M) :
    (∑ σ : Perm (Fin (n + 1)), f (σ.rDescentCount r, σ.rMajorIndex r)) =
      ∑ τ : Perm (Fin n), ∑ c : Fin (n + 1),
        f (if (c : ℕ) < τ.rDescentCount r + r then τ.rDescentCount r else τ.rDescentCount r + 1,
          τ.rMajorIndex r + (c : ℕ)) := by
  rcases le_or_gt r n with hrn | hnr
  · exact sum_perm_succ_rDescentCount_rMajorIndex_of_le hr hrn f
  · have hnr1 : n + 1 ≤ r := hnr
    have hnr0 : n ≤ r := Nat.le_of_lt hnr
    have hlhs :
        (∑ σ : Perm (Fin (n + 1)), f (σ.rDescentCount r, σ.rMajorIndex r)) =
          ∑ σ : Perm (Fin (n + 1)), f (0, σ.inversionsSet.card) := by
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [rDescentCount_eq_zero_of_le σ hnr1, rMajorIndex_eq_card_inversionsSet_of_le σ hnr1]
    have hrhs :
        (∑ τ : Perm (Fin n), ∑ c : Fin (n + 1),
            f (if (c : ℕ) < τ.rDescentCount r + r then τ.rDescentCount r
                else τ.rDescentCount r + 1,
              τ.rMajorIndex r + (c : ℕ))) =
          ∑ τ : Perm (Fin n), ∑ c : Fin (n + 1), f (0, τ.inversionsSet.card + (c : ℕ)) := by
      refine Finset.sum_congr rfl fun τ _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
      have hlt : (c : ℕ) < 0 + r := lt_of_lt_of_le c.isLt (by omega)
      rw [rDescentCount_eq_zero_of_le τ hnr0, rMajorIndex_eq_card_inversionsSet_of_le τ hnr0]
      simp only [hlt, ↓reduceIte]
    rw [hlhs, hrhs]
    exact sum_perm_succ_card_inversionsSet n (fun k ↦ f (0, k))

private lemma sum_succ_eq_of_rStep_bijection {M : Type*} [AddCommMonoid M] {r m : ℕ}
    (hr : 1 ≤ r) (st : ∀ n, Perm (Fin n) → ℕ × ℕ)
    (φ : Perm (Fin m) × Fin (m + 1) ≃ Perm (Fin (m + 1)))
    (hφ : ∀ (σ : Perm (Fin m)) (c : Fin (m + 1)),
      (st (m + 1) (φ (σ, c))).1 =
        (if (c : ℕ) < (st m σ).1 + r then (st m σ).1 else (st m σ).1 + 1) ∧
      (st (m + 1) (φ (σ, c))).2 = (st m σ).2 + (c : ℕ))
    (ih : ∀ g : ℕ × ℕ → M,
      (∑ σ : Perm (Fin m), g (st m σ)) =
        ∑ σ : Perm (Fin m), g (σ.rDescentCount r, σ.rMajorIndex r))
    (f : ℕ × ℕ → M) :
    (∑ σ : Perm (Fin (m + 1)), f (st (m + 1) σ)) =
      ∑ σ : Perm (Fin (m + 1)), f (σ.rDescentCount r, σ.rMajorIndex r) := by
  let g : ℕ × ℕ → M := fun p ↦ ∑ c : Fin (m + 1),
    f (if (c : ℕ) < p.1 + r then p.1 else p.1 + 1, p.2 + (c : ℕ))
  calc
    (∑ σ : Perm (Fin (m + 1)), f (st (m + 1) σ))
        = ∑ x : Perm (Fin m) × Fin (m + 1), f (st (m + 1) (φ x)) := (φ.sum_comp _).symm
    _ = ∑ σ : Perm (Fin m), ∑ c : Fin (m + 1), f (st (m + 1) (φ (σ, c))) :=
        Fintype.sum_prod_type _
    _ = ∑ σ : Perm (Fin m), g (st m σ) := by
        refine Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
        obtain ⟨h1, h2⟩ := hφ σ c
        exact congrArg f (Prod.ext h1 h2)
    _ = ∑ σ : Perm (Fin m), g (σ.rDescentCount r, σ.rMajorIndex r) := ih g
    _ = ∑ σ : Perm (Fin (m + 1)), f (σ.rDescentCount r, σ.rMajorIndex r) :=
        (sum_perm_succ_rDescentCount_rMajorIndex hr f).symm

private lemma sum_eq_of_rStep_bijection {M : Type*} [AddCommMonoid M] {r : ℕ} (hr : 1 ≤ r)
    (st : ∀ n, Perm (Fin n) → ℕ × ℕ)
    (hbase : ∀ n ≤ r, IsStatEquidistributedOn n (st n) (fun σ ↦ (0, σ.inversionsSet.card)))
    (hstep : ∀ n, r ≤ n → ∃ φ : Perm (Fin n) × Fin (n + 1) ≃ Perm (Fin (n + 1)),
      ∀ (σ : Perm (Fin n)) (c : Fin (n + 1)),
        (st (n + 1) (φ (σ, c))).1 =
          (if (c : ℕ) < (st n σ).1 + r then (st n σ).1 else (st n σ).1 + 1) ∧
        (st (n + 1) (φ (σ, c))).2 = (st n σ).2 + (c : ℕ))
    (n : ℕ) (f : ℕ × ℕ → M) :
    (∑ σ : Perm (Fin n), f (st n σ)) =
      ∑ σ : Perm (Fin n), f (σ.rDescentCount r, σ.rMajorIndex r) := by
  induction n generalizing f with
  | zero =>
    have hbase0 :
        (∑ σ : Perm (Fin 0), f (st 0 σ)) = ∑ σ : Perm (Fin 0), f (0, σ.inversionsSet.card) :=
      (isStatEquidistributedOn_iff_sum_eq 0 _ _).mp (hbase 0 (Nat.zero_le r)) f
    refine hbase0.trans ?_
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp
  | succ m ih =>
    by_cases hmr : m + 1 ≤ r
    · have hbase_m :
          (∑ σ : Perm (Fin (m + 1)), f (st (m + 1) σ)) =
            ∑ σ : Perm (Fin (m + 1)), f (0, σ.inversionsSet.card) :=
        (isStatEquidistributedOn_iff_sum_eq (m + 1) _ _).mp (hbase (m + 1) hmr) f
      refine hbase_m.trans ?_
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      simp [rDescentCount_eq_zero_of_le σ hmr, rMajorIndex_eq_card_inversionsSet_of_le σ hmr]
    · have hrm : r ≤ m := by omega
      obtain ⟨φ, hφ⟩ := hstep m hrm
      exact sum_succ_eq_of_rStep_bijection hr st φ hφ ih f

/-- **Rawlings's step-bijection criterion ($r$-Euler--Mahonian case)**: if `st n` is
equidistributed with `(0, inversionsSet.card)` for `n ≤ r`, and for every `n ≥ r` there exists a
step bijection `φ : Perm (Fin n) × Fin (n + 1) ≃ Perm (Fin (n + 1))` realizing Rawlings's update
rule, then `st` is $r$-Euler--Mahonian. -/
theorem isREulerMahonian_of_step_bijection {r : ℕ} (hr : 1 ≤ r)
    (st : ∀ n, Perm (Fin n) → ℕ × ℕ)
    (hbase : ∀ n ≤ r, IsStatEquidistributedOn n (st n) (fun σ ↦ (0, σ.inversionsSet.card)))
    (hstep : ∀ n, r ≤ n → ∃ φ : Perm (Fin n) × Fin (n + 1) ≃ Perm (Fin (n + 1)),
      ∀ (σ : Perm (Fin n)) (c : Fin (n + 1)),
        (st (n + 1) (φ (σ, c))).1 =
          (if (c : ℕ) < (st n σ).1 + r then (st n σ).1 else (st n σ).1 + 1) ∧
        (st (n + 1) (φ (σ, c))).2 = (st n σ).2 + (c : ℕ)) :
    IsREulerMahonian r st := by
  rw [isREulerMahonian_def, isStatEquidistributed_def]
  intro n
  exact isStatEquidistributedOn_of_sum_eq_nat (sum_eq_of_rStep_bijection hr st hbase hstep n)

/-- **Rawlings's step-bijection criterion ($r$-Euler--Mahonian case from `n = 0`)**: if `st 0`
vanishes identically and for every `n : ℕ` there exists a step bijection
`φ : Perm (Fin n) × Fin (n + 1) ≃ Perm (Fin (n + 1))` realizing Rawlings's update rule, then
`st` is $r$-Euler--Mahonian. -/
theorem isREulerMahonian_of_step_bijection_forall {r : ℕ} (hr : 1 ≤ r)
    (st : ∀ n, Perm (Fin n) → ℕ × ℕ)
    (h0 : ∀ σ : Perm (Fin 0), st 0 σ = (0, 0))
    (hstep : ∀ n : ℕ, ∃ φ : Perm (Fin n) × Fin (n + 1) ≃ Perm (Fin (n + 1)),
      ∀ (σ : Perm (Fin n)) (c : Fin (n + 1)),
        (st (n + 1) (φ (σ, c))).1 =
          (if (c : ℕ) < (st n σ).1 + r then (st n σ).1 else (st n σ).1 + 1) ∧
        (st (n + 1) (φ (σ, c))).2 = (st n σ).2 + (c : ℕ)) :
    IsREulerMahonian r st := by
  rw [isREulerMahonian_def, isStatEquidistributed_def]
  intro n
  refine isStatEquidistributedOn_of_sum_eq_nat fun f ↦ ?_
  induction n generalizing f with
  | zero =>
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [h0 σ, rDescentCount_eq_zero_of_le σ (Nat.zero_le r), rMajorIndex_zero]
  | succ m ih =>
    obtain ⟨φ, hφ⟩ := hstep m
    exact sum_succ_eq_of_rStep_bijection hr st φ hφ ih f

/-- **Rawlings's step-bijection criterion (Euler--Mahonian case)**: if `st 0` and `st 1` vanish
identically and for every `n ≥ 1` there exists a step bijection realizing Rawlings's `r = 1`
update rule, then `st` is Euler--Mahonian. -/
theorem isEulerMahonian_of_step_bijection (st : ∀ n, Perm (Fin n) → ℕ × ℕ)
    (h0 : ∀ σ : Perm (Fin 0), st 0 σ = (0, 0))
    (h1 : ∀ σ : Perm (Fin 1), st 1 σ = (0, 0))
    (hstep : ∀ n, 1 ≤ n → ∃ φ : Perm (Fin n) × Fin (n + 1) ≃ Perm (Fin (n + 1)),
      ∀ (σ : Perm (Fin n)) (c : Fin (n + 1)),
        (st (n + 1) (φ (σ, c))).1 =
          (if (c : ℕ) < (st n σ).1 + 1 then (st n σ).1 else (st n σ).1 + 1) ∧
        (st (n + 1) (φ (σ, c))).2 = (st n σ).2 + (c : ℕ)) :
    IsEulerMahonian st := by
  rw [← isREulerMahonian_one_iff]
  refine isREulerMahonian_of_step_bijection (r := 1) le_rfl st (fun n hn ↦ ?_) hstep
  have hcases : n = 0 ∨ n = 1 := by omega
  rcases hcases with rfl | rfl
  · have heq : st 0 = (fun σ : Perm (Fin 0) ↦ (0, σ.inversionsSet.card)) := by
      ext σ <;> simp [h0 σ]
    rw [heq]
  · have heq : st 1 = (fun σ : Perm (Fin 1) ↦ (0, σ.inversionsSet.card)) := by
      ext σ <;> simp [h1 σ]
    rw [heq]

private lemma sum_eq_of_mahonian_step_bijection {M : Type*} [AddCommMonoid M]
    (h : ℕ) (hh : 1 ≤ h) (st : ∀ n, Perm (Fin n) → ℕ)
    (hbase : ∀ n < h, IsStatEquidistributedOn n (st n) (fun σ ↦ σ.inversionsSet.card))
    (hstep : ∀ n, h ≤ n + 1 → ∃ φ : Perm (Fin n) × Fin (n + 1) ≃ Perm (Fin (n + 1)),
      ∀ (σ : Perm (Fin n)) (c : Fin (n + 1)), st (n + 1) (φ (σ, c)) = st n σ + (c : ℕ))
    (n : ℕ) (f : ℕ → M) :
    (∑ σ : Perm (Fin n), f (st n σ)) = ∑ σ : Perm (Fin n), f σ.inversionsSet.card := by
  induction n generalizing f with
  | zero =>
    exact (isStatEquidistributedOn_iff_sum_eq 0 _ _).mp (hbase 0 (by omega)) f
  | succ m ih =>
    by_cases hmh : m + 1 < h
    · exact (isStatEquidistributedOn_iff_sum_eq (m + 1) _ _).mp (hbase (m + 1) hmh) f
    · have hle : h ≤ m + 1 := Nat.le_of_not_lt hmh
      obtain ⟨φ, hφ⟩ := hstep m hle
      let g : ℕ → M := fun x ↦ ∑ c : Fin (m + 1), f (x + (c : ℕ))
      calc
        (∑ σ : Perm (Fin (m + 1)), f (st (m + 1) σ))
            = ∑ x : Perm (Fin m) × Fin (m + 1), f (st (m + 1) (φ x)) := (φ.sum_comp _).symm
        _ = ∑ σ : Perm (Fin m), ∑ c : Fin (m + 1), f (st (m + 1) (φ (σ, c))) :=
            Fintype.sum_prod_type _
        _ = ∑ σ : Perm (Fin m), g (st m σ) := by
            refine Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
            rw [hφ σ c]
        _ = ∑ σ : Perm (Fin m), g σ.inversionsSet.card := ih g
        _ = ∑ σ : Perm (Fin (m + 1)), f σ.inversionsSet.card :=
            (sum_perm_succ_card_inversionsSet m f).symm

/-- **Step-bijection criterion for Mahonian statistics**: for `1 ≤ h`, if `st n` is
equidistributed with `inversionsSet.card` for `n < h` and for every `n` with `h ≤ n + 1` there
exists a step bijection `φ : Perm (Fin n) × Fin (n + 1) ≃ Perm (Fin (n + 1))` satisfying
`st (n + 1) (φ (σ, c)) = st n σ + c`, then `st` is Mahonian. -/
theorem isMahonian_of_step_bijection (h : ℕ) (hh : 1 ≤ h) (st : ∀ n, Perm (Fin n) → ℕ)
    (hbase : ∀ n < h, IsStatEquidistributedOn n (st n) (fun σ ↦ σ.inversionsSet.card))
    (hstep : ∀ n, h ≤ n + 1 → ∃ φ : Perm (Fin n) × Fin (n + 1) ≃ Perm (Fin (n + 1)),
      ∀ (σ : Perm (Fin n)) (c : Fin (n + 1)), st (n + 1) (φ (σ, c)) = st n σ + (c : ℕ)) :
    IsMahonian st := by
  rw [isMahonian_def, isStatEquidistributed_def]
  intro n
  exact isStatEquidistributedOn_of_sum_eq_nat
    (sum_eq_of_mahonian_step_bijection h hh st hbase hstep n)

private lemma rMajorIndex_zero_eq_rMajorIndex_one {n : ℕ} (σ : Perm (Fin n)) :
    σ.rMajorIndex 0 = σ.rMajorIndex 1 := by
  rw [rMajorIndex_one, rMajorIndex_def, majorIndex_def]
  have hdes : σ.rDescentSet 0 = σ.descentSet := by
    ext i
    simp only [mem_rDescentSet_iff, isRDescentAt_iff, add_zero, mem_descentSet_iff,
      isDescentAt_iff]
    constructor
    · rintro ⟨h, hle⟩
      refine ⟨h, lt_of_le_of_ne (Fin.le_def.mpr hle) ?_⟩
      intro heq
      have hidx := congrArg Fin.val (σ.injective heq)
      simp at hidx
    · rintro ⟨h, hlt⟩
      exact ⟨h, (Fin.lt_def.mp hlt).le⟩
  have hinv : σ.rInversions 0 = ∅ := by
    ext ⟨i, j⟩
    simp only [mem_rInversions_iff, Fin.lt_def, add_zero, Finset.notMem_empty, iff_false, not_and]
    intro _ hji hlt
    omega
  rw [hdes, hinv, Finset.card_empty, add_zero]

private lemma sum_rMajorIndex_eq_sum_card_inversionsSet {M : Type*} [AddCommMonoid M] {r : ℕ}
    (hr : 1 ≤ r) (n : ℕ) (g : ℕ → M) :
    (∑ σ : Perm (Fin n), g (σ.rMajorIndex r)) =
      ∑ σ : Perm (Fin n), g σ.inversionsSet.card := by
  induction n generalizing g with
  | zero =>
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [rMajorIndex_zero, card_inversionsSet_zero]
  | succ m ih =>
    let G : ℕ → M := fun x ↦ ∑ c : Fin (m + 1), g (x + (c : ℕ))
    calc
      (∑ σ : Perm (Fin (m + 1)), g (σ.rMajorIndex r))
          = ∑ σ : Perm (Fin (m + 1)),
              (fun p : ℕ × ℕ ↦ g p.2) (σ.rDescentCount r, σ.rMajorIndex r) := rfl
      _ = ∑ τ : Perm (Fin m), ∑ c : Fin (m + 1), g (τ.rMajorIndex r + (c : ℕ)) :=
            sum_perm_succ_rDescentCount_rMajorIndex hr (fun p : ℕ × ℕ ↦ g p.2)
      _ = ∑ τ : Perm (Fin m), G (τ.rMajorIndex r) := rfl
      _ = ∑ τ : Perm (Fin m), G τ.inversionsSet.card := ih G
      _ = ∑ σ : Perm (Fin (m + 1)), g σ.inversionsSet.card :=
            (sum_perm_succ_card_inversionsSet m g).symm

/-- Rawlings's $r$-major index `rMajorIndex r` is Mahonian for every `r : ℕ`. -/
theorem rMajorIndex_isMahonian (r : ℕ) : IsMahonian (fun _ σ ↦ σ.rMajorIndex r) := by
  rw [isMahonian_def, isStatEquidistributed_def]
  intro n
  refine isStatEquidistributedOn_of_sum_eq_nat fun g ↦ ?_
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp_rw [rMajorIndex_zero_eq_rMajorIndex_one]
    exact sum_rMajorIndex_eq_sum_card_inversionsSet le_rfl n g
  · exact sum_rMajorIndex_eq_sum_card_inversionsSet hr n g

/-- MacMahon's classical major index `majorIndex` is Mahonian. -/
theorem majorIndex_isMahonian : IsMahonian (fun _ σ ↦ σ.majorIndex) := by
  have h : (fun (n : ℕ) (σ : Perm (Fin n)) ↦ σ.majorIndex) =
      (fun n (σ : Perm (Fin n)) ↦ σ.rMajorIndex 1) := by
    funext _ σ
    exact (rMajorIndex_one σ).symm
  rw [h]
  exact rMajorIndex_isMahonian 1

/-- Generating polynomial identity for Rawlings's $r$-major index over any commutative semiring
`R`: $\sum_{\sigma \in \mathfrak{S}_n} q^{r\mathrm{maj}(\sigma)} = [n]_q!$. -/
theorem sum_pow_rMajorIndex_eq_qFactorial {R : Type*} [CommSemiring R] (q : R) (n r : ℕ) :
    (∑ σ : Perm (Fin n), q ^ σ.rMajorIndex r) = QAnalogue.qFactorial q n :=
  ((rMajorIndex_isMahonian r).sum_eq n (fun k ↦ q ^ k)).trans
    (sum_pow_card_inversionsSet_eq_qFactorial q n)

/-- MacMahon's $q$-factorial generating identity for the classical major index over any
commutative semiring `R`: $\sum_{\sigma \in \mathfrak{S}_n} q^{\mathrm{maj}(\sigma)} = [n]_q!$. -/
theorem sum_pow_majorIndex_qFactorial {R : Type*} [CommSemiring R] (q : R) (n : ℕ) :
    (∑ σ : Perm (Fin n), q ^ σ.majorIndex) = QAnalogue.qFactorial q n :=
  (majorIndex_isMahonian.sum_eq n (fun k ↦ q ^ k)).trans
    (sum_pow_card_inversionsSet_eq_qFactorial q n)

end StepCriterion

/-! ### Non-vacuity witness -/

section Witnesses

/-- Concrete evaluation witness on `Perm (Fin 3)` checking `sum_pow_rMajorIndex_eq_qFactorial` and
`sum_pow_majorIndex_qFactorial` at `q = 2` (`[3]_2! = 1 * 3 * 7 = 21`). -/
theorem rawlingsCriterion_witness :
    (∑ σ : Perm (Fin 3), (2 : ℕ) ^ σ.rMajorIndex 2) = 21 ∧
      (∑ σ : Perm (Fin 3), (2 : ℕ) ^ σ.majorIndex) = 21 ∧
      QAnalogue.qFactorial (2 : ℕ) 3 = 21 := by
  rw [sum_pow_rMajorIndex_eq_qFactorial (2 : ℕ) 3 2, sum_pow_majorIndex_qFactorial (2 : ℕ) 3]
  decide

end Witnesses

end Equiv.Perm
