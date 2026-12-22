module

public import PaperLib.Probability.Gaussian.OrderStat.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Probability.Distributions.Uniform

import Mathlib.Data.Fintype.Perm
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric

/-!
# Randomized Tie-Breaking for Finite-Family Order Statistics

This module constructs the randomized tie-breaking surrogate `ProbabilityTheory.kTildeMax` over
`ProbabilityTheory.OrderStatTieSpace`, together with its uniform marginal laws, coupling lower
bound, level-set dominance, and marginal integral decomposition:

1. **Tie-breaking space and uniform measure (`ProbabilityTheory.OrderStatTieSpace`,
   `ProbabilityTheory.tieMeasure`)**:
   product structure of permutations of `k`-subsets and permutations of coordinate indices,
   equipped with the discrete measurable space, finiteness/decidable equality instances, and the
   uniform probability measure.
2. **Randomized argmax selection and surrogate (`ProbabilityTheory.permArgmin`,
   `ProbabilityTheory.randomArgmaxSet`, `ProbabilityTheory.randomArgmaxIndex`,
   `ProbabilityTheory.kTildeMax`)**:
   uniform selection of a maximizing `k`-subset and coordinate index within it, membership laws,
   upper bound by the coordinate maximum, and joint measurability.
3. **Marginal laws and coupling bounds (`ProbabilityTheory.tieMeasure_randomArgmaxSet_eq`,
   `ProbabilityTheory.tieMeasure_mem_randomArgmaxSet_eq`,
   `ProbabilityTheory.tieMeasure_randomArgmaxIndex_eq`,
   `ProbabilityTheory.measureReal_descOrderStat_eq_kTildeMax_ge`,
   `ProbabilityTheory.measureReal_descOrderStat_mem_le_mul_kTildeMax`,
   `ProbabilityTheory.measureReal_kTildeMax_mem_eq_sum`)**:
   exact uniform marginal laws, the `1 / k` coupling lower bound, `k`-factor level-set
   dominance for `Statistics.descOrderStat`, and the weighted marginal integral formula.

## References

* Damian Kozbur, *Dimension-Free Anticoncentration Bounds for Gaussian Order Statistics with
  Discussion of Applications to Multiple Testing*, arXiv:2107.10766 (2021) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Finset

namespace ProbabilityTheory

/-! ### 1. Tie-Breaking Sample Space and Uniform Measure -/

section TieSpace

/-- The uniform tie-breaking sample space `Perm {A : Finset ι // #A = k} × Perm ι` used to
select a maximizing `k`-subset and then a minimizing index within it. -/
@[ext]
structure OrderStatTieSpace (ι : Type*) (k : ℕ) where
  /-- Permutation selecting a maximizing `k`-subset from `kSubsetArgmax k x`. -/
  subsetPerm : Equiv.Perm {A : Finset ι // #A = k}
  /-- Permutation selecting an index inside the chosen `k`-subset. -/
  indexPerm : Equiv.Perm ι

instance instMeasurableSpaceOrderStatTieSpace (ι : Type*) (k : ℕ) :
    MeasurableSpace (OrderStatTieSpace ι k) := ⊤

instance instMeasurableSingletonClassOrderStatTieSpace (ι : Type*) (k : ℕ) :
    MeasurableSingletonClass (OrderStatTieSpace ι k) := ⟨fun _ ↦ trivial⟩

instance instNonemptyOrderStatTieSpace (ι : Type*) (k : ℕ) :
    Nonempty (OrderStatTieSpace ι k) :=
  ⟨⟨1, 1⟩⟩

private def orderStatTieSpaceEquiv (ι : Type*) (k : ℕ) :
    OrderStatTieSpace ι k ≃ Equiv.Perm {A : Finset ι // #A = k} × Equiv.Perm ι where
  toFun t := (t.subsetPerm, t.indexPerm)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instFiniteOrderStatTieSpace (ι : Type*) [Finite ι] (k : ℕ) :
    Finite (OrderStatTieSpace ι k) :=
  Finite.of_equiv _
    { toFun := fun p : Equiv.Perm {A : Finset ι // #A = k} × Equiv.Perm ι ↦
        (⟨p.1, p.2⟩ : OrderStatTieSpace ι k)
      invFun := fun t ↦ (t.subsetPerm, t.indexPerm)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

instance instFintypeOrderStatTieSpace (ι : Type*) [Fintype ι] [DecidableEq ι] (k : ℕ) :
    Fintype (OrderStatTieSpace ι k) :=
  Fintype.ofEquiv _
    { toFun := fun p : Equiv.Perm {A : Finset ι // #A = k} × Equiv.Perm ι ↦
        (⟨p.1, p.2⟩ : OrderStatTieSpace ι k)
      invFun := fun t ↦ (t.subsetPerm, t.indexPerm)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

instance instDecidableEqOrderStatTieSpace (ι : Type*) [Fintype ι] [DecidableEq ι] (k : ℕ) :
    DecidableEq (OrderStatTieSpace ι k) :=
  fun a b ↦ decidable_of_iff (a.subsetPerm = b.subsetPerm ∧ a.indexPerm = b.indexPerm)
    OrderStatTieSpace.ext_iff.symm

/-- The uniform probability measure on `OrderStatTieSpace ι k`. -/
def tieMeasure (ι : Type*) [Fintype ι] (k : ℕ) : Measure (OrderStatTieSpace ι k) := by
  classical
  exact Measure.uniformOfFinset (Finset.univ : Finset (OrderStatTieSpace ι k))

/-- Defining formula for `ProbabilityTheory.tieMeasure`. -/
theorem tieMeasure_def (ι : Type*) [Fintype ι] [DecidableEq ι] (k : ℕ) :
    tieMeasure ι k = Measure.uniformOfFinset (Finset.univ : Finset (OrderStatTieSpace ι k)) := by
  classical
  dsimp only [tieMeasure]
  exact congrArg Measure.uniformOfFinset (by ext t; simp)

instance instIsProbabilityMeasureTieMeasure (ι : Type*) [Fintype ι] (k : ℕ) :
    IsProbabilityMeasure (tieMeasure ι k) := by
  classical
  refine ⟨?_⟩
  rw [tieMeasure_def, Measure.uniformOfFinset_apply]
  simp only [Set.mem_univ, Finset.filter_true, Finset.card_univ]
  exact ENNReal.div_self (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) (ENNReal.natCast_ne_top _)

/-- Deterministic permutation-based tie-breaker selecting an element from a nonempty finset
`S : Finset α` given `σ : Equiv.Perm α`. -/
def permArgmin {α : Type*} [Fintype α]
    (S : Finset α) (hS : S.Nonempty) (σ : Equiv.Perm α) : α :=
  σ.symm ((Fintype.equivFin α).symm (S.inf' hS fun a ↦ Fintype.equivFin α (σ a)))

/-- `permArgmin` on a singleton finset returns its sole element. -/
@[simp]
theorem permArgmin_singleton {α : Type*} [Fintype α] (a : α) (σ : Equiv.Perm α) :
    permArgmin {a} (Finset.singleton_nonempty a) σ = a := by
  dsimp only [permArgmin]
  rw [Finset.inf'_singleton, Equiv.symm_apply_apply, Equiv.symm_apply_apply]

private lemma permArgmin_mem {α : Type*} [Fintype α]
    (S : Finset α) (hS : S.Nonempty) (σ : Equiv.Perm α) :
    permArgmin S hS σ ∈ S := by
  obtain ⟨a, ha, ha_eq⟩ := Finset.exists_mem_eq_inf' hS fun a ↦ Fintype.equivFin α (σ a)
  have heq : permArgmin S hS σ = a := by
    dsimp only [permArgmin]
    rw [ha_eq, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  exact heq ▸ ha

private lemma permArgmin_mul_swap {α : Type*} [Fintype α] [DecidableEq α]
    (S : Finset α) (hS : S.Nonempty) {a₀ a₁ : α} (ha₀ : a₀ ∈ S) (ha₁ : a₁ ∈ S)
    (σ : Equiv.Perm α) :
    permArgmin S hS (σ * Equiv.swap a₀ a₁) = Equiv.swap a₀ a₁ (permArgmin S hS σ) := by
  have hswap_mem : ∀ b ∈ S, Equiv.swap a₀ a₁ b ∈ S := fun b hb ↦ by
    by_cases h0 : b = a₀
    · simpa [h0] using ha₁
    · by_cases h1 : b = a₁
      · simpa [h1] using ha₀
      · simpa [Equiv.swap_apply_of_ne_of_ne h0 h1] using hb
  have hinf : S.inf' hS (fun b ↦ Fintype.equivFin α ((σ * Equiv.swap a₀ a₁) b)) =
      S.inf' hS (fun b ↦ Fintype.equivFin α (σ b)) := by
    refine le_antisymm ?_ ?_
    · refine Finset.le_inf' hS _ fun b hb ↦ ?_
      change S.inf' hS (fun c ↦ Fintype.equivFin α (σ (Equiv.swap a₀ a₁ c))) ≤
        Fintype.equivFin α (σ b)
      calc S.inf' hS (fun c ↦ Fintype.equivFin α (σ (Equiv.swap a₀ a₁ c)))
          ≤ Fintype.equivFin α (σ (Equiv.swap a₀ a₁ (Equiv.swap a₀ a₁ b))) :=
            Finset.inf'_le (fun c ↦ Fintype.equivFin α (σ (Equiv.swap a₀ a₁ c))) (hswap_mem b hb)
        _ = Fintype.equivFin α (σ b) := by simp
    · refine Finset.le_inf' hS _ fun b hb ↦ ?_
      change S.inf' hS (fun c ↦ Fintype.equivFin α (σ c)) ≤
        Fintype.equivFin α (σ (Equiv.swap a₀ a₁ b))
      exact Finset.inf'_le (fun c ↦ Fintype.equivFin α (σ c)) (hswap_mem b hb)
  dsimp only [permArgmin]
  rw [hinf, Equiv.Perm.mul_def, Equiv.symm_trans_apply]
  rfl

private lemma card_filter_permArgmin_mul_card {α : Type*} [Fintype α] [DecidableEq α]
    (S : Finset α) (hS : S.Nonempty) {a : α} (ha : a ∈ S) :
    #{σ : Equiv.Perm α | permArgmin S hS σ = a} * #S = Fintype.card (Equiv.Perm α) := by
  have hconst : ∀ b ∈ S, #{σ : Equiv.Perm α | permArgmin S hS σ = b} =
      #{σ : Equiv.Perm α | permArgmin S hS σ = a} := by
    intro b hb
    refine Finset.card_bij (fun σ _ ↦ σ * Equiv.swap a b) ?_ ?_ ?_
    · intro σ hσ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      rw [permArgmin_mul_swap S hS ha hb σ, hσ]
      exact Equiv.swap_apply_right a b
    · intro σ₁ _ σ₂ _ h12
      exact mul_right_cancel h12
    · intro σ' hσ'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ'
      refine ⟨σ' * Equiv.swap a b, ?_, by simp [mul_assoc]⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [permArgmin_mul_swap S hS ha hb σ', hσ']
      exact Equiv.swap_apply_left a b
  have hsum : ∑ b ∈ S, #{σ : Equiv.Perm α | permArgmin S hS σ = b} =
      Fintype.card (Equiv.Perm α) := by
    rw [← Finset.card_univ]
    symm
    exact Finset.card_eq_sum_card_fiberwise (f := permArgmin S hS) fun σ _ ↦
      permArgmin_mem S hS σ
  calc #{σ : Equiv.Perm α | permArgmin S hS σ = a} * #S
      = ∑ _b ∈ S, #{σ : Equiv.Perm α | permArgmin S hS σ = a} := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ = ∑ b ∈ S, #{σ : Equiv.Perm α | permArgmin S hS σ = b} :=
        Finset.sum_congr rfl fun b hb ↦ (hconst b hb).symm
    _ = Fintype.card (Equiv.Perm α) := hsum

/-- The maximizing `k`-subset selected by tie-breaking element `t : OrderStatTieSpace ι k`
(returning `∅` when `kSubsetArgmax k x` is empty). -/
def randomArgmaxSet {ι : Type*} [Fintype ι] (k : ℕ) (x : ι → ℝ)
    (t : OrderStatTieSpace ι k) : Finset ι := by
  classical
  let S : Finset {A : Finset ι // #A = k} :=
    Finset.univ.filter fun A ↦ A.val ∈ kSubsetArgmax k x
  exact if hS : S.Nonempty then (permArgmin S hS t.subsetPerm).val else ∅

/-- Defining formula for `ProbabilityTheory.randomArgmaxSet`. -/
theorem randomArgmaxSet_def {ι : Type*} [Fintype ι] [DecidableEq ι] (k : ℕ) (x : ι → ℝ)
    (t : OrderStatTieSpace ι k) :
    let S : Finset {A : Finset ι // #A = k} :=
      Finset.univ.filter fun A ↦ A.val ∈ kSubsetArgmax k x
    randomArgmaxSet k x t = if hS : S.Nonempty then (permArgmin S hS t.subsetPerm).val else ∅ := by
  dsimp only [randomArgmaxSet]
  have heq_d : Classical.decEq ι = ‹DecidableEq ι› := Subsingleton.elim _ _
  cases heq_d
  rfl

/-- The coordinate index selected by tie-breaking element `t : OrderStatTieSpace ι k` from
`randomArgmaxSet k x t`. -/
def randomArgmaxIndex {ι : Type*} [Fintype ι] [Nonempty ι] (k : ℕ) (x : ι → ℝ)
    (t : OrderStatTieSpace ι k) : ι := by
  classical
  exact if h : (randomArgmaxSet k x t).Nonempty then
    permArgmin (randomArgmaxSet k x t) h t.indexPerm
  else Classical.arbitrary ι

/-- Defining formula for `ProbabilityTheory.randomArgmaxIndex`. -/
theorem randomArgmaxIndex_def {ι : Type*} [Fintype ι] [Nonempty ι]
    (k : ℕ) (x : ι → ℝ) (t : OrderStatTieSpace ι k) :
    randomArgmaxIndex k x t =
      if h : (randomArgmaxSet k x t).Nonempty then
        permArgmin (randomArgmaxSet k x t) h t.indexPerm
      else Classical.arbitrary ι := by
  dsimp only [randomArgmaxIndex]

/-- The tie-breaking randomized `k`-th order statistic `x (randomArgmaxIndex k x t)`. -/
def kTildeMax {ι : Type*} [Fintype ι] [Nonempty ι] (k : ℕ) (x : ι → ℝ)
    (t : OrderStatTieSpace ι k) : ℝ :=
  x (randomArgmaxIndex k x t)

/-- Defining formula for `ProbabilityTheory.kTildeMax`. -/
theorem kTildeMax_def {ι : Type*} [Fintype ι] [Nonempty ι] (k : ℕ) (x : ι → ℝ)
    (t : OrderStatTieSpace ι k) :
    kTildeMax k x t = x (randomArgmaxIndex k x t) := by
  dsimp only [kTildeMax]

/-- `kTildeMax` of a constant vector equals that constant. -/
@[simp]
theorem kTildeMax_const {ι : Type*} [Fintype ι] [Nonempty ι]
    (k : ℕ) (c : ℝ) (t : OrderStatTieSpace ι k) :
    kTildeMax k (fun _ ↦ c) t = c := by
  dsimp only [kTildeMax]

/-- When `k ≤ Fintype.card ι`, `randomArgmaxSet k x t` belongs to `kSubsetArgmax k x`. -/
theorem randomArgmaxSet_mem_kSubsetArgmax {ι : Type*} [Fintype ι] [DecidableEq ι]
    {k : ℕ} (hkp : k ≤ Fintype.card ι) (x : ι → ℝ)
    (t : OrderStatTieSpace ι k) :
    randomArgmaxSet k x t ∈ kSubsetArgmax k x := by
  obtain ⟨A₀, hA₀⟩ := kSubsetArgmax_nonempty hkp x
  rw [randomArgmaxSet_def]
  let S : Finset {A : Finset ι // #A = k} := Finset.univ.filter fun A ↦ A.val ∈ kSubsetArgmax k x
  have hS : S.Nonempty := ⟨⟨A₀, (mem_kSubsetArgmax.mp hA₀).1⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA₀⟩⟩
  rw [dite_eq_left hS]
  exact (Finset.mem_filter.mp (permArgmin_mem S hS t.subsetPerm)).2

/-- When `1 ≤ k ≤ Fintype.card ι`, `randomArgmaxIndex k x t` belongs to
`randomArgmaxSet k x t`. -/
theorem randomArgmaxIndex_mem_randomArgmaxSet {ι : Type*} [Fintype ι] [Nonempty ι]
    {k : ℕ} (hk : 1 ≤ k) (hkp : k ≤ Fintype.card ι) (x : ι → ℝ)
    (t : OrderStatTieSpace ι k) :
    randomArgmaxIndex k x t ∈ randomArgmaxSet k x t := by
  classical
  have hset := randomArgmaxSet_mem_kSubsetArgmax hkp x t
  have hne : (randomArgmaxSet k x t).Nonempty :=
    Finset.card_pos.mp (hk.trans_eq (mem_kSubsetArgmax.mp hset).1.symm)
  rw [randomArgmaxIndex_def, dite_eq_left hne]
  exact permArgmin_mem _ hne t.indexPerm

/-- For `k = 1`, `kTildeMax 1 x t` equals the maximum entry of `x`. -/
@[simp]
theorem kTildeMax_one {ι : Type*} [Fintype ι] [Nonempty ι]
    (x : ι → ℝ) (t : OrderStatTieSpace ι 1) :
    kTildeMax 1 x t = Finset.univ.sup' Finset.univ_nonempty x := by
  classical
  have hk1 : (1 : ℕ) ≤ 1 := le_rfl
  have hk_card : 1 ≤ Fintype.card ι := Fintype.card_pos
  have hset : randomArgmaxSet 1 x t ∈ kSubsetArgmax 1 x :=
    randomArgmaxSet_mem_kSubsetArgmax hk_card x t
  have hcard : #(randomArgmaxSet 1 x t) = 1 := (mem_kSubsetArgmax.mp hset).1
  have hidx : randomArgmaxIndex 1 x t ∈ randomArgmaxSet 1 x t :=
    randomArgmaxIndex_mem_randomArgmaxSet hk1 hk_card x t
  have hne : (randomArgmaxSet 1 x t).Nonempty := ⟨_, hidx⟩
  have h_eq : kTildeMax 1 x t = (randomArgmaxSet 1 x t).inf' hne x := by
    rw [kTildeMax_def]
    refine le_antisymm (Finset.le_inf' hne x fun j hj ↦ ?_) (Finset.inf'_le x hidx)
    rw [Finset.card_le_one.mp hcard.le j hj _ hidx]
  rw [h_eq, inf'_mem_kSubsetArgmax hk1 hk_card hset hne, Statistics.descOrderStat_one]

/-- Every tie-broken value `kTildeMax k x t` is at most the maximum entry of `x`. -/
theorem kTildeMax_le_max {ι : Type*} [Fintype ι] [Nonempty ι]
    (k : ℕ) (x : ι → ℝ) (t : OrderStatTieSpace ι k) :
    kTildeMax k x t ≤ Finset.univ.sup' Finset.univ_nonempty x :=
  Finset.le_sup' x (Finset.mem_univ _)

private lemma measurableSet_randomArgmaxSet_eq {ι : Type*} [Fintype ι]
    (k : ℕ) (t : OrderStatTieSpace ι k) (A : Finset ι) :
    MeasurableSet {x : ι → ℝ | randomArgmaxSet k x t = A} := by
  classical
  let f : Finset (Finset ι) → Finset ι := fun M ↦
    let S : Finset {B : Finset ι // #B = k} := Finset.univ.filter fun B ↦ B.val ∈ M
    if hS : S.Nonempty then (permArgmin S hS t.subsetPerm).val else ∅
  have hrand : ∀ x : ι → ℝ, randomArgmaxSet k x t = f (kSubsetArgmax k x) := fun x ↦ by
    rw [randomArgmaxSet_def]
  have heq : {x : ι → ℝ | randomArgmaxSet k x t = A} =
      ⋃ M ∈ ((Finset.univ.powersetCard k).powerset.filter fun M ↦ f M = A),
        {x : ι → ℝ | kSubsetArgmax k x = M} := by
    ext x
    have hmem : kSubsetArgmax k x ∈ (Finset.univ.powersetCard k).powerset :=
      Finset.mem_powerset.mpr fun B hB ↦
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ B, (mem_kSubsetArgmax.mp hB).1⟩
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter]
    exact ⟨fun h ↦ ⟨kSubsetArgmax k x, ⟨hmem, (hrand x).symm.trans h⟩, rfl⟩,
      fun ⟨_, ⟨_, hM⟩, hkx⟩ ↦ (hrand x).trans (hkx ▸ hM)⟩
  rw [heq]
  exact MeasurableSet.biUnion (Finset.countable_toSet _) fun M _ ↦
    measurableSet_kSubsetArgmax_eq k M

private lemma measurableSet_randomArgmaxIndex_eq {ι : Type*} [Fintype ι] [Nonempty ι]
    (k : ℕ) (t : OrderStatTieSpace ι k) (j : ι) :
    MeasurableSet {x : ι → ℝ | randomArgmaxIndex k x t = j} := by
  classical
  let g : Finset ι → ι := fun A ↦
    if h : A.Nonempty then permArgmin A h t.indexPerm else Classical.arbitrary ι
  have hrand : ∀ x : ι → ℝ, randomArgmaxIndex k x t = g (randomArgmaxSet k x t) := fun x ↦ by
    rw [randomArgmaxIndex_def]
  have heq : {x : ι → ℝ | randomArgmaxIndex k x t = j} =
      ⋃ A ∈ (Finset.univ.filter fun A : Finset ι ↦ g A = j),
        {x : ι → ℝ | randomArgmaxSet k x t = A} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ ⟨randomArgmaxSet k x t, (hrand x).symm.trans h, rfl⟩,
      fun ⟨_, hA, hrandA⟩ ↦ (hrand x).trans (hrandA ▸ hA)⟩
  rw [heq]
  exact MeasurableSet.biUnion (Finset.countable_toSet _) fun A _ ↦
    measurableSet_randomArgmaxSet_eq k t A

/-- Joint measurability of `kTildeMax k : (ι → ℝ) × OrderStatTieSpace ι k → ℝ`. -/
@[fun_prop]
theorem measurable_kTildeMax {ι : Type*} [Fintype ι] [Nonempty ι] (k : ℕ) :
    Measurable fun p : (ι → ℝ) × OrderStatTieSpace ι k ↦ kTildeMax k p.1 p.2 := by
  classical
  have hsingle : ∀ t : OrderStatTieSpace ι k, Measurable fun x : ι → ℝ ↦ kTildeMax k x t := by
    intro t
    have heq : (fun x : ι → ℝ ↦ kTildeMax k x t) =
        fun x ↦ ∑ j : ι, {x : ι → ℝ | randomArgmaxIndex k x t = j}.indicator (fun x ↦ x j) x := by
      ext x
      rw [kTildeMax_def, Finset.sum_eq_single_of_mem (randomArgmaxIndex k x t) (Finset.mem_univ _)]
      · simp
      · intro j _ hj
        simp [Set.indicator, Ne.symm hj]
    rw [heq]
    exact Finset.measurable_sum _ fun j _ ↦
      (measurable_pi_apply j).indicator (measurableSet_randomArgmaxIndex_eq k t j)
  intro s hs
  have hpre : (fun p : (ι → ℝ) × OrderStatTieSpace ι k ↦ kTildeMax k p.1 p.2) ⁻¹' s =
      ⋃ t : OrderStatTieSpace ι k, ((fun x ↦ kTildeMax k x t) ⁻¹' s) ×ˢ {t} := by
    ext ⟨x, t⟩
    simp
  rw [hpre]
  exact MeasurableSet.iUnion fun t ↦ (hsingle t hs).prod (measurableSet_singleton t)

private lemma tieMeasure_real_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (k : ℕ)
    (p : OrderStatTieSpace ι k → Prop) [DecidablePred p] :
    (tieMeasure ι k).real {t | p t} =
      (#(Finset.univ.filter p) : ℝ) / (Fintype.card (OrderStatTieSpace ι k) : ℝ) := by
  classical
  rw [measureReal_def, tieMeasure_def, Measure.uniformOfFinset_apply, ENNReal.toReal_div]
  simp only [Finset.card_univ, ENNReal.toReal_natCast, Set.mem_ofPred_eq]

private lemma card_filter_randomArgmaxSet_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → ℝ) {k : ℕ} {A : Finset ι} (hA : A ∈ kSubsetArgmax k x) :
    #{σ : Equiv.Perm {B : Finset ι // #B = k} |
        randomArgmaxSet k x ⟨σ, (1 : Equiv.Perm ι)⟩ = A} * #(kSubsetArgmax k x) =
      Fintype.card (Equiv.Perm {B : Finset ι // #B = k}) := by
  classical
  let S : Finset {B : Finset ι // #B = k} := Finset.univ.filter fun B ↦ B.val ∈ kSubsetArgmax k x
  have hA_prop := mem_kSubsetArgmax.mp hA
  let A_sub : {B : Finset ι // #B = k} := ⟨A, hA_prop.1⟩
  have hAS : A_sub ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA⟩
  have hS : S.Nonempty := ⟨A_sub, hAS⟩
  have hS_card : #S = #(kSubsetArgmax k x) :=
    Finset.card_bij (fun B _ ↦ B.val) (fun _ hB ↦ (Finset.mem_filter.mp hB).2)
      (fun _ _ _ _ h12 ↦ Subtype.ext h12) fun B hB ↦
      ⟨⟨B, (mem_kSubsetArgmax.mp hB).1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB⟩, rfl⟩
  have hfilt : Finset.univ.filter (fun σ : Equiv.Perm {B : Finset ι // #B = k} ↦
        randomArgmaxSet k x ⟨σ, (1 : Equiv.Perm ι)⟩ = A) =
      Finset.univ.filter (fun σ : Equiv.Perm {B : Finset ι // #B = k} ↦
        permArgmin S hS σ = A_sub) := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [randomArgmaxSet_def, dite_eq_left hS, Subtype.ext_iff]
  rw [hfilt, ← hS_card]
  exact card_filter_permArgmin_mul_card S hS hAS

private lemma randomArgmaxSet_snd_indep {ι : Type*} [Fintype ι] (k : ℕ)
    (x : ι → ℝ) (σ : Equiv.Perm {B : Finset ι // #B = k}) (π₁ π₂ : Equiv.Perm ι) :
    randomArgmaxSet k x ⟨σ, π₁⟩ = randomArgmaxSet k x ⟨σ, π₂⟩ := by
  classical
  simp only [randomArgmaxSet_def]

/-- Each maximizing `k`-subset is selected by `randomArgmaxSet` with uniform probability
`#(kSubsetArgmax k x)⁻¹`. -/
theorem tieMeasure_randomArgmaxSet_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {k : ℕ} (hkp : k ≤ Fintype.card ι) (x : ι → ℝ)
    {A : Finset ι} (hA : A ∈ kSubsetArgmax k x) :
    (tieMeasure ι k).real {t | randomArgmaxSet k x t = A} = (#(kSubsetArgmax k x) : ℝ)⁻¹ := by
  classical
  rw [tieMeasure_real_eq k (fun t ↦ randomArgmaxSet k x t = A)]
  let P₁ : Finset (Equiv.Perm {B : Finset ι // #B = k}) :=
    Finset.univ.filter fun σ ↦ randomArgmaxSet k x ⟨σ, (1 : Equiv.Perm ι)⟩ = A
  let P₂ : Finset (Equiv.Perm ι) := Finset.univ
  have hcard_eq : #{t : OrderStatTieSpace ι k | randomArgmaxSet k x t = A} =
      #P₁ * Fintype.card (Equiv.Perm ι) := by
    rw [← Finset.card_univ (α := Equiv.Perm ι), ← Finset.card_product]
    apply Finset.card_nbij (fun t ↦ (t.subsetPerm, t.indexPerm))
    · intro ⟨σ, π⟩ h
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at h
      simp only [Finset.coe_product, Finset.coe_filter, Finset.mem_univ, true_and,
        Set.mem_prod, Set.mem_ofPred_eq, P₁]
      exact ⟨by rwa [randomArgmaxSet_snd_indep k x σ 1 π], Finset.mem_coe.mpr (Finset.mem_univ _)⟩
    · intro ⟨σ₁, π₁⟩ _ ⟨σ₂, π₂⟩ _ h12
      exact OrderStatTieSpace.ext (congrArg Prod.fst h12) (congrArg Prod.snd h12)
    · intro ⟨σ, π⟩ h
      simp only [Finset.coe_product, Finset.coe_filter, Finset.mem_univ, true_and,
        Set.mem_prod, Set.mem_ofPred_eq, P₁] at h
      refine ⟨⟨σ, π⟩, ?_, rfl⟩
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
      have h1 := h.1
      rwa [randomArgmaxSet_snd_indep k x σ π 1]
  have hcard_tie : Fintype.card (OrderStatTieSpace ι k) =
      Fintype.card (Equiv.Perm {B : Finset ι // #B = k}) * Fintype.card (Equiv.Perm ι) := by
    rw [Fintype.card_congr (orderStatTieSpaceEquiv ι k), Fintype.card_prod]
  have hTpos : (0 : ℝ) < Fintype.card (OrderStatTieSpace ι k) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hmul_nat : #P₁ * Fintype.card (Equiv.Perm ι) * #(kSubsetArgmax k x) =
      Fintype.card (OrderStatTieSpace ι k) := by
    rw [mul_right_comm, card_filter_randomArgmaxSet_eq x hA, ← hcard_tie]
  have hmulR : (#P₁ * Fintype.card (Equiv.Perm ι) : ℝ) * (#(kSubsetArgmax k x) : ℝ) =
      (Fintype.card (OrderStatTieSpace ι k) : ℝ) := by exact_mod_cast hmul_nat
  rw [hcard_eq, Nat.cast_mul, div_eq_iff hTpos.ne']
  have hMpos : (0 : ℝ) < #(kSubsetArgmax k x) :=
    Nat.cast_pos.mpr (kSubsetArgmax_nonempty hkp x).card_pos
  calc (#P₁ : ℝ) * (Fintype.card (Equiv.Perm ι) : ℝ)
      = (#P₁ * Fintype.card (Equiv.Perm ι) : ℝ) * (#(kSubsetArgmax k x) : ℝ) *
          (#(kSubsetArgmax k x) : ℝ)⁻¹ := by field_simp [hMpos.ne']
    _ = (#(kSubsetArgmax k x) : ℝ)⁻¹ * (Fintype.card (OrderStatTieSpace ι k) : ℝ) := by
        rw [hmulR, mul_comm]

/-- Marginal probability that `j ∈ randomArgmaxSet k x t` equals `tieInclusionWeight k x j`. -/
theorem tieMeasure_mem_randomArgmaxSet_eq {ι : Type*} [Fintype ι]
    {k : ℕ} (hkp : k ≤ Fintype.card ι) (x : ι → ℝ) (j : ι) :
    (tieMeasure ι k).real {t | j ∈ randomArgmaxSet k x t} = tieInclusionWeight k x j := by
  classical
  have hunion : {t : OrderStatTieSpace ι k | j ∈ randomArgmaxSet k x t} =
      ⋃ A ∈ (kSubsetArgmax k x).filter (j ∈ ·), {t | randomArgmaxSet k x t = A} := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter]
    exact ⟨fun hj ↦ ⟨_, ⟨randomArgmaxSet_mem_kSubsetArgmax hkp x t, hj⟩, rfl⟩,
      fun ⟨_, ⟨_, hj⟩, hA⟩ ↦ hA ▸ hj⟩
  have hdisj : ((kSubsetArgmax k x).filter (j ∈ ·) : Set (Finset ι)).PairwiseDisjoint
      fun A ↦ {t : OrderStatTieSpace ι k | randomArgmaxSet k x t = A} := by
    intro A₁ _ A₂ _ hne
    change Disjoint {t | randomArgmaxSet k x t = A₁} {t | randomArgmaxSet k x t = A₂}
    rw [Set.disjoint_left]
    intro t h1 h2
    exact hne (h1.symm.trans h2)
  rw [hunion, measureReal_biUnion_finset hdisj (fun _ _ ↦ MeasurableSet.of_discrete)]
  have hterm : ∑ A ∈ (kSubsetArgmax k x).filter (j ∈ ·),
        (tieMeasure ι k).real {t | randomArgmaxSet k x t = A} =
      ∑ _A ∈ (kSubsetArgmax k x).filter (j ∈ ·), (#(kSubsetArgmax k x) : ℝ)⁻¹ :=
    Finset.sum_congr rfl fun _ hA ↦
      tieMeasure_randomArgmaxSet_eq hkp x (Finset.mem_filter.mp hA).1
  rw [hterm, Finset.sum_const, nsmul_eq_mul, tieInclusionWeight_def, div_eq_mul_inv]

/-- Marginal probability that `randomArgmaxIndex k x t = j` equals
`(k : ℝ)⁻¹ * tieInclusionWeight k x j`. -/
theorem tieMeasure_randomArgmaxIndex_eq {ι : Type*} [Fintype ι] [Nonempty ι]
    {k : ℕ} (hk : 1 ≤ k) (hkp : k ≤ Fintype.card ι) (x : ι → ℝ) (j : ι) :
    (tieMeasure ι k).real {t | randomArgmaxIndex k x t = j} =
      (k : ℝ)⁻¹ * tieInclusionWeight k x j := by
  classical
  have hunion : {t : OrderStatTieSpace ι k | randomArgmaxIndex k x t = j} =
      ⋃ A ∈ (kSubsetArgmax k x).filter (j ∈ ·),
        {t | randomArgmaxSet k x t = A ∧ randomArgmaxIndex k x t = j} := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter]
    exact ⟨fun hj ↦ ⟨randomArgmaxSet k x t, ⟨randomArgmaxSet_mem_kSubsetArgmax hkp x t,
      hj ▸ randomArgmaxIndex_mem_randomArgmaxSet hk hkp x t⟩, rfl, hj⟩, fun ⟨_, _, _, hj⟩ ↦ hj⟩
  have hdisj : ((kSubsetArgmax k x).filter (j ∈ ·) : Set (Finset ι)).PairwiseDisjoint
      fun A ↦ {t : OrderStatTieSpace ι k | randomArgmaxSet k x t = A ∧
        randomArgmaxIndex k x t = j} := by
    intro A₁ _ A₂ _ hne
    change Disjoint {t | randomArgmaxSet k x t = A₁ ∧ randomArgmaxIndex k x t = j}
      {t | randomArgmaxSet k x t = A₂ ∧ randomArgmaxIndex k x t = j}
    rw [Set.disjoint_left]
    intro t h1 h2
    exact hne (h1.1.symm.trans h2.1)
  rw [hunion, measureReal_biUnion_finset hdisj (fun _ _ ↦ MeasurableSet.of_discrete)]
  have hpiece : ∀ A ∈ (kSubsetArgmax k x).filter (j ∈ ·),
      (tieMeasure ι k).real {t | randomArgmaxSet k x t = A ∧ randomArgmaxIndex k x t = j} =
        (#(kSubsetArgmax k x) : ℝ)⁻¹ * (k : ℝ)⁻¹ := by
    intro A hA
    obtain ⟨hA_arg, hjA⟩ := Finset.mem_filter.mp hA
    have hAk : #A = k := (mem_kSubsetArgmax.mp hA_arg).1
    have hAne : A.Nonempty := ⟨j, hjA⟩
    rw [tieMeasure_real_eq k (fun t ↦ randomArgmaxSet k x t = A ∧ randomArgmaxIndex k x t = j)]
    let P₁ : Finset (Equiv.Perm {B : Finset ι // #B = k}) :=
      Finset.univ.filter fun σ ↦ randomArgmaxSet k x ⟨σ, (1 : Equiv.Perm ι)⟩ = A
    let P₂ : Finset (Equiv.Perm ι) := Finset.univ.filter fun π ↦ permArgmin A hAne π = j
    have hcard_eq : #{t : OrderStatTieSpace ι k |
          randomArgmaxSet k x t = A ∧ randomArgmaxIndex k x t = j} = #P₁ * #P₂ := by
      rw [← Finset.card_product]
      apply Finset.card_nbij (fun t ↦ (t.subsetPerm, t.indexPerm))
      · intro ⟨σ, π⟩ h
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at h
        obtain ⟨hset, hidx⟩ := h
        simp only [Finset.coe_product, Finset.coe_filter, Finset.mem_univ, true_and,
          Set.mem_prod, Set.mem_ofPred_eq, P₁, P₂]
        have hne_s : (randomArgmaxSet k x ⟨σ, π⟩).Nonempty := by rw [hset]; exact hAne
        rw [randomArgmaxIndex_def, dite_eq_left hne_s] at hidx
        exact ⟨by rwa [randomArgmaxSet_snd_indep k x σ 1 π], by simpa [hset] using hidx⟩
      · intro ⟨σ₁, π₁⟩ _ ⟨σ₂, π₂⟩ _ h12
        exact OrderStatTieSpace.ext (congrArg Prod.fst h12) (congrArg Prod.snd h12)
      · intro ⟨σ, π⟩ h
        simp only [Finset.coe_product, Finset.coe_filter, Finset.mem_univ, true_and,
          Set.mem_prod, Set.mem_ofPred_eq, P₁, P₂] at h
        obtain ⟨hset, hidx⟩ := h
        have hset' : randomArgmaxSet k x ⟨σ, π⟩ = A := by rwa [randomArgmaxSet_snd_indep k x σ π 1]
        have hne_s : (randomArgmaxSet k x ⟨σ, π⟩).Nonempty := by rw [hset']; exact hAne
        refine ⟨⟨σ, π⟩, ?_, rfl⟩
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
        refine ⟨hset', ?_⟩
        rw [randomArgmaxIndex_def, dite_eq_left hne_s]
        simpa [hset'] using hidx
    have hcard_tie : Fintype.card (OrderStatTieSpace ι k) =
        Fintype.card (Equiv.Perm {B : Finset ι // #B = k}) * Fintype.card (Equiv.Perm ι) := by
      rw [Fintype.card_congr (orderStatTieSpaceEquiv ι k), Fintype.card_prod]
    have hmul1 := card_filter_randomArgmaxSet_eq x hA_arg
    have hmul2 := card_filter_permArgmin_mul_card A hAne hjA
    rw [hAk] at hmul2
    have hTpos : (0 : ℝ) < Fintype.card (OrderStatTieSpace ι k) :=
      Nat.cast_pos.mpr Fintype.card_pos
    have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hMpos : (0 : ℝ) < #(kSubsetArgmax k x) :=
      Nat.cast_pos.mpr (kSubsetArgmax_nonempty hkp x).card_pos
    have hmul_nat : #P₁ * #P₂ * (#(kSubsetArgmax k x) * k) =
        Fintype.card (OrderStatTieSpace ι k) := by
      calc #P₁ * #P₂ * (#(kSubsetArgmax k x) * k)
          = (#P₁ * #(kSubsetArgmax k x)) * (#P₂ * k) := by ring
        _ = Fintype.card (Equiv.Perm {B : Finset ι // #B = k}) * Fintype.card (Equiv.Perm ι) := by
            rw [hmul1, hmul2]
        _ = Fintype.card (OrderStatTieSpace ι k) := hcard_tie.symm
    have hmulR : (#P₁ : ℝ) * (#P₂ : ℝ) * ((#(kSubsetArgmax k x) : ℝ) * (k : ℝ)) =
        (Fintype.card (OrderStatTieSpace ι k) : ℝ) := by exact_mod_cast hmul_nat
    rw [hcard_eq, Nat.cast_mul, div_eq_iff hTpos.ne']
    calc (#P₁ : ℝ) * (#P₂ : ℝ)
        = (#P₁ : ℝ) * (#P₂ : ℝ) * ((#(kSubsetArgmax k x) : ℝ) * (k : ℝ)) *
            ((#(kSubsetArgmax k x) : ℝ)⁻¹ * (k : ℝ)⁻¹) := by field_simp [hMpos.ne', hkpos.ne']
      _ = (Fintype.card (OrderStatTieSpace ι k) : ℝ) *
            ((#(kSubsetArgmax k x) : ℝ)⁻¹ * (k : ℝ)⁻¹) := by rw [hmulR]
      _ = (#(kSubsetArgmax k x) : ℝ)⁻¹ * (k : ℝ)⁻¹ *
            (Fintype.card (OrderStatTieSpace ι k) : ℝ) := by ring
  rw [Finset.sum_congr rfl hpiece, Finset.sum_const, nsmul_eq_mul, tieInclusionWeight_def,
    div_eq_mul_inv]
  ring

private lemma inv_k_le_tieMeasure_kTildeMax_eq_descOrderStat {ι : Type*} [Fintype ι] [Nonempty ι]
    {k : ℕ} (hk : 1 ≤ k) (hkp : k ≤ Fintype.card ι) (x : ι → ℝ) :
    ((k : ENNReal)⁻¹) ≤ tieMeasure ι k {t | kTildeMax k x t = Statistics.descOrderStat x k} := by
  classical
  have hreal :
      (k : ℝ)⁻¹ ≤ (tieMeasure ι k).real {t | kTildeMax k x t = Statistics.descOrderStat x k} := by
    let J := Finset.univ.filter fun j : ι ↦ x j = Statistics.descOrderStat x k
    have hsub : (⋃ j ∈ J, {t : OrderStatTieSpace ι k | randomArgmaxIndex k x t = j}) ⊆
        {t | kTildeMax k x t = Statistics.descOrderStat x k} := by
      intro t ht
      simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and,
        Set.mem_ofPred_eq, J] at ht ⊢
      obtain ⟨j, hj, rfl⟩ := ht
      exact hj
    have hdisj : (J : Set ι).PairwiseDisjoint
        fun j ↦ {t : OrderStatTieSpace ι k | randomArgmaxIndex k x t = j} := by
      intro j₁ _ j₂ _ hne
      change Disjoint {t | randomArgmaxIndex k x t = j₁} {t | randomArgmaxIndex k x t = j₂}
      rw [Set.disjoint_left]
      intro t h1 h2
      exact hne (h1.symm.trans h2)
    have hsum_w : (1 : ℝ) ≤ ∑ j ∈ J, tieInclusionWeight k x j := by
      simp_rw [tieInclusionWeight_def, ← Finset.sum_div]
      have hMpos : (0 : ℝ) < #(kSubsetArgmax k x) :=
        Nat.cast_pos.mpr (kSubsetArgmax_nonempty hkp x).card_pos
      rw [le_div_iff₀ hMpos, one_mul]
      have hle_sum : ∑ _A ∈ kSubsetArgmax k x, (1 : ℝ) ≤
          ∑ j ∈ J, (#((kSubsetArgmax k x).filter (j ∈ ·)) : ℝ) := by
        simp_rw [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
        rw [Finset.sum_comm]
        refine Finset.sum_le_sum fun A hA ↦ ?_
        have hAne : A.Nonempty :=
          Finset.card_pos.mp (hk.trans_eq ((mem_kSubsetArgmax.mp hA).1.symm))
        obtain ⟨j₀, hj₀A, hj₀_eq⟩ := Finset.exists_mem_eq_inf' hAne x
        rw [inf'_mem_kSubsetArgmax hk hkp hA hAne] at hj₀_eq
        have hj₀J : j₀ ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hj₀_eq.symm⟩
        calc (1 : ℝ) = if j₀ ∈ A then 1 else 0 := by simp [hj₀A]
          _ ≤ ∑ j ∈ J, (if j ∈ A then (1 : ℝ) else 0) :=
              Finset.single_le_sum (f := fun j ↦ if j ∈ A then (1 : ℝ) else 0)
                (fun j _ ↦ by split_ifs <;> norm_num) hj₀J
      simpa using hle_sum
    calc (k : ℝ)⁻¹ = (k : ℝ)⁻¹ * 1 := (mul_one _).symm
      _ ≤ (k : ℝ)⁻¹ * ∑ j ∈ J, tieInclusionWeight k x j :=
          mul_le_mul_of_nonneg_left hsum_w (by positivity)
      _ = ∑ j ∈ J, (k : ℝ)⁻¹ * tieInclusionWeight k x j := Finset.mul_sum _ _ _
      _ = ∑ j ∈ J, (tieMeasure ι k).real {t | randomArgmaxIndex k x t = j} :=
          Finset.sum_congr rfl fun j _ ↦ (tieMeasure_randomArgmaxIndex_eq hk hkp x j).symm
      _ = (tieMeasure ι k).real (⋃ j ∈ J, {t | randomArgmaxIndex k x t = j}) :=
          (measureReal_biUnion_finset hdisj (fun _ _ ↦ MeasurableSet.of_discrete)).symm
      _ ≤ (tieMeasure ι k).real {t | kTildeMax k x t = Statistics.descOrderStat x k} :=
          measureReal_mono hsub
  have hof := ENNReal.ofReal_le_ofReal hreal
  rw [MeasureTheory.ofReal_measureReal (measure_ne_top _ _),
    ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr hk), ENNReal.ofReal_natCast] at hof
  exact hof

/-- Coupling lower bound: `kTildeMax k (X ω) t = Statistics.descOrderStat (X ω) k` with
probability at least `(k : ℝ)⁻¹` under `P.prod (tieMeasure ι k)`. -/
theorem measureReal_descOrderStat_eq_kTildeMax_ge {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {ι : Type*} [Fintype ι] [Nonempty ι]
    {k : ℕ} (hk : 1 ≤ k) (hkp : k ≤ Fintype.card ι) {X : Ω → ι → ℝ} (hX : Measurable X) :
    (k : ℝ)⁻¹ ≤
      (P.prod (tieMeasure ι k)).real
        {p | kTildeMax k (X p.1) p.2 = Statistics.descOrderStat (X p.1) k} := by
  let E : Set (Ω × OrderStatTieSpace ι k) :=
    {p | kTildeMax k (X p.1) p.2 = Statistics.descOrderStat (X p.1) k}
  have hE_meas : MeasurableSet E := measurableSet_eq_fun
    ((measurable_kTildeMax k).comp ((hX.comp measurable_fst).prodMk measurable_snd))
    ((Statistics.measurable_descOrderStat k).comp (hX.comp measurable_fst))
  have hprod : ((k : ENNReal)⁻¹) ≤ (P.prod (tieMeasure ι k)) E := by
    rw [Measure.prod_apply hE_meas]
    have hle : MeasureTheory.lintegral P (fun _ : Ω ↦ (k : ENNReal)⁻¹) ≤
        MeasureTheory.lintegral P (fun ω : Ω ↦ tieMeasure ι k (Prod.mk ω ⁻¹' E)) :=
      lintegral_mono fun ω ↦ inv_k_le_tieMeasure_kTildeMax_eq_descOrderStat hk hkp (X ω)
    simpa using hle
  have hreal := ENNReal.toReal_mono (measure_ne_top _ _) hprod
  rwa [ENNReal.toReal_inv, ENNReal.toReal_natCast, ← measureReal_def] at hreal

/-- Coupling level-set inequality: for every measurable `B : Set ℝ`,
`P.real {ω | Statistics.descOrderStat (X ω) k ∈ B}` is bounded by
`(k : ℝ) * (P.prod (tieMeasure ι k)).real {p | kTildeMax k (X p.1) p.2 ∈ B}`. -/
theorem measureReal_descOrderStat_mem_le_mul_kTildeMax {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {ι : Type*} [Fintype ι] [Nonempty ι]
    {k : ℕ} (hk : 1 ≤ k) (hkp : k ≤ Fintype.card ι) {X : Ω → ι → ℝ} (hX : Measurable X)
    {B : Set ℝ} (hB : MeasurableSet B) :
    P.real {ω | Statistics.descOrderStat (X ω) k ∈ B} ≤
      (k : ℝ) * (P.prod (tieMeasure ι k)).real {p | kTildeMax k (X p.1) p.2 ∈ B} := by
  let S : Set (Ω × OrderStatTieSpace ι k) := {p | kTildeMax k (X p.1) p.2 ∈ B}
  let A : Set Ω := {ω | Statistics.descOrderStat (X ω) k ∈ B}
  have hS_meas : MeasurableSet S :=
    ((measurable_kTildeMax k).comp ((hX.comp measurable_fst).prodMk measurable_snd)) hB
  have hA_meas : MeasurableSet A := ((Statistics.measurable_descOrderStat k).comp hX) hB
  have hpt : ∀ ω, A.indicator (fun _ ↦ (k : ENNReal)⁻¹) ω ≤ tieMeasure ι k (Prod.mk ω ⁻¹' S) := by
    intro ω
    by_cases hω : ω ∈ A
    · rw [Set.indicator_of_mem hω]
      refine (inv_k_le_tieMeasure_kTildeMax_eq_descOrderStat hk hkp (X ω)).trans (measure_mono ?_)
      intro t ht
      change kTildeMax k (X ω) t ∈ B
      exact ht.symm ▸ hω
    · rw [Set.indicator_of_notMem hω]
      exact bot_le
  have hprod : ((k : ENNReal)⁻¹) * P A ≤ (P.prod (tieMeasure ι k)) S := by
    rw [Measure.prod_apply hS_meas]
    have hle : MeasureTheory.lintegral P (fun ω : Ω ↦ A.indicator (fun _ ↦ (k : ENNReal)⁻¹) ω) ≤
        MeasureTheory.lintegral P (fun ω : Ω ↦ tieMeasure ι k (Prod.mk ω ⁻¹' S)) :=
      lintegral_mono hpt
    rwa [lintegral_indicator hA_meas, lintegral_const,
      Measure.restrict_apply MeasurableSet.univ, Set.univ_inter] at hle
  have hreal := ENNReal.toReal_mono (measure_ne_top _ _) hprod
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, ← measureReal_def,
    ← measureReal_def] at hreal
  exact (inv_mul_le_iff₀ (Nat.cast_pos.mpr hk)).mp hreal

/-- Marginal integral decomposition for `kTildeMax`:
`(P.prod (tieMeasure ι k)).real {p | kTildeMax k (X p.1) p.2 ∈ B}` equals
`(k : ℝ)⁻¹ * ∑ j : ι, ∫ ω, B.indicator 1 (X ω j) * tieInclusionWeight k (X ω) j ∂P`. -/
theorem measureReal_kTildeMax_mem_eq_sum {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {ι : Type*} [Fintype ι] [Nonempty ι]
    {k : ℕ} (hk : 1 ≤ k) (hkp : k ≤ Fintype.card ι) {X : Ω → ι → ℝ} (hX : Measurable X)
    {B : Set ℝ} (hB : MeasurableSet B) :
    (P.prod (tieMeasure ι k)).real {p | kTildeMax k (X p.1) p.2 ∈ B} =
      (k : ℝ)⁻¹ * ∑ j : ι, ∫ ω, B.indicator 1 (X ω j) * tieInclusionWeight k (X ω) j ∂P := by
  classical
  let S : Set (Ω × OrderStatTieSpace ι k) := {p | kTildeMax k (X p.1) p.2 ∈ B}
  have hS_meas : MeasurableSet S :=
    ((measurable_kTildeMax k).comp ((hX.comp measurable_fst).prodMk measurable_snd)) hB
  have hfiber : ∀ ω : Ω, tieMeasure ι k (Prod.mk ω ⁻¹' S) =
      ∑ j : ι, ENNReal.ofReal
        ((k : ℝ)⁻¹ * (B.indicator 1 (X ω j) * tieInclusionWeight k (X ω) j)) := by
    intro ω
    have hunion : Prod.mk ω ⁻¹' S =
        ⋃ j ∈ (Finset.univ.filter fun j : ι ↦ X ω j ∈ B),
          {t : OrderStatTieSpace ι k | randomArgmaxIndex k (X ω) t = j} := by
      ext t
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, kTildeMax_def, Set.mem_iUnion,
        Finset.mem_filter, Finset.mem_univ, true_and, S]
      exact ⟨fun h ↦ ⟨randomArgmaxIndex k (X ω) t, h, rfl⟩, fun ⟨_, hj, h⟩ ↦ h ▸ hj⟩
    have hdisj : ((Finset.univ.filter fun j : ι ↦ X ω j ∈ B) : Set ι).PairwiseDisjoint
        fun j ↦ {t : OrderStatTieSpace ι k | randomArgmaxIndex k (X ω) t = j} := by
      intro j₁ _ j₂ _ hne
      change Disjoint {t | randomArgmaxIndex k (X ω) t = j₁}
        {t | randomArgmaxIndex k (X ω) t = j₂}
      rw [Set.disjoint_left]
      intro t h1 h2
      exact hne (h1.symm.trans h2)
    have hreal_fiber : (tieMeasure ι k).real (Prod.mk ω ⁻¹' S) =
        ∑ j : ι, (k : ℝ)⁻¹ * (B.indicator 1 (X ω j) * tieInclusionWeight k (X ω) j) := by
      rw [hunion, measureReal_biUnion_finset hdisj (fun _ _ ↦ MeasurableSet.of_discrete)]
      have hite : ∀ j : ι, (k : ℝ)⁻¹ * (B.indicator 1 (X ω j) * tieInclusionWeight k (X ω) j) =
          if X ω j ∈ B then (k : ℝ)⁻¹ * tieInclusionWeight k (X ω) j else 0 := fun j ↦ by
        by_cases hj : X ω j ∈ B <;> simp [hj]
      simp_rw [hite, ← Finset.sum_filter]
      exact Finset.sum_congr rfl fun j _ ↦ tieMeasure_randomArgmaxIndex_eq hk hkp (X ω) j
    have hof := congrArg ENNReal.ofReal hreal_fiber
    rw [MeasureTheory.ofReal_measureReal (measure_ne_top _ _),
      ENNReal.ofReal_sum_of_nonneg] at hof
    · exact hof
    · intro j _
      exact mul_nonneg (by positivity) (mul_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
        (tieInclusionWeight_nonneg k (X ω) j))
  have hf_meas : ∀ j : ι, Measurable fun ω ↦
      B.indicator 1 (X ω j) * tieInclusionWeight k (X ω) j := fun j ↦
    ((measurable_one.indicator hB).comp ((measurable_pi_apply j).comp hX)).mul
      ((measurable_tieInclusionWeight k j).comp hX)
  have hf_int : ∀ j : ι,
      Integrable (fun ω ↦ B.indicator 1 (X ω j) * tieInclusionWeight k (X ω) j) P := by
    intro j
    refine Integrable.of_bound (hf_meas j).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    have h1 : 0 ≤ B.indicator (1 : ℝ → ℝ) (X ω j) := Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
    have h2 : B.indicator (1 : ℝ → ℝ) (X ω j) ≤ 1 := by by_cases h : X ω j ∈ B <;> simp [h]
    rw [Real.norm_of_nonneg (mul_nonneg h1 (tieInclusionWeight_nonneg k (X ω) j))]
    exact (mul_le_mul_of_nonneg_left (tieInclusionWeight_le_one k (X ω) j) h1).trans (by linarith)
  have hprod : (P.prod (tieMeasure ι k)) S =
      ∑ j : ι, ENNReal.ofReal
        (∫ ω, (k : ℝ)⁻¹ * (B.indicator 1 (X ω j) * tieInclusionWeight k (X ω) j) ∂P) := by
    rw [Measure.prod_apply hS_meas]
    simp_rw [hfiber]
    have hsum_int := lintegral_finsetSum (μ := P) (Finset.univ : Finset ι)
      (f := fun j ω ↦ ENNReal.ofReal
        ((k : ℝ)⁻¹ * (B.indicator 1 (X ω j) * tieInclusionWeight k (X ω) j)))
      fun j _ ↦ ENNReal.measurable_ofReal.comp (measurable_const.mul (hf_meas j))
    rw [hsum_int]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← ofReal_integral_eq_lintegral_ofReal ((hf_int j).const_mul (k : ℝ)⁻¹)
      (Filter.Eventually.of_forall fun ω ↦ mul_nonneg (by positivity)
        (mul_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
          (tieInclusionWeight_nonneg k (X ω) j)))]
  have hreal := congrArg ENNReal.toReal hprod
  rw [← measureReal_def, ENNReal.toReal_sum (fun _ _ ↦ ENNReal.ofReal_ne_top)] at hreal
  rw [hreal, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hnn : 0 ≤ ∫ ω, (k : ℝ)⁻¹ * (B.indicator 1 (X ω j) * tieInclusionWeight k (X ω) j) ∂P :=
    integral_nonneg fun ω ↦ mul_nonneg (by positivity)
      (mul_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
        (tieInclusionWeight_nonneg k (X ω) j))
  rw [ENNReal.toReal_ofReal hnn, integral_const_mul]

end TieSpace

end ProbabilityTheory
