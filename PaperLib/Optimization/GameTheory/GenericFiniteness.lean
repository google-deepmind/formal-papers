module

public import PaperLib.Optimization.GameTheory.NashEquilibrium
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Group.Measure

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import TauCeti.Analysis.Calculus.Sard.EqualDimension

/-!
# Harsanyi's Generic Finiteness Theorem for Finite Strategic-Form Games

This module establishes **Harsanyi's generic finiteness theorem** (Wilson 1971; Harsanyi 1973)
for finite strategic-form games over arbitrary finite player types `ι` and finite action types
`A : ι → Type*`, proved completely under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) via the pivot-coordinate graph construction, equal-dimensional Sard's lemma, and
the inverse function theorem:

- **Haar-null exceptional payoffs**
  (`GameTheory.addHaar_compl_finite_isMixedNashEquilibrium_eq_zero`,
  `GameTheory.ae_finite_isMixedNashEquilibrium`,
  `GameTheory.ae_nonempty_finite_isMixedNashEquilibrium`): for every additive Haar measure `ν` on
  the payoff space `ι → (∀ j, A j) → ℝ`, the set of games admitting infinitely many mixed-strategy
  Nash equilibria has `ν`-measure zero.
- **Generic topological density** (`GameTheory.dense_setOf_finite_isMixedNashEquilibrium`,
  `GameTheory.dense_setOf_nonempty_finite_isMixedNashEquilibrium`): the set of finite-game payoffs
  having only finitely many (and nonempty when all `A j` are nonempty) mixed-strategy Nash
  equilibria is dense in the payoff space.
- **Concrete separation witnesses**: Matching Pennies (`GameTheory.matchingPenniesPayoff`) has
  finitely many (uniquely one) mixed-strategy Nash equilibria, whereas the identically zero payoff
  (`GameTheory.isMixedNashEquilibrium_zero`, `GameTheory.not_finite_isMixedNashEquilibrium_zero`,
  `GameTheory.not_finite_isMixedNashEquilibrium_zero_fin_two`) admits infinitely many
  mixed-strategy Nash equilibria whenever some player has at least two actions.

## Main declarations

- `GameTheory.addHaar_compl_finite_isMixedNashEquilibrium_eq_zero`
- `GameTheory.ae_finite_isMixedNashEquilibrium`
- `GameTheory.ae_nonempty_finite_isMixedNashEquilibrium`
- `GameTheory.dense_setOf_finite_isMixedNashEquilibrium`
- `GameTheory.dense_setOf_nonempty_finite_isMixedNashEquilibrium`
- `GameTheory.isMixedNashEquilibrium_zero`
- `GameTheory.not_finite_isMixedNashEquilibrium_zero`
- `GameTheory.finite_isMixedNashEquilibrium_matchingPennies`
- `GameTheory.not_finite_isMixedNashEquilibrium_zero_fin_two`
- `GameTheory.exists_nontrivial_finite_isMixedNashEquilibrium`
- `GameTheory.exists_nontrivial_not_finite_isMixedNashEquilibrium`

## References

* Jan Draisma, Linda Hoyer, Irem Portakal, *On the dimensions of correlated equilibrium
  polytopes of generic games*, arXiv:2608.04924 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace GameTheory

open MeasureTheory Set Filter Topology Module

/-! ### Support decomposition, pivot coordinates, Sard regularity, and local isolation -/

section GenericFinitenessProof

private abbrev SupportProfile {ι : Type*} (A : ι → Type*) :=
  ∀ i : ι, {S : Finset (A i) // S.Nonempty}

private noncomputable def pivotBase {ι : Type*} {A : ι → Type*}
    (T : SupportProfile A) (i : ι) : A i :=
  (T i).property.choose

private lemma pivotBase_mem {ι : Type*} {A : ι → Type*}
    (T : SupportProfile A) (i : ι) : pivotBase T i ∈ (T i).val :=
  (T i).property.choose_spec

private abbrev PivotIdx {ι : Type*} {A : ι → Type*} (T : SupportProfile A) :=
  Σ i : ι, {a : A i // a ∈ (T i).val ∧ a ≠ pivotBase T i}

private noncomputable def simplexWeight {ι : Type*} {A : ι → Type*}
    [∀ i, DecidableEq (A i)] (T : SupportProfile A) (ξ : PivotIdx T → ℝ) (i : ι) (a : A i) :
    ℝ :=
  if ha : a ∈ (T i).val then
    if hne : a ≠ pivotBase T i then ξ ⟨i, ⟨a, ha, hne⟩⟩
    else 1 - ∑ b ∈ ((T i).val.erase (pivotBase T i)).attach,
      ξ ⟨i, ⟨b.val, (Finset.mem_erase.mp b.property).2, (Finset.mem_erase.mp b.property).1⟩⟩
  else 0

private lemma simplexWeight_of_not_mem {ι : Type*} {A : ι → Type*}
    [∀ i, DecidableEq (A i)] (T : SupportProfile A) (ξ : PivotIdx T → ℝ) {i : ι} {a : A i}
    (ha : a ∉ (T i).val) :
    simplexWeight T ξ i a = 0 := by
  simp [simplexWeight, ha]

private lemma simplexWeight_of_mem_ne {ι : Type*} {A : ι → Type*}
    [∀ i, DecidableEq (A i)] (T : SupportProfile A) (ξ : PivotIdx T → ℝ) {i : ι} {a : A i}
    (ha : a ∈ (T i).val) (hne : a ≠ pivotBase T i) :
    simplexWeight T ξ i a = ξ ⟨i, ⟨a, ha, hne⟩⟩ := by
  simp [simplexWeight, ha, hne]

private lemma simplexWeight_pivotBase {ι : Type*} {A : ι → Type*}
    [∀ i, DecidableEq (A i)] (T : SupportProfile A) (ξ : PivotIdx T → ℝ) (i : ι) :
    simplexWeight T ξ i (pivotBase T i) =
      1 - ∑ b ∈ ((T i).val.erase (pivotBase T i)).attach,
        ξ ⟨i, ⟨b.val, (Finset.mem_erase.mp b.property).2, (Finset.mem_erase.mp b.property).1⟩⟩ := by
  simp [simplexWeight, pivotBase_mem T i]

private lemma contDiff_simplexWeight {ι : Type*} [Fintype ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    (T : SupportProfile A) (i : ι) (a : A i) (n : WithTop ℕ∞) :
    ContDiff ℝ n (fun ξ : PivotIdx T → ℝ ↦ simplexWeight T ξ i a) := by
  by_cases ha : a ∈ (T i).val
  · by_cases hne : a ≠ pivotBase T i
    · simpa only [show (fun ξ : PivotIdx T → ℝ ↦ simplexWeight T ξ i a) =
          fun ξ ↦ ξ ⟨i, ⟨a, ha, hne⟩⟩ from funext fun ξ ↦ simplexWeight_of_mem_ne T ξ ha hne]
        using contDiff_apply ℝ (fun _ ↦ ℝ) _
    · push Not at hne
      subst hne
      simpa only [show (fun ξ : PivotIdx T → ℝ ↦ simplexWeight T ξ i (pivotBase T i)) =
          fun ξ ↦ 1 - ∑ b ∈ ((T i).val.erase (pivotBase T i)).attach,
            ξ ⟨i, ⟨b.val, (Finset.mem_erase.mp b.property).2,
                (Finset.mem_erase.mp b.property).1⟩⟩ from
          funext fun ξ ↦ simplexWeight_pivotBase T ξ i]
        using contDiff_const.sub (ContDiff.sum fun b _ ↦ contDiff_apply ℝ (fun _ ↦ ℝ) _)
  · simpa only [show (fun ξ : PivotIdx T → ℝ ↦ simplexWeight T ξ i a) = fun _ ↦ 0 from
        funext fun ξ ↦ simplexWeight_of_not_mem T ξ ha] using contDiff_const

private lemma continuous_simplexWeight {ι : Type*} [Finite ι] {A : ι → Type*}
    [∀ i, Finite (A i)] [∀ i, DecidableEq (A i)]
    (T : SupportProfile A) (i : ι) (a : A i) :
    Continuous (fun ξ : PivotIdx T → ℝ ↦ simplexWeight T ξ i a) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  let _ : ∀ j, Fintype (A j) := fun j ↦ Fintype.ofFinite (A j)
  exact (contDiff_simplexWeight T i a 0).continuous

private lemma sum_simplexWeight {ι : Type*} {A : ι → Type*} [∀ i, Fintype (A i)]
    [∀ i, DecidableEq (A i)] (T : SupportProfile A) (ξ : PivotIdx T → ℝ) (i : ι) :
    ∑ a : A i, simplexWeight T ξ i a = 1 := by
  rw [← Finset.sum_subset (Finset.subset_univ (T i).val)
    fun a _ ha ↦ simplexWeight_of_not_mem T ξ ha]
  rw [← Finset.add_sum_erase (T i).val _ (pivotBase_mem T i), simplexWeight_pivotBase]
  have hrest :
      ∑ a ∈ (T i).val.erase (pivotBase T i), simplexWeight T ξ i a =
        ∑ b ∈ ((T i).val.erase (pivotBase T i)).attach,
          ξ ⟨i, ⟨b.val, (Finset.mem_erase.mp b.property).2,
              (Finset.mem_erase.mp b.property).1⟩⟩ := by
    rw [← Finset.sum_attach ((T i).val.erase (pivotBase T i))]
    exact Finset.sum_congr rfl fun b _ ↦
      simplexWeight_of_mem_ne T ξ (Finset.mem_erase.mp b.property).2
          (Finset.mem_erase.mp b.property).1
  rw [hrest]
  ring

private def compactPolytope {ι : Type*} {A : ι → Type*}
    [∀ i, DecidableEq (A i)] (T : SupportProfile A) : Set (PivotIdx T → ℝ) :=
  {ξ | ∀ i a, 0 ≤ simplexWeight T ξ i a}

private lemma isCompact_compactPolytope {ι : Type*} [Finite ι] {A : ι → Type*}
    [∀ i, Finite (A i)] [∀ i, DecidableEq (A i)] (T : SupportProfile A) :
    IsCompact (compactPolytope T) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  let _ : ∀ j, Fintype (A j) := fun j ↦ Fintype.ofFinite (A j)
  have hclosed : IsClosed (compactPolytope T) := by
    have heq : compactPolytope T = ⋂ i : ι, ⋂ a : A i, {ξ | 0 ≤ simplexWeight T ξ i a} := by
      ext ξ; simp [compactPolytope]
    rw [heq]
    exact isClosed_iInter fun i ↦ isClosed_iInter fun a ↦
      isClosed_Ici.preimage (continuous_simplexWeight T i a)
  have hsub : compactPolytope T ⊆ Set.pi Set.univ fun _ : PivotIdx T ↦ Set.Icc (0 : ℝ) 1 := by
    intro ξ hξ ⟨i, ⟨a, ha, hne⟩⟩ _
    have hq0 : 0 ≤ ξ ⟨i, ⟨a, ha, hne⟩⟩ := by
      simpa [simplexWeight_of_mem_ne T ξ ha hne] using hξ i a
    have hbase : 0 ≤ 1 - ∑ b ∈ ((T i).val.erase (pivotBase T i)).attach,
        ξ ⟨i, ⟨b.val, (Finset.mem_erase.mp b.property).2, (Finset.mem_erase.mp b.property).1⟩⟩ := by
      simpa [simplexWeight_pivotBase] using hξ i (pivotBase T i)
    have hsum_ge : ξ ⟨i, ⟨a, ha, hne⟩⟩ ≤
        ∑ b ∈ ((T i).val.erase (pivotBase T i)).attach,
          ξ ⟨i, ⟨b.val, (Finset.mem_erase.mp b.property).2, (Finset.mem_erase.mp b.property).1⟩⟩ :=
      Finset.single_le_sum (f := fun b : ↥((T i).val.erase (pivotBase T i)) ↦
          ξ ⟨i, ⟨b.val, (Finset.mem_erase.mp b.property).2, (Finset.mem_erase.mp b.property).1⟩⟩)
        (fun b _ ↦ by
          simpa [simplexWeight_of_mem_ne T ξ (Finset.mem_erase.mp b.property).2
            (Finset.mem_erase.mp b.property).1] using hξ i b.val)
        (Finset.mem_attach _ ⟨a, Finset.mem_erase.mpr ⟨hne, ha⟩⟩)
    exact ⟨hq0, by linarith⟩
  exact IsCompact.of_isClosed_subset (isCompact_univ_pi fun _ ↦ isCompact_Icc) hclosed hsub

private noncomputable def supportOf {ι : Type*} {A : ι → Type*} [∀ i, Fintype (A i)]
    (σ : ∀ i, Convexity.StdSimplex ℝ (A i)) : SupportProfile A := fun i ↦
  ⟨Finset.univ.filter (fun a ↦ 0 < (σ i).weights a), by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hempty
    have hzero : ∀ a : A i, (σ i).weights a = 0 := fun a ↦
      le_antisymm (not_lt.mp fun h ↦ hempty (Finset.mem_univ a) h) ((σ i).weights_nonneg a)
    simpa [hzero] using (σ i).total_of_fintype⟩

private def toPivotCoord {ι : Type*} {A : ι → Type*} (T : SupportProfile A)
    (σ : ∀ i, Convexity.StdSimplex ℝ (A i)) : PivotIdx T → ℝ :=
  fun q ↦ (σ q.1).weights q.2.val

private lemma simplexWeight_toPivotCoord {ι : Type*} {A : ι → Type*} [∀ i, Fintype (A i)]
    [∀ i, DecidableEq (A i)] {T : SupportProfile A} {σ : ∀ i, Convexity.StdSimplex ℝ (A i)}
    (hT : supportOf σ = T) (i : ι) (a : A i) :
    simplexWeight T (toPivotCoord T σ) i a = (σ i).weights a := by
  have hTi : (T i).val = Finset.univ.filter (fun b ↦ 0 < (σ i).weights b) :=
    congrArg Subtype.val (congrFun hT.symm i)
  have hzero_of_not_mem : ∀ c : A i, c ∉ (T i).val → (σ i).weights c = 0 := by
    intro c hc
    rw [hTi] at hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hc
    exact le_antisymm hc ((σ i).weights_nonneg c)
  by_cases ha : a ∈ (T i).val
  · by_cases hne : a ≠ pivotBase T i
    · rw [simplexWeight_of_mem_ne T (toPivotCoord T σ) ha hne]
      rfl
    · push Not at hne
      subst hne
      have hsum1 := sum_simplexWeight T (toPivotCoord T σ) i
      have hsum2 := (σ i).total_of_fintype
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (pivotBase T i))] at hsum1 hsum2
      have hcongr :
          ∑ c ∈ Finset.univ.erase (pivotBase T i), simplexWeight T (toPivotCoord T σ) i c =
            ∑ c ∈ Finset.univ.erase (pivotBase T i), (σ i).weights c := by
        refine Finset.sum_congr rfl fun c hc ↦ ?_
        have hc_ne : c ≠ pivotBase T i := (Finset.mem_erase.mp hc).1
        by_cases hcT : c ∈ (T i).val
        · rw [simplexWeight_of_mem_ne T (toPivotCoord T σ) hcT hc_ne]; rfl
        · rw [simplexWeight_of_not_mem T (toPivotCoord T σ) hcT, hzero_of_not_mem c hcT]
      linarith
  · rw [simplexWeight_of_not_mem T (toPivotCoord T σ) ha, hzero_of_not_mem a ha]

private noncomputable def indiffRes {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    (T : SupportProfile A) (u : ι → (∀ j, A j) → ℝ)
    (ξ : PivotIdx T → ℝ) (q : PivotIdx T) : ℝ :=
  multilinearPayoff u q.1 (Function.update (simplexWeight T ξ) q.1 (Pi.single q.2.val 1)) -
    multilinearPayoff u q.1
      (Function.update (simplexWeight T ξ) q.1 (Pi.single (pivotBase T q.1) 1))

private lemma continuous_indiffRes {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    (T : SupportProfile A) (u : ι → (∀ j, A j) → ℝ) :
    Continuous (indiffRes T u) := by
  refine continuous_pi fun q ↦ ?_
  have hupd (b : A q.1) : Continuous fun ξ : PivotIdx T → ℝ ↦
      Function.update (simplexWeight T ξ) q.1 (Pi.single b (1 : ℝ)) := by
    refine continuous_pi fun j ↦ continuous_pi fun c ↦ ?_
    by_cases hji : j = q.1
    · subst hji; simp [continuous_const]
    · simp only [Function.update_of_ne hji]
      exact continuous_simplexWeight T j c
  exact ((continuous_multilinearPayoff u q.1).comp (hupd q.2.val)).sub
    ((continuous_multilinearPayoff u q.1).comp (hupd (pivotBase T q.1)))

private noncomputable def solSet {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    (T : SupportProfile A) (u : ι → (∀ j, A j) → ℝ) : Set (PivotIdx T → ℝ) :=
  {ξ ∈ compactPolytope T | ∀ q, indiffRes T u ξ q = 0}

private lemma isCompact_solSet {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    (T : SupportProfile A) (u : ι → (∀ j, A j) → ℝ) :
    IsCompact (solSet T u) := by
  have heq : solSet T u = compactPolytope T ∩ ⋂ q : PivotIdx T, {ξ | indiffRes T u ξ q = 0} := by
    ext ξ; simp [solSet]
  rw [heq]
  exact (isCompact_compactPolytope T).inter_right
    (isClosed_iInter fun q ↦ isClosed_eq ((continuous_apply q).comp (continuous_indiffRes T u))
      continuous_const)

private lemma toPivotCoord_mem_solSet {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    {T : SupportProfile A} {u : ι → (∀ j, A j) → ℝ}
    {σ : ∀ j, Convexity.StdSimplex ℝ (A j)} (hσ : IsMixedNashEquilibrium u σ)
    (hT : supportOf σ = T) :
    toPivotCoord T σ ∈ solSet T u := by
  refine ⟨fun i a ↦ ?_, fun q ↦ ?_⟩
  · rw [simplexWeight_toPivotCoord hT i a]; exact (σ i).weights_nonneg a
  · have hmem : ∀ c : A q.1, c ∈ (T q.1).val ↔ 0 < (σ q.1).weights c := fun c ↦ by
      have hTi : (T q.1).val = Finset.univ.filter (fun b ↦ 0 < (σ q.1).weights b) :=
        congrArg Subtype.val (congrFun hT.symm q.1)
      rw [hTi, Finset.mem_filter]
      exact and_iff_right (Finset.mem_univ c)
    have hpos_a : 0 < (σ q.1).weights q.2.val := (hmem q.2.val).mp q.2.property.1
    have hpos_base : 0 < (σ q.1).weights (pivotBase T q.1) :=
      (hmem (pivotBase T q.1)).mp (pivotBase_mem T q.1)
    have hle1 := isMixedNashEquilibrium_iff_support.mp hσ q.1 q.2.val (pivotBase T q.1) hpos_a
    have hle2 := isMixedNashEquilibrium_iff_support.mp hσ q.1 (pivotBase T q.1) q.2.val hpos_base
    have heq_mixed : mixedPayoff u q.1 (Function.update σ q.1 (.single q.2.val)) =
        mixedPayoff u q.1 (Function.update σ q.1 (.single (pivotBase T q.1))) :=
      le_antisymm hle2 hle1
    have hweight_upd (b : A q.1) :
        (fun j ↦ (⇑(Function.update σ q.1 (.single b) j).weights : A j → ℝ)) =
          Function.update (simplexWeight T (toPivotCoord T σ)) q.1 (Pi.single b 1) := by
      ext j c
      by_cases hj : j = q.1
      · subst hj
        simp [Convexity.StdSimplex.weights_single, Finsupp.single_apply, Pi.single_apply, eq_comm]
      · simp [hj, simplexWeight_toPivotCoord hT]
    have h1 := mixedPayoff_eq_multilinearPayoff u q.1 (Function.update σ q.1 (.single q.2.val))
    have h2 := mixedPayoff_eq_multilinearPayoff u q.1
      (Function.update σ q.1 (.single (pivotBase T q.1)))
    rw [hweight_upd q.2.val] at h1
    rw [hweight_upd (pivotBase T q.1)] at h2
    simp only [indiffRes, ← h1, ← h2, heq_mixed, sub_self]

private lemma injOn_toPivotCoord {ι : Type*} {A : ι → Type*} [∀ i, Fintype (A i)]
    (T : SupportProfile A) :
    Set.InjOn (toPivotCoord T) {σ : ∀ i, Convexity.StdSimplex ℝ (A i) | supportOf σ = T} := by
  classical
  intro σ₁ h₁ σ₂ h₂ hcoords
  ext i a
  calc
    (σ₁ i).weights a = simplexWeight T (toPivotCoord T σ₁) i a :=
      (simplexWeight_toPivotCoord h₁ i a).symm
    _ = simplexWeight T (toPivotCoord T σ₂) i a := by rw [hcoords]
    _ = (σ₂ i).weights a := simplexWeight_toPivotCoord h₂ i a

private abbrev OppChoice {ι : Type*} {A : ι → Type*} (T : SupportProfile A) :=
  ∀ i : ι, (∀ m : {m : ι // m ≠ i}, {a : A m.val // a ∈ (T m.val).val})

private noncomputable def oppWeight {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ i, DecidableEq (A i)] (T : SupportProfile A) (j : OppChoice T)
    (ξ : PivotIdx T → ℝ) (i : ι) : ℝ :=
  ∏ m : {m : ι // m ≠ i}, simplexWeight T ξ m.val (j i m).val

private lemma contDiff_oppWeight {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] (T : SupportProfile A) (j : OppChoice T)
    (i : ι) (n : WithTop ℕ∞) :
    ContDiff ℝ n (fun ξ : PivotIdx T → ℝ ↦ oppWeight T j ξ i) :=
  contDiff_prod fun m _ ↦ contDiff_simplexWeight T m.val (j i m).val n

private def openChart {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ i, DecidableEq (A i)] (T : SupportProfile A) (j : OppChoice T) :
    Set (PivotIdx T → ℝ) :=
  {ξ | ∀ i, oppWeight T j ξ i ≠ 0}

private lemma isOpen_openChart {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ i, Finite (A i)] [∀ i, DecidableEq (A i)] (T : SupportProfile A) (j : OppChoice T) :
    IsOpen (openChart T j) := by
  let _ : ∀ i, Fintype (A i) := fun i ↦ Fintype.ofFinite (A i)
  have heq : openChart T j = ⋂ i : ι, {ξ | oppWeight T j ξ i ≠ 0} := by
    ext ξ; simp [openChart]
  rw [heq]
  exact isOpen_iInter_of_finite fun i ↦
    isOpen_ne.preimage (contDiff_oppWeight T j i 0).continuous

private lemma exists_mem_openChart {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ i, Finite (A i)] [∀ i, DecidableEq (A i)] (T : SupportProfile A) (ξ : PivotIdx T → ℝ) :
    ∃ j : OppChoice T, ξ ∈ openChart T j := by
  let _ : ∀ i, Fintype (A i) := fun i ↦ Fintype.ofFinite (A i)
  have hpick : ∀ m : ι, ∃ a : {a : A m // a ∈ (T m).val}, simplexWeight T ξ m a.val ≠ 0 := by
    intro m
    by_contra hall
    push Not at hall
    have hzero : ∑ a ∈ (T m).val, simplexWeight T ξ m a = 0 :=
      Finset.sum_eq_zero fun a ha ↦ hall ⟨a, ha⟩
    have hsum1 := sum_simplexWeight T ξ m
    rw [← Finset.sum_subset (Finset.subset_univ (T m).val)
      fun a _ ha ↦ simplexWeight_of_not_mem T ξ ha] at hsum1
    linarith
  choose a_pick ha_ne using hpick
  refine ⟨fun i m ↦ a_pick m.val, fun i ↦ Finset.prod_ne_zero_iff.mpr fun m _ ↦ ha_ne m.val⟩

private def pivotAction {ι : Type*} [DecidableEq ι] {A : ι → Type*}
    (T : SupportProfile A) (j : OppChoice T) (q : PivotIdx T) : ∀ m : ι, A m :=
  fun m ↦ if h : m = q.1 then h ▸ q.2.val else (j q.1 ⟨m, h⟩).val

private def pivotEmbed {ι : Type*} [DecidableEq ι] {A : ι → Type*}
    (T : SupportProfile A) (j : OppChoice T) : PivotIdx T ↪ ι × (∀ m, A m) where
  toFun q := (q.1, pivotAction T j q)
  inj' q₁ q₂ h := by
    rcases q₁ with ⟨i₁, ⟨a₁, ha₁, hne₁⟩⟩
    rcases q₂ with ⟨i₂, ⟨a₂, ha₂, hne₂⟩⟩
    obtain ⟨hi, hact⟩ := Prod.mk.inj h
    dsimp only at hi hact
    subst hi
    have ha : a₁ = a₂ := by simpa [pivotAction] using congrFun hact i₁
    subst ha
    rfl

private abbrev RestIdx {α β : Type*} [Fintype α] [DecidableEq β] (p : α ↪ β) :=
  {x : β // x ∉ Finset.univ.image p}

private noncomputable def splitEquiv {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (p : α ↪ β) :
    (β → ℝ) ≃L[ℝ] (α → ℝ) × (RestIdx p → ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun u ↦ (fun q ↦ u (p q), fun r ↦ u r.val)
      invFun := fun z x ↦
        if hx : x ∈ Finset.univ.image p then
          z.1 (Classical.choose (Finset.mem_image.mp hx))
        else z.2 ⟨x, hx⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun u ↦ by
        ext x
        dsimp only
        by_cases hx : x ∈ Finset.univ.image p
        · rw [dite_eq_left hx, (Finset.mem_image.mp hx).choose_spec.2]
        · rw [dite_eq_right hx]
      right_inv := fun z ↦ by
        ext x
        · dsimp only
          have hx : p x ∈ Finset.univ.image p := Finset.mem_image_of_mem p (Finset.mem_univ x)
          rw [dite_eq_left hx]
          exact congrArg z.1 (p.injective (Finset.mem_image.mp hx).choose_spec.2)
        · dsimp only
          rw [dite_eq_right x.property] }

private noncomputable def curryPayoffEquiv {ι : Type*} [Fintype ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] :
    (ι → (∀ m, A m) → ℝ) ≃L[ℝ] ((ι × (∀ m, A m)) → ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := Function.uncurry
      invFun := Function.curry
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

private noncomputable def payoffSplitEquiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    (T : SupportProfile A) (j : OppChoice T) :
    (ι → (∀ m, A m) → ℝ) ≃L[ℝ]
      (PivotIdx T → ℝ) × (RestIdx (pivotEmbed T j) → ℝ) :=
  curryPayoffEquiv.trans (splitEquiv (pivotEmbed T j))

private noncomputable def liftPiv {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] (T : SupportProfile A) (j : OppChoice T)
    (u_piv : PivotIdx T → ℝ) : ι → (∀ m, A m) → ℝ :=
  (payoffSplitEquiv T j).symm (u_piv, 0)

private noncomputable def liftRest {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] (T : SupportProfile A) (j : OppChoice T)
    (u_rest : RestIdx (pivotEmbed T j) → ℝ) : ι → (∀ m, A m) → ℝ :=
  (payoffSplitEquiv T j).symm (0, u_rest)

private lemma liftPiv_apply_of_mem {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] (T : SupportProfile A) (j : OppChoice T)
    (u_piv : PivotIdx T → ℝ) (q : PivotIdx T) :
    liftPiv T j u_piv q.1 (pivotAction T j q) = u_piv q := by
  have hx : pivotEmbed T j q ∈ Finset.univ.image (pivotEmbed T j) :=
    Finset.mem_image_of_mem _ (Finset.mem_univ q)
  change (if h : pivotEmbed T j q ∈ Finset.univ.image (pivotEmbed T j) then _ else _) = u_piv q
  rw [dite_eq_left hx]
  exact congrArg u_piv ((pivotEmbed T j).injective (Finset.mem_image.mp hx).choose_spec.2)

private lemma liftPiv_apply_of_not_mem {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] (T : SupportProfile A) (j : OppChoice T)
    (u_piv : PivotIdx T → ℝ) (i : ι) (b : ∀ m, A m)
    (hb : (i, b) ∉ Set.range (pivotEmbed T j)) :
    liftPiv T j u_piv i b = 0 := by
  have hx : (i, b) ∉ Finset.univ.image (pivotEmbed T j) := by
    simpa [Finset.mem_image, Set.mem_range] using hb
  change (if h : (i, b) ∈ Finset.univ.image (pivotEmbed T j) then _ else _) = 0
  rw [dite_eq_right hx]
  rfl

private lemma multilinearPayoff_liftPiv_pivot {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    (T : SupportProfile A) (j : OppChoice T) (u_piv : PivotIdx T → ℝ)
    (w : ∀ m, A m → ℝ) (q : PivotIdx T) :
    multilinearPayoff (liftPiv T j u_piv) q.1 (Function.update w q.1 (Pi.single q.2.val 1)) =
      (∏ m : {m : ι // m ≠ q.1}, w m.val (j q.1 m).val) * u_piv q := by
  rw [multilinearPayoff_apply]
  have hsingle : ∀ b : ∀ m, A m, b ≠ pivotAction T j q →
      (∏ m, Function.update w q.1 (Pi.single q.2.val (1 : ℝ)) m (b m)) *
        liftPiv T j u_piv q.1 b = 0 := by
    intro b hbne
    by_cases hbi : b q.1 = q.2.val
    · have hnot : (q.1, b) ∉ Set.range (pivotEmbed T j) := by
        rintro ⟨q', hq'⟩
        rcases q with ⟨i1, ⟨a1, ha1, hne1⟩⟩
        rcases q' with ⟨i2, ⟨a2, ha2, hne2⟩⟩
        obtain ⟨hi, hact⟩ := Prod.mk.inj hq'
        dsimp only at hi hact hbi
        subst hi
        have ha : a2 = a1 := by
          have h1 := congrFun hact i2
          simp only [pivotAction, ↓reduceDIte] at h1
          exact h1.trans hbi
        subst ha
        exact hbne hact.symm
      rw [liftPiv_apply_of_not_mem T j u_piv q.1 b hnot, mul_zero]
    · have hprod0 : ∏ m, Function.update w q.1 (Pi.single q.2.val (1 : ℝ)) m (b m) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ q.1) (by simp [Pi.single_eq_of_ne hbi])
      rw [hprod0, zero_mul]
  rw [Finset.sum_eq_single (pivotAction T j q) (fun b _ hb ↦ hsingle b hb)
    (fun h ↦ (h (Finset.mem_univ _)).elim)]
  rw [liftPiv_apply_of_mem T j u_piv q]
  congr 1
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ q.1)]
  simp only [Function.update_self, pivotAction, ↓reduceDIte, Pi.single_eq_same, one_mul]
  rw [← Finset.prod_attach (Finset.univ.erase q.1)]
  let e : ↥(Finset.univ.erase q.1) ≃ {m : ι // m ≠ q.1} :=
    { toFun := fun m ↦ ⟨m.val, (Finset.mem_erase.mp m.property).1⟩
      invFun := fun m ↦ ⟨m.val, Finset.mem_erase.mpr ⟨m.property, Finset.mem_univ _⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  refine Fintype.prod_equiv e _ (fun m ↦ w m.val (j q.1 m).val) fun m ↦ ?_
  have hm : m.val ≠ q.1 := (Finset.mem_erase.mp m.property).1
  simp only [Function.update_of_ne hm, dite_eq_right hm]
  rfl

private lemma multilinearPayoff_liftPiv_base {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    (T : SupportProfile A) (j : OppChoice T)
    (u_piv : PivotIdx T → ℝ) (w : ∀ m, A m → ℝ) (i : ι) :
    multilinearPayoff (liftPiv T j u_piv) i (Function.update w i (Pi.single (pivotBase T i) 1)) =
      0 := by
  rw [multilinearPayoff_apply]
  refine Finset.sum_eq_zero fun b _ ↦ ?_
  by_cases hbi : b i = pivotBase T i
  · have hnot : (i, b) ∉ Set.range (pivotEmbed T j) := by
      rintro ⟨q', hq'⟩
      rcases q' with ⟨i', ⟨a', ha', hne'⟩⟩
      obtain ⟨hi, hact⟩ := Prod.mk.inj hq'
      dsimp only at hi hact
      subst hi
      have ha : a' = pivotBase T i' := by
        have h1 := congrFun hact i'
        simp only [pivotAction, ↓reduceDIte] at h1
        exact h1.trans hbi
      exact hne' ha
    rw [liftPiv_apply_of_not_mem T j u_piv i b hnot, mul_zero]
  · have hprod0 : ∏ m, Function.update w i (Pi.single (pivotBase T i) (1 : ℝ)) m (b m) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [Pi.single_eq_of_ne hbi])
    rw [hprod0, zero_mul]

private lemma indiffRes_eq_linear_add_rest {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    (T : SupportProfile A) (j : OppChoice T)
    (u : ι → (∀ m, A m) → ℝ) (ξ : PivotIdx T → ℝ) (q : PivotIdx T) :
    indiffRes T u ξ q =
      oppWeight T j ξ q.1 * (payoffSplitEquiv T j u).1 q +
        indiffRes T (liftRest T j (payoffSplitEquiv T j u).2) ξ q := by
  have hu : u = liftPiv T j (payoffSplitEquiv T j u).1 +
      liftRest T j (payoffSplitEquiv T j u).2 := by
    rw [liftPiv, liftRest, ← ContinuousLinearEquiv.map_add,
      show ((payoffSplitEquiv T j u).1, (0 : RestIdx (pivotEmbed T j) → ℝ)) +
        (0, (payoffSplitEquiv T j u).2) = payoffSplitEquiv T j u by ext <;> simp,
      (payoffSplitEquiv T j).symm_apply_apply]
  have hml_add (u₁ u₂ : ι → (∀ m, A m) → ℝ) (i : ι) (w : ∀ m, A m → ℝ) :
      multilinearPayoff (u₁ + u₂) i w = multilinearPayoff u₁ i w + multilinearPayoff u₂ i w := by
    simp only [multilinearPayoff_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  conv_lhs => rw [hu]
  simp only [indiffRes, hml_add]
  rw [multilinearPayoff_liftPiv_pivot, multilinearPayoff_liftPiv_base]
  change oppWeight T j ξ q.1 * (payoffSplitEquiv T j u).1 q + _ - (0 + _) = _
  ring

private noncomputable def phiMap {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] (T : SupportProfile A) (j : OppChoice T)
    (z : (PivotIdx T → ℝ) × (RestIdx (pivotEmbed T j) → ℝ)) (q : PivotIdx T) : ℝ :=
  - indiffRes T (liftRest T j z.2) z.1 q / oppWeight T j z.1 q.1

private noncomputable def psiMap {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] (T : SupportProfile A) (j : OppChoice T)
    (z : (PivotIdx T → ℝ) × (RestIdx (pivotEmbed T j) → ℝ)) : ι → (∀ m, A m) → ℝ :=
  (payoffSplitEquiv T j).symm (phiMap T j z, z.2)

private lemma psiMap_eq_of_indiffRes_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    (T : SupportProfile A) (j : OppChoice T) {u : ι → (∀ m, A m) → ℝ} {ξ : PivotIdx T → ℝ}
    (hξ : ξ ∈ openChart T j) (hsol : ∀ q, indiffRes T u ξ q = 0) :
    psiMap T j (ξ, (payoffSplitEquiv T j u).2) = u := by
  have hphi : phiMap T j (ξ, (payoffSplitEquiv T j u).2) = (payoffSplitEquiv T j u).1 := by
    ext q
    have h0 := hsol q
    rw [indiffRes_eq_linear_add_rest T j u ξ q] at h0
    have hne : oppWeight T j ξ q.1 ≠ 0 := hξ q.1
    simp only [phiMap]
    rw [div_eq_iff hne]
    linarith
  simp only [psiMap, hphi]
  exact (payoffSplitEquiv T j).symm_apply_apply u

private lemma contDiffAt_psiMap {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] (T : SupportProfile A) (j : OppChoice T)
    {z : (PivotIdx T → ℝ) × (RestIdx (pivotEmbed T j) → ℝ)} (hz : z.1 ∈ openChart T j) :
    ContDiffAt ℝ (1 : WithTop ℕ∞) (psiMap T j) z := by
  refine ((payoffSplitEquiv T j).symm.toContinuousLinearMap.contDiff
    (n := (1 : WithTop ℕ∞))).contDiffAt.comp z (ContDiffAt.prodMk ?_ contDiffAt_snd)
  refine contDiffAt_pi.mpr fun q ↦ ?_
  have hdenom : ContDiffAt ℝ (1 : WithTop ℕ∞)
      (fun w : (PivotIdx T → ℝ) × (RestIdx (pivotEmbed T j) → ℝ) ↦ oppWeight T j w.1 q.1) z :=
    (contDiff_oppWeight T j q.1 1).contDiffAt.comp z contDiffAt_fst
  have hlift : ContDiff ℝ (1 : WithTop ℕ∞)
      (fun w : (PivotIdx T → ℝ) × (RestIdx (pivotEmbed T j) → ℝ) ↦ liftRest T j w.2) :=
    ((payoffSplitEquiv T j).symm.toContinuousLinearMap.contDiff
      (n := (1 : WithTop ℕ∞))).comp (contDiff_const.prodMk contDiff_snd)
  have hml (b : A q.1) : ContDiffAt ℝ (1 : WithTop ℕ∞)
      (fun w : (PivotIdx T → ℝ) × (RestIdx (pivotEmbed T j) → ℝ) ↦
        multilinearPayoff (liftRest T j w.2) q.1
          (Function.update (simplexWeight T w.1) q.1 (Pi.single b 1))) z := by
    simp only [multilinearPayoff_apply]
    refine ContDiffAt.sum fun a _ ↦ ContDiffAt.mul ?_ ?_
    · refine contDiffAt_prod fun m _ ↦ ?_
      by_cases hm : m = q.1
      · subst hm; simpa only [Function.update_self] using contDiffAt_const
      · simp only [Function.update_of_ne hm]
        exact (contDiff_simplexWeight T m (a m) 1).contDiffAt.comp z contDiffAt_fst
    · exact ((contDiff_apply ℝ (fun _ ↦ ℝ) a).comp
        ((contDiff_apply ℝ (fun _ ↦ (∀ m, A m) → ℝ) q.1).comp hlift)).contDiffAt
  exact ((hml q.2.val).sub (hml (pivotBase T q.1))).neg.div hdenom (hz q.1)

private noncomputable def critSet {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    (T : SupportProfile A) (j : OppChoice T) :
    Set ((PivotIdx T → ℝ) × (RestIdx (pivotEmbed T j) → ℝ)) :=
  {z | z.1 ∈ openChart T j ∧ ¬ Function.Surjective (fderiv ℝ (psiMap T j) z)}

private noncomputable def badPayoffSet (ι : Type*) [Fintype ι] [DecidableEq ι]
    (A : ι → Type*) [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] :
    Set (ι → (∀ m, A m) → ℝ) :=
  ⋃ T : SupportProfile A, ⋃ j : OppChoice T, psiMap T j '' critSet T j

private lemma addHaar_badPayoffSet_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    (ν : Measure (ι → (∀ m, A m) → ℝ)) [Measure.IsAddHaarMeasure ν] :
    ν (badPayoffSet ι A) = 0 := by
  refine measure_iUnion_null fun T ↦ measure_iUnion_null fun j ↦ ?_
  have hdim : finrank ℝ ((PivotIdx T → ℝ) × (RestIdx (pivotEmbed T j) → ℝ)) =
      finrank ℝ (ι → (∀ m, A m) → ℝ) :=
    (payoffSplitEquiv T j).toLinearEquiv.finrank_eq.symm
  refine TauCeti.addHaar_image_eq_zero_of_not_surjective_fderivWithin ν hdim ?_ fun _ hz ↦ hz.2
  exact fun z hz ↦
    ((contDiffAt_psiMap T j hz.1).differentiableAt one_ne_zero).hasFDerivAt.hasFDerivWithinAt

private lemma finite_solSet_of_notMem_badPayoffSet {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    {u : ι → (∀ m, A m) → ℝ} (hu : u ∉ badPayoffSet ι A) (T : SupportProfile A) :
    (solSet T u).Finite := by
  classical
  have hcover : ∀ ξ₀ ∈ solSet T u, ∃ V : Set (PivotIdx T → ℝ),
      IsOpen V ∧ ξ₀ ∈ V ∧ ∀ ξ ∈ solSet T u, ξ ∈ V → ξ = ξ₀ := by
    intro ξ₀ hξ₀
    obtain ⟨j, hj⟩ := exists_mem_openChart T ξ₀
    let u_rest := (payoffSplitEquiv T j u).2
    let z₀ : (PivotIdx T → ℝ) × (RestIdx (pivotEmbed T j) → ℝ) := (ξ₀, u_rest)
    have hpsi₀ : psiMap T j z₀ = u := psiMap_eq_of_indiffRes_eq_zero T j hj hξ₀.2
    have hsurj : Function.Surjective (fderiv ℝ (psiMap T j) z₀) := by
      by_contra hns
      apply hu
      refine mem_iUnion.mpr ⟨T, mem_iUnion.mpr ⟨j, ⟨z₀, ⟨hj, hns⟩, hpsi₀⟩⟩⟩
    have hdim : finrank ℝ ((PivotIdx T → ℝ) × (RestIdx (pivotEmbed T j) → ℝ)) =
        finrank ℝ (ι → (∀ m, A m) → ℝ) :=
      (payoffSplitEquiv T j).toLinearEquiv.finrank_eq.symm
    have hbij : Function.Bijective (fderiv ℝ (psiMap T j) z₀) :=
      ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mpr hsurj, hsurj⟩
    let e : ((PivotIdx T → ℝ) × (RestIdx (pivotEmbed T j) → ℝ)) ≃L[ℝ]
        (ι → (∀ m, A m) → ℝ) :=
      (LinearEquiv.ofBijective
        (fderiv ℝ (psiMap T j) z₀).toLinearMap hbij).toContinuousLinearEquiv
    have he_coe : (e : _ →L[ℝ] _) = fderiv ℝ (psiMap T j) z₀ :=
      ContinuousLinearMap.ext fun _ ↦ rfl
    have hcd : ContDiffAt ℝ (1 : WithTop ℕ∞) (psiMap T j) z₀ := contDiffAt_psiMap T j hj
    have hstrict : HasStrictFDerivAt (psiMap T j) (e : _ →L[ℝ] _) z₀ := by
      refine hcd.hasStrictFDerivAt ?_ one_ne_zero
      rw [he_coe]
      exact (hcd.differentiableAt one_ne_zero).hasFDerivAt
    let H := hstrict.toOpenPartialHomeomorph (psiMap T j)
    refine ⟨((fun ξ : PivotIdx T → ℝ ↦ (ξ, u_rest)) ⁻¹' H.source) ∩ openChart T j,
      (H.open_source.preimage (Continuous.prodMk_left u_rest)).inter (isOpen_openChart T j),
      ⟨hstrict.mem_toOpenPartialHomeomorph_source, hj⟩, fun ξ hξ ⟨hW, hjξ⟩ ↦ ?_⟩
    have hpsi : psiMap T j (ξ, u_rest) = u :=
      psiMap_eq_of_indiffRes_eq_zero T j hjξ hξ.2
    have hz_eq : (ξ, u_rest) = z₀ :=
      H.injOn hW hstrict.mem_toOpenPartialHomeomorph_source (hpsi.trans hpsi₀.symm)
    exact (Prod.mk.inj hz_eq).1
  choose V hV_open hV_mem hV_uniq using hcover
  let V' (ξ₀ : PivotIdx T → ℝ) : Set (PivotIdx T → ℝ) :=
    if h : ξ₀ ∈ solSet T u then V ξ₀ h else ∅
  have hV'_open : ∀ ξ₀ ∈ solSet T u, IsOpen (V' ξ₀) := fun ξ₀ h ↦ by
    dsimp only [V']
    rw [dite_eq_left h]
    exact hV_open ξ₀ h
  have hsub : solSet T u ⊆ ⋃ ξ₀ ∈ solSet T u, V' ξ₀ := fun ξ hξ ↦
    mem_iUnion₂.mpr ⟨ξ, hξ, by dsimp only [V']; rw [dite_eq_left hξ]; exact hV_mem ξ hξ⟩
  obtain ⟨s', hs'_sub, hs'_fin, hs'_cov⟩ :=
    (isCompact_solSet T u).elim_finite_subcover_image hV'_open hsub
  refine hs'_fin.subset fun ξ hξ ↦ ?_
  obtain ⟨ξ₀, hξ₀s', hξV'⟩ := mem_iUnion₂.mp (hs'_cov hξ)
  have hξ₀ := hs'_sub hξ₀s'
  dsimp only [V'] at hξV'
  rw [dite_eq_left hξ₀] at hξV'
  rwa [hV_uniq ξ₀ hξ₀ ξ hξ hξV']

private lemma finite_isMixedNashEquilibrium_of_notMem_badPayoffSet {ι : Type*} [Fintype ι]
    [DecidableEq ι] {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    {u : ι → (∀ m, A m) → ℝ} (hu : u ∉ badPayoffSet ι A) :
    {σ : ∀ j, Convexity.StdSimplex ℝ (A j) | IsMixedNashEquilibrium u σ}.Finite := by
  have heq : {σ : ∀ j, Convexity.StdSimplex ℝ (A j) | IsMixedNashEquilibrium u σ} =
      ⋃ T : SupportProfile A,
        {σ : ∀ j, Convexity.StdSimplex ℝ (A j) |
          IsMixedNashEquilibrium u σ ∧ supportOf σ = T} := by
    ext σ
    simp only [mem_ofPred_eq, mem_iUnion]
    exact ⟨fun h ↦ ⟨supportOf σ, h, rfl⟩, fun ⟨_, h, _⟩ ↦ h⟩
  rw [heq]
  refine finite_iUnion fun T ↦ ?_
  have himg : (toPivotCoord T ''
      {σ : ∀ j, Convexity.StdSimplex ℝ (A j) |
        IsMixedNashEquilibrium u σ ∧ supportOf σ = T}).Finite :=
    (finite_solSet_of_notMem_badPayoffSet hu T).subset fun _ ⟨σ, ⟨hσ, hT⟩, hξ⟩ ↦
      hξ ▸ toPivotCoord_mem_solSet hσ hT
  exact himg.of_finite_image ((injOn_toPivotCoord T).mono fun _ h ↦ h.2)

end GenericFinitenessProof

/-! ### Harsanyi's generic finiteness theorem -/

section MainTheorems

/-- **Harsanyi's generic finiteness theorem (Haar-null exceptional payoffs)**: for any finite
player set $\iota$, finite action sets $A_i$, and additive Haar measure $\nu$ on the payoff space
$\prod_{i \in \iota} \mathbb{R}^{\prod_j A_j}$, the set of games having infinitely many
mixed-strategy Nash equilibria has $\nu$-measure zero. -/
theorem addHaar_compl_finite_isMixedNashEquilibrium_eq_zero
    {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*} [∀ i, Fintype (A i)]
    (ν : MeasureTheory.Measure (ι → (∀ j, A j) → ℝ))
    [MeasureTheory.Measure.IsAddHaarMeasure ν] :
    ν {u : ι → (∀ j, A j) → ℝ |
      ¬ {σ : ∀ j, Convexity.StdSimplex ℝ (A j) | IsMixedNashEquilibrium u σ}.Finite} = 0 := by
  classical
  refine measure_mono_null (fun u hu ↦ ?_) (addHaar_badPayoffSet_eq_zero (ι := ι) (A := A) ν)
  by_contra hnb
  exact hu (finite_isMixedNashEquilibrium_of_notMem_badPayoffSet hnb)

/-- Almost every finite strategic-form game with respect to any additive Haar measure on payoff
space has only finitely many mixed-strategy Nash equilibria. -/
theorem ae_finite_isMixedNashEquilibrium
    {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*} [∀ i, Fintype (A i)]
    (ν : MeasureTheory.Measure (ι → (∀ j, A j) → ℝ))
    [MeasureTheory.Measure.IsAddHaarMeasure ν] :
    ∀ᵐ u ∂ν, {σ : ∀ j, Convexity.StdSimplex ℝ (A j) | IsMixedNashEquilibrium u σ}.Finite :=
  ae_iff.mpr (addHaar_compl_finite_isMixedNashEquilibrium_eq_zero ν)

/-- Almost every finite strategic-form game with finite nonempty action sets has a nonempty finite
set of mixed-strategy Nash equilibria. -/
theorem ae_nonempty_finite_isMixedNashEquilibrium
    {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*} [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] (ν : MeasureTheory.Measure (ι → (∀ j, A j) → ℝ))
    [MeasureTheory.Measure.IsAddHaarMeasure ν] :
    ∀ᵐ u ∂ν,
      {σ : ∀ j, Convexity.StdSimplex ℝ (A j) | IsMixedNashEquilibrium u σ}.Nonempty ∧
        {σ : ∀ j, Convexity.StdSimplex ℝ (A j) | IsMixedNashEquilibrium u σ}.Finite :=
  (ae_finite_isMixedNashEquilibrium ν).mono fun u hu ↦
    ⟨exists_isMixedNashEquilibrium u, hu⟩

/-- **Harsanyi's generic finiteness theorem (topological density)**: the set of finite-game
payoffs admitting only finitely many mixed-strategy Nash equilibria is dense in the payoff space
$\prod_{i \in \iota} \mathbb{R}^{\prod_j A_j}$. -/
theorem dense_setOf_finite_isMixedNashEquilibrium
    {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*} [∀ i, Fintype (A i)] :
    Dense {u : ι → (∀ j, A j) → ℝ |
      {σ : ∀ j, Convexity.StdSimplex ℝ (A j) | IsMixedNashEquilibrium u σ}.Finite} :=
  Measure.dense_of_ae (ae_finite_isMixedNashEquilibrium (Measure.addHaar))

/-- For finite nonempty action sets, the set of payoffs admitting a nonempty finite set of
mixed-strategy Nash equilibria is dense in the payoff space. -/
theorem dense_setOf_nonempty_finite_isMixedNashEquilibrium
    {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*} [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] :
    Dense {u : ι → (∀ j, A j) → ℝ |
      {σ : ∀ j, Convexity.StdSimplex ℝ (A j) | IsMixedNashEquilibrium u σ}.Nonempty ∧
        {σ : ∀ j, Convexity.StdSimplex ℝ (A j) | IsMixedNashEquilibrium u σ}.Finite} :=
  Measure.dense_of_ae (ae_nonempty_finite_isMixedNashEquilibrium (Measure.addHaar))

end MainTheorems

/-! ### Zero-payoff degeneracy and concrete separation witnesses -/

section SeparationWitnesses

/-- Every mixed-strategy profile is a mixed-strategy Nash equilibrium of the identically zero
payoff game. -/
theorem isMixedNashEquilibrium_zero {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] (σ : ∀ j, Convexity.StdSimplex ℝ (A j)) :
    IsMixedNashEquilibrium (0 : ι → (∀ j, A j) → ℝ) σ := by
  rw [isMixedNashEquilibrium_iff]
  intro i τ
  simp [mixedPayoff_apply]

/-- Whenever at least one player $i_0$ has at least two actions (`Nontrivial (A i₀)`), the
identically zero game has infinitely many mixed-strategy Nash equilibria. -/
theorem not_finite_isMixedNashEquilibrium_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] (i₀ : ι) [Nontrivial (A i₀)] :
    ¬ {σ : ∀ j, Convexity.StdSimplex ℝ (A j) |
      IsMixedNashEquilibrium (0 : ι → (∀ j, A j) → ℝ) σ}.Finite := by
  classical
  obtain ⟨a, b, hab⟩ := exists_pair_ne (A i₀)
  let s : ℕ → Convexity.StdSimplex ℝ (A i₀) := fun n ↦
    { weights :=
        (1 - 1 / ((n : ℝ) + 2)) • Finsupp.single a 1 + (1 / ((n : ℝ) + 2)) • Finsupp.single b 1
      nonneg := fun c ↦ by
        have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
        have hpos' : (0 : ℝ) ≤ 1 / ((n : ℝ) + 2) := by positivity
        have hle : 1 / ((n : ℝ) + 2) ≤ 1 := by
          rw [div_le_one hpos]
          linarith [Nat.cast_nonneg (α := ℝ) n]
        change (0 : ℝ) ≤ ((1 - 1 / ((n : ℝ) + 2)) • Finsupp.single a (1 : ℝ) +
          (1 / ((n : ℝ) + 2)) • Finsupp.single b (1 : ℝ)) c
        simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Finsupp.single_apply]
        split_ifs <;> linarith
      total := by
        rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
        simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Finsupp.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_add_distrib,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, sub_add_cancel] }
  let c₀ : ∀ j, A j := fun j ↦ Classical.arbitrary (A j)
  let σ_fam : ℕ → ∀ j, Convexity.StdSimplex ℝ (A j) :=
    fun n ↦ Function.update (fun j ↦ Convexity.StdSimplex.single (c₀ j)) i₀ (s n)
  have hinj : Function.Injective σ_fam := by
    intro m n hmn
    have hwb : (σ_fam m i₀).weights b = (σ_fam n i₀).weights b :=
      congrArg (fun τ : ∀ j, Convexity.StdSimplex ℝ (A j) ↦ (τ i₀).weights b) hmn
    have hweight (k : ℕ) : (σ_fam k i₀).weights b = 1 / ((k : ℝ) + 2) := by
      simp [σ_fam, s, hab]
    rw [hweight m, hweight n] at hwb
    have hden : (m : ℝ) + 2 = (n : ℝ) + 2 := by
      exact inv_injective (by simpa [one_div] using hwb)
    exact Nat.cast_injective (by linarith : (m : ℝ) = n)
  have hsub : Set.range σ_fam ⊆
      {σ : ∀ j, Convexity.StdSimplex ℝ (A j) |
        IsMixedNashEquilibrium (0 : ι → (∀ j, A j) → ℝ) σ} := by
    rintro _ ⟨n, rfl⟩
    exact isMixedNashEquilibrium_zero _
  exact fun hfin ↦ (Set.infinite_range_of_injective hinj) (hfin.subset hsub)

/-- Matching Pennies is a regular game with finitely many (uniquely one) mixed-strategy Nash
equilibria. -/
theorem finite_isMixedNashEquilibrium_matchingPennies :
    {σ : Fin 2 → Convexity.StdSimplex ℝ (Fin 2) |
      IsMixedNashEquilibrium matchingPenniesPayoff σ}.Finite := by
  have heq : {σ : Fin 2 → Convexity.StdSimplex ℝ (Fin 2) |
      IsMixedNashEquilibrium matchingPenniesPayoff σ} =
      {fun _ ↦ Convexity.StdSimplex.barycenter} := by
    ext σ
    exact isMixedNashEquilibrium_matchingPennies_iff σ
  rw [heq]
  exact Set.finite_singleton _

/-- The identically zero two-player two-action game is non-generic: its mixed-strategy Nash
equilibrium set is infinite. -/
theorem not_finite_isMixedNashEquilibrium_zero_fin_two :
    ¬ {σ : Fin 2 → Convexity.StdSimplex ℝ (Fin 2) |
      IsMixedNashEquilibrium (0 : Fin 2 → (Fin 2 → Fin 2) → ℝ) σ}.Finite :=
  not_finite_isMixedNashEquilibrium_zero (i₀ := (0 : Fin 2))

/-- Nontrivial witness of a finite strategic-form game having finitely many mixed-strategy Nash
equilibria. -/
theorem exists_nontrivial_finite_isMixedNashEquilibrium :
    ∃ (n m : ℕ) (u : Fin n → (Fin n → Fin m) → ℝ),
      Nontrivial (Fin n) ∧ Nontrivial (Fin m) ∧
        {σ : Fin n → Convexity.StdSimplex ℝ (Fin m) | IsMixedNashEquilibrium u σ}.Finite :=
  ⟨2, 2, matchingPenniesPayoff, inferInstance, inferInstance,
    finite_isMixedNashEquilibrium_matchingPennies⟩

/-- Nontrivial witness of a non-generic finite strategic-form game having infinitely many
mixed-strategy Nash equilibria. -/
theorem exists_nontrivial_not_finite_isMixedNashEquilibrium :
    ∃ (n m : ℕ) (u : Fin n → (Fin n → Fin m) → ℝ),
      Nontrivial (Fin n) ∧ Nontrivial (Fin m) ∧
        ¬ {σ : Fin n → Convexity.StdSimplex ℝ (Fin m) | IsMixedNashEquilibrium u σ}.Finite :=
  ⟨2, 2, 0, inferInstance, inferInstance, not_finite_isMixedNashEquilibrium_zero_fin_two⟩

end SeparationWitnesses

end GameTheory

end
