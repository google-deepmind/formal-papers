module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Real
import PaperLib.Combinatorics.OrderedGraph.Basic

/-!
# The Hunter–Worsley Tree and Forest Inverse Bonferroni Inequality

This module develops the Hunter–Worsley upper bound for the measure of a finite union of
null-measurable sets, parametrized by any finite acyclic simple graph (forest or tree) on the index
set, together with its star-tree refinement retaining the multi-coverage residual set, its
path-graph consecutive-pair specialization on `SimpleGraph.pathGraph (r + 1)`, and non-vacuity and
sharpness witnesses, proved under standard Lean axioms.

## Main definitions

* `PaperLib.MeasureTheory.edgeInter`: intersection of an indexed family of sets along an unordered
  pair `e : Sym2 V`.
* `PaperLib.MeasureTheory.multiResidual`: off-center multi-coverage residual set relative to a
  chosen vertex `j : V`.

## Main results

* `PaperLib.SimpleGraph.card_induced_edgeFinset_add_one_le_of_isAcyclic`: induced-edge bound
  `#E(T[S]) + 1 ≤ #S` for every nonempty vertex finset `S` of a finite forest `T`.
* `PaperLib.MeasureTheory.indicator_iUnion_add_sum_edgeInter_le`,
  `PaperLib.MeasureTheory.indicator_star_residual_le`: pointwise `ℝ≥0∞`-valued indicator
  inequalities for forests and star trees with multi-coverage residual.
* `PaperLib.MeasureTheory.measure_iUnion_add_sum_edgeInter_le`,
  `PaperLib.MeasureTheory.measure_iUnion_add_sum_edgeInter_le_of_isTree`,
  `PaperLib.MeasureTheory.measureReal_iUnion_le_sum_sub_edgeInter`,
  `PaperLib.MeasureTheory.measureReal_iUnion_le_sum_sub_edgeInter_of_isTree`: the Hunter–Worsley
  tree/forest inverse Bonferroni inequality in `ℝ≥0∞` (for arbitrary measures `μ`) and in
  `Measure.real` (for finite measures).
* `PaperLib.MeasureTheory.measure_iUnion_add_sum_inter_add_multiResidual_le`,
  `PaperLib.MeasureTheory.measureReal_iUnion_le_sum_sub_inter_sub_multiResidual`: star-tree
  refinement retaining the measure of the off-center multi-coverage residual set.
* `PaperLib.MeasureTheory.measure_iUnion_add_sum_consecutive_inter_le`,
  `PaperLib.MeasureTheory.measureReal_iUnion_le_sum_sub_consecutive_inter`: specialization to
  `SimpleGraph.pathGraph (r + 1)` giving consecutive-pair Hunter–Worsley bounds.
* `PaperLib.MeasureTheory.exists_hunterWorsley_strictly_sharper_than_union_bound`,
  `PaperLib.MeasureTheory.exists_hunterWorsley_counterexample_of_cycle`: non-vacuity witness
  showing strict improvement over the union bound on `SimpleGraph.pathGraph 3`, and sharpness
  counterexample on `⊤ : SimpleGraph (Fin 3)` showing that acyclicity cannot be dropped.

## References

* David Hunter, "An upper bound for the probability of a union", *Journal of Applied Probability*
  13 (1976), no. 3, 597–603, doi:10.1017/s0021900200104164.
* Keith J. Worsley, "An Improved Bonferroni Inequality and Applications", *Biometrika* 69 (1982),
  no. 2, 297–302, doi:10.1093/biomet/69.2.297.
* Patrick Billingsley, *Convergence of Probability Measures*, 2nd ed., John Wiley & Sons, 1999,
  ISBN 0-471-19745-9, doi:10.1002/9780470316962.
* Oleg Pikhurko, Oleg Verbitsky, Maksim Zhukovskii, *New Bounds for the Optimal Density of
  Covering Single-Insertion Codes via the Turán Density*, arXiv:2409.06425 (2024) (source
  licensed under CC BY 4.0).

## Tags

Hunter–Worsley inequality, Bonferroni inequality, acyclic graph, forest, null-measurable set
-/

public section

open Finset
open scoped ENNReal

namespace PaperLib.SimpleGraph

section InducedEdges

variable {V : Type*}

/-- In a finite acyclic simple graph `T`, every nonempty finset `S` of vertices induces at most
`#S - 1` edges, expressed without natural-number subtraction as `#E(T[S]) + 1 ≤ #S`. -/
theorem card_induced_edgeFinset_add_one_le_of_isAcyclic
    [Fintype V] [DecidableEq V] {T : SimpleGraph V} [Fintype T.edgeSet]
    (hT : T.IsAcyclic) {S : Finset V} (hS : S.Nonempty) :
    #(T.edgeFinset.filter fun e ↦ ∀ v ∈ e, v ∈ S) + 1 ≤ #S := by
  classical
  have : Nonempty {v : V // v ∈ (S : Set V)} :=
    let ⟨v, hv⟩ := hS
    ⟨⟨v, hv⟩⟩
  have hIndAcyc : (T.induce (S : Set V)).IsAcyclic := hT.induce (S : Set V)
  have hncard := hIndAcyc.ncard_edgeSet_add_one_le_card
  have hmap :
      (T.induce (S : Set V)).edgeFinset.map
          (Function.Embedding.subtype (· ∈ (S : Set V))).sym2Map =
        T.edgeFinset.filter fun e ↦ ∀ v ∈ e, v ∈ S := by
    have hsub := T.map_edgeFinset_induce (s := (S : Set V))
    convert hsub.trans ?_
    ext e
    simp only [Finset.mem_inter, SimpleGraph.mem_edgeFinset, Finset.mem_sym2_iff,
      Set.mem_toFinset, Finset.mem_coe, Finset.mem_filter]
  have hcard_eq :
      #(T.edgeFinset.filter fun e ↦ ∀ v ∈ e, v ∈ S) = (T.induce (S : Set V)).edgeSet.ncard := by
    rw [← hmap, Finset.card_map, ← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  have hS_eq : #S = Nat.card {v : V // v ∈ (S : Set V)} := by
    rw [Nat.card_coe_set_eq, Set.ncard_coe_finset]
  rw [hcard_eq, hS_eq]
  exact hncard

end InducedEdges

end PaperLib.SimpleGraph

open MeasureTheory

namespace PaperLib.MeasureTheory

/-! ### Edge intersections -/

section EdgeInter

variable {V Ω : Type*}

/-- The intersection of a `V`-indexed family of sets `C` over the endpoints of an unordered pair
`e : Sym2 V`. -/
@[expose] def edgeInter (C : V → Set Ω) (e : Sym2 V) : Set Ω :=
  ⋂ i ∈ e, C i

/-- Definitional unfolding of `PaperLib.MeasureTheory.edgeInter`. -/
lemma edgeInter_def (C : V → Set Ω) (e : Sym2 V) :
    edgeInter C e = ⋂ i ∈ e, C i := rfl

@[simp, grind =]
lemma edgeInter_mk (C : V → Set Ω) (u v : V) :
    edgeInter C s(u, v) = C u ∩ C v := by
  ext ω
  simp only [edgeInter, Set.mem_iInter, Sym2.mem_iff, Set.mem_inter_iff]
  exact ⟨fun h ↦ ⟨h u (Or.inl rfl), h v (Or.inr rfl)⟩,
    fun ⟨hu, hv⟩ i hi ↦ hi.elim (fun h ↦ h ▸ hu) (fun h ↦ h ▸ hv)⟩

lemma mem_edgeInter_iff {C : V → Set Ω} {e : Sym2 V} {ω : Ω} :
    ω ∈ edgeInter C e ↔ ∀ i ∈ e, ω ∈ C i := by
  simp only [edgeInter, Set.mem_iInter]

/-- If every set `C i` is measurable, then `edgeInter C e` is measurable for every unordered pair
`e : Sym2 V`. -/
@[measurability]
lemma measurableSet_edgeInter [MeasurableSpace Ω] {C : V → Set Ω}
    (hC : ∀ i, MeasurableSet (C i)) (e : Sym2 V) :
    MeasurableSet (edgeInter C e) := by
  induction e using Sym2.ind with
  | _ u v =>
    rw [edgeInter_mk]
    exact (hC u).inter (hC v)

/-- If every set `C i` is null-measurable with respect to `μ`, then `edgeInter C e` is
null-measurable with respect to `μ` for every unordered pair `e : Sym2 V`. -/
@[measurability]
lemma nullMeasurableSet_edgeInter [MeasurableSpace Ω] {μ : Measure Ω} {C : V → Set Ω}
    (hC : ∀ i, NullMeasurableSet (C i) μ) (e : Sym2 V) :
    NullMeasurableSet (edgeInter C e) μ := by
  induction e using Sym2.ind with
  | _ u v =>
    rw [edgeInter_mk]
    exact (hC u).inter (hC v)

end EdgeInter

/-! ### Pointwise forest indicator inequality -/

section AcyclicIndicators

variable {V : Type*}

/-- Pointwise `ℝ≥0∞`-valued indicator inequality underlying the Hunter–Worsley bound: for any
finite acyclic simple graph `T` on `V`, any family of sets `C : V → Set Ω`, and any point `ω : Ω`,
the indicator of the union plus the sum of the edge-intersection indicators is at most the sum of
the vertex indicators. -/
theorem indicator_iUnion_add_sum_edgeInter_le
    {Ω : Type*} [Fintype V] {T : SimpleGraph V} [Fintype T.edgeSet]
    (hT : T.IsAcyclic) (C : V → Set Ω) (ω : Ω) :
    Set.indicator (⋃ i, C i) (1 : Ω → ℝ≥0∞) ω +
        ∑ e ∈ T.edgeFinset, Set.indicator (edgeInter C e) (1 : Ω → ℝ≥0∞) ω ≤
      ∑ i : V, Set.indicator (C i) (1 : Ω → ℝ≥0∞) ω := by
  classical
  let S : Finset V := Finset.univ.filter fun i : V ↦ ω ∈ C i
  have hsumV : ∑ i : V, Set.indicator (C i) (1 : Ω → ℝ≥0∞) ω = (#S : ℝ≥0∞) := by
    simp only [S, Set.indicator_apply, Pi.one_apply, Finset.sum_boole]
  have hsumE :
      ∑ e ∈ T.edgeFinset, Set.indicator (edgeInter C e) (1 : Ω → ℝ≥0∞) ω =
        (#(T.edgeFinset.filter fun e ↦ ∀ v ∈ e, v ∈ S) : ℝ≥0∞) := by
    have hcongr :
        ∑ e ∈ T.edgeFinset, Set.indicator (edgeInter C e) (1 : Ω → ℝ≥0∞) ω =
          ∑ e ∈ T.edgeFinset, if (∀ v ∈ e, v ∈ S) then (1 : ℝ≥0∞) else 0 := by
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      simp only [Set.indicator_apply, Pi.one_apply, mem_edgeInter_iff, S, Finset.mem_filter,
        Finset.mem_univ, true_and]
    rw [hcongr, Finset.sum_boole]
  rw [hsumV, hsumE]
  by_cases hS : S.Nonempty
  · have hmem : ω ∈ ⋃ i, C i := by
      rcases hS with ⟨i, hi⟩
      exact Set.mem_iUnion.mpr ⟨i, (Finset.mem_filter.mp hi).2⟩
    rw [Set.indicator_of_mem hmem, Pi.one_apply, add_comm]
    have hcard := PaperLib.SimpleGraph.card_induced_edgeFinset_add_one_le_of_isAcyclic hT hS
    exact_mod_cast hcard
  · have hS_empty : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
    have hnotmem : ω ∉ ⋃ i, C i := by
      intro hmem
      rcases Set.mem_iUnion.mp hmem with ⟨i, hi⟩
      have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
      rw [hS_empty] at hiS
      exact Finset.notMem_empty i hiS
    have hfilt_empty : (T.edgeFinset.filter fun e ↦ ∀ v ∈ e, v ∈ S) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro e he hforall
      induction e using Sym2.ind with
      | _ u v =>
        have hu : u ∈ S := hforall u (Sym2.mem_mk_left u v)
        rw [hS_empty] at hu
        exact Finset.notMem_empty u hu
    rw [Set.indicator_of_notMem hnotmem, hfilt_empty, hS_empty]
    simp

end AcyclicIndicators

/-! ### Hunter–Worsley tree and forest inverse Bonferroni inequalities -/

section HunterWorsley

variable {V Ω : Type*} [MeasurableSpace Ω]

private lemma aemeasurable_indicator_one_of_nullMeasurableSet {μ : Measure Ω} {s : Set Ω}
    (hs : NullMeasurableSet s μ) :
    AEMeasurable (Set.indicator s (1 : Ω → ℝ≥0∞)) μ :=
  (aemeasurable_indicator_const_iff (1 : ℝ≥0∞)).mpr hs

private lemma lintegral_sum_indicator_one {ι : Type*} (s : Finset ι) {μ : Measure Ω}
    {A : ι → Set Ω} (hA : ∀ i ∈ s, NullMeasurableSet (A i) μ) :
    ∫⁻ ω, ∑ i ∈ s, Set.indicator (A i) (1 : Ω → ℝ≥0∞) ω ∂μ = ∑ i ∈ s, μ (A i) := by
  rw [lintegral_finsetSum' s fun i hi ↦ aemeasurable_indicator_one_of_nullMeasurableSet (hA i hi)]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  exact lintegral_indicator_one₀ (hA i hi)

/-- **Hunter–Worsley forest inverse Bonferroni inequality (`ℝ≥0∞` form).**
For any measure `μ` (without finiteness hypotheses), any finite acyclic simple graph `T` on `V`,
and any family `C : V → Set Ω` of `μ`-null-measurable sets,
`μ (⋃ i, C i) + ∑ e ∈ T.edgeFinset, μ (edgeInter C e) ≤ ∑ i, μ (C i)`. -/
theorem measure_iUnion_add_sum_edgeInter_le
    [Fintype V] {T : SimpleGraph V} [Fintype T.edgeSet] (hT : T.IsAcyclic)
    (μ : Measure Ω) {C : V → Set Ω} (hC : ∀ i, NullMeasurableSet (C i) μ) :
    μ (⋃ i, C i) + ∑ e ∈ T.edgeFinset, μ (edgeInter C e) ≤ ∑ i : V, μ (C i) := by
  have hU : NullMeasurableSet (⋃ i, C i) μ := NullMeasurableSet.iUnion hC
  have hE : ∀ e ∈ T.edgeFinset, NullMeasurableSet (edgeInter C e) μ :=
    fun e _ ↦ nullMeasurableSet_edgeInter hC e
  have hL :
      ∫⁻ ω, (Set.indicator (⋃ i, C i) (1 : Ω → ℝ≥0∞) ω +
          ∑ e ∈ T.edgeFinset, Set.indicator (edgeInter C e) (1 : Ω → ℝ≥0∞) ω) ∂μ =
        μ (⋃ i, C i) + ∑ e ∈ T.edgeFinset, μ (edgeInter C e) := by
    rw [lintegral_add_left' (aemeasurable_indicator_one_of_nullMeasurableSet hU),
      lintegral_indicator_one₀ hU, lintegral_sum_indicator_one T.edgeFinset hE]
  have hR :
      ∫⁻ ω, ∑ i : V, Set.indicator (C i) (1 : Ω → ℝ≥0∞) ω ∂μ = ∑ i : V, μ (C i) :=
    lintegral_sum_indicator_one Finset.univ fun i _ ↦ hC i
  rw [← hL, ← hR]
  exact lintegral_mono (indicator_iUnion_add_sum_edgeInter_le hT C)

/-- **Hunter–Worsley tree inverse Bonferroni inequality (`ℝ≥0∞` form).**
Specialization of `PaperLib.MeasureTheory.measure_iUnion_add_sum_edgeInter_le` to a spanning
tree `T`. -/
theorem measure_iUnion_add_sum_edgeInter_le_of_isTree
    [Fintype V] {T : SimpleGraph V} [Fintype T.edgeSet] (hT : T.IsTree)
    (μ : Measure Ω) {C : V → Set Ω} (hC : ∀ i, NullMeasurableSet (C i) μ) :
    μ (⋃ i, C i) + ∑ e ∈ T.edgeFinset, μ (edgeInter C e) ≤ ∑ i : V, μ (C i) :=
  measure_iUnion_add_sum_edgeInter_le hT.isAcyclic μ hC

/-- **Hunter–Worsley forest inverse Bonferroni inequality (`Measure.real` subtraction form).**
For any finite measure `μ`, any finite acyclic simple graph `T` on `V`, and any family
`C : V → Set Ω` of `μ`-null-measurable sets,
`μ.real (⋃ i, C i) ≤ ∑ i, μ.real (C i) - ∑ e ∈ T.edgeFinset, μ.real (edgeInter C e)`. -/
theorem measureReal_iUnion_le_sum_sub_edgeInter
    [Fintype V] {T : SimpleGraph V} [Fintype T.edgeSet] (hT : T.IsAcyclic)
    (μ : Measure Ω) [IsFiniteMeasure μ] {C : V → Set Ω} (hC : ∀ i, NullMeasurableSet (C i) μ) :
    μ.real (⋃ i, C i) ≤ ∑ i : V, μ.real (C i) - ∑ e ∈ T.edgeFinset, μ.real (edgeInter C e) := by
  have h := measure_iUnion_add_sum_edgeInter_le hT μ hC
  have hR_ne : ∑ i : V, μ (C i) ≠ ∞ :=
    ENNReal.sum_ne_top.mpr fun i _ ↦ measure_ne_top μ (C i)
  have hE_ne : ∑ e ∈ T.edgeFinset, μ (edgeInter C e) ≠ ∞ :=
    ENNReal.sum_ne_top.mpr fun e _ ↦ measure_ne_top μ (edgeInter C e)
  have htoReal := ENNReal.toReal_mono hR_ne h
  rw [ENNReal.toReal_add (measure_ne_top μ _) hE_ne,
    ENNReal.toReal_sum fun e _ ↦ measure_ne_top μ (edgeInter C e),
    ENNReal.toReal_sum fun i _ ↦ measure_ne_top μ (C i)] at htoReal
  simp only [← measureReal_def] at htoReal
  linarith

/-- **Hunter–Worsley tree inverse Bonferroni inequality (`Measure.real` subtraction form).**
Specialization of `PaperLib.MeasureTheory.measureReal_iUnion_le_sum_sub_edgeInter` to a spanning
tree `T`. -/
theorem measureReal_iUnion_le_sum_sub_edgeInter_of_isTree
    [Fintype V] {T : SimpleGraph V} [Fintype T.edgeSet] (hT : T.IsTree)
    (μ : Measure Ω) [IsFiniteMeasure μ] {C : V → Set Ω} (hC : ∀ i, NullMeasurableSet (C i) μ) :
    μ.real (⋃ i, C i) ≤ ∑ i : V, μ.real (C i) - ∑ e ∈ T.edgeFinset, μ.real (edgeInter C e) :=
  measureReal_iUnion_le_sum_sub_edgeInter hT.isAcyclic μ hC

end HunterWorsley

/-! ### Star-tree refinement with multi-coverage residual -/

section StarRefinement

variable {V Ω : Type*}

/-- The off-center multi-coverage residual set relative to a center index `j : V`: points outside
`C j` that belong to at least two distinct sets `C i₁` and `C i₂`. -/
@[expose] def multiResidual (C : V → Set Ω) (j : V) : Set Ω :=
  {ω | ω ∉ C j ∧ ∃ i₁ i₂ : V, i₁ ≠ i₂ ∧ ω ∈ C i₁ ∧ ω ∈ C i₂}

/-- Definitional unfolding of `PaperLib.MeasureTheory.multiResidual`. -/
lemma multiResidual_def (C : V → Set Ω) (j : V) :
    multiResidual C j = {ω | ω ∉ C j ∧ ∃ i₁ i₂ : V, i₁ ≠ i₂ ∧ ω ∈ C i₁ ∧ ω ∈ C i₂} := rfl

lemma mem_multiResidual_iff {C : V → Set Ω} {j : V} {ω : Ω} :
    ω ∈ multiResidual C j ↔ ω ∉ C j ∧ ∃ i₁ i₂ : V, i₁ ≠ i₂ ∧ ω ∈ C i₁ ∧ ω ∈ C i₂ := Iff.rfl

/-- Cardinality characterization of `PaperLib.MeasureTheory.multiResidual` for a finite index
type `V`: `ω ∈ multiResidual C j` if and only if `ω ∉ C j` and `ω` lies in at least `2` sets of
`C`. -/
lemma mem_multiResidual_iff_two_le_card [Fintype V] {C : V → Set Ω} {j : V} {ω : Ω}
    [DecidablePred fun i : V ↦ ω ∈ C i] :
    ω ∈ multiResidual C j ↔ ω ∉ C j ∧ 2 ≤ #(Finset.univ.filter fun i : V ↦ ω ∈ C i) := by
  rw [mem_multiResidual_iff, Nat.succ_le_iff, Finset.one_lt_card_iff]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hnot, i₁, i₂, hne, h1, h2⟩
    exact ⟨hnot, i₁, i₂, h1, h2, hne⟩
  · rintro ⟨hnot, i₁, i₂, h1, h2, hne⟩
    exact ⟨hnot, i₁, i₂, hne, h1, h2⟩

private lemma multiResidual_eq_compl_inter_iUnion (C : V → Set Ω) (j : V) :
    multiResidual C j = (C j)ᶜ ∩ ⋃ (i₁ : V) (i₂ : V) (_ : i₁ ≠ i₂), (C i₁ ∩ C i₂) := by
  ext ω
  simp only [mem_multiResidual_iff, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_iUnion,
    exists_prop]

/-- For a countable index type `V`, if every `C i` is measurable then `multiResidual C j` is
measurable. -/
@[measurability]
lemma measurableSet_multiResidual [Countable V] [MeasurableSpace Ω] {C : V → Set Ω}
    (hC : ∀ i, MeasurableSet (C i)) (j : V) :
    MeasurableSet (multiResidual C j) := by
  rw [multiResidual_eq_compl_inter_iUnion]
  exact (hC j).compl.inter <|
    MeasurableSet.iUnion fun i₁ ↦ MeasurableSet.iUnion fun i₂ ↦
      MeasurableSet.iUnion fun _ ↦ (hC i₁).inter (hC i₂)

/-- For a countable index type `V`, if every `C i` is `μ`-null-measurable then `multiResidual C j`
is `μ`-null-measurable. -/
@[measurability]
lemma nullMeasurableSet_multiResidual [Countable V] [MeasurableSpace Ω] {μ : Measure Ω}
    {C : V → Set Ω} (hC : ∀ i, NullMeasurableSet (C i) μ) (j : V) :
    NullMeasurableSet (multiResidual C j) μ := by
  rw [multiResidual_eq_compl_inter_iUnion]
  exact (hC j).compl.inter <|
    NullMeasurableSet.iUnion fun i₁ ↦ NullMeasurableSet.iUnion fun i₂ ↦
      NullMeasurableSet.iUnion fun _ ↦ (hC i₁).inter (hC i₂)

/-- Pointwise `ℝ≥0∞`-valued indicator inequality underlying the star-tree refinement of the
Hunter–Worsley bound: for any finite index type `V` with chosen center `j : V`, any family of sets
`C : V → Set Ω`, and any point `ω : Ω`, the indicator of the union plus the sum of the
center-intersection indicators plus the indicator of `multiResidual C j` is at most the sum of the
vertex indicators. -/
theorem indicator_star_residual_le [Fintype V] [DecidableEq V]
    (C : V → Set Ω) (j : V) (ω : Ω) :
    Set.indicator (⋃ i, C i) (1 : Ω → ℝ≥0∞) ω +
        ∑ i ∈ Finset.univ.erase j, Set.indicator (C j ∩ C i) (1 : Ω → ℝ≥0∞) ω +
        Set.indicator (multiResidual C j) (1 : Ω → ℝ≥0∞) ω ≤
      ∑ i : V, Set.indicator (C i) (1 : Ω → ℝ≥0∞) ω := by
  classical
  by_cases hj : ω ∈ C j
  · have hmemU : ω ∈ ⋃ i, C i := Set.mem_iUnion.mpr ⟨j, hj⟩
    have hnotR : ω ∉ multiResidual C j := fun h ↦ h.1 hj
    rw [Set.indicator_of_mem hmemU, Set.indicator_of_notMem hnotR, Pi.one_apply, add_zero]
    rw [← Finset.add_sum_erase Finset.univ (fun i ↦ Set.indicator (C i) (1 : Ω → ℝ≥0∞) ω)
      (Finset.mem_univ j), Set.indicator_of_mem hj, Pi.one_apply]
    gcongr with i _
    exact Set.inter_subset_right
  · have hsum_zero :
        ∑ i ∈ Finset.univ.erase j, Set.indicator (C j ∩ C i) (1 : Ω → ℝ≥0∞) ω = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      exact Set.indicator_of_notMem (fun h : ω ∈ C j ∩ C i ↦ hj h.1) _
    rw [hsum_zero, add_zero]
    let S : Finset V := Finset.univ.filter fun i : V ↦ ω ∈ C i
    have hsumV : ∑ i : V, Set.indicator (C i) (1 : Ω → ℝ≥0∞) ω = (#S : ℝ≥0∞) := by
      simp only [S, Set.indicator_apply, Pi.one_apply, Finset.sum_boole]
    rw [hsumV]
    by_cases hR : ω ∈ multiResidual C j
    · have hmemU : ω ∈ ⋃ i, C i := by
        rcases hR.2 with ⟨i₁, _, _, h1, _⟩
        exact Set.mem_iUnion.mpr ⟨i₁, h1⟩
      have hcard : 2 ≤ #S := (mem_multiResidual_iff_two_le_card.mp hR).2
      rw [Set.indicator_of_mem hmemU, Set.indicator_of_mem hR, Pi.one_apply]
      exact_mod_cast hcard
    · rw [Set.indicator_of_notMem hR, add_zero]
      by_cases hU : ω ∈ ⋃ i, C i
      · rcases Set.mem_iUnion.mp hU with ⟨i, hi⟩
        have hpos : 1 ≤ #S := Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
        rw [Set.indicator_of_mem hU, Pi.one_apply]
        exact_mod_cast hpos
      · rw [Set.indicator_of_notMem hU]
        exact bot_le

/-- **Star-tree refinement of the Hunter–Worsley inequality (`ℝ≥0∞` form).**
For any measure `μ`, any finite index type `V` with chosen center `j : V`, and any family
`C : V → Set Ω` of `μ`-null-measurable sets,
`μ (⋃ i, C i) + ∑ i ∈ Finset.univ.erase j, μ (C j ∩ C i) + μ (multiResidual C j) ≤ ∑ i, μ (C i)`.
-/
theorem measure_iUnion_add_sum_inter_add_multiResidual_le
    [Fintype V] [DecidableEq V] [MeasurableSpace Ω] (μ : Measure Ω)
    {C : V → Set Ω} (hC : ∀ i, NullMeasurableSet (C i) μ) (j : V) :
    μ (⋃ i, C i) + ∑ i ∈ Finset.univ.erase j, μ (C j ∩ C i) + μ (multiResidual C j) ≤
      ∑ i : V, μ (C i) := by
  have hU : NullMeasurableSet (⋃ i, C i) μ := NullMeasurableSet.iUnion hC
  have hInter : ∀ i ∈ Finset.univ.erase j, NullMeasurableSet (C j ∩ C i) μ :=
    fun i _ ↦ (hC j).inter (hC i)
  have hRes : NullMeasurableSet (multiResidual C j) μ := nullMeasurableSet_multiResidual hC j
  have hL :
      ∫⁻ ω, (Set.indicator (⋃ i, C i) (1 : Ω → ℝ≥0∞) ω +
          ∑ i ∈ Finset.univ.erase j, Set.indicator (C j ∩ C i) (1 : Ω → ℝ≥0∞) ω +
          Set.indicator (multiResidual C j) (1 : Ω → ℝ≥0∞) ω) ∂μ =
        μ (⋃ i, C i) + ∑ i ∈ Finset.univ.erase j, μ (C j ∩ C i) + μ (multiResidual C j) := by
    rw [lintegral_add_right' _ (aemeasurable_indicator_one_of_nullMeasurableSet hRes),
      lintegral_add_left' (aemeasurable_indicator_one_of_nullMeasurableSet hU),
      lintegral_indicator_one₀ hU, lintegral_indicator_one₀ hRes,
      lintegral_sum_indicator_one (Finset.univ.erase j) hInter]
  have hR :
      ∫⁻ ω, ∑ i : V, Set.indicator (C i) (1 : Ω → ℝ≥0∞) ω ∂μ = ∑ i : V, μ (C i) :=
    lintegral_sum_indicator_one Finset.univ fun i _ ↦ hC i
  rw [← hL, ← hR]
  exact lintegral_mono (indicator_star_residual_le C j)

/-- **Star-tree refinement of the Hunter–Worsley inequality (`Measure.real` subtraction form).**
For any finite measure `μ`, any finite index type `V` with chosen center `j : V`, and any family
`C : V → Set Ω` of `μ`-null-measurable sets,
`μ.real (⋃ i, C i) ≤ ∑ i, μ.real (C i) - ∑ i ∈ univ.erase j, μ.real (C j ∩ C i)`
`- μ.real (multiResidual C j)`. -/
theorem measureReal_iUnion_le_sum_sub_inter_sub_multiResidual
    [Fintype V] [DecidableEq V] [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {C : V → Set Ω} (hC : ∀ i, NullMeasurableSet (C i) μ) (j : V) :
    μ.real (⋃ i, C i) ≤
      ∑ i : V, μ.real (C i) - ∑ i ∈ Finset.univ.erase j, μ.real (C j ∩ C i) -
        μ.real (multiResidual C j) := by
  have h := measure_iUnion_add_sum_inter_add_multiResidual_le μ hC j
  have hR_ne : ∑ i : V, μ (C i) ≠ ∞ :=
    ENNReal.sum_ne_top.mpr fun i _ ↦ measure_ne_top μ (C i)
  have hInter_ne : ∑ i ∈ Finset.univ.erase j, μ (C j ∩ C i) ≠ ∞ :=
    ENNReal.sum_ne_top.mpr fun i _ ↦ measure_ne_top μ (C j ∩ C i)
  have hUInter_ne : μ (⋃ i, C i) + ∑ i ∈ Finset.univ.erase j, μ (C j ∩ C i) ≠ ∞ :=
    ENNReal.add_ne_top.mpr ⟨measure_ne_top μ _, hInter_ne⟩
  have htoReal := ENNReal.toReal_mono hR_ne h
  rw [ENNReal.toReal_add hUInter_ne (measure_ne_top μ _),
    ENNReal.toReal_add (measure_ne_top μ _) hInter_ne,
    ENNReal.toReal_sum fun i _ ↦ measure_ne_top μ (C j ∩ C i),
    ENNReal.toReal_sum fun i _ ↦ measure_ne_top μ (C i)] at htoReal
  simp only [← measureReal_def] at htoReal
  linarith

end StarRefinement

/-! ### Path-graph specialization on `Fin (r + 1)` -/

section PathGraph

/-- **Consecutive-pair Hunter–Worsley inequality (`ℝ≥0∞` form).**
For any measure `μ` and any family `C : Fin (r + 1) → Set Ω` of `μ`-null-measurable sets,
`μ (⋃ i, C i) + ∑ i : Fin r, μ (C i.castSucc ∩ C i.succ) ≤ ∑ i, μ (C i)`. -/
theorem measure_iUnion_add_sum_consecutive_inter_le
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {r : ℕ}
    {C : Fin (r + 1) → Set Ω} (hC : ∀ i, NullMeasurableSet (C i) μ) :
    μ (⋃ i : Fin (r + 1), C i) + ∑ i : Fin r, μ (C i.castSucc ∩ C i.succ) ≤
      ∑ i : Fin (r + 1), μ (C i) := by
  have h := measure_iUnion_add_sum_edgeInter_le (SimpleGraph.isAcyclic_pathGraph (r + 1)) μ hC
  rw [SimpleGraph.edgeFinset_pathGraph (r + 1), Finset.sum_map] at h
  simp only [SimpleGraph.pathGraphEdgeEmb_apply, edgeInter_mk] at h
  exact h

/-- **Consecutive-pair Hunter–Worsley inequality (`Measure.real` subtraction form).**
For any finite measure `μ` and any family `C : Fin (r + 1) → Set Ω` of `μ`-null-measurable sets,
`μ.real (⋃ i, C i) ≤ ∑ i, μ.real (C i) - ∑ i : Fin r, μ.real (C i.castSucc ∩ C i.succ)`. -/
theorem measureReal_iUnion_le_sum_sub_consecutive_inter
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] {r : ℕ}
    {C : Fin (r + 1) → Set Ω} (hC : ∀ i, NullMeasurableSet (C i) μ) :
    μ.real (⋃ i : Fin (r + 1), C i) ≤
      ∑ i : Fin (r + 1), μ.real (C i) - ∑ i : Fin r, μ.real (C i.castSucc ∩ C i.succ) := by
  have h := measureReal_iUnion_le_sum_sub_edgeInter (SimpleGraph.isAcyclic_pathGraph (r + 1)) μ hC
  rw [SimpleGraph.edgeFinset_pathGraph (r + 1), Finset.sum_map] at h
  simp only [SimpleGraph.pathGraphEdgeEmb_apply, edgeInter_mk] at h
  exact h

end PathGraph

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Non-vacuity witness on `Fin 3`: there exist a probability space `(Ω, μ)`, a finite spanning
tree `T` on `Fin 3`, and measurable sets `C : Fin 3 → Set Ω` such that the Hunter–Worsley upper
bound holds and is strictly sharper than the union bound `∑ i, μ.real (C i)`. -/
theorem exists_hunterWorsley_strictly_sharper_than_union_bound :
    ∃ (μ : Measure Unit) (_ : IsProbabilityMeasure μ)
      (T : SimpleGraph (Fin 3)) (_ : DecidableRel T.Adj) (C : Fin 3 → Set Unit),
      T.IsTree ∧ (∀ i, MeasurableSet (C i)) ∧
        μ.real (⋃ i : Fin 3, C i) ≤
          ∑ i : Fin 3, μ.real (C i) - ∑ e ∈ T.edgeFinset, μ.real (edgeInter C e) ∧
        ∑ i : Fin 3, μ.real (C i) - ∑ e ∈ T.edgeFinset, μ.real (edgeInter C e) <
          ∑ i : Fin 3, μ.real (C i) := by
  refine ⟨Measure.dirac (), inferInstance, SimpleGraph.pathGraph 3, inferInstance,
    fun _ ↦ Set.univ, SimpleGraph.isTree_pathGraph.mpr (by decide), fun _ ↦ MeasurableSet.univ,
    ?_, ?_⟩
  · exact measureReal_iUnion_le_sum_sub_edgeInter_of_isTree
      (SimpleGraph.isTree_pathGraph.mpr (by decide))
      (Measure.dirac ()) fun _ ↦ MeasurableSet.univ.nullMeasurableSet
  · rw [SimpleGraph.edgeFinset_pathGraph 3, Finset.sum_map]
    simp only [SimpleGraph.pathGraphEdgeEmb_apply, edgeInter_mk, Set.inter_self,
      measureReal_def, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_of_mem (Set.mem_univ ()), Pi.one_apply, ENNReal.toReal_one,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    norm_num

/-- Sharpness counterexample showing acyclicity cannot be dropped: on `Fin 3` with the complete
graph `⊤` (a triangle, hence cyclic), the Dirac probability measure on `Unit`, and the constant
family `C _ = Set.univ`, the Hunter–Worsley right-hand side equals `0`, strictly below the union
measure `1`. -/
theorem exists_hunterWorsley_counterexample_of_cycle :
    ∃ (μ : Measure Unit) (_ : IsProbabilityMeasure μ) (C : Fin 3 → Set Unit),
      ¬ (⊤ : SimpleGraph (Fin 3)).IsAcyclic ∧ (∀ i, MeasurableSet (C i)) ∧
        ∑ i : Fin 3, μ.real (C i) -
            ∑ e ∈ (⊤ : SimpleGraph (Fin 3)).edgeFinset, μ.real (edgeInter C e) <
          μ.real (⋃ i : Fin 3, C i) := by
  refine ⟨Measure.dirac (), inferInstance, fun _ ↦ Set.univ, ?_, fun _ ↦ MeasurableSet.univ, ?_⟩
  · intro hAcyc
    have hcard := PaperLib.SimpleGraph.card_induced_edgeFinset_add_one_le_of_isAcyclic hAcyc
      (S := (Finset.univ : Finset (Fin 3))) Finset.univ_nonempty
    simp only [Finset.mem_univ, implies_true, Finset.filter_true,
      SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Finset.card_univ,
      Fintype.card_fin] at hcard
    norm_num at hcard
  · have hE : ∀ e ∈ (⊤ : SimpleGraph (Fin 3)).edgeFinset,
        (Measure.dirac ()).real (edgeInter (fun _ : Fin 3 ↦ (Set.univ : Set Unit)) e) = 1 := by
      intro e _
      induction e using Sym2.ind with
      | _ u v =>
        simp [edgeInter_mk, measureReal_def]
    have hSumE :
        ∑ e ∈ (⊤ : SimpleGraph (Fin 3)).edgeFinset,
            (Measure.dirac ()).real (edgeInter (fun _ : Fin 3 ↦ (Set.univ : Set Unit)) e) = 3 := by
      rw [Finset.sum_congr rfl hE, Finset.sum_const,
        SimpleGraph.card_edgeFinset_top_eq_card_choose_two]
      norm_num
    have hU : (⋃ _ : Fin 3, (Set.univ : Set Unit)) = Set.univ := by
      ext x
      simp
    rw [hSumE, hU]
    simp [measureReal_def]

end Witnesses

end PaperLib.MeasureTheory
