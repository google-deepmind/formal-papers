module

public import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Inhomogeneous
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

import PaperLib.Probability.Concentration.MultiplicativeChernoff
import TauCeti.Combinatorics.SimpleGraph.Measurable.Basic
import TauCeti.Combinatorics.SimpleGraph.Measurable.Realize

/-!
# Independence and Concentration in Inhomogeneous Random Graphs

This module develops mutual independence of observables supported on pairwise disjoint edge bundles
and multiplicative Chernoff concentration bounds for vertex degrees, maximum degrees, total edge
counts, pairwise common non-neighbour counts, and isolated-vertex disconnection events under the
inhomogeneous independent-edge random graph probability measure
`SimpleGraph.inhomogeneousRandomMeasure V p`.

1. **Edge indicators and disjoint edge-bundle independence**: `SimpleGraph.edgeMemIndicator`, its
   `[0, 1]` range and expectation `p e`, mutual independence
   `SimpleGraph.iIndepFun_edgeSet_inter_inhomogeneousRandomMeasure` of arbitrary observables reading
   pairwise disjoint non-diagonal edge bundles, and specializations to all off-diagonal edge
   indicators (`SimpleGraph.iIndepFun_edgeMemIndicator_inhomogeneousRandomMeasure`) and incident
   star indicators (`SimpleGraph.iIndepFun_incident_edgeMemIndicator_inhomogeneousRandomMeasure`).
2. **Degree, maximum-degree, and edge-count multiplicative Chernoff upper tails**: exact degree
   expectation `SimpleGraph.integral_ncard_neighborSet_inhomogeneousRandomMeasure`, single-vertex
   `δ ^ 2 / 3` and dominated `δ ^ 2 / 4` upper-tail Chernoff bounds, uniform union bounds over all
   vertices, and total edge-count upper-tail Chernoff bounds.
3. **Common non-neighbour counts and lower-tail Chernoff bounds**:
   `SimpleGraph.commonNonAdjIndicator` and `SimpleGraph.commonNonAdjCount`, disjoint cherry
   independence `SimpleGraph.iIndepFun_commonNonAdjIndicator_inhomogeneousRandomMeasure`, exact
   expectation and linear degree-sum lower bound, quadratic `δ ^ 2 / 2` and dominated `δ ^ 2 / 4`
   lower-tail Chernoff bounds, and global pair union bounds.
4. **Isolated vertices, disconnection lower bound, and three-vertex benchmark**: exact isolated
   vertex probability `SimpleGraph.inhomogeneousRandomMeasure_real_isIsolated`, disconnection lower
   bound `SimpleGraph.prod_one_sub_le_inhomogeneousRandomMeasure_real_not_connected`, and a concrete
   nontrivial inhomogeneous benchmark on `Fin 3`.

## Main declarations

- `SimpleGraph.edgeMemIndicator`, `SimpleGraph.edgeMemIndicator_def`,
  `SimpleGraph.edgeMemIndicator_of_mem`, `SimpleGraph.edgeMemIndicator_of_notMem`,
  `SimpleGraph.edgeMemIndicator_of_isDiag`, `SimpleGraph.edgeMemIndicator_mem_Icc`,
  `SimpleGraph.integral_edgeMemIndicator_inhomogeneousRandomMeasure`,
  `SimpleGraph.iIndepFun_edgeSet_inter_inhomogeneousRandomMeasure`,
  `SimpleGraph.iIndepFun_edgeMemIndicator_inhomogeneousRandomMeasure`,
  `SimpleGraph.iIndepFun_incident_edgeMemIndicator_inhomogeneousRandomMeasure`.
- `SimpleGraph.integral_ncard_neighborSet_inhomogeneousRandomMeasure`,
  `SimpleGraph.inhomogeneousRandomMeasure_real_ncard_neighborSet_ge_one_add_mul_le_exp`,
  `SimpleGraph.inhomogeneousRandomMeasure_real_ncard_neighborSet_ge_le_exp`,
  `SimpleGraph.inhomogeneousRandomMeasure_real_ncard_neighborSet_gt_le_exp`,
  `SimpleGraph.inhomogeneousRandomMeasure_real_exists_ncard_neighborSet_ge_le`,
  `SimpleGraph.inhomogeneousRandomMeasure_real_exists_ncard_neighborSet_gt_le`,
  `SimpleGraph.inhomogeneousRandomMeasure_real_ncard_edgeSet_ge_one_add_mul_le_exp`,
  `SimpleGraph.inhomogeneousRandomMeasure_real_ncard_edgeSet_ge_le_exp`,
  `SimpleGraph.inhomogeneousRandomMeasure_real_ncard_edgeSet_gt_le_exp`.
- `SimpleGraph.commonNonAdjIndicator`, `SimpleGraph.commonNonAdjIndicator_def`,
  `SimpleGraph.commonNonAdjIndicator_of_not_adj`, `SimpleGraph.commonNonAdjIndicator_of_adj_left`,
  `SimpleGraph.commonNonAdjIndicator_of_adj_right`, `SimpleGraph.commonNonAdjIndicator_eq_mul`,
  `SimpleGraph.commonNonAdjIndicator_mem_Icc`, `SimpleGraph.commonNonAdjCount`,
  `SimpleGraph.commonNonAdjCount_def`, `SimpleGraph.commonNonAdjCount_comm`,
  `SimpleGraph.commonNonAdjCount_pos_iff`,
  `SimpleGraph.iIndepFun_commonNonAdjIndicator_inhomogeneousRandomMeasure`,
  `SimpleGraph.integral_commonNonAdjIndicator_inhomogeneousRandomMeasure`,
  `SimpleGraph.integral_commonNonAdjCount_inhomogeneousRandomMeasure`,
  `SimpleGraph.sub_sum_le_integral_commonNonAdjCount_inhomogeneousRandomMeasure`,
  `SimpleGraph.inhomogeneousRandomMeasure_real_commonNonAdjCount_le_one_sub_mul_le_exp`,
  `SimpleGraph.inhomogeneousRandomMeasure_real_commonNonAdjCount_le_le_exp`,
  `SimpleGraph.inhomogeneousRandomMeasure_real_commonNonAdjCount_lt_le_exp`,
  `SimpleGraph.inhomogeneousRandomMeasure_real_exists_commonNonAdjCount_lt_le`.
- `SimpleGraph.inhomogeneousRandomMeasure_real_isIsolated`,
  `SimpleGraph.prod_one_sub_le_inhomogeneousRandomMeasure_real_not_connected`,
  `SimpleGraph.exists_nontrivial_inhomogeneousRandomMeasure_concentration_witness`.

## References

* Ghurumuruhan Ganesan, *Linear Eulerian Extensions of Inhomogenous Random Graphs*,
  arXiv:2305.07137 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

open MeasureTheory Measure ProbabilityTheory Real unitInterval
open scoped ENNReal Finset ProbabilityTheory

/-! ### 1. Edge indicators and disjoint edge-bundle independence -/

section EdgeBundleIndependence

/-- The `{0, 1}`-valued real indicator of membership `e ∈ G.edgeSet` for an unordered pair
`e : Sym2 V` and a simple graph `G : SimpleGraph V`. -/
noncomputable def edgeMemIndicator {V : Type*} (e : Sym2 V) (G : SimpleGraph V) : ℝ :=
  @ite _ (e ∈ G.edgeSet) (Classical.propDecidable _) 1 0

/-- Definitional `if`-formula for `SimpleGraph.edgeMemIndicator` under any `Decidable` instance. -/
theorem edgeMemIndicator_def {V : Type*} (e : Sym2 V) (G : SimpleGraph V)
    [Decidable (e ∈ G.edgeSet)] :
    edgeMemIndicator e G = if e ∈ G.edgeSet then 1 else 0 := by
  unfold edgeMemIndicator
  by_cases he : e ∈ G.edgeSet <;> simp [he]

@[simp, grind =]
theorem edgeMemIndicator_of_mem {V : Type*} {e : Sym2 V} {G : SimpleGraph V} (he : e ∈ G.edgeSet) :
    edgeMemIndicator e G = 1 := by
  unfold edgeMemIndicator
  simp [he]

@[simp, grind =]
theorem edgeMemIndicator_of_notMem {V : Type*} {e : Sym2 V} {G : SimpleGraph V}
    (he : e ∉ G.edgeSet) :
    edgeMemIndicator e G = 0 := by
  unfold edgeMemIndicator
  simp [he]

/-- Diagonal pairs never lie in `G.edgeSet`, so their `edgeMemIndicator` vanishes identically. -/
theorem edgeMemIndicator_of_isDiag {V : Type*} {e : Sym2 V} (he : e.IsDiag) (G : SimpleGraph V) :
    edgeMemIndicator e G = 0 :=
  edgeMemIndicator_of_notMem fun hmem ↦ G.not_isDiag_of_mem_edgeSet hmem he

/-- Every `edgeMemIndicator` value lies in `[0, 1]`. -/
theorem edgeMemIndicator_mem_Icc {V : Type*} (e : Sym2 V) (G : SimpleGraph V) :
    edgeMemIndicator e G ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases he : e ∈ G.edgeSet <;> simp [he]

/-- Under `inhomogeneousRandomMeasure V p`, the expectation of `edgeMemIndicator e` for a
non-diagonal pair `e : Sym2 V` equals `(p e : ℝ)`. -/
@[simp]
theorem integral_edgeMemIndicator_inhomogeneousRandomMeasure {V : Type*} [Fintype V]
    (p : Sym2 V → unitInterval) {e : Sym2 V} (he : ¬ e.IsDiag) :
    ∫ G, edgeMemIndicator e G ∂(inhomogeneousRandomMeasure V p) = (p e : ℝ) := by
  have hpt : edgeMemIndicator e =
      ({G : SimpleGraph V | e ∈ G.edgeSet}).indicator (1 : SimpleGraph V → ℝ) := by
    ext G
    by_cases hG : e ∈ G.edgeSet <;> simp [hG]
  rw [hpt, integral_indicator_one (Set.toFinite _).measurableSet,
    inhomogeneousRandomMeasure_real_edge_mem p he]

private def bundleCyl {V : Type*} [DecidableEq V] (T E : Finset (Sym2 V)) :
    Set (SimpleGraph V) :=
  {G : SimpleGraph V | (∀ e ∈ E, e ∈ G.edgeSet) ∧ (∀ e ∈ T \ E, e ∉ G.edgeSet)}

private lemma mem_bundleCyl_iff {V : Type*} [DecidableEq V] {T E : Finset (Sym2 V)}
    (hET : E ⊆ T) {G : SimpleGraph V} :
    G ∈ bundleCyl T E ↔ G.edgeSet ∩ (T : Set (Sym2 V)) = (E : Set (Sym2 V)) := by
  simp only [bundleCyl, Set.mem_ofPred_eq, Set.ext_iff, Set.mem_inter_iff, Finset.mem_coe,
    Finset.mem_sdiff]
  refine ⟨fun ⟨hin, hout⟩ e ↦ ⟨fun ⟨heG, heT⟩ ↦ by_contra fun heE ↦ hout e ⟨heT, heE⟩ heG,
      fun heE ↦ ⟨hin e heE, hET heE⟩⟩,
    fun h ↦ ⟨fun e heE ↦ ((h e).mpr heE).1,
      fun e ⟨heT, heE⟩ heG ↦ heE ((h e).mp ⟨heG, heT⟩)⟩⟩

private noncomputable def bundleWeight {V : Type*} (p : Sym2 V → unitInterval)
    [DecidableEq V] (T E : Finset (Sym2 V)) : ℝ≥0∞ :=
  ENNReal.ofReal ((∏ e ∈ E, (p e : ℝ)) * (∏ e ∈ T \ E, (1 - (p e : ℝ))))

private lemma measure_bundleCyl {V : Type*} [Fintype V] [DecidableEq V]
    (p : Sym2 V → unitInterval) {T E : Finset (Sym2 V)}
    (hT : ∀ e ∈ T, ¬ e.IsDiag) (hET : E ⊆ T) :
    inhomogeneousRandomMeasure V p (bundleCyl T E) = bundleWeight p T E :=
  inhomogeneousRandomMeasure_cylinder p (fun e he ↦ hT e (hET he))
    (fun e he ↦ hT e (Finset.mem_sdiff.mp he).1) disjoint_sdiff_self_right

private lemma preimage_edgeSet_inter_eq_biUnion {V : Type*} [DecidableEq V]
    (T : Finset (Sym2 V)) (Q : Set (Set (Sym2 V))) [DecidablePred (· ∈ Q)] :
    (fun G : SimpleGraph V ↦ G.edgeSet ∩ (T : Set (Sym2 V))) ⁻¹' Q =
      ⋃ E ∈ T.powerset.filter (fun E : Finset (Sym2 V) ↦ (E : Set (Sym2 V)) ∈ Q),
        bundleCyl T E := by
  ext G
  simp only [Set.mem_preimage, Set.mem_iUnion, Finset.mem_filter, Finset.mem_powerset]
  constructor
  · intro hG
    classical
    let E : Finset (Sym2 V) := T.filter (· ∈ G.edgeSet)
    have hET : E ⊆ T := Finset.filter_subset _ T
    have hcoe : (E : Set (Sym2 V)) = G.edgeSet ∩ (T : Set (Sym2 V)) := by
      ext e; simp [E, and_comm]
    exact ⟨E, ⟨hET, hcoe.symm ▸ hG⟩, (mem_bundleCyl_iff hET).mpr hcoe.symm⟩
  · rintro ⟨E, ⟨hET, hEQ⟩, hG⟩
    rwa [(mem_bundleCyl_iff hET).mp hG]

private lemma pairwiseDisjoint_bundleCyl {V : Type*} [DecidableEq V] (T : Finset (Sym2 V))
    (P : Finset (Finset (Sym2 V))) (hP : ∀ E ∈ P, E ⊆ T) :
    (P : Set (Finset (Sym2 V))).PairwiseDisjoint (bundleCyl (V := V) T) := by
  intro E₁ hE₁ E₂ hE₂ hne
  refine Set.disjoint_left.mpr fun G h₁ h₂ ↦ hne ?_
  rw [← Finset.coe_inj]
  exact ((mem_bundleCyl_iff (hP E₁ hE₁)).mp h₁).symm.trans ((mem_bundleCyl_iff (hP E₂ hE₂)).mp h₂)

private lemma measure_inter_eq_mul_of_disjoint_bundles {V : Type*} [Fintype V]
    (p : Sym2 V → unitInterval) {T₁ T₂ : Finset (Sym2 V)}
    (hT₁ : ∀ e ∈ T₁, ¬ e.IsDiag) (hT₂ : ∀ e ∈ T₂, ¬ e.IsDiag) (hdisj : Disjoint T₁ T₂)
    (Q₁ Q₂ : Set (Set (Sym2 V))) :
    inhomogeneousRandomMeasure V p
        (((fun G : SimpleGraph V ↦ G.edgeSet ∩ (T₁ : Set (Sym2 V))) ⁻¹' Q₁) ∩
          ((fun G : SimpleGraph V ↦ G.edgeSet ∩ (T₂ : Set (Sym2 V))) ⁻¹' Q₂)) =
      inhomogeneousRandomMeasure V p
        ((fun G : SimpleGraph V ↦ G.edgeSet ∩ (T₁ : Set (Sym2 V))) ⁻¹' Q₁) *
      inhomogeneousRandomMeasure V p
        ((fun G : SimpleGraph V ↦ G.edgeSet ∩ (T₂ : Set (Sym2 V))) ⁻¹' Q₂) := by
  classical
  set μ := inhomogeneousRandomMeasure V p
  let P₁ := T₁.powerset.filter (fun E : Finset (Sym2 V) ↦ (E : Set (Sym2 V)) ∈ Q₁)
  let P₂ := T₂.powerset.filter (fun E : Finset (Sym2 V) ↦ (E : Set (Sym2 V)) ∈ Q₂)
  have hP₁ : ∀ E ∈ P₁, E ⊆ T₁ := fun _ hE ↦ Finset.mem_powerset.mp (Finset.mem_filter.mp hE).1
  have hP₂ : ∀ E ∈ P₂, E ⊆ T₂ := fun _ hE ↦ Finset.mem_powerset.mp (Finset.mem_filter.mp hE).1
  have hU₁ := preimage_edgeSet_inter_eq_biUnion T₁ Q₁
  have hU₂ := preimage_edgeSet_inter_eq_biUnion T₂ Q₂
  have hm₁ : μ ((fun G : SimpleGraph V ↦ G.edgeSet ∩ (T₁ : Set (Sym2 V))) ⁻¹' Q₁) =
      ∑ E₁ ∈ P₁, bundleWeight p T₁ E₁ := by
    rw [hU₁, measure_biUnion_finset (pairwiseDisjoint_bundleCyl T₁ P₁ hP₁)
      (fun _ _ ↦ (Set.toFinite _).measurableSet)]
    exact Finset.sum_congr rfl fun E₁ hE₁ ↦ measure_bundleCyl p hT₁ (hP₁ E₁ hE₁)
  have hm₂ : μ ((fun G : SimpleGraph V ↦ G.edgeSet ∩ (T₂ : Set (Sym2 V))) ⁻¹' Q₂) =
      ∑ E₂ ∈ P₂, bundleWeight p T₂ E₂ := by
    rw [hU₂, measure_biUnion_finset (pairwiseDisjoint_bundleCyl T₂ P₂ hP₂)
      (fun _ _ ↦ (Set.toFinite _).measurableSet)]
    exact Finset.sum_congr rfl fun E₂ hE₂ ↦ measure_bundleCyl p hT₂ (hP₂ E₂ hE₂)
  have hinter :
      ((fun G : SimpleGraph V ↦ G.edgeSet ∩ (T₁ : Set (Sym2 V))) ⁻¹' Q₁) ∩
        ((fun G : SimpleGraph V ↦ G.edgeSet ∩ (T₂ : Set (Sym2 V))) ⁻¹' Q₂) =
      ⋃ x ∈ P₁ ×ˢ P₂, (bundleCyl T₁ x.1 ∩ bundleCyl T₂ x.2) := by
    rw [hU₁, hU₂]
    ext G
    simp only [Set.mem_inter_iff, Set.mem_iUnion, Finset.mem_product, Prod.exists]
    tauto
  have hdisj_prod :
      (↑(P₁ ×ˢ P₂) : Set (Finset (Sym2 V) × Finset (Sym2 V))).PairwiseDisjoint
        (fun x ↦ bundleCyl (V := V) T₁ x.1 ∩ bundleCyl T₂ x.2) := by
    rintro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ hne
    refine Set.disjoint_left.mpr fun G ⟨ha₁, hb₁⟩ ⟨ha₂, hb₂⟩ ↦ ?_
    obtain ⟨ha₁P, hb₁P⟩ := Finset.mem_product.mp h₁
    obtain ⟨ha₂P, hb₂P⟩ := Finset.mem_product.mp h₂
    apply hne
    rcases Decidable.eq_or_ne a₁ a₂ with rfl | ha_ne
    · rcases Decidable.eq_or_ne b₁ b₂ with rfl | hb_ne
      · rfl
      · exact False.elim (Set.disjoint_left.mp
          (pairwiseDisjoint_bundleCyl T₂ P₂ hP₂ hb₁P hb₂P hb_ne) hb₁ hb₂)
    · exact False.elim (Set.disjoint_left.mp
        (pairwiseDisjoint_bundleCyl T₁ P₁ hP₁ ha₁P ha₂P ha_ne) ha₁ ha₂)
  have hcell : ∀ x ∈ P₁ ×ˢ P₂,
      μ (bundleCyl T₁ x.1 ∩ bundleCyl T₂ x.2) =
        bundleWeight p T₁ x.1 * bundleWeight p T₂ x.2 := by
    rintro ⟨E₁, E₂⟩ hx
    obtain ⟨hE₁P, hE₂P⟩ := Finset.mem_product.mp hx
    have hE₁T := hP₁ E₁ hE₁P
    have hE₂T := hP₂ E₂ hE₂P
    have hdE : Disjoint E₁ E₂ := hdisj.mono hE₁T hE₂T
    have hdS : Disjoint (T₁ \ E₁) (T₂ \ E₂) :=
      hdisj.mono Finset.sdiff_subset Finset.sdiff_subset
    have hsdiff_union : (T₁ ∪ T₂) \ (E₁ ∪ E₂) = (T₁ \ E₁) ∪ (T₂ \ E₂) := by
      ext e
      simp only [Finset.mem_sdiff, Finset.mem_union]
      refine ⟨?_, ?_⟩
      · rintro ⟨he₁ | he₂, hnot⟩
        · exact Or.inl ⟨he₁, fun h ↦ hnot (Or.inl h)⟩
        · exact Or.inr ⟨he₂, fun h ↦ hnot (Or.inr h)⟩
      · rintro (⟨he₁, hnot₁⟩ | ⟨he₂, hnot₂⟩)
        · exact ⟨Or.inl he₁, fun h ↦ h.elim hnot₁
            (fun h₂ ↦ Finset.disjoint_left.mp hdisj he₁ (hE₂T h₂))⟩
        · exact ⟨Or.inr he₂, fun h ↦ h.elim
            (fun h₁ ↦ Finset.disjoint_left.mp hdisj (hE₁T h₁) he₂) hnot₂⟩
    have hcyl_eq : bundleCyl (V := V) T₁ E₁ ∩ bundleCyl T₂ E₂ =
        bundleCyl (T₁ ∪ T₂) (E₁ ∪ E₂) := by
      ext G
      simp only [bundleCyl, hsdiff_union, Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.mem_union,
        or_imp, forall_and]
      tauto
    have hT₁₂ : ∀ e ∈ T₁ ∪ T₂, ¬ e.IsDiag := fun e he ↦
      (Finset.mem_union.mp he).elim (hT₁ e) (hT₂ e)
    have hET₁₂ : E₁ ∪ E₂ ⊆ T₁ ∪ T₂ := Finset.union_subset_union hE₁T hE₂T
    have hnn₁ : 0 ≤ (∏ e ∈ E₁, (p e : ℝ)) * (∏ e ∈ T₁ \ E₁, (1 - (p e : ℝ))) :=
      mul_nonneg (Finset.prod_nonneg fun e _ ↦ (p e).property.1)
        (Finset.prod_nonneg fun e _ ↦ sub_nonneg.mpr (p e).property.2)
    rw [hcyl_eq, measure_bundleCyl p hT₁₂ hET₁₂]
    dsimp only [bundleWeight]
    rw [hsdiff_union, Finset.prod_union hdE, Finset.prod_union hdS,
      show (∏ x ∈ E₁, (p x : ℝ)) * (∏ x ∈ E₂, (p x : ℝ)) *
          ((∏ x ∈ T₁ \ E₁, (1 - (p x : ℝ))) * (∏ x ∈ T₂ \ E₂, (1 - (p x : ℝ)))) =
        ((∏ x ∈ E₁, (p x : ℝ)) * (∏ x ∈ T₁ \ E₁, (1 - (p x : ℝ)))) *
          ((∏ x ∈ E₂, (p x : ℝ)) * (∏ x ∈ T₂ \ E₂, (1 - (p x : ℝ)))) by ring,
      ENNReal.ofReal_mul hnn₁]
  rw [hinter, measure_biUnion_finset hdisj_prod (fun _ _ ↦ (Set.toFinite _).measurableSet),
    Finset.sum_congr rfl hcell, hm₁, hm₂, Finset.sum_product, ← Finset.sum_mul_sum]

/-- **Disjoint edge-bundle mutual independence**: for any pairwise disjoint family
`S : ι → Finset (Sym2 V)` of non-diagonal candidate-edge bundles on a finite vertex type `V` and
any observables `g : ∀ i, Set (Sym2 V) → α i`, the random variables `G ↦ g i (G.edgeSet ∩ S i)`
are mutually independent under `inhomogeneousRandomMeasure V p`. -/
theorem iIndepFun_edgeSet_inter_inhomogeneousRandomMeasure
    {V ι : Type*} [Fintype V] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    (p : Sym2 V → unitInterval) {S : ι → Finset (Sym2 V)}
    (hdisj : Pairwise fun i j ↦ Disjoint (S i) (S j))
    (hS : ∀ i, ∀ e ∈ S i, ¬ e.IsDiag) (g : ∀ i, Set (Sym2 V) → α i) :
    ProbabilityTheory.iIndepFun
      (fun i (G : SimpleGraph V) ↦ g i (G.edgeSet ∩ (S i : Set (Sym2 V))))
      (inhomogeneousRandomMeasure V p) := by
  classical
  rw [ProbabilityTheory.iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro J sets _
  induction J using Finset.induction with
  | empty => simp
  | insert a K ha ih =>
    have hK_ih := ih fun i hi ↦ ‹∀ i ∈ insert a K, MeasurableSet (sets i)› i
      (Finset.mem_insert_of_mem hi)
    let T₁ : Finset (Sym2 V) := S a
    let T₂ : Finset (Sym2 V) := K.biUnion S
    have hdisj₁₂ : Disjoint T₁ T₂ :=
      Finset.disjoint_left.mpr fun e he₁ he₂ ↦ by
        obtain ⟨i, hiK, hiS⟩ := Finset.mem_biUnion.mp he₂
        exact Finset.disjoint_left.mp (@hdisj a i fun h ↦ ha (h ▸ hiK)) he₁ hiS
    have hT₂ : ∀ e ∈ T₂, ¬ e.IsDiag := fun e he ↦ by
      obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp he
      exact hS i e hi
    let Q₁ : Set (Set (Sym2 V)) := g a ⁻¹' sets a
    let Q₂ : Set (Set (Sym2 V)) :=
      {U : Set (Sym2 V) | ∀ i ∈ K, g i (U ∩ (S i : Set (Sym2 V))) ∈ sets i}
    have hM₁ : (fun G : SimpleGraph V ↦ g a (G.edgeSet ∩ (S a : Set (Sym2 V)))) ⁻¹' sets a =
        (fun G : SimpleGraph V ↦ G.edgeSet ∩ (T₁ : Set (Sym2 V))) ⁻¹' Q₁ := rfl
    have hM₂ : (⋂ i ∈ K,
          (fun G : SimpleGraph V ↦ g i (G.edgeSet ∩ (S i : Set (Sym2 V)))) ⁻¹' sets i) =
        (fun G : SimpleGraph V ↦ G.edgeSet ∩ (T₂ : Set (Sym2 V))) ⁻¹' Q₂ := by
      ext G
      simp only [Set.mem_iInter, Set.mem_preimage, Q₂, Set.mem_ofPred_eq]
      refine forall₂_congr fun i hi ↦ ?_
      have hsub : (S i : Set (Sym2 V)) ⊆ (T₂ : Set (Sym2 V)) :=
        Finset.coe_subset.mpr (Finset.subset_biUnion_of_mem S hi)
      rw [Set.inter_assoc, Set.inter_eq_right.mpr hsub]
    rw [Finset.set_biInter_insert, Finset.prod_insert ha, hM₁, hM₂,
      measure_inter_eq_mul_of_disjoint_bundles p (hS a) hT₂ hdisj₁₂ Q₁ Q₂, ← hM₂, hK_ih]

/-- **Mutual independence of off-diagonal edge indicators**: on any finite vertex type `V`, the
family `(edgeMemIndicator e.1)` indexed by `{e : Sym2 V // ¬ e.IsDiag}` is mutually independent
under `inhomogeneousRandomMeasure V p`. -/
theorem iIndepFun_edgeMemIndicator_inhomogeneousRandomMeasure {V : Type*} [Fintype V]
    (p : Sym2 V → unitInterval) :
    ProbabilityTheory.iIndepFun (fun e : {e : Sym2 V // ¬ e.IsDiag} ↦ edgeMemIndicator e.val)
      (inhomogeneousRandomMeasure V p) := by
  classical
  have hind := iIndepFun_edgeSet_inter_inhomogeneousRandomMeasure (V := V)
    (ι := {e : Sym2 V // ¬ e.IsDiag}) p
    (S := fun e ↦ {e.val})
    (fun e₁ e₂ hne ↦ Finset.disjoint_singleton.mpr fun h ↦ hne (Subtype.ext h))
    (fun e x hx ↦ (Finset.mem_singleton.mp hx) ▸ e.property)
    (fun e U ↦ @ite _ (e.val ∈ U) (Classical.propDecidable _) (1 : ℝ) 0)
  have hfun : (fun (e : {e : Sym2 V // ¬ e.IsDiag}) (G : SimpleGraph V) ↦
      @ite _ (e.val ∈ G.edgeSet ∩ ({e.val} : Finset (Sym2 V))) (Classical.propDecidable _)
          (1 : ℝ) 0) =
      fun e : {e : Sym2 V // ¬ e.IsDiag} ↦ edgeMemIndicator e.val := by
    ext e G
    by_cases hG : e.val ∈ G.edgeSet <;> simp [hG]
  rwa [hfun] at hind

/-- **Mutual independence of incident edge indicators**: for any fixed vertex `u : V` of a finite
vertex type `V`, the incident edge indicators `(edgeMemIndicator s(u, v.1))` indexed by
`{v : V // v ≠ u}` are mutually independent under `inhomogeneousRandomMeasure V p`. -/
theorem iIndepFun_incident_edgeMemIndicator_inhomogeneousRandomMeasure {V : Type*} [Fintype V]
    (p : Sym2 V → unitInterval) (u : V) :
    ProbabilityTheory.iIndepFun (fun v : {v : V // v ≠ u} ↦ edgeMemIndicator s(u, v.val))
      (inhomogeneousRandomMeasure V p) := by
  let emb : {v : V // v ≠ u} → {e : Sym2 V // ¬ e.IsDiag} :=
    fun v ↦ ⟨s(u, v.val), Sym2.mk_isDiag_iff.not.mpr v.property.symm⟩
  have hinj : Function.Injective emb := by
    intro v₁ v₂ h
    have heq : s(u, v₁.val) = s(u, v₂.val) := congrArg Subtype.val h
    rcases Sym2.eq_iff.mp heq with ⟨_, hv⟩ | ⟨hu, _⟩
    · exact Subtype.ext hv
    · exact False.elim (v₂.property hu.symm)
  exact (iIndepFun_edgeMemIndicator_inhomogeneousRandomMeasure p).precomp hinj

end EdgeBundleIndependence

/-! ### 2. Degree, maximum-degree, and edge-count expectations and Chernoff upper tails -/

section DegreeAndEdgeChernoff

private lemma ncard_neighborSet_eq_sum_erase {V : Type*} [Fintype V] [DecidableEq V]
    (u : V) (G : SimpleGraph V) :
    ((G.neighborSet u).ncard : ℝ) = ∑ v ∈ Finset.univ.erase u, edgeMemIndicator s(u, v) G := by
  classical
  have hset : G.neighborSet u =
      (((Finset.univ.erase u).filter fun v ↦ s(u, v) ∈ G.edgeSet : Finset V) : Set V) := by
    ext v
    simp only [mem_neighborSet, Finset.mem_coe, Finset.mem_filter, Finset.mem_erase,
      Finset.mem_univ, and_true, mem_edgeSet]
    exact ⟨fun h ↦ ⟨(G.ne_of_adj h).symm, h⟩, fun h ↦ h.2⟩
  rw [hset, Set.ncard_coe_finset, Finset.card_filter, Nat.cast_sum]
  exact Finset.sum_congr rfl fun v _ ↦ by
    by_cases hv : s(u, v) ∈ G.edgeSet <;> simp [hv]

private lemma sum_subtype_ne_eq_sum_erase {V : Type*} [Fintype V] [DecidableEq V]
    (u : V) (f : V → ℝ) :
    ∑ v : {v : V // v ≠ u}, f v.val = ∑ v ∈ Finset.univ.erase u, f v := by
  refine Finset.sum_bij (fun (v : {v : V // v ≠ u}) _ ↦ v.val)
    (fun v _ ↦ Finset.mem_erase.mpr ⟨v.property, Finset.mem_univ v.val⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun v hv ↦ ⟨⟨v, (Finset.mem_erase.mp hv).1⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)

private lemma measureReal_ge_le_exp_div_four_of_ge_one_add_mul
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {Y : Ω → ℝ} {m μ_low μ_up δ : ℝ} (hm : 0 ≤ m)
    (htail : P.real {ω | (1 + δ) * m ≤ Y ω} ≤ Real.exp (-m * δ ^ 2 / 3))
    (hlow : μ_low ≤ m) (hup : m ≤ μ_up) (hδ0 : 0 ≤ δ) :
    P.real {ω | (1 + δ) * μ_up ≤ Y ω} ≤ Real.exp (-μ_low * δ ^ 2 / 4) := by
  have hsub : {ω | (1 + δ) * μ_up ≤ Y ω} ⊆ {ω | (1 + δ) * m ≤ Y ω} := fun ω hω ↦
    (mul_le_mul_of_nonneg_left hup (by linarith)).trans hω
  refine ((measureReal_mono hsub (measure_ne_top P _)).trans htail).trans (Real.exp_le_exp.mpr ?_)
  have h34 : 3 * μ_low ≤ 4 * m := by linarith
  have hmul : (3 * μ_low) * δ ^ 2 ≤ (4 * m) * δ ^ 2 :=
    mul_le_mul_of_nonneg_right h34 (sq_nonneg δ)
  linarith

/-- **Expected vertex degree under `inhomogeneousRandomMeasure V p`**: for any vertex `u : V`,
`∫ G, |N_G(u)| ∂(inhomogeneousRandomMeasure V p) = ∑ v ∈ univ.erase u, p s(u, v)`. -/
theorem integral_ncard_neighborSet_inhomogeneousRandomMeasure {V : Type*} [Fintype V]
    [DecidableEq V] (p : Sym2 V → unitInterval) (u : V) :
    ∫ G, ((G.neighborSet u).ncard : ℝ) ∂(inhomogeneousRandomMeasure V p) =
      ∑ v ∈ Finset.univ.erase u, (p s(u, v) : ℝ) := by
  simp_rw [ncard_neighborSet_eq_sum_erase u]
  rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
  exact Finset.sum_congr rfl fun v hv ↦
    integral_edgeMemIndicator_inhomogeneousRandomMeasure p
      (Sym2.mk_isDiag_iff.not.mpr (Finset.mem_erase.mp hv).1.symm)

/-- **Upper-tail `δ ^ 2 / 3` multiplicative Chernoff bound for a vertex degree** under
`inhomogeneousRandomMeasure V p` for `0 ≤ δ ≤ 1`. -/
theorem inhomogeneousRandomMeasure_real_ncard_neighborSet_ge_one_add_mul_le_exp
    {V : Type*} [Fintype V] [DecidableEq V] (p : Sym2 V → unitInterval) (u : V)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    (inhomogeneousRandomMeasure V p).real
        {G : SimpleGraph V |
          (1 + δ) * (∑ v ∈ Finset.univ.erase u, (p s(u, v) : ℝ)) ≤
            ((G.neighborSet u).ncard : ℝ)} ≤
      Real.exp (-(∑ v ∈ Finset.univ.erase u, (p s(u, v) : ℝ)) * δ ^ 2 / 3) := by
  have hind := iIndepFun_incident_edgeMemIndicator_inhomogeneousRandomMeasure p u
  have hchern := hind.measureReal_sum_ge_one_add_mul_le_exp_div_three
    (s := (Finset.univ : Finset {v : V // v ≠ u}))
    (fun _ _ ↦ (measurable_of_finite _).aemeasurable)
    (fun v _ ↦ Filter.Eventually.of_forall (edgeMemIndicator_mem_Icc s(u, v.val))) hδ0 hδ1
  have hmean : ∑ v : {v : V // v ≠ u},
      ∫ G, edgeMemIndicator s(u, v.val) G ∂(inhomogeneousRandomMeasure V p) =
      ∑ v ∈ Finset.univ.erase u, (p s(u, v) : ℝ) := by
    refine (Finset.sum_congr rfl fun v _ ↦
      integral_edgeMemIndicator_inhomogeneousRandomMeasure p
        (Sym2.mk_isDiag_iff.not.mpr v.property.symm)).trans ?_
    exact sum_subtype_ne_eq_sum_erase u (fun v ↦ (p s(u, v) : ℝ))
  have hsum : ∀ G : SimpleGraph V,
      (∑ v : {v : V // v ≠ u}, edgeMemIndicator s(u, v.val) G) = ((G.neighborSet u).ncard : ℝ) :=
    fun G ↦ (sum_subtype_ne_eq_sum_erase u (fun v ↦ edgeMemIndicator s(u, v) G)).trans
      (ncard_neighborSet_eq_sum_erase u G).symm
  simpa only [hmean, hsum] using hchern

/-- **Dominated upper-tail `δ ^ 2 / 4` Chernoff bound (`≤`) for a vertex degree** under
`inhomogeneousRandomMeasure V p` when `μ_low ≤ E[|N_G(u)|] ≤ μ_up` and `0 ≤ δ ≤ 1`. -/
theorem inhomogeneousRandomMeasure_real_ncard_neighborSet_ge_le_exp
    {V : Type*} [Fintype V] [DecidableEq V] (p : Sym2 V → unitInterval) (u : V)
    {μ_low μ_up δ : ℝ}
    (hlow : μ_low ≤ ∑ v ∈ Finset.univ.erase u, (p s(u, v) : ℝ))
    (hup : ∑ v ∈ Finset.univ.erase u, (p s(u, v) : ℝ) ≤ μ_up)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    (inhomogeneousRandomMeasure V p).real
        {G : SimpleGraph V | (1 + δ) * μ_up ≤ ((G.neighborSet u).ncard : ℝ)} ≤
      Real.exp (-μ_low * δ ^ 2 / 4) :=
  measureReal_ge_le_exp_div_four_of_ge_one_add_mul
    (Finset.sum_nonneg fun v _ ↦ (p s(u, v)).property.1)
    (inhomogeneousRandomMeasure_real_ncard_neighborSet_ge_one_add_mul_le_exp p u hδ0 hδ1)
    hlow hup hδ0

/-- **Dominated strict upper-tail `δ ^ 2 / 4` Chernoff bound (`<`) for a vertex degree** under
`inhomogeneousRandomMeasure V p` when `μ_low ≤ E[|N_G(u)|] ≤ μ_up` and `0 ≤ δ ≤ 1`. -/
theorem inhomogeneousRandomMeasure_real_ncard_neighborSet_gt_le_exp
    {V : Type*} [Fintype V] [DecidableEq V] (p : Sym2 V → unitInterval) (u : V)
    {μ_low μ_up δ : ℝ}
    (hlow : μ_low ≤ ∑ v ∈ Finset.univ.erase u, (p s(u, v) : ℝ))
    (hup : ∑ v ∈ Finset.univ.erase u, (p s(u, v) : ℝ) ≤ μ_up)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    (inhomogeneousRandomMeasure V p).real
        {G : SimpleGraph V | (1 + δ) * μ_up < ((G.neighborSet u).ncard : ℝ)} ≤
      Real.exp (-μ_low * δ ^ 2 / 4) := by
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans
    (inhomogeneousRandomMeasure_real_ncard_neighborSet_ge_le_exp p u hlow hup hδ0 hδ1)
  intro G hG
  simp only [Set.mem_ofPred_eq] at hG ⊢
  exact le_of_lt hG

/-- **Uniform maximum-degree union bound (`≤`)** across all vertices `u : V` under
`inhomogeneousRandomMeasure V p` when `μ_low ≤ E[|N_G(u)|] ≤ μ_up` for all `u` and `0 ≤ δ ≤ 1`. -/
theorem inhomogeneousRandomMeasure_real_exists_ncard_neighborSet_ge_le
    {V : Type*} [Fintype V] [DecidableEq V] (p : Sym2 V → unitInterval)
    {μ_low μ_up δ : ℝ}
    (hlow : ∀ u : V, μ_low ≤ ∑ v ∈ Finset.univ.erase u, (p s(u, v) : ℝ))
    (hup : ∀ u : V, ∑ v ∈ Finset.univ.erase u, (p s(u, v) : ℝ) ≤ μ_up)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    (inhomogeneousRandomMeasure V p).real
        {G : SimpleGraph V | ∃ u : V, (1 + δ) * μ_up ≤ ((G.neighborSet u).ncard : ℝ)} ≤
      (Fintype.card V : ℝ) * Real.exp (-μ_low * δ ^ 2 / 4) := by
  have hsub : {G : SimpleGraph V | ∃ u : V, (1 + δ) * μ_up ≤ ((G.neighborSet u).ncard : ℝ)} ⊆
      ⋃ u ∈ (Finset.univ : Finset V),
        {G : SimpleGraph V | (1 + δ) * μ_up ≤ ((G.neighborSet u).ncard : ℝ)} :=
    fun _ ⟨u, hu⟩ ↦ Set.mem_biUnion (Finset.mem_univ u) hu
  calc (inhomogeneousRandomMeasure V p).real
          {G : SimpleGraph V | ∃ u : V, (1 + δ) * μ_up ≤ ((G.neighborSet u).ncard : ℝ)}
      ≤ (inhomogeneousRandomMeasure V p).real
          (⋃ u ∈ (Finset.univ : Finset V),
            {G : SimpleGraph V | (1 + δ) * μ_up ≤ ((G.neighborSet u).ncard : ℝ)}) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ u : V, (inhomogeneousRandomMeasure V p).real
          {G : SimpleGraph V | (1 + δ) * μ_up ≤ ((G.neighborSet u).ncard : ℝ)} :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _u : V, Real.exp (-μ_low * δ ^ 2 / 4) :=
        Finset.sum_le_sum fun u _ ↦
          inhomogeneousRandomMeasure_real_ncard_neighborSet_ge_le_exp p u (hlow u) (hup u) hδ0 hδ1
    _ = (Fintype.card V : ℝ) * Real.exp (-μ_low * δ ^ 2 / 4) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- **Uniform strict maximum-degree union bound (`<`)** across all vertices `u : V` under
`inhomogeneousRandomMeasure V p` when `μ_low ≤ E[|N_G(u)|] ≤ μ_up` for all `u` and `0 ≤ δ ≤ 1`. -/
theorem inhomogeneousRandomMeasure_real_exists_ncard_neighborSet_gt_le
    {V : Type*} [Fintype V] [DecidableEq V] (p : Sym2 V → unitInterval)
    {μ_low μ_up δ : ℝ}
    (hlow : ∀ u : V, μ_low ≤ ∑ v ∈ Finset.univ.erase u, (p s(u, v) : ℝ))
    (hup : ∀ u : V, ∑ v ∈ Finset.univ.erase u, (p s(u, v) : ℝ) ≤ μ_up)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    (inhomogeneousRandomMeasure V p).real
        {G : SimpleGraph V | ∃ u : V, (1 + δ) * μ_up < ((G.neighborSet u).ncard : ℝ)} ≤
      (Fintype.card V : ℝ) * Real.exp (-μ_low * δ ^ 2 / 4) := by
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans
    (inhomogeneousRandomMeasure_real_exists_ncard_neighborSet_ge_le p hlow hup hδ0 hδ1)
  exact fun _ ⟨u, hu⟩ ↦ ⟨u, le_of_lt hu⟩

private lemma sum_subtype_nonDiag_eq_sum_nonDiagSym2Finset {V : Type*} [Fintype V] [DecidableEq V]
    (f : Sym2 V → ℝ) :
    ∑ e : {e : Sym2 V // ¬ e.IsDiag}, f e.val = ∑ e ∈ nonDiagSym2Finset V, f e := by
  refine Finset.sum_bij (fun (e : {e : Sym2 V // ¬ e.IsDiag}) _ ↦ e.val)
    (fun e _ ↦ mem_nonDiagSym2Finset_iff.mpr e.property)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun e he ↦ ⟨⟨e, mem_nonDiagSym2Finset_iff.mp he⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)

private lemma ncard_edgeSet_eq_sum_nonDiagSym2Finset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) :
    (G.edgeSet.ncard : ℝ) = ∑ e ∈ nonDiagSym2Finset V, edgeMemIndicator e G := by
  classical
  have hset : G.edgeSet =
      (((nonDiagSym2Finset V).filter (· ∈ G.edgeSet) : Finset (Sym2 V)) : Set (Sym2 V)) := by
    ext e
    simp only [Finset.mem_coe, Finset.mem_filter, mem_nonDiagSym2Finset_iff]
    exact ⟨fun h ↦ ⟨G.not_isDiag_of_mem_edgeSet h, h⟩, fun h ↦ h.2⟩
  rw [hset, Set.ncard_coe_finset, Finset.card_filter, Nat.cast_sum]
  exact Finset.sum_congr rfl fun e _ ↦ by
    by_cases he : e ∈ G.edgeSet <;> simp [he]

/-- **Upper-tail `δ ^ 2 / 3` multiplicative Chernoff bound for total edge count** under
`inhomogeneousRandomMeasure V p` for `0 ≤ δ ≤ 1`. -/
theorem inhomogeneousRandomMeasure_real_ncard_edgeSet_ge_one_add_mul_le_exp
    {V : Type*} [Fintype V] [DecidableEq V] (p : Sym2 V → unitInterval)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    (inhomogeneousRandomMeasure V p).real
        {G : SimpleGraph V |
          (1 + δ) * (∑ e ∈ nonDiagSym2Finset V, (p e : ℝ)) ≤ (G.edgeSet.ncard : ℝ)} ≤
      Real.exp (-(∑ e ∈ nonDiagSym2Finset V, (p e : ℝ)) * δ ^ 2 / 3) := by
  classical
  have hind := iIndepFun_edgeMemIndicator_inhomogeneousRandomMeasure p
  have hchern := hind.measureReal_sum_ge_one_add_mul_le_exp_div_three
    (s := (Finset.univ : Finset {e : Sym2 V // ¬ e.IsDiag}))
    (fun _ _ ↦ (measurable_of_finite _).aemeasurable)
    (fun e _ ↦ Filter.Eventually.of_forall (edgeMemIndicator_mem_Icc e.val)) hδ0 hδ1
  have hmean : ∑ e : {e : Sym2 V // ¬ e.IsDiag},
      ∫ G, edgeMemIndicator e.val G ∂(inhomogeneousRandomMeasure V p) =
      ∑ e ∈ nonDiagSym2Finset V, (p e : ℝ) := by
    refine (Finset.sum_congr rfl fun e _ ↦
      integral_edgeMemIndicator_inhomogeneousRandomMeasure p e.property).trans ?_
    exact sum_subtype_nonDiag_eq_sum_nonDiagSym2Finset (fun e ↦ (p e : ℝ))
  have hsum : ∀ G : SimpleGraph V,
      (∑ e : {e : Sym2 V // ¬ e.IsDiag}, edgeMemIndicator e.val G) = (G.edgeSet.ncard : ℝ) :=
    fun G ↦ (sum_subtype_nonDiag_eq_sum_nonDiagSym2Finset (fun e ↦ edgeMemIndicator e G)).trans
      (ncard_edgeSet_eq_sum_nonDiagSym2Finset G).symm
  simpa only [hmean, hsum] using hchern

/-- **Dominated upper-tail `δ ^ 2 / 4` Chernoff bound (`≤`) for total edge count** under
`inhomogeneousRandomMeasure V p` when `μ_low ≤ E[|E(G)|] ≤ μ_up` and `0 ≤ δ ≤ 1`. -/
theorem inhomogeneousRandomMeasure_real_ncard_edgeSet_ge_le_exp
    {V : Type*} [Fintype V] [DecidableEq V] (p : Sym2 V → unitInterval)
    {μ_low μ_up δ : ℝ}
    (hlow : μ_low ≤ ∑ e ∈ nonDiagSym2Finset V, (p e : ℝ))
    (hup : ∑ e ∈ nonDiagSym2Finset V, (p e : ℝ) ≤ μ_up)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    (inhomogeneousRandomMeasure V p).real
        {G : SimpleGraph V | (1 + δ) * μ_up ≤ (G.edgeSet.ncard : ℝ)} ≤
      Real.exp (-μ_low * δ ^ 2 / 4) :=
  measureReal_ge_le_exp_div_four_of_ge_one_add_mul
    (Finset.sum_nonneg fun e _ ↦ (p e).property.1)
    (inhomogeneousRandomMeasure_real_ncard_edgeSet_ge_one_add_mul_le_exp p hδ0 hδ1)
    hlow hup hδ0

/-- **Dominated strict upper-tail `δ ^ 2 / 4` Chernoff bound (`<`) for total edge count** under
`inhomogeneousRandomMeasure V p` when `μ_low ≤ E[|E(G)|] ≤ μ_up` and `0 ≤ δ ≤ 1`. -/
theorem inhomogeneousRandomMeasure_real_ncard_edgeSet_gt_le_exp
    {V : Type*} [Fintype V] [DecidableEq V] (p : Sym2 V → unitInterval)
    {μ_low μ_up δ : ℝ}
    (hlow : μ_low ≤ ∑ e ∈ nonDiagSym2Finset V, (p e : ℝ))
    (hup : ∑ e ∈ nonDiagSym2Finset V, (p e : ℝ) ≤ μ_up)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    (inhomogeneousRandomMeasure V p).real
        {G : SimpleGraph V | (1 + δ) * μ_up < (G.edgeSet.ncard : ℝ)} ≤
      Real.exp (-μ_low * δ ^ 2 / 4) := by
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans
    (inhomogeneousRandomMeasure_real_ncard_edgeSet_ge_le_exp p hlow hup hδ0 hδ1)
  intro G hG
  simp only [Set.mem_ofPred_eq] at hG ⊢
  exact le_of_lt hG

end DegreeAndEdgeChernoff

/-! ### 3. Common non-neighbour indicators, expectations, and lower-tail Chernoff bounds -/

section CommonNonAdj

/-- The `{0, 1}`-valued real indicator that `z` is adjacent in `G` to neither `u` nor `v`
(`¬ G.Adj u z ∧ ¬ G.Adj v z`). -/
noncomputable def commonNonAdjIndicator {V : Type*} (u v z : V) (G : SimpleGraph V) : ℝ :=
  @ite _ (¬ G.Adj u z ∧ ¬ G.Adj v z) (Classical.propDecidable _) 1 0

/-- Definitional `if`-formula for `SimpleGraph.commonNonAdjIndicator`. -/
theorem commonNonAdjIndicator_def {V : Type*} (u v z : V) (G : SimpleGraph V)
    [Decidable (¬ G.Adj u z ∧ ¬ G.Adj v z)] :
    commonNonAdjIndicator u v z G = if ¬ G.Adj u z ∧ ¬ G.Adj v z then 1 else 0 := by
  unfold commonNonAdjIndicator
  by_cases h : ¬ G.Adj u z ∧ ¬ G.Adj v z <;> simp [h]

@[simp, grind =]
theorem commonNonAdjIndicator_of_not_adj {V : Type*} {u v z : V} {G : SimpleGraph V}
    (hu : ¬ G.Adj u z) (hv : ¬ G.Adj v z) :
    commonNonAdjIndicator u v z G = 1 := by
  unfold commonNonAdjIndicator
  simp [hu, hv]

@[simp, grind =]
theorem commonNonAdjIndicator_of_adj_left {V : Type*} {u v z : V} {G : SimpleGraph V}
    (hu : G.Adj u z) :
    commonNonAdjIndicator u v z G = 0 := by
  unfold commonNonAdjIndicator
  simp [hu]

@[simp, grind =]
theorem commonNonAdjIndicator_of_adj_right {V : Type*} {u v z : V} {G : SimpleGraph V}
    (hv : G.Adj v z) :
    commonNonAdjIndicator u v z G = 0 := by
  unfold commonNonAdjIndicator
  simp [hv]

/-- Factorization of `commonNonAdjIndicator u v z G` into complementary edge indicators. -/
theorem commonNonAdjIndicator_eq_mul {V : Type*} (u v z : V) (G : SimpleGraph V) :
    commonNonAdjIndicator u v z G =
      (1 - edgeMemIndicator s(u, z) G) * (1 - edgeMemIndicator s(v, z) G) := by
  by_cases hu : G.Adj u z <;> by_cases hv : G.Adj v z <;> simp [hu, hv, mem_edgeSet]

/-- Every `commonNonAdjIndicator` value lies in `[0, 1]`. -/
theorem commonNonAdjIndicator_mem_Icc {V : Type*} (u v z : V) (G : SimpleGraph V) :
    commonNonAdjIndicator u v z G ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases hu : G.Adj u z <;> by_cases hv : G.Adj v z <;> simp [hu, hv]

/-- The number of vertices `z : V` distinct from `u` and `v` that are adjacent in `G` to neither
`u` nor `v`. -/
noncomputable def commonNonAdjCount {V : Type*} (u v : V) (G : SimpleGraph V) : ℕ :=
  {z : V | z ≠ u ∧ z ≠ v ∧ ¬ G.Adj u z ∧ ¬ G.Adj v z}.ncard

/-- Definitional unfolding of `SimpleGraph.commonNonAdjCount`. -/
theorem commonNonAdjCount_def {V : Type*} (u v : V) (G : SimpleGraph V) :
    commonNonAdjCount u v G = {z : V | z ≠ u ∧ z ≠ v ∧ ¬ G.Adj u z ∧ ¬ G.Adj v z}.ncard := rfl

/-- `commonNonAdjCount` is symmetric in `u` and `v`. -/
theorem commonNonAdjCount_comm {V : Type*} (u v : V) (G : SimpleGraph V) :
    commonNonAdjCount u v G = commonNonAdjCount v u G := by
  rw [commonNonAdjCount_def, commonNonAdjCount_def]
  congr 1
  ext z
  simp only [Set.mem_ofPred_eq]
  tauto

/-- On a finite vertex type `V`, `0 < commonNonAdjCount u v G` holds iff some vertex distinct from
`u` and `v` is non-adjacent in `G` to both `u` and `v`. -/
@[simp, grind =]
theorem commonNonAdjCount_pos_iff {V : Type*} [Finite V] {u v : V} {G : SimpleGraph V} :
    0 < commonNonAdjCount u v G ↔ ∃ z : V, z ≠ u ∧ z ≠ v ∧ ¬ G.Adj u z ∧ ¬ G.Adj v z := by
  rw [commonNonAdjCount_def, Set.ncard_pos (Set.toFinite _), Set.Nonempty]
  rfl

/-- **Mutual independence of common non-adjacency indicators**: for any vertices `u, v : V` of a
finite vertex type `V`, the indicators `(commonNonAdjIndicator u v z.1)` indexed by
`{z : V // z ≠ u ∧ z ≠ v}` are mutually independent under `inhomogeneousRandomMeasure V p`. -/
theorem iIndepFun_commonNonAdjIndicator_inhomogeneousRandomMeasure
    {V : Type*} [Fintype V] (p : Sym2 V → unitInterval) (u v : V) :
    ProbabilityTheory.iIndepFun
      (fun z : {z : V // z ≠ u ∧ z ≠ v} ↦ commonNonAdjIndicator u v z.val)
      (inhomogeneousRandomMeasure V p) := by
  classical
  let S : {z : V // z ≠ u ∧ z ≠ v} → Finset (Sym2 V) := fun z ↦ {s(u, z.val), s(v, z.val)}
  have hS_diag : ∀ z : {z : V // z ≠ u ∧ z ≠ v}, ∀ e ∈ S z, ¬ e.IsDiag := by
    intro z e he
    rcases Finset.mem_insert.mp he with rfl | he'
    · exact Sym2.mk_isDiag_iff.not.mpr z.property.1.symm
    · rw [Finset.mem_singleton.mp he']
      exact Sym2.mk_isDiag_iff.not.mpr z.property.2.symm
  have hdisj : Pairwise fun z₁ z₂ : {z : V // z ≠ u ∧ z ≠ v} ↦ Disjoint (S z₁) (S z₂) := by
    intro z₁ z₂ hne
    have hz_ne : z₁.val ≠ z₂.val := fun h ↦ hne (Subtype.ext h)
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    rcases Finset.mem_insert.mp he₁ with rfl | he₁' <;>
      rcases Finset.mem_insert.mp he₂ with h | he₂'
    · rcases Sym2.eq_iff.mp h with ⟨_, hz⟩ | ⟨hu, _⟩
      · exact hz_ne hz
      · exact z₂.property.1 hu.symm
    · rw [Finset.mem_singleton] at he₂'
      rcases Sym2.eq_iff.mp he₂' with ⟨_, hz⟩ | ⟨_, hz⟩
      · exact hz_ne hz
      · exact z₁.property.2 hz
    · rw [Finset.mem_singleton] at he₁'
      rw [he₁'] at h
      rcases Sym2.eq_iff.mp h with ⟨_, hz⟩ | ⟨_, hz⟩
      · exact hz_ne hz
      · exact z₁.property.1 hz
    · rw [Finset.mem_singleton] at he₁' he₂'
      rw [he₁'] at he₂'
      rcases Sym2.eq_iff.mp he₂' with ⟨_, hz⟩ | ⟨hv, _⟩
      · exact hz_ne hz
      · exact z₂.property.2 hv.symm
  have hind := iIndepFun_edgeSet_inter_inhomogeneousRandomMeasure (V := V)
    (ι := {z : V // z ≠ u ∧ z ≠ v}) p hdisj hS_diag
    (fun z U ↦ @ite _ (s(u, z.val) ∉ U ∧ s(v, z.val) ∉ U) (Classical.propDecidable _) (1 : ℝ) 0)
  have hfun : (fun (z : {z : V // z ≠ u ∧ z ≠ v}) (G : SimpleGraph V) ↦
      @ite _ (s(u, z.val) ∉ G.edgeSet ∩ (S z : Set (Sym2 V)) ∧
          s(v, z.val) ∉ G.edgeSet ∩ (S z : Set (Sym2 V)))
        (Classical.propDecidable _) (1 : ℝ) 0) =
      fun z : {z : V // z ≠ u ∧ z ≠ v} ↦ commonNonAdjIndicator u v z.val := by
    ext z G
    have hu_mem : s(u, z.val) ∈ (S z : Set (Sym2 V)) := Finset.mem_insert_self _ _
    have hv_mem : s(v, z.val) ∈ (S z : Set (Sym2 V)) :=
      Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    by_cases hu : G.Adj u z.val <;> by_cases hv : G.Adj v z.val <;>
      simp [hu, hv, hu_mem, hv_mem, mem_edgeSet]
  rwa [hfun] at hind

/-- Exact expectation of `commonNonAdjIndicator u v z` under `inhomogeneousRandomMeasure V p` when
`u ≠ v`, `z ≠ u`, and `z ≠ v`. -/
theorem integral_commonNonAdjIndicator_inhomogeneousRandomMeasure
    {V : Type*} [Fintype V] (p : Sym2 V → unitInterval) {u v z : V}
    (huv : u ≠ v) (hzu : z ≠ u) (hzv : z ≠ v) :
    ∫ G, commonNonAdjIndicator u v z G ∂(inhomogeneousRandomMeasure V p) =
      (1 - (p s(u, z) : ℝ)) * (1 - (p s(v, z) : ℝ)) := by
  classical
  let B : Finset (Sym2 V) := {s(u, z), s(v, z)}
  have hne : s(u, z) ≠ s(v, z) := fun h ↦ by
    rcases Sym2.eq_iff.mp h with ⟨hu, _⟩ | ⟨hu, _⟩
    · exact huv hu
    · exact hzu hu.symm
  have hB : ∀ e ∈ B, ¬ e.IsDiag := by
    intro e he
    rcases Finset.mem_insert.mp he with rfl | he'
    · exact Sym2.mk_isDiag_iff.not.mpr hzu.symm
    · rw [Finset.mem_singleton.mp he']
      exact Sym2.mk_isDiag_iff.not.mpr hzv.symm
  let E : Set (SimpleGraph V) :=
    {G : SimpleGraph V | (∀ e ∈ (∅ : Finset (Sym2 V)), e ∈ G.edgeSet) ∧
      (∀ e ∈ B, e ∉ G.edgeSet)}
  have hpt : commonNonAdjIndicator u v z = E.indicator (1 : SimpleGraph V → ℝ) := by
    ext G
    have hmem : G ∈ E ↔ ¬ G.Adj u z ∧ ¬ G.Adj v z := by
      simp [E, B, mem_edgeSet]
    by_cases hG : G ∈ E
    · obtain ⟨hu, hv⟩ := hmem.mp hG
      simp [hG, hu, hv]
    · have hnot : G.Adj u z ∨ G.Adj v z := by
        by_contra hnone; push Not at hnone; exact hG (hmem.mpr hnone)
      rcases hnot with hu | hv
      · simp [hG, hu]
      · simp [hG, hv]
  have hcyl := inhomogeneousRandomMeasure_cylinder (V := V) p (A := ∅) (B := B)
    (fun _ h ↦ (Finset.notMem_empty _ h).elim) hB (Finset.disjoint_empty_left B)
  have hnn : 0 ≤ (1 - (p s(u, z) : ℝ)) * (1 - (p s(v, z) : ℝ)) :=
    mul_nonneg (sub_nonneg.mpr (p s(u, z)).property.2) (sub_nonneg.mpr (p s(v, z)).property.2)
  rw [hpt, integral_indicator_one (Set.toFinite _).measurableSet, measureReal_def, hcyl,
    Finset.prod_empty, one_mul, Finset.prod_pair hne, ENNReal.toReal_ofReal hnn]

private lemma commonNonAdjCount_eq_sum_erase {V : Type*} [Fintype V] [DecidableEq V]
    (u v : V) (G : SimpleGraph V) :
    (commonNonAdjCount u v G : ℝ) =
      ∑ z ∈ (Finset.univ.erase u).erase v, commonNonAdjIndicator u v z G := by
  classical
  have hset : {z : V | z ≠ u ∧ z ≠ v ∧ ¬ G.Adj u z ∧ ¬ G.Adj v z} =
      ((((Finset.univ.erase u).erase v).filter
        fun z ↦ ¬ G.Adj u z ∧ ¬ G.Adj v z : Finset V) : Set V) := by
    ext z
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_erase,
      Finset.mem_univ, and_true]
    tauto
  rw [commonNonAdjCount_def, hset, Set.ncard_coe_finset, Finset.card_filter, Nat.cast_sum]
  exact Finset.sum_congr rfl fun z _ ↦ by
    by_cases hu : G.Adj u z <;> by_cases hv : G.Adj v z <;> simp [hu, hv]

private lemma sum_subtype_ne_two_eq_sum_erase {V : Type*} [Fintype V] [DecidableEq V]
    (u v : V) (f : V → ℝ) :
    ∑ z : {z : V // z ≠ u ∧ z ≠ v}, f z.val = ∑ z ∈ (Finset.univ.erase u).erase v, f z := by
  refine Finset.sum_bij (fun (z : {z : V // z ≠ u ∧ z ≠ v}) _ ↦ z.val)
    (fun z _ ↦ Finset.mem_erase.mpr ⟨z.property.2, Finset.mem_erase.mpr ⟨z.property.1,
        Finset.mem_univ z.val⟩⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun z hz ↦ ⟨⟨z, (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).1,
        (Finset.mem_erase.mp hz).1⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)

/-- **Exact expected common non-neighbour count** under `inhomogeneousRandomMeasure V p` for
distinct vertices `u ≠ v`. -/
theorem integral_commonNonAdjCount_inhomogeneousRandomMeasure
    {V : Type*} [Fintype V] [DecidableEq V] (p : Sym2 V → unitInterval)
    {u v : V} (huv : u ≠ v) :
    ∫ G, (commonNonAdjCount u v G : ℝ) ∂(inhomogeneousRandomMeasure V p) =
      ∑ z ∈ (Finset.univ.erase u).erase v,
        (1 - (p s(u, z) : ℝ)) * (1 - (p s(v, z) : ℝ)) := by
  simp_rw [commonNonAdjCount_eq_sum_erase u v]
  rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
  exact Finset.sum_congr rfl fun z hz ↦
    integral_commonNonAdjIndicator_inhomogeneousRandomMeasure p huv
      (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).1
      (Finset.mem_erase.mp hz).1

/-- **Linear degree-sum lower bound on expected common non-neighbour count**: for distinct vertices
`u ≠ v`, `|V| - 2 - ∑_{z ≠ u} p s(u, z) - ∑_{z ≠ v} p s(v, z) ≤ E[commonNonAdjCount u v]`. -/
theorem sub_sum_le_integral_commonNonAdjCount_inhomogeneousRandomMeasure
    {V : Type*} [Fintype V] [DecidableEq V] (p : Sym2 V → unitInterval)
    {u v : V} (huv : u ≠ v) :
    (Fintype.card V : ℝ) - 2 - (∑ z ∈ Finset.univ.erase u, (p s(u, z) : ℝ)) -
        (∑ z ∈ Finset.univ.erase v, (p s(v, z) : ℝ)) ≤
      ∫ G, (commonNonAdjCount u v G : ℝ) ∂(inhomogeneousRandomMeasure V p) := by
  rw [integral_commonNonAdjCount_inhomogeneousRandomMeasure p huv]
  let R : Finset V := (Finset.univ.erase u).erase v
  have hv_mem : v ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
  have hcardV : 2 ≤ Fintype.card V := by
    have hinj : Function.Injective (fun b : Bool ↦ if b then u else v) := by
      intro b₁ b₂ h; cases b₁ <;> cases b₂ <;> simp_all [huv.symm]
    exact Fintype.card_bool ▸ Fintype.card_le_of_injective _ hinj
  have hR_card : (R.card : ℝ) = (Fintype.card V : ℝ) - 2 := by
    rw [Finset.card_erase_of_mem hv_mem, Finset.card_erase_of_mem (Finset.mem_univ u),
      Finset.card_univ, Nat.sub_sub, Nat.cast_sub hcardV, Nat.cast_ofNat]
  have hsub_u : ∑ z ∈ R, (p s(u, z) : ℝ) ≤ ∑ z ∈ Finset.univ.erase u, (p s(u, z) : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset v _) fun z _ _ ↦
        (p s(u, z)).property.1
  have hsub_v : ∑ z ∈ R, (p s(v, z) : ℝ) ≤ ∑ z ∈ Finset.univ.erase v, (p s(v, z) : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (fun z hz ↦ Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hz).1, Finset.mem_univ z⟩)
      fun z _ _ ↦ (p s(v, z)).property.1
  have hlin : ∑ z ∈ R, (1 - (p s(u, z) : ℝ) - (p s(v, z) : ℝ)) ≤
      ∑ z ∈ R, (1 - (p s(u, z) : ℝ)) * (1 - (p s(v, z) : ℝ)) :=
    Finset.sum_le_sum fun z _ ↦ by
      have hprod : 0 ≤ (p s(u, z) : ℝ) * (p s(v, z) : ℝ) :=
        mul_nonneg (p s(u, z)).property.1 (p s(v, z)).property.1
      linarith
  have hsplit : ∑ z ∈ R, (1 - (p s(u, z) : ℝ) - (p s(v, z) : ℝ)) =
      (R.card : ℝ) - (∑ z ∈ R, (p s(u, z) : ℝ)) - (∑ z ∈ R, (p s(v, z) : ℝ)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
  linarith

/-- **Lower-tail `δ ^ 2 / 2` multiplicative Chernoff bound for `commonNonAdjCount`** under
`inhomogeneousRandomMeasure V p` for `u ≠ v` and all `0 ≤ δ`. -/
theorem inhomogeneousRandomMeasure_real_commonNonAdjCount_le_one_sub_mul_le_exp
    {V : Type*} [Fintype V] [DecidableEq V] (p : Sym2 V → unitInterval)
    {u v : V} (huv : u ≠ v) {δ : ℝ} (hδ : 0 ≤ δ) :
    (inhomogeneousRandomMeasure V p).real
        {G : SimpleGraph V |
          (commonNonAdjCount u v G : ℝ) ≤
            (1 - δ) *
              ∑ z ∈ (Finset.univ.erase u).erase v,
                (1 - (p s(u, z) : ℝ)) * (1 - (p s(v, z) : ℝ))} ≤
      Real.exp
        (-(∑ z ∈ (Finset.univ.erase u).erase v,
            (1 - (p s(u, z) : ℝ)) * (1 - (p s(v, z) : ℝ))) * δ ^ 2 / 2) := by
  have hind := iIndepFun_commonNonAdjIndicator_inhomogeneousRandomMeasure p u v
  have hchern := hind.measureReal_sum_le_one_sub_mul_le_exp
    (s := (Finset.univ : Finset {z : V // z ≠ u ∧ z ≠ v}))
    (fun _ _ ↦ (measurable_of_finite _).aemeasurable)
    (fun z _ ↦ Filter.Eventually.of_forall (commonNonAdjIndicator_mem_Icc u v z.val)) hδ
  have hmean : ∑ z : {z : V // z ≠ u ∧ z ≠ v},
      ∫ G, commonNonAdjIndicator u v z.val G ∂(inhomogeneousRandomMeasure V p) =
      ∑ z ∈ (Finset.univ.erase u).erase v,
        (1 - (p s(u, z) : ℝ)) * (1 - (p s(v, z) : ℝ)) := by
    refine (Finset.sum_congr rfl fun z _ ↦
      integral_commonNonAdjIndicator_inhomogeneousRandomMeasure p huv z.property.1
          z.property.2).trans ?_
    exact sum_subtype_ne_two_eq_sum_erase u v
      (fun z ↦ (1 - (p s(u, z) : ℝ)) * (1 - (p s(v, z) : ℝ)))
  have hsum : ∀ G : SimpleGraph V,
      (∑ z : {z : V // z ≠ u ∧ z ≠ v}, commonNonAdjIndicator u v z.val G) =
        (commonNonAdjCount u v G : ℝ) :=
    fun G ↦ (sum_subtype_ne_two_eq_sum_erase u v (fun z ↦ commonNonAdjIndicator u v z G)).trans
      (commonNonAdjCount_eq_sum_erase u v G).symm
  simpa only [hmean, hsum] using hchern

/-- **Dominated lower-tail `δ ^ 2 / 4` Chernoff bound (`≤`) for `commonNonAdjCount`** under
`inhomogeneousRandomMeasure V p` when `u ≠ v`, `μ_low ≤ E[commonNonAdjCount u v]`, and
`0 ≤ δ ≤ 1`. -/
theorem inhomogeneousRandomMeasure_real_commonNonAdjCount_le_le_exp
    {V : Type*} [Fintype V] [DecidableEq V] (p : Sym2 V → unitInterval)
    {u v : V} (huv : u ≠ v) {μ_low δ : ℝ}
    (hlow :
      μ_low ≤
        ∑ z ∈ (Finset.univ.erase u).erase v,
          (1 - (p s(u, z) : ℝ)) * (1 - (p s(v, z) : ℝ)))
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    (inhomogeneousRandomMeasure V p).real
        {G : SimpleGraph V | (commonNonAdjCount u v G : ℝ) ≤ (1 - δ) * μ_low} ≤
      Real.exp (-μ_low * δ ^ 2 / 4) := by
  set m : ℝ :=
    ∑ z ∈ (Finset.univ.erase u).erase v, (1 - (p s(u, z) : ℝ)) * (1 - (p s(v, z) : ℝ))
  rcases le_or_gt μ_low 0 with hμ_nonpos | hμ_pos
  · refine measureReal_le_one.trans ?_
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg δ])
  · have hm_pos : 0 < m := hμ_pos.trans_le hlow
    let δ' : ℝ := 1 - (1 - δ) * μ_low / m
    have hδ' : 0 ≤ δ' := by
      have hnum : (1 - δ) * μ_low ≤ m := by nlinarith
      linarith [(div_le_one hm_pos).mpr hnum]
    have hthresh : (1 - δ) * μ_low = (1 - δ') * m := by
      dsimp only [δ']
      field_simp [hm_pos.ne']
      ring
    rw [hthresh]
    refine (inhomogeneousRandomMeasure_real_commonNonAdjCount_le_one_sub_mul_le_exp p huv
      hδ').trans (Real.exp_le_exp.mpr ?_)
    have hprod_eq : m * δ' = (m - μ_low) + μ_low * δ := by
      dsimp only [δ']
      field_simp [hm_pos.ne']
      ring
    have hident : (m * δ') ^ 2 - m * (μ_low * δ ^ 2) =
        (m - μ_low) * ((m - μ_low) + μ_low * δ * (2 - δ)) := by
      rw [hprod_eq]
      ring
    have hnonneg : 0 ≤ (m - μ_low) * ((m - μ_low) + μ_low * δ * (2 - δ)) :=
      mul_nonneg (sub_nonneg.mpr hlow)
        (add_nonneg (sub_nonneg.mpr hlow)
          (mul_nonneg (mul_nonneg hμ_pos.le hδ0) (by linarith)))
    have hmul_sq : m * (μ_low * δ ^ 2) ≤ m * (m * δ' ^ 2) := by nlinarith [hident, hnonneg]
    have hsq : μ_low * δ ^ 2 ≤ m * δ' ^ 2 := le_of_mul_le_mul_left hmul_sq hm_pos
    have hpos_sq : 0 ≤ μ_low * δ ^ 2 := mul_nonneg hμ_pos.le (sq_nonneg δ)
    linarith

/-- **Dominated strict lower-tail `δ ^ 2 / 4` Chernoff bound (`<`) for `commonNonAdjCount`** under
`inhomogeneousRandomMeasure V p` when `u ≠ v`, `μ_low ≤ E[commonNonAdjCount u v]`, and
`0 ≤ δ ≤ 1`. -/
theorem inhomogeneousRandomMeasure_real_commonNonAdjCount_lt_le_exp
    {V : Type*} [Fintype V] [DecidableEq V] (p : Sym2 V → unitInterval)
    {u v : V} (huv : u ≠ v) {μ_low δ : ℝ}
    (hlow :
      μ_low ≤
        ∑ z ∈ (Finset.univ.erase u).erase v,
          (1 - (p s(u, z) : ℝ)) * (1 - (p s(v, z) : ℝ)))
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    (inhomogeneousRandomMeasure V p).real
        {G : SimpleGraph V | (commonNonAdjCount u v G : ℝ) < (1 - δ) * μ_low} ≤
      Real.exp (-μ_low * δ ^ 2 / 4) := by
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans
    (inhomogeneousRandomMeasure_real_commonNonAdjCount_le_le_exp p huv hlow hδ0 hδ1)
  intro G hG
  simp only [Set.mem_ofPred_eq] at hG ⊢
  exact le_of_lt hG

/-- **Global union bound on minimum common non-neighbour counts** across all unordered pairs of
distinct vertices `u ≠ v` in `V`. -/
theorem inhomogeneousRandomMeasure_real_exists_commonNonAdjCount_lt_le
    {V : Type*} [Fintype V] [DecidableEq V] (p : Sym2 V → unitInterval)
    {μ_low δ : ℝ}
    (hlow : ∀ u v : V, u ≠ v →
      μ_low ≤
        ∑ z ∈ (Finset.univ.erase u).erase v,
          (1 - (p s(u, z) : ℝ)) * (1 - (p s(v, z) : ℝ)))
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    (inhomogeneousRandomMeasure V p).real
        {G : SimpleGraph V |
          ∃ u v : V, u ≠ v ∧ (commonNonAdjCount u v G : ℝ) < (1 - δ) * μ_low} ≤
      ((Fintype.card V).choose 2 : ℝ) * Real.exp (-μ_low * δ ^ 2 / 4) := by
  let cnt : SimpleGraph V → Sym2 V → ℕ := fun G ↦
    Sym2.lift ⟨fun u v ↦ commonNonAdjCount u v G, fun u v ↦ commonNonAdjCount_comm u v G⟩
  have hsub : {G : SimpleGraph V |
        ∃ u v : V, u ≠ v ∧ (commonNonAdjCount u v G : ℝ) < (1 - δ) * μ_low} ⊆
      ⋃ e ∈ nonDiagSym2Finset V, {G : SimpleGraph V | (cnt G e : ℝ) < (1 - δ) * μ_low} := by
    rintro G ⟨u, v, huv, hlt⟩
    exact Set.mem_biUnion
      (mem_nonDiagSym2Finset_iff.mpr (Sym2.mk_isDiag_iff.not.mpr huv)) hlt
  calc (inhomogeneousRandomMeasure V p).real
          {G : SimpleGraph V |
            ∃ u v : V, u ≠ v ∧ (commonNonAdjCount u v G : ℝ) < (1 - δ) * μ_low}
      ≤ (inhomogeneousRandomMeasure V p).real
          (⋃ e ∈ nonDiagSym2Finset V,
            {G : SimpleGraph V | (cnt G e : ℝ) < (1 - δ) * μ_low}) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ e ∈ nonDiagSym2Finset V,
          (inhomogeneousRandomMeasure V p).real
            {G : SimpleGraph V | (cnt G e : ℝ) < (1 - δ) * μ_low} :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _e ∈ nonDiagSym2Finset V, Real.exp (-μ_low * δ ^ 2 / 4) := by
        refine Finset.sum_le_sum fun e he ↦ ?_
        induction e using Sym2.ind with | _ u v =>
        have huv : u ≠ v := Sym2.mk_isDiag_iff.not.mp (mem_nonDiagSym2Finset_iff.mp he)
        exact inhomogeneousRandomMeasure_real_commonNonAdjCount_lt_le_exp p huv (hlow u v huv)
          hδ0 hδ1
    _ = ((Fintype.card V).choose 2 : ℝ) * Real.exp (-μ_low * δ ^ 2 / 4) := by
        rw [Finset.sum_const, card_nonDiagSym2Finset, nsmul_eq_mul]

end CommonNonAdj

/-! ### 4. Isolated-vertex probability and disconnection lower bound -/

section IsolatedAndConnectivity

/-- **Exact isolated-vertex probability** under `inhomogeneousRandomMeasure V p`: for any vertex
`u : V`, `(inhomogeneousRandomMeasure V p).real {G | G.IsIsolated u} = ∏_{v ≠ u} (1 - p s(u, v))`.
-/
theorem inhomogeneousRandomMeasure_real_isIsolated {V : Type*} [Fintype V] [DecidableEq V]
    (p : Sym2 V → unitInterval) (u : V) :
    (inhomogeneousRandomMeasure V p).real {G : SimpleGraph V | G.IsIsolated u} =
      ∏ v ∈ Finset.univ.erase u, (1 - (p s(u, v) : ℝ)) := by
  let B : Finset (Sym2 V) := (Finset.univ.erase u).image fun v ↦ s(u, v)
  have hB : ∀ e ∈ B, ¬ e.IsDiag := by
    intro e he
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp he
    exact Sym2.mk_isDiag_iff.not.mpr (Finset.mem_erase.mp hv).1.symm
  have hinj : Set.InjOn (fun v : V ↦ s(u, v)) (Finset.univ.erase u : Set V) := by
    intro v₁ _ v₂ hv₂ h
    rcases Sym2.eq_iff.mp h with ⟨_, hv⟩ | ⟨hu, _⟩
    · exact hv
    · exact False.elim ((Finset.mem_erase.mp hv₂).1 hu.symm)
  have heq : {G : SimpleGraph V | G.IsIsolated u} =
      {G : SimpleGraph V |
        (∀ e ∈ (∅ : Finset (Sym2 V)), e ∈ G.edgeSet) ∧ (∀ e ∈ B, e ∉ G.edgeSet)} := by
    ext G
    simp only [Set.mem_ofPred_eq, Finset.notMem_empty, IsEmpty.forall_iff, implies_true, true_and,
      B, Finset.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
      Finset.mem_erase, Finset.mem_univ, and_true, mem_edgeSet]
    refine ⟨fun h v _ ↦ h v, fun h v hadj ↦ h v (G.ne_of_adj hadj).symm hadj⟩
  have hcyl := inhomogeneousRandomMeasure_cylinder (V := V) p (A := ∅) (B := B)
    (fun _ h ↦ (Finset.notMem_empty _ h).elim) hB (Finset.disjoint_empty_left B)
  have hnn : 0 ≤ ∏ e ∈ B, (1 - (p e : ℝ)) :=
    Finset.prod_nonneg fun e _ ↦ sub_nonneg.mpr (p e).property.2
  rw [heq, measureReal_def, hcyl, Finset.prod_empty, one_mul, ENNReal.toReal_ofReal hnn,
    Finset.prod_image hinj]

/-- **Isolated-vertex disconnection lower bound**: on any finite vertex type `V` with
`2 ≤ Fintype.card V`, for every vertex `u : V`,
`∏_{v ≠ u} (1 - p s(u, v)) ≤ (inhomogeneousRandomMeasure V p).real {G | ¬ G.Connected}`. -/
theorem prod_one_sub_le_inhomogeneousRandomMeasure_real_not_connected
    {V : Type*} [Fintype V] [DecidableEq V] (hV : 2 ≤ Fintype.card V)
    (p : Sym2 V → unitInterval) (u : V) :
    (∏ v ∈ Finset.univ.erase u, (1 - (p s(u, v) : ℝ))) ≤
      (inhomogeneousRandomMeasure V p).real {G : SimpleGraph V | ¬ G.Connected} := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  rw [← inhomogeneousRandomMeasure_real_isIsolated p u]
  refine measureReal_mono (fun G hiso hconn ↦ ?_) (measure_ne_top _ _)
  exact hconn.preconnected.not_isIsolated u hiso

end IsolatedAndConnectivity

/-! ### 5. Non-homogeneous three-vertex concentration and isolation benchmark -/

section Witnesses

/-- Concrete `[Nontrivial]` three-vertex inhomogeneous random graph witness on `Fin 3` with pairwise
distinct off-diagonal edge probabilities `(1 / 8, 1 / 4, 3 / 8)`, certifying distinct vertex degree
expectations `(3 / 8, 1 / 2, 5 / 8)`, total edge expectation `3 / 4`, a strictly positive linear
common-non-neighbour lower bound `0 < 1 / 8 ≤ 15 / 32`, isolated-vertex and disconnection bounds
`21 / 32`, and nontrivial `< 1` Chernoff tail bounds. -/
theorem exists_nontrivial_inhomogeneousRandomMeasure_concentration_witness :
    ∃ p : Sym2 (Fin 3) → unitInterval,
      (∀ p₀ : unitInterval, inhomogeneousRandomMeasure (Fin 3) p ≠ G(Fin 3, p₀)) ∧
      ∫ G, ((G.neighborSet 0).ncard : ℝ) ∂(inhomogeneousRandomMeasure (Fin 3) p) = 3 / 8 ∧
      ∫ G, ((G.neighborSet 1).ncard : ℝ) ∂(inhomogeneousRandomMeasure (Fin 3) p) = 1 / 2 ∧
      ∫ G, ((G.neighborSet 2).ncard : ℝ) ∂(inhomogeneousRandomMeasure (Fin 3) p) = 5 / 8 ∧
      ∫ G, (G.edgeSet.ncard : ℝ) ∂(inhomogeneousRandomMeasure (Fin 3) p) = 3 / 4 ∧
      ∫ G, (commonNonAdjCount 0 1 G : ℝ) ∂(inhomogeneousRandomMeasure (Fin 3) p) = 15 / 32 ∧
      (inhomogeneousRandomMeasure (Fin 3) p).real {G | G.IsIsolated 0} = 21 / 32 ∧
      (21 / 32 : ℝ) ≤ (inhomogeneousRandomMeasure (Fin 3) p).real {G | ¬ G.Connected} ∧
      (inhomogeneousRandomMeasure (Fin 3) p).real
          {G : SimpleGraph (Fin 3) | (5 / 4 : ℝ) < ((G.neighborSet 0).ncard : ℝ)} < 1 ∧
      (inhomogeneousRandomMeasure (Fin 3) p).real
          {G : SimpleGraph (Fin 3) | (commonNonAdjCount 0 1 G : ℝ) < 1 / 16} < 1 := by
  let p01 : unitInterval := ⟨1 / 8, by norm_num, by norm_num⟩
  let p02 : unitInterval := ⟨1 / 4, by norm_num, by norm_num⟩
  let p12 : unitInterval := ⟨3 / 8, by norm_num, by norm_num⟩
  let p : Sym2 (Fin 3) → unitInterval := fun e ↦
    if e = s((0 : Fin 3), 1) then p01
    else if e = s((0 : Fin 3), 2) then p02
    else if e = s((1 : Fin 3), 2) then p12
    else 0
  have hp01 : (p s((0 : Fin 3), 1) : ℝ) = 1 / 8 := by simp [p, p01]
  have hp02 : (p s((0 : Fin 3), 2) : ℝ) = 1 / 4 := by
    simp [p, p02, show s((0 : Fin 3), 2) ≠ s((0 : Fin 3), 1) by decide]
  have hp12 : (p s((1 : Fin 3), 2) : ℝ) = 3 / 8 := by
    simp [p, p12, show s((1 : Fin 3), 2) ≠ s((0 : Fin 3), 1) by decide,
      show s((1 : Fin 3), 2) ≠ s((0 : Fin 3), 2) by decide]
  have hsum0 : ∑ v ∈ Finset.univ.erase (0 : Fin 3), (p s(0, v) : ℝ) = 3 / 8 := by
    rw [show Finset.univ.erase (0 : Fin 3) = {1, 2} by decide, Finset.sum_pair (by decide),
      hp01, hp02]
    norm_num
  have hnonadj : ∑ z ∈ (Finset.univ.erase (0 : Fin 3)).erase 1,
      (1 - (p s(0, z) : ℝ)) * (1 - (p s(1, z) : ℝ)) = 15 / 32 := by
    rw [show (Finset.univ.erase (0 : Fin 3)).erase 1 = {2} by decide, Finset.sum_singleton,
      hp02, hp12]
    norm_num
  have hprod0 : ∏ v ∈ Finset.univ.erase (0 : Fin 3), (1 - (p s(0, v) : ℝ)) = 21 / 32 := by
    rw [show Finset.univ.erase (0 : Fin 3) = {1, 2} by decide, Finset.prod_pair (by decide),
      hp01, hp02]
    norm_num
  refine ⟨p, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p₀ hEq
    have h01 : ¬ (s((0 : Fin 3), 1)).IsDiag := by decide
    have h02 : ¬ (s((0 : Fin 3), 2)).IsDiag := by decide
    have hm1 := congrArg (fun μ : Measure (SimpleGraph (Fin 3)) ↦
      μ.real {G : SimpleGraph (Fin 3) | s((0 : Fin 3), 1) ∈ G.edgeSet}) hEq
    have hm2 := congrArg (fun μ : Measure (SimpleGraph (Fin 3)) ↦
      μ.real {G : SimpleGraph (Fin 3) | s((0 : Fin 3), 2) ∈ G.edgeSet}) hEq
    rw [← inhomogeneousRandomMeasure_const_eq_binomialRandom,
      inhomogeneousRandomMeasure_real_edge_mem p h01,
      inhomogeneousRandomMeasure_real_edge_mem (fun _ ↦ p₀) h01] at hm1
    rw [← inhomogeneousRandomMeasure_const_eq_binomialRandom,
      inhomogeneousRandomMeasure_real_edge_mem p h02,
      inhomogeneousRandomMeasure_real_edge_mem (fun _ ↦ p₀) h02] at hm2
    linarith [hm1.trans hm2.symm, hp01, hp02]
  · exact (integral_ncard_neighborSet_inhomogeneousRandomMeasure p 0).trans hsum0
  · rw [integral_ncard_neighborSet_inhomogeneousRandomMeasure,
      show Finset.univ.erase (1 : Fin 3) = {0, 2} by decide, Finset.sum_pair (by decide),
      show s((1 : Fin 3), 0) = s((0 : Fin 3), 1) from Sym2.eq_swap, hp01, hp12]
    norm_num
  · rw [integral_ncard_neighborSet_inhomogeneousRandomMeasure,
      show Finset.univ.erase (2 : Fin 3) = {0, 1} by decide, Finset.sum_pair (by decide),
      show s((2 : Fin 3), 0) = s((0 : Fin 3), 2) from Sym2.eq_swap,
      show s((2 : Fin 3), 1) = s((1 : Fin 3), 2) from Sym2.eq_swap, hp02, hp12]
    norm_num
  · have hnd : nonDiagSym2Finset (Fin 3) = {s(0, 1), s(0, 2), s(1, 2)} := by
      ext e; rw [mem_nonDiagSym2Finset_iff]; revert e; decide
    rw [integral_ncard_edgeSet_inhomogeneousRandomMeasure, hnd, Finset.sum_insert (by decide),
      Finset.sum_pair (by decide), hp01, hp02, hp12]
    norm_num
  · exact (integral_commonNonAdjCount_inhomogeneousRandomMeasure p (by decide)).trans hnonadj
  · exact (inhomogeneousRandomMeasure_real_isIsolated p 0).trans hprod0
  · exact hprod0 ▸ prod_one_sub_le_inhomogeneousRandomMeasure_real_not_connected
      (by rw [Fintype.card_fin]; omega) p 0
  · have hbound := inhomogeneousRandomMeasure_real_ncard_neighborSet_gt_le_exp p 0
      (μ_low := 3 / 8) (μ_up := 5 / 8) (δ := 1)
      (by linarith) (by linarith) (by norm_num) (by norm_num)
    rw [show (1 + (1 : ℝ)) * (5 / 8) = 5 / 4 by norm_num] at hbound
    exact hbound.trans_lt (Real.exp_lt_one_iff.mpr (by norm_num))
  · have hbound := inhomogeneousRandomMeasure_real_commonNonAdjCount_lt_le_exp p
      (u := (0 : Fin 3)) (v := 1) (by decide) (μ_low := 1 / 8) (δ := 1 / 2)
      (by linarith) (by norm_num) (by norm_num)
    rw [show (1 - (1 / 2 : ℝ)) * (1 / 8) = 1 / 16 by norm_num] at hbound
    exact hbound.trans_lt (Real.exp_lt_one_iff.mpr (by norm_num))

end Witnesses

end SimpleGraph
