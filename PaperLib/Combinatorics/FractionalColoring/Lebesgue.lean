module

public import PaperLib.Combinatorics.FractionalColoring.HallRatio
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Topology.Order.IntermediateValue

/-!
# Lebesgue-Measurable Fractional Colorings of Finite Simple Graphs

This module develops the Lebesgue-measurable formulation of fractional vertex colorings on `ℝ` and
establishes its exact equivalence with the linear-programming weight formulation
`SimpleGraph.fractionalChromaticNumber`. It also derives scaled lower-measure bounds, disjoint-sum
and clique bounds, and exact values on complete bipartite graphs.

## Main declarations

- **Measurable fractional colorings**: `SimpleGraph.IsMeasurableFractionalColoring`,
  `SimpleGraph.isMeasurableFractionalColoring_def`,
  `SimpleGraph.IsMeasurableFractionalColoring.mono`,
  `SimpleGraph.IsMeasurableFractionalColoring.comp_hom`,
  `SimpleGraph.IsMeasurableFractionalColoring.comp_equiv`,
  `SimpleGraph.IsMeasurableFractionalColoring.volume_iUnion_le_card`,
  `SimpleGraph.IsMeasurableFractionalColoring.volume_iUnion_ne_top`,
  `SimpleGraph.measurableFractionalChromaticNumber`,
  `SimpleGraph.measurableFractionalChromaticNumber_def`,
  `SimpleGraph.measurableFractionalChromaticNumber_nonneg`.
- **Venn-atom LP extraction (`χ_f ≤ χ_{f,μ}` and scaled bounds)**:
  `SimpleGraph.fractionalChromaticNumber_le_toReal_volume_iUnion`,
  `SimpleGraph.fractionalChromaticNumber_le_of_volume_iUnion_le`,
  `SimpleGraph.fractionalChromaticNumber_le_of_scaled`,
  `SimpleGraph.IsMeasurableFractionalColoring.fractionalChromaticNumber_le`.
- **Interval packing and equivalence (`χ_{f,μ} = χ_f`)**:
  `SimpleGraph.IsFractionalColoring.exists_isMeasurableFractionalColoring_subset_Ioo`,
  `SimpleGraph.exists_isMeasurableFractionalColoring_subset_Ioo`,
  `SimpleGraph.exists_isMeasurableFractionalColoring_eq_fractionalChromaticNumber`,
  `SimpleGraph.fractionalChromaticNumber_le_measurableFractionalChromaticNumber`,
  `SimpleGraph.measurableFractionalChromaticNumber_eq_fractionalChromaticNumber`.
- **Cliques, disjoint sums, and complete bipartite graphs**:
  `SimpleGraph.IsNClique.le_fractionalChromaticNumber`,
  `SimpleGraph.cliqueNum_le_fractionalChromaticNumber`,
  `SimpleGraph.measurableFractionalChromaticNumber_sum`,
  `SimpleGraph.fractionalChromaticNumber_completeBipartiteGraph`.
- **Nontrivial witnesses**: `SimpleGraph.measurableFractionalChromaticNumber_cycleGraph_five`,
  `SimpleGraph.fractionalChromaticNumber_completeBipartiteGraph_fin_two_three`,
  `SimpleGraph.fractionalChromaticNumber_top_fin_two_sum_top_fin_three`, and
  `SimpleGraph.exists_isMeasurableFractionalColoring_and_not_top_fin_two`.

## References

* Peter Bradshaw, *Fractional colorings of partial $t$-trees with no large clique*,
  arXiv:2302.09028 (2023) (source licensed under CC0 1.0).
-/

@[expose] public section

open MeasureTheory

namespace SimpleGraph

/-! ### 1. Measurable Fractional Colorings -/

section MeasurableColorings

/-- A measurable fractional coloring of a simple graph `G` assigns to each vertex `v` a
Lebesgue-measurable subset `φ v ⊆ ℝ` of Lebesgue measure `1` such that adjacent vertices receive
disjoint color sets. -/
def IsMeasurableFractionalColoring {V : Type*} (G : SimpleGraph V) (φ : V → Set ℝ) : Prop :=
  (∀ v : V, MeasurableSet (φ v) ∧ volume (φ v) = 1) ∧
    ∀ ⦃u v : V⦄, G.Adj u v → Disjoint (φ u) (φ v)

theorem isMeasurableFractionalColoring_def {V : Type*} (G : SimpleGraph V) (φ : V → Set ℝ) :
    G.IsMeasurableFractionalColoring φ ↔
      (∀ v : V, MeasurableSet (φ v) ∧ volume (φ v) = 1) ∧
        ∀ ⦃u v : V⦄, G.Adj u v → Disjoint (φ u) (φ v) :=
  Iff.rfl

theorem IsMeasurableFractionalColoring.measurableSet {V : Type*} {G : SimpleGraph V}
    {φ : V → Set ℝ} (hφ : G.IsMeasurableFractionalColoring φ) (v : V) :
    MeasurableSet (φ v) :=
  (hφ.1 v).1

theorem IsMeasurableFractionalColoring.volume_eq_one {V : Type*} {G : SimpleGraph V}
    {φ : V → Set ℝ} (hφ : G.IsMeasurableFractionalColoring φ) (v : V) :
    volume (φ v) = 1 :=
  (hφ.1 v).2

theorem IsMeasurableFractionalColoring.disjoint_of_adj {V : Type*} {G : SimpleGraph V}
    {φ : V → Set ℝ} (hφ : G.IsMeasurableFractionalColoring φ) {u v : V} (hadj : G.Adj u v) :
    Disjoint (φ u) (φ v) :=
  hφ.2 hadj

/-- Passing to a spanning subgraph preserves measurable fractional colorings. -/
theorem IsMeasurableFractionalColoring.mono {V : Type*} {G₁ G₂ : SimpleGraph V}
    (hle : G₁ ≤ G₂) {φ : V → Set ℝ} (hφ : G₂.IsMeasurableFractionalColoring φ) :
    G₁.IsMeasurableFractionalColoring φ :=
  ⟨hφ.1, fun _ _ hadj ↦ hφ.2 (hle hadj)⟩

/-- Pulling back a measurable fractional coloring along a graph homomorphism preserves validity. -/
theorem IsMeasurableFractionalColoring.comp_hom {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} (f : G₁ →g G₂) {φ : V₂ → Set ℝ}
    (hφ : G₂.IsMeasurableFractionalColoring φ) :
    G₁.IsMeasurableFractionalColoring (fun v ↦ φ (f v)) :=
  ⟨fun v ↦ hφ.1 (f v), fun _ _ hadj ↦ hφ.2 (f.map_adj hadj)⟩

/-- Pulling back a measurable fractional coloring along a graph isomorphism preserves validity. -/
theorem IsMeasurableFractionalColoring.comp_equiv {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} (e : G₁ ≃g G₂) {φ : V₂ → Set ℝ} :
    G₁.IsMeasurableFractionalColoring (fun v ↦ φ (e v)) ↔
      G₂.IsMeasurableFractionalColoring φ :=
  ⟨fun h ↦ by
    have h' := h.comp_hom e.symm.toHom
    simpa [Function.comp] using h',
    fun h ↦ h.comp_hom e.toHom⟩

/-- For a measurable fractional coloring `φ` of a finite graph, the union of all color sets has
Lebesgue measure at most the number of vertices. -/
theorem IsMeasurableFractionalColoring.volume_iUnion_le_card {V : Type*} [Fintype V]
    {G : SimpleGraph V} {φ : V → Set ℝ} (hφ : G.IsMeasurableFractionalColoring φ) :
    volume (⋃ v : V, φ v) ≤ (Fintype.card V : ENNReal) := by
  calc
    volume (⋃ v : V, φ v) ≤ ∑ v : V, volume (φ v) := measure_iUnion_fintype_le volume φ
    _ = ∑ _v : V, (1 : ENNReal) := Finset.sum_congr rfl fun v _ ↦ hφ.volume_eq_one v
    _ = (Fintype.card V : ENNReal) := by simp

/-- For a measurable fractional coloring `φ` of a finite graph, the union of all color sets has
finite Lebesgue measure. -/
theorem IsMeasurableFractionalColoring.volume_iUnion_ne_top {V : Type*} [Finite V]
    {G : SimpleGraph V} {φ : V → Set ℝ} (hφ : G.IsMeasurableFractionalColoring φ) :
    volume (⋃ v : V, φ v) ≠ ⊤ := by
  have := Fintype.ofFinite V
  exact (hφ.volume_iUnion_le_card.trans_lt (ENNReal.natCast_lt_top (Fintype.card V))).ne

/-- The Lebesgue-measurable fractional chromatic number of a simple graph `G`: the infimum of the
Lebesgue measure of the total color set over all measurable fractional colorings of `G` whose total
color union has finite measure. -/
noncomputable def measurableFractionalChromaticNumber {V : Type*} (G : SimpleGraph V) : ℝ :=
  sInf {k : ℝ | ∃ φ : V → Set ℝ, G.IsMeasurableFractionalColoring φ ∧
    volume (⋃ v : V, φ v) ≠ ⊤ ∧ (volume (⋃ v : V, φ v)).toReal = k}

theorem measurableFractionalChromaticNumber_def {V : Type*} (G : SimpleGraph V) :
    G.measurableFractionalChromaticNumber =
      sInf {k : ℝ | ∃ φ : V → Set ℝ, G.IsMeasurableFractionalColoring φ ∧
        volume (⋃ v : V, φ v) ≠ ⊤ ∧ (volume (⋃ v : V, φ v)).toReal = k} :=
  rfl

/-- The Lebesgue-measurable fractional chromatic number is always nonnegative. -/
theorem measurableFractionalChromaticNumber_nonneg {V : Type*} (G : SimpleGraph V) :
    0 ≤ G.measurableFractionalChromaticNumber := by
  refine Real.sInf_nonneg ?_
  rintro k ⟨φ, _, _, rfl⟩
  exact ENNReal.toReal_nonneg

end MeasurableColorings

/-! ### 2. Venn-Atom Extraction (`χ_f ≤ χ_{f,μ}` and Scaled Bounds) -/

section VennAtoms

variable {V : Type*} [Fintype V]

private noncomputable def vennAtom [DecidableEq V] (φ : V → Set ℝ) (S : Finset V) : Set ℝ :=
  (⋂ v ∈ S, φ v) ∩ (⋂ v ∈ Finset.univ \ S, (φ v)ᶜ)

private lemma measurableSet_vennAtom [DecidableEq V] {φ : V → Set ℝ}
    (hmeas : ∀ v : V, MeasurableSet (φ v)) (S : Finset V) :
    MeasurableSet (vennAtom φ S) := by
  refine MeasurableSet.inter (Finset.measurableSet_biInter S fun v _ ↦ hmeas v)
    (Finset.measurableSet_biInter (Finset.univ \ S) fun v _ ↦ (hmeas v).compl)

private lemma vennAtom_pairwiseDisjoint [DecidableEq V] (φ : V → Set ℝ) :
    Set.PairwiseDisjoint (Set.univ : Set (Finset V)) (vennAtom φ) := by
  intro S₁ _ S₂ _ hne
  change Disjoint (vennAtom φ S₁) (vennAtom φ S₂)
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  have hdiff : ∃ v : V, (v ∈ S₁ ∧ v ∉ S₂) ∨ (v ∈ S₂ ∧ v ∉ S₁) := by
    by_contra hall
    push Not at hall
    apply hne
    ext v
    have hv := hall v
    tauto
  rcases hdiff with ⟨v, ⟨hv₁, hv₂⟩ | ⟨hv₂, hv₁⟩⟩
  · have hmem : x ∈ φ v := Set.mem_iInter₂.mp hx₁.1 v hv₁
    have hnot : x ∈ (φ v)ᶜ :=
      Set.mem_iInter₂.mp hx₂.2 v (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv₂⟩)
    exact hnot hmem
  · have hmem : x ∈ φ v := Set.mem_iInter₂.mp hx₂.1 v hv₂
    have hnot : x ∈ (φ v)ᶜ :=
      Set.mem_iInter₂.mp hx₁.2 v (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv₁⟩)
    exact hnot hmem

private lemma vennAtom_subset_of_mem [DecidableEq V] (φ : V → Set ℝ) {S : Finset V} {v : V}
    (hv : v ∈ S) : vennAtom φ S ⊆ φ v := fun _ hx ↦
  Set.mem_iInter₂.mp hx.1 v hv

private lemma iUnion_eq_biUnion_vennAtom [DecidableEq V] (φ : V → Set ℝ)
    [DecidablePred fun x : Finset V ↦ x.Nonempty] :
    (⋃ v : V, φ v) = ⋃ S ∈ Finset.univ.filter Finset.Nonempty, vennAtom φ S := by
  classical
  ext x
  simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨v₀, hv₀⟩
    refine ⟨Finset.univ.filter (fun v : V ↦ x ∈ φ v), ⟨v₀, Finset.mem_filter.mpr
      ⟨Finset.mem_univ v₀, hv₀⟩⟩, ?_⟩
    refine ⟨Set.mem_iInter₂.mpr fun v hv ↦ (Finset.mem_filter.mp hv).2,
      Set.mem_iInter₂.mpr fun v hv ↦ ?_⟩
    simpa [Finset.mem_sdiff] using hv
  · rintro ⟨S, ⟨v₀, hv₀⟩, hxS⟩
    exact ⟨v₀, vennAtom_subset_of_mem φ hv₀ hxS⟩

private lemma apply_eq_biUnion_vennAtom [DecidableEq V] (φ : V → Set ℝ) (v : V)
    [DecidablePred fun S : Finset V ↦ v ∈ S] :
    φ v = ⋃ S ∈ Finset.univ.filter (fun S : Finset V ↦ v ∈ S), vennAtom φ S := by
  classical
  ext x
  simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hv
    refine ⟨Finset.univ.filter (fun w : V ↦ x ∈ φ w), Finset.mem_filter.mpr
      ⟨Finset.mem_univ v, hv⟩, ?_⟩
    refine ⟨Set.mem_iInter₂.mpr fun w hw ↦ (Finset.mem_filter.mp hw).2,
      Set.mem_iInter₂.mpr fun w hw ↦ ?_⟩
    simpa [Finset.mem_sdiff] using hw
  · rintro ⟨S, hvS, hxS⟩
    exact vennAtom_subset_of_mem φ hvS hxS

private lemma volume_vennAtom_eq_zero_of_not_isIndepSet [DecidableEq V] {G : SimpleGraph V}
    {φ : V → Set ℝ} (hadj : ∀ ⦃u v : V⦄, G.Adj u v → Disjoint (φ u) (φ v))
    {S : Finset V} (hS : ¬ G.IsIndepSet (S : Set V)) :
    volume (vennAtom φ S) = 0 := by
  have hempty : vennAtom φ S = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro x hx
    unfold IsIndepSet Set.Pairwise at hS
    push Not at hS
    obtain ⟨u, hu, w, hw, _, huw⟩ := hS
    exact (Set.disjoint_left.mp (hadj huw)) (vennAtom_subset_of_mem φ hu hx)
      (vennAtom_subset_of_mem φ hw hx)
  rw [hempty, measure_empty]

private lemma fractionalChromaticNumber_le_inv_mul_toReal_of_meas
    {G : SimpleGraph V} {φ : V → Set ℝ} {a : ℝ} (ha : 0 < a)
    (hmeas : ∀ v : V, MeasurableSet (φ v))
    (hvol : ∀ v : V, ENNReal.ofReal a ≤ volume (φ v))
    (hadj : ∀ ⦃u v : V⦄, G.Adj u v → Disjoint (φ u) (φ v))
    (hfin : volume (⋃ v : V, φ v) ≠ ⊤) :
    G.fractionalChromaticNumber ≤ a⁻¹ * (volume (⋃ v : V, φ v)).toReal := by
  classical
  let γ : Finset V → ℝ := fun S ↦
    if S ∈ G.indepSets ∧ S.Nonempty then a⁻¹ * (volume (vennAtom φ S)).toReal else 0
  have hfin_atom : ∀ S : Finset V, S.Nonempty → volume (vennAtom φ S) ≠ ⊤ := by
    rintro S ⟨v₀, hv₀⟩
    have hle : volume (vennAtom φ S) ≤ volume (⋃ v : V, φ v) :=
      measure_mono ((vennAtom_subset_of_mem φ hv₀).trans (Set.subset_iUnion φ v₀))
    exact (hle.trans_lt hfin.lt_top).ne
  have hγ_nonneg : ∀ S ∈ G.indepSets, 0 ≤ γ S := fun S _ ↦ by
    dsimp [γ]
    split_ifs
    · exact mul_nonneg (inv_nonneg.mpr ha.le) ENNReal.toReal_nonneg
    · exact le_rfl
  have hγ_vw : ∀ v : V, 1 ≤ G.vertexWeight γ v := fun v ↦ by
    have hpart := apply_eq_biUnion_vennAtom φ v
    have hvol_eq : volume (φ v) =
        ∑ S ∈ Finset.univ.filter (fun S : Finset V ↦ v ∈ S), volume (vennAtom φ S) := by
      rw [hpart]
      exact measure_biUnion_finset
        ((vennAtom_pairwiseDisjoint φ).subset (Set.subset_univ _))
        fun S _ ↦ measurableSet_vennAtom hmeas S
    let fam := (Set.toFinite {S : Finset V | G.IsIndepSet (S : Set V) ∧ v ∈ S}).toFinset
    have hvol_indep : volume (φ v) = ∑ S ∈ fam, volume (vennAtom φ S) := by
      rw [hvol_eq]
      symm
      refine Finset.sum_subset (fun S hS ↦ ?_) (fun S hS hnot ↦ ?_)
      · rw [Set.Finite.mem_toFinset] at hS
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ S, hS.2⟩
      · have hvS : v ∈ S := (Finset.mem_filter.mp hS).2
        have hnot_indep : ¬ G.IsIndepSet (S : Set V) := fun hind ↦
          hnot ((Set.Finite.mem_toFinset _).mpr ⟨hind, hvS⟩)
        exact volume_vennAtom_eq_zero_of_not_isIndepSet hadj hnot_indep
    have hφv_ne_top : volume (φ v) ≠ ⊤ :=
      ((measure_mono (Set.subset_iUnion φ v)).trans_lt hfin.lt_top).ne
    have hvw_eq : G.vertexWeight γ v = a⁻¹ * (volume (φ v)).toReal := by
      rw [vertexWeight_def]
      change ∑ S ∈ fam, γ S = _
      rw [hvol_indep, ENNReal.toReal_sum]
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun S hS ↦ ?_
        rw [Set.Finite.mem_toFinset] at hS
        have hne : S.Nonempty := ⟨v, hS.2⟩
        simp [γ, hS.1, hne]
      · intro S hS
        rw [Set.Finite.mem_toFinset] at hS
        exact hfin_atom S ⟨v, hS.2⟩
    have ha_le_toReal : a ≤ (volume (φ v)).toReal :=
      (ENNReal.ofReal_le_iff_le_toReal hφv_ne_top).mp (hvol v)
    rw [hvw_eq]
    calc
      (1 : ℝ) = a⁻¹ * a := (inv_mul_cancel₀ ha.ne').symm
      _ ≤ a⁻¹ * (volume (φ v)).toReal :=
        mul_le_mul_of_nonneg_left ha_le_toReal (inv_nonneg.mpr ha.le)
  have htot_eq : G.totalWeight γ = a⁻¹ * (volume (⋃ v : V, φ v)).toReal := by
    have hunion := iUnion_eq_biUnion_vennAtom φ
    have hvol_eq : volume (⋃ v : V, φ v) =
        ∑ S ∈ Finset.univ.filter Finset.Nonempty, volume (vennAtom φ S) := by
      rw [hunion]
      exact measure_biUnion_finset
        ((vennAtom_pairwiseDisjoint φ).subset (Set.subset_univ _))
        fun S _ ↦ measurableSet_vennAtom hmeas S
    have hvol_indep : volume (⋃ v : V, φ v) =
        ∑ S ∈ G.indepSets.filter Finset.Nonempty, volume (vennAtom φ S) := by
      rw [hvol_eq]
      symm
      refine Finset.sum_subset (fun S hS ↦ ?_) (fun S hS hnot ↦ ?_)
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ S, (Finset.mem_filter.mp hS).2⟩
      · have hne : S.Nonempty := (Finset.mem_filter.mp hS).2
        have hnot_indep : ¬ G.IsIndepSet (S : Set V) := fun hind ↦
          hnot (Finset.mem_filter.mpr ⟨mem_indepSets_iff.mpr hind, hne⟩)
        exact volume_vennAtom_eq_zero_of_not_isIndepSet hadj hnot_indep
    rw [totalWeight_def]
    have hsum_filter : ∑ S ∈ G.indepSets, γ S =
        ∑ S ∈ G.indepSets.filter Finset.Nonempty, a⁻¹ * (volume (vennAtom φ S)).toReal := by
      calc
        ∑ S ∈ G.indepSets, γ S =
            ∑ S ∈ G.indepSets, if S.Nonempty then a⁻¹ * (volume (vennAtom φ S)).toReal else 0 :=
          Finset.sum_congr rfl fun S hS ↦ by simp [γ, mem_indepSets_iff.mp hS]
        _ = ∑ S ∈ G.indepSets.filter Finset.Nonempty, a⁻¹ * (volume (vennAtom φ S)).toReal :=
          (Finset.sum_filter Finset.Nonempty _).symm
    rw [hsum_filter, hvol_indep, ENNReal.toReal_sum]
    · rw [Finset.mul_sum]
    · intro S hS
      exact hfin_atom S (Finset.mem_filter.mp hS).2
  exact (fractionalChromaticNumber_le_totalWeight ⟨hγ_nonneg, hγ_vw⟩).trans_eq htot_eq

/-- Any assignment of measurable sets of Lebesgue measure at least `1` with disjoint sets on
adjacent vertices and finite union measure upper-bounds `G.fractionalChromaticNumber`. -/
theorem fractionalChromaticNumber_le_toReal_volume_iUnion {G : SimpleGraph V}
    {φ : V → Set ℝ} (hmeas : ∀ v : V, MeasurableSet (φ v))
    (hvol : ∀ v : V, 1 ≤ volume (φ v))
    (hadj : ∀ ⦃u v : V⦄, G.Adj u v → Disjoint (φ u) (φ v))
    (hfin : volume (⋃ v : V, φ v) ≠ ⊤) :
    G.fractionalChromaticNumber ≤ (volume (⋃ v : V, φ v)).toReal := by
  have h := fractionalChromaticNumber_le_inv_mul_toReal_of_meas (G := G) (φ := φ)
    zero_lt_one hmeas (fun v ↦ by simpa using hvol v) hadj hfin
  simpa using h

/-- If measurable color sets of measure at least `1` cover adjacent vertices disjointly and have
union of Lebesgue measure at most `ENNReal.ofReal k` (`0 ≤ k`), then
`G.fractionalChromaticNumber ≤ k`. -/
theorem fractionalChromaticNumber_le_of_volume_iUnion_le {G : SimpleGraph V}
    {φ : V → Set ℝ} {k : ℝ} (hk : 0 ≤ k)
    (hmeas : ∀ v : V, MeasurableSet (φ v))
    (hvol : ∀ v : V, 1 ≤ volume (φ v))
    (hadj : ∀ ⦃u v : V⦄, G.Adj u v → Disjoint (φ u) (φ v))
    (hbound : volume (⋃ v : V, φ v) ≤ ENNReal.ofReal k) :
    G.fractionalChromaticNumber ≤ k :=
  (fractionalChromaticNumber_le_toReal_volume_iUnion hmeas hvol hadj
    (hbound.trans_lt ENNReal.ofReal_lt_top).ne).trans
    (ENNReal.toReal_le_of_le_ofReal hk hbound)

/-- **Scaled Venn-atom bound**: if measurable sets `S v` assigned to vertices of `G` satisfy
`volume (S v) ≥ ENNReal.ofReal c⁻¹` for `c > 0`, are disjoint across edges, and have union of
finite measure, then `G.fractionalChromaticNumber ≤ c * (volume (⋃ v, S v)).toReal`. -/
theorem fractionalChromaticNumber_le_of_scaled {G : SimpleGraph V}
    {S : V → Set ℝ} {c : ℝ} (hc : 0 < c)
    (hmeas : ∀ v : V, MeasurableSet (S v))
    (hvol : ∀ v : V, ENNReal.ofReal c⁻¹ ≤ volume (S v))
    (hadj : ∀ ⦃u v : V⦄, G.Adj u v → Disjoint (S u) (S v))
    (hfin : volume (⋃ v : V, S v) ≠ ⊤) :
    G.fractionalChromaticNumber ≤ c * (volume (⋃ v : V, S v)).toReal := by
  have h := fractionalChromaticNumber_le_inv_mul_toReal_of_meas (G := G) (φ := S)
    (inv_pos.mpr hc) hmeas hvol hadj hfin
  simpa [inv_inv] using h

/-- Every measurable fractional coloring upper-bounds the combinatorial fractional chromatic
number. -/
theorem IsMeasurableFractionalColoring.fractionalChromaticNumber_le {G : SimpleGraph V}
    {φ : V → Set ℝ} (hφ : G.IsMeasurableFractionalColoring φ) :
    G.fractionalChromaticNumber ≤ (volume (⋃ v : V, φ v)).toReal :=
  fractionalChromaticNumber_le_toReal_volume_iUnion hφ.measurableSet
    (fun v ↦ (hφ.volume_eq_one v).ge) hφ.2 hφ.volume_iUnion_ne_top

end VennAtoms

/-! ### 3. Interval Packing and Exact Equivalence (`χ_{f,μ} = χ_f`) -/

section Equivalence

variable {V : Type*} [Fintype V]

private lemma trim_interval_subset {A : Set ℝ} {W : ℝ} (hmeas : MeasurableSet A)
    (hsub : A ⊆ Set.Ioo 0 W) (hone : 1 ≤ volume A) :
    ∃ B : Set ℝ, MeasurableSet B ∧ B ⊆ A ∧ volume B = 1 := by
  have hW_nonneg : 0 ≤ W := by
    by_contra hlt
    push Not at hlt
    have hempty : A = ∅ :=
      Set.subset_empty_iff.mp <| hsub.trans (Set.Ioo_eq_empty (by linarith)).subset
    rw [hempty, measure_empty] at hone
    exact absurd hone (by simp)
  have hA_ne_top : volume A ≠ ⊤ :=
    ((measure_mono hsub).trans_lt (by simp [Real.volume_Ioo])).ne
  let f : ℝ → ℝ := fun r ↦ (volume (A ∩ Set.Iic r)).toReal
  have hf_lip : ∀ x y : ℝ, x ≤ y → |f y - f x| ≤ |y - x| := by
    intro x y hxy
    have hmono : volume (A ∩ Set.Iic x) ≤ volume (A ∩ Set.Iic y) :=
      measure_mono (Set.inter_subset_inter_right A (Set.Iic_subset_Iic.mpr hxy))
    have hx_ne : volume (A ∩ Set.Iic x) ≠ ⊤ :=
      ((measure_mono Set.inter_subset_left).trans_lt hA_ne_top.lt_top).ne
    have hy_ne : volume (A ∩ Set.Iic y) ≠ ⊤ :=
      ((measure_mono Set.inter_subset_left).trans_lt hA_ne_top.lt_top).ne
    have hf_le : f x ≤ f y := ENNReal.toReal_mono hy_ne hmono
    have hcov : A ∩ Set.Iic y ⊆ (A ∩ Set.Iic x) ∪ Set.Ioc x y := by
      rintro z ⟨hzA, hzy⟩
      by_cases hzx : z ≤ x
      · exact Or.inl ⟨hzA, hzx⟩
      · exact Or.inr ⟨lt_of_not_ge hzx, hzy⟩
    have hvol_le : volume (A ∩ Set.Iic y) ≤ volume (A ∩ Set.Iic x) + volume (Set.Ioc x y) :=
      (measure_mono hcov).trans (measure_union_le _ _)
    have hvol_ioc : volume (Set.Ioc x y) = ENNReal.ofReal (y - x) := Real.volume_Ioc
    have hy_add : f y ≤ f x + (y - x) := by
      have hsub_nn : 0 ≤ y - x := sub_nonneg.mpr hxy
      have h_tr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hx_ne, by simp [hvol_ioc]⟩) hvol_le
      rw [ENNReal.toReal_add hx_ne (by simp [hvol_ioc]), hvol_ioc,
        ENNReal.toReal_ofReal hsub_nn] at h_tr
      exact h_tr
    rw [abs_of_nonneg (sub_nonneg.mpr hf_le), abs_of_nonneg (sub_nonneg.mpr hxy)]
    linarith
  have hf_cont : Continuous f := by
    rw [Metric.continuous_iff]
    intro x ε hε
    refine ⟨ε, hε, fun y hy ↦ ?_⟩
    rw [Real.dist_eq] at hy ⊢
    rcases le_total x y with hxy | hyx
    · exact (hf_lip x y hxy).trans_lt (by simpa [abs_sub_comm] using hy)
    · rw [abs_sub_comm]
      exact (hf_lip y x hyx).trans_lt (by simpa [abs_sub_comm] using hy)
  have hf0 : f 0 = 0 := by
    have hempty : A ∩ Set.Iic 0 = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun z ⟨hzA, hz0⟩ ↦
      not_le_of_gt (hsub hzA).1 hz0
    simp [f, hempty]
  have hfW : 1 ≤ f W := by
    have hEq : A ∩ Set.Iic W = A := Set.inter_eq_left.mpr fun z hzA ↦ (hsub hzA).2.le
    dsimp [f]
    rw [hEq]
    exact (ENNReal.ofReal_le_iff_le_toReal hA_ne_top).mp (by simpa using hone)
  have hmem : (1 : ℝ) ∈ Set.Icc (f 0) (f W) := ⟨by linarith, hfW⟩
  obtain ⟨r, _, hr⟩ := intermediate_value_Icc hW_nonneg hf_cont.continuousOn hmem
  refine ⟨A ∩ Set.Iic r, hmeas.inter measurableSet_Iic, Set.inter_subset_left, ?_⟩
  have hB_ne : volume (A ∩ Set.Iic r) ≠ ⊤ :=
    ((measure_mono Set.inter_subset_left).trans_lt hA_ne_top.lt_top).ne
  calc
    volume (A ∩ Set.Iic r) = ENNReal.ofReal (f r) := (ENNReal.ofReal_toReal hB_ne).symm
    _ = 1 := by rw [hr, ENNReal.ofReal_one]

/-- From any combinatorial fractional coloring `γ` of `G`, one can construct a Lebesgue-measurable
fractional coloring `φ` whose vertex color sets all lie in `(0, totalWeight γ)`. -/
theorem IsFractionalColoring.exists_isMeasurableFractionalColoring_subset_Ioo
    {G : SimpleGraph V} {γ : Finset V → ℝ} (hγ : G.IsFractionalColoring γ) :
    ∃ φ : V → Set ℝ, G.IsMeasurableFractionalColoring φ ∧
      ∀ v : V, φ v ⊆ Set.Ioo 0 (G.totalWeight γ) := by
  classical
  let n : ℕ := Fintype.card G.indepSets
  let e : Fin n ≃ G.indepSets := (Fintype.equivFin G.indepSets).symm
  let w : Fin n → ℝ := fun i ↦ γ (e i).val
  have hw_nn : ∀ i, 0 ≤ w i := fun i ↦ hγ.nonneg (e i).property
  let a : Fin n → ℝ := fun i ↦ ∑ j : Fin n, if j.val < i.val then w j else 0
  let J : Fin n → Set ℝ := fun i ↦ Set.Ioo (a i) (a i + w i)
  have ha_nonneg : ∀ i, 0 ≤ a i := fun i ↦
    Finset.sum_nonneg fun j _ ↦ by
      split_ifs
      · exact hw_nn j
      · exact le_rfl
  have hsplit : ∀ i : Fin n, a i + w i = ∑ j : Fin n, if j.val ≤ i.val then w j else 0 := fun i ↦ by
    dsimp [a]
    rw [show w i = ∑ j : Fin n, if j = i then w j else 0 by simp, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rcases lt_trichotomy j.val i.val with hlt | heq | hgt
    · have hne : j ≠ i := fun h ↦ hlt.ne (congrArg Fin.val h)
      simp [hlt, hne, hlt.le]
    · have hEq : j = i := Fin.ext heq
      subst hEq
      simp
    · have hne : j ≠ i := fun h ↦ hgt.ne' (congrArg Fin.val h)
      have hnotlt : ¬ (j.val < i.val) := not_lt_of_gt hgt
      have hnotle : ¬ (j.val ≤ i.val) := not_le_of_gt hgt
      simp [hne, hnotlt, hnotle]
  have hsum_w : ∑ j : Fin n, w j = G.totalWeight γ := by
    rw [totalWeight_def, ← Finset.sum_coe_sort G.indepSets]
    exact Fintype.sum_equiv e w (fun S : G.indepSets ↦ γ S.val) fun _ ↦ rfl
  have hb_le : ∀ i, a i + w i ≤ G.totalWeight γ := fun i ↦ by
    rw [← hsum_w, hsplit i]
    exact Finset.sum_le_sum fun j _ ↦ by
      split_ifs
      · exact le_rfl
      · exact hw_nn j
  have hJ_disj : Pairwise fun i j ↦ Disjoint (J i) (J j) := by
    have hlt_le : ∀ {i j : Fin n}, i < j → a i + w i ≤ a j := fun {i j} hij ↦ by
      rw [hsplit i]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      split_ifs with hki hkj hkj
      · exact le_rfl
      · exact absurd (lt_of_le_of_lt hki hij) hkj
      · exact hw_nn k
      · exact le_rfl
    intro i j hij
    rw [Set.disjoint_left]
    intro x hxi hxj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · linarith [hlt_le hlt, hxi.2, hxj.1]
    · linarith [hlt_le hgt, hxj.2, hxi.1]
  let φ₀ : V → Set ℝ := fun v ↦
    ⋃ i ∈ Finset.univ.filter (fun i : Fin n ↦ v ∈ (e i).val), J i
  have hφ₀_meas : ∀ v : V, MeasurableSet (φ₀ v) := fun v ↦
    Finset.measurableSet_biUnion _ fun _ _ ↦ measurableSet_Ioo
  have hφ₀_sub : ∀ v : V, φ₀ v ⊆ Set.Ioo 0 (G.totalWeight γ) := fun v x hx ↦ by
    simp only [φ₀, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    obtain ⟨i, _, hxi⟩ := hx
    exact ⟨(ha_nonneg i).trans_lt hxi.1, hxi.2.trans_le (hb_le i)⟩
  have hφ₀_disj : ∀ ⦃u v : V⦄, G.Adj u v → Disjoint (φ₀ u) (φ₀ v) := by
    intro u v hadj
    rw [Set.disjoint_left]
    intro x hxu hxv
    simp only [φ₀, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and] at hxu hxv
    obtain ⟨i, hui, hxi⟩ := hxu
    obtain ⟨j, hvj, hxj⟩ := hxv
    have hij : i = j := by
      by_contra hne
      exact (Set.disjoint_left.mp (hJ_disj hne)) hxi hxj
    subst hij
    exact (mem_indepSets_iff.mp (e i).property) hui hvj hadj.ne hadj
  have hφ₀_vol : ∀ v : V, 1 ≤ volume (φ₀ v) := fun v ↦ by
    have hvol : volume (φ₀ v) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ v ∈ (e i).val), volume (J i) :=
      measure_biUnion_finset (hJ_disj.set_pairwise _) fun _ _ ↦ measurableSet_Ioo
    have hvol_real : volume (φ₀ v) = ENNReal.ofReal (G.vertexWeight γ v) := by
      rw [hvol]
      have hterm : ∀ i : Fin n, volume (J i) = ENNReal.ofReal (w i) := fun i ↦ by
        simp [J, Real.volume_Ioo]
      simp_rw [hterm]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hw_nn i)]
      congr 1
      rw [vertexWeight_def]
      refine Finset.sum_bij (fun i _ ↦ (e i).val) ?_ ?_ ?_ (fun _ _ ↦ rfl)
      · intro i hi
        rw [Finset.mem_filter] at hi
        exact (Set.Finite.mem_toFinset _).mpr ⟨mem_indepSets_iff.mp (e i).property, hi.2⟩
      · intro i₁ _ i₂ _ h
        exact e.injective (Subtype.ext h)
      · intro S hS
        rw [Set.Finite.mem_toFinset] at hS
        refine ⟨e.symm ⟨S, mem_indepSets_iff.mpr hS.1⟩, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · simpa using hS.2
        · simp
    rw [hvol_real]
    simpa using ENNReal.ofReal_le_ofReal (hγ.one_le_vertexWeight v)
  choose φ hφ using fun v : V ↦ trim_interval_subset (hφ₀_meas v) (hφ₀_sub v) (hφ₀_vol v)
  refine ⟨φ, ⟨fun v ↦ ⟨(hφ v).1, (hφ v).2.2⟩, fun u v hadj ↦ ?_⟩,
    fun v ↦ (hφ v).2.1.trans (hφ₀_sub v)⟩
  exact (hφ₀_disj hadj).mono (hφ u).2.1 (hφ v).2.1

/-- Whenever `G.fractionalChromaticNumber ≤ k`, there exists a measurable fractional coloring of `G`
using only colors from the open interval `(0, k)`. -/
theorem exists_isMeasurableFractionalColoring_subset_Ioo {G : SimpleGraph V} {k : ℝ}
    (hk : G.fractionalChromaticNumber ≤ k) :
    ∃ φ : V → Set ℝ, G.IsMeasurableFractionalColoring φ ∧ ∀ v : V, φ v ⊆ Set.Ioo 0 k := by
  obtain ⟨γ, hγ, htot⟩ := G.exists_isFractionalColoring_eq_fractionalChromaticNumber
  obtain ⟨φ, hφ, hsub⟩ := hγ.exists_isMeasurableFractionalColoring_subset_Ioo
  exact ⟨φ, hφ, fun v ↦ (hsub v).trans (htot ▸ Set.Ioo_subset_Ioo_right hk)⟩

/-- Every finite simple graph admits an optimal measurable fractional coloring whose union has
Lebesgue measure equal to `G.fractionalChromaticNumber`. -/
theorem exists_isMeasurableFractionalColoring_eq_fractionalChromaticNumber (G : SimpleGraph V) :
    ∃ φ : V → Set ℝ, G.IsMeasurableFractionalColoring φ ∧
      (volume (⋃ v : V, φ v)).toReal = G.fractionalChromaticNumber := by
  obtain ⟨φ, hφ, hsub⟩ := G.exists_isMeasurableFractionalColoring_subset_Ioo le_rfl
  have hle_vol : volume (⋃ v : V, φ v) ≤ ENNReal.ofReal G.fractionalChromaticNumber :=
    (measure_mono (Set.iUnion_subset hsub)).trans (by simp [Real.volume_Ioo])
  have hle : (volume (⋃ v : V, φ v)).toReal ≤ G.fractionalChromaticNumber :=
    ENNReal.toReal_le_of_le_ofReal G.fractionalChromaticNumber_nonneg hle_vol
  exact ⟨φ, hφ, le_antisymm hle hφ.fractionalChromaticNumber_le⟩

/-- The combinatorial fractional chromatic number is at most the Lebesgue-measurable fractional
chromatic number on finite graphs. -/
theorem fractionalChromaticNumber_le_measurableFractionalChromaticNumber (G : SimpleGraph V) :
    G.fractionalChromaticNumber ≤ G.measurableFractionalChromaticNumber := by
  obtain ⟨φ₀, hφ₀, heq₀⟩ := G.exists_isMeasurableFractionalColoring_eq_fractionalChromaticNumber
  refine le_csInf ⟨G.fractionalChromaticNumber, φ₀, hφ₀, hφ₀.volume_iUnion_ne_top, heq₀⟩ ?_
  rintro k ⟨φ, hφ, _, rfl⟩
  exact hφ.fractionalChromaticNumber_le

/-- **Exact equivalence**: for every finite simple graph `G`, the Lebesgue-measurable fractional
chromatic number equals the combinatorial fractional chromatic number. -/
theorem measurableFractionalChromaticNumber_eq_fractionalChromaticNumber (G : SimpleGraph V) :
    G.measurableFractionalChromaticNumber = G.fractionalChromaticNumber := by
  refine le_antisymm ?_ G.fractionalChromaticNumber_le_measurableFractionalChromaticNumber
  obtain ⟨φ, hφ, heq⟩ := G.exists_isMeasurableFractionalColoring_eq_fractionalChromaticNumber
  refine csInf_le ⟨0, ?_⟩ ⟨φ, hφ, hφ.volume_iUnion_ne_top, heq⟩
  rintro k ⟨_, _, _, rfl⟩
  exact ENNReal.toReal_nonneg

end Equivalence

/-! ### 4. Cliques, Disjoint Sums, and Complete Bipartite Graphs -/

section StructuralBounds

variable {V : Type*} [Fintype V]

/-- If `G` contains an `ω`-clique, then `ω ≤ G.fractionalChromaticNumber`. -/
theorem IsNClique.le_fractionalChromaticNumber {G : SimpleGraph V} {ω : ℕ} {S : Finset V}
    (hS : G.IsNClique ω S) : (ω : ℝ) ≤ G.fractionalChromaticNumber := by
  classical
  let μ : V → ℝ := fun v ↦ if v ∈ S then 1 else 0
  have hμ : G.IsFractionalClique μ := by
    refine ⟨fun v ↦ by dsimp [μ]; split_ifs <;> norm_num, fun I hI ↦ ?_⟩
    have hcard : (I ∩ S).card ≤ 1 := Finset.card_le_one.mpr fun x hx y hy ↦ by
      by_contra hne
      rw [Finset.mem_inter] at hx hy
      exact (mem_indepSets_iff.mp hI) hx.1 hy.1 hne (hS.isClique hx.2 hy.2 hne)
    have hsum : ∑ v ∈ I, μ v = ((I ∩ S).card : ℝ) := by
      simp [μ, Finset.inter_comm]
    rw [hsum]
    exact_mod_cast hcard
  have htot : ∑ v : V, μ v = (ω : ℝ) := by
    simp [μ, hS.card_eq]
  rw [← G.fractionalCliqueNumber_eq_fractionalChromaticNumber, ← htot]
  exact le_fractionalCliqueNumber_of_isFractionalClique hμ

/-- The clique number of a finite simple graph lower-bounds its fractional chromatic number. -/
theorem cliqueNum_le_fractionalChromaticNumber (G : SimpleGraph V) :
    (G.cliqueNum : ℝ) ≤ G.fractionalChromaticNumber := by
  obtain ⟨S, hS⟩ := G.exists_isNClique_cliqueNum
  exact hS.le_fractionalChromaticNumber

/-- Every complete bipartite graph with both parts nonempty has fractional chromatic number `2`. -/
theorem fractionalChromaticNumber_completeBipartiteGraph {W : Type*} [Fintype W]
    [Nonempty V] [Nonempty W] :
    (completeBipartiteGraph V W).fractionalChromaticNumber = 2 := by
  classical
  refine le_antisymm ?_ ?_
  · let c : (completeBipartiteGraph V W).Coloring (Fin 2) :=
      Coloring.mk (Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)) fun {x y} hadj hEq ↦ by
        rcases x with v | w <;> rcases y with v' | w' <;> simp at hadj hEq
    simpa using c.fractionalChromaticNumber_le
  · obtain ⟨v₀⟩ := ‹Nonempty V›
    obtain ⟨w₀⟩ := ‹Nonempty W›
    have hK2 : (completeBipartiteGraph V W).IsNClique 2
        ({(Sum.inl v₀ : V ⊕ W), Sum.inr w₀} : Finset (V ⊕ W)) := by
      refine ⟨fun x hx y hy hne ↦ ?_, by simp⟩
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
        simp_all [completeBipartiteGraph_adj]
    simpa using hK2.le_fractionalChromaticNumber

end StructuralBounds

/-- The Lebesgue-measurable fractional chromatic number of a disjoint sum of two finite simple
graphs equals the maximum of their Lebesgue-measurable fractional chromatic numbers. -/
theorem measurableFractionalChromaticNumber_sum {V W : Type*} [Finite V] [Finite W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    (G ⊕g H).measurableFractionalChromaticNumber =
      max G.measurableFractionalChromaticNumber H.measurableFractionalChromaticNumber := by
  have := Fintype.ofFinite V
  have := Fintype.ofFinite W
  simp only [measurableFractionalChromaticNumber_eq_fractionalChromaticNumber,
    fractionalChromaticNumber_sum]

/-! ### 5. Nontrivial Witnesses -/

section Witnesses

/-- Nontrivial witness: the Lebesgue-measurable fractional chromatic number of `C_5` is `5 / 2`. -/
theorem measurableFractionalChromaticNumber_cycleGraph_five :
    (cycleGraph 5).measurableFractionalChromaticNumber = 5 / 2 :=
  (measurableFractionalChromaticNumber_eq_fractionalChromaticNumber _).trans
    fractionalChromaticNumber_cycleGraph_five

/-- Nontrivial witness: `K_{2,3}` has fractional chromatic number `2`. -/
theorem fractionalChromaticNumber_completeBipartiteGraph_fin_two_three :
    (completeBipartiteGraph (Fin 2) (Fin 3)).fractionalChromaticNumber = 2 :=
  fractionalChromaticNumber_completeBipartiteGraph

/-- Nontrivial witness: the disjoint sum `K_2 ⊕ K_3` has fractional chromatic number `3`. -/
theorem fractionalChromaticNumber_top_fin_two_sum_top_fin_three :
    ((⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 3))).fractionalChromaticNumber = 3 := by
  rw [fractionalChromaticNumber_sum, fractionalChromaticNumber_top, fractionalChromaticNumber_top]
  norm_num

/-- Nontrivial positive and negative witnesses for `IsMeasurableFractionalColoring` on `K_2`. -/
theorem exists_isMeasurableFractionalColoring_and_not_top_fin_two :
    (∃ φ : Fin 2 → Set ℝ, (⊤ : SimpleGraph (Fin 2)).IsMeasurableFractionalColoring φ) ∧
    (∃ φ : Fin 2 → Set ℝ, ¬ (⊤ : SimpleGraph (Fin 2)).IsMeasurableFractionalColoring φ) := by
  refine ⟨⟨fun i ↦ Set.Ioo (i.val : ℝ) ((i.val : ℝ) + 1), ?_⟩,
    ⟨fun _ ↦ Set.Ioo 0 1, fun h ↦ ?_⟩⟩
  · refine ⟨fun i ↦ ⟨measurableSet_Ioo, by simp [Real.volume_Ioo]⟩, fun i j hij ↦ ?_⟩
    rw [Set.disjoint_left]
    intro x hxi hxj
    fin_cases i <;> fin_cases j <;> simp_all <;> linarith
  · have hdisj := h.disjoint_of_adj (show (⊤ : SimpleGraph (Fin 2)).Adj 0 1 by decide)
    exact (Set.disjoint_left.mp hdisj) (show (1 / 2 : ℝ) ∈ Set.Ioo 0 1 by norm_num)
      (by norm_num)

end Witnesses

end SimpleGraph
