/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.DenseGraphLimits.FractionalIsomorphism.Equitable
public import PaperLib.Combinatorics.DenseGraphLimits.FractionalIsomorphism.Quotient
public import TauCeti.Combinatorics.DenseGraphLimits.CutMetric.Distance
public import TauCeti.Combinatorics.DenseGraphLimits.StepGraphon.FiniteGraph.Basic

import PaperLib.Combinatorics.DenseGraphLimits.FractionalIsomorphism.RoundingApproximation
import TauCeti.Combinatorics.DenseGraphLimits.Counting
import TauCeti.Combinatorics.DenseGraphLimits.CutMetric.Triangle
import TauCeti.Combinatorics.DenseGraphLimits.StepGraphon.Approximation
import TauCeti.Combinatorics.DenseGraphLimits.StepGraphon.Regularity

/-!
# Finite-Graph Approximation of Fractionally Isomorphic Graphons

This module proves the finite-graph approximation theorem for fractionally isomorphic graphons
(Hladký–Hng): two graphons `U` and `W` on arbitrary probability spaces are fractionally isomorphic
if and only if they are simultaneous cut-distance limits of growing sequences of fractionally
isomorphic finite simple graphs (and, stronger still, finite simple graphs admitting matched
equitable partitions with a common integer quotient matrix).

## Main declarations

- `DenseGraphLimits.integral_abs_setIntegral_sub_quotient_eq_zero`: exact vanishing of the
  `L¹` conditional-degree error against `U.quotientGraphon` over any measurable `B`.
- `DenseGraphLimits.AreFractionallyIsomorphic.exists_equitable_graphs_cutDist_le`,
  `DenseGraphLimits.AreFractionallyIsomorphic.exists_graphs_cutDist_le`: quantitative
  common-equitable and fractionally isomorphic finite `ε`-approximations on `Fin N` (`N ≥ M`).
- `DenseGraphLimits.AreFractionallyIsomorphic.exists_tendsto_graphs`,
  `DenseGraphLimits.areFractionallyIsomorphic_iff_exists_equitable_tendsto_graphs`,
  `DenseGraphLimits.exists_tendsto_graphs_self`: sequential approximation, full
  equitable-sequence `↔` characterization, and single-graphon approximation corollary.
- `DenseGraphLimits.exists_tendsto_graphs_const_half_top_two`,
  `DenseGraphLimits.exists_graphs_cutDist_le_top_two_cycleGraph_four`,
  `DenseGraphLimits.not_exists_equitable_tendsto_graphs_const_zero_half`: concrete
  non-vacuity and separation witnesses.

## References

* Jan Hladký, Daniel Iľkovič, Jared León, Xichao Shu, *On cospectral graphons*, arXiv:2411.13229
  (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology unitInterval

namespace DenseGraphLimits

open TauCeti.DenseGraphLimits

/-! ### 1. Exact Conditional-Degree Identity -/

section ExactDegree

private lemma eq_zero_of_nonneg_of_forall_pos_le {r : ℝ} (hr0 : 0 ≤ r)
    (h : ∀ {η : ℝ}, 0 < η → r ≤ η) : r = 0 :=
  le_antisymm (le_of_forall_pos_le_add fun η hη ↦ by simpa using h hη) hr0

/-- **Exact conditional-degree identity**: if `U` and `W` are fractionally isomorphic graphons,
then for every measurable set `B ⊆ RootedTree → I`, the `L¹` conditional-degree error between `U`
(respectively `W`) on the preimage of `B` and `U.quotientGraphon` on `B` is identically zero. -/
theorem integral_abs_setIntegral_sub_quotient_eq_zero
    {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {U : Graphon Ω₁ μ₁} {W : Graphon Ω₂ μ₂} (hUW : AreFractionallyIsomorphic U W)
    {B : Set (RootedTree → I)} (hB : MeasurableSet B) :
    (∫ x, |(∫ y in U.treeProfile ⁻¹' B, U x y ∂μ₁) -
        (∫ e in B, U.quotientGraphon (U.treeProfile x) e ∂U.treeProfileLaw)| ∂μ₁ = 0) ∧
      (∫ x', |(∫ y' in W.treeProfile ⁻¹' B, W x' y' ∂μ₂) -
        (∫ e in B, U.quotientGraphon (W.treeProfile x') e ∂U.treeProfileLaw)| ∂μ₂ = 0) :=
  ⟨eq_zero_of_nonneg_of_forall_pos_le (integral_nonneg fun _ ↦ abs_nonneg _)
      fun hη ↦ (integral_abs_setIntegral_sub_quotient_le hUW hB hη).1,
    eq_zero_of_nonneg_of_forall_pos_le (integral_nonneg fun _ ↦ abs_nonneg _)
      fun hη ↦ (integral_abs_setIntegral_sub_quotient_le hUW hB hη).2⟩

private lemma integrable_bounded_measurable {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [IsFiniteMeasure ν] {f : α → ℝ} (hf : Measurable f) {C : ℝ} (hbdd : ∀ x, |f x| ≤ C) :
    Integrable f ν :=
  (integrable_const C).mono' hf.aestronglyMeasurable
    (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hbdd x)

private lemma integrable_abs_sub {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [IsFiniteMeasure ν] {f g : α → ℝ} (hf : Measurable f) {Cf : ℝ} (hf_bdd : ∀ x, |f x| ≤ Cf)
    (hg : Measurable g) {Cg : ℝ} (hg_bdd : ∀ x, |g x| ≤ Cg) :
    Integrable (fun x ↦ |f x - g x|) ν :=
  integrable_bounded_measurable (continuous_abs.measurable.comp (hf.sub hg)) fun x ↦ by
    rw [abs_abs]; exact (abs_sub (f x) (g x)).trans (add_le_add (hf_bdd x) (hg_bdd x))

private lemma integrable_abs_sub_const {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [IsFiniteMeasure ν] {f : α → ℝ} (hf : Measurable f) {Cf : ℝ} (hf_bdd : ∀ x, |f x| ≤ Cf)
    (c : ℝ) : Integrable (fun x ↦ |f x - c|) ν :=
  integrable_abs_sub hf hf_bdd measurable_const fun _ ↦ le_rfl

private lemma measurable_setIntegral_graphon {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (V : Graphon Ω μ) {S : Set Ω}
    (hS : MeasurableSet S) : Measurable fun x ↦ ∫ y in S, V x y ∂μ := by
  have hpart : (fun x ↦ ∫ y in S, V x y ∂μ) =
      V.toSymmKernel.partialIntegral μ (S.indicator fun _ ↦ (1 : ℝ)) := by
    funext x
    rw [SymmKernel.partialIntegral_def, ← integral_indicator hS]
    exact integral_congr_ae (ae_of_all _ fun y ↦ by
      by_cases hy : y ∈ S <;> simp [hy, Graphon.coe_toSymmKernel])
  rw [hpart]
  exact V.toSymmKernel.measurable_partialIntegral μ (measurable_const.indicator hS)

private lemma abs_setIntegral_graphon_le_one {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (V : Graphon Ω μ) {S : Set Ω} (hS : MeasurableSet S) (x : Ω) :
    |∫ y in S, V x y ∂μ| ≤ 1 := by
  have hint : Integrable (fun y ↦ V x y) μ :=
    integrable_bounded_measurable (V.measurable.comp measurable_prodMk_left) fun y ↦ by
      rw [abs_of_nonneg (V.nonneg x y)]; exact V.le_one x y
  rw [abs_of_nonneg (setIntegral_nonneg hS fun y _ ↦ V.nonneg x y)]
  exact (setIntegral_mono_on hint.integrableOn (integrableOn_const (measure_ne_top μ _)) hS
    fun y _ ↦ V.le_one x y).trans (by simp [measureReal_le_one])

end ExactDegree

/-! ### 2. Positive-Measure Coarse Partition of the Quotient Space -/

section CoarseQuotientPartition

private lemma exists_countablePartition_integral_abs_sub_le
    {ν : Measure (RootedTree → I)} [IsProbabilityMeasure ν]
    (Q : Graphon (RootedTree → I) ν) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (P₀ : Finpartition (Set.univ : Set (RootedTree → I)))
      (hP₀ : ∀ p ∈ P₀.parts, MeasurableSet p),
      ∫ z, |stepGraphonAvg P₀ hP₀ Q z.1 z.2 - Q z.1 z.2| ∂(ν.prod ν) ≤ δ := by
  have ht := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
    (tendsto_eLpNorm_countableStepGraphonAvg Q)
  simp only [Function.comp_def, ENNReal.toReal_zero] at ht
  obtain ⟨n₀, hn₀⟩ := (ht.eventually (gt_mem_nhds hδ)).exists
  let P₀ := Finpartition.countablePartition (RootedTree → I) n₀
  have hP₀ : ∀ p ∈ P₀.parts, MeasurableSet p :=
    fun _ hp ↦ Finpartition.measurableSet_of_mem_countablePartition (RootedTree → I) n₀ hp
  let diff : (RootedTree → I) × (RootedTree → I) → ℝ :=
    fun z ↦ countableStepGraphonAvg Q n₀ z.1 z.2 - Q z.1 z.2
  have hmeas : AEStronglyMeasurable diff (ν.prod ν) :=
    ((countableStepGraphonAvg Q n₀).measurable.sub Q.measurable).aestronglyMeasurable
  have heq : ∫ z, |stepGraphonAvg P₀ hP₀ Q z.1 z.2 - Q z.1 z.2| ∂(ν.prod ν) =
      (eLpNorm diff 1 (ν.prod ν)).toReal := by
    rw [eLpNorm_one_eq_lintegral_eNorm hmeas, ← integral_norm_eq_lintegral_eNorm hmeas]
    exact integral_congr_ae (ae_of_all _ fun z ↦ by
      simp only [diff, P₀, Real.norm_eq_abs, countableStepGraphonAvg_apply])
  exact ⟨P₀, hP₀, heq ▸ hn₀.le⟩

private lemma exists_pos_parts_cover {α : Type*} [MeasurableSpace α]
    (ν : Measure α) [IsProbabilityMeasure ν]
    (P₀ : Finpartition (Set.univ : Set α)) (hP₀ : ∀ p ∈ P₀.parts, MeasurableSet p) :
    ∃ (m : ℕ) (p_pos : Fin m → P₀.parts) (B : Fin m → Set α),
      0 < m ∧ Function.Injective p_pos ∧
      (∀ a, MeasurableSet (B a)) ∧
      Pairwise (fun a b ↦ Disjoint (B a) (B b)) ∧
      (⋃ a : Fin m, B a) = Set.univ ∧
      (∀ a, B a =ᵐ[ν] (p_pos a : Set α)) ∧
      (∀ a, 0 < ν.real (B a)) ∧
      ∑ a : Fin m, ν.real (B a) = 1 := by
  classical
  let posParts : Finset (Set α) := P₀.parts.filter fun p ↦ 0 < ν.real p
  have hunion_parts : (⋃ p ∈ P₀.parts, p) = Set.univ := by
    ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    obtain ⟨p, hp, hxp⟩ := Set.mem_sUnion.mp
      (by rw [← Finset.sup_id_set_eq_sUnion, P₀.sup_parts]; trivial)
    exact ⟨p, hp, hxp⟩
  have hsum_parts : ∑ p ∈ P₀.parts, ν.real p = 1 := by
    rw [← measureReal_biUnion_finset (f := fun p ↦ p)
        (fun p hp q hq hne ↦ P₀.disjoint hp hq hne) hP₀ (fun p _ ↦ measure_ne_top ν p),
      hunion_parts, probReal_univ]
  have hpos_ne : posParts.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hzero : ∀ p ∈ P₀.parts, ν.real p = 0 := fun p hp ↦
      le_antisymm (not_lt.mp fun hgt ↦ by
        have hmem : p ∈ posParts := Finset.mem_filter.mpr ⟨hp, hgt⟩
        rw [hemp] at hmem; exact Finset.notMem_empty p hmem) measureReal_nonneg
    linarith [hsum_parts.symm.trans (Finset.sum_eq_zero hzero)]
  let m : ℕ := posParts.card
  have hm : 0 < m := Finset.card_pos.mpr hpos_ne
  let a₀ : Fin m := ⟨0, hm⟩
  let e_pos : Fin m ≃ posParts := (Fintype.equivFinOfCardEq (Fintype.card_coe posParts)).symm
  let p_pos : Fin m → P₀.parts := fun a ↦
    ⟨(e_pos a).val, (Finset.mem_filter.mp (e_pos a).property).1⟩
  let nullParts : Finset (Set α) := P₀.parts \ posParts
  let nullUnion : Set α := ⋃ p ∈ nullParts, p
  have hnull_meas : MeasurableSet nullUnion :=
    nullParts.measurableSet_biUnion fun p hp ↦ hP₀ p (Finset.mem_sdiff.mp hp).1
  have hnull_zero : ν nullUnion = 0 := by
    change ν (⋃ p ∈ (nullParts : Set (Set α)), p) = 0
    rw [measure_biUnion_null_iff nullParts.countable_toSet]
    intro p hp
    obtain ⟨hp_mem, hp_not⟩ := Finset.mem_sdiff.mp hp
    have hle : ν.real p ≤ 0 := not_lt.mp fun hgt ↦ hp_not (Finset.mem_filter.mpr ⟨hp_mem, hgt⟩)
    exact (measureReal_eq_zero_iff (measure_ne_top ν p)).mp (le_antisymm hle measureReal_nonneg)
  let B : Fin m → Set α := fun a ↦
    if a = a₀ then (p_pos a : Set α) ∪ nullUnion else (p_pos a : Set α)
  have hB_meas : ∀ a : Fin m, MeasurableSet (B a) := fun a ↦ by
    dsimp only [B]; split_ifs
    · exact (hP₀ _ (p_pos a).property).union hnull_meas
    · exact hP₀ _ (p_pos a).property
  have hp_inj : Function.Injective p_pos := fun a b hab ↦
    e_pos.injective (Subtype.ext
      (show ((e_pos a : posParts) : Set α) = e_pos b from
        congrArg (Subtype.val : P₀.parts → Set α) hab))
  have hp_disj_null : ∀ a : Fin m, Disjoint (p_pos a : Set α) nullUnion := fun a ↦
    Set.disjoint_iUnion₂_right.mpr fun p hp ↦
      P₀.disjoint (p_pos a).property (Finset.mem_sdiff.mp hp).1 fun heq ↦
        (Finset.mem_sdiff.mp hp).2 (heq ▸ (e_pos a).property)
  have hB_disj : Pairwise fun a b ↦ Disjoint (B a) (B b) := fun a b hab ↦ by
    have hpp := P₀.disjoint (p_pos a).property (p_pos b).property
      fun heq ↦ hab (hp_inj (Subtype.ext heq))
    dsimp only [B]; split_ifs with ha hb
    · exact absurd (ha.trans hb.symm) hab
    · exact Disjoint.union_left hpp (hp_disj_null b).symm
    · exact Disjoint.union_right hpp (hp_disj_null a)
    · exact hpp
  have hB_univ : (⋃ a : Fin m, B a) = Set.univ := by
    refine Set.eq_univ_of_forall fun φ ↦ ?_
    obtain ⟨p, hp_mem, hφp⟩ := Set.mem_sUnion.mp
      (by rw [← Finset.sup_id_set_eq_sUnion, P₀.sup_parts]; exact Set.mem_univ φ)
    by_cases hpos : p ∈ posParts
    · let a := e_pos.symm ⟨p, hpos⟩
      have hpa : (p_pos a : Set α) = p := congrArg Subtype.val (e_pos.apply_symm_apply ⟨p, hpos⟩)
      refine Set.mem_iUnion.mpr ⟨a, ?_⟩
      dsimp only [B]; split_ifs
      · exact Or.inl (hpa ▸ hφp)
      · exact hpa ▸ hφp
    · exact Set.mem_iUnion.mpr ⟨a₀, by
        simp only [B, ↓reduceIte]
        exact Or.inr (Set.mem_biUnion (Finset.mem_sdiff.mpr ⟨hp_mem, hpos⟩) hφp)⟩
  have hB_ae : ∀ a : Fin m, B a =ᵐ[ν] (p_pos a : Set α) := fun a ↦ by
    dsimp only [B]; split_ifs
    · exact ae_eq_set.mpr ⟨measure_mono_null (fun x hx ↦ hx.1.resolve_left hx.2) hnull_zero,
        measure_mono_null (fun x hx ↦ hx.2 (Or.inl hx.1)) measure_empty⟩
    · rfl
  have hw_pos : ∀ a : Fin m, 0 < ν.real (B a) := fun a ↦ by
    rw [measureReal_congr (hB_ae a)]; exact (Finset.mem_filter.mp (e_pos a).property).2
  have hw_sum : ∑ a : Fin m, ν.real (B a) = 1 := by
    rw [← measureReal_biUnion_finset (f := B) (fun a _ b _ hab ↦ hB_disj hab)
        (fun a _ ↦ hB_meas a) (fun _ _ ↦ measure_ne_top ν _),
      show (⋃ a ∈ (Finset.univ : Finset (Fin m)), B a) = ⋃ a, B a by simp, hB_univ, probReal_univ]
  exact ⟨m, p_pos, B, hm, hp_inj, hB_meas, hB_disj, hB_univ, hB_ae, hw_pos, hw_sum⟩

private lemma exists_pos_coarse_partition
    {ν : Measure (RootedTree → I)} [IsProbabilityMeasure ν]
    (Q : Graphon (RootedTree → I) ν) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (m : ℕ) (B : Fin m → Set (RootedTree → I)) (w : Fin m → ℝ) (q : Fin m → Fin m → ℝ),
      0 < m ∧ (∀ a, MeasurableSet (B a)) ∧
      Pairwise (fun a b ↦ Disjoint (B a) (B b)) ∧
      (⋃ a : Fin m, B a) = Set.univ ∧
      (∀ a, w a = ν.real (B a)) ∧ (∀ a, 0 < w a) ∧ ∑ a : Fin m, w a = 1 ∧
      (∀ a b, q a b ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ a b, q a b = q b a) ∧
      ∑ a : Fin m, ∫ φ in B a,
        ∑ b : Fin m, |(∫ ψ in B b, Q φ ψ ∂ν) - w b * q a b| ∂ν ≤ δ := by
  classical
  obtain ⟨P₀, hP₀, hL1⟩ := exists_countablePartition_integral_abs_sub_le Q hδ
  obtain ⟨m, p_pos, B, hm, hp_inj, hB_meas, hB_disj, hB_univ, hB_ae, hw_pos, hw_sum⟩ :=
    exists_pos_parts_cover ν P₀ hP₀
  let w : Fin m → ℝ := fun a ↦ ν.real (B a)
  let q : Fin m → Fin m → ℝ := fun a b ↦ (blockAverage P₀ Q (p_pos a) (p_pos b) : ℝ)
  refine ⟨m, B, w, q, hm, hB_meas, hB_disj, hB_univ, fun _ ↦ rfl, hw_pos, hw_sum,
    fun a b ↦ (blockAverage P₀ Q (p_pos a) (p_pos b)).property,
    fun a b ↦ congrArg Subtype.val (blockAverage_comm P₀ Q (p_pos a) (p_pos b)), ?_⟩
  have hint_term : ∀ a b : Fin m,
      Integrable (fun φ ↦ |(∫ ψ in B b, Q φ ψ ∂ν) - w b * q a b|) ν := fun a b ↦
    integrable_abs_sub_const (measurable_setIntegral_graphon Q (hB_meas b))
      (abs_setIntegral_graphon_le_one Q (hB_meas b)) _
  have hcell_le : ∀ a b : Fin m,
      ∫ φ in B a, |(∫ ψ in B b, Q φ ψ ∂ν) - w b * q a b| ∂ν ≤
        ∫ z in (p_pos a : Set (RootedTree → I)) ×ˢ (p_pos b : Set (RootedTree → I)),
          |stepGraphonAvg P₀ hP₀ Q z.1 z.2 - Q z.1 z.2| ∂(ν.prod ν) := by
    intro a b
    rw [setIntegral_congr_set (hB_ae a)]
    have hpt : ∀ φ ∈ (p_pos a : Set (RootedTree → I)),
        |(∫ ψ in B b, Q φ ψ ∂ν) - w b * q a b| ≤
          ∫ ψ in (p_pos b : Set (RootedTree → I)), |Q φ ψ - q a b| ∂ν := by
      intro φ _
      have hintQ : IntegrableOn (fun ψ ↦ Q φ ψ) (p_pos b : Set _) ν :=
        (integrable_bounded_measurable (f := fun ψ ↦ Q φ ψ)
          (Q.measurable.comp measurable_prodMk_left) fun ψ ↦ by
            rw [abs_of_nonneg (Q.nonneg φ ψ)]; exact Q.le_one φ ψ).integrableOn
      rw [setIntegral_congr_set (hB_ae b),
        show w b = ν.real (p_pos b : Set _) from measureReal_congr (hB_ae b),
        show ν.real (p_pos b : Set _) * q a b = ∫ _ψ in (p_pos b : Set _), q a b ∂ν by
          rw [setIntegral_const, smul_eq_mul],
        ← integral_sub hintQ (integrableOn_const (measure_ne_top ν _))]
      exact abs_integral_le_integral_abs
    have hprod_int : Integrable (fun z : (RootedTree → I) × (RootedTree → I) ↦
        |Q z.1 z.2 - q a b|) (ν.prod ν) :=
      integrable_abs_sub_const (f := fun z : (RootedTree → I) × (RootedTree → I) ↦ Q z.1 z.2)
        Q.measurable (fun z ↦ by rw [abs_of_nonneg (Q.nonneg z.1 z.2)]; exact Q.le_one z.1 z.2) _
    have hint_rhs : IntegrableOn
        (fun φ ↦ ∫ ψ in (p_pos b : Set _), |Q φ ψ - q a b| ∂ν) (p_pos a : Set _) ν := by
      refine ((hprod_int.indicator
        (MeasurableSet.univ.prod (hP₀ _ (p_pos b).property))).integral_prod_left
        |>.congr (ae_of_all _ fun φ ↦ ?_)).integrableOn
      rw [← integral_indicator (hP₀ _ (p_pos b).property)]
      exact integral_congr_ae (ae_of_all _ fun ψ ↦ by
        by_cases hψ : ψ ∈ (p_pos b : Set _) <;> simp [hψ])
    exact (setIntegral_mono_on (hint_term a b).integrableOn hint_rhs
        (hP₀ _ (p_pos a).property) hpt).trans_eq
      ((setIntegral_prod _ hprod_int.integrableOn).symm.trans
        (setIntegral_congr_fun ((hP₀ _ (p_pos a).property).prod (hP₀ _ (p_pos b).property))
          fun z hz ↦ by
            rw [(stepGraphonAvg_apply P₀ hP₀ Q hz.1 hz.2).trans (coe_blockAverage P₀ Q _ _).symm,
              abs_sub_comm]))
  have hstep_int : Integrable (fun z : (RootedTree → I) × (RootedTree → I) ↦
      |stepGraphonAvg P₀ hP₀ Q z.1 z.2 - Q z.1 z.2|) (ν.prod ν) :=
    integrable_abs_sub (f := fun z : (RootedTree → I) × (RootedTree → I) ↦
        stepGraphonAvg P₀ hP₀ Q z.1 z.2) (stepGraphonAvg P₀ hP₀ Q).measurable
      (fun z ↦ by
        rw [abs_of_nonneg ((stepGraphonAvg P₀ hP₀ Q).nonneg z.1 z.2)]
        exact (stepGraphonAvg P₀ hP₀ Q).le_one z.1 z.2)
      (g := fun z ↦ Q z.1 z.2) Q.measurable
      fun z ↦ by rw [abs_of_nonneg (Q.nonneg z.1 z.2)]; exact Q.le_one z.1 z.2
  have hrect_disj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin m × Fin m)))
      (fun ab : Fin m × Fin m ↦
        (p_pos ab.1 : Set (RootedTree → I)) ×ˢ (p_pos ab.2 : Set (RootedTree → I))) := by
    intro ab₁ _ ab₂ _ hne
    rcases not_and_or.mp (Prod.ext_iff.not.mp hne) with h1 | h2
    · exact Disjoint.set_prod_left
        (P₀.disjoint (p_pos ab₁.1).property (p_pos ab₂.1).property
          fun h ↦ h1 (hp_inj (Subtype.ext h))) _ _
    · exact Disjoint.set_prod_right
        (P₀.disjoint (p_pos ab₁.2).property (p_pos ab₂.2).property
          fun h ↦ h2 (hp_inj (Subtype.ext h))) _ _
  calc
    ∑ a : Fin m, ∫ φ in B a, ∑ b : Fin m, |(∫ ψ in B b, Q φ ψ ∂ν) - w b * q a b| ∂ν
        = ∑ a : Fin m, ∑ b : Fin m, ∫ φ in B a, |(∫ ψ in B b, Q φ ψ ∂ν) - w b * q a b| ∂ν :=
          Finset.sum_congr rfl fun a _ ↦
            integral_finsetSum Finset.univ fun b _ ↦ (hint_term a b).integrableOn
    _ ≤ ∑ ab : Fin m × Fin m, ∫ z in (p_pos ab.1 : Set _) ×ˢ (p_pos ab.2 : Set _),
          |stepGraphonAvg P₀ hP₀ Q z.1 z.2 - Q z.1 z.2| ∂(ν.prod ν) :=
          (Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ hcell_le a b).trans_eq
            (Fintype.sum_prod_type' _).symm
    _ ≤ δ := by
          rw [← integral_biUnion_finset Finset.univ
            (fun ab _ ↦ (hP₀ _ (p_pos ab.1).property).prod (hP₀ _ (p_pos ab.2).property))
            hrect_disj fun _ _ ↦ hstep_int.integrableOn]
          exact (setIntegral_le_integral hstep_int (ae_of_all _ fun _ ↦ abs_nonneg _)).trans hL1

end CoarseQuotientPartition

/-! ### 3. Pullback and Frieze–Kannan Fine Refinement -/

section FineRefinement

private lemma pullback_coarse_deg_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ν : Measure (RootedTree → I)} [IsProbabilityMeasure ν]
    (V : Graphon Ω μ) (Q : Graphon (RootedTree → I) ν)
    {m : ℕ} {B : Fin m → Set (RootedTree → I)} {w : Fin m → ℝ} {q : Fin m → Fin m → ℝ}
    (hB_meas : ∀ a, MeasurableSet (B a)) (hV_law : V.treeProfileLaw = ν)
    (hV_deg : ∀ b : Fin m,
      ∫ x, |(∫ y in V.treeProfile ⁻¹' (B b), V x y ∂μ) -
        (∫ e in B b, Q (V.treeProfile x) e ∂ν)| ∂μ = 0) :
    ∑ a : Fin m, ∫ x in V.treeProfile ⁻¹' (B a),
        ∑ b : Fin m, |(∫ y in V.treeProfile ⁻¹' (B b), V x y ∂μ) - w b * q a b| ∂μ ≤
      ∑ a : Fin m, ∫ φ in B a,
        ∑ b : Fin m, |(∫ e in B b, Q φ e ∂ν) - w b * q a b| ∂ν := by
  have hintQ : ∀ a b : Fin m,
      Integrable (fun φ ↦ |(∫ e in B b, Q φ e ∂ν) - w b * q a b|) ν := fun a b ↦
    integrable_abs_sub_const (measurable_setIntegral_graphon Q (hB_meas b))
      (abs_setIntegral_graphon_le_one Q (hB_meas b)) _
  have hintV : ∀ a b : Fin m,
      Integrable (fun x ↦ |(∫ y in V.treeProfile ⁻¹' (B b), V x y ∂μ) - w b * q a b|) μ :=
    fun a b ↦ integrable_abs_sub_const
      (measurable_setIntegral_graphon V (V.measurable_treeProfile (hB_meas b)))
      (abs_setIntegral_graphon_le_one V (V.measurable_treeProfile (hB_meas b))) _
  have hcell : ∀ a b : Fin m,
      ∫ x in V.treeProfile ⁻¹' (B a),
          |(∫ y in V.treeProfile ⁻¹' (B b), V x y ∂μ) - w b * q a b| ∂μ ≤
        ∫ φ in B a, |(∫ e in B b, Q φ e ∂ν) - w b * q a b| ∂ν := by
    intro a b
    let f₁ : Ω → ℝ := fun x ↦ ∫ y in V.treeProfile ⁻¹' (B b), V x y ∂μ
    let g : (RootedTree → I) → ℝ := fun φ ↦ ∫ e in B b, Q φ e ∂ν
    let f₂ : Ω → ℝ := fun x ↦ g (V.treeProfile x)
    have hf₁_meas : Measurable f₁ :=
      measurable_setIntegral_graphon V (V.measurable_treeProfile (hB_meas b))
    have hg_meas : Measurable g := measurable_setIntegral_graphon Q (hB_meas b)
    have hf₂_meas : Measurable f₂ := hg_meas.comp V.measurable_treeProfile
    have hint_diff : Integrable (fun x ↦ |f₁ x - f₂ x|) μ :=
      integrable_abs_sub hf₁_meas
        (abs_setIntegral_graphon_le_one V (V.measurable_treeProfile (hB_meas b))) hf₂_meas
        fun x ↦ abs_setIntegral_graphon_le_one Q (hB_meas b) (V.treeProfile x)
    have hint_f₂ : Integrable (fun x ↦ |f₂ x - w b * q a b|) μ :=
      integrable_abs_sub_const hf₂_meas
        (fun x ↦ abs_setIntegral_graphon_le_one Q (hB_meas b) (V.treeProfile x)) _
    have hzero : ∫ x in V.treeProfile ⁻¹' (B a), |f₁ x - f₂ x| ∂μ ≤ 0 :=
      (setIntegral_le_integral hint_diff (ae_of_all _ fun _ ↦ abs_nonneg _)).trans_eq (hV_deg b)
    have hmap : ∫ x in V.treeProfile ⁻¹' (B a), |f₂ x - w b * q a b| ∂μ =
        ∫ φ in B a, |g φ - w b * q a b| ∂ν := by
      have hm : Measurable fun φ ↦ |g φ - w b * q a b| :=
        continuous_abs.measurable.comp (hg_meas.sub measurable_const)
      rw [← hV_law, Graphon.treeProfileLaw_def,
        setIntegral_map (hB_meas a) hm.aestronglyMeasurable V.measurable_treeProfile.aemeasurable]
    calc
      ∫ x in V.treeProfile ⁻¹' (B a), |f₁ x - w b * q a b| ∂μ
          ≤ ∫ x in V.treeProfile ⁻¹' (B a), (|f₁ x - f₂ x| + |f₂ x - w b * q a b|) ∂μ :=
            setIntegral_mono_on (hintV a b).integrableOn (hint_diff.add hint_f₂).integrableOn
              (V.measurable_treeProfile (hB_meas a)) fun x _ ↦ abs_sub_le (f₁ x) (f₂ x) _
      _ = (∫ x in V.treeProfile ⁻¹' (B a), |f₁ x - f₂ x| ∂μ) +
            ∫ x in V.treeProfile ⁻¹' (B a), |f₂ x - w b * q a b| ∂μ :=
            integral_add hint_diff.integrableOn hint_f₂.integrableOn
      _ ≤ ∫ φ in B a, |g φ - w b * q a b| ∂ν := by rw [hmap]; linarith
  refine Finset.sum_le_sum fun a _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun b _ ↦ (hintV a b).integrableOn,
    integral_finsetSum Finset.univ fun b _ ↦ (hintQ a b).integrableOn]
  exact Finset.sum_le_sum fun b _ ↦ hcell a b

private lemma fine_blockAverage_deg_err_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (V : Graphon Ω μ) {m r : ℕ} {C : Fin m → Set Ω} {w : Fin m → ℝ} {q : Fin m → Fin m → ℝ}
    (hC_meas : ∀ a, MeasurableSet (C a))
    (P_fine : Finpartition (Set.univ : Set Ω)) (hP_fine : ∀ p ∈ P_fine.parts, MeasurableSet p)
    (e : P_fine.parts ≃ Fin r) (coarse : Fin r → Fin m)
    (hC_biUnion : ∀ a : Fin m,
      C a = ⋃ s ∈ Finset.univ.filter (fun s : Fin r ↦ coarse s = a),
        ((e.symm s : P_fine.parts) : Set Ω)) :
    ∑ s : Fin r, μ.real ((e.symm s : P_fine.parts) : Set Ω) *
        ∑ c : Fin m,
          |(∑ t ∈ Finset.univ.filter (fun t : Fin r ↦ coarse t = c),
              μ.real ((e.symm t : P_fine.parts) : Set Ω) *
                (blockAverage P_fine V (e.symm s) (e.symm t) : ℝ)) -
            w c * q (coarse s) c| ≤
      ∑ a : Fin m, ∫ x in C a,
        ∑ c : Fin m, |(∫ y in C c, V x y ∂μ) - w c * q a c| ∂μ := by
  let S : Fin r → Set Ω := fun s ↦ ((e.symm s : P_fine.parts) : Set Ω)
  have hS_meas : ∀ s : Fin r, MeasurableSet (S s) := fun s ↦ hP_fine _ (e.symm s).property
  have hS_disj : Pairwise fun s t ↦ Disjoint (S s) (S t) := fun s t hst ↦
    P_fine.disjoint (e.symm s).property (e.symm t).property fun heq ↦
      hst (e.symm.injective (Subtype.ext heq))
  have hV_int : Integrable (fun z : Ω × Ω ↦ V z.1 z.2) (μ.prod μ) :=
    V.toSymmKernel.integrable_uncurry
  have hrect_block : ∀ s t : Fin r,
      (μ.real (S s) * μ.real (S t)) * (blockAverage P_fine V (e.symm s) (e.symm t) : ℝ) =
        ∫ z in S s ×ˢ S t, V z.1 z.2 ∂(μ.prod μ) := by
    intro s t
    have h1 := stepGraphonAvg_rectIntegral P_fine hP_fine V (e.symm s) (e.symm t)
    rw [SymmKernel.rectIntegral_def, SymmKernel.rectIntegral_def] at h1
    refine (?_ : ∫ z in S s ×ˢ S t,
        stepGraphonAvg (μ := μ) P_fine hP_fine V z.1 z.2 ∂(μ.prod μ) = _).symm.trans h1
    rw [setIntegral_congr_fun ((hS_meas s).prod (hS_meas t)) fun z hz ↦
        (stepGraphonAvg_apply P_fine hP_fine V hz.1 hz.2).trans
          (coe_blockAverage P_fine V _ _).symm,
      setIntegral_const, smul_eq_mul, measureReal_prod_prod]
  have hfine_cell : ∀ (s : Fin r) (c : Fin m),
      μ.real (S s) *
          |(∑ t ∈ Finset.univ.filter (fun t : Fin r ↦ coarse t = c),
              μ.real (S t) * (blockAverage P_fine V (e.symm s) (e.symm t) : ℝ)) -
            w c * q (coarse s) c| ≤
        ∫ x in S s, |(∫ y in C c, V x y ∂μ) - w c * q (coarse s) c| ∂μ := by
    intro s c
    have ha : 0 ≤ μ.real (S s) := measureReal_nonneg
    have hmul_abs : μ.real (S s) *
        |(∑ t ∈ Finset.univ.filter (fun t : Fin r ↦ coarse t = c),
            μ.real (S t) * (blockAverage P_fine V (e.symm s) (e.symm t) : ℝ)) -
          w c * q (coarse s) c| =
        |(∑ t ∈ Finset.univ.filter (fun t : Fin r ↦ coarse t = c),
            (μ.real (S s) * μ.real (S t)) * (blockAverage P_fine V (e.symm s) (e.symm t) : ℝ)) -
          μ.real (S s) * (w c * q (coarse s) c)| := by
      calc μ.real (S s) * _
          = |μ.real (S s)| * _ := by rw [abs_of_nonneg ha]
        _ = _ := by
            rw [← abs_mul, mul_sub, Finset.mul_sum]
            congr 2; exact Finset.sum_congr rfl fun t _ ↦ by ring
    have hsum_rect : (∑ t ∈ Finset.univ.filter (fun t : Fin r ↦ coarse t = c),
          (μ.real (S s) * μ.real (S t)) * (blockAverage P_fine V (e.symm s) (e.symm t) : ℝ)) =
        ∫ x in S s, (∫ y in C c, V x y ∂μ) ∂μ := by
      simp_rw [hrect_block]
      rw [← integral_biUnion_finset _ (fun t _ ↦ (hS_meas s).prod (hS_meas t))
          (fun _ _ _ _ hne ↦ Disjoint.set_prod_right (hS_disj hne) _ _)
          fun _ _ ↦ hV_int.integrableOn,
        show (⋃ t ∈ Finset.univ.filter (fun t : Fin r ↦ coarse t = c), S s ×ˢ S t) = S s ×ˢ C c
          by ext ⟨x, y⟩; simp [hC_biUnion c, S],
        setIntegral_prod _ hV_int.integrableOn]
    rw [hmul_abs, hsum_rect, show μ.real (S s) * (w c * q (coarse s) c) =
        ∫ _x in S s, w c * q (coarse s) c ∂μ by rw [setIntegral_const, smul_eq_mul],
      ← integral_sub (integrable_bounded_measurable (measurable_setIntegral_graphon V (hC_meas c))
        (abs_setIntegral_graphon_le_one V (hC_meas c))).integrableOn
        (integrableOn_const (measure_ne_top μ _))]
    exact abs_integral_le_integral_abs
  have hint_c : ∀ a c : Fin m,
      Integrable (fun x ↦ |(∫ y in C c, V x y ∂μ) - w c * q a c|) μ := fun a c ↦
    integrable_abs_sub_const (measurable_setIntegral_graphon V (hC_meas c))
      (abs_setIntegral_graphon_le_one V (hC_meas c)) _
  calc
    ∑ s : Fin r, μ.real (S s) * ∑ c : Fin m, _
        ≤ ∑ s : Fin r,
            ∫ x in S s, ∑ c : Fin m, |(∫ y in C c, V x y ∂μ) - w c * q (coarse s) c| ∂μ :=
          Finset.sum_le_sum fun s _ ↦ by
            rw [Finset.mul_sum, integral_finsetSum Finset.univ fun c _ ↦
              (hint_c (coarse s) c).integrableOn]
            exact Finset.sum_le_sum fun c _ ↦ hfine_cell s c
    _ = ∑ a : Fin m, ∑ s ∈ Finset.univ.filter (fun s : Fin r ↦ coarse s = a),
          ∫ x in S s, ∑ c : Fin m, |(∫ y in C c, V x y ∂μ) - w c * q a c| ∂μ := by
          rw [← Finset.sum_fiberwise Finset.univ coarse]
          exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun s hs ↦ by
            rw [(Finset.mem_filter.mp hs).2]
    _ = ∑ a : Fin m, ∫ x in C a, ∑ c : Fin m, |(∫ y in C c, V x y ∂μ) - w c * q a c| ∂μ :=
          Finset.sum_congr rfl fun a _ ↦ by
            rw [← integral_biUnion_finset _ (fun s _ ↦ hS_meas s)
              (fun _ _ _ _ hne ↦ hS_disj hne)
              (fun _ _ ↦ (integrable_finsetSum Finset.univ fun c _ ↦ hint_c a c).integrableOn),
              ← hC_biUnion a]

private lemma exists_fine_refinement_of_coarse
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (V : Graphon Ω μ) {m : ℕ} {C : Fin m → Set Ω} {w : Fin m → ℝ} {q : Fin m → Fin m → ℝ}
    (hC_meas : ∀ a, MeasurableSet (C a))
    (hC_disj : Pairwise fun a b ↦ Disjoint (C a) (C b))
    (hC_univ : (⋃ a : Fin m, C a) = Set.univ)
    (hC_real : ∀ a, μ.real (C a) = w a) (hw_pos : ∀ a, 0 < w a)
    {ε : ℝ} (hε : 0 < ε) {δ_deg : ℝ}
    (hdeg : ∑ a : Fin m, ∫ x in C a,
      ∑ b : Fin m, |(∫ y in C b, V x y ∂μ) - w b * q a b| ∂μ ≤ δ_deg) :
    ∃ (r : ℕ) (_ : NeZero r) (P_fine : Finpartition (Set.univ : Set Ω))
      (hP_fine : ∀ p ∈ P_fine.parts, MeasurableSet p)
      (e : P_fine.parts ≃ Fin r) (coarse : Fin r → Fin m),
      cutNorm μ (V.toSymmKernel - (stepGraphonAvg (μ := μ) P_fine hP_fine V).toSymmKernel) ≤
          ε / 10 ∧
        (∀ a : Fin m,
          ∑ s ∈ Finset.univ.filter (fun s : Fin r ↦ coarse s = a),
            μ.real ((e.symm s : P_fine.parts) : Set Ω) = w a) ∧
        ∑ s : Fin r, μ.real ((e.symm s : P_fine.parts) : Set Ω) *
          ∑ c : Fin m,
            |(∑ t ∈ Finset.univ.filter (fun t : Fin r ↦ coarse t = c),
                μ.real ((e.symm t : P_fine.parts) : Set Ω) *
                  (blockAverage P_fine V (e.symm s) (e.symm t) : ℝ)) -
              w c * q (coarse s) c| ≤ δ_deg := by
  classical
  have hC_ne : ∀ a : Fin m, (C a).Nonempty := fun a ↦ by
    rw [← Set.ne_empty_iff_nonempty]
    exact fun hemp ↦ (hw_pos a).ne' (by rw [← hC_real a, hemp, measureReal_empty])
  let P_coarse : Finpartition (Set.univ : Set Ω) :=
    { parts := Finset.univ.image C
      supIndep := Finset.supIndep_iff_pairwiseDisjoint.mpr fun s hs t ht hst ↦ by
        obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hs
        obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp ht
        exact hC_disj fun hab ↦ hst (hab ▸ rfl)
      sup_parts := by
        rw [Finset.sup_id_set_eq_sUnion, Finset.coe_image, Finset.coe_univ, Set.image_univ,
          Set.sUnion_range, hC_univ]
      bot_notMem := fun hemp ↦ by
        obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hemp; exact (hC_ne a).ne_empty ha }
  have hP_coarse : ∀ p ∈ P_coarse.parts, MeasurableSet p := fun p hp ↦ by
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hp; exact hC_meas a
  let n_step : ℕ := Nat.ceil (1 / (ε / 10) ^ 2)
  obtain ⟨P_fine, hP_fine, hQP, _, hgood | henergy⟩ :=
    exists_partition_cutNorm_le_or_energy_add_mul_sq_lt μ V (by positivity : 0 ≤ ε / 10)
      n_step P_coarse hP_coarse
  swap
  · exfalso
    have hE_le := graphonPartitionEnergy_le_one μ P_fine hP_fine V
    have hE_nn := graphonPartitionEnergy_nonneg μ P_coarse hP_coarse V
    have hε10_sq : 0 < (ε / 10) ^ 2 := by positivity
    have hle : 1 ≤ (n_step : ℝ) * (ε / 10) ^ 2 :=
      calc (1 : ℝ) = (1 / (ε / 10) ^ 2) * (ε / 10) ^ 2 := by field_simp
        _ ≤ (n_step : ℝ) * (ε / 10) ^ 2 := mul_le_mul_of_nonneg_right (Nat.le_ceil _) hε10_sq.le
    push_cast at henergy; linarith
  have huniv_ne : (Set.univ : Set Ω) ≠ ∅ := fun h ↦
    zero_ne_one ((measure_empty (μ := μ)).symm.trans (h ▸ measure_univ))
  let r : ℕ := P_fine.parts.card
  have hr_nz : NeZero r := ⟨(Finset.card_pos.mpr (P_fine.parts_nonempty huniv_ne)).ne'⟩
  let e : P_fine.parts ≃ Fin r := Fintype.equivFinOfCardEq (Fintype.card_coe P_fine.parts)
  have hex_coarse : ∀ s : Fin r,
      ∃ a : Fin m, ((e.symm s : P_fine.parts) : Set Ω) ⊆ C a := fun s ↦ by
    obtain ⟨p, hp, hsub⟩ := hQP (e.symm s).property
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hp
    exact ⟨a, hsub⟩
  choose coarse hcoarse_sub using hex_coarse
  have hC_biUnion : ∀ a : Fin m,
      C a = ⋃ s ∈ Finset.univ.filter (fun s : Fin r ↦ coarse s = a),
        ((e.symm s : P_fine.parts) : Set Ω) := fun a ↦ by
    ext x
    simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun hx ↦ ?_, fun ⟨s, hs, hxs⟩ ↦ hs ▸ hcoarse_sub s hxs⟩
    let s := e (P_fine.indexedPartition.index x)
    have hxs : x ∈ ((e.symm s : P_fine.parts) : Set Ω) := by
      simpa [s] using P_fine.indexedPartition.mem_index x
    exact ⟨s, by by_contra hne; exact Set.disjoint_left.mp (hC_disj hne) (hcoarse_sub s hxs) hx,
      hxs⟩
  have hS_disj : Pairwise fun s t : Fin r ↦
      Disjoint ((e.symm s : P_fine.parts) : Set Ω) ((e.symm t : P_fine.parts) : Set Ω) :=
    fun s t hst ↦ P_fine.disjoint (e.symm s).property (e.symm t).property fun heq ↦
      hst (e.symm.injective (Subtype.ext heq))
  have hfiber_sum : ∀ a : Fin m,
      ∑ s ∈ Finset.univ.filter (fun s : Fin r ↦ coarse s = a),
        μ.real ((e.symm s : P_fine.parts) : Set Ω) = w a := fun a ↦ by
    rw [← measureReal_biUnion_finset (f := fun s ↦ ((e.symm s : P_fine.parts) : Set Ω))
        (fun _ _ _ _ hne ↦ hS_disj hne) (fun s _ ↦ hP_fine _ (e.symm s).property)
        (fun _ _ ↦ measure_ne_top μ _),
      ← hC_biUnion a, hC_real a]
  exact ⟨r, hr_nz, P_fine, hP_fine, e, coarse, hgood, hfiber_sum,
    (fine_blockAverage_deg_err_le V hC_meas P_fine hP_fine e coarse hC_biUnion).trans hdeg⟩

end FineRefinement

/-! ### 4. Two-Scale Integer Rounding and Error Estimates -/

section IntegerRounding

private lemma sum_card_fiber {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β] (g : α → β) :
    (∑ b : β, (Finset.univ.filter fun a : α ↦ g a = b).card) = Fintype.card α := by
  classical
  rw [← Finset.card_biUnion fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ h₁ h₂ ↦
    hne ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2)]
  rw [show (Finset.univ.biUnion fun b : β ↦ Finset.univ.filter fun a : α ↦ g a = b) =
    Finset.univ by ext a; simp, Finset.card_univ]

private lemma exists_coarse_weights_round {m : ℕ} (hm : 0 < m)
    {w : Fin m → ℝ} (hw_pos : ∀ a, 0 < w a) (hw_sum : ∑ a : Fin m, w a = 1)
    {L : ℕ} (hL : m < L) :
    ∃ p : Fin m → ℕ,
      (∀ a : Fin m, 1 ≤ p a) ∧ ∑ a : Fin m, p a = L ∧
      ∑ a : Fin m, |((p a : ℝ) / (L : ℝ)) - w a| ≤ 2 * ((m : ℝ) ^ 2 / (L : ℝ)) := by
  classical
  let a₀ : Fin m := ⟨0, hm⟩
  let p_base : Fin m → ℕ := fun a ↦ Nat.floor (((L - m : ℕ) : ℝ) * w a) + 1
  have hp_base_le : ∀ a : Fin m, (p_base a : ℝ) ≤ ((L - m : ℕ) : ℝ) * w a + 1 := fun a ↦ by
    dsimp only [p_base]; push_cast
    linarith [Nat.floor_le (mul_nonneg (Nat.cast_nonneg (L - m)) (hw_pos a).le)]
  have hp_base_gt : ∀ a : Fin m, ((L - m : ℕ) : ℝ) * w a < (p_base a : ℝ) := fun a ↦ by
    dsimp only [p_base]; push_cast; exact Nat.lt_floor_add_one _
  have hLm_cast : ((L - m : ℕ) : ℝ) = (L : ℝ) - (m : ℝ) := Nat.cast_sub hL.le
  have hsum_le : ∑ a : Fin m, p_base a ≤ L := by
    have hR : (∑ a : Fin m, (p_base a : ℝ)) ≤ (L : ℝ) :=
      calc (∑ a : Fin m, (p_base a : ℝ))
          ≤ ∑ a : Fin m, (((L - m : ℕ) : ℝ) * w a + 1) := Finset.sum_le_sum fun a _ ↦ hp_base_le a
        _ = (L : ℝ) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, hw_sum, hLm_cast]; simp
    exact_mod_cast hR
  have hrem_le : L - ∑ a : Fin m, p_base a ≤ m := by
    have hR : ((L - m : ℕ) : ℝ) ≤ ∑ a : Fin m, (p_base a : ℝ) :=
      calc ((L - m : ℕ) : ℝ) = ∑ a : Fin m, ((L - m : ℕ) : ℝ) * w a := by
            rw [← Finset.mul_sum, hw_sum, mul_one]
        _ ≤ ∑ a : Fin m, (p_base a : ℝ) := Finset.sum_le_sum fun a _ ↦ (hp_base_gt a).le
    have hnat : L - m ≤ ∑ a : Fin m, p_base a := by exact_mod_cast hR
    omega
  let rem : ℕ := L - ∑ a : Fin m, p_base a
  let p : Fin m → ℕ := fun a ↦ if a = a₀ then p_base a + rem else p_base a
  have hp_pos : ∀ a : Fin m, 1 ≤ p a := fun a ↦ by dsimp only [p, p_base]; split_ifs <;> omega
  have hp_sum : ∑ a : Fin m, p a = L := by
    have hadd : ∑ a : Fin m, p a = (∑ a : Fin m, p_base a) + rem := by
      rw [← Finset.add_sum_erase Finset.univ p (Finset.mem_univ a₀),
        ← Finset.add_sum_erase Finset.univ p_base (Finset.mem_univ a₀)]
      have her : ∑ a ∈ Finset.univ.erase a₀, p a = ∑ a ∈ Finset.univ.erase a₀, p_base a :=
        Finset.sum_congr rfl fun a ha ↦ by simp [p, (Finset.mem_erase.mp ha).1]
      simp only [p, ↓reduceIte, her]; omega
    dsimp only [rem] at hadd; omega
  have hpt_err : ∀ a : Fin m, |((p a : ℝ) / (L : ℝ)) - w a| ≤ (2 * (m : ℝ)) / (L : ℝ) := by
    intro a
    have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (hm.trans hL)
    have hwa_le : w a ≤ 1 := hw_sum ▸
      Finset.single_le_sum (f := w) (fun c _ ↦ (hw_pos c).le) (Finset.mem_univ a)
    have hp_le_base : (p a : ℝ) ≤ (p_base a : ℝ) + (m : ℝ) := by
      exact_mod_cast (show p a ≤ p_base a + m by
        dsimp only [p]; split_ifs <;> [exact Nat.add_le_add_left hrem_le _; omega])
    have hp_ge_base : (p_base a : ℝ) ≤ (p a : ℝ) := by
      exact_mod_cast (show p_base a ≤ p a by dsimp only [p]; split_ifs <;> omega)
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hle_b := hp_base_le a; have hgt_b := (hp_base_gt a).le
    rw [hLm_cast] at hle_b hgt_b
    have hmw0 : 0 ≤ (m : ℝ) * w a := mul_nonneg (by positivity) (hw_pos a).le
    have hmw1 : (m : ℝ) * w a ≤ (m : ℝ) := mul_le_of_le_one_right (by positivity) hwa_le
    have habs : |(p a : ℝ) - (L : ℝ) * w a| ≤ 2 * (m : ℝ) :=
      abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    rw [show ((p a : ℝ) / (L : ℝ)) - w a = ((p a : ℝ) - (L : ℝ) * w a) / (L : ℝ) by field_simp,
      abs_div, abs_of_pos hL_pos]
    exact div_le_div_of_nonneg_right habs hL_pos.le
  refine ⟨p, hp_pos, hp_sum, ?_⟩
  calc ∑ a : Fin m, |((p a : ℝ) / (L : ℝ)) - w a|
      ≤ ∑ _a : Fin m, (2 * (m : ℝ)) / (L : ℝ) := Finset.sum_le_sum fun a _ ↦ hpt_err a
    _ = 2 * ((m : ℝ) ^ 2 / (L : ℝ)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

private def coarseScaleMat {m : ℕ} (K : ℕ) (q : Fin m → Fin m → ℝ) (a b : Fin m) : ℕ :=
  if a = b then min (2 * K - 1) (Nat.floor ((2 * K : ℝ) * q a b))
  else Nat.floor ((2 * K : ℝ) * q a b)

private lemma coarseDegMat_props {m : ℕ} {K L : ℕ} (hK : 1 ≤ K) (hL_pos : 0 < L)
    {w : Fin m → ℝ} {q : Fin m → Fin m → ℝ}
    (hq_mem : ∀ a b, q a b ∈ Set.Icc (0 : ℝ) 1) (hq_symm : ∀ a b, q a b = q b a)
    {p : Fin m → ℕ} (hp_pos : ∀ a, 1 ≤ p a) (hp_sum : ∑ a, p a = L)
    (hp_err : ∑ a : Fin m, |((p a : ℝ) / (L : ℝ)) - w a| ≤ 2 * ((m : ℝ) ^ 2 / (L : ℝ))) :
    let N_coarse : Fin m → ℕ := fun a ↦ 2 * K * p a
    let D : Matrix (Fin m) (Fin m) ℕ := fun a b ↦ coarseScaleMat K q a b * p b
    (∀ a : Fin m, Even (N_coarse a * D a a) ∧ D a a < N_coarse a) ∧
      (∀ a c : Fin m, a ≠ c → D a c ≤ N_coarse c) ∧
      (∀ a c : Fin m, N_coarse a * D a c = N_coarse c * D c a) ∧
      (∀ a : Fin m,
        ∑ c : Fin m, |(D a c : ℝ) / ((2 * K * L : ℕ) : ℝ) - w c * q a c| ≤
          1 / (2 * (K : ℝ)) + 2 * ((m : ℝ) ^ 2 / (L : ℝ))) := by
  intro N_coarse D
  have hscale_symm : ∀ a c : Fin m, coarseScaleMat K q a c = coarseScaleMat K q c a := fun a c ↦ by
    simp only [coarseScaleMat, hq_symm a c, eq_comm]
  have hfloor_le : ∀ a c : Fin m, Nat.floor ((2 * K : ℝ) * q a c) ≤ 2 * K := fun a c ↦
    Nat.floor_le_of_le (by simpa using mul_le_of_le_one_right (by positivity) (hq_mem a c).2)
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine fun a ↦ ⟨⟨K * p a * D a a, by dsimp only [N_coarse]; ring⟩,
      Nat.mul_lt_mul_of_pos_right (by
        simp only [coarseScaleMat, ↓reduceIte]
        have := min_le_left (2 * K - 1) (Nat.floor ((2 * K : ℝ) * q a a)); omega) (hp_pos a)⟩
  · intro a c hac; simp only [D, N_coarse, coarseScaleMat, hac, ↓reduceIte]
    exact Nat.mul_le_mul_right (p c) (hfloor_le a c)
  · intro a c; dsimp only [N_coarse, D]; rw [hscale_symm a c]; ring
  · intro a
    have hK_pos : (0 : ℝ) < 2 * (K : ℝ) := by linarith [show (0 : ℝ) < (K : ℝ) by exact_mod_cast hK]
    have hL_posR : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL_pos
    have hscale_err : ∀ c : Fin m,
        |(coarseScaleMat K q a c : ℝ) / (2 * (K : ℝ)) - q a c| ≤ 1 / (2 * (K : ℝ)) := fun c ↦ by
      have habs : |(coarseScaleMat K q a c : ℝ) - (2 * K : ℝ) * q a c| ≤ 1 := by
        dsimp only [coarseScaleMat]
        set f := Nat.floor ((2 * K : ℝ) * q a c)
        have hf_le : (f : ℝ) ≤ (2 * K : ℝ) * q a c :=
          Nat.floor_le (mul_nonneg hK_pos.le (hq_mem a c).1)
        have hf_lt : (2 * K : ℝ) * q a c < (f : ℝ) + 1 := Nat.lt_floor_add_one _
        split_ifs with hac
        · rcases le_or_gt (2 * K - 1) f with hle | hgt
          · rw [min_eq_left hle, Nat.cast_sub (by omega : 1 ≤ 2 * K)]; push_cast
            have hge : 2 * (K : ℝ) - 1 ≤ (f : ℝ) := by
              rw [← Nat.cast_ofNat, ← Nat.cast_mul, ← Nat.cast_one,
                ← Nat.cast_sub (by omega : 1 ≤ 2 * K)]
              exact_mod_cast hle
            have hle2 := mul_le_of_le_one_right hK_pos.le (hq_mem a c).2
            exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
          · rw [min_eq_right hgt.le]; exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
        · exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
      rw [show (coarseScaleMat K q a c : ℝ) / (2 * (K : ℝ)) - q a c =
          ((coarseScaleMat K q a c : ℝ) - (2 * K : ℝ) * q a c) / (2 * (K : ℝ)) by field_simp,
        abs_div, abs_of_pos hK_pos]
      exact div_le_div_of_nonneg_right habs hK_pos.le
    have hpt : ∀ c : Fin m,
        |(D a c : ℝ) / ((2 * K * L : ℕ) : ℝ) - w c * q a c| ≤
          (1 / (2 * (K : ℝ))) * ((p c : ℝ) / (L : ℝ)) + |((p c : ℝ) / (L : ℝ)) - w c| := fun c ↦ by
      have hD_eq : (D a c : ℝ) / ((2 * K * L : ℕ) : ℝ) =
          ((coarseScaleMat K q a c : ℝ) / (2 * (K : ℝ))) * ((p c : ℝ) / (L : ℝ)) := by
        dsimp only [D]; push_cast; field_simp
      rw [hD_eq, show ((coarseScaleMat K q a c : ℝ) / (2 * (K : ℝ))) * ((p c : ℝ) / (L : ℝ)) -
          w c * q a c =
          (((coarseScaleMat K q a c : ℝ) / (2 * (K : ℝ)) - q a c) * ((p c : ℝ) / (L : ℝ))) +
            q a c * (((p c : ℝ) / (L : ℝ)) - w c) by ring]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (p c : ℝ) / (L : ℝ))]
        exact mul_le_mul_of_nonneg_right (hscale_err c) (by positivity)
      · rw [abs_mul, abs_of_nonneg (hq_mem a c).1]
        exact mul_le_of_le_one_left (abs_nonneg _) (hq_mem a c).2
    have hp_sum_div : ∑ c : Fin m, ((p c : ℝ) / (L : ℝ)) = 1 := by
      rw [← Finset.sum_div, show (∑ c : Fin m, (p c : ℝ)) = (L : ℝ) by exact_mod_cast hp_sum,
        div_self hL_posR.ne']
    calc ∑ c : Fin m, |(D a c : ℝ) / ((2 * K * L : ℕ) : ℝ) - w c * q a c|
        ≤ ∑ c : Fin m, ((1 / (2 * (K : ℝ))) * ((p c : ℝ) / (L : ℝ)) +
            |((p c : ℝ) / (L : ℝ)) - w c|) := Finset.sum_le_sum fun c _ ↦ hpt c
      _ ≤ 1 / (2 * (K : ℝ)) + 2 * ((m : ℝ) ^ 2 / (L : ℝ)) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, hp_sum_div, mul_one]; linarith

private lemma exists_map_card_fiber_eq {N r : ℕ} {n_fine : Fin r → ℕ}
    (hsum : ∑ s : Fin r, n_fine s = N) :
    ∃ φ : Fin N → Fin r,
      ∀ s : Fin r, (Finset.univ.filter fun i : Fin N ↦ φ i = s).card = n_fine s := by
  let α : (Σ s : Fin r, Fin (n_fine s)) ≃ Fin N :=
    Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma, hsum])
  refine ⟨fun i ↦ (α.symm i).1, fun s ↦ ?_⟩
  symm; rw [← Fintype.card_fin (n_fine s), ← Finset.card_univ]
  refine Finset.card_bij (fun (k : Fin (n_fine s)) _ ↦ α ⟨s, k⟩) (fun k _ ↦ by simp)
    (fun k₁ _ k₂ _ h ↦ eq_of_heq (Sigma.mk.inj_iff.mp (α.injective h)).2) fun i hi ↦ ?_
  obtain ⟨_, hi⟩ := Finset.mem_filter.mp hi
  rcases hα : α.symm i with ⟨s', k⟩
  have hs' : s' = s := by simpa [hα] using hi
  subst hs'; exact ⟨k, Finset.mem_univ k, by rw [← hα, α.apply_symm_apply]⟩

private lemma exists_fine_counts {m r K L : ℕ} [NeZero r] (hK : 1 ≤ K) (hL_pos : 0 < L)
    (coarse : Fin r → Fin m) {w : Fin m → ℝ} (hw_pos : ∀ a, 0 < w a)
    {μ_fine : Fin r → ℝ} (hμ_nn : ∀ s, 0 ≤ μ_fine s)
    (hμ_fiber : ∀ a : Fin m,
      ∑ s ∈ Finset.univ.filter (fun s : Fin r ↦ coarse s = a), μ_fine s = w a)
    {p : Fin m → ℕ} (hp_sum : ∑ a : Fin m, p a = L)
    (hp_err : ∑ a : Fin m, |((p a : ℝ) / (L : ℝ)) - w a| ≤ 2 * ((m : ℝ) ^ 2 / (L : ℝ))) :
    ∃ n_fine : Fin r → ℕ,
      (∀ a : Fin m,
        ∑ s ∈ Finset.univ.filter (fun s : Fin r ↦ coarse s = a), n_fine s = 2 * K * p a) ∧
      ∑ s : Fin r, n_fine s = 2 * K * L ∧
      ∑ s : Fin r, |((n_fine s : ℝ) / ((2 * K * L : ℕ) : ℝ)) - μ_fine s| ≤
        ((r : ℝ) ^ 2 / ((2 * K * L : ℕ) : ℝ)) + 2 * ((m : ℝ) ^ 2 / (L : ℝ)) := by
  classical
  let N : ℕ := 2 * K * L
  let N_coarse : Fin m → ℕ := fun a ↦ 2 * K * p a
  let fiber : Fin m → Finset (Fin r) := fun a ↦ Finset.univ.filter fun s : Fin r ↦ coarse s = a
  have hfib_ne : ∀ a : Fin m, (fiber a).Nonempty := fun a ↦ by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have h0 := hw_pos a
    rw [← hμ_fiber a, show (Finset.univ.filter fun s : Fin r ↦ coarse s = a) = ∅ from hemp,
      Finset.sum_empty] at h0
    exact lt_irrefl 0 h0
  let s_rep : Fin m → Fin r := fun a ↦ (fiber a).min' (hfib_ne a)
  let n_base : Fin r → ℕ :=
    fun s ↦ Nat.floor ((N_coarse (coarse s) : ℝ) * (μ_fine s / w (coarse s)))
  have hn_base_le : ∀ s : Fin r,
      (n_base s : ℝ) ≤ (N_coarse (coarse s) : ℝ) * (μ_fine s / w (coarse s)) := fun s ↦
    Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (div_nonneg (hμ_nn s) (hw_pos _).le))
  have hn_base_gt : ∀ s : Fin r,
      (N_coarse (coarse s) : ℝ) * (μ_fine s / w (coarse s)) < (n_base s : ℝ) + 1 :=
    fun _ ↦ Nat.lt_floor_add_one _
  have hsum_base_le : ∀ a : Fin m, ∑ s ∈ fiber a, n_base s ≤ N_coarse a := fun a ↦ by
    have hR : (∑ s ∈ fiber a, (n_base s : ℝ)) ≤ (N_coarse a : ℝ) :=
      calc (∑ s ∈ fiber a, (n_base s : ℝ))
          ≤ ∑ s ∈ fiber a, (N_coarse a : ℝ) * (μ_fine s / w a) :=
            Finset.sum_le_sum fun s hs ↦ by simpa [(Finset.mem_filter.mp hs).2] using hn_base_le s
        _ = (N_coarse a : ℝ) := by
            rw [← Finset.mul_sum, ← Finset.sum_div, hμ_fiber a, div_self (hw_pos a).ne', mul_one]
    exact_mod_cast hR
  let rem : Fin m → ℕ := fun a ↦ N_coarse a - ∑ s ∈ fiber a, n_base s
  have hrem_le : ∀ a : Fin m, rem a ≤ r := fun a ↦ by
    have hR : (N_coarse a : ℝ) ≤ (∑ s ∈ fiber a, (n_base s : ℝ)) + ((fiber a).card : ℝ) :=
      calc (N_coarse a : ℝ)
          = ∑ s ∈ fiber a, (N_coarse a : ℝ) * (μ_fine s / w a) := by
            rw [← Finset.mul_sum, ← Finset.sum_div, hμ_fiber a, div_self (hw_pos a).ne', mul_one]
        _ = ∑ s ∈ fiber a, (N_coarse (coarse s) : ℝ) * (μ_fine s / w (coarse s)) :=
            Finset.sum_congr rfl fun s hs ↦ by rw [(Finset.mem_filter.mp hs).2]
        _ ≤ ∑ s ∈ fiber a, ((n_base s : ℝ) + 1) := Finset.sum_le_sum fun s _ ↦ (hn_base_gt s).le
        _ = (∑ s ∈ fiber a, (n_base s : ℝ)) + ((fiber a).card : ℝ) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcard_le : (fiber a).card ≤ r := (Finset.card_le_univ _).trans_eq (Fintype.card_fin r)
    have hnat : N_coarse a ≤ (∑ s ∈ fiber a, n_base s) + (fiber a).card := by exact_mod_cast hR
    dsimp only [rem]; omega
  let n_fine : Fin r → ℕ :=
    fun s ↦ if s = s_rep (coarse s) then n_base s + rem (coarse s) else n_base s
  have hn_fiber : ∀ a : Fin m, ∑ s ∈ fiber a, n_fine s = N_coarse a := fun a ↦ by
    have hmem : s_rep a ∈ fiber a := Finset.min'_mem _ _
    rw [← Finset.add_sum_erase (fiber a) n_fine hmem]
    have her : ∑ s ∈ (fiber a).erase (s_rep a), n_fine s =
        ∑ s ∈ (fiber a).erase (s_rep a), n_base s :=
      Finset.sum_congr rfl fun s hs ↦ by
        simp [n_fine, (Finset.mem_filter.mp (Finset.mem_erase.mp hs).2).2,
          (Finset.mem_erase.mp hs).1]
    simp only [n_fine, (Finset.mem_filter.mp hmem).2, ↓reduceIte, her]
    have hrestore := Finset.add_sum_erase (fiber a) n_base hmem
    have hle := hsum_base_le a; dsimp only [rem]; omega
  have hn_total : ∑ s : Fin r, n_fine s = N := by
    rw [← Finset.sum_fiberwise Finset.univ coarse n_fine]
    simp_rw [show ∀ a : Fin m,
        (Finset.univ.filter fun s : Fin r ↦ coarse s = a) = fiber a from fun _ ↦ rfl, hn_fiber]
    dsimp only [N_coarse, N]; rw [← Finset.mul_sum, hp_sum]
  refine ⟨n_fine, hn_fiber, hn_total, ?_⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by dsimp only [N]; positivity : 0 < N)
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (NeZero.pos r)
  have hpt_err : ∀ s : Fin r,
      |((n_fine s : ℝ) / (N : ℝ)) - μ_fine s| ≤
        (r : ℝ) / (N : ℝ) +
          |((p (coarse s) : ℝ) / (L : ℝ)) - w (coarse s)| * (μ_fine s / w (coarse s)) := by
    intro s
    let a := coarse s
    have h1 : (n_fine s : ℝ) ≤ (n_base s : ℝ) + (r : ℝ) := by
      exact_mod_cast (show n_fine s ≤ n_base s + r by
        dsimp only [n_fine]; split_ifs <;> [exact Nat.add_le_add_left (hrem_le a) _; omega])
    have h2 : (n_base s : ℝ) ≤ (n_fine s : ℝ) := by
      exact_mod_cast (show n_base s ≤ n_fine s by dsimp only [n_fine]; split_ifs <;> omega)
    have hn_le_r : |(n_fine s : ℝ) - (N_coarse a : ℝ) * (μ_fine s / w a)| ≤ (r : ℝ) :=
      abs_sub_le_iff.mpr ⟨by linarith [hn_base_le s], by linarith [hn_base_gt s]⟩
    have hdiv1 : |((n_fine s : ℝ) / (N : ℝ)) -
        ((p a : ℝ) / (L : ℝ)) * (μ_fine s / w a)| ≤ (r : ℝ) / (N : ℝ) := by
      have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
      have hL_posR : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL_pos
      rw [← (show (N_coarse a : ℝ) / (N : ℝ) = (p a : ℝ) / (L : ℝ) by
            dsimp only [N_coarse, N]; push_cast; field_simp),
        show ((n_fine s : ℝ) / (N : ℝ)) - ((N_coarse a : ℝ) / (N : ℝ)) * (μ_fine s / w a) =
          ((n_fine s : ℝ) - (N_coarse a : ℝ) * (μ_fine s / w a)) / (N : ℝ) by field_simp,
        abs_div, abs_of_pos hN_pos]
      exact div_le_div_of_nonneg_right hn_le_r hN_pos.le
    have hdiv2 : |((p a : ℝ) / (L : ℝ)) * (μ_fine s / w a) - μ_fine s| =
        |((p a : ℝ) / (L : ℝ)) - w a| * (μ_fine s / w a) := by
      have hw_ne : w a ≠ 0 := (hw_pos a).ne'
      rw [show ((p a : ℝ) / (L : ℝ)) * (μ_fine s / w a) - μ_fine s =
          (((p a : ℝ) / (L : ℝ)) - w a) * (μ_fine s / w a) by field_simp,
        abs_mul, abs_of_nonneg (div_nonneg (hμ_nn s) (hw_pos a).le)]
    exact (abs_sub_le ((n_fine s : ℝ) / (N : ℝ))
      (((p a : ℝ) / (L : ℝ)) * (μ_fine s / w a)) (μ_fine s)).trans (by linarith)
  have hfib_sum : ∀ a : Fin m,
      ∑ s ∈ fiber a, |((n_fine s : ℝ) / (N : ℝ)) - μ_fine s| ≤
        ((fiber a).card : ℝ) * ((r : ℝ) / (N : ℝ)) + |((p a : ℝ) / (L : ℝ)) - w a| := fun a ↦
    calc ∑ s ∈ fiber a, |((n_fine s : ℝ) / (N : ℝ)) - μ_fine s|
        ≤ ∑ s ∈ fiber a, ((r : ℝ) / (N : ℝ) +
            |((p a : ℝ) / (L : ℝ)) - w a| * (μ_fine s / w a)) :=
          Finset.sum_le_sum fun s hs ↦ by simpa [(Finset.mem_filter.mp hs).2] using hpt_err s
      _ = ((fiber a).card : ℝ) * ((r : ℝ) / (N : ℝ)) + |((p a : ℝ) / (L : ℝ)) - w a| := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum,
            ← Finset.sum_div, hμ_fiber a, div_self (hw_pos a).ne', mul_one]
  have hsum_card : ∑ a : Fin m, ((fiber a).card : ℝ) = (r : ℝ) := by
    exact_mod_cast (sum_card_fiber coarse).trans (Fintype.card_fin r)
  calc ∑ s : Fin r, |((n_fine s : ℝ) / (N : ℝ)) - μ_fine s|
      = ∑ a : Fin m, ∑ s ∈ fiber a, |((n_fine s : ℝ) / (N : ℝ)) - μ_fine s| :=
        (Finset.sum_fiberwise Finset.univ coarse _).symm
    _ ≤ ∑ a : Fin m,
          (((fiber a).card : ℝ) * ((r : ℝ) / (N : ℝ)) + |((p a : ℝ) / (L : ℝ)) - w a|) :=
          Finset.sum_le_sum fun a _ ↦ hfib_sum a
    _ ≤ ((r : ℝ) ^ 2 / (N : ℝ)) + 2 * ((m : ℝ) ^ 2 / (L : ℝ)) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, hsum_card,
            show (r : ℝ) * ((r : ℝ) / (N : ℝ)) = ((r : ℝ) ^ 2 / (N : ℝ)) by ring]
          linarith [hp_err]

private lemma normalized_deg_err_le {N r m : ℕ} (hN : 0 < N)
    (coarse : Fin r → Fin m) (φ : Fin N → Fin r)
    (μ_fine : Fin r → ℝ) (hμ_nn : ∀ s, 0 ≤ μ_fine s)
    (w : Fin m → ℝ) (hw_pos : ∀ a, 0 < w a) (hw_sum : ∑ a, w a = 1)
    (hμ_fiber : ∀ a : Fin m,
      ∑ s ∈ Finset.univ.filter (fun s : Fin r ↦ coarse s = a), μ_fine s = w a)
    (b : Fin r → Fin r → ℝ) (hb_mem : ∀ s t, b s t ∈ Set.Icc (0 : ℝ) 1)
    (q : Fin m → Fin m → ℝ) (hq_mem : ∀ a c, q a c ∈ Set.Icc (0 : ℝ) 1)
    (D : Matrix (Fin m) (Fin m) ℕ) {Δ_wt Δ_fine Δ_D : ℝ}
    (hwt : ∑ s : Fin r,
      |(((Finset.univ.filter fun i : Fin N ↦ φ i = s).card : ℝ) / (N : ℝ)) - μ_fine s| ≤ Δ_wt)
    (hfine : ∑ s : Fin r, μ_fine s *
      ∑ c : Fin m,
        |(∑ t ∈ Finset.univ.filter (fun t : Fin r ↦ coarse t = c), μ_fine t * b s t) -
          w c * q (coarse s) c| ≤ Δ_fine)
    (hD : ∀ a : Fin m, ∑ c : Fin m, |(D a c : ℝ) / (N : ℝ) - w c * q a c| ≤ Δ_D) :
    (5 / ((N : ℝ) ^ 2)) *
        ∑ s : Fin r, ((Finset.univ.filter fun i : Fin N ↦ φ i = s).card : ℝ) *
          ∑ c : Fin m,
            |(∑ t ∈ Finset.univ.filter (fun t : Fin r ↦ coarse t = c),
                ((Finset.univ.filter fun j : Fin N ↦ φ j = t).card : ℝ) * b s t) -
              (D (coarse s) c : ℝ)| ≤
      10 * Δ_wt + 5 * Δ_fine + 5 * Δ_D := by
  classical
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  let fib : Fin m → Finset (Fin r) := fun c ↦ Finset.univ.filter fun t : Fin r ↦ coarse t = c
  let u : Fin r → ℝ := fun s ↦ ((Finset.univ.filter fun i : Fin N ↦ φ i = s).card : ℝ) / (N : ℝ)
  have hu_nn : ∀ s : Fin r, 0 ≤ u s := fun _ ↦ by positivity
  have hu_sum : ∑ s : Fin r, u s = 1 := by
    dsimp only [u]
    rw [← Finset.sum_div, show (∑ s : Fin r,
        ((Finset.univ.filter fun i : Fin N ↦ φ i = s).card : ℝ)) = (N : ℝ) by
      exact_mod_cast (sum_card_fiber φ).trans (Fintype.card_fin N), div_self hN_pos.ne']
  have hnorm : (5 / ((N : ℝ) ^ 2)) *
      ∑ s : Fin r, ((Finset.univ.filter fun i : Fin N ↦ φ i = s).card : ℝ) *
        ∑ c : Fin m,
          |(∑ t ∈ fib c, ((Finset.univ.filter fun j : Fin N ↦ φ j = t).card : ℝ) * b s t) -
            (D (coarse s) c : ℝ)| =
      5 * ∑ s : Fin r, u s *
        ∑ c : Fin m, |(∑ t ∈ fib c, u t * b s t) - (D (coarse s) c : ℝ) / (N : ℝ)| := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    have h1 : |(∑ t ∈ fib c,
          ((Finset.univ.filter fun j : Fin N ↦ φ j = t).card : ℝ) * b s t) -
        (D (coarse s) c : ℝ)| =
        (N : ℝ) * |(∑ t ∈ fib c, u t * b s t) - (D (coarse s) c : ℝ) / (N : ℝ)| := by
      have hinner : (∑ t ∈ fib c,
          ((Finset.univ.filter fun j : Fin N ↦ φ j = t).card : ℝ) * b s t) -
          (D (coarse s) c : ℝ) =
          (N : ℝ) * ((∑ t ∈ fib c, u t * b s t) - (D (coarse s) c : ℝ) / (N : ℝ)) := by
        rw [mul_sub, Finset.mul_sum]
        congr 1
        · exact Finset.sum_congr rfl fun _ _ ↦ by dsimp only [u]; field_simp
        · field_simp
      rw [hinner, abs_mul, abs_of_pos hN_pos]
    rw [h1]; dsimp only [u]; field_simp
  change (5 / ((N : ℝ) ^ 2)) *
      ∑ s : Fin r, ((Finset.univ.filter fun i : Fin N ↦ φ i = s).card : ℝ) *
        ∑ c : Fin m,
          |(∑ t ∈ fib c, ((Finset.univ.filter fun j : Fin N ↦ φ j = t).card : ℝ) * b s t) -
            (D (coarse s) c : ℝ)| ≤ _
  rw [hnorm]
  let E : Fin r → ℝ := fun s ↦ ∑ c : Fin m,
    |(∑ t ∈ fib c, μ_fine t * b s t) - w c * q (coarse s) c|
  have hE_le_one : ∀ s : Fin r, E s ≤ 1 := fun s ↦ by
    refine (Finset.sum_le_sum fun c _ ↦ ?_).trans_eq hw_sum
    have hx0 : 0 ≤ ∑ t ∈ fib c, μ_fine t * b s t :=
      Finset.sum_nonneg fun t _ ↦ mul_nonneg (hμ_nn t) (hb_mem s t).1
    have hx1 : (∑ t ∈ fib c, μ_fine t * b s t) ≤ w c :=
      (Finset.sum_le_sum fun t _ ↦
        mul_le_of_le_one_right (hμ_nn t) (hb_mem s t).2).trans_eq (hμ_fiber c)
    have hy0 : 0 ≤ w c * q (coarse s) c := mul_nonneg (hw_pos c).le (hq_mem _ _).1
    have hy1 : w c * q (coarse s) c ≤ w c := mul_le_of_le_one_right (hw_pos c).le (hq_mem _ _).2
    exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  have hpt_s : ∀ s : Fin r,
      ∑ c : Fin m, |(∑ t ∈ fib c, u t * b s t) - (D (coarse s) c : ℝ) / (N : ℝ)| ≤
        Δ_wt + E s + Δ_D := by
    intro s
    have htri : ∀ c : Fin m,
        |(∑ t ∈ fib c, u t * b s t) - (D (coarse s) c : ℝ) / (N : ℝ)| ≤
          (∑ t ∈ fib c, |u t - μ_fine t|) +
            |(∑ t ∈ fib c, μ_fine t * b s t) - w c * q (coarse s) c| +
            |(D (coarse s) c : ℝ) / (N : ℝ) - w c * q (coarse s) c| := by
      intro c
      have h1 : |(∑ t ∈ fib c, u t * b s t) - (∑ t ∈ fib c, μ_fine t * b s t)| ≤
          ∑ t ∈ fib c, |u t - μ_fine t| := by
        rw [← Finset.sum_sub_distrib]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ ↦ ?_)
        rw [← sub_mul, abs_mul, abs_of_nonneg (hb_mem s t).1]
        exact mul_le_of_le_one_right (abs_nonneg _) (hb_mem s t).2
      linarith [abs_sub_le (∑ t ∈ fib c, u t * b s t) (∑ t ∈ fib c, μ_fine t * b s t)
          ((D (coarse s) c : ℝ) / (N : ℝ)),
        abs_sub_le (∑ t ∈ fib c, μ_fine t * b s t) (w c * q (coarse s) c)
          ((D (coarse s) c : ℝ) / (N : ℝ)),
        abs_sub_comm (w c * q (coarse s) c) ((D (coarse s) c : ℝ) / (N : ℝ))]
    calc ∑ c : Fin m, _
        ≤ ∑ c : Fin m, ((∑ t ∈ fib c, |u t - μ_fine t|) +
            |(∑ t ∈ fib c, μ_fine t * b s t) - w c * q (coarse s) c| +
            |(D (coarse s) c : ℝ) / (N : ℝ) - w c * q (coarse s) c|) :=
          Finset.sum_le_sum fun c _ ↦ htri c
      _ = (∑ t : Fin r, |u t - μ_fine t|) + E s +
            ∑ c : Fin m, |(D (coarse s) c : ℝ) / (N : ℝ) - w c * q (coarse s) c| := by
          simp only [Finset.sum_add_distrib, fib, Finset.sum_fiberwise Finset.univ coarse, E]
      _ ≤ Δ_wt + E s + Δ_D := by linarith [hwt, hD (coarse s)]
  have huE_le : ∑ s : Fin r, u s * E s ≤ Δ_fine + Δ_wt := by
    have hsplit : ∀ s : Fin r, u s * E s ≤ μ_fine s * E s + |u s - μ_fine s| := fun s ↦ by
      have hE_nn : 0 ≤ E s := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      linarith [mul_le_mul_of_nonneg_right (le_abs_self (u s - μ_fine s)) hE_nn,
        mul_le_of_le_one_right (abs_nonneg (u s - μ_fine s)) (hE_le_one s)]
    exact (Finset.sum_le_sum fun s _ ↦ hsplit s).trans
      (by rw [Finset.sum_add_distrib]; exact add_le_add hfine hwt)
  have hsum_all : ∑ s : Fin r, u s *
      ∑ c : Fin m, |(∑ t ∈ fib c, u t * b s t) - (D (coarse s) c : ℝ) / (N : ℝ)| ≤
      2 * Δ_wt + Δ_fine + Δ_D :=
    calc ∑ s : Fin r, u s * ∑ c : Fin m, _
        ≤ ∑ s : Fin r, u s * (Δ_wt + E s + Δ_D) :=
          Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left (hpt_s s) (hu_nn s)
      _ = (∑ s : Fin r, u s) * (Δ_wt + Δ_D) + ∑ s : Fin r, u s * E s := by
          simp_rw [show ∀ s : Fin r, u s * (Δ_wt + E s + Δ_D) =
            u s * (Δ_wt + Δ_D) + u s * E s from fun _ ↦ by ring,
            Finset.sum_add_distrib, ← Finset.sum_mul]
      _ ≤ 2 * Δ_wt + Δ_fine + Δ_D := by rw [hu_sum, one_mul]; linarith
  linarith

private def equitableRoundingThreshold.{u} (_ : Type u) (m : ℕ) {δ : ℝ} (hδ : 0 < δ) : ℕ :=
  (exists_equitable_graph_cutDist_stepGraphon_le.{u} m hδ).choose

private lemma exists_side_equitable_graph.{u}
    {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (V : Graphon Ω μ) {m r K L : ℕ} [NeZero r] (hK : 1 ≤ K) (hL_pos : 0 < L)
    (P_fine : Finpartition (Set.univ : Set Ω)) (hP_fine : ∀ p ∈ P_fine.parts, MeasurableSet p)
    (e : P_fine.parts ≃ Fin r) (coarse : Fin r → Fin m)
    {w : Fin m → ℝ} (hw_pos : ∀ a, 0 < w a) (hw_sum : ∑ a, w a = 1)
    {q : Fin m → Fin m → ℝ} (hq_mem : ∀ a c, q a c ∈ Set.Icc (0 : ℝ) 1)
    {p : Fin m → ℕ} (hp_sum : ∑ a, p a = L)
    (hp_err : ∑ a : Fin m, |((p a : ℝ) / (L : ℝ)) - w a| ≤ 2 * ((m : ℝ) ^ 2 / (L : ℝ)))
    (D : Matrix (Fin m) (Fin m) ℕ)
    (hD_diag : ∀ a : Fin m, Even ((2 * K * p a) * D a a) ∧ D a a < 2 * K * p a)
    (hD_off : ∀ a c : Fin m, a ≠ c → D a c ≤ 2 * K * p c)
    (hD_sym : ∀ a c : Fin m, (2 * K * p a) * D a c = (2 * K * p c) * D c a)
    (hD_err : ∀ a : Fin m,
      ∑ c : Fin m, |(D a c : ℝ) / ((2 * K * L : ℕ) : ℝ) - w c * q a c| ≤
        1 / (2 * (K : ℝ)) + 2 * ((m : ℝ) ^ 2 / (L : ℝ)))
    {ε : ℝ} (hε : 0 < ε)
    (hcut_FK : cutNorm μ (V.toSymmKernel - (stepGraphonAvg (μ := μ) P_fine hP_fine V).toSymmKernel)
      ≤ ε / 10)
    (hfiber_sum : ∀ a : Fin m,
      ∑ s ∈ Finset.univ.filter (fun s : Fin r ↦ coarse s = a),
        μ.real ((e.symm s : P_fine.parts) : Set Ω) = w a)
    (hfine_deg : ∑ s : Fin r, μ.real ((e.symm s : P_fine.parts) : Set Ω) *
      ∑ c : Fin m,
        |(∑ t ∈ Finset.univ.filter (fun t : Fin r ↦ coarse t = c),
            μ.real ((e.symm t : P_fine.parts) : Set Ω) *
              (blockAverage P_fine V (e.symm s) (e.symm t) : ℝ)) -
          w c * q (coarse s) c| ≤ ε / 40)
    (hN_ge : equitableRoundingThreshold Ω m (by positivity : 0 < ε / 10) ≤ 2 * K * L)
    (hL_small : 32 * ((m : ℝ) ^ 2 / (L : ℝ)) ≤ ε / 10)
    (hK_small : 5 * (1 / (2 * (K : ℝ))) ≤ ε / 10)
    (hr_small : 11 * ((r : ℝ) ^ 2 / ((2 * K * L : ℕ) : ℝ)) ≤ ε / 10) :
    ∃ (G : SimpleGraph (Fin (2 * K * L))) (_ : DecidableRel G.Adj)
      (π : Fin (2 * K * L) → Fin m),
      Matrix.IsEquitablePartition π (fun a c ↦ (D a c : ℝ)) (G.adjMatrix ℝ) ∧
      (∀ a : Fin m, (Finset.univ.filter fun i ↦ π i = a).card = 2 * K * p a) ∧
      cutDist (finiteGraphGraphon G) V ≤ ε := by
  classical
  have hN_pos : 0 < 2 * K * L := by positivity
  have hN_nz : NeZero (2 * K * L) := ⟨hN_pos.ne'⟩
  obtain ⟨n_fine, hn_fiber, hn_total, hn_err⟩ := exists_fine_counts hK hL_pos coarse hw_pos
    (fun _ ↦ measureReal_nonneg) hfiber_sum hp_sum hp_err
  obtain ⟨φ, hφ_card⟩ := exists_map_card_fiber_eq hn_total
  have hφ_wt : ∑ s : Fin r,
      |(((Finset.univ.filter fun i : Fin (2 * K * L) ↦ φ i = s).card : ℝ) /
          ((2 * K * L : ℕ) : ℝ)) - μ.real ((e.symm s : P_fine.parts) : Set Ω)| ≤
        ((r : ℝ) ^ 2 / ((2 * K * L : ℕ) : ℝ)) + 2 * ((m : ℝ) ^ 2 / (L : ℝ)) := by
    simpa [hφ_card] using hn_err
  have hφ_coarse : ∀ a : Fin m,
      (Finset.univ.filter fun i : Fin (2 * K * L) ↦ coarse (φ i) = a).card = 2 * K * p a :=
    fun a ↦ by
      rw [show (Finset.univ.filter fun i : Fin (2 * K * L) ↦ coarse (φ i) = a) =
          (Finset.univ.filter fun s : Fin r ↦ coarse s = a).biUnion
            (fun s ↦ Finset.univ.filter fun i : Fin (2 * K * L) ↦ φ i = s) by ext i; simp,
        Finset.card_biUnion fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ hi₁ hi₂ ↦
          hne ((Finset.mem_filter.mp hi₁).2.symm.trans (Finset.mem_filter.mp hi₂).2)]
      simp_rw [hφ_card]; exact hn_fiber a
  obtain ⟨G, hdec, hG_eq, hG_cut⟩ :=
    @Exists.choose_spec _ _
      (exists_equitable_graph_cutDist_stepGraphon_le.{u} m (by positivity : 0 < ε / 10))
      Ω _ μ _ (2 * K * L) hN_nz hN_ge r _ P_fine hP_fine e
      (blockAverage P_fine V) (blockAverage_comm P_fine V) coarse φ D
      (fun a ↦ by rw [hφ_coarse a]; exact hD_diag a)
      (fun a c hac ↦ by rw [hφ_coarse c]; exact hD_off a c hac)
      (fun a c ↦ by rw [hφ_coarse a, hφ_coarse c]; exact hD_sym a c)
  refine ⟨G, hdec, fun i ↦ coarse (φ i), hG_eq, hφ_coarse, ?_⟩
  have hdeg_bound := normalized_deg_err_le hN_pos coarse φ
    (fun s ↦ μ.real ((e.symm s : P_fine.parts) : Set Ω)) (fun _ ↦ measureReal_nonneg)
    w hw_pos hw_sum hfiber_sum
    (fun s t ↦ (blockAverage P_fine V (e.symm s) (e.symm t) : ℝ))
    (fun s t ↦ (blockAverage P_fine V (e.symm s) (e.symm t)).property)
    q hq_mem D hφ_wt hfine_deg hD_err
  have hcut_step_V : cutDist (stepGraphon (μ := μ) P_fine hP_fine
      (blockAverage P_fine V) (blockAverage_comm P_fine V)) V ≤ ε / 10 := by
    rw [← stepGraphonAvg_def, cutDist_comm]
    exact (cutDist_le_cutNorm_sub V _).trans hcut_FK
  have htri := cutDist_triangle (finiteGraphGraphon G)
    (stepGraphon (μ := μ) P_fine hP_fine (blockAverage P_fine V) (blockAverage_comm P_fine V)) V
  linarith

end IntegerRounding

/-! ### 5. Quantitative and Sequential Fractional-Isomorphism Approximation -/

section MainTheorems

/-- **Quantitative common-equitable finite approximation**: given fractionally isomorphic graphons
`U` and `W`, any tolerance `0 < ε`, and any size bound `M : ℕ`, there exist `N ≥ M` (`0 < N`),
`0 < m`, simple graphs `G, H` on `Fin N`, partitions `π₁, π₂ : Fin N → Fin m` with matching cell
sizes, and an integer matrix `D` serving as an equitable quotient for both `G` and `H` such that
`cutDist (finiteGraphGraphon G) U ≤ ε` and `cutDist (finiteGraphGraphon H) W ≤ ε`. -/
theorem AreFractionallyIsomorphic.exists_equitable_graphs_cutDist_le
    {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {U : Graphon Ω₁ μ₁} {W : Graphon Ω₂ μ₂} (hUW : AreFractionallyIsomorphic U W)
    {ε : ℝ} (hε : 0 < ε) (M : ℕ) :
    ∃ (N m : ℕ), M ≤ N ∧ 0 < N ∧ 0 < m ∧
      ∃ (G H : SimpleGraph (Fin N)) (_ : DecidableRel G.Adj) (_ : DecidableRel H.Adj)
        (π₁ π₂ : Fin N → Fin m) (D : Matrix (Fin m) (Fin m) ℕ),
        Matrix.IsEquitablePartition π₁ (fun a c ↦ (D a c : ℝ)) (G.adjMatrix ℝ) ∧
          Matrix.IsEquitablePartition π₂ (fun a c ↦ (D a c : ℝ)) (H.adjMatrix ℝ) ∧
          (∀ c : Fin m, (Finset.univ.filter fun u : Fin N ↦ π₁ u = c).card =
            (Finset.univ.filter fun v : Fin N ↦ π₂ v = c).card) ∧
          cutDist (finiteGraphGraphon G) U ≤ ε ∧
          cutDist (finiteGraphGraphon H) W ≤ ε := by
  let ν := U.treeProfileLaw
  let Q := U.quotientGraphon
  obtain ⟨m, B, w, q, hm, hB_meas, hB_disj, hB_univ, hw_eq, hw_pos, hw_sum,
    hq_mem, hq_symm, hQ_err⟩ := exists_pos_coarse_partition Q (by positivity : 0 < ε / 40)
  have hlaw_W : W.treeProfileLaw = ν :=
    (treeProfileLaw_eq_of_areFractionallyIsomorphic hUW).symm
  have hCU_err := (pullback_coarse_deg_le U Q hB_meas rfl
    fun b ↦ (integral_abs_setIntegral_sub_quotient_eq_zero hUW (hB_meas b)).1).trans hQ_err
  have hCW_err := (pullback_coarse_deg_le W Q hB_meas hlaw_W
    fun b ↦ (integral_abs_setIntegral_sub_quotient_eq_zero hUW (hB_meas b)).2).trans hQ_err
  obtain ⟨r_U, _, Q_U, hQ_U, e_U, coarse_U, hcut_U, hfib_U, hfine_U⟩ :=
    exists_fine_refinement_of_coarse U (fun a ↦ U.measurable_treeProfile (hB_meas a))
      (fun _ _ hab ↦ (hB_disj hab).preimage U.treeProfile)
      (by rw [← Set.preimage_iUnion, hB_univ, Set.preimage_univ])
      (fun a ↦ by
        rw [← map_measureReal_apply U.measurable_treeProfile (hB_meas a),
          ← Graphon.treeProfileLaw_def, hw_eq a]) hw_pos hε hCU_err
  obtain ⟨r_W, _, Q_W, hQ_W, e_W, coarse_W, hcut_W, hfib_W, hfine_W⟩ :=
    exists_fine_refinement_of_coarse W (fun a ↦ W.measurable_treeProfile (hB_meas a))
      (fun _ _ hab ↦ (hB_disj hab).preimage W.treeProfile)
      (by rw [← Set.preimage_iUnion, hB_univ, Set.preimage_univ])
      (fun a ↦ by
        rw [← map_measureReal_apply W.measurable_treeProfile (hB_meas a),
          ← Graphon.treeProfileLaw_def, hlaw_W, hw_eq a]) hw_pos hε hCW_err
  let N₀₁ : ℕ := equitableRoundingThreshold Ω₁ m (by positivity : 0 < ε / 10)
  let N₀₂ : ℕ := equitableRoundingThreshold Ω₂ m (by positivity : 0 < ε / 10)
  let L : ℕ := m + 1 + Nat.ceil (320 * (m : ℝ) ^ 2 / ε)
  have hL_gt : m < L := by dsimp only [L]; omega
  have hL_pos : 0 < L := hm.trans hL_gt
  obtain ⟨p, hp_pos, hp_sum, hp_err⟩ := exists_coarse_weights_round hm hw_pos hw_sum hL_gt
  let R : ℕ := max r_U r_W
  let K : ℕ := 1 + max M (max (max N₀₁ N₀₂) (Nat.ceil (max (25 / ε) (110 * (R : ℝ) ^ 2 / ε))))
  have hK : 1 ≤ K := by dsimp only [K]; omega
  let D : Matrix (Fin m) (Fin m) ℕ := fun a b ↦ coarseScaleMat K q a b * p b
  obtain ⟨hD_diag, hD_off, hD_sym, hD_err⟩ :=
    coarseDegMat_props hK hL_pos hq_mem hq_symm hp_pos hp_sum hp_err
  let N : ℕ := 2 * K * L
  have hK_le_N : K ≤ N := by dsimp only [N]; nlinarith
  have hM_le_N : M ≤ N := (Nat.le_trans (le_max_left _ _) (Nat.le_add_left _ 1)).trans hK_le_N
  have hN₀₁_le_N : N₀₁ ≤ N :=
    (Nat.le_trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _)))
      (Nat.le_add_left _ 1)).trans hK_le_N
  have hN₀₂_le_N : N₀₂ ≤ N :=
    (Nat.le_trans ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _)))
      (Nat.le_add_left _ 1)).trans hK_le_N
  have hceil_le_K : max (25 / ε) (110 * (R : ℝ) ^ 2 / ε) ≤ (K : ℝ) := by
    have hnat : Nat.ceil (max (25 / ε) (110 * (R : ℝ) ^ 2 / ε)) ≤ K :=
      Nat.le_trans ((le_max_right _ _).trans (le_max_right _ _)) (Nat.le_add_left _ 1)
    exact (Nat.le_ceil _).trans (by exact_mod_cast hnat)
  have hL_small : 32 * ((m : ℝ) ^ 2 / (L : ℝ)) ≤ ε / 10 := by
    have hL_posR : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL_pos
    have hceilL : 320 * (m : ℝ) ^ 2 / ε ≤ (L : ℝ) :=
      (Nat.le_ceil _).trans (by dsimp only [L]; exact_mod_cast Nat.le_add_left _ (m + 1))
    rw [div_le_iff₀ hε] at hceilL
    rw [show 32 * ((m : ℝ) ^ 2 / (L : ℝ)) = (32 * (m : ℝ) ^ 2) / (L : ℝ) by ring,
      div_le_iff₀ hL_posR]
    linarith
  have hK_small : 5 * (1 / (2 * (K : ℝ))) ≤ ε / 10 := by
    have h25 : 25 / ε ≤ (K : ℝ) := (le_max_left _ _).trans hceil_le_K
    rw [div_le_iff₀ hε] at h25
    rw [show 5 * (1 / (2 * (K : ℝ))) = 5 / (2 * (K : ℝ)) by ring,
      div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (K : ℝ))]
    linarith
  have hr_bound : ∀ {r : ℕ}, r ≤ R → 11 * ((r : ℝ) ^ 2 / (N : ℝ)) ≤ ε / 10 := fun {r} hrR ↦ by
    have hN_posR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by dsimp only [N]; positivity : 0 < N)
    have h110 : 110 * (R : ℝ) ^ 2 / ε ≤ (N : ℝ) :=
      ((le_max_right _ _).trans hceil_le_K).trans (by exact_mod_cast hK_le_N)
    rw [div_le_iff₀ hε] at h110
    have hrR_sq : (r : ℝ) ^ 2 ≤ (R : ℝ) ^ 2 := by
      have hrR' : (r : ℝ) ≤ (R : ℝ) := by exact_mod_cast hrR
      nlinarith
    rw [show 11 * ((r : ℝ) ^ 2 / (N : ℝ)) = (11 * (r : ℝ) ^ 2) / (N : ℝ) by ring,
      div_le_iff₀ hN_posR]
    linarith
  obtain ⟨G, hdecG, π₁, hG_eq, hG_card, hG_cut⟩ :=
    exists_side_equitable_graph U hK hL_pos Q_U hQ_U e_U coarse_U hw_pos hw_sum hq_mem
      hp_sum hp_err D hD_diag hD_off hD_sym hD_err hε hcut_U hfib_U hfine_U
      hN₀₁_le_N hL_small hK_small (hr_bound (le_max_left r_U r_W))
  obtain ⟨H, hdecH, π₂, hH_eq, hH_card, hH_cut⟩ :=
    exists_side_equitable_graph W hK hL_pos Q_W hQ_W e_W coarse_W hw_pos hw_sum hq_mem
      hp_sum hp_err D hD_diag hD_off hD_sym hD_err hε hcut_W hfib_W hfine_W
      hN₀₂_le_N hL_small hK_small (hr_bound (le_max_right r_U r_W))
  refine ⟨N, m, hM_le_N, by dsimp only [N]; positivity, hm, G, H, hdecG, hdecH, π₁, π₂, D,
    hG_eq, hH_eq, fun c ↦ by rw [hG_card c, hH_card c], hG_cut, hH_cut⟩

/-- **Arbitrarily large finite fractionally isomorphic `ε`-approximations**: if `U` and `W` are
fractionally isomorphic graphons, then for every `0 < ε` and `M : ℕ` there exist `N ≥ M` (`0 < N`)
and finite fractionally isomorphic simple graphs `G, H` on `Fin N` whose step graphons lie within
cut distance `ε` of `U` and `W`, respectively. -/
theorem AreFractionallyIsomorphic.exists_graphs_cutDist_le
    {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {U : Graphon Ω₁ μ₁} {W : Graphon Ω₂ μ₂} (hUW : AreFractionallyIsomorphic U W)
    {ε : ℝ} (hε : 0 < ε) (M : ℕ) :
    ∃ N : ℕ, M ≤ N ∧ 0 < N ∧
      ∃ (G H : SimpleGraph (Fin N)) (_ : DecidableRel G.Adj) (_ : DecidableRel H.Adj),
        G.AreFractionallyIsomorphic H ∧
          cutDist (finiteGraphGraphon G) U ≤ ε ∧
          cutDist (finiteGraphGraphon H) W ≤ ε := by
  obtain ⟨N, _, hMN, hN, _, G, H, hdecG, hdecH, _, _, _, hG_eq, hH_eq, hcard, hGU, hHW⟩ :=
    hUW.exists_equitable_graphs_cutDist_le hε M
  exact ⟨N, hMN, hN, G, H, hdecG, hdecH,
    SimpleGraph.AreFractionallyIsomorphic.of_isEquitablePartition hG_eq hH_eq hcard, hGU, hHW⟩

/-- **Sequential finite approximation of fractionally isomorphic graphons (Hladký–Hng)**:
any two fractionally isomorphic graphons `U` and `W` are simultaneous cut-distance limits of
growing sequences of fractionally isomorphic finite simple graphs `G n` and `H n` on `Fin (v n)`
with `v n → ∞`. -/
theorem AreFractionallyIsomorphic.exists_tendsto_graphs
    {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {U : Graphon Ω₁ μ₁} {W : Graphon Ω₂ μ₂} (hUW : AreFractionallyIsomorphic U W) :
    ∃ (v : ℕ → ℕ) (G H : ∀ n : ℕ, SimpleGraph (Fin (v n)))
      (_ : ∀ n : ℕ, DecidableRel (G n).Adj) (_ : ∀ n : ℕ, DecidableRel (H n).Adj),
      Tendsto v atTop atTop ∧
        Tendsto (fun n ↦ cutDist (finiteGraphGraphon (G n)) U) atTop (𝓝 0) ∧
        Tendsto (fun n ↦ cutDist (finiteGraphGraphon (H n)) W) atTop (𝓝 0) ∧
        ∀ n : ℕ, (G n).AreFractionallyIsomorphic (H n) := by
  choose v hv_ge _ G H instG instH hGH hGU hHW using fun n : ℕ ↦
    hUW.exists_graphs_cutDist_le (ε := 1 / ((n : ℝ) + 1)) (by positivity) (n + 1)
  exact ⟨v, G, H, instG, instH,
    tendsto_atTop_mono (fun n ↦ (Nat.le_succ n).trans (hv_ge n)) tendsto_id,
    squeeze_zero (fun _ ↦ cutDist_nonneg _ _) hGU tendsto_one_div_add_atTop_nhds_zero_nat,
    squeeze_zero (fun _ ↦ cutDist_nonneg _ _) hHW tendsto_one_div_add_atTop_nhds_zero_nat,
    hGH⟩

private lemma tendsto_homDensity_of_cutDist {V_F : Type*} [Fintype V_F]
    (F : SimpleGraph V_F) [DecidableRel F.Adj]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] (V : Graphon Ω μ)
    {Ω' : ℕ → Type*} [∀ n, MeasurableSpace (Ω' n)] {μ' : ∀ n, Measure (Ω' n)}
    [∀ n, IsProbabilityMeasure (μ' n)] (W' : ∀ n, Graphon (Ω' n) (μ' n))
    (hcut : Tendsto (fun n ↦ cutDist (W' n) V) atTop (𝓝 0)) :
    Tendsto (fun n ↦ homDensity F (W' n)) atTop (𝓝 (homDensity F V)) := by
  classical
  rw [tendsto_iff_dist_tendsto_zero]
  have hzero : Tendsto (fun n ↦ (F.edgeFinset.card : ℝ) * cutDist (W' n) V) atTop (𝓝 0) := by
    simpa using hcut.const_mul (F.edgeFinset.card : ℝ)
  exact squeeze_zero (fun _ ↦ dist_nonneg)
    (fun n ↦ by rw [Real.dist_eq]; exact abs_homDensity_sub_le_cutDist F (W' n) V) hzero

/-- **Equitable-sequence characterization of graphon fractional isomorphism**: two graphons `U`
and `W` are fractionally isomorphic if and only if there exist growing vertex counts `v n → ∞`
(`0 < v n`), finite simple graphs `G n, H n` on `Fin (v n)`, and equal-sized equitable partitions
`π₁ n, π₂ n : Fin (v n) → Fin (m n)` with a shared quotient matrix `M n` such that
`finiteGraphGraphon (G n)` converges to `U` and `finiteGraphGraphon (H n)` converges to `W` in cut
distance. -/
theorem areFractionallyIsomorphic_iff_exists_equitable_tendsto_graphs
    {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (U : Graphon Ω₁ μ₁) (W : Graphon Ω₂ μ₂) :
    AreFractionallyIsomorphic U W ↔
      ∃ (v m : ℕ → ℕ) (G H : ∀ n : ℕ, SimpleGraph (Fin (v n)))
        (_ : ∀ n : ℕ, DecidableRel (G n).Adj) (_ : ∀ n : ℕ, DecidableRel (H n).Adj)
        (π₁ π₂ : ∀ n : ℕ, Fin (v n) → Fin (m n))
        (M : ∀ n : ℕ, Matrix (Fin (m n)) (Fin (m n)) ℝ),
        Tendsto v atTop atTop ∧
          (∀ n : ℕ, 0 < v n) ∧
          (∀ n : ℕ, Matrix.IsEquitablePartition (π₁ n) (M n) ((G n).adjMatrix ℝ)) ∧
          (∀ n : ℕ, Matrix.IsEquitablePartition (π₂ n) (M n) ((H n).adjMatrix ℝ)) ∧
          (∀ (n : ℕ) (c : Fin (m n)),
            (Finset.univ.filter fun u : Fin (v n) ↦ π₁ n u = c).card =
              (Finset.univ.filter fun w : Fin (v n) ↦ π₂ n w = c).card) ∧
          Tendsto (fun n ↦ cutDist (finiteGraphGraphon (G n)) U) atTop (𝓝 0) ∧
          Tendsto (fun n ↦ cutDist (finiteGraphGraphon (H n)) W) atTop (𝓝 0) := by
  refine ⟨fun hUW ↦ ?_, ?_⟩
  · choose v m hv_ge hv_pos _ G H instG instH π₁ π₂ D hG_eq hH_eq hcard hGU hHW using fun n : ℕ ↦
      hUW.exists_equitable_graphs_cutDist_le (ε := 1 / ((n : ℝ) + 1)) (by positivity) (n + 1)
    exact ⟨v, m, G, H, instG, instH, π₁, π₂, fun n a c ↦ (D n a c : ℝ),
      tendsto_atTop_mono (fun n ↦ (Nat.le_succ n).trans (hv_ge n)) tendsto_id,
      hv_pos, hG_eq, hH_eq, hcard,
      squeeze_zero (fun _ ↦ cutDist_nonneg _ _) hGU tendsto_one_div_add_atTop_nhds_zero_nat,
      squeeze_zero (fun _ ↦ cutDist_nonneg _ _) hHW tendsto_one_div_add_atTop_nhds_zero_nat⟩
  · rintro ⟨v, m, G, H, instG, instH, π₁, π₂, M, _, hv_pos, hG_eq, hH_eq, hcard, hGU, hHW⟩
    rw [areFractionallyIsomorphic_iff]
    intro k F _ hF
    have hlim_U := tendsto_homDensity_of_cutDist F U (fun n ↦ finiteGraphGraphon (G n)) hGU
    have hlim_W := tendsto_homDensity_of_cutDist F W (fun n ↦ finiteGraphGraphon (H n)) hHW
    have heq_seq : (fun n ↦ homDensity F (finiteGraphGraphon (G n))) =
        fun n ↦ homDensity F (finiteGraphGraphon (H n)) :=
      funext fun n ↦ (AreFractionallyIsomorphic.of_commonEquitablePartition_of_card_eq
        (hv_pos n) (hG_eq n) (hH_eq n) (hcard n)).homDensity_eq F hF
    rw [heq_seq] at hlim_U
    exact tendsto_nhds_unique hlim_U hlim_W

/-- **Single-graphon finite-graph convergence**: every graphon `W` on an arbitrary probability
space is the cut-distance limit of `finiteGraphGraphon (G n)` for a sequence of simple graphs `G n`
on `Fin (v n)` with `v n → ∞`. -/
theorem exists_tendsto_graphs_self
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (W : Graphon Ω μ) :
    ∃ (v : ℕ → ℕ) (G : ∀ n : ℕ, SimpleGraph (Fin (v n)))
      (_ : ∀ n : ℕ, DecidableRel (G n).Adj),
      Tendsto v atTop atTop ∧
        Tendsto (fun n ↦ cutDist (finiteGraphGraphon (G n)) W) atTop (𝓝 0) := by
  obtain ⟨v, G, _, instG, _, hv, hGW, _, _⟩ :=
    (AreFractionallyIsomorphic.refl W).exists_tendsto_graphs
  exact ⟨v, G, instG, hv, hGW⟩

end MainTheorems

/-! ### 6. Concrete Non-Vacuity and Separation Witnesses -/

section Witnesses

/-- **Positive-cut-distance non-vacuity witness (`W_{1/2}` vs `W_{K₂}`)**: the constant `1/2`
graphon and `finiteGraphGraphon (⊤ : SimpleGraph (Fin 2))` lie at strictly positive cut distance,
yet admit growing sequences of fractionally isomorphic finite simple graphs `G n, H n` on
`Fin (v n)` (`v n → ∞`) converging to them in cut distance. -/
theorem exists_tendsto_graphs_const_half_top_two :
    0 < cutDist
        (Graphon.const (volume : Measure I) ⟨1 / 2, by norm_num, by norm_num⟩)
        (finiteGraphGraphon (⊤ : SimpleGraph (Fin 2))) ∧
      ∃ (v : ℕ → ℕ) (G H : ∀ n : ℕ, SimpleGraph (Fin (v n)))
        (_ : ∀ n : ℕ, DecidableRel (G n).Adj) (_ : ∀ n : ℕ, DecidableRel (H n).Adj),
        Tendsto v atTop atTop ∧
          Tendsto (fun n ↦ cutDist (finiteGraphGraphon (G n))
            (Graphon.const (volume : Measure I) ⟨1 / 2, by norm_num, by norm_num⟩))
            atTop (𝓝 0) ∧
          Tendsto (fun n ↦ cutDist (finiteGraphGraphon (H n))
            (finiteGraphGraphon (⊤ : SimpleGraph (Fin 2))))
            atTop (𝓝 0) ∧
          ∀ n : ℕ, (G n).AreFractionallyIsomorphic (H n) :=
  ⟨cutDist_const_half_finiteGraphGraphon_top_two_pos,
    areFractionallyIsomorphic_const_half_finiteGraphGraphon_top_two.exists_tendsto_graphs⟩

/-- **Unequal-order step-graphon witness (`W_{K₂}` vs `W_{C₄}`)**: although `K₂` and `C₄` have
different vertex counts, their step graphons are fractionally isomorphic and admit arbitrarily
large common-order fractionally isomorphic `ε`-approximations on `Fin N`. -/
theorem exists_graphs_cutDist_le_top_two_cycleGraph_four {ε : ℝ} (hε : 0 < ε) (M : ℕ) :
    ∃ N : ℕ, M ≤ N ∧ 0 < N ∧
      ∃ (G H : SimpleGraph (Fin N)) (_ : DecidableRel G.Adj) (_ : DecidableRel H.Adj),
        G.AreFractionallyIsomorphic H ∧
          cutDist (finiteGraphGraphon G) (finiteGraphGraphon (⊤ : SimpleGraph (Fin 2))) ≤ ε ∧
          cutDist (finiteGraphGraphon H)
            (finiteGraphGraphon (SimpleGraph.cycleGraph 4)) ≤ ε :=
  areFractionallyIsomorphic_finiteGraphGraphon_top_two_cycleGraph_four.exists_graphs_cutDist_le
    hε M

/-- **Negative separation witness (`W_0` vs `W_{1/2}`)**: the constant `0` and constant `1/2`
graphons admit no sequence of finite simple graphs with matched equitable partitions converging to
them in cut distance. -/
theorem not_exists_equitable_tendsto_graphs_const_zero_half :
    ¬ ∃ (v m : ℕ → ℕ) (G H : ∀ n : ℕ, SimpleGraph (Fin (v n)))
        (_ : ∀ n : ℕ, DecidableRel (G n).Adj) (_ : ∀ n : ℕ, DecidableRel (H n).Adj)
        (π₁ π₂ : ∀ n : ℕ, Fin (v n) → Fin (m n))
        (M : ∀ n : ℕ, Matrix (Fin (m n)) (Fin (m n)) ℝ),
        Tendsto v atTop atTop ∧
          (∀ n : ℕ, 0 < v n) ∧
          (∀ n : ℕ, Matrix.IsEquitablePartition (π₁ n) (M n) ((G n).adjMatrix ℝ)) ∧
          (∀ n : ℕ, Matrix.IsEquitablePartition (π₂ n) (M n) ((H n).adjMatrix ℝ)) ∧
          (∀ (n : ℕ) (c : Fin (m n)),
            (Finset.univ.filter fun u : Fin (v n) ↦ π₁ n u = c).card =
              (Finset.univ.filter fun w : Fin (v n) ↦ π₂ n w = c).card) ∧
          Tendsto (fun n ↦ cutDist (finiteGraphGraphon (G n))
            (Graphon.const (volume : Measure I) 0)) atTop (𝓝 0) ∧
          Tendsto (fun n ↦ cutDist (finiteGraphGraphon (H n))
            (Graphon.const (volume : Measure I) ⟨1 / 2, by norm_num, by norm_num⟩))
            atTop (𝓝 0) := by
  rw [← areFractionallyIsomorphic_iff_exists_equitable_tendsto_graphs]
  exact not_areFractionallyIsomorphic_const_zero_half

end Witnesses

end DenseGraphLimits
