module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Normed.Module.Basic

import Mathlib.Topology.UrysohnsLemma
import TauCeti.Analysis.Convex.SchauderFixedPoint

/-!
# Leray--Schauder Nonlinear Alternative on Relatively Open Subsets of Closed Convex Sets

This module develops the Leray--Schauder nonlinear alternative on relatively open subsets
`U ⊆ K` of closed convex subsets `K ⊆ E` in real normed spaces under standard Lean axioms, proved
via Urysohn's lemma on `E` and `TauCeti.schauderFixedPoint_closedConvex_continuousOn` without
requiring completeness of `E`, boundedness of `K` or `U`, or ambient openness of `U` in `E`.

## Main declarations

- `FixedPoint.leraySchauderNonlinearAlternative`: the Leray--Schauder nonlinear alternative for a
  map `T : E → E` continuous on `closure U` with `T(closure U) ⊆ K` and compact
  `closure (T '' closure U)`, where `K` is closed and convex, `U ⊆ K` is relatively open in `K`,
  and `0 ∈ U`.
- `FixedPoint.closure_diff_eq_coe_frontier`: identification of `closure U \ U` with the ambient
  image of the subspace frontier of `U` inside a closed set `K`.
- `FixedPoint.leraySchauderNonlinearAlternative_of_isBounded`: specialization to bounded relatively
  open `U ⊆ K` and completely continuous maps sending bounded sets to precompact images.
- `FixedPoint.leraySchauderNonlinearAlternative_univ`: ambient-space specialization (`K = univ`) on
  an open bounded neighborhood `U` of `0`, phrased directly in terms of `frontier U`.
- `FixedPoint.exists_witness_leraySchauderNonlinearAlternative_Ici`,
  `FixedPoint.exists_boundary_witness_leraySchauderNonlinearAlternative_Ici`,
  `FixedPoint.exists_counterexample_leraySchauderNonlinearAlternative_zero_notMem`,
  `FixedPoint.exists_counterexample_leraySchauderNonlinearAlternative_unbounded`: positive
  non-vacuity realizations on `[0, ∞) ⊆ ℝ` with `U = [0, 2)` and `closure U \ U = {2}`, together
  with sharpness counterexamples when `0 ∉ U` or when `U` is unbounded without compact image on
  `closure U`.

## References

* Alberto Cabada, Nikolay D. Dimitrov, Jagan Mohan Jonnalagadda, *Green's Functions and
  Existence of Solutions of Nonlinear Fractional Implicit Difference Equations with Dirichlet
  Boundary Conditions*, arXiv:2212.08851 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace FixedPoint

section GranasDugundji

open Filter Set Topology

private lemma isClosed_schauderRaySet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} {T : E → E} (hT_cont : ContinuousOn T (closure U)) :
    IsClosed {u ∈ closure U | ∃ lam ∈ Icc (0 : ℝ) 1, u = lam • T u} := by
  rw [← isSeqClosed_iff_isClosed]
  intro u x hu hlim
  have hx_cl : x ∈ closure U :=
    isClosed_closure.mem_of_tendsto hlim (Eventually.of_forall fun n ↦ (hu n).1)
  choose lam hlam_mem hlam_eq using fun n ↦ (hu n).2
  obtain ⟨lam₀, hlam₀, φ, hφ_mono, hlam_sub⟩ := isCompact_Icc.tendsto_subseq hlam_mem
  have hu_sub : Tendsto (u ∘ φ) atTop (𝓝 x) := hlim.comp hφ_mono.tendsto_atTop
  have hT_sub : Tendsto (fun n ↦ T (u (φ n))) atTop (𝓝 (T x)) :=
    (hT_cont x hx_cl).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨hu_sub, Eventually.of_forall fun n ↦ (hu (φ n)).1⟩)
  have hsmul : Tendsto (fun n ↦ lam (φ n) • T (u (φ n))) atTop (𝓝 (lam₀ • T x)) :=
    hlam_sub.smul hT_sub
  have hx_eq : x = lam₀ • T x :=
    tendsto_nhds_unique hu_sub (hsmul.congr fun n ↦ (hlam_eq (φ n)).symm)
  exact ⟨hx_cl, lam₀, hlam₀, hx_eq⟩

private lemma isClosed_diff_of_isOpen_subtype {E : Type*} [TopologicalSpace E]
    {K U : Set E} (hK_closed : IsClosed K)
    (hU_open : IsOpen ((Subtype.val : K → E) ⁻¹' U)) :
    IsClosed (K \ U) := by
  rw [isOpen_induced_iff] at hU_open
  obtain ⟨V, hV_open, hV_eq⟩ := hU_open
  have hKU_eq : K \ U = K \ V := by
    ext x
    constructor
    · rintro ⟨hxK, hxU⟩
      refine ⟨hxK, fun hxV ↦ hxU ?_⟩
      have hx_pre : (⟨x, hxK⟩ : K) ∈ (Subtype.val : K → E) ⁻¹' V := hxV
      rwa [hV_eq] at hx_pre
    · rintro ⟨hxK, hxV⟩
      refine ⟨hxK, fun hxU ↦ hxV ?_⟩
      have hx_pre : (⟨x, hxK⟩ : K) ∈ (Subtype.val : K → E) ⁻¹' U := hxU
      rwa [← hV_eq] at hx_pre
  rw [hKU_eq]
  exact hK_closed.sdiff hV_open

/-- Leray--Schauder nonlinear alternative on a closed convex subset `K` of a real normed space `E`:
let `U ⊆ K` be relatively open in `K` with `0 ∈ U`, and let `T : E → E` be continuous on
`closure U` with `MapsTo T (closure U) K` and compact `closure (T '' closure U)`. Then either `T`
has a fixed point `u ∈ closure U`, or there exist `u ∈ closure U \ U` and `lam ∈ Ioo 0 1` such that
`u = lam • T u`. -/
theorem leraySchauderNonlinearAlternative
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K U : Set E} (hK_closed : IsClosed K) (hK_conv : Convex ℝ K)
    (hU_sub : U ⊆ K) (hU_open : IsOpen ((Subtype.val : K → E) ⁻¹' U))
    (h0 : (0 : E) ∈ U) {T : E → E} (hTK : MapsTo T (closure U) K)
    (hT_cont : ContinuousOn T (closure U)) (hT_comp : IsCompact (closure (T '' closure U))) :
    (∃ u ∈ closure U, Function.IsFixedPt T u) ∨
      (∃ u ∈ closure U \ U, ∃ lam ∈ Ioo (0 : ℝ) 1, u = lam • T u) := by
  classical
  by_contra! hnot
  rcases hnot with ⟨hno_fix, hno_ray⟩
  let D : Set E := {u ∈ closure U | ∃ lam ∈ Icc (0 : ℝ) 1, u = lam • T u}
  have hDU : D ⊆ U := by
    intro u ⟨hu_cl, lam, hlam_mem, hu_eq⟩
    by_contra hu_notU
    rcases eq_or_lt_of_le hlam_mem.1 with rfl | hlam_pos
    · rw [zero_smul] at hu_eq
      exact hu_notU (hu_eq ▸ h0)
    · rcases eq_or_lt_of_le hlam_mem.2 with rfl | hlam_lt1
      · rw [one_smul] at hu_eq
        exact hno_fix u hu_cl hu_eq.symm
      · exact hno_ray u ⟨hu_cl, hu_notU⟩ lam ⟨hlam_pos, hlam_lt1⟩ hu_eq
  have hcl_sub : closure U ⊆ K := closure_minimal hU_sub hK_closed
  have hD_closed : IsClosed D := isClosed_schauderRaySet hT_cont
  have hKU_closed : IsClosed (K \ U) := isClosed_diff_of_isOpen_subtype hK_closed hU_open
  have hdisj : Disjoint (K \ U) D :=
    disjoint_left.2 fun _ hxKU hxD ↦ hxKU.2 (hDU hxD)
  obtain ⟨μ, hμ_zero, hμ_one, hμ_Icc⟩ :=
    exists_continuous_zero_one_of_isClosed hKU_closed hD_closed hdisj
  let S : E → E := fun x ↦ if x ∈ closure U then μ x • T x else 0
  have hS_KU : ∀ x ∈ K \ U, S x = 0 := by
    intro x hx
    dsimp only [S]
    split_ifs
    · have hμx : μ x = 0 := hμ_zero hx
      rw [hμx, zero_smul]
    · rfl
  have hK_eq : closure U ∪ (K \ U) = K := by
    ext x
    constructor
    · rintro (hx | hx)
      · exact hcl_sub hx
      · exact hx.1
    · intro hxK
      by_cases hxU : x ∈ U
      · exact Or.inl (subset_closure hxU)
      · exact Or.inr ⟨hxK, hxU⟩
  have hS_cont : ContinuousOn S K := by
    rw [← hK_eq]
    refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_closure hKU_closed
    · exact (μ.continuous.continuousOn.smul hT_cont).congr fun x hx ↦
        ite_eq_left_iff.mpr fun hnot_cl ↦ absurd hx hnot_cl
    · exact continuousOn_const.congr hS_KU
  have hS_maps : MapsTo S K K := by
    intro x _
    dsimp only [S]
    split_ifs with hx_cl
    · have hcomb : (1 - μ x) • (0 : E) + μ x • T x = μ x • T x := by rw [smul_zero, zero_add]
      rw [← hcomb]
      exact hK_conv (hU_sub h0) (hTK hx_cl) (sub_nonneg.2 (hμ_Icc x).2) (hμ_Icc x).1
        (sub_add_cancel 1 (μ x))
    · exact hU_sub h0
  have hM_comp :
      IsCompact (insert (0 : E)
        ((fun p : ℝ × E ↦ p.1 • p.2) '' (Icc (0 : ℝ) 1 ×ˢ closure (T '' closure U)))) :=
    ((isCompact_Icc.prod hT_comp).image (continuous_fst.smul continuous_snd)).insert 0
  have hS_comp : IsCompact (closure (S '' K)) := by
    refine hM_comp.of_isClosed_subset isClosed_closure (closure_minimal ?_ hM_comp.isClosed)
    rintro _ ⟨x, -, rfl⟩
    dsimp only [S]
    split_ifs with hx_cl
    · refine mem_insert_of_mem 0 ⟨(μ x, T x), ?_, rfl⟩
      exact ⟨hμ_Icc x, subset_closure (mem_image_of_mem T hx_cl)⟩
    · exact mem_insert 0 _
  obtain ⟨u, huK, hu_fix⟩ := TauCeti.schauderFixedPoint_closedConvex_continuousOn
    hK_closed hK_conv ⟨0, hU_sub h0⟩ hS_cont hS_maps hS_comp
  have huU : u ∈ U := by
    by_contra hu_notU
    have hSu0 : S u = 0 := hS_KU u ⟨huK, hu_notU⟩
    have hu0 : u = 0 := hu_fix.eq.symm.trans hSu0
    exact hu_notU (hu0 ▸ h0)
  have hu_cl : u ∈ closure U := subset_closure huU
  have hu_eq : u = μ u • T u := by
    have hSu : S u = μ u • T u := ite_eq_left_iff.mpr fun hnot_cl ↦ absurd hu_cl hnot_cl
    exact hu_fix.eq.symm.trans hSu
  have huD : u ∈ D := ⟨hu_cl, μ u, hμ_Icc u, hu_eq⟩
  have hμu : μ u = 1 := hμ_one huD
  rw [hμu, one_smul] at hu_eq
  exact hno_fix u hu_cl hu_eq.symm

/-- For a closed subset `K` and relatively open subset `U ⊆ K` in a topological space `E`,
`closure U \ U` coincides with the image in `E` of the subspace frontier of `Subtype.val ⁻¹' U`
inside `K`. -/
theorem closure_diff_eq_coe_frontier {E : Type*} [TopologicalSpace E] {K U : Set E}
    (hK_closed : IsClosed K) (hU_sub : U ⊆ K)
    (hU_open : IsOpen ((Subtype.val : K → E) ⁻¹' U)) :
    closure U \ U = (Subtype.val : K → E) '' frontier ((Subtype.val : K → E) ⁻¹' U) := by
  have hval_U : (Subtype.val : K → E) '' ((Subtype.val : K → E) ⁻¹' U) = U := by
    rw [Subtype.image_preimage_coe, inter_eq_right.2 hU_sub]
  rw [hU_open.frontier_eq, image_sdiff Subtype.val_injective,
    ← hK_closed.isClosedEmbedding_subtypeVal.closure_image_eq, hval_U]

/-- Leray--Schauder nonlinear alternative on a bounded relatively open subset `U ⊆ K` of a closed
convex subset `K` in a real normed space, for a completely continuous map `T : E → E` sending
bounded sets to precompact images. -/
theorem leraySchauderNonlinearAlternative_of_isBounded
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K U : Set E} (hK_closed : IsClosed K) (hK_conv : Convex ℝ K)
    (hU_sub : U ⊆ K) (hU_open : IsOpen ((Subtype.val : K → E) ⁻¹' U))
    (h0 : (0 : E) ∈ U) (hU_bdd : Bornology.IsBounded U) {T : E → E}
    (hTK : MapsTo T (closure U) K) (hT_cont : ContinuousOn T (closure U))
    (hT_comp : ∀ s : Set E, Bornology.IsBounded s → IsCompact (closure (T '' s))) :
    (∃ u ∈ closure U, Function.IsFixedPt T u) ∨
      (∃ u ∈ closure U \ U, ∃ lam ∈ Ioo (0 : ℝ) 1, u = lam • T u) :=
  leraySchauderNonlinearAlternative hK_closed hK_conv hU_sub hU_open h0 hTK hT_cont
    (hT_comp (closure U) hU_bdd.closure)

/-- Leray--Schauder nonlinear alternative in an ambient real normed space (`K = univ`): if `U ⊆ E`
is open, bounded, and contains `0`, and `T : E → E` is continuous on `closure U` and maps bounded
sets to precompact sets, then either `T` has a fixed point in `closure U` or there exist
`u ∈ frontier U` and `lam ∈ Ioo 0 1` with `u = lam • T u`. -/
theorem leraySchauderNonlinearAlternative_univ
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} (hU_open : IsOpen U) (h0 : (0 : E) ∈ U) (hU_bdd : Bornology.IsBounded U)
    {T : E → E} (hT_cont : ContinuousOn T (closure U))
    (hT_comp : ∀ s : Set E, Bornology.IsBounded s → IsCompact (closure (T '' s))) :
    (∃ u ∈ closure U, Function.IsFixedPt T u) ∨
      (∃ u ∈ frontier U, ∃ lam ∈ Ioo (0 : ℝ) 1, u = lam • T u) := by
  have halt := leraySchauderNonlinearAlternative_of_isBounded isClosed_univ convex_univ
    (subset_univ U) (hU_open.preimage continuous_subtypeVal) h0 hU_bdd
    (mapsTo_univ T (closure U)) hT_cont hT_comp
  rwa [← hU_open.frontier_eq] at halt

section Witnesses

private lemma isCompact_closure_image_real_of_isBounded {T : ℝ → ℝ} (hT : Continuous T)
    {s : Set ℝ} (hs : Bornology.IsBounded s) :
    IsCompact (closure (T '' s)) := by
  obtain ⟨R, hR⟩ := hs.subset_closedBall (0 : ℝ)
  have hcomp : IsCompact (T '' Metric.closedBall (0 : ℝ) R) :=
    (isCompact_closedBall (0 : ℝ) R).image hT
  exact hcomp.of_isClosed_subset isClosed_closure
    (closure_minimal (image_mono hR) hcomp.isClosed)

private lemma isOpen_preimage_Ico_Ici :
    IsOpen ((Subtype.val : Ici (0 : ℝ) → ℝ) ⁻¹' Ico (0 : ℝ) 2) := by
  have hpre :
      (Subtype.val : Ici (0 : ℝ) → ℝ) ⁻¹' Ico (0 : ℝ) 2 =
        (Subtype.val : Ici (0 : ℝ) → ℝ) ⁻¹' Iio (2 : ℝ) := by
    ext x
    exact ⟨fun hx ↦ hx.2, fun hx ↦ ⟨x.property, hx⟩⟩
  rw [hpre]
  exact isOpen_Iio.preimage continuous_subtypeVal

/-- Positive non-vacuity witness on the proper closed convex cone `K = [0, ∞) ⊂neq ℝ` with
`U = [0, 2)` and `closure U \ U = {2}`: the non-constant map `T x = 2 - x` satisfies every
hypothesis of `leraySchauderNonlinearAlternative`, admits no boundary-ray solution on
`closure U \ U`, and therefore admits a fixed point in `closure U = [0, 2]`. -/
theorem exists_witness_leraySchauderNonlinearAlternative_Ici :
    ∃ (K U : Set ℝ) (T : ℝ → ℝ),
      K = Ici (0 : ℝ) ∧ U = Ico (0 : ℝ) 2 ∧ K ≠ univ ∧
        IsClosed K ∧ Convex ℝ K ∧ U ⊆ K ∧
        IsOpen ((Subtype.val : K → ℝ) ⁻¹' U) ∧ (0 : ℝ) ∈ U ∧
        closure U \ U = {(2 : ℝ)} ∧
        T 0 ≠ T 2 ∧ MapsTo T (closure U) K ∧ ContinuousOn T (closure U) ∧
        IsCompact (closure (T '' closure U)) ∧
        (¬ ∃ u ∈ closure U \ U, ∃ lam ∈ Ioo (0 : ℝ) 1, u = lam • T u) ∧
        (∃ u ∈ closure U, Function.IsFixedPt T u) := by
  let K : Set ℝ := Ici (0 : ℝ)
  let U : Set ℝ := Ico (0 : ℝ) 2
  let T : ℝ → ℝ := fun x ↦ 2 - x
  have hK_ne : K ≠ univ := by
    intro h
    have hneg : (-1 : ℝ) ∈ K := h ▸ mem_univ (-1 : ℝ)
    norm_num [K] at hneg
  have hclU : closure U = Icc (0 : ℝ) 2 := closure_Ico (by norm_num)
  have hdiff : closure U \ U = {(2 : ℝ)} := by
    rw [hclU, Icc_sdiff_Ico_same (by norm_num)]
  have hT_cont : Continuous T := continuous_const.sub continuous_id
  have hTK : MapsTo T (closure U) K := by
    intro x hx
    rw [hclU] at hx
    change 0 ≤ 2 - x
    linarith [hx.2]
  have hT_comp : IsCompact (closure (T '' closure U)) := by
    rw [hclU]
    exact isCompact_closure_image_real_of_isBounded hT_cont isCompact_Icc.isBounded
  have hno_ray : ¬ ∃ u ∈ closure U \ U, ∃ lam ∈ Ioo (0 : ℝ) 1, u = lam • T u := by
    rintro ⟨u, hu, lam, -, hu_eq⟩
    rw [hdiff, mem_singleton_iff] at hu
    subst hu
    have hT2 : T 2 = 0 := by dsimp only [T]; norm_num
    rw [hT2, smul_zero] at hu_eq
    norm_num at hu_eq
  have halt := leraySchauderNonlinearAlternative isClosed_Ici (convex_Ici (0 : ℝ))
    Ico_subset_Ici_self isOpen_preimage_Ico_Ici ⟨le_rfl, by norm_num⟩ hTK
    hT_cont.continuousOn hT_comp
  refine ⟨K, U, T, rfl, rfl, hK_ne, isClosed_Ici, convex_Ici (0 : ℝ), Ico_subset_Ici_self,
    isOpen_preimage_Ico_Ici, ⟨le_rfl, by norm_num⟩, hdiff, by dsimp only [T]; norm_num,
    hTK, hT_cont.continuousOn, hT_comp, hno_ray, halt.resolve_right hno_ray⟩

/-- Positive boundary-ray witness on the proper closed convex cone `K = [0, ∞) ⊂neq ℝ` with
`U = [0, 2)` and `closure U \ U = {2}`: the non-constant map `T x = x + 2` satisfies every
hypothesis of `leraySchauderNonlinearAlternative`, admits no fixed point in `closure U = [0, 2]`,
and realizes the boundary-ray alternative on `closure U \ U`. -/
theorem exists_boundary_witness_leraySchauderNonlinearAlternative_Ici :
    ∃ (K U : Set ℝ) (T : ℝ → ℝ),
      K = Ici (0 : ℝ) ∧ U = Ico (0 : ℝ) 2 ∧ K ≠ univ ∧
        IsClosed K ∧ Convex ℝ K ∧ U ⊆ K ∧
        IsOpen ((Subtype.val : K → ℝ) ⁻¹' U) ∧ (0 : ℝ) ∈ U ∧
        closure U \ U = {(2 : ℝ)} ∧
        T 0 ≠ T 2 ∧ MapsTo T (closure U) K ∧ ContinuousOn T (closure U) ∧
        IsCompact (closure (T '' closure U)) ∧
        (¬ ∃ u ∈ closure U, Function.IsFixedPt T u) ∧
        (∃ u ∈ closure U \ U, ∃ lam ∈ Ioo (0 : ℝ) 1, u = lam • T u) := by
  let K : Set ℝ := Ici (0 : ℝ)
  let U : Set ℝ := Ico (0 : ℝ) 2
  let T : ℝ → ℝ := fun x ↦ x + 2
  have hK_ne : K ≠ univ := by
    intro h
    have hneg : (-1 : ℝ) ∈ K := h ▸ mem_univ (-1 : ℝ)
    norm_num [K] at hneg
  have hclU : closure U = Icc (0 : ℝ) 2 := closure_Ico (by norm_num)
  have hdiff : closure U \ U = {(2 : ℝ)} := by
    rw [hclU, Icc_sdiff_Ico_same (by norm_num)]
  have hT_cont : Continuous T := continuous_id.add continuous_const
  have hTK : MapsTo T (closure U) K := by
    intro x hx
    rw [hclU] at hx
    change 0 ≤ x + 2
    linarith [hx.1]
  have hT_comp : IsCompact (closure (T '' closure U)) := by
    rw [hclU]
    exact isCompact_closure_image_real_of_isBounded hT_cont isCompact_Icc.isBounded
  have hno_fix : ¬ ∃ u ∈ closure U, Function.IsFixedPt T u := by
    rintro ⟨u, -, hu⟩
    have hfix : u + 2 = u := hu
    linarith
  have halt := leraySchauderNonlinearAlternative isClosed_Ici (convex_Ici (0 : ℝ))
    Ico_subset_Ici_self isOpen_preimage_Ico_Ici ⟨le_rfl, by norm_num⟩ hTK
    hT_cont.continuousOn hT_comp
  refine ⟨K, U, T, rfl, rfl, hK_ne, isClosed_Ici, convex_Ici (0 : ℝ), Ico_subset_Ici_self,
    isOpen_preimage_Ico_Ici, ⟨le_rfl, by norm_num⟩, hdiff, by dsimp only [T]; norm_num,
    hTK, hT_cont.continuousOn, hT_comp, hno_fix, halt.resolve_left hno_fix⟩

/-- Sharpness counterexample showing that the origin containment hypothesis `0 ∈ U` cannot be
dropped: on `K = [0, ∞)` and `U = (1, 3)`, the map `T x = x - 1` satisfies every other hypothesis
of `leraySchauderNonlinearAlternative` and `leraySchauderNonlinearAlternative_of_isBounded` yet has
neither a fixed point in `closure U` nor a boundary-ray solution on `closure U \ U`. -/
theorem exists_counterexample_leraySchauderNonlinearAlternative_zero_notMem :
    ∃ (K U : Set ℝ) (T : ℝ → ℝ),
      IsClosed K ∧ Convex ℝ K ∧ K ≠ univ ∧ U ⊆ K ∧
        IsOpen ((Subtype.val : K → ℝ) ⁻¹' U) ∧ (0 : ℝ) ∉ U ∧
        Bornology.IsBounded U ∧
        MapsTo T (closure U) K ∧ ContinuousOn T (closure U) ∧
        IsCompact (closure (T '' closure U)) ∧
        (∀ s : Set ℝ, Bornology.IsBounded s → IsCompact (closure (T '' s))) ∧
        (¬ ∃ u ∈ closure U, Function.IsFixedPt T u) ∧
        (¬ ∃ u ∈ closure U \ U, ∃ lam ∈ Ioo (0 : ℝ) 1, u = lam • T u) := by
  let K : Set ℝ := Ici (0 : ℝ)
  let U : Set ℝ := Ioo (1 : ℝ) 3
  let T : ℝ → ℝ := fun x ↦ x - 1
  have hK_ne : K ≠ univ := by
    intro h
    have hneg : (-1 : ℝ) ∈ K := h ▸ mem_univ (-1 : ℝ)
    norm_num [K] at hneg
  have hU_sub : U ⊆ K := fun x hx ↦ (by linarith [hx.1] : (0 : ℝ) ≤ x)
  have hclU : closure U = Icc (1 : ℝ) 3 := closure_Ioo (by norm_num)
  have hdiff : closure U \ U = {(1 : ℝ), 3} := by
    rw [hclU, Icc_sdiff_Ioo_same (by norm_num)]
  have hT_cont : Continuous T := continuous_id.sub continuous_const
  have hTK : MapsTo T (closure U) K := by
    intro x hx
    rw [hclU] at hx
    change 0 ≤ x - 1
    linarith [hx.1]
  have hT_comp : IsCompact (closure (T '' closure U)) := by
    rw [hclU]
    exact isCompact_closure_image_real_of_isBounded hT_cont isCompact_Icc.isBounded
  refine ⟨K, U, T, isClosed_Ici, convex_Ici (0 : ℝ), hK_ne, hU_sub,
    isOpen_Ioo.preimage continuous_subtypeVal, by norm_num [U],
    isCompact_Icc.isBounded.subset Ioo_subset_Icc_self,
    hTK, hT_cont.continuousOn, hT_comp,
    fun s hs ↦ isCompact_closure_image_real_of_isBounded hT_cont hs, ?_, ?_⟩
  · rintro ⟨u, -, hu⟩
    have hfix : u - 1 = u := hu
    linarith
  · rintro ⟨u, hu, lam, hlam, hu_eq⟩
    rw [hdiff, mem_insert_iff, mem_singleton_iff] at hu
    rcases hu with rfl | rfl
    · have h1 : (1 : ℝ) = lam * (1 - 1) := hu_eq
      linarith
    · have h3 : (3 : ℝ) = lam * (3 - 1) := hu_eq
      nlinarith [hlam.1, hlam.2]

/-- Sharpness counterexample showing that boundedness of `U` (or compactness of
`closure (T '' closure U)`) cannot be dropped when `T` only maps bounded sets to precompact images:
on `K = univ` and `U = (-1, ∞)`, the translation `T x = x + 1` satisfies every hypothesis of
`leraySchauderNonlinearAlternative_univ` except boundedness of `U`, yet admits neither a fixed
point in `closure U` nor a boundary-ray solution on `closure U \ U = {-1}`. -/
theorem exists_counterexample_leraySchauderNonlinearAlternative_unbounded :
    ∃ (K U : Set ℝ) (T : ℝ → ℝ),
      IsClosed K ∧ Convex ℝ K ∧ U ⊆ K ∧
        IsOpen U ∧ IsOpen ((Subtype.val : K → ℝ) ⁻¹' U) ∧ (0 : ℝ) ∈ U ∧
        ¬ Bornology.IsBounded U ∧
        MapsTo T (closure U) K ∧ ContinuousOn T (closure U) ∧
        (∀ s : Set ℝ, Bornology.IsBounded s → IsCompact (closure (T '' s))) ∧
        ¬ IsCompact (closure (T '' closure U)) ∧
        (¬ ∃ u ∈ closure U, Function.IsFixedPt T u) ∧
        (¬ ∃ u ∈ closure U \ U, ∃ lam ∈ Ioo (0 : ℝ) 1, u = lam • T u) := by
  let K : Set ℝ := univ
  let U : Set ℝ := Ioi (-1 : ℝ)
  let T : ℝ → ℝ := fun x ↦ x + 1
  have hT_cont : Continuous T := continuous_id.add continuous_const
  have hU_unbdd : ¬ Bornology.IsBounded U := by
    intro hb
    obtain ⟨R, hR⟩ := hb.subset_closedBall (0 : ℝ)
    have hx : max R 0 + 1 ∈ U := by
      change (-1 : ℝ) < max R 0 + 1
      linarith [le_max_right R 0]
    have hmem := hR hx
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hmem
    linarith [le_max_left R 0]
  have hclU : closure U = Ici (-1 : ℝ) := closure_Ioi (-1 : ℝ)
  have hdiff : closure U \ U = {(-1 : ℝ)} := by
    rw [← isOpen_Ioi.frontier_eq, frontier_Ioi]
  have hnot_comp : ¬ IsCompact (closure (T '' closure U)) := by
    intro hcomp
    obtain ⟨R, hR⟩ := (hcomp.isBounded.subset subset_closure).subset_closedBall (0 : ℝ)
    have hx : max R 0 ∈ closure U := by
      rw [hclU]
      exact (by linarith [le_max_right R 0] : (-1 : ℝ) ≤ max R 0)
    have hmem := hR (mem_image_of_mem T hx)
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ max R 0 + 1)] at hmem
    linarith [le_max_left R 0]
  refine ⟨K, U, T, isClosed_univ, convex_univ, subset_univ U, isOpen_Ioi,
    isOpen_Ioi.preimage continuous_subtypeVal, by norm_num [U], hU_unbdd,
    mapsTo_univ T (closure U), hT_cont.continuousOn,
    fun s hs ↦ isCompact_closure_image_real_of_isBounded hT_cont hs, hnot_comp, ?_, ?_⟩
  · rintro ⟨u, -, hu⟩
    have hfix : u + 1 = u := hu
    linarith
  · rintro ⟨u, hu, lam, -, hu_eq⟩
    rw [hdiff, mem_singleton_iff] at hu
    subst hu
    have h0 : (-1 : ℝ) = lam * (-1 + 1) := hu_eq
    linarith

end Witnesses

end GranasDugundji

end FixedPoint
