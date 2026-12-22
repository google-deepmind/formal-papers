/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LinearAlgebra.LinearIndependent.LinearPMap.Comp
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.SelfAdjoint
public import TauCeti.LinearAlgebra.LinearPMap.Restrict
public import TauCeti.Topology.Algebra.Module.LinearPMap.Basic

import PaperLib.Analysis.UnboundedOperator.EssentialSelfAdjoint
import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Closed-Range Adjoint Criterion, Product Operators, and Subspace-Restriction Adjoints

Theory of closed-range criteria, finite `L²` product operators, and subspace-restriction adjoint
intertwining for unbounded linear operators (`LinearPMap`) between general `RCLike` Hilbert spaces
(covering both `ℝ` and `ℂ`).

## Main declarations

* `LinearPMap.HasCore.dense_of_dense`, `LinearPMap.HasCore.adjoint_domRestrict`: core–density and
  core–adjoint preliminaries for two-space unbounded operators (building on `TauCeti`'s
  `LinearPMap.IsClosed.isClosed_ker`, `LinearPMap.orthogonal_range_eq_ker_adjoint`,
  `LinearPMap.topologicalClosure_range_eq_orthogonal_ker_adjoint`, and
  `LinearPMap.orthogonal_range_adjoint_eq_ker`).
* `LinearPMap.exists_apply_eq_and_norm_le_of_adjoint_bound`,
  `LinearPMap.range_eq_of_adjoint_bound`,
  `LinearPMap.exists_apply_eq_and_norm_le_of_range_eq`,
  `LinearPMap.exists_adjoint_bound_of_range_eq`,
  `LinearPMap.range_eq_iff_exists_adjoint_bound`: Hörmander's closed-range adjoint criterion
  characterizing `T.range = V` by an a priori estimate `‖g‖ ≤ C * ‖T† g‖` on `V ∩ D(T†)`.
* `LinearPMap.piLp2`, `LinearPMap.mem_piLp2_domain`, `LinearPMap.piLp2_apply`,
  `LinearPMap.mem_ker_piLp2_iff`, `LinearPMap.mem_range_piLp2_iff`,
  `LinearPMap.mem_graph_piLp2_iff`, `LinearPMap.dense_domain_piLp2_iff`,
  `LinearPMap.isClosed_piLp2_iff`, `LinearPMap.mem_adjoint_piLp2_domain_iff`,
  `LinearPMap.adjoint_piLp2_apply`, `LinearPMap.adjoint_piLp2`,
  `LinearPMap.norm_le_of_forall_adjoint_bound_piLp2`, `LinearPMap.exists_adjoint_bound_piLp2`:
  finite `PiLp 2` products of unbounded operators, their domains, kernels, ranges, graphs,
  closedness, componentwise adjoints, and uniform adjoint-bound transfer.
* `LinearPMap.mem_adjoint_domain_of_intertwine`, `LinearPMap.adjoint_intertwine_apply`: adjoint
  intertwining under bounded operators with bounded additive perturbations.
* `LinearPMap.mem_adjoint_restrict_domain_of_mem_adjoint_domain`,
  `LinearPMap.adjoint_restrict_apply_of_mem_adjoint_domain`,
  `LinearPMap.coe_mem_adjoint_domain_of_mem_adjoint_restrict_domain`,
  `LinearPMap.mem_adjoint_restrict_domain_iff`, `LinearPMap.adjoint_restrict_apply`,
  `LinearPMap.map_adjoint_eq_adjoint_perturbation_of_intertwine`,
  `LinearPMap.coe_adjoint_restrict_eq_adjoint_of_perturbation_zero`,
  `LinearPMap.norm_adjoint_le_norm_adjoint_restrict_add`,
  `LinearPMap.adjoint_bound_restrict_of_adjoint_bound_of_perturbation_zero`,
  `LinearPMap.adjoint_bound_restrict_of_adjoint_bound`: domain identification, orthogonal-projection
  formula, and quantitative adjoint-bound transfer for restrictions to closed kernel subspaces.
* `LinearPMap.exists_range_eq_and_adjoint_bound_euclideanSpace`,
  `LinearPMap.exists_range_lt_and_not_adjoint_bound_euclideanSpace`: nontrivial positive and
  negative witnesses on `EuclideanSpace ℂ (Fin 2)`.

## References

* L. Hörmander, *An Introduction to Complex Analysis in Several Variables*, 3rd ed.,
  North-Holland (1990), Theorem 1.1.4 and Lemma 4.1.1.
* J. Weidmann, *Linear Operators in Hilbert Spaces*, Springer (1980), Chapter 5.
* K. Schmüdgen, *Unbounded Self-adjoint Operators on Hilbert Space*, Springer (2012), Chapter 1.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace LinearPMap

namespace LinearPMap

/-! ### Two-space core preliminaries -/

section TopologicalPreliminaries

variable {R E F : Type*} [CommRing R] [AddCommGroup E] [AddCommGroup F]
  [Module R E] [Module R F] [TopologicalSpace E] [TopologicalSpace F]
  [ContinuousAdd E] [ContinuousAdd F] [TopologicalSpace R]
  [ContinuousSMul R E] [ContinuousSMul R F]

/-- Every core of a closed densely defined operator is dense in the ambient space. -/
theorem HasCore.dense_of_dense {T : E →ₗ.[R] F} {S : Submodule R E}
    (hcl : T.IsClosed) (hT : Dense (T.domain : Set E)) (hcore : T.HasCore S) :
    Dense (S : Set E) := by
  have hclos : (T.domRestrict S).IsClosable := hcl.isClosable.leIsClosable domRestrict_le
  have hgraph : (T.domRestrict S).graph.topologicalClosure = T.graph := by
    rw [hclos.graph_closure_eq_closure_graph, hcore.closure_eq]
  rw [dense_iff_closure_eq]
  refine Set.eq_univ_of_univ_subset ?_
  rw [← hT.closure_eq]
  refine closure_minimal (fun x hx ↦ ?_) isClosed_closure
  have hxgraph : (x, T ⟨x, hx⟩) ∈ _root_.closure ((T.domRestrict S).graph : Set (E × F)) := by
    rw [← Submodule.topologicalClosure_coe, hgraph]
    exact T.mem_graph ⟨x, hx⟩
  have hsub : Prod.fst '' ((T.domRestrict S).graph : Set (E × F)) ⊆ (S : Set E) := by
    rintro _ ⟨⟨a, b⟩, hab, rfl⟩
    exact (Submodule.mem_inf.mp (mem_domain_of_mem_graph hab)).1
  exact closure_mono hsub
    (image_closure_subset_closure_image continuous_fst ⟨(x, T ⟨x, hx⟩), hxgraph, rfl⟩)

end TopologicalPreliminaries

section CoreAdjoint

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

/-- Restricting a closed densely defined operator to a core does not change its adjoint. -/
theorem HasCore.adjoint_domRestrict [CompleteSpace E] {T : E →ₗ.[𝕜] F} {S : Submodule 𝕜 E}
    (hcl : T.IsClosed) (hT : Dense (T.domain : Set E)) (hcore : T.HasCore S) :
    (T.domRestrict S)† = T† := by
  have hclos : (T.domRestrict S).IsClosable := hcl.isClosable.leIsClosable domRestrict_le
  have hdenseS : Dense ((T.domRestrict S).domain : Set E) := by
    rw [domRestrict_domain, inf_eq_left.mpr hcore.le_domain]
    exact hcore.dense_of_dense hcl hT
  rw [← hclos.adjoint_closure hdenseS, hcore.closure_eq]

end CoreAdjoint

/-! ### Hörmander's closed-range adjoint criterion -/

section HormanderClosedRange

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

private theorem norm_inner_le_of_adjoint_bound {T : E →ₗ.[𝕜] F}
    (hT : Dense (T.domain : Set E)) {V : Submodule 𝕜 F} (hV : _root_.IsClosed (V : Set F))
    (hTV : PaperLib.LinearPMap.range T ≤ V) {C : ℝ}
    (hbound : ∀ g : T†.domain, (g : F) ∈ V → ‖(g : F)‖ ≤ C * ‖T† g‖)
    {f : F} (hf : f ∈ V) (g : T†.domain) :
    ‖⟪f, (g : F)⟫_𝕜‖ ≤ (C * ‖f‖) * ‖T† g‖ := by
  have : CompleteSpace V := hV.completeSpace_coe
  have hVperp : Vᗮ ≤ T†.ker := by
    rw [← orthogonal_range_eq_ker_adjoint hT, ← PaperLib.LinearPMap.range_def]
    exact Submodule.orthogonal_le hTV
  let g₁ : F := V.starProjection (g : F)
  let g₂ : F := (g : F) - g₁
  have hg₁V : g₁ ∈ V := V.starProjection_apply_mem (g : F)
  have hg₂perp : g₂ ∈ Vᗮ := V.sub_starProjection_mem_orthogonal (g : F)
  have hg₂ker : g₂ ∈ T†.ker := hVperp hg₂perp
  have hg₂D : g₂ ∈ T†.domain := ker_le_domain hg₂ker
  have hg₂val : T† ⟨g₂, hg₂D⟩ = 0 := coe_mem_ker_iff.mp hg₂ker
  have hg₁D : g₁ ∈ T†.domain := by
    simpa only [g₂, sub_sub_cancel] using T†.domain.sub_mem g.property hg₂D
  have hTadj_eq : T† ⟨g₁, hg₁D⟩ = T† g := by
    have hsplit : g = ⟨g₁, hg₁D⟩ + ⟨g₂, hg₂D⟩ :=
      Subtype.ext (by simp only [Submodule.coe_add, g₂, add_sub_cancel])
    conv_rhs => rw [hsplit]
    rw [map_add, hg₂val, add_zero]
  have hinner : ⟪f, (g : F)⟫_𝕜 = ⟪f, g₁⟫_𝕜 := by
    have hsplit : (g : F) = g₁ + g₂ := by simp only [g₂, add_sub_cancel]
    rw [hsplit, inner_add_right, Submodule.inner_right_of_mem_orthogonal hf hg₂perp, add_zero]
  calc ‖⟪f, (g : F)⟫_𝕜‖
      = ‖⟪f, g₁⟫_𝕜‖ := by rw [hinner]
    _ ≤ ‖f‖ * ‖g₁‖ := norm_inner_le_norm f g₁
    _ ≤ ‖f‖ * (C * ‖T† ⟨g₁, hg₁D⟩‖) := by gcongr; exact hbound ⟨g₁, hg₁D⟩ hg₁V
    _ = (C * ‖f‖) * ‖T† g‖ := by rw [hTadj_eq]; ring

/-- **Hörmander's closed-range solvability estimate.** For a closed densely defined operator
`T : E →ₗ.[𝕜] F` whose range lies in a closed subspace `V`, if `‖g‖ ≤ C * ‖T† g‖` holds on
`V ∩ D(T†)` with `0 ≤ C`, then every `f ∈ V` admits a solution `x ∈ D(T)` of `T x = f` with
`‖x‖ ≤ C * ‖f‖`. -/
theorem exists_apply_eq_and_norm_le_of_adjoint_bound {T : E →ₗ.[𝕜] F}
    (hcl : T.IsClosed) (hT : Dense (T.domain : Set E))
    {V : Submodule 𝕜 F} (hV : _root_.IsClosed (V : Set F))
    (hTV : PaperLib.LinearPMap.range T ≤ V)
    {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ g : T†.domain, (g : F) ∈ V → ‖(g : F)‖ ≤ C * ‖T† g‖)
    {f : F} (hf : f ∈ V) :
    ∃ x : T.domain, T x = f ∧ ‖(x : E)‖ ≤ C * ‖f‖ := by
  have hkey := norm_inner_le_of_adjoint_bound hT hV hTV hbound hf
  have hwd : ∀ g₁ g₂ : T†.domain, T† g₁ = T† g₂ → ⟪f, (g₁ : F)⟫_𝕜 = ⟪f, (g₂ : F)⟫_𝕜 := by
    intro g₁ g₂ hEq
    have h0 := hkey (g₁ - g₂)
    rw [map_sub, hEq, sub_self, norm_zero, mul_zero] at h0
    have hsub : ⟪f, (g₁ : F) - (g₂ : F)⟫_𝕜 = 0 := norm_le_zero_iff.mp h0
    rwa [inner_sub_right, sub_eq_zero] at hsub
  let M : Submodule 𝕜 E := PaperLib.LinearPMap.range T†
  let φLin : M →ₗ[𝕜] 𝕜 :=
    { toFun := fun w ↦ ⟪f, ((PaperLib.LinearPMap.mem_range.mp w.property).choose : F)⟫_𝕜
      map_add' := fun w₁ w₂ ↦ by
        have hsum : T† ((PaperLib.LinearPMap.mem_range.mp (w₁ + w₂).property).choose) =
            T† ((PaperLib.LinearPMap.mem_range.mp w₁.property).choose +
              (PaperLib.LinearPMap.mem_range.mp w₂.property).choose) := by
          rw [map_add, (PaperLib.LinearPMap.mem_range.mp w₁.property).choose_spec,
            (PaperLib.LinearPMap.mem_range.mp w₂.property).choose_spec,
            (PaperLib.LinearPMap.mem_range.mp (w₁ + w₂).property).choose_spec]; rfl
        rw [hwd _ _ hsum, Submodule.coe_add, inner_add_right]
      map_smul' := fun c w ↦ by
        have hsmul : T† ((PaperLib.LinearPMap.mem_range.mp (c • w).property).choose) =
            T† (c • (PaperLib.LinearPMap.mem_range.mp w.property).choose) := by
          rw [map_smul, (PaperLib.LinearPMap.mem_range.mp w.property).choose_spec,
            (PaperLib.LinearPMap.mem_range.mp (c • w).property).choose_spec]; rfl
        rw [hwd _ _ hsmul, Submodule.coe_smul, inner_smul_right, RingHom.id_apply, smul_eq_mul] }
  have hφ_apply : ∀ g : T†.domain,
      φLin ⟨T† g, PaperLib.LinearPMap.apply_mem_range T† g⟩ = ⟪f, (g : F)⟫_𝕜 := fun g ↦
    hwd _ g
      (PaperLib.LinearPMap.mem_range.mp (PaperLib.LinearPMap.apply_mem_range T† g)).choose_spec
  have hφ_bound : ∀ w : M, ‖φLin w‖ ≤ (C * ‖f‖) * ‖w‖ := fun w ↦ by
    obtain ⟨g, hg⟩ := PaperLib.LinearPMap.mem_range.mp w.property
    rw [show w = ⟨T† g, PaperLib.LinearPMap.apply_mem_range T† g⟩ from Subtype.ext hg.symm,
      hφ_apply g]
    exact hkey g
  let φL : StrongDual 𝕜 M := φLin.mkContinuous (C * ‖f‖) hφ_bound
  let K : Submodule 𝕜 E := M.topologicalClosure
  have : CompleteSpace K := M.isClosed_topologicalClosure.completeSpace_coe
  let ι : M →L[𝕜] K :=
    ⟨M.subtype.codRestrict K fun w ↦ M.le_topologicalClosure w.property,
      continuous_subtypeVal.subtype_mk _⟩
  have hι_iso : Isometry ι := fun _ _ ↦ rfl
  have hι_dense : DenseRange ι := by
    rw [Metric.denseRange_iff]
    intro z r hr
    obtain ⟨y, hyM, hyr⟩ := Metric.mem_closure_iff.mp z.property r hr
    exact ⟨⟨y, hyM⟩, hyr⟩
  let φK : StrongDual 𝕜 K := φL.extend ι
  have hφK_eq : ∀ w : M, φK (ι w) = φL w :=
    ContinuousLinearMap.extend_eq φL hι_dense hι_iso.isUniformInducing
  have hφK_bound : ∀ z : K, ‖φK z‖ ≤ (C * ‖f‖) * ‖z‖ := fun z ↦
    hι_dense.induction_on z
      (isClosed_le φK.continuous.norm (continuous_const.mul continuous_norm))
      fun w ↦ by rw [hφK_eq w]; exact hφ_bound w
  have hφK_norm : ‖φK‖ ≤ C * ‖f‖ :=
    ContinuousLinearMap.opNorm_le_bound φK (mul_nonneg hC (norm_nonneg f)) hφK_bound
  let x₀ : K := (InnerProductSpace.toDual 𝕜 K).symm φK
  have hx₀_norm : ‖(x₀ : E)‖ ≤ C * ‖f‖ :=
    ((InnerProductSpace.toDual 𝕜 K).symm.norm_map φK).trans_le hφK_norm
  have hpair : ∀ g : T†.domain, ⟪f, (g : F)⟫_𝕜 = ⟪(x₀ : E), T† g⟫_𝕜 := fun g ↦ by
    let w : M := ⟨T† g, PaperLib.LinearPMap.apply_mem_range T† g⟩
    calc ⟪f, (g : F)⟫_𝕜 = φL w := (hφ_apply g).symm
      _ = φK (ι w) := (hφK_eq w).symm
      _ = ⟪x₀, ι w⟫_𝕜 := (InnerProductSpace.toDual_symm_apply (x := ι w) (y := φK)).symm
      _ = ⟪(x₀ : E), T† g⟫_𝕜 := rfl
  have hx₀_adj : (x₀ : E) ∈ (T†)†.domain := mem_adjoint_domain_of_exists (x₀ : E) ⟨f, hpair⟩
  have hx₀_val : (T†)† ⟨(x₀ : E), hx₀_adj⟩ = f :=
    adjoint_apply_eq (dense_adjoint_domain hcl.isClosable) ⟨(x₀ : E), hx₀_adj⟩ hpair
  have hTT : (T†)† = T := adjoint_adjoint hcl hT
  have hx₀_dom : (x₀ : E) ∈ T.domain := hTT ▸ hx₀_adj
  refine ⟨⟨(x₀ : E), hx₀_dom⟩, ?_, hx₀_norm⟩
  rw [← hx₀_val]
  exact ((le_of_eq hTT).2 (x := ⟨(x₀ : E), hx₀_adj⟩) (y := ⟨(x₀ : E), hx₀_dom⟩) rfl).symm

/-- **Hörmander's closed-range sufficiency.** Under the adjoint bound `‖g‖ ≤ C * ‖T† g‖` on
`V ∩ D(T†)`, the range of the closed densely defined operator `T` equals `V`. -/
theorem range_eq_of_adjoint_bound {T : E →ₗ.[𝕜] F}
    (hcl : T.IsClosed) (hT : Dense (T.domain : Set E))
    {V : Submodule 𝕜 F} (hV : _root_.IsClosed (V : Set F))
    (hTV : PaperLib.LinearPMap.range T ≤ V)
    {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ g : T†.domain, (g : F) ∈ V → ‖(g : F)‖ ≤ C * ‖T† g‖) :
    PaperLib.LinearPMap.range T = V := by
  refine le_antisymm hTV fun f hf ↦ ?_
  obtain ⟨x, hx, _⟩ := exists_apply_eq_and_norm_le_of_adjoint_bound hcl hT hV hTV hC hbound hf
  exact PaperLib.LinearPMap.mem_range.mpr ⟨x, hx⟩

/-- **Open-mapping solvability bound for closed operators.** If a closed operator `T : E →ₗ.[𝕜] F`
has closed range `V`, then there exists `C > 0` such that every `f ∈ V` admits a preimage
`x ∈ D(T)` with `T x = f` and `‖x‖ ≤ C * ‖f‖`. -/
theorem exists_apply_eq_and_norm_le_of_range_eq {T : E →ₗ.[𝕜] F}
    (hcl : T.IsClosed) {V : Submodule 𝕜 F} (hV : _root_.IsClosed (V : Set F))
    (hTV : PaperLib.LinearPMap.range T = V) :
    ∃ C : ℝ, 0 < C ∧ ∀ f ∈ V, ∃ x : T.domain, T x = f ∧ ‖(x : E)‖ ≤ C * ‖f‖ := by
  have : CompleteSpace T.graph := hcl.completeSpace_coe
  have : CompleteSpace V := hV.completeSpace_coe
  let πLin : T.graph →ₗ[𝕜] V :=
    ((LinearMap.snd 𝕜 E F).comp T.graph.subtype).codRestrict V fun p ↦ by
      rw [← hTV]
      obtain ⟨x, _, hx2⟩ := T.mem_graph_iff.mp p.property
      exact PaperLib.LinearPMap.mem_range.mpr ⟨x, hx2⟩
  let π : T.graph →L[𝕜] V := ⟨πLin, (continuous_snd.comp continuous_subtypeVal).subtype_mk _⟩
  have hπ_surj : Function.Surjective π := fun v ↦ by
    have hv : (v : F) ∈ PaperLib.LinearPMap.range T := by rw [hTV]; exact v.property
    obtain ⟨x, hx⟩ := PaperLib.LinearPMap.mem_range.mp hv
    exact ⟨⟨((x : E), T x), T.mem_graph x⟩, Subtype.ext hx⟩
  obtain ⟨C, hC, hpre⟩ := π.exists_preimage_norm_le hπ_surj
  refine ⟨C, hC, fun f hf ↦ ?_⟩
  obtain ⟨p, hp_eq, hp_norm⟩ := hpre ⟨f, hf⟩
  obtain ⟨x, hx1, hx2⟩ := T.mem_graph_iff.mp p.property
  refine ⟨x, hx2.trans (congrArg Subtype.val hp_eq), ?_⟩
  calc ‖(x : E)‖ = ‖(p : E × F).1‖ := by rw [hx1]
    _ ≤ ‖(p : E × F)‖ := norm_fst_le (p : E × F)
    _ ≤ C * ‖f‖ := hp_norm

/-- **Hörmander's closed-range necessity.** If a closed densely defined operator `T : E →ₗ.[𝕜] F`
satisfies `PaperLib.LinearPMap.range T = V` for a closed subspace `V`, then there exists `C > 0`
such that `‖g‖ ≤ C * ‖T† g‖` for all `g ∈ V ∩ D(T†)`. -/
theorem exists_adjoint_bound_of_range_eq {T : E →ₗ.[𝕜] F}
    (hcl : T.IsClosed) (hT : Dense (T.domain : Set E))
    {V : Submodule 𝕜 F} (hV : _root_.IsClosed (V : Set F))
    (hTV : PaperLib.LinearPMap.range T = V) :
    ∃ C : ℝ, 0 < C ∧ ∀ g : T†.domain, (g : F) ∈ V → ‖(g : F)‖ ≤ C * ‖T† g‖ := by
  obtain ⟨C, hC, hsol⟩ := exists_apply_eq_and_norm_le_of_range_eq hcl hV hTV
  refine ⟨C, hC, fun g hgV ↦ ?_⟩
  obtain ⟨x, hx, hxnorm⟩ := hsol (g : F) hgV
  by_cases hg0 : ‖(g : F)‖ = 0
  · rw [hg0]; exact mul_nonneg hC.le (norm_nonneg _)
  · have hgpos : 0 < ‖(g : F)‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hg0)
    have hsq : ‖(g : F)‖ * ‖(g : F)‖ ≤ (C * ‖T† g‖) * ‖(g : F)‖ := by
      calc ‖(g : F)‖ * ‖(g : F)‖
          = ‖(g : F)‖ ^ 2 := (sq _).symm
        _ = ‖⟪(g : F), (g : F)⟫_𝕜‖ := by
            rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
              abs_of_nonneg (norm_nonneg _)]
        _ = ‖⟪(g : F), T x⟫_𝕜‖ := by rw [hx]
        _ = ‖⟪T† g, (x : E)⟫_𝕜‖ := by rw [adjoint_isFormalAdjoint hT g x]
        _ ≤ ‖T† g‖ * ‖(x : E)‖ := norm_inner_le_norm _ _
        _ ≤ ‖T† g‖ * (C * ‖(g : F)‖) := by gcongr
        _ = (C * ‖T† g‖) * ‖(g : F)‖ := by ring
    exact le_of_mul_le_mul_right hsq hgpos

/-- **Hörmander's closed-range adjoint criterion.** For a closed densely defined operator
`T : E →ₗ.[𝕜] F` and a closed subspace `V` containing `PaperLib.LinearPMap.range T`, we have
`PaperLib.LinearPMap.range T = V` if and only if there exists `C > 0` such that
`‖g‖ ≤ C * ‖T† g‖` for all `g ∈ V ∩ D(T†)`. -/
theorem range_eq_iff_exists_adjoint_bound {T : E →ₗ.[𝕜] F}
    (hcl : T.IsClosed) (hT : Dense (T.domain : Set E))
    {V : Submodule 𝕜 F} (hV : _root_.IsClosed (V : Set F))
    (hTV : PaperLib.LinearPMap.range T ≤ V) :
    PaperLib.LinearPMap.range T = V ↔
      ∃ C : ℝ, 0 < C ∧ ∀ g : T†.domain, (g : F) ∈ V → ‖(g : F)‖ ≤ C * ‖T† g‖ :=
  ⟨exists_adjoint_bound_of_range_eq hcl hT hV,
    fun ⟨_, hC, hbound⟩ ↦ range_eq_of_adjoint_bound hcl hT hV hTV hC.le hbound⟩

end HormanderClosedRange

/-! ### Finite `PiLp 2` product of unbounded operators -/

section PiLp2Product

section Algebra

variable {𝕜 ι : Type*} {E F : ι → Type*} [Ring 𝕜]
  [∀ i, AddCommGroup (E i)] [∀ i, Module 𝕜 (E i)]
  [∀ i, AddCommGroup (F i)] [∀ i, Module 𝕜 (F i)]

/-- The coordinatewise product of a family of partial linear maps `T i : E i →ₗ.[𝕜] F i` on the
`L²` product `PiLp 2 E →ₗ.[𝕜] PiLp 2 F`. -/
def piLp2 (T : ∀ i, E i →ₗ.[𝕜] F i) : PiLp 2 E →ₗ.[𝕜] PiLp 2 F where
  domain := (Submodule.pi Set.univ fun i ↦ (T i).domain).comap
    (WithLp.linearEquiv 2 𝕜 (∀ i, E i)).toLinearMap
  toFun :=
    { toFun := fun x ↦ WithLp.toLp 2 fun i ↦ T i ⟨(x : PiLp 2 E) i, x.property i trivial⟩
      map_add' := fun x y ↦ by
        ext i
        change T i ⟨(x : PiLp 2 E) i + (y : PiLp 2 E) i, _⟩ =
          T i ⟨(x : PiLp 2 E) i, x.property i trivial⟩ +
              T i ⟨(y : PiLp 2 E) i, y.property i trivial⟩
        rw [← map_add]; rfl
      map_smul' := fun c x ↦ by
        ext i
        change T i ⟨c • (x : PiLp 2 E) i, _⟩ = c • T i ⟨(x : PiLp 2 E) i, x.property i trivial⟩
        rw [← map_smul]; rfl }

/-- Definitional formula for the domain of `piLp2 T`. -/
theorem piLp2_domain (T : ∀ i, E i →ₗ.[𝕜] F i) :
    (piLp2 T).domain = (Submodule.pi Set.univ fun i ↦ (T i).domain).comap
      (WithLp.linearEquiv 2 𝕜 (∀ i, E i)).toLinearMap :=
  rfl

/-- Membership in the domain of `piLp2 T` holds coordinatewise. -/
@[simp]
theorem mem_piLp2_domain {T : ∀ i, E i →ₗ.[𝕜] F i} {x : PiLp 2 E} :
    x ∈ (piLp2 T).domain ↔ ∀ i, x i ∈ (T i).domain := by
  simp only [piLp2_domain, Submodule.mem_comap, Submodule.mem_pi, Set.mem_univ, forall_const]
  rfl

/-- Evaluation of `piLp2 T` at coordinate `i` equals `T i` applied to coordinate `i`. -/
@[simp]
theorem piLp2_apply (T : ∀ i, E i →ₗ.[𝕜] F i) (x : (piLp2 T).domain) (i : ι) :
    (piLp2 T x) i = T i ⟨(x : PiLp 2 E) i, mem_piLp2_domain.mp x.property i⟩ :=
  rfl

/-- A family of domain vectors assembles into a vector in `(piLp2 T).domain`. -/
theorem toLp_mem_piLp2_domain (T : ∀ i, E i →ₗ.[𝕜] F i) (x : ∀ i, (T i).domain) :
    WithLp.toLp 2 (fun i ↦ (x i : E i)) ∈ (piLp2 T).domain :=
  mem_piLp2_domain.mpr fun i ↦ (x i).property

/-- Evaluation of `piLp2 T` on `WithLp.toLp 2`. -/
theorem piLp2_apply_toLp (T : ∀ i, E i →ₗ.[𝕜] F i) (x : ∀ i, (T i).domain) :
    piLp2 T ⟨WithLp.toLp 2 (fun i ↦ (x i : E i)), toLp_mem_piLp2_domain T x⟩ =
      WithLp.toLp 2 (fun i ↦ T i (x i)) :=
  rfl

/-- The kernel of `piLp2 T` consists of vectors whose coordinates lie in each `(T i).ker`. -/
theorem mem_ker_piLp2_iff {T : ∀ i, E i →ₗ.[𝕜] F i} {x : PiLp 2 E} :
    x ∈ (piLp2 T).ker ↔ ∀ i, x i ∈ (T i).ker := by
  rw [mem_ker_iff]
  constructor
  · rintro ⟨y, rfl, hy⟩ i
    rw [mem_ker_iff]
    refine ⟨⟨(y : PiLp 2 E) i, mem_piLp2_domain.mp y.property i⟩, rfl, ?_⟩
    exact congrArg (fun z : PiLp 2 F ↦ z i) hy
  · intro h
    have h' : ∀ i, ∃ y : (T i).domain, x i = (y : E i) ∧ T i y = 0 := fun i ↦
      mem_ker_iff.mp (h i)
    choose y hy1 hy2 using h'
    have hx : x ∈ (piLp2 T).domain := mem_piLp2_domain.mpr fun i ↦ hy1 i ▸ (y i).property
    refine ⟨⟨x, hx⟩, rfl, ?_⟩
    ext i
    change T i ⟨x i, mem_piLp2_domain.mp hx i⟩ = 0
    rw [← hy2 i]
    exact congrArg (T i) (Subtype.ext (hy1 i))

/-- The range of `piLp2 T` consists of vectors whose coordinates lie in each `(T i).range`. -/
theorem mem_range_piLp2_iff {T : ∀ i, E i →ₗ.[𝕜] F i} {y : PiLp 2 F} :
    y ∈ PaperLib.LinearPMap.range (piLp2 T) ↔ ∀ i, y i ∈ PaperLib.LinearPMap.range (T i) := by
  rw [PaperLib.LinearPMap.mem_range]
  constructor
  · rintro ⟨x, rfl⟩ i
    exact PaperLib.LinearPMap.mem_range.mpr
      ⟨⟨(x : PiLp 2 E) i, mem_piLp2_domain.mp x.property i⟩, rfl⟩
  · intro h
    have h' : ∀ i, ∃ x : (T i).domain, T i x = y i := fun i ↦
      PaperLib.LinearPMap.mem_range.mp (h i)
    choose x hx using h'
    refine ⟨⟨WithLp.toLp 2 fun i ↦ (x i : E i), toLp_mem_piLp2_domain T x⟩, ?_⟩
    ext i
    exact hx i

end Algebra

section GraphAndTopology

variable {𝕜 ι : Type*} {E F : ι → Type*} [CommRing 𝕜]
  [∀ i, AddCommGroup (E i)] [∀ i, Module 𝕜 (E i)]
  [∀ i, AddCommGroup (F i)] [∀ i, Module 𝕜 (F i)]

/-- The graph of `piLp2 T` is characterized coordinatewise by the graphs of `T i`. -/
theorem mem_graph_piLp2_iff {T : ∀ i, E i →ₗ.[𝕜] F i} {z : PiLp 2 E × PiLp 2 F} :
    z ∈ (piLp2 T).graph ↔ ∀ i, (z.1 i, z.2 i) ∈ (T i).graph := by
  obtain ⟨u, v⟩ := z
  rw [mem_graph_iff]
  constructor
  · rintro ⟨x, rfl, rfl⟩ i
    exact (T i).mem_graph_iff.mpr ⟨⟨(x : PiLp 2 E) i, mem_piLp2_domain.mp x.property i⟩, rfl, rfl⟩
  · intro h
    have h' : ∀ i, ∃ x : (T i).domain, (x : E i) = u i ∧ T i x = v i := fun i ↦
      (T i).mem_graph_iff.mp (h i)
    choose x hx1 hx2 using h'
    have hu : u ∈ (piLp2 T).domain := mem_piLp2_domain.mpr fun i ↦ hx1 i ▸ (x i).property
    refine ⟨⟨u, hu⟩, rfl, ?_⟩
    ext i
    rw [piLp2_apply, ← hx2 i]
    exact congrArg (T i) (Subtype.ext (hx1 i).symm)

/-- `piLp2 T` has dense domain if and only if each coordinate operator `T i` has dense domain. -/
theorem dense_domain_piLp2_iff [∀ i, TopologicalSpace (E i)] (T : ∀ i, E i →ₗ.[𝕜] F i) :
    Dense ((piLp2 T).domain : Set (PiLp 2 E)) ↔ ∀ i, Dense ((T i).domain : Set (E i)) := by
  have hdom : ((piLp2 T).domain : Set (PiLp 2 E)) =
      (PiLp.homeomorph 2 E) ⁻¹' (Set.univ.pi fun i ↦ ((T i).domain : Set (E i))) := by
    ext x
    simp only [SetLike.mem_coe, mem_piLp2_domain, Set.mem_preimage, Set.mem_pi, Set.mem_univ,
      forall_const]
    rfl
  rw [hdom, (PiLp.homeomorph 2 E).isOpenQuotientMap.dense_preimage_iff, dense_iff_closure_eq,
    closure_pi_set]
  constructor
  · intro h i
    rw [dense_iff_closure_eq]
    ext y
    refine ⟨fun _ ↦ Set.mem_univ y, fun _ ↦ ?_⟩
    classical
    have hmem : Function.update (fun j ↦ (0 : E j)) i y ∈
        Set.univ.pi fun j ↦ _root_.closure ((T j).domain : Set (E j)) := by
      rw [h]; exact Set.mem_univ _
    simpa only [Function.update_self] using hmem i (Set.mem_univ i)
  · intro h
    ext f
    simp only [Set.mem_pi, Set.mem_univ, forall_const, iff_true]
    intro i
    rw [(h i).closure_eq]
    exact Set.mem_univ _

/-- The `PiLp 2` product of densely defined operators is densely defined. -/
theorem dense_domain_piLp2 [∀ i, TopologicalSpace (E i)] (T : ∀ i, E i →ₗ.[𝕜] F i)
    (hT : ∀ i, Dense ((T i).domain : Set (E i))) :
    Dense ((piLp2 T).domain : Set (PiLp 2 E)) :=
  (dense_domain_piLp2_iff T).mpr hT

/-- `piLp2 T` is closed if and only if each coordinate operator `T i` is closed. -/
theorem isClosed_piLp2_iff [∀ i, TopologicalSpace (E i)] [∀ i, TopologicalSpace (F i)]
    (T : ∀ i, E i →ₗ.[𝕜] F i) :
    (piLp2 T).IsClosed ↔ ∀ i, (T i).IsClosed := by
  let Φ : PiLp 2 E × PiLp 2 F ≃ₜ ∀ i, E i × F i :=
    ((PiLp.homeomorph 2 E).prodCongr (PiLp.homeomorph 2 F)).trans
      { toFun := fun p i ↦ (p.1 i, p.2 i)
        invFun := fun f ↦ (fun i ↦ (f i).1, fun i ↦ (f i).2)
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        continuous_toFun := continuous_pi fun i ↦
          ((continuous_apply i).comp continuous_fst).prodMk
            ((continuous_apply i).comp continuous_snd)
        continuous_invFun :=
          (continuous_pi fun i ↦ continuous_fst.comp (continuous_apply i)).prodMk
            (continuous_pi fun i ↦ continuous_snd.comp (continuous_apply i)) }
  have hgraph : ((piLp2 T).graph : Set (PiLp 2 E × PiLp 2 F)) =
      Φ ⁻¹' (Set.univ.pi fun i ↦ ((T i).graph : Set (E i × F i))) := by
    ext ⟨u, v⟩
    simp only [SetLike.mem_coe, mem_graph_piLp2_iff, Set.mem_preimage, Set.mem_pi, Set.mem_univ,
      forall_const]
    rfl
  rw [LinearPMap.IsClosed, hgraph, Φ.isClosed_preimage, ← closure_eq_iff_isClosed, closure_pi_set]
  constructor
  · intro h i
    rw [LinearPMap.IsClosed, ← closure_eq_iff_isClosed]
    refine Set.Subset.antisymm ?_ subset_closure
    intro p hp
    classical
    have hmem : Function.update (fun j ↦ ((0 : E j), (0 : F j))) i p ∈
        Set.univ.pi fun j ↦ _root_.closure ((T j).graph : Set (E j × F j)) := by
      intro j _
      by_cases hji : j = i
      · subst hji; simpa only [Function.update_self] using hp
      · rw [Function.update_of_ne hji]
        exact subset_closure (T j).graph.zero_mem
    rw [h] at hmem
    simpa only [Function.update_self] using hmem i (Set.mem_univ i)
  · intro h
    ext f
    simp only [Set.mem_pi, Set.mem_univ, forall_const]
    exact forall_congr' fun i ↦ by rw [_root_.IsClosed.closure_eq (h i)]

/-- The `PiLp 2` product of closed operators is closed. -/
theorem isClosed_piLp2 [∀ i, TopologicalSpace (E i)] [∀ i, TopologicalSpace (F i)]
    (T : ∀ i, E i →ₗ.[𝕜] F i) (hT : ∀ i, (T i).IsClosed) :
    (piLp2 T).IsClosed :=
  (isClosed_piLp2_iff T).mpr hT

end GraphAndTopology

section HilbertAdjoint

variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι]
  {E F : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace 𝕜 (E i)]
  [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace 𝕜 (F i)]

/-- A vector lies in the adjoint domain of `piLp2 T` if and only if every coordinate lies in the
adjoint domain of `T i`. -/
theorem mem_adjoint_piLp2_domain_iff [∀ i, CompleteSpace (E i)]
    (T : ∀ i, E i →ₗ.[𝕜] F i) {g : PiLp 2 F} :
    g ∈ (piLp2 T)†.domain ↔ ∀ i, g i ∈ (T i)†.domain := by
  classical
  constructor
  · intro hg i
    rw [mem_adjoint_domain_iff] at hg ⊢
    let ιDom : (T i).domain → (piLp2 T).domain := fun x ↦
      ⟨PiLp.single 2 i (x : E i), mem_piLp2_domain.mpr fun j ↦ by
        by_cases hji : j = i
        · subst hji; rw [PiLp.single_eq_same]; exact x.property
        · rw [PiLp.single_eq_of_ne 2 hji]; exact (T j).domain.zero_mem⟩
    have hι_cont : Continuous ιDom := by
      refine Continuous.subtype_mk ?_ _
      have hsingle : Continuous (fun a : E i ↦ PiLp.single 2 i a) := by
        refine (PiLp.homeomorph 2 E).isInducing.continuous_iff.mpr (continuous_pi fun j ↦ ?_)
        change Continuous fun a : E i ↦ (PiLp.homeomorph 2 E (PiLp.single 2 i a)) j
        by_cases hji : j = i
        · subst hji
          have heq : (fun a : E j ↦ (PiLp.homeomorph 2 E (PiLp.single 2 j a)) j) = _root_.id :=
            funext fun a ↦ PiLp.single_eq_same 2 j a
          rw [heq]; exact continuous_id
        · have heq : (fun a : E i ↦ (PiLp.homeomorph 2 E (PiLp.single 2 i a)) j) = fun _ ↦ 0 :=
            funext fun a ↦ PiLp.single_eq_of_ne 2 hji a
          rw [heq]; exact continuous_const
      exact hsingle.comp continuous_subtypeVal
    have hcomp : ((innerₛₗ 𝕜 (g i)).comp (T i).toFun : (T i).domain → 𝕜) =
        ((innerₛₗ 𝕜 g).comp (piLp2 T).toFun) ∘ ιDom := by
      funext x
      simp only [LinearMap.comp_apply, LinearPMap.toFun_eq_coe, innerₛₗ_apply_apply,
        Function.comp_apply, PiLp.inner_apply, piLp2_apply]
      rw [Finset.sum_eq_single i]
      · congr 1
        exact congrArg (T i) (Subtype.ext (PiLp.single_eq_same 2 i (x : E i)).symm)
      · intro j _ hji
        have h0 : (⟨(ιDom x : PiLp 2 E) j, mem_piLp2_domain.mp (ιDom x).property j⟩ :
            (T j).domain) = 0 :=
          Subtype.ext (PiLp.single_eq_of_ne 2 hji (x : E i))
        rw [h0, map_zero, inner_zero_right]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hcomp]
    exact hg.comp hι_cont
  · intro hg
    rw [mem_adjoint_domain_iff]
    have hfun : ((innerₛₗ 𝕜 g).comp (piLp2 T).toFun : (piLp2 T).domain → 𝕜) =
        fun x : (piLp2 T).domain ↦ ∑ i : ι, ((innerₛₗ 𝕜 (g i)).comp (T i).toFun)
          ⟨(x : PiLp 2 E) i, mem_piLp2_domain.mp x.property i⟩ := by
      funext x
      simp only [LinearMap.comp_apply, LinearPMap.toFun_eq_coe, innerₛₗ_apply_apply,
        PiLp.inner_apply, piLp2_apply]
    rw [hfun]
    suffices ∀ s : Finset ι, Continuous (fun x : (piLp2 T).domain ↦
        ∑ i ∈ s, ((innerₛₗ 𝕜 (g i)).comp (T i).toFun)
          ⟨(x : PiLp 2 E) i, mem_piLp2_domain.mp x.property i⟩) from this Finset.univ
    intro s
    induction s using Finset.cons_induction with
    | empty => simpa only [Finset.sum_empty] using continuous_const
    | cons a s _ ih =>
      simp only [Finset.sum_cons]
      have ha : Continuous (fun x : (piLp2 T).domain ↦
          ((innerₛₗ 𝕜 (g a)).comp
              (T a).toFun) ⟨(x : PiLp 2 E) a, mem_piLp2_domain.mp x.property a⟩) :=
        ((mem_adjoint_domain_iff (T a) (g a)).mp (hg a)).comp
          (((PiLp.proj (𝕜 := 𝕜) 2 E a).continuous.comp continuous_subtypeVal).subtype_mk _)
      exact ha.add ih

/-- On a densely defined `PiLp 2` product, the adjoint acts coordinatewise. -/
theorem adjoint_piLp2_apply [∀ i, CompleteSpace (E i)]
    {T : ∀ i, E i →ₗ.[𝕜] F i} (hT : ∀ i, Dense ((T i).domain : Set (E i)))
    (g : (piLp2 T)†.domain) (i : ι) :
    ((piLp2 T)† g) i =
        (T i)† ⟨(g : PiLp 2 F) i, (mem_adjoint_piLp2_domain_iff T).mp g.property i⟩ := by
  let w : PiLp 2 E := WithLp.toLp 2 fun j ↦
    (T j)† ⟨(g : PiLp 2 F) j, (mem_adjoint_piLp2_domain_iff T).mp g.property j⟩
  have heq : (piLp2 T)† g = w := by
    refine adjoint_apply_eq (dense_domain_piLp2 T hT) g fun x ↦ ?_
    simp only [PiLp.inner_apply, piLp2_apply, w]
    refine Finset.sum_congr rfl fun j _ ↦
      adjoint_isFormalAdjoint (hT j)
        ⟨(g : PiLp 2 F) j, (mem_adjoint_piLp2_domain_iff T).mp g.property j⟩
        ⟨(x : PiLp 2 E) j, mem_piLp2_domain.mp x.property j⟩
  exact congrArg (fun z : PiLp 2 E ↦ z i) heq

/-- The adjoint of a finite `PiLp 2` product of densely defined operators equals the `PiLp 2`
product of their adjoints. -/
theorem adjoint_piLp2 [∀ i, CompleteSpace (E i)]
    {T : ∀ i, E i →ₗ.[𝕜] F i} (hT : ∀ i, Dense ((T i).domain : Set (E i))) :
    (piLp2 T)† = piLp2 (fun i ↦ (T i)†) := by
  refine LinearPMap.ext ?_ fun g hg hg' ↦ ?_
  · ext g
    rw [mem_adjoint_piLp2_domain_iff, mem_piLp2_domain]
  · ext i
    rw [adjoint_piLp2_apply hT ⟨g, hg⟩ i, piLp2_apply]

/-- Uniform adjoint-bound transfer across a finite `PiLp 2` product: if every coordinate satisfies
`‖gᵢ‖ ≤ C * ‖(Tᵢ)† gᵢ‖` on `Vᵢ ∩ D((Tᵢ)†)`, then `‖g‖ ≤ C * ‖(piLp2 T)† g‖` holds on
`(∏ Vᵢ) ∩ D((piLp2 T)†)`. -/
theorem norm_le_of_forall_adjoint_bound_piLp2 [∀ i, CompleteSpace (E i)]
    {T : ∀ i, E i →ₗ.[𝕜] F i} (hT : ∀ i, Dense ((T i).domain : Set (E i)))
    {V : ∀ i, Submodule 𝕜 (F i)} {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ i, ∀ g : (T i)†.domain, (g : F i) ∈ V i → ‖(g : F i)‖ ≤ C * ‖(T i)† g‖)
    (g : (piLp2 T)†.domain) (hgV : ∀ i, (g : PiLp 2 F) i ∈ V i) :
    ‖(g : PiLp 2 F)‖ ≤ C * ‖(piLp2 T)† g‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mp ?_
  rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [adjoint_piLp2_apply hT g i, ← mul_pow]
  have hi := hbound i ⟨(g : PiLp 2 F) i, (mem_adjoint_piLp2_domain_iff T).mp g.property i⟩ (hgV i)
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mpr hi

/-- Existence form of adjoint-bound transfer across a finite `PiLp 2` product: coordinatewise
adjoint bounds yield a single uniform constant `C > 0` for `piLp2 T`. -/
theorem exists_adjoint_bound_piLp2 [∀ i, CompleteSpace (E i)]
    {T : ∀ i, E i →ₗ.[𝕜] F i} (hT : ∀ i, Dense ((T i).domain : Set (E i)))
    {V : ∀ i, Submodule 𝕜 (F i)}
    (hbound : ∀ i, ∃ C : ℝ, 0 < C ∧ ∀ g : (T i)†.domain, (g : F i) ∈ V i →
      ‖(g : F i)‖ ≤ C * ‖(T i)† g‖) :
    ∃ C : ℝ, 0 < C ∧ ∀ g : (piLp2 T)†.domain, (∀ i, (g : PiLp 2 F) i ∈ V i) →
      ‖(g : PiLp 2 F)‖ ≤ C * ‖(piLp2 T)† g‖ := by
  choose C hCpos hCb using hbound
  let Ctot : ℝ := 1 + ∑ i : ι, C i
  have hCtot_pos : 0 < Ctot := by
    have hsum : 0 ≤ ∑ i : ι, C i := Finset.sum_nonneg fun i _ ↦ (hCpos i).le
    linarith
  refine ⟨Ctot, hCtot_pos, fun g hgV ↦
    norm_le_of_forall_adjoint_bound_piLp2 hT hCtot_pos.le (fun i gi hgi ↦ ?_) g hgV⟩
  have hle : C i ≤ Ctot := by
    have hsingle : C i ≤ ∑ j : ι, C j :=
      Finset.single_le_sum (fun j _ ↦ (hCpos j).le) (Finset.mem_univ i)
    linarith
  exact (hCb i gi hgi).trans (mul_le_mul_of_nonneg_right hle (norm_nonneg _))

end HilbertAdjoint

end PiLp2Product

/-! ### Bounded intertwining and orthogonal-complement subspace restrictions -/

section IntertwiningAndRestriction

variable {𝕜 E F E₀ G G₁ G₂ : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
  [NormedAddCommGroup E₀] [InnerProductSpace 𝕜 E₀] [CompleteSpace E₀]
  [NormedAddCommGroup G] [InnerProductSpace 𝕜 G] [CompleteSpace G]

private theorem inner_intertwine_eq {T : E →ₗ.[𝕜] F} {T₀ : E₀ →ₗ.[𝕜] G}
    (hT : Dense (T.domain : Set E))
    {N : E₀ →L[𝕜] E} {M : G →L[𝕜] F} {R : E₀ →L[𝕜] F}
    (hN : ∀ x : T₀.domain, N (x : E₀) ∈ T.domain)
    (hint : ∀ x : T₀.domain, T ⟨N (x : E₀), hN x⟩ = M (T₀ x) + R (x : E₀))
    (g : T†.domain) (x : T₀.domain) :
    ⟪N.adjoint (T† g) - R.adjoint (g : F), (x : E₀)⟫_𝕜 = ⟪M.adjoint (g : F), T₀ x⟫_𝕜 := by
  calc ⟪N.adjoint (T† g) - R.adjoint (g : F), (x : E₀)⟫_𝕜
      = ⟪N.adjoint (T† g), (x : E₀)⟫_𝕜 - ⟪R.adjoint (g : F), (x : E₀)⟫_𝕜 := inner_sub_left _ _ _
    _ = ⟪T† g, N (x : E₀)⟫_𝕜 - ⟪(g : F), R (x : E₀)⟫_𝕜 := by
        rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left]
    _ = ⟪(g : F), T ⟨N (x : E₀), hN x⟩⟫_𝕜 - ⟪(g : F), R (x : E₀)⟫_𝕜 := by
        rw [adjoint_isFormalAdjoint hT g ⟨N (x : E₀), hN x⟩]
    _ = ⟪(g : F), M (T₀ x) + R (x : E₀)⟫_𝕜 - ⟪(g : F), R (x : E₀)⟫_𝕜 := by rw [hint x]
    _ = ⟪(g : F), M (T₀ x)⟫_𝕜 := by rw [inner_add_right]; abel
    _ = ⟪M.adjoint (g : F), T₀ x⟫_𝕜 :=
        (ContinuousLinearMap.adjoint_inner_left M (T₀ x) (g : F)).symm

/-- **Adjoint intertwining with bounded perturbation (domain).** If `T (N x) = M (T₀ x) + R x`
on `T₀.domain` for bounded operators `N, M, R` and densely defined `T`, then `M†` maps
`T†.domain` into `T₀†.domain`. -/
theorem mem_adjoint_domain_of_intertwine {T : E →ₗ.[𝕜] F} {T₀ : E₀ →ₗ.[𝕜] G}
    (hT : Dense (T.domain : Set E))
    {N : E₀ →L[𝕜] E} {M : G →L[𝕜] F} {R : E₀ →L[𝕜] F}
    (hN : ∀ x : T₀.domain, N (x : E₀) ∈ T.domain)
    (hint : ∀ x : T₀.domain, T ⟨N (x : E₀), hN x⟩ = M (T₀ x) + R (x : E₀))
    (g : T†.domain) :
    M.adjoint (g : F) ∈ T₀†.domain :=
  mem_adjoint_domain_of_exists (M.adjoint (g : F))
    ⟨N.adjoint (T† g) - R.adjoint (g : F), inner_intertwine_eq hT hN hint g⟩

/-- **Adjoint intertwining with bounded perturbation (action).** Under `T (N x) = M (T₀ x) + R x`
on `T₀.domain` with `T` and `T₀` densely defined, `T₀† (M† g) = N† (T† g) - R† g` for every
`g ∈ D(T†)`. -/
theorem adjoint_intertwine_apply {T : E →ₗ.[𝕜] F} {T₀ : E₀ →ₗ.[𝕜] G}
    (hT : Dense (T.domain : Set E)) (hT₀ : Dense (T₀.domain : Set E₀))
    {N : E₀ →L[𝕜] E} {M : G →L[𝕜] F} {R : E₀ →L[𝕜] F}
    (hN : ∀ x : T₀.domain, N (x : E₀) ∈ T.domain)
    (hint : ∀ x : T₀.domain, T ⟨N (x : E₀), hN x⟩ = M (T₀ x) + R (x : E₀))
    (g : T†.domain) :
    T₀† ⟨M.adjoint (g : F), mem_adjoint_domain_of_intertwine hT hN hint g⟩ =
      N.adjoint (T† g) - R.adjoint (g : F) :=
  adjoint_apply_eq hT₀ ⟨M.adjoint (g : F), mem_adjoint_domain_of_intertwine hT hN hint g⟩
    (inner_intertwine_eq hT hN hint g)

omit [CompleteSpace F] in
private theorem inner_restrict_eq {T : E →ₗ.[𝕜] F} (hT : Dense (T.domain : Set E))
    {H₁ : Submodule 𝕜 E} [CompleteSpace H₁] {H₂ : Submodule 𝕜 F}
    (hH : ∀ x : T.domain, (x : E) ∈ H₁ → T x ∈ H₂)
    {g : H₂} (hg : (g : F) ∈ T†.domain) (v : (T.restrict hH).domain) :
    ⟪H₁.orthogonalProjectionOnto (T† ⟨(g : F), hg⟩), (v : H₁)⟫_𝕜 = ⟪g, T.restrict hH v⟫_𝕜 := by
  calc ⟪H₁.orthogonalProjectionOnto (T† ⟨(g : F), hg⟩), (v : H₁)⟫_𝕜
      = ⟪H₁.starProjection (T† ⟨(g : F), hg⟩), ((v : H₁) : E)⟫_𝕜 := rfl
    _ = ⟪T† ⟨(g : F), hg⟩, ((v : H₁) : E)⟫_𝕜 := by
        rw [Submodule.inner_starProjection_left_eq_right,
          Submodule.starProjection_eq_self_iff.mpr (v : H₁).property]
    _ = ⟪(g : F), T ⟨((v : H₁) : E), (mem_restrict_domain hH).mp v.property⟩⟫_𝕜 :=
        adjoint_isFormalAdjoint hT ⟨(g : F), hg⟩ ⟨((v : H₁) : E),
            (mem_restrict_domain hH).mp v.property⟩
    _ = ⟪g, T.restrict hH v⟫_𝕜 := by rw [Submodule.coe_inner, coe_restrict_apply]

omit [CompleteSpace F] in
/-- Every vector `g ∈ H₂ ∩ D(T†)` belongs to the adjoint domain of the restricted operator
`T.restrict hH : H₁ →ₗ.[𝕜] H₂`. -/
theorem mem_adjoint_restrict_domain_of_mem_adjoint_domain {T : E →ₗ.[𝕜] F}
    (hT : Dense (T.domain : Set E))
    {H₁ : Submodule 𝕜 E} [CompleteSpace H₁] {H₂ : Submodule 𝕜 F}
    (hH : ∀ x : T.domain, (x : E) ∈ H₁ → T x ∈ H₂)
    {g : H₂} (hg : (g : F) ∈ T†.domain) :
    g ∈ (T.restrict hH)†.domain :=
  mem_adjoint_domain_of_exists g
    ⟨H₁.orthogonalProjectionOnto (T† ⟨(g : F), hg⟩), inner_restrict_eq hT hH hg⟩

omit [CompleteSpace F] in
/-- On `H₂ ∩ D(T†)`, the adjoint of the restricted operator `T.restrict hH` acts as the orthogonal
projection onto `H₁` composed with `T†`. -/
theorem adjoint_restrict_apply_of_mem_adjoint_domain {T : E →ₗ.[𝕜] F}
    (hT : Dense (T.domain : Set E))
    {H₁ : Submodule 𝕜 E} [CompleteSpace H₁] {H₂ : Submodule 𝕜 F}
    (hH : ∀ x : T.domain, (x : E) ∈ H₁ → T x ∈ H₂)
    (hTH : Dense ((T.restrict hH).domain : Set H₁))
    {g : H₂} (hg : (g : F) ∈ T†.domain) :
    (T.restrict hH)† ⟨g, mem_adjoint_restrict_domain_of_mem_adjoint_domain hT hH hg⟩ =
      H₁.orthogonalProjectionOnto (T† ⟨(g : F), hg⟩) :=
  adjoint_apply_eq hTH ⟨g, mem_adjoint_restrict_domain_of_mem_adjoint_domain hT hH hg⟩
    (inner_restrict_eq hT hH hg)

variable [NormedAddCommGroup G₁] [InnerProductSpace 𝕜 G₁] [CompleteSpace G₁]
  [NormedAddCommGroup G₂] [InnerProductSpace 𝕜 G₂] [CompleteSpace G₂]

/-- For `g ∈ D(T†) ∩ ker L₂`, the intertwining relation `T (L₁† u) = L₂† (T_G u) + R u` on a
densely defined `T_G` forces `L₁ (T† g) = R† g`. -/
theorem map_adjoint_eq_adjoint_perturbation_of_intertwine {T : E →ₗ.[𝕜] F}
    (hT : Dense (T.domain : Set E))
    {L₁ : E →L[𝕜] G₁} {L₂ : F →L[𝕜] G₂} {T_G : G₁ →ₗ.[𝕜] G₂} {R : G₁ →L[𝕜] F}
    (hTG : Dense (T_G.domain : Set G₁))
    (hN : ∀ u : T_G.domain, L₁.adjoint (u : G₁) ∈ T.domain)
    (hint : ∀ u : T_G.domain, T ⟨L₁.adjoint (u : G₁), hN u⟩ = L₂.adjoint (T_G u) + R (u : G₁))
    (g : T†.domain) (hgL₂ : L₂ (g : F) = 0) :
    L₁ (T† g) = R.adjoint (g : F) := by
  have hint_adj := adjoint_intertwine_apply hT hTG hN hint g
  simp only [ContinuousLinearMap.adjoint_adjoint] at hint_adj
  have hzero : (⟨L₂ (g : F), by
      simpa only [ContinuousLinearMap.adjoint_adjoint] using
        mem_adjoint_domain_of_intertwine hT hN hint g⟩ : T_G†.domain) = 0 :=
    Subtype.ext hgL₂
  have hlhs : T_G† ⟨L₂ (g : F), by
      simpa only [ContinuousLinearMap.adjoint_adjoint] using
        mem_adjoint_domain_of_intertwine hT hN hint g⟩ = 0 := by
    rw [hzero, map_zero]
  exact sub_eq_zero.mp (hint_adj.symm.trans hlhs)

private theorem range_adjoint_eq_orthogonal_ker {L₁ : E →L[𝕜] G₁} {α : ℝ} (hα : 0 ≤ α)
    (hL₁_bound : ∀ u : G₁, ‖u‖ ≤ α * ‖L₁.adjoint u‖) :
    LinearMap.range L₁.adjoint.toLinearMap = L₁.kerᗮ := by
  have hanti : AntilipschitzWith ⟨α, hα⟩ L₁.adjoint :=
    L₁.adjoint.antilipschitz_of_bound (K := ⟨α, hα⟩) hL₁_bound
  have hclosed : _root_.IsClosed (LinearMap.range L₁.adjoint.toLinearMap : Set E) := by
    simpa only [LinearMap.coe_range, ContinuousLinearMap.coe_coe] using
      hanti.isClosed_range L₁.adjoint.uniformContinuous
  have horth : (LinearMap.range L₁.adjoint.toLinearMap)ᗮ = L₁.ker := by
    ext x
    rw [Submodule.mem_orthogonal]
    constructor
    · intro hx
      change L₁ x = 0
      refine inner_self_eq_zero (𝕜 := 𝕜) |>.mp ?_
      rw [← ContinuousLinearMap.adjoint_inner_left]
      exact hx _ ⟨L₁ x, rfl⟩
    · intro hx y hy
      obtain ⟨u, rfl⟩ := hy
      change ⟪L₁.adjoint u, x⟫_𝕜 = 0
      rw [ContinuousLinearMap.adjoint_inner_left, show L₁ x = 0 from hx, inner_zero_right]
  rw [← horth, Submodule.orthogonal_orthogonal_eq_closure, hclosed.submodule_topologicalClosure_eq]

section KernelRestriction

variable {T : E →ₗ.[𝕜] F} (hcl : T.IsClosed) (hT : Dense (T.domain : Set E))
  {H₁ : Submodule 𝕜 E} [CompleteSpace H₁] {H₂ : Submodule 𝕜 F}
  (hH : ∀ x : T.domain, (x : E) ∈ H₁ → T x ∈ H₂)
  (hTH : Dense ((T.restrict hH).domain : Set H₁))
  {L₁ : E →L[𝕜] G₁} {L₂ : F →L[𝕜] G₂} {T_G : G₁ →ₗ.[𝕜] G₂} {R : G₁ →L[𝕜] F}
  (hH₁ : H₁ = L₁.ker) (hH₂ : H₂ ≤ L₂.ker)
  {α : ℝ} (hα : 0 ≤ α) (hL₁_bound : ∀ u : G₁, ‖u‖ ≤ α * ‖L₁.adjoint u‖)
  (hN : ∀ u : T_G.domain, L₁.adjoint (u : G₁) ∈ T.domain)
  (hint : ∀ u : T_G.domain, T ⟨L₁.adjoint (u : G₁), hN u⟩ = L₂.adjoint (T_G u) + R (u : G₁))
  (hcore : T.HasCore ((T.domain ⊓ H₁) ⊔ T_G.domain.map L₁.adjoint.toLinearMap))

include hcl hT hH hTH hH₁ hH₂ hα hL₁_bound hN hint hcore

/-- **Converse adjoint-domain inclusion for kernel-subspace restrictions.** Suppose `H₁ = L₁.ker`
and `H₂ ≤ L₂.ker` for bounded operators `L₁ : E →L[𝕜] G₁`, `L₂ : F →L[𝕜] G₂`, with `L₁†` bounded
below (`‖u‖ ≤ α * ‖L₁† u‖`), `T` intertwining `L₁†`, `L₂†` with `T_G` up to a bounded operator `R`,
and `(T.domain ⊓ H₁) ⊔ L₁†(D(T_G))` a core of `T`. Then every `g ∈ D((T.restrict hH)†)` lies in
`D(T†)`. -/
theorem coe_mem_adjoint_domain_of_mem_adjoint_restrict_domain (g : (T.restrict hH)†.domain) :
    ((g : H₂) : F) ∈ T†.domain := by
  let D₀ : Submodule 𝕜 E := (T.domain ⊓ H₁) ⊔ T_G.domain.map L₁.adjoint.toLinearMap
  rw [← hcore.adjoint_domRestrict hcl hT, mem_adjoint_domain_iff]
  let C' : ℝ := ‖(T.restrict hH)† g‖ + ‖((g : H₂) : F)‖ * ‖R‖ * α
  refine (((innerₛₗ 𝕜 ((g : H₂) : F)).comp (T.domRestrict D₀).toFun).mkContinuous C' fun v ↦ ?_)
    |>.continuous
  have hvD₀ : (v : E) ∈ D₀ := (Submodule.mem_inf.mp v.property).1
  have hvT : (v : E) ∈ T.domain := (Submodule.mem_inf.mp v.property).2
  obtain ⟨w, hw, z, hz, hwz⟩ := Submodule.mem_sup.mp hvD₀
  obtain ⟨hwT, hwH₁⟩ := Submodule.mem_inf.mp hw
  obtain ⟨u, hu, rfl⟩ := Submodule.mem_map.mp hz
  change w + L₁.adjoint u = (v : E) at hwz
  have hTval : (T.domRestrict D₀) v = T ⟨w, hwT⟩ + T ⟨L₁.adjoint u, hN ⟨u, hu⟩⟩ := by
    rw [domRestrict_apply (x := v) (y := ⟨(v : E), hvT⟩) rfl, ← map_add]
    exact congrArg T (Subtype.ext hwz.symm)
  have hinner_w : ⟪((g : H₂) : F), T ⟨w, hwT⟩⟫_𝕜 =
      ⟪(T.restrict hH)† g, (⟨w, hwH₁⟩ : H₁)⟫_𝕜 := by
    have h := (adjoint_isFormalAdjoint hTH g ⟨⟨w, hwH₁⟩, (mem_restrict_domain hH).mpr hwT⟩).symm
    rwa [Submodule.coe_inner, coe_restrict_apply] at h
  have hinner_L₂ : ⟪((g : H₂) : F), L₂.adjoint (T_G ⟨u, hu⟩)⟫_𝕜 = 0 := by
    rw [ContinuousLinearMap.adjoint_inner_right, show L₂ ((g : H₂) : F) =
        0 from hH₂ (g : H₂).property,
      inner_zero_left]
  have hinner_split : ((innerₛₗ 𝕜 ((g : H₂) : F)).comp (T.domRestrict D₀).toFun) v =
      ⟪(T.restrict hH)† g, (⟨w, hwH₁⟩ : H₁)⟫_𝕜 + ⟪((g : H₂) : F), R u⟫_𝕜 := by
    simp only [LinearMap.comp_apply, LinearPMap.toFun_eq_coe, innerₛₗ_apply_apply]
    rw [hTval, inner_add_right, hinner_w, hint ⟨u, hu⟩, inner_add_right, hinner_L₂, zero_add]
  have horth : ⟪w, L₁.adjoint u⟫_𝕜 = 0 := by
    have hL₁w : L₁ w = 0 := by rw [hH₁] at hwH₁; exact hwH₁
    rw [ContinuousLinearMap.adjoint_inner_right, hL₁w, inner_zero_left]
  have hpyth : ‖(v : E)‖ ^ 2 = ‖w‖ ^ 2 + ‖L₁.adjoint u‖ ^ 2 := by
    rw [← hwz, @norm_add_sq 𝕜, horth, _root_.map_zero, mul_zero, add_zero]
  have hw_le : ‖w‖ ≤ ‖(v : E)‖ :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (hpyth ▸ le_add_of_nonneg_right (sq_nonneg _))
  have hL₁u_le : ‖L₁.adjoint u‖ ≤ ‖(v : E)‖ :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (hpyth ▸ le_add_of_nonneg_left (sq_nonneg _))
  have hterm1 : ‖⟪(T.restrict hH)† g, (⟨w, hwH₁⟩ : H₁)⟫_𝕜‖ ≤ ‖(T.restrict hH)† g‖ * ‖(v : E)‖ :=
    (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hw_le (norm_nonneg _))
  have hterm2 : ‖⟪((g : H₂) : F), R u⟫_𝕜‖ ≤ (‖((g : H₂) : F)‖ * ‖R‖ * α) * ‖(v : E)‖ := by
    calc ‖⟪((g : H₂) : F), R u⟫_𝕜‖
        ≤ ‖((g : H₂) : F)‖ * ‖R u‖ := norm_inner_le_norm _ _
      _ ≤ ‖((g : H₂) : F)‖ * (‖R‖ * ‖u‖) :=
          mul_le_mul_of_nonneg_left (R.le_opNorm u) (norm_nonneg _)
      _ ≤ ‖((g : H₂) : F)‖ * (‖R‖ * (α * ‖L₁.adjoint u‖)) := by gcongr; exact hL₁_bound u
      _ ≤ ‖((g : H₂) : F)‖ * (‖R‖ * (α * ‖(v : E)‖)) := by gcongr
      _ = (‖((g : H₂) : F)‖ * ‖R‖ * α) * ‖(v : E)‖ := by ring
  rw [hinner_split]
  calc ‖⟪(T.restrict hH)† g, (⟨w, hwH₁⟩ : H₁)⟫_𝕜 + ⟪((g : H₂) : F), R u⟫_𝕜‖
      ≤ ‖⟪(T.restrict hH)† g, (⟨w, hwH₁⟩ : H₁)⟫_𝕜‖ + ‖⟪((g : H₂) : F), R u⟫_𝕜‖ :=
        norm_add_le _ _
    _ ≤ ‖(T.restrict hH)† g‖ * ‖(v : E)‖ + (‖((g : H₂) : F)‖ * ‖R‖ * α) * ‖(v : E)‖ :=
        add_le_add hterm1 hterm2
    _ = C' * ‖v‖ := by simp only [C', add_mul]; rfl

/-- **Exact adjoint-domain characterization for kernel-subspace restrictions:**
`g ∈ D((T.restrict hH)†)` if and only if `(g : F) ∈ D(T†)`. -/
theorem mem_adjoint_restrict_domain_iff (g : H₂) :
    g ∈ (T.restrict hH)†.domain ↔ (g : F) ∈ T†.domain :=
  ⟨fun hg ↦ coe_mem_adjoint_domain_of_mem_adjoint_restrict_domain hcl hT hH hTH hH₁ hH₂ hα
      hL₁_bound hN hint hcore ⟨g, hg⟩,
    mem_adjoint_restrict_domain_of_mem_adjoint_domain hT hH⟩

/-- **Orthogonal-projection formula for the restricted adjoint:** for every
`g ∈ D((T.restrict hH)†)`, `(T.restrict hH)† g = H₁.orthogonalProjectionOnto (T† g)`. -/
theorem adjoint_restrict_apply (g : (T.restrict hH)†.domain) :
    (T.restrict hH)† g = H₁.orthogonalProjectionOnto (T† ⟨((g : H₂) : F),
      coe_mem_adjoint_domain_of_mem_adjoint_restrict_domain hcl hT hH hTH hH₁ hH₂ hα
        hL₁_bound hN hint hcore g⟩) :=
  adjoint_restrict_apply_of_mem_adjoint_domain hT hH hTH _

/-- When the intertwining perturbation vanishes (`R = 0`, or more generally `R† g = 0`), the
restricted adjoint coincides identically with `T†`: `((T.restrict hH)† g : E) = T† g`. -/
theorem coe_adjoint_restrict_eq_adjoint_of_perturbation_zero
    (hTG : Dense (T_G.domain : Set G₁))
    (g : (T.restrict hH)†.domain) (hRg : R.adjoint ((g : H₂) : F) = 0) :
    (((T.restrict hH)† g : H₁) : E) = T† ⟨((g : H₂) : F),
      coe_mem_adjoint_domain_of_mem_adjoint_restrict_domain hcl hT hH hTH hH₁ hH₂ hα
        hL₁_bound hN hint hcore g⟩ := by
  have hgT := coe_mem_adjoint_domain_of_mem_adjoint_restrict_domain hcl hT hH hTH hH₁ hH₂ hα
    hL₁_bound hN hint hcore g
  have hL₁_zero : L₁ (T† ⟨((g : H₂) : F), hgT⟩) = 0 := by
    rw [map_adjoint_eq_adjoint_perturbation_of_intertwine hT hTG hN hint ⟨((g : H₂) : F), hgT⟩
      (hH₂ (g : H₂).property), hRg]
  have hmemH₁ : T† ⟨((g : H₂) : F), hgT⟩ ∈ H₁ :=
    hH₁.symm ▸ (show T† ⟨((g : H₂) : F), hgT⟩ ∈ L₁.ker from hL₁_zero)
  rw [adjoint_restrict_apply hcl hT hH hTH hH₁ hH₂ hα hL₁_bound hN hint hcore g]
  exact Submodule.starProjection_eq_self_iff.mpr hmemH₁

/-- **Quantitative norm comparison between `T†` and `(T.restrict hH)†`.** Under the kernel-subspace
intertwining hypotheses, `‖T† g‖ ≤ ‖(T.restrict hH)† g‖ + α * ‖R‖ * ‖g‖` for every
`g ∈ D((T.restrict hH)†)`. -/
theorem norm_adjoint_le_norm_adjoint_restrict_add (hTG : Dense (T_G.domain : Set G₁))
    (g : (T.restrict hH)†.domain) :
    ‖T† ⟨((g : H₂) : F),
      coe_mem_adjoint_domain_of_mem_adjoint_restrict_domain hcl hT hH hTH hH₁ hH₂ hα
        hL₁_bound hN hint hcore g⟩‖ ≤
      ‖(T.restrict hH)† g‖ + α * ‖R‖ * ‖(g : H₂)‖ := by
  have hgT := coe_mem_adjoint_domain_of_mem_adjoint_restrict_domain hcl hT hH hTH hH₁ hH₂ hα
    hL₁_bound hN hint hcore g
  set y : E := T† ⟨((g : H₂) : F), hgT⟩
  let z : E := y - H₁.starProjection y
  have hz_perp : z ∈ H₁ᗮ := H₁.sub_starProjection_mem_orthogonal y
  have hz_range : z ∈ LinearMap.range L₁.adjoint.toLinearMap := by
    rw [range_adjoint_eq_orthogonal_ker hα hL₁_bound, ← hH₁]
    exact hz_perp
  obtain ⟨u, hu⟩ := hz_range
  have hu' : L₁.adjoint u = z := hu
  have hL₁y : L₁ y = R.adjoint ((g : H₂) : F) :=
    map_adjoint_eq_adjoint_perturbation_of_intertwine hT hTG hN hint ⟨((g : H₂) : F), hgT⟩
      (hH₂ (g : H₂).property)
  have hz_bound : ‖z‖ ≤ α * ‖R‖ * ‖(g : H₂)‖ := by
    by_cases hz0 : ‖z‖ = 0
    · rw [hz0]; positivity
    · have hzpos : 0 < ‖z‖ := lt_of_le_of_ne (norm_nonneg z) (Ne.symm hz0)
      have hinner_eq : ⟪z, z⟫_𝕜 = ⟪R.adjoint ((g : H₂) : F), u⟫_𝕜 := by
        have hproj_z : ⟪H₁.starProjection y, z⟫_𝕜 = 0 :=
          Submodule.inner_right_of_mem_orthogonal (H₁.starProjection_apply_mem y) hz_perp
        calc ⟪z, z⟫_𝕜
            = ⟪y, z⟫_𝕜 - ⟪H₁.starProjection y, z⟫_𝕜 := inner_sub_left _ _ _
          _ = ⟪y, L₁.adjoint u⟫_𝕜 := by rw [hproj_z, sub_zero, hu']
          _ = ⟪L₁ y, u⟫_𝕜 := ContinuousLinearMap.adjoint_inner_right L₁ y u
          _ = ⟪R.adjoint ((g : H₂) : F), u⟫_𝕜 := by rw [hL₁y]
      have hgn : ‖((g : H₂) : F)‖ = ‖(g : H₂)‖ := rfl
      have hsq : ‖z‖ * ‖z‖ ≤ (α * ‖R‖ * ‖(g : H₂)‖) * ‖z‖ := by
        calc ‖z‖ * ‖z‖
            = ‖z‖ ^ 2 := (sq _).symm
          _ = ‖⟪z, z⟫_𝕜‖ := by
              rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
                abs_of_nonneg (norm_nonneg _)]
          _ = ‖⟪R.adjoint ((g : H₂) : F), u⟫_𝕜‖ := by rw [hinner_eq]
          _ ≤ ‖R.adjoint ((g : H₂) : F)‖ * ‖u‖ := norm_inner_le_norm _ _
          _ ≤ (‖R.adjoint‖ * ‖((g : H₂) : F)‖) * (α * ‖L₁.adjoint u‖) := by
              gcongr
              · exact R.adjoint.le_opNorm _
              · exact hL₁_bound u
          _ = (α * ‖R‖ * ‖(g : H₂)‖) * ‖z‖ := by
              rw [hu', ContinuousLinearMap.adjoint.norm_map, hgn]; ring
      exact le_of_mul_le_mul_right hsq hzpos
  have hy_split : y = H₁.starProjection y + z := by simp only [z]; abel
  have hproj_norm : ‖H₁.starProjection y‖ = ‖(T.restrict hH)† g‖ := by
    rw [adjoint_restrict_apply hcl hT hH hTH hH₁ hH₂ hα hL₁_bound hN hint hcore g]; rfl
  calc ‖y‖
      = ‖H₁.starProjection y + z‖ := by conv_lhs => rw [hy_split]
    _ ≤ ‖H₁.starProjection y‖ + ‖z‖ := norm_add_le _ _
    _ ≤ ‖(T.restrict hH)† g‖ + α * ‖R‖ * ‖(g : H₂)‖ := by rw [hproj_norm]; gcongr

/-- **Quantitative adjoint-bound transfer under bounded intertwining perturbation.** If `T`
satisfies `‖g‖ ≤ C * ‖T† g‖` on `V ∩ D(T†)` with `0 ≤ C`, then every `g ∈ D((T.restrict hH)†)`
lying in `V` satisfies `(1 - C * α * ‖R‖) * ‖g‖ ≤ C * ‖(T.restrict hH)† g‖`. -/
theorem adjoint_bound_restrict_of_adjoint_bound (hTG : Dense (T_G.domain : Set G₁))
    {V : Submodule 𝕜 F} {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ g : T†.domain, (g : F) ∈ V → ‖(g : F)‖ ≤ C * ‖T† g‖)
    (g : (T.restrict hH)†.domain) (hgV : ((g : H₂) : F) ∈ V) :
    (1 - C * α * ‖R‖) * ‖(g : H₂)‖ ≤ C * ‖(T.restrict hH)† g‖ := by
  have hgT := coe_mem_adjoint_domain_of_mem_adjoint_restrict_domain hcl hT hH hTH hH₁ hH₂ hα
    hL₁_bound hN hint hcore g
  have h1 : ‖(g : H₂)‖ ≤ C * ‖T† ⟨((g : H₂) : F), hgT⟩‖ :=
    hbound ⟨((g : H₂) : F), hgT⟩ hgV
  have h2 := norm_adjoint_le_norm_adjoint_restrict_add hcl hT hH hTH hH₁ hH₂ hα hL₁_bound
    hN hint hcore hTG g
  have h3 : ‖(g : H₂)‖ ≤ C * (‖(T.restrict hH)† g‖ + α * ‖R‖ * ‖(g : H₂)‖) :=
    h1.trans (mul_le_mul_of_nonneg_left h2 hC)
  linarith

end KernelRestriction

/-- **Exact adjoint-bound transfer under zero intertwining perturbation.** If `T` satisfies
`‖g‖ ≤ C * ‖T† g‖` on `V ∩ D(T†)` and `R = 0`, then `T.restrict hH` satisfies the identical
estimate `‖g‖ ≤ C * ‖(T.restrict hH)† g‖` on `(V ∩ H₂) ∩ D((T.restrict hH)†)`. -/
theorem adjoint_bound_restrict_of_adjoint_bound_of_perturbation_zero {T : E →ₗ.[𝕜] F}
    (hcl : T.IsClosed) (hT : Dense (T.domain : Set E))
    {H₁ : Submodule 𝕜 E} [CompleteSpace H₁] {H₂ : Submodule 𝕜 F}
    (hH : ∀ x : T.domain, (x : E) ∈ H₁ → T x ∈ H₂)
    (hTH : Dense ((T.restrict hH).domain : Set H₁))
    {L₁ : E →L[𝕜] G₁} {L₂ : F →L[𝕜] G₂} {T_G : G₁ →ₗ.[𝕜] G₂}
    (hTG : Dense (T_G.domain : Set G₁))
    (hH₁ : H₁ = L₁.ker) (hH₂ : H₂ ≤ L₂.ker)
    {α : ℝ} (hα : 0 ≤ α) (hL₁_bound : ∀ u : G₁, ‖u‖ ≤ α * ‖L₁.adjoint u‖)
    (hN : ∀ u : T_G.domain, L₁.adjoint (u : G₁) ∈ T.domain)
    (hint : ∀ u : T_G.domain, T ⟨L₁.adjoint (u : G₁), hN u⟩ = L₂.adjoint (T_G u))
    (hcore : T.HasCore ((T.domain ⊓ H₁) ⊔ T_G.domain.map L₁.adjoint.toLinearMap))
    {V : Submodule 𝕜 F} {C : ℝ}
    (hbound : ∀ g : T†.domain, (g : F) ∈ V → ‖(g : F)‖ ≤ C * ‖T† g‖)
    (g : (T.restrict hH)†.domain) (hgV : ((g : H₂) : F) ∈ V) :
    ‖(g : H₂)‖ ≤ C * ‖(T.restrict hH)† g‖ := by
  have hint0 : ∀ u : T_G.domain,
      T ⟨L₁.adjoint (u : G₁), hN u⟩ = L₂.adjoint (T_G u) + (0 : G₁ →L[𝕜] F) (u : G₁) := fun u ↦ by
    simp only [_root_.zero_apply, add_zero]; exact hint u
  have hgT := coe_mem_adjoint_domain_of_mem_adjoint_restrict_domain hcl hT hH hTH hH₁ hH₂ hα
    hL₁_bound hN hint0 hcore g
  have heq := coe_adjoint_restrict_eq_adjoint_of_perturbation_zero hcl hT hH hTH hH₁ hH₂ hα
    hL₁_bound hN hint0 hcore hTG g (by simp)
  calc ‖(g : H₂)‖ = ‖((g : H₂) : F)‖ := rfl
    _ ≤ C * ‖T† ⟨((g : H₂) : F), hgT⟩‖ := hbound ⟨((g : H₂) : F), hgT⟩ hgV
    _ = C * ‖(T.restrict hH)† g‖ := by rw [← heq]; rfl

end IntertwiningAndRestriction

/-! ### Nontrivial witnesses on `EuclideanSpace ℂ (Fin 2)` -/

section Witnesses

private def projCoord0 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  let L : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) :=
    { toFun := fun x ↦ WithLp.toLp 2 ![x 0, 0]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp }
  L.toContinuousLinearMap

private theorem projCoord0_apply (x : EuclideanSpace ℂ (Fin 2)) :
    projCoord0 x = WithLp.toLp 2 ![x 0, 0] := rfl

private theorem projCoord0_isSelfAdjoint : IsSelfAdjoint projCoord0 := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y
  change ⟪projCoord0 x, y⟫_ℂ = ⟪x, projCoord0 y⟫_ℂ
  simp only [PiLp.inner_apply, projCoord0_apply, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, inner_zero_left, inner_zero_right, add_zero]

private def coord0Range : Submodule ℂ (EuclideanSpace ℂ (Fin 2)) :=
  LinearMap.ker (PiLp.proj 2 (fun _ : Fin 2 ↦ ℂ) 1).toLinearMap

private theorem projCoord0_toPMap_isClosed :
    (projCoord0.toLinearMap.toPMap ⊤).IsClosed := by
  have htop : Dense ((⊤ : Submodule ℂ (EuclideanSpace ℂ (Fin 2))) :
      Set (EuclideanSpace ℂ (Fin 2))) := by
    rw [Submodule.top_coe]; exact dense_univ
  have hTadj := ContinuousLinearMap.toPMap_adjoint_eq_adjoint_toPMap_of_dense projCoord0 htop
  have hself : projCoord0.adjoint = projCoord0 :=
    (ContinuousLinearMap.star_eq_adjoint projCoord0).symm.trans projCoord0_isSelfAdjoint
  rw [hself] at hTadj
  rw [← hTadj]
  exact adjoint_isClosed htop

private theorem projCoord0_toPMap_range :
    PaperLib.LinearPMap.range (projCoord0.toLinearMap.toPMap ⊤) = coord0Range := by
  ext y
  rw [PaperLib.LinearPMap.mem_range]
  change (∃ x : (⊤ : Submodule ℂ (EuclideanSpace ℂ (Fin 2))),
      projCoord0 (x : EuclideanSpace ℂ (Fin 2)) = y) ↔ y 1 = 0
  constructor
  · rintro ⟨x, rfl⟩; simp [projCoord0_apply]
  · intro hy1
    refine ⟨⟨y, trivial⟩, ?_⟩
    ext i; fin_cases i <;> simp [projCoord0_apply, hy1]

/-- **Positive witness on `EuclideanSpace ℂ (Fin 2)`.** There exist a closed densely defined
operator `T` and a proper nontrivial closed subspace `V` (`V ≠ ⊥`, `V ≠ ⊤`) such that
`PaperLib.LinearPMap.range T = V` and the Hörmander adjoint bound `‖g‖ ≤ C * ‖T† g‖` holds on
`V ∩ D(T†)`. -/
theorem exists_range_eq_and_adjoint_bound_euclideanSpace :
    ∃ (T : EuclideanSpace ℂ (Fin 2) →ₗ.[ℂ] EuclideanSpace ℂ (Fin 2))
      (V : Submodule ℂ (EuclideanSpace ℂ (Fin 2))),
      T.IsClosed ∧ Dense (T.domain : Set (EuclideanSpace ℂ (Fin 2))) ∧
        _root_.IsClosed (V : Set (EuclideanSpace ℂ (Fin 2))) ∧
        V ≠ ⊥ ∧ V ≠ ⊤ ∧ PaperLib.LinearPMap.range T = V ∧
        ∃ C : ℝ, 0 < C ∧ ∀ g : T†.domain, (g : EuclideanSpace ℂ (Fin 2)) ∈ V →
          ‖(g : EuclideanSpace ℂ (Fin 2))‖ ≤ C * ‖T† g‖ := by
  let T : EuclideanSpace ℂ (Fin 2) →ₗ.[ℂ] EuclideanSpace ℂ (Fin 2) :=
    projCoord0.toLinearMap.toPMap ⊤
  have hcl : T.IsClosed := projCoord0_toPMap_isClosed
  have hdense : Dense (T.domain : Set (EuclideanSpace ℂ (Fin 2))) := by
    rw [LinearMap.toPMap_domain, Submodule.top_coe]; exact dense_univ
  have hVcl : _root_.IsClosed (coord0Range : Set (EuclideanSpace ℂ (Fin 2))) :=
    isClosed_singleton.preimage (PiLp.proj 2 (fun _ : Fin 2 ↦ ℂ) 1).continuous
  have hVneBot : coord0Range ≠ ⊥ := by
    intro h
    have hmem : WithLp.toLp 2 ![(1 : ℂ), 0] ∈ coord0Range := by
      change (WithLp.toLp 2 ![(1 : ℂ), 0] : EuclideanSpace ℂ (Fin 2)) 1 = 0; simp
    rw [h, Submodule.mem_bot] at hmem
    have h0 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0) hmem
    simp at h0
  have hVneTop : coord0Range ≠ ⊤ := by
    intro h
    have hmem : WithLp.toLp 2 ![(0 : ℂ), 1] ∈ coord0Range := by rw [h]; trivial
    change (WithLp.toLp 2 ![(0 : ℂ), 1] : EuclideanSpace ℂ (Fin 2)) 1 = 0 at hmem
    simp at hmem
  exact ⟨T, coord0Range, hcl, hdense, hVcl, hVneBot, hVneTop, projCoord0_toPMap_range,
    exists_adjoint_bound_of_range_eq hcl hdense hVcl projCoord0_toPMap_range⟩

/-- **Negative witness on `EuclideanSpace ℂ (Fin 2)`.** There exist a closed densely defined
operator `T` and a closed subspace `V` containing `PaperLib.LinearPMap.range T` such that
`PaperLib.LinearPMap.range T ≠ V` and no Hörmander adjoint bound `‖g‖ ≤ C * ‖T† g‖` holds on
`V ∩ D(T†)`. -/
theorem exists_range_lt_and_not_adjoint_bound_euclideanSpace :
    ∃ (T : EuclideanSpace ℂ (Fin 2) →ₗ.[ℂ] EuclideanSpace ℂ (Fin 2))
      (V : Submodule ℂ (EuclideanSpace ℂ (Fin 2))),
      T.IsClosed ∧ Dense (T.domain : Set (EuclideanSpace ℂ (Fin 2))) ∧
        _root_.IsClosed (V : Set (EuclideanSpace ℂ (Fin 2))) ∧
        PaperLib.LinearPMap.range T ≤ V ∧ PaperLib.LinearPMap.range T ≠ V ∧
        ¬ ∃ C : ℝ, 0 < C ∧ ∀ g : T†.domain, (g : EuclideanSpace ℂ (Fin 2)) ∈ V →
          ‖(g : EuclideanSpace ℂ (Fin 2))‖ ≤ C * ‖T† g‖ := by
  let T : EuclideanSpace ℂ (Fin 2) →ₗ.[ℂ] EuclideanSpace ℂ (Fin 2) :=
    projCoord0.toLinearMap.toPMap ⊤
  have hcl : T.IsClosed := projCoord0_toPMap_isClosed
  have hdense : Dense (T.domain : Set (EuclideanSpace ℂ (Fin 2))) := by
    rw [LinearMap.toPMap_domain, Submodule.top_coe]; exact dense_univ
  have hVcl : _root_.IsClosed ((⊤ : Submodule ℂ (EuclideanSpace ℂ (Fin 2))) :
      Set (EuclideanSpace ℂ (Fin 2))) := by
    rw [Submodule.top_coe]; exact isClosed_univ
  have hne : PaperLib.LinearPMap.range T ≠ ⊤ := by
    rw [projCoord0_toPMap_range]
    intro h
    have hmem : WithLp.toLp 2 ![(0 : ℂ), 1] ∈ coord0Range := by rw [h]; trivial
    change (WithLp.toLp 2 ![(0 : ℂ), 1] : EuclideanSpace ℂ (Fin 2)) 1 = 0 at hmem
    simp at hmem
  exact ⟨T, ⊤, hcl, hdense, hVcl, le_top, hne,
    mt (range_eq_iff_exists_adjoint_bound hcl hdense hVcl le_top).mpr hne⟩

end Witnesses

end LinearPMap
