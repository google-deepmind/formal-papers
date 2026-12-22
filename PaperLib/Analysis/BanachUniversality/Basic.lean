/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Topology.Connected.Pelczynski
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty
public import TauCeti.Analysis.Normed.Module.Complexification

import TauCeti.Analysis.Normed.Lp.Reflexive

/-!
# Complemented Factorization, $C_0$ Complexification, and Complementable Universality

Under standard Lean axioms, functional-analytic foundations for complementably universal Banach
spaces with respect to
the family $\mathcal{D}_0^{\mathbb{K}} = \{X^* : X \le C_0(\mathbb{N}, \mathbb{K}) \text{ closed}\}$
of duals of closed subspaces of $c_0(\mathbb{K})$ ($\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$).

We develop:
- Equivalences between factorization of the identity operator through a topological module
  (`ContinuousLinearMap.IsComplementedSubspaceIso`), existence of a topologically complemented
  subspace (`Submodule.ClosedComplemented` / `Submodule.IsTopCompl`), and closed-embedding
  projections, together with scalar restriction, dual transfer, and reflexivity inheritance.
- Separability of $X^*$ for every subspace $X \le C_0(\iota, \mathbb{K})$ on a countable discrete
  index $\iota$, via Hahn–Banach surjection from $C_0(\iota, \mathbb{K})^* \simeq_{\mathrm{li}}
  \ell^1(\iota, \mathbb{K})$.
- The exact linear isometry $\mathrm{Complexification}(C_0(\alpha, \mathbb{R}))
  \simeq_{\mathrm{li}}[\mathbb{C}] C_0(\alpha, \mathbb{C})$ under the Taylor norm, together with
  closed complexified submodules $Y_{\mathbb{C}} \le C_0(\alpha, \mathbb{C})$.
- The predicate `NormedSpace.IsComplementablyUniversalDualC0` and the complex-to-real reduction
  showing that complex complementable universality for $\mathcal{D}_0^{\mathbb{C}}$ implies real
  complementable universality for $\mathcal{D}_0^{\mathbb{R}}$ on the underlying real space.
- Base cases (under standard Lean axioms) (finite-dimensional subspaces embed complementably into
  $C_0(\mathbb{N},
  \mathbb{K})$, whereas no reflexive space—in particular $\ell^2(\mathbb{N}, \mathbb{K})$ or
  $\mathbb{K}$—contains $C_0(\mathbb{N}, \mathbb{K})^*$) and a sharpness witness exhibiting a
  non-separable Banach $\ell^1$-sum that is complementably universal for
  $\mathcal{D}_0^{\mathbb{K}}$.

## Main declarations

- `ContinuousLinearMap.IsComplementedSubspaceIso.restrictScalars`,
  `ContinuousLinearMap.IsComplementedSubspaceIso.dual`,
  `ContinuousLinearMap.IsComplementedSubspaceIso.surjective_inclusionInDoubleDual`,
  `ContinuousLinearMap.norm_le_opNorm_mul_norm_of_comp_eq_id`,
  `ContinuousLinearMap.isClosedEmbedding_of_comp_eq_id`,
  `ContinuousLinearMap.isComplementedSubspaceIso_iff_exists_closedComplemented`,
  `ContinuousLinearMap.isComplementedSubspaceIso_iff_exists_isTopCompl`,
  `ContinuousLinearMap.isComplementedSubspaceIso_iff_exists_isClosedEmbedding_proj`.
- `ZeroAtInftyContinuousMap.separableSpace_strongDual`,
  `ZeroAtInftyContinuousMap.separableSpace_strongDual_submodule`.
- `ZeroAtInftyContinuousMap.complexificationEquiv`,
  `ZeroAtInftyContinuousMap.complexifySubmodule`,
  `ZeroAtInftyContinuousMap.isClosed_complexifySubmodule`,
  `ZeroAtInftyContinuousMap.complexificationSubmoduleEquiv`.
- `NormedSpace.IsComplementablyUniversalDualC0`,
  `NormedSpace.isComplementablyUniversalDualC0_restrictScalars_of_complex`.
- `ContinuousLinearMap.isComplementedSubspaceIso_of_finiteDimensional_of_injective`,
  `ZeroAtInftyContinuousMap.isComplementedSubspaceIso_strongDual_of_finiteDimensional`,
  `NormedSpace.not_isComplementedSubspaceIso_strongDual_c0_of_reflexive`,
  `NormedSpace.not_isComplementablyUniversalDualC0_of_reflexive`,
  `NormedSpace.not_isComplementablyUniversalDualC0_lp_two`,
  `NormedSpace.not_isComplementablyUniversalDualC0_self`.
- `NormedSpace.isComplementablyUniversalDualC0_lp_one_strongDual_closedSubmodule`,
  `NormedSpace.not_separableSpace_lp_one_strongDual_closedSubmodule`,
  `NormedSpace.exists_nonseparable_banach_isComplementablyUniversalDualC0`.
-/

@[expose] public section

open Filter Function Set Topology
open scoped ENNReal ZeroAtInfty

/-! ### 1. Complemented factorization, dual transfer, and reflexivity inheritance -/

namespace ContinuousLinearMap

section ScalarRestriction

variable {𝕜 X Y : Type*} [Ring 𝕜]
  [TopologicalSpace X] [AddCommGroup X] [Module 𝕜 X]
  [TopologicalSpace Y] [AddCommGroup Y] [Module 𝕜 Y]

/-- Restricting scalars preserves complemented-subspace continuous linear embeddability. -/
theorem IsComplementedSubspaceIso.restrictScalars (𝕜₀ : Type*) [Ring 𝕜₀]
    [Module 𝕜₀ X] [Module 𝕜₀ Y]
    [LinearMap.CompatibleSMul X Y 𝕜₀ 𝕜] [LinearMap.CompatibleSMul Y X 𝕜₀ 𝕜]
    (h : IsComplementedSubspaceIso 𝕜 X Y) :
    IsComplementedSubspaceIso 𝕜₀ X Y := by
  rcases h with ⟨J, R, hRJ⟩
  refine ⟨J.restrictScalars 𝕜₀, R.restrictScalars 𝕜₀, ?_⟩
  ext x
  exact DFunLike.congr_fun hRJ x

end ScalarRestriction

section Characterization

variable {𝕜 X Y : Type*} [Ring 𝕜]
  [TopologicalSpace X] [AddCommGroup X] [Module 𝕜 X]
  [TopologicalSpace Y] [AddCommGroup Y] [Module 𝕜 Y]

/-- If `R.comp J = id`, then `J` is a topological embedding onto its closed complemented range,
hence a closed embedding whenever `Y` is a $T_1$ space with continuous subtraction. -/
theorem isClosedEmbedding_of_comp_eq_id [T1Space Y] [ContinuousSub Y]
    {J : X →L[𝕜] Y} {R : Y →L[𝕜] X} (hRJ : R.comp J = ContinuousLinearMap.id 𝕜 X) :
    Topology.IsClosedEmbedding J := by
  have hLeft : Function.LeftInverse R J := fun x ↦ DFunLike.congr_fun hRJ x
  have hClosed : IsClosed (Set.range J) := by
    have hcomp : J.range.ClosedComplemented := J.closedComplemented_range_of_leftInverse R hLeft
    simpa [LinearMap.coe_range] using hcomp.isClosed
  refine ⟨⟨Topology.IsInducing.of_comp (g := R) J.continuous R.continuous ?_,
    hLeft.injective⟩, hClosed⟩
  rw [hLeft.comp_eq_id]
  exact Topology.IsInducing.id

/-- Factorization of `id_X` through `Y` is equivalent to the existence of a topologically
complemented submodule `M ≤ Y` continuously linearly isomorphic to `X`. -/
theorem isComplementedSubspaceIso_iff_exists_closedComplemented :
    IsComplementedSubspaceIso 𝕜 X Y ↔
      ∃ (M : Submodule 𝕜 Y), M.ClosedComplemented ∧ Nonempty (X ≃L[𝕜] M) := by
  constructor
  · rintro ⟨J, R, hRJ⟩
    have hLeft : Function.LeftInverse R J := fun x ↦ DFunLike.congr_fun hRJ x
    refine ⟨J.range, J.closedComplemented_range_of_leftInverse R hLeft, ⟨?_⟩⟩
    exact ContinuousLinearEquiv.ofContinuousLinearMap
      (J.codRestrict J.range (LinearMap.mem_range_self J.toLinearMap))
      (R.comp J.range.subtypeL)
      (ContinuousLinearMap.ext fun y ↦ Subtype.ext <| by
        obtain ⟨x, hx⟩ := y.property
        change J (R y.val) = y.val
        rw [← hx]
        exact congrArg J (hLeft x))
      (ContinuousLinearMap.ext hLeft)
  · rintro ⟨M, ⟨P, hP⟩, ⟨e⟩⟩
    refine ⟨M.subtypeL.comp e.toContinuousLinearMap, e.symm.toContinuousLinearMap.comp P, ?_⟩
    ext x
    simp [hP (e x)]

/-- Factorization of `id_X` through `Y` is equivalent to the existence of a pair of topological
complements `M, N ≤ Y` with `X ≃L[𝕜] M`. -/
theorem isComplementedSubspaceIso_iff_exists_isTopCompl :
    IsComplementedSubspaceIso 𝕜 X Y ↔
      ∃ (M N : Submodule 𝕜 Y), M.IsTopCompl N ∧ Nonempty (X ≃L[𝕜] M) := by
  rw [isComplementedSubspaceIso_iff_exists_closedComplemented]
  simp only [Submodule.closedComplemented_iff_exists_isTopCompl]
  aesop

/-- On a $T_1$ topological module with continuous subtraction, factorization of `id_X` through `Y`
is equivalent to the existence of a closed continuous linear embedding `J : X →L[𝕜] Y` and a
continuous idempotent projection `P : Y →L[𝕜] Y` onto `J.range`. -/
theorem isComplementedSubspaceIso_iff_exists_isClosedEmbedding_proj [T1Space Y] [ContinuousSub Y] :
    IsComplementedSubspaceIso 𝕜 X Y ↔
      ∃ (J : X →L[𝕜] Y) (P : Y →L[𝕜] Y),
        Topology.IsClosedEmbedding J ∧ IsIdempotentElem P ∧ P.range = J.range := by
  constructor
  · rintro ⟨J, R, hRJ⟩
    have hLeft : Function.LeftInverse R J := fun x ↦ DFunLike.congr_fun hRJ x
    refine ⟨J, J.comp R, isClosedEmbedding_of_comp_eq_id hRJ, ?_, ?_⟩
    · ext y
      change J (R (J (R y))) = J (R y)
      rw [hLeft (R y)]
    · exact LinearMap.range_comp_of_range_eq_top _
        (LinearMap.range_eq_top_of_surjective _ hLeft.surjective)
  · rintro ⟨J, P, hJ, hP, hrange⟩
    have hbij : Function.Bijective
        (J.codRestrict J.range (LinearMap.mem_range_self J.toLinearMap)) :=
      ⟨fun x₁ x₂ h ↦ hJ.injective (congrArg Subtype.val h),
       fun ⟨_, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩⟩
    let eLin : X ≃ₗ[𝕜] J.range :=
      LinearEquiv.ofBijective
        (J.codRestrict J.range (LinearMap.mem_range_self J.toLinearMap)).toLinearMap hbij
    have hContInv : Continuous eLin.symm := by
      rw [hJ.isEmbedding.isInducing.continuous_iff]
      refine continuous_subtypeVal.congr fun y ↦ ?_
      exact (congrArg Subtype.val (eLin.apply_symm_apply y)).symm
    let e : X ≃L[𝕜] J.range :=
      { eLin with
        continuous_toFun :=
          (J.codRestrict J.range (LinearMap.mem_range_self J.toLinearMap)).continuous
        continuous_invFun := hContInv }
    let Q : Y →L[𝕜] J.range := P.codRestrict J.range fun y ↦ by
      rw [← hrange]
      exact LinearMap.mem_range_self P.toLinearMap y
    refine ⟨J, e.symm.toContinuousLinearMap.comp Q, ?_⟩
    ext x
    have hPfix : P (J x) = J x := by
      have hmem : J x ∈ P.range := hrange ▸ LinearMap.mem_range_self J.toLinearMap x
      rcases hmem with ⟨y, hy⟩
      rw [← hy]
      exact DFunLike.congr_fun hP y
    have hQ : Q (J x) = e x := Subtype.ext hPfix
    change e.symm (Q (J x)) = x
    rw [hQ, e.symm_apply_apply]

end Characterization

section NormedBound

variable {𝕜 X Y : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
  [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- If `R.comp J = id` for bounded linear operators between seminormed spaces, then `J` is bounded
below with `‖x‖ ≤ ‖R‖ * ‖J x‖` for every `x`. -/
theorem norm_le_opNorm_mul_norm_of_comp_eq_id {J : X →L[𝕜] Y} {R : Y →L[𝕜] X}
    (hRJ : R.comp J = ContinuousLinearMap.id 𝕜 X) (x : X) :
    ‖x‖ ≤ ‖R‖ * ‖J x‖ := by
  have hx : R (J x) = x := DFunLike.congr_fun hRJ x
  simpa [hx] using R.le_opNorm (J x)

end NormedBound

section DualTransfer

variable {𝕜 X Y : Type*} [NormedField 𝕜]
  [TopologicalSpace X] [AddCommGroup X] [Module 𝕜 X]
  [TopologicalSpace Y] [AddCommGroup Y] [Module 𝕜 Y]

/-- Dualizing a complemented-subspace embedding `X ↪ᶜ Y` via precomposition yields a complemented
embedding `StrongDual 𝕜 X ↪ᶜ StrongDual 𝕜 Y`. -/
theorem IsComplementedSubspaceIso.dual (h : IsComplementedSubspaceIso 𝕜 X Y) :
    IsComplementedSubspaceIso 𝕜 (StrongDual 𝕜 X) (StrongDual 𝕜 Y) := by
  rcases h with ⟨J, R, hRJ⟩
  refine ⟨ContinuousLinearMap.precomp 𝕜 R, ContinuousLinearMap.precomp 𝕜 J, ?_⟩
  ext f x
  simpa using congrArg f (DFunLike.congr_fun hRJ x)

end DualTransfer

section ReflexivityInheritance

variable {𝕜 X Y : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
  [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- Reflexivity passes to complemented subspaces: if `X` embeds complementably in a reflexive
seminormed space `Y`, then `X` is reflexive. -/
theorem IsComplementedSubspaceIso.surjective_inclusionInDoubleDual
    (h : IsComplementedSubspaceIso 𝕜 X Y)
    (hY : Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 Y)) :
    Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 X) := by
  rcases h with ⟨J, R, hRJ⟩
  intro Φ
  obtain ⟨y, hy⟩ := hY (Φ.comp (ContinuousLinearMap.precomp 𝕜 J))
  refine ⟨R y, ContinuousLinearMap.ext fun f ↦ ?_⟩
  have hfy : f (R y) = Φ ((f.comp R).comp J) :=
    ContinuousLinearMap.ext_iff.mp hy (f.comp R)
  have hcomp : (f.comp R).comp J = f := by
    rw [ContinuousLinearMap.comp_assoc, hRJ, ContinuousLinearMap.comp_id]
  simpa [hcomp] using hfy

end ReflexivityInheritance

end ContinuousLinearMap

/-! ### 2. Separability of duals of subspaces of $C_0(\iota, \mathbb{K})$ -/

namespace ZeroAtInftyContinuousMap

section DualSeparability

variable {𝕜 ι : Type*} [RCLike 𝕜] [TopologicalSpace ι] [DiscreteTopology ι] [Countable ι]

/-- On a countable discrete index type `ι`, the continuous dual of `C₀(ι, 𝕜)` is separable, being
isometrically isomorphic to `ℓ¹(ι, 𝕜)`. -/
theorem separableSpace_strongDual : TopologicalSpace.SeparableSpace (StrongDual 𝕜 C₀(ι, 𝕜)) := by
  have : TopologicalSpace.SeparableSpace (lp (fun _ : ι ↦ 𝕜) 1) :=
    lp.separableSpace (E := fun _ : ι ↦ 𝕜) ENNReal.one_ne_top
  exact (ZeroAtInftyContinuousMap.dualEquiv 𝕜 ι).surjective.denseRange.separableSpace
    (ZeroAtInftyContinuousMap.dualEquiv 𝕜 ι).continuous

/-- For every (not necessarily closed) subspace `X ≤ C₀(ι, 𝕜)` on a countable discrete index `ι`,
the continuous dual `StrongDual 𝕜 X` is separable, as a continuous surjective image of
`StrongDual 𝕜 C₀(ι, 𝕜)` by the Hahn–Banach extension theorem. -/
theorem separableSpace_strongDual_submodule (X : Submodule 𝕜 C₀(ι, 𝕜)) :
    TopologicalSpace.SeparableSpace (StrongDual 𝕜 X) := by
  have : TopologicalSpace.SeparableSpace (StrongDual 𝕜 C₀(ι, 𝕜)) := separableSpace_strongDual
  let res : StrongDual 𝕜 C₀(ι, 𝕜) →L[𝕜] StrongDual 𝕜 X :=
    ContinuousLinearMap.precomp 𝕜 X.subtypeL
  have hsurj : Function.Surjective res := fun f ↦ by
    obtain ⟨g, hg, -⟩ := exists_extension_norm_eq X f
    exact ⟨g, ContinuousLinearMap.ext fun x ↦ hg x⟩
  exact hsurj.denseRange.separableSpace res.continuous

end DualSeparability

/-! ### 3. Isometric complexification of $C_0(\alpha, \mathbb{R})$ and its submodules -/

section ComplexificationIsometry

variable {α : Type*} [TopologicalSpace α]

variable (α) in
/-- Under the Taylor norm on `TauCeti.Complexification C₀(α, ℝ)`, combining real and imaginary
parts pointwise defines a complex-linear isometric equivalence
`TauCeti.Complexification C₀(α, ℝ) ≃ₗᵢ[ℂ] C₀(α, ℂ)`. -/
noncomputable def complexificationEquiv :
    TauCeti.Complexification C₀(α, ℝ) ≃ₗᵢ[ℂ] C₀(α, ℂ) where
  toFun z :=
    { toFun := fun x ↦ ⟨z.re x, z.im x⟩
      continuous_toFun :=
        (Complex.equivRealProdCLM.symm.continuous.comp
          ((map_continuous z.re).prodMk (map_continuous z.im))).congr fun x ↦ by
          apply Complex.ext <;> simp
      zero_at_infty' := by
        have hprod : Tendsto (fun x ↦ (z.re x, z.im x)) (cocompact α) (𝓝 (0, 0)) := by
          rw [nhds_prod_eq]
          exact (zero_at_infty z.re).prodMk (zero_at_infty z.im)
        have hcont : Tendsto Complex.equivRealProdCLM.symm (𝓝 (0, 0)) (𝓝 0) :=
          Complex.equivRealProdCLM.symm.continuous.tendsto' (0, 0) 0 (map_zero _)
        exact (hcont.comp hprod).congr fun x ↦ by apply Complex.ext <;> simp }
  invFun f :=
    ⟨{ toFun := fun x ↦ (f x).re
       continuous_toFun := Complex.continuous_re.comp (map_continuous f)
       zero_at_infty' := (Complex.continuous_re.tendsto' 0 0 Complex.zero_re).comp
         (zero_at_infty f) },
     { toFun := fun x ↦ (f x).im
       continuous_toFun := Complex.continuous_im.comp (map_continuous f)
       zero_at_infty' := (Complex.continuous_im.tendsto' 0 0 Complex.zero_im).comp
         (zero_at_infty f) }⟩
  left_inv z := by ext x <;> rfl
  right_inv f := by ext x; rfl
  map_add' z w := by ext x; rfl
  map_smul' c z := by
    ext x
    apply Complex.ext
    · change (c • z).re x = (c * (⟨z.re x, z.im x⟩ : ℂ)).re
      simp [Complex.mul_re]
    · change (c • z).im x = (c * (⟨z.re x, z.im x⟩ : ℂ)).im
      simp [Complex.mul_im]
      ring
  norm_map' z := by
    let f : C₀(α, ℂ) :=
      { toFun := fun x ↦ ⟨z.re x, z.im x⟩
        continuous_toFun :=
          (Complex.equivRealProdCLM.symm.continuous.comp
            ((map_continuous z.re).prodMk (map_continuous z.im))).congr fun x ↦ by
            apply Complex.ext <;> simp
        zero_at_infty' := by
          have hprod : Tendsto (fun x ↦ (z.re x, z.im x)) (cocompact α) (𝓝 (0, 0)) := by
            rw [nhds_prod_eq]
            exact (zero_at_infty z.re).prodMk (zero_at_infty z.im)
          have hcont : Tendsto Complex.equivRealProdCLM.symm (𝓝 (0, 0)) (𝓝 0) :=
            Complex.equivRealProdCLM.symm.continuous.tendsto' (0, 0) 0 (map_zero _)
          exact (hcont.comp hprod).congr fun x ↦ by apply Complex.ext <;> simp }
    change ‖f‖ = ‖z‖
    apply le_antisymm
    · refine (ZeroAtInftyContinuousMap.norm_le (norm_nonneg z)).2 fun x ↦ ?_
      set c : ℂ := f x
      by_cases hc : c = 0
      · simp [hc]
      · have hpos : (0 : ℝ) < ‖c‖ := norm_pos_iff.2 hc
        let w : Circle := ⟨star c / (‖c‖ : ℂ), by
          simp [Submonoid.unitSphere, hpos.ne']⟩
        have hre : ((w : ℂ) • z).re x = ‖c‖ := by
          have hmul : (w : ℂ) * c = (‖c‖ : ℂ) := by
            change (star c / (‖c‖ : ℂ)) * c = (‖c‖ : ℂ)
            rw [div_mul_eq_mul_div, Complex.star_def, Complex.conj_mul']
            have hne : (‖c‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hpos.ne'
            field_simp [hne]
          have hcalc : ((w : ℂ) • z).re x = ((w : ℂ) * c).re := by
            simp [c, f, Complex.mul_re]
          rw [hcalc, hmul, Complex.ofReal_re]
        calc ‖c‖ = ‖((w : ℂ) • z).re x‖ := by
              rw [hre, Real.norm_of_nonneg (norm_nonneg c)]
          _ ≤ ‖((w : ℂ) • z).re‖ := ZeroAtInftyContinuousMap.norm_coe_le_norm _ x
          _ ≤ ‖z‖ := TauCeti.Complexification.norm_circle_smul_re_le w z
    · refine TauCeti.Complexification.norm_le_iff.2 fun w ↦ ?_
      refine (ZeroAtInftyContinuousMap.norm_le (norm_nonneg f)).2 fun x ↦ ?_
      have hcalc : ((w : ℂ) • z).re x = ((w : ℂ) * f x).re := by
        simp [f, Complex.mul_re]
      rw [hcalc, Real.norm_eq_abs]
      calc |((w : ℂ) * f x).re|
          ≤ ‖(w : ℂ) * f x‖ := Complex.abs_re_le_norm _
        _ = ‖(w : ℂ)‖ * ‖f x‖ := norm_mul _ _
        _ = ‖f x‖ := by simp
        _ ≤ ‖f‖ := ZeroAtInftyContinuousMap.norm_coe_le_norm _ x

theorem complexificationEquiv_def (z : TauCeti.Complexification C₀(α, ℝ)) :
    ⇑(complexificationEquiv α z) = fun x ↦ ⟨z.re x, z.im x⟩ := rfl

@[simp, grind =]
theorem complexificationEquiv_apply (z : TauCeti.Complexification C₀(α, ℝ)) (x : α) :
    complexificationEquiv α z x = ⟨z.re x, z.im x⟩ := rfl

@[simp, grind =]
theorem complexificationEquiv_symm_re_apply (f : C₀(α, ℂ)) (x : α) :
    ((complexificationEquiv α).symm f).re x = (f x).re := rfl

@[simp, grind =]
theorem complexificationEquiv_symm_im_apply (f : C₀(α, ℂ)) (x : α) :
    ((complexificationEquiv α).symm f).im x = (f x).im := rfl

/-- The complexification of a real subspace `Y ≤ C₀(α, ℝ)` inside `C₀(α, ℂ)`, consisting of those
functions whose real and imaginary parts both lie in `Y`. -/
noncomputable def complexifySubmodule (Y : Submodule ℝ C₀(α, ℝ)) : Submodule ℂ C₀(α, ℂ) where
  carrier := {f : C₀(α, ℂ) |
    ((complexificationEquiv α).symm f).re ∈ Y ∧ ((complexificationEquiv α).symm f).im ∈ Y}
  zero_mem' := by simp
  add_mem' {f g} hf hg := by
    simp only [Set.mem_ofPred_eq, map_add, TauCeti.Complexification.add_re,
      TauCeti.Complexification.add_im]
    exact ⟨Y.add_mem hf.1 hg.1, Y.add_mem hf.2 hg.2⟩
  smul_mem' c {f} hf := by
    simp only [Set.mem_ofPred_eq, map_smul, TauCeti.Complexification.smul_re,
      TauCeti.Complexification.smul_im]
    exact ⟨Y.sub_mem (Y.smul_mem c.re hf.1) (Y.smul_mem c.im hf.2),
      Y.add_mem (Y.smul_mem c.im hf.1) (Y.smul_mem c.re hf.2)⟩

theorem complexifySubmodule_def (Y : Submodule ℝ C₀(α, ℝ)) :
    (complexifySubmodule Y : Set C₀(α, ℂ)) =
      {f : C₀(α, ℂ) |
        ((complexificationEquiv α).symm f).re ∈ Y ∧
          ((complexificationEquiv α).symm f).im ∈ Y} := rfl

@[simp, grind =]
theorem mem_complexifySubmodule_iff {Y : Submodule ℝ C₀(α, ℝ)} {f : C₀(α, ℂ)} :
    f ∈ complexifySubmodule Y ↔
      ((complexificationEquiv α).symm f).re ∈ Y ∧ ((complexificationEquiv α).symm f).im ∈ Y :=
  Iff.rfl

/-- The complexification of a closed real subspace of `C₀(α, ℝ)` is a closed complex subspace of
`C₀(α, ℂ)`. -/
theorem isClosed_complexifySubmodule {Y : Submodule ℝ C₀(α, ℝ)}
    (hY : IsClosed (Y : Set C₀(α, ℝ))) :
    IsClosed (complexifySubmodule Y : Set C₀(α, ℂ)) := by
  have hre : Continuous fun f : C₀(α, ℂ) ↦ ((complexificationEquiv α).symm f).re :=
    ((TauCeti.Complexification.reCLM C₀(α, ℝ)).continuous.comp
      (complexificationEquiv α).symm.continuous).congr fun f ↦
        TauCeti.Complexification.reCLM_apply _
  have him : Continuous fun f : C₀(α, ℂ) ↦ ((complexificationEquiv α).symm f).im :=
    ((TauCeti.Complexification.imCLM C₀(α, ℝ)).continuous.comp
      (complexificationEquiv α).symm.continuous).congr fun f ↦
        TauCeti.Complexification.imCLM_apply _
  exact (hY.preimage hre).inter (hY.preimage him)

/-- The Taylor-normed complexification of a real subspace `Y ≤ C₀(α, ℝ)` is complex-linearly
isometric to `complexifySubmodule Y ≤ C₀(α, ℂ)`. -/
noncomputable def complexificationSubmoduleEquiv (Y : Submodule ℝ C₀(α, ℝ)) :
    TauCeti.Complexification Y ≃ₗᵢ[ℂ] complexifySubmodule Y where
  toFun z := ⟨complexificationEquiv α ⟨z.re.val, z.im.val⟩, by
    rw [mem_complexifySubmodule_iff, LinearIsometryEquiv.symm_apply_apply]
    exact ⟨z.re.property, z.im.property⟩⟩
  invFun f :=
    ⟨⟨((complexificationEquiv α).symm f.val).re, f.property.1⟩,
     ⟨((complexificationEquiv α).symm f.val).im, f.property.2⟩⟩
  left_inv z := by
    ext x <;> simp
  right_inv f := by
    apply Subtype.ext
    change complexificationEquiv α ((complexificationEquiv α).symm f.val) = f.val
    exact (complexificationEquiv α).apply_symm_apply f.val
  map_add' z w := by
    apply Subtype.ext
    change complexificationEquiv α (⟨z.re.val, z.im.val⟩ + ⟨w.re.val, w.im.val⟩) =
      complexificationEquiv α ⟨z.re.val, z.im.val⟩ + complexificationEquiv α ⟨w.re.val, w.im.val⟩
    exact map_add _ _ _
  map_smul' c z := by
    apply Subtype.ext
    change complexificationEquiv α (c •
        (⟨z.re.val, z.im.val⟩ : TauCeti.Complexification C₀(α, ℝ))) =
      c • complexificationEquiv α ⟨z.re.val, z.im.val⟩
    exact map_smul _ _ _
  norm_map' z := by
    change ‖complexificationEquiv α ⟨z.re.val, z.im.val⟩‖ = ‖z‖
    rw [(complexificationEquiv α).norm_map]
    simp only [TauCeti.Complexification.norm_def]
    congr 1

theorem complexificationSubmoduleEquiv_def (Y : Submodule ℝ C₀(α, ℝ))
    (z : TauCeti.Complexification Y) :
    (complexificationSubmoduleEquiv Y z : C₀(α, ℂ)) =
      complexificationEquiv α ⟨z.re.val, z.im.val⟩ := rfl

@[simp, grind =]
theorem complexificationSubmoduleEquiv_apply_coe (Y : Submodule ℝ C₀(α, ℝ))
    (z : TauCeti.Complexification Y) (x : α) :
    (complexificationSubmoduleEquiv Y z : C₀(α, ℂ)) x = ⟨z.re.val x, z.im.val x⟩ := rfl

@[simp, grind =]
theorem complexificationSubmoduleEquiv_symm_re_coe (Y : Submodule ℝ C₀(α, ℝ))
    (f : complexifySubmodule Y) (x : α) :
    (((complexificationSubmoduleEquiv Y).symm f).re : C₀(α, ℝ)) x = (f.val x).re := rfl

@[simp, grind =]
theorem complexificationSubmoduleEquiv_symm_im_coe (Y : Submodule ℝ C₀(α, ℝ))
    (f : complexifySubmodule Y) (x : α) :
    (((complexificationSubmoduleEquiv Y).symm f).im : C₀(α, ℝ)) x = (f.val x).im := rfl

end ComplexificationIsometry

end ZeroAtInftyContinuousMap

/-! ### 4. Complementable universality for $\mathcal{D}_0^{\mathbb{K}}$ and complex reduction -/

namespace NormedSpace

/-- A normed `𝕜`-space `E` is *complementably universal for $\mathcal{D}_0^{\mathbb{K}}$* if the
continuous dual `StrongDual 𝕜 X` of every closed subspace `X ≤ C₀(ℕ, 𝕜)` embeds isomorphically as
a complemented subspace of `E`. -/
def IsComplementablyUniversalDualC0 (𝕜 : Type*) (E : Type*) [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] : Prop :=
  ∀ (X : Submodule 𝕜 C₀(ℕ, 𝕜)), IsClosed (X : Set C₀(ℕ, 𝕜)) →
    ContinuousLinearMap.IsComplementedSubspaceIso 𝕜 (StrongDual 𝕜 X) E

theorem isComplementablyUniversalDualC0_def (𝕜 : Type*) (E : Type*) [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] :
    IsComplementablyUniversalDualC0 𝕜 E =
      ∀ (X : Submodule 𝕜 C₀(ℕ, 𝕜)), IsClosed (X : Set C₀(ℕ, 𝕜)) →
        ContinuousLinearMap.IsComplementedSubspaceIso 𝕜 (StrongDual 𝕜 X) E := rfl

section UniversalAPI

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

@[simp, grind =]
theorem isComplementablyUniversalDualC0_iff :
    IsComplementablyUniversalDualC0 𝕜 E ↔
      ∀ (X : Submodule 𝕜 C₀(ℕ, 𝕜)), IsClosed (X : Set C₀(ℕ, 𝕜)) →
        ContinuousLinearMap.IsComplementedSubspaceIso 𝕜 (StrongDual 𝕜 X) E := Iff.rfl

/-- Complementable universality for $\mathcal{D}_0^{\mathbb{K}}$ passes upwards along complemented
subspace embeddings. -/
theorem IsComplementablyUniversalDualC0.of_isComplementedSubspaceIso
    (hE : IsComplementablyUniversalDualC0 𝕜 E)
    (hEF : ContinuousLinearMap.IsComplementedSubspaceIso 𝕜 E F) :
    IsComplementablyUniversalDualC0 𝕜 F :=
  fun X hX ↦ (hE X hX).trans hEF

/-- Complementable universality for $\mathcal{D}_0^{\mathbb{K}}$ is invariant under continuous
linear equivalences. -/
theorem IsComplementablyUniversalDualC0.congr (e : E ≃L[𝕜] F) :
    IsComplementablyUniversalDualC0 𝕜 E ↔ IsComplementablyUniversalDualC0 𝕜 F :=
  ⟨fun h ↦ h.of_isComplementedSubspaceIso (.of_continuousLinearEquiv e),
   fun h ↦ h.of_isComplementedSubspaceIso (.of_continuousLinearEquiv e.symm)⟩

end UniversalAPI

/-- **Complex-to-real reduction lemma**: if a complex normed space `E` is complementably universal
for $\mathcal{D}_0^{\mathbb{C}}$, then its underlying real normed space is complementably universal
for $\mathcal{D}_0^{\mathbb{R}}$. -/
theorem isComplementablyUniversalDualC0_restrictScalars_of_complex
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (hE : IsComplementablyUniversalDualC0 ℂ E) :
    IsComplementablyUniversalDualC0 ℝ E := by
  intro Y hY
  let Yc : Submodule ℂ C₀(ℕ, ℂ) := ZeroAtInftyContinuousMap.complexifySubmodule Y
  have hYc : IsClosed (Yc : Set C₀(ℕ, ℂ)) :=
    ZeroAtInftyContinuousMap.isClosed_complexifySubmodule hY
  have h1 : ContinuousLinearMap.IsComplementedSubspaceIso ℝ (StrongDual ℂ Yc) E :=
    (hE Yc hYc).restrictScalars ℝ
  let eSub : TauCeti.Complexification Y ≃L[ℂ] Yc :=
    (ZeroAtInftyContinuousMap.complexificationSubmoduleEquiv Y).toContinuousLinearEquiv
  have h2 : ContinuousLinearMap.IsComplementedSubspaceIso ℝ
      (StrongDual ℂ (TauCeti.Complexification Y)) (StrongDual ℂ Yc) :=
    ((ContinuousLinearMap.IsComplementedSubspaceIso.of_continuousLinearEquiv
      eSub).dual).restrictScalars ℝ
  let eExt : StrongDual ℝ (TauCeti.Complexification Y) ≃L[ℝ]
      StrongDual ℂ (TauCeti.Complexification Y) :=
    (StrongDual.extendRCLikeₗᵢ (𝕜 := ℂ) (F := TauCeti.Complexification Y)).toContinuousLinearEquiv
  have h3 : ContinuousLinearMap.IsComplementedSubspaceIso ℝ
      (StrongDual ℝ (TauCeti.Complexification Y)) (StrongDual ℂ (TauCeti.Complexification Y)) :=
    .of_continuousLinearEquiv eExt
  have hYemb : ContinuousLinearMap.IsComplementedSubspaceIso ℝ Y (TauCeti.Complexification Y) :=
    ⟨(TauCeti.Complexification.ofRealLI Y).toContinuousLinearMap,
     TauCeti.Complexification.reCLM Y,
     TauCeti.Complexification.reCLM_comp_ofRealLI Y⟩
  exact hYemb.dual.trans (h3.trans (h2.trans h1))

end NormedSpace

/-! ### 5. Base cases (under standard Lean axioms) and non-separable sharpness witness -/

namespace ContinuousLinearMap

/-- Every finite-dimensional normed space `X` over `𝕜` (`[RCLike 𝕜]`) that admits an injective
linear map into a normed space `E` embeds complementably into `E`. -/
theorem isComplementedSubspaceIso_of_finiteDimensional_of_injective
    {𝕜 X E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [FiniteDimensional 𝕜 X]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (f : X →ₗ[𝕜] E) (hf : Function.Injective f) :
    IsComplementedSubspaceIso 𝕜 X E := by
  let J : X →L[𝕜] E := ⟨f, f.continuous_of_finiteDimensional⟩
  let b := Module.finBasis 𝕜 X
  let e : X ≃ₗ[𝕜] LinearMap.range f := LinearEquiv.ofInjective f hf
  have hψ : ∀ i, ∃ ψ : StrongDual 𝕜 E, ∀ y : LinearMap.range f,
      ψ y = b.coord i (e.symm y) := fun i ↦ by
    let φ : StrongDual 𝕜 (LinearMap.range f) :=
      ⟨(b.coord i).comp e.symm.toLinearMap,
       ((b.coord i).comp e.symm.toLinearMap).continuous_of_finiteDimensional⟩
    obtain ⟨ψ, hψ, -⟩ := exists_extension_norm_eq (LinearMap.range f) φ
    exact ⟨ψ, hψ⟩
  choose ψ hψ using hψ
  let R : E →L[𝕜] X := ∑ i, (ψ i).smulRight (b i)
  refine ⟨J, R, ?_⟩
  ext x
  have hJmem : J x ∈ LinearMap.range f := ⟨x, rfl⟩
  have he : e.symm ⟨J x, hJmem⟩ = x := by
    apply e.injective
    rw [e.apply_symm_apply]
    rfl
  calc R (J x) = ∑ i, ψ i (J x) • b i := by
        simp [R]
    _ = ∑ i, b.coord i x • b i := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [show ψ i (J x) = ψ i (⟨J x, hJmem⟩ : LinearMap.range f) from rfl, hψ i, he]
    _ = x := b.sum_repr x

end ContinuousLinearMap

namespace ZeroAtInftyContinuousMap

/-- Under standard Lean axioms, finite-dimensional base case: for every finite-dimensional
subspace `X ≤ C₀(ℕ, 𝕜)`,
the dual `StrongDual 𝕜 X` embeds complementably into `C₀(ℕ, 𝕜)`. -/
theorem isComplementedSubspaceIso_strongDual_of_finiteDimensional
    {𝕜 : Type*} [RCLike 𝕜] (X : Submodule 𝕜 C₀(ℕ, 𝕜)) [FiniteDimensional 𝕜 X] :
    ContinuousLinearMap.IsComplementedSubspaceIso 𝕜 (StrongDual 𝕜 X) C₀(ℕ, 𝕜) := by
  let b := Module.finBasis 𝕜 (StrongDual 𝕜 X)
  let f : StrongDual 𝕜 X →ₗ[𝕜] C₀(ℕ, 𝕜) :=
    b.constr 𝕜 fun i ↦ ZeroAtInftyContinuousMap.single (i : ℕ) (1 : 𝕜)
  have hf : Function.Injective f := by
    have hli : LinearIndependent 𝕜
        (fun i : Fin (Module.finrank 𝕜 (StrongDual 𝕜 X)) ↦
          ZeroAtInftyContinuousMap.single (i : ℕ) (1 : 𝕜)) :=
      (ZeroAtInftyContinuousMap.linearIndependent_single_one (R := 𝕜) (I := ℕ)).comp
        Fin.val Fin.val_injective
    have hker : LinearMap.ker f = ⊥ := by
      rw [LinearMap.ker_eq_bot']
      intro v hv
      have hsum : ∑ i, b.repr v i • ZeroAtInftyContinuousMap.single (i : ℕ) (1 : 𝕜) = 0 := by
        have hfv : f v = ∑ i, b.repr v i • ZeroAtInftyContinuousMap.single (i : ℕ) (1 : 𝕜) := by
          conv_lhs => rw [← b.sum_repr v]
          simp [f]
        exact hfv.symm.trans hv
      have hcoord := Fintype.linearIndependent_iff.mp hli (fun i ↦ b.repr v i) hsum
      rw [← b.sum_repr v]
      simp [hcoord]
    exact LinearMap.ker_eq_bot.mp hker
  exact ContinuousLinearMap.isComplementedSubspaceIso_of_finiteDimensional_of_injective f hf

end ZeroAtInftyContinuousMap

namespace NormedSpace

section ReflexiveObstruction

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- Under standard Lean axioms, reflexive obstruction: `StrongDual 𝕜 C₀(ℕ, 𝕜)` (isometric to
`ℓ¹(ℕ, 𝕜)`) does not
embed complementably into any reflexive normed space `E`. -/
theorem not_isComplementedSubspaceIso_strongDual_c0_of_reflexive
    (hE : Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 E)) :
    ¬ ContinuousLinearMap.IsComplementedSubspaceIso 𝕜 (StrongDual 𝕜 C₀(ℕ, 𝕜)) E := by
  intro h
  have hReflDual :
      Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 (StrongDual 𝕜 C₀(ℕ, 𝕜))) :=
    h.surjective_inclusionInDoubleDual hE
  let eDual : lp (fun _ : ℕ ↦ 𝕜) 1 ≃L[𝕜] StrongDual 𝕜 C₀(ℕ, 𝕜) :=
    (ZeroAtInftyContinuousMap.dualEquiv 𝕜 ℕ).toContinuousLinearEquiv
  have hReflL1 : Function.Surjective
      (NormedSpace.inclusionInDoubleDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1)) :=
    eDual.surjective_inclusionInDoubleDual_iff.2 hReflDual
  exact lp.not_surjective_inclusionInDoubleDual_one hReflL1

/-- No reflexive normed space is complementably universal for $\mathcal{D}_0^{\mathbb{K}}$. -/
theorem not_isComplementablyUniversalDualC0_of_reflexive
    (hE : Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 E)) :
    ¬ IsComplementablyUniversalDualC0 𝕜 E := by
  intro hUniv
  have hTop : ContinuousLinearMap.IsComplementedSubspaceIso 𝕜
      (StrongDual 𝕜 (⊤ : Submodule 𝕜 C₀(ℕ, 𝕜))) E :=
    hUniv ⊤ isClosed_univ
  let eTop : (⊤ : Submodule 𝕜 C₀(ℕ, 𝕜)) ≃L[𝕜] C₀(ℕ, 𝕜) :=
    ContinuousLinearEquiv.ofContinuousLinearMap
      (⊤ : Submodule 𝕜 C₀(ℕ, 𝕜)).subtypeL
      ((ContinuousLinearMap.id 𝕜 C₀(ℕ, 𝕜)).codRestrict ⊤ fun _ ↦ trivial)
      (ContinuousLinearMap.ext fun _ ↦ rfl)
      (ContinuousLinearMap.ext fun _ ↦ Subtype.ext rfl)
  have hFull : ContinuousLinearMap.IsComplementedSubspaceIso 𝕜 (StrongDual 𝕜 C₀(ℕ, 𝕜)) E :=
    ((ContinuousLinearMap.IsComplementedSubspaceIso.of_continuousLinearEquiv
      eTop.symm).dual).trans hTop
  exact not_isComplementedSubspaceIso_strongDual_c0_of_reflexive hE hFull

end ReflexiveObstruction

/-- Concrete separable infinite-dimensional negative witness: $\ell^2(\mathbb{N}, \mathbb{K})$ is
not complementably universal for $\mathcal{D}_0^{\mathbb{K}}$. -/
theorem not_isComplementablyUniversalDualC0_lp_two (𝕜 : Type*) [RCLike 𝕜] :
    ¬ IsComplementablyUniversalDualC0 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2) :=
  not_isComplementablyUniversalDualC0_of_reflexive <|
    lp.surjective_inclusionInDoubleDual (p := 2) (by norm_num) (by simp)

/-- Concrete nontrivial finite-dimensional negative witness: $\mathbb{K}$ itself is not
complementably universal for $\mathcal{D}_0^{\mathbb{K}}$. -/
theorem not_isComplementablyUniversalDualC0_self (𝕜 : Type*) [RCLike 𝕜] :
    ¬ IsComplementablyUniversalDualC0 𝕜 𝕜 :=
  not_isComplementablyUniversalDualC0_of_reflexive
    TauCeti.surjective_inclusionInDoubleDual_of_finiteDimensional

section NonseparableSharpness

/-- Sharpness of separability: the $\ell^1$-direct sum of `StrongDual 𝕜 X` over all closed
subspaces `X ≤ C₀(ℕ, 𝕜)` is a Banach space that is complementably universal for
$\mathcal{D}_0^{\mathbb{K}}$. -/
theorem isComplementablyUniversalDualC0_lp_one_strongDual_closedSubmodule (𝕜 : Type*) [RCLike 𝕜] :
    IsComplementablyUniversalDualC0 𝕜
      (lp (fun X : {X : Submodule 𝕜 C₀(ℕ, 𝕜) // IsClosed (X : Set C₀(ℕ, 𝕜))} ↦
        StrongDual 𝕜 X.val) 1) := by
  classical
  intro X hX
  let I := {X : Submodule 𝕜 C₀(ℕ, 𝕜) // IsClosed (X : Set C₀(ℕ, 𝕜))}
  let F : I → Type _ := fun Y ↦ StrongDual 𝕜 Y.val
  let i : I := ⟨X, hX⟩
  exact ⟨lp.singleContinuousLinearMap 𝕜 F 1 i, lp.evalCLM 𝕜 F 1 i,
    lp.evalCLM_comp_singleContinuousLinearMap i⟩

/-- The $\ell^1$-direct sum over all closed subspaces of $C_0(\mathbb{N}, \mathbb{K})$ is not
separable, because the $2^{\aleph_0}$ coordinate-support closed subspaces containing index $0$
produce an uncountable $1$-separated family in its unit sphere. -/
theorem not_separableSpace_lp_one_strongDual_closedSubmodule (𝕜 : Type*) [RCLike 𝕜] :
    ¬ TopologicalSpace.SeparableSpace
      (lp (fun X : {X : Submodule 𝕜 C₀(ℕ, 𝕜) // IsClosed (X : Set C₀(ℕ, 𝕜))} ↦
        StrongDual 𝕜 X.val) 1) := by
  classical
  let I := {X : Submodule 𝕜 C₀(ℕ, 𝕜) // IsClosed (X : Set C₀(ℕ, 𝕜))}
  let F : I → Type _ := fun Y ↦ StrongDual 𝕜 Y.val
  intro hSep
  -- For every `S : Set ℕ`, form the closed coordinate subspace supported in `insert 0 (succ '' S)`.
  let supp : Set ℕ → Set ℕ := fun S ↦ insert 0 (Nat.succ '' S)
  let sub : Set ℕ → Submodule 𝕜 C₀(ℕ, 𝕜) := fun S ↦
    { carrier := {f : C₀(ℕ, 𝕜) | ∀ n ∉ supp S, f n = 0}
      zero_mem' := fun _ _ ↦ rfl
      add_mem' := fun {f g} hf hg n hn ↦ by simp [hf n hn, hg n hn]
      smul_mem' := fun c {f} hf n hn ↦ by simp [hf n hn] }
  have hclosed : ∀ S : Set ℕ, IsClosed (sub S : Set C₀(ℕ, 𝕜)) := fun S ↦ by
    have hset : (sub S : Set C₀(ℕ, 𝕜)) =
        ⋂ n ∈ (supp S)ᶜ, (ZeroAtInftyContinuousMap.evalCLM 𝕜 n) ⁻¹' {0} := by
      ext f
      simp only [SetLike.mem_coe, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff,
        ZeroAtInftyContinuousMap.evalCLM_apply, Set.mem_compl_iff]
      rfl
    rw [hset]
    exact isClosed_biInter fun n _ ↦
      isClosed_singleton.preimage (ZeroAtInftyContinuousMap.evalCLM 𝕜 n).continuous
  let idx : Set ℕ → I := fun S ↦ ⟨sub S, hclosed S⟩
  have hidx_inj : Function.Injective idx := by
    intro S₁ S₂ h
    have hsub : sub S₁ = sub S₂ := congrArg Subtype.val h
    ext n
    have hmem : ∀ S : Set ℕ,
        ZeroAtInftyContinuousMap.single (n + 1) (1 : 𝕜) ∈ sub S ↔ n ∈ S := fun S ↦ by
      constructor
      · intro h1
        by_contra hn
        have hnot : n + 1 ∉ supp S := by
          rintro (h0 | ⟨m, hm, hm1⟩)
          · exact Nat.succ_ne_zero n h0
          · exact hn (Nat.succ.inj hm1 ▸ hm)
        have hzero := h1 (n + 1) hnot
        simp [ZeroAtInftyContinuousMap.single_eq_same] at hzero
      · intro hn m hm
        have hne : m ≠ n + 1 := fun hEq ↦ hm (hEq ▸ Or.inr ⟨n, hn, rfl⟩)
        exact ZeroAtInftyContinuousMap.single_eq_of_ne hne 1
    rw [← hmem S₁, hsub, hmem S₂]
  -- On each `sub S`, restriction of `evalCLM 𝕜 0` has norm `1`.
  let φ : ∀ S : Set ℕ, F (idx S) := fun S ↦
    (ZeroAtInftyContinuousMap.evalCLM 𝕜 (0 : ℕ)).comp (sub S).subtypeL
  have hφ_norm : ∀ S : Set ℕ, 1 ≤ ‖φ S‖ := fun S ↦ by
    have h0mem : ZeroAtInftyContinuousMap.single (0 : ℕ) (1 : 𝕜) ∈ sub S := fun n hn ↦ by
      have hne : n ≠ 0 := fun hEq ↦ hn (hEq ▸ Or.inl rfl)
      exact ZeroAtInftyContinuousMap.single_eq_of_ne hne 1
    let e0 : sub S := ⟨ZeroAtInftyContinuousMap.single 0 (1 : 𝕜), h0mem⟩
    have he0_norm : ‖e0‖ = 1 := by
      change ‖ZeroAtInftyContinuousMap.single (0 : ℕ) (1 : 𝕜)‖ = 1
      simp [ZeroAtInftyContinuousMap.norm_single]
    have hval : φ S e0 = 1 := by
      change ZeroAtInftyContinuousMap.evalCLM 𝕜 (0 : ℕ) ((sub S).subtypeL e0) = 1
      simp [e0]
    have hle := (φ S).le_opNorm e0
    rw [hval, he0_norm, norm_one, mul_one] at hle
    exact hle
  -- Embed `Set ℕ` as a 1-separated family in `lp F 1`.
  let v : Set ℕ → lp F 1 := fun S ↦ lp.single 1 (idx S) (φ S)
  have hsep : ∀ S₁ S₂ : Set ℕ, S₁ ≠ S₂ → (1 : ℝ) ≤ dist (v S₁) (v S₂) := fun S₁ S₂ hne ↦ by
    have hi : idx S₁ ≠ idx S₂ := fun h ↦ hne (hidx_inj h)
    rw [dist_eq_norm]
    have hcoord : (v S₁ - v S₂) (idx S₁) = φ S₁ := by
      simp [v, lp.single_apply, hi.symm]
    calc (1 : ℝ) ≤ ‖φ S₁‖ := hφ_norm S₁
      _ = ‖(v S₁ - v S₂) (idx S₁)‖ := by rw [hcoord]
      _ ≤ ‖v S₁ - v S₂‖ := lp.norm_apply_le_norm one_ne_zero (v S₁ - v S₂) (idx S₁)
  -- A separable metric space cannot contain an uncountable 1-separated family.
  obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense (lp F 1)
  have hhit : ∀ S : Set ℕ, ∃ d : D, (d : lp F 1) ∈ Metric.ball (v S) (1 / 2) := fun S ↦ by
    obtain ⟨x, hxB, hxD⟩ := hD_dense.inter_open_nonempty (Metric.ball (v S) (1 / 2))
      Metric.isOpen_ball ⟨v S, Metric.mem_ball_self (by norm_num)⟩
    exact ⟨⟨x, hxD⟩, hxB⟩
  choose g hg using hhit
  have hg_inj : Function.Injective g := by
    intro S₁ S₂ hEq
    by_contra hne
    have h1 : (1 : ℝ) ≤ dist (v S₁) (v S₂) := hsep S₁ S₂ hne
    have hx₁ : dist (g S₁ : lp F 1) (v S₁) < 1 / 2 := hg S₁
    have hx₂ : dist (g S₁ : lp F 1) (v S₂) < 1 / 2 := hEq ▸ hg S₂
    have h2 : dist (v S₁) (v S₂) < 1 := by
      calc dist (v S₁) (v S₂) ≤ dist (v S₁) (g S₁) + dist (g S₁ : lp F 1) (v S₂) :=
            dist_triangle _ _ _
        _ = dist (g S₁ : lp F 1) (v S₁) + dist (g S₁ : lp F 1) (v S₂) := by rw [dist_comm]
        _ < 1 / 2 + 1 / 2 := add_lt_add hx₁ hx₂
        _ = 1 := by norm_num
    linarith
  have : Countable D := hD_count.to_subtype
  have : Countable (Set ℕ) := hg_inj.countable
  obtain ⟨f, hf⟩ := exists_surjective_nat (Set ℕ)
  obtain ⟨n, hn⟩ := hf {k : ℕ | k ∉ f k}
  exact iff_not_self (Set.ext_iff.mp hn n)

universe u in
/-- Sharpness (under standard Lean axioms) theorem: dropping separability, there exists a complete
(Banach)
non-separable `𝕜`-space that is complementably universal for $\mathcal{D}_0^{\mathbb{K}}$. -/
theorem exists_nonseparable_banach_isComplementablyUniversalDualC0 (𝕜 : Type u) [RCLike 𝕜] :
    ∃ (E : Type u) (_ : NormedAddCommGroup E) (_ : NormedSpace 𝕜 E),
      CompleteSpace E ∧ IsComplementablyUniversalDualC0 𝕜 E ∧
        ¬ TopologicalSpace.SeparableSpace E :=
  ⟨lp (fun X : {X : Submodule 𝕜 C₀(ℕ, 𝕜) // IsClosed (X : Set C₀(ℕ, 𝕜))} ↦
      StrongDual 𝕜 X.val) 1,
   inferInstance, inferInstance, inferInstance,
   isComplementablyUniversalDualC0_lp_one_strongDual_closedSubmodule 𝕜,
   not_separableSpace_lp_one_strongDual_closedSubmodule 𝕜⟩

end NonseparableSharpness

end NormedSpace
