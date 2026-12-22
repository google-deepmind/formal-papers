module

public import PaperLib.Geometry.PseudoRiemannian.PullbackConnection

import Mathlib.Analysis.Calculus.ContDiff.Operations
import TauCeti.Geometry.Manifold.ContMDiff.FiniteDimension
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Complex
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Prod
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Splitting
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Trivialization

/-!
# Gauss–Weingarten Structure Equations of Lightlike Hypersurfaces for Dual Connections

This module develops the extrinsic and intrinsic Gauss–Weingarten calculus of a smooth lightlike
hypersurface `L : PseudoRiemannian.LightlikeHypersurface I Ibar gbar M` in a semi-Riemannian
manifold `(Mbar, gbar)` equipped with an ambient affine connection `covBar` (and, where
appropriate, a `gbar`-conjugate connection `covBarStar`) and a null transversal rigging `(ξ, N)` on
an open subset `U ⊆ M`:

- `LightlikeHypersurface.tangentialRiggingProj`: pointwise projection
  `T_{ι(x)} Mbar →L[ℝ] T_x M` splitting ambient tangent vectors along `N(x)` on `U`.
- `LightlikeHypersurface.secondFundamentalForm`: the second fundamental form
  `B_x(u, v) = gbar_{ι(x)}((ι^* ∇̄)_u (dι(Y)), dι_x(ξ_x))` along `(ξ, N)`.
- `LightlikeHypersurface.inducedCovDeriv` and `LightlikeHypersurface.gauss_formula`: the induced
  linear connection `∇` on `TM` satisfying `(ι^* ∇̄)_v (dι(Y)) = dι_x(∇_v Y) + B_x(v, Y_x) N_x`.
- `LightlikeHypersurface.weingartenOperator`, `LightlikeHypersurface.transversalConnectionOneForm`,
  and `LightlikeHypersurface.weingarten_formula`: the shape operator `A_N`, transversal connection
  `1`-form `τ`, and Weingarten formula `(ι^* ∇̄)_v N = -dι_x(A_N v) + τ_x(v) N_x`.
- `LightlikeHypersurface.screenCovDeriv`, `LightlikeHypersurface.screenSecondFundamentalForm`,
  `LightlikeHypersurface.screenWeingartenOperator`,
  `LightlikeHypersurface.screenTransversalOneForm`, `LightlikeHypersurface.screen_gauss_formula`,
  and `LightlikeHypersurface.screen_weingarten_formula`: the screen Gauss–Weingarten decompositions
  of `∇_v W` (for `W` valued in `L.screen`) and `∇_v ξ`, together with the conjugate identity
  `LightlikeHypersurface.screenTransversalOneForm_eq_transversalConnectionOneForm`.
- `LightlikeHypersurface.isTorsionFree_inducedCovDeriv`,
  `LightlikeHypersurface.secondFundamentalForm_comm`,
  `LightlikeHypersurface.mvfderiv_inducedMetric_eq`,
  `LightlikeHypersurface.secondFundamentalForm_add_conjugate_apply_radical_eq_zero`,
  `LightlikeHypersurface.secondFundamentalForm_apply_radical_eq_zero`,
  `LightlikeHypersurface.screenSecondFundamentalForm_eq_inducedMetric_weingarten`, and
  `LightlikeHypersurface.secondFundamentalForm_eq_inducedMetric_screenWeingarten`: torsion-freeness,
  symmetry, non-metricity, radical annihilation, and shape-operator pairings.
- `LightlikeHypersurface.contMDiffOn_transversalOneForm_apply`,
  `LightlikeHypersurface.contMDiffOn_screenProj`,
  `LightlikeHypersurface.contMDiffOn_transversalConnectionOneForm`,
  `LightlikeHypersurface.contMDiffOn_secondFundamentalForm_apply`, and
  `LightlikeHypersurface.contMDiffOn_inducedCovDeriv`: local `C^∞` regularity on `U`.

## References

* Burçin DOĞAN, *Parallel Radical and Screen Distributions on Lightlike Hypersurfaces of
  Indefinite Statistical Manifolds*, arXiv:2609.17931 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Bundle FiberBundle Filter Function Set TauCeti TauCeti.Manifold Topology VectorField
open scoped ContDiff Manifold Ring

namespace PseudoRiemannian.LightlikeHypersurface

/-! ### 1. Immersion tangential projection along a null rigging -/

section ImmersionProjection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {Ebar : Type*} [NormedAddCommGroup Ebar] [NormedSpace ℝ Ebar] [FiniteDimensional ℝ Ebar]
  {Hbar : Type*} [TopologicalSpace Hbar] {Ibar : ModelWithCorners ℝ Ebar Hbar}
  {Mbar : Type*} [TopologicalSpace Mbar] [ChartedSpace Hbar Mbar] [IsManifold Ibar ∞ Mbar]
  {gbar : ContMDiffNondegenerateMetric (I := Ibar) (M := Mbar)}

/-- Pointwise continuous linear projection `T_{ι(x)} Mbar →L[ℝ] T_x M` associated with a lightlike
hypersurface `L` and null transversal rigging `(ξ, N)` on `U`: on `U`, it subtracts the
`N(x)`-component `gbar(w, dι_x(ξ(x))) • N(x)` and inverts `dι_x`; outside `U`, it uses a continuous
linear left-inverse of the injective differential `dι_x`. -/
def tangentialRiggingProj (L : LightlikeHypersurface I Ibar gbar M)
    {U : Set M} {ξ : Π x : M, TangentSpace I x}
    {N : Π x : M, TangentSpace Ibar (L.immersion x)}
    (hrig : L.IsNullTransversalRigging U ξ N) (x : M) :
    TangentSpace Ibar (L.immersion x) →L[ℝ] TangentSpace I x := by
  classical
  by_cases hx : x ∈ U
  · let e : TangentSpace I x ≃ₗ[ℝ] LinearMap.range (mfderiv I Ibar L.immersion x).toLinearMap :=
      LinearEquiv.ofInjective (mfderiv I Ibar L.immersion x).toLinearMap (L.injective_mfderiv x)
    let proj : TangentSpace Ibar (L.immersion x) →ₗ[ℝ]
        LinearMap.range (mfderiv I Ibar L.immersion x).toLinearMap :=
      { toFun := fun w ↦
          ⟨w - gbar (L.immersion x) w (mfderiv I Ibar L.immersion x (ξ x)) • N x,
            L.sub_smul_transversal_mem_range_mfderiv hrig hx w⟩
        map_add' := fun w₁ w₂ ↦ by
          ext; dsimp only [Submodule.coe_add]; simp only [map_add, add_apply, add_smul]; abel
        map_smul' := fun c w ↦ by
          ext; dsimp only [Submodule.coe_smul, RingHom.id_apply]
          simp only [map_smul, smul_apply, smul_eq_mul]; rw [smul_sub, smul_smul] }
    exact LinearMap.toContinuousLinearMap (e.symm.toLinearMap.comp proj)
  · exact LinearMap.toContinuousLinearMap
      (Classical.choose
        (LinearMap.exists_leftInverse_of_injective (mfderiv I Ibar L.immersion x).toLinearMap
          (LinearMap.ker_eq_bot.mpr (L.injective_mfderiv x))))

omit [FiniteDimensional ℝ E] in
/-- `L.tangentialRiggingProj` is a left-inverse to `mfderiv I Ibar L.immersion x` at every point
`x : M`. -/
@[simp]
theorem tangentialRiggingProj_mfderiv (L : LightlikeHypersurface I Ibar gbar M)
    {U : Set M} {ξ : Π x : M, TangentSpace I x}
    {N : Π x : M, TangentSpace Ibar (L.immersion x)}
    (hrig : L.IsNullTransversalRigging U ξ N) (x : M) (u : TangentSpace I x) :
    L.tangentialRiggingProj hrig x (mfderiv I Ibar L.immersion x u) = u := by
  classical
  simp only [tangentialRiggingProj]
  split_ifs with hx
  · let e :=
      LinearEquiv.ofInjective (mfderiv I Ibar L.immersion x).toLinearMap (L.injective_mfderiv x)
    have horth :
        gbar (L.immersion x) (mfderiv I Ibar L.immersion x u)
          (mfderiv I Ibar L.immersion x (ξ x)) = 0 := by
      rw [← L.inducedMetric_apply]
      exact (L.mem_radicalSubspace_iff_right x (ξ x)).mp (hrig.radical_mem hx) u
    change e.symm ⟨mfderiv I Ibar L.immersion x u -
      gbar (L.immersion x) (mfderiv I Ibar L.immersion x u)
        (mfderiv I Ibar L.immersion x (ξ x)) • N x, _⟩ = u
    have hsub : (⟨mfderiv I Ibar L.immersion x u -
        gbar (L.immersion x) (mfderiv I Ibar L.immersion x u)
          (mfderiv I Ibar L.immersion x (ξ x)) • N x,
        L.sub_smul_transversal_mem_range_mfderiv hrig hx (mfderiv I Ibar L.immersion x u)⟩ :
        LinearMap.range (mfderiv I Ibar L.immersion x).toLinearMap) = e u := by
      ext
      simp only [horth, zero_smul, sub_zero, e, LinearEquiv.ofInjective_apply,
        ContinuousLinearMap.coe_coe]
    rw [hsub, LinearEquiv.symm_apply_apply]
  · exact DFunLike.congr_fun
      (Classical.choose_spec
        (LinearMap.exists_leftInverse_of_injective (mfderiv I Ibar L.immersion x).toLinearMap
          (LinearMap.ker_eq_bot.mpr (L.injective_mfderiv x)))) u

omit [FiniteDimensional ℝ E] in
/-- On `U`, `L.tangentialRiggingProj` annihilates the transversal rigging section `N x`. -/
@[simp]
theorem tangentialRiggingProj_transversal (L : LightlikeHypersurface I Ibar gbar M)
    {U : Set M} {ξ : Π x : M, TangentSpace I x}
    {N : Π x : M, TangentSpace Ibar (L.immersion x)}
    (hrig : L.IsNullTransversalRigging U ξ N) {x : M} (hx : x ∈ U) :
    L.tangentialRiggingProj hrig x (N x) = 0 := by
  classical
  simp only [tangentialRiggingProj]
  split_ifs
  let e :=
    LinearEquiv.ofInjective (mfderiv I Ibar L.immersion x).toLinearMap (L.injective_mfderiv x)
  change e.symm
    ⟨N x - gbar (L.immersion x) (N x) (mfderiv I Ibar L.immersion x (ξ x)) • N x, _⟩ = 0
  have hzero :
      (⟨N x - gbar (L.immersion x) (N x) (mfderiv I Ibar L.immersion x (ξ x)) • N x,
        L.sub_smul_transversal_mem_range_mfderiv hrig hx (N x)⟩ :
        LinearMap.range (mfderiv I Ibar L.immersion x).toLinearMap) = e 0 := by
    ext
    simp only [hrig.pairing_radical hx, one_smul, sub_self, map_zero, Submodule.coe_zero]
  rw [hzero, LinearEquiv.symm_apply_apply]

omit [FiniteDimensional ℝ E] in
/-- On `U`, every ambient tangent vector `w ∈ T_{ι(x)} Mbar` decomposes as
`dι_x(L.tangentialRiggingProj hrig x w) + gbar_{ι(x)}(w, dι_x(ξ(x))) • N(x)`. -/
theorem mfderiv_tangentialRiggingProj_add_transversal_eq
    (L : LightlikeHypersurface I Ibar gbar M)
    {U : Set M} {ξ : Π x : M, TangentSpace I x}
    {N : Π x : M, TangentSpace Ibar (L.immersion x)}
    (hrig : L.IsNullTransversalRigging U ξ N) {x : M} (hx : x ∈ U)
    (w : TangentSpace Ibar (L.immersion x)) :
    mfderiv I Ibar L.immersion x (L.tangentialRiggingProj hrig x w) +
      gbar (L.immersion x) w (mfderiv I Ibar L.immersion x (ξ x)) • N x = w := by
  obtain ⟨u, hu, -⟩ := L.exists_mfderiv_add_smul_transversal_eq hrig hx w
  have hproj : L.tangentialRiggingProj hrig x w = u := by
    have h := congrArg (L.tangentialRiggingProj hrig x) hu.symm
    simpa [L.tangentialRiggingProj_mfderiv, L.tangentialRiggingProj_transversal hrig hx] using h
  rw [hproj, hu]

end ImmersionProjection

/-! ### 2. Second fundamental form, induced connection, and Gauss–Weingarten formulas -/

section GaussWeingarten

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {Ebar : Type*} [NormedAddCommGroup Ebar] [NormedSpace ℝ Ebar] [FiniteDimensional ℝ Ebar]
  {Hbar : Type*} [TopologicalSpace Hbar] {Ibar : ModelWithCorners ℝ Ebar Hbar}
  {Mbar : Type*} [TopologicalSpace Mbar] [ChartedSpace Hbar Mbar] [IsManifold Ibar ∞ Mbar]
  {gbar : ContMDiffNondegenerateMetric (I := Ibar) (M := Mbar)}

/-- Coordinate-constant tangent vector field extending `v : TangentSpace I x` in the preferred
tangent-bundle trivialization at `x`. -/
def coordConstVectorField (x : M) (v : TangentSpace I x) (y : M) : TangentSpace I y :=
  (trivializationAt E (TangentSpace I) x).symmL ℝ y
    ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt ℝ x v)

omit [FiniteDimensional ℝ E] in
/-- Pointwise evaluation `coordConstVectorField x v x = v` at the basepoint `x`. -/
@[simp]
theorem coordConstVectorField_self (x : M) (v : TangentSpace I x) :
    coordConstVectorField x v x = v :=
  (trivializationAt E (TangentSpace I) x).symmL_continuousLinearMapAt (R := ℝ)
    (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) x) v

omit [FiniteDimensional ℝ E] in
/-- Smooth differentiability of `coordConstVectorField x v` at `x`. -/
theorem mdifferentiableAt_coordConstVectorField (x : M) (v : TangentSpace I x) :
    MDiffAt (T% (coordConstVectorField x v)) x := by
  let e := trivializationAt E (TangentSpace I) x
  have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) x
  refine (TangentBundle.mdifferentiableAt_trivializationAt_symm_apply x
    (e.continuousLinearMapAt ℝ x v)).congr_of_eventuallyEq ?_
  filter_upwards [e.open_baseSet.mem_nhds hx] with y hy
  ext
  · rfl
  · exact heq_of_eq (e.symmL_apply (R := ℝ) hy _)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ Ebar] in
private theorem mdifferentiableAt_mfderiv_immersion (L : LightlikeHypersurface I Ibar gbar M)
    {Y : Π y : M, TangentSpace I y} {x : M} (hY : MDiffAt (T% Y) x) :
    MDiffAt (fun y ↦ TotalSpace.mk' Ebar (L.immersion y) (mfderiv I Ibar L.immersion y (Y y))) x :=
  ((L.contMDiff_immersion.contMDiff_tangentMap (m := (1 : ℕ∞)) (by simp)).mdifferentiable
    one_ne_zero _).comp x hY

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ Ebar] [IsManifold I ∞ M] in
private theorem mdifferentiableAt_totalSpace_smul_along
    {ι : M → Mbar} {f : M → ℝ} {Z : Π y : M, TangentSpace Ibar (ι y)} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ) f x)
    (hZ : MDiffAt (fun y ↦ TotalSpace.mk' Ebar (ι y) (Z y)) x) :
    MDiffAt (fun y ↦ TotalSpace.mk' Ebar (ι y) (f y • Z y)) x := by
  let e := trivializationAt Ebar (TangentSpace Ibar) (ι x)
  have hx : ι x ∈ e.baseSet :=
    FiberBundle.mem_baseSet_trivializationAt Ebar (TangentSpace Ibar) (ι x)
  have hι : MDifferentiableAt I Ibar ι x :=
    ((contMDiff_proj (TangentSpace Ibar)).mdifferentiableAt one_ne_zero).comp x hZ
  have he_md : MDifferentiableAt (Ibar.prod 𝓘(ℝ, Ebar)) (Ibar.prod 𝓘(ℝ, Ebar)) e
      (TotalSpace.mk' Ebar (ι x) (Z x)) :=
    ((e.contMDiffOn (n := 1)).mdifferentiableOn one_ne_zero).mdifferentiableAt
      (e.open_source.mem_nhds ((e.coe_mem_source).2 hx))
  have hz : MDifferentiableAt I 𝓘(ℝ, Ebar)
      (fun y ↦ e.continuousLinearMapAt ℝ (ι y) (Z y)) x := by
    refine (mdifferentiableAt_snd.comp x (he_md.comp x hZ)).congr_of_eventuallyEq ?_
    filter_upwards [hι.continuousAt.preimage_mem_nhds (e.open_baseSet.mem_nhds hx)] with y hy
    exact e.continuousLinearMapAt_apply_of_mem ℝ hy (Z y)
  have hfz : MDifferentiableAt I 𝓘(ℝ, Ebar)
      (fun y ↦ f y • e.continuousLinearMapAt ℝ (ι y) (Z y)) x := hf.smul hz
  have hsymm : MDifferentiableAt (Ibar.prod 𝓘(ℝ, Ebar)) (Ibar.prod 𝓘(ℝ, Ebar))
      e.toOpenPartialHomeomorph.symm (ι x, f x • e.continuousLinearMapAt ℝ (ι x) (Z x)) :=
    ((e.contMDiffOn_symm (n := 1)).mdifferentiableOn one_ne_zero).mdifferentiableAt
      (e.open_target.mem_nhds ⟨hx, mem_univ _⟩)
  refine (hsymm.comp x (hι.prodMk hfz)).congr_of_eventuallyEq ?_
  filter_upwards [hι.continuousAt.preimage_mem_nhds (e.open_baseSet.mem_nhds hx)] with y hy
  have hsymm_eq : e.toOpenPartialHomeomorph.symm
      (ι y, f y • e.continuousLinearMapAt ℝ (ι y) (Z y)) =
      ⟨ι y, e.symm (ι y) (f y • e.continuousLinearMapAt ℝ (ι y) (Z y))⟩ :=
    (e.mk_symm hy _).symm
  rw [Function.comp_apply, hsymm_eq,
    ← e.symmL_apply (R := ℝ) hy, map_smul,
    e.symmL_continuousLinearMapAt (R := ℝ) hy]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ Ebar] [IsManifold I ∞ M] in
private theorem mdifferentiableAt_totalSpace_add_along
    {ι : M → Mbar} {Z₁ Z₂ : Π y : M, TangentSpace Ibar (ι y)} {x : M}
    (hZ₁ : MDiffAt (fun y ↦ TotalSpace.mk' Ebar (ι y) (Z₁ y)) x)
    (hZ₂ : MDiffAt (fun y ↦ TotalSpace.mk' Ebar (ι y) (Z₂ y)) x) :
    MDiffAt (fun y ↦ TotalSpace.mk' Ebar (ι y) (Z₁ y + Z₂ y)) x := by
  let e := trivializationAt Ebar (TangentSpace Ibar) (ι x)
  have hx : ι x ∈ e.baseSet :=
    FiberBundle.mem_baseSet_trivializationAt Ebar (TangentSpace Ibar) (ι x)
  have hι : MDifferentiableAt I Ibar ι x :=
    ((contMDiff_proj (TangentSpace Ibar)).mdifferentiableAt one_ne_zero).comp x hZ₁
  have he_md : MDifferentiableAt (Ibar.prod 𝓘(ℝ, Ebar)) (Ibar.prod 𝓘(ℝ, Ebar)) e
      (TotalSpace.mk' Ebar (ι x) (Z₁ x)) :=
    ((e.contMDiffOn (n := 1)).mdifferentiableOn one_ne_zero).mdifferentiableAt
      (e.open_source.mem_nhds ((e.coe_mem_source).2 hx))
  have hz₁ : MDifferentiableAt I 𝓘(ℝ, Ebar)
      (fun y ↦ e.continuousLinearMapAt ℝ (ι y) (Z₁ y)) x := by
    refine (mdifferentiableAt_snd.comp x (he_md.comp x hZ₁)).congr_of_eventuallyEq ?_
    filter_upwards [hι.continuousAt.preimage_mem_nhds (e.open_baseSet.mem_nhds hx)] with y hy
    exact e.continuousLinearMapAt_apply_of_mem ℝ hy (Z₁ y)
  have he_md₂ : MDifferentiableAt (Ibar.prod 𝓘(ℝ, Ebar)) (Ibar.prod 𝓘(ℝ, Ebar)) e
      (TotalSpace.mk' Ebar (ι x) (Z₂ x)) :=
    ((e.contMDiffOn (n := 1)).mdifferentiableOn one_ne_zero).mdifferentiableAt
      (e.open_source.mem_nhds ((e.coe_mem_source).2 hx))
  have hz₂ : MDifferentiableAt I 𝓘(ℝ, Ebar)
      (fun y ↦ e.continuousLinearMapAt ℝ (ι y) (Z₂ y)) x := by
    refine (mdifferentiableAt_snd.comp x (he_md₂.comp x hZ₂)).congr_of_eventuallyEq ?_
    filter_upwards [hι.continuousAt.preimage_mem_nhds (e.open_baseSet.mem_nhds hx)] with y hy
    exact e.continuousLinearMapAt_apply_of_mem ℝ hy (Z₂ y)
  have hsymm : MDifferentiableAt (Ibar.prod 𝓘(ℝ, Ebar)) (Ibar.prod 𝓘(ℝ, Ebar))
      e.toOpenPartialHomeomorph.symm
      (ι x, e.continuousLinearMapAt ℝ (ι x) (Z₁ x) + e.continuousLinearMapAt ℝ (ι x) (Z₂ x)) :=
    ((e.contMDiffOn_symm (n := 1)).mdifferentiableOn one_ne_zero).mdifferentiableAt
      (e.open_target.mem_nhds ⟨hx, mem_univ _⟩)
  refine (hsymm.comp x (hι.prodMk (hz₁.add hz₂))).congr_of_eventuallyEq ?_
  filter_upwards [hι.continuousAt.preimage_mem_nhds (e.open_baseSet.mem_nhds hx)] with y hy
  have hsymm_eq : e.toOpenPartialHomeomorph.symm
      (ι y, e.continuousLinearMapAt ℝ (ι y) (Z₁ y) + e.continuousLinearMapAt ℝ (ι y) (Z₂ y)) =
      ⟨ι y, e.symm (ι y)
        (e.continuousLinearMapAt ℝ (ι y) (Z₁ y) + e.continuousLinearMapAt ℝ (ι y) (Z₂ y))⟩ :=
    (e.mk_symm hy _).symm
  simp only [Function.comp_apply, Pi.add_apply, hsymm_eq,
    ← e.symmL_apply (R := ℝ) hy, map_add,
    e.symmL_continuousLinearMapAt (R := ℝ) hy]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ Ebar] [IsManifold I ∞ M] in
private theorem mdifferentiableAt_totalSpace_neg_along
    {ι : M → Mbar} {Z : Π y : M, TangentSpace Ibar (ι y)} {x : M}
    (hZ : MDiffAt (fun y ↦ TotalSpace.mk' Ebar (ι y) (Z y)) x) :
    MDiffAt (fun y ↦ TotalSpace.mk' Ebar (ι y) (-Z y)) x := by
  have heq : (fun y ↦ TotalSpace.mk' Ebar (ι y) (-Z y)) =
      fun y ↦ TotalSpace.mk' Ebar (ι y) ((-1 : ℝ) • Z y) := by
    ext y
    · rfl
    · simp
  rw [heq]
  exact mdifferentiableAt_totalSpace_smul_along mdifferentiableAt_const hZ

/-- **Second fundamental form** `B_x : T_x M →L[ℝ] T_x M →L[ℝ] ℝ` of a lightlike hypersurface `L`
with respect to an ambient connection `covBar` and a radical section `ξ`:
`B_x(u, v) = gbar_{ι(x)}((ι^* ∇̄)_u (dι(Y)), dι_x(ξ_x))` for any differentiable extension `Y`
of `v`. -/
def secondFundamentalForm (L : LightlikeHypersurface I Ibar gbar M)
    (covBar : CovariantDerivative Ibar Ebar (fun y : Mbar ↦ TangentSpace Ibar y))
    (ξ : Π x : M, TangentSpace I x) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  LinearMap.toContinuousBilinearMap <| LinearMap.mk₂ ℝ
    (fun u v ↦ gbar (L.immersion x)
      (pullbackCovDeriv covBar L.immersion
        (fun y ↦ mfderiv I Ibar L.immersion y (coordConstVectorField x v y)) x u)
      (mfderiv I Ibar L.immersion x (ξ x)))
    (fun u₁ u₂ v ↦ by rw [pullbackCovDeriv_map_add, map_add, add_apply])
    (fun c u v ↦ by simp only [pullbackCovDeriv_map_smul, map_smul, smul_apply, smul_eq_mul])
    (fun u v₁ v₂ ↦ by
      have hsplit :
          (fun y ↦ mfderiv I Ibar L.immersion y (coordConstVectorField x (v₁ + v₂) y)) =
          fun y ↦ mfderiv I Ibar L.immersion y (coordConstVectorField x v₁ y) +
            mfderiv I Ibar L.immersion y (coordConstVectorField x v₂ y) := by
        ext y; simp only [coordConstVectorField, map_add]
      rw [hsplit, pullbackCovDeriv_add]
      · simp
      · exact L.mdifferentiableAt_mfderiv_immersion (mdifferentiableAt_coordConstVectorField x v₁)
      · exact L.mdifferentiableAt_mfderiv_immersion (mdifferentiableAt_coordConstVectorField x v₂))
    (fun c u v ↦ by
      have hsplit :
          (fun y ↦ mfderiv I Ibar L.immersion y (coordConstVectorField x (c • v) y)) =
          fun y ↦ c • mfderiv I Ibar L.immersion y (coordConstVectorField x v y) := by
        ext y; simp only [coordConstVectorField, map_smul]
      rw [hsplit, pullbackCovDeriv_const_smul]
      simp)

/-- Definitional unfolding for `L.secondFundamentalForm`. -/
theorem secondFundamentalForm_def (L : LightlikeHypersurface I Ibar gbar M)
    (covBar : CovariantDerivative Ibar Ebar (fun y : Mbar ↦ TangentSpace Ibar y))
    (ξ : Π x : M, TangentSpace I x) (x : M) (u v : TangentSpace I x) :
    L.secondFundamentalForm covBar ξ x u v =
      gbar (L.immersion x)
        (pullbackCovDeriv covBar L.immersion
          (fun y ↦ mfderiv I Ibar L.immersion y (coordConstVectorField x v y)) x u)
        (mfderiv I Ibar L.immersion x (ξ x)) := by
  rfl

/-- **Extension independence of `L.secondFundamentalForm`**: for any vector field `Y`
differentiable at `x ∈ U`,
`B_x(u, Y_x) = gbar_{ι(x)}((ι^* ∇̄)_u (dι ∘ Y), dι_x(ξ_x))`. -/
theorem secondFundamentalForm_apply_eq (L : LightlikeHypersurface I Ibar gbar M)
    (covBar : CovariantDerivative Ibar Ebar (fun y : Mbar ↦ TangentSpace Ibar y))
    {U : Set M} {ξ : Π x : M, TangentSpace I x}
    {N : Π x : M, TangentSpace Ibar (L.immersion x)}
    (hrig : L.IsNullTransversalRigging U ξ N) {x : M} (hx : x ∈ U)
    {Y : Π y : M, TangentSpace I y} (hY : MDiffAt (T% Y) x)
    (u : TangentSpace I x) :
    L.secondFundamentalForm covBar ξ x u (Y x) =
      gbar (L.immersion x)
        (pullbackCovDeriv covBar L.immersion (fun y ↦ mfderiv I Ibar L.immersion y (Y y)) x u)
        (mfderiv I Ibar L.immersion x (ξ x)) := by
  let Y₀ : Π y : M, TangentSpace I y := coordConstVectorField x (Y x)
  let W : Π y : M, TangentSpace I y := fun y ↦ Y y - Y₀ y
  have hY₀ : MDiffAt (T% Y₀) x := mdifferentiableAt_coordConstVectorField x (Y x)
  have hW : MDiffAt (T% W) x := by
    simpa [W, sub_eq_add_neg] using
      mdifferentiableAt_totalSpace_add_along hY (mdifferentiableAt_totalSpace_neg_along hY₀)
  have hWx : W x = 0 := by
    dsimp only [W, Y₀]
    rw [coordConstVectorField_self, sub_self]
  let e := trivializationAt E (TangentSpace I) x
  let b := Module.finBasis ℝ E
  have hxe : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) x
  let c : Fin (Module.finrank ℝ E) → M → ℝ := fun i y ↦ e.localFrameCoeff I b i y (W y)
  have hc_diff (i : Fin (Module.finrank ℝ E)) : MDifferentiableAt I 𝓘(ℝ) (c i) x :=
    mdifferentiableAt_localFrameCoeff b hxe hW i
  have hc_zero (i : Fin (Module.finrank ℝ E)) : c i x = 0 := by simp [c, hWx]
  have hW_exp : ∀ᶠ y in 𝓝 x, W y = ∑ i, c i y • e.localFrame (V := TangentSpace I) b i y := by
    filter_upwards [e.open_baseSet.mem_nhds hxe] with y hy
    simpa [c, extend_apply_self] using
      e.eq_sum_localFrameCoeff_smul (I := I) (b := b) (s := extend E (W y)) hy
  have hfi_md (i : Fin (Module.finrank ℝ E)) :
      MDiffAt (T% (e.localFrame (V := TangentSpace I) b i)) x :=
    ((e.contMDiffOn_localFrame_baseSet (1 : ℕ∞) b i).contMDiffAt
      (e.open_baseSet.mem_nhds hxe)).mdifferentiableAt one_ne_zero
  have hd_fi (i : Fin (Module.finrank ℝ E)) :
      MDiffAt (fun y ↦ TotalSpace.mk' Ebar (L.immersion y)
        (mfderiv I Ibar L.immersion y (e.localFrame (V := TangentSpace I) b i y))) x :=
    L.mdifferentiableAt_mfderiv_immersion (hfi_md i)
  have hterm_md (i : Fin (Module.finrank ℝ E)) :
      MDiffAt (fun y ↦ TotalSpace.mk' Ebar (L.immersion y)
        (c i y • mfderiv I Ibar L.immersion y (e.localFrame (V := TangentSpace I) b i y))) x :=
    mdifferentiableAt_totalSpace_smul_along (hc_diff i) (hd_fi i)
  have hι_md : MDifferentiableAt I Ibar L.immersion x :=
    L.contMDiff_immersion.mdifferentiable (by simp) x
  have hsum_md : ∀ s : Finset (Fin (Module.finrank ℝ E)),
      MDiffAt (fun y ↦ TotalSpace.mk' Ebar (L.immersion y)
        (∑ i ∈ s,
          c i y • mfderiv I Ibar L.immersion y (e.localFrame (V := TangentSpace I) b i y))) x := by
    intro s; induction s using Finset.induction_on with
    | empty =>
      exact ((mdifferentiable_zeroSection ℝ (TangentSpace Ibar)).mdifferentiableAt).comp x hι_md
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact mdifferentiableAt_totalSpace_add_along (hterm_md i) ih
  have hW_pd :
      pullbackCovDeriv covBar L.immersion
        (fun y ↦ mfderiv I Ibar L.immersion y (W y)) x u =
      mfderiv I Ibar L.immersion x
        (∑ i, mvfderiv I (c i) x u • e.localFrame (V := TangentSpace I) b i x) := by
    let ex := trivializationAt Ebar (TangentSpace Ibar) (L.immersion x)
    have hcoord_eq :
        (fun y ↦ ex.continuousLinearMapAt ℝ (L.immersion y)
          (mfderiv I Ibar L.immersion y (W y))) =ᶠ[𝓝 x]
        fun y ↦ ex.continuousLinearMapAt ℝ (L.immersion y)
          (∑ i, c i y •
            mfderiv I Ibar L.immersion y (e.localFrame (V := TangentSpace I) b i y)) := by
      refine hW_exp.mono fun y hy ↦ ?_
      dsimp only
      rw [hy]
      simp only [map_sum, map_smul]
    have hcongr :
        pullbackCovDeriv covBar L.immersion
          (fun y ↦ mfderiv I Ibar L.immersion y (W y)) x u =
        pullbackCovDeriv covBar L.immersion
          (fun y ↦ ∑ i,
            c i y • mfderiv I Ibar L.immersion y (e.localFrame (V := TangentSpace I) b i y))
          x u := by
      rw [pullbackCovDeriv_def, pullbackCovDeriv_def]
      dsimp only [ex] at hcoord_eq
      change ex.symmL ℝ (L.immersion x) _ = ex.symmL ℝ (L.immersion x) _
      rw [hcoord_eq.mvfderiv_eq, hWx]
      simp [hc_zero]
    have hlin (s : Finset (Fin (Module.finrank ℝ E))) :
        pullbackCovDeriv covBar L.immersion
          (fun y ↦ ∑ i ∈ s,
            c i y • mfderiv I Ibar L.immersion y (e.localFrame (V := TangentSpace I) b i y))
          x u =
        ∑ i ∈ s, pullbackCovDeriv covBar L.immersion
          (fun y ↦ c i y •
            mfderiv I Ibar L.immersion y (e.localFrame (V := TangentSpace I) b i y))
          x u := by
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | @insert i s hi ih =>
        simp only [Finset.sum_insert hi]
        rw [pullbackCovDeriv_add covBar (hterm_md i) (hsum_md s) u, ih]
    rw [hcongr, hlin Finset.univ, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [pullbackCovDeriv_smul covBar (hc_diff i) (hd_fi i) u, hc_zero i, zero_smul, add_zero,
      map_smul]
  have horth_W : gbar (L.immersion x)
      (pullbackCovDeriv covBar L.immersion (fun y ↦ mfderiv I Ibar L.immersion y (W y)) x u)
      (mfderiv I Ibar L.immersion x (ξ x)) = 0 := by
    rw [hW_pd, ← L.inducedMetric_apply]
    exact (L.mem_radicalSubspace_iff_right x (ξ x)).mp (hrig.radical_mem hx) _
  have hsplitY : (fun y ↦ mfderiv I Ibar L.immersion y (Y y)) =
      fun y ↦ mfderiv I Ibar L.immersion y (Y₀ y) + mfderiv I Ibar L.immersion y (W y) := by
    ext y
    have hYW : Y y = Y₀ y + W y := (add_sub_cancel _ _).symm
    rw [hYW, map_add]
  rw [hsplitY, pullbackCovDeriv_add covBar (L.mdifferentiableAt_mfderiv_immersion hY₀)
    (L.mdifferentiableAt_mfderiv_immersion hW) u, map_add, add_apply, horth_W, add_zero]
  rfl

/-- **Induced linear connection** `∇` on `TM` determined on `U` by projecting
`(ι^* ∇̄)_v (dι ∘ Y)` along the transversal rigging section `N`. -/
def inducedCovDeriv (L : LightlikeHypersurface I Ibar gbar M)
    (covBar : CovariantDerivative Ibar Ebar (fun y : Mbar ↦ TangentSpace Ibar y))
    {U : Set M} {ξ : Π x : M, TangentSpace I x}
    {N : Π x : M, TangentSpace Ibar (L.immersion x)}
    (hrig : L.IsNullTransversalRigging U ξ N) :
    CovariantDerivative I E (fun x : M ↦ TangentSpace I x) where
  toFun Y x :=
    (L.tangentialRiggingProj hrig x).comp
      (LinearMap.toContinuousLinearMap
        { toFun := fun v ↦
            pullbackCovDeriv covBar L.immersion (fun y ↦ mfderiv I Ibar L.immersion y (Y y)) x v
          map_add' := fun _ _ ↦ pullbackCovDeriv_map_add _ _ _ _ _ _
          map_smul' := fun _ _ ↦ pullbackCovDeriv_map_smul _ _ _ _ _ _ })
  isCovariantDerivativeOnUniv :=
    { add := fun {Y₁ Y₂ x} hY₁ hY₂ _ ↦ by
        ext v
        have hsplit : (fun y ↦ mfderiv I Ibar L.immersion y ((Y₁ + Y₂) y)) =
            fun y ↦ mfderiv I Ibar L.immersion y (Y₁ y) +
              mfderiv I Ibar L.immersion y (Y₂ y) := by
          ext y; simp only [Pi.add_apply, map_add]
        simp only [ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
          LinearMap.coe_mk, AddHom.coe_mk, add_apply, hsplit,
          pullbackCovDeriv_add covBar (L.mdifferentiableAt_mfderiv_immersion hY₁)
            (L.mdifferentiableAt_mfderiv_immersion hY₂) v,
          map_add]
      leibniz := fun {Y f x} hY hf _ ↦ by
        ext v
        have hsplit : (fun y ↦ mfderiv I Ibar L.immersion y ((f • Y) y)) =
            fun y ↦ f y • mfderiv I Ibar L.immersion y (Y y) := by
          ext y; simp only [Pi.smul_apply', map_smul]
        simp only [ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
          LinearMap.coe_mk, AddHom.coe_mk, add_apply, smul_apply,
          ContinuousLinearMap.smulRight_apply, hsplit,
          pullbackCovDeriv_smul covBar hf (L.mdifferentiableAt_mfderiv_immersion hY) v,
          map_add, map_smul, L.tangentialRiggingProj_mfderiv]
        abel }

/-- Pointwise evaluation of `L.inducedCovDeriv`. -/
@[simp, grind =]
theorem inducedCovDeriv_apply (L : LightlikeHypersurface I Ibar gbar M)
    (covBar : CovariantDerivative Ibar Ebar (fun y : Mbar ↦ TangentSpace Ibar y))
    {U : Set M} {ξ : Π x : M, TangentSpace I x}
    {N : Π x : M, TangentSpace Ibar (L.immersion x)}
    (hrig : L.IsNullTransversalRigging U ξ N)
    (Y : Π x : M, TangentSpace I x) (x : M) (v : TangentSpace I x) :
    L.inducedCovDeriv covBar hrig Y x v =
      L.tangentialRiggingProj hrig x
        (pullbackCovDeriv covBar L.immersion
          (fun y ↦ mfderiv I Ibar L.immersion y (Y y)) x v) := by
  rfl

/-- **Gauss formula for a lightlike hypersurface**: at every `x ∈ U`,
`(ι^* ∇̄)_v (dι ∘ Y) = dι_x(∇_v Y) + B_x(v, Y_x) N_x`. -/
theorem gauss_formula (L : LightlikeHypersurface I Ibar gbar M)
    (covBar : CovariantDerivative Ibar Ebar (fun y : Mbar ↦ TangentSpace Ibar y))
    {U : Set M} {ξ : Π x : M, TangentSpace I x}
    {N : Π x : M, TangentSpace Ibar (L.immersion x)}
    (hrig : L.IsNullTransversalRigging U ξ N)
    {x : M} (hx : x ∈ U)
    {Y : Π y : M, TangentSpace I y} (hY : MDiffAt (T% Y) x)
    (v : TangentSpace I x) :
    pullbackCovDeriv covBar L.immersion (fun y ↦ mfderiv I Ibar L.immersion y (Y y)) x v =
      mfderiv I Ibar L.immersion x (L.inducedCovDeriv covBar hrig Y x v) +
        L.secondFundamentalForm covBar ξ x v (Y x) • N x := by
  rw [L.inducedCovDeriv_apply, L.secondFundamentalForm_apply_eq covBar hrig hx hY v,
    L.mfderiv_tangentialRiggingProj_add_transversal_eq hrig hx]

/-- **Transversal connection `1`-form** `τ_x(v) = gbar_{ι(x)}((ι^* ∇̄)_v N, dι_x(ξ_x))` associated
with a null transversal rigging `(ξ, N)`. -/
def transversalConnectionOneForm (L : LightlikeHypersurface I Ibar gbar M)
    (covBar : CovariantDerivative Ibar Ebar (fun y : Mbar ↦ TangentSpace Ibar y))
    (ξ : Π x : M, TangentSpace I x)
    (N : Π x : M, TangentSpace Ibar (L.immersion x)) (x : M) :
    TangentSpace I x →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦
        gbar (L.immersion x)
          (pullbackCovDeriv covBar L.immersion N x v)
          (mfderiv I Ibar L.immersion x (ξ x))
      map_add' := fun _ _ ↦ by rw [pullbackCovDeriv_map_add, map_add, add_apply]
      map_smul' := fun _ _ ↦ by rw [pullbackCovDeriv_map_smul, map_smul]; rfl }

/-- Definitional unfolding for `L.transversalConnectionOneForm`. -/
theorem transversalConnectionOneForm_def (L : LightlikeHypersurface I Ibar gbar M)
    (covBar : CovariantDerivative Ibar Ebar (fun y : Mbar ↦ TangentSpace Ibar y))
    (ξ : Π x : M, TangentSpace I x)
    (N : Π x : M, TangentSpace Ibar (L.immersion x)) (x : M) (v : TangentSpace I x) :
    L.transversalConnectionOneForm covBar ξ N x v =
      gbar (L.immersion x)
        (pullbackCovDeriv covBar L.immersion N x v)
        (mfderiv I Ibar L.immersion x (ξ x)) := by
  rfl

/-- Pointwise evaluation of `L.transversalConnectionOneForm`. -/
@[simp, grind =]
theorem transversalConnectionOneForm_apply (L : LightlikeHypersurface I Ibar gbar M)
    (covBar : CovariantDerivative Ibar Ebar (fun y : Mbar ↦ TangentSpace Ibar y))
    (ξ : Π x : M, TangentSpace I x)
    (N : Π x : M, TangentSpace Ibar (L.immersion x)) (x : M) (v : TangentSpace I x) :
    L.transversalConnectionOneForm covBar ξ N x v =
      gbar (L.immersion x)
        (pullbackCovDeriv covBar L.immersion N x v)
        (mfderiv I Ibar L.immersion x (ξ x)) := by
  rfl

/-- **Weingarten (shape) operator** `A_{N, x} : T_x M →L[ℝ] T_x M` defined by
`A_{N, x}(v) = - L.tangentialRiggingProj hrig x ((ι^* ∇̄)_v N)`. -/
def weingartenOperator (L : LightlikeHypersurface I Ibar gbar M)
    (covBar : CovariantDerivative Ibar Ebar (fun y : Mbar ↦ TangentSpace Ibar y))
    {U : Set M} {ξ : Π x : M, TangentSpace I x}
    {N : Π x : M, TangentSpace Ibar (L.immersion x)}
    (hrig : L.IsNullTransversalRigging U ξ N) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x :=
  -(L.tangentialRiggingProj hrig x).comp
    (LinearMap.toContinuousLinearMap
      { toFun := fun v ↦ pullbackCovDeriv covBar L.immersion N x v
        map_add' := fun _ _ ↦ pullbackCovDeriv_map_add _ _ _ _ _ _
        map_smul' := fun _ _ ↦ pullbackCovDeriv_map_smul _ _ _ _ _ _ })

/-- Definitional unfolding for `L.weingartenOperator`. -/
theorem weingartenOperator_def (L : LightlikeHypersurface I Ibar gbar M)
    (covBar : CovariantDerivative Ibar Ebar (fun y : Mbar ↦ TangentSpace Ibar y))
    {U : Set M} {ξ : Π x : M, TangentSpace I x}
    {N : Π x : M, TangentSpace Ibar (L.immersion x)}
    (hrig : L.IsNullTransversalRigging U ξ N) (x : M) (v : TangentSpace I x) :
    L.weingartenOperator covBar hrig x v =
      -L.tangentialRiggingProj hrig x (pullbackCovDeriv covBar L.immersion N x v) := by
  rfl

/-- Pointwise evaluation of `L.weingartenOperator`. -/
@[simp, grind =]
theorem weingartenOperator_apply (L : LightlikeHypersurface I Ibar gbar M)
    (covBar : CovariantDerivative Ibar Ebar (fun y : Mbar ↦ TangentSpace Ibar y))
    {U : Set M} {ξ : Π x : M, TangentSpace I x}
    {N : Π x : M, TangentSpace Ibar (L.immersion x)}
    (hrig : L.IsNullTransversalRigging U ξ N) (x : M) (v : TangentSpace I x) :
    L.weingartenOperator covBar hrig x v =
      -L.tangentialRiggingProj hrig x (pullbackCovDeriv covBar L.immersion N x v) := by
  rfl

/-- **Weingarten formula for a lightlike hypersurface**: at every `x ∈ U`,
`(ι^* ∇̄)_v N = -dι_x(A_{N, x}(v)) + τ_x(v) N_x`. -/
theorem weingarten_formula (L : LightlikeHypersurface I Ibar gbar M)
    (covBar : CovariantDerivative Ibar Ebar (fun y : Mbar ↦ TangentSpace Ibar y))
    {U : Set M} {ξ : Π x : M, TangentSpace I x}
    {N : Π x : M, TangentSpace Ibar (L.immersion x)}
    (hrig : L.IsNullTransversalRigging U ξ N)
    {x : M} (hx : x ∈ U) (v : TangentSpace I x) :
    pullbackCovDeriv covBar L.immersion N x v =
      -mfderiv I Ibar L.immersion x (L.weingartenOperator covBar hrig x v) +
        L.transversalConnectionOneForm covBar ξ N x v • N x := by
  rw [L.weingartenOperator_apply, map_neg, neg_neg, L.transversalConnectionOneForm_apply,
    L.mfderiv_tangentialRiggingProj_add_transversal_eq hrig hx]

end GaussWeingarten

/-! ### 3. Screen Gauss–Weingarten decomposition -/

section ScreenStructure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {Ebar : Type*} [NormedAddCommGroup Ebar] [NormedSpace ℝ Ebar] [FiniteDimensional ℝ Ebar]
  {Hbar : Type*} [TopologicalSpace Hbar] {Ibar : ModelWithCorners ℝ Ebar Hbar}
  {Mbar : Type*} [TopologicalSpace Mbar] [ChartedSpace Hbar Mbar] [IsManifold Ibar ∞ Mbar]
  {gbar : ContMDiffNondegenerateMetric (I := Ibar) (M := Mbar)}

/-- **Screen connection** `∇^S_v W = P_x(∇_v W) ∈ L.screen x` projecting the induced hypersurface
covariant derivative onto `L.screen`. -/
def screenCovDeriv (L : LightlikeHypersurface I Ibar gbar M)
    (covBar : CovariantDerivative Ibar Ebar (fun y : Mbar ↦ TangentSpace Ibar y))
    {U : Set M} {ξ : Π x : M, TangentSpace I x}
    {N : Π x : M, TangentSpace Ibar (L.immersion x)}
    (hrig : L.IsNullTransversalRigging U ξ N)
    (W : Π x : M, TangentSpace I x) (x : M) (v : TangentSpace I x) :
    TangentSpace I x :=
  L.screenProj x (L.inducedCovDeriv covBar hrig W x v)

/-- Pointwise evaluation of `L.screenCovDeriv`. -/
@[simp, grind =]
theorem screenCovDeriv_apply (L : LightlikeHypersurface I Ibar gbar M)
    (covBar : CovariantDerivative Ibar Ebar (fun y : Mbar ↦ TangentSpace Ibar y))
    {U : Set M} {ξ : Π x : M, TangentSpace I x}
    {N : Π x : M, TangentSpace Ibar (L.immersion x)}
    (hrig : L.IsNullTransversalRigging U ξ N)
    (W : Π x : M, TangentSpace I x) (x : M) (v : TangentSpace I x) :
    L.screenCovDeriv covBar hrig W x v =
      L.screenProj x (L.inducedCovDeriv covBar hrig W x v) := by
  rfl

/-- **Screen second fundamental form** `C_x(v, w) = -gbar_{ι(x)}(dι_x(w), (ι^* ∇̄^*)_v N)`
associated with a dual/conjugate ambient connection `covBarStar` and transversal `N`. -/
def screenSecondFundamentalForm (L : LightlikeHypersurface I Ibar gbar M)
    (covBarStar : CovariantDerivative Ibar Ebar (fun y : Mbar ↦ TangentSpace Ibar y))
    (N : Π x : M, TangentSpace Ibar (L.immersion x)) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  LinearMap.toContinuousBilinearMap <| LinearMap.mk₂ ℝ
    (fun v w ↦
      -gbar (L.immersion x)
        (mfderiv I Ibar L.immersion x w)
        (pullbackCovDeriv covBarStar L.immersion N x v))
    (fun _ _ _ ↦ by simp only [pullbackCovDeriv_map_add, map_add]; ring)
    (fun _ _ _ ↦ by simp only [pullbackCovDeriv_map_smul, map_smul, smul_eq_mul]; ring)
    (fun _ _ _ ↦ by simp only [map_add, add_apply]; ring)
    (fun _ _ _ ↦ by simp only [map_smul, smul_apply, smul_eq_mul]; ring)

/-- Definitional unfolding for `L.screenSecondFundamentalForm`. -/
theorem screenSecondFundamentalForm_def (L : LightlikeHypersurface I Ibar gbar M)
    (covBarStar : CovariantDerivative Ibar Ebar (fun y : Mbar ↦ TangentSpace Ibar y))
    (N : Π x : M, TangentSpace Ibar (L.immersion x)) (x : M)
    (v w : TangentSpace I x) :
    L.screenSecondFundamentalForm covBarStar N x v w =
      -gbar (L.immersion x)
        (mfderiv I Ibar L.immersion x w)
        (pullbackCovDeriv covBarStar L.immersion N x v) := by
  rfl

/-- Pointwise evaluation of `L.screenSecondFundamentalForm`. -/
@[simp, grind =]
theorem screenSecondFundamentalForm_apply (L : LightlikeHypersurface I Ibar gbar M)
    (covBarStar : CovariantDerivative Ibar Ebar (fun y : Mbar ↦ TangentSpace Ibar y))
    (N : Π x : M, TangentSpace Ibar (L.immersion x)) (x : M)
    (v w : TangentSpace I x) :
    L.screenSecondFundamentalForm covBarStar N x v w =
      -gbar (L.immersion x)
        (mfderiv I Ibar L.immersion x w)
        (pullbackCovDeriv covBarStar L.immersion N x v) := by
  rfl

/-- **Screen Weingarten operator** `A_{ξ, x}(v) = -P_x(∇_v ξ) ∈ L.screen x`. -/
def screenWeingartenOperator (L : LightlikeHypersurface I Ibar gbar M)
    (covBar : CovariantDerivative Ibar Ebar (fun y : Mbar ↦ TangentSpace Ibar y))
    {U : Set M} {ξ : Π x : M, TangentSpace I x}
    {N : Π x : M, TangentSpace Ibar (L.immersion x)}
    (hrig : L.IsNullTransversalRigging U ξ N) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x :=
  -(L.screenProj x).comp (L.inducedCovDeriv covBar hrig ξ x)

/-- Pointwise evaluation of `L.screenWeingartenOperator`. -/
@[simp, grind =]
theorem screenWeingartenOperator_apply (L : LightlikeHypersurface I Ibar gbar M)
    (covBar : CovariantDerivative Ibar Ebar (fun y : Mbar ↦ TangentSpace Ibar y))
    {U : Set M} {ξ : Π x : M, TangentSpace I x}
    {N : Π x : M, TangentSpace Ibar (L.immersion x)}
    (hrig : L.IsNullTransversalRigging U ξ N) (x : M) (v : TangentSpace I x) :
    L.screenWeingartenOperator covBar hrig x v =
      -L.screenProj x (L.inducedCovDeriv covBar hrig ξ x v) := by
  rfl

/-- **Screen transversal `1`-form** `v ↦ -η_x(∇_v ξ)`. -/
def screenTransversalOneForm (L : LightlikeHypersurface I Ibar gbar M)
    (covBar : CovariantDerivative Ibar Ebar (fun y : Mbar ↦ TangentSpace Ibar y))
    {U : Set M} {ξ : Π x : M, TangentSpace I x}
    {N : Π x : M, TangentSpace Ibar (L.immersion x)}
    (hrig : L.IsNullTransversalRigging U ξ N) (x : M) :
    TangentSpace I x →L[ℝ] ℝ :=
  -(L.transversalOneForm N x).comp (L.inducedCovDeriv covBar hrig ξ x)

/-- Pointwise evaluation of `L.screenTransversalOneForm`. -/
@[simp, grind =]
theorem screenTransversalOneForm_apply (L : LightlikeHypersurface I Ibar gbar M)
    (covBar : CovariantDerivative Ibar Ebar (fun y : Mbar ↦ TangentSpace Ibar y))
    {U : Set M} {ξ : Π x : M, TangentSpace I x}
    {N : Π x : M, TangentSpace Ibar (L.immersion x)}
    (hrig : L.IsNullTransversalRigging U ξ N) (x : M) (v : TangentSpace I x) :
    L.screenTransversalOneForm covBar hrig x v =
      -L.transversalOneForm N x (L.inducedCovDeriv covBar hrig ξ x v) := by
  rfl

/-- **Screen Weingarten formula**: at every `x ∈ U`,
`∇_v ξ = -A_{ξ, x}(v) - (L.screenTransversalOneForm covBar hrig x v) • ξ_x`. -/
theorem screen_weingarten_formula (L : LightlikeHypersurface I Ibar gbar M)
    (covBar : CovariantDerivative Ibar Ebar (fun y : Mbar ↦ TangentSpace Ibar y))
    {U : Set M} {ξ : Π x : M, TangentSpace I x}
    {N : Π x : M, TangentSpace Ibar (L.immersion x)}
    (hrig : L.IsNullTransversalRigging U ξ N)
    {x : M} (hx : x ∈ U) (v : TangentSpace I x) :
    L.inducedCovDeriv covBar hrig ξ x v =
      -L.screenWeingartenOperator covBar hrig x v -
        L.screenTransversalOneForm covBar hrig x v • ξ x := by
  simp only [L.screenWeingartenOperator_apply, L.screenTransversalOneForm_apply,
    neg_neg, neg_smul, sub_neg_eq_add]
  exact L.eq_screenProj_add_transversalOneForm_smul hrig hx _

/-- **Transversal pairing of the screen second fundamental form**: for a `gbar`-conjugate pair
`(covBar, covBarStar)`, if `W` is valued in `L.screen` on an open set `U` and differentiable at
`x ∈ U`, then `C_x(v, W_x) = η_x(∇_v W)`. -/
theorem screenSecondFundamentalForm_apply_eq (L : LightlikeHypersurface I Ibar gbar M)
    {covBar covBarStar : CovariantDerivative Ibar Ebar (fun y : Mbar ↦ TangentSpace Ibar y)}
    (hgbar : gbar.AreConjugateConnections covBar covBarStar)
    {U : Set M} {ξ : Π x : M, TangentSpace I x}
    {N : Π x : M, TangentSpace Ibar (L.immersion x)}
    (hrig : L.IsNullTransversalRigging U ξ N)
    (hU : IsOpen U) {x : M} (hx : x ∈ U)
    {W : Π y : M, TangentSpace I y} (hW : MDiffAt (T% W) x)
    (hN : MDiffAt (fun y ↦ TotalSpace.mk' Ebar (L.immersion y) (N y)) x)
    (hWS : ∀ y ∈ U, W y ∈ L.screen y) (v : TangentSpace I x) :
    L.screenSecondFundamentalForm covBarStar N x v (W x) =
      L.transversalOneForm N x (L.inducedCovDeriv covBar hrig W x v) := by
  have hev : (fun y ↦ gbar (L.immersion y) (mfderiv I Ibar L.immersion y (W y)) (N y)) =ᶠ[𝓝 x]
      0 := by
    filter_upwards [hU.mem_nhds hx] with y hy
    simpa [L.transversalOneForm_apply] using
      L.transversalOneForm_apply_of_mem_screen hrig hy (hWS y hy)
  have hderiv :
      mvfderiv I (fun y ↦ gbar (L.immersion y) (mfderiv I Ibar L.immersion y (W y)) (N y)) x v =
      0 := by
    rw [hev.mvfderiv_eq, mvfderiv_zero, zero_apply]
  rw [mvfderiv_apply_pullback_eq_of_areConjugateConnections hgbar
    (L.mdifferentiableAt_mfderiv_immersion hW) hN v,
    L.gauss_formula covBar hrig hx hW v, map_add, add_apply,
    gbar.apply_comm (L.immersion x) (_ • N x), map_smul, smul_eq_mul, hrig.null_transversal hx,
    mul_zero, add_zero] at hderiv
  rw [L.screenSecondFundamentalForm_apply, L.transversalOneForm_apply]
  linarith

/-- **Screen Gauss formula**: for a `gbar`-conjugate pair `(covBar, covBarStar)`, if `W` is
valued in `L.screen` on an open `U` and differentiable at `x ∈ U`, then
`∇_v W = ∇^S_v W + C_x(v, W_x) ξ_x`. -/
theorem screen_gauss_formula (L : LightlikeHypersurface I Ibar gbar M)
    {covBar covBarStar : CovariantDerivative Ibar Ebar (fun y : Mbar ↦ TangentSpace Ibar y)}
    (hgbar : gbar.AreConjugateConnections covBar covBarStar)
    {U : Set M} {ξ : Π x : M, TangentSpace I x}
    {N : Π x : M, TangentSpace Ibar (L.immersion x)}
    (hrig : L.IsNullTransversalRigging U ξ N)
    (hU : IsOpen U) {x : M} (hx : x ∈ U)
    {W : Π y : M, TangentSpace I y} (hW : MDiffAt (T% W) x)
    (hN : MDiffAt (fun y ↦ TotalSpace.mk' Ebar (L.immersion y) (N y)) x)
    (hWS : ∀ y ∈ U, W y ∈ L.screen y) (v : TangentSpace I x) :
    L.inducedCovDeriv covBar hrig W x v =
      L.screenCovDeriv covBar hrig W x v +
        L.screenSecondFundamentalForm covBarStar N x v (W x) • ξ x := by
  rw [L.screenCovDeriv_apply,
    L.screenSecondFundamentalForm_apply_eq hgbar hrig hU hx hW hN hWS v]
  exact L.eq_screenProj_add_transversalOneForm_smul hrig hx _

/-- **Conjugate transversal connection `1`-form identity**: for a `gbar`-conjugate pair
`(covBar, covBarStar)`, `L.screenTransversalOneForm covBar hrig x v =
L.transversalConnectionOneForm covBarStar ξ N x v` at every `x ∈ U`. -/
theorem screenTransversalOneForm_eq_transversalConnectionOneForm
    (L : LightlikeHypersurface I Ibar gbar M)
    {covBar covBarStar : CovariantDerivative Ibar Ebar (fun y : Mbar ↦ TangentSpace Ibar y)}
    (hgbar : gbar.AreConjugateConnections covBar covBarStar)
    {U : Set M} {ξ : Π x : M, TangentSpace I x}
    {N : Π x : M, TangentSpace Ibar (L.immersion x)}
    (hrig : L.IsNullTransversalRigging U ξ N)
    (hU : IsOpen U) {x : M} (hx : x ∈ U)
    (hξ : MDiffAt (T% ξ) x)
    (hN : MDiffAt (fun y ↦ TotalSpace.mk' Ebar (L.immersion y) (N y)) x)
    (v : TangentSpace I x) :
    L.screenTransversalOneForm covBar hrig x v =
      L.transversalConnectionOneForm covBarStar ξ N x v := by
  have hev :
      (fun y ↦ gbar (L.immersion y) (N y) (mfderiv I Ibar L.immersion y (ξ y))) =ᶠ[𝓝 x]
      fun _ ↦ 1 := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact hrig.pairing_radical hy
  have hderiv :
      mvfderiv I (fun y ↦ gbar (L.immersion y) (N y) (mfderiv I Ibar L.immersion y (ξ y))) x v =
      0 := by
    rw [hev.mvfderiv_eq, mvfderiv_const, zero_apply]
  have hgbar_sym : gbar.AreConjugateConnections covBarStar covBar :=
    (gbar.areConjugateConnections_comm covBar covBarStar).mp hgbar
  rw [mvfderiv_apply_pullback_eq_of_areConjugateConnections hgbar_sym
    hN (L.mdifferentiableAt_mfderiv_immersion hξ) v,
    L.gauss_formula covBar hrig hx hξ v, map_add,
    gbar.apply_comm (L.immersion x) (N x) (_ • N x), map_smul, smul_apply, hrig.null_transversal hx,
    smul_zero, add_zero, gbar.apply_comm (L.immersion x) (N x)] at hderiv
  simp only [L.screenTransversalOneForm_apply, L.transversalConnectionOneForm_apply,
    L.transversalOneForm_apply]
  linarith

end ScreenStructure

/-! ### 4. Torsion-freeness, symmetry, non-metricity, and radical annihilation -/

section TorsionAndMetricity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {Ebar : Type*} [NormedAddCommGroup Ebar] [NormedSpace ℝ Ebar] [FiniteDimensional ℝ Ebar]
  {Hbar : Type*} [TopologicalSpace Hbar] {Ibar : ModelWithCorners ℝ Ebar Hbar}
  {Mbar : Type*} [TopologicalSpace Mbar] [ChartedSpace Hbar Mbar] [IsManifold Ibar ∞ Mbar]
  {gbar : ContMDiffNondegenerateMetric (I := Ibar) (M := Mbar)}

/-- **Torsion-freeness of the induced hypersurface connection**: if `covBar` is torsion-free,
then `∇_{X_x} Y - ∇_{Y_x} X = [X, Y]_x` at every point `x : M`. -/
theorem isTorsionFree_inducedCovDeriv (L : LightlikeHypersurface I Ibar gbar M)
    {covBar : CovariantDerivative Ibar Ebar (fun y : Mbar ↦ TangentSpace Ibar y)}
    (hcovBar : covBar.IsTorsionFree)
    {U : Set M} {ξ : Π x : M, TangentSpace I x}
    {N : Π x : M, TangentSpace Ibar (L.immersion x)}
    (hrig : L.IsNullTransversalRigging U ξ N) :
    (L.inducedCovDeriv covBar hrig).IsTorsionFree := by
  let _ : IsManifold Ibar (minSmoothness ℝ 2) Mbar := by
    rw [minSmoothness_of_isRCLikeNormedField]; infer_instance
  rw [CovariantDerivative.isTorsionFree_iff]
  intro X Y x hX hY
  have hι : ContMDiffAt I Ibar 2 L.immersion x :=
    (L.contMDiff_immersion.of_le (by simp)) x
  have htor := pullbackCovDeriv_mfderiv_sub_swap_eq_mlieBracket hcovBar hι hX hY
  have hproj := congrArg (L.tangentialRiggingProj hrig x) htor
  simpa only [map_sub, L.tangentialRiggingProj_mfderiv, L.inducedCovDeriv_apply] using hproj

/-- **Symmetry of the second fundamental form**: when `covBar` is torsion-free,
`B_x(u, v) = B_x(v, u)` for all `x ∈ U` and `u, v ∈ T_x M`. -/
theorem secondFundamentalForm_comm (L : LightlikeHypersurface I Ibar gbar M)
    {covBar : CovariantDerivative Ibar Ebar (fun y : Mbar ↦ TangentSpace Ibar y)}
    (hcovBar : covBar.IsTorsionFree)
    {U : Set M} {ξ : Π x : M, TangentSpace I x}
    {N : Π x : M, TangentSpace Ibar (L.immersion x)}
    (hrig : L.IsNullTransversalRigging U ξ N)
    {x : M} (hx : x ∈ U) (u v : TangentSpace I x) :
    L.secondFundamentalForm covBar ξ x u v = L.secondFundamentalForm covBar ξ x v u := by
  let _ : IsManifold Ibar (minSmoothness ℝ 2) Mbar := by
    rw [minSmoothness_of_isRCLikeNormedField]; infer_instance
  let X : Π y : M, TangentSpace I y := coordConstVectorField x u
  let Y : Π y : M, TangentSpace I y := coordConstVectorField x v
  have hX : MDiffAt (T% X) x := mdifferentiableAt_coordConstVectorField x u
  have hY : MDiffAt (T% Y) x := mdifferentiableAt_coordConstVectorField x v
  have hXu : X x = u := coordConstVectorField_self x u
  have hYv : Y x = v := coordConstVectorField_self x v
  have hι : ContMDiffAt I Ibar 2 L.immersion x :=
    (L.contMDiff_immersion.of_le (by simp)) x
  have htor := pullbackCovDeriv_mfderiv_sub_swap_eq_mlieBracket hcovBar hι hX hY
  rw [L.gauss_formula covBar hrig hx hY (X x),
    L.gauss_formula covBar hrig hx hX (Y x), hXu, hYv] at htor
  have hpair := congrArg (fun w ↦ gbar (L.immersion x) w (mfderiv I Ibar L.immersion x (ξ x))) htor
  have horth1 : gbar (L.immersion x)
      (mfderiv I Ibar L.immersion x (L.inducedCovDeriv covBar hrig Y x u))
      (mfderiv I Ibar L.immersion x (ξ x)) = 0 := by
    rw [← L.inducedMetric_apply]
    exact (L.mem_radicalSubspace_iff_right x (ξ x)).mp (hrig.radical_mem hx) _
  have horth2 : gbar (L.immersion x)
      (mfderiv I Ibar L.immersion x (L.inducedCovDeriv covBar hrig X x v))
      (mfderiv I Ibar L.immersion x (ξ x)) = 0 := by
    rw [← L.inducedMetric_apply]
    exact (L.mem_radicalSubspace_iff_right x (ξ x)).mp (hrig.radical_mem hx) _
  have horth3 : gbar (L.immersion x) (mfderiv I Ibar L.immersion x (mlieBracket I X Y x))
      (mfderiv I Ibar L.immersion x (ξ x)) = 0 := by
    rw [← L.inducedMetric_apply]
    exact (L.mem_radicalSubspace_iff_right x (ξ x)).mp (hrig.radical_mem hx) _
  simp only [map_sub, map_add, sub_apply, add_apply, horth1, horth2, horth3, zero_add,
    map_smul, smul_apply, smul_eq_mul, hrig.pairing_radical hx, mul_one] at hpair
  linarith

/-- **Non-metricity formula for the induced hypersurface connection**: for a `gbar`-conjugate
pair `(covBar, covBarStar)`,
`v(g(Y, Z)) = g_x(∇_v Y, Z_x) + g_x(Y_x, ∇^*_v Z) + B(v, Y_x) η_x(Z_x) + B^*(v, Z_x) η_x(Y_x)`
at every `x ∈ U`. -/
theorem mvfderiv_inducedMetric_eq (L : LightlikeHypersurface I Ibar gbar M)
    {covBar covBarStar : CovariantDerivative Ibar Ebar (fun y : Mbar ↦ TangentSpace Ibar y)}
    (hgbar : gbar.AreConjugateConnections covBar covBarStar)
    {U : Set M} {ξ : Π x : M, TangentSpace I x}
    {N : Π x : M, TangentSpace Ibar (L.immersion x)}
    (hrig : L.IsNullTransversalRigging U ξ N)
    {x : M} (hx : x ∈ U)
    {Y Z : Π y : M, TangentSpace I y} (hY : MDiffAt (T% Y) x) (hZ : MDiffAt (T% Z) x)
    (v : TangentSpace I x) :
    mvfderiv I (fun y ↦ L.inducedMetric y (Y y) (Z y)) x v =
      L.inducedMetric x (L.inducedCovDeriv covBar hrig Y x v) (Z x) +
      L.inducedMetric x (Y x) (L.inducedCovDeriv covBarStar hrig Z x v) +
      L.secondFundamentalForm covBar ξ x v (Y x) * L.transversalOneForm N x (Z x) +
      L.secondFundamentalForm covBarStar ξ x v (Z x) * L.transversalOneForm N x (Y x) := by
  simp_rw [L.inducedMetric_apply, L.transversalOneForm_apply]
  rw [mvfderiv_apply_pullback_eq_of_areConjugateConnections hgbar
    (L.mdifferentiableAt_mfderiv_immersion hY) (L.mdifferentiableAt_mfderiv_immersion hZ) v,
    L.gauss_formula covBar hrig hx hY v,
    L.gauss_formula covBarStar hrig hx hZ v]
  simp only [map_add, add_apply, map_smul, smul_apply, smul_eq_mul]
  rw [gbar.apply_comm (L.immersion x) (N x)]
  ring

/-- **Radical annihilation sum for conjugate connections**: for any `gbar`-conjugate pair
`(covBar, covBarStar)` with `ξ` differentiable at `x ∈ U`,
`B^{covBar}_x(u, ξ_x) + B^{covBarStar}_x(u, ξ_x) = 0` for all `u ∈ T_x M`. -/
theorem secondFundamentalForm_add_conjugate_apply_radical_eq_zero
    (L : LightlikeHypersurface I Ibar gbar M)
    {covBar covBarStar : CovariantDerivative Ibar Ebar (fun y : Mbar ↦ TangentSpace Ibar y)}
    (hgbar : gbar.AreConjugateConnections covBar covBarStar)
    {U : Set M} {ξ : Π x : M, TangentSpace I x}
    {N : Π x : M, TangentSpace Ibar (L.immersion x)}
    (hrig : L.IsNullTransversalRigging U ξ N)
    (hU : IsOpen U) {x : M} (hx : x ∈ U)
    (hξ : MDiffAt (T% ξ) x) (u : TangentSpace I x) :
    L.secondFundamentalForm covBar ξ x u (ξ x) +
      L.secondFundamentalForm covBarStar ξ x u (ξ x) = 0 := by
  have hev : (fun y ↦ L.inducedMetric y (ξ y) (ξ y)) =ᶠ[𝓝 x] 0 := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact (L.mem_radicalSubspace_iff y (ξ y)).mp (hrig.radical_mem hy) (ξ y)
  have hderiv : mvfderiv I (fun y ↦ L.inducedMetric y (ξ y) (ξ y)) x u = 0 := by
    rw [hev.mvfderiv_eq, mvfderiv_zero, zero_apply]
  rw [L.mvfderiv_inducedMetric_eq hgbar hrig hx hξ hξ u,
    (L.mem_radicalSubspace_iff_right x (ξ x)).mp (hrig.radical_mem hx) _,
    (L.mem_radicalSubspace_iff x (ξ x)).mp (hrig.radical_mem hx) _,
    L.transversalOneForm_apply_radical_section hrig hx] at hderiv
  linarith

/-- **Radical annihilation of the second fundamental form**: when `covBar` is torsion-free and
`gbar`-metric-compatible, `B_x(u, ξ_x) = 0` and `B_x(ξ_x, u) = 0` for all `u ∈ T_x M`. -/
theorem secondFundamentalForm_apply_radical_eq_zero
    (L : LightlikeHypersurface I Ibar gbar M)
    {covBar : CovariantDerivative Ibar Ebar (fun y : Mbar ↦ TangentSpace Ibar y)}
    (hgbar : gbar.AreConjugateConnections covBar covBar)
    (hcovBar : covBar.IsTorsionFree)
    {U : Set M} {ξ : Π x : M, TangentSpace I x}
    {N : Π x : M, TangentSpace Ibar (L.immersion x)}
    (hrig : L.IsNullTransversalRigging U ξ N)
    (hU : IsOpen U) {x : M} (hx : x ∈ U)
    (hξ : MDiffAt (T% ξ) x) (u : TangentSpace I x) :
    L.secondFundamentalForm covBar ξ x u (ξ x) = 0 ∧
      L.secondFundamentalForm covBar ξ x (ξ x) u = 0 := by
  have hsum := L.secondFundamentalForm_add_conjugate_apply_radical_eq_zero
    hgbar hrig hU hx hξ u
  have h1 : L.secondFundamentalForm covBar ξ x u (ξ x) = 0 := by linarith
  exact ⟨h1, (L.secondFundamentalForm_comm hcovBar hrig hx (ξ x) u).trans h1⟩

/-- **Screen second fundamental form vs. Weingarten operator**: for every `x ∈ U`, `u ∈ T_x M`,
and screen vector `w ∈ L.screen x`, `C_x(u, w) = g_x(A^{\bar{\nabla}^*}_{N, x}(u), w)`. -/
theorem screenSecondFundamentalForm_eq_inducedMetric_weingarten
    (L : LightlikeHypersurface I Ibar gbar M)
    (covBarStar : CovariantDerivative Ibar Ebar (fun y : Mbar ↦ TangentSpace Ibar y))
    {U : Set M} {ξ : Π x : M, TangentSpace I x}
    {N : Π x : M, TangentSpace Ibar (L.immersion x)}
    (hrig : L.IsNullTransversalRigging U ξ N)
    {x : M} (hx : x ∈ U) (u : TangentSpace I x) {w : TangentSpace I x} (hw : w ∈ L.screen x) :
    L.screenSecondFundamentalForm covBarStar N x u w =
      L.inducedMetric x (L.weingartenOperator covBarStar hrig x u) w := by
  rw [L.screenSecondFundamentalForm_apply, L.weingarten_formula covBarStar hrig hx u,
    L.inducedMetric_apply, gbar.apply_comm (L.immersion x)]
  simp only [map_add, add_apply, map_neg, neg_apply, map_smul, smul_apply, smul_eq_mul,
    hrig.orthogonal_screen hx hw, mul_zero, add_zero, neg_neg]

/-- **Second fundamental form vs. screen Weingarten operator**: for a `gbar`-conjugate pair
`(covBar, covBarStar)`, `B^{\bar{\nabla}^*}_x(u, w) = g_x(A^{\bar{\nabla}}_{\xi, x}(u), w)`
for all `x ∈ U`, `u ∈ T_x M`, and `w ∈ L.screen x`. -/
theorem secondFundamentalForm_eq_inducedMetric_screenWeingarten
    (L : LightlikeHypersurface I Ibar gbar M)
    {covBar covBarStar : CovariantDerivative Ibar Ebar (fun y : Mbar ↦ TangentSpace Ibar y)}
    (hgbar : gbar.AreConjugateConnections covBar covBarStar)
    {U : Set M} {ξ : Π x : M, TangentSpace I x}
    {N : Π x : M, TangentSpace Ibar (L.immersion x)}
    (hrig : L.IsNullTransversalRigging U ξ N)
    (hU : IsOpen U) {x : M} (hx : x ∈ U)
    (hξ : MDiffAt (T% ξ) x) (u : TangentSpace I x) {w : TangentSpace I x} (hw : w ∈ L.screen x) :
    L.secondFundamentalForm covBarStar ξ x u w =
      L.inducedMetric x (L.screenWeingartenOperator covBar hrig x u) w := by
  let W : Π y : M, TangentSpace I y := coordConstVectorField x w
  have hW : MDiffAt (T% W) x := mdifferentiableAt_coordConstVectorField x w
  have hWx : W x = w := coordConstVectorField_self x w
  have hev : (fun y ↦ L.inducedMetric y (ξ y) (W y)) =ᶠ[𝓝 x] 0 := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact (L.mem_radicalSubspace_iff y (ξ y)).mp (hrig.radical_mem hy) (W y)
  have hderiv : mvfderiv I (fun y ↦ L.inducedMetric y (ξ y) (W y)) x u = 0 := by
    rw [hev.mvfderiv_eq, mvfderiv_zero, zero_apply]
  have horth_ξ : L.inducedMetric x (ξ x) (L.inducedCovDeriv covBarStar hrig W x u) = 0 :=
    (L.mem_radicalSubspace_iff x (ξ x)).mp (hrig.radical_mem hx) _
  rw [L.mvfderiv_inducedMetric_eq hgbar hrig hx hξ hW u, hWx,
    L.transversalOneForm_apply_of_mem_screen hrig hx hw,
    L.transversalOneForm_apply_radical_section hrig hx,
    mul_zero, add_zero, mul_one,
    L.screen_weingarten_formula covBar hrig hx u] at hderiv
  simp only [map_sub, sub_apply, map_neg, neg_apply, map_smul, smul_apply, smul_eq_mul,
    (L.mem_radicalSubspace_iff x (ξ x)).mp (hrig.radical_mem hx) w, horth_ξ, mul_zero,
    sub_zero] at hderiv
  linarith

end TorsionAndMetricity

/-! ### 5. Open-set `C^∞` regularity of projections, forms, and induced connections -/

section Regularity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {Ebar : Type*} [NormedAddCommGroup Ebar] [NormedSpace ℝ Ebar] [FiniteDimensional ℝ Ebar]
  {Hbar : Type*} [TopologicalSpace Hbar] {Ibar : ModelWithCorners ℝ Ebar Hbar}
  {Mbar : Type*} [TopologicalSpace Mbar] [ChartedSpace Hbar Mbar] [IsManifold Ibar ∞ Mbar]
  {gbar : ContMDiffNondegenerateMetric (I := Ibar) (M := Mbar)}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ Ebar] in
private theorem contMDiffOn_mfderiv_immersion (L : LightlikeHypersurface I Ibar gbar M)
    {U : Set M} {Y : Π x : M, TangentSpace I x} (hY : CMDiff[U] ∞ (T% Y)) :
    ContMDiffOn I (Ibar.prod 𝓘(ℝ, Ebar)) ∞
      (fun x ↦ TotalSpace.mk' Ebar (L.immersion x) (mfderiv I Ibar L.immersion x (Y x))) U :=
  (L.contMDiff_immersion.contMDiff_tangentMap le_rfl).comp_contMDiffOn hY

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ Ebar] in
private theorem contMDiffOn_gbar_pullback_apply (L : LightlikeHypersurface I Ibar gbar M)
    {U : Set M}
    {Z₁ Z₂ : Π x : M, TangentSpace Ibar (L.immersion x)}
    (hZ₁ : ContMDiffOn I (Ibar.prod 𝓘(ℝ, Ebar)) ∞
      (fun x ↦ TotalSpace.mk' Ebar (L.immersion x) (Z₁ x)) U)
    (hZ₂ : ContMDiffOn I (Ibar.prod 𝓘(ℝ, Ebar)) ∞
      (fun x ↦ TotalSpace.mk' Ebar (L.immersion x) (Z₂ x)) U) :
    ContMDiffOn I 𝓘(ℝ) ∞ (fun x ↦ gbar (L.immersion x) (Z₁ x) (Z₂ x)) U := by
  intro x hx
  have hg : ContMDiffWithinAt I (Ibar.prod 𝓘(ℝ, Ebar →L[ℝ] Ebar →L[ℝ] ℝ)) ∞
      (fun y ↦ TotalSpace.mk' (Ebar →L[ℝ] Ebar →L[ℝ] ℝ)
        (E := fun z ↦ TangentSpace Ibar z →L[ℝ] TangentSpace Ibar z →L[ℝ] Trivial Mbar ℝ z)
        (L.immersion y) (gbar (L.immersion y))) U x :=
    ((gbar.contMDiff.comp L.contMDiff_immersion) x).contMDiffWithinAt
  have happ := ContMDiffWithinAt.clm_bundle_apply₂
    (F₃ := ℝ) (E₃ := Trivial Mbar ℝ) (b := L.immersion) hg (hZ₁ x hx) (hZ₂ x hx)
  exact (contMDiffWithinAt_totalSpace_iff.mp happ).2

omit [FiniteDimensional ℝ Ebar] in
/-- Smoothness of `x ↦ L.transversalOneForm N x (Y x)` on a set `U` when `N` and `Y` are `C^∞`
on `U`. -/
theorem contMDiffOn_transversalOneForm_apply (L : LightlikeHypersurface I Ibar gbar M)
    {U : Set M}
    {N : Π x : M, TangentSpace Ibar (L.immersion x)}
    (hN : ContMDiffOn I (Ibar.prod 𝓘(ℝ, Ebar)) ∞
      (fun x ↦ TotalSpace.mk' Ebar (L.immersion x) (N x)) U)
    {Y : Π x : M, TangentSpace I x} (hY : CMDiff[U] ∞ (T% Y)) :
    ContMDiffOn I 𝓘(ℝ) ∞ (fun x ↦ L.transversalOneForm N x (Y x)) U := by
  simp_rw [L.transversalOneForm_apply]
  exact L.contMDiffOn_gbar_pullback_apply (L.contMDiffOn_mfderiv_immersion hY) hN

/-- Smoothness of the screen projection `x ↦ L.screenProj x (Y x)` on `U` along any `C^∞` null
transversal rigging `(ξ, N)` on `U`: no auxiliary screen-smoothness hypothesis is required beyond
smoothness of `ξ`, `N`, and `Y` on `U`. -/
theorem contMDiffOn_screenProj (L : LightlikeHypersurface I Ibar gbar M)
    {U : Set M} {ξ : Π x : M, TangentSpace I x}
    {N : Π x : M, TangentSpace Ibar (L.immersion x)}
    (hrig : L.IsNullTransversalRigging U ξ N)
    (hξ : CMDiff[U] ∞ (T% ξ))
    (hN : ContMDiffOn I (Ibar.prod 𝓘(ℝ, Ebar)) ∞
      (fun x ↦ TotalSpace.mk' Ebar (L.immersion x) (N x)) U)
    {Y : Π x : M, TangentSpace I x} (hY : CMDiff[U] ∞ (T% Y)) :
    CMDiff[U] ∞ (T% (fun x ↦ L.screenProj x (Y x))) := by
  have hη : ContMDiffOn I 𝓘(ℝ) ∞ (fun x ↦ L.transversalOneForm N x (Y x)) U :=
    L.contMDiffOn_transversalOneForm_apply hN hY
  have hsub : CMDiff[U] ∞
      (T% (fun x ↦ Y x - L.transversalOneForm N x (Y x) • ξ x)) :=
    hY.sub_section (hη.smul_section hξ)
  refine hsub.congr fun x hx ↦ ?_
  ext
  · rfl
  · exact heq_of_eq (L.screenProj_eq_sub_transversalOneForm_smul hrig hx (Y x))

/-- Smoothness of the transversal connection `1`-form `L.transversalConnectionOneForm covBar ξ N`
as a `1`-form section on an open set `U`. -/
theorem contMDiffOn_transversalConnectionOneForm (L : LightlikeHypersurface I Ibar gbar M)
    [T2Space Mbar]
    {covBar : CovariantDerivative Ibar Ebar (fun y : Mbar ↦ TangentSpace Ibar y)}
    [covBar.ContMDiffCovariantDerivative ∞]
    {U : Set M} (hU : IsOpen U)
    {ξ : Π x : M, TangentSpace I x}
    {N : Π x : M, TangentSpace Ibar (L.immersion x)}
    (hξ : CMDiff[U] ∞ (T% ξ))
    (hN : ContMDiffOn I (Ibar.prod 𝓘(ℝ, Ebar)) ∞
      (fun x ↦ TotalSpace.mk' Ebar (L.immersion x) (N x)) U) :
    ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x
        (L.transversalConnectionOneForm covBar ξ N x)) U := by
  intro x hx
  let e := trivializationAt E (TangentSpace I) x
  let e' := trivializationAt ℝ (Trivial M ℝ) x
  let b := Module.finBasis ℝ E
  let V : Set M := U ∩ e.baseSet
  have hV_open : IsOpen V := hU.inter e.open_baseSet
  have hxV : x ∈ V := ⟨hx, mem_baseSet_trivializationAt E (TangentSpace I) x⟩
  have hmaps : MapsTo (id : M → M) V (e.baseSet ∩ e'.baseSet) := by
    intro y hy
    refine ⟨hy.2, ?_⟩
    simp [e', Trivial.eq_trivialization M ℝ]
  have hlocal : ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
        (E := fun z : M ↦ TangentSpace I z →L[ℝ] Trivial M ℝ z) y
        (L.transversalConnectionOneForm covBar ξ N y)) V := by
    refine contMDiffOn_hom_of_localFrame (e := e) (e' := e') b contMDiffOn_id hmaps fun j ↦ ?_
    have hj : CMDiff[V] ∞ (T% (e.localFrame (V := TangentSpace I) b j)) :=
      (e.contMDiffOn_localFrame_baseSet ∞ b j).mono inter_subset_right
    have hPD : ContMDiffOn I (Ibar.prod 𝓘(ℝ, Ebar)) ∞
        (fun y ↦ TotalSpace.mk' Ebar (L.immersion y)
          (pullbackCovDeriv covBar L.immersion N y
            (e.localFrame (V := TangentSpace I) b j y))) V :=
      contMDiffOn_pullbackCovDeriv hV_open L.contMDiff_immersion.contMDiffOn
        (hN.mono inter_subset_left) hj
    have hval : ContMDiffOn I 𝓘(ℝ) ∞
        (fun y ↦ L.transversalConnectionOneForm covBar ξ N y
          (e.localFrame (V := TangentSpace I) b j y)) V :=
      L.contMDiffOn_gbar_pullback_apply hPD
        ((L.contMDiffOn_mfderiv_immersion hξ).mono inter_subset_left)
    intro y hy
    rw [contMDiffWithinAt_totalSpace_iff]
    exact ⟨contMDiffWithinAt_id, hval y hy⟩
  exact (hlocal.contMDiffAt (hV_open.mem_nhds hxV)).contMDiffWithinAt

/-- Smoothness of the scalar second fundamental form evaluation
`x ↦ L.secondFundamentalForm covBar ξ x (X x) (Y x)` on an open set `U`. -/
theorem contMDiffOn_secondFundamentalForm_apply (L : LightlikeHypersurface I Ibar gbar M)
    [T2Space Mbar]
    {covBar : CovariantDerivative Ibar Ebar (fun y : Mbar ↦ TangentSpace Ibar y)}
    [covBar.ContMDiffCovariantDerivative ∞]
    {U : Set M} (hU : IsOpen U)
    {ξ : Π x : M, TangentSpace I x}
    {N : Π x : M, TangentSpace Ibar (L.immersion x)}
    (hrig : L.IsNullTransversalRigging U ξ N)
    (hξ : CMDiff[U] ∞ (T% ξ))
    {X Y : Π x : M, TangentSpace I x}
    (hX : CMDiff[U] ∞ (T% X)) (hY : CMDiff[U] ∞ (T% Y)) :
    ContMDiffOn I 𝓘(ℝ) ∞ (fun x ↦ L.secondFundamentalForm covBar ξ x (X x) (Y x)) U := by
  have hPD : ContMDiffOn I (Ibar.prod 𝓘(ℝ, Ebar)) ∞
      (fun x ↦ TotalSpace.mk' Ebar (L.immersion x)
        (pullbackCovDeriv covBar L.immersion
          (fun y ↦ mfderiv I Ibar L.immersion y (Y y)) x (X x))) U :=
    contMDiffOn_pullbackCovDeriv hU L.contMDiff_immersion.contMDiffOn
      (L.contMDiffOn_mfderiv_immersion hY) hX
  have hval := L.contMDiffOn_gbar_pullback_apply hPD (L.contMDiffOn_mfderiv_immersion hξ)
  refine hval.congr fun x hx ↦ ?_
  have hYx : MDiffAt (T% Y) x :=
    ((hY x hx).contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
  exact L.secondFundamentalForm_apply_eq covBar hrig hx hYx (X x)

/-- Smoothness of the induced hypersurface connection `x ↦ L.inducedCovDeriv covBar hrig Y x (X x)`
on an open set `U` when `covBar`, `ξ`, `N`, `X`, and `Y` are `C^∞` on `U`. -/
theorem contMDiffOn_inducedCovDeriv (L : LightlikeHypersurface I Ibar gbar M)
    [T2Space Mbar]
    {covBar : CovariantDerivative Ibar Ebar (fun y : Mbar ↦ TangentSpace Ibar y)}
    [covBar.ContMDiffCovariantDerivative ∞]
    {U : Set M} (hU : IsOpen U)
    {ξ : Π x : M, TangentSpace I x}
    {N : Π x : M, TangentSpace Ibar (L.immersion x)}
    (hrig : L.IsNullTransversalRigging U ξ N)
    (hξ : CMDiff[U] ∞ (T% ξ))
    (hN : ContMDiffOn I (Ibar.prod 𝓘(ℝ, Ebar)) ∞
      (fun x ↦ TotalSpace.mk' Ebar (L.immersion x) (N x)) U)
    {X Y : Π x : M, TangentSpace I x}
    (hX : CMDiff[U] ∞ (T% X)) (hY : CMDiff[U] ∞ (T% Y)) :
    CMDiff[U] ∞ (T% (fun x ↦ L.inducedCovDeriv covBar hrig Y x (X x))) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have : CompleteSpace Ebar := FiniteDimensional.completeSpace ℝ Ebar
  have hPD : ContMDiffOn I (Ibar.prod 𝓘(ℝ, Ebar)) ∞
      (fun z ↦ TotalSpace.mk' Ebar (L.immersion z)
        (pullbackCovDeriv covBar L.immersion
          (fun y ↦ mfderiv I Ibar L.immersion y (Y y)) z (X z))) U :=
    contMDiffOn_pullbackCovDeriv hU L.contMDiff_immersion.contMDiffOn
      (L.contMDiffOn_mfderiv_immersion hY) hX
  have hB : ContMDiffOn I 𝓘(ℝ) ∞
      (fun z ↦ L.secondFundamentalForm covBar ξ z (X z) (Y z)) U :=
    L.contMDiffOn_secondFundamentalForm_apply hU hrig hξ hX hY
  intro x hx
  refine ContMDiffAt.contMDiffWithinAt ?_
  let e := trivializationAt E (TangentSpace I) x
  let eBar := trivializationAt Ebar (TangentSpace Ibar) (L.immersion x)
  have hxe : x ∈ e.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) x
  have hxeBar : L.immersion x ∈ eBar.baseSet :=
    mem_baseSet_trivializationAt Ebar (TangentSpace Ibar) (L.immersion x)
  let V : Set M := U ∩ (e.baseSet ∩ L.immersion ⁻¹' eBar.baseSet)
  have hV_open : IsOpen V :=
    hU.inter (e.open_baseSet.inter (eBar.open_baseSet.preimage L.contMDiff_immersion.continuous))
  have hxV : x ∈ V := ⟨hx, hxe, hxeBar⟩
  let W : Π z : M, TangentSpace Ibar (L.immersion z) := fun z ↦
    pullbackCovDeriv covBar L.immersion (fun y ↦ mfderiv I Ibar L.immersion y (Y y)) z (X z) -
      L.secondFundamentalForm covBar ξ z (X z) (Y z) • N z
  have hPD_coord : ContMDiffAt I 𝓘(ℝ, Ebar) ∞
      (fun z ↦ (eBar (TotalSpace.mk' Ebar (L.immersion z)
        (pullbackCovDeriv covBar L.immersion
          (fun y ↦ mfderiv I Ibar L.immersion y (Y y)) z (X z)))).2) x :=
    ((eBar.contMDiffAt_iff (f := fun z ↦ TotalSpace.mk' Ebar (L.immersion z)
      (pullbackCovDeriv covBar L.immersion
        (fun y ↦ mfderiv I Ibar L.immersion y (Y y)) z (X z)))
      ((eBar.coe_mem_source).2 hxeBar)).mp
      (hPD.contMDiffAt (hU.mem_nhds hx))).2
  have hN_coord : ContMDiffAt I 𝓘(ℝ, Ebar) ∞
      (fun z ↦ (eBar (TotalSpace.mk' Ebar (L.immersion z) (N z))).2) x :=
    ((eBar.contMDiffAt_iff (f := fun z ↦ TotalSpace.mk' Ebar (L.immersion z) (N z))
      ((eBar.coe_mem_source).2 hxeBar)).mp
      (hN.contMDiffAt (hU.mem_nhds hx))).2
  have hw_coord : ContMDiffAt I 𝓘(ℝ, Ebar) ∞
      (fun z ↦ eBar.continuousLinearMapAt ℝ (L.immersion z) (W z)) x := by
    have hsub := hPD_coord.sub ((hB.contMDiffAt (hU.mem_nhds hx)).smul hN_coord)
    refine hsub.congr_of_eventuallyEq ?_
    filter_upwards [hV_open.mem_nhds hxV] with z hz
    dsimp only [W, Pi.smul_apply']
    rw [map_sub, map_smul, eBar.continuousLinearMapAt_apply_of_mem ℝ hz.2.2,
      eBar.continuousLinearMapAt_apply_of_mem ℝ hz.2.2]
  let D : M → E →L[ℝ] Ebar := fun z ↦
    (eBar.continuousLinearMapAt ℝ (L.immersion z)).comp
      ((mfderiv I Ibar L.immersion z).comp (e.symmL ℝ z))
  have hD : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] Ebar) ∞ D x := by
    rw [contMDiffAt_clm_apply]
    intro v
    have hsv : CMDiffAt ∞ (T% (fun z ↦ e.symm z v)) x :=
      (TauCeti.Manifold.contMDiffOn_symm_baseSet (I := I) (e := e) (n := ∞) v).contMDiffAt
        (e.open_baseSet.mem_nhds hxe)
    have htv : ContMDiffAt I (Ibar.prod 𝓘(ℝ, Ebar)) ∞
        (fun z ↦ TotalSpace.mk' Ebar (L.immersion z)
          (mfderiv I Ibar L.immersion z (e.symm z v))) x :=
      ((L.contMDiff_immersion.contMDiff_tangentMap (by simp)) (T% (fun z ↦ e.symm z v) x)).comp
        x hsv
    have htv_coord := ((eBar.contMDiffAt_iff
      (f := fun z ↦ TotalSpace.mk' Ebar (L.immersion z)
        (mfderiv I Ibar L.immersion z (e.symm z v)))
      ((eBar.coe_mem_source).2 hxeBar)).mp htv).2
    refine htv_coord.congr_of_eventuallyEq ?_
    filter_upwards [hV_open.mem_nhds hxV] with z hz
    simp only [D, ContinuousLinearMap.comp_apply, e.symmL_apply (R := ℝ) hz.2.1,
      eBar.continuousLinearMapAt_apply_of_mem ℝ hz.2.2]
  have hDx_inj : Injective (D x) := by
    intro v₁ v₂ hv
    have hv1 : mfderiv I Ibar L.immersion x (e.symmL ℝ x v₁) =
        mfderiv I Ibar L.immersion x (e.symmL ℝ x v₂) := by
      have hcongr := congrArg (eBar.symmL ℝ (L.immersion x)) hv
      simpa only [D, ContinuousLinearMap.comp_apply,
        eBar.symmL_continuousLinearMapAt (R := ℝ) hxeBar] using hcongr
    have hv2 : e.symmL ℝ x v₁ = e.symmL ℝ x v₂ := L.injective_mfderiv x hv1
    have hcongr2 := congrArg (e.continuousLinearMapAt ℝ x) hv2
    simpa only [e.continuousLinearMapAt_symmL (R := ℝ) hxe] using hcongr2
  obtain ⟨P₀, hP₀⟩ :=
    ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional hDx_inj
  let A : M → E →L[ℝ] E := fun z ↦ P₀.comp (D z)
  have hA : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] E) ∞ A x := contMDiffAt_const.clm_comp hD
  have hAx : A x = ContinuousLinearMap.id ℝ E := by
    ext v
    exact hP₀ v
  have hA_inv : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] E) ∞ (fun z ↦ (A z).inverse) x := by
    have hid_inv : (A x).IsInvertible := by
      rw [hAx]
      exact ContinuousLinearMap.isInvertible_equiv (f := ContinuousLinearEquiv.refl ℝ E)
    exact (hid_inv.contDiffAt_map_inverse (n := ∞)).contMDiffAt.comp x hA
  have hunit_nhds : ∀ᶠ z in 𝓝 x, IsUnit (A z) := by
    refine hA.continuousAt.eventually ?_
    rw [hAx]
    exact Units.isOpen.mem_nhds isUnit_one
  rw [contMDiffAt_section_iff]
  have htarget : ContMDiffAt I 𝓘(ℝ, E) ∞
      (fun z ↦ (A z).inverse (P₀ (eBar.continuousLinearMapAt ℝ (L.immersion z) (W z)))) x :=
    hA_inv.clm_apply (contMDiffAt_const.clm_apply hw_coord)
  refine htarget.congr_of_eventuallyEq ?_
  filter_upwards [hV_open.mem_nhds hxV, hunit_nhds] with z hz hunit
  have hYz : MDiffAt (T% Y) z :=
    ((hY z hz.1).contMDiffAt (hU.mem_nhds hz.1)).mdifferentiableAt (by simp)
  have hgauss : mfderiv I Ibar L.immersion z (L.inducedCovDeriv covBar hrig Y z (X z)) = W z :=
    eq_sub_of_add_eq (L.gauss_formula covBar hrig hz.1 hYz (X z)).symm
  let uz : E := (e (T% (fun y ↦ L.inducedCovDeriv covBar hrig Y y (X y)) z)).2
  have huz : e.continuousLinearMapAt ℝ z (L.inducedCovDeriv covBar hrig Y z (X z)) = uz :=
    e.continuousLinearMapAt_apply_of_mem ℝ hz.2.1 _
  have hDuz : D z uz = eBar.continuousLinearMapAt ℝ (L.immersion z) (W z) := by
    rw [← huz]
    simp only [D, ContinuousLinearMap.comp_apply,
      e.symmL_continuousLinearMapAt (R := ℝ) hz.2.1, hgauss]
  have hAuz : A z uz = P₀ (eBar.continuousLinearMapAt ℝ (L.immersion z) (W z)) := by
    simp only [A, ContinuousLinearMap.comp_apply, hDuz]
  have hleft : (A z).inverse (A z uz) = uz := by
    rw [← ContinuousLinearMap.ringInverse_eq_inverse]
    have hmul : (A z)⁻¹ʳ * A z = 1 := Ring.inverse_mul_cancel (A z) hunit
    exact congr(($hmul) uz)
  rw [← hAuz, hleft]

end Regularity

end PseudoRiemannian.LightlikeHypersurface

end
