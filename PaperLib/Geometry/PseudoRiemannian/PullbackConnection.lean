module

public import PaperLib.Geometry.AffineDifferentialGeometry.ConjugateConnection
public import PaperLib.Geometry.PseudoRiemannian.LightlikeHypersurface
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LocalFrame
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import TauCeti.Geometry.Manifold.VectorField.LieBracket

import TauCeti.Geometry.Manifold.MFDeriv.ContinuousLinearMap
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Coordinate.Frame
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Complex
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Prod
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Splitting
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Pullback Covariant Derivatives and Null Transversal Riggings on Lightlike Hypersurfaces

This module develops the pullback covariant derivative along smooth maps and the intrinsic and
extrinsic tangent-splitting calculus of null transversal riggings on smooth lightlike
hypersurfaces `PseudoRiemannian.LightlikeHypersurface`:

1. **Pullback covariant derivatives (`PseudoRiemannian.pullbackCovDeriv`)**: covariant
   differentiation of sections of `ι^* TMbar` along a smooth map `ι : M → Mbar`, including
   additivity, scalar Leibniz and homogeneity rules, agreement with the ambient connection on
   pulled-back vector fields, torsion-free symmetry `(ι^* ∇̄)_X (dι(Y)) - (ι^* ∇̄)_Y (dι(X)) =
   dι([X, Y])`, the conjugacy product rule for `gbar`-conjugate ambient connections, and local and
   global `C^∞` regularity.
2. **Screen projections and null transversal riggings on `LightlikeHypersurface`**: the canonical
   screen projection `LightlikeHypersurface.screenProj`, screen metric nondegeneracy, null
   transversal riggings `LightlikeHypersurface.IsNullTransversalRigging`, existence and uniqueness
   via `LightlikeHypersurface.transversalVec`, the transversal one-form
   `LightlikeHypersurface.transversalOneForm`, the tangent splitting `u = P u + η(u) ξ`, automatic
   differentiability and smoothness of `screenProj` on rigged open sets, and the ambient tangent
   range characterization `w ∈ range(dι_x) ↔ gbar(w, dι_x(ξ_x)) = 0`.

## Main declarations

- `PseudoRiemannian.pullbackCovDeriv`, `PseudoRiemannian.pullbackCovDeriv_comp_eq`,
  `PseudoRiemannian.pullbackCovDeriv_mfderiv_sub_swap_eq_mlieBracket`,
  `PseudoRiemannian.mvfderiv_apply_pullback_eq_of_areConjugateConnections`,
  `PseudoRiemannian.contMDiffOn_pullbackCovDeriv`, `PseudoRiemannian.contMDiff_pullbackCovDeriv`
- `PseudoRiemannian.LightlikeHypersurface.finrank_radicalSubspace`,
  `PseudoRiemannian.LightlikeHypersurface.screenProj`,
  `PseudoRiemannian.LightlikeHypersurface.nondegenerate_inducedMetric_on_screen`,
  `PseudoRiemannian.LightlikeHypersurface.mem_radicalSubspace_iff_forall_screen_eq_zero`
- `PseudoRiemannian.LightlikeHypersurface.IsNullTransversalRigging`,
  `PseudoRiemannian.LightlikeHypersurface.isNullTransversalRigging_transversalVec`,
  `PseudoRiemannian.LightlikeHypersurface.eq_transversalVec_of_isNullTransversalRigging`,
  `PseudoRiemannian.LightlikeHypersurface.transversalOneForm`,
  `PseudoRiemannian.LightlikeHypersurface.eq_screenProj_add_transversalOneForm_smul`,
  `PseudoRiemannian.LightlikeHypersurface.ker_transversalOneForm_eq_screen`,
  `PseudoRiemannian.LightlikeHypersurface.mem_range_mfderiv_iff_apply_radical_eq_zero`,
  `PseudoRiemannian.LightlikeHypersurface.sub_smul_transversal_mem_range_mfderiv`

## References

* Burçin DOĞAN, *Parallel Radical and Screen Distributions on Lightlike Hypersurfaces of
  Indefinite Statistical Manifolds*, arXiv:2609.17931 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Bundle FiberBundle Filter Module Set TauCeti TauCeti.Manifold VectorField
open scoped ContDiff Manifold Topology

namespace PseudoRiemannian

/-! ### 1. Pullback covariant derivative along a smooth map -/

section PullbackCovDeriv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {Ebar : Type*} [NormedAddCommGroup Ebar] [NormedSpace ℝ Ebar] [FiniteDimensional ℝ Ebar]
  {Hbar : Type*} [TopologicalSpace Hbar] {Ibar : ModelWithCorners ℝ Ebar Hbar}
  {Mbar : Type*} [TopologicalSpace Mbar] [ChartedSpace Hbar Mbar] [IsManifold Ibar 2 Mbar]

/-- Pullback covariant derivative of a section `Z` along `ι : M → Mbar` at `x : M` in direction
`v : TangentSpace I x`, computed in the canonical tangent-bundle trivialization at `ι x` via the
coordinate differential and the Christoffel map of `covBar`. -/
def pullbackCovDeriv
    (covBar : CovariantDerivative Ibar Ebar (fun y : Mbar ↦ TangentSpace Ibar y))
    (ι : M → Mbar) (Z : Π x : M, TangentSpace Ibar (ι x)) (x : M)
    (v : TangentSpace I x) : TangentSpace Ibar (ι x) :=
  let e := trivializationAt Ebar (TangentSpace Ibar) (ι x)
  e.symmL ℝ (ι x)
    (mvfderiv I (fun y ↦ e.continuousLinearMapAt ℝ (ι y) (Z y)) x v +
      christoffelMap (Module.finBasis ℝ Ebar)
        (covBar.isCovariantDerivativeOn (s := e.baseSet)) (ι x)
        (e.continuousLinearMapAt ℝ (ι x) (Z x))
        (mvfderiv I (extChartAt Ibar (ι x) ∘ ι) x v))

omit [IsManifold I 1 M] in
/-- Definitional unfolding formula for `pullbackCovDeriv`. -/
theorem pullbackCovDeriv_def
    (covBar : CovariantDerivative Ibar Ebar (fun y : Mbar ↦ TangentSpace Ibar y))
    (ι : M → Mbar) (Z : Π x : M, TangentSpace Ibar (ι x)) (x : M)
    (v : TangentSpace I x) :
    pullbackCovDeriv covBar ι Z x v =
      (trivializationAt Ebar (TangentSpace Ibar) (ι x)).symmL ℝ (ι x)
        (mvfderiv I (fun y ↦
            (trivializationAt Ebar (TangentSpace Ibar) (ι x)).continuousLinearMapAt ℝ
              (ι y) (Z y)) x v +
          christoffelMap (Module.finBasis ℝ Ebar)
            (covBar.isCovariantDerivativeOn
              (s := (trivializationAt Ebar (TangentSpace Ibar) (ι x)).baseSet)) (ι x)
            ((trivializationAt Ebar (TangentSpace Ibar) (ι x)).continuousLinearMapAt ℝ
              (ι x) (Z x))
            (mvfderiv I (extChartAt Ibar (ι x) ∘ ι) x v)) := by
  rfl

omit [IsManifold I 1 M] [FiniteDimensional ℝ Ebar] in
private theorem mdifferentiableAt_pullbackCoord
    {ι : M → Mbar} {Z : Π x : M, TangentSpace Ibar (ι x)} {x : M}
    (hZ : MDiffAt (fun y ↦ TotalSpace.mk' Ebar (ι y) (Z y)) x) :
    MDifferentiableAt I 𝓘(ℝ, Ebar)
      (fun y ↦ (trivializationAt Ebar (TangentSpace Ibar) (ι x)).continuousLinearMapAt ℝ
        (ι y) (Z y)) x := by
  let e := trivializationAt Ebar (TangentSpace Ibar) (ι x)
  have hx : ι x ∈ e.baseSet :=
    FiberBundle.mem_baseSet_trivializationAt Ebar (TangentSpace Ibar) (ι x)
  have hι : MDifferentiableAt I Ibar ι x :=
    ((contMDiff_proj (TangentSpace Ibar)).mdifferentiableAt one_ne_zero).comp x hZ
  have he_md : MDifferentiableAt (Ibar.prod 𝓘(ℝ, Ebar)) (Ibar.prod 𝓘(ℝ, Ebar)) e
      (TotalSpace.mk' Ebar (ι x) (Z x)) :=
    ((e.contMDiffOn (n := 1)).mdifferentiableOn one_ne_zero).mdifferentiableAt
      (e.open_source.mem_nhds ((e.coe_mem_source).2 hx))
  have htot : MDifferentiableAt I 𝓘(ℝ, Ebar)
      (fun y ↦ (e (TotalSpace.mk' Ebar (ι y) (Z y))).2) x :=
    mdifferentiableAt_snd.comp x (he_md.comp x hZ)
  have hev : ∀ᶠ y in 𝓝 x, ι y ∈ e.baseSet :=
    hι.continuousAt.preimage_mem_nhds (e.open_baseSet.mem_nhds hx)
  refine htot.congr_of_eventuallyEq (hev.mono fun y hy ↦ ?_)
  exact e.continuousLinearMapAt_apply_of_mem ℝ hy (Z y)

omit [IsManifold I 1 M] [FiniteDimensional ℝ Ebar] in
private theorem mvfderiv_extChartAt_comp_eq
    {ι : M → Mbar} {x : M} (hι : MDifferentiableAt I Ibar ι x) (v : TangentSpace I x) :
    mvfderiv I (extChartAt Ibar (ι x) ∘ ι) x v =
      (trivializationAt Ebar (TangentSpace Ibar) (ι x)).continuousLinearMapAt ℝ (ι x)
        (mfderiv I Ibar ι x v) := by
  have hx : ι x ∈ (chartAt Hbar (ι x)).source := mem_chart_source Hbar (ι x)
  have hchart : MDifferentiableAt Ibar 𝓘(ℝ, Ebar) (extChartAt Ibar (ι x)) (ι x) :=
    mdifferentiableAt_extChartAt (by simp [hx])
  rw [mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, mfderiv_comp x hchart hι,
    ContinuousLinearMap.comp_apply, TangentBundle.continuousLinearMapAt_trivializationAt hx]
  rfl

omit [IsManifold I 1 M] in
/-- Additivity of `pullbackCovDeriv` in the section along `ι`. -/
theorem pullbackCovDeriv_add
    (covBar : CovariantDerivative Ibar Ebar (fun y : Mbar ↦ TangentSpace Ibar y))
    {ι : M → Mbar} {Z₁ Z₂ : Π x : M, TangentSpace Ibar (ι x)} {x : M}
    (hZ₁ : MDiffAt (fun y ↦ TotalSpace.mk' Ebar (ι y) (Z₁ y)) x)
    (hZ₂ : MDiffAt (fun y ↦ TotalSpace.mk' Ebar (ι y) (Z₂ y)) x)
    (v : TangentSpace I x) :
    pullbackCovDeriv covBar ι (fun y ↦ Z₁ y + Z₂ y) x v =
      pullbackCovDeriv covBar ι Z₁ x v + pullbackCovDeriv covBar ι Z₂ x v := by
  let e := trivializationAt Ebar (TangentSpace Ibar) (ι x)
  have hc₁ := mdifferentiableAt_pullbackCoord hZ₁
  have hc₂ := mdifferentiableAt_pullbackCoord hZ₂
  have hsplit : (fun y ↦ e.continuousLinearMapAt ℝ (ι y) (Z₁ y + Z₂ y)) =
      (fun y ↦ e.continuousLinearMapAt ℝ (ι y) (Z₁ y)) +
        (fun y ↦ e.continuousLinearMapAt ℝ (ι y) (Z₂ y)) := by
    ext y; exact map_add _ _ _
  rw [pullbackCovDeriv_def, pullbackCovDeriv_def, pullbackCovDeriv_def]
  dsimp only [e] at hsplit hc₁ hc₂ ⊢
  rw [hsplit, mvfderiv_add hc₁ hc₂]
  simp only [map_add, add_apply]
  abel

omit [IsManifold I 1 M] in
/-- Subtraction law for `pullbackCovDeriv` in the section along `ι`. -/
theorem pullbackCovDeriv_sub
    (covBar : CovariantDerivative Ibar Ebar (fun y : Mbar ↦ TangentSpace Ibar y))
    {ι : M → Mbar} {Z₁ Z₂ : Π x : M, TangentSpace Ibar (ι x)} {x : M}
    (hZ₁ : MDiffAt (fun y ↦ TotalSpace.mk' Ebar (ι y) (Z₁ y)) x)
    (hZ₂ : MDiffAt (fun y ↦ TotalSpace.mk' Ebar (ι y) (Z₂ y)) x)
    (v : TangentSpace I x) :
    pullbackCovDeriv covBar ι (fun y ↦ Z₁ y - Z₂ y) x v =
      pullbackCovDeriv covBar ι Z₁ x v - pullbackCovDeriv covBar ι Z₂ x v := by
  let e := trivializationAt Ebar (TangentSpace Ibar) (ι x)
  have hc₁ := mdifferentiableAt_pullbackCoord hZ₁
  have hc₂ := mdifferentiableAt_pullbackCoord hZ₂
  have hsplit : (fun y ↦ e.continuousLinearMapAt ℝ (ι y) (Z₁ y - Z₂ y)) =
      (fun y ↦ e.continuousLinearMapAt ℝ (ι y) (Z₁ y)) -
        (fun y ↦ e.continuousLinearMapAt ℝ (ι y) (Z₂ y)) := by
    ext y; exact map_sub _ _ _
  rw [pullbackCovDeriv_def, pullbackCovDeriv_def, pullbackCovDeriv_def]
  dsimp only [e] at hsplit hc₁ hc₂ ⊢
  rw [hsplit, mvfderiv_sub hc₁ hc₂]
  simp only [map_sub, map_add, sub_apply]
  abel

omit [IsManifold I 1 M] in
/-- Scalar Leibniz rule for `pullbackCovDeriv`. -/
theorem pullbackCovDeriv_smul
    (covBar : CovariantDerivative Ibar Ebar (fun y : Mbar ↦ TangentSpace Ibar y))
    {ι : M → Mbar} {f : M → ℝ} {Z : Π x : M, TangentSpace Ibar (ι x)} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ) f x)
    (hZ : MDiffAt (fun y ↦ TotalSpace.mk' Ebar (ι y) (Z y)) x)
    (v : TangentSpace I x) :
    pullbackCovDeriv covBar ι (fun y ↦ f y • Z y) x v =
      mvfderiv I f x v • Z x + f x • pullbackCovDeriv covBar ι Z x v := by
  let e := trivializationAt Ebar (TangentSpace Ibar) (ι x)
  have hc := mdifferentiableAt_pullbackCoord hZ
  have hsplit : (fun y ↦ e.continuousLinearMapAt ℝ (ι y) (f y • Z y)) =
      f • (fun y ↦ e.continuousLinearMapAt ℝ (ι y) (Z y)) := by
    ext y; exact map_smul _ _ _
  rw [pullbackCovDeriv_def, pullbackCovDeriv_def]
  dsimp only [e] at hsplit hc ⊢
  rw [hsplit, mvfderiv_smul hf hc]
  simp only [map_add, map_smul, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    (trivializationAt Ebar (TangentSpace Ibar) (ι x)).symmL_continuousLinearMapAt (R := ℝ)
      (FiberBundle.mem_baseSet_trivializationAt Ebar (TangentSpace Ibar) (ι x)) (Z x)]
  rw [smul_add]; abel

omit [IsManifold I 1 M] in
/-- Constant scalar homogeneity of `pullbackCovDeriv`. -/
@[simp]
theorem pullbackCovDeriv_const_smul
    (covBar : CovariantDerivative Ibar Ebar (fun y : Mbar ↦ TangentSpace Ibar y))
    (ι : M → Mbar) (c : ℝ) (Z : Π x : M, TangentSpace Ibar (ι x)) (x : M)
    (v : TangentSpace I x) :
    pullbackCovDeriv covBar ι (fun y ↦ c • Z y) x v =
      c • pullbackCovDeriv covBar ι Z x v := by
  let e := trivializationAt Ebar (TangentSpace Ibar) (ι x)
  let g : M → Ebar := fun y ↦ e.continuousLinearMapAt ℝ (ι y) (Z y)
  have hsplit : (fun y ↦ e.continuousLinearMapAt ℝ (ι y) (c • Z y)) = fun y ↦ c • g y := by
    ext y; exact map_smul _ _ _
  rw [pullbackCovDeriv_def, pullbackCovDeriv_def]
  change e.symmL ℝ (ι x) (mvfderiv I (fun y ↦ e.continuousLinearMapAt ℝ (ι y) (c • Z y)) x v +
      christoffelMap (Module.finBasis ℝ Ebar) (covBar.isCovariantDerivativeOn (s := e.baseSet))
        (ι x) (e.continuousLinearMapAt ℝ (ι x) (c • Z x))
        (mvfderiv I (extChartAt Ibar (ι x) ∘ ι) x v)) =
    c • e.symmL ℝ (ι x) (mvfderiv I g x v +
      christoffelMap (Module.finBasis ℝ Ebar) (covBar.isCovariantDerivativeOn (s := e.baseSet))
        (ι x) (e.continuousLinearMapAt ℝ (ι x) (Z x))
        (mvfderiv I (extChartAt Ibar (ι x) ∘ ι) x v))
  rw [hsplit, mvfderiv_fun_const_smul c]
  simp only [smul_apply, map_smul, map_add, ← smul_add]

omit [IsManifold I 1 M] in
/-- `pullbackCovDeriv` vanishes on the zero section along `ι`. -/
@[simp]
theorem pullbackCovDeriv_zero
    (covBar : CovariantDerivative Ibar Ebar (fun y : Mbar ↦ TangentSpace Ibar y))
    (ι : M → Mbar) (x : M) (v : TangentSpace I x) :
    pullbackCovDeriv covBar ι (fun _ : M ↦ (0 : TangentSpace Ibar (ι _))) x v = 0 := by
  simpa using pullbackCovDeriv_const_smul covBar ι 0
    (fun _ : M ↦ (0 : TangentSpace Ibar (ι _))) x v

omit [IsManifold I 1 M] in
/-- Additivity of `pullbackCovDeriv` in the tangent direction `u : TangentSpace I x`. -/
theorem pullbackCovDeriv_map_add
    (covBar : CovariantDerivative Ibar Ebar (fun y : Mbar ↦ TangentSpace Ibar y))
    (ι : M → Mbar) (Z : Π x : M, TangentSpace Ibar (ι x)) (x : M)
    (u₁ u₂ : TangentSpace I x) :
    pullbackCovDeriv covBar ι Z x (u₁ + u₂) =
      pullbackCovDeriv covBar ι Z x u₁ + pullbackCovDeriv covBar ι Z x u₂ := by
  simp only [pullbackCovDeriv_def, map_add]; abel

omit [IsManifold I 1 M] in
/-- Real homogeneity of `pullbackCovDeriv` in the tangent direction `u : TangentSpace I x`. -/
theorem pullbackCovDeriv_map_smul
    (covBar : CovariantDerivative Ibar Ebar (fun y : Mbar ↦ TangentSpace Ibar y))
    (ι : M → Mbar) (Z : Π x : M, TangentSpace Ibar (ι x)) (x : M)
    (c : ℝ) (u : TangentSpace I x) :
    pullbackCovDeriv covBar ι Z x (c • u) =
      c • pullbackCovDeriv covBar ι Z x u := by
  simp only [pullbackCovDeriv_def, map_smul, ← smul_add]

omit [IsManifold I 1 M] in
/-- Agreement of `pullbackCovDeriv` with the ambient covariant derivative on pulled-back vector
fields: `(ι^* ∇̄)_v (W ∘ ι) = ∇̄_{dι_x(v)} W`. -/
theorem pullbackCovDeriv_comp_eq
    (covBar : CovariantDerivative Ibar Ebar (fun y : Mbar ↦ TangentSpace Ibar y))
    {ι : M → Mbar} {W : Π z : Mbar, TangentSpace Ibar z} {x : M}
    (hι : MDifferentiableAt I Ibar ι x) (hW : MDiffAt (T% W) (ι x))
    (v : TangentSpace I x) :
    pullbackCovDeriv covBar ι (fun y ↦ W (ι y)) x v = covBar W (ι x) (mfderiv I Ibar ι x v) := by
  let e := trivializationAt Ebar (TangentSpace Ibar) (ι x)
  let bBar := Module.finBasis ℝ Ebar
  have hx : ι x ∈ e.baseSet :=
    FiberBundle.mem_baseSet_trivializationAt Ebar (TangentSpace Ibar) (ι x)
  let hcovBar := covBar.isCovariantDerivativeOn (s := e.baseSet)
  let σ : Fin (Module.finrank ℝ Ebar) → Mbar → ℝ :=
    fun i ↦ LinearMap.piApply (e.localFrameCoeff Ibar bBar i) W
  have hread : ∀ z ∈ e.baseSet, e.continuousLinearMapAt ℝ z (W z) = ∑ i, σ i z • bBar i := by
    intro z hzb
    rw [e.eq_sum_localFrameCoeff_smul (I := Ibar) (b := bBar) (s := W) hzb, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [map_smul, continuousLinearMapAt_localFrame bBar hzb i]
      simp only [σ, LinearMap.piApply_apply_apply]
  have hcoeff : ∀ i, MDifferentiableAt Ibar 𝓘(ℝ) (σ i) (ι x) := fun i ↦
    mdifferentiableAt_localFrameCoeff bBar hx hW i
  have hbase : ∀ᶠ y in 𝓝 x, ι y ∈ e.baseSet :=
    hι.continuousAt.preimage_mem_nhds (e.open_baseSet.mem_nhds hx)
  have heq : (fun y ↦ e.continuousLinearMapAt ℝ (ι y) (W (ι y))) =ᶠ[𝓝 x]
      fun y ↦ ∑ i, σ i (ι y) • bBar i :=
    hbase.mono fun y hy ↦ hread (ι y) hy
  have hterm_md (i : Fin (Module.finrank ℝ Ebar)) :
      MDifferentiableAt I 𝓘(ℝ, Ebar) (fun y ↦ σ i (ι y) • bBar i) x :=
    ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (bBar i)).mdifferentiableAt.comp x
      ((hcoeff i).comp x hι))
  have hsum_diff : ∀ s : Finset (Fin (Module.finrank ℝ Ebar)),
      MDifferentiableAt I 𝓘(ℝ, Ebar) (fun y ↦ ∑ i ∈ s, σ i (ι y) • bBar i) x := by
    intro s; induction s using Finset.induction_on with
    | empty => simpa using mdifferentiableAt_const
    | @insert i s hi ih => simp only [Finset.sum_insert hi]; exact (hterm_md i).add ih
  have hsum_mvf : mvfderiv I (fun y ↦ ∑ i, σ i (ι y) • bBar i) x v =
      ∑ i, mvfderiv Ibar (σ i) (ι x) (mfderiv I Ibar ι x v) • bBar i := by
    have hfun : (fun y ↦ ∑ i, σ i (ι y) • bBar i) =
        ∑ i : Fin (Module.finrank ℝ Ebar), fun y ↦ σ i (ι y) • bBar i := by
      ext y; simp [Finset.sum_apply]
    rw [hfun]
    have hterm (i : Fin (Module.finrank ℝ Ebar)) :
        mvfderiv I (fun y ↦ σ i (ι y) • bBar i) x v =
          mvfderiv Ibar (σ i) (ι x) (mfderiv I Ibar ι x v) • bBar i := by
      let L : ℝ →L[ℝ] Ebar := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (bBar i)
      have hL : (fun y ↦ σ i (ι y) • bBar i) = L ∘ (σ i ∘ ι) := by ext y; simp [L]
      rw [hL, L.mvfderiv_comp_apply ((hcoeff i).comp x hι), mvfderiv_comp_apply x (hcoeff i) hι v]
      simp [L]
    have hfin (s : Finset (Fin (Module.finrank ℝ Ebar))) :
        mvfderiv I (∑ i ∈ s, fun y ↦ σ i (ι y) • bBar i) x v =
          ∑ i ∈ s, mvfderiv I (fun y ↦ σ i (ι y) • bBar i) x v := by
      classical
      induction s using Finset.induction_on with
      | empty => simp only [Finset.sum_empty, mvfderiv_zero, zero_apply]
      | @insert i s hi ih =>
        rw [Finset.sum_insert hi, Finset.sum_insert hi,
          mvfderiv_add (hterm_md i) (by
            have : (∑ j ∈ s, fun y ↦ σ j (ι y) • bBar j) =
                fun y ↦ ∑ j ∈ s, σ j (ι y) • bBar j := by ext y; simp [Finset.sum_apply]
            rw [this]; exact hsum_diff s), add_apply, ih]
    rw [hfin Finset.univ]; exact Finset.sum_congr rfl fun i _ ↦ hterm i
  have h1 : e.symmL ℝ (ι x) (mvfderiv I (fun y ↦ e.continuousLinearMapAt ℝ (ι y) (W (ι y))) x v) =
      frameCovariantDerivative Ibar bBar e W (ι x) (mfderiv I Ibar ι x v) := by
    rw [heq.mvfderiv_eq, hsum_mvf, map_sum, frameCovariantDerivative_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, symmL_basis_eq_localFrame bBar i]
  have h2 : e.symmL ℝ (ι x) (christoffelMap bBar hcovBar (ι x)
      (e.continuousLinearMapAt ℝ (ι x) (W (ι x)))
      (mvfderiv I (extChartAt Ibar (ι x) ∘ ι) x v)) =
      christoffelForm bBar hcovBar (ι x) (W (ι x)) (mfderiv I Ibar ι x v) := by
    rw [mvfderiv_extChartAt_comp_eq hι v, christoffelMap_apply bBar hcovBar,
      e.symmL_continuousLinearMapAt (R := ℝ) hx, e.symmL_continuousLinearMapAt (R := ℝ) hx,
      e.symmL_continuousLinearMapAt (R := ℝ) hx]
  rw [pullbackCovDeriv_def]; change e.symmL ℝ (ι x) _ = _
  rw [map_add, h1, h2, covariantDerivative_eq_add_christoffelForm bBar hcovBar hx hW, add_apply]

/-- Torsion-free symmetry of the pullback covariant derivative: when `covBar` is torsion-free and
`ι` is `C²` at `x`, `(ι^* ∇̄)_{X_x} (dι(Y)) - (ι^* ∇̄)_{Y_x} (dι(X)) = dι_x([X, Y]_x)`. -/
theorem pullbackCovDeriv_mfderiv_sub_swap_eq_mlieBracket
    [FiniteDimensional ℝ E] [IsManifold I 2 M] [IsManifold Ibar (minSmoothness ℝ 2) Mbar]
    {covBar : CovariantDerivative Ibar Ebar (fun y : Mbar ↦ TangentSpace Ibar y)}
    (hcovBar : covBar.IsTorsionFree) {ι : M → Mbar} {x : M}
    (hι : ContMDiffAt I Ibar 2 ι x)
    {X Y : Π y : M, TangentSpace I y}
    (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) :
    pullbackCovDeriv covBar ι (fun y ↦ mfderiv I Ibar ι y (Y y)) x (X x) -
      pullbackCovDeriv covBar ι (fun y ↦ mfderiv I Ibar ι y (X y)) x (Y x) =
        mfderiv I Ibar ι x (mlieBracket I X Y x) := by
  have : IsManifold I (minSmoothness ℝ 2) M := by
    rw [minSmoothness_of_isRCLikeNormedField]; infer_instance
  have hn : minSmoothness ℝ 2 ≤ (2 : ℕ∞ω) := by simp [minSmoothness_of_isRCLikeNormedField]
  let e := trivializationAt Ebar (TangentSpace Ibar) (ι x)
  let bBar := Module.finBasis ℝ Ebar
  let hcovBarOn := covBar.isCovariantDerivativeOn (s := e.baseSet)
  let f : M → Ebar := extChartAt Ibar (ι x) ∘ ι
  have hx : ι x ∈ (chartAt Hbar (ι x)).source := mem_chart_source Hbar (ι x)
  have hf_cmd : ContMDiffAt I 𝓘(ℝ, Ebar) 2 f x :=
    (contMDiffAt_extChartAt' (by simp [hx])).comp x hι
  have hι_md : MDifferentiableAt I Ibar ι x := hι.mdifferentiableAt (by norm_num)
  have hev : ∀ᶠ y in 𝓝 x, ι y ∈ (chartAt Hbar (ι x)).source :=
    hι_md.continuousAt.preimage_mem_nhds (chart_source_mem_nhds Hbar (ι x))
  obtain ⟨u, hu, hfu⟩ := (contMDiffAt_iff_contMDiffOn_nhds (by simp)).1 hι
  rw [mem_nhds_iff] at hu
  obtain ⟨v₀, hv₀u, hv₀_open, hxv₀⟩ := hu
  have hcoord_eq (Z : Π y : M, TangentSpace I y) :
      (fun y ↦ e.continuousLinearMapAt ℝ (ι y) (mfderiv I Ibar ι y (Z y))) =ᶠ[𝓝 x]
        fun y ↦ mvfderiv I f y (Z y) := by
    filter_upwards [hev, hv₀_open.mem_nhds hxv₀] with y hy hyv₀
    have hιy : MDifferentiableAt I Ibar ι y :=
      (hfu.mdifferentiableOn (by norm_num)).mdifferentiableAt
        (Filter.mem_of_superset (hv₀_open.mem_nhds hyv₀) hv₀u)
    have hchart : MDifferentiableAt Ibar 𝓘(ℝ, Ebar) (extChartAt Ibar (ι x)) (ι y) :=
      mdifferentiableAt_extChartAt (by simpa using hy)
    rw [mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, mfderiv_comp y hchart hιy,
      ContinuousLinearMap.comp_apply, TangentBundle.continuousLinearMapAt_trivializationAt hy]
    rfl
  have hΓ : christoffelMap bBar hcovBarOn (ι x)
      (e.continuousLinearMapAt ℝ (ι x) (mfderiv I Ibar ι x (Y x)))
      (mvfderiv I f x (X x)) =
      christoffelMap bBar hcovBarOn (ι x)
      (e.continuousLinearMapAt ℝ (ι x) (mfderiv I Ibar ι x (X x)))
      (mvfderiv I f x (Y x)) := by
    rw [mvfderiv_extChartAt_comp_eq hι_md (X x), mvfderiv_extChartAt_comp_eq hι_md (Y x)]
    exact christoffelMap_comm hcovBar bBar (ι x) (mem_extChartAt_source (ι x)) _ _
  have hbracket : mvfderiv I (fun y ↦ mvfderiv I f y (Y y)) x (X x) -
      mvfderiv I (fun y ↦ mvfderiv I f y (X y)) x (Y x) =
      e.continuousLinearMapAt ℝ (ι x) (mfderiv I Ibar ι x (mlieBracket I X Y x)) := by
    rw [← mvfderiv_mlieBracket hf_cmd hn hX hY, mvfderiv_extChartAt_comp_eq hι_md]
  rw [pullbackCovDeriv_def, pullbackCovDeriv_def]
  change e.symmL ℝ (ι x) _ - e.symmL ℝ (ι x) _ = _
  rw [← map_sub, (hcoord_eq Y).mvfderiv_eq, (hcoord_eq X).mvfderiv_eq,
    hΓ, add_sub_add_right_eq_sub, hbracket,
    e.symmL_continuousLinearMapAt (R := ℝ)
      (FiberBundle.mem_baseSet_trivializationAt Ebar (TangentSpace Ibar) (ι x))]

omit [IsManifold I 1 M] in
private theorem mvfderiv_clm_apply {F₁ F₂ : Type*}
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    {c : M → F₁ →L[ℝ] F₂} {u : M → F₁} {x : M}
    (hc : MDifferentiableAt I 𝓘(ℝ, F₁ →L[ℝ] F₂) c x)
    (hu : MDifferentiableAt I 𝓘(ℝ, F₁) u x) (v : TangentSpace I x) :
    mvfderiv I (fun y ↦ c y (u y)) x v = mvfderiv I c x v (u x) + c x (mvfderiv I u x v) := by
  let vv : TangentSpace (I.prod I) (x, x) := (v, v)
  have hprod : MDifferentiableAt (I.prod I) 𝓘(ℝ, F₂) (fun q : M × M ↦ c q.1 (u q.2)) (x, x) :=
    (hc.comp (x, x) mdifferentiableAt_fst).clm_apply (hu.comp (x, x) mdifferentiableAt_snd)
  have hcomp := mvfderiv_comp_apply x hprod (f := fun y : M ↦ (y, y))
    (mdifferentiableAt_id.prodMk mdifferentiableAt_id) v
  have hdiag : mfderiv I (I.prod I) (fun y : M ↦ (y, y)) x v = vv := by
    have h := mfderiv_prodMk (I := I) (I' := I) (I'' := I)
      (f := fun y : M ↦ y) (g := fun y : M ↦ y) (x := x) mdifferentiableAt_id mdifferentiableAt_id
    have hv := DFunLike.congr_fun h v
    change mfderiv I (I.prod I) (fun y : M ↦ (y, y)) x v = vv
    rw [hv]
    change (mfderiv I I id x v, mfderiv I I id x v) = (v, v)
    rw [mfderiv_id]
    rfl
  have hprod_apply : mvfderiv (I.prod I) (fun q : M × M ↦ c q.1 (u q.2)) (x, x) vv =
      mvfderiv I c x v (u x) + c x (mvfderiv I u x v) := by
    have h1 := TauCeti.mvfderiv_clm_apply_const hc (u x) v
    have h2 := (c x).mvfderiv_comp_apply hu v
    rw [hprod.mvfderiv_prod_eq_add_apply (v := vv)]
    dsimp only [vv]
    rw [h1]
    change ((d% c x) v) (u x) + mvfderiv I (⇑(c x) ∘ u) x v =
      ((d% c x) v) (u x) + (c x) ((d% u x) v)
    rw [h2]
  rw [hdiag, hprod_apply] at hcomp
  exact hcomp

omit [IsManifold I 1 M] in
/-- Conjugacy product rule along a map: if `covBar` and `covBarStar` are `gbar`-conjugate, then
`v(gbar(Z₁, Z₂)) = gbar((ι^* ∇̄)_v Z₁, Z₂) + gbar(Z₁, (ι^* ∇̄^*)_v Z₂)`. -/
theorem mvfderiv_apply_pullback_eq_of_areConjugateConnections
    [IsManifold Ibar ∞ Mbar]
    {gbar : ContMDiffNondegenerateMetric (I := Ibar) (M := Mbar)}
    {covBar covBarStar : CovariantDerivative Ibar Ebar (fun y : Mbar ↦ TangentSpace Ibar y)}
    (hgbar : gbar.AreConjugateConnections covBar covBarStar)
    {ι : M → Mbar} {Z₁ Z₂ : Π x : M, TangentSpace Ibar (ι x)} {x : M}
    (hZ₁ : MDiffAt (fun y ↦ TotalSpace.mk' Ebar (ι y) (Z₁ y)) x)
    (hZ₂ : MDiffAt (fun y ↦ TotalSpace.mk' Ebar (ι y) (Z₂ y)) x)
    (v : TangentSpace I x) :
    mvfderiv I (fun y ↦ gbar (ι y) (Z₁ y) (Z₂ y)) x v =
      gbar (ι x) (pullbackCovDeriv covBar ι Z₁ x v) (Z₂ x) +
        gbar (ι x) (Z₁ x) (pullbackCovDeriv covBarStar ι Z₂ x v) := by
  let e := trivializationAt Ebar (TangentSpace Ibar) (ι x)
  let bBar := Module.finBasis ℝ Ebar
  have hx : ι x ∈ e.baseSet :=
    FiberBundle.mem_baseSet_trivializationAt Ebar (TangentSpace Ibar) (ι x)
  have hι : MDifferentiableAt I Ibar ι x :=
    ((contMDiff_proj (TangentSpace Ibar)).mdifferentiableAt one_ne_zero).comp x hZ₁
  let z₁ : M → Ebar := fun y ↦ e.continuousLinearMapAt ℝ (ι y) (Z₁ y)
  let z₂ : M → Ebar := fun y ↦ e.continuousLinearMapAt ℝ (ι y) (Z₂ y)
  have hz₁ : MDifferentiableAt I 𝓘(ℝ, Ebar) z₁ x := mdifferentiableAt_pullbackCoord hZ₁
  have hz₂ : MDifferentiableAt I 𝓘(ℝ, Ebar) z₂ x := mdifferentiableAt_pullbackCoord hZ₂
  let W₁ : Π p : Mbar, TangentSpace Ibar p := fun p ↦ e.symm p (z₁ x)
  let W₂ : Π p : Mbar, TangentSpace Ibar p := fun p ↦ e.symm p (z₂ x)
  have hW₁ : MDiffAt (T% W₁) (ι x) :=
    TangentBundle.mdifferentiableAt_trivializationAt_symm_apply (ι x) (z₁ x)
  have hW₂ : MDiffAt (T% W₂) (ι x) :=
    TangentBundle.mdifferentiableAt_trivializationAt_symm_apply (ι x) (z₂ x)
  have hW₁_at : W₁ (ι x) = Z₁ x := by
    simp only [W₁, z₁, ← e.symmL_apply (R := ℝ) hx, e.symmL_continuousLinearMapAt (R := ℝ) hx]
  have hW₂_at : W₂ (ι x) = Z₂ x := by
    simp only [W₂, z₂, ← e.symmL_apply (R := ℝ) hx, e.symmL_continuousLinearMapAt (R := ℝ) hx]
  have hcovW₁ : covBar W₁ (ι x) (mfderiv I Ibar ι x v) =
      e.symmL ℝ (ι x) (christoffelMap bBar (covBar.isCovariantDerivativeOn (s := e.baseSet))
        (ι x) (z₁ x) (mvfderiv I (extChartAt Ibar (ι x) ∘ ι) x v)) := by
    rw [mvfderiv_extChartAt_comp_eq hι v]
    have h := covariantDerivative_symm_apply_symm bBar
      (covBar.isCovariantDerivativeOn (s := e.baseSet)) hx (z₁ x)
      (e.continuousLinearMapAt ℝ (ι x) (mfderiv I Ibar ι x v))
    simpa only [W₁, ← e.symmL_apply (R := ℝ) hx, e.symmL_continuousLinearMapAt (R := ℝ) hx] using h
  have hcovW₂ : covBarStar W₂ (ι x) (mfderiv I Ibar ι x v) =
      e.symmL ℝ (ι x) (christoffelMap bBar (covBarStar.isCovariantDerivativeOn (s := e.baseSet))
        (ι x) (z₂ x) (mvfderiv I (extChartAt Ibar (ι x) ∘ ι) x v)) := by
    rw [mvfderiv_extChartAt_comp_eq hι v]
    have h := covariantDerivative_symm_apply_symm bBar
      (covBarStar.isCovariantDerivativeOn (s := e.baseSet)) hx (z₂ x)
      (e.continuousLinearMapAt ℝ (ι x) (mfderiv I Ibar ι x v))
    simpa only [W₂, ← e.symmL_apply (R := ℝ) hx, e.symmL_continuousLinearMapAt (R := ℝ) hx] using h
  have hev : ∀ᶠ y in 𝓝 x, ι y ∈ e.baseSet :=
    hι.continuousAt.preimage_mem_nhds (e.open_baseSet.mem_nhds hx)
  have hg_eq : (fun y ↦ gbar (ι y) (Z₁ y) (Z₂ y)) =ᶠ[𝓝 x]
      fun y ↦ gbar.inCoordinates (ι x) (ι y) (z₁ y) (z₂ y) := by
    filter_upwards [hev] with y hy
    rw [gbar.inCoordinates_apply (ι x) hy]
    change gbar (ι y) (Z₁ y) (Z₂ y) = gbar (ι y) (e.symm (ι y) (z₁ y)) (e.symm (ι y) (z₂ y))
    simp only [z₁, z₂, ← e.symmL_apply (R := ℝ) hy, e.symmL_continuousLinearMapAt (R := ℝ) hy]
  have hgW_eq : (fun p ↦ gbar p (W₁ p) (W₂ p)) =ᶠ[𝓝 (ι x)]
      fun p ↦ gbar.inCoordinates (ι x) p (z₁ x) (z₂ x) := by
    filter_upwards [e.open_baseSet.mem_nhds hx] with p hp
    rw [gbar.inCoordinates_apply (ι x) hp]
  let B : M → Ebar →L[ℝ] Ebar →L[ℝ] ℝ := fun y ↦ gbar.inCoordinates (ι x) (ι y)
  have hB : MDifferentiableAt I 𝓘(ℝ, Ebar →L[ℝ] Ebar →L[ℝ] ℝ) B x :=
    ((gbar.contMDiffAt_inCoordinates (ι x) hx).mdifferentiableAt (by simp)).comp x hι
  have hprod : mvfderiv I (fun y ↦ B y (z₁ y) (z₂ y)) x v =
      mvfderiv I B x v (z₁ x) (z₂ x) + B x (mvfderiv I z₁ x v) (z₂ x) +
        B x (z₁ x) (mvfderiv I z₂ x v) := by
    rw [mvfderiv_clm_apply (hB.clm_apply hz₁) hz₂ v, mvfderiv_clm_apply hB hz₁ v, add_apply]
  have hB_const : mvfderiv I B x v (z₁ x) (z₂ x) =
      gbar (ι x) (e.symmL ℝ (ι x) (christoffelMap bBar
        (covBar.isCovariantDerivativeOn (s := e.baseSet))
        (ι x) (z₁ x) (mvfderiv I (extChartAt Ibar (ι x) ∘ ι) x v))) (Z₂ x) +
      gbar (ι x) (Z₁ x) (e.symmL ℝ (ι x) (christoffelMap bBar
        (covBarStar.isCovariantDerivativeOn (s := e.baseSet))
        (ι x) (z₂ x) (mvfderiv I (extChartAt Ibar (ι x) ∘ ι) x v))) := by
    have hc1 : (fun y ↦ B y (z₁ x) (z₂ x)) =
        (fun p ↦ gbar.inCoordinates (ι x) p (z₁ x) (z₂ x)) ∘ ι := rfl
    have hc2 : MDifferentiableAt Ibar 𝓘(ℝ)
        (fun p ↦ gbar.inCoordinates (ι x) p (z₁ x) (z₂ x)) (ι x) :=
      (((gbar.contMDiffAt_inCoordinates (ι x) hx).mdifferentiableAt (by simp)).clm_apply
        mdifferentiableAt_const).clm_apply mdifferentiableAt_const
    have hconj := (TauCeti.Manifold.ContMDiffNondegenerateMetric.areConjugateConnections_iff
      gbar covBar covBarStar).mp hgbar hW₁ hW₂ (mfderiv I Ibar ι x v)
    rw [← TauCeti.mvfderiv_clm_apply_const hB (z₁ x) v,
      ← TauCeti.mvfderiv_clm_apply_const (hB.clm_apply mdifferentiableAt_const) (z₂ x) v,
      hc1, mvfderiv_comp_apply x hc2 hι v, ← hgW_eq.mvfderiv_eq,
      hconj, hW₁_at, hW₂_at, hcovW₁, hcovW₂]
  have h1 : B x (mvfderiv I z₁ x v) (z₂ x) =
      gbar (ι x) (e.symmL ℝ (ι x) (mvfderiv I z₁ x v)) (Z₂ x) := by
    rw [show B x = gbar.inCoordinates (ι x) (ι x) from rfl, gbar.inCoordinates_apply (ι x) hx]
    change gbar (ι x) (e.symm (ι x) (mvfderiv I z₁ x v)) (e.symm (ι x) (z₂ x)) = _
    simp only [z₂, ← e.symmL_apply (R := ℝ) hx, e.symmL_continuousLinearMapAt (R := ℝ) hx]
  have h2 : B x (z₁ x) (mvfderiv I z₂ x v) =
      gbar (ι x) (Z₁ x) (e.symmL ℝ (ι x) (mvfderiv I z₂ x v)) := by
    rw [show B x = gbar.inCoordinates (ι x) (ι x) from rfl, gbar.inCoordinates_apply (ι x) hx]
    change gbar (ι x) (e.symm (ι x) (z₁ x)) (e.symm (ι x) (mvfderiv I z₂ x v)) = _
    simp only [z₁, ← e.symmL_apply (R := ℝ) hx, e.symmL_continuousLinearMapAt (R := ℝ) hx]
  rw [hg_eq.mvfderiv_eq, hprod, hB_const, h1, h2, pullbackCovDeriv_def, pullbackCovDeriv_def]
  change _ = gbar (ι x) (e.symmL ℝ (ι x) _) (Z₂ x) + gbar (ι x) (Z₁ x) (e.symmL ℝ (ι x) _)
  simp only [map_add, add_apply]; ring

/-- Open-set `C^∞` smoothness of `pullbackCovDeriv`: if `covBar` is smooth and `ι`, `Z`, and `X`
are `C^∞` on an open set `U ⊆ M`, then `x ↦ (ι^* ∇̄)_{X x} Z` is `C^∞` on `U`. -/
theorem contMDiffOn_pullbackCovDeriv
    [IsManifold Ibar ∞ Mbar] [T2Space Mbar]
    {covBar : CovariantDerivative Ibar Ebar (fun y : Mbar ↦ TangentSpace Ibar y)}
    [covBar.ContMDiffCovariantDerivative ∞]
    {U : Set M} (hU : IsOpen U)
    {ι : M → Mbar} (hι : ContMDiffOn I Ibar ∞ ι U)
    {Z : Π x : M, TangentSpace Ibar (ι x)}
    (hZ : ContMDiffOn I (Ibar.prod 𝓘(ℝ, Ebar)) ∞
      (fun x ↦ TotalSpace.mk' Ebar (ι x) (Z x)) U)
    {X : Π x : M, TangentSpace I x} (hX : CMDiff[U] ∞ (T% X)) :
    ContMDiffOn I (Ibar.prod 𝓘(ℝ, Ebar)) ∞
      (fun x ↦ TotalSpace.mk' Ebar (ι x) (pullbackCovDeriv covBar ι Z x (X x))) U := by
  intro x₀ hx₀U
  refine ContMDiffAt.contMDiffWithinAt ?_
  let e₀ := trivializationAt Ebar (TangentSpace Ibar) (ι x₀)
  let bBar := Module.finBasis ℝ Ebar
  have hx₀ : ι x₀ ∈ e₀.baseSet :=
    FiberBundle.mem_baseSet_trivializationAt Ebar (TangentSpace Ibar) (ι x₀)
  let U₀ : Set M := U ∩ ι ⁻¹' e₀.baseSet
  have hU₀_open : IsOpen U₀ :=
    hι.continuousOn.isOpen_inter_preimage hU e₀.open_baseSet
  have hx₀U₀ : x₀ ∈ U₀ := ⟨hx₀U, hx₀⟩
  have hιU : ContMDiffOn I Ibar ∞ ι U₀ := hι.mono inter_subset_left
  have hZU : ContMDiffOn I (Ibar.prod 𝓘(ℝ, Ebar)) ∞
      (fun x ↦ TotalSpace.mk' Ebar (ι x) (Z x)) U₀ :=
    hZ.mono inter_subset_left
  have hXU : ContMDiffOn I I.tangent ∞ (T% X) U₀ := hX.mono inter_subset_left
  have hbaseU : ∀ y ∈ U₀, ι y ∈ e₀.baseSet := fun _ hy ↦ hy.2
  let c : Fin (Module.finrank ℝ Ebar) → M → ℝ :=
    fun i y ↦ e₀.localFrameCoeff Ibar bBar i (ι y) (Z y)
  have hc_cmd : ∀ i, ContMDiffOn I 𝓘(ℝ) ∞ (c i) U₀ := by
    intro i y hy
    have hZ_triv := ((e₀.contMDiffAt_iff (f := fun z ↦ TotalSpace.mk' Ebar (ι z) (Z z))
      ((e₀.coe_mem_source).2 (hbaseU y hy))).mp ((hZU y hy).contMDiffAt (hU₀_open.mem_nhds hy))).2
    have heq : c i =ᶠ[𝓝 y] fun z ↦ bBar.coord i (e₀ (TotalSpace.mk' Ebar (ι z) (Z z))).2 := by
      filter_upwards [hU₀_open.mem_nhds hy] with z hz
      have hcoeff_eq := e₀.localFrameCoeff_eq_coeff (I := Ibar) (b := bBar) (i := i)
        (s := extend Ebar (Z z)) (hbaseU z hz)
      simp only [extend_apply_self] at hcoeff_eq
      rw [show c i z = e₀.localFrameCoeff Ibar bBar i (ι z) (Z z) from rfl, hcoeff_eq,
        ← e₀.continuousLinearMapAt_apply_of_mem (R := ℝ) (hbaseU z hz) (Z z), ← Basis.coord_apply]
    exact (((bBar.coord i).toContinuousLinearMap.contMDiff.contMDiffAt.comp y
      hZ_triv).congr_of_eventuallyEq heq).contMDiffWithinAt
  have hframe_cmd : ∀ i, ContMDiffOn I (Ibar.prod 𝓘(ℝ, Ebar)) ∞
      (fun y ↦ TotalSpace.mk' Ebar (ι y) (e₀.localFrame (V := TangentSpace Ibar) bBar i (ι y)))
      U₀ := fun i ↦
    (e₀.contMDiffOn_localFrame_baseSet ∞ bBar i).comp hιU hbaseU
  have hcov_frame_cmd : ∀ i, ContMDiffOn I (Ibar.prod 𝓘(ℝ, Ebar)) ∞
      (fun y ↦ TotalSpace.mk' Ebar (ι y)
        (covBar (e₀.localFrame (V := TangentSpace Ibar) bBar i) (ι y)
          (mfderiv I Ibar ι y (X y)))) U₀ := by
    intro i
    have hcov_on : ContMDiffOn Ibar (Ibar.prod 𝓘(ℝ, Ebar →L[ℝ] Ebar)) ∞
        (fun z ↦ TotalSpace.mk' (Ebar →L[ℝ] Ebar)
          (E := fun z : Mbar ↦ TangentSpace Ibar z →L[ℝ] TangentSpace Ibar z) z
          (covBar (e₀.localFrame (V := TangentSpace Ibar) bBar i) z)) e₀.baseSet :=
      (CovariantDerivative.contMDiffCovariantDerivativeOn_of_isOpen covBar
        e₀.open_baseSet).contMDiff (e₀.contMDiffOn_localFrame_baseSet ∞ bBar i)
    have hcomp : ContMDiffOn I (Ibar.prod 𝓘(ℝ, Ebar →L[ℝ] Ebar)) ∞
        (fun y ↦ TotalSpace.mk' (Ebar →L[ℝ] Ebar)
          (E := fun z : Mbar ↦ TangentSpace Ibar z →L[ℝ] TangentSpace Ibar z) (ι y)
          (covBar (e₀.localFrame (V := TangentSpace Ibar) bBar i) (ι y))) U₀ :=
      hcov_on.comp hιU hbaseU
    have hdιX : ContMDiffOn I (Ibar.prod 𝓘(ℝ, Ebar)) ∞
        (fun y ↦ TotalSpace.mk' Ebar (ι y) (mfderiv I Ibar ι y (X y))) U₀ := by
      intro y hy
      have hι_at : ContMDiffAt I Ibar ∞ ι y := (hιU y hy).contMDiffAt (hU₀_open.mem_nhds hy)
      have hX_at : ContMDiffAt I I.tangent ∞ (T% X) y :=
        (hXU y hy).contMDiffAt (hU₀_open.mem_nhds hy)
      exact ((hι_at.contMDiffAt_tangentMap (X := T% X y) le_rfl).comp y hX_at).contMDiffWithinAt
    exact hcomp.clm_bundle_apply hdιX
  have hsum_cmd : ContMDiffOn I (Ibar.prod 𝓘(ℝ, Ebar)) ∞
      (fun y ↦ TotalSpace.mk' Ebar (ι y)
        (∑ i, (mvfderiv I (c i) y (X y) • e₀.localFrame (V := TangentSpace Ibar) bBar i (ι y) +
          c i y • covBar (e₀.localFrame (V := TangentSpace Ibar) bBar i) (ι y)
            (mfderiv I Ibar ι y (X y))))) U₀ := by
    intro y hy
    refine ContMDiffAt.contMDiffWithinAt ?_
    rw [e₀.contMDiffAt_iff (f := fun z ↦ TotalSpace.mk' Ebar (ι z)
      (∑ i, (mvfderiv I (c i) z (X z) • e₀.localFrame (V := TangentSpace Ibar) bBar i (ι z) +
        c i z • covBar (e₀.localFrame (V := TangentSpace Ibar) bBar i) (ι z)
          (mfderiv I Ibar ι z (X z))))) ((e₀.coe_mem_source).2 (hbaseU y hy))]
    refine ⟨(hιU y hy).contMDiffAt (hU₀_open.mem_nhds hy), ?_⟩
    have hcoord_sum :
        (fun z ↦ (e₀ (TotalSpace.mk' Ebar (ι z)
          (∑ i, (mvfderiv I (c i) z (X z) • e₀.localFrame (V := TangentSpace Ibar) bBar i (ι z) +
            c i z • covBar (e₀.localFrame (V := TangentSpace Ibar) bBar i) (ι z)
              (mfderiv I Ibar ι z (X z)))))).2) =ᶠ[𝓝 y]
        fun z ↦ ∑ i,
          (mvfderiv I (c i) z (X z) • (e₀ (TotalSpace.mk' Ebar (ι z)
              (e₀.localFrame (V := TangentSpace Ibar) bBar i (ι z)))).2 +
            c i z • (e₀ (TotalSpace.mk' Ebar (ι z)
              (covBar (e₀.localFrame (V := TangentSpace Ibar) bBar i) (ι z)
                (mfderiv I Ibar ι z (X z))))).2) := by
      filter_upwards [hU₀_open.mem_nhds hy] with z hz
      simp only [← e₀.continuousLinearMapAt_apply_of_mem (R := ℝ) (hbaseU z hz),
        map_sum, map_add, map_smul]
    refine ContMDiffAt.congr_of_eventuallyEq ?_ hcoord_sum
    refine ContMDiffAt.sum fun i _ ↦ ContMDiffAt.add ?_ ?_
    · have hd :=
        ((hc_cmd i).contMDiffOn_mvfderiv_apply hU₀_open hXU le_rfl y hy).contMDiffAt
          (hU₀_open.mem_nhds hy)
      have hf := ((e₀.contMDiffAt_iff (f := fun z ↦ TotalSpace.mk' Ebar (ι z)
        (e₀.localFrame (V := TangentSpace Ibar) bBar i (ι z)))
        ((e₀.coe_mem_source).2 (hbaseU y hy))).mp
        ((hframe_cmd i y hy).contMDiffAt (hU₀_open.mem_nhds hy))).2
      exact hd.smul hf
    · have hf := ((e₀.contMDiffAt_iff (f := fun z ↦ TotalSpace.mk' Ebar (ι z)
        (covBar (e₀.localFrame (V := TangentSpace Ibar) bBar i) (ι z)
          (mfderiv I Ibar ι z (X z))))
        ((e₀.coe_mem_source).2 (hbaseU y hy))).mp
        ((hcov_frame_cmd i y hy).contMDiffAt (hU₀_open.mem_nhds hy))).2
      exact ((hc_cmd i y hy).contMDiffAt (hU₀_open.mem_nhds hy)).smul hf
  refine (hsum_cmd.contMDiffAt (hU₀_open.mem_nhds hx₀U₀)).congr_of_eventuallyEq ?_
  filter_upwards [hU₀_open.mem_nhds hx₀U₀] with y hy
  refine congrArg (TotalSpace.mk' Ebar (ι y)) ?_
  have hι_c1 : ContMDiffAt I Ibar 1 ι y :=
    ((hιU y hy).contMDiffAt (hU₀_open.mem_nhds hy)).of_le (by simp)
  have hι_md : MDifferentiableAt I Ibar ι y := hι_c1.mdifferentiableAt one_ne_zero
  have hterm_coord (i : Fin (Module.finrank ℝ Ebar)) :
      ContMDiffAt I 𝓘(ℝ, Ebar) 1
        (fun z ↦ (e₀ (TotalSpace.mk' Ebar (ι z)
          (c i z • e₀.localFrame (V := TangentSpace Ibar) bBar i (ι z)))).2) y := by
    have hci_c1 : ContMDiffAt I 𝓘(ℝ) 1 (c i) y :=
      ((hc_cmd i).contMDiffAt (hU₀_open.mem_nhds hy)).of_le (by simp)
    have hfi_c1 : ContMDiffAt Ibar (Ibar.prod 𝓘(ℝ, Ebar)) 1
        (T% (e₀.localFrame (V := TangentSpace Ibar) bBar i)) (ι y) :=
      ((e₀.contMDiffOn_localFrame_baseSet ∞ bBar i).contMDiffAt
        (e₀.open_baseSet.mem_nhds (hbaseU y hy))).of_le (by simp)
    have hfi_pull_c1 : ContMDiffAt I (Ibar.prod 𝓘(ℝ, Ebar)) 1
        (fun z ↦ TotalSpace.mk' Ebar (ι z)
          (e₀.localFrame (V := TangentSpace Ibar) bBar i (ι z))) y :=
      hfi_c1.comp y hι_c1
    have htot := ((e₀.contMDiffAt_iff (n := 1)
      (f := fun z ↦ TotalSpace.mk' Ebar (ι z)
        (e₀.localFrame (V := TangentSpace Ibar) bBar i (ι z)))
      ((e₀.coe_mem_source).2 (hbaseU y hy))).mp hfi_pull_c1).2
    refine (hci_c1.smul htot).congr_of_eventuallyEq ?_
    filter_upwards [hU₀_open.mem_nhds hy] with z hz
    change (e₀ (TotalSpace.mk' Ebar (ι z)
        (c i z • e₀.localFrame (V := TangentSpace Ibar) bBar i (ι z)))).2 =
      c i z • (e₀ (TotalSpace.mk' Ebar (ι z)
        (e₀.localFrame (V := TangentSpace Ibar) bBar i (ι z)))).2
    simp only [← e₀.continuousLinearMapAt_apply_of_mem (R := ℝ) (hbaseU z hz), map_smul]
  have hterm_md (i : Fin (Module.finrank ℝ Ebar)) :
      MDiffAt (fun z ↦ TotalSpace.mk' Ebar (ι z)
        (c i z • e₀.localFrame (V := TangentSpace Ibar) bBar i (ι z))) y := by
    have hterm_c1 : ContMDiffAt I (Ibar.prod 𝓘(ℝ, Ebar)) 1
        (fun z ↦ TotalSpace.mk' Ebar (ι z)
          (c i z • e₀.localFrame (V := TangentSpace Ibar) bBar i (ι z))) y :=
      (e₀.contMDiffAt_iff (n := 1)
        (f := fun z ↦ TotalSpace.mk' Ebar (ι z)
          (c i z • e₀.localFrame (V := TangentSpace Ibar) bBar i (ι z)))
        ((e₀.coe_mem_source).2 (hbaseU y hy))).2 ⟨hι_c1, hterm_coord i⟩
    exact hterm_c1.mdifferentiableAt one_ne_zero
  have hZ_exp : ∀ᶠ z in 𝓝 y,
      Z z = ∑ i, c i z • e₀.localFrame (V := TangentSpace Ibar) bBar i (ι z) := by
    filter_upwards [hU₀_open.mem_nhds hy] with z hz
    simpa [extend_apply_self] using
      e₀.eq_sum_localFrameCoeff_smul (I := Ibar) (b := bBar) (s := extend Ebar (Z z))
        (hbaseU z hz)
  have hZ_sum_md : ∀ s : Finset (Fin (Module.finrank ℝ Ebar)),
      MDiffAt (fun z ↦ TotalSpace.mk' Ebar (ι z)
        (∑ i ∈ s, c i z • e₀.localFrame (V := TangentSpace Ibar) bBar i (ι z))) y := by
    intro s
    have hsum_step : ContMDiffAt I 𝓘(ℝ, Ebar) 1
        (fun z ↦ ∑ i ∈ s, (e₀ (TotalSpace.mk' Ebar (ι z)
          (c i z • e₀.localFrame (V := TangentSpace Ibar) bBar i (ι z)))).2) y := by
      induction s using Finset.induction_on with
      | empty => simpa using contMDiffAt_const
      | @insert i s hi ih => simp only [Finset.sum_insert hi]; exact (hterm_coord i).add ih
    have hsum_coord :
        (fun z ↦ (e₀ (TotalSpace.mk' Ebar (ι z)
          (∑ i ∈ s, c i z • e₀.localFrame (V := TangentSpace Ibar) bBar i (ι z)))).2) =ᶠ[𝓝 y]
        fun z ↦ ∑ i ∈ s, (e₀ (TotalSpace.mk' Ebar (ι z)
          (c i z • e₀.localFrame (V := TangentSpace Ibar) bBar i (ι z)))).2 := by
      filter_upwards [hU₀_open.mem_nhds hy] with z hz
      simp only [← e₀.continuousLinearMapAt_apply_of_mem (R := ℝ) (hbaseU z hz), map_sum]
    have hsum_c1 : ContMDiffAt I (Ibar.prod 𝓘(ℝ, Ebar)) 1
        (fun z ↦ TotalSpace.mk' Ebar (ι z)
          (∑ i ∈ s, c i z • e₀.localFrame (V := TangentSpace Ibar) bBar i (ι z))) y :=
      (e₀.contMDiffAt_iff (n := 1)
        (f := fun z ↦ TotalSpace.mk' Ebar (ι z)
          (∑ i ∈ s, c i z • e₀.localFrame (V := TangentSpace Ibar) bBar i (ι z)))
        ((e₀.coe_mem_source).2 (hbaseU y hy))).2 ⟨hι_c1, hsum_step.congr_of_eventuallyEq hsum_coord⟩
    exact hsum_c1.mdifferentiableAt one_ne_zero
  have hcongr_pd : pullbackCovDeriv covBar ι Z y (X y) =
      pullbackCovDeriv covBar ι
        (fun z ↦ ∑ i, c i z • e₀.localFrame (V := TangentSpace Ibar) bBar i (ι z)) y (X y) := by
    let ey := trivializationAt Ebar (TangentSpace Ibar) (ι y)
    have heq_coord : (fun z ↦ ey.continuousLinearMapAt ℝ (ι z) (Z z)) =ᶠ[𝓝 y]
        fun z ↦ ey.continuousLinearMapAt ℝ (ι z)
          (∑ i, c i z • e₀.localFrame (V := TangentSpace Ibar) bBar i (ι z)) :=
      hZ_exp.mono fun z hz ↦ by dsimp only; rw [hz]
    rw [pullbackCovDeriv_def, pullbackCovDeriv_def]
    change ey.symmL ℝ (ι y) _ = ey.symmL ℝ (ι y) _
    rw [heq_coord.mvfderiv_eq, hZ_exp.self_of_nhds]
  have hlin_sum (s : Finset (Fin (Module.finrank ℝ Ebar))) :
      pullbackCovDeriv covBar ι
          (fun z ↦ ∑ i ∈ s, c i z • e₀.localFrame (V := TangentSpace Ibar) bBar i (ι z)) y (X y) =
        ∑ i ∈ s, pullbackCovDeriv covBar ι
          (fun z ↦ c i z • e₀.localFrame (V := TangentSpace Ibar) bBar i (ι z)) y (X y) := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      rw [pullbackCovDeriv_add covBar (hterm_md i) (hZ_sum_md s) (X y), ih]
  rw [hcongr_pd, hlin_sum Finset.univ]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hci_md : MDifferentiableAt I 𝓘(ℝ) (c i) y :=
    ((hc_cmd i).contMDiffAt (hU₀_open.mem_nhds hy)).mdifferentiableAt (by simp)
  have hfi_md : MDiffAt (T% (e₀.localFrame (V := TangentSpace Ibar) bBar i)) (ι y) :=
    (((e₀.contMDiffOn_localFrame_baseSet ∞ bBar i).contMDiffAt
      (e₀.open_baseSet.mem_nhds (hbaseU y hy))).mdifferentiableAt (by simp))
  have hfi_pull_md :
      MDiffAt (fun z ↦ TotalSpace.mk' Ebar (ι z)
        (e₀.localFrame (V := TangentSpace Ibar) bBar i (ι z))) y :=
    hfi_md.comp y hι_md
  rw [pullbackCovDeriv_smul covBar hci_md hfi_pull_md (X y),
    pullbackCovDeriv_comp_eq covBar hι_md hfi_md (X y), add_comm]

/-- Global `C^∞` smoothness of `pullbackCovDeriv`: if `covBar`, `ι`, `Z`, and `X` are smooth, then
`x ↦ (ι^* ∇̄)_{X x} Z` is a smooth section along `ι`. -/
theorem contMDiff_pullbackCovDeriv
    [IsManifold Ibar ∞ Mbar] [T2Space Mbar]
    {covBar : CovariantDerivative Ibar Ebar (fun y : Mbar ↦ TangentSpace Ibar y)}
    [covBar.ContMDiffCovariantDerivative ∞]
    {ι : M → Mbar} (hι : ContMDiff I Ibar ∞ ι)
    {Z : Π x : M, TangentSpace Ibar (ι x)}
    (hZ : ContMDiff I (Ibar.prod 𝓘(ℝ, Ebar)) ∞ (fun x ↦ TotalSpace.mk' Ebar (ι x) (Z x)))
    {X : Π x : M, TangentSpace I x} (hX : CMDiff ∞ (T% X)) :
    ContMDiff I (Ibar.prod 𝓘(ℝ, Ebar)) ∞
      (fun x ↦ TotalSpace.mk' Ebar (ι x) (pullbackCovDeriv covBar ι Z x (X x))) :=
  contMDiffOn_univ.mp
    (contMDiffOn_pullbackCovDeriv isOpen_univ hι.contMDiffOn hZ.contMDiffOn hX.contMDiffOn)

end PullbackCovDeriv

/-! ### 2. Screen projections and null transversal riggings on `LightlikeHypersurface` -/

namespace LightlikeHypersurface

section RiggingAndSplitting

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {Ebar : Type*} [NormedAddCommGroup Ebar] [NormedSpace ℝ Ebar] [FiniteDimensional ℝ Ebar]
  {Hbar : Type*} [TopologicalSpace Hbar] {Ibar : ModelWithCorners ℝ Ebar Hbar}
  {Mbar : Type*} [TopologicalSpace Mbar] [ChartedSpace Hbar Mbar] [IsManifold Ibar ∞ Mbar]
  {gbar : ContMDiffNondegenerateMetric (I := Ibar) (M := Mbar)}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ Ebar] in
/-- Symmetry of `L.inducedMetric` at every point `x : M`. -/
theorem inducedMetric_comm (L : LightlikeHypersurface I Ibar gbar M)
    (x : M) (u v : TangentSpace I x) :
    L.inducedMetric x u v = L.inducedMetric x v u :=
  (L.isSymm_inducedMetric x).eq u v

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ Ebar] in
/-- Left-argument membership characterization for `L.radicalSubspace x`. -/
@[simp, grind =]
theorem mem_radicalSubspace_iff (L : LightlikeHypersurface I Ibar gbar M)
    (x : M) (u : TangentSpace I x) :
    u ∈ L.radicalSubspace x ↔ ∀ v : TangentSpace I x, L.inducedMetric x u v = 0 := by
  rw [L.radicalSubspace_eq_ker_inducedMetric, LinearMap.mem_ker, LinearMap.ext_iff]
  simp [ContinuousLinearMap.toBilinForm_apply]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ Ebar] in
/-- Right-argument membership characterization for `L.radicalSubspace x`. -/
theorem mem_radicalSubspace_iff_right (L : LightlikeHypersurface I Ibar gbar M)
    (x : M) (u : TangentSpace I x) :
    u ∈ L.radicalSubspace x ↔ ∀ v : TangentSpace I x, L.inducedMetric x v u = 0 := by
  simp only [L.mem_radicalSubspace_iff, L.inducedMetric_comm]

omit [FiniteDimensional ℝ E] in
/-- At every point `x : M` of a lightlike hypersurface `L`, `L.radicalSubspace x` has dimension
`1`. -/
theorem finrank_radicalSubspace (L : LightlikeHypersurface I Ibar gbar M) (x : M) :
    Module.finrank ℝ (L.radicalSubspace x) = 1 := by
  have := VectorBundle.finiteDimensional ℝ Ebar (TangentSpace Ibar) (L.immersion x)
  have heq := (Submodule.equivMapOfInjective (mfderiv I Ibar L.immersion x).toLinearMap
    (L.injective_mfderiv x) (L.radicalSubspace x)).finrank_eq
  rw [heq, L.map_radicalSubspace x, L.normalSubspace_def x]
  exact (L.isLightlikeHyperplane x).finrank_orthogonal_eq_one

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ Ebar] in
/-- Complementarity `IsCompl (L.screen x) (L.radicalSubspace x)` expressed directly on
`L.radicalSubspace x`. -/
theorem isCompl_screen_radicalSubspace (L : LightlikeHypersurface I Ibar gbar M) (x : M) :
    IsCompl (L.screen x) (L.radicalSubspace x) := by
  rw [L.radicalSubspace_def x]
  exact L.isCompl_screen_radical x

omit [FiniteDimensional ℝ Ebar] in
/-- The continuous linear projection `P_x : T_x M →L[ℝ] T_x M` onto `L.screen x` along
`L.radicalSubspace x`. -/
def screenProj (L : LightlikeHypersurface I Ibar gbar M) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x :=
  LinearMap.toContinuousLinearMap
    ((L.screen x).subtype.comp
      ((L.screen x).projectionOnto (L.radicalSubspace x) (L.isCompl_screen_radicalSubspace x)))

omit [FiniteDimensional ℝ Ebar] in
/-- Definitional unfolding for `L.screenProj`. -/
theorem screenProj_def (L : LightlikeHypersurface I Ibar gbar M) (x : M) :
    L.screenProj x =
      LinearMap.toContinuousLinearMap
        ((L.screen x).subtype.comp
          ((L.screen x).projectionOnto (L.radicalSubspace x)
            (L.isCompl_screen_radicalSubspace x))) := by
  rfl

omit [FiniteDimensional ℝ Ebar] in
/-- `L.screenProj x u` belongs to `L.screen x`. -/
@[simp]
theorem screenProj_mem_screen (L : LightlikeHypersurface I Ibar gbar M)
    (x : M) (u : TangentSpace I x) :
    L.screenProj x u ∈ L.screen x := by
  rw [screenProj_def]
  exact Submodule.coe_mem _

omit [FiniteDimensional ℝ Ebar] in
/-- `L.screenProj x` fixes every vector in `L.screen x`. -/
@[simp]
theorem screenProj_apply_of_mem_screen (L : LightlikeHypersurface I Ibar gbar M)
    {x : M} {u : TangentSpace I x} (hu : u ∈ L.screen x) :
    L.screenProj x u = u := by
  rw [screenProj_def]
  exact congrArg Subtype.val
    (Submodule.projectionOnto_apply_left (L.isCompl_screen_radicalSubspace x) ⟨u, hu⟩)

omit [FiniteDimensional ℝ Ebar] in
/-- `L.screenProj x` annihilates every vector in `L.radicalSubspace x`. -/
@[simp]
theorem screenProj_apply_of_mem_radical (L : LightlikeHypersurface I Ibar gbar M)
    {x : M} {u : TangentSpace I x} (hu : u ∈ L.radicalSubspace x) :
    L.screenProj x u = 0 := by
  rw [screenProj_def]
  exact congrArg Subtype.val
    (Submodule.projectionOnto_apply_right (L.isCompl_screen_radicalSubspace x) ⟨u, hu⟩)

omit [FiniteDimensional ℝ Ebar] in
/-- Idempotence of `L.screenProj`: `P_x (P_x u) = P_x u`. -/
theorem screenProj_screenProj (L : LightlikeHypersurface I Ibar gbar M)
    (x : M) (u : TangentSpace I x) :
    L.screenProj x (L.screenProj x u) = L.screenProj x u :=
  L.screenProj_apply_of_mem_screen (L.screenProj_mem_screen x u)

omit [FiniteDimensional ℝ Ebar] in
/-- The radical remainder `u - P_x u` lies in `L.radicalSubspace x`. -/
theorem sub_screenProj_mem_radical (L : LightlikeHypersurface I Ibar gbar M)
    (x : M) (u : TangentSpace I x) :
    u - L.screenProj x u ∈ L.radicalSubspace x := by
  have hmem : u ∈ L.screen x ⊔ L.radicalSubspace x := by
    rw [(L.isCompl_screen_radicalSubspace x).sup_eq_top]; trivial
  obtain ⟨s, hs, r, hr, rfl⟩ := Submodule.mem_sup.mp hmem
  rw [map_add, L.screenProj_apply_of_mem_screen hs, L.screenProj_apply_of_mem_radical hr,
    add_zero, add_sub_cancel_left]
  exact hr

omit [FiniteDimensional ℝ Ebar] in
/-- The kernel of `L.screenProj x` is `L.radicalSubspace x`. -/
@[simp]
theorem ker_screenProj (L : LightlikeHypersurface I Ibar gbar M) (x : M) :
    LinearMap.ker (L.screenProj x).toLinearMap = L.radicalSubspace x := by
  ext u
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
  refine ⟨fun hu ↦ ?_, fun hu ↦ L.screenProj_apply_of_mem_radical hu⟩
  have hrem := L.sub_screenProj_mem_radical x u
  rwa [hu, sub_zero] at hrem

omit [FiniteDimensional ℝ Ebar] in
/-- The range of `L.screenProj x` is `L.screen x`. -/
@[simp]
theorem range_screenProj (L : LightlikeHypersurface I Ibar gbar M) (x : M) :
    LinearMap.range (L.screenProj x).toLinearMap = L.screen x := by
  ext u
  rw [LinearMap.mem_range, ContinuousLinearMap.coe_coe]
  refine ⟨?_, fun hu ↦ ⟨u, L.screenProj_apply_of_mem_screen hu⟩⟩
  rintro ⟨v, rfl⟩
  exact L.screenProj_mem_screen x v

omit [FiniteDimensional ℝ Ebar] in
/-- Nondegeneracy of the induced submanifold metric restricted to `L.screen x`. -/
theorem nondegenerate_inducedMetric_on_screen (L : LightlikeHypersurface I Ibar gbar M) (x : M) :
    ((L.inducedMetric x).toBilinForm.restrict (L.screen x)).Nondegenerate := by
  have hleft : ∀ u : L.screen x,
      (∀ w : L.screen x, ((L.inducedMetric x).toBilinForm.restrict (L.screen x)) u w = 0) →
        u = 0 := by
    intro u hu
    ext
    have hurad : (u : TangentSpace I x) ∈ L.radicalSubspace x := by
      rw [L.mem_radicalSubspace_iff]
      intro v
      have hv : v = L.screenProj x v + (v - L.screenProj x v) := (add_sub_cancel _ _).symm
      rw [hv, map_add]
      have h1 : L.inducedMetric x (u : TangentSpace I x) (L.screenProj x v) = 0 :=
        hu ⟨L.screenProj x v, L.screenProj_mem_screen x v⟩
      have h2 : L.inducedMetric x (u : TangentSpace I x) (v - L.screenProj x v) = 0 :=
        (L.mem_radicalSubspace_iff_right x _).mp (L.sub_screenProj_mem_radical x v) _
      rw [h1, h2, add_zero]
    have hmem : (u : TangentSpace I x) ∈ L.screen x ⊓ L.radicalSubspace x := ⟨u.property, hurad⟩
    rwa [(L.isCompl_screen_radicalSubspace x).inf_eq_bot, Submodule.mem_bot] at hmem
  refine ⟨hleft, fun u hu ↦ hleft u fun w ↦ ?_⟩
  rw [LinearMap.BilinForm.restrict_apply, LinearMap.domRestrict_apply,
    ContinuousLinearMap.toBilinForm_apply, L.inducedMetric_comm]
  exact hu w

omit [FiniteDimensional ℝ Ebar] in
/-- A tangent vector belongs to `L.radicalSubspace x` if and only if it is orthogonal to
`L.screen x` under `L.inducedMetric x`. -/
theorem mem_radicalSubspace_iff_forall_screen_eq_zero
    (L : LightlikeHypersurface I Ibar gbar M) (x : M) (v : TangentSpace I x) :
    v ∈ L.radicalSubspace x ↔ ∀ w ∈ L.screen x, L.inducedMetric x v w = 0 := by
  refine ⟨fun hv w _ ↦ (L.mem_radicalSubspace_iff x v).mp hv w, fun h ↦ ?_⟩
  let p : L.screen x := ⟨L.screenProj x v, L.screenProj_mem_screen x v⟩
  have hp0 : p = 0 := (L.nondegenerate_inducedMetric_on_screen x).1 p fun w ↦ by
    have hr : L.inducedMetric x (v - L.screenProj x v) (w : TangentSpace I x) = 0 :=
      (L.mem_radicalSubspace_iff x _).mp (L.sub_screenProj_mem_radical x v) (w : TangentSpace I x)
    have hv_w : L.inducedMetric x v (w : TangentSpace I x) = 0 :=
        h (w : TangentSpace I x) w.property
    have hsub : L.inducedMetric x (v - L.screenProj x v) (w : TangentSpace I x) =
        L.inducedMetric x v (w : TangentSpace I x) -
          L.inducedMetric x (L.screenProj x v) (w : TangentSpace I x) := by
      simp only [map_sub, sub_apply]
    change L.inducedMetric x (L.screenProj x v) (w : TangentSpace I x) = 0
    linarith
  have hp_val : L.screenProj x v = 0 := congrArg Subtype.val hp0
  have hrem := L.sub_screenProj_mem_radical x v
  rwa [hp_val, sub_zero] at hrem

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ Ebar] in
/-- A pair `(ξ, N)` consisting of a tangent vector field `ξ` on `M` and a section `N` of
`L.immersion^* TMbar` is a **null transversal rigging** on `U ⊆ M` for a lightlike hypersurface `L`
if at every `x ∈ U`: `ξ x ∈ L.radicalSubspace x \ {0}`, `gbar(N x, N x) = 0`,
`gbar(N x, dι_x(ξ x)) = 1`, and `gbar(N x, dι_x(w)) = 0` for all `w ∈ L.screen x`. -/
structure IsNullTransversalRigging (L : LightlikeHypersurface I Ibar gbar M)
    (U : Set M) (ξ : Π x : M, TangentSpace I x)
    (N : Π x : M, TangentSpace Ibar (L.immersion x)) : Prop where
  /-- At each point of `U`, `ξ x` belongs to `L.radicalSubspace x`. -/
  radical_mem {x : M} (hx : x ∈ U) : ξ x ∈ L.radicalSubspace x
  /-- At each point of `U`, `ξ x` is nonzero. -/
  radical_ne_zero {x : M} (hx : x ∈ U) : ξ x ≠ 0
  /-- At each point of `U`, the transversal vector `N x` is null with respect to `gbar`. -/
  null_transversal {x : M} (hx : x ∈ U) : gbar (L.immersion x) (N x) (N x) = 0
  /-- At each point of `U`, `N x` pairs to `1` with `dι_x(ξ x)`. -/
  pairing_radical {x : M} (hx : x ∈ U) :
    gbar (L.immersion x) (N x) (mfderiv I Ibar L.immersion x (ξ x)) = 1
  /-- At each point of `U`, `N x` is `gbar`-orthogonal to `dι_x(L.screen x)`. -/
  orthogonal_screen {x : M} (hx : x ∈ U) {w : TangentSpace I x} (hw : w ∈ L.screen x) :
    gbar (L.immersion x) (N x) (mfderiv I Ibar L.immersion x w) = 0

omit [FiniteDimensional ℝ E] in
/-- Existence of the canonical null transversal rigging: for any nowhere-zero local radical section
`ξ` on `U`, `x ↦ L.transversalVec x (mfderiv I Ibar L.immersion x (ξ x))` satisfies
`L.IsNullTransversalRigging U ξ N`. -/
theorem isNullTransversalRigging_transversalVec (L : LightlikeHypersurface I Ibar gbar M)
    {U : Set M} {ξ : Π x : M, TangentSpace I x}
    (hmem : ∀ x ∈ U, ξ x ∈ L.radicalSubspace x) (hne : ∀ x ∈ U, ξ x ≠ 0) :
    L.IsNullTransversalRigging U ξ
      (fun x ↦ L.transversalVec x (mfderiv I Ibar L.immersion x (ξ x))) where
  radical_mem hx := hmem _ hx
  radical_ne_zero hx := hne _ hx
  null_transversal {x} hx := by
    let _ := VectorBundle.finiteDimensional ℝ Ebar (TangentSpace Ibar) (L.immersion x)
    have hξN : mfderiv I Ibar L.immersion x (ξ x) ∈
        (gbar (L.immersion x)).toBilinForm.orthogonal (L.tangentSubspace x) := by
      rw [← L.normalSubspace_def x, ← L.map_radicalSubspace x]
      exact Submodule.mem_map_of_mem (hmem x hx)
    have hξ0 : mfderiv I Ibar L.immersion x (ξ x) ≠ 0 :=
      fun h0 ↦ hne x hx (L.injective_mfderiv x (h0.trans (map_zero _).symm))
    rw [L.transversalVec_def x]
    exact (L.isScreenSubspace x).apply_self_lightlikeTransversalVec hξN hξ0
  pairing_radical {x} hx := by
    let _ := VectorBundle.finiteDimensional ℝ Ebar (TangentSpace Ibar) (L.immersion x)
    have hξN : mfderiv I Ibar L.immersion x (ξ x) ∈
        (gbar (L.immersion x)).toBilinForm.orthogonal (L.tangentSubspace x) := by
      rw [← L.normalSubspace_def x, ← L.map_radicalSubspace x]
      exact Submodule.mem_map_of_mem (hmem x hx)
    have hξ0 : mfderiv I Ibar L.immersion x (ξ x) ≠ 0 :=
      fun h0 ↦ hne x hx (L.injective_mfderiv x (h0.trans (map_zero _).symm))
    rw [L.transversalVec_def x]
    exact (L.isScreenSubspace x).lightlikeTransversalVec_apply_rad hξN hξ0
  orthogonal_screen {x} hx {w} hw := by
    let _ := VectorBundle.finiteDimensional ℝ Ebar (TangentSpace Ibar) (L.immersion x)
    have hξN : mfderiv I Ibar L.immersion x (ξ x) ∈
        (gbar (L.immersion x)).toBilinForm.orthogonal (L.tangentSubspace x) := by
      rw [← L.normalSubspace_def x, ← L.map_radicalSubspace x]
      exact Submodule.mem_map_of_mem (hmem x hx)
    have hξ0 : mfderiv I Ibar L.immersion x (ξ x) ≠ 0 :=
      fun h0 ↦ hne x hx (L.injective_mfderiv x (h0.trans (map_zero _).symm))
    have hwA : mfderiv I Ibar L.immersion x w ∈ L.ambientScreenSubspace x := by
      rw [L.ambientScreenSubspace_def x]
      exact Submodule.mem_map_of_mem hw
    rw [L.transversalVec_def x]
    exact ((L.isScreenSubspace x).lightlikeTransversalVec_spec hξN hξ0).2.2 _ hwA

omit [FiniteDimensional ℝ E] in
/-- Uniqueness of the null transversal rigging: at every `x ∈ U`, any section `N` satisfying
`L.IsNullTransversalRigging U ξ N` coincides with `L.transversalVec x (dι_x(ξ x))`. -/
theorem eq_transversalVec_of_isNullTransversalRigging (L : LightlikeHypersurface I Ibar gbar M)
    {U : Set M} {ξ : Π x : M, TangentSpace I x}
    {N : Π x : M, TangentSpace Ibar (L.immersion x)}
    (hrig : L.IsNullTransversalRigging U ξ N) {x : M} (hx : x ∈ U) :
    N x = L.transversalVec x (mfderiv I Ibar L.immersion x (ξ x)) := by
  let _ := VectorBundle.finiteDimensional ℝ Ebar (TangentSpace Ibar) (L.immersion x)
  have hξN : mfderiv I Ibar L.immersion x (ξ x) ∈
      (gbar (L.immersion x)).toBilinForm.orthogonal (L.tangentSubspace x) := by
    rw [← L.normalSubspace_def x, ← L.map_radicalSubspace x]
    exact Submodule.mem_map_of_mem (hrig.radical_mem hx)
  have hξ0 : mfderiv I Ibar L.immersion x (ξ x) ≠ 0 :=
    fun h0 ↦ hrig.radical_ne_zero hx (L.injective_mfderiv x (h0.trans (map_zero _).symm))
  rw [L.transversalVec_def x]
  refine (L.isScreenSubspace x).eq_lightlikeTransversalVec_of_spec hξN hξ0 ?_
    (hrig.null_transversal hx) ?_
  · change gbar (L.immersion x) (mfderiv I Ibar L.immersion x (ξ x)) (N x) = 1
    rw [gbar.apply_comm]
    exact hrig.pairing_radical hx
  · intro z hz
    rw [L.ambientScreenSubspace_def x] at hz
    rcases hz with ⟨w, hw, rfl⟩
    exact hrig.orthogonal_screen hx hw

omit [FiniteDimensional ℝ Ebar] in
/-- The transversal `1`-form `η_x(u) = gbar_{ι(x)}(dι_x(u), N(x))` induced by a transversal section
`N` along `L.immersion`. -/
def transversalOneForm (L : LightlikeHypersurface I Ibar gbar M)
    (N : Π x : M, TangentSpace Ibar (L.immersion x)) (x : M) :
    TangentSpace I x →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ gbar (L.immersion x) (mfderiv I Ibar L.immersion x u) (N x)
      map_add' := fun _ _ ↦ by simp
      map_smul' := fun _ _ ↦ by simp }

omit [FiniteDimensional ℝ Ebar] in
/-- Definitional unfolding for `L.transversalOneForm`. -/
theorem transversalOneForm_def (L : LightlikeHypersurface I Ibar gbar M)
    (N : Π x : M, TangentSpace Ibar (L.immersion x)) (x : M) (u : TangentSpace I x) :
    L.transversalOneForm N x u = gbar (L.immersion x) (mfderiv I Ibar L.immersion x u) (N x) := by
  rfl

omit [FiniteDimensional ℝ Ebar] in
/-- Pointwise evaluation of `L.transversalOneForm`. -/
@[simp, grind =]
theorem transversalOneForm_apply (L : LightlikeHypersurface I Ibar gbar M)
    (N : Π x : M, TangentSpace Ibar (L.immersion x)) (x : M) (u : TangentSpace I x) :
    L.transversalOneForm N x u = gbar (L.immersion x) (mfderiv I Ibar L.immersion x u) (N x) := by
  rfl

omit [FiniteDimensional ℝ Ebar] in
/-- `η_x(ξ x) = 1` for a null transversal rigging `(ξ, N)` at `x ∈ U`. -/
theorem transversalOneForm_apply_radical_section {L : LightlikeHypersurface I Ibar gbar M}
    {U : Set M} {ξ : Π x : M, TangentSpace I x}
    {N : Π x : M, TangentSpace Ibar (L.immersion x)}
    (hrig : L.IsNullTransversalRigging U ξ N) {x : M} (hx : x ∈ U) :
    L.transversalOneForm N x (ξ x) = 1 := by
  rw [L.transversalOneForm_apply, gbar.apply_comm]
  exact hrig.pairing_radical hx

omit [FiniteDimensional ℝ Ebar] in
/-- `η_x(w) = 0` for any screen vector `w ∈ L.screen x` at `x ∈ U`. -/
theorem transversalOneForm_apply_of_mem_screen {L : LightlikeHypersurface I Ibar gbar M}
    {U : Set M} {ξ : Π x : M, TangentSpace I x}
    {N : Π x : M, TangentSpace Ibar (L.immersion x)}
    (hrig : L.IsNullTransversalRigging U ξ N) {x : M} (hx : x ∈ U)
    {w : TangentSpace I x} (hw : w ∈ L.screen x) :
    L.transversalOneForm N x w = 0 := by
  rw [L.transversalOneForm_apply, gbar.apply_comm]
  exact hrig.orthogonal_screen hx hw

/-- Tangent splitting along a null transversal rigging: every tangent vector `u ∈ T_x M` at
`x ∈ U` decomposes as `u = P_x(u) + η_x(u) • ξ(x)`. -/
theorem eq_screenProj_add_transversalOneForm_smul {L : LightlikeHypersurface I Ibar gbar M}
    {U : Set M} {ξ : Π x : M, TangentSpace I x}
    {N : Π x : M, TangentSpace Ibar (L.immersion x)}
    (hrig : L.IsNullTransversalRigging U ξ N) {x : M} (hx : x ∈ U)
    (u : TangentSpace I x) :
    u = L.screenProj x u + L.transversalOneForm N x u • ξ x := by
  let ξ₀ : L.radicalSubspace x := ⟨ξ x, hrig.radical_mem hx⟩
  have hξ₀_ne : ξ₀ ≠ 0 := fun h ↦ hrig.radical_ne_zero hx (congrArg Subtype.val h)
  have htop : (ℝ ∙ ξ₀) = ⊤ := Submodule.eq_top_of_finrank_eq <| by
    rw [finrank_span_singleton hξ₀_ne, L.finrank_radicalSubspace x]
  have hrem : (⟨u - L.screenProj x u, L.sub_screenProj_mem_radical x u⟩ :
      L.radicalSubspace x) ∈ (ℝ ∙ ξ₀) := by
    rw [htop]; trivial
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hrem
  have hc_val : c • ξ x = u - L.screenProj x u := congrArg Subtype.val hc
  have hη : L.transversalOneForm N x u = c := by
    have h1 := congrArg (L.transversalOneForm N x) hc_val
    simp only [map_smul, L.transversalOneForm_apply_radical_section hrig hx, smul_eq_mul, mul_one,
      map_sub, L.transversalOneForm_apply_of_mem_screen hrig hx (L.screenProj_mem_screen x u),
      sub_zero] at h1
    exact h1.symm
  rw [hη, hc_val, add_sub_cancel]

/-- Explicit subtraction formula `P_x(u) = u - η_x(u) • ξ(x)` at every `x ∈ U`. -/
theorem screenProj_eq_sub_transversalOneForm_smul {L : LightlikeHypersurface I Ibar gbar M}
    {U : Set M} {ξ : Π x : M, TangentSpace I x}
    {N : Π x : M, TangentSpace Ibar (L.immersion x)}
    (hrig : L.IsNullTransversalRigging U ξ N) {x : M} (hx : x ∈ U)
    (u : TangentSpace I x) :
    L.screenProj x u = u - L.transversalOneForm N x u • ξ x :=
  eq_sub_of_add_eq (L.eq_screenProj_add_transversalOneForm_smul hrig hx u).symm

/-- The kernel of the transversal `1`-form `η_x` at `x ∈ U` is `L.screen x`. -/
theorem ker_transversalOneForm_eq_screen {L : LightlikeHypersurface I Ibar gbar M}
    {U : Set M} {ξ : Π x : M, TangentSpace I x}
    {N : Π x : M, TangentSpace Ibar (L.immersion x)}
    (hrig : L.IsNullTransversalRigging U ξ N) {x : M} (hx : x ∈ U) :
    LinearMap.ker (L.transversalOneForm N x).toLinearMap = L.screen x := by
  ext u
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
  refine ⟨fun hu ↦ ?_, fun hu ↦ L.transversalOneForm_apply_of_mem_screen hrig hx hu⟩
  rw [L.eq_screenProj_add_transversalOneForm_smul hrig hx u, hu, zero_smul, add_zero]
  exact L.screenProj_mem_screen x u

omit [FiniteDimensional ℝ E] in
/-- Ambient tangent-image characterization: at `x ∈ U`, an ambient tangent vector
`w ∈ T_{ι(x)} Mbar` lies in `range(dι_x)` if and only if `gbar_{ι(x)}(w, dι_x(ξ(x))) = 0`. -/
theorem mem_range_mfderiv_iff_apply_radical_eq_zero {L : LightlikeHypersurface I Ibar gbar M}
    {U : Set M} {ξ : Π x : M, TangentSpace I x}
    {N : Π x : M, TangentSpace Ibar (L.immersion x)}
    (hrig : L.IsNullTransversalRigging U ξ N) {x : M} (hx : x ∈ U)
    (w : TangentSpace Ibar (L.immersion x)) :
    w ∈ LinearMap.range (mfderiv I Ibar L.immersion x).toLinearMap ↔
      gbar (L.immersion x) w (mfderiv I Ibar L.immersion x (ξ x)) = 0 := by
  let _ := VectorBundle.finiteDimensional ℝ Ebar (TangentSpace Ibar) (L.immersion x)
  have hξN : mfderiv I Ibar L.immersion x (ξ x) ∈
      (gbar (L.immersion x)).toBilinForm.orthogonal (L.tangentSubspace x) := by
    rw [← L.normalSubspace_def x, ← L.map_radicalSubspace x]
    exact Submodule.mem_map_of_mem (hrig.radical_mem hx)
  have hξ0 : mfderiv I Ibar L.immersion x (ξ x) ≠ 0 :=
    fun h0 ↦ hrig.radical_ne_zero hx (L.injective_mfderiv x (h0.trans (map_zero _).symm))
  rw [← L.tangentSubspace_def x]
  exact (L.isLightlikeHyperplane x).mem_iff_apply_eq_zero hξN hξ0

omit [FiniteDimensional ℝ E] in
/-- Transversal projection onto the hypersurface tangent space: for any ambient tangent vector
`w ∈ T_{ι(x)} Mbar` at `x ∈ U`, `w - gbar_{ι(x)}(w, dι_x(ξ(x))) • N(x)` lies in `range(dι_x)`. -/
theorem sub_smul_transversal_mem_range_mfderiv {L : LightlikeHypersurface I Ibar gbar M}
    {U : Set M} {ξ : Π x : M, TangentSpace I x}
    {N : Π x : M, TangentSpace Ibar (L.immersion x)}
    (hrig : L.IsNullTransversalRigging U ξ N) {x : M} (hx : x ∈ U)
    (w : TangentSpace Ibar (L.immersion x)) :
    w - gbar (L.immersion x) w (mfderiv I Ibar L.immersion x (ξ x)) • N x ∈
      LinearMap.range (mfderiv I Ibar L.immersion x).toLinearMap := by
  rw [L.mem_range_mfderiv_iff_apply_radical_eq_zero hrig hx, map_sub]
  simp only [sub_apply, map_smul, smul_apply, smul_eq_mul, hrig.pairing_radical hx,
    mul_one, sub_self]

omit [FiniteDimensional ℝ E] in
/-- Unique tangential-transversal decomposition: at `x ∈ U`, every ambient tangent vector
`w ∈ T_{ι(x)} Mbar` decomposes uniquely as `dι_x(u) + gbar_{ι(x)}(w, dι_x(ξ(x))) • N(x)`. -/
theorem exists_mfderiv_add_smul_transversal_eq {L : LightlikeHypersurface I Ibar gbar M}
    {U : Set M} {ξ : Π x : M, TangentSpace I x}
    {N : Π x : M, TangentSpace Ibar (L.immersion x)}
    (hrig : L.IsNullTransversalRigging U ξ N) {x : M} (hx : x ∈ U)
    (w : TangentSpace Ibar (L.immersion x)) :
    ∃! u : TangentSpace I x,
      mfderiv I Ibar L.immersion x u +
        gbar (L.immersion x) w (mfderiv I Ibar L.immersion x (ξ x)) • N x = w := by
  obtain ⟨u, hu⟩ := L.sub_smul_transversal_mem_range_mfderiv hrig hx w
  have hu' : mfderiv I Ibar L.immersion x u =
      w - gbar (L.immersion x) w (mfderiv I Ibar L.immersion x (ξ x)) • N x := hu
  have hu_eq : mfderiv I Ibar L.immersion x u +
      gbar (L.immersion x) w (mfderiv I Ibar L.immersion x (ξ x)) • N x = w := by
    rw [hu', sub_add_cancel]
  exact ⟨u, hu_eq, fun u' h ↦ L.injective_mfderiv x (add_right_cancel (h.trans hu_eq.symm))⟩

end RiggingAndSplitting

end LightlikeHypersurface

end PseudoRiemannian

end
