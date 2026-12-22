/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Riemann

import Mathlib.Geometry.Manifold.VectorBundle.Tensoriality
import TauCeti.Analysis.InnerProductSpace.Trace.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Inner
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Immersion
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Extrinsic Second Fundamental Form, Mean Curvature, and Gauss Curvature Equations

This module develops the Levi-Civita second fundamental form `immersionSecondFundamentalForm`, the
mean curvature vector `immersionMeanCurvature`, and the Gauss curvature equations (*Theorema
Egregium* and its Ricci and scalar contractions) for smooth isometric immersions `f : M → F` from
a finite-dimensional smooth Riemannian manifold `(M, I)` into a real inner product space `F`.

## Main declarations

* `RiemannianGeometry.immersionSecondFundamentalForm`: the pointwise bilinear second fundamental
  form `II_x : T_x M →ₗ[ℝ] T_x M →ₗ[ℝ] F` of `f : M → F` when `f` is `C²` at `x` (and `0`
  otherwise).
* `RiemannianGeometry.immersionMeanCurvature`, `RiemannianGeometry.immersionMeanCurvature_eq_sum`:
  the mean curvature vector `H_x = ∑ k, II_x(b_k, b_k)` and its orthonormal-basis independence.
* `RiemannianGeometry.mvfderiv_mvfderiv_eq_add_immersionSecondFundamentalForm`: vector Gauss
  formula.
* `RiemannianGeometry.immersionSecondFundamentalForm_mem_orthogonal`,
  `RiemannianGeometry.immersionMeanCurvature_mem_orthogonal`,
  `RiemannianGeometry.immersionSecondFundamentalForm_symm`: orthogonality and symmetry of `II_x`.
* `RiemannianGeometry.riemannCurvatureTensor_eq_gauss_immersion`,
  `RiemannianGeometry.ricciTensor_eq_gauss_immersion`,
  `RiemannianGeometry.scalarCurvature_eq_gauss_immersion`: Gauss curvature equation and its Ricci
  and scalar curvature contractions.

## References

* Anton Petrunin, *Gromov’s Tori Are Optimal*, arXiv:2304.00886 (2023) (source licensed under
  CC0 1.0).
-/

public section

open Bundle CovariantDerivative FiberBundle Function Manifold Module VectorField
open scoped ContDiff Manifold RealInnerProductSpace

noncomputable section

namespace RiemannianGeometry

section ImmersionSecondFundamentalForm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

variable (I) in
private def immersionSecondFundamentalFormAux (f : M → F) (x : M)
    (X Y : Π y : M, TangentSpace I y) : F :=
  mvfderiv I (fun y ↦ mvfderiv I f y (Y y)) x (X x) -
    mvfderiv I f x (leviCivitaConnection I M Y x (X x))

private theorem immersionSecondFundamentalFormAux_tensorial₁
    (f : M → F) (x : M) (Y : Π y : M, TangentSpace I y) :
    TensorialAt I E (immersionSecondFundamentalFormAux I f x · Y) x where
  smul _ _ := by
    simp only [immersionSecondFundamentalFormAux, Pi.smul_apply', map_smul, smul_sub]
  add _ _ := by
    simp only [immersionSecondFundamentalFormAux, Pi.add_apply, map_add]
    abel

private theorem immersionSecondFundamentalFormAux_tensorial₂ {f : M → F} {x : M}
    (hf : ContMDiffAt I 𝓘(ℝ, F) 2 f x) (X : Π y : M, TangentSpace I y) :
    TensorialAt I E (immersionSecondFundamentalFormAux I f x X ·) x where
  smul {φ Y} hφ hY := by
    have hdY : MDiffAt (fun y ↦ mvfderiv I f y (Y y)) x :=
      TauCeti.mdifferentiableAt_mvfderiv_apply hf le_rfl hY
    have hsmul_fun : (fun y ↦ mvfderiv I f y ((φ • Y) y)) =
        fun y ↦ φ y • mvfderiv I f y (Y y) := funext fun y ↦ map_smul _ _ _
    rw [immersionSecondFundamentalFormAux, immersionSecondFundamentalFormAux, hsmul_fun,
      mvfderiv_fun_smul hφ hdY,
      (leviCivitaConnection I M).isCovariantDerivativeOnUniv.leibniz hY hφ]
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, map_add, map_smul,
      smul_sub]
    abel
  add {Y Y'} hY hY' := by
    have hdY := TauCeti.mdifferentiableAt_mvfderiv_apply hf le_rfl hY
    have hdY' := TauCeti.mdifferentiableAt_mvfderiv_apply hf le_rfl hY'
    have hadd_fun : (fun y ↦ mvfderiv I f y ((Y + Y') y)) =
        (fun y ↦ mvfderiv I f y (Y y)) + fun y ↦ mvfderiv I f y (Y' y) :=
      funext fun y ↦ map_add _ _ _
    rw [immersionSecondFundamentalFormAux, immersionSecondFundamentalFormAux,
      immersionSecondFundamentalFormAux, hadd_fun, mvfderiv_add hdY hdY',
      (leviCivitaConnection I M).isCovariantDerivativeOnUniv.add hY hY']
    simp only [add_apply, map_add]
    abel

variable (I) in
/-- The pointwise **Riemannian second fundamental form** `II_x : T_x M →ₗ[ℝ] T_x M →ₗ[ℝ] F` of
a map `f : M → F` into a real inner product space. When `f` is `C²` at `x`,
`II_x(X_x, Y_x) = D_{X_x}(df Y) - df_x((∇_X Y)_x)` for vector fields differentiable at `x`;
otherwise it is `0`. -/
def immersionSecondFundamentalForm (f : M → F) (x : M) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] F := by
  classical
  exact if hf : ContMDiffAt I 𝓘(ℝ, F) 2 f x then
    ContinuousLinearMap.toLinearMap₁₂
      (TensorialAt.mkHom₂ (immersionSecondFundamentalFormAux I f x) x
        (fun Y _ ↦ immersionSecondFundamentalFormAux_tensorial₁ f x Y)
        (fun X _ ↦ immersionSecondFundamentalFormAux_tensorial₂ hf X))
  else 0

/-- When `f` is not `C²` at `x`, `RiemannianGeometry.immersionSecondFundamentalForm` vanishes by
convention. -/
theorem immersionSecondFundamentalForm_of_not_contMDiffAt {f : M → F} {x : M}
    (hf : ¬ ContMDiffAt I 𝓘(ℝ, F) 2 f x) :
    immersionSecondFundamentalForm I f x = 0 := by
  classical
  simp [immersionSecondFundamentalForm, hf]

/-- Evaluation of `RiemannianGeometry.immersionSecondFundamentalForm` on a tangent vector `u` and
a vector field `Y` differentiable at `x` when `f` is `C²` at `x`. -/
theorem immersionSecondFundamentalForm_apply_of_mdifferentiableAt {f : M → F} {x : M}
    (hf : ContMDiffAt I 𝓘(ℝ, F) 2 f x) (u : TangentSpace I x)
    {Y : Π y : M, TangentSpace I y} (hY : MDiffAt (T% Y) x) :
    immersionSecondFundamentalForm I f x u (Y x) =
      mvfderiv I (fun y ↦ mvfderiv I f y (Y y)) x u -
        mvfderiv I f x (leviCivitaConnection I M Y x u) := by
  have hX : MDiffAt (T% (extend E u : Π y : M, TangentSpace I y)) x :=
    mdifferentiableAt_extend I E u
  have hu : extend E u x = u := extend_apply_self E u
  rw [← hu]
  have key := TensorialAt.mkHom₂_apply (Φ := immersionSecondFundamentalFormAux I f x)
    (fun Y _ ↦ immersionSecondFundamentalFormAux_tensorial₁ f x Y)
    (fun X _ ↦ immersionSecondFundamentalFormAux_tensorial₂ hf X) hX hY
  classical
  simpa [immersionSecondFundamentalForm, hf, immersionSecondFundamentalFormAux] using key

variable (I) in
/-- The pointwise **mean curvature vector** `H_x : F` of `f : M → F` at `x : M`, defined as the
Riemannian metric trace `∑ k, II_x(b_k, b_k)` in `stdOrthonormalBasis ℝ (TangentSpace I x)`. -/
def immersionMeanCurvature (f : M → F) (x : M) : F :=
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  ∑ k, immersionSecondFundamentalForm I f x (b k) (b k)

/-- Defining formula for `RiemannianGeometry.immersionMeanCurvature`. -/
theorem immersionMeanCurvature_def (f : M → F) (x : M) :
    immersionMeanCurvature I f x =
      ∑ k, immersionSecondFundamentalForm I f x
        (stdOrthonormalBasis ℝ (TangentSpace I x) k)
        (stdOrthonormalBasis ℝ (TangentSpace I x) k) := by
  rfl

/-- **Basis independence of the mean curvature vector.** In any orthonormal basis `b` of
`TangentSpace I x`, `immersionMeanCurvature I f x` equals `∑ k, II_x(b_k, b_k)`. -/
theorem immersionMeanCurvature_eq_sum {f : M → F} {x : M} {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    immersionMeanCurvature I f x =
      ∑ k, immersionSecondFundamentalForm I f x (b k) (b k) := by
  refine ext_inner_left ℝ fun ν ↦ ?_
  rw [immersionMeanCurvature_def, inner_sum, inner_sum]
  let B : LinearMap.BilinForm ℝ (TangentSpace I x) :=
    (immersionSecondFundamentalForm I f x).compr₂ (innerₗ F ν)
  have h1 : (∑ k, ⟪ν, immersionSecondFundamentalForm I f x
      (stdOrthonormalBasis ℝ (TangentSpace I x) k)
      (stdOrthonormalBasis ℝ (TangentSpace I x) k)⟫) = LinearMap.BilinMap.metricTrace B :=
    (LinearMap.BilinMap.metricTrace_eq_sum B (stdOrthonormalBasis ℝ (TangentSpace I x))).symm
  have h2 : (∑ k, ⟪ν, immersionSecondFundamentalForm I f x (b k) (b k)⟫) =
      LinearMap.BilinMap.metricTrace B :=
    (LinearMap.BilinMap.metricTrace_eq_sum B b).symm
  exact h1.trans h2.symm

/-- **The vector Gauss formula.** For a map `f : M → F` that is `C²` at `x` and a vector field `Y`
differentiable at `x`, `D_{X_x}(df Y) = df_x((∇_X Y)_x) + II_x(X_x, Y_x)`. -/
theorem mvfderiv_mvfderiv_eq_add_immersionSecondFundamentalForm {f : M → F} {x : M}
    (hf : ContMDiffAt I 𝓘(ℝ, F) 2 f x) (X : Π y : M, TangentSpace I y)
    {Y : Π y : M, TangentSpace I y} (hY : MDiffAt (T% Y) x) :
    mvfderiv I (fun y ↦ mvfderiv I f y (Y y)) x (X x) =
      mvfderiv I f x (leviCivitaConnection I M Y x (X x)) +
        immersionSecondFundamentalForm I f x (X x) (Y x) := by
  rw [immersionSecondFundamentalForm_apply_of_mdifferentiableAt hf (X x) hY, add_sub_cancel]

/-- **Normal-space membership of the second fundamental form.** If `f : M → F` is `C²` at `x` and
preserves inner products everywhere (`⟪v, w⟫ = ⟪df_y v, df_y w⟫`), then `II_x(u, v)` is orthogonal
to `(df_x).range`. -/
theorem immersionSecondFundamentalForm_mem_orthogonal {f : M → F} {x : M}
    (hf : ContMDiffAt I 𝓘(ℝ, F) 2 f x)
    (hg : ∀ y (v w : TangentSpace I y), ⟪v, w⟫ = ⟪mvfderiv I f y v, mvfderiv I f y w⟫)
    (u v : TangentSpace I x) :
    immersionSecondFundamentalForm I f x u v ∈ (mvfderiv I f x).rangeᗮ := by
  rw [Submodule.mem_orthogonal']
  rintro _ ⟨w, rfl⟩
  have hX : MDiffAt (T% (extend E u : Π y : M, TangentSpace I y)) x :=
    mdifferentiableAt_extend I E u
  have hY : MDiffAt (T% (extend E v : Π y : M, TangentSpace I y)) x :=
    mdifferentiableAt_extend I E v
  have hu : extend E u x = u := extend_apply_self E u
  have hv : extend E v x = v := extend_apply_self E v
  rw [← hu, ← hv, immersionSecondFundamentalForm_apply_of_mdifferentiableAt hf _ hY,
    ContinuousLinearMap.coe_coe, inner_sub_left, ← hg x _ w,
    (isLeviCivitaConnection_leviCivitaConnection (I := I) (M := M)).inner_apply_eq_inner_mvfderiv
      hf (.of_forall hg) hX hY w,
    sub_self]

/-- For a `C²` isometric immersion `f : M → F`, the mean curvature vector lies in the normal space
`(df_x).rangeᗮ`. -/
theorem immersionMeanCurvature_mem_orthogonal {f : M → F} {x : M}
    (hf : ContMDiffAt I 𝓘(ℝ, F) 2 f x)
    (hg : ∀ y (v w : TangentSpace I y), ⟪v, w⟫ = ⟪mvfderiv I f y v, mvfderiv I f y w⟫) :
    immersionMeanCurvature I f x ∈ (mvfderiv I f x).rangeᗮ := by
  rw [immersionMeanCurvature_def]
  exact Submodule.sum_mem _ fun k _ ↦ immersionSecondFundamentalForm_mem_orthogonal hf hg _ _

/-- **Symmetry of the second fundamental form.** When `f : M → F` is `C²` at `x`,
`II_x(u, v) = II_x(v, u)`. -/
theorem immersionSecondFundamentalForm_symm {f : M → F} {x : M}
    (hf : ContMDiffAt I 𝓘(ℝ, F) 2 f x) (u v : TangentSpace I x) :
    immersionSecondFundamentalForm I f x u v = immersionSecondFundamentalForm I f x v u := by
  let _ : IsManifold I (minSmoothness ℝ 2) M :=
    IsManifold.of_le (m := minSmoothness ℝ 2) (n := ∞) (by simp)
  have hn : minSmoothness ℝ 2 ≤ (2 : ℕ∞ω) := by simp [minSmoothness_of_isRCLikeNormedField]
  let X : Π y : M, TangentSpace I y := extend E u
  let Y : Π y : M, TangentSpace I y := extend E v
  have hX : MDiffAt (T% X) x := mdifferentiableAt_extend I E u
  have hY : MDiffAt (T% Y) x := mdifferentiableAt_extend I E v
  have hu : X x = u := extend_apply_self E u
  have hv : Y x = v := extend_apply_self E v
  have ht := ((leviCivitaConnection I M).torsion_eq_zero_iff.mp
    (isLeviCivitaConnection_leviCivitaConnection (I := I) (M := M)).torsion) hX hY
  have hcomm := mvfderiv_mlieBracket hf hn hX hY
  rw [← hu, ← hv, immersionSecondFundamentalForm_apply_of_mdifferentiableAt hf (X x) hY,
    immersionSecondFundamentalForm_apply_of_mdifferentiableAt hf (Y x) hX,
    ← sub_eq_zero]
  calc
    (mvfderiv I (fun y ↦ mvfderiv I f y (Y y)) x (X x) -
        mvfderiv I f x (leviCivitaConnection I M Y x (X x))) -
      (mvfderiv I (fun y ↦ mvfderiv I f y (X y)) x (Y x) -
        mvfderiv I f x (leviCivitaConnection I M X x (Y x)))
      = (mvfderiv I (fun y ↦ mvfderiv I f y (Y y)) x (X x) -
          mvfderiv I (fun y ↦ mvfderiv I f y (X y)) x (Y x)) -
        mvfderiv I f x (leviCivitaConnection I M Y x (X x) -
          leviCivitaConnection I M X x (Y x)) := by
          rw [map_sub]; abel
    _ = 0 := by rw [← hcomm, ht, sub_self]

private theorem inner_leviCivitaConnection_second_eq {f : M → F}
    (hf : ContMDiff I 𝓘(ℝ, F) ∞ f)
    (hg : ∀ y (v w : TangentSpace I y), ⟪v, w⟫ = ⟪mvfderiv I f y v, mvfderiv I f y w⟫)
    {U V W Z : Π y : M, TangentSpace I y}
    (hU : CMDiff ∞ (T% U)) (hV : CMDiff ∞ (T% V)) (hW : CMDiff ∞ (T% W)) (hZ : CMDiff ∞ (T% Z))
    (x : M) :
    ⟪leviCivitaConnection I M (fun y ↦ leviCivitaConnection I M W y (V y)) x (U x), Z x⟫ =
      ⟪mvfderiv I (fun y ↦ mvfderiv I (fun q ↦ mvfderiv I f q (W q)) y (V y)) x (U x),
        mvfderiv I f x (Z x)⟫ +
      ⟪immersionSecondFundamentalForm I f x (U x) (Z x),
        immersionSecondFundamentalForm I f x (V x) (W x)⟫ := by
  have hf2 (y : M) : ContMDiffAt I 𝓘(ℝ, F) 2 f y := (hf y).of_le (by simp)
  have hgV {S : Π y : M, TangentSpace I y} (hS : CMDiff ∞ (T% S)) :
      ContMDiff I 𝓘(ℝ, F) ∞ (fun y ↦ mvfderiv I f y (S y)) :=
    (hf.contMDiff_mvfderiv_apply (m := ∞) (by simp)).comp hS
  have hUd : MDiff (T% U) := hU.mdifferentiable (by simp)
  have hWd : MDiff (T% W) := hW.mdifferentiable (by simp)
  have hZd : MDiff (T% Z) := hZ.mdifferentiable (by simp)
  have hconnVW : CMDiff ∞ (T% (fun y ↦ leviCivitaConnection I M W y (V y))) :=
    (leviCivitaConnection I M).contMDiff_apply hV hW
  have hconnVWd : MDiff (T% (fun y ↦ leviCivitaConnection I M W y (V y))) :=
    hconnVW.mdifferentiable (by simp)
  have hdD : MDiffAt (fun y ↦ mvfderiv I (fun q ↦ mvfderiv I f q (W q)) y (V y)) x :=
    (((hgV hW).contMDiff_mvfderiv_apply (m := ∞) (by simp)).comp hV x).mdifferentiableAt (by simp)
  have hdT : MDiffAt (fun y ↦ mvfderiv I f y (leviCivitaConnection I M W y (V y))) x :=
    ((hgV hconnVW) x).mdifferentiableAt (by simp)
  have hdII : MDiffAt (fun y ↦ immersionSecondFundamentalForm I f y (V y) (W y)) x := by
    have heq : (fun y ↦ immersionSecondFundamentalForm I f y (V y) (W y)) =
        (fun y ↦ mvfderiv I (fun q ↦ mvfderiv I f q (W q)) y (V y)) -
          fun y ↦ mvfderiv I f y (leviCivitaConnection I M W y (V y)) :=
      funext fun y ↦ immersionSecondFundamentalForm_apply_of_mdifferentiableAt
        (hf2 y) (V y) (hWd y)
    rw [heq]
    exact hdD.sub hdT
  have hdZ : MDiffAt (fun y ↦ mvfderiv I f y (Z y)) x :=
    ((hgV hZ) x).mdifferentiableAt (by simp)
  have horth_fun : (fun y ↦ ⟪immersionSecondFundamentalForm I f y (V y) (W y),
      mvfderiv I f y (Z y)⟫) = fun _ ↦ (0 : ℝ) := by
    funext y
    rw [real_inner_comm]
    exact Submodule.inner_right_of_mem_orthogonal (LinearMap.mem_range_self _ (Z y))
      (immersionSecondFundamentalForm_mem_orthogonal (hf2 y) hg (V y) (W y))
  have hprod := TauCeti.mvfderiv_inner_apply (𝕜 := ℝ) hdII hdZ (U x)
  rw [horth_fun, mvfderiv_const, zero_apply] at hprod
  have hsplit : (fun y ↦ mvfderiv I (fun q ↦ mvfderiv I f q (W q)) y (V y)) =
      (fun y ↦ mvfderiv I f y (leviCivitaConnection I M W y (V y))) +
        fun y ↦ immersionSecondFundamentalForm I f y (V y) (W y) :=
    funext fun y ↦ mvfderiv_mvfderiv_eq_add_immersionSecondFundamentalForm (hf2 y) V (hWd y)
  have hd_split := congrArg (fun L ↦ L (U x)) (mvfderiv_add hdT hdII)
  simp only [add_apply] at hd_split
  rw [← hsplit] at hd_split
  have hgauss_nav :=
    (isLeviCivitaConnection_leviCivitaConnection (I := I) (M := M)).inner_apply_eq_inner_mvfderiv
      (hf2 x) (.of_forall hg) (hUd x) (hconnVWd x) (Z x)
  have hgauss_Z : ⟪immersionSecondFundamentalForm I f x (V x) (W x),
      mvfderiv I (fun y ↦ mvfderiv I f y (Z y)) x (U x)⟫ =
      ⟪immersionSecondFundamentalForm I f x (U x) (Z x),
        immersionSecondFundamentalForm I f x (V x) (W x)⟫ := by
    have horth_x : ⟪immersionSecondFundamentalForm I f x (V x) (W x),
        mvfderiv I f x (leviCivitaConnection I M Z x (U x))⟫ = 0 := by
      rw [real_inner_comm]
      exact Submodule.inner_right_of_mem_orthogonal (LinearMap.mem_range_self _ _)
        (immersionSecondFundamentalForm_mem_orthogonal (hf2 x) hg (V x) (W x))
    rw [mvfderiv_mvfderiv_eq_add_immersionSecondFundamentalForm (hf2 x) U (hZd x),
      inner_add_right, horth_x, zero_add, real_inner_comm]
  rw [hd_split, inner_add_left, ← hgauss_nav]
  linarith

/-! ### The Gauss curvature equation and its Ricci and scalar contractions -/

variable [T2Space M]

/-- **The Gauss curvature equation (*Theorema Egregium*).** For a smooth isometric immersion
`f : M → F` into a real inner product space `F`,
`Rm(u, v, w, z) = ⟪II(u, z), II(v, w)⟫ - ⟪II(u, w), II(v, z)⟫`. -/
theorem riemannCurvatureTensor_eq_gauss_immersion {f : M → F}
    (hf : ContMDiff I 𝓘(ℝ, F) ∞ f)
    (hg : ∀ y (v w : TangentSpace I y), ⟪v, w⟫ = ⟪mvfderiv I f y v, mvfderiv I f y w⟫)
    (x : M) (u v w z : TangentSpace I x) :
    (leviCivitaConnection I M).riemannCurvatureTensor x u v w z =
      ⟪immersionSecondFundamentalForm I f x u z,
          immersionSecondFundamentalForm I f x v w⟫ -
        ⟪immersionSecondFundamentalForm I f x u w,
          immersionSecondFundamentalForm I f x v z⟫ := by
  let _ : IsManifold I (minSmoothness ℝ 2) M :=
    IsManifold.of_le (m := minSmoothness ℝ 2) (n := ∞) (by simp)
  obtain ⟨X, hX, rfl⟩ := exists_contMDiff_section_eq I E ∞ u
  obtain ⟨Y, hY, rfl⟩ := exists_contMDiff_section_eq I E ∞ v
  obtain ⟨W, hW, rfl⟩ := exists_contMDiff_section_eq I E ∞ w
  obtain ⟨Z, hZ, rfl⟩ := exists_contMDiff_section_eq I E ∞ z
  have hXd : MDiff (T% X) := hX.mdifferentiable (by simp)
  have hYd : MDiff (T% Y) := hY.mdifferentiable (by simp)
  have hWd : MDiff (T% W) := hW.mdifferentiable (by simp)
  have hf2 : ContMDiffAt I 𝓘(ℝ, F) 2 f x := (hf x).of_le (by simp)
  have hgW : ContMDiff I 𝓘(ℝ, F) ∞ (fun y ↦ mvfderiv I f y (W y)) :=
    (hf.contMDiff_mvfderiv_apply (m := ∞) (by simp)).comp hW
  have hcomm := mvfderiv_mlieBracket hgW.contMDiffAt (by simp) (hXd x) (hYd x)
  have hbr_d : MDiffAt (T% (mlieBracket I X Y)) x :=
    ((contMDiff_mlieBracket hX hY) x).mdifferentiableAt (by simp)
  have hgauss_br :=
    (isLeviCivitaConnection_leviCivitaConnection (I := I) (M := M)).inner_apply_eq_inner_mvfderiv
      hf2 (.of_forall hg) hbr_d (hWd x) (Z x)
  rw [riemannCurvatureTensor_apply, curvatureTensor_apply (leviCivitaConnection I M) x hX hY hW,
    curvatureOperator_apply, inner_sub_left, inner_sub_left,
    inner_leviCivitaConnection_second_eq hf hg hX hY hW hZ x,
    inner_leviCivitaConnection_second_eq hf hg hY hX hW hZ x,
    hgauss_br, hcomm, inner_sub_left,
    immersionSecondFundamentalForm_symm hf2 (Y x) (Z x),
    real_inner_comm (immersionSecondFundamentalForm I f x (Z x) (Y x))]
  ring

/-- **Gauss Ricci contraction.** For a smooth isometric immersion `f : M → F` and any orthonormal
basis `b` of `T_x M`,
`Ric(u, v) = ⟪H_x, II_x(u, v)⟫ - ∑ k, ⟪II_x(u, b_k), II_x(v, b_k)⟫`. -/
theorem ricciTensor_eq_gauss_immersion {f : M → F}
    (hf : ContMDiff I 𝓘(ℝ, F) ∞ f)
    (hg : ∀ y (v w : TangentSpace I y), ⟪v, w⟫ = ⟪mvfderiv I f y v, mvfderiv I f y w⟫)
    {ι : Type*} [Fintype ι] (x : M) (b : OrthonormalBasis ι ℝ (TangentSpace I x))
    (u v : TangentSpace I x) :
    (leviCivitaConnection I M).ricciTensor x u v =
      ⟪immersionMeanCurvature I f x, immersionSecondFundamentalForm I f x u v⟫ -
        ∑ k, ⟪immersionSecondFundamentalForm I f x u (b k),
          immersionSecondFundamentalForm I f x v (b k)⟫ := by
  have hf2 : ContMDiffAt I 𝓘(ℝ, F) 2 f x := (hf x).of_le (by simp)
  rw [(leviCivitaConnection I M).ricciTensor_eq_sum_riemannCurvatureTensor x b u v,
    immersionMeanCurvature_eq_sum b, sum_inner, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [riemannCurvatureTensor_eq_gauss_immersion hf hg x (b k) u v (b k),
    immersionSecondFundamentalForm_symm hf2 (b k) v,
    real_inner_comm (immersionSecondFundamentalForm I f x v (b k))]

/-- **Gauss scalar curvature contraction.** For a smooth isometric immersion `f : M → F` and any
orthonormal basis `b` of `T_x M`,
`Sc(x) = ‖H_x‖² - ∑ j, ∑ k, ‖II_x(b_j, b_k)‖²`. -/
theorem scalarCurvature_eq_gauss_immersion {f : M → F}
    (hf : ContMDiff I 𝓘(ℝ, F) ∞ f)
    (hg : ∀ y (v w : TangentSpace I y), ⟪v, w⟫ = ⟪mvfderiv I f y v, mvfderiv I f y w⟫)
    {ι : Type*} [Fintype ι] (x : M) (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    (leviCivitaConnection I M).scalarCurvature x =
      ‖immersionMeanCurvature I f x‖ ^ 2 -
        ∑ j, ∑ k, ‖immersionSecondFundamentalForm I f x (b j) (b k)‖ ^ 2 := by
  rw [(leviCivitaConnection I M).scalarCurvature_eq_sum x b]
  have hric (j : ι) : (leviCivitaConnection I M).ricciTensor x (b j) (b j) =
      ⟪immersionMeanCurvature I f x, immersionSecondFundamentalForm I f x (b j) (b j)⟫ -
        ∑ k, ‖immersionSecondFundamentalForm I f x (b j) (b k)‖ ^ 2 := by
    rw [ricciTensor_eq_gauss_immersion hf hg x b (b j) (b j)]
    simp only [real_inner_self_eq_norm_sq]
  simp only [hric, Finset.sum_sub_distrib, ← inner_sum, ← immersionMeanCurvature_eq_sum b,
    real_inner_self_eq_norm_sq]

end ImmersionSecondFundamentalForm

end RiemannianGeometry

end
