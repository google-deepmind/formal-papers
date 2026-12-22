module

public import PaperLib.Geometry.PseudoRiemannian.Collineation
public import PaperLib.Geometry.PseudoRiemannian.ConformalCalculus
public import PaperLib.Geometry.PseudoRiemannian.Curvature
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.SecondCovariantDerivative

import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.SecondCovariantDerivative
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Lie Derivatives of Bilinear Tensors and Yano's Conformal Lie–Ricci Formula

This module develops the pointwise section-applied Lie derivative of bilinear pairings, the
affine-connection Lie-derivative tensor `𝓛_V ∇` for an arbitrary smooth affine connection `cov`
(generalizing `PseudoRiemannian.lieDerivConnTensor` from `g.leviCivitaConnection`), Yano's Koszul
inversion and Palatini curvature identities, and Yano's conformal Lie–Ricci formula for smooth
conformal Killing vector fields on arbitrary smooth pseudo-Riemannian manifolds without
positivity (`[RiemannianBundle]`) assumptions.

## Main declarations

- `PseudoRiemannian.lieDerivOneForm`, `lieDerivOneForm_def`, `PseudoRiemannian.lieDerivBilinApply`,
  `lieDerivBilinApply_def`, `lieDerivBilinApply_add`, `lieDerivBilinApply_smul_fun`,
  `lieDerivBilinApply_rankOne`, `lieDerivBilinApply_metric_eq_lieDerivMetric`,
  `PseudoRiemannian.lieDerivRicci`, `lieDerivRicci_def`:
  intrinsic Lie derivative of 1-forms, unbundled bilinear pairings, and the Ricci tensor.
- `PseudoRiemannian.lieDerivAffineConn`, `lieDerivAffineConn_def`,
  `lieDerivAffineConn_leviCivitaConnection_eq`, `lieDerivAffineConn_eq_mlieBracket`,
  `lieDerivAffineConn_comm`, `two_mul_apply_lieDerivAffineConn`,
  `IsConformalKillingWith.lieDerivAffineConn_eq`:
  Yano's affine-connection Lie-derivative tensor, bridge to `lieDerivConnTensor`, symmetry,
  Koszul inversion, and conformal Killing form.
- `PseudoRiemannian.covDerivLieDerivConn`, `covDerivLieDerivConn_def`,
  `PseudoRiemannian.lieDerivCurvature`, `lieDerivCurvature_def`,
  `lieDerivCurvature_eq_sub_covDerivLieDerivConn`, `lieDerivRicci_eq_sum_lieDerivCurvature`:
  Yano's Palatini identity and Ricci contraction in a `g`-dual basis.
- `PseudoRiemannian.IsConformalKillingWith.lieDerivRicci_eq`:
  Yano's pseudo-Riemannian conformal Lie–Ricci formula
  `(𝓛_V Ric)(U, W) = -(dim M - 2) Hess_Φ(U, W) - (Δ_g Φ) g(U, W)`.

## References

- K. Yano, *Integral Formulas in Riemannian Geometry*, Marcel Dekker, 1970, Chapter II.
- B. O'Neill, *Semi-Riemannian Geometry*, Academic Press, 1983, Chapters 3 and 9.
- W. Kühnel and H.-B. Rademacher, *Conformal vector fields on pseudo-Riemannian spaces*,
  Differential Geom. Appl. 7 (1997), 237–250.
* Soumendu Roy, Santu Dey, Arindam Bhattacharyya, *Geometrical structure in a perfect fluid
  spacetime with conformal Ricci-Yamabe soliton*, arXiv:2105.11142 (2021) (source licensed under
  CC BY 4.0).
-/

public section

open Bundle CovariantDerivative FiberBundle Manifold TauCeti.Manifold VectorField
open scoped ContDiff Manifold Topology

noncomputable section

namespace PseudoRiemannian

/-! ### 1. Lie Derivative of 1-Forms, Bilinear Tensor Fields, and Ricci Curvature -/

section LieDerivBilin

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The **Lie derivative of a 1-form** `α` along a vector field `V`, evaluated on `U` at `x`:
`(𝓛_V α)(U)_x = V_x(α(U)) - α_x([V, U]_x)`. -/
def lieDerivOneForm (α : (x : M) → TangentSpace I x → ℝ)
    (V U : Π x : M, TangentSpace I x) (x : M) : ℝ :=
  mvfderiv I (fun y ↦ α y (U y)) x (V x) - α x (mlieBracket I V U x)

theorem lieDerivOneForm_def (α : (x : M) → TangentSpace I x → ℝ)
    (V U : Π x : M, TangentSpace I x) (x : M) :
    lieDerivOneForm α V U x =
      mvfderiv I (fun y ↦ α y (U y)) x (V x) - α x (mlieBracket I V U x) := by rfl

/-- The **Lie derivative of a bilinear tensor field** `B` along a vector field `V`, evaluated on
`(U, W)` at `x`: `(𝓛_V B)(U, W)_x = V_x(B(U, W)) - B_x([V, U]_x, W_x) - B_x(U_x, [V, W]_x)`. -/
def lieDerivBilinApply (B : (x : M) → TangentSpace I x → TangentSpace I x → ℝ)
    (V U W : Π x : M, TangentSpace I x) (x : M) : ℝ :=
  mvfderiv I (fun y ↦ B y (U y) (W y)) x (V x) -
    B x (mlieBracket I V U x) (W x) - B x (U x) (mlieBracket I V W x)

theorem lieDerivBilinApply_def (B : (x : M) → TangentSpace I x → TangentSpace I x → ℝ)
    (V U W : Π x : M, TangentSpace I x) (x : M) :
    lieDerivBilinApply B V U W x =
      mvfderiv I (fun y ↦ B y (U y) (W y)) x (V x) -
        B x (mlieBracket I V U x) (W x) - B x (U x) (mlieBracket I V W x) := by rfl

/-- Additivity of `lieDerivBilinApply` for bilinear tensor fields pairing `U, W` to functions
differentiable at `x`. -/
theorem lieDerivBilinApply_add {B₁ B₂ : (x : M) → TangentSpace I x → TangentSpace I x → ℝ}
    {V U W : Π x : M, TangentSpace I x} {x : M}
    (hB₁ : MDiffAt (fun y ↦ B₁ y (U y) (W y)) x) (hB₂ : MDiffAt (fun y ↦ B₂ y (U y) (W y)) x) :
    lieDerivBilinApply (fun y u w ↦ B₁ y u w + B₂ y u w) V U W x =
      lieDerivBilinApply B₁ V U W x + lieDerivBilinApply B₂ V U W x := by
  simp only [lieDerivBilinApply_def,
    show (fun y ↦ B₁ y (U y) (W y) + B₂ y (U y) (W y)) =
      (fun y ↦ B₁ y (U y) (W y)) + fun y ↦ B₂ y (U y) (W y) from rfl,
    mvfderiv_add hB₁ hB₂, add_apply]; ring

/-- Leibniz rule for the Lie derivative of a scalar-function multiple `f B` of a differentiable
bilinear tensor field `B`. -/
theorem lieDerivBilinApply_smul_fun {f : M → ℝ}
    {B : (x : M) → TangentSpace I x → TangentSpace I x → ℝ}
    {V U W : Π x : M, TangentSpace I x} {x : M}
    (hf : MDiffAt f x) (hB : MDiffAt (fun y ↦ B y (U y) (W y)) x) :
    lieDerivBilinApply (fun y u w ↦ f y * B y u w) V U W x =
      mvfderiv I f x (V x) * B x (U x) (W x) + f x * lieDerivBilinApply B V U W x := by
  simp only [lieDerivBilinApply_def,
    show (fun y ↦ f y * B y (U y) (W y)) = f * fun y ↦ B y (U y) (W y) from rfl,
    mvfderiv_mul hf hB, add_apply, smul_apply, smul_eq_mul]; ring

/-- Product rule for the Lie derivative of a rank-one symmetric bilinear tensor `α ⊗ α`. -/
theorem lieDerivBilinApply_rankOne {α : (x : M) → TangentSpace I x → ℝ}
    {V U W : Π x : M, TangentSpace I x} {x : M}
    (hU : MDiffAt (fun y ↦ α y (U y)) x) (hW : MDiffAt (fun y ↦ α y (W y)) x) :
    lieDerivBilinApply (fun y u w ↦ α y u * α y w) V U W x =
      lieDerivOneForm α V U x * α x (W x) + α x (U x) * lieDerivOneForm α V W x := by
  simp only [lieDerivBilinApply_def, lieDerivOneForm_def,
    show (fun y ↦ α y (U y) * α y (W y)) = (fun y ↦ α y (U y)) * fun y ↦ α y (W y) from rfl,
    mvfderiv_mul hU hW, add_apply, smul_apply, smul_eq_mul]; ring

/-- For a Levi-Civita connection of a smooth nondegenerate metric `g`, the intrinsic Lie
derivative `lieDerivBilinApply g` coincides with `g.lieDerivMetric cov`. -/
theorem lieDerivBilinApply_metric_eq_lieDerivMetric [FiniteDimensional ℝ E] [IsManifold I ∞ M]
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    (hcov : g.IsLeviCivitaConnection cov) {V U W : Π x : M, TangentSpace I x} {x : M}
    (hV : MDiffAt (T% V) x) (hU : MDiffAt (T% U) x) (hW : MDiffAt (T% W) x) :
    lieDerivBilinApply (fun y u w ↦ g y u w) V U W x = g.lieDerivMetric cov V x (U x) (W x) := by
  rw [lieDerivBilinApply_def, (hcov.lieDerivMetric_eq_mvfderiv hV hU hW).symm]

section RicciDef
variable [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M]
  (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
  [ContMDiffCovariantDerivative cov ∞]

/-- The **Lie derivative of the Ricci tensor** along `V`, evaluated on `(U, W)` at `x`:
`(𝓛_V Ric)(U, W)_x = V_x(Ric(U, W)) - Ric_x([V, U]_x, W_x) - Ric_x(U_x, [V, W]_x)`. -/
def lieDerivRicci (V U W : Π x : M, TangentSpace I x) (x : M) : ℝ :=
  lieDerivBilinApply (fun y u w ↦ cov.ricciTensor y u w) V U W x

theorem lieDerivRicci_def (V U W : Π x : M, TangentSpace I x) (x : M) :
    lieDerivRicci cov V U W x =
      mvfderiv I (fun y ↦ cov.ricciTensor y (U y) (W y)) x (V x) -
        cov.ricciTensor x (mlieBracket I V U x) (W x) -
        cov.ricciTensor x (U x) (mlieBracket I V W x) := by
  rw [lieDerivRicci, lieDerivBilinApply_def]
end RicciDef
end LieDerivBilin

/-! ### 2. Connection Lie-Derivative Tensor, Koszul Inversion, and Palatini Identity -/
section YanoCalculus
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

section ConnTensorDefs
variable (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
  [ContMDiffCovariantDerivative cov ∞]

/-- **Yano's connection Lie-derivative tensor** `(𝓛_V ∇)(u, w) = ∇²V(u, w) + R(V, u) w` for a
smooth covariant derivative `cov` on the tangent bundle. -/
def lieDerivAffineConn (V : Π x : M, TangentSpace I x) (x : M)
    (u w : TangentSpace I x) : TangentSpace I x :=
  cov.secondCovariantDerivative cov V x u w + cov.curvatureTensor x (V x) u w

theorem lieDerivAffineConn_def (V : Π x : M, TangentSpace I x) (x : M) (u w : TangentSpace I x) :
    lieDerivAffineConn cov V x u w =
      cov.secondCovariantDerivative cov V x u w + cov.curvatureTensor x (V x) u w := by rfl

/-- For the Levi-Civita connection of a smooth nondegenerate metric `g`, `lieDerivAffineConn`
agrees definitionally with `PseudoRiemannian.lieDerivConnTensor g`. -/
theorem lieDerivAffineConn_leviCivitaConnection_eq
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (V : Π x : M, TangentSpace I x) (x : M) (u w : TangentSpace I x) :
    lieDerivAffineConn g.leviCivitaConnection V x u w = lieDerivConnTensor g V x u w := by
  rw [lieDerivAffineConn_def, lieDerivConnTensor_def]

/-- The covariant derivative `(∇_X (𝓛_V ∇))(U, W)` of Yano's connection Lie-derivative tensor. -/
def covDerivLieDerivConn (V X U W : Π x : M, TangentSpace I x) (x : M) : TangentSpace I x :=
  cov (fun y ↦ lieDerivAffineConn cov V y (U y) (W y)) x (X x) -
    lieDerivAffineConn cov V x (cov U x (X x)) (W x) -
    lieDerivAffineConn cov V x (U x) (cov W x (X x))

theorem covDerivLieDerivConn_def (V X U W : Π x : M, TangentSpace I x) (x : M) :
    covDerivLieDerivConn cov V X U W x =
      cov (fun y ↦ lieDerivAffineConn cov V y (U y) (W y)) x (X x) -
        lieDerivAffineConn cov V x (cov U x (X x)) (W x) -
        lieDerivAffineConn cov V x (U x) (cov W x (X x)) := by rfl

/-- The Lie derivative `(𝓛_V R)(X, U) W` of the `(1, 3)` curvature tensor along `V`. -/
def lieDerivCurvature (V X U W : Π x : M, TangentSpace I x) (x : M) : TangentSpace I x :=
  mlieBracket I V (fun y ↦ cov.curvatureTensor y (X y) (U y) (W y)) x -
    cov.curvatureTensor x (mlieBracket I V X x) (U x) (W x) -
    cov.curvatureTensor x (X x) (mlieBracket I V U x) (W x) -
    cov.curvatureTensor x (X x) (U x) (mlieBracket I V W x)

theorem lieDerivCurvature_def (V X U W : Π x : M, TangentSpace I x) (x : M) :
    lieDerivCurvature cov V X U W x =
      mlieBracket I V (fun y ↦ cov.curvatureTensor y (X y) (U y) (W y)) x -
        cov.curvatureTensor x (mlieBracket I V X x) (U x) (W x) -
        cov.curvatureTensor x (X x) (mlieBracket I V U x) (W x) -
        cov.curvatureTensor x (X x) (U x) (mlieBracket I V W x) := by rfl
end ConnTensorDefs

section ConnTensorAlgebra
variable {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
  [ContMDiffCovariantDerivative cov ∞]

@[simp] private theorem lieDerivAffineConn_add_left (V : Π x : M, TangentSpace I x) (x : M)
    (u₁ u₂ w : TangentSpace I x) : lieDerivAffineConn cov V x (u₁ + u₂) w =
      lieDerivAffineConn cov V x u₁ w + lieDerivAffineConn cov V x u₂ w := by
  simp only [lieDerivAffineConn_def, map_add, LinearMap.add_apply]; abel

@[simp] private theorem lieDerivAffineConn_smul_left (V : Π x : M, TangentSpace I x) (x : M)
    (c : ℝ) (u w : TangentSpace I x) :
    lieDerivAffineConn cov V x (c • u) w = c • lieDerivAffineConn cov V x u w := by
  simp only [lieDerivAffineConn_def, map_smul, LinearMap.smul_apply, smul_add]

@[simp] private theorem lieDerivAffineConn_add_right (V : Π x : M, TangentSpace I x) (x : M)
    (u w₁ w₂ : TangentSpace I x) : lieDerivAffineConn cov V x u (w₁ + w₂) =
      lieDerivAffineConn cov V x u w₁ + lieDerivAffineConn cov V x u w₂ := by
  simp only [lieDerivAffineConn_def, map_add]; abel

@[simp] private theorem lieDerivAffineConn_smul_right (V : Π x : M, TangentSpace I x) (x : M)
    (c : ℝ) (u w : TangentSpace I x) :
    lieDerivAffineConn cov V x u (c • w) = c • lieDerivAffineConn cov V x u w := by
  simp only [lieDerivAffineConn_def, map_smul, smul_add]

private theorem lieDerivAffineConn_sum_left {ι : Type*} (s : Finset ι)
    (V : Π x : M, TangentSpace I x) (x : M) (u : ι → TangentSpace I x) (w : TangentSpace I x) :
    lieDerivAffineConn cov V x (∑ i ∈ s, u i) w = ∑ i ∈ s, lieDerivAffineConn cov V x (u i) w :=
  map_sum ({ toFun := fun z ↦ lieDerivAffineConn cov V x z w
             map_add' := fun _ _ ↦ by simp, map_smul' := fun _ _ ↦ by simp } :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x) u s

/-- **Intrinsic Lie-bracket formula for `𝓛_V ∇`**: for a torsion-free connection `cov` and smooth
vector fields `V`, `U`, `W`, `(𝓛_V ∇)(U, W) = [V, ∇_U W] - ∇_{[V, U]} W - ∇_U [V, W]`. -/
theorem lieDerivAffineConn_eq_mlieBracket (ht : cov.torsion = 0)
    {V U W : Π x : M, TangentSpace I x}
    (hV : CMDiff ∞ (T% V)) (hU : CMDiff ∞ (T% U)) (hW : CMDiff ∞ (T% W)) (x : M) :
    lieDerivAffineConn cov V x (U x) (W x) =
      mlieBracket I V (fun y ↦ cov W y (U y)) x -
        cov W x (mlieBracket I V U x) - cov (mlieBracket I V W) x (U x) := by
  have ht' := (isTorsionFree_iff_torsion_eq_zero cov).2 ht
  have hbr1 : mlieBracket I V (fun y ↦ cov W y (U y)) x =
      cov (fun y ↦ cov W y (U y)) x (V x) - cov V x (cov W x (U x)) :=
    ((isTorsionFree_iff cov).1 ht' (hV.mdifferentiableAt (by simp))
      ((cov.contMDiff_apply hU hW).mdifferentiableAt (by simp))).symm
  rw [lieDerivAffineConn_def, cov.secondCovariantDerivative_apply cov hV x hW (U x),
    cov.curvatureTensor_apply x hV hU hW, curvatureOperator_apply, hbr1,
    cov.covariantDerivative_mlieBracket_apply_eq_sub_of_torsion_free ht' hV hW x (U x)]; abel

/-- **Symmetry of `𝓛_V ∇`**: `(𝓛_V ∇)(u, w) = (𝓛_V ∇)(w, u)` for a torsion-free connection `cov`
and smooth vector field `V`. -/
theorem lieDerivAffineConn_comm (ht : cov.torsion = 0)
    {V : Π x : M, TangentSpace I x} (hV : CMDiff ∞ (T% V)) (x : M) (u w : TangentSpace I x) :
    lieDerivAffineConn cov V x u w = lieDerivAffineConn cov V x w u := by
  have ht' := (isTorsionFree_iff_torsion_eq_zero cov).2 ht
  have hricci := cov.secondCovariantDerivative_sub_swap_of_isTorsionFree cov ht' hV x u w
  apply sub_eq_zero.mp
  calc lieDerivAffineConn cov V x u w - lieDerivAffineConn cov V x w u
      = (cov.secondCovariantDerivative cov V x u w - cov.secondCovariantDerivative cov V x w u) +
          cov.curvatureTensor x (V x) u w - cov.curvatureTensor x (V x) w u := by
        simp only [lieDerivAffineConn_def]; abel
    _ = cov.curvatureTensor x u w (V x) + cov.curvatureTensor x w (V x) u +
          cov.curvatureTensor x (V x) u w := by
        rw [hricci, cov.curvatureTensor_antisymm x w (V x), LinearMap.neg_apply]; abel
    _ = 0 := cov.curvatureTensor_cyclic_eq_zero ht x u w (V x)

private theorem contMDiff_lieDerivAffineConn_apply (ht : cov.torsion = 0)
    {V U W : Π x : M, TangentSpace I x}
    (hV : CMDiff ∞ (T% V)) (hU : CMDiff ∞ (T% U)) (hW : CMDiff ∞ (T% W)) :
    CMDiff ∞ (T% (fun y ↦ lieDerivAffineConn cov V y (U y) (W y))) :=
  (((contMDiff_mlieBracket hV (cov.contMDiff_apply hU hW)).sub_section
    (cov.contMDiff_apply (contMDiff_mlieBracket hV hU) hW)).sub_section
    (cov.contMDiff_apply hU (contMDiff_mlieBracket hV hW))).congr fun y ↦
    TotalSpace.ext rfl (heq_of_eq (lieDerivAffineConn_eq_mlieBracket ht hV hU hW y))
end ConnTensorAlgebra

section MetricKoszul
variable {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
  {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
  [ContMDiffCovariantDerivative cov ∞]

omit [FiniteDimensional ℝ E] [T2Space M] in
private theorem mdifferentiableAt_cov_section {V : Π x : M, TangentSpace I x} (hV : CMDiff ∞ (T% V))
    (x : M) : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun z : M ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y (cov V y)) x :=
  ((ContMDiffCovariantDerivative.contMDiff.contMDiff (by simpa using hV.contMDiffOn) :
    ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] E) y (cov V y)) Set.univ).contMDiffAt
    Filter.univ_mem).mdifferentiableAt (by simp)

omit [T2Space M] in
private theorem mdifferentiableAt_lieDerivMetric_apply {V Y Z : Π x : M, TangentSpace I x} {x : M}
    (hV : CMDiff ∞ (T% V)) (hY : MDiffAt (T% Y) x) (hZ : MDiffAt (T% Z) x) :
    MDiffAt (fun y ↦ (g.lieDerivMetric cov V y).toContinuousBilinearMap (Y y) (Z y)) x := by
  have hc := mdifferentiableAt_cov_section (cov := cov) hV x
  rw [show (fun y ↦ (g.lieDerivMetric cov V y).toContinuousBilinearMap (Y y) (Z y)) =
        (fun y ↦ g y (cov V y (Y y)) (Z y)) + fun y ↦ g y (Y y) (cov V y (Z y)) from
      funext fun y ↦ g.lieDerivMetric_apply cov V y (Y y) (Z y)]
  exact (g.mdifferentiableAt_apply (by simp) (hc.clm_bundle_apply hY) hZ).add
    (g.mdifferentiableAt_apply (by simp) hY (hc.clm_bundle_apply hZ))

private theorem derivBilinearTensor_lieDerivMetric_cov (hcov : g.IsLeviCivitaConnection cov)
    {V : Π x : M, TangentSpace I x} (hV : CMDiff ∞ (T% V)) (x : M) (u v w : TangentSpace I x) :
    cov.derivBilinearTensor (fun y ↦ (g.lieDerivMetric cov V y).toContinuousBilinearMap)
        x u v w =
      g x (lieDerivAffineConn cov V x w u) v + g x u (lieDerivAffineConn cov V x w v) := by
  obtain ⟨U, hU, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
  obtain ⟨W, hW, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ v
  have hUd := hU.mdifferentiableAt (x := x) (by simp)
  have hWd := hW.mdifferentiableAt (x := x) (by simp)
  have hc := mdifferentiableAt_cov_section (cov := cov) hV x
  have hVUd := hc.clm_bundle_apply hUd; have hVWd := hc.clm_bundle_apply hWd
  rw [cov.derivBilinearTensor_apply
      (fun _ _ hσ hτ ↦ mdifferentiableAt_lieDerivMetric_apply hV hσ hτ) hUd hWd w,
    show (fun y ↦ (g.lieDerivMetric cov V y).toContinuousBilinearMap (U y) (W y)) =
        (fun y ↦ g y (cov V y (U y)) (W y)) + fun y ↦ g y (U y) (cov V y (W y)) from
      funext fun y ↦ g.lieDerivMetric_apply cov V y (U y) (W y),
    mvfderiv_add (g.mdifferentiableAt_apply (by simp) hVUd hWd)
      (g.mdifferentiableAt_apply (by simp) hUd hVWd),
    add_apply, hcov.isMetricCompatible.mvfderiv_eq hVUd hWd w,
    hcov.isMetricCompatible.mvfderiv_eq hUd hVWd w]
  simp only [LinearMap.toContinuousBilinearMap_apply, g.lieDerivMetric_apply,
    lieDerivAffineConn_def, cov.secondCovariantDerivative_apply cov hV x hU w,
    cov.secondCovariantDerivative_apply cov hV x hW w, map_add, add_apply, map_sub, sub_apply]
  have hskew := hcov.apply_curvatureTensor_eq_neg x (V x) w (U x) (W x); linarith

/-- **Yano's Koszul inversion formula** for a pseudo-Riemannian Levi-Civita connection:
`2 g((𝓛_V ∇)(u, w), z) = (∇_u (𝓛_V g))(w, z) + (∇_w (𝓛_V g))(z, u) - (∇_z (𝓛_V g))(u, w)`. -/
theorem two_mul_apply_lieDerivAffineConn (hcov : g.IsLeviCivitaConnection cov)
    {V : Π x : M, TangentSpace I x} (hV : CMDiff ∞ (T% V)) (x : M) (u w z : TangentSpace I x) :
    2 * g x (lieDerivAffineConn cov V x u w) z =
      cov.derivBilinearTensor (fun y ↦ (g.lieDerivMetric cov V y).toContinuousBilinearMap) x w z u +
        cov.derivBilinearTensor (fun y ↦ (g.lieDerivMetric cov V y).toContinuousBilinearMap)
          x z u w -
        cov.derivBilinearTensor (fun y ↦ (g.lieDerivMetric cov V y).toContinuousBilinearMap)
          x u w z := by
  rw [derivBilinearTensor_lieDerivMetric_cov hcov hV x w z u,
    derivBilinearTensor_lieDerivMetric_cov hcov hV x z u w,
    derivBilinearTensor_lieDerivMetric_cov hcov hV x u w z,
    lieDerivAffineConn_comm hcov.torsion hV x w u, lieDerivAffineConn_comm hcov.torsion hV x z u,
    lieDerivAffineConn_comm hcov.torsion hV x z w, g.apply_comm x w, g.apply_comm x z,
    g.apply_comm x u]; ring

private theorem derivBilinearTensor_lieDerivMetric_cov_conformal
    (hcov : g.IsLeviCivitaConnection cov) {Φ : M → ℝ} {V : Π x : M, TangentSpace I x}
    (hV : IsConformalKillingWith g cov Φ V) (hdim : 0 < Module.finrank ℝ E)
    (x : M) (u w a : TangentSpace I x) :
    cov.derivBilinearTensor (fun y ↦ (g.lieDerivMetric cov V y).toContinuousBilinearMap)
        x u w a = 2 * mvfderiv I Φ x a * g x u w := by
  have hΦd := (hV.contMDiff_conformalFactor hdim).mdifferentiableAt (x := x) (by simp)
  obtain ⟨U, hU, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
  obtain ⟨W, hW, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ w
  have hUd := hU.mdifferentiableAt (x := x) (by simp)
  have hWd := hW.mdifferentiableAt (x := x) (by simp)
  have hmul := congrArg (fun L : TangentSpace I x →L[ℝ] ℝ ↦ L a)
    (mvfderiv_mul (hΦd.const_smul (2 : ℝ)) (g.mdifferentiableAt_apply (by simp) hUd hWd))
  rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    TauCeti.mvfderiv_const_smul_field, smul_apply, smul_eq_mul,
    hcov.isMetricCompatible.mvfderiv_eq hUd hWd a] at hmul
  rw [cov.derivBilinearTensor_apply
      (fun _ _ h₁ h₂ ↦ mdifferentiableAt_lieDerivMetric_apply hV.contMDiff h₁ h₂) hUd hWd a,
    show (fun y ↦ (g.lieDerivMetric cov V y).toContinuousBilinearMap (U y) (W y)) =
        ((2 : ℝ) • Φ) * fun y ↦ g y (U y) (W y) from funext fun y ↦ by
      simpa [LinearMap.toContinuousBilinearMap_apply, mul_assoc] using
        hV.lieDerivMetric_eq y (U y) (W y),
    hmul]
  simp only [LinearMap.toContinuousBilinearMap_apply, Pi.smul_apply, smul_eq_mul,
    hV.lieDerivMetric_eq x (cov U x a) (W x), hV.lieDerivMetric_eq x (U x) (cov W x a)]; ring

/-- **Yano's conformal connection Lie-derivative formula**: for a conformal Killing field `V`
with factor `Φ`, `(𝓛_V ∇)(u, w) = dΦ_x(u) w + dΦ_x(w) u - g_x(u, w) grad_g Φ(x)`. -/
theorem IsConformalKillingWith.lieDerivAffineConn_eq (hcov : g.IsLeviCivitaConnection cov)
    {Φ : M → ℝ} {V : Π x : M, TangentSpace I x} (hV : IsConformalKillingWith g cov Φ V)
    (x : M) (u w : TangentSpace I x) : lieDerivAffineConn cov V x u w =
      mvfderiv I Φ x u • w + mvfderiv I Φ x w • u - g x u w • grad g Φ x := by
  rcases Nat.eq_zero_or_pos (Module.finrank ℝ E) with hzero | hdim
  · exact (Module.finrank_zero_iff.mp (by rw [TauCeti.finrank_tangentSpace, hzero])).elim _ _
  apply (g.flat x).injective; ext z; rw [g.flat_apply_apply, g.flat_apply_apply]
  have h2 := two_mul_apply_lieDerivAffineConn hcov hV.contMDiff x u w z
  rw [derivBilinearTensor_lieDerivMetric_cov_conformal hcov hV hdim x w z u,
    derivBilinearTensor_lieDerivMetric_cov_conformal hcov hV hdim x z u w,
    derivBilinearTensor_lieDerivMetric_cov_conformal hcov hV hdim x u w z] at h2
  simp only [map_sub, map_add, map_smul, sub_apply, add_apply, smul_apply, smul_eq_mul,
    apply_grad_apply, g.apply_comm x u z] at h2 ⊢; linarith
end MetricKoszul

section PalatiniAndRicci
variable {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
  [ContMDiffCovariantDerivative cov ∞]

/-- **Yano's Palatini identity**: for a torsion-free smooth connection `cov` and smooth vector
fields `V`, `X`, `U`, `W`,
`(𝓛_V R)(X, U) W = (∇_X (𝓛_V ∇))(U, W) - (∇_U (𝓛_V ∇))(X, W)`. -/
theorem lieDerivCurvature_eq_sub_covDerivLieDerivConn (ht : cov.torsion = 0)
    {V X U W : Π x : M, TangentSpace I x} (hV : CMDiff ∞ (T% V)) (hX : CMDiff ∞ (T% X))
    (hU : CMDiff ∞ (T% U)) (hW : CMDiff ∞ (T% W)) (x : M) :
    lieDerivCurvature cov V X U W x =
      covDerivLieDerivConn cov V X U W x - covDerivLieDerivConn cov V U X W x := by
  have ht' := (isTorsionFree_iff_torsion_eq_zero cov).2 ht
  have hcovL {A B : Π y : M, TangentSpace I y} (hA : CMDiff ∞ (T% A)) (hB : CMDiff ∞ (T% B)) :
      cov (fun y ↦ lieDerivAffineConn cov V y (B y) (W y)) x (A x) =
        mlieBracket I V (fun y ↦ cov (fun z ↦ cov W z (B z)) y (A y)) x -
          lieDerivAffineConn cov V x (A x) (cov W x (B x)) -
          cov (fun y ↦ cov W y (B y)) x (mlieBracket I V A x) -
          cov (fun y ↦ cov (mlieBracket I V W) y (B y)) x (A x) -
          cov (fun y ↦ cov W y (mlieBracket I V B y)) x (A x) := by
    have hBW := cov.contMDiff_apply hB hW; have h1 := contMDiff_mlieBracket hV hBW
    have h2 := cov.contMDiff_apply hB (contMDiff_mlieBracket hV hW)
    have h3 := cov.contMDiff_apply (contMDiff_mlieBracket hV hB) hW
    rw [show (fun y ↦ lieDerivAffineConn cov V y (B y) (W y)) =
          (mlieBracket I V (fun y ↦ cov W y (B y)) - fun y ↦ cov W y (mlieBracket I V B y)) -
          fun y ↦ cov (mlieBracket I V W) y (B y) from
        funext fun y ↦ lieDerivAffineConn_eq_mlieBracket ht hV hB hW y,
      cov.isCovariantDerivativeOnUniv.sub (x := x)
        ((h1.sub_section h3).mdifferentiableAt (by simp)) (h2.mdifferentiableAt (by simp)),
      sub_apply, cov.isCovariantDerivativeOnUniv.sub (x := x)
        (h1.mdifferentiableAt (by simp)) (h3.mdifferentiableAt (by simp)), sub_apply,
      show cov (mlieBracket I V (fun y ↦ cov W y (B y))) x (A x) =
        mlieBracket I V (fun y ↦ cov (fun z ↦ cov W z (B z)) y (A y)) x -
          cov (fun y ↦ cov W y (B y)) x (mlieBracket I V A x) -
          lieDerivAffineConn cov V x (A x) (cov W x (B x)) from by
        rw [lieDerivAffineConn_eq_mlieBracket ht hV hA hBW x]; abel]; abel
  have hUW := cov.contMDiff_apply hU hW; have hXW := cov.contMDiff_apply hX hW
  have hX_UW := cov.contMDiff_apply hX hUW; have hU_XW := cov.contMDiff_apply hU hXW
  have hbrXU := contMDiff_mlieBracket hX hU
  have hbrR : mlieBracket I V (fun y ↦ cov.curvatureTensor y (X y) (U y) (W y)) x =
      mlieBracket I V (fun y ↦ cov (fun z ↦ cov W z (U z)) y (X y)) x -
        mlieBracket I V (fun y ↦ cov (fun z ↦ cov W z (X z)) y (U y)) x -
        mlieBracket I V (fun y ↦ cov W y (mlieBracket I X U y)) x := by
    rw [show (fun y ↦ cov.curvatureTensor y (X y) (U y) (W y)) =
          ((fun y ↦ cov (fun z ↦ cov W z (U z)) y (X y)) -
            fun y ↦ cov (fun z ↦ cov W z (X z)) y (U y)) -
          fun y ↦ cov W y (mlieBracket I X U y) from
        funext fun y ↦ by rw [cov.curvatureTensor_apply y hX hU hW, curvatureOperator_apply]; rfl,
      sub_eq_add_neg, mlieBracket_add_right ((hX_UW.sub_section hU_XW).mdifferentiableAt (by simp))
        ((cov.contMDiff_apply hbrXU hW).neg_section.mdifferentiableAt (by simp)),
      mlieBracket_neg_right, sub_eq_add_neg, mlieBracket_add_right
        (hX_UW.mdifferentiableAt (by simp)) (hU_XW.neg_section.mdifferentiableAt (by simp)),
      mlieBracket_neg_right]; abel
  let _ : IsManifold I (minSmoothness ℝ 3) M := IsManifold.of_le (n := ∞) (by simp)
  have hLbr_eq := lieDerivAffineConn_eq_mlieBracket ht hV hbrXU hW x
  rw [VectorField.leibniz_identity_mlieBracket_apply
    ((hV.of_le (by simp [minSmoothness_of_isRCLikeNormedField])).contMDiffAt (x := x))
    ((hX.of_le (by simp [minSmoothness_of_isRCLikeNormedField])).contMDiffAt (x := x))
    ((hU.of_le (by simp [minSmoothness_of_isRCLikeNormedField])).contMDiffAt (x := x)),
    map_add] at hLbr_eq
  have hLsub : lieDerivAffineConn cov V x (cov U x (X x)) (W x) =
      lieDerivAffineConn cov V x (cov X x (U x)) (W x) +
        lieDerivAffineConn cov V x (mlieBracket I X U x) (W x) := by
    rw [eq_add_of_sub_eq ((isTorsionFree_iff cov).1 ht' (hX.mdifferentiableAt (x := x) (by simp))
      (hU.mdifferentiableAt (x := x) (by simp))), lieDerivAffineConn_add_left, add_comm]
  rw [lieDerivCurvature_def, covDerivLieDerivConn_def, covDerivLieDerivConn_def,
    hcovL hX hU, hcovL hU hX, hbrR,
    cov.curvatureTensor_apply x (contMDiff_mlieBracket hV hX) hU hW,
    cov.curvatureTensor_apply x hX (contMDiff_mlieBracket hV hU) hW,
    cov.curvatureTensor_apply x hX hU (contMDiff_mlieBracket hV hW),
    curvatureOperator_apply, curvatureOperator_apply, curvatureOperator_apply, hLsub, hLbr_eq]; abel

omit [FiniteDimensional ℝ E] [T2Space M] in
private theorem eventuallyEq_sum_localFrameCoeff
    (e : Trivialization E (π E (TangentSpace I : M → Type _))) [MemTrivializationAtlas e]
    (b : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E) {x : M} (hx : x ∈ e.baseSet)
    {F : Fin (Module.finrank ℝ E) → Π y : M, TangentSpace I y}
    (hFeq : ∀ᶠ y in 𝓝 x, ∀ k, F k y = e.localFrame b k y) (S : Π y : M, TangentSpace I y) :
    S =ᶠ[𝓝 x] fun y ↦ ∑ k, e.localFrameCoeff I b k y (S y) • F k y := by
  filter_upwards [e.open_baseSet.mem_nhds hx, hFeq] with y hy hFy
  refine ((e.basisAt b hy).sum_repr (S y)).symm.trans (Finset.sum_congr rfl fun k _ ↦ ?_)
  rw [hFy k, e.localFrame_apply_of_mem_baseSet b hy,
    e.localFrameCoeff_apply_of_mem_baseSet b hy S k]

omit [FiniteDimensional ℝ E] [T2Space M] in
private theorem mdifferentiableAt_sum_smul_section {ι : Type*} (s : Finset ι) (f : ι → M → ℝ)
    (S : ι → Π y : M, TangentSpace I y) {x : M} (hf : ∀ k ∈ s, MDiffAt (f k) x)
    (hS : ∀ k ∈ s, MDiffAt (T% (S k)) x) : MDiffAt (T% (fun y ↦ ∑ k ∈ s, f k y • S k y)) x := by
  simpa [Finset.sum_apply] using MDifferentiableAt.sum_section (I := I) (F := E)
    (E := TangentSpace I) (t := fun k (y : M) ↦ (f k • S k) y) (s := s) fun k hk ↦
    (hf k hk).smul_section (hS k hk)

omit [T2Space M] in
private theorem mlieBracket_sum_smul {ι : Type*} (s : Finset ι) (V : Π y : M, TangentSpace I y)
    (f : ι → M → ℝ) (S : ι → Π y : M, TangentSpace I y) {x : M}
    (hf : ∀ k ∈ s, MDiffAt (f k) x) (hS : ∀ k ∈ s, MDiffAt (T% (S k)) x) :
    mlieBracket I V (fun y ↦ ∑ k ∈ s, f k y • S k y) x =
      ∑ k ∈ s, (mvfderiv I (f k) x (V x) • S k x + f k x • mlieBracket I V (S k) x) := by
  classical
  induction s using Finset.cons_induction with
  | empty =>
    change mlieBracket I V (0 : Π y : M, TangentSpace I y) x = 0; rw [mlieBracket_zero_right]; rfl
  | cons i s hi ih =>
    have hfi := hf i (Finset.mem_cons_self i s); have hSi := hS i (Finset.mem_cons_self i s)
    have hfs : ∀ k ∈ s, MDiffAt (f k) x := fun k hk ↦ hf k (Finset.mem_cons_of_mem hk)
    have hSs : ∀ k ∈ s, MDiffAt (T% (S k)) x := fun k hk ↦ hS k (Finset.mem_cons_of_mem hk)
    rw [show (fun y ↦ ∑ k ∈ Finset.cons i s hi, f k y • S k y) =
          (f i • S i) + fun y ↦ ∑ k ∈ s, f k y • S k y from funext fun y ↦ Finset.sum_cons hi,
      mlieBracket_add_right (hfi.smul_section hSi)
        (mdifferentiableAt_sum_smul_section s f S hfs hSs),
      mlieBracket_smul_right hfi hSi, ih hfs hSs, Finset.sum_cons]

private theorem covDerivLieDerivConn_second_tensorial (ht : cov.torsion = 0)
    {V U W : Π x : M, TangentSpace I x} (hV : CMDiff ∞ (T% V)) (hW : CMDiff ∞ (T% W)) (x : M) :
    ∃ L : TangentSpace I x →ₗ[ℝ] TangentSpace I x,
      ∀ {X : Π y : M, TangentSpace I y}, CMDiff ∞ (T% X) →
        covDerivLieDerivConn cov V U X W x = L (X x) := by
  classical
  let e := trivializationAt E (TangentSpace I : M → Type _) x; let b := Module.finBasis ℝ E
  have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  obtain ⟨F, hF, hFeq⟩ :=
    e.exists_contMDiff_eventuallyEq_localFrame (I := I) (n := ∞) b le_rfl hx
  refine ⟨∑ k, (e.localFrameCoeff I b k x).smulRight (covDerivLieDerivConn cov V U (F k) W x),
    fun {X} hX ↦ ?_⟩
  let f (k : Fin (Module.finrank ℝ E)) (y : M) : ℝ := e.localFrameCoeff I b k y (X y)
  have hf_d (k) : MDiffAt (f k) x :=
    mdifferentiableAt_localFrameCoeff b hx (hX.mdifferentiableAt (by simp)) k
  have hF_d (k) := (hF k).mdifferentiableAt (x := x) (by simp)
  have hLF (k) := contMDiff_lieDerivAffineConn_apply ht hV (hF k) hW
  have hX_ev : X =ᶠ[𝓝 x] fun y ↦ ∑ k, f k y • F k y :=
    eventuallyEq_sum_localFrameCoeff e b hx hFeq X
  have hLX_ev : (fun y ↦ lieDerivAffineConn cov V y (X y) (W y)) =ᶠ[𝓝 x]
      fun y ↦ ∑ k, f k y • lieDerivAffineConn cov V y (F k y) (W y) := by
    filter_upwards [hX_ev] with y hy
    let hL : TangentSpace I y →ₗ[ℝ] TangentSpace I y :=
      { toFun := fun z ↦ lieDerivAffineConn cov V y z (W y)
        map_add' := fun _ _ ↦ by simp, map_smul' := fun _ _ ↦ by simp }
    have hy' : hL (X y) = hL (∑ k, f k y • F k y) := congrArg hL hy
    simp only [map_sum, map_smul] at hy'; exact hy'
  have hcov_sum (S : Fin (Module.finrank ℝ E) → Π y : M, TangentSpace I y)
      (hS : ∀ k, MDiffAt (T% (S k)) x) : cov (fun y ↦ ∑ k, f k y • S k y) x (U x) =
        ∑ k, (mvfderiv I (f k) x (U x) • S k x + f k x • cov (S k) x (U x)) := by
    have hsum : cov (∑ k, f k • S k) x = ∑ k, cov (f k • S k) x :=
      cov.isCovariantDerivativeOnUniv.sum fun k _ ↦ (hf_d k).smul_section (hS k)
    rw [show (fun y ↦ ∑ k, f k y • S k y) = ∑ k, f k • S k from by ext y; simp, hsum, sum_apply]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [cov.isCovariantDerivativeOnUniv.leibniz_apply (hS k) (hf_d k) (U x), add_comm]
  rw [covDerivLieDerivConn_def, cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      ((contMDiff_lieDerivAffineConn_apply ht hV hX hW).mdifferentiableAt (by simp))
      (mdifferentiableAt_sum_smul_section Finset.univ f
        (fun k y ↦ lieDerivAffineConn cov V y (F k y) (W y)) (fun k _ ↦ hf_d k)
        fun k _ ↦ (hLF k).mdifferentiableAt (by simp)) Filter.univ_mem hLX_ev,
    hcov_sum _ fun k ↦ (hLF k).mdifferentiableAt (by simp),
    cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq (hX.mdifferentiableAt (by simp))
      (mdifferentiableAt_sum_smul_section Finset.univ f F (fun k _ ↦ hf_d k) fun k _ ↦ hF_d k)
      Filter.univ_mem hX_ev, hcov_sum F hF_d]
  have hx_eq : X x = ∑ k, f k x • F k x := hX_ev.self_of_nhds
  conv_lhs => rhs; rw [hx_eq]
  rw [lieDerivAffineConn_sum_left, lieDerivAffineConn_sum_left]
  simp only [lieDerivAffineConn_add_left, lieDerivAffineConn_smul_left, LinearMap.coe_sum,
    Finset.sum_apply, LinearMap.smulRight_apply, covDerivLieDerivConn_def, ← Finset.sum_sub_distrib,
    smul_sub]
  exact Finset.sum_congr rfl fun k _ ↦ by abel

/-- **Contraction of `𝓛_V R` equals `𝓛_V Ric`**: for a torsion-free smooth connection `cov`,
smooth vector fields `V`, `U`, `W`, any basis `b` of `T_x M` with `g_x`-dual basis `d`, and any
smooth vector fields `B_ext i` extending `b i` at `x`,
`(𝓛_V Ric)(U, W)_x = ∑ i, g_x((𝓛_V R)(B_ext i, U) W, d i)`. -/
theorem lieDerivRicci_eq_sum_lieDerivCurvature {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (ht : cov.torsion = 0)
    {V U W : Π x : M, TangentSpace I x} (hV : CMDiff ∞ (T% V)) (hU : CMDiff ∞ (T% U))
    (hW : CMDiff ∞ (T% W)) (x : M) (b : Module.Basis ι ℝ (TangentSpace I x))
    (B_ext : ι → Π y : M, TangentSpace I y) (hB_ext : ∀ i, CMDiff ∞ (T% (B_ext i)))
    (hB_eq : ∀ i, B_ext i x = b i) :
    lieDerivRicci cov V U W x =
      ∑ i, g x (lieDerivCurvature cov V (B_ext i) U W x)
        ((g x).toBilinForm.dualBasis (g.nondegenerate x) b i) := by
  classical
  obtain ⟨L₂, hL₂⟩ := covDerivLieDerivConn_second_tensorial ht (U := U) hV hW x
  let T : TangentSpace I x →ₗ[ℝ] TangentSpace I x :=
    ((cov (fun y ↦ lieDerivAffineConn cov V y (U y) (W y)) x).toLinearMap -
      { toFun := fun z ↦ lieDerivAffineConn cov V x (cov U x z) (W x)
        map_add' := fun _ _ ↦ by simp, map_smul' := fun _ _ ↦ by simp } -
      { toFun := fun z ↦ lieDerivAffineConn cov V x (U x) (cov W x z)
        map_add' := fun _ _ ↦ by simp, map_smul' := fun _ _ ↦ by simp }) - L₂
  have hT {X : Π y : M, TangentSpace I y} (hX : CMDiff ∞ (T% X)) :
      lieDerivCurvature cov V X U W x = T (X x) := by
    rw [lieDerivCurvature_eq_sub_covDerivLieDerivConn ht hV hX hU hW x, hL₂ hX]
    simp [T, covDerivLieDerivConn_def]
  let e := trivializationAt E (TangentSpace I : M → Type _) x; let fb := Module.finBasis ℝ E
  have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  obtain ⟨F, hF, hFeq⟩ :=
    e.exists_contMDiff_eventuallyEq_localFrame (I := I) (n := ∞) fb le_rfl hx
  let c (k : Fin (Module.finrank ℝ E)) : TangentSpace I x →ₗ[ℝ] ℝ := e.localFrameCoeff I fb k x
  have hFx (k) : F k x = e.localFrame fb k x := hFeq.self_of_nhds k
  have hS_cmd (k) : CMDiff ∞ (T% (fun y ↦ cov.curvatureTensor y (F k y) (U y) (W y))) :=
    (cov.contMDiff_curvatureOperator (hF k) hU hW).congr fun y ↦
      TotalSpace.ext rfl (heq_of_eq (cov.curvatureTensor_apply y (hF k) hU hW))
  let α (k) (y : M) : ℝ := e.localFrameCoeff I fb k y (cov.curvatureTensor y (F k y) (U y) (W y))
  have hRic_sum (u w : TangentSpace I x) :
      cov.ricciTensor x u w = ∑ k, c k (cov.curvatureTensor x (F k x) u w) := by
    rw [cov.ricciTensor_eq_sum x (e.basisAt fb hx)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk := e.localFrameCoeff_apply_of_mem_baseSet (I := I) fb hx
      (fun _ ↦ cov.curvatureTensor x (F k x) u w) k
    change (e.basisAt fb hx).repr (cov.curvatureTensor x (e.basisAt fb hx k) u w) k = _
    rw [← e.localFrame_apply_of_mem_baseSet fb hx, ← hFx k]; exact hk.symm
  have hRic_ev : (fun y ↦ cov.ricciTensor y (U y) (W y)) =ᶠ[𝓝 x] fun y ↦ ∑ k, α k y := by
    filter_upwards [e.open_baseSet.mem_nhds hx, hFeq] with y hy hFy
    rw [cov.ricciTensor_eq_sum y (e.basisAt fb hy)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk := e.localFrameCoeff_apply_of_mem_baseSet (I := I) fb hy
      (fun z ↦ cov.curvatureTensor z (F k z) (U z) (W z)) k
    change (e.basisAt fb hy).repr (cov.curvatureTensor y (e.basisAt fb hy k) (U y) (W y)) k = α k y
    rw [← e.localFrame_apply_of_mem_baseSet fb hy, ← hFy k]; exact hk.symm
  have hbr_coeff {S : Π y : M, TangentSpace I y} (hS : CMDiff ∞ (T% S)) (k) :
      c k (mlieBracket I V S x) = mvfderiv I (fun y ↦ e.localFrameCoeff I fb k y (S y)) x (V x) +
        ∑ j, c j (S x) * c k (mlieBracket I V (F j) x) := by
    let a (j) (y : M) : ℝ := e.localFrameCoeff I fb j y (S y)
    have hdual (i j) : c i (F j x) = if i = j then 1 else 0 := by
      rw [hFx j, localFrameCoeff_localFrame fb hx]
    have hcongr : mlieBracket I V S x = mlieBracket I V (fun y ↦ ∑ j, a j y • F j y) x :=
      Filter.EventuallyEq.mlieBracket_vectorField_eq (I := I) Filter.EventuallyEq.rfl
        (eventuallyEq_sum_localFrameCoeff e fb hx hFeq S)
    rw [hcongr, mlieBracket_sum_smul Finset.univ V a F
        (fun j _ ↦ mdifferentiableAt_localFrameCoeff fb hx (hS.mdifferentiableAt (by simp)) j)
        (fun j _ ↦ (hF j).mdifferentiableAt (by simp)), map_sum]
    simp only [map_add, map_smul, smul_eq_mul, hdual, mul_ite, mul_one, mul_zero,
      Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]; rfl
  have hrep (z : TangentSpace I x) : z = ∑ j, c j z • F j x := by
    refine ((e.basisAt fb hx).sum_repr z).symm.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
    rw [hFx j, e.localFrame_apply_of_mem_baseSet fb hx,
      e.localFrameCoeff_apply_of_mem_baseSet (I := I) fb hx (fun _ ↦ z) j]
  have hterm (k) : c k (lieDerivCurvature cov V (F k) U W x) = mvfderiv I (α k) x (V x) +
      ∑ j, c j (cov.curvatureTensor x (F k x) (U x) (W x)) * c k (mlieBracket I V (F j) x) -
      c k (cov.curvatureTensor x (mlieBracket I V (F k) x) (U x) (W x)) -
      c k (cov.curvatureTensor x (F k x) (mlieBracket I V U x) (W x)) -
      c k (cov.curvatureTensor x (F k x) (U x) (mlieBracket I V W x)) := by
    rw [lieDerivCurvature_def, map_sub, map_sub, map_sub, hbr_coeff (hS_cmd k) k]
  rw [show ∑ i, g x (lieDerivCurvature cov V (B_ext i) U W x)
          ((g x).toBilinForm.dualBasis (g.nondegenerate x) b i) =
        LinearMap.trace ℝ (TangentSpace I x) T from by
      rw [← LinearMap.BilinForm.metricTrace_compLeft (g x).toBilinForm (g.nondegenerate x),
        LinearMap.BilinForm.metricTrace_eq_sum_dualBasis_symm (g.symm x) (g.nondegenerate x) _ b]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hT (hB_ext i), hB_eq i]; rfl,
    trace_eq_sum_localFrameCoeff I fb hx T,
    show ∑ k, e.localFrameCoeff I fb k x (T (e.localFrame fb k x)) =
        ∑ k, c k (lieDerivCurvature cov V (F k) U W x) from
      Finset.sum_congr rfl fun k _ ↦ by rw [← hFx k, ← hT (hF k)]]
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hV_ric : mvfderiv I (fun y ↦ cov.ricciTensor y (U y) (W y)) x (V x) =
      ∑ k, mvfderiv I (α k) x (V x) := by
    have hsum : mvfderiv I (∑ k, α k) x = ∑ k, mvfderiv I (α k) x := (HasMFDerivAt.sum fun k _ ↦
      (mdifferentiableAt_localFrameCoeff fb hx ((hS_cmd k).mdifferentiableAt (by simp))
        k).hasMFDerivAt).mfderiv
    rw [hRic_ev.mvfderiv_eq, show (fun y ↦ ∑ k, α k y) = ∑ k, α k from by ext y; simp, hsum]
    exact _root_.sum_apply ..
  rw [lieDerivRicci_def, hV_ric, hRic_sum (mlieBracket I V U x) (W x),
    hRic_sum (U x) (mlieBracket I V W x), show ∑ k, c k (cov.curvatureTensor x
        (mlieBracket I V (F k) x) (U x) (W x)) = ∑ k, ∑ j,
        c j (cov.curvatureTensor x (F k x) (U x) (W x)) * c k (mlieBracket I V (F j) x) from by
      have hstep (k) : c k (cov.curvatureTensor x (mlieBracket I V (F k) x) (U x) (W x)) =
          ∑ j, c j (mlieBracket I V (F k) x) * c k (cov.curvatureTensor x (F j x) (U x) (W x)) := by
        conv_lhs => rw [hrep (mlieBracket I V (F k) x)]
        simp only [map_sum, LinearMap.coe_sum, Finset.sum_apply, map_smul, LinearMap.smul_apply,
          smul_eq_mul]
      simp_rw [hstep]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_comm _ _]; ring
end PalatiniAndRicci

/-! ### 3. Yano's Pseudo-Riemannian Conformal Lie–Ricci Formula -/
section ConformalLieRicci
variable {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
  {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
  [ContMDiffCovariantDerivative cov ∞]

private theorem covDerivLieDerivConn_conformal (hcov : g.IsLeviCivitaConnection cov)
    {Φ : M → ℝ} {V A B C : Π x : M, TangentSpace I x}
    (hV : IsConformalKillingWith g cov Φ V) (hdim : 0 < Module.finrank ℝ E)
    (hB : CMDiff ∞ (T% B)) (hC : CMDiff ∞ (T% C)) (x : M) :
    covDerivLieDerivConn cov V A B C x =
      hessian g cov Φ x (A x) (B x) • C x + hessian g cov Φ x (A x) (C x) • B x -
        g x (B x) (C x) • cov (grad g Φ) x (A x) := by
  let _ : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
  have hΦ := hV.contMDiff_conformalFactor hdim
  have hΦ2 : ContMDiffAt I 𝓘(ℝ) 2 Φ x := (hΦ.of_le (by simp)).contMDiffAt
  have hBd := hB.mdifferentiableAt (x := x) (by simp)
  have hCd := hC.mdifferentiableAt (x := x) (by simp)
  have hfB := TauCeti.mdifferentiableAt_mvfderiv_apply (n := 2) hΦ2 (by simp) hBd
  have hfC := TauCeti.mdifferentiableAt_mvfderiv_apply (n := 2) hΦ2 (by simp) hCd
  have hgΦ := (contMDiff_grad g hΦ).mdifferentiableAt (x := x) (by simp)
  rw [covDerivLieDerivConn_def, show (fun y ↦ lieDerivAffineConn cov V y (B y) (C y)) =
        ((fun y ↦ mvfderiv I Φ y (B y)) • C + (fun y ↦ mvfderiv I Φ y (C y)) • B) -
          (fun y ↦ g y (B y) (C y)) • grad g Φ from
      funext fun y ↦ hV.lieDerivAffineConn_eq hcov y (B y) (C y),
    cov.isCovariantDerivativeOnUniv.sub (mdifferentiableAt_add_section
      (hfB.smul_section hCd) (hfC.smul_section hBd))
      ((g.mdifferentiableAt_apply (by simp) hBd hCd).smul_section hgΦ),
    sub_apply, cov.isCovariantDerivativeOnUniv.add (hfB.smul_section hCd) (hfC.smul_section hBd),
    add_apply, cov.isCovariantDerivativeOnUniv.leibniz hCd hfB,
    cov.isCovariantDerivativeOnUniv.leibniz hBd hfC,
    cov.isCovariantDerivativeOnUniv.leibniz hgΦ (g.mdifferentiableAt_apply (by simp) hBd hCd)]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply]
  rw [eq_add_of_sub_eq (hessian_eq_mvfderiv_sub hcov.isMetricCompatible hΦ2 hBd (A x)).symm,
    eq_add_of_sub_eq (hessian_eq_mvfderiv_sub hcov.isMetricCompatible hΦ2 hCd (A x)).symm,
    hcov.isMetricCompatible.mvfderiv_eq hBd hCd (A x),
    hV.lieDerivAffineConn_eq hcov x (cov B x (A x)) (C x),
    hV.lieDerivAffineConn_eq hcov x (B x) (cov C x (A x))]
  simp only [add_smul]; abel

/-- **Yano's pseudo-Riemannian conformal Lie–Ricci formula**: for a smooth nondegenerate metric `g`,
its Levi-Civita connection `cov`, a conformal Killing vector field `V` with conformal factor `Φ`,
and smooth vector fields `U, W`,
`(𝓛_V Ric)(U, W)_x = -(dim M - 2) Hess_Φ(U_x, W_x) - (Δ_g Φ)(x) g_x(U_x, W_x)`. -/
theorem IsConformalKillingWith.lieDerivRicci_eq (hcov : g.IsLeviCivitaConnection cov)
    {Φ : M → ℝ} {V U W : Π x : M, TangentSpace I x} (hV : IsConformalKillingWith g cov Φ V)
    (hU : CMDiff ∞ (T% U)) (hW : CMDiff ∞ (T% W)) (x : M) :
    lieDerivRicci cov V U W x =
      -((Module.finrank ℝ E : ℝ) - 2) * hessian g cov Φ x (U x) (W x) -
        laplaceBeltrami g cov Φ x * g x (U x) (W x) := by
  rcases Nat.eq_zero_or_pos (Module.finrank ℝ E) with hzero | hdim
  · have hsub : Subsingleton (TangentSpace I x) :=
      Module.finrank_zero_iff.mp (by rw [TauCeti.finrank_tangentSpace, hzero])
    let b := Module.finBasis ℝ (TangentSpace I x)
    rw [show lieDerivRicci cov V U W x = 0 from by
          rw [lieDerivRicci_eq_sum_lieDerivCurvature g hcov.torsion hV.contMDiff hU hW x b
            (fun _ _ ↦ 0) (fun _ ↦ contMDiff_zeroSection ℝ (TangentSpace I))
            (fun i ↦ (hsub.elim _ _).symm)]
          exact Finset.sum_eq_zero fun i _ ↦ by
            rw [hsub.elim ((g x).toBilinForm.dualBasis (g.nondegenerate x) b i) 0, map_zero],
      hsub.elim (U x) 0, map_zero, LinearMap.zero_apply, show laplaceBeltrami g cov Φ x = 0 from by
        rw [laplaceBeltrami_eq_metricTrace_hessian,
          LinearMap.BilinForm.metricTrace_eq_sum_dualBasis _ (g.nondegenerate x) _ b]
        exact Finset.sum_eq_zero fun i _ ↦ by rw [hsub.elim (b i) 0, map_zero]]; ring
  have hΦ2 : ContMDiffAt I 𝓘(ℝ) 2 Φ x :=
    ((hV.contMDiff_conformalFactor hdim).of_le (by simp)).contMDiffAt
  let bx := Module.finBasis ℝ (TangentSpace I x)
  let d := (g x).toBilinForm.dualBasis (g.nondegenerate x) bx
  choose B_ext hB_ext hB_eq using fun i ↦ FiberBundle.exists_contMDiff_section_eq I E ∞ (bx i)
  rw [lieDerivRicci_eq_sum_lieDerivCurvature g hcov.torsion hV.contMDiff hU hW x bx B_ext hB_ext
    hB_eq]
  have hterm (i) : g x (lieDerivCurvature cov V (B_ext i) U W x) (d i) =
      hessian g cov Φ x (bx i) (W x) * g x (U x) (d i) -
        g x (U x) (W x) * hessian g cov Φ x (bx i) (d i) -
        hessian g cov Φ x (U x) (W x) * g x (bx i) (d i) +
        g x (bx i) (W x) * hessian g cov Φ x (U x) (d i) := by
    rw [lieDerivCurvature_eq_sub_covDerivLieDerivConn hcov.torsion hV.contMDiff (hB_ext i) hU hW x,
      covDerivLieDerivConn_conformal hcov hV hdim hU hW x,
      covDerivLieDerivConn_conformal hcov hV hdim (hB_ext i) hW x, hB_eq i]
    simp only [map_sub, map_add, map_smul, sub_apply, add_apply, smul_apply, smul_eq_mul]
    rw [← hessian_apply g cov Φ x (bx i) (d i), ← hessian_apply g cov Φ x (U x) (d i),
      hessian_comm hcov hΦ2 (bx i) (U x), hessian_comm hcov hΦ2 (bx i) (W x),
      hessian_comm hcov hΦ2 (U x) (bx i)]; ring
  change ∑ i, g x (lieDerivCurvature cov V (B_ext i) U W x) (d i) = _
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hpair (i) : g x (bx i) (d i) = 1 := by
    simpa [d] using LinearMap.BilinForm.apply_dualBasis_right (g.nondegenerate x) (g.symm x) bx i i
  rw [show ∑ i, hessian g cov Φ x (bx i) (W x) * g x (U x) (d i) =
        hessian g cov Φ x (W x) (U x) from by
      conv_rhs => rw [← bx.sum_repr (U x)]
      have hcoeff (i) : bx.repr (U x) i = g x (U x) (d i) := by
        have h := LinearMap.BilinForm.dualBasis_repr_apply (g.nondegenerate x) d (U x) i
        rwa [LinearMap.BilinForm.dualBasis_dualBasis (g.nondegenerate x) (g.symm x) bx] at h
      simp only [map_sum, map_smul, smul_eq_mul, hcoeff]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hessian_comm hcov hΦ2 (W x) (bx i), mul_comm],
    show ∑ i, g x (bx i) (W x) * hessian g cov Φ x (U x) (d i) =
        hessian g cov Φ x (U x) (W x) from by
      conv_rhs => rw [← d.sum_repr (W x)]
      have hrepr (i) : d.repr (W x) i = g x (bx i) (W x) := by
        have h := LinearMap.BilinForm.dualBasis_repr_apply (g.nondegenerate x) bx (W x) i
        change d.repr (W x) i = g x (W x) (bx i) at h; rw [h, g.apply_comm x (W x) (bx i)]
      simp_rw [map_sum, map_smul, smul_eq_mul, hrepr],
    show ∑ i, g x (U x) (W x) * hessian g cov Φ x (bx i) (d i) =
        g x (U x) (W x) * laplaceBeltrami g cov Φ x from by
      rw [← Finset.mul_sum, laplaceBeltrami_eq_metricTrace_hessian,
        LinearMap.BilinForm.metricTrace_eq_sum_dualBasis_symm (g.symm x) (g.nondegenerate x) _ bx],
    show ∑ i, hessian g cov Φ x (U x) (W x) * g x (bx i) (d i) =
        (Module.finrank ℝ E : ℝ) * hessian g cov Φ x (U x) (W x) from by
      simp_rw [hpair, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        Fintype.card_fin, TauCeti.finrank_tangentSpace],
    hessian_comm hcov hΦ2 (W x) (U x)]; ring

end ConformalLieRicci
end YanoCalculus
end PseudoRiemannian
end
