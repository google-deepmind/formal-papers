/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.PseudoRiemannian.Conformal.WeylCurvature

import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Covariant Divergence of the Indefinite Weyl Tensor and the Cotton Tensor

Building on `PaperLib.Geometry.PseudoRiemannian.Conformal.WeylCurvature`, this module defines
the covariant derivative `∇W` of the `(0, 4)` Weyl curvature tensor `g.weylTensor cov` for any
smooth nondegenerate pseudo-Riemannian metric `g` and smooth connection `cov` on `TM`, and proves
the general-dimension divergence identity relating `div_g(W)` to `(n - 3) • Cot`. All results are
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

1. **Covariant derivative of the Weyl tensor**: constructs `g.derivWeylTensor cov x` as a
   `5`-linear functional `(v, a, b, c, d) ↦ (∇_v W)(a, b, c, d)` and verifies its Leibniz
   expansion on smooth vector fields when `cov` is compatible with `g`, together with vanishing
   when `g.weylTensor cov = 0` near `x`.
2. **Divergence of the Weyl tensor and Eisenhart–Cotton identity**: for any smooth torsion-free
   `g`-compatible connection in dimension `n ≠ 2`,
   $$\sum_i (\nabla_{b_i} W)(d_i, u, v, w) = (n - 3)\,\mathrm{Cot}_{g,\nabla,x}(u, v, w)$$
   in any finite basis `(b_i)` with `g_x`-dual basis `(d_i)`. In dimension `4`, this recovers the
   classical factor `1 / 2` formula in terms of `∇Ric` and `d Scal`; for any dimension `n ∉ {2, 3}`
   (in particular `4 ≤ n`), vanishing Weyl curvature near `x` implies `g.cottonTensor cov x = 0`.

## Main definitions

- `TauCeti.Manifold.ContMDiffNondegenerateMetric.derivWeylTensor`: the `5`-linear covariant
  derivative `(v, a, b, c, d) ↦ (∇_v W)(a, b, c, d)` of the lowered `(0, 4)` Weyl tensor.

## Main results

- `TauCeti.Manifold.ContMDiffNondegenerateMetric.derivWeylTensor_def`,
  `TauCeti.Manifold.ContMDiffNondegenerateMetric.derivWeylTensor_apply`: definitional and
  pointwise evaluation formulas for `∇_v W`.
- `TauCeti.Manifold.ContMDiffNondegenerateMetric.IsMetricCompatible.derivWeylTensor_apply_fields`,
  `IsMetricCompatible.derivWeylTensor_eq_zero_of_eventually_weylTensor_eq_zero`: Leibniz expansion
  of `∇W` along smooth vector fields and local vanishing under Weyl-flatness.
- `IsMetricCompatible.sum_derivWeylTensor_dualBasis_eq`,
  `IsMetricCompatible.sum_derivWeylTensor_dualBasis_dim_four`: contracted Weyl divergence identity
  `∑ i, (∇_{b i} W)(d i, u, v, w) = (n - 3) * Cot(u, v, w)` and its 4D specialization.
- `IsMetricCompatible.cottonTensor_eq_zero_of_eventually_weylTensor_eq_zero`,
  `IsMetricCompatible.cottonTensor_eq_zero_of_weylTensor_eq_zero`: vanishing of the Cotton tensor
  for locally or globally Weyl-flat manifolds in dimension `n ∉ {2, 3}`.

## References

- Arthur L. Besse, *Einstein Manifolds*, Ergebnisse der Mathematik und ihrer Grenzgebiete **10**,
  Springer, 1987, `doi:10.1007/978-3-540-74311-8`.
- Andreas Čap and Jan Slovák, *Parabolic Geometries I*, Mathematical Surveys and Monographs
  **154**, American Mathematical Society, 2009, `doi:10.1090/surv/154`.
- Toby N. Bailey, Michael G. Eastwood, and A. Rod Gover, *Thomas's Structure Bundle for Conformal,
  Projective and Related Structures*, Rocky Mountain J. Math. **24** (1994), no. 4, 1191–1217,
  `doi:10.1216/rmjm/1181072333`.
- A. Rod Gover and Paweł Nurowski, *Obstructions to conformally Einstein metrics in n dimensions*,
  J. Geom. Phys. **56** (2006), no. 3, 450–484, `doi:10.1016/j.geomphys.2005.03.001`.
* Krishnendu De, Uday Chand De, *Pseudo generalized Ricci-recurrent spacetimes and modified
  gravity*, arXiv:2407.07104 (2024) (source licensed under CC BY 4.0).

## Tags

Weyl tensor, Cotton tensor, covariant divergence, conformal geometry, pseudo-Riemannian geometry
-/

public section

open CovariantDerivative FiberBundle Filter LinearMap.BilinForm Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace TauCeti.Manifold.ContMDiffNondegenerateMetric

section WeylDivergenceSetup

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]
  (g : ContMDiffNondegenerateMetric (I := I) (M := M))
  (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
  [ContMDiffCovariantDerivative cov ∞]

private def derivSchoutenSlice (x : M) (v : TangentSpace I x) :
    LinearMap.BilinForm ℝ (TangentSpace I x) :=
  LinearMap.mk₂ ℝ (fun p q ↦ g.derivSchoutenTensor cov x p q v)
    (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
    (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)

private lemma derivSchoutenSlice_apply (x : M) (v p q : TangentSpace I x) :
    derivSchoutenSlice g cov x v p q = g.derivSchoutenTensor cov x p q v := by rfl

private lemma derivSchoutenSlice_add (x : M) (v₁ v₂ : TangentSpace I x) :
    derivSchoutenSlice g cov x (v₁ + v₂) =
      derivSchoutenSlice g cov x v₁ + derivSchoutenSlice g cov x v₂ := by
  ext p q; simp [derivSchoutenSlice]

private lemma derivSchoutenSlice_smul (x : M) (c : ℝ) (v : TangentSpace I x) :
    derivSchoutenSlice g cov x (c • v) = c • derivSchoutenSlice g cov x v := by
  ext p q; simp [derivSchoutenSlice]

private def derivWeylAtDir (x : M) (v : TangentSpace I x) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
      TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ :=
  (LinearMap.mk₂ ℝ
    (fun a b ↦ (g x).toBilinForm.compLeft (cov.derivCurvatureTensor cov x v a b))
    (fun _ _ _ ↦ by ext; simp) (fun _ _ _ ↦ by ext; simp)
    (fun _ _ _ ↦ by ext; simp) (fun _ _ _ ↦ by ext; simp) :
      TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
        TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ) -
    kulkarniNomizu (derivSchoutenSlice g cov x v) (g x).toBilinForm

private lemma derivWeylAtDir_apply (x : M) (v a b c d : TangentSpace I x) :
    derivWeylAtDir g cov x v a b c d =
      g x (cov.derivCurvatureTensor cov x v a b c) d -
        kulkarniNomizu (derivSchoutenSlice g cov x v) (g x).toBilinForm a b c d := by rfl

/-- The **covariant derivative `∇W` of the `(0, 4)` Weyl tensor**, with differentiation direction
first: `g.derivWeylTensor cov x v a b c d = (∇_v W)(a, b, c, d)`. -/
def derivWeylTensor (x : M) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
      TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ where
  toFun v := derivWeylAtDir g cov x v
  map_add' v₁ v₂ := by
    ext a b c d
    simp only [derivWeylAtDir_apply, map_add, LinearMap.add_apply, _root_.add_apply,
      derivSchoutenSlice_add]
    ring
  map_smul' r v := by
    ext a b c d
    simp only [derivWeylAtDir_apply, map_smul, LinearMap.smul_apply, _root_.smul_apply,
      smul_eq_mul, derivSchoutenSlice_smul, RingHom.id_apply]
    ring

/-- Propositional unfolding of `derivWeylTensor`. -/
theorem derivWeylTensor_def (x : M) (v : TangentSpace I x) :
    g.derivWeylTensor cov x v =
      (LinearMap.mk₂ ℝ
        (fun a b ↦ (g x).toBilinForm.compLeft (cov.derivCurvatureTensor cov x v a b))
        (fun _ _ _ ↦ by ext; simp) (fun _ _ _ ↦ by ext; simp)
        (fun _ _ _ ↦ by ext; simp) (fun _ _ _ ↦ by ext; simp) :
          TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
            TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ) -
        kulkarniNomizu
          (LinearMap.mk₂ ℝ (fun p q ↦ g.derivSchoutenTensor cov x p q v)
            (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
            (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp))
          (g x).toBilinForm := by
  rfl

/-- Pointwise evaluation of `derivWeylTensor`:
`(∇_v W)(a, b, c, d) = g((∇_v R)(a, b) c, d) - ((∇_v P) ⊙ g)(a, b, c, d)`. -/
@[simp, grind =]
theorem derivWeylTensor_apply (x : M) (v a b c d : TangentSpace I x) :
    g.derivWeylTensor cov x v a b c d =
      g x (cov.derivCurvatureTensor cov x v a b c) d -
        (g.derivSchoutenTensor cov x a d v * g x b c +
          g.derivSchoutenTensor cov x b c v * g x a d -
          g.derivSchoutenTensor cov x a c v * g x b d -
          g.derivSchoutenTensor cov x b d v * g x a c) := by
  simp [derivWeylTensor, derivWeylAtDir_apply, derivSchoutenSlice_apply, kulkarniNomizu_apply]

section MetricCompatibleWeylDiv

variable {g cov}

private lemma derivSchoutenTensor_mul_metric_fields (hcov : g.IsMetricCompatible cov)
    {x : M} (v : TangentSpace I x) {X Y Z W : Π y : M, TangentSpace I y}
    (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x)
    (hZ : MDiffAt (T% Z) x) (hW : MDiffAt (T% W) x) :
    g.derivSchoutenTensor cov x (X x) (Y x) v * g x (Z x) (W x) =
      mvfderiv I (fun y ↦ g.schoutenTensor cov y (X y) (Y y) * g y (Z y) (W y)) x v -
        g.schoutenTensor cov x (cov X x v) (Y x) * g x (Z x) (W x) -
        g.schoutenTensor cov x (X x) (cov Y x v) * g x (Z x) (W x) -
        g.schoutenTensor cov x (X x) (Y x) * g x (cov Z x v) (W x) -
        g.schoutenTensor cov x (X x) (Y x) * g x (Z x) (cov W x v) := by
  have hm := congr_arg (fun L ↦ L v)
    (mvfderiv_fun_mul (g.mdifferentiableAt_schoutenTensor_apply cov hX hY)
      (g.mdifferentiableAt_apply (by simp) hZ hW))
  simp only [_root_.add_apply, Pi.smul_apply, FunLike.coe_smul, smul_eq_mul] at hm
  rw [g.derivSchoutenTensor_apply cov hX hY v]
  rw [hcov.mvfderiv_eq hZ hW v] at hm
  linear_combination -hm

/-- **Covariant-derivative Leibniz formula for `weylTensor`**: when `cov` is compatible with `g`,
evaluating `g.derivWeylTensor cov` on smooth vector fields `A, B, C, D` equals the directional
derivative of `W(A, B, C, D)` minus the four connection correction terms. -/
theorem IsMetricCompatible.derivWeylTensor_apply_fields (hcov : g.IsMetricCompatible cov)
    (x : M) (v : TangentSpace I x) {A B C D : Π y : M, TangentSpace I y}
    (hA : CMDiff ∞ (T% A)) (hB : CMDiff ∞ (T% B))
    (hC : CMDiff ∞ (T% C)) (hD : CMDiff ∞ (T% D)) :
    g.derivWeylTensor cov x v (A x) (B x) (C x) (D x) =
      mvfderiv I (fun y ↦ g.weylTensor cov y (A y) (B y) (C y) (D y)) x v -
        g.weylTensor cov x (cov A x v) (B x) (C x) (D x) -
        g.weylTensor cov x (A x) (cov B x v) (C x) (D x) -
        g.weylTensor cov x (A x) (B x) (cov C x v) (D x) -
        g.weylTensor cov x (A x) (B x) (C x) (cov D x v) := by
  have hAx := (hA x).mdifferentiableAt (by simp)
  have hBx := (hB x).mdifferentiableAt (by simp)
  have hCx := (hC x).mdifferentiableAt (by simp)
  have hDx := (hD x).mdifferentiableAt (by simp)
  -- Step 1: Expand `(∇_v R)(A, B)C` and the four `(∇_v P) * g` Kulkarni–Nomizu pieces.
  have hRm := PseudoRiemannian.Conformal.apply_derivCurvatureTensor hcov cov x v hA hB hC hD
  have hP1 := derivSchoutenTensor_mul_metric_fields hcov v hAx hDx hBx hCx
  have hP2 := derivSchoutenTensor_mul_metric_fields hcov v hBx hCx hAx hDx
  have hP3 := derivSchoutenTensor_mul_metric_fields hcov v hAx hCx hBx hDx
  have hP4 := derivSchoutenTensor_mul_metric_fields hcov v hBx hDx hAx hCx
  -- Step 2: Differentiate `y ↦ W(A, B, C, D)(y) = Rm - (k1 + k2 - k3 - k4)` at `x`.
  let rFun : M → ℝ := fun y ↦ g.riemannTensor cov y (A y) (B y) (C y) (D y)
  let k1 : M → ℝ := fun y ↦ g.schoutenTensor cov y (A y) (D y) * g y (B y) (C y)
  let k2 : M → ℝ := fun y ↦ g.schoutenTensor cov y (B y) (C y) * g y (A y) (D y)
  let k3 : M → ℝ := fun y ↦ g.schoutenTensor cov y (A y) (C y) * g y (B y) (D y)
  let k4 : M → ℝ := fun y ↦ g.schoutenTensor cov y (B y) (D y) * g y (A y) (C y)
  have hR1 : MDiffAt rFun x := g.mdifferentiableAt_riemannTensor_apply cov hAx hBx hCx hDx
  have hK1 : MDiffAt k1 x := (g.mdifferentiableAt_schoutenTensor_apply cov hAx hDx).mul
    (g.mdifferentiableAt_apply (by simp) hBx hCx)
  have hK2 : MDiffAt k2 x := (g.mdifferentiableAt_schoutenTensor_apply cov hBx hCx).mul
    (g.mdifferentiableAt_apply (by simp) hAx hDx)
  have hK3 : MDiffAt k3 x := (g.mdifferentiableAt_schoutenTensor_apply cov hAx hCx).mul
    (g.mdifferentiableAt_apply (by simp) hBx hDx)
  have hK4 : MDiffAt k4 x := (g.mdifferentiableAt_schoutenTensor_apply cov hBx hDx).mul
    (g.mdifferentiableAt_apply (by simp) hAx hCx)
  have hwfun : (fun y ↦ g.weylTensor cov y (A y) (B y) (C y) (D y)) =
      rFun - (k1 + k2 - k3 - k4) := by
    funext y; simp [rFun, k1, k2, k3, k4, weylTensor_apply, kulkarniNomizu_apply]
  have hrFun : (fun y ↦ g y (cov.curvatureTensor y (A y) (B y) (C y)) (D y)) = rFun := by
    funext y; exact (g.riemannTensor_apply cov y (A y) (B y) (C y) (D y)).symm
  have hWderiv :
      mvfderiv I (fun y ↦ g.weylTensor cov y (A y) (B y) (C y) (D y)) x v =
        mvfderiv I rFun x v - (mvfderiv I k1 x v + mvfderiv I k2 x v -
          mvfderiv I k3 x v - mvfderiv I k4 x v) := by
    rw [hwfun, mvfderiv_sub hR1 (((hK1.add hK2).sub hK3).sub hK4),
      mvfderiv_sub ((hK1.add hK2).sub hK3) hK4, mvfderiv_sub (hK1.add hK2) hK3,
      mvfderiv_add hK1 hK2]
    simp only [_root_.sub_apply, _root_.add_apply]
  rw [hrFun] at hRm
  rw [derivWeylTensor_apply, hRm, hP1, hP2, hP3, hP4, hWderiv]
  dsimp only [rFun, k1, k2, k3, k4]
  simp only [weylTensor_apply, riemannTensor_apply, kulkarniNomizu_apply,
    ContinuousLinearMap.toBilinForm_apply]
  ring

/-- If `g.weylTensor cov` vanishes identically in a neighborhood of `x` and `cov` is compatible
with `g`, then `g.derivWeylTensor cov x = 0`. -/
theorem IsMetricCompatible.derivWeylTensor_eq_zero_of_eventually_weylTensor_eq_zero
    (hcov : g.IsMetricCompatible cov) {x : M}
    (hW : ∀ᶠ y in 𝓝 x, g.weylTensor cov y = 0) :
    g.derivWeylTensor cov x = 0 := by
  ext v a b c d
  obtain ⟨A, hA, rfl⟩ := exists_contMDiff_section_eq I E ∞ a
  obtain ⟨B, hB, rfl⟩ := exists_contMDiff_section_eq I E ∞ b
  obtain ⟨C, hC, rfl⟩ := exists_contMDiff_section_eq I E ∞ c
  obtain ⟨D, hD, rfl⟩ := exists_contMDiff_section_eq I E ∞ d
  have hev : (fun y ↦ g.weylTensor cov y (A y) (B y) (C y) (D y)) =ᶠ[𝓝 x] fun _ ↦ 0 :=
    hW.mono fun y hy ↦ by simp [hy]
  rw [hcov.derivWeylTensor_apply_fields x v hA hB hC hD, hev.mvfderiv_eq, mvfderiv_const,
    hW.self_of_nhds]
  simp

/-- **Contracted Weyl divergence identity**: for any smooth torsion-free `g`-compatible connection
`cov` away from dimension `2`, contracting `∇W` against any finite basis `b` and its `g`-dual
basis `d` gives
$$\sum_i (\nabla_{b_i} W)(d_i, u, v, w) = (n - 3)\,\mathrm{Cot}_{g,\nabla,x}(u, v, w).$$ -/
theorem IsMetricCompatible.sum_derivWeylTensor_dualBasis_eq
    {ι : Type*} [Fintype ι] [DecidableEq ι] (hcov : g.IsMetricCompatible cov)
    (ht : cov.torsion = 0) (hn : Module.finrank ℝ E ≠ 2) (x : M)
    (b : Module.Basis ι ℝ (TangentSpace I x)) (u v w : TangentSpace I x) :
    ∑ i, g.derivWeylTensor cov x (b i)
        ((g x).toBilinForm.dualBasis (g.nondegenerate x) b i) u v w =
      ((Module.finrank ℝ E : ℝ) - 3) * g.cottonTensor cov x u v w := by
  by_cases hn1 : Module.finrank ℝ E ≤ 1
  · -- Degenerate low-dimensional case `n ≤ 1`: curvature, Schouten, Weyl, and Cotton all vanish.
    have hcurv0 : ∀ y : M, cov.curvatureTensor y = 0 := fun y ↦
      cov.curvatureTensor_eq_zero_of_finrank_le_one y
        (by simpa only [_root_.TauCeti.finrank_tangentSpace] using hn1)
    have hP0 : ∀ y : M, g.schoutenTensor cov y = 0 := fun y ↦
      g.schoutenTensor_eq_zero_of_curvatureTensor_eq_zero cov y (hcurv0 y)
    have hW0 : ∀ y : M, g.weylTensor cov y = 0 := fun y ↦
      g.weylTensor_eq_zero_of_curvatureTensor_eq_zero cov y (hcurv0 y)
    have hdW : g.derivWeylTensor cov x = 0 :=
      hcov.derivWeylTensor_eq_zero_of_eventually_weylTensor_eq_zero (Eventually.of_forall hW0)
    have hdP : g.derivSchoutenTensor cov x = 0 := by
      rw [derivSchoutenTensor_def]
      exact PseudoRiemannian.Conformal.derivBilinearTensor_eq_zero_of_eq_mul hcov 0
        (fun y p q ↦ by simp [hP0 y]) x
    have hcot0 : g.cottonTensor cov x u v w = 0 := by simp [cottonTensor_apply, hdP]
    simp [hdW, hcot0]
  · let d := (g x).toBilinForm.dualBasis (g.nondegenerate x) b
    have hn2 : (Module.finrank ℝ E : ℝ) - 2 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hn)
    have h1' : (2 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast (show 2 ≤ _ by omega)
    have hn1' : (Module.finrank ℝ E : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by linarith)
    -- Step 1: Apply the contracted second Bianchi identity to the `∇R` term.
    have hR := PseudoRiemannian.Conformal.sum_apply_derivCurvatureTensor_dualBasis_eq_sub
      hcov ht x b u v w
    -- Step 2: Evaluate the divergence and dual-basis contractions of `∇P`.
    have htr_fun : (fun y ↦ (g y).toBilinForm.metricTrace (g.nondegenerate y)
          (g.schoutenTensor cov y)) =
        g.scalarCurvature cov * fun _ ↦ (2 * ((Module.finrank ℝ E : ℝ) - 1))⁻¹ := by
      funext y
      rw [g.metricTrace_schoutenTensor cov y
        (by simpa only [_root_.TauCeti.finrank_tangentSpace] using hn),
        _root_.TauCeti.finrank_tangentSpace, div_eq_mul_inv, Pi.mul_apply]
    have hdiv (z : TangentSpace I x) :
        ∑ i, g.derivSchoutenTensor cov x (d i) z (b i) =
          mvfderiv I (g.scalarCurvature cov) x z / (2 * ((Module.finrank ℝ E : ℝ) - 1)) := by
      have hdivB : ∑ i, g.derivSchoutenTensor cov x (d i) z (b i) =
          g.divBilin cov (fun y ↦ (g.schoutenTensor cov y).toContinuousBilinearMap) x z := by
        rw [g.divBilin_eq_sum_dualBasis cov _ x d z,
          LinearMap.BilinForm.dualBasis_dualBasis (g.nondegenerate x) (g.symm x) b]
        simp_rw [g.derivSchoutenTensor_def cov x]
      have hS := (g.contMDiff_scalarCurvature cov).mdifferentiableAt (by simp) (x := x)
      rw [hdivB, hcov.divBilin_schoutenTensor_eq_mvfderiv_metricTrace ht hn x z, htr_fun,
        mvfderiv_mul hS mdifferentiableAt_const]
      simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, mvfderiv_const,
        _root_.zero_apply, mul_zero, zero_add]
      ring
    have hlin (p q z : TangentSpace I x) :
        ∑ i, g.derivSchoutenTensor cov x p q (b i) * g x (d i) z =
          g.derivSchoutenTensor cov x p q z := by
      have hdb := LinearMap.BilinForm.dualBasis_dualBasis (g.nondegenerate x) (g.symm x) b
      have hcoeff (i : ι) : g x (d i) z = b.repr z i := by
        simpa only [d, hdb, ContinuousLinearMap.toBilinForm_apply, g.apply_comm x z] using
          (LinearMap.BilinForm.dualBasis_repr_apply (g.nondegenerate x) d z i).symm
      conv_rhs => rw [← b.sum_repr z]
      simp only [map_sum, map_smul, smul_eq_mul, hcoeff]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    -- Step 3: Express `(n - 2) * Cot` via `∇Ric` and `d Scal` and assemble `div W = (n - 3) Cot`.
    have hcot : ((Module.finrank ℝ E : ℝ) - 2) * g.cottonTensor cov x u v w =
        (cov.derivRicciTensor x u v w - cov.derivRicciTensor x u w v) -
          (mvfderiv I (g.scalarCurvature cov) x w /
              (2 * ((Module.finrank ℝ E : ℝ) - 1)) * g x u v -
            mvfderiv I (g.scalarCurvature cov) x v /
              (2 * ((Module.finrank ℝ E : ℝ) - 1)) * g x u w) := by
      rw [cottonTensor_apply, hcov.derivSchoutenTensor_eq x u v w,
        hcov.derivSchoutenTensor_eq x u w v]
      field_simp; ring
    simp only [derivWeylTensor_apply, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    change ∑ i, g x (cov.derivCurvatureTensor cov x (b i) (d i) u v) w -
        ((∑ i, g.derivSchoutenTensor cov x (d i) w (b i) * g x u v +
            ∑ i, g.derivSchoutenTensor cov x u v (b i) * g x (d i) w) -
          ∑ i, g.derivSchoutenTensor cov x (d i) v (b i) * g x u w -
          ∑ i, g.derivSchoutenTensor cov x u w (b i) * g x (d i) v) = _
    rw [← Finset.sum_mul, ← Finset.sum_mul, hR, hdiv w, hdiv v, hlin u v w, hlin u w v]
    have hcot_diff : g.cottonTensor cov x u v w =
        g.derivSchoutenTensor cov x u v w - g.derivSchoutenTensor cov x u w v :=
      g.cottonTensor_apply cov x u v w
    linear_combination -hcot + hcot_diff

/-- **Four-dimensional Eisenhart–Weyl divergence identity**: in dimension `4`, for any smooth
torsion-free `g`-compatible connection `cov`,
$$\sum_i (\nabla_{b_i} W)(d_i, u, v, w) = \mathrm{Cot}_{g,\nabla,x}(u, v, w) =
\frac{1}{2}\Bigl(\bigl((\nabla_w \mathrm{Ric})(u, v) - (\nabla_v \mathrm{Ric})(u, w)\bigr) -
\frac{1}{6}\bigl(g(u, v)\,d\mathrm{Scal}(w) - g(u, w)\,d\mathrm{Scal}(v)\bigr)\Bigr).$$ -/
theorem IsMetricCompatible.sum_derivWeylTensor_dualBasis_dim_four
    {ι : Type*} [Fintype ι] [DecidableEq ι] (hcov : g.IsMetricCompatible cov)
    (ht : cov.torsion = 0) (hdim : Module.finrank ℝ E = 4) (x : M)
    (b : Module.Basis ι ℝ (TangentSpace I x)) (u v w : TangentSpace I x) :
    ∑ i, g.derivWeylTensor cov x (b i)
        ((g x).toBilinForm.dualBasis (g.nondegenerate x) b i) u v w =
      (1 / 2 : ℝ) *
        ((cov.derivRicciTensor x u v w - cov.derivRicciTensor x u w v) -
          (1 / 6 : ℝ) * (g x u v * mvfderiv I (g.scalarCurvature cov) x w -
            g x u w * mvfderiv I (g.scalarCurvature cov) x v)) := by
  have hdiv := hcov.sum_derivWeylTensor_dualBasis_eq ht (by omega) x b u v w
  rw [hdim] at hdiv
  have hcot : g.cottonTensor cov x u v w =
      (1 / 2 : ℝ) *
        ((cov.derivRicciTensor x u v w - cov.derivRicciTensor x u w v) -
          (1 / 6 : ℝ) * (g x u v * mvfderiv I (g.scalarCurvature cov) x w -
            g x u w * mvfderiv I (g.scalarCurvature cov) x v)) := by
    rw [cottonTensor_apply, hcov.derivSchoutenTensor_eq x u v w,
      hcov.derivSchoutenTensor_eq x u w v, hdim]
    ring
  rw [← hcot]
  linear_combination hdiv

/-- **Weyl-flatness implies Cotton-flatness in dimension `n ≠ 2, 3`**: if `g.weylTensor cov`
vanishes in a neighborhood of `x` and `cov` is torsion-free and `g`-compatible, then
`g.cottonTensor cov x = 0`. -/
theorem IsMetricCompatible.cottonTensor_eq_zero_of_eventually_weylTensor_eq_zero
    (hcov : g.IsMetricCompatible cov) (ht : cov.torsion = 0)
    (hn2 : Module.finrank ℝ E ≠ 2) (hn3 : Module.finrank ℝ E ≠ 3) {x : M}
    (hW : ∀ᶠ y in 𝓝 x, g.weylTensor cov y = 0) :
    g.cottonTensor cov x = 0 := by
  have hdW : g.derivWeylTensor cov x = 0 :=
    hcov.derivWeylTensor_eq_zero_of_eventually_weylTensor_eq_zero hW
  have h3 : (Module.finrank ℝ E : ℝ) - 3 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hn3)
  ext u v w
  have hsum := hcov.sum_derivWeylTensor_dualBasis_eq ht hn2 x
    (Module.finBasis ℝ (TangentSpace I x)) u v w
  simp only [hdW, LinearMap.zero_apply, Finset.sum_const_zero] at hsum
  exact (mul_eq_zero.mp hsum.symm).resolve_left h3

/-- Global form: if `g.weylTensor cov y = 0` everywhere on `M` (in dimension `n ∉ {2, 3}`), then
`g.cottonTensor cov x = 0` everywhere. -/
theorem IsMetricCompatible.cottonTensor_eq_zero_of_weylTensor_eq_zero
    (hcov : g.IsMetricCompatible cov) (ht : cov.torsion = 0)
    (hn2 : Module.finrank ℝ E ≠ 2) (hn3 : Module.finrank ℝ E ≠ 3)
    (hW : ∀ y : M, g.weylTensor cov y = 0) (x : M) :
    g.cottonTensor cov x = 0 :=
  hcov.cottonTensor_eq_zero_of_eventually_weylTensor_eq_zero ht hn2 hn3 (.of_forall hW)

end MetricCompatibleWeylDiv

end WeylDivergenceSetup

end TauCeti.Manifold.ContMDiffNondegenerateMetric
