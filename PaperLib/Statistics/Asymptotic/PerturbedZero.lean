module

public import Mathlib.Topology.MetricSpace.Contracting
public import TauCeti.Analysis.Matrix.EuclideanLin

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Perturbed-Zero Existence, Uniqueness, and Linearization for $C^1$ Estimating Equations

This module develops quantitative Banach-space and Euclidean perturbation theory for zeros of $C^1$
estimating equations $f(x) + \delta f(x) = 0$ near an isolated regular root $x_0$ of $f(x) = 0$:

1. **Perturbed Newton operator**: `ProbabilityTheory.perturbedNewtonMap` defines
   $T(x) = x - J_0^{-1}(f(x) + \delta f(x))$ for a continuous linear equivalence
   $J_0 : E \simeq_L F$, with fixed-point equivalence $T(x) = x \iff f(x) + \delta f(x) = 0$ and
   Fréchet derivative $-J_0^{-1} \circ ((f'(x) - J_0) + \delta f'(x))$.
2. **Local Banach-space $C^1$ contraction and linearization**: on a closed ball
   $\overline{B}(x_0, r)$ where $\|J_0^{-1}\|\,\|f'(x) - J_0\| \le 1/4$,
   $\|J_0^{-1}\|\,\|\delta f'(x)\| \le 1/4$, and $\|J_0^{-1}\|\,\|\delta f(x_0)\| \le r/2$, the
   perturbed Newton operator is a $(1/2)$-contraction mapping $\overline{B}(x_0, r)$ into itself.
   The Banach fixed-point theorem (`ContractingWith`) yields a unique root
   $x^* \in \overline{B}(x_0, r)$ of $f + \delta f = 0$, the quantitative error bound
   $\|x^* - x_0\| \le 2 \|J_0^{-1}\|\,\|\delta f(x_0)\|$, and the first-order Bahadur-type
   linearization bound
   $\|(x^* - x_0) + J_0^{-1}\delta f(x_0)\| \le \|J_0^{-1}\|(M_1 + M_2)\|x^* - x_0\|$.
3. **Existential $C^1$ local and global-compact perturbed-zero theorems**: when $x_0$ lies in the
   interior of $D_0$ and $f'$ is continuous at $x_0$ with $f'(x_0) = J_0$, small $C^1$
   perturbations admit a unique zero in every sufficiently small closed ball around $x_0$; when in
   addition $D_0$ is compact and $x_0$ is the unique zero of $f$ on $D_0$, the perturbed equation
   admits a unique zero on all of $D_0$, lying inside $D_0 \cap B(x_0, d)$ for any prescribed
   $d > 0$.
4. **Euclidean specialization and sharpness counterexamples**: specializations to
   `EuclideanSpace ℝ (Fin p)` with nonsingular Jacobian matrix `J₀ : Matrix (Fin p) (Fin p) ℝ`
   (`IsUnit J₀.det`), and counterexamples demonstrating that both global uniqueness of the
   unperturbed zero on $D_0$ and the interior-point condition $x_0 \in \mathrm{int}(D_0)$ are
   indispensable.

## Main declarations

* `ProbabilityTheory.perturbedNewtonMap`, `ProbabilityTheory.perturbedNewtonMap_def`,
  `ProbabilityTheory.perturbedNewtonMap_apply`,
  `ProbabilityTheory.perturbedNewtonMap_eq_self_iff`,
  `ProbabilityTheory.isFixedPt_perturbedNewtonMap_iff`,
  `ProbabilityTheory.hasFDerivAt_perturbedNewtonMap`.
* `ProbabilityTheory.lipschitzOnWith_perturbedNewtonMap_closedBall`,
  `ProbabilityTheory.mapsTo_perturbedNewtonMap_closedBall`,
  `ProbabilityTheory.contractingWith_perturbedNewtonMap_closedBall`,
  `ProbabilityTheory.norm_sub_add_symm_le_of_perturbed_zero`,
  `ProbabilityTheory.existsUnique_local_perturbed_zero_of_c1`.
* `ProbabilityTheory.exists_local_perturbed_zero_of_c1`,
  `ProbabilityTheory.exists_global_perturbed_zero_of_compact`.
* `ProbabilityTheory.existsUnique_local_perturbed_zero_euclidean`,
  `ProbabilityTheory.exists_local_perturbed_zero_euclidean`,
  `ProbabilityTheory.exists_global_perturbed_zero_euclidean`.
* `ProbabilityTheory.counterexample_nonunique_global_perturbed_zero`,
  `ProbabilityTheory.counterexample_boundary_perturbed_zero`.
-/

open Metric Set
open scoped NNReal Topology

namespace ProbabilityTheory

section PerturbedNewton

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Perturbed Newton operator** associated to a continuous linear equivalence `J₀ : E ≃L[ℝ] F`,
an unperturbed map `f : E → F`, and a perturbation `δf : E → F`, given by
`x ↦ x - J₀.symm (f x + δf x)`. Its fixed points are precisely the zeros of `f + δf`. -/
@[expose] public def perturbedNewtonMap (J₀ : E ≃L[ℝ] F) (f δf : E → F) (x : E) : E :=
  x - J₀.symm (f x + δf x)

/-- Definitional formula for `perturbedNewtonMap`. -/
public theorem perturbedNewtonMap_def (J₀ : E ≃L[ℝ] F) (f δf : E → F) :
    perturbedNewtonMap J₀ f δf = fun x ↦ x - J₀.symm (f x + δf x) :=
  rfl

@[simp, grind =]
public theorem perturbedNewtonMap_apply (J₀ : E ≃L[ℝ] F) (f δf : E → F) (x : E) :
    perturbedNewtonMap J₀ f δf x = x - J₀.symm (f x + δf x) :=
  rfl

/-- Fixed points of the perturbed Newton operator `perturbedNewtonMap J₀ f δf` are precisely the
zeros of `f + δf`. -/
public theorem perturbedNewtonMap_eq_self_iff (J₀ : E ≃L[ℝ] F) (f δf : E → F) (x : E) :
    perturbedNewtonMap J₀ f δf x = x ↔ f x + δf x = 0 := by
  rw [perturbedNewtonMap_apply, sub_eq_self]
  exact J₀.symm.map_eq_zero_iff

/-- Fixed-point characterization of `perturbedNewtonMap` in terms of `Function.IsFixedPt`. -/
public theorem isFixedPt_perturbedNewtonMap_iff (J₀ : E ≃L[ℝ] F) (f δf : E → F) (x : E) :
    Function.IsFixedPt (perturbedNewtonMap J₀ f δf) x ↔ f x + δf x = 0 :=
  perturbedNewtonMap_eq_self_iff J₀ f δf x

/-- Fréchet derivative of the perturbed Newton operator: if `f` has Fréchet derivative `f'` at `x`
and `δf` has Fréchet derivative `δf'` at `x`, then `perturbedNewtonMap J₀ f δf` has Fréchet
derivative `-J₀.symm ∘ ((f' - J₀) + δf')` at `x`. -/
public theorem hasFDerivAt_perturbedNewtonMap {J₀ : E ≃L[ℝ] F} {f δf : E → F}
    {f' δf' : E →L[ℝ] F} {x : E}
    (hf : HasFDerivAt f f' x) (hδf : HasFDerivAt δf δf' x) :
    HasFDerivAt (perturbedNewtonMap J₀ f δf)
      (-((J₀.symm : F →L[ℝ] E).comp ((f' - (J₀ : E →L[ℝ] F)) + δf'))) x := by
  have hsum : HasFDerivAt (fun y ↦ J₀.symm (f y + δf y))
      ((J₀.symm : F →L[ℝ] E).comp (f' + δf')) x :=
    (J₀.symm : F →L[ℝ] E).hasFDerivAt.comp x (hf.add hδf)
  have hsub : HasFDerivAt (perturbedNewtonMap J₀ f δf)
      (ContinuousLinearMap.id ℝ E - (J₀.symm : F →L[ℝ] E).comp (f' + δf')) x :=
    (hasFDerivAt_id x).sub hsum
  convert hsub using 1
  ext v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearEquiv.coe_coe, neg_apply, add_apply, sub_apply, map_add, map_sub,
    ContinuousLinearEquiv.symm_apply_apply]
  abel

private lemma norm_perturbedNewtonMap_fderiv_le (J₀ : E ≃L[ℝ] F) (f' δf' : E →L[ℝ] F) :
    ‖-((J₀.symm : F →L[ℝ] E).comp ((f' - (J₀ : E →L[ℝ] F)) + δf'))‖ ≤
      ‖(J₀.symm : F →L[ℝ] E)‖ * (‖f' - (J₀ : E →L[ℝ] F)‖ + ‖δf'‖) := by
  rw [norm_neg]
  calc
    ‖(J₀.symm : F →L[ℝ] E).comp ((f' - (J₀ : E →L[ℝ] F)) + δf')‖
        ≤ ‖(J₀.symm : F →L[ℝ] E)‖ * ‖(f' - (J₀ : E →L[ℝ] F)) + δf'‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖(J₀.symm : F →L[ℝ] E)‖ * (‖f' - (J₀ : E →L[ℝ] F)‖ + ‖δf'‖) :=
      mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)

end PerturbedNewton

section LocalBanach

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- On `Metric.closedBall x₀ r`, if `f` and `δf` are Fréchet differentiable with
`‖J₀.symm‖ * ‖f' x - J₀‖ ≤ 1 / 4` and `‖J₀.symm‖ * ‖δf' x‖ ≤ 1 / 4`, then the perturbed Newton
operator `perturbedNewtonMap J₀ f δf` is `(1 / 2)`-Lipschitz on `Metric.closedBall x₀ r`. -/
public theorem lipschitzOnWith_perturbedNewtonMap_closedBall {x₀ : E} {r : ℝ} {J₀ : E ≃L[ℝ] F}
    {f δf : E → F} {f' δf' : E → E →L[ℝ] F}
    (hf : ∀ x ∈ closedBall x₀ r, HasFDerivAt f (f' x) x)
    (hδf : ∀ x ∈ closedBall x₀ r, HasFDerivAt δf (δf' x) x)
    (hf' : ∀ x ∈ closedBall x₀ r, ‖(J₀.symm : F →L[ℝ] E)‖ * ‖f' x - (J₀ : E →L[ℝ] F)‖ ≤ 1 / 4)
    (hδf' : ∀ x ∈ closedBall x₀ r, ‖(J₀.symm : F →L[ℝ] E)‖ * ‖δf' x‖ ≤ 1 / 4) :
    LipschitzOnWith (1 / 2 : ℝ≥0) (perturbedNewtonMap J₀ f δf) (closedBall x₀ r) := by
  refine (convex_closedBall x₀ r).lipschitzOnWith_of_nnNorm_hasFDerivWithin_le
    (fun x hx ↦ (hasFDerivAt_perturbedNewtonMap (hf x hx) (hδf x hx)).hasFDerivWithinAt)
    fun x hx ↦ ?_
  rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
  calc
    ‖-((J₀.symm : F →L[ℝ] E).comp ((f' x - (J₀ : E →L[ℝ] F)) + δf' x))‖
        ≤ ‖(J₀.symm : F →L[ℝ] E)‖ * (‖f' x - (J₀ : E →L[ℝ] F)‖ + ‖δf' x‖) :=
      norm_perturbedNewtonMap_fderiv_le J₀ (f' x) (δf' x)
    _ = ‖(J₀.symm : F →L[ℝ] E)‖ * ‖f' x - (J₀ : E →L[ℝ] F)‖ +
          ‖(J₀.symm : F →L[ℝ] E)‖ * ‖δf' x‖ := mul_add _ _ _
    _ ≤ 1 / 4 + 1 / 4 := add_le_add (hf' x hx) (hδf' x hx)
    _ = 1 / 2 := by norm_num

/-- Under the local $C^1$ contraction conditions on `Metric.closedBall x₀ r` together with
`f x₀ = 0` and `‖J₀.symm‖ * ‖δf x₀‖ ≤ r / 2`, the perturbed Newton operator maps
`Metric.closedBall x₀ r` into itself. -/
public theorem mapsTo_perturbedNewtonMap_closedBall {x₀ : E} {r : ℝ} {J₀ : E ≃L[ℝ] F}
    {f δf : E → F} {f' δf' : E → E →L[ℝ] F}
    (hr : 0 ≤ r) (hf₀ : f x₀ = 0)
    (hf : ∀ x ∈ closedBall x₀ r, HasFDerivAt f (f' x) x)
    (hδf : ∀ x ∈ closedBall x₀ r, HasFDerivAt δf (δf' x) x)
    (hf' : ∀ x ∈ closedBall x₀ r, ‖(J₀.symm : F →L[ℝ] E)‖ * ‖f' x - (J₀ : E →L[ℝ] F)‖ ≤ 1 / 4)
    (hδf₀ : ‖(J₀.symm : F →L[ℝ] E)‖ * ‖δf x₀‖ ≤ r / 2)
    (hδf' : ∀ x ∈ closedBall x₀ r, ‖(J₀.symm : F →L[ℝ] E)‖ * ‖δf' x‖ ≤ 1 / 4) :
    MapsTo (perturbedNewtonMap J₀ f δf) (closedBall x₀ r) (closedBall x₀ r) := by
  have hlip := lipschitzOnWith_perturbedNewtonMap_closedBall hf hδf hf' hδf'
  intro x hx
  have hx₀ : x₀ ∈ closedBall x₀ r := mem_closedBall_self hr
  have hdist₁ : dist (perturbedNewtonMap J₀ f δf x) (perturbedNewtonMap J₀ f δf x₀) ≤
      (1 / 2 : ℝ) * dist x x₀ := by
    simpa only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] using hlip.dist_le_mul x hx x₀ hx₀
  have hdist₂ : dist (perturbedNewtonMap J₀ f δf x₀) x₀ ≤ r / 2 := by
    rw [dist_eq_norm, perturbedNewtonMap_apply, hf₀, zero_add, sub_sub_cancel_left, norm_neg]
    exact ((J₀.symm : F →L[ℝ] E).le_opNorm (δf x₀)).trans hδf₀
  have hx_le : dist x x₀ ≤ r := mem_closedBall.mp hx
  rw [mem_closedBall]
  calc
    dist (perturbedNewtonMap J₀ f δf x) x₀
        ≤ dist (perturbedNewtonMap J₀ f δf x) (perturbedNewtonMap J₀ f δf x₀) +
            dist (perturbedNewtonMap J₀ f δf x₀) x₀ := dist_triangle _ _ _
    _ ≤ (1 / 2 : ℝ) * dist x x₀ + r / 2 := add_le_add hdist₁ hdist₂
    _ ≤ (1 / 2 : ℝ) * r + r / 2 := by linarith
    _ = r := by ring

/-- Restriction of the perturbed Newton operator to a forward-invariant closed ball is
`ContractingWith (1 / 2 : ℝ≥0)`. -/
public theorem contractingWith_perturbedNewtonMap_closedBall {x₀ : E} {r : ℝ} {J₀ : E ≃L[ℝ] F}
    {f δf : E → F} {f' δf' : E → E →L[ℝ] F}
    (hf : ∀ x ∈ closedBall x₀ r, HasFDerivAt f (f' x) x)
    (hδf : ∀ x ∈ closedBall x₀ r, HasFDerivAt δf (δf' x) x)
    (hf' : ∀ x ∈ closedBall x₀ r, ‖(J₀.symm : F →L[ℝ] E)‖ * ‖f' x - (J₀ : E →L[ℝ] F)‖ ≤ 1 / 4)
    (hδf' : ∀ x ∈ closedBall x₀ r, ‖(J₀.symm : F →L[ℝ] E)‖ * ‖δf' x‖ ≤ 1 / 4)
    (hmaps : MapsTo (perturbedNewtonMap J₀ f δf) (closedBall x₀ r) (closedBall x₀ r)) :
    ContractingWith (1 / 2 : ℝ≥0)
      (hmaps.restrict (perturbedNewtonMap J₀ f δf) (closedBall x₀ r) (closedBall x₀ r)) := by
  have hlip := lipschitzOnWith_perturbedNewtonMap_closedBall hf hδf hf' hδf'
  refine ⟨by norm_num, ?_⟩
  intro ⟨x, hx⟩ ⟨y, hy⟩
  exact hlip hx hy

/-- **First-order linearization bound for a perturbed zero**: if `f x₀ = 0`,
`x_star ∈ Metric.closedBall x₀ r` satisfies `f x_star + δf x_star = 0`, and `‖f' x - J₀‖ ≤ M₁`,
`‖δf' x‖ ≤ M₂` uniformly on `Metric.closedBall x₀ r`, then
`‖(x_star - x₀) + J₀.symm (δf x₀)‖ ≤ ‖J₀.symm‖ * (M₁ + M₂) * ‖x_star - x₀‖`. -/
public theorem norm_sub_add_symm_le_of_perturbed_zero {x₀ x_star : E} {r M₁ M₂ : ℝ}
    {J₀ : E ≃L[ℝ] F} {f δf : E → F} {f' δf' : E → E →L[ℝ] F}
    (hf₀ : f x₀ = 0)
    (hf : ∀ x ∈ closedBall x₀ r, HasFDerivAt f (f' x) x)
    (hδf : ∀ x ∈ closedBall x₀ r, HasFDerivAt δf (δf' x) x)
    (hx_mem : x_star ∈ closedBall x₀ r) (hx_zero : f x_star + δf x_star = 0)
    (hM₁ : ∀ x ∈ closedBall x₀ r, ‖f' x - (J₀ : E →L[ℝ] F)‖ ≤ M₁)
    (hM₂ : ∀ x ∈ closedBall x₀ r, ‖δf' x‖ ≤ M₂) :
    ‖(x_star - x₀) + J₀.symm (δf x₀)‖ ≤
      ‖(J₀.symm : F →L[ℝ] E)‖ * (M₁ + M₂) * ‖x_star - x₀‖ := by
  have hx₀ : x₀ ∈ closedBall x₀ r :=
    mem_closedBall_self (dist_nonneg.trans (mem_closedBall.mp hx_mem))
  have hT_star : perturbedNewtonMap J₀ f δf x_star = x_star :=
    (perturbedNewtonMap_eq_self_iff J₀ f δf x_star).mpr hx_zero
  have hT_zero : perturbedNewtonMap J₀ f δf x₀ = x₀ - J₀.symm (δf x₀) := by
    rw [perturbedNewtonMap_apply, hf₀, zero_add]
  have hdiff : perturbedNewtonMap J₀ f δf x_star - perturbedNewtonMap J₀ f δf x₀ =
      (x_star - x₀) + J₀.symm (δf x₀) := by
    rw [hT_star, hT_zero]
    abel
  rw [← hdiff]
  refine (convex_closedBall x₀ r).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun x hx ↦ (hasFDerivAt_perturbedNewtonMap (hf x hx) (hδf x hx)).hasFDerivWithinAt)
    (fun x hx ↦ ?_) hx₀ hx_mem
  calc
    ‖-((J₀.symm : F →L[ℝ] E).comp ((f' x - (J₀ : E →L[ℝ] F)) + δf' x))‖
        ≤ ‖(J₀.symm : F →L[ℝ] E)‖ * (‖f' x - (J₀ : E →L[ℝ] F)‖ + ‖δf' x‖) :=
      norm_perturbedNewtonMap_fderiv_le J₀ (f' x) (δf' x)
    _ ≤ ‖(J₀.symm : F →L[ℝ] E)‖ * (M₁ + M₂) :=
      mul_le_mul_of_nonneg_left (add_le_add (hM₁ x hx) (hM₂ x hx)) (norm_nonneg _)

/-- **Local Banach-space $C^1$ perturbed-zero existence, uniqueness, error, and linearization
theorem**: in a Banach space `E`, if `f x₀ = 0`, `J₀ : E ≃L[ℝ] F`, and on
`Metric.closedBall x₀ r` (`0 ≤ r`) the Fréchet derivatives satisfy
`‖J₀.symm‖ * ‖f' x - J₀‖ ≤ 1 / 4`, `‖J₀.symm‖ * ‖δf' x‖ ≤ 1 / 4`, and
`‖J₀.symm‖ * ‖δf x₀‖ ≤ r / 2`, then there exists a unique `x_star ∈ Metric.closedBall x₀ r` with
`f x_star + δf x_star = 0`, satisfying the quantitative error bound
`‖x_star - x₀‖ ≤ 2 * ‖J₀.symm‖ * ‖δf x₀‖` and the first-order linearization bound
`‖(x_star - x₀) + J₀.symm (δf x₀)‖ ≤ ‖J₀.symm‖ * (M₁ + M₂) * ‖x_star - x₀‖` for any uniform
derivative bounds `M₁, M₂` on `Metric.closedBall x₀ r`. -/
public theorem existsUnique_local_perturbed_zero_of_c1 [CompleteSpace E] {x₀ : E} {r : ℝ}
    {J₀ : E ≃L[ℝ] F} {f δf : E → F} {f' δf' : E → E →L[ℝ] F}
    (hr : 0 ≤ r) (hf₀ : f x₀ = 0)
    (hf : ∀ x ∈ closedBall x₀ r, HasFDerivAt f (f' x) x)
    (hf' : ∀ x ∈ closedBall x₀ r, ‖(J₀.symm : F →L[ℝ] E)‖ * ‖f' x - (J₀ : E →L[ℝ] F)‖ ≤ 1 / 4)
    (hδf : ∀ x ∈ closedBall x₀ r, HasFDerivAt δf (δf' x) x)
    (hδf₀ : ‖(J₀.symm : F →L[ℝ] E)‖ * ‖δf x₀‖ ≤ r / 2)
    (hδf' : ∀ x ∈ closedBall x₀ r, ‖(J₀.symm : F →L[ℝ] E)‖ * ‖δf' x‖ ≤ 1 / 4) :
    ∃ x_star ∈ closedBall x₀ r,
      f x_star + δf x_star = 0 ∧
      (∀ y ∈ closedBall x₀ r, f y + δf y = 0 → y = x_star) ∧
      ‖x_star - x₀‖ ≤ 2 * ‖(J₀.symm : F →L[ℝ] E)‖ * ‖δf x₀‖ ∧
      ∀ (M₁ M₂ : ℝ),
        (∀ x ∈ closedBall x₀ r, ‖f' x - (J₀ : E →L[ℝ] F)‖ ≤ M₁) →
        (∀ x ∈ closedBall x₀ r, ‖δf' x‖ ≤ M₂) →
        ‖(x_star - x₀) + J₀.symm (δf x₀)‖ ≤
          ‖(J₀.symm : F →L[ℝ] E)‖ * (M₁ + M₂) * ‖x_star - x₀‖ := by
  have hmaps := mapsTo_perturbedNewtonMap_closedBall hr hf₀ hf hδf hf' hδf₀ hδf'
  have hcontr := contractingWith_perturbedNewtonMap_closedBall hf hδf hf' hδf' hmaps
  let _ : CompleteSpace (closedBall x₀ r) := isClosed_closedBall.isComplete.completeSpace_coe
  let _ : Nonempty (closedBall x₀ r) := ⟨⟨x₀, mem_closedBall_self hr⟩⟩
  let g := hmaps.restrict (perturbedNewtonMap J₀ f δf) (closedBall x₀ r) (closedBall x₀ r)
  let x_sub : closedBall x₀ r := hcontr.fixedPoint g
  have hx_fix : perturbedNewtonMap J₀ f δf x_sub.val = x_sub.val :=
    congrArg Subtype.val hcontr.fixedPoint_isFixedPt
  have hx_zero : f x_sub.val + δf x_sub.val = 0 :=
    (perturbedNewtonMap_eq_self_iff J₀ f δf x_sub.val).mp hx_fix
  refine ⟨x_sub.val, x_sub.property, hx_zero, ?_, ?_, ?_⟩
  · intro y hy hy_zero
    have hy_fix : Function.IsFixedPt g ⟨y, hy⟩ :=
      Subtype.ext ((perturbedNewtonMap_eq_self_iff J₀ f δf y).mpr hy_zero)
    exact congrArg Subtype.val (hcontr.fixedPoint_unique hy_fix)
  · have hdist := hcontr.dist_fixedPoint_le ⟨x₀, mem_closedBall_self hr⟩
    change dist x₀ x_sub.val ≤
      dist x₀ (perturbedNewtonMap J₀ f δf x₀) / (1 - ((1 / 2 : ℝ≥0) : ℝ)) at hdist
    have hnorm_lhs : dist x₀ x_sub.val = ‖x_sub.val - x₀‖ := by
      rw [dist_comm, dist_eq_norm]
    have hnorm_rhs : dist x₀ (perturbedNewtonMap J₀ f δf x₀) = ‖J₀.symm (δf x₀)‖ := by
      rw [dist_eq_norm, perturbedNewtonMap_apply, hf₀, zero_add, sub_sub_cancel]
    have hhalf : (1 : ℝ) - ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
    rw [hnorm_lhs, hnorm_rhs, hhalf] at hdist
    calc
      ‖x_sub.val - x₀‖ ≤ ‖J₀.symm (δf x₀)‖ / (1 / 2) := hdist
      _ = 2 * ‖J₀.symm (δf x₀)‖ := by ring
      _ ≤ 2 * (‖(J₀.symm : F →L[ℝ] E)‖ * ‖δf x₀‖) :=
        mul_le_mul_of_nonneg_left ((J₀.symm : F →L[ℝ] E).le_opNorm (δf x₀)) (by norm_num)
      _ = 2 * ‖(J₀.symm : F →L[ℝ] E)‖ * ‖δf x₀‖ := by ring
  · intro M₁ M₂ hM₁ hM₂
    exact norm_sub_add_symm_le_of_perturbed_zero hf₀ hf hδf x_sub.property hx_zero hM₁ hM₂

end LocalBanach

section ExistentialGlobal

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Existential local $C^1$ perturbed-zero theorem**: if `x₀ ∈ interior D₀`, `f x₀ = 0`, and `f`
has Fréchet derivative `f'` on `D₀` with `ContinuousAt f' x₀` and `f' x₀ = J₀` for a continuous
linear equivalence `J₀ : E ≃L[ℝ] F`, then there exists `r₀ > 0` such that for every
`r ∈ Set.Ioo 0 r₀`, `Metric.closedBall x₀ r ⊆ D₀` and there exist `d' > 0, d'' > 0` such that every
perturbation `δf` with `∀ x ∈ D₀, HasFDerivAt δf (δf' x) x ∧ ‖δf x‖ < d' ∧ ‖δf' x‖ < d''` admits a
unique zero `x_star` of `f + δf` in `Metric.closedBall x₀ r` with
`‖x_star - x₀‖ ≤ 2 * ‖J₀.symm‖ * ‖δf x₀‖`. -/
public theorem exists_local_perturbed_zero_of_c1 {D₀ : Set E} {x₀ : E} {f : E → F}
    {f' : E → E →L[ℝ] F} {J₀ : E ≃L[ℝ] F}
    (hx₀_int : x₀ ∈ interior D₀) (hf₀ : f x₀ = 0)
    (hf : ∀ x ∈ D₀, HasFDerivAt f (f' x) x)
    (hf'_cont : ContinuousAt f' x₀) (hf'_eq : f' x₀ = (J₀ : E →L[ℝ] F)) :
    ∃ r₀ > 0, ∀ r ∈ Ioo 0 r₀,
      closedBall x₀ r ⊆ D₀ ∧
      ∃ d' > 0, ∃ d'' > 0,
        ∀ (δf : E → F) (δf' : E → E →L[ℝ] F),
          (∀ x ∈ D₀, HasFDerivAt δf (δf' x) x ∧ ‖δf x‖ < d' ∧ ‖δf' x‖ < d'') →
          ∃ x_star ∈ closedBall x₀ r,
            f x_star + δf x_star = 0 ∧
            (∀ y ∈ closedBall x₀ r, f y + δf y = 0 → y = x_star) ∧
            ‖x_star - x₀‖ ≤ 2 * ‖(J₀.symm : F →L[ℝ] E)‖ * ‖δf x₀‖ := by
  let C : ℝ := ‖(J₀.symm : F →L[ℝ] E)‖ + 1
  have hC_pos : 0 < C := by positivity
  have hJ_le_C : ‖(J₀.symm : F →L[ℝ] E)‖ ≤ C := by linarith
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx₀_int)
  have hε_pos : 0 < 1 / (4 * C) := by positivity
  obtain ⟨r₂, hr₂_pos, hr₂_cont⟩ := Metric.continuousAt_iff.mp hf'_cont (1 / (4 * C)) hε_pos
  refine ⟨min r₁ r₂, lt_min hr₁_pos hr₂_pos, fun r ⟨hr_pos, hr_lt⟩ ↦ ?_⟩
  have hball_sub : closedBall x₀ r ⊆ D₀ :=
    (closedBall_subset_ball (lt_of_lt_of_le hr_lt (min_le_left r₁ r₂))).trans hr₁_sub
  refine ⟨hball_sub, r / (2 * C), by positivity, 1 / (4 * C), hε_pos, fun δf δf' hδ ↦ ?_⟩
  have hf'_ball : ∀ x ∈ closedBall x₀ r,
      ‖(J₀.symm : F →L[ℝ] E)‖ * ‖f' x - (J₀ : E →L[ℝ] F)‖ ≤ 1 / 4 := by
    intro x hx
    have hdist : dist x x₀ < r₂ :=
      lt_of_le_of_lt (mem_closedBall.mp hx) (lt_of_lt_of_le hr_lt (min_le_right r₁ r₂))
    have hnorm : ‖f' x - (J₀ : E →L[ℝ] F)‖ < 1 / (4 * C) := by
      simpa only [hf'_eq, dist_eq_norm] using hr₂_cont hdist
    calc
      ‖(J₀.symm : F →L[ℝ] E)‖ * ‖f' x - (J₀ : E →L[ℝ] F)‖
          ≤ C * (1 / (4 * C)) :=
        mul_le_mul hJ_le_C hnorm.le (norm_nonneg _) hC_pos.le
      _ = 1 / 4 := by field_simp
  have hx₀_mem : x₀ ∈ D₀ := hball_sub (mem_closedBall_self hr_pos.le)
  have hδf₀ : ‖(J₀.symm : F →L[ℝ] E)‖ * ‖δf x₀‖ ≤ r / 2 := by
    calc
      ‖(J₀.symm : F →L[ℝ] E)‖ * ‖δf x₀‖
          ≤ C * (r / (2 * C)) :=
        mul_le_mul hJ_le_C (hδ x₀ hx₀_mem).2.1.le (norm_nonneg _) hC_pos.le
      _ = r / 2 := by field_simp
  have hδf'_ball : ∀ x ∈ closedBall x₀ r, ‖(J₀.symm : F →L[ℝ] E)‖ * ‖δf' x‖ ≤ 1 / 4 := by
    intro x hx
    calc
      ‖(J₀.symm : F →L[ℝ] E)‖ * ‖δf' x‖
          ≤ C * (1 / (4 * C)) :=
        mul_le_mul hJ_le_C (hδ x (hball_sub hx)).2.2.le (norm_nonneg _) hC_pos.le
      _ = 1 / 4 := by field_simp
  obtain ⟨x_star, hx_mem, hx_zero, hx_uniq, hx_err, _⟩ :=
    existsUnique_local_perturbed_zero_of_c1 hr_pos.le hf₀
      (fun x hx ↦ hf x (hball_sub hx)) hf'_ball
      (fun x hx ↦ (hδ x (hball_sub hx)).1) hδf₀ hδf'_ball
  exact ⟨x_star, hx_mem, hx_zero, hx_uniq, hx_err⟩

/-- **Global compact $C^1$ perturbed-zero theorem**: if `D₀` is compact, `x₀ ∈ interior D₀`,
`f x₀ = 0`, `f` has Fréchet derivative `f'` on `D₀` (hence is continuous on `D₀`) with
`ContinuousAt f' x₀`, `f' x₀ = J₀` for a continuous linear equivalence `J₀ : E ≃L[ℝ] F`, and `x₀`
is the unique zero of `f` on `D₀`, then for every `d > 0` there exist `d' > 0, d'' > 0` such that
every perturbation `δf` with `∀ x ∈ D₀, HasFDerivAt δf (δf' x) x ∧ ‖δf x‖ < d' ∧ ‖δf' x‖ < d''`
admits a unique zero `x_star` of `f + δf` on all of `D₀`, lying in `D₀ ∩ Metric.ball x₀ d` and
satisfying `‖x_star - x₀‖ ≤ 2 * ‖J₀.symm‖ * ‖δf x₀‖`. -/
public theorem exists_global_perturbed_zero_of_compact {D₀ : Set E} {x₀ : E} {d : ℝ} {f : E → F}
    {f' : E → E →L[ℝ] F} {J₀ : E ≃L[ℝ] F}
    (hD₀_compact : IsCompact D₀) (hx₀_int : x₀ ∈ interior D₀) (hf₀ : f x₀ = 0)
    (hf : ∀ x ∈ D₀, HasFDerivAt f (f' x) x)
    (hf'_cont : ContinuousAt f' x₀) (hf'_eq : f' x₀ = (J₀ : E →L[ℝ] F))
    (hf_uniq : ∀ x ∈ D₀, f x = 0 → x = x₀) (hd : 0 < d) :
    ∃ d' > 0, ∃ d'' > 0,
      ∀ (δf : E → F) (δf' : E → E →L[ℝ] F),
        (∀ x ∈ D₀, HasFDerivAt δf (δf' x) x ∧ ‖δf x‖ < d' ∧ ‖δf' x‖ < d'') →
        ∃ x_star ∈ D₀ ∩ ball x₀ d,
          f x_star + δf x_star = 0 ∧
          (∀ y ∈ D₀, f y + δf y = 0 → y = x_star) ∧
          ‖x_star - x₀‖ ≤ 2 * ‖(J₀.symm : F →L[ℝ] E)‖ * ‖δf x₀‖ := by
  obtain ⟨r₀, hr₀_pos, hloc⟩ :=
    exists_local_perturbed_zero_of_c1 hx₀_int hf₀ hf hf'_cont hf'_eq
  let r : ℝ := min (r₀ / 2) (d / 2)
  have hr_pos : 0 < r := lt_min (half_pos hr₀_pos) (half_pos hd)
  have hr_lt_r₀ : r < r₀ := (min_le_left _ _).trans_lt (half_lt_self hr₀_pos)
  have hr_lt_d : r < d := (min_le_right _ _).trans_lt (half_lt_self hd)
  obtain ⟨hball_sub, d'₁, hd'₁_pos, d'', hd''_pos, hloc_r⟩ := hloc r ⟨hr_pos, hr_lt_r₀⟩
  let K : Set E := D₀ \ ball x₀ r
  by_cases hK : K.Nonempty
  · have hK_compact : IsCompact K := hD₀_compact.diff isOpen_ball
    have hf_cont : ContinuousOn f D₀ := fun x hx ↦ (hf x hx).continuousAt.continuousWithinAt
    have hnorm_cont : ContinuousOn (fun x ↦ ‖f x‖) K :=
      continuous_norm.comp_continuousOn (hf_cont.mono sdiff_subset)
    obtain ⟨x_min, hx_min_mem, hx_min_le⟩ := hK_compact.exists_isMinOn hK hnorm_cont
    have hx_min_ne : x_min ≠ x₀ := by
      intro heq
      exact hx_min_mem.2 (heq ▸ mem_ball_self hr_pos)
    have hm_pos : 0 < ‖f x_min‖ :=
      norm_pos_iff.mpr fun hzero ↦ hx_min_ne (hf_uniq x_min hx_min_mem.1 hzero)
    refine ⟨min d'₁ ‖f x_min‖, lt_min hd'₁_pos hm_pos, d'', hd''_pos, fun δf δf' hδ ↦ ?_⟩
    obtain ⟨x_star, hx_mem, hx_zero, hx_uniq, hx_err⟩ := hloc_r δf δf' fun x hx ↦
      ⟨(hδ x hx).1, lt_of_lt_of_le (hδ x hx).2.1 (min_le_left _ _), (hδ x hx).2.2⟩
    refine ⟨x_star, ⟨hball_sub hx_mem, closedBall_subset_ball hr_lt_d hx_mem⟩, hx_zero, ?_, hx_err⟩
    intro y hy hy_zero
    have hy_ball : y ∈ closedBall x₀ r := by
      by_contra hy_not
      have hy_K : y ∈ K := ⟨hy, fun hball ↦ hy_not (ball_subset_closedBall hball)⟩
      have hfy_ge : ‖f x_min‖ ≤ ‖f y‖ := hx_min_le hy_K
      have hfy_eq : f y = -δf y := eq_neg_of_add_eq_zero_left hy_zero
      have hfy_lt : ‖f y‖ < ‖f x_min‖ := by
        rw [hfy_eq, norm_neg]
        exact lt_of_lt_of_le (hδ y hy).2.1 (min_le_right _ _)
      exact not_lt_of_ge hfy_ge hfy_lt
    exact hx_uniq y hy_ball hy_zero
  · rw [Set.not_nonempty_iff_eq_empty, sdiff_eq_empty] at hK
    refine ⟨d'₁, hd'₁_pos, d'', hd''_pos, fun δf δf' hδ ↦ ?_⟩
    obtain ⟨x_star, hx_mem, hx_zero, hx_uniq, hx_err⟩ := hloc_r δf δf' hδ
    refine ⟨x_star, ⟨hball_sub hx_mem, closedBall_subset_ball hr_lt_d hx_mem⟩, hx_zero, ?_, hx_err⟩
    intro y hy hy_zero
    exact hx_uniq y (ball_subset_closedBall (hK hy)) hy_zero

end ExistentialGlobal

section Euclidean

private lemma coe_toEuclideanCLE_symm {p : ℕ} (J₀ : Matrix (Fin p) (Fin p) ℝ)
    (hJ₀ : J₀.det ≠ 0) :
    ((J₀.toEuclideanCLE hJ₀).symm :
      EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p)) =
      Matrix.toEuclideanCLM (𝕜 := ℝ) J₀⁻¹ := by
  ext x
  simp only [ContinuousLinearEquiv.coe_coe, Matrix.toEuclideanCLE_symm_apply,
    Matrix.toEuclideanCLM_apply]

/-- **Euclidean local $C^1$ perturbed-zero existence, uniqueness, error, and linearization
theorem**: specialization of `existsUnique_local_perturbed_zero_of_c1` to
`EuclideanSpace ℝ (Fin p)` with nonsingular Jacobian matrix `J₀ : Matrix (Fin p) (Fin p) ℝ`
(`IsUnit J₀.det`). -/
public theorem existsUnique_local_perturbed_zero_euclidean {p : ℕ}
    {x₀ : EuclideanSpace ℝ (Fin p)} {r : ℝ} {J₀ : Matrix (Fin p) (Fin p) ℝ}
    {f δf : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {f' δf' : EuclideanSpace ℝ (Fin p) →
      EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p)}
    (hJ₀ : IsUnit J₀.det) (hr : 0 ≤ r) (hf₀ : f x₀ = 0)
    (hf : ∀ x ∈ closedBall x₀ r, HasFDerivAt f (f' x) x)
    (hf' : ∀ x ∈ closedBall x₀ r,
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) J₀⁻¹‖ *
        ‖f' x - Matrix.toEuclideanCLM (𝕜 := ℝ) J₀‖ ≤ 1 / 4)
    (hδf : ∀ x ∈ closedBall x₀ r, HasFDerivAt δf (δf' x) x)
    (hδf₀ : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) J₀⁻¹‖ * ‖δf x₀‖ ≤ r / 2)
    (hδf' : ∀ x ∈ closedBall x₀ r, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) J₀⁻¹‖ * ‖δf' x‖ ≤ 1 / 4) :
    ∃ x_star ∈ closedBall x₀ r,
      f x_star + δf x_star = 0 ∧
      (∀ y ∈ closedBall x₀ r, f y + δf y = 0 → y = x_star) ∧
      ‖x_star - x₀‖ ≤ 2 * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) J₀⁻¹‖ * ‖δf x₀‖ ∧
      ∀ (M₁ M₂ : ℝ),
        (∀ x ∈ closedBall x₀ r, ‖f' x - Matrix.toEuclideanCLM (𝕜 := ℝ) J₀‖ ≤ M₁) →
        (∀ x ∈ closedBall x₀ r, ‖δf' x‖ ≤ M₂) →
        ‖(x_star - x₀) + J₀⁻¹.toEuclideanLin (δf x₀)‖ ≤
          ‖Matrix.toEuclideanCLM (𝕜 := ℝ) J₀⁻¹‖ * (M₁ + M₂) * ‖x_star - x₀‖ := by
  simpa only [Matrix.coe_toEuclideanCLE J₀ hJ₀.ne_zero, coe_toEuclideanCLE_symm J₀ hJ₀.ne_zero,
    Matrix.toEuclideanCLE_symm_apply] using
    existsUnique_local_perturbed_zero_of_c1 (J₀ := J₀.toEuclideanCLE hJ₀.ne_zero) hr hf₀ hf
      (by simpa only [Matrix.coe_toEuclideanCLE, coe_toEuclideanCLE_symm] using hf')
      hδf
      (by simpa only [coe_toEuclideanCLE_symm] using hδf₀)
      (by simpa only [coe_toEuclideanCLE_symm] using hδf')

/-- **Euclidean existential local $C^1$ perturbed-zero theorem**: specialization of
`exists_local_perturbed_zero_of_c1` to `EuclideanSpace ℝ (Fin p)` with nonsingular Jacobian
`J₀ : Matrix (Fin p) (Fin p) ℝ`. -/
public theorem exists_local_perturbed_zero_euclidean {p : ℕ}
    {D₀ : Set (EuclideanSpace ℝ (Fin p))} {x₀ : EuclideanSpace ℝ (Fin p)}
    {f : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {f' : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p)}
    {J₀ : Matrix (Fin p) (Fin p) ℝ}
    (hJ₀ : IsUnit J₀.det) (hx₀_int : x₀ ∈ interior D₀) (hf₀ : f x₀ = 0)
    (hf : ∀ x ∈ D₀, HasFDerivAt f (f' x) x)
    (hf'_cont : ContinuousAt f' x₀)
    (hf'_eq : f' x₀ = Matrix.toEuclideanCLM (𝕜 := ℝ) J₀) :
    ∃ r₀ > 0, ∀ r ∈ Ioo 0 r₀,
      closedBall x₀ r ⊆ D₀ ∧
      ∃ d' > 0, ∃ d'' > 0,
        ∀ (δf : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
          (δf' : EuclideanSpace ℝ (Fin p) →
            EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p)),
          (∀ x ∈ D₀, HasFDerivAt δf (δf' x) x ∧ ‖δf x‖ < d' ∧ ‖δf' x‖ < d'') →
          ∃ x_star ∈ closedBall x₀ r,
            f x_star + δf x_star = 0 ∧
            (∀ y ∈ closedBall x₀ r, f y + δf y = 0 → y = x_star) ∧
            ‖x_star - x₀‖ ≤ 2 * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) J₀⁻¹‖ * ‖δf x₀‖ := by
  simpa only [coe_toEuclideanCLE_symm J₀ hJ₀.ne_zero] using
    exists_local_perturbed_zero_of_c1 (J₀ := J₀.toEuclideanCLE hJ₀.ne_zero) hx₀_int hf₀ hf
      hf'_cont (hf'_eq.trans (Matrix.coe_toEuclideanCLE J₀ hJ₀.ne_zero).symm)

/-- **Euclidean global compact $C^1$ perturbed-zero theorem**: specialization of
`exists_global_perturbed_zero_of_compact` to `EuclideanSpace ℝ (Fin p)` with nonsingular Jacobian
matrix `J₀ : Matrix (Fin p) (Fin p) ℝ` (`IsUnit J₀.det`). -/
public theorem exists_global_perturbed_zero_euclidean {p : ℕ}
    {D₀ : Set (EuclideanSpace ℝ (Fin p))} {x₀ : EuclideanSpace ℝ (Fin p)} {d : ℝ}
    {f : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {f' : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p)}
    {J₀ : Matrix (Fin p) (Fin p) ℝ}
    (hJ₀ : IsUnit J₀.det) (hD₀_compact : IsCompact D₀)
    (hx₀_int : x₀ ∈ interior D₀) (hf₀ : f x₀ = 0)
    (hf : ∀ x ∈ D₀, HasFDerivAt f (f' x) x)
    (hf'_cont : ContinuousAt f' x₀)
    (hf'_eq : f' x₀ = Matrix.toEuclideanCLM (𝕜 := ℝ) J₀)
    (hf_uniq : ∀ x ∈ D₀, f x = 0 → x = x₀) (hd : 0 < d) :
    ∃ d' > 0, ∃ d'' > 0,
      ∀ (δf : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
        (δf' : EuclideanSpace ℝ (Fin p) →
          EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p)),
        (∀ x ∈ D₀, HasFDerivAt δf (δf' x) x ∧ ‖δf x‖ < d' ∧ ‖δf' x‖ < d'') →
        ∃ x_star ∈ D₀ ∩ ball x₀ d,
          f x_star + δf x_star = 0 ∧
          (∀ y ∈ D₀, f y + δf y = 0 → y = x_star) ∧
          ‖x_star - x₀‖ ≤ 2 * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) J₀⁻¹‖ * ‖δf x₀‖ := by
  simpa only [coe_toEuclideanCLE_symm J₀ hJ₀.ne_zero] using
    exists_global_perturbed_zero_of_compact (J₀ := J₀.toEuclideanCLE hJ₀.ne_zero) hD₀_compact
      hx₀_int hf₀ hf hf'_cont (hf'_eq.trans (Matrix.coe_toEuclideanCLE J₀ hJ₀.ne_zero).symm)
      hf_uniq hd

end Euclidean

section Counterexamples

/-- **Sharpness counterexample (multiple zeros on $D_0$)**: on the compact interval
`D₀ = Set.Icc (-1 : ℝ) 1`, the $C^1$ function `f θ = θ * (θ - 1)` has `0 ∈ interior D₀`, `f 0 = 0`,
and nonsingular derivative `deriv f 0 = -1 ≠ 0`, yet for the zero perturbation `δf = 0` (which
satisfies `‖δf θ‖ < d'` and `‖δf' θ‖ < d''` for every `d' > 0, d'' > 0`), `f + δf` has two
distinct zeros `0` and `1` in `D₀ ∩ Metric.ball 0 2`. This refutes any global perturbed-zero
uniqueness statement that omits global uniqueness of the unperturbed zero on `D₀`. -/
public theorem counterexample_nonunique_global_perturbed_zero :
    let D₀ : Set ℝ := Icc (-1) 1
    let f : ℝ → ℝ := fun θ ↦ θ * (θ - 1)
    let f' : ℝ → ℝ →L[ℝ] ℝ := fun θ ↦ (2 * θ - 1) • ContinuousLinearMap.id ℝ ℝ
    let δf : ℝ → ℝ := fun _ ↦ 0
    let δf' : ℝ → ℝ →L[ℝ] ℝ := fun _ ↦ 0
    IsCompact D₀ ∧
    (0 : ℝ) ∈ interior D₀ ∧
    f 0 = 0 ∧
    deriv f 0 = -1 ∧
    (∀ θ ∈ D₀, HasFDerivAt f (f' θ) θ) ∧
    ContinuousAt f' 0 ∧
    f' 0 = (ContinuousLinearEquiv.neg ℝ : ℝ ≃L[ℝ] ℝ).toContinuousLinearMap ∧
    ∀ d' > 0, ∀ d'' > 0,
      (∀ θ ∈ D₀, HasFDerivAt δf (δf' θ) θ ∧ ‖δf θ‖ < d' ∧ ‖δf' θ‖ < d'') ∧
      (0 : ℝ) ∈ D₀ ∩ ball 0 2 ∧
      (1 : ℝ) ∈ D₀ ∩ ball 0 2 ∧
      (0 : ℝ) ≠ 1 ∧
      f 0 + δf 0 = 0 ∧
      f 1 + δf 1 = 0 ∧
      ¬ ∃! θ, θ ∈ D₀ ∩ ball 0 2 ∧ f θ + δf θ = 0 := by
  dsimp only
  have hderiv : ∀ θ : ℝ, HasDerivAt (fun t : ℝ ↦ t * (t - 1)) (2 * θ - 1) θ := fun θ ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ t) 1 θ := hasDerivAt_id θ
    have h2 : HasDerivAt (fun t : ℝ ↦ t - 1) 1 θ := (hasDerivAt_id θ).sub_const 1
    convert h1.mul h2 using 1
    ring
  have hfderiv : ∀ θ : ℝ,
      HasFDerivAt (fun t : ℝ ↦ t * (t - 1))
        ((2 * θ - 1) • ContinuousLinearMap.id ℝ ℝ) θ := fun θ ↦ by
    convert (hderiv θ).hasFDerivAt using 1
    ext; simp
  refine ⟨isCompact_Icc, ?_, by norm_num, ?_, fun θ _ ↦ hfderiv θ, ?_, ?_, ?_⟩
  · rw [interior_Icc]; exact ⟨by norm_num, by norm_num⟩
  · rw [(hderiv 0).deriv]; norm_num
  · exact ((continuous_const.mul continuous_id).sub continuous_const).smul continuous_const
      |>.continuousAt
  · ext; simp
  · intro d' hd' d'' hd''
    have h0_mem : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 ∩ ball 0 2 :=
      ⟨⟨by norm_num, by norm_num⟩, mem_ball_self (by norm_num)⟩
    have h1_mem : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 ∩ ball 0 2 :=
      ⟨⟨by norm_num, by norm_num⟩, by rw [mem_ball, Real.dist_eq]; norm_num⟩
    have h0_zero : (0 : ℝ) * (0 - 1) + 0 = 0 := by norm_num
    have h1_zero : (1 : ℝ) * (1 - 1) + 0 = 0 := by norm_num
    refine ⟨fun θ _ ↦ ⟨hasFDerivAt_const (0 : ℝ) θ, by simpa, by simpa⟩,
      h0_mem, h1_mem, by norm_num, h0_zero, h1_zero, ?_⟩
    rintro ⟨θ_star, _, huniq⟩
    linarith [huniq 0 ⟨h0_mem, h0_zero⟩, huniq 1 ⟨h1_mem, h1_zero⟩]

/-- **Sharpness counterexample (boundary root)**: on the compact interval `D₀ = Set.Icc (0 : ℝ) 1`,
the function `f θ = θ` has unique zero `0 ∈ D₀` and nonsingular constant derivative `id`, yet
`0 ∉ interior D₀` and for every `d' > 0, d'' > 0` the constant perturbation `δf ≡ d' / 2` satisfies
`‖δf θ‖ < d'` and `‖δf' θ‖ < d''` on `D₀` while `f + δf` has no zero in `D₀`. -/
public theorem counterexample_boundary_perturbed_zero :
    let D₀ : Set ℝ := Icc 0 1
    let f : ℝ → ℝ := id
    let f' : ℝ → ℝ →L[ℝ] ℝ := fun _ ↦ ContinuousLinearMap.id ℝ ℝ
    IsCompact D₀ ∧
    (0 : ℝ) ∈ D₀ ∧
    (0 : ℝ) ∉ interior D₀ ∧
    f 0 = 0 ∧
    (∀ θ ∈ D₀, f θ = 0 → θ = 0) ∧
    (∀ θ ∈ D₀, HasFDerivAt f (f' θ) θ) ∧
    ContinuousAt f' 0 ∧
    f' 0 = (ContinuousLinearEquiv.refl ℝ ℝ : ℝ ≃L[ℝ] ℝ).toContinuousLinearMap ∧
    ∀ d' > 0, ∀ d'' > 0,
      ∃ (δf : ℝ → ℝ) (δf' : ℝ → ℝ →L[ℝ] ℝ),
        (∀ θ ∈ D₀, HasFDerivAt δf (δf' θ) θ ∧ ‖δf θ‖ < d' ∧ ‖δf' θ‖ < d'') ∧
        ∀ θ ∈ D₀, f θ + δf θ ≠ 0 := by
  dsimp only
  refine ⟨isCompact_Icc, ⟨le_rfl, zero_le_one⟩, by simp [interior_Icc], rfl, fun θ _ h ↦ h,
    fun θ _ ↦ hasFDerivAt_id θ, continuousAt_const, rfl, fun d' hd' d'' hd'' ↦ ?_⟩
  refine ⟨fun _ ↦ d' / 2, fun _ ↦ 0, fun θ _ ↦ ?_,
    fun θ hθ ↦ ne_of_gt (show 0 < θ + d' / 2 by linarith [hθ.1])⟩
  refine ⟨hasFDerivAt_const (d' / 2) θ, ?_, by simpa⟩
  rw [Real.norm_eq_abs, abs_of_pos (half_pos hd')]
  exact half_lt_self hd'

end Counterexamples

end ProbabilityTheory
