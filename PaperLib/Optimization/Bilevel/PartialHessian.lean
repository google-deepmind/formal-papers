module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Strong.Basic
public import Mathlib.Analysis.Convex.Strong.InnerProductSpace
public import Mathlib.Analysis.InnerProductSpace.Adjoint

import PaperLib.Optimization.Convex.WeightedInverse
import PaperLib.Optimization.FirstOrder.ConvexGradient
import PaperLib.Optimization.FirstOrder.StrongSmooth
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.InnerProductSpace.Coercive

/-!
# Partial Gradients, Partial Hessians, and Surrogate Bilevel Hypergradients

Hilbert-space partial gradient and partial Hessian operators for unconstrained smooth bilevel
optimization problems with strongly convex lower-level objectives (Dempe, *Foundations of Bilevel
Programming*, 2002; Ghadimi and Wang, 2018), proved under standard Lean axioms:

1. **Partial gradients, partial Hessians, and surrogate hypergradient**: `partialGradX`,
   `partialGradY`, `partialHessYY`, `partialHessXY`, and `surrogateHypergrad`.
2. **Lower-level Hessian spectrum and contraction**: self-adjointness `adjoint_partialHessYY`,
   quadratic coercivity `mul_norm_sq_le_inner_partialHessYY`, operator invertibility
   `isUnit_partialHessYY`, inverse operator-norm bound `norm_ringInverse_partialHessYY_le`, and
   Richardson step contraction `norm_id_sub_inv_smul_partialHessYY_le`.
3. **Lower-level minimizer existence and uniqueness**: Hilbert-space global minimizer existence and
   uniqueness `existsUnique_argMin_of_strongConvexOn`, together with an exact quadratic sharpness
   witness on `ℝ` (`quadratic_partialHessYY_sharpness_real`).

## Main declarations

* `Optimization.Bilevel.partialGradX`, `Optimization.Bilevel.partialGradY`,
  `Optimization.Bilevel.partialHessYY`, `Optimization.Bilevel.partialHessXY`,
  `Optimization.Bilevel.surrogateHypergrad`.
* `Optimization.Bilevel.adjoint_partialHessYY`,
  `Optimization.Bilevel.mul_norm_sq_le_inner_partialHessYY`,
  `Optimization.Bilevel.isUnit_partialHessYY`,
  `Optimization.Bilevel.norm_ringInverse_partialHessYY_le`,
  `Optimization.Bilevel.norm_id_sub_inv_smul_partialHessYY_le`.
* `Optimization.Bilevel.existsUnique_argMin_of_strongConvexOn`,
  `Optimization.Bilevel.quadratic_partialHessYY_sharpness_real`.

## References

* Peiwen Qiu, Yining Li, Zhuqing Liu, Prashant Khanduri, Jia Liu, et al., *DIAMOND: Taming
  Sample and Communication Complexities in Decentralized Bilevel Optimization*, arXiv:2212.02376
  (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter Set Topology
open PaperLib.Optimization.FirstOrder
open scoped InnerProductSpace

namespace Optimization.Bilevel

/-! ### 1. Partial Gradients, Partial Hessians, and Surrogate Hypergradient -/

section PartialGradX

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Partial gradient `∇_x f(x, y)` of a bivariate objective `f : E → F → ℝ` with respect to the
upper-level variable `x : E` at fixed `y : F`. -/
noncomputable def partialGradX (f : E → F → ℝ) (x : E) (y : F) : E :=
  gradient (fun x' ↦ f x' y) x

theorem partialGradX_def (f : E → F → ℝ) :
    partialGradX f = fun x y ↦ gradient (fun x' ↦ f x' y) x := by
  rfl

@[simp, grind =]
theorem partialGradX_apply (f : E → F → ℝ) (x : E) (y : F) :
    partialGradX f x y = gradient (fun x' ↦ f x' y) x := by
  rfl

end PartialGradX

section PartialY

variable {E F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- Partial gradient `∇_y f(x, y)` of a bivariate objective `f : E → F → ℝ` with respect to the
lower-level variable `y : F` at fixed `x : E`. -/
noncomputable def partialGradY (f : E → F → ℝ) (x : E) (y : F) : F :=
  gradient (f x) y

theorem partialGradY_def (f : E → F → ℝ) :
    partialGradY f = fun x y ↦ gradient (f x) y := by
  rfl

@[simp, grind =]
theorem partialGradY_apply (f : E → F → ℝ) (x : E) (y : F) :
    partialGradY f x y = gradient (f x) y := by
  rfl

/-- Lower-level partial Hessian operator `∇²_{yy} g(x, y) : F →L[ℝ] F`, defined as the Fréchet
derivative of `y' ↦ ∇_y g(x, y')` at `y`. -/
noncomputable def partialHessYY (g : E → F → ℝ) (x : E) (y : F) : F →L[ℝ] F :=
  fderiv ℝ (gradient (g x)) y

theorem partialHessYY_def (g : E → F → ℝ) :
    partialHessYY g = fun x y ↦ fderiv ℝ (gradient (g x)) y := by
  rfl

@[simp, grind =]
theorem partialHessYY_apply (g : E → F → ℝ) (x : E) (y : F) :
    partialHessYY g x y = fderiv ℝ (gradient (g x)) y := by
  rfl

private lemma gradient_eq_toDual_symm_comp (φ : F → ℝ) :
    gradient φ =
      (InnerProductSpace.toDual ℝ F).symm.toLinearIsometry.toContinuousLinearMap ∘
        fderiv ℝ φ := by
  rfl

private lemma inner_partialHessYY_eq_fderiv_fderiv {g : E → F → ℝ} {x : E}
    (hg : ContDiff ℝ 2 (g x)) (y u v : F) :
    ⟪partialHessYY g x y u, v⟫_ℝ = fderiv ℝ (fderiv ℝ (g x)) y u v := by
  have hdf : DifferentiableAt ℝ (fderiv ℝ (g x)) y :=
    (hg.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiable one_ne_zero y
  let D : StrongDual ℝ F →L[ℝ] F :=
    (InnerProductSpace.toDual ℝ F).symm.toLinearIsometry.toContinuousLinearMap
  have hgrad : HasFDerivAt (gradient (g x)) (D.comp (fderiv ℝ (fderiv ℝ (g x)) y)) y := by
    rw [gradient_eq_toDual_symm_comp]
    exact D.hasFDerivAt.comp y hdf.hasFDerivAt
  rw [partialHessYY_apply, hgrad.fderiv, ContinuousLinearMap.comp_apply]
  exact InnerProductSpace.toDual_symm_apply

private lemma hasDerivAt_gradient_line {g : E → F → ℝ} {x : E}
    (hg : ContDiff ℝ 2 (g x)) (y v : F) :
    HasDerivAt (fun t : ℝ ↦ gradient (g x) (y + t • v)) (partialHessYY g x y v) 0 := by
  have hdf : DifferentiableAt ℝ (fderiv ℝ (g x)) y :=
    (hg.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiable one_ne_zero y
  let D : StrongDual ℝ F →L[ℝ] F :=
    (InnerProductSpace.toDual ℝ F).symm.toLinearIsometry.toContinuousLinearMap
  have hgrad : DifferentiableAt ℝ (gradient (g x)) y := by
    rw [gradient_eq_toDual_symm_comp]
    exact D.differentiableAt.comp y hdf
  have hline : HasDerivAt (fun t : ℝ ↦ y + t • v) v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add y
  have hgrad_at : HasFDerivAt (gradient (g x)) (fderiv ℝ (gradient (g x)) y)
      (y + (0 : ℝ) • v) := by
    simpa only [zero_smul, add_zero] using hgrad.hasFDerivAt
  simpa only [partialHessYY_apply, Function.comp_def] using hgrad_at.comp_hasDerivAt 0 hline

/-- Self-adjointness of the lower-level partial Hessian `∇²_{yy} g(x, y)` when `g x` is `C²`. -/
theorem adjoint_partialHessYY {g : E → F → ℝ} {x : E} (hg : ContDiff ℝ 2 (g x)) (y : F) :
    (partialHessYY g x y).adjoint = partialHessYY g x y := by
  have hsymm : IsSymmSndFDerivAt ℝ (g x) y :=
    hg.contDiffAt.isSymmSndFDerivAt (by simp)
  ext u
  apply ext_inner_right ℝ
  intro v
  rw [ContinuousLinearMap.adjoint_inner_left, real_inner_comm,
    inner_partialHessYY_eq_fderiv_fderiv hg y v u,
    inner_partialHessYY_eq_fderiv_fderiv hg y u v, hsymm.eq v u]

/-- Quadratic coercivity `μ_g ‖v‖² ≤ ⟪∇²_{yy} g(x, y) v, v⟫` of the lower-level partial Hessian
under `μ_g`-strong convexity and `C²` regularity of `g x`. -/
theorem mul_norm_sq_le_inner_partialHessYY {g : E → F → ℝ} {x : E} {μ_g : ℝ}
    (hconv : StrongConvexOn univ μ_g (g x)) (hg : ContDiff ℝ 2 (g x)) (y v : F) :
    μ_g * ‖v‖ ^ 2 ≤ ⟪partialHessYY g x y v, v⟫_ℝ := by
  have hd : ∀ z : F, HasFDerivAt (g x) (innerSL ℝ (gradient (g x) z)) z := fun z ↦
    hasGradientAt_iff_hasFDerivAt_innerSL.mp
      ((hg.differentiable (by norm_num)).differentiableAt.hasGradientAt)
  have hslope : Tendsto
      (fun t : ℝ ↦ ⟪t⁻¹ • (gradient (g x) (y + t • v) - gradient (g x) y), v⟫_ℝ)
      (𝓝[>] 0) (𝓝 ⟪partialHessYY g x y v, v⟫_ℝ) := by
    have ht := (hasDerivAt_gradient_line hg y v).tendsto_slope_zero_right
    exact (Filter.Tendsto.inner ht tendsto_const_nhds).congr'
      (Eventually.of_forall fun t ↦ by simp [smul_sub])
  refine ge_of_tendsto hslope (eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun t ht ↦ ?_))
  rw [mem_Ioi] at ht
  have hmono := TauCeti.mul_norm_sq_le_inner_grad_sub_of_strongConvexOn hconv hd (y + t • v) y
  rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le, mul_pow,
    real_inner_smul_right] at hmono
  rw [real_inner_smul_left]
  have ht2 : 0 < t ^ 2 := sq_pos_of_pos ht
  have hdiv : μ_g * ‖v‖ ^ 2 ≤
      (t * ⟪gradient (g x) (y + t • v) - gradient (g x) y, v⟫_ℝ) / t ^ 2 := by
    rw [le_div_iff₀ ht2]
    linarith
  calc μ_g * ‖v‖ ^ 2
      ≤ (t * ⟪gradient (g x) (y + t • v) - gradient (g x) y, v⟫_ℝ) / t ^ 2 := hdiv
    _ = t⁻¹ * ⟪gradient (g x) (y + t • v) - gradient (g x) y, v⟫_ℝ := by
        field_simp [ht.ne']

/-- Invertibility of `∇²_{yy} g(x, y)` in the operator ring `F →L[ℝ] F` when `g x` is `C²` and
`μ_g`-strongly convex with `0 < μ_g`. -/
theorem isUnit_partialHessYY {g : E → F → ℝ} {x : E} {μ_g : ℝ} (hμ_g : 0 < μ_g)
    (hconv : StrongConvexOn univ μ_g (g x)) (hg : ContDiff ℝ 2 (g x)) (y : F) :
    IsUnit (partialHessYY g x y) :=
  ContinuousLinearMap.isUnit_of_coercive (partialHessYY g x y) hμ_g
    (by simpa using mul_norm_sq_le_inner_partialHessYY hconv hg y)

/-- Operator-norm bound `‖[∇²_{yy} g(x, y)]⁻¹‖ ≤ μ_g⁻¹` under `μ_g`-strong convexity (`0 < μ_g`)
and `C²` regularity of `g x`. -/
theorem norm_ringInverse_partialHessYY_le {g : E → F → ℝ} {x : E} {μ_g : ℝ} (hμ_g : 0 < μ_g)
    (hconv : StrongConvexOn univ μ_g (g x)) (hg : ContDiff ℝ 2 (g x)) (y : F) :
    ‖Ring.inverse (partialHessYY g x y)‖ ≤ μ_g⁻¹ :=
  TauCeti.norm_ringInverse_le_of_coercive (partialHessYY g x y) hμ_g
    (mul_norm_sq_le_inner_partialHessYY hconv hg y)

private lemma opNorm_le_of_selfAdjoint_nonneg_le {S : F →L[ℝ] F} {M : ℝ} (hM : 0 ≤ M)
    (hsa : S.adjoint = S) (h0 : ∀ v : F, 0 ≤ ⟪S v, v⟫_ℝ)
    (hub : ∀ v : F, ⟪S v, v⟫_ℝ ≤ M * ‖v‖ ^ 2) :
    ‖S‖ ≤ M := by
  refine ContinuousLinearMap.opNorm_le_bound S hM fun u ↦ ?_
  by_cases hu : u = 0
  · simp [hu]
  by_cases hSu : S u = 0
  · rw [hSu, norm_zero]
    exact mul_nonneg hM (norm_nonneg u)
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hSu_pos : 0 < ‖S u‖ := norm_pos_iff.mpr hSu
  let w : F := (‖u‖ / ‖S u‖) • S u
  have hw_norm : ‖w‖ = ‖u‖ := by
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hu_pos.le hSu_pos.le),
      div_mul_cancel₀ _ hSu_pos.ne']
  have hsymm : ⟪S w, u⟫_ℝ = ⟪S u, w⟫_ℝ := by
    rw [← ContinuousLinearMap.adjoint_inner_right, hsa, real_inner_comm]
  have hdiff : 0 ≤ ⟪S (u - w), u - w⟫_ℝ := h0 (u - w)
  rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, hsymm] at hdiff
  have h2 : 2 * ⟪S u, w⟫_ℝ ≤ M * ‖u‖ ^ 2 + M * ‖w‖ ^ 2 := by
    linarith [hub u, hub w]
  have hSuw : ⟪S u, w⟫_ℝ = ‖u‖ * ‖S u‖ := by
    simp only [w, real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp [hSu_pos.ne']
  rw [hSuw, hw_norm] at h2
  nlinarith

/-- Contraction bound `‖I - L_g⁻¹ ∇²_{yy} g(x, y)‖ ≤ 1 - μ_g / L_g` for a `C²`, `μ_g`-strongly
convex, `L_g`-smooth lower-level objective (`0 < μ_g ≤ L_g`). -/
theorem norm_id_sub_inv_smul_partialHessYY_le {g : E → F → ℝ} {x : E} {μ_g L_g : ℝ}
    (hμ_g : 0 < μ_g) (hμL : μ_g ≤ L_g) (hconv : StrongConvexOn univ μ_g (g x))
    (hg : ContDiff ℝ 2 (g x))
    (hlip : ∀ y₁ y₂ : F, ‖partialGradY g x y₁ - partialGradY g x y₂‖ ≤ L_g * ‖y₁ - y₂‖)
    (y : F) :
    ‖ContinuousLinearMap.id ℝ F - L_g⁻¹ • partialHessYY g x y‖ ≤ 1 - μ_g / L_g := by
  have hL_pos : 0 < L_g := hμ_g.trans_le hμL
  have hH_ub : ∀ v : F, ⟪partialHessYY g x y v, v⟫_ℝ ≤ L_g * ‖v‖ ^ 2 := fun v ↦ by
    have ht := (hasDerivAt_gradient_line hg y v).tendsto_slope_zero_right.norm
    have hnorm_le : ‖partialHessYY g x y v‖ ≤ L_g * ‖v‖ := by
      refine le_of_tendsto ht (eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun t ht' ↦ ?_))
      rw [mem_Ioi] at ht'
      have hl := hlip (y + t • v) y
      simp only [partialGradY_apply, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg ht'.le] at hl
      calc ‖t⁻¹ • (gradient (g x) (y + (0 + t) • v) - gradient (g x) (y + (0 : ℝ) • v))‖
          = t⁻¹ * ‖gradient (g x) (y + t • v) - gradient (g x) y‖ := by
            rw [zero_add, zero_smul, add_zero, norm_smul,
              Real.norm_of_nonneg (inv_nonneg.mpr ht'.le)]
        _ ≤ t⁻¹ * (L_g * (t * ‖v‖)) := mul_le_mul_of_nonneg_left hl (inv_nonneg.mpr ht'.le)
        _ = L_g * ‖v‖ := by field_simp [ht'.ne']
    calc ⟪partialHessYY g x y v, v⟫_ℝ
        ≤ ‖partialHessYY g x y v‖ * ‖v‖ := real_inner_le_norm _ _
      _ ≤ L_g * ‖v‖ * ‖v‖ := mul_le_mul_of_nonneg_right hnorm_le (norm_nonneg v)
      _ = L_g * ‖v‖ ^ 2 := by ring
  let S : F →L[ℝ] F := ContinuousLinearMap.id ℝ F - L_g⁻¹ • partialHessYY g x y
  have hsa : S.adjoint = S := by
    change (ContinuousLinearMap.id ℝ F - L_g⁻¹ • partialHessYY g x y).adjoint =
      ContinuousLinearMap.id ℝ F - L_g⁻¹ • partialHessYY g x y
    rw [map_sub, ContinuousLinearMap.adjoint_id, map_smul, adjoint_partialHessYY hg y]
  refine opNorm_le_of_selfAdjoint_nonneg_le (sub_nonneg.mpr ((div_le_one hL_pos).mpr hμL)) hsa
    (fun v ↦ ?_) (fun v ↦ ?_)
  · simp only [sub_apply, ContinuousLinearMap.id_apply, smul_apply, inner_sub_left,
      real_inner_self_eq_norm_sq, real_inner_smul_left]
    have := mul_le_mul_of_nonneg_left (hH_ub v) (inv_nonneg.mpr hL_pos.le)
    rw [inv_mul_cancel_left₀ hL_pos.ne'] at this
    linarith
  · simp only [sub_apply, ContinuousLinearMap.id_apply, smul_apply, inner_sub_left,
      real_inner_self_eq_norm_sq, real_inner_smul_left]
    have hlow := mul_le_mul_of_nonneg_left (mul_norm_sq_le_inner_partialHessYY hconv hg y v)
      (inv_nonneg.mpr hL_pos.le)
    have heq : L_g⁻¹ * (μ_g * ‖v‖ ^ 2) = (μ_g / L_g) * ‖v‖ ^ 2 := by ring
    linarith

end PartialY

section MixedDerivatives

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- Mixed partial Hessian operator `∇²_{xy} g(x, y) : F →L[ℝ] E`, defined as the Hilbert adjoint of
the Fréchet derivative of `x' ↦ ∇_y g(x', y)` at `x`. -/
noncomputable def partialHessXY (g : E → F → ℝ) (x : E) (y : F) : F →L[ℝ] E :=
  (fderiv ℝ (fun x' ↦ gradient (g x') y) x).adjoint

theorem partialHessXY_def (g : E → F → ℝ) :
    partialHessXY g = fun x y ↦ (fderiv ℝ (fun x' ↦ gradient (g x') y) x).adjoint := by
  rfl

@[simp, grind =]
theorem partialHessXY_apply (g : E → F → ℝ) (x : E) (y : F) :
    partialHessXY g x y = (fderiv ℝ (fun x' ↦ gradient (g x') y) x).adjoint := by
  rfl

/-- Surrogate (approximate) bilevel hypergradient
`∇̄f(x, y) = ∇_x f(x, y) - ∇²_{xy} g(x, y) [∇²_{yy} g(x, y)]⁻¹ ∇_y f(x, y)` evaluated at an
arbitrary pair `(x, y) : E × F`. -/
noncomputable def surrogateHypergrad (f g : E → F → ℝ) (x : E) (y : F) : E :=
  partialGradX f x y -
    partialHessXY g x y (Ring.inverse (partialHessYY g x y) (partialGradY f x y))

theorem surrogateHypergrad_def (f g : E → F → ℝ) :
    surrogateHypergrad f g = fun x y ↦
      partialGradX f x y -
        partialHessXY g x y (Ring.inverse (partialHessYY g x y) (partialGradY f x y)) := by
  rfl

@[simp, grind =]
theorem surrogateHypergrad_apply (f g : E → F → ℝ) (x : E) (y : F) :
    surrogateHypergrad f g x y =
      partialGradX f x y -
        partialHessXY g x y (Ring.inverse (partialHessYY g x y) (partialGradY f x y)) := by
  rfl

end MixedDerivatives

/-! ### 2. Hilbert-Space Global Minimizer Existence and Quadratic Sharpness -/

section HilbertMinimizer

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- Every Fréchet-differentiable `μ`-strongly convex function (`0 < μ`) on a complete real Hilbert
space `F` admits a unique global minimizer on `Set.univ`. -/
theorem existsUnique_argMin_of_strongConvexOn {φ : F → ℝ} {μ : ℝ}
    (hμ : 0 < μ) (hconv : StrongConvexOn univ μ φ) (hd : Differentiable ℝ φ) :
    ∃! yStar : F, IsMinOn φ univ yStar := by
  have hd0 : HasFDerivAt φ (innerSL ℝ (gradient φ 0)) 0 :=
    hasGradientAt_iff_hasFDerivAt_innerSL.mp hd.differentiableAt.hasGradientAt
  have hlow : ∀ y : F, φ 0 - ‖gradient φ 0‖ ^ 2 / (2 * μ) ≤ φ y := fun y ↦ by
    have hq := hconv.add_inner_add_half_le_of_hasFDerivAt hd0 y
    rw [sub_zero] at hq
    have hcs : -‖gradient φ 0‖ * ‖y‖ ≤ ⟪gradient φ 0, y⟫_ℝ := by
      have := neg_le_of_abs_le (abs_real_inner_le_norm (gradient φ 0) y)
      linarith
    have hsq : 0 ≤ (μ * ‖y‖ - ‖gradient φ 0‖) ^ 2 := sq_nonneg _
    have hdiv : (2 * μ) * (φ 0 - ‖gradient φ 0‖ ^ 2 / (2 * μ)) ≤ (2 * μ) * φ y := by
      have h1 : (2 * μ) * (φ 0 - ‖gradient φ 0‖ ^ 2 / (2 * μ)) =
          2 * μ * φ 0 - ‖gradient φ 0‖ ^ 2 := by field_simp [hμ.ne']
      nlinarith
    exact le_of_mul_le_mul_left hdiv (by positivity)
  have hbdd : BddBelow (range φ) := ⟨φ 0 - ‖gradient φ 0‖ ^ 2 / (2 * μ), by
    rintro _ ⟨y, rfl⟩; exact hlow y⟩
  let v : ℝ := ⨅ y : F, φ y
  have hex : ∀ n : ℕ, ∃ y : F, φ y < v + 1 / ((n : ℝ) + 1) := fun n ↦
    exists_lt_of_ciInf_lt (lt_add_of_pos_right v (by positivity))
  choose seq hseq using hex
  have hmid : ∀ x y : F,
      μ / 8 * ‖x - y‖ ^ 2 ≤ (φ x + φ y) / 2 - φ ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) :=
    fun x y ↦ by
      have hm := hconv.2 (mem_univ x) (mem_univ y)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      simp only [smul_eq_mul] at hm
      linarith
  have hcauchy : CauchySeq seq := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hpos : 0 < μ / 8 * ε ^ 2 := by positivity
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / (μ / 8 * ε ^ 2))
    refine ⟨N, fun n hn m hm ↦ ?_⟩
    have hn_le : 1 / ((n : ℝ) + 1) < μ / 8 * ε ^ 2 := by
      have h1 : 1 / (μ / 8 * ε ^ 2) < (n : ℝ) + 1 := by
        have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
        linarith
      exact (one_div_lt hpos (by positivity)).mp h1
    have hm_le : 1 / ((m : ℝ) + 1) < μ / 8 * ε ^ 2 := by
      have h1 : 1 / (μ / 8 * ε ^ 2) < (m : ℝ) + 1 := by
        have : (N : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
        linarith
      exact (one_div_lt hpos (by positivity)).mp h1
    have hv_mid : v ≤ φ ((1 / 2 : ℝ) • seq n + (1 / 2 : ℝ) • seq m) := ciInf_le hbdd _
    have hsq_lt : ‖seq n - seq m‖ ^ 2 < ε ^ 2 := by
      have hm_ineq := hmid (seq n) (seq m)
      have : μ / 8 * ‖seq n - seq m‖ ^ 2 < μ / 8 * ε ^ 2 := by
        linarith [hseq n, hseq m]
      exact lt_of_mul_lt_mul_left this (by positivity)
    rw [dist_eq_norm]
    nlinarith [norm_nonneg (seq n - seq m)]
  obtain ⟨yStar, hyStar⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hφ_lim : Tendsto (fun n ↦ φ (seq n)) atTop (𝓝 (φ yStar)) :=
    hd.continuous.continuousAt.tendsto.comp hyStar
  have hv_lim : Tendsto (fun n : ℕ ↦ v + 1 / ((n : ℝ) + 1)) atTop (𝓝 v) := by
    simpa only [add_zero] using
      tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hφ_le : φ yStar ≤ v :=
    le_of_tendsto_of_tendsto hφ_lim hv_lim (Eventually.of_forall fun n ↦ (hseq n).le)
  have hmin : IsMinOn φ univ yStar := fun z _ ↦ hφ_le.trans (ciInf_le hbdd z)
  refine ⟨yStar, hmin, fun y' hy' ↦ ?_⟩
  have hm := hmid y' yStar
  have hle1 : φ y' ≤ φ ((1 / 2 : ℝ) • y' + (1 / 2 : ℝ) • yStar) := hy' (mem_univ _)
  have hle2 : φ yStar ≤ φ ((1 / 2 : ℝ) • y' + (1 / 2 : ℝ) • yStar) := hmin (mem_univ _)
  have hsq0 : ‖y' - yStar‖ ^ 2 ≤ 0 := by nlinarith
  have hnorm0 : ‖y' - yStar‖ = 0 :=
    le_antisymm (by nlinarith [norm_nonneg (y' - yStar)]) (norm_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)

end HilbertMinimizer

/-- Exact quadratic sharpness witness on `ℝ`: for `g(x, y) = μ_g (y² / 2)` (`0 < μ_g ≤ L_g`),
`partialHessYY g x y = μ_g • id`, achieving equality in both `norm_ringInverse_partialHessYY_le`
(`‖[∇²_{yy} g(x, y)]⁻¹‖ = μ_g⁻¹`) and `norm_id_sub_inv_smul_partialHessYY_le`
(`‖I - L_g⁻¹ ∇²_{yy} g(x, y)‖ = 1 - μ_g / L_g`). -/
theorem quadratic_partialHessYY_sharpness_real {μ_g L_g : ℝ} (hμ : 0 < μ_g) (hμL : μ_g ≤ L_g)
    (x y : ℝ) :
    let g : ℝ → ℝ → ℝ := fun _ y' ↦ μ_g * (y' ^ 2 / 2)
    partialHessYY g x y = μ_g • ContinuousLinearMap.id ℝ ℝ ∧
    ‖Ring.inverse (partialHessYY g x y)‖ = μ_g⁻¹ ∧
    ‖ContinuousLinearMap.id ℝ ℝ - L_g⁻¹ • partialHessYY g x y‖ = 1 - μ_g / L_g := by
  intro g
  have hL_pos : 0 < L_g := hμ.trans_le hμL
  have hgrad : gradient (g x) = fun z : ℝ ↦ μ_g * z := by
    ext z
    have hd : HasDerivAt (fun y' : ℝ ↦ μ_g * (y' ^ 2 / 2)) (μ_g * z) z := by
      have h1 : HasDerivAt (fun y' : ℝ ↦ y' ^ 2 / 2) z z := by
        simpa using (((hasDerivAt_pow 2 z).div_const 2).congr_deriv (by ring))
      exact h1.const_mul μ_g
    exact hd.hasGradientAt'.gradient
  have hhess : partialHessYY g x y = μ_g • ContinuousLinearMap.id ℝ ℝ := by
    rw [partialHessYY_apply, hgrad]
    have hd : HasDerivAt (fun z : ℝ ↦ μ_g * z) μ_g y := by
      simpa only [mul_one] using (hasDerivAt_id' y).const_mul μ_g
    rw [hd.hasFDerivAt.fderiv]
    ext
    simp
  have hinv_eq : Ring.inverse (μ_g • ContinuousLinearMap.id ℝ ℝ) =
      μ_g⁻¹ • ContinuousLinearMap.id ℝ ℝ := by
    let u : (ℝ →L[ℝ] ℝ)ˣ :=
      ⟨μ_g • ContinuousLinearMap.id ℝ ℝ, μ_g⁻¹ • ContinuousLinearMap.id ℝ ℝ,
        by ext; simp [inv_mul_cancel₀ hμ.ne'],
        by ext; simp [mul_inv_cancel₀ hμ.ne']⟩
    exact Ring.inverse_unit u
  refine ⟨hhess, ?_, ?_⟩
  · rw [hhess, hinv_eq, norm_smul, ContinuousLinearMap.norm_id, mul_one,
      Real.norm_of_nonneg (inv_nonneg.mpr hμ.le)]
  · have hsub : ContinuousLinearMap.id ℝ ℝ - L_g⁻¹ • (μ_g • ContinuousLinearMap.id ℝ ℝ) =
        (1 - μ_g / L_g) • ContinuousLinearMap.id ℝ ℝ := by
      ext
      simp only [sub_apply, ContinuousLinearMap.id_apply, smul_apply, smul_eq_mul]
      ring
    rw [hhess, hsub, norm_smul, ContinuousLinearMap.norm_id, mul_one,
      Real.norm_of_nonneg (sub_nonneg.mpr ((div_le_one hL_pos).mpr hμL))]

end Optimization.Bilevel
