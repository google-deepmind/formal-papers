module

public import PaperLib.Analysis.PDE.PolyatomicFokkerPlanck.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.Analysis.Calculus.Gradient

/-!
# Polyatomic Linear Fokker–Planck Operators and Moment Identities

Coordinate partial derivatives on `KineticTheory.PhaseSpace d l = ℝ^d × ℝ^l`, linear polyatomic
Fokker–Planck operators in divergence and advection–diffusion form, equivalence around polyatomic
Maxwellian weights, integration-by-parts identities, regularity predicates, and exact mass,
momentum, translational-energy, and internal-energy moment identities.

## Main declarations

* `KineticTheory.coordDerivVel`, `KineticTheory.coordDerivEta`: coordinate partial derivatives.
* `KineticTheory.fpVelDivOp`, `KineticTheory.fpEtaDivOp`, `KineticTheory.fpVelOp`,
  `KineticTheory.fpEtaOp`: Fokker–Planck operators and Maxwellian equivalence theorems.
* `KineticTheory.IsVelFPRegular`, `KineticTheory.IsEtaFPRegular`: moment regularity predicates
  and closure under addition, scalar multiplication, and polyatomic Maxwellians.
* `KineticTheory.integral_fpVelOp_eq_zero`, `KineticTheory.integral_fpEtaOp_eq_zero`,
  `KineticTheory.integral_vel_smul_fpVelOp`, `KineticTheory.integral_eta_smul_fpEtaOp`,
  `KineticTheory.integral_vel_norm_sq_mul_fpVelOp`,
  `KineticTheory.integral_eta_norm_sq_mul_fpEtaOp`: mass, momentum, and energy moment identities.

## References

* Marlies Pirner, *A consistent non-linear Fokker-Planck model for a gas mixture of polyatomic
  molecules*, arXiv:2501.04029 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

namespace KineticTheory

open MeasureTheory Real
open scoped ContDiff RealInnerProductSpace Topology

private lemma integral_finset_sum_aux {α ι E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ ∧
      ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha_int := hf a (Finset.mem_insert_self a s)
    have hs_ih := ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    have hfun : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x :=
      funext fun x ↦ Finset.sum_insert ha
    refine ⟨hfun ▸ ha_int.add hs_ih.1, ?_⟩
    rw [hfun, integral_add ha_int hs_ih.1, hs_ih.2, Finset.sum_insert ha]

private lemma hasFDerivAt_norm_sq {k : ℕ} (x : EuclideanSpace ℝ (Fin k)) :
    HasFDerivAt (fun v : EuclideanSpace ℝ (Fin k) ↦ ‖v‖ ^ 2) ((2 : ℝ) • innerSL ℝ x) x := by
  have hg := TauCeti.hasGradientAt_norm_sq_sub 0 x
  rw [hasGradientAt_iff_hasFDerivAt] at hg
  convert hg using 1 <;> ext w <;> simp

/-! ### 1. Coordinate partial derivatives on `PhaseSpace d l` -/

section CoordDerivs

/-- Coordinate partial derivative along the `i`-th translational velocity direction `v_i`. -/
def coordDerivVel {d l : ℕ} (f : PhaseSpace d l → ℝ) (i : Fin d) (z : PhaseSpace d l) : ℝ :=
  fderiv ℝ (fun v ↦ f (v, z.2)) z.1 (EuclideanSpace.single i 1)

/-- Defining formula for `coordDerivVel`. -/
theorem coordDerivVel_def {d l : ℕ} (f : PhaseSpace d l → ℝ) (i : Fin d) (z : PhaseSpace d l) :
    coordDerivVel f i z = fderiv ℝ (fun v ↦ f (v, z.2)) z.1 (EuclideanSpace.single i 1) := rfl

/-- Coordinate partial derivative along the `j`-th internal variable `η_j`. -/
def coordDerivEta {d l : ℕ} (f : PhaseSpace d l → ℝ) (j : Fin l) (z : PhaseSpace d l) : ℝ :=
  fderiv ℝ (fun η ↦ f (z.1, η)) z.2 (EuclideanSpace.single j 1)

/-- Defining formula for `coordDerivEta`. -/
theorem coordDerivEta_def {d l : ℕ} (f : PhaseSpace d l → ℝ) (j : Fin l) (z : PhaseSpace d l) :
    coordDerivEta f j z = fderiv ℝ (fun η ↦ f (z.1, η)) z.2 (EuclideanSpace.single j 1) := rfl

/-- Velocity partial derivative of a constant function vanishes. -/
@[simp]
theorem coordDerivVel_const {d l : ℕ} (c : ℝ) (i : Fin d) (z : PhaseSpace d l) :
    coordDerivVel (fun _ ↦ c) i z = 0 := by simp [coordDerivVel_def]

/-- Internal-energy partial derivative of a constant function vanishes. -/
@[simp]
theorem coordDerivEta_const {d l : ℕ} (c : ℝ) (j : Fin l) (z : PhaseSpace d l) :
    coordDerivEta (fun _ ↦ c) j z = 0 := by simp [coordDerivEta_def]

/-- Velocity partial derivative of a function depending only on `η` vanishes. -/
theorem coordDerivVel_snd {d l : ℕ} (g : EuclideanSpace ℝ (Fin l) → ℝ) (i : Fin d)
    (z : PhaseSpace d l) : coordDerivVel (fun w : PhaseSpace d l ↦ g w.2) i z = 0 := by
  simp [coordDerivVel_def]

/-- Internal-energy partial derivative of a function depending only on `v` vanishes. -/
theorem coordDerivEta_fst {d l : ℕ} (g : EuclideanSpace ℝ (Fin d) → ℝ) (j : Fin l)
    (z : PhaseSpace d l) : coordDerivEta (fun w : PhaseSpace d l ↦ g w.1) j z = 0 := by
  simp [coordDerivEta_def]

/-- Velocity partial derivative of the coordinate projection `w ↦ w.1 k`. -/
theorem coordDerivVel_coord {d l : ℕ} (k i : Fin d) (z : PhaseSpace d l) :
    coordDerivVel (fun w : PhaseSpace d l ↦ w.1 k) i z = if i = k then 1 else 0 := by
  rw [coordDerivVel_def, show (fun v : EuclideanSpace ℝ (Fin d) ↦ (v, z.2).1 k) =
      EuclideanSpace.proj (𝕜 := ℝ) k from rfl, (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.fderiv]
  by_cases hik : i = k <;> simp [PiLp.proj_apply, hik]

/-- Velocity partial derivative of the shifted coordinate `w ↦ w.1 k - u k`. -/
theorem coordDerivVel_coord_sub {d l : ℕ} (u : EuclideanSpace ℝ (Fin d)) (k i : Fin d)
    (z : PhaseSpace d l) :
    coordDerivVel (fun w : PhaseSpace d l ↦ w.1 k - u k) i z = if i = k then 1 else 0 := by
  have h := ((EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt (x := z.1)).sub_const (u k)
  rw [coordDerivVel_def, show (fun v : EuclideanSpace ℝ (Fin d) ↦ (v, z.2).1 k - u k) =
      (fun x ↦ EuclideanSpace.proj (𝕜 := ℝ) k x - u k) from rfl, h.fderiv]
  by_cases hik : i = k <;> simp [PiLp.proj_apply, hik]

/-- Internal-energy partial derivative of the coordinate projection `w ↦ w.2 k`. -/
theorem coordDerivEta_coord {d l : ℕ} (k j : Fin l) (z : PhaseSpace d l) :
    coordDerivEta (fun w : PhaseSpace d l ↦ w.2 k) j z = if j = k then 1 else 0 := by
  rw [coordDerivEta_def, show (fun η : EuclideanSpace ℝ (Fin l) ↦ (z.1, η).2 k) =
      EuclideanSpace.proj (𝕜 := ℝ) k from rfl, (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.fderiv]
  by_cases hjk : j = k <;> simp [PiLp.proj_apply, hjk]

/-- Velocity partial derivative of `‖v‖²`. -/
theorem coordDerivVel_norm_sq {d l : ℕ} (i : Fin d) (z : PhaseSpace d l) :
    coordDerivVel (fun w : PhaseSpace d l ↦ ‖w.1‖ ^ 2) i z = 2 * z.1 i := by
  rw [coordDerivVel_def, (hasFDerivAt_norm_sq z.1).fderiv]
  simp [EuclideanSpace.inner_single_right]

/-- Internal-energy partial derivative of `‖η‖²`. -/
theorem coordDerivEta_norm_sq {d l : ℕ} (j : Fin l) (z : PhaseSpace d l) :
    coordDerivEta (fun w : PhaseSpace d l ↦ ‖w.2‖ ^ 2) j z = 2 * z.2 j := by
  rw [coordDerivEta_def, (hasFDerivAt_norm_sq z.2).fderiv]
  simp [EuclideanSpace.inner_single_right]

/-- Sum rule for velocity partial derivatives. -/
theorem coordDerivVel_add {d l : ℕ} {f g : PhaseSpace d l → ℝ} (i : Fin d) (z : PhaseSpace d l)
    (hf : DifferentiableAt ℝ (fun v ↦ f (v, z.2)) z.1)
    (hg : DifferentiableAt ℝ (fun v ↦ g (v, z.2)) z.1) :
    coordDerivVel (fun w ↦ f w + g w) i z = coordDerivVel f i z + coordDerivVel g i z := by
  simp only [coordDerivVel_def, (hf.hasFDerivAt.fun_add hg.hasFDerivAt).fderiv, add_apply]

/-- Sum rule for internal-energy partial derivatives. -/
theorem coordDerivEta_add {d l : ℕ} {f g : PhaseSpace d l → ℝ} (j : Fin l) (z : PhaseSpace d l)
    (hf : DifferentiableAt ℝ (fun η ↦ f (z.1, η)) z.2)
    (hg : DifferentiableAt ℝ (fun η ↦ g (z.1, η)) z.2) :
    coordDerivEta (fun w ↦ f w + g w) j z = coordDerivEta f j z + coordDerivEta g j z := by
  simp only [coordDerivEta_def, (hf.hasFDerivAt.fun_add hg.hasFDerivAt).fderiv, add_apply]

/-- Difference rule for velocity partial derivatives. -/
theorem coordDerivVel_sub {d l : ℕ} {f g : PhaseSpace d l → ℝ} (i : Fin d) (z : PhaseSpace d l)
    (hf : DifferentiableAt ℝ (fun v ↦ f (v, z.2)) z.1)
    (hg : DifferentiableAt ℝ (fun v ↦ g (v, z.2)) z.1) :
    coordDerivVel (fun w ↦ f w - g w) i z = coordDerivVel f i z - coordDerivVel g i z := by
  simp only [coordDerivVel_def, (hf.hasFDerivAt.fun_sub hg.hasFDerivAt).fderiv, sub_apply]

/-- Difference rule for internal-energy partial derivatives. -/
theorem coordDerivEta_sub {d l : ℕ} {f g : PhaseSpace d l → ℝ} (j : Fin l) (z : PhaseSpace d l)
    (hf : DifferentiableAt ℝ (fun η ↦ f (z.1, η)) z.2)
    (hg : DifferentiableAt ℝ (fun η ↦ g (z.1, η)) z.2) :
    coordDerivEta (fun w ↦ f w - g w) j z = coordDerivEta f j z - coordDerivEta g j z := by
  simp only [coordDerivEta_def, (hf.hasFDerivAt.fun_sub hg.hasFDerivAt).fderiv, sub_apply]

/-- Negation rule for velocity partial derivatives. -/
theorem coordDerivVel_neg {d l : ℕ} (f : PhaseSpace d l → ℝ) (i : Fin d) (z : PhaseSpace d l) :
    coordDerivVel (fun w ↦ -f w) i z = -coordDerivVel f i z := by
  simp only [coordDerivVel_def]
  rw [show (fun v ↦ -f (v, z.2)) = -fun v ↦ f (v, z.2) from rfl, fderiv_neg]; rfl

/-- Negation rule for internal-energy partial derivatives. -/
theorem coordDerivEta_neg {d l : ℕ} (f : PhaseSpace d l → ℝ) (j : Fin l) (z : PhaseSpace d l) :
    coordDerivEta (fun w ↦ -f w) j z = -coordDerivEta f j z := by
  simp only [coordDerivEta_def]
  rw [show (fun η ↦ -f (z.1, η)) = -fun η ↦ f (z.1, η) from rfl, fderiv_neg]; rfl

/-- Constant-multiple rule for velocity partial derivatives. -/
theorem coordDerivVel_const_mul {d l : ℕ} (c : ℝ) (f : PhaseSpace d l → ℝ) (i : Fin d)
    (z : PhaseSpace d l) : coordDerivVel (fun w ↦ c * f w) i z = c * coordDerivVel f i z := by
  simp only [coordDerivVel_def]
  rw [show (fun v ↦ c * f (v, z.2)) = c • fun v ↦ f (v, z.2) from rfl,
    fderiv_const_smul_field]; rfl

/-- Constant-multiple rule for internal-energy partial derivatives. -/
theorem coordDerivEta_const_mul {d l : ℕ} (c : ℝ) (f : PhaseSpace d l → ℝ) (j : Fin l)
    (z : PhaseSpace d l) : coordDerivEta (fun w ↦ c * f w) j z = c * coordDerivEta f j z := by
  simp only [coordDerivEta_def]
  rw [show (fun η ↦ c * f (z.1, η)) = c • fun η ↦ f (z.1, η) from rfl,
    fderiv_const_smul_field]; rfl

/-- Product rule for velocity partial derivatives. -/
theorem coordDerivVel_mul {d l : ℕ} {f g : PhaseSpace d l → ℝ} (i : Fin d) (z : PhaseSpace d l)
    (hf : DifferentiableAt ℝ (fun v ↦ f (v, z.2)) z.1)
    (hg : DifferentiableAt ℝ (fun v ↦ g (v, z.2)) z.1) :
    coordDerivVel (fun w ↦ f w * g w) i z =
      coordDerivVel f i z * g z + f z * coordDerivVel g i z := by
  simp only [coordDerivVel_def, (hf.hasFDerivAt.fun_mul hg.hasFDerivAt).fderiv,
    add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]; ring

/-- Product rule for internal-energy partial derivatives. -/
theorem coordDerivEta_mul {d l : ℕ} {f g : PhaseSpace d l → ℝ} (j : Fin l) (z : PhaseSpace d l)
    (hf : DifferentiableAt ℝ (fun η ↦ f (z.1, η)) z.2)
    (hg : DifferentiableAt ℝ (fun η ↦ g (z.1, η)) z.2) :
    coordDerivEta (fun w ↦ f w * g w) j z =
      coordDerivEta f j z * g z + f z * coordDerivEta g j z := by
  simp only [coordDerivEta_def, (hf.hasFDerivAt.fun_mul hg.hasFDerivAt).fderiv,
    add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]; ring

/-- Quotient rule for velocity partial derivatives. -/
theorem coordDerivVel_div {d l : ℕ} {f g : PhaseSpace d l → ℝ} (i : Fin d) (z : PhaseSpace d l)
    (hf : DifferentiableAt ℝ (fun v ↦ f (v, z.2)) z.1)
    (hg : DifferentiableAt ℝ (fun v ↦ g (v, z.2)) z.1) (hg0 : g z ≠ 0) :
    coordDerivVel (fun w ↦ f w / g w) i z =
      (coordDerivVel f i z * g z - f z * coordDerivVel g i z) / g z ^ 2 := by
  have hinv : coordDerivVel (fun w ↦ (g w)⁻¹) i z = -coordDerivVel g i z / g z ^ 2 := by
    rw [coordDerivVel_def, show (fun v ↦ (g (v, z.2))⁻¹) = Inv.inv ∘ fun v ↦ g (v, z.2) from rfl,
      ((hasFDerivAt_inv' (𝕜 := ℝ) hg0).comp z.1 hg.hasFDerivAt).fderiv]
    simp only [ContinuousLinearMap.comp_apply, neg_apply,
      ContinuousLinearMap.mulLeftRight_apply, coordDerivVel_def]; ring
  rw [show (fun w ↦ f w / g w) = fun w ↦ f w * (g w)⁻¹ from funext fun _ ↦ div_eq_mul_inv _ _,
    coordDerivVel_mul i z hf (hg.inv hg0), hinv]; field_simp [hg0]; ring

/-- Quotient rule for internal-energy partial derivatives. -/
theorem coordDerivEta_div {d l : ℕ} {f g : PhaseSpace d l → ℝ} (j : Fin l) (z : PhaseSpace d l)
    (hf : DifferentiableAt ℝ (fun η ↦ f (z.1, η)) z.2)
    (hg : DifferentiableAt ℝ (fun η ↦ g (z.1, η)) z.2) (hg0 : g z ≠ 0) :
    coordDerivEta (fun w ↦ f w / g w) j z =
      (coordDerivEta f j z * g z - f z * coordDerivEta g j z) / g z ^ 2 := by
  have hinv : coordDerivEta (fun w ↦ (g w)⁻¹) j z = -coordDerivEta g j z / g z ^ 2 := by
    rw [coordDerivEta_def, show (fun η ↦ (g (z.1, η))⁻¹) = Inv.inv ∘ fun η ↦ g (z.1, η) from rfl,
      ((hasFDerivAt_inv' (𝕜 := ℝ) hg0).comp z.2 hg.hasFDerivAt).fderiv]
    simp only [ContinuousLinearMap.comp_apply, neg_apply,
      ContinuousLinearMap.mulLeftRight_apply, coordDerivEta_def]; ring
  rw [show (fun w ↦ f w / g w) = fun w ↦ f w * (g w)⁻¹ from funext fun _ ↦ div_eq_mul_inv _ _,
    coordDerivEta_mul j z hf (hg.inv hg0), hinv]; field_simp [hg0]; ring

/-- Logarithmic velocity partial derivative rule. -/
theorem coordDerivVel_log {d l : ℕ} {f : PhaseSpace d l → ℝ} (i : Fin d) (z : PhaseSpace d l)
    (hf : DifferentiableAt ℝ (fun v ↦ f (v, z.2)) z.1) (hf0 : f z ≠ 0) :
    coordDerivVel (fun w ↦ Real.log (f w)) i z = coordDerivVel f i z / f z := by
  simp only [coordDerivVel_def, (hf.hasFDerivAt.log hf0).fderiv,
    FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, inv_mul_eq_div]

/-- Logarithmic internal-energy partial derivative rule. -/
theorem coordDerivEta_log {d l : ℕ} {f : PhaseSpace d l → ℝ} (j : Fin l) (z : PhaseSpace d l)
    (hf : DifferentiableAt ℝ (fun η ↦ f (z.1, η)) z.2) (hf0 : f z ≠ 0) :
    coordDerivEta (fun w ↦ Real.log (f w)) j z = coordDerivEta f j z / f z := by
  simp only [coordDerivEta_def, (hf.hasFDerivAt.log hf0).fderiv,
    FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, inv_mul_eq_div]

/-- Velocity coordinate derivative of `maxwellian`. -/
theorem coordDerivVel_maxwellian {d l : ℕ} {n m : ℝ} (hm : 0 < m)
    (u : EuclideanSpace ℝ (Fin d)) {Λ : ℝ} (hΛ : 0 < Λ) (Θ : ℝ) (i : Fin d)
    (z : PhaseSpace d l) :
    coordDerivVel (maxwellian d l n m u Λ Θ) i z =
      -(m * (z.1 i - u i) / Λ) * maxwellian d l n m u Λ Θ z := by
  have hfun : (fun v ↦ maxwellian d l n m u Λ Θ (v, z.2)) =
      (n * etaGaussian l m Θ z.2) • shiftedGaussian d u (Λ / m) :=
    funext fun v ↦ by simp only [Pi.smul_apply, smul_eq_mul, maxwellian_apply]; ring
  rw [coordDerivVel_def, hfun, fderiv_const_smul_field]
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  rw [fderiv_shiftedGaussian_single (div_pos hΛ hm) z.1 i, maxwellian_apply]
  field_simp [hm.ne', hΛ.ne']

/-- Internal-energy coordinate derivative of `maxwellian`. -/
theorem coordDerivEta_maxwellian {d l : ℕ} {n m : ℝ} (hm : 0 < m)
    (u : EuclideanSpace ℝ (Fin d)) (Λ : ℝ) {Θ : ℝ} (hΘ : l = 0 ∨ 0 < Θ) (j : Fin l)
    (z : PhaseSpace d l) :
    coordDerivEta (maxwellian d l n m u Λ Θ) j z =
      -(m * z.2 j / Θ) * maxwellian d l n m u Λ Θ z := by
  rcases eq_or_ne l 0 with rfl | hl
  · exact Fin.elim0 j
  · have hΘpos : 0 < Θ := hΘ.resolve_left hl
    have hfun : (fun η ↦ maxwellian d l n m u Λ Θ (z.1, η)) =
        (n * shiftedGaussian d u (Λ / m) z.1) • shiftedGaussian l 0 (Θ / m) :=
      funext fun η ↦ maxwellian_of_ne_zero hl n m u Λ Θ (z.1, η)
    rw [coordDerivEta_def, hfun, fderiv_const_smul_field]
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    rw [fderiv_shiftedGaussian_single (div_pos hΘpos hm) z.2 j, maxwellian_of_ne_zero hl]
    simp only [PiLp.zero_apply, sub_zero]; field_simp [hm.ne', hΘpos.ne']

/-- Second velocity coordinate derivative of `maxwellian`. -/
theorem coordDerivVel_maxwellian_second {d l : ℕ} {n m : ℝ} (hm : 0 < m)
    (u : EuclideanSpace ℝ (Fin d)) {Λ : ℝ} (hΛ : 0 < Λ) (Θ : ℝ) (i : Fin d)
    (z : PhaseSpace d l) :
    coordDerivVel (coordDerivVel (maxwellian d l n m u Λ Θ) i) i z =
      ((m * (z.1 i - u i) / Λ) ^ 2 - m / Λ) * maxwellian d l n m u Λ Θ z := by
  have hfun : (fun v ↦ coordDerivVel (maxwellian d l n m u Λ Θ) i (v, z.2)) =
      (n * etaGaussian l m Θ z.2) • fun v ↦
        fderiv ℝ (shiftedGaussian d u (Λ / m)) v (EuclideanSpace.single i 1) := by
    funext v; simp only [Pi.smul_apply, smul_eq_mul]
    rw [coordDerivVel_maxwellian hm u hΛ Θ i (v, z.2),
      fderiv_shiftedGaussian_single (div_pos hΛ hm) v i, maxwellian_apply]
    field_simp [hm.ne', hΛ.ne']
  rw [coordDerivVel_def, hfun, fderiv_const_smul_field]
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  rw [fderiv_fderiv_shiftedGaussian_single (div_pos hΛ hm) z.1 i, maxwellian_apply]
  field_simp [hm.ne', hΛ.ne']

/-- Second internal-energy coordinate derivative of `maxwellian`. -/
theorem coordDerivEta_maxwellian_second {d l : ℕ} {n m : ℝ} (hm : 0 < m)
    (u : EuclideanSpace ℝ (Fin d)) (Λ : ℝ) {Θ : ℝ} (hΘ : l = 0 ∨ 0 < Θ) (j : Fin l)
    (z : PhaseSpace d l) :
    coordDerivEta (coordDerivEta (maxwellian d l n m u Λ Θ) j) j z =
      ((m * z.2 j / Θ) ^ 2 - m / Θ) * maxwellian d l n m u Λ Θ z := by
  rcases eq_or_ne l 0 with rfl | hl
  · exact Fin.elim0 j
  · have hΘpos : 0 < Θ := hΘ.resolve_left hl
    have hfun : (fun η ↦ coordDerivEta (maxwellian d l n m u Λ Θ) j (z.1, η)) =
        (n * shiftedGaussian d u (Λ / m) z.1) • fun η ↦
          fderiv ℝ (shiftedGaussian l 0 (Θ / m)) η (EuclideanSpace.single j 1) := by
      funext η; simp only [Pi.smul_apply, smul_eq_mul]
      rw [coordDerivEta_maxwellian hm u Λ hΘ j (z.1, η),
        fderiv_shiftedGaussian_single (div_pos hΘpos hm) η j, maxwellian_of_ne_zero hl]
      simp only [PiLp.zero_apply, sub_zero]; field_simp [hm.ne', hΘpos.ne']
    rw [coordDerivEta_def, hfun, fderiv_const_smul_field]
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    rw [fderiv_fderiv_shiftedGaussian_single (div_pos hΘpos hm) z.2 j, maxwellian_of_ne_zero hl]
    simp only [PiLp.zero_apply, sub_zero]; field_simp [hm.ne', hΘpos.ne']

private lemma coordDerivVel_eq_fderiv {d l : ℕ} {f : PhaseSpace d l → ℝ} (hf : ContDiff ℝ 1 f)
    (i : Fin d) : coordDerivVel f i = fun z ↦ fderiv ℝ f z (EuclideanSpace.single i 1, 0) := by
  funext z
  have h := (hf.differentiable (by decide) z).hasFDerivAt.comp z.1
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) z.1 z.2)
  rw [coordDerivVel_def, show (fun v ↦ f (v, z.2)) = f ∘ fun v ↦ (v, z.2) from rfl, h.fderiv]; rfl

private lemma coordDerivEta_eq_fderiv {d l : ℕ} {f : PhaseSpace d l → ℝ} (hf : ContDiff ℝ 1 f)
    (j : Fin l) : coordDerivEta f j = fun z ↦ fderiv ℝ f z (0, EuclideanSpace.single j 1) := by
  funext z
  have h := (hf.differentiable (by decide) z).hasFDerivAt.comp z.2
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) z.1 z.2)
  rw [coordDerivEta_def, show (fun η ↦ f (z.1, η)) = f ∘ fun η ↦ (z.1, η) from rfl, h.fderiv]; rfl

/-- Smoothness reduction for `coordDerivVel f i`: `C^(k+1)` implies `C^k`. -/
theorem contDiff_coordDerivVel {d l : ℕ} {k : ℕ} {f : PhaseSpace d l → ℝ}
    (hf : ContDiff ℝ (k + 1) f) (i : Fin d) : ContDiff ℝ k (coordDerivVel f i) := by
  rw [coordDerivVel_eq_fderiv (hf.of_le (by exact_mod_cast Nat.le_add_left 1 k))]
  exact (hf.fderiv_right (by simp)).clm_apply contDiff_const

/-- Smoothness reduction for `coordDerivEta f j`: `C^(k+1)` implies `C^k`. -/
theorem contDiff_coordDerivEta {d l : ℕ} {k : ℕ} {f : PhaseSpace d l → ℝ}
    (hf : ContDiff ℝ (k + 1) f) (j : Fin l) : ContDiff ℝ k (coordDerivEta f j) := by
  rw [coordDerivEta_eq_fderiv (hf.of_le (by exact_mod_cast Nat.le_add_left 1 k))]
  exact (hf.fderiv_right (by simp)).clm_apply contDiff_const

/-- Continuity of `coordDerivVel f i` for `C¹` functions on `PhaseSpace d l`. -/
theorem continuous_coordDerivVel {d l : ℕ} {f : PhaseSpace d l → ℝ} (hf : ContDiff ℝ 1 f)
    (i : Fin d) : Continuous (coordDerivVel f i) :=
  (contDiff_coordDerivVel (k := 0) (by simpa using hf) i).continuous

/-- Continuity of `coordDerivEta f j` for `C¹` functions on `PhaseSpace d l`. -/
theorem continuous_coordDerivEta {d l : ℕ} {f : PhaseSpace d l → ℝ} (hf : ContDiff ℝ 1 f)
    (j : Fin l) : Continuous (coordDerivEta f j) :=
  (contDiff_coordDerivEta (k := 0) (by simpa using hf) j).continuous

end CoordDerivs

/-! ### 2. Polyatomic linear Fokker–Planck operators -/

section Operators

/-- Polyatomic velocity Fokker–Planck operator in divergence form relative to weight `M`. -/
def fpVelDivOp {d l : ℕ} (σ : ℝ) (M f : PhaseSpace d l → ℝ) (z : PhaseSpace d l) : ℝ :=
  σ * ∑ i : Fin d, coordDerivVel (fun w ↦ M w * coordDerivVel (fun y ↦ f y / M y) i w) i z

/-- Defining formula for `fpVelDivOp`. -/
theorem fpVelDivOp_def {d l : ℕ} (σ : ℝ) (M f : PhaseSpace d l → ℝ) (z : PhaseSpace d l) :
    fpVelDivOp σ M f z =
      σ * ∑ i : Fin d, coordDerivVel (fun w ↦ M w * coordDerivVel (fun y ↦ f y / M y) i w) i z :=
  rfl

/-- Polyatomic internal-energy Fokker–Planck operator in divergence form relative to `M`. -/
def fpEtaDivOp {d l : ℕ} (σ : ℝ) (M f : PhaseSpace d l → ℝ) (z : PhaseSpace d l) : ℝ :=
  σ * ∑ j : Fin l, coordDerivEta (fun w ↦ M w * coordDerivEta (fun y ↦ f y / M y) j w) j z

/-- Defining formula for `fpEtaDivOp`. -/
theorem fpEtaDivOp_def {d l : ℕ} (σ : ℝ) (M f : PhaseSpace d l → ℝ) (z : PhaseSpace d l) :
    fpEtaDivOp σ M f z =
      σ * ∑ j : Fin l, coordDerivEta (fun w ↦ M w * coordDerivEta (fun y ↦ f y / M y) j w) j z :=
  rfl

/-- Polyatomic velocity Fokker–Planck operator in advection–diffusion form. -/
def fpVelOp {d l : ℕ} (u : EuclideanSpace ℝ (Fin d)) (σ : ℝ) (f : PhaseSpace d l → ℝ)
    (z : PhaseSpace d l) : ℝ :=
  ∑ i : Fin d, coordDerivVel (fun w ↦ (w.1 i - u i) * f w + σ * coordDerivVel f i w) i z

/-- Defining formula for `fpVelOp`. -/
theorem fpVelOp_def {d l : ℕ} (u : EuclideanSpace ℝ (Fin d)) (σ : ℝ) (f : PhaseSpace d l → ℝ)
    (z : PhaseSpace d l) :
    fpVelOp u σ f z =
      ∑ i : Fin d, coordDerivVel (fun w ↦ (w.1 i - u i) * f w + σ * coordDerivVel f i w) i z :=
  rfl

/-- Polyatomic internal-energy Fokker–Planck operator in advection–diffusion form. -/
def fpEtaOp {d l : ℕ} (σ : ℝ) (f : PhaseSpace d l → ℝ) (z : PhaseSpace d l) : ℝ :=
  ∑ j : Fin l, coordDerivEta (fun w ↦ w.2 j * f w + σ * coordDerivEta f j w) j z

/-- Defining formula for `fpEtaOp`. -/
theorem fpEtaOp_def {d l : ℕ} (σ : ℝ) (f : PhaseSpace d l → ℝ) (z : PhaseSpace d l) :
    fpEtaOp σ f z =
      ∑ j : Fin l, coordDerivEta (fun w ↦ w.2 j * f w + σ * coordDerivEta f j w) j z :=
  rfl

/-- Zero-translational-dimension vanishing of `fpVelDivOp`. -/
@[simp]
theorem fpVelDivOp_zero_dim {l : ℕ} (σ : ℝ) (M f : PhaseSpace 0 l → ℝ)
    (z : PhaseSpace 0 l) : fpVelDivOp σ M f z = 0 := by
  simp [fpVelDivOp_def]

/-- Zero-internal-dimension (monoatomic) vanishing of `fpEtaDivOp`. -/
@[simp]
theorem fpEtaDivOp_zero_dim {d : ℕ} (σ : ℝ) (M f : PhaseSpace d 0 → ℝ)
    (z : PhaseSpace d 0) : fpEtaDivOp σ M f z = 0 := by
  simp [fpEtaDivOp_def]

/-- Zero-translational-dimension vanishing of `fpVelOp`. -/
@[simp]
theorem fpVelOp_zero_dim {l : ℕ} (u : EuclideanSpace ℝ (Fin 0)) (σ : ℝ)
    (f : PhaseSpace 0 l → ℝ) (z : PhaseSpace 0 l) : fpVelOp u σ f z = 0 := by
  simp [fpVelOp_def]

/-- Zero-internal-dimension (monoatomic) vanishing of `fpEtaOp`. -/
@[simp]
theorem fpEtaOp_zero_dim {d : ℕ} (σ : ℝ) (f : PhaseSpace d 0 → ℝ)
    (z : PhaseSpace d 0) : fpEtaOp σ f z = 0 := by
  simp [fpEtaOp_def]

private lemma maxwellian_ne_zero {d l : ℕ} {n m : ℝ} (hn : n ≠ 0) (hm : 0 < m)
    (u : EuclideanSpace ℝ (Fin d)) {Λ Θ : ℝ} (hΛ : 0 < Λ) (hΘ : l = 0 ∨ 0 < Θ)
    (z : PhaseSpace d l) :
    maxwellian d l n m u Λ Θ z ≠ 0 := by
  rw [maxwellian_apply, etaGaussian_def]
  have hη : 0 < shiftedGaussian l 0 (if l = 0 then 1 else Θ / m) z.2 := by
    by_cases hl : l = 0
    · simp [hl, shiftedGaussian_pos one_pos]
    · simp [hl, shiftedGaussian_pos (div_pos (hΘ.resolve_left hl) hm)]
  exact mul_ne_zero (mul_ne_zero hn (shiftedGaussian_pos (div_pos hΛ hm) z.1).ne') hη.ne'

/-- Equivalence of the divergence-form and advection–diffusion velocity Fokker–Planck operators
around a nondegenerate polyatomic Maxwellian. -/
theorem fpVelDivOp_maxwellian {d l : ℕ} {n m : ℝ} (hn : n ≠ 0) (hm : 0 < m)
    (u : EuclideanSpace ℝ (Fin d)) {Λ Θ : ℝ} (hΛ : 0 < Λ) (hΘ : l = 0 ∨ 0 < Θ)
    {f : PhaseSpace d l → ℝ} {z : PhaseSpace d l}
    (hf : ContDiffAt ℝ 2 (fun v ↦ f (v, z.2)) z.1) :
    fpVelDivOp (Λ / m) (maxwellian d l n m u Λ Θ) f z = fpVelOp u (Λ / m) f z := by
  rw [fpVelDivOp_def, fpVelOp_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hM_cd : ContDiff ℝ 2 (fun v ↦ maxwellian d l n m u Λ Θ (v, z.2)) :=
    (contDiff_maxwellian d l n m u Λ Θ).comp (contDiff_id.prodMk contDiff_const)
  have hev : ∀ᶠ v in 𝓝 z.1, DifferentiableAt ℝ (fun v' ↦ f (v', z.2)) v :=
    (hf.eventually (by decide)).mono fun _ hv ↦ hv.differentiableAt (by decide)
  have hfg : (fun v ↦ maxwellian d l n m u Λ Θ (v, z.2) *
      coordDerivVel (fun y ↦ f y / maxwellian d l n m u Λ Θ y) i (v, z.2)) =ᶠ[𝓝 z.1]
      (Λ / m)⁻¹ • fun v ↦ (v i - u i) * f (v, z.2) + (Λ / m) * coordDerivVel f i (v, z.2) := by
    refine hev.mono fun v hv ↦ ?_
    have hM0 := maxwellian_ne_zero hn hm u hΛ hΘ (v, z.2)
    dsimp only [Pi.smul_apply, smul_eq_mul]
    rw [coordDerivVel_div i (v, z.2) hv (hM_cd.differentiable (by decide) v) hM0,
      coordDerivVel_maxwellian hm u hΛ Θ i (v, z.2)]
    field_simp [hM0, hm.ne', hΛ.ne']; ring
  rw [coordDerivVel_def, coordDerivVel_def, hfg.fderiv_eq, fderiv_const_smul_field]
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]; field_simp [hm.ne', hΛ.ne']

/-- Equivalence of the divergence-form and advection–diffusion internal-energy Fokker–Planck
operators around a nondegenerate polyatomic Maxwellian. -/
theorem fpEtaDivOp_maxwellian {d l : ℕ} {n m : ℝ} (hn : n ≠ 0) (hm : 0 < m)
    (u : EuclideanSpace ℝ (Fin d)) {Λ Θ : ℝ} (hΛ : 0 < Λ) (hΘ : l = 0 ∨ 0 < Θ)
    {f : PhaseSpace d l → ℝ} {z : PhaseSpace d l}
    (hf : ContDiffAt ℝ 2 (fun η ↦ f (z.1, η)) z.2) :
    fpEtaDivOp (Θ / m) (maxwellian d l n m u Λ Θ) f z = fpEtaOp (Θ / m) f z := by
  rcases eq_or_ne l 0 with rfl | hl
  · simp
  · have hΘpos : 0 < Θ := hΘ.resolve_left hl
    rw [fpEtaDivOp_def, fpEtaOp_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hM_cd : ContDiff ℝ 2 (fun η ↦ maxwellian d l n m u Λ Θ (z.1, η)) :=
      (contDiff_maxwellian d l n m u Λ Θ).comp (contDiff_const.prodMk contDiff_id)
    have hev : ∀ᶠ η in 𝓝 z.2, DifferentiableAt ℝ (fun η' ↦ f (z.1, η')) η :=
      (hf.eventually (by decide)).mono fun _ hη ↦ hη.differentiableAt (by decide)
    have hfg : (fun η ↦ maxwellian d l n m u Λ Θ (z.1, η) *
        coordDerivEta (fun y ↦ f y / maxwellian d l n m u Λ Θ y) j (z.1, η)) =ᶠ[𝓝 z.2]
        (Θ / m)⁻¹ • fun η ↦ η j * f (z.1, η) + (Θ / m) * coordDerivEta f j (z.1, η) := by
      refine hev.mono fun η hη ↦ ?_
      have hM0 := maxwellian_ne_zero hn hm u hΛ hΘ (z.1, η)
      dsimp only [Pi.smul_apply, smul_eq_mul]
      rw [coordDerivEta_div j (z.1, η) hη (hM_cd.differentiable (by decide) η) hM0,
        coordDerivEta_maxwellian hm u Λ hΘ j (z.1, η)]
      field_simp [hM0, hm.ne', hΘpos.ne']; ring
    rw [coordDerivEta_def, coordDerivEta_def, hfg.fderiv_eq, fderiv_const_smul_field]
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]; field_simp [hm.ne', hΘpos.ne']

/-- Every polyatomic Maxwellian lies in the kernel of `fpVelOp u (Λ / m)`. -/
theorem fpVelOp_maxwellian_eq_zero {d l : ℕ} (n : ℝ) {m : ℝ} (hm : 0 < m)
    (u : EuclideanSpace ℝ (Fin d)) {Λ : ℝ} (hΛ : 0 < Λ) (Θ : ℝ) (z : PhaseSpace d l) :
    fpVelOp u (Λ / m) (maxwellian d l n m u Λ Θ) z = 0 := by
  rw [fpVelOp_def]; refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hz : (fun w : PhaseSpace d l ↦ (w.1 i - u i) * maxwellian d l n m u Λ Θ w +
      (Λ / m) * coordDerivVel (maxwellian d l n m u Λ Θ) i w) = fun _ ↦ 0 := by
    funext w; rw [coordDerivVel_maxwellian hm u hΛ Θ i w]; field_simp [hm.ne', hΛ.ne']; ring
  rw [hz, coordDerivVel_const]

/-- Every polyatomic Maxwellian lies in the kernel of `fpEtaOp (Θ / m)`. -/
theorem fpEtaOp_maxwellian_eq_zero {d l : ℕ} (n : ℝ) {m : ℝ} (hm : 0 < m)
    (u : EuclideanSpace ℝ (Fin d)) (Λ : ℝ) {Θ : ℝ} (hΘ : l = 0 ∨ 0 < Θ)
    (z : PhaseSpace d l) :
    fpEtaOp (Θ / m) (maxwellian d l n m u Λ Θ) z = 0 := by
  rcases eq_or_ne l 0 with rfl | hl
  · simp
  · have hΘpos : 0 < Θ := hΘ.resolve_left hl
    rw [fpEtaOp_def]; refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hz : (fun w : PhaseSpace d l ↦ w.2 j * maxwellian d l n m u Λ Θ w +
        (Θ / m) * coordDerivEta (maxwellian d l n m u Λ Θ) j w) = fun _ ↦ 0 := by
      funext w; rw [coordDerivEta_maxwellian hm u Λ hΘ j w]; field_simp [hm.ne', hΘpos.ne']; ring
    rw [hz, coordDerivEta_const]

end Operators

/-! ### 3. Integration by parts, regularity predicates, and moment identities -/

section Moments

/-- Integration by parts on `PhaseSpace d l` along velocity coordinate `v_i`. -/
theorem integral_mul_coordDerivVel_eq_neg {d l : ℕ} {f g : PhaseSpace d l → ℝ} (i : Fin d)
    (hf'g : Integrable (fun z ↦ coordDerivVel f i z * g z))
    (hfg' : Integrable (fun z ↦ f z * coordDerivVel g i z))
    (hfg : Integrable (fun z ↦ f z * g z))
    (hf : ∀ z : PhaseSpace d l, DifferentiableAt ℝ (fun v ↦ f (v, z.2)) z.1)
    (hg : ∀ z : PhaseSpace d l, DifferentiableAt ℝ (fun v ↦ g (v, z.2)) z.1) :
    ∫ z, f z * coordDerivVel g i z = -∫ z, coordDerivVel f i z * g z := by
  have h_ae : ∀ᵐ η : EuclideanSpace ℝ (Fin l),
      ∫ v, f (v, η) * coordDerivVel g i (v, η) = -∫ v, coordDerivVel f i (v, η) * g (v, η) := by
    filter_upwards [hf'g.prod_left_ae, hfg'.prod_left_ae, hfg.prod_left_ae] with η h1 h2 h3
    exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable h1 h2 h3
      (fun v _ ↦ hf (v, η)) (fun v _ ↦ hg (v, η))
  have h1 := integral_prod_symm (fun z : PhaseSpace d l ↦ f z * coordDerivVel g i z) hfg'
  have h2 := integral_prod_symm (fun z : PhaseSpace d l ↦ coordDerivVel f i z * g z) hf'g
  change ∫ z : PhaseSpace d l, f z * coordDerivVel g i z = _ at h1
  change ∫ z : PhaseSpace d l, coordDerivVel f i z * g z = _ at h2
  rw [h1, h2, ← integral_neg]; exact integral_congr_ae h_ae

/-- Vanishing integral of a velocity partial derivative on `PhaseSpace d l`. -/
theorem integral_coordDerivVel_eq_zero {d l : ℕ} {f : PhaseSpace d l → ℝ} (i : Fin d)
    (hf : Integrable f) (hf' : Integrable (coordDerivVel f i))
    (hdiff : ∀ z : PhaseSpace d l, DifferentiableAt ℝ (fun v ↦ f (v, z.2)) z.1) :
    ∫ z, coordDerivVel f i z = 0 := by
  simpa using integral_mul_coordDerivVel_eq_neg (f := fun _ ↦ (1 : ℝ))
    (g := f) i (by simp) (by simpa using hf') (by simpa using hf)
    (fun _ ↦ differentiableAt_const (1 : ℝ)) hdiff

/-- Integration by parts on `PhaseSpace d l` along internal-energy coordinate `η_j`. -/
theorem integral_mul_coordDerivEta_eq_neg {d l : ℕ} {f g : PhaseSpace d l → ℝ} (j : Fin l)
    (hf'g : Integrable (fun z ↦ coordDerivEta f j z * g z))
    (hfg' : Integrable (fun z ↦ f z * coordDerivEta g j z))
    (hfg : Integrable (fun z ↦ f z * g z))
    (hf : ∀ z : PhaseSpace d l, DifferentiableAt ℝ (fun η ↦ f (z.1, η)) z.2)
    (hg : ∀ z : PhaseSpace d l, DifferentiableAt ℝ (fun η ↦ g (z.1, η)) z.2) :
    ∫ z, f z * coordDerivEta g j z = -∫ z, coordDerivEta f j z * g z := by
  have h_ae : ∀ᵐ v : EuclideanSpace ℝ (Fin d),
      ∫ η, f (v, η) * coordDerivEta g j (v, η) = -∫ η, coordDerivEta f j (v, η) * g (v, η) := by
    filter_upwards [hf'g.prod_right_ae, hfg'.prod_right_ae, hfg.prod_right_ae] with v h1 h2 h3
    exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable h1 h2 h3
      (fun η _ ↦ hf (v, η)) (fun η _ ↦ hg (v, η))
  have h1 := integral_prod (fun z : PhaseSpace d l ↦ f z * coordDerivEta g j z) hfg'
  have h2 := integral_prod (fun z : PhaseSpace d l ↦ coordDerivEta f j z * g z) hf'g
  change ∫ z : PhaseSpace d l, f z * coordDerivEta g j z = _ at h1
  change ∫ z : PhaseSpace d l, coordDerivEta f j z * g z = _ at h2
  rw [h1, h2, ← integral_neg]; exact integral_congr_ae h_ae

/-- Vanishing integral of an internal-energy partial derivative on `PhaseSpace d l`. -/
theorem integral_coordDerivEta_eq_zero {d l : ℕ} {f : PhaseSpace d l → ℝ} (j : Fin l)
    (hf : Integrable f) (hf' : Integrable (coordDerivEta f j))
    (hdiff : ∀ z : PhaseSpace d l, DifferentiableAt ℝ (fun η ↦ f (z.1, η)) z.2) :
    ∫ z, coordDerivEta f j z = 0 := by
  simpa using integral_mul_coordDerivEta_eq_neg (f := fun _ ↦ (1 : ℝ))
    (g := f) j (by simp) (by simpa using hf') (by simpa using hf)
    (fun _ ↦ differentiableAt_const (1 : ℝ)) hdiff

/-- Velocity regularity (`C²` in `v` and polynomial-weighted `L¹` bounds up to degree `3` in `v`
and `2` in `η`) ensuring validity of integration by parts and moment identities for `fpVelOp`. -/
structure IsVelFPRegular {d l : ℕ} (f : PhaseSpace d l → ℝ) : Prop where
  contDiffVel : ∀ z : PhaseSpace d l, ContDiffAt ℝ 2 (fun v ↦ f (v, z.2)) z.1
  integrable_mul : ∀ p q : ℕ, p ≤ 3 → q ≤ 2 →
    Integrable (fun z : PhaseSpace d l ↦ ‖z.1‖ ^ p * ‖z.2‖ ^ q * f z)
  integrable_deriv : ∀ i : Fin d, ∀ p q : ℕ, p ≤ 3 → q ≤ 2 →
    Integrable (fun z : PhaseSpace d l ↦ ‖z.1‖ ^ p * ‖z.2‖ ^ q * coordDerivVel f i z)
  integrable_deriv2 : ∀ i : Fin d, ∀ p q : ℕ, p ≤ 2 → q ≤ 2 →
    Integrable (fun z : PhaseSpace d l ↦
      ‖z.1‖ ^ p * ‖z.2‖ ^ q * coordDerivVel (coordDerivVel f i) i z)

/-- Internal-energy regularity (`C²` in `η` and polynomial-weighted `L¹` bounds up to degree `2`
in `v` and `3` in `η`) ensuring validity of integration by parts and moment identities for
`fpEtaOp`. -/
structure IsEtaFPRegular {d l : ℕ} (f : PhaseSpace d l → ℝ) : Prop where
  contDiffEta : ∀ z : PhaseSpace d l, ContDiffAt ℝ 2 (fun η ↦ f (z.1, η)) z.2
  integrable_mul : ∀ p q : ℕ, p ≤ 2 → q ≤ 3 →
    Integrable (fun z : PhaseSpace d l ↦ ‖z.1‖ ^ p * ‖z.2‖ ^ q * f z)
  integrable_deriv : ∀ j : Fin l, ∀ p q : ℕ, p ≤ 2 → q ≤ 3 →
    Integrable (fun z : PhaseSpace d l ↦ ‖z.1‖ ^ p * ‖z.2‖ ^ q * coordDerivEta f j z)
  integrable_deriv2 : ∀ j : Fin l, ∀ p q : ℕ, p ≤ 2 → q ≤ 2 →
    Integrable (fun z : PhaseSpace d l ↦
      ‖z.1‖ ^ p * ‖z.2‖ ^ q * coordDerivEta (coordDerivEta f j) j z)

private lemma coord_abs_le_vel {d l : ℕ} (z : PhaseSpace d l) (i : Fin d) : |z.1 i| ≤ ‖z.1‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z.1 i

private lemma coord_abs_le_eta {d l : ℕ} (z : PhaseSpace d l) (j : Fin l) : |z.2 j| ≤ ‖z.2‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z.2 j

private lemma integrable_of_pow_le {d l : ℕ} {g w : PhaseSpace d l → ℝ} (p q : ℕ)
    (hg0 : Integrable g) (hg : Integrable (fun z : PhaseSpace d l ↦ ‖z.1‖ ^ p * ‖z.2‖ ^ q * g z))
    (hw : Continuous w) (hbd : ∀ z : PhaseSpace d l, |w z| ≤ ‖z.1‖ ^ p * ‖z.2‖ ^ q) :
    Integrable (fun z ↦ w z * g z) := by
  refine hg.norm.mono' (hw.aestronglyMeasurable.mul hg0.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg z.1) p) (pow_nonneg (norm_nonneg z.2) q))]
  exact mul_le_mul_of_nonneg_right (hbd z) (abs_nonneg _)

private lemma integrable_vel_coord_mul {d l : ℕ} {g : PhaseSpace d l → ℝ} (i : Fin d)
    (p q : ℕ) (hg0 : Integrable g)
    (hg1 : Integrable (fun z : PhaseSpace d l ↦ ‖z.1‖ ^ (p + 1) * ‖z.2‖ ^ q * g z)) :
    Integrable (fun z : PhaseSpace d l ↦ z.1 i * ‖z.1‖ ^ p * ‖z.2‖ ^ q * g z) := by
  refine integrable_of_pow_le (p + 1) q hg0 hg1 (by fun_prop) fun z ↦ ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg (norm_nonneg z.1) p),
    abs_of_nonneg (pow_nonneg (norm_nonneg z.2) q), pow_succ']
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (coord_abs_le_vel z i)
    (pow_nonneg (norm_nonneg z.1) p)) (pow_nonneg (norm_nonneg z.2) q)

private lemma integrable_eta_coord_mul {d l : ℕ} {g : PhaseSpace d l → ℝ} (j : Fin l)
    (p q : ℕ) (hg0 : Integrable g)
    (hg1 : Integrable (fun z : PhaseSpace d l ↦ ‖z.1‖ ^ p * ‖z.2‖ ^ (q + 1) * g z)) :
    Integrable (fun z : PhaseSpace d l ↦ z.2 j * ‖z.1‖ ^ p * ‖z.2‖ ^ q * g z) := by
  refine integrable_of_pow_le p (q + 1) hg0 hg1 (by fun_prop) fun z ↦ ?_
  calc |z.2 j * ‖z.1‖ ^ p * ‖z.2‖ ^ q|
      = ‖z.1‖ ^ p * (|z.2 j| * ‖z.2‖ ^ q) := by
        rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg (norm_nonneg z.1) p),
          abs_of_nonneg (pow_nonneg (norm_nonneg z.2) q)]; ring
    _ ≤ ‖z.1‖ ^ p * (‖z.2‖ * ‖z.2‖ ^ q) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (coord_abs_le_eta z j)
          (pow_nonneg (norm_nonneg z.2) q)) (pow_nonneg (norm_nonneg z.1) p)
    _ = ‖z.1‖ ^ p * ‖z.2‖ ^ (q + 1) := by rw [pow_succ']

private lemma integrable_vel_coord_sq_mul {d l : ℕ} {g : PhaseSpace d l → ℝ} (i : Fin d)
    (p q : ℕ) (hg0 : Integrable g)
    (hg2 : Integrable (fun z : PhaseSpace d l ↦ ‖z.1‖ ^ (p + 2) * ‖z.2‖ ^ q * g z)) :
    Integrable (fun z : PhaseSpace d l ↦ z.1 i ^ 2 * ‖z.1‖ ^ p * ‖z.2‖ ^ q * g z) := by
  refine integrable_of_pow_le (p + 2) q hg0 hg2 (by fun_prop) fun z ↦ ?_
  have hsq : |z.1 i| ^ 2 ≤ ‖z.1‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (coord_abs_le_vel z i) 2
  calc |z.1 i ^ 2 * ‖z.1‖ ^ p * ‖z.2‖ ^ q|
      = (|z.1 i| ^ 2 * ‖z.1‖ ^ p) * ‖z.2‖ ^ q := by
        rw [abs_mul, abs_mul, abs_pow, abs_of_nonneg (pow_nonneg (norm_nonneg z.1) p),
          abs_of_nonneg (pow_nonneg (norm_nonneg z.2) q)]
    _ ≤ (‖z.1‖ ^ 2 * ‖z.1‖ ^ p) * ‖z.2‖ ^ q :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsq
          (pow_nonneg (norm_nonneg z.1) p)) (pow_nonneg (norm_nonneg z.2) q)
    _ = ‖z.1‖ ^ (p + 2) * ‖z.2‖ ^ q := by rw [pow_add]; ring

private lemma integrable_eta_coord_sq_mul {d l : ℕ} {g : PhaseSpace d l → ℝ} (j : Fin l)
    (p q : ℕ) (hg0 : Integrable g)
    (hg2 : Integrable (fun z : PhaseSpace d l ↦ ‖z.1‖ ^ p * ‖z.2‖ ^ (q + 2) * g z)) :
    Integrable (fun z : PhaseSpace d l ↦ z.2 j ^ 2 * ‖z.1‖ ^ p * ‖z.2‖ ^ q * g z) := by
  refine integrable_of_pow_le p (q + 2) hg0 hg2 (by fun_prop) fun z ↦ ?_
  have hsq : |z.2 j| ^ 2 ≤ ‖z.2‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (coord_abs_le_eta z j) 2
  calc |z.2 j ^ 2 * ‖z.1‖ ^ p * ‖z.2‖ ^ q|
      = ‖z.1‖ ^ p * (|z.2 j| ^ 2 * ‖z.2‖ ^ q) := by
        rw [abs_mul, abs_mul, abs_pow, abs_of_nonneg (pow_nonneg (norm_nonneg z.1) p),
          abs_of_nonneg (pow_nonneg (norm_nonneg z.2) q)]; ring
    _ ≤ ‖z.1‖ ^ p * (‖z.2‖ ^ 2 * ‖z.2‖ ^ q) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsq
          (pow_nonneg (norm_nonneg z.2) q)) (pow_nonneg (norm_nonneg z.1) p)
    _ = ‖z.1‖ ^ p * ‖z.2‖ ^ (q + 2) := by rw [pow_add]; ring

private lemma IsVelFPRegular.diffVel {d l : ℕ} {f : PhaseSpace d l → ℝ} (hf : IsVelFPRegular f)
    (z : PhaseSpace d l) : DifferentiableAt ℝ (fun v ↦ f (v, z.2)) z.1 :=
  (hf.contDiffVel z).differentiableAt (by decide)

private lemma IsVelFPRegular.diffDerivVel {d l : ℕ} {f : PhaseSpace d l → ℝ}
    (hf : IsVelFPRegular f) (i : Fin d) (z : PhaseSpace d l) :
    DifferentiableAt ℝ (fun v ↦ coordDerivVel f i (v, z.2)) z.1 := by
  have h : DifferentiableAt ℝ
      (fun v ↦ fderiv ℝ (fun w ↦ f (w, z.2)) v (EuclideanSpace.single i 1)) z.1 :=
    (((hf.contDiffVel z).fderiv_right (m := 1) (by decide)).differentiableAt
      (by decide)).clm_apply (differentiableAt_const _)
  exact h.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun v ↦ (coordDerivVel_def f i (v, z.2)).symm)

private lemma IsEtaFPRegular.diffEta {d l : ℕ} {f : PhaseSpace d l → ℝ} (hf : IsEtaFPRegular f)
    (z : PhaseSpace d l) : DifferentiableAt ℝ (fun η ↦ f (z.1, η)) z.2 :=
  (hf.contDiffEta z).differentiableAt (by decide)

private lemma IsEtaFPRegular.diffDerivEta {d l : ℕ} {f : PhaseSpace d l → ℝ}
    (hf : IsEtaFPRegular f) (j : Fin l) (z : PhaseSpace d l) :
    DifferentiableAt ℝ (fun η ↦ coordDerivEta f j (z.1, η)) z.2 := by
  have h : DifferentiableAt ℝ
      (fun η ↦ fderiv ℝ (fun w ↦ f (z.1, w)) η (EuclideanSpace.single j 1)) z.2 :=
    (((hf.contDiffEta z).fderiv_right (m := 1) (by decide)).differentiableAt
      (by decide)).clm_apply (differentiableAt_const _)
  exact h.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun η ↦ (coordDerivEta_def f j (z.1, η)).symm)

/-- Closure of `IsVelFPRegular` under addition. -/
theorem isVelFPRegular_add {d l : ℕ} {f g : PhaseSpace d l → ℝ}
    (hf : IsVelFPRegular f) (hg : IsVelFPRegular g) : IsVelFPRegular (f + g) := by
  have hd1 : ∀ i z, coordDerivVel (f + g) i z = coordDerivVel f i z + coordDerivVel g i z :=
    fun i z ↦ coordDerivVel_add i z (hf.diffVel z) (hg.diffVel z)
  have hd2 : ∀ i z, coordDerivVel (coordDerivVel (f + g) i) i z =
      coordDerivVel (coordDerivVel f i) i z + coordDerivVel (coordDerivVel g i) i z := fun i z ↦ by
    rw [coordDerivVel_def, show (fun v ↦ coordDerivVel (f + g) i (v, z.2)) =
      fun v ↦ coordDerivVel f i (v, z.2) + coordDerivVel g i (v, z.2) from
        funext fun v ↦ hd1 i (v, z.2)]
    exact coordDerivVel_add i z (hf.diffDerivVel i z) (hg.diffDerivVel i z)
  refine ⟨fun z ↦ (hf.contDiffVel z).add (hg.contDiffVel z),
    fun p q hp hq ↦ ((hf.integrable_mul p q hp hq).add
      (hg.integrable_mul p q hp hq)).congr (Filter.Eventually.of_forall fun _ ↦ by
        dsimp only [Pi.add_apply]; ring),
    fun i p q hp hq ↦ ((hf.integrable_deriv i p q hp hq).add
      (hg.integrable_deriv i p q hp hq)).congr (Filter.Eventually.of_forall fun _ ↦ by
        simp [hd1, mul_add]),
    fun i p q hp hq ↦ ((hf.integrable_deriv2 i p q hp hq).add
      (hg.integrable_deriv2 i p q hp hq)).congr (Filter.Eventually.of_forall fun _ ↦ by
        simp [hd2, mul_add])⟩

/-- Closure of `IsVelFPRegular` under scalar multiplication. -/
theorem isVelFPRegular_smul {d l : ℕ} (c : ℝ) {f : PhaseSpace d l → ℝ} (hf : IsVelFPRegular f) :
    IsVelFPRegular (c • f) := by
  have hd1 : ∀ i z, coordDerivVel (c • f) i z = c * coordDerivVel f i z :=
    fun i z ↦ coordDerivVel_const_mul c f i z
  have hd2 : ∀ i z, coordDerivVel (coordDerivVel (c • f) i) i z =
      c * coordDerivVel (coordDerivVel f i) i z := fun i z ↦ by
    rw [coordDerivVel_def, show (fun v ↦ coordDerivVel (c • f) i (v, z.2)) =
      fun v ↦ c * coordDerivVel f i (v, z.2) from funext fun v ↦ hd1 i (v, z.2)]
    exact coordDerivVel_const_mul c (coordDerivVel f i) i z
  refine ⟨fun z ↦ (hf.contDiffVel z).const_smul c,
    fun p q hp hq ↦ ((hf.integrable_mul p q hp hq).const_mul c).congr
      (Filter.Eventually.of_forall fun _ ↦ by simp [Pi.smul_apply, smul_eq_mul]; ring),
    fun i p q hp hq ↦ ((hf.integrable_deriv i p q hp hq).const_mul c).congr
      (Filter.Eventually.of_forall fun _ ↦ by simp [hd1]; ring),
    fun i p q hp hq ↦ ((hf.integrable_deriv2 i p q hp hq).const_mul c).congr
      (Filter.Eventually.of_forall fun _ ↦ by simp [hd2]; ring)⟩

/-- Closure of `IsEtaFPRegular` under addition. -/
theorem isEtaFPRegular_add {d l : ℕ} {f g : PhaseSpace d l → ℝ}
    (hf : IsEtaFPRegular f) (hg : IsEtaFPRegular g) : IsEtaFPRegular (f + g) := by
  have hd1 : ∀ j z, coordDerivEta (f + g) j z = coordDerivEta f j z + coordDerivEta g j z :=
    fun j z ↦ coordDerivEta_add j z (hf.diffEta z) (hg.diffEta z)
  have hd2 : ∀ j z, coordDerivEta (coordDerivEta (f + g) j) j z =
      coordDerivEta (coordDerivEta f j) j z + coordDerivEta (coordDerivEta g j) j z := fun j z ↦ by
    rw [coordDerivEta_def, show (fun η ↦ coordDerivEta (f + g) j (z.1, η)) =
      fun η ↦ coordDerivEta f j (z.1, η) + coordDerivEta g j (z.1, η) from
        funext fun η ↦ hd1 j (z.1, η)]
    exact coordDerivEta_add j z (hf.diffDerivEta j z) (hg.diffDerivEta j z)
  refine ⟨fun z ↦ (hf.contDiffEta z).add (hg.contDiffEta z),
    fun p q hp hq ↦ ((hf.integrable_mul p q hp hq).add
      (hg.integrable_mul p q hp hq)).congr (Filter.Eventually.of_forall fun _ ↦ by
        dsimp only [Pi.add_apply]; ring),
    fun j p q hp hq ↦ ((hf.integrable_deriv j p q hp hq).add
      (hg.integrable_deriv j p q hp hq)).congr (Filter.Eventually.of_forall fun _ ↦ by
        simp [hd1, mul_add]),
    fun j p q hp hq ↦ ((hf.integrable_deriv2 j p q hp hq).add
      (hg.integrable_deriv2 j p q hp hq)).congr (Filter.Eventually.of_forall fun _ ↦ by
        simp [hd2, mul_add])⟩

/-- Closure of `IsEtaFPRegular` under scalar multiplication. -/
theorem isEtaFPRegular_smul {d l : ℕ} (c : ℝ) {f : PhaseSpace d l → ℝ} (hf : IsEtaFPRegular f) :
    IsEtaFPRegular (c • f) := by
  have hd1 : ∀ j z, coordDerivEta (c • f) j z = c * coordDerivEta f j z :=
    fun j z ↦ coordDerivEta_const_mul c f j z
  have hd2 : ∀ j z, coordDerivEta (coordDerivEta (c • f) j) j z =
      c * coordDerivEta (coordDerivEta f j) j z := fun j z ↦ by
    rw [coordDerivEta_def, show (fun η ↦ coordDerivEta (c • f) j (z.1, η)) =
      fun η ↦ c * coordDerivEta f j (z.1, η) from funext fun η ↦ hd1 j (z.1, η)]
    exact coordDerivEta_const_mul c (coordDerivEta f j) j z
  refine ⟨fun z ↦ (hf.contDiffEta z).const_smul c,
    fun p q hp hq ↦ ((hf.integrable_mul p q hp hq).const_mul c).congr
      (Filter.Eventually.of_forall fun _ ↦ by simp [Pi.smul_apply, smul_eq_mul]; ring),
    fun j p q hp hq ↦ ((hf.integrable_deriv j p q hp hq).const_mul c).congr
      (Filter.Eventually.of_forall fun _ ↦ by simp [hd1]; ring),
    fun j p q hp hq ↦ ((hf.integrable_deriv2 j p q hp hq).const_mul c).congr
      (Filter.Eventually.of_forall fun _ ↦ by simp [hd2]; ring)⟩

private lemma integrable_vel_eta_pow_mul_maxwellian {d l : ℕ} (n : ℝ) {m : ℝ} (hm : 0 < m)
    (u : EuclideanSpace ℝ (Fin d)) {Λ Θ : ℝ} (hΛ : 0 < Λ) (hΘ : l = 0 ∨ 0 < Θ) (p q : ℕ) :
    Integrable (fun z : PhaseSpace d l ↦
      ‖z.1‖ ^ p * ‖z.2‖ ^ q * maxwellian d l n m u Λ Θ z) := by
  have hv := (integrable_norm_pow_mul_shiftedGaussian u (div_pos hΛ hm) p).const_mul n
  have hη_var : 0 < (if l = 0 then (1 : ℝ) else Θ / m) := by
    by_cases hl : l = 0
    · simp [hl]
    · simp [hl, div_pos (hΘ.resolve_left hl) hm]
  have hη : Integrable (fun η : EuclideanSpace ℝ (Fin l) ↦ ‖η‖ ^ q * etaGaussian l m Θ η) := by
    rw [etaGaussian_def]; exact integrable_norm_pow_mul_shiftedGaussian 0 hη_var q
  refine (hv.mul_prod hη).congr (Filter.Eventually.of_forall fun z ↦ ?_)
  dsimp only; rw [maxwellian_apply]; ring

/-- Every nondegenerate polyatomic Maxwellian is velocity Fokker–Planck regular. -/
theorem isVelFPRegular_maxwellian {d l : ℕ} (n : ℝ) {m : ℝ} (hm : 0 < m)
    (u : EuclideanSpace ℝ (Fin d)) {Λ Θ : ℝ} (hΛ : 0 < Λ) (hΘ : l = 0 ∨ 0 < Θ) :
    IsVelFPRegular (maxwellian d l n m u Λ Θ) := by
  let M := maxwellian d l n m u Λ Θ
  have hM0 : Integrable M := integrable_maxwellian n m u Λ Θ
  have hpow := integrable_vel_eta_pow_mul_maxwellian n hm u hΛ hΘ
  refine ⟨fun z ↦ ((contDiff_maxwellian d l n m u Λ Θ).comp
      (contDiff_id.prodMk contDiff_const)).contDiffAt, fun p q _ _ ↦ hpow p q, ?_, ?_⟩
  · intro i p q _ _
    refine ((integrable_vel_coord_mul i p q hM0 (hpow (p + 1) q)).const_mul (-(m / Λ)) |>.add
      ((hpow p q).const_mul (m * u i / Λ))).congr (Filter.Eventually.of_forall fun z ↦ ?_)
    dsimp only [Pi.add_apply, M]; rw [coordDerivVel_maxwellian hm u hΛ Θ i z]; ring
  · intro i p q _ _
    refine ((((integrable_vel_coord_sq_mul i p q hM0 (hpow (p + 2) q)).const_mul
      ((m / Λ) ^ 2)).add ((integrable_vel_coord_mul i p q hM0 (hpow (p + 1) q)).const_mul
      (-2 * (m / Λ) ^ 2 * u i))).add ((hpow p q).const_mul ((m * u i / Λ) ^ 2 - m / Λ))).congr
      (Filter.Eventually.of_forall fun z ↦ ?_)
    dsimp only [Pi.add_apply, M]; rw [coordDerivVel_maxwellian_second hm u hΛ Θ i z]; ring

/-- Every nondegenerate polyatomic Maxwellian is internal-energy Fokker–Planck regular. -/
theorem isEtaFPRegular_maxwellian {d l : ℕ} (n : ℝ) {m : ℝ} (hm : 0 < m)
    (u : EuclideanSpace ℝ (Fin d)) {Λ Θ : ℝ} (hΛ : 0 < Λ) (hΘ : l = 0 ∨ 0 < Θ) :
    IsEtaFPRegular (maxwellian d l n m u Λ Θ) := by
  let M := maxwellian d l n m u Λ Θ
  have hM0 : Integrable M := integrable_maxwellian n m u Λ Θ
  have hpow := integrable_vel_eta_pow_mul_maxwellian n hm u hΛ hΘ
  refine ⟨fun z ↦ ((contDiff_maxwellian d l n m u Λ Θ).comp
      (contDiff_const.prodMk contDiff_id)).contDiffAt, fun p q _ _ ↦ hpow p q, ?_, ?_⟩
  · intro j p q _ _
    refine ((integrable_eta_coord_mul j p q hM0 (hpow p (q + 1))).const_mul (-(m / Θ))).congr
      (Filter.Eventually.of_forall fun z ↦ ?_)
    dsimp only [M]; rw [coordDerivEta_maxwellian hm u Λ hΘ j z]; ring
  · intro j p q _ _
    refine (((integrable_eta_coord_sq_mul j p q hM0 (hpow p (q + 2))).const_mul
      ((m / Θ) ^ 2)).add ((hpow p q).const_mul (-(m / Θ)))).congr
      (Filter.Eventually.of_forall fun z ↦ ?_)
    dsimp only [Pi.add_apply, M]; rw [coordDerivEta_maxwellian_second hm u Λ hΘ j z]; ring

private lemma IsVelFPRegular.integrable_base {d l : ℕ} {f : PhaseSpace d l → ℝ}
    (hf : IsVelFPRegular f) : Integrable f := by
  simpa using hf.integrable_mul 0 0 (by decide) (by decide)

private lemma IsVelFPRegular.integrable_deriv_base {d l : ℕ} {f : PhaseSpace d l → ℝ}
    (hf : IsVelFPRegular f) (i : Fin d) : Integrable (coordDerivVel f i) := by
  simpa using hf.integrable_deriv i 0 0 (by decide) (by decide)

private lemma IsEtaFPRegular.integrable_base {d l : ℕ} {f : PhaseSpace d l → ℝ}
    (hf : IsEtaFPRegular f) : Integrable f := by
  simpa using hf.integrable_mul 0 0 (by decide) (by decide)

private lemma IsEtaFPRegular.integrable_deriv_base {d l : ℕ} {f : PhaseSpace d l → ℝ}
    (hf : IsEtaFPRegular f) (j : Fin l) : Integrable (coordDerivEta f j) := by
  simpa using hf.integrable_deriv j 0 0 (by decide) (by decide)

private lemma IsVelFPRegular.integrable_vel_coord {d l : ℕ} {f : PhaseSpace d l → ℝ}
    (hf : IsVelFPRegular f) (i : Fin d) : Integrable (fun z ↦ z.1 i * f z) := by
  simpa using integrable_vel_coord_mul i 0 0 hf.integrable_base
    (by simpa using hf.integrable_mul 1 0 (by decide) (by decide))

private lemma IsVelFPRegular.integrable_vel_coord_sq {d l : ℕ} {f : PhaseSpace d l → ℝ}
    (hf : IsVelFPRegular f) (i : Fin d) : Integrable (fun z ↦ z.1 i ^ 2 * f z) := by
  simpa using integrable_vel_coord_sq_mul i 0 0 hf.integrable_base
    (by simpa using hf.integrable_mul 2 0 (by decide) (by decide))

private lemma IsEtaFPRegular.integrable_eta_coord {d l : ℕ} {f : PhaseSpace d l → ℝ}
    (hf : IsEtaFPRegular f) (j : Fin l) : Integrable (fun z ↦ z.2 j * f z) := by
  simpa using integrable_eta_coord_mul j 0 0 hf.integrable_base
    (by simpa using hf.integrable_mul 0 1 (by decide) (by decide))

private lemma IsEtaFPRegular.integrable_eta_coord_sq {d l : ℕ} {f : PhaseSpace d l → ℝ}
    (hf : IsEtaFPRegular f) (j : Fin l) : Integrable (fun z ↦ z.2 j ^ 2 * f z) := by
  simpa using integrable_eta_coord_sq_mul j 0 0 hf.integrable_base
    (by simpa using hf.integrable_mul 0 2 (by decide) (by decide))

private lemma IsVelFPRegular.diff_flux {d l : ℕ} {f : PhaseSpace d l → ℝ} (hf : IsVelFPRegular f)
    (u : EuclideanSpace ℝ (Fin d)) (σ : ℝ) (i : Fin d) (z : PhaseSpace d l) :
    DifferentiableAt ℝ (fun v ↦ (v i - u i) * f (v, z.2) + σ * coordDerivVel f i (v, z.2)) z.1 :=
  (((EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.sub_const _).mul (hf.diffVel z)).add
    ((hf.diffDerivVel i z).const_mul σ)

private lemma IsEtaFPRegular.diff_flux {d l : ℕ} {f : PhaseSpace d l → ℝ} (hf : IsEtaFPRegular f)
    (σ : ℝ) (j : Fin l) (z : PhaseSpace d l) :
    DifferentiableAt ℝ (fun η ↦ η j * f (z.1, η) + σ * coordDerivEta f j (z.1, η)) z.2 :=
  (((EuclideanSpace.proj (𝕜 := ℝ) j).differentiableAt).mul (hf.diffEta z)).add
    ((hf.diffDerivEta j z).const_mul σ)

private lemma IsVelFPRegular.integrable_weight_mul_flux {d l : ℕ} {f w : PhaseSpace d l → ℝ}
    (hf : IsVelFPRegular f) (u : EuclideanSpace ℝ (Fin d)) (σ : ℝ) (i : Fin d)
    (p q : ℕ) (hp : p ≤ 2) (hq : q ≤ 2) (hw : Continuous w)
    (hbd : ∀ z : PhaseSpace d l, |w z| ≤ ‖z.1‖ ^ p * ‖z.2‖ ^ q) :
    Integrable (fun z ↦ w z * ((z.1 i - u i) * f z + σ * coordDerivVel f i z)) := by
  have hwc : Continuous fun z : PhaseSpace d l ↦ w z * z.1 i := by fun_prop
  have h1 := integrable_of_pow_le (p + 1) q hf.integrable_base
    (hf.integrable_mul (p + 1) q (by omega) hq) hwc fun z ↦ by
      rw [abs_mul, pow_succ, mul_right_comm (‖z.1‖ ^ p) ‖z.1‖]
      exact mul_le_mul (hbd z) (coord_abs_le_vel z i) (abs_nonneg _)
        (mul_nonneg (pow_nonneg (norm_nonneg z.1) p) (pow_nonneg (norm_nonneg z.2) q))
  have h2 := (integrable_of_pow_le p q hf.integrable_base
    (hf.integrable_mul p q (by omega) hq) hw hbd).const_mul (-u i)
  have h3 := (integrable_of_pow_le p q (hf.integrable_deriv_base i)
    (hf.integrable_deriv i p q (by omega) hq) hw hbd).const_mul σ
  refine ((h1.add h2).add h3).congr (Filter.Eventually.of_forall fun _ ↦ ?_)
  dsimp only [Pi.add_apply]; ring

private lemma IsVelFPRegular.integrable_weight_mul_flux_deriv {d l : ℕ}
    {f w : PhaseSpace d l → ℝ} (hf : IsVelFPRegular f) (u : EuclideanSpace ℝ (Fin d))
    (σ : ℝ) (i : Fin d) (p q : ℕ) (hp : p ≤ 2) (hq : q ≤ 2) (hw : Continuous w)
    (hbd : ∀ z : PhaseSpace d l, |w z| ≤ ‖z.1‖ ^ p * ‖z.2‖ ^ q) :
    Integrable (fun z ↦
      w z * coordDerivVel (fun y ↦ (y.1 i - u i) * f y + σ * coordDerivVel f i y) i z) := by
  have hd20 : Integrable (coordDerivVel (coordDerivVel f i) i) := by
    simpa using hf.integrable_deriv2 i 0 0 (by decide) (by decide)
  have hwc : Continuous fun z : PhaseSpace d l ↦ w z * z.1 i := by fun_prop
  have h0 := integrable_of_pow_le p q hf.integrable_base
    (hf.integrable_mul p q (by omega) hq) hw hbd
  have h1 := integrable_of_pow_le (p + 1) q (hf.integrable_deriv_base i)
    (hf.integrable_deriv i (p + 1) q (by omega) hq) hwc fun z ↦ by
      rw [abs_mul, pow_succ, mul_right_comm (‖z.1‖ ^ p) ‖z.1‖]
      exact mul_le_mul (hbd z) (coord_abs_le_vel z i) (abs_nonneg _)
        (mul_nonneg (pow_nonneg (norm_nonneg z.1) p) (pow_nonneg (norm_nonneg z.2) q))
  have h2 := (integrable_of_pow_le p q (hf.integrable_deriv_base i)
    (hf.integrable_deriv i p q (by omega) hq) hw hbd).const_mul (-u i)
  have h3 := (integrable_of_pow_le p q hd20 (hf.integrable_deriv2 i p q hp hq) hw hbd).const_mul σ
  refine (((h0.add h1).add h2).add h3).congr (Filter.Eventually.of_forall fun z ↦ ?_)
  have hlin : DifferentiableAt ℝ (fun v : EuclideanSpace ℝ (Fin d) ↦ v i - u i) z.1 :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.sub_const _
  dsimp only [Pi.add_apply]
  rw [coordDerivVel_add i z (hlin.mul (hf.diffVel z)) ((hf.diffDerivVel i z).const_mul σ),
    coordDerivVel_mul i z hlin (hf.diffVel z), coordDerivVel_coord_sub u i i z,
    ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), one_mul,
    coordDerivVel_const_mul σ (coordDerivVel f i) i z]
  ring

private lemma IsEtaFPRegular.integrable_weight_mul_flux {d l : ℕ} {f w : PhaseSpace d l → ℝ}
    (hf : IsEtaFPRegular f) (σ : ℝ) (j : Fin l) (p q : ℕ) (hp : p ≤ 2) (hq : q ≤ 2)
    (hw : Continuous w) (hbd : ∀ z : PhaseSpace d l, |w z| ≤ ‖z.1‖ ^ p * ‖z.2‖ ^ q) :
    Integrable (fun z ↦ w z * (z.2 j * f z + σ * coordDerivEta f j z)) := by
  have hwc : Continuous fun z : PhaseSpace d l ↦ w z * z.2 j := by fun_prop
  have h1 := integrable_of_pow_le p (q + 1) hf.integrable_base
    (hf.integrable_mul p (q + 1) hp (by omega)) hwc fun z ↦ by
      rw [abs_mul, pow_succ, ← mul_assoc]
      exact mul_le_mul (hbd z) (coord_abs_le_eta z j) (abs_nonneg _)
        (mul_nonneg (pow_nonneg (norm_nonneg z.1) p) (pow_nonneg (norm_nonneg z.2) q))
  have h3 := (integrable_of_pow_le p q (hf.integrable_deriv_base j)
    (hf.integrable_deriv j p q hp (by omega)) hw hbd).const_mul σ
  refine (h1.add h3).congr (Filter.Eventually.of_forall fun _ ↦ ?_)
  dsimp only [Pi.add_apply]; ring

private lemma IsEtaFPRegular.integrable_weight_mul_flux_deriv {d l : ℕ}
    {f w : PhaseSpace d l → ℝ} (hf : IsEtaFPRegular f) (σ : ℝ) (j : Fin l)
    (p q : ℕ) (hp : p ≤ 2) (hq : q ≤ 2) (hw : Continuous w)
    (hbd : ∀ z : PhaseSpace d l, |w z| ≤ ‖z.1‖ ^ p * ‖z.2‖ ^ q) :
    Integrable (fun z ↦
      w z * coordDerivEta (fun y ↦ y.2 j * f y + σ * coordDerivEta f j y) j z) := by
  have hd20 : Integrable (coordDerivEta (coordDerivEta f j) j) := by
    simpa using hf.integrable_deriv2 j 0 0 (by decide) (by decide)
  have hwc : Continuous fun z : PhaseSpace d l ↦ w z * z.2 j := by fun_prop
  have h0 := integrable_of_pow_le p q hf.integrable_base
    (hf.integrable_mul p q hp (by omega)) hw hbd
  have h1 := integrable_of_pow_le p (q + 1) (hf.integrable_deriv_base j)
    (hf.integrable_deriv j p (q + 1) hp (by omega)) hwc fun z ↦ by
      rw [abs_mul, pow_succ, ← mul_assoc]
      exact mul_le_mul (hbd z) (coord_abs_le_eta z j) (abs_nonneg _)
        (mul_nonneg (pow_nonneg (norm_nonneg z.1) p) (pow_nonneg (norm_nonneg z.2) q))
  have h3 := (integrable_of_pow_le p q hd20 (hf.integrable_deriv2 j p q hp hq) hw hbd).const_mul σ
  refine ((h0.add h1).add h3).congr (Filter.Eventually.of_forall fun z ↦ ?_)
  have hlin : DifferentiableAt ℝ (fun η : EuclideanSpace ℝ (Fin l) ↦ η j) z.2 :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).differentiableAt
  dsimp only [Pi.add_apply]
  rw [coordDerivEta_add j z (hlin.mul (hf.diffEta z)) ((hf.diffDerivEta j z).const_mul σ),
    coordDerivEta_mul j z hlin (hf.diffEta z), coordDerivEta_coord j j z,
    ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), one_mul,
    coordDerivEta_const_mul σ (coordDerivEta f j) j z]
  ring

private lemma IsVelFPRegular.integral_mul_fpVelOp {d l : ℕ} {f w : PhaseSpace d l → ℝ}
    (hf : IsVelFPRegular f) (u : EuclideanSpace ℝ (Fin d)) (σ : ℝ) (p q : ℕ) (hp : p ≤ 2)
    (hq : q ≤ 2) (hw : Continuous w)
    (hdiff : ∀ z : PhaseSpace d l, DifferentiableAt ℝ (fun v ↦ w (v, z.2)) z.1)
    (hbd : ∀ z : PhaseSpace d l, |w z| ≤ ‖z.1‖ ^ p * ‖z.2‖ ^ q)
    (hd_int : ∀ i : Fin d, Integrable (fun z ↦
      coordDerivVel w i z * ((z.1 i - u i) * f z + σ * coordDerivVel f i z))) :
    ∫ z, w z * fpVelOp u σ f z =
      -∑ i : Fin d, ∫ z, coordDerivVel w i z * ((z.1 i - u i) * f z + σ * coordDerivVel f i z) := by
  have heq : (fun z : PhaseSpace d l ↦ w z * fpVelOp u σ f z) = fun z ↦ ∑ i : Fin d,
      w z * coordDerivVel (fun y ↦ (y.1 i - u i) * f y + σ * coordDerivVel f i y) i z := by
    funext z; simp [fpVelOp_def, Finset.mul_sum]
  rw [heq, (integral_finset_sum_aux Finset.univ fun i _ ↦
      hf.integrable_weight_mul_flux_deriv u σ i p q hp hq hw hbd).2, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ integral_mul_coordDerivVel_eq_neg i (hd_int i)
    (hf.integrable_weight_mul_flux_deriv u σ i p q hp hq hw hbd)
    (hf.integrable_weight_mul_flux u σ i p q hp hq hw hbd) hdiff (hf.diff_flux u σ i)

private lemma IsEtaFPRegular.integral_mul_fpEtaOp {d l : ℕ} {f w : PhaseSpace d l → ℝ}
    (hf : IsEtaFPRegular f) (σ : ℝ) (p q : ℕ) (hp : p ≤ 2) (hq : q ≤ 2) (hw : Continuous w)
    (hdiff : ∀ z : PhaseSpace d l, DifferentiableAt ℝ (fun η ↦ w (z.1, η)) z.2)
    (hbd : ∀ z : PhaseSpace d l, |w z| ≤ ‖z.1‖ ^ p * ‖z.2‖ ^ q)
    (hd_int : ∀ j : Fin l, Integrable (fun z ↦
      coordDerivEta w j z * (z.2 j * f z + σ * coordDerivEta f j z))) :
    ∫ z, w z * fpEtaOp σ f z =
      -∑ j : Fin l, ∫ z, coordDerivEta w j z * (z.2 j * f z + σ * coordDerivEta f j z) := by
  have heq : (fun z : PhaseSpace d l ↦ w z * fpEtaOp σ f z) = fun z ↦ ∑ j : Fin l,
      w z * coordDerivEta (fun y ↦ y.2 j * f y + σ * coordDerivEta f j y) j z := by
    funext z; simp [fpEtaOp_def, Finset.mul_sum]
  rw [heq, (integral_finset_sum_aux Finset.univ fun j _ ↦
      hf.integrable_weight_mul_flux_deriv σ j p q hp hq hw hbd).2, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ integral_mul_coordDerivEta_eq_neg j (hd_int j)
    (hf.integrable_weight_mul_flux_deriv σ j p q hp hq hw hbd)
    (hf.integrable_weight_mul_flux σ j p q hp hq hw hbd) hdiff (hf.diff_flux σ j)

private lemma integrable_smul_vel_of_norm {d l : ℕ} {g : PhaseSpace d l → ℝ} (hg0 : Integrable g)
    (hg1 : Integrable (fun z : PhaseSpace d l ↦ ‖z.1‖ * g z)) :
    Integrable (fun z : PhaseSpace d l ↦ g z • z.1) := by
  refine hg1.norm.mono' (hg0.aestronglyMeasurable.smul continuous_fst.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun z ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg (norm_nonneg z.1),
    mul_comm]

private lemma integrable_smul_eta_of_norm {d l : ℕ} {g : PhaseSpace d l → ℝ} (hg0 : Integrable g)
    (hg1 : Integrable (fun z : PhaseSpace d l ↦ ‖z.2‖ * g z)) :
    Integrable (fun z : PhaseSpace d l ↦ g z • z.2) := by
  refine hg1.norm.mono' (hg0.aestronglyMeasurable.smul continuous_snd.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun z ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg (norm_nonneg z.2),
    mul_comm]

private lemma IsVelFPRegular.integrable_fpVelOp_weight {d l : ℕ} {f w : PhaseSpace d l → ℝ}
    (hf : IsVelFPRegular f) (u : EuclideanSpace ℝ (Fin d)) (σ : ℝ) (p q : ℕ) (hp : p ≤ 2)
    (hq : q ≤ 2) (hw : Continuous w) (hbd : ∀ z : PhaseSpace d l, |w z| ≤ ‖z.1‖ ^ p * ‖z.2‖ ^ q) :
    Integrable (fun z ↦ w z * fpVelOp u σ f z) :=
  (integral_finset_sum_aux Finset.univ fun i _ ↦
    hf.integrable_weight_mul_flux_deriv u σ i p q hp hq hw hbd).1.congr
      (Filter.Eventually.of_forall fun z ↦ by simp [fpVelOp_def, Finset.mul_sum])

private lemma IsEtaFPRegular.integrable_fpEtaOp_weight {d l : ℕ} {f w : PhaseSpace d l → ℝ}
    (hf : IsEtaFPRegular f) (σ : ℝ) (p q : ℕ) (hp : p ≤ 2) (hq : q ≤ 2) (hw : Continuous w)
    (hbd : ∀ z : PhaseSpace d l, |w z| ≤ ‖z.1‖ ^ p * ‖z.2‖ ^ q) :
    Integrable (fun z ↦ w z * fpEtaOp σ f z) :=
  (integral_finset_sum_aux Finset.univ fun j _ ↦
    hf.integrable_weight_mul_flux_deriv σ j p q hp hq hw hbd).1.congr
      (Filter.Eventually.of_forall fun z ↦ by simp [fpEtaOp_def, Finset.mul_sum])

private lemma IsVelFPRegular.integrable_fpVelOp {d l : ℕ} (u : EuclideanSpace ℝ (Fin d)) (σ : ℝ)
    {f : PhaseSpace d l → ℝ} (hf : IsVelFPRegular f) : Integrable (fpVelOp u σ f) := by
  simpa using hf.integrable_fpVelOp_weight u σ 0 0 (w := fun _ ↦ 1) (by decide) (by decide)
    continuous_const (fun _ ↦ by simp)

private lemma IsEtaFPRegular.integrable_fpEtaOp {d l : ℕ} (σ : ℝ)
    {f : PhaseSpace d l → ℝ} (hf : IsEtaFPRegular f) : Integrable (fpEtaOp σ f) := by
  simpa using hf.integrable_fpEtaOp_weight σ 0 0 (w := fun _ ↦ 1) (by decide) (by decide)
    continuous_const (fun _ ↦ by simp)

/-- Mass conservation for the velocity Fokker–Planck operator: `∫ fpVelOp u σ f = 0`. -/
theorem integral_fpVelOp_eq_zero {d l : ℕ} (u : EuclideanSpace ℝ (Fin d)) (σ : ℝ)
    {f : PhaseSpace d l → ℝ} (hf : IsVelFPRegular f) :
    ∫ z, fpVelOp u σ f z = 0 := by
  simpa [coordDerivVel_const] using hf.integral_mul_fpVelOp u σ 0 0 (w := fun _ ↦ 1) (by decide)
    (by decide) continuous_const (fun _ ↦ differentiableAt_const _) (fun _ ↦ by simp)
    (fun i ↦ by simp [coordDerivVel_const])

/-- Mass conservation for the internal-energy Fokker–Planck operator: `∫ fpEtaOp σ f = 0`. -/
theorem integral_fpEtaOp_eq_zero {d l : ℕ} (σ : ℝ) {f : PhaseSpace d l → ℝ}
    (hf : IsEtaFPRegular f) :
    ∫ z, fpEtaOp σ f z = 0 := by
  simpa [coordDerivEta_const] using hf.integral_mul_fpEtaOp σ 0 0 (w := fun _ ↦ 1) (by decide)
    (by decide) continuous_const (fun _ ↦ differentiableAt_const _) (fun _ ↦ by simp)
    (fun j ↦ by simp [coordDerivEta_const])

/-- Velocity first-moment relaxation: `∫ fpVelOp u σ f z • z.1 = (∫ f) • u - ∫ f z • z.1`. -/
theorem integral_vel_smul_fpVelOp {d l : ℕ} (u : EuclideanSpace ℝ (Fin d)) (σ : ℝ)
    {f : PhaseSpace d l → ℝ} (hf : IsVelFPRegular f) :
    ∫ z, fpVelOp u σ f z • z.1 = (∫ z, f z) • u - ∫ z, f z • z.1 := by
  have hf_smul : Integrable (fun z ↦ f z • z.1) := integrable_smul_vel_of_norm hf.integrable_base
    (by simpa using hf.integrable_mul 1 0 (by decide) (by decide))
  have hfp_smul : Integrable (fun z ↦ fpVelOp u σ f z • z.1) :=
    integrable_smul_vel_of_norm (hf.integrable_fpVelOp u σ) (by
      simpa using hf.integrable_fpVelOp_weight u σ 1 0 (w := fun z ↦ ‖z.1‖) (by decide)
        (by decide) (by fun_prop) (fun z ↦ by simp [abs_of_nonneg (norm_nonneg _)]))
  ext k
  have hL := (EuclideanSpace.proj (𝕜 := ℝ) k).integral_comp_comm hfp_smul
  have hR := (EuclideanSpace.proj (𝕜 := ℝ) k).integral_comp_comm hf_smul
  simp only [PiLp.proj_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hL hR ⊢
  rw [← hL, ← hR, show (fun z : PhaseSpace d l ↦ fpVelOp u σ f z * z.1 k) =
      fun z ↦ z.1 k * fpVelOp u σ f z from funext fun _ ↦ mul_comm _ _]
  rw [hf.integral_mul_fpVelOp u σ 1 0 (w := fun z ↦ z.1 k) (by decide) (by decide)
    (by fun_prop) (fun _ ↦ (EuclideanSpace.proj (𝕜 := ℝ) k).differentiableAt)
    (fun z ↦ by simpa using coord_abs_le_vel z k) fun i ↦ by
      have hf1 := hf.integrable_weight_mul_flux u σ i 0 0 (w := fun _ ↦ 1) (by decide) (by decide)
        continuous_const fun _ ↦ by simp
      by_cases hik : i = k
      · subst hik; simpa [coordDerivVel_coord] using hf1
      · simp [coordDerivVel_coord, hik]]
  have hcol : (-∑ i : Fin d, ∫ z : PhaseSpace d l, coordDerivVel (fun w ↦ w.1 k) i z *
      ((z.1 i - u i) * f z + σ * coordDerivVel f i z)) =
      -∫ z : PhaseSpace d l, ((z.1 k - u k) * f z + σ * coordDerivVel f k z) := by
    have hs : ∀ i : Fin d, ∫ z : PhaseSpace d l, coordDerivVel (fun w ↦ w.1 k) i z *
        ((z.1 i - u i) * f z + σ * coordDerivVel f i z) =
        if i = k then ∫ z, (z.1 i - u i) * f z + σ * coordDerivVel f i z else 0 := fun i ↦ by
      by_cases hik : i = k <;> simp [coordDerivVel_coord, hik]
    simp_rw [hs, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have h1 := hf.integrable_vel_coord k
  have h2 := hf.integrable_base.const_mul (u k)
  have h3 := (hf.integrable_deriv_base k).const_mul σ
  have hadd := integral_add (h1.sub h2) h3
  have hsub := integral_sub h1 h2
  dsimp only [Pi.add_apply, Pi.sub_apply] at hadd hsub
  rw [hcol, show (fun z : PhaseSpace d l ↦ (z.1 k - u k) * f z + σ * coordDerivVel f k z) =
      fun z ↦ (z.1 k * f z - u k * f z) + σ * coordDerivVel f k z from funext fun _ ↦ by ring,
    hadd, hsub, integral_const_mul, integral_const_mul,
    integral_coordDerivVel_eq_zero k hf.integrable_base (hf.integrable_deriv_base k) hf.diffVel,
    mul_zero, add_zero, integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ mul_comm _ _)]
  ring

/-- Cross velocity first moment under `fpEtaOp` vanishes: `∫ fpEtaOp σ f z • z.1 = 0`. -/
theorem integral_vel_smul_fpEtaOp {d l : ℕ} (σ : ℝ) {f : PhaseSpace d l → ℝ}
    (hf : IsEtaFPRegular f) : ∫ z, fpEtaOp σ f z • z.1 = 0 := by
  have hfp : Integrable (fun z ↦ fpEtaOp σ f z • z.1) :=
    integrable_smul_vel_of_norm (hf.integrable_fpEtaOp σ) (by
      simpa using hf.integrable_fpEtaOp_weight σ 1 0 (w := fun z ↦ ‖z.1‖) (by decide)
        (by decide) (by fun_prop) (fun z ↦ by simp [abs_of_nonneg (norm_nonneg _)]))
  ext k
  have hL := (EuclideanSpace.proj (𝕜 := ℝ) k).integral_comp_comm hfp
  simp only [PiLp.proj_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] at hL ⊢
  rw [← hL, show (fun z : PhaseSpace d l ↦ fpEtaOp σ f z * z.1 k) =
      fun z ↦ z.1 k * fpEtaOp σ f z from funext fun _ ↦ mul_comm _ _]
  simpa [coordDerivEta_fst (fun v : EuclideanSpace ℝ (Fin d) ↦ v k)] using
    hf.integral_mul_fpEtaOp σ 1 0 (w := fun z ↦ z.1 k) (by decide) (by decide) (by fun_prop)
      (fun z ↦ differentiableAt_const (c := z.1 k)) (fun z ↦ by simpa using coord_abs_le_vel z k)
      (fun j ↦ by simp [coordDerivEta_fst (fun v : EuclideanSpace ℝ (Fin d) ↦ v k)])

/-- Cross internal first moment under `fpVelOp` vanishes: `∫ fpVelOp u σ f z • z.2 = 0`. -/
theorem integral_eta_smul_fpVelOp {d l : ℕ} (u : EuclideanSpace ℝ (Fin d)) (σ : ℝ)
    {f : PhaseSpace d l → ℝ} (hf : IsVelFPRegular f) : ∫ z, fpVelOp u σ f z • z.2 = 0 := by
  have hfp : Integrable (fun z ↦ fpVelOp u σ f z • z.2) :=
    integrable_smul_eta_of_norm (hf.integrable_fpVelOp u σ) (by
      simpa using hf.integrable_fpVelOp_weight u σ 0 1 (w := fun z ↦ ‖z.2‖) (by decide)
        (by decide) (by fun_prop) (fun z ↦ by simp [abs_of_nonneg (norm_nonneg _)]))
  ext k
  have hL := (EuclideanSpace.proj (𝕜 := ℝ) k).integral_comp_comm hfp
  simp only [PiLp.proj_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] at hL ⊢
  rw [← hL, show (fun z : PhaseSpace d l ↦ fpVelOp u σ f z * z.2 k) =
      fun z ↦ z.2 k * fpVelOp u σ f z from funext fun _ ↦ mul_comm _ _]
  simpa [coordDerivVel_snd (fun η : EuclideanSpace ℝ (Fin l) ↦ η k)] using
    hf.integral_mul_fpVelOp u σ 0 1 (w := fun z ↦ z.2 k) (by decide) (by decide) (by fun_prop)
      (fun z ↦ differentiableAt_const (c := z.2 k)) (fun z ↦ by simpa using coord_abs_le_eta z k)
      (fun i ↦ by simp [coordDerivVel_snd (fun η : EuclideanSpace ℝ (Fin l) ↦ η k)])

/-- Internal first-moment relaxation: `∫ fpEtaOp σ f z • z.2 = -∫ f z • z.2`. -/
theorem integral_eta_smul_fpEtaOp {d l : ℕ} (σ : ℝ) {f : PhaseSpace d l → ℝ}
    (hf : IsEtaFPRegular f) : ∫ z, fpEtaOp σ f z • z.2 = -∫ z, f z • z.2 := by
  have hf_int : Integrable (fun z ↦ f z • z.2) := integrable_smul_eta_of_norm hf.integrable_base
    (by simpa using hf.integrable_mul 0 1 (by decide) (by decide))
  have hfp : Integrable (fun z ↦ fpEtaOp σ f z • z.2) :=
    integrable_smul_eta_of_norm (hf.integrable_fpEtaOp σ) (by
      simpa using hf.integrable_fpEtaOp_weight σ 0 1 (w := fun z ↦ ‖z.2‖) (by decide)
        (by decide) (by fun_prop) (fun z ↦ by simp [abs_of_nonneg (norm_nonneg _)]))
  ext k
  have hL := (EuclideanSpace.proj (𝕜 := ℝ) k).integral_comp_comm hfp
  have hR := (EuclideanSpace.proj (𝕜 := ℝ) k).integral_comp_comm hf_int
  simp only [PiLp.proj_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul] at hL hR ⊢
  rw [← hL, ← hR, show (fun z : PhaseSpace d l ↦ fpEtaOp σ f z * z.2 k) =
      fun z ↦ z.2 k * fpEtaOp σ f z from funext fun _ ↦ mul_comm _ _]
  rw [hf.integral_mul_fpEtaOp σ 0 1 (w := fun z ↦ z.2 k) (by decide) (by decide)
    (by fun_prop) (fun _ ↦ (EuclideanSpace.proj (𝕜 := ℝ) k).differentiableAt)
    (fun z ↦ by simpa using coord_abs_le_eta z k) fun j ↦ by
      have hf1 := hf.integrable_weight_mul_flux σ j 0 0 (w := fun _ ↦ 1) (by decide) (by decide)
        continuous_const fun _ ↦ by simp
      by_cases hjk : j = k
      · subst hjk; simpa [coordDerivEta_coord] using hf1
      · simp [coordDerivEta_coord, hjk]]
  have hcol : (-∑ j : Fin l, ∫ z : PhaseSpace d l, coordDerivEta (fun w ↦ w.2 k) j z *
      (z.2 j * f z + σ * coordDerivEta f j z)) =
      -∫ z : PhaseSpace d l, (z.2 k * f z + σ * coordDerivEta f k z) := by
    have hs : ∀ j : Fin l, ∫ z : PhaseSpace d l, coordDerivEta (fun w ↦ w.2 k) j z *
        (z.2 j * f z + σ * coordDerivEta f j z) =
        if j = k then ∫ z, z.2 j * f z + σ * coordDerivEta f j z else 0 := fun j ↦ by
      by_cases hjk : j = k <;> simp [coordDerivEta_coord, hjk]
    simp_rw [hs, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [hcol, integral_add (hf.integrable_eta_coord k) ((hf.integrable_deriv_base k).const_mul σ),
    integral_const_mul,
    integral_coordDerivEta_eq_zero k hf.integrable_base (hf.integrable_deriv_base k) hf.diffEta,
    mul_zero, add_zero, integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ mul_comm _ _)]

/-- Unscaled velocity quadratic energy moment of `fpVelOp`. -/
theorem integral_norm_sq_vel_mul_fpVelOp {d l : ℕ} (u : EuclideanSpace ℝ (Fin d)) (σ : ℝ)
    {f : PhaseSpace d l → ℝ} (hf : IsVelFPRegular f) :
    ∫ z, ‖z.1‖ ^ 2 * fpVelOp u σ f z =
      2 * ⟪u, ∫ z, f z • z.1⟫ - 2 * (∫ z, ‖z.1‖ ^ 2 * f z) + 2 * (d : ℝ) * σ * ∫ z, f z := by
  have hf_smul : Integrable (fun z ↦ f z • z.1) := integrable_smul_vel_of_norm hf.integrable_base
    (by simpa using hf.integrable_mul 1 0 (by decide) (by decide))
  have hd_int : ∀ i : Fin d, Integrable (fun z : PhaseSpace d l ↦
      coordDerivVel (fun w ↦ ‖w.1‖ ^ 2) i z * ((z.1 i - u i) * f z + σ * coordDerivVel f i z)) :=
    fun i ↦ by
      simpa [coordDerivVel_norm_sq, mul_assoc] using
        (hf.integrable_weight_mul_flux u σ i 1 0 (w := fun z ↦ z.1 i) (by decide) (by decide)
          (by fun_prop) (fun z ↦ by simpa using coord_abs_le_vel z i)).const_mul 2
  rw [hf.integral_mul_fpVelOp u σ 2 0 (w := fun z ↦ ‖z.1‖ ^ 2) (by decide) (by decide)
    (by fun_prop) (fun z ↦ (hasFDerivAt_norm_sq z.1).differentiableAt) (fun z ↦ by simp) hd_int]
  have hsq1 := hf.integrable_vel_coord_sq
  have hz1 := hf.integrable_vel_coord
  have hd1 : ∀ i : Fin d, Integrable (fun z : PhaseSpace d l ↦ z.1 i * coordDerivVel f i z) :=
    fun i ↦ by
      simpa using integrable_vel_coord_mul i 0 0 (hf.integrable_deriv_base i)
        (by simpa using hf.integrable_deriv i 1 0 (by decide) (by decide))
  have hibp : ∀ i : Fin d, -∫ z : PhaseSpace d l, coordDerivVel (fun w ↦ ‖w.1‖ ^ 2) i z *
      ((z.1 i - u i) * f z + σ * coordDerivVel f i z) =
      2 * (u i * ∫ z, z.1 i * f z) - 2 * (∫ z, z.1 i ^ 2 * f z) + 2 * σ * ∫ z, f z := fun i ↦ by
    have hibp2 := integral_mul_coordDerivVel_eq_neg (f := fun w : PhaseSpace d l ↦ w.1 i) (g := f) i
      (by simpa [coordDerivVel_coord] using hf.integrable_base) (hd1 i) (hz1 i)
      (fun _ ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt) hf.diffVel
    have h12 : Integrable (fun z : PhaseSpace d l ↦ (z.1 i ^ 2 - u i * z.1 i) * f z) :=
      ((hsq1 i).sub ((hz1 i).const_mul (u i))).congr
        (Filter.Eventually.of_forall fun _ ↦ by dsimp only [Pi.sub_apply]; ring)
    have hsplit : (fun z : PhaseSpace d l ↦ coordDerivVel (fun w ↦ ‖w.1‖ ^ 2) i z *
        ((z.1 i - u i) * f z + σ * coordDerivVel f i z)) = fun z ↦
        2 * ((z.1 i ^ 2 - u i * z.1 i) * f z) + (2 * σ) * (z.1 i * coordDerivVel f i z) := by
      funext z; rw [coordDerivVel_norm_sq]; ring
    rw [hsplit, integral_add (h12.const_mul 2) ((hd1 i).const_mul (2 * σ)), integral_const_mul,
      integral_const_mul, show (fun z : PhaseSpace d l ↦ (z.1 i ^ 2 - u i * z.1 i) * f z) =
        fun z ↦ z.1 i ^ 2 * f z - u i * (z.1 i * f z) from funext fun _ ↦ by ring,
      integral_sub (hsq1 i) ((hz1 i).const_mul (u i)), integral_const_mul]
    simp only [coordDerivVel_coord, ite_true, one_mul] at hibp2; rw [hibp2]; ring
  rw [← Finset.sum_neg_distrib]
  simp_rw [hibp, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  have hinn : ⟪u, ∫ z, f z • z.1⟫ = ∑ i : Fin d, u i * ∫ z, z.1 i * f z := by
    rw [← innerSL_apply_apply (𝕜 := ℝ) u _, ← (innerSL ℝ u).integral_comp_comm hf_smul]
    simp_rw [innerSL_apply_apply, inner_smul_right, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial, dotProduct, Finset.mul_sum]
    have hzu : ∀ i ∈ Finset.univ, Integrable (fun z : PhaseSpace d l ↦ f z * (z.1 i * u i)) :=
      fun i _ ↦ ((hz1 i).const_mul (u i)).congr (Filter.Eventually.of_forall fun _ ↦ by
        dsimp only; ring)
    rw [(integral_finset_sum_aux Finset.univ hzu).2]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show (fun z : PhaseSpace d l ↦ f z * (z.1 i * u i)) = fun z ↦ u i * (z.1 i * f z) from
      funext fun _ ↦ by ring, integral_const_mul]
  have hsq_sum : ∫ z : PhaseSpace d l, ‖z.1‖ ^ 2 * f z = ∑ i : Fin d, ∫ z, z.1 i ^ 2 * f z := by
    rw [← (integral_finset_sum_aux Finset.univ fun i _ ↦ hsq1 i).2]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    dsimp only; rw [EuclideanSpace.norm_sq_eq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq_abs]
  rw [hinn, hsq_sum]; ring

/-- Translational kinetic-energy moment of `fpVelOp` with diffusion coefficient `Λ / m`. -/
theorem integral_vel_norm_sq_mul_fpVelOp {d l : ℕ} {m : ℝ} (hm : m ≠ 0)
    (u : EuclideanSpace ℝ (Fin d)) (Λ : ℝ) {f : PhaseSpace d l → ℝ} (hf : IsVelFPRegular f) :
    ∫ z, (m / 2) * ‖z.1‖ ^ 2 * fpVelOp u (Λ / m) f z =
      m * ⟪u, ∫ z, f z • z.1⟫ - m * (∫ z, ‖z.1‖ ^ 2 * f z) + (d : ℝ) * Λ * ∫ z, f z := by
  rw [show (fun z : PhaseSpace d l ↦ (m / 2) * ‖z.1‖ ^ 2 * fpVelOp u (Λ / m) f z) =
      fun z ↦ (m / 2) * (‖z.1‖ ^ 2 * fpVelOp u (Λ / m) f z) from funext fun _ ↦ mul_assoc _ _ _,
    integral_const_mul, integral_norm_sq_vel_mul_fpVelOp u (Λ / m) hf]
  field_simp [hm]

/-- Centered rewrite of the translational kinetic-energy moment of `fpVelOp`. -/
theorem integral_vel_norm_sq_mul_fpVelOp_centered {d l : ℕ} {m n Λ T_t : ℝ} (hm : m ≠ 0)
    (u u_f : EuclideanSpace ℝ (Fin d)) {f : PhaseSpace d l → ℝ} (hf : IsVelFPRegular f)
    (hn : ∫ z, f z = n) (hu : ∫ z, f z • z.1 = n • u_f)
    (hTt : ∫ z, m * ‖z.1 - u_f‖ ^ 2 * f z = (d : ℝ) * n * T_t) :
    ∫ z, (m / 2) * ‖z.1‖ ^ 2 * fpVelOp u (Λ / m) f z =
      m * n * ⟪u_f, u - u_f⟫ + (d : ℝ) * n * (Λ - T_t) := by
  have hf_smul : Integrable (fun z ↦ f z • z.1) := integrable_smul_vel_of_norm hf.integrable_base
    (by simpa using hf.integrable_mul 1 0 (by decide) (by decide))
  have h1 : Integrable (fun z : PhaseSpace d l ↦ ‖z.1‖ ^ 2 * f z) := by
    simpa using hf.integrable_mul 2 0 (by decide) (by decide)
  have h2 : Integrable (fun z : PhaseSpace d l ↦ 2 * ⟪u_f, f z • z.1⟫) :=
    (((innerSL ℝ u_f).integrable_comp hf_smul).const_mul 2).congr
      (Filter.Eventually.of_forall fun _ ↦ by dsimp only; rw [innerSL_apply_apply])
  have h3 := hf.integrable_base.const_mul (‖u_f‖ ^ 2)
  have hpt : (fun z : PhaseSpace d l ↦ m * ‖z.1 - u_f‖ ^ 2 * f z) =
      fun z ↦ m * (‖z.1‖ ^ 2 * f z - 2 * ⟪u_f, f z • z.1⟫ + ‖u_f‖ ^ 2 * f z) := funext fun _ ↦ by
    rw [norm_sub_sq_real, inner_smul_right, real_inner_comm]; ring
  have hadd := integral_add (h1.sub h2) h3
  have hsub := integral_sub h1 h2
  dsimp only [Pi.add_apply, Pi.sub_apply] at hadd hsub
  have hsplit : ∫ z, m * ‖z.1 - u_f‖ ^ 2 * f z =
      m * ((∫ z, ‖z.1‖ ^ 2 * f z) - 2 * ⟪u_f, ∫ z, f z • z.1⟫ + ‖u_f‖ ^ 2 * ∫ z, f z) := by
    rw [hpt, integral_const_mul, hadd, hsub, integral_const_mul,
      ← innerSL_apply_apply (𝕜 := ℝ) u_f _, ((innerSL ℝ u_f).integral_comp_comm hf_smul).symm,
      integral_const_mul]; rfl
  rw [hsplit, hn, hu, inner_smul_right, real_inner_self_eq_norm_sq] at hTt
  have hnorm_sq : m * (∫ z, ‖z.1‖ ^ 2 * f z) = (d : ℝ) * n * T_t + m * n * ‖u_f‖ ^ 2 := by
    linarith
  have hmain := integral_vel_norm_sq_mul_fpVelOp hm u Λ hf
  rw [hn, hu] at hmain
  rw [hmain, inner_smul_right, inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm u u_f]
  linarith

/-- Internal quadratic energy moment under `fpVelOp` vanishes: `∫ ‖η‖² fpVelOp u σ f = 0`. -/
theorem integral_eta_norm_sq_mul_fpVelOp {d l : ℕ} (u : EuclideanSpace ℝ (Fin d)) (σ : ℝ)
    {f : PhaseSpace d l → ℝ} (hf : IsVelFPRegular f) :
    ∫ z, ‖z.2‖ ^ 2 * fpVelOp u σ f z = 0 := by
  have h := hf.integral_mul_fpVelOp u σ 0 2 (w := fun z ↦ ‖z.2‖ ^ 2) (by decide) (by decide)
    (by fun_prop) (fun z ↦ differentiableAt_const (c := ‖z.2‖ ^ 2)) (fun _ ↦ by simp)
    (fun _ ↦ by simp [coordDerivVel_snd (fun η : EuclideanSpace ℝ (Fin l) ↦ ‖η‖ ^ 2)])
  simpa [coordDerivVel_snd (fun η : EuclideanSpace ℝ (Fin l) ↦ ‖η‖ ^ 2)] using h

/-- Translational quadratic energy moment under `fpEtaOp` vanishes: `∫ ‖v‖² fpEtaOp σ f = 0`. -/
theorem integral_vel_norm_sq_mul_fpEtaOp {d l : ℕ} (σ : ℝ) {f : PhaseSpace d l → ℝ}
    (hf : IsEtaFPRegular f) :
    ∫ z, ‖z.1‖ ^ 2 * fpEtaOp σ f z = 0 := by
  have h := hf.integral_mul_fpEtaOp σ 2 0 (w := fun z ↦ ‖z.1‖ ^ 2) (by decide) (by decide)
    (by fun_prop) (fun z ↦ differentiableAt_const (c := ‖z.1‖ ^ 2)) (fun _ ↦ by simp)
    (fun _ ↦ by simp [coordDerivEta_fst (fun v : EuclideanSpace ℝ (Fin d) ↦ ‖v‖ ^ 2)])
  simpa [coordDerivEta_fst (fun v : EuclideanSpace ℝ (Fin d) ↦ ‖v‖ ^ 2)] using h

/-- Unscaled internal quadratic energy moment of `fpEtaOp`. -/
theorem integral_norm_sq_eta_mul_fpEtaOp {d l : ℕ} (σ : ℝ) {f : PhaseSpace d l → ℝ}
    (hf : IsEtaFPRegular f) :
    ∫ z, ‖z.2‖ ^ 2 * fpEtaOp σ f z =
      2 * ((l : ℝ) * σ * (∫ z, f z) - ∫ z, ‖z.2‖ ^ 2 * f z) := by
  have hd_int : ∀ j : Fin l, Integrable (fun z : PhaseSpace d l ↦
      coordDerivEta (fun w ↦ ‖w.2‖ ^ 2) j z * (z.2 j * f z + σ * coordDerivEta f j z)) :=
    fun j ↦ by
      simpa [coordDerivEta_norm_sq, mul_assoc] using
        (hf.integrable_weight_mul_flux σ j 0 1 (w := fun z ↦ z.2 j) (by decide) (by decide)
          (by fun_prop) (fun z ↦ by simpa using coord_abs_le_eta z j)).const_mul 2
  rw [hf.integral_mul_fpEtaOp σ 0 2 (w := fun z ↦ ‖z.2‖ ^ 2) (by decide) (by decide)
    (by fun_prop) (fun z ↦ (hasFDerivAt_norm_sq z.2).differentiableAt) (fun z ↦ by simp) hd_int]
  have hsq1 := hf.integrable_eta_coord_sq
  have hz1 := hf.integrable_eta_coord
  have hd1 : ∀ j : Fin l, Integrable (fun z : PhaseSpace d l ↦ z.2 j * coordDerivEta f j z) :=
    fun j ↦ by
      simpa using integrable_eta_coord_mul j 0 0 (hf.integrable_deriv_base j)
        (by simpa using hf.integrable_deriv j 0 1 (by decide) (by decide))
  have hibp : ∀ j : Fin l, -∫ z : PhaseSpace d l, coordDerivEta (fun w ↦ ‖w.2‖ ^ 2) j z *
      (z.2 j * f z + σ * coordDerivEta f j z) =
      2 * σ * (∫ z, f z) - 2 * ∫ z, z.2 j ^ 2 * f z := fun j ↦ by
    have hibp2 := integral_mul_coordDerivEta_eq_neg (f := fun w : PhaseSpace d l ↦ w.2 j) (g := f) j
      (by simpa [coordDerivEta_coord] using hf.integrable_base) (hd1 j) (hz1 j)
      (fun _ ↦ (EuclideanSpace.proj (𝕜 := ℝ) j).differentiableAt) hf.diffEta
    have hsplit : (fun z : PhaseSpace d l ↦ coordDerivEta (fun w ↦ ‖w.2‖ ^ 2) j z *
        (z.2 j * f z + σ * coordDerivEta f j z)) =
        fun z ↦ 2 * (z.2 j ^ 2 * f z) + (2 * σ) * (z.2 j * coordDerivEta f j z) := by
      funext z; rw [coordDerivEta_norm_sq]; ring
    rw [hsplit, integral_add ((hsq1 j).const_mul 2) ((hd1 j).const_mul (2 * σ)),
      integral_const_mul, integral_const_mul]
    simp only [coordDerivEta_coord, ite_true, one_mul] at hibp2; rw [hibp2]; ring
  rw [← Finset.sum_neg_distrib]
  simp_rw [hibp, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum]
  have hsq_sum : ∫ z : PhaseSpace d l, ‖z.2‖ ^ 2 * f z = ∑ j : Fin l, ∫ z, z.2 j ^ 2 * f z := by
    rw [← (integral_finset_sum_aux Finset.univ fun j _ ↦ hsq1 j).2]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    dsimp only; rw [EuclideanSpace.norm_sq_eq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [Real.norm_eq_abs, sq_abs]
  rw [hsq_sum]; ring

/-- Internal-energy moment of `fpEtaOp` with diffusion coefficient `Θ / m`. -/
theorem integral_eta_norm_sq_mul_fpEtaOp {d l : ℕ} {m : ℝ} (hm : m ≠ 0) (Θ : ℝ)
    {f : PhaseSpace d l → ℝ} (hf : IsEtaFPRegular f) :
    ∫ z, (m / 2) * ‖z.2‖ ^ 2 * fpEtaOp (Θ / m) f z =
      (l : ℝ) * Θ * (∫ z, f z) - m * ∫ z, ‖z.2‖ ^ 2 * f z := by
  rw [show (fun z : PhaseSpace d l ↦ (m / 2) * ‖z.2‖ ^ 2 * fpEtaOp (Θ / m) f z) =
      fun z ↦ (m / 2) * (‖z.2‖ ^ 2 * fpEtaOp (Θ / m) f z) from funext fun _ ↦ mul_assoc _ _ _,
    integral_const_mul, integral_norm_sq_eta_mul_fpEtaOp (Θ / m) hf]
  field_simp [hm]

/-- Maxwellian specialization of `integral_fpVelOp_eq_zero`. -/
theorem integral_fpVelOp_maxwellian {d l : ℕ} (n : ℝ) {m : ℝ} (hm : 0 < m)
    (u u' : EuclideanSpace ℝ (Fin d)) (σ : ℝ) {Λ' Θ' : ℝ} (hΛ' : 0 < Λ')
    (hΘ' : l = 0 ∨ 0 < Θ') :
    ∫ z, fpVelOp u σ (maxwellian d l n m u' Λ' Θ') z = 0 :=
  integral_fpVelOp_eq_zero u σ (isVelFPRegular_maxwellian n hm u' hΛ' hΘ')

/-- Maxwellian specialization of `integral_fpEtaOp_eq_zero`. -/
theorem integral_fpEtaOp_maxwellian {d l : ℕ} (n : ℝ) {m : ℝ} (hm : 0 < m)
    (u' : EuclideanSpace ℝ (Fin d)) (σ : ℝ) {Λ' Θ' : ℝ} (hΛ' : 0 < Λ')
    (hΘ' : l = 0 ∨ 0 < Θ') :
    ∫ z, fpEtaOp σ (maxwellian d l n m u' Λ' Θ') z = 0 :=
  integral_fpEtaOp_eq_zero σ (isEtaFPRegular_maxwellian n hm u' hΛ' hΘ')

/-- Maxwellian velocity first-moment relaxation under `fpVelOp`. -/
theorem integral_vel_smul_fpVelOp_maxwellian {d l : ℕ} (n : ℝ) {m : ℝ} (hm : 0 < m)
    (u u' : EuclideanSpace ℝ (Fin d)) (σ : ℝ) {Λ' Θ' : ℝ} (hΛ' : 0 < Λ')
    (hΘ' : l = 0 ∨ 0 < Θ') :
    ∫ z, fpVelOp u σ (maxwellian d l n m u' Λ' Θ') z • z.1 = n • (u - u') := by
  rw [integral_vel_smul_fpVelOp u σ (isVelFPRegular_maxwellian n hm u' hΛ' hΘ'),
    integral_maxwellian n hm u' hΛ' hΘ', integral_vel_smul_maxwellian n hm u' hΛ' hΘ', smul_sub]

/-- Maxwellian internal first moment under `fpEtaOp` vanishes. -/
theorem integral_eta_smul_fpEtaOp_maxwellian {d l : ℕ} (n : ℝ) {m : ℝ} (hm : 0 < m)
    (u' : EuclideanSpace ℝ (Fin d)) (σ : ℝ) {Λ' Θ' : ℝ} (hΛ' : 0 < Λ')
    (hΘ' : l = 0 ∨ 0 < Θ') :
    ∫ z, fpEtaOp σ (maxwellian d l n m u' Λ' Θ') z • z.2 = 0 := by
  rw [integral_eta_smul_fpEtaOp σ (isEtaFPRegular_maxwellian n hm u' hΛ' hΘ'),
    integral_eta_smul_maxwellian n hm u' Λ' hΘ', neg_zero]

/-- Maxwellian translational energy relaxation under `fpVelOp`. -/
theorem integral_vel_norm_sq_mul_fpVelOp_maxwellian {d l : ℕ} (n : ℝ) {m : ℝ} (hm : 0 < m)
    (u u' : EuclideanSpace ℝ (Fin d)) (Λ : ℝ) {Λ' Θ' : ℝ} (hΛ' : 0 < Λ')
    (hΘ' : l = 0 ∨ 0 < Θ') :
    ∫ z, (m / 2) * ‖z.1‖ ^ 2 * fpVelOp u (Λ / m) (maxwellian d l n m u' Λ' Θ') z =
      m * n * ⟪u', u - u'⟫ + (d : ℝ) * n * (Λ - Λ') :=
  integral_vel_norm_sq_mul_fpVelOp_centered hm.ne' u u'
    (isVelFPRegular_maxwellian n hm u' hΛ' hΘ') (integral_maxwellian n hm u' hΛ' hΘ')
    (integral_vel_smul_maxwellian n hm u' hΛ' hΘ')
    (integral_vel_sub_norm_sq_mul_maxwellian n hm u' hΛ' hΘ')

/-- Maxwellian internal-energy relaxation under `fpEtaOp`. -/
theorem integral_eta_norm_sq_mul_fpEtaOp_maxwellian {d l : ℕ} (n : ℝ) {m : ℝ} (hm : 0 < m)
    (u' : EuclideanSpace ℝ (Fin d)) (Θ : ℝ) {Λ' Θ' : ℝ} (hΛ' : 0 < Λ')
    (hΘ' : l = 0 ∨ 0 < Θ') :
    ∫ z, (m / 2) * ‖z.2‖ ^ 2 * fpEtaOp (Θ / m) (maxwellian d l n m u' Λ' Θ') z =
      (l : ℝ) * n * (Θ - Θ') := by
  rw [integral_eta_norm_sq_mul_fpEtaOp hm.ne' Θ (isEtaFPRegular_maxwellian n hm u' hΛ' hΘ'),
    integral_maxwellian n hm u' hΛ' hΘ']
  have h2 := integral_eta_norm_sq_mul_maxwellian n hm u' hΛ' hΘ'
  rw [integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ mul_assoc _ _ _),
    integral_const_mul] at h2
  rw [h2]; ring

end Moments

end KineticTheory
