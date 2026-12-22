/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.HardySpace.CanonicalFactorization
public import Mathlib.Analysis.InnerProductSpace.ProdL2

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.InfiniteSum.Module

/-!
# The Analytic Hardy–Sobolev Space $\mathcal{S}^2(\mathbb{D})$ and Complex Volterra Operator

This module develops the complex Volterra operator on `TauCeti.HardySpace` ($H^2(\mathbb{D})$)
and constructs the analytic Hardy–Sobolev Hilbert space
$\mathcal{S}^2(\mathbb{D}) = \{f \in \mathrm{Hol}(\mathbb{D}) : Df \in H^2(\mathbb{D})\}$ with
its exact Hilbert inner product and norm
$\|f\|_{\mathcal{S}^2}^2 = \|f\|_{H^2}^2 + \|Df\|_{H^2}^2$. The Banach-algebra embedding into
$A(\mathbb{D}) \subseteq H^\infty(\mathbb{D})$, polynomial density, zero-at-origin ideal
$\mathcal{S}_0^2(\mathbb{D})$, and Volterra similarity theorem are built on top of this core
in `PaperLib.Analysis.Complex.HardySobolev.Algebra`.

## Main declarations

* `PaperLib.HardySpace.volterraOp`, `PaperLib.HardySpace.hardyBasis_repr_volterraOp_zero`,
  `PaperLib.HardySpace.hardyBasis_repr_volterraOp_succ`,
  `PaperLib.HardySpace.volterraOp_hardyBasis`,
  `PaperLib.HardySpace.norm_volterraOp_apply_le`, `PaperLib.HardySpace.norm_volterraOp`,
  `PaperLib.HardySpace.volterraOp_injective`, `PaperLib.HardySpace.volterraOp_diskFunction_zero`,
  `PaperLib.HardySpace.volterraOp_diskFunction_eq_integral`,
  `PaperLib.HardySpace.hasDerivAt_volterraOp_diskFunction`,
  `PaperLib.HardySpace.eq_const_add_volterraOp_of_deriv_eq`:
  the complex Volterra operator $(\mathcal{V} f)(z) = \int_0^z f(w)\,dw$ on $H^2(\mathbb{D})$.
* `PaperLib.Complex.HardySobolevSpace`,
  `PaperLib.Complex.HardySobolevSpace.instInnerProductSpace`,
  `PaperLib.Complex.HardySobolevSpace.instCompleteSpace`,
  `PaperLib.Complex.HardySobolevSpace.inner_eq`,
  `PaperLib.Complex.HardySobolevSpace.norm_sq_eq`,
  `PaperLib.Complex.HardySobolevSpace.ofZeroDeriv`,
  `PaperLib.Complex.HardySobolevSpace.monomial`,
  `PaperLib.Complex.HardySobolevSpace.norm_monomial_sq`,
  `PaperLib.Complex.HardySobolevSpace.toHardyCLM`,
  `PaperLib.Complex.HardySobolevSpace.derivCLM`:
  Hilbert-space structure of $\mathcal{S}^2(\mathbb{D})$.

## References

* Željko Čučković, Bhupendra Paudyal, *Invariant subspaces of the shift plus complex Volterra
  operator*, arXiv:1501.05985 (2015) (source licensed under CC-PDDC).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Submodule TauCeti Topology
open TauCeti.HardySpace
open scoped ENNReal InnerProductSpace NNReal Real

/-! ### Section 1: The Complex Volterra Operator on `TauCeti.HardySpace` -/

namespace PaperLib.HardySpace

section Volterra

/-- Taylor/Fourier coefficient sequence of the Volterra primitive of `f : HardySpace`. -/
def volterraCoeff (f : HardySpace) : ℕ → ℂ
  | 0 => 0
  | n + 1 => hardyBasis.repr f n / ((n + 1 : ℕ) : ℂ)

private lemma norm_volterraCoeff_le (f : HardySpace) (k : ℕ) :
    ‖volterraCoeff f k‖ ≤ if k = 0 then 0 else ‖hardyBasis.repr f (k - 1)‖ := by
  cases k with
  | zero => simp [volterraCoeff]
  | succ n =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel, volterraCoeff, norm_div, Complex.norm_natCast]
    have hge : (1 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.succ_pos n
    exact div_le_self (norm_nonneg _) hge

/-- Square-summability of `volterraCoeff f`. -/
theorem memℓp_volterraCoeff (f : HardySpace) : Memℓp (volterraCoeff f) 2 := by
  have hsum_f : Summable fun n : ℕ ↦ ‖hardyBasis.repr f n‖ ^ 2 := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      (lp.memℓp (hardyBasis.repr f)).summable (by norm_num)
  have hsum_shift : Summable fun k : ℕ ↦ ‖volterraCoeff f k‖ ^ 2 := by
    rw [← summable_nat_add_iff 1]
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun n ↦ ?_) hsum_f
    have h := norm_volterraCoeff_le f (n + 1)
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel] at h
    exact pow_le_pow_left₀ (norm_nonneg _) h 2
  exact memℓp_gen (by simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hsum_shift)

private lemma volterraCoeff_lp_norm_le (f : HardySpace) :
    ‖(⟨volterraCoeff f, memℓp_volterraCoeff f⟩ : lp (fun _ : ℕ ↦ ℂ) 2)‖ ≤ ‖f‖ := by
  set v : lp (fun _ : ℕ ↦ ℂ) 2 := ⟨volterraCoeff f, memℓp_volterraCoeff f⟩
  have hv_apply (k : ℕ) : v k = volterraCoeff f k := by simp [v]
  have hv_sq : ‖v‖ ^ 2 = ∑' k : ℕ, ‖volterraCoeff f k‖ ^ 2 := by
    have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) v
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, hv_apply] using h
  have hf_sq : ‖f‖ ^ 2 = ∑' n : ℕ, ‖hardyBasis.repr f n‖ ^ 2 := by
    have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) (hardyBasis.repr f)
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, LinearIsometryEquiv.norm_map] using h
  have hsum_v : Summable fun k : ℕ ↦ ‖volterraCoeff f k‖ ^ 2 := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      (memℓp_volterraCoeff f).summable (by norm_num)
  have hsum_f : Summable fun n : ℕ ↦ ‖hardyBasis.repr f n‖ ^ 2 := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      (lp.memℓp (hardyBasis.repr f)).summable (by norm_num)
  have htsum_le : ∑' k : ℕ, ‖volterraCoeff f k‖ ^ 2 ≤ ∑' n : ℕ, ‖hardyBasis.repr f n‖ ^ 2 := by
    rw [hsum_v.tsum_eq_zero_add, volterraCoeff, norm_zero, zero_pow two_ne_zero, zero_add]
    refine Summable.tsum_le_tsum (fun n ↦ ?_) ((summable_nat_add_iff 1).mpr hsum_v) hsum_f
    have h := norm_volterraCoeff_le f (n + 1)
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel] at h
    exact pow_le_pow_left₀ (norm_nonneg _) h 2
  have hsq : ‖v‖ ^ 2 ≤ ‖f‖ ^ 2 := hv_sq.symm ▸ hf_sq.symm ▸ htsum_le
  nlinarith [norm_nonneg v, norm_nonneg f]

/-- The complex Volterra integration operator $(\mathcal{V} f)(z) = \int_0^z f(w)\,dw$ on
`TauCeti.HardySpace`, acting on Taylor/Fourier coefficients by $a_n \mapsto a_n / (n + 1)$
shifted up by degree $1$. -/
def volterraOp : HardySpace →L[ℂ] HardySpace :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ hardyBasis.repr.symm ⟨volterraCoeff f, memℓp_volterraCoeff f⟩
      map_add' := fun f g ↦ by
        apply hardyBasis.repr.injective
        rw [map_add, LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply,
          LinearIsometryEquiv.apply_symm_apply]
        ext k
        rw [FunLike.coe_add, Pi.add_apply]
        cases k with
        | zero => simp [volterraCoeff]
        | succ n => simp [volterraCoeff, add_div]
      map_smul' := fun c f ↦ by
        apply hardyBasis.repr.injective
        rw [map_smul, LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply]
        ext k
        cases k with
        | zero => simp [volterraCoeff]
        | succ n => simp [volterraCoeff, mul_div_assoc] }
    1 fun f ↦ by
      rw [one_mul]
      change ‖hardyBasis.repr.symm ⟨volterraCoeff f, memℓp_volterraCoeff f⟩‖ ≤ ‖f‖
      rw [LinearIsometryEquiv.norm_map]
      exact volterraCoeff_lp_norm_le f

/-- The zeroth Fourier coefficient of `volterraOp f` vanishes. -/
@[simp, grind =]
theorem hardyBasis_repr_volterraOp_zero (f : HardySpace) :
    hardyBasis.repr (volterraOp f) 0 = 0 := by
  change hardyBasis.repr (hardyBasis.repr.symm ⟨volterraCoeff f, memℓp_volterraCoeff f⟩) 0 = 0
  rw [LinearIsometryEquiv.apply_symm_apply]
  rfl

/-- The `(n + 1)`-st Fourier coefficient of `volterraOp f` is `f̂ n / (n + 1)`. -/
@[simp, grind =]
theorem hardyBasis_repr_volterraOp_succ (f : HardySpace) (n : ℕ) :
    hardyBasis.repr (volterraOp f) (n + 1) = hardyBasis.repr f n / ((n + 1 : ℕ) : ℂ) := by
  change hardyBasis.repr
    (hardyBasis.repr.symm ⟨volterraCoeff f, memℓp_volterraCoeff f⟩) (n + 1) = _
  rw [LinearIsometryEquiv.apply_symm_apply]
  rfl

/-- Action of `volterraOp` on the Hardy basis: `V (e_n) = (n + 1)⁻¹ • e_{n + 1}`. -/
@[simp]
theorem volterraOp_hardyBasis (n : ℕ) :
    volterraOp (hardyBasis n) = (((n + 1 : ℕ) : ℂ)⁻¹) • hardyBasis (n + 1) := by
  apply hardyBasis.repr.injective
  ext k
  rw [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, HilbertBasis.repr_self,
    lp.single_apply]
  cases k with
  | zero =>
    rw [hardyBasis_repr_volterraOp_zero, Pi.single_eq_of_ne (Nat.succ_ne_zero n).symm, mul_zero]
  | succ m =>
    rw [hardyBasis_repr_volterraOp_succ, HilbertBasis.repr_self, lp.single_apply]
    by_cases hm : m = n
    · subst hm; simp [div_eq_mul_inv]
    · have hne : m + 1 ≠ n + 1 := fun h ↦ hm (Nat.succ.inj h)
      simp [Pi.single_eq_of_ne hm, Pi.single_eq_of_ne hne]

/-- The complex Volterra operator is a contraction on `TauCeti.HardySpace`. -/
theorem norm_volterraOp_apply_le (f : HardySpace) : ‖volterraOp f‖ ≤ ‖f‖ := by
  change ‖hardyBasis.repr.symm ⟨volterraCoeff f, memℓp_volterraCoeff f⟩‖ ≤ ‖f‖
  rw [LinearIsometryEquiv.norm_map]
  exact volterraCoeff_lp_norm_le f

/-- The operator norm of `volterraOp` on `TauCeti.HardySpace` is `1`. -/
theorem norm_volterraOp : ‖volterraOp‖ = 1 := by
  apply le_antisymm
  · exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ by
      rw [one_mul]; exact norm_volterraOp_apply_le f
  · have h := ContinuousLinearMap.le_opNorm volterraOp (hardyBasis 0)
    rw [volterraOp_hardyBasis 0, show ((0 + 1 : ℕ) : ℂ) = 1 by norm_num, inv_one, one_smul,
      hardyBasis.orthonormal.1 1, hardyBasis.orthonormal.1 0, mul_one] at h
    exact h

/-- The complex Volterra operator is injective on `TauCeti.HardySpace`. -/
theorem volterraOp_injective : Function.Injective volterraOp := by
  intro f g hfg
  apply hardyBasis.repr.injective
  ext n
  have h := congrArg (fun x : HardySpace ↦ hardyBasis.repr x (n + 1)) hfg
  rw [hardyBasis_repr_volterraOp_succ, hardyBasis_repr_volterraOp_succ] at h
  have hne : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  exact (div_left_inj₀ hne).mp h

/-- The disk function of `volterraOp f` vanishes at the origin. -/
@[grind =]
theorem volterraOp_diskFunction_zero (f : HardySpace) :
    (volterraOp f).diskFunction 0 = 0 := by
  rw [diskFunction_apply_zero, show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, ← hardyBasis_repr,
    hardyBasis_repr_volterraOp_zero]

/-- Radial integral representation of `volterraOp`: on the open unit disc,
`(volterraOp f).diskFunction z = ∫ t in (0 : ℝ)..1, z * f.diskFunction (t * z)`. -/
theorem volterraOp_diskFunction_eq_integral (f : HardySpace) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    (volterraOp f).diskFunction z = ∫ t in (0 : ℝ)..1, z * f.diskFunction ((t : ℂ) * z) := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hsumm_term : Summable fun n : ℕ ↦ ‖hardyBasis.repr f n‖ * ‖z‖ ^ (n + 1) := by
    have h := f.summable_norm_fourierCoeff_mul_pow hz1
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) (h.mul_right ‖z‖)
    rw [← hardyBasis_repr, norm_mul, norm_pow, pow_succ, mul_assoc]
  have hint_fn (n : ℕ) :
      ∫ t in (0 : ℝ)..1, (hardyBasis.repr f n * z ^ (n + 1)) * (t : ℂ) ^ n =
        hardyBasis.repr f n / ((n + 1 : ℕ) : ℂ) * z ^ (n + 1) := by
    rw [intervalIntegral.integral_const_mul]
    have hpow : ∫ t in (0 : ℝ)..1, (t : ℂ) ^ n = ((n + 1 : ℕ) : ℂ)⁻¹ := by
      have hc : (fun t : ℝ ↦ (t : ℂ) ^ n) = fun t : ℝ ↦ ((t ^ n : ℝ) : ℂ) := by
        funext t; push_cast; rfl
      rw [hc, intervalIntegral.integral_ofReal, integral_pow, one_pow,
        zero_pow (Nat.succ_ne_zero n), sub_zero, Complex.ofReal_div, Complex.ofReal_one, one_div]
      push_cast; rfl
    rw [hpow]
    ring
  have hpt (t : ℝ) :
      z * f.diskFunction ((t : ℂ) * z) =
        ∑' n : ℕ, (hardyBasis.repr f n * z ^ (n + 1)) * (t : ℂ) ^ n := by
    rw [diskFunction_def, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    rw [← hardyBasis_repr, mul_pow, pow_succ]
    ring
  have hsum_int :
      ∫ t in (0 : ℝ)..1, z * f.diskFunction ((t : ℂ) * z) =
        ∑' n : ℕ, ∫ t in (0 : ℝ)..1, (hardyBasis.repr f n * z ^ (n + 1)) * (t : ℂ) ^ n := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    have hcongr : EqOn (fun t : ℝ ↦ z * f.diskFunction ((t : ℂ) * z))
        (fun t : ℝ ↦ ∑' n : ℕ, (hardyBasis.repr f n * z ^ (n + 1)) * (t : ℂ) ^ n)
        (Ioc (0 : ℝ) 1) := fun t _ ↦ hpt t
    rw [setIntegral_congr_fun measurableSet_Ioc hcongr]
    rw [integral_tsum (f := fun n (t : ℝ) ↦ (hardyBasis.repr f n * z ^ (n + 1)) * (t : ℂ) ^ n)
      (fun n ↦ (continuous_const.mul (Complex.continuous_ofReal.pow n)).aestronglyMeasurable)]
    · refine tsum_congr fun n ↦ (intervalIntegral.integral_of_le zero_le_one).symm
    · have hle : ∑' n : ℕ, ∫⁻ t : ℝ in Ioc (0 : ℝ) 1,
          ‖(hardyBasis.repr f n * z ^ (n + 1)) * (t : ℂ) ^ n‖ₑ ≤
          ENNReal.ofReal (∑' n : ℕ, ‖hardyBasis.repr f n‖ * ‖z‖ ^ (n + 1)) := by
        rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsumm_term]
        refine tsum_le_tsum fun n ↦ ?_
        calc ∫⁻ t : ℝ in Ioc (0 : ℝ) 1,
              ‖(hardyBasis.repr f n * z ^ (n + 1)) * (t : ℂ) ^ n‖ₑ
            ≤ ∫⁻ _ : ℝ in Ioc (0 : ℝ) 1,
                ENNReal.ofReal (‖hardyBasis.repr f n‖ * ‖z‖ ^ (n + 1)) := by
              refine setLIntegral_mono_ae measurable_const.aemeasurable
                (Eventually.of_forall fun t ht ↦ ?_)
              rw [← ofReal_norm, norm_mul, norm_mul, norm_pow, norm_pow,
                Complex.norm_of_nonneg ht.1.le]
              exact ENNReal.ofReal_le_ofReal <|
                mul_le_of_le_one_right (by positivity) (pow_le_one₀ ht.1.le ht.2)
          _ = ENNReal.ofReal (‖hardyBasis.repr f n‖ * ‖z‖ ^ (n + 1)) := by
              rw [setLIntegral_const, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one, mul_one]
      exact (hle.trans_lt ENNReal.ofReal_lt_top).ne
  rw [hsum_int, diskFunction_def]
  have hsum_V : Summable fun n : ℕ ↦
      AddCircle.fourierCoeff ((volterraOp f : HardySpace) : Lp ℂ 2 (AddCircle.haarAddCircle
          (T := 1))) n *
        z ^ n :=
    ((volterraOp f).summable_norm_fourierCoeff_mul_pow hz1).of_norm
  rw [hsum_V.tsum_eq_zero_add, ← hardyBasis_repr, hardyBasis_repr_volterraOp_zero, zero_mul,
    zero_add]
  refine tsum_congr fun n ↦ ?_
  rw [← hardyBasis_repr, hardyBasis_repr_volterraOp_succ, hint_fn n]

private lemma real_mul_mem_ball {t : ℝ} {z : ℂ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hz : z ∈ ball (0 : ℂ) 1) : (t : ℂ) * z ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg ht.1]
  calc t * ‖z‖ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg z)
    _ = ‖z‖ := one_mul _
    _ < 1 := mem_ball_zero_iff.mp hz

private lemma hasDerivAt_radialPrimitive {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1)) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    HasDerivAt (fun w : ℂ ↦ ∫ t in (0 : ℝ)..1, w * g ((t : ℂ) * w)) (g z) z := by
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  let R : ℝ := (1 + ‖z‖) / 2
  have hR_lt : R < 1 := by dsimp only [R]; linarith
  have hz_lt_R : ‖z‖ < R := by dsimp only [R]; linarith
  have hmem_nhds : ball (0 : ℂ) R ∈ 𝓝 z := isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hz_lt_R)
  have hdg : DifferentiableOn ℂ (deriv g) (ball (0 : ℂ) 1) :=
    DifferentiableOn.deriv hg isOpen_ball
  let K : Set ℂ := closedBall (0 : ℂ) R
  have hK_sub : K ⊆ ball (0 : ℂ) 1 := closedBall_subset_ball hR_lt
  obtain ⟨M₁, hM₁⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn
    (hg.continuousOn.mono hK_sub)
  obtain ⟨M₂, hM₂⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn
    (hdg.continuousOn.mono hK_sub)
  let F : ℂ → ℝ → ℂ := fun w t ↦ w * g ((t : ℂ) * w)
  let F' : ℂ → ℝ → ℂ := fun w t ↦ g ((t : ℂ) * w) + (t : ℂ) * w * deriv g ((t : ℂ) * w)
  have htw_mem : ∀ {w : ℂ} {t : ℝ}, w ∈ ball (0 : ℂ) R → t ∈ Icc (0 : ℝ) 1 →
      (t : ℂ) * w ∈ K := fun {w t} hw ht ↦ by
    rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_of_nonneg ht.1]
    have hw' : ‖w‖ < R := mem_ball_zero_iff.mp hw
    calc t * ‖w‖ ≤ 1 * R := mul_le_mul ht.2 hw'.le (norm_nonneg w) zero_le_one
      _ = R := one_mul R
  have hF_cont : ∀ w ∈ ball (0 : ℂ) 1, ContinuousOn (F w) (Icc (0 : ℝ) 1) := fun w hw ↦
    continuousOn_const.mul (hg.continuousOn.comp
      (Complex.continuous_ofReal.mul continuous_const).continuousOn
      fun t ht ↦ real_mul_mem_ball ht hw)
  have hF'_cont : ContinuousOn (F' z) (Icc (0 : ℝ) 1) := by
    have hmap : MapsTo (fun t : ℝ ↦ (t : ℂ) * z) (Icc (0 : ℝ) 1) (ball (0 : ℂ) 1) :=
      fun t ht ↦ real_mul_mem_ball ht hz
    have hc1 : ContinuousOn (fun t : ℝ ↦ g ((t : ℂ) * z)) (Icc (0 : ℝ) 1) :=
      hg.continuousOn.comp (Complex.continuous_ofReal.mul continuous_const).continuousOn hmap
    have hc2 : ContinuousOn (fun t : ℝ ↦ (t : ℂ) * z * deriv g ((t : ℂ) * z)) (Icc (0 : ℝ) 1) :=
      ((Complex.continuous_ofReal.mul continuous_const).continuousOn).mul
        (hdg.continuousOn.comp (Complex.continuous_ofReal.mul continuous_const).continuousOn hmap)
    exact hc1.add hc2
  have hF_meas : ∀ᶠ w in 𝓝 z,
      AEStronglyMeasurable (F w) (volume.restrict (uIoc (0 : ℝ) 1)) := by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    exact ((hF_cont w hw).mono
      (by rw [uIoc_of_le zero_le_one]; exact Ioc_subset_Icc_self)).aestronglyMeasurable
      measurableSet_uIoc
  have hF_int : IntervalIntegrable (F z) volume (0 : ℝ) 1 := by
    rw [← uIcc_of_le zero_le_one] at hF_cont
    exact (hF_cont z hz).intervalIntegrable
  have hF'_meas : AEStronglyMeasurable (F' z) (volume.restrict (uIoc (0 : ℝ) 1)) :=
    (hF'_cont.mono
      (by rw [uIoc_of_le zero_le_one]; exact Ioc_subset_Icc_self)).aestronglyMeasurable
      measurableSet_uIoc
  have hbound : ∀ᵐ t ∂volume, t ∈ uIoc (0 : ℝ) 1 → ∀ w ∈ ball (0 : ℂ) R,
      ‖F' w t‖ ≤ max M₁ 0 + max M₂ 0 := by
    refine Eventually.of_forall fun t ht w hw ↦ ?_
    rw [uIoc_of_le zero_le_one] at ht
    have htwK : (t : ℂ) * w ∈ K := htw_mem hw (Ioc_subset_Icc_self ht)
    have htw_le : ‖(t : ℂ) * w‖ ≤ 1 := by
      have : ‖(t : ℂ) * w‖ ≤ R := mem_closedBall_zero_iff.mp htwK
      linarith
    have h1 : ‖g ((t : ℂ) * w)‖ ≤ max M₁ 0 := (hM₁ _ htwK).trans (le_max_left _ _)
    have h2 : ‖deriv g ((t : ℂ) * w)‖ ≤ max M₂ 0 := (hM₂ _ htwK).trans (le_max_left _ _)
    calc ‖F' w t‖ ≤ ‖g ((t : ℂ) * w)‖ + ‖(t : ℂ) * w * deriv g ((t : ℂ) * w)‖ := norm_add_le _ _
      _ = ‖g ((t : ℂ) * w)‖ + ‖(t : ℂ) * w‖ * ‖deriv g ((t : ℂ) * w)‖ := by rw [norm_mul]
      _ ≤ max M₁ 0 + 1 * max M₂ 0 :=
        add_le_add h1 (mul_le_mul htw_le h2 (norm_nonneg _) zero_le_one)
      _ = max M₁ 0 + max M₂ 0 := by rw [one_mul]
  have hdiff : ∀ᵐ t ∂volume, t ∈ uIoc (0 : ℝ) 1 → ∀ w ∈ ball (0 : ℂ) R,
      HasDerivAt (fun u : ℂ ↦ F u t) (F' w t) w := by
    refine Eventually.of_forall fun t ht w hw ↦ ?_
    rw [uIoc_of_le zero_le_one] at ht
    have htwB : (t : ℂ) * w ∈ ball (0 : ℂ) 1 := hK_sub (htw_mem hw (Ioc_subset_Icc_self ht))
    have hgtw : HasDerivAt g (deriv g ((t : ℂ) * w)) ((t : ℂ) * w) :=
      (hg.differentiableAt (isOpen_ball.mem_nhds htwB)).hasDerivAt
    have hlin : HasDerivAt (fun u : ℂ ↦ (t : ℂ) * u) (t : ℂ) w := by
      simpa using (hasDerivAt_id w).const_mul (t : ℂ)
    have hcomp : HasDerivAt (fun u : ℂ ↦ g ((t : ℂ) * u)) (deriv g ((t : ℂ) * w) * (t : ℂ)) w :=
      hgtw.comp w hlin
    have hmul : HasDerivAt (fun u : ℂ ↦ u * g ((t : ℂ) * u))
        (1 * g ((t : ℂ) * w) + w * (deriv g ((t : ℂ) * w) * (t : ℂ))) w :=
      (hasDerivAt_id' w).mul hcomp
    convert hmul using 1
    dsimp only [F']
    ring
  have hleib := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    hmem_nhds hF_meas hF_int hF'_meas hbound intervalIntegrable_const hdiff).2
  have hval : ∫ t in (0 : ℝ)..1, F' z t = g z := by
    have ht_deriv : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ (s : ℂ) * g ((s : ℂ) * z)) (F' z t) t := by
      intro t ht
      rw [uIcc_of_le zero_le_one] at ht
      have htzB : (t : ℂ) * z ∈ ball (0 : ℂ) 1 := real_mul_mem_ball ht hz
      have hlin : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * z) z t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const z
      have hg_d := (hg.differentiableAt (isOpen_ball.mem_nhds htzB)).hasDerivAt
      have hcomp := ((hg_d.hasFDerivAt.restrictScalars ℝ).comp t hlin.hasFDerivAt).hasDerivAt
      have hvalc : ((ContinuousLinearMap.restrictScalars ℝ
          (ContinuousLinearMap.toSpanSingleton ℂ (deriv g ((t : ℂ) * z)))).comp
          (ContinuousLinearMap.toSpanSingleton ℝ z)) 1 = z * deriv g ((t : ℂ) * z) := by simp
      rw [hvalc] at hcomp
      have hmul : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * g ((s : ℂ) * z))
          (1 * g ((t : ℂ) * z) + (t : ℂ) * (z * deriv g ((t : ℂ) * z))) t :=
        (Complex.ofRealCLM.hasDerivAt (x := t)).mul hcomp
      convert hmul using 1
      dsimp only [F']
      ring
    have hint : IntervalIntegrable (F' z) volume (0 : ℝ) 1 := by
      rw [← uIcc_of_le zero_le_one] at hF'_cont
      exact hF'_cont.intervalIntegrable
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt ht_deriv hint
    simpa using hftc
  rwa [hval] at hleib

/-- Complex differentiability of `(volterraOp f).diskFunction` on the open unit disc:
`HasDerivAt (volterraOp f).diskFunction (f.diskFunction z) z` for every `z ∈ Metric.ball 0 1`. -/
theorem hasDerivAt_volterraOp_diskFunction (f : HardySpace) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    HasDerivAt (volterraOp f).diskFunction (f.diskFunction z) z := by
  have hrad := hasDerivAt_radialPrimitive f.differentiableOn_diskFunction hz
  refine hrad.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ball.mem_nhds hz] with w hw
  exact volterraOp_diskFunction_eq_integral f hw

/-- On the open unit disc, `deriv (volterraOp f).diskFunction z = f.diskFunction z`. -/
@[simp]
theorem deriv_volterraOp_diskFunction (f : HardySpace) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    deriv (volterraOp f).diskFunction z = f.diskFunction z :=
  (hasDerivAt_volterraOp_diskFunction f hz).deriv

/-- Fundamental theorem of calculus for `HardySpace`: if `deriv f.diskFunction = g.diskFunction`
on `Metric.ball 0 1`, then `f = f.diskFunction 0 • hardyBasis 0 + volterraOp g`. -/
theorem eq_const_add_volterraOp_of_deriv_eq {f g : HardySpace}
    (hd : ∀ ⦃z : ℂ⦄, z ∈ ball (0 : ℂ) 1 → deriv f.diskFunction z = g.diskFunction z) :
    f = f.diskFunction 0 • hardyBasis 0 + volterraOp g := by
  let h : ℂ → ℂ := fun w ↦
    f.diskFunction w - (f.diskFunction 0 • hardyBasis 0 + volterraOp g).diskFunction w
  have hdiff_zero : ∀ z ∈ ball (0 : ℂ) 1, deriv h z = 0 := by
    intro z hz
    have hf := (f.differentiableOn_diskFunction.differentiableAt
      (isOpen_ball.mem_nhds hz)).hasDerivAt
    have hV := hasDerivAt_volterraOp_diskFunction g hz
    have hc : HasDerivAt (fun _ : ℂ ↦ f.diskFunction 0) 0 z := hasDerivAt_const z _
    have hsum : HasDerivAt (fun w ↦ (f.diskFunction 0 • hardyBasis 0 + volterraOp g).diskFunction w)
        (g.diskFunction z) z := by
      have hev : (fun w ↦ (f.diskFunction 0 • hardyBasis 0 + volterraOp g).diskFunction w)
          =ᶠ[𝓝 z] (fun w ↦ f.diskFunction 0 + (volterraOp g).diskFunction w) := by
        filter_upwards [isOpen_ball.mem_nhds hz] with w hw
        rw [diskFunction_add _ _ (mem_ball_zero_iff.mp hw), diskFunction_smul,
          diskFunction_hardyBasis, pow_zero, mul_one]
      simpa only [zero_add] using (hc.add hV).congr_of_eventuallyEq hev
    have hsub : HasDerivAt h (deriv f.diskFunction z - g.diskFunction z) z := hf.sub hsum
    rw [hsub.deriv, hd hz, sub_self]
  apply sub_eq_zero.mp
  rw [← eqOn_diskFunction_zero_iff]
  intro z hz
  have h0_mem : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  have heq : h z = h 0 :=
    isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℂ) 1).isPreconnected
      (f.differentiableOn_diskFunction.sub
        (f.diskFunction 0 • hardyBasis 0 + volterraOp g).differentiableOn_diskFunction)
      hdiff_zero hz h0_mem
  rw [diskFunction_sub _ _ (mem_ball_zero_iff.mp hz)]
  change h z = 0
  rw [heq]
  dsimp only [h]
  rw [diskFunction_add _ _ (mem_ball_zero_iff.mp h0_mem), diskFunction_smul,
    diskFunction_hardyBasis, pow_zero, mul_one, volterraOp_diskFunction_zero, add_zero, sub_self]

/-- Fourier coefficient relation for `f, g : HardySpace` with
`deriv f.diskFunction = g.diskFunction` on `Metric.ball 0 1`:
`hardyBasis.repr g n = (n + 1) * hardyBasis.repr f (n + 1)`. -/
theorem hardyBasis_repr_deriv_eq {f g : HardySpace}
    (hd : ∀ ⦃z : ℂ⦄, z ∈ ball (0 : ℂ) 1 → deriv f.diskFunction z = g.diskFunction z) (n : ℕ) :
    hardyBasis.repr g n = ((n + 1 : ℕ) : ℂ) * hardyBasis.repr f (n + 1) := by
  have heq := congrArg (fun x : HardySpace ↦ hardyBasis.repr x (n + 1))
    (eq_const_add_volterraOp_of_deriv_eq hd)
  rw [map_add hardyBasis.repr, map_smul hardyBasis.repr, FunLike.coe_add, Pi.add_apply,
    FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, HilbertBasis.repr_self, lp.single_apply,
    Pi.single_eq_of_ne (Nat.succ_ne_zero n), mul_zero, zero_add,
    hardyBasis_repr_volterraOp_succ] at heq
  rw [heq, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))]

end Volterra

end PaperLib.HardySpace

/-! ### Section 2: The Hardy–Sobolev Hilbert Space $\mathcal{S}^2(\mathbb{D})$ -/

namespace PaperLib.Complex

/-- The analytic Hardy–Sobolev space $\mathcal{S}^2(\mathbb{D}) = \{f \in H^2(\mathbb{D}) :
Df \in H^2(\mathbb{D})\}$, equipped with the Hilbert inner product
$\langle f, g \rangle_{\mathcal{S}^2} = \langle f, g \rangle_{H^2} +
\langle Df, Dg \rangle_{H^2}$. -/
structure HardySobolevSpace where
  /-- The underlying function in $H^2(\mathbb{D})$. -/
  toHardy : TauCeti.HardySpace
  /-- The complex derivative $Df \in H^2(\mathbb{D})$. -/
  derivHardy : TauCeti.HardySpace
  /-- Compatibility: `derivHardy` is the complex derivative of `toHardy` on `Metric.ball 0 1`. -/
  deriv_eq' : ∀ ⦃z : ℂ⦄, z ∈ ball (0 : ℂ) 1 →
    deriv toHardy.diskFunction z = derivHardy.diskFunction z

namespace HardySobolevSpace

section CoreStructure

/-- Compatibility lemma: on `Metric.ball 0 1`, `deriv f.toHardy.diskFunction z =
f.derivHardy.diskFunction z`. -/
@[simp, grind =]
theorem deriv_diskFunction_eq (f : HardySobolevSpace) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    deriv f.toHardy.diskFunction z = f.derivHardy.diskFunction z :=
  f.deriv_eq' hz

/-- Two elements of `HardySobolevSpace` coincide iff their underlying `TauCeti.HardySpace`
elements coincide. -/
@[ext]
theorem ext {f g : HardySobolevSpace} (h : f.toHardy = g.toHardy) : f = g := by
  cases f with | mk hf df hdf =>
  cases g with | mk hg dg hdg =>
  dsimp only at h
  subst h
  have hd : df = dg := by
    apply sub_eq_zero.mp
    rw [← TauCeti.HardySpace.eqOn_diskFunction_zero_iff]
    intro z hz
    rw [TauCeti.HardySpace.diskFunction_sub _ _ (mem_ball_zero_iff.mp hz)]
    change df.diskFunction z - dg.diskFunction z = 0
    rw [← hdf hz, ← hdg hz, sub_self]
  subst hd
  rfl

/-- Reconstruction formula in `HardySobolevSpace`:
`f.toHardy = f.toHardy.diskFunction 0 • hardyBasis 0 + volterraOp f.derivHardy`. -/
theorem toHardy_eq_const_add_volterraOp (f : HardySobolevSpace) :
    f.toHardy = f.toHardy.diskFunction 0 • TauCeti.hardyBasis 0 +
      PaperLib.HardySpace.volterraOp f.derivHardy :=
  PaperLib.HardySpace.eq_const_add_volterraOp_of_deriv_eq f.deriv_eq'

/-- Two elements of `HardySobolevSpace` with the same value at `0` and the same derivative
coincide. -/
theorem ext_of_eval_zero_derivHardy {f g : HardySobolevSpace}
    (h0 : f.toHardy.diskFunction 0 = g.toHardy.diskFunction 0)
    (hd : f.derivHardy = g.derivHardy) : f = g := by
  ext
  rw [f.toHardy_eq_const_add_volterraOp, g.toHardy_eq_const_add_volterraOp, h0, hd]

/-- Construct the unique element of `HardySobolevSpace` with prescribed value `c` at `0` and
prescribed derivative `g : TauCeti.HardySpace`. -/
@[expose]
def ofZeroDeriv (c : ℂ) (g : TauCeti.HardySpace) : HardySobolevSpace where
  toHardy := c • TauCeti.hardyBasis 0 + PaperLib.HardySpace.volterraOp g
  derivHardy := g
  deriv_eq' z hz := by
    have hc : HasDerivAt (fun _ : ℂ ↦ c) 0 z := hasDerivAt_const z c
    have hV := PaperLib.HardySpace.hasDerivAt_volterraOp_diskFunction g hz
    have hev :
        (fun w ↦ (c • TauCeti.hardyBasis 0 + PaperLib.HardySpace.volterraOp g).diskFunction w)
          =ᶠ[𝓝 z] (fun w ↦ c + (PaperLib.HardySpace.volterraOp g).diskFunction w) := by
      filter_upwards [isOpen_ball.mem_nhds hz] with w hw
      rw [TauCeti.HardySpace.diskFunction_add _ _ (mem_ball_zero_iff.mp hw),
        TauCeti.HardySpace.diskFunction_smul, TauCeti.HardySpace.diskFunction_hardyBasis,
        pow_zero, mul_one]
    simpa only [zero_add] using ((hc.add hV).congr_of_eventuallyEq hev).deriv

@[simp, grind =]
theorem ofZeroDeriv_toHardy (c : ℂ) (g : TauCeti.HardySpace) :
    (ofZeroDeriv c g).toHardy = c • TauCeti.hardyBasis 0 + PaperLib.HardySpace.volterraOp g :=
  rfl

@[simp, grind =]
theorem ofZeroDeriv_derivHardy (c : ℂ) (g : TauCeti.HardySpace) :
    (ofZeroDeriv c g).derivHardy = g :=
  rfl

@[grind =]
theorem ofZeroDeriv_diskFunction_zero (c : ℂ) (g : TauCeti.HardySpace) :
    (ofZeroDeriv c g).toHardy.diskFunction 0 = c := by
  rw [ofZeroDeriv_toHardy,
    TauCeti.HardySpace.diskFunction_add _ _ (by norm_num : ‖(0 : ℂ)‖ < 1),
    TauCeti.HardySpace.diskFunction_smul, TauCeti.HardySpace.diskFunction_hardyBasis,
    pow_zero, mul_one, PaperLib.HardySpace.volterraOp_diskFunction_zero, add_zero]

/-- Zero element of `HardySobolevSpace`. -/
instance instZero : Zero HardySobolevSpace where
  zero := ⟨0, 0, fun _ _ ↦ by
    have h : (0 : TauCeti.HardySpace).diskFunction = fun _ ↦ 0 := funext fun _ ↦ by simp
    rw [h, deriv_const]⟩

/-- Addition on `HardySobolevSpace`. -/
instance instAdd : Add HardySobolevSpace where
  add f g :=
    ⟨f.toHardy + g.toHardy, f.derivHardy + g.derivHardy, fun z hz ↦ by
      have hf := (f.toHardy.differentiableOn_diskFunction.differentiableAt
        (isOpen_ball.mem_nhds hz)).hasDerivAt
      have hg := (g.toHardy.differentiableOn_diskFunction.differentiableAt
        (isOpen_ball.mem_nhds hz)).hasDerivAt
      have hev : (f.toHardy + g.toHardy).diskFunction =ᶠ[𝓝 z]
          fun w ↦ f.toHardy.diskFunction w + g.toHardy.diskFunction w := by
        filter_upwards [isOpen_ball.mem_nhds hz] with w hw
        exact f.toHardy.diskFunction_add g.toHardy (mem_ball_zero_iff.mp hw)
      rw [((hf.add hg).congr_of_eventuallyEq hev).deriv, f.deriv_eq' hz, g.deriv_eq' hz,
        TauCeti.HardySpace.diskFunction_add _ _ (mem_ball_zero_iff.mp hz)]⟩

/-- Negation on `HardySobolevSpace`. -/
instance instNeg : Neg HardySobolevSpace where
  neg f :=
    ⟨-f.toHardy, -f.derivHardy, fun z hz ↦ by
      have hf := (f.toHardy.differentiableOn_diskFunction.differentiableAt
        (isOpen_ball.mem_nhds hz)).hasDerivAt
      have hev : (-f.toHardy).diskFunction =ᶠ[𝓝 z] fun w ↦ -f.toHardy.diskFunction w := by
        filter_upwards with w; exact TauCeti.HardySpace.diskFunction_neg f.toHardy w
      rw [(hf.neg.congr_of_eventuallyEq hev).deriv, f.deriv_eq' hz,
        TauCeti.HardySpace.diskFunction_neg]⟩

/-- Subtraction on `HardySobolevSpace`. -/
instance instSub : Sub HardySobolevSpace where
  sub f g :=
    ⟨f.toHardy - g.toHardy, f.derivHardy - g.derivHardy, fun z hz ↦ by
      have hf := (f.toHardy.differentiableOn_diskFunction.differentiableAt
        (isOpen_ball.mem_nhds hz)).hasDerivAt
      have hg := (g.toHardy.differentiableOn_diskFunction.differentiableAt
        (isOpen_ball.mem_nhds hz)).hasDerivAt
      have hev : (f.toHardy - g.toHardy).diskFunction =ᶠ[𝓝 z]
          fun w ↦ f.toHardy.diskFunction w - g.toHardy.diskFunction w := by
        filter_upwards [isOpen_ball.mem_nhds hz] with w hw
        exact TauCeti.HardySpace.diskFunction_sub f.toHardy g.toHardy (mem_ball_zero_iff.mp hw)
      rw [((hf.sub hg).congr_of_eventuallyEq hev).deriv, f.deriv_eq' hz, g.deriv_eq' hz,
        TauCeti.HardySpace.diskFunction_sub _ _ (mem_ball_zero_iff.mp hz)]⟩

/-- Complex scalar multiplication on `HardySobolevSpace`. -/
instance instSMulComplex : SMul ℂ HardySobolevSpace where
  smul c f :=
    ⟨c • f.toHardy, c • f.derivHardy, fun z hz ↦ by
      have hf := (f.toHardy.differentiableOn_diskFunction.differentiableAt
        (isOpen_ball.mem_nhds hz)).hasDerivAt
      have hev : (c • f.toHardy).diskFunction =ᶠ[𝓝 z] fun w ↦ c * f.toHardy.diskFunction w := by
        filter_upwards with w; exact f.toHardy.diskFunction_smul c
      rw [((hf.const_mul c).congr_of_eventuallyEq hev).deriv, f.deriv_eq' hz,
        TauCeti.HardySpace.diskFunction_smul]⟩

/-- Real scalar multiplication on `HardySobolevSpace`. -/
instance instSMulReal : SMul ℝ HardySobolevSpace where
  smul r f := (r : ℂ) • f

@[simp, grind =] theorem toHardy_zero : (0 : HardySobolevSpace).toHardy = 0 := rfl

@[simp, grind =] theorem toHardy_add (f g : HardySobolevSpace) :
    (f + g).toHardy = f.toHardy + g.toHardy := rfl

@[simp, grind =] theorem toHardy_neg (f : HardySobolevSpace) :
    (-f).toHardy = -f.toHardy := rfl

@[simp, grind =] theorem toHardy_sub (f g : HardySobolevSpace) :
    (f - g).toHardy = f.toHardy - g.toHardy := rfl

@[simp, grind =] theorem toHardy_smul (c : ℂ) (f : HardySobolevSpace) :
    (c • f).toHardy = c • f.toHardy := rfl

@[simp, grind =] theorem toHardy_real_smul (r : ℝ) (f : HardySobolevSpace) :
    (r • f).toHardy = (r : ℂ) • f.toHardy := rfl

@[simp, grind =] theorem derivHardy_zero : (0 : HardySobolevSpace).derivHardy = 0 := rfl

@[simp, grind =] theorem derivHardy_add (f g : HardySobolevSpace) :
    (f + g).derivHardy = f.derivHardy + g.derivHardy := rfl

@[simp, grind =] theorem derivHardy_neg (f : HardySobolevSpace) :
    (-f).derivHardy = -f.derivHardy := rfl

@[simp, grind =] theorem derivHardy_sub (f g : HardySobolevSpace) :
    (f - g).derivHardy = f.derivHardy - g.derivHardy := rfl

@[simp, grind =] theorem derivHardy_smul (c : ℂ) (f : HardySobolevSpace) :
    (c • f).derivHardy = c • f.derivHardy := rfl

@[simp, grind =] theorem derivHardy_real_smul (r : ℝ) (f : HardySobolevSpace) :
    (r • f).derivHardy = (r : ℂ) • f.derivHardy := rfl

/-- `AddCommGroup` structure on `HardySobolevSpace`. -/
instance instAddCommGroup : AddCommGroup HardySobolevSpace where
  add_assoc _ _ _ := by ext; simp [add_assoc]
  zero_add _ := by ext; simp
  add_zero _ := by ext; simp
  add_comm _ _ := by ext; simp [add_comm]
  neg_add_cancel _ := by ext; simp
  sub_eq_add_neg _ _ := by ext; simp [sub_eq_add_neg]
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- Complex `Module` structure on `HardySobolevSpace`. -/
instance instModuleComplex : Module ℂ HardySobolevSpace where
  one_smul _ := by ext; simp
  mul_smul _ _ _ := ext (mul_smul _ _ _)
  smul_zero _ := by ext; simp
  smul_add _ _ _ := by ext; simp [smul_add]
  add_smul _ _ _ := by ext; simp [add_smul]
  zero_smul _ := by ext; simp

/-- Real `Module` structure on `HardySobolevSpace`. -/
instance instModuleReal : Module ℝ HardySobolevSpace where
  one_smul _ := by ext; simp
  mul_smul r s f := ext (by
    change ((r * s : ℝ) : ℂ) • f.toHardy = (r : ℂ) • ((s : ℂ) • f.toHardy)
    rw [_root_.Complex.ofReal_mul, mul_smul])
  smul_zero _ := by ext; simp
  smul_add _ _ _ := by ext; simp [smul_add]
  add_smul r s f := ext (by
    change ((r + s : ℝ) : ℂ) • f.toHardy = (r : ℂ) • f.toHardy + (s : ℂ) • f.toHardy
    rw [_root_.Complex.ofReal_add, add_smul])
  zero_smul _ := by ext; simp

/-- Scalar tower `ℝ → ℂ → HardySobolevSpace`. -/
instance instIsScalarTowerRealComplex : IsScalarTower ℝ ℂ HardySobolevSpace where
  smul_assoc r c f := ext (by
    change ((r : ℂ) * c) • f.toHardy = (r : ℂ) • (c • f.toHardy)
    rw [mul_smul])

/-- The canonical injective `ℂ`-linear embedding
`f ↦ WithLp.toLp 2 (f.toHardy, f.derivHardy)` into `WithLp 2 (HardySpace × HardySpace)`. -/
@[expose]
def toWithLp :
    HardySobolevSpace →ₗ[ℂ] WithLp 2 (TauCeti.HardySpace × TauCeti.HardySpace) where
  toFun f := WithLp.toLp 2 (f.toHardy, f.derivHardy)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem toWithLp_injective : Function.Injective toWithLp := fun _ _ h ↦
  ext (congrArg (fun p : WithLp 2 (TauCeti.HardySpace × TauCeti.HardySpace) ↦ (WithLp.ofLp p).1) h)

/-- Normed abelian group structure on `HardySobolevSpace`, induced isometrically from
`WithLp 2 (HardySpace × HardySpace)`. -/
instance instNormedAddCommGroup : NormedAddCommGroup HardySobolevSpace :=
  NormedAddCommGroup.induced HardySobolevSpace
    (WithLp 2 (TauCeti.HardySpace × TauCeti.HardySpace))
    toWithLp.toAddMonoidHom toWithLp_injective

/-- Complex `NormedSpace` structure on `HardySobolevSpace`. -/
instance instNormedSpaceComplex : NormedSpace ℂ HardySobolevSpace :=
  NormedSpace.induced ℂ HardySobolevSpace
    (WithLp 2 (TauCeti.HardySpace × TauCeti.HardySpace)) toWithLp

/-- Complex `InnerProductSpace` structure on `HardySobolevSpace` with inner product
`⟪f, g⟫_ℂ = ⟪f.toHardy, g.toHardy⟫_ℂ + ⟪f.derivHardy, g.derivHardy⟫_ℂ`. -/
instance instInnerProductSpace : InnerProductSpace ℂ HardySobolevSpace where
  inner f g := ⟪toWithLp f, toWithLp g⟫_ℂ
  norm_sq_eq_re_inner f := InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (toWithLp f)
  conj_inner_symm f g := inner_conj_symm (toWithLp f) (toWithLp g)
  add_left f g h := inner_add_left (toWithLp f) (toWithLp g) (toWithLp h)
  smul_left f g c := inner_smul_left (toWithLp f) (toWithLp g) c

/-- Real `NormedSpace` structure on `HardySobolevSpace`. -/
instance instNormedSpaceReal : NormedSpace ℝ HardySobolevSpace :=
  NormedSpace.restrictScalars ℝ ℂ HardySobolevSpace

/-- Explicit inner product formula:
`⟪f, g⟫_ℂ = ⟪f.toHardy, g.toHardy⟫_ℂ + ⟪f.derivHardy, g.derivHardy⟫_ℂ`. -/
theorem inner_eq (f g : HardySobolevSpace) :
    ⟪f, g⟫_ℂ = ⟪f.toHardy, g.toHardy⟫_ℂ + ⟪f.derivHardy, g.derivHardy⟫_ℂ := by
  change ⟪WithLp.toLp 2 (f.toHardy, f.derivHardy), WithLp.toLp 2 (g.toHardy, g.derivHardy)⟫_ℂ = _
  rw [WithLp.prod_inner_apply]

/-- Explicit squared-norm formula: `‖f‖ ^ 2 = ‖f.toHardy‖ ^ 2 + ‖f.derivHardy‖ ^ 2`. -/
theorem norm_sq_eq (f : HardySobolevSpace) :
    ‖f‖ ^ 2 = ‖f.toHardy‖ ^ 2 + ‖f.derivHardy‖ ^ 2 := by
  change ‖WithLp.toLp 2 (f.toHardy, f.derivHardy)‖ ^ 2 = _
  rw [WithLp.prod_norm_sq_eq_of_L2]
  rfl

/-- The norm of `f.toHardy` is bounded by `‖f‖`. -/
theorem norm_toHardy_le (f : HardySobolevSpace) : ‖f.toHardy‖ ≤ ‖f‖ := by
  have h := norm_sq_eq f
  nlinarith [sq_nonneg ‖f.derivHardy‖, norm_nonneg f, norm_nonneg f.toHardy]

/-- The norm of `f.derivHardy` is bounded by `‖f‖`. -/
theorem norm_derivHardy_le (f : HardySobolevSpace) : ‖f.derivHardy‖ ≤ ‖f‖ := by
  have h := norm_sq_eq f
  nlinarith [sq_nonneg ‖f.toHardy‖, norm_nonneg f, norm_nonneg f.derivHardy]

/-- The canonical linear isometry `toWithLpLI : HardySobolevSpace →ₗᵢ[ℂ] WithLp 2 (H² × H²)`. -/
@[expose]
def toWithLpLI :
    HardySobolevSpace →ₗᵢ[ℂ] WithLp 2 (TauCeti.HardySpace × TauCeti.HardySpace) where
  toLinearMap := toWithLp
  norm_map' _ := rfl

private theorem range_toWithLp_eq :
    (LinearMap.range toWithLp : Set (WithLp 2 (TauCeti.HardySpace × TauCeti.HardySpace))) =
      {p | (WithLp.ofLp p).1 =
        (WithLp.ofLp p).1.diskFunction 0 • TauCeti.hardyBasis 0 +
          PaperLib.HardySpace.volterraOp (WithLp.ofLp p).2} := by
  ext p
  simp only [SetLike.mem_coe, LinearMap.mem_range, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨f, rfl⟩
    exact f.toHardy_eq_const_add_volterraOp
  · intro hp
    refine ⟨ofZeroDeriv ((WithLp.ofLp p).1.diskFunction 0) (WithLp.ofLp p).2, ?_⟩
    apply WithLp.ofLp_injective
    exact Prod.ext hp.symm rfl

/-- `HardySobolevSpace` is a complete Hilbert space. -/
instance instCompleteSpace : CompleteSpace HardySobolevSpace := by
  have hclosed : IsClosed (LinearMap.range toWithLp :
      Set (WithLp 2 (TauCeti.HardySpace × TauCeti.HardySpace))) := by
    rw [range_toWithLp_eq]
    have hc1 : Continuous fun p : WithLp 2 (TauCeti.HardySpace × TauCeti.HardySpace) ↦
        (WithLp.ofLp p).1 :=
      continuous_fst.comp (WithLp.prod_continuous_ofLp 2 _ _)
    have hc2 : Continuous fun p : WithLp 2 (TauCeti.HardySpace × TauCeti.HardySpace) ↦
        (WithLp.ofLp p).2 :=
      continuous_snd.comp (WithLp.prod_continuous_ofLp 2 _ _)
    have hc0 : Continuous fun p : WithLp 2 (TauCeti.HardySpace × TauCeti.HardySpace) ↦
        (WithLp.ofLp p).1.diskFunction 0 := by
      have h :=
        (TauCeti.HardySpace.diskEvaluation ⟨0, mem_ball_self zero_lt_one⟩).continuous.comp hc1
      exact h.congr fun p ↦ TauCeti.HardySpace.diskEvaluation_apply _ _
    exact isClosed_eq hc1 ((hc0.smul continuous_const).add
      (PaperLib.HardySpace.volterraOp.continuous.comp hc2))
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hu' : CauchySeq (fun n ↦ toWithLpLI (u n)) :=
    toWithLpLI.isometry.uniformContinuous.comp_cauchySeq hu
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hu'
  have hy_mem : y ∈ (LinearMap.range toWithLp :
      Set (WithLp 2 (TauCeti.HardySpace × TauCeti.HardySpace))) :=
    hclosed.mem_of_tendsto hy (Eventually.of_forall fun n ↦ ⟨u n, rfl⟩)
  rcases hy_mem with ⟨f, rfl⟩
  refine ⟨f, ?_⟩
  rw [tendsto_iff_dist_tendsto_zero] at hy ⊢
  exact hy.congr fun n ↦ toWithLpLI.isometry.dist_eq (u n) f

/-- The bounded forgetful map `f ↦ f.toHardy` from $\mathcal{S}^2(\mathbb{D})$ to
$H^2(\mathbb{D})$. -/
@[expose]
def toHardyCLM : HardySobolevSpace →L[ℂ] TauCeti.HardySpace :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ f.toHardy
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 fun f ↦ by rw [one_mul]; exact norm_toHardy_le f

/-- The bounded differentiation operator $D : \mathcal{S}^2(\mathbb{D}) \to H^2(\mathbb{D})$. -/
@[expose]
def derivCLM : HardySobolevSpace →L[ℂ] TauCeti.HardySpace :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ f.derivHardy
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 fun f ↦ by rw [one_mul]; exact norm_derivHardy_le f

@[simp, grind =] theorem toHardyCLM_apply (f : HardySobolevSpace) :
    toHardyCLM f = f.toHardy := rfl

@[simp, grind =] theorem derivCLM_apply (f : HardySobolevSpace) :
    derivCLM f = f.derivHardy := rfl

/-- The monomial $z \mapsto z^n$ in `HardySobolevSpace`. -/
@[expose]
def monomial (n : ℕ) : HardySobolevSpace where
  toHardy := TauCeti.hardyBasis n
  derivHardy := match n with
    | 0 => 0
    | k + 1 => ((k + 1 : ℕ) : ℂ) • TauCeti.hardyBasis k
  deriv_eq' z _ := by
    have hfun : (TauCeti.hardyBasis n).diskFunction = fun w : ℂ ↦ w ^ n :=
      funext (TauCeti.HardySpace.diskFunction_hardyBasis n)
    rw [hfun]
    cases n with
    | zero => simp
    | succ k =>
      have hd : HasDerivAt (fun w : ℂ ↦ w ^ (k + 1)) (((k + 1 : ℕ) : ℂ) * z ^ k) z := by
        simpa using hasDerivAt_pow (k + 1) z
      rw [hd.deriv, TauCeti.HardySpace.diskFunction_smul,
        TauCeti.HardySpace.diskFunction_hardyBasis]

@[simp, grind =] theorem toHardy_monomial (n : ℕ) :
    (monomial n).toHardy = TauCeti.hardyBasis n := rfl

@[simp, grind =] theorem derivHardy_monomial_zero :
    (monomial 0).derivHardy = 0 := rfl

@[simp, grind =] theorem derivHardy_monomial_succ (k : ℕ) :
    (monomial (k + 1)).derivHardy = ((k + 1 : ℕ) : ℂ) • TauCeti.hardyBasis k := rfl

/-- Squared norm of the monomial $z^n$ in $\mathcal{S}^2(\mathbb{D})$:
`‖monomial n‖ ^ 2 = 1 + n ^ 2`. -/
theorem norm_monomial_sq (n : ℕ) : ‖monomial n‖ ^ 2 = 1 + (n : ℝ) ^ 2 := by
  rw [norm_sq_eq, toHardy_monomial, TauCeti.hardyBasis.orthonormal.1 n, one_pow]
  cases n with
  | zero => simp
  | succ k =>
    rw [derivHardy_monomial_succ, norm_smul, TauCeti.hardyBasis.orthonormal.1 k, mul_one,
      _root_.Complex.norm_natCast]

/-- `HardySobolevSpace` is nontrivial (witnessed by `monomial 0 ≠ 0`). -/
instance instNontrivial : Nontrivial HardySobolevSpace :=
  ⟨⟨monomial 0, 0, fun h ↦ by
    have hn := congrArg norm h
    have hsq := norm_monomial_sq 0
    rw [hn, norm_zero] at hsq
    norm_num at hsq⟩⟩

end CoreStructure

end HardySobolevSpace

end PaperLib.Complex
