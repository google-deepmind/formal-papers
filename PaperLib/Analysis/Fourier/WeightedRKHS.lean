module

public import PaperLib.Analysis.PositiveDefinite.Aronszajn
public import PaperLib.Analysis.PositiveDefinite.StrictPosDef
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.LinearAlgebra.Matrix.Circulant
public import Mathlib.NumberTheory.ZetaValues

import PaperLib.Analysis.Fourier.TorusMultiplier
import Mathlib.Analysis.PSeries
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.Analysis.Fourier.Torus.Decay
import TauCeti.Analysis.Fourier.Torus.FourierCoeff

/-!
# Weighted Fourier RKHS, Optimal Kernel Interpolation, Circulant DFT, and Bernoulli Kernels

Multivariate periodic RKHS and kernel-approximation infrastructure on
`UnitAddTorus (Fin d) = Fin d → ℝ / ℤ`: weighted Fourier Hilbert spaces `WeightedFourierSpace d r`,
RKHS worst-case error and Micchelli–Rivlin–Winograd optimality of kernel interpolation, circulant
DFT diagonalization and inversion, and Bernoulli polynomial closed forms for integer-smoothness
Korobov kernels.

## Main declarations

* `UnitAddTorus.WeightedFourierSpace`, `toLpEquiv`, `inner_eq_tsum`, `norm_sq_eq_tsum`,
  `fourierMode`, `norm_sq_fourierMode`, `inner_fourierMode`, `toL2`, `mFourierCoeff_toL2`,
  `norm_toL2_sq_eq_tsum`, `norm_toL2_fourierMode`, `inner_toL2_fourierMode`, `evalFun`,
  `continuous_evalFun`, `toL2_eq_ae_evalFun`, `instRKHS`, `kernel_eq_tsum`, `kernel_eq_sub_zero`,
  `isStrictlyPosDef_kernel`, `freqProj`, `norm_toL2_sub_sq_eq_add`
  (in `UnitAddTorus.WeightedFourierSpace`).
* `RKHS.worstCaseError`, `RKHS.worstCaseError_nonneg`, `RKHS.norm_sub_le_worstCaseError`,
  `RKHS.worstCaseError_le_iff`, `RKHS.kernelInterp`, `RKHS.kernelInterp_apply_sample`,
  `RKHS.kernelInterp_eq_of_samples_eq`, `RKHS.kernelInterp_eq_sum_inv_mulVec`,
  `RKHS.worstCaseError_kernelInterp_le`.
* `Matrix.unnormalizedDftMatrix`, `Matrix.unnormalizedDftMatrix_mul_conjTranspose`,
  `Matrix.conjTranspose_unnormalizedDftMatrix_mul`,
  `Matrix.circulant_eq_dft_diagonal_conjTranspose`,
  `Matrix.isUnit_circulant_iff_forall_dft_ne_zero`,
  `Matrix.circulant_inv_eq_dft_diagonal_inv_conjTranspose`.
* `UnitAddTorus.bernoulliEta`, `UnitAddTorus.hasSum_bernoulliEta`,
  `UnitAddTorus.tsum_korobov_kernel_eq_bernoulli`.
* `UnitAddTorus.WeightedFourierSpace.korobovWitness_dimOne`,
  `UnitAddTorus.WeightedFourierSpace.korobovWitness_dimTwo`,
  `Matrix.circulant_dft_finTwo_witnesses`.

## References

* Felix Bartel, Alexander D. Gilbert, Frances Y. Kuo, Ian H. Sloan, *Minimal Subsampled Rank-1
  Lattices for Multivariate Approximation with Optimal Convergence Rate*, arXiv:2506.07729
  (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Complex Filter MeasureTheory
open scoped ComplexConjugate ComplexOrder ENNReal InnerProductSpace Matrix

/-! ### 1. Weighted Fourier Hilbert Space on `UnitAddTorus (Fin d)` -/

namespace UnitAddTorus

/-- The **weighted Fourier Hilbert space** on `UnitAddTorus (Fin d)` with frequency weight
`r : (Fin d → ℤ) → ℝ`, consisting of coefficient sequences `coeff : (Fin d → ℤ) → ℂ` satisfying
`∑_h r(h) ‖coeff h‖² < ∞`. -/
@[ext]
structure WeightedFourierSpace (d : ℕ) (r : (Fin d → ℤ) → ℝ) where
  /-- The sequence of complex Fourier coefficients indexed by `Fin d → ℤ`. -/
  coeff : (Fin d → ℤ) → ℂ
  /-- Weighted square-summability of the Fourier coefficients. -/
  summable_weighted_sq : Summable (fun h ↦ r h * ‖coeff h‖ ^ 2)

namespace WeightedFourierSpace

section Basic

variable {d : ℕ} {r : (Fin d → ℤ) → ℝ}

/-- Definitional projection identity for `WeightedFourierSpace.coeff`. -/
theorem coeff_def (c : (Fin d → ℤ) → ℂ) (hc : Summable fun h ↦ r h * ‖c h‖ ^ 2) :
    (WeightedFourierSpace.mk c hc).coeff = c := by rfl

/-- Injectivity of `WeightedFourierSpace.coeff`. -/
theorem coeff_injective : Function.Injective (coeff (d := d) (r := r)) :=
  fun _ _ h ↦ WeightedFourierSpace.ext h

/-- Zero element of `WeightedFourierSpace d r`. -/
instance instZero : Zero (WeightedFourierSpace d r) := ⟨⟨0, by simp⟩⟩

/-- Pointwise negation in `WeightedFourierSpace d r`. -/
instance instNeg : Neg (WeightedFourierSpace d r) :=
  ⟨fun f ↦ ⟨-f.coeff, f.summable_weighted_sq.congr fun h ↦ by simp⟩⟩

/-- Complex scalar multiplication on `WeightedFourierSpace d r`. -/
instance instSMulComplex : SMul ℂ (WeightedFourierSpace d r) :=
  ⟨fun c f ↦ ⟨c • f.coeff, (f.summable_weighted_sq.mul_left (‖c‖ ^ 2)).congr fun h ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow]; ring⟩⟩

/-- Natural-number scalar multiplication on `WeightedFourierSpace d r`. -/
instance instSMulNat : SMul ℕ (WeightedFourierSpace d r) := ⟨fun n f ↦ (n : ℂ) • f⟩

/-- Integer scalar multiplication on `WeightedFourierSpace d r`. -/
instance instSMulInt : SMul ℤ (WeightedFourierSpace d r) := ⟨fun n f ↦ (n : ℂ) • f⟩

@[simp, grind =] theorem coeff_zero (h : Fin d → ℤ) :
    (0 : WeightedFourierSpace d r).coeff h = 0 := by rfl

@[simp, grind =] theorem coeff_neg (f : WeightedFourierSpace d r) (h : Fin d → ℤ) :
    (-f).coeff h = -f.coeff h := by rfl

@[simp, grind =] theorem coeff_smul (c : ℂ) (f : WeightedFourierSpace d r) (h : Fin d → ℤ) :
    (c • f).coeff h = c * f.coeff h := by rfl

/-- The `h`-th **Fourier mode** (Kronecker delta at `h`) in `WeightedFourierSpace d r`. -/
def fourierMode (h : Fin d → ℤ) : WeightedFourierSpace d r where
  coeff := Pi.single h 1
  summable_weighted_sq := summable_of_ne_finset_zero (s := {h}) fun k hk ↦ by
    simp [Pi.single_eq_of_ne (Finset.notMem_singleton.mp hk)]

/-- Definitional unfolding of `fourierMode`. -/
theorem fourierMode_def (h : Fin d → ℤ) :
    (fourierMode (d := d) (r := r) h).coeff = Pi.single h 1 := by rfl

@[simp, grind =] theorem coeff_fourierMode (h k : Fin d → ℤ) :
    (fourierMode (d := d) (r := r) h).coeff k = if k = h then 1 else 0 := by
  simp [fourierMode, Pi.single_apply]

/-- Pointwise Fourier-series evaluation `evalFun f x = ∑_h f.coeff h * mFourier h x`. -/
def evalFun (f : WeightedFourierSpace d r) (x : UnitAddTorus (Fin d)) : ℂ :=
  ∑' h : Fin d → ℤ, f.coeff h * UnitAddTorus.mFourier h x

/-- Definitional unfolding of `evalFun`. -/
theorem evalFun_def (f : WeightedFourierSpace d r) :
    evalFun f = fun x ↦ ∑' h : Fin d → ℤ, f.coeff h * UnitAddTorus.mFourier h x := by rfl

@[simp, grind =] theorem evalFun_apply (f : WeightedFourierSpace d r) (x : UnitAddTorus (Fin d)) :
    evalFun f x = ∑' h : Fin d → ℤ, f.coeff h * UnitAddTorus.mFourier h x := by rfl

end Basic

section HilbertSpace

variable {d : ℕ} {r : (Fin d → ℤ) → ℝ} [hr : Fact (∀ h, 0 < r h)]

/-- Pointwise addition in `WeightedFourierSpace d r`. -/
instance instAdd : Add (WeightedFourierSpace d r) :=
  ⟨fun f g ↦ ⟨f.coeff + g.coeff,
    ((f.summable_weighted_sq.add g.summable_weighted_sq).mul_left 2).of_nonneg_of_le
      (fun h ↦ mul_nonneg (hr.out h).le (sq_nonneg _)) fun h ↦ by
        rw [Pi.add_apply]
        have htri : ‖f.coeff h + g.coeff h‖ ^ 2 ≤ 2 * (‖f.coeff h‖ ^ 2 + ‖g.coeff h‖ ^ 2) := by
          nlinarith [norm_add_le (f.coeff h) (g.coeff h), sq_nonneg (‖f.coeff h‖ - ‖g.coeff h‖),
            norm_nonneg (f.coeff h), norm_nonneg (g.coeff h), norm_nonneg (f.coeff h + g.coeff h)]
        linarith [mul_le_mul_of_nonneg_left htri (hr.out h).le]⟩⟩

/-- Pointwise subtraction in `WeightedFourierSpace d r`. -/
instance instSub : Sub (WeightedFourierSpace d r) :=
  ⟨fun f g ↦ ⟨f.coeff - g.coeff,
    ((f.summable_weighted_sq.add g.summable_weighted_sq).mul_left 2).of_nonneg_of_le
      (fun h ↦ mul_nonneg (hr.out h).le (sq_nonneg _)) fun h ↦ by
        rw [Pi.sub_apply]
        have htri : ‖f.coeff h - g.coeff h‖ ^ 2 ≤ 2 * (‖f.coeff h‖ ^ 2 + ‖g.coeff h‖ ^ 2) := by
          nlinarith [norm_sub_le (f.coeff h) (g.coeff h), sq_nonneg (‖f.coeff h‖ - ‖g.coeff h‖),
            norm_nonneg (f.coeff h), norm_nonneg (g.coeff h), norm_nonneg (f.coeff h - g.coeff h)]
        linarith [mul_le_mul_of_nonneg_left htri (hr.out h).le]⟩⟩

@[simp, grind =] theorem coeff_add (f g : WeightedFourierSpace d r) (h : Fin d → ℤ) :
    (f + g).coeff h = f.coeff h + g.coeff h := by rfl

@[simp, grind =] theorem coeff_sub (f g : WeightedFourierSpace d r) (h : Fin d → ℤ) :
    (f - g).coeff h = f.coeff h - g.coeff h := by rfl

/-- Additive commutative group structure on `WeightedFourierSpace d r`. -/
instance instAddCommGroup : AddCommGroup (WeightedFourierSpace d r) :=
  coeff_injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun f n ↦ by ext h; change (n : ℂ) * f.coeff h = (n • f.coeff) h; simp)
    (fun f n ↦ by ext h; change (n : ℂ) * f.coeff h = (n • f.coeff) h; simp)

/-- Complex vector-space structure on `WeightedFourierSpace d r`. -/
instance instModuleComplex : Module ℂ (WeightedFourierSpace d r) :=
  coeff_injective.module ℂ ⟨⟨coeff, rfl⟩, fun _ _ ↦ rfl⟩ fun _ _ ↦ rfl

@[simp] theorem coeff_sum {ι : Type*} (s : Finset ι) (f : ι → WeightedFourierSpace d r)
    (h : Fin d → ℤ) : (∑ i ∈ s, f i).coeff h = ∑ i ∈ s, (f i).coeff h := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Complex-linear weighting map `WeightedFourierSpace d r →ₗ[ℂ] ℓ²(ℤᵈ, ℂ)`. -/
def toLpLin : WeightedFourierSpace d r →ₗ[ℂ] lp (fun _ : Fin d → ℤ ↦ ℂ) 2 where
  toFun f := ⟨fun h ↦ ((Real.sqrt (r h) : ℝ) : ℂ) * f.coeff h, by
    rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
    exact f.summable_weighted_sq.congr fun h ↦ by
      simp only [ENNReal.toReal_ofNat, Real.rpow_two, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (hr.out h).le]⟩
  map_add' f g := by
    ext h; change ((Real.sqrt (r h) : ℝ) : ℂ) * (f + g).coeff h =
      ((Real.sqrt (r h) : ℝ) : ℂ) * f.coeff h + ((Real.sqrt (r h) : ℝ) : ℂ) * g.coeff h
    rw [coeff_add, mul_add]
  map_smul' c f := by
    ext h; change ((Real.sqrt (r h) : ℝ) : ℂ) * (c • f).coeff h =
      c * (((Real.sqrt (r h) : ℝ) : ℂ) * f.coeff h)
    rw [coeff_smul]; ring

/-- Injectivity of `toLpLin`. -/
theorem toLpLin_injective : Function.Injective (toLpLin (d := d) (r := r)) := fun f g hfg ↦ by
  ext h
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hr.out h)).ne')
    (congrArg (fun u : lp (fun _ : Fin d → ℤ ↦ ℂ) 2 ↦ u h) hfg)

/-- Normed additive commutative group structure transported along `toLpLin`. -/
instance instNormedAddCommGroup : NormedAddCommGroup (WeightedFourierSpace d r) :=
  fast_instance% NormedAddCommGroup.induced _ _ toLpLin toLpLin_injective

/-- Complex normed space structure transported along `toLpLin`. -/
instance instNormedSpace : NormedSpace ℂ (WeightedFourierSpace d r) :=
  fast_instance% NormedSpace.induced ℂ _ _ toLpLin

/-- Complex inner-product space structure transported along `toLpLin`. -/
instance instInnerProductSpace : InnerProductSpace ℂ (WeightedFourierSpace d r) :=
  fast_instance% InnerProductSpace.induced (toLpLin (d := d) (r := r))

/-- Linear isometric equivalence `WeightedFourierSpace d r ≃ₗᵢ[ℂ] ℓ²(ℤᵈ, ℂ)` sending `f` to
`h ↦ √(r h) * f.coeff h`. -/
def toLpEquiv : WeightedFourierSpace d r ≃ₗᵢ[ℂ] lp (fun _ : Fin d → ℤ ↦ ℂ) 2 where
  toLinearMap := toLpLin
  invFun u := ⟨fun h ↦ (((Real.sqrt (r h))⁻¹ : ℝ) : ℂ) * u h, by
    refine ((memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mp u.memℓp).congr fun h ↦ ?_
    have hrpos := hr.out h
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), mul_pow, inv_pow, Real.sq_sqrt hrpos.le]
    rw [← mul_assoc, mul_inv_cancel₀ hrpos.ne', one_mul]⟩
  left_inv f := by
    ext h; change (((Real.sqrt (r h))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (r h) : ℝ) : ℂ) * f.coeff h) = _
    rw [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ (Real.sqrt_pos.mpr (hr.out h)).ne',
      Complex.ofReal_one, one_mul]
  right_inv u := by
    ext h; change ((Real.sqrt (r h) : ℝ) : ℂ) * ((((Real.sqrt (r h))⁻¹ : ℝ) : ℂ) * u h) = _
    rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ (Real.sqrt_pos.mpr (hr.out h)).ne',
      Complex.ofReal_one, one_mul]
  norm_map' _ := rfl

@[simp, grind =] theorem toLpEquiv_apply (f : WeightedFourierSpace d r) (h : Fin d → ℤ) :
    toLpEquiv f h = ((Real.sqrt (r h) : ℝ) : ℂ) * f.coeff h := by rfl

@[simp, grind =] theorem toLpEquiv_symm_coeff (u : lp (fun _ : Fin d → ℤ ↦ ℂ) 2) (h : Fin d → ℤ) :
    ((toLpEquiv (d := d) (r := r)).symm u).coeff h =
      (((Real.sqrt (r h))⁻¹ : ℝ) : ℂ) * u h := by rfl

/-- `WeightedFourierSpace d r` is a complete Hilbert space. -/
instance instCompleteSpace : CompleteSpace (WeightedFourierSpace d r) :=
  (toLpEquiv (d := d) (r := r)).toIsometryEquiv.completeSpace

/-- Series representation (`HasSum`) of the inner product on `WeightedFourierSpace d r`. -/
theorem hasSum_inner (f g : WeightedFourierSpace d r) :
    HasSum (fun h : Fin d → ℤ ↦ (r h : ℂ) * conj (f.coeff h) * g.coeff h) ⟪f, g⟫_ℂ := by
  have h := lp.hasSum_inner (𝕜 := ℂ) (toLpEquiv f) (toLpEquiv g)
  rw [toLpEquiv.inner_map_map] at h
  refine h.congr_fun fun h0 ↦ ?_
  rw [toLpEquiv_apply, toLpEquiv_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  have hsq : ((Real.sqrt (r h0) : ℝ) : ℂ) * ((Real.sqrt (r h0) : ℝ) : ℂ) = (r h0 : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hr.out h0).le]
  rw [← hsq]; ring

/-- Inner-product series identity on `WeightedFourierSpace d r`. -/
theorem inner_eq_tsum (f g : WeightedFourierSpace d r) :
    ⟪f, g⟫_ℂ = ∑' h : Fin d → ℤ, (r h : ℂ) * conj (f.coeff h) * g.coeff h :=
  (hasSum_inner f g).tsum_eq.symm

/-- Series representation (`HasSum`) of the squared norm on `WeightedFourierSpace d r`. -/
theorem hasSum_norm_sq (f : WeightedFourierSpace d r) :
    HasSum (fun h : Fin d → ℤ ↦ r h * ‖f.coeff h‖ ^ 2) (‖f‖ ^ 2) := by
  have h := Complex.reCLM.hasSum (hasSum_inner f f)
  have hL : (fun h0 ↦ Complex.reCLM ((r h0 : ℂ) * conj (f.coeff h0) * f.coeff h0)) =
      fun h0 ↦ r h0 * ‖f.coeff h0‖ ^ 2 := funext fun h0 ↦ by
    rw [Complex.reCLM_apply, mul_assoc, Complex.conj_mul', ← Complex.ofReal_pow,
      ← Complex.ofReal_mul, Complex.ofReal_re]
  have hR : Complex.reCLM ⟪f, f⟫_ℂ = ‖f‖ ^ 2 := by
    rw [Complex.reCLM_apply, ← RCLike.re_eq_complex_re, inner_self_eq_norm_sq]
  rwa [hL, hR] at h

/-- Squared-norm series identity on `WeightedFourierSpace d r`. -/
theorem norm_sq_eq_tsum (f : WeightedFourierSpace d r) :
    ‖f‖ ^ 2 = ∑' h : Fin d → ℤ, r h * ‖f.coeff h‖ ^ 2 :=
  (hasSum_norm_sq f).tsum_eq.symm

@[simp] theorem norm_sq_fourierMode (h : Fin d → ℤ) :
    ‖(fourierMode h : WeightedFourierSpace d r)‖ ^ 2 = r h := by
  rw [norm_sq_eq_tsum, tsum_eq_single h] <;> simp +contextual

/-- Norm of the `h`-th Fourier mode in `WeightedFourierSpace d r`. -/
theorem norm_fourierMode (h : Fin d → ℤ) :
    ‖(fourierMode h : WeightedFourierSpace d r)‖ = Real.sqrt (r h) := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_fourierMode]

@[simp] theorem inner_fourierMode (h : Fin d → ℤ) (f : WeightedFourierSpace d r) :
    ⟪(fourierMode h : WeightedFourierSpace d r), f⟫_ℂ = (r h : ℂ) * f.coeff h := by
  rw [inner_eq_tsum, tsum_eq_single h] <;> simp +contextual

/-- Orthogonality of distinct Fourier modes in `WeightedFourierSpace d r`. -/
theorem inner_fourierMode_fourierMode (h k : Fin d → ℤ) :
    ⟪(fourierMode h : WeightedFourierSpace d r), fourierMode k⟫_ℂ =
      if h = k then (r h : ℂ) else 0 := by
  rw [inner_fourierMode, coeff_fourierMode]; split_ifs <;> simp

/-- Finite-frequency orthogonal projection onto modes in `B : Finset (Fin d → ℤ)`. -/
def freqProj (B : Finset (Fin d → ℤ)) :
    WeightedFourierSpace d r →L[ℂ] WeightedFourierSpace d r :=
  let L : WeightedFourierSpace d r →ₗ[ℂ] WeightedFourierSpace d r :=
    { toFun := fun f ↦
        ⟨fun h ↦ if h ∈ B then f.coeff h else 0,
          summable_of_ne_finset_zero (s := B) fun h hh ↦ by simp [hh]⟩
      map_add' := fun f g ↦ by
        ext h; change (if h ∈ B then (f + g).coeff h else 0) =
          (if h ∈ B then f.coeff h else 0) + (if h ∈ B then g.coeff h else 0)
        by_cases hh : h ∈ B <;> simp [hh]
      map_smul' := fun c f ↦ by
        ext h; change (if h ∈ B then (c • f).coeff h else 0) =
          c * (if h ∈ B then f.coeff h else 0)
        by_cases hh : h ∈ B <;> simp [hh] }
  L.mkContinuous 1 fun f ↦ by
    rw [one_mul]
    have hsq : ‖L f‖ ^ 2 ≤ ‖f‖ ^ 2 := by
      rw [norm_sq_eq_tsum, norm_sq_eq_tsum]
      refine Summable.tsum_le_tsum (fun h ↦ ?_) (L f).summable_weighted_sq f.summable_weighted_sq
      change r h * ‖if h ∈ B then f.coeff h else 0‖ ^ 2 ≤ r h * ‖f.coeff h‖ ^ 2
      by_cases hh : h ∈ B <;> simp [hh, mul_nonneg (hr.out h).le (sq_nonneg _)]
    nlinarith [norm_nonneg f, norm_nonneg (L f)]

@[simp, grind =] theorem coeff_freqProj (B : Finset (Fin d → ℤ))
    (f : WeightedFourierSpace d r) (h : Fin d → ℤ) :
    (freqProj B f).coeff h = if h ∈ B then f.coeff h else 0 := by rfl

/-- Finite-sum expansion of `freqProj B f` in terms of `fourierMode`. -/
theorem freqProj_eq_sum_fourierMode (B : Finset (Fin d → ℤ)) (f : WeightedFourierSpace d r) :
    freqProj B f = ∑ h ∈ B, f.coeff h • fourierMode h := by
  ext k; rw [coeff_freqProj, coeff_sum]; simp only [coeff_smul, coeff_fourierMode]
  by_cases hk : k ∈ B
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hk).elim, Finset.sum_eq_single k]
    · simp
    · intro h _ hne; simp [hne.symm]
    · intro h; exact absurd hk h
  · rw [ite_eq_right_iff.mpr fun h ↦ (hk h).elim]
    exact (Finset.sum_eq_zero fun h hh ↦ by simp [show k ≠ h from fun heq ↦ hk (heq ▸ hh)]).symm

@[simp] theorem freqProj_idempotent (B : Finset (Fin d → ℤ)) (f : WeightedFourierSpace d r) :
    freqProj B (freqProj B f) = freqProj B f := by ext h; by_cases hh : h ∈ B <;> simp [hh]

end HilbertSpace

section RKHSTheory

variable {d : ℕ} {r : (Fin d → ℤ) → ℝ} [hr : Fact (∀ h, 0 < r h)]
  [hr_inv : Fact (Summable fun h ↦ (r h)⁻¹)]

/-- Absolute summability of the Fourier coefficients under `∑_h r(h)⁻¹ < ∞`. -/
theorem summable_norm_coeff (f : WeightedFourierSpace d r) :
    Summable fun h : Fin d → ℤ ↦ ‖f.coeff h‖ := by
  refine ((hr_inv.out.add f.summable_weighted_sq).div_const 2).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun h ↦ ?_
  have hpos := hr.out h
  have hsq : Real.sqrt (r h)⁻¹ * (Real.sqrt (r h) * ‖f.coeff h‖) = ‖f.coeff h‖ := by
    rw [← mul_assoc, ← Real.sqrt_mul (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne',
      Real.sqrt_one, one_mul]
  have hamgm : 2 * (Real.sqrt (r h)⁻¹ * (Real.sqrt (r h) * ‖f.coeff h‖)) ≤
      (Real.sqrt (r h)⁻¹) ^ 2 + (Real.sqrt (r h) * ‖f.coeff h‖) ^ 2 := by
    nlinarith [sq_nonneg (Real.sqrt (r h)⁻¹ - Real.sqrt (r h) * ‖f.coeff h‖)]
  rw [hsq, Real.sq_sqrt (inv_nonneg.mpr hpos.le), mul_pow, Real.sq_sqrt hpos.le] at hamgm
  linarith

private lemma tsum_inv_pos : 0 < ∑' h : Fin d → ℤ, (r h)⁻¹ :=
  lt_of_lt_of_le (inv_pos.mpr (hr.out 0))
    (hr_inv.out.le_tsum 0 fun h _ ↦ inv_nonneg.mpr (hr.out h).le)

private lemma norm_coeff_sq_le (f : WeightedFourierSpace d r) (h : Fin d → ℤ) :
    ‖f.coeff h‖ ^ 2 ≤ (∑' k : Fin d → ℤ, (r k)⁻¹) * (r h * ‖f.coeff h‖ ^ 2) := by
  have h1 : 1 ≤ (∑' k : Fin d → ℤ, (r k)⁻¹) * r h := by
    simpa [inv_mul_cancel₀ (hr.out h).ne'] using
      mul_le_mul_of_nonneg_right (hr_inv.out.le_tsum h fun k _ ↦ inv_nonneg.mpr (hr.out k).le)
        (hr.out h).le
  linarith [mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖f.coeff h‖)]

/-- Square-summability of the unweighted Fourier coefficients of `f : WeightedFourierSpace d r`. -/
theorem summable_norm_coeff_sq (f : WeightedFourierSpace d r) :
    Summable fun h : Fin d → ℤ ↦ ‖f.coeff h‖ ^ 2 :=
  (f.summable_weighted_sq.mul_left (∑' k, (r k)⁻¹)).of_nonneg_of_le (fun _ ↦ sq_nonneg _)
    (norm_coeff_sq_le f)

/-- Cauchy–Schwarz `ℓ¹` bound `∑_h ‖f.coeff h‖ ≤ √(∑_h r(h)⁻¹) * ‖f‖`. -/
theorem tsum_norm_coeff_le (f : WeightedFourierSpace d r) :
    ∑' h : Fin d → ℤ, ‖f.coeff h‖ ≤ Real.sqrt (∑' h : Fin d → ℤ, (r h)⁻¹) * ‖f‖ := by
  refine (summable_norm_coeff f).tsum_le_of_sum_le fun s ↦ ?_
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s
    (fun h ↦ Real.sqrt (r h)⁻¹) (fun h ↦ Real.sqrt (r h) * ‖f.coeff h‖)
  have hL : ∑ h ∈ s, Real.sqrt (r h)⁻¹ * (Real.sqrt (r h) * ‖f.coeff h‖) =
      ∑ h ∈ s, ‖f.coeff h‖ := Finset.sum_congr rfl fun h _ ↦ by
    have hpos := hr.out h
    rw [← mul_assoc, ← Real.sqrt_mul (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne',
      Real.sqrt_one, one_mul]
  have hR1 : ∑ h ∈ s, (Real.sqrt (r h)⁻¹) ^ 2 ≤ ∑' h : Fin d → ℤ, (r h)⁻¹ := by
    simpa only [Real.sq_sqrt (inv_nonneg.mpr (hr.out _).le)] using
      hr_inv.out.sum_le_tsum s fun h _ ↦ inv_nonneg.mpr (hr.out h).le
  have hR2 : ∑ h ∈ s, (Real.sqrt (r h) * ‖f.coeff h‖) ^ 2 ≤ ‖f‖ ^ 2 := by
    rw [norm_sq_eq_tsum, show (fun h ↦ (Real.sqrt (r h) * ‖f.coeff h‖) ^ 2) =
      fun h ↦ r h * ‖f.coeff h‖ ^ 2 from funext fun h ↦ by rw [mul_pow, Real.sq_sqrt (hr.out h).le]]
    exact f.summable_weighted_sq.sum_le_tsum s fun h _ ↦ mul_nonneg (hr.out h).le (sq_nonneg _)
  rw [hL] at hcs
  have hprod : (∑ h ∈ s, ‖f.coeff h‖) ^ 2 ≤ (Real.sqrt (∑' h : Fin d → ℤ, (r h)⁻¹) * ‖f‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt tsum_inv_pos.le]
    exact hcs.trans (mul_le_mul hR1 hR2 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) tsum_inv_pos.le)
  nlinarith [Finset.sum_nonneg (f := fun h ↦ ‖f.coeff h‖) (s := s) fun _ _ ↦ norm_nonneg _,
    mul_nonneg (Real.sqrt_nonneg (∑' h : Fin d → ℤ, (r h)⁻¹)) (norm_nonneg f)]

private lemma lp_norm_sq_eq_tsum (u : lp (fun _ : Fin d → ℤ ↦ ℂ) 2) :
    ‖u‖ ^ 2 = ∑' h : Fin d → ℤ, ‖u h‖ ^ 2 := by
  have h := Complex.reCLM.hasSum (lp.hasSum_inner (𝕜 := ℂ) u u)
  have hL : (fun h0 ↦ Complex.reCLM ⟪u h0, u h0⟫_ℂ) = fun h0 ↦ ‖u h0‖ ^ 2 := funext fun h0 ↦ by
    rw [Complex.reCLM_apply, ← RCLike.re_eq_complex_re, inner_self_eq_norm_sq]
  have hR : Complex.reCLM ⟪u, u⟫_ℂ = ‖u‖ ^ 2 := by
    rw [Complex.reCLM_apply, ← RCLike.re_eq_complex_re, inner_self_eq_norm_sq]
  rw [hL, hR] at h; exact h.tsum_eq.symm

private def lpCastMeasure {μ₁ μ₂ : Measure (UnitAddTorus (Fin d))} (h : μ₁ = μ₂) :
    Lp ℂ 2 μ₁ ≃ₗᵢ[ℂ] Lp ℂ 2 μ₂ := h ▸ LinearIsometryEquiv.refl ℂ (Lp ℂ 2 μ₁)

private theorem mFourierCoeff_lpCastMeasure {μ₁ μ₂ : Measure (UnitAddTorus (Fin d))} (h : μ₁ = μ₂)
    (f : Lp ℂ 2 μ₁) (n : Fin d → ℤ) :
    UnitAddTorus.mFourierCoeff (lpCastMeasure h f) n = UnitAddTorus.mFourierCoeff f n := by
  subst h; rfl

private def mFourierReprVol :
    Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d))) ≃ₗᵢ[ℂ] lp (fun _ : Fin d → ℤ ↦ ℂ) 2 :=
  (lpCastMeasure (TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle (d := Fin d))).trans
    UnitAddTorus.mFourierBasis.repr

private theorem mFourierReprVol_apply (f : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d))))
    (h : Fin d → ℤ) : mFourierReprVol f h = UnitAddTorus.mFourierCoeff f h :=
  (UnitAddTorus.mFourierBasis_repr _ h).trans (mFourierCoeff_lpCastMeasure _ f h)

private def toUnweightedLp : WeightedFourierSpace d r →L[ℂ] lp (fun _ : Fin d → ℤ ↦ ℂ) 2 :=
  let L : WeightedFourierSpace d r →ₗ[ℂ] lp (fun _ : Fin d → ℤ ↦ ℂ) 2 :=
    { toFun := fun f ↦
        ⟨f.coeff, (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mpr
          (by simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using summable_norm_coeff_sq f)⟩
      map_add' := fun _ _ ↦ by ext h; rfl
      map_smul' := fun _ _ ↦ by ext h; rfl }
  L.mkContinuous (Real.sqrt (∑' k : Fin d → ℤ, (r k)⁻¹)) fun f ↦ by
    have hle : ‖L f‖ ^ 2 ≤ (Real.sqrt (∑' k : Fin d → ℤ, (r k)⁻¹) * ‖f‖) ^ 2 := by
      rw [lp_norm_sq_eq_tsum (L f), mul_pow, Real.sq_sqrt tsum_inv_pos.le, norm_sq_eq_tsum,
        ← tsum_mul_left]
      exact (summable_norm_coeff_sq f).tsum_le_tsum (norm_coeff_sq_le f)
        (f.summable_weighted_sq.mul_left _)
    nlinarith [norm_nonneg (L f), mul_nonneg (Real.sqrt_nonneg (∑' k : Fin d → ℤ, (r k)⁻¹))
      (norm_nonneg f)]

private theorem toUnweightedLp_apply (f : WeightedFourierSpace d r) (h : Fin d → ℤ) :
    toUnweightedLp f h = f.coeff h := rfl

/-- Continuous linear embedding of `WeightedFourierSpace d r` into
`L²(UnitAddTorus (Fin d), ℂ)` preserving Fourier coefficients. -/
def toL2 : WeightedFourierSpace d r →L[ℂ] Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d))) :=
  mFourierReprVol.symm.toLinearIsometry.toContinuousLinearMap.comp toUnweightedLp

@[simp, grind =] theorem mFourierCoeff_toL2 (f : WeightedFourierSpace d r) (h : Fin d → ℤ) :
    UnitAddTorus.mFourierCoeff (toL2 f) h = f.coeff h := by
  rw [← mFourierReprVol_apply]; simp [toL2, toUnweightedLp_apply]

/-- Injectivity of `toL2`. -/
theorem toL2_injective : Function.Injective (toL2 (d := d) (r := r)) := fun f g hfg ↦ by
  ext h; rw [← mFourierCoeff_toL2 f h, ← mFourierCoeff_toL2 g h, hfg]

/-- Parseval inner-product formula for `toL2`. -/
theorem inner_toL2_eq_tsum (f g : WeightedFourierSpace d r) :
    ⟪toL2 f, toL2 g⟫_ℂ = ∑' h : Fin d → ℤ, conj (f.coeff h) * g.coeff h := by
  rw [show ⟪toL2 f, toL2 g⟫_ℂ = ⟪toUnweightedLp f, toUnweightedLp g⟫_ℂ by simp [toL2]]
  refine (lp.hasSum_inner (𝕜 := ℂ) (toUnweightedLp f) (toUnweightedLp g)).tsum_eq.symm.trans
    (tsum_congr fun h ↦ ?_)
  rw [toUnweightedLp_apply, toUnweightedLp_apply, RCLike.inner_apply, mul_comm]

/-- Plancherel squared-norm formula for `toL2`: `‖toL2 f‖² = ∑_h ‖f.coeff h‖²`. -/
theorem norm_toL2_sq_eq_tsum (f : WeightedFourierSpace d r) :
    ‖toL2 f‖ ^ 2 = ∑' h : Fin d → ℤ, ‖f.coeff h‖ ^ 2 := by
  rw [show ‖toL2 f‖ = ‖toUnweightedLp f‖ by simp [toL2], lp_norm_sq_eq_tsum]
  exact tsum_congr fun h ↦ by rw [toUnweightedLp_apply]

@[simp] theorem norm_toL2_fourierMode (h : Fin d → ℤ) : ‖toL2 (fourierMode (r := r) h)‖ = 1 := by
  have hsq : ‖toL2 (fourierMode (r := r) h)‖ ^ 2 = 1 := by
    rw [norm_toL2_sq_eq_tsum, tsum_eq_single h] <;> simp +contextual
  nlinarith [norm_nonneg (toL2 (fourierMode (r := r) h))]

@[simp] theorem inner_toL2_fourierMode (h : Fin d → ℤ) (f : WeightedFourierSpace d r) :
    ⟪toL2 (fourierMode (r := r) h), toL2 f⟫_ℂ = f.coeff h := by
  rw [inner_toL2_eq_tsum, tsum_eq_single h] <;> simp +contextual

/-- `L²` orthogonal decomposition relative to `freqProj B`: for any `g` supported on `B`,
`‖toL2 (f - g)‖² = ‖toL2 (f - freqProj B f)‖² + ‖toL2 (freqProj B f - g)‖²`. -/
theorem norm_toL2_sub_sq_eq_add (B : Finset (Fin d → ℤ)) (f g : WeightedFourierSpace d r)
    (hg : ∀ h ∉ B, g.coeff h = 0) :
    ‖toL2 (f - g)‖ ^ 2 = ‖toL2 (f - freqProj B f)‖ ^ 2 + ‖toL2 (freqProj B f - g)‖ ^ 2 := by
  have horth : ⟪toL2 (f - freqProj B f), toL2 (freqProj B f - g)⟫_ℂ = 0 := by
    rw [inner_toL2_eq_tsum, show (fun h : Fin d → ℤ ↦
        conj ((f - freqProj B f).coeff h) * (freqProj B f - g).coeff h) = fun _ ↦ 0 from
      funext fun h ↦ by by_cases hh : h ∈ B <;> simp [hh, hg], tsum_zero]
  rw [show toL2 (f - g) = toL2 (f - freqProj B f) + toL2 (freqProj B f - g) by
      rw [← map_add]; congr 1; abel,
    norm_add_sq (𝕜 := ℂ), horth, RCLike.zero_re, mul_zero, add_zero]

/-- Absolute summability of the Fourier series defining `evalFun f x`. -/
theorem summable_coeff_mul_mFourier (f : WeightedFourierSpace d r) (x : UnitAddTorus (Fin d)) :
    Summable fun h : Fin d → ℤ ↦ f.coeff h * UnitAddTorus.mFourier h x :=
  Summable.of_norm <| by
    simpa only [norm_mul, UnitAddTorus.norm_mFourier_apply, mul_one] using summable_norm_coeff f

/-- Continuity of `evalFun f` on `UnitAddTorus (Fin d)`. -/
theorem continuous_evalFun (f : WeightedFourierSpace d r) : Continuous (evalFun f) :=
  continuous_tsum (fun h ↦ continuous_const.mul (UnitAddTorus.mFourier h).continuous)
    (summable_norm_coeff f)
    (fun h x ↦ by rw [norm_mul, UnitAddTorus.norm_mFourier_apply, mul_one])

/-- The Fourier coefficients of `evalFun f` recover `f.coeff`. -/
theorem mFourierCoeff_evalFun (f : WeightedFourierSpace d r) (h : Fin d → ℤ) :
    UnitAddTorus.mFourierCoeff (evalFun f) h = f.coeff h := by
  simpa only [evalFun_def, smul_eq_mul] using
    TauCeti.UnitAddTorus.mFourierCoeff_tsum_smul_mFourier (summable_norm_coeff f) h

/-- The `L²` embedding `toL2 f` agrees almost everywhere with `evalFun f`. -/
theorem toL2_eq_ae_evalFun (f : WeightedFourierSpace d r) :
    (toL2 f : UnitAddTorus (Fin d) → ℂ) =ᵐ[volume] evalFun f := by
  let g : C(UnitAddTorus (Fin d), ℂ) := ⟨evalFun f, continuous_evalFun f⟩
  have hEq : toL2 f = ContinuousMap.toLp (E := ℂ) 2 volume ℂ g :=
    UnitAddTorus.eq_of_mFourierCoeff_eq fun h ↦ by
      rw [mFourierCoeff_toL2, ← mFourierCoeff_evalFun f h,
        TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
        TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
      exact integral_congr_ae ((ContinuousMap.coeFn_toLp volume g).mono fun x hx ↦ by
        dsimp only at hx ⊢; rw [hx]; rfl)
  rw [hEq]; exact ContinuousMap.coeFn_toLp volume g

/-- Pointwise evaluation at `x` as a continuous linear functional on `WeightedFourierSpace d r`. -/
def evalCLM (x : UnitAddTorus (Fin d)) : WeightedFourierSpace d r →L[ℂ] ℂ :=
  let L : WeightedFourierSpace d r →ₗ[ℂ] ℂ :=
    { toFun := fun f ↦ evalFun f x
      map_add' := fun f g ↦ by
        simp only [evalFun_apply, coeff_add, add_mul]
        exact (summable_coeff_mul_mFourier f x).tsum_add (summable_coeff_mul_mFourier g x)
      map_smul' := fun c f ↦ by
        simp only [evalFun_apply, coeff_smul, RingHom.id_apply, smul_eq_mul, mul_assoc]
        exact tsum_mul_left }
  L.mkContinuous (Real.sqrt (∑' h : Fin d → ℤ, (r h)⁻¹)) fun f ↦
    (norm_tsum_le_tsum_norm (by
      simpa only [norm_mul, UnitAddTorus.norm_mFourier_apply, mul_one] using
        summable_norm_coeff f)).trans <| by
      simpa only [norm_mul, UnitAddTorus.norm_mFourier_apply, mul_one] using tsum_norm_coeff_le f

/-- Canonical scalar reproducing kernel Hilbert space instance on `WeightedFourierSpace d r`. -/
instance instRKHS : RKHS ℂ (WeightedFourierSpace d r) (UnitAddTorus (Fin d)) ℂ where
  coeCLM := ContinuousLinearMap.pi evalCLM
  coeCLM_injective := fun f g hfg ↦ by
    ext h; rw [← mFourierCoeff_evalFun f h, ← mFourierCoeff_evalFun g h,
      show evalFun f = evalFun g from funext fun x ↦ congrFun hfg x]

/-- Coercion of `f : WeightedFourierSpace d r` to a function agrees with `evalFun f`. -/
theorem coe_eq_evalFun (f : WeightedFourierSpace d r) : ⇑f = evalFun f := by rfl

/-- Pointwise Fourier series evaluation formula `f x = ∑' h, f.coeff h * mFourier h x`. -/
theorem apply_eq_tsum (f : WeightedFourierSpace d r) (x : UnitAddTorus (Fin d)) :
    f x = ∑' h : Fin d → ℤ, f.coeff h * UnitAddTorus.mFourier h x := by rfl

@[simp] theorem fourierMode_apply (h : Fin d → ℤ) (x : UnitAddTorus (Fin d)) :
    (fourierMode h : WeightedFourierSpace d r) x = UnitAddTorus.mFourier h x := by
  rw [apply_eq_tsum, tsum_eq_single h] <;> simp +contextual

private lemma mFourier_apply_sub (h : Fin d → ℤ) (x y : UnitAddTorus (Fin d)) :
    UnitAddTorus.mFourier h (x - y) =
      conj (UnitAddTorus.mFourier h y) * UnitAddTorus.mFourier h x := by
  have hmul : UnitAddTorus.mFourier h (x - y) * UnitAddTorus.mFourier h y =
      UnitAddTorus.mFourier h x := by rw [← UnitAddTorus.mFourier_apply_add, sub_add_cancel]
  have hunit : UnitAddTorus.mFourier h y * conj (UnitAddTorus.mFourier h y) = 1 := by
    simp [Complex.mul_conj', UnitAddTorus.norm_mFourier_apply]
  calc
    UnitAddTorus.mFourier h (x - y)
        = (UnitAddTorus.mFourier h (x - y) * UnitAddTorus.mFourier h y) *
            conj (UnitAddTorus.mFourier h y) := by rw [mul_assoc, hunit, mul_one]
    _ = conj (UnitAddTorus.mFourier h y) * UnitAddTorus.mFourier h x := by rw [hmul, mul_comm]

/-- Explicit Fourier coefficients of `RKHS.kerFun (WeightedFourierSpace d r) y 1`. -/
theorem coeff_kerFun_one (y : UnitAddTorus (Fin d)) (h : Fin d → ℤ) :
    (RKHS.kerFun (WeightedFourierSpace d r) y 1).coeff h =
      ((r h)⁻¹ : ℂ) * conj (UnitAddTorus.mFourier h y) := by
  let ky : WeightedFourierSpace d r :=
    ⟨fun k ↦ ((r k)⁻¹ : ℂ) * conj (UnitAddTorus.mFourier k y),
      hr_inv.out.congr fun k ↦ by
        have hpos := hr.out k
        simp only [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos,
          Complex.norm_conj, UnitAddTorus.norm_mFourier_apply, mul_one, inv_pow]
        field_simp [hpos.ne']⟩
  have heq : RKHS.kerFun (WeightedFourierSpace d r) y 1 = ky :=
    ext_inner_right ℂ fun f ↦ by
      rw [RKHS.kerFun_inner, RCLike.inner_apply, map_one, mul_one, apply_eq_tsum, inner_eq_tsum]
      refine (tsum_congr fun k ↦ ?_).symm
      have hne : (r k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hr.out k).ne'
      simp only [ky, map_mul, Complex.conj_inv, Complex.conj_ofReal, starRingEnd_self_apply]
      field_simp [hne]
  rw [heq]

/-- **Explicit reproducing kernel formula** for `WeightedFourierSpace d r`:
`K(x, y) = ∑_h r(h)⁻¹ e^{2πi ⟨h, x - y⟩}`. -/
theorem kernel_eq_tsum (x y : UnitAddTorus (Fin d)) :
    RKHS.kernel (WeightedFourierSpace d r) x y 1 =
      ∑' h : Fin d → ℤ, ((r h)⁻¹ : ℂ) * UnitAddTorus.mFourier h (x - y) := by
  rw [← RKHS.kerFun_apply, apply_eq_tsum]
  exact tsum_congr fun h ↦ by rw [coeff_kerFun_one, mul_assoc, ← mFourier_apply_sub]

/-- **Shift invariance** of the reproducing kernel of `WeightedFourierSpace d r`. -/
theorem kernel_eq_sub_zero (x y : UnitAddTorus (Fin d)) :
    RKHS.kernel (WeightedFourierSpace d r) x y 1 =
      RKHS.kernel (WeightedFourierSpace d r) (x - y) 0 1 := by
  rw [kernel_eq_tsum, kernel_eq_tsum, sub_zero]

/-- **Strict positive definiteness** of the reproducing kernel of `WeightedFourierSpace d r`. -/
theorem isStrictlyPosDef_kernel :
    Matrix.IsStrictlyPosDef
      (fun x y : UnitAddTorus (Fin d) ↦ RKHS.kernel (WeightedFourierSpace d r) x y 1) := by
  refine Matrix.isStrictlyPosDef_iff_re_sum_pos.mpr ⟨fun x y ↦ ?_, fun n x hx c hc ↦ ?_⟩
  · have hH : (RKHS.kernel (WeightedFourierSpace d r) x y).adjoint =
        RKHS.kernel (WeightedFourierSpace d r) y x :=
      (RKHS.isHermitian_kernel (WeightedFourierSpace d r)).apply y x
    have h1 := ContinuousLinearMap.adjoint_inner_right
      (RKHS.kernel (WeightedFourierSpace d r) x y) (1 : ℂ) 1
    rw [congrArg (fun T : ℂ →L[ℂ] ℂ ↦ T 1) hH] at h1
    simpa [RCLike.inner_apply] using h1.symm
  · let g : WeightedFourierSpace d r :=
      ∑ j : Fin n, c j • RKHS.kerFun (WeightedFourierSpace d r) (x j) 1
    have hquad : (∑ i : Fin n, ∑ j : Fin n,
        conj (c i) * RKHS.kernel (WeightedFourierSpace d r) (x i) (x j) 1 * c j) = ⟪g, g⟫_ℂ := by
      simp only [g]; rw [sum_inner]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [inner_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [inner_smul_left, inner_smul_right, RKHS.kerFun_inner, RCLike.inner_apply, map_one,
        mul_one, RKHS.kerFun_apply]; ring
    rw [hquad, inner_self_eq_norm_sq]
    refine sq_pos_of_pos (norm_pos_iff.mpr fun hg0 ↦ ?_)
    let L : C(UnitAddTorus (Fin d), ℂ) →L[ℂ] ℂ :=
      ∑ j : Fin n, conj (c j) • ContinuousMap.evalCLM ℂ (x j)
    have hL_apply (φ : C(UnitAddTorus (Fin d), ℂ)) : L φ = ∑ j : Fin n, conj (c j) * φ (x j) := by
      simp [L]
    have hL_mode (h : Fin d → ℤ) : L (UnitAddTorus.mFourier h) = 0 := by
      have h0 : ⟪g, (fourierMode h : WeightedFourierSpace d r)⟫_ℂ = 0 := by
        rw [hg0, inner_zero_left]
      rw [hL_apply]
      simpa only [g, sum_inner, inner_smul_left, RKHS.kerFun_inner, RCLike.inner_apply, map_one,
        mul_one, fourierMode_apply] using h0
    have hL_top : L.ker = ⊤ := by
      have hcl := Submodule.topologicalClosure_mono
        (Submodule.span_le.mpr fun _ ⟨h, hh⟩ ↦ hh ▸ hL_mode h :
          Submodule.span ℂ (Set.range (UnitAddTorus.mFourier (d := Fin d))) ≤ L.ker)
      rw [UnitAddTorus.span_mFourier_closure_eq_top,
        L.isClosed_ker.submodule_topologicalClosure_eq] at hcl
      exact top_unique hcl
    obtain ⟨i₀, hi₀⟩ : ∃ i : Fin n, c i ≠ 0 := Function.ne_iff.mp hc
    let φ : C(UnitAddTorus (Fin d), ℂ) :=
      ⟨fun z ↦ ∏ j ∈ Finset.univ.erase i₀, (dist z (x j) : ℂ), by fun_prop⟩
    have hLφ : L φ = 0 := by change φ ∈ L.ker; rw [hL_top]; trivial
    rw [hL_apply, Finset.sum_eq_single i₀] at hLφ
    · have hφ_ne : φ (x i₀) ≠ 0 := by
        change (∏ j ∈ Finset.univ.erase i₀, (dist (x i₀) (x j) : ℂ)) ≠ 0
        exact Finset.prod_ne_zero_iff.mpr fun j hj ↦ Complex.ofReal_ne_zero.mpr
          (dist_ne_zero.mpr (hx.ne (Finset.ne_of_mem_erase hj).symm))
      exact mul_ne_zero (fun h ↦ hi₀ (by simpa using congrArg conj h)) hφ_ne hLφ
    · intro j _ hjne
      have hφ0 : φ (x j) = 0 := by
        change (∏ k ∈ Finset.univ.erase i₀, (dist (x j) (x k) : ℂ)) = 0
        exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hjne, Finset.mem_univ j⟩) (by simp)
      rw [hφ0, mul_zero]
    · intro h; exact absurd (Finset.mem_univ i₀) h

end RKHSTheory

end WeightedFourierSpace

end UnitAddTorus

/-! ### 2. RKHS Worst-Case Error and Micchelli–Rivlin–Winograd Optimality -/

namespace RKHS

section WorstCaseError

variable {𝕜 H E : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [NormedSpace 𝕜 H]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- **Worst-case error** of an algorithm `A : H → E` relative to a continuous linear target
`ι : H →L[𝕜] E` over the closed unit ball of `H`. -/
def worstCaseError (ι : H →L[𝕜] E) (A : H → E) : ℝ :=
  sSup {t : ℝ | ∃ f : H, ‖f‖ ≤ 1 ∧ t = ‖ι f - A f‖}

/-- Definitional unfolding of `RKHS.worstCaseError`. -/
theorem worstCaseError_def (ι : H →L[𝕜] E) (A : H → E) :
    worstCaseError ι A = sSup {t : ℝ | ∃ f : H, ‖f‖ ≤ 1 ∧ t = ‖ι f - A f‖} := by rfl

/-- The worst-case error is always nonnegative. -/
theorem worstCaseError_nonneg (ι : H →L[𝕜] E) (A : H → E) : 0 ≤ worstCaseError ι A := by
  rw [worstCaseError_def]
  by_cases hbdd : BddAbove {t : ℝ | ∃ f : H, ‖f‖ ≤ 1 ∧ t = ‖ι f - A f‖}
  · exact (norm_nonneg (ι 0 - A 0)).trans (le_csSup hbdd ⟨0, by simp, rfl⟩)
  · rw [Real.sSup_of_not_bddAbove hbdd]

/-- For `‖f‖ ≤ 1`, `‖ι f - A f‖ ≤ worstCaseError ι A` when the error set is bounded above. -/
theorem norm_sub_le_worstCaseError {ι : H →L[𝕜] E} {A : H → E}
    (hbdd : BddAbove {t : ℝ | ∃ f : H, ‖f‖ ≤ 1 ∧ t = ‖ι f - A f‖})
    {f : H} (hf : ‖f‖ ≤ 1) : ‖ι f - A f‖ ≤ worstCaseError ι A :=
  le_csSup hbdd ⟨f, hf, rfl⟩

/-- Upper-bound criterion for `worstCaseError`. -/
theorem worstCaseError_le_of_forall {ι : H →L[𝕜] E} {A : H → E} {c : ℝ}
    (h : ∀ f : H, ‖f‖ ≤ 1 → ‖ι f - A f‖ ≤ c) : worstCaseError ι A ≤ c :=
  csSup_le ⟨‖ι 0 - A 0‖, 0, by simp, rfl⟩ fun _ ⟨f, hf, ht⟩ ↦ ht ▸ h f hf

/-- Characterization of `worstCaseError ι A ≤ c` when the unit-ball error set is bounded above. -/
theorem worstCaseError_le_iff {ι : H →L[𝕜] E} {A : H → E}
    (hbdd : BddAbove {t : ℝ | ∃ f : H, ‖f‖ ≤ 1 ∧ t = ‖ι f - A f‖}) (c : ℝ) :
    worstCaseError ι A ≤ c ↔ ∀ f : H, ‖f‖ ≤ 1 → ‖ι f - A f‖ ≤ c :=
  ⟨fun h _ hf ↦ (norm_sub_le_worstCaseError hbdd hf).trans h, worstCaseError_le_of_forall⟩

/-- The unit-ball error set of any continuous linear algorithm `A : H →L[𝕜] E` is bounded above. -/
theorem bddAbove_worstCaseError_of_clm (ι A : H →L[𝕜] E) :
    BddAbove {t : ℝ | ∃ f : H, ‖f‖ ≤ 1 ∧ t = ‖ι f - A f‖} :=
  ⟨‖ι - A‖, fun _ ⟨f, hf, ht⟩ ↦ by
    rw [ht, show ι f - A f = (ι - A) f from rfl]
    exact ((ι - A).le_opNorm f).trans (mul_le_of_le_one_right (norm_nonneg _) hf)⟩

/-- For a continuous linear algorithm `A : H →L[𝕜] E`, `worstCaseError ι A = ‖ι - A‖`. -/
theorem worstCaseError_clm_eq_opNorm (ι A : H →L[𝕜] E) : worstCaseError ι A = ‖ι - A‖ := by
  refine le_antisymm (worstCaseError_le_of_forall fun f hf ↦ by
      rw [show ι f - A f = (ι - A) f from rfl]
      exact ((ι - A).le_opNorm f).trans (mul_le_of_le_one_right (norm_nonneg _) hf))
    (ContinuousLinearMap.opNorm_le_bound _ (worstCaseError_nonneg ι A) fun f ↦ ?_)
  by_cases hf : ‖f‖ = 0
  · simp [norm_eq_zero.mp hf]
  · have hpos : 0 < ‖f‖ := lt_of_le_of_ne (norm_nonneg f) (Ne.symm hf)
    let g : H := ((‖f‖⁻¹ : ℝ) : 𝕜) • f
    have hle := norm_sub_le_worstCaseError (bddAbove_worstCaseError_of_clm ι A)
      (f := g) (by simp [g, norm_smul, inv_mul_cancel₀ hpos.ne'])
    rw [show ι g - A g = (ι - A) g from rfl, map_smul, norm_smul, RCLike.norm_ofReal,
      abs_of_pos (inv_pos.mpr hpos)] at hle
    simpa [mul_comm] using (inv_mul_le_iff₀ hpos).mp hle

end WorstCaseError

section KernelInterp

variable {𝕜 X : Type*} [RCLike 𝕜]
variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  [RKHS 𝕜 H X 𝕜]

/-- **Kernel interpolation operator** `kernelInterp H x : H →L[𝕜] H`, defined as the orthogonal
projection `Submodule.starProjection` onto `sampleSubspace H x`. -/
def kernelInterp {m : Type*} [Finite m] (x : m → X) : H →L[𝕜] H :=
  (sampleSubspace H x).starProjection

/-- Definitional unfolding of `RKHS.kernelInterp`. -/
theorem kernelInterp_def {m : Type*} [Finite m] (x : m → X) :
    kernelInterp H x = (sampleSubspace H x).starProjection := by rfl

variable {H}

/-- `kernelInterp H x f` belongs to `sampleSubspace H x`. -/
theorem kernelInterp_mem_sampleSubspace {m : Type*} [Finite m] (x : m → X) (f : H) :
    kernelInterp H x f ∈ sampleSubspace H x := (sampleSubspace H x).starProjection_apply_mem f

/-- **Interpolation property**: `kernelInterp H x f` agrees with `f` at every node `x k`. -/
@[simp] theorem kernelInterp_apply_sample {m : Type*} [Finite m] (x : m → X) (f : H) (k : m) :
    kernelInterp H x f (x k) = f (x k) := by
  rw [kernelInterp_def, ← sampleProj_def, sampleProj_apply_sample]

/-- **Sample dependence**: `kernelInterp H x f` depends only on `fun k ↦ f (x k)`. -/
theorem kernelInterp_eq_of_samples_eq {m : Type*} [Finite m] (x : m → X) {f g : H}
    (h : ∀ k : m, f (x k) = g (x k)) : kernelInterp H x f = kernelInterp H x g := by
  rw [← sub_eq_zero, ← map_sub, kernelInterp_def]
  refine (Submodule.starProjection_apply_eq_zero_iff (sampleSubspace H x)).mpr ?_
  rw [Submodule.mem_orthogonal]; intro u hu; rw [sampleSubspace_def] at hu
  induction hu using Submodule.span_induction with
  | mem w hw =>
      obtain ⟨k, rfl⟩ := hw
      rw [kerFun_inner, RCLike.inner_apply, map_one, mul_one, coe_sub, Pi.sub_apply, h k, sub_self]
  | zero => simp
  | add _ _ _ _ hw₁ hw₂ => rw [inner_add_left, hw₁, hw₂, add_zero]
  | smul _ _ _ hw => rw [inner_smul_left, hw, mul_zero]

/-- **Explicit Gram-matrix formula**: whenever the nodal kernel matrix `G_{k,l} = K(x_k, x_l)` is
invertible, `kernelInterp H x f = ∑ k, (G⁻¹ *ᵥ f|_x)_k • K(·, x_k)`. -/
theorem kernelInterp_eq_sum_inv_mulVec {m : Type*} [Fintype m] [DecidableEq m] (x : m → X)
    (hG : IsUnit (Matrix.of fun k l : m ↦ kernel H (x k) (x l) 1)) (f : H) :
    kernelInterp H x f =
      ∑ k : m,
        (((Matrix.of fun k l : m ↦ kernel H (x k) (x l) 1)⁻¹ *ᵥ fun l ↦ f (x l)) k) •
          kerFun H (x k) 1 := by
  let G : Matrix m m 𝕜 := Matrix.of fun k l : m ↦ kernel H (x k) (x l) 1
  let a : m → 𝕜 := G⁻¹ *ᵥ fun l ↦ f (x l)
  let g : H := ∑ k : m, a k • kerFun H (x k) 1
  have hg_mem : g ∈ sampleSubspace H x :=
    Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (kerFun_one_mem_sampleSubspace x k)
  have hg_eval (k : m) : g (x k) = f (x k) := by
    have hsum : g (x k) = ∑ l : m, G k l * a l := by
      rw [← eval_apply]
      simp only [g, map_sum, map_smul, eval_apply, kerFun_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun l _ ↦ mul_comm _ _
    have hmul : (G *ᵥ a) k = f (x k) := by
      rw [show G *ᵥ a = (G * G⁻¹) *ᵥ fun l ↦ f (x l) from Matrix.mulVec_mulVec _ G G⁻¹,
        Matrix.mul_nonsing_inv G (G.isUnit_iff_isUnit_det.mp hG), Matrix.one_mulVec]
    exact hsum.trans hmul
  calc
    kernelInterp H x f = kernelInterp H x g :=
      kernelInterp_eq_of_samples_eq x fun k ↦ (hg_eval k).symm
    _ = g := by rw [kernelInterp_def, Submodule.starProjection_eq_self_iff.mpr hg_mem]

/-- **Micchelli–Rivlin–Winograd worst-case optimality**: for any continuous linear target
`ι : H →L[𝕜] E` and any (linear or nonlinear) algorithm `A : H → E` using only samples at `x` with
bounded unit-ball error, `ι ∘ kernelInterp H x` minimizes `worstCaseError`. -/
theorem worstCaseError_kernelInterp_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    {m : Type*} [Finite m] (ι : H →L[𝕜] E) (x : m → X) {A : H → E}
    (hA : ∀ f g : H, (∀ k : m, f (x k) = g (x k)) → A f = A g)
    (hbdd : BddAbove {t : ℝ | ∃ f : H, ‖f‖ ≤ 1 ∧ t = ‖ι f - A f‖}) :
    worstCaseError ι (fun f ↦ ι (kernelInterp H x f)) ≤ worstCaseError ι A := by
  refine worstCaseError_le_of_forall fun f hf ↦ ?_
  let r : H := f - kernelInterp H x f
  have hr_norm : ‖r‖ ≤ 1 := by
    have horth : ⟪kernelInterp H x f, r⟫_𝕜 = 0 := by
      have hmem := kernelInterp_mem_sampleSubspace x f
      rw [← inner_conj_symm, show r = f - (sampleSubspace H x).starProjection f from rfl,
        (sampleSubspace H x).starProjection_inner_eq_zero f _ hmem, map_zero]
    have hpyth : ‖f‖ ^ 2 = ‖kernelInterp H x f‖ ^ 2 + ‖r‖ ^ 2 := by
      conv_lhs => rw [show f = kernelInterp H x f + r from (add_sub_cancel _ _).symm]
      rw [norm_add_sq (𝕜 := 𝕜), horth, RCLike.zero_re, mul_zero, add_zero]
    nlinarith [sq_nonneg ‖kernelInterp H x f‖, norm_nonneg f, norm_nonneg r]
  have hAsym : A r = A (-r) := hA r (-r) fun k ↦ by simp [r, kernelInterp_apply_sample]
  have h1 := norm_sub_le_worstCaseError hbdd hr_norm
  have h2 := norm_sub_le_worstCaseError hbdd (by simpa only [norm_neg] using hr_norm : ‖-r‖ ≤ 1)
  have h2r : 2 * ‖ι r‖ ≤ ‖ι r - A r‖ + ‖ι (-r) - A (-r)‖ := by
    have heq : (2 : 𝕜) • ι r = (ι r - A r) - (ι (-r) - A (-r)) := by
      rw [map_neg, hAsym, two_smul]; abel
    have hnorm := norm_sub_le (ι r - A r) (ι (-r) - A (-r))
    rw [← heq, norm_smul, RCLike.norm_ofNat] at hnorm; exact hnorm
  rw [show ι f - ι (kernelInterp H x f) = ι r from (map_sub ι _ _).symm]; linarith

end KernelInterp

end RKHS

/-! ### 3. Circulant DFT Diagonalization -/

namespace Matrix

/-- The unnormalized `n × n` **discrete Fourier transform (DFT) matrix** with entries
`(unnormalizedDftMatrix n) k k' = exp (2πi k k' / n)`. -/
def unnormalizedDftMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun k k' : Fin n ↦
    Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (k' : ℂ) / (n : ℂ))

/-- Definitional unfolding of `Matrix.unnormalizedDftMatrix`. -/
theorem unnormalizedDftMatrix_def (n : ℕ) :
    unnormalizedDftMatrix n = Matrix.of fun k k' : Fin n ↦
      Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (k' : ℂ) / (n : ℂ)) := by rfl

@[simp, grind =] theorem unnormalizedDftMatrix_apply (n : ℕ) (k k' : Fin n) :
    unnormalizedDftMatrix n k k' =
      Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (k' : ℂ) / (n : ℂ)) := by rfl

/-- Symmetry of the DFT matrix: `(unnormalizedDftMatrix n)ᵀ = unnormalizedDftMatrix n`. -/
theorem unnormalizedDftMatrix_transpose (n : ℕ) :
    (unnormalizedDftMatrix n)ᵀ = unnormalizedDftMatrix n := by
  ext k k'; simp only [transpose_apply, unnormalizedDftMatrix_apply]; congr 1; ring

/-- Entrywise formula for `(unnormalizedDftMatrix n)ᴴ`. -/
theorem unnormalizedDftMatrix_conjTranspose_apply (n : ℕ) (k k' : Fin n) :
    (unnormalizedDftMatrix n)ᴴ k k' =
      Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (k' : ℂ) / (n : ℂ))) := by
  rw [conjTranspose_apply, unnormalizedDftMatrix_apply, RCLike.star_def, ← Complex.exp_conj]
  congr 1; simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
    Complex.conj_natCast]; ring

private lemma sum_dft_character {n : ℕ} (hn : 1 ≤ n) (m : ℤ) :
    (∑ j : Fin n, Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * (m : ℂ) / (n : ℂ))) =
      if (n : ℤ) ∣ m then (n : ℂ) else 0 := by
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (n : ℂ))
  simp_rw [show ∀ j : Fin n,
    Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * (m : ℂ) / (n : ℂ)) = ζ ^ (j : ℕ) from
      fun j ↦ by rw [← Complex.exp_natCast_mul]; congr 1; ring]
  split_ifs with hdvd
  · obtain ⟨q, rfl⟩ := hdvd
    have hζ1 : ζ = 1 := by
      change Complex.exp _ = 1
      rw [show 2 * Real.pi * Complex.I * (((n : ℤ) * q : ℤ) : ℂ) / (n : ℂ) =
        (q : ℂ) * (2 * Real.pi * Complex.I) by push_cast; field_simp [hn0],
        Complex.exp_int_mul_two_pi_mul_I]
    simp [hζ1]
  · have hζ_ne : ζ ≠ 1 := fun h1 ↦ by
      obtain ⟨q, hq⟩ := Complex.exp_eq_one_iff.mp h1
      have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
          Complex.I_ne_zero
      have hmul : 2 * Real.pi * Complex.I * (m : ℂ) = (q : ℂ) * (2 * Real.pi * Complex.I) * n := by
        simpa [div_mul_cancel₀ _ hn0] using congrArg (· * (n : ℂ)) hq
      have hfac : (2 * Real.pi * Complex.I) * (m : ℂ) =
          (2 * Real.pi * Complex.I) * ((n : ℂ) * (q : ℂ)) := by linear_combination hmul
      exact hdvd ⟨q, Int.cast_injective ((mul_left_cancel₀ h2piI hfac).trans (by push_cast; rfl))⟩
    have hζn : ζ ^ n = 1 := by
      rw [← Complex.exp_natCast_mul,
        show (n : ℂ) * (2 * Real.pi * Complex.I * (m : ℂ) / (n : ℂ)) =
          (m : ℂ) * (2 * Real.pi * Complex.I) by field_simp [hn0],
        Complex.exp_int_mul_two_pi_mul_I]
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ ζ ^ j), geom_sum_eq hζ_ne, hζn, sub_self, zero_div]

private lemma dvd_int_sub_fin_iff {n : ℕ} (a b : Fin n) :
    ((n : ℤ) ∣ (a : ℤ) - (b : ℤ)) ↔ a = b :=
  ⟨fun ⟨q, hq⟩ ↦ by
      have hq0 : q = 0 := by nlinarith [a.isLt, b.isLt]
      subst hq0; exact Fin.ext (by omega),
    fun h ↦ h ▸ by simp⟩

/-- **Unitarity up to scale**:
`unnormalizedDftMatrix n * (unnormalizedDftMatrix n)ᴴ = (n : ℂ) • 1` for `n ≥ 1`. -/
theorem unnormalizedDftMatrix_mul_conjTranspose {n : ℕ} (hn : 1 ≤ n) :
    unnormalizedDftMatrix n * (unnormalizedDftMatrix n)ᴴ =
      (n : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
  ext k k'
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    show (∑ j : Fin n, unnormalizedDftMatrix n k j * (unnormalizedDftMatrix n)ᴴ j k') =
      ∑ j : Fin n, Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) *
        (((k : ℤ) - (k' : ℤ) : ℤ) : ℂ) / (n : ℂ)) from
      Finset.sum_congr rfl fun j _ ↦ by
        rw [unnormalizedDftMatrix_apply, unnormalizedDftMatrix_conjTranspose_apply,
          ← Complex.exp_add]
        congr 1; push_cast; ring,
    sum_dft_character hn]
  simp only [dvd_int_sub_fin_iff]; split_ifs <;> simp

/-- **Adjoint unitarity up to scale**:
`(unnormalizedDftMatrix n)ᴴ * unnormalizedDftMatrix n = (n : ℂ) • 1` for `n ≥ 1`. -/
theorem conjTranspose_unnormalizedDftMatrix_mul {n : ℕ} (hn : 1 ≤ n) :
    (unnormalizedDftMatrix n)ᴴ * unnormalizedDftMatrix n =
      (n : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
  have hsym : ((unnormalizedDftMatrix n)ᴴ)ᵀ = (unnormalizedDftMatrix n)ᴴ := by
    ext i j; simp only [transpose_apply, unnormalizedDftMatrix_conjTranspose_apply]; congr 2; ring
  simpa only [Matrix.transpose_mul, hsym, unnormalizedDftMatrix_transpose, Matrix.transpose_smul,
    Matrix.transpose_one] using
    congrArg Matrix.transpose (unnormalizedDftMatrix_mul_conjTranspose hn)

private lemma dvd_sub_sub_iff_eq_sub {n : ℕ} (k k' m : Fin n) :
    ((n : ℤ) ∣ (k : ℤ) - (k' : ℤ) - (m : ℤ)) ↔ m = k - k' := by
  have hval : (k - k' : Fin n).val = (n - k'.val + k.val) % n := congrArg Fin.val (Fin.sub_def k k')
  have hmod : (n : ℤ) ∣ ((k : ℤ) - (k' : ℤ)) - ((k - k' : Fin n).val : ℤ) := by
    refine ⟨((n - k'.val + k.val) / n : ℕ) - 1, ?_⟩
    have hdiv : ((n - k'.val + k.val : ℕ) : ℤ) =
        (n : ℤ) * ((n - k'.val + k.val) / n : ℕ) + ((n - k'.val + k.val) % n : ℕ) := by
      exact_mod_cast (Nat.div_add_mod (n - k'.val + k.val) n).symm
    have hcast : ((n - k'.val + k.val : ℕ) : ℤ) = (n : ℤ) - (k'.val : ℤ) + (k.val : ℤ) := by
      have hk' := k'.isLt; omega
    rw [hval]; linarith
  rw [show (k : ℤ) - (k' : ℤ) - (m : ℤ) = (((k : ℤ) - (k' : ℤ)) - ((k - k' : Fin n).val : ℤ)) +
      (((k - k' : Fin n).val : ℤ) - (m : ℤ)) by ring,
    dvd_add_right hmod, dvd_int_sub_fin_iff, eq_comm]

/-- **DFT diagonalization of circulant matrices**: for `n ≥ 1` and `c : Fin n → ℂ`,
`circulant c = n⁻¹ • (unnormalizedDftMatrix n * diagonal ((unnormalizedDftMatrix n)ᴴ *ᵥ c) *`
`(unnormalizedDftMatrix n)ᴴ)`. -/
theorem circulant_eq_dft_diagonal_conjTranspose {n : ℕ} (hn : 1 ≤ n) (c : Fin n → ℂ) :
    circulant c =
      (n : ℂ)⁻¹ • (unnormalizedDftMatrix n *
        diagonal ((unnormalizedDftMatrix n)ᴴ *ᵥ c) * (unnormalizedDftMatrix n)ᴴ) := by
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  ext k k'
  rw [circulant_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
  have hexp :
      (∑ j : Fin n, (unnormalizedDftMatrix n *
        diagonal ((unnormalizedDftMatrix n)ᴴ *ᵥ c)) k j *
        (unnormalizedDftMatrix n)ᴴ j k') =
      ∑ m : Fin n, c m * ∑ j : Fin n, Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) *
        (((k : ℤ) - (k' : ℤ) - (m : ℤ) : ℤ) : ℂ) / (n : ℂ)) := by
    calc
      _ = ∑ j : Fin n, ∑ m : Fin n,
            c m * (unnormalizedDftMatrix n k j * (unnormalizedDftMatrix n)ᴴ j m *
              (unnormalizedDftMatrix n)ᴴ j k') :=
          Finset.sum_congr rfl fun j _ ↦ by
            simp only [mul_diagonal, mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
            exact Finset.sum_congr rfl fun m _ ↦ by ring
      _ = ∑ m : Fin n, c m * ∑ j : Fin n,
            (unnormalizedDftMatrix n k j * (unnormalizedDftMatrix n)ᴴ j m *
              (unnormalizedDftMatrix n)ᴴ j k') := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun m _ ↦ (Finset.mul_sum ..).symm
      _ = _ := Finset.sum_congr rfl fun m _ ↦ congrArg (c m * ·) <|
          Finset.sum_congr rfl fun j _ ↦ by
            rw [unnormalizedDftMatrix_apply, unnormalizedDftMatrix_conjTranspose_apply,
              unnormalizedDftMatrix_conjTranspose_apply,
              ← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]; simp_rw [sum_dft_character hn, dvd_sub_sub_iff_eq_sub]
  rw [Finset.sum_eq_single (k - k')]
  · simp only [↓reduceIte]; rw [mul_comm (c _), inv_mul_cancel_left₀ hn0]
  · intro m _ hm; simp [hm]
  · intro h; exact absurd (Finset.mem_univ (k - k')) h

/-- A circulant matrix `circulant c` (`n ≥ 1`) is invertible iff every DFT eigenvalue
`((unnormalizedDftMatrix n)ᴴ *ᵥ c) j` is nonzero. -/
theorem isUnit_circulant_iff_forall_dft_ne_zero {n : ℕ} (hn : 1 ≤ n) (c : Fin n → ℂ) :
    IsUnit (circulant c) ↔ ∀ j : Fin n, ((unnormalizedDftMatrix n)ᴴ *ᵥ c) j ≠ 0 := by
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hF : IsUnit (unnormalizedDftMatrix n) :=
    ⟨⟨unnormalizedDftMatrix n, (n : ℂ)⁻¹ • (unnormalizedDftMatrix n)ᴴ,
      by rw [Matrix.mul_smul, unnormalizedDftMatrix_mul_conjTranspose hn, smul_smul,
        inv_mul_cancel₀ hn0, one_smul],
      by rw [Matrix.smul_mul, conjTranspose_unnormalizedDftMatrix_mul hn, smul_smul,
        inv_mul_cancel₀ hn0, one_smul]⟩, rfl⟩
  have hFh : IsUnit (unnormalizedDftMatrix n)ᴴ :=
    ⟨⟨(unnormalizedDftMatrix n)ᴴ, (n : ℂ)⁻¹ • unnormalizedDftMatrix n,
      by rw [Matrix.mul_smul, conjTranspose_unnormalizedDftMatrix_mul hn, smul_smul,
        inv_mul_cancel₀ hn0, one_smul],
      by rw [Matrix.smul_mul, unnormalizedDftMatrix_mul_conjTranspose hn, smul_smul,
        inv_mul_cancel₀ hn0, one_smul]⟩, rfl⟩
  have hsc : IsUnit (Matrix.scalar (Fin n) (n : ℂ)⁻¹) :=
    ⟨⟨Matrix.scalar (Fin n) (n : ℂ)⁻¹, Matrix.scalar (Fin n) (n : ℂ),
      by rw [← map_mul, inv_mul_cancel₀ hn0, map_one],
      by rw [← map_mul, mul_inv_cancel₀ hn0, map_one]⟩, rfl⟩
  rw [circulant_eq_dft_diagonal_conjTranspose hn c,
    show ∀ M : Matrix (Fin n) (Fin n) ℂ, (n : ℂ)⁻¹ • M = Matrix.scalar (Fin n) (n : ℂ)⁻¹ * M from
      fun M ↦ by ext i j; simp [Matrix.scalar_apply],
    IsUnit.mul_iff, IsUnit.mul_iff, IsUnit.mul_iff]
  simp only [hsc, hF, hFh, true_and, and_true, Matrix.isUnit_diagonal, Pi.isUnit_iff,
    isUnit_iff_ne_zero]

/-- **Explicit DFT inverse formula for circulant matrices**: for `n ≥ 1` and invertible
`circulant c`, `(circulant c)⁻¹ = n⁻¹ • (unnormalizedDftMatrix n *`
`(diagonal ((unnormalizedDftMatrix n)ᴴ *ᵥ c))⁻¹ * (unnormalizedDftMatrix n)ᴴ)`. -/
theorem circulant_inv_eq_dft_diagonal_inv_conjTranspose {n : ℕ} (hn : 1 ≤ n) {c : Fin n → ℂ}
    (hc : IsUnit (circulant c)) :
    (circulant c)⁻¹ =
      (n : ℂ)⁻¹ • (unnormalizedDftMatrix n *
        (diagonal ((unnormalizedDftMatrix n)ᴴ *ᵥ c))⁻¹ * (unnormalizedDftMatrix n)ᴴ) := by
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdiag : IsUnit (diagonal ((unnormalizedDftMatrix n)ᴴ *ᵥ c)) := by
    rw [Matrix.isUnit_diagonal, Pi.isUnit_iff]
    exact fun j ↦ isUnit_iff_ne_zero.mpr ((isUnit_circulant_iff_forall_dft_ne_zero hn c).mp hc j)
  refine Matrix.inv_eq_right_inv ?_
  rw [circulant_eq_dft_diagonal_conjTranspose hn c, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have hmul :
      (unnormalizedDftMatrix n * diagonal ((unnormalizedDftMatrix n)ᴴ *ᵥ c) *
        (unnormalizedDftMatrix n)ᴴ) *
        (unnormalizedDftMatrix n * (diagonal ((unnormalizedDftMatrix n)ᴴ *ᵥ c))⁻¹ *
          (unnormalizedDftMatrix n)ᴴ) =
      ((n : ℂ) * (n : ℂ)) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
    calc
      _ = unnormalizedDftMatrix n * diagonal ((unnormalizedDftMatrix n)ᴴ *ᵥ c) *
            ((unnormalizedDftMatrix n)ᴴ * unnormalizedDftMatrix n) *
            (diagonal ((unnormalizedDftMatrix n)ᴴ *ᵥ c))⁻¹ *
            (unnormalizedDftMatrix n)ᴴ := by simp only [Matrix.mul_assoc]
      _ = (n : ℂ) • (unnormalizedDftMatrix n *
            (diagonal ((unnormalizedDftMatrix n)ᴴ *ᵥ c) *
              (diagonal ((unnormalizedDftMatrix n)ᴴ *ᵥ c))⁻¹) *
            (unnormalizedDftMatrix n)ᴴ) := by
          rw [conjTranspose_unnormalizedDftMatrix_mul hn]
          simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.mul_assoc]
      _ = (n : ℂ) • (unnormalizedDftMatrix n * (unnormalizedDftMatrix n)ᴴ) := by
          rw [Matrix.mul_nonsing_inv _
            ((diagonal ((unnormalizedDftMatrix n)ᴴ *ᵥ c)).isUnit_iff_isUnit_det.mp hdiag),
            Matrix.mul_one]
      _ = ((n : ℂ) * (n : ℂ)) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
          rw [unnormalizedDftMatrix_mul_conjTranspose hn, smul_smul]
  rw [hmul, smul_smul, show (n : ℂ)⁻¹ * (n : ℂ)⁻¹ * ((n : ℂ) * (n : ℂ)) = 1 by field_simp [hn0],
    one_smul]

/-- Entrywise diagonal-inverse form of `circulant_inv_eq_dft_diagonal_inv_conjTranspose`. -/
theorem circulant_inv_eq_dft_diagonal_inv_apply_conjTranspose {n : ℕ} (hn : 1 ≤ n) {c : Fin n → ℂ}
    (hc : IsUnit (circulant c)) :
    (circulant c)⁻¹ =
      (n : ℂ)⁻¹ •
        (unnormalizedDftMatrix n * diagonal (fun j ↦ (((unnormalizedDftMatrix n)ᴴ *ᵥ c) j)⁻¹) *
          (unnormalizedDftMatrix n)ᴴ) := by
  rw [circulant_inv_eq_dft_diagonal_inv_conjTranspose hn hc, Matrix.inv_diagonal]
  have hne := (isUnit_circulant_iff_forall_dft_ne_zero hn c).mp hc
  have hinv : Ring.inverse ((unnormalizedDftMatrix n)ᴴ *ᵥ c) =
      fun j ↦ (((unnormalizedDftMatrix n)ᴴ *ᵥ c) j)⁻¹ := by
    have hunit : IsUnit ((unnormalizedDftMatrix n)ᴴ *ᵥ c) :=
      Pi.isUnit_iff.mpr fun j ↦ isUnit_iff_ne_zero.mpr (hne j)
    ext j; have h1 := congrFun (Ring.mul_inverse_cancel _ hunit) j
    simp only [Pi.mul_apply, Pi.one_apply] at h1
    exact mul_left_cancel₀ (hne j) (h1.trans (mul_inv_cancel₀ (hne j)).symm)
  rw [hinv]

end Matrix

/-! ### 4. Bernoulli Polynomial Closed Form for Integer-Smoothness Korobov Kernels -/

namespace UnitAddTorus

/-- The univariate **Bernoulli kernel factor** `η_α(x, y)` for integer smoothness `α`:
`η_α(x, y) = (2π)^{2α} B_{2α}((x - y) mod 1) / ((-1)^{α+1} (2α)!)`. -/
def bernoulliEta (α : ℕ) (x y : UnitAddCircle) : ℝ :=
  (2 * Real.pi) ^ (2 * α) * periodizedBernoulli (2 * α) (x - y) /
    ((-1 : ℝ) ^ (α + 1) * ((2 * α).factorial : ℝ))

/-- Definitional unfolding of `UnitAddTorus.bernoulliEta`. -/
theorem bernoulliEta_def (α : ℕ) (x y : UnitAddCircle) :
    bernoulliEta α x y =
      (2 * Real.pi) ^ (2 * α) * periodizedBernoulli (2 * α) (x - y) /
        ((-1 : ℝ) ^ (α + 1) * ((2 * α).factorial : ℝ)) := by rfl

/-- Shift invariance of `bernoulliEta`. -/
theorem bernoulliEta_eq_sub_zero (α : ℕ) (x y : UnitAddCircle) :
    bernoulliEta α x y = bernoulliEta α (x - y) 0 := by simp [bernoulliEta_def]

/-- Continuity of `bernoulliEta α` on `UnitAddCircle × UnitAddCircle`. -/
theorem continuous_bernoulliEta (α : ℕ) :
    Continuous fun p : UnitAddCircle × UnitAddCircle ↦ bernoulliEta α p.1 p.2 :=
  (continuous_const.mul ((periodizedBernoulli.continuous (by omega)).comp
    (continuous_fst.sub continuous_snd))).div_const _

/-- **Fourier expansion of `bernoulliEta`**: for `α ≥ 1` and `x, y ∈ 𝕋`,
`∑_{h ∈ ℤ, h ≠ 0} |h|^{-2α} e^{2πi h (x - y)} = η_α(x, y)`. -/
theorem hasSum_bernoulliEta {α : ℕ} (hα : 1 ≤ α) (x y : UnitAddCircle) :
    HasSum
      (fun h : ℤ ↦ if h = 0 then (0 : ℂ) else
        (((|(h : ℝ)| ^ (2 * α))⁻¹ : ℝ) : ℂ) * AddCircle.fourier h (x - y))
      (bernoulliEta α x y : ℂ) := by
  let t : ℝ := (AddCircle.equivIco (1 : ℝ) 0 (x - y)).val
  have ht_mem : t ∈ Set.Ico (0 : ℝ) 1 := by
    simpa only [zero_add] using (AddCircle.equivIco (1 : ℝ) 0 (x - y)).property
  have ht_coe : (t : UnitAddCircle) = x - y := by simp [t]
  have hper : periodizedBernoulli (2 * α) (x - y) = bernoulliFun (2 * α) t := by
    rw [← ht_coe, periodizedBernoulli]; exact AddCircle.liftIco_zero_coe_apply ht_mem
  have hbase := hasSum_one_div_pow_mul_fourier_mul_bernoulliFun (k := 2 * α) (by omega)
    (Set.Ico_subset_Icc_self ht_mem)
  have hterm : (fun h : ℤ ↦ 1 / (h : ℂ) ^ (2 * α) * AddCircle.fourier h (t : UnitAddCircle)) =
      fun h : ℤ ↦ if h = 0 then (0 : ℂ) else
        (((|(h : ℝ)| ^ (2 * α))⁻¹ : ℝ) : ℂ) * AddCircle.fourier h (x - y) := funext fun h ↦ by
    rw [ht_coe]; split_ifs with hh
    · subst hh; simp [show 2 * α ≠ 0 by omega]
    · rw [show (|(h : ℝ)| ^ (2 * α) : ℝ) = (h : ℝ) ^ (2 * α) by rw [pow_mul, sq_abs, ← pow_mul],
        one_div]; push_cast; rfl
  have hrhs : -(2 * (Real.pi : ℂ) * Complex.I) ^ (2 * α) / ((2 * α).factorial : ℂ) *
        (bernoulliFun (2 * α) t : ℂ) = (bernoulliEta α x y : ℂ) := by
    rw [bernoulliEta_def, hper, show (2 * (Real.pi : ℂ) * Complex.I) ^ (2 * α) =
      (2 * (Real.pi : ℂ)) ^ (2 * α) * (-1 : ℂ) ^ α by
        rw [mul_pow, pow_mul Complex.I 2 α, Complex.I_sq]]
    have hneg : (-1 : ℂ) ^ α * (-1 : ℂ) ^ (α + 1) = -1 := by
      rw [pow_succ, ← mul_assoc, ← mul_pow]; norm_num
    push_cast; field_simp [pow_ne_zero (α + 1) (by norm_num : (-1 : ℂ) ≠ 0),
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * α))]
    linear_combination -(bernoulliFun (2 * α) t : ℂ) * hneg
  rwa [hterm, hrhs] at hbase

private lemma summable_inv_abs_pow_int {α : ℕ} (hα : 1 ≤ α) :
    Summable fun k : {k : ℤ // k ≠ 0} ↦ (|(k.val : ℝ)| ^ (2 * α))⁻¹ := by
  have h1 : Summable fun k : ℤ ↦ ((k : ℝ) ^ (2 * α))⁻¹ := by
    simpa only [one_div] using (Real.summable_one_div_int_pow (p := 2 * α)).mpr (by omega)
  refine (h1.comp_injective Subtype.val_injective).congr fun k ↦ ?_
  dsimp only [Function.comp_apply]; rw [pow_mul, ← sq_abs (k.val : ℝ), ← pow_mul]

private lemma hasSum_bernoulliEta_subtype {α : ℕ} (hα : 1 ≤ α) (x y : UnitAddCircle) :
    HasSum (fun k : {k : ℤ // k ≠ 0} ↦
        (((|(k.val : ℝ)| ^ (2 * α))⁻¹ : ℝ) : ℂ) * AddCircle.fourier k.val (x - y))
      (bernoulliEta α x y : ℂ) := by
  have h := hasSum_bernoulliEta hα x y
  rw [← hasSum_subtype_iff_of_support_subset
    (s := {k : ℤ | k ≠ 0}) (fun k hk ↦ by simp at hk; simp [hk])] at h
  exact h.congr_fun fun k ↦ by
    dsimp only [Function.comp_apply]; rw [ite_eq_right_iff.mpr fun h0 ↦ (k.property h0).elim]

private lemma summable_norm_finset_prod {d : ℕ} {κ : Type*} (a : Fin d → κ → ℂ)
    (ha : ∀ j, Summable fun k ↦ ‖a j k‖) (u : Finset (Fin d)) :
    Summable (fun g : ↥u → κ ↦ ‖∏ j : ↥u, a j.val (g j)‖) ∧
      (∑' g : ↥u → κ, ∏ j : ↥u, a j.val (g j)) = ∏ j ∈ u, ∑' k : κ, a j k := by
  classical
  induction u using Finset.induction_on with
  | empty =>
      have : Unique (↥(∅ : Finset (Fin d)) → κ) :=
        ⟨⟨fun j ↦ (Finset.notMem_empty j.val j.property).elim⟩, fun _ ↦ funext fun j ↦
          (Finset.notMem_empty j.val j.property).elim⟩
      exact ⟨(hasSum_fintype _).summable, by rw [tsum_fintype, Finset.univ_unique]; simp⟩
  | insert j₀ u hj₀ ih =>
      let e : (↥(insert j₀ u) → κ) ≃ κ × (↥u → κ) :=
        { toFun := fun g ↦ (g ⟨j₀, Finset.mem_insert_self j₀ u⟩,
            fun j ↦ g ⟨j.val, Finset.mem_insert_of_mem j.property⟩)
          invFun := fun p j ↦
            if h : j.val = j₀ then p.1
            else p.2 ⟨j.val, (Finset.mem_insert.mp j.property).resolve_left h⟩
          left_inv := fun g ↦ funext fun ⟨x, hx⟩ ↦ by by_cases h : x = j₀ <;> simp [h]
          right_inv := fun ⟨k₀, g⟩ ↦ Prod.ext (by simp) (funext fun ⟨x, hx⟩ ↦ by
            have hne : x ≠ j₀ := fun heq ↦ hj₀ (heq ▸ hx)
            simp [hne]) }
      have hprod (g : ↥(insert j₀ u) → κ) :
          (∏ j : ↥(insert j₀ u), a j.val (g j)) =
            a j₀ (e g).1 * ∏ j : ↥u, a j.val ((e g).2 j) := by
        let F : Fin d → ℂ := fun x ↦ if hx : x ∈ insert j₀ u then a x (g ⟨x, hx⟩) else 1
        have hL : (∏ j : ↥(insert j₀ u), a j.val (g j)) = ∏ x ∈ insert j₀ u, F x := by
          rw [← Finset.prod_coe_sort (insert j₀ u) F]
          exact Finset.prod_congr rfl fun j _ ↦ by
            have hj := j.property; simp only [F, hj, ↓reduceDIte]
        rw [hL, Finset.prod_insert hj₀, show F j₀ = a j₀ (e g).1 by simp [F, e]]
        congr 1; rw [← Finset.prod_coe_sort u F]
        exact Finset.prod_congr rfl fun j _ ↦ by
          have hj : j.val ∈ insert j₀ u := Finset.mem_insert_of_mem j.property
          simp only [F, hj, ↓reduceDIte]; rfl
      have hsum_norm := (ha j₀).mul_norm ih.1
      refine ⟨(hsum_norm.comp_injective e.injective).congr fun g ↦ by
        dsimp only [Function.comp_apply]; rw [← hprod g], ?_⟩
      calc
        (∑' g : ↥(insert j₀ u) → κ, ∏ j : ↥(insert j₀ u), a j.val (g j))
            = ∑' g : ↥(insert j₀ u) → κ, a j₀ (e g).1 * ∏ j : ↥u, a j.val ((e g).2 j) :=
              tsum_congr hprod
        _ = ∑' p : κ × (↥u → κ), a j₀ p.1 * ∏ j : ↥u, a j.val (p.2 j) :=
              e.tsum_eq (fun p : κ × (↥u → κ) ↦ a j₀ p.1 * ∏ j : ↥u, a j.val (p.2 j))
        _ = (∑' k : κ, a j₀ k) * ∑' g : ↥u → κ, ∏ j : ↥u, a j.val (g j) :=
              (tsum_mul_tsum_of_summable_norm (ha j₀) ih.1).symm
        _ = ∏ j ∈ insert j₀ u, ∑' k : κ, a j k := by rw [ih.2, Finset.prod_insert hj₀]

/-- **Multivariate Bernoulli polynomial closed form for integer-smoothness Korobov kernels**
(`HasSum` version). -/
theorem hasSum_korobov_kernel_bernoulli {d α : ℕ} (hα : 1 ≤ α)
    (γ : Finset (Fin d) → ℝ) (x y : UnitAddTorus (Fin d)) :
    HasSum
      (fun h : Fin d → ℤ ↦
        ((γ (Finset.univ.filter fun j ↦ h j ≠ 0) *
            ∏ j ∈ Finset.univ.filter (fun j ↦ h j ≠ 0), (|(h j : ℝ)| ^ (2 * α))⁻¹ : ℝ) : ℂ) *
          UnitAddTorus.mFourier h (x - y))
      (∑ u : Finset (Fin d), (γ u : ℂ) * ∏ j ∈ u, (bernoulliEta α (x j) (y j) : ℂ)) := by
  let a : Fin d → {k : ℤ // k ≠ 0} → ℂ :=
    fun j k ↦ (((|(k.val : ℝ)| ^ (2 * α))⁻¹ : ℝ) : ℂ) * AddCircle.fourier k.val (x j - y j)
  have ha_norm (j : Fin d) : Summable fun k : {k : ℤ // k ≠ 0} ↦ ‖a j k‖ :=
    (summable_inv_abs_pow_int hα).congr fun k ↦ by
      have hnn : 0 ≤ (|(k.val : ℝ)| ^ (2 * α))⁻¹ := inv_nonneg.mpr (pow_nonneg (abs_nonneg _) _)
      simp only [a, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn,
        AddCircle.fourier_apply, Circle.norm_coe, mul_one]
  have ha_tsum (j : Fin d) : (∑' k : {k : ℤ // k ≠ 0}, a j k) = (bernoulliEta α (x j) (y j) : ℂ) :=
    (hasSum_bernoulliEta_subtype hα (x j) (y j)).tsum_eq
  let term : (Fin d → ℤ) → ℂ := fun h ↦
    ((γ (Finset.univ.filter fun j ↦ h j ≠ 0) *
        ∏ j ∈ Finset.univ.filter (fun j ↦ h j ≠ 0), (|(h j : ℝ)| ^ (2 * α))⁻¹ : ℝ) : ℂ) *
      UnitAddTorus.mFourier h (x - y)
  let slice (u : Finset (Fin d)) (h : Fin d → ℤ) : ℂ :=
    if Finset.univ.filter (fun j ↦ h j ≠ 0) = u then term h else 0
  have hslice (u : Finset (Fin d)) :
      HasSum (slice u) ((γ u : ℂ) * ∏ j ∈ u, (bernoulliEta α (x j) (y j) : ℂ)) := by
    let extU : (↥u → {k : ℤ // k ≠ 0}) → (Fin d → ℤ) :=
      fun v j ↦ if hj : j ∈ u then (v ⟨j, hj⟩).val else 0
    have hext_inj : Function.Injective extU := fun v₁ v₂ h ↦ funext fun j ↦ Subtype.ext <| by
      have hj := congrFun h j.val; simpa [extU, j.property] using hj
    have hsupp_ext (v : ↥u → {k : ℤ // k ≠ 0}) :
        Finset.univ.filter (fun j ↦ extU v j ≠ 0) = u := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, extU]
      split_ifs with hj
      · exact ⟨fun _ ↦ hj, fun _ ↦ (v ⟨j, hj⟩).property⟩
      · simp [hj]
    have hvanish : ∀ h ∉ Set.range extU, slice u h = 0 := fun h hh ↦
      ite_eq_right_iff.mpr fun hfilt ↦ (hh ⟨fun j ↦ ⟨h j.val,
        (Finset.mem_filter.mp (show j.val ∈ Finset.univ.filter (fun i ↦ h i ≠ 0) by
          rw [hfilt]; exact j.property)).2⟩, funext fun j ↦ by
        dsimp only [extU]; split_ifs with hj
        · rfl
        · by_contra hne
          exact hj (hfilt ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ j, Ne.symm hne⟩)⟩).elim
    rw [← hext_inj.hasSum_iff hvanish]
    have hprod := summable_norm_finset_prod a ha_norm u
    have hsum : HasSum (fun v : ↥u → {k : ℤ // k ≠ 0} ↦ (γ u : ℂ) * ∏ j : ↥u, a j.val (v j))
        ((γ u : ℂ) * ∏ j ∈ u, (bernoulliEta α (x j) (y j) : ℂ)) := by
      have h1 := hprod.1.of_norm.hasSum; rw [hprod.2] at h1
      simpa only [ha_tsum] using h1.mul_left (γ u : ℂ)
    refine hsum.congr_fun fun v ↦ ?_
    simp only [Function.comp_apply, slice, hsupp_ext, ↓reduceIte, term]
    have hmF : UnitAddTorus.mFourier (extU v) (x - y) =
        ∏ j ∈ u, AddCircle.fourier (extU v j) (x j - y j) := by
      change (∏ j : Fin d, AddCircle.fourier (extU v j) (x j - y j)) = _
      exact (Finset.prod_subset (Finset.subset_univ u) fun j _ hj ↦ by simp [extU, hj]).symm
    rw [hmF, Complex.ofReal_mul, Complex.ofReal_prod, mul_assoc, ← Finset.prod_mul_distrib,
      ← Finset.prod_coe_sort]
    congr 1; exact Finset.prod_congr rfl fun j _ ↦ by simp [a, extU, j.property]
  refine (hasSum_sum fun u (_ : u ∈ Finset.univ) ↦ hslice u).congr_fun fun h ↦ ?_
  rw [Finset.sum_eq_single (Finset.univ.filter fun j ↦ h j ≠ 0)]
  · simp only [slice, ↓reduceIte]; rfl
  · intro u _ hu; simp only [slice, ite_eq_right_iff]; intro heq; exact (hu heq.symm).elim
  · intro h'; exact absurd (Finset.mem_univ _) h'

/-- **Multivariate Bernoulli polynomial closed form for integer-smoothness Korobov kernels**
(`tsum` version). -/
theorem tsum_korobov_kernel_eq_bernoulli {d α : ℕ} (hα : 1 ≤ α)
    (γ : Finset (Fin d) → ℝ) (x y : UnitAddTorus (Fin d)) :
    (∑' h : Fin d → ℤ,
      ((γ (Finset.univ.filter fun j ↦ h j ≠ 0) *
          ∏ j ∈ Finset.univ.filter (fun j ↦ h j ≠ 0), (|(h j : ℝ)| ^ (2 * α))⁻¹ : ℝ) : ℂ) *
        UnitAddTorus.mFourier h (x - y)) =
      ∑ u : Finset (Fin d), (γ u : ℂ) * ∏ j ∈ u, (bernoulliEta α (x j) (y j) : ℂ) :=
  (hasSum_korobov_kernel_bernoulli hα γ x y).tsum_eq

end UnitAddTorus

/-! ### 5. Concrete Nontrivial Witnesses on `d = 1`, `d = 2`, and `Fin 2` -/

namespace UnitAddTorus

/-- Exact evaluation `bernoulliEta 1 0 0 = π² / 3`. -/
theorem bernoulliEta_one_zero_zero : bernoulliEta 1 0 0 = Real.pi ^ 2 / 3 := by
  have h0 : periodizedBernoulli 2 0 = 6⁻¹ := by
    rw [periodizedBernoulli, show (0 : UnitAddCircle) = ((0 : ℝ) : UnitAddCircle) from rfl,
      AddCircle.liftIco_zero_coe_apply (Set.left_mem_Ico.mpr zero_lt_one)]
    simp [bernoulliFun_two]
  rw [bernoulliEta_def, sub_self, show 2 * 1 = 2 by rfl, h0]; norm_num [Nat.factorial]; ring

/-- Exact evaluation `bernoulliEta 1 (1 / 2) 0 = -π² / 6` (sign-changing witness). -/
theorem bernoulliEta_one_half_zero :
    bernoulliEta 1 ((1 / 2 : ℝ) : UnitAddCircle) 0 = -(Real.pi ^ 2 / 6) := by
  have hhalf : periodizedBernoulli 2 ((1 / 2 : ℝ) : UnitAddCircle) = -(12⁻¹ : ℝ) := by
    rw [periodizedBernoulli,
      AddCircle.liftIco_zero_coe_apply (by constructor <;> norm_num : (1 / 2 : ℝ) ∈ Set.Ico 0 1)]
    rw [bernoulliFun_two]; norm_num
  rw [bernoulliEta_def, sub_zero, show 2 * 1 = 2 by rfl, hhalf]; norm_num [Nat.factorial]; ring

namespace WeightedFourierSpace

private def stdKorobovWeight (d : ℕ) (h : Fin d → ℤ) : ℝ :=
  ∏ j ∈ Finset.univ.filter (fun j ↦ h j ≠ 0), |(h j : ℝ)| ^ 2

private lemma stdKorobovWeight_pos (d : ℕ) (h : Fin d → ℤ) : 0 < stdKorobovWeight d h :=
  Finset.prod_pos fun _ hj ↦ sq_pos_of_pos (abs_pos.mpr
    (Int.cast_ne_zero.mpr (Finset.mem_filter.mp hj).2))

private lemma summable_inv_stdKorobovWeight (d : ℕ) :
    Summable fun h : Fin d → ℤ ↦ (stdKorobovWeight d h)⁻¹ := by
  have h := Complex.reCLM.hasSum
    (hasSum_korobov_kernel_bernoulli (d := d) (α := 1) le_rfl (fun _ ↦ 1) 0 0)
  refine h.summable.congr fun h0 ↦ ?_
  simp only [Complex.reCLM_apply, sub_self, UnitAddTorus.mFourier, ContinuousMap.coe_mk,
    Pi.zero_apply, AddCircle.fourier_eval_zero, Finset.prod_const_one, mul_one, one_mul,
    Complex.ofReal_re, stdKorobovWeight, Finset.prod_inv_distrib]

private lemma kernel_stdKorobov_zero_zero (d : ℕ)
    [Fact (∀ h, 0 < stdKorobovWeight d h)]
    [Fact (Summable fun h ↦ (stdKorobovWeight d h)⁻¹)] :
    RKHS.kernel (WeightedFourierSpace d (stdKorobovWeight d)) 0 0 1 =
      ∑ u : Finset (Fin d), (((Real.pi ^ 2 / 3 : ℝ) : ℂ) ^ u.card) := by
  rw [kernel_eq_tsum]
  have hkor := tsum_korobov_kernel_eq_bernoulli (d := d) (α := 1) le_rfl (fun _ ↦ 1) 0 0
  have hterm : (fun h : Fin d → ℤ ↦ ((stdKorobovWeight d h)⁻¹ : ℂ) *
        UnitAddTorus.mFourier h (0 - 0)) =
      fun h : Fin d → ℤ ↦
        ((1 * ∏ j ∈ Finset.univ.filter (fun j ↦ h j ≠ 0),
            (|(h j : ℝ)| ^ (2 * 1))⁻¹ : ℝ) : ℂ) * UnitAddTorus.mFourier h (0 - 0) :=
    funext fun h ↦ by simp [stdKorobovWeight, Finset.prod_inv_distrib]
  rw [hterm, hkor]
  exact Finset.sum_congr rfl fun u _ ↦ by simp [bernoulliEta_one_zero_zero, div_pow]

/-- **Concrete `d = 1` nontrivial witness**: the unweighted smoothness-`1` Korobov space on `𝕋`
is a nontrivial weighted Fourier RKHS with `K(0, 0) = 1 + π² / 3`, strictly positive definite
kernel, invertible two-point Gram matrix, optimal kernel interpolation, and strict exclusion of
the constant-`1` coefficient sequence. -/
theorem korobovWitness_dimOne :
    ∃ r : (Fin 1 → ℤ) → ℝ,
      (∀ h, 0 < r h) ∧ Summable (fun h ↦ (r h)⁻¹) ∧ (¬ Summable fun h ↦ r h * ‖(1 : ℂ)‖ ^ 2) ∧
      ∀ [Fact (∀ h, 0 < r h)] [Fact (Summable fun h ↦ (r h)⁻¹)],
        Nontrivial (WeightedFourierSpace 1 r) ∧
        RKHS.kernel (WeightedFourierSpace 1 r) 0 0 1 = ((1 + Real.pi ^ 2 / 3 : ℝ) : ℂ) ∧
        Matrix.IsStrictlyPosDef
          (fun x y : UnitAddTorus (Fin 1) ↦ RKHS.kernel (WeightedFourierSpace 1 r) x y 1) ∧
        let x : Fin 2 → UnitAddTorus (Fin 1) := ![0, fun _ ↦ ((1 / 2 : ℝ) : UnitAddCircle)]
        IsUnit (Matrix.of fun k l : Fin 2 ↦
          RKHS.kernel (WeightedFourierSpace 1 r) (x k) (x l) 1) ∧
        RKHS.worstCaseError (toL2 (d := 1) (r := r))
            (fun f ↦ toL2 (RKHS.kernelInterp (WeightedFourierSpace 1 r) x f)) ≤
          RKHS.worstCaseError (toL2 (d := 1) (r := r))
            (fun _ ↦ (0 : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin 1))))) := by
  refine ⟨stdKorobovWeight 1, stdKorobovWeight_pos 1, summable_inv_stdKorobovWeight 1, ?_, ?_⟩
  · intro hsum
    have hge : ∀ h : Fin 1 → ℤ, (1 : ℝ) ≤ stdKorobovWeight 1 h * ‖(1 : ℂ)‖ ^ 2 := fun h ↦ by
      simp only [norm_one, one_pow, mul_one, stdKorobovWeight]
      by_cases h0 : h 0 = 0
      · have hempty : Finset.univ.filter (fun j : Fin 1 ↦ h j ≠ 0) = ∅ := by
          ext j; fin_cases j; simp [h0]
        rw [hempty, Finset.prod_empty]
      · have hsing : Finset.univ.filter (fun j : Fin 1 ↦ h j ≠ 0) = {0} := by
          ext j; fin_cases j; simp [h0]
        rw [hsing, Finset.prod_singleton]
        have h1 : (1 : ℝ) ≤ |(h 0 : ℝ)| := by exact_mod_cast Int.one_le_abs h0
        nlinarith
    have hfin : {h : Fin 1 → ℤ | ¬ stdKorobovWeight 1 h * ‖(1 : ℂ)‖ ^ 2 < 1}.Finite :=
      hsum.tendsto_cofinite_zero.eventually (gt_mem_nhds zero_lt_one)
    exact Set.infinite_univ (hfin.subset fun h _ ↦ not_lt.mpr (hge h))
  · intro _ _
    have hnt : Nontrivial (WeightedFourierSpace 1 (stdKorobovWeight 1)) :=
      ⟨⟨fourierMode 0, 0, fun h ↦ by
        have := congrArg (fun f : WeightedFourierSpace 1 (stdKorobovWeight 1) ↦ f.coeff 0) h
        simp at this⟩⟩
    have hker00 : RKHS.kernel (WeightedFourierSpace 1 (stdKorobovWeight 1)) 0 0 1 =
        ((1 + Real.pi ^ 2 / 3 : ℝ) : ℂ) := by
      rw [kernel_stdKorobov_zero_zero 1,
        show (Finset.univ : Finset (Finset (Fin 1))) = {∅, {0}} by decide,
        Finset.sum_pair (by decide)]
      simp
    let x : Fin 2 → UnitAddTorus (Fin 1) := ![0, fun _ ↦ ((1 / 2 : ℝ) : UnitAddCircle)]
    have hhalf_ne : ((1 / 2 : ℝ) : UnitAddCircle) ≠ 0 := fun hzero ↦ by
      obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).mp hzero
      have hk' : (k : ℝ) = 1 / 2 := by simpa using hk
      have h2 : (2 * k : ℤ) = 1 := by exact_mod_cast (by linarith : (2 * k : ℝ) = 1)
      omega
    have hx_inj : Function.Injective x := fun i j hij ↦ by
      fin_cases i <;> fin_cases j
      · rfl
      · exact (hhalf_ne (congrFun hij 0).symm).elim
      · exact (hhalf_ne (congrFun hij 0)).elim
      · rfl
    exact ⟨hnt, hker00, isStrictlyPosDef_kernel,
      (isStrictlyPosDef_kernel (d := 1) (r := stdKorobovWeight 1)).isUnit_submatrix hx_inj,
      RKHS.worstCaseError_kernelInterp_le
        (toL2 (d := 1) (r := stdKorobovWeight 1)) x (A := fun _ ↦ 0) (fun _ _ _ ↦ rfl)
        (RKHS.bddAbove_worstCaseError_of_clm (toL2 (d := 1) (r := stdKorobovWeight 1)) 0)⟩

/-- **Concrete `d = 2` nontrivial witness**: the unweighted smoothness-`1` Korobov space on `𝕋²`
is a nontrivial weighted Fourier RKHS with `K(0, 0) = (1 + π² / 3)²` and strictly positive definite
kernel. -/
theorem korobovWitness_dimTwo :
    ∃ r : (Fin 2 → ℤ) → ℝ,
      (∀ h, 0 < r h) ∧ Summable (fun h ↦ (r h)⁻¹) ∧
      ∀ [Fact (∀ h, 0 < r h)] [Fact (Summable fun h ↦ (r h)⁻¹)],
        Nontrivial (WeightedFourierSpace 2 r) ∧
        RKHS.kernel (WeightedFourierSpace 2 r) 0 0 1 = (((1 + Real.pi ^ 2 / 3) ^ 2 : ℝ) : ℂ) ∧
        Matrix.IsStrictlyPosDef
          (fun x y : UnitAddTorus (Fin 2) ↦ RKHS.kernel (WeightedFourierSpace 2 r) x y 1) := by
  refine ⟨stdKorobovWeight 2, stdKorobovWeight_pos 2, summable_inv_stdKorobovWeight 2, ?_⟩
  intro _ _
  have hnt : Nontrivial (WeightedFourierSpace 2 (stdKorobovWeight 2)) :=
    ⟨⟨fourierMode 0, 0, fun h ↦ by
      have := congrArg (fun f : WeightedFourierSpace 2 (stdKorobovWeight 2) ↦ f.coeff 0) h
      simp at this⟩⟩
  have hker00 : RKHS.kernel (WeightedFourierSpace 2 (stdKorobovWeight 2)) 0 0 1 =
      (((1 + Real.pi ^ 2 / 3) ^ 2 : ℝ) : ℂ) := by
    rw [kernel_stdKorobov_zero_zero 2,
      show (Finset.univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, {0, 1}} by decide]
    have h1 : (∅ : Finset (Fin 2)) ∉ ({({0} : Finset (Fin 2)), {1}, {0, 1}} : Finset _) := by decide
    have h2 : ({0} : Finset (Fin 2)) ∉ ({({1} : Finset (Fin 2)), {0, 1}} : Finset _) := by decide
    have h3 : ({1} : Finset (Fin 2)) ∉ ({({0, 1} : Finset (Fin 2))} : Finset _) := by decide
    rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_insert h3, Finset.sum_singleton]
    have hc : ({0, 1} : Finset (Fin 2)).card = 2 := by decide
    simp only [Finset.card_empty, Finset.card_singleton, hc, pow_zero, pow_one]; push_cast; ring
  exact ⟨hnt, hker00, isStrictlyPosDef_kernel⟩

end WeightedFourierSpace

end UnitAddTorus

namespace Matrix

/-- **Positive and negative circulant DFT invertibility witnesses on `Fin 2`**:
`circulant ![2, 1]` is invertible (DFT eigenvalues `3, 1`), whereas `circulant ![1, 1]` is
singular (DFT eigenvalue `0` at index `1`). -/
theorem circulant_dft_finTwo_witnesses :
    IsUnit (circulant (![(2 : ℂ), 1])) ∧ ¬ IsUnit (circulant (![(1 : ℂ), 1])) := by
  have hexp : Complex.exp (-(2 * Real.pi * Complex.I / (((Nat.succ 0).succ : ℕ) : ℂ))) = -1 := by
    rw [show (((Nat.succ 0).succ : ℕ) : ℂ) = 2 by norm_num,
      show -(2 * Real.pi * Complex.I / (2 : ℂ)) = -(Real.pi * Complex.I) by ring,
      Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
  constructor
  · rw [isUnit_circulant_iff_forall_dft_ne_zero (by omega)]
    intro j; fin_cases j
    · simp only [mulVec, dotProduct, Fin.sum_univ_two, unnormalizedDftMatrix_conjTranspose_apply,
        Nat.cast_zero, mul_zero, zero_mul, zero_div, neg_zero, Complex.exp_zero, one_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    · simp only [mulVec, dotProduct, Fin.sum_univ_two, unnormalizedDftMatrix_conjTranspose_apply,
        Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, mul_zero, zero_div, neg_zero,
        Complex.exp_zero, one_mul, mul_one, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [hexp]; norm_num
  · rw [isUnit_circulant_iff_forall_dft_ne_zero (by omega)]
    push Not; refine ⟨1, ?_⟩
    simp only [mulVec, dotProduct, Fin.sum_univ_two, unnormalizedDftMatrix_conjTranspose_apply,
      Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, mul_zero, zero_div, neg_zero,
      Complex.exp_zero, mul_one, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hexp]; norm_num

end Matrix
