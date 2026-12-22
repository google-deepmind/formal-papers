module

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.Statistics.Multivariate.MahalanobisCalibration
public import TauCeti.Probability.Distributions.FisherSnedecor.Quantile
public import TauCeti.Probability.Distributions.Wishart.Nonsingular

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Probability.Distributions.Arcsine.Cdf
import TauCeti.Probability.Distributions.Chi.Gaussian
import TauCeti.Probability.Distributions.FisherSnedecor.ChiSquared
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Independence
import TauCeti.Probability.Distributions.Wishart.Agreement
import TauCeti.Probability.Distributions.Wishart.Congruence
import TauCeti.Probability.Distributions.Wishart.Inverse.Marginal

/-!
# Hotelling's $T^2$ Distribution and Exact Fisher--Snedecor Calibration

This module establishes the finite-sample exact Fisher--Snedecor calibration of Hotelling's $T^2$
statistic:

1. **Hotelling's $T^2$ statistic (`ProbabilityTheory.hotellingT2Stat`)**: the scaled quadratic
   form $\frac{\nu - p + 1}{p} \langle z, W^{-1} z \rangle$ for $z \in \mathbb{R}^p$ and scatter
   matrix $W \in \mathbb{R}^{p \times p}$, together with congruence invariance under invertible
   linear transformations and Borel measurability on $\mathbb{R}^p \times \mathrm{Sym}_p$.
2. **Exact $F_{p, \nu - p + 1}$ law under standard and general positive-definite covariances**:
   for independent $Z \sim \mathcal{N}_p(0, S)$ and $W \sim \mathcal{W}_p(\nu, S)$ ($S > 0$,
   $1 \le p \le \nu$), the scaled quadratic form $\frac{\nu - p + 1}{p} \langle Z, W^{-1} Z \rangle$
   has the exact Fisher--Snedecor law $F_{p, \nu - p + 1}$.
3. **Exact $(1 - \varepsilon)$ confidence-region coverage**: for every significance level
   $\varepsilon \in (0, 1)$, the ellipsoid
   $\langle Z, W^{-1} Z \rangle \le \frac{p}{\nu - p + 1} F_{p, \nu - p + 1}^{-1}(1 - \varepsilon)$
   has exact probability $1 - \varepsilon$.

For the application to finite-sample prediction ellipsoids in multivariate Gaussian linear
regression, see `PaperLib.Statistics.Multivariate.MultivariateRegression`.

## Main declarations

* `ProbabilityTheory.hotellingT2Stat`, `ProbabilityTheory.hotellingT2Stat_def`,
  `ProbabilityTheory.hotellingT2Stat_apply`, `ProbabilityTheory.hotellingT2Stat_congruence`.
* `ProbabilityTheory.measurable_inner_toEuclideanLin_inv`,
  `ProbabilityTheory.measurable_hotellingT2Stat`.
* `ProbabilityTheory.map_hotellingT2_stdGaussian_wishart`,
  `ProbabilityTheory.map_hotellingT2_multivariateGaussian_wishart`,
  `ProbabilityTheory.hasLaw_hotellingT2_of_indep`,
  `ProbabilityTheory.measureReal_hotellingT2_le_eq`.

## References

* András Sasfi, Alberto Padoan, Ivan Markovsky, Florian Dörfler, *Gaussian behaviors and
  stochastic data-driven control*, arXiv:2607.15949 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped Matrix MatrixOrder NNReal RealInnerProductSpace

namespace ProbabilityTheory

/-! ### 1. Hotelling's $T^2$ Statistic and Exact Fisher--Snedecor Calibration -/

section HotellingT2

/-- Scaled Hotelling $T^2$ quadratic statistic
`((ν - p + 1) / p) * ⟪z, W⁻¹.toEuclideanLin z⟫` for a vector `z : EuclideanSpace ℝ (Fin p)`
and scatter matrix `W : Matrix (Fin p) (Fin p) ℝ`. -/
def hotellingT2Stat (ν p : ℕ) (z : EuclideanSpace ℝ (Fin p))
    (W : Matrix (Fin p) (Fin p) ℝ) : ℝ :=
  (((ν : ℝ) - p + 1) / p) * ⟪z, W⁻¹.toEuclideanLin z⟫

/-- Definitional unfolding of `hotellingT2Stat`. -/
theorem hotellingT2Stat_def (ν p : ℕ) (z : EuclideanSpace ℝ (Fin p))
    (W : Matrix (Fin p) (Fin p) ℝ) :
    hotellingT2Stat ν p z W = (((ν : ℝ) - p + 1) / p) * ⟪z, W⁻¹.toEuclideanLin z⟫ := rfl

/-- Pointwise evaluation of `hotellingT2Stat`. -/
@[simp, grind =]
theorem hotellingT2Stat_apply (ν p : ℕ) (z : EuclideanSpace ℝ (Fin p))
    (W : Matrix (Fin p) (Fin p) ℝ) :
    hotellingT2Stat ν p z W = (((ν : ℝ) - p + 1) / p) * ⟪z, W⁻¹.toEuclideanLin z⟫ := rfl

/-- Congruence invariance of the inverse-matrix quadratic form `⟪z, W⁻¹.toEuclideanLin z⟫`
under any invertible matrix `C` (`IsUnit C.det`). -/
private theorem inner_toEuclideanLin_inv_congruence {p : ℕ} {C W : Matrix (Fin p) (Fin p) ℝ}
    (hC : IsUnit C.det) (z : EuclideanSpace ℝ (Fin p)) :
    ⟪C.toEuclideanLin z, (C * W * Cᵀ)⁻¹.toEuclideanLin (C.toEuclideanLin z)⟫ =
      ⟪z, W⁻¹.toEuclideanLin z⟫ := by
  simpa [mahalanobisSq_def] using mahalanobisSq_affine hC 0 0 z

/-- Congruence invariance of `hotellingT2Stat` under any invertible linear transformation `C`. -/
theorem hotellingT2Stat_congruence {ν p : ℕ} {C W : Matrix (Fin p) (Fin p) ℝ}
    (hC : IsUnit C.det) (z : EuclideanSpace ℝ (Fin p)) :
    hotellingT2Stat ν p (C.toEuclideanLin z) (C * W * Cᵀ) = hotellingT2Stat ν p z W := by
  rw [hotellingT2Stat_apply, hotellingT2Stat_apply, inner_toEuclideanLin_inv_congruence hC z]

/-- Measurability of the inverse-matrix quadratic form `(z, W) ↦ ⟪z, W⁻¹.toEuclideanLin z⟫`
on `EuclideanSpace ℝ (Fin p) × selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ)`. -/
@[fun_prop]
theorem measurable_inner_toEuclideanLin_inv {p : ℕ} :
    Measurable fun zW : EuclideanSpace ℝ (Fin p) ×
        selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
      ⟪zW.1, (zW.2 : Matrix (Fin p) (Fin p) ℝ)⁻¹.toEuclideanLin zW.1⟫ := by
  have heq : (fun zW : EuclideanSpace ℝ (Fin p) ×
        selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
      ⟪zW.1, (zW.2 : Matrix (Fin p) (Fin p) ℝ)⁻¹.toEuclideanLin zW.1⟫) =
      fun zW ↦ ∑ i : Fin p, ∑ j : Fin p,
        zW.1 i * (zW.2 : Matrix (Fin p) (Fin p) ℝ)⁻¹ i j * zW.1 j := by
    ext ⟨z, W⟩
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct]
    rw [Finset.sum_congr rfl fun i _ ↦ Finset.sum_mul _ _ _]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [heq]
  have hinv : Measurable fun zW : EuclideanSpace ℝ (Fin p) ×
      selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
      (zW.2 : Matrix (Fin p) (Fin p) ℝ)⁻¹ :=
    measurable_matrix_inv.comp (measurable_subtypeVal.comp measurable_snd)
  refine Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦ ?_
  exact (((PiLp.continuous_apply 2 (fun _ : Fin p ↦ ℝ) i).measurable.comp measurable_fst).mul
    (hinv.eval_matrix (i := i) (j := j))).mul
    ((PiLp.continuous_apply 2 (fun _ : Fin p ↦ ℝ) j).measurable.comp measurable_fst)

/-- Measurability of `hotellingT2Stat` in `(z, W)`. -/
@[fun_prop]
theorem measurable_hotellingT2Stat (ν p : ℕ) :
    Measurable fun zW : EuclideanSpace ℝ (Fin p) ×
        selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
      hotellingT2Stat ν p zW.1 (zW.2 : Matrix (Fin p) (Fin p) ℝ) :=
  measurable_const.mul measurable_inner_toEuclideanLin_inv

/-- Explicit Householder reflection matrix mapping `e` to `u` when `‖u‖ = 1` and `‖e‖ = 1`. -/
private def householderReflect {p : ℕ} (u e : EuclideanSpace ℝ (Fin p)) :
    Matrix (Fin p) (Fin p) ℝ :=
  if u = e then 1
  else 1 - (2 / ‖u - e‖ ^ 2) • Matrix.vecMulVec (u.ofLp - e.ofLp) (u.ofLp - e.ofLp)

private theorem householderReflect_transpose {p : ℕ} (u e : EuclideanSpace ℝ (Fin p)) :
    (householderReflect u e)ᵀ = householderReflect u e := by
  unfold householderReflect
  split_ifs
  · exact Matrix.transpose_one
  · simp [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_vecMulVec]

private theorem householderReflect_mul_self {p : ℕ} (u e : EuclideanSpace ℝ (Fin p)) :
    householderReflect u e * householderReflect u e = 1 := by
  unfold householderReflect
  split_ifs with h
  · exact Matrix.mul_one 1
  · set w : EuclideanSpace ℝ (Fin p) := u - e
    have hw_ne : w ≠ 0 := sub_ne_zero.mpr h
    have hw_pos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw_ne)
    set P : Matrix (Fin p) (Fin p) ℝ := Matrix.vecMulVec w.ofLp w.ofLp
    have hdot : w.ofLp ⬝ᵥ w.ofLp = ‖w‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
      simp
    have hPP : P * P = ‖w‖ ^ 2 • P := by
      ext i j
      simp only [P, Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul]
      calc
        ∑ k : Fin p, (w.ofLp i * w.ofLp k) * (w.ofLp k * w.ofLp j)
            = (∑ k : Fin p, w.ofLp k * w.ofLp k) * (w.ofLp i * w.ofLp j) := by
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun k _ ↦ ?_
                ring
        _ = ‖w‖ ^ 2 * (w.ofLp i * w.ofLp j) := by
              simpa [dotProduct] using congrArg (· * (w.ofLp i * w.ofLp j)) hdot
    set c : ℝ := 2 / ‖w‖ ^ 2
    have hcoeff : c * (c * ‖w‖ ^ 2) = c + c := by
      dsimp [c]
      field_simp [hw_pos.ne']
      ring
    have hmul : (1 - c • P) * (1 - c • P) =
        1 - c • P - c • P + (c * (c * ‖w‖ ^ 2)) • P := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
        Matrix.smul_mul, Matrix.mul_smul, hPP, smul_sub, smul_smul]
      abel
    rw [show (1 - c • Matrix.vecMulVec (u.ofLp - e.ofLp) (u.ofLp - e.ofLp)) = 1 - c • P from rfl,
      hmul, hcoeff, add_smul]
    abel

private theorem householderReflect_transpose_mul {p : ℕ} (u e : EuclideanSpace ℝ (Fin p)) :
    (householderReflect u e)ᵀ * householderReflect u e = 1 := by
  rw [householderReflect_transpose, householderReflect_mul_self]

private theorem det_householderReflect_ne_zero {p : ℕ} (u e : EuclideanSpace ℝ (Fin p)) :
    (householderReflect u e).det ≠ 0 := by
  intro hdet
  have h1 : ((householderReflect u e * householderReflect u e).det : ℝ) = 1 := by
    rw [householderReflect_mul_self, Matrix.det_one]
  rw [Matrix.det_mul, hdet, mul_zero] at h1
  exact zero_ne_one h1

private theorem householderReflect_toEuclideanLin_eq {p : ℕ} {u e : EuclideanSpace ℝ (Fin p)}
    (hu : ‖u‖ = 1) (he : ‖e‖ = 1) :
    (householderReflect u e).toEuclideanLin e = u := by
  unfold householderReflect
  split_ifs with h
  · rw [h]
    simp
  · set w : EuclideanSpace ℝ (Fin p) := u - e
    have hw_ne : w ≠ 0 := sub_ne_zero.mpr h
    have hw_pos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw_ne)
    have hnorm_sq : ‖w‖ ^ 2 = 2 - 2 * ⟪u, e⟫ := by
      dsimp [w]
      rw [norm_sub_sq_real, hu, he]
      ring
    have hinner : ⟪w, e⟫ = -(‖w‖ ^ 2 / 2) := by
      dsimp [w]
      rw [inner_sub_left, real_inner_self_eq_norm_sq, he, hnorm_sq]
      ring
    have hdot : w.ofLp ⬝ᵥ e.ofLp = ⟪w, e⟫ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
      simp
    have hw_ofLp : u.ofLp - e.ofLp = w.ofLp := rfl
    apply PiLp.ext fun i ↦ ?_
    simp only [Matrix.toLpLin_apply, Matrix.sub_mulVec, Matrix.one_mulVec,
      Matrix.smul_mulVec, hw_ofLp]
    have hmv : (Matrix.vecMulVec w.ofLp w.ofLp *ᵥ e.ofLp) i = w.ofLp i * ⟪w, e⟫ := by
      simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply]
      simp_rw [mul_assoc, ← Finset.mul_sum]
      exact congrArg (w.ofLp i * ·) hdot
    change e.ofLp i - (2 / ‖w‖ ^ 2) * (Matrix.vecMulVec w.ofLp w.ofLp *ᵥ e.ofLp) i = u.ofLp i
    rw [hmv, hinner]
    have hcancel : (2 / ‖w‖ ^ 2) * (w.ofLp i * -(‖w‖ ^ 2 / 2)) = -w.ofLp i := by
      field_simp [hw_pos.ne']
    rw [hcancel]
    change e.ofLp i - -(u.ofLp i - e.ofLp i) = u.ofLp i
    ring

private theorem ae_ne_zero_stdGaussian {p : ℕ} (hp : 1 ≤ p) :
    ∀ᵐ z : EuclideanSpace ℝ (Fin p) ∂stdGaussian (EuclideanSpace ℝ (Fin p)), z ≠ 0 := by
  let i₀ : Fin p := ⟨0, hp⟩
  have hmap : (stdGaussian (EuclideanSpace ℝ (Fin p))).map (fun z ↦ z i₀) =
      gaussianReal 0 1 := by
    have h := (measurePreserving_eval_multivariateGaussian
      (μ := (0 : EuclideanSpace ℝ (Fin p))) Matrix.PosSemidef.one (i := i₀)).map_eq
    simpa [multivariateGaussian_zero_one] using h
  have hnull0 : (gaussianReal 0 1) {0} = 0 := by
    let _ : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
    exact measure_singleton 0
  have hsub : {z : EuclideanSpace ℝ (Fin p) | ¬ z ≠ 0} ⊆
      (fun z : EuclideanSpace ℝ (Fin p) ↦ z i₀) ⁻¹' ({0} : Set ℝ) := by
    intro z hz
    simp only [not_not, Set.mem_ofPred_eq] at hz
    simp [hz]
  rw [ae_iff]
  refine measure_mono_null hsub ?_
  rw [← Measure.map_apply (PiLp.continuous_apply 2 (fun _ : Fin p ↦ ℝ) i₀).measurable
    (measurableSet_singleton 0), hmap, hnull0]

/-- **Standard Hotelling's $T^2$ Fisher--Snedecor law**: if $Z \sim \mathcal{N}_p(0, I_p)$ and
$W \sim \mathcal{W}_p(\nu, I_p)$ are independent ($1 \le p \le \nu$), then
$\frac{\nu - p + 1}{p} \langle Z, W^{-1} Z \rangle$ has law $F_{p, \nu - p + 1}$. -/
theorem map_hotellingT2_stdGaussian_wishart {p ν : ℕ} (hp : 1 ≤ p) (hpν : p ≤ ν) :
    ((stdGaussian (EuclideanSpace ℝ (Fin p))).prod
        (TauCeti.Probability.nonsingularWishartMeasure (ν : ℝ) 1)).map
      (fun zW : EuclideanSpace ℝ (Fin p) ×
          selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
        (((ν : ℝ) - p + 1) / p) *
          ⟪zW.1, (zW.2 : Matrix (Fin p) (Fin p) ℝ)⁻¹.toEuclideanLin zW.1⟫) =
      TauCeti.Probability.fisherSnedecorMeasure p ((ν : ℝ) - p + 1) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hνp_pos : (0 : ℝ) < (ν : ℝ) - p + 1 := by
    have : (p : ℝ) ≤ ν := Nat.cast_le.mpr hpν
    linarith
  have hn : (p : ℝ) - 1 < ν := by
    have : (p : ℝ) ≤ ν := Nat.cast_le.mpr hpν
    linarith
  let μZ : Measure (EuclideanSpace ℝ (Fin p)) := stdGaussian (EuclideanSpace ℝ (Fin p))
  let μW : Measure (selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ)) :=
    nonsingularWishartMeasure (ν : ℝ) 1
  let _ : IsProbabilityMeasure μW :=
    isProbabilityMeasure_nonsingularWishartMeasure Matrix.PosDef.one hn
  let i₀ : Fin p := ⟨0, hp⟩
  let e₀ : EuclideanSpace ℝ (Fin p) := EuclideanSpace.single i₀ (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by
    simp [e₀]
  have he₀_quad : ∀ W : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ),
      ⟪e₀, (W : Matrix (Fin p) (Fin p) ℝ)⁻¹.toEuclideanLin e₀⟫ =
        (W : Matrix (Fin p) (Fin p) ℝ)⁻¹ i₀ i₀ := by
    intro W
    simp [e₀, EuclideanSpace.inner_single_left, Matrix.toLpLin_apply, Matrix.mulVec_single]
  let g : EuclideanSpace ℝ (Fin p) ×
      selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) → ℝ :=
    fun zW ↦ (((ν : ℝ) - p + 1) / p) *
      ⟪zW.1, (zW.2 : Matrix (Fin p) (Fin p) ℝ)⁻¹.toEuclideanLin zW.1⟫
  let g₀ : EuclideanSpace ℝ (Fin p) ×
      selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) → ℝ :=
    fun zW ↦ (((ν : ℝ) - p + 1) / p) *
      (‖zW.1‖ ^ 2 * ((zW.2 : Matrix (Fin p) (Fin p) ℝ)⁻¹ i₀ i₀))
  have hg_meas : Measurable g := measurable_hotellingT2Stat ν p
  have hg₀_meas : Measurable g₀ := by
    refine measurable_const.mul ((continuous_norm.pow 2).measurable.comp measurable_fst |>.mul ?_)
    exact (measurable_matrix_inv.comp (measurable_subtypeVal.comp measurable_snd)).eval_matrix
  have hmap_eq : (μZ.prod μW).map g = (μZ.prod μW).map g₀ := by
    ext s hs
    rw [Measure.map_apply hg_meas hs, Measure.map_apply hg₀_meas hs,
      Measure.prod_apply (hg_meas hs), Measure.prod_apply (hg₀_meas hs)]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_ne_zero_stdGaussian hp] with z hz
    have hz_norm : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
    let u : EuclideanSpace ℝ (Fin p) := ‖z‖⁻¹ • z
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hz_norm]
    have hz_eq : z = ‖z‖ • u := by
      dsimp [u]
      rw [smul_smul, mul_inv_cancel₀ hz_norm, one_smul]
    let Q : Matrix (Fin p) (Fin p) ℝ := householderReflect u e₀
    have hQT_det : Qᵀ.det ≠ 0 := by
      rw [Matrix.det_transpose]
      exact det_householderReflect_ne_zero u e₀
    have hQ_apply : Q.toEuclideanLin e₀ = u := householderReflect_toEuclideanLin_eq hu_norm he₀_norm
    have hQu : Qᵀ.toEuclideanLin u = e₀ := by
      calc
        Qᵀ.toEuclideanLin u = Qᵀ.toEuclideanLin (Q.toEuclideanLin e₀) := by rw [hQ_apply]
        _ = (Qᵀ * Q).toEuclideanLin e₀ := by
              simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
        _ = e₀ := by
              rw [householderReflect_transpose_mul]
              simp
    have hW_cong : μW.map (Matrix.symmetricCongruenceLinearMap Qᵀ) = μW := by
      have hc := map_symmetricCongruenceLinearMap_nonsingularWishartMeasure_of_det_ne_zero
        (ν : ℝ) (1 : Matrix (Fin p) (Fin p) ℝ) hQT_det
      rwa [Matrix.mul_one, Matrix.transpose_transpose, householderReflect_transpose_mul] at hc
    have hcong_meas : Measurable (Matrix.symmetricCongruenceLinearMap Qᵀ) :=
      (LinearMap.continuous_of_finiteDimensional _).measurable
    have hpre : Prod.mk z ⁻¹' (g ⁻¹' s) =
        Matrix.symmetricCongruenceLinearMap Qᵀ ⁻¹' (Prod.mk z ⁻¹' (g₀ ⁻¹' s)) := by
      ext W
      simp only [mem_preimage, g, g₀]
      have hquad : ⟪z, (W : Matrix (Fin p) (Fin p) ℝ)⁻¹.toEuclideanLin z⟫ =
          ‖z‖ ^ 2 *
            ((Matrix.symmetricCongruenceLinearMap Qᵀ W : Matrix (Fin p) (Fin p) ℝ)⁻¹ i₀ i₀) := by
        have hcoe : (Matrix.symmetricCongruenceLinearMap Qᵀ W : Matrix (Fin p) (Fin p) ℝ) =
            Qᵀ * (W : Matrix (Fin p) (Fin p) ℝ) * (Qᵀ)ᵀ :=
          Matrix.coe_symmetricCongruenceLinearMap_apply Qᵀ W
        calc
          ⟪z, (W : Matrix (Fin p) (Fin p) ℝ)⁻¹.toEuclideanLin z⟫
              = ⟪‖z‖ • u, (W : Matrix (Fin p) (Fin p) ℝ)⁻¹.toEuclideanLin (‖z‖ • u)⟫ := by
                  conv_lhs => rw [hz_eq]
          _ = ‖z‖ ^ 2 * ⟪u, (W : Matrix (Fin p) (Fin p) ℝ)⁻¹.toEuclideanLin u⟫ := by
                  rw [map_smul, real_inner_smul_left, real_inner_smul_right]
                  ring
          _ = ‖z‖ ^ 2 * ⟪Qᵀ.toEuclideanLin u,
                (Qᵀ * (W : Matrix (Fin p) (Fin p) ℝ) * (Qᵀ)ᵀ)⁻¹.toEuclideanLin
                  (Qᵀ.toEuclideanLin u)⟫ := by
                  rw [inner_toEuclideanLin_inv_congruence (isUnit_iff_ne_zero.mpr hQT_det) u]
          _ = ‖z‖ ^ 2 *
                ((Matrix.symmetricCongruenceLinearMap Qᵀ W : Matrix (Fin p) (Fin p) ℝ)⁻¹
                  i₀ i₀) := by
                  rw [← hcoe, ← he₀_quad, hQu]
      rw [hquad]
    rw [hpre, ← Measure.map_apply hcong_meas ((hg₀_meas hs).preimage measurable_prodMk_left),
      hW_cong]
  let f₁ : EuclideanSpace ℝ (Fin p) → ℝ := fun z ↦ ‖z‖ ^ 2
  let f₂ : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) → ℝ :=
    fun W ↦ ((W : Matrix (Fin p) (Fin p) ℝ)⁻¹ i₀ i₀)⁻¹
  let q : ℝ × ℝ → ℝ := fun ab ↦ ab.1 / (p : ℝ) / (ab.2 / ((ν : ℝ) - p + 1))
  have hf₁_meas : Measurable f₁ := (continuous_norm.pow 2).measurable
  have hf₂_meas : Measurable f₂ :=
    (measurable_matrix_inv.comp measurable_subtypeVal).eval_matrix.inv
  have hq_meas : Measurable q := by fun_prop
  have hae_W : ∀ᵐ W ∂μW, f₂ W ≠ 0 := by
    filter_upwards [ae_posDef_nonsingularWishartMeasure (ν : ℝ)
      (1 : Matrix (Fin p) (Fin p) ℝ)] with W hW
    have hW_inv : ((W : Matrix (Fin p) (Fin p) ℝ)⁻¹).PosDef := hW.inv
    have hdiag : 0 < (W : Matrix (Fin p) (Fin p) ℝ)⁻¹ i₀ i₀ := hW_inv.diag_pos
    exact inv_ne_zero hdiag.ne'
  have hae_prod : g₀ =ᵐ[μZ.prod μW] q ∘ Prod.map f₁ f₂ := by
    have hae2 : ∀ᵐ zW : EuclideanSpace ℝ (Fin p) ×
        selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ∂μZ.prod μW, f₂ zW.2 ≠ 0 :=
      Measure.quasiMeasurePreserving_snd.ae hae_W
    filter_upwards [hae2] with ⟨z, W⟩ hW
    simp only [Function.comp_apply, Prod.map_apply, g₀, q, f₁, f₂]
    have hinv_inv : ((W : Matrix (Fin p) (Fin p) ℝ)⁻¹ i₀ i₀) =
        (((W : Matrix (Fin p) (Fin p) ℝ)⁻¹ i₀ i₀)⁻¹)⁻¹ := (inv_inv _).symm
    rw [hinv_inv]
    field_simp [hp_pos.ne', hνp_pos.ne', hW]
  have hmap₁ : μZ.map f₁ = chiSquaredMeasure (p : ℝ) := by
    simp [μZ, f₁]
  have hmap₂ : μW.map f₂ = chiSquaredMeasure ((ν : ℝ) - p + 1) := by
    have h := map_inv_inv_apply_nonsingularWishartMeasure
      (S := (1 : Matrix (Fin p) (Fin p) ℝ)) Matrix.PosDef.one hn i₀
    simpa [μW, f₂] using h
  calc
    (μZ.prod μW).map g
        = (μZ.prod μW).map g₀ := hmap_eq
    _ = (μZ.prod μW).map (q ∘ Prod.map f₁ f₂) := Measure.map_congr hae_prod
    _ = ((μZ.prod μW).map (Prod.map f₁ f₂)).map q :=
          (Measure.map_map hq_meas (hf₁_meas.prodMap hf₂_meas)).symm
    _ = ((μZ.map f₁).prod (μW.map f₂)).map q := by
          rw [Measure.map_prod_map μZ μW hf₁_meas hf₂_meas]
    _ = ((chiSquaredMeasure (p : ℝ)).prod (chiSquaredMeasure ((ν : ℝ) - p + 1))).map q := by
          rw [hmap₁, hmap₂]
    _ = fisherSnedecorMeasure p ((ν : ℝ) - p + 1) :=
          map_scaled_div_chiSquaredMeasure hp_pos hνp_pos

/-- **General-covariance Hotelling's $T^2$ Fisher--Snedecor law**: if $Z \sim \mathcal{N}_p(0, S)$
and $W \sim \mathcal{W}_p(\nu, S)$ are independent ($S > 0$, $1 \le p \le \nu$), then
$\frac{\nu - p + 1}{p} \langle Z, W^{-1} Z \rangle$ has law $F_{p, \nu - p + 1}$. -/
theorem map_hotellingT2_multivariateGaussian_wishart {p ν : ℕ} (hp : 1 ≤ p) (hpν : p ≤ ν)
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef) :
    ((multivariateGaussian (0 : EuclideanSpace ℝ (Fin p)) S).prod
        (TauCeti.Probability.nonsingularWishartMeasure (ν : ℝ) S)).map
      (fun zW : EuclideanSpace ℝ (Fin p) ×
          selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
        (((ν : ℝ) - p + 1) / p) *
          ⟪zW.1, (zW.2 : Matrix (Fin p) (Fin p) ℝ)⁻¹.toEuclideanLin zW.1⟫) =
      TauCeti.Probability.fisherSnedecorMeasure p ((ν : ℝ) - p + 1) := by
  have hn : (p : ℝ) - 1 < ν := by
    have : (p : ℝ) ≤ ν := Nat.cast_le.mpr hpν
    linarith
  let μZ₁ : Measure (EuclideanSpace ℝ (Fin p)) := stdGaussian (EuclideanSpace ℝ (Fin p))
  let μW₁ : Measure (selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ)) :=
    nonsingularWishartMeasure (ν : ℝ) 1
  let _ : IsProbabilityMeasure μW₁ :=
    isProbabilityMeasure_nonsingularWishartMeasure Matrix.PosDef.one hn
  let C : Matrix (Fin p) (Fin p) ℝ := CFC.sqrt S
  have hC_sq : C * C = S := CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg
  have hC_det : IsUnit C.det := by
    refine isUnit_iff_ne_zero.mpr fun h0 ↦ ?_
    have hp := hS.det_pos
    rw [← hC_sq, Matrix.det_mul, h0, mul_zero] at hp
    exact lt_irrefl 0 hp
  let TZ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p) :=
    Matrix.toEuclideanCLM (𝕜 := ℝ) C
  let TW : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) →
      selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) :=
    Matrix.symmetricCongruenceLinearMap C
  have hmeasZ : Measurable TZ := (Matrix.toEuclideanCLM (𝕜 := ℝ) C).continuous.measurable
  have hmeasW : Measurable TW := (LinearMap.continuous_of_finiteDimensional _).measurable
  have hZ : multivariateGaussian (0 : EuclideanSpace ℝ (Fin p)) S = μZ₁.map TZ :=
    multivariateGaussian_zero_eq_map_stdGaussian_sqrt S
  have hW : nonsingularWishartMeasure (ν : ℝ) S = μW₁.map TW :=
    nonsingularWishartMeasure_eq_map_sqrt (ν : ℝ) hS
  let g : EuclideanSpace ℝ (Fin p) ×
      selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) → ℝ :=
    fun zW ↦ (((ν : ℝ) - p + 1) / p) *
      ⟪zW.1, (zW.2 : Matrix (Fin p) (Fin p) ℝ)⁻¹.toEuclideanLin zW.1⟫
  have hg : Measurable g := measurable_hotellingT2Stat ν p
  have hcomp : g ∘ Prod.map TZ TW = g := by
    ext ⟨z, W⟩
    simp only [Function.comp_apply, Prod.map_apply, g, TZ, TW, Matrix.toEuclideanCLM_apply,
      Matrix.coe_symmetricCongruenceLinearMap_apply]
    congr 1
    exact inner_toEuclideanLin_inv_congruence hC_det z
  rw [hZ, hW]
  change ((μZ₁.map TZ).prod (μW₁.map TW)).map g =
    fisherSnedecorMeasure p ((ν : ℝ) - p + 1)
  rw [Measure.map_prod_map μZ₁ μW₁ hmeasZ hmeasW,
    Measure.map_map hg (hmeasZ.prodMap hmeasW), hcomp]
  exact map_hotellingT2_stdGaussian_wishart hp hpν

/-- **Random-variable Hotelling's $T^2$ law**: if `Z` and `W` are independent with
`HasLaw Z (multivariateGaussian 0 S) P` and `HasLaw W (nonsingularWishartMeasure ν S) P`
(`S.PosDef`, `1 ≤ p ≤ ν`), then `((ν - p + 1) / p) * ⟪Z ω, (W ω)⁻¹ Z ω⟫` has law
`fisherSnedecorMeasure p (ν - p + 1)`. -/
theorem hasLaw_hotellingT2_of_indep {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p ν : ℕ} (hp : 1 ≤ p) (hpν : p ≤ ν) {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef)
    {Z : Ω → EuclideanSpace ℝ (Fin p)}
    {W : Ω → selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ)}
    (hZW : IndepFun Z W P)
    (hZ : HasLaw Z (multivariateGaussian 0 S) P)
    (hW : HasLaw W (TauCeti.Probability.nonsingularWishartMeasure (ν : ℝ) S) P) :
    HasLaw (fun ω ↦ (((ν : ℝ) - p + 1) / p) *
        ⟪Z ω, (W ω : Matrix (Fin p) (Fin p) ℝ)⁻¹.toEuclideanLin (Z ω)⟫)
      (TauCeti.Probability.fisherSnedecorMeasure p ((ν : ℝ) - p + 1)) P := by
  let _ : IsProbabilityMeasure P := hZ.isProbabilityMeasure
  have hn : (p : ℝ) - 1 < ν := by
    have : (p : ℝ) ≤ ν := Nat.cast_le.mpr hpν
    linarith
  let _ : IsProbabilityMeasure (nonsingularWishartMeasure (ν : ℝ) S) :=
    isProbabilityMeasure_nonsingularWishartMeasure hS hn
  let f : EuclideanSpace ℝ (Fin p) ×
      selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) → ℝ :=
    fun zW ↦ (((ν : ℝ) - p + 1) / p) *
      ⟪zW.1, (zW.2 : Matrix (Fin p) (Fin p) ℝ)⁻¹.toEuclideanLin zW.1⟫
  let g : Ω → EuclideanSpace ℝ (Fin p) ×
      selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) :=
    fun ω ↦ (Z ω, W ω)
  have hlaw : HasLaw f (TauCeti.Probability.fisherSnedecorMeasure p ((ν : ℝ) - p + 1))
      ((multivariateGaussian 0 S).prod (nonsingularWishartMeasure (ν : ℝ) S)) :=
    ⟨(measurable_hotellingT2Stat ν p).aemeasurable,
      map_hotellingT2_multivariateGaussian_wishart hp hpν hS⟩
  exact HasLaw.fun_comp (Y := f) (X := g) hlaw (hZW.hasLaw_prod hZ hW)

/-- **Exact Hotelling's $T^2$ confidence-region coverage**: under the hypotheses of
`hasLaw_hotellingT2_of_indep`, for every significance level `ε ∈ Ioo 0 1`, the ellipsoid
`{ω | ⟪Z ω, (W ω)⁻¹ Z ω⟫ ≤ (p / (ν - p + 1)) * F_{p, ν - p + 1}.quantile (1 - ε)}`
has exact probability `1 - ε`. -/
theorem measureReal_hotellingT2_le_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p ν : ℕ} (hp : 1 ≤ p) (hpν : p ≤ ν) {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef)
    {Z : Ω → EuclideanSpace ℝ (Fin p)}
    {W : Ω → selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ)}
    (hZW : IndepFun Z W P)
    (hZ : HasLaw Z (multivariateGaussian 0 S) P)
    (hW : HasLaw W (TauCeti.Probability.nonsingularWishartMeasure (ν : ℝ) S) P)
    {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    P.real {ω | ⟪Z ω, (W ω : Matrix (Fin p) (Fin p) ℝ)⁻¹.toEuclideanLin (Z ω)⟫ ≤
        (p / ((ν : ℝ) - p + 1)) *
          (TauCeti.Probability.fisherSnedecorMeasure p ((ν : ℝ) - p + 1)).quantile (1 - ε)} =
      1 - ε := by
  let _ : IsProbabilityMeasure P := hZ.isProbabilityMeasure
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hνp_pos : (0 : ℝ) < (ν : ℝ) - p + 1 := by
    have : (p : ℝ) ≤ ν := Nat.cast_le.mpr hpν
    linarith
  let μF := fisherSnedecorMeasure p ((ν : ℝ) - p + 1)
  let _ : IsProbabilityMeasure μF := isProbabilityMeasure_fisherSnedecorMeasure hp_pos hνp_pos
  let _ : NullSingletonClass μF := by
    dsimp [μF]
    rw [fisherSnedecorMeasure_eq_withDensity]
    infer_instance
  have hlaw := hasLaw_hotellingT2_of_indep hp hpν hS hZW hZ hW
  set q := μF.quantile (1 - ε)
  have hset : {ω | ⟪Z ω, (W ω : Matrix (Fin p) (Fin p) ℝ)⁻¹.toEuclideanLin (Z ω)⟫ ≤
        (p / ((ν : ℝ) - p + 1)) * q} =
      {ω | (((ν : ℝ) - p + 1) / p) *
        ⟪Z ω, (W ω : Matrix (Fin p) (Fin p) ℝ)⁻¹.toEuclideanLin (Z ω)⟫ ≤ q} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro h
      calc
        (((ν : ℝ) - p + 1) / p) *
            ⟪Z ω, (W ω : Matrix (Fin p) (Fin p) ℝ)⁻¹.toEuclideanLin (Z ω)⟫
            ≤ (((ν : ℝ) - p + 1) / p) * ((p / ((ν : ℝ) - p + 1)) * q) :=
              mul_le_mul_of_nonneg_left h (div_nonneg hνp_pos.le hp_pos.le)
        _ = q := by field_simp [hp_pos.ne', hνp_pos.ne']
    · intro h
      calc
        ⟪Z ω, (W ω : Matrix (Fin p) (Fin p) ℝ)⁻¹.toEuclideanLin (Z ω)⟫
            = (p / ((ν : ℝ) - p + 1)) * ((((ν : ℝ) - p + 1) / p) *
                ⟪Z ω, (W ω : Matrix (Fin p) (Fin p) ℝ)⁻¹.toEuclideanLin (Z ω)⟫) := by
              field_simp [hp_pos.ne', hνp_pos.ne']
        _ ≤ (p / ((ν : ℝ) - p + 1)) * q :=
              mul_le_mul_of_nonneg_left h (div_nonneg hp_pos.le hνp_pos.le)
  rw [hset, hlaw.measureReal_eq (p := fun t : ℝ ↦ t ≤ q) measurableSet_Iic, Set.Iic_def,
    ← cdf_eq_real]
  exact Measure.cdf_quantile_of_noAtoms μF (sub_pos.mpr hε.2) (sub_lt_self 1 hε.1)

end HotellingT2

end ProbabilityTheory
