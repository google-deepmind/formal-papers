module

public import PaperLib.NumericalAnalysis.Approximation.Multiquadric
public import PaperLib.NumericalAnalysis.ScatteredData.MaternKernel

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import TauCeti.LinearAlgebra.Matrix.SchurComplement.Basic
import TauCeti.LinearAlgebra.Matrix.SchurComplement.Inertia
import TauCeti.LinearAlgebra.Matrix.SchurComplement.PosSemidef
import TauCeti.LinearAlgebra.Matrix.SchurComplement.Quotient
import TauCeti.LinearAlgebra.Matrix.SchurComplement.Rank

/-!
# Inverse Multiquadric Kernels, Fekete Cardinal Lagrange Bounds, and Rippa's LOOCV Identity

This module develops three reusable components of scattered-data kernel interpolation theory on
top of `PaperLib.NumericalAnalysis.ScatteredData.MaternKernel` and
`PaperLib.NumericalAnalysis.Approximation.Multiquadric`:

1. **Inverse Multiquadric (IMQ) kernel strict positive definiteness and $C^\infty$ smoothness
   (`MeasureTheory`, `RadialBasis`)**: `RadialBasis.inverseMultiquadricKernel`, the Gaussian
   scale-mixture identity `MeasureTheory.inverseMultiquadric_eq_integral`, unconditional strict
   positive definiteness (`RadialBasis.isStrictlyPosDefKernel_inverseMultiquadricKernel`) and
   positive semidefiniteness for $c \ne 0$, scaled IMQ strict positive definiteness for
   $\varepsilon \ne 0$ (`RadialBasis.isStrictlyPosDefKernel_inverseMultiquadric_scaled`), and global
   $C^n$ smoothness for every $n : \mathrm{WithTop}\;\mathbb{N}^\infty$
   (`RadialBasis.contDiff_inverseMultiquadric_norm`,
   `RadialBasis.contDiff_uncurry_inverseMultiquadricKernel`).
2. **Cardinal Lagrange basis and RKHS Fekete bound (`RKHS`)**: `RKHS.cardinalLagrange`, Cramer's
   rule formula (`RKHS.cardinalLagrange_apply_eq_det_updateCol_div`), cardinal expansion of the
   native-space interpolant, Schur-complement determinant and power-function factorizations, the
   RKHS Fekete inequality `RKHS.sq_cardinalLagrange_le_det_update_div` (without requiring
   positivity of the updated collocation matrix), and the Fekete Lebesgue-function bound
   `RKHS.sum_abs_cardinalLagrange_le_card_of_isMaxDet`.
3. **Rippa's Leave-One-Out Cross-Validation (LOOCV) identity and witnesses
   (`RKHS`, `RadialBasis`)**: `RKHS.loocvResidual`, diagonal positivity of $K_X^{-1}$, Rippa's
   algebraic identities `RKHS.loocvResidual_mul_inv_diag_eq_interpCoeffs`,
   `RKHS.loocvResidual_eq_interpCoeffs_div_inv_diag`, and
   `RKHS.loocvResidual_eq_interpCoeffs_mul_powerFunction_sq`, the error vector
   `RKHS.loocvErrorVec` with $\ell^\infty$ and $\ell^2$ norm identities, and explicit non-vacuity
   and sharpness witnesses on $\mathbb{R}$.

## Main declarations

* `RadialBasis.inverseMultiquadricKernel`, `RadialBasis.inverseMultiquadricKernel_def`,
  `RadialBasis.inverseMultiquadricKernel_symm`, `RadialBasis.inverseMultiquadricKernel_neg_param`,
  `RadialBasis.inverseMultiquadricKernel_self`,
  `RadialBasis.inverseMultiquadricKernel_eq_unnormalizedMultiquadricKernel`
* `MeasureTheory.inverseMultiquadric_eq_integral`,
  `RadialBasis.isStrictlyPosDefKernel_inverseMultiquadricKernel`,
  `RadialBasis.posSemidef_inverseMultiquadricKernel`,
  `RadialBasis.isStrictlyPosDefKernel_inverseMultiquadric_scaled`,
  `RadialBasis.contDiff_inverseMultiquadric_norm`,
  `RadialBasis.contDiff_uncurry_inverseMultiquadricKernel`
* `RKHS.cardinalLagrange`, `RKHS.cardinalLagrange_def`,
  `RKHS.cardinalLagrange_mem_nodalSubspace`, `RKHS.cardinalLagrange_apply_eq`,
  `RKHS.cardinalLagrange_apply_node`, `RKHS.cardinalLagrange_apply_eq_det_updateCol_div`,
  `RKHS.kernelInterpolant_eq_sum_smul_cardinalLagrange`,
  `RKHS.kernelInterpolant_apply_eq_sum_cardinalLagrange`,
  `RKHS.sq_cardinalLagrange_le_det_update_div`,
  `RKHS.abs_cardinalLagrange_le_one_of_isMaxDet`,
  `RKHS.sum_abs_cardinalLagrange_le_card_of_isMaxDet`
* `RKHS.loocvResidual`, `RKHS.loocvResidual_def`, `RKHS.inv_collocationMatrix_diag_pos`,
  `RKHS.loocvResidual_mul_inv_diag_eq_interpCoeffs`,
  `RKHS.loocvResidual_eq_interpCoeffs_div_inv_diag`,
  `RKHS.loocvResidual_eq_interpCoeffs_mul_powerFunction_sq`,
  `RKHS.loocvErrorVec`, `RKHS.loocvErrorVec_apply`,
  `RKHS.norm_loocvErrorVec_eq`, `RKHS.norm_toLp_loocvErrorVec_eq`
* `RadialBasis.posDef_inverseMultiquadricKernel_finTwo`,
  `RadialBasis.not_posDef_and_det_eq_zero_inverseMultiquadricKernel_coincident`,
  `RKHS.loocvResidual_gaussian_finTwo_witness`,
  `RKHS.cardinalLagrange_vs_update_gaussian_finTwo_witness`

## References

* Akil Narayan, Liang Yan, Tao Zhou, *Optimal design for kernel interpolation: applications to
  uncertainty quantification*, arXiv:2104.06291 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory Set Filter Function InnerProductSpace Matrix
open scoped InnerProductSpace Topology ContDiff

/-! ### 1. Inverse Multiquadric Kernel: Gaussian Scale Mixture, SPD, and Regularity -/

namespace Matrix

/-- Scaling a strictly positive-definite scalar kernel by a positive constant preserves strict
positive definiteness. -/
theorem IsStrictlyPosDefKernel.smul_pos {Ω : Type*} {K : Ω → Ω → ℝ}
    (hK : IsStrictlyPosDefKernel K) {α : ℝ} (hα : 0 < α) :
    IsStrictlyPosDefKernel (fun x y ↦ α * K x y) :=
  isStrictlyPosDefKernel_iff_isStrictlyCPD_bot.mpr
    ((isStrictlyPosDefKernel_iff_isStrictlyCPD_bot.mp hK).smul_pos hα)

end Matrix

namespace RadialBasis

section SeminormedIMQ

variable {E : Type*} [SeminormedAddCommGroup E]

/-- The inverse multiquadric (IMQ) radial kernel $K_{-1, c}(x, y) = (c^2 + \|x - y\|^2)^{-1/2}$
on a seminormed additive commutative group. -/
noncomputable def inverseMultiquadricKernel (c : ℝ) (x y : E) : ℝ :=
  inverseMultiquadric c ‖x - y‖

/-- Definitional unfolding of `RadialBasis.inverseMultiquadricKernel`. -/
theorem inverseMultiquadricKernel_def (c : ℝ) (x y : E) :
    inverseMultiquadricKernel c x y = inverseMultiquadric c ‖x - y‖ := by rfl

/-- Symmetry of `RadialBasis.inverseMultiquadricKernel`. -/
theorem inverseMultiquadricKernel_symm (c : ℝ) (x y : E) :
    inverseMultiquadricKernel c x y = inverseMultiquadricKernel c y x := by
  rw [inverseMultiquadricKernel_def, inverseMultiquadricKernel_def, norm_sub_rev]

@[simp, grind =]
theorem inverseMultiquadricKernel_neg_param (c : ℝ) (x y : E) :
    inverseMultiquadricKernel (-c) x y = inverseMultiquadricKernel c x y := by
  simp [inverseMultiquadricKernel_def]

@[simp, grind =]
theorem inverseMultiquadricKernel_self (c : ℝ) (x : E) :
    inverseMultiquadricKernel c x x = |c|⁻¹ := by
  rw [inverseMultiquadricKernel_def, sub_self, norm_zero, inverseMultiquadric_eq_inv_sqrt]
  simp [Real.sqrt_sq_eq_abs]

/-- Bridge between `RadialBasis.inverseMultiquadricKernel` and
`RadialBasis.unnormalizedMultiquadricKernel (-1)`. -/
theorem inverseMultiquadricKernel_eq_unnormalizedMultiquadricKernel (c : ℝ) (x y : E) :
    inverseMultiquadricKernel c x y = unnormalizedMultiquadricKernel (-1) c x y := by
  rw [inverseMultiquadricKernel_def, inverseMultiquadric_def, unnormalizedMultiquadricKernel_def]

/-- Strict positivity of `RadialBasis.inverseMultiquadricKernel` for any $c \ne 0$. -/
theorem inverseMultiquadricKernel_pos {c : ℝ} (hc : c ≠ 0) (x y : E) :
    0 < inverseMultiquadricKernel c x y := by
  rw [inverseMultiquadricKernel_def, inverseMultiquadric_def]
  exact unnormalizedMultiquadric_pos (-1) hc ‖x - y‖

/-- Scaling identity for the unit-parameter inverse multiquadric profile:
$\phi_{-1, 1}(\varepsilon r) = |\varepsilon|^{-1} \phi_{-1, |\varepsilon|^{-1}}(r)$ for
$\varepsilon \ne 0$. -/
theorem inverseMultiquadric_one_mul {ε : ℝ} (hε : ε ≠ 0) (r : ℝ) :
    inverseMultiquadric 1 (ε * r) = |ε|⁻¹ * inverseMultiquadric |ε|⁻¹ r := by
  rw [inverseMultiquadric_eq_inv_sqrt, inverseMultiquadric_eq_inv_sqrt, ← mul_inv]
  congr 1
  calc Real.sqrt (1 ^ 2 + (ε * r) ^ 2)
      = Real.sqrt (ε ^ 2 * ((ε ^ 2)⁻¹ + r ^ 2)) := by
        congr 1
        field_simp [hε]
    _ = Real.sqrt (ε ^ 2) * Real.sqrt ((ε ^ 2)⁻¹ + r ^ 2) :=
        Real.sqrt_mul (sq_nonneg ε) _
    _ = |ε| * Real.sqrt ((|ε|⁻¹) ^ 2 + r ^ 2) := by
        rw [Real.sqrt_sq_eq_abs, inv_pow, sq_abs]

end SeminormedIMQ

end RadialBasis

namespace MeasureTheory

/-- **Gaussian scale-mixture representation of the inverse multiquadric profile**: for every
$c \ne 0$ and $r \in \mathbb{R}$,
$(c^2 + r^2)^{-1/2} = \frac{2}{\sqrt{\pi}} \int_0^\infty e^{-c^2 t^2} e^{-t^2 r^2}\,\mathrm{d}t$. -/
theorem inverseMultiquadric_eq_integral {c : ℝ} (hc : c ≠ 0) (r : ℝ) :
    RadialBasis.inverseMultiquadric c r = (2 / Real.sqrt Real.pi) *
      ∫ t in Set.Ioi (0 : ℝ), Real.exp (-c ^ 2 * t ^ 2) * Real.exp (-(t ^ 2 * r ^ 2)) := by
  have heq : (fun t : ℝ ↦ Real.exp (-c ^ 2 * t ^ 2) * Real.exp (-(t ^ 2 * r ^ 2))) =
      fun t : ℝ ↦ Real.exp (-(c ^ 2 + r ^ 2) * t ^ 2) := by
    ext t
    rw [← Real.exp_add]
    congr 1
    ring
  have hpos : 0 < c ^ 2 + r ^ 2 := by positivity
  have hpi_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  rw [heq, integral_gaussian_Ioi (c ^ 2 + r ^ 2), Real.sqrt_div Real.pi_pos.le,
    RadialBasis.inverseMultiquadric_eq_inv_sqrt]
  field_simp [hpi_pos.ne', (Real.sqrt_pos.mpr hpos).ne']

end MeasureTheory

namespace RadialBasis

section InnerProductIMQ

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- **Unconditional strict positive definiteness of `inverseMultiquadricKernel`**: for any
nonzero shape parameter $c \ne 0$ on any real inner-product space $V$, `inverseMultiquadricKernel c`
is strictly positive definite. -/
theorem isStrictlyPosDefKernel_inverseMultiquadricKernel {c : ℝ} (hc : c ≠ 0) :
    Matrix.IsStrictlyPosDefKernel (inverseMultiquadricKernel c (E := V)) := by
  rw [Matrix.isStrictlyPosDefKernel_iff]
  refine ⟨inverseMultiquadricKernel_symm c, fun N x hx w hw ↦ ?_⟩
  let φ : ℝ → ℝ := fun t ↦ Real.exp (-c ^ 2 * t ^ 2)
  have hφ_int : IntegrableOn φ (Ioi 0) := by
    simpa [φ] using (integrableOn_Ioi_exp_neg_mul_sq_iff (b := c ^ 2)).mpr (sq_pos_of_ne_zero hc)
  let g : Fin (N + 1) → Fin (N + 1) → ℝ → ℝ := fun j k t ↦
    w j * w k * (φ t * gaussianKernel (t ^ 2) (x j) (x k))
  have hg_int : ∀ j k, IntegrableOn (g j k) (Ioi 0) := fun j k ↦ by
    have hgk_cont : Continuous (fun t : ℝ ↦ φ t * gaussianKernel (t ^ 2) (x j) (x k)) := by
      have hgk_eq : (fun t : ℝ ↦ gaussianKernel (t ^ 2) (x j) (x k)) =
          fun t : ℝ ↦ Real.exp (-t ^ 2 * ‖x j - x k‖ ^ 2) := by
        ext t
        rw [gaussianKernel_def]
      rw [show (fun t : ℝ ↦ φ t * gaussianKernel (t ^ 2) (x j) (x k)) =
          fun t : ℝ ↦ φ t * Real.exp (-t ^ 2 * ‖x j - x k‖ ^ 2) by
        ext t; exact congrArg (φ t * ·) (congrFun hgk_eq t)]
      fun_prop
    refine (hφ_int.const_mul |w j * w k|).mono'
      ((continuous_const.mul hgk_cont).continuousOn.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
    have hφ_nn : 0 ≤ φ t := (Real.exp_pos _).le
    have hgk_nn : 0 ≤ gaussianKernel (t ^ 2) (x j) (x k) := by
      rw [gaussianKernel_def]
      exact (Real.exp_pos _).le
    have hgk_le : gaussianKernel (t ^ 2) (x j) (x k) ≤ 1 := by
      rw [gaussianKernel_def]
      exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg t, sq_nonneg ‖x j - x k‖])
    rw [Real.norm_eq_abs, show |g j k t| =
        |w j * w k| * (φ t * gaussianKernel (t ^ 2) (x j) (x k)) by
      simp only [g, abs_mul, abs_of_nonneg hφ_nn, abs_of_nonneg hgk_nn]]
    calc |w j * w k| * (φ t * gaussianKernel (t ^ 2) (x j) (x k))
        ≤ |w j * w k| * (φ t * 1) := by gcongr
      _ = |w j * w k| * φ t := by ring
  let F : ℝ → ℝ := fun t ↦ ∑ j, ∑ k, g j k t
  have hF_int : IntegrableOn F (Ioi 0) :=
    integrable_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦ hg_int j k
  have hrep : ∀ a b : V, inverseMultiquadricKernel c a b =
      (2 / Real.sqrt Real.pi) * ∫ t in Ioi (0 : ℝ), φ t * gaussianKernel (t ^ 2) a b := by
    intro a b
    rw [inverseMultiquadricKernel_def, MeasureTheory.inverseMultiquadric_eq_integral hc]
    congr 1
    exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
      dsimp only [φ]
      rw [gaussianKernel_def, neg_mul]
      congr 1
      ring_nf
  have hquad : (∑ j, ∑ k, w j * w k * inverseMultiquadricKernel c (x j) (x k)) =
      (2 / Real.sqrt Real.pi) * ∫ t in Ioi (0 : ℝ), F t := by
    calc ∑ j, ∑ k, w j * w k * inverseMultiquadricKernel c (x j) (x k)
        = ∑ j, ∑ k, (2 / Real.sqrt Real.pi) * ∫ t in Ioi (0 : ℝ), g j k t :=
          Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by
            rw [hrep (x j) (x k), show g j k = fun t ↦ (w j * w k) *
              (φ t * gaussianKernel (t ^ 2) (x j) (x k)) from rfl, integral_const_mul]
            ring
      _ = (2 / Real.sqrt Real.pi) * ∑ j, ∑ k, ∫ t in Ioi (0 : ℝ), g j k t := by
          simp_rw [← Finset.mul_sum]
      _ = (2 / Real.sqrt Real.pi) * ∑ j, ∫ t in Ioi (0 : ℝ), ∑ k, g j k t :=
          congrArg _ (Finset.sum_congr rfl fun j _ ↦
            (integral_finsetSum _ fun k _ ↦ hg_int j k).symm)
      _ = (2 / Real.sqrt Real.pi) * ∫ t in Ioi (0 : ℝ), F t :=
          congrArg _ (integral_finsetSum _ fun j _ ↦
            integrable_finsetSum _ fun k _ ↦ hg_int j k).symm
  rw [hquad]
  refine mul_pos (by positivity) ?_
  have hF_pos : ∀ t ∈ Ioi (0 : ℝ), 0 < F t := fun t (ht : 0 < t) ↦ by
    have hgauss_pos := (Matrix.isStrictlyPosDefKernel_iff.mp
      (isStrictlyPosDefKernel_gaussianKernel (V := V) (t := t ^ 2) (sq_pos_of_pos ht))).2
      N x hx w hw
    rw [show F t = φ t * ∑ j, ∑ k, w j * w k * gaussianKernel (t ^ 2) (x j) (x k) by
      simp only [F, g, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring]
    exact mul_pos (Real.exp_pos _) hgauss_pos
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ (hF_pos t ht).le) hF_int]
  exact (by simp [Real.volume_Ioo] : (0 : ENNReal) < volume (Ioo (1 : ℝ) 2)).trans_le
    (measure_mono fun t ht ↦ ⟨(hF_pos t (lt_trans zero_lt_one ht.1)).ne',
      lt_trans zero_lt_one ht.1⟩)

/-- Positive semidefiniteness of `RadialBasis.inverseMultiquadricKernel c` for any $c \ne 0$. -/
theorem posSemidef_inverseMultiquadricKernel {c : ℝ} (hc : c ≠ 0) :
    Matrix.PosSemidef (inverseMultiquadricKernel c (E := V)) :=
  (isStrictlyPosDefKernel_inverseMultiquadricKernel hc).posSemidef

/-- **Strict positive definiteness of the scaled inverse multiquadric kernel**: for every
$\varepsilon \ne 0$, $(x, y) \mapsto \phi_{-1, 1}(\varepsilon \|x - y\|)$ is strictly positive
definite on any real inner-product space $V$. -/
theorem isStrictlyPosDefKernel_inverseMultiquadric_scaled {ε : ℝ} (hε : ε ≠ 0) :
    Matrix.IsStrictlyPosDefKernel (fun x y : V ↦ inverseMultiquadric 1 (ε * ‖x - y‖)) := by
  have heq : (fun x y : V ↦ inverseMultiquadric 1 (ε * ‖x - y‖)) =
      fun x y : V ↦ |ε|⁻¹ * inverseMultiquadricKernel |ε|⁻¹ x y := by
    ext x y
    rw [inverseMultiquadricKernel_def, inverseMultiquadric_one_mul hε]
  rw [heq]
  exact (isStrictlyPosDefKernel_inverseMultiquadricKernel
    (inv_ne_zero (abs_ne_zero.mpr hε))).smul_pos (inv_pos.mpr (abs_pos.mpr hε))

/-- Global $C^n$ smoothness of $w \mapsto \phi_{-1, c}(\|w\|)$ on any real inner-product space $V$
for $c \ne 0$ and any regularity order $n : \mathrm{WithTop}\;\mathbb{N}^\infty$. -/
theorem contDiff_inverseMultiquadric_norm {c : ℝ} (hc : c ≠ 0) (n : WithTop ℕ∞) :
    ContDiff ℝ n (fun w : V ↦ inverseMultiquadric c ‖w‖) := by
  have heq : (fun w : V ↦ inverseMultiquadric c ‖w‖) =
      fun w : V ↦ (Real.sqrt (c ^ 2 + ‖w‖ ^ 2))⁻¹ := by
    ext w
    exact inverseMultiquadric_eq_inv_sqrt c ‖w‖
  rw [heq]
  refine ContDiff.inv ?_ fun w ↦ Real.sqrt_ne_zero'.mpr (by positivity)
  exact (contDiff_const.add (contDiff_norm_sq ℝ)).sqrt fun w ↦ by positivity

/-- Joint global $C^n$ smoothness of `Function.uncurry (inverseMultiquadricKernel c)` on
$V \times V$ for $c \ne 0$ and any regularity order $n : \mathrm{WithTop}\;\mathbb{N}^\infty$. -/
theorem contDiff_uncurry_inverseMultiquadricKernel {c : ℝ} (hc : c ≠ 0) (n : WithTop ℕ∞) :
    ContDiff ℝ n (Function.uncurry (inverseMultiquadricKernel c (E := V))) := by
  have heq : Function.uncurry (inverseMultiquadricKernel c (E := V)) =
      fun p : V × V ↦ inverseMultiquadric c ‖p.1 - p.2‖ := by
    ext ⟨x, y⟩
    rw [Function.uncurry_apply_pair, inverseMultiquadricKernel_def]
  rw [heq]
  exact (contDiff_inverseMultiquadric_norm hc n).comp (contDiff_fst.sub contDiff_snd)

end InnerProductIMQ

section IMQWitnesses

/-- **Positive IMQ witness on $\mathbb{R}$**: at distinct nodes `![0, 1]` with parameter $c \ne 0$,
the $2 \times 2$ inverse multiquadric collocation matrix is strictly positive definite. -/
theorem posDef_inverseMultiquadricKernel_finTwo {c : ℝ} (hc : c ≠ 0) :
    (Matrix.of fun i j : Fin 2 ↦
      inverseMultiquadricKernel c (![(0 : ℝ), 1] i) (![(0 : ℝ), 1] j)).PosDef := by
  refine (isStrictlyPosDefKernel_inverseMultiquadricKernel (V := ℝ) hc).posDef_of_injective ?_
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

/-- **Negative / singular IMQ witness on $\mathbb{R}$**: at coinciding nodes `![0, 0]`, the
$2 \times 2$ inverse multiquadric collocation matrix fails strict positive definiteness and has
determinant $0$. -/
theorem not_posDef_and_det_eq_zero_inverseMultiquadricKernel_coincident (c : ℝ) :
    let K : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j : Fin 2 ↦
        inverseMultiquadricKernel c (![(0 : ℝ), 0] i) (![(0 : ℝ), 0] j)
    ¬ K.PosDef ∧ K.det = 0 := by
  intro K
  have hK_entry : ∀ i j : Fin 2, K i j = |c|⁻¹ := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [K]
  refine ⟨fun hpd ↦ ?_, ?_⟩
  · let v : Fin 2 → ℝ := ![1, -1]
    have hv : v ≠ 0 := fun h0 ↦ by
      have hv0 : v 0 = 0 := congrFun h0 0
      simp [v] at hv0
    have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hpd).2 hv
    have hzero : star v ⬝ᵥ K *ᵥ v = 0 := by
      simp [v, dotProduct, Matrix.mulVec, Fin.sum_univ_two, hK_entry]
    linarith
  · rw [Matrix.det_fin_two, hK_entry 0 0, hK_entry 1 1, hK_entry 0 1, hK_entry 1 0, sub_self]

end IMQWitnesses

end RadialBasis

/-! ### 2. Cardinal Lagrange Basis and RKHS Fekete Bound -/

namespace RKHS

section CardinalLagrange

section SubmatrixPosDef

variable {Ω ι : Type*} (H : Type*) [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H Ω ℝ]

private lemma posDef_collocationMatrix_sub {x : ι → Ω}
    (hK : (collocationMatrix H x).PosDef) (j : ι) :
    (collocationMatrix H (fun a : {a // a ≠ j} ↦ x a.val)).PosDef := by
  have heq : collocationMatrix H (fun a : {a // a ≠ j} ↦ x a.val) =
      (collocationMatrix H x).submatrix Subtype.val Subtype.val := by
    ext a b
    simp [collocationMatrix_apply]
  rw [heq]
  exact hK.submatrix Subtype.val_injective

end SubmatrixPosDef

variable {Ω ι : Type*} [Fintype ι] [DecidableEq ι] (H : Type*) [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H Ω ℝ]

private lemma kernel_one_symm (a b : Ω) : RKHS.kernel H a b 1 = RKHS.kernel H b a 1 := by
  simpa using (RKHS.kernel_inner H a b (1 : ℝ) (1 : ℝ)).trans
    ((real_inner_comm _ _).trans (RKHS.kernel_inner H b a (1 : ℝ) (1 : ℝ)).symm)

/-- The $j$-th cardinal Lagrange interpolant $\ell_j = s_X(e_j) \in V(X)$ associated with a node
family $x : \iota \to \Omega$ in a complete real RKHS `H`. -/
noncomputable def cardinalLagrange (x : ι → Ω) (j : ι) : H :=
  kernelInterpolant H x (Pi.single j 1)

/-- Definitional unfolding of `RKHS.cardinalLagrange`. -/
theorem cardinalLagrange_def (x : ι → Ω) (j : ι) :
    cardinalLagrange H x j = kernelInterpolant H x (Pi.single j 1) := by rfl

/-- Every cardinal Lagrange interpolant belongs to `RKHS.nodalSubspace H x`. -/
theorem cardinalLagrange_mem_nodalSubspace (x : ι → Ω) (j : ι) :
    cardinalLagrange H x j ∈ nodalSubspace H x :=
  kernelInterpolant_mem_nodalSubspace H x (Pi.single j 1)

/-- Explicit formula $\ell_j(z) = (K_X^{-1} k_X(z))_j$ for evaluating `RKHS.cardinalLagrange`. -/
theorem cardinalLagrange_apply_eq (x : ι → Ω) (j : ι) (z : Ω) :
    cardinalLagrange H x j z =
      ((collocationMatrix H x)⁻¹ *ᵥ fun i ↦ RKHS.kernel H (x i) z 1) j := by
  rw [cardinalLagrange_def, kernelInterpolant_apply_eq_dotProduct_symm,
    single_one_dotProduct]

/-- Cardinal basis expansion of `RKHS.kernelInterpolant`: $s_{X, y} = \sum_j y_j \ell_j$ in `H`. -/
theorem kernelInterpolant_eq_sum_smul_cardinalLagrange (x : ι → Ω) (y : ι → ℝ) :
    kernelInterpolant H x y = ∑ j, y j • cardinalLagrange H x j := by
  have hcoeff : ∀ i : ι, interpCoeffs H x y i =
      ∑ j, y j * interpCoeffs H x (Pi.single j 1) i := fun i ↦ by
    have hy : y = ∑ j, y j • Pi.single j (1 : ℝ) := by
      ext k
      simp [Finset.sum_apply, Pi.single_apply]
    rw [interpCoeffs_def]
    conv_lhs => rw [hy]
    rw [Matrix.mulVec_sum]
    simp only [Finset.sum_apply, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, interpCoeffs_def]
  rw [kernelInterpolant_def]
  simp_rw [hcoeff, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [cardinalLagrange_def, kernelInterpolant_def, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ (smul_smul (y j) _ _).symm

/-- Pointwise cardinal basis expansion $s_{X, y}(z) = \sum_j y_j \ell_j(z)$. -/
theorem kernelInterpolant_apply_eq_sum_cardinalLagrange (x : ι → Ω) (y : ι → ℝ) (z : Ω) :
    kernelInterpolant H x y z = ∑ j, y j * cardinalLagrange H x j z := by
  rw [kernelInterpolant_eq_sum_smul_cardinalLagrange, ← RKHS.eval_apply z, map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [RKHS.eval_apply]

section PosDefCardinal

variable {H} {x : ι → Ω} (hK : (collocationMatrix H x).PosDef)
include hK

/-- Nodal Kronecker property of `RKHS.cardinalLagrange`: $\ell_j(x_i) = \delta_{i, j}$ when
`(collocationMatrix H x).PosDef`. -/
theorem cardinalLagrange_apply_node (j i : ι) :
    cardinalLagrange H x j (x i) = if i = j then 1 else 0 := by
  rw [cardinalLagrange_def, kernelInterpolant_apply_node hK, Pi.single_apply]

/-- **Cramer's rule formula for cardinal Lagrange functions**: when
`(collocationMatrix H x).PosDef`,
$\ell_j(z) = \det(K_X[j \leftarrow k_X(z)]) / \det(K_X)$. -/
theorem cardinalLagrange_apply_eq_det_updateCol_div (j : ι) (z : Ω) :
    cardinalLagrange H x j z =
      ((collocationMatrix H x).updateCol j (fun i ↦ RKHS.kernel H (x i) z 1)).det /
        (collocationMatrix H x).det := by
  have hdet_pos : 0 < (collocationMatrix H x).det := hK.det_pos
  have hcramer := congrFun
    ((collocationMatrix H x).det_smul_inv_mulVec_eq_cramer
      (fun i ↦ RKHS.kernel H (x i) z 1) (isUnit_iff_ne_zero.mpr hdet_pos.ne')) j
  rw [Pi.smul_apply, smul_eq_mul, Matrix.cramer_apply, ← cardinalLagrange_apply_eq] at hcramer
  exact (eq_div_iff hdet_pos.ne').mpr (by rw [mul_comm, hcramer])

/-- Schur-complement factorization of the updated collocation determinant: for any $j \in \iota$
and $z \in \Omega$, $\det(K_{X[j \leftarrow z]}) = \det(K_{X_{-j}})\,P_{X_{-j}}(z)^2$, without
requiring positivity of the updated matrix. -/
theorem det_collocationMatrix_update_eq_det_submatrix_mul_powerFunction_sq (j : ι) (z : Ω) :
    (collocationMatrix H (Function.update x j z)).det =
      (collocationMatrix H (fun a : {a // a ≠ j} ↦ x a.val)).det *
        (powerFunction H (fun a : {a // a ≠ j} ↦ x a.val) z) ^ 2 := by
  let x' : {a // a ≠ j} → Ω := fun a ↦ x a.val
  have hK' : (collocationMatrix H x').PosDef := posDef_collocationMatrix_sub H hK j
  let : Invertible (collocationMatrix H x') := hK'.isUnit.invertible
  let e : {a // a = j} ⊕ {a // a ≠ j} ≃ ι := Equiv.sumCompl (· = j)
  let A : Matrix {a // a = j} {b // b = j} ℝ := fun _ _ ↦ RKHS.kernel H z z 1
  let B : Matrix {a // a = j} {b // b ≠ j} ℝ := fun _ b ↦ RKHS.kernel H z (x' b) 1
  let C : Matrix {a // a ≠ j} {b // b = j} ℝ := fun a _ ↦ RKHS.kernel H (x' a) z 1
  have hblk : (collocationMatrix H (Function.update x j z)).submatrix e e =
      Matrix.fromBlocks A B C (collocationMatrix H x') := by
    ext p q
    rcases p with ⟨a, ha⟩ | ⟨a, ha⟩ <;> rcases q with ⟨b, hb⟩ | ⟨b, hb⟩
    · simp only [Matrix.submatrix_apply, e, Equiv.sumCompl_apply_inl, collocationMatrix_apply,
        Matrix.fromBlocks_apply₁₁]
      rw [show Function.update x j z a = z by simp [ha],
        show Function.update x j z b = z by simp [hb]]
    · simp only [Matrix.submatrix_apply, e, Equiv.sumCompl_apply_inl, Equiv.sumCompl_apply_inr,
        collocationMatrix_apply, Matrix.fromBlocks_apply₁₂]
      rw [show Function.update x j z a = z by simp [ha], Function.update_of_ne hb]
    · simp only [Matrix.submatrix_apply, e, Equiv.sumCompl_apply_inr, Equiv.sumCompl_apply_inl,
        collocationMatrix_apply, Matrix.fromBlocks_apply₂₁]
      rw [Function.update_of_ne ha, show Function.update x j z b = z by simp [hb]]
    · simp only [Matrix.submatrix_apply, e, Equiv.sumCompl_apply_inr, collocationMatrix_apply,
        Matrix.fromBlocks_apply₂₂]
      rw [Function.update_of_ne ha, Function.update_of_ne hb]
  rw [← Matrix.det_submatrix_equiv_self e, hblk, Matrix.det_fromBlocks₂₂,
    Matrix.det_unique (_ : Matrix {a // a = j} {b // b = j} ℝ),
    show (default : {a // a = j}) = ⟨j, rfl⟩ from Subsingleton.elim _ _]
  congr 1
  rw [powerFunction_eq_norm_sub_kernelInterpolant hK' z]
  have hnorm_z : RKHS.kernel H z z 1 = ‖RKHS.kerFun H z 1‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← RKHS.kernel_inner]
    exact (one_mul _).symm
  have hnorm_sq := norm_sub_kernelInterpolant_sq hK' (RKHS.kerFun H z 1)
  simp only [RKHS.kerFun_apply] at hnorm_sq
  rw [hnorm_sq, ← hnorm_z, Matrix.sub_apply, invOf_eq_nonsing_inv]
  dsimp only [A]
  congr 1
  rw [Matrix.mul_apply, dotProduct]
  simp_rw [Matrix.mul_apply, Matrix.mulVec, dotProduct, B, C, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  rw [kernel_one_symm H z (x' a)]
  ring

/-- Reciprocal diagonal inverse identity: $((K_X^{-1})_{j, j})^{-1} = P_{X_{-j}}(x_j)^2$. -/
theorem inv_collocationMatrix_diag_inv_eq_powerFunction_sq (j : ι) :
    ((collocationMatrix H x)⁻¹ j j)⁻¹ =
      (powerFunction H (fun a : {a // a ≠ j} ↦ x a.val) (x j)) ^ 2 := by
  let x' : {a // a ≠ j} → Ω := fun a ↦ x a.val
  have hK' : (collocationMatrix H x').PosDef := posDef_collocationMatrix_sub H hK j
  rw [Matrix.PosDef.inv_inv_apply_self_eq_sub hK j,
    powerFunction_eq_norm_sub_kernelInterpolant hK' (x j)]
  have hsq := norm_sub_kernelInterpolant_sq hK' (RKHS.kerFun H (x j) 1)
  simp only [RKHS.kerFun_apply] at hsq
  rw [hsq]
  have hnorm : ‖RKHS.kerFun H (x j) 1‖ ^ 2 = collocationMatrix H x j j := by
    rw [← real_inner_self_eq_norm_sq, ← RKHS.kernel_inner, collocationMatrix_apply]
    exact one_mul _
  have hsub : (collocationMatrix H x).submatrix (Subtype.val : {a // a ≠ j} → ι) Subtype.val =
      collocationMatrix H x' := by
    ext a b
    simp [collocationMatrix_apply, x']
  have hcol : (fun b : {a // a ≠ j} ↦ collocationMatrix H x b.val j) =
      fun b : {a // a ≠ j} ↦ RKHS.kernel H (x' b) (x j) 1 := by
    ext b
    simp [collocationMatrix_apply, x']
  have hrow : (fun a : {a // a ≠ j} ↦ collocationMatrix H x j a.val) =
      fun a : {a // a ≠ j} ↦ RKHS.kernel H (x' a) (x j) 1 := by
    ext a
    simp [x', kernel_one_symm H (x j) (x a.val)]
  rw [hnorm, hsub, hcol, hrow]

/-- **RKHS Fekete inequality**: for `(collocationMatrix H x).PosDef`, any $j \in \iota$, and any
$z \in \Omega$, $|\ell_j(z)|^2 \le \det(K_{X[j \leftarrow z]}) / \det(K_X)$ (without requiring
positivity of $K_{X[j \leftarrow z]}$). -/
theorem sq_cardinalLagrange_le_det_update_div (j : ι) (z : Ω) :
    |cardinalLagrange H x j z| ^ 2 ≤
      (collocationMatrix H (Function.update x j z)).det / (collocationMatrix H x).det := by
  let x' : {a // a ≠ j} → Ω := fun a ↦ x a.val
  have hK' : (collocationMatrix H x').PosDef := posDef_collocationMatrix_sub H hK j
  let s' : H := kernelInterpolant H x' (fun a ↦ RKHS.kernel H (x' a) z 1)
  have hs'_mem : s' ∈ nodalSubspace H x' := kernelInterpolant_mem_nodalSubspace H x' _
  have horth : ⟪cardinalLagrange H x j, s'⟫_ℝ = 0 := by
    rw [real_inner_comm]
    refine Submodule.span_induction (p := fun v _ ↦ ⟪v, cardinalLagrange H x j⟫_ℝ = 0)
      (fun u hu ↦ ?_) (by simp) (fun u v _ _ hu hv ↦ by rw [inner_add_left, hu, hv, add_zero])
      (fun c u _ hu ↦ by rw [real_inner_smul_left, hu, mul_zero])
      (by rwa [nodalSubspace_def] at hs'_mem)
    obtain ⟨a, rfl⟩ := hu
    rw [RKHS.kerFun_inner]
    simp [x', cardinalLagrange_apply_node hK j a.val, a.property]
  have hinner_eq : ⟪cardinalLagrange H x j, RKHS.kerFun H z 1 - s'⟫_ℝ =
      cardinalLagrange H x j z := by
    rw [inner_sub_right, horth, sub_zero, RKHS.inner_kerFun]
    simp
  have hcs : |cardinalLagrange H x j z| ^ 2 ≤
      ‖cardinalLagrange H x j‖ ^ 2 * ‖RKHS.kerFun H z 1 - s'‖ ^ 2 := by
    rw [← hinner_eq, ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _)
      (abs_real_inner_le_norm (cardinalLagrange H x j) (RKHS.kerFun H z 1 - s')) 2
  have hnorm_u_sq : ‖cardinalLagrange H x j‖ ^ 2 = (collocationMatrix H x)⁻¹ j j := by
    rw [cardinalLagrange_def, norm_kernelInterpolant_sq hK (Pi.single j 1),
      single_one_dotProduct, Matrix.mulVec_single_one]
    rfl
  have hnorm_r_sq : ‖RKHS.kerFun H z 1 - s'‖ ^ 2 = (powerFunction H x' z) ^ 2 := by
    rw [powerFunction_eq_norm_sub_kernelInterpolant hK' z]
  have hinv_diag : (collocationMatrix H x)⁻¹ j j =
      (collocationMatrix H x').det / (collocationMatrix H x).det := by
    have hdet_x := det_collocationMatrix_update_eq_det_submatrix_mul_powerFunction_sq hK j (x j)
    rw [Function.update_eq_self] at hdet_x
    have hinv_inv := inv_collocationMatrix_diag_inv_eq_powerFunction_sq hK j
    have hdet'_pos : 0 < (collocationMatrix H x').det := hK'.det_pos
    calc (collocationMatrix H x)⁻¹ j j
        = (((collocationMatrix H x)⁻¹ j j)⁻¹)⁻¹ := (inv_inv _).symm
      _ = ((powerFunction H x' (x j)) ^ 2)⁻¹ := by rw [hinv_inv]
      _ = (collocationMatrix H x').det /
            ((collocationMatrix H x').det * (powerFunction H x' (x j)) ^ 2) := by
          field_simp [hdet'_pos.ne']
      _ = (collocationMatrix H x').det / (collocationMatrix H x).det := by rw [← hdet_x]
  have hdet_upd := det_collocationMatrix_update_eq_det_submatrix_mul_powerFunction_sq hK j z
  refine hcs.trans_eq ?_
  rw [hnorm_u_sq, hnorm_r_sq, hinv_diag, div_mul_eq_mul_div, ← hdet_upd]

/-- **Fekete cardinal bound**: if $x : \iota \to \Omega$ maximizes $\det(K_X)$ over all single-node
substitutions $x[j \leftarrow z]$, then $|\ell_j(z)| \le 1$ for all $j \in \iota$ and
$z \in \Omega$. -/
theorem abs_cardinalLagrange_le_one_of_isMaxDet
    (hmax : ∀ j z, (collocationMatrix H (Function.update x j z)).det ≤ (collocationMatrix H x).det)
    (j : ι) (z : Ω) :
    |cardinalLagrange H x j z| ≤ 1 := by
  have hsq : |cardinalLagrange H x j z| ^ 2 ≤ 1 ^ 2 := by
    rw [one_pow]
    exact (sq_cardinalLagrange_le_det_update_div hK j z).trans
      (div_le_one_of_le₀ (hmax j z) hK.det_pos.le)
  exact (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp hsq

/-- **Fekete Lebesgue-function bound**: if $x : \iota \to \Omega$ maximizes $\det(K_X)$ over all
single-node substitutions, then $\sum_{j \in \iota} |\ell_j(z)| \le |\iota|$ for all
$z \in \Omega$. -/
theorem sum_abs_cardinalLagrange_le_card_of_isMaxDet
    (hmax : ∀ j z, (collocationMatrix H (Function.update x j z)).det ≤ (collocationMatrix H x).det)
    (z : Ω) :
    ∑ j, |cardinalLagrange H x j z| ≤ (Fintype.card ι : ℝ) := by
  calc ∑ j, |cardinalLagrange H x j z|
      ≤ ∑ _j : ι, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦
          abs_cardinalLagrange_le_one_of_isMaxDet hK hmax j z
    _ = (Fintype.card ι : ℝ) := by simp

end PosDefCardinal

end CardinalLagrange

/-! ### 3. Rippa's Leave-One-Out Cross-Validation (LOOCV) Identity -/

section RippaLOOCV

variable {Ω ι : Type*} [Fintype ι] [DecidableEq ι] (H : Type*) [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H Ω ℝ]

/-- The $i$-th leave-one-out cross-validation (LOOCV) residual
$e_i = y_i - s_{X_{-i}, y_{-i}}(x_i)$, measuring the prediction error at $x_i$ when node $i$ is
omitted from the interpolant. -/
noncomputable def loocvResidual (x : ι → Ω) (y : ι → ℝ) (i : ι) : ℝ :=
  y i - kernelInterpolant H (fun a : {a // a ≠ i} ↦ x a.val) (fun a ↦ y a.val) (x i)

/-- Definitional unfolding of `RKHS.loocvResidual`. -/
theorem loocvResidual_def (x : ι → Ω) (y : ι → ℝ) (i : ι) :
    loocvResidual H x y i =
      y i - kernelInterpolant H (fun a : {a // a ≠ i} ↦ x a.val) (fun a ↦ y a.val) (x i) := by
  rfl

/-- The vector of all leave-one-out cross-validation residuals $E_{X, y} = (e_i)_{i \in \iota}$. -/
noncomputable def loocvErrorVec (x : ι → Ω) (y : ι → ℝ) : ι → ℝ :=
  fun i ↦ loocvResidual H x y i

/-- Definitional unfolding of `RKHS.loocvErrorVec`. -/
theorem loocvErrorVec_def (x : ι → Ω) (y : ι → ℝ) :
    loocvErrorVec H x y = fun i ↦ loocvResidual H x y i := by rfl

@[simp, grind =]
theorem loocvErrorVec_apply (x : ι → Ω) (y : ι → ℝ) (i : ι) :
    loocvErrorVec H x y i = loocvResidual H x y i := by rfl

section PosDefRippa

variable {H} {x : ι → Ω} (hK : (collocationMatrix H x).PosDef)
include hK

/-- When `(collocationMatrix H x).PosDef`, every diagonal entry $(K_X^{-1})_{i, i}$ is strictly
positive. -/
theorem inv_collocationMatrix_diag_pos (i : ι) : 0 < (collocationMatrix H x)⁻¹ i i :=
  hK.inv.diag_pos

/-- **Rippa's LOOCV identity (division form)**:
$e_i = c_i / (K_X^{-1})_{i, i}$ where $c = \mathrm{interpCoeffs}\;H\;x\;y = K_X^{-1} y$. -/
theorem loocvResidual_eq_interpCoeffs_div_inv_diag (y : ι → ℝ) (i : ι) :
    loocvResidual H x y i = interpCoeffs H x y i / (collocationMatrix H x)⁻¹ i i := by
  let x' : {a // a ≠ i} → Ω := fun a ↦ x a.val
  have hK' : (collocationMatrix H x').PosDef := posDef_collocationMatrix_sub H hK i
  let c : ι → ℝ := interpCoeffs H x y
  let d : ι → ℝ := interpCoeffs H x (Pi.single i 1)
  have hdi_eq : d i = (collocationMatrix H x)⁻¹ i i := by
    simp [d, interpCoeffs_def]
  have hdi_pos : 0 < d i := hdi_eq ▸ inv_collocationMatrix_diag_pos hK i
  let α : ℝ := c i / d i
  let w : {a // a ≠ i} → ℝ := fun a ↦ c a.val - α * d a.val
  have hkill : c i - α * d i = 0 := by
    dsimp only [α]
    rw [div_mul_cancel₀ _ hdi_pos.ne', sub_self]
  have hdiff_H :
      ∑ a : {a // a ≠ i}, w a • RKHS.kerFun H (x' a) 1 =
        kernelInterpolant H x y - α • cardinalLagrange H x i := by
    have hsplit : ∑ j : ι, (c j - α * d j) • RKHS.kerFun H (x j) 1 =
        ∑ a : {a // a ≠ i}, w a • RKHS.kerFun H (x' a) 1 := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), hkill, zero_smul, zero_add]
      refine Finset.sum_bij (fun a _ ↦ a.val)
        (fun a _ ↦ Finset.mem_erase.mpr ⟨a.property, Finset.mem_univ _⟩)
        (fun a b _ _ hab ↦ Subtype.ext hab)
        (fun j hj ↦ ⟨⟨j, (Finset.mem_erase.mp hj).1⟩, Finset.mem_univ _, rfl⟩)
        (fun a _ ↦ rfl) |>.symm
    rw [← hsplit, cardinalLagrange_def, kernelInterpolant_def, kernelInterpolant_def,
      Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [sub_smul, smul_smul]
  have hw_eq : w = interpCoeffs H x' (fun a ↦ y a.val) := by
    refine (collocationMatrix_mulVec_eq_iff hK' w (fun a ↦ y a.val)).mp ?_
    ext b
    have hev := congrArg (fun f : H ↦ f (x' b)) hdiff_H
    have hlhs : (∑ a : {a // a ≠ i}, w a • RKHS.kerFun H (x' a) 1) (x' b) =
        (collocationMatrix H x' *ᵥ w) b := by
      rw [← RKHS.eval_apply (x' b), map_sum]
      simp only [map_smul, RKHS.eval_apply, RKHS.kerFun_apply, smul_eq_mul, Matrix.mulVec,
        dotProduct, collocationMatrix_apply, kernel_one_symm H (x' b) (x' _), mul_comm]
    have hrhs : (kernelInterpolant H x y - α • cardinalLagrange H x i) (x' b) = y b.val := by
      simp only [RKHS.coe_sub, RKHS.coe_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, x']
      rw [kernelInterpolant_apply_node hK, cardinalLagrange_apply_node hK i b.val]
      simp [b.property]
    rw [hlhs, hrhs] at hev
    exact hev
  have hinterp_eq : kernelInterpolant H x' (fun a ↦ y a.val) =
      kernelInterpolant H x y - α • cardinalLagrange H x i := by
    rw [kernelInterpolant_def, ← hw_eq, hdiff_H]
  have hxi := congrArg (fun f : H ↦ f (x i)) hinterp_eq
  simp only [RKHS.coe_sub, RKHS.coe_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hxi
  rw [kernelInterpolant_apply_node hK, cardinalLagrange_apply_node hK i i] at hxi
  simp only [↓reduceIte, mul_one] at hxi
  rw [loocvResidual_def, hxi, sub_sub_cancel]
  simp only [α, c, hdi_eq]

/-- **Rippa's LOOCV identity (product form)**: $e_i (K_X^{-1})_{i, i} = c_i$. -/
theorem loocvResidual_mul_inv_diag_eq_interpCoeffs (y : ι → ℝ) (i : ι) :
    loocvResidual H x y i * (collocationMatrix H x)⁻¹ i i = interpCoeffs H x y i := by
  rw [loocvResidual_eq_interpCoeffs_div_inv_diag hK y i,
    div_mul_cancel₀ _ (inv_collocationMatrix_diag_pos hK i).ne']

/-- **Rippa's LOOCV identity (power-function form)**: $e_i = c_i\,P_{X_{-i}}(x_i)^2$. -/
theorem loocvResidual_eq_interpCoeffs_mul_powerFunction_sq (y : ι → ℝ) (i : ι) :
    loocvResidual H x y i =
      interpCoeffs H x y i * powerFunction H (fun a : {a // a ≠ i} ↦ x a.val) (x i) ^ 2 := by
  rw [loocvResidual_eq_interpCoeffs_div_inv_diag hK y i, div_eq_mul_inv,
    inv_collocationMatrix_diag_inv_eq_powerFunction_sq hK i]

/-- Pointwise vector characterization of `RKHS.loocvErrorVec` via Rippa's identity. -/
theorem loocvErrorVec_eq_div (y : ι → ℝ) :
    loocvErrorVec H x y = fun i ↦ interpCoeffs H x y i / (collocationMatrix H x)⁻¹ i i :=
  funext fun i ↦ loocvResidual_eq_interpCoeffs_div_inv_diag hK y i

/-- $\ell^\infty$ norm equality for Rippa's LOOCV error vector. -/
theorem norm_loocvErrorVec_eq (y : ι → ℝ) :
    ‖loocvErrorVec H x y‖ = ‖fun i ↦ interpCoeffs H x y i / (collocationMatrix H x)⁻¹ i i‖ := by
  rw [loocvErrorVec_eq_div hK y]

/-- $\ell^2$ Euclidean norm equality for Rippa's LOOCV error vector. -/
theorem norm_toLp_loocvErrorVec_eq (y : ι → ℝ) :
    ‖WithLp.toLp 2 (loocvErrorVec H x y)‖ =
      Real.sqrt (∑ i, (interpCoeffs H x y i / (collocationMatrix H x)⁻¹ i i) ^ 2) := by
  rw [loocvErrorVec_eq_div hK y, PiLp.norm_eq_of_L2]
  simp_rw [Real.norm_eq_abs, sq_abs]

end PosDefRippa

end RippaLOOCV

/-! ### 4. Non-Vacuity and Separation Witnesses on $\mathbb{R}$ -/

section Witnesses

private lemma gaussian_finTwo_collocation_det :
    let hk : Matrix.PosSemidef (RadialBasis.gaussianKernel (E := ℝ) 1) :=
      (RadialBasis.isStrictlyPosDefKernel_gaussianKernel (V := ℝ) one_pos).posSemidef
    let _ : RKHS ℝ hk.KolmogorovSpace ℝ ℝ := hk.rkhs
    let x : Fin 2 → ℝ := ![0, 1]
    (collocationMatrix hk.KolmogorovSpace x).PosDef ∧
      (collocationMatrix hk.KolmogorovSpace x).det = 1 - Real.exp (-2) ∧
      (collocationMatrix hk.KolmogorovSpace x)⁻¹ 0 0 = (1 - Real.exp (-2))⁻¹ ∧
      (collocationMatrix hk.KolmogorovSpace x)⁻¹ 1 1 = (1 - Real.exp (-2))⁻¹ ∧
      (collocationMatrix hk.KolmogorovSpace x)⁻¹ 0 1 = -Real.exp (-1) * (1 - Real.exp (-2))⁻¹ ∧
      (collocationMatrix hk.KolmogorovSpace x)⁻¹ 1 0 = -Real.exp (-1) * (1 - Real.exp (-2))⁻¹ := by
  intro hk _ x
  have hx_inj : Function.Injective x := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [x]
  have hK : (collocationMatrix hk.KolmogorovSpace x).PosDef :=
    posDef_collocationMatrix_of_isStrictlyPosDefKernel hk.KolmogorovSpace
      (by
        convert RadialBasis.isStrictlyPosDefKernel_gaussianKernel (V := ℝ) one_pos using 1
        ext a b
        exact hk.rkhs_kernel_one a b)
      hx_inj
  have hA : ∀ i j : Fin 2, collocationMatrix hk.KolmogorovSpace x i j =
      if i = j then 1 else Real.exp (-1) := fun i j ↦ by
    fin_cases i <;> fin_cases j <;>
      simp [collocationMatrix_apply, RadialBasis.gaussianKernel_def, x]
  have hdet : (collocationMatrix hk.KolmogorovSpace x).det = 1 - Real.exp (-2) := by
    rw [Matrix.det_fin_two, hA 0 0, hA 1 1, hA 0 1, hA 1 0]
    simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq, one_mul, ← Real.exp_add]
    norm_num
  let B : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of ![![(1 - Real.exp (-2))⁻¹, -Real.exp (-1) * (1 - Real.exp (-2))⁻¹],
      ![-Real.exp (-1) * (1 - Real.exp (-2))⁻¹, (1 - Real.exp (-2))⁻¹]]
  have hdenom_ne : 1 - Real.exp (-2) ≠ 0 := hdet ▸ hK.det_pos.ne'
  have hexp2 : Real.exp (-1) * Real.exp (-1) = Real.exp (-2) := by
    rw [← Real.exp_add]
    norm_num
  have hmul : collocationMatrix hk.KolmogorovSpace x * B = 1 := by
    refine Matrix.ext fun i j ↦ ?_
    revert i j
    rw [Fin.forall_fin_two]
    refine ⟨?_, ?_⟩ <;> rw [Fin.forall_fin_two] <;> refine ⟨?_, ?_⟩ <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, hA, B, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, ↓reduceIte, Fin.reduceEq]
    · calc 1 * (1 - Real.exp (-2))⁻¹ +
            Real.exp (-1) * (-Real.exp (-1) * (1 - Real.exp (-2))⁻¹)
          = (1 - Real.exp (-1) * Real.exp (-1)) * (1 - Real.exp (-2))⁻¹ := by ring
        _ = (1 - Real.exp (-2)) * (1 - Real.exp (-2))⁻¹ := by rw [hexp2]
        _ = 1 := mul_inv_cancel₀ hdenom_ne
    · ring
    · ring
    · calc Real.exp (-1) * (-Real.exp (-1) * (1 - Real.exp (-2))⁻¹) +
            1 * (1 - Real.exp (-2))⁻¹
          = (1 - Real.exp (-1) * Real.exp (-1)) * (1 - Real.exp (-2))⁻¹ := by ring
        _ = (1 - Real.exp (-2)) * (1 - Real.exp (-2))⁻¹ := by rw [hexp2]
        _ = 1 := mul_inv_cancel₀ hdenom_ne
  have hinv_eq : (collocationMatrix hk.KolmogorovSpace x)⁻¹ = B := Matrix.inv_eq_right_inv hmul
  refine ⟨hK, hdet, ?_, ?_, ?_, ?_⟩ <;> simp [hinv_eq, B]

/-- **Exact 2-node Rippa LOOCV witness on $\mathbb{R}$**: for the Gaussian kernel $G_1$ at nodes
`x = ![0, 1]` and data `y = ![1, 2]`, computes exact closed forms for both LOOCV residuals, the
diagonal entries of $K_X^{-1}$, and both interpolation coefficients, verifying Rippa's identity. -/
theorem loocvResidual_gaussian_finTwo_witness :
    let hk : Matrix.PosSemidef (RadialBasis.gaussianKernel (E := ℝ) 1) :=
      (RadialBasis.isStrictlyPosDefKernel_gaussianKernel (V := ℝ) one_pos).posSemidef
    let _ : RKHS ℝ hk.KolmogorovSpace ℝ ℝ := hk.rkhs
    let x : Fin 2 → ℝ := ![0, 1]
    let y : Fin 2 → ℝ := ![1, 2]
    loocvResidual hk.KolmogorovSpace x y 0 = 1 - 2 * Real.exp (-1) ∧
      loocvResidual hk.KolmogorovSpace x y 1 = 2 - Real.exp (-1) ∧
      (collocationMatrix hk.KolmogorovSpace x)⁻¹ 0 0 = (1 - Real.exp (-2))⁻¹ ∧
      (collocationMatrix hk.KolmogorovSpace x)⁻¹ 1 1 = (1 - Real.exp (-2))⁻¹ ∧
      interpCoeffs hk.KolmogorovSpace x y 0 = (1 - 2 * Real.exp (-1)) / (1 - Real.exp (-2)) ∧
      interpCoeffs hk.KolmogorovSpace x y 1 = (2 - Real.exp (-1)) / (1 - Real.exp (-2)) ∧
      loocvResidual hk.KolmogorovSpace x y 0 * (collocationMatrix hk.KolmogorovSpace x)⁻¹ 0 0 =
        interpCoeffs hk.KolmogorovSpace x y 0 ∧
      loocvResidual hk.KolmogorovSpace x y 1 * (collocationMatrix hk.KolmogorovSpace x)⁻¹ 1 1 =
        interpCoeffs hk.KolmogorovSpace x y 1 := by
  intro hk _ x y
  obtain ⟨hK, -, hinv00, hinv11, hinv01, hinv10⟩ := gaussian_finTwo_collocation_det
  have hc0 : interpCoeffs hk.KolmogorovSpace x y 0 =
      (1 - 2 * Real.exp (-1)) / (1 - Real.exp (-2)) := by
    rw [interpCoeffs_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hinv00, hinv01]
    simp only [y, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hc1 : interpCoeffs hk.KolmogorovSpace x y 1 =
      (2 - Real.exp (-1)) / (1 - Real.exp (-2)) := by
    rw [interpCoeffs_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hinv10, hinv11]
    simp only [y, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hr0 := loocvResidual_eq_interpCoeffs_div_inv_diag hK y 0
  have hr1 := loocvResidual_eq_interpCoeffs_div_inv_diag hK y 1
  have hdenom_ne : 1 - Real.exp (-2) ≠ 0 := by
    linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-2 : ℝ) < 0)]
  rw [hc0, hinv00, div_inv_eq_mul, div_mul_cancel₀ _ hdenom_ne] at hr0
  rw [hc1, hinv11, div_inv_eq_mul, div_mul_cancel₀ _ hdenom_ne] at hr1
  exact ⟨hr0, hr1, hinv00, hinv11, hc0, hc1,
    loocvResidual_mul_inv_diag_eq_interpCoeffs hK y 0,
    loocvResidual_mul_inv_diag_eq_interpCoeffs hK y 1⟩

/-- **Cardinal Lagrange vs symmetric node-substitution separation witness**: for the Gaussian kernel
$G_1$ on $\mathbb{R}$ with `x = ![0, 1]` at `z = 2`, $\ell_0(2) = -e^{-2}$ whereas the symmetric
node-substitution determinant ratio equals $1$, strictly separating $|\ell_0(2)|^2 = e^{-4} < 1$
and separating the negative Cramer column-replacement determinant from the positive symmetric
node-substitution determinant. -/
theorem cardinalLagrange_vs_update_gaussian_finTwo_witness :
    let hk : Matrix.PosSemidef (RadialBasis.gaussianKernel (E := ℝ) 1) :=
      (RadialBasis.isStrictlyPosDefKernel_gaussianKernel (V := ℝ) one_pos).posSemidef
    let _ : RKHS ℝ hk.KolmogorovSpace ℝ ℝ := hk.rkhs
    let x : Fin 2 → ℝ := ![0, 1]
    cardinalLagrange hk.KolmogorovSpace x 0 2 = -Real.exp (-2) ∧
      (collocationMatrix hk.KolmogorovSpace (Function.update x 0 2)).det /
        (collocationMatrix hk.KolmogorovSpace x).det = 1 ∧
      |cardinalLagrange hk.KolmogorovSpace x 0 2| ^ 2 <
        (collocationMatrix hk.KolmogorovSpace (Function.update x 0 2)).det /
          (collocationMatrix hk.KolmogorovSpace x).det ∧
      ((collocationMatrix hk.KolmogorovSpace x).updateCol 0
          (fun i ↦ RKHS.kernel hk.KolmogorovSpace (x i) 2 1)).det < 0 ∧
      0 < (collocationMatrix hk.KolmogorovSpace (Function.update x 0 2)).det := by
  intro hk _ x
  obtain ⟨hK, hdet_x, hinv00, -, hinv01, -⟩ := gaussian_finTwo_collocation_det
  have hdenom_pos : 0 < 1 - Real.exp (-2) := by
    linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-2 : ℝ) < 0)]
  have hlag0 : cardinalLagrange hk.KolmogorovSpace x 0 2 = -Real.exp (-2) := by
    rw [cardinalLagrange_apply_eq, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hinv00, hinv01]
    have hk0 : RKHS.kernel hk.KolmogorovSpace (x 0) 2 1 = Real.exp (-4) := by
      simp [RadialBasis.gaussianKernel_def, x]
      norm_num
    have hk1 : RKHS.kernel hk.KolmogorovSpace (x 1) 2 1 = Real.exp (-1) := by
      simp [RadialBasis.gaussianKernel_def, x]
      norm_num
    rw [hk0, hk1]
    have hexp4 : Real.exp (-4) = Real.exp (-2) * Real.exp (-2) := by
      rw [← Real.exp_add]; norm_num
    have hexp2 : Real.exp (-1) * Real.exp (-1) = Real.exp (-2) := by
      rw [← Real.exp_add]; norm_num
    calc (1 - Real.exp (-2))⁻¹ * Real.exp (-4) +
          -Real.exp (-1) * (1 - Real.exp (-2))⁻¹ * Real.exp (-1)
        = (Real.exp (-4) - Real.exp (-1) * Real.exp (-1)) * (1 - Real.exp (-2))⁻¹ := by ring
      _ = (-Real.exp (-2) * (1 - Real.exp (-2))) * (1 - Real.exp (-2))⁻¹ := by
          rw [hexp4, hexp2]; ring
      _ = -Real.exp (-2) := by field_simp [hdenom_pos.ne']
  have hupd : ∀ i j : Fin 2,
      collocationMatrix hk.KolmogorovSpace (Function.update x 0 2) i j =
        if i = j then 1 else Real.exp (-1) := fun i j ↦ by
    fin_cases i <;> fin_cases j
    · simp
    · simp [RadialBasis.gaussianKernel_def, x]; norm_num
    · simp [RadialBasis.gaussianKernel_def, x]; norm_num
    · simp
  have hdet_upd : (collocationMatrix hk.KolmogorovSpace (Function.update x 0 2)).det =
      1 - Real.exp (-2) := by
    rw [Matrix.det_fin_two, hupd 0 0, hupd 1 1, hupd 0 1, hupd 1 0]
    simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq, one_mul, ← Real.exp_add]
    norm_num
  have hratio : (collocationMatrix hk.KolmogorovSpace (Function.update x 0 2)).det /
      (collocationMatrix hk.KolmogorovSpace x).det = 1 := by
    rw [hdet_upd, hdet_x, div_self hdenom_pos.ne']
  have hstrict : |cardinalLagrange hk.KolmogorovSpace x 0 2| ^ 2 <
      (collocationMatrix hk.KolmogorovSpace (Function.update x 0 2)).det /
        (collocationMatrix hk.KolmogorovSpace x).det := by
    rw [hlag0, hratio, abs_neg, abs_of_pos (Real.exp_pos _), ← Real.exp_natCast_mul]
    simp
  have hcramer_neg : ((collocationMatrix hk.KolmogorovSpace x).updateCol 0
      (fun i ↦ RKHS.kernel hk.KolmogorovSpace (x i) 2 1)).det < 0 := by
    have hcr := cardinalLagrange_apply_eq_det_updateCol_div hK 0 2
    rw [hlag0, hdet_x] at hcr
    have heq := (eq_div_iff hdenom_pos.ne').mp hcr
    nlinarith [Real.exp_pos (-2)]
  exact ⟨hlag0, hratio, hstrict, hcramer_neg, hdet_upd ▸ hdenom_pos⟩

end Witnesses

end RKHS
