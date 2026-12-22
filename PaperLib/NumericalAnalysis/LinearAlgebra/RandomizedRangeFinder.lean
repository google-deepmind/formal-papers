module

public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import PaperLib.NumericalAnalysis.LinearAlgebra.LowRankPreconditioning
public import PaperLib.Probability.RandomMatrix.GaussianComparison
public import TauCeti.Analysis.Matrix.Frobenius

import PaperLib.Analysis.Matrix.CompactSVD
import PaperLib.LinearAlgebra.Matrix.PseudoinverseComplement
import PaperLib.NumericalAnalysis.LinearAlgebra.GaussianHutchinson
import PaperLib.Probability.Concentration.GaussianQuadraticForm
import PaperLib.Probability.Concentration.SubGamma
import PaperLib.Probability.LogSobolev.Gaussian
import PaperLib.Probability.RandomMatrix.GaussianSketchBounds
import PaperLib.Probability.RandomMatrix.WishartInverseTrace
import PaperLib.Probability.RandomMatrix.WishartSpectralTail
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.MeasurableSpace
import TauCeti.MeasureTheory.Measure.SymmetricMatrix.Inv
import TauCeti.Probability.Distributions.InverseGamma.Basic
import TauCeti.Probability.Distributions.Wishart.Inverse.Moments

/-!
# Gaussian Randomized Range Finder Frobenius and Weighted Inverse-Wishart Tail Bounds

Non-asymptotic Frobenius bounds for the Halko–Martinsson–Tropp Gaussian randomized range finder
(`(A * Ω).complRangeProjector * A` for `Ω ~ stdGaussianMatrix n (k + p)`), weighted
inverse-Wishart trace tail bounds, and PSD trace-rate concentration:

1. **Weighted inverse-Wishart trace tail**: orthogonal diagonalization of `M⁻¹` and convex
   `(p / 2)`-th moment bounds yield a Borel measurable good event with complement probability
   `≤ t ^ (-p)`.
2. **Contraction, measurability, integrability, and Gaussian Frobenius tails**:
   `‖(A * Ω).complRangeProjector * A‖ ≤ ‖A‖`, Borel measurability, Bochner integrability, a.s.
   vanishing for `A.rank ≤ k`, SVD block reduction, Weierstrass MGF concentration (`t ^ (-p) + exp
   (-s ^ 2)`), and Gaussian Lipschitz split bounds (`2 t ^ (-p) + exp (-u ^ 2 / 2)`).
3. **PSD trace-rate specialization**: `∑ σ_i = A.trace`, `‖A - A_k‖_F ^ 2 ≤ A.trace ^ 2 / k`, and
   `P(‖(A * Ω).complRangeProjector * A‖_F > 11 * A.trace / √k) ≤ δ / 2`.

## Main declarations

- `Matrix.measureReal_weighted_wishart_trace_inv_gt_le`.
- `Matrix.frobenius_complRangeProjector_mul_le`,
  `Matrix.measurable_frobenius_complRangeProjector_mul`,
  `Matrix.integrable_frobenius_complRangeProjector_mul` / `_sq`,
  `Matrix.ae_frobenius_complRangeProjector_mul_eq_zero_of_rank_le`.
- `Matrix.measureReal_frobenius_complRangeProjector_mul_gt_le_hmt` / `_exp` / `_linear` /
  `_split` / `_le_ge_hmt_split`.
- `Matrix.PosSemidef.sum_singularValues_eq_trace`,
  `Matrix.PosSemidef.frobenius_norm_sub_truncatedSVD_sq_le_trace_sq_div`,
  `Matrix.PosSemidef.measureReal_frobenius_complRangeProjector_mul_gt_le_trace_div_sqrt` /
  `_le_ge_trace_div_sqrt`.

## References

* Jennifer Zvonek, Andrew Horning, Alex Townsend, *ContHutch++: Stochastic trace estimation for
  implicit integral operators*, arXiv:2311.07035 (2023) (source licensed under CC BY 4.0). -/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped BigOperators ENNReal Kronecker Matrix MatrixOrder NNReal RealInnerProductSpace

namespace Matrix

/-! ### 1. Weighted Inverse-Wishart Trace Tail Bound -/

section WeightedWishartTail

private abbrev SymMat (k : ℕ) := selfAdjoint.submodule ℝ (Matrix (Fin k) (Fin k) ℝ)

private lemma lintegral_diag_rpow_inverseWishartMeasure_le {k p : ℕ} (hp : 4 ≤ p) (i : Fin k) :
    ∫⁻ B : SymMat k, ENNReal.ofReal (((B : Matrix (Fin k) (Fin k) ℝ) i i) ^ ((p : ℝ) / 2))
        ∂inverseWishartMeasure ((k : ℝ) + p) 1 ≤
      ENNReal.ofReal ((3 / ((p : ℝ) + 1)) ^ ((p : ℝ) / 2)) := by
  have hpR : (4 : ℝ) ≤ p := by exact_mod_cast hp
  have hm : Measurable fun x : ℝ ↦ ENNReal.ofReal (x ^ ((p : ℝ) / 2)) :=
    (measurable_id.pow_const _).ennreal_ofReal
  have hmap_k :=
    map_coe_apply_inverseWishartMeasure_one (p := k) (n := (k : ℝ) + p) (by linarith) i
  have hmap_1 := map_coe_apply_inverseWishartMeasure_one
    (p := 1) (n := (1 : ℝ) + p) (by norm_num; linarith) (0 : Fin 1)
  rw [show ((k : ℝ) + p - k + 1) / 2 = ((p : ℝ) + 1) / 2 by ring] at hmap_k
  rw [show ((1 : ℝ) + p - (1 : ℕ) + 1) / 2 = ((p : ℝ) + 1) / 2 by push_cast; ring] at hmap_1
  calc ∫⁻ B : SymMat k,
        ENNReal.ofReal (((B : Matrix (Fin k) (Fin k) ℝ) i i) ^ ((p : ℝ) / 2))
        ∂inverseWishartMeasure ((k : ℝ) + p) 1
      = ∫⁻ x : ℝ, ENNReal.ofReal (x ^ ((p : ℝ) / 2))
          ∂inverseGammaMeasure (((p : ℝ) + 1) / 2) (1 / 2) := by
          rw [← hmap_k, lintegral_map hm (selfAdjoint.measurable_coe_apply i i)]
    _ = ∫⁻ W : SymMat 1,
          ENNReal.ofReal (((W : Matrix (Fin 1) (Fin 1) ℝ)⁻¹.trace) ^ ((p : ℝ) / 2))
          ∂nonsingularWishartMeasure ((1 : ℝ) + p) 1 := by
          rw [← hmap_1, lintegral_map hm (selfAdjoint.measurable_coe_apply 0 0),
            inverseWishartMeasure_def, inv_one, lintegral_map
              ((selfAdjoint.measurable_coe_apply 0 0).pow_const _).ennreal_ofReal
              measurable_symmetricInv]
          exact lintegral_congr fun W ↦ by simp [coe_symmetricInv, Matrix.trace]
    _ ≤ ENNReal.ofReal ((3 / ((p : ℝ) + 1)) ^ ((p : ℝ) / 2)) := by
          simpa only [Nat.cast_one, mul_one] using
            lintegral_trace_inv_rpow_nonsingularWishartMeasure_le (le_rfl : 1 ≤ 1) hp

private lemma lintegral_weighted_diag_rpow_nonsingularWishartMeasure_le {k p : ℕ}
    (hk : 1 ≤ k) (hp : 4 ≤ p) {d : Fin k → ℝ} (hd : ∀ i, 0 < d i) :
    ∫⁻ W : SymMat k, ENNReal.ofReal
          ((∑ i : Fin k, d i * ((W : Matrix (Fin k) (Fin k) ℝ)⁻¹ i i)) ^ ((p : ℝ) / 2))
        ∂nonsingularWishartMeasure ((k : ℝ) + p) 1 ≤
      ENNReal.ofReal ((3 * (∑ i : Fin k, d i) / ((p : ℝ) + 1)) ^ ((p : ℝ) / 2)) := by
  have hpR : (4 : ℝ) ≤ p := by exact_mod_cast hp
  set S : ℝ := ∑ i : Fin k, d i
  have hS_pos : 0 < S := lt_of_lt_of_le (hd ⟨0, hk⟩)
    (Finset.single_le_sum (fun i _ ↦ (hd i).le) (Finset.mem_univ _))
  have hmeas_sum : Measurable fun B : SymMat k ↦ ENNReal.ofReal
      ((∑ i : Fin k, d i * ((B : Matrix (Fin k) (Fin k) ℝ) i i)) ^ ((p : ℝ) / 2)) :=
    ((Finset.measurable_sum _ fun i _ ↦
      measurable_const.mul (selfAdjoint.measurable_coe_apply i i)).pow_const _).ennreal_ofReal
  rw [show ∫⁻ W : SymMat k, ENNReal.ofReal
        ((∑ i : Fin k, d i * ((W : Matrix (Fin k) (Fin k) ℝ)⁻¹ i i)) ^ ((p : ℝ) / 2))
        ∂nonsingularWishartMeasure ((k : ℝ) + p) 1 =
      ∫⁻ B : SymMat k, ENNReal.ofReal
        ((∑ i : Fin k, d i * ((B : Matrix (Fin k) (Fin k) ℝ) i i)) ^ ((p : ℝ) / 2))
        ∂inverseWishartMeasure ((k : ℝ) + p) 1 from by
    rw [inverseWishartMeasure_def, inv_one, lintegral_map hmeas_sum measurable_symmetricInv]
    exact lintegral_congr fun W ↦ by simp [coe_symmetricInv]]
  have hjensen : ∀ᵐ B : SymMat k ∂inverseWishartMeasure ((k : ℝ) + p) 1,
      ENNReal.ofReal
          ((∑ i : Fin k, d i * ((B : Matrix (Fin k) (Fin k) ℝ) i i)) ^ ((p : ℝ) / 2)) ≤
        ENNReal.ofReal (S ^ ((p : ℝ) / 2 - 1)) * ∑ i : Fin k, ENNReal.ofReal (d i) *
          ENNReal.ofReal (((B : Matrix (Fin k) (Fin k) ℝ) i i) ^ ((p : ℝ) / 2)) := by
    filter_upwards [ae_posDef_inverseWishartMeasure ((k : ℝ) + p)
      (1 : Matrix (Fin k) (Fin k) ℝ)] with B hB
    have hdiag (i : Fin k) : 0 ≤ (B : Matrix (Fin k) (Fin k) ℝ) i i := hB.posSemidef.diag_nonneg
    have hJ := (convexOn_rpow (by linarith : (1 : ℝ) ≤ (p : ℝ) / 2)).map_sum_le
      (t := Finset.univ) (w := fun i : Fin k ↦ d i / S)
      (p := fun i : Fin k ↦ (B : Matrix (Fin k) (Fin k) ℝ) i i)
      (fun i _ ↦ div_nonneg (hd i).le hS_pos.le)
      (by rw [← Finset.sum_div, div_self hS_pos.ne']) fun i _ ↦ hdiag i
    simp only [smul_eq_mul, div_mul_eq_mul_div, ← Finset.sum_div] at hJ
    rw [Real.div_rpow (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hd i).le (hdiag i)) hS_pos.le,
      div_le_iff₀ (Real.rpow_pos_of_pos hS_pos _)] at hJ
    have hineq : (∑ i : Fin k, d i * (B : Matrix (Fin k) (Fin k) ℝ) i i) ^ ((p : ℝ) / 2) ≤
        S ^ ((p : ℝ) / 2 - 1) *
          ∑ i : Fin k, d i * ((B : Matrix (Fin k) (Fin k) ℝ) i i) ^ ((p : ℝ) / 2) :=
      hJ.trans_eq (by
        rw [div_eq_mul_inv, mul_assoc, mul_comm S⁻¹, ← Real.rpow_neg_one S,
          ← Real.rpow_add hS_pos, ← sub_eq_add_neg, mul_comm])
    refine (ENNReal.ofReal_le_ofReal hineq).trans_eq ?_
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg hS_pos.le _), ENNReal.ofReal_sum_of_nonneg
      fun i _ ↦ mul_nonneg (hd i).le (Real.rpow_nonneg (hdiag i) _)]
    exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ ENNReal.ofReal_mul (hd i).le)
  calc ∫⁻ B : SymMat k, ENNReal.ofReal
        ((∑ i : Fin k, d i * ((B : Matrix (Fin k) (Fin k) ℝ) i i)) ^ ((p : ℝ) / 2))
        ∂inverseWishartMeasure ((k : ℝ) + p) 1
      ≤ ∫⁻ B : SymMat k, ENNReal.ofReal (S ^ ((p : ℝ) / 2 - 1)) * ∑ i : Fin k,
          ENNReal.ofReal (d i) *
            ENNReal.ofReal (((B : Matrix (Fin k) (Fin k) ℝ) i i) ^ ((p : ℝ) / 2))
        ∂inverseWishartMeasure ((k : ℝ) + p) 1 := lintegral_mono_ae hjensen
    _ = ENNReal.ofReal (S ^ ((p : ℝ) / 2 - 1)) * ∑ i : Fin k, ENNReal.ofReal (d i) *
          ∫⁻ B : SymMat k,
            ENNReal.ofReal (((B : Matrix (Fin k) (Fin k) ℝ) i i) ^ ((p : ℝ) / 2))
            ∂inverseWishartMeasure ((k : ℝ) + p) 1 := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_finsetSum _ fun i _ ↦
          (((selfAdjoint.measurable_coe_apply i i).pow_const _).ennreal_ofReal).const_mul _]
        exact congrArg _ (Finset.sum_congr rfl fun i _ ↦
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top)
    _ ≤ ENNReal.ofReal (S ^ ((p : ℝ) / 2 - 1)) * ∑ i : Fin k, ENNReal.ofReal (d i) *
          ENNReal.ofReal ((3 / ((p : ℝ) + 1)) ^ ((p : ℝ) / 2)) := by
        gcongr with i; exact lintegral_diag_rpow_inverseWishartMeasure_le hp i
    _ = ENNReal.ofReal ((3 * S / ((p : ℝ) + 1)) ^ ((p : ℝ) / 2)) := by
        rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ (hd i).le,
          show ∑ i : Fin k, d i = S from rfl, ← mul_assoc,
          ← ENNReal.ofReal_mul (Real.rpow_nonneg hS_pos.le _),
          ← ENNReal.ofReal_mul (by positivity), Real.rpow_sub hS_pos, Real.rpow_one,
          div_mul_cancel₀ _ hS_pos.ne', ← Real.mul_rpow hS_pos.le (by positivity)]
        congr 2; ring

private lemma measureReal_weighted_diag_inv_gt_le {k p : ℕ} (hk : 1 ≤ k) (hp : 4 ≤ p)
    {d : Fin k → ℝ} (hd : ∀ i, 0 < d i) {t : ℝ} (ht : 1 ≤ t) :
    (stdGaussianMatrix k (k + p)).real
      {Z : Matrix (Fin k) (Fin (k + p)) ℝ |
        t * Real.sqrt (3 * (∑ i : Fin k, d i) / ((p : ℝ) + 1)) <
          Real.sqrt (∑ i : Fin k, d i * ((Z * Zᵀ)⁻¹ i i))} ≤ t ^ (-(p : ℝ)) := by
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  have hS_pos : 0 < ∑ i : Fin k, d i := lt_of_lt_of_le (hd ⟨0, hk⟩)
    (Finset.single_le_sum (fun i _ ↦ (hd i).le) (Finset.mem_univ _))
  set c : ℝ := 3 * (∑ i : Fin k, d i) / ((p : ℝ) + 1)
  have hc_pos : 0 < c := div_pos (mul_pos (by norm_num) hS_pos) (by positivity)
  let μW := nonsingularWishartMeasure ((k : ℝ) + p) (1 : Matrix (Fin k) (Fin k) ℝ)
  have hmap := map_gramSym_stdGaussianMatrix_eq_nonsingularWishartMeasure (k := k) (n := k + p)
    (Nat.le_add_right k p)
  rw [show ((k + p : ℕ) : ℝ) = (k : ℝ) + p by push_cast; ring] at hmap
  have hm_dsum : Measurable (fun W : SymMat k ↦
      ∑ i : Fin k, d i * ((W : Matrix (Fin k) (Fin k) ℝ)⁻¹ i i)) := by
    simpa [Function.comp_def, coe_symmetricInv] using (Finset.measurable_sum _ fun i _ ↦
      measurable_const.mul (selfAdjoint.measurable_coe_apply i i)).comp measurable_symmetricInv
  let S_W : Set (SymMat k) := {W |
    t * Real.sqrt c < Real.sqrt (∑ i : Fin k, d i * ((W : Matrix (Fin k) (Fin k) ℝ)⁻¹ i i))}
  rw [show {Z : Matrix (Fin k) (Fin (k + p)) ℝ | t * Real.sqrt c <
      Real.sqrt (∑ i : Fin k, d i * ((Z * Zᵀ)⁻¹ i i))} = gramSym ⁻¹' S_W from by
    ext Z; simp [S_W, coe_gramSym], Measure.real,
    ← Measure.map_apply (measurable_gramSym k (k + p))
      (measurableSet_lt measurable_const hm_dsum.sqrt), hmap]
  set f : SymMat k → ℝ≥0∞ := fun W ↦ ENNReal.ofReal
    ((∑ i : Fin k, d i * ((W : Matrix (Fin k) (Fin k) ℝ)⁻¹ i i)) ^ ((p : ℝ) / 2))
  set ε : ℝ≥0∞ := ENNReal.ofReal ((t ^ 2 * c) ^ ((p : ℝ) / 2))
  have hsub : S_W ⊆ {W | ε ≤ f W} := fun W (hW : t * Real.sqrt c < _) ↦ by
    refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (by positivity) ?_ (by positivity))
    have hpos : 0 < ∑ i : Fin k, d i * ((W : Matrix (Fin k) (Fin k) ℝ)⁻¹ i i) := by
      by_contra hle; push Not at hle; rw [Real.sqrt_eq_zero_of_nonpos hle] at hW
      linarith [mul_pos ht0 (Real.sqrt_pos.mpr hc_pos)]
    have hsq := mul_self_lt_mul_self (by positivity) hW; rw [Real.mul_self_sqrt hpos.le] at hsq
    calc t ^ 2 * c = (t * Real.sqrt c) * (t * Real.sqrt c) := by
          rw [show (t * Real.sqrt c) * (t * Real.sqrt c) =
            t ^ 2 * (Real.sqrt c * Real.sqrt c) by ring, Real.mul_self_sqrt hc_pos.le]
      _ ≤ _ := hsq.le
  have hbound : μW S_W ≤ ENNReal.ofReal (t ^ (-(p : ℝ))) :=
    calc μW S_W ≤ μW {W | ε ≤ f W} := measure_mono hsub
      _ ≤ (∫⁻ W, f W ∂μW) / ε := meas_ge_le_lintegral_div
            (hm_dsum.pow_const _).ennreal_ofReal.aemeasurable
            (ENNReal.ofReal_pos.mpr (by positivity)).ne' ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (c ^ ((p : ℝ) / 2)) / ε := ENNReal.div_le_div_right
            (lintegral_weighted_diag_rpow_nonsingularWishartMeasure_le hk hp hd) ε
      _ = ENNReal.ofReal (t ^ (-(p : ℝ))) := by
            rw [← ENNReal.ofReal_div_of_pos (by positivity : 0 < (t ^ 2 * c) ^ ((p : ℝ) / 2))]
            congr 1; rw [Real.mul_rpow (sq_nonneg t) hc_pos.le,
              show (t ^ 2) ^ ((p : ℝ) / 2) = t ^ (p : ℝ) by
                rw [← Real.rpow_natCast t 2, ← Real.rpow_mul ht0.le]; congr 1; ring,
              mul_comm (t ^ (p : ℝ)), div_mul_eq_div_div,
              div_self (Real.rpow_pos_of_pos hc_pos _).ne', one_div, Real.rpow_neg ht0.le]
  exact ((ENNReal.toReal_le_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hbound)
    ENNReal.ofReal_ne_top).mpr hbound).trans_eq (ENNReal.toReal_ofReal (Real.rpow_nonneg ht0.le _))

/-- **Weighted inverse-Wishart trace tail bound**: for any `1 ≤ k`, `4 ≤ p`, `1 ≤ t`, and
positive-definite `M : Matrix (Fin k) (Fin k) ℝ`, the event `(Ω₁ * Ω₁ᵀ).PosDef` and
`√(M⁻¹ * (Ω₁ * Ω₁ᵀ)⁻¹).trace ≤ t * √(3 * M⁻¹.trace / (p + 1))` is measurable
with complement probability at most `t ^ (-p)` under `stdGaussianMatrix k (k + p)`. -/
theorem measureReal_weighted_wishart_trace_inv_gt_le {k p : ℕ} (hk : 1 ≤ k) (hp : 4 ≤ p)
    {M : Matrix (Fin k) (Fin k) ℝ} (hM : M.PosDef) {t : ℝ} (ht : 1 ≤ t) :
    MeasurableSet {Ω₁ : Matrix (Fin k) (Fin (k + p)) ℝ | (Ω₁ * Ω₁ᵀ).PosDef ∧
        Real.sqrt (M⁻¹ * (Ω₁ * Ω₁ᵀ)⁻¹).trace ≤
          t * Real.sqrt (3 * M⁻¹.trace / ((p : ℝ) + 1))} ∧
      (stdGaussianMatrix k (k + p)).real
        {Ω₁ : Matrix (Fin k) (Fin (k + p)) ℝ | (Ω₁ * Ω₁ᵀ).PosDef ∧
          Real.sqrt (M⁻¹ * (Ω₁ * Ω₁ᵀ)⁻¹).trace ≤
            t * Real.sqrt (3 * M⁻¹.trace / ((p : ℝ) + 1))}ᶜ ≤
        t ^ (-(p : ℝ)) := by
  set cF : ℝ := t * Real.sqrt (3 * M⁻¹.trace / ((p : ℝ) + 1))
  let E : Set (Matrix (Fin k) (Fin (k + p)) ℝ) := {Ω₁ |
    (Ω₁ * Ω₁ᵀ).PosDef ∧ Real.sqrt (M⁻¹ * (Ω₁ * Ω₁ᵀ)⁻¹).trace ≤ cF}
  have hms_wtr :
      Measurable fun W : SymMat k ↦ (M⁻¹ * (W : Matrix (Fin k) (Fin k) ℝ)⁻¹).trace := by
    have hlin :
        Measurable fun B : SymMat k ↦ (M⁻¹ * (B : Matrix (Fin k) (Fin k) ℝ)).trace := by
      simp_rw [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      exact Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦
        measurable_const.mul (selfAdjoint.measurable_coe_apply j i)
    simpa [Function.comp_def, coe_symmetricInv] using hlin.comp measurable_symmetricInv
  have hE_meas : MeasurableSet E := by
    rw [show E = gramSym ⁻¹' {W : SymMat k | (W : Matrix (Fin k) (Fin k) ℝ).PosDef ∧
        Real.sqrt (M⁻¹ * (W : Matrix (Fin k) (Fin k) ℝ)⁻¹).trace ≤ cF} from by
      ext Ω₁; simp [E, coe_gramSym]]
    exact ((isOpen_posDefMatrix k).measurableSet.inter
      (measurableSet_le hms_wtr.sqrt measurable_const)).preimage (measurable_gramSym k (k + p))
  refine ⟨hE_meas, ?_⟩
  have hMinv : M⁻¹.PosDef := hM.inv; have hH : M⁻¹.IsHermitian := hMinv.isHermitian
  let U : Matrix (Fin k) (Fin k) ℝ := (hH.eigenvectorUnitary : Matrix (Fin k) (Fin k) ℝ)
  let d : Fin k → ℝ := hH.eigenvalues
  have hd_sum : ∑ i : Fin k, d i = M⁻¹.trace := by
    simpa [d] using hH.trace_eq_sum_eigenvalues.symm
  have hUtU : Uᵀ * U = 1 := by
    simpa [U, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hUUt : U * Uᵀ = 1 := by
    simpa [U, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hspec : M⁻¹ = U * Matrix.diagonal d * Uᵀ := by
    simpa [U, d, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial] using hH.spectral_theorem
  have hmp_U := measurePreserving_mul_left_stdGaussianMatrix (m := k) (n := k + p) hUtU
  have hUZ_eq (Z : Matrix (Fin k) (Fin (k + p)) ℝ) (hZ : (Z * Zᵀ).PosDef) :
      ((U * Z) * (U * Z)ᵀ).PosDef ∧ (M⁻¹ * ((U * Z) * (U * Z)ᵀ)⁻¹).trace =
        ∑ i : Fin k, d i * ((Z * Zᵀ)⁻¹ i i) := by
    have hgram : (U * Z) * (U * Z)ᵀ = U * (Z * Zᵀ) * Uᵀ := by
      rw [transpose_mul]; simp only [Matrix.mul_assoc]
    have hUt_inj : Function.Injective Uᵀ.mulVec := fun x y hxy ↦ by
      simpa [mulVec_mulVec, hUUt] using congrArg U.mulVec hxy
    have hinv_UZ : ((U * Z) * (U * Z)ᵀ)⁻¹ = U * (Z * Zᵀ)⁻¹ * Uᵀ := by
      rw [hgram]; refine inv_eq_right_inv ?_
      calc U * (Z * Zᵀ) * Uᵀ * (U * (Z * Zᵀ)⁻¹ * Uᵀ)
          = U * ((Z * Zᵀ) * (Uᵀ * U) * (Z * Zᵀ)⁻¹) * Uᵀ := by
              simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hUtU, Matrix.mul_one,
            mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hZ.isUnit), Matrix.mul_one, hUUt]
    refine ⟨by rw [hgram]; simpa [conjTranspose_eq_transpose_of_trivial] using
      hZ.conjTranspose_mul_mul_same hUt_inj, ?_⟩
    rw [hinv_UZ, hspec]
    calc (U * Matrix.diagonal d * Uᵀ * (U * (Z * Zᵀ)⁻¹ * Uᵀ)).trace
        = (Uᵀ * (U * Matrix.diagonal d * Uᵀ * U * (Z * Zᵀ)⁻¹)).trace := by
          simpa only [Matrix.mul_assoc] using
            Matrix.trace_mul_comm (U * Matrix.diagonal d * Uᵀ * U * (Z * Zᵀ)⁻¹) Uᵀ
      _ = ((Uᵀ * U) * Matrix.diagonal d * (Uᵀ * U) * (Z * Zᵀ)⁻¹).trace := by
          simp only [Matrix.mul_assoc]
      _ = ∑ i : Fin k, d i * ((Z * Zᵀ)⁻¹ i i) := by
          rw [hUtU, Matrix.one_mul, Matrix.mul_one]; simp [Matrix.trace, Matrix.diagonal_mul]
  have hpre_sub : (fun Z : Matrix (Fin k) (Fin (k + p)) ℝ ↦ U * Z) ⁻¹' Eᶜ ⊆
      {Z | ¬ (Z * Zᵀ).PosDef} ∪
        {Z | cF < Real.sqrt (∑ i : Fin k, d i * ((Z * Zᵀ)⁻¹ i i))} := by
    intro Z hZ; by_cases hpd : (Z * Zᵀ).PosDef
    · refine Or.inr (show cF < Real.sqrt (∑ i : Fin k, d i * ((Z * Zᵀ)⁻¹ i i)) from
        lt_of_not_ge fun hle ↦ hZ ?_)
      obtain ⟨hpd_UZ, htr_UZ⟩ := hUZ_eq Z hpd
      exact ⟨hpd_UZ, by
        change Real.sqrt (M⁻¹ * ((U * Z) * (U * Z)ᵀ)⁻¹).trace ≤ cF; rwa [htr_UZ]⟩
    · exact Or.inl hpd
  have hEc_map : (stdGaussianMatrix k (k + p)).real Eᶜ =
      (stdGaussianMatrix k (k + p)).real ((fun Z ↦ U * Z) ⁻¹' Eᶜ) := by
    conv_lhs =>
      rw [Measure.real, ← hmp_U.map_eq, Measure.map_apply hmp_U.measurable hE_meas.compl]
    rfl
  have hnull_pd : (stdGaussianMatrix k (k + p)).real {Z | ¬ (Z * Zᵀ).PosDef} = 0 := by
    rw [Measure.real, ae_iff.mp (ae_posDef_mul_transpose_stdGaussianMatrix (Nat.le_add_right k p)),
      ENNReal.toReal_zero]
  rw [hEc_map]; refine (measureReal_mono hpre_sub).trans ((measureReal_union_le _ _).trans ?_)
  rw [hnull_pd, zero_add]; dsimp only [cF]; rw [← hd_sum]
  exact measureReal_weighted_diag_inv_gt_le hk hp hMinv.eigenvalues_pos ht

private lemma measureReal_wishart_trace_inv_gt_le {k p : ℕ} (hk : 1 ≤ k) (hp : 4 ≤ p)
    {t : ℝ} (ht : 1 ≤ t) :
    MeasurableSet {Ω₁ : Matrix (Fin k) (Fin (k + p)) ℝ | (Ω₁ * Ω₁ᵀ).PosDef ∧
        √((Ω₁ * Ω₁ᵀ)⁻¹).trace ≤ t * √(3 * (k : ℝ) / ((p : ℝ) + 1))} ∧
      (stdGaussianMatrix k (k + p)).real
        {Ω₁ : Matrix (Fin k) (Fin (k + p)) ℝ | (Ω₁ * Ω₁ᵀ).PosDef ∧
          √((Ω₁ * Ω₁ᵀ)⁻¹).trace ≤ t * √(3 * (k : ℝ) / ((p : ℝ) + 1))}ᶜ ≤
        t ^ (-(p : ℝ)) := by
  simpa [inv_one, Matrix.one_mul, Matrix.trace_one, Fintype.card_fin] using
    measureReal_weighted_wishart_trace_inv_gt_le hk hp (M := (1 : Matrix (Fin k) (Fin k) ℝ))
      Matrix.PosDef.one ht

end WeightedWishartTail

/-! ### 2. Deterministic Range-Finder SVD Reduction -/

section HMTDeterministic

private lemma complRangeProjector_orthogonal_left_mul {m m' n : Type*} [Fintype m] [DecidableEq m]
    [Fintype m'] [DecidableEq m'] [Fintype n] {U : Matrix m m' ℝ}
    (hUtU : Uᵀ * U = 1) (hUU : U * Uᵀ = 1) (B : Matrix m' n ℝ) :
    (U * B).complRangeProjector = U * B.complRangeProjector * Uᵀ := by
  rw [complRangeProjector_def, complRangeProjector_def, ← pinvProjLeft_def, ← pinvProjLeft_def]
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    one_sub_pinvProjLeft_unitary_mul_left
      (by simpa only [conjTranspose_eq_transpose_of_trivial] using hUtU)
      (by simpa only [conjTranspose_eq_transpose_of_trivial] using hUU) B

private lemma complRangeProjector_orthogonal_mul {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] {U : Matrix m m ℝ} (hU : U ∈ Matrix.orthogonalGroup m ℝ)
    (B : Matrix m n ℝ) :
    (U * B).complRangeProjector = U * B.complRangeProjector * Uᵀ :=
  complRangeProjector_orthogonal_left_mul
    ((Matrix.mem_orthogonalGroup_iff' m ℝ).mp hU) ((Matrix.mem_orthogonalGroup_iff m ℝ).mp hU) B

private lemma complRangeProjector_mul_sigma_eq_zero_of_tail_zero {m r k l : ℕ}
    (S_mat : Matrix (Fin m) (Fin (k + r)) ℝ)
    (hzero : ∀ (j : Fin m) (i : Fin (k + r)), k ≤ (i : ℕ) → S_mat j i = 0)
    {Ω₁ : Matrix (Fin k) (Fin l) ℝ} (hΩ₁ : (Ω₁ * Ω₁ᵀ).PosDef)
    (Ω₂ : Matrix (Fin r) (Fin l) ℝ) :
    (S_mat * (fromRows Ω₁ Ω₂).submatrix finSumFinEquiv.symm id).complRangeProjector *
      S_mat = 0 := by
  let S₁ : Matrix (Fin m) (Fin k) ℝ := S_mat.submatrix id (Fin.castAdd r)
  have hprod : S_mat * (fromRows Ω₁ Ω₂).submatrix finSumFinEquiv.symm id = S₁ * Ω₁ := by
    ext j c; simp only [Matrix.mul_apply, S₁, Matrix.submatrix_apply, id_eq]
    rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type,
      show (∑ i : Fin r, S_mat j (finSumFinEquiv (Sum.inr i)) *
        (fromRows Ω₁ Ω₂) (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr i))) c) = 0 from
      Finset.sum_eq_zero fun i _ ↦ by rw [hzero j _ (by simp [finSumFinEquiv]), zero_mul],
      add_zero]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Equiv.symm_apply_apply, fromRows_apply_inl]; rfl
  rw [show (S_mat * (fromRows Ω₁ Ω₂).submatrix finSumFinEquiv.symm id).complRangeProjector =
      S₁.complRangeProjector from by
    rw [hprod, complRangeProjector_eq_one_sub, complRangeProjector_eq_one_sub,
      rangeProjector_mul_eq_of_vecMul_injective S₁
        (TauCeti.Probability.pinv_eq_of_posDef_mul_transpose hΩ₁).1]]
  ext j i; rw [Matrix.mul_apply]; by_cases hi : (i : ℕ) < k
  · simpa [S₁, Matrix.mul_apply] using
      congrFun (congrFun (complRangeProjector_mul_eq_zero S₁) j) ⟨i, hi⟩
  · exact Finset.sum_eq_zero fun a _ ↦ by rw [hzero a i (not_lt.mp hi), mul_zero]

open scoped Matrix.Norms.Frobenius in
private lemma frobenius_norm_sq_complRangeProjector_mul_sigma_le {k s r l : ℕ}
    (D₁ : Matrix (Fin k) (Fin k) ℝ) (hD₁_symm : D₁ᵀ = D₁) (hD₁_unit : IsUnit D₁)
    (D₂ : Matrix (Fin s) (Fin r) ℝ)
    {Ω₁ : Matrix (Fin k) (Fin l) ℝ} (hΩ₁ : (Ω₁ * Ω₁ᵀ).PosDef)
    (Ω₂ : Matrix (Fin r) (Fin l) ℝ) :
    let S_mat : Matrix (Fin (k + s)) (Fin (k + r)) ℝ :=
      (fromBlocks D₁ 0 0 D₂).submatrix finSumFinEquiv.symm finSumFinEquiv.symm
    let Ω' : Matrix (Fin (k + r)) (Fin l) ℝ :=
      (fromRows Ω₁ Ω₂).submatrix finSumFinEquiv.symm id
    ‖(S_mat * Ω').complRangeProjector * S_mat‖ ^ 2 ≤
      ‖D₂‖ ^ 2 + ‖D₂ * Ω₂ * Ω₁.pinv‖ ^ 2 := by
  intro S_mat Ω'
  let S_blk : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin r) ℝ := fromBlocks D₁ 0 0 D₂
  let Ω_blk : Matrix (Fin k ⊕ Fin r) (Fin l) ℝ := fromRows Ω₁ Ω₂
  let F : Matrix (Fin s) (Fin k) ℝ := D₂ * Ω₂ * Ω₁.pinv * D₁⁻¹
  have hD₁_det : IsUnit D₁.det := (isUnit_iff_isUnit_det D₁).mp hD₁_unit
  have hΩ₁_pinv : Ω₁ * Ω₁.pinv = 1 :=
    (TauCeti.Probability.pinv_eq_of_posDef_mul_transpose hΩ₁).2.2.1
  have hZ : (S_blk * Ω_blk) * (Ω₁.pinv * D₁⁻¹) = fromRows 1 F := by
    rw [show S_blk * Ω_blk = fromRows (D₁ * Ω₁) (D₂ * Ω₂) from by
      rw [fromBlocks_mul_fromRows]; simp, fromRows_mul]
    exact congrArg₂ fromRows (by
      rw [Matrix.mul_assoc D₁ Ω₁, ← Matrix.mul_assoc Ω₁, hΩ₁_pinv, Matrix.one_mul,
        mul_nonsing_inv D₁ hD₁_det]) (by simp only [F, Matrix.mul_assoc])
  have hP_le := (complRangeProjector_le_complRangeProjector_mul (S_blk * Ω_blk)
    (Ω₁.pinv * D₁⁻¹)).trans (hZ ▸ complRangeProjector_fromRows_one_le F)
  have hsub_tr : (S_blkᵀ * (S_blk * Ω_blk).complRangeProjector * S_blk).trace ≤
      (S_blkᵀ * fromBlocks (Fᵀ * F) (-Fᵀ) (-F) 1 * S_blk).trace := by
    have htr := (show (S_blkᵀ * (fromBlocks (Fᵀ * F) (-Fᵀ) (-F) 1 -
        (S_blk * Ω_blk).complRangeProjector) * S_blk).PosSemidef from by
      simpa [conjTranspose_eq_transpose_of_trivial] using
        (Matrix.le_iff.mp hP_le).conjTranspose_mul_mul_same S_blk).trace_nonneg
    rwa [Matrix.mul_sub S_blkᵀ, Matrix.sub_mul _ _ S_blk, Matrix.trace_sub, sub_nonneg] at htr
  have hrhs_tr : (S_blkᵀ * fromBlocks (Fᵀ * F) (-Fᵀ) (-F) 1 * S_blk).trace =
      ‖D₂‖ ^ 2 + ‖D₂ * Ω₂ * Ω₁.pinv‖ ^ 2 := by
    have hFD : F * D₁ = D₂ * Ω₂ * Ω₁.pinv := by
      simp only [F, Matrix.mul_assoc, nonsing_inv_mul D₁ hD₁_det, Matrix.mul_one]
    rw [show S_blkᵀ = fromBlocks D₁ 0 0 D₂ᵀ by
        simp only [S_blk, fromBlocks_transpose, transpose_zero, hD₁_symm],
      fromBlocks_multiply, fromBlocks_multiply]
    simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, Matrix.mul_one]
    rw [show ∀ (A : Matrix (Fin k) (Fin k) ℝ) B C (D : Matrix (Fin r) (Fin r) ℝ),
        (fromBlocks A B C D).trace = A.trace + D.trace from
        fun _ _ _ _ ↦ by simp [Matrix.trace, Matrix.diag],
      show (D₁ * (Fᵀ * F) * D₁).trace = ‖D₂ * Ω₂ * Ω₁.pinv‖ ^ 2 from by
        rw [show D₁ * (Fᵀ * F) * D₁ = (F * D₁)ᵀ * (F * D₁) by
          rw [transpose_mul (M := F) (N := D₁), hD₁_symm]; simp only [Matrix.mul_assoc],
          hFD, frobenius_norm_sq_eq_trace_transpose_mul_self],
      ← frobenius_norm_sq_eq_trace_transpose_mul_self D₂, add_comm]
  let permU (d₁ d₂ : ℕ) : Matrix (Fin (d₁ + d₂)) (Fin d₁ ⊕ Fin d₂) ℝ :=
    Matrix.of fun i j ↦ if finSumFinEquiv.symm i = j then 1 else 0
  have hUtU (d₁ d₂ : ℕ) : (permU d₁ d₂)ᵀ * permU d₁ d₂ = 1 := by
    ext a b; rw [Matrix.mul_apply, Fintype.sum_eq_single (finSumFinEquiv a) fun i hi ↦ by
      simp [permU, show finSumFinEquiv.symm i ≠ a from fun h ↦ hi (by rw [← h]; simp)]]
    by_cases hab : a = b <;> simp [permU, hab, Matrix.one_apply]
  have hUU (d₁ d₂ : ℕ) : permU d₁ d₂ * (permU d₁ d₂)ᵀ = 1 := by
    ext i j; rw [Matrix.mul_apply, Fintype.sum_eq_single (finSumFinEquiv.symm i) fun a ha ↦ by
      simp [permU, ha.symm]]
    by_cases hij : i = j
    · subst hij; simp [permU]
    · simp [permU, hij, show finSumFinEquiv.symm j ≠ finSumFinEquiv.symm i from
        fun h ↦ hij (finSumFinEquiv.symm.injective h.symm)]
  have hS_eq : S_mat = permU k s * S_blk * (permU k r)ᵀ := by
    ext i j; rw [Matrix.mul_apply, Fintype.sum_eq_single (finSumFinEquiv.symm j) fun b hb ↦ by
      simp [permU, hb.symm], Matrix.mul_apply, Fintype.sum_eq_single (finSumFinEquiv.symm i)
      fun a ha ↦ by simp [permU, ha.symm]]; simp [permU, S_mat, S_blk]
  have hΩ_eq : Ω' = permU k r * Ω_blk := by
    ext i c; rw [Matrix.mul_apply, Fintype.sum_eq_single (finSumFinEquiv.symm i) fun j hj ↦ by
      simp [permU, hj.symm]]; simp [permU, Ω', Ω_blk]
  have hUtU' (d₁ d₂ : ℕ) : (permU d₁ d₂)ᴴ * permU d₁ d₂ = 1 := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hUtU d₁ d₂
  have hprod' : S_mat * Ω' = permU k s * (S_blk * Ω_blk) := by
    rw [hS_eq, hΩ_eq, Matrix.mul_assoc (permU k s * S_blk), ← Matrix.mul_assoc (permU k r)ᵀ,
      hUtU k r, Matrix.one_mul, Matrix.mul_assoc]
  have hlhs_eq : ‖(S_mat * Ω').complRangeProjector * S_mat‖ ^ 2 =
      (S_blkᵀ * (S_blk * Ω_blk).complRangeProjector * S_blk).trace := by
    rw [show (S_mat * Ω').complRangeProjector * S_mat =
        permU k s * ((S_blk * Ω_blk).complRangeProjector * S_blk) * (permU k r)ᴴ from by
      rw [hprod', complRangeProjector_orthogonal_left_mul (hUtU k s) (hUU k s), hS_eq]
      simp only [conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (permU k s)ᵀ, hUtU k s, Matrix.one_mul],
      frobenius_norm_unitary_mul_left_right (hUtU' k s) (hUtU' k r),
      frobenius_norm_sq_eq_trace_transpose_mul_self, transpose_mul, transpose_complRangeProjector,
      Matrix.mul_assoc S_blkᵀ, ← Matrix.mul_assoc (S_blk * Ω_blk).complRangeProjector,
      complRangeProjector_mul_self, Matrix.mul_assoc]
  exact hlhs_eq ▸ hsub_tr.trans_eq hrhs_tr

end HMTDeterministic

/-! ### 3. Gaussian Randomized Range Finder Frobenius and PSD Trace-Rate Bounds -/

section HMTFrobenius

open scoped Matrix.Norms.Frobenius in
private lemma continuous_frobenius_norm {m n : Type*} [Fintype m] [Fintype n] :
    Continuous (fun M : Matrix m n ℝ ↦ ‖M‖) := by
  rw [show (fun M : Matrix m n ℝ ↦ ‖M‖) =
      fun M ↦ √(∑ i : m, ∑ j : n, ‖M i j‖ ^ 2) from
    funext fun M ↦ by rw [frobenius_norm_def, ← Real.sqrt_eq_rpow]; simp]
  fun_prop

open scoped Matrix.Norms.Frobenius in
/-- Deterministic Frobenius contraction of the complementary orthogonal range projection:
`‖(A * Ω).complRangeProjector * A‖ ≤ ‖A‖` for all matrices `A` and `Ω`. -/
theorem frobenius_complRangeProjector_mul_le {m n l : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (Ω : Matrix (Fin n) (Fin l) ℝ) :
    ‖(A * Ω).complRangeProjector * A‖ ≤ ‖A‖ := by
  let Q := (A * Ω).complRangeProjector
  refine (sq_le_sq₀ (norm_nonneg (Q * A)) (norm_nonneg A)).mp ?_
  rw [frobenius_norm_sq_eq_trace_transpose_mul_self, frobenius_norm_sq_eq_trace_transpose_mul_self]
  have htr := (show (Aᵀ * (1 - Q) * A).PosSemidef from by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (Matrix.le_iff.mp (complRangeProjector_le_one (A * Ω))).conjTranspose_mul_mul_same
        A).trace_nonneg
  have h1Q : Aᵀ * A - (Q * A)ᵀ * (Q * A) = Aᵀ * (1 - Q) * A := by
    rw [show (Q * A)ᵀ * (Q * A) = Aᵀ * Q * A from by
        rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc Qᵀ, transpose_complRangeProjector, complRangeProjector_mul_self],
      Matrix.mul_sub Aᵀ 1 Q, Matrix.mul_one, Matrix.sub_mul]
  rwa [← h1Q, Matrix.trace_sub, sub_nonneg] at htr

open scoped Matrix.Norms.Frobenius in
/-- Borel measurability of `Ω ↦ ‖(A * Ω).complRangeProjector * A‖`. -/
theorem measurable_frobenius_complRangeProjector_mul {m n l : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) :
    Measurable fun Ω : Matrix (Fin n) (Fin l) ℝ ↦ ‖(A * Ω).complRangeProjector * A‖ :=
  (continuous_frobenius_norm (m := Fin m) (n := Fin n)).measurable.comp
    (TauCeti.measurable_matrix_mul.comp ((Matrix.measurable_complRangeProjector.comp
      (continuous_const.matrix_mul continuous_id).measurable).prodMk measurable_const))

open scoped Matrix.Norms.Frobenius in
/-- Unconditional Bochner integrability of `‖(A * Ω).complRangeProjector * A‖` under
`stdGaussianMatrix n l`. -/
theorem integrable_frobenius_complRangeProjector_mul {m n l : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) :
    Integrable (fun Ω : Matrix (Fin n) (Fin l) ℝ ↦ ‖(A * Ω).complRangeProjector * A‖)
      (stdGaussianMatrix n l) :=
  Integrable.of_bound (measurable_frobenius_complRangeProjector_mul A).aestronglyMeasurable ‖A‖
    (ae_of_all _ fun Ω ↦ by
      rw [Real.norm_of_nonneg (norm_nonneg _)]; exact frobenius_complRangeProjector_mul_le A Ω)

open scoped Matrix.Norms.Frobenius in
/-- Unconditional Bochner integrability of `‖(A * Ω).complRangeProjector * A‖ ^ 2` under
`stdGaussianMatrix n l`. -/
theorem integrable_frobenius_complRangeProjector_mul_sq {m n l : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) :
    Integrable (fun Ω : Matrix (Fin n) (Fin l) ℝ ↦ ‖(A * Ω).complRangeProjector * A‖ ^ 2)
      (stdGaussianMatrix n l) :=
  Integrable.of_bound
    ((measurable_frobenius_complRangeProjector_mul A).pow_const 2).aestronglyMeasurable
    (‖A‖ ^ 2) (ae_of_all _ fun Ω ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (frobenius_complRangeProjector_mul_le A Ω) 2)

private lemma complRangeProjector_mul_eq_zero_of_ae_posDef {m n l : ℕ} (hnl : n ≤ l)
    (A : Matrix (Fin m) (Fin n) ℝ) :
    ∀ᵐ Ω ∂stdGaussianMatrix n l, (A * Ω).complRangeProjector * A = 0 := by
  filter_upwards [ae_posDef_mul_transpose_stdGaussianMatrix hnl] with Ω hΩ
  rw [complRangeProjector_eq_one_sub,
    rangeProjector_mul_eq_of_vecMul_injective A (pinv_eq_of_posDef_mul_transpose hΩ).1,
    ← complRangeProjector_eq_one_sub, complRangeProjector_mul_eq_zero]

private lemma measurePreserving_svd_splitRows {k r l : ℕ}
    {V : Matrix (Fin (k + r)) (Fin (k + r)) ℝ}
    (hV : V ∈ Matrix.orthogonalGroup (Fin (k + r)) ℝ) :
    MeasurePreserving (fun Ω : Matrix (Fin (k + r)) (Fin l) ℝ ↦
        ((Vᵀ * Ω).submatrix (Fin.castAdd r) id, (Vᵀ * Ω).submatrix (Fin.natAdd k) id))
      (stdGaussianMatrix (k + r) l) ((stdGaussianMatrix k l).prod (stdGaussianMatrix r l)) :=
  (measurePreserving_splitRows_stdGaussianMatrix k r l).comp
    (measurePreserving_transpose_mul_stdGaussianMatrix
      ((Matrix.mem_orthogonalGroup_iff' (Fin (k + r)) ℝ).mp hV))

private lemma finSumFinEquiv_symm_of_lt {k s : ℕ} {x : Fin (k + s)} (hx : (x : ℕ) < k) :
    finSumFinEquiv.symm x = Sum.inl ⟨x, hx⟩ :=
  finSumFinEquiv.symm_apply_eq.mpr (by ext; simp [finSumFinEquiv])

private lemma finSumFinEquiv_symm_of_not_lt {k s : ℕ} {x : Fin (k + s)} (hx : ¬ (x : ℕ) < k) :
    finSumFinEquiv.symm x = Sum.inr ⟨(x : ℕ) - k, by omega⟩ :=
  finSumFinEquiv.symm_apply_eq.mpr (by ext; simp [finSumFinEquiv]; omega)

private lemma fromRows_split_submatrix {k r l : ℕ} (M : Matrix (Fin (k + r)) (Fin l) ℝ) :
    M = (fromRows (M.submatrix (Fin.castAdd r) id)
      (M.submatrix (Fin.natAdd k) id)).submatrix finSumFinEquiv.symm id := by
  ext i j; simp only [Matrix.submatrix_apply, id_eq]; by_cases hi : (i : ℕ) < k
  · rw [finSumFinEquiv_symm_of_lt hi]; rfl
  · rw [finSumFinEquiv_symm_of_not_lt hi, fromRows_apply_inr]
    exact congrArg (fun idx ↦ M idx j) (Fin.ext (by dsimp; omega))

open scoped Matrix.Norms.Frobenius in
private lemma svd_norm_eq_sigma {m r k l : ℕ} (A : Matrix (Fin m) (Fin (k + r)) ℝ)
    {D : FullSVD m (k + r)} (hD : D.IsFullSVD A) (Ω : Matrix (Fin (k + r)) (Fin l) ℝ) :
    ‖(A * Ω).complRangeProjector * A‖ =
      ‖(D.sigmaMatrix * (D.Vᵀ * Ω)).complRangeProjector * D.sigmaMatrix‖ := by
  have hUtU : D.Uᵀ * D.U = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin m) ℝ).mp hD.1
  have hUtU' : D.Uᴴ * D.U = 1 := by simpa only [conjTranspose_eq_transpose_of_trivial] using hUtU
  have hVtV' : D.Vᴴ * D.V = 1 := by simpa only [conjTranspose_eq_transpose_of_trivial] using
    (Matrix.mem_orthogonalGroup_iff' (Fin (k + r)) ℝ).mp hD.2.1
  rw [show A * Ω = D.U * (D.sigmaMatrix * (D.Vᵀ * Ω)) by
      rw [hD.2.2.2.2, FullSVD.eval_def]; simp only [Matrix.mul_assoc],
    complRangeProjector_orthogonal_mul hD.1, hD.2.2.2.2, FullSVD.eval_def]
  calc ‖(D.U * (D.sigmaMatrix * (D.Vᵀ * Ω)).complRangeProjector * D.Uᵀ) *
          (D.U * D.sigmaMatrix * D.Vᵀ)‖
      = ‖D.U * ((D.sigmaMatrix * (D.Vᵀ * Ω)).complRangeProjector * D.sigmaMatrix) *
          D.Vᴴ‖ := by
        congr 1; simp only [conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc D.Uᵀ, hUtU, Matrix.one_mul]
    _ = ‖(D.sigmaMatrix * (D.Vᵀ * Ω)).complRangeProjector * D.sigmaMatrix‖ :=
        frobenius_norm_unitary_mul_left_right hUtU' hVtV' _

open scoped Matrix.Norms.Frobenius in
private lemma svd_tail_block_decomp {k s r : ℕ} (A : Matrix (Fin (k + s)) (Fin (k + r)) ℝ)
    (hrk : k < A.rank) :
    ∃ (D : FullSVD (k + s) (k + r)) (D₁ : Matrix (Fin k) (Fin k) ℝ)
      (D₂ : Matrix (Fin s) (Fin r) ℝ), D.IsFullSVD A ∧ D₁ᵀ = D₁ ∧ IsUnit D₁ ∧
      D.sigmaMatrix =
        (fromBlocks D₁ 0 0 D₂).submatrix finSumFinEquiv.symm finSumFinEquiv.symm ∧
      (∀ (i : Fin s) (j : Fin r), (i : ℕ) ≠ (j : ℕ) → D₂ i j = 0) ∧
      (‖D₂‖ ^ 2 = ‖A - A.truncatedSVD k‖ ^ 2) ∧
      (∀ i : Fin (min s r), D₂ ⟨i, lt_of_lt_of_le i.isLt (min_le_left s r)⟩
        ⟨i, lt_of_lt_of_le i.isLt (min_le_right s r)⟩ =
        (toEuclideanLin A).singularValues (k + i)) := by
  let D := canonicalFullSVD A; have hD : D.IsFullSVD A := isFullSVD_canonicalFullSVD A
  have hkm : k < k + s := hrk.trans_le (by simpa [Fintype.card_fin] using A.rank_le_card_height)
  have hkn : k < k + r := hrk.trans_le (by simpa [Fintype.card_fin] using A.rank_le_card_width)
  let i₀ : Fin (min (k + s) (k + r)) := ⟨k, Nat.lt_min.mpr ⟨hkm, hkn⟩⟩
  have hD₁_pos (a : Fin k) : 0 < D.s ⟨a.val, Nat.lt_min.mpr ⟨by omega, by omega⟩⟩ :=
    lt_of_lt_of_le (lt_of_le_of_ne (hD.2.2.1 i₀)
      ((hD.toOrderedThinSVD.singularValues_pos_iff_lt_rank i₀).mpr hrk).ne'.symm)
      (hD.2.2.2.1 (Fin.le_def.mpr a.isLt.le))
  let D₁ : Matrix (Fin k) (Fin k) ℝ :=
    Matrix.diagonal fun a ↦ D.s ⟨a.val, Nat.lt_min.mpr ⟨by omega, by omega⟩⟩
  let D₂ : Matrix (Fin s) (Fin r) ℝ := Matrix.of fun a b ↦ if hab : (a : ℕ) = (b : ℕ) then
    D.s ⟨k + a.val, Nat.lt_min.mpr ⟨by omega, Nat.add_lt_add_left (hab ▸ b.isLt) k⟩⟩ else 0
  have hD₁_unit : IsUnit D₁ := isUnit_iff_exists_inv.mpr ⟨Matrix.diagonal fun a ↦
      (D.s ⟨a.val, Nat.lt_min.mpr ⟨by omega, by omega⟩⟩)⁻¹, by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    exact congrArg Matrix.diagonal (funext fun a ↦ mul_inv_cancel₀ (hD₁_pos a).ne')⟩
  have hS_eq : D.sigmaMatrix = (fromBlocks D₁ 0 0 D₂).submatrix
      finSumFinEquiv.symm finSumFinEquiv.symm := by
    ext x y; simp only [FullSVD.sigmaMatrix_apply, Matrix.submatrix_apply]
    by_cases hx : (x : ℕ) < k <;> by_cases hy : (y : ℕ) < k
    · rw [finSumFinEquiv_symm_of_lt hx, finSumFinEquiv_symm_of_lt hy]
      simp only [fromBlocks_apply₁₁, D₁, Matrix.diagonal_apply, Fin.ext_iff]
      by_cases hxy : (x : ℕ) = (y : ℕ) <;> simp [hxy]
    · rw [finSumFinEquiv_symm_of_lt hx, finSumFinEquiv_symm_of_not_lt hy]
      simp only [fromBlocks_apply₁₂, Matrix.zero_apply, dite_eq_right_iff]; omega
    · rw [finSumFinEquiv_symm_of_not_lt hx, finSumFinEquiv_symm_of_lt hy]
      simp only [fromBlocks_apply₂₁, Matrix.zero_apply, dite_eq_right_iff]; omega
    · rw [finSumFinEquiv_symm_of_not_lt hx, finSumFinEquiv_symm_of_not_lt hy]
      simp only [fromBlocks_apply₂₂, D₂, Matrix.of_apply]
      by_cases hxy : (x : ℕ) = (y : ℕ)
      · rw [dite_eq_left hxy, dite_eq_left (by omega : (x : ℕ) - k = (y : ℕ) - k)]
        congr 1; ext; dsimp; omega
      · rw [dite_eq_right hxy, dite_eq_right (by omega : (x : ℕ) - k ≠ (y : ℕ) - k)]
  have hD₂_diag (i : Fin (min s r)) : D₂ ⟨i, lt_of_lt_of_le i.isLt (min_le_left s r)⟩
      ⟨i, lt_of_lt_of_le i.isLt (min_le_right s r)⟩ =
      (toEuclideanLin A).singularValues (k + i) := by
    simpa [D₂] using hD.singularValues_eq ⟨k + i, Nat.lt_min.mpr
      ⟨by have := lt_of_lt_of_le i.isLt (min_le_left s r); omega,
       by have := lt_of_lt_of_le i.isLt (min_le_right s r); omega⟩⟩
  have hD₂_frob : ‖D₂‖ ^ 2 = ‖A - A.truncatedSVD k‖ ^ 2 := by
    rw [frobenius_norm_sub_truncatedSVD_sq, ← real_inner_self_eq_norm_sq,
      Matrix.frobenius_real_inner_eq_sum_mul]
    simp_rw [show ∀ a : Fin s, ∑ b : Fin r, D₂ a b * D₂ a b =
        if (a : ℕ) < r then (toEuclideanLin A).singularValues (k + a.val) ^ 2 else 0 from
      fun a ↦ by
        split_ifs with ha
        · rw [Finset.sum_eq_single ⟨a.val, ha⟩ (fun b _ hb ↦ by
              simp [D₂, show (a : ℕ) ≠ (b : ℕ) from fun h ↦ hb (Fin.ext h.symm)])
            (fun h ↦ absurd (Finset.mem_univ _) h)]
          simp [D₂, sq, hD.singularValues_eq
            ⟨k + a.val, Nat.lt_min.mpr ⟨by omega, by omega⟩⟩]
        · exact Finset.sum_eq_zero fun b _ ↦ by
            simp [D₂, show (a : ℕ) ≠ (b : ℕ) from by omega],
      ← Finset.sum_filter]
    refine Finset.sum_bij (fun a ha ↦ ⟨k + a.val, by
        have := (Finset.mem_filter.mp ha).2; simp only [Fintype.card_fin]; omega⟩)
      (fun _ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩)
      (fun _ _ _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
      (fun j hj ↦ ⟨⟨j.val - k, by
          have := (Finset.mem_filter.mp hj).2
          have := lt_of_lt_of_le j.isLt (min_le_right _ _); simp at *; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have := (Finset.mem_filter.mp hj).2
          have := lt_of_lt_of_le j.isLt (min_le_left _ _); simp at *; omega⟩,
        Fin.ext (by have := (Finset.mem_filter.mp hj).2; dsimp; omega)⟩) (fun _ _ ↦ rfl)
  exact ⟨D, D₁, D₂, hD, diagonal_transpose _, hD₁_unit, hS_eq,
    fun i j hij ↦ by simp [D₂, hij], hD₂_frob, hD₂_diag⟩

open scoped Matrix.Norms.Frobenius in
/-- If `A.rank ≤ k ≤ l`, then `(A * Ω).complRangeProjector * A` vanishes
`stdGaussianMatrix n l`-almost surely. -/
theorem ae_frobenius_complRangeProjector_mul_eq_zero_of_rank_le {m n k l : ℕ}
    (hkl : k ≤ l) (A : Matrix (Fin m) (Fin n) ℝ) (hrk : A.rank ≤ k) :
    ∀ᵐ Ω ∂stdGaussianMatrix n l, ‖(A * Ω).complRangeProjector * A‖ = 0 := by
  by_cases hnk : n ≤ k
  · filter_upwards [complRangeProjector_mul_eq_zero_of_ae_posDef (hnk.trans hkl) A] with Ω hΩ
    rw [hΩ, norm_zero]
  · push Not at hnk
    obtain ⟨r, rfl⟩ : ∃ r, n = k + r := ⟨n - k, (Nat.add_sub_of_le hnk.le).symm⟩
    let D := canonicalFullSVD A; have hD : D.IsFullSVD A := isFullSVD_canonicalFullSVD A
    have hS_zero (j : Fin m) (i : Fin (k + r)) (hi : k ≤ (i : ℕ)) : D.sigmaMatrix j i = 0 := by
      simp only [FullSVD.sigmaMatrix_apply]; split_ifs with hji
      · let idx : Fin (min m (k + r)) := ⟨j.val, Nat.lt_min.mpr ⟨j.isLt, by omega⟩⟩
        have hnot : ¬ 0 < D.s idx := by
          rw [← congrFun (FullSVD.toThin_s D) idx,
            hD.toOrderedThinSVD.singularValues_pos_iff_lt_rank idx]
          dsimp [idx]; omega
        exact le_antisymm (not_lt.mp hnot) (hD.2.2.1 idx)
      · rfl
    have hae_pd : ∀ᵐ Ω ∂stdGaussianMatrix (k + r) l,
        (((D.Vᵀ * Ω).submatrix (Fin.castAdd r) id) *
          ((D.Vᵀ * Ω).submatrix (Fin.castAdd r) id)ᵀ).PosDef :=
      (measurePreserving_fst.comp (measurePreserving_svd_splitRows (l := l)
        hD.2.1)).quasiMeasurePreserving.ae (ae_posDef_mul_transpose_stdGaussianMatrix hkl)
    filter_upwards [hae_pd] with Ω hΩ
    rw [svd_norm_eq_sigma A hD Ω, fromRows_split_submatrix (D.Vᵀ * Ω),
      complRangeProjector_mul_sigma_eq_zero_of_tail_zero D.sigmaMatrix hS_zero hΩ _, norm_zero]

open scoped Matrix.Norms.Frobenius in
/-- For `k < A.rank` with `m = k + s` and `n = k + r`, SVD block decomposition yields a tail
block `D₂ : Matrix (Fin s) (Fin r) ℝ` with `‖D₂‖ ^ 2 = ‖A - A.truncatedSVD k‖ ^ 2` and
a split `splitFn` into `stdGaussianMatrix k l × stdGaussianMatrix r l` such that
`‖(A * Ω).complRangeProjector * A‖ ^ 2` is bounded a.s. by
`‖D₂‖ ^ 2 + ‖D₂ * (splitFn Ω).2 * (splitFn Ω).1.pinv‖ ^ 2` under `stdGaussianMatrix (k + r) l`. -/
theorem exists_svd_tail_complRangeProjector_ae_le {k s r l : ℕ}
    (A : Matrix (Fin (k + s)) (Fin (k + r)) ℝ) (hkl : k ≤ l) (hrk : k < A.rank) :
    ∃ (D₂ : Matrix (Fin s) (Fin r) ℝ)
      (splitFn : Matrix (Fin (k + r)) (Fin l) ℝ →
        Matrix (Fin k) (Fin l) ℝ × Matrix (Fin r) (Fin l) ℝ),
      MeasurePreserving splitFn (stdGaussianMatrix (k + r) l)
        ((stdGaussianMatrix k l).prod (stdGaussianMatrix r l)) ∧
      ‖D₂‖ ^ 2 = ‖A - A.truncatedSVD k‖ ^ 2 ∧
      (∀ᵐ Ω ∂stdGaussianMatrix (k + r) l,
        ‖(A * Ω).complRangeProjector * A‖ ^ 2 ≤
          ‖D₂‖ ^ 2 + ‖D₂ * (splitFn Ω).2 * (splitFn Ω).1.pinv‖ ^ 2) := by
  obtain ⟨D, D₁, D₂, hD, hD₁_symm, hD₁_unit, hS_eq, _, hD₂_frob, _⟩ := svd_tail_block_decomp A hrk
  let splitFn : Matrix (Fin (k + r)) (Fin l) ℝ →
      Matrix (Fin k) (Fin l) ℝ × Matrix (Fin r) (Fin l) ℝ := fun Ω ↦
    ((D.Vᵀ * Ω).submatrix (Fin.castAdd r) id, (D.Vᵀ * Ω).submatrix (Fin.natAdd k) id)
  have hmp := measurePreserving_svd_splitRows (l := l) hD.2.1
  have hae_pd : ∀ᵐ Ω ∂stdGaussianMatrix (k + r) l, ((splitFn Ω).1 * (splitFn Ω).1ᵀ).PosDef :=
    (measurePreserving_fst.comp hmp).quasiMeasurePreserving.ae
      (ae_posDef_mul_transpose_stdGaussianMatrix hkl)
  refine ⟨D₂, splitFn, hmp, hD₂_frob, ?_⟩
  filter_upwards [hae_pd] with Ω hpd
  rw [svd_norm_eq_sigma A hD Ω, fromRows_split_submatrix (D.Vᵀ * Ω), hS_eq]
  exact frobenius_norm_sq_complRangeProjector_mul_sigma_le D₁ hD₁_symm hD₁_unit D₂ hpd _

open scoped Matrix.Norms.Frobenius in
/-- Under `G ~ stdGaussianMatrix r k`, `‖T * G * S‖ ^ 2` is integrable with expectation
`‖T‖ ^ 2 * (Sᵀ * S).trace`. -/
theorem integrable_and_integral_frobenius_mul_mul_sq_stdGaussianMatrix {s r k : ℕ}
    (T : Matrix (Fin s) (Fin r) ℝ) (S : Matrix (Fin k) (Fin k) ℝ) :
    Integrable (fun G : Matrix (Fin r) (Fin k) ℝ ↦ ‖T * G * S‖ ^ 2) (stdGaussianMatrix r k) ∧
      ∫ G : Matrix (Fin r) (Fin k) ℝ, ‖T * G * S‖ ^ 2 ∂(stdGaussianMatrix r k) =
        ‖T‖ ^ 2 * (Sᵀ * S).trace := by
  let B : Matrix (Fin r × Fin k) (Fin r × Fin k) ℝ := (Tᵀ * T) ⊗ₖ (S * Sᵀ)
  have hB_herm : B.IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
    simp only [B, ← Matrix.kroneckerMap_transpose, transpose_mul, transpose_transpose]
  have hsg := hasTwoSidedSubGammaMGF_inner_toEuclideanLin_sub_trace_stdGaussian hB_herm
  have hint_e : Integrable (fun x : EuclideanSpace ℝ (Fin r × Fin k) ↦ ⟪x, B.toEuclideanLin x⟫)
      (stdGaussian (EuclideanSpace ℝ (Fin r × Fin k))) :=
    (hsg.integrable.add (integrable_const B.trace)).congr (ae_of_all _ fun _ ↦ by simp)
  have heq_e : ∫ x : EuclideanSpace ℝ (Fin r × Fin k), ⟪x, B.toEuclideanLin x⟫
      ∂(stdGaussian (EuclideanSpace ℝ (Fin r × Fin k))) = B.trace := by
    have hz := hsg.integral_eq_zero
    rwa [integral_sub hint_e (integrable_const B.trace), integral_const, probReal_univ,
      smul_eq_mul, one_mul, sub_eq_zero] at hz
  have hmp := measurePreserving_toEuclidean_stdGaussianMatrix r k
  rw [show (fun G : Matrix (Fin r) (Fin k) ℝ ↦ ‖T * G * S‖ ^ 2) =
      (fun x : EuclideanSpace ℝ (Fin r × Fin k) ↦ ⟪x, B.toEuclideanLin x⟫) ∘
        (fun G : Matrix (Fin r) (Fin k) ℝ ↦ WithLp.toLp 2 fun q : Fin r × Fin k ↦ G q.1 q.2)
      from funext fun G ↦ frobenius_norm_sq_mul_mul_eq_kronecker_quadForm T S G]
  refine ⟨hmp.integrable_comp_of_integrable hint_e, ?_⟩
  have heq := (integral_map hmp.measurable.aemeasurable
    (hmp.map_eq ▸ hint_e.aestronglyMeasurable)).symm
  rw [hmp.map_eq, heq_e] at heq
  exact heq.trans (by dsimp [B]; rw [Matrix.trace_kronecker,
    frobenius_norm_sq_eq_trace_transpose_mul_self, Matrix.trace_mul_comm S Sᵀ])

open scoped Matrix.Norms.Frobenius in
private lemma measureReal_frobenius_complRangeProjector_mul_gt_le_of_fiber
    {m n k p : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {E : Set (Matrix (Fin k) (Fin (k + p)) ℝ)} (hE_meas : MeasurableSet E)
    {c p₁ p₂ : ℝ} (hc : 0 ≤ c) (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂)
    (hEc : (stdGaussianMatrix k (k + p)).real Eᶜ ≤ p₁)
    (hfiber : ∀ {s r : ℕ} (D₂ : Matrix (Fin s) (Fin r) ℝ),
      (∀ (i : Fin s) (j : Fin r), (i : ℕ) ≠ (j : ℕ) → D₂ i j = 0) →
      (‖D₂‖ ^ 2 = ‖A - A.truncatedSVD k‖ ^ 2) →
      (∀ i : Fin (min s r), D₂ ⟨i, lt_of_lt_of_le i.isLt (min_le_left s r)⟩
        ⟨i, lt_of_lt_of_le i.isLt (min_le_right s r)⟩ =
          (toEuclideanLin A).singularValues (k + i)) →
      ∀ Ω₁ ∈ E, (stdGaussianMatrix r (k + p)).real
        {Ω₂ | c ^ 2 < ‖D₂‖ ^ 2 + ‖D₂ * Ω₂ * Ω₁.pinv‖ ^ 2} ≤ p₂) :
    (stdGaussianMatrix n (k + p)).real
        {Ω : Matrix (Fin n) (Fin (k + p)) ℝ | c < ‖(A * Ω).complRangeProjector * A‖} ≤
      p₁ + p₂ := by
  by_cases hrk : A.rank ≤ k
  · have hae := ae_frobenius_complRangeProjector_mul_eq_zero_of_rank_le
      (l := k + p) (Nat.le_add_right k p) A hrk
    have hsub : {Ω : Matrix (Fin n) (Fin (k + p)) ℝ | c < ‖(A * Ω).complRangeProjector * A‖} ⊆
        {Ω | ‖(A * Ω).complRangeProjector * A‖ ≠ 0} :=
      fun Ω (hΩ : c < _) h0 ↦ by rw [h0] at hΩ; linarith
    refine (measureReal_mono hsub).trans ?_
    rw [Measure.real, ae_iff.mp hae, ENNReal.toReal_zero]; positivity
  · push Not at hrk
    have hkm : k < m := hrk.trans_le (by simpa [Fintype.card_fin] using A.rank_le_card_height)
    have hkn : k < n := hrk.trans_le (by simpa [Fintype.card_fin] using A.rank_le_card_width)
    obtain ⟨s, rfl⟩ : ∃ s, m = k + s := ⟨m - k, (Nat.add_sub_of_le hkm.le).symm⟩
    obtain ⟨r, rfl⟩ : ∃ r, n = k + r := ⟨n - k, (Nat.add_sub_of_le hkn.le).symm⟩
    obtain ⟨D, D₁, D₂, hD, hD₁_s, hD₁_u, hS_eq, hD₂_off, hD₂_frob, hD₂_diag⟩ :=
      svd_tail_block_decomp A hrk
    let μn := stdGaussianMatrix (k + r) (k + p)
    let μ₁ := stdGaussianMatrix k (k + p); let μ₂ := stdGaussianMatrix r (k + p)
    let splitFn := fun Ω : Matrix (Fin (k + r)) (Fin (k + p)) ℝ ↦
      ((D.Vᵀ * Ω).submatrix (Fin.castAdd r) id, (D.Vᵀ * Ω).submatrix (Fin.natAdd k) id)
    have hmp := measurePreserving_svd_splitRows (l := k + p) hD.2.1
    have hae_pd : ∀ᵐ Ω ∂μn, ((splitFn Ω).1 * (splitFn Ω).1ᵀ).PosDef :=
      (measurePreserving_fst.comp hmp).quasiMeasurePreserving.ae
        (ae_posDef_mul_transpose_stdGaussianMatrix (Nat.le_add_right k p))
    let B_prod : Set (Matrix (Fin k) (Fin (k + p)) ℝ × Matrix (Fin r) (Fin (k + p)) ℝ) :=
      {q | c ^ 2 < ‖D₂‖ ^ 2 + ‖D₂ * q.2 * q.1.pinv‖ ^ 2}
    have hB_meas : MeasurableSet B_prod := measurableSet_lt measurable_const (measurable_const.add
      (((continuous_frobenius_norm (m := Fin s) (n := Fin k)).pow 2).measurable.comp
        (TauCeti.measurable_matrix_mul.comp
          (((continuous_const.matrix_mul continuous_id).measurable.comp measurable_snd).prodMk
            (Matrix.measurable_pinv.comp measurable_fst)))))
    have hsub_ev : {Ω : Matrix (Fin (k + r)) (Fin (k + p)) ℝ |
          c < ‖(A * Ω).complRangeProjector * A‖} ⊆
        {Ω | ¬ ((splitFn Ω).1 * (splitFn Ω).1ᵀ).PosDef} ∪ splitFn ⁻¹' B_prod := by
      intro Ω (hΩ : c < _); by_cases hpd : ((splitFn Ω).1 * (splitFn Ω).1ᵀ).PosDef
      · right; have hsq := pow_lt_pow_left₀ hΩ hc two_ne_zero
        rw [svd_norm_eq_sigma A hD Ω, fromRows_split_submatrix (D.Vᵀ * Ω), hS_eq] at hsq
        exact hsq.trans_le
          (frobenius_norm_sq_complRangeProjector_mul_sigma_le D₁ hD₁_s hD₁_u D₂ hpd _)
      · exact Or.inl hpd
    have hgood_le : (μ₁.prod μ₂).real (B_prod ∩ (E ×ˢ Set.univ)) ≤ p₂ :=
      ((ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr (by
        rw [Measure.prod_apply (hB_meas.inter (hE_meas.prod MeasurableSet.univ))]
        calc ∫⁻ Ω₁, μ₂ (Prod.mk Ω₁ ⁻¹' (B_prod ∩ (E ×ˢ Set.univ))) ∂μ₁
            ≤ ∫⁻ _Ω₁, ENNReal.ofReal p₂ ∂μ₁ := lintegral_mono fun Ω₁ ↦ by
              by_cases hΩ₁ : Ω₁ ∈ E
              · rw [show Prod.mk Ω₁ ⁻¹' (B_prod ∩ (E ×ˢ Set.univ)) =
                    Prod.mk Ω₁ ⁻¹' B_prod by ext; simp [hΩ₁],
                  ← ENNReal.ofReal_toReal (measure_ne_top _ _)]
                exact ENNReal.ofReal_le_ofReal
                  (hfiber D₂ hD₂_off hD₂_frob hD₂_diag Ω₁ hΩ₁)
              · rw [show Prod.mk Ω₁ ⁻¹' (B_prod ∩ (E ×ˢ Set.univ)) = ∅ by
                    ext; simp [hΩ₁], measure_empty]; simp
          _ = ENNReal.ofReal p₂ := by rw [lintegral_const, measure_univ, mul_one])).trans_eq
        (ENNReal.toReal_ofReal hp₂)
    have hB_le : (μ₁.prod μ₂).real B_prod ≤ p₁ + p₂ :=
      (measureReal_mono (fun q hq ↦ by
        if hq1 : q.1 ∈ E then exact Or.inr ⟨hq, hq1, trivial⟩
        else exact Or.inl ⟨hq1, trivial⟩ :
        B_prod ⊆ (Eᶜ ×ˢ Set.univ) ∪ (B_prod ∩ (E ×ˢ Set.univ)))).trans
      ((measureReal_union_le _ _).trans (add_le_add (by
        rw [Measure.real, Measure.prod_prod, measure_univ, mul_one]; exact hEc) hgood_le))
    have hpd0 : μn.real {Ω | ¬ ((splitFn Ω).1 * (splitFn Ω).1ᵀ).PosDef} = 0 := by
      rw [Measure.real, ae_iff.mp hae_pd, ENNReal.toReal_zero]
    have hmap_B : μn.real (splitFn ⁻¹' B_prod) = (μ₁.prod μ₂).real B_prod := by
      rw [Measure.real, Measure.real, ← Measure.map_apply hmp.measurable hB_meas, hmp.map_eq]
    exact (measureReal_mono hsub_ev).trans ((measureReal_union_le _ _).trans (by
      rw [hpd0, zero_add, hmap_B]; exact hB_le))

private lemma svd_tail_transpose_mul_self_eq_diagonal {s r : ℕ}
    (D₂ : Matrix (Fin s) (Fin r) ℝ)
    (hoff : ∀ (i : Fin s) (j : Fin r), (i : ℕ) ≠ (j : ℕ) → D₂ i j = 0) :
    D₂ᵀ * D₂ = Matrix.diagonal fun b : Fin r ↦
      if hb : (b : ℕ) < s then (D₂ ⟨b.val, hb⟩ b) ^ 2 else 0 := by
  ext a b; simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply]
  by_cases hab : a = b
  · subst hab; simp only [↓reduceIte]; by_cases ha : (a : ℕ) < s
    · simp only [ha, ↓reduceDIte]
      rw [Finset.sum_eq_single ⟨a.val, ha⟩ (fun i _ hi ↦ by
          rw [hoff i a (fun h ↦ hi (Fin.ext h)), zero_mul])
        (fun h ↦ absurd (Finset.mem_univ _) h)]; ring
    · simp only [ha, ↓reduceDIte]
      exact Finset.sum_eq_zero fun i _ ↦ by rw [hoff i a (by omega), zero_mul]
  · simp only [hab, ↓reduceIte]; refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hia : (i : ℕ) = (a : ℕ)
    · rw [hoff i b (fun hib ↦ hab (Fin.ext (hia.symm.trans hib))), mul_zero]
    · rw [hoff i a hia, zero_mul]

open scoped Matrix.Norms.Frobenius in
private lemma measureReal_frobenius_mul_pinv_fiber_eq_kronecker {s' r' k p : ℕ}
    (D₂ : Matrix (Fin s') (Fin r') ℝ)
    (hD₂_off : ∀ (i : Fin s') (j : Fin r'), (i : ℕ) ≠ (j : ℕ) → D₂ i j = 0)
    {Ω₁ : Matrix (Fin k) (Fin (k + p)) ℝ} (hpd : (Ω₁ * Ω₁ᵀ).PosDef) (c : ℝ) :
    let d : Fin r' → ℝ :=
      fun b ↦ if hb : (b : ℕ) < s' then (D₂ ⟨b.val, hb⟩ b) ^ 2 else 0
    (stdGaussianMatrix r' (k + p)).real
        {Ω₂ | c ^ 2 < ‖D₂‖ ^ 2 + ‖D₂ * Ω₂ * Ω₁.pinv‖ ^ 2} =
      (stdGaussian (EuclideanSpace ℝ (Fin r' × Fin k))).real
        {x | c ^ 2 < ‖D₂‖ ^ 2 +
          ⟪x, (Matrix.diagonal d ⊗ₖ (Ω₁ * Ω₁ᵀ)⁻¹).toEuclideanLin x⟫} := by
  intro d; let W : Matrix (Fin k) (Fin k) ℝ := CFC.sqrt (Ω₁ * Ω₁ᵀ)⁻¹
  have hW_symm : Wᵀ = W := by simpa [conjTranspose_eq_transpose_of_trivial] using
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (Ω₁ * Ω₁ᵀ)⁻¹)).isHermitian.eq
  have hWW : W * Wᵀ = (Ω₁ * Ω₁ᵀ)⁻¹ := by
    rw [hW_symm]; exact CFC.sqrt_mul_sqrt_self _ hpd.inv.posSemidef.nonneg
  let U : Set (Matrix (Fin s') (Fin k) ℝ) := {B | c ^ 2 < ‖D₂‖ ^ 2 + ‖B‖ ^ 2}
  have hU_meas : MeasurableSet U := measurableSet_lt measurable_const
    (measurable_const.add ((continuous_frobenius_norm (m := Fin s') (n := Fin k)).pow 2).measurable)
  have hm {d' : ℕ} (M : Matrix (Fin d') (Fin k) ℝ) :
      Measurable (fun X : Matrix (Fin r') (Fin d') ℝ ↦ D₂ * X * M) :=
    ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).measurable
  rw [show (stdGaussianMatrix r' (k + p)).real
        {Ω₂ | c ^ 2 < ‖D₂‖ ^ 2 + ‖D₂ * Ω₂ * Ω₁.pinv‖ ^ 2} =
      (stdGaussianMatrix r' k).real {G | c ^ 2 < ‖D₂‖ ^ 2 + ‖D₂ * G * W‖ ^ 2} from by
    change (stdGaussianMatrix r' (k + p)).real
        ((fun Ω₂ ↦ D₂ * Ω₂ * Ω₁.pinv) ⁻¹' U) =
      (stdGaussianMatrix r' k).real ((fun G ↦ D₂ * G * W) ⁻¹' U)
    rw [Measure.real, Measure.real, ← Measure.map_apply (hm Ω₁.pinv) hU_meas,
      map_mul_mul_pinv_stdGaussianMatrix_eq_map_mul_mul_cfcSqrt D₂ hpd,
      Measure.map_apply (hm W) hU_meas]]
  let M : Matrix (Fin r' × Fin k) (Fin r' × Fin k) ℝ :=
    Matrix.diagonal d ⊗ₖ (Ω₁ * Ω₁ᵀ)⁻¹
  have hmp_euc := measurePreserving_toEuclidean_stdGaussianMatrix r' k
  let Qset : Set (EuclideanSpace ℝ (Fin r' × Fin k)) :=
    {x | c ^ 2 < ‖D₂‖ ^ 2 + ⟪x, M.toEuclideanLin x⟫}
  have hQ_meas : MeasurableSet Qset := measurableSet_lt measurable_const (measurable_const.add
    (continuous_id.inner (M.toEuclideanLin.toContinuousLinearMap.continuous)).measurable)
  have hpre : {G : Matrix (Fin r') (Fin k) ℝ | c ^ 2 < ‖D₂‖ ^ 2 + ‖D₂ * G * W‖ ^ 2} =
      (fun G : Matrix (Fin r') (Fin k) ℝ ↦
        WithLp.toLp 2 fun q : Fin r' × Fin k ↦ G q.1 q.2) ⁻¹' Qset := by
    ext G; have hquad := frobenius_norm_sq_mul_mul_eq_kronecker_quadForm D₂ W G
    rw [svd_tail_transpose_mul_self_eq_diagonal D₂ hD₂_off, hWW] at hquad
    change c ^ 2 < ‖D₂‖ ^ 2 + ‖D₂ * G * W‖ ^ 2 ↔
      c ^ 2 < ‖D₂‖ ^ 2 + ⟪_, M.toEuclideanLin _⟫
    rw [hquad]
  rw [hpre, Measure.real, Measure.real, ← Measure.map_apply hmp_euc.measurable hQ_meas,
    hmp_euc.map_eq]

open scoped Matrix.Norms.Frobenius in
/-- **Halko–Martinsson–Tropp Gaussian randomized range-finder Frobenius tail bound**: for any `A
 : Matrix (Fin m) (Fin n) ℝ`, `1 ≤ k`, `4 ≤ p`, `1 ≤ t`, and `1 ≤ s` (with no upper restriction
 on `k + p` relative to `n`), under `Ω ~ stdGaussianMatrix n (k + p)`, `P(‖(I - P_{A Ω}) A‖_F >
 √(1 + 15 k / (p + 1) * t² s²) * ‖A - A.truncatedSVD k‖_F) ≤ t^(-p) + exp(-s²)`. -/
theorem measureReal_frobenius_complRangeProjector_mul_gt_le_hmt
    {m n k p : ℕ} (hk : 1 ≤ k) (hp : 4 ≤ p) (A : Matrix (Fin m) (Fin n) ℝ)
    {t s : ℝ} (ht : 1 ≤ t) (hs : 1 ≤ s) :
    (stdGaussianMatrix n (k + p)).real
        {Ω : Matrix (Fin n) (Fin (k + p)) ℝ |
          √(1 + 15 * (k : ℝ) / ((p : ℝ) + 1) * t ^ 2 * s ^ 2) * ‖A - A.truncatedSVD k‖ <
            ‖(A * Ω).complRangeProjector * A‖} ≤
      t ^ (-(p : ℝ)) + Real.exp (-s ^ 2) := by
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  obtain ⟨hE_meas, hEc_le⟩ := measureReal_wishart_trace_inv_gt_le hk hp ht
  set c : ℝ :=
    √(1 + 15 * (k : ℝ) / ((p : ℝ) + 1) * t ^ 2 * s ^ 2) * ‖A - A.truncatedSVD k‖
  refine measureReal_frobenius_complRangeProjector_mul_gt_le_of_fiber A hE_meas
    (by positivity) (Real.rpow_nonneg ht0.le _) (Real.exp_nonneg _) hEc_le
    fun {s' r'} D₂ hD₂_off hD₂_frob _ Ω₁ ⟨hpd, htr_le⟩ ↦ ?_
  rw [measureReal_frobenius_mul_pinv_fiber_eq_kronecker D₂ hD₂_off hpd c]
  let d : Fin r' → ℝ := fun b ↦ if hb : (b : ℕ) < s' then (D₂ ⟨b.val, hb⟩ b) ^ 2 else 0
  have hd_nn (b : Fin r') : 0 ≤ d b := by dsimp [d]; split_ifs <;> positivity
  have hd_sum : ∑ b : Fin r', d b = ‖D₂‖ ^ 2 := by
    rw [frobenius_norm_sq_eq_trace_transpose_mul_self,
      svd_tail_transpose_mul_self_eq_diagonal D₂ hD₂_off, Matrix.trace_diagonal]
  have htr_inv : (Ω₁ * Ω₁ᵀ)⁻¹.trace ≤ 3 * (k : ℝ) / ((p : ℝ) + 1) * t ^ 2 := by
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) htr_le 2
    rw [Real.sq_sqrt hpd.inv.posSemidef.trace_nonneg, mul_pow,
      Real.sq_sqrt (by positivity)] at hsq; linarith
  let M : Matrix (Fin r' × Fin k) (Fin r' × Fin k) ℝ :=
    Matrix.diagonal d ⊗ₖ (Ω₁ * Ω₁ᵀ)⁻¹
  have hM_tr : M.trace = ‖D₂‖ ^ 2 * (Ω₁ * Ω₁ᵀ)⁻¹.trace := by
    dsimp [M]; rw [Matrix.trace_kronecker, Matrix.trace_diagonal, hd_sum]
  have hc_sq : c ^ 2 = (1 + 15 * (k : ℝ) / ((p : ℝ) + 1) * t ^ 2 * s ^ 2) * ‖D₂‖ ^ 2 := by
    dsimp [c]; rw [mul_pow, Real.sq_sqrt (by positivity), hD₂_frob]
  have hM_tr_le :
      5 * s ^ 2 * M.trace ≤ 15 * (k : ℝ) / ((p : ℝ) + 1) * t ^ 2 * s ^ 2 * ‖D₂‖ ^ 2 :=
    (by rw [hM_tr]; ring :
        5 * s ^ 2 * M.trace = (5 * s ^ 2 * ‖D₂‖ ^ 2) * (Ω₁ * Ω₁ᵀ)⁻¹.trace).trans_le
      ((mul_le_mul_of_nonneg_left htr_inv (by positivity)).trans_eq (by ring))
  refine (measureReal_mono fun x hx ↦ ?_).trans
    (measureReal_inner_toEuclideanLin_gt_five_sq_mul_trace_stdGaussian_le
      (posSemidef_diagonal_kronecker hd_nn hpd.inv.posSemidef) hs)
  simp only [Set.mem_ofPred_eq] at hx ⊢; linarith

open scoped Matrix.Norms.Frobenius in
/-- **Halko–Martinsson–Tropp Gaussian range-finder Frobenius tail bound (`3 e² (k + p) / (p +
 1)` root form)**: `P(‖(I - P_{A Ω}) A‖_F > √(1 + 3 e²(k+p)/(p+1) * t² s²) * ‖A - A.truncatedSVD
 k‖_F) ≤ t^(-p) + exp(-s²)`. -/
theorem measureReal_frobenius_complRangeProjector_mul_gt_le_hmt_exp
    {m n k p : ℕ} (hk : 1 ≤ k) (hp : 4 ≤ p) (A : Matrix (Fin m) (Fin n) ℝ)
    {t s : ℝ} (ht : 1 ≤ t) (hs : 1 ≤ s) :
    (stdGaussianMatrix n (k + p)).real
        {Ω : Matrix (Fin n) (Fin (k + p)) ℝ |
          √(1 + 3 * Real.exp 1 ^ 2 * ((k : ℝ) + p) / ((p : ℝ) + 1) * t ^ 2 * s ^ 2) *
              ‖A - A.truncatedSVD k‖ <
            ‖(A * Ω).complRangeProjector * A‖} ≤
      t ^ (-(p : ℝ)) + Real.exp (-s ^ 2) := by
  have hexp : (15 : ℝ) ≤ 3 * Real.exp 1 ^ 2 := by nlinarith [Real.exp_one_gt_d9]
  have hle : √(1 + 15 * (k : ℝ) / ((p : ℝ) + 1) * t ^ 2 * s ^ 2) *
        ‖A - A.truncatedSVD k‖ ≤
      √(1 + 3 * Real.exp 1 ^ 2 * ((k : ℝ) + p) / ((p : ℝ) + 1) * t ^ 2 * s ^ 2) *
        ‖A - A.truncatedSVD k‖ :=
    mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (add_le_add_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by
        nlinarith [(by positivity : (0 : ℝ) ≤ k), (by positivity : (0 : ℝ) ≤ p)])
        (by positivity)) (sq_nonneg t)) (sq_nonneg s)) 1)) (norm_nonneg _)
  exact (measureReal_mono fun _ hΩ ↦ lt_of_le_of_lt hle hΩ).trans
    (measureReal_frobenius_complRangeProjector_mul_gt_le_hmt hk hp A ht hs)

open scoped Matrix.Norms.Frobenius in
/-- **Halko–Martinsson–Tropp Gaussian range-finder Frobenius tail bound (linear factor
`1 + √(3(k+p)/(p+1)) t (e s)`)**:
`P(‖(I - P_{A Ω}) A‖_F > (1 + √(3(k+p)/(p+1)) * t * (e * s)) * ‖A - A.truncatedSVD k‖_F)
  ≤ t^(-p) + exp(-s²)`. -/
theorem measureReal_frobenius_complRangeProjector_mul_gt_le_hmt_linear
    {m n k p : ℕ} (hk : 1 ≤ k) (hp : 4 ≤ p) (A : Matrix (Fin m) (Fin n) ℝ)
    {t s : ℝ} (ht : 1 ≤ t) (hs : 1 ≤ s) :
    (stdGaussianMatrix n (k + p)).real
        {Ω : Matrix (Fin n) (Fin (k + p)) ℝ |
          (1 + √(3 * ((k : ℝ) + p) / ((p : ℝ) + 1)) * t * (Real.exp 1 * s)) *
              ‖A - A.truncatedSVD k‖ <
            ‖(A * Ω).complRangeProjector * A‖} ≤
      t ^ (-(p : ℝ)) + Real.exp (-s ^ 2) := by
  have ht0 : 0 ≤ t := zero_le_one.trans ht; have hs0 : 0 ≤ s := zero_le_one.trans hs
  have hle : √(1 + 3 * Real.exp 1 ^ 2 * ((k : ℝ) + p) / ((p : ℝ) + 1) * t ^ 2 * s ^ 2) *
        ‖A - A.truncatedSVD k‖ ≤
      (1 + √(3 * ((k : ℝ) + p) / ((p : ℝ) + 1)) * t * (Real.exp 1 * s)) *
        ‖A - A.truncatedSVD k‖ := by
    refine mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩) (norm_nonneg _)
    set x : ℝ := √(3 * ((k : ℝ) + p) / ((p : ℝ) + 1)) * t * (Real.exp 1 * s)
    have hx : 0 ≤ x := by dsimp [x]; positivity
    have hx2 : x ^ 2 = 3 * Real.exp 1 ^ 2 * ((k : ℝ) + p) / ((p : ℝ) + 1) * t ^ 2 * s ^ 2 := by
      dsimp [x]; rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
    nlinarith
  exact (measureReal_mono fun _ hΩ ↦ lt_of_le_of_lt hle hΩ).trans
    (measureReal_frobenius_complRangeProjector_mul_gt_le_hmt_exp hk hp A ht hs)

/-- For a real positive semidefinite `n × n` matrix `A`, the sum of its operator singular values
equals its trace. -/
theorem PosSemidef.sum_singularValues_eq_trace {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) : ∑ i : Fin n, (toEuclideanLin A).singularValues i = A.trace := by
  let L := toEuclideanLin A
  have hL : L.IsSymmetric := isSymmetric_toEuclideanLin_iff.mpr hA.isHermitian
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := by simp
  let b := hL.eigenvectorBasis hdim; let μ := hL.eigenvalues hdim
  have hb_in (i : Fin n) : ⟪b i, L (b i)⟫ = μ i := by
    rw [hL.apply_eigenvectorBasis hdim i, RCLike.ofReal_real_eq_id, id_eq,
      real_inner_smul_right, OrthonormalBasis.inner_eq_one, mul_one]
  have hμ_nn (i : Fin n) : 0 ≤ μ i := by
    rw [← hb_in i]
    simpa only [L, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toEuclideanLin,
      Matrix.toLpLin_apply, dotProduct, star_trivial, mul_comm] using
      hA.dotProduct_mulVec_nonneg (fun c ↦ (b i).ofLp c)
  have heig_sq (i : Fin n) : (LinearMap.adjoint L ∘ₗ L) (b i) = (μ i ^ 2 : ℝ) • b i := by
    rw [LinearMap.comp_apply, hL.adjoint_eq, hL.apply_eigenvectorBasis hdim i,
      RCLike.ofReal_real_eq_id, id_eq, map_smul, hL.apply_eigenvectorBasis hdim i,
      RCLike.ofReal_real_eq_id, id_eq, smul_smul, sq]
  have hsv_eq (i : Fin n) : L.singularValues i = μ i :=
    (sq_eq_sq₀ (L.singularValues_nonneg i) (hμ_nn i)).mp
      (L.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis b (fun _ _ hij ↦
        pow_le_pow_left₀ (hμ_nn _) (hL.eigenvalues_antitone hdim hij) 2) heig_sq i)
  have htr_e : L.trace ℝ (EuclideanSpace ℝ (Fin n)) = A.trace := by
    rw [LinearMap.trace_eq_sum_inner L (EuclideanSpace.basisFun (Fin n) ℝ)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [EuclideanSpace.basisFun_inner, EuclideanSpace.basisFun_apply]
    change (A *ᵥ (PiLp.single 2 i (1 : ℝ)).ofLp) i = A i i; simp [Matrix.mulVec, dotProduct]
  rw [← htr_e, LinearMap.trace_eq_sum_inner L b]
  exact Finset.sum_congr rfl fun i _ ↦ (hsv_eq i).trans (hb_in i).symm

open scoped Matrix.Norms.Frobenius in
/-- **PSD Eckart–Young tail-to-trace inequality**: for any real positive semidefinite `n × n`
matrix `A` and `1 ≤ k`, `(toEuclideanLin A).singularValues k ≤ A.trace / k` and
`‖A - A.truncatedSVD k‖_F ^ 2 ≤ A.trace ^ 2 / k`. -/
theorem PosSemidef.frobenius_norm_sub_truncatedSVD_sq_le_trace_sq_div
    {n k : ℕ} (hk : 1 ≤ k) {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef) :
    (toEuclideanLin A).singularValues k ≤ A.trace / (k : ℝ) ∧
      ‖A - A.truncatedSVD k‖ ^ 2 ≤ A.trace ^ 2 / (k : ℝ) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  let σ := (toEuclideanLin A).singularValues
  have hσ_le : σ k ≤ A.trace / (k : ℝ) := by
    by_cases hkn : k < n
    · have htop : (k : ℝ) * σ k ≤ ∑ i : Fin n, σ i := by
        calc (k : ℝ) * σ k
            = ∑ _i ∈ Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < k), σ k := by
              rw [Finset.sum_const, Fin.card_filter_val_lt, min_eq_right hkn.le, nsmul_eq_mul]
          _ ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < k), σ i := Finset.sum_le_sum
              fun i hi ↦ (toEuclideanLin A).singularValues_antitone (Finset.mem_filter.mp hi).2.le
          _ ≤ ∑ i : Fin n, σ i := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun i _ _ ↦ (toEuclideanLin A).singularValues_nonneg i
      rw [hA.sum_singularValues_eq_trace] at htop; exact (le_div_iff₀' hk_pos).mpr htop
    · rw [(toEuclideanLin A).singularValues_of_finrank_le_right (by simp; omega)]
      exact div_nonneg hA.trace_nonneg hk_pos.le
  refine ⟨hσ_le, ?_⟩; rw [frobenius_norm_sub_truncatedSVD_sq]
  let N := min (Fintype.card (Fin n)) (Fintype.card (Fin n))
  have hsum_N : ∑ j : Fin N, σ j = A.trace := by
    rw [← hA.sum_singularValues_eq_trace]
    exact Fintype.sum_equiv (finCongr (by simp [N])) (fun j ↦ σ j) (fun j ↦ σ j) fun _ ↦ rfl
  calc ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ k ≤ (j : ℕ)), σ j ^ 2
      ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ k ≤ (j : ℕ)), (A.trace / k) * σ j :=
        Finset.sum_le_sum fun j hj ↦ by
          rw [sq]; exact mul_le_mul_of_nonneg_right (((toEuclideanLin A).singularValues_antitone
            (Finset.mem_filter.mp hj).2).trans hσ_le) ((toEuclideanLin A).singularValues_nonneg j)
    _ ≤ (A.trace / k) * ∑ j : Fin N, σ j := by
        rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun j _ _ ↦
            (toEuclideanLin A).singularValues_nonneg j) (div_nonneg hA.trace_nonneg hk_pos.le)
    _ = A.trace ^ 2 / k := by rw [hsum_N]; ring

open scoped Matrix.Norms.Frobenius in
/-- **Sub-gamma Kronecker trace-rate bound for PSD randomized range finding**:
for any real positive semidefinite `A : Matrix (Fin n) (Fin n) ℝ`, `1 ≤ k`, `k ≤ p`,
`4 ≤ p`, `0 < δ < 1`, and `Real.log (4 / δ) ≤ k`, under `Ω ~ stdGaussianMatrix n (k + p)`,
`P(‖(I - P_{A Ω}) A‖_F > 11 * A.trace / √k) ≤ δ / 2`. -/
theorem PosSemidef.measureReal_frobenius_complRangeProjector_mul_gt_le_trace_div_sqrt
    {n k p : ℕ} (hk : 1 ≤ k) (hkp : k ≤ p) (hp : 4 ≤ p)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (huk : Real.log (4 / δ) ≤ (k : ℝ)) :
    (stdGaussianMatrix n (k + p)).real
        {Ω : Matrix (Fin n) (Fin (k + p)) ℝ |
          11 * A.trace / √(k : ℝ) < ‖(A * Ω).complRangeProjector * A‖} ≤ δ / 2 := by
  set u : ℝ := Real.log (4 / δ); have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hu_pos : 0 < u := Real.log_pos (by rw [one_lt_div hδ0]; linarith)
  have hexp_u : Real.exp (-u) = δ / 4 := by
    rw [Real.exp_neg, Real.exp_log (div_pos (by norm_num) hδ0), inv_div]
  obtain ⟨hσk_le, htail_le⟩ := hA.frobenius_norm_sub_truncatedSVD_sq_le_trace_sq_div hk
  obtain ⟨hE_meas, hEc_le⟩ :=
    measureReal_wishart_trace_inv_gt_le hk hp (Real.one_le_exp zero_le_one)
  have hEc_δ : (stdGaussianMatrix k (k + p)).real
      {Ω₁ : Matrix (Fin k) (Fin (k + p)) ℝ | (Ω₁ * Ω₁ᵀ).PosDef ∧
        √((Ω₁ * Ω₁ᵀ)⁻¹).trace ≤ Real.exp 1 * √(3 * (k : ℝ) / ((p : ℝ) + 1))}ᶜ ≤ δ / 4 := by
    refine hEc_le.trans ?_
    rw [show (Real.exp 1) ^ (-(p : ℝ)) = Real.exp (-(p : ℝ)) by rw [← Real.exp_mul, one_mul],
      ← hexp_u]
    exact Real.exp_le_exp.mpr (by linarith [huk.trans (Nat.cast_le.mpr hkp)])
  set c : ℝ := 11 * A.trace / √(k : ℝ)
  refine (measureReal_frobenius_complRangeProjector_mul_gt_le_of_fiber A hE_meas
    (div_nonneg (mul_nonneg (by norm_num) hA.trace_nonneg) (Real.sqrt_nonneg _))
    (p₁ := δ / 4) (p₂ := δ / 4) (by positivity) (by positivity) hEc_δ
    fun {s' r'} D₂ hD₂_off hD₂_frob hD₂_diag Ω₁ ⟨hpd, htr_le⟩ ↦ ?_).trans_eq (by ring)
  rw [measureReal_frobenius_mul_pinv_fiber_eq_kronecker D₂ hD₂_off hpd c]
  have htr_inv : (Ω₁ * Ω₁ᵀ)⁻¹.trace ≤ 3 * Real.exp 1 ^ 2 := by
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) htr_le 2
    rw [Real.sq_sqrt hpd.inv.posSemidef.trace_nonneg, mul_pow, Real.sq_sqrt (by positivity)] at hsq
    have hkp1 : (k : ℝ) / ((p : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; exact_mod_cast le_trans hkp (Nat.le_succ p)
    exact hsq.trans ((by ring : Real.exp 1 ^ 2 * (3 * (k : ℝ) / ((p : ℝ) + 1)) =
      (3 * Real.exp 1 ^ 2) * ((k : ℝ) / ((p : ℝ) + 1))) ▸
        (mul_le_mul_of_nonneg_left hkp1 (by positivity)).trans_eq (mul_one _))
  let d : Fin r' → ℝ := fun b ↦ if hb : (b : ℕ) < s' then (D₂ ⟨b.val, hb⟩ b) ^ 2 else 0
  have hd_nn (b : Fin r') : 0 ≤ d b := by dsimp [d]; split_ifs <;> positivity
  have hd_sum : ∑ b : Fin r', d b = ‖D₂‖ ^ 2 := by
    rw [frobenius_norm_sq_eq_trace_transpose_mul_self,
      svd_tail_transpose_mul_self_eq_diagonal D₂ hD₂_off, Matrix.trace_diagonal]
  have hd_le_σk (b : Fin r') : d b ≤ (A.trace / (k : ℝ)) ^ 2 := by
    dsimp [d]; split_ifs with hb
    · have hdiag := hD₂_diag ⟨b.val, Nat.lt_min.mpr ⟨hb, b.isLt⟩⟩
      exact pow_le_pow_left₀ (by rw [hdiag]; exact (toEuclideanLin A).singularValues_nonneg _)
        ((hdiag.trans_le ((toEuclideanLin A).singularValues_antitone
          (Nat.le_add_right k b.val))).trans hσk_le) 2
    · positivity
  exact measureReal_inner_diagonal_kronecker_gt_stdGaussian_le hd_nn hd_sum hk_pos hu_pos huk
    hexp_u hd_le_σk (hD₂_frob.trans_le htail_le) hpd.inv.posSemidef htr_inv

open scoped Matrix.Norms.Frobenius in
/-- **High-probability PSD randomized range-finder Frobenius trace-rate bound**:
under `1 ≤ k`, `k ≤ p`, `4 ≤ p`, `0 < δ < 1`, and `Real.log (4 / δ) ≤ k`,
`1 - δ / 2 ≤ P(‖(I - P_{A Ω}) A‖_F ≤ 11 * A.trace / √k)`. -/
theorem PosSemidef.measureReal_frobenius_complRangeProjector_mul_le_ge_trace_div_sqrt
    {n k p : ℕ} (hk : 1 ≤ k) (hkp : k ≤ p) (hp : 4 ≤ p)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (huk : Real.log (4 / δ) ≤ (k : ℝ)) :
    1 - δ / 2 ≤ (stdGaussianMatrix n (k + p)).real
        {Ω : Matrix (Fin n) (Fin (k + p)) ℝ |
          ‖(A * Ω).complRangeProjector * A‖ ≤ 11 * A.trace / √(k : ℝ)} := by
  have hms : MeasurableSet {Ω : Matrix (Fin n) (Fin (k + p)) ℝ |
      11 * A.trace / √(k : ℝ) < ‖(A * Ω).complRangeProjector * A‖} :=
    measurableSet_lt measurable_const (measurable_frobenius_complRangeProjector_mul A)
  rw [show {Ω : Matrix (Fin n) (Fin (k + p)) ℝ |
        ‖(A * Ω).complRangeProjector * A‖ ≤ 11 * A.trace / √(k : ℝ)} =
      {Ω | 11 * A.trace / √(k : ℝ) < ‖(A * Ω).complRangeProjector * A‖}ᶜ from by
        ext Ω; simp [not_lt], probReal_compl_eq_one_sub hms]
  linarith [hA.measureReal_frobenius_complRangeProjector_mul_gt_le_trace_div_sqrt
    hk hkp hp hδ0 hδ1 huk]

section HMTSplitTail

open scoped Matrix.Norms.Frobenius in
private lemma frobenius_norm_mul_le_l2_opNorm_mul {s r k : Type*} [Fintype s] [Fintype r]
    [DecidableEq r] [Fintype k] (A : Matrix s r ℝ) (B : Matrix r k ℝ) :
    ‖A * B‖ ≤ (open scoped Matrix.Norms.L2Operator in ‖A‖) * ‖B‖ := by
  let opA : ℝ := open scoped Matrix.Norms.L2Operator in ‖A‖
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg
    A.toEuclideanLin.toContinuousLinearMap) (norm_nonneg _))).mp ?_
  have hcol (j : k) : ∑ i : s, (A * B) i j ^ 2 ≤ opA ^ 2 * ∑ a : r, B a j ^ 2 := by
    let v : EuclideanSpace ℝ r := WithLp.toLp 2 fun a ↦ B a j
    have hAv : ‖A.toEuclideanLin v‖ ^ 2 = ∑ i : s, (A * B) i j ^ 2 := by
      simp [EuclideanSpace.norm_sq_eq, toLpLin_apply, v, Matrix.mul_apply, mulVec, dotProduct]
    have hv : ‖v‖ ^ 2 = ∑ a : r, B a j ^ 2 := by simp [EuclideanSpace.norm_sq_eq, v]
    rw [← hAv, ← hv, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (A.toEuclideanLin.toContinuousLinearMap.le_opNorm v) 2
  rw [mul_pow, ← real_inner_self_eq_norm_sq (A * B), Matrix.frobenius_real_inner_eq_sum_mul,
    ← real_inner_self_eq_norm_sq B, Matrix.frobenius_real_inner_eq_sum_mul]
  simp_rw [← sq]; rw [Finset.sum_comm, Finset.mul_sum]
  exact (Finset.sum_le_sum fun j _ ↦ hcol j).trans_eq (by
    dsimp only [opA]; rw [← Finset.mul_sum, Finset.sum_comm, Finset.mul_sum]; rfl)

open scoped Matrix.Norms.Frobenius in
private lemma frobenius_norm_mul_le_mul_l2_opNorm {s r k : Type*} [Fintype s]
    [Fintype r] [Fintype k] [DecidableEq k] (A : Matrix s r ℝ) (B : Matrix r k ℝ) :
    ‖A * B‖ ≤ ‖A‖ * (open scoped Matrix.Norms.L2Operator in ‖B‖) := by
  classical
  have hB : (open scoped Matrix.Norms.L2Operator in ‖Bᵀ‖) =
      (open scoped Matrix.Norms.L2Operator in ‖B‖) := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using Matrix.l2_opNorm_conjTranspose B
  rw [← Matrix.frobenius_norm_transpose (A * B), Matrix.transpose_mul,
    ← Matrix.frobenius_norm_transpose A, ← hB, mul_comm ‖Aᵀ‖]
  exact frobenius_norm_mul_le_l2_opNorm_mul Bᵀ Aᵀ

open scoped Matrix.Norms.Frobenius in
private lemma lipschitzWith_frobenius_mul_mul {s r k : ℕ}
    (T : Matrix (Fin s) (Fin r) ℝ) (S : Matrix (Fin k) (Fin k) ℝ) :
    LipschitzWith (⟨‖T.toEuclideanLin.toContinuousLinearMap‖ *
        ‖S.toEuclideanLin.toContinuousLinearMap‖, by positivity⟩ : ℝ≥0)
      (fun x : EuclideanSpace ℝ (Fin r × Fin k) ↦
        ‖T * (Matrix.of fun i j ↦ x.ofLp (i, j)) * S‖) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  let X : Matrix (Fin r) (Fin k) ℝ := Matrix.of fun i j ↦ x.ofLp (i, j)
  let Y : Matrix (Fin r) (Fin k) ℝ := Matrix.of fun i j ↦ y.ofLp (i, j)
  have hfrob : ‖X - Y‖ = dist x y := by
    rw [dist_eq_norm, EuclideanSpace.norm_eq, frobenius_norm_def, ← Real.sqrt_eq_rpow,
      Fintype.sum_prod_type]; congr 1; simp_rw [Real.rpow_two]; rfl
  have hT : (open scoped Matrix.Norms.L2Operator in ‖T‖) =
      ‖T.toEuclideanLin.toContinuousLinearMap‖ := rfl
  have hS : (open scoped Matrix.Norms.L2Operator in ‖S‖) =
      ‖S.toEuclideanLin.toContinuousLinearMap‖ := rfl
  rw [Real.dist_eq]
  calc |‖T * X * S‖ - ‖T * Y * S‖|
      ≤ ‖T * X * S - T * Y * S‖ := abs_norm_sub_norm_le _ _
    _ = ‖T * (X - Y) * S‖ := by rw [← Matrix.sub_mul, ← Matrix.mul_sub]
    _ ≤ (open scoped Matrix.Norms.L2Operator in ‖T‖) * ‖(X - Y) * S‖ := by
        rw [Matrix.mul_assoc]; exact frobenius_norm_mul_le_l2_opNorm_mul T ((X - Y) * S)
    _ ≤ (open scoped Matrix.Norms.L2Operator in ‖T‖) *
          (‖X - Y‖ * (open scoped Matrix.Norms.L2Operator in ‖S‖)) :=
        mul_le_mul_of_nonneg_left (frobenius_norm_mul_le_mul_l2_opNorm (X - Y) S)
          (by rw [hT]; exact norm_nonneg _)
    _ = (‖T.toEuclideanLin.toContinuousLinearMap‖ *
          ‖S.toEuclideanLin.toContinuousLinearMap‖) * dist x y := by rw [hfrob, hT, hS]; ring

open scoped Matrix.Norms.Frobenius in
private lemma measureReal_frobenius_mul_mul_stdGaussianMatrix_gt_le {s r k : ℕ}
    (T : Matrix (Fin s) (Fin r) ℝ) (S : Matrix (Fin k) (Fin k) ℝ) {u : ℝ} (hu : 0 ≤ u) :
    (stdGaussianMatrix r k).real {G : Matrix (Fin r) (Fin k) ℝ |
        Real.sqrt (Sᵀ * S).trace * ‖T‖ + u * ‖S.toEuclideanLin.toContinuousLinearMap‖ *
          ‖T.toEuclideanLin.toContinuousLinearMap‖ < ‖T * G * S‖} ≤
      Real.exp (-u ^ 2 / 2) := by
  let tOp := ‖T.toEuclideanLin.toContinuousLinearMap‖
  let sOp := ‖S.toEuclideanLin.toContinuousLinearMap‖
  let K : ℝ≥0 := ⟨tOp * sOp, by positivity⟩
  let g : EuclideanSpace ℝ (Fin r × Fin k) → ℝ :=
    fun x ↦ ‖T * (Matrix.of fun i j ↦ x.ofLp (i, j)) * S‖
  have hlip : LipschitzWith K g := lipschitzWith_frobenius_mul_mul T S
  have hStr_nn : 0 ≤ (Sᵀ * S).trace := frobenius_norm_sq_eq_trace_transpose_mul_self S ▸ sq_nonneg _
  set τ : ℝ := Real.sqrt (Sᵀ * S).trace * ‖T‖ + u * sOp * tOp
  by_cases hK : (K : ℝ) = 0
  · have hzero (G : Matrix (Fin r) (Fin k) ℝ) : ‖T * G * S‖ = 0 := by
      have h1 : ‖T * G * S‖ ≤ (K : ℝ) * ‖G‖ := by
        rw [Matrix.mul_assoc]
        exact (frobenius_norm_mul_le_l2_opNorm_mul T _).trans ((mul_le_mul_of_nonneg_left
          (frobenius_norm_mul_le_mul_l2_opNorm G S) (norm_nonneg _)).trans_eq
            (by change tOp * (‖G‖ * sOp) = tOp * sOp * ‖G‖; ring))
      exact le_antisymm (h1.trans_eq (by rw [hK, zero_mul])) (norm_nonneg _)
    rw [show {G : Matrix (Fin r) (Fin k) ℝ | τ < ‖T * G * S‖} = ∅ from by
      ext G; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt, hzero G]
      dsimp only [τ, tOp, sOp]; positivity, measureReal_empty]; exact (Real.exp_pos _).le
  · have hKpos : 0 < (K : ℝ) := lt_of_le_of_ne K.coe_nonneg (Ne.symm hK)
    have hmp := measurePreserving_toEuclidean_stdGaussianMatrix r k
    obtain ⟨hint_sq, heq_sq⟩ := integrable_and_integral_frobenius_mul_mul_sq_stdGaussianMatrix T S
    let fE := fun G : Matrix (Fin r) (Fin k) ℝ ↦ WithLp.toLp 2 fun q : Fin r × Fin k ↦ G q.1 q.2
    have hcont_G : Continuous (fun G : Matrix (Fin r) (Fin k) ℝ ↦ ‖T * G * S‖) :=
      (continuous_frobenius_norm (m := Fin s) (n := Fin k)).comp
        ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const)
    have hv := variance_nonneg (fun G : Matrix (Fin r) (Fin k) ℝ ↦ ‖T * G * S‖)
      (stdGaussianMatrix r k)
    rw [variance_eq_sub ((memLp_two_iff_integrable_sq_norm hcont_G.aestronglyMeasurable).mpr
      (hint_sq.congr (ae_of_all _ fun _ ↦ by
        dsimp only; rw [Real.norm_of_nonneg (norm_nonneg _)])))] at hv
    simp only [Pi.pow_apply] at hv
    have hmean_le : ∫ y, g y ∂stdGaussian (EuclideanSpace ℝ (Fin r × Fin k)) ≤
        Real.sqrt (Sᵀ * S).trace * ‖T‖ := by
      rw [← hmp.map_eq,
        integral_map hmp.measurable.aemeasurable hlip.continuous.aestronglyMeasurable]
      change ∫ G, ‖T * G * S‖ ∂stdGaussianMatrix r k ≤ _
      refine (sq_le_sq₀ (integral_nonneg fun _ ↦ norm_nonneg _) (by positivity)).mp ?_
      rw [mul_pow, Real.sq_sqrt hStr_nn, mul_comm (Sᵀ * S).trace]; linarith
    let E₀ := {x : EuclideanSpace ℝ (Fin r × Fin k) |
      u * (K : ℝ) ≤ g x - ∫ y, g y ∂stdGaussian (EuclideanSpace ℝ (Fin r × Fin k))}
    have hsub : {G : Matrix (Fin r) (Fin k) ℝ | τ < ‖T * G * S‖} ⊆ fE ⁻¹' E₀ :=
      fun G (hG : τ < _) ↦ by
        change u * (K : ℝ) ≤ ‖T * G * S‖ - _
        have : u * (K : ℝ) = u * sOp * tOp := by change u * (tOp * sOp) = _; ring
        linarith
    calc (stdGaussianMatrix r k).real {G | τ < ‖T * G * S‖}
        ≤ (stdGaussian (EuclideanSpace ℝ (Fin r × Fin k))).real E₀ :=
          (measureReal_mono hsub).trans_eq (by
            rw [Measure.real, Measure.real, ← Measure.map_apply hmp.measurable (measurableSet_le
              measurable_const (hlip.continuous.measurable.sub_const _)), hmp.map_eq])
      _ ≤ Real.exp (-(u * (K : ℝ)) ^ 2 / (2 * (K : ℝ) ^ 2)) :=
          measureReal_stdGaussian_sub_integral_ge_le_of_lipschitzWith hlip (mul_nonneg hu hKpos.le)
      _ = Real.exp (-u ^ 2 / 2) := by congr 1; field_simp [hKpos.ne']

private lemma measureReal_wishart_goodEvent_compl_le {k p : ℕ} (hk : 1 ≤ k) (hp : 4 ≤ p)
    {t : ℝ} (ht : 1 ≤ t) :
    let cF : ℝ := t * Real.sqrt (3 * (k : ℝ) / ((p : ℝ) + 1))
    let cOp : ℝ := t * (Real.exp 1 * Real.sqrt ((k : ℝ) + p) / ((p : ℝ) + 1))
    let E : Set (Matrix (Fin k) (Fin (k + p)) ℝ) :=
      {Ω₁ | (Ω₁ * Ω₁ᵀ).PosDef ∧ Real.sqrt ((Ω₁ * Ω₁ᵀ)⁻¹).trace ≤ cF ∧
        (Real.sqrt (wishartMinEigenvalue (gramSym Ω₁)))⁻¹ ≤ cOp}
    MeasurableSet E ∧ (stdGaussianMatrix k (k + p)).real Eᶜ ≤ 2 * t ^ (-(p : ℝ)) := by
  intro cF cOp E; have ht0 : 0 < t := zero_lt_one.trans_le ht
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hcOp_pos : 0 < cOp := by dsimp only [cOp]; positivity
  obtain ⟨hE1_meas, hE1c_le⟩ := measureReal_wishart_trace_inv_gt_le hk hp ht
  let S_op : Set (SymMat k) := {W | (W : Matrix (Fin k) (Fin k) ℝ).PosDef ∧
    wishartMinEigenvalue W < (((p : ℝ) + 1) / (t * Real.exp 1 * Real.sqrt ((k : ℝ) + p))) ^ 2}
  refine ⟨(show E = {Ω₁ | (Ω₁ * Ω₁ᵀ).PosDef ∧ Real.sqrt ((Ω₁ * Ω₁ᵀ)⁻¹).trace ≤ cF} ∩
      gramSym ⁻¹' {W : SymMat k | (Real.sqrt (wishartMinEigenvalue W))⁻¹ ≤ cOp} from by
        ext; simp [E, and_assoc]) ▸ hE1_meas.inter ((measurableSet_le
      (measurable_wishartMinEigenvalue k).sqrt.inv measurable_const).preimage
      (measurable_gramSym k (k + p))), ?_⟩
  have hcompl_sub : Eᶜ ⊆ {Ω₁ : Matrix (Fin k) (Fin (k + p)) ℝ |
        (Ω₁ * Ω₁ᵀ).PosDef ∧ Real.sqrt ((Ω₁ * Ω₁ᵀ)⁻¹).trace ≤ cF}ᶜ ∪ gramSym ⁻¹' S_op :=
    fun Ω₁ hΩ₁ ↦ by
      by_cases h1 : (Ω₁ * Ω₁ᵀ).PosDef ∧ Real.sqrt ((Ω₁ * Ω₁ᵀ)⁻¹).trace ≤ cF
      · have hpd_g : (gramSym Ω₁ : Matrix (Fin k) (Fin k) ℝ).PosDef := (coe_gramSym Ω₁).symm ▸ h1.1
        right; refine ⟨hpd_g, ?_⟩; obtain ⟨k', hk'⟩ := Nat.exists_eq_add_of_le' hk; subst hk'
        have hmin_pos := wishartMinEigenvalue_pos hpd_g
        have hsq := pow_lt_pow_left₀ ((lt_inv_comm₀ hcOp_pos
          (Real.sqrt_pos.mpr hmin_pos)).mp (lt_of_not_ge fun h ↦ hΩ₁ ⟨h1.1, h1.2, h⟩))
          (Real.sqrt_nonneg _) two_ne_zero
        rw [Real.sq_sqrt hmin_pos.le] at hsq
        rwa [show cOp⁻¹ = ((p : ℝ) + 1) / (t * Real.exp 1 * Real.sqrt ((k' + 1 : ℕ) + p)) from by
          simp only [cOp]; field_simp [ht0.ne', (Real.exp_pos 1).ne',
            (Real.sqrt_pos.mpr (by push_cast; positivity : (0 : ℝ) < (k' + 1 : ℕ) + p)).ne']] at hsq
      · exact Or.inl h1
  have hmap := map_gramSym_stdGaussianMatrix_eq_nonsingularWishartMeasure (k := k) (n := k + p)
    (Nat.le_add_right k p)
  rw [show ((k + p : ℕ) : ℝ) = (k : ℝ) + p by push_cast; ring] at hmap
  have hS_op_meas : MeasurableSet S_op := by
    dsimp only [S_op]; rw [Set.ofPred_and]
    exact (isOpen_posDefMatrix k).measurableSet.inter
      (measurableSet_lt (measurable_wishartMinEigenvalue k) measurable_const)
  have hB_op_le : (stdGaussianMatrix k (k + p)).real (gramSym ⁻¹' S_op) ≤ t ^ (-(p : ℝ)) := by
    rw [Measure.real, ← Measure.map_apply (measurable_gramSym k (k + p)) hS_op_meas, hmap]
    exact (measureReal_minEigenvalue_lt_nonsingularWishartMeasure (p := p) hk ht0).trans
      (Real.rpow_le_rpow_of_exponent_le ht (by linarith))
  exact (measureReal_mono hcompl_sub).trans ((measureReal_union_le _ _).trans (by linarith))

private lemma l2_opNorm_svd_tail_le {m n k s r : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (D₂ : Matrix (Fin s) (Fin r) ℝ)
    (hD₂_off : ∀ (i : Fin s) (j : Fin r), (i : ℕ) ≠ (j : ℕ) → D₂ i j = 0)
    (hD₂_diag : ∀ i : Fin (min s r), D₂ ⟨i, lt_of_lt_of_le i.isLt (min_le_left s r)⟩
      ⟨i, lt_of_lt_of_le i.isLt (min_le_right s r)⟩ = (toEuclideanLin A).singularValues (k + i)) :
    ‖D₂.toEuclideanLin.toContinuousLinearMap‖ ≤ (toEuclideanLin A).singularValues k := by
  let c : ℝ := (toEuclideanLin A).singularValues k
  refine ContinuousLinearMap.opNorm_le_bound _ ((toEuclideanLin A).singularValues_nonneg k)
    fun v ↦ (sq_le_sq₀ (norm_nonneg _) (mul_nonneg
      ((toEuclideanLin A).singularValues_nonneg k) (norm_nonneg v))).mp ?_
  rw [EuclideanSpace.real_norm_sq_eq, mul_pow, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
  have hrow (a : Fin s) : (D₂.toEuclideanLin v a) ^ 2 ≤
      if h : (a : ℕ) < r then c ^ 2 * v.ofLp ⟨a.val, h⟩ ^ 2 else 0 := by
    change (∑ b : Fin r, D₂ a b * v.ofLp b) ^ 2 ≤ _; by_cases ha : (a : ℕ) < r
    · rw [dite_eq_left ha, Finset.sum_eq_single ⟨a.val, ha⟩
        (fun b _ hb ↦ by simp [hD₂_off a b (fun h ↦ hb (Fin.ext h.symm))])
        (fun h ↦ absurd (Finset.mem_univ _) h), mul_pow]
      have hdiag := hD₂_diag ⟨a.val, Nat.lt_min.mpr ⟨a.isLt, ha⟩⟩
      refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ?_ ?_ 2) (sq_nonneg _)
      · rw [hdiag]; exact (toEuclideanLin A).singularValues_nonneg _
      · exact hdiag.symm ▸ (toEuclideanLin A).singularValues_antitone (Nat.le_add_right k a.val)
    · rw [dite_eq_right ha, Finset.sum_eq_zero fun b _ ↦ by simp [hD₂_off a b (by omega)],
        zero_pow two_ne_zero]
  calc ∑ a : Fin s, (D₂.toEuclideanLin v a) ^ 2
      ≤ ∑ a : Fin s, if h : (a : ℕ) < r then c ^ 2 * v.ofLp ⟨a.val, h⟩ ^ 2 else 0 :=
        Finset.sum_le_sum fun a _ ↦ hrow a
    _ = ∑ b ∈ Finset.univ.filter (fun b : Fin r ↦ (b : ℕ) < s), c ^ 2 * v.ofLp b ^ 2 := by
        rw [← Finset.sum_filter_of_ne fun a _ hne ↦ by by_contra h; exact hne (dite_eq_right h)]
        exact Finset.sum_bij (fun a ha ↦ ⟨a.val, (Finset.mem_filter.mp ha).2⟩)
          (fun a _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.isLt⟩)
          (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
          (fun b hb ↦ ⟨⟨b.val, (Finset.mem_filter.mp hb).2⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.isLt⟩, rfl⟩)
          (fun a ha ↦ by simp [(Finset.mem_filter.mp ha).2])
    _ ≤ ∑ b : Fin r, c ^ 2 * v.ofLp b ^ 2 := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset _ _) fun _ _ _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)

open scoped Matrix.Norms.Frobenius in
/-- **Halko–Martinsson–Tropp split Frobenius deviation tail bound**: for `k : ℕ`, `4 ≤ p`,
`1 ≤ t`, `0 ≤ u`, and `A : Matrix (Fin m) (Fin n) ℝ`, under `Ω ~ stdGaussianMatrix n (k + p)`,
`P(‖(A * Ω).complRangeProjector * A‖_F > (1 + t √(3k/(p+1))) ‖A - A_k‖_F +
  u t (e √(k+p)/(p+1)) σ_k) ≤ 2 t ^ (-p) + exp (-u ^ 2 / 2)`. -/
theorem measureReal_frobenius_complRangeProjector_mul_gt_le_hmt_split
    {m n k p : ℕ} (hp : 4 ≤ p) (A : Matrix (Fin m) (Fin n) ℝ)
    {t u : ℝ} (ht : 1 ≤ t) (hu : 0 ≤ u) :
    (stdGaussianMatrix n (k + p)).real
        {Ω : Matrix (Fin n) (Fin (k + p)) ℝ |
          (1 + t * Real.sqrt (3 * (k : ℝ) / ((p : ℝ) + 1))) * ‖A - A.truncatedSVD k‖ +
              u * t * (Real.exp 1 * Real.sqrt ((k : ℝ) + p) / ((p : ℝ) + 1)) *
                (toEuclideanLin A).singularValues k <
            ‖(A * Ω).complRangeProjector * A‖} ≤
      2 * t ^ (-(p : ℝ)) + Real.exp (-u ^ 2 / 2) := by
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  set cF : ℝ := t * Real.sqrt (3 * (k : ℝ) / ((p : ℝ) + 1))
  set cOp : ℝ := t * (Real.exp 1 * Real.sqrt ((k : ℝ) + p) / ((p : ℝ) + 1))
  have hcOp_nn : 0 ≤ cOp := by dsimp only [cOp]; positivity
  set τ : ℝ := (1 + cF) * ‖A - A.truncatedSVD k‖ + u * cOp * (toEuclideanLin A).singularValues k
  have hτ_eq : (1 + cF) * ‖A - A.truncatedSVD k‖ + u * t * (Real.exp 1 * Real.sqrt ((k : ℝ) + p) /
      ((p : ℝ) + 1)) * (toEuclideanLin A).singularValues k = τ := by dsimp only [τ, cOp]; ring
  rw [show {Ω : Matrix (Fin n) (Fin (k + p)) ℝ | (1 + cF) * ‖A - A.truncatedSVD k‖ +
      u * t * (Real.exp 1 * Real.sqrt ((k : ℝ) + p) / ((p : ℝ) + 1)) *
        (toEuclideanLin A).singularValues k < ‖(A * Ω).complRangeProjector * A‖} =
      {Ω | τ < ‖(A * Ω).complRangeProjector * A‖} from by
    ext Ω; simp only [Set.mem_ofPred_eq, hτ_eq]]
  by_cases hk0 : k = 0
  · subst hk0
    have hempty : {Ω : Matrix (Fin n) (Fin (0 + p)) ℝ |
        τ < ‖(A * Ω).complRangeProjector * A‖} = ∅ := by
      ext Ω; simp only [τ, show cF = 0 by simp [cF], Set.mem_ofPred_eq,
        Set.mem_empty_iff_false, iff_false, not_lt, add_zero, one_mul, truncatedSVD_zero, sub_zero]
      linarith [frobenius_complRangeProjector_mul_le A Ω,
        mul_nonneg (mul_nonneg hu hcOp_nn) ((toEuclideanLin A).singularValues_nonneg 0)]
    rw [hempty, measureReal_empty]; positivity
  have hk : 1 ≤ k := Nat.pos_of_ne_zero hk0
  obtain ⟨hE_meas, hEc_le⟩ := measureReal_wishart_goodEvent_compl_le hk hp ht
  refine measureReal_frobenius_complRangeProjector_mul_gt_le_of_fiber A hE_meas
    (add_nonneg (mul_nonneg (by dsimp only [cF]; positivity) (norm_nonneg _))
      (mul_nonneg (mul_nonneg hu hcOp_nn) ((toEuclideanLin A).singularValues_nonneg k)))
    (by positivity) (Real.exp_nonneg _) hEc_le
    fun {s' r'} D₂ hD₂_off hD₂_frob hD₂_diag Ω₁ ⟨hpd, hF_le, hop_le⟩ ↦ ?_
  have hD₂_norm : ‖D₂‖ = ‖A - A.truncatedSVD k‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hD₂_frob
  let S : Matrix (Fin k) (Fin k) ℝ := CFC.sqrt (Ω₁ * Ω₁ᵀ)⁻¹
  have hS_symm : Sᵀ = S := by simpa only [conjTranspose_eq_transpose_of_trivial] using
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (Ω₁ * Ω₁ᵀ)⁻¹)).isHermitian.eq
  have hS_tr : Real.sqrt (Sᵀ * S).trace ≤ cF := by
    rw [hS_symm, CFC.sqrt_mul_sqrt_self _ hpd.inv.posSemidef.nonneg]; exact hF_le
  have hS_op : ‖S.toEuclideanLin.toContinuousLinearMap‖ ≤ cOp := by
    have h := l2_opNorm_cfcSqrt_inv_eq hk (by rw [coe_gramSym]; exact hpd :
      (gramSym Ω₁ : Matrix (Fin k) (Fin k) ℝ).PosDef)
    rw [coe_gramSym] at h; exact h.le.trans hop_le
  set τ_tail : ℝ := cF * ‖D₂‖ + u * cOp * (toEuclideanLin A).singularValues k
  let U : Set (Matrix (Fin s') (Fin k) ℝ) := {M | τ_tail < ‖M‖}
  have hU_meas : MeasurableSet U := measurableSet_lt measurable_const (continuous_frobenius_norm
    (m := Fin s') (n := Fin k)).measurable
  have hm {d : ℕ} (M : Matrix (Fin d) (Fin k) ℝ) :
      Measurable (fun X : Matrix (Fin r') (Fin d) ℝ ↦ D₂ * X * M) :=
    ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).measurable
  have hthr_le : Real.sqrt (Sᵀ * S).trace * ‖D₂‖ + u * ‖S.toEuclideanLin.toContinuousLinearMap‖ *
      ‖D₂.toEuclideanLin.toContinuousLinearMap‖ ≤ τ_tail :=
    add_le_add (mul_le_mul_of_nonneg_right hS_tr (norm_nonneg _)) (mul_le_mul
      (mul_le_mul_of_nonneg_left hS_op hu) (l2_opNorm_svd_tail_le A D₂ hD₂_off hD₂_diag)
      (norm_nonneg _) (mul_nonneg hu hcOp_nn))
  have hsub : {Ω₂ : Matrix (Fin r') (Fin (k + p)) ℝ | τ ^ 2 < ‖D₂‖ ^ 2 + ‖D₂ * Ω₂ * Ω₁.pinv‖ ^ 2} ⊆
      (fun Ω₂ ↦ D₂ * Ω₂ * Ω₁.pinv) ⁻¹' U := fun Ω₂ (hΩ₂ : τ ^ 2 < _) ↦ by
    have hadd_sq : ‖D₂‖ ^ 2 + ‖D₂ * Ω₂ * Ω₁.pinv‖ ^ 2 ≤ (‖D₂‖ + ‖D₂ * Ω₂ * Ω₁.pinv‖) ^ 2 := by
      rw [add_sq]; nlinarith [norm_nonneg D₂, norm_nonneg (D₂ * Ω₂ * Ω₁.pinv)]
    have hlt := lt_of_pow_lt_pow_left₀ 2 (by positivity) (hΩ₂.trans_le hadd_sq)
    have hτ_eq : τ = ‖D₂‖ + τ_tail := by dsimp only [τ, τ_tail]; rw [hD₂_norm]; ring
    change τ_tail < ‖D₂ * Ω₂ * Ω₁.pinv‖; linarith
  calc (stdGaussianMatrix r' (k + p)).real {Ω₂ | τ ^ 2 < ‖D₂‖ ^ 2 + ‖D₂ * Ω₂ * Ω₁.pinv‖ ^ 2}
      ≤ (stdGaussianMatrix r' (k + p)).real ((fun Ω₂ ↦ D₂ * Ω₂ * Ω₁.pinv) ⁻¹' U) :=
        measureReal_mono hsub
    _ = (stdGaussianMatrix r' k).real ((fun G ↦ D₂ * G * S) ⁻¹' U) := by
        rw [Measure.real, Measure.real, ← Measure.map_apply (hm Ω₁.pinv) hU_meas,
          map_mul_mul_pinv_stdGaussianMatrix_eq_map_mul_mul_cfcSqrt D₂ hpd,
          Measure.map_apply (hm S) hU_meas]
    _ ≤ Real.exp (-u ^ 2 / 2) := (measureReal_mono fun _ hG ↦ lt_of_le_of_lt hthr_le hG).trans
        (measureReal_frobenius_mul_mul_stdGaussianMatrix_gt_le D₂ S hu)

open scoped Matrix.Norms.Frobenius in
/-- **Complementary high-probability Halko–Martinsson–Tropp split Frobenius bound**. -/
theorem measureReal_frobenius_complRangeProjector_mul_le_ge_hmt_split
    {m n k p : ℕ} (hp : 4 ≤ p) (A : Matrix (Fin m) (Fin n) ℝ)
    {t u : ℝ} (ht : 1 ≤ t) (hu : 0 ≤ u) :
    1 - 2 * t ^ (-(p : ℝ)) - Real.exp (-u ^ 2 / 2) ≤
      (stdGaussianMatrix n (k + p)).real {Ω : Matrix (Fin n) (Fin (k + p)) ℝ |
        ‖(A * Ω).complRangeProjector * A‖ ≤
          (1 + t * Real.sqrt (3 * (k : ℝ) / ((p : ℝ) + 1))) * ‖A - A.truncatedSVD k‖ +
            u * t * (Real.exp 1 * Real.sqrt ((k : ℝ) + p) / ((p : ℝ) + 1)) *
              (toEuclideanLin A).singularValues k} := by
  set thr : ℝ := (1 + t * Real.sqrt (3 * (k : ℝ) / ((p : ℝ) + 1))) * ‖A - A.truncatedSVD k‖ +
    u * t * (Real.exp 1 * Real.sqrt ((k : ℝ) + p) / ((p : ℝ) + 1)) *
      (toEuclideanLin A).singularValues k
  have hms : MeasurableSet {Ω : Matrix (Fin n) (Fin (k + p)) ℝ |
      thr < ‖(A * Ω).complRangeProjector * A‖} :=
    measurableSet_lt measurable_const (measurable_frobenius_complRangeProjector_mul (l := k + p) A)
  rw [show {Ω : Matrix (Fin n) (Fin (k + p)) ℝ | ‖(A * Ω).complRangeProjector * A‖ ≤ thr} =
      {Ω | thr < ‖(A * Ω).complRangeProjector * A‖}ᶜ from by ext; simp [not_lt],
    probReal_compl_eq_one_sub hms]
  have hgt := measureReal_frobenius_complRangeProjector_mul_gt_le_hmt_split (k := k) hp A ht hu
  change (stdGaussianMatrix n (k + p)).real {Ω | thr < ‖(A * Ω).complRangeProjector * A‖} ≤ _ at hgt
  linarith

end HMTSplitTail
end HMTFrobenius
end Matrix
