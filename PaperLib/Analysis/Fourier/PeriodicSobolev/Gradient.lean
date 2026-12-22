module

public import PaperLib.Analysis.Fourier.PeriodicSobolev.Operators

import Mathlib.MeasureTheory.Function.L2Space

/-!
# Periodic Partial Derivatives, $L^2$ Gradients, and Zero-Mean Gelfand Embedding

This module develops spectral coordinate partial derivatives `periodicPartialDeriv`, the
$L^2$-valued partial derivatives `periodicPartialDerivL2` and full vector gradient
`periodicGradL2`, and the closed zero-mean $L^2$ Hilbert subspace `periodicZeroMeanL2Subspace`
together with its dense contractive canonical Gelfand embedding `periodicZeroMeanToL2` and
Poincaré inequality on `UnitAddTorus (Fin d)`.

## Main declarations

* `UnitAddTorus.periodicPartialDeriv`, `UnitAddTorus.torusCosCoeff_periodicPartialDeriv`,
  `UnitAddTorus.torusSinCoeff_periodicPartialDeriv`, `UnitAddTorus.norm_periodicPartialDeriv_le`,
  `UnitAddTorus.isPeriodicZeroMean_periodicPartialDeriv`: spectral $j$-th coordinate partial
  derivative $H^{m+1}_{\mathrm{per}}([0, L]^d) \toL[\mathbb{R}] H^m_{\mathrm{per}}([0, L]^d)$.
* `UnitAddTorus.periodicPartialDerivL2`, `UnitAddTorus.periodicPartialDerivL2_def`,
  `UnitAddTorus.periodicPartialDerivL2_apply`,
  `UnitAddTorus.torusCosCoeff_periodicPartialDerivL2`,
  `UnitAddTorus.torusSinCoeff_periodicPartialDerivL2`,
  `UnitAddTorus.inner_periodicPartialDerivL2_eq_neg`,
  `UnitAddTorus.sum_inner_periodicPartialDerivL2_eq_periodicGradInner`,
  `UnitAddTorus.sum_norm_sq_periodicPartialDerivL2_eq_periodicGradEnergy`:
  $L^2$-valued coordinate partial derivatives and integration by parts.
* `UnitAddTorus.periodicGradL2`, `UnitAddTorus.periodicGradL2_def`,
  `UnitAddTorus.periodicGradL2_apply_ae`,
  `UnitAddTorus.inner_periodicGradL2_eq_periodicGradInner`,
  `UnitAddTorus.norm_sq_periodicGradL2_eq_periodicGradEnergy`,
  `UnitAddTorus.norm_periodicGradL2_le`,
  `UnitAddTorus.norm_sq_one_eq_L2_add_norm_sq_periodicGradL2`,
  `UnitAddTorus.integral_inner_periodicGradL2_eq_periodicGradInner`:
  full $L^2$-valued periodic gradient
  $\nabla : H^1_{\mathrm{per}}([0, L]^d) \toL[\mathbb{R}] L^2(\mathbb{T}^d, \mathbb{R}^d)$.
* `UnitAddTorus.periodicZeroMeanL2Subspace`, `UnitAddTorus.mem_periodicZeroMeanL2Subspace_iff`,
  `UnitAddTorus.isClosed_periodicZeroMeanL2Subspace`,
  `UnitAddTorus.instCompleteSpacePeriodicZeroMeanL2Subspace`,
  `UnitAddTorus.periodicZeroMeanToL2`, `UnitAddTorus.coe_periodicZeroMeanToL2`,
  `UnitAddTorus.periodicZeroMeanToL2_injective`, `UnitAddTorus.norm_periodicZeroMeanToL2_le`,
  `UnitAddTorus.denseRange_periodicZeroMeanToL2`, `UnitAddTorus.periodicPoincare_zeroMeanSubspace`,
  `UnitAddTorus.periodicFluctProjL2_mem_zeroMeanL2`, `UnitAddTorus.norm_periodicFluctProjL2_le`:
  closed zero-mean $L^2$ Hilbert subspace $\dot{L}^2_{\mathrm{per}}([0, L]^d)$ and dense
  contractive Gelfand embedding $\dot{H}^1_{\mathrm{per}} \hookrightarrow \dot{L}^2_{\mathrm{per}}$.
* `UnitAddTorus.exists_nontrivial_periodicGradL2_sine_mode_witness`: concrete 2D pure sine mode
  witness.

## References

* Shengbo Ma, Luhao Xue, Zhiwen Zhang, *Parametric Sensitivity of POD Reduced-Order Models for
  Semilinear Evolution Equations with Applications to G-Equations*, arXiv:2607.23212 (2026)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ENNReal InnerProductSpace NNReal

namespace UnitAddTorus

/-! ### 1. Spectral Coordinate Partial Derivatives -/

section PartialDeriv

private theorem partialDeriv_term_le {d : ℕ} (L : ℝ) (m : ℕ) (j : Fin d)
    (c s : (Fin d → ℤ) → ℝ) (k : Fin d → ℤ) :
    (1 + periodicFreqSq L k) ^ m *
        ((-(2 * Real.pi * (k j : ℝ) / L) * s k) ^ 2 +
          ((2 * Real.pi * (k j : ℝ) / L) * c k) ^ 2) ≤
      (1 + periodicFreqSq L k) ^ (m + 1) * (c k ^ 2 + s k ^ 2) := by
  have hfreq : (2 * Real.pi * (k j : ℝ) / L) ^ 2 ≤ 1 + periodicFreqSq L k := by
    have h1 : (2 * Real.pi * (k j : ℝ) / L) ^ 2 ≤ periodicFreqSq L k := by
      rw [periodicFreqSq_def]
      exact Finset.single_le_sum (f := fun i : Fin d ↦ (2 * Real.pi * (k i : ℝ) / L) ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
    linarith
  have hsq : (-(2 * Real.pi * (k j : ℝ) / L) * s k) ^ 2 +
        ((2 * Real.pi * (k j : ℝ) / L) * c k) ^ 2 =
      (2 * Real.pi * (k j : ℝ) / L) ^ 2 * (c k ^ 2 + s k ^ 2) := by ring
  rw [pow_succ _ m, hsq]
  have hw := (one_add_periodicFreqSq_pow_pos L m k).le
  calc
    (1 + periodicFreqSq L k) ^ m * ((2 * Real.pi * (k j : ℝ) / L) ^ 2 * (c k ^ 2 + s k ^ 2))
        = (1 + periodicFreqSq L k) ^ m * (2 * Real.pi * (k j : ℝ) / L) ^ 2 *
            (c k ^ 2 + s k ^ 2) := by ring
    _ ≤ (1 + periodicFreqSq L k) ^ m * (1 + periodicFreqSq L k) * (c k ^ 2 + s k ^ 2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfreq hw) (by positivity)

private def partialDerivRaw {d : ℕ} {L : ℝ} [Fact (0 < L)] (m : ℕ) (j : Fin d)
    (u : PeriodicSobolev d L (m + 1)) : PeriodicSobolev d L m :=
  PeriodicSobolev.ofRealFourierCoeffs
    (fun k ↦ -(2 * Real.pi * (k j : ℝ) / L) * torusSinCoeff u.val k)
    (fun k ↦ (2 * Real.pi * (k j : ℝ) / L) * torusCosCoeff u.val k)
    (fun k ↦ by simp only [Pi.neg_apply, Int.cast_neg, torusSinCoeff_neg]; ring)
    (fun k ↦ by simp only [Pi.neg_apply, Int.cast_neg, torusCosCoeff_neg]; ring)
    (Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (one_add_periodicFreqSq_pow_pos L m k).le (by positivity))
      (partialDeriv_term_le L m j (torusCosCoeff u.val) (torusSinCoeff u.val))
      ((memPeriodicSobolev_iff L (m + 1) u.val).1 u.mem))

private theorem torusCosCoeff_partialDerivRaw {d : ℕ} {L : ℝ} [Fact (0 < L)] {m : ℕ} (j : Fin d)
    (u : PeriodicSobolev d L (m + 1)) (k : Fin d → ℤ) :
    torusCosCoeff (partialDerivRaw m j u).val k =
      -(2 * Real.pi * (k j : ℝ) / L * torusSinCoeff u.val k) := by
  dsimp only [partialDerivRaw]; rw [PeriodicSobolev.torusCosCoeff_ofRealFourierCoeffs, neg_mul]

private theorem torusSinCoeff_partialDerivRaw {d : ℕ} {L : ℝ} [Fact (0 < L)] {m : ℕ} (j : Fin d)
    (u : PeriodicSobolev d L (m + 1)) (k : Fin d → ℤ) :
    torusSinCoeff (partialDerivRaw m j u).val k =
      2 * Real.pi * (k j : ℝ) / L * torusCosCoeff u.val k := by
  dsimp only [partialDerivRaw]; rw [PeriodicSobolev.torusSinCoeff_ofRealFourierCoeffs]

/-- Spectral $j$-th coordinate partial derivative operator
`∂_j : PeriodicSobolev d L (m + 1) →L[ℝ] PeriodicSobolev d L m`, mapping cosine/sine Fourier
coefficients `(c_k, s_k)` to `(-(2π k_j / L) s_k, (2π k_j / L) c_k)`. -/
def periodicPartialDeriv (d : ℕ) (L : ℝ) [hL : Fact (0 < L)] (m : ℕ) (j : Fin d) :
    PeriodicSobolev d L (m + 1) →L[ℝ] PeriodicSobolev d L m :=
  LinearMap.mkContinuous
    { toFun := partialDerivRaw m j
      map_add' := fun u v ↦ PeriodicSobolev.ext <|
        eq_of_torusCoeff_eq_periodic hL.out
          (fun k ↦ by
            rw [torusCosCoeff_partialDerivRaw, PeriodicSobolev.val_add, PeriodicSobolev.val_add,
              torusCosCoeff_add_periodic hL.out, torusCosCoeff_partialDerivRaw,
              torusCosCoeff_partialDerivRaw, torusSinCoeff_add_periodic hL.out]; ring)
          (fun k ↦ by
            rw [torusSinCoeff_partialDerivRaw, PeriodicSobolev.val_add, PeriodicSobolev.val_add,
              torusSinCoeff_add_periodic hL.out, torusSinCoeff_partialDerivRaw,
              torusSinCoeff_partialDerivRaw, torusCosCoeff_add_periodic hL.out]; ring)
      map_smul' := fun r u ↦ PeriodicSobolev.ext <|
        eq_of_torusCoeff_eq_periodic hL.out
          (fun k ↦ by
            rw [torusCosCoeff_partialDerivRaw, RingHom.id_apply, PeriodicSobolev.val_smul,
              PeriodicSobolev.val_smul, torusCosCoeff_smul_periodic hL.out,
              torusCosCoeff_partialDerivRaw, torusSinCoeff_smul_periodic hL.out]; ring)
          (fun k ↦ by
            rw [torusSinCoeff_partialDerivRaw, RingHom.id_apply, PeriodicSobolev.val_smul,
              PeriodicSobolev.val_smul, torusSinCoeff_smul_periodic hL.out,
              torusSinCoeff_partialDerivRaw, torusCosCoeff_smul_periodic hL.out]; ring) }
    1 fun u ↦ by
      rw [one_mul]; change ‖partialDerivRaw m j u‖ ≤ ‖u‖
      have hsq : ‖partialDerivRaw m j u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
        refine hasSum_le (fun k ↦ ?_) (PeriodicSobolev.hasSum_norm_sq _)
          (PeriodicSobolev.hasSum_norm_sq u)
        rw [torusCosCoeff_partialDerivRaw, torusSinCoeff_partialDerivRaw]
        have hle := partialDeriv_term_le L m j (torusCosCoeff u.val) (torusSinCoeff u.val) k
        calc
          L ^ d * (1 + periodicFreqSq L k) ^ m *
              ((-(2 * Real.pi * (k j : ℝ) / L * torusSinCoeff u.val k)) ^ 2 +
                (2 * Real.pi * (k j : ℝ) / L * torusCosCoeff u.val k) ^ 2)
              = L ^ d * ((1 + periodicFreqSq L k) ^ m *
                  ((-(2 * Real.pi * (k j : ℝ) / L) * torusSinCoeff u.val k) ^ 2 +
                    ((2 * Real.pi * (k j : ℝ) / L) * torusCosCoeff u.val k) ^ 2)) := by ring
          _ ≤ L ^ d * ((1 + periodicFreqSq L k) ^ (m + 1) *
                (torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2)) :=
              mul_le_mul_of_nonneg_left hle (pow_nonneg hL.out.le d)
          _ = L ^ d * (1 + periodicFreqSq L k) ^ (m + 1) *
                (torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2) := by ring
      nlinarith [norm_nonneg (partialDerivRaw m j u), norm_nonneg u]

section PartialDerivProps

variable {d : ℕ} {L : ℝ} [hL : Fact (0 < L)]

@[simp]
theorem torusCosCoeff_periodicPartialDeriv {m : ℕ} (j : Fin d)
    (u : PeriodicSobolev d L (m + 1)) (k : Fin d → ℤ) :
    torusCosCoeff (periodicPartialDeriv d L m j u).val k =
      -(2 * Real.pi * (k j : ℝ) / L * torusSinCoeff u.val k) :=
  torusCosCoeff_partialDerivRaw j u k

@[simp]
theorem torusSinCoeff_periodicPartialDeriv {m : ℕ} (j : Fin d)
    (u : PeriodicSobolev d L (m + 1)) (k : Fin d → ℤ) :
    torusSinCoeff (periodicPartialDeriv d L m j u).val k =
      2 * Real.pi * (k j : ℝ) / L * torusCosCoeff u.val k :=
  torusSinCoeff_partialDerivRaw j u k

/-- The spectral partial derivative `periodicPartialDeriv d L m j` has operator norm at most `1`
from `PeriodicSobolev d L (m + 1)` to `PeriodicSobolev d L m`. -/
theorem norm_periodicPartialDeriv_le {m : ℕ} (j : Fin d) (u : PeriodicSobolev d L (m + 1)) :
    ‖periodicPartialDeriv d L m j u‖ ≤ ‖u‖ :=
  ((periodicPartialDeriv d L m j).le_opNorm u).trans <|
    (mul_le_mul_of_nonneg_right (LinearMap.mkContinuous_norm_le _ zero_le_one _)
      (norm_nonneg u)).trans_eq (one_mul _)

/-- Every spectral partial derivative has zero spatial mean. -/
theorem isPeriodicZeroMean_periodicPartialDeriv {m : ℕ} (j : Fin d)
    (u : PeriodicSobolev d L (m + 1)) :
    IsPeriodicZeroMean (PeriodicSobolev.toL2 (periodicPartialDeriv d L m j u)) := by
  rw [isPeriodicZeroMean_iff, PeriodicSobolev.toL2_apply, torusCosCoeff_periodicPartialDeriv]; simp

end PartialDerivProps

end PartialDeriv

/-! ### 2. $L^2$-Valued Partial Derivatives and Full Periodic Gradient -/

section GradL2

/-- The $j$-th $L^2$-valued periodic partial derivative
`PeriodicSobolev d L 1 →L[ℝ] Lp ℝ 2 (periodicBoxMeasure d L)`. -/
def periodicPartialDerivL2 (d : ℕ) (L : ℝ) [Fact (0 < L)] (j : Fin d) :
    PeriodicSobolev d L 1 →L[ℝ] Lp ℝ 2 (periodicBoxMeasure d L) :=
  PeriodicSobolev.toL2.comp (periodicPartialDeriv d L 0 j)

/-- Definitional unfolding of `periodicPartialDerivL2`. -/
theorem periodicPartialDerivL2_def (d : ℕ) (L : ℝ) [Fact (0 < L)] (j : Fin d) :
    periodicPartialDerivL2 d L j = PeriodicSobolev.toL2.comp (periodicPartialDeriv d L 0 j) := by
  rfl

section PartialDerivL2Props

variable {d : ℕ} {L : ℝ} [hL : Fact (0 < L)]

@[simp]
theorem periodicPartialDerivL2_apply (j : Fin d) (u : PeriodicSobolev d L 1) :
    periodicPartialDerivL2 d L j u = PeriodicSobolev.toL2 (periodicPartialDeriv d L 0 j u) := by
  rfl

/-- Cosine Fourier coefficient formula for `periodicPartialDerivL2`. -/
theorem torusCosCoeff_periodicPartialDerivL2 (j : Fin d) (u : PeriodicSobolev d L 1)
    (k : Fin d → ℤ) :
    torusCosCoeff (periodicPartialDerivL2 d L j u) k =
      -(2 * Real.pi * (k j : ℝ) / L * torusSinCoeff u.val k) := by
  rw [periodicPartialDerivL2_apply, PeriodicSobolev.toL2_apply, torusCosCoeff_periodicPartialDeriv]

/-- Sine Fourier coefficient formula for `periodicPartialDerivL2`. -/
theorem torusSinCoeff_periodicPartialDerivL2 (j : Fin d) (u : PeriodicSobolev d L 1)
    (k : Fin d → ℤ) :
    torusSinCoeff (periodicPartialDerivL2 d L j u) k =
      2 * Real.pi * (k j : ℝ) / L * torusCosCoeff u.val k := by
  rw [periodicPartialDerivL2_apply, PeriodicSobolev.toL2_apply, torusSinCoeff_periodicPartialDeriv]

/-- Integration by parts for a single coordinate partial derivative in $L^2([0, L]^d)$:
`⟪∂_j u, toL2 v⟫_ℝ = -⟪toL2 u, ∂_j v⟫_ℝ`. -/
theorem inner_periodicPartialDerivL2_eq_neg (j : Fin d) (u v : PeriodicSobolev d L 1) :
    ⟪periodicPartialDerivL2 d L j u, PeriodicSobolev.toL2 v⟫_ℝ =
      -⟪PeriodicSobolev.toL2 u, periodicPartialDerivL2 d L j v⟫_ℝ := by
  have h1 := hasSum_inner_periodicBoxMeasure hL.out
    (periodicPartialDerivL2 d L j u) (PeriodicSobolev.toL2 v)
  have h2 := (hasSum_inner_periodicBoxMeasure hL.out
    (PeriodicSobolev.toL2 u) (periodicPartialDerivL2 d L j v)).neg
  refine h1.unique (h2.congr_fun fun k ↦ ?_)
  simp only [PeriodicSobolev.toL2_apply, torusCosCoeff_periodicPartialDerivL2,
    torusSinCoeff_periodicPartialDerivL2]
  ring

/-- Sum of coordinate $L^2$ partial-derivative inner products equals `periodicGradInner`. -/
theorem sum_inner_periodicPartialDerivL2_eq_periodicGradInner (u v : PeriodicSobolev d L 1) :
    ∑ j : Fin d, ⟪periodicPartialDerivL2 d L j u, periodicPartialDerivL2 d L j v⟫_ℝ =
      periodicGradInner d L u v := by
  have h1 := hasSum_sum (s := Finset.univ) fun j _ ↦
    hasSum_inner_periodicBoxMeasure hL.out
      (periodicPartialDerivL2 d L j u) (periodicPartialDerivL2 d L j v)
  have h2 := hasSum_periodicGradInner u v
  refine (h1.congr_fun fun k ↦ ?_).unique h2
  simp only [torusCosCoeff_periodicPartialDerivL2, torusSinCoeff_periodicPartialDerivL2,
    periodicFreqSq_def, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

omit hL in
private theorem periodicGradEnergy_eq_inner (u : PeriodicSobolev d L 1) :
    periodicGradEnergy d L u = periodicGradInner d L u u := by
  simp only [periodicGradEnergy_def, periodicGradInner_def, sq]

/-- Sum of squared $L^2$ norms of coordinate partial derivatives equals `periodicGradEnergy`. -/
theorem sum_norm_sq_periodicPartialDerivL2_eq_periodicGradEnergy (u : PeriodicSobolev d L 1) :
    ∑ j : Fin d, ‖periodicPartialDerivL2 d L j u‖ ^ 2 = periodicGradEnergy d L u := by
  rw [periodicGradEnergy_eq_inner, ← sum_inner_periodicPartialDerivL2_eq_periodicGradInner u u]
  simp only [real_inner_self_eq_norm_sq]

end PartialDerivL2Props

/-- The full $L^2$-valued periodic gradient
`∇ : PeriodicSobolev d L 1 →L[ℝ] Lp (EuclideanSpace ℝ (Fin d)) 2 (periodicBoxMeasure d L)`. -/
def periodicGradL2 (d : ℕ) (L : ℝ) [Fact (0 < L)] :
    PeriodicSobolev d L 1 →L[ℝ] Lp (EuclideanSpace ℝ (Fin d)) 2 (periodicBoxMeasure d L) :=
  ∑ j : Fin d,
    (((ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.basisFun (Fin d) ℝ j)).compLpL 2
      (periodicBoxMeasure d L)).comp (periodicPartialDerivL2 d L j)

/-- Definitional unfolding of `periodicGradL2`. -/
theorem periodicGradL2_def (d : ℕ) (L : ℝ) [Fact (0 < L)] :
    periodicGradL2 d L =
      ∑ j : Fin d,
        (((ContinuousLinearMap.id ℝ ℝ).smulRight
          (EuclideanSpace.basisFun (Fin d) ℝ j)).compLpL 2 (periodicBoxMeasure d L)).comp
          (periodicPartialDerivL2 d L j) := by
  rfl

section GradL2Props

variable {d : ℕ} {L : ℝ} [hL : Fact (0 < L)]

private theorem coeFn_finset_sum_lp {ι E : Type*} {μ : Measure (UnitAddTorus (Fin d))}
    [NormedAddCommGroup E] (s : Finset ι) (g : ι → Lp E 2 μ) :
    ((∑ i ∈ s, g i : Lp E 2 μ) : UnitAddTorus (Fin d) → E) =ᵐ[μ]
      fun x ↦ ∑ i ∈ s, g i x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero E 2 μ] with _ hx
    rw [Finset.sum_empty, Finset.sum_empty]
    exact hx
  | insert a s ha ih =>
    filter_upwards [Lp.coeFn_add (g a) (∑ i ∈ s, g i), ih] with _ hadd hih
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact hadd.trans (by rw [Pi.add_apply, hih])

private theorem periodicGradL2_ae_eq_sum (u : PeriodicSobolev d L 1) :
    ∀ᵐ z ∂periodicBoxMeasure d L,
      periodicGradL2 d L u z =
        ∑ j : Fin d, (periodicPartialDerivL2 d L j u z) • EuclideanSpace.basisFun (Fin d) ℝ j := by
  have hsum :
      (periodicGradL2 d L u : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d)) =ᵐ[
          periodicBoxMeasure d L]
        fun z ↦ ∑ j : Fin d,
          ((((ContinuousLinearMap.id ℝ ℝ).smulRight
            (EuclideanSpace.basisFun (Fin d) ℝ j)).compLpL 2 (periodicBoxMeasure d L))
              (periodicPartialDerivL2 d L j u) z) := by
    rw [periodicGradL2_def, FunLike.coe_sum, Finset.sum_apply]
    exact coeFn_finset_sum_lp Finset.univ _
  have hterm (j : Fin d) : ∀ᵐ z ∂periodicBoxMeasure d L,
      ((((ContinuousLinearMap.id ℝ ℝ).smulRight
        (EuclideanSpace.basisFun (Fin d) ℝ j)).compLpL 2 (periodicBoxMeasure d L))
          (periodicPartialDerivL2 d L j u) z) =
        (periodicPartialDerivL2 d L j u z) • EuclideanSpace.basisFun (Fin d) ℝ j :=
    (ContinuousLinearMap.coeFn_compLpL _ _).mono fun z hz ↦ by rw [hz]; rfl
  filter_upwards [hsum, ae_all_iff.2 hterm] with z hz1 hz2
  rw [hz1]; exact Finset.sum_congr rfl fun j _ ↦ hz2 j

/-- Almost-everywhere coordinate evaluation of `periodicGradL2`:
`(periodicGradL2 d L u z) j = periodicPartialDerivL2 d L j u z`. -/
theorem periodicGradL2_apply_ae (u : PeriodicSobolev d L 1) :
    ∀ᵐ z ∂periodicBoxMeasure d L,
      ∀ j : Fin d, (periodicGradL2 d L u z) j = periodicPartialDerivL2 d L j u z := by
  filter_upwards [periodicGradL2_ae_eq_sum u] with z hz j
  rw [hz, ← EuclideanSpace.basisFun_inner (Fin d) ℝ _ j, inner_sum]
  simp only [real_inner_smul_right,
    orthonormal_iff_ite.1 (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- The $L^2(\mathbb{T}^d; \mathbb{R}^d)$ inner product of `periodicGradL2` agrees with the
spectral gradient inner product `periodicGradInner`. -/
theorem inner_periodicGradL2_eq_periodicGradInner (u v : PeriodicSobolev d L 1) :
    ⟪periodicGradL2 d L u, periodicGradL2 d L v⟫_ℝ = periodicGradInner d L u v := by
  rw [L2.inner_def]
  have hae :
      (fun z ↦ ⟪periodicGradL2 d L u z, periodicGradL2 d L v z⟫_ℝ) =ᵐ[periodicBoxMeasure d L]
        fun z ↦ ∑ j : Fin d,
          (periodicPartialDerivL2 d L j u z) * (periodicPartialDerivL2 d L j v z) := by
    filter_upwards [periodicGradL2_apply_ae u, periodicGradL2_apply_ae v] with z hu hv
    rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [hu j, hv j, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [integral_congr_ae hae, integral_finsetSum Finset.univ fun j _ ↦
    (L2.integrable_inner (𝕜 := ℝ) (periodicPartialDerivL2 d L j u)
      (periodicPartialDerivL2 d L j v)).congr
      (Eventually.of_forall fun _ ↦ by simp [RCLike.inner_apply, mul_comm])]
  rw [← sum_inner_periodicPartialDerivL2_eq_periodicGradInner u v]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [L2.inner_def]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ by simp [RCLike.inner_apply, mul_comm])

/-- Squared $L^2$ norm of `periodicGradL2` equals `periodicGradEnergy`. -/
theorem norm_sq_periodicGradL2_eq_periodicGradEnergy (u : PeriodicSobolev d L 1) :
    ‖periodicGradL2 d L u‖ ^ 2 = periodicGradEnergy d L u := by
  rw [periodicGradEnergy_eq_inner, ← inner_periodicGradL2_eq_periodicGradInner u u,
    real_inner_self_eq_norm_sq]

/-- $H^1$ squared norm decomposes as `‖toL2 u‖² + ‖periodicGradL2 d L u‖²`. -/
theorem norm_sq_one_eq_L2_add_norm_sq_periodicGradL2 (u : PeriodicSobolev d L 1) :
    ‖u‖ ^ 2 = ‖PeriodicSobolev.toL2 u‖ ^ 2 + ‖periodicGradL2 d L u‖ ^ 2 := by
  rw [norm_sq_periodicGradL2_eq_periodicGradEnergy, norm_sq_one_eq_L2_add_periodicGradEnergy]

/-- Contraction bound `‖periodicGradL2 d L u‖ ≤ ‖u‖` for `u ∈ PeriodicSobolev d L 1`. -/
theorem norm_periodicGradL2_le (u : PeriodicSobolev d L 1) : ‖periodicGradL2 d L u‖ ≤ ‖u‖ := by
  have hsq : ‖periodicGradL2 d L u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [norm_sq_one_eq_L2_add_norm_sq_periodicGradL2]
    linarith [sq_nonneg ‖PeriodicSobolev.toL2 u‖]
  nlinarith [norm_nonneg (periodicGradL2 d L u), norm_nonneg u]

/-- Bochner integral of the pointwise gradient inner product equals `periodicGradInner`. -/
theorem integral_inner_periodicGradL2_eq_periodicGradInner (u v : PeriodicSobolev d L 1) :
    ∫ z, ⟪periodicGradL2 d L u z, periodicGradL2 d L v z⟫_ℝ ∂(periodicBoxMeasure d L) =
      periodicGradInner d L u v := by
  rw [← L2.inner_def, inner_periodicGradL2_eq_periodicGradInner]

end GradL2Props

end GradL2

/-! ### 3. Zero-Mean $L^2$ Hilbert Subspace and Canonical Gelfand Embedding -/

section ZeroMeanL2

/-- The closed zero-mean Hilbert subspace $\dot{L}^2_{\mathrm{per}}([0, L]^d)$ of
`Lp ℝ 2 (periodicBoxMeasure d L)`. -/
def periodicZeroMeanL2Subspace (d : ℕ) (L : ℝ) [hL : Fact (0 < L)] :
    Submodule ℝ (Lp ℝ 2 (periodicBoxMeasure d L)) where
  carrier := {u | IsPeriodicZeroMean u}
  zero_mem' := isPeriodicZeroMean_zero hL.out
  add_mem' {_ _} hu hv := hu.add hL.out hv
  smul_mem' c {_} hu := hu.smul hL.out c

@[simp]
theorem mem_periodicZeroMeanL2Subspace_iff {d : ℕ} {L : ℝ} [Fact (0 < L)]
    (u : Lp ℝ 2 (periodicBoxMeasure d L)) :
    u ∈ periodicZeroMeanL2Subspace d L ↔ IsPeriodicZeroMean u := by rfl

/-- `periodicZeroMeanL2Subspace d L` is closed in `Lp ℝ 2 (periodicBoxMeasure d L)`. -/
theorem isClosed_periodicZeroMeanL2Subspace (d : ℕ) (L : ℝ) [hL : Fact (0 < L)] :
    IsClosed (periodicZeroMeanL2Subspace d L : Set (Lp ℝ 2 (periodicBoxMeasure d L))) := by
  have heq : (periodicZeroMeanL2Subspace d L : Set (Lp ℝ 2 (periodicBoxMeasure d L))) =
      (ContinuousLinearMap.id ℝ (Lp ℝ 2 (periodicBoxMeasure d L)) -
        periodicFluctProjL2 d hL.out) ⁻¹' {0} := by
    ext u
    simp only [SetLike.mem_coe, mem_periodicZeroMeanL2Subspace_iff, Set.mem_preimage,
      Set.mem_singleton_iff]
    rw [sub_apply, ContinuousLinearMap.id_apply, sub_eq_zero]
    exact ⟨fun hu ↦ (periodicFluctProjL2_eq_self_of_zeroMean hL.out hu).symm,
      fun h ↦ h ▸ isPeriodicZeroMean_periodicFluctProjL2 hL.out u⟩
  rw [heq]; exact isClosed_singleton.preimage (ContinuousLinearMap.continuous _)

/-- `periodicZeroMeanL2Subspace d L` is a complete real Hilbert space. -/
instance instCompleteSpacePeriodicZeroMeanL2Subspace (d : ℕ) (L : ℝ) [Fact (0 < L)] :
    CompleteSpace (periodicZeroMeanL2Subspace d L) :=
  (isClosed_periodicZeroMeanL2Subspace d L).completeSpace_coe

/-- Canonical continuous linear Gelfand embedding
`periodicZeroMeanSubspace d L 1 →L[ℝ] periodicZeroMeanL2Subspace d L`. -/
def periodicZeroMeanToL2 (d : ℕ) (L : ℝ) [Fact (0 < L)] :
    periodicZeroMeanSubspace d L 1 →L[ℝ] periodicZeroMeanL2Subspace d L :=
  ((PeriodicSobolev.toL2 (d := d) (L := L) (m := 1)).comp
    (periodicZeroMeanSubspace d L 1).subtypeL).codRestrict (periodicZeroMeanL2Subspace d L)
      (fun u ↦ (mem_periodicZeroMeanL2Subspace_iff _).2
        ((mem_periodicZeroMeanSubspace_iff u.val).1 u.property))

@[simp]
theorem coe_periodicZeroMeanToL2 {d : ℕ} {L : ℝ} [Fact (0 < L)]
    (u : periodicZeroMeanSubspace d L 1) :
    (periodicZeroMeanToL2 d L u : Lp ℝ 2 (periodicBoxMeasure d L)) =
        PeriodicSobolev.toL2 u.val := by
  rfl

/-- `periodicZeroMeanToL2` is injective. -/
theorem periodicZeroMeanToL2_injective {d : ℕ} {L : ℝ} [Fact (0 < L)] :
    Function.Injective (periodicZeroMeanToL2 d L) := fun _ _ huv ↦
  Subtype.ext <| PeriodicSobolev.toL2_injective <| by
    simpa only [coe_periodicZeroMeanToL2] using congrArg Subtype.val huv

/-- `periodicZeroMeanToL2` is contractive: `‖periodicZeroMeanToL2 d L u‖ ≤ ‖u‖`. -/
theorem norm_periodicZeroMeanToL2_le {d : ℕ} {L : ℝ} [Fact (0 < L)]
    (u : periodicZeroMeanSubspace d L 1) : ‖periodicZeroMeanToL2 d L u‖ ≤ ‖u‖ :=
  PeriodicSobolev.norm_toL2_le u.val

private theorem mem_symmClosure_iff_grad {d : ℕ} (S : Finset (Fin d → ℤ)) (k : Fin d → ℤ) :
    -k ∈ S ∪ S.image Neg.neg ↔ k ∈ S ∪ S.image Neg.neg := by
  simp only [Finset.mem_union, Finset.mem_image]
  refine ⟨fun h ↦ h.elim (fun hk ↦ .inr ⟨-k, hk, neg_neg k⟩)
      (fun ⟨_, hj, hjk⟩ ↦ .inl (neg_inj.1 hjk ▸ hj)),
    fun h ↦ h.elim (fun hk ↦ .inr ⟨k, hk, rfl⟩) ?_⟩
  rintro ⟨j, hj, hjk⟩; rw [← hjk, neg_neg]; exact .inl hj

/-- `periodicZeroMeanToL2` has dense range in `periodicZeroMeanL2Subspace d L`. -/
theorem denseRange_periodicZeroMeanToL2 (d : ℕ) (L : ℝ) [hL : Fact (0 < L)] :
    DenseRange (periodicZeroMeanToL2 d L) := by
  rw [Metric.denseRange_iff]; intro g r hr
  let g0 : PeriodicSobolev d L 0 := ⟨g.val, memPeriodicSobolev_zero_order hL.out g.val⟩
  obtain ⟨S, hS⟩ := Metric.tendsto_atTop.1 (PeriodicSobolev.tendsto_freqTrunc g0) r hr
  let T : Finset (Fin d → ℤ) := S ∪ S.image Neg.neg
  let u1 : PeriodicSobolev d L 1 := PeriodicSobolev.ofRealFourierCoeffs
    (fun k ↦ if k ∈ T then torusCosCoeff g.val k else 0)
    (fun k ↦ if k ∈ T then torusSinCoeff g.val k else 0)
    (fun k ↦ by
      dsimp only [T]; by_cases hk : k ∈ S ∪ S.image Neg.neg
      · simp [hk, (mem_symmClosure_iff_grad S k).2 hk, torusCosCoeff_neg]
      · simp [hk, mt (mem_symmClosure_iff_grad S k).1 hk])
    (fun k ↦ by
      dsimp only [T]; by_cases hk : k ∈ S ∪ S.image Neg.neg
      · simp [hk, (mem_symmClosure_iff_grad S k).2 hk, torusSinCoeff_neg]
      · simp [hk, mt (mem_symmClosure_iff_grad S k).1 hk])
    (summable_of_ne_finset_zero (s := T) fun k hk ↦ by simp [hk])
  have hu1_zm : u1 ∈ periodicZeroMeanSubspace d L 1 := by
    rw [mem_periodicZeroMeanSubspace_iff, isPeriodicZeroMean_iff, PeriodicSobolev.toL2_apply]
    change torusCosCoeff (PeriodicSobolev.ofRealFourierCoeffs _ _ _ _ _).val 0 = 0
    rw [PeriodicSobolev.torusCosCoeff_ofRealFourierCoeffs]
    have hg0 : torusCosCoeff g.val 0 = 0 := (isPeriodicZeroMean_iff g.val).1 g.property
    split_ifs <;> simp [hg0]
  have hu1_val : u1.val = (PeriodicSobolev.freqTrunc S g0).val := by
    refine eq_of_torusCoeff_eq_periodic hL.out (fun k ↦ ?_) (fun k ↦ ?_)
    · change torusCosCoeff (PeriodicSobolev.ofRealFourierCoeffs _ _ _ _ _).val k = _
      rw [PeriodicSobolev.torusCosCoeff_ofRealFourierCoeffs,
        PeriodicSobolev.torusCosCoeff_freqTrunc]
    · change torusSinCoeff (PeriodicSobolev.ofRealFourierCoeffs _ _ _ _ _).val k = _
      rw [PeriodicSobolev.torusSinCoeff_ofRealFourierCoeffs,
        PeriodicSobolev.torusSinCoeff_freqTrunc]
  refine ⟨⟨u1, hu1_zm⟩, ?_⟩
  rw [dist_comm, Subtype.dist_eq, dist_eq_norm]
  change
    ‖(periodicZeroMeanToL2 d L ⟨u1, hu1_zm⟩ : Lp ℝ 2 (periodicBoxMeasure d L)) - g0.val‖ < r
  rw [coe_periodicZeroMeanToL2, PeriodicSobolev.toL2_apply, hu1_val, ← PeriodicSobolev.val_sub,
    ← PeriodicSobolev.toL2_apply, ← PeriodicSobolev.norm_zero_order]
  simpa only [dist_eq_norm] using hS S le_rfl

/-- Periodic Poincaré inequality in terms of `periodicZeroMeanToL2` and `periodicGradL2`:
`(2π / L)² ‖periodicZeroMeanToL2 d L u‖² ≤ ‖periodicGradL2 d L u.1‖²`. -/
theorem periodicPoincare_zeroMeanSubspace {d : ℕ} {L : ℝ} [Fact (0 < L)]
    (u : periodicZeroMeanSubspace d L 1) :
    (2 * Real.pi / L) ^ 2 * ‖periodicZeroMeanToL2 d L u‖ ^ 2 ≤ ‖periodicGradL2 d L u.val‖ ^ 2 := by
  change (2 * Real.pi / L) ^ 2 * ‖PeriodicSobolev.toL2 u.val‖ ^ 2 ≤ ‖periodicGradL2 d L u.val‖ ^ 2
  rw [norm_sq_periodicGradL2_eq_periodicGradEnergy]
  exact periodicPoincare_le ((mem_periodicZeroMeanSubspace_iff u.val).1 u.property)

/-- The fluctuation projection `periodicFluctProjL2` maps into `periodicZeroMeanL2Subspace`. -/
theorem periodicFluctProjL2_mem_zeroMeanL2 {d : ℕ} {L : ℝ} [hL : Fact (0 < L)]
    (g : Lp ℝ 2 (periodicBoxMeasure d L)) :
    periodicFluctProjL2 d hL.out g ∈ periodicZeroMeanL2Subspace d L :=
  isPeriodicZeroMean_periodicFluctProjL2 hL.out g

/-- Contraction bound `‖periodicFluctProjL2 d hL g‖ ≤ ‖g‖`. -/
theorem norm_periodicFluctProjL2_le {d : ℕ} {L : ℝ} (hL : 0 < L)
    (g : Lp ℝ 2 (periodicBoxMeasure d L)) : ‖periodicFluctProjL2 d hL g‖ ≤ ‖g‖ := by
  have hsq : ‖periodicFluctProjL2 d hL g‖ ^ 2 ≤ ‖g‖ ^ 2 := by
    refine hasSum_le (fun k ↦ ?_)
      (hasSum_norm_sq_periodicBoxMeasure hL (periodicFluctProjL2 d hL g))
      (hasSum_norm_sq_periodicBoxMeasure hL g)
    rw [torusCosCoeff_periodicFluctProjL2, torusSinCoeff_periodicFluctProjL2]
    by_cases hk : k = 0
    · simp only [hk, ↓reduceIte, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        add_zero, mul_zero]; exact mul_nonneg (pow_nonneg hL.le d) (by positivity)
    · simp [hk]
  nlinarith [norm_nonneg (periodicFluctProjL2 d hL g), norm_nonneg g]

end ZeroMeanL2

/-! ### 4. Concrete Pure Sine Mode Witness -/

section SineWitness

/-- Concrete 2D pure sine mode witness: for every period `L > 0`, there exists a nonzero
zero-mean `u ∈ PeriodicSobolev 2 L 1` whose `0`-th partial derivative is nonzero, whose
`1`-st partial derivative vanishes, whose gradient is nonzero, and whose gradient energy
equals `8 * Real.pi ^ 2`. -/
theorem exists_nontrivial_periodicGradL2_sine_mode_witness (L : ℝ) [hL : Fact (0 < L)] :
    ∃ u : PeriodicSobolev 2 L 1,
      u ≠ 0 ∧
      IsPeriodicZeroMean (PeriodicSobolev.toL2 u) ∧
      periodicPartialDeriv 2 L 0 0 u ≠ 0 ∧
      periodicPartialDeriv 2 L 0 1 u = 0 ∧
      periodicGradL2 2 L u ≠ 0 ∧
      ‖periodicGradL2 2 L u‖ ^ 2 = 8 * Real.pi ^ 2 := by
  let k1 : Fin 2 → ℤ := fun i ↦ if i = 0 then 1 else 0
  have hne : k1 ≠ -k1 := fun h ↦ by have h0 := congrFun h 0; simp [k1] at h0
  let s : (Fin 2 → ℤ) → ℝ := fun k ↦ if k = k1 then 1 else if k = -k1 then -1 else 0
  have hs_odd : ∀ k, s (-k) = -s k := fun k ↦ by
    by_cases h1 : k = k1
    · subst h1; simp [s, hne.symm]
    · by_cases h2 : k = -k1
      · subst h2; simp [s, hne.symm]
      · simp [s, h1, h2, show -k ≠ k1 from fun h ↦ h2 (by rw [← h, neg_neg]),
          show -k ≠ -k1 from fun h ↦ h1 (neg_inj.1 h)]
  let u : PeriodicSobolev 2 L 1 := PeriodicSobolev.ofRealFourierCoeffs (fun _ ↦ 0) s
    (fun _ ↦ rfl) hs_odd (summable_of_ne_finset_zero (s := {k1, -k1}) fun k hk ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk; simp [s, hk.1, hk.2])
  have hu_sin : torusSinCoeff u.val k1 = 1 := by
    change torusSinCoeff (PeriodicSobolev.ofRealFourierCoeffs _ _ _ _ _).val k1 = 1
    rw [PeriodicSobolev.torusSinCoeff_ofRealFourierCoeffs]; simp [s]
  have hdu0_cos :
      torusCosCoeff (periodicPartialDeriv 2 L 0 0 u).val k1 = -(2 * Real.pi / L) := by
    rw [torusCosCoeff_periodicPartialDeriv, hu_sin]; simp [k1]
  have hdu1 : periodicPartialDeriv 2 L 0 1 u = 0 := by
    apply PeriodicSobolev.ext
    refine eq_of_torusCoeff_eq_periodic hL.out (fun k ↦ ?_) (fun k ↦ ?_)
    · rw [torusCosCoeff_periodicPartialDeriv, PeriodicSobolev.val_zero,
        torusCosCoeff_zero_periodic hL.out]
      change -(2 * Real.pi * (k 1 : ℝ) / L * torusSinCoeff
        (PeriodicSobolev.ofRealFourierCoeffs _ _ _ _ _).val k) = 0
      rw [PeriodicSobolev.torusSinCoeff_ofRealFourierCoeffs]
      by_cases h1 : k = k1
      · subst h1; simp [k1]
      · by_cases h2 : k = -k1
        · subst h2; simp [k1]
        · simp [s, h1, h2]
    · rw [torusSinCoeff_periodicPartialDeriv, PeriodicSobolev.val_zero,
        torusSinCoeff_zero_periodic hL.out]
      change 2 * Real.pi * (k 1 : ℝ) / L * torusCosCoeff
        (PeriodicSobolev.ofRealFourierCoeffs _ _ _ _ _).val k = 0
      rw [PeriodicSobolev.torusCosCoeff_ofRealFourierCoeffs]; simp
  have hnorm_sq : ‖periodicGradL2 2 L u‖ ^ 2 = 8 * Real.pi ^ 2 := by
    rw [norm_sq_periodicGradL2_eq_periodicGradEnergy, periodicGradEnergy_def]
    have hsum_eq : (∑' k : Fin 2 → ℤ, L ^ 2 * periodicFreqSq L k *
          (torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2)) =
        ∑ k ∈ ({k1, -k1} : Finset (Fin 2 → ℤ)), L ^ 2 * periodicFreqSq L k *
          (torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2) := by
      refine tsum_eq_sum fun k hk ↦ ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      change L ^ 2 * periodicFreqSq L k * (torusCosCoeff
        (PeriodicSobolev.ofRealFourierCoeffs _ _ _ _ _).val k ^ 2 + torusSinCoeff
        (PeriodicSobolev.ofRealFourierCoeffs _ _ _ _ _).val k ^ 2) = 0
      rw [PeriodicSobolev.torusCosCoeff_ofRealFourierCoeffs,
        PeriodicSobolev.torusSinCoeff_ofRealFourierCoeffs]
      simp [s, hk.1, hk.2]
    rw [hsum_eq, Finset.sum_pair hne]
    have hc1 : torusCosCoeff u.val k1 = 0 := by
      change torusCosCoeff (PeriodicSobolev.ofRealFourierCoeffs _ _ _ _ _).val k1 = 0
      rw [PeriodicSobolev.torusCosCoeff_ofRealFourierCoeffs]
    have hc2 : torusCosCoeff u.val (-k1) = 0 := by
      change torusCosCoeff (PeriodicSobolev.ofRealFourierCoeffs _ _ _ _ _).val (-k1) = 0
      rw [PeriodicSobolev.torusCosCoeff_ofRealFourierCoeffs]
    have hs2 : torusSinCoeff u.val (-k1) = -1 := by
      change torusSinCoeff (PeriodicSobolev.ofRealFourierCoeffs _ _ _ _ _).val (-k1) = -1
      rw [PeriodicSobolev.torusSinCoeff_ofRealFourierCoeffs]; simp [s, hne.symm]
    have hfreq : periodicFreqSq L k1 = (2 * Real.pi / L) ^ 2 := by
      rw [periodicFreqSq_def, Fin.sum_univ_two]; simp [k1]
    rw [hc1, hc2, hu_sin, hs2, periodicFreqSq_neg, hfreq]; field_simp [hL.out.ne']; ring
  refine ⟨u, ?_, ?_, ?_, hdu1, ?_, hnorm_sq⟩
  · intro h0
    have hs0 := congrArg (fun w : PeriodicSobolev 2 L 1 ↦ torusSinCoeff w.val k1) h0
    rw [PeriodicSobolev.val_zero, torusSinCoeff_zero_periodic hL.out, hu_sin] at hs0; linarith
  · rw [isPeriodicZeroMean_iff, PeriodicSobolev.toL2_apply]
    change torusCosCoeff (PeriodicSobolev.ofRealFourierCoeffs _ _ _ _ _).val 0 = 0
    rw [PeriodicSobolev.torusCosCoeff_ofRealFourierCoeffs]
  · intro h0
    have hc0 := congrArg (fun w : PeriodicSobolev 2 L 0 ↦ torusCosCoeff w.val k1) h0
    rw [PeriodicSobolev.val_zero, torusCosCoeff_zero_periodic hL.out, hdu0_cos] at hc0
    have hpos : 0 < 2 * Real.pi / L := div_pos (by positivity) hL.out; linarith
  · intro h0; rw [h0, norm_zero, zero_pow two_ne_zero] at hnorm_sq; nlinarith [Real.pi_pos]

end SineWitness

end UnitAddTorus
