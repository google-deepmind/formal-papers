module

public import PaperLib.InformationTheory.VectorQuantization.CubeApproximation
public import PaperLib.InformationTheory.VectorQuantization.Defs
public import PaperLib.InformationTheory.VectorQuantization.HypercubeConstant
public import PaperLib.InformationTheory.VectorQuantization.HypercubeExact1D
public import PaperLib.InformationTheory.VectorQuantization.Pierce
public import Mathlib.MeasureTheory.Measure.MutuallySingular

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Hypercube Bridges and Singular Measure Quantization Decay

Establishes the bridges between `unitCubeQuantDistortion` / `unitCubeOptDistortion`, the
one-dimensional exact hypercube constant and quantizer uniqueness on `[0, 1] ⊆ ℝ` and
`unitCubeMeasure 1`, distortion subadditivity and scaling, moment-finiteness equivalence across
positive-definite seminorms, and Graf–Luschgy's singular measure decay lemma.

## Main declarations

- Hypercube and 1D bridges:
  `InformationTheory.unitCubeQuantDistortion_eq_quantizationDistortion`,
  `InformationTheory.unitCubeOptDistortion_eq_optQuantizationDistortion`,
  `InformationTheory.tendsto_unitCube_optQuantizationDistortion`,
  `InformationTheory.tendsto_unitCube_realOptQuantizationDistortion`,
  `InformationTheory.tendsto_unitCube_realOptQuantizationError`,
  `InformationTheory.hypercubeConstantENNReal_one_normSeminorm`,
  `InformationTheory.hypercubeConstant_one_normSeminorm`,
  `InformationTheory.realQuantizationDistortion_unitInterval_stdQuantizer1D`,
  `InformationTheory.realQuantizationError_unitInterval_stdQuantizer1D`,
  `InformationTheory.realOptQuantizationDistortion_unitInterval_eq`,
  `InformationTheory.realOptQuantizationError_unitInterval_eq`,
  `InformationTheory.eq_stdQuantizer1D_of_realQuantizationError_eq`,
  `InformationTheory.realQuantizationError_unitCube1_stdQuantizerFin1`,
  `InformationTheory.realOptQuantizationError_unitCube1_eq`,
  `InformationTheory.eq_stdQuantizerFin1_of_realQuantizationError_eq`.
- Distortion subadditivity, scaling, and moment equivalence:
  `InformationTheory.optQuantizationDistortion_add_le`,
  `InformationTheory.optQuantizationDistortion_sum_le`,
  `InformationTheory.optQuantizationDistortion_smul_measure`,
  `InformationTheory.optQuantizationDistortion_mono_measure`,
  `InformationTheory.lintegral_seminorm_rpow_lt_top_iff_enorm`.
- Singular measure decay:
  `InformationTheory.tendsto_optQuantizationDistortion_singular`,
  `InformationTheory.tendsto_optQuantizationDistortion_singular_of_enorm`.

## References

- S. Graf and H. Luschgy, *Foundations of Quantization for Probability Distributions*,
  Lecture Notes in Math. **1730**, Springer, 2000, Section 6.2 (Theorem 6.2).
* Guillaume Boutoille, Gilles Pagès, *Zador Theorem for optimal quantization with respect to
  Bregman divergences*, arXiv:2604.02354 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

noncomputable section

namespace InformationTheory

/-! ### 1. Hypercube and One-Dimensional Bridges -/

section HypercubeAnd1DBridges

private lemma finset_inf'_ofReal_seminorm {d : ℕ}
    (N : Seminorm ℝ (EuclideanSpace ℝ (Fin d)))
    (Γ : Finset (EuclideanSpace ℝ (Fin d))) (hΓ : Γ.Nonempty)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    (Γ.inf' hΓ fun a ↦ seminormDist N ξ a) =
      ENNReal.ofReal (Γ.inf' hΓ fun a ↦ N (ξ - a)) := by
  induction hΓ using Finset.Nonempty.cons_induction with
  | singleton a => simp [seminormDist_apply]
  | cons a t _ ht ih =>
    rw [Finset.inf'_cons ht, ih, Finset.inf'_cons ht, seminormDist_apply, ENNReal.ofReal_min]

private lemma finset_inf'_seminorm_nonneg' {d : ℕ}
    (N : Seminorm ℝ (EuclideanSpace ℝ (Fin d)))
    (Γ : Finset (EuclideanSpace ℝ (Fin d))) (hΓ : Γ.Nonempty)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    0 ≤ Γ.inf' hΓ fun a ↦ N (ξ - a) := by
  obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_inf' hΓ fun a ↦ N (ξ - a)
  rw [ha]
  exact apply_nonneg N _

/-- Bridge between `unitCubeQuantDistortion` and `quantizationDistortion` with `seminormDist`. -/
theorem unitCubeQuantDistortion_eq_quantizationDistortion {d : ℕ}
    (N : Seminorm ℝ (EuclideanSpace ℝ (Fin d))) {r : ℝ} (hr : 0 ≤ r)
    {Γ : Finset (EuclideanSpace ℝ (Fin d))} (hΓ : Γ.Nonempty) :
    unitCubeQuantDistortion N r Γ hΓ =
      quantizationDistortion (seminormDist N) (unitCubeMeasure d) r Γ := by
  rw [unitCubeQuantDistortion_def, quantizationDistortion_of_nonempty _ _ _ hΓ]
  refine lintegral_congr fun ξ ↦ ?_
  rw [finset_inf'_ofReal_seminorm N Γ hΓ ξ,
    ENNReal.ofReal_rpow_of_nonneg (finset_inf'_seminorm_nonneg' N Γ hΓ ξ) hr]

/-- Bridge between `unitCubeOptDistortion` and `optQuantizationDistortion` on `Set.univ`. -/
theorem unitCubeOptDistortion_eq_optQuantizationDistortion (d : ℕ)
    (N : Seminorm ℝ (EuclideanSpace ℝ (Fin d))) {r : ℝ} (hr : 0 ≤ r) (n : ℕ) :
    unitCubeOptDistortion d N r n =
      optQuantizationDistortion (seminormDist N) (unitCubeMeasure d) Set.univ r n := by
  rw [unitCubeOptDistortion_def, optQuantizationDistortion_def]
  refine le_antisymm ?_ ?_
  · refine le_iInf fun Γ ↦ le_iInf fun _ ↦ le_iInf fun hΓ ↦ le_iInf fun hcard ↦ ?_
    exact (iInf₂_le_of_le Γ hΓ (iInf_le _ hcard)).trans_eq
      (unitCubeQuantDistortion_eq_quantizationDistortion N hr hΓ)
  · refine le_iInf fun Γ ↦ le_iInf fun hΓ ↦ le_iInf fun hcard ↦ ?_
    exact (iInf₂_le_of_le Γ (Set.subset_univ _)
      (iInf₂_le_of_le hΓ hcard le_rfl)).trans_eq
      (unitCubeQuantDistortion_eq_quantizationDistortion N hr hΓ).symm

/-- Normalized optimal `n`-level hypercube distortion converges to `hypercubeConstantENNReal`. -/
theorem tendsto_unitCube_optQuantizationDistortion {d : ℕ} (hd : 1 ≤ d)
    (N : Seminorm ℝ (EuclideanSpace ℝ (Fin d))) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n : ℕ ↦
        ENNReal.ofReal ((n : ℝ) ^ (r / (d : ℝ))) *
          optQuantizationDistortion (seminormDist N) (unitCubeMeasure d) Set.univ r n)
      atTop (𝓝 (hypercubeConstantENNReal d N r)) := by
  simpa only [← unitCubeOptDistortion_eq_optQuantizationDistortion d N hr.le] using
    tendsto_unitCubeOptDistortion_ennreal hd N hr

/-- Normalized real optimal `n`-level hypercube distortion converges to `hypercubeConstant`. -/
theorem tendsto_unitCube_realOptQuantizationDistortion {d : ℕ} (hd : 1 ≤ d)
    (N : Seminorm ℝ (EuclideanSpace ℝ (Fin d))) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n : ℕ ↦
        (n : ℝ) ^ (r / (d : ℝ)) *
          realOptQuantizationDistortion (seminormDist N) (unitCubeMeasure d) Set.univ r n)
      atTop (𝓝 (hypercubeConstant d N r)) := by
  simpa only [realOptQuantizationDistortion_def,
    ← unitCubeOptDistortion_eq_optQuantizationDistortion d N hr.le] using
    tendsto_unitCubeOptDistortion hd N hr

/-- Normalized real optimal `n`-level `L^r` hypercube error converges to
`hypercubeConstant d N r ^ (1 / r)`. -/
theorem tendsto_unitCube_realOptQuantizationError {d : ℕ} (hd : 1 ≤ d)
    (N : Seminorm ℝ (EuclideanSpace ℝ (Fin d))) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n : ℕ ↦
        (n : ℝ) ^ ((1 : ℝ) / (d : ℝ)) *
          realOptQuantizationError (seminormDist N) (unitCubeMeasure d) Set.univ r n)
      atTop (𝓝 ((hypercubeConstant d N r) ^ (1 / r))) := by
  have hpow : Tendsto (fun n : ℕ ↦
      ((n : ℝ) ^ (r / (d : ℝ)) *
        realOptQuantizationDistortion (seminormDist N) (unitCubeMeasure d) Set.univ r n) ^
        (1 / r))
      atTop (𝓝 ((hypercubeConstant d N r) ^ (1 / r))) :=
    (Continuous.rpow_const continuous_id fun _ ↦ Or.inr (one_div_nonneg.mpr hr.le)).tendsto
      (hypercubeConstant d N r) |>.comp (tendsto_unitCube_realOptQuantizationDistortion hd N hr)
  refine hpow.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n _
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  rw [Real.mul_rpow (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    (realOptQuantizationDistortion_nonneg _ _ _ _ _),
    ← Real.rpow_mul (Nat.cast_nonneg n),
    show (r / (d : ℝ)) * (1 / r) = (1 : ℝ) / (d : ℝ) by field_simp [hr.ne', hd_pos.ne'],
    realOptQuantizationDistortion_def, ENNReal.toReal_rpow,
    ← optQuantizationError_def, ← realOptQuantizationError_def]

/-- Exact value of `hypercubeConstantENNReal 1 (normSeminorm ℝ (EuclideanSpace ℝ (Fin 1))) r`. -/
theorem hypercubeConstantENNReal_one_normSeminorm {r : ℝ} (hr : 0 < r) :
    hypercubeConstantENNReal 1 (normSeminorm ℝ (EuclideanSpace ℝ (Fin 1))) r =
      ENNReal.ofReal (1 / (2 ^ r * (r + 1))) := by
  rw [← ofReal_hypercubeConstant _ hr, ← absSeminorm1_def, hypercubeConstant_one_abs hr]

/-- Exact value of the 1D Euclidean hypercube constant `Q_r([0, 1], ‖·‖)`. -/
theorem hypercubeConstant_one_normSeminorm {r : ℝ} (hr : 0 < r) :
    hypercubeConstant 1 (normSeminorm ℝ (EuclideanSpace ℝ (Fin 1))) r = 1 / (2 ^ r * (r + 1)) := by
  rw [← absSeminorm1_def, hypercubeConstant_one_abs hr]

private lemma real_one_div_rpow_inv {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 0 < r) :
    (1 / ((2 * (n : ℝ)) ^ r * (r + 1))) ^ (1 / r) =
      1 / (2 * (n : ℝ) * (r + 1) ^ (1 / r)) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have h2n_pos : 0 < 2 * (n : ℝ) := by positivity
  have hr1_pos : 0 < r + 1 := by linarith
  rw [one_div, Real.inv_rpow (by positivity),
    Real.mul_rpow (Real.rpow_nonneg h2n_pos.le r) hr1_pos.le,
    ← Real.rpow_mul h2n_pos.le, mul_one_div_cancel hr.ne', Real.rpow_one, one_div]
  ring

private lemma continuous_inf'_abs_real (Γ : Finset ℝ) (hΓ : Γ.Nonempty) :
    Continuous fun ξ : ℝ ↦ Γ.inf' hΓ fun a ↦ |ξ - a| := by
  classical
  induction hΓ using Finset.Nonempty.cons_induction with
  | singleton a => exact (continuous_id.sub continuous_const).abs
  | cons a s _ hs ih =>
    simp_rw [Finset.inf'_cons hs]
    exact ((continuous_id.sub continuous_const).abs).min ih

private lemma integrableOn_inf'_abs_rpow (Γ : Finset ℝ) (hΓ : Γ.Nonempty)
    {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun ξ : ℝ ↦ (Γ.inf' hΓ fun a ↦ |ξ - a|) ^ r) (Set.Icc (0 : ℝ) 1) volume :=
  ((continuous_inf'_abs_real Γ hΓ).rpow_const fun _ ↦ Or.inr hr.le).continuousOn.integrableOn_Icc

private lemma realQuantizationDistortion_unitInterval_eq_integral {r : ℝ} (hr : 0 < r)
    {Γ : Finset ℝ} (hΓ : Γ.Nonempty) :
    realQuantizationDistortion edist (volume.restrict (Set.Icc (0 : ℝ) 1)) r Γ =
      ∫ ξ in Set.Icc (0 : ℝ) 1, (Γ.inf' hΓ fun a ↦ |ξ - a|) ^ r := by
  have hcost : (edist : ℝ → ℝ → ℝ≥0∞) = fun ξ a ↦ ENNReal.ofReal |ξ - a| := by
    ext ξ a
    rw [edist_dist, Real.dist_eq]
  rw [hcost]
  exact realQuantizationDistortion_eq_integral _ hr.le hΓ (fun _ _ _ ↦ abs_nonneg _)
    (integrableOn_inf'_abs_rpow Γ hΓ hr)

/-- Exact `r`-th power distortion of `stdQuantizer1D n` on `[0, 1] ⊆ ℝ`. -/
theorem realQuantizationDistortion_unitInterval_stdQuantizer1D {n : ℕ} (hn : 1 ≤ n)
    {r : ℝ} (hr : 0 < r) :
    realQuantizationDistortion edist (volume.restrict (Set.Icc (0 : ℝ) 1)) r (stdQuantizer1D n) =
      1 / ((2 * (n : ℝ)) ^ r * (r + 1)) := by
  rw [realQuantizationDistortion_unitInterval_eq_integral hr (nonempty_stdQuantizer1D hn),
    integral_dist_stdQuantizer1D_rpow hn hr]

/-- Exact `L^r` quantization error of `stdQuantizer1D n` on `[0, 1] ⊆ ℝ`. -/
theorem realQuantizationError_unitInterval_stdQuantizer1D {n : ℕ} (hn : 1 ≤ n)
    {r : ℝ} (hr : 0 < r) :
    realQuantizationError edist (volume.restrict (Set.Icc (0 : ℝ) 1)) r (stdQuantizer1D n) =
      1 / (2 * (n : ℝ) * (r + 1) ^ (1 / r)) := by
  rw [realQuantizationError_def, quantizationError_def, ← ENNReal.toReal_rpow,
    ← realQuantizationDistortion_def,
    realQuantizationDistortion_unitInterval_stdQuantizer1D hn hr,
    real_one_div_rpow_inv hn hr]

/-- Optimal `n`-level `r`-th power distortion for the uniform distribution on `[0, 1] ⊆ ℝ`. -/
theorem realOptQuantizationDistortion_unitInterval_eq {n : ℕ} (hn : 1 ≤ n)
    {r : ℝ} (hr : 0 < r) :
    realOptQuantizationDistortion edist (volume.restrict (Set.Icc (0 : ℝ) 1)) Set.univ r n =
      1 / ((2 * (n : ℝ)) ^ r * (r + 1)) := by
  have hopt_enn : optQuantizationDistortion edist (volume.restrict (Set.Icc (0 : ℝ) 1))
      Set.univ r n = ENNReal.ofReal (1 / ((2 * (n : ℝ)) ^ r * (r + 1))) := by
    refine le_antisymm ?_ ?_
    · refine (optQuantizationDistortion_le_of_subset edist _ Set.univ r (Set.subset_univ _)
        (nonempty_stdQuantizer1D hn) (card_stdQuantizer1D hn).le).trans_eq ?_
      rw [quantizationDistortion_of_nonempty _ _ _ (nonempty_stdQuantizer1D hn)]
      have h_eq := realQuantizationDistortion_unitInterval_stdQuantizer1D hn hr
      rw [realQuantizationDistortion_def,
        quantizationDistortion_of_nonempty _ _ _ (nonempty_stdQuantizer1D hn)] at h_eq
      have hne_top : (∫⁻ ξ in Set.Icc (0 : ℝ) 1,
          ((stdQuantizer1D n).inf' (nonempty_stdQuantizer1D hn) fun a ↦ edist ξ a) ^ r) ≠ ⊤ := by
        have hcost : (edist : ℝ → ℝ → ℝ≥0∞) = fun ξ a ↦ ENNReal.ofReal |ξ - a| := by
          ext ξ a; rw [edist_dist, Real.dist_eq]
        rw [hcost, ← quantizationDistortion_of_nonempty _ _ _ (nonempty_stdQuantizer1D hn),
          quantizationDistortion_eq_ofReal_integral _ hr.le (nonempty_stdQuantizer1D hn)
            (fun _ _ _ ↦ abs_nonneg _)
            (integrableOn_inf'_abs_rpow _ (nonempty_stdQuantizer1D hn) hr)]
        exact ENNReal.ofReal_ne_top
      rw [← ENNReal.ofReal_toReal hne_top, h_eq]
    · refine le_iInf fun Γ ↦ le_iInf fun _ ↦ le_iInf fun hΓ ↦ le_iInf fun hcard ↦ ?_
      have hcost : (edist : ℝ → ℝ → ℝ≥0∞) = fun ξ a ↦ ENNReal.ofReal |ξ - a| := by
        ext ξ a; rw [edist_dist, Real.dist_eq]
      rw [hcost, quantizationDistortion_eq_ofReal_integral _ hr.le hΓ (fun _ _ _ ↦ abs_nonneg _)
        (integrableOn_inf'_abs_rpow Γ hΓ hr)]
      exact ENNReal.ofReal_le_ofReal (le_integral_dist_rpow_of_card_le hn hr Γ hΓ hcard)
  rw [realOptQuantizationDistortion_def, hopt_enn, ENNReal.toReal_ofReal (by positivity)]

/-- Optimal `n`-level `L^r` quantization error for the uniform distribution on `[0, 1] ⊆ ℝ`. -/
theorem realOptQuantizationError_unitInterval_eq {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 0 < r) :
    realOptQuantizationError edist (volume.restrict (Set.Icc (0 : ℝ) 1)) Set.univ r n =
      1 / (2 * (n : ℝ) * (r + 1) ^ (1 / r)) := by
  rw [realOptQuantizationError_def, optQuantizationError_def, ← ENNReal.toReal_rpow,
    ← realOptQuantizationDistortion_def, realOptQuantizationDistortion_unitInterval_eq hn hr,
    real_one_div_rpow_inv hn hr]

/-- Uniqueness of the optimal `n`-quantizer on `[0, 1] ⊆ ℝ` with respect to `edist`. -/
theorem eq_stdQuantizer1D_of_realQuantizationError_eq {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 0 < r)
    {Γ : Finset ℝ} (hΓ : Γ.Nonempty) (hcard : Γ.card ≤ n)
    (heq : realQuantizationError edist (volume.restrict (Set.Icc (0 : ℝ) 1)) r Γ =
      1 / (2 * (n : ℝ) * (r + 1) ^ (1 / r))) :
    Γ = stdQuantizer1D n := by
  have hdist : realQuantizationDistortion edist (volume.restrict (Set.Icc (0 : ℝ) 1)) r Γ =
      1 / ((2 * (n : ℝ)) ^ r * (r + 1)) := by
    have hpow := congrArg (fun t : ℝ ↦ t ^ r) heq
    have hq_nn : 0 ≤ realQuantizationDistortion edist (volume.restrict (Set.Icc (0 : ℝ) 1)) r Γ :=
      realQuantizationDistortion_nonneg _ _ _ _
    rw [realQuantizationError_def, quantizationError_def, ← ENNReal.toReal_rpow,
      ← realQuantizationDistortion_def, ← Real.rpow_mul hq_nn, one_div_mul_cancel hr.ne',
      Real.rpow_one, ← real_one_div_rpow_inv hn hr, ← Real.rpow_mul (by positivity),
      one_div_mul_cancel hr.ne', Real.rpow_one] at hpow
    exact hpow
  rw [realQuantizationDistortion_unitInterval_eq_integral hr hΓ] at hdist
  exact eq_stdQuantizer1D_of_integral_eq hn hr Γ hΓ hcard hdist

private def equivFin1Real : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ :=
  ((EuclideanSpace.equiv (Fin 1) ℝ).toHomeomorph.toMeasurableEquiv).trans
    (MeasurableEquiv.funUnique (Fin 1) ℝ)

private lemma equivFin1Real_apply (x : EuclideanSpace ℝ (Fin 1)) : equivFin1Real x = x 0 := rfl

private lemma equivFin1Real_symm_apply (t : ℝ) :
    equivFin1Real.symm t = WithLp.toLp 2 (fun _ : Fin 1 ↦ t) := rfl

private lemma measurePreserving_equivFin1Real_unitCube :
    MeasurePreserving equivFin1Real (unitCubeMeasure 1)
      ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)) := by
  have hvol : MeasurePreserving equivFin1Real
      (volume : Measure (EuclideanSpace ℝ (Fin 1))) (volume : Measure ℝ) :=
    (volume_preserving_funUnique (Fin 1) ℝ).comp
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1))
  have hpre : equivFin1Real ⁻¹' Set.Icc (0 : ℝ) 1 = unitCube 1 := by
    ext x
    simp [equivFin1Real_apply, Fin.forall_fin_one]
  rw [unitCubeMeasure_def, ← hpre]
  exact hvol.restrict_preimage measurableSet_Icc

private lemma edist_equivFin1Real (x y : EuclideanSpace ℝ (Fin 1)) :
    edist (equivFin1Real x) (equivFin1Real y) = edist x y := by
  rw [edist_dist, edist_dist, Real.dist_eq, dist_eq_norm]
  change ENNReal.ofReal |equivFin1Real x - equivFin1Real y| =
    ENNReal.ofReal (absSeminorm1 (x - y))
  rw [absSeminorm1_apply]
  rfl

private lemma quantizationDistortion_unitCube1_eq_unitInterval (r : ℝ)
    (Γ : Finset (EuclideanSpace ℝ (Fin 1))) :
    quantizationDistortion edist (unitCubeMeasure 1) r Γ =
      quantizationDistortion edist (volume.restrict (Set.Icc (0 : ℝ) 1)) r
        (Γ.image equivFin1Real) := by
  classical
  by_cases hΓ : Γ.Nonempty
  · rw [quantizationDistortion_of_nonempty _ _ _ hΓ,
      quantizationDistortion_of_nonempty _ _ _ (hΓ.image equivFin1Real)]
    have hfun : (fun x : EuclideanSpace ℝ (Fin 1) ↦ (Γ.inf' hΓ fun a ↦ edist x a) ^ r) =
        fun x ↦ (fun ξ : ℝ ↦
          ((Γ.image equivFin1Real).inf' (hΓ.image equivFin1Real) fun a ↦ edist ξ a) ^ r)
            (equivFin1Real x) := by
      ext x
      congr 1
      rw [Finset.inf'_image]
      exact Finset.inf'_congr hΓ rfl fun a _ ↦ (edist_equivFin1Real x a).symm
    have hm_rhs : Measurable fun ξ : ℝ ↦
        ((Γ.image equivFin1Real).inf' (hΓ.image equivFin1Real) fun a ↦ edist ξ a) ^ r := by
      have hm_each : ∀ a : ℝ, Measurable (fun ξ : ℝ ↦ edist ξ a) := fun a ↦
        (continuous_id.edist continuous_const).measurable
      have hm_inf : ∀ (Δ : Finset ℝ) (hΔ : Δ.Nonempty),
          Measurable fun ξ : ℝ ↦ Δ.inf' hΔ fun a ↦ edist ξ a := by
        intro Δ hΔ
        induction hΔ using Finset.Nonempty.cons_induction with
        | singleton a => simpa using hm_each a
        | cons a s _ hs ih =>
          simp_rw [Finset.inf'_cons hs]
          exact (hm_each a).min ih
      exact (hm_inf _ (hΓ.image equivFin1Real)).pow_const r
    rw [hfun, measurePreserving_equivFin1Real_unitCube.lintegral_comp hm_rhs]
  · have hΓ' : ¬ (Γ.image equivFin1Real).Nonempty := by simpa using hΓ
    simp [quantizationDistortion_def, hΓ, hΓ']

/-- Exact `L^r` quantization error of `stdQuantizerFin1 n` under `unitCubeMeasure 1`. -/
theorem realQuantizationError_unitCube1_stdQuantizerFin1 {n : ℕ} (hn : 1 ≤ n)
    {r : ℝ} (hr : 0 < r) :
    realQuantizationError edist (unitCubeMeasure 1) r (stdQuantizerFin1 n) =
      1 / (2 * (n : ℝ) * (r + 1) ^ (1 / r)) := by
  have himg : (stdQuantizerFin1 n).image equivFin1Real = stdQuantizer1D n := by
    ext t
    simp only [Finset.mem_image, stdQuantizerFin1_def]
    constructor
    · rintro ⟨x, ⟨s, hs, rfl⟩, rfl⟩; simpa [equivFin1Real_apply] using hs
    · intro ht
      exact ⟨WithLp.toLp 2 (fun _ : Fin 1 ↦ t), ⟨t, ht, rfl⟩, by simp [equivFin1Real_apply]⟩
  rw [realQuantizationError_def, quantizationError_def,
    quantizationDistortion_unitCube1_eq_unitInterval r, himg]
  exact realQuantizationError_unitInterval_stdQuantizer1D hn hr

/-- Optimal `n`-level `L^r` quantization error on the 1D unit cube under `unitCubeMeasure 1`. -/
theorem realOptQuantizationError_unitCube1_eq {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 0 < r) :
    realOptQuantizationError edist (unitCubeMeasure 1) Set.univ r n =
      1 / (2 * (n : ℝ) * (r + 1) ^ (1 / r)) := by
  have hopt_eq : optQuantizationDistortion edist (unitCubeMeasure 1) Set.univ r n =
      optQuantizationDistortion edist (volume.restrict (Set.Icc (0 : ℝ) 1)) Set.univ r n := by
    refine le_antisymm ?_ ?_
    · refine le_iInf fun Δ ↦ le_iInf fun _ ↦ le_iInf fun hΔ ↦ le_iInf fun hcard ↦ ?_
      let Γ := Δ.image equivFin1Real.symm
      have hΓ : Γ.Nonempty := hΔ.image _
      have himg : Γ.image equivFin1Real = Δ := by
        ext t
        simp only [Γ, Finset.mem_image]
        constructor
        · rintro ⟨x, ⟨y, hy, rfl⟩, rfl⟩; simpa using hy
        · intro ht; exact ⟨equivFin1Real.symm t, ⟨t, ht, rfl⟩, by simp⟩
      refine (optQuantizationDistortion_le_of_subset edist (unitCubeMeasure 1) Set.univ r
        (Set.subset_univ _) hΓ (Finset.card_image_le.trans hcard)).trans_eq ?_
      rw [quantizationDistortion_unitCube1_eq_unitInterval r, himg]
    · refine le_iInf fun Γ ↦ le_iInf fun _ ↦ le_iInf fun hΓ ↦ le_iInf fun hcard ↦ ?_
      rw [quantizationDistortion_unitCube1_eq_unitInterval r]
      exact optQuantizationDistortion_le_of_subset edist _ Set.univ r (Set.subset_univ _)
        (hΓ.image _) (Finset.card_image_le.trans hcard)
  rw [realOptQuantizationError_def, optQuantizationError_def, hopt_eq]
  exact realOptQuantizationError_unitInterval_eq hn hr

/-- Uniqueness of the optimal `n`-quantizer `stdQuantizerFin1 n` under `unitCubeMeasure 1`. -/
theorem eq_stdQuantizerFin1_of_realQuantizationError_eq {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 0 < r)
    {Γ : Finset (EuclideanSpace ℝ (Fin 1))} (hΓ : Γ.Nonempty) (hcard : Γ.card ≤ n)
    (heq : realQuantizationError edist (unitCubeMeasure 1) r Γ =
      1 / (2 * (n : ℝ) * (r + 1) ^ (1 / r))) :
    Γ = stdQuantizerFin1 n := by
  have himg_eq : realQuantizationError edist (volume.restrict (Set.Icc (0 : ℝ) 1)) r
      (Γ.image equivFin1Real) = 1 / (2 * (n : ℝ) * (r + 1) ^ (1 / r)) := by
    rwa [realQuantizationError_def, quantizationError_def,
      ← quantizationDistortion_unitCube1_eq_unitInterval r Γ]
  have himg := eq_stdQuantizer1D_of_realQuantizationError_eq hn hr (hΓ.image equivFin1Real)
    (Finset.card_image_le.trans hcard) himg_eq
  ext x
  have hx_mem : x ∈ Γ ↔ equivFin1Real x ∈ Γ.image equivFin1Real :=
    ⟨fun h ↦ Finset.mem_image_of_mem _ h, fun h ↦ by
      rcases Finset.mem_image.mp h with ⟨y, hy, hyx⟩
      rwa [← equivFin1Real.injective hyx]⟩
  rw [hx_mem, himg, stdQuantizerFin1_def, Finset.mem_image]
  constructor
  · intro hx
    refine ⟨equivFin1Real x, hx, ?_⟩
    ext i
    fin_cases i
    rfl
  · rintro ⟨t, ht, rfl⟩
    exact ht

end HypercubeAnd1DBridges

/-! ### 2. Distortion Subadditivity, Scaling, Moment Equivalence, and Singular Decay -/

section SingularDecay

/-- Optimal quantization distortion is subadditive in `(μ, n)` under codebook union. -/
theorem optQuantizationDistortion_add_le {E : Type*} [MeasurableSpace E]
    (d : E → E → ℝ≥0∞) (μ₁ μ₂ : Measure E) (S : Set E) {r : ℝ} (hr : 0 ≤ r)
    (n₁ n₂ : ℕ) :
    optQuantizationDistortion d (μ₁ + μ₂) S r (n₁ + n₂) ≤
      optQuantizationDistortion d μ₁ S r n₁ + optQuantizationDistortion d μ₂ S r n₂ := by
  classical
  refine ENNReal.le_of_forall_pos_le_add fun ε hε htop ↦ ?_
  have h1_lt : optQuantizationDistortion d μ₁ S r n₁ <
      optQuantizationDistortion d μ₁ S r n₁ + (ε : ℝ≥0∞) / 2 :=
    ENNReal.lt_add_right (ENNReal.add_lt_top.mp htop).1.ne
      (ENNReal.half_pos (ENNReal.coe_pos.mpr hε).ne').ne'
  have h2_lt : optQuantizationDistortion d μ₂ S r n₂ <
      optQuantizationDistortion d μ₂ S r n₂ + (ε : ℝ≥0∞) / 2 :=
    ENNReal.lt_add_right (ENNReal.add_lt_top.mp htop).2.ne
      (ENNReal.half_pos (ENNReal.coe_pos.mpr hε).ne').ne'
  rw [optQuantizationDistortion_def] at h1_lt h2_lt
  simp only [iInf_lt_iff] at h1_lt h2_lt
  obtain ⟨Γ₁, hΓ₁S, hΓ₁, hcard₁, hlt₁⟩ := h1_lt
  obtain ⟨Γ₂, hΓ₂S, hΓ₂, hcard₂, hlt₂⟩ := h2_lt
  have hS : ((Γ₁ ∪ Γ₂ : Finset E) : Set E) ⊆ S := by
    rw [Finset.coe_union]
    exact Set.union_subset hΓ₁S hΓ₂S
  have hne : (Γ₁ ∪ Γ₂).Nonempty := hΓ₁.mono Finset.subset_union_left
  have hcard : (Γ₁ ∪ Γ₂).card ≤ n₁ + n₂ :=
    (Finset.card_union_le Γ₁ Γ₂).trans (Nat.add_le_add hcard₁ hcard₂)
  refine (optQuantizationDistortion_le_of_subset d (μ₁ + μ₂) S r hS hne hcard).trans ?_
  rw [quantizationDistortion_of_nonempty _ _ _ hne, lintegral_add_measure,
    ← quantizationDistortion_of_nonempty _ _ _ hne,
    ← quantizationDistortion_of_nonempty _ _ _ hne]
  calc quantizationDistortion d μ₁ r (Γ₁ ∪ Γ₂) + quantizationDistortion d μ₂ r (Γ₁ ∪ Γ₂)
    _ ≤ quantizationDistortion d μ₁ r Γ₁ + quantizationDistortion d μ₂ r Γ₂ :=
      add_le_add
        (quantizationDistortion_mono_finset d μ₁ hr hΓ₁ Finset.subset_union_left)
        (quantizationDistortion_mono_finset d μ₂ hr hΓ₂ Finset.subset_union_right)
    _ ≤ (optQuantizationDistortion d μ₁ S r n₁ + (ε : ℝ≥0∞) / 2) +
        (optQuantizationDistortion d μ₂ S r n₂ + (ε : ℝ≥0∞) / 2) :=
      add_le_add hlt₁.le hlt₂.le
    _ = optQuantizationDistortion d μ₁ S r n₁ + optQuantizationDistortion d μ₂ S r n₂ + ε := by
      rw [add_add_add_comm, ENNReal.add_halves]

/-- Finite-sum subadditivity of `optQuantizationDistortion`. -/
theorem optQuantizationDistortion_sum_le {E ι : Type*} [MeasurableSpace E]
    (d : E → E → ℝ≥0∞) (μ : ι → Measure E) (s : Finset ι) (hs : s.Nonempty)
    (S : Set E) {r : ℝ} (hr : 0 ≤ r) (m : ι → ℕ) :
    optQuantizationDistortion d (∑ i ∈ s, μ i) S r (∑ i ∈ s, m i) ≤
      ∑ i ∈ s, optQuantizationDistortion d (μ i) S r (m i) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i => simp
  | cons i t hi ht ih =>
    rw [Finset.sum_cons, Finset.sum_cons, Finset.sum_cons]
    exact (optQuantizationDistortion_add_le d (μ i) (∑ j ∈ t, μ j) S hr (m i) (∑ j ∈ t, m j)).trans
      (add_le_add le_rfl ih)

/-- Scaling a measure by a nonzero finite `c : ℝ≥0∞` scales `optQuantizationDistortion` by `c`. -/
theorem optQuantizationDistortion_smul_measure {E : Type*} [MeasurableSpace E]
    (d : E → E → ℝ≥0∞) (μ : Measure E) (S : Set E) {c : ℝ≥0∞} (hc0 : c ≠ 0)
    (hctop : c ≠ ⊤) (r : ℝ) (n : ℕ) :
    optQuantizationDistortion d (c • μ) S r n = c * optQuantizationDistortion d μ S r n := by
  simp_rw [optQuantizationDistortion_def, ENNReal.mul_iInf_of_ne hc0 hctop]
  refine iInf_congr fun Γ ↦ iInf_congr fun _ ↦ iInf_congr fun hΓ ↦ iInf_congr fun _ ↦ ?_
  rw [quantizationDistortion_of_nonempty _ _ _ hΓ,
    quantizationDistortion_of_nonempty _ _ _ hΓ, lintegral_smul_measure, smul_eq_mul]

/-- Monotonicity of `optQuantizationDistortion` in the measure (`μ₁ ≤ μ₂`). -/
theorem optQuantizationDistortion_mono_measure {E : Type*} [MeasurableSpace E]
    (d : E → E → ℝ≥0∞) {μ₁ μ₂ : Measure E} (hμ : μ₁ ≤ μ₂) (S : Set E) (r : ℝ) (n : ℕ) :
    optQuantizationDistortion d μ₁ S r n ≤ optQuantizationDistortion d μ₂ S r n := by
  refine iInf₂_mono fun Γ _ ↦ iInf₂_mono fun hΓ _ ↦ ?_
  rw [quantizationDistortion_of_nonempty _ _ _ hΓ, quantizationDistortion_of_nonempty _ _ _ hΓ]
  exact lintegral_mono' hμ le_rfl

/-- Equivalence of finite `s`-th moment (`s ≥ 0`) with respect to a positive-definite seminorm `N`
and with respect to the ambient Euclidean norm. -/
theorem lintegral_seminorm_rpow_lt_top_iff_enorm {d : ℕ}
    (N : Seminorm ℝ (EuclideanSpace ℝ (Fin d))) (hN : ∀ x, N x = 0 → x = 0)
    (P : Measure (EuclideanSpace ℝ (Fin d))) {s : ℝ} (hs : 0 ≤ s) :
    ∫⁻ ξ, ENNReal.ofReal (N ξ) ^ s ∂P < ⊤ ↔ ∫⁻ ξ, ‖ξ‖ₑ ^ s ∂P < ⊤ := by
  obtain ⟨c₁, c₂, hc₁, hc₁₂, hbd⟩ := Seminorm.exists_pos_le_norm_le N hN
  have hc₂ : 0 < c₂ := hc₁.trans_le hc₁₂
  constructor
  · intro hN_lt
    have hpt : ∀ ξ : EuclideanSpace ℝ (Fin d),
        ‖ξ‖ₑ ^ s ≤ ENNReal.ofReal (c₁⁻¹ ^ s) * ENNReal.ofReal (N ξ) ^ s := fun ξ ↦ by
      have hle : ‖ξ‖ ≤ c₁⁻¹ * N ξ := calc ‖ξ‖
        _ = c₁⁻¹ * (c₁ * ‖ξ‖) := by field_simp [hc₁.ne']
        _ ≤ c₁⁻¹ * N ξ := mul_le_mul_of_nonneg_left (hbd ξ).1 (inv_nonneg.mpr hc₁.le)
      calc ‖ξ‖ₑ ^ s
        _ ≤ (ENNReal.ofReal c₁⁻¹ * ENNReal.ofReal (N ξ)) ^ s := by
          refine ENNReal.rpow_le_rpow ?_ hs
          rw [← ofReal_norm, ← ENNReal.ofReal_mul (inv_nonneg.mpr hc₁.le)]
          exact ENNReal.ofReal_le_ofReal hle
        _ = ENNReal.ofReal (c₁⁻¹ ^ s) * ENNReal.ofReal (N ξ) ^ s := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hs,
            ENNReal.ofReal_rpow_of_nonneg (inv_nonneg.mpr hc₁.le) hs]
    exact (lintegral_mono hpt).trans_lt ((lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hN_lt))
  · intro he_lt
    have hpt : ∀ ξ : EuclideanSpace ℝ (Fin d),
        ENNReal.ofReal (N ξ) ^ s ≤ ENNReal.ofReal (c₂ ^ s) * ‖ξ‖ₑ ^ s := fun ξ ↦ by
      calc ENNReal.ofReal (N ξ) ^ s
        _ ≤ (ENNReal.ofReal c₂ * ‖ξ‖ₑ) ^ s := by
          refine ENNReal.rpow_le_rpow ?_ hs
          rw [← ofReal_norm, ← ENNReal.ofReal_mul hc₂.le]
          exact ENNReal.ofReal_le_ofReal (hbd ξ).2
        _ = ENNReal.ofReal (c₂ ^ s) * ‖ξ‖ₑ ^ s := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hs, ENNReal.ofReal_rpow_of_nonneg hc₂.le hs]
    exact (lintegral_mono hpt).trans_lt ((lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top he_lt))

private lemma volume_univ_eq_top {d : ℕ} (hd : 1 ≤ d) :
    (volume : Measure (EuclideanSpace ℝ (Fin d))) Set.univ = ⊤ := by
  refine eq_top_iff.mpr (le_of_forall_lt fun b _ ↦ ?_)
  by_cases hb : b = ⊤
  · subst hb; simp at *
  have hlt : b < ENNReal.ofReal (b.toReal + 1) := by
    conv_lhs => rw [← ENNReal.ofReal_toReal hb]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)
  refine hlt.trans_le ?_
  let R : ℝ := max 1 (b.toReal + 1)
  have hR : 1 ≤ R := le_max_left _ _
  calc ENNReal.ofReal (b.toReal + 1)
    _ ≤ ENNReal.ofReal (2 * R) :=
      ENNReal.ofReal_le_ofReal (by linarith [le_max_right 1 (b.toReal + 1)])
    _ ≤ ENNReal.ofReal ((2 * R) ^ d) :=
      ENNReal.ofReal_le_ofReal (le_self_pow₀ (by linarith) (by omega))
    _ = volume (symmBox d R) := (volume_symmBox d (by linarith)).symm
    _ ≤ volume Set.univ := measure_mono (Set.subset_univ _)

private lemma dist_le_of_mem_boxCell' {d : ℕ} (x0 : EuclideanSpace ℝ (Fin d))
    {L : ℝ} (hL : 0 ≤ L) {k : ℕ} (hk : 1 ≤ k) {j : Fin d → Fin k}
    {y ξ : EuclideanSpace ℝ (Fin d)} (hy : y ∈ boxCell x0 L k j)
    (hξ : ξ ∈ boxCell x0 L k j) :
    dist y ξ ≤ Real.sqrt d * (L / k) := by
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  have hsq_coord : ∑ i : Fin d, ‖(y - ξ) i‖ ^ 2 ≤ ∑ _i : Fin d, (L / k) ^ 2 :=
    Finset.sum_le_sum fun i _ ↦ by
      have hyi := hy i
      have hξi := hξ i
      have habs : |(y - ξ) i| ≤ L / k := by
        simp only [PiLp.sub_apply]
        push_cast at hyi hξi
        rw [abs_le]
        constructor <;> linarith [hyi.1, hyi.2, hξi.1, hξi.2]
      simpa [Real.norm_eq_abs] using sq_le_sq' (by linarith [abs_nonneg ((y - ξ) i)]) habs
  have hsq_le : ∑ i : Fin d, ‖(y - ξ) i‖ ^ 2 ≤ (d : ℝ) * (L / k) ^ 2 :=
    hsq_coord.trans_eq (by simp)
  rw [dist_eq_norm, EuclideanSpace.norm_eq]
  exact (Real.sqrt_le_sqrt hsq_le).trans_eq (by
    rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq (div_nonneg hL hk_pos.le)])

private lemma tendsto_optQuantizationDistortion_singular_subprob {d : ℕ} (hd : 1 ≤ d)
    (N : Seminorm ℝ (EuclideanSpace ℝ (Fin d))) (hN : ∀ x, N x = 0 → x = 0)
    {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ)
    (ν : Measure (EuclideanSpace ℝ (Fin d))) (hν_le : ν Set.univ ≤ 1)
    (hν : ν ⟂ₘ volume) (hmom : ∫⁻ ξ, ENNReal.ofReal (N ξ) ^ (r + δ) ∂ν < ⊤) :
    Tendsto (fun n : ℕ ↦
        ENNReal.ofReal ((n : ℝ) ^ (r / (d : ℝ))) *
          optQuantizationDistortion (seminormDist N) ν Set.univ r n)
      atTop (𝓝 0) := by
  classical
  have : IsFiniteMeasure ν := ⟨hν_le.trans_lt ENNReal.one_lt_top⟩
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  obtain ⟨C_g, hCg_nn, hgrid⟩ := cubeMidpointGrid_seminorm_le N
  obtain ⟨C_P, hCP_pos, hpierce⟩ := exists_pierce_bound_subprob hd N hN hr (div_pos hδ hr)
  have h_rδ_eq : r * (1 + δ / r) = r + δ := by field_simp [hr.ne']
  have h_inv_eq : 1 / (1 + δ / r) = r / (r + δ) := by
    field_simp [hr.ne', (add_pos hr hδ).ne']
  refine ENNReal.tendsto_nhds_zero.mpr fun η_enn hη_enn ↦ ?_
  obtain ⟨η, _, hη_pos, hη_lt⟩ := ENNReal.lt_iff_exists_real_btwn.mp hη_enn
  have hη_le : ENNReal.ofReal η ≤ η_enn := hη_lt.le
  have hη_pos_real : 0 < η := ENNReal.ofReal_pos.mp hη_pos
  let c1 : ℝ := (C_g * Real.sqrt (d : ℝ) / 2) ^ r * (4 : ℝ) ^ (r / (d : ℝ))
  let c2 : ℝ := C_P ^ r * (4 : ℝ) ^ (r / (d : ℝ))
  have hc1_nn : 0 ≤ c1 := by positivity
  have hc2_pos : 0 < c2 := by positivity
  have h_tend_eps : Tendsto (fun t : ℝ ↦
      c1 * t ^ (r / (d : ℝ)) + c2 * t ^ (r / (r + δ))) (𝓝 0) (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ ↦ c1 * t ^ (r / (d : ℝ))) (𝓝 0) (𝓝 (c1 * (0 : ℝ))) :=
      tendsto_const_nhds.mul
        ((continuous_id.rpow_const fun _ ↦ Or.inr (div_pos hr hd_pos).le).tendsto 0 |>.trans_eq
          (by simp [Real.zero_rpow (div_pos hr hd_pos).ne']))
    have h2 : Tendsto (fun t : ℝ ↦ c2 * t ^ (r / (r + δ))) (𝓝 0) (𝓝 (c2 * (0 : ℝ))) :=
      tendsto_const_nhds.mul
        ((continuous_id.rpow_const fun _ ↦ Or.inr (div_pos hr (add_pos hr hδ)).le).tendsto 0
          |>.trans_eq (by simp [Real.zero_rpow (div_pos hr (add_pos hr hδ)).ne']))
    simpa using h1.add h2
  obtain ⟨ε₀, hε₀_pos, hε₀_bound⟩ := Metric.tendsto_nhds_nhds.mp h_tend_eps η hη_pos_real
  let ε : ℝ := min (1 / 2) (ε₀ / 2)
  have hε_pos : 0 < ε := lt_min (by norm_num) (half_pos hε₀_pos)
  have hε_lt_eps0 : dist ε 0 < ε₀ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos]
    exact (min_le_right _ _).trans_lt (half_lt_self hε₀_pos)
  have hε_sum_le : c1 * ε ^ (r / (d : ℝ)) + c2 * ε ^ (r / (r + δ)) ≤ η := by
    have hlt := hε₀_bound hε_lt_eps0
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
    exact hlt.le
  let A : Set (EuclideanSpace ℝ (Fin d)) := hν.nullSetᶜ
  have hA_meas : MeasurableSet A := hν.measurableSet_nullSet.compl
  have hν_Ac : ν Aᶜ = 0 := by simp [A]
  have hvol_A : (volume : Measure (EuclideanSpace ℝ (Fin d))) A = 0 := hν.measure_compl_nullSet
  let f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun ξ ↦ ENNReal.ofReal (N ξ) ^ (r + δ)
  let μf : Measure (EuclideanSpace ℝ (Fin d)) := ν.withDensity f
  have hμf_fin : IsFiniteMeasure μf := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact hmom⟩
  obtain ⟨K, hKA, hK_comp, hμf_diff⟩ :=
    hA_meas.exists_isCompact_sdiff_lt (μ := μf) (measure_ne_top μf A)
      (ENNReal.ofReal_pos.mpr hε_pos).ne'
  have hK_meas : MeasurableSet K := hK_comp.isClosed.measurableSet
  have hmom_Kc : ∫⁻ ξ in Kᶜ, f ξ ∂ν ≤ ENNReal.ofReal ε := by
    have hsub : Kᶜ ⊆ (A \ K) ∪ Aᶜ := fun ξ hξ ↦ by
      by_cases hA : ξ ∈ A
      · exact Or.inl ⟨hA, hξ⟩
      · exact Or.inr hA
    have hμf_Ac : μf Aᶜ = 0 := by
      rw [withDensity_apply _ hA_meas.compl]
      simp [Measure.restrict_eq_zero.mpr hν_Ac]
    calc ∫⁻ ξ in Kᶜ, f ξ ∂ν
      _ = μf Kᶜ := (withDensity_apply f hK_meas.compl).symm
      _ ≤ μf ((A \ K) ∪ Aᶜ) := measure_mono hsub
      _ ≤ μf (A \ K) + μf Aᶜ := measure_union_le _ _
      _ = μf (A \ K) := by rw [hμf_Ac, add_zero]
      _ ≤ ENNReal.ofReal ε := hμf_diff.le
  by_cases hK_ne : K.Nonempty
  · have hvol_K : (volume : Measure (EuclideanSpace ℝ (Fin d))) K = 0 :=
      measure_mono_null hKA hvol_A
    obtain ⟨U, hKU, hU_open, hvol_U⟩ :=
      K.exists_isOpen_lt_of_lt (μ := volume) (ENNReal.ofReal ε)
        (hvol_K ▸ ENNReal.ofReal_pos.mpr hε_pos)
    have hUc_ne : Uᶜ.Nonempty := by
      by_contra hUc_empty
      rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hUc_empty
      rw [hUc_empty, volume_univ_eq_top hd] at hvol_U
      exact (lt_of_lt_of_le hvol_U le_top).ne rfl
    obtain ⟨δ₀_nn, hδ₀_pos, hdist_KUc⟩ :=
      Metric.exists_pos_forall_lt_edist hK_comp hU_open.isClosed_compl
        (Set.disjoint_compl_right_iff_subset.mpr hKU)
    have hδ₀_real : (0 : ℝ) < δ₀_nn := hδ₀_pos
    obtain ⟨R₀, hR₀_sub⟩ := hK_comp.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
    let R : ℝ := max R₀ 1 + 1
    have hR_pos : 0 < R := by positivity
    let x0 : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun _ ↦ -R
    let L : ℝ := 2 * R
    have hL_pos : 0 < L := by positivity
    have hK_box : K ⊆ box x0 L := fun ξ hξ i ↦ by
      have hnorm : ‖ξ‖ ≤ max R₀ 1 := by
        have hmem := hR₀_sub hξ
        rw [Metric.mem_closedBall, dist_zero_right] at hmem
        exact hmem.trans (le_max_left _ _)
      have hpi : |ξ i| ≤ ‖ξ‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ξ i
      have habs : |ξ i| ≤ max R₀ 1 := hpi.trans hnorm
      obtain ⟨_, _⟩ := abs_le.mp habs
      change ξ i ∈ Set.Ico (-R) (-R + 2 * R)
      exact ⟨by dsimp [R]; linarith, by dsimp [R]; linarith⟩
    obtain ⟨k₀_raw, hk₀_gt⟩ := exists_nat_gt (Real.sqrt d * L / (δ₀_nn : ℝ))
    let k₀ : ℕ := max 1 k₀_raw
    have hk₀_pos : 1 ≤ k₀ := le_max_left 1 _
    have hk₀_cast : (0 : ℝ) < k₀ := by exact_mod_cast hk₀_pos
    have hdiam_lt : Real.sqrt d * (L / k₀) < (δ₀_nn : ℝ) := by
      have hgt : Real.sqrt d * L / (δ₀_nn : ℝ) < (k₀ : ℝ) :=
        hk₀_gt.trans_le (by exact_mod_cast le_max_right 1 k₀_raw)
      rw [div_lt_iff₀ hδ₀_real] at hgt
      rw [show Real.sqrt d * (L / k₀) = Real.sqrt d * L / k₀ by ring, div_lt_iff₀ hk₀_cast]
      linarith
    let J : Finset (Fin d → Fin k₀) :=
      Finset.univ.filter fun j ↦ (boxCell x0 L k₀ j ∩ K).Nonempty
    have hJ_ne : J.Nonempty := by
      obtain ⟨ξ₀, hξ₀K⟩ := hK_ne
      have hξ₀_box : ξ₀ ∈ box x0 L := hK_box hξ₀K
      rw [← iUnion_boxCell_eq x0 hL_pos hk₀_pos, Set.mem_iUnion] at hξ₀_box
      obtain ⟨j, hj⟩ := hξ₀_box
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, ⟨ξ₀, hj, hξ₀K⟩⟩⟩
    have hJ_sub_U : ∀ j ∈ J, boxCell x0 L k₀ j ⊆ U := fun j hj ξ hξ ↦ by
      rw [Finset.mem_filter] at hj
      obtain ⟨x_j, hx_cell, hx_K⟩ := hj.2
      have hdist_lt : dist x_j ξ < (δ₀_nn : ℝ) :=
        (dist_le_of_mem_boxCell' x0 hL_pos.le hk₀_pos hx_cell hξ).trans_lt hdiam_lt
      by_contra hξU
      have h_gt := hdist_KUc x_j hx_K ξ hξU
      rw [edist_dist] at h_gt
      have h_le : ENNReal.ofReal (dist x_j ξ) ≤ (δ₀_nn : ℝ≥0∞) :=
        (ENNReal.ofReal_le_ofReal hdist_lt.le).trans_eq ENNReal.ofReal_coe_nnreal
      exact h_gt.not_ge h_le
    let η₀ : ℝ := L / k₀
    have hη₀_pos : 0 < η₀ := div_pos hL_pos hk₀_cast
    let m : ℕ := J.card
    have hm1 : 1 ≤ m := Finset.card_pos.mpr hJ_ne
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm1
    have hm_vol_lt : (m : ℝ) * η₀ ^ d < ε := by
      have hbi : volume (⋃ j ∈ J, boxCell x0 L k₀ j) = ∑ j ∈ J, volume (boxCell x0 L k₀ j) :=
        measure_biUnion_finset (fun j₁ _ j₂ _ hne ↦ pairwiseDisjoint_boxCell x0 L k₀
          (Set.mem_univ j₁) (Set.mem_univ j₂) hne)
          (fun j _ ↦ measurableSet_boxCell x0 L k₀ j)
      have hsum_eq : ∑ j ∈ J, volume (boxCell x0 L k₀ j) = ENNReal.ofReal ((m : ℝ) * η₀ ^ d) := by
        simp_rw [volume_boxCell x0 hL_pos.le k₀]
        rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast J.card,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg J.card)]
      have hle_U : ENNReal.ofReal ((m : ℝ) * η₀ ^ d) < ENNReal.ofReal ε := by
        calc ENNReal.ofReal ((m : ℝ) * η₀ ^ d)
          _ = volume (⋃ j ∈ J, boxCell x0 L k₀ j) := hsum_eq.symm.trans hbi.symm
          _ ≤ volume U := measure_mono (Set.iUnion₂_subset fun j hj ↦ hJ_sub_U j hj)
          _ < ENNReal.ofReal ε := hvol_U
      exact (ENNReal.ofReal_lt_ofReal_iff hε_pos).mp hle_U
    let ell : ℕ → ℕ := fun n ↦
      Nat.floor ((((n / 2 : ℕ) : ℝ) / (m : ℝ)) ^ ((1 : ℝ) / (d : ℝ)))
    have h_ell_tend : Tendsto (fun n : ℕ ↦
        ((n : ℝ) / ((n / 2 : ℕ) : ℝ)) * ((((ell n : ℝ) + 1) / (ell n : ℝ)) ^ d))
        atTop (𝓝 (2 * (1 : ℝ) ^ d)) := by
      have hn_half_top : Tendsto (fun n : ℕ ↦ ((n / 2 : ℕ) : ℝ)) atTop atTop := by
        rw [tendsto_atTop_atTop]
        intro b
        obtain ⟨N₀, hN₀⟩ := exists_nat_ge b
        refine ⟨2 * N₀, fun n hn ↦ ?_⟩
        exact hN₀.trans (by exact_mod_cast Nat.le_div_two_iff_mul_two_le.mpr (by omega))
      have hn_div_half : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n / 2 : ℕ) : ℝ)) atTop (𝓝 2) := by
        have hev : ∀ᶠ n : ℕ in atTop, (n : ℝ) / ((n / 2 : ℕ) : ℝ) =
            2 + ((n % 2 : ℕ) : ℝ) / ((n / 2 : ℕ) : ℝ) := by
          filter_upwards [eventually_ge_atTop 2] with n hn
          have hdiv : n = 2 * (n / 2) + n % 2 := (Nat.div_add_mod n 2).symm
          have hpos : ((n / 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hcast : (n : ℝ) = 2 * ((n / 2 : ℕ) : ℝ) + ((n % 2 : ℕ) : ℝ) := by
            exact_mod_cast hdiv
          rw [hcast]
          field_simp [hpos]
        rw [tendsto_congr' hev]
        have hrem : Tendsto (fun n : ℕ ↦ ((n % 2 : ℕ) : ℝ) / ((n / 2 : ℕ) : ℝ)) atTop (𝓝 0) := by
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
            (tendsto_const_nhds.div_atTop hn_half_top :
              Tendsto (fun n : ℕ ↦ (2 : ℝ) / ((n / 2 : ℕ) : ℝ)) atTop (𝓝 0))
            (Eventually.of_forall fun _ ↦ by positivity)
            (Eventually.of_forall fun n ↦ div_le_div_of_nonneg_right
              (by exact_mod_cast (Nat.mod_lt n zero_lt_two).le) (by positivity))
        simpa using tendsto_const_nhds.add hrem
      have h_x_top : Tendsto (fun n : ℕ ↦
          (((n / 2 : ℕ) : ℝ) / (m : ℝ)) ^ ((1 : ℝ) / (d : ℝ))) atTop atTop :=
        (tendsto_rpow_atTop (one_div_pos.mpr hd_pos)).comp (hn_half_top.atTop_div_const hm_pos)
      have h_fl_top : Tendsto (fun n : ℕ ↦ (ell n : ℝ)) atTop atTop := by
        rw [tendsto_atTop_atTop]
        intro b
        obtain ⟨k, hk⟩ := exists_nat_gt b
        obtain ⟨N₀, hN₀⟩ := (tendsto_atTop_atTop.mp h_x_top) (k : ℝ)
        refine ⟨N₀, fun n hn ↦ ?_⟩
        exact hk.le.trans (by exact_mod_cast Nat.le_floor (hN₀ n hn))
      have h_ratio : Tendsto (fun n : ℕ ↦ ((ell n : ℝ) + 1) / (ell n : ℝ)) atTop (𝓝 1) := by
        have hev : ∀ᶠ n : ℕ in atTop,
            ((ell n : ℝ) + 1) / (ell n : ℝ) = 1 + (ell n : ℝ)⁻¹ := by
          filter_upwards [h_fl_top.eventually_ge_atTop 1] with n hn1
          have hne : (ell n : ℝ) ≠ 0 := by linarith
          field_simp [hne]
        rw [tendsto_congr' hev]
        simpa using tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp h_fl_top)
      exact hn_div_half.mul (h_ratio.pow d)
    have h_ell_lt4 : ∀ᶠ n : ℕ in atTop,
        ((n : ℝ) / ((n / 2 : ℕ) : ℝ)) * ((((ell n : ℝ) + 1) / (ell n : ℝ)) ^ d) ≤ 4 := by
      have hlt : 2 * (1 : ℝ) ^ d < 4 := by norm_num
      exact (h_ell_tend.eventually (gt_mem_nhds hlt)).mono fun _ h ↦ h.le
    have h_n2_lt4 : ∀ᶠ n : ℕ in atTop, (n : ℝ) / ((n - n / 2 : ℕ) : ℝ) ≤ 4 := by
      filter_upwards [eventually_ge_atTop 4] with n hn
      have hpos : (0 : ℝ) < ((n - n / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n - n / 2)
      rw [div_le_iff₀ hpos]
      exact_mod_cast (by omega : n ≤ 4 * (n - n / 2))
    filter_upwards [eventually_ge_atTop (2 * m + 4), h_ell_lt4, h_n2_lt4] with
        n hn_big h_ell4 h_n2_4
    let n₁ : ℕ := n / 2
    let n₂ : ℕ := n - n₁
    have hn₁_ge_m : m ≤ n₁ := by omega
    have hn₁_pos : 1 ≤ n₁ := hm1.trans hn₁_ge_m
    have hn₂_pos : 1 ≤ n₂ := by omega
    have hn₁_real : (0 : ℝ) < n₁ := by exact_mod_cast hn₁_pos
    have hn₂_real : (0 : ℝ) < n₂ := by exact_mod_cast hn₂_pos
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 1 ≤ n)
    let x := ((n₁ : ℝ) / (m : ℝ)) ^ ((1 : ℝ) / (d : ℝ))
    let ℓ : ℕ := ell n
    have hx_ge1 : (1 : ℝ) ≤ x := Real.one_le_rpow
      ((one_le_div hm_pos).mpr (by exact_mod_cast hn₁_ge_m)) (one_div_pos.mpr hd_pos).le
    have hℓ_pos : 1 ≤ ℓ := Nat.le_floor (by exact_mod_cast hx_ge1)
    have hℓ_real : (0 : ℝ) < ℓ := by exact_mod_cast hℓ_pos
    let cellOrig : (Fin d → Fin k₀) → EuclideanSpace ℝ (Fin d) := fun j ↦
      WithLp.toLp 2 fun i ↦ x0 i + ((j i : ℕ) : ℝ) * η₀
    let Γ_cell : (Fin d → Fin k₀) → Finset (EuclideanSpace ℝ (Fin d)) := fun j ↦
      cubeMidpointGrid (cellOrig j) η₀ ℓ
    let Γ₁ : Finset (EuclideanSpace ℝ (Fin d)) := J.biUnion Γ_cell
    have hΓ₁_ne : Γ₁.Nonempty := by
      obtain ⟨j₀, hj₀⟩ := hJ_ne
      obtain ⟨a₀, ha₀⟩ := nonempty_cubeMidpointGrid (cellOrig j₀) η₀ hℓ_pos
      exact ⟨a₀, Finset.mem_biUnion.mpr ⟨j₀, hj₀, ha₀⟩⟩
    have hΓ₁_card : Γ₁.card ≤ n₁ := by
      have h_pow_le : (ℓ : ℝ) ^ d ≤ (n₁ : ℝ) / (m : ℝ) := by
        calc (ℓ : ℝ) ^ d
          _ = (ℓ : ℝ) ^ (d : ℝ) := (Real.rpow_natCast _ d).symm
          _ ≤ x ^ (d : ℝ) := Real.rpow_le_rpow (Nat.cast_nonneg ℓ)
              (Nat.floor_le (by positivity)) hd_pos.le
          _ = (n₁ : ℝ) / (m : ℝ) := by
            dsimp [x]
            rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hd_pos.ne', Real.rpow_one]
      have hml : m * ℓ ^ d ≤ n₁ := by
        rw [le_div_iff₀ hm_pos] at h_pow_le
        exact_mod_cast (by linarith : (m : ℝ) * (ℓ : ℝ) ^ d ≤ (n₁ : ℝ))
      calc Γ₁.card
        _ ≤ ∑ j ∈ J, (Γ_cell j).card := Finset.card_biUnion_le
        _ ≤ ∑ _j ∈ J, ℓ ^ d :=
          Finset.sum_le_sum fun j _ ↦ card_cubeMidpointGrid_le (cellOrig j) η₀ ℓ
        _ = m * ℓ ^ d := by simp [m]
        _ ≤ n₁ := hml
    have hdist_K : ∀ ξ ∈ K, (Γ₁.inf' hΓ₁_ne fun a ↦ seminormDist N ξ a) ≤
        ENNReal.ofReal (C_g * Real.sqrt (d : ℝ) * η₀ / (2 * (ℓ : ℝ))) := fun ξ hξ ↦ by
      have hξ_box : ξ ∈ box x0 L := hK_box hξ
      rw [← iUnion_boxCell_eq x0 hL_pos hk₀_pos, Set.mem_iUnion] at hξ_box
      obtain ⟨j, hj_cell⟩ := hξ_box
      have hj_J : j ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_univ j, ⟨ξ, hj_cell, hξ⟩⟩
      have hξ_closed : ∀ i : Fin d, ξ i ∈ Set.Icc (cellOrig j i) (cellOrig j i + η₀) := fun i ↦ by
        have hji := hj_cell i
        simp only [Set.mem_Ico] at hji
        refine ⟨hji.1, hji.2.le.trans_eq ?_⟩
        dsimp [cellOrig, η₀]
        push_cast
        ring
      obtain ⟨a, ha_cell, ha_dist⟩ := hgrid (cellOrig j) hη₀_pos.le hℓ_pos ξ hξ_closed
      have ha_Γ₁ : a ∈ Γ₁ := Finset.mem_biUnion.mpr ⟨j, hj_J, ha_cell⟩
      refine (Finset.inf'_le (fun b ↦ seminormDist N ξ b) ha_Γ₁).trans ?_
      rw [seminormDist_apply]
      exact ENNReal.ofReal_le_ofReal (ha_dist.trans_eq (by ring))
    have h_part1_opt : optQuantizationDistortion (seminormDist N) (ν.restrict K) Set.univ r n₁ ≤
        ENNReal.ofReal ((C_g * Real.sqrt (d : ℝ) * η₀ / (2 * (ℓ : ℝ))) ^ r) := by
      refine (optQuantizationDistortion_le_of_subset (seminormDist N) (ν.restrict K) Set.univ r
        (Set.subset_univ _) hΓ₁_ne hΓ₁_card).trans ?_
      rw [quantizationDistortion_of_nonempty _ _ _ hΓ₁_ne]
      calc ∫⁻ ξ in K, (Γ₁.inf' hΓ₁_ne fun a ↦ seminormDist N ξ a) ^ r ∂ν
        _ ≤ ∫⁻ _ in K, ENNReal.ofReal ((C_g * Real.sqrt (d : ℝ) * η₀ / (2 * (ℓ : ℝ))) ^ r) ∂ν := by
          refine setLIntegral_mono' hK_meas fun ξ hξ ↦ ?_
          rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) hr.le]
          exact ENNReal.rpow_le_rpow (hdist_K ξ hξ) hr.le
        _ = ENNReal.ofReal ((C_g * Real.sqrt (d : ℝ) * η₀ / (2 * (ℓ : ℝ))) ^ r) * ν K := by
          rw [setLIntegral_const]
        _ ≤ ENNReal.ofReal ((C_g * Real.sqrt (d : ℝ) * η₀ / (2 * (ℓ : ℝ))) ^ r) * 1 :=
          mul_le_mul_right ((measure_mono (Set.subset_univ K)).trans hν_le) _
        _ = ENNReal.ofReal ((C_g * Real.sqrt (d : ℝ) * η₀ / (2 * (ℓ : ℝ))) ^ r) := mul_one _
    have h_part1_scaled : ENNReal.ofReal ((n : ℝ) ^ (r / (d : ℝ))) *
        optQuantizationDistortion (seminormDist N) (ν.restrict K) Set.univ r n₁ ≤
        ENNReal.ofReal (c1 * ε ^ (r / (d : ℝ))) := by
      refine (mul_le_mul_right h_part1_opt _).trans ?_
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hx_lt : (n₁ : ℝ) / (m : ℝ) < ((ℓ : ℝ) + 1) ^ d := by
        have hlt := Nat.lt_floor_add_one x
        calc (n₁ : ℝ) / (m : ℝ)
          _ = x ^ (d : ℝ) := by
            dsimp [x]; rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hd_pos.ne',
              Real.rpow_one]
          _ < ((ℓ : ℝ) + 1) ^ (d : ℝ) :=
            Real.rpow_lt_rpow (by positivity) hlt hd_pos
          _ = ((ℓ : ℝ) + 1) ^ d := Real.rpow_natCast _ d
      have h_n_eta : (n : ℝ) * (η₀ / (ℓ : ℝ)) ^ d ≤ 4 * ε := by
        have h1 : (n₁ : ℝ) / ((m : ℝ) * (ℓ : ℝ) ^ d) ≤ (((ℓ : ℝ) + 1) / (ℓ : ℝ)) ^ d := by
          rw [div_pow, div_le_div_iff₀ (by positivity) (pow_pos hℓ_real d)]
          have h2 : (n₁ : ℝ) ≤ ((ℓ : ℝ) + 1) ^ d * (m : ℝ) := (div_lt_iff₀ hm_pos).mp hx_lt |>.le
          nlinarith [pow_nonneg hℓ_real.le d]
        calc (n : ℝ) * (η₀ / (ℓ : ℝ)) ^ d
          _ = ((n : ℝ) / (n₁ : ℝ)) * ((n₁ : ℝ) / ((m : ℝ) * (ℓ : ℝ) ^ d)) *
              ((m : ℝ) * η₀ ^ d) := by
            rw [div_pow]
            field_simp [hn₁_real.ne', hm_pos.ne', hℓ_real.ne']
          _ ≤ ((n : ℝ) / (n₁ : ℝ) * (((ℓ : ℝ) + 1) / (ℓ : ℝ)) ^ d) * ((m : ℝ) * η₀ ^ d) := by
            gcongr
          _ ≤ 4 * ε := mul_le_mul h_ell4 hm_vol_lt.le (by positivity) (by norm_num)
      calc (n : ℝ) ^ (r / (d : ℝ)) * (C_g * Real.sqrt (d : ℝ) * η₀ / (2 * (ℓ : ℝ))) ^ r
        _ = (C_g * Real.sqrt (d : ℝ) / 2) ^ r *
            ((n : ℝ) ^ (r / (d : ℝ)) * (η₀ / (ℓ : ℝ)) ^ r) := by
          rw [show C_g * Real.sqrt (d : ℝ) * η₀ / (2 * (ℓ : ℝ)) =
            (C_g * Real.sqrt (d : ℝ) / 2) * (η₀ / (ℓ : ℝ)) by ring,
            Real.mul_rpow (by positivity) (by positivity)]
          ring
        _ = (C_g * Real.sqrt (d : ℝ) / 2) ^ r * ((n : ℝ) * (η₀ / (ℓ : ℝ)) ^ d) ^ (r / (d : ℝ)) := by
          congr 1
          rw [Real.mul_rpow (Nat.cast_nonneg n) (pow_nonneg (div_nonneg hη₀_pos.le hℓ_real.le) d),
            ← Real.rpow_natCast (η₀ / (ℓ : ℝ)) d,
            ← Real.rpow_mul (div_nonneg hη₀_pos.le hℓ_real.le),
            mul_div_cancel₀ r hd_pos.ne']
        _ ≤ (C_g * Real.sqrt (d : ℝ) / 2) ^ r * (4 * ε) ^ (r / (d : ℝ)) := by
          gcongr
        _ = c1 * ε ^ (r / (d : ℝ)) := by
          dsimp [c1]
          rw [Real.mul_rpow (by norm_num) hε_pos.le]
          ring
    have h_part2_scaled : ENNReal.ofReal ((n : ℝ) ^ (r / (d : ℝ))) *
        optQuantizationDistortion (seminormDist N) (ν.restrict Kᶜ) Set.univ r n₂ ≤
        ENNReal.ofReal (c2 * ε ^ (r / (r + δ))) := by
      have hν₂_le : (ν.restrict Kᶜ) Set.univ ≤ 1 :=
        (Measure.restrict_apply_le _ _).trans hν_le
      have hp₂ := hpierce (ν.restrict Kᶜ) hν₂_le n₂ hn₂_pos
      have hmom_eq : ∫⁻ ξ, ENNReal.ofReal (N ξ) ^ (r * (1 + δ / r)) ∂(ν.restrict Kᶜ) =
          ∫⁻ ξ in Kᶜ, f ξ ∂ν := by
        simp_rw [h_rδ_eq]
        rfl
      rw [hmom_eq, h_inv_eq] at hp₂
      calc ENNReal.ofReal ((n : ℝ) ^ (r / (d : ℝ))) *
            optQuantizationDistortion (seminormDist N) (ν.restrict Kᶜ) Set.univ r n₂
        _ ≤ ENNReal.ofReal ((n : ℝ) ^ (r / (d : ℝ))) *
            (ENNReal.ofReal (C_P ^ r) * ENNReal.ofReal ((n₂ : ℝ) ^ (-r / (d : ℝ))) *
              ENNReal.ofReal ε ^ (r / (r + δ))) :=
          mul_le_mul_right (hp₂.trans (mul_le_mul_right
            (ENNReal.rpow_le_rpow hmom_Kc (by positivity)) _)) _
        _ = ENNReal.ofReal (C_P ^ r * ((n : ℝ) / (n₂ : ℝ)) ^ (r / (d : ℝ)) *
            ε ^ (r / (r + δ))) := by
          rw [ENNReal.ofReal_rpow_of_nonneg hε_pos.le (by positivity),
            ← ENNReal.ofReal_mul (Real.rpow_nonneg hCP_pos.le r),
            ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hCP_pos.le r)
              (Real.rpow_nonneg hn₂_real.le _)),
            ← ENNReal.ofReal_mul (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
          congr 1
          rw [Real.div_rpow hn_pos.le hn₂_real.le, neg_div, Real.rpow_neg hn₂_real.le,
            div_eq_mul_inv]
          ring
        _ ≤ ENNReal.ofReal (c2 * ε ^ (r / (r + δ))) := by
          refine ENNReal.ofReal_le_ofReal ?_
          dsimp [c2]
          gcongr
    have hsplit_meas : ν = ν.restrict K + ν.restrict Kᶜ :=
      (Measure.restrict_add_restrict_compl hK_meas).symm
    have hsplit_opt : optQuantizationDistortion (seminormDist N) ν Set.univ r n ≤
        optQuantizationDistortion (seminormDist N) (ν.restrict K) Set.univ r n₁ +
          optQuantizationDistortion (seminormDist N) (ν.restrict Kᶜ) Set.univ r n₂ := by
      have h1 : n₁ + n₂ = n := by omega
      conv_lhs => rw [hsplit_meas, ← h1]
      exact optQuantizationDistortion_add_le (seminormDist N) (ν.restrict K) (ν.restrict Kᶜ)
        Set.univ hr.le n₁ n₂
    calc ENNReal.ofReal ((n : ℝ) ^ (r / (d : ℝ))) *
          optQuantizationDistortion (seminormDist N) ν Set.univ r n
      _ ≤ ENNReal.ofReal ((n : ℝ) ^ (r / (d : ℝ))) *
            (optQuantizationDistortion (seminormDist N) (ν.restrict K) Set.univ r n₁ +
              optQuantizationDistortion (seminormDist N) (ν.restrict Kᶜ) Set.univ r n₂) :=
          mul_le_mul_right hsplit_opt _
      _ = ENNReal.ofReal ((n : ℝ) ^ (r / (d : ℝ))) *
            optQuantizationDistortion (seminormDist N) (ν.restrict K) Set.univ r n₁ +
          ENNReal.ofReal ((n : ℝ) ^ (r / (d : ℝ))) *
            optQuantizationDistortion (seminormDist N) (ν.restrict Kᶜ) Set.univ r n₂ :=
          mul_add _ _ _
      _ ≤ ENNReal.ofReal (c1 * ε ^ (r / (d : ℝ))) + ENNReal.ofReal (c2 * ε ^ (r / (r + δ))) :=
          add_le_add h_part1_scaled h_part2_scaled
      _ = ENNReal.ofReal (c1 * ε ^ (r / (d : ℝ)) + c2 * ε ^ (r / (r + δ))) :=
          (ENNReal.ofReal_add (by positivity) (by positivity)).symm
      _ ≤ ENNReal.ofReal η := ENNReal.ofReal_le_ofReal hε_sum_le
      _ ≤ η_enn := hη_le
  · rw [Set.not_nonempty_iff_eq_empty] at hK_ne
    have hmom_all : ∫⁻ ξ, f ξ ∂ν ≤ ENNReal.ofReal ε := by
      simpa [hK_ne] using hmom_Kc
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hp := hpierce ν hν_le n hn
    have h_eq_mom : ∫⁻ ξ, ENNReal.ofReal (N ξ) ^ (r * (1 + δ / r)) ∂ν = ∫⁻ ξ, f ξ ∂ν := by
      simp_rw [h_rδ_eq]; rfl
    rw [h_eq_mom, h_inv_eq] at hp
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    have hmul_n : (n : ℝ) ^ (r / (d : ℝ)) * (n : ℝ) ^ (-r / (d : ℝ)) = 1 := by
      rw [← Real.rpow_add hn_pos, show r / (d : ℝ) + -r / (d : ℝ) = 0 by ring, Real.rpow_zero]
    calc ENNReal.ofReal ((n : ℝ) ^ (r / (d : ℝ))) *
          optQuantizationDistortion (seminormDist N) ν Set.univ r n
      _ ≤ ENNReal.ofReal ((n : ℝ) ^ (r / (d : ℝ))) *
            (ENNReal.ofReal (C_P ^ r) * ENNReal.ofReal ((n : ℝ) ^ (-r / (d : ℝ))) *
              ENNReal.ofReal ε ^ (r / (r + δ))) :=
          mul_le_mul_right (hp.trans (mul_le_mul_right
            (ENNReal.rpow_le_rpow hmom_all (by positivity)) _)) _
      _ = ENNReal.ofReal (C_P ^ r * ε ^ (r / (r + δ))) := by
          rw [ENNReal.ofReal_rpow_of_nonneg hε_pos.le (by positivity),
            ← ENNReal.ofReal_mul (Real.rpow_nonneg hCP_pos.le r),
            ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hCP_pos.le r)
              (Real.rpow_nonneg hn_pos.le _)),
            ← ENNReal.ofReal_mul (Real.rpow_nonneg hn_pos.le _)]
          congr 1
          calc (n : ℝ) ^ (r / (d : ℝ)) * (C_P ^ r * (n : ℝ) ^ (-r / (d : ℝ)) * ε ^ (r / (r + δ)))
            _ = C_P ^ r * ((n : ℝ) ^ (r / (d : ℝ)) * (n : ℝ) ^ (-r / (d : ℝ))) *
                ε ^ (r / (r + δ)) := by ring
            _ = C_P ^ r * ε ^ (r / (r + δ)) := by rw [hmul_n, mul_one]
      _ ≤ ENNReal.ofReal (c2 * ε ^ (r / (r + δ))) := by
          refine ENNReal.ofReal_le_ofReal ?_
          dsimp [c2]
          have h14 : (1 : ℝ) ≤ (4 : ℝ) ^ (r / (d : ℝ)) :=
            Real.one_le_rpow (by norm_num) (div_pos hr hd_pos).le
          calc C_P ^ r * ε ^ (r / (r + δ))
            _ ≤ C_P ^ r * (4 : ℝ) ^ (r / (d : ℝ)) * ε ^ (r / (r + δ)) := by
              have := mul_le_mul_of_nonneg_left h14 (Real.rpow_nonneg hCP_pos.le r)
              nlinarith [Real.rpow_nonneg hε_pos.le (r / (r + δ))]
      _ ≤ ENNReal.ofReal (c1 * ε ^ (r / (d : ℝ)) + c2 * ε ^ (r / (r + δ))) :=
          ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left (by positivity))
      _ ≤ ENNReal.ofReal η := ENNReal.ofReal_le_ofReal hε_sum_le
      _ ≤ η_enn := hη_le

/-- **Singular Measure Decay** (`lem:vq-singular-decay`): if `ν` is a finite Borel measure on
`ℝ^d` (`1 ≤ d`) singular with respect to Lebesgue measure with finite `(r + δ)`-th moment
(`0 < r`, `0 < δ`), then `n^(r/d) e_{r,n}(ν, N)^r → 0` as `n → ∞`. -/
theorem tendsto_optQuantizationDistortion_singular {d : ℕ} (hd : 1 ≤ d)
    (N : Seminorm ℝ (EuclideanSpace ℝ (Fin d))) (hN : ∀ x, N x = 0 → x = 0)
    {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ)
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure ν]
    (hν : ν ⟂ₘ volume) (hmom : ∫⁻ ξ, ENNReal.ofReal (N ξ) ^ (r + δ) ∂ν < ⊤) :
    Tendsto (fun n : ℕ ↦
        ENNReal.ofReal ((n : ℝ) ^ (r / (d : ℝ))) *
          optQuantizationDistortion (seminormDist N) ν Set.univ r n)
      atTop (𝓝 0) := by
  by_cases h0 : ν Set.univ = 0
  · have hzero : ν = 0 := Measure.measure_univ_eq_zero.mp h0
    refine tendsto_atTop_of_eventually_const (i₀ := 1) fun n hn ↦ ?_
    have hopt0 : optQuantizationDistortion (seminormDist N) ν Set.univ r n = 0 := by
      refine le_antisymm ?_ bot_le
      refine (optQuantizationDistortion_le_of_subset (seminormDist N) ν Set.univ r
        (Set.subset_univ _) (Finset.singleton_nonempty 0) (by simpa using hn)).trans ?_
      simp [hzero]
    simp [hopt0]
  · let p : ℝ≥0∞ := ν Set.univ
    have hp0 : p ≠ 0 := h0
    have hptop : p ≠ ⊤ := measure_ne_top ν Set.univ
    let ν₁ : Measure (EuclideanSpace ℝ (Fin d)) := p⁻¹ • ν
    have hν₁_univ : ν₁ Set.univ = 1 := by simp [ν₁, p, ENNReal.inv_mul_cancel hp0 hptop]
    have hν₁_sing : ν₁ ⟂ₘ volume := hν.smul p⁻¹
    have hν₁_mom : ∫⁻ ξ, ENNReal.ofReal (N ξ) ^ (r + δ) ∂ν₁ < ⊤ := by
      simp only [ν₁, lintegral_smul_measure, smul_eq_mul]
      exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (pos_iff_ne_zero.mpr hp0)) hmom
    have htend := tendsto_optQuantizationDistortion_singular_subprob hd N hN hr hδ ν₁
      hν₁_univ.le hν₁_sing hν₁_mom
    have hν_eq : ν = p • ν₁ := by
      simp [ν₁, smul_smul, ENNReal.mul_inv_cancel hp0 hptop]
    have heq : (fun n : ℕ ↦ ENNReal.ofReal ((n : ℝ) ^ (r / (d : ℝ))) *
        optQuantizationDistortion (seminormDist N) ν Set.univ r n) =
        fun n : ℕ ↦ p * (ENNReal.ofReal ((n : ℝ) ^ (r / (d : ℝ))) *
          optQuantizationDistortion (seminormDist N) ν₁ Set.univ r n) := by
      ext n
      conv_lhs => rw [hν_eq, optQuantizationDistortion_smul_measure _ _ _ hp0 hptop r n]
      ring
    rw [heq]
    simpa using ENNReal.Tendsto.const_mul htend (Or.inr hptop)

/-- Singular measure decay formulated with `‖ξ‖ₑ ^ (r + δ)` moment finiteness. -/
theorem tendsto_optQuantizationDistortion_singular_of_enorm {d : ℕ} (hd : 1 ≤ d)
    (N : Seminorm ℝ (EuclideanSpace ℝ (Fin d))) (hN : ∀ x, N x = 0 → x = 0)
    {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ)
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure ν]
    (hν : ν ⟂ₘ volume) (hmom : ∫⁻ ξ, ‖ξ‖ₑ ^ (r + δ) ∂ν < ⊤) :
    Tendsto (fun n : ℕ ↦
        ENNReal.ofReal ((n : ℝ) ^ (r / (d : ℝ))) *
          optQuantizationDistortion (seminormDist N) ν Set.univ r n)
      atTop (𝓝 0) :=
  tendsto_optQuantizationDistortion_singular hd N hN hr hδ ν hν
    ((lintegral_seminorm_rpow_lt_top_iff_enorm N hN ν (add_pos hr hδ).le).mpr hmom)

end SingularDecay

end InformationTheory

end
