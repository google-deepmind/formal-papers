/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.DiracProba
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic
public import TauCeti.Probability.Process.EmpiricalMeasure

import Mathlib.MeasureTheory.Group.AddCircle
import Mathlib.MeasureTheory.Integral.Pi
import PaperLib.MeasureTheory.OptimalTransport.DyadicMultiscale
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Measurable
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Quantization

/-!
# Quantitative Empirical Wasserstein Convergence Rates on Compact $\ell^1$ Tori

This module proves quantitative finite-sample upper and lower bounds, under standard Lean axioms,
for the Wasserstein distance between empirical measures of finite samples and probability laws on
the $d$-dimensional $\ell^1$ torus `PiLp 1 (fun _ : Fin d ↦ AddCircle L)` of period $L > 0$:

1. **Degenerate Dirac base case**
   (`MeasureTheory.wassersteinEDist_empiricalMeasureOfFintype_const`): a constant sample at $x_0$
   has zero $p$-Wasserstein distance to `diracProba x₀`.
2. **Volume-packing quantization lower bound**
   (`MeasureTheory.le_wassersteinEDist_empirical_haarAddCircle`): for any $d \ge 1$, $L > 0$,
   $p \ge 1$, and any deterministic $N$-point configuration on the $\ell^1$ torus, the
   $p$-Wasserstein distance to the product normalized Haar measure is bounded below by
   $(L / 8) N^{-1/d}$.
3. **Multiscale dyadic empirical $W_2^2$ rate in dimension $d > 4$**
   (`MeasureTheory.exists_empirical_wassersteinEDist_sq_le_piLp_addCircle` and
   `MeasureTheory.exists_empirical_wassersteinEDist_sq_le_add_inv_sqrt`): following the multiscale
   dyadic partition coupling of Fournier and Guillin (2015), for $d > 4$ and $L > 0$ there exists a
   constant $C > 0$ depending only on $d$ and $L$ such that for any probability measure $\mu$ on
   the $\ell^1$ torus and any i.i.d. sample $X_1, \dots, X_N \sim \mu$,
   $\mathbb{E}[W_2(\hat{\mu}_N, \mu)^2] \le C N^{-2/d}$.

## Main results

- `MeasureTheory.wassersteinEDist_empiricalMeasureOfFintype_const`
- `MeasureTheory.le_wassersteinEDist_empirical_haarAddCircle`
- `MeasureTheory.exists_empirical_wassersteinEDist_sq_le_piLp_addCircle`
- `MeasureTheory.exists_empirical_wassersteinEDist_sq_le_add_inv_sqrt`

## References

- N. Fournier and A. Guillin, *On the rate of convergence in Wasserstein distance of the empirical
  measure*, Probab. Theory Relat. Fields **162** (2015), no. 3--4, 707--738,
  doi:10.1007/s00440-014-0583-7.
- J. Weed and F. Bach, *Sharp asymptotic and finite-sample rates of convergence of empirical
  measures in Wasserstein distance*, Bernoulli **25** (2019), no. 4A, 2620--2648,
  doi:10.3150/18-bej1065.
- C. Villani, *Optimal Transport: Old and New*, Grundlehren der mathematischen Wissenschaften
  **338**, Springer-Verlag, Berlin (2009), doi:10.1007/978-3-540-71050-9, ISBN 978-3-540-71049-3.
- G. Peyré and M. Cuturi, *Computational Optimal Transport*, now Publishers Inc. (2019),
  doi:10.1561/9781680835519, ISBN 978-1-68083-550-2.
* Anderson Melchor Hernandez, Davide Pastorello, Giacomo De Palma, *Mean-field limit from
  general mixtures of experts to quantum neural networks*, arXiv:2501.14660 (2025) (source
  licensed under CC BY 4.0).

## Tags

optimal transport, Wasserstein distance, empirical measure, torus, convergence rate
-/

public section

noncomputable section

open Filter Function Set Topology
open scoped ENNReal NNReal

namespace MeasureTheory

/-! ### 1. Constant-sample Dirac identity -/

/-- The empirical measure of a constant finite sample at `x₀` has zero `p`-Wasserstein distance to
the Dirac probability measure at `x₀`. -/
theorem wassersteinEDist_empiricalMeasureOfFintype_const
    {X : Type*} [PseudoEMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [SecondCountableTopology X] {κ : Type*} [Fintype κ] [Nonempty κ] (p : ℝ≥0∞) (x₀ : X) :
    TauCeti.wassersteinEDist p
      ((TauCeti.Probability.empiricalMeasureOfFintype (fun _ : κ ↦ x₀) :
        ProbabilityMeasure X) : Measure X)
      (diracProba x₀ : Measure X) = 0 := by
  have hemp : ((TauCeti.Probability.empiricalMeasureOfFintype (fun _ : κ ↦ x₀) :
      ProbabilityMeasure X) : Measure X) = Measure.dirac x₀ := by
    rw [TauCeti.Probability.empiricalMeasureOfFintype_toMeasure, Finset.sum_const,
      Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ≥0∞, smul_smul,
      ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
        (ENNReal.natCast_ne_top _), one_smul]
  have hdirac : (diracProba x₀ : Measure X) = Measure.dirac x₀ := rfl
  rw [hemp, hdirac]
  exact TauCeti.wassersteinEDist_self_of_measurable_edist measurable_edist p (Measure.dirac x₀)

/-! ### 2. Torus diameter and Haar volume-packing lower bound -/

private lemma dist_piLp_addCircle_le {d : ℕ} {L : ℝ} [hL : Fact (0 < L)]
    (x y : PiLp 1 (fun _ : Fin d ↦ AddCircle L)) :
    dist x y ≤ (d : ℝ) * L := by
  rw [PiLp.dist_eq_sum (by norm_num : 0 < (1 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_one, div_one, Real.rpow_one]
  calc
    ∑ k : Fin d, dist (WithLp.ofLp x k) (WithLp.ofLp y k)
        ≤ ∑ _k : Fin d, L := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          rw [dist_eq_norm]
          calc
            ‖WithLp.ofLp x k - WithLp.ofLp y k‖ ≤ |L| / 2 :=
              AddCircle.norm_le_half_period L hL.out.ne'
            _ = L / 2 := by rw [abs_of_pos hL.out]
            _ ≤ L := by linarith [hL.out]
    _ = (d : ℝ) * L := by simp

private lemma wassersteinEDist_piLp_addCircle_le_diam {d : ℕ} {L : ℝ} [Fact (0 < L)]
    (p : ℝ≥0∞) (μ ν : Measure (PiLp 1 (fun _ : Fin d ↦ AddCircle L)))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    TauCeti.wassersteinEDist p μ ν ≤ ENNReal.ofReal ((d : ℝ) * L) := by
  refine (TauCeti.wassersteinEDist_le (TauCeti.isCoupling_prod μ ν) p).trans ?_
  have hmeas : AEStronglyMeasurable
      (fun z : PiLp 1 (fun _ : Fin d ↦ AddCircle L) × PiLp 1 (fun _ : Fin d ↦ AddCircle L) ↦
        edist z.1 z.2) (μ.prod ν) :=
    measurable_edist.aestronglyMeasurable
  refine (eLpNorm_le_of_ae_eNorm_bound (C := ENNReal.ofReal ((d : ℝ) * L)) hmeas ?_).trans ?_
  · exact Filter.Eventually.of_forall fun z ↦ by
      rw [eNorm_eq_self, edist_dist]
      exact ENNReal.ofReal_le_ofReal (dist_piLp_addCircle_le z.1 z.2)
  · simp [measure_univ]

private lemma haarAddCircle_closedBall {L : ℝ} [hL : Fact (0 < L)] (c : AddCircle L)
    {r : ℝ} (hrL : 2 * r ≤ L) :
    (AddCircle.haarAddCircle : Measure (AddCircle L)) (Metric.closedBall c r) =
      ENNReal.ofReal (2 * r / L) := by
  have hvol := congrArg (fun m : Measure (AddCircle L) ↦ m (Metric.closedBall c r))
    (AddCircle.volume_eq_smul_haarAddCircle (T := L))
  rw [smul_apply, smul_eq_mul, AddCircle.volume_closedBall, min_eq_right hrL] at hvol
  have hrew : ENNReal.ofReal (2 * r) = ENNReal.ofReal L * ENNReal.ofReal (2 * r / L) := by
    rw [← ENNReal.ofReal_mul hL.out.le, mul_div_cancel₀ _ hL.out.ne']
  rw [hrew] at hvol
  exact (ENNReal.mul_right_inj (ENNReal.ofReal_pos.mpr hL.out).ne' ENNReal.ofReal_ne_top).mp
    hvol.symm

private lemma haarAddCircle_piLp_closedBall_le {d : ℕ} {L : ℝ} [hL : Fact (0 < L)]
    (c : PiLp 1 (fun _ : Fin d ↦ AddCircle L)) {r : ℝ} (hr0 : 0 ≤ r) (hrL : 2 * r ≤ L) :
    ((Measure.pi fun _ : Fin d ↦ (AddCircle.haarAddCircle : Measure (AddCircle L))).map
        (WithLp.toLp 1)) (Metric.closedBall c r) ≤
      ENNReal.ofReal ((2 * r / L) ^ d) := by
  have hL_pos : 0 < L := hL.out
  let S : Set (Fin d → AddCircle L) :=
    Set.univ.pi fun k : Fin d ↦ Metric.closedBall (WithLp.ofLp c k) r
  have hS_meas : MeasurableSet S := MeasurableSet.univ_pi fun _ ↦ measurableSet_closedBall
  have hsub : Metric.closedBall c r ⊆ (WithLp.ofLp (p := 1)) ⁻¹' S := fun y hy k _ ↦ by
    rw [Metric.mem_closedBall] at hy ⊢
    have hsum : dist y c = ∑ j : Fin d, dist (WithLp.ofLp y j) (WithLp.ofLp c j) := by
      rw [PiLp.dist_eq_sum (by norm_num : 0 < (1 : ℝ≥0∞).toReal)]
      simp only [ENNReal.toReal_one, div_one, Real.rpow_one]
    exact (Finset.single_le_sum (fun j _ ↦ dist_nonneg) (Finset.mem_univ k)).trans
      (hsum ▸ hy)
  have hpre : (WithLp.toLp 1) ⁻¹' ((WithLp.ofLp (p := 1)) ⁻¹' S) = S := rfl
  calc
    ((Measure.pi fun _ : Fin d ↦ (AddCircle.haarAddCircle : Measure (AddCircle L))).map
        (WithLp.toLp 1)) (Metric.closedBall c r)
        ≤ ((Measure.pi fun _ : Fin d ↦ (AddCircle.haarAddCircle : Measure (AddCircle L))).map
            (WithLp.toLp 1)) ((WithLp.ofLp (p := 1)) ⁻¹' S) := measure_mono hsub
    _ = (Measure.pi fun _ : Fin d ↦ (AddCircle.haarAddCircle : Measure (AddCircle L))) S := by
          rw [Measure.map_apply (WithLp.measurable_toLp 1 _)
            ((WithLp.measurable_ofLp 1 _) hS_meas), hpre]
    _ = ∏ k : Fin d, (AddCircle.haarAddCircle : Measure (AddCircle L))
          (Metric.closedBall (WithLp.ofLp c k) r) := Measure.pi_pi _ _
    _ = (ENNReal.ofReal (2 * r / L)) ^ d := by
          simp [haarAddCircle_closedBall _ hrL]
    _ = ENNReal.ofReal ((2 * r / L) ^ d) :=
          (ENNReal.ofReal_pow (by positivity) d).symm

/-- **Volume-packing quantization lower bound on the compact $\ell^1$ torus.**
For $d \ge 1$, period $L > 0$, exponent $p \ge 1$, and any deterministic $N$-point configuration
`x : Fin N → PiLp 1 (fun _ : Fin d ↦ AddCircle L)`, the $p$-Wasserstein distance from the
empirical measure of `x` to the product normalized Haar measure is at least $(L / 8) N^{-1/d}$. -/
theorem le_wassersteinEDist_empirical_haarAddCircle
    {d : ℕ} (hd : 1 ≤ d) {L : ℝ} [hL : Fact (0 < L)] {p : ℝ≥0∞} (hp : 1 ≤ p)
    {N : ℕ} [NeZero N] (x : Fin N → PiLp 1 (fun _ : Fin d ↦ AddCircle L)) :
    (L / 8) * (N : ℝ) ^ (-(1 : ℝ) / (d : ℝ)) ≤
      (TauCeti.wassersteinEDist p
        ((TauCeti.Probability.empiricalMeasureOfFintype x :
          ProbabilityMeasure (PiLp 1 (fun _ : Fin d ↦ AddCircle L))) : Measure _)
        ((Measure.pi fun _ : Fin d ↦ (AddCircle.haarAddCircle : Measure (AddCircle L))).map
          (WithLp.toLp 1))).toReal := by
  let T := PiLp 1 (fun _ : Fin d ↦ AddCircle L)
  let emp : Measure T := (TauCeti.Probability.empiricalMeasureOfFintype x : ProbabilityMeasure T)
  let haarProd : Measure T :=
    (Measure.pi fun _ : Fin d ↦ (AddCircle.haarAddCircle : Measure (AddCircle L))).map
      (WithLp.toLp 1)
  have hhaar_prob : IsProbabilityMeasure haarProd :=
    ⟨by rw [Measure.map_apply (WithLp.measurable_toLp 1 _) MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩
  have hL_pos : 0 < L := hL.out
  have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hN_one : 1 ≤ (N : ℝ) := by exact_mod_cast NeZero.one_le
  have hd_pos : 0 < (d : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hd)
  -- Step 1: Bound the Haar measure of each radius-r closed ball around the sample points.
  let r : ℝ := (L / 4) * (N : ℝ) ^ (-(1 : ℝ) / (d : ℝ))
  have hr_pos : 0 < r := by positivity
  have hr_le : r ≤ L / 4 := by
    have hexp : -(1 : ℝ) / (d : ℝ) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by norm_num) hd_pos.le
    calc
      r ≤ (L / 4) * 1 :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_one_of_one_le_of_nonpos hN_one hexp)
          (by positivity)
      _ = L / 4 := mul_one _
  have h2r_le : 2 * r ≤ L := by linarith
  have hball_le : ∀ i : Fin N,
      haarProd (Metric.closedBall (x i) r) ≤ ENNReal.ofReal ((1 / 2) * (N : ℝ)⁻¹) := fun i ↦ by
    refine (haarAddCircle_piLp_closedBall_le (x i) hr_pos.le h2r_le).trans
      (ENNReal.ofReal_le_ofReal ?_)
    have h2rL : 2 * r / L = (1 / 2) * (N : ℝ) ^ (-(1 : ℝ) / (d : ℝ)) := by
      dsimp only [r]; field_simp [hL_pos.ne']; ring
    have hhalf : (1 / 2 : ℝ) ^ d ≤ 1 / 2 :=
      (pow_le_pow_of_le_one (a := (1 / 2 : ℝ)) (by norm_num) (by norm_num) hd).trans_eq
        (pow_one _)
    rw [h2rL, mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ _),
      ← Real.rpow_mul hN_pos.le, div_mul_cancel₀ _ hd_pos.ne', Real.rpow_neg_one]
    exact mul_le_mul_of_nonneg_right hhalf (by positivity)
  -- Step 2: By union bound, at least half the Haar mass lies at distance > r from the sample.
  let U : Set T := ⋃ i : Fin N, Metric.closedBall (x i) r
  have hU_meas : MeasurableSet U := MeasurableSet.iUnion fun _ ↦ measurableSet_closedBall
  have hU_le : haarProd U ≤ ENNReal.ofReal (1 / 2) := by
    calc
      haarProd U ≤ ∑ i : Fin N, haarProd (Metric.closedBall (x i) r) :=
        measure_iUnion_fintype_le haarProd _
      _ ≤ ∑ _i : Fin N, ENNReal.ofReal ((1 / 2) * (N : ℝ)⁻¹) :=
        Finset.sum_le_sum fun i _ ↦ hball_le i
      _ = ENNReal.ofReal (1 / 2) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← ENNReal.ofReal_nsmul,
          nsmul_eq_mul, mul_comm, mul_assoc, inv_mul_cancel₀ hN_pos.ne', mul_one]
  have hUc_ge : ENNReal.ofReal (1 / 2) ≤ haarProd Uᶜ := by
    have hsum : haarProd U + haarProd Uᶜ = ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 2) := by
      rw [measure_add_measure_compl hU_meas, measure_univ, ← ENNReal.ofReal_add (by norm_num)
        (by norm_num)]
      norm_num
    have hle : ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 2) ≤
        ENNReal.ofReal (1 / 2) + haarProd Uᶜ := by
      calc
        ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 2)
            = haarProd U + haarProd Uᶜ := hsum.symm
        _ ≤ ENNReal.ofReal (1 / 2) + haarProd Uᶜ := by gcongr
    exact (ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).mp hle
  -- Step 3: Convert the distance-to-support lower bound into a W_1 <= W_p bound.
  have hemp_supp : ∀ᵐ y ∂emp, y ∈ Set.range x := by
    rw [ae_iff]
    have hfin : {a : T | a ∉ Set.range x} = ((Finset.univ.image x : Finset T) : Set T)ᶜ := by
      ext y; simp
    rw [hfin, TauCeti.Probability.empiricalMeasureOfFintype_apply
      (Finset.measurableSet _).compl]
    simp
  have hinf_ge : ∀ y ∈ Uᶜ, ENNReal.ofReal r ≤ Metric.infEDist y (Set.range x) := fun y hy ↦ by
    refine Metric.le_infEDist.mpr fun z hz ↦ ?_
    rcases hz with ⟨i, rfl⟩
    have hnot : y ∉ Metric.closedBall (x i) r := fun hmem ↦ hy (Set.mem_iUnion.mpr ⟨i, hmem⟩)
    rw [Metric.mem_closedBall, not_le] at hnot
    rw [edist_dist]
    exact ENNReal.ofReal_le_ofReal hnot.le
  have hW_ge : ENNReal.ofReal ((L / 8) * (N : ℝ) ^ (-(1 : ℝ) / (d : ℝ))) ≤
      TauCeti.wassersteinEDist p emp haarProd := by
    have hprod : ENNReal.ofReal ((L / 8) * (N : ℝ) ^ (-(1 : ℝ) / (d : ℝ))) =
        ENNReal.ofReal r * ENNReal.ofReal (1 / 2) := by
      rw [← ENNReal.ofReal_mul hr_pos.le]; congr 1; dsimp only [r]; ring
    calc
      ENNReal.ofReal ((L / 8) * (N : ℝ) ^ (-(1 : ℝ) / (d : ℝ)))
          = ENNReal.ofReal r * ENNReal.ofReal (1 / 2) := hprod
      _ ≤ ENNReal.ofReal r * haarProd Uᶜ := by gcongr
      _ = ∫⁻ _y in Uᶜ, ENNReal.ofReal r ∂haarProd := (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ y in Uᶜ, Metric.infEDist y (Set.range x) ∂haarProd :=
            setLIntegral_mono' hU_meas.compl hinf_ge
      _ ≤ ∫⁻ y, Metric.infEDist y (Set.range x) ∂haarProd :=
            setLIntegral_le_lintegral _ _
      _ = eLpNorm (fun y : T ↦ Metric.infEDist y (Set.range x)) 1 haarProd := by
            rw [eLpNorm_one_eq_lintegral_eNorm
              Metric.continuous_infEDist.measurable.aestronglyMeasurable]
            simp
      _ ≤ TauCeti.wassersteinEDist 1 haarProd emp :=
            TauCeti.eLpNorm_infEDist_le_wassersteinEDist hemp_supp 1
      _ = TauCeti.wassersteinEDist 1 emp haarProd :=
            TauCeti.wassersteinEDist_comm measurable_edist 1 haarProd emp
      _ ≤ TauCeti.wassersteinEDist p emp haarProd :=
            TauCeti.wassersteinEDist_mono_exponent hp emp haarProd
  have hW_fin : TauCeti.wassersteinEDist p emp haarProd ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (wassersteinEDist_piLp_addCircle_le_diam p emp haarProd)
  exact (ENNReal.ofReal_le_iff_le_toReal hW_fin).mp hW_ge

/-! ### 3. Multiscale dyadic empirical $W_2^2$ upper bound in dimension $d > 4$ -/

private abbrev TorusDyadicIdx (d k : ℕ) : Type := Fin d → Fin (2 ^ k)

private def circleDyadicCell (L : ℝ) [Fact (0 < L)] (k : ℕ) (m : Fin (2 ^ k)) :
    Set (AddCircle L) :=
  {z | (AddCircle.equivIco L 0 z : ℝ) ∈
    Set.Ico ((m.val : ℝ) * L / (2 : ℝ) ^ k) (((m.val : ℝ) + 1) * L / (2 : ℝ) ^ k)}

private def torusDyadicCell (d : ℕ) (L : ℝ) [Fact (0 < L)] (k : ℕ) (w : TorusDyadicIdx d k) :
    Set (PiLp 1 (fun _ : Fin d ↦ AddCircle L)) :=
  {x | ∀ j : Fin d, WithLp.ofLp x j ∈ circleDyadicCell L k (w j)}

private lemma measurableSet_torusDyadicCell {d : ℕ} {L : ℝ} [Fact (0 < L)] (k : ℕ)
    (w : TorusDyadicIdx d k) :
    MeasurableSet (torusDyadicCell d L k w) := by
  have heq : torusDyadicCell d L k w =
      ⋂ j : Fin d, (fun x : PiLp 1 (fun _ : Fin d ↦ AddCircle L) ↦
        (AddCircle.equivIco L 0 (WithLp.ofLp x j) : ℝ)) ⁻¹'
        Set.Ico (((w j).val : ℝ) * L / (2 : ℝ) ^ k)
          ((((w j).val : ℝ) + 1) * L / (2 : ℝ) ^ k) := by
    ext x; simp [torusDyadicCell, circleDyadicCell]
  rw [heq]
  refine MeasurableSet.iInter fun j ↦ ?_
  have hm : Measurable fun x : PiLp 1 (fun _ : Fin d ↦ AddCircle L) ↦
      (AddCircle.equivIco L 0 (WithLp.ofLp x j) : ℝ) :=
    measurable_subtypeVal.comp ((AddCircle.measurableEquivIco (T := L) 0).measurable.comp
      ((measurable_pi_apply j).comp (WithLp.measurable_ofLp 1 _)))
  exact hm measurableSet_Ico

private lemma pairwise_disjoint_torusDyadicCell {d : ℕ} {L : ℝ} [hL : Fact (0 < L)] (k : ℕ) :
    Pairwise (Disjoint on torusDyadicCell d L k) := by
  intro w₁ w₂ hw
  rw [Function.onFun, Set.disjoint_left]
  intro x hx₁ hx₂
  have ⟨j, hj⟩ : ∃ j : Fin d, w₁ j ≠ w₂ j := by
    by_contra! h
    exact hw (funext h)
  have h₁ := hx₁ j
  have h₂ := hx₂ j
  simp only [circleDyadicCell, Set.mem_ofPred_eq, Set.mem_Ico] at h₁ h₂
  have hL_pos : 0 < L := hL.out
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hj) with hlt | hgt
  · have hle : (((w₁ j).val : ℝ) + 1) * L / (2 : ℝ) ^ k ≤
        ((w₂ j).val : ℝ) * L / (2 : ℝ) ^ k := by
      have hn : ((w₁ j).val : ℝ) + 1 ≤ ((w₂ j).val : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      gcongr
    linarith
  · have hle : (((w₂ j).val : ℝ) + 1) * L / (2 : ℝ) ^ k ≤
        ((w₁ j).val : ℝ) * L / (2 : ℝ) ^ k := by
      have hn : ((w₂ j).val : ℝ) + 1 ≤ ((w₁ j).val : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
      gcongr
    linarith

private lemma exists_mem_circleDyadicCell {L : ℝ} [hL : Fact (0 < L)] (k : ℕ) (z : AddCircle L) :
    ∃ m : Fin (2 ^ k), z ∈ circleDyadicCell L k m := by
  let u : ℝ := (AddCircle.equivIco L 0 z : ℝ)
  have hu_mem := (AddCircle.equivIco L 0 z).property
  have hu0 : 0 ≤ u := hu_mem.1
  have huL : u < L := by simpa using hu_mem.2
  have hL_pos : 0 < L := hL.out
  let s : ℝ := L / (2 : ℝ) ^ k
  have hs : 0 < s := by positivity
  let n : ℕ := ⌊u / s⌋₊
  have hns_le : (n : ℝ) ≤ u / s := Nat.floor_le (div_nonneg hu0 hs.le)
  have hlt_ns : u / s < (n : ℝ) + 1 := Nat.lt_floor_add_one (u / s)
  have hus_lt : u / s < ((2 ^ k : ℕ) : ℝ) := by
    rw [div_lt_iff₀ hs]; push_cast; dsimp only [s]; rwa [mul_div_cancel₀ _ (by positivity)]
  have hn : n < 2 ^ k := by exact_mod_cast hns_le.trans_lt hus_lt
  refine ⟨⟨n, hn⟩, ?_, ?_⟩
  · exact (mul_div_assoc (n : ℝ) L _).trans_le ((le_div_iff₀ hs).mp hns_le)
  · exact ((div_lt_iff₀ hs).mp hlt_ns).trans_eq (mul_div_assoc ((n : ℝ) + 1) L _).symm

private lemma iUnion_torusDyadicCell (d : ℕ) {L : ℝ} [Fact (0 < L)] (k : ℕ) :
    (⋃ w : TorusDyadicIdx d k, torusDyadicCell d L k w) = Set.univ := by
  ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  choose w hw using fun j : Fin d ↦ exists_mem_circleDyadicCell k (WithLp.ofLp x j)
  exact ⟨w, hw⟩

private lemma ediam_torusDyadicCell_le {d : ℕ} {L : ℝ} [Fact (0 < L)] (k : ℕ)
    (w : TorusDyadicIdx d k) :
    Metric.ediam (torusDyadicCell d L k w) ≤ ENNReal.ofReal ((d : ℝ) * L / (2 : ℝ) ^ k) := by
  refine Metric.ediam_le_iff.mpr fun x hx y hy ↦ ?_
  rw [edist_dist]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [PiLp.dist_eq_sum (by norm_num : 0 < (1 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_one, div_one, Real.rpow_one]
  calc
    ∑ j : Fin d, dist (WithLp.ofLp x j) (WithLp.ofLp y j)
        ≤ ∑ _j : Fin d, (L / (2 : ℝ) ^ k) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          let u : ℝ := (AddCircle.equivIco L 0 (WithLp.ofLp x j) : ℝ)
          let v : ℝ := (AddCircle.equivIco L 0 (WithLp.ofLp y j) : ℝ)
          have hxj := hx j
          have hyj := hy j
          simp only [circleDyadicCell, Set.mem_ofPred_eq, Set.mem_Ico] at hxj hyj
          have habs : |u - v| ≤ L / (2 : ℝ) ^ k := by
            rw [abs_sub_le_iff]
            have hspan : (((w j).val : ℝ) + 1) * L / (2 : ℝ) ^ k -
                ((w j).val : ℝ) * L / (2 : ℝ) ^ k = L / (2 : ℝ) ^ k := by ring
            constructor <;> linarith [hxj.1, hxj.2, hyj.1, hyj.2]
          have hxu : (u : AddCircle L) = WithLp.ofLp x j := AddCircle.coe_equivIco
          have hyv : (v : AddCircle L) = WithLp.ofLp y j := AddCircle.coe_equivIco
          rw [dist_eq_norm, ← hxu, ← hyv, ← QuotientAddGroup.mk_sub]
          exact (QuotientAddGroup.norm_mk_le_norm.trans_eq (Real.norm_eq_abs _)).trans habs
    _ = (d : ℝ) * L / (2 : ℝ) ^ k := by simp [mul_div_assoc]

private lemma torusDyadicCell_succ_subset_parent {d : ℕ} {L : ℝ} [hL : Fact (0 < L)]
    (k : ℕ) (w : TorusDyadicIdx d (k + 1)) :
    torusDyadicCell d L (k + 1) w ⊆ torusDyadicCell d L k (fun j ↦
      ⟨(w j).val / 2, Nat.div_lt_of_lt_mul (by rw [mul_comm, ← pow_succ]; exact (w j).isLt)⟩) := by
  intro x hx j
  have hxj := hx j
  simp only [circleDyadicCell, Set.mem_ofPred_eq, Set.mem_Ico] at hxj ⊢
  have hL_pos : 0 < L := hL.out
  have hlo_nat : 2 * ((w j).val / 2) ≤ (w j).val := by omega
  have hhi_nat : (w j).val + 1 ≤ 2 * ((w j).val / 2 + 1) := by omega
  have hlo : (((w j).val / 2 : ℕ) : ℝ) * L / (2 : ℝ) ^ k ≤
      ((w j).val : ℝ) * L / (2 : ℝ) ^ (k + 1) := by
    have hcast : 2 * (((w j).val / 2 : ℕ) : ℝ) ≤ ((w j).val : ℝ) := by exact_mod_cast hlo_nat
    calc
      (((w j).val / 2 : ℕ) : ℝ) * L / (2 : ℝ) ^ k
          = (2 * (((w j).val / 2 : ℕ) : ℝ)) * L / (2 : ℝ) ^ (k + 1) := by
              rw [pow_succ (2 : ℝ) k]; ring
      _ ≤ ((w j).val : ℝ) * L / (2 : ℝ) ^ (k + 1) := by gcongr
  have hhi : (((w j).val : ℝ) + 1) * L / (2 : ℝ) ^ (k + 1) ≤
      ((((w j).val / 2 : ℕ) : ℝ) + 1) * L / (2 : ℝ) ^ k := by
    have hcast : ((w j).val : ℝ) + 1 ≤ 2 * ((((w j).val / 2 : ℕ) : ℝ) + 1) := by
      exact_mod_cast hhi_nat
    calc
      (((w j).val : ℝ) + 1) * L / (2 : ℝ) ^ (k + 1)
          ≤ (2 * ((((w j).val / 2 : ℕ) : ℝ) + 1)) * L / (2 : ℝ) ^ (k + 1) := by gcongr
      _ = ((((w j).val / 2 : ℕ) : ℝ) + 1) * L / (2 : ℝ) ^ k := by
            rw [pow_succ (2 : ℝ) k]; ring
  exact ⟨hlo.trans hxj.1, hxj.2.trans_le hhi⟩

private lemma isMultiscalePartition_torusDyadicCell (d : ℕ) {L : ℝ} [hL : Fact (0 < L)]
    (kStar : ℕ) :
    IsMultiscalePartition kStar (TorusDyadicIdx d) (torusDyadicCell d L)
      (fun k ↦ (d : ℝ) * L / (2 : ℝ) ^ k) where
  measurable_cell _ _ w := measurableSet_torusDyadicCell _ w
  pairwise_disjoint _ _ := pairwise_disjoint_torusDyadicCell _
  iUnion_eq_univ _ _ := iUnion_torusDyadicCell d _
  level_zero_unique :=
    ⟨{ default := fun _ ↦ ⟨0, by positivity⟩
       uniq := fun w ↦ funext fun j ↦ Fin.ext (Nat.lt_one_iff.mp (w j).isLt) }⟩
  r_nonneg _ _ := by have := hL.out; positivity
  diam_le _ _ w := ediam_torusDyadicCell_le _ w
  nested k _ w v := by
    let p : TorusDyadicIdx d k := fun j ↦
      ⟨(w j).val / 2, Nat.div_lt_of_lt_mul (by rw [mul_comm, ← pow_succ]; exact (w j).isLt)⟩
    have hsub : torusDyadicCell d L (k + 1) w ⊆ torusDyadicCell d L k p :=
      torusDyadicCell_succ_subset_parent k w
    by_cases hpv : p = v
    · subst hpv; exact Or.inl hsub
    · exact Or.inr ((pairwise_disjoint_torusDyadicCell k hpv).mono_left hsub)

private lemma integral_abs_le_sqrt_integral_sq {α : Type*} [MeasurableSpace α] (P : Measure α)
    [IsProbabilityMeasure P] {g : α → ℝ} (hg2 : Integrable (fun x ↦ g x ^ 2) P)
    (hg1 : Integrable g P) :
    ∫ x, |g x| ∂P ≤ Real.sqrt (∫ x, g x ^ 2 ∂P) := by
  let m : ℝ := ∫ x, |g x| ∂P
  have hnn : 0 ≤ ∫ x, (|g x| - m) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  have hpt : ∀ x, (|g x| - m) ^ 2 = (g x ^ 2 - 2 * m * |g x|) + m ^ 2 := fun x ↦ by
    rw [sub_sq, sq_abs]; ring
  simp_rw [hpt] at hnn
  have hsub : Integrable (fun x ↦ g x ^ 2 - 2 * m * |g x|) P :=
    hg2.sub (hg1.abs.const_mul (2 * m))
  rw [integral_add hsub (integrable_const _), integral_sub hg2 (hg1.abs.const_mul (2 * m)),
    integral_const_mul, integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one,
    one_smul] at hnn
  exact Real.le_sqrt_of_sq_le (by dsimp only [m] at hnn ⊢; linarith)

private lemma empiricalMeasureOfFintype_toReal_apply {X : Type*} [MeasurableSpace X]
    {N : ℕ} [NeZero N] (x : Fin N → X) {S : Set X} (hS : MeasurableSet S) :
    (((TauCeti.Probability.empiricalMeasureOfFintype x : ProbabilityMeasure X) :
      Measure X) S).toReal =
      (N : ℝ)⁻¹ * ∑ i : Fin N, S.indicator (1 : X → ℝ) (x i) := by
  rw [TauCeti.Probability.empiricalMeasureOfFintype_apply hS, Fintype.card_fin,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_sum (fun i _ ↦ by by_cases hx : x i ∈ S <;> simp [hx])]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hx : x i ∈ S <;> simp [hx]

private lemma integrable_abs_empirical_sub_toReal {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {N : ℕ} [NeZero N] {S : Set X}
    (hS : MeasurableSet S) :
    Integrable (fun x : Fin N → X ↦
      |(((TauCeti.Probability.empiricalMeasureOfFintype x : ProbabilityMeasure X) :
        Measure X) S).toReal - (μ S).toReal|)
      (Measure.pi fun _ : Fin N ↦ μ) := by
  have hm : Measurable fun x : Fin N → X ↦
      |((N : ℝ)⁻¹ * ∑ i : Fin N, S.indicator (1 : X → ℝ) (x i)) - (μ S).toReal| :=
    continuous_abs.measurable.comp (((Finset.measurable_sum _ fun i _ ↦
      (measurable_const.indicator hS).comp (measurable_pi_apply i)).const_mul _).sub
      measurable_const)
  have hrew : ∀ x : Fin N → X,
      |(((TauCeti.Probability.empiricalMeasureOfFintype x : ProbabilityMeasure X) :
          Measure X) S).toReal - (μ S).toReal| =
        |((N : ℝ)⁻¹ * ∑ i : Fin N, S.indicator (1 : X → ℝ) (x i)) - (μ S).toReal| :=
    fun x ↦ by rw [empiricalMeasureOfFintype_toReal_apply x hS]
  refine (integrable_const (2 : ℝ)).mono'
    (by simpa only [hrew] using hm.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_abs, abs_le]
  have hle : ∀ (ν : Measure X) [IsProbabilityMeasure ν], (ν S).toReal ≤ 1 := fun ν _ ↦
    (ENNReal.toReal_mono (measure_ne_top _ Set.univ) (measure_mono (subset_univ S))).trans_eq
      (by simp)
  have h1 := ENNReal.toReal_nonneg (a := ((TauCeti.Probability.empiricalMeasureOfFintype x :
    ProbabilityMeasure X) : Measure X) S)
  have h1' := hle ((TauCeti.Probability.empiricalMeasureOfFintype x : ProbabilityMeasure X) :
    Measure X)
  have h2 := ENNReal.toReal_nonneg (a := μ S)
  have h2' := hle μ
  constructor <;> linarith

private lemma integral_abs_empirical_sub_toReal_le {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {N : ℕ} [NeZero N] {S : Set X}
    (hS : MeasurableSet S) :
    ∫ x : Fin N → X,
      |(((TauCeti.Probability.empiricalMeasureOfFintype x : ProbabilityMeasure X) :
        Measure X) S).toReal - (μ S).toReal| ∂(Measure.pi fun _ : Fin N ↦ μ) ≤
      Real.sqrt ((μ S).toReal) / Real.sqrt (N : ℝ) := by
  let piN : Measure (Fin N → X) := Measure.pi fun _ : Fin N ↦ μ
  let p : ℝ := (μ S).toReal
  have hp0 : 0 ≤ p := ENNReal.toReal_nonneg
  have hp1 : p ≤ 1 :=
    (ENNReal.toReal_mono (measure_ne_top _ Set.univ) (measure_mono (subset_univ S))).trans_eq
      (by simp)
  let Y : X → ℝ := S.indicator (1 : X → ℝ)
  have hY_meas : Measurable Y := measurable_const.indicator hS
  have hY_icc : ∀ y, Y y ∈ Set.Icc (0 : ℝ) 1 := fun y ↦ by
    by_cases hy : y ∈ S <;> simp [Y, hy]
  have hY_lp : MemLp Y 2 μ :=
    memLp_of_bounded (Filter.Eventually.of_forall hY_icc) hY_meas.aestronglyMeasurable 2
  have hY_mean : ∫ y, Y y ∂μ = p := by
    rw [integral_indicator_one hS, Measure.real_def]
  have hY_var : ProbabilityTheory.variance Y μ ≤ p := by
    refine (ProbabilityTheory.variance_le_sub_mul_sub
      (Filter.Eventually.of_forall hY_icc) hY_meas.aemeasurable).trans ?_
    rw [hY_mean, sub_zero]
    nlinarith [sq_nonneg p]
  have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  let Z : (Fin N → X) → ℝ := fun x ↦ (N : ℝ)⁻¹ * ∑ i : Fin N, Y (x i)
  have hZ_meas : Measurable Z :=
    (Finset.measurable_sum _ fun i _ ↦ hY_meas.comp (measurable_pi_apply i)).const_mul _
  have hZ_mean : ∫ x, Z x ∂piN = p := by
    rw [integral_const_mul, integral_finsetSum _ fun i _ ↦
      integrable_comp_eval (hY_lp.integrable one_le_two)]
    have hterm : ∑ i : Fin N, ∫ x : Fin N → X, Y (x i) ∂piN = ∑ _i : Fin N, p :=
      Finset.sum_congr rfl fun i _ ↦
        (integral_comp_eval (μ := fun _ : Fin N ↦ μ) hY_lp.aestronglyMeasurable).trans hY_mean
    rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← mul_assoc, inv_mul_cancel₀ hN_pos.ne', one_mul]
  let g : (Fin N → X) → ℝ := fun x ↦ Z x - p
  have hg_eq : ∀ x : Fin N → X,
      (((TauCeti.Probability.empiricalMeasureOfFintype x : ProbabilityMeasure X) :
        Measure X) S).toReal - (μ S).toReal = g x := fun x ↦ by
    rw [empiricalMeasureOfFintype_toReal_apply x hS]
  simp_rw [hg_eq]
  have hg_bound : ∀ x, |g x| ≤ 1 := fun x ↦ by
    have hZ0 : 0 ≤ Z x := mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ (hY_icc (x i)).1)
    have hZ1 : Z x ≤ 1 := by
      calc
        Z x ≤ (N : ℝ)⁻¹ * ∑ _i : Fin N, (1 : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ (hY_icc (x i)).2) (by positivity)
        _ = 1 := by simp [inv_mul_cancel₀ hN_pos.ne']
    rw [abs_le]; dsimp only [g]; constructor <;> linarith
  have hg_int : Integrable g piN :=
    (integrable_const (1 : ℝ)).mono' (hZ_meas.sub measurable_const).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ by simpa only [Real.norm_eq_abs] using hg_bound x)
  have hg_sq_int : Integrable (fun x ↦ g x ^ 2) piN :=
    (integrable_const (1 : ℝ)).mono'
      ((hZ_meas.sub measurable_const).pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hg_bound x) 2)
  have hg_var : ∫ x, g x ^ 2 ∂piN ≤ p / (N : ℝ) := by
    have hvar_eq : ProbabilityTheory.variance Z piN = ∫ x, g x ^ 2 ∂piN := by
      rw [ProbabilityTheory.variance_eq_integral hZ_meas.aemeasurable, hZ_mean]
    rw [← hvar_eq]
    have hZ_sum : Z = fun x ↦ (N : ℝ)⁻¹ * (∑ i : Fin N, fun x' : Fin N → X ↦ Y (x' i)) x := by
      ext x; simp [Z]
    rw [hZ_sum, ProbabilityTheory.variance_const_mul,
      ProbabilityTheory.variance_sum_pi (fun _ : Fin N ↦ hY_lp)]
    calc
      (N : ℝ)⁻¹ ^ 2 * ∑ _i : Fin N, ProbabilityTheory.variance Y μ
          ≤ (N : ℝ)⁻¹ ^ 2 * ∑ _i : Fin N, p :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ ↦ hY_var) (by positivity)
      _ = p / (N : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hN_pos.ne']
  exact (integral_abs_le_sqrt_integral_sq piN hg_sq_int hg_int).trans
    ((Real.sqrt_le_sqrt hg_var).trans_eq (Real.sqrt_div hp0 (N : ℝ)))

private lemma integral_sum_abs_empirical_sub_torusDyadicCell_le {d : ℕ} {L : ℝ} [Fact (0 < L)]
    (μ : Measure (PiLp 1 (fun _ : Fin d ↦ AddCircle L))) [IsProbabilityMeasure μ]
    {N : ℕ} [NeZero N] (k : ℕ) :
    ∫ x : Fin N → PiLp 1 (fun _ : Fin d ↦ AddCircle L),
      ∑ w : TorusDyadicIdx d k,
        |(((TauCeti.Probability.empiricalMeasureOfFintype x : ProbabilityMeasure _) :
          Measure _) (torusDyadicCell d L k w)).toReal -
          (μ (torusDyadicCell d L k w)).toReal| ∂(Measure.pi fun _ : Fin N ↦ μ) ≤
      (Real.sqrt ((2 : ℝ) ^ d)) ^ k / Real.sqrt (N : ℝ) := by
  rw [integral_finsetSum _ fun w _ ↦
    integrable_abs_empirical_sub_toReal μ (measurableSet_torusDyadicCell k w)]
  have hsum_one : ∑ w : TorusDyadicIdx d k, (μ (torusDyadicCell d L k w)).toReal = 1 := by
    rw [← ENNReal.toReal_sum (fun w _ ↦ measure_ne_top μ _),
      ← tsum_fintype (L := SummationFilter.unconditional _),
      ← measure_iUnion (pairwise_disjoint_torusDyadicCell k)
        (fun w ↦ measurableSet_torusDyadicCell k w),
      iUnion_torusDyadicCell d k, measure_univ, ENNReal.toReal_one]
  have hcard : ((Fintype.card (TorusDyadicIdx d k) : ℕ) : ℝ) = ((2 : ℝ) ^ d) ^ k := by
    simp only [TorusDyadicIdx, Fintype.card_fun, Fintype.card_fin]
    push_cast
    rw [← pow_mul, mul_comm, pow_mul]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (TorusDyadicIdx d k))
    (fun _ ↦ (1 : ℝ)) (fun w ↦ Real.sqrt ((μ (torusDyadicCell d L k w)).toReal))
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hcs
  have hsq : ∑ w : TorusDyadicIdx d k,
      Real.sqrt ((μ (torusDyadicCell d L k w)).toReal) ^ 2 = 1 := by
    simp_rw [Real.sq_sqrt ENNReal.toReal_nonneg]
    exact hsum_one
  have hrhs : ((2 : ℝ) ^ d) ^ k = ((Real.sqrt ((2 : ℝ) ^ d)) ^ k) ^ 2 := by
    symm
    rw [← pow_mul, mul_comm k 2, pow_mul, Real.sq_sqrt (by positivity)]
  rw [hcard, hsq, mul_one, mul_one, hrhs] at hcs
  have hsum_sqrt : ∑ w : TorusDyadicIdx d k,
      Real.sqrt ((μ (torusDyadicCell d L k w)).toReal) ≤ (Real.sqrt ((2 : ℝ) ^ d)) ^ k :=
    (abs_le_of_sq_le_sq' hcs (by positivity)).2
  calc
    ∑ w : TorusDyadicIdx d k,
        ∫ x : Fin N → PiLp 1 (fun _ : Fin d ↦ AddCircle L),
          |(((TauCeti.Probability.empiricalMeasureOfFintype x : ProbabilityMeasure _) :
            Measure _) (torusDyadicCell d L k w)).toReal -
            (μ (torusDyadicCell d L k w)).toReal| ∂(Measure.pi fun _ : Fin N ↦ μ)
        ≤ ∑ w : TorusDyadicIdx d k,
            Real.sqrt ((μ (torusDyadicCell d L k w)).toReal) / Real.sqrt (N : ℝ) :=
          Finset.sum_le_sum fun w _ ↦
            integral_abs_empirical_sub_toReal_le μ (measurableSet_torusDyadicCell k w)
    _ = (∑ w : TorusDyadicIdx d k, Real.sqrt ((μ (torusDyadicCell d L k w)).toReal)) /
          Real.sqrt (N : ℝ) := (Finset.sum_div _ _ _).symm
    _ ≤ (Real.sqrt ((2 : ℝ) ^ d)) ^ k / Real.sqrt (N : ℝ) := by gcongr

private lemma sum_Icc_geom_scale_le {s : ℝ} (hs : 5 ≤ s) (m : ℕ) :
    ∑ k ∈ Finset.Icc 1 m, s ^ k / (4 : ℝ) ^ (k - 1) ≤ 4 * s * (s / 4) ^ m := by
  induction m with
  | zero =>
    simp only [Finset.Icc_eq_empty_of_lt Nat.zero_lt_one, Finset.sum_empty, pow_zero, mul_one]
    linarith
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 m), Nat.add_sub_cancel]
    have hstep : 4 * s * (s / 4) ^ m + s ^ (m + 1) / (4 : ℝ) ^ m = 5 * s * (s / 4) ^ m := by
      rw [div_pow, pow_succ]; ring
    have hrhs : 4 * s * (s / 4) ^ (m + 1) = s * (s * (s / 4) ^ m) := by
      rw [pow_succ]; ring
    have hpos : 0 ≤ s * (s / 4) ^ m := by
      have : 0 ≤ s := by linarith
      positivity
    calc
      (∑ k ∈ Finset.Icc 1 m, s ^ k / (4 : ℝ) ^ (k - 1)) + s ^ (m + 1) / (4 : ℝ) ^ m
          ≤ 4 * s * (s / 4) ^ m + s ^ (m + 1) / (4 : ℝ) ^ m := by linarith
      _ = 5 * (s * (s / 4) ^ m) := by linarith [hstep]
      _ ≤ s * (s * (s / 4) ^ m) := mul_le_mul_of_nonneg_right hs hpos
      _ = 4 * s * (s / 4) ^ (m + 1) := hrhs.symm

private lemma inv_four_pow_log_le {d : ℕ} (hd : 4 < d) (N : ℕ) [NeZero N] :
    1 / (4 : ℝ) ^ Nat.log (2 ^ d) N ≤ 4 * (N : ℝ) ^ (-(2 : ℝ) / (d : ℝ)) := by
  let m := Nat.log (2 ^ d) N
  have hd_pos : 0 < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hb : 1 < 2 ^ d := Nat.one_lt_pow (by omega) (by norm_num)
  have hlt : N < (2 ^ d) ^ (m + 1) := Nat.lt_pow_succ_log_self hb N
  have hN_le : (N : ℝ) ≤ ((2 : ℝ) ^ d) ^ (m + 1) := by exact_mod_cast hlt.le
  have hrpow := Real.rpow_le_rpow hN_pos.le hN_le (by positivity : 0 ≤ (2 : ℝ) / (d : ℝ))
  have hrhs : (((2 : ℝ) ^ d) ^ (m + 1)) ^ ((2 : ℝ) / (d : ℝ)) = 4 * (4 : ℝ) ^ m := by
    rw [← pow_mul, ← Real.rpow_natCast (2 : ℝ), ← Real.rpow_mul two_pos.le]
    push_cast
    have hexp : (d : ℝ) * ((m : ℝ) + 1) * ((2 : ℝ) / (d : ℝ)) = ((2 * m + 2 : ℕ) : ℝ) := by
      push_cast; field_simp [hd_pos.ne']
    rw [hexp, Real.rpow_natCast, pow_add, pow_mul]
    norm_num
    ring
  rw [hrhs] at hrpow
  have hmul : (N : ℝ) ^ ((2 : ℝ) / (d : ℝ)) * (N : ℝ) ^ (-(2 : ℝ) / (d : ℝ)) = 1 := by
    rw [← Real.rpow_add hN_pos, neg_div, add_neg_cancel, Real.rpow_zero]
  rw [div_le_iff₀ (by positivity)]
  calc
    (1 : ℝ) = (N : ℝ) ^ ((2 : ℝ) / (d : ℝ)) * (N : ℝ) ^ (-(2 : ℝ) / (d : ℝ)) := hmul.symm
    _ ≤ (4 * (4 : ℝ) ^ m) * (N : ℝ) ^ (-(2 : ℝ) / (d : ℝ)) :=
      mul_le_mul_of_nonneg_right hrpow (by positivity)
    _ = 4 * (N : ℝ) ^ (-(2 : ℝ) / (d : ℝ)) * (4 : ℝ) ^ m := by ring

private lemma geom_cutoff_div_sqrt_le {d : ℕ} (hd : 4 < d) (N : ℕ) [NeZero N] :
    (Real.sqrt ((2 : ℝ) ^ d) / 4) ^ Nat.log (2 ^ d) N / Real.sqrt (N : ℝ) ≤
      (N : ℝ) ^ (-(2 : ℝ) / (d : ℝ)) := by
  let m := Nat.log (2 ^ d) N
  have hd_pos : 0 < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hd4 : (4 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hle_nat : (2 ^ d) ^ m ≤ N := Nat.pow_log_le_self (2 ^ d) (NeZero.ne N)
  have hle_real : (((2 : ℝ) ^ d) ^ m) ≤ (N : ℝ) := by exact_mod_cast hle_nat
  let α : ℝ := ((d : ℝ) - 4) / (2 * (d : ℝ))
  have hα : 0 ≤ α := div_nonneg (by linarith) (by positivity)
  have hrpow := Real.rpow_le_rpow (by positivity) hle_real hα
  have hlhs1 : (Real.sqrt ((2 : ℝ) ^ d) / 4) ^ m =
      (2 : ℝ) ^ (((d : ℝ) * (1 / 2) - 2) * (m : ℝ)) := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (2 : ℝ), ← Real.rpow_mul two_pos.le, h4,
      ← Real.rpow_sub two_pos, ← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul two_pos.le]
  have hlhs2 : (((2 : ℝ) ^ d) ^ m) ^ α = (2 : ℝ) ^ (((d : ℝ) * (m : ℝ)) * α) := by
    rw [← pow_mul, ← Real.rpow_natCast (2 : ℝ), ← Real.rpow_mul two_pos.le]
    push_cast
    rfl
  have hlhs : (Real.sqrt ((2 : ℝ) ^ d) / 4) ^ m = (((2 : ℝ) ^ d) ^ m) ^ α := by
    rw [hlhs1, hlhs2]
    congr 1
    dsimp only [α]
    field_simp [hd_pos.ne']
    ring
  have hrhs : (N : ℝ) ^ α = Real.sqrt (N : ℝ) * (N : ℝ) ^ (-(2 : ℝ) / (d : ℝ)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hN_pos]
    congr 1
    dsimp only [α]
    field_simp [hd_pos.ne']
    ring
  rw [div_le_iff₀ (Real.sqrt_pos.mpr hN_pos), mul_comm]
  exact (hlhs.trans_le hrpow).trans_eq hrhs

/-- **Multiscale empirical $W_2^2$ convergence rate on the compact $\ell^1$ torus ($d > 4$).**
For dimension $d > 4$ and period $L > 0$, there exists a constant $C > 0$ depending only on $d$ and
$L$ such that for any probability space $(\Omega, P)$, any Borel probability measure $\mu$ on
`PiLp 1 (fun _ : Fin d ↦ AddCircle L)`, and any mutually independent $N$-sample
`X : Fin N → Ω → PiLp 1 (fun _ : Fin d ↦ AddCircle L)` with common law $\mu$, the expected squared
$2$-Wasserstein distance between the empirical measure and $\mu$ is at most $C N^{-2/d}$. -/
theorem exists_empirical_wassersteinEDist_sq_le_piLp_addCircle
    {d : ℕ} (hd : 4 < d) {L : ℝ} [hL : Fact (0 < L)] :
    ∃ C > (0 : ℝ), ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (μ : ProbabilityMeasure (PiLp 1 (fun _ : Fin d ↦ AddCircle L)))
      (N : ℕ) [NeZero N]
      (X : Fin N → Ω → PiLp 1 (fun _ : Fin d ↦ AddCircle L)),
      ProbabilityTheory.iIndepFun X P →
      (∀ i : Fin N, ProbabilityTheory.HasLaw (X i) μ.toMeasure P) →
      ∫ ω, ((TauCeti.wassersteinEDist 2
        (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X i ω)).toMeasure
        μ.toMeasure).toReal) ^ 2 ∂P ≤
        C * (N : ℝ) ^ (-(2 : ℝ) / (d : ℝ)) := by
  let T := PiLp 1 (fun _ : Fin d ↦ AddCircle L)
  let s : ℝ := Real.sqrt ((2 : ℝ) ^ d)
  let D : ℝ := (d : ℝ) * L
  have hL_pos : 0 < L := hL.out
  have hd_pos : 0 < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hD_pos : 0 < D := mul_pos hd_pos hL_pos
  have hs5 : 5 ≤ s := by
    have h32 : (5 : ℝ) ^ 2 ≤ (2 : ℝ) ^ d := by
      calc
        (5 : ℝ) ^ 2 ≤ (2 : ℝ) ^ 5 := by norm_num
        _ ≤ (2 : ℝ) ^ d := pow_le_pow_right₀ (by norm_num) (by omega)
    exact Real.le_sqrt_of_sq_le h32
  refine ⟨(4 + 2 * s) * D ^ 2, by positivity, ?_⟩
  intro Ω _ P _ μ N _ X hX_indep hX_law
  let μ₀ : Measure T := μ.toMeasure
  let piN : Measure (Fin N → T) := Measure.pi fun _ : Fin N ↦ μ₀
  let F : (Fin N → T) → ℝ := fun x ↦
    ((TauCeti.wassersteinEDist 2
      (TauCeti.Probability.empiricalMeasureOfFintype x).toMeasure
      μ₀).toReal) ^ 2
  -- Step 1: Transfer expectation under P to the product law μ^{\otimes N}.
  have : CompactSpace T :=
    (PiLp.homeomorph 1 (fun _ : Fin d ↦ AddCircle L)).symm.compactSpace
  have hF_meas : Measurable F :=
    (((TauCeti.measurable_wassersteinEDist (X := T) 2).comp
      (TauCeti.Probability.measurable_empiricalMeasureOfFintype.prodMk
        (measurable_const (a := μ)))).ennreal_toReal).pow_const 2
  have hlaw_pi : ProbabilityTheory.HasLaw (fun ω i ↦ X i ω) piN P :=
    hX_indep.hasLaw_pi hX_law
  have hint_eq : ∫ ω, F (fun i ↦ X i ω) ∂P = ∫ x, F x ∂piN :=
    hlaw_pi.integral_comp hF_meas.aestronglyMeasurable
  change ∫ ω, F (fun i ↦ X i ω) ∂P ≤ _
  rw [hint_eq]
  have hF_int : Integrable F piN := by
    refine (integrable_const (D ^ 2)).mono' hF_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hle : (TauCeti.wassersteinEDist 2
        (TauCeti.Probability.empiricalMeasureOfFintype x).toMeasure
        μ₀).toReal ≤ D :=
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top
        (wassersteinEDist_piLp_addCircle_le_diam 2 _ μ₀)).trans_eq
        (ENNReal.toReal_ofReal hD_pos.le)
    exact pow_le_pow_left₀ ENNReal.toReal_nonneg hle 2
  -- Step 2: Apply the multiscale dyadic partition coupling bound at depth m = ⌊log_{2^d} N⌋.
  let m : ℕ := Nat.log (2 ^ d) N
  let r : ℕ → ℝ := fun k ↦ D / (2 : ℝ) ^ k
  let G : (Fin N → T) → ℝ := fun x ↦
    r m ^ 2 + 2⁻¹ * ∑ k ∈ Finset.Icc 1 m, r (k - 1) ^ 2 *
      ∑ w : TorusDyadicIdx d k,
        |((TauCeti.Probability.empiricalMeasureOfFintype x).toMeasure
            (torusDyadicCell d L k w)).toReal -
          (μ₀ (torusDyadicCell d L k w)).toReal|
  have hFG : ∀ x : Fin N → T, F x ≤ G x := fun x ↦ by
    have hP := isMultiscalePartition_torusDyadicCell d (L := L) m
    have hmass : (TauCeti.Probability.empiricalMeasureOfFintype x).toMeasure Set.univ =
        μ₀ Set.univ := by rw [measure_univ, measure_univ]
    have hbound := wassersteinDist_rpow_le_of_isMultiscalePartition
      (X := T) measurable_edist (q := 2) (by norm_num) hmass hP
    have htwo : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
    rw [htwo, Real.rpow_two, Real.rpow_two, measure_univ, ENNReal.toReal_one, mul_one] at hbound
    refine hbound.trans_eq ?_
    dsimp only [G, r, D]
    congr 2
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Real.rpow_two]
  have hcell_int : ∀ k (w : TorusDyadicIdx d k), Integrable (fun x : Fin N → T ↦
      |((TauCeti.Probability.empiricalMeasureOfFintype x).toMeasure
          (torusDyadicCell d L k w)).toReal -
        (μ₀ (torusDyadicCell d L k w)).toReal|) piN :=
    fun k w ↦ integrable_abs_empirical_sub_toReal μ₀ (measurableSet_torusDyadicCell k w)
  have hG_int : Integrable G piN :=
    (integrable_const (r m ^ 2)).add ((integrable_finsetSum _ fun k _ ↦
      (integrable_finsetSum _ fun w _ ↦ hcell_int k w).const_mul _).const_mul _)
  have hint_G : ∫ x, G x ∂piN = r m ^ 2 + 2⁻¹ * ∑ k ∈ Finset.Icc 1 m, r (k - 1) ^ 2 *
      ∫ x, ∑ w : TorusDyadicIdx d k,
        |((TauCeti.Probability.empiricalMeasureOfFintype x).toMeasure
            (torusDyadicCell d L k w)).toReal -
          (μ₀ (torusDyadicCell d L k w)).toReal| ∂piN := by
    dsimp only [G]
    rw [integral_add (integrable_const _) ((integrable_finsetSum _ fun k _ ↦
        (integrable_finsetSum _ fun w _ ↦ hcell_int k w).const_mul _).const_mul _),
      integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul,
      integral_const_mul, integral_finsetSum _ fun k _ ↦
        (integrable_finsetSum _ fun w _ ↦ hcell_int k w).const_mul _]
    congr 2
    exact Finset.sum_congr rfl fun k _ ↦ integral_const_mul _ _
  -- Step 3: Bound the finest-scale truncation term and the geometric sum over scales.
  have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hrm : r m ^ 2 ≤ 4 * D ^ 2 * (N : ℝ) ^ (-(2 : ℝ) / (d : ℝ)) := by
    have hr_eq : r m ^ 2 = D ^ 2 * (1 / (4 : ℝ) ^ m) := by
      dsimp only [r]; rw [div_pow, ← pow_mul, mul_comm m 2, pow_mul]; norm_num; ring
    rw [hr_eq]
    calc
      D ^ 2 * (1 / (4 : ℝ) ^ m) ≤ D ^ 2 * (4 * (N : ℝ) ^ (-(2 : ℝ) / (d : ℝ))) :=
        mul_le_mul_of_nonneg_left (inv_four_pow_log_le hd N) (by positivity)
      _ = 4 * D ^ 2 * (N : ℝ) ^ (-(2 : ℝ) / (d : ℝ)) := by ring
  have hsum_levels : 2⁻¹ * ∑ k ∈ Finset.Icc 1 m, r (k - 1) ^ 2 *
      (s ^ k / Real.sqrt (N : ℝ)) ≤
      2 * s * D ^ 2 * (N : ℝ) ^ (-(2 : ℝ) / (d : ℝ)) := by
    have hrew : ∑ k ∈ Finset.Icc 1 m, r (k - 1) ^ 2 * (s ^ k / Real.sqrt (N : ℝ)) =
        (D ^ 2 / Real.sqrt (N : ℝ)) * ∑ k ∈ Finset.Icc 1 m, s ^ k / (4 : ℝ) ^ (k - 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [r]
      rw [div_pow, ← pow_mul, mul_comm (k - 1) 2, pow_mul]
      norm_num
      ring
    rw [hrew]
    calc
      2⁻¹ * ((D ^ 2 / Real.sqrt (N : ℝ)) * ∑ k ∈ Finset.Icc 1 m, s ^ k / (4 : ℝ) ^ (k - 1))
          ≤ 2⁻¹ * ((D ^ 2 / Real.sqrt (N : ℝ)) * (4 * s * (s / 4) ^ m)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (sum_Icc_geom_scale_le hs5 m) (by positivity))
              (by positivity)
      _ = 2 * s * D ^ 2 * ((s / 4) ^ m / Real.sqrt (N : ℝ)) := by ring
      _ ≤ 2 * s * D ^ 2 * (N : ℝ) ^ (-(2 : ℝ) / (d : ℝ)) :=
            mul_le_mul_of_nonneg_left (geom_cutoff_div_sqrt_le hd N) (by positivity)
  -- Step 4: Combine the cellwise L1 bounds with the scale estimates.
  calc
    ∫ x, F x ∂piN ≤ ∫ x, G x ∂piN := integral_mono hF_int hG_int hFG
    _ = r m ^ 2 + 2⁻¹ * ∑ k ∈ Finset.Icc 1 m, r (k - 1) ^ 2 *
          ∫ x, ∑ w : TorusDyadicIdx d k,
            |((TauCeti.Probability.empiricalMeasureOfFintype x).toMeasure
                (torusDyadicCell d L k w)).toReal -
              (μ₀ (torusDyadicCell d L k w)).toReal| ∂piN := hint_G
    _ ≤ r m ^ 2 + 2⁻¹ * ∑ k ∈ Finset.Icc 1 m, r (k - 1) ^ 2 * (s ^ k / Real.sqrt (N : ℝ)) := by
          gcongr with k _
          exact integral_sum_abs_empirical_sub_torusDyadicCell_le μ₀ k
    _ ≤ 4 * D ^ 2 * (N : ℝ) ^ (-(2 : ℝ) / (d : ℝ)) +
          2 * s * D ^ 2 * (N : ℝ) ^ (-(2 : ℝ) / (d : ℝ)) := add_le_add hrm hsum_levels
    _ = (4 + 2 * s) * D ^ 2 * (N : ℝ) ^ (-(2 : ℝ) / (d : ℝ)) := by ring

/-- **Combined empirical $W_2^2$ convergence rate on the compact $\ell^1$ torus ($d > 4$).**
Immediate consequence of `MeasureTheory.exists_empirical_wassersteinEDist_sq_le_piLp_addCircle`
with the rate factor $N^{-2/d} + N^{-1/2}$. -/
theorem exists_empirical_wassersteinEDist_sq_le_add_inv_sqrt
    {d : ℕ} (hd : 4 < d) {L : ℝ} [Fact (0 < L)] :
    ∃ C > (0 : ℝ), ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (μ : ProbabilityMeasure (PiLp 1 (fun _ : Fin d ↦ AddCircle L)))
      (N : ℕ) [NeZero N]
      (X : Fin N → Ω → PiLp 1 (fun _ : Fin d ↦ AddCircle L)),
      ProbabilityTheory.iIndepFun X P →
      (∀ i : Fin N, ProbabilityTheory.HasLaw (X i) μ.toMeasure P) →
      ∫ ω, ((TauCeti.wassersteinEDist 2
        (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X i ω)).toMeasure
        μ.toMeasure).toReal) ^ 2 ∂P ≤
        C * ((N : ℝ) ^ (-(2 : ℝ) / (d : ℝ)) + (N : ℝ) ^ (-(1 : ℝ) / 2)) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_empirical_wassersteinEDist_sq_le_piLp_addCircle hd (L := L)
  refine ⟨C, hC_pos, fun P _ μ N _ X hX_indep hX_law ↦ (hC P μ N X hX_indep hX_law).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) hC_pos.le

end MeasureTheory

end

end
