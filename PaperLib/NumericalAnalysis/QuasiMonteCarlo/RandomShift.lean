module

public import PaperLib.NumericalAnalysis.QuasiMonteCarlo.IntegrationLattice
public import PaperLib.NumericalAnalysis.QuasiMonteCarlo.UnanchoredSobolev
public import PaperLib.Probability.GaussianTail.SzarekWerner
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Function.Floor
import TauCeti.Probability.Distributions.Gaussian.Pi

/-!
# Randomized Quasi-Monte Carlo, Gaussian Importance Sampling, and Boundary-Growth Variance

This module provides reusable infrastructure for randomized Quasi-Monte Carlo (RQMC)
via random shifts modulo `1` on `[0, 1]^s`, Gaussian inverse-CDF transport and importance
sampling, Owen-style boundary-growth estimates for the standard Gaussian quantile, and the 1-D
stratified `(0, m, 1)`-net variance decay theorem for functions with integrable boundary blow-up:

1. **Random-shift QMC and RQMC on `unitCube s`**: coordinatewise fractional-part shift
   `QMC.unitCubeShift`, measure preservation `QMC.measurePreserving_unitCubeShift`, unbiasedness
   `QMC.integral_qmcEstimate_unitCubeShift_eq` and `QMC.integral_rqmcEstimate_eq`, and
   independent-replication `1 / R` variance scaling `QMC.variance_rqmcEstimate_eq`.
2. **Gaussian inverse-CDF pushforward and importance sampling**: product standard Gaussian and
   scaled proposal measures `QMC.stdGaussianPi`, `QMC.gaussianProposalPi`, quantile vector
   `QMC.gaussianQuantileVec`, pushforward `QMC.measurePreserving_gaussianQuantileVec`,
   likelihood ratio `QMC.gaussianProposalRatio` with its closed form, and importance-sampling
   expectation and second-moment identities.
3. **Standard Gaussian quantile derivative and boundary growth bounds**:
   `QMC.hasDerivAt_quantile_gaussianReal_zero_one`,
   `QMC.abs_deriv_quantile_gaussianReal_zero_one_le`, and
   `QMC.exp_mul_abs_quantile_gaussianReal_zero_one_le`.
4. **1-D stratified `(0, m, 1)`-net Owen boundary-growth variance bound**:
   `QMC.stratifiedMeanVariance` and `QMC.stratifiedMeanVariance_le_of_boundary_growth`, yielding
   `O((2 ^ m) ^ (-2 + 2 * δ))` variance decay for `0 < δ < 1 / 2`.

## Main declarations

- `QMC.unitCubeShift`, `QMC.measurePreserving_unitCubeShift`, `QMC.qmcEstimate`,
  `QMC.rqmcEstimate`, `QMC.integral_qmcEstimate_unitCubeShift_eq`,
  `QMC.integral_rqmcEstimate_eq`, `QMC.variance_rqmcEstimate_eq`.
- `QMC.stdGaussianPi`, `QMC.gaussianProposalPi`, `QMC.gaussianQuantileVec`,
  `QMC.measurePreserving_gaussianQuantileVec`, `QMC.integral_gaussianProposalPi_eq_unitCube`,
  `QMC.gaussianProposalRatio`, `QMC.gaussianProposalRatio_eq`,
  `QMC.integral_mul_gaussianProposalRatio_eq`, `QMC.integral_unitCube_mul_gaussianProposalRatio_eq`,
  `QMC.integral_sq_mul_gaussianProposalRatio_eq`.
- `QMC.hasDerivAt_quantile_gaussianReal_zero_one`,
  `QMC.abs_deriv_quantile_gaussianReal_zero_one_le`,
  `QMC.exp_mul_abs_quantile_gaussianReal_zero_one_le`.
- `QMC.stratifiedEstimator`, `QMC.stratifiedMeanVariance`, `QMC.owenStratifiedConst`,
  `QMC.stratifiedMeanVariance_le_of_boundary_growth`.

## References

* Joakim Beck, Yang Liu, Erik von Schwerin, Raúl Tempone, *Goal-Oriented Adaptive Finite Element
  Multilevel Quasi-Monte Carlo*, arXiv:2508.02925 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped BigOperators ENNReal Interval NNReal Topology
open MeasureTheory ProbabilityTheory Set

namespace QMC

/-! ### Random-shift QMC and RQMC on `unitCube s` -/

/-- Coordinatewise modulo-`1` random shift `x ↦ fractVec (x + Δ)` on `Fin s → ℝ`. -/
@[expose] def unitCubeShift {s : ℕ} (x Δ : Fin s → ℝ) : Fin s → ℝ :=
  fractVec (x + Δ)

/-- Defining formula for `QMC.unitCubeShift`. -/
lemma unitCubeShift_def {s : ℕ} (x Δ : Fin s → ℝ) :
    unitCubeShift x Δ = fun j ↦ Int.fract (x j + Δ j) := rfl

@[simp, grind =]
lemma unitCubeShift_apply {s : ℕ} (x Δ : Fin s → ℝ) (j : Fin s) :
    unitCubeShift x Δ j = Int.fract (x j + Δ j) := rfl

/-- Every shifted point `unitCubeShift x Δ` lies in the half-open unit cube `[0, 1)^s`. -/
lemma unitCubeShift_mem_halfOpenUnitCube {s : ℕ} (x Δ : Fin s → ℝ) :
    unitCubeShift x Δ ∈ halfOpenUnitCube s :=
  fractVec_mem_halfOpenUnitCube (x + Δ)

/-- Every shifted point `unitCubeShift x Δ` lies in the closed unit cube `[0, 1]^s`. -/
lemma unitCubeShift_mem_unitCube {s : ℕ} (x Δ : Fin s → ℝ) :
    unitCubeShift x Δ ∈ unitCube s :=
  fractVec_mem_unitCube (x + Δ)

/-- `unitCubeShift x` is measurable for every fixed base point `x : Fin s → ℝ`. -/
@[fun_prop]
lemma measurable_unitCubeShift {s : ℕ} (x : Fin s → ℝ) : Measurable (unitCubeShift x) := by
  refine measurable_pi_iff.mpr fun j ↦ ?_
  change Measurable fun Δ : Fin s → ℝ ↦ Int.fract (x j + Δ j)
  exact (measurable_const.add (measurable_pi_apply j)).fract

private lemma measurePreserving_fract_add (a : ℝ) :
    MeasurePreserving (fun t : ℝ ↦ Int.fract (a + t))
      (volume.restrict (Icc (0 : ℝ) 1)) (volume.restrict (Icc (0 : ℝ) 1)) := by
  have hm : Measurable (fun t : ℝ ↦ Int.fract (a + t)) := (measurable_const_add a).fract
  refine ⟨hm, ?_⟩
  rw [Measure.restrict_congr_set Ico_ae_eq_Icc.symm]
  ext A hA
  rw [Measure.map_apply hm hA, Measure.restrict_apply (hm hA), Measure.restrict_apply hA]
  set c : ℝ := Int.fract a
  have hc0 : 0 ≤ c := Int.fract_nonneg a
  have hc1 : c < 1 := Int.fract_lt_one a
  have hsplit_dom : Ico (0 : ℝ) 1 = Ico 0 (1 - c) ∪ Ico (1 - c) 1 :=
    (Ico_union_Ico_eq_Ico (sub_nonneg.2 hc1.le) (sub_le_self 1 hc0)).symm
  have h1 : (fun t : ℝ ↦ Int.fract (a + t)) ⁻¹' A ∩ Ico 0 (1 - c) =
      (fun t : ℝ ↦ c + t) ⁻¹' (A ∩ Ico c 1) := by
    ext t; simp only [mem_inter_iff, mem_preimage, mem_Ico]
    have hfr : ∀ ht0 : 0 ≤ t, ∀ htc : t < 1 - c, Int.fract (a + t) = c + t := fun _ _ ↦ by
      rw [← Int.fract_fract_add, Int.fract_eq_self]; exact ⟨by linarith, by linarith⟩
    exact ⟨fun ⟨htA, ht0, htc⟩ ↦ ⟨(hfr ht0 htc) ▸ htA, by linarith, by linarith⟩,
      fun ⟨htA, hct1, hct2⟩ ↦ ⟨by rwa [hfr (by linarith) (by linarith)], by linarith, by linarith⟩⟩
  have h2 : (fun t : ℝ ↦ Int.fract (a + t)) ⁻¹' A ∩ Ico (1 - c) 1 =
      (fun t : ℝ ↦ (c - 1) + t) ⁻¹' (A ∩ Ico 0 c) := by
    ext t; simp only [mem_inter_iff, mem_preimage, mem_Ico]
    have hfr : ∀ hct : 1 - c ≤ t, ∀ ht1 : t < 1, Int.fract (a + t) = (c - 1) + t := fun _ _ ↦ by
      rw [← Int.fract_fract_add, show c + t = ((c - 1) + t) + ((1 : ℤ) : ℝ) by push_cast; ring,
        Int.fract_add_intCast, Int.fract_eq_self]
      exact ⟨by linarith, by linarith⟩
    exact ⟨fun ⟨htA, hct, ht1⟩ ↦ ⟨(hfr hct ht1) ▸ htA, by linarith, by linarith⟩,
      fun ⟨htA, h0ct, hctc⟩ ↦ ⟨by rwa [hfr (by linarith) (by linarith)], by linarith, by linarith⟩⟩
  have hm2 : MeasurableSet ((fun t : ℝ ↦ Int.fract (a + t)) ⁻¹' A ∩ Ico (1 - c) 1) :=
    h2 ▸ measurable_const_add (c - 1) (hA.inter measurableSet_Ico)
  have hvol1 := congrArg volume h1 |>.trans (measure_preimage_add volume c (A ∩ Ico c 1))
  have hvol2 := congrArg volume h2 |>.trans (measure_preimage_add volume (c - 1) (A ∩ Ico 0 c))
  rw [hsplit_dom, inter_union_distrib_left,
    measure_union (Ico_disjoint_Ico_same.mono inter_subset_right inter_subset_right) hm2,
    hvol1, hvol2, add_comm,
    ← measure_union (Ico_disjoint_Ico_same.mono inter_subset_right inter_subset_right)
      (hA.inter measurableSet_Ico),
    ← inter_union_distrib_left, ← (Ico_union_Ico_eq_Ico hc0 hc1.le).symm, ← hsplit_dom]

/-- Random shifting by `unitCubeShift x` preserves Lebesgue measure on `unitCube s`. -/
theorem measurePreserving_unitCubeShift {s : ℕ} (x : Fin s → ℝ) :
    MeasurePreserving (unitCubeShift x)
      (volume.restrict (unitCube s)) (volume.restrict (unitCube s)) := by
  rw [volume_restrict_unitCube s]
  have hprob : ∀ _ : Fin s, IsProbabilityMeasure ((volume : Measure ℝ).restrict (Icc (0 : ℝ) 1)) :=
    fun _ ↦ ⟨by simp⟩
  exact MeasureTheory.measurePreserving_pi
    (fun _ : Fin s ↦ (volume : Measure ℝ).restrict (Icc (0 : ℝ) 1))
    (fun _ : Fin s ↦ (volume : Measure ℝ).restrict (Icc (0 : ℝ) 1))
    (fun j ↦ measurePreserving_fract_add (x j))

/-- Equal-weight `N`-point QMC quadrature estimator `(1 / N) ∑_{i < N} f (pts i)`. -/
def qmcEstimate {s : ℕ} (N : ℕ) (pts : ℕ → Fin s → ℝ) (f : (Fin s → ℝ) → ℝ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i ∈ Finset.range N, f (pts i)

/-- Defining formula for `QMC.qmcEstimate`. -/
lemma qmcEstimate_def {s : ℕ} (N : ℕ) (pts : ℕ → Fin s → ℝ) (f : (Fin s → ℝ) → ℝ) :
    qmcEstimate N pts f = (N : ℝ)⁻¹ * ∑ i ∈ Finset.range N, f (pts i) := by rfl

@[simp, grind =]
lemma qmcEstimate_apply {s : ℕ} (N : ℕ) (pts : ℕ → Fin s → ℝ) (f : (Fin s → ℝ) → ℝ) :
    qmcEstimate N pts f = (N : ℝ)⁻¹ * ∑ i ∈ Finset.range N, f (pts i) := by rfl

/-- `R`-replicate randomly shifted QMC (RQMC) estimator on `[0, 1]^s`. -/
def rqmcEstimate {s : ℕ} (R N : ℕ) (pts : ℕ → ℕ → Fin s → ℝ) (shifts : ℕ → Fin s → ℝ)
    (f : (Fin s → ℝ) → ℝ) : ℝ :=
  (R : ℝ)⁻¹ * ∑ r ∈ Finset.range R, qmcEstimate N (fun i ↦ unitCubeShift (pts r i) (shifts r)) f

/-- Defining formula for `QMC.rqmcEstimate`. -/
lemma rqmcEstimate_def {s : ℕ} (R N : ℕ) (pts : ℕ → ℕ → Fin s → ℝ) (shifts : ℕ → Fin s → ℝ)
    (f : (Fin s → ℝ) → ℝ) :
    rqmcEstimate R N pts shifts f =
      (R : ℝ)⁻¹ * ∑ r ∈ Finset.range R,
        qmcEstimate N (fun i ↦ unitCubeShift (pts r i) (shifts r)) f := by rfl

@[simp, grind =]
lemma rqmcEstimate_apply {s : ℕ} (R N : ℕ) (pts : ℕ → ℕ → Fin s → ℝ) (shifts : ℕ → Fin s → ℝ)
    (f : (Fin s → ℝ) → ℝ) :
    rqmcEstimate R N pts shifts f =
      (R : ℝ)⁻¹ * ∑ r ∈ Finset.range R,
        qmcEstimate N (fun i ↦ unitCubeShift (pts r i) (shifts r)) f := by rfl

private lemma integrableOn_qmcEstimate_unitCubeShift {s N : ℕ} (pts : ℕ → Fin s → ℝ)
    {f : (Fin s → ℝ) → ℝ} (hf : IntegrableOn f (unitCube s) volume) :
    IntegrableOn (fun Δ ↦ qmcEstimate N (fun i ↦ unitCubeShift (pts i) Δ) f)
      (unitCube s) volume := by
  simp only [qmcEstimate_def]
  exact (integrable_finsetSum _ fun i _ ↦
    (measurePreserving_unitCubeShift (pts i)).integrable_comp_of_integrable hf).const_mul _

/-- **Unbiasedness of randomly shifted QMC**: for `0 < N`, any point set `pts`, and any
`IntegrableOn f (unitCube s) volume`, averaging `qmcEstimate` over a uniform shift `Δ ∈ [0, 1]^s`
recovers `∫ t in unitCube s, f t`. -/
theorem integral_qmcEstimate_unitCubeShift_eq {s N : ℕ} (hN : 0 < N) (pts : ℕ → Fin s → ℝ)
    {f : (Fin s → ℝ) → ℝ} (hf : IntegrableOn f (unitCube s) volume) :
    ∫ Δ in unitCube s, qmcEstimate N (fun i ↦ unitCubeShift (pts i) Δ) f =
      ∫ t in unitCube s, f t := by
  simp only [qmcEstimate_def]
  have hint : ∀ i ∈ Finset.range N,
      Integrable (fun Δ ↦ f (unitCubeShift (pts i) Δ)) (volume.restrict (unitCube s)) :=
    fun i _ ↦ (measurePreserving_unitCubeShift (pts i)).integrable_comp_of_integrable hf
  rw [integral_const_mul, integral_finsetSum _ hint]
  have hterm : ∀ i ∈ Finset.range N,
      (∫ Δ in unitCube s, f (unitCubeShift (pts i) Δ)) = ∫ t in unitCube s, f t := fun i _ ↦ by
    have hmp := measurePreserving_unitCubeShift (pts i)
    have hm :
        AEStronglyMeasurable f ((volume.restrict (unitCube s)).map (unitCubeShift (pts i))) := by
      rw [hmp.map_eq]; exact hf.aestronglyMeasurable
    rw [← integral_map hmp.measurable.aemeasurable hm, hmp.map_eq]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.2 hN.ne'), one_mul]

/-- **Unbiasedness of `R`-replicate RQMC** on an abstract probability space `(Ω, P)` when each
shift `shifts r` is uniformly distributed on `unitCube s`. -/
theorem integral_rqmcEstimate_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {s R N : ℕ} (hR : 0 < R) (hN : 0 < N) (pts : ℕ → ℕ → Fin s → ℝ)
    (shifts : ℕ → Ω → Fin s → ℝ)
    (hshifts : ∀ r ∈ Finset.range R, HasLaw (shifts r) (volume.restrict (unitCube s)) P)
    {f : (Fin s → ℝ) → ℝ} (hf : IntegrableOn f (unitCube s) volume) :
    ∫ ω, rqmcEstimate R N pts (fun r ↦ shifts r ω) f ∂P = ∫ t in unitCube s, f t := by
  simp only [rqmcEstimate_def]
  have hint_r : ∀ r ∈ Finset.range R,
      Integrable (fun ω ↦ qmcEstimate N (fun i ↦ unitCubeShift (pts r i) (shifts r ω)) f) P :=
    fun r hr ↦
      (hshifts r hr).integrable_fun_comp (integrableOn_qmcEstimate_unitCubeShift (pts r) hf)
  rw [integral_const_mul, integral_finsetSum _ hint_r]
  have hterm : ∀ r ∈ Finset.range R,
      (∫ ω, qmcEstimate N (fun i ↦ unitCubeShift (pts r i) (shifts r ω)) f ∂P) =
        ∫ t in unitCube s, f t := fun r hr ↦ by
    let g : (Fin s → ℝ) → ℝ := fun Δ ↦ qmcEstimate N (fun i ↦ unitCubeShift (pts r i) Δ) f
    have hg_int : Integrable g (volume.restrict (unitCube s)) :=
      integrableOn_qmcEstimate_unitCubeShift (pts r) hf
    have hcomp := (hshifts r hr).integral_comp hg_int.aestronglyMeasurable
    simpa [g, Function.comp_def] using
      hcomp.trans (integral_qmcEstimate_unitCubeShift_eq hN (pts r) hf)
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.2 hR.ne'), one_mul]

/-- **Independent-replication `1 / R` variance scaling**: if the `R` shifted QMC replicates are
mutually independent (`iIndepFun`), square-integrable (`MemLp 2`), and share variance `v`, then
their `R`-replicate average `rqmcEstimate` has variance `v / R`. -/
theorem variance_rqmcEstimate_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {s R N : ℕ} (hR : 0 < R) (pts : ℕ → ℕ → Fin s → ℝ) (shifts : ℕ → Ω → Fin s → ℝ)
    {f : (Fin s → ℝ) → ℝ}
    (hIndep : iIndepFun
      (fun r ω ↦ qmcEstimate N (fun i ↦ unitCubeShift (pts r i) (shifts r ω)) f) P)
    (hMem : ∀ r ∈ Finset.range R,
      MemLp (fun ω ↦ qmcEstimate N (fun i ↦ unitCubeShift (pts r i) (shifts r ω)) f) 2 P)
    {v : ℝ}
    (hVar : ∀ r ∈ Finset.range R,
      variance (fun ω ↦ qmcEstimate N (fun i ↦ unitCubeShift (pts r i) (shifts r ω)) f) P = v) :
    variance (fun ω ↦ rqmcEstimate R N pts (fun r ↦ shifts r ω) f) P = v / R := by
  let X : ℕ → Ω → ℝ := fun r ω ↦ qmcEstimate N (fun i ↦ unitCubeShift (pts r i) (shifts r ω)) f
  have hrq : (fun ω ↦ rqmcEstimate R N pts (fun r ↦ shifts r ω) f) =
      fun ω ↦ (R : ℝ)⁻¹ * ∑ r ∈ Finset.range R, X r ω := by
    funext ω; simp [X]
  have hsum : (fun ω ↦ ∑ r ∈ Finset.range R, X r ω) = ∑ r ∈ Finset.range R, X r := by
    funext ω; simp [Finset.sum_apply]
  rw [hrq, variance_const_mul, hsum,
    IndepFun.variance_sum hMem fun r₁ _ r₂ _ hne ↦ hIndep.indepFun hne,
    Finset.sum_congr rfl hVar, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hR0 : (R : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hR.ne'
  field_simp [hR0]

/-- **Independent-replication `1 / R` variance scaling from i.i.d. uniform shifts**: if `pts₀` is
a fixed QMC point set, `shifts` is an independent family of `unitCube s`-uniform shifts, and
`f` is square-integrable on `unitCube s`, then the `R`-replicate RQMC estimator has variance
`v / R`, where `v` is the single-shift QMC variance. -/
theorem variance_rqmcEstimate_of_iIndepFun_shifts {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {s R N : ℕ} (hR : 0 < R) (pts₀ : ℕ → Fin s → ℝ) (shifts : ℕ → Ω → Fin s → ℝ)
    (hIndep : iIndepFun shifts P)
    (hshifts : ∀ r, HasLaw (shifts r) (volume.restrict (unitCube s)) P)
    {f : (Fin s → ℝ) → ℝ} (hf : MemLp f 2 (volume.restrict (unitCube s))) :
    variance (fun ω ↦ rqmcEstimate R N (fun _ ↦ pts₀) (fun r ↦ shifts r ω) f) P =
      variance (fun Δ ↦ qmcEstimate N (fun i ↦ unitCubeShift (pts₀ i) Δ) f)
        (volume.restrict (unitCube s)) / R := by
  let g : (Fin s → ℝ) → ℝ := fun Δ ↦ qmcEstimate N (fun i ↦ unitCubeShift (pts₀ i) Δ) f
  have hg_memLp : MemLp g 2 (volume.restrict (unitCube s)) := by
    have hsum : g = (N : ℝ)⁻¹ • ∑ i ∈ Finset.range N, fun Δ ↦ f (unitCubeShift (pts₀ i) Δ) := by
      ext Δ; simp [g, Finset.sum_apply]
    rw [hsum]
    exact (memLp_finsetSum' _ fun i _ ↦
      hf.comp_measurePreserving (measurePreserving_unitCubeShift (pts₀ i))).const_smul _
  have hIndep_g : iIndepFun (fun r ω ↦ g (shifts r ω)) P :=
    hIndep.comp₀ (fun _ ↦ g) (fun r ↦ (hshifts r).aemeasurable)
      fun r ↦ (hshifts r).map_eq ▸ hg_memLp.aestronglyMeasurable.aemeasurable
  have hMem : ∀ r ∈ Finset.range R, MemLp (fun ω ↦ g (shifts r ω)) 2 P :=
    fun r _ ↦ (hshifts r).memLp_fun_comp hg_memLp
  have hVar : ∀ r ∈ Finset.range R,
      variance (fun ω ↦ g (shifts r ω)) P = variance g (volume.restrict (unitCube s)) := by
    intro r _
    have hm : AEMeasurable g (P.map (shifts r)) :=
      (hshifts r).map_eq ▸ hg_memLp.aestronglyMeasurable.aemeasurable
    have hvm := variance_map hm (hshifts r).aemeasurable
    rw [(hshifts r).map_eq] at hvm
    exact hvm.symm
  exact variance_rqmcEstimate_eq hR (fun _ ↦ pts₀) shifts hIndep_g hMem hVar

/-! ### Gaussian inverse-CDF pushforward and importance sampling -/

/-- `s`-dimensional standard Gaussian product measure `N(0, I_s)` on `Fin s → ℝ`. -/
def stdGaussianPi (s : ℕ) : Measure (Fin s → ℝ) :=
  Measure.pi fun _ : Fin s ↦ gaussianReal 0 1

/-- Defining formula for `QMC.stdGaussianPi`. -/
lemma stdGaussianPi_def (s : ℕ) :
    stdGaussianPi s = Measure.pi fun _ : Fin s ↦ gaussianReal 0 1 := by rfl

instance instIsProbabilityMeasureStdGaussianPi (s : ℕ) :
    IsProbabilityMeasure (stdGaussianPi s) := by rw [stdGaussianPi_def]; infer_instance

/-- `s`-dimensional product Gaussian proposal measure with coordinate standard deviations
`|α j|`. -/
def gaussianProposalPi {s : ℕ} (α : Fin s → ℝ) : Measure (Fin s → ℝ) :=
  Measure.pi fun j : Fin s ↦ gaussianReal 0 ((α j) ^ 2).toNNReal

/-- Defining formula for `QMC.gaussianProposalPi`. -/
lemma gaussianProposalPi_def {s : ℕ} (α : Fin s → ℝ) :
    gaussianProposalPi α = Measure.pi fun j : Fin s ↦ gaussianReal 0 ((α j) ^ 2).toNNReal := by
  rfl

@[simp]
lemma gaussianProposalPi_ones (s : ℕ) :
    gaussianProposalPi (fun _ : Fin s ↦ 1) = stdGaussianPi s := by
  simp [gaussianProposalPi_def, stdGaussianPi_def]

instance instIsProbabilityMeasureGaussianProposalPi {s : ℕ} (α : Fin s → ℝ) :
    IsProbabilityMeasure (gaussianProposalPi α) := by rw [gaussianProposalPi_def]; infer_instance

/-- Coordinatewise Gaussian inverse-CDF map `t ↦ (j ↦ Φ_{α_j}⁻¹(t j))`. -/
def gaussianQuantileVec {s : ℕ} (α t : Fin s → ℝ) : Fin s → ℝ :=
  fun j ↦ (gaussianReal 0 ((α j) ^ 2).toNNReal).quantile (t j)

/-- Defining formula for `QMC.gaussianQuantileVec`. -/
lemma gaussianQuantileVec_def {s : ℕ} (α t : Fin s → ℝ) :
    gaussianQuantileVec α t = fun j ↦ (gaussianReal 0 ((α j) ^ 2).toNNReal).quantile (t j) := by
  rfl

@[simp, grind =]
lemma gaussianQuantileVec_apply {s : ℕ} (α t : Fin s → ℝ) (j : Fin s) :
    gaussianQuantileVec α t j = (gaussianReal 0 ((α j) ^ 2).toNNReal).quantile (t j) := by rfl

/-- `gaussianQuantileVec α` is measurable for every scale vector `α : Fin s → ℝ`. -/
@[fun_prop]
lemma measurable_gaussianQuantileVec {s : ℕ} (α : Fin s → ℝ) :
    Measurable (gaussianQuantileVec α) := by
  refine measurable_pi_iff.mpr fun j ↦ ?_
  change Measurable fun t : Fin s → ℝ ↦ (gaussianReal 0 ((α j) ^ 2).toNNReal).quantile (t j)
  exact (Measure.measurable_quantile _).comp (measurable_pi_apply j)

/-- Scaling identity on `(0, 1)^s`: `gaussianQuantileVec α t j = α j * Φ⁻¹(t j)` when `0 ≤ α j`. -/
lemma gaussianQuantileVec_eq_mul {s : ℕ} {α t : Fin s → ℝ} (hα : ∀ j, 0 ≤ α j)
    (ht : ∀ j, t j ∈ Ioo 0 1) (j : Fin s) :
    gaussianQuantileVec α t j = α j * (gaussianReal 0 1).quantile (t j) := by
  rw [gaussianQuantileVec_apply, TauCeti.Probability.quantile_gaussianReal_eq_add_mul _ _ (ht j),
    zero_add, Real.coe_toNNReal _ (sq_nonneg (α j)), Real.sqrt_sq (hα j)]

/-- `gaussianQuantileVec α` pushes `volume.restrict (unitCube s)` forward to
`gaussianProposalPi α`. -/
theorem measurePreserving_gaussianQuantileVec {s : ℕ} (α : Fin s → ℝ) :
    MeasurePreserving (gaussianQuantileVec α)
      (volume.restrict (unitCube s)) (gaussianProposalPi α) := by
  rw [volume_restrict_unitCube s, gaussianProposalPi_def]
  refine MeasureTheory.measurePreserving_pi
    (fun _ : Fin s ↦ (volume : Measure ℝ).restrict (Icc (0 : ℝ) 1))
    (fun j : Fin s ↦ gaussianReal 0 ((α j) ^ 2).toNNReal) fun j ↦ ?_
  have hmp := Measure.measurePreserving_quantile (gaussianReal 0 ((α j) ^ 2).toNNReal)
  rwa [MeasureTheory.restrict_Ioo_eq_restrict_Icc] at hmp

/-- Pullback of a `gaussianProposalPi α`-integral to `unitCube s` via `gaussianQuantileVec α`. -/
theorem integral_gaussianProposalPi_eq_unitCube {s : ℕ} (α : Fin s → ℝ) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {g : (Fin s → ℝ) → E}
    (hg : AEStronglyMeasurable g (gaussianProposalPi α)) :
    ∫ y, g y ∂gaussianProposalPi α = ∫ t in unitCube s, g (gaussianQuantileVec α t) := by
  have hmp := measurePreserving_gaussianQuantileVec α
  have hm :
      AEStronglyMeasurable g ((volume.restrict (unitCube s)).map (gaussianQuantileVec α)) :=
    hmp.map_eq ▸ hg
  rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hm]

/-- Importance-sampling likelihood ratio `∏ j, φ(y j) / φ_{α_j}(y j)` between the standard
Gaussian density and the Gaussian proposal density with scales `α`. -/
def gaussianProposalRatio {s : ℕ} (α y : Fin s → ℝ) : ℝ :=
  ∏ j : Fin s,
    gaussianPDFReal 0 1 (y j) / gaussianPDFReal 0 ((α j) ^ 2).toNNReal (y j)

/-- Defining formula for `QMC.gaussianProposalRatio`. -/
lemma gaussianProposalRatio_def {s : ℕ} (α y : Fin s → ℝ) :
    gaussianProposalRatio α y =
      ∏ j : Fin s,
        gaussianPDFReal 0 1 (y j) / gaussianPDFReal 0 ((α j) ^ 2).toNNReal (y j) := by rfl

/-- At `α = 1`, `gaussianProposalRatio` equals `1`. -/
@[simp]
lemma gaussianProposalRatio_ones {s : ℕ} (y : Fin s → ℝ) :
    gaussianProposalRatio (fun _ : Fin s ↦ 1) y = 1 := by
  rw [gaussianProposalRatio_def]
  exact Finset.prod_eq_one fun j _ ↦ by
    simp [div_self (gaussianPDFReal_pos 0 1 (y j) one_ne_zero).ne']

/-- `gaussianProposalRatio α` is measurable for every `α : Fin s → ℝ`. -/
@[fun_prop]
lemma measurable_gaussianProposalRatio {s : ℕ} (α : Fin s → ℝ) :
    Measurable (gaussianProposalRatio α) :=
  Finset.measurable_prod _ fun j _ ↦
    ((measurable_gaussianPDFReal 0 1).comp (measurable_pi_apply j)).div
      ((measurable_gaussianPDFReal 0 ((α j) ^ 2).toNNReal).comp (measurable_pi_apply j))

/-- When `α j ≠ 0` for all `j`, `gaussianProposalRatio α y` is strictly positive everywhere. -/
lemma gaussianProposalRatio_pos {s : ℕ} {α : Fin s → ℝ} (hα : ∀ j, α j ≠ 0) (y : Fin s → ℝ) :
    0 < gaussianProposalRatio α y := by
  rw [gaussianProposalRatio_def]
  refine Finset.prod_pos fun j _ ↦ div_pos (gaussianPDFReal_pos 0 1 (y j) one_ne_zero) ?_
  have hv : ((α j) ^ 2).toNNReal ≠ 0 := by
    rw [ne_eq, Real.toNNReal_eq_zero, not_le]; exact sq_pos_of_ne_zero (hα j)
  exact gaussianPDFReal_pos 0 ((α j) ^ 2).toNNReal (y j) hv

/-- Closed form of the Gaussian importance-sampling ratio for positive scale parameters
`0 < α j`: `∏ j, α j * exp (-y j ^ 2 / 2 * (1 - (α j) ^ (-2 : ℝ)))`. -/
theorem gaussianProposalRatio_eq {s : ℕ} {α : Fin s → ℝ} (hα : ∀ j, 0 < α j) (y : Fin s → ℝ) :
    gaussianProposalRatio α y =
      ∏ j : Fin s, α j * Real.exp (-(y j) ^ 2 / 2 * (1 - (α j) ^ (-2 : ℝ))) := by
  rw [gaussianProposalRatio_def]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hαj : 0 < α j := hα j
  have hv_coe : (((α j) ^ 2).toNNReal : ℝ) = (α j) ^ 2 :=
    Real.coe_toNNReal _ (sq_nonneg (α j))
  rw [TauCeti.Probability.gaussianPDFReal_eq_gaussianPDFReal_zero_one 0 ((α j) ^ 2).toNNReal (y j),
    hv_coe, Real.sqrt_sq hαj.le, sub_zero, div_div_eq_mul_div,
    TauCeti.Probability.gaussianPDFReal_zero_one, TauCeti.Probability.gaussianPDFReal_zero_one]
  have hpi : (Real.sqrt (2 * Real.pi))⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_pos.2 (by positivity)).ne'
  have hrpow : (α j) ^ (-2 : ℝ) = ((α j) ^ 2)⁻¹ := by
    rw [Real.rpow_neg hαj.le, show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
  have hexp_diff :
      -(y j ^ 2 / 2) - -((y j / α j) ^ 2 / 2) = -(y j) ^ 2 / 2 * (1 - (α j) ^ (-2 : ℝ)) := by
    rw [hrpow]
    field_simp [hαj.ne']
    ring
  rw [show (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(y j ^ 2 / 2)) * α j /
      ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((y j / α j) ^ 2 / 2))) =
      α j * (((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(y j ^ 2 / 2))) /
        ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((y j / α j) ^ 2 / 2)))) by ring,
    mul_div_mul_left _ _ hpi, ← Real.exp_sub, hexp_diff]

private lemma gaussianProposalPi_eq_withDensity {s : ℕ} {α : Fin s → ℝ} (hα : ∀ j, α j ≠ 0) :
    gaussianProposalPi α =
      (Measure.pi fun _ : Fin s ↦ (volume : Measure ℝ)).withDensity
        fun y ↦ ENNReal.ofReal (∏ j : Fin s, gaussianPDFReal 0 ((α j) ^ 2).toNNReal (y j)) := by
  have hv : ∀ j : Fin s, ((α j) ^ 2).toNNReal ≠ 0 := fun j ↦ by
    rw [ne_eq, Real.toNNReal_eq_zero, not_le]
    exact sq_pos_of_ne_zero (hα j)
  have hfac : ∀ j : Fin s,
      gaussianReal 0 ((α j) ^ 2).toNNReal =
        (volume : Measure ℝ).withDensity
          fun x ↦ ENNReal.ofReal (gaussianPDFReal 0 ((α j) ^ 2).toNNReal x) := fun j ↦ by
    rw [gaussianReal_of_var_ne_zero 0 (hv j), gaussianPDF_def]
  have hprob : ∀ j : Fin s,
      IsProbabilityMeasure ((volume : Measure ℝ).withDensity
        fun x ↦ ENNReal.ofReal (gaussianPDFReal 0 ((α j) ^ 2).toNNReal x)) := fun j ↦ by
    rw [← hfac j]; infer_instance
  rw [gaussianProposalPi_def, funext hfac,
    TauCeti.pi_withDensity (fun _ : Fin s ↦ (volume : Measure ℝ)) fun j ↦
      (measurable_gaussianPDFReal 0 ((α j) ^ 2).toNNReal).ennreal_ofReal]
  refine withDensity_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  exact (ENNReal.ofReal_prod_of_nonneg fun j _ ↦ gaussianPDFReal_nonneg _ _ _).symm

/-- `stdGaussianPi s` equals `gaussianProposalPi α` weighted by `gaussianProposalRatio α` when
`α j ≠ 0` for all `j`. -/
theorem stdGaussianPi_eq_withDensity_gaussianProposalPi {s : ℕ} {α : Fin s → ℝ}
    (hα : ∀ j, α j ≠ 0) :
    stdGaussianPi s =
      (gaussianProposalPi α).withDensity (fun y ↦ ENNReal.ofReal (gaussianProposalRatio α y)) := by
  let f : (Fin s → ℝ) → ℝ≥0∞ :=
    fun y ↦ ENNReal.ofReal (∏ j : Fin s, gaussianPDFReal 0 ((α j) ^ 2).toNNReal (y j))
  let g : (Fin s → ℝ) → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (gaussianProposalRatio α y)
  have hf_meas : Measurable f := by
    refine (Finset.measurable_prod _ fun j _ ↦ ?_).ennreal_ofReal
    exact (measurable_gaussianPDFReal 0 ((α j) ^ 2).toNNReal).comp (measurable_pi_apply j)
  have hg_meas : Measurable g := (measurable_gaussianProposalRatio α).ennreal_ofReal
  have hmul_eq : (fun x ↦ ENNReal.ofReal (∏ i : Fin s, gaussianPDFReal 0 1 (x i))) = f * g := by
    funext y
    have hv : ∀ j : Fin s, ((α j) ^ 2).toNNReal ≠ 0 := fun j ↦ by
      rw [ne_eq, Real.toNNReal_eq_zero, not_le]
      exact sq_pos_of_ne_zero (hα j)
    have hpos_prod : 0 ≤ ∏ j : Fin s, gaussianPDFReal 0 ((α j) ^ 2).toNNReal (y j) :=
      Finset.prod_nonneg fun j _ ↦ gaussianPDFReal_nonneg _ _ _
    have hmul :
        (∏ j : Fin s, gaussianPDFReal 0 ((α j) ^ 2).toNNReal (y j)) * gaussianProposalRatio α y =
          ∏ j : Fin s, gaussianPDFReal 0 1 (y j) := by
      rw [gaussianProposalRatio_def, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      have hne : gaussianPDFReal 0 ((α j) ^ 2).toNNReal (y j) ≠ 0 :=
        (gaussianPDFReal_pos 0 ((α j) ^ 2).toNNReal (y j) (hv j)).ne'
      exact mul_div_cancel₀ _ hne
    change ENNReal.ofReal (∏ j : Fin s, gaussianPDFReal 0 1 (y j)) = f y * g y
    dsimp only [f, g]
    rw [← ENNReal.ofReal_mul hpos_prod, hmul]
  rw [stdGaussianPi_def, TauCeti.Probability.pi_gaussianReal_eq_withDensity (Fin s),
    gaussianProposalPi_eq_withDensity hα, hmul_eq]
  exact withDensity_mul _ hf_meas hg_meas

/-- Integrability under `stdGaussianPi s` is equivalent to integrability of the importance-weighted
integrand under `gaussianProposalPi α`. -/
theorem integrable_stdGaussianPi_iff_mul_gaussianProposalRatio {s : ℕ} {α : Fin s → ℝ}
    (hα : ∀ j, α j ≠ 0) (Q : (Fin s → ℝ) → ℝ) :
    Integrable Q (stdGaussianPi s) ↔
      Integrable (fun y ↦ Q y * gaussianProposalRatio α y) (gaussianProposalPi α) := by
  rw [stdGaussianPi_eq_withDensity_gaussianProposalPi hα,
    integrable_withDensity_iff_integrable_smul'
      (measurable_gaussianProposalRatio α).ennreal_ofReal
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integrable_congr (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (gaussianProposalRatio_pos hα y).le, smul_eq_mul, mul_comm]

/-- **Importance-sampling expectation identity** on `gaussianProposalPi α`. -/
theorem integral_mul_gaussianProposalRatio_eq {s : ℕ} {α : Fin s → ℝ}
    (hα : ∀ j, α j ≠ 0) (Q : (Fin s → ℝ) → ℝ) :
    ∫ y, Q y * gaussianProposalRatio α y ∂gaussianProposalPi α =
      ∫ y, Q y ∂stdGaussianPi s := by
  rw [stdGaussianPi_eq_withDensity_gaussianProposalPi hα,
    integral_withDensity_eq_integral_toReal_smul (measurable_gaussianProposalRatio α).ennreal_ofReal
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (gaussianProposalRatio_pos hα y).le, smul_eq_mul, mul_comm]

private lemma aestronglyMeasurable_comp_gaussianQuantileVec_iff {s : ℕ} {α : Fin s → ℝ}
    (hα : ∀ j, α j ≠ 0) (g : (Fin s → ℝ) → ℝ) :
    AEStronglyMeasurable (fun t ↦ g (gaussianQuantileVec α t)) (volume.restrict (unitCube s)) ↔
      AEStronglyMeasurable g (gaussianProposalPi α) := by
  have hv : ∀ j : Fin s, ((α j) ^ 2).toNNReal ≠ 0 := fun j ↦ by
    rw [ne_eq, Real.toNNReal_eq_zero, not_le]; exact sq_pos_of_ne_zero (hα j)
  let F : (Fin s → ℝ) → (Fin s → ℝ) :=
    fun y j ↦ cdf (gaussianReal 0 ((α j) ^ 2).toNNReal) (y j)
  have hF_mp : MeasurePreserving F (gaussianProposalPi α) (volume.restrict (unitCube s)) := by
    rw [gaussianProposalPi_def, volume_restrict_unitCube s]
    have hprob : ∀ _ : Fin s,
        IsProbabilityMeasure ((volume : Measure ℝ).restrict (Icc (0 : ℝ) 1)) := fun _ ↦ ⟨by simp⟩
    refine MeasureTheory.measurePreserving_pi
      (fun j : Fin s ↦ gaussianReal 0 ((α j) ^ 2).toNNReal)
      (fun _ : Fin s ↦ (volume : Measure ℝ).restrict (Icc (0 : ℝ) 1)) fun j ↦ ?_
    have hnull : NullSingletonClass (gaussianReal 0 ((α j) ^ 2).toNNReal) :=
      nullSingletonClass_gaussianReal (hv j)
    exact ⟨(cdf (gaussianReal 0 ((α j) ^ 2).toNNReal)).mono.measurable,
      Measure.cdf_map_eq_volume_restrict _⟩
  have hinv : ∀ y : Fin s → ℝ, gaussianQuantileVec α (F y) = y := fun y ↦ by
    ext j; rw [gaussianQuantileVec_apply]
    exact Measure.quantile_cdf _
      ((TauCeti.Probability.strictMono_cdf_gaussianReal 0 (hv j)).strictMonoOn _)
      ⟨TauCeti.Probability.cdf_gaussianReal_pos 0 (hv j) (y j),
        TauCeti.Probability.cdf_gaussianReal_lt_one 0 (hv j) (y j)⟩
  refine ⟨fun hg ↦ (hg.comp_quasiMeasurePreserving hF_mp.quasiMeasurePreserving).congr
      (Filter.Eventually.of_forall fun y ↦ by simp [Function.comp_apply, hinv y]),
    fun hg ↦ hg.comp_quasiMeasurePreserving
      (measurePreserving_gaussianQuantileVec α).quasiMeasurePreserving⟩

/-- **Importance-sampling expectation identity** on `unitCube s` via `gaussianQuantileVec α`. -/
theorem integral_unitCube_mul_gaussianProposalRatio_eq {s : ℕ} {α : Fin s → ℝ}
    (hα : ∀ j, α j ≠ 0) (Q : (Fin s → ℝ) → ℝ) :
    ∫ t in unitCube s,
        Q (gaussianQuantileVec α t) * gaussianProposalRatio α (gaussianQuantileVec α t) =
      ∫ y, Q y ∂stdGaussianPi s := by
  by_cases hmeas : AEStronglyMeasurable (fun y ↦ Q y * gaussianProposalRatio α y)
      (gaussianProposalPi α)
  · rw [← integral_gaussianProposalPi_eq_unitCube α hmeas,
      integral_mul_gaussianProposalRatio_eq hα Q]
  · have hmeas_t : ¬ AEStronglyMeasurable
        (fun t ↦ Q (gaussianQuantileVec α t) * gaussianProposalRatio α (gaussianQuantileVec α t))
        (volume.restrict (unitCube s)) :=
      fun ht ↦ hmeas ((aestronglyMeasurable_comp_gaussianQuantileVec_iff hα
        (fun y ↦ Q y * gaussianProposalRatio α y)).1 ht)
    have hmeas_Q : ¬ AEStronglyMeasurable Q (stdGaussianPi s) := by
      intro hQ
      let r : (Fin s → ℝ) → ℝ≥0 := fun y ↦ (gaussianProposalRatio α y).toNNReal
      have hr_meas : Measurable r := (measurable_gaussianProposalRatio α).real_toNNReal
      have hr_eq : (fun y ↦ (r y : ℝ≥0∞)) = fun y ↦ ENNReal.ofReal (gaussianProposalRatio α y) :=
        rfl
      rw [stdGaussianPi_eq_withDensity_gaussianProposalPi hα, ← hr_eq,
        aestronglyMeasurable_withDensity_iff hr_meas] at hQ
      exact hmeas (hQ.congr (Filter.Eventually.of_forall fun y ↦ by
        dsimp only; rw [smul_eq_mul, Real.coe_toNNReal _ (gaussianProposalRatio_pos hα y).le,
          mul_comm]))
    rw [integral_non_aestronglyMeasurable hmeas_t, integral_non_aestronglyMeasurable hmeas_Q]

/-- **Importance-sampling second-moment identity** on `gaussianProposalPi α`:
`E_{φ_α}[(Q(y) * φ(y) / φ_α(y))^2] = E_φ[Q(y)^2 * φ(y) / φ_α(y)]`. -/
theorem integral_sq_mul_gaussianProposalRatio_eq {s : ℕ} {α : Fin s → ℝ}
    (hα : ∀ j, α j ≠ 0) (Q : (Fin s → ℝ) → ℝ) :
    ∫ y, (Q y * gaussianProposalRatio α y) ^ 2 ∂gaussianProposalPi α =
      ∫ y, Q y ^ 2 * gaussianProposalRatio α y ∂stdGaussianPi s := by
  have hsq : (fun y ↦ (Q y * gaussianProposalRatio α y) ^ 2) =
      fun y ↦ (Q y ^ 2 * gaussianProposalRatio α y) * gaussianProposalRatio α y := funext fun _ ↦ by
    ring
  rw [hsq]
  exact integral_mul_gaussianProposalRatio_eq hα (fun y ↦ Q y ^ 2 * gaussianProposalRatio α y)

/-- **Importance-sampling second-moment identity** on `unitCube s`. -/
theorem integral_unitCube_sq_mul_gaussianProposalRatio_eq {s : ℕ} {α : Fin s → ℝ}
    (hα : ∀ j, α j ≠ 0) (Q : (Fin s → ℝ) → ℝ) :
    ∫ t in unitCube s,
        (Q (gaussianQuantileVec α t) * gaussianProposalRatio α (gaussianQuantileVec α t)) ^ 2 =
      ∫ y, Q y ^ 2 * gaussianProposalRatio α y ∂stdGaussianPi s := by
  have hsq :
      (fun t ↦ (Q (gaussianQuantileVec α t) *
          gaussianProposalRatio α (gaussianQuantileVec α t)) ^ 2) =
        fun t ↦ (Q (gaussianQuantileVec α t) ^ 2 *
          gaussianProposalRatio α (gaussianQuantileVec α t)) *
          gaussianProposalRatio α (gaussianQuantileVec α t) := funext fun _ ↦ by ring
  rw [hsq]
  exact integral_unitCube_mul_gaussianProposalRatio_eq hα
    (fun y ↦ Q y ^ 2 * gaussianProposalRatio α y)

/-! ### Standard Gaussian quantile derivative and Owen boundary growth bounds -/

/-- The standard Gaussian quantile `(gaussianReal 0 1).quantile` is differentiable on `(0, 1)`
with derivative `1 / φ(Φ⁻¹(t))`. -/
theorem hasDerivAt_quantile_gaussianReal_zero_one {t : ℝ} (ht : t ∈ Ioo 0 1) :
    HasDerivAt (fun u ↦ (gaussianReal 0 1).quantile u)
      (gaussianPDFReal 0 1 ((gaussianReal 0 1).quantile t))⁻¹ t := by
  have hev : (fun u ↦ (gaussianReal 0 1).quantile u) =ᶠ[𝓝 t]
      fun u ↦ Real.sqrt 2 * Real.erfInv (2 * u - 1) := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
    exact TauCeti.Probability.quantile_gaussianReal_zero_one hu
  have hlin : HasDerivAt (fun u : ℝ ↦ 2 * u - 1) 2 t := by
    simpa using ((hasDerivAt_id' t).const_mul 2).sub_const 1
  have hy : 2 * t - 1 ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hd : HasDerivAt (fun u ↦ Real.sqrt 2 * Real.erfInv (2 * u - 1))
      (Real.sqrt 2 * (Real.sqrt Real.pi / 2 * Real.exp (Real.erfInv (2 * t - 1) ^ 2) * 2)) t :=
    ((Real.hasDerivAt_erfInv hy).comp t hlin).const_mul (Real.sqrt 2)
  refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
  have hqt : (gaussianReal 0 1).quantile t = Real.sqrt 2 * Real.erfInv (2 * t - 1) :=
    TauCeti.Probability.quantile_gaussianReal_zero_one ht
  rw [TauCeti.Probability.gaussianPDFReal_zero_one, hqt, mul_inv, inv_inv, ← Real.exp_neg,
    neg_neg, mul_pow, Real.sq_sqrt zero_le_two,
    show 2 * Real.erfInv (2 * t - 1) ^ 2 / 2 = Real.erfInv (2 * t - 1) ^ 2 by ring,
    Real.sqrt_mul zero_le_two]
  ring

/-- Upper-tail symmetry of the standard Gaussian quantile:
`gaussianQ |(gaussianReal 0 1).quantile t| = min t (1 - t)` for `t ∈ (0, 1)`. -/
lemma gaussianQ_abs_quantile_gaussianReal {t : ℝ} (ht : t ∈ Ioo 0 1) :
    gaussianQ |(gaussianReal 0 1).quantile t| = min t (1 - t) := by
  rcases lt_trichotomy t (1 / 2) with hlt | rfl | hgt
  · have hqneg : (gaussianReal 0 1).quantile t < 0 :=
      quantile_gaussianReal_zero_one_lt_zero ⟨ht.1, hlt⟩
    rw [abs_of_neg hqneg, gaussianQ_neg_quantile_gaussianReal ht, min_eq_left (by linarith)]
  · rw [quantile_gaussianReal_zero_one_half, abs_zero, gaussianQ_zero]
    norm_num
  · have h1sub : 1 - t ∈ Ioo (0 : ℝ) (1 / 2) := ⟨sub_pos.2 ht.2, by linarith⟩
    have hqneg : (gaussianReal 0 1).quantile (1 - t) < 0 :=
      quantile_gaussianReal_zero_one_lt_zero h1sub
    have hqpos : 0 < (gaussianReal 0 1).quantile t := by
      rw [← sub_sub_cancel 1 t, quantile_gaussianReal_zero_one_one_sub ⟨h1sub.1, by linarith⟩]
      linarith
    rw [abs_of_pos hqpos, gaussianQ_quantile_gaussianReal ht, min_eq_right (by linarith)]

/-- **Owen boundary-growth bound on the standard Gaussian quantile derivative**:
`(φ(Φ⁻¹(t)))⁻¹ ≤ √(2 π e) * (min t (1 - t))⁻¹` for all `t ∈ (0, 1)`. -/
theorem abs_deriv_quantile_gaussianReal_zero_one_le {t : ℝ} (ht : t ∈ Ioo 0 1) :
    (gaussianPDFReal 0 1 ((gaussianReal 0 1).quantile t))⁻¹ ≤
      Real.sqrt (2 * Real.pi * Real.exp 1) * (min t (1 - t))⁻¹ := by
  set z : ℝ := (gaussianReal 0 1).quantile t
  have hφ_eq : gaussianPDFReal 0 1 z = gaussianPDFReal 0 1 |z| := by
    rcases le_or_gt 0 z with hz | hz
    · rw [abs_of_nonneg hz]
    · rw [abs_of_neg hz, TauCeti.Probability.gaussianPDFReal_zero_neg]
  have hmin_pos : 0 < min t (1 - t) := lt_min ht.1 (sub_pos.2 ht.2)
  have hsqrt_ge : 1 ≤ Real.sqrt (2 * Real.pi * Real.exp 1) := Real.one_le_sqrt.2 (by
    have := Real.one_le_exp zero_le_one; have := Real.pi_gt_three; nlinarith)
  rw [hφ_eq]
  rcases le_or_gt |z| 1 with hz1 | hz1
  · have hz_sq : |z| ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).2 (by simpa using hz1)
    have hinv_le : (gaussianPDFReal 0 1 |z|)⁻¹ ≤ Real.sqrt (2 * Real.pi * Real.exp 1) := by
      rw [TauCeti.Probability.gaussianPDFReal_zero_one, mul_inv, inv_inv, ← Real.exp_neg, neg_neg,
        Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
      refine mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le ?_) (Real.sqrt_nonneg _)
      rw [← Real.exp_nsmul, nsmul_eq_mul, Nat.cast_ofNat]; exact Real.exp_le_exp.2 (by nlinarith)
    have hone_le_inv : 1 ≤ (min t (1 - t))⁻¹ :=
      (one_le_inv₀ hmin_pos).2 ((min_le_left t (1 - t)).trans ht.2.le)
    calc (gaussianPDFReal 0 1 |z|)⁻¹ ≤ Real.sqrt (2 * Real.pi * Real.exp 1) * 1 := by linarith
      _ ≤ Real.sqrt (2 * Real.pi * Real.exp 1) * (min t (1 - t))⁻¹ :=
        mul_le_mul_of_nonneg_left hone_le_inv (Real.sqrt_nonneg _)
  · have hmin_lt : min t (1 - t) < gaussianPDFReal 0 1 |z| := by
      rw [← gaussianQ_abs_quantile_gaussianReal ht]
      calc gaussianQ |z| = 1 * gaussianQ |z| := (one_mul _).symm
        _ ≤ |z| * gaussianQ |z| := mul_le_mul_of_nonneg_right hz1.le (gaussianQ_nonneg |z|)
        _ < gaussianPDFReal 0 1 |z| := mul_gaussianQ_lt_gaussianPDFReal |z|
    calc (gaussianPDFReal 0 1 |z|)⁻¹ ≤ 1 * (min t (1 - t))⁻¹ := by
          simpa using (inv_strictAnti₀ hmin_pos hmin_lt).le
      _ ≤ Real.sqrt (2 * Real.pi * Real.exp 1) * (min t (1 - t))⁻¹ :=
        mul_le_mul_of_nonneg_right hsqrt_ge (inv_nonneg.2 hmin_pos.le)

/-- **Exponential-quantile Owen boundary-growth bound**: for `0 ≤ b`, `0 < δ`, and `t ∈ (0, 1)`,
`exp (b * |Φ⁻¹(t)|) ≤ exp (b ^ 2 / (2 * δ)) * (min t (1 - t)) ^ (-δ)`. -/
theorem exp_mul_abs_quantile_gaussianReal_zero_one_le {b δ t : ℝ} (hb : 0 ≤ b) (hδ : 0 < δ)
    (ht : t ∈ Ioo 0 1) :
    Real.exp (b * |(gaussianReal 0 1).quantile t|) ≤
      Real.exp (b ^ 2 / (2 * δ)) * (min t (1 - t)) ^ (-δ) := by
  let _ := hb
  set x : ℝ := |(gaussianReal 0 1).quantile t|
  have hmin_pos : 0 < min t (1 - t) := lt_min ht.1 (sub_pos.2 ht.2)
  have hcher : min t (1 - t) ≤ Real.exp (-x ^ 2 / 2) := by
    rw [← gaussianQ_abs_quantile_gaussianReal ht]
    have hq := gaussianQ_le_half_mul_exp_neg_sq_div_two (abs_nonneg _ : 0 ≤ x)
    have hexp_pos : 0 < Real.exp (-x ^ 2 / 2) := Real.exp_pos _
    linarith
  have hrpow_le : Real.exp (δ * x ^ 2 / 2) ≤ (min t (1 - t)) ^ (-δ) := by
    rw [show Real.exp (δ * x ^ 2 / 2) = (Real.exp (-x ^ 2 / 2)) ^ (-δ) by
      rw [← Real.exp_mul]; congr 1; ring]
    exact Real.rpow_le_rpow_of_nonpos hmin_pos hcher (by linarith)
  have hsq : b * x ≤ b ^ 2 / (2 * δ) + δ * x ^ 2 / 2 := by
    have h1 : 2 * δ * (b ^ 2 / (2 * δ) + δ * x ^ 2 / 2) = b ^ 2 + δ ^ 2 * x ^ 2 := by
      field_simp [hδ.ne']
    exact le_of_mul_le_mul_left (by nlinarith [sq_nonneg (b - δ * x)]) (by linarith : 0 < 2 * δ)
  calc Real.exp (b * x) ≤ Real.exp (b ^ 2 / (2 * δ) + δ * x ^ 2 / 2) := Real.exp_le_exp.2 hsq
    _ = Real.exp (b ^ 2 / (2 * δ)) * Real.exp (δ * x ^ 2 / 2) := Real.exp_add _ _
    _ ≤ Real.exp (b ^ 2 / (2 * δ)) * (min t (1 - t)) ^ (-δ) :=
      mul_le_mul_of_nonneg_left hrpow_le (Real.exp_nonneg _)

/-! ### 1-D stratified `(0, m, 1)`-net Owen boundary-growth variance theorem -/

/-- `2 ^ m`-stratum 1-D stratified uniform estimator on `[0, 1]` evaluated on
`u : Fin (2 ^ m) → ℝ`. -/
def stratifiedEstimator (m : ℕ) (f : ℝ → ℝ) (u : Fin (2 ^ m) → ℝ) : ℝ :=
  ((2 ^ m : ℝ))⁻¹ * ∑ k : Fin (2 ^ m), f (((k : ℝ) + u k) / (2 ^ m : ℝ))

/-- Defining formula for `QMC.stratifiedEstimator`. -/
lemma stratifiedEstimator_def (m : ℕ) (f : ℝ → ℝ) (u : Fin (2 ^ m) → ℝ) :
    stratifiedEstimator m f u =
      ((2 ^ m : ℝ))⁻¹ * ∑ k : Fin (2 ^ m), f (((k : ℝ) + u k) / (2 ^ m : ℝ)) := by rfl

@[simp, grind =]
lemma stratifiedEstimator_apply (m : ℕ) (f : ℝ → ℝ) (u : Fin (2 ^ m) → ℝ) :
    stratifiedEstimator m f u =
      ((2 ^ m : ℝ))⁻¹ * ∑ k : Fin (2 ^ m), f (((k : ℝ) + u k) / (2 ^ m : ℝ)) := by rfl

/-- Variance of the `2 ^ m`-interval stratified uniform estimator on `[0, 1]`. -/
def stratifiedMeanVariance (m : ℕ) (f : ℝ → ℝ) : ℝ :=
  variance (stratifiedEstimator m f)
    (Measure.pi fun _ : Fin (2 ^ m) ↦ (volume : Measure ℝ).restrict (Icc (0 : ℝ) 1))

/-- Defining formula for `QMC.stratifiedMeanVariance`. -/
lemma stratifiedMeanVariance_def (m : ℕ) (f : ℝ → ℝ) :
    stratifiedMeanVariance m f =
      variance (stratifiedEstimator m f)
        (Measure.pi fun _ : Fin (2 ^ m) ↦ (volume : Measure ℝ).restrict (Icc (0 : ℝ) 1)) := by rfl

/-- `stratifiedMeanVariance` is always nonnegative. -/
lemma stratifiedMeanVariance_nonneg (m : ℕ) (f : ℝ → ℝ) : 0 ≤ stratifiedMeanVariance m f :=
  variance_nonneg _ _

/-- Equivalent formulation of `stratifiedMeanVariance` over `volume.restrict (unitCube (2 ^ m))`. -/
lemma stratifiedMeanVariance_eq_variance_unitCube (m : ℕ) (f : ℝ → ℝ) :
    stratifiedMeanVariance m f =
      variance (stratifiedEstimator m f) (volume.restrict (unitCube (2 ^ m))) := by
  rw [stratifiedMeanVariance_def, volume_restrict_unitCube (2 ^ m)]

/-- Decomposition of the stratified variance as `((2 ^ m)⁻¹) ^ 2` times the sum of the `2 ^ m`
per-stratum variances when each stratum slice is in `L²`. -/
lemma stratifiedMeanVariance_eq_inv_sq_mul_sum_variance {m : ℕ} {f : ℝ → ℝ}
    (hMem : ∀ k : Fin (2 ^ m),
      MemLp (fun u : ℝ ↦ f (((k : ℝ) + u) / (2 ^ m : ℝ))) 2 (volume.restrict (Icc (0 : ℝ) 1))) :
    stratifiedMeanVariance m f =
      (((2 ^ m : ℝ))⁻¹) ^ 2 *
        ∑ k : Fin (2 ^ m),
          variance (fun u : ℝ ↦ f (((k : ℝ) + u) / (2 ^ m : ℝ)))
            (volume.restrict (Icc (0 : ℝ) 1)) := by
  rw [stratifiedMeanVariance_def]
  have hpi : stratifiedEstimator m f =
      fun u : Fin (2 ^ m) → ℝ ↦
        ((2 ^ m : ℝ))⁻¹ * ∑ k : Fin (2 ^ m), f (((k : ℝ) + u k) / (2 ^ m : ℝ)) := by
    ext u; rfl
  have hsum : (fun u : Fin (2 ^ m) → ℝ ↦ ∑ k : Fin (2 ^ m), f (((k : ℝ) + u k) / (2 ^ m : ℝ))) =
      ∑ k : Fin (2 ^ m), fun u : Fin (2 ^ m) → ℝ ↦ f (((k : ℝ) + u k) / (2 ^ m : ℝ)) := by
    ext u; simp
  have hprob : IsProbabilityMeasure ((volume : Measure ℝ).restrict (Icc (0 : ℝ) 1)) := ⟨by simp⟩
  rw [hpi, variance_const_mul, hsum, variance_sum_pi hMem]

/-- Unbiasedness of the `2 ^ m`-stratum stratified estimator on `[0, 1]`. -/
theorem integral_stratifiedEstimator_eq {m : ℕ} {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 1) :
    ∫ u in unitCube (2 ^ m), stratifiedEstimator m f u = ∫ t in (0 : ℝ)..1, f t := by
  have hMpos : (0 : ℝ) < (2 ^ m : ℕ) := by positivity
  have hMcast : ((2 ^ m : ℕ) : ℝ) = (2 ^ m : ℝ) := by push_cast; rfl
  have hMne : (2 ^ m : ℝ) ≠ 0 := by positivity
  have hprob : IsProbabilityMeasure ((volume : Measure ℝ).restrict (Icc (0 : ℝ) 1)) := ⟨by simp⟩
  have hslice_int : ∀ k : Fin (2 ^ m),
      Integrable (fun u : ℝ ↦ f (((k : ℝ) + u) / (2 ^ m : ℝ)))
        (volume.restrict (Icc (0 : ℝ) 1)) := fun k ↦ by
    have ha : (k : ℝ) / (2 ^ m : ℝ) ∈ [[(0 : ℝ), 1]] := by
      rw [uIcc_of_le zero_le_one, ← hMcast]
      exact ⟨by positivity, (div_le_one hMpos).2 (Nat.cast_le.2 k.isLt.le)⟩
    have hb : ((k : ℝ) + 1) / (2 ^ m : ℝ) ∈ [[(0 : ℝ), 1]] := by
      rw [uIcc_of_le zero_le_one, ← hMcast]
      exact ⟨by positivity, (div_le_one hMpos).2 (by exact_mod_cast (k.isLt : k.val + 1 ≤ 2 ^ m))⟩
    have hmul : IntervalIntegrable (fun x : ℝ ↦ f ((2 ^ m : ℝ)⁻¹ * x)) volume
        (k : ℝ) ((k : ℝ) + 1) := by
      simpa [div_eq_mul_inv, hMne] using
        (hf.mono_set (uIcc_subset_uIcc ha hb)).comp_mul_left (c := (2 ^ m : ℝ)⁻¹)
    have hadd : IntervalIntegrable (fun u : ℝ ↦ f ((2 ^ m : ℝ)⁻¹ * (u + (k : ℝ)))) volume 0 1 := by
      simpa using hmul.comp_add_right (k : ℝ)
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one] at hadd
    exact hadd.congr_fun
      (fun u _ ↦ by dsimp only; rw [add_comm u (k : ℝ), mul_comm, ← div_eq_mul_inv])
      measurableSet_Icc
  have hcoord : ∀ k : Fin (2 ^ m),
      ∫ u : Fin (2 ^ m) → ℝ, f (((k : ℝ) + u k) / (2 ^ m : ℝ))
          ∂volume.restrict (unitCube (2 ^ m)) =
        ∫ u in (0 : ℝ)..1, f (((k : ℝ) + u) / (2 ^ m : ℝ)) := fun k ↦ by
    have hmp := measurePreserving_eval_unitCube (s := 2 ^ m) k
    have hm : AEStronglyMeasurable (fun u : ℝ ↦ f (((k : ℝ) + u) / (2 ^ m : ℝ)))
        ((volume.restrict (unitCube (2 ^ m))).map fun u : Fin (2 ^ m) → ℝ ↦ u k) := by
      rw [hmp.map_eq]; exact (hslice_int k).aestronglyMeasurable
    have hint_eq := integral_map hmp.measurable.aemeasurable hm
    rw [hmp.map_eq] at hint_eq
    rw [← hint_eq, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  have hsum_split :
      (∫ u in unitCube (2 ^ m), stratifiedEstimator m f u) =
        (2 ^ m : ℝ)⁻¹ * ∑ k : Fin (2 ^ m),
          ∫ u : Fin (2 ^ m) → ℝ, f (((k : ℝ) + u k) / (2 ^ m : ℝ))
            ∂volume.restrict (unitCube (2 ^ m)) := by
    rw [show stratifiedEstimator m f =
        fun u ↦ (2 ^ m : ℝ)⁻¹ * ∑ k : Fin (2 ^ m), f (((k : ℝ) + u k) / (2 ^ m : ℝ)) by ext; rfl,
      integral_const_mul]
    congr 1
    exact integral_finsetSum Finset.univ fun k _ ↦
      (measurePreserving_eval_unitCube (s := 2 ^ m) k).integrable_comp_of_integrable (hslice_int k)
  rw [hsum_split, Finset.sum_congr rfl fun k _ ↦ hcoord k]
  have hpiece : ∀ k : Fin (2 ^ m),
      (∫ u in (0 : ℝ)..1, f (((k : ℝ) + u) / (2 ^ m : ℝ))) =
        (2 ^ m : ℝ) *
          ∫ t in ((k : ℝ) / (2 ^ m : ℝ))..(((k.val + 1 : ℕ) : ℝ) / (2 ^ m : ℝ)), f t := fun k ↦ by
    have h1 : (fun u : ℝ ↦ f (((k : ℝ) + u) / (2 ^ m : ℝ))) =
        fun u ↦ f ((k : ℝ) / (2 ^ m : ℝ) + u / (2 ^ m : ℝ)) := funext fun u ↦ by rw [add_div]
    have hinv := intervalIntegral.inv_mul_integral_comp_add_div
      (f := f) (a := (0 : ℝ)) (b := 1) (c := (2 ^ m : ℝ)) (d := (k : ℝ) / (2 ^ m : ℝ))
    rw [zero_div, add_zero, ← add_div] at hinv
    rw [Nat.cast_add, Nat.cast_one, h1, ← hinv, ← mul_assoc, mul_inv_cancel₀ hMne, one_mul]
  rw [Finset.sum_congr rfl fun k _ ↦ hpiece k, ← Finset.mul_sum, ← mul_assoc,
    inv_mul_cancel₀ hMne, one_mul, Fin.sum_univ_eq_sum_range (fun k : ℕ ↦
      ∫ t in ((k : ℝ) / (2 ^ m : ℝ))..(((k + 1 : ℕ) : ℝ) / (2 ^ m : ℝ)), f t) (2 ^ m)]
  have hadj :
      ∑ k ∈ Finset.range (2 ^ m),
          (∫ t in ((k : ℝ) / (2 ^ m : ℝ))..(((k + 1 : ℕ) : ℝ) / (2 ^ m : ℝ)), f t) =
        ∫ t in ((0 : ℕ) : ℝ) / (2 ^ m : ℝ)..(((2 ^ m : ℕ) : ℝ) / (2 ^ m : ℝ)), f t := by
    refine intervalIntegral.sum_integral_adjacent_intervals
      (a := fun k : ℕ ↦ (k : ℝ) / (2 ^ m : ℝ)) fun k hk ↦ ?_
    have ha : (k : ℝ) / (2 ^ m : ℝ) ∈ [[(0 : ℝ), 1]] := by
      rw [uIcc_of_le zero_le_one, ← hMcast]
      exact ⟨by positivity, (div_le_one hMpos).2 (by exact_mod_cast hk.le)⟩
    have hb : ((k + 1 : ℕ) : ℝ) / (2 ^ m : ℝ) ∈ [[(0 : ℝ), 1]] := by
      rw [uIcc_of_le zero_le_one, ← hMcast]
      exact ⟨by positivity, (div_le_one hMpos).2 (by exact_mod_cast hk)⟩
    exact hf.mono_set (uIcc_subset_uIcc ha hb)
  simpa [Nat.cast_zero, zero_div, hMcast, div_self hMne] using hadj

/-- Explicit boundary-growth variance constant `C_δ = 2 / (1 - 2 * δ) + 4` for
`0 < δ < 1 / 2`. -/
def owenStratifiedConst (δ : ℝ) : ℝ :=
  2 / (1 - 2 * δ) + 4

/-- Defining formula for `QMC.owenStratifiedConst`. -/
lemma owenStratifiedConst_def (δ : ℝ) :
    owenStratifiedConst δ = 2 / (1 - 2 * δ) + 4 := by rfl

/-- `owenStratifiedConst δ` is strictly positive for `δ < 1 / 2`. -/
lemma owenStratifiedConst_pos {δ : ℝ} (hδ : δ < 1 / 2) : 0 < owenStratifiedConst δ := by
  rw [owenStratifiedConst_def]
  have h1 : 0 < 1 - 2 * δ := by linarith
  positivity

private lemma stratum_mem_Ioo {M : ℕ} (hM : 0 < M) (k : Fin M) {u : ℝ} (hu : u ∈ Ioo 0 1) :
    ((k : ℝ) + u) / (M : ℝ) ∈ Ioo 0 1 := by
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.2 hM
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k.val
  have hk1 : (k : ℝ) + 1 ≤ M := by exact_mod_cast k.isLt
  exact ⟨div_pos (by linarith [hu.1]) hMpos, (div_lt_one hMpos).2 (by linarith [hu.2])⟩

private lemma min_one_sub_ge_div {M : ℕ} (hM : 0 < M) (k : Fin M) (u : ℝ) :
    min u (1 - u) / (M : ℝ) ≤
      min (((k : ℝ) + u) / (M : ℝ)) (1 - ((k : ℝ) + u) / (M : ℝ)) := by
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.2 hM
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k.val
  have hk1 : (k : ℝ) + 1 ≤ M := by exact_mod_cast k.isLt
  have h1 : min u (1 - u) / (M : ℝ) ≤ ((k : ℝ) + u) / (M : ℝ) :=
    div_le_div_of_nonneg_right ((min_le_left _ _).trans (by linarith)) hMpos.le
  have h2 : min u (1 - u) / (M : ℝ) ≤ 1 - ((k : ℝ) + u) / (M : ℝ) := by
    rw [one_sub_div hMpos.ne']
    exact div_le_div_of_nonneg_right ((min_le_right _ _).trans (by linarith)) hMpos.le
  exact le_min h1 h2

private lemma integral_rpow_unit_eq {r : ℝ} (hr : -1 < r) :
    ∫ u in (0 : ℝ)..1, u ^ r = (r + 1)⁻¹ := by
  rw [integral_rpow (Or.inl hr), Real.one_rpow, Real.zero_rpow (by linarith), sub_zero, one_div]

private lemma integral_one_sub_rpow_unit_eq {r : ℝ} (hr : -1 < r) :
    ∫ u in (0 : ℝ)..1, (1 - u) ^ r = (r + 1)⁻¹ := by
  have h := intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ r) (1 : ℝ) (a := 0) (b := 1)
  rw [sub_zero, sub_self, integral_rpow_unit_eq hr] at h
  exact h

private lemma intervalIntegrable_one_sub_rpow {r : ℝ} (hr : -1 < r) :
    IntervalIntegrable (fun u : ℝ ↦ (1 - u) ^ r) volume 0 1 := by
  have h := (intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := 1) hr).comp_sub_left 1
  simpa using h.symm

private lemma sum_inv_sq_le_two (K : ℕ) :
    ∑ j ∈ Finset.Ico 1 (K + 1), ((j : ℝ) ^ 2)⁻¹ ≤ 2 := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · norm_num
  have hsplit : Finset.Ico 1 (K + 1) = insert 1 (Finset.Ico 2 (K + 1)) := by
    ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  have hterm : ∀ j ∈ Finset.Ico 2 (K + 1),
      ((j : ℝ) ^ 2)⁻¹ ≤ ((j - 1 : ℕ) : ℝ)⁻¹ - (j : ℝ)⁻¹ := fun j hj ↦ by
    rw [Finset.mem_Ico] at hj
    have hj_pos : (0 : ℝ) < j := Nat.cast_pos.2 (by omega)
    have hjm1_pos : (0 : ℝ) < ((j - 1 : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
    have hcast : (j : ℝ) - ((j - 1 : ℕ) : ℝ) = 1 := by
      have h' : ((j - 1 : ℕ) : ℝ) + 1 = (j : ℝ) := by
        exact_mod_cast (show (j - 1 : ℕ) + 1 = j by omega)
      linarith
    have hsub : ((j - 1 : ℕ) : ℝ)⁻¹ - (j : ℝ)⁻¹ = ((j : ℝ) * ((j - 1 : ℕ) : ℝ))⁻¹ := by
      rw [inv_sub_inv hjm1_pos.ne' hj_pos.ne', hcast, one_div, mul_comm]
    rw [hsub]
    refine inv_anti₀ (mul_pos hj_pos hjm1_pos) ?_
    rw [sq]; exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.sub_le j 1) hj_pos.le
  have htel :
      ∑ j ∈ Finset.Ico 2 (K + 1), (((j - 1 : ℕ) : ℝ)⁻¹ - (j : ℝ)⁻¹) = 1 - (K : ℝ)⁻¹ := by
    have hbij :
        ∑ j ∈ Finset.Ico 2 (K + 1), (((j - 1 : ℕ) : ℝ)⁻¹ - (j : ℝ)⁻¹) =
          ∑ i ∈ Finset.range (K - 1), (((i + 1 : ℕ) : ℝ)⁻¹ - ((i + 2 : ℕ) : ℝ)⁻¹) := by
      refine Finset.sum_bij (fun j _ ↦ j - 2) ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_Ico] at hj; rw [Finset.mem_range]; omega
      · intro a ha b hb hab; rw [Finset.mem_Ico] at ha hb; omega
      · intro i hi; rw [Finset.mem_range] at hi
        exact ⟨i + 2, Finset.mem_Ico.2 ⟨by omega, by omega⟩, by omega⟩
      · intro j hj; rw [Finset.mem_Ico] at hj; congr 3 <;> omega
    rw [hbij, Finset.sum_range_sub' (fun i : ℕ ↦ ((i + 1 : ℕ) : ℝ)⁻¹) (K - 1)]
    simp [Nat.sub_add_cancel hK]
  rw [hsplit, Finset.sum_insert (by simp)]
  have hle := (Finset.sum_le_sum hterm).trans_eq htel
  have hinv : 0 ≤ (K : ℝ)⁻¹ := by positivity
  linarith

private lemma aesm_stratum {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Ioo 0 1))
    {M : ℕ} (hM : 0 < M) (k : Fin M) :
    AEStronglyMeasurable (fun u : ℝ ↦ f (((k : ℝ) + u) / (M : ℝ)))
      (volume.restrict (Icc (0 : ℝ) 1)) := by
  rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
  have hcont : ContinuousOn (fun u : ℝ ↦ f (((k : ℝ) + u) / (M : ℝ))) (Ioo 0 1) :=
    hf_cont.comp (((continuous_const.add continuous_id).div_const _).continuousOn)
      fun u hu ↦ stratum_mem_Ioo hM k hu
  exact hcont.aestronglyMeasurable measurableSet_Ioo

private lemma div_rpow_neg_sq {a b δ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ((a / b) ^ (-δ)) ^ 2 = b ^ (2 * δ) * a ^ (-2 * δ) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg ha hb),
    show -δ * (2 : ℕ) = -(2 * δ) by push_cast; ring,
    Real.div_rpow ha hb, Real.rpow_neg hb, div_inv_eq_mul, mul_comm, show -(2 * δ) = -2 * δ by ring]

private lemma memLp_stratum {f : ℝ → ℝ} {δ B : ℝ} (hδ0 : 0 < δ)
    (hf_cont : ContinuousOn f (Ioo 0 1)) (hf_bd : ∀ t ∈ Ioo 0 1, |f t| ≤ B * (min t (1 - t)) ^ (-δ))
    (hmaj_int : IntervalIntegrable (fun u : ℝ ↦ u ^ (-2 * δ) + (1 - u) ^ (-2 * δ)) volume 0 1)
    {M : ℕ} (hM : 0 < M) (k : Fin M) :
    MemLp (fun u : ℝ ↦ f (((k : ℝ) + u) / (M : ℝ))) 2 (volume.restrict (Icc (0 : ℝ) 1)) := by
  have hMreal : (0 : ℝ) < M := Nat.cast_pos.2 hM
  have hX_meas := aesm_stratum hf_cont hM k
  refine (memLp_two_iff_integrable_sq hX_meas).2 ?_
  change IntegrableOn (fun u : ℝ ↦ f (((k : ℝ) + u) / (M : ℝ)) ^ 2) (Icc (0 : ℝ) 1) volume
  rw [← intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one]
  refine (hmaj_int.const_mul (B ^ 2 * (M : ℝ) ^ (2 * δ))).mono_fun ?_ ?_
  · rw [uIoc_of_le zero_le_one]
    exact (hX_meas.pow 2).mono_measure (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
  rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_uIoc, uIoc_of_le zero_le_one]
  filter_upwards [Set.Countable.ae_notMem (Set.countable_singleton (1 : ℝ)) volume]
    with u hu1 huIoc
  have hu : u ∈ Ioo (0 : ℝ) 1 := ⟨huIoc.1, lt_of_le_of_ne huIoc.2 hu1⟩
  have ht : ((k : ℝ) + u) / (M : ℝ) ∈ Ioo 0 1 := stratum_mem_Ioo hM k hu
  have hmin_pos : 0 < min u (1 - u) := lt_min hu.1 (sub_pos.2 hu.2)
  have hmin_str : 0 < min (((k : ℝ) + u) / (M : ℝ)) (1 - ((k : ℝ) + u) / (M : ℝ)) :=
    lt_min ht.1 (sub_pos.2 ht.2)
  have hbd1 : (f (((k : ℝ) + u) / (M : ℝ))) ^ 2 ≤
      B ^ 2 * (min (((k : ℝ) + u) / (M : ℝ)) (1 - ((k : ℝ) + u) / (M : ℝ))) ^ (-2 * δ) := by
    have hsq : (f (((k : ℝ) + u) / (M : ℝ))) ^ 2 ≤
        (B * (min (((k : ℝ) + u) / (M : ℝ)) (1 - ((k : ℝ) + u) / (M : ℝ))) ^ (-δ)) ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hf_bd _ ht) 2
    refine hsq.trans_eq ?_
    rw [mul_pow]; congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_mul hmin_str.le]; congr 1; ring
  have hbd2 : (min (((k : ℝ) + u) / (M : ℝ)) (1 - ((k : ℝ) + u) / (M : ℝ))) ^ (-2 * δ) ≤
      (M : ℝ) ^ (2 * δ) * (u ^ (-2 * δ) + (1 - u) ^ (-2 * δ)) := by
    have h1 := Real.rpow_le_rpow_of_nonpos (div_pos hmin_pos hMreal)
      (min_one_sub_ge_div hM k u) (by linarith : -2 * δ ≤ 0)
    have h2 : (min u (1 - u) / (M : ℝ)) ^ (-2 * δ) =
        (M : ℝ) ^ (2 * δ) * (min u (1 - u)) ^ (-2 * δ) := by
      rw [Real.div_rpow hmin_pos.le hMreal.le, show (-2 * δ : ℝ) = -(2 * δ) by ring,
        Real.rpow_neg hMreal.le, div_inv_eq_mul, mul_comm, show -(2 * δ) = -2 * δ by ring]
    have h3 : (min u (1 - u)) ^ (-2 * δ) ≤ u ^ (-2 * δ) + (1 - u) ^ (-2 * δ) := by
      rcases le_total u (1 - u) with h | h
      · rw [min_eq_left h]; exact le_add_of_nonneg_right (Real.rpow_nonneg (sub_pos.2 hu.2).le _)
      · rw [min_eq_right h]; exact le_add_of_nonneg_left (Real.rpow_nonneg hu.1.le _)
    exact h1.trans (h2.trans_le (mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg hMreal.le _)))
  have hpos_rhs : 0 ≤ B ^ 2 * (M : ℝ) ^ (2 * δ) * (u ^ (-2 * δ) + (1 - u) ^ (-2 * δ)) :=
    mul_nonneg (mul_nonneg (sq_nonneg B) (Real.rpow_nonneg hMreal.le _))
      (add_nonneg (Real.rpow_nonneg hu.1.le _) (Real.rpow_nonneg (sub_pos.2 hu.2).le _))
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Real.norm_eq_abs, abs_of_nonneg hpos_rhs]
  calc
    (f (((k : ℝ) + u) / (M : ℝ))) ^ 2
        ≤ B ^ 2 * ((M : ℝ) ^ (2 * δ) * (u ^ (-2 * δ) + (1 - u) ^ (-2 * δ))) :=
          hbd1.trans (mul_le_mul_of_nonneg_left hbd2 (sq_nonneg B))
    _ = B ^ 2 * (M : ℝ) ^ (2 * δ) * (u ^ (-2 * δ) + (1 - u) ^ (-2 * δ)) := by ring

private lemma variance_le_integral_dom {g w : ℝ → ℝ}
    (hg : AEStronglyMeasurable g (volume.restrict (Icc (0 : ℝ) 1)))
    (hg2 : MemLp g 2 (volume.restrict (Icc (0 : ℝ) 1)))
    (hw : IntervalIntegrable w volume 0 1)
    (hdom : ∀ u ∈ Ioo (0 : ℝ) 1, g u ^ 2 ≤ w u) :
    variance g (volume.restrict (Icc (0 : ℝ) 1)) ≤ ∫ u in (0 : ℝ)..1, w u := by
  have hprob : IsProbabilityMeasure ((volume : Measure ℝ).restrict (Icc (0 : ℝ) 1)) := ⟨by simp⟩
  have h1 := variance_le_expectation_sq hg
  have hsq_int : IntervalIntegrable (fun u ↦ g u ^ 2) volume 0 1 := by
    have h : IntegrableOn (fun u ↦ g u ^ 2) (Icc (0 : ℝ) 1) volume := hg2.integrable_sq
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).2 h
  have hX_eq : (∫ u in Icc (0 : ℝ) 1, (g ^ 2) u) = ∫ u in (0 : ℝ)..1, g u ^ 2 := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]; rfl
  have hmono : ∫ u in (0 : ℝ)..1, g u ^ 2 ≤ ∫ u in (0 : ℝ)..1, w u := by
    refine intervalIntegral.integral_mono_ae_restrict zero_le_one hsq_int hw ?_
    rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Icc]
    filter_upwards [Set.Countable.ae_notMem ((Set.countable_singleton (0 : ℝ)).insert 1) volume]
      with u hu01 huIcc
    exact hdom u ⟨lt_of_le_of_ne huIcc.1 (Ne.symm fun h ↦ hu01 (by simp [h])),
      lt_of_le_of_ne huIcc.2 fun h ↦ hu01 (by simp [h])⟩
  exact h1.trans (hX_eq ▸ hmono)

private lemma variance_boundary_zero_le {f : ℝ → ℝ} {δ B : ℝ} (hδ1 : δ < 1 / 2)
    (hf_cont : ContinuousOn f (Ioo 0 1)) (hf_bd : ∀ t ∈ Ioo 0 1, |f t| ≤ B * (min t (1 - t)) ^ (-δ))
    {M : ℕ} (hM2 : 2 ≤ M)
    (hMem0 : MemLp (fun u : ℝ ↦ f ((0 + u) / (M : ℝ))) 2 (volume.restrict (Icc (0 : ℝ) 1))) :
    variance (fun u : ℝ ↦ f ((0 + u) / (M : ℝ))) (volume.restrict (Icc (0 : ℝ) 1)) ≤
      B ^ 2 * (M : ℝ) ^ (2 * δ) / (1 - 2 * δ) := by
  have hMpos : 0 < M := by omega
  have hMreal : (0 : ℝ) < M := Nat.cast_pos.2 hMpos
  have h2δ : -1 < -2 * δ := by linarith
  have hdom : ∀ u ∈ Ioo (0 : ℝ) 1,
      f ((0 + u) / (M : ℝ)) ^ 2 ≤ B ^ 2 * (M : ℝ) ^ (2 * δ) * u ^ (-2 * δ) := by
    intro u hu
    have ht : (0 + u) / (M : ℝ) ∈ Ioo 0 1 := by simpa using stratum_mem_Ioo hMpos ⟨0, hMpos⟩ hu
    have hM2r : (2 : ℝ) ≤ M := by exact_mod_cast hM2
    have hhalf : u / (M : ℝ) ≤ 1 - u / (M : ℝ) := by
      have : u / (M : ℝ) ≤ 1 / 2 := (div_le_div_iff₀ hMreal zero_lt_two).2 (by nlinarith [hu.2])
      linarith
    have hmin_eq : min ((0 + u) / (M : ℝ)) (1 - (0 + u) / (M : ℝ)) = u / (M : ℝ) := by
      rw [zero_add, min_eq_left hhalf]
    have hsq : f ((0 + u) / (M : ℝ)) ^ 2 ≤ (B * (u / (M : ℝ)) ^ (-δ)) ^ 2 := by
      simpa only [sq_abs, hmin_eq] using pow_le_pow_left₀ (abs_nonneg _) (hf_bd _ ht) 2
    exact hsq.trans_eq (by rw [mul_pow, div_rpow_neg_sq hu.1.le hMreal.le, mul_assoc])
  refine (variance_le_integral_dom (by simpa using aesm_stratum hf_cont hMpos ⟨0, hMpos⟩) hMem0
    ((intervalIntegral.intervalIntegrable_rpow' h2δ).const_mul _) hdom).trans_eq ?_
  rw [intervalIntegral.integral_const_mul, integral_rpow_unit_eq h2δ,
    show -2 * δ + 1 = 1 - 2 * δ by ring, div_eq_mul_inv]

private lemma variance_boundary_last_le {f : ℝ → ℝ} {δ B : ℝ} (hδ1 : δ < 1 / 2)
    (hf_cont : ContinuousOn f (Ioo 0 1)) (hf_bd : ∀ t ∈ Ioo 0 1, |f t| ≤ B * (min t (1 - t)) ^ (-δ))
    {M : ℕ} (hM2 : 2 ≤ M)
    (hMemL : MemLp (fun u : ℝ ↦ f ((((M - 1 : ℕ) : ℝ) + u) / (M : ℝ))) 2
      (volume.restrict (Icc (0 : ℝ) 1))) :
    variance (fun u : ℝ ↦ f ((((M - 1 : ℕ) : ℝ) + u) / (M : ℝ)))
        (volume.restrict (Icc (0 : ℝ) 1)) ≤
      B ^ 2 * (M : ℝ) ^ (2 * δ) / (1 - 2 * δ) := by
  have hMpos : 0 < M := by omega
  have hMreal : (0 : ℝ) < M := Nat.cast_pos.2 hMpos
  have h2δ : -1 < -2 * δ := by linarith
  let klast : Fin M := ⟨M - 1, Nat.sub_lt hMpos zero_lt_one⟩
  have hdom : ∀ u ∈ Ioo (0 : ℝ) 1,
      f ((((M - 1 : ℕ) : ℝ) + u) / (M : ℝ)) ^ 2 ≤
        B ^ 2 * (M : ℝ) ^ (2 * δ) * (1 - u) ^ (-2 * δ) := by
    intro u hu
    have ht : (((M - 1 : ℕ) : ℝ) + u) / (M : ℝ) ∈ Ioo 0 1 := stratum_mem_Ioo hMpos klast hu
    have hM2r : (2 : ℝ) ≤ M := by exact_mod_cast hM2
    have hklast_eq : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by
      have hcast : ((M - 1 : ℕ) : ℝ) + 1 = (M : ℝ) := by
        exact_mod_cast Nat.sub_add_cancel hMpos
      linarith
    have h1sub_eq : 1 - (((M - 1 : ℕ) : ℝ) + u) / (M : ℝ) = (1 - u) / (M : ℝ) := by
      rw [hklast_eq]; field_simp [hMreal.ne']; ring
    have hhalf : (1 - u) / (M : ℝ) ≤ (((M - 1 : ℕ) : ℝ) + u) / (M : ℝ) := by
      have h12 : (1 - u) / (M : ℝ) ≤ 1 / 2 :=
        (div_le_div_iff₀ hMreal zero_lt_two).2 (by nlinarith [hu.1])
      linarith
    have hmin_eq : min ((((M - 1 : ℕ) : ℝ) + u) / (M : ℝ))
        (1 - (((M - 1 : ℕ) : ℝ) + u) / (M : ℝ)) = (1 - u) / (M : ℝ) := by
      rw [h1sub_eq, min_eq_right hhalf]
    have hsq : f ((((M - 1 : ℕ) : ℝ) + u) / (M : ℝ)) ^ 2 ≤
        (B * ((1 - u) / (M : ℝ)) ^ (-δ)) ^ 2 := by
      simpa only [sq_abs, hmin_eq] using pow_le_pow_left₀ (abs_nonneg _) (hf_bd _ ht) 2
    exact hsq.trans_eq
      (by rw [mul_pow, div_rpow_neg_sq (sub_pos.2 hu.2).le hMreal.le, mul_assoc])
  refine (variance_le_integral_dom (by simpa [klast] using aesm_stratum hf_cont hMpos klast)
    hMemL ((intervalIntegrable_one_sub_rpow h2δ).const_mul _) hdom).trans_eq ?_
  rw [intervalIntegral.integral_const_mul, integral_one_sub_rpow_unit_eq h2δ,
    show -2 * δ + 1 = 1 - 2 * δ by ring, div_eq_mul_inv]

private lemma variance_interior_le {f f' : ℝ → ℝ} {δ B : ℝ} (hδ0 : 0 < δ) (hB : 0 ≤ B)
    (hf_cont : ContinuousOn f (Ioo 0 1)) (hf_deriv : ∀ t ∈ Ioo 0 1, HasDerivAt f (f' t) t)
    (hf'_bd : ∀ t ∈ Ioo 0 1, |f' t| ≤ B * (min t (1 - t)) ^ (-1 - δ))
    {M : ℕ} (hM : 0 < M) (k : Fin M) (hk1 : 1 ≤ k.val) (hkM : k.val + 1 < M)
    (hMemk : MemLp (fun u : ℝ ↦ f (((k : ℝ) + u) / (M : ℝ))) 2 (volume.restrict (Icc (0 : ℝ) 1))) :
    variance (fun u : ℝ ↦ f (((k : ℝ) + u) / (M : ℝ))) (volume.restrict (Icc (0 : ℝ) 1)) ≤
      B ^ 2 * (M : ℝ) ^ (2 * δ) *
        (((k.val : ℝ) ^ 2)⁻¹ + (((M - 1 - k.val : ℕ) : ℝ) ^ 2)⁻¹) := by
  have hMreal : (0 : ℝ) < M := Nat.cast_pos.2 hM
  have hprob : IsProbabilityMeasure ((volume : Measure ℝ).restrict (Icc (0 : ℝ) 1)) := ⟨by simp⟩
  let Xk : ℝ → ℝ := fun u ↦ f (((k : ℝ) + u) / (M : ℝ))
  have hXk_meas := aesm_stratum hf_cont hM k
  set a : ℝ := (k.val : ℝ) / (M : ℝ)
  set b : ℝ := ((k.val : ℝ) + 1) / (M : ℝ)
  have ha0 : 0 < a := div_pos (Nat.cast_pos.2 hk1) hMreal
  have hb1 : b < 1 := (div_lt_one hMreal).2 (by exact_mod_cast hkM)
  set d : ℝ := min (k.val : ℝ) ((M - 1 - k.val : ℕ) : ℝ)
  have hd1 : 1 ≤ d := le_min (by exact_mod_cast hk1) (by
    have hge : 1 ≤ M - 1 - k.val := by omega
    exact_mod_cast hge)
  have hdpos : 0 < d := by linarith
  have hderiv_bd : ∀ ξ ∈ Ioo a b, |f' ξ| ≤ B * (M : ℝ) ^ (1 + δ) * d ^ (-1 - δ) := by
    intro ξ hξ
    have hξ01 : ξ ∈ Ioo (0 : ℝ) 1 := ⟨ha0.trans hξ.1, hξ.2.trans hb1⟩
    have hξ_ge : d / (M : ℝ) ≤ ξ :=
      (div_le_div_of_nonneg_right (min_le_left _ _) hMreal.le).trans hξ.1.le
    have h1ξ_ge : d / (M : ℝ) ≤ 1 - ξ := by
      have hsub : 1 - b ≤ 1 - ξ := sub_le_sub_left hξ.2.le 1
      have hb_eq : 1 - b = ((M - 1 - k.val : ℕ) : ℝ) / (M : ℝ) := by
        have hcast : ((M - 1 - k.val : ℕ) : ℝ) = (M : ℝ) - ((k.val : ℝ) + 1) := by
          have : (M - 1 - k.val : ℕ) + (k.val + 1) = M := by omega
          have h' : ((M - 1 - k.val : ℕ) : ℝ) + ((k.val : ℝ) + 1) = (M : ℝ) := by
              exact_mod_cast this
          linarith
        rw [hcast]; dsimp [b]; field_simp [hMreal.ne']
      exact (div_le_div_of_nonneg_right (min_le_right _ _) hMreal.le).trans (hb_eq ▸ hsub)
    have hpow_le := Real.rpow_le_rpow_of_nonpos (div_pos hdpos hMreal) (le_min hξ_ge h1ξ_ge)
      (by linarith : -1 - δ ≤ 0)
    refine (hf'_bd ξ hξ01).trans ((mul_le_mul_of_nonneg_left hpow_le hB).trans_eq ?_)
    rw [Real.div_rpow hdpos.le hMreal.le, show -1 - δ = -(1 + δ) by ring,
      Real.rpow_neg hMreal.le, div_inv_eq_mul, Real.rpow_neg hdpos.le]
    ring
  have hosc : ∀ u ∈ Icc (0 : ℝ) 1, |Xk u - f a| ≤ B * (M : ℝ) ^ δ * d ^ (-1 - δ) := by
    intro u hu
    have htu_ge : a ≤ ((k : ℝ) + u) / (M : ℝ) :=
      div_le_div_of_nonneg_right (by linarith [hu.1]) hMreal.le
    have htu_le : ((k : ℝ) + u) / (M : ℝ) ≤ b :=
      div_le_div_of_nonneg_right (by linarith [hu.2]) hMreal.le
    rcases eq_or_lt_of_le htu_ge with htu_eq | htu_lt
    · dsimp [Xk]; rw [← htu_eq, sub_self, abs_zero]; positivity
    · have hsub_cont : ContinuousOn f (Icc a (((k : ℝ) + u) / (M : ℝ))) :=
        hf_cont.mono fun ξ hξ ↦ ⟨ha0.trans_le hξ.1, (hξ.2.trans htu_le).trans_lt hb1⟩
      have hsub_deriv : ∀ ξ ∈ Ioo a (((k : ℝ) + u) / (M : ℝ)), HasDerivAt f (f' ξ) ξ :=
        fun ξ hξ ↦ hf_deriv ξ ⟨ha0.trans hξ.1, (hξ.2.trans_le htu_le).trans hb1⟩
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope f f' htu_lt hsub_cont hsub_deriv
      have hdiff : Xk u - f a = f' ξ * (((k : ℝ) + u) / (M : ℝ) - a) := by
        dsimp [Xk]; rw [hslope, div_mul_cancel₀ _ (sub_ne_zero.2 htu_lt.ne')]
      have hlen_le : ((k : ℝ) + u) / (M : ℝ) - a ≤ (M : ℝ)⁻¹ := by
        rw [show ((k : ℝ) + u) / (M : ℝ) - a = u / (M : ℝ) by dsimp [a]; ring, div_eq_mul_inv]
        exact mul_le_of_le_one_left (inv_nonneg.2 hMreal.le) hu.2
      rw [hdiff, abs_mul, abs_of_pos (sub_pos.2 htu_lt)]
      calc
        |f' ξ| * (((k : ℝ) + u) / (M : ℝ) - a)
            ≤ (B * (M : ℝ) ^ (1 + δ) * d ^ (-1 - δ)) * (M : ℝ)⁻¹ :=
              mul_le_mul (hderiv_bd ξ ⟨hξ.1, hξ.2.trans_le htu_le⟩) hlen_le
                (sub_pos.2 htu_lt).le (by positivity)
        _ = B * (M : ℝ) ^ δ * d ^ (-1 - δ) := by
              rw [Real.rpow_add hMreal, Real.rpow_one]; field_simp [hMreal.ne']
  have hsub_var := (variance_sub_const hXk_meas (f a)).symm
  rw [hsub_var]
  have hsub_meas : AEStronglyMeasurable (fun u ↦ Xk u - f a) (volume.restrict (Icc (0 : ℝ) 1)) :=
    hXk_meas.sub aestronglyMeasurable_const
  have h1 := variance_le_expectation_sq hsub_meas
  have hint_sub : Integrable (fun u ↦ (Xk u - f a) ^ 2) (volume.restrict (Icc (0 : ℝ) 1)) :=
    (hMemk.sub (memLp_const (f a))).integrable_sq
  have hmono : (∫ u in Icc (0 : ℝ) 1, ((fun u ↦ Xk u - f a) ^ 2) u) ≤
      ∫ _ in Icc (0 : ℝ) 1, (B * (M : ℝ) ^ δ * d ^ (-1 - δ)) ^ 2 :=
    setIntegral_mono_on hint_sub (integrableOn_const (by simp)) measurableSet_Icc fun u hu ↦ by
      simpa only [Pi.pow_apply, sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hosc u hu) 2
  have hconst : (∫ _ in Icc (0 : ℝ) 1, (B * (M : ℝ) ^ δ * d ^ (-1 - δ)) ^ 2) =
      B ^ 2 * (M : ℝ) ^ (2 * δ) * d ^ (-2 - 2 * δ) := by
    rw [setIntegral_const, Measure.real, Real.volume_Icc, sub_zero, ENNReal.ofReal_one,
      ENNReal.toReal_one, one_smul, mul_pow, mul_pow]
    congr 1
    · congr 1; rw [← Real.rpow_natCast, ← Real.rpow_mul hMreal.le]; congr 1; ring
    · rw [← Real.rpow_natCast, ← Real.rpow_mul hdpos.le]; congr 1; ring
  have hd_pow : d ^ (-2 - 2 * δ) ≤ ((k.val : ℝ) ^ 2)⁻¹ + (((M - 1 - k.val : ℕ) : ℝ) ^ 2)⁻¹ := by
    have hle2 := Real.rpow_le_rpow_of_exponent_le hd1 (by linarith : -2 - 2 * δ ≤ -2)
    have hd_sq_inv : d ^ (-2 : ℝ) = (d ^ 2)⁻¹ := by
      rw [Real.rpow_neg hdpos.le, show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
    have hmin_inv : (d ^ 2)⁻¹ ≤ ((k.val : ℝ) ^ 2)⁻¹ + (((M - 1 - k.val : ℕ) : ℝ) ^ 2)⁻¹ := by
      rcases le_total (k.val : ℝ) ((M - 1 - k.val : ℕ) : ℝ) with h | h
      · rw [show d = (k.val : ℝ) from min_eq_left h]; exact le_add_of_nonneg_right (by positivity)
      · rw [show d = ((M - 1 - k.val : ℕ) : ℝ) from min_eq_right h]
        exact le_add_of_nonneg_left (by positivity)
    exact hle2.trans (hd_sq_inv ▸ hmin_inv)
  exact h1.trans ((hmono.trans_eq hconst).trans (mul_le_mul_of_nonneg_left hd_pow (by positivity)))

private lemma sum_interior_inv_sq_le {M : ℕ} (intSet : Finset (Fin M))
    (hsub : ∀ k ∈ intSet, 1 ≤ k.val ∧ k.val + 1 < M) :
    ∑ k ∈ intSet, ((k.val : ℝ) ^ 2)⁻¹ ≤ 2 ∧
      ∑ k ∈ intSet, (((M - 1 - k.val : ℕ) : ℝ) ^ 2)⁻¹ ≤ 2 := by
  refine ⟨?_, ?_⟩
  · have himg : ∑ j ∈ intSet.image Fin.val, ((j : ℝ) ^ 2)⁻¹ = ∑ k ∈ intSet, ((k.val : ℝ) ^ 2)⁻¹ :=
      Finset.sum_image fun a _ b _ hab ↦ Fin.ext hab
    have hsub1 : intSet.image Fin.val ⊆ Finset.Ico 1 (M + 1) := fun j hj ↦ by
      rcases Finset.mem_image.1 hj with ⟨k, hk, rfl⟩
      exact Finset.mem_Ico.2 ⟨(hsub k hk).1, by omega⟩
    rw [← himg]
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub1 fun _ _ _ ↦ by positivity).trans
      (sum_inv_sq_le_two M)
  · have himg : ∑ j ∈ intSet.image (fun k : Fin M ↦ M - 1 - k.val), ((j : ℝ) ^ 2)⁻¹ =
        ∑ k ∈ intSet, (((M - 1 - k.val : ℕ) : ℝ) ^ 2)⁻¹ :=
      Finset.sum_image fun a ha b hb hab ↦ by
        have ha' := hsub a ha; have hb' := hsub b hb; exact Fin.ext (by omega)
    have hsub2 : intSet.image (fun k : Fin M ↦ M - 1 - k.val) ⊆ Finset.Ico 1 (M + 1) :=
        fun j hj ↦ by
      rcases Finset.mem_image.1 hj with ⟨k, hk, rfl⟩
      have hk' := hsub k hk; exact Finset.mem_Ico.2 ⟨by omega, by omega⟩
    rw [← himg]
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub2 fun _ _ _ ↦ by positivity).trans
      (sum_inv_sq_le_two M)

private lemma variance_stratified_zero_le {f : ℝ → ℝ} {δ B : ℝ} (hδ1 : δ < 1 / 2)
    (hf_cont : ContinuousOn f (Ioo 0 1)) (hf_bd : ∀ t ∈ Ioo 0 1, |f t| ≤ B * (min t (1 - t)) ^ (-δ))
    (hmaj_int : IntervalIntegrable (fun u : ℝ ↦ u ^ (-2 * δ) + (1 - u) ^ (-2 * δ)) volume 0 1)
    (hMem : MemLp (fun u : ℝ ↦ f ((0 + u) / (2 ^ 0 : ℝ))) 2 (volume.restrict (Icc (0 : ℝ) 1))) :
    variance (fun u : ℝ ↦ f ((0 + u) / (2 ^ 0 : ℝ))) (volume.restrict (Icc (0 : ℝ) 1)) ≤
      (2 / (1 - 2 * δ)) * B ^ 2 := by
  have h2δ : -1 < -2 * δ := by linarith
  have hdom0 : ∀ u ∈ Ioo (0 : ℝ) 1,
      f ((0 + u) / (2 ^ 0 : ℝ)) ^ 2 ≤ B ^ 2 * (u ^ (-2 * δ) + (1 - u) ^ (-2 * δ)) := fun u hu ↦ by
    have hmin_pos : 0 < min u (1 - u) := lt_min hu.1 (sub_pos.2 hu.2)
    have hsq : f u ^ 2 ≤ (B * (min u (1 - u)) ^ (-δ)) ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hf_bd u hu) 2
    have hrp : (min u (1 - u)) ^ (-2 * δ) ≤ u ^ (-2 * δ) + (1 - u) ^ (-2 * δ) := by
      rcases le_total u (1 - u) with h | h
      · rw [min_eq_left h]; exact le_add_of_nonneg_right (Real.rpow_nonneg (sub_pos.2 hu.2).le _)
      · rw [min_eq_right h]; exact le_add_of_nonneg_left (Real.rpow_nonneg hu.1.le _)
    rw [zero_add, pow_zero, div_one]
    refine hsq.trans ?_
    rw [mul_pow]
    calc
      B ^ 2 * ((min u (1 - u)) ^ (-δ)) ^ 2
          = B ^ 2 * (min u (1 - u)) ^ (-2 * δ) := by
            congr 1; rw [← Real.rpow_natCast, ← Real.rpow_mul hmin_pos.le]; congr 1; ring
      _ ≤ B ^ 2 * (u ^ (-2 * δ) + (1 - u) ^ (-2 * δ)) := mul_le_mul_of_nonneg_left hrp (sq_nonneg B)
  refine (variance_le_integral_dom (by simpa using aesm_stratum hf_cont one_pos ⟨0, one_pos⟩)
    hMem (hmaj_int.const_mul _) hdom0).trans_eq ?_
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (intervalIntegral.intervalIntegrable_rpow' h2δ)
      (intervalIntegrable_one_sub_rpow h2δ),
    integral_rpow_unit_eq h2δ, integral_one_sub_rpow_unit_eq h2δ,
    show -2 * δ + 1 = 1 - 2 * δ by ring]
  ring

/-- **1-D Stratified `(0, m, 1)`-net Owen Boundary Growth Variance Theorem**:
if `f` is continuous on `(0, 1)`, differentiable on `(0, 1)` with derivative `f'`, and satisfies
Owen's boundary-growth bounds `|f t| ≤ B * (min t (1 - t)) ^ (-δ)` and
`|f' t| ≤ B * (min t (1 - t)) ^ (-1 - δ)` for `0 < δ < 1 / 2` and `0 ≤ B`, then the `2 ^ m`-stratum
stratified estimator variance satisfies
`stratifiedMeanVariance m f ≤ owenStratifiedConst δ * B ^ 2 * ((2 ^ m : ℝ)) ^ (-2 + 2 * δ)`. -/
theorem stratifiedMeanVariance_le_of_boundary_growth {f f' : ℝ → ℝ} {δ B : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) (hB : 0 ≤ B) (hf_cont : ContinuousOn f (Ioo 0 1))
    (hf_deriv : ∀ t ∈ Ioo 0 1, HasDerivAt f (f' t) t)
    (hf_bd : ∀ t ∈ Ioo 0 1, |f t| ≤ B * (min t (1 - t)) ^ (-δ))
    (hf'_bd : ∀ t ∈ Ioo 0 1, |f' t| ≤ B * (min t (1 - t)) ^ (-1 - δ)) (m : ℕ) :
    stratifiedMeanVariance m f ≤ owenStratifiedConst δ * B ^ 2 * ((2 ^ m : ℝ)) ^ (-2 + 2 * δ) := by
  have hMpos : 0 < 2 ^ m := pow_pos (by decide) m
  have hMcast : (((2 ^ m : ℕ) : ℝ)) = (2 ^ m : ℝ) := by push_cast; rfl
  have hMreal : (0 : ℝ) < (2 ^ m : ℝ) := by positivity
  have h2δ : -1 < -2 * δ := by linarith
  have hmaj_int : IntervalIntegrable (fun u : ℝ ↦ u ^ (-2 * δ) + (1 - u) ^ (-2 * δ)) volume 0 1 :=
    (intervalIntegral.intervalIntegrable_rpow' h2δ).add (intervalIntegrable_one_sub_rpow h2δ)
  let X : Fin (2 ^ m) → ℝ → ℝ := fun k u ↦ f (((k : ℝ) + u) / (2 ^ m : ℝ))
  have hX_memLp : ∀ k : Fin (2 ^ m), MemLp (X k) 2 (volume.restrict (Icc (0 : ℝ) 1)) := fun k ↦ by
    simpa [X, hMcast] using memLp_stratum hδ0 hf_cont hf_bd hmaj_int hMpos k
  rw [stratifiedMeanVariance_eq_inv_sq_mul_sum_variance hX_memLp]
  have hM_inv_sq : (((2 ^ m : ℝ)⁻¹) ^ 2) * (2 ^ m : ℝ) ^ (2 * δ) = (2 ^ m : ℝ) ^ (-2 + 2 * δ) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_natCast, ← Real.rpow_mul hMreal.le, ← Real.rpow_add hMreal]
    congr 1; ring
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hsum1 : ∑ k : Fin (2 ^ 0), variance (X k) (volume.restrict (Icc (0 : ℝ) 1)) =
        variance (X ⟨0, hMpos⟩) (volume.restrict (Icc (0 : ℝ) 1)) := by
      have h' : Finset.univ = ({⟨0, hMpos⟩} : Finset (Fin (2 ^ 0))) := by
        ext k; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; ext; omega
      rw [h', Finset.sum_singleton]
    have hvar_le := variance_stratified_zero_le hδ1 hf_cont hf_bd hmaj_int
      (by simpa [X] using hX_memLp ⟨0, hMpos⟩)
    rw [hsum1, owenStratifiedConst_def]
    simp only [pow_zero, inv_one, one_pow, one_mul, Real.one_rpow, mul_one]
    have hBsq : 0 ≤ 4 * B ^ 2 := by positivity
    simpa [X] using hvar_le.trans (by linarith)
  · have hM2 : 2 ≤ 2 ^ m := Nat.le_self_pow hm.ne' 2
    let k0 : Fin (2 ^ m) := ⟨0, hMpos⟩
    let klast : Fin (2 ^ m) := ⟨2 ^ m - 1, Nat.sub_lt hMpos zero_lt_one⟩
    have hk_ne : k0 ≠ klast := by
      intro h; have := congrArg Fin.val h; dsimp [k0, klast] at this; omega
    have hbd_zero : variance (X k0) (volume.restrict (Icc (0 : ℝ) 1)) ≤
        B ^ 2 * (2 ^ m : ℝ) ^ (2 * δ) / (1 - 2 * δ) := by
      simpa [X, k0, hMcast] using variance_boundary_zero_le hδ1 hf_cont hf_bd hM2
        (by simpa [X, k0, hMcast] using hX_memLp k0)
    have hbd_last : variance (X klast) (volume.restrict (Icc (0 : ℝ) 1)) ≤
        B ^ 2 * (2 ^ m : ℝ) ^ (2 * δ) / (1 - 2 * δ) := by
      simpa [X, klast, hMcast] using variance_boundary_last_le hδ1 hf_cont hf_bd hM2
        (by simpa [X, klast, hMcast] using hX_memLp klast)
    let intSet : Finset (Fin (2 ^ m)) :=
      Finset.univ.filter fun k : Fin (2 ^ m) ↦ 1 ≤ k.val ∧ k.val + 1 < 2 ^ m
    have hint_sub : ∀ k ∈ intSet, 1 ≤ k.val ∧ k.val + 1 < 2 ^ m :=
        fun k hk ↦ (Finset.mem_filter.1 hk).2
    have hbd_int : ∀ k ∈ intSet, variance (X k) (volume.restrict (Icc (0 : ℝ) 1)) ≤
        B ^ 2 * (2 ^ m : ℝ) ^ (2 * δ) *
          (((k.val : ℝ) ^ 2)⁻¹ + (((2 ^ m - 1 - k.val : ℕ) : ℝ) ^ 2)⁻¹) := fun k hk ↦ by
      have hk' := hint_sub k hk
      simpa [X, hMcast] using variance_interior_le hδ0 hB hf_cont hf_deriv hf'_bd hMpos k
        hk'.1 hk'.2 (by simpa [X, hMcast] using hX_memLp k)
    have hsplit_sum :
        ∑ k : Fin (2 ^ m), variance (X k) (volume.restrict (Icc (0 : ℝ) 1)) =
          variance (X k0) (volume.restrict (Icc (0 : ℝ) 1)) +
            variance (X klast) (volume.restrict (Icc (0 : ℝ) 1)) +
            ∑ k ∈ intSet, variance (X k) (volume.restrict (Icc (0 : ℝ) 1)) := by
      have hk0_not : k0 ∉ intSet := by simp [intSet, k0]
      have hklast_not : klast ∉ intSet := by simp [intSet, klast]; omega
      have huniv : (Finset.univ : Finset (Fin (2 ^ m))) = insert k0 (insert klast intSet) := by
        ext k
        simp only [Finset.mem_univ, Finset.mem_insert, intSet, Finset.mem_filter, true_and,
          true_iff]
        by_cases h0 : k = k0
        · exact Or.inl h0
        · by_cases hl : k = klast
          · exact Or.inr (Or.inl hl)
          · right; right
            have hv0 : k.val ≠ 0 := fun hv ↦ h0 (Fin.ext hv)
            have hvl : k.val ≠ 2 ^ m - 1 := fun hv ↦ hl (Fin.ext hv)
            have hlt := k.isLt; omega
      rw [huniv, Finset.sum_insert (by simp [hk_ne, hk0_not]), Finset.sum_insert hklast_not]
      ring
    obtain ⟨hsum_left, hsum_right⟩ := sum_interior_inv_sq_le intSet hint_sub
    have hint_sum_le :
        ∑ k ∈ intSet, variance (X k) (volume.restrict (Icc (0 : ℝ) 1)) ≤
          4 * B ^ 2 * (2 ^ m : ℝ) ^ (2 * δ) :=
      calc
        ∑ k ∈ intSet, variance (X k) (volume.restrict (Icc (0 : ℝ) 1))
            ≤ ∑ k ∈ intSet, B ^ 2 * (2 ^ m : ℝ) ^ (2 * δ) *
                (((k.val : ℝ) ^ 2)⁻¹ + (((2 ^ m - 1 - k.val : ℕ) : ℝ) ^ 2)⁻¹) :=
              Finset.sum_le_sum hbd_int
        _ = B ^ 2 * (2 ^ m : ℝ) ^ (2 * δ) *
              (∑ k ∈ intSet, ((k.val : ℝ) ^ 2)⁻¹ +
                ∑ k ∈ intSet, (((2 ^ m - 1 - k.val : ℕ) : ℝ) ^ 2)⁻¹) := by
              rw [← Finset.mul_sum, Finset.sum_add_distrib]
        _ ≤ B ^ 2 * (2 ^ m : ℝ) ^ (2 * δ) * (2 + 2) :=
              mul_le_mul_of_nonneg_left (add_le_add hsum_left hsum_right) (by positivity)
        _ = 4 * B ^ 2 * (2 ^ m : ℝ) ^ (2 * δ) := by ring
    have htotal : ∑ k : Fin (2 ^ m), variance (X k) (volume.restrict (Icc (0 : ℝ) 1)) ≤
        owenStratifiedConst δ * B ^ 2 * (2 ^ m : ℝ) ^ (2 * δ) := by
      have hsum_bd :
          B ^ 2 * (2 ^ m : ℝ) ^ (2 * δ) / (1 - 2 * δ) +
            B ^ 2 * (2 ^ m : ℝ) ^ (2 * δ) / (1 - 2 * δ) + 4 * B ^ 2 * (2 ^ m : ℝ) ^ (2 * δ) =
            (2 / (1 - 2 * δ) + 4) * B ^ 2 * (2 ^ m : ℝ) ^ (2 * δ) := by ring
      rw [hsplit_sum, owenStratifiedConst_def]
      linarith
    calc
      ((2 ^ m : ℝ)⁻¹) ^ 2 * ∑ k : Fin (2 ^ m), variance (X k) (volume.restrict (Icc (0 : ℝ) 1))
          ≤ ((2 ^ m : ℝ)⁻¹) ^ 2 * (owenStratifiedConst δ * B ^ 2 * (2 ^ m : ℝ) ^ (2 * δ)) :=
            mul_le_mul_of_nonneg_left htotal (sq_nonneg _)
      _ = owenStratifiedConst δ * B ^ 2 * (((2 ^ m : ℝ)⁻¹) ^ 2 * (2 ^ m : ℝ) ^ (2 * δ)) := by ring
      _ = owenStratifiedConst δ * B ^ 2 * (2 ^ m : ℝ) ^ (-2 + 2 * δ) := by rw [hM_inv_sq]

/-! ### Concrete non-vacuity witnesses -/

/-- Non-vacuity witness for `QMC.integral_qmcEstimate_unitCubeShift_eq` on `t ↦ t 0`. -/
theorem witness_integral_qmcEstimate_unitCubeShift_coord :
    ∫ Δ in unitCube 1,
        qmcEstimate 2 (fun i ↦ unitCubeShift (fun _ ↦ (i : ℝ) / 2) Δ) (fun t ↦ t 0) =
      1 / 2 := by
  have hf_int : IntegrableOn (fun t : Fin 1 → ℝ ↦ t 0) (unitCube 1) volume :=
    (continuous_apply 0).continuousOn.integrableOn_compact (isCompact_unitCube 1)
  have h1 := integral_qmcEstimate_unitCubeShift_eq (s := 1) (N := 2) (by decide)
    (fun i _ ↦ (i : ℝ) / 2) hf_int
  have h2 : ∫ t in unitCube 1, (t 0 : ℝ) = 1 / 2 := by
    rw [setIntegral_unitCube_succ hf_int]; simp_rw [setIntegral_unitCube_zero]; simp [Fin.cons]
  exact h1.trans h2

/-- Non-vacuity witness for `QMC.gaussianProposalRatio` and importance sampling. -/
theorem witness_gaussianProposalRatio_and_is :
    gaussianProposalRatio (fun _ : Fin 1 ↦ 2) (fun _ : Fin 1 ↦ 1) = 2 * Real.exp (-3 / 8) ∧
      ∫ y, (1 : ℝ) * gaussianProposalRatio (fun _ : Fin 1 ↦ 2) y
          ∂gaussianProposalPi (fun _ : Fin 1 ↦ 2) = 1 ∧
      ∫ t in unitCube 1,
          (1 : ℝ) * gaussianProposalRatio (fun _ : Fin 1 ↦ 2)
            (gaussianQuantileVec (fun _ : Fin 1 ↦ 2) t) = 1 := by
  have hα : ∀ _ : Fin 1, (0 : ℝ) < 2 := fun _ ↦ by norm_num
  have hα_ne : ∀ _ : Fin 1, (2 : ℝ) ≠ 0 := fun _ ↦ by norm_num
  have hratio :
      gaussianProposalRatio (fun _ : Fin 1 ↦ 2) (fun _ : Fin 1 ↦ 1) = 2 * Real.exp (-3 / 8) := by
    rw [gaussianProposalRatio_eq hα, Fintype.prod_unique]
    have hpow : (2 : ℝ) ^ (-2 : ℝ) = 1 / 4 := by
      rw [Real.rpow_neg (by norm_num), show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
      norm_num
    rw [one_pow, hpow]; congr 2; ring
  have his1 : ∫ y, (1 : ℝ) * gaussianProposalRatio (fun _ : Fin 1 ↦ 2) y
      ∂gaussianProposalPi (fun _ : Fin 1 ↦ 2) = 1 := by
    rw [integral_mul_gaussianProposalRatio_eq hα_ne (fun _ ↦ 1)]; simp
  have his2 : ∫ t in unitCube 1, (1 : ℝ) * gaussianProposalRatio (fun _ : Fin 1 ↦ 2)
      (gaussianQuantileVec (fun _ : Fin 1 ↦ 2) t) = 1 := by
    rw [integral_unitCube_mul_gaussianProposalRatio_eq hα_ne (fun _ ↦ 1)]; simp
  exact ⟨hratio, his1, his2⟩

/-- Non-vacuity witness for `QMC.stratifiedMeanVariance_le_of_boundary_growth` on
`f(t) = t ^ (-1 / 4 : ℝ)` with `δ = 1 / 4`, `B = 1`. -/
theorem witness_stratifiedMeanVariance_rpow (m : ℕ) :
    stratifiedMeanVariance m (fun t : ℝ ↦ t ^ (-1 / 4 : ℝ)) ≤
      owenStratifiedConst (1 / 4) * ((2 ^ m : ℝ)) ^ (-3 / 2 : ℝ) := by
  have hf_cont : ContinuousOn (fun t : ℝ ↦ t ^ (-1 / 4 : ℝ)) (Ioo 0 1) :=
    continuousOn_id.rpow_const fun t ht ↦ Or.inl ht.1.ne'
  have hf_deriv : ∀ t ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ ↦ x ^ (-1 / 4 : ℝ)) ((-1 / 4 : ℝ) * t ^ (-5 / 4 : ℝ)) t := fun t ht ↦ by
    convert (hasDerivAt_id' t).rpow_const (Or.inl ht.1.ne') using 1; ring_nf
  have hf_bd : ∀ t ∈ Ioo (0 : ℝ) 1,
      |t ^ (-1 / 4 : ℝ)| ≤ 1 * (min t (1 - t)) ^ (-(1 / 4 : ℝ)) := fun t ht ↦ by
    rw [one_mul, abs_of_pos (Real.rpow_pos_of_pos ht.1 _),
      show (-1 / 4 : ℝ) = -(1 / 4 : ℝ) by norm_num]
    exact Real.rpow_le_rpow_of_nonpos (lt_min ht.1 (sub_pos.2 ht.2)) (min_le_left _ _) (by norm_num)
  have hf'_bd : ∀ t ∈ Ioo (0 : ℝ) 1,
      |(-1 / 4 : ℝ) * t ^ (-5 / 4 : ℝ)| ≤ 1 * (min t (1 - t)) ^ (-1 - (1 / 4 : ℝ)) := fun t ht ↦ by
    rw [one_mul, abs_mul, abs_of_neg (by norm_num : (-1 / 4 : ℝ) < 0),
      abs_of_pos (Real.rpow_pos_of_pos ht.1 _)]
    calc -(-1 / 4 : ℝ) * t ^ (-5 / 4 : ℝ)
        ≤ 1 * t ^ (-5 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_right (by norm_num) (Real.rpow_nonneg ht.1.le _)
      _ = t ^ (-5 / 4 : ℝ) := one_mul _
      _ ≤ (min t (1 - t)) ^ (-1 - (1 / 4 : ℝ)) := by
            rw [show (-1 - (1 / 4 : ℝ)) = (-5 / 4 : ℝ) by norm_num]
            exact Real.rpow_le_rpow_of_nonpos (lt_min ht.1 (sub_pos.2 ht.2)) (min_le_left _ _)
              (by norm_num)
  have h := stratifiedMeanVariance_le_of_boundary_growth (δ := 1 / 4) (B := 1)
    (by norm_num) (by norm_num) zero_le_one hf_cont hf_deriv hf_bd hf'_bd m
  rw [one_pow, mul_one, show (-2 + 2 * (1 / 4 : ℝ)) = (-3 / 2 : ℝ) by norm_num] at h
  exact h

/-- Sharpness witness: unbiasedness fails at `N = 0` for `t ↦ t 0`. -/
theorem witness_not_integral_qmcEstimate_zero :
    ∫ Δ in unitCube 1,
        qmcEstimate 0 (fun i ↦ unitCubeShift (fun _ ↦ (i : ℝ) / 2) Δ) (fun t ↦ t 0) ≠
      ∫ t in unitCube 1, (t 0 : ℝ) := by
  have hf_int : IntegrableOn (fun t : Fin 1 → ℝ ↦ t 0) (unitCube 1) volume :=
    ((continuous_apply 0).continuousOn).integrableOn_compact (isCompact_unitCube 1)
  have h0 :
      ∫ Δ in unitCube 1,
          qmcEstimate 0 (fun i ↦ unitCubeShift (fun _ ↦ (i : ℝ) / 2) Δ) (fun t ↦ t 0) = 0 := by
    simp [qmcEstimate_apply]
  have h1 : ∫ t in unitCube 1, (t 0 : ℝ) = 1 / 2 := by
    rw [setIntegral_unitCube_succ hf_int]; simp_rw [setIntegral_unitCube_zero]; simp [Fin.cons]
  rw [h0, h1]; norm_num

/-- Sharpness witness: the IS expectation identity fails when `α = 0`. -/
theorem witness_not_integral_mul_gaussianProposalRatio_zero :
    ∫ y, (1 : ℝ) * gaussianProposalRatio (fun _ : Fin 1 ↦ 0) y
        ∂gaussianProposalPi (fun _ : Fin 1 ↦ 0) ≠
      ∫ _, (1 : ℝ) ∂stdGaussianPi 1 := by
  have h0 : gaussianProposalRatio (fun _ : Fin 1 ↦ 0) = 0 := by
    ext _; simp [gaussianProposalRatio_def, gaussianPDFReal_zero_var]
  rw [h0]; simp

end QMC
