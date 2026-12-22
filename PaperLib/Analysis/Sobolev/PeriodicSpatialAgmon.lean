module

public import PaperLib.Analysis.Sobolev.PeriodicEuclideanBox
public import PaperLib.Analysis.Sobolev.PeriodicIteratedDerivative
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Analysis.Sobolev.KatoPonce
import PaperLib.Analysis.Sobolev.PeriodicLogConvexity
import PaperLib.Analysis.Sobolev.PeriodicSpatialMorrey
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Higher-Order Three-Dimensional Periodic Agmon and Subcritical Sobolev Interpolations

This module establishes shifted discrete-Laplacian log-convexity of periodic Sobolev energies above
`H₁`, higher-order three-dimensional periodic Agmon `L^∞` inequalities on `unitPeriodicBox 3` for
both zero-mean and arbitrary-mean fields, and subcritical higher-order `L^{2m}` Sobolev derivative
interpolations on `unitPeriodicBox 3`.

## Main declarations

* `PeriodicBox.unitSobolevEnergy_pow_le_of_one_le`.
* `PeriodicBox.exists_unitSupNorm_sq_three_le_agmon_of_zeroMean`,
  `PeriodicBox.exists_unitSupNorm_sq_three_le_agmon`.
* `PeriodicBox.exists_unitLpNorm_iteratedGrad_three_le`.

## References

* John D. Gibbon, Kolluru Venkata Kiran, Nadia Bihari Padhan, Rahul Pandit, *An analytical and
  computational study of the incompressible Toner-Tu Equations*, arXiv:2206.00414 (2022) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace PeriodicBox

open Filter InnerProductSpace MeasureTheory Metric Module Set Topology
open scoped ContDiff ENNReal InnerProductSpace NNReal Pointwise Real

/-! ### 1. Compact-Set Hölder and Norm Summation Helpers -/

section Helpers

private lemma setIntegral_rpow_mul_rpow_le_of_isCompact {α : Type*} [TopologicalSpace α]
    [T2Space α] [MeasurableSpace α] [OpensMeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasureOnCompacts μ] {K : Set α} (hK : IsCompact K)
    {f g : α → ℝ} (hf_c : ContinuousOn f K) (hg_c : ContinuousOn g K)
    (hf_nn : ∀ x ∈ K, 0 ≤ f x) (hg_nn : ∀ x ∈ K, 0 ≤ g x)
    {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q = 1) :
    ∫ x in K, f x ^ p * g x ^ q ∂μ ≤
      (∫ x in K, f x ∂μ) ^ p * (∫ x in K, g x ∂μ) ^ q := by
  have hKm : MeasurableSet K := hK.isClosed.measurableSet
  have hf_int : IntegrableOn f K μ := hf_c.integrableOn_compact hK
  have hg_int : IntegrableOn g K μ := hg_c.integrableOn_compact hK
  have hfg_int : IntegrableOn (fun x ↦ f x ^ p * g x ^ q) K μ :=
    ((hf_c.rpow_const fun _ _ ↦ Or.inr hp).mul
      (hg_c.rpow_const fun _ _ ↦ Or.inr hq)).integrableOn_compact hK
  have hI_f_nn : 0 ≤ ∫ x in K, f x ∂μ := setIntegral_nonneg hKm hf_nn
  have hI_g_nn : 0 ≤ ∫ x in K, g x ∂μ := setIntegral_nonneg hKm hg_nn
  have hlhs : ENNReal.ofReal (∫ x in K, f x ^ p * g x ^ q ∂μ) =
      ∫⁻ x in K, ENNReal.ofReal (f x) ^ p * ENNReal.ofReal (g x) ^ q ∂μ := by
    rw [ofReal_integral_eq_lintegral_ofReal hfg_int (ae_restrict_of_forall_mem hKm fun x hx ↦
      mul_nonneg (Real.rpow_nonneg (hf_nn x hx) p) (Real.rpow_nonneg (hg_nn x hx) q))]
    exact setLIntegral_congr_fun hKm fun x hx ↦ by
      rw [ENNReal.ofReal_mul (Real.rpow_nonneg (hf_nn x hx) p),
        ENNReal.ofReal_rpow_of_nonneg (hf_nn x hx) hp,
        ENNReal.ofReal_rpow_of_nonneg (hg_nn x hx) hq]
  have hrhs : (∫⁻ x in K, ENNReal.ofReal (f x) ∂μ) ^ p *
        (∫⁻ x in K, ENNReal.ofReal (g x) ∂μ) ^ q =
      ENNReal.ofReal ((∫ x in K, f x ∂μ) ^ p * (∫ x in K, g x ∂μ) ^ q) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hf_int (ae_restrict_of_forall_mem hKm hf_nn),
      ← ofReal_integral_eq_lintegral_ofReal hg_int (ae_restrict_of_forall_mem hKm hg_nn),
      ENNReal.ofReal_mul (Real.rpow_nonneg hI_f_nn p),
      ENNReal.ofReal_rpow_of_nonneg hI_f_nn hp, ENNReal.ofReal_rpow_of_nonneg hI_g_nn hq]
  have hle := ENNReal.lintegral_mul_norm_pow_le (μ := μ.restrict K)
    hf_int.aestronglyMeasurable.aemeasurable.ennreal_ofReal
    hg_int.aestronglyMeasurable.aemeasurable.ennreal_ofReal hp hq hpq
  rw [← hlhs, hrhs] at hle
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle

private lemma sq_norm_setIntegral_le_mul_volume {α : Type*} [TopologicalSpace α] [T2Space α]
    [MeasurableSpace α] [OpensMeasurableSpace α] (μ : Measure α) [IsFiniteMeasureOnCompacts μ]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set α} (hK : IsCompact K)
    {f : α → E} (hf : ContinuousOn f K) :
    ‖∫ x in K, f x ∂μ‖ ^ 2 ≤ μ.real K * ∫ x in K, ‖f x‖ ^ 2 ∂μ := by
  have h1 : ‖∫ x in K, f x ∂μ‖ ≤ ∫ x in K, ‖f x‖ ∂μ := norm_integral_le_integral_norm _
  have hcs := setIntegral_rpow_mul_rpow_le_of_isCompact μ hK
    (f := fun _ ↦ 1) (g := fun x ↦ ‖f x‖ ^ 2) continuousOn_const (hf.norm.pow 2)
    (fun _ _ ↦ zero_le_one) (fun _ _ ↦ sq_nonneg _)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hc : ∫ x in K, (1 : ℝ) ^ (1 / 2 : ℝ) * (‖f x‖ ^ 2) ^ (1 / 2 : ℝ) ∂μ =
      ∫ x in K, ‖f x‖ ∂μ :=
    setIntegral_congr_fun hK.isClosed.measurableSet fun x _ ↦ by
      rw [Real.one_rpow, one_mul, ← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg _)]
  rw [hc, setIntegral_const, smul_eq_mul, mul_one] at hcs
  refine (pow_le_pow_left₀ (norm_nonneg _) (h1.trans hcs) 2).trans_eq ?_
  rw [mul_pow, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (by positivity), Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]

private lemma nonpos_of_le_mul_small {A B : ℝ} (hB : 0 ≤ B)
    (h : ∀ {R : ℝ}, 0 < R → R ≤ 1 / 2 → A ≤ B * R) : A ≤ 0 := by
  by_contra! hA
  let R : ℝ := min (1 / 2) (A / (2 * B + 1))
  have h1 : B * R ≤ B * (A / (2 * B + 1)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hB
  have h2 : B * (A / (2 * B + 1)) < A := by
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
  linarith [h (R := R) (by positivity) (min_le_left _ _)]

private lemma sum_rpow_le_card_rpow_mul_sum {ι : Type*} (s : Finset ι) {a : ι → ℝ}
    (ha : ∀ i ∈ s, 0 ≤ a i) {p : ℝ} (hp : 0 < p) :
    (∑ i ∈ s, a i) ^ p ≤ (s.card : ℝ) ^ p * ∑ i ∈ s, a i ^ p := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp [Real.zero_rpow hp.ne']
  obtain ⟨j, hj, hmax⟩ := s.exists_max_image a hs
  calc (∑ i ∈ s, a i) ^ p
      ≤ ((s.card : ℝ) * a j) ^ p :=
        Real.rpow_le_rpow (Finset.sum_nonneg ha) ((Finset.sum_le_sum hmax).trans_eq (by simp)) hp.le
    _ = (s.card : ℝ) ^ p * a j ^ p := Real.mul_rpow (Nat.cast_nonneg _) (ha j hj)
    _ ≤ (s.card : ℝ) ^ p * ∑ i ∈ s, a i ^ p :=
        mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (fun i hi ↦ Real.rpow_nonneg (ha i hi) p) hj) (by positivity)

private lemma sqrt_sum_sq_le_sum {ι : Type*} (s : Finset ι) {a : ι → ℝ}
    (ha : ∀ i ∈ s, 0 ≤ a i) :
    Real.sqrt (∑ i ∈ s, a i ^ 2) ≤ ∑ i ∈ s, a i := by
  classical
  refine Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg ha, ?_⟩
  induction s using Finset.induction with
  | empty => simp
  | insert j t hjt ih =>
    have hat : ∀ i ∈ t, 0 ≤ a i := fun i hi ↦ ha i (Finset.mem_insert_of_mem hi)
    have haj : 0 ≤ a j := ha j (Finset.mem_insert_self j t)
    simp only [Finset.sum_insert hjt]
    nlinarith [ih hat, Finset.sum_nonneg hat]

private lemma iteratedGradHSNorm_le_sum {d n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (u : EuclideanSpace ℝ (Fin d) → E)
    (x : EuclideanSpace ℝ (Fin d)) :
    iteratedGradHSNorm n u x ≤ ∑ α : Fin n → Fin d, ‖multiPartialDeriv α u x‖ := by
  rw [iteratedGradHSNorm_def, iteratedGradHSNormSq_def]
  exact sqrt_sum_sq_le_sum Finset.univ fun _ _ ↦ norm_nonneg _

private lemma unitLpNorm_le_card_sq_mul_sum {d : ℕ} {E F : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup F] {ι : Type*} (s : Finset ι)
    {p : ℝ} (hp : 1 ≤ p) {u : EuclideanSpace ℝ (Fin d) → E} (hu : Continuous u)
    {g : ι → EuclideanSpace ℝ (Fin d) → F} (hg : ∀ i ∈ s, Continuous (g i))
    (hpt : ∀ x ∈ unitPeriodicBox d, ‖u x‖ ≤ ∑ i ∈ s, ‖g i x‖) :
    unitLpNorm p u ≤ (s.card : ℝ) ^ 2 * ∑ i ∈ s, unitLpNorm p (g i) := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  rcases s.eq_empty_or_nonempty with rfl | hs
  · have h0 : ∫ x in unitPeriodicBox d, ‖u x‖ ^ p = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by
        have hx0 : ‖u x‖ = 0 := le_antisymm (by simpa using hpt x hx) (norm_nonneg _)
        rw [hx0, Real.zero_rpow hp0.ne']
    rw [unitLpNorm_def, periodicLpNorm_def, periodicBox_one, h0,
      Real.zero_rpow (one_div_pos.mpr hp0).ne']
    simp
  · have hcard1 : (1 : ℝ) ≤ s.card := by exact_mod_cast hs.card_pos
    set S := ∑ i ∈ s, unitLpNorm p (g i)
    have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ unitLpNorm_nonneg _ _
    have hint_le : ∫ x in unitPeriodicBox d, ‖u x‖ ^ p ≤
        (s.card : ℝ) ^ p * ∑ i ∈ s, unitLpNorm p (g i) ^ p := by
      have hdom : ∫ x in unitPeriodicBox d, ‖u x‖ ^ p ≤
          ∫ x in unitPeriodicBox d, (s.card : ℝ) ^ p * ∑ i ∈ s, ‖g i x‖ ^ p :=
        setIntegral_mono_on
          ((hu.norm.rpow_const fun _ ↦ Or.inr hp0.le).continuousOn.integrableOn_compact
            (isCompact_unitPeriodicBox d))
          ((continuous_const.mul (continuous_finsetSum s fun i hi ↦
            (hg i hi).norm.rpow_const fun _ ↦ Or.inr hp0.le)).continuousOn.integrableOn_compact
              (isCompact_unitPeriodicBox d))
          (measurableSet_unitPeriodicBox d) fun x hx ↦
            (Real.rpow_le_rpow (norm_nonneg _) (hpt x hx) hp0.le).trans
              (sum_rpow_le_card_rpow_mul_sum s (fun _ _ ↦ norm_nonneg _) hp0)
      refine hdom.trans_eq ?_
      rw [integral_const_mul, integral_finsetSum s fun i hi ↦
        ((hg i hi).norm.rpow_const fun _ ↦ Or.inr hp0.le).continuousOn.integrableOn_compact
          (isCompact_unitPeriodicBox d)]
      congr 1; exact Finset.sum_congr rfl fun i _ ↦ (unitLpNorm_rpow hp0 (g i)).symm
    have hsum_S : ∑ i ∈ s, unitLpNorm p (g i) ^ p ≤ (s.card : ℝ) ^ p * S ^ p := by
      calc ∑ i ∈ s, unitLpNorm p (g i) ^ p
          ≤ ∑ _i ∈ s, S ^ p := Finset.sum_le_sum fun i hi ↦
            Real.rpow_le_rpow (unitLpNorm_nonneg _ _)
              (Finset.single_le_sum (fun _ _ ↦ unitLpNorm_nonneg _ _) hi) hp0.le
        _ = (s.card : ℝ) * S ^ p := by simp
        _ ≤ (s.card : ℝ) ^ p * S ^ p := mul_le_mul_of_nonneg_right
            (by simpa using Real.rpow_le_rpow_of_exponent_le hcard1 hp) (by positivity)
    have hall : ∫ x in unitPeriodicBox d, ‖u x‖ ^ p ≤ ((s.card : ℝ) ^ 2 * S) ^ p := by
      refine (hint_le.trans (mul_le_mul_of_nonneg_left hsum_S (by positivity))).trans_eq ?_
      rw [Real.mul_rpow (by positivity) hS_nn, ← Real.rpow_natCast _ 2,
        ← Real.rpow_mul (Nat.cast_nonneg _), Nat.cast_ofNat, show (2 : ℝ) * p = p + p by ring,
        Real.rpow_add (by positivity), mul_assoc]
    rw [unitLpNorm_def, periodicLpNorm_def, periodicBox_one]
    refine (Real.rpow_le_rpow (integral_nonneg fun _ ↦ by positivity) hall
      (by positivity)).trans_eq ?_
    rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hp0.ne', Real.rpow_one]

private lemma unitSobolevEnergy_one_le_three_mul_two_of_zeroMean {k : ℕ}
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin k)}
    (hu_zm : IsPeriodicZeroMean 1 u) (hu_cd : ContDiff ℝ 2 u) :
    unitSobolevEnergy 1 u ≤ 3 * unitSobolevEnergy 2 u := by
  have hlog := periodicSobolevEnergy_sq_le_mul (L := 1) zero_lt_one (r := 1) le_rfl
    hu_zm.isSpatiallyPeriodic hu_cd
  simp only [Nat.sub_self, periodicSobolevEnergy_one] at hlog
  have hp := unitSobolevEnergy_zero_three_le_of_zeroMean hu_zm (hu_cd.of_le one_le_two)
  by_cases h10 : unitSobolevEnergy 1 u = 0
  · rw [h10]; positivity [unitSobolevEnergy_nonneg 2 u]
  · have h1_pos : 0 < unitSobolevEnergy 1 u :=
      lt_of_le_of_ne (unitSobolevEnergy_nonneg 1 u) (Ne.symm h10)
    nlinarith [mul_le_mul_of_nonneg_right hp (unitSobolevEnergy_nonneg 2 u)]

end Helpers

/-! ### 2. Shifted Log-Convexity, Higher-Order Agmon, and Subcritical `L^{2m}` Bounds -/

section HigherOrderAgmon

/-- Shifted discrete-Laplacian log-convexity of periodic Sobolev energies above `H₁`:
for `1 ≤ r ≤ N` (`2 ≤ N`) and spatially `1`-periodic `u ∈ C^N(ℝ^d, ℝ^k)`,
`unitSobolevEnergy r u ^ (N - 1)` is bounded by
`unitSobolevEnergy N u ^ (r - 1) * unitSobolevEnergy 1 u ^ (N - r)`. -/
theorem unitSobolevEnergy_pow_le_of_one_le {d k r N : ℕ} (hr1 : 1 ≤ r) (hrN : r ≤ N)
    (hN : 2 ≤ N) {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k)}
    (hu_per : IsSpatiallyPeriodic 1 u) (hu_cd : ContDiff ℝ N u) :
    unitSobolevEnergy r u ^ (N - 1) ≤
      unitSobolevEnergy N u ^ (r - 1) * unitSobolevEnergy 1 u ^ (N - r) := by
  rcases hr1.eq_or_lt with rfl | hr_gt1
  · simp
  · rcases hrN.eq_or_lt with rfl | hr_ltN
    · simp
    · have hpow := TauCeti.pow_le_prod_mul_endpoint_of_sq_le (m := N - 1) (k := r - 1)
        (by omega) (by omega)
        (a := fun j ↦ unitSobolevEnergy (j + 1) u) (c := fun _ ↦ 1)
        (fun j _ ↦ unitSobolevEnergy_nonneg (j + 1) u) (fun _ _ _ ↦ zero_le_one)
        fun j hj1 hjN ↦ by
          have h := periodicSobolevEnergy_sq_le_mul (L := 1) zero_lt_one (r := j + 1)
            (by omega) hu_per (hu_cd.of_le (Nat.cast_le.mpr (by omega)))
          have hj_eq : j - 1 + 1 = j := by omega
          simpa only [periodicSobolevEnergy_one, one_mul, hj_eq,
            show j + 1 - 1 = j from rfl, show j + 1 + 1 = j + 2 from rfl] using h
      simp only [one_pow, Finset.prod_const_one, one_mul, zero_add,
        show r - 1 + 1 = r by omega, show N - 1 + 1 = N by omega,
        show N - 1 - (r - 1) = N - r by omega] at hpow
      simpa only [mul_comm] using hpow

private lemma unitSobolevEnergy_half_le_interp {d k r N : ℕ} (hr1 : 1 ≤ r) (hrN : r ≤ N)
    (hN : 2 ≤ N) {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k)}
    (hu_per : IsSpatiallyPeriodic 1 u) (hu_cd : ContDiff ℝ N u) :
    let θ : ℝ := ((r : ℝ) - 1) / ((N : ℝ) - 1)
    unitSobolevEnergy r u ^ (1 / 2 : ℝ) ≤
      (unitSobolevEnergy N u ^ (1 / 2 : ℝ)) ^ θ *
        (unitSobolevEnergy 1 u ^ (1 / 2 : ℝ)) ^ (1 - θ) := by
  intro θ
  have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hlog := unitSobolevEnergy_pow_le_of_one_le hr1 hrN hN hu_per hu_cd
  have hrpow := Real.rpow_le_rpow (pow_nonneg (unitSobolevEnergy_nonneg r u) _) hlog
    (by positivity : (0 : ℝ) ≤ 1 / (2 * ((N : ℝ) - 1)))
  rw [← Real.rpow_natCast (unitSobolevEnergy r u) (N - 1),
    ← Real.rpow_mul (unitSobolevEnergy_nonneg r u),
    Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one,
    show ((N : ℝ) - 1) * (1 / (2 * ((N : ℝ) - 1))) = 1 / 2 by field_simp,
    Real.mul_rpow (pow_nonneg (unitSobolevEnergy_nonneg N u) _)
      (pow_nonneg (unitSobolevEnergy_nonneg 1 u) _),
    ← Real.rpow_natCast (unitSobolevEnergy N u) (r - 1),
    ← Real.rpow_mul (unitSobolevEnergy_nonneg N u),
    ← Real.rpow_natCast (unitSobolevEnergy 1 u) (N - r),
    ← Real.rpow_mul (unitSobolevEnergy_nonneg 1 u)] at hrpow
  refine hrpow.trans_eq ?_
  rw [← Real.rpow_mul (unitSobolevEnergy_nonneg N u),
    ← Real.rpow_mul (unitSobolevEnergy_nonneg 1 u),
    Nat.cast_sub hr1, Nat.cast_one, Nat.cast_sub hrN]
  congr 1
  · congr 1; dsimp [θ]; field_simp
  · congr 1; dsimp [θ]; field_simp; ring

private lemma exists_unitSupNorm_sq_three_le_agmon_two {k : ℕ} :
    ∃ C > 0, ∀ u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin k),
      IsPeriodicZeroMean 1 u → ContDiff ℝ 2 u →
        unitSupNorm u ^ 2 ≤
          C * unitSobolevEnergy 2 u ^ (1 / 2 : ℝ) * unitSobolevEnergy 1 u ^ (1 / 2 : ℝ) := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := exists_unitSupNorm_sq_le_rescaled_lp (k := k) (q := 6) (by norm_num)
  obtain ⟨C₆, hC₆_pos, hC₆⟩ := exists_unitLpNorm_six_three_le_of_zeroMean (k := k)
  let C : ℝ := C₁ * (8 * C₆ ^ 2 * Real.sqrt 3 + 5 * C₆ + 1)
  refine ⟨C, by positivity, fun u hu_zm hu_cd ↦ ?_⟩
  have hR_bound : ∀ {R : ℝ}, 0 < R → R ≤ 1 / 2 →
      unitSupNorm u ^ 2 ≤ C₁ * (4 * R⁻¹ * unitLpNorm 6 u ^ 2 + R * unitSobolevEnergy 2 u) :=
    fun {R} hR hR_half ↦ by
      have h := hC₁ u hu_zm.isSpatiallyPeriodic hu_cd hR hR_half
      have h8 : (8 : ℝ) ^ (1 - 2 / (6 : ℝ)) = 4 := by
        rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast 2 3,
          ← Real.rpow_mul zero_le_two]; norm_num
      rwa [h8, show (-6 : ℝ) / 6 = -1 by norm_num, Real.rpow_neg_one] at h
  have hl6_le : unitLpNorm 6 u ≤ C₆ * Real.sqrt (unitSobolevEnergy 1 u) :=
    hC₆ u hu_zm (hu_cd.of_le one_le_two)
  set sH1 := Real.sqrt (unitSobolevEnergy 1 u)
  set sH2 := Real.sqrt (unitSobolevEnergy 2 u)
  have hsH2_sq : sH2 ^ 2 = unitSobolevEnergy 2 u := Real.sq_sqrt (unitSobolevEnergy_nonneg 2 u)
  have hs12 : sH1 ≤ Real.sqrt 3 * sH2 :=
    (Real.sqrt_le_sqrt (unitSobolevEnergy_one_le_three_mul_two_of_zeroMean hu_zm hu_cd)).trans_eq
      (Real.sqrt_mul (by positivity) _)
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
  by_cases hL6_zero : unitLpNorm 6 u = 0
  · have hsq0 : unitSupNorm u ^ 2 ≤ 0 :=
      nonpos_of_le_mul_small (B := C₁ * unitSobolevEnergy 2 u)
        (mul_nonneg hC₁_pos.le (unitSobolevEnergy_nonneg 2 u)) fun {R} hR hR_half ↦ by
          have hb := hR_bound hR hR_half
          simp only [hL6_zero, zero_pow two_ne_zero, mul_zero, zero_add] at hb
          linarith
    exact hsq0.trans (by positivity)
  · have hL6_pos : 0 < unitLpNorm 6 u := lt_of_le_of_ne (unitLpNorm_nonneg 6 u) (Ne.symm hL6_zero)
    have hsH1_pos : 0 < sH1 := by nlinarith [lt_of_lt_of_le hL6_pos hl6_le]
    have hsH2_pos : 0 < sH2 := by
      nlinarith [lt_of_lt_of_le hsH1_pos hs12, Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)]
    by_cases hratio : unitLpNorm 6 u / sH2 ≤ 1 / 2
    · let R := unitLpNorm 6 u / sH2
      have hopt := hR_bound (div_pos hL6_pos hsH2_pos) hratio
      rw [show 4 * R⁻¹ * unitLpNorm 6 u ^ 2 + R * unitSobolevEnergy 2 u =
        5 * unitLpNorm 6 u * sH2 by rw [← hsH2_sq]; dsimp [R]; field_simp; ring] at hopt
      have hprod_le : 5 * unitLpNorm 6 u * sH2 ≤ 5 * C₆ * sH2 * sH1 := by nlinarith
      have hpos_extra : 0 ≤ (8 * C₆ ^ 2 * Real.sqrt 3 + 1) * sH2 * sH1 := by positivity
      dsimp [C]; nlinarith
    · push Not at hratio
      have hsH2_le : sH2 ≤ 2 * unitLpNorm 6 u := by rw [lt_div_iff₀ hsH2_pos] at hratio; linarith
      have hhalf := hR_bound (R := 1 / 2) (by norm_num) le_rfl
      have hterm1 : 4 * (1 / 2 : ℝ)⁻¹ * unitLpNorm 6 u ^ 2 ≤
          8 * C₆ ^ 2 * Real.sqrt 3 * sH2 * sH1 := by
        have hsq6 : unitLpNorm 6 u ^ 2 ≤ C₆ ^ 2 * sH1 ^ 2 := by
          simpa only [mul_pow] using pow_le_pow_left₀ (unitLpNorm_nonneg 6 u) hl6_le 2
        have hs1_sq : sH1 ^ 2 ≤ Real.sqrt 3 * sH2 * sH1 := by
          simpa only [sq] using mul_le_mul_of_nonneg_right hs12 hsH1_pos.le
        rw [show (4 : ℝ) * (1 / 2 : ℝ)⁻¹ = 8 by norm_num]; nlinarith [sq_nonneg C₆]
      have hterm2 : (1 / 2 : ℝ) * unitSobolevEnergy 2 u ≤ C₆ * sH2 * sH1 := by
        rw [← hsH2_sq]
        have : sH2 ≤ 2 * C₆ * sH1 := hsH2_le.trans (by nlinarith)
        nlinarith [mul_le_mul_of_nonneg_left this hsH2_pos.le]
      have hpos_extra : 0 ≤ (4 * C₆ + 1) * sH2 * sH1 := by positivity
      dsimp [C]; nlinarith

/-- Three-dimensional higher-order periodic Agmon inequality on `unitPeriodicBox 3` for zero-mean
fields (`n ≥ 2`, `a = 1 / (2 * (n - 1))`). -/
theorem exists_unitSupNorm_sq_three_le_agmon_of_zeroMean {k n : ℕ} (hn : 2 ≤ n) :
    ∃ C > 0, ∀ u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin k),
      IsPeriodicZeroMean 1 u → ContDiff ℝ n u →
        let a : ℝ := 1 / (2 * ((n : ℝ) - 1))
        unitSupNorm u ^ 2 ≤
          C * unitSobolevEnergy n u ^ a * unitSobolevEnergy 1 u ^ (1 - a) := by
  obtain ⟨C₂, hC₂_pos, hC₂⟩ := exists_unitSupNorm_sq_three_le_agmon_two (k := k)
  refine ⟨C₂, hC₂_pos, fun u hu_zm hu_cd ↦ ?_⟩
  intro a
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hbase := hC₂ u hu_zm (hu_cd.of_le (Nat.cast_le.mpr hn))
  have hlog := unitSobolevEnergy_half_le_interp (r := 2) (N := n) (by omega) hn hn
    hu_zm.isSpatiallyPeriodic hu_cd
  dsimp only at hlog; rw [Nat.cast_ofNat, show (2 : ℝ) - 1 = 1 by norm_num] at hlog
  have hθ0 : 0 ≤ 1 - 1 / ((n : ℝ) - 1) := by
    rw [sub_nonneg, div_le_one hn1_pos]
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  calc unitSupNorm u ^ 2
      ≤ C₂ * unitSobolevEnergy 2 u ^ (1 / 2 : ℝ) * unitSobolevEnergy 1 u ^ (1 / 2 : ℝ) := hbase
    _ ≤ C₂ * ((unitSobolevEnergy n u ^ (1 / 2 : ℝ)) ^ (1 / ((n : ℝ) - 1)) *
          (unitSobolevEnergy 1 u ^ (1 / 2 : ℝ)) ^ (1 - 1 / ((n : ℝ) - 1))) *
          unitSobolevEnergy 1 u ^ (1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog hC₂_pos.le)
          (Real.rpow_nonneg (unitSobolevEnergy_nonneg 1 u) _)
    _ = C₂ * unitSobolevEnergy n u ^ a * unitSobolevEnergy 1 u ^ (1 - a) := by
        rw [← Real.rpow_mul (unitSobolevEnergy_nonneg n u),
          ← Real.rpow_mul (unitSobolevEnergy_nonneg 1 u), mul_assoc, mul_assoc,
          ← Real.rpow_add_of_nonneg (unitSobolevEnergy_nonneg 1 u)
            (mul_nonneg (by norm_num) hθ0) (by norm_num)]
        have ha1 : (1 / 2 : ℝ) * (1 / ((n : ℝ) - 1)) = a := by dsimp [a]; field_simp
        have ha2 : (1 / 2 : ℝ) * (1 - 1 / ((n : ℝ) - 1)) + 1 / 2 = 1 - a := by
          dsimp [a]; field_simp; ring
        rw [ha1, ha2, mul_assoc]

/-- Three-dimensional higher-order periodic Agmon inequality on `unitPeriodicBox 3` for arbitrary
spatial mean (`n ≥ 2`, `a = 1 / (2 * (n - 1))`). -/
theorem exists_unitSupNorm_sq_three_le_agmon {k n : ℕ} (hn : 2 ≤ n) :
    ∃ C > 0, ∀ u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin k),
      IsSpatiallyPeriodic 1 u → ContDiff ℝ n u →
        let a : ℝ := 1 / (2 * ((n : ℝ) - 1))
        unitSupNorm u ^ 2 ≤
          C * (unitSobolevEnergy n u ^ a * unitSobolevEnergy 1 u ^ (1 - a) +
            unitSobolevEnergy 0 u) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_unitSupNorm_sq_three_le_agmon_of_zeroMean (k := k) hn
  refine ⟨2 * C₀ + 2, by positivity, fun u hu_per hu_cd ↦ ?_⟩
  intro a
  let m : EuclideanSpace ℝ (Fin k) := ∫ y in unitPeriodicBox 3, u y
  let v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin k) := fun x ↦ u x - m
  have hv_zm : IsPeriodicZeroMean 1 v := by
    simpa [v, m, periodicBox_one] using hu_per.isPeriodicZeroMean_sub_mean zero_lt_one
      hu_cd.continuous
  have hv_cd : ContDiff ℝ n v := hu_cd.sub contDiff_const
  have hv_en : ∀ r : ℕ, 1 ≤ r → unitSobolevEnergy r v = unitSobolevEnergy r u := fun r hr ↦ by
    obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
    have hmp : ∀ α : Fin (q + 1) → Fin 3,
        multiPartialDeriv α v = multiPartialDeriv α u := fun α ↦ by
      rw [(Fin.snoc_init_self α).symm]; ext x; rw [multiPartialDeriv_snoc, multiPartialDeriv_snoc]
      have hcp : coordPartial (α (Fin.last q)) v = coordPartial (α (Fin.last q)) u := by
        ext y i
        have hy := (hu_cd.of_le (Nat.cast_le.mpr (by omega : 1 ≤ n))).differentiable one_ne_zero y
        rw [show v = fun z ↦ u z - m from rfl, coordPartial_sub hy (differentiableAt_const m),
          coordPartial_const, Pi.zero_apply, sub_zero]
      rw [hcp]
    simp only [unitSobolevEnergy_def, periodicSobolevEnergy_def, periodicBox_one,
      iteratedGradHSNormSq_def, hmp]
  have hm_sq : ‖m‖ ^ 2 ≤ unitSobolevEnergy 0 u := by
    simpa [m, volume_unitPeriodicBox, unitSobolevEnergy_zero] using
      sq_norm_setIntegral_le_mul_volume volume (isCompact_unitPeriodicBox 3)
        hu_cd.continuous.continuousOn
  have hsup_le : unitSupNorm u ≤ unitSupNorm v + ‖m‖ :=
    unitSupNorm_le fun x hx ↦ by
      rw [show u x = v x + m by simp [v]]
      exact (norm_add_le _ _).trans
        (add_le_add (norm_le_periodicSupNorm_of_mem hv_cd.continuous hx) le_rfl)
  have hsq_u : unitSupNorm u ^ 2 ≤ 2 * unitSupNorm v ^ 2 + 2 * ‖m‖ ^ 2 := by
    nlinarith [pow_le_pow_left₀ (unitSupNorm_nonneg u) hsup_le 2, sq_nonneg (unitSupNorm v - ‖m‖)]
  have hv_ag := hC₀ v hv_zm hv_cd
  rw [hv_en n (by omega), hv_en 1 le_rfl] at hv_ag
  nlinarith [unitSobolevEnergy_nonneg 0 u,
    show 0 ≤ unitSobolevEnergy n u ^ a * unitSobolevEnergy 1 u ^ (1 - a) by
      positivity [unitSobolevEnergy_nonneg n u, unitSobolevEnergy_nonneg 1 u]]

private lemma unitSobolevEnergy_multiPartialDeriv_le {d k n : ℕ}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k)} (α : Fin n → Fin d) :
    (ContDiff ℝ n u → unitSobolevEnergy 0 (multiPartialDeriv α u) ≤ unitSobolevEnergy n u) ∧
    (ContDiff ℝ (n + 1 : ℕ) u →
      unitSobolevEnergy 1 (multiPartialDeriv α u) ≤ unitSobolevEnergy (n + 1) u) ∧
    (ContDiff ℝ (n + 2 : ℕ) u →
      unitSobolevEnergy 2 (multiPartialDeriv α u) ≤ unitSobolevEnergy (n + 2) u) := by
  refine ⟨fun hu ↦ ?_, fun hu ↦ ?_, fun hu ↦ ?_⟩
  · rw [unitSobolevEnergy_zero, unitSobolevEnergy_def, periodicSobolevEnergy_def, periodicBox_one]
    exact setIntegral_mono_on
      ((((hu.of_le (by rw [zero_add])).boxMultiPartialDeriv α).continuous.norm.pow 2).continuousOn
        |>.integrableOn_compact (isCompact_unitPeriodicBox d))
      (hu.continuous_iteratedGradHSNormSq.continuousOn.integrableOn_compact
        (isCompact_unitPeriodicBox d))
      (measurableSet_unitPeriodicBox d) fun x _ ↦ by
        rw [iteratedGradHSNormSq_def]
        exact Finset.single_le_sum (f := fun β : Fin n → Fin d ↦ ‖multiPartialDeriv β u x‖ ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ α)
  · rw [unitSobolevEnergy_def, unitSobolevEnergy_def, periodicSobolevEnergy_def,
      periodicSobolevEnergy_def, periodicBox_one]
    have hv : ContDiff ℝ 1 (multiPartialDeriv α u) :=
      (hu.of_le (by push_cast; rw [add_comm])).boxMultiPartialDeriv α
    exact setIntegral_mono_on
      (hv.continuous_iteratedGradHSNormSq.continuousOn.integrableOn_compact
        (isCompact_unitPeriodicBox d))
      (hu.continuous_iteratedGradHSNormSq.continuousOn.integrableOn_compact
        (isCompact_unitPeriodicBox d))
      (measurableSet_unitPeriodicBox d) fun x _ ↦ by
        rw [iteratedGradHSNormSq_succ_left n u x]
        exact Finset.single_le_sum
          (f := fun β : Fin n → Fin d ↦ iteratedGradHSNormSq 1 (multiPartialDeriv β u) x)
          (fun _ _ ↦ iteratedGradHSNormSq_nonneg 1 _ x) (Finset.mem_univ α)
  · rw [unitSobolevEnergy_def, unitSobolevEnergy_def, periodicSobolevEnergy_def,
      periodicSobolevEnergy_def, periodicBox_one]
    have hv : ContDiff ℝ 2 (multiPartialDeriv α u) :=
      (hu.of_le (by push_cast; rw [add_comm])).boxMultiPartialDeriv α
    exact setIntegral_mono_on
      (hv.continuous_iteratedGradHSNormSq.continuousOn.integrableOn_compact
        (isCompact_unitPeriodicBox d))
      (hu.continuous_iteratedGradHSNormSq.continuousOn.integrableOn_compact
        (isCompact_unitPeriodicBox d))
      (measurableSet_unitPeriodicBox d) fun x _ ↦ by
        rw [iteratedGradHSNormSq_add_two_eq_sum_two n u x]
        exact Finset.single_le_sum
          (f := fun β : Fin n → Fin d ↦ iteratedGradHSNormSq 2 (multiPartialDeriv β u) x)
          (fun _ _ ↦ iteratedGradHSNormSq_nonneg 2 _ x) (Finset.mem_univ α)

/-- Three-dimensional subcritical higher-order `L^{2m}` Sobolev interpolation on
`unitPeriodicBox 3` (`1 ≤ n`, `1 ≤ m`, `n + 3 * (m - 1) / (2 * m) < N`). -/
theorem exists_unitLpNorm_iteratedGrad_three_le {k n m N : ℕ}
    (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hN : (n : ℝ) + 3 * ((m : ℝ) - 1) / (2 * (m : ℝ)) < (N : ℝ)) :
    ∃ C > 0, ∀ u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin k),
      IsSpatiallyPeriodic 1 u → ContDiff ℝ N u →
        let b : ℝ := (2 * (m : ℝ) * ((n : ℝ) - 1) + 3 * ((m : ℝ) - 1)) /
          (2 * (m : ℝ) * ((N : ℝ) - 1))
        unitLpNorm (2 * (m : ℝ)) (iteratedGradHSNorm n u) ≤
          C * (unitSobolevEnergy N u ^ (1 / 2 : ℝ)) ^ b *
            (unitSobolevEnergy 1 u ^ (1 / 2 : ℝ)) ^ (1 - b) := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hm)
  have hm1_nn : (0 : ℝ) ≤ (m : ℝ) - 1 := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hn_lt_N : n < N := by
    have hfrac : 0 ≤ 3 * ((m : ℝ) - 1) / (2 * (m : ℝ)) := by positivity
    have hlt : (n : ℝ) < (N : ℝ) := by linarith
    exact_mod_cast hlt
  have hN2 : 2 ≤ N := by omega
  have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN2
    linarith
  obtain ⟨C₆, hC₆_pos, hC₆⟩ := exists_unitLpNorm_six_three_le_of_zeroMean (k := k)
  obtain ⟨C₂, hC₂_pos, hC₂⟩ := exists_unitSupNorm_sq_three_le_agmon_two (k := k)
  let M_card : ℝ := ((Fintype.card (Fin n → Fin 3) : ℝ) ^ 3 + 1)
  let C : ℝ := M_card * (1 + C₆ ^ (3 / 4 : ℝ) + C₂ ^ (((m : ℝ) - 1) / (2 * (m : ℝ))))
  refine ⟨C, by positivity, fun u hu_per hu_cd ↦ ?_⟩
  intro b
  set A := unitSobolevEnergy N u ^ (1 / 2 : ℝ)
  set B := unitSobolevEnergy 1 u ^ (1 / 2 : ℝ)
  have hA_nn : 0 ≤ A := Real.rpow_nonneg (unitSobolevEnergy_nonneg N u) _
  have hB_nn : 0 ≤ B := Real.rpow_nonneg (unitSobolevEnergy_nonneg 1 u) _
  have hθ_nn : ∀ r : ℕ, 1 ≤ r → r ≤ N →
      0 ≤ ((r : ℝ) - 1) / ((N : ℝ) - 1) ∧ 0 ≤ 1 - ((r : ℝ) - 1) / ((N : ℝ) - 1) :=
    fun r hr1 hrN ↦ by
      have hr1' : (1 : ℝ) ≤ r := by exact_mod_cast hr1
      have hrN' : (r : ℝ) ≤ N := by exact_mod_cast hrN
      exact ⟨div_nonneg (by linarith) hN1_pos.le,
        by rw [sub_nonneg, div_le_one hN1_pos]; linarith⟩
  rcases hm.eq_or_lt with rfl | hm2_lt
  · have hb_eq : b = ((n : ℝ) - 1) / ((N : ℝ) - 1) := by
      dsimp [b]; push_cast; field_simp; ring
    have hl2 : unitLpNorm (2 * ((1 : ℕ) : ℝ)) (iteratedGradHSNorm n u) =
        unitSobolevEnergy n u ^ (1 / 2 : ℝ) := by
      rw [Nat.cast_one, mul_one, ← Real.sqrt_eq_rpow,
        ← Real.sqrt_sq (unitLpNorm_nonneg 2 (iteratedGradHSNorm n u)),
        unitLpNorm_two_iteratedGradHSNorm_sq]
    rw [hl2, hb_eq]
    have hint := unitSobolevEnergy_half_le_interp hn (by omega) hN2 hu_per hu_cd
    have h1_le_C : 1 ≤ C := by
      dsimp [C, M_card]
      have : (0 : ℝ) ≤ (Fintype.card (Fin n → Fin 3) : ℝ) ^ 3 := by positivity
      have : (0 : ℝ) ≤ C₆ ^ (3 / 4 : ℝ) + C₂ ^ (((1 : ℕ) - 1 : ℝ) / (2 * (1 : ℕ))) := by positivity
      nlinarith
    nlinarith [mul_nonneg (Real.rpow_nonneg hA_nn (((n : ℝ) - 1) / ((N : ℝ) - 1)))
      (Real.rpow_nonneg hB_nn (1 - ((n : ℝ) - 1) / ((N : ℝ) - 1)))]
  · have hm2 : 2 ≤ m := hm2_lt
    have h2m_ge1 : (1 : ℝ) ≤ 2 * (m : ℝ) := by
      have : (2 : ℝ) ≤ m := by exact_mod_cast hm2
      linarith
    have hu_n0 : ContDiff ℝ ((0 : WithTop ℕ∞) + n) u := by
      rw [zero_add]; exact hu_cd.of_le (Nat.cast_le.mpr (by omega))
    have hsum_α : unitLpNorm (2 * (m : ℝ)) (iteratedGradHSNorm n u) ≤
        (Fintype.card (Fin n → Fin 3) : ℝ) ^ 2 *
          ∑ α : Fin n → Fin 3, unitLpNorm (2 * (m : ℝ)) (multiPartialDeriv α u) :=
      unitLpNorm_le_card_sq_mul_sum Finset.univ h2m_ge1
        ((hu_cd.of_le (Nat.cast_le.mpr (by omega))).continuous_iteratedGradHSNorm)
        (fun α _ ↦ (hu_n0.boxMultiPartialDeriv α).continuous)
        fun x _ ↦ by
          rw [Real.norm_of_nonneg (iteratedGradHSNorm_nonneg n u x)]
          exact iteratedGradHSNorm_le_sum u x
    have hα_bound : ∀ α : Fin n → Fin 3,
        unitLpNorm (2 * (m : ℝ)) (multiPartialDeriv α u) ≤
          (1 + C₆ ^ (3 / 4 : ℝ) + C₂ ^ (((m : ℝ) - 1) / (2 * (m : ℝ)))) *
            A ^ b * B ^ (1 - b) := by
      intro α
      let v := multiPartialDeriv α u
      have hv_zm : IsPeriodicZeroMean 1 v :=
        isPeriodicZeroMean_multiPartialDeriv zero_lt_one hn α hu_per
          (hu_cd.of_le (Nat.cast_le.mpr (by omega)))
      obtain ⟨hv0_le, hv1_le, hv2_le⟩ := unitSobolevEnergy_multiPartialDeriv_le (u := u) α
      by_cases hN_eq : N = n + 1
      · have hm_eq2 : m = 2 := by
          by_contra hm_ne
          have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast (show 3 ≤ m by omega)
          have hge1 : 1 ≤ 3 * ((m : ℝ) - 1) / (2 * (m : ℝ)) :=
            (one_le_div (by positivity)).mpr (by linarith)
          subst hN_eq; push_cast at hN; linarith
        subst hm_eq2 hN_eq
        have hv_cd1 : ContDiff ℝ 1 v :=
          (hu_cd.of_le (by push_cast; rw [add_comm])).boxMultiPartialDeriv α
        have hcs := setIntegral_rpow_mul_rpow_le_of_isCompact volume
          (K := unitPeriodicBox 3) (isCompact_unitPeriodicBox 3)
          (f := fun x ↦ ‖v x‖ ^ 2) (g := fun x ↦ ‖v x‖ ^ (6 : ℝ))
          ((hv_cd1.continuous.norm.pow 2).continuousOn)
          ((hv_cd1.continuous.norm.rpow_const fun _ ↦ Or.inr (by norm_num)).continuousOn)
          (fun _ _ ↦ sq_nonneg _) (fun _ _ ↦ by positivity)
          (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
        have hc : ∫ x in unitPeriodicBox 3,
            (‖v x‖ ^ 2) ^ (1 / 2 : ℝ) * (‖v x‖ ^ (6 : ℝ)) ^ (1 / 2 : ℝ) =
            ∫ x in unitPeriodicBox 3, ‖v x‖ ^ (4 : ℝ) :=
          setIntegral_congr_fun (measurableSet_unitPeriodicBox 3) fun x _ ↦ by
            rw [← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg _),
              ← Real.rpow_mul (norm_nonneg _), ← Real.rpow_one_add' (norm_nonneg _)] <;> norm_num
        have h6_eq : ∫ x in unitPeriodicBox 3, ‖v x‖ ^ (6 : ℝ) = unitLpNorm 6 v ^ (6 : ℝ) :=
          (unitLpNorm_rpow (by norm_num : (0 : ℝ) < 6) v).symm
        rw [hc, ← unitSobolevEnergy_zero, h6_eq] at hcs
        have hl6 := hC₆ v hv_zm hv_cd1
        have h6_half : (unitLpNorm 6 v ^ (6 : ℝ)) ^ (1 / 2 : ℝ) ≤
            C₆ ^ (3 : ℝ) * A ^ (3 : ℝ) := by
          rw [← Real.rpow_mul (unitLpNorm_nonneg 6 v), show (6 : ℝ) * (1 / 2) = 3 by norm_num]
          refine (Real.rpow_le_rpow (unitLpNorm_nonneg 6 v) hl6 (by norm_num)).trans ?_
          rw [Real.mul_rpow hC₆_pos.le (Real.sqrt_nonneg _), Real.sqrt_eq_rpow]
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (Real.rpow_nonneg (unitSobolevEnergy_nonneg 1 v) _)
              (Real.rpow_le_rpow (unitSobolevEnergy_nonneg 1 v) (hv1_le hu_cd) (by norm_num))
              (by norm_num)) (by positivity)
        have h0_half : unitSobolevEnergy 0 v ^ (1 / 2 : ℝ) ≤
            unitSobolevEnergy n u ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow (unitSobolevEnergy_nonneg 0 v)
            (hv0_le (hu_cd.of_le (Nat.cast_le.mpr (by omega)))) (by norm_num)
        have h4_bound : unitLpNorm (2 * ((2 : ℕ) : ℝ)) v ≤
            C₆ ^ (3 / 4 : ℝ) * ((unitSobolevEnergy n u ^ (1 / 2 : ℝ)) ^ (1 / 4 : ℝ) *
              A ^ (3 / 4 : ℝ)) := by
          have hprod := hcs.trans (mul_le_mul h0_half h6_half
            (Real.rpow_nonneg (Real.rpow_nonneg (unitLpNorm_nonneg 6 v) _) _)
            (Real.rpow_nonneg (unitSobolevEnergy_nonneg n u) _))
          rw [unitLpNorm_def, periodicLpNorm_def, periodicBox_one,
            show (2 : ℝ) * ((2 : ℕ) : ℝ) = 4 by norm_num]
          refine (Real.rpow_le_rpow (integral_nonneg fun _ ↦ by positivity) hprod
            (by norm_num)).trans_eq ?_
          rw [Real.mul_rpow (Real.rpow_nonneg (unitSobolevEnergy_nonneg n u) _)
              (mul_nonneg (by positivity) (Real.rpow_nonneg hA_nn _)),
            Real.mul_rpow (by positivity) (Real.rpow_nonneg hA_nn _),
            ← Real.rpow_mul hC₆_pos.le, ← Real.rpow_mul hA_nn]; norm_num; ring
        have hlog_n := unitSobolevEnergy_half_le_interp hn (by omega) hN2 hu_per hu_cd
        dsimp only at hlog_n
        obtain ⟨hθ1, hθ2⟩ := hθ_nn n hn (by omega)
        have hn_pos : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hn)
        have hstep : (unitSobolevEnergy n u ^ (1 / 2 : ℝ)) ^ (1 / 4 : ℝ) * A ^ (3 / 4 : ℝ) ≤
            A ^ b * B ^ (1 - b) := by
          refine (mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow (Real.rpow_nonneg (unitSobolevEnergy_nonneg n u) _) hlog_n
              (by norm_num)) (Real.rpow_nonneg hA_nn _)).trans_eq ?_
          rw [Real.mul_rpow (Real.rpow_nonneg hA_nn _) (Real.rpow_nonneg hB_nn _),
            ← Real.rpow_mul hA_nn, ← Real.rpow_mul hB_nn,
            mul_right_comm (A ^ _) (B ^ _) (A ^ _),
            ← Real.rpow_add_of_nonneg hA_nn (mul_nonneg hθ1 (by norm_num)) (by norm_num)]
          have hb1 : (((n : ℝ) - 1) / (((n + 1 : ℕ) : ℝ) - 1)) * (1 / 4) + 3 / 4 = b := by
            dsimp [b]; push_cast; rw [add_sub_cancel_right]; field_simp [hn_pos.ne']; ring
          have hb2 : (1 - ((n : ℝ) - 1) / (((n + 1 : ℕ) : ℝ) - 1)) * (1 / 4) = 1 - b := by
            dsimp [b]; push_cast; rw [add_sub_cancel_right]; field_simp [hn_pos.ne']; ring
          rw [hb1, hb2]
        have hfin : unitLpNorm (2 * ((2 : ℕ) : ℝ)) v ≤ C₆ ^ (3 / 4 : ℝ) * (A ^ b * B ^ (1 - b)) :=
          h4_bound.trans (mul_le_mul_of_nonneg_left hstep (by positivity))
        have hextra : 0 ≤ (1 + C₂ ^ (((2 : ℕ) - 1 : ℝ) / (2 * (2 : ℕ)))) *
            A ^ b * B ^ (1 - b) := by positivity
        nlinarith
      · have hN_ge : n + 2 ≤ N := by omega
        have hv_cd2 : ContDiff ℝ 2 v :=
          (hu_cd.of_le (by
            have hle : ((2 + n : ℕ) : WithTop ℕ∞) ≤ (N : WithTop ℕ∞) :=
              Nat.cast_le.mpr (by omega)
            simpa only [Nat.cast_add, Nat.cast_ofNat] using hle)).boxMultiPartialDeriv α
        have hint_2m : ∫ x in unitPeriodicBox 3, ‖v x‖ ^ (2 * (m : ℝ)) ≤
            (unitSupNorm v ^ 2) ^ ((m : ℝ) - 1) * unitSobolevEnergy 0 v := by
          rw [unitSobolevEnergy_zero, ← integral_const_mul]
          refine setIntegral_mono_on
            ((hv_cd2.continuous.norm.rpow_const fun _ ↦ Or.inr (by positivity)).continuousOn
              |>.integrableOn_compact (isCompact_unitPeriodicBox 3))
            ((continuous_const.mul (hv_cd2.continuous.norm.pow 2)).continuousOn
              |>.integrableOn_compact (isCompact_unitPeriodicBox 3))
            (measurableSet_unitPeriodicBox 3) fun x hx ↦ ?_
          rw [show 2 * (m : ℝ) = 2 * ((m : ℝ) - 1) + 2 by ring,
            Real.rpow_add_of_nonneg (norm_nonneg _) (by positivity) zero_le_two,
            Real.rpow_two, Real.rpow_mul (norm_nonneg _), Real.rpow_two]
          have hmem : ‖v x‖ ≤ unitSupNorm v := by
            simpa [periodicSupNorm_one, periodicBox_one] using
              norm_le_periodicSupNorm_of_mem hv_cd2.continuous hx
          exact mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow (sq_nonneg _) (pow_le_pow_left₀ (norm_nonneg _) hmem 2) hm1_nn)
            (sq_nonneg _)
        have hag2 : unitSupNorm v ^ 2 ≤
            C₂ * (unitSobolevEnergy (n + 2) u ^ (1 / 2 : ℝ)) *
              (unitSobolevEnergy (n + 1) u ^ (1 / 2 : ℝ)) :=
          (hC₂ v hv_zm hv_cd2).trans <| mul_le_mul
            (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (unitSobolevEnergy_nonneg 2 v)
                (hv2_le (hu_cd.of_le (Nat.cast_le.mpr hN_ge))) (by norm_num)) hC₂_pos.le)
            (Real.rpow_le_rpow (unitSobolevEnergy_nonneg 1 v)
              (hv1_le (hu_cd.of_le (Nat.cast_le.mpr (by omega)))) (by norm_num))
            (Real.rpow_nonneg (unitSobolevEnergy_nonneg 1 v) _)
            (mul_nonneg hC₂_pos.le (Real.rpow_nonneg (unitSobolevEnergy_nonneg (n + 2) u) _))
        set w1 := ((m : ℝ) - 1) / (2 * (m : ℝ))
        set w0 := 1 / (m : ℝ)
        have hw1_nn : 0 ≤ w1 := div_nonneg hm1_nn (by positivity)
        have hw0_nn : 0 ≤ w0 := by positivity
        have hlp_v : unitLpNorm (2 * (m : ℝ)) v ≤
            C₂ ^ w1 * (unitSobolevEnergy (n + 2) u ^ (1 / 2 : ℝ)) ^ w1 *
              (unitSobolevEnergy (n + 1) u ^ (1 / 2 : ℝ)) ^ w1 *
              (unitSobolevEnergy n u ^ (1 / 2 : ℝ)) ^ w0 := by
          have hrhs_le : (unitSupNorm v ^ 2) ^ ((m : ℝ) - 1) * unitSobolevEnergy 0 v ≤
              (C₂ * (unitSobolevEnergy (n + 2) u ^ (1 / 2 : ℝ)) *
                (unitSobolevEnergy (n + 1) u ^ (1 / 2 : ℝ))) ^ ((m : ℝ) - 1) *
                (unitSobolevEnergy n u ^ (1 / 2 : ℝ)) ^ (2 : ℝ) := by
            refine mul_le_mul (Real.rpow_le_rpow (sq_nonneg _) hag2 hm1_nn) ?_
              (unitSobolevEnergy_nonneg 0 v)
              (Real.rpow_nonneg (mul_nonneg (mul_nonneg hC₂_pos.le
                (Real.rpow_nonneg (unitSobolevEnergy_nonneg (n + 2) u) _))
                (Real.rpow_nonneg (unitSobolevEnergy_nonneg (n + 1) u) _)) _)
            rw [← Real.rpow_mul (unitSobolevEnergy_nonneg n u),
              show (1 / 2 : ℝ) * 2 = 1 by norm_num, Real.rpow_one]
            exact hv0_le (hu_cd.of_le (Nat.cast_le.mpr (by omega)))
          have hnn2 : 0 ≤ unitSobolevEnergy (n + 2) u ^ (1 / 2 : ℝ) :=
            Real.rpow_nonneg (unitSobolevEnergy_nonneg (n + 2) u) _
          have hnn1 : 0 ≤ unitSobolevEnergy (n + 1) u ^ (1 / 2 : ℝ) :=
            Real.rpow_nonneg (unitSobolevEnergy_nonneg (n + 1) u) _
          have hnn0 : 0 ≤ unitSobolevEnergy n u ^ (1 / 2 : ℝ) :=
            Real.rpow_nonneg (unitSobolevEnergy_nonneg n u) _
          rw [unitLpNorm_def, periodicLpNorm_def, periodicBox_one]
          refine (Real.rpow_le_rpow (integral_nonneg fun _ ↦ by positivity)
            (hint_2m.trans hrhs_le) (by positivity)).trans_eq ?_
          rw [Real.mul_rpow (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg hnn0 _),
            ← Real.rpow_mul (by positivity), ← Real.rpow_mul hnn0,
            Real.mul_rpow (by positivity) hnn1, Real.mul_rpow hC₂_pos.le hnn2]
          have he1 : ((m : ℝ) - 1) * (1 / (2 * (m : ℝ))) = w1 := by dsimp [w1]; ring
          have he2 : (2 : ℝ) * (1 / (2 * (m : ℝ))) = w0 := by dsimp [w0]; field_simp
          rw [he1, he2]
        have hl_n2 := Real.rpow_le_rpow (Real.rpow_nonneg (unitSobolevEnergy_nonneg (n + 2) u) _)
          (unitSobolevEnergy_half_le_interp (r := n + 2) (by omega) hN_ge hN2 hu_per hu_cd) hw1_nn
        have hl_n1 := Real.rpow_le_rpow (Real.rpow_nonneg (unitSobolevEnergy_nonneg (n + 1) u) _)
          (unitSobolevEnergy_half_le_interp (r := n + 1) (by omega) (by omega) hN2 hu_per hu_cd)
          hw1_nn
        have hl_n0 := Real.rpow_le_rpow (Real.rpow_nonneg (unitSobolevEnergy_nonneg n u) _)
          (unitSobolevEnergy_half_le_interp (r := n) hn (by omega) hN2 hu_per hu_cd) hw0_nn
        obtain ⟨hθ2a, hθ2b⟩ := hθ_nn (n + 2) (by omega) hN_ge
        obtain ⟨hθ1a, hθ1b⟩ := hθ_nn (n + 1) (by omega) (by omega)
        obtain ⟨hθ0a, hθ0b⟩ := hθ_nn n hn (by omega)
        have hcomb : (unitSobolevEnergy (n + 2) u ^ (1 / 2 : ℝ)) ^ w1 *
              (unitSobolevEnergy (n + 1) u ^ (1 / 2 : ℝ)) ^ w1 *
              (unitSobolevEnergy n u ^ (1 / 2 : ℝ)) ^ w0 ≤ A ^ b * B ^ (1 - b) := by
          refine (mul_le_mul (mul_le_mul hl_n2 hl_n1
              (Real.rpow_nonneg (Real.rpow_nonneg (unitSobolevEnergy_nonneg (n + 1) u) _) _)
              (Real.rpow_nonneg (mul_nonneg (Real.rpow_nonneg hA_nn _) (Real.rpow_nonneg hB_nn _))
                _))
            hl_n0 (Real.rpow_nonneg (Real.rpow_nonneg (unitSobolevEnergy_nonneg n u) _) _)
            (mul_nonneg (Real.rpow_nonneg (mul_nonneg (Real.rpow_nonneg hA_nn _)
              (Real.rpow_nonneg hB_nn _)) _)
              (Real.rpow_nonneg (mul_nonneg (Real.rpow_nonneg hA_nn _)
                (Real.rpow_nonneg hB_nn _)) _))).trans_eq ?_
          rw [Real.mul_rpow (Real.rpow_nonneg hA_nn _) (Real.rpow_nonneg hB_nn _),
            Real.mul_rpow (Real.rpow_nonneg hA_nn _) (Real.rpow_nonneg hB_nn _),
            Real.mul_rpow (Real.rpow_nonneg hA_nn _) (Real.rpow_nonneg hB_nn _),
            ← Real.rpow_mul hA_nn, ← Real.rpow_mul hB_nn,
            ← Real.rpow_mul hA_nn, ← Real.rpow_mul hB_nn,
            ← Real.rpow_mul hA_nn, ← Real.rpow_mul hB_nn]
          let p2 := (((n + 2 : ℕ) : ℝ) - 1) / ((N : ℝ) - 1) * w1
          let q2 := (1 - (((n + 2 : ℕ) : ℝ) - 1) / ((N : ℝ) - 1)) * w1
          let p1 := (((n + 1 : ℕ) : ℝ) - 1) / ((N : ℝ) - 1) * w1
          let q1 := (1 - (((n + 1 : ℕ) : ℝ) - 1) / ((N : ℝ) - 1)) * w1
          let p0 := ((n : ℝ) - 1) / ((N : ℝ) - 1) * w0
          let q0 := (1 - ((n : ℝ) - 1) / ((N : ℝ) - 1)) * w0
          change A ^ p2 * B ^ q2 * (A ^ p1 * B ^ q1) * (A ^ p0 * B ^ q0) = A ^ b * B ^ (1 - b)
          have hrearr : A ^ p2 * B ^ q2 * (A ^ p1 * B ^ q1) * (A ^ p0 * B ^ q0) =
              (A ^ p2 * A ^ p1 * A ^ p0) * (B ^ q2 * B ^ q1 * B ^ q0) := by ring
          rw [hrearr,
            ← Real.rpow_add_of_nonneg hA_nn (mul_nonneg hθ2a hw1_nn) (mul_nonneg hθ1a hw1_nn),
            ← Real.rpow_add_of_nonneg hA_nn (add_nonneg (mul_nonneg hθ2a hw1_nn)
              (mul_nonneg hθ1a hw1_nn)) (mul_nonneg hθ0a hw0_nn),
            ← Real.rpow_add_of_nonneg hB_nn (mul_nonneg hθ2b hw1_nn) (mul_nonneg hθ1b hw1_nn),
            ← Real.rpow_add_of_nonneg hB_nn (add_nonneg (mul_nonneg hθ2b hw1_nn)
              (mul_nonneg hθ1b hw1_nn)) (mul_nonneg hθ0b hw0_nn)]
          have hpb : p2 + p1 + p0 = b := by
            dsimp [p2, p1, p0, w1, w0, b]; push_cast; field_simp; ring
          have hqb : q2 + q1 + q0 = 1 - b := by
            dsimp [q2, q1, q0, w1, w0, b]; push_cast; field_simp; ring
          rw [hpb, hqb]
        have hfin : unitLpNorm (2 * (m : ℝ)) v ≤ C₂ ^ w1 * (A ^ b * B ^ (1 - b)) :=
          hlp_v.trans (by
            rw [mul_assoc, mul_assoc]
            exact mul_le_mul_of_nonneg_left (by simpa only [← mul_assoc] using hcomb)
              (by positivity))
        have hextra : 0 ≤ (1 + C₆ ^ (3 / 4 : ℝ)) * A ^ b * B ^ (1 - b) := by positivity
        change unitLpNorm (2 * (m : ℝ)) v ≤ _ at hfin ⊢
        nlinarith
    calc unitLpNorm (2 * (m : ℝ)) (iteratedGradHSNorm n u)
        ≤ (Fintype.card (Fin n → Fin 3) : ℝ) ^ 2 *
            ∑ _α : Fin n → Fin 3,
              (1 + C₆ ^ (3 / 4 : ℝ) + C₂ ^ (((m : ℝ) - 1) / (2 * (m : ℝ)))) *
                A ^ b * B ^ (1 - b) :=
          hsum_α.trans (mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun α _ ↦ hα_bound α) (by positivity))
      _ = (Fintype.card (Fin n → Fin 3) : ℝ) ^ 3 *
            (1 + C₆ ^ (3 / 4 : ℝ) + C₂ ^ (((m : ℝ) - 1) / (2 * (m : ℝ)))) *
            A ^ b * B ^ (1 - b) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
      _ ≤ C * A ^ b * B ^ (1 - b) := by
          dsimp [C, M_card]
          have : 0 ≤ (1 + C₆ ^ (3 / 4 : ℝ) + C₂ ^ (((m : ℝ) - 1) / (2 * (m : ℝ)))) *
              A ^ b * B ^ (1 - b) := by positivity
          nlinarith

end HigherOrderAgmon

end PeriodicBox
