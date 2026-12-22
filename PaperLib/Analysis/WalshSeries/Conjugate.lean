module

public import PaperLib.Analysis.WalshSeries.GoodLambda
public import PaperLib.Analysis.WalshSeries.RademacherKhintchine

import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-!
# Burkholder–Gundy Square-Function Equivalence and Khintchine Averaging for Conjugate Transforms

Two-sided $L^p$ and Hardy-space equivalences ($0 < p < \infty$) for dyadic martingales and their
conjugate martingale transforms on the Cantor dyadic group
$G = (\mathbb{Z}/2\mathbb{Z})^{\mathbb{N}}$:

1. **Dyadic Burkholder–Gundy square-function equivalence ($0 < p < \infty$)**: layer-cake
   absorption at finite horizon $N$ and monotone horizon passage yielding
   $\alpha_p \|S(F)\|_p \le \|F\|_{H_p} \le \beta_p \|S(F)\|_p$.
2. **Uniform $H_p(G)$ invariance and Khintchine–Hardy averaging**: uniform Hardy quasinorm bounds
   for `DyadicMartingale.conjTransform`, two-sided averaging equivalence for
   $\sup_N \int_G \|\widetilde{F^{(t)}}_N\|_p^p \, d\mu(t)$, and specialized Fejér-mean averaging
   bounds comparing $\int_G \|\sigma_m(\widetilde{F^{(t)}})\|_p^p \, d\mu(t)$ with
   $\|\mathrm{regular}(\sigma_m F)\|_{H_p}^p$.

## Main declarations

* `MeasureTheory.dyadicBurkholderLowerConst`, `MeasureTheory.dyadicBurkholderUpperConst`,
  `MeasureTheory.DyadicMartingale.hardyENNorm_ge_eLpNorm_quadVar`,
  `MeasureTheory.DyadicMartingale.hardyENNorm_le_eLpNorm_quadVar`,
  `MeasureTheory.DyadicMartingale.memHardy_iff_eLpNorm_quadVar_lt_top`,
  `MeasureTheory.DyadicMartingale.exists_dyadic_burkholder_gundy`.
* `MeasureTheory.DyadicMartingale.hardyENNorm_conjTransform_le`,
  `MeasureTheory.DyadicMartingale.le_hardyENNorm_conjTransform`,
  `MeasureTheory.DyadicMartingale.memHardy_conjTransform_iff`,
  `MeasureTheory.DyadicMartingale.iSup_lintegral_eLpNorm_conjTransform_bounds`,
  `MeasureTheory.DyadicMartingale.exists_burkholder_khintchine_conjTransform`,
  `MeasureTheory.DyadicMartingale.exists_conjTransform_fejerMean_equiv`,
  `MeasureTheory.DyadicMartingale.exists_integral_conjTransform_fejerMean_equiv`.

## References

* George Tephnadze, *Strong convergence theorems of Walsh-Fej\'er means*, arXiv:1410.7636 (2014)
  (source licensed under CC-PDDC).
-/

public section

open Filter Finset Function MeasureTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace MeasureTheory

/-! ### 1. Layer-Cake Helpers and Dyadic Burkholder–Gundy Constants ($0 < p < \infty$) -/

private lemma le_of_rpow_le_rpow {a b : ℝ≥0∞} {p : ℝ} (hp : 0 < p) (h : a ^ p ≤ b ^ p) :
    a ≤ b := by
  have h1 := ENNReal.rpow_le_rpow h (one_div_nonneg.mpr hp.le)
  rwa [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one,
    ENNReal.rpow_one] at h1

private lemma eLpNorm_rpow_eq_lintegral {g : CantorGroup → ℝ} (hg : Measurable g)
    {p : ℝ} (hp : 0 < p) :
    eLpNorm g (ENNReal.ofReal p) cantorMeasure ^ p = ∫⁻ t, ‖g t‖ₑ ^ p ∂cantorMeasure := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp).ne'
    ENNReal.ofReal_ne_top hg.aestronglyMeasurable, ENNReal.toReal_ofReal hp.le,
    ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one]

private lemma eLpNorm_rpow_eq_lintegral_ofReal {g : CantorGroup → ℝ} (hg : Measurable g)
    (hnn : ∀ t, 0 ≤ g t) {p : ℝ} (hp : 0 < p) :
    eLpNorm g (ENNReal.ofReal p) cantorMeasure ^ p =
      ∫⁻ t, ENNReal.ofReal ((g t) ^ p) ∂cantorMeasure := by
  rw [eLpNorm_rpow_eq_lintegral hg hp]; refine lintegral_congr fun t ↦ ?_
  rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hnn t), ENNReal.ofReal_rpow_of_nonneg (hnn t) hp.le]

private lemma eLpNorm_ennreal_rpow_eq_lintegral {G : CantorGroup → ℝ≥0∞} (hG : Measurable G)
    {p : ℝ} (hp : 0 < p) :
    eLpNorm G (ENNReal.ofReal p) cantorMeasure ^ p = ∫⁻ x, G x ^ p ∂cantorMeasure := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp).ne'
    ENNReal.ofReal_ne_top hG.aestronglyMeasurable, ENNReal.toReal_ofReal hp.le,
    ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one]; rfl

/-- Explicit lower Burkholder–Gundy constant comparing $\|S(F)\|_p$ with $\|F\|_{H_p}$
via the layer-cake good-$\lambda$ absorption at $\gamma = 2$. -/
noncomputable def dyadicBurkholderLowerConst (p : ℝ) : ℝ :=
  (1 / (2 * (2 : ℝ) ^ (p + 2))) ^ (1 / p) *
    (min ((1 : ℝ) / 2) ((3 : ℝ) / (8 * (2 : ℝ) ^ p)) ^ (1 / 2 : ℝ))

/-- Definitional formula for `dyadicBurkholderLowerConst`. -/
theorem dyadicBurkholderLowerConst_def (p : ℝ) :
    dyadicBurkholderLowerConst p =
      (1 / (2 * (2 : ℝ) ^ (p + 2))) ^ (1 / p) *
        (min ((1 : ℝ) / 2) ((3 : ℝ) / (8 * (2 : ℝ) ^ p)) ^ (1 / 2 : ℝ)) := by rfl

/-- Strict positivity of `dyadicBurkholderLowerConst p` for $p \in \mathbb{R}$. -/
theorem dyadicBurkholderLowerConst_pos (p : ℝ) : 0 < dyadicBurkholderLowerConst p := by
  rw [dyadicBurkholderLowerConst_def]; positivity

/-- Explicit upper Burkholder–Gundy constant bounding $\|F\|_{H_p}$ by $\|S(F)\|_p$
via the layer-cake good-$\lambda$ absorption at $\gamma = 2$. -/
noncomputable def dyadicBurkholderUpperConst (p : ℝ) : ℝ :=
  2 * (2 : ℝ) ^ (1 / p) /
    (1 / (2 : ℝ) ^ ((p + 1) / 2) / (1 + (1 / (2 : ℝ) ^ ((p + 1) / 2))))

/-- Definitional formula for `dyadicBurkholderUpperConst`. -/
theorem dyadicBurkholderUpperConst_def (p : ℝ) :
    dyadicBurkholderUpperConst p =
      2 * (2 : ℝ) ^ (1 / p) /
        (1 / (2 : ℝ) ^ ((p + 1) / 2) / (1 + (1 / (2 : ℝ) ^ ((p + 1) / 2)))) := by rfl

/-- Strict positivity of `dyadicBurkholderUpperConst p` for $p \in \mathbb{R}$. -/
theorem dyadicBurkholderUpperConst_pos (p : ℝ) : 0 < dyadicBurkholderUpperConst p := by
  rw [dyadicBurkholderUpperConst_def]; positivity

/-- Ordering `dyadicBurkholderLowerConst p ≤ dyadicBurkholderUpperConst p` for $0 < p$. -/
theorem dyadicBurkholderLowerConst_le_upperConst {p : ℝ} (hp : 0 < p) :
    dyadicBurkholderLowerConst p ≤ dyadicBurkholderUpperConst p := by
  rw [dyadicBurkholderLowerConst_def, dyadicBurkholderUpperConst_def]
  have h1 : (1 / (2 * (2 : ℝ) ^ (p + 2))) ^ (1 / p) ≤ 1 := by
    refine Real.rpow_le_one (by positivity) ?_ (by positivity)
    rw [div_le_one (by positivity)]
    have : (1 : ℝ) ≤ (2 : ℝ) ^ (p + 2) := Real.one_le_rpow one_le_two (by linarith)
    linarith
  have h2 : min ((1 : ℝ) / 2) ((3 : ℝ) / (8 * (2 : ℝ) ^ p)) ^ (1 / 2 : ℝ) ≤ 1 := by
    refine Real.rpow_le_one (by positivity) ?_ (by positivity)
    exact (min_le_left _ _).trans (by norm_num)
  have hleft : (1 / (2 * (2 : ℝ) ^ (p + 2))) ^ (1 / p) *
      (min ((1 : ℝ) / 2) ((3 : ℝ) / (8 * (2 : ℝ) ^ p)) ^ (1 / 2 : ℝ)) ≤ 1 :=
    (mul_le_mul_of_nonneg_left h2 (by positivity)).trans (by linarith)
  have hden : 1 / (2 : ℝ) ^ ((p + 1) / 2) / (1 + 1 / (2 : ℝ) ^ ((p + 1) / 2)) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith [show 0 < 1 / (2 : ℝ) ^ ((p + 1) / 2) by positivity]
  have hright : 1 ≤ 2 * (2 : ℝ) ^ (1 / p) /
      (1 / (2 : ℝ) ^ ((p + 1) / 2) / (1 + 1 / (2 : ℝ) ^ ((p + 1) / 2))) := by
    rw [le_div_iff₀ (by positivity), one_mul]
    have h2p : (1 : ℝ) ≤ (2 : ℝ) ^ (1 / p) := Real.one_le_rpow one_le_two (by positivity)
    linarith
  exact hleft.trans hright

private lemma lintegral_Ioi_rpow_eq_layercake {f : CantorGroup → ℝ} (hf : Measurable f)
    (hnn : ∀ x, 0 ≤ f x) {p : ℝ} (hp : 0 < p) :
    ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (p * t ^ (p - 1)) *
        cantorMeasure {x | t < f x} ∂volume =
      ∫⁻ x, ENNReal.ofReal (f x ^ p) ∂cantorMeasure := by
  have h := lintegral_rpow_eq_lintegral_meas_lt_mul (μ := cantorMeasure) (f := f)
    (Eventually.of_forall hnn) hf.aemeasurable hp
  have hmeas_c : Measurable fun t : ℝ ↦ cantorMeasure {a | t < f a} :=
    Antitone.measurable fun a b hab ↦ measure_mono fun x hx ↦ lt_of_le_of_lt hab hx
  have hmeas_in : Measurable fun t : ℝ ↦
      cantorMeasure {a | t < f a} * ENNReal.ofReal (t ^ (p - 1)) :=
    hmeas_c.mul (measurable_id.pow_const (p - 1)).ennreal_ofReal
  have hrew : (∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (p * t ^ (p - 1)) *
      cantorMeasure {x | t < f x} ∂volume) =
      ENNReal.ofReal p * ∫⁻ t in Set.Ioi (0 : ℝ),
        cantorMeasure {a | t < f a} * ENNReal.ofReal (t ^ (p - 1)) ∂volume := by
    rw [← lintegral_const_mul (ENNReal.ofReal p) hmeas_in]
    refine setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    rw [ENNReal.ofReal_mul hp.le]; ring
  exact hrew.trans h.symm

private lemma lintegral_Ioi_mul_scale {g : ℝ → ℝ≥0∞} (hg : Measurable g) {c p : ℝ} (hc : 0 < c) :
    ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (p * t ^ (p - 1)) * g (c * t) ∂volume =
      ENNReal.ofReal (c ^ (-p)) *
        ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (p * s ^ (p - 1)) * g s ∂volume := by
  have hmap := Real.smul_map_volume_mul_left hc.ne'
  rw [abs_of_pos hc] at hmap
  have hmeas_integrand : Measurable fun s ↦ ENNReal.ofReal (p * s ^ (p - 1)) * g s :=
    (measurable_const.mul (measurable_id.pow_const (p - 1))).ennreal_ofReal.mul hg
  have hpre : (c * ·) ⁻¹' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
    ext t; simp [Set.mem_preimage, Set.mem_Ioi, mul_pos_iff_of_pos_left hc]
  calc ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (p * t ^ (p - 1)) * g (c * t) ∂volume
      = ∫⁻ t in (c * ·) ⁻¹' Set.Ioi 0,
          ENNReal.ofReal (p * (c⁻¹ * (c * t)) ^ (p - 1)) * g (c * t) ∂volume := by
          rw [hpre]
          refine setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
          rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
    _ = ∫⁻ t in (c * ·) ⁻¹' Set.Ioi 0,
          (ENNReal.ofReal (c ^ (1 - p)) * (ENNReal.ofReal (p * (c * t) ^ (p - 1)) * g (c * t)))
          ∂volume := by
          rw [hpre]
          refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
          have hct_pos : 0 < c * t := mul_pos hc ht
          have hpow : (c⁻¹ * (c * t)) ^ (p - 1) = c ^ (1 - p) * (c * t) ^ (p - 1) := by
            rw [Real.mul_rpow (inv_nonneg.mpr hc.le) hct_pos.le, Real.inv_rpow hc.le,
              ← Real.rpow_neg hc.le, neg_sub]
          rw [hpow]
          have h1 : p * (c ^ (1 - p) * (c * t) ^ (p - 1)) =
              c ^ (1 - p) * (p * (c * t) ^ (p - 1)) := by ring
          rw [h1]
          rcases le_or_gt 0 p with hp_nn | hp_neg
          · rw [ENNReal.ofReal_mul (Real.rpow_nonneg hc.le _), mul_assoc]
          · simp [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hp_neg.le
              (Real.rpow_nonneg hct_pos.le _)),
              ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg hc.le _)
              (mul_nonpos_of_nonpos_of_nonneg hp_neg.le (Real.rpow_nonneg hct_pos.le _)))]
    _ = ENNReal.ofReal (c ^ (1 - p)) *
          ∫⁻ t in (c * ·) ⁻¹' Set.Ioi 0,
            ENNReal.ofReal (p * (c * t) ^ (p - 1)) * g (c * t) ∂volume := by
          exact lintegral_const_mul _ ((measurable_const.mul ((measurable_const_mul c).pow_const
            (p - 1))).ennreal_ofReal.mul (hg.comp (measurable_const_mul c)))
    _ = ENNReal.ofReal (c ^ (1 - p)) *
          ∫⁻ s in Set.Ioi 0, ENNReal.ofReal (p * s ^ (p - 1)) * g s
            ∂(Measure.map (c * ·) volume) := by
          rw [← setLIntegral_map measurableSet_Ioi hmeas_integrand (measurable_const_mul c)]
    _ = ENNReal.ofReal (c ^ (1 - p)) * (ENNReal.ofReal c)⁻¹ *
          ∫⁻ s in Set.Ioi 0, ENNReal.ofReal (p * s ^ (p - 1)) * g s ∂volume := by
          have hinv : (ENNReal.ofReal c)⁻¹ * ENNReal.ofReal c = 1 :=
            ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hc).ne' ENNReal.ofReal_ne_top
          conv_rhs =>
            rw [← hmap, setLIntegral_smul_measure, smul_eq_mul,
              mul_assoc (ENNReal.ofReal (c ^ (1 - p))), ← mul_assoc (ENNReal.ofReal c)⁻¹,
              hinv, one_mul]
    _ = ENNReal.ofReal (c ^ (-p)) *
          ∫⁻ s in Set.Ioi 0, ENNReal.ofReal (p * s ^ (p - 1)) * g s ∂volume := by
          congr 1
          rw [← ENNReal.ofReal_inv_of_pos hc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hc.le _),
            ← Real.rpow_neg_one, ← Real.rpow_add hc]
          congr 2; ring

namespace DyadicMartingale

private lemma eLpNorm_maximalFunN_lt_top (p : ℝ) (N : ℕ) (F : DyadicMartingale) :
    eLpNorm (F.maximalFunN N) (ENNReal.ofReal p) cantorMeasure < ⊤ := by
  have h1 : ∀ x, |F.maximalFunN N x| ≤ ∑ n ∈ Finset.range (N + 1), |F n x| := fun x ↦ by
    rw [abs_of_nonneg (F.maximalFunN_nonneg N x), maximalFunN_def]
    exact Finset.sup'_le _ _ fun n hn ↦
      Finset.single_le_sum (f := fun k ↦ |F k x|) (fun _ _ ↦ abs_nonneg _) hn
  have hbdd : ∃ C : ℝ, ∀ x, ‖F.maximalFunN N x‖ ≤ C := by
    choose C hC using fun n : Fin N.succ ↦ exists_abs_le_of_measurable_dyadicMeasurableSpace
      (F.measurable_dyadic n)
    refine ⟨∑ n : Fin N.succ, C n, fun x ↦ ?_⟩
    rw [Real.norm_eq_abs]
    refine (h1 x).trans ?_
    rw [Finset.sum_range (fun n ↦ |F n x|)]
    exact Finset.sum_le_sum fun n _ ↦ (hC n).2 x
  rcases hbdd with ⟨C, hC⟩
  exact (eLpNorm_le_of_ae_bound (F.measurable_maximalFunN N).aestronglyMeasurable
    (Eventually.of_forall hC)).trans_lt (by simp [measure_univ])

private lemma eLpNorm_quadVarN_lt_top (p : ℝ) (N : ℕ) (F : DyadicMartingale) :
    eLpNorm (F.quadVarN N) (ENNReal.ofReal p) cantorMeasure < ⊤ := by
  have h1 : ∀ x, |F.quadVarN N x| ≤ ∑ n ∈ Finset.range (N + 1), |F.diff n x| := fun x ↦ by
    rw [abs_of_nonneg (F.quadVarN_nonneg N x), quadVarN_def]
    calc Real.sqrt (∑ n ∈ Finset.range (N + 1), (F.diff n x) ^ 2)
        ≤ Real.sqrt ((∑ n ∈ Finset.range (N + 1), |F.diff n x|) ^ 2) := by
          refine Real.sqrt_le_sqrt ?_
          have hsq : ∑ n ∈ Finset.range (N + 1), (F.diff n x) ^ 2 =
              ∑ n ∈ Finset.range (N + 1), |F.diff n x| ^ 2 :=
            Finset.sum_congr rfl fun n _ ↦ (sq_abs (F.diff n x)).symm
          rw [hsq]
          exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ abs_nonneg _
      _ = ∑ n ∈ Finset.range (N + 1), |F.diff n x| :=
          Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  have hbdd : ∃ C : ℝ, ∀ x, ‖F.quadVarN N x‖ ≤ C := by
    choose C hC using fun n : Fin N.succ ↦ exists_abs_le_of_measurable_dyadicMeasurableSpace
      (F.measurable_dyadicMeasurableSpace_diff n)
    refine ⟨∑ n : Fin N.succ, C n, fun x ↦ ?_⟩
    rw [Real.norm_eq_abs]
    refine (h1 x).trans ?_
    rw [Finset.sum_range (fun n ↦ |F.diff n x|)]
    exact Finset.sum_le_sum fun n _ ↦ (hC n).2 x
  rcases hbdd with ⟨C, hC⟩
  exact (eLpNorm_le_of_ae_bound (F.measurable_quadVarN N).aestronglyMeasurable
    (Eventually.of_forall hC)).trans_lt (by simp [measure_univ])

private lemma eLpNorm_maximalFunN_le_const_mul_quadVarN {p : ℝ} (hp : 0 < p) (N : ℕ)
    (F : DyadicMartingale) :
    eLpNorm (F.maximalFunN N) (ENNReal.ofReal p) cantorMeasure ≤
      ENNReal.ofReal (dyadicBurkholderUpperConst p) *
        eLpNorm (F.quadVarN N) (ENNReal.ofReal p) cantorMeasure := by
  let δ : ℝ := (1 / (2 : ℝ) ^ ((p + 1) / 2)) / (1 + (1 / (2 : ℝ) ^ ((p + 1) / 2)))
  have hδ0 : 0 < δ := by positivity
  have hδ_lt_half : δ < 1 / 2 := by
    let u : ℝ := 1 / (2 : ℝ) ^ ((p + 1) / 2)
    have hu : u < 1 := by
      rw [div_lt_one (by positivity)]
      exact Real.one_lt_rpow one_lt_two (by linarith)
    change u / (1 + u) < 1 / 2
    rw [div_lt_div_iff₀ (by positivity) zero_lt_two]
    linarith
  have hδ_min : δ < min 1 ((2 - 1 : ℝ) / 2) := by
    rw [show (2 - 1 : ℝ) / 2 = 1 / 2 by norm_num]
    exact lt_min (hδ_lt_half.trans (by norm_num)) hδ_lt_half
  have hcoeff_le : (δ / (2 - 1 - δ)) ^ 2 ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ (-p) := by
    have hdiv_eq : δ / (2 - 1 - δ) = 1 / (2 : ℝ) ^ ((p + 1) / 2) := by
      let u : ℝ := 1 / (2 : ℝ) ^ ((p + 1) / 2)
      have hu_pos : 0 < 1 + u := by positivity
      change (u / (1 + u)) / (2 - 1 - u / (1 + u)) = u
      field_simp; ring
    rw [hdiv_eq, one_div_pow, ← Real.rpow_natCast ((2 : ℝ) ^ ((p + 1) / 2)) 2,
      ← Real.rpow_mul zero_le_two, show ((p + 1) / 2) * ((2 : ℕ) : ℝ) = p + 1 by norm_num,
      Real.rpow_add zero_lt_two, Real.rpow_one, Real.rpow_neg zero_le_two]
    have h2p_pos : (2 : ℝ) ^ p ≠ 0 := (Real.rpow_pos_of_pos zero_lt_two p).ne'
    field_simp
    norm_num
  let gmax : ℝ → ℝ≥0∞ := fun t ↦ cantorMeasure {x | t < F.maximalFunN N x}
  let gquad : ℝ → ℝ≥0∞ := fun t ↦ cantorMeasure {x | t < F.quadVarN N x}
  have hgmax_meas : Measurable gmax :=
    (Antitone.measurable fun a b hab ↦ measure_mono fun x hx ↦ lt_of_le_of_lt hab hx)
  have hgquad_meas : Measurable gquad :=
    (Antitone.measurable fun a b hab ↦ measure_mono fun x hx ↦ lt_of_le_of_lt hab hx)
  have hpt : ∀ t ∈ Set.Ioi (0 : ℝ),
      cantorMeasure {x | 2 * t < F.maximalFunN N x} ≤
        ENNReal.ofReal ((1 / 2 : ℝ) * (2 : ℝ) ^ (-p)) * cantorMeasure {x | t < F.maximalFunN N x} +
          cantorMeasure {x | δ * t < F.quadVarN N x} := fun t ht ↦ by
    have hsplit : {x | 2 * t < F.maximalFunN N x} ⊆
        {x | 2 * t < F.maximalFunN N x ∧ F.quadVarN N x ≤ δ * t} ∪
          {x | δ * t < F.quadVarN N x} := fun x hx ↦ by
      by_cases hq : F.quadVarN N x ≤ δ * t
      · exact Or.inl ⟨hx, hq⟩
      · exact Or.inr (not_le.mp hq)
    have h1 := (measure_mono (μ := cantorMeasure) hsplit).trans (measure_union_le _ _)
    have hgood := F.cantorMeasure_real_maximalFunN_goodLambda N one_lt_two hδ0 hδ_min ht
    have hgood_enn : cantorMeasure {x | 2 * t < F.maximalFunN N x ∧ F.quadVarN N x ≤ δ * t} ≤
        ENNReal.ofReal ((1 / 2 : ℝ) * (2 : ℝ) ^ (-p)) *
          cantorMeasure {x | t < F.maximalFunN N x} := by
      rw [← ofReal_measureReal (measure_ne_top cantorMeasure _),
        ← ofReal_measureReal (measure_ne_top cantorMeasure _),
        ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (hgood.trans
        (mul_le_mul_of_nonneg_right hcoeff_le measureReal_nonneg))
    exact h1.trans (add_le_add hgood_enn le_rfl)
  have hint_pt : (∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (p * t ^ (p - 1)) *
      cantorMeasure {x | 2 * t < F.maximalFunN N x} ∂volume) ≤
      ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (p * t ^ (p - 1)) *
        (ENNReal.ofReal ((1 / 2 : ℝ) * (2 : ℝ) ^ (-p)) * cantorMeasure {x | t < F.maximalFunN N x} +
          cantorMeasure {x | δ * t < F.quadVarN N x}) ∂volume :=
    setLIntegral_mono' measurableSet_Ioi fun t ht ↦ mul_le_mul_of_nonneg_left (hpt t ht) zero_le
  have h_lhs : ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (p * t ^ (p - 1)) *
      cantorMeasure {x | 2 * t < F.maximalFunN N x} ∂volume =
      ENNReal.ofReal ((2 : ℝ) ^ (-p)) *
        eLpNorm (F.maximalFunN N) (ENNReal.ofReal p) cantorMeasure ^ p := by
    rw [lintegral_Ioi_mul_scale hgmax_meas zero_lt_two,
      lintegral_Ioi_rpow_eq_layercake (F.measurable_maximalFunN N) (F.maximalFunN_nonneg N) hp,
      eLpNorm_rpow_eq_lintegral_ofReal (F.measurable_maximalFunN N) (F.maximalFunN_nonneg N) hp]
  have h_rhs1 : ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (p * t ^ (p - 1)) *
      (ENNReal.ofReal ((1 / 2 : ℝ) * (2 : ℝ) ^ (-p)) * cantorMeasure {x | t < F.maximalFunN N x})
      ∂volume =
      ENNReal.ofReal ((1 / 2 : ℝ) * (2 : ℝ) ^ (-p)) *
        eLpNorm (F.maximalFunN N) (ENNReal.ofReal p) cantorMeasure ^ p := by
    have hrew : (∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (p * t ^ (p - 1)) *
        (ENNReal.ofReal ((1 / 2 : ℝ) * (2 : ℝ) ^ (-p)) *
          cantorMeasure {x | t < F.maximalFunN N x}) ∂volume) =
        ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal ((1 / 2 : ℝ) * (2 : ℝ) ^ (-p)) *
          (ENNReal.ofReal (p * t ^ (p - 1)) *
            cantorMeasure {x | t < F.maximalFunN N x}) ∂volume :=
      setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by ring
    have hmeas_inner : Measurable fun t : ℝ ↦
        ENNReal.ofReal (p * t ^ (p - 1)) * cantorMeasure {x | t < F.maximalFunN N x} :=
      ((measurable_const.mul (measurable_id.pow_const (p - 1))).ennreal_ofReal).mul hgmax_meas
    rw [hrew, lintegral_const_mul _ hmeas_inner,
      lintegral_Ioi_rpow_eq_layercake (F.measurable_maximalFunN N) (F.maximalFunN_nonneg N) hp,
      eLpNorm_rpow_eq_lintegral_ofReal (F.measurable_maximalFunN N) (F.maximalFunN_nonneg N) hp]
  have h_rhs2 : ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (p * t ^ (p - 1)) *
      cantorMeasure {x | δ * t < F.quadVarN N x} ∂volume =
      ENNReal.ofReal (δ ^ (-p)) *
        eLpNorm (F.quadVarN N) (ENNReal.ofReal p) cantorMeasure ^ p := by
    rw [lintegral_Ioi_mul_scale hgquad_meas hδ0,
      lintegral_Ioi_rpow_eq_layercake (F.measurable_quadVarN N) (F.quadVarN_nonneg N) hp,
      eLpNorm_rpow_eq_lintegral_ofReal (F.measurable_quadVarN N) (F.quadVarN_nonneg N) hp]
  have h_add : ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (p * t ^ (p - 1)) *
      (ENNReal.ofReal ((1 / 2 : ℝ) * (2 : ℝ) ^ (-p)) * cantorMeasure {x | t < F.maximalFunN N x} +
        cantorMeasure {x | δ * t < F.quadVarN N x}) ∂volume =
      ENNReal.ofReal ((1 / 2 : ℝ) * (2 : ℝ) ^ (-p)) *
          eLpNorm (F.maximalFunN N) (ENNReal.ofReal p) cantorMeasure ^ p +
        ENNReal.ofReal (δ ^ (-p)) *
          eLpNorm (F.quadVarN N) (ENNReal.ofReal p) cantorMeasure ^ p := by
    have hmul_add : (∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (p * t ^ (p - 1)) *
        (ENNReal.ofReal ((1 / 2 : ℝ) * (2 : ℝ) ^ (-p)) *
          cantorMeasure {x | t < F.maximalFunN N x} +
          cantorMeasure {x | δ * t < F.quadVarN N x}) ∂volume) =
        ∫⁻ t in Set.Ioi (0 : ℝ),
          (ENNReal.ofReal (p * t ^ (p - 1)) *
            (ENNReal.ofReal ((1 / 2 : ℝ) * (2 : ℝ) ^ (-p)) *
              cantorMeasure {x | t < F.maximalFunN N x}) +
          ENNReal.ofReal (p * t ^ (p - 1)) * cantorMeasure {x | δ * t < F.quadVarN N x})
          ∂volume :=
      setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by rw [mul_add]
    have hmeas_1 : Measurable fun t : ℝ ↦
        ENNReal.ofReal (p * t ^ (p - 1)) *
          (ENNReal.ofReal ((1 / 2 : ℝ) * (2 : ℝ) ^ (-p)) *
            cantorMeasure {x | t < F.maximalFunN N x}) :=
      ((measurable_const.mul (measurable_id.pow_const (p - 1))).ennreal_ofReal).mul
        (measurable_const.mul hgmax_meas)
    rw [hmul_add, lintegral_add_left hmeas_1, h_rhs1, h_rhs2]
  rw [h_lhs, h_add] at hint_pt
  have hfin : ENNReal.ofReal ((1 / 2 : ℝ) * (2 : ℝ) ^ (-p)) *
      eLpNorm (F.maximalFunN N) (ENNReal.ofReal p) cantorMeasure ^ p ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.rpow_lt_top_of_nonneg hp.le (F.eLpNorm_maximalFunN_lt_top p N).ne).ne
  have hsplit_2 : ENNReal.ofReal ((2 : ℝ) ^ (-p)) *
      eLpNorm (F.maximalFunN N) (ENNReal.ofReal p) cantorMeasure ^ p =
      ENNReal.ofReal ((1 / 2 : ℝ) * (2 : ℝ) ^ (-p)) *
          eLpNorm (F.maximalFunN N) (ENNReal.ofReal p) cantorMeasure ^ p +
        ENNReal.ofReal ((1 / 2 : ℝ) * (2 : ℝ) ^ (-p)) *
          eLpNorm (F.maximalFunN N) (ENNReal.ofReal p) cantorMeasure ^ p := by
    rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 2; ring
  rw [hsplit_2, ENNReal.add_le_add_iff_left hfin] at hint_pt
  refine le_of_rpow_le_rpow hp ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le,
    ENNReal.ofReal_rpow_of_pos (dyadicBurkholderUpperConst_pos p)]
  have hmul_inv : ENNReal.ofReal (2 * (2 : ℝ) ^ p) *
      (ENNReal.ofReal ((1 / 2 : ℝ) * (2 : ℝ) ^ (-p)) *
        eLpNorm (F.maximalFunN N) (ENNReal.ofReal p) cantorMeasure ^ p) =
      eLpNorm (F.maximalFunN N) (ENNReal.ofReal p) cantorMeasure ^ p := by
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    have : (2 * (2 : ℝ) ^ p) * ((1 / 2 : ℝ) * (2 : ℝ) ^ (-p)) = 1 := by
      rw [Real.rpow_neg zero_le_two]; field_simp
    rw [this, ENNReal.ofReal_one, one_mul]
  rw [← hmul_inv]
  refine (mul_le_mul_of_nonneg_left hint_pt zero_le).trans_eq ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  rw [dyadicBurkholderUpperConst_def]
  have h1p : ((2 : ℝ) ^ (1 / p)) ^ p = 2 := by
    rw [← Real.rpow_mul zero_le_two, one_div_mul_cancel hp.ne', Real.rpow_one]
  have h2p : (2 * (2 : ℝ) ^ (1 / p) / δ) ^ p = (2 * (2 : ℝ) ^ p) * δ ^ (-p) := by
    rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (inv_nonneg.mpr hδ0.le),
      Real.mul_rpow zero_le_two (by positivity), h1p, Real.inv_rpow hδ0.le, ← Real.rpow_neg hδ0.le]
    ring
  exact h2p.symm

private lemma eLpNorm_quadVarN_le_const_mul_maximalFunN {p : ℝ} (hp : 0 < p) (N : ℕ)
    (F : DyadicMartingale) :
    ENNReal.ofReal (dyadicBurkholderLowerConst p) *
        eLpNorm (F.quadVarN N) (ENNReal.ofReal p) cantorMeasure ≤
      eLpNorm (F.maximalFunN N) (ENNReal.ofReal p) cantorMeasure := by
  let δ : ℝ := (min ((1 : ℝ) / 2) ((3 : ℝ) / (8 * (2 : ℝ) ^ p))) ^ (1 / 2 : ℝ)
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ < 1 := by
    refine Real.rpow_lt_one (by positivity) ?_ (by positivity)
    exact (min_le_left _ _).trans_lt (by norm_num)
  have hcoeff_le : 4 * δ ^ 2 / 3 ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ (-p) := by
    have hsq : δ ^ 2 = min ((1 : ℝ) / 2) ((3 : ℝ) / (8 * (2 : ℝ) ^ p)) := by
      dsimp [δ]
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity),
        show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, Real.rpow_one]
    rw [hsq]
    have hle : min ((1 : ℝ) / 2) ((3 : ℝ) / (8 * (2 : ℝ) ^ p)) ≤ (3 : ℝ) / (8 * (2 : ℝ) ^ p) :=
      min_le_right _ _
    have hmul := mul_le_mul_of_nonneg_left hle (by norm_num : (0 : ℝ) ≤ 4 / 3)
    refine (by linarith : 4 * min ((1 : ℝ) / 2) ((3 : ℝ) / (8 * (2 : ℝ) ^ p)) / 3 ≤
      4 / 3 * ((3 : ℝ) / (8 * (2 : ℝ) ^ p))).trans_eq ?_
    rw [Real.rpow_neg zero_le_two]
    have h2p_pos : (2 : ℝ) ^ p ≠ 0 := (Real.rpow_pos_of_pos zero_lt_two p).ne'
    field_simp
    norm_num
  let gquad : ℝ → ℝ≥0∞ := fun t ↦ cantorMeasure {x | t < F.quadVarN N x}
  let gmax : ℝ → ℝ≥0∞ := fun t ↦ cantorMeasure {x | t < F.maximalFunN N x}
  have hgquad_meas : Measurable gquad :=
    (Antitone.measurable fun a b hab ↦ measure_mono fun x hx ↦ lt_of_le_of_lt hab hx)
  have hgmax_meas : Measurable gmax :=
    (Antitone.measurable fun a b hab ↦ measure_mono fun x hx ↦ lt_of_le_of_lt hab hx)
  have hpt : ∀ t ∈ Set.Ioi (0 : ℝ),
      cantorMeasure {x | 2 * t < F.quadVarN N x} ≤
        ENNReal.ofReal ((1 / 2 : ℝ) * (2 : ℝ) ^ (-p)) * cantorMeasure {x | t < F.quadVarN N x} +
          2 * cantorMeasure {x | δ * t < F.maximalFunN N x} := fun t ht ↦ by
    have hgood := F.cantorMeasure_real_quadVarN_two_mul_goodLambda N hδ0 hδ1 ht
    rw [← ofReal_measureReal (measure_ne_top cantorMeasure _),
      ← ofReal_measureReal (measure_ne_top cantorMeasure _),
      ← ofReal_measureReal (measure_ne_top cantorMeasure _),
      ← ENNReal.ofReal_mul (by positivity),
      show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
      ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal (hgood.trans ?_)
    gcongr
  have hint_pt : (∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (p * t ^ (p - 1)) *
      cantorMeasure {x | 2 * t < F.quadVarN N x} ∂volume) ≤
      ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (p * t ^ (p - 1)) *
        (ENNReal.ofReal ((1 / 2 : ℝ) * (2 : ℝ) ^ (-p)) * cantorMeasure {x | t < F.quadVarN N x} +
          2 * cantorMeasure {x | δ * t < F.maximalFunN N x}) ∂volume :=
    setLIntegral_mono' measurableSet_Ioi fun t ht ↦ mul_le_mul_of_nonneg_left (hpt t ht) zero_le
  have h_lhs : ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (p * t ^ (p - 1)) *
      cantorMeasure {x | 2 * t < F.quadVarN N x} ∂volume =
      ENNReal.ofReal ((2 : ℝ) ^ (-p)) *
        eLpNorm (F.quadVarN N) (ENNReal.ofReal p) cantorMeasure ^ p := by
    rw [lintegral_Ioi_mul_scale hgquad_meas zero_lt_two,
      lintegral_Ioi_rpow_eq_layercake (F.measurable_quadVarN N) (F.quadVarN_nonneg N) hp,
      eLpNorm_rpow_eq_lintegral_ofReal (F.measurable_quadVarN N) (F.quadVarN_nonneg N) hp]
  have h_rhs1 : ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (p * t ^ (p - 1)) *
      (ENNReal.ofReal ((1 / 2 : ℝ) * (2 : ℝ) ^ (-p)) * cantorMeasure {x | t < F.quadVarN N x})
      ∂volume =
      ENNReal.ofReal ((1 / 2 : ℝ) * (2 : ℝ) ^ (-p)) *
        eLpNorm (F.quadVarN N) (ENNReal.ofReal p) cantorMeasure ^ p := by
    have hrew : (∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (p * t ^ (p - 1)) *
        (ENNReal.ofReal ((1 / 2 : ℝ) * (2 : ℝ) ^ (-p)) *
          cantorMeasure {x | t < F.quadVarN N x}) ∂volume) =
        ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal ((1 / 2 : ℝ) * (2 : ℝ) ^ (-p)) *
          (ENNReal.ofReal (p * t ^ (p - 1)) * cantorMeasure {x | t < F.quadVarN N x}) ∂volume :=
      setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by ring
    have hmeas_inner : Measurable fun t : ℝ ↦
        ENNReal.ofReal (p * t ^ (p - 1)) * cantorMeasure {x | t < F.quadVarN N x} :=
      ((measurable_const.mul (measurable_id.pow_const (p - 1))).ennreal_ofReal).mul hgquad_meas
    rw [hrew, lintegral_const_mul _ hmeas_inner,
      lintegral_Ioi_rpow_eq_layercake (F.measurable_quadVarN N) (F.quadVarN_nonneg N) hp,
      eLpNorm_rpow_eq_lintegral_ofReal (F.measurable_quadVarN N) (F.quadVarN_nonneg N) hp]
  have h_rhs2 : ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (p * t ^ (p - 1)) *
      (2 * cantorMeasure {x | δ * t < F.maximalFunN N x}) ∂volume =
      2 * ENNReal.ofReal (δ ^ (-p)) *
        eLpNorm (F.maximalFunN N) (ENNReal.ofReal p) cantorMeasure ^ p := by
    have hrew : (∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (p * t ^ (p - 1)) *
        (2 * cantorMeasure {x | δ * t < F.maximalFunN N x}) ∂volume) =
        ∫⁻ t in Set.Ioi (0 : ℝ), 2 * (ENNReal.ofReal (p * t ^ (p - 1)) *
          cantorMeasure {x | δ * t < F.maximalFunN N x}) ∂volume :=
      setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by ring
    have hmeas_inner : Measurable fun t : ℝ ↦
        ENNReal.ofReal (p * t ^ (p - 1)) * cantorMeasure {x | δ * t < F.maximalFunN N x} :=
      ((measurable_const.mul (measurable_id.pow_const (p - 1))).ennreal_ofReal).mul
        (hgmax_meas.comp (measurable_const_mul δ))
    rw [hrew, lintegral_const_mul _ hmeas_inner,
      lintegral_Ioi_mul_scale hgmax_meas hδ0,
      lintegral_Ioi_rpow_eq_layercake (F.measurable_maximalFunN N) (F.maximalFunN_nonneg N) hp,
      eLpNorm_rpow_eq_lintegral_ofReal (F.measurable_maximalFunN N) (F.maximalFunN_nonneg N) hp,
      mul_assoc]
  have h_add : ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (p * t ^ (p - 1)) *
      (ENNReal.ofReal ((1 / 2 : ℝ) * (2 : ℝ) ^ (-p)) * cantorMeasure {x | t < F.quadVarN N x} +
        2 * cantorMeasure {x | δ * t < F.maximalFunN N x}) ∂volume =
      ENNReal.ofReal ((1 / 2 : ℝ) * (2 : ℝ) ^ (-p)) *
          eLpNorm (F.quadVarN N) (ENNReal.ofReal p) cantorMeasure ^ p +
        2 * ENNReal.ofReal (δ ^ (-p)) *
          eLpNorm (F.maximalFunN N) (ENNReal.ofReal p) cantorMeasure ^ p := by
    have hmul_add : (∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (p * t ^ (p - 1)) *
        (ENNReal.ofReal ((1 / 2 : ℝ) * (2 : ℝ) ^ (-p)) * cantorMeasure {x | t < F.quadVarN N x} +
          2 * cantorMeasure {x | δ * t < F.maximalFunN N x}) ∂volume) =
        ∫⁻ t in Set.Ioi (0 : ℝ),
          (ENNReal.ofReal (p * t ^ (p - 1)) *
            (ENNReal.ofReal ((1 / 2 : ℝ) * (2 : ℝ) ^ (-p)) *
              cantorMeasure {x | t < F.quadVarN N x}) +
          ENNReal.ofReal (p * t ^ (p - 1)) *
            (2 * cantorMeasure {x | δ * t < F.maximalFunN N x})) ∂volume :=
      setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by rw [mul_add]
    have hmeas_1 : Measurable fun t : ℝ ↦
        ENNReal.ofReal (p * t ^ (p - 1)) *
          (ENNReal.ofReal ((1 / 2 : ℝ) * (2 : ℝ) ^ (-p)) *
            cantorMeasure {x | t < F.quadVarN N x}) :=
      ((measurable_const.mul (measurable_id.pow_const (p - 1))).ennreal_ofReal).mul
        (measurable_const.mul hgquad_meas)
    rw [hmul_add, lintegral_add_left hmeas_1, h_rhs1, h_rhs2]
  rw [h_lhs, h_add] at hint_pt
  have hfin : ENNReal.ofReal ((1 / 2 : ℝ) * (2 : ℝ) ^ (-p)) *
      eLpNorm (F.quadVarN N) (ENNReal.ofReal p) cantorMeasure ^ p ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.rpow_lt_top_of_nonneg hp.le (F.eLpNorm_quadVarN_lt_top p N).ne).ne
  have hsplit_2 : ENNReal.ofReal ((2 : ℝ) ^ (-p)) *
      eLpNorm (F.quadVarN N) (ENNReal.ofReal p) cantorMeasure ^ p =
      ENNReal.ofReal ((1 / 2 : ℝ) * (2 : ℝ) ^ (-p)) *
          eLpNorm (F.quadVarN N) (ENNReal.ofReal p) cantorMeasure ^ p +
        ENNReal.ofReal ((1 / 2 : ℝ) * (2 : ℝ) ^ (-p)) *
          eLpNorm (F.quadVarN N) (ENNReal.ofReal p) cantorMeasure ^ p := by
    rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 2; ring
  rw [hsplit_2, ENNReal.add_le_add_iff_left hfin] at hint_pt
  refine le_of_rpow_le_rpow hp ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le,
    ENNReal.ofReal_rpow_of_pos (dyadicBurkholderLowerConst_pos p)]
  have hconst_p : dyadicBurkholderLowerConst p ^ p =
      (1 / (2 * (2 : ℝ) ^ (p + 2))) * δ ^ p := by
    rw [dyadicBurkholderLowerConst_def, Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul (by positivity), one_div_mul_cancel hp.ne', Real.rpow_one]
  rw [hconst_p]
  have hbound : ENNReal.ofReal (1 / (2 * (2 : ℝ) ^ (p + 2)) * δ ^ p) *
      eLpNorm (F.quadVarN N) (ENNReal.ofReal p) cantorMeasure ^ p ≤
      ENNReal.ofReal ((1 / 2 : ℝ) * δ ^ p) *
        (ENNReal.ofReal ((1 / 2 : ℝ) * (2 : ℝ) ^ (-p)) *
          eLpNorm (F.quadVarN N) (ENNReal.ofReal p) cantorMeasure ^ p) := by
    have hcoeff_eq : (1 / 2 : ℝ) * δ ^ p * ((1 / 2 : ℝ) * (2 : ℝ) ^ (-p)) =
        (1 / 4 : ℝ) * (2 : ℝ) ^ (-p) * δ ^ p := by ring
    have hle_lhs : 1 / (2 * (2 : ℝ) ^ (p + 2)) * δ ^ p ≤
        (1 / 2 : ℝ) * δ ^ p * ((1 / 2 : ℝ) * (2 : ℝ) ^ (-p)) := by
      rw [hcoeff_eq, Real.rpow_neg zero_le_two, Real.rpow_add zero_lt_two]
      have hpos : 0 < (2 : ℝ) ^ p := by positivity
      have hne : (2 : ℝ) ^ p ≠ 0 := hpos.ne'
      have h2sq : (2 : ℝ) ^ (2 : ℝ) = 4 := by norm_num
      have hle : 1 / (2 * ((2 : ℝ) ^ p * (2 : ℝ) ^ (2 : ℝ))) ≤
          (1 / 4 : ℝ) * ((2 : ℝ) ^ p)⁻¹ := by
        rw [h2sq, show 1 / (2 * ((2 : ℝ) ^ p * 4)) = (1 / 8 : ℝ) * ((2 : ℝ) ^ p)⁻¹ by
          field_simp; ring]
        nlinarith [inv_nonneg.mpr hpos.le]
      exact mul_le_mul_of_nonneg_right hle (by positivity)
    rw [← mul_assoc (ENNReal.ofReal ((1 / 2 : ℝ) * δ ^ p)),
      ← ENNReal.ofReal_mul (by positivity)]
    exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hle_lhs) zero_le
  refine hbound.trans ((mul_le_mul_of_nonneg_left hint_pt zero_le).trans_eq ?_)
  have hcancel : ENNReal.ofReal ((1 / 2 : ℝ) * δ ^ p) * (2 * ENNReal.ofReal (δ ^ (-p))) = 1 := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, mul_comm (ENNReal.ofReal 2),
      ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    have heq1 : (1 / 2 : ℝ) * δ ^ p * δ ^ (-p) * 2 = 1 := by
      rw [Real.rpow_neg hδ0.le, mul_assoc (1 / 2 : ℝ),
        mul_inv_cancel₀ (Real.rpow_pos_of_pos hδ0 p).ne']
      ring
    rw [heq1, ENNReal.ofReal_one]
  rw [← mul_assoc, hcancel, one_mul]

private lemma eLpNorm_quadVar_rpow_eq_iSup {p : ℝ} (hp : 0 < p) (F : DyadicMartingale) :
    eLpNorm F.quadVar (ENNReal.ofReal p) cantorMeasure ^ p =
      ⨆ N : ℕ, eLpNorm (F.quadVarN N) (ENNReal.ofReal p) cantorMeasure ^ p := by
  rw [eLpNorm_ennreal_rpow_eq_lintegral (measurable_quadVar F) hp]
  have hquadVarN_mono : ∀ x {m n : ℕ}, m ≤ n → F.quadVarN m x ≤ F.quadVarN n x :=
    fun x _ _ hmn ↦ by
      rw [quadVarN_def, quadVarN_def]
      exact Real.sqrt_le_sqrt <| Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (Nat.succ_le_succ hmn)) (fun _ _ _ ↦ sq_nonneg _)
  have hmono : Monotone (fun N x ↦ ENNReal.ofReal (F.quadVarN N x) ^ p) := fun _ _ hMN x ↦
    ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (hquadVarN_mono x hMN)) hp.le
  simp_rw [eLpNorm_rpow_eq_lintegral_ofReal (F.measurable_quadVarN _) (F.quadVarN_nonneg _) hp]
  have hrew : ∀ N, (fun x ↦ ENNReal.ofReal (F.quadVarN N x ^ p)) =
      fun x ↦ ENNReal.ofReal (F.quadVarN N x) ^ p := fun N ↦ funext fun x ↦
    (ENNReal.ofReal_rpow_of_nonneg (F.quadVarN_nonneg N x) hp.le).symm
  simp_rw [hrew]
  rw [← lintegral_iSup (fun N ↦ (F.measurable_quadVarN N).ennreal_ofReal.pow_const p) hmono]
  exact lintegral_congr fun x ↦ by
    rw [← ENNReal.iSup_rpow_of_pos hp, F.iSup_ofReal_quadVarN_eq_quadVar x]

/-- Lower dyadic Burkholder–Gundy inequality:
$\alpha_p \|S(F)\|_p \le \|F\|_{H_p}$ for all $0 < p < \infty$. -/
theorem hardyENNorm_ge_eLpNorm_quadVar {p : ℝ} (hp : 0 < p) (F : DyadicMartingale) :
    ENNReal.ofReal (dyadicBurkholderLowerConst p) *
        eLpNorm F.quadVar (ENNReal.ofReal p) cantorMeasure ≤ F.hardyENNorm p := by
  refine le_of_rpow_le_rpow hp ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le,
    ENNReal.ofReal_rpow_of_pos (dyadicBurkholderLowerConst_pos p),
    eLpNorm_quadVar_rpow_eq_iSup hp, ENNReal.mul_iSup,
    ← F.iSup_hardyENNorm_stopped_eq hp, ENNReal.iSup_rpow_of_pos hp]
  refine iSup_mono fun N ↦ ?_
  have hN := ENNReal.rpow_le_rpow (eLpNorm_quadVarN_le_const_mul_maximalFunN hp N F) hp.le
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le,
    ENNReal.ofReal_rpow_of_pos (dyadicBurkholderLowerConst_pos p),
    eLpNorm_rpow_eq_lintegral_ofReal (F.measurable_maximalFunN N) (F.maximalFunN_nonneg N) hp] at hN
  rw [hardyENNorm_rpow_eq_lintegral hp]
  exact hN.trans_eq (lintegral_congr fun x ↦ by
    rw [← F.ofReal_maximalFunN_eq_stopped_maximalFun N x,
      ENNReal.ofReal_rpow_of_nonneg (F.maximalFunN_nonneg N x) hp.le])

/-- Upper dyadic Burkholder–Gundy inequality:
$\|F\|_{H_p} \le \beta_p \|S(F)\|_p$ for all $0 < p < \infty$. -/
theorem hardyENNorm_le_eLpNorm_quadVar {p : ℝ} (hp : 0 < p) (F : DyadicMartingale) :
    F.hardyENNorm p ≤ ENNReal.ofReal (dyadicBurkholderUpperConst p) *
      eLpNorm F.quadVar (ENNReal.ofReal p) cantorMeasure := by
  refine le_of_rpow_le_rpow hp ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le,
    ENNReal.ofReal_rpow_of_pos (dyadicBurkholderUpperConst_pos p),
    eLpNorm_quadVar_rpow_eq_iSup hp, ENNReal.mul_iSup,
    ← F.iSup_hardyENNorm_stopped_eq hp, ENNReal.iSup_rpow_of_pos hp]
  refine iSup_mono fun N ↦ ?_
  have hN := ENNReal.rpow_le_rpow (eLpNorm_maximalFunN_le_const_mul_quadVarN hp N F) hp.le
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le,
    ENNReal.ofReal_rpow_of_pos (dyadicBurkholderUpperConst_pos p),
    eLpNorm_rpow_eq_lintegral_ofReal (F.measurable_maximalFunN N) (F.maximalFunN_nonneg N) hp] at hN
  rw [hardyENNorm_rpow_eq_lintegral hp]
  exact (le_of_eq <| lintegral_congr fun x ↦ by
    rw [← F.ofReal_maximalFunN_eq_stopped_maximalFun N x,
      ENNReal.ofReal_rpow_of_nonneg (F.maximalFunN_nonneg N x) hp.le]).trans hN

/-- Hardy-space membership equivalence:
$F \in H_p(G) \iff \|S(F)\|_p < \infty$ ($0 < p < \infty$). -/
theorem memHardy_iff_eLpNorm_quadVar_lt_top {p : ℝ} (hp : 0 < p) (F : DyadicMartingale) :
    F.MemHardy p ↔ eLpNorm F.quadVar (ENNReal.ofReal p) cantorMeasure < ⊤ := by
  rw [memHardy_iff]; refine ⟨fun hF ↦ ?_, fun hS ↦ (F.hardyENNorm_le_eLpNorm_quadVar hp).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hS)⟩
  have h1 := (F.hardyENNorm_ge_eLpNorm_quadVar hp).trans_lt hF
  rcases eq_or_ne (eLpNorm F.quadVar (ENNReal.ofReal p) cantorMeasure) ⊤ with htop | hne
  · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (dyadicBurkholderLowerConst_pos p)).ne'] at h1
    exact (lt_irrefl ⊤ h1).elim
  · exact lt_top_iff_ne_top.mpr hne

/-- Existential dyadic Burkholder–Gundy square-function equivalence for $0 < p < \infty$. -/
theorem exists_dyadic_burkholder_gundy {p : ℝ} (hp : 0 < p) :
    ∃ α β : ℝ, 0 < α ∧ α ≤ β ∧ ∀ F : DyadicMartingale,
      ENNReal.ofReal α * eLpNorm F.quadVar (ENNReal.ofReal p) cantorMeasure ≤
        F.hardyENNorm p ∧
      F.hardyENNorm p ≤
        ENNReal.ofReal β * eLpNorm F.quadVar (ENNReal.ofReal p) cantorMeasure :=
  ⟨dyadicBurkholderLowerConst p, dyadicBurkholderUpperConst p,
    dyadicBurkholderLowerConst_pos p, dyadicBurkholderLowerConst_le_upperConst hp,
    fun F ↦ ⟨F.hardyENNorm_ge_eLpNorm_quadVar hp, F.hardyENNorm_le_eLpNorm_quadVar hp⟩⟩

/-! ### 2. Uniform $H_p(G)$ Invariance and Khintchine–Hardy Averaging -/

/-- Upper uniform $H_p(G)$ invariance under `conjTransform`:
$\|\widetilde{F^{(t)}}\|_{H_p} \le (\beta_p / \alpha_p) \|F\|_{H_p}$ uniformly in $t \in G$. -/
theorem hardyENNorm_conjTransform_le {p : ℝ} (hp : 0 < p) (t : CantorGroup)
    (F : DyadicMartingale) :
    (F.conjTransform t).hardyENNorm p ≤
      ENNReal.ofReal (dyadicBurkholderUpperConst p / dyadicBurkholderLowerConst p) *
        F.hardyENNorm p := by
  have hS : eLpNorm (F.conjTransform t).quadVar (ENNReal.ofReal p) cantorMeasure =
      eLpNorm F.quadVar (ENNReal.ofReal p) cantorMeasure := by
    congr 1; ext x; exact F.quadVar_conjTransform t x
  have h1 := ((F.conjTransform t).hardyENNorm_le_eLpNorm_quadVar hp).trans_eq (congrArg _ hS)
  have h2 := F.hardyENNorm_ge_eLpNorm_quadVar hp
  have hpos := (ENNReal.ofReal_pos.mpr (dyadicBurkholderLowerConst_pos p)).ne'
  have hne : ENNReal.ofReal (dyadicBurkholderLowerConst p) ≠ ⊤ := ENNReal.ofReal_ne_top
  refine h1.trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h2 zero_le))
  conv_rhs =>
    rw [div_eq_mul_inv, ENNReal.ofReal_mul (dyadicBurkholderUpperConst_pos p).le,
      ENNReal.ofReal_inv_of_pos (dyadicBurkholderLowerConst_pos p),
      mul_assoc (ENNReal.ofReal (dyadicBurkholderUpperConst p)),
      ← mul_assoc (ENNReal.ofReal (dyadicBurkholderLowerConst p))⁻¹,
      ENNReal.inv_mul_cancel hpos hne, one_mul]

/-- Lower uniform $H_p(G)$ invariance under `conjTransform`:
$(\alpha_p / \beta_p) \|F\|_{H_p} \le \|\widetilde{F^{(t)}}\|_{H_p}$ uniformly in $t \in G$. -/
theorem le_hardyENNorm_conjTransform {p : ℝ} (hp : 0 < p) (t : CantorGroup)
    (F : DyadicMartingale) :
    ENNReal.ofReal (dyadicBurkholderLowerConst p / dyadicBurkholderUpperConst p) *
        F.hardyENNorm p ≤
      (F.conjTransform t).hardyENNorm p := by
  have hS : eLpNorm F.quadVar (ENNReal.ofReal p) cantorMeasure =
      eLpNorm (F.conjTransform t).quadVar (ENNReal.ofReal p) cantorMeasure := by
    congr 1; ext x; exact (F.quadVar_conjTransform t x).symm
  have h1 := (F.hardyENNorm_le_eLpNorm_quadVar hp).trans_eq (congrArg _ hS)
  have h2 := (F.conjTransform t).hardyENNorm_ge_eLpNorm_quadVar hp
  have hpos := (ENNReal.ofReal_pos.mpr (dyadicBurkholderUpperConst_pos p)).ne'
  have hne : ENNReal.ofReal (dyadicBurkholderUpperConst p) ≠ ⊤ := ENNReal.ofReal_ne_top
  refine (mul_le_mul_of_nonneg_left h1 zero_le).trans (le_trans (le_of_eq ?_) h2)
  rw [div_eq_mul_inv, ENNReal.ofReal_mul (dyadicBurkholderLowerConst_pos p).le,
    ENNReal.ofReal_inv_of_pos (dyadicBurkholderUpperConst_pos p),
    mul_assoc (ENNReal.ofReal (dyadicBurkholderLowerConst p)),
    ← mul_assoc (ENNReal.ofReal (dyadicBurkholderUpperConst p))⁻¹,
    ENNReal.inv_mul_cancel hpos hne, one_mul]

/-- Uniform Hardy-space membership invariance:
$\widetilde{F^{(t)}} \in H_p(G) \iff F \in H_p(G)$. -/
theorem memHardy_conjTransform_iff {p : ℝ} (hp : 0 < p) (t : CantorGroup)
    (F : DyadicMartingale) : (F.conjTransform t).MemHardy p ↔ F.MemHardy p := by
  rw [memHardy_iff_eLpNorm_quadVar_lt_top hp, memHardy_iff_eLpNorm_quadVar_lt_top hp,
    funext (F.quadVar_conjTransform t)]

/-- Khintchine–Hardy averaging identity for finite-horizon conjugate transforms:
$A_p^p \|S(F)\|_p^p \le \sup_N \int_G \|\widetilde{F^{(t)}}_N\|_p^p \, d\mu(t) \le
B_p^p \|S(F)\|_p^p$. -/
theorem iSup_lintegral_eLpNorm_conjTransform_bounds {p : ℝ} (hp : 0 < p) (F : DyadicMartingale) :
    ENNReal.ofReal (walshKhintchineLowerConst p ^ p) *
        eLpNorm F.quadVar (ENNReal.ofReal p) cantorMeasure ^ p ≤
      (⨆ N : ℕ, ∫⁻ t, eLpNorm (F.conjTransform t N) (ENNReal.ofReal p) cantorMeasure ^ p
        ∂cantorMeasure) ∧
    (⨆ N : ℕ, ∫⁻ t, eLpNorm (F.conjTransform t N) (ENNReal.ofReal p) cantorMeasure ^ p
        ∂cantorMeasure) ≤
      ENNReal.ofReal (walshKhintchineUpperConst p ^ p) *
        eLpNorm F.quadVar (ENNReal.ofReal p) cantorMeasure ^ p := by
  rw [eLpNorm_quadVar_rpow_eq_iSup hp, ENNReal.mul_iSup, ENNReal.mul_iSup]
  exact ⟨iSup_mono fun N ↦ F.lintegral_eLpNorm_conjTransform_ge hp N,
    iSup_mono fun N ↦ F.lintegral_eLpNorm_conjTransform_le hp N⟩

private lemma ofReal_div_rpow_mul_rpow {a b p : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ENNReal.ofReal ((a / b) ^ p) * ENNReal.ofReal (b ^ p) = ENNReal.ofReal (a ^ p) := by
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (div_nonneg ha.le hb.le) p),
    Real.div_rpow ha.le hb.le]
  congr 1; field_simp [(Real.rpow_pos_of_pos hb p).ne']

/-- Combined Burkholder–Gundy, uniform $H_p$-invariance, and Khintchine–Hardy averaging theorem
for all $0 < p < \infty$. -/
theorem exists_burkholder_khintchine_conjTransform {p : ℝ} (hp : 0 < p) :
    ∃ α β : ℝ, 0 < α ∧ α ≤ β ∧ ∀ F : DyadicMartingale,
      (ENNReal.ofReal α * eLpNorm F.quadVar (ENNReal.ofReal p) cantorMeasure ≤
          F.hardyENNorm p ∧
        F.hardyENNorm p ≤
          ENNReal.ofReal β * eLpNorm F.quadVar (ENNReal.ofReal p) cantorMeasure) ∧
      (∀ t : CantorGroup,
        ENNReal.ofReal (α / β) * F.hardyENNorm p ≤ (F.conjTransform t).hardyENNorm p ∧
        (F.conjTransform t).hardyENNorm p ≤ ENNReal.ofReal (β / α) * F.hardyENNorm p) ∧
      (ENNReal.ofReal (α ^ p) * F.hardyENNorm p ^ p ≤
        (⨆ N : ℕ, ∫⁻ t, eLpNorm (F.conjTransform t N) (ENNReal.ofReal p) cantorMeasure ^ p
            ∂cantorMeasure) ∧
        (⨆ N : ℕ, ∫⁻ t, eLpNorm (F.conjTransform t N) (ENNReal.ofReal p) cantorMeasure ^ p
            ∂cantorMeasure) ≤
          ENNReal.ofReal (β ^ p) * F.hardyENNorm p ^ p) := by
  let α : ℝ := min (dyadicBurkholderLowerConst p)
    (walshKhintchineLowerConst p / dyadicBurkholderUpperConst p)
  let β : ℝ := max (dyadicBurkholderUpperConst p)
    (walshKhintchineUpperConst p / dyadicBurkholderLowerConst p)
  have hα_pos : 0 < α := lt_min (dyadicBurkholderLowerConst_pos p)
    (div_pos (walshKhintchineLowerConst_pos p) (dyadicBurkholderUpperConst_pos p))
  have hα_le_bg : α ≤ dyadicBurkholderLowerConst p := min_le_left _ _
  have hbg_le_β : dyadicBurkholderUpperConst p ≤ β := le_max_left _ _
  have hαβ : α ≤ β := hα_le_bg.trans ((dyadicBurkholderLowerConst_le_upperConst hp).trans hbg_le_β)
  refine ⟨α, β, hα_pos, hαβ, fun F ↦ ?_⟩
  have hbg_lo := F.hardyENNorm_ge_eLpNorm_quadVar hp
  have hbg_hi := F.hardyENNorm_le_eLpNorm_quadVar hp
  have hii : ∀ t : CantorGroup,
      ENNReal.ofReal (α / β) * F.hardyENNorm p ≤ (F.conjTransform t).hardyENNorm p ∧
      (F.conjTransform t).hardyENNorm p ≤ ENNReal.ofReal (β / α) * F.hardyENNorm p := fun t ↦ by
    have hαβ_le : α / β ≤ dyadicBurkholderLowerConst p / dyadicBurkholderUpperConst p :=
      div_le_div₀ (dyadicBurkholderLowerConst_pos p).le hα_le_bg
        (dyadicBurkholderUpperConst_pos p) hbg_le_β
    have hβα_le : dyadicBurkholderUpperConst p / dyadicBurkholderLowerConst p ≤ β / α :=
      div_le_div₀ (by linarith [dyadicBurkholderUpperConst_pos p]) hbg_le_β hα_pos hα_le_bg
    exact ⟨(mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hαβ_le) zero_le).trans
        (F.le_hardyENNorm_conjTransform hp t),
      (F.hardyENNorm_conjTransform_le hp t).trans
        (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hβα_le) zero_le)⟩
  have hkh := F.iSup_lintegral_eLpNorm_conjTransform_bounds hp
  have hbg_hi_p := ENNReal.rpow_le_rpow hbg_hi hp.le
  have hbg_lo_p := ENNReal.rpow_le_rpow hbg_lo hp.le
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le,
    ENNReal.ofReal_rpow_of_pos (dyadicBurkholderUpperConst_pos p)] at hbg_hi_p
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le,
    ENNReal.ofReal_rpow_of_pos (dyadicBurkholderLowerConst_pos p)] at hbg_lo_p
  have hconst_lo : ENNReal.ofReal (α ^ p) ≤
      ENNReal.ofReal ((walshKhintchineLowerConst p / dyadicBurkholderUpperConst p) ^ p) :=
    ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hα_pos.le (min_le_right _ _) hp.le)
  have hconst_hi : ENNReal.ofReal ((walshKhintchineUpperConst p /
        dyadicBurkholderLowerConst p) ^ p) ≤ ENNReal.ofReal (β ^ p) :=
    ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow
      (div_nonneg (walshKhintchineUpperConst_pos p).le (dyadicBurkholderLowerConst_pos p).le)
      (le_max_right _ _) hp.le)
  have hiii_lo : ENNReal.ofReal (α ^ p) * F.hardyENNorm p ^ p ≤
      ⨆ N : ℕ, ∫⁻ t, eLpNorm (F.conjTransform t N) (ENNReal.ofReal p) cantorMeasure ^ p
        ∂cantorMeasure := by
    refine (mul_le_mul_of_nonneg_right hconst_lo zero_le).trans <|
      (mul_le_mul_of_nonneg_left hbg_hi_p zero_le).trans ?_
    rw [← mul_assoc, ofReal_div_rpow_mul_rpow (walshKhintchineLowerConst_pos p)
      (dyadicBurkholderUpperConst_pos p)]; exact hkh.1
  have hiii_hi : (⨆ N : ℕ, ∫⁻ t, eLpNorm (F.conjTransform t N) (ENNReal.ofReal p)
      cantorMeasure ^ p ∂cantorMeasure) ≤ ENNReal.ofReal (β ^ p) * F.hardyENNorm p ^ p := by
    refine hkh.2.trans ?_
    rw [← ofReal_div_rpow_mul_rpow (walshKhintchineUpperConst_pos p)
      (dyadicBurkholderLowerConst_pos p), mul_assoc]
    exact (mul_le_mul_of_nonneg_left hbg_lo_p zero_le).trans
      (mul_le_mul_of_nonneg_right hconst_hi zero_le)
  exact ⟨⟨(mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hα_le_bg) zero_le).trans hbg_lo,
    hbg_hi.trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hbg_le_β) zero_le)⟩,
    hii, ⟨hiii_lo, hiii_hi⟩⟩

/-- Averaging equivalence specialized to Fejér means of conjugate martingales (`ℝ≥0∞` form):
$\int_G \|\sigma_m(\widetilde{F^{(t)}})\|_p^p \, d\mu(t)$ is uniformly comparable to
$\|\mathrm{regular}(\sigma_m F)\|_{H_p}^p$. -/
theorem exists_conjTransform_fejerMean_equiv {p : ℝ} (hp : 0 < p) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ C₁ ≤ C₂ ∧ ∀ (m : ℕ) (F : DyadicMartingale),
      ENNReal.ofReal C₁ * (regular (F.fejerMean m)).hardyENNorm p ^ p ≤
        (∫⁻ t, eLpNorm ((F.conjTransform t).fejerMean m) (ENNReal.ofReal p) cantorMeasure ^ p
          ∂cantorMeasure) ∧
      (∫⁻ t, eLpNorm ((F.conjTransform t).fejerMean m) (ENNReal.ofReal p) cantorMeasure ^ p
          ∂cantorMeasure) ≤
        ENNReal.ofReal C₂ * (regular (F.fejerMean m)).hardyENNorm p ^ p := by
  let C₁ : ℝ := (walshKhintchineLowerConst p / dyadicBurkholderUpperConst p) ^ p
  let C₂ : ℝ := (walshKhintchineUpperConst p / dyadicBurkholderLowerConst p) ^ p
  have hC₁_pos : 0 < C₁ := Real.rpow_pos_of_pos
    (div_pos (walshKhintchineLowerConst_pos p) (dyadicBurkholderUpperConst_pos p)) p
  have hC₁₂ : C₁ ≤ C₂ := Real.rpow_le_rpow (div_nonneg (walshKhintchineLowerConst_pos p).le
    (dyadicBurkholderUpperConst_pos p).le)
    (div_le_div₀ (walshKhintchineUpperConst_pos p).le (walshKhintchineLowerConst_le_upperConst hp)
      (dyadicBurkholderLowerConst_pos p) (dyadicBurkholderLowerConst_le_upperConst hp)) hp.le
  refine ⟨C₁, C₂, hC₁_pos, hC₁₂, fun m F ↦ ?_⟩
  let G : DyadicMartingale := regular (F.fejerMean m)
  have hm : m ≤ 2 ^ m := Nat.lt_two_pow_self.le
  have hquad_eq : ∀ x, ENNReal.ofReal (G.quadVarN m x) = G.quadVar x := fun x ↦ by
    have hdiff0 : ∀ k, m < k → G.diff k x = 0 := fun k hk ↦ by
      cases k with
      | zero => omega
      | succ r =>
        have h1 := dyadicCondExp_eq_self_of_measurable
          ((F.measurable_dyadicMeasurableSpace_fejerMean hm).mono
            (dyadicMeasurableSpace_mono (by omega : m ≤ r + 1)) le_rfl)
        have h2 := dyadicCondExp_eq_self_of_measurable
          ((F.measurable_dyadicMeasurableSpace_fejerMean hm).mono
            (dyadicMeasurableSpace_mono (by omega : m ≤ r)) le_rfl)
        simp only [diff_succ, G, regular_apply, h1, h2, sub_self]
    have hconst : ∀ n ≥ m, G.quadVarN n x = G.quadVarN m x := fun n hn ↦ by
      rw [quadVarN_def, quadVarN_def]; congr 1
      have hsplit : Finset.range (n + 1) = Finset.range (m + 1) ∪ Finset.Ico (m + 1) (n + 1) := by
        ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      have hdisj : Disjoint (Finset.range (m + 1)) (Finset.Ico (m + 1) (n + 1)) :=
        Finset.disjoint_iff_ne.mpr fun a ha b hb ↦ by
          simp only [Finset.mem_range] at ha; simp only [Finset.mem_Ico] at hb; omega
      have hzero : ∑ k ∈ Finset.Ico (m + 1) (n + 1), (G.diff k x) ^ 2 = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by
          rw [hdiff0 k (Finset.mem_Ico.mp hk).1, zero_pow two_ne_zero]
      rw [hsplit, Finset.sum_union hdisj, hzero, add_zero]
    rw [← G.iSup_ofReal_quadVarN_eq_quadVar x]
    refine le_antisymm (le_iSup (fun n ↦ ENNReal.ofReal (G.quadVarN n x)) m) (iSup_le fun n ↦ ?_)
    rcases le_total n m with hle | hge
    · rw [quadVarN_def, quadVarN_def]
      exact ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt <| Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (Nat.succ_le_succ hle)) fun _ _ _ ↦ sq_nonneg _)
    · rw [hconst n hge]
  have hS_eq : eLpNorm (G.quadVarN m) (ENNReal.ofReal p) cantorMeasure =
      eLpNorm G.quadVar (ENNReal.ofReal p) cantorMeasure := by
    refine le_antisymm (le_of_rpow_le_rpow hp ?_) (le_of_rpow_le_rpow hp ?_) <;>
    · rw [eLpNorm_rpow_eq_lintegral_ofReal (G.measurable_quadVarN m) (G.quadVarN_nonneg m) hp,
        eLpNorm_ennreal_rpow_eq_lintegral (measurable_quadVar G) hp]
      exact le_of_eq <| lintegral_congr fun x ↦ by
        rw [← hquad_eq x, ENNReal.ofReal_rpow_of_nonneg (G.quadVarN_nonneg m x) hp.le]
  have hbg_lo_p := ENNReal.rpow_le_rpow (G.hardyENNorm_ge_eLpNorm_quadVar hp) hp.le
  have hbg_hi_p := ENNReal.rpow_le_rpow (G.hardyENNorm_le_eLpNorm_quadVar hp) hp.le
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le,
    ENNReal.ofReal_rpow_of_pos (dyadicBurkholderLowerConst_pos p), ← hS_eq] at hbg_lo_p
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le,
    ENNReal.ofReal_rpow_of_pos (dyadicBurkholderUpperConst_pos p), ← hS_eq] at hbg_hi_p
  have hkh_lo := G.lintegral_eLpNorm_conjTransform_ge hp m
  have hkh_hi := G.lintegral_eLpNorm_conjTransform_le hp m
  have hrewrite : ∫⁻ t, eLpNorm (G.conjTransform t m) (ENNReal.ofReal p) cantorMeasure ^ p
      ∂cantorMeasure =
      ∫⁻ t, eLpNorm ((F.conjTransform t).fejerMean m) (ENNReal.ofReal p) cantorMeasure ^ p
        ∂cantorMeasure :=
    lintegral_congr fun t ↦ by rw [F.conjTransform_regular_fejerMean_apply_of_le t hm]
  rw [hrewrite] at hkh_lo hkh_hi
  refine ⟨(mul_le_mul_of_nonneg_left hbg_hi_p zero_le).trans ?_, ?_⟩
  · rw [← mul_assoc, ofReal_div_rpow_mul_rpow (walshKhintchineLowerConst_pos p)
      (dyadicBurkholderUpperConst_pos p)]; exact hkh_lo
  · refine hkh_hi.trans ?_
    rw [← ofReal_div_rpow_mul_rpow (walshKhintchineUpperConst_pos p)
      (dyadicBurkholderLowerConst_pos p), mul_assoc]
    exact mul_le_mul_of_nonneg_left hbg_lo_p zero_le

/-- Real-valued averaging equivalence specialized to Fejér means of conjugate martingales:
$\int_G \int_G |\sigma_m(\widetilde{F^{(t)}})(x)|^p \, d\mu(x)\, d\mu(t)$ is uniformly
comparable to $\|\mathrm{regular}(\sigma_m F)\|_{H_p}^p$. -/
theorem exists_integral_conjTransform_fejerMean_equiv {p : ℝ} (hp : 0 < p) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ C₁ ≤ C₂ ∧ ∀ (m : ℕ) (F : DyadicMartingale),
      C₁ * (regular (F.fejerMean m)).hardyNorm p ^ p ≤
        (∫ t, ∫ x, |(F.conjTransform t).fejerMean m x| ^ p ∂cantorMeasure ∂cantorMeasure) ∧
      (∫ t, ∫ x, |(F.conjTransform t).fejerMean m x| ^ p ∂cantorMeasure ∂cantorMeasure) ≤
        C₂ * (regular (F.fejerMean m)).hardyNorm p ^ p := by
  obtain ⟨C₁, C₂, hC₁, hC₁₂, h⟩ := exists_conjTransform_fejerMean_equiv hp
  refine ⟨C₁, C₂, hC₁, hC₁₂, fun m F ↦ ?_⟩
  obtain ⟨hlo, hhi⟩ := h m F
  let G : DyadicMartingale := regular (F.fejerMean m)
  have hm : m ≤ 2 ^ m := Nat.lt_two_pow_self.le
  have hG_mem : G.MemHardy p := by
    have hstop : G = G.stopped m := by
      ext n x
      simp only [G, stopped_apply, regular_apply]
      rcases le_total n m with hnm | hmn
      · rw [min_eq_left hnm]
      · rw [min_eq_right hmn]
        have h1 := dyadicCondExp_eq_self_of_measurable
          ((F.measurable_dyadicMeasurableSpace_fejerMean hm).mono
            (dyadicMeasurableSpace_mono hmn) le_rfl)
        have h2 := dyadicCondExp_eq_self_of_measurable
          (F.measurable_dyadicMeasurableSpace_fejerMean hm)
        rw [h1, h2]
    rw [hstop]
    exact G.memHardy_stopped hp m
  have hG_real : ENNReal.ofReal (G.hardyNorm p ^ p) = G.hardyENNorm p ^ p := by
    have hnn : 0 ≤ G.hardyNorm p := by rw [hardyNorm_def]; exact ENNReal.toReal_nonneg
    rw [← ENNReal.ofReal_rpow_of_nonneg hnn hp.le, ofReal_hardyNorm hG_mem]
  have hcont_joint : Continuous (uncurry fun t x ↦ (F.conjTransform t).fejerMean m x) := by
    have hrew : (uncurry fun t x ↦ (F.conjTransform t).fejerMean m x) =
        fun q : CantorGroup × CantorGroup ↦
          (m : ℝ)⁻¹ * ∑ j ∈ Finset.Icc 1 m, ∑ k ∈ Finset.range j,
            (F.conjTransform q.1).fourierCoeff k * walshPaley k q.2 := by
      ext ⟨t, x⟩; simp [fejerMean_def, partialSum_def]
    rw [hrew]
    refine continuous_const.mul (continuous_finsetSum _ fun j _ ↦
      continuous_finsetSum _ fun k _ ↦ ?_)
    have hcoeff : Continuous fun t ↦ (F.conjTransform t).fourierCoeff k := by
      rcases eq_or_ne k 0 with rfl | hk0
      · simp_rw [fourierCoeff_conjTransform_zero]
        exact (continuous_walshRademacher 0).mul continuous_const
      · simp_rw [fourierCoeff_conjTransform_of_pos _ F (Nat.pos_of_ne_zero hk0)]
        exact (continuous_walshRademacher (natHighBit k + 1)).mul continuous_const
    exact (hcoeff.comp continuous_fst).mul ((continuous_walshPaley k).comp continuous_snd)
  have hcont_abs_p : Continuous (uncurry fun t x ↦ |(F.conjTransform t).fejerMean m x| ^ p) :=
    hcont_joint.norm.rpow_const fun _ ↦ Or.inr hp.le
  have hint_joint : Integrable (uncurry fun t x ↦ |(F.conjTransform t).fejerMean m x| ^ p)
      (cantorMeasure.prod cantorMeasure) :=
    hcont_abs_p.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_x : ∀ t, Integrable (fun x ↦ |(F.conjTransform t).fejerMean m x| ^ p) cantorMeasure :=
    fun t ↦ (hcont_abs_p.comp
      (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hlint_inner : ∀ t,
      eLpNorm ((F.conjTransform t).fejerMean m) (ENNReal.ofReal p) cantorMeasure ^ p =
        ENNReal.ofReal (∫ x, |(F.conjTransform t).fejerMean m x| ^ p ∂cantorMeasure) := fun t ↦ by
    rw [eLpNorm_rpow_eq_lintegral ((F.conjTransform t).measurable_fejerMean m) hp,
      ofReal_integral_eq_lintegral_ofReal (hint_x t)
        (Eventually.of_forall fun x ↦ Real.rpow_nonneg (abs_nonneg _) p)]
    exact lintegral_congr fun x ↦ by
      rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le]
  have hint_outer : Integrable (fun t ↦ ∫ x, |(F.conjTransform t).fejerMean m x| ^ p
      ∂cantorMeasure) cantorMeasure := hint_joint.integral_prod_left
  have hlint_outer : (∫⁻ t, eLpNorm ((F.conjTransform t).fejerMean m) (ENNReal.ofReal p)
      cantorMeasure ^ p ∂cantorMeasure) =
      ENNReal.ofReal (∫ t, ∫ x, |(F.conjTransform t).fejerMean m x| ^ p
        ∂cantorMeasure ∂cantorMeasure) := by
    simp_rw [hlint_inner]
    rw [← ofReal_integral_eq_lintegral_ofReal hint_outer
      (Eventually.of_forall fun t ↦ integral_nonneg fun x ↦ Real.rpow_nonneg (abs_nonneg _) p)]
  rw [hlint_outer, ← hG_real, ← ENNReal.ofReal_mul hC₁.le] at hlo
  rw [hlint_outer, ← hG_real, ← ENNReal.ofReal_mul (hC₁.trans_le hC₁₂).le] at hhi
  have hint_nn : 0 ≤ ∫ t, ∫ x, |(F.conjTransform t).fejerMean m x| ^ p
      ∂cantorMeasure ∂cantorMeasure :=
    integral_nonneg fun t ↦ integral_nonneg fun x ↦ Real.rpow_nonneg (abs_nonneg _) p
  have hG_nn : 0 ≤ G.hardyNorm p := by rw [hardyNorm_def]; exact ENNReal.toReal_nonneg
  exact ⟨(ENNReal.ofReal_le_ofReal_iff hint_nn).mp hlo, (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (hC₁.trans_le hC₁₂).le (Real.rpow_nonneg hG_nn p))).mp hhi⟩

end DyadicMartingale
end MeasureTheory
