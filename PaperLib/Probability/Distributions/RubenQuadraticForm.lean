module

public import PaperLib.Probability.Distributions.RubenSeries
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw

import Mathlib.Probability.Density
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gaussian.ChiSquared
import TauCeti.Probability.Moments.Determinacy
import TauCeti.Probability.Moments.Pi

/-!
# Ruben's Gamma-Series Law for Positive-Definite Gaussian Quadratic Forms

Building on `PaperLib.Probability.Distributions.RubenSeries`, this module identifies the
probability distribution and Lebesgue density of a shifted weighted sum of independent squared
standard Gaussian random variables
$$Q = c_0 + \sum_{i \in \iota} \lambda_i (Y_i + \eta_i)^2, \qquad
  Y_i \stackrel{\text{i.i.d.}}{\sim} \mathcal{N}(0, 1),$$
with positive weights $\lambda_i > 0$, noncentrality shifts $\eta_i \in \mathbb{R}$, shift
$c_0 \in \mathbb{R}$, and scale parameter $\beta > 0$ satisfying $|1 - \beta / \lambda_i| < 1$
for all $i \in \iota$.

Matching the moment-generating function of Ruben's signed gamma series on a neighborhood of $0$
with that of $\sum_i \lambda_i (Y_i + \eta_i)^2$ via MGF determinacy establishes pointwise
nonnegativity `0 ≤ rubenPDFReal β lam η x`, the pushforward law
`volume.withDensity (rubenPDF β lam η)`, `HasPDF`, and almost-everywhere `pdf` agreement,
together with the constant-shift $c_0 + \cdots$ corollaries.

## Main declarations

* `ProbabilityTheory.rubenPDFReal_nonneg`,
  `ProbabilityTheory.map_sum_mul_add_sq_pi_gaussianReal`,
  `ProbabilityTheory.hasLaw_sum_mul_add_sq_gaussian`,
  `ProbabilityTheory.hasPDF_sum_mul_add_sq_gaussian`,
  `ProbabilityTheory.pdf_eq_rubenPDF_sum_mul_add_sq_gaussian`.
* `ProbabilityTheory.hasLaw_const_add_sum_mul_add_sq_gaussian`,
  `ProbabilityTheory.hasPDF_const_add_sum_mul_add_sq_gaussian`,
  `ProbabilityTheory.pdf_eq_rubenPDF_const_add_sum_mul_add_sq_gaussian`.

## References

* Ruyi Teng, Dan Wang, Wei Chen, Yulong Gao, *Quadratic Truncated Random Return in
  Distributional LQR: Positive Definiteness, Density, and Log-Concavity*, arXiv:2510.23332
  (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Filter Set Real
open scoped Topology ENNReal NNReal BigOperators

namespace ProbabilityTheory

section Distributions

variable {ι : Type*} [Fintype ι]

private lemma measurable_tsum_real {α : Type*} [MeasurableSpace α]
    (g : ℕ → α → ℝ) (hg : ∀ k : ℕ, Measurable (g k)) :
    Measurable (fun x : α ↦ ∑' k : ℕ, g k x) := by
  classical
  let S : Set α := {x | Summable fun k ↦ g k x}
  have hS_eq : S = ⋃ M : ℕ, ⋂ s : Finset ℕ, {x | ∑ k ∈ s, |g k x| ≤ (M : ℝ)} := by
    ext x
    simp only [S, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter]
    constructor
    · intro hx
      have habs : Summable (fun k ↦ |g k x|) := summable_abs_iff.mpr hx
      obtain ⟨M, hM⟩ := exists_nat_ge (∑' k : ℕ, |g k x|)
      refine ⟨M, fun s ↦ ?_⟩
      exact (habs.sum_le_tsum s (fun _ _ ↦ abs_nonneg _)).trans hM
    · rintro ⟨M, hM⟩
      exact summable_abs_iff.mp (summable_of_sum_le (fun _ ↦ abs_nonneg _) hM)
  have hS_meas : MeasurableSet S := by
    rw [hS_eq]
    refine MeasurableSet.iUnion fun M ↦ MeasurableSet.iInter fun s ↦ ?_
    exact measurableSet_le
      (Finset.measurable_sum s fun k _ ↦ continuous_abs.measurable.comp (hg k))
      measurable_const
  let F : ℕ → α → ℝ := fun N x ↦
    if x ∈ S then ∑ k ∈ Finset.range N, g k x else 0
  have hF_meas (N : ℕ) : Measurable (F N) :=
    Measurable.ite hS_meas (Finset.measurable_sum _ fun k _ ↦ hg k) measurable_const
  refine measurable_of_tendsto_metrizable hF_meas ?_
  rw [tendsto_pi_nhds]
  intro x
  by_cases hx : x ∈ S
  · have hlim : Tendsto (fun N ↦ ∑ k ∈ Finset.range N, g k x) atTop (𝓝 (∑' k, g k x)) :=
      (show Summable (fun k ↦ g k x) from hx).hasSum.tendsto_sum_nat
    simpa only [F, ite_eq_left hx] using hlim
  · have h0 : ∑' k, g k x = 0 := tsum_eq_zero_of_not_summable hx
    simpa only [F, ite_eq_right hx, h0] using tendsto_const_nhds

private lemma rubenPDFReal_eq_zero_of_isEmpty [IsEmpty ι] (β : ℝ) (lam η : ι → ℝ) (x : ℝ) :
    rubenPDFReal β lam η x = 0 := by
  rw [rubenPDFReal_def]
  have hb (k : ℕ) : rubenB β lam η (k + 1) = 0 := by simp [rubenB_succ]
  have ha (k : ℕ) : rubenA β lam η (k + 1) = 0 := by
    rw [rubenA_succ]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun l hl ↦ ?_)
    have hlt : l < k + 1 := Finset.mem_range.mp hl
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k + 1 - l ≠ 0)
    rw [hm, hb m, zero_mul]
  have hterm (k : ℕ) :
      rubenA β lam η k * gammaPDFReal ((Fintype.card ι : ℝ) / 2 + k) (1 / (2 * β)) x = 0 := by
    cases k with
    | zero =>
      rw [Fintype.card_eq_zero, Nat.cast_zero, zero_div, zero_add]
      rw [gammaPDFReal]
      split_ifs <;> simp [Real.Gamma_zero]
    | succ k => rw [ha k, zero_mul]
  simp only [hterm, tsum_zero]

private lemma ruben_exp_integral_data [Nonempty ι] {β : ℝ} {lam : ι → ℝ} (η : ι → ℝ)
    (hβ : 0 < β) (hc : ∀ i, |rubenC β lam i| < 1) {ρ t : ℝ}
    (hρ : Summable (fun k : ℕ ↦ |rubenA β lam η k| * ρ ^ k))
    (ht_pos : 0 < 1 - 2 * β * t) (hu_lt : (1 - 2 * β * t)⁻¹ < ρ) :
    let u := (1 - 2 * β * t)⁻¹
    Integrable (fun x ↦ max (rubenPDFReal β lam η x) 0 * Real.exp (t * x)) volume ∧
      Integrable (fun x ↦ max (-rubenPDFReal β lam η x) 0 * Real.exp (t * x)) volume ∧
      ∫ x, rubenPDFReal β lam η x * Real.exp (t * x) =
        u ^ ((Fintype.card ι : ℝ) / 2) * ∑' k : ℕ, rubenA β lam η k * u ^ k := by
  intro u
  let r : ℝ := 1 / (2 * β)
  let a : ℕ → ℝ := fun k ↦ (Fintype.card ι : ℝ) / 2 + k
  have hr : 0 < r := by positivity
  have ha_pos (k : ℕ) : 0 < a k := by
    have hι : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    dsimp [a]
    linarith
  have ht_lt_r : t < r := by
    have : 2 * β * t < 1 := by linarith
    dsimp [r]
    rw [lt_div_iff₀ (by positivity)]
    linarith
  have hu_pos : 0 < u := inv_pos.mpr ht_pos
  have hu_sum : Summable (fun k : ℕ ↦ |rubenA β lam η k| * u ^ k) :=
    hρ.of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu_pos.le hu_lt.le k) (abs_nonneg _)
  have hg_int (k : ℕ) :
      Integrable (fun x ↦ gammaPDFReal (a k) r x * Real.exp (t * x)) volume := by
    have h := TauCeti.Probability.integrable_exp_mul_id_gammaMeasure (ha_pos k) hr ht_lt_r
    rw [TauCeti.Probability.integrable_gammaMeasure_iff (ha_pos k) hr] at h
    simpa only [smul_eq_mul] using h
  have hg_val (k : ℕ) :
      ∫ x, gammaPDFReal (a k) r x * Real.exp (t * x) =
        u ^ ((Fintype.card ι : ℝ) / 2) * u ^ k := by
    have hm := TauCeti.Probability.mgf_id_gammaMeasure (ha_pos k) hr ht_lt_r
    rw [mgf, TauCeti.Probability.integral_gammaMeasure_eq (ha_pos k) hr] at hm
    have hbase : 1 - t / r = u⁻¹ := by
      dsimp [u, r]
      rw [inv_inv]
      field_simp
    calc ∫ x, gammaPDFReal (a k) r x * Real.exp (t * x)
        = (1 - t / r) ^ (-a k) := by simpa only [id_eq, smul_eq_mul] using hm
      _ = (u⁻¹) ^ (-a k) := by rw [hbase]
      _ = u ^ a k := by rw [Real.inv_rpow hu_pos.le, Real.rpow_neg hu_pos.le, inv_inv]
      _ = u ^ ((Fintype.card ι : ℝ) / 2) * u ^ k := by
          rw [Real.rpow_add hu_pos, Real.rpow_natCast]
  have hg_nn (k : ℕ) (x : ℝ) : 0 ≤ gammaPDFReal (a k) r x :=
    gammaPDFReal_nonneg (ha_pos k) hr x
  have hterm_lint (k : ℕ) :
      ∫⁻ x, ENNReal.ofReal (|rubenA β lam η k| * (gammaPDFReal (a k) r x * Real.exp (t * x))) =
        ENNReal.ofReal (|rubenA β lam η k| * (u ^ ((Fintype.card ι : ℝ) / 2) * u ^ k)) := by
    have hint_k : Integrable
        (fun x ↦ |rubenA β lam η k| * (gammaPDFReal (a k) r x * Real.exp (t * x))) volume :=
      (hg_int k).const_mul _
    rw [← ofReal_integral_eq_lintegral_ofReal hint_k
      (ae_of_all _ fun x ↦ mul_nonneg (abs_nonneg _)
        (mul_nonneg (hg_nn k x) (Real.exp_pos _).le)),
      integral_const_mul, hg_val k]
  let F_abs : ℝ → ℝ := fun x ↦ ∑' k : ℕ, |rubenA β lam η k| * gammaPDFReal (a k) r x
  have hF_abs_meas : Measurable F_abs :=
    measurable_tsum_real _ fun k ↦ measurable_const.mul (measurable_gammaPDFReal _ _)
  have hF_abs_eq (x : ℝ) :
      F_abs x * Real.exp (t * x) =
        ∑' k : ℕ, |rubenA β lam η k| * (gammaPDFReal (a k) r x * Real.exp (t * x)) := by
    calc F_abs x * Real.exp (t * x)
        = ∑' k : ℕ, (|rubenA β lam η k| * gammaPDFReal (a k) r x) * Real.exp (t * x) :=
          (summable_abs_rubenA_mul_gammaPDFReal η hβ hc x).tsum_mul_right _ |>.symm
      _ = ∑' k : ℕ, |rubenA β lam η k| * (gammaPDFReal (a k) r x * Real.exp (t * x)) := by
          simp_rw [mul_assoc]
  have hF_abs_fin : ∫⁻ x, ENNReal.ofReal (F_abs x * Real.exp (t * x)) < ⊤ := by
    have hofReal_eq (x : ℝ) :
        ENNReal.ofReal (F_abs x * Real.exp (t * x)) =
          ∑' k : ℕ, ENNReal.ofReal
            (|rubenA β lam η k| * (gammaPDFReal (a k) r x * Real.exp (t * x))) := by
      rw [hF_abs_eq x]
      refine ENNReal.ofReal_tsum_of_nonneg (fun k ↦ mul_nonneg (abs_nonneg _)
        (mul_nonneg (hg_nn k x) (Real.exp_pos _).le)) ?_
      simpa only [mul_assoc] using
        (summable_abs_rubenA_mul_gammaPDFReal η hβ hc x).mul_right (Real.exp (t * x))
    have hsum_u : Summable fun k : ℕ ↦
        |rubenA β lam η k| * (u ^ ((Fintype.card ι : ℝ) / 2) * u ^ k) := by
      have hs := hu_sum.mul_left (u ^ ((Fintype.card ι : ℝ) / 2))
      refine hs.congr fun k ↦ ?_
      ring
    have hExpMeas : Measurable (fun x : ℝ ↦ Real.exp (t * x)) :=
      Real.continuous_exp.measurable.comp (measurable_const_mul t)
    simp_rw [hofReal_eq]
    rw [lintegral_tsum (f := fun k x ↦
      ENNReal.ofReal (|rubenA β lam η k| * (gammaPDFReal (a k) r x * Real.exp (t * x))))
      fun k ↦ (measurable_const.mul ((measurable_gammaPDFReal _ _).mul hExpMeas)).ennreal_ofReal
        |>.aemeasurable]
    simp_rw [hterm_lint]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum_u]
    exact ENNReal.ofReal_lt_top
  have hExpMeas : Measurable (fun x : ℝ ↦ Real.exp (t * x)) :=
    Real.continuous_exp.measurable.comp (measurable_const_mul t)
  have hF_abs_int : Integrable (fun x ↦ F_abs x * Real.exp (t * x)) volume :=
    ⟨(hF_abs_meas.mul hExpMeas).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x ↦
        mul_nonneg (tsum_nonneg fun k ↦ mul_nonneg (abs_nonneg _) (hg_nn k x))
          (Real.exp_pos _).le)).mpr hF_abs_fin⟩
  have hle_abs (x : ℝ) : |rubenPDFReal β lam η x| ≤ F_abs x := by
    rw [rubenPDFReal_def]
    have hsumm : Summable fun k : ℕ ↦ ‖rubenA β lam η k * gammaPDFReal (a k) r x‖ := by
      simpa only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hg_nn _ x)] using
        summable_abs_rubenA_mul_gammaPDFReal η hβ hc x
    simpa only [F_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hg_nn _ x)] using
      norm_tsum_le_tsum_norm hsumm
  have hpos_int :
      Integrable (fun x ↦ max (rubenPDFReal β lam η x) 0 * Real.exp (t * x)) volume := by
    refine hF_abs_int.mono' (((measurable_rubenPDFReal β lam η).max measurable_const).mul
      hExpMeas).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    have hle : max (rubenPDFReal β lam η x) 0 ≤ F_abs x :=
      (max_le (le_trans (le_abs_self _) (hle_abs x))
        (tsum_nonneg fun k ↦ mul_nonneg (abs_nonneg _) (hg_nn k x)))
    rw [Real.norm_of_nonneg (mul_nonneg (le_max_right _ _) (Real.exp_pos _).le)]
    exact mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
  have hneg_int :
      Integrable (fun x ↦ max (-rubenPDFReal β lam η x) 0 * Real.exp (t * x)) volume := by
    refine hF_abs_int.mono' (((measurable_rubenPDFReal β lam η).neg.max measurable_const).mul
      hExpMeas).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    have hle : max (-rubenPDFReal β lam η x) 0 ≤ F_abs x :=
      (max_le (le_trans (neg_le_abs _) (hle_abs x))
        (tsum_nonneg fun k ↦ mul_nonneg (abs_nonneg _) (hg_nn k x)))
    rw [Real.norm_of_nonneg (mul_nonneg (le_max_right _ _) (Real.exp_pos _).le)]
    exact mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
  refine ⟨hpos_int, hneg_int, ?_⟩
  have hsplit (x : ℝ) :
      rubenPDFReal β lam η x * Real.exp (t * x) =
        ∑' k : ℕ, rubenA β lam η k * (gammaPDFReal (a k) r x * Real.exp (t * x)) := by
    have hsumm : Summable fun k : ℕ ↦ rubenA β lam η k * gammaPDFReal (a k) r x := by
      refine summable_abs_iff.mp ?_
      simpa only [abs_mul, abs_of_nonneg (hg_nn _ x)] using
        summable_abs_rubenA_mul_gammaPDFReal η hβ hc x
    rw [rubenPDFReal_def, ← hsumm.tsum_mul_right]
    simp_rw [mul_assoc]
  have htsum_enorm :
      ∑' k : ℕ, ∫⁻ x, ‖rubenA β lam η k * (gammaPDFReal (a k) r x * Real.exp (t * x))‖ₑ ≠ ∞ := by
    have heq (k : ℕ) (x : ℝ) :
        ‖rubenA β lam η k * (gammaPDFReal (a k) r x * Real.exp (t * x))‖ₑ =
          ENNReal.ofReal (|rubenA β lam η k| * (gammaPDFReal (a k) r x * Real.exp (t * x))) := by
      rw [eNorm_eq_ofReal_abs, abs_mul, abs_of_nonneg (mul_nonneg (hg_nn k x) (Real.exp_pos _).le)]
    simp_rw [heq, hterm_lint]
    have hsum_u : Summable fun k : ℕ ↦
        |rubenA β lam η k| * (u ^ ((Fintype.card ι : ℝ) / 2) * u ^ k) := by
      simpa only [mul_left_comm] using hu_sum.mul_left (u ^ ((Fintype.card ι : ℝ) / 2))
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum_u]
    exact ENNReal.ofReal_ne_top
  simp_rw [hsplit]
  rw [integral_tsum (f := fun k x ↦ rubenA β lam η k * (gammaPDFReal (a k) r x * Real.exp (t * x)))
    (fun k ↦
      (measurable_const.mul ((measurable_gammaPDFReal _ _).mul hExpMeas)).aestronglyMeasurable)
    htsum_enorm]
  have hterm_int (k : ℕ) :
      ∫ x, rubenA β lam η k * (gammaPDFReal (a k) r x * Real.exp (t * x)) =
        u ^ ((Fintype.card ι : ℝ) / 2) * (rubenA β lam η k * u ^ k) := by
    rw [integral_const_mul, hg_val k]
    ring
  simp_rw [hterm_int]
  exact tsum_mul_left

private lemma ruben_genFun_mgf_identity {β : ℝ} {lam : ι → ℝ} (η : ι → ℝ)
    (hβ : 0 < β) (hlam : ∀ i, 0 < lam i) {R t : ℝ}
    (hgen : ∀ {u : ℝ}, |u| < R →
      HasSum (fun n : ℕ ↦ rubenA β lam η n * u ^ n)
        (rubenA0 β lam η *
          (∏ i : ι, (1 - rubenC β lam i * u) ^ (-(1 / 2 : ℝ))) *
          Real.exp ((β / 2) * ∑ i : ι, (η i ^ 2 / lam i) * u / (1 - rubenC β lam i * u))))
    (htβ : 0 < 1 - 2 * β * t) (htlam : ∀ i, t * lam i < 2⁻¹)
    (hu_lt : (1 - 2 * β * t)⁻¹ < R) :
    ((1 - 2 * β * t)⁻¹) ^ ((Fintype.card ι : ℝ) / 2) *
        ∑' k : ℕ, rubenA β lam η k * ((1 - 2 * β * t)⁻¹) ^ k =
      ∏ i : ι, (1 - 2 * (t * lam i)) ^ (-(1 / 2 : ℝ)) *
        Real.exp (η i ^ 2 * (t * lam i) / (1 - 2 * (t * lam i))) := by
  let u : ℝ := (1 - 2 * β * t)⁻¹
  have hu_pos : 0 < u := inv_pos.mpr htβ
  have hsum := hgen (by rwa [abs_of_pos hu_pos])
  rw [hsum.tsum_eq, rubenA0_def]
  have hu_card : u ^ ((Fintype.card ι : ℝ) / 2) = ∏ _i : ι, u ^ (1 / 2 : ℝ) := by
    rw [Finset.prod_const, Finset.card_univ, ← Real.rpow_natCast, ← Real.rpow_mul hu_pos.le]
    congr 1
    ring
  have hu_inv : u⁻¹ = 1 - 2 * β * t := inv_inv (1 - 2 * β * t)
  have h1c_eq (i : ι) : 1 - rubenC β lam i * u = u * (β / lam i) * (1 - 2 * (t * lam i)) := by
    rw [rubenC_def]
    have hlam_pos : lam i ≠ 0 := (hlam i).ne'
    have hinv : u * (1 - 2 * β * t) = 1 := inv_mul_cancel₀ htβ.ne'
    calc 1 - (1 - β / lam i) * u
        = u * (1 - 2 * β * t) - (1 - β / lam i) * u := by rw [hinv]
      _ = u * (β / lam i - 2 * β * t) := by ring
      _ = u * (β / lam i) * (1 - 2 * (t * lam i)) := by field_simp [hlam_pos]
  have hfactor (i : ι) :
      Real.sqrt (β / lam i) * u ^ (1 / 2 : ℝ) * (1 - rubenC β lam i * u) ^ (-(1 / 2 : ℝ)) =
        (1 - 2 * (t * lam i)) ^ (-(1 / 2 : ℝ)) := by
    have hlam_pos : 0 < lam i := hlam i
    have htl : 0 < 1 - 2 * (t * lam i) := by linarith [htlam i]
    have hcu : 0 < 1 - rubenC β lam i * u := by rw [h1c_eq i]; positivity
    have hsqrt : Real.sqrt (β / lam i) = (lam i / β) ^ (-(1 / 2 : ℝ)) := by
      rw [Real.sqrt_eq_rpow, ← inv_div (lam i) β, Real.inv_rpow (by positivity),
        Real.rpow_neg (by positivity)]
    have hu_rpow : (u⁻¹) ^ (-(1 / 2 : ℝ)) = u ^ (1 / 2 : ℝ) := by
      rw [Real.inv_rpow hu_pos.le, Real.rpow_neg hu_pos.le, inv_inv]
    have hprod_eq : (lam i / β) * u⁻¹ * (1 - rubenC β lam i * u) = 1 - 2 * (t * lam i) := by
      rw [h1c_eq i]
      have hu_mul : u⁻¹ * u = 1 := inv_mul_cancel₀ hu_pos.ne'
      have hdiv_mul : (lam i / β) * (β / lam i) = 1 := by field_simp [hβ.ne', hlam_pos.ne']
      calc (lam i / β) * u⁻¹ * (u * (β / lam i) * (1 - 2 * (t * lam i)))
          = ((lam i / β) * (β / lam i)) * (u⁻¹ * u) * (1 - 2 * (t * lam i)) := by ring
        _ = 1 * 1 * (1 - 2 * (t * lam i)) := by rw [hdiv_mul, hu_mul]
        _ = 1 - 2 * (t * lam i) := by ring
    rw [hsqrt, ← hu_rpow, ← Real.mul_rpow (by positivity) (inv_pos.mpr hu_pos).le,
      ← Real.mul_rpow (by positivity) hcu.le, hprod_eq]
  have hexp :
      Real.exp (-(∑ i, η i ^ 2) / 2) *
          Real.exp ((β / 2) * ∑ i, (η i ^ 2 / lam i) * u / (1 - rubenC β lam i * u)) =
        ∏ i : ι, Real.exp (η i ^ 2 * (t * lam i) / (1 - 2 * (t * lam i))) := by
    rw [← Real.exp_add, ← Real.exp_sum]
    congr 1
    rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hlam_pos : 0 < lam i := hlam i
    have htl : 0 < 1 - 2 * (t * lam i) := by linarith [htlam i]
    rw [h1c_eq i]
    have hlhs : -(η i ^ 2 / 2) + β / 2 * ((η i ^ 2 / lam i) * u /
        (u * (β / lam i) * (1 - 2 * (t * lam i)))) =
        (-(η i ^ 2) / 2) + (η i ^ 2 / 2) * (1 - 2 * (t * lam i))⁻¹ := by
      field_simp [hu_pos.ne', hβ.ne', hlam_pos.ne', htl.ne']
    rw [hlhs]
    refine mul_right_cancel₀ htl.ne' ?_
    have hinv : (1 - 2 * (t * lam i))⁻¹ * (1 - 2 * (t * lam i)) = 1 :=
      inv_mul_cancel₀ htl.ne'
    calc ((-(η i ^ 2) / 2) + (η i ^ 2 / 2) * (1 - 2 * (t * lam i))⁻¹) * (1 - 2 * (t * lam i))
        = -(η i ^ 2 / 2) * (1 - 2 * (t * lam i)) +
            (η i ^ 2 / 2) * ((1 - 2 * (t * lam i))⁻¹ * (1 - 2 * (t * lam i))) := by ring
      _ = -(η i ^ 2 / 2) * (1 - 2 * (t * lam i)) + η i ^ 2 / 2 := by rw [hinv, mul_one]
      _ = η i ^ 2 * (t * lam i) := by ring
      _ = η i ^ 2 * (t * lam i) * ((1 - 2 * (t * lam i))⁻¹ * (1 - 2 * (t * lam i))) := by
          rw [hinv, mul_one]
      _ = (η i ^ 2 * (t * lam i) / (1 - 2 * (t * lam i))) * (1 - 2 * (t * lam i)) := by ring
  calc u ^ ((Fintype.card ι : ℝ) / 2) *
        ((Real.exp (-(∑ i, η i ^ 2) / 2) * ∏ i, Real.sqrt (β / lam i)) *
          (∏ i, (1 - rubenC β lam i * u) ^ (-(1 / 2 : ℝ))) *
          Real.exp ((β / 2) * ∑ i, (η i ^ 2 / lam i) * u / (1 - rubenC β lam i * u)))
      = ((∏ i : ι, Real.sqrt (β / lam i)) * (∏ _i : ι, u ^ (1 / 2 : ℝ)) *
            (∏ i : ι, (1 - rubenC β lam i * u) ^ (-(1 / 2 : ℝ)))) *
          (Real.exp (-(∑ i, η i ^ 2) / 2) *
            Real.exp ((β / 2) * ∑ i, (η i ^ 2 / lam i) * u / (1 - rubenC β lam i * u))) := by
        rw [hu_card]
        ring
    _ = (∏ i : ι, Real.sqrt (β / lam i) * u ^ (1 / 2 : ℝ) *
            (1 - rubenC β lam i * u) ^ (-(1 / 2 : ℝ))) *
          ∏ i : ι, Real.exp (η i ^ 2 * (t * lam i) / (1 - 2 * (t * lam i))) := by
        rw [hexp]
        simp only [Finset.prod_mul_distrib]
    _ = (∏ i : ι, (1 - 2 * (t * lam i)) ^ (-(1 / 2 : ℝ))) *
          ∏ i : ι, Real.exp (η i ^ 2 * (t * lam i) / (1 - 2 * (t * lam i))) := by
        rw [Finset.prod_congr rfl fun i _ ↦ hfactor i]
    _ = ∏ i : ι, (1 - 2 * (t * lam i)) ^ (-(1 / 2 : ℝ)) *
          Real.exp (η i ^ 2 * (t * lam i) / (1 - 2 * (t * lam i))) := by
        rw [← Finset.prod_mul_distrib]

private lemma measurable_sum_mul_add_sq (lam η : ι → ℝ) :
    Measurable (fun y : ι → ℝ ↦ ∑ i, lam i * (y i + η i) ^ 2) :=
  Finset.measurable_sum _ fun i _ ↦
    measurable_const.mul (((measurable_pi_apply i).add measurable_const).pow_const 2)

private lemma mgf_sum_mul_add_sq_pi_gaussianReal (lam η : ι → ℝ) {t : ℝ}
    (htlam : ∀ i, t * lam i < 2⁻¹) :
    (∀ i, Integrable (fun y : ℝ ↦ Real.exp (t * (lam i * (y + η i) ^ 2)))
        (gaussianReal 0 1)) ∧
      mgf id
          ((Measure.pi fun _ : ι ↦ gaussianReal 0 1).map
            (fun y : ι → ℝ ↦ ∑ i, lam i * (y i + η i) ^ 2)) t =
        ∏ i : ι, (1 - 2 * (t * lam i)) ^ (-(1 / 2 : ℝ)) *
          Real.exp (η i ^ 2 * (t * lam i) / (1 - 2 * (t * lam i))) := by
  have hmgf_i (i : ι) :
      mgf (fun y : ℝ ↦ lam i * (y + η i) ^ 2) (gaussianReal 0 1) t =
        (1 - 2 * (t * lam i)) ^ (-(1 / 2 : ℝ)) *
          Real.exp (η i ^ 2 * (t * lam i) / (1 - 2 * (t * lam i))) := by
    have hmap : Measure.map (fun x : ℝ ↦ x + η i) (gaussianReal 0 1) = gaussianReal (η i) 1 := by
      rw [gaussianReal_map_add_const, zero_add]
    have hint_eq :
        ∫ y, Real.exp ((t * lam i) * (y + η i) ^ 2) ∂gaussianReal 0 1 =
          ∫ z, Real.exp ((t * lam i) * z ^ 2) ∂Measure.map (fun y : ℝ ↦ y + η i)
            (gaussianReal 0 1) := by
      have hm1 : AEMeasurable (fun y : ℝ ↦ y + η i) (gaussianReal 0 1) :=
        (measurable_id.add_const (η i)).aemeasurable
      have hm2 : AEStronglyMeasurable (fun z : ℝ ↦ Real.exp ((t * lam i) * z ^ 2))
          (Measure.map (fun y : ℝ ↦ y + η i) (gaussianReal 0 1)) :=
        (Real.continuous_exp.measurable.comp
          ((measurable_const_mul (t * lam i)).comp (measurable_id.pow_const 2)))
            |>.aestronglyMeasurable
      exact (integral_map hm1 hm2).symm
    have hm : mgf (fun y : ℝ ↦ lam i * (y + η i) ^ 2) (gaussianReal 0 1) t =
        mgf (fun z : ℝ ↦ z ^ 2) (gaussianReal (η i) 1) (t * lam i) := by
      rw [mgf, mgf]
      simp_rw [← mul_assoc]
      rw [hint_eq, hmap]
    rw [hm, TauCeti.Probability.mgf_sq_gaussianReal_one (η i) (htlam i),
      show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num]
  refine ⟨fun i ↦ mgf_pos_iff.mp ?_, ?_⟩
  · rw [hmgf_i i]
    have htl : 0 < 1 - 2 * (t * lam i) := by linarith [htlam i]
    positivity
  · rw [mgf_id_map (measurable_sum_mul_add_sq lam η).aemeasurable,
      TauCeti.mgf_sum_pi (fun i (u : ℝ) ↦ lam i * (u + η i) ^ 2)]
    exact Finset.prod_congr rfl fun i _ ↦ hmgf_i i

private theorem ruben_measure_and_nonneg [Nonempty ι] {β : ℝ} {lam : ι → ℝ} (η : ι → ℝ)
    (hβ : 0 < β) (hlam : ∀ i, 0 < lam i) (hc : ∀ i, |rubenC β lam i| < 1) :
    (∀ x, 0 ≤ rubenPDFReal β lam η x) ∧
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1).map
          (fun y : ι → ℝ ↦ ∑ i, lam i * (y i + η i) ^ 2) =
        volume.withDensity (rubenPDF β lam η) := by
  let f : ℝ → ℝ := rubenPDFReal β lam η
  let fPos : ℝ → ℝ := fun x ↦ max (f x) 0
  let fNeg : ℝ → ℝ := fun x ↦ max (-f x) 0
  let μQ : Measure ℝ :=
    (Measure.pi fun _ : ι ↦ gaussianReal 0 1).map
      (fun y : ι → ℝ ↦ ∑ i, lam i * (y i + η i) ^ 2)
  let ν1 : Measure ℝ := volume.withDensity fun x ↦ ENNReal.ofReal (fPos x)
  let νNeg : Measure ℝ := volume.withDensity fun x ↦ ENNReal.ofReal (fNeg x)
  let ν2 : Measure ℝ := μQ + νNeg
  have hf_meas : Measurable f := measurable_rubenPDFReal β lam η
  have hfPos_meas : Measurable fPos := hf_meas.max measurable_const
  have hfNeg_meas : Measurable fNeg := hf_meas.neg.max measurable_const
  have hμQ_prob : IsProbabilityMeasure μQ :=
    ⟨by rw [Measure.map_apply (measurable_sum_mul_add_sq lam η) MeasurableSet.univ]; simp⟩
  obtain ⟨ρ, hρ1, hρ_sum⟩ := exists_one_lt_summable_abs_rubenA_mul_pow η hc
  obtain ⟨R_gen, hR_gen1, hgen_sum⟩ := exists_one_lt_hasSum_rubenA_mul_pow_real η hc
  let R₁ : ℝ := min ρ R_gen
  have hR1_gt : 1 < R₁ := lt_min hρ1 hR_gen1
  let Lmax : ℝ := (Finset.univ : Finset ι).sup' Finset.univ_nonempty lam
  have hL_pos : 0 < Lmax :=
    lt_of_lt_of_le (hlam (Classical.arbitrary ι)) (Finset.le_sup' lam (Finset.mem_univ _))
  let δ : ℝ := min ((1 - R₁⁻¹) / (2 * β)) (1 / (2 * Lmax))
  have hR1_inv_pos : 0 < R₁⁻¹ := inv_pos.mpr (zero_lt_one.trans hR1_gt)
  have hR1_inv_lt : R₁⁻¹ < 1 := inv_lt_one_of_one_lt₀ hR1_gt
  have hδ_pos : 0 < δ := lt_min (div_pos (sub_pos.mpr hR1_inv_lt) (by positivity))
    (div_pos one_pos (by positivity))
  have h_data (t : ℝ) (ht : t ∈ Set.Ioo (-δ) δ) :
      Integrable (fun x ↦ fPos x * Real.exp (t * x)) volume ∧
        Integrable (fun x ↦ fNeg x * Real.exp (t * x)) volume ∧
        (∫ x, f x * Real.exp (t * x) =
          mgf id μQ t) ∧
        (∀ i, Integrable (fun y : ℝ ↦ Real.exp (t * (lam i * (y + η i) ^ 2)))
          (gaussianReal 0 1)) := by
    have ht_lt : t < δ := ht.2
    have htβ_lim : t < (1 - R₁⁻¹) / (2 * β) := lt_of_lt_of_le ht_lt (min_le_left _ _)
    have ht_lam_lim : t < 1 / (2 * Lmax) := lt_of_lt_of_le ht_lt (min_le_right _ _)
    have htβ : 0 < 1 - 2 * β * t := by
      have : 2 * β * t < 1 - R₁⁻¹ := (lt_div_iff₀' (by positivity)).mp htβ_lim
      linarith
    have hu_lt_R1 : (1 - 2 * β * t)⁻¹ < R₁ := by
      have : R₁⁻¹ < 1 - 2 * β * t := by
        have := (lt_div_iff₀' (by positivity)).mp htβ_lim
        linarith
      exact (inv_lt_comm₀ htβ (zero_lt_one.trans hR1_gt)).mpr this
    have htlam (i : ι) : t * lam i < 2⁻¹ := by
      have hli : lam i ≤ Lmax := Finset.le_sup' lam (Finset.mem_univ i)
      rcases le_or_gt t 0 with htle | htgt
      · exact lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg htle (hlam i).le) (by positivity)
      · have hprod : (1 / (2 * Lmax)) * Lmax = 2⁻¹ := by
          calc (1 / (2 * Lmax)) * Lmax = 2⁻¹ * (Lmax⁻¹ * Lmax) := by ring
            _ = 2⁻¹ * 1 := by rw [inv_mul_cancel₀ hL_pos.ne']
            _ = 2⁻¹ := mul_one _
        calc t * lam i ≤ t * Lmax := mul_le_mul_of_nonneg_left hli htgt.le
          _ < (1 / (2 * Lmax)) * Lmax := mul_lt_mul_of_pos_right ht_lam_lim hL_pos
          _ = 2⁻¹ := hprod
    obtain ⟨hpos, hneg, hint⟩ :=
      ruben_exp_integral_data η hβ hc hρ_sum htβ (hu_lt_R1.trans_le (min_le_left _ _))
    have hid := ruben_genFun_mgf_identity η hβ hlam hgen_sum htβ htlam
      (hu_lt_R1.trans_le (min_le_right _ _))
    obtain ⟨hgi, hmgf⟩ := mgf_sum_mul_add_sq_pi_gaussianReal lam η htlam
    exact ⟨hpos, hneg, hint.trans (hid.trans hmgf.symm), hgi⟩
  have h0_mem : (0 : ℝ) ∈ Set.Ioo (-δ) δ := ⟨neg_lt_zero.mpr hδ_pos, hδ_pos⟩
  obtain ⟨hpos0, hneg0, _, _⟩ := h_data 0 h0_mem
  have hfPos_int : Integrable fPos volume := by
    simpa only [zero_mul, Real.exp_zero, mul_one] using hpos0
  have hfNeg_int : Integrable fNeg volume := by
    simpa only [zero_mul, Real.exp_zero, mul_one] using hneg0
  have hν1_fin : IsFiniteMeasure ν1 := by
    refine ⟨?_⟩
    dsimp [ν1]
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hfPos_int (ae_of_all _ fun _ ↦ le_max_right _ _)]
    exact ENNReal.ofReal_lt_top
  have hνNeg_fin : IsFiniteMeasure νNeg := by
    refine ⟨?_⟩
    dsimp [νNeg]
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hfNeg_int (ae_of_all _ fun _ ↦ le_max_right _ _)]
    exact ENNReal.ofReal_lt_top
  have hν2_fin : IsFiniteMeasure ν2 :=
    ⟨by
      simp only [ν2, FunLike.coe_add, Pi.add_apply]
      exact ENNReal.add_lt_top.mpr ⟨hμQ_prob.measure_univ.trans_lt ENNReal.one_lt_top,
        hνNeg_fin.measure_univ_lt_top⟩⟩
  have hIoo_mem : Set.Ioo (-δ) δ ∈ 𝓝 (0 : ℝ) := isOpen_Ioo.mem_nhds h0_mem
  have hν1_exp : (0 : ℝ) ∈ interior (integrableExpSet id ν1) := by
    refine mem_interior.mpr ⟨Set.Ioo (-δ) δ, fun t ht ↦ ?_, isOpen_Ioo, h0_mem⟩
    simp only [integrableExpSet, Set.mem_ofPred_eq, id_eq]
    dsimp [ν1]
    rw [TauCeti.MeasureTheory.integrable_withDensity_ofReal_iff hfPos_meas.aemeasurable
      (ae_of_all _ fun _ ↦ le_max_right _ _)]
    simpa only [smul_eq_mul] using (h_data t ht).1
  have hmgf_eq : mgf id ν1 =ᶠ[𝓝 0] mgf id ν2 := by
    filter_upwards [hIoo_mem] with t ht
    obtain ⟨hpos_t, hneg_t, hmatch_t, hgi_t⟩ := h_data t ht
    have hμQ_int : Integrable (fun x : ℝ ↦ Real.exp (t * x)) μQ := by
      rw [integrable_map_measure (by fun_prop) (measurable_sum_mul_add_sq lam η).aemeasurable]
      change t ∈ integrableExpSet (fun y : ι → ℝ ↦ ∑ i, lam i * (y i + η i) ^ 2)
        (Measure.pi fun _ : ι ↦ gaussianReal 0 1)
      rw [TauCeti.integrableExpSet_sum_pi (fun i (u : ℝ) ↦ lam i * (u + η i) ^ 2)]
      exact Set.mem_iInter.mpr hgi_t
    have hνNeg_int : Integrable (fun x : ℝ ↦ Real.exp (t * x)) νNeg := by
      rw [TauCeti.MeasureTheory.integrable_withDensity_ofReal_iff hfNeg_meas.aemeasurable
        (ae_of_all _ fun _ ↦ le_max_right _ _)]
      simpa only [smul_eq_mul] using hneg_t
    have hm1 : mgf id ν1 t = ∫ x, fPos x * Real.exp (t * x) := by
      rw [mgf, TauCeti.MeasureTheory.integral_withDensity_ofReal hfPos_meas.aemeasurable
        (ae_of_all _ fun _ ↦ le_max_right _ _)]
      simp only [id_eq, smul_eq_mul]
    have hmNeg : mgf id νNeg t = ∫ x, fNeg x * Real.exp (t * x) := by
      rw [mgf, TauCeti.MeasureTheory.integral_withDensity_ofReal hfNeg_meas.aemeasurable
        (ae_of_all _ fun _ ↦ le_max_right _ _)]
      simp only [id_eq, smul_eq_mul]
    have hm2 : mgf id ν2 t = mgf id μQ t + mgf id νNeg t :=
      integral_add_measure hμQ_int hνNeg_int
    have hsub : (fun x ↦ f x * Real.exp (t * x)) =
        fun x ↦ fPos x * Real.exp (t * x) - fNeg x * Real.exp (t * x) := by
      ext x
      have hfn : f x = fPos x - fNeg x := by dsimp [fPos, fNeg]; linarith [max_neg_zero (f x)]
      rw [hfn, sub_mul]
    rw [hm1, hm2, hmNeg, ← hmatch_t, hsub, integral_sub hpos_t hneg_t]
    ring
  have hν_eq : ν1 = ν2 := TauCeti.Measure.ext_of_mgf hν1_exp hmgf_eq
  let S_neg : Set ℝ := {x : ℝ | f x < 0}
  have hS_meas : MeasurableSet S_neg := measurableSet_lt hf_meas measurable_const
  have hν1_S : ν1 S_neg = 0 := by
    rw [withDensity_apply _ hS_meas, setLIntegral_eq_zero_iff hS_meas hfPos_meas.ennreal_ofReal]
    refine ae_of_all _ fun x hx ↦ ?_
    have hf0 : fPos x = 0 := max_eq_right (le_of_lt hx)
    rw [hf0, ENNReal.ofReal_zero]
  have hνNeg_zero : νNeg = 0 := by
    have hsum_zero : μQ S_neg + νNeg S_neg = 0 := by
      change ν2 S_neg = 0
      rw [← hν_eq]
      exact hν1_S
    have hlint_S : ∫⁻ x in S_neg, ENNReal.ofReal (fNeg x) = 0 := by
      rw [← withDensity_apply _ hS_meas]
      exact (add_eq_zero.mp hsum_zero).2
    have hae_S : ∀ᵐ x ∂volume, x ∈ S_neg → ENNReal.ofReal (fNeg x) = 0 :=
      (setLIntegral_eq_zero_iff hS_meas hfNeg_meas.ennreal_ofReal).mp hlint_S
    have hae_all : (fun x ↦ ENNReal.ofReal (fNeg x)) =ᵐ[volume] 0 := by
      filter_upwards [hae_S] with x hx
      by_cases hxS : x ∈ S_neg
      · exact hx hxS
      · have hfx : 0 ≤ f x := not_lt.mp hxS
        have hf0 : fNeg x = 0 := max_eq_right (neg_nonpos.mpr hfx)
        simp [hf0]
    dsimp [νNeg]
    rw [withDensity_congr_ae hae_all, withDensity_zero]
  have hae_nn : ∀ᵐ x ∂volume, 0 ≤ f x := by
    have h0 : (volume.withDensity fun x ↦ ENNReal.ofReal (fNeg x)) Set.univ = 0 := by
      change νNeg Set.univ = 0
      rw [hνNeg_zero]
      simp
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      lintegral_eq_zero_iff hfNeg_meas.ennreal_ofReal] at h0
    filter_upwards [h0] with x hx
    have hf0 : fNeg x ≤ 0 := ENNReal.ofReal_eq_zero.mp hx
    have hnx : -f x ≤ 0 := le_trans (le_max_left _ _) hf0
    linarith
  have h_nn : ∀ x, 0 ≤ f x := by
    intro x
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · exact (rubenPDFReal_eq_zero_of_neg hx).ge
    · by_cases hcard : Fintype.card ι = 2
      · rw [show f 0 = rubenPDFReal β lam η 0 from rfl, rubenPDFReal_zero_of_card_eq_two hcard]
        exact div_nonneg (rubenA0_nonneg β lam η) (by positivity)
      · exact (rubenPDFReal_eq_zero_of_nonpos hcard le_rfl).ge
    · by_contra hlt
      push Not at hlt
      have hopen : IsOpen {y : ℝ | 0 < y ∧ f y < 0} := by
        rw [Metric.isOpen_iff]
        intro y ⟨hy0, hfy⟩
        have hIoi : Set.Ioi (0 : ℝ) ∈ 𝓝 y := (isOpen_Ioi (a := (0 : ℝ))).mem_nhds hy0
        have hcont : ContinuousAt f y :=
          (continuousOn_rubenPDFReal η hβ hc).continuousAt hIoi
        have hev : ∀ᶠ z in 𝓝 y, 0 < z ∧ f z < 0 :=
          Filter.Eventually.and hIoi (hcont.eventually_lt continuousAt_const hfy)
        obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hev
        exact ⟨ε, hε, hball⟩
      have hpos : 0 < volume {y : ℝ | 0 < y ∧ f y < 0} := hopen.measure_pos volume ⟨x, hx, hlt⟩
      have hzero : volume {y : ℝ | 0 < y ∧ f y < 0} = 0 :=
        measure_mono_null (fun y hy ↦ not_le.mpr hy.2) hae_nn
      exact hpos.ne' hzero
  refine ⟨h_nn, ?_⟩
  have hν1_eq : ν1 = volume.withDensity (rubenPDF β lam η) := by
    refine withDensity_congr_ae (ae_of_all _ fun x ↦ ?_)
    rw [rubenPDF_def]
    dsimp [fPos]
    rw [max_eq_left (h_nn x)]
  have hν2_eq : ν2 = μQ := by dsimp [ν2]; rw [hνNeg_zero, add_zero]
  exact hν2_eq.symm.trans (hν_eq.symm.trans hν1_eq)

/-- Ruben's real-valued density `rubenPDFReal β lam η` is pointwise nonnegative everywhere on
$\mathbb{R}$ whenever $\beta > 0$, $\lambda_i > 0$, and $|1 - \beta / \lambda_i| < 1$ for all
$i \in \iota$. -/
theorem rubenPDFReal_nonneg {β : ℝ} {lam : ι → ℝ} (η : ι → ℝ)
    (hβ : 0 < β) (hlam : ∀ i, 0 < lam i) (hc : ∀ i, |rubenC β lam i| < 1) (x : ℝ) :
    0 ≤ rubenPDFReal β lam η x := by
  rcases isEmpty_or_nonempty ι with _ | _
  · exact (rubenPDFReal_eq_zero_of_isEmpty β lam η x).ge
  · exact (ruben_measure_and_nonneg η hβ hlam hc).1 x

/-- **Ruben's distribution theorem (product Gaussian form)**: pushing forward the product of
i.i.d. standard Gaussian measures along $y \mapsto \sum_{i \in \iota} \lambda_i (y_i + \eta_i)^2$
yields `volume.withDensity (rubenPDF β lam η)`. -/
theorem map_sum_mul_add_sq_pi_gaussianReal [Nonempty ι] {β : ℝ} {lam : ι → ℝ} (η : ι → ℝ)
    (hβ : 0 < β) (hlam : ∀ i, 0 < lam i) (hc : ∀ i, |rubenC β lam i| < 1) :
    (Measure.pi fun _ : ι ↦ gaussianReal 0 1).map
        (fun y : ι → ℝ ↦ ∑ i, lam i * (y i + η i) ^ 2) =
      volume.withDensity (rubenPDF β lam η) :=
  (ruben_measure_and_nonneg η hβ hlam hc).2

/-- **Ruben's law theorem**: for independent standard Gaussian variables
$Y_i \sim \mathcal{N}(0,1)$, the weighted noncentral quadratic form
$\sum_{i \in \iota} \lambda_i (Y_i + \eta_i)^2$ has law `volume.withDensity (rubenPDF β lam η)`. -/
theorem hasLaw_sum_mul_add_sq_gaussian [Nonempty ι]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : ι → Ω → ℝ}
    {β : ℝ} {lam : ι → ℝ} (η : ι → ℝ)
    (hβ : 0 < β) (hlam : ∀ i, 0 < lam i) (hc : ∀ i, |rubenC β lam i| < 1)
    (hindep : iIndepFun Y P) (hlaw : ∀ i, HasLaw (Y i) (gaussianReal 0 1) P) :
    HasLaw (fun ω ↦ ∑ i, lam i * (Y i ω + η i) ^ 2)
      (volume.withDensity (rubenPDF β lam η)) P :=
  have hpush : HasLaw (fun y : ι → ℝ ↦ ∑ i, lam i * (y i + η i) ^ 2)
      (volume.withDensity (rubenPDF β lam η))
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1) :=
    ⟨(measurable_sum_mul_add_sq lam η).aemeasurable,
      map_sum_mul_add_sq_pi_gaussianReal η hβ hlam hc⟩
  hpush.comp (hindep.hasLaw_pi hlaw)

/-- The weighted noncentral Gaussian quadratic form $\sum_{i \in \iota} \lambda_i (Y_i + \eta_i)^2$
admits a Lebesgue probability density function (`HasPDF`). -/
theorem hasPDF_sum_mul_add_sq_gaussian [Nonempty ι]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : ι → Ω → ℝ}
    {β : ℝ} {lam : ι → ℝ} (η : ι → ℝ)
    (hβ : 0 < β) (hlam : ∀ i, 0 < lam i) (hc : ∀ i, |rubenC β lam i| < 1)
    (hindep : iIndepFun Y P) (hlaw : ∀ i, HasLaw (Y i) (gaussianReal 0 1) P) :
    HasPDF (fun ω ↦ ∑ i, lam i * (Y i ω + η i) ^ 2) P volume :=
  (hasLaw_sum_mul_add_sq_gaussian η hβ hlam hc hindep hlaw).hasPDF
    (measurable_rubenPDF β lam η).aemeasurable

/-- The Lebesgue PDF of $\sum_{i \in \iota} \lambda_i (Y_i + \eta_i)^2$ agrees almost everywhere
with `rubenPDF β lam η`. -/
theorem pdf_eq_rubenPDF_sum_mul_add_sq_gaussian [Nonempty ι]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : ι → Ω → ℝ}
    {β : ℝ} {lam : ι → ℝ} (η : ι → ℝ)
    (hβ : 0 < β) (hlam : ∀ i, 0 < lam i) (hc : ∀ i, |rubenC β lam i| < 1)
    (hindep : iIndepFun Y P) (hlaw : ∀ i, HasLaw (Y i) (gaussianReal 0 1) P) :
    pdf (fun ω ↦ ∑ i, lam i * (Y i ω + η i) ^ 2) P volume =ᵐ[volume] rubenPDF β lam η :=
  (hasLaw_sum_mul_add_sq_gaussian η hβ hlam hc hindep hlaw).pdf_eq
    (measurable_rubenPDF β lam η).aemeasurable

private lemma map_add_left_withDensity_real (g : ℝ → ℝ≥0∞) (c₀ : ℝ) :
    (volume.withDensity g).map (fun x : ℝ ↦ c₀ + x) =
      volume.withDensity fun x ↦ g (x - c₀) := by
  ext s hs
  have hT : Measurable (fun x : ℝ ↦ c₀ + x) := measurable_const_add c₀
  rw [Measure.map_apply hT hs, withDensity_apply _ (hT hs), withDensity_apply _ hs]
  have hind : ((fun x : ℝ ↦ c₀ + x) ⁻¹' s).indicator g =
      fun x ↦ (s.indicator (fun y ↦ g (y - c₀))) (c₀ + x) := by
    ext x
    by_cases hx : c₀ + x ∈ s <;> simp [Set.indicator, hx]
  calc ∫⁻ x in (fun x : ℝ ↦ c₀ + x) ⁻¹' s, g x
      = ∫⁻ x, ((fun x : ℝ ↦ c₀ + x) ⁻¹' s).indicator g x := (lintegral_indicator (hT hs) g).symm
    _ = ∫⁻ x, (s.indicator (fun y ↦ g (y - c₀))) (c₀ + x) := by rw [hind]
    _ = ∫⁻ y, s.indicator (fun y ↦ g (y - c₀)) y :=
        lintegral_add_left_eq_self (s.indicator fun y ↦ g (y - c₀)) c₀
    _ = ∫⁻ y in s, g (y - c₀) := lintegral_indicator hs _

/-- **Shifted Ruben's law**: $c_0 + \sum_{i \in \iota} \lambda_i (Y_i + \eta_i)^2$ has law
`volume.withDensity (fun x ↦ rubenPDF β lam η (x - c₀))`. -/
theorem hasLaw_const_add_sum_mul_add_sq_gaussian [Nonempty ι]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : ι → Ω → ℝ}
    {β : ℝ} {lam : ι → ℝ} (η : ι → ℝ) (c₀ : ℝ)
    (hβ : 0 < β) (hlam : ∀ i, 0 < lam i) (hc : ∀ i, |rubenC β lam i| < 1)
    (hindep : iIndepFun Y P) (hlaw : ∀ i, HasLaw (Y i) (gaussianReal 0 1) P) :
    HasLaw (fun ω ↦ c₀ + ∑ i, lam i * (Y i ω + η i) ^ 2)
      (volume.withDensity (fun x ↦ rubenPDF β lam η (x - c₀))) P :=
  have hshift : HasLaw (fun x : ℝ ↦ c₀ + x)
      (volume.withDensity (fun x ↦ rubenPDF β lam η (x - c₀)))
      (volume.withDensity (rubenPDF β lam η)) :=
    ⟨(measurable_const_add c₀).aemeasurable,
      map_add_left_withDensity_real (rubenPDF β lam η) c₀⟩
  hshift.comp (hasLaw_sum_mul_add_sq_gaussian η hβ hlam hc hindep hlaw)

/-- The shifted weighted noncentral Gaussian quadratic form
$c_0 + \sum_i \lambda_i (Y_i + \eta_i)^2$ admits a Lebesgue PDF (`HasPDF`). -/
theorem hasPDF_const_add_sum_mul_add_sq_gaussian [Nonempty ι]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : ι → Ω → ℝ}
    {β : ℝ} {lam : ι → ℝ} (η : ι → ℝ) (c₀ : ℝ)
    (hβ : 0 < β) (hlam : ∀ i, 0 < lam i) (hc : ∀ i, |rubenC β lam i| < 1)
    (hindep : iIndepFun Y P) (hlaw : ∀ i, HasLaw (Y i) (gaussianReal 0 1) P) :
    HasPDF (fun ω ↦ c₀ + ∑ i, lam i * (Y i ω + η i) ^ 2) P volume :=
  (hasLaw_const_add_sum_mul_add_sq_gaussian η c₀ hβ hlam hc hindep hlaw).hasPDF
    ((measurable_rubenPDF β lam η).comp (measurable_id.sub measurable_const)).aemeasurable

/-- The Lebesgue PDF of $c_0 + \sum_{i \in \iota} \lambda_i (Y_i + \eta_i)^2$ agrees almost
everywhere with `fun x ↦ rubenPDF β lam η (x - c₀)`. -/
theorem pdf_eq_rubenPDF_const_add_sum_mul_add_sq_gaussian [Nonempty ι]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : ι → Ω → ℝ}
    {β : ℝ} {lam : ι → ℝ} (η : ι → ℝ) (c₀ : ℝ)
    (hβ : 0 < β) (hlam : ∀ i, 0 < lam i) (hc : ∀ i, |rubenC β lam i| < 1)
    (hindep : iIndepFun Y P) (hlaw : ∀ i, HasLaw (Y i) (gaussianReal 0 1) P) :
    pdf (fun ω ↦ c₀ + ∑ i, lam i * (Y i ω + η i) ^ 2) P volume =ᵐ[volume]
      fun x ↦ rubenPDF β lam η (x - c₀) :=
  (hasLaw_const_add_sum_mul_add_sq_gaussian η c₀ hβ hlam hc hindep hlaw).pdf_eq
    ((measurable_rubenPDF β lam η).comp (measurable_id.sub measurable_const)).aemeasurable

end Distributions

end ProbabilityTheory
