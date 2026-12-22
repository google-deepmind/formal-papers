module

public import Mathlib.Analysis.Analytic.Order
public import Mathlib.MeasureTheory.Integral.CircleAverage
public import TauCeti.Analysis.Complex.Conformal.Hyperbolic.Triangle

import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.Schwarz
import TauCeti.Analysis.Analytic.ExtractZeros
import TauCeti.Analysis.Complex.Conformal.Hurwitz
import TauCeti.Analysis.Complex.Conformal.SchwarzPick.Derivative

/-!
# Kobayashi Hyperbolicity, Subharmonic Liouville Theory, and Orbifold Discs

Reusable complex-analytic and hyperbolic-geometry infrastructure on `ℂ` and abstract spaces:
1. Local sub-mean-value functions on `ℂ`, strict mean-value rigidity for sums of squared moduli
   of analytic functions, the compact maximum principle, and the subharmonic Liouville theorem.
2. Elementary real telescoping bound and the orbifold logarithmic-derivative estimate on discs.
3. Stability of lower bounds on zero multiplicities under locally uniform limits via Rouché/Hurwitz.
4. Abstract Kobayashi pseudo-distance `kobayashiDist`, non-existence of nonconstant entire maps
   into Kobayashi-hyperbolic spaces, and the Brody Möbius reparametrization lemma.
5. Concrete `[Nontrivial]` positive and separation witnesses.

## Main declarations

* `Complex.IsLocSubMeanValue`, `Complex.isLocSubMeanValue_norm_sq_of_differentiableOn`,
  `Complex.circleAverage_log_norm_sub_eq_of_mem_compl`,
  `Complex.eqOn_const_of_sum_smul_norm_sq_eq_const`,
  `Complex.exists_mem_frontier_le_of_isLocSubMeanValue`,
  `Complex.const_of_isLocSubMeanValue_bddAbove`.
* `Complex.sum_mul_pow_sub_one_mul_one_sub_le_one`, `Complex.orbifold_logDeriv_bound`.
* `Complex.HasZeroMultiplicityGe`, `Complex.hasZeroMultiplicityGe_of_tendstoLocallyUniformlyOn`.
* `Complex.kobayashiDist`, `Complex.kobayashiDist_self`, `Complex.kobayashiDist_symm`,
  `Complex.kobayashiDist_triangle`, `Complex.kobayashiDist_map_le`,
  `Complex.not_exists_nonconst_entire_of_kobayashiHyperbolic`, `Complex.exists_brody_reparam`.
* `Complex.exists_orbifold_logDeriv_bound_witness`,
  `Complex.exists_const_and_nonconst_isLocSubMeanValue_witness`,
  `Complex.kobayashiDist_unitDisc_zero_half_pos`.

## References

* Oscar Ortega-Moreno, *The complex plank problem, revisited*, arXiv:2111.03961 (2021) (source
  licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate

namespace Complex

/-! ### 1. Local sub-mean-value theory and the subharmonic Liouville theorem -/

/-- A real-valued function `u : ℂ → ℝ` satisfies the local circle sub-mean-value property on
`U ⊆ ℂ` if every `z ∈ U` admits `δ > 0` with `closedBall z δ ⊆ U` such that `u z` is bounded
above by the circle average of `u` on every circle around `z` of radius `r ∈ (0, δ)`. -/
def IsLocSubMeanValue (u : ℂ → ℝ) (U : Set ℂ) : Prop :=
  ∀ z ∈ U, ∃ δ > 0, closedBall z δ ⊆ U ∧ ∀ r ∈ Ioo (0 : ℝ) δ,
    u z ≤ (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), u (z + r * exp (I * θ))

lemma isLocSubMeanValue_def (u : ℂ → ℝ) (U : Set ℂ) :
    IsLocSubMeanValue u U =
      (∀ z ∈ U, ∃ δ > 0, closedBall z δ ⊆ U ∧ ∀ r ∈ Ioo (0 : ℝ) δ,
        u z ≤ (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), u (z + r * exp (I * θ))) := by
  rfl

@[grind =]
lemma isLocSubMeanValue_iff (u : ℂ → ℝ) (U : Set ℂ) :
    IsLocSubMeanValue u U ↔
      ∀ z ∈ U, ∃ δ > 0, closedBall z δ ⊆ U ∧ ∀ r ∈ Ioo (0 : ℝ) δ,
        u z ≤ (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), u (z + r * exp (I * θ)) := by
  rfl

private lemma circleAverage_eq_inv_two_pi_mul_integral (u : ℂ → ℝ) (z : ℂ) (r : ℝ) :
    Real.circleAverage u z r =
      (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), u (z + r * exp (I * θ)) := by
  rw [Real.circleAverage_def, smul_eq_mul]
  congr 1; exact intervalIntegral.integral_congr fun θ _ ↦ by simp only [circleMap, mul_comm I ↑θ]

private lemma isLocSubMeanValue_mono_open {u : ℂ → ℝ} {U V : Set ℂ}
    (hV : IsLocSubMeanValue u V) (hU : IsOpen U) (hUV : U ⊆ V) : IsLocSubMeanValue u U := by
  intro z hz
  obtain ⟨δ, hδ, -, havg⟩ := hV z (hUV hz)
  obtain ⟨δ', hδ', hsub'⟩ := Metric.isOpen_iff.mp hU z hz
  exact ⟨min δ (δ' / 2), lt_min hδ (half_pos hδ'),
    (closedBall_subset_ball ((min_le_right _ _).trans_lt (half_lt_self hδ'))).trans hsub',
    fun r hr ↦ havg r ⟨hr.1, hr.2.trans_le (min_le_left _ _)⟩⟩

/-- Constant functions satisfy `IsLocSubMeanValue` on any open set `U`. -/
theorem isLocSubMeanValue_const (c : ℝ) {U : Set ℂ} (hU : IsOpen U) :
    IsLocSubMeanValue (fun _ ↦ c) U := fun z hz ↦ by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU z hz
  refine ⟨δ / 2, half_pos hδ, (closedBall_subset_ball (half_lt_self hδ)).trans hball, fun _ _ ↦ ?_⟩
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul,
    inv_mul_cancel_left₀ Real.two_pi_pos.ne']

private lemma circle_integrable_of_continuousOn {u : ℂ → ℝ} {z : ℂ} {r : ℝ} (hr : 0 ≤ r)
    (hu : ContinuousOn u (closedBall z r)) :
    IntervalIntegrable (fun θ : ℝ ↦ u (z + r * exp (I * θ))) volume 0 (2 * Real.pi) := by
  refine (hu.comp_continuous (by fun_prop) fun θ ↦ ?_).intervalIntegrable 0 (2 * Real.pi)
  rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg hr, mul_comm I _, Complex.norm_exp_ofReal_mul_I, mul_one]

/-- `IsLocSubMeanValue` is closed under addition for functions continuous on `U`. -/
theorem IsLocSubMeanValue.add {u v : ℂ → ℝ} {U : Set ℂ}
    (hu : IsLocSubMeanValue u U) (hv : IsLocSubMeanValue v U)
    (huc : ContinuousOn u U) (hvc : ContinuousOn v U) :
    IsLocSubMeanValue (fun z ↦ u z + v z) U := fun z hz ↦ by
  obtain ⟨δ₁, hδ₁, hsub₁, havg₁⟩ := hu z hz
  obtain ⟨δ₂, hδ₂, hsub₂, havg₂⟩ := hv z hz
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂,
    (closedBall_subset_closedBall (min_le_left _ _)).trans hsub₁, fun r hr ↦ ?_⟩
  have hsubr : closedBall z r ⊆ U := (closedBall_subset_closedBall hr.2.le).trans
    ((closedBall_subset_closedBall (min_le_left _ _)).trans hsub₁)
  rw [intervalIntegral.integral_add (circle_integrable_of_continuousOn hr.1.le (huc.mono hsubr))
    (circle_integrable_of_continuousOn hr.1.le (hvc.mono hsubr)), mul_add]
  exact add_le_add (havg₁ r ⟨hr.1, hr.2.trans_le (min_le_left _ _)⟩)
    (havg₂ r ⟨hr.1, hr.2.trans_le (min_le_right _ _)⟩)

/-- `IsLocSubMeanValue` is closed under nonnegative scalar multiplication. -/
theorem IsLocSubMeanValue.const_smul {u : ℂ → ℝ} {U : Set ℂ} (hu : IsLocSubMeanValue u U)
    {c : ℝ} (hc : 0 ≤ c) : IsLocSubMeanValue (fun z ↦ c * u z) U := fun z hz ↦ by
  obtain ⟨δ, hδ, hsub, havg⟩ := hu z hz
  refine ⟨δ, hδ, hsub, fun r hr ↦ ?_⟩
  rw [intervalIntegral.integral_const_mul, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (havg r hr) hc

/-- `IsLocSubMeanValue` is closed under finite sums of functions continuous on an open set `U`. -/
theorem IsLocSubMeanValue.sum {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℝ} {U : Set ℂ}
    (hU : IsOpen U) (hf : ∀ i ∈ s, IsLocSubMeanValue (f i) U)
    (hfc : ∀ i ∈ s, ContinuousOn (f i) U) :
    IsLocSubMeanValue (fun z ↦ ∑ i ∈ s, f i z) U := by
  classical
  suffices h : IsLocSubMeanValue (fun z ↦ ∑ i ∈ s, f i z) U ∧
      ContinuousOn (fun z ↦ ∑ i ∈ s, f i z) U from h.1
  induction s using Finset.induction_on with
  | empty => exact ⟨by simpa using isLocSubMeanValue_const 0 hU, by simpa using continuousOn_const⟩
  | @insert i s hi ih =>
    obtain ⟨hsub_s, hcont_s⟩ := ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
      (fun j hj ↦ hfc j (Finset.mem_insert_of_mem hj))
    have hsum_eq : (fun z ↦ ∑ j ∈ insert i s, f j z) = fun z ↦ f i z + ∑ j ∈ s, f j z :=
      funext fun _ ↦ Finset.sum_insert hi
    rw [hsum_eq]
    exact ⟨(hf i (Finset.mem_insert_self i s)).add hsub_s (hfc i (Finset.mem_insert_self i s))
      hcont_s, (hfc i (Finset.mem_insert_self i s)).add hcont_s⟩

private lemma circleAverage_norm_sub_sq_eq {h : ℂ → ℂ} {z : ℂ} {r : ℝ} (hr : 0 < r)
    (hh : DifferentiableOn ℂ h (closedBall z r)) :
    Real.circleAverage (fun w ↦ ‖h w - h z‖ ^ 2) z r =
      Real.circleAverage (fun w ↦ ‖h w‖ ^ 2) z r - ‖h z‖ ^ 2 := by
  have hcont : ContinuousOn h (sphere z |r|) := by
    rw [abs_of_pos hr]; exact hh.continuousOn.mono sphere_subset_closedBall
  have hc1 : CircleIntegrable (fun w ↦ ‖h w‖ ^ 2) z r := (hcont.norm.pow 2).circleIntegrable'
  have hc2 : CircleIntegrable (fun w ↦ (h w * starRingEnd ℂ (h z)).re) z r :=
    (Complex.continuous_re.comp_continuousOn (hcont.mul continuousOn_const)).circleIntegrable'
  have havg_h : Real.circleAverage h z r = h z :=
    (show DiffContOnCl ℂ h (ball z |r|) from by
      rw [abs_of_pos hr]
      exact ⟨hh.mono ball_subset_closedBall,
        hh.continuousOn.mono closure_ball_subset_closedBall⟩).circleAverage
  have hlin : Real.circleAverage (fun w ↦ (h w * starRingEnd ℂ (h z)).re) z r = ‖h z‖ ^ 2 := by
    let L : ℂ →L[ℝ] ℝ := Complex.reCLM.comp
      (ContinuousLinearMap.mulLeftRight ℝ ℂ 1 (starRingEnd ℂ (h z)))
    have hcomp : L ∘ h = fun w ↦ (h w * starRingEnd ℂ (h z)).re := by ext w; simp [L]
    rw [← hcomp, L.circleAverage_comp_comm hcont.circleIntegrable', havg_h]
    simp [L, Complex.mul_conj, Complex.normSq_eq_norm_sq]; norm_cast
  have hc2_mul : CircleIntegrable (fun w ↦ 2 * (h w * starRingEnd ℂ (h z)).re) z r := by
    simpa [CircleIntegrable] using IntervalIntegrable.const_mul hc2 2
  have hcc : CircleIntegrable (fun _ ↦ ‖h z‖ ^ 2) z r := circleIntegrable_const _ z r
  have hsplit : (fun w ↦ ‖h w - h z‖ ^ 2) =
      (fun w ↦ ‖h w‖ ^ 2) - ((fun w ↦ 2 * (h w * starRingEnd ℂ (h z)).re) - fun _ ↦ ‖h z‖ ^ 2) := by
    ext w; have hsq := Complex.normSq_sub (h w) (h z)
    simp only [Pi.sub_apply, Complex.normSq_eq_norm_sq, mul_re, conj_re, conj_im, mul_neg,
      sub_neg_eq_add] at hsq ⊢; linarith
  rw [hsplit, Real.circleAverage_sub hc1 (hc2_mul.sub hcc), Real.circleAverage_sub hc2_mul hcc,
    show (fun w ↦ 2 * (h w * starRingEnd ℂ (h z)).re) =
      fun w ↦ (2 : ℝ) • (h w * starRingEnd ℂ (h z)).re from rfl,
    Real.circleAverage_fun_smul, smul_eq_mul, hlin, Real.circleAverage_const]; ring

/-- For any function `h : ℂ → ℂ` complex-differentiable on an open set `U`, `z ↦ ‖h z‖ ^ 2`
satisfies `IsLocSubMeanValue` on `U`. -/
theorem isLocSubMeanValue_norm_sq_of_differentiableOn {h : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hh : DifferentiableOn ℂ h U) : IsLocSubMeanValue (fun z ↦ ‖h z‖ ^ 2) U := fun z hz ↦ by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU z hz
  refine ⟨δ / 2, half_pos hδ, (closedBall_subset_ball (half_lt_self hδ)).trans hball,
    fun r hr ↦ ?_⟩
  rw [← circleAverage_eq_inv_two_pi_mul_integral (fun w ↦ ‖h w‖ ^ 2) z r]
  have hdiff := circleAverage_norm_sub_sq_eq hr.1
    (hh.mono ((closedBall_subset_ball (hr.2.trans (half_lt_self hδ))).trans hball))
  have hnn : 0 ≤ Real.circleAverage (fun w ↦ ‖h w - h z‖ ^ 2) z r :=
    Real.circleAverage_nonneg_of_nonneg fun _ _ ↦ sq_nonneg _
  dsimp only; linarith

/-- For any function `h : ℂ → ℂ` analytic on `U`, `z ↦ ‖h z‖ ^ 2` satisfies `IsLocSubMeanValue`
on `U` whenever `U` is open. -/
theorem isLocSubMeanValue_norm_sq_of_analyticOnNhd {h : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hh : AnalyticOnNhd ℂ h U) : IsLocSubMeanValue (fun z ↦ ‖h z‖ ^ 2) U :=
  isLocSubMeanValue_norm_sq_of_differentiableOn hU hh.differentiableOn

/-- Exact circle mean-value equality for `z ↦ Real.log ‖z - z₀‖` on any circle whose closed disc
avoids `z₀`. -/
theorem circleAverage_log_norm_sub_eq_of_mem_compl {z₀ z : ℂ} {r : ℝ} (hr : |r| < ‖z - z₀‖) :
    Real.circleAverage (fun w ↦ Real.log ‖w - z₀‖) z r = Real.log ‖z - z₀‖ :=
  AnalyticOnNhd.circleAverage_log_norm_of_ne_zero (analyticOnNhd_id.sub analyticOnNhd_const)
    fun w hw h0 ↦ by
      rw [mem_closedBall, dist_eq_norm] at hw
      rw [sub_eq_zero] at h0; subst h0; rw [norm_sub_rev] at hw; linarith

/-- `z ↦ Real.log ‖z - z₀‖` satisfies `IsLocSubMeanValue` on `{z₀}ᶜ`. -/
theorem isLocSubMeanValue_log_norm_sub (z₀ : ℂ) :
    IsLocSubMeanValue (fun z ↦ Real.log ‖z - z₀‖) ({z₀}ᶜ) := fun z hz ↦ by
  have hpos : 0 < ‖z - z₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (mem_compl_singleton_iff.mp hz))
  refine ⟨‖z - z₀‖ / 2, half_pos hpos, fun w hw hmem ↦ ?_, fun r hr ↦ ?_⟩
  · rw [mem_singleton_iff] at hmem; subst hmem
    rw [mem_closedBall, dist_eq_norm, norm_sub_rev] at hw; linarith
  · rw [← circleAverage_eq_inv_two_pi_mul_integral (fun w ↦ Real.log ‖w - z₀‖) z r,
      circleAverage_log_norm_sub_eq_of_mem_compl (by rw [abs_of_pos hr.1]; linarith [hr.2])]

/-- `z ↦ -Real.log ‖z - z₀‖` satisfies `IsLocSubMeanValue` on `{z₀}ᶜ`. -/
theorem isLocSubMeanValue_neg_log_norm_sub (z₀ : ℂ) :
    IsLocSubMeanValue (fun z ↦ -Real.log ‖z - z₀‖) ({z₀}ᶜ) := fun z hz ↦ by
  have hpos : 0 < ‖z - z₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (mem_compl_singleton_iff.mp hz))
  refine ⟨‖z - z₀‖ / 2, half_pos hpos, fun w hw hmem ↦ ?_, fun r hr ↦ ?_⟩
  · rw [mem_singleton_iff] at hmem; subst hmem
    rw [mem_closedBall, dist_eq_norm, norm_sub_rev] at hw; linarith
  · rw [← circleAverage_eq_inv_two_pi_mul_integral (fun w ↦ -Real.log ‖w - z₀‖) z r]
    have hsmul : Real.circleAverage (fun w ↦ -Real.log ‖w - z₀‖) z r =
        -Real.circleAverage (fun w ↦ Real.log ‖w - z₀‖) z r := by
      simpa using Real.circleAverage_fun_smul (a := (-1 : ℝ)) (f := fun w ↦ Real.log ‖w - z₀‖)
        (c := z) (R := r)
    rw [hsmul, circleAverage_log_norm_sub_eq_of_mem_compl
      (by rw [abs_of_pos hr.1]; linarith [hr.2])]

private lemma eq_zero_of_nonneg_continuous_integral_eq_zero {g : ℝ → ℝ} (hg : Continuous g)
    (hgnn : ∀ θ, 0 ≤ g θ) (hint : ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ = 0)
    {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) (2 * Real.pi)) : g θ = 0 := by
  have hsupp : Function.support g ∩ Ioo 0 (2 * Real.pi) = ∅ := by
    by_contra hne; rw [← Ne, Set.ne_empty_iff_nonempty] at hne
    have hpos : 0 < ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ := by
      rw [intervalIntegral.integral_pos_iff_support_of_nonneg_ae
        (Filter.Eventually.of_forall hgnn) (hg.intervalIntegrable _ _)]
      exact ⟨Real.two_pi_pos, lt_of_lt_of_le
        ((hg.isOpen_support.inter isOpen_Ioo).measure_pos volume hne)
        (measure_mono (inter_subset_inter_right _ Ioo_subset_Ioc_self))⟩
    linarith
  have hIoo : ∀ x ∈ Ioo 0 (2 * Real.pi), g x = 0 := fun x hx ↦ by
    by_contra hx0; have : x ∈ Function.support g ∩ Ioo 0 (2 * Real.pi) := ⟨hx0, hx⟩
    rw [hsupp] at this; exact this
  exact (isClosed_eq hg continuous_const).closure_subset_iff.mpr hIoo
    ((closure_Ioo Real.two_pi_pos.ne) ▸ hθ)

/-- **Strict mean-value rigidity**: if finitely many analytic functions `h i` on `ball z₀ δ`
have positively weighted sum `∑ i, c i * ‖h i z‖ ^ 2` constant on `ball z₀ δ`, then every `h i`
is constant on `ball z₀ δ`. -/
theorem eqOn_const_of_sum_smul_norm_sq_eq_const {ι : Type*} [Fintype ι] {h : ι → ℂ → ℂ}
    {c : ι → ℝ} (hc : ∀ i, 0 < c i) {z₀ : ℂ} {δ : ℝ}
    (hh : ∀ i, AnalyticOnNhd ℂ (h i) (ball z₀ δ))
    {C : ℝ} (hconst : ∀ z ∈ ball z₀ δ, (∑ i, c i * ‖h i z‖ ^ 2) = C) :
    ∀ i, EqOn (h i) (fun _ ↦ h i z₀) (ball z₀ δ) := by
  intro i w hw
  by_cases hw0 : w = z₀
  · subst hw0; rfl
  let r : ℝ := dist w z₀
  have hr : 0 < r := dist_pos.mpr hw0
  have hsub : closedBall z₀ r ⊆ ball z₀ δ := closedBall_subset_ball (mem_ball.mp hw)
  have hdiff (j : ι) : DifferentiableOn ℂ (h j) (closedBall z₀ r) :=
    (hh j).differentiableOn.mono hsub
  have hint (j : ι) : CircleIntegrable (fun ζ ↦ c j * ‖h j ζ‖ ^ 2) z₀ r := by
    have hcont : ContinuousOn (h j) (sphere z₀ |r|) := by
      rw [abs_of_pos hr]; exact (hdiff j).continuousOn.mono sphere_subset_closedBall
    exact (continuousOn_const.mul (hcont.norm.pow 2)).circleIntegrable'
  have hsum_avg : (∑ j, c j * Real.circleAverage (fun ζ ↦ ‖h j ζ - h j z₀‖ ^ 2) z₀ r) = 0 := by
    have hterm (j : ι) : c j * Real.circleAverage (fun ζ ↦ ‖h j ζ - h j z₀‖ ^ 2) z₀ r =
        Real.circleAverage (fun ζ ↦ c j * ‖h j ζ‖ ^ 2) z₀ r - c j * ‖h j z₀‖ ^ 2 := by
      rw [circleAverage_norm_sub_sq_eq hr (hdiff j), mul_sub,
        ← smul_eq_mul (c j), ← Real.circleAverage_fun_smul]; rfl
    rw [show (∑ j, c j * Real.circleAverage (fun ζ ↦ ‖h j ζ - h j z₀‖ ^ 2) z₀ r) =
      (∑ j, Real.circleAverage (fun ζ ↦ c j * ‖h j ζ‖ ^ 2) z₀ r) - ∑ j, c j * ‖h j z₀‖ ^ 2 by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ ↦ hterm j,
      ← Real.circleAverage_fun_sum fun j _ ↦ hint j,
      Real.circleAverage_const_on_circle fun ζ hζ ↦
        hconst ζ (hsub (sphere_subset_closedBall (by rwa [abs_of_pos hr] at hζ))),
      hconst z₀ (mem_ball_self (hr.trans (mem_ball.mp hw))), sub_self]
  have hi_eq0 : c i * Real.circleAverage (fun ζ ↦ ‖h i ζ - h i z₀‖ ^ 2) z₀ r = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_nonneg (hc j).le
      (Real.circleAverage_nonneg_of_nonneg fun _ _ ↦ sq_nonneg _)).mp hsum_avg i (Finset.mem_univ i)
  have havg0 : Real.circleAverage (fun ζ ↦ ‖h i ζ - h i z₀‖ ^ 2) z₀ r = 0 :=
    (mul_eq_zero.mp hi_eq0).resolve_left (hc i).ne'
  have hint0 : ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖h i (circleMap z₀ r θ) - h i z₀‖ ^ 2 = 0 := by
    rw [Real.circleAverage_def, smul_eq_mul, mul_eq_zero] at havg0
    exact havg0.resolve_left (inv_ne_zero Real.two_pi_pos.ne')
  have hg_cont : Continuous (fun θ : ℝ ↦ ‖h i (circleMap z₀ r θ) - h i z₀‖ ^ 2) :=
    (((hdiff i).continuousOn.comp_continuous (by fun_prop) fun θ ↦
      sphere_subset_closedBall (circleMap_mem_sphere z₀ hr.le θ)).sub continuous_const).norm.pow 2
  have hw_sp : w ∈ sphere z₀ |r| := by rw [mem_sphere, abs_of_pos hr]
  rw [← image_circleMap_Ioc] at hw_sp; rcases hw_sp with ⟨θ, hθ, hcm_eq⟩
  have hsq0 : ‖h i (circleMap z₀ r θ) - h i z₀‖ ^ 2 = 0 :=
    eq_zero_of_nonneg_continuous_integral_eq_zero hg_cont
      (fun _ ↦ sq_nonneg _) hint0 (Ioc_subset_Icc_self hθ)
  rw [hcm_eq] at hsq0
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0))

/-- **Maximum Principle on compact sets**: if `K : Set ℂ` is compact, `u : ℂ → ℝ` is continuous on
`K`, and `IsLocSubMeanValue u (interior K)`, then every `z ∈ K` is bounded above by `u w` for some
`w ∈ frontier K`. -/
theorem exists_mem_frontier_le_of_isLocSubMeanValue {K : Set ℂ} (hK : IsCompact K) {u : ℂ → ℝ}
    (huc : ContinuousOn u K) (hu : IsLocSubMeanValue u (interior K)) :
    ∀ z ∈ K, ∃ w ∈ frontier K, u z ≤ u w := by
  intro z hz
  obtain ⟨z₀, hz₀, hmax⟩ := hK.exists_isMaxOn ⟨z, hz⟩ huc
  by_contra hno; push Not at hno
  have hlt_fr : ∀ w ∈ frontier K, u w < u z₀ := fun w hw ↦ lt_of_lt_of_le (hno w hw) (hmax hz)
  let A : Set ℂ := K ∩ u ⁻¹' {u z₀}
  have hA_cpt : IsCompact A := hK.of_isClosed_subset
    (huc.preimage_isClosed_of_isClosed hK.isClosed isClosed_singleton) inter_subset_left
  obtain ⟨w₀, hw₀A, hw₀_max⟩ := hA_cpt.exists_isMaxOn ⟨z₀, hz₀, rfl⟩ continuous_norm.continuousOn
  have hw₀_int : w₀ ∈ interior K := by
    by_contra hni; exact (hlt_fr w₀ ⟨subset_closure hw₀A.1, hni⟩).ne hw₀A.2
  obtain ⟨δ, hδ, hsub, havg⟩ := hu w₀ hw₀_int
  set r : ℝ := δ / 2
  have hr : 0 < r := half_pos hδ
  have havg_r := havg r ⟨hr, half_lt_self hδ⟩
  rw [← circleAverage_eq_inv_two_pi_mul_integral] at havg_r
  have hsubK : closedBall w₀ r ⊆ K :=
    ((closedBall_subset_closedBall (half_lt_self hδ).le).trans hsub).trans interior_subset
  have hcm_K : ∀ θ : ℝ, circleMap w₀ r θ ∈ K := fun θ ↦
    hsubK (sphere_subset_closedBall (circleMap_mem_sphere w₀ hr.le θ))
  have hu_cm_cont : Continuous (fun θ : ℝ ↦ u (circleMap w₀ r θ)) :=
    huc.comp_continuous (by fun_prop) hcm_K
  let g : ℝ → ℝ := fun θ ↦ u w₀ - u (circleMap w₀ r θ)
  have hg_cont : Continuous g := continuous_const.sub hu_cm_cont
  have hgnn : ∀ θ, 0 ≤ g θ := fun θ ↦ sub_nonneg.mpr (hw₀A.2.symm ▸ hmax (hcm_K θ))
  have hint_le : ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ ≤ 0 := by
    rw [Real.circleAverage_def, smul_eq_mul] at havg_r
    have hmul : 2 * Real.pi * u w₀ ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), u (circleMap w₀ r θ) := by
      have := mul_le_mul_of_nonneg_left havg_r Real.two_pi_pos.le
      rwa [← mul_assoc, mul_inv_cancel₀ Real.two_pi_pos.ne', one_mul] at this
    change ∫ θ in (0 : ℝ)..(2 * Real.pi), (u w₀ - u (circleMap w₀ r θ)) ≤ 0
    rw [intervalIntegral.integral_sub intervalIntegrable_const
      (hu_cm_cont.intervalIntegrable _ _), intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    linarith
  have hint0 : ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ = 0 :=
    le_antisymm hint_le (intervalIntegral.integral_nonneg Real.two_pi_pos.le fun θ _ ↦ hgnn θ)
  have hsp_eq : ∀ ζ ∈ sphere w₀ r, u ζ = u z₀ := fun ζ hζ ↦ by
    have hζ' : ζ ∈ sphere w₀ |r| := by rwa [abs_of_pos hr]
    rw [← image_circleMap_Ioc] at hζ'; rcases hζ' with ⟨θ, hθ, rfl⟩
    have hg0 : u w₀ - u (circleMap w₀ r θ) = 0 :=
      eq_zero_of_nonneg_continuous_integral_eq_zero hg_cont hgnn hint0 (Ioc_subset_Icc_self hθ)
    have h2 : u w₀ = u z₀ := hw₀A.2
    linarith
  let ζ : ℂ := if w₀ = 0 then (r : ℂ) else w₀ + ((r / ‖w₀‖ : ℝ) : ℂ) * w₀
  have hζ_sp : ζ ∈ sphere w₀ r := by
    rw [mem_sphere, dist_eq_norm]
    by_cases h0 : w₀ = 0
    · simp [ζ, h0, abs_of_pos hr]
    · simp only [ζ, h0, ↓reduceIte, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (div_nonneg hr.le (norm_nonneg w₀)),
        div_mul_cancel₀ _ (norm_ne_zero_iff.mpr h0)]
  have hζ_norm : ‖w₀‖ < ‖ζ‖ := by
    by_cases h0 : w₀ = 0
    · simp [ζ, h0, hr, abs_of_pos hr]
    · have hfac : ζ = ((1 + r / ‖w₀‖ : ℝ) : ℂ) * w₀ := by
        simp only [ζ, h0, ↓reduceIte]; push_cast; ring
      rw [hfac, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), add_mul, one_mul,
        div_mul_cancel₀ _ (norm_ne_zero_iff.mpr h0)]; linarith
  exact not_lt_of_ge (hw₀_max ⟨hsubK (sphere_subset_closedBall hζ_sp), hsp_eq ζ hζ_sp⟩) hζ_norm

/-- **Subharmonic Liouville Theorem**: every continuous function `u : ℂ → ℝ` satisfying
`IsLocSubMeanValue u Set.univ` that is bounded above on `ℂ` is constant. -/
theorem const_of_isLocSubMeanValue_bddAbove {u : ℂ → ℝ} (huc : Continuous u)
    (hu : IsLocSubMeanValue u univ) (hbdd : BddAbove (range u)) :
    ∀ z w : ℂ, u z = u w := by
  suffices hle : ∀ z z₀ : ℂ, u z ≤ u z₀ from fun z w ↦ le_antisymm (hle z w) (hle w z)
  intro z z₀
  by_cases hz : z = z₀
  · subst hz; rfl
  have hd_pos : 0 < ‖z - z₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz)
  set M : ℝ := sSup (range u)
  have hM : ∀ w : ℂ, u w ≤ M := fun w ↦ le_csSup hbdd ⟨w, rfl⟩
  have hle_Mr : ∀ r ∈ Ioo 0 ‖z - z₀‖, u z ≤ sSup (u '' closedBall z₀ r) := fun r hr ↦ by
    set Mr : ℝ := sSup (u '' closedBall z₀ r)
    have hMr_bdd : BddAbove (u '' closedBall z₀ r) :=
      ((isCompact_closedBall z₀ r).image huc).bddAbove
    have hMr_le : ∀ w ∈ closedBall z₀ r, u w ≤ Mr := fun w hw ↦ le_csSup hMr_bdd ⟨w, hw, rfl⟩
    have hbound : ∀ R : ℝ, ‖z - z₀‖ < R →
        u z ≤ Mr + ((M - Mr) / Real.log (R / r)) * Real.log (‖z - z₀‖ / r) := fun R hR ↦ by
      have hlogR : 0 < Real.log (R / r) := Real.log_pos ((one_lt_div hr.1).mpr (hr.2.trans hR))
      let K : Set ℂ := closedBall z₀ R \ ball z₀ r
      have hK_cpt : IsCompact K := (isCompact_closedBall z₀ R).diff isOpen_ball
      have hK_compl : interior K ⊆ {z₀}ᶜ := fun w hw h0 ↦ by
        rw [mem_singleton_iff] at h0; subst h0; exact (interior_subset hw).2 (mem_ball_self hr.1)
      let c : ℝ := (M - Mr) / Real.log (R / r)
      let v : ℂ → ℝ := fun w ↦ u w - Mr - c * Real.log (‖w - z₀‖ / r)
      have hv_eq : EqOn (fun w ↦ u w + (-c * Real.log ‖w - z₀‖ + (c * Real.log r - Mr)))
          v ({z₀}ᶜ) := fun w hw0 ↦ by
        dsimp only [v]
        rw [Real.log_div (norm_pos_iff.mpr (sub_ne_zero.mpr hw0)).ne' hr.1.ne']; ring
      have hv_cont : ContinuousOn v K :=
        (huc.continuousOn.sub continuousOn_const).sub (continuousOn_const.mul (ContinuousOn.log
          ((continuous_id.sub continuous_const).norm.div_const r).continuousOn fun w hw ↦
            div_ne_zero (hr.1.trans_le (by simpa [K, mem_ball, dist_eq_norm] using hw.2)).ne'
              hr.1.ne'))
      have hv_sub : IsLocSubMeanValue v (interior K) := by
        have hlog_sub : IsLocSubMeanValue (fun w ↦ -c * Real.log ‖w - z₀‖) (interior K) := by
          by_cases hc : 0 ≤ -c
          · exact isLocSubMeanValue_mono_open
              ((isLocSubMeanValue_log_norm_sub z₀).const_smul hc) isOpen_interior hK_compl
          · rw [show (fun w ↦ -c * Real.log ‖w - z₀‖) = fun w ↦ c * (-Real.log ‖w - z₀‖) by
              ext w; ring]
            exact isLocSubMeanValue_mono_open
              ((isLocSubMeanValue_neg_log_norm_sub z₀).const_smul (by linarith : 0 ≤ c))
              isOpen_interior hK_compl
        have hlog_cont : ContinuousOn (fun w ↦ -c * Real.log ‖w - z₀‖) (interior K) :=
          continuousOn_const.mul (ContinuousOn.log (continuous_id.sub
            continuous_const).norm.continuousOn fun w hw ↦
            norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hK_compl hw)))
        have hsum_sub : IsLocSubMeanValue
            (fun w ↦ u w + (-c * Real.log ‖w - z₀‖ + (c * Real.log r - Mr))) (interior K) :=
          (isLocSubMeanValue_mono_open hu isOpen_interior (subset_univ _)).add
            (hlog_sub.add (isLocSubMeanValue_const _ isOpen_interior) hlog_cont continuousOn_const)
            huc.continuousOn (hlog_cont.add continuousOn_const)
        intro w₀ hw₀; obtain ⟨δ, hδ, hsubδ, havgδ⟩ := hsum_sub w₀ hw₀
        refine ⟨δ, hδ, hsubδ, fun ρ hρ ↦ ?_⟩
        have h1 := havgδ ρ hρ; rw [hv_eq (hK_compl hw₀)] at h1
        refine h1.trans_eq (congrArg ((2 * Real.pi)⁻¹ * ·)
          (intervalIntegral.integral_congr fun θ _ ↦ hv_eq (hK_compl (hsubδ ?_))))
        rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hρ.1.le, mul_comm I _, Complex.norm_exp_ofReal_mul_I, mul_one]
        exact hρ.2.le
      have hzK : z ∈ K := ⟨mem_closedBall.mpr (by rw [dist_eq_norm]; exact hR.le),
        fun hmem ↦ by rw [mem_ball, dist_eq_norm] at hmem; linarith [hr.2]⟩
      obtain ⟨w, hwfr, hzw⟩ := exists_mem_frontier_le_of_isLocSubMeanValue hK_cpt hv_cont hv_sub z
        hzK
      have hwK : w ∈ K := hK_cpt.isClosed.frontier_subset hwfr
      have hw_shell : ‖w - z₀‖ = r ∨ ‖w - z₀‖ = R := by
        have hw1 : r ≤ ‖w - z₀‖ ∧ ‖w - z₀‖ ≤ R :=
          ⟨by simpa [K, mem_ball, dist_eq_norm] using hwK.2,
            by simpa [K, mem_closedBall, dist_eq_norm] using hwK.1⟩
        by_contra hne; push Not at hne
        exact hwfr.2 (mem_interior.mpr ⟨ball z₀ R ∩ (closedBall z₀ r)ᶜ,
          fun ζ hζ ↦ ⟨ball_subset_closedBall hζ.1, fun hb ↦ hζ.2 (ball_subset_closedBall hb)⟩,
          isOpen_ball.inter isClosed_closedBall.isOpen_compl,
          mem_ball.mpr (by rw [dist_eq_norm]; exact lt_of_le_of_ne hw1.2 hne.2),
          fun hcl ↦ hne.1 (le_antisymm (by simpa [mem_closedBall, dist_eq_norm] using hcl) hw1.1)⟩)
      have hvw_le : v w ≤ 0 := by
        rcases hw_shell with hwr | hwR
        · have hleMr := hMr_le w (mem_closedBall.mpr (by rw [dist_eq_norm, hwr]))
          simp only [v, hwr, div_self hr.1.ne', Real.log_one, mul_zero, sub_zero]; linarith
        · simp only [v, hwR, c, div_mul_cancel₀ _ hlogR.ne']; linarith [hM w]
      have hvz_le : v z ≤ 0 := hzw.trans hvw_le; dsimp only [v, c] at hvz_le; linarith
    have htend : Tendsto (fun R : ℝ ↦ Mr + ((M - Mr) / Real.log (R / r)) * Real.log (‖z - z₀‖ / r))
        atTop (𝓝 Mr) := by
      have hdiv : Tendsto (fun R : ℝ ↦ R / r) atTop atTop := by
        simpa [div_eq_mul_inv] using tendsto_id.atTop_mul_const (inv_pos.mpr hr.1)
      have hzero : Tendsto (fun R : ℝ ↦ ((M - Mr) / Real.log (R / r)) * Real.log (‖z - z₀‖ / r))
          atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp hdiv)).mul
          tendsto_const_nhds
      simpa using tendsto_const_nhds.add hzero
    exact ge_of_tendsto htend (Filter.eventually_atTop.mpr ⟨‖z - z₀‖ + 1, fun R hR ↦
      hbound R (by linarith)⟩)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp huc.continuousAt ε hε
  set r : ℝ := min (δ / 2) (‖z - z₀‖ / 2)
  have hr : r ∈ Ioo 0 ‖z - z₀‖ := ⟨lt_min (half_pos hδ) (half_pos hd_pos),
    (min_le_right _ _).trans_lt (half_lt_self hd_pos)⟩
  refine (hle_Mr r hr).trans (csSup_le ⟨u z₀, z₀, mem_closedBall_self hr.1.le, rfl⟩ ?_)
  rintro _ ⟨w, hw, rfl⟩
  have hu_lt := hball ((mem_closedBall.mp hw).trans_lt
    ((min_le_left _ _).trans_lt (half_lt_self hδ)))
  rw [Real.dist_eq] at hu_lt; linarith [(abs_lt.mp hu_lt).2]

/-! ### 2. Elementary orbifold Schwarz–Cauchy / Blaschke logarithmic derivative bound -/

private lemma mul_pow_sub_one_mul_one_sub_le_one_sub_pow {x p : ℝ}
    (hx : x ∈ Icc 0 1) (hp : 1 ≤ p) : p * x ^ (p - 1) * (1 - x) ≤ 1 - x ^ p := by
  by_cases hx1 : x = 1
  · subst hx1; simp
  have hxlt : x < 1 := lt_of_le_of_ne hx.2 hx1
  by_cases hx0 : x = 0
  · subst hx0
    by_cases hp1 : p = 1
    · subst hp1; simp
    · simp [Real.zero_rpow (sub_ne_zero.mpr (lt_of_le_of_ne hp (Ne.symm hp1)).ne'),
        Real.zero_rpow (by linarith : p ≠ 0)]
  have hxpos : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hx0)
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ p)
    (fun t : ℝ ↦ p * t ^ (p - 1)) hxlt
    (ContinuousOn.rpow_const continuousOn_id fun t ht ↦ Or.inl (lt_of_lt_of_le hxpos ht.1).ne')
    fun t ht ↦ Real.hasDerivAt_rpow_const (Or.inl (hxpos.trans ht.1).ne')
  have hmul := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hxpos.le hc.1.le (sub_nonneg.mpr hp))
    (by linarith : 0 ≤ p)
  have hs : p * c ^ (p - 1) = (1 - x ^ p) / (1 - x) := by simpa [Real.one_rpow] using hslope
  exact (le_div_iff₀ (sub_pos.mpr hxlt)).mp (by linarith)

/-- Real telescoping Blaschke inequality: for `x i ∈ [0, 1]` and `p i ≥ 1` on a finite set `s`,
`∑ j ∈ s, p j * x j ^ (p j - 1) * (1 - x j) * ∏ i ∈ s.erase j, x i ^ p i ≤ 1`. -/
theorem sum_mul_pow_sub_one_mul_one_sub_le_one {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {x p : ι → ℝ} (hx : ∀ i ∈ s, x i ∈ Icc 0 1) (hp : ∀ i ∈ s, 1 ≤ p i) :
    ∑ j ∈ s, p j * (x j) ^ (p j - 1) * (1 - x j) * ∏ i ∈ s.erase j, (x i) ^ (p i) ≤ 1 := by
  refine (Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_right
    (mul_pow_sub_one_mul_one_sub_le_one_sub_pow (hx j hj) (hp j hj))
    (Finset.prod_nonneg fun i hi ↦ Real.rpow_nonneg (hx i (Finset.mem_of_mem_erase hi)).1 _)).trans
    ?_
  let a : ι → ℝ := fun i ↦ (x i) ^ (p i)
  have ha : ∀ i ∈ s, a i ∈ Icc 0 1 := fun i hi ↦
    ⟨Real.rpow_nonneg (hx i hi).1 _,
      Real.rpow_le_one (hx i hi).1 (hx i hi).2 (by linarith [hp i hi])⟩
  suffices h : ∀ t : Finset ι, (∀ i ∈ t, a i ∈ Icc 0 1) →
      ∑ j ∈ t, (1 - a j) * ∏ i ∈ t.erase j, a i ≤ 1 - ∏ i ∈ t, a i from
    (h s ha).trans (by linarith [Finset.prod_nonneg fun i hi ↦ (ha i hi).1])
  intro t ht
  induction t using Finset.induction_on with
  | empty => simp
  | @insert j t hj ih =>
    have ht' : ∀ i ∈ t, a i ∈ Icc 0 1 := fun i hi ↦ ht i (Finset.mem_insert_of_mem hi)
    have hP : ∏ i ∈ t, a i ≤ 1 :=
      Finset.prod_le_one₀ (fun i hi ↦ (ht' i hi).1) fun i hi ↦ (ht' i hi).2
    have haj := ht j (Finset.mem_insert_self j t)
    rw [Finset.sum_insert hj, Finset.erase_insert hj, Finset.prod_insert hj]
    have hrest : ∑ k ∈ t, (1 - a k) * ∏ i ∈ (insert j t).erase k, a i =
        a j * ∑ k ∈ t, (1 - a k) * ∏ i ∈ t.erase k, a i := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hjk : j ≠ k := fun h ↦ hj (h ▸ hk)
      have hj_mem : j ∉ t.erase k := fun h ↦ hj (Finset.mem_of_mem_erase h)
      rw [Finset.erase_insert_of_ne hjk, Finset.prod_insert hj_mem, mul_left_comm]
    rw [hrest]
    nlinarith [ih ht', mul_nonneg (sub_nonneg.mpr hP) (sub_nonneg.mpr haj.2), haj.1]

private lemma norm_deriv_log_zero_free_le {h : ℂ → ℂ} (hh : AnalyticOnNhd ℂ h (ball 0 1))
    (hne : ∀ z ∈ ball (0 : ℂ) 1, h z ≠ 0) (hle : ∀ z ∈ ball (0 : ℂ) 1, ‖h z‖ ≤ 1) :
    ‖deriv h 0 / h 0‖ ≤ 2 * (-Real.log ‖h 0‖) := by
  have h0_pos : 0 < ‖h 0‖ := norm_pos_iff.mpr (hne 0 (mem_ball_self zero_lt_one))
  by_cases h1 : ‖h 0‖ = 1
  · have heq : EqOn h (fun _ ↦ h 0) (ball (0 : ℂ) 1) :=
      eqOn_of_isPreconnected_of_isMaxOn_norm (convex_ball 0 1).isPreconnected isOpen_ball
        hh.differentiableOn (mem_ball_self zero_lt_one) fun z hz ↦ (hle z hz).trans_eq h1.symm
    have hderiv0 : deriv h 0 = 0 :=
      (Filter.eventuallyEq_of_mem (ball_mem_nhds 0 zero_lt_one) heq).deriv_eq.trans
        (deriv_const _ _)
    simp [hderiv0, h1]
  have h0_lt : ‖h 0‖ < 1 := lt_of_le_of_ne (hle 0 (mem_ball_self zero_lt_one)) h1
  have hharm : InnerProductSpace.HarmonicOnNhd (fun z ↦ Real.log ‖h z‖) (ball 0 1) :=
    fun z hz ↦ (hh z hz).harmonicAt_log_norm (hne z hz)
  obtain ⟨F, hFA, hFre⟩ := hharm.exists_analyticOnNhd_ball_re_eq
  let q : ℂ → ℂ := fun z ↦ h z / exp (F z)
  have hqA : AnalyticOnNhd ℂ q (ball 0 1) :=
    fun z hz ↦ (hh z hz).div ((hFA z hz).cexp) (exp_ne_zero _)
  have hq_norm : ∀ z ∈ ball (0 : ℂ) 1, ‖q z‖ = 1 := fun z hz ↦ by
    have hz_pos : 0 < ‖h z‖ := norm_pos_iff.mpr (hne z hz)
    have hre_eq : (F z).re = Real.log ‖h z‖ := hFre hz
    rw [show q z = h z / exp (F z) from rfl, norm_div, Complex.norm_exp, hre_eq,
      Real.exp_log hz_pos, div_self hz_pos.ne']
  have hq_const : EqOn q (fun _ ↦ q 0) (ball (0 : ℂ) 1) :=
    eqOn_of_isPreconnected_of_isMaxOn_norm (convex_ball 0 1).isPreconnected isOpen_ball
      hqA.differentiableOn (mem_ball_self zero_lt_one)
      fun z hz ↦ by simp [hq_norm z hz, hq_norm 0 (mem_ball_self zero_lt_one)]
  have hlogDeriv_eq : deriv h 0 / h 0 = deriv F 0 := by
    have hev : h =ᶠ[𝓝 0] (fun z ↦ q 0 * exp (F z)) := by
      filter_upwards [ball_mem_nhds 0 zero_lt_one] with z hz
      have hqz : q z = q 0 := hq_const hz
      rw [← hqz, show q z = h z / exp (F z) from rfl, div_mul_cancel₀ _ (exp_ne_zero _)]
    have hF0 : HasDerivAt F (deriv F 0) 0 :=
      (hFA 0 (mem_ball_self zero_lt_one)).differentiableAt.hasDerivAt
    rw [hev.deriv_eq, (hF0.cexp.const_mul (q 0)).deriv,
      show h 0 = q 0 * exp (F 0) by dsimp only [q]; rw [div_mul_cancel₀ _ (exp_ne_zero _)]]
    have hq0_ne : q 0 ≠ 0 := norm_ne_zero_iff.mp
      (by rw [hq_norm 0 (mem_ball_self zero_lt_one)]; exact one_ne_zero)
    field_simp [exp_ne_zero _, hq0_ne]
  rw [hlogDeriv_eq]
  let c : ℝ := -Real.log ‖h 0‖
  have hc : 0 < c := neg_pos.mpr (Real.log_neg h0_pos h0_lt)
  let u : ℂ → ℂ := fun z ↦ -(F z - I * (F 0).im)
  have huA : AnalyticOnNhd ℂ u (ball 0 1) := fun z hz ↦ ((hFA z hz).sub analyticAt_const).neg
  have hu0 : u 0 = (c : ℂ) := by
    refine Complex.ext ?_ (by simp [u])
    have hre0 : (F 0).re = Real.log ‖h 0‖ := hFre (mem_ball_self zero_lt_one)
    simp [u, c, hre0]
  have hu_re : ∀ z ∈ ball (0 : ℂ) 1, 0 ≤ (u z).re := fun z hz ↦ by
    have hrez : (F z).re = Real.log ‖h z‖ := hFre hz
    simp only [u, neg_re, sub_re, mul_re, I_re, I_im, ofReal_re, ofReal_im, zero_mul, mul_zero,
      sub_zero, hrez]
    exact neg_nonneg.mpr (Real.log_nonpos (norm_nonneg _) (hle z hz))
  have huden_ne : ∀ z ∈ ball (0 : ℂ) 1, u z + (c : ℂ) ≠ 0 := fun z hz h0 ↦ by
    have := congrArg re h0; simp only [add_re, ofReal_re, zero_re] at this; linarith [hu_re z hz]
  let Φ : ℂ → ℂ := fun z ↦ (u z - (c : ℂ)) / (u z + (c : ℂ))
  have hΦA : DifferentiableOn ℂ Φ (ball 0 1) := fun z hz ↦
    (((huA z hz).differentiableAt.sub (differentiableAt_const _)).div
      ((huA z hz).differentiableAt.add (differentiableAt_const _))
      (huden_ne z hz)).differentiableWithinAt
  have hΦ_maps : MapsTo Φ (ball 0 1) (closedBall (Φ 0) 1) := fun z hz ↦ by
    have hΦ0 : Φ 0 = 0 := by simp [Φ, hu0]
    rw [hΦ0, mem_closedBall, dist_zero_right, norm_div,
      div_le_one (norm_pos_iff.mpr (huden_ne z hz)),
      ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← normSq_eq_norm_sq, ← normSq_eq_norm_sq]
    simp only [normSq_apply, sub_re, sub_im, add_re, add_im, ofReal_re, ofReal_im, sub_zero,
      add_zero]
    nlinarith [hu_re z hz]
  have hΦ_schwarz : ‖deriv Φ 0‖ ≤ 1 := norm_deriv_le_one_of_mapsTo_ball hΦA hΦ_maps zero_lt_one
  have hdu : HasDerivAt u (-deriv F 0) 0 :=
    (((hFA 0 (mem_ball_self zero_lt_one)).differentiableAt.hasDerivAt).sub_const
      (I * (F 0).im)).neg
  have hΦ0_deriv : HasDerivAt Φ ((-deriv F 0) / (2 * (c : ℂ))) 0 := by
    have hq := (hdu.sub_const (c : ℂ)).div (hdu.add_const (c : ℂ))
      (huden_ne 0 (mem_ball_self zero_lt_one))
    have hc2 : (2 * (c : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr hc.ne')
    convert hq using 1; rw [hu0]; field_simp [hc2]; ring
  rw [hΦ0_deriv.deriv, norm_div, norm_neg, norm_mul, norm_ofNat, norm_real,
    Real.norm_of_nonneg hc.le, div_le_one (by positivity)] at hΦ_schwarz
  exact hΦ_schwarz

private lemma finset_prod_rpow_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (r : ℝ) : (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, (f i) ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi,
      Real.mul_rpow (hf i (Finset.mem_insert_self i s))
        (Finset.prod_nonneg fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

private lemma analyticOrderAt_sub_const_pow (z : ℂ) (n : ℕ) :
    analyticOrderAt (fun w : ℂ ↦ (w - z) ^ n) z = (n : ℕ∞) :=
  (((analyticAt_id (z := z)).sub analyticAt_const).pow n).analyticOrderAt_eq_natCast.mpr
    ⟨fun _ ↦ 1, analyticAt_const, one_ne_zero, Filter.Eventually.of_forall fun _ ↦ by simp⟩

private lemma orbifold_logDeriv_unit_ball {m : ℕ} (hm : 1 ≤ m) {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (closedBall 0 1))
    (hle : ∀ z ∈ closedBall (0 : ℂ) 1, ‖f z‖ ≤ 1) (hf0 : f 0 ≠ 0)
    (hord : ∀ a ∈ ball (0 : ℂ) 1, f a = 0 → m ≤ analyticOrderNatAt f a) :
    ‖deriv f 0 / f 0‖ * ‖f 0‖ ^ ((1 : ℝ) / m) ≤ 6 * m := by
  classical
  obtain ⟨S, hS_mem, -⟩ := hf.exists_finset_finsum_analyticOrderNatAt_ball_eq_sum
    (mem_closedBall_self zero_le_one) hf0
  let k : ℂ → ℕ := fun a ↦ analyticOrderNatAt f a
  have hk_le : ∀ a ∈ S, (k a : ℕ∞) ≤ analyticOrderAt f a := fun a ha ↦ by
    have htop : analyticOrderAt f a ≠ ⊤ :=
      hf.analyticOrderAt_ne_top_of_isPreconnected (convex_closedBall 0 1).isPreconnected
        (mem_closedBall_self zero_le_one) (ball_subset_closedBall (hS_mem a |>.mp ha).1)
        (by simp [(hf 0 (mem_closedBall_self zero_le_one)).analyticOrderAt_eq_zero.2 hf0])
    simp [k, Nat.cast_analyticOrderNatAt htop]
  obtain ⟨h₁, hh₁A, hh₁_eq⟩ := hf.exists_eq_prod_pow_smul S k hk_le
  have hS_ne_zero : ∀ a ∈ S, a ≠ 0 := fun a ha h0 ↦ hf0 (h0 ▸ (hS_mem a |>.mp ha).2)
  have hS_norm_lt : ∀ a ∈ S, ‖a‖ < 1 := fun a ha ↦ mem_ball_zero_iff.mp (hS_mem a |>.mp ha).1
  have hden_ne : ∀ a ∈ S, ∀ z ∈ closedBall (0 : ℂ) 1, 1 - starRingEnd ℂ a * z ≠ 0 :=
    fun a ha z hz ↦ TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
      (mem_closedBall_zero_iff.mp hz) (hS_norm_lt a ha)
  let h : ℂ → ℂ := fun z ↦ h₁ z * ∏ a ∈ S, (1 - starRingEnd ℂ a * z) ^ k a
  have hhA : AnalyticOnNhd ℂ h (closedBall 0 1) := fun z hz ↦ by
    change AnalyticAt ℂ (fun w ↦ h₁ w * (fun w' ↦ ∏ a ∈ S, (1 - starRingEnd ℂ a * w') ^ k a) w) z
    rw [show (fun w ↦ ∏ a ∈ S, (1 - starRingEnd ℂ a * w) ^ k a) =
      ∏ a ∈ S, (fun w : ℂ ↦ (1 - starRingEnd ℂ a * w) ^ k a) by ext w; simp]
    exact (hh₁A z hz).mul (Finset.analyticAt_prod S fun a _ ↦
      (analyticAt_const.sub (analyticAt_const.mul analyticAt_id)).pow _)
  let b : ℂ → ℂ → ℂ := fun a z ↦ (z - a) / (1 - starRingEnd ℂ a * z)
  have hf_eq : ∀ z ∈ closedBall (0 : ℂ) 1, f z = (∏ a ∈ S, (b a z) ^ k a) * h z := fun z hz ↦ by
    rw [hh₁_eq z, smul_eq_mul]
    have hprod_den : ∏ a ∈ S, (1 - starRingEnd ℂ a * z) ^ k a ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun a ha ↦ pow_ne_zero _ (hden_ne a ha z hz)
    dsimp only [h]
    rw [show ∏ a ∈ S, (b a z) ^ k a =
      (∏ a ∈ S, (z - a) ^ k a) / ∏ a ∈ S, (1 - starRingEnd ℂ a * z) ^ k a by
        simp only [b, div_pow, Finset.prod_div_distrib],
      div_mul_eq_mul_div, ← mul_assoc, mul_div_cancel_right₀ _ hprod_den]
  have hh_ne : ∀ z ∈ ball (0 : ℂ) 1, h z ≠ 0 := by
    intro z hz hhz
    by_cases hzS : z ∈ S
    · have hz_cl : z ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall hz
      have hh₁z : h₁ z = 0 := (mul_eq_zero.mp hhz).resolve_right
        (Finset.prod_ne_zero_iff.mpr fun a ha ↦ pow_ne_zero _ (hden_ne a ha z hz_cl))
      let Pz : ℂ → ℂ := ∏ a ∈ S.erase z, (fun w : ℂ ↦ (w - a) ^ k a)
      have hPzA : AnalyticAt ℂ Pz z :=
        Finset.analyticAt_prod _ fun a _ ↦ (analyticAt_id.sub analyticAt_const).pow _
      have hfac : f = (fun w : ℂ ↦ (w - z) ^ k z) * (Pz * h₁) := by
        ext w; simp only [Pi.mul_apply, Pz, Finset.prod_apply]
        rw [hh₁_eq w, smul_eq_mul, ← Finset.mul_prod_erase S _ hzS, mul_assoc]
      have hrest_ord : 1 ≤ analyticOrderAt (Pz * h₁) z := by
        rw [analyticOrderAt_mul hPzA (hh₁A z hz_cl)]
        exact le_trans (Order.one_le_iff_ne_zero.mpr
          ((hh₁A z hz_cl).analyticOrderAt_ne_zero.mpr hh₁z)) le_add_self
      have hpowA : AnalyticAt ℂ (fun w : ℂ ↦ (w - z) ^ k z) z :=
        ((analyticAt_id (z := z)).sub (analyticAt_const (v := z))).pow (k z)
      have hord_f : ((k z : ℕ∞) + 1) ≤ analyticOrderAt f z := by
        rw [hfac, analyticOrderAt_mul hpowA (hPzA.mul (hh₁A z hz_cl)),
          analyticOrderAt_sub_const_pow z (k z)]
        exact add_le_add le_rfl hrest_ord
      have htop : analyticOrderAt f z ≠ ⊤ :=
        hf.analyticOrderAt_ne_top_of_isPreconnected (convex_closedBall 0 1).isPreconnected
          (mem_closedBall_self zero_le_one) hz_cl
          (by simp [(hf 0 (mem_closedBall_self zero_le_one)).analyticOrderAt_eq_zero.2 hf0])
      rw [← Nat.cast_analyticOrderNatAt htop] at hord_f
      have : k z + 1 ≤ k z := by exact_mod_cast hord_f
      omega
    · have hfz_eq := hf_eq z (ball_subset_closedBall hz)
      rw [hhz, mul_zero] at hfz_eq; exact hzS ((hS_mem z).mpr ⟨hz, hfz_eq⟩)
  have hh_sph : ∀ z ∈ sphere (0 : ℂ) 1, ‖h z‖ ≤ 1 := fun z hz ↦ by
    have hzn : ‖z‖ = 1 := by simpa [mem_sphere, dist_zero_right] using hz
    have hB_norm : ‖∏ a ∈ S, (b a z) ^ k a‖ = 1 := by
      rw [norm_prod]; refine Finset.prod_eq_one fun a ha ↦ ?_
      have hza : z - a = z * (1 - starRingEnd ℂ z * a) := by
        have : z * starRingEnd ℂ z = 1 := by rw [mul_conj, normSq_eq_norm_sq, hzn]; simp
        calc z - a = z * 1 - (z * starRingEnd ℂ z) * a := by rw [this]; simp
          _ = z * (1 - starRingEnd ℂ z * a) := by ring
      have h1 : ‖z - a‖ = ‖1 - starRingEnd ℂ a * z‖ := by
        rw [hza, norm_mul, hzn, one_mul, ← norm_conj (1 - starRingEnd ℂ z * a),
          map_sub, map_one, map_mul, conj_conj, mul_comm]
      rw [norm_pow, show b a z = (z - a) / (1 - starRingEnd ℂ a * z) from rfl, norm_div, h1,
        div_self (norm_ne_zero_iff.mpr (hden_ne a ha z (sphere_subset_closedBall hz))), one_pow]
    have hnorm := congrArg norm (hf_eq z (sphere_subset_closedBall hz))
    rw [norm_mul, hB_norm, one_mul] at hnorm
    exact hnorm ▸ hle z (sphere_subset_closedBall hz)
  have hh_le : ∀ z ∈ ball (0 : ℂ) 1, ‖h z‖ ≤ 1 := fun z hz ↦
    norm_le_of_forall_mem_frontier_norm_le isBounded_ball
      ⟨hhA.differentiableOn.mono ball_subset_closedBall,
        hhA.continuousOn.mono closure_ball_subset_closedBall⟩
      (by rw [frontier_ball (0 : ℂ) one_ne_zero]; exact hh_sph) (subset_closure hz)
  have hb0_ne : ∀ a ∈ S, (b a 0) ^ k a ≠ 0 :=
    fun a ha ↦ pow_ne_zero _ (by simp [b, hS_ne_zero a ha])
  have hh0_ne : h 0 ≠ 0 := hh_ne 0 (mem_ball_self zero_lt_one)
  have hlog_eq : deriv f 0 / f 0 =
      (∑ a ∈ S, (k a : ℂ) * deriv (b a) 0 / b a 0) + deriv h 0 / h 0 := by
    let B : ℂ → ℂ := ∏ a ∈ S, (fun z : ℂ ↦ (b a z) ^ k a)
    have hB0_ne : B 0 ≠ 0 := by
      simp only [B, Finset.prod_apply]; exact Finset.prod_ne_zero_iff.mpr hb0_ne
    have hba_an : ∀ a ∈ S, AnalyticAt ℂ (b a) 0 := fun a _ ↦
      (analyticAt_id.sub analyticAt_const).div
        (analyticAt_const.sub (analyticAt_const.mul analyticAt_id)) (by simp)
    have hev : f =ᶠ[𝓝 0] (B * h) :=
      Filter.eventuallyEq_of_mem (ball_mem_nhds 0 zero_lt_one) fun z hz ↦ by
        simpa [B, Finset.prod_apply] using hf_eq z (ball_subset_closedBall hz)
    change logDeriv f 0 = _
    rw [(logDeriv_congr_nhds hev).self_of_nhds,
      logDeriv_mul (0 : ℂ) hB0_ne hh0_ne
        (Finset.analyticAt_prod S fun a ha ↦ (hba_an a ha).pow _).differentiableAt
        (hhA 0 (mem_closedBall_self zero_le_one)).differentiableAt,
      logDeriv_prod (f := fun a z ↦ (b a z) ^ k a) hb0_ne
        (fun a ha ↦ ((hba_an a ha).pow _).differentiableAt),
      logDeriv_apply h 0]
    congr 1; refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [logDeriv_fun_pow (hba_an a ha).differentiableAt, logDeriv_apply]; ring
  have hf0_norm : ‖f 0‖ = (∏ a ∈ S, ‖a‖ ^ k a) * ‖h 0‖ := by
    simpa [b, norm_prod] using congrArg norm (hf_eq 0 (mem_closedBall_self zero_le_one))
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hp_ge : ∀ a ∈ S, (1 : ℝ) ≤ (k a : ℝ) / m := fun a ha ↦
    (one_le_div hm_pos).mpr (by exact_mod_cast hord a (hS_mem a |>.mp ha).1 (hS_mem a |>.mp ha).2)
  have hx_mem : ∀ a ∈ S, ‖a‖ ∈ Icc (0 : ℝ) 1 := fun a ha ↦ ⟨norm_nonneg a, (hS_norm_lt a ha).le⟩
  have hprod_rpow : ‖f 0‖ ^ ((1 : ℝ) / m) =
      (∏ a ∈ S, ‖a‖ ^ ((k a : ℝ) / m)) * ‖h 0‖ ^ ((1 : ℝ) / m) := by
    rw [hf0_norm, Real.mul_rpow (Finset.prod_nonneg fun a _ ↦ pow_nonneg (norm_nonneg a) _)
      (norm_nonneg _), finset_prod_rpow_nonneg _ _ fun a _ ↦ pow_nonneg (norm_nonneg a) _]
    congr 1; refine Finset.prod_congr rfl fun a _ ↦ ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg a), mul_one_div]
  have hB_bound : (∑ a ∈ S, ‖(k a : ℂ) * deriv (b a) 0 / b a 0‖) * ‖f 0‖ ^ ((1 : ℝ) / m) ≤
      2 * m := by
    have hsum_prod : ∑ a ∈ S, ‖(k a : ℂ) * deriv (b a) 0 / b a 0‖ *
        (∏ i ∈ S, ‖i‖ ^ ((k i : ℝ) / m)) ≤ 2 * m := by
      have hterm_le : ∀ a ∈ S, ‖(k a : ℂ) * deriv (b a) 0 / b a 0‖ *
          (∏ i ∈ S, ‖i‖ ^ ((k i : ℝ) / m)) ≤
          2 * m * (((k a : ℝ) / m) * ‖a‖ ^ ((k a : ℝ) / m - 1) * (1 - ‖a‖) *
            ∏ i ∈ S.erase a, ‖i‖ ^ ((k i : ℝ) / m)) := fun a ha ↦ by
        have hba_deriv : HasDerivAt (b a) (1 - starRingEnd ℂ a * a) 0 := by
          simpa [b] using TauCeti.hasDerivAt_unitDiscMoebiusFormula a 0 (by simp)
        have hba_norm : ‖deriv (b a) 0‖ = 1 - ‖a‖ ^ 2 := by
          rw [hba_deriv.deriv, TauCeti.norm_one_sub_conj_mul_self_of_norm_le_one
            (hS_norm_lt a ha).le]
        have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr (hS_ne_zero a ha)
        have hnorm_term : ‖(k a : ℂ) * deriv (b a) 0 / b a 0‖ =
            (k a : ℝ) * (1 - ‖a‖ ^ 2) / ‖a‖ := by
          simp only [norm_div, norm_mul, norm_natCast, hba_norm, b, zero_sub,
            mul_zero, sub_zero, div_one, norm_neg]
        have hsplit_pow : ‖a‖ ^ ((k a : ℝ) / m) = ‖a‖ * ‖a‖ ^ ((k a : ℝ) / m - 1) := by
          have hrw := Real.rpow_one_add' ha_pos.le (y := (k a : ℝ) / m - 1)
            (by linarith [hp_ge a ha])
          rwa [add_sub_cancel] at hrw
        rw [hnorm_term, ← Finset.mul_prod_erase S _ ha, hsplit_pow]
        have hlhs_eq : ((k a : ℝ) * (1 - ‖a‖ ^ 2) / ‖a‖) *
            (‖a‖ * ‖a‖ ^ ((k a : ℝ) / m - 1) * ∏ i ∈ S.erase a, ‖i‖ ^ ((k i : ℝ) / m)) =
            (1 + ‖a‖) * m * (((k a : ℝ) / m) * ‖a‖ ^ ((k a : ℝ) / m - 1) * (1 - ‖a‖) *
              ∏ i ∈ S.erase a, ‖i‖ ^ ((k i : ℝ) / m)) := by
          rw [show 1 - ‖a‖ ^ 2 = (1 + ‖a‖) * (1 - ‖a‖) by ring,
            show (k a : ℝ) = m * ((k a : ℝ) / m) from (mul_div_cancel₀ _ hm_pos.ne').symm]
          field_simp [ha_pos.ne']
        rw [hlhs_eq]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by linarith [(hS_norm_lt a ha).le]) hm_pos.le)
          (mul_nonneg (mul_nonneg (mul_nonneg (div_nonneg (Nat.cast_nonneg _) hm_pos.le)
            (Real.rpow_nonneg (norm_nonneg a) _)) (sub_nonneg.mpr (hS_norm_lt a ha).le))
            (Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (norm_nonneg i) _))
      refine (Finset.sum_le_sum hterm_le).trans ?_
      rw [← Finset.mul_sum]
      exact (mul_le_mul_of_nonneg_left
        (sum_mul_pow_sub_one_mul_one_sub_le_one S hx_mem hp_ge) (by linarith [hm_pos])).trans_eq
        (mul_one _)
    have hh0_rpow : ‖h 0‖ ^ ((1 : ℝ) / m) ≤ 1 :=
      Real.rpow_le_one (norm_nonneg _) (hh_le 0 (mem_ball_self zero_lt_one)) (by positivity)
    have hsum_nn : 0 ≤ ∑ a ∈ S, ‖(k a : ℂ) * deriv (b a) 0 / b a 0‖ *
        ∏ i ∈ S, ‖i‖ ^ ((k i : ℝ) / m) :=
      Finset.sum_nonneg fun a _ ↦ mul_nonneg (norm_nonneg _)
        (Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (norm_nonneg i) _)
    rw [hprod_rpow, ← mul_assoc, Finset.sum_mul]
    exact (mul_le_mul_of_nonneg_left hh0_rpow hsum_nn).trans (by linarith)
  have hh_bound : ‖deriv h 0 / h 0‖ * ‖f 0‖ ^ ((1 : ℝ) / m) ≤ 2 * m := by
    have hh_ld := norm_deriv_log_zero_free_le (hhA.mono ball_subset_closedBall) hh_ne hh_le
    have hprod_le : ∏ a ∈ S, ‖a‖ ^ ((k a : ℝ) / m) ≤ 1 :=
      Finset.prod_le_one₀ (fun a _ ↦ Real.rpow_nonneg (norm_nonneg a) _)
        fun a ha ↦ Real.rpow_le_one (norm_nonneg a) (hS_norm_lt a ha).le (by linarith [hp_ge a ha])
    have hh0_pos : 0 < ‖h 0‖ := norm_pos_iff.mpr hh0_ne
    set s : ℝ := ‖h 0‖ ^ ((1 : ℝ) / m)
    have hs_pos : 0 < s := Real.rpow_pos_of_pos hh0_pos _
    have hlog_eq' : -Real.log ‖h 0‖ = m * (-Real.log s) := by
      rw [Real.log_rpow hh0_pos _]; field_simp [hm_pos.ne']
    have hs_log_le : s * (-Real.log s) ≤ 1 := by
      rw [← Real.log_inv s]
      have h2 := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (inv_pos.mpr hs_pos))
        hs_pos.le
      rw [mul_sub, mul_inv_cancel₀ hs_pos.ne', mul_one] at h2; linarith
    have hcore : ‖deriv h 0 / h 0‖ * s ≤ 2 * m :=
      calc ‖deriv h 0 / h 0‖ * s ≤ 2 * (-Real.log ‖h 0‖) * s :=
            mul_le_mul_of_nonneg_right hh_ld hs_pos.le
        _ = 2 * m * (s * (-Real.log s)) := by rw [hlog_eq']; ring
        _ ≤ 2 * m * 1 := mul_le_mul_of_nonneg_left hs_log_le (by linarith)
        _ = 2 * m := mul_one _
    rw [hprod_rpow, ← mul_assoc, mul_comm ‖deriv h 0 / h 0‖, mul_assoc]
    exact (mul_le_mul_of_nonneg_right hprod_le (mul_nonneg (norm_nonneg _) hs_pos.le)).trans
      (by linarith)
  have htri : ‖deriv f 0 / f 0‖ ≤ (∑ a ∈ S, ‖(k a : ℂ) * deriv (b a) 0 / b a 0‖) +
      ‖deriv h 0 / h 0‖ := by
    rw [hlog_eq]; exact (norm_add_le _ _).trans (add_le_add (norm_sum_le _ _) le_rfl)
  calc ‖deriv f 0 / f 0‖ * ‖f 0‖ ^ ((1 : ℝ) / m)
      ≤ ((∑ a ∈ S, ‖(k a : ℂ) * deriv (b a) 0 / b a 0‖) + ‖deriv h 0 / h 0‖) *
          ‖f 0‖ ^ ((1 : ℝ) / m) :=
        mul_le_mul_of_nonneg_right htri (Real.rpow_nonneg (norm_nonneg _) _)
    _ = (∑ a ∈ S, ‖(k a : ℂ) * deriv (b a) 0 / b a 0‖) * ‖f 0‖ ^ ((1 : ℝ) / m) +
          ‖deriv h 0 / h 0‖ * ‖f 0‖ ^ ((1 : ℝ) / m) := add_mul _ _ _
    _ ≤ 2 * m + 2 * m := add_le_add hB_bound hh_bound
    _ ≤ 6 * m := by linarith

/-- **Orbifold Schwarz–Cauchy logarithmic derivative bound**: if `g` is analytic and bounded by
`M > 0` on `ball z₀ R`, `g z₀ ≠ 0`, and every zero of `g` in `ball z₀ R` has order at least
`m ≥ 1`, then `‖deriv g z₀ / g z₀‖ * ‖g z₀‖ ^ (1 / m) ≤ (6 * m * M ^ (1 / m)) / R`. -/
theorem orbifold_logDeriv_bound {m : ℕ} (hm : 1 ≤ m) {R M : ℝ} (hR : 0 < R) (hM : 0 < M)
    {z₀ : ℂ} {g : ℂ → ℂ} (hg : AnalyticOnNhd ℂ g (ball z₀ R))
    (hbdd : ∀ z ∈ ball z₀ R, ‖g z‖ ≤ M) (hg0 : g z₀ ≠ 0)
    (hord : ∀ a ∈ ball z₀ R, g a = 0 → m ≤ analyticOrderNatAt g a) :
    ‖deriv g z₀ / g z₀‖ * ‖g z₀‖ ^ ((1 : ℝ) / m) ≤ (6 * m * M ^ ((1 : ℝ) / m)) / R := by
  have hle_r : ∀ r ∈ Ioo 0 R,
      ‖deriv g z₀ / g z₀‖ * ‖g z₀‖ ^ ((1 : ℝ) / m) ≤ (6 * m * M ^ ((1 : ℝ) / m)) / r := by
    intro r hr
    let L : ℂ → ℂ := fun w ↦ z₀ + (r : ℂ) * w
    let f : ℂ → ℂ := fun w ↦ (M : ℂ)⁻¹ * g (L w)
    have hL_maps : MapsTo L (closedBall 0 1) (ball z₀ R) := fun w hw ↦ by
      rw [mem_closedBall, dist_zero_right] at hw; rw [mem_ball, dist_eq_norm]
      simp only [L, add_sub_cancel_left, norm_mul, norm_real, Real.norm_of_nonneg hr.1.le]
      exact (mul_le_of_le_one_right hr.1.le hw).trans_lt hr.2
    have hL_ball : MapsTo L (ball 0 1) (ball z₀ R) := hL_maps.mono_left ball_subset_closedBall
    have hfA : AnalyticOnNhd ℂ f (closedBall 0 1) := fun w hw ↦ analyticAt_const.mul
      ((hg (L w) (hL_maps hw)).comp (analyticAt_const.add (analyticAt_const.mul analyticAt_id)))
    have hfle : ∀ w ∈ closedBall (0 : ℂ) 1, ‖f w‖ ≤ 1 := fun w hw ↦ by
      simp only [f, norm_mul, norm_inv, norm_real, Real.norm_of_nonneg hM.le]
      exact inv_mul_le_one_of_le₀ (hbdd (L w) (hL_maps hw)) hM.le
    have hf0 : f 0 ≠ 0 := by simp [f, L, hg0, hM.ne']
    have hford : ∀ b ∈ ball (0 : ℂ) 1, f b = 0 → m ≤ analyticOrderNatAt f b := fun b hb hfb ↦ by
      have hgb : g (L b) = 0 := by
        simp only [f, mul_eq_zero, inv_eq_zero, ofReal_eq_zero, hM.ne', false_or] at hfb; exact hfb
      have hL_an : AnalyticAt ℂ L b := analyticAt_const.add (analyticAt_const.mul analyticAt_id)
      have hL_deriv : HasDerivAt L (r : ℂ) b := by
        simpa [L] using ((hasDerivAt_id b).const_mul (r : ℂ)).const_add z₀
      have hcomp_ord : analyticOrderAt (g ∘ L) b = analyticOrderAt g (L b) :=
        analyticOrderAt_comp_of_deriv_ne_zero hL_an
          (by rw [hL_deriv.deriv]; exact ofReal_ne_zero.mpr hr.1.ne')
      have hM_ord : analyticOrderAt f b = analyticOrderAt (g ∘ L) b := by
        rw [show f = (fun _ : ℂ ↦ (M : ℂ)⁻¹) * (g ∘ L) from rfl,
          analyticOrderAt_mul analyticAt_const ((hg (L b) (hL_ball hb)).comp hL_an),
          analyticAt_const.analyticOrderAt_eq_zero.mpr (inv_ne_zero (ofReal_ne_zero.mpr hM.ne')),
          zero_add]
      simpa only [analyticOrderNatAt, hM_ord, hcomp_ord] using hord (L b) (hL_ball hb) hgb
    have hunit := orbifold_logDeriv_unit_ball hm hfA hfle hf0 hford
    have hderiv_f : deriv f 0 = (M : ℂ)⁻¹ * (deriv g z₀ * (r : ℂ)) := by
      have hg_at : HasDerivAt g (deriv g z₀) (L 0) := by
        simpa [L] using (hg z₀ (mem_ball_self hR)).differentiableAt.hasDerivAt
      have hL_at : HasDerivAt L (r : ℂ) 0 := by
        simpa [L] using ((hasDerivAt_id (0 : ℂ)).const_mul (r : ℂ)).const_add z₀
      exact ((hg_at.comp (0 : ℂ) hL_at).const_mul (M : ℂ)⁻¹).deriv
    have hnorm_eq : ‖deriv f 0 / f 0‖ * ‖f 0‖ ^ ((1 : ℝ) / m) =
        (r / M ^ ((1 : ℝ) / m)) * (‖deriv g z₀ / g z₀‖ * ‖g z₀‖ ^ ((1 : ℝ) / m)) := by
      have hf0_val : f 0 = (M : ℂ)⁻¹ * g z₀ := by simp [f, L]
      have hdiv_eq : deriv f 0 / f 0 = (deriv g z₀ / g z₀) * (r : ℂ) := by
        rw [hderiv_f, hf0_val,
          mul_div_mul_left _ _ (inv_ne_zero (ofReal_ne_zero.mpr hM.ne')), mul_div_right_comm]
      rw [hdiv_eq, hf0_val, norm_mul, norm_mul, norm_inv, norm_real, Real.norm_of_nonneg hr.1.le,
        norm_real, Real.norm_of_nonneg hM.le, inv_mul_eq_div,
        Real.div_rpow (norm_nonneg _) hM.le]; ring
    rw [hnorm_eq] at hunit
    have hpowM : 0 < M ^ ((1 : ℝ) / m) := Real.rpow_pos_of_pos hM _
    rw [le_div_iff₀ hr.1]
    have hmul := mul_le_mul_of_nonneg_right hunit hpowM.le
    have hlhs : (r / M ^ ((1 : ℝ) / m)) * (‖deriv g z₀ / g z₀‖ * ‖g z₀‖ ^ ((1 : ℝ) / m)) *
        M ^ ((1 : ℝ) / m) = ‖deriv g z₀ / g z₀‖ * ‖g z₀‖ ^ ((1 : ℝ) / m) * r := by
      field_simp [hpowM.ne']
    linarith
  exact ge_of_tendsto ((tendsto_const_nhds.div tendsto_id hR.ne').mono_left nhdsWithin_le_nhds)
    (Filter.eventually_of_mem (Ioo_mem_nhdsLT hR) fun r hr ↦ hle_r r hr)

/-! ### 3. Limit of orbifold holomorphic discs via Rouché / Hurwitz -/

/-- `g : ℂ → ℂ` has zero multiplicity at least `m` on `U` if either `g` vanishes identically on
`U`, or every zero of `g` in `U` has analytic order at least `m`. -/
def HasZeroMultiplicityGe (g : ℂ → ℂ) (U : Set ℂ) (m : ℕ) : Prop :=
  (∀ z ∈ U, g z = 0) ∨ ∀ z ∈ U, g z = 0 → m ≤ analyticOrderNatAt g z

lemma hasZeroMultiplicityGe_def (g : ℂ → ℂ) (U : Set ℂ) (m : ℕ) :
    HasZeroMultiplicityGe g U m =
      ((∀ z ∈ U, g z = 0) ∨ ∀ z ∈ U, g z = 0 → m ≤ analyticOrderNatAt g z) := by
  rfl

@[grind =]
lemma hasZeroMultiplicityGe_iff (g : ℂ → ℂ) (U : Set ℂ) (m : ℕ) :
    HasZeroMultiplicityGe g U m ↔
      ((∀ z ∈ U, g z = 0) ∨ ∀ z ∈ U, g z = 0 → m ≤ analyticOrderNatAt g z) := by
  rfl

/-- **Limit of orbifold holomorphic discs**: on a connected open set `U ⊆ ℂ`, if analytic
functions `g_k` satisfy `HasZeroMultiplicityGe (g_k k) U m` and converge locally uniformly on `U`
to `g`, then `g` is analytic on `U` and satisfies `HasZeroMultiplicityGe g U m`. -/
theorem hasZeroMultiplicityGe_of_tendstoLocallyUniformlyOn {U : Set ℂ} (hU : IsOpen U)
    (hU_conn : IsPreconnected U) {m : ℕ} {g_k : ℕ → ℂ → ℂ} {g : ℂ → ℂ}
    (hg_k : ∀ k, AnalyticOnNhd ℂ (g_k k) U) (hmul : ∀ k, HasZeroMultiplicityGe (g_k k) U m)
    (hconv : TendstoLocallyUniformlyOn g_k g atTop U) :
    AnalyticOnNhd ℂ g U ∧ HasZeroMultiplicityGe g U m := by
  have hgA : AnalyticOnNhd ℂ g U :=
    (_root_.TendstoLocallyUniformlyOn.differentiableOn hconv
      (Filter.Eventually.of_forall fun k ↦ (hg_k k).differentiableOn) hU).analyticOnNhd hU
  refine ⟨hgA, or_iff_not_imp_left.mpr fun hnc z₀ hz₀ hgz₀ ↦ ?_⟩
  have hpunct : ∀ᶠ z in 𝓝[≠] z₀, g z ≠ 0 := not_frequently.mp fun h ↦ hnc fun z hz ↦
    hgA.eqOn_of_preconnected_of_frequently_eq analyticOnNhd_const hU_conn hz₀ h hz
  obtain ⟨r, hr, hzf⟩ := nhds_basis_closedBall.eventually_iff.mp
    ((hU.eventually_mem hz₀).and (eventually_nhdsWithin_iff.mp hpunct))
  have hball : closedBall z₀ r ⊆ U := fun z hz ↦ (hzf hz).1
  have hsphne : ∀ z ∈ sphere z₀ r, g z ≠ 0 := fun z hz ↦
    (hzf (sphere_subset_closedBall hz)).2 (ne_of_mem_sphere hz hr.ne')
  have hconvS : TendstoUniformlyOn g_k g atTop (sphere z₀ r) :=
    (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
      (isCompact_sphere z₀ r)).mp (hconv.mono (sphere_subset_closedBall.trans hball))
  have hcount_eq := TauCeti.eventually_finsum_analyticOrderNatAt_ball_eq (hgA.mono hball)
    (Filter.Eventually.of_forall fun k ↦ (hg_k k).mono hball) hconvS hsphne
  have hpt : z₀ + (r : ℂ) ∈ sphere z₀ r := by simp [abs_of_pos hr]
  obtain ⟨k, hkeq, hkne⟩ := (hcount_eq.and
    ((hconv.tendsto_at (hball (sphere_subset_closedBall hpt))).eventually_ne (hsphne _ hpt))).exists
  obtain ⟨Sg, hSg_mem, hSg_sum⟩ :=
    (hgA.mono hball).exists_finset_finsum_analyticOrderNatAt_ball_eq_sum
      (sphere_subset_closedBall hpt) (hsphne _ hpt)
  have hSg_eq : Sg = {z₀} := by
    ext z; rw [hSg_mem, Finset.mem_singleton]
    refine ⟨fun ⟨hzb, hgz⟩ ↦ ?_, fun h ↦ by subst h; exact ⟨mem_ball_self hr, hgz₀⟩⟩
    by_contra hne0; exact (hzf (ball_subset_closedBall hzb)).2 hne0 hgz
  have hsum_g : (∑ᶠ z ∈ ball z₀ r, analyticOrderNatAt g z) = analyticOrderNatAt g z₀ := by
    rw [hSg_sum, hSg_eq, Finset.sum_singleton]
  have htop_g : analyticOrderAt g z₀ ≠ ⊤ :=
    hgA.analyticOrderAt_ne_top_of_isPreconnected hU_conn (hball (sphere_subset_closedBall hpt)) hz₀
      (by simp [(hgA _ (hball (sphere_subset_closedBall hpt))).analyticOrderAt_eq_zero.2
        (hsphne _ hpt)])
  have hg_pos : 0 < analyticOrderNatAt g z₀ :=
    Nat.pos_of_ne_zero fun hnat ↦ ((hgA z₀ hz₀).analyticOrderAt_ne_zero.mpr hgz₀) (by
      have := Nat.cast_analyticOrderNatAt htop_g; rw [hnat, Nat.cast_zero] at this; exact this.symm)
  have hex_zero : ∃ z₁ ∈ ball z₀ r, g_k k z₁ = 0 := by
    by_contra hno; push Not at hno
    have h0 := TauCeti.finsum_mem_analyticOrderNatAt_eq_zero_of_forall_ne_zero hno; omega
  obtain ⟨z₁, hz₁, hgkz₁⟩ := hex_zero
  have hle_sum : analyticOrderNatAt (g_k k) z₁ ≤
      ∑ᶠ z ∈ ball z₀ r, analyticOrderNatAt (g_k k) z :=
    ((hg_k k).mono hball).meromorphicOn.analyticOrderNatAt_le_finsum_ball hz₁
  rw [hkeq, hsum_g] at hle_sum
  exact (((hmul k).resolve_left fun hall ↦ hkne (hall _ (hball (sphere_subset_closedBall hpt))))
    z₁ (hball (ball_subset_closedBall hz₁)) hgkz₁).trans hle_sum

/-! ### 4. Abstract Kobayashi pseudo-distance and Brody reparametrization -/

/-- Abstract Kobayashi pseudo-distance `d_Adm(x, y)` with respect to a family `Adm : Set (ℂ → X)`
of admissible discs `φ : ℂ → X` on `ball (0 : ℂ) 1`, defined as the infimum of Poincaré chain
lengths `∑ j, hyperbolicDist (a j) (b j)` over finite chains connecting `x` to `y`. -/
noncomputable def kobayashiDist {X : Type*} (Adm : Set (ℂ → X)) (x y : X) : ENNReal :=
  sInf {d : ENNReal | ∃ (n : ℕ) (p : Fin (n + 1) → X)
    (φ : Fin n → ℂ → X) (a b : Fin n → ℂ),
    p 0 = x ∧ p (Fin.last n) = y ∧
    (∀ j : Fin n, φ j ∈ Adm ∧ a j ∈ ball (0 : ℂ) 1 ∧ b j ∈ ball (0 : ℂ) 1 ∧
      φ j (a j) = p j.castSucc ∧ φ j (b j) = p j.succ) ∧
    d = ∑ j : Fin n, ENNReal.ofReal (TauCeti.hyperbolicDist (a j) (b j))}

lemma kobayashiDist_def {X : Type*} (Adm : Set (ℂ → X)) (x y : X) :
    kobayashiDist Adm x y = sInf {d : ENNReal | ∃ (n : ℕ) (p : Fin (n + 1) → X)
      (φ : Fin n → ℂ → X) (a b : Fin n → ℂ),
      p 0 = x ∧ p (Fin.last n) = y ∧
      (∀ j : Fin n, φ j ∈ Adm ∧ a j ∈ ball (0 : ℂ) 1 ∧ b j ∈ ball (0 : ℂ) 1 ∧
        φ j (a j) = p j.castSucc ∧ φ j (b j) = p j.succ) ∧
      d = ∑ j : Fin n, ENNReal.ofReal (TauCeti.hyperbolicDist (a j) (b j))} := by
  rfl

/-- Single-disc upper bound for `kobayashiDist`. -/
theorem kobayashiDist_le_hyperbolicDist {X : Type*} {Adm : Set (ℂ → X)} {φ : ℂ → X}
    (hφ : φ ∈ Adm) {a b : ℂ} (ha : a ∈ ball (0 : ℂ) 1) (hb : b ∈ ball (0 : ℂ) 1) :
    kobayashiDist Adm (φ a) (φ b) ≤ ENNReal.ofReal (TauCeti.hyperbolicDist a b) := by
  refine sInf_le ⟨1, ![φ a, φ b], fun _ ↦ φ, fun _ ↦ a, fun _ ↦ b, rfl, rfl,
    fun j ↦ ⟨hφ, ha, hb, ?_, ?_⟩, by simp⟩ <;> (fin_cases j; rfl)

@[simp]
theorem kobayashiDist_self {X : Type*} (Adm : Set (ℂ → X)) (x : X) :
    kobayashiDist Adm x x = 0 :=
  nonpos_iff_eq_zero.mp (sInf_le ⟨0, fun _ ↦ x, Fin.elim0, Fin.elim0, Fin.elim0, rfl, rfl,
    fun j ↦ j.elim0, by simp⟩)

/-- Symmetry of `kobayashiDist`. -/
theorem kobayashiDist_symm {X : Type*} (Adm : Set (ℂ → X)) (x y : X) :
    kobayashiDist Adm x y = kobayashiDist Adm y x := by
  suffices h : ∀ u v : X, kobayashiDist Adm u v ≤ kobayashiDist Adm v u from
    le_antisymm (h x y) (h y x)
  intro u v; refine le_sInf ?_
  rintro d ⟨n, p, φ, a, b, hp0, hpn, hchain, rfl⟩
  refine sInf_le ⟨n, fun k ↦ p k.rev, fun j ↦ φ j.rev, fun j ↦ b j.rev, fun j ↦ a j.rev,
    by simpa using hpn, by simpa using hp0, fun j ↦ ?_, ?_⟩
  · obtain ⟨hφ, ha, hb, hpa, hpb⟩ := hchain j.rev
    exact ⟨hφ, hb, ha, by simpa [Fin.rev_castSucc] using hpb, by simpa [Fin.rev_succ] using hpa⟩
  · rw [← Equiv.sum_comp Fin.revPerm]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [TauCeti.hyperbolicDist_comm]

/-- Triangle inequality for `kobayashiDist`. -/
theorem kobayashiDist_triangle {X : Type*} (Adm : Set (ℂ → X)) (x y z : X) :
    kobayashiDist Adm x z ≤ kobayashiDist Adm x y + kobayashiDist Adm y z := by
  rw [kobayashiDist_def Adm x y, kobayashiDist_def Adm y z, ENNReal.sInf_add]
  refine le_iInf fun d₁ ↦ le_iInf fun hd₁ ↦ ?_
  rw [ENNReal.add_sInf]; refine le_iInf fun d₂ ↦ le_iInf fun hd₂ ↦ ?_
  rcases hd₁ with ⟨n₁, p₁, φ₁, a₁, b₁, hp₁0, hp₁n, hchain₁, rfl⟩
  rcases hd₂ with ⟨n₂, p₂, φ₂, a₂, b₂, hp₂0, hp₂n, hchain₂, rfl⟩
  let p : Fin (n₁ + n₂ + 1) → X := fun k ↦
    if hk : (k : ℕ) ≤ n₁ then p₁ ⟨k, Nat.lt_succ_of_le hk⟩ else p₂ ⟨k - n₁, by omega⟩
  have hp_left : ∀ k : Fin (n₁ + 1), ∀ m : Fin (n₁ + n₂ + 1), (m : ℕ) = k → p m = p₁ k :=
    fun k m hmk ↦ by
      dsimp only [p]; split_ifs with hk
      · congr 1; exact Fin.ext hmk
      · omega
  have hp_right : ∀ k : Fin (n₂ + 1), ∀ m : Fin (n₁ + n₂ + 1),
      (m : ℕ) = n₁ + k → p m = p₂ k := fun k m hmk ↦ by
    dsimp only [p]; split_ifs with hk
    · have hk0 : (k : ℕ) = 0 := by omega
      have hfin0 : k = 0 := Fin.ext hk0
      have hl : (⟨(m : ℕ), Nat.lt_succ_of_le hk⟩ : Fin (n₁ + 1)) = Fin.last n₁ := by
        ext; simp [hmk, hk0]
      rw [hl, hfin0, hp₁n, hp₂0]
    · congr 1; ext; simp [hmk]
  let φ : Fin (n₁ + n₂) → ℂ → X := Fin.addCases φ₁ φ₂
  let a : Fin (n₁ + n₂) → ℂ := Fin.addCases a₁ a₂
  let b : Fin (n₁ + n₂) → ℂ := Fin.addCases b₁ b₂
  refine sInf_le ⟨n₁ + n₂, p, φ, a, b, (hp_left 0 0 rfl).trans hp₁0,
    (hp_right (Fin.last n₂) (Fin.last (n₁ + n₂)) rfl).trans hp₂n, fun j ↦ ?_, ?_⟩
  · refine Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j
    · obtain ⟨hφ, ha, hb, hpa, hpb⟩ := hchain₁ j₁
      refine ⟨by simpa [φ] using hφ, by simpa [a] using ha, by simpa [b] using hb, ?_, ?_⟩
      · simp only [φ, a, Fin.addCases_left]
        exact hpa.trans (hp_left j₁.castSucc (Fin.castAdd n₂ j₁).castSucc rfl).symm
      · simp only [φ, b, Fin.addCases_left]
        exact hpb.trans (hp_left j₁.succ (Fin.castAdd n₂ j₁).succ rfl).symm
    · obtain ⟨hφ, ha, hb, hpa, hpb⟩ := hchain₂ j₂
      refine ⟨by simpa [φ] using hφ, by simpa [a] using ha, by simpa [b] using hb, ?_, ?_⟩
      · simp only [φ, a, Fin.addCases_right]
        exact hpa.trans (hp_right j₂.castSucc (Fin.natAdd n₁ j₂).castSucc rfl).symm
      · simp only [φ, b, Fin.addCases_right]
        exact hpb.trans (hp_right j₂.succ (Fin.natAdd n₁ j₂).succ (by simp; omega)).symm
  · rw [Fin.sum_univ_add]; simp only [a, b, Fin.addCases_left, Fin.addCases_right]

/-- Distance-decreasing property of `kobayashiDist` under maps preserving admissible discs. -/
theorem kobayashiDist_map_le {X Y : Type*} {AdmX : Set (ℂ → X)} {AdmY : Set (ℂ → Y)}
    {f : X → Y} (hf : ∀ φ ∈ AdmX, f ∘ φ ∈ AdmY) (x y : X) :
    kobayashiDist AdmY (f x) (f y) ≤ kobayashiDist AdmX x y := by
  refine le_sInf ?_; rintro d ⟨n, p, φ, a, b, hp0, hpn, hchain, rfl⟩
  refine sInf_le ⟨n, f ∘ p, fun j ↦ f ∘ φ j, a, b, by simp [hp0], by simp [hpn], fun j ↦ ?_, rfl⟩
  obtain ⟨hφ, ha, hb, hpa, hpb⟩ := hchain j
  exact ⟨hf _ hφ, ha, hb, by simp [hpa], by simp [hpb]⟩

/-- **Kobayashi hyperbolicity rules out nonconstant entire curves**: if `kobayashiDist Adm`
separates distinct points of `X`, then no nonconstant map `f : ℂ → X` has all rescalings
`z ↦ f (R * z)` (`R > 0`) in `Adm`. -/
theorem not_exists_nonconst_entire_of_kobayashiHyperbolic {X : Type*} {Adm : Set (ℂ → X)}
    (hhyp : ∀ x y : X, kobayashiDist Adm x y = 0 → x = y) :
    ¬ ∃ f : ℂ → X, (∀ R : ℝ, 0 < R → (fun z ↦ f ((R : ℂ) * z)) ∈ Adm) ∧
      ∃ z w : ℂ, f z ≠ f w := by
  rintro ⟨f, hf, z, w, hne⟩
  have hdist0 : kobayashiDist Adm (f z) (f w) = 0 := by
    have htend : Tendsto (fun R : ℝ ↦
        ENNReal.ofReal (TauCeti.hyperbolicDist (z / (R : ℂ)) (w / (R : ℂ)))) atTop (𝓝 0) := by
      have htend_art : Tendsto (fun R : ℝ ↦ Real.artanh (‖z / (R : ℂ)‖) +
          Real.artanh (‖w / (R : ℂ)‖)) atTop (𝓝 0) := by
        have ht (u : ℂ) : Tendsto (fun R : ℝ ↦ Real.artanh (‖u / (R : ℂ)‖)) atTop (𝓝 0) := by
          have h0 : Tendsto (fun R : ℝ ↦ ‖u‖ / R) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop tendsto_id
          have hcomp : Tendsto (Real.artanh ∘ fun R : ℝ ↦ ‖u‖ / R) atTop (𝓝 (Real.artanh 0)) :=
            (Real.continuousAt_artanh (by norm_num)).tendsto.comp h0
          have hcomp' : Tendsto (fun R : ℝ ↦ Real.artanh (‖u‖ / R)) atTop (𝓝 0) := by
            simpa [Function.comp_def] using hcomp
          refine hcomp'.congr' (Filter.eventually_atTop.mpr ⟨(1 : ℝ), fun R hR ↦ ?_⟩)
          dsimp only; rw [norm_div, norm_real, Real.norm_of_nonneg (by linarith : 0 ≤ R)]
        simpa using (ht z).add (ht w)
      have hhyp_le : ∀ᶠ R : ℝ in atTop,
          TauCeti.hyperbolicDist (z / (R : ℂ)) (w / (R : ℂ)) ≤
            Real.artanh (‖z / (R : ℂ)‖) + Real.artanh (‖w / (R : ℂ)‖) := by
        filter_upwards [Filter.eventually_gt_atTop (max ‖z‖ ‖w‖ : ℝ)] with R hR
        have hRpos : 0 < R := lt_of_le_of_lt (le_trans (norm_nonneg z) (le_max_left _ _)) hR
        have hz_mem : z / (R : ℂ) ∈ ball (0 : ℂ) 1 := by
          rw [mem_ball_zero_iff, norm_div, norm_real, Real.norm_of_nonneg hRpos.le,
            div_lt_one hRpos]; exact lt_of_le_of_lt (le_max_left _ _) hR
        have hw_mem : w / (R : ℂ) ∈ ball (0 : ℂ) 1 := by
          rw [mem_ball_zero_iff, norm_div, norm_real, Real.norm_of_nonneg hRpos.le,
            div_lt_one hRpos]; exact lt_of_le_of_lt (le_max_right _ _) hR
        have htri := TauCeti.hyperbolicDist_triangle hz_mem hw_mem (mem_ball_self zero_lt_one)
        rwa [TauCeti.hyperbolicDist_zero_right, TauCeti.hyperbolicDist_comm (0 : ℂ) (w / (R : ℂ)),
          TauCeti.hyperbolicDist_zero_right] at htri
      have hreal0 : Tendsto (fun R : ℝ ↦ TauCeti.hyperbolicDist (z / (R : ℂ)) (w / (R : ℂ)))
          atTop (𝓝 0) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_art
          (Filter.Eventually.of_forall fun _ ↦ TauCeti.hyperbolicDist_nonneg _ _) hhyp_le
      simpa [Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp hreal0
    refine nonpos_iff_eq_zero.mp (ge_of_tendsto htend ?_)
    filter_upwards [Filter.eventually_gt_atTop (max ‖z‖ ‖w‖ : ℝ)] with R hR
    have hRpos : 0 < R := lt_of_le_of_lt (le_trans (norm_nonneg z) (le_max_left _ _)) hR
    have hz_mem : z / (R : ℂ) ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_div, norm_real, Real.norm_of_nonneg hRpos.le,
        div_lt_one hRpos]; exact lt_of_le_of_lt (le_max_left _ _) hR
    have hw_mem : w / (R : ℂ) ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_div, norm_real, Real.norm_of_nonneg hRpos.le,
        div_lt_one hRpos]; exact lt_of_le_of_lt (le_max_right _ _) hR
    have hle := kobayashiDist_le_hyperbolicDist (hf R hRpos) hz_mem hw_mem
    simpa [mul_div_cancel₀ _ (ofReal_ne_zero.mpr hRpos.ne')] using hle
  exact hne (hhyp _ _ hdist0)

/-- **Brody Reparametrization Lemma**: given `R > 0`, `c > 0`, and continuous `ρ : ℂ → ℝ` on
`closedBall 0 R` with `0 ≤ ρ` and `c ≤ ρ 0`, there exist `M ≥ c * R` and a Möbius reparametrization
`g` analytic on `ball 0 M` mapping `ball 0 M` into `ball 0 R` with `‖deriv g 0‖ * ρ (g 0) = 1`
and `‖deriv g w‖ * ρ (g w) ≤ M ^ 2 / (M ^ 2 - ‖w‖ ^ 2)` for all `w ∈ ball 0 M`. -/
theorem exists_brody_reparam {R c : ℝ} (hR : 0 < R) (hc : 0 < c) {ρ : ℂ → ℝ}
    (hρ_cont : ContinuousOn ρ (closedBall 0 R))
    (hρ_nn : ∀ z ∈ closedBall (0 : ℂ) R, 0 ≤ ρ z) (hρ0 : c ≤ ρ 0) :
    ∃ (M : ℝ) (g : ℂ → ℂ), c * R ≤ M ∧ AnalyticOnNhd ℂ g (ball 0 M) ∧
      MapsTo g (ball 0 M) (ball 0 R) ∧ ‖deriv g 0‖ * ρ (g 0) = 1 ∧
      ∀ w ∈ ball (0 : ℂ) M, ‖deriv g w‖ * ρ (g w) ≤ M ^ 2 / (M ^ 2 - ‖w‖ ^ 2) := by
  let H : ℂ → ℝ := fun z ↦ ((R ^ 2 - ‖z‖ ^ 2) / R) * ρ z
  have hH_cont : ContinuousOn H (closedBall 0 R) :=
    (((continuous_const.sub (continuous_norm.pow 2)).div_const R).continuousOn).mul hρ_cont
  obtain ⟨a, ha_cl, ha_max⟩ := (isCompact_closedBall (0 : ℂ) R).exists_isMaxOn
    ⟨0, mem_closedBall_self hR.le⟩ hH_cont
  set M : ℝ := H a
  have hH0 : c * R ≤ H 0 := by
    rw [show H 0 = R * ρ 0 by dsimp only [H]; rw [norm_zero]; field_simp [hR.ne']; ring,
      mul_comm c R]
    exact mul_le_mul_of_nonneg_left hρ0 hR.le
  have hcRM : c * R ≤ M := hH0.trans (ha_max (mem_closedBall_self hR.le))
  have hM_pos : 0 < M := lt_of_lt_of_le (mul_pos hc hR) hcRM
  have hHa_nn : 0 ≤ H a := mul_nonneg (div_nonneg (by
    have := mem_closedBall_zero_iff.mp ha_cl; nlinarith [norm_nonneg a]) hR.le) (hρ_nn a ha_cl)
  have ha_lt : ‖a‖ < R := by
    by_contra hge; push Not at hge
    have ha_norm : ‖a‖ = R := le_antisymm (mem_closedBall_zero_iff.mp ha_cl) hge
    have hHa0 : H a = 0 := by simp [H, ha_norm]
    linarith [hHa_nn]
  let b : ℂ := a / (R : ℂ)
  have hb_lt : ‖b‖ < 1 := by
    rw [norm_div, norm_real, Real.norm_of_nonneg hR.le, div_lt_one hR]; exact ha_lt
  let mb : ℂ → ℂ := fun ζ ↦ (ζ + b) / (1 + starRingEnd ℂ b * ζ)
  let g : ℂ → ℂ := fun w ↦ (R : ℂ) * mb (w / (M : ℂ))
  have hden_mb : ∀ ζ ∈ ball (0 : ℂ) 1, 1 + starRingEnd ℂ b * ζ ≠ 0 := fun ζ hζ ↦ by
    simpa [sub_eq_add_neg] using TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
      (mem_ball_zero_iff.mp hζ).le (by simpa using hb_lt : ‖-b‖ < 1)
  have hmb_maps : MapsTo mb (ball 0 1) (ball 0 1) := fun ζ hζ ↦ by
    rw [show mb ζ = (ζ - (-b)) / (1 - starRingEnd ℂ (-b) * ζ) by simp [mb, sub_eq_add_neg]]
    exact TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one (by simpa using hb_lt) hζ
  have hg_maps : MapsTo g (ball 0 M) (ball 0 R) := fun w hw ↦ by
    have hζ : w / (M : ℂ) ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_div, norm_real, Real.norm_of_nonneg hM_pos.le, div_lt_one hM_pos]
      exact mem_ball_zero_iff.mp hw
    rw [mem_ball_zero_iff, norm_mul, norm_real, Real.norm_of_nonneg hR.le]
    calc R * ‖mb (w / (M : ℂ))‖ < R * 1 :=
          mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp (hmb_maps hζ)) hR
      _ = R := mul_one R
  have hgA : AnalyticOnNhd ℂ g (ball 0 M) := fun w hw ↦ by
    have hζ : w / (M : ℂ) ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_div, norm_real, Real.norm_of_nonneg hM_pos.le, div_lt_one hM_pos]
      exact mem_ball_zero_iff.mp hw
    have hdivM : AnalyticAt ℂ (fun x : ℂ ↦ x / (M : ℂ)) w :=
      (analyticAt_id (z := w)).div (analyticAt_const (v := (M : ℂ)))
        (ofReal_ne_zero.mpr hM_pos.ne')
    exact (analyticAt_const (v := (R : ℂ))).mul
      ((hdivM.add (analyticAt_const (v := b))).div
        ((analyticAt_const (v := (1 : ℂ))).add
          ((analyticAt_const (v := starRingEnd ℂ b)).mul hdivM))
        (hden_mb _ hζ))
  have hmb_deriv : ∀ ζ ∈ ball (0 : ℂ) 1,
      HasDerivAt mb ((1 - starRingEnd ℂ b * b) / (1 + starRingEnd ℂ b * ζ) ^ 2) ζ := fun ζ hζ ↦ by
    have hnum : HasDerivAt (fun x : ℂ ↦ x + b) 1 ζ := (hasDerivAt_id ζ).add_const b
    have hden : HasDerivAt (fun x : ℂ ↦ 1 + starRingEnd ℂ b * x) (starRingEnd ℂ b) ζ := by
      simpa using ((hasDerivAt_id ζ).const_mul (starRingEnd ℂ b)).const_add 1
    convert hnum.div hden (hden_mb ζ hζ) using 1; ring
  have hmb_norm_deriv : ∀ ζ ∈ ball (0 : ℂ) 1,
      ‖deriv mb ζ‖ = (1 - ‖mb ζ‖ ^ 2) / (1 - ‖ζ‖ ^ 2) := fun ζ hζ ↦ by
    have hζ_lt : ‖ζ‖ < 1 := mem_ball_zero_iff.mp hζ
    have hnum_eq : ‖1 + starRingEnd ℂ b * ζ‖ ^ 2 - ‖ζ + b‖ ^ 2 =
        (1 - ‖b‖ ^ 2) * (1 - ‖ζ‖ ^ 2) := by
      rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq, normSq_add, normSq_add, normSq_one,
        normSq_mul, normSq_conj, normSq_eq_norm_sq, normSq_eq_norm_sq, one_mul,
        show (starRingEnd ℂ (starRingEnd ℂ b * ζ)).re = (ζ * starRingEnd ℂ b).re by
          simp [map_mul, mul_comm]]
      ring
    have h1 : 1 - ‖mb ζ‖ ^ 2 =
        (1 - ‖b‖ ^ 2) * (1 - ‖ζ‖ ^ 2) / ‖1 + starRingEnd ℂ b * ζ‖ ^ 2 := by
      rw [show mb ζ = (ζ + b) / (1 + starRingEnd ℂ b * ζ) from rfl, norm_div, div_pow,
        one_sub_div (pow_ne_zero 2 (norm_ne_zero_iff.mpr (hden_mb ζ hζ))), hnum_eq]
    rw [(hmb_deriv ζ hζ).deriv, norm_div, norm_pow,
      TauCeti.norm_one_sub_conj_mul_self_of_norm_le_one hb_lt.le, h1, div_div,
      mul_div_mul_right _ _ (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one hζ_lt).ne']
  have hg_deriv : ∀ w ∈ ball (0 : ℂ) M,
      ‖deriv g w‖ = ((R ^ 2 - ‖g w‖ ^ 2) / R) * (M / (M ^ 2 - ‖w‖ ^ 2)) := fun w hw ↦ by
    have hw_lt : ‖w‖ < M := mem_ball_zero_iff.mp hw
    have hζ : w / (M : ℂ) ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_div, norm_real, Real.norm_of_nonneg hM_pos.le, div_lt_one hM_pos]
      exact hw_lt
    have hd_at : HasDerivAt (fun x : ℂ ↦ x / (M : ℂ)) (M : ℂ)⁻¹ w := by
      simpa using (hasDerivAt_id w).div_const (M : ℂ)
    have hcomp : HasDerivAt g ((R : ℂ) * (deriv mb (w / (M : ℂ)) * (M : ℂ)⁻¹)) w := by
      rw [(hmb_deriv (w / (M : ℂ)) hζ).deriv]
      exact ((hmb_deriv (w / (M : ℂ)) hζ).comp w hd_at).const_mul (R : ℂ)
    have hnorm : ‖deriv g w‖ = (R / M) * ‖deriv mb (w / (M : ℂ))‖ := by
      rw [hcomp.deriv, norm_mul, norm_mul, norm_inv, norm_real, norm_real,
        Real.norm_of_nonneg hR.le, Real.norm_of_nonneg hM_pos.le]; ring
    rw [hnorm, hmb_norm_deriv _ hζ]
    have hmb_val : ‖mb (w / (M : ℂ))‖ = ‖g w‖ / R := by
      change ‖mb (w / (M : ℂ))‖ = ‖(R : ℂ) * mb (w / (M : ℂ))‖ / R
      rw [norm_mul, norm_real, Real.norm_of_nonneg hR.le, mul_div_cancel_left₀ _ hR.ne']
    have hMw_pos : 0 < M ^ 2 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
    rw [hmb_val, show ‖w / (M : ℂ)‖ = ‖w‖ / M by
      rw [norm_div, norm_real, Real.norm_of_nonneg hM_pos.le]]
    field_simp [hR.ne', hM_pos.ne', hMw_pos.ne']
  have hg0 : g 0 = a := by
    simp only [g, mb, zero_div, zero_add, mul_zero, add_zero, div_one, b,
      mul_div_cancel₀ _ (ofReal_ne_zero.mpr hR.ne')]
  refine ⟨M, g, hcRM, hgA, hg_maps, ?_, fun w hw ↦ ?_⟩
  · rw [hg_deriv 0 (mem_ball_self hM_pos), hg0, norm_zero,
      show ((R ^ 2 - ‖a‖ ^ 2) / R) * (M / (M ^ 2 - 0 ^ 2)) * ρ a =
        (((R ^ 2 - ‖a‖ ^ 2) / R) * ρ a) / M by field_simp [hM_pos.ne']; ring,
      show ((R ^ 2 - ‖a‖ ^ 2) / R) * ρ a = M from rfl, div_self hM_pos.ne']
  · have hHw_le : ((R ^ 2 - ‖g w‖ ^ 2) / R) * ρ (g w) ≤ M :=
      ha_max (ball_subset_closedBall (hg_maps hw))
    have hMw_pos : 0 < M ^ 2 - ‖w‖ ^ 2 := by
      have := mem_ball_zero_iff.mp hw; nlinarith [norm_nonneg w]
    rw [hg_deriv w hw, mul_assoc, mul_comm (M / (M ^ 2 - ‖w‖ ^ 2)), ← mul_assoc]
    calc (((R ^ 2 - ‖g w‖ ^ 2) / R) * ρ (g w)) * (M / (M ^ 2 - ‖w‖ ^ 2))
        ≤ M * (M / (M ^ 2 - ‖w‖ ^ 2)) :=
          mul_le_mul_of_nonneg_right hHw_le (div_nonneg hM_pos.le hMw_pos.le)
      _ = M ^ 2 / (M ^ 2 - ‖w‖ ^ 2) := by ring

/-! ### 5. Concrete `[Nontrivial]` witnesses -/

/-- Active `[Nontrivial]` witness for `orbifold_logDeriv_bound`: `g z = (z - 1 / 2) ^ 2` with
`m = 2`, `z₀ = 0`, `R = 1`, `M = 9 / 4`. -/
theorem exists_orbifold_logDeriv_bound_witness :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g (ball 0 1) ∧
      (∀ z ∈ ball (0 : ℂ) 1, ‖g z‖ ≤ (9 / 4 : ℝ)) ∧ g 0 ≠ 0 ∧
      (∀ a ∈ ball (0 : ℂ) 1, g a = 0 → 2 ≤ analyticOrderNatAt g a) ∧
      0 < ‖deriv g 0 / g 0‖ * ‖g 0‖ ^ ((1 : ℝ) / 2) ∧
      ‖deriv g 0 / g 0‖ * ‖g 0‖ ^ ((1 : ℝ) / 2) ≤
        (6 * (2 : ℕ) * (9 / 4 : ℝ) ^ ((1 : ℝ) / 2)) / 1 := by
  let g : ℂ → ℂ := fun z ↦ (z - (1 / 2 : ℂ)) ^ 2
  have hgA : AnalyticOnNhd ℂ g (ball 0 1) := fun _ _ ↦ (analyticAt_id.sub analyticAt_const).pow 2
  have hbdd : ∀ z ∈ ball (0 : ℂ) 1, ‖g z‖ ≤ (9 / 4 : ℝ) := fun z hz ↦ by
    have hzn : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have hle : ‖z - (1 / 2 : ℂ)‖ ≤ 3 / 2 := by
      have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
      linarith [norm_sub_le z (1 / 2 : ℂ)]
    calc ‖g z‖ = ‖z - (1 / 2 : ℂ)‖ ^ 2 := norm_pow _ 2
      _ ≤ (3 / 2 : ℝ) ^ 2 := by gcongr
      _ = 9 / 4 := by norm_num
  have hg0 : g 0 ≠ 0 := by norm_num [g]
  have hord : ∀ a ∈ ball (0 : ℂ) 1, g a = 0 → 2 ≤ analyticOrderNatAt g a := fun a _ ha ↦ by
    have ha' : a = 1 / 2 := sub_eq_zero.mp (sq_eq_zero_iff.mp ha)
    subst ha'
    have hord2 : analyticOrderAt g (1 / 2 : ℂ) = (2 : ℕ) :=
      analyticOrderAt_sub_const_pow (1 / 2 : ℂ) 2
    rw [analyticOrderNatAt, hord2]; rfl
  have hbound := orbifold_logDeriv_bound (m := 2) (by norm_num) one_pos (by norm_num) hgA hbdd hg0
    hord
  have hpos : 0 < ‖deriv g 0 / g 0‖ * ‖g 0‖ ^ ((1 : ℝ) / 2) := by
    have hd : HasDerivAt g (-1) 0 := by
      have h1 : HasDerivAt g ((2 : ℂ) * ((0 : ℂ) - (1 / 2 : ℂ)) ^ (2 - 1) * 1) 0 :=
        ((hasDerivAt_id (0 : ℂ)).sub_const (1 / 2 : ℂ)).pow 2
      convert h1 using 1; norm_num
    rw [hd.deriv, show g 0 = 1 / 4 by norm_num [g],
      show ‖(-1 : ℂ) / (1 / 4 : ℂ)‖ = 4 by norm_num, show ‖(1 / 4 : ℂ)‖ = 1 / 4 by norm_num]
    positivity
  exact ⟨g, hgA, hbdd, hg0, hord, hpos, by simpa using hbound⟩

/-- Separation witness for `const_of_isLocSubMeanValue_bddAbove`: the constant function `1` is
bounded above and constant, whereas `z ↦ ‖z‖ ^ 2` satisfies `IsLocSubMeanValue` on `ℂ` and is
nonconstant (hence unbounded above). -/
theorem exists_const_and_nonconst_isLocSubMeanValue_witness :
    (Continuous (fun _ : ℂ ↦ (1 : ℝ)) ∧ IsLocSubMeanValue (fun _ : ℂ ↦ (1 : ℝ)) univ ∧
      BddAbove (range (fun _ : ℂ ↦ (1 : ℝ))) ∧ ∀ _ _ : ℂ, (1 : ℝ) = 1) ∧
    (Continuous (fun z : ℂ ↦ ‖z‖ ^ 2) ∧ IsLocSubMeanValue (fun z : ℂ ↦ ‖z‖ ^ 2) univ ∧
      ¬ BddAbove (range (fun z : ℂ ↦ ‖z‖ ^ 2)) ∧ ‖(0 : ℂ)‖ ^ 2 ≠ ‖(1 : ℂ)‖ ^ 2) := by
  have hsub : IsLocSubMeanValue (fun z : ℂ ↦ ‖z‖ ^ 2) univ :=
    isLocSubMeanValue_norm_sq_of_differentiableOn isOpen_univ differentiable_id.differentiableOn
  have hne : ‖(0 : ℂ)‖ ^ 2 ≠ ‖(1 : ℂ)‖ ^ 2 := by norm_num
  exact ⟨⟨continuous_const, isLocSubMeanValue_const 1 isOpen_univ,
    ⟨1, by rintro _ ⟨_, rfl⟩; exact le_rfl⟩, fun _ _ ↦ rfl⟩,
    ⟨continuous_norm.pow 2, hsub,
      fun hb ↦ hne (const_of_isLocSubMeanValue_bddAbove (continuous_norm.pow 2) hsub hb 0 1), hne⟩⟩

/-- Positive `[Nontrivial]` witness for `kobayashiDist`: for holomorphic discs into `ball 0 1`,
`kobayashiDist` separates `0` and `1 / 2` and equals `ENNReal.ofReal (Real.artanh (1 / 2)) > 0`. -/
theorem kobayashiDist_unitDisc_zero_half_pos :
    let Adm : Set (ℂ → ℂ) :=
      {φ | DifferentiableOn ℂ φ (ball 0 1) ∧ MapsTo φ (ball 0 1) (ball 0 1)}
    kobayashiDist Adm 0 (1 / 2) = ENNReal.ofReal (Real.artanh (1 / 2)) ∧
      0 < kobayashiDist Adm 0 (1 / 2) := by
  intro Adm
  have hhalf_mem : (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; norm_num
  have hhalf_norm : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  have hupp : kobayashiDist Adm 0 (1 / 2) ≤ ENNReal.ofReal (Real.artanh (1 / 2)) := by
    have hle := kobayashiDist_le_hyperbolicDist (Adm := Adm) ⟨differentiableOn_id, mapsTo_id _⟩
      (mem_ball_self zero_lt_one) hhalf_mem
    rwa [id, id, TauCeti.hyperbolicDist_comm 0 (1 / 2 : ℂ), TauCeti.hyperbolicDist_zero_right,
      hhalf_norm] at hle
  have hlow : ENNReal.ofReal (Real.artanh (1 / 2)) ≤ kobayashiDist Adm 0 (1 / 2) := by
    refine le_sInf ?_; rintro d ⟨n, p, φ, a, b, hp0, hpn, hchain, rfl⟩
    have hmem_p : ∀ m : Fin (n + 1), p m ∈ ball (0 : ℂ) 1 := fun m ↦ by
      by_cases hm0 : (m : ℕ) = 0
      · have hm_eq : m = 0 := Fin.ext hm0
        rw [hm_eq, hp0]; exact mem_ball_self zero_lt_one
      · rw [show m = (⟨m.val - 1, by omega⟩ : Fin n).succ by ext; simp; omega,
          ← (hchain ⟨m.val - 1, by omega⟩).2.2.2.2]
        exact (hchain ⟨m.val - 1, by omega⟩).1.2 ((hchain ⟨m.val - 1, by omega⟩).2.2.1)
    have hsum_le : TauCeti.hyperbolicDist (p 0) (p (Fin.last n)) ≤
        ∑ j : Fin n, TauCeti.hyperbolicDist (a j) (b j) := by
      have hstep : ∀ k : ℕ, (hk : k ≤ n) →
          TauCeti.hyperbolicDist (p 0) (p ⟨k, Nat.lt_succ_of_le hk⟩) ≤
            ∑ j : Fin n, if (j : ℕ) < k then TauCeti.hyperbolicDist (a j) (b j) else 0 := by
        intro k; induction k with
        | zero => intro _; simp
        | succ k ih =>
          intro hk; let j₀ : Fin n := ⟨k, hk⟩
          obtain ⟨hφ, ha, hb, hpa, hpb⟩ := hchain j₀
          have htri := TauCeti.hyperbolicDist_triangle (hmem_p 0)
            (hmem_p ⟨k + 1, Nat.lt_succ_of_le hk⟩)
            (hmem_p ⟨k, Nat.lt_succ_of_le (Nat.le_of_lt hk)⟩)
          have hsp := TauCeti.hyperbolicDist_map_le hφ.1 hφ.2 ha hb
          rw [hpa, hpb] at hsp
          have hsum_step : (∑ j : Fin n, if (j : ℕ) < k + 1 then TauCeti.hyperbolicDist (a j) (b j)
              else 0) =
              (∑ j : Fin n, if (j : ℕ) < k then TauCeti.hyperbolicDist (a j) (b j) else 0) +
                TauCeti.hyperbolicDist (a j₀) (b j₀) := by
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀),
              ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀)]
            simp only [j₀, lt_add_iff_pos_right, zero_lt_one, ↓reduceIte, lt_self_iff_false]
            have hrest : ∑ x ∈ Finset.univ.erase j₀,
                (if (x : ℕ) < k + 1 then TauCeti.hyperbolicDist (a x) (b x) else 0) =
                ∑ x ∈ Finset.univ.erase j₀,
                (if (x : ℕ) < k then TauCeti.hyperbolicDist (a x) (b x) else 0) :=
              Finset.sum_congr rfl fun x hx ↦ by
                have hne : (x : ℕ) ≠ k := fun h ↦ Finset.ne_of_mem_erase hx (Fin.ext h)
                simp only [Nat.lt_succ_iff_lt_or_eq, hne, or_false]
            rw [hrest]; ring
          rw [hsum_step]; exact htri.trans (add_le_add (ih (Nat.le_of_lt hk)) hsp)
      simpa [Fin.last] using hstep n le_rfl
    rw [hp0, hpn, TauCeti.hyperbolicDist_comm 0 (1 / 2 : ℂ), TauCeti.hyperbolicDist_zero_right,
      hhalf_norm] at hsum_le
    rw [← ENNReal.ofReal_sum_of_nonneg fun j _ ↦ TauCeti.hyperbolicDist_nonneg _ _]
    exact ENNReal.ofReal_le_ofReal hsum_le
  have heq := le_antisymm hupp hlow
  exact ⟨heq, heq ▸ ENNReal.ofReal_pos.mpr (Real.artanh_pos ⟨by norm_num, by norm_num⟩)⟩

end Complex
