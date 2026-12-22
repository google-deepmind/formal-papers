module

public import PaperLib.Analysis.Complex.ThreeCircles
public import PaperLib.Analysis.Fourier.PaleyWienerSpace

import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.PSeries

/-!
# Levin–Boas Exponential-Type Formula and Blaschke Zero Conditions for Paley–Wiener Functions

For any nonzero entire function $f : \mathbb{C} \to \mathbb{C}$ of exponential type, the infimum
exponential type $\tau(f)$ (`Complex.expGrowthType`) coincides with the radial maximum-modulus
limit superior $\limsup_{r \to \infty} r^{-1} \log M_f(r)$, where
$M_f(r) = \sup_{|z| = r} |f(z)|$ is represented on the canonical `Complex.circleMaxNorm f 0 r`
carrier with explicit `Filter.IsBoundedUnder` and `Filter.IsCoboundedUnder` guards and strict
positivity $M_f(r) > 0$ for all $r > 0$.

Via Jensen's circle-average formula (`AnalyticOnNhd.circleAverage_log_norm`), Möbius disk
automorphisms, and Cayley pullbacks from the open upper half-plane, any injective sequence of zeros
$(w_i)_{i \in \iota}$ of a nonzero function $f \in B^2_\sigma$ (`MeasureTheory.PaleyWienerSpace`)
satisfies the two-sided Blaschke summability condition
$\sum_{i \in \iota} |\mathrm{Im}\,w_i| / (1 + |w_i|^2) < \infty$. In particular, no nonzero element
of $B^2_\sigma$ can vanish along a complex arithmetic progression $w_0 + n c$ ($n \in \mathbb{N}$)
with $\mathrm{Im}\,c \ne 0$.

## Main declarations

* `Complex.norm_le_circleMaxNorm_of_differentiable`,
  `Complex.circleMaxNorm_mono_of_differentiable`,
  `Complex.circleMaxNorm_pos_of_differentiable_ne_zero`,
  `Complex.circleMaxNorm_pos_of_differentiable_of_ne_zero`: entire maximum-modulus bounds and
  strict positivity of `Complex.circleMaxNorm f 0 r`.
* `Complex.isBoundedUnder_log_circleMaxNorm_div`,
  `Complex.isCoboundedUnder_log_circleMaxNorm_div`,
  `Complex.expGrowthType_eq_limsup_log_circleMaxNorm`,
  `Complex.limsup_log_circleMaxNorm_exp_mul`: the guarded Levin–Boas `limsup` formula for
  `Complex.expGrowthType` and its exact evaluation on `z ↦ exp (c * z)`.
* `Complex.summable_one_sub_norm_of_analyticOnNhd_ball_bounded`,
  `Complex.summable_one_sub_norm_sq_of_analyticOnNhd_ball_bounded`,
  `Complex.summable_im_div_one_add_norm_sq_of_upperHalfPlane_bounded`: Blaschke zero summability
  for bounded holomorphic functions on the open unit disk and open upper half-plane.
* `MeasureTheory.PaleyWienerSpace.summable_abs_im_div_one_add_norm_sq_of_zeros`,
  `MeasureTheory.PaleyWienerSpace.eq_zero_of_zeros_arithProg_im_ne_zero`: two-sided Blaschke zero
  summability on `PaleyWienerSpace σ` and vanishing from non-real arithmetic-progression zeros.
* `MeasureTheory.PaleyWienerSpace.reproducingKernel_pi_zero_apply_nat_succ`,
  `MeasureTheory.PaleyWienerSpace.exists_ne_zero_zeros_real_arithProg`,
  `Complex.differentiable_hasExponentialTypeLE_sin_I_mul_zeros_im_arithProg`,
  `Complex.not_memLp_two_sin_I_mul`: sharpness witnesses for $\mathrm{Im}\,c \ne 0$ and for the
  $L^2(\mathbb{R})$ hypothesis.

## References

* Pham Viet Hai, Waleed Noor, Osmar Reis Severiano, *Cyclicity of composition operators on the
  Paley-Wiener spaces*, arXiv:2411.01339 (2024) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Filter MeasureTheory Metric Real Set
open scoped Topology

/-! ### 1. Radial Maximum Modulus and the Levin–Boas `limsup` Formula -/

namespace Complex

/-- For an entire map `f : ℂ → E` and `‖z‖ ≤ r`, `‖f z‖ ≤ circleMaxNorm f 0 r`. -/
theorem norm_le_circleMaxNorm_of_differentiable {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {f : ℂ → E} (hf : Differentiable ℂ f) {z : ℂ} {r : ℝ} (hz : ‖z‖ ≤ r) :
    ‖f z‖ ≤ circleMaxNorm f 0 r :=
  norm_le_circleMaxNorm_of_mem_closedBall hf.continuous.continuousOn hf.differentiableOn
    (mem_closedBall_zero_iff.mpr hz)

/-- Monotonicity of the radial maximum modulus `circleMaxNorm f 0 r` for entire `f` and
`0 ≤ r₁ ≤ r₂`. -/
theorem circleMaxNorm_mono_of_differentiable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : ℂ → E} (hf : Differentiable ℂ f) {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr : r₁ ≤ r₂) :
    circleMaxNorm f 0 r₁ ≤ circleMaxNorm f 0 r₂ :=
  circleMaxNorm_mono hr₁ hr hf.continuous.continuousOn hf.differentiableOn

/-- If `f : ℂ → E` is entire, `f z₀ ≠ 0`, and `‖z₀‖ ≤ r`, then `0 < circleMaxNorm f 0 r`. -/
theorem circleMaxNorm_pos_of_differentiable_ne_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {f : ℂ → E} (hf : Differentiable ℂ f) {z₀ : ℂ} (hz₀ : f z₀ ≠ 0)
    {r : ℝ} (hr : ‖z₀‖ ≤ r) :
    0 < circleMaxNorm f 0 r :=
  (norm_pos_iff.mpr hz₀).trans_le (norm_le_circleMaxNorm_of_differentiable hf hr)

/-- If `f : ℂ → ℂ` is entire and not identically zero (`f ≠ 0`), then `0 < circleMaxNorm f 0 r`
for every positive radius `r > 0`. -/
theorem circleMaxNorm_pos_of_differentiable_of_ne_zero {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hf0 : f ≠ 0) {r : ℝ} (hr : 0 < r) :
    0 < circleMaxNorm f 0 r := by
  by_contra hle
  push Not at hle
  have hball : ∀ z ∈ ball (0 : ℂ) r, f z = 0 := fun z hz ↦ by
    have hnorm : ‖f z‖ ≤ 0 :=
      (norm_le_circleMaxNorm_of_differentiable hf (mem_ball_zero_iff.mp hz).le).trans hle
    exact norm_le_zero_iff.mp hnorm
  have hev : f =ᶠ[𝓝 0] 0 :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hr)) hball
  have han : AnalyticOnNhd ℂ f univ := hf.differentiableOn.analyticOnNhd isOpen_univ
  have hall := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (mem_univ 0)
    hev
  exact hf0 (funext fun z ↦ hall (mem_univ z))

/-- For an entire function `f : ℂ → ℂ` of exponential type, the logarithmic growth quotient
`r ↦ Real.log (circleMaxNorm f 0 r) / r` is bounded above along `Filter.atTop`. -/
theorem isBoundedUnder_log_circleMaxNorm_div {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (htype : HasExponentialType f) :
    IsBoundedUnder (· ≤ ·) atTop (fun r : ℝ ↦ Real.log (circleMaxNorm f 0 r) / r) := by
  obtain ⟨A, B, hA, hB, hb⟩ := hasExponentialType_iff.mp htype
  refine ⟨max (Real.log A) 0 + B,
    Filter.eventually_map.mpr (Filter.eventually_atTop.mpr ⟨1, fun r hr ↦ ?_⟩)⟩
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  have hM_nn : 0 ≤ circleMaxNorm f 0 r :=
    circleMaxNorm_nonneg hr_pos.le hf.continuous.continuousOn
  rcases hM_nn.eq_or_lt with h0 | hpos
  · rw [← h0, Real.log_zero, zero_div]
    linarith [le_max_right (Real.log A) 0]
  · have hM_le : circleMaxNorm f 0 r ≤ A * Real.exp (B * r) := by
      rw [circleMaxNorm_le_iff hr_pos.le hf.continuous.continuousOn]
      intro z hz
      rw [mem_sphere_zero_iff_norm] at hz
      simpa [hz] using hb z
    have hlog_le : Real.log (circleMaxNorm f 0 r) ≤ max (Real.log A) 0 + B * r := by
      calc Real.log (circleMaxNorm f 0 r)
          ≤ Real.log (A * Real.exp (B * r)) := Real.log_le_log hpos hM_le
        _ = Real.log A + B * r := by rw [Real.log_mul hA.ne' (Real.exp_pos _).ne', Real.log_exp]
        _ ≤ max (Real.log A) 0 + B * r := by linarith [le_max_left (Real.log A) 0]
    have hdiv : (max (Real.log A) 0 + B * r) / r ≤ max (Real.log A) 0 + B := by
      rw [add_div, mul_div_cancel_right₀ B hr_pos.ne']
      linarith [div_le_self (le_max_right (Real.log A) 0) hr]
    exact (div_le_div_of_nonneg_right hlog_le hr_pos.le).trans hdiv

private lemma nonneg_of_eventually_log_circleMaxNorm_div_le {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hf0 : f ≠ 0) {a : ℝ} (ha : ∀ᶠ r : ℝ in atTop, Real.log (circleMaxNorm f 0 r) / r ≤ a) :
    0 ≤ a := by
  have hpos1 : 0 < circleMaxNorm f 0 1 :=
    circleMaxNorm_pos_of_differentiable_of_ne_zero hf hf0 zero_lt_one
  have hlow : ∀ᶠ r : ℝ in atTop, Real.log (circleMaxNorm f 0 1) / r ≤ a := by
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ), ha] with r hr hra
    have hr_pos : 0 < r := zero_lt_one.trans_le hr
    have hmono := circleMaxNorm_mono_of_differentiable hf zero_le_one hr
    exact (div_le_div_of_nonneg_right (Real.log_le_log hpos1 hmono) hr_pos.le).trans hra
  have htend : Tendsto (fun r : ℝ ↦ Real.log (circleMaxNorm f 0 1) / r) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  exact le_of_tendsto htend hlow

/-- For any nonzero entire function `f : ℂ → ℂ`, `r ↦ Real.log (circleMaxNorm f 0 r) / r` is
cobounded under `(· ≤ ·)` along `Filter.atTop` (with every eventual upper bound nonnegative). -/
theorem isCoboundedUnder_log_circleMaxNorm_div {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hf0 : f ≠ 0) :
    IsCoboundedUnder (· ≤ ·) atTop (fun r : ℝ ↦ Real.log (circleMaxNorm f 0 r) / r) := by
  refine ⟨0, fun a ha ↦ ?_⟩
  exact nonneg_of_eventually_log_circleMaxNorm_div_le hf hf0 (Filter.eventually_map.mp ha)

/-- **Levin–Boas `limsup` Formula for Exponential Type**: for every nonzero entire function
`f : ℂ → ℂ` of exponential type,
`expGrowthType f = limsup_{r → ∞} (log (circleMaxNorm f 0 r) / r)`. -/
theorem expGrowthType_eq_limsup_log_circleMaxNorm {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (htype : HasExponentialType f) (hf0 : f ≠ 0) :
    expGrowthType f =
      Filter.limsup (fun r : ℝ ↦ Real.log (circleMaxNorm f 0 r) / r) Filter.atTop := by
  let u : ℝ → ℝ := fun r ↦ Real.log (circleMaxNorm f 0 r) / r
  let U : Set ℝ := {a : ℝ | ∀ᶠ r : ℝ in atTop, u r ≤ a}
  have hU_ne : U.Nonempty := isBoundedUnder_log_circleMaxNorm_div hf htype
  have hU_lb : ∀ a ∈ U, 0 ≤ a :=
    fun a ha ↦ nonneg_of_eventually_log_circleMaxNorm_div_le hf hf0 ha
  have hU_bdd : BddBelow U := ⟨0, hU_lb⟩
  have hL_eq : Filter.limsup u atTop = sInf U := Filter.limsup_eq
  have hL_nn : 0 ≤ Filter.limsup u atTop := hL_eq ▸ le_csInf hU_ne hU_lb
  let S : Set ℝ := {B : ℝ | 0 < B ∧ ∃ A : ℝ, 0 < A ∧ ∀ z : ℂ, ‖f z‖ ≤ A * Real.exp (B * ‖z‖)}
  obtain ⟨A₀, B₀, hA₀, hB₀, hb₀⟩ := hasExponentialType_iff.mp htype
  have hS_ne : S.Nonempty := ⟨B₀, hB₀, A₀, hA₀, hb₀⟩
  have hS_bdd : BddBelow S := ⟨0, fun _ hB ↦ hB.1.le⟩
  rw [expGrowthType_def]
  refine le_antisymm ?_ ?_
  · refine le_of_forall_pos_le_add fun ε hε ↦ csInf_le hS_bdd ?_
    set L := Filter.limsup u atTop
    refine ⟨by linarith, ?_⟩
    have hlt : sInf U < L + ε / 2 := by rw [← hL_eq]; linarith
    obtain ⟨a, haU, ha_lt⟩ := (csInf_lt_iff hU_bdd hU_ne).mp hlt
    obtain ⟨R₁, hR₁⟩ := Filter.eventually_atTop.mp haU
    let R₀ : ℝ := max R₁ 1
    have hR₀_pos : 0 < R₀ := lt_of_lt_of_le zero_lt_one (le_max_right R₁ 1)
    let A : ℝ := max (circleMaxNorm f 0 R₀) 1
    have hA_pos : 0 < A := lt_of_lt_of_le zero_lt_one (le_max_right _ 1)
    refine ⟨A, hA_pos, fun z ↦ ?_⟩
    by_cases hz : ‖z‖ ≤ R₀
    · calc ‖f z‖ ≤ circleMaxNorm f 0 R₀ := norm_le_circleMaxNorm_of_differentiable hf hz
        _ ≤ A * 1 := by simp [A]
        _ ≤ A * Real.exp ((L + ε) * ‖z‖) :=
            mul_le_mul_of_nonneg_left
              (Real.one_le_exp (mul_nonneg (by linarith) (norm_nonneg z))) hA_pos.le
    · push Not at hz
      have hr_pos : 0 < ‖z‖ := hR₀_pos.trans hz
      have hM_pos : 0 < circleMaxNorm f 0 ‖z‖ :=
        circleMaxNorm_pos_of_differentiable_of_ne_zero hf hf0 hr_pos
      have hu_le : Real.log (circleMaxNorm f 0 ‖z‖) / ‖z‖ ≤ L + ε :=
        (hR₁ ‖z‖ ((le_max_left R₁ 1).trans hz.le)).trans (by linarith)
      have hlog_le : Real.log (circleMaxNorm f 0 ‖z‖) ≤ (L + ε) * ‖z‖ :=
        (div_le_iff₀ hr_pos).mp hu_le
      calc ‖f z‖ ≤ circleMaxNorm f 0 ‖z‖ := norm_le_circleMaxNorm_of_differentiable hf le_rfl
        _ = Real.exp (Real.log (circleMaxNorm f 0 ‖z‖)) := (Real.exp_log hM_pos).symm
        _ ≤ Real.exp ((L + ε) * ‖z‖) := Real.exp_le_exp.mpr hlog_le
        _ = 1 * Real.exp ((L + ε) * ‖z‖) := (one_mul _).symm
        _ ≤ A * Real.exp ((L + ε) * ‖z‖) :=
            mul_le_mul_of_nonneg_right (le_max_right _ 1) (Real.exp_pos _).le
  · refine le_csInf hS_ne fun B ⟨hB_pos, A, hA_pos, hb⟩ ↦ ?_
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [hL_eq]
    refine csInf_le hU_bdd (Filter.eventually_atTop.mpr ⟨|Real.log A| / ε + 1, fun r hr ↦ ?_⟩)
    have hdiv_nn : 0 ≤ |Real.log A| / ε := div_nonneg (abs_nonneg _) hε.le
    have hr_pos : 0 < r := by linarith
    have hM_pos : 0 < circleMaxNorm f 0 r :=
      circleMaxNorm_pos_of_differentiable_of_ne_zero hf hf0 hr_pos
    have hM_le : circleMaxNorm f 0 r ≤ A * Real.exp (B * r) := by
      rw [circleMaxNorm_le_iff hr_pos.le hf.continuous.continuousOn]
      intro z hz
      rw [mem_sphere_zero_iff_norm] at hz
      simpa [hz] using hb z
    have hlog : Real.log (circleMaxNorm f 0 r) ≤ |Real.log A| + B * r := by
      calc Real.log (circleMaxNorm f 0 r)
          ≤ Real.log (A * Real.exp (B * r)) := Real.log_le_log hM_pos hM_le
        _ = Real.log A + B * r := by
            rw [Real.log_mul hA_pos.ne' (Real.exp_pos _).ne', Real.log_exp]
        _ ≤ |Real.log A| + B * r := by linarith [le_abs_self (Real.log A)]
    have hquot : |Real.log A| / r ≤ ε := by
      rw [div_le_iff₀ hr_pos]
      have h1 : |Real.log A| = (|Real.log A| / ε) * ε := (div_mul_cancel₀ _ hε.ne').symm
      nlinarith
    calc u r ≤ (|Real.log A| + B * r) / r := div_le_div_of_nonneg_right hlog hr_pos.le
      _ = |Real.log A| / r + B := by rw [add_div, mul_div_cancel_right₀ B hr_pos.ne']
      _ ≤ B + ε := by linarith

/-- Explicit evaluation of the Levin–Boas `limsup` formula on `z ↦ exp (c * z)`. -/
theorem limsup_log_circleMaxNorm_exp_mul (c : ℂ) :
    Filter.limsup
      (fun r : ℝ ↦ Real.log (circleMaxNorm (fun z : ℂ ↦ Complex.exp (c * z)) 0 r) / r)
      Filter.atTop = ‖c‖ := by
  have hf : Differentiable ℂ (fun z : ℂ ↦ Complex.exp (c * z)) := by fun_prop
  have htype : HasExponentialType (fun z : ℂ ↦ Complex.exp (c * z)) :=
    (HasExponentialTypeLE.of_norm_le_exp (σ := ‖c‖) (A := 1) fun z ↦ by
      rw [one_mul, Complex.norm_exp]
      exact Real.exp_le_exp.mpr ((re_le_norm (c * z)).trans_eq (norm_mul c z))).hasExponentialType
  have hf0 : (fun z : ℂ ↦ Complex.exp (c * z)) ≠ 0 := fun h ↦
    Complex.exp_ne_zero 0 (by simpa using congr_fun h 0)
  rw [← expGrowthType_eq_limsup_log_circleMaxNorm hf htype hf0, expGrowthType_exp_mul]

/-! ### 2. Blaschke Zero Summability on the Unit Disk and Upper Half-Plane -/

private lemma summable_one_sub_norm_of_ball_bounded_zero_ne_zero {ι : Type*}
    {H : ℂ → ℂ} (hH_an : AnalyticOnNhd ℂ H (ball 0 1))
    {M : ℝ} (hH_bd : ∀ z ∈ ball (0 : ℂ) 1, ‖H z‖ ≤ M) (hH0 : H 0 ≠ 0)
    {ζ : ι → ℂ} (hζ_inj : Function.Injective ζ)
    (hζ_mem : ∀ i, ζ i ∈ ball (0 : ℂ) 1) (hζ_zero : ∀ i, H (ζ i) = 0) :
    Summable (fun i : ι ↦ 1 - ‖ζ i‖) := by
  let M' : ℝ := max M 1
  have hM'_ge : 1 ≤ M' := le_max_right M 1
  have hM'_pos : 0 < M' := lt_of_lt_of_le zero_lt_one hM'_ge
  have hH0_pos : 0 < ‖H 0‖ := norm_pos_iff.mpr hH0
  have hζ_ne : ∀ i, ζ i ≠ 0 := fun i h0 ↦ hH0 (h0 ▸ hζ_zero i)
  have hζ_lt : ∀ i, ‖ζ i‖ < 1 := fun i ↦ mem_ball_zero_iff.mp (hζ_mem i)
  have hnn : ∀ i : ι, 0 ≤ 1 - ‖ζ i‖ := fun i ↦ sub_nonneg.mpr (hζ_lt i).le
  refine summable_of_sum_le hnn (c := Real.log M' - Real.log ‖H 0‖) fun s ↦ ?_
  by_cases hs : s.Nonempty
  · let r₀ : ℝ := max (s.sup' hs (fun i ↦ ‖ζ i‖)) (1 / 2)
    have hr₀_lt : r₀ < 1 := max_lt ((Finset.sup'_lt_iff hs).mpr fun i _ ↦ hζ_lt i) (by norm_num)
    have hr₀_pos : 0 < r₀ := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) (le_max_right _ _)
    have hr_gt : ∀ r' ∈ Ioo r₀ 1,
        ∑ i ∈ s, Real.log (r' / ‖ζ i‖) ≤ Real.log M' - Real.log ‖H 0‖ := by
      intro r' hr'
      have hr'_pos : 0 < r' := hr₀_pos.trans hr'.1
      have hcb_sub : closedBall (0 : ℂ) r' ⊆ ball 0 1 :=
        closedBall_subset_ball hr'.2
      have hH_cb : AnalyticOnNhd ℂ H (closedBall 0 r') := hH_an.mono hcb_sub
      have hH_cb' : AnalyticOnNhd ℂ H (closedBall 0 |r'|) := by
        rwa [abs_of_pos hr'_pos]
      have hjensen := hH_cb'.circleAverage_log_norm hH0
      rw [abs_of_pos hr'_pos] at hjensen
      have havg_le : circleAverage (fun w : ℂ ↦ Real.log ‖H w‖) 0 r' ≤ Real.log M' := by
        calc circleAverage (fun w : ℂ ↦ Real.log ‖H w‖) 0 r'
            ≤ circleAverage (fun _ : ℂ ↦ Real.log M') 0 r' := by
              refine circleAverage_mono
                (hH_cb'.mono sphere_subset_closedBall).meromorphicOn.circleIntegrable_log_norm
                (circleIntegrable_const _ _ _) fun w hw ↦ ?_
              rw [abs_of_pos hr'_pos] at hw
              rcases eq_or_ne (H w) 0 with hw0 | hw0
              · rw [hw0, norm_zero, Real.log_zero]; exact Real.log_nonneg hM'_ge
              · exact Real.log_le_log (norm_pos_iff.mpr hw0)
                  ((hH_bd w (hcb_sub (sphere_subset_closedBall hw))).trans (le_max_left M 1))
          _ = Real.log M' := circleAverage_const _ _ _
      have hζ_cb : ∀ i ∈ s, ζ i ∈ closedBall (0 : ℂ) r' := fun i hi ↦ by
        rw [mem_closedBall_zero_iff]
        exact ((Finset.le_sup' (fun j ↦ ‖ζ j‖) hi).trans (le_max_left _ _)).trans hr'.1.le
      have hdiv_ge : ∀ i ∈ s,
          (1 : ℝ) ≤ MeromorphicOn.divisor H (closedBall 0 r') (ζ i) := fun i hi ↦ by
        rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hH_cb (hζ_cb i hi)]
        have hntop : analyticOrderAt H (ζ i) ≠ ⊤ := fun htop ↦
          hH0 (hH_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero
            (convex_ball 0 1).isPreconnected (hζ_mem i)
            (analyticOrderAt_eq_top.mp htop) (mem_ball_self zero_lt_one))
        obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hntop
        have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr fun hm0 ↦ by
          have hne0 : analyticOrderAt H (ζ i) ≠ 0 := by
            rw [ne_eq, (hH_cb (ζ i) (hζ_cb i hi)).analyticOrderAt_eq_zero]
            exact not_not.mpr (hζ_zero i)
          exact hne0 (by rw [← hm, hm0]; rfl)
        rw [← hm, ENat.map_natCast, WithTop.untop₀_coe, Int.cast_natCast]
        exact_mod_cast hm1
      let term : ℂ → ℝ := fun w ↦
        (MeromorphicOn.divisor H (closedBall 0 r') w : ℝ) * Real.log (r' * ‖0 - w‖⁻¹)
      have hterm_nn : ∀ w : ℂ, 0 ≤ term w := fun w ↦ by
        dsimp only [term]
        by_cases hw : w ∈ closedBall (0 : ℂ) r'
        · by_cases hw0 : w = 0
          · subst hw0
            rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hH_cb hw,
              (hH_cb 0 hw).analyticOrderAt_eq_zero.mpr hH0]; simp
          · refine mul_nonneg (mod_cast MeromorphicOn.AnalyticOnNhd.divisor_nonneg hH_cb w)
              (Real.log_nonneg ?_)
            rw [zero_sub, norm_neg, ← div_eq_mul_inv, one_le_div (norm_pos_iff.mpr hw0)]
            simpa [mem_closedBall_zero_iff] using hw
        · rw [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hw, Int.cast_zero, zero_mul]
      have hsupp : term.support.Finite :=
        ((MeromorphicOn.divisor H (closedBall 0 r')).finiteSupport
          (isCompact_closedBall 0 r')).subset
          fun w hw h0 ↦ hw (by dsimp only [term]; rw [h0, Int.cast_zero, zero_mul])
      have hsum_le : ∑ i ∈ s, Real.log (r' / ‖ζ i‖) ≤ ∑ᶠ w, term w := by
        let S : Finset ℂ := hsupp.toFinset ∪ s.image ζ
        rw [finsum_eq_sum_of_support_subset _ (fun w hw ↦
          Finset.mem_coe.mpr (Finset.mem_union_left _ (hsupp.mem_toFinset.mpr hw)))]
        calc ∑ i ∈ s, Real.log (r' / ‖ζ i‖)
            ≤ ∑ w ∈ s.image ζ, term w := by
              rw [Finset.sum_image (fun a _ b _ hab ↦ hζ_inj hab)]
              refine Finset.sum_le_sum fun i hi ↦ ?_
              have hlog_nn : 0 ≤ Real.log (r' / ‖ζ i‖) := Real.log_nonneg
                ((one_le_div (norm_pos_iff.mpr (hζ_ne i))).mpr
                  (by simpa [mem_closedBall_zero_iff] using hζ_cb i hi))
              dsimp only [term]; rw [zero_sub, norm_neg, ← div_eq_mul_inv]
              simpa using mul_le_mul_of_nonneg_right (hdiv_ge i hi) hlog_nn
          _ ≤ ∑ w ∈ S, term w := Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right
              fun w _ _ ↦ hterm_nn w
      linarith
    have htend : Tendsto (fun r' : ℝ ↦ ∑ i ∈ s, Real.log (r' / ‖ζ i‖))
        (𝓝[<] 1) (𝓝 (∑ i ∈ s, Real.log (1 / ‖ζ i‖))) := by
      classical
      refine s.induction_on (by simp) fun j t hjt ih ↦ ?_
      simp only [Finset.sum_insert hjt]
      have hpos_j : 0 < ‖ζ j‖ := norm_pos_iff.mpr (hζ_ne j)
      have hj : Tendsto (fun r' : ℝ ↦ Real.log (r' / ‖ζ j‖)) (𝓝[<] 1)
          (𝓝 (Real.log (1 / ‖ζ j‖))) :=
        ((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).div_const ‖ζ j‖).log
          (div_pos zero_lt_one hpos_j).ne'
      exact hj.add ih
    have hev : ∀ᶠ r' : ℝ in 𝓝[<] 1,
        ∑ i ∈ s, Real.log (r' / ‖ζ i‖) ≤ Real.log M' - Real.log ‖H 0‖ :=
      Filter.eventually_of_mem (Ioo_mem_nhdsLT hr₀_lt) hr_gt
    have hlim_le : ∑ i ∈ s, Real.log (1 / ‖ζ i‖) ≤ Real.log M' - Real.log ‖H 0‖ :=
      le_of_tendsto htend hev
    refine (Finset.sum_le_sum fun i _ ↦ ?_).trans hlim_le
    have hpos_i : 0 < ‖ζ i‖ := norm_pos_iff.mpr (hζ_ne i)
    have hlog := Real.log_le_sub_one_of_pos hpos_i
    rw [one_div, Real.log_inv]
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs, Finset.sum_empty, sub_nonneg]
    exact Real.log_le_log hH0_pos
      ((hH_bd 0 (mem_ball_self zero_lt_one)).trans (le_max_left M 1))

private lemma diskAut_denom_ne_zero {a w : ℂ} (ha : ‖a‖ < 1) (hw : ‖w‖ < 1) :
    1 + star a * w ≠ 0 := by
  intro h0
  have hmul : ‖star a * w‖ < 1 := by
    rw [norm_mul, norm_star]
    nlinarith [norm_nonneg a, norm_nonneg w]
  have heq : star a * w = -1 := eq_neg_of_add_eq_zero_right h0
  rw [heq, norm_neg, norm_one] at hmul
  exact lt_irrefl 1 hmul

private lemma one_sub_norm_sq_diskAut {a w : ℂ} (ha : ‖a‖ < 1) (hw : ‖w‖ < 1) :
    1 - ‖(w + a) / (1 + star a * w)‖ ^ 2 =
      (1 - ‖a‖ ^ 2) * (1 - ‖w‖ ^ 2) / ‖1 + star a * w‖ ^ 2 := by
  have hden : 1 + star a * w ≠ 0 := diskAut_denom_ne_zero ha hw
  have hden_sq : ‖1 + star a * w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hden)
  rw [norm_div, div_pow, one_sub_div hden_sq]
  congr 1
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im, Complex.star_def,
    Complex.conj_re, Complex.conj_im]
  ring

/-- **Blaschke Zero Condition on the Open Unit Disk**: if `H : ℂ → ℂ` is holomorphic and bounded on
`Metric.ball 0 1`, is not identically zero on `Metric.ball 0 1`, and vanishes along an injective
family `ζ : ι → ℂ` in `Metric.ball 0 1`, then `∑ᵢ (1 - ‖ζ i‖) < ∞`. -/
theorem summable_one_sub_norm_of_analyticOnNhd_ball_bounded {ι : Type*}
    {H : ℂ → ℂ} (hH_an : AnalyticOnNhd ℂ H (ball 0 1))
    (hH_bd : ∃ M : ℝ, ∀ z ∈ ball (0 : ℂ) 1, ‖H z‖ ≤ M)
    (hH_ne : ∃ z₀ ∈ ball (0 : ℂ) 1, H z₀ ≠ 0)
    {ζ : ι → ℂ} (hζ_inj : Function.Injective ζ)
    (hζ_mem : ∀ i, ζ i ∈ ball (0 : ℂ) 1) (hζ_zero : ∀ i, H (ζ i) = 0) :
    Summable (fun i : ι ↦ 1 - ‖ζ i‖) := by
  obtain ⟨M, hM⟩ := hH_bd
  obtain ⟨z₀, hz₀_mem, hz₀_ne⟩ := hH_ne
  have hz₀ : ‖z₀‖ < 1 := mem_ball_zero_iff.mp hz₀_mem
  let ψ : ℂ → ℂ := fun w ↦ (w + z₀) / (1 + star z₀ * w)
  let φ : ℂ → ℂ := fun z ↦ (z + -z₀) / (1 + star (-z₀) * z)
  have hψ_ball : ∀ w ∈ ball (0 : ℂ) 1, ψ w ∈ ball (0 : ℂ) 1 := fun w hw ↦ by
    rw [mem_ball_zero_iff] at hw ⊢
    have hpos : 0 < 1 - ‖ψ w‖ ^ 2 := by
      dsimp only [ψ]
      rw [one_sub_norm_sq_diskAut hz₀ hw]
      have hden : 0 < ‖1 + star z₀ * w‖ ^ 2 :=
        pow_pos (norm_pos_iff.mpr (diskAut_denom_ne_zero hz₀ hw)) 2
      exact div_pos (mul_pos (by nlinarith [norm_nonneg z₀]) (by nlinarith [norm_nonneg w])) hden
    nlinarith [norm_nonneg (ψ w)]
  have hφ_ball : ∀ z ∈ ball (0 : ℂ) 1, φ z ∈ ball (0 : ℂ) 1 := fun z hz ↦ by
    rw [mem_ball_zero_iff] at hz ⊢
    have hnz₀ : ‖-z₀‖ < 1 := by simpa using hz₀
    have hpos : 0 < 1 - ‖φ z‖ ^ 2 := by
      dsimp only [φ]
      rw [one_sub_norm_sq_diskAut hnz₀ hz]
      have hden : 0 < ‖1 + star (-z₀) * z‖ ^ 2 :=
        pow_pos (norm_pos_iff.mpr (diskAut_denom_ne_zero hnz₀ hz)) 2
      exact div_pos (mul_pos (by nlinarith [norm_nonneg (-z₀)]) (by nlinarith [norm_nonneg z]))
        hden
    nlinarith [norm_nonneg (φ z)]
  have hψφ : ∀ z ∈ ball (0 : ℂ) 1, ψ (φ z) = z := fun z hz ↦ by
    rw [mem_ball_zero_iff] at hz
    have hnz₀ : ‖-z₀‖ < 1 := by simpa using hz₀
    have hden1 : 1 + star (-z₀) * z ≠ 0 := diskAut_denom_ne_zero hnz₀ hz
    have hden1' : 1 - z * star z₀ ≠ 0 := by
      rw [star_neg] at hden1
      exact fun h0 ↦ hden1 (by linear_combination h0)
    have hden2 : 1 + star z₀ * φ z ≠ 0 :=
      diskAut_denom_ne_zero hz₀ (mem_ball_zero_iff.mp (hφ_ball z (mem_ball_zero_iff.mpr hz)))
    rw [show ψ (φ z) = (φ z + z₀) / (1 + star z₀ * φ z) from rfl, div_eq_iff hden2]
    have hφ_eq : φ z = (z - z₀) / (1 - z * star z₀) := by
      dsimp only [φ]
      rw [star_neg, neg_mul, mul_comm (star z₀) z, ← sub_eq_add_neg, ← sub_eq_add_neg]
    rw [hφ_eq]
    field_simp [hden1']
    ring
  have hψ_diff : DifferentiableOn ℂ ψ (ball 0 1) := fun w hw ↦
    ((differentiableAt_id.add (differentiableAt_const z₀)).div
      ((differentiableAt_const (1 : ℂ)).add
        ((differentiableAt_const (star z₀)).mul differentiableAt_id))
      (diskAut_denom_ne_zero hz₀ (mem_ball_zero_iff.mp hw))).differentiableWithinAt
  have hHψ_diff : DifferentiableOn ℂ (H ∘ ψ) (ball 0 1) :=
    hH_an.differentiableOn.comp hψ_diff hψ_ball
  have hHψ_an : AnalyticOnNhd ℂ (H ∘ ψ) (ball 0 1) := hHψ_diff.analyticOnNhd isOpen_ball
  have hHψ_bd : ∀ w ∈ ball (0 : ℂ) 1, ‖(H ∘ ψ) w‖ ≤ M := fun w hw ↦ hM (ψ w) (hψ_ball w hw)
  have hHψ0 : (H ∘ ψ) 0 ≠ 0 := by
    dsimp only [Function.comp_apply, ψ]
    simpa using hz₀_ne
  let wseq : ι → ℂ := fun i ↦ φ (ζ i)
  have hw_inj : Function.Injective wseq := fun i j hij ↦ by
    have h := congrArg ψ hij
    rw [hψφ (ζ i) (hζ_mem i), hψφ (ζ j) (hζ_mem j)] at h
    exact hζ_inj h
  have hw_mem : ∀ i, wseq i ∈ ball (0 : ℂ) 1 := fun i ↦ hφ_ball (ζ i) (hζ_mem i)
  have hw_zero : ∀ i, (H ∘ ψ) (wseq i) = 0 := fun i ↦ by
    dsimp only [Function.comp_apply, wseq]
    rw [hψφ (ζ i) (hζ_mem i), hζ_zero i]
  have hsum_w : Summable (fun i : ι ↦ 1 - ‖wseq i‖) :=
    summable_one_sub_norm_of_ball_bounded_zero_ne_zero hHψ_an hHψ_bd hHψ0 hw_inj hw_mem hw_zero
  have hc_pos : 0 < 1 - ‖z₀‖ ^ 2 := by nlinarith [norm_nonneg z₀]
  refine Summable.of_nonneg_of_le (fun i ↦ sub_nonneg.mpr (mem_ball_zero_iff.mp (hζ_mem i)).le)
    (f := fun i : ι ↦ (8 / (1 - ‖z₀‖ ^ 2)) * (1 - ‖wseq i‖)) (fun i ↦ ?_) (hsum_w.mul_left _)
  have hζi : ‖ζ i‖ < 1 := mem_ball_zero_iff.mp (hζ_mem i)
  have hwi : ‖wseq i‖ < 1 := mem_ball_zero_iff.mp (hw_mem i)
  have hnz₀ : ‖-z₀‖ < 1 := by simpa using hz₀
  have hid := one_sub_norm_sq_diskAut hnz₀ hζi
  change 1 - ‖wseq i‖ ^ 2 = (1 - ‖-z₀‖ ^ 2) * (1 - ‖ζ i‖ ^ 2) / ‖1 + star (-z₀) * ζ i‖ ^ 2 at hid
  rw [norm_neg] at hid
  have hden_le : ‖1 + star (-z₀) * ζ i‖ ≤ 2 := by
    calc ‖1 + star (-z₀) * ζ i‖ ≤ ‖(1 : ℂ)‖ + ‖star (-z₀) * ζ i‖ := norm_add_le _ _
      _ = 1 + ‖z₀‖ * ‖ζ i‖ := by rw [norm_one, norm_mul, norm_star, norm_neg]
      _ ≤ 2 := by nlinarith [norm_nonneg z₀, norm_nonneg (ζ i)]
  have hden_sq_pos : 0 < ‖1 + star (-z₀) * ζ i‖ ^ 2 :=
    pow_pos (norm_pos_iff.mpr (diskAut_denom_ne_zero hnz₀ hζi)) 2
  have hden_sq_le : ‖1 + star (-z₀) * ζ i‖ ^ 2 ≤ 4 := by
    nlinarith [norm_nonneg (1 + star (-z₀) * ζ i)]
  have hsq_le_w : 1 - ‖wseq i‖ ^ 2 ≤ 2 * (1 - ‖wseq i‖) := by nlinarith [norm_nonneg (wseq i)]
  have hζ_le_sq : 1 - ‖ζ i‖ ≤ 1 - ‖ζ i‖ ^ 2 := by nlinarith [norm_nonneg (ζ i)]
  have hprod : (1 - ‖z₀‖ ^ 2) * (1 - ‖ζ i‖ ^ 2) ≤ 4 * (1 - ‖wseq i‖ ^ 2) := by
    have heq := (div_eq_iff hden_sq_pos.ne').mp hid.symm
    have hnn_w : 0 ≤ 1 - ‖wseq i‖ ^ 2 := by nlinarith [norm_nonneg (wseq i)]
    nlinarith
  have hdiv_le : 1 - ‖ζ i‖ ^ 2 ≤ (4 / (1 - ‖z₀‖ ^ 2)) * (1 - ‖wseq i‖ ^ 2) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hc_pos]
    linarith
  have h1 : (4 / (1 - ‖z₀‖ ^ 2)) * (1 - ‖wseq i‖ ^ 2) ≤
      (8 / (1 - ‖z₀‖ ^ 2)) * (1 - ‖wseq i‖) := by
    have hc4 : 0 ≤ 4 / (1 - ‖z₀‖ ^ 2) := div_nonneg (by norm_num) hc_pos.le
    calc (4 / (1 - ‖z₀‖ ^ 2)) * (1 - ‖wseq i‖ ^ 2)
        ≤ (4 / (1 - ‖z₀‖ ^ 2)) * (2 * (1 - ‖wseq i‖)) :=
          mul_le_mul_of_nonneg_left hsq_le_w hc4
      _ = (8 / (1 - ‖z₀‖ ^ 2)) * (1 - ‖wseq i‖) := by ring
  exact hζ_le_sq.trans (hdiv_le.trans h1)

/-- Quadratic form `∑ᵢ (1 - ‖ζ i‖ ^ 2) < ∞` of the Blaschke zero condition on `Metric.ball 0 1`. -/
theorem summable_one_sub_norm_sq_of_analyticOnNhd_ball_bounded {ι : Type*}
    {H : ℂ → ℂ} (hH_an : AnalyticOnNhd ℂ H (ball 0 1))
    (hH_bd : ∃ M : ℝ, ∀ z ∈ ball (0 : ℂ) 1, ‖H z‖ ≤ M)
    (hH_ne : ∃ z₀ ∈ ball (0 : ℂ) 1, H z₀ ≠ 0)
    {ζ : ι → ℂ} (hζ_inj : Function.Injective ζ)
    (hζ_mem : ∀ i, ζ i ∈ ball (0 : ℂ) 1) (hζ_zero : ∀ i, H (ζ i) = 0) :
    Summable (fun i : ι ↦ 1 - ‖ζ i‖ ^ 2) := by
  have h1 := summable_one_sub_norm_of_analyticOnNhd_ball_bounded hH_an hH_bd hH_ne hζ_inj hζ_mem
    hζ_zero
  refine Summable.of_nonneg_of_le (fun i ↦ ?_) (f := fun i ↦ 2 * (1 - ‖ζ i‖)) (fun i ↦ ?_)
    (h1.mul_left 2)
  · have hlt := mem_ball_zero_iff.mp (hζ_mem i)
    nlinarith [norm_nonneg (ζ i)]
  · have hlt := mem_ball_zero_iff.mp (hζ_mem i)
    nlinarith [norm_nonneg (ζ i)]

/-- **Blaschke Zero Condition on the Open Upper Half-Plane**: if `h : ℂ → ℂ` is holomorphic and
bounded on `{z : ℂ | 0 < z.im}`, is not identically zero on `{z : ℂ | 0 < z.im}`, and vanishes
along an injective family `w : ι → ℂ` in `{z : ℂ | 0 < z.im}`, then
`∑ᵢ (w i).im / (1 + ‖w i‖ ^ 2) < ∞`. -/
theorem summable_im_div_one_add_norm_sq_of_upperHalfPlane_bounded {ι : Type*}
    {h : ℂ → ℂ} (hh_an : AnalyticOnNhd ℂ h {z : ℂ | 0 < z.im})
    (hh_bd : ∃ M : ℝ, ∀ z : ℂ, 0 < z.im → ‖h z‖ ≤ M)
    (hh_ne : ∃ z₀ : ℂ, 0 < z₀.im ∧ h z₀ ≠ 0)
    {w : ι → ℂ} (hw_inj : Function.Injective w)
    (hw_im : ∀ i, 0 < (w i).im) (hw_zero : ∀ i, h (w i) = 0) :
    Summable (fun i : ι ↦ (w i).im / (1 + ‖w i‖ ^ 2)) := by
  obtain ⟨M, hM⟩ := hh_bd
  obtain ⟨z₀, hy₀, hz₀_ne⟩ := hh_ne
  let x₀ : ℝ := z₀.re
  let y₀ : ℝ := z₀.im
  have hy₀_pos : 0 < y₀ := hy₀
  let Ψ : ℂ → ℂ := fun ζ ↦ (x₀ : ℂ) + Complex.I * (y₀ : ℂ) * (1 + ζ) / (1 - ζ)
  let Φ : ℂ → ℂ := fun z ↦ ((z - (x₀ : ℂ)) - Complex.I * (y₀ : ℂ)) /
    ((z - (x₀ : ℂ)) + Complex.I * (y₀ : ℂ))
  have h1_sub_ne : ∀ ζ : ℂ, ‖ζ‖ < 1 → 1 - ζ ≠ 0 := fun ζ hζ h0 ↦ by
    rw [sub_eq_zero] at h0; rw [← h0, norm_one] at hζ; exact lt_irrefl 1 hζ
  have hΨ_im : ∀ ζ ∈ ball (0 : ℂ) 1, 0 < (Ψ ζ).im := fun ζ hζ ↦ by
    rw [mem_ball_zero_iff] at hζ
    have hden_ne : 1 - ζ ≠ 0 := h1_sub_ne ζ hζ
    have hden_pos : 0 < Complex.normSq (1 - ζ) := Complex.normSq_pos.mpr hden_ne
    have hre : ((1 + ζ) / (1 - ζ)).re = (1 - ‖ζ‖ ^ 2) / Complex.normSq (1 - ζ) := by
      simp only [Complex.div_re, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
        Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.one_re, Complex.one_im]
      ring
    have him_eq : (Ψ ζ).im = y₀ * ((1 + ζ) / (1 - ζ)).re := by
      dsimp only [Ψ]
      rw [mul_div_assoc, Complex.add_im, Complex.ofReal_im, zero_add, mul_assoc,
        Complex.I_mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [him_eq, hre]
    exact mul_pos hy₀_pos (div_pos (by nlinarith [norm_nonneg ζ]) hden_pos)
  have hΦ_den_ne : ∀ z : ℂ, 0 < z.im → (z - (x₀ : ℂ)) + Complex.I * (y₀ : ℂ) ≠ 0 :=
    fun z hz h0 ↦ by
      have him := congrArg Complex.im h0
      simp only [Complex.add_im, Complex.sub_im, Complex.ofReal_im, sub_zero,
        Complex.I_mul_im, Complex.ofReal_re, Complex.zero_im] at him
      linarith
  have hΦ_norm_sq : ∀ z : ℂ, 0 < z.im →
      1 - ‖Φ z‖ ^ 2 = 4 * y₀ * z.im / ‖(z - (x₀ : ℂ)) + Complex.I * (y₀ : ℂ)‖ ^ 2 := by
    intro z hz
    have hden := hΦ_den_ne z hz
    have hden_sq : ‖(z - (x₀ : ℂ)) + Complex.I * (y₀ : ℂ)‖ ^ 2 ≠ 0 :=
      pow_ne_zero 2 (norm_ne_zero_iff.mpr hden)
    dsimp only [Φ]
    rw [norm_div, div_pow, one_sub_div hden_sq]
    congr 1
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_mul_re, Complex.I_mul_im]
    ring
  have hΦ_ball : ∀ z : ℂ, 0 < z.im → Φ z ∈ ball (0 : ℂ) 1 := fun z hz ↦ by
    rw [mem_ball_zero_iff]
    have hpos : 0 < 1 - ‖Φ z‖ ^ 2 := by
      rw [hΦ_norm_sq z hz]
      exact div_pos (by positivity) (pow_pos (norm_pos_iff.mpr (hΦ_den_ne z hz)) 2)
    nlinarith [norm_nonneg (Φ z)]
  have hΨΦ : ∀ z : ℂ, 0 < z.im → Ψ (Φ z) = z := fun z hz ↦ by
    have hden1 : (z - (x₀ : ℂ)) + Complex.I * (y₀ : ℂ) ≠ 0 := hΦ_den_ne z hz
    have hden2 : 1 - Φ z ≠ 0 := h1_sub_ne (Φ z) (mem_ball_zero_iff.mp (hΦ_ball z hz))
    have hyC : (y₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy₀_pos.ne'
    have hIy : Complex.I * (y₀ : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero hyC
    dsimp only [Ψ, Φ]
    field_simp [hden1, hden2, hIy, hyC, Complex.I_ne_zero]
    ring
  have hΨ_diff : DifferentiableOn ℂ Ψ (ball 0 1) := fun ζ hζ ↦
    ((differentiableAt_const (x₀ : ℂ)).add
      (((differentiableAt_const (Complex.I * (y₀ : ℂ))).mul
        ((differentiableAt_const (1 : ℂ)).add differentiableAt_id)).div
        ((differentiableAt_const (1 : ℂ)).sub differentiableAt_id)
        (h1_sub_ne ζ (mem_ball_zero_iff.mp hζ)))).differentiableWithinAt
  have hhΨ_an : AnalyticOnNhd ℂ (h ∘ Ψ) (ball 0 1) :=
    (hh_an.differentiableOn.comp hΨ_diff fun ζ hζ ↦ hΨ_im ζ hζ).analyticOnNhd isOpen_ball
  have hhΨ_bd : ∃ M' : ℝ, ∀ ζ ∈ ball (0 : ℂ) 1, ‖(h ∘ Ψ) ζ‖ ≤ M' :=
    ⟨M, fun ζ hζ ↦ hM (Ψ ζ) (hΨ_im ζ hζ)⟩
  have hhΨ_ne : ∃ ζ₀ ∈ ball (0 : ℂ) 1, (h ∘ Ψ) ζ₀ ≠ 0 := by
    refine ⟨0, mem_ball_self zero_lt_one, ?_⟩
    dsimp only [Function.comp_apply, Ψ]
    have hΨ0 : (x₀ : ℂ) + Complex.I * (y₀ : ℂ) * (1 + 0) / (1 - 0) = z₀ := by
      simp [x₀, y₀, mul_comm Complex.I, Complex.re_add_im]
    rwa [hΨ0]
  let ζ : ι → ℂ := fun i ↦ Φ (w i)
  have hζ_inj : Function.Injective ζ := fun i j hij ↦ by
    have heq := congrArg Ψ hij
    rw [hΨΦ (w i) (hw_im i), hΨΦ (w j) (hw_im j)] at heq
    exact hw_inj heq
  have hζ_mem : ∀ i, ζ i ∈ ball (0 : ℂ) 1 := fun i ↦ hΦ_ball (w i) (hw_im i)
  have hζ_zero : ∀ i, (h ∘ Ψ) (ζ i) = 0 := fun i ↦ by
    dsimp only [Function.comp_apply, ζ]
    rw [hΨΦ (w i) (hw_im i), hw_zero i]
  have hsum_ζ := summable_one_sub_norm_sq_of_analyticOnNhd_ball_bounded
    hhΨ_an hhΨ_bd hhΨ_ne hζ_inj hζ_mem hζ_zero
  let K : ℝ := |x₀| + y₀ + 1
  have hK_ge : 1 ≤ K := by dsimp only [K]; linarith [abs_nonneg x₀]
  refine Summable.of_nonneg_of_le (fun i ↦ div_nonneg (hw_im i).le (by positivity))
    (f := fun i : ι ↦ (K ^ 2 / (2 * y₀)) * (1 - ‖ζ i‖ ^ 2)) (fun i ↦ ?_) (hsum_ζ.mul_left _)
  have hwi_im : 0 < (w i).im := hw_im i
  have hid := hΦ_norm_sq (w i) hwi_im
  change 1 - ‖ζ i‖ ^ 2 = 4 * y₀ * (w i).im / ‖(w i - (x₀ : ℂ)) + Complex.I * (y₀ : ℂ)‖ ^ 2 at hid
  have hden_norm : ‖(w i - (x₀ : ℂ)) + Complex.I * (y₀ : ℂ)‖ ≤ ‖w i‖ + K := by
    calc ‖(w i - (x₀ : ℂ)) + Complex.I * (y₀ : ℂ)‖
        ≤ ‖w i - (x₀ : ℂ)‖ + ‖Complex.I * (y₀ : ℂ)‖ := norm_add_le _ _
      _ ≤ ‖w i‖ + ‖(x₀ : ℂ)‖ + ‖Complex.I * (y₀ : ℂ)‖ := by linarith [norm_sub_le (w i) (x₀ : ℂ)]
      _ = ‖w i‖ + |x₀| + y₀ := by
          rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, one_mul,
            Complex.norm_real, Real.norm_of_nonneg hy₀_pos.le]
      _ ≤ ‖w i‖ + K := by dsimp only [K]; linarith
  have hden_sq_le : ‖(w i - (x₀ : ℂ)) + Complex.I * (y₀ : ℂ)‖ ^ 2 ≤
      2 * K ^ 2 * (1 + ‖w i‖ ^ 2) := by
    have h1 : (‖w i‖ + K) ^ 2 ≤ 2 * ‖w i‖ ^ 2 + 2 * K ^ 2 := by nlinarith [sq_nonneg (‖w i‖ - K)]
    have h2 : 2 * ‖w i‖ ^ 2 + 2 * K ^ 2 ≤ 2 * K ^ 2 * (1 + ‖w i‖ ^ 2) := by
      have hK_sq : 1 ≤ K ^ 2 := by nlinarith
      nlinarith [sq_nonneg ‖w i‖]
    have hsq : ‖(w i - (x₀ : ℂ)) + Complex.I * (y₀ : ℂ)‖ ^ 2 ≤ (‖w i‖ + K) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hden_norm 2
    exact hsq.trans (h1.trans h2)
  have hden_sq_pos : 0 < ‖(w i - (x₀ : ℂ)) + Complex.I * (y₀ : ℂ)‖ ^ 2 :=
    pow_pos (norm_pos_iff.mpr (hΦ_den_ne (w i) hwi_im)) 2
  have h1_add_pos : 0 < 1 + ‖w i‖ ^ 2 := by positivity
  have heq := (div_eq_iff hden_sq_pos.ne').mp hid.symm
  have hζ_nn : 0 ≤ 1 - ‖ζ i‖ ^ 2 := by
    have hlt := mem_ball_zero_iff.mp (hζ_mem i)
    nlinarith [norm_nonneg (ζ i)]
  have hmul_le : 4 * y₀ * (w i).im ≤ (1 - ‖ζ i‖ ^ 2) * (2 * K ^ 2 * (1 + ‖w i‖ ^ 2)) := by
    rw [heq]
    exact mul_le_mul_of_nonneg_left hden_sq_le hζ_nn
  rw [div_le_iff₀ h1_add_pos]
  have hy2 : 0 < 2 * y₀ := by positivity
  have hgoal : (w i).im * (2 * y₀) ≤ K ^ 2 * (1 - ‖ζ i‖ ^ 2) * (1 + ‖w i‖ ^ 2) := by linarith
  calc (w i).im = ((w i).im * (2 * y₀)) / (2 * y₀) := by rw [mul_div_cancel_right₀ _ hy2.ne']
    _ ≤ (K ^ 2 * (1 - ‖ζ i‖ ^ 2) * (1 + ‖w i‖ ^ 2)) / (2 * y₀) :=
        div_le_div_of_nonneg_right hgoal hy2.le
    _ = K ^ 2 / (2 * y₀) * (1 - ‖ζ i‖ ^ 2) * (1 + ‖w i‖ ^ 2) := by ring

end Complex

/-! ### 3. Two-Sided Blaschke Zero Condition and Arithmetic Progressions in `PaleyWienerSpace` -/

namespace MeasureTheory
namespace PaleyWienerSpace

private lemma summable_im_div_of_entire_exp_bound {ι : Type*} {σ C : ℝ}
    {g : ℂ → ℂ} (hg : Differentiable ℂ g) (hg0 : g ≠ 0)
    (hbd : ∀ z : ℂ, ‖g z‖ ≤ C * Real.exp (σ * |z.im|))
    {w : ι → ℂ} (hw_inj : Function.Injective w)
    (hw_im : ∀ i, 0 < (w i).im) (hw_zero : ∀ i, g (w i) = 0) :
    Summable (fun i : ι ↦ (w i).im / (1 + ‖w i‖ ^ 2)) := by
  let h : ℂ → ℂ := fun z ↦ Complex.exp (Complex.I * (σ : ℂ) * z) * g z
  have hh_diff : Differentiable ℂ h := by fun_prop
  have hh_an : AnalyticOnNhd ℂ h {z : ℂ | 0 < z.im} :=
    hh_diff.differentiableOn.analyticOnNhd (isOpen_lt continuous_const Complex.continuous_im)
  have hh_bd : ∃ M : ℝ, ∀ z : ℂ, 0 < z.im → ‖h z‖ ≤ M := by
    refine ⟨C, fun z hz ↦ ?_⟩
    dsimp only [h]
    rw [norm_mul, Complex.norm_exp]
    have hre : (Complex.I * (σ : ℂ) * z).re = -σ * z.im := by
      simp [mul_assoc, Complex.mul_im]
    rw [hre]
    calc Real.exp (-σ * z.im) * ‖g z‖
        ≤ Real.exp (-σ * z.im) * (C * Real.exp (σ * |z.im|)) :=
          mul_le_mul_of_nonneg_left (hbd z) (Real.exp_pos _).le
      _ = C * (Real.exp (-σ * z.im) * Real.exp (σ * z.im)) := by
          rw [abs_of_pos hz]; ring
      _ = C := by rw [← Real.exp_add]; simp
  have hh_ne : ∃ z₀ : ℂ, 0 < z₀.im ∧ h z₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    have hopen : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
    have hI_mem : Complex.I ∈ {z : ℂ | 0 < z.im} := by simp
    have hg_uhp : ∀ z ∈ {z : ℂ | 0 < z.im}, g z = 0 := fun z hz ↦
      (mul_eq_zero.mp (hall z hz)).resolve_left (Complex.exp_ne_zero _)
    have hev : g =ᶠ[𝓝 Complex.I] 0 :=
      Filter.eventually_of_mem (hopen.mem_nhds hI_mem) hg_uhp
    have han : AnalyticOnNhd ℂ g univ := hg.differentiableOn.analyticOnNhd isOpen_univ
    have hzero := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_univ (mem_univ Complex.I) hev
    exact hg0 (funext fun z ↦ hzero (mem_univ z))
  exact Complex.summable_im_div_one_add_norm_sq_of_upperHalfPlane_bounded
    hh_an hh_bd hh_ne hw_inj hw_im fun i ↦ by dsimp only [h]; rw [hw_zero i, mul_zero]

/-- **Two-Sided Blaschke Zero Condition for `PaleyWienerSpace σ`**: for any `0 ≤ σ`, nonzero
`f ∈ PaleyWienerSpace σ`, and injective sequence of zeros `w : ι → ℂ` with `f (w i) = 0`,
`∑ᵢ |(w i).im| / (1 + ‖w i‖ ^ 2) < ∞`. -/
theorem summable_abs_im_div_one_add_norm_sq_of_zeros {ι : Type*} {σ : ℝ} (hσ : 0 ≤ σ)
    {f : PaleyWienerSpace σ} (hf : f ≠ 0)
    {w : ι → ℂ} (hw_inj : Function.Injective w) (hw_zero : ∀ i, f (w i) = 0) :
    Summable (fun i : ι ↦ |(w i).im| / (1 + ‖w i‖ ^ 2)) := by
  have hf_fun_ne : (f : ℂ → ℂ) ≠ 0 := fun h0 ↦
    hf (PaleyWienerSpace.ext fun z ↦ congr_fun h0 z)
  let C : ℝ := ‖f.memLp.toLp (fun x : ℝ ↦ f x)‖ * (1 + Real.exp σ)
  have hbd : ∀ z : ℂ, ‖f z‖ ≤ C * Real.exp (σ * |z.im|) :=
    Complex.norm_le_exp_mul_abs_im_of_memLp hσ f.differentiable f.hasExponentialTypeLE f.memLp
  let S_pos := {i : ι // 0 < (w i).im}
  let S_neg := {i : ι // (w i).im < 0}
  have hsum_pos : Summable (fun j : S_pos ↦ (w j.val).im / (1 + ‖w j.val‖ ^ 2)) :=
    summable_im_div_of_entire_exp_bound f.differentiable hf_fun_ne hbd
      (hw_inj.comp Subtype.val_injective) (fun j ↦ j.property) (fun j ↦ hw_zero j.val)
  have hneg_ne : (fun z : ℂ ↦ f (-z)) ≠ 0 := fun h0 ↦
    hf_fun_ne (funext fun z ↦ by simpa using congr_fun h0 (-z))
  have hsum_neg : Summable (fun j : S_neg ↦ (-w j.val).im / (1 + ‖-w j.val‖ ^ 2)) :=
    summable_im_div_of_entire_exp_bound (f.differentiable.comp differentiable_neg) hneg_ne
      (fun z ↦ by simpa using hbd (-z))
      (neg_injective.comp (hw_inj.comp Subtype.val_injective))
      (fun j ↦ by simp [j.property]) (fun j ↦ by simp [hw_zero j.val])
  refine summable_of_sum_le (fun i ↦ div_nonneg (abs_nonneg _) (by positivity))
    (c := (∑' j : S_pos, (w j.val).im / (1 + ‖w j.val‖ ^ 2)) +
      ∑' j : S_neg, (-w j.val).im / (1 + ‖-w j.val‖ ^ 2)) fun u ↦ ?_
  classical
  have hsplit : ∑ i ∈ u, |(w i).im| / (1 + ‖w i‖ ^ 2) =
      (∑ i ∈ u with 0 < (w i).im, |(w i).im| / (1 + ‖w i‖ ^ 2)) +
      ∑ i ∈ u with ¬ 0 < (w i).im, |(w i).im| / (1 + ‖w i‖ ^ 2) :=
    (Finset.sum_filter_add_sum_filter_not u (fun i ↦ 0 < (w i).im) _).symm
  have hpos_le : (∑ i ∈ u with 0 < (w i).im, |(w i).im| / (1 + ‖w i‖ ^ 2)) ≤
      ∑' j : S_pos, (w j.val).im / (1 + ‖w j.val‖ ^ 2) := by
    let u_pos := ({i ∈ u | 0 < (w i).im}).subtype (fun i ↦ 0 < (w i).im)
    have heq : (∑ i ∈ u with 0 < (w i).im, |(w i).im| / (1 + ‖w i‖ ^ 2)) =
        ∑ j ∈ u_pos, (w j.val).im / (1 + ‖w j.val‖ ^ 2) := by
      rw [← Finset.sum_subtype_of_mem _ fun i hi ↦ (Finset.mem_filter.mp hi).2]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [abs_of_pos j.property]
    rw [heq]
    exact hsum_pos.sum_le_tsum u_pos fun j _ ↦ div_nonneg j.property.le (by positivity)
  have hneg_le : (∑ i ∈ u with ¬ 0 < (w i).im, |(w i).im| / (1 + ‖w i‖ ^ 2)) ≤
      ∑' j : S_neg, (-w j.val).im / (1 + ‖-w j.val‖ ^ 2) := by
    have hsub : (∑ i ∈ u with ¬ 0 < (w i).im, |(w i).im| / (1 + ‖w i‖ ^ 2)) =
        ∑ i ∈ u with (w i).im < 0, |(w i).im| / (1 + ‖w i‖ ^ 2) := by
      symm
      refine Finset.sum_subset (fun i hi ↦ Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp hi).1, not_lt_of_gt (Finset.mem_filter.mp hi).2⟩) fun i hi hni ↦ ?_
      have hle : (w i).im ≤ 0 := not_lt.mp (Finset.mem_filter.mp hi).2
      have hge : 0 ≤ (w i).im := not_lt.mp fun hlt ↦
        hni (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).1, hlt⟩)
      rw [le_antisymm hle hge, abs_zero, zero_div]
    let u_neg := ({i ∈ u | (w i).im < 0}).subtype (fun i ↦ (w i).im < 0)
    have heq : (∑ i ∈ u with (w i).im < 0, |(w i).im| / (1 + ‖w i‖ ^ 2)) =
        ∑ j ∈ u_neg, (-w j.val).im / (1 + ‖-w j.val‖ ^ 2) := by
      rw [← Finset.sum_subtype_of_mem _ fun i hi ↦ (Finset.mem_filter.mp hi).2]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [abs_of_neg j.property, Complex.neg_im, norm_neg]
    rw [hsub, heq]
    exact hsum_neg.sum_le_tsum u_neg fun j _ ↦
      div_nonneg (by simp [j.property.le]) (by positivity)
  linarith

/-- If `0 ≤ σ`, `f ∈ PaleyWienerSpace σ`, `c.im ≠ 0`, and `f (w₀ + n * c) = 0` for all `n : ℕ`,
then `f = 0`. -/
theorem eq_zero_of_zeros_arithProg_im_ne_zero {σ : ℝ} (hσ : 0 ≤ σ)
    {f : PaleyWienerSpace σ} {w₀ c : ℂ} (hc : c.im ≠ 0)
    (hzero : ∀ n : ℕ, f (w₀ + (n : ℂ) * c) = 0) :
    f = 0 := by
  by_contra hf
  have hc0 : c ≠ 0 := fun h ↦ hc (by simp [h])
  let w : ℕ → ℂ := fun n ↦ w₀ + (n : ℂ) * c
  have hw_inj : Function.Injective w := fun m n hmn ↦ by
    dsimp only [w] at hmn
    have hmul := add_left_cancel hmn
    exact Nat.cast_injective (mul_right_cancel₀ hc0 hmul)
  have hsum := summable_abs_im_div_one_add_norm_sq_of_zeros hσ hf hw_inj hzero
  have hcim_pos : 0 < |c.im| := abs_pos.mpr hc
  let N₀ : ℕ := Nat.ceil (2 * |w₀.im| / |c.im|) + 1
  have hsum_shift : Summable (fun k : ℕ ↦ |(w (k + N₀)).im| / (1 + ‖w (k + N₀)‖ ^ 2)) :=
    (summable_nat_add_iff N₀).mpr hsum
  let K : ℝ := 1 + (‖w₀‖ + ‖c‖) ^ 2
  have hK_pos : 0 < K := by positivity
  let δ : ℝ := (|c.im| / 2) / K
  have hδ_pos : 0 < δ := div_pos (half_pos hcim_pos) hK_pos
  have hdom : ∀ k : ℕ, δ * ((k + N₀ : ℕ) : ℝ)⁻¹ ≤
      |(w (k + N₀)).im| / (1 + ‖w (k + N₀)‖ ^ 2) := fun k ↦ by
    set n : ℕ := k + N₀
    have hn1 : 1 ≤ n := by omega
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hn_ge : 2 * |w₀.im| / |c.im| ≤ (n : ℝ) := by
      have hceil : 2 * |w₀.im| / |c.im| ≤ (Nat.ceil (2 * |w₀.im| / |c.im|) : ℝ) :=
        Nat.le_ceil _
      have hle_n : (Nat.ceil (2 * |w₀.im| / |c.im|) : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (show Nat.ceil (2 * |w₀.im| / |c.im|) ≤ k + N₀ by omega)
      exact hceil.trans hle_n
    have hmul_im : 2 * |w₀.im| ≤ (n : ℝ) * |c.im| := (div_le_iff₀ hcim_pos).mp hn_ge
    have him_eq : (w n).im = w₀.im + (n : ℝ) * c.im := by
      simp [w, Complex.add_im, Complex.mul_im]
    have habs_im : (|c.im| / 2) * (n : ℝ) ≤ |(w n).im| := by
      have htri : |(n : ℝ) * c.im| - |w₀.im| ≤ |w₀.im + (n : ℝ) * c.im| := by
        have h := abs_sub_abs_le_abs_sub ((n : ℝ) * c.im) (-w₀.im)
        simpa [sub_neg_eq_add, add_comm] using h
      rw [abs_mul, abs_of_pos hn_pos] at htri
      rw [him_eq]
      linarith
    have hnorm_le : ‖w n‖ ≤ (‖w₀‖ + ‖c‖) * (n : ℝ) := by
      have hn1R : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      calc ‖w n‖ ≤ ‖w₀‖ + ‖(n : ℂ) * c‖ := norm_add_le _ _
        _ = ‖w₀‖ + (n : ℝ) * ‖c‖ := by rw [norm_mul, Complex.norm_natCast]
        _ ≤ ‖w₀‖ * (n : ℝ) + (n : ℝ) * ‖c‖ := by nlinarith [norm_nonneg w₀]
        _ = (‖w₀‖ + ‖c‖) * (n : ℝ) := by ring
    have hden_le : 1 + ‖w n‖ ^ 2 ≤ K * (n : ℝ) ^ 2 := by
      have hn_sq : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by
        have hn1R : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
        nlinarith
      have hsq : ‖w n‖ ^ 2 ≤ ((‖w₀‖ + ‖c‖) * (n : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
      dsimp only [K]
      nlinarith
    have hden_pos : 0 < 1 + ‖w n‖ ^ 2 := by positivity
    calc δ * (n : ℝ)⁻¹
        = ((|c.im| / 2) * (n : ℝ)) / (K * (n : ℝ) ^ 2) := by
          dsimp only [δ]; field_simp [hn_pos.ne', hK_pos.ne']
      _ ≤ |(w n).im| / (K * (n : ℝ) ^ 2) :=
          div_le_div_of_nonneg_right habs_im (by positivity)
      _ ≤ |(w n).im| / (1 + ‖w n‖ ^ 2) :=
          div_le_div_of_nonneg_left (by positivity) hden_pos hden_le
  have hsum_inv_shift : Summable (fun k : ℕ ↦ ((k + N₀ : ℕ) : ℝ)⁻¹) := by
    have h1 := Summable.of_nonneg_of_le (fun k ↦ by positivity) hdom hsum_shift
    exact (h1.mul_left δ⁻¹).congr fun k ↦ inv_mul_cancel_left₀ hδ_pos.ne' _
  exact Real.not_summable_natCast_inv ((summable_nat_add_iff N₀).mp hsum_inv_shift)

/-! ### 4. Separating and Sharpness Witnesses -/

/-- On `PaleyWienerSpace Real.pi`, `reproducingKernel Real.pi_pos.le 0` vanishes at every positive
integer `((n + 1 : ℕ) : ℂ)`. -/
theorem reproducingKernel_pi_zero_apply_nat_succ (n : ℕ) :
    reproducingKernel Real.pi_pos.le 0 ((n + 1 : ℕ) : ℂ) = 0 := by
  have hne : ((n + 1 : ℕ) : ℂ) ≠ star (0 : ℂ) := by
    rw [star_zero]
    exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  rw [reproducingKernel_apply_of_ne Real.pi_pos.le hne, star_zero, sub_zero]
  have hsin : Complex.sin ((Real.pi : ℂ) * ((n + 1 : ℕ) : ℂ)) = 0 := by
    rw [mul_comm, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← Complex.ofReal_sin,
      show ((n + 1 : ℕ) : ℝ) = ((n + 1 : ℤ) : ℝ) by push_cast; ring,
      Real.sin_int_mul_pi, Complex.ofReal_zero]
  rw [hsin, zero_div]

/-- Sharpness witness for `c.im ≠ 0` in `eq_zero_of_zeros_arithProg_im_ne_zero`: on
`PaleyWienerSpace Real.pi`, `reproducingKernel Real.pi_pos.le 0` is nonzero yet vanishes along the
real arithmetic progression `1 + n * 1` (`c = 1`, `c.im = 0`). -/
theorem exists_ne_zero_zeros_real_arithProg :
    ∃ f : PaleyWienerSpace Real.pi, f ≠ 0 ∧ ∀ n : ℕ, f (1 + (n : ℂ) * 1) = 0 := by
  refine ⟨reproducingKernel Real.pi_pos.le 0, reproducingKernel_ne_zero Real.pi_pos 0, fun n ↦ ?_⟩
  have heq : (1 : ℂ) + (n : ℂ) * 1 = ((n + 1 : ℕ) : ℂ) := by push_cast; ring
  rw [heq]
  exact reproducingKernel_pi_zero_apply_nat_succ n

end PaleyWienerSpace
end MeasureTheory

namespace Complex

/-- Sharpness witness for the `L²(ℝ)` membership hypothesis: the entire function
`z ↦ sin (I * z)` has exponential type at most `1`, is nonzero, and vanishes along the imaginary
arithmetic progression `n * (π * I)` (`(π * I).im = π ≠ 0`). -/
theorem differentiable_hasExponentialTypeLE_sin_I_mul_zeros_im_arithProg :
    Differentiable ℂ (fun z : ℂ ↦ Complex.sin (Complex.I * z)) ∧
      HasExponentialTypeLE 1 (fun z : ℂ ↦ Complex.sin (Complex.I * z)) ∧
      (fun z : ℂ ↦ Complex.sin (Complex.I * z)) ≠ 0 ∧
      ∀ n : ℕ, Complex.sin (Complex.I * ((n : ℂ) * ((Real.pi : ℂ) * Complex.I))) = 0 := by
  refine ⟨by fun_prop, ?_, ?_, ?_⟩
  · refine HasExponentialTypeLE.of_norm_le_exp (A := 1) fun z ↦ ?_
    rw [one_mul, one_mul, Complex.sin]
    have h1 : ‖Complex.exp (-(Complex.I * z) * Complex.I)‖ ≤ Real.exp ‖z‖ := by
      rw [Complex.norm_exp]
      exact Real.exp_le_exp.mpr ((re_le_norm _).trans_eq (by simp))
    have h2 : ‖Complex.exp ((Complex.I * z) * Complex.I)‖ ≤ Real.exp ‖z‖ := by
      rw [Complex.norm_exp]
      exact Real.exp_le_exp.mpr ((re_le_norm _).trans_eq (by simp))
    rw [norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one]
    calc ‖Complex.exp (-(Complex.I * z) * Complex.I) -
            Complex.exp ((Complex.I * z) * Complex.I)‖ / 2
        ≤ (Real.exp ‖z‖ + Real.exp ‖z‖) / 2 :=
          div_le_div_of_nonneg_right ((norm_sub_le _ _).trans (add_le_add h1 h2)) (by norm_num)
      _ = Real.exp ‖z‖ := by ring
  · intro h0
    have heval := congr_fun h0 (-Complex.I * ((Real.pi / 2 : ℝ) : ℂ))
    have harg : Complex.I * (-Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = ((Real.pi / 2 : ℝ) : ℂ) := by
      rw [← mul_assoc]; simp
    rw [harg, ← Complex.ofReal_sin, Real.sin_pi_div_two, Complex.ofReal_one] at heval
    exact one_ne_zero heval
  · intro n
    have harg : Complex.I * ((n : ℂ) * ((Real.pi : ℂ) * Complex.I)) =
        -((n : ℂ) * (Real.pi : ℂ)) := by
      calc Complex.I * ((n : ℂ) * ((Real.pi : ℂ) * Complex.I))
          = (Complex.I * Complex.I) * ((n : ℂ) * (Real.pi : ℂ)) := by ring
        _ = -((n : ℂ) * (Real.pi : ℂ)) := by rw [Complex.I_mul_I, neg_one_mul]
    rw [harg, Complex.sin_neg, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
      ← Complex.ofReal_sin, show (n : ℝ) = ((n : ℤ) : ℝ) by norm_cast,
      Real.sin_int_mul_pi, Complex.ofReal_zero, neg_zero]

/-- Consequently, `x ↦ sin (I * x)` does not belong to `L²(ℝ)`. -/
theorem not_memLp_two_sin_I_mul :
    ¬ MemLp (fun x : ℝ ↦ Complex.sin (Complex.I * (x : ℂ))) 2 volume := by
  intro hl2
  obtain ⟨hf_diff, hf_type, hf_ne, hf_zeros⟩ :=
    differentiable_hasExponentialTypeLE_sin_I_mul_zeros_im_arithProg
  let F : MeasureTheory.PaleyWienerSpace 1 := ⟨_, hf_diff, hf_type, hl2⟩
  have hF0 : F = 0 :=
    MeasureTheory.PaleyWienerSpace.eq_zero_of_zeros_arithProg_im_ne_zero zero_le_one
      (w₀ := 0) (c := (Real.pi : ℂ) * Complex.I)
      (by simp [Real.pi_ne_zero])
      (fun n ↦ by simpa [F] using hf_zeros n)
  exact hf_ne (funext fun z ↦ by
    simpa [F] using congrArg (fun g : MeasureTheory.PaleyWienerSpace 1 ↦ g z) hF0)

end Complex
