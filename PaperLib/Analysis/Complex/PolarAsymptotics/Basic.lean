module

public import TauCeti.Analysis.Contour.Residue.PrincipalPart
public import TauCeti.RingTheory.PowerSeries.OpenDisc.Eval
public import TauCeti.RingTheory.PowerSeries.Radius

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.TaylorSeries
import TauCeti.Analysis.Contour.Residue.Quotient

/-!
# Power-Series Polar Asymptotics: Core Cauchy, Single-Pole, and Two-Pole Theory

Reusable complex-analytic and power-series polar asymptotics over `ℂ`: Cauchy circle bounds,
reciprocal power-series bridges, exact order-`m` single-pole asymptotics (radius, principal-part
dominance, coefficient ratio, and simple-zero reciprocal powers), and two-pole oscillatory
asymptotics and subsequence convergence on the circle of convergence.

## Main declarations

* **Cauchy & reciprocal**: `Complex.norm_inv_factorial_mul_iteratedDeriv_le`,
  `Complex.tendsto_inv_factorial_mul_iteratedDeriv_mul_pow_zero`,
  `Complex.tendsto_norm_inv_factorial_mul_iteratedDeriv_mul_pow_zero`,
  `PowerSeries.hasSum_taylorMk`, `PowerSeries.le_radius_taylorMk`,
  `PowerSeries.coeff_taylorMk_eq_of_hasFPowerSeriesOnBall`,
  `PowerSeries.onOpenDisc_of_le_radius`, `PowerSeries.hasFPowerSeriesOnBall_evalAt_of_onOpenDisc`,
  `PowerSeries.inv_pow_taylor_bridge`.
* **Single pole**: `Complex.hasFPowerSeriesOnBall_sub_zpow_neg`, `Complex.hasSum_sub_zpow_neg`,
  `Complex.inv_factorial_mul_iteratedDeriv_eval_principalPart`,
  `Complex.natDegree_principalPart_eq_of_meromorphicOrderAt`,
  `Complex.analyticOnNhd_sub_principalPart`, `Complex.singlePole_asymptotics`,
  `Complex.tendsto_taylorCoeff_simplePole`, `Complex.meromorphicOrderAt_inv_pow_eq_neg`,
  `Complex.coeff_principalPart_inv_pow_eq_residue_pow`,
  `Complex.tendsto_taylorCoeff_inv_pow_simpleZero`.
* **Two simple poles**: `Complex.residue_ne_zero_of_meromorphicOrderAt_eq_neg_one`,
  `Complex.analyticOnNhd_sub_two_simplePoles`, `Complex.twoPoles_radius_hasSum_asymptotics`,
  `Complex.exists_strictMono_tendsto_taylorCoeff_div_twoPoles`.

## References

* Bernhard Heim, Markus Neuhauser, *Asymptotic expansion of Fourier coefficients of reciprocals
  of Eisenstein series*, arXiv:2101.07309 (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter Metric Polynomial Set Topology
open scoped ComplexConjugate ENNReal NNReal PowerSeries

/-! ### 1. Cauchy Circle Bounds and Reciprocal Power-Series Bridges -/

namespace Complex

/-- **Cauchy's circle coefficient bound**: `‖(n! : ℂ)⁻¹ * iteratedDeriv n h c‖ ≤ M * r⁻¹ ^ n`. -/
theorem norm_inv_factorial_mul_iteratedDeriv_le {h : ℂ → ℂ} {c : ℂ} {r R M : ℝ} (n : ℕ)
    (hr : 0 < r) (hrR : r < R) (hh : AnalyticOnNhd ℂ h (Metric.ball c R))
    (hM : ∀ z ∈ Metric.sphere c r, ‖h z‖ ≤ M) :
    ‖(n.factorial : ℂ)⁻¹ * iteratedDeriv n h c‖ ≤ M * r⁻¹ ^ n := by
  have hd := ((hh.mono (Metric.closedBall_subset_ball hrR)).differentiableOn.mono
    Metric.closure_ball_subset_closedBall).diffContOnCl
  have hfact : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr n.factorial_pos
  rw [norm_mul, norm_inv, Complex.norm_natCast, inv_pow, ← div_eq_mul_inv]
  exact (mul_le_mul_of_nonneg_left (Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le
    n hr hd hM) (by positivity)).trans_eq (by field_simp)

/-- Interior weighted Taylor terms `(n! : ℂ)⁻¹ * iteratedDeriv n h 0 * q ^ n → 0`. -/
theorem tendsto_inv_factorial_mul_iteratedDeriv_mul_pow_zero {h : ℂ → ℂ} {R : ℝ} {q : ℂ}
    (hh : AnalyticOnNhd ℂ h (Metric.ball 0 R)) (hq : ‖q‖ < R) :
    Tendsto (fun n : ℕ ↦ (n.factorial : ℂ)⁻¹ * iteratedDeriv n h 0 * q ^ n) atTop (𝓝 0) :=
  (Complex.hasSum_taylorSeries_on_ball hh.differentiableOn (by simpa [Metric.mem_ball,
    dist_zero_right] using hq)).summable.tendsto_atTop_zero.congr fun _ ↦ by
      simp only [sub_zero, smul_eq_mul]; ring

/-- Interior weighted Taylor norm terms `‖(n! : ℂ)⁻¹ * iteratedDeriv n h 0‖ * r ^ n → 0`. -/
theorem tendsto_norm_inv_factorial_mul_iteratedDeriv_mul_pow_zero {h : ℂ → ℂ} {R r : ℝ}
    (hh : AnalyticOnNhd ℂ h (Metric.ball 0 R)) (hr0 : 0 ≤ r) (hrR : r < R) :
    Tendsto (fun n : ℕ ↦ ‖(n.factorial : ℂ)⁻¹ * iteratedDeriv n h 0‖ * r ^ n) atTop (𝓝 0) := by
  have hq : ‖(r : ℂ)‖ < R := by rw [Complex.norm_real, Real.norm_of_nonneg hr0]; exact hrR
  simpa only [norm_zero, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0] using
    (tendsto_inv_factorial_mul_iteratedDeriv_mul_pow_zero hh hq).norm

end Complex

namespace PowerSeries

/-- Maclaurin series of an analytic function on `Metric.ball 0 R` sums to `h z`. -/
theorem hasSum_taylorMk {h : ℂ → ℂ} {R : ℝ} (hh : AnalyticOnNhd ℂ h (Metric.ball 0 R))
    {z : ℂ} (hz : z ∈ Metric.ball 0 R) :
    HasSum (fun n : ℕ ↦
      (mk fun k ↦ (k.factorial : ℂ)⁻¹ * iteratedDeriv k h 0).coeff n * z ^ n) (h z) :=
  (Complex.hasSum_taylorSeries_on_ball hh.differentiableOn hz).congr_fun fun _ ↦ by
    simp only [coeff_mk, sub_zero, smul_eq_mul]; ring

/-- Maclaurin series of an analytic function on `Metric.ball 0 R` (`0 < R`) has radius `≥ R`. -/
theorem le_radius_taylorMk {h : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hh : AnalyticOnNhd ℂ h (Metric.ball 0 R)) :
    ENNReal.ofReal R ≤ (mk fun n ↦ (n.factorial : ℂ)⁻¹ * iteratedDeriv n h 0).radius := by
  let H := mk fun n ↦ (n.factorial : ℂ)⁻¹ * iteratedDeriv n h 0
  refine ENNReal.le_of_forall_nnreal_lt fun s hs ↦ ?_
  have hs_mem : ((s : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) R := by
    simpa [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg s.val_nonneg] using
      (ENNReal.ofReal_lt_ofReal_iff hR).mp (by simpa using hs)
  simpa using le_radius_of_isRestricted (by rw [isRestricted_iff']; simpa [H, norm_pow] using
    (hasSum_taylorMk hh hs_mem).summable.tendsto_atTop_zero.norm : H.IsRestricted (s : ℝ))

/-- Taylor coefficients match `FormalMultilinearSeries.ofScalars ℂ c`. -/
theorem coeff_taylorMk_eq_of_hasFPowerSeriesOnBall {h : ℂ → ℂ} {c : ℕ → ℂ} {r : ℝ≥0∞}
    (hh : HasFPowerSeriesOnBall h (FormalMultilinearSeries.ofScalars ℂ c) 0 r) (n : ℕ) :
    (n.factorial : ℂ)⁻¹ * iteratedDeriv n h 0 = c n := by
  simpa only [div_eq_inv_mul] using congrFun (FormalMultilinearSeries.ofScalars_series_injective ℂ ℂ
    (hh.analyticAt.hasFPowerSeriesAt.eq_formalMultilinearSeries hh.hasFPowerSeriesAt)) n

/-- A formal power series with radius `≥ ENNReal.ofReal R` converges on the open disc of radius
`R`. -/
theorem onOpenDisc_of_le_radius {f : ℂ⟦X⟧} {R : ℝ} (hle : ENNReal.ofReal R ≤ f.radius) :
    OnOpenDisc R f := by
  rw [onOpenDisc_iff]; intro r hr hrR; refine isRestricted_of_lt_radius (lt_of_lt_of_le ?_ hle)
  rw [eNorm_eq_nnNorm, ← ENNReal.ofReal_coe_nnreal, coe_nnNorm, Real.norm_of_nonneg hr.le]
  exact (ENNReal.ofReal_lt_ofReal_iff (hr.trans hrR)).mpr hrR

/-- Evaluation of a formal power series on an open disc of radius `R > 0` admits its scalar formal
multilinear power series on `Metric.eball 0 (ENNReal.ofReal R)`. -/
theorem hasFPowerSeriesOnBall_evalAt_of_onOpenDisc {f : ℂ⟦X⟧} {R : ℝ} (hR : 0 < R)
    (hf : OnOpenDisc R f) :
    HasFPowerSeriesOnBall f.evalAt (FormalMultilinearSeries.ofScalars ℂ fun n ↦ coeff n f)
      0 (ENNReal.ofReal R) where
  r_le := by
    rw [← radius_eq_radius_ofScalars ℂ f]; exact ENNReal.le_of_forall_nnreal_lt fun s hs ↦ by
      simpa using le_radius_of_isRestricted (hf.isRestricted (r := (s : ℝ)) (by
        simpa [abs_of_nonneg s.val_nonneg] using
          (ENNReal.ofReal_lt_ofReal_iff hR).mp (by simpa using hs)))
  r_pos := ENNReal.ofReal_pos.mpr hR
  hasSum {z} hz := by
    rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm, ← ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_lt_ofReal_iff hR] at hz
    convert hf.hasSum_evalAt (by simpa using hz) using 2 with n; · simp [mul_comm]
    · simp

private lemma taylorMk_inv_eq {g : ℂ → ℂ} {R r₀ : ℝ} (hR : 0 < R)
    (hg : AnalyticOnNhd ℂ g (Metric.ball 0 R)) (hg0 : g 0 ≠ 0) (hr₀ : 0 < r₀) (hr₀R : r₀ ≤ R)
    (hg_ne : ∀ z ∈ Metric.ball 0 r₀, g z ≠ 0) :
    (mk fun n ↦ (n.factorial : ℂ)⁻¹ * iteratedDeriv n (fun q ↦ (g q)⁻¹) 0) =
      (mk fun n ↦ (n.factorial : ℂ)⁻¹ * iteratedDeriv n g 0)⁻¹ := by
  let G := mk fun n ↦ (n.factorial : ℂ)⁻¹ * iteratedDeriv n g 0
  let T := mk fun n ↦ (n.factorial : ℂ)⁻¹ * iteratedDeriv n (fun q ↦ (g q)⁻¹) 0
  have hinv : AnalyticOnNhd ℂ (fun q ↦ (g q)⁻¹) (Metric.ball 0 r₀) := fun z hz ↦
    (hg z (Metric.ball_subset_ball hr₀R hz)).inv (hg_ne z hz)
  have hGd := (onOpenDisc_of_le_radius (le_radius_taylorMk hR hg)).mono hr₀R
  have hTd := onOpenDisc_of_le_radius (le_radius_taylorMk hr₀ hinv)
  have hev : (T * G).evalAt =ᶠ[𝓝 (0 : ℂ)] (1 : ℂ⟦X⟧).evalAt :=
    Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : ℂ) hr₀) fun z hz ↦ by
      have hz' : ‖z‖ < r₀ := by simpa [Metric.mem_ball, dist_zero_right] using hz
      have hT := ((hasSum_taylorMk hinv hz).unique (by convert hTd.hasSum_evalAt hz' using 2)).symm
      have hG := ((hasSum_taylorMk hg (Metric.ball_subset_ball hr₀R hz)).unique
        (by convert hGd.hasSum_evalAt hz' using 2)).symm
      rw [hTd.evalAt_mul hGd hz', hT, hG, inv_mul_cancel₀ (hg_ne z hz), evalAt_one]
  refine (eq_inv_iff_mul_eq_one (by simpa [G] using hg0)).mpr ?_; ext n
  exact congrFun (FormalMultilinearSeries.ofScalars_series_injective ℂ ℂ
    (((hasFPowerSeriesOnBall_evalAt_of_onOpenDisc hr₀ (hTd.mul hGd)).hasFPowerSeriesAt.congr
      hev).eq_formalMultilinearSeries (hasFPowerSeriesOnBall_evalAt_of_onOpenDisc hr₀
        (onOpenDisc_one (R := ℂ) (R₀ := r₀))).hasFPowerSeriesAt)) n

private lemma taylorMk_pow_eq {g : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hg : AnalyticOnNhd ℂ g (Metric.ball 0 R)) (m : ℕ) :
    (mk fun n ↦ (n.factorial : ℂ)⁻¹ * iteratedDeriv n g 0) ^ m =
      mk fun n ↦ (n.factorial : ℂ)⁻¹ * iteratedDeriv n (fun q ↦ g q ^ m) 0 := by
  let G := mk fun n ↦ (n.factorial : ℂ)⁻¹ * iteratedDeriv n g 0
  let Gm := mk fun n ↦ (n.factorial : ℂ)⁻¹ * iteratedDeriv n (fun q ↦ g q ^ m) 0
  have hpow_an : AnalyticOnNhd ℂ (fun q ↦ g q ^ m) (Metric.ball 0 R) := hg.pow m
  have hGd := onOpenDisc_of_le_radius (le_radius_taylorMk hR hg)
  have hGmd := onOpenDisc_of_le_radius (le_radius_taylorMk hR hpow_an)
  have heval : ∀ (k : ℕ) {z : ℂ}, ‖z‖ < R → (G ^ k).evalAt z = (G.evalAt z) ^ k := fun k z hz ↦ by
    induction k with | zero => simp | succ k ih =>
      rw [pow_succ, (hGd.pow k).evalAt_mul hGd hz, ih, pow_succ]
  have hev : (G ^ m).evalAt =ᶠ[𝓝 (0 : ℂ)] Gm.evalAt :=
    Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : ℂ) hR) fun z hz ↦ by
      have hz' : ‖z‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hz
      have hG := ((hasSum_taylorMk hg hz).unique (by convert hGd.hasSum_evalAt hz' using 2)).symm
      have hGm := ((hasSum_taylorMk hpow_an hz).unique
        (by convert hGmd.hasSum_evalAt hz' using 2)).symm
      rw [heval m hz', hG, hGm]
  ext n; exact congrFun (FormalMultilinearSeries.ofScalars_series_injective ℂ ℂ
    (((hasFPowerSeriesOnBall_evalAt_of_onOpenDisc hR (hGd.pow m)).hasFPowerSeriesAt.congr
      hev).eq_formalMultilinearSeries
      (hasFPowerSeriesOnBall_evalAt_of_onOpenDisc hR hGmd).hasFPowerSeriesAt)) n

private lemma inv_pow_eq_pow_inv_of_constantCoeff_ne_zero {G : ℂ⟦X⟧} (hG0 : constantCoeff G ≠ 0)
    (m : ℕ) : (G⁻¹) ^ m = (G ^ m)⁻¹ :=
  (eq_inv_iff_mul_eq_one (by simpa using pow_ne_zero m hG0)).mpr <| by
    rw [← mul_pow, PowerSeries.inv_mul_cancel G (by simpa using hG0), one_pow]

/-- **Reciprocal power-series bridge**: for `g` analytic on `ball 0 R` (`g 0 ≠ 0`), `(G⁻¹)^m` has
Maclaurin coefficients `((n! : ℂ)⁻¹ * iteratedDeriv n (g ·)⁻¹ ^ m 0)`, and on every disc
`ball 0 r₀ ⊆ ball 0 R` where `g` is nonvanishing, `(G⁻¹)^m` has radius `≥ r₀` and sums to
`(g z)⁻¹ ^ m`. -/
theorem inv_pow_taylor_bridge {g : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hg : AnalyticOnNhd ℂ g (Metric.ball 0 R)) (hg0 : g 0 ≠ 0) (m : ℕ) :
    let G := mk fun n ↦ (n.factorial : ℂ)⁻¹ * iteratedDeriv n g 0
    (∀ n : ℕ, ((G⁻¹) ^ m).coeff n = (n.factorial : ℂ)⁻¹ * iteratedDeriv n (fun q ↦ (g q)⁻¹ ^ m) 0) ∧
      ∀ {r₀ : ℝ}, 0 < r₀ → r₀ ≤ R → (∀ z ∈ Metric.ball 0 r₀, g z ≠ 0) →
        ENNReal.ofReal r₀ ≤ ((G⁻¹) ^ m).radius ∧ ∀ {z : ℂ}, z ∈ Metric.ball 0 r₀ →
          HasSum (fun n : ℕ ↦ ((G⁻¹) ^ m).coeff n * z ^ n) ((g z)⁻¹ ^ m) := by
  intro G
  have hinv_coeff : ∀ {h : ℂ → ℂ}, AnalyticOnNhd ℂ h (Metric.ball 0 R) → h 0 ≠ 0 → ∀ n : ℕ,
      ((mk fun k ↦ (k.factorial : ℂ)⁻¹ * iteratedDeriv k h 0)⁻¹).coeff n =
        (n.factorial : ℂ)⁻¹ * iteratedDeriv n (fun q ↦ (h q)⁻¹) 0 := fun {h} hh hh0 n ↦ by
    obtain ⟨r₁, hr₁, hr₁_ne⟩ := Metric.nhds_basis_ball.eventually_iff.mp
      ((hh 0 (Metric.mem_ball_self hR)).continuousAt.eventually_ne hh0)
    rw [← taylorMk_inv_eq hR hh hh0 (lt_min hr₁ hR) (min_le_right _ _)
      fun z hz ↦ hr₁_ne (Metric.ball_subset_ball (min_le_left _ _) hz), coeff_mk]
  have hinv_disc : ∀ {h : ℂ → ℂ}, AnalyticOnNhd ℂ h (Metric.ball 0 R) → h 0 ≠ 0 →
      ∀ {r₀ : ℝ}, 0 < r₀ → r₀ ≤ R → (∀ z ∈ Metric.ball 0 r₀, h z ≠ 0) →
        ENNReal.ofReal r₀ ≤ ((mk fun n ↦ (n.factorial : ℂ)⁻¹ * iteratedDeriv n h 0)⁻¹).radius ∧
          ∀ {z : ℂ}, z ∈ Metric.ball 0 r₀ → HasSum (fun n : ℕ ↦
            ((mk fun k ↦ (k.factorial : ℂ)⁻¹ * iteratedDeriv k h 0)⁻¹).coeff n * z ^ n)
            (h z)⁻¹ := fun {h} hh hh0 {r₀} hr₀ hr₀R hh_ne ↦ by
    rw [← taylorMk_inv_eq hR hh hh0 hr₀ hr₀R hh_ne]
    have han : AnalyticOnNhd ℂ (fun w ↦ (h w)⁻¹) (Metric.ball 0 r₀) := fun w hw ↦
      (hh w (Metric.ball_subset_ball hr₀R hw)).inv (hh_ne w hw)
    exact ⟨le_radius_taylorMk hr₀ han, fun hz ↦ hasSum_taylorMk han hz⟩
  rw [inv_pow_eq_pow_inv_of_constantCoeff_ne_zero (by simpa [G] using hg0) m,
    taylorMk_pow_eq hR hg m]
  refine ⟨fun n ↦ ?_, fun {r₀} hr₀ hr₀R hg_ne ↦ ?_⟩
  · simpa only [inv_pow] using
      hinv_coeff (h := fun q ↦ g q ^ m) (fun z hz ↦ (hg z hz).pow m) (pow_ne_zero m hg0) n
  · simpa only [inv_pow] using hinv_disc (h := fun q ↦ g q ^ m) (fun z hz ↦ (hg z hz).pow m)
      (pow_ne_zero m hg0) hr₀ hr₀R fun z hz ↦ pow_ne_zero m (hg_ne z hz)

end PowerSeries

/-! ### 2. Single-Pole Asymptotics on a Punctured Disc -/

namespace Complex

private lemma analyticAt_update_of_eventuallyEq {raw g : ℂ → ℂ} {q₀ : ℂ}
    (hg : AnalyticAt ℂ g q₀) (hfg : raw =ᶠ[𝓝[≠] q₀] g) :
    AnalyticAt ℂ (Function.update raw q₀ (limUnder (𝓝[≠] q₀) raw)) q₀ := by
  have hlim : limUnder (𝓝[≠] q₀) raw = g q₀ :=
    ((hg.continuousAt.continuousWithinAt.tendsto).congr' hfg.symm).limUnder_eq
  obtain ⟨s, hs, hseq⟩ := (eventually_nhdsWithin_iff.mp hfg).exists_mem
  refine hg.congr (eventuallyEq_iff_exists_mem.mpr ⟨s, hs, fun w hw ↦ ?_⟩)
  rcases eq_or_ne w q₀ with rfl | hwq; · simp [hlim]
  · rw [Function.update_of_ne hwq]; exact (hseq w hw hwq).symm

/-- Explicit formal power series of `q ↦ (q - q₀) ^ (-(j : ℤ))` around `0` on `eball 0 ‖q₀‖ₑ`. -/
theorem hasFPowerSeriesOnBall_sub_zpow_neg {q₀ : ℂ} (hq₀ : q₀ ≠ 0) {j : ℕ} (hj : 1 ≤ j) :
    HasFPowerSeriesOnBall (fun q : ℂ ↦ (q - q₀) ^ (-(j : ℤ)))
      (FormalMultilinearSeries.ofScalars ℂ fun n : ℕ ↦
        (-q₀) ^ (-(j : ℤ)) * ((n + j - 1).choose (j - 1) : ℂ) * q₀ ^ (-(n : ℤ))) 0 ‖q₀‖ₑ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  have hneg1 : ((-1 : ℂ) ^ (k + 1))⁻¹ = (-1 : ℂ) ^ (k + 1) :=
    inv_eq_of_mul_eq_one_right (by rw [← mul_pow]; norm_num)
  have hbase : HasFPowerSeriesOnBall (fun q : ℂ ↦ (q - q₀) ^ (-((k + 1 : ℕ) : ℤ)))
      ((-1 : ℂ) ^ (k + 1) • FormalMultilinearSeries.ofScalars ℂ fun n : ℕ ↦
        (q₀ ^ (n + k + 1))⁻¹ * ((k + n).choose k : ℂ)) 0 ‖q₀‖ₑ :=
    ((Complex.one_div_sub_pow_hasFPowerSeriesOnBall_zero k hq₀).const_smul
      (c := (-1 : ℂ) ^ (k + 1))).congr fun q _ ↦ by
        dsimp only [Pi.smul_apply, smul_eq_mul]; rw [show q - q₀ = (-1 : ℂ) * (q₀ - q) by ring,
          mul_zpow, zpow_neg, zpow_natCast, zpow_neg, zpow_natCast, hneg1, one_div]
  convert hbase using 1
  rw [← FormalMultilinearSeries.ofScalars_smul, FormalMultilinearSeries.ofScalars_series_eq_iff]
  ext n; rw [Pi.smul_apply, smul_eq_mul, show (-q₀) ^ (-((k + 1 : ℕ) : ℤ)) =
      (-1 : ℂ) ^ (k + 1) * (q₀ ^ (k + 1))⁻¹ by
      rw [show -q₀ = (-1 : ℂ) * q₀ by ring, mul_zpow, zpow_neg, zpow_natCast, zpow_neg,
        zpow_natCast, hneg1], show n + k.succ - 1 = k + n by omega, show k.succ - 1 = k by omega,
    zpow_neg, zpow_natCast, show n + k + 1 = (n + k) + 1 by omega, pow_add q₀ (n + k) 1,
    pow_add q₀ n k]; field_simp [hq₀]; ring

/-- Explicit Taylor series of `q ↦ (q - q₀) ^ (-(j : ℤ))` on `Metric.ball 0 ‖q₀‖`. -/
theorem hasSum_sub_zpow_neg {q₀ : ℂ} (hq₀ : q₀ ≠ 0) {j : ℕ} (hj : 1 ≤ j)
    {q : ℂ} (hq : q ∈ Metric.ball (0 : ℂ) ‖q₀‖) :
    HasSum (fun n : ℕ ↦ (-q₀) ^ (-(j : ℤ)) * ((n + j - 1).choose (j - 1) : ℂ) *
      q₀ ^ (-(n : ℤ)) * q ^ n) ((q - q₀) ^ (-(j : ℤ))) := by
  have hq_eb : q ∈ Metric.eball (0 : ℂ) ‖q₀‖ₑ := by
    rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, ← ofReal_norm]
    exact (ENNReal.ofReal_lt_ofReal_iff (norm_pos_iff.mpr hq₀)).mpr
      (by simpa [Metric.mem_ball, dist_zero_right] using hq)
  simpa [FormalMultilinearSeries.ofScalars_apply_eq, sub_zero, mul_comm (q ^ _)] using
    (hasFPowerSeriesOnBall_sub_zpow_neg hq₀ hj).hasSum_sub hq_eb

private lemma inv_factorial_mul_iteratedDeriv_sub_zpow_neg {q₀ : ℂ} (hq₀ : q₀ ≠ 0)
    {j : ℕ} (hj : 1 ≤ j) (n : ℕ) :
    (n.factorial : ℂ)⁻¹ * iteratedDeriv n (fun q : ℂ ↦ (q - q₀) ^ (-(j : ℤ))) 0 =
      (-q₀) ^ (-(j : ℤ)) * ((n + j - 1).choose (j - 1) : ℂ) * q₀ ^ (-(n : ℤ)) :=
  PowerSeries.coeff_taylorMk_eq_of_hasFPowerSeriesOnBall
    (hasFPowerSeriesOnBall_sub_zpow_neg hq₀ hj) n

/-- Explicit `n`-th Taylor coefficient of `q ↦ P.eval (q - q₀)⁻¹` at `0` for `P.coeff 0 = 0`. -/
theorem inv_factorial_mul_iteratedDeriv_eval_principalPart {P : ℂ[X]} (hP : P.coeff 0 = 0)
    {q₀ : ℂ} (hq₀ : q₀ ≠ 0) (n : ℕ) :
    (n.factorial : ℂ)⁻¹ * iteratedDeriv n (fun q : ℂ ↦ P.eval (q - q₀)⁻¹) 0 =
      ∑ j ∈ Finset.Icc 1 P.natDegree, P.coeff j *
        ((-q₀) ^ (-(j : ℤ)) * ((n + j - 1).choose (j - 1) : ℂ) * q₀ ^ (-(n : ℤ))) := by
  have hev : (fun q : ℂ ↦ P.eval (q - q₀)⁻¹) =ᶠ[𝓝 (0 : ℂ)]
      (fun q : ℂ ↦ ∑ j ∈ Finset.Icc 1 P.natDegree, P.coeff j * (q - q₀) ^ (-(j : ℤ))) :=
    Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : ℂ) (norm_pos_iff.mpr hq₀)) fun q _ ↦ by
      dsimp only; rw [Polynomial.eval_eq_sum_range]
      have hsplit : Finset.range (P.natDegree + 1) = insert 0 (Finset.Icc 1 P.natDegree) := by
        ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hsplit, Finset.sum_insert (by simp), hP, zero_mul, zero_add]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [zpow_neg, zpow_natCast, inv_pow]
  rw [hev.iteratedDeriv_eq, iteratedDeriv_fun_sum fun j _ ↦
    (analyticAt_const.mul ((analyticAt_id.sub analyticAt_const).zpow (by simp [hq₀]))).contDiffAt,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [iteratedDeriv_const_mul_field, ← mul_assoc, mul_comm ((n.factorial : ℂ)⁻¹) (P.coeff j),
    mul_assoc, inv_factorial_mul_iteratedDeriv_sub_zpow_neg hq₀ (Finset.mem_Icc.mp hj).1 n]

/-- If `f` has a pole of exact order `m ≥ 1` at `q₀`, `P.natDegree = m` and `P.coeff m ≠ 0`. -/
theorem natDegree_principalPart_eq_of_meromorphicOrderAt {f : ℂ → ℂ} {q₀ : ℂ} {m : ℕ}
    (hm_mero : MeromorphicAt f q₀) (hm_ord : meromorphicOrderAt f q₀ = -(m : ℤ)) (hm : 1 ≤ m) :
    let φ : TauCeti.meromorphicGerms ℂ q₀ := TauCeti.meromorphicGerms.mk f hm_mero
    (TauCeti.meromorphicGerms.principalPart φ).natDegree = m ∧
      (TauCeti.meromorphicGerms.principalPart φ).coeff m ≠ 0 := by
  let φ := TauCeti.meromorphicGerms.mk f hm_mero; let P := TauCeti.meromorphicGerms.principalPart φ
  obtain ⟨g, hg_an, hfg⟩ :=
    TauCeti.meromorphicGerms.exists_analyticAt_coe_sub_evalInvSub_principalPart φ
  rw [AddSubgroupClass.coe_sub, TauCeti.meromorphicGerms.coe_mk, Polynomial.coe_evalInvSub,
    ← Filter.Germ.coe_sub, Filter.Germ.coe_eq] at hfg
  have hf_eq : f =ᶠ[𝓝[≠] q₀] (fun z ↦ P.eval (z - q₀)⁻¹) + g :=
    hfg.mono fun z hz ↦ (sub_eq_iff_eq_add.mp hz).trans (add_comm _ _)
  have hP_ne : P ≠ 0 := fun hP0 ↦ by
    have hnn : (0 : WithTop ℤ) ≤ meromorphicOrderAt f q₀ := by
      rw [meromorphicOrderAt_congr (hf_eq.mono fun z hz ↦ by simpa [hP0] using hz)]
      exact hg_an.meromorphicOrderAt_nonneg
    rw [hm_ord] at hnn; have h0 : (0 : ℤ) ≤ -(m : ℤ) := WithTop.coe_le_coe.mp hnn; omega
  have hlt : meromorphicOrderAt (fun z ↦ P.eval (z - q₀)⁻¹) q₀ < meromorphicOrderAt g q₀ := by
    rw [TauCeti.meromorphicOrderAt_eval_inv_sub hP_ne q₀]
    have hdeg_pos : 0 < P.natDegree := Nat.pos_of_ne_zero fun h0 ↦ hP_ne <| by
      rw [Polynomial.eq_C_of_natDegree_eq_zero h0,
        TauCeti.meromorphicGerms.coeff_zero_principalPart φ, Polynomial.C_0]
    exact lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (neg_lt_zero.mpr (Int.natCast_pos.mpr hdeg_pos)))
      hg_an.meromorphicOrderAt_nonneg
  have hord_P : (-(m : ℤ) : WithTop ℤ) = (-(P.natDegree : ℤ) : WithTop ℤ) := by
    rw [← hm_ord, meromorphicOrderAt_congr hf_eq, meromorphicOrderAt_add_eq_left_of_lt
      hg_an.meromorphicAt hlt, TauCeti.meromorphicOrderAt_eval_inv_sub hP_ne q₀]; norm_cast
  have h1 : (-(m : ℤ)) = -(P.natDegree : ℤ) := WithTop.coe_inj.mp hord_P
  have hdeg : P.natDegree = m := by omega
  exact ⟨hdeg, hdeg ▸ Polynomial.leadingCoeff_ne_zero.mpr hP_ne⟩

/-- Subtracting the principal part of `f` at `q₀` gives an analytic remainder `rem` on
`Metric.ball 0 R` whose Taylor coeffs satisfy `b n * q₀ ^ n → 0` and `‖b n‖ * r₁ ^ n → 0`. -/
theorem analyticOnNhd_sub_principalPart {f : ℂ → ℂ} {q₀ : ℂ} {R : ℝ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 R \ {q₀})) (hm_mero : MeromorphicAt f q₀) :
    let φ : TauCeti.meromorphicGerms ℂ q₀ := TauCeti.meromorphicGerms.mk f hm_mero
    let P : ℂ[X] := TauCeti.meromorphicGerms.principalPart φ
    let rem : ℂ → ℂ := Function.update (fun z ↦ f z - P.eval (z - q₀)⁻¹) q₀
      (limUnder (𝓝[≠] q₀) fun z ↦ f z - P.eval (z - q₀)⁻¹)
    AnalyticOnNhd ℂ rem (Metric.ball 0 R) ∧ (‖q₀‖ < R →
      Tendsto (fun n : ℕ ↦ (n.factorial : ℂ)⁻¹ * iteratedDeriv n rem 0 * q₀ ^ n) atTop (𝓝 0) ∧
      ∀ r₁ : ℝ, ‖q₀‖ < r₁ → r₁ < R →
        Tendsto (fun n : ℕ ↦ ‖(n.factorial : ℂ)⁻¹ * iteratedDeriv n rem 0‖ * r₁ ^ n)
          atTop (𝓝 0)) := by
  intro φ P rem
  have hrem : AnalyticOnNhd ℂ rem (Metric.ball 0 R) := fun z hz ↦ by
    obtain ⟨g, hg_an, hfg⟩ :=
      TauCeti.meromorphicGerms.exists_analyticAt_coe_sub_evalInvSub_principalPart φ
    rw [AddSubgroupClass.coe_sub, TauCeti.meromorphicGerms.coe_mk, Polynomial.coe_evalInvSub,
      ← Filter.Germ.coe_sub, Filter.Germ.coe_eq] at hfg
    rcases eq_or_ne z q₀ with rfl | hzq₀; · exact analyticAt_update_of_eventuallyEq hg_an hfg
    · have hopen : IsOpen (Metric.ball (0 : ℂ) R \ {q₀}) :=
        Metric.isOpen_ball.sdiff isClosed_singleton
      have hdiff_sub : DifferentiableOn ℂ (fun w ↦ f w - P.eval (w - q₀)⁻¹)
          (Metric.ball 0 R \ {q₀}) := hf.sub fun w hw ↦
        (((AnalyticOnNhd.eval_polynomial P) _ (Set.mem_univ _)).differentiableAt.comp w
          ((differentiableAt_id.sub_const q₀).inv (sub_ne_zero.mpr hw.2))).differentiableWithinAt
      refine ((hdiff_sub.analyticOnNhd hopen) z ⟨hz, hzq₀⟩).congr ?_
      filter_upwards [eventually_ne_nhds hzq₀] with w hw
      dsimp only [rem]; rw [Function.update_of_ne hw]
  exact ⟨hrem, fun hq₀R ↦ ⟨tendsto_inv_factorial_mul_iteratedDeriv_mul_pow_zero hrem hq₀R,
    fun r₁ hr₁_gt hr₁R ↦ tendsto_norm_inv_factorial_mul_iteratedDeriv_mul_pow_zero hrem
      ((norm_nonneg q₀).trans hr₁_gt.le) hr₁R⟩⟩

private lemma coeff_taylorMk_eq_add_principalPart {f : ℂ → ℂ} {q₀ : ℂ} {R : ℝ} {m : ℕ}
    (hq₀ : 0 < ‖q₀‖) (hq₀R : ‖q₀‖ < R) (hf : DifferentiableOn ℂ f (Metric.ball 0 R \ {q₀}))
    (hm_mero : MeromorphicAt f q₀) (hm_ord : meromorphicOrderAt f q₀ = -(m : ℤ))
    (hm : 1 ≤ m) (n : ℕ) :
    let φ := TauCeti.meromorphicGerms.mk f hm_mero
    let P := TauCeti.meromorphicGerms.principalPart φ
    let rem := Function.update (fun z ↦ f z - P.eval (z - q₀)⁻¹) q₀
      (limUnder (𝓝[≠] q₀) fun z ↦ f z - P.eval (z - q₀)⁻¹)
    (n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0 = (n.factorial : ℂ)⁻¹ * iteratedDeriv n rem 0 +
      ∑ j ∈ Finset.Icc 1 m, P.coeff j *
        ((-q₀) ^ (-(j : ℤ)) * ((n + j - 1).choose (j - 1) : ℂ) * q₀ ^ (-(n : ℤ))) := by
  intro φ P rem; have hq₀_ne := norm_pos_iff.mp hq₀
  have hrem_an := (analyticOnNhd_sub_principalPart hf hm_mero).1
  have hf_eq : f =ᶠ[𝓝 (0 : ℂ)] fun z ↦ rem z + P.eval (z - q₀)⁻¹ :=
    Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : ℂ) hq₀) fun z hz ↦ by
      have hzq₀ : z ≠ q₀ := fun h ↦ by
        rw [h, Metric.mem_ball, dist_zero_right] at hz; exact hz.false
      simp only [rem, Function.update_of_ne hzq₀, sub_add_cancel]
  have hcont_P : ContDiffAt ℂ n (fun z ↦ P.eval (z - q₀)⁻¹) 0 :=
    (((AnalyticOnNhd.eval_polynomial P) _ (Set.mem_univ _)).comp
      ((analyticAt_id.sub analyticAt_const).inv (by simp [hq₀_ne]))).contDiffAt
  rw [hf_eq.iteratedDeriv_eq, iteratedDeriv_fun_add (hrem_an 0 (Metric.mem_ball_self
    (hq₀.trans hq₀R))).contDiffAt hcont_P, mul_add,
    inv_factorial_mul_iteratedDeriv_eval_principalPart
      (TauCeti.meromorphicGerms.coeff_zero_principalPart φ) hq₀_ne n,
    (natDegree_principalPart_eq_of_meromorphicOrderAt hm_mero hm_ord hm).1]

private lemma choose_add_mono {n a b : ℕ} (hab : a ≤ b) : (n + a).choose a ≤ (n + b).choose b := by
  induction hab with | refl => exact le_rfl | @step b _ ih =>
    exact ih.trans (by rw [show n + (b + 1) = (n + b) + 1 by omega, Nat.choose_succ_succ]; omega)

private lemma tendsto_choose_div_choose_zero {j m : ℕ} (hj : 1 ≤ j) (hjm : j < m) :
    Tendsto (fun n : ℕ ↦ ((n + j - 1).choose (j - 1) : ℂ) / ((n + m - 1).choose (m - 1) : ℂ))
      atTop (𝓝 0) := by
  let a := j - 1; let b := m - 1; have hab : a + 1 ≤ b := by dsimp [a, b]; omega
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun n ↦ ?_) (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp
      ((tendsto_add_atTop_nat (a + 1)).congr fun _ ↦ by omega)) :
      Tendsto (fun n : ℕ ↦ ((a + 1 : ℕ) : ℝ) / ((n + a + 1 : ℕ) : ℝ)) atTop (𝓝 0)))
  rw [norm_div, Complex.norm_natCast, Complex.norm_natCast,
    show n + j - 1 = n + a by omega, show n + m - 1 = n + b by omega]
  have hle : ((n + a + 1).choose (a + 1) : ℝ) ≤ ((n + b).choose b : ℝ) := by
    exact_mod_cast choose_add_mono hab
  have hpos1 : (0 : ℝ) < ((n + a + 1).choose (a + 1) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hid : ((n + a + 1 : ℕ) : ℝ) * ((n + a).choose a : ℝ) =
      ((n + a + 1).choose (a + 1) : ℝ) * ((a + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.add_one_mul_choose_eq (n + a) a
  exact (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hpos1 hle).trans_eq (by
    rw [div_eq_div_iff hpos1.ne' (Nat.cast_pos.mpr (Nat.succ_pos _)).ne']; linarith)

private lemma tendsto_choose_div_choose_succ_one (m : ℕ) (hm : 1 ≤ m) :
    Tendsto (fun n : ℕ ↦ ((n + m - 1).choose (m - 1) : ℂ) /
        (((n + 1) + m - 1).choose (m - 1) : ℂ)) atTop (𝓝 1) := by
  let k := m - 1
  have hrat : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) / ((n + k + 1 : ℕ) : ℝ)) atTop (𝓝 1) := by
    have hdiv : Tendsto (fun n : ℕ ↦ (k : ℝ) / ((n + k + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.comp ((tendsto_add_atTop_nat (k + 1)).congr fun _ ↦ by omega))
    simpa only [sub_zero] using ((tendsto_const_nhds (x := (1 : ℝ))).sub hdiv).congr fun n ↦ by
      have hpos : ((n + k + 1 : ℕ) : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.succ_pos _)).ne'
      push_cast; field_simp; ring
  have hreal : Tendsto (fun n : ℕ ↦ ((n + k).choose k : ℝ) / ((n + k + 1).choose k : ℝ))
      atTop (𝓝 1) := hrat.congr fun n ↦ by
    have hid := Nat.add_one_mul_choose_eq (n + k) n
    rw [show (n + k).choose n = (n + k).choose k by
        rw [← Nat.choose_symm (by omega : n ≤ n + k), Nat.add_sub_cancel_left],
      show (n + k + 1).choose (n + 1) = (n + k + 1).choose k by
        rw [← Nat.choose_symm (by omega : n + 1 ≤ n + k + 1),
          show n + k + 1 - (n + 1) = k by omega]] at hid
    have hidR : ((n + k + 1 : ℕ) : ℝ) * ((n + k).choose k : ℝ) =
        ((n + k + 1).choose k : ℝ) * ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hid
    rw [eq_comm, div_eq_div_iff (Nat.cast_pos.mpr (Nat.choose_pos (by omega))).ne'
      (Nat.cast_pos.mpr (Nat.succ_pos _)).ne']; linarith
  exact ((Complex.continuous_ofReal.tendsto 1).comp hreal).congr fun n ↦ by
    simp only [Function.comp_apply, Complex.ofReal_div, Complex.ofReal_natCast]
    rw [show n + m - 1 = n + k by omega, show (n + 1) + m - 1 = n + k + 1 by omega]

private lemma radius_taylorMk_eq_of_not_isRestricted {f : ℂ → ℂ} {r₀ : ℝ}
    (hr₀ : 0 < r₀) (hf : AnalyticOnNhd ℂ f (Metric.ball 0 r₀))
    (hnot : ¬ (PowerSeries.mk fun n ↦ (n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0).IsRestricted r₀) :
    (PowerSeries.mk fun n ↦ (n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0).radius =
      ENNReal.ofReal r₀ := by
  refine le_antisymm (le_of_not_gt fun hlt ↦ hnot (PowerSeries.isRestricted_of_lt_radius ?_))
    (PowerSeries.le_radius_taylorMk hr₀ hf)
  rw [← ofReal_norm, Real.norm_of_nonneg hr₀.le]; exact hlt

/-- **Order-`m` single-pole asymptotics**: `F.radius = ‖q₀‖`, `F` sums to `f z` on `ball 0 ‖q₀‖`,
`F.coeff n * q₀ ^ n / ((n + m - 1).choose (m - 1) : ℂ) → c_m * (-q₀) ^ (-m : ℤ)`, eventually
`F.coeff n ≠ 0`, and `F.coeff n / F.coeff (n + 1) → q₀`. -/
theorem singlePole_asymptotics {f : ℂ → ℂ} {q₀ : ℂ} {R : ℝ} {m : ℕ}
    (hq₀ : 0 < ‖q₀‖) (hq₀R : ‖q₀‖ < R) (hf : DifferentiableOn ℂ f (Metric.ball 0 R \ {q₀}))
    (hm_mero : MeromorphicAt f q₀) (hm_ord : meromorphicOrderAt f q₀ = -(m : ℤ)) (hm : 1 ≤ m) :
    let F : ℂ⟦X⟧ := PowerSeries.mk fun n ↦ (n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0
    let c_m : ℂ := (TauCeti.meromorphicGerms.principalPart
      (TauCeti.meromorphicGerms.mk f hm_mero)).coeff m
    F.radius = ENNReal.ofReal ‖q₀‖ ∧
      (∀ {z : ℂ}, z ∈ Metric.ball (0 : ℂ) ‖q₀‖ → HasSum (fun n ↦ F.coeff n * z ^ n) (f z)) ∧
      Tendsto (fun n : ℕ ↦ F.coeff n * q₀ ^ n / ((n + m - 1).choose (m - 1) : ℂ))
        atTop (𝓝 (c_m * (-q₀) ^ (-(m : ℤ)))) ∧
      (∀ᶠ n : ℕ in atTop, F.coeff n ≠ 0) ∧
      Tendsto (fun n : ℕ ↦ F.coeff n / F.coeff (n + 1)) atTop (𝓝 q₀) := by
  intro F c_m; let φ := TauCeti.meromorphicGerms.mk f hm_mero
  let P := TauCeti.meromorphicGerms.principalPart φ
  let rem := Function.update (fun z ↦ f z - P.eval (z - q₀)⁻¹) q₀
    (limUnder (𝓝[≠] q₀) fun z ↦ f z - P.eval (z - q₀)⁻¹)
  have hsub : Metric.ball (0 : ℂ) ‖q₀‖ ⊆ Metric.ball 0 R \ {q₀} := fun w hw ↦ by
    have hwn : ‖w‖ < ‖q₀‖ := by simpa [Metric.mem_ball, dist_zero_right] using hw
    exact ⟨Metric.ball_subset_ball hq₀R.le hw, fun h ↦ by rw [h] at hwn; exact hwn.false⟩
  have han : AnalyticOnNhd ℂ f (Metric.ball 0 ‖q₀‖) :=
    (hf.mono hsub).analyticOnNhd Metric.isOpen_ball
  have hbd : ∀ n : ℕ, ‖((n.factorial : ℂ)⁻¹ * iteratedDeriv n rem 0 * q₀ ^ n) /
      ((n + m - 1).choose (m - 1) : ℂ)‖ ≤
      ‖(n.factorial : ℂ)⁻¹ * iteratedDeriv n rem 0 * q₀ ^ n‖ := fun n ↦ by
    rw [norm_div, Complex.norm_natCast]
    exact div_le_self (norm_nonneg _)
      (by exact_mod_cast Nat.choose_pos (by omega : m - 1 ≤ n + m - 1))
  have hrem_div : Tendsto (fun n : ℕ ↦ ((n.factorial : ℂ)⁻¹ * iteratedDeriv n rem 0 * q₀ ^ n) /
      ((n + m - 1).choose (m - 1) : ℂ)) atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero (fun _ ↦ norm_nonneg _) hbd (by simpa using
      ((analyticOnNhd_sub_principalPart hf hm_mero).2 hq₀R).1.norm))
  have hsum_lim : ∀ j ∈ Finset.Icc 1 m, Tendsto (fun n : ℕ ↦ P.coeff j * (-q₀) ^ (-(j : ℤ)) *
      (((n + j - 1).choose (j - 1) : ℂ) / ((n + m - 1).choose (m - 1) : ℂ)))
      atTop (𝓝 (if j = m then c_m * (-q₀) ^ (-(m : ℤ)) else 0)) := fun j hj ↦ by
    rcases lt_or_eq_of_le (Finset.mem_Icc.mp hj).2 with hjm | rfl
    · simp only [hjm.ne, ↓reduceIte]
      simpa using (tendsto_choose_div_choose_zero (Finset.mem_Icc.mp hj).1 hjm).const_mul _
    · simp only [↓reduceIte]
      have h1 : Tendsto (fun n : ℕ ↦ ((n + j - 1).choose (j - 1) : ℂ) /
          ((n + j - 1).choose (j - 1) : ℂ)) atTop (𝓝 1) := tendsto_const_nhds.congr fun n ↦
        (div_self (Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne')).symm
      simpa [c_m, P] using h1.const_mul (P.coeff j * (-q₀) ^ (-(j : ℤ)))
  have hfin_lim := tendsto_finsetSum (Finset.Icc 1 m) hsum_lim
  rw [Finset.sum_ite_eq' (Finset.Icc 1 m) m (fun _ ↦ c_m * (-q₀) ^ (-(m : ℤ)))] at hfin_lim
  simp only [Finset.mem_Icc, hm, le_rfl, and_self, ↓reduceIte] at hfin_lim
  have htot := hrem_div.add hfin_lim; rw [zero_add] at htot
  have hdom : Tendsto (fun n : ℕ ↦ F.coeff n * q₀ ^ n / ((n + m - 1).choose (m - 1) : ℂ))
      atTop (𝓝 (c_m * (-q₀) ^ (-(m : ℤ)))) := htot.congr fun n ↦ by
    simp only [F, PowerSeries.coeff_mk]
    rw [coeff_taylorMk_eq_add_principalPart hq₀ hq₀R hf hm_mero hm_ord hm n, add_mul, add_div,
      Finset.sum_mul, Finset.sum_div]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hqpow : q₀ ^ (-(n : ℤ)) * q₀ ^ n = 1 := by
      rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero n (norm_pos_iff.mp hq₀))]
    dsimp only [P]; rw [show (TauCeti.meromorphicGerms.principalPart φ).coeff j *
        ((-q₀) ^ (-(j : ℤ)) * ((n + j - 1).choose (j - 1) : ℂ) * q₀ ^ (-(n : ℤ))) * q₀ ^ n /
        ((n + m - 1).choose (m - 1) : ℂ) =
        (TauCeti.meromorphicGerms.principalPart φ).coeff j * (-q₀) ^ (-(j : ℤ)) *
          ((n + j - 1).choose (j - 1) : ℂ) * (q₀ ^ (-(n : ℤ)) * q₀ ^ n) /
          ((n + m - 1).choose (m - 1) : ℂ) by ring, hqpow, mul_one]; ring
  have hL_ne : c_m * (-q₀) ^ (-(m : ℤ)) ≠ 0 := mul_ne_zero
    (natDegree_principalPart_eq_of_meromorphicOrderAt hm_mero hm_ord hm).2
    (zpow_ne_zero _ (neg_ne_zero.mpr (norm_pos_iff.mp hq₀)))
  have hne : ∀ᶠ n : ℕ in atTop, F.coeff n ≠ 0 := by
    filter_upwards [hdom.eventually_ne hL_ne] with n hn h0 using hn (by simp [h0])
  refine ⟨radius_taylorMk_eq_of_not_isRestricted hq₀ han fun hrestr ↦ ?_,
    fun hz ↦ PowerSeries.hasSum_taylorMk han hz, hdom, hne, ?_⟩
  · rw [PowerSeries.isRestricted_iff'] at hrestr
    have hdiv_zero : Tendsto (fun n : ℕ ↦
        ‖F.coeff n * q₀ ^ n / ((n + m - 1).choose (m - 1) : ℂ)‖) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ by
        rw [norm_div, Complex.norm_natCast, norm_mul, norm_pow]
        exact div_le_self (mul_nonneg (norm_nonneg _) (pow_nonneg (norm_nonneg _) _))
          (by exact_mod_cast Nat.choose_pos (by omega : m - 1 ≤ n + m - 1))) hrestr
    exact (norm_ne_zero_iff.mpr hL_ne) (tendsto_nhds_unique hdom.norm hdiv_zero)
  · have hcomb : Tendsto (fun n : ℕ ↦ q₀ * ((F.coeff n * q₀ ^ n /
        ((n + m - 1).choose (m - 1) : ℂ)) / (F.coeff (n + 1) * q₀ ^ (n + 1) /
        (((n + 1) + m - 1).choose (m - 1) : ℂ))) * (((n + m - 1).choose (m - 1) : ℂ) /
        (((n + 1) + m - 1).choose (m - 1) : ℂ))) atTop (𝓝 q₀) := by
      have h1 := ((hdom.div (hdom.comp (tendsto_add_atTop_nat 1)) hL_ne).const_mul q₀).mul
        (tendsto_choose_div_choose_succ_one m hm)
      rwa [div_self hL_ne, mul_one, mul_one] at h1
    refine hcomb.congr' ?_
    filter_upwards [(tendsto_add_atTop_nat 1).eventually hne] with n _
    have hc1 : ((n + m - 1).choose (m - 1) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
    have hc2 : (((n + 1) + m - 1).choose (m - 1) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
    have hq₀_ne := norm_pos_iff.mp hq₀; have hqpow_ne := pow_ne_zero n hq₀_ne
    rw [pow_succ]; field_simp [hq₀_ne]

/-- **Simple-pole coefficient and ratio asymptotics**: `F.coeff n * q₀ ^ (n + 1) + residue f q₀ → 0`
and `F.coeff n / (-residue f q₀ * q₀ ^ (-((n : ℤ) + 1))) → 1`. -/
theorem tendsto_taylorCoeff_simplePole {f : ℂ → ℂ} {q₀ : ℂ} {R : ℝ}
    (hq₀ : 0 < ‖q₀‖) (hq₀R : ‖q₀‖ < R) (hf : DifferentiableOn ℂ f (Metric.ball 0 R \ {q₀}))
    (hm_mero : MeromorphicAt f q₀) (hm_ord : meromorphicOrderAt f q₀ = -1) :
    let F : ℂ⟦X⟧ := PowerSeries.mk fun n ↦ (n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0
    let r₀ : ℂ := TauCeti.Contour.residue f q₀
    Tendsto (fun n : ℕ ↦ F.coeff n * q₀ ^ (n + 1) + r₀) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ ↦ F.coeff n / (-r₀ * q₀ ^ (-((n : ℤ) + 1)))) atTop (𝓝 1) := by
  intro F r₀; let φ := TauCeti.meromorphicGerms.mk f hm_mero
  have hc1 := TauCeti.meromorphicGerms.coeff_principalPart_one_eq_residue
    (TauCeti.meromorphicGerms.coe_mk f hm_mero)
  have h1 := (((singlePole_asymptotics hq₀ hq₀R hf hm_mero
    (by simpa using hm_ord) le_rfl).2.2.1).mul_const q₀).add_const r₀
  have hid : (TauCeti.meromorphicGerms.principalPart φ).coeff 1 * (-q₀) ^ (-(1 : ℤ)) * q₀ + r₀ =
      0 := by dsimp [r₀]; rw [hc1, zpow_neg_one, inv_neg]; field_simp [norm_pos_iff.mp hq₀]; ring
  have hadd : Tendsto (fun n : ℕ ↦ F.coeff n * q₀ ^ (n + 1) + r₀) atTop (𝓝 0) :=
    (by convert h1 using 2; exact hid.symm : Tendsto (fun n : ℕ ↦ F.coeff n * q₀ ^ n /
      ((n + 1 - 1).choose (1 - 1) : ℂ) * q₀ + r₀) atTop (𝓝 0)).congr fun n ↦ by
      simp only [Nat.add_sub_cancel, Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, div_one,
        pow_succ]; ring
  have hr₀_ne : r₀ ≠ 0 := by
    dsimp only [r₀]; rw [← hc1]
    exact (natDegree_principalPart_eq_of_meromorphicOrderAt hm_mero hm_ord le_rfl).2
  refine ⟨hadd, (by simpa using (hadd.div_const (-r₀)).add_const 1 :
      Tendsto (fun n : ℕ ↦ (F.coeff n * q₀ ^ (n + 1) + r₀) / (-r₀) + 1) atTop (𝓝 1)).congr
    fun n ↦ ?_⟩
  have hpow_ne := pow_ne_zero (n + 1) (norm_pos_iff.mp hq₀)
  rw [zpow_neg, show ((n : ℤ) + 1) = ((n + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
  field_simp [hr₀_ne, hpow_ne]; ring

/-- For `g` analytic with a simple zero at `q₀`, `q ↦ (g q)⁻¹ ^ m` (`m : ℕ`) has order `-m`. -/
theorem meromorphicOrderAt_inv_pow_eq_neg {g : ℂ → ℂ} {q₀ : ℂ}
    (hg : AnalyticAt ℂ g q₀) (hg0 : g q₀ = 0) (hg' : deriv g q₀ ≠ 0) (m : ℕ) :
    MeromorphicAt (fun q : ℂ ↦ (g q)⁻¹ ^ m) q₀ ∧
      meromorphicOrderAt (fun q : ℂ ↦ (g q)⁻¹ ^ m) q₀ = -(m : ℤ) := by
  have hmero_inv : MeromorphicAt (fun q : ℂ ↦ (g q)⁻¹) q₀ := hg.meromorphicAt.inv
  have hord_inv : meromorphicOrderAt (fun q : ℂ ↦ (g q)⁻¹) q₀ = -1 := by
    simpa [one_div] using
      TauCeti.Contour.meromorphicOrderAt_div_eq_neg_one analyticAt_const one_ne_zero hg hg0 hg'
  refine ⟨hmero_inv.pow m, ?_⟩
  change meromorphicOrderAt ((fun q : ℂ ↦ (g q)⁻¹) ^ m) q₀ = -(m : ℤ)
  have hcoe : ∀ k : ℕ, k • (-1 : WithTop ℤ) = ((-(k : ℤ) : ℤ) : WithTop ℤ) := fun k ↦ by
    induction k with | zero => simp | succ k ih =>
      rw [succ_nsmul, ih]; change ((-(k : ℤ) : ℤ) : WithTop ℤ) + ((-1 : ℤ) : WithTop ℤ) =
        ((-(k + 1 : ℤ) : ℤ) : WithTop ℤ); rw [← WithTop.coe_add]; congr 1; ring
  rw [meromorphicOrderAt_pow hmero_inv, hord_inv]; exact hcoe m

/-- Top principal-part coefficient of `(g ·)⁻¹ ^ m` at `q₀` equals `(residue (g ·)⁻¹ q₀) ^ m`. -/
theorem coeff_principalPart_inv_pow_eq_residue_pow {g : ℂ → ℂ} {q₀ : ℂ} {m : ℕ}
    (hg : AnalyticAt ℂ g q₀) (hg0 : g q₀ = 0) (hg' : deriv g q₀ ≠ 0) (hm : 1 ≤ m) :
    let hm_mero : MeromorphicAt (fun q : ℂ ↦ (g q)⁻¹ ^ m) q₀ :=
      (meromorphicOrderAt_inv_pow_eq_neg hg hg0 hg' m).1
    (TauCeti.meromorphicGerms.principalPart
      (TauCeti.meromorphicGerms.mk (fun q : ℂ ↦ (g q)⁻¹ ^ m) hm_mero)).coeff m =
        (TauCeti.Contour.residue (fun q ↦ (g q)⁻¹) q₀) ^ m := by
  intro hm_mero; let q₁ := dslope g q₀; let h : ℂ → ℂ := fun z ↦ (q₁ z)⁻¹ ^ m
  have hq₁_ne : dslope g q₀ q₀ ≠ 0 := by rw [dslope_same]; exact hg'
  have hgerm : (TauCeti.meromorphicGerms.mk (fun q : ℂ ↦ (g q)⁻¹ ^ m) hm_mero :
      Filter.Germ (𝓝[≠] q₀) ℂ) = (fun z ↦ ((z - q₀) ^ m)⁻¹ * h z : ℂ → ℂ) := by
    rw [TauCeti.meromorphicGerms.coe_mk, Filter.Germ.coe_eq]
    refine Filter.Eventually.of_forall fun z ↦ ?_
    have hz_mul : (z - q₀) * q₁ z = g z := by
      dsimp only [q₁]; simpa [hg0] using sub_smul_dslope g q₀ z
    dsimp only; rw [← hz_mul, mul_inv, mul_pow, inv_pow]
  obtain ⟨p, hp⟩ := ((hg.dslope q₀).inv hq₁_ne).pow m
  rw [TauCeti.meromorphicGerms.principalPart_eq_sum_coeff hp hgerm, Polynomial.finsetSum_coeff,
    Finset.sum_eq_single 0]
  · simp only [Nat.sub_zero, Polynomial.coeff_C_mul_X_pow, ↓reduceIte]
    have hp0 : p.coeff 0 = h q₀ := hp.coeff_zero 1
    rw [hp0, show h q₀ = (deriv g q₀)⁻¹ ^ m by simp [h, q₁, dslope_same],
      TauCeti.Contour.residue_inv_of_zero_deriv_ne_zero hg hg0 hg']
  · intro j _ hj0; rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right_iff]; intro heq; omega
  · intro h0; exact absurd (Finset.mem_range.mpr hm) h0

/-- **Power-series asymptotics of `(G⁻¹) ^ m` at a simple zero**: radius `‖q₀‖`, dominant
asymptotic `(deriv g q₀)⁻¹ ^ m * (-q₀) ^ (-m : ℤ)`, and ratio `→ q₀`. -/
theorem tendsto_taylorCoeff_inv_pow_simpleZero {g : ℂ → ℂ} {q₀ : ℂ} {R : ℝ} {m : ℕ}
    (hq₀ : 0 < ‖q₀‖) (hq₀R : ‖q₀‖ < R) (hg : AnalyticOnNhd ℂ g (Metric.ball 0 R)) (hg0 : g 0 ≠ 0)
    (hgq₀ : g q₀ = 0) (hg' : deriv g q₀ ≠ 0) (hg_ne : ∀ z ∈ Metric.ball 0 R \ {q₀}, g z ≠ 0)
    (hm : 1 ≤ m) :
    let G : ℂ⟦X⟧ := PowerSeries.mk fun n ↦ (n.factorial : ℂ)⁻¹ * iteratedDeriv n g 0
    ((G⁻¹) ^ m).radius = ENNReal.ofReal ‖q₀‖ ∧
      Tendsto (fun n : ℕ ↦ ((G⁻¹) ^ m).coeff n * q₀ ^ n / ((n + m - 1).choose (m - 1) : ℂ))
        atTop (𝓝 ((deriv g q₀)⁻¹ ^ m * (-q₀) ^ (-(m : ℤ)))) ∧
      Tendsto (fun n : ℕ ↦ ((G⁻¹) ^ m).coeff n / ((G⁻¹) ^ m).coeff (n + 1)) atTop (𝓝 q₀) := by
  intro G; let f : ℂ → ℂ := fun q ↦ (g q)⁻¹ ^ m
  have hf_diff : DifferentiableOn ℂ f (Metric.ball 0 R \ {q₀}) := fun z hz ↦
    (((hg z hz.1).inv (hg_ne z hz)).pow m).differentiableAt.differentiableWithinAt
  have hg_an_q₀ := hg q₀ (by simpa [Metric.mem_ball, dist_zero_right] using hq₀R)
  have hmero := meromorphicOrderAt_inv_pow_eq_neg hg_an_q₀ hgq₀ hg' m
  have hG_eq : (G⁻¹) ^ m = PowerSeries.mk fun n ↦ (n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0 := by
    ext n; rw [(PowerSeries.inv_pow_taylor_bridge (hq₀.trans hq₀R) hg hg0 m).1 n,
      PowerSeries.coeff_mk]
  have hres : (TauCeti.meromorphicGerms.principalPart
      (TauCeti.meromorphicGerms.mk f hmero.1)).coeff m = (deriv g q₀)⁻¹ ^ m := by
    rw [coeff_principalPart_inv_pow_eq_residue_pow hg_an_q₀ hgq₀ hg' hm,
      TauCeti.Contour.residue_inv_of_zero_deriv_ne_zero hg_an_q₀ hgq₀ hg']
  have hsp := singlePole_asymptotics hq₀ hq₀R hf_diff hmero.1 hmero.2 hm
  rw [hG_eq]; refine ⟨hsp.1, ?_, hsp.2.2.2.2⟩
  simpa only [hres] using hsp.2.2.1

/-! ### 3. Two Simple Poles on the Circle of Convergence -/

/-- At a simple pole (`meromorphicOrderAt f q₀ = -1`), `TauCeti.Contour.residue f q₀ ≠ 0`. -/
theorem residue_ne_zero_of_meromorphicOrderAt_eq_neg_one {f : ℂ → ℂ} {q₀ : ℂ}
    (hm : meromorphicOrderAt f q₀ = -1) : TauCeti.Contour.residue f q₀ ≠ 0 := by
  have hf_mero := meromorphicAt_of_meromorphicOrderAt_ne_zero (by rw [hm]; decide)
  rw [← TauCeti.meromorphicGerms.coeff_principalPart_one_eq_residue
    (TauCeti.meromorphicGerms.coe_mk f hf_mero)]
  exact (natDegree_principalPart_eq_of_meromorphicOrderAt hf_mero (by simpa using hm) le_rfl).2

private lemma eventuallyEq_sub_two_simplePoles_at_pole {f : ℂ → ℂ} {q₁ q₂ : ℂ}
    (hq₁₂ : q₁ ≠ q₂) (hm₁ : meromorphicOrderAt f q₁ = -1) :
    let r₁ := TauCeti.Contour.residue f q₁; let r₂ := TauCeti.Contour.residue f q₂
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g q₁ ∧
      (fun q ↦ f q - (r₁ / (q - q₁) + r₂ / (q - q₂))) =ᶠ[𝓝[≠] q₁] g := by
  intro r₁ r₂; have hf₁ := meromorphicAt_of_meromorphicOrderAt_ne_zero (by rw [hm₁]; decide)
  let φ := TauCeti.meromorphicGerms.mk f hf₁; let P := TauCeti.meromorphicGerms.principalPart φ
  obtain ⟨g₀, hg₀_an, hfg₀⟩ :=
    TauCeti.meromorphicGerms.exists_analyticAt_coe_sub_evalInvSub_principalPart φ
  rw [AddSubgroupClass.coe_sub, TauCeti.meromorphicGerms.coe_mk, Polynomial.coe_evalInvSub,
    ← Filter.Germ.coe_sub, Filter.Germ.coe_eq] at hfg₀
  have hP_deg : P.natDegree = 1 :=
    (natDegree_principalPart_eq_of_meromorphicOrderAt hf₁ (by simpa using hm₁) le_rfl).1
  refine ⟨fun q ↦ g₀ q - r₂ / (q - q₂), hg₀_an.sub (analyticAt_const.div
    (analyticAt_id.sub analyticAt_const) (sub_ne_zero.mpr hq₁₂)), hfg₀.mono fun q hq ↦ ?_⟩
  have hP_eq : P.eval (q - q₁)⁻¹ = r₁ / (q - q₁) := by
    rw [Polynomial.eval_eq_sum_range, hP_deg, Finset.sum_range_succ, Finset.sum_range_one,
      TauCeti.meromorphicGerms.coeff_zero_principalPart φ,
      TauCeti.meromorphicGerms.coeff_principalPart_one_eq_residue
        (TauCeti.meromorphicGerms.coe_mk f hf₁), pow_zero, pow_one, zero_mul, zero_add,
      div_eq_mul_inv]
  have hq' : f q - P.eval (q - q₁)⁻¹ = g₀ q := hq; dsimp only; rw [← hq', hP_eq]; ring

/-- Subtracting `r₁ / (q - q₁) + r₂ / (q - q₂)` from `f` (updating at `q₁`, `q₂`) gives an
analytic remainder `rem` on `ball 0 R` whose Taylor coeffs satisfy `b n * q₁ ^ n → 0` and
`‖b n‖ * r' ^ n → 0`. -/
theorem analyticOnNhd_sub_two_simplePoles {f : ℂ → ℂ} {q₁ q₂ : ℂ} {R : ℝ}
    (hq₁₂ : q₁ ≠ q₂) (hf : DifferentiableOn ℂ f (Metric.ball 0 R \ {q₁, q₂}))
    (hm₁ : meromorphicOrderAt f q₁ = -1) (hm₂ : meromorphicOrderAt f q₂ = -1) :
    let r₁ := TauCeti.Contour.residue f q₁; let r₂ := TauCeti.Contour.residue f q₂
    let rawRem : ℂ → ℂ := fun q ↦ f q - (r₁ / (q - q₁) + r₂ / (q - q₂))
    let rem : ℂ → ℂ := Function.update (Function.update rawRem q₁ (limUnder (𝓝[≠] q₁) rawRem))
      q₂ (limUnder (𝓝[≠] q₂) rawRem)
    AnalyticOnNhd ℂ rem (Metric.ball 0 R) ∧ (‖q₁‖ < R →
      Tendsto (fun n : ℕ ↦ (n.factorial : ℂ)⁻¹ * iteratedDeriv n rem 0 * q₁ ^ n) atTop (𝓝 0) ∧
      ∀ r' : ℝ, ‖q₁‖ < r' → r' < R →
        Tendsto (fun n : ℕ ↦ ‖(n.factorial : ℂ)⁻¹ * iteratedDeriv n rem 0‖ * r' ^ n)
          atTop (𝓝 0)) := by
  intro r₁ r₂ rawRem rem
  have hrem : AnalyticOnNhd ℂ rem (Metric.ball 0 R) := fun z hz ↦ by
    obtain ⟨g₁, hg₁_an, hfg₁⟩ := eventuallyEq_sub_two_simplePoles_at_pole hq₁₂ hm₁
    obtain ⟨g₂, hg₂_an, hfg₂⟩ := eventuallyEq_sub_two_simplePoles_at_pole hq₁₂.symm hm₂
    have hfg₂' : rawRem =ᶠ[𝓝[≠] q₂] g₂ :=
      hfg₂.mono fun q hq ↦ by simpa only [rawRem, add_comm (r₁ / _)] using hq
    rcases eq_or_ne z q₁ with rfl | hzq₁
    · refine (analyticAt_update_of_eventuallyEq hg₁_an hfg₁).congr ?_
      filter_upwards [isOpen_ne.mem_nhds hq₁₂] with w hw
      dsimp only [rem]; rw [Function.update_of_ne hw]
    · rcases eq_or_ne z q₂ with rfl | hzq₂
      · refine (analyticAt_update_of_eventuallyEq hg₂_an hfg₂').congr ?_
        filter_upwards [isOpen_ne.mem_nhds hq₁₂.symm] with w hw
        rcases eq_or_ne w z with rfl | hwz; · simp [rem]
        · simp only [rem, Function.update_of_ne hwz, Function.update_of_ne hw]
      · have hopen : IsOpen (Metric.ball (0 : ℂ) R \ {q₁, q₂}) :=
          Metric.isOpen_ball.sdiff (isClosed_singleton.union isClosed_singleton)
        have hz_mem : z ∈ Metric.ball (0 : ℂ) R \ {q₁, q₂} := by
          simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
          exact ⟨hz, hzq₁, hzq₂⟩
        have hdiff : DifferentiableOn ℂ rawRem (Metric.ball 0 R \ {q₁, q₂}) := hf.sub
          (DifferentiableOn.add (fun w hw ↦ (differentiableAt_const r₁ |>.div
            (differentiableAt_id.sub_const q₁) (sub_ne_zero.mpr fun h ↦
            hw.2 (Or.inl h))).differentiableWithinAt) (fun w hw ↦ (differentiableAt_const r₂ |>.div
            (differentiableAt_id.sub_const q₂) (sub_ne_zero.mpr fun h ↦
            hw.2 (Or.inr h))).differentiableWithinAt))
        refine ((hdiff.analyticOnNhd hopen) z hz_mem).congr ?_
        filter_upwards [hopen.mem_nhds hz_mem] with w hw; dsimp only [rem]
        rw [Function.update_of_ne fun h ↦ hw.2 (Or.inr h),
          Function.update_of_ne fun h ↦ hw.2 (Or.inl h)]
  exact ⟨hrem, fun hq₁R ↦ ⟨tendsto_inv_factorial_mul_iteratedDeriv_mul_pow_zero hrem hq₁R,
    fun r' hr'_gt hr'R ↦ tendsto_norm_inv_factorial_mul_iteratedDeriv_mul_pow_zero hrem
      ((norm_nonneg q₁).trans hr'_gt.le) hr'R⟩⟩

/-- **Two-pole radius, series convergence, and oscillatory asymptotics**: `F.radius = ‖q₁‖`, `F`
sums to `f z` on `ball 0 ‖q₁‖`, and
`F.coeff n * q₁ ^ n + r₁ / q₁ + (r₂ / q₂) * (q₁ / q₂) ^ n → 0`. -/
theorem twoPoles_radius_hasSum_asymptotics {f : ℂ → ℂ} {q₁ q₂ : ℂ} {R : ℝ}
    (hq₁ : 0 < ‖q₁‖) (hq₁R : ‖q₁‖ < R) (hq₂_norm : ‖q₂‖ = ‖q₁‖) (hq₁₂ : q₁ ≠ q₂)
    (hf : DifferentiableOn ℂ f (Metric.ball 0 R \ {q₁, q₂}))
    (hm₁ : meromorphicOrderAt f q₁ = -1) (hm₂ : meromorphicOrderAt f q₂ = -1) :
    let F : ℂ⟦X⟧ := PowerSeries.mk fun n ↦ (n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0
    let r₁ := TauCeti.Contour.residue f q₁; let r₂ := TauCeti.Contour.residue f q₂
    F.radius = ENNReal.ofReal ‖q₁‖ ∧ (∀ {z : ℂ}, z ∈ Metric.ball (0 : ℂ) ‖q₁‖ →
      HasSum (fun n ↦ F.coeff n * z ^ n) (f z)) ∧ Tendsto (fun n ↦
        F.coeff n * q₁ ^ n + r₁ / q₁ + (r₂ / q₂) * (q₁ / q₂) ^ n) atTop (𝓝 0) := by
  intro F r₁ r₂
  have hsub : Metric.ball (0 : ℂ) ‖q₁‖ ⊆ Metric.ball 0 R \ {q₁, q₂} := fun w hw ↦ by
    have hwn : ‖w‖ < ‖q₁‖ := by simpa [Metric.mem_ball, dist_zero_right] using hw
    refine ⟨Metric.ball_subset_ball hq₁R.le hw, ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨fun h ↦ by rw [h] at hwn; exact hwn.false,
      fun h ↦ by rw [h, hq₂_norm] at hwn; exact hwn.false⟩
  have han : AnalyticOnNhd ℂ f (Metric.ball 0 ‖q₁‖) :=
    (hf.mono hsub).analyticOnNhd Metric.isOpen_ball
  let rawRem := fun q ↦ f q - (r₁ / (q - q₁) + r₂ / (q - q₂))
  let rem := Function.update (Function.update rawRem q₁ (limUnder (𝓝[≠] q₁) rawRem))
    q₂ (limUnder (𝓝[≠] q₂) rawRem)
  have hrem_pair := analyticOnNhd_sub_two_simplePoles hq₁₂ hf hm₁ hm₂
  have hq₁_ne := norm_pos_iff.mp hq₁; have hq₂_ne := norm_pos_iff.mp (hq₂_norm.symm ▸ hq₁)
  have hcoeff : ∀ n : ℕ, (n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0 =
      (n.factorial : ℂ)⁻¹ * iteratedDeriv n rem 0 - (r₁ / q₁) * q₁ ^ (-(n : ℤ)) -
        (r₂ / q₂) * q₂ ^ (-(n : ℤ)) := fun n ↦ by
    have hf_eq : f =ᶠ[𝓝 (0 : ℂ)] rem +
        ((fun q : ℂ ↦ r₁ * (q - q₁) ^ (-1 : ℤ)) + (fun q : ℂ ↦ r₂ * (q - q₂) ^ (-1 : ℤ))) :=
      Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : ℂ) hq₁) fun q hq ↦ by
        have hqn : ‖q‖ < ‖q₁‖ := by simpa [Metric.mem_ball, dist_zero_right] using hq
        have hne1 : q ≠ q₁ := fun h ↦ by rw [h] at hqn; exact hqn.false
        have hne2 : q ≠ q₂ := fun h ↦ by rw [h, hq₂_norm] at hqn; exact hqn.false
        simp only [Pi.add_apply, rem, Function.update_of_ne hne2, Function.update_of_ne hne1,
          rawRem, zpow_neg_one, ← div_eq_mul_inv]; ring
    have han1 : AnalyticAt ℂ (fun q : ℂ ↦ r₁ * (q - q₁) ^ (-1 : ℤ)) 0 :=
      analyticAt_const.mul ((analyticAt_id.sub analyticAt_const).zpow (by simp [hq₁_ne]))
    have han2 : AnalyticAt ℂ (fun q : ℂ ↦ r₂ * (q - q₂) ^ (-1 : ℤ)) 0 :=
      analyticAt_const.mul ((analyticAt_id.sub analyticAt_const).zpow (by simp [hq₂_ne]))
    rw [hf_eq.iteratedDeriv_eq, iteratedDeriv_add (hrem_pair.1 0 (Metric.mem_ball_self
      (hq₁.trans hq₁R))).contDiffAt (han1.add han2).contDiffAt, iteratedDeriv_add han1.contDiffAt
      han2.contDiffAt, iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field, mul_add,
      mul_add]
    have h1 : (n.factorial : ℂ)⁻¹ * iteratedDeriv n (fun q : ℂ ↦ (q - q₁) ^ (-1 : ℤ)) 0 =
        -q₁⁻¹ * q₁ ^ (-(n : ℤ)) := by simpa only [Nat.add_sub_cancel, Nat.sub_self,
      Nat.choose_zero_right, Nat.cast_one, mul_one, zpow_neg_one, inv_neg] using
      inv_factorial_mul_iteratedDeriv_sub_zpow_neg hq₁_ne (j := 1) le_rfl n
    have h2 : (n.factorial : ℂ)⁻¹ * iteratedDeriv n (fun q : ℂ ↦ (q - q₂) ^ (-1 : ℤ)) 0 =
        -q₂⁻¹ * q₂ ^ (-(n : ℤ)) := by simpa only [Nat.add_sub_cancel, Nat.sub_self,
      Nat.choose_zero_right, Nat.cast_one, mul_one, zpow_neg_one, inv_neg] using
      inv_factorial_mul_iteratedDeriv_sub_zpow_neg hq₂_ne (j := 1) le_rfl n
    rw [show (n.factorial : ℂ)⁻¹ * (r₁ * iteratedDeriv n (fun q : ℂ ↦ (q - q₁) ^ (-1 : ℤ)) 0) =
        -(r₁ / q₁) * q₁ ^ (-(n : ℤ)) by rw [← mul_assoc, mul_comm ((n.factorial : ℂ)⁻¹) r₁,
          mul_assoc, h1, div_eq_mul_inv]; ring,
      show (n.factorial : ℂ)⁻¹ * (r₂ * iteratedDeriv n (fun q : ℂ ↦ (q - q₂) ^ (-1 : ℤ)) 0) =
        -(r₂ / q₂) * q₂ ^ (-(n : ℤ)) by rw [← mul_assoc, mul_comm ((n.factorial : ℂ)⁻¹) r₂,
          mul_assoc, h2, div_eq_mul_inv]; ring]; ring
  have htend : Tendsto (fun n : ℕ ↦ F.coeff n * q₁ ^ n + r₁ / q₁ + (r₂ / q₂) * (q₁ / q₂) ^ n)
      atTop (𝓝 0) := by
    refine (hrem_pair.2 hq₁R).1.congr fun n ↦ ?_
    have hq1 : q₁ ^ (-(n : ℤ)) * q₁ ^ n = 1 := by
      rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero n hq₁_ne)]
    have hq2 : q₂ ^ (-(n : ℤ)) * q₁ ^ n = (q₁ / q₂) ^ n := by
      rw [zpow_neg, zpow_natCast, div_pow, inv_mul_eq_div]
    dsimp only [F]; rw [PowerSeries.coeff_mk, hcoeff n]; dsimp only [r₁, r₂]
    rw [sub_mul, sub_mul, mul_assoc (TauCeti.Contour.residue f q₁ / q₁),
      mul_assoc (TauCeti.Contour.residue f q₂ / q₂), hq1, hq2]; ring
  refine ⟨radius_taylorMk_eq_of_not_isRestricted hq₁ han fun hrestr ↦ ?_,
    fun hz ↦ PowerSeries.hasSum_taylorMk han hz, htend⟩
  rw [PowerSeries.isRestricted_iff'] at hrestr
  have hzero : Tendsto (fun n : ℕ ↦ F.coeff n * q₁ ^ n) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa only [norm_mul, norm_pow] using hrestr)
  have hsum_zero : Tendsto (fun n : ℕ ↦ r₁ / q₁ + (r₂ / q₂) * (q₁ / q₂) ^ n) atTop (𝓝 0) := by
    simpa only [sub_zero] using (htend.sub hzero).congr fun _ ↦ by ring
  have hdiff_zero : Tendsto (fun n : ℕ ↦ (r₁ / q₁ + (r₂ / q₂) * (q₁ / q₂) ^ (n + 1)) -
      (r₁ / q₁ + (r₂ / q₂) * (q₁ / q₂) ^ n)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, sub_self] using
      (hsum_zero.comp (tendsto_add_atTop_nat 1)).sub hsum_zero
  have hnorm_const : ∀ n : ℕ, ‖(r₁ / q₁ + (r₂ / q₂) * (q₁ / q₂) ^ (n + 1)) -
      (r₁ / q₁ + (r₂ / q₂) * (q₁ / q₂) ^ n)‖ = ‖r₂ / q₂‖ * ‖q₁ / q₂ - 1‖ := fun n ↦ by
    rw [show (r₁ / q₁ + (r₂ / q₂) * (q₁ / q₂) ^ (n + 1)) - (r₁ / q₁ + (r₂ / q₂) * (q₁ / q₂) ^ n) =
        (r₂ / q₂) * (q₁ / q₂) ^ n * (q₁ / q₂ - 1) by rw [pow_succ]; ring, norm_mul, norm_mul,
      norm_pow, show ‖q₁ / q₂‖ = 1 by rw [norm_div, hq₂_norm, div_self hq₁.ne'], one_pow, mul_one]
  have hconst_ne : ‖r₂ / q₂‖ * ‖q₁ / q₂ - 1‖ ≠ 0 := mul_ne_zero (norm_ne_zero_iff.mpr (div_ne_zero
    (residue_ne_zero_of_meromorphicOrderAt_eq_neg_one hm₂) hq₂_ne)) (norm_ne_zero_iff.mpr
    (sub_ne_zero.mpr fun h ↦ hq₁₂ ((div_eq_one_iff_eq hq₂_ne).mp h)))
  exact hconst_ne (tendsto_nhds_unique (tendsto_const_nhds (x := ‖r₂ / q₂‖ * ‖q₁ / q₂ - 1‖))
    (by simpa only [hnorm_const, norm_zero] using hdiff_zero.norm))

/-- **Two-pole subsequence convergence theorem**: there exists a strictly increasing `φ : ℕ → ℕ`
with `F.coeff (φ t) / (-q₁ ^ (-(φ t : ℤ)) * (r₁ / q₁ + (r₂ / q₂) * (q₁ / q₂) ^ (φ t))) → 1`. -/
theorem exists_strictMono_tendsto_taylorCoeff_div_twoPoles {f : ℂ → ℂ} {q₁ q₂ : ℂ} {R : ℝ}
    (hq₁ : 0 < ‖q₁‖) (hq₁R : ‖q₁‖ < R) (hq₂_norm : ‖q₂‖ = ‖q₁‖) (hq₁₂ : q₁ ≠ q₂)
    (hf : DifferentiableOn ℂ f (Metric.ball 0 R \ {q₁, q₂}))
    (hm₁ : meromorphicOrderAt f q₁ = -1) (hm₂ : meromorphicOrderAt f q₂ = -1) :
    let F : ℂ⟦X⟧ := PowerSeries.mk fun n ↦ (n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0
    let r₁ := TauCeti.Contour.residue f q₁; let r₂ := TauCeti.Contour.residue f q₂
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun t : ℕ ↦ F.coeff (φ t) /
      (-q₁ ^ (-(φ t : ℤ)) * (r₁ / q₁ + (r₂ / q₂) * (q₁ / q₂) ^ (φ t)))) atTop (𝓝 1) := by
  intro F r₁ r₂; let u : ℂ := q₁ / q₂
  have hq₁_ne := norm_pos_iff.mp hq₁; have hq₂_ne := norm_pos_iff.mp (hq₂_norm.symm ▸ hq₁)
  have hu_norm : ‖u‖ = 1 := by simp [u, hq₂_norm, hq₁.ne']
  obtain ⟨w, hw_mem, φ₀, hφ₀_mono, hφ₀_lim⟩ := (isCompact_sphere (0 : ℂ) 1).tendsto_subseq
    (fun n : ℕ ↦ by simp [norm_pow, hu_norm] : ∀ n, u ^ n ∈ Metric.sphere (0 : ℂ) 1)
  have hw_ne : w ≠ 0 := norm_ne_zero_iff.mp (by
    rw [Metric.mem_sphere, dist_zero_right] at hw_mem; rw [hw_mem]; exact one_ne_zero)
  have hlim_all := (twoPoles_radius_hasSum_asymptotics hq₁ hq₁R hq₂_norm hq₁₂ hf hm₁ hm₂).2.2
  have haux : ∀ {φ : ℕ → ℕ} {L : ℂ}, StrictMono φ → L ≠ 0 →
      Tendsto (fun t : ℕ ↦ r₁ / q₁ + (r₂ / q₂) * u ^ (φ t)) atTop (𝓝 L) →
      Tendsto (fun t : ℕ ↦ F.coeff (φ t) /
        (-q₁ ^ (-(φ t : ℤ)) * (r₁ / q₁ + (r₂ / q₂) * u ^ (φ t)))) atTop (𝓝 1) :=
    fun {φ L} hφ_mono hL_ne hL_lim ↦ by
      have hq_lim : Tendsto (fun t : ℕ ↦ F.coeff (φ t) * q₁ ^ (φ t)) atTop (𝓝 (-L)) := by
        simpa only [zero_sub] using ((hlim_all.comp hφ_mono.tendsto_atTop).sub hL_lim).congr
          fun t ↦ by dsimp [u]; ring
      have hdiv := hq_lim.div hL_lim.neg (neg_ne_zero.mpr hL_ne)
      rw [div_self (neg_ne_zero.mpr hL_ne)] at hdiv
      refine hdiv.congr fun t ↦ ?_
      have hpow_ne := pow_ne_zero (φ t) hq₁_ne
      dsimp only [Pi.div_apply, u]; rw [zpow_neg, zpow_natCast]; field_simp [hpow_ne]
  by_cases hL : r₁ / q₁ + (r₂ / q₂) * w ≠ 0
  · exact ⟨φ₀, hφ₀_mono, haux hφ₀_mono hL (tendsto_const_nhds.add (hφ₀_lim.const_mul (r₂ / q₂)))⟩
  · push Not at hL
    have hL1 : r₁ / q₁ + (r₂ / q₂) * (w * u) ≠ 0 := fun h0 ↦ by
      rcases mul_eq_zero.mp (by linear_combination h0 - hL : (r₂ / q₂) * w * (u - 1) = 0)
        with h1 | h2
      · exact (mul_eq_zero.mp h1).elim (div_ne_zero
          (residue_ne_zero_of_meromorphicOrderAt_eq_neg_one hm₂) hq₂_ne) hw_ne
      · exact hq₁₂ ((div_eq_one_iff_eq hq₂_ne).mp (sub_eq_zero.mp h2))
    exact ⟨fun t ↦ φ₀ t + 1, fun _ _ hab ↦ Nat.add_lt_add_right (hφ₀_mono hab) 1,
      haux (fun _ _ hab ↦ Nat.add_lt_add_right (hφ₀_mono hab) 1) hL1
        (tendsto_const_nhds.add (((hφ₀_lim.mul_const u).congr fun t ↦ by
          simp [pow_succ]).const_mul (r₂ / q₂)))⟩

end Complex
