module

public import PaperLib.Probability.BrownianMotion.StrongMarkov
public import PaperLib.Probability.LevyProcess.SpectrallyOneSided
public import Mathlib.Probability.Distributions.Exponential

import PaperLib.Probability.BrownianMotion.ParabolicDrift
import PaperLib.Probability.LevyProcess.WienerHopf
import Mathlib.Data.NNRat.Encodable
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Probability.CDF
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Wiener–Hopf Factorization of Drifted Brownian Motion

This module establishes the continuous-time Wiener–Hopf factorization for one-dimensional
linearly drifted Brownian motion `W_t = d t + σ B_t` at an independent exponential horizon
`E ~ Exp(r)` (`r > 0`, `σ ≠ 0`), both starting from time `0` and starting from an arbitrary
almost-surely finite stopping time `U`, proved under standard Lean axioms.

## Main declarations

* `ProbabilityTheory.brownianWienerHopfOmega`, `ProbabilityTheory.brownianWienerHopfEta`:
  downward and upward Wiener–Hopf exponential rate parameters
  `ω = (√(d² + 2 σ² r) + d) / σ²` and `η = (√(d² + 2 σ² r) - d) / σ²`, together with
  strict positivity, sum/difference/product identities, drift-negation duality, and
  quadratic Laplace-exponent root characterizations.
* `ProbabilityTheory.driftedBrownianReal`:
  real-time extension `t ↦ d * max t 0 + σ * B (Real.toNNReal t)` of linearly drifted
  Brownian motion, proved to satisfy `HasLaplaceExponent` in both directions (`L` and `-L`).
* `ProbabilityTheory.brownianStageDrop`, `ProbabilityTheory.brownianStageRise`:
  post-`U` downward drop `W_U - inf_{s ∈ [0, E]} W_{U + s}` and terminal upward rise
  `W_{U + E} - inf_{s ∈ [0, E]} W_{U + s}` over horizon `E`.
* `ProbabilityTheory.IsBrownianReal.hasLaw_brownianStageDrop_prod_rise`:
  joint exponential product law `Exp(ω) × Exp(η)` and independence of the downward drop
  and upward rise starting from time `0` for any `IsBrownianReal`.
* `TauCeti.Probability.IsFilteredPreBrownianReal.hasLaw_and_indep_brownianStageDrop_prod_rise`:
  stopping-time Wiener–Hopf factorization at an a.s. finite `ℱ`-stopping time `U`, yielding
  joint law `Exp(ω) × Exp(η)` together with joint independence from the stopped
  σ-algebra `hU.measurableSpace`.

## Source correspondence

* Literature: M. Bladt and B. F. Nielsen, *Matrix-Exponential Distributions in Applied
  Probability* (Springer, 2017); A. E. Kyprianou, *Fluctuations of Lévy Processes with
  Applications*, 2nd ed. (Springer, 2014); J. Bertoin, *Lévy Processes* (Cambridge Univ.
  Press, 1996); I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*,
  2nd ed. (Springer, 1991).

## References

* Osvaldo Angtuncio Hernández, Oscar Peralta, *Matrix Representations for Scale Functions of
  Spectrally Negative Lévy Processes with Rational Jumps*, arXiv:2604.08889 (2026) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Real Set
open scoped Complex ENNReal NNReal Pointwise Topology

namespace ProbabilityTheory

/-! ### 1. Wiener–Hopf Rate Parameters and Quadratic Root Identities -/

section RateParameters

/-- Downward Wiener–Hopf exponential rate `ω = (√(d² + 2 σ² r) + d) / σ²` for linearly drifted
Brownian motion `d t + σ B_t` observed over an independent `Exp(r)` horizon. -/
def brownianWienerHopfOmega (d σ r : ℝ) : ℝ :=
  (Real.sqrt (d ^ 2 + 2 * σ ^ 2 * r) + d) / σ ^ 2

theorem brownianWienerHopfOmega_def :
    brownianWienerHopfOmega =
      fun d σ r ↦ (Real.sqrt (d ^ 2 + 2 * σ ^ 2 * r) + d) / σ ^ 2 := by rfl

@[simp, grind =]
theorem brownianWienerHopfOmega_apply (d σ r : ℝ) :
    brownianWienerHopfOmega d σ r = (Real.sqrt (d ^ 2 + 2 * σ ^ 2 * r) + d) / σ ^ 2 := by rfl

/-- Upward Wiener–Hopf exponential rate `η = (√(d² + 2 σ² r) - d) / σ²` for linearly drifted
Brownian motion `d t + σ B_t` observed over an independent `Exp(r)` horizon. -/
def brownianWienerHopfEta (d σ r : ℝ) : ℝ :=
  (Real.sqrt (d ^ 2 + 2 * σ ^ 2 * r) - d) / σ ^ 2

theorem brownianWienerHopfEta_def :
    brownianWienerHopfEta =
      fun d σ r ↦ (Real.sqrt (d ^ 2 + 2 * σ ^ 2 * r) - d) / σ ^ 2 := by rfl

@[simp, grind =]
theorem brownianWienerHopfEta_apply (d σ r : ℝ) :
    brownianWienerHopfEta d σ r = (Real.sqrt (d ^ 2 + 2 * σ ^ 2 * r) - d) / σ ^ 2 := by rfl

/-- Negating the drift `d` swaps the downward rate `ω` with the upward rate `η`. -/
theorem brownianWienerHopfOmega_neg_drift (d σ r : ℝ) :
    brownianWienerHopfOmega (-d) σ r = brownianWienerHopfEta d σ r := by
  simp [sub_eq_add_neg]

/-- Negating the drift `d` swaps the upward rate `η` with the downward rate `ω`. -/
theorem brownianWienerHopfEta_neg_drift (d σ r : ℝ) :
    brownianWienerHopfEta (-d) σ r = brownianWienerHopfOmega d σ r := by
  simp

/-- Negating the volatility parameter `σ` leaves `brownianWienerHopfOmega` unchanged. -/
theorem brownianWienerHopfOmega_neg_sigma (d σ r : ℝ) :
    brownianWienerHopfOmega d (-σ) r = brownianWienerHopfOmega d σ r := by
  simp

/-- Negating the volatility parameter `σ` leaves `brownianWienerHopfEta` unchanged. -/
theorem brownianWienerHopfEta_neg_sigma (d σ r : ℝ) :
    brownianWienerHopfEta d (-σ) r = brownianWienerHopfEta d σ r := by
  simp

/-- Strict positivity of the upward Wiener–Hopf rate `η` for `σ ≠ 0` and `r > 0`. -/
theorem brownianWienerHopfEta_pos {d σ r : ℝ} (hσ : σ ≠ 0) (hr : 0 < r) :
    0 < brownianWienerHopfEta d σ r := by
  rw [brownianWienerHopfEta_apply]
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
  have hlt : d ^ 2 < d ^ 2 + 2 * σ ^ 2 * r := by linarith [mul_pos hσ2 hr]
  have hsqrt : |d| < Real.sqrt (d ^ 2 + 2 * σ ^ 2 * r) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg d) hlt
  exact div_pos (by linarith [le_abs_self d]) hσ2

/-- Strict positivity of the downward Wiener–Hopf rate `ω` for `σ ≠ 0` and `r > 0`. -/
theorem brownianWienerHopfOmega_pos {d σ r : ℝ} (hσ : σ ≠ 0) (hr : 0 < r) :
    0 < brownianWienerHopfOmega d σ r := by
  rw [← brownianWienerHopfEta_neg_drift]
  exact brownianWienerHopfEta_pos hσ hr

/-- Difference identity `ω - η = 2 d / σ²`. -/
theorem brownianWienerHopfOmega_sub_eta (d σ r : ℝ) :
    brownianWienerHopfOmega d σ r - brownianWienerHopfEta d σ r = 2 * d / σ ^ 2 := by
  simp only [brownianWienerHopfOmega_apply, brownianWienerHopfEta_apply]
  ring

/-- Sum identity `ω + η = 2 √(d² + 2 σ² r) / σ²`. -/
theorem brownianWienerHopfOmega_add_eta (d σ r : ℝ) :
    brownianWienerHopfOmega d σ r + brownianWienerHopfEta d σ r =
      2 * Real.sqrt (d ^ 2 + 2 * σ ^ 2 * r) / σ ^ 2 := by
  simp only [brownianWienerHopfOmega_apply, brownianWienerHopfEta_apply]
  ring

/-- Product identity `ω * η = 2 r / σ²` whenever `σ ≠ 0` and `0 ≤ d² + 2 σ² r`. -/
theorem brownianWienerHopfOmega_mul_eta {d σ r : ℝ} (hσ : σ ≠ 0)
    (hdisc : 0 ≤ d ^ 2 + 2 * σ ^ 2 * r) :
    brownianWienerHopfOmega d σ r * brownianWienerHopfEta d σ r = 2 * r / σ ^ 2 := by
  have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ
  simp only [brownianWienerHopfOmega_apply, brownianWienerHopfEta_apply]
  rw [div_mul_div_comm, div_eq_iff (mul_ne_zero hσ2 hσ2)]
  calc
    (Real.sqrt (d ^ 2 + 2 * σ ^ 2 * r) + d) * (Real.sqrt (d ^ 2 + 2 * σ ^ 2 * r) - d)
        = Real.sqrt (d ^ 2 + 2 * σ ^ 2 * r) ^ 2 - d ^ 2 := by ring
    _ = (d ^ 2 + 2 * σ ^ 2 * r) - d ^ 2 := by rw [Real.sq_sqrt hdisc]
    _ = 2 * r / σ ^ 2 * (σ ^ 2 * σ ^ 2) := by
          field_simp [hσ2]
          ring

/-- Upward rate `η` is a root of the primal Brownian Laplace-exponent equation
`d η + (1/2) σ² η² = r` whenever `σ ≠ 0` and `0 ≤ d² + 2 σ² r`. -/
theorem brownianWienerHopfEta_quad_of_disc_nonneg {d σ r : ℝ} (hσ : σ ≠ 0)
    (hdisc : 0 ≤ d ^ 2 + 2 * σ ^ 2 * r) :
    d * brownianWienerHopfEta d σ r + (1 / 2) * σ ^ 2 * brownianWienerHopfEta d σ r ^ 2 = r := by
  have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ
  simp only [brownianWienerHopfEta_apply]
  set s := Real.sqrt (d ^ 2 + 2 * σ ^ 2 * r)
  have hs2 : s ^ 2 = d ^ 2 + 2 * σ ^ 2 * r := Real.sq_sqrt hdisc
  rw [div_pow]
  field_simp [hσ2]
  nlinarith [hs2]

/-- Upward rate `η` solves `d η + (1/2) σ² η² = r` for `σ ≠ 0` and `0 ≤ r`. -/
theorem brownianWienerHopfEta_quad {d σ r : ℝ} (hσ : σ ≠ 0) (hr : 0 ≤ r) :
    d * brownianWienerHopfEta d σ r + (1 / 2) * σ ^ 2 * brownianWienerHopfEta d σ r ^ 2 = r :=
  brownianWienerHopfEta_quad_of_disc_nonneg hσ (by positivity)

/-- Downward rate `ω` is a root of the dual Brownian Laplace-exponent equation
`-d ω + (1/2) σ² ω² = r` whenever `σ ≠ 0` and `0 ≤ d² + 2 σ² r`. -/
theorem brownianWienerHopfOmega_quad_of_disc_nonneg {d σ r : ℝ} (hσ : σ ≠ 0)
    (hdisc : 0 ≤ d ^ 2 + 2 * σ ^ 2 * r) :
    -d * brownianWienerHopfOmega d σ r +
      (1 / 2) * σ ^ 2 * brownianWienerHopfOmega d σ r ^ 2 = r := by
  rw [← brownianWienerHopfEta_neg_drift]
  exact brownianWienerHopfEta_quad_of_disc_nonneg hσ (by simpa using hdisc)

/-- Downward rate `ω` solves `-d ω + (1/2) σ² ω² = r` for `σ ≠ 0` and `0 ≤ r` (equivalently,
`-ω` is the negative root of `d θ + (1/2) σ² θ² = r`). -/
theorem brownianWienerHopfOmega_quad {d σ r : ℝ} (hσ : σ ≠ 0) (hr : 0 ≤ r) :
    -d * brownianWienerHopfOmega d σ r +
      (1 / 2) * σ ^ 2 * brownianWienerHopfOmega d σ r ^ 2 = r :=
  brownianWienerHopfOmega_quad_of_disc_nonneg hσ (by positivity)

end RateParameters

/-! ### 2. Drifted Brownian Motion as a Spectrally Bilateral Lévy Process -/

section BilateralLevyDefs

variable {Ω : Type*} {B : ℝ≥0 → Ω → ℝ}

/-- Real-time extension of linearly drifted Brownian motion on `ℝ`, equal to
`d * t + σ * B (Real.toNNReal t)` for `t ≥ 0` and frozen at `σ * B 0` for `t ≤ 0`. -/
def driftedBrownianReal (d σ : ℝ) (B : ℝ≥0 → Ω → ℝ) (t : ℝ) (ω : Ω) : ℝ :=
  d * max t 0 + σ * B (Real.toNNReal t) ω

theorem driftedBrownianReal_def :
    driftedBrownianReal (Ω := Ω) =
      fun d σ B t ω ↦ d * max t 0 + σ * B (Real.toNNReal t) ω := by rfl

@[simp, grind =]
theorem driftedBrownianReal_apply (d σ : ℝ) (B : ℝ≥0 → Ω → ℝ) (t : ℝ) (ω : Ω) :
    driftedBrownianReal d σ B t ω = d * max t 0 + σ * B (Real.toNNReal t) ω := by rfl

/-- Restriction of `driftedBrownianReal` to `(t : ℝ)` for `t : ℝ≥0` equals `driftedBrownian`. -/
theorem driftedBrownianReal_coe_nnreal (d σ : ℝ) (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    driftedBrownianReal d σ B (t : ℝ) ω = driftedBrownian d σ B t ω := by
  simp [driftedBrownian_apply]

/-- Evaluation of `driftedBrownianReal` at a nonnegative real time `t ≥ 0`. -/
theorem driftedBrownianReal_of_nonneg (d σ : ℝ) (B : ℝ≥0 → Ω → ℝ) {t : ℝ} (ht : 0 ≤ t) (ω : Ω) :
    driftedBrownianReal d σ B t ω = driftedBrownian d σ B (.mk t ht) ω := by
  have hto : Real.toNNReal t = .mk t ht := by ext; exact Real.coe_toNNReal t ht
  rw [driftedBrownianReal_apply, driftedBrownian_apply, max_eq_left ht, hto, NNReal.coe_mk]

/-- Evaluation of `driftedBrownianReal` at a nonpositive real time `t ≤ 0`. -/
theorem driftedBrownianReal_of_nonpos (d σ : ℝ) (B : ℝ≥0 → Ω → ℝ) {t : ℝ} (ht : t ≤ 0) (ω : Ω) :
    driftedBrownianReal d σ B t ω = σ * B 0 ω := by
  simp [max_eq_right ht, Real.toNNReal_of_nonpos ht]

/-- Pointwise negation `-driftedBrownianReal d σ B` flips both `(d, σ)` to `(-d, -σ)`. -/
theorem neg_driftedBrownianReal (d σ : ℝ) (B : ℝ≥0 → Ω → ℝ) (t : ℝ) (ω : Ω) :
    -driftedBrownianReal d σ B t ω = driftedBrownianReal (-d) (-σ) B t ω := by
  simp only [driftedBrownianReal_apply]
  ring

/-- Sample-path continuity of `driftedBrownianReal d σ B` on `ℝ` from path continuity of `B`. -/
theorem continuous_driftedBrownianReal (d σ : ℝ) {ω : Ω} (hcont : Continuous (B · ω)) :
    Continuous (fun t ↦ driftedBrownianReal d σ B t ω) :=
  (continuous_const.mul (continuous_id.max continuous_const)).add
    (continuous_const.mul (hcont.comp continuous_real_toNNReal))

end BilateralLevyDefs

section BilateralLevyMeasure

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

private theorem isLevyProcess_brownianRealToNNReal (hB : IsBrownianReal B P)
    (hmeas : ∀ t, Measurable (B t)) (hcont : ∀ ω, Continuous (B · ω))
    (h0 : ∀ ω, B 0 ω = 0) :
    IsLevyProcess P (fun t ω ↦ B (Real.toNNReal t) ω) := by
  have hP : IsProbabilityMeasure P := (hB.hasLaw_eval 0).isProbabilityMeasure
  refine isLevyProcess_iff.mpr ⟨isLevyProcessInProb_iff.mpr
    ⟨hP, fun t _ ↦ hmeas (Real.toNNReal t), Eventually.of_forall fun ω ↦ by simp [h0 ω],
      by simpa using hB.hasIndepIncrements, fun s t hs hst ↦ ?_, fun t ht ε hε ↦ ?_⟩,
    fun ω ↦ (by simpa using (hcont ω).isCadlag), fun ω ↦ by simp [h0 ω]⟩
  · have hsub := (hB.hasLaw_sub_of_le (Real.toNNReal_mono hst)).map_eq
    have heval := (hB.hasLaw_eval (Real.toNNReal (t - s))).map_eq
    have hnn : Real.toNNReal t - Real.toNNReal s = Real.toNNReal (t - s) := by
      ext
      rw [NNReal.coe_sub (Real.toNNReal_mono hst), Real.coe_toNNReal t (hs.trans hst),
        Real.coe_toNNReal s hs, Real.coe_toNNReal (t - s) (sub_nonneg.mpr hst)]
    rw [hnn] at hsub
    simpa [Pi.sub_def] using hsub.trans heval.symm
  · rw [tendsto_iff_seq_tendsto]
    intro u hu
    have hpath (ω : Ω) : Tendsto (fun n ↦ B (Real.toNNReal (u n)) ω) atTop
        (𝓝 (B (Real.toNNReal t) ω)) :=
      ((hcont ω).comp continuous_real_toNNReal).continuousAt.tendsto.comp
        (tendsto_nhdsWithin_iff.mp hu).1
    let ind (n : ℕ) (ω : Ω) : ℝ≥0∞ :=
      {ω' | ε < ‖B (Real.toNNReal (u n)) ω' - B (Real.toNNReal t) ω'‖}.indicator 1 ω
    have hind_meas (n : ℕ) : Measurable (ind n) :=
      measurable_const.indicator
        (measurableSet_lt measurable_const (((hmeas _).sub (hmeas _)).norm))
    have hlim_ind (ω : Ω) : Tendsto (fun n ↦ ind n ω) atTop (𝓝 0) := by
      have hnorm : Tendsto
          (fun n ↦ ‖B (Real.toNNReal (u n)) ω - B (Real.toNNReal t) ω‖) atTop (𝓝 0) := by
        have hsub0 := (hpath ω).sub_const (B (Real.toNNReal t) ω)
        rw [sub_self] at hsub0
        simpa only [norm_zero] using hsub0.norm
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hnorm.eventually (gt_mem_nhds hε)] with n hn
      exact (Set.indicator_of_notMem (not_lt.mpr hn.le) _).symm
    have hdom := tendsto_lintegral_of_dominated_convergence (μ := P) (fun _ ↦ (1 : ℝ≥0∞))
      hind_meas
      (fun n ↦ Eventually.of_forall fun ω ↦ by
        dsimp only [ind]
        rw [Set.indicator_apply]
        split_ifs <;> simp)
      (by simp) (Eventually.of_forall hlim_ind)
    rw [lintegral_zero] at hdom
    exact hdom.congr fun n ↦ lintegral_indicator_one
      (measurableSet_lt measurable_const (((hmeas _).sub (hmeas _)).norm))

/-- For a standard Brownian motion `B` with measurable coordinates, continuous sample paths, and
`B 0 = 0`, `driftedBrownianReal d σ B` is a spectrally negative (in fact continuous) Lévy
process. -/
theorem IsBrownianReal.isSpectrallyNegativeLevyProcess_driftedBrownianReal
    (hB : IsBrownianReal B P) (hmeas : ∀ t, Measurable (B t))
    (hcont : ∀ ω, Continuous (B · ω)) (h0 : ∀ ω, B 0 ω = 0) (d σ : ℝ) :
    IsSpectrallyNegativeLevyProcess P (driftedBrownianReal d σ B) := by
  have hL0 := isLevyProcess_brownianRealToNNReal hB hmeas hcont h0
  have hL1 := isLevyProcess_add_mul_const (isLevyProcess_smul hL0 σ) d
  have hLevy : IsLevyProcess P (driftedBrownianReal d σ B) := by
    rw [isLevyProcess_iff] at hL1 ⊢
    obtain ⟨hprob, _, _⟩ := hL1
    rw [isLevyProcessInProb_iff] at hprob ⊢
    obtain ⟨hP, _, _, hind, hstat, hsc⟩ := hprob
    refine ⟨⟨hP, fun t _ ↦ ((hmeas _).const_mul σ).const_add _,
      Eventually.of_forall fun ω ↦ by simp [h0 ω],
      by
        convert hind using 2 with u
        ext ω
        simp only [driftedBrownianReal_coe_nnreal, driftedBrownian_apply, Real.toNNReal_coe,
          smul_eq_mul]
        ring,
      fun s t hs hst ↦ ?_, fun t ht ε hε ↦ ?_⟩,
      fun ω ↦ ((continuous_driftedBrownianReal d σ (hcont ω)).comp
        NNReal.continuous_coe).isCadlag,
      fun ω ↦ by simp [h0 ω]⟩
    · have heq_st : (fun ω ↦ driftedBrownianReal d σ B t ω - driftedBrownianReal d σ B s ω) =
          (fun ω ↦ σ • B (Real.toNNReal t) ω + t • d -
            (σ • B (Real.toNNReal s) ω + s • d)) := by
        ext ω
        simp only [driftedBrownianReal_apply, max_eq_left hs, max_eq_left (hs.trans hst),
          smul_eq_mul]
        ring
      have heq_d : driftedBrownianReal d σ B (t - s) =
          (fun ω ↦ σ • B (Real.toNNReal (t - s)) ω + (t - s) • d) := by
        ext ω
        simp only [driftedBrownianReal_apply, max_eq_left (sub_nonneg.mpr hst), smul_eq_mul]
        ring
      rw [heq_st, heq_d]
      exact hstat hs hst
    · refine (hsc ht hε).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s (hs : 0 ≤ s)
      congr 1; ext ω
      simp only [Set.mem_ofPred_eq, driftedBrownianReal_apply, max_eq_left hs, max_eq_left ht,
        smul_eq_mul]
      have hring : d * s + σ * B s.toNNReal ω - (d * t + σ * B t.toNNReal ω) =
          σ * B s.toNNReal ω + s * d - (σ * B t.toNNReal ω + t * d) := by ring
      rw [hring]
  refine isSpectrallyNegativeLevyProcess_iff.mpr ⟨hLevy, fun ω ↦ ?_⟩
  rw [isSpectrallyNegativePath_iff]
  refine ⟨hLevy.isCadlag ω, fun t ht ↦ ?_⟩
  rw [pathLeftLim_eq_of_continuousAt ht
    (continuous_driftedBrownianReal d σ (hcont ω)).continuousAt]

/-- **Primal Laplace exponent of linearly drifted Brownian motion**: `driftedBrownianReal d σ B`
satisfies `HasLaplaceExponent` with `ψ(θ) = d θ + (1/2) σ² θ²`. -/
theorem IsBrownianReal.hasLaplaceExponent_driftedBrownianReal
    (hB : IsBrownianReal B P) (hmeas : ∀ t, Measurable (B t))
    (hcont : ∀ ω, Continuous (B · ω)) (h0 : ∀ ω, B 0 ω = 0) (d σ : ℝ) :
    HasLaplaceExponent P (driftedBrownianReal d σ B)
      (fun θ ↦ d * θ + (1 / 2) * σ ^ 2 * θ ^ 2) := by
  refine hasLaplaceExponent_iff.mpr
    ⟨hB.isSpectrallyNegativeLevyProcess_driftedBrownianReal hmeas hcont h0 d σ,
      fun t ht w _ ↦ ?_⟩
  let u : ℝ≥0 := Real.toNNReal t
  have hu : (u : ℝ) = t := Real.coe_toNNReal t ht
  have hlawB : HasLaw (B u) (gaussianReal 0 u) P := hB.hasLaw_eval u
  have hlaw : HasLaw (driftedBrownianReal d σ B t)
      (gaussianReal (σ * 0 + d * t) (.mk (σ ^ 2) (sq_nonneg σ) * u)) P := by
    have h1 := gaussianReal_const_add (gaussianReal_const_mul hlawB σ) (d * t)
    convert h1 using 1
    ext ω
    simp [driftedBrownianReal_apply, max_eq_left ht, u]
  have hint : Integrable (fun ω ↦ Real.exp (w * driftedBrownianReal d σ B t ω)) P :=
    hlaw.integrable_comp (integrable_exp_mul_gaussianReal w)
  have hmgf := mgf_gaussianReal hlaw w
  refine ⟨hint, ?_⟩
  calc
    ∫ ω, Real.exp (w * driftedBrownianReal d σ B t ω) ∂P
        = mgf (driftedBrownianReal d σ B t) P w := rfl
    _ = Real.exp ((σ * 0 + d * t) * w +
          ((.mk (σ ^ 2) (sq_nonneg σ) * u : ℝ≥0) : ℝ) * w ^ 2 / 2) := hmgf
    _ = Real.exp (t * (d * w + (1 / 2) * σ ^ 2 * w ^ 2)) := by
          congr 1
          rw [NNReal.coe_mul, hu]
          change (σ * 0 + d * t) * w + σ ^ 2 * t * w ^ 2 / 2 =
            t * (d * w + (1 / 2) * σ ^ 2 * w ^ 2)
          ring

/-- **Dual Laplace exponent of linearly drifted Brownian motion**: `-driftedBrownianReal d σ B`
satisfies `HasLaplaceExponent` with `ψ̂(θ) = -d θ + (1/2) σ² θ²`. -/
theorem IsBrownianReal.hasLaplaceExponent_neg_driftedBrownianReal
    (hB : IsBrownianReal B P) (hmeas : ∀ t, Measurable (B t))
    (hcont : ∀ ω, Continuous (B · ω)) (h0 : ∀ ω, B 0 ω = 0) (d σ : ℝ) :
    HasLaplaceExponent P (fun t ω ↦ -driftedBrownianReal d σ B t ω)
      (fun θ ↦ -d * θ + (1 / 2) * σ ^ 2 * θ ^ 2) := by
  have hfun : (fun t ω ↦ -driftedBrownianReal d σ B t ω) = driftedBrownianReal (-d) (-σ) B := by
    ext t ω
    exact neg_driftedBrownianReal d σ B t ω
  have hpsi : (fun θ ↦ -d * θ + (1 / 2) * σ ^ 2 * θ ^ 2) =
      (fun θ ↦ (-d) * θ + (1 / 2) * (-σ) ^ 2 * θ ^ 2) := by
    ext θ
    ring
  rw [hfun, hpsi]
  exact hB.hasLaplaceExponent_driftedBrownianReal hmeas hcont h0 (-d) (-σ)

end BilateralLevyMeasure

/-! ### 3. Stage Drop, Stage Rise, and Wiener–Hopf Factorization -/

section StageFactors

variable {Ω : Type*}

/-- Post-`U` downward Wiener–Hopf factor `W_U - inf_{s ∈ [0, E]} W_{U + s}` over horizon `E`
(using `(U ω).untopD 0` and `Real.toNNReal (E ω)`). -/
def brownianStageDrop (W : ℝ≥0 → Ω → ℝ) (U : Ω → WithTop ℝ≥0) (E : Ω → ℝ) (ω : Ω) : ℝ :=
  W ((U ω).untopD 0) ω -
    sInf ((fun s : ℝ≥0 ↦ W ((U ω).untopD 0 + s) ω) '' Icc 0 (Real.toNNReal (E ω)))

theorem brownianStageDrop_def :
    brownianStageDrop (Ω := Ω) = fun W U E ω ↦
      W ((U ω).untopD 0) ω -
        sInf ((fun s : ℝ≥0 ↦ W ((U ω).untopD 0 + s) ω) '' Icc 0 (Real.toNNReal (E ω))) := by rfl

@[simp, grind =]
theorem brownianStageDrop_apply (W : ℝ≥0 → Ω → ℝ) (U : Ω → WithTop ℝ≥0) (E : Ω → ℝ) (ω : Ω) :
    brownianStageDrop W U E ω =
      W ((U ω).untopD 0) ω -
        sInf ((fun s : ℝ≥0 ↦ W ((U ω).untopD 0 + s) ω) '' Icc 0 (Real.toNNReal (E ω))) := by rfl

/-- Post-`U` upward Wiener–Hopf factor `W_{U + E} - inf_{s ∈ [0, E]} W_{U + s}` over horizon `E`
(using `(U ω).untopD 0` and `Real.toNNReal (E ω)`). -/
def brownianStageRise (W : ℝ≥0 → Ω → ℝ) (U : Ω → WithTop ℝ≥0) (E : Ω → ℝ) (ω : Ω) : ℝ :=
  W ((U ω).untopD 0 + Real.toNNReal (E ω)) ω -
    sInf ((fun s : ℝ≥0 ↦ W ((U ω).untopD 0 + s) ω) '' Icc 0 (Real.toNNReal (E ω)))

theorem brownianStageRise_def :
    brownianStageRise (Ω := Ω) = fun W U E ω ↦
      W ((U ω).untopD 0 + Real.toNNReal (E ω)) ω -
        sInf ((fun s : ℝ≥0 ↦ W ((U ω).untopD 0 + s) ω) '' Icc 0 (Real.toNNReal (E ω))) := by rfl

@[simp, grind =]
theorem brownianStageRise_apply (W : ℝ≥0 → Ω → ℝ) (U : Ω → WithTop ℝ≥0) (E : Ω → ℝ) (ω : Ω) :
    brownianStageRise W U E ω =
      W ((U ω).untopD 0 + Real.toNNReal (E ω)) ω -
        sInf ((fun s : ℝ≥0 ↦ W ((U ω).untopD 0 + s) ω) '' Icc 0 (Real.toNNReal (E ω))) := by rfl

/-- Evaluation of `brownianStageDrop` starting at time `U = 0`. -/
theorem brownianStageDrop_zero (W : ℝ≥0 → Ω → ℝ) (E : Ω → ℝ) (ω : Ω) :
    brownianStageDrop W 0 E ω =
      W 0 ω - sInf ((fun s : ℝ≥0 ↦ W s ω) '' Icc 0 (Real.toNNReal (E ω))) := by
  simp

/-- Evaluation of `brownianStageRise` starting at time `U = 0`. -/
theorem brownianStageRise_zero (W : ℝ≥0 → Ω → ℝ) (E : Ω → ℝ) (ω : Ω) :
    brownianStageRise W 0 E ω =
      W (Real.toNNReal (E ω)) ω - sInf ((fun s : ℝ≥0 ↦ W s ω) '' Icc 0 (Real.toNNReal (E ω))) := by
  simp

/-- Pathwise increment decomposition `Rise - Drop = W_{U + E} - W_U`. -/
theorem brownianStageRise_sub_drop (W : ℝ≥0 → Ω → ℝ) (U : Ω → WithTop ℝ≥0) (E : Ω → ℝ) (ω : Ω) :
    brownianStageRise W U E ω - brownianStageDrop W U E ω =
      W ((U ω).untopD 0 + Real.toNNReal (E ω)) ω - W ((U ω).untopD 0) ω := by
  simp only [brownianStageRise_apply, brownianStageDrop_apply]
  ring

/-- Nonnegativity of `brownianStageDrop` along any continuous sample path. -/
theorem brownianStageDrop_nonneg {W : ℝ≥0 → Ω → ℝ} {U : Ω → WithTop ℝ≥0} {E : Ω → ℝ} {ω : Ω}
    (hcont : Continuous (W · ω)) :
    0 ≤ brownianStageDrop W U E ω := by
  rw [brownianStageDrop_apply, sub_nonneg]
  have hc : Continuous (fun s : ℝ≥0 ↦ W ((U ω).untopD 0 + s) ω) :=
    hcont.comp (continuous_const.add continuous_id)
  have hmem : W ((U ω).untopD 0) ω ∈
      (fun s : ℝ≥0 ↦ W ((U ω).untopD 0 + s) ω) '' Icc 0 (Real.toNNReal (E ω)) :=
    ⟨0, ⟨le_rfl, zero_le⟩, by simp⟩
  exact csInf_le (isCompact_Icc.image hc).bddBelow hmem

/-- Nonnegativity of `brownianStageRise` along any continuous sample path. -/
theorem brownianStageRise_nonneg {W : ℝ≥0 → Ω → ℝ} {U : Ω → WithTop ℝ≥0} {E : Ω → ℝ} {ω : Ω}
    (hcont : Continuous (W · ω)) :
    0 ≤ brownianStageRise W U E ω := by
  rw [brownianStageRise_apply, sub_nonneg]
  have hc : Continuous (fun s : ℝ≥0 ↦ W ((U ω).untopD 0 + s) ω) :=
    hcont.comp (continuous_const.add continuous_id)
  have hmem : W ((U ω).untopD 0 + Real.toNNReal (E ω)) ω ∈
      (fun s : ℝ≥0 ↦ W ((U ω).untopD 0 + s) ω) '' Icc 0 (Real.toNNReal (E ω)) :=
    ⟨Real.toNNReal (E ω), ⟨zero_le, le_rfl⟩, rfl⟩
  exact csInf_le (isCompact_Icc.image hc).bddBelow hmem

private theorem image_Icc_toNNReal_eq {α : Type*} (f : ℝ≥0 → α) {e : ℝ} (he : 0 ≤ e) :
    f '' Icc 0 (Real.toNNReal e) = (fun t : ℝ ↦ f (Real.toNNReal t)) '' Icc 0 e := by
  ext y
  simp only [mem_image, mem_Icc]
  constructor
  · rintro ⟨s, ⟨_, hse⟩, rfl⟩
    refine ⟨(s : ℝ), ⟨NNReal.coe_nonneg s, ?_⟩, by simp⟩
    exact (NNReal.coe_le_coe.mpr hse).trans_eq (Real.coe_toNNReal e he)
  · rintro ⟨t, ⟨ht0, hte⟩, rfl⟩
    exact ⟨Real.toNNReal t, ⟨zero_le, Real.toNNReal_mono hte⟩, rfl⟩

/-- Representation of `brownianStageDrop` as a real-time infimum over `Icc (0 : ℝ) (E ω)` when
`0 ≤ E ω`. -/
theorem brownianStageDrop_eq_sInf_Icc_real (W : ℝ≥0 → Ω → ℝ) (U : Ω → WithTop ℝ≥0) (E : Ω → ℝ)
    {ω : Ω} (he : 0 ≤ E ω) :
    brownianStageDrop W U E ω =
      W ((U ω).untopD 0) ω -
        sInf ((fun t : ℝ ↦ W ((U ω).untopD 0 + Real.toNNReal t) ω) '' Icc 0 (E ω)) := by
  rw [brownianStageDrop_apply,
    image_Icc_toNNReal_eq (fun s : ℝ≥0 ↦ W ((U ω).untopD 0 + s) ω) he]

/-- Representation of `brownianStageRise` as a real-time infimum over `Icc (0 : ℝ) (E ω)` when
`0 ≤ E ω`. -/
theorem brownianStageRise_eq_sInf_Icc_real (W : ℝ≥0 → Ω → ℝ) (U : Ω → WithTop ℝ≥0) (E : Ω → ℝ)
    {ω : Ω} (he : 0 ≤ E ω) :
    brownianStageRise W U E ω =
      W ((U ω).untopD 0 + Real.toNNReal (E ω)) ω -
        sInf ((fun t : ℝ ↦ W ((U ω).untopD 0 + Real.toNNReal t) ω) '' Icc 0 (E ω)) := by
  rw [brownianStageRise_apply,
    image_Icc_toNNReal_eq (fun s : ℝ≥0 ↦ W ((U ω).untopD 0 + s) ω) he]

private theorem csInf_const_add_image {α : Type*} {S : Set α} (hS : S.Nonempty) (c : ℝ)
    {g : α → ℝ} (hbdd : BddBelow (g '' S)) :
    sInf ((fun s ↦ c + g s) '' S) = c + sInf (g '' S) := by
  have hbdd' : BddBelow ((fun s ↦ c + g s) '' S) := by
    obtain ⟨m, hm⟩ := hbdd
    refine ⟨c + m, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    linarith [hm ⟨s, hs, rfl⟩]
  apply le_antisymm
  · have hle : sInf ((fun s ↦ c + g s) '' S) - c ≤ sInf (g '' S) := by
      refine le_csInf (hS.image g) ?_
      rintro _ ⟨s, hs, rfl⟩
      linarith [csInf_le hbdd' ⟨s, hs, rfl⟩]
    linarith
  · refine le_csInf (hS.image fun s ↦ c + g s) ?_
    rintro _ ⟨s, hs, rfl⟩
    linarith [csInf_le hbdd ⟨s, hs, rfl⟩]

/-- **Pathwise shift invariance of `brownianStageDrop`**: for linearly drifted Brownian motion
`W = driftedBrownian d σ B` with a continuous path at `ω`, the post-`U` drop equals the stage drop
from `0` of `driftedBrownian d σ (shiftedBrownian B U)`. -/
theorem brownianStageDrop_driftedBrownian_eq_shifted (d σ : ℝ) {B : ℝ≥0 → Ω → ℝ}
    (U : Ω → WithTop ℝ≥0) (E : Ω → ℝ) {ω : Ω} (hcont : Continuous (B · ω)) :
    brownianStageDrop (driftedBrownian d σ B) U E ω =
      brownianStageDrop (driftedBrownian d σ (shiftedBrownian B U)) 0 E ω := by
  set u : ℝ≥0 := (U ω).untopD 0
  set T : ℝ≥0 := Real.toNNReal (E ω)
  let g : ℝ≥0 → ℝ := fun s ↦ driftedBrownian d σ (shiftedBrownian B U) s ω
  have hsh_cont : Continuous (fun s ↦ shiftedBrownian B U s ω) := by
    have h1 : Continuous (fun s : ℝ≥0 ↦ B (s + u) ω - B u ω) :=
      (hcont.comp (continuous_id.add continuous_const)).sub continuous_const
    exact h1.congr fun s ↦ (shiftedBrownian_apply B U s ω).symm
  have hg_cont : Continuous g := continuous_driftedBrownian d σ hsh_cont
  have hshift (s : ℝ≥0) : driftedBrownian d σ B (u + s) ω =
      driftedBrownian d σ B u ω + g s := by
    simp only [g, driftedBrownian_apply, shiftedBrownian_apply, u, NNReal.coe_add, add_comm u s]
    ring
  have h0g : g 0 = 0 := by simp [g]
  rw [brownianStageDrop_apply, brownianStageDrop_zero]
  have hset : (fun s ↦ driftedBrownian d σ B (u + s) ω) '' Icc 0 T =
      (fun s ↦ driftedBrownian d σ B u ω + g s) '' Icc 0 T :=
    image_congr fun s _ ↦ hshift s
  change driftedBrownian d σ B u ω - sInf ((fun s ↦ driftedBrownian d σ B (u + s) ω) '' Icc 0 T) =
    g 0 - sInf (g '' Icc 0 T)
  rw [hset,
    csInf_const_add_image (nonempty_Icc.mpr zero_le) _ (isCompact_Icc.image hg_cont).bddBelow, h0g]
  ring

/-- **Pathwise shift invariance of `brownianStageRise`**: for linearly drifted Brownian motion
`W = driftedBrownian d σ B` with a continuous path at `ω`, the post-`U` rise equals the stage rise
from `0` of `driftedBrownian d σ (shiftedBrownian B U)`. -/
theorem brownianStageRise_driftedBrownian_eq_shifted (d σ : ℝ) {B : ℝ≥0 → Ω → ℝ}
    (U : Ω → WithTop ℝ≥0) (E : Ω → ℝ) {ω : Ω} (hcont : Continuous (B · ω)) :
    brownianStageRise (driftedBrownian d σ B) U E ω =
      brownianStageRise (driftedBrownian d σ (shiftedBrownian B U)) 0 E ω := by
  set u : ℝ≥0 := (U ω).untopD 0
  set T : ℝ≥0 := Real.toNNReal (E ω)
  let g : ℝ≥0 → ℝ := fun s ↦ driftedBrownian d σ (shiftedBrownian B U) s ω
  have hsh_cont : Continuous (fun s ↦ shiftedBrownian B U s ω) := by
    have h1 : Continuous (fun s : ℝ≥0 ↦ B (s + u) ω - B u ω) :=
      (hcont.comp (continuous_id.add continuous_const)).sub continuous_const
    exact h1.congr fun s ↦ (shiftedBrownian_apply B U s ω).symm
  have hg_cont : Continuous g := continuous_driftedBrownian d σ hsh_cont
  have hshift (s : ℝ≥0) : driftedBrownian d σ B (u + s) ω =
      driftedBrownian d σ B u ω + g s := by
    simp only [g, driftedBrownian_apply, shiftedBrownian_apply, u, NNReal.coe_add, add_comm u s]
    ring
  rw [brownianStageRise_apply, brownianStageRise_zero]
  have hset : (fun s ↦ driftedBrownian d σ B (u + s) ω) '' Icc 0 T =
      (fun s ↦ driftedBrownian d σ B u ω + g s) '' Icc 0 T :=
    image_congr fun s _ ↦ hshift s
  change driftedBrownian d σ B (u + T) ω -
      sInf ((fun s ↦ driftedBrownian d σ B (u + s) ω) '' Icc 0 T) =
    g T - sInf (g '' Icc 0 T)
  rw [hshift T, hset,
    csInf_const_add_image (nonempty_Icc.mpr zero_le) _ (isCompact_Icc.image hg_cont).bddBelow]
  ring

end StageFactors

section WienerHopfAtZero

private def ratDrifted (d σ : ℝ) (ρ : ℚ≥0 → ℝ) (q : ℚ≥0) : ℝ :=
  d * ((q : ℝ≥0) : ℝ) + σ * ρ q

private def ratRunMin (d σ : ℝ) (p : (ℚ≥0 → ℝ) × ℝ) : ℝ :=
  ⨅ q : ℚ≥0, if (q : ℝ≥0) ≤ Real.toNNReal p.2 then ratDrifted d σ p.1 q else ratDrifted d σ p.1 0

private def ratGridQ (n k : ℕ) : ℚ≥0 :=
  (k : ℚ≥0) / (n + 1 : ℚ≥0)

private def ratTermVal (d σ : ℝ) (p : (ℚ≥0 → ℝ) × ℝ) : ℝ :=
  liminf (fun n : ℕ ↦ ratDrifted d σ p.1 (ratGridQ n ⌊(Real.toNNReal p.2 : ℝ) * (n + 1 : ℝ)⌋₊))
    atTop

private def ratStageFactors (d σ : ℝ) (p : (ℚ≥0 → ℝ) × ℝ) : ℝ × ℝ :=
  (ratDrifted d σ p.1 0 - ratRunMin d σ p, ratTermVal d σ p - ratRunMin d σ p)

private theorem measurable_select_nat {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {idx : α → ℕ} (hidx : Measurable idx) {g : ℕ → α → β} (hg : ∀ k, Measurable (g k)) :
    Measurable (fun x ↦ g (idx x) x) := by
  intro s hs
  have heq : (fun x ↦ g (idx x) x) ⁻¹' s = ⋃ k : ℕ, idx ⁻¹' {k} ∩ g k ⁻¹' s := by
    ext x
    simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_singleton_iff]
    exact ⟨fun hx ↦ ⟨idx x, rfl, hx⟩, fun ⟨k, hk, hx⟩ ↦ hk ▸ hx⟩
  rw [heq]
  exact MeasurableSet.iUnion fun k ↦ (hidx (measurableSet_singleton k)).inter (hg k hs)

private theorem measurable_ratStageFactors (d σ : ℝ) : Measurable (ratStageFactors d σ) := by
  have hm_drifted (q : ℚ≥0) : Measurable (fun p : (ℚ≥0 → ℝ) × ℝ ↦ ratDrifted d σ p.1 q) := by
    have hq : Measurable (fun p : (ℚ≥0 → ℝ) × ℝ ↦ p.1 q) :=
      (measurable_pi_apply q).comp measurable_fst
    exact (hq.const_mul σ).const_add (d * ((q : ℝ≥0) : ℝ))
  have hm_min : Measurable (ratRunMin d σ) :=
    Measurable.iInf fun q ↦ Measurable.ite
      (measurableSet_le measurable_const (continuous_real_toNNReal.measurable.comp measurable_snd))
      (hm_drifted q) (hm_drifted 0)
  have hm_term : Measurable (ratTermVal d σ) := by
    refine Measurable.liminf fun n ↦ ?_
    have hidx : Measurable
        (fun p : (ℚ≥0 → ℝ) × ℝ ↦ ⌊(Real.toNNReal p.2 : ℝ) * (n + 1 : ℝ)⌋₊) :=
      (Monotone.measurable Nat.floor_mono).comp
        (((NNReal.continuous_coe.comp continuous_real_toNNReal).measurable.comp
          measurable_snd).mul_const _)
    exact measurable_select_nat hidx fun k ↦ hm_drifted (ratGridQ n k)
  exact ((hm_drifted 0).sub hm_min).prodMk (hm_term.sub hm_min)

private theorem ratStageFactors_eq_of_continuous {Ω : Type*} (d σ : ℝ) {B : ℝ≥0 → Ω → ℝ}
    (E : Ω → ℝ) {ω : Ω} (hcont : Continuous (B · ω)) :
    ratStageFactors d σ (fun q : ℚ≥0 ↦ B (q : ℝ≥0) ω, E ω) =
      (brownianStageDrop (driftedBrownian d σ B) 0 E ω,
       brownianStageRise (driftedBrownian d σ B) 0 E ω) := by
  let W := driftedBrownian d σ B
  have hW_cont : Continuous (W · ω) := continuous_driftedBrownian d σ hcont
  set T : ℝ≥0 := Real.toNNReal (E ω)
  let ρ : ℚ≥0 → ℝ := fun q ↦ B (q : ℝ≥0) ω
  have hdr (q : ℚ≥0) : ratDrifted d σ ρ q = W (q : ℝ≥0) ω := rfl
  have hmin : ratRunMin d σ (ρ, E ω) = sInf ((fun s : ℝ≥0 ↦ W s ω) '' Icc 0 T) := by
    dsimp only [ratRunMin]
    let g : ℚ≥0 → ℝ := fun q ↦ if (q : ℝ≥0) ≤ T then W (q : ℝ≥0) ω else W 0 ω
    have hg_eq : (fun q : ℚ≥0 ↦ if (q : ℝ≥0) ≤ T then ratDrifted d σ ρ q
        else ratDrifted d σ ρ 0) = g := by
      ext q
      by_cases hq : (q : ℝ≥0) ≤ T <;> simp [g, hq, hdr]
    rw [hg_eq]
    have hsub : range g ⊆ (fun s : ℝ≥0 ↦ W s ω) '' Icc 0 T := by
      rintro _ ⟨q, rfl⟩
      by_cases hq : (q : ℝ≥0) ≤ T
      · exact ⟨q, ⟨zero_le, hq⟩, by simp [g, hq]⟩
      · exact ⟨0, ⟨le_rfl, zero_le⟩, by simp [g, hq]⟩
    have hbdd_img : BddBelow ((fun s : ℝ≥0 ↦ W s ω) '' Icc 0 T) :=
      (isCompact_Icc.image hW_cont).bddBelow
    have hbdd_g : BddBelow (range g) := hbdd_img.mono hsub
    apply le_antisymm
    · refine le_csInf ((nonempty_Icc.mpr zero_le).image fun s ↦ W s ω) ?_
      rintro _ ⟨t, ⟨_, htT⟩, rfl⟩
      by_cases ht0 : t = 0
      · subst ht0
        exact (ciInf_le hbdd_g 0).trans_eq (by simp [g])
      · have ht_pos : (0 : ℝ) < (t : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht0)
        refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
        obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp (hW_cont.continuousAt (x := t)) ε hε
        obtain ⟨q, hq_lo, hq_hi⟩ := exists_rat_btwn (max_lt ht_pos (sub_lt_self (t : ℝ) hδ_pos))
        have hq0 : 0 ≤ q := by exact_mod_cast (le_max_left 0 ((t : ℝ) - δ)).trans_lt hq_lo |>.le
        let qnn : ℚ≥0 := ⟨q, hq0⟩
        have hqnn_coe : ((qnn : ℝ≥0) : ℝ) = (q : ℝ) := rfl
        have hqT : (qnn : ℝ≥0) ≤ T :=
          (NNReal.coe_le_coe.mp (hqnn_coe ▸ hq_hi.le)).trans htT
        have hdist : dist (qnn : ℝ≥0) t < δ := by
          rw [NNReal.dist_eq, abs_of_neg (by linarith [hqnn_coe]), neg_sub]
          linarith [le_max_right 0 ((t : ℝ) - δ), hqnn_coe]
        have hval : W (qnn : ℝ≥0) ω < W t ω + ε := by
          have := Real.dist_eq (W (qnn : ℝ≥0) ω) (W t ω) ▸ hδ hdist
          linarith [abs_lt.mp this]
        exact (ciInf_le hbdd_g qnn).trans_lt (by simpa [g, hqT] using hval)
    · exact csInf_le_csInf hbdd_img (range_nonempty g) hsub
  have hterm : ratTermVal d σ (ρ, E ω) = W T ω := by
    dsimp only [ratTermVal]
    let qn : ℕ → ℝ≥0 := fun n ↦ (ratGridQ n ⌊(T : ℝ) * (n + 1 : ℝ)⌋₊ : ℝ≥0)
    have hqn_coe (n : ℕ) : (qn n : ℝ) = (⌊(T : ℝ) * (n + 1 : ℝ)⌋₊ : ℝ) / (n + 1 : ℝ) := by
      simp [qn, ratGridQ]
    have hqn_lim : Tendsto qn atTop (𝓝 T) := by
      rw [← NNReal.tendsto_coe]
      have hlo : Tendsto (fun n : ℕ ↦ (T : ℝ) - ((n : ℝ) + 1)⁻¹) atTop (𝓝 (T : ℝ)) := by
        have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp
            (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
        simpa only [sub_zero] using (tendsto_const_nhds (x := (T : ℝ))).sub hinv
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo tendsto_const_nhds (fun n ↦ ?_)
        (fun n ↦ ?_)
      · rw [hqn_coe]
        have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have hlt := Nat.lt_floor_add_one ((T : ℝ) * (n + 1 : ℝ))
        rw [sub_le_iff_le_add, div_eq_mul_inv]
        have : (T : ℝ) = (T : ℝ) * (n + 1 : ℝ) * ((n : ℝ) + 1)⁻¹ := by
          field_simp [hn.ne']
        nlinarith [inv_pos.mpr hn]
      · rw [hqn_coe]
        have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        exact (div_le_iff₀ hn).mpr (Nat.floor_le (by positivity))
    have hW_lim : Tendsto (fun n : ℕ ↦ ratDrifted d σ ρ
        (ratGridQ n ⌊(T : ℝ) * (n + 1 : ℝ)⌋₊)) atTop (𝓝 (W T ω)) := by
      simp_rw [hdr]
      exact hW_cont.continuousAt.tendsto.comp hqn_lim
    exact hW_lim.liminf_eq
  rw [ratStageFactors, hmin, hterm, hdr 0, brownianStageDrop_zero, brownianStageRise_zero]
  simp [W, T]

private theorem hasLaw_expMeasure_of_nonneg_and_prob_gt {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {Z : α → ℝ} (hZ_meas : Measurable Z)
    (hZ_nn : ∀ x, 0 ≤ Z x) {c : ℝ} (hc : 0 < c)
    (htail : ∀ ⦃a : ℝ⦄, 0 < a → μ.real {x | a < Z x} = Real.exp (-c * a)) :
    HasLaw Z (expMeasure c) μ := by
  have : IsProbabilityMeasure (μ.map Z) :=
    (hasLaw_map hZ_meas.aemeasurable).isProbabilityMeasure_iff.mp inferInstance
  have : IsProbabilityMeasure (expMeasure c) := isProbabilityMeasure_expMeasure hc
  refine ⟨hZ_meas.aemeasurable, Measure.eq_of_cdf (μ.map Z) (expMeasure c) ?_⟩
  have hcdf_gt {a : ℝ} (ha : 0 < a) : cdf (μ.map Z) a = cdf (expMeasure c) a := by
    rw [cdf_eq_real, map_measureReal_apply hZ_meas measurableSet_Iic,
      cdf_expMeasure_eq hc, ite_eq_left_iff.mpr fun h ↦ absurd ha.le h]
    have hcompl : ({x | Z x ≤ a} : Set α)ᶜ = {x | a < Z x} := by
      ext x; simp [not_le]
    have hmeas_le : MeasurableSet {x : α | Z x ≤ a} := measurableSet_le hZ_meas measurable_const
    have hc_eq := measureReal_compl (μ := μ) hmeas_le
    rw [hcompl, probReal_univ, htail ha] at hc_eq
    have hexp : -(c * a) = -c * a := by ring
    change μ.real {x | Z x ≤ a} = 1 - Real.exp (-(c * a))
    rw [hexp]
    linarith
  ext a
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · rw [cdf_eq_real, map_measureReal_apply hZ_meas measurableSet_Iic,
      cdf_expMeasure_eq hc, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr ha)]
    have hempty : Z ⁻¹' Iic a = ∅ := by
      ext x
      simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_le]
      exact ha.trans_le (hZ_nn x)
    simp [hempty]
  · have hne : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
    have h1 : Tendsto (cdf (μ.map Z)) (𝓝[>] 0) (𝓝 (cdf (μ.map Z) 0)) :=
      ((cdf (μ.map Z)).right_continuous 0).mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
    have h2 : Tendsto (cdf (expMeasure c)) (𝓝[>] 0) (𝓝 (cdf (expMeasure c) 0)) :=
      ((cdf (expMeasure c)).right_continuous 0).mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
    refine tendsto_nhds_unique (h1.congr' ?_) h2
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact hcdf_gt hx
  · exact hcdf_gt ha

private theorem abs_mul_le_one {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) : |x * y| ≤ 1 := by
  rw [abs_mul]
  nlinarith [abs_nonneg x, abs_nonneg y]

private theorem hasLaw_prod_of_bounded_continuous_mul {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {D R : α → ℝ} {μ₁ μ₂ : Measure ℝ}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] (hD_meas : Measurable D)
    (hR_meas : Measurable R) (hD : HasLaw D μ₁ μ) (hR : HasLaw R μ₂ μ)
    (hmul : ∀ {u v : ℝ → ℝ}, Continuous u → Continuous v → (∀ x, |u x| ≤ 1) →
      (∀ y, |v y| ≤ 1) → ∫ p, u (D p) * v (R p) ∂μ = (∫ p, u (D p) ∂μ) * (∫ p, v (R p) ∂μ)) :
    HasLaw (fun p ↦ (D p, R p)) (μ₁.prod μ₂) μ := by
  have hmDR : Measurable (fun p ↦ (D p, R p)) := hD_meas.prodMk hR_meas
  have : IsProbabilityMeasure (μ.map (fun p ↦ (D p, R p))) :=
    (hasLaw_map hmDR.aemeasurable).isProbabilityMeasure_iff.mp inferInstance
  refine ⟨hmDR.aemeasurable, Measure.ext_of_charFunDual ?_⟩
  ext L
  rw [charFunDual_prod]
  set L₁ : StrongDual ℝ ℝ := L.comp (.inl ℝ ℝ ℝ)
  set L₂ : StrongDual ℝ ℝ := L.comp (.inr ℝ ℝ ℝ)
  have hL_decomp (x y : ℝ) : L (x, y) = L₁ x + L₂ y := by
    have hxy : ((x, y) : ℝ × ℝ) = ContinuousLinearMap.inl ℝ ℝ ℝ x +
        ContinuousLinearMap.inr ℝ ℝ ℝ y := by ext <;> simp
    rw [hxy, map_add]
    rfl
  rw [charFunDual_apply, integral_map hmDR.aemeasurable (by fun_prop),
    charFunDual_apply, charFunDual_apply,
    ← hD.integral_comp (f := fun x ↦ cexp ((L₁ x : ℂ) * Complex.I)) (by fun_prop),
    ← hR.integral_comp (f := fun y ↦ cexp ((L₂ y : ℂ) * Complex.I)) (by fun_prop)]
  let c₁ : ℝ → ℝ := fun x ↦ Real.cos (L₁ x)
  let s₁ : ℝ → ℝ := fun x ↦ Real.sin (L₁ x)
  let c₂ : ℝ → ℝ := fun y ↦ Real.cos (L₂ y)
  let s₂ : ℝ → ℝ := fun y ↦ Real.sin (L₂ y)
  have hc₁ : Continuous c₁ := Real.continuous_cos.comp L₁.continuous
  have hs₁ : Continuous s₁ := Real.continuous_sin.comp L₁.continuous
  have hc₂ : Continuous c₂ := Real.continuous_cos.comp L₂.continuous
  have hs₂ : Continuous s₂ := Real.continuous_sin.comp L₂.continuous
  have hbc₁ : ∀ x, |c₁ x| ≤ 1 := fun _ ↦ Real.abs_cos_le_one _
  have hbs₁ : ∀ x, |s₁ x| ≤ 1 := fun _ ↦ Real.abs_sin_le_one _
  have hbc₂ : ∀ y, |c₂ y| ≤ 1 := fun _ ↦ Real.abs_cos_le_one _
  have hbs₂ : ∀ y, |s₂ y| ≤ 1 := fun _ ↦ Real.abs_sin_le_one _
  have hint_bdd {g : α → ℝ} (hg : Measurable g) (hb : ∀ p, |g p| ≤ 1) :
      Integrable (fun p ↦ ((g p : ℝ) : ℂ)) μ :=
    Integrable.mono' (integrable_const (1 : ℝ))
      (Complex.continuous_ofReal.measurable.comp hg).aestronglyMeasurable
      (Eventually.of_forall fun p ↦ by rw [Complex.norm_real, Real.norm_eq_abs]; exact hb p)
  have h_euler1 (p : α) : cexp ((L₁ (D p) : ℂ) * Complex.I) =
      (c₁ (D p) : ℂ) + (s₁ (D p) : ℂ) * Complex.I := by
    rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  have h_euler2 (p : α) : cexp ((L₂ (R p) : ℂ) * Complex.I) =
      (c₂ (R p) : ℂ) + (s₂ (R p) : ℂ) * Complex.I := by
    rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  have h_euler12 (p : α) : cexp ((L (D p, R p) : ℂ) * Complex.I) =
      (((c₁ (D p) * c₂ (R p) : ℝ) : ℂ) - ((s₁ (D p) * s₂ (R p) : ℝ) : ℂ)) +
      (((c₁ (D p) * s₂ (R p) : ℝ) : ℂ) + ((s₁ (D p) * c₂ (R p) : ℝ) : ℂ)) * Complex.I := by
    rw [hL_decomp, Complex.ofReal_add, add_mul, Complex.exp_add, h_euler1, h_euler2]
    push_cast
    linear_combination (s₁ (D p) : ℂ) * (s₂ (R p) : ℂ) * Complex.I_sq
  have hi_cc := hint_bdd (g := fun p ↦ c₁ (D p) * c₂ (R p))
    ((hc₁.measurable.comp hD_meas).mul (hc₂.measurable.comp hR_meas))
    fun _ ↦ abs_mul_le_one (hbc₁ _) (hbc₂ _)
  have hi_ss := hint_bdd (g := fun p ↦ s₁ (D p) * s₂ (R p))
    ((hs₁.measurable.comp hD_meas).mul (hs₂.measurable.comp hR_meas))
    fun _ ↦ abs_mul_le_one (hbs₁ _) (hbs₂ _)
  have hi_cs := hint_bdd (g := fun p ↦ c₁ (D p) * s₂ (R p))
    ((hc₁.measurable.comp hD_meas).mul (hs₂.measurable.comp hR_meas))
    fun _ ↦ abs_mul_le_one (hbc₁ _) (hbs₂ _)
  have hi_sc := hint_bdd (g := fun p ↦ s₁ (D p) * c₂ (R p))
    ((hs₁.measurable.comp hD_meas).mul (hc₂.measurable.comp hR_meas))
    fun _ ↦ abs_mul_le_one (hbs₁ _) (hbc₂ _)
  have hi_c1 := hint_bdd (g := fun p ↦ c₁ (D p)) (hc₁.measurable.comp hD_meas) fun _ ↦ hbc₁ _
  have hi_s1 := hint_bdd (g := fun p ↦ s₁ (D p)) (hs₁.measurable.comp hD_meas) fun _ ↦ hbs₁ _
  have hi_c2 := hint_bdd (g := fun p ↦ c₂ (R p)) (hc₂.measurable.comp hR_meas) fun _ ↦ hbc₂ _
  have hi_s2 := hint_bdd (g := fun p ↦ s₂ (R p)) (hs₂.measurable.comp hR_meas) fun _ ↦ hbs₂ _
  have hre : Integrable (fun p ↦ ((c₁ (D p) * c₂ (R p) : ℝ) : ℂ) -
      ((s₁ (D p) * s₂ (R p) : ℝ) : ℂ)) μ := hi_cc.sub hi_ss
  have him : Integrable (fun p ↦ (((c₁ (D p) * s₂ (R p) : ℝ) : ℂ) +
      ((s₁ (D p) * c₂ (R p) : ℝ) : ℂ)) * Complex.I) μ := (hi_cs.add hi_sc).mul_const Complex.I
  change ∫ p, cexp ((L (D p, R p) : ℂ) * Complex.I) ∂μ =
    (∫ p, cexp ((L₁ (D p) : ℂ) * Complex.I) ∂μ) * (∫ p, cexp ((L₂ (R p) : ℂ) * Complex.I) ∂μ)
  simp_rw [h_euler12, h_euler1, h_euler2]
  rw [integral_add hre him, integral_sub hi_cc hi_ss, integral_mul_const, integral_add hi_cs hi_sc,
    integral_add hi_c1 (hi_s1.mul_const Complex.I),
    integral_add hi_c2 (hi_s2.mul_const Complex.I),
    integral_mul_const, integral_mul_const]
  have h_ofR {g : α → ℝ} : ∫ p, (g p : ℂ) ∂μ = Complex.ofReal (∫ p, g p ∂μ) := integral_ofReal
  simp only [h_ofR]
  rw [hmul hc₁ hc₂ hbc₁ hbc₂, hmul hs₁ hs₂ hbs₁ hbs₂,
    hmul hc₁ hs₂ hbc₁ hbs₂, hmul hs₁ hc₂ hbs₁ hbc₂]
  push_cast
  linear_combination
    Complex.ofReal (∫ p, s₁ (D p) ∂μ) * Complex.ofReal (∫ p, s₂ (R p) ∂μ) * Complex.I_sq.symm

private theorem sInf_driftedBrownian_eq_neg_sSup {Ω : Type*} (d σ : ℝ) (B : ℝ≥0 → Ω → ℝ)
    {e : ℝ} (he : 0 ≤ e) (ω : Ω) :
    sInf ((fun s : ℝ≥0 ↦ driftedBrownian d σ B s ω) '' Icc 0 (Real.toNNReal e)) =
      -sSup ((fun t : ℝ ↦ -driftedBrownianReal d σ B t ω) '' Icc 0 e) := by
  rw [image_Icc_toNNReal_eq _ he]
  have himg : (fun t : ℝ ↦ driftedBrownian d σ B (Real.toNNReal t) ω) '' Icc 0 e =
      -((fun t : ℝ ↦ -driftedBrownianReal d σ B t ω) '' Icc 0 e) := by
    ext z
    simp only [mem_image, mem_Icc, Set.mem_neg]
    constructor
    · rintro ⟨t, ⟨ht0, hte⟩, rfl⟩
      exact ⟨t, ⟨ht0, hte⟩, by
        simp [driftedBrownianReal_apply, driftedBrownian_apply, max_eq_left ht0,
          Real.coe_toNNReal t ht0]⟩
    · rintro ⟨t, ⟨ht0, hte⟩, hzt⟩
      refine ⟨t, ⟨ht0, hte⟩, ?_⟩
      have : -driftedBrownianReal d σ B t ω = -(driftedBrownian d σ B (Real.toNNReal t) ω) := by
        simp [driftedBrownianReal_apply, driftedBrownian_apply, max_eq_left ht0,
          Real.coe_toNNReal t ht0]
      linarith
  rw [himg, Real.sInf_neg]

private theorem expMeasure_prod_prob_gt_eq {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀}
    [IsProbabilityMeasure P₀] {r : ℝ} (hr : 0 < r) {Z : ℝ × Ω₀ → ℝ} (hZm : Measurable Z)
    (a : ℝ) :
    have : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
    ((expMeasure r).prod P₀).real {p | a < Z p} =
      ∫ e in Ioi (0 : ℝ), r * Real.exp (-r * e) * P₀.real {ω₀ | a < Z (e, ω₀)} := by
  intro _
  let Q : Measure (ℝ × Ω₀) := (expMeasure r).prod P₀
  let S : Set (ℝ × Ω₀) := {p | a < Z p}
  have hSm : MeasurableSet S := measurableSet_lt measurable_const hZm
  let ind : ℝ × Ω₀ → ℝ := S.indicator 1
  have hind_int : Integrable ind Q := Integrable.mono' (integrable_const (1 : ℝ))
    (measurable_const.indicator hSm).aestronglyMeasurable
    (Eventually.of_forall fun p ↦ by dsimp only [ind]; rw [Set.indicator_apply]; split_ifs <;> simp)
  rw [(integral_indicator_one hSm).symm, integral_prod _ hind_int]
  have hslice (e : ℝ) : ∫ ω₀, ind (e, ω₀) ∂P₀ = P₀.real {ω₀ | a < Z (e, ω₀)} := by
    have hSe : MeasurableSet {ω₀ : Ω₀ | a < Z (e, ω₀)} :=
      measurableSet_lt measurable_const (hZm.comp (measurable_const.prodMk measurable_id))
    simpa [ind, S, Set.indicator_apply] using integral_indicator_one (μ := P₀) hSe
  simp_rw [hslice]
  rw [TauCeti.Probability.integral_expMeasure_eq_integral_Ioi hr]
  refine setIntegral_congr_fun measurableSet_Ioi fun e _ ↦ ?_
  have hexp : -(r * e) = -r * e := by ring
  rw [smul_eq_mul, hexp]

private theorem hasLaw_wienerSpace_prod_expMeasure (d : ℝ) {σ r : ℝ} (hσ : σ ≠ 0) (hr : 0 < r) :
    HasLaw
      (fun p : ℝ × (ℕ → C(unitInterval, ℝ)) ↦
        ratStageFactors d σ (fun q : ℚ≥0 ↦ gluedWienerProcess (q : ℝ≥0) p.2, p.1))
      ((expMeasure (brownianWienerHopfOmega d σ r)).prod
       (expMeasure (brownianWienerHopfEta d σ r)))
      ((expMeasure r).prod stdWienerInfinitePi) := by
  let Ω₀ := ℕ → C(unitInterval, ℝ)
  let P₀ : Measure Ω₀ := stdWienerInfinitePi
  have : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  let Q : Measure (ℝ × Ω₀) := (expMeasure r).prod P₀
  let B₀ := gluedWienerProcess
  let L := driftedBrownianReal d σ B₀
  let Y : ℝ → Ω₀ → ℝ := fun t ω₀ ↦ -L t ω₀
  have hL : HasLaplaceExponent P₀ L (fun θ ↦ d * θ + (1 / 2) * σ ^ 2 * θ ^ 2) :=
    isBrownianReal_gluedWienerProcess.hasLaplaceExponent_driftedBrownianReal
      measurable_gluedWienerProcess continuous_gluedWienerProcess gluedWienerProcess_zero d σ
  have hY : HasLaplaceExponent P₀ Y (fun θ ↦ -d * θ + (1 / 2) * σ ^ 2 * θ ^ 2) :=
    isBrownianReal_gluedWienerProcess.hasLaplaceExponent_neg_driftedBrownianReal
      measurable_gluedWienerProcess continuous_gluedWienerProcess gluedWienerProcess_zero d σ
  let Φ₀ : ℝ × Ω₀ → ℝ × ℝ := fun p ↦ ratStageFactors d σ (fun q ↦ B₀ (q : ℝ≥0) p.2, p.1)
  have hΦ₀_meas : Measurable Φ₀ :=
    (measurable_ratStageFactors d σ).comp
      ((measurable_pi_iff.mpr fun q : ℚ≥0 ↦
        (measurable_gluedWienerProcess (q : ℝ≥0)).comp measurable_snd).prodMk measurable_fst)
  let D : ℝ × Ω₀ → ℝ := fun p ↦ (Φ₀ p).1
  let R : ℝ × Ω₀ → ℝ := fun p ↦ (Φ₀ p).2
  have hD_meas : Measurable D := measurable_fst.comp hΦ₀_meas
  have hR_meas : Measurable R := measurable_snd.comp hΦ₀_meas
  have hΦ₀_eq (e : ℝ) (ω₀ : Ω₀) : Φ₀ (e, ω₀) =
      (brownianStageDrop (driftedBrownian d σ B₀) 0 (fun _ ↦ e) ω₀,
       brownianStageRise (driftedBrownian d σ B₀) 0 (fun _ ↦ e) ω₀) :=
    ratStageFactors_eq_of_continuous d σ (fun _ ↦ e) (continuous_gluedWienerProcess ω₀)
  have hD_nn (p : ℝ × Ω₀) : 0 ≤ D p := by
    change 0 ≤ (Φ₀ (p.1, p.2)).1; rw [hΦ₀_eq]; dsimp only
    exact brownianStageDrop_nonneg
      (continuous_driftedBrownian d σ (continuous_gluedWienerProcess p.2))
  have hR_nn (p : ℝ × Ω₀) : 0 ≤ R p := by
    change 0 ≤ (Φ₀ (p.1, p.2)).2; rw [hΦ₀_eq]; dsimp only
    exact brownianStageRise_nonneg
      (continuous_driftedBrownian d σ (continuous_gluedWienerProcess p.2))
  have hD_pos {e : ℝ} (he : 0 ≤ e) (ω₀ : Ω₀) : D (e, ω₀) = sSup ((Y · ω₀) '' Icc 0 e) := by
    change (Φ₀ (e, ω₀)).1 = _
    rw [hΦ₀_eq]; dsimp only
    rw [brownianStageDrop_zero, sInf_driftedBrownian_eq_neg_sSup d σ B₀ he ω₀]
    simp [driftedBrownian_apply, B₀, gluedWienerProcess_zero, Y, L]
  have hR_pos {e : ℝ} (he : 0 ≤ e) (ω₀ : Ω₀) :
      R (e, ω₀) = -(Y e ω₀ - sSup ((Y · ω₀) '' Icc 0 e)) := by
    change (Φ₀ (e, ω₀)).2 = _
    rw [hΦ₀_eq]; dsimp only
    rw [brownianStageRise_zero, sInf_driftedBrownian_eq_neg_sSup d σ B₀ he ω₀]
    have hY_e : Y e ω₀ = -driftedBrownian d σ B₀ (Real.toNNReal e) ω₀ := by
      simp [Y, L, driftedBrownianReal_apply, driftedBrownian_apply, max_eq_left he,
        Real.coe_toNNReal e he]
    linarith
  set ω_r := brownianWienerHopfOmega d σ r
  set η_r := brownianWienerHopfEta d σ r
  have hω_pos : 0 < ω_r := brownianWienerHopfOmega_pos hσ hr
  have hη_pos : 0 < η_r := brownianWienerHopfEta_pos hσ hr
  have : IsProbabilityMeasure (expMeasure ω_r) := isProbabilityMeasure_expMeasure hω_pos
  have : IsProbabilityMeasure (expMeasure η_r) := isProbabilityMeasure_expMeasure hη_pos
  have hD_law : HasLaw D (expMeasure ω_r) Q := by
    refine hasLaw_expMeasure_of_nonneg_and_prob_gt hD_meas hD_nn hω_pos fun a ha ↦ ?_
    rw [expMeasure_prod_prob_gt_eq hr hD_meas a,
      show (∫ e in Ioi (0 : ℝ), r * Real.exp (-r * e) * P₀.real {ω₀ | a < D (e, ω₀)}) =
        ∫ e in Ioi (0 : ℝ), r * Real.exp (-r * e) *
          P₀.real {ω₀ | a < sSup ((Y · ω₀) '' Icc 0 e)} from
        setIntegral_congr_fun measurableSet_Ioi fun e he ↦ by simp_rw [hD_pos (mem_Ioi.mp he).le]]
    exact hY.integral_exp_neg_prob_sSup_gt_eq hr hω_pos (brownianWienerHopfOmega_quad hσ hr.le) ha
  have hR_law : HasLaw R (expMeasure η_r) Q := by
    refine hasLaw_expMeasure_of_nonneg_and_prob_gt hR_meas hR_nn hη_pos fun a ha ↦ ?_
    rw [expMeasure_prod_prob_gt_eq hr hR_meas a]
    have hcongr : ∫ e in Ioi (0 : ℝ), r * Real.exp (-r * e) * P₀.real {ω₀ | a < R (e, ω₀)} =
        ∫ e in Ioi (0 : ℝ), r * Real.exp (-r * e) *
          P₀.real {ω₀ | a < sSup ((L · ω₀) '' Icc 0 e)} := by
      refine setIntegral_congr_fun measurableSet_Ioi fun e he ↦ ?_
      have he0 : 0 ≤ e := (mem_Ioi.mp he).le
      have hid := (hY.isLevyProcess.identDistrib_sub_sSup_eq_sInf he0).comp measurable_neg
      have hneg_sInf (ω₀ : Ω₀) : -sInf ((Y · ω₀) '' Icc 0 e) = sSup ((L · ω₀) '' Icc 0 e) := by
        have himg : (Y · ω₀) '' Icc 0 e = -((L · ω₀) '' Icc 0 e) := by
          ext z; simp [Y, neg_eq_iff_eq_neg]
        rw [himg, Real.sInf_neg, neg_neg]
      have hm := hid.measure_mem_eq (s := Ioi a) measurableSet_Ioi
      have hprob_eq : P₀ {ω₀ | a < R (e, ω₀)} = P₀ {ω₀ | a < sSup ((L · ω₀) '' Icc 0 e)} := by
        convert hm using 2 <;>
        · ext ω₀
          simp only [Set.mem_ofPred_eq, mem_preimage, mem_Ioi, Function.comp_apply,
            hR_pos he0, hneg_sInf]
      exact congrArg (r * Real.exp (-r * e) * ·) (congrArg ENNReal.toReal hprob_eq)
    rw [hcongr]
    exact hL.integral_exp_neg_prob_sSup_gt_eq hr hη_pos (brownianWienerHopfEta_quad hσ hr.le) ha
  have hDR_prod : HasLaw (fun p ↦ (D p, R p)) ((expMeasure ω_r).prod (expMeasure η_r)) Q := by
    refine hasLaw_prod_of_bounded_continuous_mul hD_meas hR_meas hD_law hR_law ?_
    intro u v hu hv hbu hbv
    have hfub {G : ℝ × Ω₀ → ℝ} (hGm : Measurable G) (hGb : ∀ p, |G p| ≤ 1) :
        ∫ p, G p ∂Q = ∫ e in Ioi (0 : ℝ), r * Real.exp (-r * e) * ∫ ω₀, G (e, ω₀) ∂P₀ := by
      have hGi : Integrable G Q := Integrable.mono' (integrable_const (1 : ℝ))
        hGm.aestronglyMeasurable
        (Eventually.of_forall fun p ↦ by rw [Real.norm_eq_abs]; exact hGb p)
      rw [integral_prod _ hGi, TauCeti.Probability.integral_expMeasure_eq_integral_Ioi hr]
      refine setIntegral_congr_fun measurableSet_Ioi fun e _ ↦ ?_
      rw [smul_eq_mul, show -(r * e) = -r * e by ring]
    rw [hfub (G := fun p ↦ u (D p) * v (R p))
          ((hu.measurable.comp hD_meas).mul (hv.measurable.comp hR_meas))
          (fun _ ↦ abs_mul_le_one (hbu _) (hbv _)),
        hfub (G := fun p ↦ u (D p)) (hu.measurable.comp hD_meas) (fun _ ↦ hbu _),
        hfub (G := fun p ↦ v (R p)) (hv.measurable.comp hR_meas) (fun _ ↦ hbv _)]
    have hlhs :
        (∫ e in Ioi (0 : ℝ), r * Real.exp (-r * e) * ∫ ω₀, u (D (e, ω₀)) * v (R (e, ω₀)) ∂P₀) =
        ∫ e in Ioi (0 : ℝ), r * Real.exp (-r * e) *
          ∫ ω₀, u (sSup ((Y · ω₀) '' Icc 0 e)) *
            (v ∘ Neg.neg) (Y e ω₀ - sSup ((Y · ω₀) '' Icc 0 e)) ∂P₀ :=
      setIntegral_congr_fun measurableSet_Ioi fun e he ↦ by
        simp_rw [hD_pos (mem_Ioi.mp he).le, hR_pos (mem_Ioi.mp he).le, Function.comp_apply]
    rw [hlhs, hY.isLevyProcess.wienerHopf_bounded_factorization hr hu (hv.comp continuous_neg)
      ⟨1, hbu⟩ ⟨1, fun y ↦ hbv (-y)⟩]
    congr 1
    · exact setIntegral_congr_fun measurableSet_Ioi fun e he ↦ by
        simp_rw [hD_pos (mem_Ioi.mp he).le]
    · refine setIntegral_congr_fun measurableSet_Ioi fun e he ↦ congrArg _ ?_
      have he0 : 0 ≤ e := (mem_Ioi.mp he).le
      have hid := ((hY.isLevyProcess.identDistrib_sub_sSup_eq_sInf he0).comp
        (hv.comp continuous_neg).measurable).integral_eq
      simpa only [Function.comp_apply, hR_pos he0] using hid.symm
  exact hDR_prod

/-- **Wiener–Hopf factorization of drifted Brownian motion at time `0` (joint law)**: for any
standard Brownian motion `B` (`IsBrownianReal B P`), non-zero volatility `σ ≠ 0`, drift `d : ℝ`,
rate `r > 0`, and random horizon `E` with law `expMeasure r` independent of `B`, the downward drop
and terminal rise of `W = driftedBrownian d σ B` over `[0, E]` have joint law
`(expMeasure (brownianWienerHopfOmega d σ r)).prod (expMeasure (brownianWienerHopfEta d σ r))`. -/
theorem IsBrownianReal.hasLaw_brownianStageDrop_prod_rise {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (d : ℝ) {σ r : ℝ}
    (hσ : σ ≠ 0) (hr : 0 < r) {E : Ω → ℝ} (hE : HasLaw E (expMeasure r) P)
    (hindep : IndepFun (fun ω t ↦ B t ω) E P) :
    HasLaw
      (fun ω ↦ (brownianStageDrop (driftedBrownian d σ B) 0 E ω,
                brownianStageRise (driftedBrownian d σ B) 0 E ω))
      ((expMeasure (brownianWienerHopfOmega d σ r)).prod
       (expMeasure (brownianWienerHopfEta d σ r))) P := by
  have : IsProbabilityMeasure P := (hB.hasLaw_eval 0).isProbabilityMeasure
  have : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  let Ω₀ := ℕ → C(unitInterval, ℝ)
  let P₀ : Measure Ω₀ := stdWienerInfinitePi
  let R_path : Ω → (ℚ≥0 → ℝ) := fun ω q ↦ B (q : ℝ≥0) ω
  let R_wien : Ω₀ → (ℚ≥0 → ℝ) := fun ω₀ q ↦ gluedWienerProcess (q : ℝ≥0) ω₀
  have hR_path_ae : AEMeasurable R_path P :=
    aemeasurable_pi_iff.mpr fun q ↦ hB.aemeasurable (q : ℝ≥0)
  have hR_wien_m : Measurable R_wien :=
    measurable_pi_iff.mpr fun q ↦ measurable_gluedWienerProcess (q : ℝ≥0)
  have hR_law : HasLaw R_path (P₀.map R_wien) P :=
    ⟨hR_path_ae, hB.toIsPreBrownianReal.map_ratPath_eq isPreBrownianReal_gluedWienerProcess⟩
  have hproj_m : Measurable (fun (γ : ℝ≥0 → ℝ) (q : ℚ≥0) ↦ γ (q : ℝ≥0)) :=
    measurable_pi_iff.mpr fun q ↦ measurable_pi_apply (q : ℝ≥0)
  have hER_law : HasLaw (fun ω ↦ (E ω, R_path ω)) ((expMeasure r).prod (P₀.map R_wien)) P :=
    (hindep.comp hproj_m measurable_id).symm.hasLaw_prod hE hR_law
  let Q : Measure (ℝ × Ω₀) := (expMeasure r).prod P₀
  let pairQ : ℝ × Ω₀ → ℝ × (ℚ≥0 → ℝ) := fun p ↦ (p.1, R_wien p.2)
  have hpairQ_m : Measurable pairQ := measurable_fst.prodMk (hR_wien_m.comp measurable_snd)
  have hQ_pair : HasLaw pairQ ((expMeasure r).prod (P₀.map R_wien)) Q := by
    have hmp1 : MeasurePreserving Prod.fst Q (expMeasure r) := measurePreserving_fst
    have hmp2 : MeasurePreserving (R_wien ∘ Prod.snd) Q (P₀.map R_wien) :=
      ⟨hR_wien_m.comp measurable_snd, by
        rw [← Measure.map_map hR_wien_m measurable_snd]
        exact congrArg (Measure.map R_wien) Measure.snd_prod⟩
    have hind_id : IndepFun (Prod.fst : ℝ × Ω₀ → ℝ) (Prod.snd : ℝ × Ω₀ → Ω₀) Q :=
      (indepFun_iff_hasLaw_prodMk_prod hmp1.hasLaw measurePreserving_snd.hasLaw).mpr HasLaw.id
    exact (hind_id.comp measurable_id hR_wien_m).hasLaw_prod hmp1.hasLaw hmp2.hasLaw
  let Ψ : ℝ × (ℚ≥0 → ℝ) → ℝ × ℝ := fun x ↦ ratStageFactors d σ (x.2, x.1)
  have hΨ_m : Measurable Ψ :=
    (measurable_ratStageFactors d σ).comp (measurable_snd.prodMk measurable_fst)
  have hQ_Ψ : HasLaw (Ψ ∘ pairQ)
      ((expMeasure (brownianWienerHopfOmega d σ r)).prod
       (expMeasure (brownianWienerHopfEta d σ r))) Q :=
    hasLaw_wienerSpace_prod_expMeasure d hσ hr
  have hΨ_law_target : HasLaw Ψ
      ((expMeasure (brownianWienerHopfOmega d σ r)).prod
       (expMeasure (brownianWienerHopfEta d σ r)))
      ((expMeasure r).prod (P₀.map R_wien)) :=
    ⟨hΨ_m.aemeasurable, by rw [← hQ_pair.map_eq, Measure.map_map hΨ_m hpairQ_m, hQ_Ψ.map_eq]⟩
  refine (hΨ_law_target.comp hER_law).congr ?_
  filter_upwards [hB.cont] with ω hω
  exact (ratStageFactors_eq_of_continuous d σ E hω).symm

/-- Marginal exponential law `Exp(ω)` of `brownianStageDrop` at time `0`. -/
theorem IsBrownianReal.hasLaw_brownianStageDrop {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (d : ℝ) {σ r : ℝ}
    (hσ : σ ≠ 0) (hr : 0 < r) {E : Ω → ℝ} (hE : HasLaw E (expMeasure r) P)
    (hindep : IndepFun (fun ω t ↦ B t ω) E P) :
    HasLaw (brownianStageDrop (driftedBrownian d σ B) 0 E)
      (expMeasure (brownianWienerHopfOmega d σ r)) P := by
  have : IsProbabilityMeasure (expMeasure (brownianWienerHopfEta d σ r)) :=
    isProbabilityMeasure_expMeasure (brownianWienerHopfEta_pos hσ hr)
  exact measurePreserving_fst.comp_hasLaw
    (hB.hasLaw_brownianStageDrop_prod_rise d hσ hr hE hindep)

/-- Marginal exponential law `Exp(η)` of `brownianStageRise` at time `0`. -/
theorem IsBrownianReal.hasLaw_brownianStageRise {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (d : ℝ) {σ r : ℝ}
    (hσ : σ ≠ 0) (hr : 0 < r) {E : Ω → ℝ} (hE : HasLaw E (expMeasure r) P)
    (hindep : IndepFun (fun ω t ↦ B t ω) E P) :
    HasLaw (brownianStageRise (driftedBrownian d σ B) 0 E)
      (expMeasure (brownianWienerHopfEta d σ r)) P := by
  have : IsProbabilityMeasure (expMeasure (brownianWienerHopfOmega d σ r)) :=
    isProbabilityMeasure_expMeasure (brownianWienerHopfOmega_pos hσ hr)
  have : IsProbabilityMeasure (expMeasure (brownianWienerHopfEta d σ r)) :=
    isProbabilityMeasure_expMeasure (brownianWienerHopfEta_pos hσ hr)
  exact measurePreserving_snd.comp_hasLaw
    (hB.hasLaw_brownianStageDrop_prod_rise d hσ hr hE hindep)

/-- Independence of `brownianStageDrop` and `brownianStageRise` at time `0`. -/
theorem IsBrownianReal.indepFun_brownianStageDrop_rise {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (d : ℝ) {σ r : ℝ}
    (hσ : σ ≠ 0) (hr : 0 < r) {E : Ω → ℝ} (hE : HasLaw E (expMeasure r) P)
    (hindep : IndepFun (fun ω t ↦ B t ω) E P) :
    IndepFun (brownianStageDrop (driftedBrownian d σ B) 0 E)
      (brownianStageRise (driftedBrownian d σ B) 0 E) P := by
  have : IsProbabilityMeasure P := (hB.hasLaw_eval 0).isProbabilityMeasure
  exact (indepFun_iff_hasLaw_prodMk_prod
    (hB.hasLaw_brownianStageDrop d hσ hr hE hindep)
    (hB.hasLaw_brownianStageRise d hσ hr hE hindep)).mpr
      (hB.hasLaw_brownianStageDrop_prod_rise d hσ hr hE hindep)

end WienerHopfAtZero

end ProbabilityTheory

/-! ### 4. Stopping-Time Wiener–Hopf Factorization via Strong Markov -/

namespace TauCeti.Probability.IsFilteredPreBrownianReal

open Filter MeasureTheory ProbabilityTheory Set

private theorem indep_sup_left_of_indep_of_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {m₁ m₂ m₃ 𝒢 : MeasurableSpace Ω}
    (h𝒢 : 𝒢 ≤ mΩ) (hm₂ : m₂ ≤ mΩ) (hm₁𝒢 : m₁ ≤ 𝒢) (hm₃𝒢 : m₃ ≤ 𝒢)
    (h13 : Indep m₁ m₃ P) (h𝒢2 : Indep 𝒢 m₂ P) :
    Indep (m₁ ⊔ m₂) m₃ P := by
  let p₁ : Set (Set Ω) := {s | ∃ A B, MeasurableSet[m₁] A ∧ MeasurableSet[m₂] B ∧ s = A ∩ B}
  let p₃ : Set (Set Ω) := {C | MeasurableSet[m₃] C}
  have hp₁_pi : IsPiSystem p₁ := by
    rintro _ ⟨A₁, B₁, hA₁, hB₁, rfl⟩ _ ⟨A₂, B₂, hA₂, hB₂, rfl⟩ _
    refine ⟨@MeasurableSet.inter Ω m₁ _ _ hA₁ hA₂ |> fun _ ↦ A₁ ∩ A₂, B₁ ∩ B₂,
      @MeasurableSet.inter Ω m₁ _ _ hA₁ hA₂, @MeasurableSet.inter Ω m₂ _ _ hB₁ hB₂, ?_⟩
    ext ω; simp [and_assoc, and_left_comm]
  have hp₃_pi : IsPiSystem p₃ := fun _ h₁ _ h₂ _ ↦ @MeasurableSet.inter Ω m₃ _ _ h₁ h₂
  have hp₁_gen : m₁ ⊔ m₂ = MeasurableSpace.generateFrom p₁ := by
    apply le_antisymm
    · refine sup_le (fun A hA ↦ ?_) (fun B hB ↦ ?_)
      · exact MeasurableSpace.measurableSet_generateFrom
          ⟨A, univ, hA, @MeasurableSet.univ Ω m₂, (inter_univ A).symm⟩
      · exact MeasurableSpace.measurableSet_generateFrom
          ⟨univ, B, @MeasurableSet.univ Ω m₁, hB, (univ_inter B).symm⟩
    · refine MeasurableSpace.generateFrom_le ?_
      rintro _ ⟨A, B, hA, hB, rfl⟩
      exact @MeasurableSet.inter Ω (m₁ ⊔ m₂) _ _
        (le_sup_left (a := m₁) (b := m₂) A hA)
        (le_sup_right (a := m₁) (b := m₂) B hB)
  have hp₃_gen : m₃ = MeasurableSpace.generateFrom p₃ :=
    (@MeasurableSpace.generateFrom_measurableSet Ω m₃).symm
  refine IndepSets.indep (sup_le (hm₁𝒢.trans h𝒢) hm₂) (hm₃𝒢.trans h𝒢)
    hp₁_pi hp₃_pi hp₁_gen hp₃_gen ?_
  rw [IndepSets_iff]
  rintro _ C ⟨A, B, hA, hB, rfl⟩ hC
  have hAC_𝒢 : MeasurableSet[𝒢] (A ∩ C) :=
    @MeasurableSet.inter Ω 𝒢 _ _ (hm₁𝒢 A hA) (hm₃𝒢 C hC)
  have hA_𝒢 : MeasurableSet[𝒢] A := hm₁𝒢 A hA
  have h1 : P (A ∩ B ∩ C) = P ((A ∩ C) ∩ B) := by
    congr 1; ext ω; simp [and_assoc, and_comm]
  rw [h1, (Indep_iff _ _ _).mp h𝒢2 (A ∩ C) B hAC_𝒢 hB,
    (Indep_iff _ _ _).mp h13 A C hA hC,
    mul_right_comm, ← (Indep_iff _ _ _).mp h𝒢2 A B hA_𝒢 hB]

/-- **Stopping-time Wiener–Hopf factorization for filtered Brownian motion**: if `B` is a
filtered pre-Brownian motion with continuous sample paths, `U` is an almost-surely finite
`ℱ`-stopping time, `σ ≠ 0`, `r > 0`, and `E` is a measurable `Exp(r)` horizon independent of the
filtration `⨆ t, ℱ t`, then `(brownianStageDrop W U E, brownianStageRise W U E)` for
`W = driftedBrownian d σ B` has joint law
`(expMeasure (brownianWienerHopfOmega d σ r)).prod (expMeasure (brownianWienerHopfEta d σ r))`
and is jointly independent of the stopped σ-algebra `hU.measurableSpace`. -/
theorem hasLaw_and_indep_brownianStageDrop_prod_rise {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredPreBrownianReal ℱ B P) (hcont : ∀ ω, Continuous (B · ω))
    {U : Ω → WithTop ℝ≥0} (hU : IsStoppingTime ℱ U) (hU_fin : ∀ᵐ ω ∂P, U ω ≠ ⊤)
    (d : ℝ) {σ r : ℝ} (hσ : σ ≠ 0) (hr : 0 < r) {E : Ω → ℝ} (hE_meas : Measurable E)
    (hE : HasLaw E (expMeasure r) P)
    (hindep : Indep (⨆ t, ℱ t) (MeasurableSpace.comap E inferInstance) P) :
    HasLaw
      (fun ω ↦ (brownianStageDrop (driftedBrownian d σ B) U E ω,
                brownianStageRise (driftedBrownian d σ B) U E ω))
      ((expMeasure (brownianWienerHopfOmega d σ r)).prod
       (expMeasure (brownianWienerHopfEta d σ r))) P ∧
    Indep
      (MeasurableSpace.comap
        (fun ω ↦ (brownianStageDrop (driftedBrownian d σ B) U E ω,
                  brownianStageRise (driftedBrownian d σ B) U E ω)) inferInstance)
      hU.measurableSpace P := by
  have : IsProbabilityMeasure P := (hB.hasLaw_eval 0).isProbabilityMeasure
  let B' := shiftedBrownian B U
  have hB'_bm : IsBrownianReal B' P :=
    hB.isBrownianReal_shiftedBrownian (Eventually.of_forall hcont) hU hU_fin
  have hB'_indep_U : Indep (MeasurableSpace.comap (fun ω t ↦ B' t ω) inferInstance)
      hU.measurableSpace P :=
    hB.indep_shiftedBrownian_stoppedMeasurableSpace hcont hU hU_fin
  let ℱ_top : Filtration ℝ≥0 (⨆ t, ℱ t) := ⟨ℱ, ℱ.mono', le_iSup ℱ⟩
  have hB_meas_top : ∀ s, Measurable[⨆ t, ℱ t] (B s) :=
    fun s ↦ (hB.adapted s).mono (le_iSup ℱ s) le_rfl
  have hB'_meas_top : ∀ s, Measurable[⨆ t, ℱ t] (B' s) :=
    fun s ↦ measurable_shiftedBrownian (mΩ := ⨆ t, ℱ t) (ℱ := ℱ_top) hB_meas_top hcont hU s
  have hmB'_le : MeasurableSpace.comap (fun ω s ↦ B' s ω) inferInstance ≤ ⨆ t, ℱ t :=
    (@measurable_pi_iff Ω ℝ≥0 (fun _ ↦ ℝ) (⨆ t, ℱ t) _ _).mpr hB'_meas_top |>.comap_le
  have hindep_B'_E : IndepFun (fun ω s ↦ B' s ω) E P := by
    rw [IndepFun_iff_Indep]
    exact indep_of_indep_of_le_left hindep hmB'_le
  have hshift_eq : (fun ω ↦ (brownianStageDrop (driftedBrownian d σ B) U E ω,
        brownianStageRise (driftedBrownian d σ B) U E ω)) =
      (fun ω ↦ (brownianStageDrop (driftedBrownian d σ B') 0 E ω,
        brownianStageRise (driftedBrownian d σ B') 0 E ω)) := by
    ext ω <;>
    · dsimp only [B']
      first
      | exact brownianStageDrop_driftedBrownian_eq_shifted d σ U E (hcont ω)
      | exact brownianStageRise_driftedBrownian_eq_shifted d σ U E (hcont ω)
  have hlaw : HasLaw
      (fun ω ↦ (brownianStageDrop (driftedBrownian d σ B) U E ω,
                brownianStageRise (driftedBrownian d σ B) U E ω))
      ((expMeasure (brownianWienerHopfOmega d σ r)).prod
       (expMeasure (brownianWienerHopfEta d σ r))) P := by
    rw [hshift_eq]
    exact hB'_bm.hasLaw_brownianStageDrop_prod_rise d hσ hr hE hindep_B'_E
  refine ⟨hlaw, ?_⟩
  have hsup_indep : Indep
      (MeasurableSpace.comap (fun ω s ↦ B' s ω) inferInstance ⊔
       MeasurableSpace.comap E inferInstance)
      hU.measurableSpace P :=
    indep_sup_left_of_indep_of_le (iSup_le ℱ.le) hE_meas.comap_le hmB'_le
      hU.measurableSpace_le' hB'_indep_U hindep
  have hB'_cont (ω : Ω) : Continuous (B' · ω) := by
    have h1 : Continuous (fun s : ℝ≥0 ↦ B (s + (U ω).untopD 0) ω - B ((U ω).untopD 0) ω) :=
      ((hcont ω).comp (continuous_id.add continuous_const)).sub continuous_const
    exact h1.congr fun s ↦ (shiftedBrownian_apply B U s ω).symm
  have hpair_eq : (fun ω ↦ (brownianStageDrop (driftedBrownian d σ B) U E ω,
        brownianStageRise (driftedBrownian d σ B) U E ω)) =
      (ProbabilityTheory.ratStageFactors d σ) ∘
        (fun ω ↦ (fun q : ℚ≥0 ↦ B' (q : ℝ≥0) ω, E ω)) := by
    rw [hshift_eq]
    exact funext fun ω ↦
      (ProbabilityTheory.ratStageFactors_eq_of_continuous d σ E (hB'_cont ω)).symm
  have hcomap_le :
      MeasurableSpace.comap
        (fun ω ↦ (brownianStageDrop (driftedBrownian d σ B) U E ω,
                  brownianStageRise (driftedBrownian d σ B) U E ω)) inferInstance ≤
        MeasurableSpace.comap (fun ω s ↦ B' s ω) inferInstance ⊔
          MeasurableSpace.comap E inferInstance := by
    rw [hpair_eq, ← MeasurableSpace.comap_comp]
    refine (MeasurableSpace.comap_mono
      (ProbabilityTheory.measurable_ratStageFactors d σ).comap_le).trans ?_
    let m_sup := MeasurableSpace.comap (fun ω s ↦ B' s ω) inferInstance ⊔
      MeasurableSpace.comap E inferInstance
    have hm1 : Measurable[m_sup] (fun ω (q : ℚ≥0) ↦ B' (q : ℝ≥0) ω) := by
      have hproj : Measurable (fun (γ : ℝ≥0 → ℝ) (q : ℚ≥0) ↦ γ (q : ℝ≥0)) :=
        measurable_pi_iff.mpr fun q ↦ measurable_pi_apply (q : ℝ≥0)
      have hb' : Measurable[m_sup] (fun ω s ↦ B' s ω) :=
        (Measurable.of_comap_le le_rfl).mono le_sup_left le_rfl
      exact hproj.comp hb'
    have hm2 : Measurable[m_sup] E :=
      (Measurable.of_comap_le le_rfl).mono le_sup_right le_rfl
    exact (hm1.prodMk hm2).comap_le
  exact indep_of_indep_of_le_left hsup_indep hcomap_le

/-- Marginal exponential law `Exp(ω)` of `brownianStageDrop` at stopping time `U`. -/
theorem hasLaw_brownianStageDrop {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredPreBrownianReal ℱ B P) (hcont : ∀ ω, Continuous (B · ω))
    {U : Ω → WithTop ℝ≥0} (hU : IsStoppingTime ℱ U) (hU_fin : ∀ᵐ ω ∂P, U ω ≠ ⊤)
    (d : ℝ) {σ r : ℝ} (hσ : σ ≠ 0) (hr : 0 < r) {E : Ω → ℝ} (hE_meas : Measurable E)
    (hE : HasLaw E (expMeasure r) P)
    (hindep : Indep (⨆ t, ℱ t) (MeasurableSpace.comap E inferInstance) P) :
    HasLaw (brownianStageDrop (driftedBrownian d σ B) U E)
      (expMeasure (brownianWienerHopfOmega d σ r)) P := by
  have : IsProbabilityMeasure (expMeasure (brownianWienerHopfEta d σ r)) :=
    isProbabilityMeasure_expMeasure (brownianWienerHopfEta_pos hσ hr)
  exact measurePreserving_fst.comp_hasLaw
    (hB.hasLaw_and_indep_brownianStageDrop_prod_rise hcont hU hU_fin d hσ hr hE_meas hE hindep).1

/-- Marginal exponential law `Exp(η)` of `brownianStageRise` at stopping time `U`. -/
theorem hasLaw_brownianStageRise {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredPreBrownianReal ℱ B P) (hcont : ∀ ω, Continuous (B · ω))
    {U : Ω → WithTop ℝ≥0} (hU : IsStoppingTime ℱ U) (hU_fin : ∀ᵐ ω ∂P, U ω ≠ ⊤)
    (d : ℝ) {σ r : ℝ} (hσ : σ ≠ 0) (hr : 0 < r) {E : Ω → ℝ} (hE_meas : Measurable E)
    (hE : HasLaw E (expMeasure r) P)
    (hindep : Indep (⨆ t, ℱ t) (MeasurableSpace.comap E inferInstance) P) :
    HasLaw (brownianStageRise (driftedBrownian d σ B) U E)
      (expMeasure (brownianWienerHopfEta d σ r)) P := by
  have : IsProbabilityMeasure (expMeasure (brownianWienerHopfOmega d σ r)) :=
    isProbabilityMeasure_expMeasure (brownianWienerHopfOmega_pos hσ hr)
  have : IsProbabilityMeasure (expMeasure (brownianWienerHopfEta d σ r)) :=
    isProbabilityMeasure_expMeasure (brownianWienerHopfEta_pos hσ hr)
  exact measurePreserving_snd.comp_hasLaw
    (hB.hasLaw_and_indep_brownianStageDrop_prod_rise hcont hU hU_fin d hσ hr hE_meas hE hindep).1

/-- Mutual independence of `brownianStageDrop` and `brownianStageRise` at stopping time `U`. -/
theorem indepFun_brownianStageDrop_rise {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredPreBrownianReal ℱ B P) (hcont : ∀ ω, Continuous (B · ω))
    {U : Ω → WithTop ℝ≥0} (hU : IsStoppingTime ℱ U) (hU_fin : ∀ᵐ ω ∂P, U ω ≠ ⊤)
    (d : ℝ) {σ r : ℝ} (hσ : σ ≠ 0) (hr : 0 < r) {E : Ω → ℝ} (hE_meas : Measurable E)
    (hE : HasLaw E (expMeasure r) P)
    (hindep : Indep (⨆ t, ℱ t) (MeasurableSpace.comap E inferInstance) P) :
    IndepFun (brownianStageDrop (driftedBrownian d σ B) U E)
      (brownianStageRise (driftedBrownian d σ B) U E) P := by
  have : IsProbabilityMeasure P := (hB.hasLaw_eval 0).isProbabilityMeasure
  exact (indepFun_iff_hasLaw_prodMk_prod
    (hB.hasLaw_brownianStageDrop hcont hU hU_fin d hσ hr hE_meas hE hindep)
    (hB.hasLaw_brownianStageRise hcont hU hU_fin d hσ hr hE_meas hE hindep)).mpr
      (hB.hasLaw_and_indep_brownianStageDrop_prod_rise hcont hU hU_fin d hσ hr hE_meas hE hindep).1

end TauCeti.Probability.IsFilteredPreBrownianReal

namespace ProbabilityTheory

/-- **Natural-filtration stopping-time Wiener–Hopf factorization**: if `B` is a Brownian motion
with measurable coordinates and continuous paths, `U` is an almost-surely finite stopping time of
`Filtration.natural B`, and `E ~ Exp(r)` is measurable and independent of the process `B`, then
`(brownianStageDrop W U E, brownianStageRise W U E)` has law `Exp(ω) × Exp(η)` and is independent
of `hU.measurableSpace`. -/
theorem IsBrownianReal.hasLaw_and_indep_brownianStageDrop_prod_rise_natural
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (hmeas : ∀ t, Measurable (B t))
    (hcont : ∀ ω, Continuous (B · ω))
    {U : Ω → WithTop ℝ≥0}
    (hU : IsStoppingTime (Filtration.natural B fun t ↦ (hmeas t).stronglyMeasurable) U)
    (hU_fin : ∀ᵐ ω ∂P, U ω ≠ ⊤) (d : ℝ) {σ r : ℝ} (hσ : σ ≠ 0) (hr : 0 < r)
    {E : Ω → ℝ} (hE_meas : Measurable E) (hE : HasLaw E (expMeasure r) P)
    (hindep : IndepFun (fun ω t ↦ B t ω) E P) :
    HasLaw
      (fun ω ↦ (brownianStageDrop (driftedBrownian d σ B) U E ω,
                brownianStageRise (driftedBrownian d σ B) U E ω))
      ((expMeasure (brownianWienerHopfOmega d σ r)).prod
       (expMeasure (brownianWienerHopfEta d σ r))) P ∧
    Indep
      (MeasurableSpace.comap
        (fun ω ↦ (brownianStageDrop (driftedBrownian d σ B) U E ω,
                  brownianStageRise (driftedBrownian d σ B) U E ω)) inferInstance)
      hU.measurableSpace P := by
  let hsm : ∀ t, StronglyMeasurable (B t) := fun t ↦ (hmeas t).stronglyMeasurable
  have hfilt : TauCeti.Probability.IsFilteredPreBrownianReal (Filtration.natural B hsm) B P :=
    hB.toIsPreBrownianReal.isFilteredPreBrownianReal_natural hsm
  have hle : (⨆ t, Filtration.natural B hsm t) ≤
      MeasurableSpace.comap (fun ω t ↦ B t ω) inferInstance := by
    refine iSup_le fun t ↦ ?_
    rw [Filtration.natural_eq_comap]
    have hcomp : (fun ω (j : Set.Iic t) ↦ B j ω) =
        (fun (γ : ℝ≥0 → ℝ) (j : Set.Iic t) ↦ γ j) ∘ (fun ω u ↦ B u ω) := rfl
    rw [hcomp, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono
      (measurable_pi_iff.mpr fun j : Set.Iic t ↦ measurable_pi_apply j.val).comap_le
  exact hfilt.hasLaw_and_indep_brownianStageDrop_prod_rise hcont hU hU_fin d hσ hr hE_meas hE
    (indep_of_indep_of_le_left (IndepFun_iff_Indep _ _ _ |>.mp hindep) hle)

/-! ### 5. Concrete Wiener-Space Witness and Zero-Volatility Sharpness -/

section Witnesses

/-- **Domain-authentic Wiener–Hopf witness at a first-passage stopping time**: on the product
space `stdWienerInfinitePi.prod (expMeasure 1)` with `B_t(ω, e) = gluedWienerProcess t ω`,
first-passage stopping time `U = levelPassageTime B 1`, and independent exponential horizon
`E(ω, e) = e` (`d = 0`, `σ = 1`, `r = 1`), the rates equal `√2` and `(Drop, Rise)` has joint law
`(expMeasure √2).prod (expMeasure √2)` independent of the stopped σ-algebra `hU.measurableSpace`. -/
theorem exists_gluedWiener_wienerHopf_witness :
    let Ω := (ℕ → C(unitInterval, ℝ)) × ℝ
    let P : Measure Ω := stdWienerInfinitePi.prod (expMeasure 1)
    let B : ℝ≥0 → Ω → ℝ := fun t p ↦ gluedWienerProcess t p.1
    let hsm : ∀ t, StronglyMeasurable (B t) :=
      fun t ↦ ((measurable_gluedWienerProcess t).comp measurable_fst).stronglyMeasurable
    let ℱ := Filtration.natural B hsm
    let U : Ω → WithTop ℝ≥0 := levelPassageTime B 1
    let E : Ω → ℝ := Prod.snd
    brownianWienerHopfOmega 0 1 1 = Real.sqrt 2 ∧
      brownianWienerHopfEta 0 1 1 = Real.sqrt 2 ∧
      ∃ hU : IsStoppingTime ℱ U,
        HasLaw (fun p ↦ (brownianStageDrop B U E p, brownianStageRise B U E p))
          ((expMeasure (Real.sqrt 2)).prod (expMeasure (Real.sqrt 2))) P ∧
        Indep (MeasurableSpace.comap
          (fun p ↦ (brownianStageDrop B U E p, brownianStageRise B U E p)) inferInstance)
          hU.measurableSpace P := by
  intro Ω P B hsm ℱ U E
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hω : brownianWienerHopfOmega 0 1 1 = Real.sqrt 2 := by simp
  have hη : brownianWienerHopfEta 0 1 1 = Real.sqrt 2 := by simp
  have hmp1 : MeasurePreserving (Prod.fst : Ω → ℕ → C(unitInterval, ℝ)) P stdWienerInfinitePi :=
    measurePreserving_fst
  have hmp2 : MeasurePreserving E P (expMeasure 1) := measurePreserving_snd
  have hB_pre : IsPreBrownianReal B P := by
    refine ⟨fun J ↦ ?_⟩
    have hcomp : (fun p : Ω ↦ J.restrict (B · p)) =
        (fun ω ↦ J.restrict (gluedWienerProcess · ω)) ∘ Prod.fst := rfl
    rw [hcomp]
    exact (isPreBrownianReal_gluedWienerProcess.hasLaw J).comp hmp1.hasLaw
  have hB_cont : ∀ p : Ω, Continuous (B · p) :=
    fun p ↦ continuous_gluedWienerProcess p.1
  have hB_zero : ∀ p : Ω, B 0 p = 0 :=
    fun p ↦ gluedWienerProcess_zero p.1
  have hB_meas : ∀ t, Measurable (B t) :=
    fun t ↦ (measurable_gluedWienerProcess t).comp measurable_fst
  have hB_bm : IsBrownianReal B P := ⟨hB_pre, Eventually.of_forall hB_cont⟩
  have hfilt : TauCeti.Probability.IsFilteredPreBrownianReal ℱ B P :=
    hB_pre.isFilteredPreBrownianReal_natural hsm
  have hU : IsStoppingTime ℱ U :=
    isStoppingTime_levelPassageTime hfilt.adapted hB_cont 1
  have hU_meas : Measurable U :=
    measurable_levelPassageTime hB_meas hB_cont 1
  have hU_fin : ∀ᵐ p ∂P, U p ≠ ⊤ := by
    have hprob1 : P {p | levelPassageTime (driftedBrownian 0 1 B) 1 p < ⊤} = 1 :=
      hfilt.prob_levelPassageTime_driftedBrownian_lt_top hB_cont hB_zero le_rfl one_pos
    rw [driftedBrownian_zero_one] at hprob1
    have hae : ∀ᵐ p ∂P, U p < ⊤ :=
      ae_iff.mpr ((prob_compl_eq_zero_iff (measurableSet_lt hU_meas measurable_const)).mpr hprob1)
    exact hae.mono fun _ h ↦ h.ne
  have hind_id : IndepFun (Prod.fst : Ω → ℕ → C(unitInterval, ℝ)) E P :=
    (indepFun_iff_hasLaw_prodMk_prod hmp1.hasLaw hmp2.hasLaw).mpr HasLaw.id
  have hindep : IndepFun (fun p t ↦ B t p) E P :=
    hind_id.comp (measurable_pi_iff.mpr fun t ↦ measurable_gluedWienerProcess t) measurable_id
  have hmain := hB_bm.hasLaw_and_indep_brownianStageDrop_prod_rise_natural hB_meas hB_cont hU
    hU_fin 0 one_ne_zero one_pos measurable_snd hmp2.hasLaw hindep
  rw [driftedBrownian_zero_one, hω, hη] at hmain
  exact ⟨hω, hη, hU, hmain.1, hmain.2⟩

/-- **Zero-volatility degeneration (`σ = 0`)**: for deterministic nonnegative drift `d ≥ 0` and
zero volatility `σ = 0`, the stage drop `brownianStageDrop (driftedBrownian d 0 B) U E` vanishes
identically at every sample point. -/
theorem brownianStageDrop_zero_volatility_eq_zero {Ω : Type*} {d : ℝ} (hd : 0 ≤ d)
    (B : ℝ≥0 → Ω → ℝ) (U : Ω → WithTop ℝ≥0) (E : Ω → ℝ) (ω : Ω) :
    brownianStageDrop (driftedBrownian d 0 B) U E ω = 0 := by
  rw [brownianStageDrop_apply]
  set u : ℝ≥0 := (U ω).untopD 0
  set T : ℝ≥0 := Real.toNNReal (E ω)
  have hmin : sInf ((fun s : ℝ≥0 ↦ driftedBrownian d 0 B (u + s) ω) '' Icc 0 T) =
      driftedBrownian d 0 B u ω := by
    apply le_antisymm
    · refine csInf_le ⟨driftedBrownian d 0 B u ω, ?_⟩ ⟨0, ⟨le_rfl, zero_le⟩, by simp⟩
      rintro _ ⟨s, ⟨_, _⟩, rfl⟩
      simp only [driftedBrownian_apply, zero_mul, add_zero, NNReal.coe_add]
      nlinarith [NNReal.coe_nonneg s]
    · refine le_csInf ((nonempty_Icc.mpr zero_le).image _) ?_
      rintro _ ⟨s, ⟨_, _⟩, rfl⟩
      simp only [driftedBrownian_apply, zero_mul, add_zero, NNReal.coe_add]
      nlinarith [NNReal.coe_nonneg s]
  rw [hmin, sub_self]

/-- **Sharpness of `σ ≠ 0`**: when `σ = 0` and `d ≥ 0`, `brownianStageDrop (driftedBrownian d 0 B)`
cannot have law `expMeasure c` under any probability measure `P` for any parameter `c : ℝ`. -/
theorem not_hasLaw_brownianStageDrop_expMeasure_of_zero_volatility {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {d : ℝ} (hd : 0 ≤ d)
    (B : ℝ≥0 → Ω → ℝ) (U : Ω → WithTop ℝ≥0) (E : Ω → ℝ) (c : ℝ) :
    ¬ HasLaw (brownianStageDrop (driftedBrownian d 0 B) U E) (expMeasure c) P := by
  intro hlaw
  have huniv : {ω : Ω | brownianStageDrop (driftedBrownian d 0 B) U E ω = 0} = univ :=
    eq_univ_of_forall fun ω ↦ brownianStageDrop_zero_volatility_eq_zero hd B U E ω
  have h1 : P {ω | brownianStageDrop (driftedBrownian d 0 B) U E ω = 0} = 1 := by
    rw [huniv, measure_univ]
  have h2 : P {ω | brownianStageDrop (driftedBrownian d 0 B) U E ω = 0} =
      expMeasure c {(0 : ℝ)} :=
    hlaw.measure_eq (p := fun x ↦ x = 0) (measurableSet_singleton 0)
  have h3 : expMeasure c {(0 : ℝ)} = 0 := measure_singleton 0
  rw [h1, h3] at h2
  exact one_ne_zero h2

end Witnesses

end ProbabilityTheory
