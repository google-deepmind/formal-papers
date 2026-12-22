module

public import PaperLib.Probability.StochasticProcess.KolmogorovContinuity.Basic
public import PaperLib.Probability.StochasticProcess.Modification
public import Mathlib.Probability.BrownianMotion.Basic

import PaperLib.Probability.StochasticProcess.KolmogorovContinuity.Modification
import Mathlib.MeasureTheory.Integral.Gamma
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Gaussian Absolute Moments and Locally Hölder Brownian Modifications

This module computes all-order standard Gaussian absolute moments (`stdGaussianAbsMoment`) via the
Gamma function, establishes all-order real and `lintegral` increment moment identities for
pre-Brownian processes (`IsPreBrownianReal`), verifies the Kolmogorov and a.e. Kolmogorov moment
conditions for every `p > 0`, and constructs the canonical everywhere-continuous locally `γ`-Hölder
(`0 < γ < 1 / 2`) Brownian modification `IsPreBrownianReal.mk`.

## Main declarations

* `ProbabilityTheory.stdGaussianAbsMoment`, `ProbabilityTheory.stdGaussianAbsMoment_def`,
  `ProbabilityTheory.stdGaussianAbsMoment_eq_gamma`, `ProbabilityTheory.stdGaussianAbsMoment_pos`,
  `ProbabilityTheory.stdGaussianAbsMoment_nonneg`, `ProbabilityTheory.stdGaussianAbsMoment_zero`,
  `ProbabilityTheory.stdGaussianAbsMoment_two`, `ProbabilityTheory.stdGaussianAbsMoment_four`,
  `ProbabilityTheory.integrable_abs_rpow_gaussianReal`: standard Gaussian absolute moments,
  closed-form Gamma evaluation, and integrability of `|z| ^ p` under centered Gaussian laws.
* `ProbabilityTheory.IsPreBrownianReal.integral_abs_sub_rpow`,
  `ProbabilityTheory.IsPreBrownianReal.integral_sub_pow_four`,
  `ProbabilityTheory.IsPreBrownianReal.lintegral_edist_rpow`,
  `ProbabilityTheory.IsPreBrownianReal.isKolmogorovProcess`,
  `ProbabilityTheory.IsPreBrownianReal.isAEKolmogorovProcess`: increment moment identities and
  Kolmogorov regularity parameters `(p, p / 2)` for pre-Brownian motion.
* `ProbabilityTheory.IsPreBrownianReal.exists_isBrownianReal_modification`,
  `ProbabilityTheory.IsPreBrownianReal.mk`, `ProbabilityTheory.IsPreBrownianReal.isModification_mk`,
  `ProbabilityTheory.IsPreBrownianReal.ae_eq_mk`,
  `ProbabilityTheory.IsPreBrownianReal.isBrownianReal_mk`,
  `ProbabilityTheory.IsPreBrownianReal.continuous_mk`,
  `ProbabilityTheory.IsPreBrownianReal.memHolderOn_mk_Icc`,
  `ProbabilityTheory.IsPreBrownianReal.memHolderLocally_mk`: canonical continuous locally
  `γ`-Hölder (`γ < 1 / 2`) Brownian modification and its API.

## References

* Peter Kern, Leonard Pleschberger, *Parabolic Fractal Geometry of Stable L\'evy Processes with
  Drift*, arXiv:2312.13800 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Real Topology

namespace ProbabilityTheory

/-! ### Gaussian absolute moments and continuous Brownian modification -/

section BrownianModification

/-- The `p`-th absolute moment `∫ z, |z| ^ p ∂gaussianReal 0 1` of the standard normal distribution
on `ℝ`. -/
noncomputable def stdGaussianAbsMoment (p : ℝ) : ℝ := ∫ z : ℝ, |z| ^ p ∂gaussianReal 0 1

/-- Unfolded integral definition of `stdGaussianAbsMoment`. -/
theorem stdGaussianAbsMoment_def (p : ℝ) :
    stdGaussianAbsMoment p = ∫ z : ℝ, |z| ^ p ∂gaussianReal 0 1 := rfl

/-- Closed-form Gamma representation `2 ^ (p / 2) * Γ((p + 1) / 2) / √π` of
`stdGaussianAbsMoment p` for `-1 < p`. -/
theorem stdGaussianAbsMoment_eq_gamma {p : ℝ} (hp : -1 < p) :
    stdGaussianAbsMoment p = (2 : ℝ) ^ (p / 2) * Real.Gamma ((p + 1) / 2) / √π := by
  rw [stdGaussianAbsMoment_def, integral_gaussianReal_eq_integral_smul one_ne_zero]
  have h1 : (∫ z : ℝ, gaussianPDFReal 0 1 z • |z| ^ p) =
      (√(2 * π))⁻¹ * ∫ z : ℝ, (fun y : ℝ ↦ y ^ p * Real.exp (-(2 : ℝ)⁻¹ * y ^ 2)) |z| := by
    rw [← integral_const_mul]; congr 1 with z; rw [gaussianPDFReal_def]
    simp only [NNReal.coe_one, mul_one, sub_zero, smul_eq_mul, sq_abs]
    rw [show -(z ^ 2) / 2 = -(2 : ℝ)⁻¹ * z ^ 2 by ring]; ring
  rw [h1, integral_comp_abs (f := fun y : ℝ ↦ y ^ p * Real.exp (-(2 : ℝ)⁻¹ * y ^ 2))]
  have hgam := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := p) (b := (2 : ℝ)⁻¹)
    two_pos hp (by norm_num)
  have h2 : (∫ x : ℝ in Ioi 0, x ^ p * Real.exp (-(2 : ℝ)⁻¹ * x ^ 2)) =
      ((2 : ℝ)⁻¹) ^ (-(p + 1) / 2) * (1 / 2) * Real.Gamma ((p + 1) / 2) :=
    hgam ▸ setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by rw [Real.rpow_two]
  rw [h2, show 2 * π = π * 2 by ring, Real.sqrt_mul Real.pi_pos.le, Real.sqrt_eq_rpow,
    Real.sqrt_eq_rpow, show -(p + 1) / 2 = -((p + 1) / 2) by ring, Real.inv_rpow zero_le_two,
    Real.rpow_neg zero_le_two, inv_inv, show (p + 1) / 2 = p / 2 + 1 / 2 by ring,
    Real.rpow_add two_pos]
  field_simp [Real.sqrt_ne_zero'.mpr Real.pi_pos, (Real.rpow_pos_of_pos two_pos _).ne']

/-- `stdGaussianAbsMoment p` is strictly positive for `-1 < p`. -/
theorem stdGaussianAbsMoment_pos {p : ℝ} (hp : -1 < p) : 0 < stdGaussianAbsMoment p := by
  rw [stdGaussianAbsMoment_eq_gamma hp]
  have := Real.Gamma_pos_of_pos (by linarith : 0 < (p + 1) / 2); positivity

/-- `stdGaussianAbsMoment p` is nonnegative for every `p : ℝ`. -/
theorem stdGaussianAbsMoment_nonneg (p : ℝ) : 0 ≤ stdGaussianAbsMoment p :=
  integral_nonneg fun z ↦ Real.rpow_nonneg (abs_nonneg z) p

/-- The zeroth absolute moment of the standard normal distribution equals `1`. -/
@[simp] theorem stdGaussianAbsMoment_zero : stdGaussianAbsMoment 0 = 1 := by
  simp [stdGaussianAbsMoment_def]

/-- The second absolute moment of the standard normal distribution equals `1`. -/
@[simp] theorem stdGaussianAbsMoment_two : stdGaussianAbsMoment 2 = 1 := by
  have h := TauCeti.Probability.integral_sq_gaussianReal 0 1
  have heq : (fun z : ℝ ↦ |z| ^ (2 : ℝ)) = fun z : ℝ ↦ z ^ 2 := by ext; simp
  rw [stdGaussianAbsMoment_def, heq, h]; norm_num

/-- The fourth absolute moment of the standard normal distribution equals `3`. -/
@[simp] theorem stdGaussianAbsMoment_four : stdGaussianAbsMoment 4 = 3 := by
  have h := TauCeti.Probability.integral_sub_pow_four_gaussianReal 0 1
  have heq : (fun z : ℝ ↦ |z| ^ (4 : ℝ)) = fun z : ℝ ↦ (z - 0) ^ (4 : ℕ) := funext fun z ↦ by
    rw [sub_zero, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, sq_abs]
  rw [stdGaussianAbsMoment_def, heq, h]; norm_num

/-- Every nonnegative real power `z ↦ |z| ^ p` (`0 ≤ p`) is integrable under `gaussianReal 0 v`. -/
theorem integrable_abs_rpow_gaussianReal (v : ℝ≥0) {p : ℝ} (hp : 0 ≤ p) :
    Integrable (fun z : ℝ ↦ |z| ^ p) (gaussianReal 0 v) := by
  by_cases hv : v = 0
  · subst hv; rw [gaussianReal_zero_var]; exact integrable_dirac (by simp)
  · obtain ⟨n, hn⟩ := exists_nat_gt p
    have hn_pos : 0 < n := Nat.cast_pos.mp (hp.trans_lt hn)
    have hmem := memLp_id_gaussianReal' (μ := 0) (v := v) (n : ℝ≥0) (by simp)
    have hint_n : Integrable (fun z : ℝ ↦ 1 + |z| ^ n) (gaussianReal 0 v) :=
      (integrable_const 1).add
        (by simpa using hmem.integrable_norm_pow (Nat.pos_iff_ne_zero.mp hn_pos))
    refine hint_n.mono' (by fun_prop) (.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    by_cases hz : |z| ≤ 1
    · linarith [Real.rpow_le_one (abs_nonneg z) hz hp, pow_nonneg (abs_nonneg z) n]
    · push Not at hz; have := Real.rpow_le_rpow_of_exponent_le hz.le hn.le
      rw [Real.rpow_natCast] at this; linarith

section PreBrownian
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-- All-order increment absolute moments of a pre-Brownian motion `B`: for every `0 < p` and
`s, t : ℝ≥0`, `∫ ω, |B t ω - B s ω| ^ p ∂P = stdGaussianAbsMoment p * dist s t ^ (p / 2)`. -/
theorem IsPreBrownianReal.integral_abs_sub_rpow
    (hB : IsPreBrownianReal B P) {p : ℝ} (hp : 0 < p) (s t : ℝ≥0) :
    ∫ ω, |B t ω - B s ω| ^ p ∂P = stdGaussianAbsMoment p * dist s t ^ (p / 2) := by
  have hcomp : ∫ ω, |B t ω - B s ω| ^ p ∂P = ∫ z, |z| ^ p ∂gaussianReal 0 (nnDist t.val s.val) :=
    (hB.hasLaw_sub t s).integral_comp (f := fun z : ℝ ↦ |z| ^ p) (by fun_prop)
  rw [hcomp]; set v : ℝ≥0 := nnDist t.val s.val
  have hv_dist : (v : ℝ) = dist s t := by change dist t.val s.val = dist s t; rw [dist_comm]; rfl
  by_cases hv : v = 0
  · rw [hv, gaussianReal_zero_var, integral_dirac, abs_zero, Real.zero_rpow hp.ne',
      ← hv_dist, hv, NNReal.coe_zero, Real.zero_rpow (by positivity), mul_zero]
  · have hmap : gaussianReal 0 v = (gaussianReal 0 1).map (fun z : ℝ ↦ √(v : ℝ) * z) := by
      rw [gaussianReal_map_const_mul]; congr 1
      · ring
      · ext; simp [Real.sq_sqrt (NNReal.coe_nonneg v)]
    rw [hmap, integral_map (by fun_prop) (by fun_prop)]
    have hpull : (fun x : ℝ ↦ |√(v : ℝ) * x| ^ p) = fun x : ℝ ↦ (v : ℝ) ^ (p / 2) * |x| ^ p :=
      funext fun x ↦ by
        rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), Real.mul_rpow (Real.sqrt_nonneg _)
          (abs_nonneg x), Real.sqrt_eq_rpow, ← Real.rpow_mul (NNReal.coe_nonneg v),
          show 1 / 2 * p = p / 2 by ring]
    rw [hpull, integral_const_mul, ← stdGaussianAbsMoment_def, hv_dist, mul_comm]

/-- Fourth increment moment `∫ ω, (B t ω - B s ω) ^ 4 ∂P = 3 * dist s t ^ 2` of pre-Brownian
motion. -/
theorem IsPreBrownianReal.integral_sub_pow_four (hB : IsPreBrownianReal B P) (s t : ℝ≥0) :
    ∫ ω, (B t ω - B s ω) ^ 4 ∂P = 3 * dist s t ^ 2 := by
  have heq : (fun ω ↦ (B t ω - B s ω) ^ 4) = fun ω ↦ |B t ω - B s ω| ^ (4 : ℝ) := funext fun ω ↦ by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, sq_abs]
  rw [heq, hB.integral_abs_sub_rpow (by norm_num) s t, stdGaussianAbsMoment_four,
    show (4 : ℝ) / 2 = 2 by norm_num, Real.rpow_two]

/-- Exact `lintegral` `p`-th increment moment identity for `IsPreBrownianReal B P`. -/
theorem IsPreBrownianReal.lintegral_edist_rpow
    (hB : IsPreBrownianReal B P) {p : ℝ} (hp : 0 < p) (s t : ℝ≥0) :
    ∫⁻ ω, edist (B s ω) (B t ω) ^ p ∂P =
      ((stdGaussianAbsMoment p).toNNReal : ℝ≥0∞) * edist s t ^ (p / 2) := by
  have hlaw := hB.hasLaw_sub s t; have hint_real := dist_comm t s ▸ hB.integral_abs_sub_rpow hp t s
  have hg := hlaw.map_eq ▸ integrable_abs_rpow_gaussianReal (nnDist s.val t.val) hp.le
  have hint_B : Integrable (fun ω ↦ |B s ω - B t ω| ^ p) P :=
    (integrable_map_measure hg.aestronglyMeasurable hlaw.aemeasurable).mp hg
  have hlint := ofReal_integral_eq_lintegral_ofReal hint_B
    (.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p)
  calc ∫⁻ ω, edist (B s ω) (B t ω) ^ p ∂P
      = ∫⁻ ω, ENNReal.ofReal (|B s ω - B t ω| ^ p) ∂P := lintegral_congr fun ω ↦ by
          rw [edist_dist, Real.dist_eq, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le]
    _ = ENNReal.ofReal (∫ ω, |B s ω - B t ω| ^ p ∂P) := hlint.symm
    _ = ((stdGaussianAbsMoment p).toNNReal : ℝ≥0∞) * edist s t ^ (p / 2) := by
          rw [hint_real, ENNReal.ofReal_mul (stdGaussianAbsMoment_nonneg p),
            ← ENNReal.ofReal_rpow_of_nonneg dist_nonneg (by positivity), ← edist_dist]; rfl

/-- Every measurable pre-Brownian motion satisfies `IsKolmogorovProcess` with parameters
`(p, p / 2, (stdGaussianAbsMoment p).toNNReal)` for every `0 < p`. -/
theorem IsPreBrownianReal.isKolmogorovProcess
    (hB : IsPreBrownianReal B P) (hmeas : ∀ t, Measurable (B t)) {p : ℝ} (hp : 0 < p) :
    IsKolmogorovProcess B P p (p / 2) (stdGaussianAbsMoment p).toNNReal :=
  IsKolmogorovProcess.mk_of_secondCountableTopology hmeas
    (fun s t ↦ (hB.lintegral_edist_rpow hp s t).le) hp (half_pos hp)

/-- Every pre-Brownian motion satisfies `IsAEKolmogorovProcess` with parameters
`(p, p / 2, (stdGaussianAbsMoment p).toNNReal)` for every `0 < p`. -/
theorem IsPreBrownianReal.isAEKolmogorovProcess
    (hB : IsPreBrownianReal B P) {p : ℝ} (hp : 0 < p) :
    IsAEKolmogorovProcess B P p (p / 2) (stdGaussianAbsMoment p).toNNReal :=
  let hmod : ∀ t, B t =ᵐ[P] (hB.aemeasurable t).mk (B t) := fun t ↦ (hB.aemeasurable t).ae_eq_mk
  ⟨fun t ↦ (hB.aemeasurable t).mk (B t),
    (hB.congr hmod).isKolmogorovProcess (fun t ↦ (hB.aemeasurable t).measurable_mk) hp, hmod⟩

/-- **Existence of locally `γ`-Hölder Brownian modification (`γ < 1 / 2`)**: every pre-Brownian
process `B : ℝ≥0 → Ω → ℝ` admits a `P`-modification `W` that is a genuine Brownian motion
(`IsBrownianReal W P`) whose sample paths are everywhere continuous on `ℝ≥0` and everywhere
`γ`-Hölder on `Set.Icc 0 T` (hence locally `γ`-Hölder on `ℝ≥0`) for every `γ ∈ (0, 1 / 2)`. -/
theorem IsPreBrownianReal.exists_isBrownianReal_modification (hB : IsPreBrownianReal B P) :
    ∃ W : ℝ≥0 → Ω → ℝ, IsModification P B W ∧ IsBrownianReal W P ∧ (∀ ω, Continuous (W · ω)) ∧
      (∀ (ω : Ω) (γ : ℝ≥0), 0 < (γ : ℝ) → (γ : ℝ) < 1 / 2 →
        ∀ T : ℝ≥0, MemHolderOn γ (W · ω) (Icc 0 T)) ∧
      (∀ (ω : Ω) (γ : ℝ≥0), 0 < (γ : ℝ) → (γ : ℝ) < 1 / 2 → MemHolderLocally γ (W · ω)) := by
  classical
  have hseq (m : ℕ) : ∃ Wm : ℝ≥0 → Ω → ℝ,
      IsModification P B Wm ∧ (∀ ω, Continuous (Wm · ω)) ∧
      (∀ (ω : Ω) (γ : ℝ≥0), 0 < (γ : ℝ) → (γ : ℝ) < 1 / 2 - 1 / (2 * (m : ℝ) + 4) →
        ∀ T : ℝ≥0, MemHolderOn γ (Wm · ω) (Icc 0 T)) := by
    have hpm : 0 < 2 * (m : ℝ) + 4 := by positivity
    obtain ⟨Wm, hWm_mod, hWm_cont, hWm_hold, _, _⟩ :=
      (hB.isAEKolmogorovProcess hpm).exists_locallyHolder_modification_nnreal (by linarith)
    refine ⟨Wm, hWm_mod, hWm_cont, fun ω γ hγ₀ hγ T ↦ hWm_hold ω γ hγ₀ ?_ T⟩
    rwa [show ((2 * (m : ℝ) + 4) / 2 - 1) / (2 * (m : ℝ) + 4) =
      1 / 2 - 1 / (2 * (m : ℝ) + 4) by field_simp [hpm.ne']]
  choose Wm hWm_mod hWm_cont hWm_hold using hseq
  let Good : Ω → Prop := fun ω ↦ ∀ m : ℕ, ∀ t : ℝ≥0, Wm 0 t ω = Wm m t ω
  have hind_all : ∀ᵐ ω ∂P, Good ω :=
    ae_all_iff.mpr fun m ↦ ((hWm_mod 0).symm.trans (hWm_mod m)).indistinguishable_of_continuous
      (.of_forall (hWm_cont 0)) (.of_forall (hWm_cont m))
  let W : ℝ≥0 → Ω → ℝ := fun t ω ↦ if Good ω then Wm 0 t ω else 0
  have hW_mod : IsModification P B W := isModification_iff.mpr fun t ↦ by
    filter_upwards [hWm_mod 0 t, hind_all] with ω hω0 hgood
    simpa only [W, ite_eq_left hgood] using hω0
  have hW_cont (ω : Ω) : Continuous (W · ω) := by
    by_cases hgood : Good ω
    · rw [show (W · ω) = (Wm 0 · ω) by ext; simp [W, ite_eq_left hgood]]; exact hWm_cont 0 ω
    · rw [show (W · ω) = fun _ ↦ 0 by ext; simp [W, ite_eq_right hgood]]; exact continuous_const
  have hW_hold (ω : Ω) (γ : ℝ≥0) (hγ₀ : 0 < (γ : ℝ)) (hγ : (γ : ℝ) < 1 / 2) (T : ℝ≥0) :
      MemHolderOn γ (W · ω) (Icc 0 T) := by
    by_cases hgood : Good ω
    · have hgap : 0 < 1 / 2 - (γ : ℝ) := sub_pos.mpr hγ
      obtain ⟨m, hm⟩ := exists_nat_gt (1 / (1 / 2 - (γ : ℝ)))
      have hm_pos : 0 < (m : ℝ) := (div_pos zero_lt_one hgap).trans hm
      have hm1 := one_div_lt_one_div_of_lt hm_pos (by linarith : (m : ℝ) < 2 * (m : ℝ) + 4)
      have hm2 : 1 / (m : ℝ) < 1 / 2 - (γ : ℝ) := (one_div_lt hm_pos hgap).mpr hm
      rw [show (W · ω) = (Wm m · ω) by ext t; simp only [W, ite_eq_left hgood]; exact hgood m t]
      exact hWm_hold m ω γ hγ₀ (by linarith) T
    · rw [show (W · ω) = fun _ ↦ 0 by ext; simp [W, ite_eq_right hgood]]
      exact ⟨0, (HolderWith.const (C := 0)).holderOnWith (Icc 0 T)⟩
  exact ⟨W, hW_mod, { toIsPreBrownianReal := hB.congr hW_mod, cont := .of_forall hW_cont },
    hW_cont, hW_hold, fun ω γ hγ₀ hγ ↦ memHolderLocally_nnreal_iff.mpr (hW_hold ω γ hγ₀ hγ)⟩

/-- Canonical continuous locally Hölder Brownian modification associated with
`hB : IsPreBrownianReal B P` (completing `IsPreBrownianReal.mk` anticipated in
`Mathlib.Probability.BrownianMotion.Basic`). -/
noncomputable def IsPreBrownianReal.mk (B : ℝ≥0 → Ω → ℝ) (hB : IsPreBrownianReal B P) :
    ℝ≥0 → Ω → ℝ := hB.exists_isBrownianReal_modification.choose

/-- `hB.mk B` is a `P`-modification of `B`. -/
theorem IsPreBrownianReal.isModification_mk (hB : IsPreBrownianReal B P) :
    IsModification P B (hB.mk B) := hB.exists_isBrownianReal_modification.choose_spec.1

/-- Coordinatewise `P`-almost-everywhere equality `B t =ᵐ[P] hB.mk B t`. -/
theorem IsPreBrownianReal.ae_eq_mk (hB : IsPreBrownianReal B P) (t : ℝ≥0) :
    B t =ᵐ[P] hB.mk B t := hB.isModification_mk t

/-- `hB.mk B` is a standard real Brownian motion (`IsBrownianReal`). -/
theorem IsPreBrownianReal.isBrownianReal_mk (hB : IsPreBrownianReal B P) :
    IsBrownianReal (hB.mk B) P := hB.exists_isBrownianReal_modification.choose_spec.2.1

/-- Every sample path of `hB.mk B` is everywhere continuous on `ℝ≥0`. -/
theorem IsPreBrownianReal.continuous_mk (hB : IsPreBrownianReal B P) (ω : Ω) :
    Continuous (hB.mk B · ω) := hB.exists_isBrownianReal_modification.choose_spec.2.2.1 ω

/-- Every sample path of `hB.mk B` is `γ`-Hölder on `Set.Icc 0 T` for every `0 < γ < 1 / 2` and
`T : ℝ≥0`. -/
theorem IsPreBrownianReal.memHolderOn_mk_Icc (hB : IsPreBrownianReal B P) (ω : Ω)
    {γ : ℝ≥0} (hγ₀ : 0 < (γ : ℝ)) (hγ : (γ : ℝ) < 1 / 2) (T : ℝ≥0) :
    MemHolderOn γ (hB.mk B · ω) (Icc 0 T) :=
  hB.exists_isBrownianReal_modification.choose_spec.2.2.2.1 ω γ hγ₀ hγ T

/-- Every sample path of `hB.mk B` is locally `γ`-Hölder on `ℝ≥0` for every `0 < γ < 1 / 2`. -/
theorem IsPreBrownianReal.memHolderLocally_mk (hB : IsPreBrownianReal B P) (ω : Ω)
    {γ : ℝ≥0} (hγ₀ : 0 < (γ : ℝ)) (hγ : (γ : ℝ) < 1 / 2) :
    MemHolderLocally γ (hB.mk B · ω) :=
  hB.exists_isBrownianReal_modification.choose_spec.2.2.2.2 ω γ hγ₀ hγ
end PreBrownian
end BrownianModification

end ProbabilityTheory
