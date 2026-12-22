module

public import PaperLib.Probability.ExtremeValue.PickandsSubexp
public import PaperLib.Probability.ExtremeValue.StationaryGaussian
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import PaperLib.Probability.ExtremeValue.PickandsConstant
import PaperLib.Probability.ExtremeValue.PickandsGridWindow
import PaperLib.Probability.ExtremeValue.PickandsShortInterval
import PaperLib.Probability.Gaussian.BermanComparison
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Pickands–Piterbarg Extreme-Value Asymptotics Under Berman's Condition

Establishes the full variable-interval Pickands–Piterbarg extreme-value asymptotic theorem for
centered stationary Gaussian processes under Berman's logarithmic correlation decay condition
`ρ(t) = o((log t)⁻¹)` as `t → +∞`, strictly under standard Lean axioms:

* `ProbabilityTheory.pickands_piterbarg_unit`: unit-scale uniform Pickands–Piterbarg asymptotic
  theorem for `v = 1`, `Q = 1` over all `t > 0`, `u > 0` with `(t * u ^ (2 / α))⁻¹ < δ` and
  `pickandsPiterbargRHS 1 1 α t u < δ`, combining the universal upper bound and sub-exponential
  dyadic-grid lower bound (`PaperLib.Probability.ExtremeValue.PickandsSubexp`) with Berman's
  normal comparison inequality (`berman_comparison_exists_ge_of_block_indep`) on well-separated
  independent blocks (`indepBlockProcess`).
* `ProbabilityTheory.pickands_piterbarg_uniform`: general `(v, Q)` uniform Pickands–Piterbarg
  theorem via exact space–time rescaling (`IsCenteredStationaryGaussianProcess.rescale` and
  `pickandsPiterbargRHS_rescale`).
* `ProbabilityTheory.pickands_piterbarg_tendsto`: general filter-limit formulation of the
  Pickands–Piterbarg theorem along any filter `l` with `t i * (x i) ^ (2 / α) → +∞` and
  `pickandsPiterbargRHS v Q α (t i) (x i) → 0`.
* `ProbabilityTheory.ornsteinUhlenbeck_pickands_piterbarg_uniform`,
  `ProbabilityTheory.ornsteinUhlenbeck_pickands_piterbarg_tendsto`, and
  `ProbabilityTheory.exists_ornsteinUhlenbeck_pickands_piterbarg`: non-degenerate witnesses on the
  stationary Ornstein–Uhlenbeck process (`α = 1`, `ρ(t) = exp (-|t|)`).

## References

* Nikita Karagodin, Mikhail Lifshits, *On the distribution of the last exit time over a slowly
  growing linear boundary for a Gaussian process*, arXiv:2012.03222 (2020) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open Asymptotics Filter Function MeasureTheory Real Set
open scoped NNReal ENNReal Topology

namespace ProbabilityTheory

/-! ### Auxiliary analytic, comparison, and rescaling lemmas -/

section Helpers

private lemma one_sub_mul_le_pow_real {p : ℝ} (hp1 : p ≤ 1) (N : ℕ) :
    1 - (N : ℝ) * p ≤ (1 - p) ^ N := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.cast_add, Nat.cast_one]
    have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp1
    have hmul : (1 - (n : ℝ) * p) * (1 - p) ≤ (1 - p) ^ n * (1 - p) :=
      mul_le_mul_of_nonneg_right ih h1p
    nlinarith only [hmul, sq_nonneg p, Nat.cast_nonneg (α := ℝ) n]

private lemma bernoulli_lower_sq {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (N : ℕ) :
    (N : ℝ) * p - ((N : ℝ) * p) ^ 2 / 2 ≤ 1 - (1 - p) ^ N := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [pow_succ (1 - p) n, Nat.cast_add, Nat.cast_one]
    have hbern := one_sub_mul_le_pow_real hp1 n
    have hp_mul : p * (1 - (n : ℝ) * p) ≤ p * (1 - p) ^ n :=
      mul_le_mul_of_nonneg_left hbern hp0
    have hsq : 0 ≤ p ^ 2 / 2 := by positivity
    linarith [show 1 - (1 - p) ^ n * (1 - p) = (1 - (1 - p) ^ n) + p * (1 - p) ^ n by ring,
      show (((n : ℝ) + 1) * p) ^ 2 / 2 =
        ((n : ℝ) * p) ^ 2 / 2 + (n : ℝ) * p ^ 2 + p ^ 2 / 2 by ring,
      show p * (1 - (n : ℝ) * p) = p - (n : ℝ) * p ^ 2 by ring]

private lemma pickandsPiterbargRHS_mono_time {α t₁ t₂ u : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2)
    (hu : 0 < u) (ht : t₁ ≤ t₂) :
    pickandsPiterbargRHS 1 1 α t₁ u ≤ pickandsPiterbargRHS 1 1 α t₂ u := by
  simp only [pickandsPiterbargRHS_apply, Real.one_rpow, one_mul, div_one, one_pow, mul_one]
  have hH : 0 < pickandsConst α := zero_lt_pickandsConst hα0 hα2
  have h1 : 0 ≤ pickandsConst α / Real.sqrt (2 * Real.pi) := by positivity
  have h2 : 0 ≤ u ^ (2 / α - 1) := Real.rpow_nonneg hu.le _
  have h3 : 0 ≤ Real.exp (-(u ^ 2) / 2) := Real.exp_nonneg _
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht h1) h2) h3

private lemma large_u_of_small_rhs {α u₀ : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2) (hu₀ : 0 < u₀) :
    ∃ δ > 0, ∀ (t u : ℝ), 0 < t → 0 < u →
      (t * u ^ (2 / α))⁻¹ < δ →
      pickandsPiterbargRHS 1 1 α t u < δ → u₀ ≤ u := by
  have hH : 0 < pickandsConst α := zero_lt_pickandsConst hα0 hα2
  have hsq : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  set c : ℝ := u₀⁻¹ * Real.exp (-u₀ ^ 2 / 2) * pickandsConst α / Real.sqrt (2 * Real.pi)
  have hc_pos : 0 < c := by positivity
  refine ⟨Real.sqrt c, Real.sqrt_pos.mpr hc_pos, fun t u ht hu hinv hrhs ↦ ?_⟩
  by_contra hlt
  push Not at hlt
  have htu_pos : 0 < t * u ^ (2 / α) := mul_pos ht (Real.rpow_pos_of_pos hu _)
  have hprod : pickandsPiterbargRHS 1 1 α t u * (t * u ^ (2 / α))⁻¹ < c := by
    have hrhs_pos := pickandsPiterbargRHS_pos zero_lt_one zero_lt_one hα0 hα2 ht hu
    calc pickandsPiterbargRHS 1 1 α t u * (t * u ^ (2 / α))⁻¹
        < Real.sqrt c * Real.sqrt c :=
          mul_lt_mul'' hrhs hinv hrhs_pos.le (inv_pos.mpr htu_pos).le
      _ = c := Real.mul_self_sqrt hc_pos.le
  have hrew : pickandsPiterbargRHS 1 1 α t u * (t * u ^ (2 / α))⁻¹ =
      u⁻¹ * Real.exp (-u ^ 2 / 2) * pickandsConst α / Real.sqrt (2 * Real.pi) := by
    rw [pickandsPiterbargRHS_apply, Real.one_rpow, one_mul, div_one, one_pow, mul_one,
      Real.rpow_sub hu, Real.rpow_one]
    have hpow_ne : u ^ (2 / α) ≠ 0 := (Real.rpow_pos_of_pos hu _).ne'
    field_simp [ht.ne', hu.ne', hpow_ne, hsq.ne']
  rw [hrew] at hprod
  have hinv_le : u₀⁻¹ ≤ u⁻¹ := inv_anti₀ hu hlt.le
  have hexp_le : Real.exp (-u₀ ^ 2 / 2) ≤ Real.exp (-u ^ 2 / 2) := by
    apply Real.exp_le_exp.mpr
    have hsq_lt : u ^ 2 ≤ u₀ ^ 2 := by nlinarith only [hu, hlt]
    linarith
  have hlb : c ≤ u⁻¹ * Real.exp (-u ^ 2 / 2) * pickandsConst α / Real.sqrt (2 * Real.pi) := by
    dsimp only [c]
    have h1 : u₀⁻¹ * Real.exp (-u₀ ^ 2 / 2) ≤ u⁻¹ * Real.exp (-u ^ 2 / 2) :=
      mul_le_mul hinv_le hexp_le (Real.exp_nonneg _) (inv_nonneg.mpr hu.le)
    have h2 : u₀⁻¹ * Real.exp (-u₀ ^ 2 / 2) * pickandsConst α ≤
        u⁻¹ * Real.exp (-u ^ 2 / 2) * pickandsConst α :=
      mul_le_mul_of_nonneg_right h1 hH.le
    exact div_le_div_of_nonneg_right h2 hsq.le
  linarith

private lemma measureReal_mono_ae_pp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {s t : Set Ω} (h : ∀ᵐ ω ∂P, ω ∈ s → ω ∈ t) :
    P.real s ≤ P.real t :=
  ENNReal.toReal_mono (measure_ne_top P t) (measure_mono_ae h)

private lemma measureReal_exists_ge_shift_eq {Ω I : Type*} [MeasurableSpace Ω] [Finite I]
    {P : Measure Ω} {Y : ℝ → Ω → ℝ} {ρ : ℝ → ℝ}
    (hY : IsCenteredStationaryGaussianProcess Y P ρ) (hρ0 : ρ 0 = 1) (pt : I → ℝ) (h u : ℝ) :
    P.real {ω | ∃ i : I, u ≤ Y (h + pt i) ω} = P.real {ω | ∃ i : I, u ≤ Y (pt i) ω} := by
  classical
  have := Fintype.ofFinite I
  let U : I → Ω → ℝ := fun i ω ↦ Y (h + pt i) ω
  let V : I → Ω → ℝ := fun i ω ↦ Y (pt i) ω
  have hU : IsGaussianProcess U P := hY.isGaussianProcess.comp_right (fun i ↦ h + pt i)
  have hV : IsGaussianProcess V P := hY.isGaussianProcess.comp_right pt
  have hcov (i j : I) : cov[U i, U j; P] = cov[V i, V j; P] := by
    change cov[Y (h + pt i), Y (h + pt j); P] = cov[Y (pt i), Y (pt j); P]
    rw [hY.covariance_eval, hY.covariance_eval]; congr 1; ring
  have hcmp := berman_comparison_exists_ge hU hV (fun i ↦ hY.integral_eval _)
    (fun i ↦ hY.integral_eval _)
    (fun i ↦ by
      change cov[Y (h + pt i), Y (h + pt i); P] = 1
      rw [hY.covariance_eval, sub_self, hρ0])
    (fun i ↦ by
      change cov[Y (pt i), Y (pt i); P] = 1
      rw [hY.covariance_eval, sub_self, hρ0])
    (fun i j _ hne ↦ absurd (hcov i j) hne) u
  have hzero :
      (1 / (4 * Real.pi)) * ∑ i : I, ∑ j ∈ Finset.univ.erase i,
        |cov[V i, V j; P] - cov[U i, U j; P]| *
          (Real.sqrt (1 - (max |cov[U i, U j; P]| |cov[V i, V j; P]|) ^ 2))⁻¹ *
          Real.exp (-u ^ 2 / (1 + max |cov[U i, U j; P]| |cov[V i, V j; P]|)) = 0 := by
    rw [Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by
      rw [hcov i j, sub_self, abs_zero, zero_mul, zero_mul], mul_zero]
  rw [hzero] at hcmp
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hcmp)

private lemma measureReal_exists_ge_indepBlockProcess {Ω I : Type*} [MeasurableSpace Ω]
    [Finite I] {P : Measure Ω} {Y : ℝ → Ω → ℝ} {ρ : ℝ → ℝ}
    (hY : IsCenteredStationaryGaussianProcess Y P ρ) {N : ℕ} {B : Fin N → Set ℝ}
    (hB : Pairwise (Disjoint on B)) {pt : Fin N → I → ℝ} (hpt : ∀ a i, pt a i ∈ B a)
    {u p_L : ℝ} (hpL : ∀ a : Fin N, P.real {ω | ∃ i : I, u ≤ Y (pt a i) ω} = p_L) :
    (Measure.pi fun _ : Fin N ↦ P).real
        {ω | ∃ q : Fin N × I, u ≤ indepBlockProcess B Y (pt q.1 q.2) ω} =
      1 - (1 - p_L) ^ N := by
  have : IsProbabilityMeasure P := hY.isProbabilityMeasure
  let Q : Measure (Fin N → Ω) := Measure.pi fun _ : Fin N ↦ P
  have hQ_gp := isGaussianProcess_indepBlockProcess (L := B) hY.isGaussianProcess
  have hnm_Q : NullMeasurableSet
      {ω : Fin N → Ω | ∀ q : Fin N × I, indepBlockProcess B Y (pt q.1 q.2) ω < u} Q := by
    have heq : {ω : Fin N → Ω | ∀ q : Fin N × I, indepBlockProcess B Y (pt q.1 q.2) ω < u} =
        ⋂ q : Fin N × I, {ω | indepBlockProcess B Y (pt q.1 q.2) ω < u} := by ext; simp
    rw [heq]
    exact NullMeasurableSet.iInter fun q ↦
      (hQ_gp.aemeasurable _).nullMeasurableSet_preimage measurableSet_Iio
  have hcompl_Q : {ω : Fin N → Ω | ∃ q : Fin N × I, u ≤ indepBlockProcess B Y (pt q.1 q.2) ω} =
      {ω : Fin N → Ω | ∀ q : Fin N × I, indepBlockProcess B Y (pt q.1 q.2) ω < u}ᶜ := by
    ext ω; simp [not_forall]
  have hpi_eq : {ω : Fin N → Ω | ∀ q : Fin N × I, indepBlockProcess B Y (pt q.1 q.2) ω < u} =
      Set.univ.pi fun a : Fin N ↦ {x : Ω | ∀ i : I, Y (pt a i) x < u} := by
    ext ω
    simp only [mem_ofPred_eq, mem_univ_pi, Prod.forall]
    refine forall_congr' fun a ↦ forall_congr' fun i ↦ ?_
    rw [indepBlockProcess_apply_of_mem hB Y (hpt a i) ω]
  have hprod : Q.real {ω | ∀ q : Fin N × I, indepBlockProcess B Y (pt q.1 q.2) ω < u} =
      ∏ a : Fin N, P.real {x : Ω | ∀ i : I, Y (pt a i) x < u} := by
    simp only [Measure.real, hpi_eq, Q, Measure.pi_pi, ENNReal.toReal_prod]
  have hfactor (a : Fin N) : P.real {x : Ω | ∀ i : I, Y (pt a i) x < u} = 1 - p_L := by
    have hnm_a : NullMeasurableSet {x : Ω | ∃ i : I, u ≤ Y (pt a i) x} P := by
      have heq : {x : Ω | ∃ i : I, u ≤ Y (pt a i) x} =
          ⋃ i : I, {x : Ω | u ≤ Y (pt a i) x} := by ext; simp
      rw [heq]
      exact NullMeasurableSet.iUnion fun i ↦
        (hY.aemeasurable _).nullMeasurableSet_preimage measurableSet_Ici
    have hca : {x : Ω | ∀ i : I, Y (pt a i) x < u} = {x : Ω | ∃ i : I, u ≤ Y (pt a i) x}ᶜ := by
      ext x; simp [not_exists]
    rw [hca, probReal_compl_eq_one_sub₀ hnm_a, hpL a]
  rw [hcompl_Q, probReal_compl_eq_one_sub₀ hnm_Q, hprod]
  simp [hfactor]

private lemma measureReal_sSup_Icc_rescale_pp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ℝ → Ω → ℝ} {ρ : ℝ → ℝ} (hY : IsCenteredStationaryGaussianProcess Y P ρ)
    {v lam t x : ℝ} (hv : 0 < v) (hlam : 0 < lam) (ht : 0 ≤ t) :
    P.real {ω | x / v ≤ sSup ((fun s ↦ v⁻¹ * Y (lam * s) ω) '' Icc 0 (lam⁻¹ * t))} =
      P.real {ω | x ≤ sSup ((Y · ω) '' Icc 0 t)} := by
  have : IsProbabilityMeasure P := hY.isProbabilityMeasure
  refine measureReal_congr (hY.ae_continuous.mono fun ω hω ↦ ?_)
  simp only [Set.mem_ofPred_eq]
  have himg : (fun s ↦ v⁻¹ * Y (lam * s) ω) '' Icc 0 (lam⁻¹ * t) =
      (v⁻¹ * ·) '' ((Y · ω) '' Icc 0 t) := by
    ext y; simp only [mem_image, mem_Icc]
    constructor
    · rintro ⟨s, ⟨hs0, hsl⟩, rfl⟩
      refine ⟨Y (lam * s) ω, ⟨lam * s, ⟨mul_nonneg hlam.le hs0, ?_⟩, rfl⟩, rfl⟩
      calc lam * s ≤ lam * (lam⁻¹ * t) := mul_le_mul_of_nonneg_left hsl hlam.le
        _ = t := mul_inv_cancel_left₀ hlam.ne' t
    · rintro ⟨_, ⟨r, ⟨hr0, hrt⟩, rfl⟩, rfl⟩
      refine ⟨lam⁻¹ * r, ⟨mul_nonneg (inv_nonneg.mpr hlam.le) hr0,
        mul_le_mul_of_nonneg_left hrt (inv_nonneg.mpr hlam.le)⟩, ?_⟩
      rw [mul_inv_cancel_left₀ hlam.ne']
  have hne : ((Y · ω) '' Icc 0 t).Nonempty := (nonempty_Icc.mpr ht).image _
  have hbdd : BddAbove ((Y · ω) '' Icc 0 t) :=
    (isCompact_Icc.image_of_continuousOn hω.continuousOn).bddAbove
  have hsup : sSup ((v⁻¹ * ·) '' ((Y · ω) '' Icc 0 t)) = v⁻¹ * sSup ((Y · ω) '' Icc 0 t) := by
    have hbdd' : BddAbove ((v⁻¹ * ·) '' ((Y · ω) '' Icc 0 t)) := by
      obtain ⟨M, hM⟩ := hbdd
      exact ⟨v⁻¹ * M, by
        rintro _ ⟨z, hz, rfl⟩; exact mul_le_mul_of_nonneg_left (hM hz) (by positivity)⟩
    refine le_antisymm (csSup_le (hne.image _) fun _ ⟨z, hz, h⟩ ↦ h ▸
        mul_le_mul_of_nonneg_left (le_csSup hbdd hz) (by positivity)) ?_
    have h1 : sSup ((Y · ω) '' Icc 0 t) ≤ v * sSup ((v⁻¹ * ·) '' ((Y · ω) '' Icc 0 t)) :=
      csSup_le hne fun z hz ↦ by
        have hle := le_csSup hbdd' ⟨z, hz, rfl⟩
        have hmul := mul_le_mul_of_nonneg_left hle hv.le
        rwa [mul_inv_cancel_left₀ hv.ne'] at hmul
    have hmul := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hv.le)
    rwa [inv_mul_cancel_left₀ hv.ne'] at hmul
  rw [himg, hsup, div_eq_inv_mul, mul_le_mul_iff_right₀ (inv_pos.mpr hv)]

private lemma isLittleO_local_rescale_pp {ρ : ℝ → ℝ} {v Q α : ℝ}
    (hv : 0 < v) (hQ : 0 < Q) (hα0 : 0 < α)
    (hloc : (fun t : ℝ ↦ ρ t - v ^ 2 * (1 - Q * |t| ^ α)) =o[𝓝 0] (fun t : ℝ ↦ |t| ^ α)) :
    let lam : ℝ := Q ^ (-(1 / α))
    (fun s : ℝ ↦ (v⁻¹) ^ 2 * ρ (lam * s) - (1 - |s| ^ α)) =o[𝓝 0] (fun s : ℝ ↦ |s| ^ α) := by
  intro lam
  have hlam : 0 < lam := Real.rpow_pos_of_pos hQ _
  have hQlam : Q * lam ^ α = 1 := by
    dsimp only [lam]
    rw [← Real.rpow_mul hQ.le, show -(1 / α) * α = -1 by field_simp [hα0.ne'],
      Real.rpow_neg_one, mul_inv_cancel₀ hQ.ne']
  have htend0 : Tendsto (fun s : ℝ ↦ lam * s) (𝓝 0) (𝓝 0) := by
    simpa [mul_zero] using (continuous_const_mul lam).tendsto (0 : ℝ)
  have hcomp : (fun s : ℝ ↦ ρ (lam * s) - v ^ 2 * (1 - Q * |lam * s| ^ α)) =o[𝓝 0]
      (fun s : ℝ ↦ |lam * s| ^ α) :=
    hloc.comp_tendsto htend0
  have hbigO : (fun s : ℝ ↦ |lam * s| ^ α) =O[𝓝 0] (fun s : ℝ ↦ |s| ^ α) := by
    refine IsBigO.of_bound (lam ^ α) (Eventually.of_forall fun s ↦ ?_)
    rw [abs_mul, abs_of_pos hlam, Real.mul_rpow hlam.le (abs_nonneg s), Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hlam.le _)
        (Real.rpow_nonneg (abs_nonneg s) _)),
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg s) _)]
  have hscaled := (hcomp.trans_isBigO hbigO).const_mul_left ((v⁻¹) ^ 2)
  refine hscaled.congr' (Eventually.of_forall fun s ↦ ?_) EventuallyEq.rfl
  dsimp only
  rw [abs_mul, abs_of_pos hlam, Real.mul_rpow hlam.le (abs_nonneg s)]
  have h1 : Q * (lam ^ α * |s| ^ α) = |s| ^ α := by rw [← mul_assoc, hQlam, one_mul]
  rw [h1]; field_simp [hv.ne']

private lemma isLittleO_log_decay_rescale {ρ : ℝ → ℝ} {v lam : ℝ} (hlam : 0 < lam)
    (hdec : (fun t : ℝ ↦ ρ t) =o[atTop] (fun t : ℝ ↦ (Real.log t)⁻¹)) :
    (fun s : ℝ ↦ (v⁻¹) ^ 2 * ρ (lam * s)) =o[atTop] (fun s : ℝ ↦ (Real.log s)⁻¹) := by
  have htend : Tendsto (fun s : ℝ ↦ lam * s) atTop atTop :=
    tendsto_id.const_mul_atTop hlam
  have hcomp := (hdec.comp_tendsto htend).const_mul_left ((v⁻¹) ^ 2)
  have hlogO : (fun s : ℝ ↦ (Real.log (lam * s))⁻¹) =O[atTop] (fun s : ℝ ↦ (Real.log s)⁻¹) := by
    refine IsBigO.of_bound 2 ?_
    filter_upwards [eventually_ge_atTop (max (Real.exp (2 * |Real.log lam| + 1)) (Real.exp 1))]
      with s hs
    have hs1 : Real.exp 1 ≤ s := (le_max_right _ _).trans hs
    have hs_pos : 0 < s := (Real.exp_pos 1).trans_le hs1
    have hlog_ge1 : 1 ≤ Real.log s := by
      have := Real.log_le_log (Real.exp_pos 1) hs1; rwa [Real.log_exp] at this
    have hlog_ge2 : 2 * |Real.log lam| + 1 ≤ Real.log s := by
      have := Real.log_le_log (Real.exp_pos _) ((le_max_left _ _).trans hs)
      rwa [Real.log_exp] at this
    have hlog_ls : (1 / 2 : ℝ) * Real.log s ≤ Real.log (lam * s) := by
      rw [Real.log_mul hlam.ne' hs_pos.ne']
      linarith [neg_abs_le (Real.log lam)]
    have hlog_ls_pos : 0 < Real.log (lam * s) := by linarith
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hlog_ls_pos),
      abs_of_pos (inv_pos.mpr (by linarith : 0 < Real.log s))]
    calc (Real.log (lam * s))⁻¹ ≤ ((1 / 2 : ℝ) * Real.log s)⁻¹ :=
          inv_anti₀ (by linarith) hlog_ls
      _ = 2 * (Real.log s)⁻¹ := by field_simp [(by linarith : 0 < Real.log s).ne']
  exact hcomp.trans_isBigO hlogO

end Helpers

/-! ### Full variable-interval Pickands–Piterbarg theorems under Berman's condition -/

section PickandsPiterbarg

private lemma pickands_piterbarg_long_lower_unit
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : ℝ → Ω → ℝ} {ρ : ℝ → ℝ}
    {α S η T_dec t u : ℝ} {m : ℕ}
    (hY : IsCenteredStationaryGaussianProcess Y P ρ) (hρ0 : ρ 0 = 1)
    (hα0 : 0 < α) (hα2 : α ≤ 2) (hS : 0 < S) (hη_pos : 0 < η) (hη_le1 : η ≤ 1)
    (ht : 0 < t) (hu2 : 2 ≤ u) (hu_η : 16 / η ≤ u)
    (hts : Real.exp ((1 / 24 : ℝ) * u ^ 2) < t)
    (hg_dec : max T_dec 2 ≤ Real.exp ((1 / 48 : ℝ) * u ^ 2))
    (hT_dec : ∀ b ≥ T_dec, ‖ρ b‖ ≤ (1 / 96 : ℝ) * ‖(Real.log b)⁻¹‖)
    (hg_ratio : u * Real.exp (-((1 / 48 : ℝ) * u ^ 2)) < η / 16)
    (hrhs_B : (Real.exp 1 * ((((2 ^ m + 1 : ℕ) : ℝ) / S) ^ 2) / (2 * (pickandsConst α) ^ 2)) *
        pickandsPiterbargRHS 1 1 α t u ≤ η / 8)
    (hrhs_9 : pickandsPiterbargRHS 1 1 α t u ≤ η / 9)
    (hpL_lb :
      let L := Real.exp ((1 / 24 : ℝ) * u ^ 2) / u
      let Δ := S * u ^ (-(2 / α))
      let K := ⌊L / Δ⌋₊
      (1 - η / 8) * pickandsPiterbargRHS 1 1 α L u ≤
        P.real {ω | ∃ p : Fin K × Fin (2 ^ m + 1),
          u ≤ Y ((p.1 : ℝ) * Δ + dyadicGridPoint 0 Δ m p.2) ω})
    (hL_upp : P.real {ω | u ≤ sSup ((Y · ω) '' Icc 0 (Real.exp ((1 / 24 : ℝ) * u ^ 2) / u))} ≤
      (3 / 2 : ℝ) * pickandsPiterbargRHS 1 1 α (Real.exp ((1 / 24 : ℝ) * u ^ 2) / u) u) :
    (1 - η / 2) * pickandsPiterbargRHS 1 1 α t u ≤
      P.real {ω | u ≤ sSup ((Y · ω) '' Icc 0 t)} := by
  have : IsProbabilityMeasure P := hY.isProbabilityMeasure
  have hu : 0 < u := by linarith
  have hH_pos : 0 < pickandsConst α := zero_lt_pickandsConst hα0 hα2
  have hrhs_pos := pickandsPiterbargRHS_pos zero_lt_one zero_lt_one hα0 hα2 ht hu
  set T_split : ℝ := Real.exp ((1 / 24 : ℝ) * u ^ 2)
  set L : ℝ := T_split / u
  set g : ℝ := Real.exp ((1 / 48 : ℝ) * u ^ 2)
  set Δ : ℝ := S * u ^ (-(2 / α))
  have hL_pos : 0 < L := div_pos (Real.exp_pos _) hu
  have hg_pos : 0 < g := Real.exp_pos _
  have hLg_pos : 0 < L + g := add_pos hL_pos hg_pos
  have hΔ_pos : 0 < Δ := mul_pos hS (Real.rpow_pos_of_pos hu _)
  have hg_le_L : g ≤ (η / 16) * L := by
    have hratio : g / L = u * Real.exp (-((1 / 48 : ℝ) * u ^ 2)) := by
      dsimp only [g, L, T_split]
      rw [div_div_eq_mul_div, mul_comm, mul_div_assoc, ← Real.exp_sub]; congr 2; ring
    exact (div_le_iff₀ hL_pos).mp (hratio.trans_le hg_ratio.le)
  have hL_le_t : L ≤ (η / 16) * t := by
    have h1 : L * u < t := by dsimp only [L]; rwa [div_mul_cancel₀ _ hu.ne']
    have h2 : (16 / η) * L ≤ L * u := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left hu_η hL_pos.le
    have h3 : (16 / η) * L ≤ t := h2.trans h1.le
    have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ η / 16)
    rwa [← mul_assoc, show (η / 16) * (16 / η) = 1 by field_simp [hη_pos.ne'], one_mul] at h4
  set N : ℕ := ⌊t / (L + g)⌋₊
  have hNL_le_t : (N : ℝ) * L ≤ t := by
    have h1 : (N : ℝ) * (L + g) ≤ t :=
      (le_div_iff₀ hLg_pos).mp (Nat.floor_le (div_nonneg ht.le hLg_pos.le))
    nlinarith only [h1, Nat.cast_nonneg (α := ℝ) N, hg_pos]
  have hNL_ge_t : (1 - η / 8) * t ≤ (N : ℝ) * L := by
    have hfl : t / (L + g) - 1 < (N : ℝ) := Nat.sub_one_lt_floor _
    have hmul : (t / (L + g) - 1) * L ≤ (N : ℝ) * L :=
      mul_le_mul_of_nonneg_right hfl.le hL_pos.le
    have hfrac : (1 - η / 16) * t ≤ t / (L + g) * L := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hLg_pos]
      have h1 : (1 - η / 16) * (L + g) ≤ L := by
        nlinarith only [hg_le_L, hη_pos, hη_le1, hL_pos, hg_pos]
      nlinarith only [mul_le_mul_of_nonneg_left h1 ht.le]
    nlinarith only [hmul, hfrac, hL_le_t]
  -- Disjoint blocks `B a ⊆ [0, t]` separated by gap `g`, and grid points inside each block.
  set K : ℕ := ⌊L / Δ⌋₊
  let B : Fin N → Set ℝ := fun a ↦ Icc ((a : ℝ) * (L + g)) ((a : ℝ) * (L + g) + L)
  let pt₀ : Fin K × Fin (2 ^ m + 1) → ℝ := fun p ↦ (p.1 : ℝ) * Δ + dyadicGridPoint 0 Δ m p.2
  let pt : Fin N → Fin K × Fin (2 ^ m + 1) → ℝ := fun a p ↦ (a : ℝ) * (L + g) + pt₀ p
  have hpt₀_mem (p : Fin K × Fin (2 ^ m + 1)) : pt₀ p ∈ Icc 0 L := by
    have hmem := dyadicGridPoint_mem_Icc hΔ_pos.le m p.2
    have hk_le : ((p.1 : ℝ) + 1) * Δ ≤ L := by
      have h1 : ((p.1 : ℝ) + 1) ≤ (K : ℝ) := by exact_mod_cast Nat.succ_le_of_lt p.1.isLt
      have h2 : (K : ℝ) * Δ ≤ L :=
        (le_div_iff₀ hΔ_pos).mp (Nat.floor_le (div_nonneg hL_pos.le hΔ_pos.le))
      nlinarith only [h1, h2, hΔ_pos]
    exact ⟨add_nonneg (mul_nonneg (Nat.cast_nonneg _) hΔ_pos.le) hmem.1, by linarith [hmem.2]⟩
  have hpt_mem_B (a : Fin N) (p : Fin K × Fin (2 ^ m + 1)) : pt a p ∈ B a := by
    have hp := hpt₀_mem p; exact ⟨by linarith [hp.1], by linarith [hp.2]⟩
  have hpt_mem_t (a : Fin N) (p : Fin K × Fin (2 ^ m + 1)) : pt a p ∈ Icc 0 t := by
    have hmem := hpt_mem_B a p
    have ha1 : ((a : ℝ) + 1) * (L + g) ≤ t := by
      have h1 : ((a : ℝ) + 1) ≤ (N : ℝ) := by exact_mod_cast Nat.succ_le_of_lt a.isLt
      have h2 : (N : ℝ) * (L + g) ≤ t :=
        (le_div_iff₀ hLg_pos).mp (Nat.floor_le (div_nonneg ht.le hLg_pos.le))
      nlinarith only [h1, h2, hLg_pos]
    exact ⟨le_trans (mul_nonneg (Nat.cast_nonneg _) hLg_pos.le) hmem.1,
      hmem.2.trans (by linarith)⟩
  have hsep_B {a b : Fin N} (hab : a ≠ b) {s₁ s₂ : ℝ} (hs₁ : s₁ ∈ B a) (hs₂ : s₂ ∈ B b) :
      g ≤ |s₁ - s₂| := by
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · have h1 : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      have hdiff : g ≤ s₂ - s₁ := by nlinarith only [h1, hs₁.2, hs₂.1, hLg_pos]
      rw [abs_sub_comm]; exact hdiff.trans (le_abs_self _)
    · have h1 : (b : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
      have hdiff : g ≤ s₁ - s₂ := by nlinarith only [h1, hs₁.1, hs₂.2, hLg_pos]
      exact hdiff.trans (le_abs_self _)
  have hB_disj : Pairwise (Disjoint on B) := fun a b hab ↦ Set.disjoint_left.mpr fun s hsa hsb ↦
    by linarith [hsep_B hab hsa hsb, show |s - s| = 0 by simp]
  -- Off-block correlation bound `|ρ s| ≤ δ_cov := (2 * u ^ 2)⁻¹` for `|s| ≥ g`.
  set δ_cov : ℝ := (2 * u ^ 2)⁻¹
  have hδ_cov_nn : 0 ≤ δ_cov := by positivity
  have hδ_cov_le_half : δ_cov ≤ 1 / 2 := by
    dsimp only [δ_cov]; rw [inv_le_comm₀ (by positivity) (by norm_num)]; nlinarith only [hu2]
  have hδ_cov_lt1 : δ_cov < 1 := by linarith
  have hρ_off (s : ℝ) (hs : g ≤ |s|) : |ρ s| ≤ δ_cov := by
    have hbd := hT_dec |s| ((le_max_left _ _).trans (hg_dec.trans hs))
    have hρ_abs : ρ |s| = ρ s := by
      rcases le_or_gt 0 s with hs0 | hs0
      · rw [abs_of_nonneg hs0]
      · rw [abs_of_neg hs0, show -s = 0 - s by ring, ← hY.covariance_eval 0 s, covariance_comm,
          hY.covariance_eval s 0, sub_zero]
    rw [hρ_abs] at hbd
    have hlog_ge : (1 / 48 : ℝ) * u ^ 2 ≤ Real.log |s| := by
      rw [← Real.log_exp ((1 / 48 : ℝ) * u ^ 2)]; exact Real.log_le_log hg_pos hs
    have hlog_pos : 0 < Real.log |s| := by nlinarith only [hlog_ge, hu2]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hlog_pos)] at hbd
    have hinv_le : (Real.log |s|)⁻¹ ≤ ((1 / 48 : ℝ) * u ^ 2)⁻¹ :=
      inv_anti₀ (by positivity) hlog_ge
    calc |ρ s| ≤ (1 / 96 : ℝ) * (Real.log |s|)⁻¹ := hbd
      _ ≤ (1 / 96 : ℝ) * ((1 / 48 : ℝ) * u ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_left hinv_le (by norm_num)
      _ = δ_cov := by dsimp only [δ_cov]; field_simp [hu.ne']; ring
  -- Berman comparison on `I := Fin N × (Fin K × Fin (2 ^ m + 1))`.
  let I := Fin N × (Fin K × Fin (2 ^ m + 1))
  let U : I → Ω → ℝ := fun q ω ↦ Y (pt q.1 q.2) ω
  let Q_pi : Measure (Fin N → Ω) := Measure.pi fun _ : Fin N ↦ P
  let V : I → (Fin N → Ω) → ℝ := fun q ω ↦ indepBlockProcess B Y (pt q.1 q.2) ω
  have hU_gp : IsGaussianProcess U P := hY.isGaussianProcess.comp_right (fun q : I ↦ pt q.1 q.2)
  have hV_gp : IsGaussianProcess V Q_pi :=
    (isGaussianProcess_indepBlockProcess (L := B) hY.isGaussianProcess).comp_right
      (fun q : I ↦ pt q.1 q.2)
  have hberman := berman_comparison_exists_ge_of_block_indep
    (sameBlock := fun q₁ q₂ : I ↦ q₁.1 = q₂.1) hδ_cov_nn hδ_cov_lt1 hU_gp hV_gp
    (fun q ↦ hY.integral_eval _)
    (fun q ↦ integral_indepBlockProcess (L := B) hY.isGaussianProcess hY.integral_eval _)
    (fun q ↦ by
      change cov[Y (pt q.1 q.2), Y (pt q.1 q.2); P] = 1
      rw [hY.covariance_eval, sub_self, hρ0])
    (fun q ↦ by
      change cov[indepBlockProcess B Y (pt q.1 q.2), indepBlockProcess B Y (pt q.1 q.2); Q_pi] = 1
      rw [covariance_indepBlockProcess_same hY.isGaussianProcess hB_disj
        (hpt_mem_B q.1 q.2) (hpt_mem_B q.1 q.2), hY.covariance_eval, sub_self, hρ0])
    (fun q₁ q₂ hsame ↦ by
      change cov[Y (pt q₁.1 q₁.2), Y (pt q₂.1 q₂.2); P] =
        cov[indepBlockProcess B Y (pt q₁.1 q₁.2), indepBlockProcess B Y (pt q₂.1 q₂.2); Q_pi]
      rw [covariance_indepBlockProcess_same hY.isGaussianProcess hB_disj
        (hpt_mem_B q₁.1 q₁.2) (hsame ▸ hpt_mem_B q₂.1 q₂.2)])
    (fun q₁ q₂ hdiff ↦ by
      change cov[indepBlockProcess B Y (pt q₁.1 q₁.2), indepBlockProcess B Y (pt q₂.1 q₂.2);
        Q_pi] = 0
      exact covariance_indepBlockProcess_ne hY.isGaussianProcess hB_disj hdiff
        (hpt_mem_B q₁.1 q₁.2) (hpt_mem_B q₂.1 q₂.2))
    (fun q₁ q₂ hdiff ↦ by
      change |cov[Y (pt q₁.1 q₁.2), Y (pt q₂.1 q₂.2); P]| ≤ δ_cov
      rw [hY.covariance_eval]
      exact hρ_off _ (hsep_B hdiff (hpt_mem_B q₁.1 q₁.2) (hpt_mem_B q₂.1 q₂.2)))
    u
  -- Bound the Berman error term by `(η / 8) * pickandsPiterbargRHS 1 1 α t u`.
  set C_grid : ℝ := ((2 ^ m + 1 : ℕ) : ℝ) / S
  have hcard_le : (Fintype.card I : ℝ) ≤ C_grid * (t * u ^ (2 / α)) := by
    have hcard : (Fintype.card I : ℝ) = (N : ℝ) * (K : ℝ) * ((2 ^ m + 1 : ℕ) : ℝ) := by
      simp [I, Fintype.card_prod]; ring
    have hNKΔ : (N : ℝ) * (K : ℝ) * Δ ≤ t := by
      have hKΔ : (K : ℝ) * Δ ≤ L :=
        (le_div_iff₀ hΔ_pos).mp (Nat.floor_le (div_nonneg hL_pos.le hΔ_pos.le))
      calc (N : ℝ) * (K : ℝ) * Δ = (N : ℝ) * ((K : ℝ) * Δ) := by ring
        _ ≤ (N : ℝ) * L := mul_le_mul_of_nonneg_left hKΔ (Nat.cast_nonneg N)
        _ ≤ t := hNL_le_t
    have hNK : (N : ℝ) * (K : ℝ) ≤ t * u ^ (2 / α) / S := by
      have h1 : (N : ℝ) * (K : ℝ) ≤ t / Δ := (le_div_iff₀ hΔ_pos).mpr hNKΔ
      have h2 : t / Δ = t * u ^ (2 / α) / S := by
        dsimp only [Δ]; rw [Real.rpow_neg hu.le]
        field_simp [hS.ne', (Real.rpow_pos_of_pos hu _).ne']
      rwa [h2] at h1
    rw [hcard]; dsimp only [C_grid]
    calc (N : ℝ) * (K : ℝ) * ((2 ^ m + 1 : ℕ) : ℝ)
        ≤ (t * u ^ (2 / α) / S) * ((2 ^ m + 1 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right hNK (Nat.cast_nonneg _)
      _ = ((2 ^ m + 1 : ℕ) : ℝ) / S * (t * u ^ (2 / α)) := by ring
  have hsqrt_inv : (Real.sqrt (1 - δ_cov ^ 2))⁻¹ ≤ 2 := by
    have h1 : (1 / 4 : ℝ) ≤ 1 - δ_cov ^ 2 := by nlinarith only [hδ_cov_nn, hδ_cov_le_half]
    have h2 : (1 / 2 : ℝ) ≤ Real.sqrt (1 - δ_cov ^ 2) := by
      rw [show (1 / 2 : ℝ) = Real.sqrt (1 / 4) by
        rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt h1
    exact (inv_le_comm₀ (by linarith) (by norm_num)).mpr (by linarith)
  have hexp_bound : Real.exp (-u ^ 2 / (1 + δ_cov)) ≤ Real.exp 1 * Real.exp (-u ^ 2) := by
    have hdiff : -u ^ 2 / (1 + δ_cov) ≤ 1 + (-u ^ 2) := by
      rw [div_le_iff₀ (by linarith : 0 < 1 + δ_cov)]
      have hprod : u ^ 2 * δ_cov = 1 / 2 := by dsimp only [δ_cov]; field_simp [hu.ne']
      nlinarith only [hprod, hδ_cov_nn]
    calc Real.exp (-u ^ 2 / (1 + δ_cov))
        ≤ Real.exp (1 + (-u ^ 2)) := Real.exp_le_exp.mpr hdiff
      _ = Real.exp 1 * Real.exp (-u ^ 2) := Real.exp_add 1 (-u ^ 2)
  have hberman_err :
      (1 / (4 * Real.pi)) * ((Fintype.card I : ℝ) ^ 2) * δ_cov *
          (Real.sqrt (1 - δ_cov ^ 2))⁻¹ * Real.exp (-u ^ 2 / (1 + δ_cov)) ≤
        (η / 8) * pickandsPiterbargRHS 1 1 α t u := by
    have hcard_sq : (Fintype.card I : ℝ) ^ 2 ≤ (C_grid * (t * u ^ (2 / α))) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hcard_le 2
    have hstep1 :
        (1 / (4 * Real.pi)) * ((Fintype.card I : ℝ) ^ 2) * δ_cov *
            (Real.sqrt (1 - δ_cov ^ 2))⁻¹ * Real.exp (-u ^ 2 / (1 + δ_cov)) ≤
          (1 / (4 * Real.pi)) * (C_grid * (t * u ^ (2 / α))) ^ 2 * δ_cov * 2 *
            (Real.exp 1 * Real.exp (-u ^ 2)) := by gcongr
    have hrhs_sq :
        (1 / (4 * Real.pi)) * (C_grid * (t * u ^ (2 / α))) ^ 2 * δ_cov * 2 *
            (Real.exp 1 * Real.exp (-u ^ 2)) =
          (Real.exp 1 * C_grid ^ 2 / (2 * (pickandsConst α) ^ 2)) *
            (pickandsPiterbargRHS 1 1 α t u) ^ 2 := by
      rw [pickandsPiterbargRHS_apply, Real.one_rpow, one_mul, div_one, one_pow, mul_one,
        Real.rpow_sub hu, Real.rpow_one]
      have hexp2 : (Real.exp (-(u ^ 2) / 2)) ^ 2 = Real.exp (-u ^ 2) := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      have hsq2pi : (Real.sqrt (2 * Real.pi)) ^ 2 = 2 * Real.pi := Real.sq_sqrt (by positivity)
      dsimp only [δ_cov]
      have h1 : (((pickandsConst α / Real.sqrt (2 * Real.pi)) * t *
          (u ^ (2 / α) / u) * Real.exp (-(u ^ 2) / 2)) ^ 2) =
          ((pickandsConst α) ^ 2 / (2 * Real.pi)) * t ^ 2 *
            ((u ^ (2 / α)) ^ 2 / u ^ 2) * Real.exp (-u ^ 2) := by
        rw [mul_pow, mul_pow, mul_pow, div_pow, div_pow, hsq2pi, hexp2]
      rw [h1]; field_simp [Real.pi_pos.ne', hH_pos.ne', hu.ne']; ring
    rw [hrhs_sq] at hstep1
    calc (1 / (4 * Real.pi)) * ((Fintype.card I : ℝ) ^ 2) * δ_cov *
          (Real.sqrt (1 - δ_cov ^ 2))⁻¹ * Real.exp (-u ^ 2 / (1 + δ_cov))
        ≤ (Real.exp 1 * C_grid ^ 2 / (2 * (pickandsConst α) ^ 2)) *
            (pickandsPiterbargRHS 1 1 α t u) ^ 2 := hstep1
      _ = ((Real.exp 1 * C_grid ^ 2 / (2 * (pickandsConst α) ^ 2)) *
            pickandsPiterbargRHS 1 1 α t u) *
            pickandsPiterbargRHS 1 1 α t u := by ring
      _ ≤ (η / 8) * pickandsPiterbargRHS 1 1 α t u :=
          mul_le_mul_of_nonneg_right hrhs_B hrhs_pos.le
  -- Independent-block probability `Q_pi(∃ q, u ≤ V q) = 1 - (1 - p_L) ^ N`.
  set p_L : ℝ := P.real {ω | ∃ p : Fin K × Fin (2 ^ m + 1), u ≤ Y (pt₀ p) ω}
  have hpL_nn : 0 ≤ p_L := measureReal_nonneg
  have hpL_le1 : p_L ≤ 1 := (measureReal_mono (subset_univ _)).trans (by simp)
  have hV_prob : Q_pi.real {ω | ∃ q : I, u ≤ V q ω} = 1 - (1 - p_L) ^ N :=
    measureReal_exists_ge_indepBlockProcess hY hB_disj hpt_mem_B
      (fun a ↦ measureReal_exists_ge_shift_eq hY hρ0 pt₀ ((a : ℝ) * (L + g)) u)
  have hpL_ub : p_L ≤ (3 / 2 : ℝ) * pickandsPiterbargRHS 1 1 α L u := by
    have h1 : p_L ≤ P.real {ω | u ≤ sSup ((Y · ω) '' Icc 0 L)} := by
      refine measureReal_mono_ae_pp (hY.ae_continuous.mono fun ω hω ⟨p, hge⟩ ↦ ?_)
      exact hge.trans (le_csSup (isCompact_Icc.image_of_continuousOn hω.continuousOn).bddAbove
        ⟨pt₀ p, hpt₀_mem p, rfl⟩)
    exact h1.trans hL_upp
  have hNpL_lb : (1 - η / 4) * pickandsPiterbargRHS 1 1 α t u ≤ (N : ℝ) * p_L := by
    have hNL_rhs : (1 - η / 8) * pickandsPiterbargRHS 1 1 α t u ≤
        (N : ℝ) * pickandsPiterbargRHS 1 1 α L u := by
      rw [← pickandsPiterbargRHS_mul_time 1 1 α (1 - η / 8) t u,
        ← pickandsPiterbargRHS_mul_time 1 1 α (N : ℝ) L u]
      exact pickandsPiterbargRHS_mono_time hα0 hα2 hu hNL_ge_t
    calc (1 - η / 4) * pickandsPiterbargRHS 1 1 α t u
        ≤ ((1 - η / 8) * (1 - η / 8)) * pickandsPiterbargRHS 1 1 α t u :=
          mul_le_mul_of_nonneg_right (by nlinarith only [hη_pos, hη_le1]) hrhs_pos.le
      _ = (1 - η / 8) * ((1 - η / 8) * pickandsPiterbargRHS 1 1 α t u) := by ring
      _ ≤ (1 - η / 8) * ((N : ℝ) * pickandsPiterbargRHS 1 1 α L u) :=
          mul_le_mul_of_nonneg_left hNL_rhs (by linarith)
      _ = (N : ℝ) * ((1 - η / 8) * pickandsPiterbargRHS 1 1 α L u) := by ring
      _ ≤ (N : ℝ) * p_L := mul_le_mul_of_nonneg_left hpL_lb (Nat.cast_nonneg N)
  have hNpL_ub : (N : ℝ) * p_L ≤ (3 / 2 : ℝ) * pickandsPiterbargRHS 1 1 α t u := by
    have hNL_rhs : (N : ℝ) * pickandsPiterbargRHS 1 1 α L u ≤
        pickandsPiterbargRHS 1 1 α t u := by
      rw [← pickandsPiterbargRHS_mul_time 1 1 α (N : ℝ) L u]
      exact pickandsPiterbargRHS_mono_time hα0 hα2 hu hNL_le_t
    calc (N : ℝ) * p_L ≤ (N : ℝ) * ((3 / 2 : ℝ) * pickandsPiterbargRHS 1 1 α L u) :=
          mul_le_mul_of_nonneg_left hpL_ub (Nat.cast_nonneg N)
      _ = (3 / 2 : ℝ) * ((N : ℝ) * pickandsPiterbargRHS 1 1 α L u) := by ring
      _ ≤ (3 / 2 : ℝ) * pickandsPiterbargRHS 1 1 α t u :=
          mul_le_mul_of_nonneg_left hNL_rhs (by norm_num)
  have hquad : ((N : ℝ) * p_L) ^ 2 / 2 ≤ (η / 8) * pickandsPiterbargRHS 1 1 α t u := by
    have hsq : ((N : ℝ) * p_L) ^ 2 ≤ ((3 / 2 : ℝ) * pickandsPiterbargRHS 1 1 α t u) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg N) hpL_nn) hNpL_ub 2
    have h1 : ((N : ℝ) * p_L) ^ 2 / 2 ≤
        (9 / 8 : ℝ) * (pickandsPiterbargRHS 1 1 α t u) ^ 2 := by nlinarith only [hsq]
    have h2 : (9 / 8 : ℝ) * pickandsPiterbargRHS 1 1 α t u ≤ η / 8 := by linarith
    exact h1.trans (by nlinarith only [h2, hrhs_pos])
  have hV_lb : (1 - 3 * η / 8) * pickandsPiterbargRHS 1 1 α t u ≤
      Q_pi.real {ω | ∃ q : I, u ≤ V q ω} := by
    rw [hV_prob]; linarith [bernoulli_lower_sq hpL_nn hpL_le1 N]
  have hU_lb : (1 - η / 2) * pickandsPiterbargRHS 1 1 α t u ≤
      P.real {ω | ∃ q : I, u ≤ U q ω} := by
    have habs := (abs_le.mp (hberman.trans hberman_err)).1; linarith
  have hU_le_sup : P.real {ω | ∃ q : I, u ≤ U q ω} ≤
      P.real {ω | u ≤ sSup ((Y · ω) '' Icc 0 t)} := by
    refine measureReal_mono_ae_pp (hY.ae_continuous.mono fun ω hω ⟨q, hge⟩ ↦ ?_)
    exact hge.trans (le_csSup (isCompact_Icc.image_of_continuousOn hω.continuousOn).bddAbove
      ⟨pt q.1 q.2, hpt_mem_t q.1 q.2, rfl⟩)
  exact hU_lb.trans hU_le_sup

/-- **Unit-scale Pickands–Piterbarg extreme-value theorem under Berman's condition**:
for a centered unit-variance stationary Gaussian process `Y` with local covariance expansion
`ρ(t) = 1 - |t|^α + o(|t|^α)` (`0 < α ≤ 2`) and Berman's logarithmic decay condition
`ρ(t) = o((log t)⁻¹)` as `t → +∞`, the exceedance probability `P(sup_{s ∈ [0, t]} Y(s) ≥ u)` is
uniformly asymptotic to `pickandsPiterbargRHS 1 1 α t u` over all `t > 0`, `u > 0` with
`(t * u ^ (2 / α))⁻¹ < δ` and `pickandsPiterbargRHS 1 1 α t u < δ`. -/
theorem pickands_piterbarg_unit
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : ℝ → Ω → ℝ} {ρ : ℝ → ℝ}
    {α : ℝ} (hY : IsCenteredStationaryGaussianProcess Y P ρ) (hρ0 : ρ 0 = 1)
    (hα0 : 0 < α) (hα2 : α ≤ 2)
    (hloc : (fun t : ℝ ↦ ρ t - (1 - |t| ^ α)) =o[𝓝 0] (fun t : ℝ ↦ |t| ^ α))
    (hdec : (fun t : ℝ ↦ ρ t) =o[atTop] (fun t : ℝ ↦ (Real.log t)⁻¹)) :
    ∀ ε > 0, ∃ δ > 0, ∀ (t u : ℝ),
      0 < t → 0 < u →
      (t * u ^ (2 / α))⁻¹ < δ →
      pickandsPiterbargRHS 1 1 α t u < δ →
      |P.real {ω | u ≤ sSup ((Y · ω) '' Set.Icc 0 t)} /
          pickandsPiterbargRHS 1 1 α t u - 1| < ε := by
  have : IsProbabilityMeasure P := hY.isProbabilityMeasure
  have hH_pos : 0 < pickandsConst α := zero_lt_pickandsConst hα0 hα2
  intro ε hε
  set η : ℝ := min ε 1
  have hη_pos : 0 < η := lt_min hε zero_lt_one
  have hη_le1 : η ≤ 1 := min_le_right _ _
  have hη_leε : η ≤ ε := min_le_left _ _
  -- Step 1: Extract uniform far-lag separation `ρ t ≤ 1 / 2` from Berman's condition.
  obtain ⟨T_half, hT_half⟩ := eventually_atTop.mp (hdec.bound (by norm_num : (0 : ℝ) < 1 / 2))
  set δ_far : ℝ := max T_half (Real.exp 1)
  have hδ_far_pos : 0 < δ_far := (Real.exp_pos 1).trans_le (le_max_right _ _)
  have hρ_half : ∀ t ≥ δ_far, ρ t ≤ 1 / 2 := fun t ht ↦ by
    have hbd := hT_half t ((le_max_left _ _).trans ht)
    have hlog1 : 1 ≤ Real.log t := by
      have := Real.log_le_log (Real.exp_pos 1) ((le_max_right _ _).trans ht)
      rwa [Real.log_exp] at this
    have hlog_pos : 0 < Real.log t := by linarith
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hlog_pos)] at hbd
    have hinv_le : (Real.log t)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hlog1
    exact (abs_le.mp (hbd.trans (by nlinarith only [hinv_le]))).2
  -- Step 2: Obtain universal upper bound and sub-exponential grid lower bound (`r = 1/2`).
  obtain ⟨M_up, hM_up, u_up, hu_up, hupp⟩ :=
    pickands_piterbarg_upper_unit hY hρ0 hα0 hα2 hloc (η / 2) (half_pos hη_pos)
  obtain ⟨M_L, hM_L, u_L, hu_L, hupp_L⟩ :=
    pickands_piterbarg_upper_unit hY hρ0 hα0 hα2 hloc (1 / 2) (by norm_num)
  obtain ⟨S, hS, m, M_grid, hM_grid, u_grid, hu_grid, hlow_grid⟩ :=
    pickands_piterbarg_grid_lower_subexp_unit hY hρ0 hα0 hα2 hloc
      (r := 1 / 2) (δ := δ_far) (γ := 1 / 12) (by norm_num) (by norm_num) hδ_far_pos hρ_half
      (by norm_num) (η / 8) (by positivity)
  -- Step 3: Extract `T_dec` for the sharp Berman correlation bound `|ρ s| ≤ (2 * u ^ 2)⁻¹`.
  obtain ⟨T_dec, hT_dec⟩ := eventually_atTop.mp (hdec.bound (by norm_num : (0 : ℝ) < 1 / 96))
  -- Step 4: Choose thresholds on `u` for the block/gap scales `T_split`, `L`, `g`.
  have hxe : Tendsto (fun x : ℝ ↦ x * Real.exp (-x)) atTop (𝓝 0) := by
    simpa [pow_one] using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  have htend_L : Tendsto (fun u : ℝ ↦ Real.exp ((1 / 24 : ℝ) * u ^ 2) / u) atTop atTop := by
    have h1 : Tendsto (fun u : ℝ ↦ (u * Real.exp (-((1 / 24 : ℝ) * u ^ 2)))⁻¹) atTop atTop := by
      refine Tendsto.inv_tendsto_nhdsGT_zero ?_
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, eventually_atTop.mpr ⟨1, fun u hu ↦ mul_pos (by linarith) (Real.exp_pos _)⟩⟩
      have hsq : Tendsto (fun u : ℝ ↦ (1 / 24 : ℝ) * u ^ 2) atTop atTop :=
        (tendsto_pow_atTop two_ne_zero).const_mul_atTop (by norm_num)
      have hdom : Tendsto (fun u : ℝ ↦ 24 * (((1 / 24 : ℝ) * u ^ 2) *
          Real.exp (-((1 / 24 : ℝ) * u ^ 2)))) atTop (𝓝 0) := by
        simpa using (hxe.comp hsq).const_mul 24
      refine squeeze_zero' (eventually_atTop.mpr ⟨1, fun u hu ↦ by positivity⟩)
        (eventually_atTop.mpr ⟨1, fun u hu ↦ ?_⟩) hdom
      have : u ≤ 24 * ((1 / 24 : ℝ) * u ^ 2) := by nlinarith only [hu]
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right this (Real.exp_nonneg _)
    refine h1.congr' (eventually_atTop.mpr ⟨1, fun u _ ↦ ?_⟩)
    dsimp only; rw [mul_inv, Real.exp_neg, inv_inv, div_eq_inv_mul]; ring
  have htend_gL : Tendsto (fun u : ℝ ↦ u * Real.exp (-((1 / 48 : ℝ) * u ^ 2))) atTop (𝓝 0) := by
    have hsq : Tendsto (fun u : ℝ ↦ (1 / 48 : ℝ) * u ^ 2) atTop atTop :=
      (tendsto_pow_atTop two_ne_zero).const_mul_atTop (by norm_num)
    have hdom : Tendsto (fun u : ℝ ↦ 48 * (((1 / 48 : ℝ) * u ^ 2) *
        Real.exp (-((1 / 48 : ℝ) * u ^ 2)))) atTop (𝓝 0) := by
      simpa using (hxe.comp hsq).const_mul 48
    refine squeeze_zero' (eventually_atTop.mpr ⟨1, fun u hu ↦ by positivity⟩)
      (eventually_atTop.mpr ⟨1, fun u hu ↦ ?_⟩) hdom
    have : u ≤ 48 * ((1 / 48 : ℝ) * u ^ 2) := by nlinarith only [hu]
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right this (Real.exp_nonneg _)
  have htend_g : Tendsto (fun u : ℝ ↦ Real.exp ((1 / 48 : ℝ) * u ^ 2)) atTop atTop :=
    Real.tendsto_exp_atTop.comp ((tendsto_pow_atTop two_ne_zero).const_mul_atTop (by norm_num))
  obtain ⟨u₁, hu₁⟩ :=
    eventually_atTop.mp (htend_L.eventually (eventually_ge_atTop (max M_grid M_L)))
  obtain ⟨u₂, hu₂⟩ :=
    eventually_atTop.mp (htend_gL.eventually (gt_mem_nhds (by positivity : 0 < η / 16)))
  obtain ⟨u₃, hu₃⟩ := eventually_atTop.mp (htend_g.eventually (eventually_ge_atTop (max T_dec 2)))
  set u₀ : ℝ := max (max (max u_up u_grid) (max u_L (16 / η))) (max (max u₁ u₂) (max u₃ 2))
  have hu₀_ge2 : 2 ≤ u₀ :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  -- Step 5: Assemble `δ > 0`.
  obtain ⟨δ_u, hδ_u, hforce_u⟩ := large_u_of_small_rhs hα0 hα2 (by linarith : 0 < u₀)
  set C_B : ℝ := Real.exp 1 * ((((2 ^ m + 1 : ℕ) : ℝ) / S) ^ 2) / (2 * (pickandsConst α) ^ 2)
  have hCB_nn : 0 ≤ C_B := by positivity
  set M_req : ℝ := max M_up M_grid
  have hM_req_pos : 0 < M_req := lt_of_lt_of_le hM_up (le_max_left _ _)
  set δ : ℝ := min (min δ_u M_req⁻¹) (min ((η / 8) / (C_B + 1)) (η / 9))
  have hδ_pos : 0 < δ := lt_min (lt_min hδ_u (inv_pos.mpr hM_req_pos))
    (lt_min (div_pos (by positivity) (by linarith)) (by positivity))
  refine ⟨δ, hδ_pos, fun t u ht hu hinv hrhs ↦ ?_⟩
  have hδ_u_le : δ ≤ δ_u := (min_le_left _ _).trans (min_le_left _ _)
  have hδ_M_le : δ ≤ M_req⁻¹ := (min_le_left _ _).trans (min_le_right _ _)
  have hδ_B_le : δ ≤ (η / 8) / (C_B + 1) := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_9_le : δ ≤ η / 9 := (min_le_right _ _).trans (min_le_right _ _)
  have hu_ge : u₀ ≤ u := hforce_u t u ht hu (hinv.trans_le hδ_u_le) (hrhs.trans_le hδ_u_le)
  have hu_ge2 : 2 ≤ u := hu₀_ge2.trans hu_ge
  have hu_ge_up : u_up ≤ u :=
    ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hu_ge
  have hu_ge_grid : u_grid ≤ u :=
    ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hu_ge
  have hu_ge_L : u_L ≤ u :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hu_ge
  have hu_ge_η : 16 / η ≤ u :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hu_ge
  have hu_ge1 : u₁ ≤ u :=
    ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hu_ge
  have hu_ge2' : u₂ ≤ u :=
    ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hu_ge
  have hu_ge3 : u₃ ≤ u :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hu_ge
  have htu_pos : 0 < t * u ^ (2 / α) := mul_pos ht (Real.rpow_pos_of_pos hu _)
  have hM_req : M_req ≤ t * u ^ (2 / α) :=
    ((inv_lt_inv₀ htu_pos hM_req_pos).mp (hinv.trans_le hδ_M_le)).le
  have hrhs_pos := pickandsPiterbargRHS_pos zero_lt_one zero_lt_one hα0 hα2 ht hu
  have hub : P.real {ω | u ≤ sSup ((Y · ω) '' Set.Icc 0 t)} ≤
      (1 + η / 2) * pickandsPiterbargRHS 1 1 α t u :=
    hupp t u ht hu_ge_up ((le_max_left _ _).trans hM_req)
  set T_split : ℝ := Real.exp ((1 / 24 : ℝ) * u ^ 2)
  have hlb : (1 - η / 2) * pickandsPiterbargRHS 1 1 α t u ≤
      P.real {ω | u ≤ sSup ((Y · ω) '' Set.Icc 0 t)} := by
    by_cases hts : t ≤ T_split
    · set Δ : ℝ := S * u ^ (-(2 / α))
      have hΔ_pos : 0 < Δ := mul_pos hS (Real.rpow_pos_of_pos hu _)
      have htexp : t ≤ Real.exp ((1 / 12 : ℝ) * u ^ 2) :=
        hts.trans (Real.exp_le_exp.mpr (by nlinarith only [sq_nonneg u]))
      have hgrid := hlow_grid t u ht hu_ge_grid ((le_max_right _ _).trans hM_req) htexp
      dsimp only at hgrid
      set K : ℕ := ⌊t / Δ⌋₊
      have hgrid_le : P.real {ω | ∃ p : Fin K × Fin (2 ^ m + 1),
          u ≤ Y ((p.1 : ℝ) * Δ + dyadicGridPoint 0 Δ m p.2) ω} ≤
          P.real {ω | u ≤ sSup ((Y · ω) '' Icc 0 t)} := by
        refine measureReal_mono_ae_pp (hY.ae_continuous.mono fun ω hω ⟨⟨k, j⟩, hge⟩ ↦ ?_)
        have hmem := dyadicGridPoint_mem_Icc hΔ_pos.le m j
        have hk_le : ((k : ℝ) + 1) * Δ ≤ t := by
          have h1 : ((k : ℝ) + 1) ≤ (K : ℝ) := by exact_mod_cast Nat.succ_le_of_lt k.isLt
          have h2 : (K : ℝ) * Δ ≤ t :=
            (le_div_iff₀ hΔ_pos).mp (Nat.floor_le (div_nonneg ht.le hΔ_pos.le))
          nlinarith only [h1, h2, hΔ_pos]
        exact hge.trans (le_csSup (isCompact_Icc.image_of_continuousOn hω.continuousOn).bddAbove
          ⟨(k : ℝ) * Δ + dyadicGridPoint 0 Δ m j,
            ⟨add_nonneg (mul_nonneg (Nat.cast_nonneg _) hΔ_pos.le) hmem.1, by linarith [hmem.2]⟩,
            rfl⟩)
      exact (mul_le_mul_of_nonneg_right (by linarith) hrhs_pos.le).trans (hgrid.trans hgrid_le)
    · push Not at hts
      set L : ℝ := T_split / u
      have hL_pos : 0 < L := div_pos (Real.exp_pos _) hu
      have hL_exp : L ≤ Real.exp ((1 / 12 : ℝ) * u ^ 2) :=
        (div_le_self (Real.exp_pos _).le (by linarith)).trans
          (Real.exp_le_exp.mpr (by nlinarith only [sq_nonneg u]))
      have hL_scale : max M_grid M_L ≤ L * u ^ (2 / α) :=
        (hu₁ u hu_ge1).trans (le_mul_of_one_le_right hL_pos.le
          (Real.one_le_rpow (by linarith) (by positivity)))
      have hCB_rhs : C_B * pickandsPiterbargRHS 1 1 α t u ≤ η / 8 := by
        calc C_B * pickandsPiterbargRHS 1 1 α t u ≤ C_B * δ :=
              mul_le_mul_of_nonneg_left hrhs.le hCB_nn
          _ ≤ C_B * ((η / 8) / (C_B + 1)) := mul_le_mul_of_nonneg_left hδ_B_le hCB_nn
          _ = (C_B / (C_B + 1)) * (η / 8) := by ring
          _ ≤ 1 * (η / 8) :=
              mul_le_mul_of_nonneg_right ((div_le_one (by linarith)).mpr (by linarith))
                (by positivity)
          _ = η / 8 := one_mul _
      have hL_upp_bound := hupp_L L u hL_pos hu_ge_L ((le_max_right _ _).trans hL_scale)
      exact pickands_piterbarg_long_lower_unit hY hρ0 hα0 hα2 hS hη_pos hη_le1 ht hu_ge2
        hu_ge_η hts (hu₃ u hu_ge3) hT_dec (hu₂ u hu_ge2') hCB_rhs (hrhs.le.trans hδ_9_le)
        (hlow_grid L u hL_pos hu_ge_grid ((le_max_left _ _).trans hL_scale) hL_exp)
        (by linarith [hL_upp_bound])
  rw [abs_lt]
  constructor
  · linarith [(le_div_iff₀ hrhs_pos).mpr hlb]
  · linarith [(div_le_iff₀ hrhs_pos).mpr hub]

/-- **General `(v, Q)` uniform Pickands–Piterbarg extreme-value theorem under Berman's
condition**: for a centered stationary Gaussian process `Y` with variance `ρ(0) = v ^ 2`, local
covariance expansion `ρ(t) = v ^ 2 * (1 - Q * |t| ^ α + o(|t| ^ α))` (`v > 0`, `Q > 0`,
`0 < α ≤ 2`), and Berman's logarithmic decay condition `ρ(t) = o((log t)⁻¹)` as `t → +∞`, the
exceedance probability `P(sup_{s ∈ [0, t]} Y(s) ≥ x)` is uniformly asymptotic to
`pickandsPiterbargRHS v Q α t x` over all `t > 0`, `x > 0` with `(t * x ^ (2 / α))⁻¹ < δ` and
`pickandsPiterbargRHS v Q α t x < δ`. -/
theorem pickands_piterbarg_uniform
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : ℝ → Ω → ℝ} {ρ : ℝ → ℝ}
    {v Q α : ℝ} (hY : IsCenteredStationaryGaussianProcess Y P ρ)
    (hv : 0 < v) (hQ : 0 < Q) (hα0 : 0 < α) (hα2 : α ≤ 2)
    (hρ0 : ρ 0 = v ^ 2)
    (hloc : (fun t : ℝ ↦ ρ t - v ^ 2 * (1 - Q * |t| ^ α)) =o[𝓝 0] (fun t : ℝ ↦ |t| ^ α))
    (hdec : (fun t : ℝ ↦ ρ t) =o[atTop] (fun t : ℝ ↦ (Real.log t)⁻¹)) :
    ∀ ε > 0, ∃ δ > 0, ∀ (t x : ℝ),
      0 < t → 0 < x →
      (t * x ^ (2 / α))⁻¹ < δ →
      pickandsPiterbargRHS v Q α t x < δ →
      |P.real {ω | x ≤ sSup ((Y · ω) '' Set.Icc 0 t)} /
          pickandsPiterbargRHS v Q α t x - 1| < ε := by
  set lam : ℝ := Q ^ (-(1 / α))
  have hlam : 0 < lam := Real.rpow_pos_of_pos hQ _
  have hlam_inv : lam⁻¹ = Q ^ (1 / α) := by simp only [lam, Real.rpow_neg hQ.le, inv_inv]
  set Y' : ℝ → Ω → ℝ := fun s ω ↦ v⁻¹ * Y (lam * s) ω
  set ρ' : ℝ → ℝ := fun s ↦ (v⁻¹) ^ 2 * ρ (lam * s)
  have hY' : IsCenteredStationaryGaussianProcess Y' P ρ' := hY.rescale v⁻¹ lam
  have hρ'0 : ρ' 0 = 1 := by simp [ρ', hρ0, hv.ne']
  have hloc' : (fun s : ℝ ↦ ρ' s - (1 - |s| ^ α)) =o[𝓝 0] (fun s : ℝ ↦ |s| ^ α) :=
    isLittleO_local_rescale_pp hv hQ hα0 hloc
  have hdec' : (fun s : ℝ ↦ ρ' s) =o[atTop] (fun s : ℝ ↦ (Real.log s)⁻¹) :=
    isLittleO_log_decay_rescale hlam hdec
  intro ε hε
  obtain ⟨δ', hδ', hunit⟩ := pickands_piterbarg_unit hY' hρ'0 hα0 hα2 hloc' hdec' ε hε
  have hQpow : 0 < Q ^ (1 / α) := Real.rpow_pos_of_pos hQ _
  have hvpow : 0 < v ^ (2 / α) := Real.rpow_pos_of_pos hv _
  set δ : ℝ := min δ' (δ' * Q ^ (1 / α) / v ^ (2 / α))
  refine ⟨δ, lt_min hδ' (by positivity), fun t x ht hx hinv hrhs ↦ ?_⟩
  set t' : ℝ := Q ^ (1 / α) * t
  set u : ℝ := x / v
  have ht' : 0 < t' := mul_pos hQpow ht
  have hu : 0 < u := div_pos hx hv
  have hinv' : (t' * u ^ (2 / α))⁻¹ < δ' := by
    have hpow : u ^ (2 / α) = x ^ (2 / α) / v ^ (2 / α) := Real.div_rpow hx.le hv.le _
    have hrew : (t' * u ^ (2 / α))⁻¹ = (v ^ (2 / α) / Q ^ (1 / α)) * (t * x ^ (2 / α))⁻¹ := by
      dsimp only [t']; rw [hpow]; field_simp [hQpow.ne', hvpow.ne', ht.ne',
        (Real.rpow_pos_of_pos hx _).ne']
    rw [hrew]
    have hlt : (t * x ^ (2 / α))⁻¹ < δ' * Q ^ (1 / α) / v ^ (2 / α) :=
      hinv.trans_le (min_le_right _ _)
    calc (v ^ (2 / α) / Q ^ (1 / α)) * (t * x ^ (2 / α))⁻¹
        < (v ^ (2 / α) / Q ^ (1 / α)) * (δ' * Q ^ (1 / α) / v ^ (2 / α)) :=
          mul_lt_mul_of_pos_left hlt (div_pos hvpow hQpow)
      _ = δ' := by field_simp [hvpow.ne', hQpow.ne']
  have hrhs' : pickandsPiterbargRHS 1 1 α t' u < δ' := by
    rw [pickandsPiterbargRHS_rescale]; exact hrhs.trans_le (min_le_left _ _)
  have hres := hunit t' u ht' hu hinv' hrhs'
  rw [pickandsPiterbargRHS_rescale, show t' = lam⁻¹ * t by rw [hlam_inv],
    measureReal_sSup_Icc_rescale_pp hY hv hlam ht.le] at hres
  exact hres

/-- **Filter-limit Pickands–Piterbarg extreme-value theorem under Berman's condition**:
along any filter `l` on `ι` and families `t x : ι → ℝ` that are eventually positive with
`t i * (x i) ^ (2 / α) → +∞` and `pickandsPiterbargRHS v Q α (t i) (x i) → 0`, the ratio
`P(sup_{s ∈ [0, t i]} Y(s) ≥ x i) / pickandsPiterbargRHS v Q α (t i) (x i)` converges to `1`. -/
theorem pickands_piterbarg_tendsto
    {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : ℝ → Ω → ℝ} {ρ : ℝ → ℝ}
    {v Q α : ℝ} {l : Filter ι} {t x : ι → ℝ}
    (hY : IsCenteredStationaryGaussianProcess Y P ρ)
    (hv : 0 < v) (hQ : 0 < Q) (hα0 : 0 < α) (hα2 : α ≤ 2)
    (hρ0 : ρ 0 = v ^ 2)
    (hloc : (fun s : ℝ ↦ ρ s - v ^ 2 * (1 - Q * |s| ^ α)) =o[𝓝 0] (fun s : ℝ ↦ |s| ^ α))
    (hdec : (fun s : ℝ ↦ ρ s) =o[atTop] (fun s : ℝ ↦ (Real.log s)⁻¹))
    (hpos : ∀ᶠ i in l, 0 < t i ∧ 0 < x i)
    (h_scale : Tendsto (fun i ↦ t i * (x i) ^ (2 / α)) l atTop)
    (h_rhs : Tendsto (fun i ↦ pickandsPiterbargRHS v Q α (t i) (x i)) l (𝓝 0)) :
    Tendsto (fun i ↦ P.real {ω | x i ≤ sSup ((Y · ω) '' Set.Icc 0 (t i))} /
        pickandsPiterbargRHS v Q α (t i) (x i)) l (𝓝 1) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hunif⟩ := pickands_piterbarg_uniform hY hv hQ hα0 hα2 hρ0 hloc hdec ε hε
  have h1 : ∀ᶠ i in l, δ⁻¹ < t i * (x i) ^ (2 / α) :=
    h_scale.eventually (eventually_gt_atTop δ⁻¹)
  have h2 : ∀ᶠ i in l, pickandsPiterbargRHS v Q α (t i) (x i) < δ :=
    h_rhs.eventually (gt_mem_nhds hδ)
  filter_upwards [hpos, h1, h2] with i ⟨ht, hx⟩ hsc hrhs
  have hinv : (t i * (x i) ^ (2 / α))⁻¹ < δ :=
    (inv_lt_comm₀ (mul_pos ht (Real.rpow_pos_of_pos hx _)) hδ).mpr hsc
  simpa only [Real.dist_eq] using hunif (t i) (x i) ht hx hinv hrhs

end PickandsPiterbarg

/-! ### Stationary Ornstein–Uhlenbeck witnesses -/

section OrnsteinUhlenbeckWitness

private lemma ornsteinUhlenbeck_isLittleO_log_inv :
    (fun t : ℝ ↦ Real.exp (-|t|)) =o[atTop] (fun t : ℝ ↦ (Real.log t)⁻¹) := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [ornsteinUhlenbeck_log_decay.eventually (gt_mem_nhds hc),
    eventually_ge_atTop (Real.exp 1)] with t ht hte
  have hlog_pos : 0 < Real.log t := by
    have := Real.log_le_log (Real.exp_pos 1) hte
    rw [Real.log_exp] at this; linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    abs_of_pos (inv_pos.mpr hlog_pos)]
  exact (le_mul_inv_iff₀ hlog_pos).mpr ht.le

/-- **Uniform Pickands–Piterbarg asymptotic for the stationary Ornstein–Uhlenbeck process**
(`v = 1`, `Q = 1`, `α = 1`, `ρ(t) = exp (-|t|)`). -/
theorem ornsteinUhlenbeck_pickands_piterbarg_uniform
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {U : ℝ → Ω → ℝ}
    (hU : IsCenteredStationaryGaussianProcess U P (fun t ↦ Real.exp (-|t|))) :
    ∀ ε > 0, ∃ δ > 0, ∀ (t x : ℝ),
      0 < t → 0 < x →
      (t * x ^ (2 : ℝ))⁻¹ < δ →
      pickandsPiterbargRHS 1 1 1 t x < δ →
      |P.real {ω | x ≤ sSup ((U · ω) '' Set.Icc 0 t)} /
          pickandsPiterbargRHS 1 1 1 t x - 1| < ε := by
  have hloc : (fun t : ℝ ↦ Real.exp (-|t|) - (1 : ℝ) ^ 2 * (1 - 1 * |t| ^ (1 : ℝ))) =o[𝓝 0]
      (fun t : ℝ ↦ |t| ^ (1 : ℝ)) := by
    simpa [Real.rpow_one] using ornsteinUhlenbeck_local_cov
  simpa [div_one] using pickands_piterbarg_uniform hU zero_lt_one zero_lt_one zero_lt_one
    (by norm_num : (1 : ℝ) ≤ 2) (by simp) hloc ornsteinUhlenbeck_isLittleO_log_inv

/-- **Filter-limit Pickands–Piterbarg asymptotic for the stationary Ornstein–Uhlenbeck process**
(`v = 1`, `Q = 1`, `α = 1`, `ρ(t) = exp (-|t|)`). -/
theorem ornsteinUhlenbeck_pickands_piterbarg_tendsto
    {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {U : ℝ → Ω → ℝ}
    {l : Filter ι} {t x : ι → ℝ}
    (hU : IsCenteredStationaryGaussianProcess U P (fun t ↦ Real.exp (-|t|)))
    (hpos : ∀ᶠ i in l, 0 < t i ∧ 0 < x i)
    (h_scale : Tendsto (fun i ↦ t i * (x i) ^ (2 : ℝ)) l atTop)
    (h_rhs : Tendsto (fun i ↦ pickandsPiterbargRHS 1 1 1 (t i) (x i)) l (𝓝 0)) :
    Tendsto (fun i ↦ P.real {ω | x i ≤ sSup ((U · ω) '' Set.Icc 0 (t i))} /
        pickandsPiterbargRHS 1 1 1 (t i) (x i)) l (𝓝 1) := by
  have hloc : (fun s : ℝ ↦ Real.exp (-|s|) - (1 : ℝ) ^ 2 * (1 - 1 * |s| ^ (1 : ℝ))) =o[𝓝 0]
      (fun s : ℝ ↦ |s| ^ (1 : ℝ)) := by
    simpa [Real.rpow_one] using ornsteinUhlenbeck_local_cov
  exact pickands_piterbarg_tendsto hU zero_lt_one zero_lt_one zero_lt_one
    (by norm_num : (1 : ℝ) ≤ 2) (by simp) hloc ornsteinUhlenbeck_isLittleO_log_inv
    hpos (by simpa [div_one] using h_scale) h_rhs

/-- **Non-vacuity witness for the Pickands–Piterbarg theorem**: there exists a probability space
supporting an everywhere-continuous stationary Ornstein–Uhlenbeck process `U` with covariance
`t ↦ exp (-|t|)` satisfying the uniform Pickands–Piterbarg extreme-value asymptotic. -/
theorem exists_ornsteinUhlenbeck_pickands_piterbarg :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (U : ℝ → Ω → ℝ),
      IsCenteredStationaryGaussianProcess U P (fun t ↦ Real.exp (-|t|)) ∧
      (∀ ω, Continuous (U · ω)) ∧
      ∀ ε > 0, ∃ δ > 0, ∀ (t x : ℝ),
        0 < t → 0 < x →
        (t * x ^ (2 : ℝ))⁻¹ < δ →
        pickandsPiterbargRHS 1 1 1 t x < δ →
        |P.real {ω | x ≤ sSup ((U · ω) '' Set.Icc 0 t)} /
            pickandsPiterbargRHS 1 1 1 t x - 1| < ε := by
  obtain ⟨Ω, mΩ, P, hP, U, hU, hcont⟩ := exists_stationaryOrnsteinUhlenbeck
  exact ⟨Ω, mΩ, P, hP, U, hU, hcont, ornsteinUhlenbeck_pickands_piterbarg_uniform hU⟩

end OrnsteinUhlenbeckWitness

end ProbabilityTheory

end
