module

public import PaperLib.Probability.LevyProcess.Basic
public import Mathlib.Probability.Distributions.Exponential
public import TauCeti.Analysis.CompletelyMonotone.Bernstein.LevyKhintchine.Basic

import PaperLib.Analysis.FractionalCalculus.BernsteinConvolution.Basic
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Inverse Subordinators and Exponential-Horizon Distribution Identities

Develops pathwise and stochastic inverse subordinators
`L(t) = sInf {x : ℝ | 0 ≤ x ∧ t ≤ H x}` on `[0, ∞)` attached to subordinators `H` with
Laplace exponent `f(λ) = b λ + ∫_{[0, ∞)} (1 - exp (-λ x)) dν(x)`, establishing order
characterizations, left-continuity, almost-sure path continuity under strict monotonicity,
joint measurability, integrability, continuity of expectations, the exponential-horizon law
`expMeasure (f λ)`, and constructive positive and negative witnesses.

## Main declarations

- `ProbabilityTheory.inversePath`, `ProbabilityTheory.inversePath_le_iff`,
  `ProbabilityTheory.lt_inversePath_iff`, `ProbabilityTheory.tendsto_inversePath_nhdsLT`,
  `ProbabilityTheory.continuousOn_inversePath_of_strictMonoOn`: deterministic first-passage
  inverse paths, order characterization, left-continuity, and path continuity.
- `ProbabilityTheory.inverseSubordinator`,
  `ProbabilityTheory.IsSubordinator.measurable_inverseSubordinator`,
  `ProbabilityTheory.IsSubordinator.measurable_uncurry_inverseSubordinator`: stochastic inverse
  subordinator and joint measurability.
- `ProbabilityTheory.HasBernsteinSubordinatorLaw`,
  `ProbabilityTheory.HasZeroDriftSubordinatorLaw.hasBernsteinSubordinatorLaw_add_mul`,
  `ProbabilityTheory.hasBernsteinSubordinatorLaw_prmSubordinator_add_mul`,
  `ProbabilityTheory.exists_hasBernsteinSubordinatorLaw`: general Bernstein subordinators with
  drift `b ≥ 0` and Lévy measure `ν` on `ℝ≥0`, plus canonical PRM witnesses.
- `ProbabilityTheory.HasBernsteinSubordinatorLaw.ae_strictMonoOn`,
  `ProbabilityTheory.HasBernsteinSubordinatorLaw.ae_continuousOn_inverseSubordinator`,
  `ProbabilityTheory.HasBernsteinSubordinatorLaw.integrable_inverseSubordinator`,
  `ProbabilityTheory.HasBernsteinSubordinatorLaw.continuousOn_integral_inverseSubordinator`:
  almost-sure strict monotonicity, inverse path continuity, integrability, and continuity of
  expectations.
- `ProbabilityTheory.HasBernsteinSubordinatorLaw.map_prod_expMeasure_inverseSubordinator`:
  exponential-horizon distribution identity `L_H(τ) ~ Exp(f₀ λ)`.
- `ProbabilityTheory.hasBernsteinSubordinatorLaw_prmSubordinator_zero_drift_one`,
  `ProbabilityTheory.hasBernsteinSubordinatorLaw_unitPoissonProcess`,
  `ProbabilityTheory.not_ae_strictMonoOn_unitPoissonProcess`: concrete positive-drift and
  compound-Poisson sharpness witnesses.

## References

* Fabrizio Cinque, Enzo Orsingher, *Interacting point processes*, arXiv:2510.12531 (2025)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

section Helpers

private lemma continuousWithinAt_Ici_of_isCadlag_aux {h : ℝ → ℝ}
    (hh : IsCadlag (fun x : ℝ≥0 ↦ h (x : ℝ))) {x : ℝ} (hx : 0 ≤ x) :
    ContinuousWithinAt h (Ici x) x := by
  let x₀ : ℝ≥0 := Real.toNNReal x
  have hrc : ContinuousWithinAt (fun s : ℝ≥0 ↦ h (s : ℝ)) (Ici x₀) x₀ := by
    rw [← Ioi_union_left, continuousWithinAt_union]
    exact ⟨hh.isRightContinuous x₀, continuousWithinAt_singleton⟩
  simpa [ContinuousWithinAt, x₀, Real.coe_toNNReal x hx] using
    (hrc.tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨(continuous_real_toNNReal.tendsto x).mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun _ (hs : x ≤ _) ↦ Real.toNNReal_le_toNNReal hs⟩)).congr'
    (eventually_nhdsWithin_of_forall fun s (hs : x ≤ s) ↦ by
      simp [Real.coe_toNNReal s (hx.trans hs)])

private lemma bernsteinLevyKhintchineExponent_pos_aux {b : ℝ} (hb : 0 ≤ b) {ν : Measure ℝ≥0}
    (hν : TauCeti.IsBernsteinLevyMeasure ν) (hne : 0 < b ∨ ν (Ioi 0) ≠ 0)
    {lam : ℝ} (hlam : 0 < lam) :
    0 < TauCeti.bernsteinLevyKhintchineExponent 0 b ν lam := by
  rw [TauCeti.bernsteinLevyKhintchineExponent_apply, zero_add]
  rcases hne with hb_pos | hν_ne
  · linarith [mul_pos hb_pos hlam, TauCeti.bernsteinLevyJumpExponent_nonneg ν hlam.le]
  · have hjump : 0 < TauCeti.bernsteinLevyJumpExponent ν lam := by
      rw [TauCeti.bernsteinLevyJumpExponent_apply]
      have hint := TauCeti.integrable_one_sub_exp_neg_mul_of_integrable_min_one
        hν.integrable_min_one hlam.le
      rw [integral_pos_iff_support_of_nonneg_ae
        (Eventually.of_forall fun w ↦ sub_nonneg.mpr (TauCeti.exp_neg_mul_le_one hlam.le w)) hint]
      have hsupp : Function.support (fun w : ℝ≥0 ↦ 1 - Real.exp (-(lam * (w : ℝ)))) = Ioi 0 := by
        ext w; rw [Function.mem_support, mem_Ioi]
        refine ⟨fun hne0 ↦ ?_, fun hw ↦ ?_⟩
        · by_contra hw0
          have hwz : w = 0 := le_antisymm (not_lt.mp hw0) bot_le
          simp [hwz] at hne0
        · have hexp : Real.exp (-(lam * (w : ℝ))) < 1 :=
            Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos hlam (NNReal.coe_pos.mpr hw)))
          linarith
      rw [hsupp]
      exact pos_iff_ne_zero.mpr hν_ne
    linarith [mul_nonneg hb hlam.le]

/-- Strict positivity of `TauCeti.bernsteinLevyKhintchineExponent a b ν lam` at `lam > 0` for any
nontrivial Bernstein triplet `(a, b, ν)` (`a > 0`, `b > 0`, or `ν (Ioi 0) ≠ 0`). -/
theorem bernsteinLevyKhintchineExponent_pos {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {ν : Measure ℝ≥0} (hν : TauCeti.IsBernsteinLevyMeasure ν)
    (hne : 0 < a ∨ 0 < b ∨ ν (Ioi 0) ≠ 0) {lam : ℝ} (hlam : 0 < lam) :
    0 < TauCeti.bernsteinLevyKhintchineExponent a b ν lam := by
  rw [TauCeti.bernsteinLevyKhintchineExponent_apply]
  rcases hne with ha_pos | hne₀
  · linarith [mul_nonneg hb hlam.le, TauCeti.bernsteinLevyJumpExponent_nonneg ν hlam.le]
  · have hpos := bernsteinLevyKhintchineExponent_pos_aux hb hν hne₀ hlam
    rw [TauCeti.bernsteinLevyKhintchineExponent_apply, zero_add] at hpos
    linarith

private lemma tendsto_bernsteinLevyKhintchineExponent_atTop_aux {b : ℝ} (hb : 0 ≤ b)
    {ν : Measure ℝ≥0} (hν : TauCeti.IsBernsteinLevyMeasure ν)
    (hne : 0 < b ∨ ν (Ioi 0) = ⊤) :
    Tendsto (TauCeti.bernsteinLevyKhintchineExponent 0 b ν) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro M
  rcases hne with hb_pos | hν_top
  · refine ⟨max 0 (M / b), fun lam hlam ↦ ?_⟩
    rw [TauCeti.bernsteinLevyKhintchineExponent_apply, zero_add]
    have hlam0 : 0 ≤ lam := (le_max_left 0 (M / b)).trans hlam
    have h1 : M ≤ lam * b := (div_le_iff₀ hb_pos).mp ((le_max_right 0 (M / b)).trans hlam)
    linarith [TauCeti.bernsteinLevyJumpExponent_nonneg ν hlam0]
  · have hsup : ⨆ n : ℕ, ν (Ioi (((n : ℝ≥0) + 1)⁻¹)) = ⊤ := by
      have hunion : ⋃ n : ℕ, Ioi (((n : ℝ≥0) + 1)⁻¹) = Ioi (0 : ℝ≥0) := by
        ext w; simp only [mem_iUnion, mem_Ioi]
        refine ⟨fun ⟨n, hn⟩ ↦ lt_trans (by positivity) hn, fun hw ↦ ?_⟩
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (NNReal.coe_pos.mpr hw)
        refine ⟨n, ?_⟩
        rw [← NNReal.coe_lt_coe]
        simpa [one_div] using hn
      have hmono : Monotone fun n : ℕ ↦ Ioi (((n : ℝ≥0) + 1)⁻¹) := fun m n hmn ↦
        Ioi_subset_Ioi (inv_anti₀ (by positivity) (by gcongr))
      rw [← hmono.measure_iUnion, hunion, hν_top]
    obtain ⟨n, hn⟩ : ∃ n : ℕ, ENNReal.ofReal (2 * max M 1) < ν (Ioi (((n : ℝ≥0) + 1)⁻¹)) := by
      by_contra hle; push Not at hle
      have hle_sup : ⨆ n : ℕ, ν (Ioi (((n : ℝ≥0) + 1)⁻¹)) ≤ ENNReal.ofReal (2 * max M 1) :=
        iSup_le hle
      rw [hsup] at hle_sup
      exact ENNReal.ofReal_ne_top (top_le_iff.mp hle_sup)
    let c : ℝ≥0 := ((n : ℝ≥0) + 1)⁻¹
    have hc_pos : 0 < (c : ℝ) := by positivity
    have hfin : ν (Ioi c) < ⊤ := by
      simpa [Real.toNNReal_coe] using MeasureTheory.bernsteinTail_measure_Ioi_lt_top hν hc_pos
    have hc_real : 2 * max M 1 ≤ (ν (Ioi c)).toReal := by
      have hle := ENNReal.toReal_mono hfin.ne hn.le
      rwa [ENNReal.toReal_ofReal (by positivity)] at hle
    refine ⟨Real.log 2 / c, fun lam hlam ↦ ?_⟩
    have hlam_pos : 0 ≤ lam := (div_nonneg (Real.log_nonneg one_le_two) hc_pos.le).trans hlam
    have hlam_c : Real.log 2 ≤ lam * (c : ℝ) := (div_le_iff₀ hc_pos).mp hlam
    have hexp_c : Real.exp (-(lam * (c : ℝ))) ≤ 1 / 2 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      simpa [Real.exp_log two_pos] using Real.exp_le_exp.mpr hlam_c
    have hint := TauCeti.integrable_one_sub_exp_neg_mul_of_integrable_min_one
      hν.integrable_min_one hlam_pos
    have hnn : ∀ w : ℝ≥0, 0 ≤ 1 - Real.exp (-(lam * (w : ℝ))) := fun w ↦
      sub_nonneg.mpr (TauCeti.exp_neg_mul_le_one hlam_pos w)
    have hset : (1 / 2 : ℝ) * (ν (Ioi c)).toReal ≤
        ∫ w in Ioi c, (1 - Real.exp (-(lam * (w : ℝ)))) ∂ν := by
      have hconst : (1 / 2 : ℝ) * (ν (Ioi c)).toReal = ∫ _ in Ioi c, (1 / 2 : ℝ) ∂ν := by
        rw [setIntegral_const, smul_eq_mul, measureReal_def, mul_comm]
      rw [hconst]
      refine setIntegral_mono_on (integrableOn_const (hs := hfin.ne)) hint.integrableOn
        measurableSet_Ioi fun w (hw : c < w) ↦ ?_
      have hexp_w : Real.exp (-(lam * (w : ℝ))) ≤ Real.exp (-(lam * (c : ℝ))) :=
        Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hw.le)
          hlam_pos))
      linarith
    have hle_full : ∫ w in Ioi c, (1 - Real.exp (-(lam * (w : ℝ)))) ∂ν ≤
        TauCeti.bernsteinLevyJumpExponent ν lam := by
      rw [TauCeti.bernsteinLevyJumpExponent_apply]
      exact setIntegral_le_integral hint (Eventually.of_forall hnn)
    rw [TauCeti.bernsteinLevyKhintchineExponent_apply, zero_add]
    have hM : M ≤ (1 / 2 : ℝ) * (ν (Ioi c)).toReal := by linarith [le_max_left M 1]
    linarith [mul_nonneg hb hlam_pos]

end Helpers

/-! ### Pathwise Inverse Subordinator -/

section PathwiseInverse

/-- Pathwise first-passage inverse of `h : ℝ → ℝ`: `sInf {x : ℝ | 0 ≤ x ∧ t ≤ h x}`. -/
def inversePath (h : ℝ → ℝ) (t : ℝ) : ℝ := sInf {x : ℝ | 0 ≤ x ∧ t ≤ h x}

/-- Defining equation for `ProbabilityTheory.inversePath`. -/
lemma inversePath_def (h : ℝ → ℝ) (t : ℝ) :
    inversePath h t = sInf {x : ℝ | 0 ≤ x ∧ t ≤ h x} := rfl

/-- `inversePath h t` is always nonnegative (including via `sInf ∅ = 0` when empty). -/
theorem inversePath_nonneg (h : ℝ → ℝ) (t : ℝ) : 0 ≤ inversePath h t := by
  rw [inversePath_def]
  by_cases hne : {x : ℝ | 0 ≤ x ∧ t ≤ h x}.Nonempty
  · exact le_csInf hne fun _ hx ↦ hx.1
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sInf_empty]

/-- For nonpositive `t`, if `h 0 = 0` then `inversePath h t = 0`. -/
theorem inversePath_of_nonpos {h : ℝ → ℝ} (hh0 : h 0 = 0) {t : ℝ} (ht : t ≤ 0) :
    inversePath h t = 0 := by
  refine le_antisymm ?_ (inversePath_nonneg h t)
  exact csInf_le ⟨0, fun _ hx ↦ hx.1⟩ ⟨le_rfl, hh0.symm ▸ ht⟩

/-- At `t = 0`, `inversePath h 0 = 0` whenever `h 0 = 0`. -/
@[simp, grind =]
theorem inversePath_zero {h : ℝ → ℝ} (hh0 : h 0 = 0) : inversePath h 0 = 0 :=
  inversePath_of_nonpos hh0 le_rfl

/-- `inversePath h` is nondecreasing on `[0, ∞)` when `h` is unbounded above on `[0, ∞)`. -/
theorem inversePath_monotoneOn (h : ℝ → ℝ) (hunb : ∀ t ≥ 0, ∃ x ≥ 0, t ≤ h x) :
    MonotoneOn (inversePath h) (Ici 0) := by
  intro s _ t ht hst
  obtain ⟨y, hy0, hty⟩ := hunb t ht
  exact csInf_le_csInf ⟨0, fun _ hx ↦ hx.1⟩ ⟨y, hy0, hty⟩
    fun x ⟨hx0, htx⟩ ↦ ⟨hx0, hst.trans htx⟩

/-- Fundamental first-passage order characterization: if `h` is nondecreasing and right-continuous
on `[0, ∞)` and reaches level `t` at some `y ≥ 0`, then for every `x ≥ 0`,
`inversePath h t ≤ x ↔ t ≤ h x`. -/
theorem inversePath_le_iff {h : ℝ → ℝ} (hmono : MonotoneOn h (Ici 0))
    (hrc : ∀ x ≥ 0, ContinuousWithinAt h (Ici x) x) {t x : ℝ} (ht_ex : ∃ y ≥ 0, t ≤ h y)
    (hx : 0 ≤ x) :
    inversePath h t ≤ x ↔ t ≤ h x := by
  let S : Set ℝ := {y : ℝ | 0 ≤ y ∧ t ≤ h y}
  have hS_ne : S.Nonempty := ht_ex
  have hS_bdd : BddBelow S := ⟨0, fun _ hy ↦ hy.1⟩
  have hL_nonneg : 0 ≤ inversePath h t := inversePath_nonneg h t
  have hL_mem : t ≤ h (inversePath h t) := by
    by_contra hlt; push Not at hlt
    obtain ⟨δ, hδ, hc⟩ := Metric.continuousWithinAt_iff.mp (hrc (inversePath h t) hL_nonneg)
      (t - h (inversePath h t)) (sub_pos.mpr hlt)
    have hlb : inversePath h t + δ / 2 ∈ lowerBounds S := by
      intro y ⟨hy0, hty⟩
      by_contra hy_lt; push Not at hy_lt
      have hy_le : h y < t := by
        rcases le_total y (inversePath h t) with hle | hge
        · exact (hmono hy0 hL_nonneg hle).trans_lt hlt
        · have hd := hc hge (by
            rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hge)]
            linarith)
          rw [Real.dist_eq] at hd
          linarith [(abs_lt.mp hd).2]
      exact not_lt_of_ge hty hy_le
    have hle : inversePath h t + δ / 2 ≤ inversePath h t := le_csInf hS_ne hlb
    linarith
  constructor
  · intro hLx
    exact hL_mem.trans (hmono hL_nonneg hx hLx)
  · intro htx
    exact csInf_le hS_bdd ⟨hx, htx⟩

/-- Strict-order counterpart of `inversePath_le_iff`:
`x < inversePath h t ↔ h x < t` for `x ≥ 0`. -/
theorem lt_inversePath_iff {h : ℝ → ℝ} (hmono : MonotoneOn h (Ici 0))
    (hrc : ∀ x ≥ 0, ContinuousWithinAt h (Ici x) x) {t x : ℝ} (ht_ex : ∃ y ≥ 0, t ≤ h y)
    (hx : 0 ≤ x) :
    x < inversePath h t ↔ h x < t := by
  rw [← not_le, inversePath_le_iff hmono hrc ht_ex hx, not_le]

/-- Càdlàg specialization of `inversePath_le_iff`. -/
theorem inversePath_le_iff_of_isCadlag {h : ℝ → ℝ} (hmono : MonotoneOn h (Ici 0))
    (hcad : IsCadlag (fun x : ℝ≥0 ↦ h (x : ℝ))) {t x : ℝ} (ht_ex : ∃ y ≥ 0, t ≤ h y)
    (hx : 0 ≤ x) :
    inversePath h t ≤ x ↔ t ≤ h x :=
  inversePath_le_iff hmono (fun _ hy ↦ continuousWithinAt_Ici_of_isCadlag_aux hcad hy) ht_ex hx

/-- Càdlàg specialization of `lt_inversePath_iff`. -/
theorem lt_inversePath_iff_of_isCadlag {h : ℝ → ℝ} (hmono : MonotoneOn h (Ici 0))
    (hcad : IsCadlag (fun x : ℝ≥0 ↦ h (x : ℝ))) {t x : ℝ} (ht_ex : ∃ y ≥ 0, t ≤ h y)
    (hx : 0 ≤ x) :
    x < inversePath h t ↔ h x < t :=
  lt_inversePath_iff hmono (fun _ hy ↦ continuousWithinAt_Ici_of_isCadlag_aux hcad hy) ht_ex hx

/-- `inversePath h` is left-continuous on `(0, ∞)` for nondecreasing right-continuous unbounded `h`.
-/
theorem tendsto_inversePath_nhdsLT {h : ℝ → ℝ} (hmono : MonotoneOn h (Ici 0))
    (hrc : ∀ x ≥ 0, ContinuousWithinAt h (Ici x) x) (hh0 : h 0 = 0)
    (hunb : ∀ t ≥ 0, ∃ x ≥ 0, t ≤ h x) {t : ℝ} (ht : 0 < t) :
    Tendsto (inversePath h) (𝓝[<] t) (𝓝 (inversePath h t)) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  let L := inversePath h t
  rcases eq_or_lt_of_le (inversePath_nonneg h t) with hL0 | hLp
  · refine ⟨t, ht, fun s hs _ ↦ ?_⟩
    rcases le_total s 0 with hs0 | hs0
    · rw [inversePath_of_nonpos hh0 hs0, ← hL0, dist_self]; exact hε
    · have hle : inversePath h s ≤ L :=
        inversePath_monotoneOn h hunb hs0 ht.le (mem_Iio.mp hs).le
      have hge : L ≤ inversePath h s := by
        dsimp only [L]; rw [← hL0]; exact inversePath_nonneg h s
      rw [le_antisymm hle hge, dist_self]; exact hε
  · let x := max 0 (L - ε / 2)
    have hx_nonneg : 0 ≤ x := le_max_left _ _
    have hx_lt : x < L := max_lt hLp (by linarith)
    have hhx_lt : h x < t :=
      (lt_inversePath_iff hmono hrc (hunb t ht.le) hx_nonneg).mp hx_lt
    refine ⟨t - h x, sub_pos.mpr hhx_lt, fun s hs hdist ↦ ?_⟩
    have hs_lt : s < t := mem_Iio.mp hs
    rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr hs_lt)] at hdist
    have hs_gt : h x < s := by linarith
    have hs_nonneg : 0 ≤ s :=
      (hh0 ▸ hmono (mem_Ici.mpr le_rfl) hx_nonneg hx_nonneg).trans hs_gt.le
    have hx_lt_s : x < inversePath h s :=
      (lt_inversePath_iff hmono hrc (hunb s hs_nonneg) hx_nonneg).mpr hs_gt
    have hs_le_t : inversePath h s ≤ L :=
      inversePath_monotoneOn h hunb hs_nonneg ht.le hs_lt.le
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hs_le_t)]
    linarith [le_max_right (0 : ℝ) (L - ε / 2)]

/-- `inversePath h` is continuous on `[0, ∞)` whenever `h` is strictly increasing, right-continuous,
vanishes at `0`, and is unbounded above. -/
theorem continuousOn_inversePath_of_strictMonoOn {h : ℝ → ℝ} (hstrict : StrictMonoOn h (Ici 0))
    (hrc : ∀ x ≥ 0, ContinuousWithinAt h (Ici x) x) (hh0 : h 0 = 0)
    (hunb : ∀ t ≥ 0, ∃ x ≥ 0, t ≤ h x) :
    ContinuousOn (inversePath h) (Ici 0) := by
  have hmono : MonotoneOn h (Ici 0) := hstrict.monotoneOn
  intro t (ht : 0 ≤ t)
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  let L := inversePath h t
  have hL0 : 0 ≤ L := inversePath_nonneg h t
  let y := L + ε / 2
  have hy_def : y = L + ε / 2 := rfl
  have hLy : L < y := by linarith
  have hy0 : 0 ≤ y := by linarith
  have hL_le : t ≤ h L := (inversePath_le_iff hmono hrc (hunb t ht) hL0).mp le_rfl
  have hL_lt_y : h L < h y := hstrict hL0 hy0 hLy
  have hδ_right : 0 < h y - t := by linarith
  rcases eq_or_lt_of_le ht with rfl | htp
  · refine ⟨h y - 0, by linarith, fun s hs hdist ↦ ?_⟩
    have hs_nonneg : 0 ≤ s := mem_Ici.mp hs
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hs_nonneg] at hdist
    have hs_le_y : inversePath h s ≤ y :=
      (inversePath_le_iff hmono hrc (hunb s hs_nonneg) hy0).mpr (by linarith)
    have hs_ge : L ≤ inversePath h s :=
      inversePath_monotoneOn h hunb le_rfl hs_nonneg hs_nonneg
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs_ge)]
    linarith
  · obtain ⟨δ_left, hδ_left, hleft⟩ := Metric.tendsto_nhdsWithin_nhds.mp
      (tendsto_inversePath_nhdsLT hmono hrc hh0 hunb htp) ε hε
    refine ⟨min (min δ_left t) (h y - t), lt_min (lt_min hδ_left htp) hδ_right, fun s hs hdist ↦ ?_⟩
    have hs_nonneg : 0 ≤ s := mem_Ici.mp hs
    rcases lt_or_ge s t with hst | hts
    · exact hleft hst (hdist.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
    · rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hts)] at hdist
      have hs_le_hy : s ≤ h y := by
        linarith [hdist.trans_le (min_le_right _ _)]
      have hs_le_y : inversePath h s ≤ y :=
        (inversePath_le_iff hmono hrc (hunb s hs_nonneg) hy0).mpr hs_le_hy
      have hs_ge : L ≤ inversePath h s :=
        inversePath_monotoneOn h hunb ht hs_nonneg hts
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs_ge)]
      linarith

end PathwiseInverse

/-! ### Stochastic Inverse Subordinator and Bernstein Subordinator Laws -/

section InverseSubordinatorDef

variable {Ω : Type*}

/-- Stochastic inverse subordinator `L_H(t, ω) = inf {x ≥ 0 : H(x, ω) ≥ t}`. -/
def inverseSubordinator (H : ℝ → Ω → ℝ) (t : ℝ) (ω : Ω) : ℝ :=
  inversePath (fun x ↦ H x ω) t

/-- Defining equation for `ProbabilityTheory.inverseSubordinator`. -/
lemma inverseSubordinator_def (H : ℝ → Ω → ℝ) (t : ℝ) (ω : Ω) :
    inverseSubordinator H t ω = inversePath (fun x ↦ H x ω) t := rfl

@[grind =]
lemma inverseSubordinator_apply (H : ℝ → Ω → ℝ) (t : ℝ) (ω : Ω) :
    inverseSubordinator H t ω = sInf {x : ℝ | 0 ≤ x ∧ t ≤ H x ω} := rfl

/-- `inverseSubordinator H t ω` is everywhere nonnegative. -/
theorem inverseSubordinator_nonneg (H : ℝ → Ω → ℝ) (t : ℝ) (ω : Ω) :
    0 ≤ inverseSubordinator H t ω :=
  inversePath_nonneg (fun x ↦ H x ω) t

/-- At `t ≤ 0`, `inverseSubordinator H t ω = 0` for any process vanishing at `0`. -/
theorem inverseSubordinator_of_nonpos {H : ℝ → Ω → ℝ} {t : ℝ} (ht : t ≤ 0) {ω : Ω}
    (h0 : H 0 ω = 0) :
    inverseSubordinator H t ω = 0 :=
  inversePath_of_nonpos h0 ht

/-- At `t = 0`, `inverseSubordinator H 0 ω = 0` for any process vanishing at `0`. -/
@[simp, grind =]
theorem inverseSubordinator_zero {H : ℝ → Ω → ℝ} {ω : Ω} (h0 : H 0 ω = 0) :
    inverseSubordinator H 0 ω = 0 :=
  inversePath_zero h0

end InverseSubordinatorDef

section InverseSubordinator

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {H : ℝ → Ω → ℝ}

/-- Joint measurability `(t, ω) ↦ inverseSubordinator H t ω` for any subordinator `H`. -/
theorem IsSubordinator.measurable_uncurry_inverseSubordinator (hH : IsSubordinator P H) :
    Measurable (fun p : ℝ × Ω ↦ inverseSubordinator H p.1 p.2) := by
  let U : Set (ℝ × Ω) := ⋃ n : ℕ, {p : ℝ × Ω | p.1 ≤ H (n : ℝ) p.2}
  have hU_meas : MeasurableSet U :=
    MeasurableSet.iUnion fun n ↦ measurableSet_le measurable_fst
      ((hH.isLevyProcess.measurable_eval (Nat.cast_nonneg n)).comp measurable_snd)
  refine measurable_of_Iic fun x ↦ ?_
  by_cases hx : 0 ≤ x
  · have hpre : (fun p : ℝ × Ω ↦ inverseSubordinator H p.1 p.2) ⁻¹' Iic x =
        {p : ℝ × Ω | p.1 ≤ H x p.2} ∪ Uᶜ := by
      ext ⟨t, ω⟩
      simp only [mem_preimage, mem_Iic, mem_union, mem_ofPred_eq, mem_compl_iff, U, mem_iUnion]
      by_cases hU : ∃ n : ℕ, t ≤ H (n : ℝ) ω
      · have hne : ∃ y ≥ 0, t ≤ H y ω := let ⟨n, hn⟩ := hU; ⟨n, Nat.cast_nonneg n, hn⟩
        rw [inverseSubordinator_def,
          inversePath_le_iff_of_isCadlag (hH.monotoneOn ω) (hH.isLevyProcess.isCadlag ω) hne hx]
        exact ⟨fun h ↦ Or.inl h, fun h ↦ h.elim id (fun hc ↦ absurd hU hc)⟩
      · have hzero : inverseSubordinator H t ω = 0 := by
          rw [inverseSubordinator_def, inversePath_def]
          have hempty : {y : ℝ | 0 ≤ y ∧ t ≤ H y ω} = ∅ := by
            rw [eq_empty_iff_forall_notMem]
            rintro y ⟨hy0, hty⟩
            obtain ⟨n, hn⟩ := exists_nat_ge y
            exact hU ⟨n, hty.trans (hH.monotoneOn ω hy0 (Nat.cast_nonneg n) hn)⟩
          rw [hempty, Real.sInf_empty]
        exact ⟨fun _ ↦ Or.inr hU, fun _ ↦ hzero.symm ▸ hx⟩
    rw [hpre]
    exact (measurableSet_le measurable_fst
      ((hH.isLevyProcess.measurable_eval hx).comp measurable_snd)).union hU_meas.compl
  · have hpre : (fun p : ℝ × Ω ↦ inverseSubordinator H p.1 p.2) ⁻¹' Iic x = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro p hp
      exact hx ((inverseSubordinator_nonneg H p.1 p.2).trans hp)
    rw [hpre]
    exact MeasurableSet.empty

/-- Measurability of `ω ↦ inverseSubordinator H t ω` for every `t : ℝ`. -/
theorem IsSubordinator.measurable_inverseSubordinator (hH : IsSubordinator P H) (t : ℝ) :
    Measurable (inverseSubordinator H t) :=
  hH.measurable_uncurry_inverseSubordinator.comp (measurable_const.prodMk measurable_id)

/-- A subordinator `H : ℝ → Ω → ℝ` has **Bernstein subordinator law** with drift `b ≥ 0` and
Lévy measure `ν` on `ℝ≥0` if `H` is a subordinator, `b ≥ 0`, `ν` is a Bernstein Lévy measure,
and `𝔼[exp (-λ * H t)] = exp (-t * bernsteinLevyKhintchineExponent 0 b ν λ)` for all
`t, λ ≥ 0`. -/
def HasBernsteinSubordinatorLaw (P : Measure Ω) (H : ℝ → Ω → ℝ) (b : ℝ)
    (ν : Measure ℝ≥0) : Prop :=
  IsSubordinator P H ∧ 0 ≤ b ∧ TauCeti.IsBernsteinLevyMeasure ν ∧
    ∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ ⦃lam : ℝ⦄, 0 ≤ lam →
      ∫ ω, Real.exp (-lam * H t ω) ∂P =
        Real.exp (-t * TauCeti.bernsteinLevyKhintchineExponent 0 b ν lam)

@[simp, grind =]
theorem hasBernsteinSubordinatorLaw_iff {b : ℝ} {ν : Measure ℝ≥0} :
    HasBernsteinSubordinatorLaw P H b ν ↔
      IsSubordinator P H ∧ 0 ≤ b ∧ TauCeti.IsBernsteinLevyMeasure ν ∧
        ∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ ⦃lam : ℝ⦄, 0 ≤ lam →
          ∫ ω, Real.exp (-lam * H t ω) ∂P =
            Real.exp (-t * TauCeti.bernsteinLevyKhintchineExponent 0 b ν lam) :=
  Iff.rfl

/-- Pushing a Bernstein Lévy measure on `ℝ≥0` forward to `ℝ` yields a `SigmaFinite` measure. -/
theorem sigmaFinite_map_coe_of_isBernsteinLevyMeasure {ν : Measure ℝ≥0}
    (hν : TauCeti.IsBernsteinLevyMeasure ν) : SigmaFinite (ν.map ((↑) : ℝ≥0 → ℝ)) := by
  let S : ℕ → Set ℝ := fun n ↦
    if n = 0 then Iic 0 else {x : ℝ | (1 / (n : ℝ)) ≤ min 1 x}
  refine ⟨⟨⟨S, fun _ ↦ trivial, fun n ↦ ?_, ?_⟩⟩⟩
  · dsimp only [S]
    split_ifs with hn
    · have hpre : ((↑) : ℝ≥0 → ℝ) ⁻¹' Iic 0 = ({0} : Set ℝ≥0) := by
        ext u
        exact ⟨fun hu ↦ NNReal.coe_injective (le_antisymm hu u.coe_nonneg),
          fun hu ↦ by rw [mem_preimage, mem_Iic, mem_singleton_iff.mp hu, NNReal.coe_zero]⟩
      rw [Measure.map_apply NNReal.continuous_coe.measurable measurableSet_Iic, hpre,
        hν.measure_singleton_zero]
      exact ENNReal.zero_lt_top
    · have hm_set : MeasurableSet {x : ℝ | (1 / (n : ℝ)) ≤ min 1 x} :=
        measurableSet_le measurable_const (measurable_const.min measurable_id)
      have hpre : ((↑) : ℝ≥0 → ℝ) ⁻¹' {x : ℝ | (1 / (n : ℝ)) ≤ min 1 x} =
          {u : ℝ≥0 | (1 / (n : ℝ)) ≤ min 1 (u : ℝ)} := rfl
      rw [Measure.map_apply NNReal.continuous_coe.measurable hm_set, hpre]
      exact hν.integrable_min_one.measure_ge_lt_top (by positivity)
  · ext x
    simp only [mem_iUnion, mem_univ, iff_true]
    by_cases hx : x ≤ 0
    · exact ⟨0, by simp [S, hx]⟩
    · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (lt_min zero_lt_one (not_le.mp hx))
      exact ⟨n + 1, by
        simpa only [S, Nat.succ_ne_zero, ↓reduceIte, mem_ofPred_eq, Nat.cast_add, Nat.cast_one]
          using hn.le⟩

private lemma isSubordinatorLevyMeasure_map_coe_of_isBernsteinLevyMeasure {ν : Measure ℝ≥0}
    (hν : TauCeti.IsBernsteinLevyMeasure ν) :
    IsSubordinatorLevyMeasure (ν.map ((↑) : ℝ≥0 → ℝ)) := by
  have hm : Measurable ((↑) : ℝ≥0 → ℝ) := NNReal.continuous_coe.measurable
  have hIic : (ν.map ((↑) : ℝ≥0 → ℝ)) (Iic 0) = 0 := by
    have hpre : ((↑) : ℝ≥0 → ℝ) ⁻¹' Iic 0 = {0} := by
      ext u
      exact ⟨fun hu ↦ NNReal.coe_injective (le_antisymm hu u.coe_nonneg),
        fun hu ↦ by rw [mem_preimage, mem_Iic, mem_singleton_iff.mp hu, NNReal.coe_zero]⟩
    rw [Measure.map_apply hm measurableSet_Iic, hpre, hν.measure_singleton_zero]
  have hzero : (ν.map ((↑) : ℝ≥0 → ℝ)) {0} = 0 :=
    measure_mono_null (singleton_subset_iff.mpr le_rfl) hIic
  have hmin1 : ∫⁻ x, ENNReal.ofReal (min ‖x‖ 1) ∂(ν.map ((↑) : ℝ≥0 → ℝ)) < ∞ := by
    rw [lintegral_map (f := fun x : ℝ ↦ ENNReal.ofReal (min ‖x‖ 1))
      (ENNReal.measurable_ofReal.comp (measurable_norm.min measurable_const)) hm]
    have hcongr : ∫⁻ u : ℝ≥0, ENNReal.ofReal (min ‖(u : ℝ)‖ 1) ∂ν =
        ∫⁻ u : ℝ≥0, ENNReal.ofReal (min 1 (u : ℝ)) ∂ν := by
      refine lintegral_congr fun u ↦ ?_
      rw [Real.norm_of_nonneg u.coe_nonneg, min_comm]
    rw [hcongr]
    have hfin := hν.integrable_min_one.2
    refine (lintegral_congr fun u ↦ ?_).trans_lt hfin
    rw [Real.eNorm_eq_ofReal (le_min zero_le_one u.coe_nonneg)]
  have hmin2 : ∫⁻ x, ENNReal.ofReal (min (‖x‖ ^ 2) 1) ∂(ν.map ((↑) : ℝ≥0 → ℝ)) < ∞ := by
    refine (lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal ?_).trans_lt hmin1
    rcases le_total ‖x‖ 1 with hx1 | hx1
    · rw [min_eq_left hx1]; exact min_le_of_left_le (by nlinarith [norm_nonneg x])
    · rw [min_eq_right hx1]; exact min_le_right _ _
  have hfv : ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal x ∂(ν.map ((↑) : ℝ≥0 → ℝ)) < ∞ := by
    have hcongr : ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal x ∂(ν.map ((↑) : ℝ≥0 → ℝ)) =
        ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal (min ‖x‖ 1) ∂(ν.map ((↑) : ℝ≥0 → ℝ)) :=
      setLIntegral_congr_fun measurableSet_Ioo fun x hx ↦ by
        rw [Real.norm_of_nonneg hx.1.le, min_eq_left hx.2.le]
    exact hcongr ▸ (setLIntegral_le_lintegral _ _).trans_lt hmin1
  exact ⟨⟨⟨hzero, hmin2⟩, hIic⟩, hfv⟩

/-- Adding deterministic drift `b * t` (`b ≥ 0`) to a zero-drift subordinator with Lévy measure
`ν.map NNReal.coe` yields a `HasBernsteinSubordinatorLaw P _ b ν` process. -/
theorem HasZeroDriftSubordinatorLaw.hasBernsteinSubordinatorLaw_add_mul
    {X : ℝ → Ω → ℝ} {ν : Measure ℝ≥0} (hν : TauCeti.IsBernsteinLevyMeasure ν)
    (hX : HasZeroDriftSubordinatorLaw P X (ν.map ((↑) : ℝ≥0 → ℝ))) {b : ℝ} (hb : 0 ≤ b) :
    HasBernsteinSubordinatorLaw P (fun t ω ↦ X t ω + b * t) b ν := by
  have hLevy : IsLevyProcess P (fun t ω ↦ X t ω + b * t) := by
    simpa [smul_eq_mul, mul_comm] using isLevyProcess_add_mul_const hX.1.isLevyProcess b
  have hmono : ∀ ω, MonotoneOn (fun t ↦ X t ω + b * t) (Ici 0) := fun ω s hs t ht hst ↦
    add_le_add (hX.1.monotoneOn ω hs ht hst) (mul_le_mul_of_nonneg_left hst hb)
  refine ⟨⟨hLevy, hmono⟩, hb, hν, fun t ht lam hlam ↦ ?_⟩
  have hP := hX.1.isLevyProcess.isProbabilityMeasure
  have heq : (fun ω ↦ Real.exp (-lam * (X t ω + b * t))) =
      fun ω ↦ Real.exp (-(lam * (b * t))) * Real.exp (-lam * X t ω) := by
    ext ω; rw [← Real.exp_add]; congr 1; ring
  rw [heq, integral_const_mul, hX.2.2 ht hlam]
  have hjump : ∫ x in Ioi (0 : ℝ), (1 - Real.exp (-lam * x)) ∂(ν.map ((↑) : ℝ≥0 → ℝ)) =
      TauCeti.bernsteinLevyJumpExponent ν lam := by
    have hm : Measurable ((↑) : ℝ≥0 → ℝ) := NNReal.continuous_coe.measurable
    have him : AEStronglyMeasurable
        ((Ioi (0 : ℝ)).indicator fun x : ℝ ↦ 1 - Real.exp (-lam * x))
        (ν.map ((↑) : ℝ≥0 → ℝ)) :=
      ((measurable_const.sub (Real.continuous_exp.measurable.comp
        (measurable_const.mul measurable_id))).indicator measurableSet_Ioi).aestronglyMeasurable
    rw [TauCeti.bernsteinLevyJumpExponent_apply,
      ← integral_indicator (measurableSet_Ioi (a := (0 : ℝ))),
      integral_map hm.aemeasurable him]
    refine integral_congr_ae ?_
    have hae : ∀ᵐ u : ℝ≥0 ∂ν, u ≠ 0 := by
      rw [ae_iff]; simpa [not_ne_iff] using hν.measure_singleton_zero
    filter_upwards [hae] with u hu
    have hu_pos : (0 : ℝ) < (u : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hu)
    rw [indicator_of_mem hu_pos, neg_mul]
  rw [hjump, ← Real.exp_add, TauCeti.bernsteinLevyKhintchineExponent_apply, zero_add]
  congr 1; ring

/-- Constructive existence of a Bernstein subordinator with arbitrary drift `b ≥ 0` and Bernstein
Lévy measure `ν` on `ℝ≥0`. -/
theorem hasBernsteinSubordinatorLaw_prmSubordinator_add_mul {b : ℝ} (hb : 0 ≤ b)
    {ν : Measure ℝ≥0} (hν : TauCeti.IsBernsteinLevyMeasure ν) :
    let Q := ν.map ((↑) : ℝ≥0 → ℝ)
    let _ : SigmaFinite Q := sigmaFinite_map_coe_of_isBernsteinLevyMeasure hν
    HasBernsteinSubordinatorLaw ((volume.restrict (Ioi (0 : ℝ))).prod Q).poissonLaw
      (fun t ω ↦ prmSubordinator Q t ω + b * t) b ν := by
  intro Q hQ_sf
  have hQ_levy : IsSubordinatorLevyMeasure Q :=
    isSubordinatorLevyMeasure_map_coe_of_isBernsteinLevyMeasure hν
  exact (hasZeroDriftSubordinatorLaw_prmSubordinator hQ_levy).hasBernsteinSubordinatorLaw_add_mul
    hν hb

/-- Existential witness for a Bernstein subordinator with arbitrary drift `b ≥ 0` and Bernstein
Lévy measure `ν` on `ℝ≥0`. -/
theorem exists_hasBernsteinSubordinatorLaw {b : ℝ} (hb : 0 ≤ b) {ν : Measure ℝ≥0}
    (hν : TauCeti.IsBernsteinLevyMeasure ν) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (H : ℝ → Ω → ℝ),
      HasBernsteinSubordinatorLaw P H b ν := by
  let Q := ν.map ((↑) : ℝ≥0 → ℝ)
  let _ : SigmaFinite Q := sigmaFinite_map_coe_of_isBernsteinLevyMeasure hν
  exact ⟨Measure (ℝ × ℝ), inferInstance, ((volume.restrict (Ioi (0 : ℝ))).prod Q).poissonLaw,
    fun t ω ↦ prmSubordinator Q t ω + b * t,
    hasBernsteinSubordinatorLaw_prmSubordinator_add_mul hb hν⟩

/-- A nontrivial Bernstein subordinator is almost surely unbounded above on `[0, ∞)`. -/
theorem HasBernsteinSubordinatorLaw.ae_unboundedAbove {b : ℝ} {ν : Measure ℝ≥0}
    (hH : HasBernsteinSubordinatorLaw P H b ν) (hne : 0 < b ∨ ν (Ioi 0) ≠ 0) :
    ∀ᵐ ω ∂P, ∀ t ≥ 0, ∃ x ≥ 0, t ≤ H x ω := by
  have hP := hH.1.isLevyProcess.isProbabilityMeasure
  have hf1 : 0 < TauCeti.bernsteinLevyKhintchineExponent 0 b ν 1 :=
    bernsteinLevyKhintchineExponent_pos_aux hH.2.1 hH.2.2.1 hne one_pos
  have hnull_k : ∀ k : ℕ, P {ω | ∀ n : ℕ, H (n : ℝ) ω ≤ (k : ℝ)} = 0 := fun k ↦ by
    let A : Set Ω := {ω | ∀ n : ℕ, H (n : ℝ) ω ≤ (k : ℝ)}
    have hA_meas : MeasurableSet A := by
      rw [show A = ⋂ n : ℕ, {ω | H (n : ℝ) ω ≤ (k : ℝ)} by ext ω; simp [A]]
      exact MeasurableSet.iInter fun n ↦
        measurableSet_le (hH.1.isLevyProcess.measurable_eval (Nat.cast_nonneg n)) measurable_const
    have hbound : ∀ n : ℕ, Real.exp (-(k : ℝ)) * P.real A ≤
        Real.exp (-(n : ℝ) * TauCeti.bernsteinLevyKhintchineExponent 0 b ν 1) := fun n ↦ by
      have hm_n : Measurable fun ω ↦ Real.exp (-1 * H (n : ℝ) ω) :=
        Real.continuous_exp.measurable.comp
          (measurable_const.mul (hH.1.isLevyProcess.measurable_eval (Nat.cast_nonneg n)))
      have hint : Integrable (fun ω ↦ Real.exp (-1 * H (n : ℝ) ω)) P :=
        Integrable.of_bound hm_n.aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ by
          rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]
          nlinarith [hH.1.nonneg ω (Nat.cast_nonneg n)])
      have hconst : Real.exp (-(k : ℝ)) * P.real A =
          ∫ ω, A.indicator (fun _ ↦ Real.exp (-(k : ℝ))) ω ∂P := by
        rw [integral_indicator hA_meas, setIntegral_const, smul_eq_mul, mul_comm]
      rw [hconst, ← hH.2.2.2 (Nat.cast_nonneg n) zero_le_one]
      refine integral_mono ((integrableOn_const (hs := measure_ne_top P _)).integrable_indicator
        hA_meas) hint fun ω ↦ ?_
      by_cases hω : ω ∈ A
      · rw [indicator_of_mem hω]
        exact Real.exp_le_exp.mpr (by linarith [hω n])
      · rw [indicator_of_notMem hω]
        exact Real.exp_nonneg _
    have hlim : Tendsto (fun n : ℕ ↦
        Real.exp (-(n : ℝ) * TauCeti.bernsteinLevyKhintchineExponent 0 b ν 1)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp ((tendsto_neg_atTop_atBot.comp
        (tendsto_natCast_atTop_atTop.atTop_mul_const hf1)).congr fun n ↦ by simp)
    have hle0 : Real.exp (-(k : ℝ)) * P.real A ≤ 0 := ge_of_tendsto hlim (.of_forall hbound)
    have hPA0 : P.real A = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right hle0 (Real.exp_pos _)) measureReal_nonneg
    exact (measureReal_eq_zero_iff (measure_ne_top P A)).mp hPA0
  have hsub : {ω | ¬ ∀ t ≥ 0, ∃ x ≥ 0, t ≤ H x ω} ⊆
      ⋃ k : ℕ, {ω | ∀ n : ℕ, H (n : ℝ) ω ≤ (k : ℝ)} := by
    intro ω hω
    push Not at hω
    obtain ⟨t, _, ht⟩ := hω
    obtain ⟨k, hk⟩ := exists_nat_ge t
    exact mem_iUnion.mpr ⟨k, fun n ↦ (ht n (Nat.cast_nonneg n)).le.trans hk⟩
  exact ae_iff.mpr (measure_mono_null hsub (measure_iUnion_null hnull_k))

/-- A nontrivial Bernstein subordinator (`0 < b` or infinite jump activity `ν (Ioi 0) = ⊤`)
has almost surely strictly increasing paths on `[0, ∞)`. -/
theorem HasBernsteinSubordinatorLaw.ae_strictMonoOn {b : ℝ} {ν : Measure ℝ≥0}
    (hH : HasBernsteinSubordinatorLaw P H b ν) (hne : 0 < b ∨ ν (Ioi 0) = ⊤) :
    ∀ᵐ ω ∂P, StrictMonoOn (fun x ↦ H x ω) (Ici 0) := by
  have hP := hH.1.isLevyProcess.isProbabilityMeasure
  have hnull_r : ∀ {r : ℝ}, 0 < r → P {ω | H r ω = 0} = 0 := by
    intro r hr
    let A : Set Ω := {ω | H r ω = 0}
    have hA_meas : MeasurableSet A :=
      (hH.1.isLevyProcess.measurable_eval hr.le) (measurableSet_singleton 0)
    have hbound : ∀ n : ℕ, P.real A ≤
        Real.exp (-r * TauCeti.bernsteinLevyKhintchineExponent 0 b ν (n : ℝ)) := fun n ↦ by
      have hm_n : Measurable fun ω ↦ Real.exp (-(n : ℝ) * H r ω) :=
        Real.continuous_exp.measurable.comp
          (measurable_const.mul (hH.1.isLevyProcess.measurable_eval hr.le))
      have hint : Integrable (fun ω ↦ Real.exp (-(n : ℝ) * H r ω)) P :=
        Integrable.of_bound hm_n.aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ by
          rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]
          nlinarith [hH.1.nonneg ω hr.le, Nat.cast_nonneg (α := ℝ) n])
      rw [show P.real A = ∫ ω, A.indicator (fun _ ↦ (1 : ℝ)) ω ∂P by
        rw [integral_indicator hA_meas, setIntegral_const, smul_eq_mul, mul_one],
        ← hH.2.2.2 hr.le (Nat.cast_nonneg n)]
      refine integral_mono ((integrableOn_const (hs := measure_ne_top P _)).integrable_indicator
        hA_meas) hint fun ω ↦ ?_
      by_cases hω : ω ∈ A
      · have hHr : H r ω = 0 := hω
        rw [indicator_of_mem hω, hHr, mul_zero, Real.exp_zero]
      · rw [indicator_of_notMem hω]
        exact Real.exp_nonneg _
    have hlim_exp : Tendsto (fun n : ℕ ↦
        Real.exp (-r * TauCeti.bernsteinLevyKhintchineExponent 0 b ν (n : ℝ))) atTop (𝓝 0) := by
      have hf_top : Tendsto (fun n : ℕ ↦
          TauCeti.bernsteinLevyKhintchineExponent 0 b ν (n : ℝ)) atTop atTop :=
        (tendsto_bernsteinLevyKhintchineExponent_atTop_aux hH.2.1 hH.2.2.1 hne).comp
          tendsto_natCast_atTop_atTop
      exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
        (hf_top.const_mul_atTop hr) |>.congr fun n ↦ by simp [neg_mul])
    have hle0 : P.real A ≤ 0 := ge_of_tendsto hlim_exp (.of_forall hbound)
    exact (measureReal_eq_zero_iff (measure_ne_top P A)).mp (le_antisymm hle0 measureReal_nonneg)
  have hnull_pq : ∀ pq : {pq : ℚ × ℚ // 0 ≤ pq.1 ∧ pq.1 < pq.2},
      P {ω | H (pq.val.1 : ℝ) ω = H (pq.val.2 : ℝ) ω} = 0 := by
    rintro ⟨⟨p, q⟩, hp, hpq⟩
    have hp0 : (0 : ℝ) ≤ p := Rat.cast_nonneg.mpr hp
    have hle : (p : ℝ) ≤ q := Rat.cast_le.mpr hpq.le
    have hr_pos : (0 : ℝ) < (q : ℝ) - p := sub_pos.mpr (Rat.cast_lt.mpr hpq)
    have hm_sub : Measurable fun ω ↦ H (q : ℝ) ω - H (p : ℝ) ω :=
      (hH.1.isLevyProcess.measurable_eval (hp0.trans hle)).sub
        (hH.1.isLevyProcess.measurable_eval hp0)
    have hpre : {ω | H (p : ℝ) ω = H (q : ℝ) ω} =
        (fun ω ↦ H (q : ℝ) ω - H (p : ℝ) ω) ⁻¹' {0} := by
      ext ω
      exact ⟨fun h ↦ sub_eq_zero.mpr h.symm, fun h ↦ (sub_eq_zero.mp h).symm⟩
    rw [hpre, ← Measure.map_apply hm_sub (measurableSet_singleton 0),
      hH.1.isLevyProcess.map_sub_eq hp0 hle,
      Measure.map_apply (hH.1.isLevyProcess.measurable_eval hr_pos.le) (measurableSet_singleton 0)]
    exact hnull_r hr_pos
  have hsub : {ω | ¬ StrictMonoOn (fun x ↦ H x ω) (Ici 0)} ⊆
      ⋃ pq : {pq : ℚ × ℚ // 0 ≤ pq.1 ∧ pq.1 < pq.2},
        {ω | H (pq.val.1 : ℝ) ω = H (pq.val.2 : ℝ) ω} := by
    intro ω hω
    by_contra hnot
    simp only [mem_iUnion, mem_ofPred_eq, not_exists, Subtype.exists, Prod.exists] at hnot
    refine hω fun s hs t _ hst ↦ ?_
    obtain ⟨p, hsp, hpt⟩ := exists_rat_btwn hst
    obtain ⟨q, hpq, hqt⟩ := exists_rat_btwn hpt
    have hp0 : (0 : ℚ) ≤ p := Rat.cast_nonneg.mp (hs.trans hsp.le)
    have hpq_rat : p < q := Rat.cast_lt.mp hpq
    have hp_coe0 : (0 : ℝ) ≤ p := hs.trans hsp.le
    have hq_coe0 : (0 : ℝ) ≤ q := hp_coe0.trans hpq.le
    have h1 := hH.1.monotoneOn ω hs hp_coe0 hsp.le
    have h2 := hH.1.monotoneOn ω hp_coe0 hq_coe0 hpq.le
    have h3 := hH.1.monotoneOn ω hq_coe0 (hs.trans hst.le) hqt.le
    exact h1.trans_lt ((lt_of_le_of_ne h2 (hnot p q ⟨hp0, hpq_rat⟩)).trans_le h3)
  exact ae_iff.mpr (measure_mono_null hsub (measure_iUnion_null hnull_pq))

/-- For a nontrivial Bernstein subordinator (`0 < b` or `ν (Ioi 0) = ⊤`), the inverse subordinator
has almost surely continuous sample paths on `[0, ∞)`. -/
theorem HasBernsteinSubordinatorLaw.ae_continuousOn_inverseSubordinator {b : ℝ} {ν : Measure ℝ≥0}
    (hH : HasBernsteinSubordinatorLaw P H b ν) (hne : 0 < b ∨ ν (Ioi 0) = ⊤) :
    ∀ᵐ ω ∂P, ContinuousOn (fun t ↦ inverseSubordinator H t ω) (Ici 0) := by
  have hne' : 0 < b ∨ ν (Ioi 0) ≠ 0 := hne.elim Or.inl fun h ↦ Or.inr (h ▸ ENNReal.top_ne_zero)
  filter_upwards [hH.ae_strictMonoOn hne, hH.ae_unboundedAbove hne'] with ω hstrict hunb
  exact continuousOn_inversePath_of_strictMonoOn hstrict
    (fun _ hx ↦ continuousWithinAt_Ici_of_isCadlag_aux (hH.1.isLevyProcess.isCadlag ω) hx)
    (hH.1.isLevyProcess.zero_apply ω) hunb

/-- Exponential tail bound for the inverse subordinator: for `t ≥ 0`, `x ≥ 0`, and `λ ≥ 0`,
`P {ω | x < inverseSubordinator H t ω} ≤ ENNReal.ofReal (exp (λ * t - x * f₀ λ))`. -/
theorem HasBernsteinSubordinatorLaw.measure_gt_inverseSubordinator_le {b : ℝ} {ν : Measure ℝ≥0}
    (hH : HasBernsteinSubordinatorLaw P H b ν) (hne : 0 < b ∨ ν (Ioi 0) ≠ 0) {t x lam : ℝ}
    (ht : 0 ≤ t) (hx : 0 ≤ x) (hlam : 0 ≤ lam) :
    P {ω | x < inverseSubordinator H t ω} ≤
      ENNReal.ofReal
        (Real.exp (lam * t - x * TauCeti.bernsteinLevyKhintchineExponent 0 b ν lam)) := by
  have hP := hH.1.isLevyProcess.isProbabilityMeasure
  let A : Set Ω := {ω | x < inverseSubordinator H t ω}
  have hA_meas : MeasurableSet A :=
    measurableSet_lt measurable_const (hH.1.measurable_inverseSubordinator t)
  have hm_x : Measurable fun ω ↦ Real.exp (-lam * H x ω) :=
    Real.continuous_exp.measurable.comp
      (measurable_const.mul (hH.1.isLevyProcess.measurable_eval hx))
  have hint : Integrable (fun ω ↦ Real.exp (-lam * H x ω)) P :=
    Integrable.of_bound hm_x.aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ by
      rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]
      nlinarith [hH.1.nonneg ω hx])
  have hbound_ae : A.indicator (fun _ ↦ (1 : ℝ)) ≤ᵐ[P]
      fun ω ↦ Real.exp (lam * t) * Real.exp (-lam * H x ω) := by
    filter_upwards [hH.ae_unboundedAbove hne] with ω hunb
    by_cases hω : ω ∈ A
    · have hHx_lt : H x ω < t :=
        (lt_inversePath_iff_of_isCadlag (hH.1.monotoneOn ω) (hH.1.isLevyProcess.isCadlag ω)
          (hunb t ht) hx).mp hω
      rw [indicator_of_mem hω, ← Real.exp_add]
      exact Real.one_le_exp (by nlinarith)
    · rw [indicator_of_notMem hω]
      exact mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)
  have hreal_le : P.real A ≤
      Real.exp (lam * t - x * TauCeti.bernsteinLevyKhintchineExponent 0 b ν lam) := by
    calc P.real A
        = ∫ ω, A.indicator (fun _ ↦ (1 : ℝ)) ω ∂P := by
          rw [integral_indicator hA_meas, setIntegral_const, smul_eq_mul, mul_one]
      _ ≤ ∫ ω, Real.exp (lam * t) * Real.exp (-lam * H x ω) ∂P :=
          integral_mono_ae ((integrableOn_const (hs := measure_ne_top P _)).integrable_indicator
            hA_meas) (hint.const_mul _) hbound_ae
      _ = Real.exp (lam * t) *
            Real.exp (-x * TauCeti.bernsteinLevyKhintchineExponent 0 b ν lam) := by
          rw [integral_const_mul, hH.2.2.2 hx hlam]
      _ = Real.exp (lam * t - x * TauCeti.bernsteinLevyKhintchineExponent 0 b ν lam) := by
          rw [← Real.exp_add]; congr 1; ring
  calc P A = ENNReal.ofReal (P A).toReal := (ENNReal.ofReal_toReal (measure_ne_top P A)).symm
    _ = ENNReal.ofReal (P.real A) := rfl
    _ ≤ _ := ENNReal.ofReal_le_ofReal hreal_le

/-- Every inverse subordinator of a nontrivial Bernstein subordinator is integrable at every
`t ≥ 0`. -/
theorem HasBernsteinSubordinatorLaw.integrable_inverseSubordinator {b : ℝ} {ν : Measure ℝ≥0}
    (hH : HasBernsteinSubordinatorLaw P H b ν) (hne : 0 < b ∨ ν (Ioi 0) ≠ 0) {t : ℝ}
    (ht : 0 ≤ t) :
    Integrable (inverseSubordinator H t) P := by
  have hP := hH.1.isLevyProcess.isProbabilityMeasure
  have hf1 : 0 < TauCeti.bernsteinLevyKhintchineExponent 0 b ν 1 :=
    bernsteinLevyKhintchineExponent_pos_aux hH.2.1 hH.2.2.1 hne one_pos
  let f1 := TauCeti.bernsteinLevyKhintchineExponent 0 b ν 1
  have hfin : ∫⁻ ω, ENNReal.ofReal (inverseSubordinator H t ω) ∂P < ∞ := by
    have hpt : ∀ ω, ENNReal.ofReal (inverseSubordinator H t ω) ≤
        ∑' n : ℕ, {ω | (n : ℝ) < inverseSubordinator H t ω}.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω := by
      intro ω
      have hceil : ENNReal.ofReal (inverseSubordinator H t ω) ≤
          ENNReal.ofReal (⌈inverseSubordinator H t ω⌉₊ : ℝ) :=
        ENNReal.ofReal_le_ofReal (Nat.le_ceil _)
      refine hceil.trans_eq ?_
      calc ENNReal.ofReal (⌈inverseSubordinator H t ω⌉₊ : ℝ)
          = (⌈inverseSubordinator H t ω⌉₊ : ℝ≥0∞) := ENNReal.ofReal_natCast _
        _ = ∑ _ ∈ Finset.range ⌈inverseSubordinator H t ω⌉₊, (1 : ℝ≥0∞) := by simp
        _ = ∑ n ∈ Finset.range ⌈inverseSubordinator H t ω⌉₊,
              {ω | (n : ℝ) < inverseSubordinator H t ω}.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω := by
            refine Finset.sum_congr rfl fun n hn ↦ ?_
            have hmem : ω ∈ {ω | (n : ℝ) < inverseSubordinator H t ω} :=
              Nat.lt_ceil.mp (Finset.mem_range.mp hn)
            exact (indicator_of_mem hmem (fun _ ↦ (1 : ℝ≥0∞))).symm
        _ = ∑' n : ℕ,
              {ω | (n : ℝ) < inverseSubordinator H t ω}.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω := by
            refine (tsum_eq_sum fun n hn ↦ ?_).symm
            have hnmem : ω ∉ {ω | (n : ℝ) < inverseSubordinator H t ω} :=
              fun hlt ↦ hn (Finset.mem_range.mpr (Nat.lt_ceil.mpr hlt))
            exact indicator_of_notMem hnmem (fun _ ↦ (1 : ℝ≥0∞))
    have hmeas_ind : ∀ n : ℕ, Measurable
        ({ω | (n : ℝ) < inverseSubordinator H t ω}.indicator (fun _ ↦ (1 : ℝ≥0∞))) := fun n ↦
      measurable_const.indicator
        (measurableSet_lt measurable_const (hH.1.measurable_inverseSubordinator t))
    calc ∫⁻ ω, ENNReal.ofReal (inverseSubordinator H t ω) ∂P
        ≤ ∫⁻ ω, ∑' n : ℕ,
            {ω | (n : ℝ) < inverseSubordinator H t ω}.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω ∂P :=
          lintegral_mono hpt
      _ = ∑' n : ℕ, P {ω | (n : ℝ) < inverseSubordinator H t ω} := by
          rw [lintegral_tsum (fun n ↦ (hmeas_ind n).aemeasurable)]
          refine tsum_congr fun n ↦ ?_
          rw [lintegral_indicator
            (measurableSet_lt measurable_const (hH.1.measurable_inverseSubordinator t)),
            lintegral_const, one_mul, Measure.restrict_apply_univ]
      _ ≤ ∑' n : ℕ, ENNReal.ofReal (Real.exp t * Real.exp (-f1) ^ n) := by
          refine tsum_le_tsum fun n ↦ ?_
          have hle := hH.measure_gt_inverseSubordinator_le hne ht (Nat.cast_nonneg n) zero_le_one
          refine hle.trans_eq (congrArg ENNReal.ofReal ?_)
          rw [one_mul, ← Real.exp_natCast_mul, ← Real.exp_add]
          congr 1; ring
      _ < ∞ := by
          have hr_lt : Real.exp (-f1) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hf1)
          have hsum : Summable (fun n : ℕ ↦ Real.exp t * Real.exp (-f1) ^ n) :=
            (summable_geometric_of_lt_one (Real.exp_nonneg _) hr_lt).mul_left _
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ mul_nonneg (Real.exp_nonneg _)
            (pow_nonneg (Real.exp_nonneg _) n)) hsum]
          exact ENNReal.ofReal_lt_top
  refine ⟨(hH.1.measurable_inverseSubordinator t).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun ω ↦ inverseSubordinator_nonneg H t ω)]
  exact hfin

/-- At `t = 0`, `∫ ω, inverseSubordinator H 0 ω ∂P = 0` for any process vanishing at `0`. -/
theorem integral_inverseSubordinator_zero (h0 : ∀ ω, H 0 ω = 0) :
    ∫ ω, inverseSubordinator H 0 ω ∂P = 0 := by
  simp_rw [fun ω ↦ inverseSubordinator_zero (h0 ω)]
  simp

/-- At `t = 0`, `∫ ω, g (inverseSubordinator H 0 ω) ∂P = g 0` under a probability measure
whenever `∀ ω, H 0 ω = 0`. -/
theorem integral_comp_inverseSubordinator_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [IsProbabilityMeasure P]
    (g : ℝ → E) (h0 : ∀ ω, H 0 ω = 0) :
    ∫ ω, g (inverseSubordinator H 0 ω) ∂P = g 0 := by
  simp_rw [fun ω ↦ inverseSubordinator_zero (h0 ω)]
  exact integral_const (g 0) |>.trans (by simp)

/-- The mean function `t ↦ ∫ ω, inverseSubordinator H t ω ∂P` is continuous on `[0, ∞)`
for every nontrivial Bernstein subordinator (`0 < b` or `ν (Ioi 0) = ⊤`). -/
theorem HasBernsteinSubordinatorLaw.continuousOn_integral_inverseSubordinator {b : ℝ}
    {ν : Measure ℝ≥0} (hH : HasBernsteinSubordinatorLaw P H b ν)
    (hne : 0 < b ∨ ν (Ioi 0) = ⊤) :
    ContinuousOn (fun t ↦ ∫ ω, inverseSubordinator H t ω ∂P) (Ici 0) := by
  have hne' : 0 < b ∨ ν (Ioi 0) ≠ 0 := hne.elim Or.inl fun h ↦ Or.inr (h ▸ ENNReal.top_ne_zero)
  intro t₀ (ht₀ : 0 ≤ t₀)
  let T : ℝ := t₀ + 1
  have hT_gt : t₀ < T := lt_add_one t₀
  have hT0 : 0 ≤ T := by linarith
  have hdom : Integrable (inverseSubordinator H T) P := hH.integrable_inverseSubordinator hne' hT0
  have hc : ContinuousWithinAt (fun t ↦ ∫ ω, inverseSubordinator H t ω ∂P) (Icc 0 T) t₀ := by
    refine continuousWithinAt_of_dominated (bound := inverseSubordinator H T)
      (Eventually.of_forall fun t ↦ (hH.1.measurable_inverseSubordinator t).aestronglyMeasurable)
      ?_ hdom ?_
    · filter_upwards [self_mem_nhdsWithin] with t ht
      filter_upwards [hH.ae_unboundedAbove hne'] with ω hunb
      rw [Real.norm_of_nonneg (inverseSubordinator_nonneg H t ω)]
      exact inversePath_monotoneOn (fun x ↦ H x ω) hunb ht.1 hT0 ht.2
    · filter_upwards [hH.ae_continuousOn_inverseSubordinator hne] with ω hcont
      exact (hcont t₀ ht₀).mono Icc_subset_Ici_self
  have hnhds : Icc 0 T ∈ 𝓝[Ici 0] t₀ := by
    refine mem_nhdsWithin.mpr ⟨Iio T, isOpen_Iio, mem_Iio.mpr hT_gt, fun y hy ↦ ⟨hy.2, hy.1.le⟩⟩
  exact hc.mono_left (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr hnhds))

/-- Dominated continuity on `[0, ∞)` of `t ↦ ∫ ω, g (inverseSubordinator H t ω) ∂P`. -/
theorem HasBernsteinSubordinatorLaw.continuousOn_integral_comp_inverseSubordinator_of_dominated
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {b : ℝ}
    {ν : Measure ℝ≥0} (hH : HasBernsteinSubordinatorLaw P H b ν)
    (hne : 0 < b ∨ ν (Ioi 0) = ⊤) {g : ℝ → E} (hg_sm : StronglyMeasurable g)
    (hg_cont : ContinuousOn g (Ici 0))
    (hbdd : ∀ T ≥ 0, ∃ bound : Ω → ℝ, Integrable bound P ∧
      ∀ t ∈ Icc 0 T, ∀ᵐ ω ∂P, ‖g (inverseSubordinator H t ω)‖ ≤ bound ω) :
    ContinuousOn (fun t ↦ ∫ ω, g (inverseSubordinator H t ω) ∂P) (Ici 0) := by
  intro t₀ (ht₀ : 0 ≤ t₀)
  let T : ℝ := t₀ + 1
  have hT_gt : t₀ < T := lt_add_one t₀
  obtain ⟨bound, hdom, hle⟩ := hbdd T (by linarith)
  have hc : ContinuousWithinAt (fun t ↦ ∫ ω, g (inverseSubordinator H t ω) ∂P) (Icc 0 T) t₀ := by
    refine continuousWithinAt_of_dominated (bound := bound)
      (Eventually.of_forall fun t ↦
        (hg_sm.comp_measurable (hH.1.measurable_inverseSubordinator t)).aestronglyMeasurable)
      (eventually_nhdsWithin_of_forall fun t ht ↦ hle t ht) hdom ?_
    filter_upwards [hH.ae_continuousOn_inverseSubordinator hne] with ω hcont
    exact ((hg_cont.comp hcont fun t _ ↦ inverseSubordinator_nonneg H t ω) t₀ ht₀).mono
      Icc_subset_Ici_self
  have hnhds : Icc 0 T ∈ 𝓝[Ici 0] t₀ := by
    refine mem_nhdsWithin.mpr ⟨Iio T, isOpen_Iio, mem_Iio.mpr hT_gt, fun y hy ↦ ⟨hy.2, hy.1.le⟩⟩
  exact hc.mono_left (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr hnhds))

/-- Continuity on `[0, ∞)` of `t ↦ ∫ ω, g (inverseSubordinator H t ω) ∂P` for bounded
continuous functions `g` on `[0, ∞)`. -/
theorem HasBernsteinSubordinatorLaw.continuousOn_integral_comp_inverseSubordinator
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {b : ℝ}
    {ν : Measure ℝ≥0} (hH : HasBernsteinSubordinatorLaw P H b ν)
    (hne : 0 < b ∨ ν (Ioi 0) = ⊤) {g : ℝ → E} (hg_sm : StronglyMeasurable g)
    (hg_cont : ContinuousOn g (Ici 0)) {C : ℝ} (hg_bdd : ∀ x ≥ 0, ‖g x‖ ≤ C) :
    ContinuousOn (fun t ↦ ∫ ω, g (inverseSubordinator H t ω) ∂P) (Ici 0) := by
  have hP := hH.1.isLevyProcess.isProbabilityMeasure
  exact hH.continuousOn_integral_comp_inverseSubordinator_of_dominated hne hg_sm hg_cont
    fun _ _ ↦ ⟨fun _ ↦ C, integrable_const C, fun t _ ↦
      ae_of_all _ fun ω ↦ hg_bdd _ (inverseSubordinator_nonneg H t ω)⟩

/-- **Exponential-horizon distribution identity**: if `H` is a nontrivial Bernstein subordinator
with Laplace exponent `f₀(λ) = b λ + ∫ (1 - exp (-λ x)) dν(x)` (`0 < b ∨ ν (Ioi 0) ≠ 0`) and
`τ ~ Exp(λ)` (`λ > 0`) is independent of `H` (product measure `(expMeasure lam).prod P`), then
`L_H(τ) ~ Exp(f₀(λ))`. -/
theorem HasBernsteinSubordinatorLaw.map_prod_expMeasure_inverseSubordinator {b : ℝ}
    {ν : Measure ℝ≥0} (hH : HasBernsteinSubordinatorLaw P H b ν)
    (hne : 0 < b ∨ ν (Ioi 0) ≠ 0) {lam : ℝ} (hlam : 0 < lam) :
    ((expMeasure lam).prod P).map (fun p : ℝ × Ω ↦ inverseSubordinator H p.1 p.2) =
      expMeasure (TauCeti.bernsteinLevyKhintchineExponent 0 b ν lam) := by
  have hP := hH.1.isLevyProcess.isProbabilityMeasure
  have hExp := isProbabilityMeasure_expMeasure hlam
  have hf_pos : 0 < TauCeti.bernsteinLevyKhintchineExponent 0 b ν lam :=
    bernsteinLevyKhintchineExponent_pos_aux hH.2.1 hH.2.2.1 hne hlam
  have hExp_f := isProbabilityMeasure_expMeasure hf_pos
  have hmeas := hH.1.measurable_uncurry_inverseSubordinator
  refine Measure.ext_of_Iic _ _ fun x ↦ ?_
  have hIoi : (((expMeasure lam).prod P).map
      (fun p : ℝ × Ω ↦ inverseSubordinator H p.1 p.2)) (Ioi x) =
      expMeasure (TauCeti.bernsteinLevyKhintchineExponent 0 b ν lam) (Ioi x) := by
    rw [Measure.map_apply hmeas measurableSet_Ioi]
    rcases lt_or_ge x 0 with hx | hx
    · have huniv : (fun p : ℝ × Ω ↦ inverseSubordinator H p.1 p.2) ⁻¹' Ioi x = univ := by
        ext p; simp only [mem_preimage, mem_Ioi, mem_univ, iff_true]
        exact hx.trans_le (inverseSubordinator_nonneg H p.1 p.2)
      rw [huniv, measure_univ, TauCeti.Probability.measure_Ioi_expMeasure hf_pos x]
      simp [not_le.mpr hx]
    · rw [Measure.prod_apply_symm (measurableSet_Ioi.preimage hmeas)]
      have hcongr_ω : (fun ω : Ω ↦ expMeasure lam ((fun t ↦ (t, ω)) ⁻¹'
          ((fun p : ℝ × Ω ↦ inverseSubordinator H p.1 p.2) ⁻¹' Ioi x))) =ᵐ[P]
          fun ω ↦ ENNReal.ofReal (Real.exp (-lam * H x ω)) := by
        filter_upwards [hH.ae_unboundedAbove hne] with ω hunb
        have hslice : expMeasure lam {t | x < inverseSubordinator H t ω} =
            expMeasure lam (Ioi (H x ω)) := by
          have hm1 : MeasurableSet {t : ℝ | x < inverseSubordinator H t ω} :=
            measurableSet_lt measurable_const
              (hmeas.comp (measurable_id.prodMk measurable_const))
          rw [← lintegral_indicator_one hm1, ← lintegral_indicator_one measurableSet_Ioi]
          refine lintegral_congr_ae ?_
          filter_upwards [TauCeti.Probability.ae_pos_expMeasure lam] with t ht
          have hiff := lt_inversePath_iff_of_isCadlag (hH.1.monotoneOn ω)
            (hH.1.isLevyProcess.isCadlag ω) (hunb t ht.le) hx
          by_cases hlt : H x ω < t
          · rw [indicator_of_mem (hiff.mpr hlt), indicator_of_mem hlt]
          · rw [indicator_of_notMem (fun h ↦ hlt (hiff.mp h)), indicator_of_notMem hlt]
        change expMeasure lam {t | x < inverseSubordinator H t ω} = _
        rw [hslice, TauCeti.Probability.measure_Ioi_expMeasure hlam (H x ω)]
        simp only [hH.1.nonneg ω hx, ↓reduceIte, neg_mul]
      rw [lintegral_congr_ae hcongr_ω]
      have hm_x : Measurable fun ω ↦ Real.exp (-lam * H x ω) :=
        Real.continuous_exp.measurable.comp
          (measurable_const.mul (hH.1.isLevyProcess.measurable_eval hx))
      have hint : Integrable (fun ω ↦ Real.exp (-lam * H x ω)) P :=
        Integrable.of_bound hm_x.aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ by
          rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]
          nlinarith [hH.1.nonneg ω hx])
      rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ Real.exp_nonneg _),
        hH.2.2.2 hx hlam.le, TauCeti.Probability.measure_Ioi_expMeasure hf_pos x]
      simp only [hx, ↓reduceIte, neg_mul, mul_comm x]
  rw [← compl_Ioi, measure_compl measurableSet_Ioi (measure_ne_top _ _),
    measure_compl measurableSet_Ioi (measure_ne_top _ _), measure_univ, measure_univ, hIoi]

end InverseSubordinator

/-! ### Concrete Positive-Drift and Compound-Poisson Witnesses -/

section Witnesses

/-- Positive-drift Bernstein subordinator witness (`b = 1`, `ν = 0`): `prmSubordinator 0 t ω + t`
has `HasBernsteinSubordinatorLaw _ _ 1 0`, almost surely continuous inverse paths, and
`Exp(lam)` exponential-horizon law. -/
theorem hasBernsteinSubordinatorLaw_prmSubordinator_zero_drift_one :
    let P := ((volume.restrict (Ioi (0 : ℝ))).prod (0 : Measure ℝ)).poissonLaw
    let H : ℝ → Measure (ℝ × ℝ) → ℝ := fun t ω ↦ prmSubordinator 0 t ω + 1 * t
    HasBernsteinSubordinatorLaw P H 1 0 ∧
      (∀ᵐ ω ∂P, ContinuousOn (fun t ↦ inverseSubordinator H t ω) (Ici 0)) ∧
      (∀ {lam : ℝ}, 0 < lam →
        ((expMeasure lam).prod P).map
            (fun p : ℝ × Measure (ℝ × ℝ) ↦ inverseSubordinator H p.1 p.2) =
          expMeasure lam) := by
  have hν0 : TauCeti.IsBernsteinLevyMeasure (0 : Measure ℝ≥0) := by
    rw [TauCeti.isBernsteinLevyMeasure_iff]
    exact ⟨by simp, integrable_zero_measure⟩
  have hQ0 : IsSubordinatorLevyMeasure (0 : Measure ℝ) :=
    ⟨⟨⟨by simp, by simp⟩, by simp⟩, by simp⟩
  have hH : HasBernsteinSubordinatorLaw
      ((volume.restrict (Ioi (0 : ℝ))).prod (0 : Measure ℝ)).poissonLaw
      (fun t ω ↦ prmSubordinator 0 t ω + 1 * t) 1 0 := by
    let X : ℝ → Measure (ℝ × ℝ) → ℝ := fun t ω ↦ prmSubordinator 0 t ω + 1 * t
    have hX := hasZeroDriftSubordinatorLaw_prmSubordinator hQ0
    have hLevy : IsLevyProcess
        ((volume.restrict (Ioi (0 : ℝ))).prod (0 : Measure ℝ)).poissonLaw X := by
      simpa [X, smul_eq_mul, mul_comm] using isLevyProcess_add_mul_const hX.1.isLevyProcess 1
    have hmono : ∀ ω, MonotoneOn (fun t ↦ X t ω) (Ici 0) := fun ω s hs t ht hst ↦
      add_le_add (hX.1.monotoneOn ω hs ht hst) (mul_le_mul_of_nonneg_left hst zero_le_one)
    refine ⟨⟨hLevy, hmono⟩, zero_le_one, hν0, fun t ht lam hlam ↦ ?_⟩
    have hP := hX.1.isLevyProcess.isProbabilityMeasure
    have heq : (fun ω ↦ Real.exp (-lam * X t ω)) =
        fun ω ↦ Real.exp (-(lam * (1 * t))) * Real.exp (-lam * prmSubordinator 0 t ω) := by
      ext ω; simp only [X, ← Real.exp_add]; congr 1; ring
    rw [heq, integral_const_mul, hX.2.2 ht hlam]
    simp [TauCeti.bernsteinLevyKhintchineExponent_apply, TauCeti.bernsteinLevyJumpExponent_apply]
    ring_nf
  refine ⟨hH, hH.ae_continuousOn_inverseSubordinator (Or.inl one_pos), fun {lam} hlam ↦ ?_⟩
  have hmap := hH.map_prod_expMeasure_inverseSubordinator (Or.inl one_pos) hlam
  simpa [TauCeti.bernsteinLevyKhintchineExponent_apply, TauCeti.bernsteinLevyJumpExponent_apply]
    using hmap

/-- The unit Poisson process is a zero-drift Bernstein subordinator with Lévy measure
`Measure.dirac 1` on `ℝ≥0` (which has finite activity `ν (Ioi 0) = 1 ≠ ⊤`). -/
theorem hasBernsteinSubordinatorLaw_unitPoissonProcess :
    HasBernsteinSubordinatorLaw
      (((volume.restrict (Ioi (0 : ℝ))).prod (Measure.dirac (1 : ℝ))).poissonLaw)
      unitPoissonProcess 0 (Measure.dirac (1 : ℝ≥0)) := by
  have hν : TauCeti.IsBernsteinLevyMeasure (Measure.dirac (1 : ℝ≥0)) := by
    rw [TauCeti.isBernsteinLevyMeasure_iff]
    refine ⟨?_, integrable_dirac (by simp)⟩
    rw [Measure.dirac_apply' _ (measurableSet_singleton 0)]
    simp
  refine ⟨isSubordinator_prmSubordinator isSubordinatorLevyMeasure_dirac_one, le_rfl, hν,
    fun t ht lam hlam ↦ ?_⟩
  rw [unitPoissonProcess_def, laplace_prmSubordinator isSubordinatorLevyMeasure_dirac_one ht hlam,
    TauCeti.bernsteinLevyKhintchineExponent_apply, TauCeti.bernsteinLevyJumpExponent_apply,
    zero_add, zero_mul, zero_add]
  have hL : ∫ x in Ioi (0 : ℝ), (1 - Real.exp (-lam * x)) ∂Measure.dirac (1 : ℝ) =
      1 - Real.exp (-lam) := by
    rw [← integral_indicator measurableSet_Ioi, integral_dirac, indicator_of_mem zero_lt_one,
      mul_one]
  have hR : ∫ w : ℝ≥0, (1 - Real.exp (-(lam * (w : ℝ)))) ∂Measure.dirac (1 : ℝ≥0) =
      1 - Real.exp (-lam) := by
    rw [integral_dirac]
    simp
  rw [hL, hR]

/-- Sharpness witness for `ae_strictMonoOn`: for `unitPoissonProcess` (`b = 0`, `ν = δ₁`),
sample paths fail almost-sure strict monotonicity on `[0, ∞)` because `P {ω | N(1/2) ω = 0} > 0`.
-/
theorem not_ae_strictMonoOn_unitPoissonProcess :
    ¬ ∀ᵐ ω ∂(((volume.restrict (Ioi (0 : ℝ))).prod (Measure.dirac (1 : ℝ))).poissonLaw),
      StrictMonoOn (fun x ↦ unitPoissonProcess x ω) (Ici 0) := by
  let P := ((volume.restrict (Ioi (0 : ℝ))).prod (Measure.dirac (1 : ℝ))).poissonLaw
  have h0_pos : 0 < P {ω | unitPoissonProcess (1 / 2) ω = 0} := by
    have hm := congrArg (fun μ ↦ μ {(0 : ℝ)})
      (hasLaw_unitPoissonProcess (by norm_num : (0 : ℝ) ≤ 1 / 2)).map_eq
    rw [unitPoissonProcess_def, Measure.map_apply ((isSubordinator_prmSubordinator
        isSubordinatorLevyMeasure_dirac_one).isLevyProcess.measurable_eval (by norm_num))
        (measurableSet_singleton 0),
      Measure.map_apply Measurable.of_discrete (measurableSet_singleton 0),
      show ((Nat.cast : ℕ → ℝ) ⁻¹' {(0 : ℝ)}) = {(0 : ℕ)} by ext n; simp] at hm
    change 0 < P (unitPoissonProcess (1 / 2) ⁻¹' {(0 : ℝ)})
    rw [unitPoissonProcess_def, hm]
    exact pos_iff_ne_zero.mpr
      ((TauCeti.Probability.poissonMeasure_singleton_ne_zero_iff _ 0).mpr (Or.inr rfl))
  have hsub : {ω | unitPoissonProcess (1 / 2) ω = 0} ⊆
      {ω | ¬ StrictMonoOn (fun x ↦ unitPoissonProcess x ω) (Ici 0)} := by
    intro ω hω hstrict
    have h0 : unitPoissonProcess 0 ω = 0 :=
      (isSubordinator_prmSubordinator
        isSubordinatorLevyMeasure_dirac_one).isLevyProcess.zero_apply ω
    have hlt := hstrict (mem_Ici.mpr le_rfl) (mem_Ici.mpr (by norm_num : (0 : ℝ) ≤ 1 / 2))
      (by norm_num : (0 : ℝ) < 1 / 2)
    dsimp only at hlt
    rw [h0, hω] at hlt
    exact lt_irrefl 0 hlt
  rw [ae_iff]
  exact ne_of_gt (lt_of_lt_of_le h0_pos (measure_mono hsub))

end Witnesses

end ProbabilityTheory
