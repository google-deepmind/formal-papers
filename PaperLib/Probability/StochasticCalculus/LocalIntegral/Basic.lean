module

public import PaperLib.Probability.StochasticCalculus.ItoIntegral.Basic
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Probability.Process.LocalProperty
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import TauCeti.MeasureTheory.Measure.NNReal

import PaperLib.Probability.FunctionalLimit.Donsker
import PaperLib.Probability.StochasticCalculus.ItoFormula.Brownian
import PaperLib.Probability.StochasticCalculus.ItoIntegral.DoobMaximal
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Localization
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Stopping
import PaperLib.Probability.StochasticIntegration.Elementary
import TauCeti.Probability.BrownianMotion.Martingale
import TauCeti.Probability.BrownianMotion.Predictable
import TauCeti.Probability.Martingale.Local.Congruence
import TauCeti.Probability.Process.Patching
import TauCeti.Probability.Process.StochasticInterval

/-!
# Localized Brownian Itô Integration and the Brownian Self-Integral

This module constructs the localized continuous-time Brownian Itô integral on
`TauCeti.LocallyBrownianIntegrable ℱ P` over raw filtrations without right-continuity or
null-completion hypotheses, establishes the stochastic dominated convergence theorem, evaluates the
quadratic Brownian self-integral, and provides domain-authentic `[Nontrivial]` witnesses on Wiener
and Gaussian spaces.

## Main declarations

* `TauCeti.LocallyBrownianIntegrable`: `of_abs_le_ae`, `of_tendsto_abs_le_ae`.
* `IsFilteredPreBrownianReal`: `exists_localItoIntegral`, `localItoIntegral`,
  `localItoIntegral_def`, `isStronglyPredictable_localItoIntegral`,
  `ae_continuous_localItoIntegral`, `locally_martingale_localItoIntegral`,
  `stoppedProcess_localItoIntegral_eq_itoIntegral_indist`,
  `localItoIntegral_eq_itoIntegral_indist`, `stoppedProcess_localItoIntegral_indist`,
  `localItoIntegral_const_indist`, `localItoIntegral_add_indist`,
  `localItoIntegral_const_mul_indist`, `localItoIntegral_sub_indist`,
  `localItoIntegral_congr_indist`, `tendstoInMeasure_sSup_abs_localItoIntegral_sub`,
  `exists_subseq_tendsto_sSup_abs_localItoIntegral_sub`,
  `exists_subseq_tendstoUniformlyOn_localItoIntegral`, `brownianIntegrable_self`,
  `itoIntegral_self_indist`, `localItoIntegral_self_indist`,
  `exists_indist_brownianIntegrable_itoIntegral_self_indist`.
* `ProbabilityTheory`: `exists_locallyBrownianIntegrable_localItoIntegral_self`,
  `exists_isStronglyPredictable_not_locallyBrownianIntegrable`.

## References

* Daniel Revuz and Marc Yor, *Continuous Martingales and Brownian Motion*, 3rd ed., Springer,
  1999 (corrected printing 2013), Chapter IV, Theorem 2.12.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Finance TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace TauCeti.Probability.IsFilteredPreBrownianReal

/-! ### Localized Brownian Itô integral on `LocallyBrownianIntegrable` -/

section LocalItoIntegral

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {W H G : ℝ≥0 → Ω → ℝ}

private lemma ite_le_inf [DecidableRel ((· ≤ ·) : WithTop ℝ≥0 → WithTop ℝ≥0 → Prop)]
    (H : ℝ≥0 → Ω → ℝ) (σ τ : Ω → WithTop ℝ≥0) :
    (fun (t : ℝ≥0) ω ↦ if (t : WithTop ℝ≥0) ≤ (σ ⊓ τ) ω then H t ω else 0) =
      fun (t : ℝ≥0) ω ↦ if (t : WithTop ℝ≥0) ≤ τ ω then
        (if (t : WithTop ℝ≥0) ≤ σ ω then H t ω else 0) else 0 := by
  ext t ω; change (if (t : WithTop ℝ≥0) ≤ σ ω ⊓ τ ω then H t ω else 0) = _
  by_cases h1 : (t : WithTop ℝ≥0) ≤ σ ω <;> by_cases h2 : (t : WithTop ℝ≥0) ≤ τ ω
  · rw [ite_eq_left (le_inf h1 h2), ite_eq_left h2, ite_eq_left h1]
  · rw [ite_eq_right (fun h ↦ h2 (h.trans inf_le_right)), ite_eq_right h2]
  · rw [ite_eq_right (fun h ↦ h1 (h.trans inf_le_left)), ite_eq_left h2, ite_eq_right h1]
  · rw [ite_eq_right (fun h ↦ h2 (h.trans inf_le_right)), ite_eq_right h2]

/-- **Existence of the localized Brownian Itô integral** on `LocallyBrownianIntegrable ℱ P`:
every `H ∈ LocallyBrownianIntegrable ℱ P` admits a strongly predictable, `P`-a.s. continuous
`(ℱ, P)`-local martingale `I` and an `(ℱ, P)`-localizing sequence `τ` such that each truncated
integrand `H · 1_{⟦0, τ n⟧}` lies in `BrownianIntegrable ℱ P` and `stoppedProcess I (τ n)` is
`P`-indistinguishable from `hW.itoIntegral (H · 1_{⟦0, τ n⟧})`. -/
theorem exists_localItoIntegral (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hH : LocallyBrownianIntegrable ℱ P H) :
    ∃ I : ℝ≥0 → Ω → ℝ, IsStronglyPredictable ℱ I ∧ (∀ᵐ ω ∂P, Continuous (fun t ↦ I t ω)) ∧
      Locally (fun Y ↦ Martingale Y ℱ P) ℱ I P ∧
      ∃ τ : ℕ → Ω → WithTop ℝ≥0, IsLocalizingSequence ℱ τ P ∧ (∀ n, BrownianIntegrable ℱ P
          (fun t ω ↦ if (t : WithTop ℝ≥0) ≤ τ n ω then H t ω else 0)) ∧
        ∀ n, stoppedProcess I (τ n) ≡ᵐ[P]
          hW.itoIntegral (fun t ω ↦ if (t : WithTop ℝ≥0) ≤ τ n ω then H t ω else 0) := by
  classical
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨τ, hτ_loc, hτ_mono, hτ_pos, hτ_bi⟩ := hH.exists_isLocalizingSequence_brownianIntegrable
  let Hτ (n : ℕ) (t : ℝ≥0) (ω : Ω) : ℝ := if (t : WithTop ℝ≥0) ≤ τ n ω then H t ω else 0
  let I : ℝ≥0 → Ω → ℝ := fun t ω ↦ limUnder atTop (fun n ↦ hW.itoIntegral (Hτ n) t ω)
  have hI_pred : IsStronglyPredictable ℱ I := by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    exact StronglyMeasurable.limUnder fun n ↦ hW.isStronglyPredictable_itoIntegral hc (hτ_bi n)
  have hcompat (n m : ℕ) (hnm : n ≤ m) :
      stoppedProcess (hW.itoIntegral (Hτ m)) (τ n) ≡ᵐ[P] hW.itoIntegral (Hτ n) :=
    (hW.stoppedProcess_itoIntegral_indist hc (hτ_bi m) (hτ_loc.isStoppingTime n)).trans <|
      hW.itoIntegral_congr_indist hc ((hτ_bi m).ite_le (hτ_loc.isStoppingTime n))
        (hτ_bi n).isStronglyPredictable fun _ ↦ .of_forall fun ⟨s, ω⟩ ↦ by
          change (if (s : WithTop ℝ≥0) ≤ τ n ω then Hτ m s ω else 0) = Hτ n s ω
          dsimp only [Hτ]; by_cases hsn : (s : WithTop ℝ≥0) ≤ τ n ω
          · rw [ite_eq_left hsn, ite_eq_left hsn, ite_eq_left (hsn.trans (hτ_mono hnm ω))]
          · rw [ite_eq_right hsn, ite_eq_right hsn]
  obtain ⟨X, -, hX_cont, hX_stop⟩ := exists_isStronglyProgressive_patch_stoppedProcess
    hτ_loc.tendsto_top
    (fun n ↦ (hW.isStronglyPredictable_itoIntegral hc (hτ_bi n)).isStronglyProgressive)
    (fun n ↦ hW.ae_continuous_itoIntegral hc (hτ_bi n)) hcompat
  have hIX : I ≡ᵐ[P] X := indist_of_ae_eq_before_lifetimes hτ_loc.tendsto_top fun n ↦
    (ae_all_iff.mpr hX_stop).mono fun ω hω t ht ↦ (tendsto_const_nhds.congr'
      (eventually_atTop.mpr ⟨n, fun m hm ↦ by
        simpa only [stoppedProcess_eq_of_le (ht.trans (hτ_mono hm ω))] using hω m t⟩)).limUnder_eq
  have hI_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ I t ω) := by
    filter_upwards [hX_cont, hIX] with _ hcX hω; exact hcX.congr fun t ↦ (hω t).symm
  have hstop_cut (n : ℕ) : stoppedProcess I (τ n) ≡ᵐ[P] hW.itoIntegral (Hτ n) :=
    Indistinguishable.trans (Y := stoppedProcess X (τ n))
      (hIX.mono fun _ hω _ ↦ hω _) (hX_stop n)
  have hloc_mart : Locally (fun Y ↦ Martingale Y ℱ P) ℱ I P :=
    hI_pred.isStronglyProgressive.locally_martingale_of_ae_stopped_eq
      hτ_loc (fun n ↦ hW.martingale_itoIntegral hc (hτ_bi n)) fun n t ↦
        (hstop_cut n).mono fun ω hω ↦ by
          rw [stoppedProcess_indicator_comm']
          change hW.itoIntegral (Hτ n) t ω =
            {ω' | (⊥ : WithTop ℝ≥0) < τ n ω'}.indicator (stoppedProcess I (τ n) t) ω
          rw [indicator_of_mem (hτ_pos n ω)]; exact (hω t).symm
  exact ⟨I, hI_pred, hI_cont, hloc_mart, τ, hτ_loc, hτ_bi, hstop_cut⟩

/-- The **localized Brownian Itô integral** on `LocallyBrownianIntegrable ℱ P`, defaulting to
`0` outside the domain where `W` has a.s. continuous paths and `LocallyBrownianIntegrable ℱ P H`
holds. -/
def localItoIntegral (hW : IsFilteredPreBrownianReal ℱ W P) (H : ℝ≥0 → Ω → ℝ) : ℝ≥0 → Ω → ℝ := by
  classical
  exact if h : (∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) ∧ LocallyBrownianIntegrable ℱ P H then
    (hW.exists_localItoIntegral h.1 h.2).choose else 0

/-- Definitional unfolding lemma for `IsFilteredPreBrownianReal.localItoIntegral`. -/
theorem localItoIntegral_def (hW : IsFilteredPreBrownianReal ℱ W P) (H : ℝ≥0 → Ω → ℝ) :
    hW.localItoIntegral H = by
      classical
      exact if h : (∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) ∧ LocallyBrownianIntegrable ℱ P H then
        (hW.exists_localItoIntegral h.1 h.2).choose else 0 := by rfl

private lemma localItoIntegral_eq_choose (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hH : LocallyBrownianIntegrable ℱ P H) :
    hW.localItoIntegral H = (hW.exists_localItoIntegral hc hH).choose := by
  classical rw [localItoIntegral_def]; exact dite_eq_left ⟨hc, hH⟩

/-- `localItoIntegral` is strongly predictable on any raw filtration `ℱ`. -/
theorem isStronglyPredictable_localItoIntegral (hW : IsFilteredPreBrownianReal ℱ W P)
    (H : ℝ≥0 → Ω → ℝ) : IsStronglyPredictable ℱ (hW.localItoIntegral H) := by
  classical rw [localItoIntegral_def]; split_ifs with h
  · exact (hW.exists_localItoIntegral h.1 h.2).choose_spec.1
  · exact stronglyMeasurable_const

/-- Sample paths of `localItoIntegral` are `P`-almost surely continuous on
`LocallyBrownianIntegrable ℱ P`. -/
theorem ae_continuous_localItoIntegral (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hH : LocallyBrownianIntegrable ℱ P H) :
    ∀ᵐ ω ∂P, Continuous (fun t ↦ hW.localItoIntegral H t ω) := by
  rw [hW.localItoIntegral_eq_choose hc hH]; exact (hW.exists_localItoIntegral hc hH).choose_spec.2.1

/-- `localItoIntegral` is a native `(ℱ, P)`-local martingale on any raw filtration `ℱ`. -/
theorem locally_martingale_localItoIntegral (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hH : LocallyBrownianIntegrable ℱ P H) :
    Locally (fun Y ↦ Martingale Y ℱ P) ℱ (hW.localItoIntegral H) P := by
  rw [hW.localItoIntegral_eq_choose hc hH]
  exact (hW.exists_localItoIntegral hc hH).choose_spec.2.2.1

private lemma exists_localizingSequence_localItoIntegral (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hH : LocallyBrownianIntegrable ℱ P H) :
    ∃ τ : ℕ → Ω → WithTop ℝ≥0, IsLocalizingSequence ℱ τ P ∧ (∀ n, BrownianIntegrable ℱ P
        (fun t ω ↦ if (t : WithTop ℝ≥0) ≤ τ n ω then H t ω else 0)) ∧
      ∀ n, stoppedProcess (hW.localItoIntegral H) (τ n) ≡ᵐ[P]
        hW.itoIntegral (fun t ω ↦ if (t : WithTop ℝ≥0) ≤ τ n ω then H t ω else 0) := by
  rw [hW.localItoIntegral_eq_choose hc hH]
  exact (hW.exists_localItoIntegral hc hH).choose_spec.2.2.2

/-- Whenever stopping `H ∈ LocallyBrownianIntegrable ℱ P` at an `ℱ`-stopping time `σ` lands in
`BrownianIntegrable ℱ P`, `stoppedProcess (hW.localItoIntegral H) σ` agrees with
`hW.itoIntegral` of the stopped integrand up to `P`-indistinguishability. -/
theorem stoppedProcess_localItoIntegral_eq_itoIntegral_indist
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hH : LocallyBrownianIntegrable ℱ P H) {σ : Ω → WithTop ℝ≥0} (hσ : IsStoppingTime ℱ σ)
    (hHσ : BrownianIntegrable ℱ P (fun t ω ↦ if (t : WithTop ℝ≥0) ≤ σ ω then H t ω else 0)) :
    stoppedProcess (hW.localItoIntegral H) σ ≡ᵐ[P]
      hW.itoIntegral (fun t ω ↦ if (t : WithTop ℝ≥0) ≤ σ ω then H t ω else 0) := by
  classical
  obtain ⟨τ, hτ_loc, hτ_bi, hτ_stop⟩ := hW.exists_localizingSequence_localItoIntegral hc hH
  refine indist_of_ae_eq_before_lifetimes hτ_loc.tendsto_top fun n ↦ ?_
  have hcomm : stoppedProcess (stoppedProcess (hW.localItoIntegral H) σ) (τ n) ≡ᵐ[P]
      stoppedProcess (hW.itoIntegral (fun t ω ↦ if (t : WithTop ℝ≥0) ≤ σ ω then H t ω else 0))
        (τ n) := by
    rw [stoppedProcess_stoppedProcess, inf_comm, ← stoppedProcess_stoppedProcess]
    refine Indistinguishable.trans
      (Y := stoppedProcess (hW.itoIntegral fun t ω ↦ if (t : WithTop ℝ≥0) ≤ τ n ω then H t ω else 0)
        σ) ((hτ_stop n).mono fun _ hω _ ↦ hω _)
      ((hW.stoppedProcess_itoIntegral_indist hc (hτ_bi n) hσ).trans ?_)
    rw [← ite_le_inf H (τ n) σ, inf_comm, ite_le_inf H σ (τ n)]
    exact hW.itoIntegral_ite_le_indist hc hHσ (hτ_loc.isStoppingTime n)
  exact hcomm.mono fun _ hω t ht ↦ by simpa only [stoppedProcess_eq_of_le ht] using hω t

/-- For `H ∈ BrownianIntegrable ℱ P`, `localItoIntegral H` is `P`-indistinguishable from
`itoIntegral H`. -/
theorem localItoIntegral_eq_itoIntegral_indist (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hH : BrownianIntegrable ℱ P H) :
    hW.localItoIntegral H ≡ᵐ[P] hW.itoIntegral H := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have htop_fn : (fun (t : ℝ≥0) ω ↦ if (t : WithTop ℝ≥0) ≤ (⊤ : WithTop ℝ≥0) then H t ω else 0) =
      H := by ext t ω; exact ite_eq_left le_top
  have h := hW.stoppedProcess_localItoIntegral_eq_itoIntegral_indist hc hH.locallyBrownianIntegrable
    ((isLocalizingSequence_const_top ℱ P).isStoppingTime 0) (by rw [htop_fn]; exact hH)
  rwa [stoppedProcess_const_top, htop_fn] at h

/-- **Stopping-time consistency of `localItoIntegral`**: stopping `hW.localItoIntegral H` at any
`ℱ`-stopping time `τ` is `P`-indistinguishable from `hW.localItoIntegral` of `H · 1_{⟦0, τ⟧}`. -/
theorem stoppedProcess_localItoIntegral_indist (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hH : LocallyBrownianIntegrable ℱ P H)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) :
    stoppedProcess (hW.localItoIntegral H) τ ≡ᵐ[P]
      hW.localItoIntegral (fun t ω ↦ if (t : WithTop ℝ≥0) ≤ τ ω then H t ω else 0) := by
  classical
  obtain ⟨σ, hσ_loc, hσ_bi, hσ_stop⟩ := hW.exists_localizingSequence_localItoIntegral hc hH
  refine indist_of_ae_eq_before_lifetimes hσ_loc.tendsto_top fun n ↦ ?_
  let Hτ : ℝ≥0 → Ω → ℝ := fun t ω ↦ if (t : WithTop ℝ≥0) ≤ τ ω then H t ω else 0
  have heq_fn : (fun (t : ℝ≥0) ω ↦ if (t : WithTop ℝ≥0) ≤ σ n ω then Hτ t ω else 0) =
      fun (t : ℝ≥0) ω ↦ if (t : WithTop ℝ≥0) ≤ τ ω then
        (if (t : WithTop ℝ≥0) ≤ σ n ω then H t ω else 0) else 0 := by
    rw [← ite_le_inf H τ (σ n), inf_comm, ite_le_inf H (σ n) τ]
  have hcomm : stoppedProcess (stoppedProcess (hW.localItoIntegral H) τ) (σ n) ≡ᵐ[P]
      stoppedProcess (hW.localItoIntegral Hτ) (σ n) := by
    rw [stoppedProcess_stoppedProcess, inf_comm, ← stoppedProcess_stoppedProcess]
    refine Indistinguishable.trans
      (Y := stoppedProcess (hW.itoIntegral fun t ω ↦ if (t : WithTop ℝ≥0) ≤ σ n ω then H t ω else 0)
        τ) ((hσ_stop n).mono fun _ hω _ ↦ hω _)
      ((hW.stoppedProcess_itoIntegral_indist hc (hσ_bi n) hτ).trans ?_)
    rw [← heq_fn]; exact (hW.stoppedProcess_localItoIntegral_eq_itoIntegral_indist hc (hH.ite_le hτ)
      (hσ_loc.isStoppingTime n) (by rw [heq_fn]; exact (hσ_bi n).ite_le hτ)).symm
  exact hcomm.mono fun _ hω t ht ↦ by simpa only [stoppedProcess_eq_of_le ht] using hω t

/-- Symmetric form of `stoppedProcess_localItoIntegral_indist`. -/
theorem localItoIntegral_ite_le_indist (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hH : LocallyBrownianIntegrable ℱ P H)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) :
    hW.localItoIntegral (fun t ω ↦ if (t : WithTop ℝ≥0) ≤ τ ω then H t ω else 0) ≡ᵐ[P]
      stoppedProcess (hW.localItoIntegral H) τ :=
  (hW.stoppedProcess_localItoIntegral_indist hc hH hτ).symm

/-- `localItoIntegral` vanishes `P`-almost surely at time `0`. -/
theorem localItoIntegral_zero_time_ae_eq (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hH : LocallyBrownianIntegrable ℱ P H) :
    hW.localItoIntegral H 0 =ᵐ[P] 0 := by
  obtain ⟨τ, -, hτ_bi, hτ_stop⟩ := hW.exists_localizingSequence_localItoIntegral hc hH
  filter_upwards [(hτ_stop 0).ae_eq_eval 0, hW.itoIntegral_zero_ae_eq hc (hτ_bi 0)] with ω hs h0
  exact (stoppedProcess_eq_of_le (bot_le : (0 : WithTop ℝ≥0) ≤ τ 0 ω)).symm.trans (hs.trans h0)

/-- `localItoIntegral 0` is `P`-indistinguishable from `0`. -/
theorem localItoIntegral_zero_indist (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) : hW.localItoIntegral 0 ≡ᵐ[P] 0 := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  exact (hW.localItoIntegral_eq_itoIntegral_indist hc
    ((brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_const, memLp_const 0⟩)).trans
    (hW.itoIntegral_zero_indist hc)

/-- `localItoIntegral 1` is `P`-indistinguishable from `W`. -/
theorem localItoIntegral_one_indist (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) : hW.localItoIntegral 1 ≡ᵐ[P] W := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  exact (hW.localItoIntegral_eq_itoIntegral_indist hc
    ((brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_const, memLp_const 1⟩)).trans
    (hW.itoIntegral_one_indist hc)

private lemma localItoIntegral_eq_itoIntegral_on_ae_event
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hH : LocallyBrownianIntegrable ℱ P H) (hG : BrownianIntegrable ℱ P G) (t : ℝ≥0) :
    ∀ᵐ ω ∂P, (∀ᵐ s ∂(nnvolume.restrict (Ioc 0 t)), H s ω = G s ω) →
      hW.localItoIntegral H t ω = hW.itoIntegral G t ω := by
  classical
  obtain ⟨τ, hτ_loc, hτ_bi, hτ_stop⟩ := hW.exists_localizingSequence_localItoIntegral hc hH
  filter_upwards [hτ_loc.tendsto_top, ae_all_iff.mpr fun n ↦ (hτ_stop n).ae_eq_eval t,
    ae_all_iff.mpr fun n ↦ hW.itoIntegral_eq_zero_on_ae_event hc ((hτ_bi n).sub hG) t,
    ae_all_iff.mpr fun n ↦ (hW.itoIntegral_sub_indist hc (hτ_bi n) hG).ae_eq_eval t]
    with _ htop hs hz hsub hHG
  obtain ⟨n, hn⟩ := (htop.eventually (eventually_gt_nhds (WithTop.coe_lt_top t))).exists
  have hstop_eq := hs n; rw [stoppedProcess_eq_of_le hn.le] at hstop_eq; rw [hstop_eq]
  have h0 := hz n (by
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hHG] with s hs_mem heq
    dsimp only [Pi.sub_apply]
    rw [ite_eq_left ((WithTop.coe_le_coe.mpr hs_mem.2).trans hn.le), heq, sub_self])
  have hsub_n := hsub n; dsimp only [Pi.sub_apply] at hsub_n; linarith

/-- **Pathwise local evaluation of `localItoIntegral`**: outside one `P`-null set, on any path
`ω` where `H · ω = G · ω` on `Ioc 0 t` for `G ∈ BrownianIntegrable ℱ P`,
`hW.localItoIntegral H t ω = hW.itoIntegral G t ω`. -/
theorem localItoIntegral_eq_itoIntegral_on_event_ae (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hH : LocallyBrownianIntegrable ℱ P H)
    (hG : BrownianIntegrable ℱ P G) (t : ℝ≥0) :
    ∀ᵐ ω ∂P, (∀ s ∈ Ioc 0 t, H s ω = G s ω) → hW.localItoIntegral H t ω = hW.itoIntegral G t ω :=
  (localItoIntegral_eq_itoIntegral_on_ae_event hW hc hH hG t).mono fun _ hω heq ↦
    hω ((ae_restrict_mem measurableSet_Ioc).mono heq)

/-- **Pathwise locality of `localItoIntegral`**: outside one `P`-null set, `hW.localItoIntegral H`
vanishes at time `t` on every path `ω` along which `H · ω = 0` on `Ioc 0 t`. -/
theorem localItoIntegral_eq_zero_on_event_ae (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hH : LocallyBrownianIntegrable ℱ P H) (t : ℝ≥0) :
    ∀ᵐ ω ∂P, (∀ s ∈ Ioc 0 t, H s ω = 0) → hW.localItoIntegral H t ω = 0 := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have h0_bi : BrownianIntegrable ℱ P 0 :=
    (brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_const, memLp_const 0⟩
  filter_upwards [hW.localItoIntegral_eq_itoIntegral_on_event_ae hc hH h0_bi t,
    (hW.itoIntegral_zero_indist hc).ae_eq_eval t] with _ hev hz hzero
  exact (hev hzero).trans hz

/-- For any `ℱ 0`-measurable random variable `ξ : Ω → ℝ` (with no integrability or moment
hypothesis), `localItoIntegral (fun _ ω ↦ ξ ω)` is `P`-indistinguishable from
`fun t ω ↦ ξ ω * (W t ω - W 0 ω)`. -/
theorem localItoIntegral_const_indist (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {ξ : Ω → ℝ} (hξ : StronglyMeasurable[ℱ 0] ξ) :
    hW.localItoIntegral (fun _ ω ↦ ξ ω) ≡ᵐ[P] fun t ω ↦ ξ ω * (W t ω - W 0 ω) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hH := (locallyBrownianIntegrable_const_iff (P := P)).mpr hξ
  have hcr : ∀ᵐ ω ∂P, Continuous (fun t ↦ ξ ω * (W t ω - W 0 ω)) :=
    hc.mono fun _ hω ↦ continuous_const.mul (hω.sub continuous_const)
  rw [indist_iff_forall_ae_eq (hW.ae_continuous_localItoIntegral hc hH) hcr]; intro t
  let ξn (n : ℕ) (ω : Ω) : ℝ := {ω' | |ξ ω'| ≤ (n : ℝ)}.indicator ξ ω
  have hsm (n : ℕ) : StronglyMeasurable[ℱ 0] (ξn n) :=
    hξ.indicator (measurableSet_le hξ.norm.measurable measurable_const)
  have hlp (n : ℕ) : MemLp (ξn n) 2 P :=
    MemLp.of_bound ((hsm n).mono (ℱ.le 0)).aestronglyMeasurable n (.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs]; dsimp only [ξn]; by_cases h : |ξ ω| ≤ (n : ℝ) <;>
        [rwa [indicator_of_mem h]; (rw [indicator_of_notMem h, abs_zero]; positivity)])
  have hbi (n : ℕ) : BrownianIntegrable ℱ P (fun _ ω ↦ ξn n ω) :=
    (brownianIntegrable_const_iff (P := P)).mpr ⟨hsm n, hlp n⟩
  filter_upwards [ae_all_iff.mpr fun n ↦
      hW.localItoIntegral_eq_itoIntegral_on_event_ae hc hH (hbi n) t,
    ae_all_iff.mpr fun n ↦ (hW.itoIntegral_const_indist hc (hsm n) (hlp n)).ae_eq_eval t]
    with ω hev hc_n
  obtain ⟨n, hn⟩ := exists_nat_ge |ξ ω|
  have hξ_eq : ξn n ω = ξ ω := indicator_of_mem hn _
  exact (hev n fun _ _ ↦ hξ_eq.symm).trans ((hc_n n).trans (by rw [hξ_eq]))

/-- **Additivity of `localItoIntegral`** up to `P`-indistinguishability. -/
theorem localItoIntegral_add_indist (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hH : LocallyBrownianIntegrable ℱ P H)
    (hG : LocallyBrownianIntegrable ℱ P G) :
    hW.localItoIntegral (H + G) ≡ᵐ[P] hW.localItoIntegral H + hW.localItoIntegral G := by
  classical
  obtain ⟨τH, hτH_loc, hτH_bi, _⟩ := hW.exists_localizingSequence_localItoIntegral hc hH
  obtain ⟨τG, hτG_loc, hτG_bi, _⟩ := hW.exists_localizingSequence_localItoIntegral hc hG
  refine indist_of_ae_eq_before_lifetimes (hτH_loc.min hτG_loc).tendsto_top fun n ↦ ?_
  let σ : Ω → WithTop ℝ≥0 := τH n ⊓ τG n
  have hσn : IsStoppingTime ℱ σ := (hτH_loc.isStoppingTime n).min (hτG_loc.isStoppingTime n)
  have hH_n := ite_le_inf H (τH n) (τG n) ▸ (hτH_bi n).ite_le (hτG_loc.isStoppingTime n)
  have hG_n : BrownianIntegrable ℱ P
      (fun (t : ℝ≥0) ω ↦ if (t : WithTop ℝ≥0) ≤ σ ω then G t ω else 0) := by
    change BrownianIntegrable ℱ P (fun (t : ℝ≥0) ω ↦
      if (t : WithTop ℝ≥0) ≤ (τH n ⊓ τG n) ω then G t ω else 0)
    rw [inf_comm, ite_le_inf G (τG n) (τH n)]
    exact (hτG_bi n).ite_le (hτH_loc.isStoppingTime n)
  have hsum_fn : (fun (t : ℝ≥0) ω ↦ if (t : WithTop ℝ≥0) ≤ σ ω then H t ω + G t ω else 0) =
      (fun (t : ℝ≥0) ω ↦ if (t : WithTop ℝ≥0) ≤ σ ω then H t ω else 0) +
        (fun (t : ℝ≥0) ω ↦ if (t : WithTop ℝ≥0) ≤ σ ω then G t ω else 0) := by
    ext t ω; by_cases h : (t : WithTop ℝ≥0) ≤ σ ω <;>
      [rw [ite_eq_left h, Pi.add_apply, Pi.add_apply, ite_eq_left h, ite_eq_left h];
       rw [ite_eq_right h, Pi.add_apply, Pi.add_apply, ite_eq_right h, ite_eq_right h, add_zero]]
  have hSG := hW.stoppedProcess_localItoIntegral_eq_itoIntegral_indist hc (hH.add hG)
    hσn (by rw [hsum_fn]; exact hH_n.add hG_n)
  rw [hsum_fn] at hSG
  filter_upwards [hSG, hW.itoIntegral_add_indist hc hH_n hG_n,
    hW.stoppedProcess_localItoIntegral_eq_itoIntegral_indist hc hH hσn hH_n,
    hW.stoppedProcess_localItoIntegral_eq_itoIntegral_indist hc hG hσn hG_n]
    with ω h1 h2 h3 h4 t ht
  have ht' : (t : WithTop ℝ≥0) ≤ σ ω := ht
  have hs1 := h1 t; have hs2 := h2 t; have hs3 := h3 t; have hs4 := h4 t
  rw [stoppedProcess_eq_of_le ht'] at hs1 hs3 hs4
  exact hs1.trans (hs2.trans (by dsimp only [Pi.add_apply] at hs2 ⊢; rw [← hs3, ← hs4]))

/-- **Scalar homogeneity of `localItoIntegral`** up to `P`-indistinguishability. -/
theorem localItoIntegral_const_mul_indist (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (c : ℝ) (hH : LocallyBrownianIntegrable ℱ P H) :
    hW.localItoIntegral (fun t ω ↦ c * H t ω) ≡ᵐ[P] fun t ω ↦ c * hW.localItoIntegral H t ω := by
  classical
  obtain ⟨τ, hτ_loc, hτ_bi, hτ_stop⟩ := hW.exists_localizingSequence_localItoIntegral hc hH
  refine indist_of_ae_eq_before_lifetimes hτ_loc.tendsto_top fun n ↦ ?_
  have hcmul_fn : (fun (t : ℝ≥0) ω ↦ if (t : WithTop ℝ≥0) ≤ τ n ω then c * H t ω else 0) =
      fun (t : ℝ≥0) ω ↦ c * (if (t : WithTop ℝ≥0) ≤ τ n ω then H t ω else 0) := by
    ext t ω; by_cases h : (t : WithTop ℝ≥0) ≤ τ n ω <;>
      [rw [ite_eq_left h, ite_eq_left h]; rw [ite_eq_right h, ite_eq_right h, mul_zero]]
  have hc_stop := hW.stoppedProcess_localItoIntegral_eq_itoIntegral_indist hc (hH.const_mul c)
    (hτ_loc.isStoppingTime n) (by rw [hcmul_fn]; exact (hτ_bi n).const_mul c)
  rw [hcmul_fn] at hc_stop
  filter_upwards [hc_stop, hW.itoIntegral_const_mul_indist hc (hτ_bi n) c, hτ_stop n]
    with _ h1 h2 h3 t ht
  have hs1 := h1 t; have hs2 := h2 t; have hs3 := h3 t
  rw [stoppedProcess_eq_of_le ht] at hs1 hs3; rw [hs1, hs2, hs3]

/-- **Negation of `localItoIntegral`** up to `P`-indistinguishability. -/
theorem localItoIntegral_neg_indist (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hH : LocallyBrownianIntegrable ℱ P H) :
    hW.localItoIntegral (-H) ≡ᵐ[P] -hW.localItoIntegral H := by
  rw [show (-H : ℝ≥0 → Ω → ℝ) = fun t ω ↦ (-1 : ℝ) * H t ω by ext t ω; simp]
  exact (hW.localItoIntegral_const_mul_indist hc (-1) hH).mono fun _ hω t ↦ by simpa using hω t

/-- **Subtraction linearity of `localItoIntegral`** up to `P`-indistinguishability. -/
theorem localItoIntegral_sub_indist (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hH : LocallyBrownianIntegrable ℱ P H)
    (hG : LocallyBrownianIntegrable ℱ P G) :
    hW.localItoIntegral (H - G) ≡ᵐ[P] hW.localItoIntegral H - hW.localItoIntegral G := by
  rw [sub_eq_add_neg]; refine (hW.localItoIntegral_add_indist hc hH hG.neg).trans ?_
  filter_upwards [hW.localItoIntegral_neg_indist hc hG] with _ hneg t
  simp only [Pi.add_apply, Pi.sub_apply, hneg t, Pi.neg_apply, ← sub_eq_add_neg]

/-- **Almost-everywhere congruence of `localItoIntegral`**: if `G` is strongly predictable and
for every `T : ℝ≥0` one has `H · ω =ᵐ[nnvolume.restrict (Ioc 0 T)] G · ω` for `P`-a.e. `ω`, then
`hW.localItoIntegral H` and `hW.localItoIntegral G` are `P`-indistinguishable. -/
theorem localItoIntegral_congr_indist (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hH : LocallyBrownianIntegrable ℱ P H)
    (hG_pred : IsStronglyPredictable ℱ G)
    (heq : ∀ T : ℝ≥0, ∀ᵐ ω ∂P, ∀ᵐ s ∂(nnvolume.restrict (Ioc 0 T)), H s ω = G s ω) :
    hW.localItoIntegral H ≡ᵐ[P] hW.localItoIntegral G := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hG : LocallyBrownianIntegrable ℱ P G :=
    locallyBrownianIntegrable_iff_nat.mpr ⟨hG_pred, fun n ↦ by
      filter_upwards [hH.ae_memLp, heq n] with _ hω heq_ω
      have hm := hω n
      rw [← NNReal.coe_zero, Measure.comap_coe_nnreal_restrict_Ioc, ← nnvolume_def] at hm
      rw [← NNReal.coe_zero, ← NNReal.coe_natCast n, Measure.comap_coe_nnreal_restrict_Ioc,
        ← nnvolume_def]
      exact hm.ae_eq heq_ω⟩
  rw [indist_iff_forall_ae_eq (hW.ae_continuous_localItoIntegral hc hH)
    (hW.ae_continuous_localItoIntegral hc hG)]; intro t
  have h0_bi : BrownianIntegrable ℱ P 0 :=
    (brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_const, memLp_const 0⟩
  filter_upwards [(hW.localItoIntegral_sub_indist hc hH hG).ae_eq_eval t,
    localItoIntegral_eq_itoIntegral_on_ae_event hW hc (hH.sub hG) h0_bi t,
    (hW.itoIntegral_zero_indist hc).ae_eq_eval t, heq t] with _ hsub hev hz heq_t
  have hdiff0 : hW.localItoIntegral (H - G) t _ = 0 :=
    (hev (heq_t.mono fun _ hs ↦ by simp [hs])).trans hz
  dsimp only [Pi.sub_apply] at hsub; linarith

end LocalItoIntegral

end TauCeti.Probability.IsFilteredPreBrownianReal

/-! ### Stochastic dominated convergence theorem -/

namespace TauCeti.LocallyBrownianIntegrable

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}

/-- A strongly predictable process dominated `(nnvolume.prod P)`-a.e. by a locally
Brownian-integrable process `K` is itself locally Brownian-integrable. -/
theorem of_abs_le_ae [SFinite P] {K G : ℝ≥0 → Ω → ℝ}
    (hK : LocallyBrownianIntegrable ℱ P K) (hG_pred : IsStronglyPredictable ℱ G)
    (h_le : ∀ᵐ p : ℝ≥0 × Ω ∂(nnvolume.prod P), |G p.1 p.2| ≤ K p.1 p.2) :
    LocallyBrownianIntegrable ℱ P G := by
  rw [locallyBrownianIntegrable_iff_nat]
  refine ⟨hG_pred, fun m ↦ ?_⟩
  have hprod_le : (nnvolume.restrict (Ioc 0 (m : ℝ≥0))).prod P ≤ nnvolume.prod P :=
    Measure.prod_mono Measure.restrict_le_self le_rfl
  have hle_m : ∀ᵐ p : ℝ≥0 × Ω ∂((nnvolume.restrict (Ioc 0 (m : ℝ≥0))).prod P),
      |G p.1 p.2| ≤ K p.1 p.2 :=
    h_le.filter_mono (ae_mono hprod_le)
  have hswap : ∀ᵐ p : Ω × ℝ≥0 ∂(P.prod (nnvolume.restrict (Ioc 0 (m : ℝ≥0)))),
      |G p.2 p.1| ≤ K p.2 p.1 :=
    Measure.measurePreserving_swap.quasiMeasurePreserving.ae hle_m
  have hae_ω :
      ∀ᵐ ω ∂P, ∀ᵐ s ∂(nnvolume.restrict (Ioc 0 (m : ℝ≥0))), |G s ω| ≤ K s ω :=
    Measure.ae_ae_of_ae_prod hswap
  filter_upwards [hK.ae_memLp, hae_ω] with ω hK_ω hle_ω
  have hK_m := hK_ω m
  rw [← NNReal.coe_zero, Measure.comap_coe_nnreal_restrict_Ioc, ← nnvolume_def] at hK_m
  rw [← NNReal.coe_zero, ← NNReal.coe_natCast m, Measure.comap_coe_nnreal_restrict_Ioc,
    ← nnvolume_def]
  have hG_sm : AEStronglyMeasurable (fun s ↦ G s ω) (nnvolume.restrict (Ioc 0 (m : ℝ≥0))) :=
    ((hG_pred.mono ℱ.predictable_le_prod).comp_measurable
      measurable_prodMk_right).aestronglyMeasurable
  exact hK_m.mono' hG_sm (hle_ω.mono fun s hs ↦ by simpa [Real.norm_eq_abs] using hs)

/-- A strongly predictable process obtained as the `(nnvolume.prod P)`-a.e. limit of a sequence
dominated `(nnvolume.prod P)`-a.e. by `K ∈ LocallyBrownianIntegrable ℱ P` belongs to
`LocallyBrownianIntegrable ℱ P`. -/
theorem of_tendsto_abs_le_ae [SFinite P] {Hn : ℕ → ℝ≥0 → Ω → ℝ} {H K : ℝ≥0 → Ω → ℝ}
    (hK : LocallyBrownianIntegrable ℱ P K) (hH_pred : IsStronglyPredictable ℱ H)
    (h_dom : ∀ n, ∀ᵐ p : ℝ≥0 × Ω ∂(nnvolume.prod P), |Hn n p.1 p.2| ≤ K p.1 p.2)
    (h_lim : ∀ᵐ p : ℝ≥0 × Ω ∂(nnvolume.prod P),
      Tendsto (fun n ↦ Hn n p.1 p.2) atTop (𝓝 (H p.1 p.2))) :
    LocallyBrownianIntegrable ℱ P H := by
  have hH_dom : ∀ᵐ p : ℝ≥0 × Ω ∂(nnvolume.prod P), |H p.1 p.2| ≤ K p.1 p.2 := by
    filter_upwards [ae_all_iff.mpr h_dom, h_lim] with p hp_dom hp_lim
    exact le_of_tendsto hp_lim.abs (Eventually.of_forall hp_dom)
  exact hK.of_abs_le_ae hH_pred hH_dom

end TauCeti.LocallyBrownianIntegrable

namespace TauCeti.Probability.IsFilteredPreBrownianReal

section StochasticDominatedConvergence

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}

private lemma brownianIntegrable_of_abs_le_ae
    {K G : ℝ≥0 → Ω → ℝ} (hK : BrownianIntegrable ℱ P K)
    (hG_pred : IsStronglyPredictable ℱ G)
    (h_le : ∀ T : ℝ≥0,
      ∀ᵐ p : ℝ≥0 × Ω ∂((timeMeasure T).prod P), |G p.1 p.2| ≤ K p.1 p.2) :
    BrownianIntegrable ℱ P G := by
  refine ⟨hG_pred, fun T ↦ ?_⟩
  have hK_m := hK.memLp_timeMeasure T
  rw [← NNReal.coe_zero, Measure.comap_coe_nnreal_restrict_Ioc, ← timeMeasure_def]
  have hG_sm : AEStronglyMeasurable (Function.uncurry G) ((timeMeasure T).prod P) :=
    (hG_pred.mono ℱ.predictable_le_prod).aestronglyMeasurable
  exact hK_m.mono' hG_sm ((h_le T).mono fun p hp ↦ by
    dsimp only [Function.uncurry]
    simpa [Real.norm_eq_abs] using hp)

/-- **Stochastic dominated convergence theorem (convergence in probability)**:
if `W` is a continuous `(ℱ, P)`-Brownian motion, `(Hₙ)` and `H` are strongly predictable real
processes dominated `(nnvolume.prod P)`-a.e. by `K ∈ LocallyBrownianIntegrable ℱ P` with
`Hₙ → H` `(nnvolume.prod P)`-a.e., then for every `T : ℝ≥0`, the running supremum
discrepancy `sup_{t ∈ [0, T]} |hW.localItoIntegral (Hₙ) t - hW.localItoIntegral H t|` converges
to `0` in `P`-probability as `n → ∞`. -/
theorem tendstoInMeasure_sSup_abs_localItoIntegral_sub
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {Hn : ℕ → ℝ≥0 → Ω → ℝ} {H K : ℝ≥0 → Ω → ℝ}
    (hHn_pred : ∀ n, IsStronglyPredictable ℱ (Hn n)) (hH_pred : IsStronglyPredictable ℱ H)
    (hK : LocallyBrownianIntegrable ℱ P K)
    (h_dom : ∀ n, ∀ᵐ p : ℝ≥0 × Ω ∂(nnvolume.prod P), |Hn n p.1 p.2| ≤ K p.1 p.2)
    (h_lim : ∀ᵐ p : ℝ≥0 × Ω ∂(nnvolume.prod P),
      Tendsto (fun n ↦ Hn n p.1 p.2) atTop (𝓝 (H p.1 p.2)))
    (T : ℝ≥0) :
    TendstoInMeasure P
      (fun n ω ↦ sSup ((fun t ↦
        |hW.localItoIntegral (Hn n) t ω - hW.localItoIntegral H t ω|) '' Icc 0 T))
      atTop 0 := by
  classical
  have hprob := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hH_dom : ∀ᵐ p : ℝ≥0 × Ω ∂(nnvolume.prod P), |H p.1 p.2| ≤ K p.1 p.2 := by
    filter_upwards [ae_all_iff.mpr h_dom, h_lim] with p hp_dom hp_lim
    exact le_of_tendsto hp_lim.abs (Eventually.of_forall hp_dom)
  have hHn_loc : ∀ n, LocallyBrownianIntegrable ℱ P (Hn n) := fun n ↦
    hK.of_abs_le_ae (hHn_pred n) (h_dom n)
  have hH_loc : LocallyBrownianIntegrable ℱ P H :=
    hK.of_tendsto_abs_le_ae hH_pred h_dom h_lim
  let D : ℕ → ℝ≥0 → Ω → ℝ := fun n ↦ Hn n - H
  have hD_loc : ∀ n, LocallyBrownianIntegrable ℱ P (D n) := fun n ↦ (hHn_loc n).sub hH_loc
  let S : ℕ → Ω → ℝ := fun n ω ↦ sSup ((fun t ↦
    |hW.localItoIntegral (Hn n) t ω - hW.localItoIntegral H t ω|) '' Icc 0 T)
  have hS_nonneg : ∀ n ω, 0 ≤ S n ω := fun n ω ↦
    Real.sSup_nonneg fun _ ⟨_, _, ht⟩ ↦ ht ▸ abs_nonneg _
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  rw [ENNReal.tendsto_atTop_zero]
  intro δ hδ
  obtain ⟨τ, hτ_loc, hτ_mono, _, hτ_bi⟩ := hK.exists_isLocalizingSequence_brownianIntegrable
  have hτ_lim : Tendsto (fun k ↦ P {ω | τ k ω < (T : WithTop ℝ≥0)}) atTop (𝓝 0) := by
    let A : ℕ → Set Ω := fun k ↦ {ω | τ k ω < (T : WithTop ℝ≥0)}
    have hA_meas : ∀ k, MeasurableSet (A k) := fun k ↦
      ℱ.le T _ ((hτ_loc.isStoppingTime k).measurableSet_lt T)
    have hA_anti : Antitone A := fun _ _ hij _ hω ↦ lt_of_le_of_lt (hτ_mono hij _) hω
    have hA_inter : P (⋂ k, A k) = 0 := by
      refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.mp hτ_loc.tendsto_top)
      intro htop
      obtain ⟨k, hk⟩ := (htop.eventually (eventually_gt_nhds (WithTop.coe_lt_top T))).exists
      exact (not_lt_of_ge hk.le) (mem_iInter.mp hω k)
    have ht := tendsto_measure_iInter_atTop
      (fun k ↦ (hA_meas k).nullMeasurableSet) hA_anti ⟨0, measure_ne_top P _⟩
    rw [hA_inter] at ht
    exact ht
  have hδ2_pos : 0 < δ / 2 := ENNReal.div_pos hδ.ne' (by norm_num)
  obtain ⟨k, hk_tau⟩ := (ENNReal.tendsto_atTop_zero.mp hτ_lim) (δ / 2) hδ2_pos
  let Kk : ℝ≥0 → Ω → ℝ := fun t ω ↦
    if (t : WithTop ℝ≥0) ≤ τ k ω then K t ω else 0
  let Dk : ℕ → ℝ≥0 → Ω → ℝ := fun n t ω ↦
    if (t : WithTop ℝ≥0) ≤ τ k ω then D n t ω else 0
  let Sk : ℕ → Ω → ℝ := fun n ω ↦
    sSup ((fun t ↦ |hW.itoIntegral (Dk n) t ω|) '' Icc 0 T)
  have hKk_bi : BrownianIntegrable ℱ P Kk := hτ_bi k
  have htime_le : (timeMeasure T).prod P ≤ nnvolume.prod P := by
    rw [timeMeasure_def, ← nnvolume_def]
    exact Measure.prod_mono Measure.restrict_le_self le_rfl
  have hDk_bi : ∀ n, BrownianIntegrable ℱ P (Dk n) := fun n ↦ by
    refine brownianIntegrable_of_abs_le_ae (hKk_bi.const_mul 2)
      ((hD_loc n).isStronglyPredictable.ite_le (hτ_loc.isStoppingTime k)) fun S_hor ↦ ?_
    have hS_le : (timeMeasure S_hor).prod P ≤ nnvolume.prod P := by
      rw [timeMeasure_def, ← nnvolume_def]
      exact Measure.prod_mono Measure.restrict_le_self le_rfl
    filter_upwards [(h_dom n).filter_mono (ae_mono hS_le),
      hH_dom.filter_mono (ae_mono hS_le)] with ⟨s, ω⟩ h1 h2
    dsimp only [Dk, Kk, D, Pi.sub_apply]
    by_cases hs : (s : WithTop ℝ≥0) ≤ τ k ω
    · rw [ite_eq_left hs, ite_eq_left hs]
      calc
        |Hn n s ω - H s ω| ≤ |Hn n s ω| + |H s ω| := abs_sub _ _
        _ ≤ K s ω + K s ω := add_le_add h1 h2
        _ = 2 * K s ω := by ring
    · rw [ite_eq_right hs, ite_eq_right hs, abs_zero, mul_zero]
  have hDk_sq_lim : Tendsto (fun n ↦ ∫ p, (Dk n p.1 p.2) ^ 2 ∂((timeMeasure T).prod P))
      atTop (𝓝 0) := by
    have hbound_int : Integrable (fun p : ℝ≥0 × Ω ↦ 4 * (Kk p.1 p.2) ^ 2)
        ((timeMeasure T).prod P) :=
      (hKk_bi.memLp_timeMeasure T).integrable_sq.const_mul 4
    have hF_meas : ∀ n, AEStronglyMeasurable (fun p : ℝ≥0 × Ω ↦ (Dk n p.1 p.2) ^ 2)
        ((timeMeasure T).prod P) := fun n ↦
      (((hDk_bi n).isStronglyPredictable.mono ℱ.predictable_le_prod).pow 2).aestronglyMeasurable
    have hF_bound : ∀ n, ∀ᵐ p : ℝ≥0 × Ω ∂((timeMeasure T).prod P),
        ‖(Dk n p.1 p.2) ^ 2‖ ≤ 4 * (Kk p.1 p.2) ^ 2 := fun n ↦ by
      filter_upwards [(h_dom n).filter_mono (ae_mono htime_le),
        hH_dom.filter_mono (ae_mono htime_le)] with ⟨s, ω⟩ h1 h2
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      dsimp only [Dk, Kk, D, Pi.sub_apply]
      by_cases hs : (s : WithTop ℝ≥0) ≤ τ k ω
      · rw [ite_eq_left hs, ite_eq_left hs]
        have h_abs : |Hn n s ω - H s ω| ≤ 2 * K s ω := by
          calc
            |Hn n s ω - H s ω| ≤ |Hn n s ω| + |H s ω| := abs_sub _ _
            _ ≤ K s ω + K s ω := add_le_add h1 h2
            _ = 2 * K s ω := by ring
        calc
          (Hn n s ω - H s ω) ^ 2 = |Hn n s ω - H s ω| ^ 2 := (sq_abs _).symm
          _ ≤ (2 * K s ω) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h_abs 2
          _ = 4 * (K s ω) ^ 2 := by ring
      · rw [ite_eq_right hs, ite_eq_right hs]; simp
    have hF_lim : ∀ᵐ p : ℝ≥0 × Ω ∂((timeMeasure T).prod P),
        Tendsto (fun n ↦ (Dk n p.1 p.2) ^ 2) atTop (𝓝 (0 : ℝ)) := by
      filter_upwards [h_lim.filter_mono (ae_mono htime_le)] with ⟨s, ω⟩ hp_lim
      dsimp only [Dk, D, Pi.sub_apply]
      by_cases hs : (s : WithTop ℝ≥0) ≤ τ k ω
      · simp_rw [ite_eq_left hs]
        simpa using ((hp_lim.sub_const (H s ω)).pow 2)
      · simp_rw [ite_eq_right hs]; simp
    simpa using tendsto_integral_of_dominated_convergence
      (fun p ↦ 4 * (Kk p.1 p.2) ^ 2) hF_meas hbound_int hF_bound hF_lim
  have hSk_sq_lim : Tendsto (fun n ↦ ∫ ω, (Sk n ω) ^ 2 ∂P) atTop (𝓝 0) := by
    refine squeeze_zero (fun n ↦ integral_nonneg fun _ ↦ sq_nonneg _)
      (fun n ↦ hW.integral_sq_sSup_abs_itoIntegral_le hc (hDk_bi n) T) ?_
    simpa using hDk_sq_lim.const_mul 4
  have hSk_meas_lim : Tendsto (fun n ↦ P {ω | ε ≤ Sk n ω}) atTop (𝓝 0) := by
    have hreal_lim : Tendsto (fun n ↦ P.real {ω | ε ≤ Sk n ω}) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_)
        (by simpa using hSk_sq_lim.div_const (ε ^ 2))
      have hint_sq : Integrable (fun ω ↦ (Sk n ω) ^ 2) P :=
        (hW.memLp_sSup_abs_itoIntegral hc (hDk_bi n) T).integrable_sq
      have hmarkov := mul_meas_ge_le_integral_of_nonneg (ae_of_all P fun _ ↦ sq_nonneg _)
        hint_sq (ε ^ 2)
      have hsub : {ω | ε ≤ Sk n ω} ⊆ {ω | ε ^ 2 ≤ (Sk n ω) ^ 2} := fun ω hω ↦
        pow_le_pow_left₀ hε.le hω 2
      have hle : ε ^ 2 * P.real {ω | ε ≤ Sk n ω} ≤ ∫ ω, (Sk n ω) ^ 2 ∂P :=
        (mul_le_mul_of_nonneg_left (measureReal_mono hsub) (by positivity)).trans hmarkov
      exact (le_div_iff₀' (by positivity)).mpr hle
    have heq_ofReal : (fun n ↦ P {ω | ε ≤ Sk n ω}) =
        fun n ↦ ENNReal.ofReal (P.real {ω | ε ≤ Sk n ω}) := by
      ext n; rw [Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top P _)]
    rw [heq_ofReal]
    simpa using ENNReal.tendsto_ofReal hreal_lim
  obtain ⟨N, hN⟩ := (ENNReal.tendsto_atTop_zero.mp hSk_meas_lim) (δ / 2) hδ2_pos
  refine ⟨N, fun n hn ↦ ?_⟩
  have hbridge : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      stoppedProcess (hW.localItoIntegral (Hn n) - hW.localItoIntegral H) (τ k) t ω =
        hW.itoIntegral (Dk n) t ω := by
    have hsub := hW.localItoIntegral_sub_indist hc (hHn_loc n) hH_loc
    have hstop := hW.stoppedProcess_localItoIntegral_eq_itoIntegral_indist hc (hD_loc n)
      (hτ_loc.isStoppingTime k) (hDk_bi n)
    filter_upwards [hsub, hstop] with ω h1 h2 t
    have hstop_sub :
        stoppedProcess (hW.localItoIntegral (Hn n) - hW.localItoIntegral H) (τ k) t ω =
        stoppedProcess (hW.localItoIntegral (D n)) (τ k) t ω := by
      dsimp only [stoppedProcess]
      exact (h1 _).symm
    exact hstop_sub.trans (h2 t)
  have hS_ae_sub : {ω | ε ≤ dist (S n ω) ((0 : Ω → ℝ) ω)} ≤ᵐ[P]
      {ω | τ k ω < (T : WithTop ℝ≥0)} ∪ {ω | ε ≤ Sk n ω} := by
    filter_upwards [hbridge] with ω hbr hmem
    by_cases hτT : τ k ω < (T : WithTop ℝ≥0)
    · exact Or.inl hτT
    · refine Or.inr ?_
      have hle_T : (T : WithTop ℝ≥0) ≤ τ k ω := le_of_not_gt hτT
      have hSeq : S n ω = Sk n ω := by
        dsimp only [S, Sk]
        congr 1
        ext y
        constructor <;> rintro ⟨t, ht, rfl⟩ <;> refine ⟨t, ht, ?_⟩
        · have htτ : (t : WithTop ℝ≥0) ≤ τ k ω :=
            le_trans (WithTop.coe_le_coe.mpr ht.2) hle_T
          have hst := hbr t
          simp only [stoppedProcess_eq_of_le htτ, Pi.sub_apply] at hst
          dsimp only; rw [hst]
        · have htτ : (t : WithTop ℝ≥0) ≤ τ k ω :=
            le_trans (WithTop.coe_le_coe.mpr ht.2) hle_T
          have hst := hbr t
          simp only [stoppedProcess_eq_of_le htτ, Pi.sub_apply] at hst
          dsimp only; rw [hst]
      rw [Pi.zero_apply, Real.dist_eq, sub_zero, abs_of_nonneg (hS_nonneg n ω), hSeq] at hmem
      exact hmem
  calc
    P {ω | ε ≤ dist (S n ω) ((0 : Ω → ℝ) ω)}
        ≤ P ({ω | τ k ω < (T : WithTop ℝ≥0)} ∪ {ω | ε ≤ Sk n ω}) :=
          measure_mono_ae hS_ae_sub
    _ ≤ P {ω | τ k ω < (T : WithTop ℝ≥0)} + P {ω | ε ≤ Sk n ω} := measure_union_le _ _
    _ ≤ δ / 2 + δ / 2 := add_le_add (hk_tau k le_rfl) (hN n hn)
    _ = δ := ENNReal.add_halves δ

/-- **Stochastic dominated convergence theorem (a.s. supremum convergence along a subsequence)**:
under the hypotheses of `tendstoInMeasure_sSup_abs_localItoIntegral_sub`, there exists a strictly
increasing subsequence `φ : ℕ → ℕ` along which the running supremum discrepancy over `[0, T]`
converges to `0` `P`-almost surely. -/
theorem exists_subseq_tendsto_sSup_abs_localItoIntegral_sub
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {Hn : ℕ → ℝ≥0 → Ω → ℝ} {H K : ℝ≥0 → Ω → ℝ}
    (hHn_pred : ∀ n, IsStronglyPredictable ℱ (Hn n)) (hH_pred : IsStronglyPredictable ℱ H)
    (hK : LocallyBrownianIntegrable ℱ P K)
    (h_dom : ∀ n, ∀ᵐ p : ℝ≥0 × Ω ∂(nnvolume.prod P), |Hn n p.1 p.2| ≤ K p.1 p.2)
    (h_lim : ∀ᵐ p : ℝ≥0 × Ω ∂(nnvolume.prod P),
      Tendsto (fun n ↦ Hn n p.1 p.2) atTop (𝓝 (H p.1 p.2)))
    (T : ℝ≥0) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ ω ∂P,
      Tendsto (fun j ↦ sSup ((fun t ↦
        |hW.localItoIntegral (Hn (φ j)) t ω - hW.localItoIntegral H t ω|) '' Icc 0 T))
        atTop (𝓝 0) :=
  (hW.tendstoInMeasure_sSup_abs_localItoIntegral_sub hc hHn_pred hH_pred hK h_dom h_lim
    T).exists_seq_tendsto_ae

/-- **Stochastic dominated convergence theorem (a.s. uniform-on-`[0, T]` convergence along a
subsequence)**: under the hypotheses of `tendstoInMeasure_sSup_abs_localItoIntegral_sub`, there
exists a strictly increasing subsequence `φ : ℕ → ℕ` such that
`hW.localItoIntegral (Hₙ ∘ φ)` converges uniformly on `Set.Icc 0 T` to `hW.localItoIntegral H`
`P`-almost surely. -/
theorem exists_subseq_tendstoUniformlyOn_localItoIntegral
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {Hn : ℕ → ℝ≥0 → Ω → ℝ} {H K : ℝ≥0 → Ω → ℝ}
    (hHn_pred : ∀ n, IsStronglyPredictable ℱ (Hn n)) (hH_pred : IsStronglyPredictable ℱ H)
    (hK : LocallyBrownianIntegrable ℱ P K)
    (h_dom : ∀ n, ∀ᵐ p : ℝ≥0 × Ω ∂(nnvolume.prod P), |Hn n p.1 p.2| ≤ K p.1 p.2)
    (h_lim : ∀ᵐ p : ℝ≥0 × Ω ∂(nnvolume.prod P),
      Tendsto (fun n ↦ Hn n p.1 p.2) atTop (𝓝 (H p.1 p.2)))
    (T : ℝ≥0) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ ω ∂P,
      TendstoUniformlyOn (fun j t ↦ hW.localItoIntegral (Hn (φ j)) t ω)
        (fun t ↦ hW.localItoIntegral H t ω) atTop (Icc 0 T) := by
  have hprob := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hHn_loc : ∀ n, LocallyBrownianIntegrable ℱ P (Hn n) := fun n ↦
    hK.of_abs_le_ae (hHn_pred n) (h_dom n)
  have hH_loc : LocallyBrownianIntegrable ℱ P H :=
    hK.of_tendsto_abs_le_ae hH_pred h_dom h_lim
  obtain ⟨φ, hφ_mono, hφ_lim⟩ :=
    hW.exists_subseq_tendsto_sSup_abs_localItoIntegral_sub hc hHn_pred hH_pred hK h_dom h_lim T
  refine ⟨φ, hφ_mono, ?_⟩
  filter_upwards [hφ_lim,
    ae_all_iff.mpr fun j ↦ hW.ae_continuous_localItoIntegral hc (hHn_loc (φ j)),
    hW.ae_continuous_localItoIntegral hc hH_loc] with ω hlim hc_j hc_H
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [(hlim.eventually (gt_mem_nhds hε))] with j hj t ht
  have hbdd : BddAbove ((fun s ↦
      |hW.localItoIntegral (Hn (φ j)) s ω - hW.localItoIntegral H s ω|) '' Icc 0 T) :=
    isCompact_Icc.bddAbove_image ((hc_j j).sub hc_H).abs.continuousOn
  have hle : dist (hW.localItoIntegral H t ω) (hW.localItoIntegral (Hn (φ j)) t ω) ≤
      sSup ((fun s ↦ |hW.localItoIntegral (Hn (φ j)) s ω - hW.localItoIntegral H s ω|) ''
        Icc 0 T) := by
    rw [dist_comm, Real.dist_eq]
    exact le_csSup hbdd ⟨t, ht, rfl⟩
  exact hle.trans_lt hj

end StochasticDominatedConvergence

/-! ### The Brownian quadratic self-integral -/

section BrownianSelfIntegral

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}

/-- Any strongly predictable filtered pre-Brownian motion belongs to `BrownianIntegrable ℱ P`. -/
theorem brownianIntegrable_self (hW : IsFilteredPreBrownianReal ℱ W P)
    (hWp : IsStronglyPredictable ℱ W) : BrownianIntegrable ℱ P W := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  refine ⟨hWp, fun T ↦ ?_⟩
  rw [← NNReal.coe_zero, Measure.comap_coe_nnreal_restrict_Ioc, ← nnvolume_def]
  have haesm := (hWp.mono ℱ.predictable_le_prod).aestronglyMeasurable
    (μ := (nnvolume.restrict (Ioc 0 T)).prod P)
  refine (memLp_two_iff_integrable_sq haesm).mpr ⟨haesm.pow 2, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ sq_nonneg _),
    lintegral_prod _ (haesm.aemeasurable.pow_const 2).ennreal_ofReal]
  refine (setLIntegral_mono (g := fun _ ↦ (T : ℝ≥0∞)) measurable_const fun s hs ↦ ?_).trans_lt
    (by rw [setLIntegral_const, nnvolume_Ioc, tsub_zero]
        exact ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.coe_lt_top)
  change (∫⁻ ω, ENNReal.ofReal (W s ω ^ 2) ∂P) ≤ (T : ℝ≥0∞)
  rw [← ofReal_integral_eq_lintegral_ofReal (hW.memLp_eval s (by simp)).integrable_sq
    (.of_forall fun _ ↦ sq_nonneg _)]
  have hsub := hW.integral_sq_sub_of_le (zero_le : (0 : ℝ≥0) ≤ s)
  rw [NNReal.coe_zero, sub_zero] at hsub
  rw [(integral_congr_ae (hW.eval_zero_ae_eq_zero.mono fun _ h0 ↦ by simp [h0])).trans hsub,
    ENNReal.ofReal_coe_nnreal]
  exact ENNReal.coe_le_coe.mpr hs.2

/-- **Brownian quadratic Itô self-integral**: for a strongly predictable filtered Brownian
motion `W`, `hW.itoIntegral W` is `P`-indistinguishable from `fun t ω ↦ (W t ω ^ 2 - t) / 2`. -/
theorem itoIntegral_self_indist (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hWp : IsStronglyPredictable ℱ W) :
    hW.itoIntegral W ≡ᵐ[P] fun t ω ↦ (W t ω ^ 2 - (t : ℝ)) / 2 := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hWb := hW.brownianIntegrable_self hWp
  have hcr : ∀ᵐ ω ∂P, Continuous (fun t : ℝ≥0 ↦ (W t ω ^ 2 - (t : ℝ)) / 2) :=
    hc.mono fun _ hω ↦ ((hω.pow 2).sub NNReal.continuous_coe).div_const 2
  rw [indist_iff_forall_ae_eq (hW.ae_continuous_itoIntegral hc hWb) hcr]; intro t
  let n (m : ℕ) : ℕ := 2 ^ m; let τ (m j : ℕ) : ℝ≥0 := (j : ℝ≥0) * t / (2 : ℝ≥0) ^ m
  let a (m j : ℕ) (ω : Ω) : ℝ := W (τ m j) ω
  have hτ_mono (m : ℕ) : Monotone (τ m) := fun _ _ hij ↦
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) zero_le)
      (by positivity)
  have hτ (m : ℕ) : MonotoneOn (τ m) (Iic (n m)) := (hτ_mono m).monotoneOn _
  have ha (m j : ℕ) : StronglyMeasurable[ℱ (τ m j)] (a m j) :=
    (hW.adapted (τ m j)).stronglyMeasurable
  have ha₂ (m j : ℕ) : MemLp (a m j) 2 P := hW.memLp_eval (τ m j) (by simp)
  have hτ_zero (m : ℕ) : τ m 0 = 0 := by simp [τ]
  have hτ_last (m : ℕ) : τ m (n m) = t := by
    dsimp [τ, n]; rw [Nat.cast_pow, Nat.cast_ofNat, mul_div_cancel_left₀ _ (by positivity)]
  have hτ_step (m j : ℕ) : (τ m (j + 1) : ℝ) - τ m j = (t : ℝ) * (1 / 2 : ℝ) ^ m := by
    dsimp [τ]; push_cast; rw [one_div_pow]; ring
  have herr : Tendsto (fun m ↦ eLpNorm
      (fun p ↦ simpleHolding (τ m) (n m) (a m) p.1 p.2 - W p.1 p.2) 2
        ((timeMeasure t).prod P)) atTop (𝓝 0) := by
    have hm_diff (m : ℕ) : MemLp
        (fun p : ℝ≥0 × Ω ↦ simpleHolding (τ m) (n m) (a m) p.1 p.2 - W p.1 p.2) 2
        ((timeMeasure t).prod P) := by
      simpa only [Pi.sub_def, Function.uncurry_def] using
        ((brownianIntegrable_simpleHolding (fun j _ ↦ ha m j)
          (fun j _ ↦ ha₂ m j)).sub hWb).memLp_timeMeasure t
    refine tendsto_eLpNorm_two_zero_of_tendsto_integral_sq hm_diff ?_
    refine squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (fun m ↦ ?_)
      (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)).const_mul ((t : ℝ) ^ 2))
    rw [← ENNReal.ofReal_le_ofReal_iff (by positivity),
      ofReal_integral_eq_lintegral_ofReal (hm_diff m).integrable_sq
        (.of_forall fun _ ↦ sq_nonneg _),
      lintegral_prod _ ((hm_diff m).aestronglyMeasurable.aemeasurable.pow_const 2).ennreal_ofReal,
      timeMeasure_def, ← nnvolume_def]
    refine (setLIntegral_mono (g := fun _ ↦ ENNReal.ofReal ((t : ℝ) * (1 / 2 : ℝ) ^ m))
      measurable_const fun s hs ↦ ?_).trans_eq ?_
    · obtain ⟨j, hj, hsj⟩ := exists_lt_mem_Ioc_of_mem_Ioc
        (by rwa [hτ_zero, hτ_last] : s ∈ Ioc (τ m 0) (τ m (n m)))
      simp_rw [show ∀ ω, (simpleHolding (τ m) (n m) (a m) s ω - W s ω) ^ 2 =
        (W s ω - W (τ m j) ω) ^ 2 from fun ω ↦ by
        rw [simpleHolding_of_mem_Ioc (hτ m) hj hsj]; dsimp [a]; ring]
      have hsub_lp : MemLp (fun ω ↦ W s ω - W (τ m j) ω) 2 P :=
        (hW.memLp_eval s (by simp)).sub (hW.memLp_eval (τ m j) (by simp))
      rw [← ofReal_integral_eq_lintegral_ofReal hsub_lp.integrable_sq
        (.of_forall fun _ ↦ sq_nonneg _), hW.integral_sq_sub_of_le hsj.1.le]
      exact ENNReal.ofReal_le_ofReal (by linarith [NNReal.coe_le_coe.mpr hsj.2, hτ_step m j])
    · rw [setLIntegral_const, nnvolume_Ioc, tsub_zero, ← ENNReal.ofReal_coe_nnreal,
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1; rw [one_div_pow]; ring
  let grid (m : ℕ) (i : Fin (2 ^ m + 1)) : ℝ≥0 := τ m i
  have hgains_eq (m : ℕ) (ω : Ω) :
      simpleGains (τ m) (n m) (a m) W t ω = leftItoSum (W · ω) (W · ω) (grid m) := by
    rw [simpleGains_def, leftItoSum_def, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi1 : τ m (i.val + 1) ≤ t := hτ_last m ▸ hτ_mono m (Nat.succ_le_of_lt i.isLt)
    simp [grid, a, min_eq_left hi1, min_eq_left ((hτ_mono m (Nat.le_succ _)).trans hi1),
      Fin.val_succ, Fin.val_castSucc]
  have hm_target : MemLp (fun ω ↦ (W t ω ^ 2 - (t : ℝ)) / 2) 2 P := by
    simpa only [div_eq_inv_mul] using
      (hW.memLp_sq_sub_time t (p := 2) (by simp)).const_mul (2 : ℝ)⁻¹
  have ht2 : Tendsto (fun m ↦ eLpNorm
      (simpleGains (τ m) (n m) (a m) W t - fun ω ↦ (W t ω ^ 2 - (t : ℝ)) / 2) 2 P)
      atTop (𝓝 0) :=
    tendsto_eLpNorm_two_zero_of_tendsto_integral_sq
      (fun m ↦ (hW.memLp_simpleGains (hτ m) (fun j _ ↦ ha m j)
        (fun j _ ↦ ha₂ m j) t).sub hm_target) <|
      (hW.toIsPreBrownianReal.tendsto_integral_sq_leftItoSum_self_sub
        (grid := grid) (T := t) (fun m _ _ hij ↦ hτ_mono m hij) hτ_zero hτ_last
        (δ := fun m ↦ (t : ℝ) * (1 / 2 : ℝ) ^ m) (fun m i ↦ (hτ_step m i.val).le)
        (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num)).const_mul (t : ℝ))).congr fun m ↦
        integral_congr_ae (hW.eval_zero_ae_eq_zero.mono fun ω h0 ↦ by simp [hgains_eq m ω, h0])
  exact ae_eq_of_tendsto_eLpNorm_two
    (fun m ↦ hW.memLp_simpleGains (hτ m) (fun j _ ↦ ha m j) (fun j _ ↦ ha₂ m j) t)
    (hW.memLp_itoIntegral hc hWb t) hm_target
    ((hW.isBrownianItoIntegral_itoIntegral hc hWb).tendsto_simpleGains t
      n τ a hτ (fun m j _ ↦ ha m j) (fun m j _ ↦ ha₂ m j) herr) ht2

/-- **Localized Brownian self-integral**: for a strongly predictable filtered Brownian motion
`W`, `hW.localItoIntegral W` is `P`-indistinguishable from `fun t ω ↦ (W t ω ^ 2 - t) / 2`. -/
theorem localItoIntegral_self_indist (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hWp : IsStronglyPredictable ℱ W) :
    hW.localItoIntegral W ≡ᵐ[P] fun t ω ↦ (W t ω ^ 2 - (t : ℝ)) / 2 :=
  (hW.localItoIntegral_eq_itoIntegral_indist hc (hW.brownianIntegrable_self hWp)).trans
    (hW.itoIntegral_self_indist hc hWp)

/-- Any filtered Brownian motion `W` on a raw filtration `ℱ` (with `P`-a.s. continuous paths,
without assuming literal predictability of `W`) admits a `P`-indistinguishable modification `W'
∈ BrownianIntegrable ℱ P` whose Brownian Itô integral against `W` is `P`-indistinguishable from
`fun t ω ↦ (W t ω ^ 2 - t) / 2`. -/
theorem exists_indist_brownianIntegrable_itoIntegral_self_indist
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) :
    ∃ W' : ℝ≥0 → Ω → ℝ, W' ≡ᵐ[P] W ∧ BrownianIntegrable ℱ P W' ∧
      hW.itoIntegral W' ≡ᵐ[P] fun t ω ↦ (W t ω ^ 2 - (t : ℝ)) / 2 := by
  obtain ⟨W', hW'_pred, hW'_bm, hW'_filt, hW'_indist⟩ :=
    hW.exists_isStronglyPredictable_isBrownianReal_indist hc
  have hW'_bi := hW'_filt.brownianIntegrable_self hW'_pred
  exact ⟨W', hW'_indist, hW'_bi,
    (hW.itoIntegral_congr_driver_indist hc hW'_filt hW'_bm.cont hW'_indist.symm hW'_bi).trans
      ((hW'_filt.itoIntegral_self_indist hW'_bm.cont hW'_pred).trans
        (hW'_indist.mono fun _ hω t ↦ by dsimp only; rw [hω t]))⟩

end BrownianSelfIntegral

end TauCeti.Probability.IsFilteredPreBrownianReal

/-! ### Domain-authentic positive and negative `[Nontrivial]` witnesses -/

namespace ProbabilityTheory

/-- **Positive witness on Wiener space**: there exists a nontrivial probability space carrying a
continuous filtered Brownian motion `W` with `LocallyBrownianIntegrable ℱ P W` and
`hW.localItoIntegral W ≡ᵐ[P] fun t ω ↦ (W t ω ^ 2 - t) / 2`. -/
theorem exists_locallyBrownianIntegrable_localItoIntegral_self :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (_ : @IsProbabilityMeasure Ω mΩ P) (ℱ : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ)
      (hW : IsFilteredPreBrownianReal ℱ W P),
      Nontrivial Ω ∧ (∀ ω, Continuous (fun t ↦ W t ω)) ∧ LocallyBrownianIntegrable ℱ P W ∧
      hW.localItoIntegral W ≡ᵐ[P] fun t ω ↦ (W t ω ^ 2 - (t : ℝ)) / 2 := by
  have hm : ∀ t, StronglyMeasurable (gluedWienerProcess t) :=
    fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable
  let ℱ := Filtration.natural gluedWienerProcess hm
  have hW := isPreBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_natural hm
  have hcW : ∀ ω, Continuous (fun t ↦ gluedWienerProcess t ω) := continuous_gluedWienerProcess
  have hWp := (Filtration.stronglyAdapted_natural hm).isStronglyPredictable_of_continuous hcW
  exact ⟨ℕ → C(unitInterval, ℝ), inferInstance, stdWienerInfinitePi, inferInstance,
    ℱ, gluedWienerProcess, hW, ⟨0, fun _ ↦ ContinuousMap.const unitInterval 1,
      fun h ↦ zero_ne_one (congrArg (fun f : ℕ → C(unitInterval, ℝ) ↦ f 0 0) h)⟩,
    hcW, (hW.brownianIntegrable_self hWp).locallyBrownianIntegrable,
    hW.localItoIntegral_self_indist (.of_forall hcW) hWp⟩

/-- **Negative witness for `LocallyBrownianIntegrable`**: on `(ℝ, gaussianReal 0 1)`, the
deterministic process `H t _ = (t : ℝ)⁻¹` is strongly predictable yet fails
`LocallyBrownianIntegrable ℱ P H`. -/
theorem exists_isStronglyPredictable_not_locallyBrownianIntegrable :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (_ : @IsProbabilityMeasure Ω mΩ P) (ℱ : Filtration ℝ≥0 mΩ) (H : ℝ≥0 → Ω → ℝ),
      Nontrivial Ω ∧ IsStronglyPredictable ℱ H ∧ ¬ LocallyBrownianIntegrable ℱ P H := by
  let mℝ : MeasurableSpace ℝ := inferInstance; let P : @Measure ℝ mℝ := gaussianReal 0 1
  let ℱ : Filtration ℝ≥0 mℝ := ⟨fun _ ↦ mℝ, fun _ _ _ ↦ le_rfl, fun _ ↦ le_rfl⟩
  refine ⟨ℝ, mℝ, P, inferInstance, ℱ, fun t _ ↦ (t : ℝ)⁻¹, inferInstance,
    (NNReal.continuous_coe.measurable.inv.comp ℱ.measurable_fst_predictable).stronglyMeasurable,
    fun hlbi ↦ ?_⟩
  obtain ⟨_, hω⟩ := hlbi.ae_integrableOn_sq.exists
  have hmap : Measure.map ((↑) : ℝ≥0 → ℝ) (nnvolume.restrict (Ioc 0 (1 : ℝ≥0))) =
      volume.restrict (Ioc 0 (1 : ℝ)) := by
    have hsub : Ioc (0 : ℝ) 1 ⊆ range ((↑) : ℝ≥0 → ℝ) := fun x hx ↦ ⟨⟨x, hx.1.le⟩, rfl⟩
    rw [nnvolume_def, ← Measure.comap_coe_nnreal_restrict_Ioc, NNReal.coe_zero, NNReal.coe_one,
      NNReal.isClosedEmbedding_coe.measurableEmbedding.map_comap,
      Measure.restrict_restrict NNReal.isClosedEmbedding_coe.isClosed_range.measurableSet,
      inter_eq_right.mpr hsub]
  have hint_real : IntegrableOn (fun x : ℝ ↦ x⁻¹ ^ 2) (Ioc 0 1) volume := by
    rw [IntegrableOn, ← hmap, NNReal.isClosedEmbedding_coe.measurableEmbedding.integrable_map_iff]
    exact hω 1
  have hrpow : IntegrableOn (fun x : ℝ ↦ x ^ (-2 : ℝ)) (Ioo 0 1) volume :=
    (hint_real.mono_set Ioo_subset_Ioc_self).congr_fun
      (fun x _ ↦ by
        dsimp only; rw [show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast,
          zpow_neg, zpow_two, ← sq, inv_pow]) measurableSet_Ioo
  linarith [(intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mp hrpow]

example (T : ℝ≥0) :
    let hm : ∀ t, StronglyMeasurable (gluedWienerProcess t) :=
      fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable
    let hW := isPreBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_natural hm
    TendstoInMeasure stdWienerInfinitePi
      (fun (n : ℕ) ω ↦ sSup ((fun t ↦
        |hW.localItoIntegral
          (fun s ω' ↦ ((n : ℝ) + 1)⁻¹ * Real.sin (gluedWienerProcess s ω')) t ω -
          hW.localItoIntegral 0 t ω|) '' Icc 0 T))
      atTop 0 := by
  dsimp only
  have hm : ∀ t, StronglyMeasurable (gluedWienerProcess t) :=
    fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable
  let ℱ := Filtration.natural gluedWienerProcess hm
  have hW := isPreBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_natural hm
  have hcW : ∀ ω, Continuous (fun t ↦ gluedWienerProcess t ω) := continuous_gluedWienerProcess
  have hWp := (Filtration.stronglyAdapted_natural hm).isStronglyPredictable_of_continuous hcW
  have hK : LocallyBrownianIntegrable ℱ stdWienerInfinitePi (fun _ _ ↦ (1 : ℝ)) :=
    (locallyBrownianIntegrable_const_iff (P := stdWienerInfinitePi)).mpr stronglyMeasurable_const
  have hsin : IsStronglyPredictable ℱ (fun s ω ↦ Real.sin (gluedWienerProcess s ω)) := by
    change StronglyMeasurable[ℱ.predictable] _
    exact Real.continuous_sin.comp_stronglyMeasurable hWp
  have hzero :
      IsStronglyPredictable ℱ (0 : ℝ≥0 → (ℕ → C(unitInterval, ℝ)) → ℝ) := by
    change StronglyMeasurable[ℱ.predictable] _
    exact stronglyMeasurable_const
  refine hW.tendstoInMeasure_sSup_abs_localItoIntegral_sub (.of_forall hcW)
    (fun n ↦ hsin.const_mul ((n + 1 : ℝ)⁻¹))
    hzero hK (fun n ↦ .of_forall fun p ↦ ?_) (.of_forall fun p ↦ ?_) T
  · rw [abs_mul, abs_of_nonneg (by positivity)]
    have h1 : (n + 1 : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    have h2 : |Real.sin (gluedWienerProcess p.1 p.2)| ≤ 1 := Real.abs_sin_le_one _
    simpa only [mul_one] using mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
  · simpa using (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add
      tendsto_const_nhds)).mul_const (Real.sin (gluedWienerProcess p.1 p.2))

end ProbabilityTheory

end
end
