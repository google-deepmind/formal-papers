module

public import PaperLib.Probability.StochasticCalculus.ItoFormula.MultiItoProcess.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import PaperLib.Probability.StochasticCalculus.ItoFormula.MultiItoProcess.BoundedFormula
import PaperLib.Probability.StochasticCalculus.ItoIntegral.DoobMaximal
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Localization
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Stopping
import PaperLib.Probability.StochasticIntegration.Elementary
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Geometry.Manifold.PartitionOfUnity
import TauCeti.Probability.Finance.SimpleStrategy.Approximation
import TauCeti.Probability.Process.HittingTime
import TauCeti.Probability.Process.StochasticInterval

/-!
# Localized Multi-Brownian `C²` Itô Formulas, Exponential Discounting, and Separation Witnesses

This module lifts the one-dimensional `C²` Itô formula from locally bounded multi-Brownian Itô
processes (`ProbabilityTheory.IsBoundedMultiItoProcess.comp_contDiff`) to general localized
multi-Brownian Itô processes (`ProbabilityTheory.IsMultiLocalItoProcess`) on open domains `U ⊆ ℝ`:

1. **Localization lift** (`IsMultiLocalItoProcess.comp_contDiffOn`,
   `IsMultiLocalItoProcess.comp_contDiff`,
   `IsMultiLocalItoProcess.stoppedProcess_comp_contDiffOn`): combines joint diffusion localization,
   bounded-drift clamping, simple-holding $L^2$ approximation, hitting-time truncation, and smooth
   open-domain exhaustion.
2. **Exponential time-multiplication rule** (`IsMultiLocalItoProcess.exp_mul`): derives the Itô
   decomposition of $t \mapsto e^{c t} X_t$ via polarization of $x \mapsto x^2$.
3. **Domain-authentic `[Nontrivial]` witnesses** (`exists_isMultiLocalItoProcess_sum_sq`,
   `exists_not_isMultiLocalItoProcess_wrong_drift`): verifies that on `MultiWienerSpace (Fin 2)`,
   $(W^{(0)}_t)^2 + (W^{(1)}_t)^2$ has Itô drift `2` and does not satisfy `IsMultiLocalItoProcess`
   with zero drift.

## Main declarations

* `ProbabilityTheory.IsMultiLocalItoProcess.comp_contDiffOn`,
  `ProbabilityTheory.IsMultiLocalItoProcess.comp_contDiff`,
  `ProbabilityTheory.IsMultiLocalItoProcess.stoppedProcess_comp_contDiffOn`,
  `ProbabilityTheory.IsMultiLocalItoProcess.exp_mul`.
* `ProbabilityTheory.exists_isMultiLocalItoProcess_sum_sq`,
  `ProbabilityTheory.exists_not_isMultiLocalItoProcess_wrong_drift`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Finance TauCeti.Probability
open scoped NNReal ENNReal Topology

/-! ### 1. Predictability, smooth exhaustion, and `L²`/subsequence localization helpers -/

section PrivateHelpers

private lemma isStronglyPredictable_stoppedProcess {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → ℝ} (hX : IsStronglyPredictable ℱ X)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) :
    IsStronglyPredictable ℱ (stoppedProcess X τ) := by
  classical
  let Y : ℝ≥0 → Ω → ℝ := fun t ω ↦ if τ ω < (t : WithTop ℝ≥0) then stoppedValue X τ ω else 0
  have hY : IsStronglyPredictable ℱ Y := by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    have hgt : MeasurableSet {(p : ℝ≥0 × Ω) | τ p.2 < (p.1 : WithTop ℝ≥0)} := by
      have heq : {(p : ℝ≥0 × Ω) | τ p.2 < (p.1 : WithTop ℝ≥0)} =
          {(p : ℝ≥0 × Ω) | (p.1 : WithTop ℝ≥0) ≤ τ p.2}ᶜ := by
        ext ⟨t, ω⟩; exact (not_le (a := (t : WithTop ℝ≥0)) (b := τ ω)).symm
      rw [heq]; exact hτ.measurableSet_predictable_ge.compl
    refine Measurable.stronglyMeasurable fun S hS ↦ ?_
    have hA : MeasurableSet
        {(p : ℝ≥0 × Ω) | τ p.2 < (p.1 : WithTop ℝ≥0) ∧ stoppedValue X τ p.2 ∈ S} := by
      have hunion : {(p : ℝ≥0 × Ω) | τ p.2 < (p.1 : WithTop ℝ≥0) ∧ stoppedValue X τ p.2 ∈ S} =
          ⋃ q : ℚ, Ioi ((q : ℝ).toNNReal) ×ˢ
            (stoppedValue X τ ⁻¹' S ∩ {ω | τ ω ≤ (((q : ℝ).toNNReal : ℝ≥0) : WithTop ℝ≥0)}) := by
        ext ⟨t, ω⟩
        simp only [mem_ofPred_eq, mem_iUnion, mem_prod, mem_Ioi, mem_inter_iff, mem_preimage]
        refine ⟨fun ⟨hlt, hm⟩ ↦ ?_,
          fun ⟨q, hqt, hm, hτq⟩ ↦ ⟨hτq.trans_lt (WithTop.coe_lt_coe.mpr hqt), hm⟩⟩
        cases hτw : τ ω with
        | top => exact absurd (hτw ▸ hlt) (not_lt_of_ge le_top)
        | coe u =>
          rw [hτw, WithTop.coe_lt_coe] at hlt
          obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (NNReal.coe_lt_coe.mpr hlt)
          have hq0 : (0 : ℝ) ≤ q := u.coe_nonneg.trans hq1.le
          exact ⟨q, by rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hq0]; exact hq2, hm,
            by rw [WithTop.coe_le_coe, ← NNReal.coe_le_coe, Real.coe_toNNReal _ hq0]; exact hq1.le⟩
      rw [hunion]
      exact MeasurableSet.iUnion fun q ↦ measurableSet_predictable_Ioi_prod
        (measurableSet_preimage_stoppedValue_inter hX.isStronglyProgressive hτ hS
          ((q : ℝ).toNNReal))
    have hpre : Function.uncurry Y ⁻¹' S =
        {(p : ℝ≥0 × Ω) | τ p.2 < (p.1 : WithTop ℝ≥0) ∧ stoppedValue X τ p.2 ∈ S} ∪
          if (0 : ℝ) ∈ S then {(p : ℝ≥0 × Ω) | τ p.2 < (p.1 : WithTop ℝ≥0)}ᶜ else ∅ := by
      ext ⟨t, ω⟩; simp only [mem_preimage, Function.uncurry, Y, mem_union, mem_ofPred_eq]
      by_cases hlt : τ ω < (t : WithTop ℝ≥0) <;> by_cases h0 : (0 : ℝ) ∈ S
      · rw [ite_eq_left hlt, ite_eq_left h0]; simp only [mem_compl_iff, mem_ofPred_eq]; tauto
      · rw [ite_eq_left hlt, ite_eq_right h0]; simp only [mem_empty_iff_false]; tauto
      · rw [ite_eq_right hlt, ite_eq_left h0]; simp only [mem_compl_iff, mem_ofPred_eq]; tauto
      · rw [ite_eq_right hlt, ite_eq_right h0]; simp only [mem_empty_iff_false]; tauto
    rw [hpre]; refine hA.union ?_; split_ifs; exacts [hgt.compl, MeasurableSet.empty]
  have hsum : stoppedProcess X τ =
      (fun (t : ℝ≥0) ω ↦ if (t : WithTop ℝ≥0) ≤ τ ω then X t ω else 0) + Y := by
    ext t ω; simp only [Pi.add_apply, Y]; by_cases hle : (t : WithTop ℝ≥0) ≤ τ ω
    · rw [stoppedProcess_eq_of_le hle, ite_eq_left hle, ite_eq_right (not_lt_of_ge hle), add_zero]
    · have hlt := lt_of_not_ge hle
      rw [ite_eq_right hle, ite_eq_left hlt, zero_add, stoppedProcess_eq_of_ge hlt.le]; rfl
  rw [hsum]; exact (hX.ite_le hτ).add hY

private lemma integral_Ioc_ite_le_eq_stoppedProcess {Ω : Type*} {f : ℝ≥0 → Ω → ℝ}
    {τ : Ω → WithTop ℝ≥0} (t : ℝ≥0) (ω : Ω) :
    (∫ s in Ioc 0 t, (if (s : WithTop ℝ≥0) ≤ τ ω then f s ω else 0) ∂nnvolume) =
      stoppedProcess (fun u ω' ↦ ∫ s in Ioc 0 u, f s ω' ∂nnvolume) τ t ω := by
  by_cases hle : (t : WithTop ℝ≥0) ≤ τ ω
  · rw [stoppedProcess_eq_of_le hle]
    exact setIntegral_congr_fun measurableSet_Ioc fun _ hs ↦
      ite_eq_left ((WithTop.coe_le_coe.mpr hs.2).trans hle)
  · have hlt := lt_of_not_ge hle
    cases hτ : τ ω with
    | top => exact absurd (hτ ▸ le_top) hle
    | coe u =>
      have hut : u ≤ t := WithTop.coe_le_coe.mp (hτ ▸ hlt.le)
      rw [stoppedProcess_eq_of_ge hlt.le, show (τ ω).untopA = u by rw [hτ]; rfl,
        ← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
      congr 1 with s
      by_cases hs : s ∈ Ioc 0 u
      · rw [indicator_of_mem (show s ∈ Ioc 0 t from ⟨hs.1, hs.2.trans hut⟩), indicator_of_mem hs,
          ite_eq_left (WithTop.coe_le_coe.mpr hs.2)]
      · rw [indicator_of_notMem hs]; by_cases hst : s ∈ Ioc 0 t
        · rw [indicator_of_mem hst, ite_eq_right fun h ↦ hs ⟨hst.1, WithTop.coe_le_coe.mp h⟩]
        · rw [indicator_of_notMem hst]

private lemma ite_le_inf {Ω : Type*}
    [DecidableRel ((· ≤ ·) : WithTop ℝ≥0 → WithTop ℝ≥0 → Prop)]
    (H : ℝ≥0 → Ω → ℝ) (σ τ : Ω → WithTop ℝ≥0) :
    (fun (t : ℝ≥0) ω ↦ if (t : WithTop ℝ≥0) ≤ (σ ⊓ τ) ω then H t ω else 0) =
      fun (t : ℝ≥0) ω ↦ if (t : WithTop ℝ≥0) ≤ τ ω then
        (if (t : WithTop ℝ≥0) ≤ σ ω then H t ω else 0) else 0 := by
  ext t ω; change (if (t : WithTop ℝ≥0) ≤ σ ω ⊓ τ ω then H t ω else 0) = _
  by_cases h1 : (t : WithTop ℝ≥0) ≤ σ ω <;> by_cases h2 : (t : WithTop ℝ≥0) ≤ τ ω
  · rw [ite_eq_left (le_inf h1 h2), ite_eq_left h2, ite_eq_left h1]
  · rw [ite_eq_right (fun h ↦ h2 (h.trans inf_le_right)), ite_eq_right h2]
  · rw [ite_eq_right (fun h ↦ h1 (h.trans inf_le_left)), ite_eq_left h2, ite_eq_right h1]
  · rw [ite_eq_right (fun h ↦ h1 (h.trans inf_le_left)), ite_eq_right h2]

private lemma continuous_deriv_deriv_of_contDiff_two {G : ℝ → ℝ} (hG : ContDiff ℝ 2 G) :
    Continuous (deriv (deriv G)) := (hG.deriv' (n := 1)).continuous_deriv_one

private lemma ae_integrableOn_of_locallyBounded {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {g μ : ℝ≥0 → Ω → ℝ}
    (hg_pred : IsStronglyPredictable ℱ g) (hμ_pred : IsStronglyPredictable ℱ μ)
    (hg_bdd : ∀ᵐ ω ∂P, ∀ T : ℝ≥0, ∃ C : ℝ, ∀ s ∈ Ioc 0 T, |g s ω| ≤ C)
    (hμ_int : ∀ᵐ ω ∂P, ∀ T : ℝ≥0, IntegrableOn (fun s ↦ μ s ω) (Ioc 0 T) nnvolume) :
    ∀ᵐ ω ∂P, ∀ T : ℝ≥0, IntegrableOn (fun s ↦ g s ω * μ s ω) (Ioc 0 T) nnvolume := by
  filter_upwards [hg_bdd, hμ_int] with ω hgb hμi T
  obtain ⟨C, hC⟩ := hgb T
  refine ((hμi T).norm.const_mul (max C 0)).mono'
    ((((hg_pred.mul hμ_pred).mono ℱ.predictable_le_prod).measurable.comp
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
    ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right ((hC s hs).trans (le_max_left _ _)) (abs_nonneg _))

private lemma locallyBrownianIntegrable_mul_of_ae_bdd {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {g σ : ℝ≥0 → Ω → ℝ}
    (hg_pred : IsStronglyPredictable ℱ g)
    (hg_bdd : ∀ᵐ ω ∂P, ∀ T : ℝ≥0, ∃ C : ℝ, ∀ s ∈ Ioc 0 T, |g s ω| ≤ C)
    (hσ : LocallyBrownianIntegrable ℱ P σ) :
    LocallyBrownianIntegrable ℱ P (fun t ω ↦ g t ω * σ t ω) := by
  refine ⟨hg_pred.mul hσ.isStronglyPredictable, ?_⟩
  filter_upwards [hg_bdd, hσ.ae_memLp] with ω hgb hm T
  obtain ⟨C, hC⟩ := hgb T
  rw [← NNReal.coe_zero, Measure.comap_coe_nnreal_restrict_Ioc, ← nnvolume_def]
  have hm' : MemLp (fun s ↦ σ s ω) 2 (nnvolume.restrict (Ioc 0 T)) := by
    simpa only [← NNReal.coe_zero, Measure.comap_coe_nnreal_restrict_Ioc, ← nnvolume_def]
      using hm T
  refine (hm'.const_mul (max C 0)).mono
    ((((hg_pred.mul hσ.isStronglyPredictable).mono ℱ.predictable_le_prod).measurable.comp
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
    ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ by
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (le_max_right C 0)]
      exact mul_le_mul_of_nonneg_right ((hC s hs).trans (le_max_left _ _)) (abs_nonneg _))

private lemma exists_exhaustion_contDiff_bdd_eqOn {U : Set ℝ} (hU : IsOpen U) {F : ℝ → ℝ}
    (hF : ContDiffOn ℝ 2 F U) :
    ∃ (O : ℕ → Set ℝ) (Fn : ℕ → ℝ → ℝ) (Mn : ℕ → ℝ),
      (∀ n, IsOpen (O n)) ∧ Monotone O ∧ (∀ x ∈ U, ∃ n, x ∈ O n) ∧
      ∀ n, 0 ≤ Mn n ∧ ContDiff ℝ 2 (Fn n) ∧
        (∀ x, |deriv (Fn n) x| ≤ Mn n ∧ |deriv (deriv (Fn n)) x| ≤ Mn n) ∧
        ∀ x ∈ O n, Fn n x = F x ∧ deriv (Fn n) x = deriv F x ∧
          deriv (deriv (Fn n)) x = deriv (deriv F) x := by
  classical
  let dU : ℝ → ℝ := fun x ↦ if U = univ then 1 else Metric.infDist x Uᶜ
  have hdU_cont : Continuous dU := by
    dsimp [dU]; split_ifs; exacts [continuous_const, Metric.continuous_infDist_pt Uᶜ]
  let O (n : ℕ) : Set ℝ := {x : ℝ | |x| < (n + 1 : ℝ) ∧ ((n + 1 : ℝ)⁻¹) < dU x}
  have hO_open (n : ℕ) : IsOpen (O n) :=
    (isOpen_lt continuous_abs continuous_const).inter (isOpen_lt continuous_const hdU_cont)
  have hO_mono : Monotone O := fun m n hmn x hx ↦ by
    have hmn' : (m + 1 : ℝ) ≤ (n + 1 : ℝ) := by exact_mod_cast Nat.succ_le_succ hmn
    exact ⟨hx.1.trans_le hmn', (inv_anti₀ (by positivity) hmn').trans_lt hx.2⟩
  have hO_cover : ∀ x ∈ U, ∃ n, x ∈ O n := fun x hx ↦ by
    have hd_pos : 0 < dU x := by
      dsimp [dU]; split_ifs with hUu
      · exact zero_lt_one
      · exact (hU.isClosed_compl.notMem_iff_infDist_pos (nonempty_compl.mpr hUu)).mp
          (by simpa using hx)
    obtain ⟨n₁, hn₁⟩ := exists_nat_gt |x|; obtain ⟨n₂, hn₂⟩ := exists_nat_gt (dU x)⁻¹
    refine ⟨max n₁ n₂,
      hn₁.trans_le (by exact_mod_cast (le_max_left n₁ n₂).trans (Nat.le_succ _)), ?_⟩
    rw [inv_lt_comm₀ (by positivity) hd_pos]
    exact hn₂.trans_le (by exact_mod_cast (le_max_right n₁ n₂).trans (Nat.le_succ _))
  have hbuild (n : ℕ) : ∃ (G : ℝ → ℝ) (M : ℝ), 0 ≤ M ∧ ContDiff ℝ 2 G ∧
      (∀ x, |deriv G x| ≤ M ∧ |deriv (deriv G) x| ≤ M) ∧
      ∀ x ∈ O n, G x = F x ∧ deriv G x = deriv F x ∧ deriv (deriv G) x = deriv (deriv F) x := by
    let K : Set ℝ := {x : ℝ | |x| ≤ (n + 2 : ℝ) ∧ ((n + 2 : ℝ)⁻¹) ≤ dU x}
    let W : Set ℝ := O (n + 2)
    let C : Set ℝ := {x : ℝ | |x| ≤ (n + 3 : ℝ) ∧ ((n + 3 : ℝ)⁻¹) ≤ dU x}
    have hK_cl : IsClosed K :=
      (isClosed_le continuous_abs continuous_const).inter (isClosed_le continuous_const hdU_cont)
    have hC_cl : IsClosed C :=
      (isClosed_le continuous_abs continuous_const).inter (isClosed_le continuous_const hdU_cont)
    have hC_cpt : IsCompact C :=
      (isCompact_Icc (a := -(n + 3 : ℝ)) (b := (n + 3 : ℝ))).of_isClosed_subset hC_cl
        fun _ hx ↦ abs_le.mp hx.1
    have hKW : K ⊆ W := fun _ hx ↦ by
      have h1 : (n + 2 : ℝ) < ((n + 2 : ℕ) + 1 : ℝ) := by push_cast; linarith
      exact ⟨hx.1.trans_lt h1, (inv_strictAnti₀ (by positivity) h1).trans_le hx.2⟩
    have hWC : W ⊆ C := fun _ hx ↦ by
      have he : ((n + 2 : ℕ) : ℝ) + 1 = (n : ℝ) + 3 := by push_cast; ring
      exact ⟨by linarith [hx.1], by rw [← he]; exact hx.2.le⟩
    have hCU : C ⊆ U := fun x hx ↦ by
      by_cases hUu : U = univ
      · rw [hUu]; trivial
      · have hpos : 0 < Metric.infDist x Uᶜ := by
          have := hx.2; dsimp [dU] at this; rw [ite_eq_right hUu] at this
          exact lt_of_lt_of_le (by positivity) this
        by_contra hnot; linarith [Metric.infDist_zero_of_mem (show x ∈ Uᶜ from hnot)]
    obtain ⟨φ, hφ_cd, -, hφ_zero, hφ_one⟩ :=
      exists_contDiff_zero_iff_one_iff_of_isClosed (n := 2) (hO_open (n + 2)).isClosed_compl
        hK_cl (disjoint_compl_left_iff_subset.mpr hKW)
    let G : ℝ → ℝ := fun x ↦ if x ∈ U then φ x * F x else 0
    have hG_z : ∀ x ∈ Cᶜ, G =ᶠ[𝓝 x] 0 := fun x hx ↦
      Filter.mem_of_superset (hC_cl.isOpen_compl.mem_nhds hx) fun y hy ↦ by
        have hφy : φ y = 0 := (hφ_zero y).mp fun h ↦ hy (hWC h)
        dsimp [G]; split_ifs <;> simp [hφy]
    have hG_cd : ContDiff ℝ 2 G := by
      rw [contDiff_iff_contDiffAt]; intro x
      by_cases hxU : x ∈ U
      · exact (hφ_cd.contDiffAt.mul ((hF x hxU).contDiffAt (hU.mem_nhds hxU))).congr_of_eventuallyEq
          (Filter.mem_of_superset (hU.mem_nhds hxU) fun y hy ↦ by simp [G, hy])
      · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq (hG_z x fun h ↦ hxU (hCU h))
    obtain ⟨M₁, hM₁⟩ := hC_cpt.exists_bound_of_continuousOn
      (hG_cd.continuous_deriv (by norm_num)).continuousOn
    obtain ⟨M₂, hM₂⟩ := hC_cpt.exists_bound_of_continuousOn
      (continuous_deriv_deriv_of_contDiff_two hG_cd).continuousOn
    refine ⟨G, max (max M₁ M₂) 0, le_max_right _ _, hG_cd, fun x ↦ ?_, fun x hx ↦ ?_⟩
    · by_cases hxC : x ∈ C
      · exact ⟨(by simpa [Real.norm_eq_abs] using hM₁ x hxC : |deriv G x| ≤ M₁).trans
          ((le_max_left _ _).trans (le_max_left _ _)),
          (by simpa [Real.norm_eq_abs] using hM₂ x hxC : |deriv (deriv G) x| ≤ M₂).trans
          ((le_max_right _ _).trans (le_max_left _ _))⟩
      · have hG'z : deriv G =ᶠ[𝓝 x] 0 :=
          Filter.mem_of_superset (hC_cl.isOpen_compl.mem_nhds hxC) fun y hy ↦ by
            simpa using (hG_z y hy).deriv_eq
        rw [show deriv G x = 0 by simpa using (hG_z x hxC).deriv_eq,
          show deriv (deriv G) x = 0 by simpa using hG'z.deriv_eq, abs_zero]
        exact ⟨le_max_right _ _, le_max_right _ _⟩
    · have hO1K : O (n + 1) ⊆ K := fun _ hy ↦ by
        have he : ((n + 1 : ℕ) : ℝ) + 1 = (n : ℝ) + 2 := by push_cast; ring
        exact ⟨by linarith [hy.1], by rw [← he]; exact hy.2.le⟩
      have hevAt {y : ℝ} (hy : y ∈ O (n + 1)) : G =ᶠ[𝓝 y] F :=
        Filter.mem_of_superset ((hO_open (n + 1)).mem_nhds hy) fun z hz ↦ by
          have hzK := hO1K hz; simp [G, hCU (hWC (hKW hzK)), (hφ_one z).mp hzK]
      have hx1 : x ∈ O (n + 1) := hO_mono (Nat.le_succ n) hx
      have hev' : deriv G =ᶠ[𝓝 x] deriv F :=
        Filter.mem_of_superset ((hO_open (n + 1)).mem_nhds hx1) fun y hy ↦ (hevAt hy).deriv_eq
      exact ⟨(hevAt hx1).self_of_nhds, (hevAt hx1).deriv_eq, hev'.deriv_eq⟩
  choose Fn Mn hMn using hbuild
  exact ⟨O, Fn, Mn, hO_open, hO_mono, hO_cover, hMn⟩

private lemma integral_sq_eq_eLpNorm_toReal_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : MemLp f 2 μ) :
    ∫ x, (f x) ^ 2 ∂μ = (eLpNorm f 2 μ).toReal ^ 2 := by
  have h1 := eLpNorm_eq_lintegral_rpow_eNorm_toReal (μ := μ) (p := 2) (f := f)
    (OfNat.ofNat_ne_zero 2) ENNReal.ofNat_ne_top hf.aestronglyMeasurable
  have h2 : ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ = ENNReal.ofReal (∫ x, (f x) ^ 2 ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hf.integrable_sq (.of_forall fun _ ↦ sq_nonneg _)]
    exact lintegral_congr fun x ↦ by
      rw [ENNReal.rpow_two, Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _) 2, sq_abs]
  have h3 : (eLpNorm f 2 μ).toReal = (∫ x, (f x) ^ 2 ∂μ) ^ (1 / 2 : ℝ) := by
    rw [h1, ENNReal.toReal_ofNat, h2, ← ENNReal.toReal_rpow,
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)]
  rw [h3, ← Real.rpow_two, ← Real.rpow_mul (integral_nonneg fun _ ↦ sq_nonneg _),
    one_div_mul_cancel two_ne_zero, Real.rpow_one]

private lemma brownianIntegrable_ite_le_mul {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {Y S : ℝ≥0 → Ω → ℝ} {g : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hg : Continuous g) (hg_bdd : ∀ x, |g x| ≤ M)
    (hY : IsStronglyPredictable ℱ Y) (hS : BrownianIntegrable ℱ P S) (t : ℝ≥0) :
    BrownianIntegrable ℱ P (fun s ω ↦ if s ≤ t then g (Y s ω) * S s ω else 0) := by
  have hmul : IsStronglyPredictable ℱ (fun s ω ↦ g (Y s ω) * S s ω) :=
    (hg.comp_stronglyMeasurable hY).mul hS.isStronglyPredictable
  have hp : IsStronglyPredictable ℱ (fun s ω ↦ if s ≤ t then g (Y s ω) * S s ω else 0) := by
    simpa only [Function.const_apply, WithTop.coe_le_coe] using
      hmul.ite_le (isStoppingTime_const ℱ t)
  refine ⟨hp, fun T ↦ ((hS.memLp T).const_mul M).mono
    (hp.mono ℱ.predictable_le_prod).aestronglyMeasurable (.of_forall fun p ↦ ?_)⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg hM]
  dsimp [Function.uncurry]; by_cases hst : p.1 ≤ t
  · rw [ite_eq_left hst, abs_mul]; exact mul_le_mul_of_nonneg_right (hg_bdd _) (abs_nonneg _)
  · rw [ite_eq_right hst, abs_zero]; exact mul_nonneg hM (abs_nonneg _)

private lemma tendstoInMeasure_sq_integral {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] {ℱ : Filtration ℝ≥0 mΩ} {hm : ℕ → ℝ≥0 → Ω → ℝ} {h : ℝ≥0 → Ω → ℝ} (t : ℝ≥0)
    (hhm : ∀ m, BrownianIntegrable ℱ P (hm m)) (hh : BrownianIntegrable ℱ P h)
    (hL2 : Tendsto (fun m ↦ eLpNorm
      (Function.uncurry (hm m) - Function.uncurry h) 2 ((timeMeasure t).prod P)) atTop (𝓝 0)) :
    TendstoInMeasure P (fun m ω ↦ ∫ s in Ioc 0 t, (hm m s ω - h s ω) ^ 2 ∂nnvolume) atTop 0 := by
  have hsq : Tendsto (fun m ↦ ENNReal.ofReal (∫ p, (hm m p.1 p.2 - h p.1 p.2) ^ 2
      ∂((timeMeasure t).prod P))) atTop (𝓝 0) := by
    have h0 : Tendsto (fun m ↦ (eLpNorm (Function.uncurry (hm m) - Function.uncurry h) 2
        ((timeMeasure t).prod P)).toReal ^ 2) atTop (𝓝 0) := by
      simpa using ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hL2).pow 2
    have h1 : Tendsto (fun m ↦ ∫ p, (hm m p.1 p.2 - h p.1 p.2) ^ 2 ∂((timeMeasure t).prod P))
        atTop (𝓝 0) := h0.congr fun m ↦
      (integral_sq_eq_eLpNorm_toReal_sq (((hhm m).memLp_timeMeasure t).sub
        (hh.memLp_timeMeasure t))).symm
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp h1
  have hL1 : Tendsto (fun m ↦ eLpNorm
      (fun ω ↦ ∫ s in Ioc 0 t, (hm m s ω - h s ω) ^ 2 ∂nnvolume) 1 P) atTop (𝓝 0) := by
    refine hsq.congr fun m ↦ ?_
    have hd := ((hhm m).memLp_timeMeasure t).sub (hh.memLp_timeMeasure t)
    have hQ_aem :
        AEStronglyMeasurable (fun ω ↦ ∫ s in Ioc 0 t, (hm m s ω - h s ω) ^ 2 ∂nnvolume) P :=
      hd.integrable_sq.integral_prod_right.aestronglyMeasurable.congr (.of_forall fun _ ↦ by
        rw [timeMeasure_def, nnvolume_def]; rfl)
    rw [eLpNorm_one_eq_lintegral_eNorm hQ_aem]
    change ENNReal.ofReal (∫ p, (Function.uncurry (hm m) - Function.uncurry h) p ^ 2
      ∂((timeMeasure t).prod P)) = _
    rw [ofReal_integral_eq_lintegral_ofReal hd.integrable_sq (.of_forall fun _ ↦ sq_nonneg _),
      lintegral_prod_symm (f := fun p ↦ ENNReal.ofReal ((Function.uncurry (hm m) -
        Function.uncurry h) p ^ 2))
        (ENNReal.continuous_ofReal.measurable.comp_aemeasurable hd.integrable_sq.aemeasurable)]
    refine lintegral_congr_ae (hd.integrable_sq.prod_left_ae.mono fun _ hω ↦ ?_)
    dsimp only
    rw [Real.eNorm_eq_ofReal (integral_nonneg fun _ ↦ sq_nonneg _), timeMeasure_def, ← nnvolume_def,
      ofReal_integral_eq_lintegral_ofReal (by
        simpa only [timeMeasure_def, ← nnvolume_def, Pi.sub_apply, Function.uncurry] using hω)
        (.of_forall fun _ ↦ sq_nonneg _)]; rfl
  exact tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero (by simpa using hL1)

private lemma tendstoInMeasure_sSup_itoIntegral {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {σm : ℕ → ℝ≥0 → Ω → ℝ} {σ : ℝ≥0 → Ω → ℝ} (t : ℝ≥0)
    (hσm : ∀ m, BrownianIntegrable ℱ P (σm m)) (hσ : BrownianIntegrable ℱ P σ)
    (hL2 : Tendsto (fun m ↦ eLpNorm
      (Function.uncurry (σm m) - Function.uncurry σ) 2 ((timeMeasure t).prod P)) atTop (𝓝 0)) :
    TendstoInMeasure P (fun m ω ↦ sSup ((fun s ↦
      |hW.itoIntegral (σm m) s ω - hW.itoIntegral σ s ω|) '' Icc 0 t)) atTop 0 := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  let S (m : ℕ) (ω : Ω) : ℝ :=
    sSup ((fun s ↦ |hW.itoIntegral (σm m) s ω - hW.itoIntegral σ s ω|) '' Icc 0 t)
  have hS_lp (m : ℕ) : MemLp (S m) 2 P ∧
      ∫ ω, (S m ω) ^ 2 ∂P ≤ 4 * ∫ p, (σm m p.1 p.2 - σ p.1 p.2) ^ 2 ∂((timeMeasure t).prod P) := by
    have heq_m : S m =ᵐ[P] fun ω ↦ sSup ((fun s ↦ |hW.itoIntegral (σm m - σ) s ω|) '' Icc 0 t) :=
      (hW.itoIntegral_sub_indist hc (hσm m) hσ).mono fun ω hω ↦ by
        dsimp [S]; congr 1; ext y; simp only [mem_image]
        exact ⟨fun ⟨s, hs, hy⟩ ↦ ⟨s, hs, by simpa [hω s] using hy⟩,
          fun ⟨s, hs, hy⟩ ↦ ⟨s, hs, by simpa [hω s] using hy⟩⟩
    refine ⟨(hW.memLp_sSup_abs_itoIntegral hc ((hσm m).sub hσ) t).ae_eq heq_m.symm, ?_⟩
    rw [integral_congr_ae (heq_m.mono fun _ h ↦ congrArg (· ^ 2) h)]
    exact hW.integral_sq_sSup_abs_itoIntegral_le hc ((hσm m).sub hσ) t
  have hsq : Tendsto (fun m ↦ ∫ p, (σm m p.1 p.2 - σ p.1 p.2) ^ 2 ∂((timeMeasure t).prod P))
      atTop (𝓝 0) := by
    have h0 : Tendsto (fun m ↦ (eLpNorm (Function.uncurry (σm m) - Function.uncurry σ) 2
        ((timeMeasure t).prod P)).toReal ^ 2) atTop (𝓝 0) := by
      simpa using ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hL2).pow 2
    exact h0.congr fun m ↦ (integral_sq_eq_eLpNorm_toReal_sq
      (((hσm m).memLp_timeMeasure t).sub (hσ.memLp_timeMeasure t))).symm
  exact tendstoInMeasure_of_tendsto_eLpNorm (OfNat.ofNat_ne_zero 2) (by
    simpa using MeasureTheory.tendsto_eLpNorm_two_zero_of_tendsto_integral_sq (fun m ↦ (hS_lp m).1)
      (squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (fun m ↦ (hS_lp m).2)
        (by simpa using hsq.const_mul 4)))

private lemma tendsto_integral_mul_sq_sub_sq {t : ℝ≥0} {g f : ℕ → ℝ≥0 → ℝ} {f0 : ℝ≥0 → ℝ}
    {M : ℝ} (hM : 0 ≤ M) (hg_bdd : ∀ n s, |g n s| ≤ M)
    (hg_m : ∀ n, AEStronglyMeasurable (g n) (nnvolume.restrict (Ioc 0 t)))
    (hf0_sq : IntegrableOn (fun s ↦ (f0 s) ^ 2) (Ioc 0 t) nnvolume)
    (hfk_sq : ∀ n, IntegrableOn (fun s ↦ (f n s) ^ 2) (Ioc 0 t) nnvolume)
    (hdiff_sq : ∀ n, IntegrableOn (fun s ↦ (f n s - f0 s) ^ 2) (Ioc 0 t) nnvolume)
    (hQ : Tendsto (fun n ↦ ∫ s in Ioc 0 t, (f n s - f0 s) ^ 2 ∂nnvolume) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ s in Ioc 0 t, g n s * ((f n s) ^ 2 - (f0 s) ^ 2) ∂nnvolume)
      atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  let I0 : ℝ := ∫ s in Ioc 0 t, (f0 s) ^ 2 ∂nnvolume
  have hI0 : 0 ≤ I0 := integral_nonneg fun _ ↦ sq_nonneg _
  let η : ℝ := ε / (2 * (M + 1) * (I0 + 1)); have hη : 0 < η := by positivity
  let Cη : ℝ := (M + 1) * (1 + 1 / η); have hCη : 0 < Cη := by positivity
  filter_upwards [hQ.eventually (Iio_mem_nhds (div_pos (half_pos hε) hCη))] with n hk
  rw [Real.dist_eq, sub_zero]
  have hpt (s : ℝ≥0) : |g n s * ((f n s) ^ 2 - (f0 s) ^ 2)| ≤
      Cη * (f n s - f0 s) ^ 2 + M * η * (f0 s) ^ 2 := by
    have hsq : |(f n s) ^ 2 - (f0 s) ^ 2| ≤ (1 + 1 / η) * (f n s - f0 s) ^ 2 + η * (f0 s) ^ 2 := by
      rw [show (f n s) ^ 2 - (f0 s) ^ 2 = (f n s - f0 s) ^ 2 + 2 * f0 s * (f n s - f0 s) by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_of_nonneg (sq_nonneg _), abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      have h0 : 0 ≤ (|f n s - f0 s| - η * |f0 s|) ^ 2 := sq_nonneg _
      have h1 : (1 / η) * |f n s - f0 s| ^ 2 * η = |f n s - f0 s| ^ 2 := by field_simp
      rw [← sq_abs (f n s - f0 s), ← sq_abs (f0 s)]; nlinarith
    calc |g n s * ((f n s) ^ 2 - (f0 s) ^ 2)| = |g n s| * |(f n s) ^ 2 - (f0 s) ^ 2| := abs_mul _ _
      _ ≤ M * ((1 + 1 / η) * (f n s - f0 s) ^ 2 + η * (f0 s) ^ 2) :=
          mul_le_mul (hg_bdd n s) hsq (abs_nonneg _) hM
      _ ≤ Cη * (f n s - f0 s) ^ 2 + M * η * (f0 s) ^ 2 := by
          dsimp [Cη]; nlinarith [sq_nonneg (f n s - f0 s), one_div_pos.mpr hη]
  have hint_l : IntegrableOn (fun s ↦ g n s * ((f n s) ^ 2 - (f0 s) ^ 2)) (Ioc 0 t) nnvolume :=
    (((hfk_sq n).sub hf0_sq).norm.const_mul M).mono'
      ((hg_m n).mul ((hfk_sq n).sub hf0_sq).aestronglyMeasurable)
      (.of_forall fun s ↦ by
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hg_bdd n s) (abs_nonneg _))
  have hnorm_le : |∫ s in Ioc 0 t, g n s * ((f n s) ^ 2 - (f0 s) ^ 2) ∂nnvolume| ≤
      ∫ s in Ioc 0 t, |g n s * ((f n s) ^ 2 - (f0 s) ^ 2)| ∂nnvolume := by
    simpa only [Real.norm_eq_abs] using
      norm_integral_le_integral_norm (fun s ↦ g n s * ((f n s) ^ 2 - (f0 s) ^ 2))
  calc |∫ s in Ioc 0 t, g n s * ((f n s) ^ 2 - (f0 s) ^ 2) ∂nnvolume|
      ≤ ∫ s in Ioc 0 t, (Cη * (f n s - f0 s) ^ 2 + M * η * (f0 s) ^ 2) ∂nnvolume :=
        hnorm_le.trans <| integral_mono (hint_l.norm.congr (.of_forall fun _ ↦ Real.norm_eq_abs _))
          (((hdiff_sq n).const_mul Cη).add (hf0_sq.const_mul _)) hpt
    _ = Cη * (∫ s in Ioc 0 t, (f n s - f0 s) ^ 2 ∂nnvolume) + M * η * I0 := by
        rw [integral_add ((hdiff_sq n).const_mul Cη) (hf0_sq.const_mul _), integral_const_mul,
          integral_const_mul]
    _ < ε / 2 + ε / 2 := by
        have ht1 : Cη * (∫ s in Ioc 0 t, (f n s - f0 s) ^ 2 ∂nnvolume) < ε / 2 := by
          have := (lt_div_iff₀' hCη).mp hk; linarith
        have ht2 : M * η * I0 < ε / 2 := by
          dsimp [η]; have hden : 0 < (M + 1) * (I0 + 1) := by positivity
          have hfrac : M * I0 / ((M + 1) * (I0 + 1)) < 1 := by rw [div_lt_one hden]; nlinarith
          have heq : M * (ε / (2 * (M + 1) * (I0 + 1))) * I0 =
              (ε / 2) * (M * I0 / ((M + 1) * (I0 + 1))) := by
            have : (M + 1) * (I0 + 1) ≠ 0 := hden.ne'
            field_simp
          rw [heq]; exact (mul_lt_mul_of_pos_left hfrac (half_pos hε)).trans_eq (mul_one _)
        linarith
    _ = ε := add_halves ε

private lemma exists_joint_subseq_tendsto_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ι : Type*} [Finite ι] {f : ι → ℕ → Ω → ℝ} {g : ι → Ω → ℝ}
    (hf : ∀ i : ι, TendstoInMeasure P (f i) atTop (g i)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ i : ι, ∀ᵐ ω ∂P, Tendsto (fun n ↦ f i (φ n) ω) atTop (𝓝 (g i ω)) := by
  classical
  cases nonempty_fintype ι
  have hex : ∀ s : Finset ι, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ i ∈ s, ∀ᵐ ω ∂P, Tendsto (fun n ↦ f i (φ n) ω) atTop (𝓝 (g i ω)) := by
    intro s; induction s using Finset.induction_on with
    | empty => exact ⟨id, strictMono_id, fun _ hi ↦ absurd hi (by simp)⟩
    | insert j s' _ ih =>
      obtain ⟨φ', hφ', hs'⟩ := ih
      obtain ⟨ψ, hψ, hj_ae⟩ := ((hf j).comp hφ'.tendsto_atTop).exists_seq_tendsto_ae
      refine ⟨φ' ∘ ψ, hφ'.comp hψ, fun i hi ↦ ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | his
      · exact hj_ae
      · exact (hs' i his).mono fun _ hω ↦ hω.comp hψ.tendsto_atTop
  obtain ⟨φ, hφ, hall⟩ := hex Finset.univ
  exact ⟨φ, hφ, fun i ↦ hall i (Finset.mem_univ i)⟩

private lemma abs_le_of_le_hittingAfter {Ω : Type*} {Y : ℝ≥0 → Ω → ℝ} {L : ℝ} {R : ℕ} {ω : Ω}
    (hc : Continuous (fun s ↦ |Y s ω|)) (h0 : |Y 0 ω| ≤ L) {s : ℝ≥0}
    (hs : (s : WithTop ℝ≥0) ≤ Function.hittingAfter (fun r ↦ |Y r ω|) (Ici (R : ℝ)) 0) :
    |Y s ω| ≤ max (R : ℝ) L := by
  by_cases h0R : |Y 0 ω| ≤ (R : ℝ)
  · exact (hc.le_of_le_hittingAfter_Ici (X := fun r ω' ↦ |Y r ω'|) zero_le h0R hs).trans
      (le_max_left _ _)
  · have hle0 : (s : WithTop ℝ≥0) ≤ ((0 : ℝ≥0) : WithTop ℝ≥0) :=
      hs.trans (Function.hittingAfter_le_of_mem le_rfl (le_of_not_ge h0R))
    have hs0 : s = 0 := le_antisymm (WithTop.coe_le_coe.mp hle0) zero_le
    rw [hs0]; exact h0.trans (le_max_right _ _)

end PrivateHelpers

namespace ProbabilityTheory

/-! ### 2. Localization lift to `IsMultiLocalItoProcess` `C²` Itô formulas & `exp_mul` -/

section LocalizedItoFormula

variable {κ : Type*} [Fintype κ]

private lemma exists_joint_localizing_bi
    {b : κ → ℝ≥0 → MultiWienerSpace κ → ℝ}
    (hb : ∀ k : κ,
      LocallyBrownianIntegrable (multiWienerFiltration κ) (multiWienerMeasure κ) (b k)) :
    ∃ σ : ℕ → MultiWienerSpace κ → WithTop ℝ≥0,
      IsLocalizingSequence (multiWienerFiltration κ) σ (multiWienerMeasure κ) ∧
      ∀ n : ℕ, ∀ k : κ, BrownianIntegrable (multiWienerFiltration κ) (multiWienerMeasure κ)
        (fun t ω ↦ if (t : WithTop ℝ≥0) ≤ σ n ω then b k t ω else 0) := by
  classical
  let ℱ := multiWienerFiltration κ; let P := multiWienerMeasure κ
  have hex : ∀ s : Finset κ, ∃ σ : ℕ → MultiWienerSpace κ → WithTop ℝ≥0,
      IsLocalizingSequence ℱ σ P ∧
      ∀ n : ℕ, ∀ k ∈ s, BrownianIntegrable ℱ P
        (fun t ω ↦ if (t : WithTop ℝ≥0) ≤ σ n ω then b k t ω else 0) := by
    intro s; induction s using Finset.induction_on with
    | empty =>
      exact ⟨fun _ _ ↦ ⊤, isLocalizingSequence_const_top ℱ P, fun _ _ hk ↦ absurd hk (by simp)⟩
    | insert j s' _ ih =>
      obtain ⟨σ', hσ'_loc, hσ'_bi⟩ := ih
      obtain ⟨τ, hτ_loc, -, -, hτ_bi⟩ := (hb j).exists_isLocalizingSequence_brownianIntegrable
      refine ⟨min τ σ', hτ_loc.min hσ'_loc, fun n k hk ↦ ?_⟩
      rcases Finset.mem_insert.mp hk with rfl | hks
      · change BrownianIntegrable ℱ P
          (fun t ω ↦ if (t : WithTop ℝ≥0) ≤ (τ n ⊓ σ' n) ω then b k t ω else 0)
        rw [ite_le_inf (b k) (τ n) (σ' n)]; exact (hτ_bi n).ite_le (hσ'_loc.isStoppingTime n)
      · change BrownianIntegrable ℱ P
          (fun t ω ↦ if (t : WithTop ℝ≥0) ≤ (τ n ⊓ σ' n) ω then b k t ω else 0)
        rw [inf_comm, ite_le_inf (b k) (σ' n) (τ n)]
        exact (hσ'_bi n k hks).ite_le (hτ_loc.isStoppingTime n)
  obtain ⟨σ, hσ_loc, hσ_bi⟩ := hex Finset.univ
  exact ⟨σ, hσ_loc, fun n k ↦ hσ_bi n k (Finset.mem_univ k)⟩

private lemma ito_multi_general_of_bdd
    {X : ℝ≥0 → MultiWienerSpace κ → ℝ} {X₀ : MultiWienerSpace κ → ℝ}
    {a : ℝ≥0 → MultiWienerSpace κ → ℝ} {b : κ → ℝ≥0 → MultiWienerSpace κ → ℝ}
    (hX : IsMultiLocalItoProcess X X₀ a b)
    {G : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M) (hG : ContDiff ℝ 2 G)
    (hG'_bdd : ∀ x, |deriv G x| ≤ M) (hG''_bdd : ∀ x, |deriv (deriv G) x| ≤ M) (t : ℝ≥0) :
    (fun ω ↦ G (X t ω)) =ᵐ[multiWienerMeasure κ] fun ω ↦ G (X₀ ω) +
      (∫ s in Ioc 0 t, (deriv G (X s ω) * a s ω +
        (1 / 2 : ℝ) * deriv (deriv G) (X s ω) * ∑ k : κ, (b k s ω) ^ 2) ∂nnvolume) +
      multiWienerLocalItoIntegral (fun k s ω' ↦ deriv G (X s ω') * b k s ω') t ω := by
  classical
  let P := multiWienerMeasure κ; let ℱ := multiWienerFiltration κ
  let hW (k : κ) := isFilteredPreBrownianReal_multiWienerCoord (κ := κ) k
  have hcW (k : κ) : ∀ᵐ ω ∂P, Continuous fun u ↦ multiWienerCoord k u ω :=
    .of_forall (continuous_multiWienerCoord k)
  have hG'_cont : Continuous (deriv G) := hG.continuous_deriv (by norm_num)
  have hG''_cont : Continuous (deriv (deriv G)) := continuous_deriv_deriv_of_contDiff_two hG
  let clamp (n : ℕ) (x : ℝ) : ℝ := max (-(n : ℝ)) (min (n : ℝ) x)
  have hcl_cont (n : ℕ) : Continuous (clamp n) :=
    continuous_const.max (continuous_const.min continuous_id)
  have hcl_abs (n : ℕ) (x : ℝ) : |clamp n x| ≤ (n : ℝ) := by
    dsimp [clamp]; rw [abs_le]; exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hcl_eq (n : ℕ) {x : ℝ} (hx : |x| ≤ (n : ℝ)) : clamp n x = x := by
    rcases abs_le.mp hx with ⟨h1, h2⟩; dsimp [clamp]; rw [min_eq_right h2, max_eq_right h1]
  have hcl_le_abs (n : ℕ) (x : ℝ) : |clamp n x| ≤ |x| := by
    rcases le_total (n : ℝ) |x| with hle | hle
    · exact (hcl_abs n x).trans hle
    · rw [hcl_eq n hle]
  have hcl_lim (x : ℝ) : Tendsto (fun n ↦ clamp n x) atTop (𝓝 x) := by
    obtain ⟨N, hN⟩ := exists_nat_ge |x|
    exact tendsto_const_nhds.congr' ((eventually_ge_atTop N).mono fun n hn ↦
      (hcl_eq n (hN.trans (Nat.cast_le.mpr hn))).symm)
  have hstep_bi : ∀ {Y α : ℝ≥0 → MultiWienerSpace κ → ℝ} {β : κ → ℝ≥0 → MultiWienerSpace κ → ℝ}
      (hYp : IsStronglyPredictable ℱ Y) (hαp : IsStronglyPredictable ℱ α)
      (hαi : ∀ᵐ ω ∂P, ∀ T : ℝ≥0, IntegrableOn (fun s ↦ α s ω) (Ioc 0 T) nnvolume)
      (hβ : ∀ k, BrownianIntegrable ℱ P (β k))
      (_ : Y ≡ᵐ[P] fun s ω ↦ Y 0 ω + (∫ r in Ioc 0 s, α r ω ∂nnvolume) + multiItoIntegral β s ω),
      (fun ω ↦ G (Y t ω) - G (Y 0 ω)) =ᵐ[P] fun ω ↦
        (∫ s in Ioc 0 t, (deriv G (Y s ω) * α s ω +
          (1 / 2 : ℝ) * deriv (deriv G) (Y s ω) * ∑ k : κ, (β k s ω) ^ 2) ∂nnvolume) +
        ∑ k : κ, (hW k).itoIntegral
          (fun s ω' ↦ if s ≤ t then deriv G (Y s ω') * β k s ω' else 0) t ω := by
    intro Y α β hYp hαp hαi hβ hYeq
    choose nm τm cm Cm _ hτm_st hcm_sm hcm_bd hσm_err using
      fun k : κ ↦ (hβ k).exists_seq_simpleHolding_tendsto_eLpNorm
    let σm (k : κ) (m : ℕ) : ℝ≥0 → MultiWienerSpace κ → ℝ :=
      simpleHolding (τm k m) (nm k m) (cm k m)
    have hσm_bi (k : κ) (m : ℕ) : BrownianIntegrable ℱ P (σm k m) :=
      brownianIntegrable_simpleHolding (hcm_sm k m) fun j hj ↦
        (memLp_const (max (Cm k m) 0)).mono ((hcm_sm k m j hj).mono (ℱ.le _)).aestronglyMeasurable
          (.of_forall fun ω ↦ by
            rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_right (Cm k m) 0)]
            exact (hcm_bd k m j hj ω).trans (le_max_left _ _))
    obtain ⟨φ₁, hφ₁, hS_ae⟩ := exists_joint_subseq_tendsto_ae fun k : κ ↦
      tendstoInMeasure_sSup_itoIntegral (hW k) (hcW k) t (hσm_bi k) (hβ k) (hσm_err k t)
    obtain ⟨φ₂, hφ₂, hQ_ae⟩ := exists_joint_subseq_tendsto_ae fun k : κ ↦
      (tendstoInMeasure_sq_integral t (hσm_bi k) (hβ k) (hσm_err k t)).comp hφ₁.tendsto_atTop
    let ψ : ℕ → ℕ := φ₁ ∘ φ₂; have hψ : StrictMono ψ := hφ₁.comp hφ₂
    let ξn (n : ℕ) (ω : MultiWienerSpace κ) : ℝ := clamp n (Y 0 ω)
    let an (n : ℕ) (s : ℝ≥0) (ω : MultiWienerSpace κ) : ℝ := clamp n (α s ω)
    let σn (n : ℕ) (k : κ) : ℝ≥0 → MultiWienerSpace κ → ℝ := σm k (ψ n)
    let Yn (n : ℕ) (s : ℝ≥0) (ω : MultiWienerSpace κ) : ℝ :=
      ξn n ω + (∫ r in Ioc 0 s, an n r ω ∂nnvolume) +
        ∑ k : κ, simpleGains (τm k (ψ n)) (nm k (ψ n)) (cm k (ψ n)) (multiWienerCoord k) s ω
    let τR (n R : ℕ) : MultiWienerSpace κ → WithTop ℝ≥0 :=
      fun ω ↦ Function.hittingAfter (fun s ↦ |Yn n s ω|) (Ici (R : ℝ)) 0
    have han_pred (n : ℕ) : IsStronglyPredictable ℱ (an n) :=
      (hcl_cont n).comp_stronglyMeasurable hαp
    have han_int (n : ℕ) (ω : MultiWienerSpace κ) (T : ℝ≥0) :
        IntegrableOn (fun r ↦ an n r ω) (Ioc 0 T) nnvolume := by
      have : IsFiniteMeasure (nnvolume.restrict (Ioc 0 T)) :=
        ⟨by rw [Measure.restrict_apply_univ, nnvolume_Ioc]; exact ENNReal.coe_lt_top⟩
      exact (integrable_const (n : ℝ)).mono'
        ((((han_pred n).mono ℱ.predictable_le_prod).measurable.comp
          (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
        (.of_forall fun r ↦ by rw [Real.norm_eq_abs]; exact hcl_abs n _)
    have hSG_cont (n : ℕ) (k : κ) (ω : MultiWienerSpace κ) :
        Continuous (fun s ↦
          simpleGains (τm k (ψ n)) (nm k (ψ n)) (cm k (ψ n)) (multiWienerCoord k) s ω) := by
      simp only [simpleGains_def]
      exact continuous_finsetSum (Finset.range (nm k (ψ n))) fun _ _ ↦
        continuous_const.mul
          (((continuous_multiWienerCoord k ω).comp (continuous_const.min continuous_id)).sub
            ((continuous_multiWienerCoord k ω).comp (continuous_const.min continuous_id)))
    have hYn_cont (n : ℕ) (ω : MultiWienerSpace κ) : Continuous (fun s ↦ Yn n s ω) :=
      (continuous_const.add (continuous_integral_Ioc_of_forall_integrable (han_int n ω))).add
        (continuous_finsetSum Finset.univ fun k _ ↦ hSG_cont n k ω)
    have hYn_pred (n : ℕ) : IsStronglyPredictable ℱ (Yn n) := by
      have h1 : IsStronglyPredictable ℱ (fun _ ω ↦ ξn n ω) :=
        ((locallyBrownianIntegrable_const_iff (P := P)).mpr
          ((hcl_cont n).comp_stronglyMeasurable (hYp.stronglyAdapted 0))).isStronglyPredictable
      have hsum : IsStronglyPredictable ℱ (fun s ω ↦ ∑ k : κ,
          simpleGains (τm k (ψ n)) (nm k (ψ n)) (cm k (ψ n)) (multiWienerCoord k) s ω) := by
        change StronglyMeasurable[ℱ.predictable] _
        rw [show Function.uncurry (fun s ω ↦ ∑ k : κ,
            simpleGains (τm k (ψ n)) (nm k (ψ n)) (cm k (ψ n)) (multiWienerCoord k) s ω) =
            ∑ k : κ, Function.uncurry
              (simpleGains (τm k (ψ n)) (nm k (ψ n)) (cm k (ψ n)) (multiWienerCoord k)) by
          ext ⟨s, ω⟩; simp]
        exact Finset.stronglyMeasurable_sum Finset.univ fun k _ ↦
          (stronglyAdapted_simpleGains (hτm_st k (ψ n)).monotoneOn (hcm_sm k (ψ n))
            (adapted_multiWienerCoord k).stronglyAdapted).isStronglyPredictable_of_continuous
            (hSG_cont n k)
      exact (h1.add (isStronglyPredictable_integral_Ioc (han_pred n))).add hsum
    have hsg_indist (n : ℕ) (k : κ) :
        (hW k).itoIntegral (σn n k) ≡ᵐ[P]
          simpleGains (τm k (ψ n)) (nm k (ψ n)) (cm k (ψ n)) (multiWienerCoord k) :=
      (hW k).itoIntegral_simpleHolding_indist (hcW k) (hτm_st k (ψ n)).monotoneOn
        (hcm_sm k (ψ n)) fun j hj ↦
          MemLp.of_bound ((hcm_sm k (ψ n) j hj).mono (ℱ.le _)).aestronglyMeasurable (Cm k (ψ n))
            (.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hcm_bd k (ψ n) j hj ω)
    have hYnR_bdd (n R : ℕ) : IsBoundedMultiItoProcess (stoppedProcess (Yn n) (τR n R)) (ξn n)
        (fun s ω ↦ if (s : WithTop ℝ≥0) ≤ τR n R ω then an n s ω else 0)
        (fun k s ω ↦ if (s : WithTop ℝ≥0) ≤ τR n R ω then σn n k s ω else 0) := by
      have habs_cont (ω : MultiWienerSpace κ) : Continuous (fun s ↦ |Yn n s ω|) :=
        continuous_abs.comp (hYn_cont n ω)
      have hτR_st : IsStoppingTime ℱ (τR n R) :=
        Adapted.isStoppingTime_hittingAfter_of_isClosed
          (fun s ↦ (continuous_abs.comp_stronglyMeasurable
            ((hYn_pred n).stronglyAdapted s)).measurable) habs_cont isClosed_Ici 0
      let Ctot : ℝ := ∑ k : κ, max (0 : ℝ) (Cm k (ψ n))
      have hσn_bdd (k : κ) (s : ℝ≥0) (ω : MultiWienerSpace κ) : |σn n k s ω| ≤ Ctot := by
        have hk : |σn n k s ω| ≤ max (0 : ℝ) (Cm k (ψ n)) := by
          by_cases hex : ∃ j < nm k (ψ n), s ∈ Ioc (τm k (ψ n) j) (τm k (ψ n) (j + 1))
          · obtain ⟨j, hj, hmem⟩ := hex; dsimp only [σn, σm]
            rw [simpleHolding_of_mem_Ioc (hτm_st k (ψ n)).monotoneOn hj hmem]
            exact (hcm_bd k (ψ n) j hj ω).trans (le_max_right _ _)
          · push Not at hex
            have h0 : σn n k s ω = 0 := by
              dsimp only [σn, σm]; rw [simpleHolding_def]
              exact Finset.sum_eq_zero fun j hj ↦
                indicator_of_notMem (hex j (Finset.mem_range.mp hj)) _
            rw [h0, abs_zero]; exact le_max_left (0 : ℝ) _
        exact hk.trans (Finset.single_le_sum (f := fun j : κ ↦ max (0 : ℝ) (Cm j (ψ n)))
          (fun _ _ ↦ le_max_left (0 : ℝ) _) (Finset.mem_univ k))
      have hstop_bdd (s : ℝ≥0) (ω : MultiWienerSpace κ) :
          |stoppedProcess (Yn n) (τR n R) s ω| ≤ max (R : ℝ) (n : ℝ) := by
        have h0 : |Yn n 0 ω| ≤ (n : ℝ) := by
          have hsg0 (k : κ) :
              simpleGains (τm k (ψ n)) (nm k (ψ n)) (cm k (ψ n)) (multiWienerCoord k) 0 ω = 0 :=
            simpleGains_of_le (hτm_st k (ψ n)).monotoneOn zero_le _ ω
          simp only [Yn, Ioc_self, Measure.restrict_empty, integral_zero_measure, add_zero, hsg0,
            Finset.sum_const_zero]
          exact hcl_abs n _
        by_cases hle : (s : WithTop ℝ≥0) ≤ τR n R ω
        · rw [stoppedProcess_eq_of_le hle]; exact abs_le_of_le_hittingAfter (habs_cont ω) h0 hle
        · have hlt := lt_of_not_ge hle
          obtain ⟨u, hu_eq, _, _⟩ := isClosed_Ici.exists_hittingAfter_eq_of_isRightContinuous
            (X := fun s ω ↦ |Yn n s ω|) (habs_cont ω).isRightContinuous hlt.ne_top
          have hu_eq' : τR n R ω = u := hu_eq
          rw [stoppedProcess_eq_of_ge hlt.le, show (τR n R ω).untopA = u by rw [hu_eq']; rfl]
          exact abs_le_of_le_hittingAfter (habs_cont ω) h0 hu_eq'.symm.le
      refine ⟨isStronglyPredictable_stoppedProcess (hYn_pred n) hτR_st,
        .of_forall fun ω ↦ continuous_stoppedProcess (hYn_cont n ω) (τR n R),
        fun _ ↦ ⟨max (R : ℝ) (n : ℝ), fun s _ ω ↦ hstop_bdd s ω⟩,
        (han_pred n).ite_le hτR_st,
        fun _ ↦ ⟨(n : ℝ), fun s _ ω ↦ by
          by_cases hle : (s : WithTop ℝ≥0) ≤ τR n R ω
          · rw [ite_eq_left hle]; exact hcl_abs n _
          · rw [ite_eq_right hle, abs_zero]; exact Nat.cast_nonneg n⟩,
        fun k ↦ (isStronglyPredictable_simpleHolding (hcm_sm k (ψ n))).ite_le hτR_st,
        fun _ ↦ ⟨Ctot, fun k s _ ω ↦ by
          by_cases hle : (s : WithTop ℝ≥0) ≤ τR n R ω
          · rw [ite_eq_left hle]; exact hσn_bdd k s ω
          · rw [ite_eq_right hle, abs_zero]; exact Finset.sum_nonneg fun _ _ ↦ le_max_left 0 _⟩,
        fun s ↦ ?_⟩
      filter_upwards [ae_all_iff.mpr (hsg_indist n), ae_all_iff.mpr fun k ↦
        (hW k).stoppedProcess_itoIntegral_indist (hcW k) (hσm_bi k (ψ n)) hτR_st] with ω hsgω hitoω
      have hYω (r : ℝ≥0) : Yn n r ω =
          ξn n ω + (∫ u in Ioc 0 r, an n u ω ∂nnvolume) + multiItoIntegral (σn n) r ω := by
        dsimp only [Yn, multiItoIntegral_apply]
        rw [show (∑ k : κ, (hW k).itoIntegral (σn n k) r ω) = _ from
          Finset.sum_congr rfl fun k _ ↦ hsgω k r]
      rw [integral_Ioc_ite_le_eq_stoppedProcess, show multiItoIntegral
          (fun k r ω' ↦ if (r : WithTop ℝ≥0) ≤ τR n R ω' then σn n k r ω' else 0) s ω =
          stoppedProcess (multiItoIntegral (σn n)) (τR n R) s ω from
        Finset.sum_congr rfl fun k _ ↦ (hitoω k s).symm]
      by_cases hle : (s : WithTop ℝ≥0) ≤ τR n R ω
      · simp only [stoppedProcess_eq_of_le hle]; exact hYω s
      · simp only [stoppedProcess_eq_of_ge (lt_of_not_ge hle).le]; exact hYω (τR n R ω).untopA
    let H_lim (k : κ) : ℝ≥0 → MultiWienerSpace κ → ℝ :=
      fun s ω ↦ if s ≤ t then deriv G (Y s ω) * β k s ω else 0
    let H_n (n : ℕ) (k : κ) : ℝ≥0 → MultiWienerSpace κ → ℝ :=
      fun s ω ↦ if s ≤ t then deriv G (Yn n s ω) * σn n k s ω else 0
    have hH_bi (k : κ) : BrownianIntegrable ℱ P (H_lim k) :=
      brownianIntegrable_ite_le_mul hM hG'_cont hG'_bdd hYp (hβ k) t
    have hHn_bi (n : ℕ) (k : κ) : BrownianIntegrable ℱ P (H_n n k) :=
      brownianIntegrable_ite_le_mul hM hG'_cont hG'_bdd (hYn_pred n) (hσm_bi k (ψ n)) t
    have hito_n (n : ℕ) : (fun ω ↦ G (Yn n t ω) - G (ξn n ω)) =ᵐ[P] fun ω ↦
        (∫ s in Ioc 0 t, (deriv G (Yn n s ω) * an n s ω +
          (1 / 2 : ℝ) * deriv (deriv G) (Yn n s ω) * ∑ k : κ, (σn n k s ω) ^ 2) ∂nnvolume) +
        ∑ k : κ, (hW k).itoIntegral (H_n n k) t ω := by
      have hbi_R (R : ℕ) (k : κ) := ((hYnR_bdd n R).comp_contDiff hG).brownianIntegrable_diff k
      filter_upwards [ae_all_iff.mpr fun R ↦ ((hYnR_bdd n R).comp_contDiff hG).ae_eq t,
        ae_all_iff.mpr fun R ↦ ae_all_iff.mpr fun k ↦
          (hW k).itoIntegral_eq_zero_on_event_ae (hcW k) ((hbi_R R k).sub (hHn_bi n k)) t,
        ae_all_iff.mpr fun R ↦ ae_all_iff.mpr fun k ↦
          ((hW k).itoIntegral_sub_indist (hcW k) (hbi_R R k) (hHn_bi n k)).ae_eq_eval t]
        with ω hcomp hz hsub
      have habs_cont : Continuous (fun s ↦ |Yn n s ω|) := continuous_abs.comp (hYn_cont n ω)
      obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := t)).exists_bound_of_continuousOn
        habs_cont.continuousOn
      obtain ⟨R, hR_gt⟩ := exists_nat_gt B
      have hR : (t : WithTop ℝ≥0) < τR n R ω := by
        by_contra hle
        obtain ⟨u, hu_mem, hu_hit⟩ :=
          (isClosed_Ici.hittingAfter_le_iff_of_isRightContinuous (X := fun s ω ↦ |Yn n s ω|)
            habs_cont.isRightContinuous).mp (le_of_not_gt hle)
        have hu_le : |Yn n u ω| ≤ B := by
          simpa [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)] using hB u hu_mem
        change (R : ℝ) ≤ |Yn n u ω| at hu_hit; linarith
      have h1 := hcomp R
      have hInt : ∫ s in Ioc 0 t,
            (deriv G (stoppedProcess (Yn n) (τR n R) s ω) *
              (if (s : WithTop ℝ≥0) ≤ τR n R ω then an n s ω else 0) +
            (1 / 2 : ℝ) * deriv (deriv G) (stoppedProcess (Yn n) (τR n R) s ω) *
              ∑ k : κ, (if (s : WithTop ℝ≥0) ≤ τR n R ω then σn n k s ω else 0) ^ 2) ∂nnvolume =
          ∫ s in Ioc 0 t, (deriv G (Yn n s ω) * an n s ω +
            (1 / 2 : ℝ) * deriv (deriv G) (Yn n s ω) * ∑ k : κ, (σn n k s ω) ^ 2) ∂nnvolume :=
        setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
          have hsle : (s : WithTop ℝ≥0) ≤ τR n R ω := (WithTop.coe_le_coe.mpr hs.2).trans hR.le
          simp only [stoppedProcess_eq_of_le hsle, ite_eq_left hsle]
      have hI : multiItoIntegral (fun k s ω' ↦ deriv G (stoppedProcess (Yn n) (τR n R) s ω') *
            (if (s : WithTop ℝ≥0) ≤ τR n R ω' then σn n k s ω' else 0)) t ω =
          ∑ k : κ, (hW k).itoIntegral (H_n n k) t ω := by
        simp only [multiItoIntegral_apply]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have h0 := hz R k fun s hs ↦ by
          have hsle : (s : WithTop ℝ≥0) ≤ τR n R ω := (WithTop.coe_le_coe.mpr hs.2).trans hR.le
          dsimp only [Pi.sub_apply, H_n]
          rw [stoppedProcess_eq_of_le hsle, ite_eq_left hsle, ite_eq_left hs.2, sub_self]
        have hs := hsub R k; simp only [Pi.sub_apply] at hs; linarith
      rw [stoppedProcess_eq_of_le hR.le, hInt, hI] at h1; linarith
    have hYn_unif : ∀ᵐ ω ∂P, ∀ s ∈ Icc 0 t, Tendsto (fun n ↦ Yn n s ω) atTop (𝓝 (Y s ω)) := by
      filter_upwards [hYeq, hαi, ae_all_iff.mpr hS_ae,
        ae_all_iff.mpr fun k ↦ (hW k).ae_continuous_itoIntegral (hcW k) (hβ k),
        ae_all_iff.mpr fun k ↦ ae_all_iff.mpr fun n ↦
          (hW k).ae_continuous_itoIntegral (hcW k) (hσm_bi k (ψ n)),
        ae_all_iff.mpr fun n ↦ ae_all_iff.mpr (hsg_indist n)] with ω hYω hαω hS cb cσm hsg s hs
      have hint_lim : Tendsto (fun n : ℕ ↦ ∫ r in Ioc 0 t, |an n r ω - α r ω| ∂nnvolume)
          atTop (𝓝 0) := by
        rw [← integral_zero ℝ≥0 ℝ]
        refine tendsto_integral_of_dominated_convergence (fun r ↦ 2 * |α r ω|)
          (fun n ↦ continuous_abs.comp_aestronglyMeasurable
            (((han_int n ω t).aestronglyMeasurable).sub (hαω t).aestronglyMeasurable))
          (((hαω t).norm.congr (.of_forall fun _ ↦ Real.norm_eq_abs _)).const_mul 2)
          (fun n ↦ .of_forall fun r ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)]
            exact (abs_sub _ _).trans (by linarith [hcl_le_abs n (α r ω)]))
          (.of_forall fun r ↦ by simpa using ((hcl_lim (α r ω)).sub_const (α r ω)).abs)
      have hs_int : Tendsto (fun n : ℕ ↦ ∫ r in Ioc 0 s, an n r ω ∂nnvolume)
          atTop (𝓝 (∫ r in Ioc 0 s, α r ω ∂nnvolume)) := by
        refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
          (fun n ↦ ?_) hint_lim)
        rw [← integral_sub (han_int n ω s) (hαω s), Real.norm_eq_abs]
        have hn_le : |∫ r in Ioc 0 s, (an n r ω - α r ω) ∂nnvolume| ≤
            ∫ r in Ioc 0 s, |an n r ω - α r ω| ∂nnvolume := by
          simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (fun r ↦ an n r ω - α r ω)
        exact hn_le.trans
          (setIntegral_mono_set
            ((((hαω t).norm.congr (.of_forall fun _ ↦ Real.norm_eq_abs _)).const_mul 2).mono'
              (continuous_abs.comp_aestronglyMeasurable
                (((han_int n ω t).aestronglyMeasurable).sub (hαω t).aestronglyMeasurable))
              (.of_forall fun r ↦ by
                rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)]
                exact (abs_sub _ _).trans (by linarith [hcl_le_abs n (α r ω)])))
            (.of_forall fun _ ↦ abs_nonneg _) (Eventually.of_forall (Ioc_subset_Ioc_right hs.2)))
      have hcoord (k : κ) : Tendsto (fun n ↦
          simpleGains (τm k (ψ n)) (nm k (ψ n)) (cm k (ψ n)) (multiWienerCoord k) s ω) atTop
          (𝓝 ((hW k).itoIntegral (β k) s ω)) := by
        refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
          (fun n ↦ ?_) (by simpa using (hS k).comp hφ₂.tendsto_atTop))
        rw [Real.norm_eq_abs, ← hsg n k s]
        exact le_csSup ((isCompact_Icc.image ((cσm k n).sub (cb k)).abs).bddAbove) ⟨s, hs, rfl⟩
      rw [hYω s]; simpa only [Yn, multiItoIntegral_apply] using
        ((hcl_lim (Y 0 ω)).add hs_int).add (tendsto_finsetSum Finset.univ fun k _ ↦ hcoord k)
    have hI_inm (k : κ) : TendstoInMeasure P
        (fun n ω ↦ (hW k).itoIntegral (H_n n k) t ω) atTop ((hW k).itoIntegral (H_lim k) t) := by
      have haes2 (n : ℕ) : AEStronglyMeasurable (fun p : ℝ≥0 × MultiWienerSpace κ ↦
          2 * (deriv G (Yn n p.1 p.2) - deriv G (Y p.1 p.2)) ^ 2 * (β k p.1 p.2) ^ 2)
          ((timeMeasure t).prod P) :=
        ((((((hG'_cont.comp_stronglyMeasurable (hYn_pred n)).sub
          (hG'_cont.comp_stronglyMeasurable hYp)).mono
            ℱ.predictable_le_prod).aestronglyMeasurable.pow 2).const_mul 2).mul
          (((hβ k).isStronglyPredictable.mono ℱ.predictable_le_prod).aestronglyMeasurable.pow 2))
      have hdom2 (n : ℕ) (p : ℝ≥0 × MultiWienerSpace κ) :
          ‖2 * (deriv G (Yn n p.1 p.2) - deriv G (Y p.1 p.2)) ^ 2 * (β k p.1 p.2) ^ 2‖ ≤
            8 * M ^ 2 * (β k p.1 p.2) ^ 2 := by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        have hd : |deriv G (Yn n p.1 p.2) - deriv G (Y p.1 p.2)| ≤ 2 * M :=
          (abs_sub _ _).trans (by linarith [hG'_bdd (Yn n p.1 p.2), hG'_bdd (Y p.1 p.2)])
        have hsq : (deriv G (Yn n p.1 p.2) - deriv G (Y p.1 p.2)) ^ 2 ≤ 4 * M ^ 2 := by
          nlinarith [sq_abs (deriv G (Yn n p.1 p.2) - deriv G (Y p.1 p.2)),
            abs_nonneg (deriv G (Yn n p.1 p.2) - deriv G (Y p.1 p.2))]
        nlinarith [sq_nonneg (β k p.1 p.2)]
      have hprod : Tendsto (fun n ↦ ∫ p, (H_n n k p.1 p.2 - H_lim k p.1 p.2) ^ 2
          ∂((timeMeasure t).prod P)) atTop (𝓝 0) := by
        have hσn_prod : Tendsto (fun n ↦ ∫ p, (σn n k p.1 p.2 - β k p.1 p.2) ^ 2
            ∂((timeMeasure t).prod P)) atTop (𝓝 0) := by
          have herr_sub : Tendsto (fun n ↦ eLpNorm
              (Function.uncurry (σn n k) - Function.uncurry (β k)) 2 ((timeMeasure t).prod P))
              atTop (𝓝 0) := (hσm_err k t).comp hψ.tendsto_atTop
          have h0 : Tendsto (fun n ↦ (eLpNorm (Function.uncurry (σn n k) - Function.uncurry (β k))
              2 ((timeMeasure t).prod P)).toReal ^ 2) atTop (𝓝 0) := by
            simpa using ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp herr_sub).pow 2
          exact h0.congr fun n ↦ (integral_sq_eq_eLpNorm_toReal_sq
            (((hσm_bi k (ψ n)).memLp_timeMeasure t).sub ((hβ k).memLp_timeMeasure t))).symm
        have ht1 : Tendsto (fun n ↦ ∫ p, 2 * M ^ 2 * (σn n k p.1 p.2 - β k p.1 p.2) ^ 2
            ∂((timeMeasure t).prod P)) atTop (𝓝 0) := by
          simpa only [mul_zero, integral_const_mul] using hσn_prod.const_mul (2 * M ^ 2)
        have ht2 : Tendsto (fun n ↦ ∫ p, 2 * (deriv G (Yn n p.1 p.2) - deriv G (Y p.1 p.2)) ^ 2 *
            (β k p.1 p.2) ^ 2 ∂((timeMeasure t).prod P)) atTop (𝓝 0) := by
          rw [← integral_zero (ℝ≥0 × MultiWienerSpace κ) ℝ]
          refine tendsto_integral_of_dominated_convergence
            (fun p ↦ 8 * M ^ 2 * (β k p.1 p.2) ^ 2) haes2
            (((hβ k).memLp_timeMeasure t).integrable_sq.const_mul (8 * M ^ 2))
            (fun n ↦ .of_forall (hdom2 n)) ?_
          filter_upwards [Measure.quasiMeasurePreserving_snd.ae hYn_unif,
            ae_fst_mem_Ioc_timeMeasure_prod (P := P) t] with ⟨s, ω⟩ hYω hs
          dsimp only at hYω hs
          simpa using (((((hG'_cont.tendsto (Y s ω)).comp (hYω s ⟨zero_le, hs.2⟩)).sub_const
            (deriv G (Y s ω))).pow 2).const_mul 2).mul_const ((β k s ω) ^ 2)
        refine squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (fun n ↦ ?_)
          (by simpa using ht1.add ht2)
        have hi1 : Integrable (fun p : ℝ≥0 × MultiWienerSpace κ ↦
            2 * M ^ 2 * (σn n k p.1 p.2 - β k p.1 p.2) ^ 2) ((timeMeasure t).prod P) :=
          (((hσm_bi k (ψ n)).memLp_timeMeasure t).sub
            ((hβ k).memLp_timeMeasure t)).integrable_sq.const_mul _
        have hi2 : Integrable (fun p : ℝ≥0 × MultiWienerSpace κ ↦
            2 * (deriv G (Yn n p.1 p.2) - deriv G (Y p.1 p.2)) ^ 2 * (β k p.1 p.2) ^ 2)
            ((timeMeasure t).prod P) :=
          (((hβ k).memLp_timeMeasure t).integrable_sq.const_mul (8 * M ^ 2)).mono' (haes2 n)
            (.of_forall (hdom2 n))
        rw [← integral_add hi1 hi2]
        refine integral_mono (((hHn_bi n k).memLp_timeMeasure t).sub
          ((hH_bi k).memLp_timeMeasure t)).integrable_sq (hi1.add hi2) fun ⟨s, ω⟩ ↦ ?_
        dsimp only [H_n, H_lim]; split_ifs
        · have hsq_g : deriv G (Yn n s ω) ^ 2 ≤ M ^ 2 := by
            nlinarith [sq_abs (deriv G (Yn n s ω)), abs_nonneg (deriv G (Yn n s ω)),
              hG'_bdd (Yn n s ω)]
          rw [show deriv G (Yn n s ω) * σn n k s ω - deriv G (Y s ω) * β k s ω =
            deriv G (Yn n s ω) * (σn n k s ω - β k s ω) +
              (deriv G (Yn n s ω) - deriv G (Y s ω)) * β k s ω by ring]
          nlinarith [sq_nonneg (deriv G (Yn n s ω) * (σn n k s ω - β k s ω) -
            (deriv G (Yn n s ω) - deriv G (Y s ω)) * β k s ω), sq_nonneg (σn n k s ω - β k s ω)]
        · rw [sub_self, zero_pow two_ne_zero]; positivity
      exact tendstoInMeasure_of_tendsto_eLpNorm (OfNat.ofNat_ne_zero 2)
        (MeasureTheory.tendsto_eLpNorm_two_zero_of_tendsto_integral_sq
          (fun n ↦ ((hW k).memLp_itoIntegral (hcW k) (hHn_bi n k) t).sub
            ((hW k).memLp_itoIntegral (hcW k) (hH_bi k) t)) (hprod.congr fun n ↦ by
              change ∫ p, ((H_n n k - H_lim k) p.1 p.2) ^ 2 ∂((timeMeasure t).prod P) = _
              rw [← (hW k).integral_sq_itoIntegral (hcW k) ((hHn_bi n k).sub (hH_bi k)) t]
              exact integral_congr_ae <|
                ((hW k).itoIntegral_sub_indist (hcW k) (hHn_bi n k) (hH_bi k)).mono fun ω h ↦ by
                  dsimp only [Pi.sub_apply]; rw [h t]; rfl))
    obtain ⟨χ, hχ, hI_ae⟩ := exists_joint_subseq_tendsto_ae hI_inm
    have hβ_sq (k : κ) : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ (β k s ω) ^ 2) (Ioc 0 t) nnvolume :=
      ((hβ k).memLp_timeMeasure t).integrable_sq.prod_left_ae.mono fun ω hω ↦ by
        rw [IntegrableOn]; simpa only [timeMeasure_def, ← nnvolume_def, Function.uncurry] using hω
    have hσn_sq (n : ℕ) (k : κ) :
        ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ (σn n k s ω) ^ 2) (Ioc 0 t) nnvolume :=
      ((hσm_bi k (ψ n)).memLp_timeMeasure t).integrable_sq.prod_left_ae.mono fun ω hω ↦ by
        rw [IntegrableOn]; simpa only [timeMeasure_def, ← nnvolume_def, Function.uncurry] using hω
    filter_upwards [hYn_unif, hαi, ae_all_iff.mpr hQ_ae, ae_all_iff.mpr hI_ae,
      ae_all_iff.mpr hβ_sq, ae_all_iff.mpr fun n ↦ ae_all_iff.mpr (hσn_sq n),
      ae_all_iff.mpr hito_n] with ω hYω hαω hQω hIω hβsqω hσnsqω hitoω
    have hLHS : Tendsto (fun m ↦ G (Yn (χ m) t ω) - G (ξn (χ m) ω)) atTop
        (𝓝 (G (Y t ω) - G (Y 0 ω))) :=
      ((hG.continuous.tendsto _).comp ((hYω t ⟨zero_le, le_rfl⟩).comp hχ.tendsto_atTop)).sub
        ((hG.continuous.tendsto _).comp ((hcl_lim (Y 0 ω)).comp hχ.tendsto_atTop))
    have haes_g' (m : ℕ) : AEStronglyMeasurable (fun s ↦ deriv G (Yn (χ m) s ω))
        (nnvolume.restrict (Ioc 0 t)) :=
      (((hG'_cont.comp_stronglyMeasurable (hYn_pred (χ m))).mono
        ℱ.predictable_le_prod).measurable.comp
        (measurable_id.prodMk measurable_const)).aestronglyMeasurable
    have haes_g'' (m : ℕ) : AEStronglyMeasurable
        (fun s ↦ (1 / 2 : ℝ) * deriv (deriv G) (Yn (χ m) s ω)) (nnvolume.restrict (Ioc 0 t)) :=
      ((((hG''_cont.comp_stronglyMeasurable (hYn_pred (χ m))).mono
        ℱ.predictable_le_prod).measurable.comp
        (measurable_id.prodMk measurable_const)).aestronglyMeasurable).const_mul (1 / 2)
    have haes_an (m : ℕ) : AEStronglyMeasurable (fun s ↦ an (χ m) s ω)
        (nnvolume.restrict (Ioc 0 t)) := (han_int (χ m) ω t).aestronglyMeasurable
    have hsum_βsq : IntegrableOn (fun s ↦ ∑ k : κ, (β k s ω) ^ 2) (Ioc 0 t) nnvolume :=
      integrable_finsetSum Finset.univ fun k _ ↦ hβsqω k
    have hIntA : Tendsto (fun m ↦ ∫ s in Ioc 0 t, (deriv G (Yn (χ m) s ω) * an (χ m) s ω +
          (1 / 2 : ℝ) * deriv (deriv G) (Yn (χ m) s ω) * ∑ k : κ, (β k s ω) ^ 2) ∂nnvolume) atTop
        (𝓝 (∫ s in Ioc 0 t, (deriv G (Y s ω) * α s ω +
          (1 / 2 : ℝ) * deriv (deriv G) (Y s ω) * ∑ k : κ, (β k s ω) ^ 2) ∂nnvolume)) :=
      tendsto_integral_of_dominated_convergence
        (fun s ↦ M * |α s ω| + (1 / 2 : ℝ) * M * ∑ k : κ, (β k s ω) ^ 2)
        (fun m ↦ ((haes_g' m).mul (haes_an m)).add ((haes_g'' m).mul hsum_βsq.aestronglyMeasurable))
        ((((hαω t).norm.congr (.of_forall fun _ ↦ Real.norm_eq_abs _)).const_mul M).add
          (hsum_βsq.const_mul ((1 / 2 : ℝ) * M)))
        (fun m ↦ .of_forall fun s ↦ by
          rw [Real.norm_eq_abs]; refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [abs_mul]; exact mul_le_mul (hG'_bdd _) (hcl_le_abs (χ m) _) (abs_nonneg _) hM
          · rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
              abs_of_nonneg (show 0 ≤ ∑ k : κ, (β k s ω) ^ 2 from
                Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hG''_bdd _) (by norm_num))
              (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
        ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦
          (((hG'_cont.tendsto _).comp ((hYω s ⟨zero_le, hs.2⟩).comp hχ.tendsto_atTop)).mul
            ((hcl_lim (α s ω)).comp hχ.tendsto_atTop)).add
            ((((hG''_cont.tendsto _).comp ((hYω s ⟨zero_le, hs.2⟩).comp
              hχ.tendsto_atTop)).const_mul (1 / 2)).mul_const _))
    have hIntDiff_k (k : κ) : Tendsto (fun m ↦ ∫ s in Ioc 0 t,
        ((1 / 2 : ℝ) * deriv (deriv G) (Yn (χ m) s ω)) *
          ((σn (χ m) k s ω) ^ 2 - (β k s ω) ^ 2) ∂nnvolume) atTop (𝓝 0) :=
      tendsto_integral_mul_sq_sub_sq (M := (1 / 2 : ℝ) * M) (by positivity)
        (fun m s ↦ by
          rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
          exact mul_le_mul_of_nonneg_left (hG''_bdd _) (by norm_num))
        haes_g'' (hβsqω k) (fun m ↦ hσnsqω (χ m) k)
        (fun m ↦ (((hσnsqω (χ m) k).add (hβsqω k)).const_mul 2).mono'
          (((((hσm_bi k (ψ (χ m))).isStronglyPredictable.sub
            (hβ k).isStronglyPredictable).mono ℱ.predictable_le_prod).measurable.comp
            (measurable_id.prodMk measurable_const)).aestronglyMeasurable.pow 2)
          (.of_forall fun s ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
            dsimp only [Pi.add_apply]; nlinarith [sq_nonneg (σn (χ m) k s ω + β k s ω)]))
        (by simpa only [Function.comp_def, σn, ψ, Pi.zero_apply] using
          (hQω k).comp hχ.tendsto_atTop)
    have hInt_lim : Tendsto (fun m ↦ ∫ s in Ioc 0 t, (deriv G (Yn (χ m) s ω) * an (χ m) s ω +
          (1 / 2 : ℝ) * deriv (deriv G) (Yn (χ m) s ω) * ∑ k : κ, (σn (χ m) k s ω) ^ 2) ∂nnvolume)
        atTop (𝓝 (∫ s in Ioc 0 t, (deriv G (Y s ω) * α s ω +
          (1 / 2 : ℝ) * deriv (deriv G) (Y s ω) * ∑ k : κ, (β k s ω) ^ 2) ∂nnvolume)) := by
      have hsum_diff := tendsto_finsetSum Finset.univ fun k _ ↦ hIntDiff_k k
      simp only [Finset.sum_const_zero] at hsum_diff
      have hsum_lim := hIntA.add hsum_diff; rw [add_zero] at hsum_lim
      refine hsum_lim.congr fun m ↦ ?_
      have hi1 : IntegrableOn (fun s ↦ deriv G (Yn (χ m) s ω) * an (χ m) s ω +
          (1 / 2 : ℝ) * deriv (deriv G) (Yn (χ m) s ω) * ∑ k : κ, (β k s ω) ^ 2)
          (Ioc 0 t) nnvolume :=
        ((((hαω t).norm.congr (.of_forall fun _ ↦ Real.norm_eq_abs _)).const_mul M).mono'
          ((haes_g' m).mul (haes_an m)) (.of_forall fun s ↦ by
            dsimp only [Pi.mul_apply]; rw [Real.norm_eq_abs, abs_mul]
            exact mul_le_mul (hG'_bdd _) (hcl_le_abs (χ m) _) (abs_nonneg _) hM)).add
          ((hsum_βsq.const_mul ((1 / 2 : ℝ) * M)).mono'
            ((haes_g'' m).mul hsum_βsq.aestronglyMeasurable) (.of_forall fun s ↦ by
              rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
                abs_of_nonneg (show 0 ≤ ∑ k : κ, (β k s ω) ^ 2 from
                  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (hG''_bdd _) (by norm_num))
                (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)))
      have hi2_k (k : κ) : IntegrableOn (fun s ↦ ((1 / 2 : ℝ) * deriv (deriv G) (Yn (χ m) s ω)) *
          ((σn (χ m) k s ω) ^ 2 - (β k s ω) ^ 2)) (Ioc 0 t) nnvolume :=
        ((((hσnsqω (χ m) k).sub (hβsqω k)).norm.const_mul ((1 / 2 : ℝ) * M)).mono'
          ((haes_g'' m).mul ((hσnsqω (χ m) k).sub (hβsqω k)).aestronglyMeasurable)
          (.of_forall fun s ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
              Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hG''_bdd _) (by norm_num))
              (abs_nonneg _)))
      have hi2 : IntegrableOn (fun s ↦ ∑ k : κ, ((1 / 2 : ℝ) * deriv (deriv G) (Yn (χ m) s ω)) *
          ((σn (χ m) k s ω) ^ 2 - (β k s ω) ^ 2)) (Ioc 0 t) nnvolume :=
        integrable_finsetSum Finset.univ fun k _ ↦ hi2_k k
      rw [← integral_finsetSum Finset.univ fun k _ ↦ hi2_k k, ← integral_add hi1 hi2]
      refine setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ ?_
      rw [← Finset.mul_sum, Finset.sum_sub_distrib]; ring
    exact tendsto_nhds_unique hLHS
      ((hInt_lim.add (tendsto_finsetSum Finset.univ fun k _ ↦ hIω k)).congr fun m ↦
        (hitoω (χ m)).symm)
  have hG'b_loc (k : κ) : LocallyBrownianIntegrable ℱ P (fun s ω ↦ deriv G (X s ω) * b k s ω) :=
    locallyBrownianIntegrable_mul_of_ae_bdd
      (hG'_cont.comp_stronglyMeasurable hX.isStronglyPredictable_X)
      (.of_forall fun _ _ ↦ ⟨M, fun _ _ ↦ hG'_bdd _⟩) (hX.locallyBrownianIntegrable_diff k)
  obtain ⟨σ, hσ_loc, hσ_bi⟩ := exists_joint_localizing_bi hX.locallyBrownianIntegrable_diff
  have hXn (n : ℕ) := hX.stoppedProcess (hσ_loc.isStoppingTime n)
  have hXn_rep (n : ℕ) : stoppedProcess X (σ n) ≡ᵐ[P] fun s ω ↦
      stoppedProcess X (σ n) 0 ω +
      (∫ r in Ioc 0 s, (if (r : WithTop ℝ≥0) ≤ σ n ω then a r ω else 0) ∂nnvolume) +
      multiItoIntegral (fun k r ω' ↦ if (r : WithTop ℝ≥0) ≤ σ n ω' then b k r ω' else 0) s ω := by
    filter_upwards [(hXn n).eq_indist, (hXn n).zero_ae_eq,
      multiWienerLocalItoIntegral_eq_multiItoIntegral (hσ_bi n)] with ω heq h0 hmi s
    rw [heq s, ← h0, hmi s]
  have hH_bi (n : ℕ) (k : κ) := brownianIntegrable_ite_le_mul hM hG'_cont hG'_bdd
    (hXn n).isStronglyPredictable_X (hσ_bi n k) t
  filter_upwards [hσ_loc.tendsto_top, hX.zero_ae_eq, ae_all_iff.mpr fun n ↦
      hstep_bi (hXn n).isStronglyPredictable_X (hXn n).isStronglyPredictable_drift
        (hXn n).ae_integrableOn_drift (hσ_bi n) (hXn_rep n),
    ae_all_iff.mpr fun n ↦ ae_all_iff.mpr fun k ↦
      (hW k).localItoIntegral_eq_itoIntegral_on_event_ae (hcW k) (hG'b_loc k) (hH_bi n k) t]
    with ω htop hX0 hst hloc
  obtain ⟨n, hn⟩ := (htop.eventually (Ioi_mem_nhds (WithTop.coe_lt_top t))).exists
  have h1 := hst n
  have hInt_eq : ∫ s in Ioc 0 t,
        (deriv G (stoppedProcess X (σ n) s ω) *
          (if (s : WithTop ℝ≥0) ≤ σ n ω then a s ω else 0) +
        (1 / 2 : ℝ) * deriv (deriv G) (stoppedProcess X (σ n) s ω) *
          ∑ k : κ, (if (s : WithTop ℝ≥0) ≤ σ n ω then b k s ω else 0) ^ 2) ∂nnvolume =
      ∫ s in Ioc 0 t, (deriv G (X s ω) * a s ω +
        (1 / 2 : ℝ) * deriv (deriv G) (X s ω) * ∑ k : κ, (b k s ω) ^ 2) ∂nnvolume :=
    setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
      have hsle : (s : WithTop ℝ≥0) ≤ σ n ω := (WithTop.coe_le_coe.mpr hs.2).trans hn.le
      simp only [stoppedProcess_eq_of_le hsle, ite_eq_left hsle]
  have hIto_eq : multiWienerLocalItoIntegral (fun k s ω' ↦ deriv G (X s ω') * b k s ω') t ω =
      ∑ k : κ, (hW k).itoIntegral (fun s ω' ↦ if s ≤ t then
        deriv G (stoppedProcess X (σ n) s ω') *
          (if (s : WithTop ℝ≥0) ≤ σ n ω' then b k s ω' else 0) else 0) t ω := by
    simp only [multiWienerLocalItoIntegral_apply]
    refine Finset.sum_congr rfl fun k _ ↦ hloc n k fun s hs ↦ ?_
    have hsle : (s : WithTop ℝ≥0) ≤ σ n ω := (WithTop.coe_le_coe.mpr hs.2).trans hn.le
    rw [ite_eq_left hs.2, stoppedProcess_eq_of_le hsle, ite_eq_left hsle]
  have h0 : stoppedProcess X (σ n) 0 ω = X₀ ω := by
    rw [stoppedProcess_eq_of_le (WithTop.coe_zero (α := ℝ≥0) ▸ bot_le), hX0]
  rw [stoppedProcess_eq_of_le hn.le, h0, hInt_eq, ← hIto_eq] at h1; linarith

/-- **One-dimensional `C²` Itô formula on an open set `U ⊆ ℝ`** for localized multi-Brownian Itô
processes: if `X` is an `IsMultiLocalItoProcess` taking values in an open set `U ⊆ ℝ` almost
surely, and `F : ℝ → ℝ` is measurable and `C²` on `U`, then `F ∘ X` is an `IsMultiLocalItoProcess`
with initial value `F ∘ X₀`, drift `F'(X) a + (1 / 2) F''(X) ∑_k (b_k)²`, and diffusions
`k ↦ F'(X) b_k`. -/
theorem IsMultiLocalItoProcess.comp_contDiffOn
    {X : ℝ≥0 → MultiWienerSpace κ → ℝ} {X₀ : MultiWienerSpace κ → ℝ}
    {a : ℝ≥0 → MultiWienerSpace κ → ℝ} {b : κ → ℝ≥0 → MultiWienerSpace κ → ℝ}
    (hX : IsMultiLocalItoProcess X X₀ a b)
    {U : Set ℝ} (hU : IsOpen U) {F : ℝ → ℝ} (hF : ContDiffOn ℝ 2 F U) (hF_meas : Measurable F)
    (hXU : ∀ᵐ ω ∂(multiWienerMeasure κ), ∀ t : ℝ≥0, X t ω ∈ U) :
    IsMultiLocalItoProcess (fun t ω ↦ F (X t ω)) (fun ω ↦ F (X₀ ω))
      (fun t ω ↦ deriv F (X t ω) * a t ω +
        (1 / 2 : ℝ) * deriv (deriv F) (X t ω) * ∑ k : κ, (b k t ω) ^ 2)
      (fun k t ω ↦ deriv F (X t ω) * b k t ω) := by
  let P := multiWienerMeasure κ; let ℱ := multiWienerFiltration κ
  let hW (k : κ) := isFilteredPreBrownianReal_multiWienerCoord (κ := κ) k
  have hcW (k : κ) : ∀ᵐ ω ∂P, Continuous fun u ↦ multiWienerCoord k u ω :=
    .of_forall (continuous_multiWienerCoord k)
  obtain ⟨O, Fn, Mn, hO_open, hO_mono, hO_cover, hFn⟩ := exists_exhaustion_contDiff_bdd_eqOn hU hF
  have hF'_pred : IsStronglyPredictable ℱ (fun s ω ↦ deriv F (X s ω)) :=
    ((measurable_deriv F).comp hX.isStronglyPredictable_X.measurable).stronglyMeasurable
  have hF''_pred : IsStronglyPredictable ℱ (fun s ω ↦ deriv (deriv F) (X s ω)) :=
    ((measurable_deriv (deriv F)).comp hX.isStronglyPredictable_X.measurable).stronglyMeasurable
  have hbdd : ∀ᵐ ω ∂P, ∀ T : ℝ≥0, ∃ C : ℝ, ∀ s ∈ Ioc 0 T,
      |deriv F (X s ω)| ≤ C ∧ |deriv (deriv F) (X s ω)| ≤ C := by
    filter_upwards [hX.ae_continuous_X, hXU] with ω hcX hUω T
    obtain ⟨n, hn⟩ := (isCompact_Icc.image hcX).elim_directed_cover O hO_open
      (by rintro _ ⟨s, -, rfl⟩; exact mem_iUnion.mpr (hO_cover _ (hUω s))) hO_mono.directed_le
    refine ⟨Mn n, fun s hs ↦ ?_⟩
    have h1 := (hFn n).2.2.2 _ (hn ⟨s, ⟨zero_le, hs.2⟩, rfl⟩)
    rw [← h1.2.1, ← h1.2.2]; exact (hFn n).2.2.1 _
  have hsum_pred : IsStronglyPredictable ℱ (fun s ω ↦ ∑ k : κ, (b k s ω) ^ 2) := by
    change StronglyMeasurable[ℱ.predictable] _
    rw [show Function.uncurry (fun s ω ↦ ∑ k : κ, (b k s ω) ^ 2) =
        ∑ k : κ, Function.uncurry (fun s ω ↦ (b k s ω) ^ 2) by ext ⟨s, ω⟩; simp]
    exact Finset.stronglyMeasurable_sum Finset.univ fun k _ ↦
      (hX.locallyBrownianIntegrable_diff k).isStronglyPredictable.pow 2
  have hsum_int : ∀ᵐ ω ∂P, ∀ T : ℝ≥0,
      IntegrableOn (fun s ↦ ∑ k : κ, (b k s ω) ^ 2) (Ioc 0 T) nnvolume := by
    filter_upwards [ae_all_iff.mpr fun k ↦
      (hX.locallyBrownianIntegrable_diff k).ae_integrableOn_sq] with ω hω T
    exact integrable_finsetSum Finset.univ fun k _ ↦ hω k T
  have hF'b_loc (k : κ) : LocallyBrownianIntegrable ℱ P (fun s ω ↦ deriv F (X s ω) * b k s ω) :=
    locallyBrownianIntegrable_mul_of_ae_bdd hF'_pred
      (hbdd.mono fun _ h T ↦ let ⟨C, hC⟩ := h T; ⟨C, fun s hs ↦ (hC s hs).1⟩)
      (hX.locallyBrownianIntegrable_diff k)
  have hdrift_int : ∀ᵐ ω ∂P, ∀ T : ℝ≥0, IntegrableOn
      (fun s ↦ deriv F (X s ω) * a s ω +
        (1 / 2 : ℝ) * deriv (deriv F) (X s ω) * ∑ k : κ, (b k s ω) ^ 2) (Ioc 0 T) nnvolume := by
    have h1 := ae_integrableOn_of_locallyBounded hF'_pred hX.isStronglyPredictable_drift
      (hbdd.mono fun _ h T ↦ let ⟨C, hC⟩ := h T; ⟨C, fun s hs ↦ (hC s hs).1⟩)
      hX.ae_integrableOn_drift
    have h2 := ae_integrableOn_of_locallyBounded (hF''_pred.const_mul (1 / 2)) hsum_pred
      (hbdd.mono fun _ h T ↦ let ⟨C, hC⟩ := h T; ⟨(1 / 2 : ℝ) * max C 0, fun s hs ↦ by
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        exact mul_le_mul_of_nonneg_left ((hC s hs).2.trans (le_max_left _ _)) (by norm_num)⟩)
      hsum_int
    filter_upwards [h1, h2] with _ i1 i2 T; exact (i1 T).add (i2 T)
  have hFX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ F (X t ω)) := by
    filter_upwards [hX.ae_continuous_X, hXU] with _ hcX hUω
    exact hF.continuousOn.comp_continuous hcX hUω
  refine ⟨(hF_meas.comp hX.isStronglyPredictable_X.measurable).stronglyMeasurable, hFX_cont,
    (hF'_pred.mul hX.isStronglyPredictable_drift).add
      ((hF''_pred.const_mul (1 / 2)).mul hsum_pred),
    hdrift_int, hF'b_loc, ?_⟩
  rw [indist_iff_forall_ae_eq hFX_cont (by
    filter_upwards [hdrift_int, ae_continuous_multiWienerLocalItoIntegral hF'b_loc] with _ hi hcI
    exact (continuous_const.add (continuous_integral_Ioc_of_forall_integrable hi)).add hcI)]
  intro t
  have hFn_loc (n : ℕ) (k : κ) :
      LocallyBrownianIntegrable ℱ P (fun s ω ↦ deriv (Fn n) (X s ω) * b k s ω) :=
    locallyBrownianIntegrable_mul_of_ae_bdd
      (((hFn n).2.1.continuous_deriv (by norm_num)).comp_stronglyMeasurable
        hX.isStronglyPredictable_X)
      (.of_forall fun _ _ ↦ ⟨Mn n, fun _ _ ↦ ((hFn n).2.2.1 _).1⟩)
      (hX.locallyBrownianIntegrable_diff k)
  filter_upwards [hX.ae_continuous_X, hXU, hX.zero_ae_eq,
    ae_all_iff.mpr fun n ↦ ito_multi_general_of_bdd hX (hFn n).1 (hFn n).2.1
      (fun x ↦ ((hFn n).2.2.1 x).1) (fun x ↦ ((hFn n).2.2.1 x).2) t,
    ae_all_iff.mpr fun n ↦ ae_all_iff.mpr fun k ↦
      ((hW k).localItoIntegral_sub_indist (hcW k) (hFn_loc n k) (hF'b_loc k)).ae_eq_eval t,
    ae_all_iff.mpr fun n ↦ ae_all_iff.mpr fun k ↦
      (hW k).localItoIntegral_eq_zero_on_event_ae (hcW k)
        ((hFn_loc n k).sub (hF'b_loc k)) t] with ω hcX hUω hX0 hito_n hsub_n hzero_n
  obtain ⟨n, hn⟩ := (isCompact_Icc.image hcX).elim_directed_cover O hO_open
    (by rintro _ ⟨s, -, rfl⟩; exact mem_iUnion.mpr (hO_cover _ (hUω s))) hO_mono.directed_le
  have hmem (s : ℝ≥0) (hs : s ∈ Icc 0 t) : X s ω ∈ O n := hn ⟨s, hs, rfl⟩
  have hX0_mem : X₀ ω ∈ O n := hX0 ▸ hmem 0 ⟨le_rfl, zero_le⟩
  have hInt_eq : ∫ s in Ioc 0 t, (deriv (Fn n) (X s ω) * a s ω +
        (1 / 2 : ℝ) * deriv (deriv (Fn n)) (X s ω) * ∑ k : κ, (b k s ω) ^ 2) ∂nnvolume =
      ∫ s in Ioc 0 t, (deriv F (X s ω) * a s ω +
        (1 / 2 : ℝ) * deriv (deriv F) (X s ω) * ∑ k : κ, (b k s ω) ^ 2) ∂nnvolume :=
    setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
      have h1 := (hFn n).2.2.2 _ (hmem s ⟨zero_le, hs.2⟩); rw [h1.2.1, h1.2.2]
  have hIto_eq : multiWienerLocalItoIntegral (fun k s ω' ↦ deriv (Fn n) (X s ω') * b k s ω') t ω =
      multiWienerLocalItoIntegral (fun k s ω' ↦ deriv F (X s ω') * b k s ω') t ω := by
    simp only [multiWienerLocalItoIntegral_apply]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    have h0 := hzero_n n k fun s hs ↦ by
      simp [Pi.sub_apply, ((hFn n).2.2.2 _ (hmem s ⟨zero_le, hs.2⟩)).2.1]
    have hsub := hsub_n n k; simp only [Pi.sub_apply] at hsub; linarith
  have hn_eq := hito_n n
  rw [((hFn n).2.2.2 _ (hmem t ⟨zero_le, le_rfl⟩)).1,
    ((hFn n).2.2.2 _ hX0_mem).1, hInt_eq, hIto_eq] at hn_eq
  exact hn_eq

/-- **Global one-dimensional `C²` Itô formula** for localized multi-Brownian Itô processes. -/
theorem IsMultiLocalItoProcess.comp_contDiff
    {X : ℝ≥0 → MultiWienerSpace κ → ℝ} {X₀ : MultiWienerSpace κ → ℝ}
    {a : ℝ≥0 → MultiWienerSpace κ → ℝ} {b : κ → ℝ≥0 → MultiWienerSpace κ → ℝ}
    (hX : IsMultiLocalItoProcess X X₀ a b) {F : ℝ → ℝ} (hF : ContDiff ℝ 2 F) :
    IsMultiLocalItoProcess (fun t ω ↦ F (X t ω)) (fun ω ↦ F (X₀ ω))
      (fun t ω ↦ deriv F (X t ω) * a t ω +
        (1 / 2 : ℝ) * deriv (deriv F) (X t ω) * ∑ k : κ, (b k t ω) ^ 2)
      (fun k t ω ↦ deriv F (X t ω) * b k t ω) :=
  hX.comp_contDiffOn isOpen_univ hF.contDiffOn hF.continuous.measurable
    (.of_forall fun _ _ ↦ trivial)

/-- **Stopped one-dimensional `C²` Itô formula on an open set `U ⊆ ℝ`** for localized
multi-Brownian Itô processes. -/
theorem IsMultiLocalItoProcess.stoppedProcess_comp_contDiffOn
    {X : ℝ≥0 → MultiWienerSpace κ → ℝ} {X₀ : MultiWienerSpace κ → ℝ}
    {a : ℝ≥0 → MultiWienerSpace κ → ℝ} {b : κ → ℝ≥0 → MultiWienerSpace κ → ℝ}
    (hX : IsMultiLocalItoProcess X X₀ a b)
    {τ : MultiWienerSpace κ → WithTop ℝ≥0}
    (hτ : IsStoppingTime (multiWienerFiltration κ) τ)
    {U : Set ℝ} (hU : IsOpen U) {F : ℝ → ℝ} (hF : ContDiffOn ℝ 2 F U) (hF_meas : Measurable F)
    (hXU : ∀ᵐ ω ∂(multiWienerMeasure κ), ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ τ ω → X t ω ∈ U) :
    IsMultiLocalItoProcess (MeasureTheory.stoppedProcess (fun t ω ↦ F (X t ω)) τ)
      (fun ω ↦ F (X₀ ω))
      (fun t ω ↦ if (t : WithTop ℝ≥0) ≤ τ ω then
        deriv F (X t ω) * a t ω +
          (1 / 2 : ℝ) * deriv (deriv F) (X t ω) * ∑ k : κ, (b k t ω) ^ 2 else 0)
      (fun k t ω ↦ if (t : WithTop ℝ≥0) ≤ τ ω then deriv F (X t ω) * b k t ω else 0) := by
  have hstop_mem : ∀ᵐ ω ∂(multiWienerMeasure κ),
      ∀ t : ℝ≥0, MeasureTheory.stoppedProcess X τ t ω ∈ U := by
    filter_upwards [hXU] with ω hω t
    by_cases hle : (t : WithTop ℝ≥0) ≤ τ ω
    · rw [stoppedProcess_eq_of_le hle]; exact hω t hle
    · cases hτw : τ ω with
      | top => exact absurd (hτw ▸ le_top) hle
      | coe u =>
        rw [stoppedProcess_eq_of_ge (lt_of_not_ge hle).le, show (τ ω).untopA = u by rw [hτw]; rfl]
        exact hω u (hτw ▸ le_rfl)
  have hbase := (hX.stoppedProcess hτ).comp_contDiffOn hU hF hF_meas hstop_mem
  have hX_eq : (fun (t : ℝ≥0) ω ↦ F (MeasureTheory.stoppedProcess X τ t ω)) =
      MeasureTheory.stoppedProcess (fun t ω ↦ F (X t ω)) τ := by
    ext t ω
    by_cases hle : (t : WithTop ℝ≥0) ≤ τ ω
    · rw [stoppedProcess_eq_of_le hle, stoppedProcess_eq_of_le hle]
    · have hge := (lt_of_not_ge hle).le
      rw [stoppedProcess_eq_of_ge hge, stoppedProcess_eq_of_ge hge]
  have ha_eq : (fun (t : ℝ≥0) ω ↦ deriv F (MeasureTheory.stoppedProcess X τ t ω) *
        (if (t : WithTop ℝ≥0) ≤ τ ω then a t ω else 0) +
      (1 / 2 : ℝ) * deriv (deriv F) (MeasureTheory.stoppedProcess X τ t ω) *
        ∑ k : κ, (if (t : WithTop ℝ≥0) ≤ τ ω then b k t ω else 0) ^ 2) =
      fun (t : ℝ≥0) ω ↦ if (t : WithTop ℝ≥0) ≤ τ ω then
        deriv F (X t ω) * a t ω +
          (1 / 2 : ℝ) * deriv (deriv F) (X t ω) * ∑ k : κ, (b k t ω) ^ 2 else 0 := by
    ext t ω; by_cases hle : (t : WithTop ℝ≥0) ≤ τ ω
    · simp only [hle, ↓reduceIte, stoppedProcess_eq_of_le hle]
    · simp only [hle, ↓reduceIte, mul_zero, zero_pow two_ne_zero, Finset.sum_const_zero, add_zero]
  have hb_eq : (fun (k : κ) (t : ℝ≥0) ω ↦ deriv F (MeasureTheory.stoppedProcess X τ t ω) *
        (if (t : WithTop ℝ≥0) ≤ τ ω then b k t ω else 0)) =
      fun (k : κ) (t : ℝ≥0) ω ↦
        if (t : WithTop ℝ≥0) ≤ τ ω then deriv F (X t ω) * b k t ω else 0 := by
    ext k t ω; by_cases hle : (t : WithTop ℝ≥0) ≤ τ ω
    · simp only [hle, ↓reduceIte, stoppedProcess_eq_of_le hle]
    · simp only [hle, ↓reduceIte, mul_zero]
  rwa [hX_eq, ha_eq, hb_eq] at hbase

private lemma deriv_sq_and_second :
    deriv (fun x : ℝ ↦ x ^ 2) = (fun x : ℝ ↦ 2 * x) ∧
    deriv (deriv (fun x : ℝ ↦ x ^ 2)) = fun _ : ℝ ↦ (2 : ℝ) := by
  have hd1 : deriv (fun x : ℝ ↦ x ^ 2) = fun x : ℝ ↦ 2 * x := by ext x; simp [pow_one, mul_comm]
  exact ⟨hd1, by rw [hd1]; ext x; simp⟩

private lemma IsMultiLocalItoProcess.sq
    {X : ℝ≥0 → MultiWienerSpace κ → ℝ} {X₀ : MultiWienerSpace κ → ℝ}
    {a : ℝ≥0 → MultiWienerSpace κ → ℝ} {b : κ → ℝ≥0 → MultiWienerSpace κ → ℝ}
    (hX : IsMultiLocalItoProcess X X₀ a b) :
    IsMultiLocalItoProcess (fun t ω ↦ (X t ω) ^ 2) (fun ω ↦ (X₀ ω) ^ 2)
      (fun t ω ↦ 2 * X t ω * a t ω + ∑ k : κ, (b k t ω) ^ 2)
      (fun k t ω ↦ 2 * X t ω * b k t ω) := by
  have hcomp := hX.comp_contDiff (show ContDiff ℝ 2 (fun x : ℝ ↦ x ^ 2) by
    simpa only [id_eq] using (contDiff_id (𝕜 := ℝ) (E := ℝ)).pow 2)
  obtain ⟨hd1, hd2⟩ := deriv_sq_and_second
  have hsum_pred : IsStronglyPredictable (multiWienerFiltration κ)
      (fun t ω ↦ ∑ k : κ, (b k t ω) ^ 2) := by
    change StronglyMeasurable[(multiWienerFiltration κ).predictable] _
    rw [show Function.uncurry (fun t ω ↦ ∑ k : κ, (b k t ω) ^ 2) =
        ∑ k : κ, Function.uncurry (fun t ω ↦ (b k t ω) ^ 2) by ext ⟨t, ω⟩; simp]
    exact Finset.stronglyMeasurable_sum Finset.univ fun k _ ↦
      (hX.locallyBrownianIntegrable_diff k).isStronglyPredictable.pow 2
  refine hcomp.congr_ae hcomp.isStronglyPredictable_X
    (((hX.isStronglyPredictable_X.const_mul 2).mul hX.isStronglyPredictable_drift).add hsum_pred)
    (fun k ↦ (hX.isStronglyPredictable_X.const_mul 2).mul
      (hX.locallyBrownianIntegrable_diff k).isStronglyPredictable)
    (.of_forall fun _ _ ↦ rfl) (.of_forall fun _ ↦ rfl)
    (fun _ ↦ .of_forall fun _ ↦ .of_forall fun _ ↦ by rw [hd2, hd1]; ring)
    (fun _ _ ↦ .of_forall fun _ ↦ .of_forall fun _ ↦ by rw [hd1])

/-- **Exponential time-multiplication rule** (`t ↦ e^{c t} X_t`) for `IsMultiLocalItoProcess`,
giving drift `e^{c t} (c X_t + a_t)` and diffusions `k ↦ e^{c t} b^{(k)}_t`. -/
theorem IsMultiLocalItoProcess.exp_mul (c : ℝ)
    {X : ℝ≥0 → MultiWienerSpace κ → ℝ} {X₀ : MultiWienerSpace κ → ℝ}
    {a : ℝ≥0 → MultiWienerSpace κ → ℝ} {b : κ → ℝ≥0 → MultiWienerSpace κ → ℝ}
    (hX : IsMultiLocalItoProcess X X₀ a b) :
    IsMultiLocalItoProcess (fun t ω ↦ Real.exp (c * (t : ℝ)) * X t ω) X₀
      (fun t ω ↦ Real.exp (c * (t : ℝ)) * (c * X t ω + a t ω))
      (fun k t ω ↦ Real.exp (c * (t : ℝ)) * b k t ω) := by
  let ℱ := multiWienerFiltration κ
  let E : ℝ≥0 → MultiWienerSpace κ → ℝ := fun t _ ↦ Real.exp (c * (t : ℝ))
  have hE_cont : Continuous (fun r : ℝ ↦ Real.exp (c * r)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have hE_pred : IsStronglyPredictable ℱ E :=
    StronglyAdapted.isStronglyPredictable_of_continuous
      (fun _ ↦ stronglyMeasurable_const) (fun _ ↦ hE_cont.comp NNReal.continuous_coe)
  have hE : IsMultiLocalItoProcess (κ := κ) E (fun _ ↦ 1)
      (fun t _ ↦ c * Real.exp (c * (t : ℝ))) (fun _ _ _ ↦ 0) :=
    .of_isBoundedMultiItoProcess <| by
      simpa [E] using isBoundedMultiItoProcess_deterministic (κ := κ)
        (fun r ↦ Real.exp (c * r)) (fun r ↦ c * Real.exp (c * r))
        (fun r ↦ by simpa [mul_comm] using ((hasDerivAt_id r).const_mul c).exp)
        (continuous_const.mul hE_cont)
  have hpol := (((hE.add hX).sq.sub hE.sq).sub hX.sq).smul (1 / 2)
  refine hpol.congr_ae (hE_pred.mul hX.isStronglyPredictable_X)
    (hE_pred.mul ((hX.isStronglyPredictable_X.const_mul c).add hX.isStronglyPredictable_drift))
    (fun k ↦ hE_pred.mul (hX.locallyBrownianIntegrable_diff k).isStronglyPredictable)
    (.of_forall fun _ _ ↦ by dsimp [E]; ring)
    (.of_forall fun _ ↦ by dsimp only [Pi.sub_apply, Pi.add_apply]; ring)
    (fun _ ↦ .of_forall fun _ ↦ .of_forall fun _ ↦ by
      simp only [Pi.sub_apply, Pi.add_apply, zero_add, zero_pow two_ne_zero,
        Finset.sum_const_zero, E]
      ring)
    (fun _ _ ↦ .of_forall fun _ ↦ .of_forall fun _ ↦ by dsimp [E]; ring)

end LocalizedItoFormula

/-! ### 3. Domain-authentic `[Nontrivial]` witnesses on `MultiWienerSpace (Fin 2)` -/

section Witnesses

private lemma sum_sq_multiWienerCoord_isMultiLocalItoProcess :
    IsMultiLocalItoProcess
      (fun t (ω : MultiWienerSpace (Fin 2)) ↦
        (multiWienerCoord 0 t ω) ^ 2 + (multiWienerCoord 1 t ω) ^ 2)
      (fun _ ↦ 0) (fun _ _ ↦ 2) (fun k t ω ↦ 2 * multiWienerCoord k t ω) := by
  let ℱ := multiWienerFiltration (Fin 2)
  have hW_pred (k : Fin 2) : IsStronglyPredictable ℱ (multiWienerCoord k) :=
    (adapted_multiWienerCoord k).stronglyAdapted.isStronglyPredictable_of_continuous
      (continuous_multiWienerCoord k)
  have hsum := ((IsMultiLocalItoProcess.of_multiWienerCoord (κ := Fin 2) 0).sq).add
    ((IsMultiLocalItoProcess.of_multiWienerCoord (κ := Fin 2) 1).sq)
  refine hsum.congr_ae hsum.isStronglyPredictable_X stronglyMeasurable_const
    (fun k ↦ (hW_pred k).const_mul 2) (.of_forall fun _ _ ↦ rfl) (.of_forall fun _ ↦ by simp)
    (fun _ ↦ .of_forall fun _ ↦ .of_forall fun _ ↦ by
      simp only [Pi.add_apply, Fin.sum_univ_two]; norm_num)
    (fun k _ ↦ .of_forall fun _ ↦ .of_forall fun _ ↦ by fin_cases k <;> simp)

/-- **Positive witness on `MultiWienerSpace (Fin 2)`**: on the nontrivial two-dimensional product
Wiener space, the radial squared norm $(W^{(0)}_t)^2 + (W^{(1)}_t)^2$ is an
`IsMultiLocalItoProcess` with initial value `0`, constant Itô drift `2`, and coordinate diffusions
`k ↦ 2 * W^{(k)}_t`. -/
theorem exists_isMultiLocalItoProcess_sum_sq :
    Nontrivial (MultiWienerSpace (Fin 2)) ∧
    IsMultiLocalItoProcess
      (fun t (ω : MultiWienerSpace (Fin 2)) ↦
        (multiWienerCoord 0 t ω) ^ 2 + (multiWienerCoord 1 t ω) ^ 2)
      (fun _ ↦ 0) (fun _ _ ↦ 2) (fun k t ω ↦ 2 * multiWienerCoord k t ω) ∧
    ((fun t (ω : MultiWienerSpace (Fin 2)) ↦
        (multiWienerCoord 0 t ω) ^ 2 + (multiWienerCoord 1 t ω) ^ 2) ≡ᵐ[multiWienerMeasure (Fin 2)]
      fun t ω ↦ 2 * (t : ℝ) +
        multiWienerLocalItoIntegral (fun k s ω' ↦ 2 * multiWienerCoord k s ω') t ω) := by
  have hnt : Nontrivial (MultiWienerSpace (Fin 2)) :=
    ⟨fun _ _ ↦ 0, fun _ _ ↦ ContinuousMap.const unitInterval 1,
      fun h ↦ zero_ne_one (congrArg (fun f : MultiWienerSpace (Fin 2) ↦ f 0 0 0) h)⟩
  have hito := sum_sq_multiWienerCoord_isMultiLocalItoProcess
  refine ⟨hnt, hito, ?_⟩
  filter_upwards [hito.eq_indist] with ω hω t
  have ht := hω t
  rwa [zero_add, setIntegral_const, smul_eq_mul, Measure.real_def, nnvolume_Ioc, tsub_zero,
    ENNReal.coe_toReal, mul_comm (t : ℝ) 2] at ht

/-- **Negative witness on `MultiWienerSpace (Fin 2)`**: omitting the two-dimensional Itô drift `2`
breaks `IsMultiLocalItoProcess`, since $(W^{(0)}_t)^2 + (W^{(1)}_t)^2$ does not satisfy
`IsMultiLocalItoProcess` with drift `0` and diffusions `k ↦ 2 * W^{(k)}_t`. -/
theorem exists_not_isMultiLocalItoProcess_wrong_drift :
    Nontrivial (MultiWienerSpace (Fin 2)) ∧
    ¬ IsMultiLocalItoProcess
      (fun t (ω : MultiWienerSpace (Fin 2)) ↦
        (multiWienerCoord 0 t ω) ^ 2 + (multiWienerCoord 1 t ω) ^ 2)
      (fun _ ↦ 0) (fun _ _ ↦ 0) (fun k t ω ↦ 2 * multiWienerCoord k t ω) := by
  refine ⟨⟨fun _ _ ↦ 0, fun _ _ ↦ ContinuousMap.const unitInterval 1,
      fun h ↦ zero_ne_one (congrArg (fun f : MultiWienerSpace (Fin 2) ↦ f 0 0 0) h)⟩,
    fun hbad ↦ ?_⟩
  have hgood := sum_sq_multiWienerCoord_isMultiLocalItoProcess
  have hae : ∀ᵐ _ ∂(multiWienerMeasure (Fin 2)), (2 : ℝ) = 0 := by
    filter_upwards [hgood.eq_indist, hbad.eq_indist] with ω hg hb
    have h1 := hg 1; have h2 := hb 1
    simp only [zero_add, setIntegral_const, smul_eq_mul, Measure.real_def, nnvolume_Ioc, tsub_zero,
      ENNReal.coe_toReal, NNReal.coe_one, one_mul, integral_zero] at h1 h2
    linarith
  obtain ⟨_, h20⟩ := hae.exists
  exact two_ne_zero h20

end Witnesses

end ProbabilityTheory

end
end
