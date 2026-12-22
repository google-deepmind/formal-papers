module

public import PaperLib.Probability.OptimalStopping.ConcaveMollification
public import PaperLib.Probability.StochasticCalculus.LocalIntegral.Basic
public import Mathlib.Dynamics.HittingTime
public import Mathlib.Probability.Process.Stopping
public import TauCeti.Probability.BrownianMotion.Geometric.Basic

import PaperLib.Probability.FunctionalLimit.Donsker
import PaperLib.Probability.StochasticCalculus.ItoFormula.DiscountedIto
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import TauCeti.Probability.Process.HittingTime
import TauCeti.Probability.Process.Predictable.Basic

/-!
# Discounted Superharmonic Verification for Piecewise-`C²` Optimal Stopping

Superharmonic discounted stopped-expectation verification theorem
`expected_discounted_stopped_le_of_piecewise_concavity` on geometric Brownian motion, proved via
polynomial mollification (`PaperLib.Probability.OptimalStopping.ConcaveMollification`),
discounted Itô upper bounds (`PaperLib.Probability.StochasticCalculus.ItoFormula.DiscountedIto`),
and Fatou limits in space and time, together with the Wiener-space positive witness
`exists_expected_discounted_stopped_le_witness`.

## Main declarations

* `ProbabilityTheory.expected_discounted_stopped_le_of_piecewise_concavity`: superharmonic
  discounted stopped-expectation verification theorem for piecewise-`C²` concave-kink functions.
* `ProbabilityTheory.exists_expected_discounted_stopped_le_witness`: non-vacuity witness on
  `(ℕ → C(unitInterval, ℝ), stdWienerInfinitePi)`.

## Formalization notes

None.

## References

* Shuqing Jiang, Zongxia Liang, Weiming Wu, *Stock loan with Automatic termination clause, cap
  and margin*, arXiv:1005.1357 (2010) (source licensed under CC BY 3.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace ProbabilityTheory

private lemma exp_neg_mul_le_max {α : ℝ} {t T : ℝ≥0} (ht : t ≤ T) :
    Real.exp (-α * (t : ℝ)) ≤ max 1 (Real.exp (-α * (T : ℝ))) := by
  by_cases hα : α ≤ 0
  · exact (Real.exp_le_exp.mpr (by nlinarith [NNReal.coe_le_coe.mpr ht])).trans (le_max_right _ _)
  · have hle : -α * (t : ℝ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) t.coe_nonneg
    exact (Real.exp_le_one_iff.mpr hle).trans (le_max_left _ _)

private lemma measurable_discounted_stopped {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {S : ℝ≥0 → Ω → ℝ} (hS_prog : IsStronglyProgressive ℱ S)
    {π : Ω → WithTop ℝ≥0} (hπ : IsStoppingTime ℱ π) {g₀ : ℝ → ℝ} (hg₀ : Measurable g₀)
    (rTilde : ℝ) :
    Measurable fun ω ↦ if π ω < ⊤ then
      Real.exp (-rTilde * (((π ω).untopD 0 : ℝ≥0) : ℝ)) * g₀ (S ((π ω).untopD 0) ω)
    else 0 := by
  have hlt_meas : MeasurableSet {ω | π ω < ⊤} := by
    have heq : {ω | π ω < ⊤} = ⋃ k : ℕ, {ω | π ω ≤ ((k : ℝ≥0) : WithTop ℝ≥0)} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
      constructor
      · intro h
        obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp h.ne
        obtain ⟨k, hk⟩ := exists_nat_ge t
        exact ⟨k, ht ▸ WithTop.coe_le_coe.mpr hk⟩
      · rintro ⟨k, hk⟩
        exact hk.trans_lt (WithTop.coe_lt_top (k : ℝ≥0))
    rw [heq]
    exact MeasurableSet.iUnion fun k ↦ ℱ.le (k : ℝ≥0) _ (hπ (k : ℝ≥0))
  have huntop_meas : Measurable fun ω ↦ ((π ω).untopD 0 : ℝ≥0) := by
    refine measurable_of_Iic fun y ↦ ?_
    have heq : (fun ω ↦ (π ω).untopD 0) ⁻¹' Iic y =
        {ω | π ω < ⊤}ᶜ ∪ {ω | π ω ≤ (y : WithTop ℝ≥0)} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_union, Set.mem_compl_iff,
        Set.mem_ofPred_eq]
      rcases eq_or_ne (π ω) ⊤ with htop | hne
      · simp [htop]
      · obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp hne
        rw [← ht, WithTop.untopD_coe, WithTop.coe_le_coe]
        exact ⟨Or.inr, fun h ↦ h.resolve_left (not_not.mpr (WithTop.coe_lt_top t))⟩
    rw [heq]
    exact hlt_meas.compl.union (ℱ.le y _ (hπ y))
  have hstop_meas : Measurable (stoppedValue S π) :=
    (measurable_stoppedValue hS_prog hπ).mono hπ.measurableSpace_le le_rfl
  have hfn : (fun ω ↦ if π ω < ⊤ then
        Real.exp (-rTilde * (((π ω).untopD 0 : ℝ≥0) : ℝ)) * g₀ (S ((π ω).untopD 0) ω)
      else 0) = fun ω ↦ if π ω < ⊤ then
        Real.exp (-rTilde * (((π ω).untopD 0 : ℝ≥0) : ℝ)) * g₀ (stoppedValue S π ω)
      else 0 := by
    ext ω; split_ifs with h
    · obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp h.ne
      simp only [stoppedValue, ← ht, WithTop.untopD_coe]
    · rfl
  rw [hfn]
  refine Measurable.ite hlt_meas ?_ measurable_const
  have hcoe : Measurable fun ω ↦ (((π ω).untopD 0 : ℝ≥0) : ℝ) :=
    NNReal.continuous_coe.measurable.comp huntop_meas
  exact (Real.continuous_exp.measurable.comp (measurable_const.mul hcoe)).mul
    (hg₀.comp hstop_meas)

private lemma lintegral_discounted_stopped_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcont : ∀ ω, Continuous (W · ω))
    {rTilde δ σ x a l M : ℝ} (hal : a < l) (hlx : l < x) (hxM : x < M) (T : ℝ≥0)
    {s : Finset ℝ} {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Ici a)) (hg_nn : ∀ y ∈ Ici a, 0 ≤ g y)
    (hg_c2 : ContDiffOn ℝ 2 g (Ioi a \ (s : Set ℝ)))
    (hg_kinks : ∀ c ∈ s, c ∈ Ioi a → ∃ dL dR : ℝ,
      Tendsto (deriv g) (𝓝[<] c) (𝓝 dL) ∧ Tendsto (deriv g) (𝓝[>] c) (𝓝 dR) ∧ dR ≤ dL)
    (hg_bdd : ∀ ⦃l' r' : ℝ⦄, a < l' → l' ≤ r' →
      ∃ B : ℝ, ∀ y ∈ Icc l' r' \ (s : Set ℝ), |deriv g y| ≤ B ∧ |deriv (deriv g) y| ≤ B)
    (hg_le : ∀ y ∈ Ioi a \ (s : Set ℝ), gbmOperator rTilde δ σ g y ≤ 0)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) :
    let S := geometricBrownianMotion x (rTilde - δ) σ W
    let π : Ω → WithTop ℝ≥0 := fun ω ↦
      min (min (τ ω) (Function.hittingAfter (S · ω) (Iic l) 0))
        (min (Function.hittingAfter (S · ω) (Ici M) 0) (T : WithTop ℝ≥0))
    AEMeasurable (fun ω ↦ ENNReal.ofReal (Real.exp (-rTilde * (((π ω).untopD 0 : ℝ≥0) : ℝ)) *
      (Ici a).piecewise g 0 (S ((π ω).untopD 0) ω))) P ∧
    ∫⁻ ω, ENNReal.ofReal (Real.exp (-rTilde * (((π ω).untopD 0 : ℝ≥0) : ℝ)) *
      (Ici a).piecewise g 0 (S ((π ω).untopD 0) ω)) ∂P ≤ ENNReal.ofReal (g x) := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  let S := geometricBrownianMotion x (rTilde - δ) σ W
  let ρ : Ω → WithTop ℝ≥0 := fun ω ↦
    min (min (τ ω) (Function.hittingAfter (S · ω) (Iic l) 0))
      (Function.hittingAfter (S · ω) (Ici M) 0)
  let π : Ω → WithTop ℝ≥0 := fun ω ↦ min (ρ ω) (T : WithTop ℝ≥0)
  have hS_sad : StronglyAdapted ℱ S :=
    (hW.adapted.stronglyAdapted_geometricBrownianMotion x (rTilde - δ) σ).adapted.stronglyAdapted
  have hS_cont : ∀ ω, Continuous (S · ω) := fun ω ↦ by
    simp_rw [S, geometricBrownianMotion_def]
    exact continuous_const.mul (Real.continuous_exp.comp
      ((continuous_const.mul NNReal.continuous_coe).add (continuous_const.mul (hcont ω))))
  have hS_prog : IsStronglyProgressive ℱ S := hS_sad.isStronglyProgressive_of_continuous hS_cont
  have hρ : IsStoppingTime ℱ ρ :=
    (hτ.min (hS_sad.adapted.isStoppingTime_hittingAfter_of_isClosed hS_cont isClosed_Iic 0)).min
      (hS_sad.adapted.isStoppingTime_hittingAfter_of_isClosed hS_cont isClosed_Ici 0)
  have hπ : IsStoppingTime ℱ π := hρ.min_const T
  have hπ_lt : ∀ ω, π ω < ⊤ := fun ω ↦ (min_le_right _ _).trans_lt (WithTop.coe_lt_top T)
  let g₀ : ℝ → ℝ := (Ici a).piecewise g 0
  have hg₀_meas : Measurable g₀ :=
    hg_cont.measurable_piecewise continuousOn_const isClosed_Ici.measurableSet
  have h_meas : Measurable fun ω ↦ ENNReal.ofReal
      (Real.exp (-rTilde * (((π ω).untopD 0 : ℝ≥0) : ℝ)) * g₀ (S ((π ω).untopD 0) ω)) := by
    have hm := measurable_discounted_stopped hS_prog hπ hg₀_meas rTilde
    have heq : (fun ω ↦ ENNReal.ofReal (Real.exp (-rTilde * (((π ω).untopD 0 : ℝ≥0) : ℝ)) *
          g₀ (S ((π ω).untopD 0) ω))) = fun ω ↦ ENNReal.ofReal (if π ω < ⊤ then
          Real.exp (-rTilde * (((π ω).untopD 0 : ℝ≥0) : ℝ)) * g₀ (S ((π ω).untopD 0) ω)
        else 0) := funext fun ω ↦ by
      rw [ite_eq_left_iff.mpr fun hn ↦ absurd (hπ_lt ω) hn]
    exact heq ▸ hm.ennreal_ofReal
  have hπ_eq_meas : (fun ω ↦ ENNReal.ofReal
      (Real.exp (-rTilde * (((min (min (τ ω) (Function.hittingAfter (S · ω) (Iic l) 0))
        (min (Function.hittingAfter (S · ω) (Ici M) 0) (T : WithTop ℝ≥0))).untopD 0 :
          ℝ≥0) : ℝ)) *
        g₀ (S ((min (min (τ ω) (Function.hittingAfter (S · ω) (Iic l) 0))
          (min (Function.hittingAfter (S · ω) (Ici M) 0)
            (T : WithTop ℝ≥0))).untopD 0) ω))) =
      fun ω ↦ ENNReal.ofReal
        (Real.exp (-rTilde * (((π ω).untopD 0 : ℝ≥0) : ℝ)) * g₀ (S ((π ω).untopD 0) ω)) := by
    ext ω; dsimp only [π, ρ]; simp only [min_assoc]
  refine ⟨hπ_eq_meas ▸ h_meas.aemeasurable, ?_⟩
  rw [hπ_eq_meas]
  have hWp : IsStronglyPredictable ℱ W :=
    hW.adapted.stronglyAdapted.isStronglyPredictable_of_continuous hcont
  have hS_ito := isItoProcess_geometricBrownianMotion x (rTilde - δ) σ hW (.of_forall hcont) hWp
  have hS0_ae : ∀ᵐ ω ∂P, S 0 ω = x := by
    filter_upwards [hW.toIsPreBrownianReal.eval_zero_ae_eq_zero] with ω h0
    simp [S, geometricBrownianMotion_def, h0]
  have h_in_Icc : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ π ω → S t ω ∈ Icc l M := by
    filter_upwards [hS0_ae] with ω hS0 t ht
    have htl : (t : WithTop ℝ≥0) ≤ Function.hittingAfter (S · ω) (Iic l) 0 :=
      ht.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
    have htM : (t : WithTop ℝ≥0) ≤ Function.hittingAfter (S · ω) (Ici M) 0 :=
      ht.trans ((min_le_left _ _).trans (min_le_right _ _))
    exact ⟨(hS_cont ω).ge_of_le_hittingAfter_Iic zero_le (by linarith) htl,
      (hS_cont ω).le_of_le_hittingAfter_Ici zero_le (by linarith) htM⟩
  have hg_Ioi : ContinuousOn g (Ioi a) := hg_cont.mono Ioi_subset_Ici_self
  obtain ⟨Bg, hBg⟩ := IsCompact.exists_bound_of_continuousOn isCompact_Icc
    (hg_Ioi.mono (fun _ hy ↦ hal.trans_le hy.1 : Icc l M ⊆ Ioi a))
  let E_T : ℝ := max 1 (Real.exp (-rTilde * (T : ℝ)))
  have hE_T : 1 ≤ E_T := le_max_left _ _
  have h_int_g₀ : Integrable (fun ω ↦
      Real.exp (-rTilde * (((π ω).untopD 0 : ℝ≥0) : ℝ)) * g₀ (S ((π ω).untopD 0) ω)) P := by
    have hm_bare := measurable_discounted_stopped hS_prog hπ hg₀_meas rTilde
    have hm_prod : Measurable (fun ω ↦
        Real.exp (-rTilde * (((π ω).untopD 0 : ℝ≥0) : ℝ)) * g₀ (S ((π ω).untopD 0) ω)) := by
      have heq : (fun ω ↦ Real.exp (-rTilde * (((π ω).untopD 0 : ℝ≥0) : ℝ)) *
            g₀ (S ((π ω).untopD 0) ω)) = fun ω ↦ if π ω < ⊤ then
            Real.exp (-rTilde * (((π ω).untopD 0 : ℝ≥0) : ℝ)) * g₀ (S ((π ω).untopD 0) ω)
          else 0 := funext fun ω ↦
        (ite_eq_left_iff.mpr fun hn ↦ absurd (hπ_lt ω) hn).symm
      exact heq ▸ hm_bare
    refine (integrable_const (E_T * max Bg 0)).mono' hm_prod.aestronglyMeasurable ?_
    filter_upwards [h_in_Icc] with ω hω
    let tπ : ℝ≥0 := (π ω).untopD 0
    have hπ_le : (tπ : WithTop ℝ≥0) ≤ π ω := by
      obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp (hπ_lt ω).ne
      dsimp only [tπ]; rw [← ht, WithTop.untopD_coe]
    have hS_mem := hω tπ hπ_le
    have hπ_le_T : tπ ≤ T := by
      have h1 : (tπ : WithTop ℝ≥0) ≤ (T : WithTop ℝ≥0) :=
        hπ_le.trans (min_le_right _ _)
      exact WithTop.coe_le_coe.mp h1
    have hg₀_eq : g₀ (S tπ ω) = g (S tπ ω) :=
      Set.piecewise_eq_of_mem _ _ _ (hal.trans_le hS_mem.1).le
    change ‖Real.exp (-rTilde * (tπ : ℝ)) * g₀ (S tπ ω)‖ ≤ E_T * max Bg 0
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), hg₀_eq]
    exact mul_le_mul (exp_neg_mul_le_max hπ_le_T)
      ((hBg _ hS_mem).trans (le_max_left _ _)) (abs_nonneg _) (by positivity)
  have h_nn_g₀ : 0 ≤ᵐ[P] fun ω ↦
      Real.exp (-rTilde * (((π ω).untopD 0 : ℝ≥0) : ℝ)) * g₀ (S ((π ω).untopD 0) ω) := by
    refine .of_forall fun ω ↦ mul_nonneg (Real.exp_pos _).le ?_
    dsimp only [g₀, Set.piecewise]
    split_ifs with hmem
    · exact hg_nn _ hmem
    · exact le_rfl
  have h_real_le : ∫ ω, Real.exp (-rTilde * (((π ω).untopD 0 : ℝ≥0) : ℝ)) *
      g₀ (S ((π ω).untopD 0) ω) ∂P ≤ g x := by
    refine le_of_forall_pos_le_add fun η hη ↦ ?_
    let l₀ := (a + l) / 2
    have hl₀ : a < l₀ := by dsimp [l₀]; linarith
    let C_T : ℝ := ((T : ℝ) + 1) * E_T
    have hC_T : 0 < C_T := mul_pos (by positivity) (lt_of_lt_of_le zero_lt_one hE_T)
    let η₁ := η / (3 * C_T)
    let η₂ := η / (3 * (E_T + 1))
    obtain ⟨ε₁, hε₁, h_op⟩ := gbmOperator_polyMollify_le (K := 0) hg_Ioi hg_c2 hg_kinks hg_bdd
      hg_le hal (hlx.trans hxM).le (div_pos hη (mul_pos three_pos hC_T))
    obtain ⟨ε₂, hε₂, h_unif⟩ := abs_polyMollify_sub_le_of_compact (l := l) (M := M) hl₀
      (by dsimp [l₀]; linarith) hg_Ioi (η := η₂) (by dsimp only [η₂]; positivity)
    let ε := min ε₁ ε₂ / 2
    have hε : 0 < ε := half_pos (lt_min hε₁ hε₂)
    have hε1 : ε < ε₁ := (half_lt_self (lt_min hε₁ hε₂)).trans_le (min_le_left _ _)
    have hε2 : ε < ε₂ := (half_lt_self (lt_min hε₁ hε₂)).trans_le (min_le_right _ _)
    obtain ⟨halε, h_op_le⟩ := h_op ε hε hε1
    have h_unif_le := h_unif ε hε hε2
    let U : Set ℝ := Ioo (a + ε) (M + 2)
    let F : ℝ → ℝ := U.piecewise (polyMollify g ε) 0
    have hF_cd : ContDiffOn ℝ 2 F U :=
      (contDiffOn_polyMollify hε hg_Ioi (M := M + 2)).congr fun z hz ↦
        Set.piecewise_eq_of_mem _ _ _ hz
    have hF_meas : Measurable F :=
      (contDiffOn_polyMollify hε hg_Ioi (M := M + 2)).continuousOn.measurable_piecewise
        continuousOn_const measurableSet_Ioo
    have hXU : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ π ω → S t ω ∈ U :=
      h_in_Icc.mono fun ω hω t ht ↦ ⟨halε.trans_le (hω t ht).1, (hω t ht).2.trans_lt (by linarith)⟩
    have hIcc_U : Icc l M ⊆ U := fun z hz ↦
      ⟨halε.trans_le hz.1, hz.2.trans_lt (by linarith)⟩
    obtain ⟨CF, hCF⟩ := IsCompact.exists_bound_of_continuousOn isCompact_Icc
      (hF_cd.continuousOn.mono hIcc_U)
    have hd_cont_moll : ContinuousOn (deriv (polyMollify g ε)) (Icc l M) := by
      have h1 : ContDiffOn ℝ (0 : WithTop ℕ∞) (deriv (polyMollify g ε)) U :=
        ((contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo).mp
          ((contDiffOn_polyMollify hε hg_Ioi (M := M + 2)).of_le (by decide))).2.2
      exact (contDiffOn_zero.mp h1).mono hIcc_U
    have hF_eq : ∀ y ∈ U, F y = polyMollify g ε y := fun _ hy ↦
      Set.piecewise_eq_of_mem _ _ _ hy
    have hF_d1 : ∀ y ∈ U, deriv F y = deriv (polyMollify g ε) y := fun y hy ↦
      (Filter.EventuallyEq.deriv_eq (by
        filter_upwards [isOpen_Ioo.mem_nhds hy] with z hz; exact hF_eq z hz))
    have hF_d2 : ∀ y ∈ U, deriv (deriv F) y = deriv (deriv (polyMollify g ε)) y := fun y hy ↦
      (Filter.EventuallyEq.deriv_eq (by
        filter_upwards [isOpen_Ioo.mem_nhds hy] with z hz; exact hF_d1 z hz))
    have hd_cont_F : ContinuousOn (deriv F) (Icc l M) :=
      hd_cont_moll.congr fun y hy ↦ hF_d1 y (hIcc_U hy)
    obtain ⟨CdF, hCdF⟩ := IsCompact.exists_bound_of_continuousOn isCompact_Icc hd_cont_F
    have hF_bdd : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ π ω → |F (S t ω)| ≤ max CF 0 :=
      h_in_Icc.mono fun ω hω t ht ↦ (hCF _ (hω t ht)).trans (le_max_left _ _)
    have hσ_bdd : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ π ω →
        |deriv F (S t ω) * (σ * S t ω)| ≤ max CdF 0 * (|σ| * max |l| |M|) :=
      h_in_Icc.mono fun ω hω t ht ↦ by
        have hst := hω t ht
        have hS_bd : |S t ω| ≤ max |l| |M| := abs_le.mpr
          ⟨by linarith [hst.1, neg_abs_le l, le_max_left |l| |M|],
           by linarith [hst.2, le_abs_self M, le_max_right |l| |M|]⟩
        rw [abs_mul, abs_mul]
        exact mul_le_mul ((hCdF _ hst).trans (le_max_left _ _))
          (mul_le_mul_of_nonneg_left hS_bd (abs_nonneg _)) (by positivity) (by positivity)
    have hL_le : ∀ᵐ ω ∂P, ∀ s' : ℝ≥0, (s' : WithTop ℝ≥0) ≤ π ω →
        deriv F (S s' ω) * ((rTilde - δ) * S s' ω) +
          (1 / 2) * deriv (deriv F) (S s' ω) * (σ * S s' ω) ^ 2 - rTilde * F (S s' ω) ≤ η₁ :=
      h_in_Icc.mono fun ω hω s' hs' ↦ by
        have hmem := hω s' hs'
        have hU_mem := hIcc_U hmem
        have h_alg : deriv F (S s' ω) * ((rTilde - δ) * S s' ω) +
              (1 / 2) * deriv (deriv F) (S s' ω) * (σ * S s' ω) ^ 2 - rTilde * F (S s' ω) =
            gbmOperator rTilde δ σ (polyMollify g ε) (S s' ω) := by
          rw [gbmOperator_apply, hF_eq _ hU_mem, hF_d1 _ hU_mem, hF_d2 _ hU_mem]; ring
        rw [h_alg]; exact (h_op_le _ hmem).trans_eq (zero_add _)
    obtain ⟨hF_int, hIto⟩ := integral_exp_neg_mul_stoppedProcess_le hS_ito rTilde T hρ isOpen_Ioo
      hF_cd hF_meas hXU hF_bdd hσ_bdd (by positivity : 0 ≤ η₁) hL_le
    change Integrable (fun ω ↦ Real.exp (-rTilde * (((π ω).untopD 0 : ℝ≥0) : ℝ)) *
      F (S ((π ω).untopD 0) ω)) P at hF_int
    change ∫ ω, Real.exp (-rTilde * (((π ω).untopD 0 : ℝ≥0) : ℝ)) *
        F (S ((π ω).untopD 0) ω) ∂P -
      ∫ ω, F (S 0 ω) ∂P ≤ η₁ * (T : ℝ) * max 1 (Real.exp (-rTilde * (T : ℝ))) at hIto
    have h_diff_stop : ∀ᵐ ω ∂P,
        Real.exp (-rTilde * (((π ω).untopD 0 : ℝ≥0) : ℝ)) * g₀ (S ((π ω).untopD 0) ω) ≤
          Real.exp (-rTilde * (((π ω).untopD 0 : ℝ≥0) : ℝ)) * F (S ((π ω).untopD 0) ω) +
            η / 3 := by
      filter_upwards [h_in_Icc] with ω hω
      let tπ : ℝ≥0 := (π ω).untopD 0
      have hπ_le : (tπ : WithTop ℝ≥0) ≤ π ω := by
        obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp (hπ_lt ω).ne
        dsimp only [tπ]; rw [← ht, WithTop.untopD_coe]
      have hmem := hω tπ hπ_le
      have hπ_le_T : tπ ≤ T := by
        have h1 : (tπ : WithTop ℝ≥0) ≤ (T : WithTop ℝ≥0) :=
          hπ_le.trans (min_le_right _ _)
        exact WithTop.coe_le_coe.mp h1
      have hg₀_eq : g₀ (S tπ ω) = g (S tπ ω) :=
        Set.piecewise_eq_of_mem _ _ _ (hal.trans_le hmem.1).le
      have hF_eq' : F (S tπ ω) = polyMollify g ε (S tπ ω) :=
        hF_eq _ (hIcc_U hmem)
      have hg_bd := (abs_sub_le_iff.mp (h_unif_le _ hmem)).2
      have hE_bd := exp_neg_mul_le_max (α := rTilde) hπ_le_T
      have h_mul : Real.exp (-rTilde * (tπ : ℝ)) * (g (S tπ ω) - F (S tπ ω)) ≤ η / 3 := by
        have h1 : g (S tπ ω) - F (S tπ ω) ≤ η₂ := by
          rw [hF_eq']; exact hg_bd
        have h2 : Real.exp (-rTilde * (tπ : ℝ)) * (g (S tπ ω) - F (S tπ ω)) ≤ E_T * η₂ :=
          (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le).trans
            (mul_le_mul_of_nonneg_right hE_bd (by positivity))
        refine h2.trans ?_
        have hden : 0 < 3 * (E_T + 1) := by positivity
        dsimp only [η₂]; rw [mul_div_assoc', div_le_div_iff₀ hden three_pos]
        nlinarith [hE_T]
      change Real.exp (-rTilde * (tπ : ℝ)) * g₀ (S tπ ω) ≤
        Real.exp (-rTilde * (tπ : ℝ)) * F (S tπ ω) + η / 3
      rw [hg₀_eq]; linarith
    have h_int_stop := integral_mono_ae h_int_g₀ (hF_int.add (integrable_const _)) h_diff_stop
    dsimp only [Pi.add_apply] at h_int_stop
    rw [integral_add hF_int (integrable_const _), integral_const, smul_eq_mul, probReal_univ,
      one_mul] at h_int_stop
    have hF0_ae : (fun ω ↦ F (S 0 ω)) =ᵐ[P] fun _ ↦ polyMollify g ε x :=
      hS0_ae.mono fun ω h0 ↦ by dsimp only; rw [h0, hF_eq _ (hIcc_U ⟨hlx.le, hxM.le⟩)]
    have h_int_F0 : ∫ ω, F (S 0 ω) ∂P = polyMollify g ε x := by
      rw [integral_congr_ae hF0_ae, integral_const, smul_eq_mul, probReal_univ, one_mul]
    have hFx_bd : polyMollify g ε x ≤ g x + η / 3 := by
      have h1 := (abs_sub_le_iff.mp (h_unif_le x ⟨hlx.le, hxM.le⟩)).1
      have hη2 : η₂ ≤ η / 3 := by
        dsimp only [η₂]; exact div_le_div_of_nonneg_left hη.le three_pos (by linarith [hE_T])
      linarith
    have hIto1 : η₁ * (T : ℝ) * E_T ≤ η / 3 := by
      dsimp only [η₁, C_T]
      have hden : 0 < 3 * (((T : ℝ) + 1) * E_T) := by positivity
      rw [mul_assoc, div_mul_eq_mul_div, div_le_div_iff₀ hden three_pos]
      have : (T : ℝ) * E_T ≤ ((T : ℝ) + 1) * E_T := by
        nlinarith [le_trans zero_le_one hE_T]
      nlinarith
    linarith [h_int_stop, hIto, h_int_F0, hFx_bd, hIto1]
  rw [← ofReal_integral_eq_lintegral_ofReal h_int_g₀ h_nn_g₀]
  exact ENNReal.ofReal_le_ofReal h_real_le

/-- **Piecewise-`C²` discounted verification theorem**: if `g` is continuous and nonnegative on
`[a, ∞)`, `C²` away from a finite singular set `s` with only concave kinks (`dR ≤ dL`) across
`s`, bounded first and second derivatives on compact subintervals of `(a, ∞)` off `s`, and
satisfies `gbmOperator rTilde δ σ g ≤ 0` on `(a, ∞) \ s`, then for any filtered Brownian
motion `(ℱ, W, P)`, any `x > a`, and any stopping time `τ`, every nonnegative random variable
`Φ` bounded almost surely by the stopped discounted value `e^{-rTilde (τ ∧ τ_a)} g(S_{τ ∧ τ_a})`
on `{τ ∧ τ_a < ⊤}` satisfies `E[Φ] ≤ g(x)`. -/
theorem expected_discounted_stopped_le_of_piecewise_concavity
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcont : ∀ ω, Continuous (W · ω))
    {rTilde δ σ x a : ℝ} (hax : a < x) {s : Finset ℝ} {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Ici a)) (hg_nn : ∀ y ∈ Ici a, 0 ≤ g y)
    (hg_c2 : ContDiffOn ℝ 2 g (Ioi a \ (s : Set ℝ)))
    (hg_kinks : ∀ c ∈ s, c ∈ Ioi a → ∃ dL dR : ℝ,
      Tendsto (deriv g) (𝓝[<] c) (𝓝 dL) ∧ Tendsto (deriv g) (𝓝[>] c) (𝓝 dR) ∧ dR ≤ dL)
    (hg_bdd : ∀ ⦃l r : ℝ⦄, a < l → l ≤ r →
      ∃ B : ℝ, ∀ y ∈ Icc l r \ (s : Set ℝ), |deriv g y| ≤ B ∧ |deriv (deriv g) y| ≤ B)
    (hg_le : ∀ y ∈ Ioi a \ (s : Set ℝ), gbmOperator rTilde δ σ g y ≤ 0)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ)
    {Φ : Ω → ℝ} (hΦ_nn : ∀ᵐ ω ∂P, 0 ≤ Φ ω)
    (hΦ_le : ∀ᵐ ω ∂P,
      let S := geometricBrownianMotion x (rTilde - δ) σ W
      let τa : Ω → WithTop ℝ≥0 := fun ω' ↦ Function.hittingAfter (S · ω') (Iic a) 0
      Φ ω ≤ if min (τ ω) (τa ω) < ⊤ then
        Real.exp (-rTilde * (((min (τ ω) (τa ω)).untopD 0 : ℝ≥0) : ℝ)) *
          g (S ((min (τ ω) (τa ω)).untopD 0) ω)
      else 0) :
    ∫ ω, Φ ω ∂P ≤ g x := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  by_cases hΦ_int : Integrable Φ P
  · let S := geometricBrownianMotion x (rTilde - δ) σ W
    let τa : Ω → WithTop ℝ≥0 := fun ω ↦ Function.hittingAfter (S · ω) (Iic a) 0
    have hS_sad : StronglyAdapted ℱ S :=
      (hW.adapted.stronglyAdapted_geometricBrownianMotion x (rTilde - δ) σ).adapted.stronglyAdapted
    have hS_cont : ∀ ω, Continuous (S · ω) := fun ω ↦ by
      simp_rw [S, geometricBrownianMotion_def]
      exact continuous_const.mul (Real.continuous_exp.comp
        ((continuous_const.mul NNReal.continuous_coe).add (continuous_const.mul (hcont ω))))
    have hS_prog : IsStronglyProgressive ℱ S := hS_sad.isStronglyProgressive_of_continuous hS_cont
    have hτa : IsStoppingTime ℱ τa :=
      hS_sad.adapted.isStoppingTime_hittingAfter_of_isClosed hS_cont isClosed_Iic 0
    have hS0_ae : ∀ᵐ ω ∂P, S 0 ω = x := by
      filter_upwards [hW.toIsPreBrownianReal.eval_zero_ae_eq_zero] with ω h0
      simp [S, geometricBrownianMotion_def, h0]
    let g₀ : ℝ → ℝ := (Ici a).piecewise g 0
    have hg₀_meas : Measurable g₀ :=
      hg_cont.measurable_piecewise continuousOn_const isClosed_Ici.measurableSet
    let l : ℕ → ℝ := fun m ↦ a + (x - a) / ((m : ℝ) + 2)
    have hl_gt : ∀ m : ℕ, a < l m := fun m ↦ by
      have : 0 < (x - a) / ((m : ℝ) + 2) := div_pos (by linarith) (by positivity)
      dsimp [l]; linarith
    have hl_lt : ∀ m : ℕ, l m < x := fun m ↦ by
      have h1 : (x - a) / ((m : ℝ) + 2) < x - a := by
        rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (m : ℝ) + 2)]
        nlinarith
      dsimp [l]; linarith
    have hl_anti : Antitone l := fun m₁ m₂ hm ↦ by dsimp [l]; gcongr
    have hl_tend : Tendsto l atTop (𝓝 a) := by
      have hlim : Tendsto (fun m : ℕ ↦ (x - a) / ((m : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using tendsto_const_nhds.add hlim
    let G : ℕ → Ω → ℝ≥0∞ := fun m ω ↦
      let π := min (τ ω) (Function.hittingAfter (S · ω) (Iic (l m)) 0)
      ENNReal.ofReal (if π < ⊤ then
        Real.exp (-rTilde * ((π.untopD 0 : ℝ≥0) : ℝ)) * g₀ (S (π.untopD 0) ω) else 0)
    have hG_meas : ∀ m : ℕ, AEMeasurable (G m) P := fun m ↦ by
      have hπm : IsStoppingTime ℱ (min τ fun ω ↦ Function.hittingAfter (S · ω) (Iic (l m)) 0) :=
        hτ.min (hS_sad.adapted.isStoppingTime_hittingAfter_of_isClosed hS_cont isClosed_Iic 0)
      exact (measurable_discounted_stopped hS_prog hπm hg₀_meas rTilde).ennreal_ofReal.aemeasurable
    have hG_le : ∀ m : ℕ, ∫⁻ ω, G m ω ∂P ≤ ENNReal.ofReal (g x) := fun m ↦ by
      let M : ℕ → ℝ := fun n ↦ x + (n : ℝ) + 1
      let f : ℕ → Ω → ℝ≥0∞ := fun n ω ↦
        let π := min (min (τ ω) (Function.hittingAfter (S · ω) (Iic (l m)) 0))
          (min (Function.hittingAfter (S · ω) (Ici (M n)) 0) ((n : ℝ≥0) : WithTop ℝ≥0))
        ENNReal.ofReal (Real.exp (-rTilde * ((π.untopD 0 : ℝ≥0) : ℝ)) * g₀ (S (π.untopD 0) ω))
      have hf_all := fun n : ℕ ↦ lintegral_discounted_stopped_le hW hcont (hl_gt m) (hl_lt m)
        (by dsimp [M]; linarith : x < M n) (n : ℝ≥0) hg_cont hg_nn hg_c2 hg_kinks hg_bdd hg_le hτ
      have h_pt : ∀ᵐ ω ∂P, G m ω ≤ liminf (fun n ↦ f n ω) atTop := by
        filter_upwards [hS0_ae] with ω hS0
        dsimp only [G]
        split_ifs with hfin
        · obtain ⟨t₀, ht₀⟩ := WithTop.ne_top_iff_exists.mp hfin.ne
          obtain ⟨Bω, hBω⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := t₀)).bddAbove_image
            (hS_cont ω).continuousOn
          obtain ⟨N₁, hN₁⟩ := exists_nat_ge t₀
          obtain ⟨N₂, hN₂⟩ := exists_nat_ge (Bω - x)
          refine le_liminf_of_le (isBoundedUnder_of ⟨⊤, fun _ ↦ le_top⟩).isCoboundedUnder_ge (by
            rw [eventually_atTop]
            refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
            have hn1 : t₀ ≤ (n : ℝ≥0) := hN₁.trans (Nat.cast_le.mpr (le_trans (le_max_left _ _) hn))
            have hn2 : Bω < M n := by
              have hN₂' : Bω - x ≤ (n : ℝ) :=
                hN₂.trans (Nat.cast_le.mpr (le_trans (le_max_right _ _) hn))
              dsimp [M]; linarith
            have hnotM : ¬ (Function.hittingAfter (S · ω) (Ici (M n)) 0 ≤ (t₀ : WithTop ℝ≥0)) := by
              rw [isClosed_Ici.hittingAfter_le_iff_of_isRightContinuous
                (hS_cont ω).isRightContinuous]
              rintro ⟨u, hu, huM⟩
              have hub := hBω ⟨u, hu, rfl⟩
              linarith [mem_Ici.mp huM]
            have htM : (t₀ : WithTop ℝ≥0) < Function.hittingAfter (S · ω) (Ici (M n)) 0 :=
              not_le.mp hnotM
            have hmin_eq : min (min (τ ω) (Function.hittingAfter (S · ω) (Iic (l m)) 0))
                (min (Function.hittingAfter (S · ω) (Ici (M n)) 0) ((n : ℝ≥0) : WithTop ℝ≥0)) =
                (t₀ : WithTop ℝ≥0) := by
              rw [← ht₀]
              exact min_eq_left (le_min (ht₀ ▸ htM.le) (ht₀ ▸ WithTop.coe_le_coe.mpr hn1))
            dsimp only [f]
            rw [hmin_eq, ht₀])
        · simp
      calc ∫⁻ ω, G m ω ∂P ≤ ∫⁻ ω, liminf (fun n ↦ f n ω) atTop ∂P := lintegral_mono_ae h_pt
        _ ≤ liminf (fun n ↦ ∫⁻ ω, f n ω ∂P) atTop :=
            lintegral_liminf_le' fun n ↦ (hf_all n).1
        _ ≤ ENNReal.ofReal (g x) :=
            liminf_le_of_frequently_le (Eventually.of_forall fun n ↦ (hf_all n).2).frequently
              (isBoundedUnder_of ⟨0, fun _ ↦ bot_le⟩)
    let target : Ω → ℝ≥0∞ := fun ω ↦
      let π := min (τ ω) (τa ω)
      ENNReal.ofReal (if π < ⊤ then
        Real.exp (-rTilde * ((π.untopD 0 : ℝ≥0) : ℝ)) * g₀ (S (π.untopD 0) ω) else 0)
    have h_pt2 : ∀ᵐ ω ∂P, target ω ≤ liminf (fun m ↦ G m ω) atTop := by
      filter_upwards [hS0_ae] with ω hS0
      dsimp only [target]
      split_ifs with hfin
      · by_cases hlt : τ ω < τa ω
        · have hτ_fin : τ ω < ⊤ := hlt.trans_le le_top
          obtain ⟨t₀, ht₀⟩ := WithTop.ne_top_iff_exists.mp hτ_fin.ne
          have h_pos_on : ∀ u ∈ Icc (0 : ℝ≥0) t₀, a < S u ω := fun u hu ↦ by
            by_contra hle
            have hhit : τa ω ≤ (u : WithTop ℝ≥0) :=
              Function.hittingAfter_le_of_mem hu.1 (not_lt.mp hle)
            exact (hhit.trans (WithTop.coe_le_coe.mpr hu.2)).not_gt (ht₀ ▸ hlt)
          obtain ⟨u₀, hu₀, hmin⟩ := isCompact_Icc.exists_isMinOn
            ⟨0, le_rfl, bot_le⟩ (hS_cont ω).continuousOn
          have ha_lt : a < S u₀ ω := h_pos_on u₀ hu₀
          have h_ev : ∀ᶠ m in atTop, l m < S u₀ ω :=
            hl_tend.eventually (Iio_mem_nhds ha_lt)
          refine le_liminf_of_le (isBoundedUnder_of ⟨⊤, fun _ ↦ le_top⟩).isCoboundedUnder_ge
            (h_ev.mono fun m hm ↦ ?_)
          have hnot_l : ¬ (Function.hittingAfter (S · ω) (Iic (l m)) 0 ≤ (t₀ : WithTop ℝ≥0)) := by
            rw [isClosed_Iic.hittingAfter_le_iff_of_isRightContinuous (hS_cont ω).isRightContinuous]
            rintro ⟨u, hu, hul⟩
            exact (hmin hu).not_gt (hul.trans_lt hm)
          have hmin_eq : min (τ ω) (Function.hittingAfter (S · ω) (Iic (l m)) 0) =
              min (τ ω) (τa ω) := by
            rw [min_eq_left hlt.le, min_eq_left (ht₀ ▸ (not_le.mp hnot_l).le)]
          dsimp only [G]; rw [hmin_eq, ite_eq_left_iff.mpr fun h ↦ absurd hfin h]
        · have hle : τa ω ≤ τ ω := not_lt.mp hlt
          have hτa_fin : τa ω < ⊤ := by rwa [min_eq_right hle] at hfin
          let t_a : ℝ≥0 := (τa ω).untopD 0
          let τl : ℕ → WithTop ℝ≥0 := fun m ↦ Function.hittingAfter (S · ω) (Iic (l m)) 0
          have ht_a_coe : (t_a : WithTop ℝ≥0) = τa ω := by
            obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp hτa_fin.ne
            dsimp only [t_a]; rw [← ht, WithTop.untopD_coe]
          have hτl_le_τa : ∀ m : ℕ, τl m ≤ τa ω := fun m ↦ by
            rcases eq_or_ne (τa ω) ⊤ with htop | hne
            · rw [htop]; exact le_top
            · obtain ⟨t, ht, _, hSt⟩ := isClosed_Iic.exists_hittingAfter_eq_of_isRightContinuous
                (hS_cont ω).isRightContinuous hne
              dsimp only [τl, τa]; rw [ht]
              exact Function.hittingAfter_le_of_mem bot_le (hSt.trans (hl_gt m).le)
          have hτl_mono : Monotone fun m ↦ (τl m).untopD 0 := fun m₁ m₂ hm ↦ by
            have h1 : τl m₁ ≤ τl m₂ := by
              have hfin2 : τl m₂ ≠ ⊤ := ((hτl_le_τa m₂).trans_lt hτa_fin).ne
              obtain ⟨t, ht, _, hSt⟩ := isClosed_Iic.exists_hittingAfter_eq_of_isRightContinuous
                (hS_cont ω).isRightContinuous hfin2
              dsimp only [τl]; rw [ht]
              exact Function.hittingAfter_le_of_mem bot_le (hSt.trans (hl_anti hm))
            have hfin2 : τl m₂ < ⊤ := (hτl_le_τa m₂).trans_lt hτa_fin
            have hfin1 : τl m₁ < ⊤ := h1.trans_lt hfin2
            obtain ⟨t₁, ht₁⟩ := WithTop.ne_top_iff_exists.mp hfin1.ne
            obtain ⟨t₂, ht₂⟩ := WithTop.ne_top_iff_exists.mp hfin2.ne
            rw [← ht₁, ← ht₂, WithTop.coe_le_coe] at h1
            dsimp only
            rw [← ht₁, ← ht₂]; exact h1
          have hτl_ub : ∀ m : ℕ, (τl m).untopD 0 ≤ t_a := fun m ↦ by
            have hle_m := (hτl_le_τa m).trans_eq ht_a_coe.symm
            obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp ((hτl_le_τa m).trans_lt hτa_fin).ne
            rw [← ht, WithTop.coe_le_coe] at hle_m
            rw [← ht]; exact hle_m
          have h_tend_t : Tendsto (fun m ↦ (τl m).untopD 0) atTop (𝓝 t_a) := by
            obtain ⟨t_star, h_star⟩ := (tendsto_atTop_of_monotone hτl_mono).resolve_left
                fun htop ↦ by
              obtain ⟨m, hm⟩ := (tendsto_atTop.mp htop (t_a + 1)).exists
              exact (hτl_ub m).not_gt ((lt_add_of_pos_right t_a zero_lt_one).trans_le hm)
            have h_star_le : t_star ≤ t_a := le_of_tendsto h_star (.of_forall hτl_ub)
            have hS_star : S t_star ω = a := by
              have hS_tend : Tendsto (fun m ↦ S ((τl m).untopD 0) ω)
                  atTop (𝓝 (S t_star ω)) := ((hS_cont ω).tendsto t_star).comp h_star
              have h_ge_a : ∀ m : ℕ, a ≤ S ((τl m).untopD 0) ω := fun m ↦
                (hS_cont ω).ge_of_le_hittingAfter_Iic zero_le (by linarith)
                  ((WithTop.coe_le_coe.mpr (hτl_ub m)).trans_eq ht_a_coe)
              have h_le_l : ∀ m : ℕ, S ((τl m).untopD 0) ω ≤ l m := fun m ↦ by
                have hne := ((hτl_le_τa m).trans_lt hτa_fin).ne
                obtain ⟨t, ht, _, hSt⟩ := isClosed_Iic.exists_hittingAfter_eq_of_isRightContinuous
                  (hS_cont ω).isRightContinuous hne
                dsimp only [τl]; rw [ht]; exact hSt
              exact tendsto_nhds_unique hS_tend (tendsto_of_tendsto_of_tendsto_of_le_of_le
                tendsto_const_nhds hl_tend h_ge_a h_le_l)
            have hta_le_star : t_a ≤ t_star := by
              have hhit : τa ω ≤ (t_star : WithTop ℝ≥0) :=
                Function.hittingAfter_le_of_mem bot_le (show S t_star ω ≤ a by linarith)
              exact WithTop.coe_le_coe.mp (ht_a_coe.symm ▸ hhit)
            rwa [← le_antisymm h_star_le hta_le_star]
          have hS_tend : Tendsto (fun m ↦ S ((τl m).untopD 0) ω)
              atTop (𝓝 (S t_a ω)) := ((hS_cont ω).tendsto t_a).comp h_tend_t
          have hSa_mem : S t_a ω ∈ Ici a :=
            (hS_cont ω).ge_of_le_hittingAfter_Iic zero_le (by linarith) ht_a_coe.le
          have hg_tend : Tendsto (fun m ↦ g₀ (S ((τl m).untopD 0) ω))
              atTop (𝓝 (g₀ (S t_a ω))) := by
            have heq : ∀ m : ℕ, g₀ (S ((τl m).untopD 0) ω) =
                g (S ((τl m).untopD 0) ω) := fun m ↦
              Set.piecewise_eq_of_mem _ _ _ ((hS_cont ω).ge_of_le_hittingAfter_Iic zero_le
                (by linarith) ((WithTop.coe_le_coe.mpr (hτl_ub m)).trans_eq ht_a_coe))
            simp_rw [heq]
            dsimp only [g₀]
            rw [Set.piecewise_eq_of_mem _ _ _ hSa_mem]
            exact (hg_cont.continuousWithinAt hSa_mem).tendsto.comp
              (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hS_tend (.of_forall fun m ↦
                (hS_cont ω).ge_of_le_hittingAfter_Iic zero_le (by linarith)
                  ((WithTop.coe_le_coe.mpr (hτl_ub m)).trans_eq ht_a_coe)))
          have hexp_tend : Tendsto (fun m ↦ Real.exp
              (-rTilde * (((τl m).untopD 0 : ℝ≥0) : ℝ)))
              atTop (𝓝 (Real.exp (-rTilde * (t_a : ℝ)))) :=
            (Real.continuous_exp.tendsto _).comp (tendsto_const_nhds.mul
              ((NNReal.continuous_coe.tendsto _).comp h_tend_t))
          have hG_eq : ∀ m : ℕ, G m ω = ENNReal.ofReal
              (Real.exp (-rTilde * (((τl m).untopD 0 : ℝ≥0) : ℝ)) *
                g₀ (S ((τl m).untopD 0) ω)) := fun m ↦ by
            have hmin_eq : min (τ ω) (τl m) = τl m :=
              min_eq_right ((hτl_le_τa m).trans hle)
            dsimp only [G]
            change ENNReal.ofReal (if min (τ ω) (τl m) < ⊤ then
              Real.exp (-rTilde * (((min (τ ω) (τl m)).untopD 0 : ℝ≥0) : ℝ)) *
                g₀ (S ((min (τ ω) (τl m)).untopD 0) ω) else 0) = _
            rw [hmin_eq, ite_eq_left_iff.mpr fun h ↦ absurd ((hτl_le_τa m).trans_lt hτa_fin) h]
          have hG_tend : Tendsto (fun m ↦ G m ω) atTop (𝓝 (ENNReal.ofReal
              (Real.exp (-rTilde * (t_a : ℝ)) * g₀ (S t_a ω)))) := by
            simp_rw [hG_eq]
            exact (ENNReal.continuous_ofReal.tendsto _).comp (hexp_tend.mul hg_tend)
          have h_tgt : ENNReal.ofReal (Real.exp (-rTilde * (((min (τ ω) (τa ω)).untopD 0 :
              ℝ≥0) : ℝ)) * g₀ (S ((min (τ ω) (τa ω)).untopD 0) ω)) =
              ENNReal.ofReal (Real.exp (-rTilde * (t_a : ℝ)) * g₀ (S t_a ω)) := by
            rw [min_eq_right hle]
          rw [h_tgt, ← hG_tend.liminf_eq]
      · simp
    have hΦ_le_tgt : ∀ᵐ ω ∂P, ENNReal.ofReal (Φ ω) ≤ target ω := by
      filter_upwards [hΦ_le, hS0_ae] with ω hle hS0
      dsimp only [target]
      refine ENNReal.ofReal_le_ofReal ?_
      split_ifs with hfin
      · obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp hfin.ne
        have ht_le_τa : (t : WithTop ℝ≥0) ≤ τa ω := ht ▸ min_le_right _ _
        have hS_mem : S ((min (τ ω) (τa ω)).untopD 0) ω ∈ Ici a := by
          rw [← ht, WithTop.untopD_coe]
          exact (hS_cont ω).ge_of_le_hittingAfter_Iic zero_le (by linarith) ht_le_τa
        dsimp only [g₀]
        rw [Set.piecewise_eq_of_mem _ _ _ hS_mem]
        simpa [S, τa, hfin] using hle
      · simpa [S, τa, hfin] using hle
    have h_int_le : ENNReal.ofReal (∫ ω, Φ ω ∂P) ≤ ENNReal.ofReal (g x) := calc
      ENNReal.ofReal (∫ ω, Φ ω ∂P) = ∫⁻ ω, ENNReal.ofReal (Φ ω) ∂P :=
        ofReal_integral_eq_lintegral_ofReal hΦ_int hΦ_nn
      _ ≤ ∫⁻ ω, target ω ∂P := lintegral_mono_ae hΦ_le_tgt
      _ ≤ ∫⁻ ω, liminf (fun m ↦ G m ω) atTop ∂P := lintegral_mono_ae h_pt2
      _ ≤ liminf (fun m ↦ ∫⁻ ω, G m ω ∂P) atTop := lintegral_liminf_le' hG_meas
      _ ≤ ENNReal.ofReal (g x) :=
          liminf_le_of_frequently_le (Eventually.of_forall hG_le).frequently
            (isBoundedUnder_of ⟨0, fun _ ↦ bot_le⟩)
    exact (ENNReal.ofReal_le_ofReal_iff (hg_nn x hax.le)).mp h_int_le
  · rw [integral_undef hΦ_int]; exact hg_nn x hax.le

/-- **Wiener-space witness** for `expected_discounted_stopped_le_of_piecewise_concavity` on
`(ℕ → C(unitInterval, ℝ), stdWienerInfinitePi)` with `g(y) = min (y - 1) 1` (concave kink at `2`),
`x = 2`, `rTilde = 1`, `δ = 1`, `σ = 1`, `a = 1`, and
`τ ω = Function.hittingAfter (S · ω) (Ici 3) 0`. -/
theorem exists_expected_discounted_stopped_le_witness :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (_ : @IsProbabilityMeasure Ω mΩ P) (ℱ : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ),
      Nontrivial Ω ∧ IsFilteredPreBrownianReal ℱ W P ∧
      let g : ℝ → ℝ := fun y ↦ if y ≤ 2 then y - 1 else 1
      let S : ℝ≥0 → Ω → ℝ := geometricBrownianMotion 2 0 1 W
      let τ : Ω → WithTop ℝ≥0 := fun ω ↦ Function.hittingAfter (S · ω) (Ici 3) 0
      let τa : Ω → WithTop ℝ≥0 := fun ω ↦ Function.hittingAfter (S · ω) (Iic 1) 0
      IsStoppingTime ℱ τ ∧
      ∫ ω, (if min (τ ω) (τa ω) < ⊤ then
        Real.exp (-(((min (τ ω) (τa ω)).untopD 0 : ℝ≥0) : ℝ)) *
          g (S ((min (τ ω) (τa ω)).untopD 0) ω) else 0) ∂P ≤ g 2 := by
  have hm : ∀ t, StronglyMeasurable (gluedWienerProcess t) :=
    fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable
  let ℱ := Filtration.natural gluedWienerProcess hm
  have hW : IsFilteredPreBrownianReal ℱ gluedWienerProcess stdWienerInfinitePi :=
    isPreBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_natural hm
  have hcW := continuous_gluedWienerProcess
  let g : ℝ → ℝ := fun y ↦ if y ≤ 2 then y - 1 else 1
  have hg_cont : ContinuousOn g (Ici 1) := by
    have h1 : ContinuousOn g (Iic 2) :=
      ((continuous_id.sub continuous_const : Continuous fun y : ℝ ↦ y - 1).continuousOn).congr
        fun y hy ↦ by
          dsimp [g]; exact ite_eq_left_iff.mpr fun hn ↦ absurd (mem_Iic.mp hy) hn
    have h2 : ContinuousOn g (Ici 2) := (continuousOn_const (c := (1 : ℝ))).congr fun y hy ↦ by
      dsimp [g]
      rcases eq_or_lt_of_le (mem_Ici.mp hy) with rfl | h2y
      · simp; norm_num
      · exact ite_eq_right_iff.mpr fun hle ↦ absurd hle h2y.not_ge
    exact (Iic_union_Ici (a := (2 : ℝ)) ▸
      h1.union_of_isClosed h2 isClosed_Iic isClosed_Ici).mono (subset_univ _)
  have hg_nn : ∀ y ∈ Ici (1 : ℝ), 0 ≤ g y := fun y hy ↦ by
    dsimp [g]; split_ifs with h
    · linarith [hy.out]
    · positivity
  have hg_c2 : ContDiffOn ℝ 2 g (Ioi 1 \ ({2} : Finset ℝ)) :=
    contDiffOn_of_locally_contDiffOn fun y hy ↦ by
      have hy2 : y ≠ 2 := by simpa using hy.2
      rcases lt_or_gt_of_ne hy2 with hlt | hgt
      · exact ⟨Iio 2, isOpen_Iio, hlt, (contDiffOn_id.sub contDiffOn_const).congr
          fun z hz ↦ ite_eq_left_iff.mpr fun hn ↦ absurd hz.2.le hn⟩
      · exact ⟨Ioi 2, isOpen_Ioi, hgt, contDiffOn_const.congr
          fun z hz ↦ ite_eq_right_iff.mpr fun hle ↦ absurd hle hz.2.not_ge⟩
  have hg_d1_lt : ∀ y < (2 : ℝ), deriv g y = 1 := fun y hy ↦ by
    have hev : g =ᶠ[𝓝 y] fun z ↦ z - 1 :=
      eventually_of_mem (Iio_mem_nhds hy) fun z (hz : z < 2) ↦
        ite_eq_left_iff.mpr fun hn ↦ absurd hz.le hn
    rw [hev.deriv_eq]; exact ((hasDerivAt_id y).sub_const 1).deriv
  have hg_d1_gt : ∀ (y : ℝ), 2 < y → deriv g y = 0 := fun y hy ↦ by
    have hev : g =ᶠ[𝓝 y] fun _ ↦ (1 : ℝ) :=
      eventually_of_mem (Ioi_mem_nhds hy) fun z (hz : 2 < z) ↦
        ite_eq_right_iff.mpr fun hle ↦ absurd hle hz.not_ge
    rw [hev.deriv_eq]; exact deriv_const y 1
  have hg_kinks : ∀ c ∈ ({2} : Finset ℝ), c ∈ Ioi (1 : ℝ) → ∃ dL dR : ℝ,
      Tendsto (deriv g) (𝓝[<] c) (𝓝 dL) ∧ Tendsto (deriv g) (𝓝[>] c) (𝓝 dR) ∧ dR ≤ dL := by
    intro c hc _; rw [Finset.mem_singleton] at hc; subst hc
    refine ⟨1, 0, tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun y hy ↦
      (hg_d1_lt y hy).symm), tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun y hy ↦
      (hg_d1_gt y hy).symm), zero_le_one⟩
  have hg_bdd : ∀ ⦃l r : ℝ⦄, 1 < l → l ≤ r →
      ∃ B : ℝ, ∀ y ∈ Icc l r \ (({2} : Finset ℝ) : Set ℝ),
        |deriv g y| ≤ B ∧ |deriv (deriv g) y| ≤ B := fun l r _ _ ↦ by
    refine ⟨1, fun y hy ↦ ?_⟩
    have hy2 : y ≠ 2 := by simpa using hy.2
    rcases lt_or_gt_of_ne hy2 with hlt | hgt
    · have hev : deriv g =ᶠ[𝓝 y] fun _ ↦ (1 : ℝ) := eventually_of_mem (Iio_mem_nhds hlt) hg_d1_lt
      rw [hg_d1_lt y hlt, hev.deriv_eq, deriv_const]; norm_num
    · have hev : deriv g =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) := eventually_of_mem (Ioi_mem_nhds hgt) hg_d1_gt
      rw [hg_d1_gt y hgt, hev.deriv_eq, deriv_const]; norm_num
  have hg_le : ∀ y ∈ Ioi (1 : ℝ) \ (({2} : Finset ℝ) : Set ℝ), gbmOperator 1 1 1 g y ≤ 0 := by
    intro y hy
    have hy2 : y ≠ 2 := by simpa using hy.2
    rw [gbmOperator_apply, sub_self, zero_mul, zero_mul, add_zero, one_mul]
    rcases lt_or_gt_of_ne hy2 with hlt | hgt
    · have hev : deriv g =ᶠ[𝓝 y] fun _ ↦ (1 : ℝ) := eventually_of_mem (Iio_mem_nhds hlt) hg_d1_lt
      rw [hev.deriv_eq, deriv_const]; dsimp [g]
      rw [ite_eq_left_iff.mpr fun hn ↦ absurd hlt.le hn]
      linarith [hy.1.out]
    · have hev : deriv g =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) := eventually_of_mem (Ioi_mem_nhds hgt) hg_d1_gt
      rw [hev.deriv_eq, deriv_const]; dsimp [g]
      rw [ite_eq_right_iff.mpr fun hle ↦ absurd hle hgt.not_ge]; norm_num
  let S := geometricBrownianMotion 2 0 1 gluedWienerProcess
  have hS_ad : Adapted ℱ S := (hW.adapted.stronglyAdapted_geometricBrownianMotion 2 0 1).adapted
  have hS_cont : ∀ ω, Continuous (S · ω) := fun ω ↦ by
    simp_rw [S, geometricBrownianMotion_def]
    exact continuous_const.mul (Real.continuous_exp.comp
      ((continuous_const.mul NNReal.continuous_coe).add (continuous_const.mul (hcW ω))))
  let τ : (ℕ → C(unitInterval, ℝ)) → WithTop ℝ≥0 :=
    fun ω ↦ Function.hittingAfter (S · ω) (Ici 3) 0
  let τa : (ℕ → C(unitInterval, ℝ)) → WithTop ℝ≥0 :=
    fun ω ↦ Function.hittingAfter (S · ω) (Iic 1) 0
  have hτ : IsStoppingTime ℱ τ :=
    hS_ad.isStoppingTime_hittingAfter_of_isClosed hS_cont isClosed_Ici 0
  have hΦ_nn : ∀ᵐ ω ∂stdWienerInfinitePi, 0 ≤ if min (τ ω) (τa ω) < ⊤ then
      Real.exp (-(((min (τ ω) (τa ω)).untopD 0 : ℝ≥0) : ℝ)) *
        g (S ((min (τ ω) (τa ω)).untopD 0) ω) else 0 := by
    filter_upwards [hW.toIsPreBrownianReal.eval_zero_ae_eq_zero] with ω h0
    split_ifs with hfin
    · obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp hfin.ne
      have hS0 : S 0 ω = 2 := by simp [S, geometricBrownianMotion_def, h0]
      have hge1 : 1 ≤ S ((min (τ ω) (τa ω)).untopD 0) ω := by
        rw [← ht, WithTop.untopD_coe]
        exact (hS_cont ω).ge_of_le_hittingAfter_Iic zero_le (by linarith)
          (ht ▸ min_le_right _ _)
      exact mul_nonneg (Real.exp_pos _).le (hg_nn _ hge1)
    · exact le_rfl
  have h_ver := expected_discounted_stopped_le_of_piecewise_concavity hW hcW
    (rTilde := 1) (δ := 1) (σ := 1) (x := 2) (a := 1) (by norm_num)
    hg_cont hg_nn hg_c2 hg_kinks hg_bdd hg_le hτ hΦ_nn
    (.of_forall fun ω ↦ by simp only [sub_self, neg_one_mul]; exact le_rfl)
  refine ⟨ℕ → C(unitInterval, ℝ), inferInstance, stdWienerInfinitePi, inferInstance, ℱ,
    gluedWienerProcess, ⟨0, fun _ ↦ ContinuousMap.const unitInterval 1,
      fun h ↦ zero_ne_one (congrArg (fun f : ℕ → C(unitInterval, ℝ) ↦ f 0 0) h)⟩,
    hW, hτ, ?_⟩
  simpa only [sub_self, one_mul] using h_ver

end ProbabilityTheory

end
end
