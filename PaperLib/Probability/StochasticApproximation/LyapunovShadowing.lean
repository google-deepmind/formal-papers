module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Normed.Module.FiniteDimension

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Open-Neighborhood C¹ Lyapunov Descent, Sublevel Stability, and Shadowing

Uniform $C^1$ Lyapunov step descent on compact subsets of an open domain, Andrieu–Moulines–Priouret
sublevel-set invariance under bounded cumulative weighted noise, and asymptotic trajectory shadowing
with one-step Lyapunov descent outside a neighborhood of the target set.

## Main declarations

* `ProbabilityTheory.closedSet_descent_of_contDiffOn_open`: uniform $C^1$ step descent on compact
  subsets of an open domain `U` where `fderiv ℝ V x (f x) < -δ`.
* `ProbabilityTheory.sublevel_invariance_of_contDiffOn_open`: Andrieu–Moulines–Priouret sublevel
  invariance under small step sizes and bounded cumulative weighted noise.
* `ProbabilityTheory.shadowing_descent_of_contDiffOn_open`: Andrieu–Moulines–Priouret asymptotic
  shadowing sequence `xhat` tracking `x` with one-step Lyapunov descent outside `N_nbhd`.

## References

* Ashwin Verma, Soheil Mohajer, Behrouz Touri, *Multi-Agent Fact Checking*, arXiv:2503.02116
  (2025) (source licensed under CC BY 4.0).
-/

open Filter Finset Set
open scoped Topology

namespace ProbabilityTheory

section Helpers

private lemma exists_norm_le_on_compact {E F : Type*} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup F] {K : Set E} (hK : IsCompact K) {g : E → F}
    (hg : ContinuousOn g K) : ∃ M ≥ (1 : ℝ), ∀ x ∈ K, ‖g x‖ ≤ M := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨1, le_rfl, fun _ hx ↦ False.elim hx⟩
  · obtain ⟨x₀, _, hx₀⟩ := hK.exists_isMaxOn hKne hg.norm
    exact ⟨max 1 ‖g x₀‖, le_max_left _ _, fun x hx ↦ (hx₀ hx).trans (le_max_right _ _)⟩

private lemma exists_compact_cthickening_subset_open {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {K U : Set E}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ r > (0 : ℝ), IsCompact (Metric.cthickening r K) ∧ Metric.cthickening r K ⊆ U := by
  obtain ⟨r₁, hr₁, hsub⟩ := hK.exists_cthickening_subset_open hU hKU
  obtain ⟨r₂, hr₂, hcomp⟩ := hK.exists_isCompact_cthickening
  exact ⟨min r₁ r₂, lt_min hr₁ hr₂, hcomp.of_isClosed_subset Metric.isClosed_cthickening
    (Metric.cthickening_mono (min_le_right _ _) K),
    (Metric.cthickening_mono (min_le_left _ _) K).trans hsub⟩

private lemma mem_cthickening_of_dist_le {E : Type*} [PseudoMetricSpace E]
    {K : Set E} {x y : E} {r : ℝ} (hx : x ∈ K) (hdist : dist y x ≤ r) :
    y ∈ Metric.cthickening r K :=
  Metric.mem_cthickening_iff.mpr ((Metric.infEDist_le_edist_of_mem hx).trans
    (by rw [edist_dist]; exact ENNReal.ofReal_le_ofReal hdist))

private lemma exists_mem_dist_le_of_mem_cthickening {E : Type*} [PseudoMetricSpace E]
    {s : Set E} (hs : IsCompact s) (hne : s.Nonempty) {z : E} {r : ℝ} (hr : 0 ≤ r)
    (hz : z ∈ Metric.cthickening r s) : ∃ x ∈ s, dist z x ≤ r := by
  obtain ⟨x, hx, hinf⟩ := hs.exists_infEDist_eq_edist hne z
  refine ⟨x, hx, (ENNReal.ofReal_le_ofReal_iff hr).mp ?_⟩
  rw [← edist_dist, ← hinf]; exact Metric.mem_cthickening_iff.mp hz

private lemma step_radius_sum_le {r r_V M_f δ₀ lam₀ : ℝ}
    (hMf : 0 < M_f) (hδ : δ₀ ≤ min (r / 8) (r_V / 8))
    (hlam : lam₀ ≤ min (r / (4 * M_f)) (r_V / (4 * M_f))) :
    lam₀ * M_f + 2 * δ₀ ≤ min (r / 2) (r_V / 2) := by
  have h1 : lam₀ * M_f ≤ min (r / 4) (r_V / 4) := by
    refine (mul_le_mul_of_nonneg_right hlam hMf.le).trans_eq ?_
    rw [min_mul_of_nonneg _ _ hMf.le]
    congr 1 <;> rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hMf.ne']
  have h2 : 2 * δ₀ ≤ min (r / 4) (r_V / 4) := by
    refine (mul_le_mul_of_nonneg_left hδ zero_le_two).trans_eq ?_
    rw [mul_min_of_nonneg _ _ zero_le_two]; congr 1 <;> ring
  rcases le_total r r_V with hrr | hrr
  · rw [min_eq_left (by linarith : r / 4 ≤ r_V / 4)] at h1 h2
    rw [min_eq_left (by linarith : r / 2 ≤ r_V / 2)]; linarith
  · rw [min_eq_right (by linarith : r_V / 4 ≤ r / 4)] at h1 h2
    rw [min_eq_right (by linarith : r_V / 2 ≤ r / 2)]; linarith

end Helpers

section OpenLyapunovShadowing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Uniform $C^1$ Lyapunov step descent on compact subsets of an open set**: if `U : Set E` is
open, `f` is continuous on `U`, `V` is $C^1$ on `U`, `K ⊆ U` is compact, and
`fderiv ℝ V x (f x) < -δ` on `K`, then there exist `lam > 0` and `β > 0` such that
`x + ρ • (f x + ζ) ∈ U` and `V (x + ρ • (f x + ζ)) ≤ V x - ρ * δ` whenever `ρ ∈ [0, lam]`,
`‖ζ‖ ≤ β`, and `x ∈ K`. -/
public theorem closedSet_descent_of_contDiffOn_open
    {U : Set E} (hU : IsOpen U) {f : E → E} (hf : ContinuousOn f U)
    {V : E → ℝ} (hV : ContDiffOn ℝ 1 V U) {K : Set E} (hK : IsCompact K) (hKU : K ⊆ U)
    {δ : ℝ} (hV_neg : ∀ x ∈ K, fderiv ℝ V x (f x) < -δ) :
    ∃ lam > 0, ∃ β > 0, ∀ ρ ∈ Set.Icc 0 lam, ∀ ζ : E, ‖ζ‖ ≤ β →
      ∀ x ∈ K, x + ρ • (f x + ζ) ∈ U ∧ V (x + ρ • (f x + ζ)) ≤ V x - ρ * δ := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨1, one_pos, 1, one_pos, fun _ _ _ _ _ hx ↦ False.elim hx⟩
  · have hVf : ContinuousOn (fderiv ℝ V) U := hV.continuousOn_fderiv_of_isOpen hU le_rfl
    obtain ⟨x_max, hx_max, hmax⟩ := hK.exists_isMaxOn hKne ((hVf.clm_apply hf).mono hKU)
    let δ₁ : ℝ := -fderiv ℝ V x_max (f x_max); let η : ℝ := (δ₁ - δ) / 2
    have hη_pos : 0 < η := by
      have h1 : fderiv ℝ V x_max (f x_max) < -δ := hV_neg x_max hx_max
      have : η = (-fderiv ℝ V x_max (f x_max) - δ) / 2 := rfl; linarith
    obtain ⟨r, hr_pos, hK₁_comp, hK₁_sub⟩ := exists_compact_cthickening_subset_open hK hU hKU
    let K₁ : Set E := Metric.cthickening r K
    obtain ⟨M_f, _, hM_f⟩ := exists_norm_le_on_compact hK₁_comp (hf.mono hK₁_sub)
    obtain ⟨M_V, _, hM_V⟩ := exists_norm_le_on_compact hK₁_comp (hVf.mono hK₁_sub)
    obtain ⟨s, hs_pos, hs_unif⟩ := Metric.uniformContinuousOn_iff.mp
      (hK₁_comp.uniformContinuousOn_of_continuous (hVf.mono hK₁_sub))
      (η / (2 * (M_f + 1))) (by positivity)
    let β : ℝ := min 1 (η / (2 * M_V)); let lam : ℝ := (min r (s / 2)) / (M_f + 1)
    have hlam_pos : 0 < lam := by positivity
    refine ⟨lam, hlam_pos, β, lt_min one_pos (by positivity), fun ρ hρ ζ hζ x hx ↦ ?_⟩
    have hxK₁ : x ∈ K₁ := Metric.self_subset_cthickening K hx
    have hfxζ_norm : ‖f x + ζ‖ ≤ M_f + 1 :=
      (norm_add_le _ _).trans (add_le_add (hM_f x hxK₁) (hζ.trans (min_le_left _ _)))
    have hstep_mem : ∀ t ∈ Set.Icc 0 ρ, x + t • (f x + ζ) ∈ K₁ := fun t ht ↦
      mem_cthickening_of_dist_le hx (by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
        exact (mul_le_mul (ht.2.trans hρ.2) hfxζ_norm (norm_nonneg _) hlam_pos.le).trans
          ((div_mul_cancel₀ _ (by positivity)).trans_le (min_le_left _ _)))
    refine ⟨hK₁_sub (hstep_mem ρ ⟨hρ.1, le_rfl⟩), ?_⟩
    rcases eq_or_lt_of_le hρ.1 with rfl | hρ_pos
    · simp
    · let g : ℝ → ℝ := fun t ↦ V (x + t • (f x + ζ))
      obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope g _ hρ_pos
        (hV.continuousOn.comp
          (by fun_prop : Continuous fun t : ℝ ↦ x + t • (f x + ζ)).continuousOn
          fun t ht ↦ hK₁_sub (hstep_mem t ht))
        (fun t ht ↦ by
          have htU : x + t • (f x + ζ) ∈ U := hK₁_sub (hstep_mem t (Set.Ioo_subset_Icc_self ht))
          exact ((hV.differentiableOn (by simp) _ htU).differentiableAt
            (hU.mem_nhds htU)).hasFDerivAt.comp_hasDerivAt t
            (by simpa using ((hasDerivAt_id t).smul_const (f x + ζ)).const_add x))
      let y := x + c • (f x + ζ); have hcIcc : c ∈ Set.Icc 0 ρ := Set.Ioo_subset_Icc_self hc_mem
      have hdrv_diff : ‖fderiv ℝ V y - fderiv ℝ V x‖ < η / (2 * (M_f + 1)) := by
        rw [← dist_eq_norm]; refine hs_unif y (hstep_mem c hcIcc) x hxK₁ ?_; dsimp only [y]
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hcIcc.1]
        exact (mul_le_mul (hcIcc.2.trans hρ.2) hfxζ_norm (norm_nonneg _) hlam_pos.le).trans_lt
          (((div_mul_cancel₀ _ (by positivity)).trans_le
            (min_le_right _ _)).trans_lt (half_lt_self hs_pos))
      have h2 : fderiv ℝ V x ζ ≤ η / 2 := (Real.le_norm_self _).trans
        ((ContinuousLinearMap.le_opNorm _ _).trans ((mul_le_mul (hM_V x hxK₁)
          (hζ.trans (min_le_right _ _)) (norm_nonneg _) (by positivity)).trans_eq (by field_simp)))
      have h3 : (fderiv ℝ V y - fderiv ℝ V x) (f x + ζ) ≤ η / 2 := (Real.le_norm_self _).trans
        ((ContinuousLinearMap.le_opNorm _ _).trans ((mul_le_mul hdrv_diff.le hfxζ_norm
          (norm_nonneg _) (by positivity)).trans_eq (by field_simp)))
      have hslope : (g ρ - g 0) / (ρ - 0) ≤ -δ := by
        rw [← hc_eq]; change fderiv ℝ V y (f x + ζ) ≤ -δ
        rw [show fderiv ℝ V y (f x + ζ) = fderiv ℝ V x (f x) + fderiv ℝ V x ζ +
            (fderiv ℝ V y - fderiv ℝ V x) (f x + ζ) by
          change fderiv ℝ V y (f x + ζ) =
            fderiv ℝ V x (f x) + fderiv ℝ V x ζ + (fderiv ℝ V y (f x + ζ) - fderiv ℝ V x (f x + ζ))
          simp only [map_add]; ring]
        have h1 : fderiv ℝ V x (f x) ≤ -δ₁ := by
          have hle : fderiv ℝ V x (f x) ≤ fderiv ℝ V x_max (f x_max) := hmax hx
          dsimp only [δ₁]; linarith
        have hη_eq : 2 * η = δ₁ - δ := by dsimp only [η]; ring
        linarith
      dsimp only [g] at hslope; simp only [zero_smul, add_zero, sub_zero] at hslope
      rw [div_le_iff₀ hρ_pos] at hslope; linarith

private lemma exists_sublevel_descent_params
    {U X : Set E} (hU : IsOpen U) (hXU : X ⊆ U) {f : E → E} (hf : ContinuousOn f U)
    {V : E → ℝ} (hV : ContDiffOn ℝ 1 V U) {M₀ M : ℝ} (hM : M₀ < M)
    (hsub : ∀ M' : ℝ, IsCompact {x ∈ X | V x ≤ M'})
    (hV_neg : ∀ x ∈ X, M₀ < V x → fderiv ℝ V x (f x) < 0) :
    let K_M : Set E := {x ∈ X | V x ≤ M}; let M₁ : ℝ := (M₀ + M) / 2
    let A : Set E := {x ∈ X | M₁ ≤ V x ∧ V x ≤ M}
    ∃ r > 0, ∃ r_V > 0, ∃ M_f ≥ (1 : ℝ), ∃ δ₀ > 0, ∃ lam₀ > 0,
      IsCompact (Metric.cthickening r K_M) ∧ Metric.cthickening r K_M ⊆ U ∧
      (∀ x ∈ Metric.cthickening r K_M, ‖f x‖ ≤ M_f) ∧ (∀ x y : E, x ∈ Metric.cthickening r K_M →
        y ∈ Metric.cthickening r K_M → dist x y < r_V → |V x - V y| < (M - M₁) / 3) ∧
      lam₀ * M_f + 2 * δ₀ ≤ min (r / 2) (r_V / 2) ∧
      (∀ x z : E, x ∈ A → dist z x ≤ 2 * δ₀ → ∀ ρ ∈ Set.Icc 0 lam₀, V (z + ρ • f x) ≤ V z) := by
  intro K_M M₁ A
  obtain ⟨r, hr_pos, hK'_comp, hK'_sub⟩ :=
    exists_compact_cthickening_subset_open (hsub M) hU (fun _ hx ↦ hXU hx.1)
  let K' : Set E := Metric.cthickening r K_M
  obtain ⟨M_f, hM_f_ge, hM_f⟩ := exists_norm_le_on_compact hK'_comp (hf.mono hK'_sub)
  let gap : ℝ := (M - M₁) / 3
  obtain ⟨r_V, hr_V_pos, hr_V_unif⟩ := Metric.uniformContinuousOn_iff.mp
    (hK'_comp.uniformContinuousOn_of_continuous (hV.continuousOn.mono hK'_sub))
    gap (by dsimp only [gap, M₁]; linarith)
  have hV_osc : ∀ x y : E, x ∈ K' → y ∈ K' → dist x y < r_V → |V x - V y| < gap :=
    fun x y hx hy hxy ↦ by simpa [Real.dist_eq] using hr_V_unif x hx y hy hxy
  have hA_eq : A = K_M ∩ V ⁻¹' Set.Ici M₁ := by
    ext x; simp only [A, K_M, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ici,
      Set.mem_ofPred_eq]; tauto
  have hA_comp : IsCompact A := hA_eq ▸ (hsub M).of_isClosed_subset
    ((hV.continuousOn.mono fun _ (hx : _ ∈ K_M) ↦ hXU hx.1).preimage_isClosed_of_isClosed
      (hsub M).isClosed isClosed_Ici) Set.inter_subset_left
  have hVff : ContinuousOn (fun x ↦ fderiv ℝ V x (f x)) U :=
    (hV.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply hf
  rcases A.eq_empty_or_nonempty with hA_empty | hAne
  · refine ⟨r, hr_pos, r_V, hr_V_pos, M_f, hM_f_ge, min (r / 8) (r_V / 8), by positivity,
      min (r / (4 * M_f)) (r_V / (4 * M_f)), by positivity, hK'_comp, hK'_sub, hM_f, hV_osc,
      step_radius_sum_le (by positivity) le_rfl le_rfl,
      fun x _ hxA ↦ by rw [hA_empty] at hxA; exact False.elim hxA⟩
  · obtain ⟨x_max, hx_max, hmax⟩ := hA_comp.exists_isMaxOn hAne (hVff.mono fun _ hx ↦ hXU hx.1)
    let ε_drv : ℝ := (-fderiv ℝ V x_max (f x_max)) / 2; have hε_pos : 0 < ε_drv := by
      have hM₁ : (M₀ + M) / 2 ≤ V x_max := hx_max.2.1
      have h1 : fderiv ℝ V x_max (f x_max) < 0 := hV_neg x_max hx_max.1 (by linarith)
      have : ε_drv = -fderiv ℝ V x_max (f x_max) / 2 := rfl; linarith
    obtain ⟨r_drv, hr_drv_pos, hr_drv_unif⟩ := Metric.uniformContinuousOn_iff.mp
      (hK'_comp.uniformContinuousOn_of_continuous (hVff.mono hK'_sub)) ε_drv hε_pos
    let r_A : ℝ := min (r / 2) (r_drv / 2); let A' : Set E := Metric.cthickening r_A A
    have hA'_sub_K' : A' ⊆ K' :=
      (Metric.cthickening_subset_of_subset r_A
        (fun x (hx : x ∈ A) ↦ (⟨hx.1, hx.2.2⟩ : x ∈ K_M))).trans
        (Metric.cthickening_mono ((min_le_left _ _).trans (half_le_self hr_pos.le)) K_M)
    obtain ⟨lam₁, _, β₁, hβ₁_pos, hdesc⟩ :=
      closedSet_descent_of_contDiffOn_open (δ := ε_drv) hU hf hV
        (hK'_comp.of_isClosed_subset Metric.isClosed_cthickening hA'_sub_K')
        (hA'_sub_K'.trans hK'_sub) fun z hz ↦ by
          obtain ⟨x, hxA, hzx⟩ := exists_mem_dist_le_of_mem_cthickening hA_comp hAne
            (lt_min (half_pos hr_pos) (half_pos hr_drv_pos)).le hz
          have hdiff := hr_drv_unif z (hA'_sub_K' hz) x
            (Metric.self_subset_cthickening K_M ⟨hxA.1, hxA.2.2⟩)
            (hzx.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hr_drv_pos)))
          rw [Real.dist_eq] at hdiff; have hx_le : fderiv ℝ V x (f x) ≤ -2 * ε_drv := by
            have h1 : fderiv ℝ V x (f x) ≤ fderiv ℝ V x_max (f x_max) := hmax hxA
            dsimp only [ε_drv]; linarith
          linarith [(abs_lt.mp hdiff).2]
    obtain ⟨r_f, hr_f_pos, hr_f_unif⟩ := Metric.uniformContinuousOn_iff.mp
      (hK'_comp.uniformContinuousOn_of_continuous (hf.mono hK'_sub)) β₁ hβ₁_pos
    let δ₀ : ℝ := min (r / 8) (min (r_V / 8) (min (r_A / 2) (r_f / 4)))
    let lam₀ : ℝ := min lam₁ (min (r / (4 * M_f)) (r_V / (4 * M_f)))
    refine ⟨r, hr_pos, r_V, hr_V_pos, M_f, hM_f_ge, δ₀, by positivity, lam₀, by positivity,
      hK'_comp, hK'_sub, hM_f, hV_osc,
      step_radius_sum_le (by positivity) (min_le_min le_rfl (min_le_left _ _)) (min_le_right _ _),
      fun x z hxA hzx ρ hρ ↦ ?_⟩
    have hzA' : z ∈ A' := mem_cthickening_of_dist_le hxA (hzx.trans (by
      have : δ₀ ≤ r_A / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
      linarith))
    have hfx_fz : ‖f x - f z‖ ≤ β₁ := by
      rw [← dist_eq_norm, dist_comm]; exact (hr_f_unif z (hA'_sub_K' hzA') x
        (Metric.self_subset_cthickening K_M ⟨hxA.1, hxA.2.2⟩) (hzx.trans_lt (by
          have : δ₀ ≤ r_f / 4 :=
            (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
          linarith))).le
    have hstep := (hdesc ρ ⟨hρ.1, hρ.2.trans (min_le_left _ _)⟩ (f x - f z) hfx_fz z hzA').2
    rw [add_comm (f z) (f x - f z), sub_add_cancel] at hstep; linarith [mul_nonneg hρ.1 hε_pos.le]

/-- **Sublevel-set invariance under bounded cumulative noise**: if `U` is open, `X ⊆ U`, `f` is
continuous on `U`, `V` is $C^1$ on `U` with compact sublevel sets `{x ∈ X | V x ≤ M'}` and strictly
negative Lyapunov drift `fderiv ℝ V x (f x) < 0` on `{x ∈ X | M₀ < V x}`, then for any `M > M₀`
there exist `δ₀ > 0` and `lam₀ > 0` such that any trajectory staying in `X` up to step `t ≥ 1` with
`V (θ 0) ≤ M₀`, step sizes in `[0, lam₀]`, and cumulative noise partial sums
`‖∑ l ∈ Finset.range k, a l • ξ l‖ ≤ δ₀` satisfies `V (θ k) ≤ M` for all `k ≤ t`. -/
public theorem sublevel_invariance_of_contDiffOn_open
    {U X : Set E} (hU : IsOpen U) (hXU : X ⊆ U)
    {f : E → E} (hf : ContinuousOn f U) {V : E → ℝ} (hV : ContDiffOn ℝ 1 V U)
    {M₀ M : ℝ} (hM : M₀ < M) (hsub : ∀ M' : ℝ, IsCompact {x ∈ X | V x ≤ M'})
    (hV_neg : ∀ x ∈ X, M₀ < V x → fderiv ℝ V x (f x) < 0) :
    ∃ δ₀ > 0, ∃ lam₀ > 0, ∀ (θ : ℕ → E) (a : ℕ → ℝ) (ξ : ℕ → E) (t : ℕ),
      1 ≤ t → (∀ k ≤ t, θ k ∈ X) → V (θ 0) ≤ M₀ →
      (∀ k < t, θ (k + 1) = θ k + a k • (f (θ k) + ξ k)) →
      (∀ k < t, 0 ≤ a k ∧ a k ≤ lam₀) →
      (∀ k ≤ t, ‖∑ l ∈ Finset.range k, a l • ξ l‖ ≤ δ₀) → ∀ k ≤ t, V (θ k) ≤ M := by
  let K_M : Set E := {x ∈ X | V x ≤ M}; let M₁ : ℝ := (M₀ + M) / 2
  let gap : ℝ := (M - M₁) / 3; let A : Set E := {x ∈ X | M₁ ≤ V x ∧ V x ≤ M}
  obtain ⟨r, hr_pos, r_V, hr_V_pos, M_f, _, δ₀, hδ₀_pos, lam₀, hlam₀_pos,
    _, _, hM_f, hV_osc, hstep_small, hA_desc⟩ :=
    exists_sublevel_descent_params hU hXU hf hV hM hsub hV_neg
  let K' : Set E := Metric.cthickening r K_M
  refine ⟨δ₀, hδ₀_pos, lam₀, hlam₀_pos, fun θ a ξ t _ hθ_X hθ_0 hθ_rec ha_bdd hS_bdd k hk ↦ ?_⟩
  let S : ℕ → E := fun j ↦ ∑ l ∈ Finset.range j, a l • ξ l
  have hθ_step_dist : ∀ j < t, θ j ∈ K_M → dist (θ (j + 1)) (θ j) ≤ lam₀ * M_f + 2 * δ₀ :=
    fun j hj hθj_KM ↦ by
      rw [dist_eq_norm, hθ_rec j hj, add_sub_cancel_left, smul_add,
        show a j • ξ j = S (j + 1) - S j by
          dsimp only [S]; rw [Finset.sum_range_succ, add_sub_cancel_left]]
      have h1 : ‖a j • f (θ j)‖ ≤ lam₀ * M_f := by
        rw [norm_smul, Real.norm_of_nonneg (ha_bdd j hj).1]
        exact mul_le_mul (ha_bdd j hj).2 (hM_f (θ j) (Metric.self_subset_cthickening K_M hθj_KM))
          (norm_nonneg _) hlam₀_pos.le
      have h2 : ‖S (j + 1) - S j‖ ≤ 2 * δ₀ := by
        linarith [norm_sub_le (S (j + 1)) (S j), hS_bdd (j + 1) hj, hS_bdd j hj.le]
      linarith [norm_add_le (a j • f (θ j)) (S (j + 1) - S j)]
  have hstep_single : ∀ j < t, θ j ∈ K_M → θ (j + 1) ∈ K' ∧ V (θ (j + 1)) ≤ V (θ j) + gap :=
    fun j hj hθj_KM ↦ by
      have hθj1_K' : θ (j + 1) ∈ K' := mem_cthickening_of_dist_le hθj_KM ((hθ_step_dist j hj
        hθj_KM).trans (hstep_small.trans ((min_le_left _ _).trans (half_le_self hr_pos.le))))
      have hV_diff := hV_osc (θ (j + 1)) (θ j) hθj1_K'
        (Metric.self_subset_cthickening K_M hθj_KM) ((hθ_step_dist j hj hθj_KM).trans_lt
          (hstep_small.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hr_V_pos))))
      have hgap : gap = (M - (M₀ + M) / 2) / 3 := rfl
      exact ⟨hθj1_K', by linarith [(abs_lt.mp hV_diff).2]⟩
  have hmain : ∀ m_k : ℕ, m_k ≤ t → V (θ m_k) ≤ M := fun m_k ↦ by
    induction m_k using Nat.strong_induction_on with
    | ind m_k ih =>
      intro hm_k; cases m_k with
      | zero => exact hθ_0.trans hM.le
      | succ k' =>
        have hk'_lt : k' < t := hm_k; have h_all_KM : ∀ j ≤ k', θ j ∈ K_M := fun j hj ↦
          ⟨hθ_X j (hj.trans hk'_lt.le), ih j (Nat.lt_succ_of_le hj) (hj.trans hk'_lt.le)⟩
        classical
        let F_low : Finset ℕ := (Finset.range (k' + 1)).filter (fun j ↦ V (θ j) ≤ M₁)
        have h0_mem : 0 ∈ F_low := Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (Nat.zero_lt_succ k'), by dsimp only [M₁]; linarith⟩
        let m : ℕ := F_low.max' ⟨0, h0_mem⟩; have hm_le_k' : m ≤ k' := Nat.lt_succ_iff.mp
          (Finset.mem_range.mp (Finset.mem_filter.mp (Finset.max'_mem F_low ⟨0, h0_mem⟩)).1)
        have hm_V : V (θ m) ≤ M₁ := (Finset.mem_filter.mp (Finset.max'_mem F_low ⟨0, h0_mem⟩)).2
        rcases eq_or_lt_of_le hm_le_k' with hm_eq | hm_lt_k'
        · have h1 := (hstep_single m (hm_eq ▸ hk'_lt) (h_all_KM m hm_le_k')).2
          rw [hm_eq] at hm_V h1; dsimp only [gap, M₁] at hm_V h1; linarith [hM]
        · have hm1_V : V (θ (m + 1)) ≤ M₁ + gap := by
            linarith [(hstep_single m (hm_lt_k'.trans hk'_lt) (h_all_KM m hm_le_k')).2]
          let z : ℕ → E := fun j ↦ θ j - (S j - S (m + 1))
          have hz_dist : ∀ j ≤ t, ‖S j - S (m + 1)‖ ≤ 2 * δ₀ := fun j hj ↦ by
            linarith [norm_sub_le (S j) (S (m + 1)), hS_bdd j hj,
              hS_bdd (m + 1) (Nat.le_trans hm_lt_k' hk'_lt.le)]
          have hz_step : ∀ j, m + 1 ≤ j → j ≤ k' → V (z (j + 1)) ≤ V (z j) := fun j hj1 hj2 ↦ by
            have hj_lt_t : j < t := hj2.trans_lt hk'_lt
            have hzx_dist : dist (z j) (θ j) ≤ 2 * δ₀ := by
              dsimp only [z]; rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]
              exact hz_dist j hj_lt_t.le
            have hjA : θ j ∈ A := ⟨hθ_X j hj_lt_t.le, by
              by_contra! hle; exact absurd (Finset.le_max' F_low j
                (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hj2), hle.le⟩))
                (by omega),
              by have hj_le_t : j ≤ t := hj_lt_t.le; exact ih j (Nat.lt_succ_of_le hj2) hj_le_t⟩
            have hz_rec : z (j + 1) = z j + a j • f (θ j) := by
              dsimp only [z, S]; rw [hθ_rec j hj_lt_t, Finset.sum_range_succ, smul_add]; abel
            exact hz_rec ▸ hA_desc (θ j) (z j) hjA hzx_dist (a j) (ha_bdd j hj_lt_t)
          have hzk1_le : V (z (k' + 1)) ≤ V (θ (m + 1)) := by
            have hz_mono : ∀ d : ℕ, m + 1 + d ≤ k' + 1 → V (z (m + 1 + d)) ≤ V (z (m + 1)) :=
              fun d hd ↦ by
                induction d with
                | zero => simp
                | succ d' ihd => rw [← add_assoc]; exact (hz_step (m + 1 + d')
                    (Nat.le_add_right (m + 1) d') (by omega)).trans (ihd (by omega))
            obtain ⟨d, hd_eq⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_succ hm_lt_k'.le)
            rw [Nat.succ_eq_add_one, Nat.succ_eq_add_one] at hd_eq
            rw [hd_eq, ← (by simp [z] : z (m + 1) = θ (m + 1))]; exact hz_mono d (by omega)
          have hzk1_K' : z (k' + 1) ∈ K' := mem_cthickening_of_dist_le (h_all_KM k' le_rfl) (by
            have h1 : dist (z (k' + 1)) (θ (k' + 1)) ≤ 2 * δ₀ := by
              dsimp only [z]; rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]
              exact hz_dist (k' + 1) hk'_lt
            have hlam_Mf : 0 ≤ lam₀ * M_f := mul_nonneg hlam₀_pos.le (by positivity)
            linarith [dist_triangle (z (k' + 1)) (θ (k' + 1)) (θ k'),
              hθ_step_dist k' hk'_lt (h_all_KM k' le_rfl), hstep_small,
              min_le_left (r / 2) (r_V / 2)])
          have hθz_dist : dist (θ (k' + 1)) (z (k' + 1)) < r_V := by
            dsimp only [z]; rw [dist_self_sub_right]
            have : 0 ≤ lam₀ * M_f := mul_nonneg hlam₀_pos.le (by positivity)
            refine (hz_dist (k' + 1) hk'_lt).trans_lt ?_
            linarith [hstep_small.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hr_V_pos))]
          have h1 := hV_osc (θ (k' + 1)) (z (k' + 1))
            (hstep_single k' hk'_lt (h_all_KM k' le_rfl)).1 hzk1_K' hθz_dist
          dsimp only [gap, M₁] at h1 hm1_V; linarith [(abs_lt.mp h1).2]
  exact hmain k hk

private lemma exists_shadowing_params
    {U : Set E} (hU : IsOpen U) {f : E → E} (hf : ContinuousOn f U)
    {V : E → ℝ} (hV : ContDiffOn ℝ 1 V U) {K : Set E} (hK : IsCompact K) (hKU : K ⊆ U)
    {N_nbhd : Set E} (hN : IsOpen N_nbhd) (hV_neg : ∀ x ∈ K \ N_nbhd, fderiv ℝ V x (f x) < 0)
    {r₁ : ℝ} (hr₁_pos : 0 < r₁)
    (hK₁_comp : IsCompact (Metric.cthickening r₁ K)) (hK₁_sub : Metric.cthickening r₁ K ⊆ U) :
    ∃ δ > 0, ∃ ε > 0, ∃ lam > 0, ∀ x y : E, ∀ ρ : ℝ,
      x ∈ K → dist y x ≤ δ → 0 ≤ ρ → ρ ≤ lam → y ∈ N_nbhd ∨ V (y + ρ • f x) ≤ V y - ρ * ε := by
  let K₁ : Set E := Metric.cthickening r₁ K; let K_diff : Set E := K \ N_nbhd
  rcases K_diff.eq_empty_or_nonempty with hdiff_empty | hdiff_ne
  · obtain ⟨r_N, hr_N_pos, hK_N⟩ :=
      hK.exists_cthickening_subset_open hN (Set.sdiff_eq_empty.mp hdiff_empty)
    exact ⟨r_N, hr_N_pos, 1, one_pos, 1, one_pos,
      fun x y _ hx hdist _ _ ↦ Or.inl (hK_N (mem_cthickening_of_dist_le hx hdist))⟩
  · have hVff : ContinuousOn (fun y ↦ fderiv ℝ V y (f y)) U :=
      (hV.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply hf
    obtain ⟨y_max, hy_max, hmax⟩ :=
      (hK.diff hN).exists_isMaxOn hdiff_ne (hVff.mono fun _ hy ↦ hKU hy.1)
    let ε : ℝ := (-fderiv ℝ V y_max (f y_max)) / 2; have hε_pos : 0 < ε := by
      have h1 : fderiv ℝ V y_max (f y_max) < 0 := hV_neg y_max hy_max
      have : ε = -fderiv ℝ V y_max (f y_max) / 2 := rfl; linarith
    obtain ⟨r_drv, hr_drv_pos, hr_drv_unif⟩ := Metric.uniformContinuousOn_iff.mp
      (hK₁_comp.uniformContinuousOn_of_continuous (hVff.mono hK₁_sub)) ε hε_pos
    let r_neg : ℝ := min (r₁ / 4) (r_drv / 2)
    have hr_neg_pos : 0 < r_neg := lt_min (by positivity) (half_pos hr_drv_pos)
    let K_neg : Set E := Metric.cthickening r_neg K_diff; have hK_neg_sub_K₁ : K_neg ⊆ K₁ :=
      (Metric.cthickening_subset_of_subset r_neg Set.sdiff_subset).trans
        (Metric.cthickening_mono ((min_le_left _ _).trans (by linarith)) K)
    obtain ⟨lam, hlam_pos, β, hβ_pos, hdesc⟩ :=
      closedSet_descent_of_contDiffOn_open (δ := ε) hU hf hV
        (hK₁_comp.of_isClosed_subset Metric.isClosed_cthickening hK_neg_sub_K₁)
        (hK_neg_sub_K₁.trans hK₁_sub) fun y hy ↦ by
          obtain ⟨z, hz, hyz⟩ :=
            exists_mem_dist_le_of_mem_cthickening (hK.diff hN) hdiff_ne hr_neg_pos.le hy
          have hdiff := hr_drv_unif y (hK_neg_sub_K₁ hy) z (Metric.self_subset_cthickening K hz.1)
            (hyz.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hr_drv_pos)))
          rw [Real.dist_eq] at hdiff; have hz_le : fderiv ℝ V z (f z) ≤ -2 * ε := by
            have h1 : fderiv ℝ V z (f z) ≤ fderiv ℝ V y_max (f y_max) := hmax hz
            dsimp only [ε]; linarith
          linarith [(abs_lt.mp hdiff).2]
    obtain ⟨r_cov, hr_cov_pos, hK_cov⟩ := hK.exists_cthickening_subset_open
      (Metric.isOpen_thickening.union hN) fun y hy ↦ by
        by_cases hyN : y ∈ N_nbhd
        · exact Or.inr hyN
        · exact Or.inl (Metric.self_subset_thickening (half_pos hr_neg_pos) K_diff ⟨hy, hyN⟩)
    obtain ⟨r_f, hr_f_pos, hr_f_unif⟩ := Metric.uniformContinuousOn_iff.mp
      (hK₁_comp.uniformContinuousOn_of_continuous (hf.mono hK₁_sub)) β hβ_pos
    refine ⟨min r_cov (r_f / 2), lt_min hr_cov_pos (half_pos hr_f_pos), ε, hε_pos, lam, hlam_pos,
      fun x y ρ hx hdist hρ0 hρlam ↦ ?_⟩
    by_cases hyN : y ∈ N_nbhd
    · exact Or.inl hyN
    · refine Or.inr ?_
      have hy_Kneg : y ∈ K_neg := Metric.cthickening_mono (half_le_self hr_neg_pos.le) K_diff
        (Metric.thickening_subset_cthickening (r_neg / 2) K_diff
          ((hK_cov (mem_cthickening_of_dist_le hx (hdist.trans (min_le_left _ _)))).resolve_right
            hyN))
      have hf_diff : ‖f x - f y‖ ≤ β := by
        rw [← dist_eq_norm, dist_comm]
        exact (hr_f_unif y (hK_neg_sub_K₁ hy_Kneg) x (Metric.self_subset_cthickening K hx)
          ((hdist.trans (min_le_right _ _)).trans_lt (half_lt_self hr_f_pos))).le
      have hstep := (hdesc ρ ⟨hρ0, hρlam⟩ (f x - f y) hf_diff y hy_Kneg).2
      rw [add_comm (f y) (f x - f y), sub_add_cancel] at hstep; exact hstep

/-- **Asymptotic shadowing with open-neighborhood $C^1$ Lyapunov descent**: for a trajectory `(x_k)`
eventually lying in a compact subset `K ⊆ X` with `x_{k+1} = x_k + a_k • (f x_k + ξ_k)`,
nonnegative step sizes `a_k → 0`, Cauchy cumulative noise partial sums
`∑ k ∈ Finset.range n, a_k • ξ_k`, and an open neighborhood `N_nbhd` such that
`fderiv ℝ V x (f x) < 0` on `K \ N_nbhd`, there exist a shadowing sequence `xhat` and thresholds
`δ > 0`, `ε > 0`, `lam > 0` such that for any `δ' ∈ (0, δ]`, `lam' ∈ (0, lam]`, and `η > 0`, there
exists `T ≥ T_q` where `xhat` tracks `x` within `δ'` and satisfies the one-step descent inequality
outside `N_nbhd`. -/
public theorem shadowing_descent_of_contDiffOn_open
    {U X : Set E} (hU : IsOpen U) (hXU : X ⊆ U) {f : E → E} (hf : ContinuousOn f U)
    {V : E → ℝ} (hV : ContDiffOn ℝ 1 V U) {K : Set E} (hK : IsCompact K) (hKX : K ⊆ X)
    {N_nbhd : Set E} (hN : IsOpen N_nbhd) (hV_neg : ∀ x ∈ K \ N_nbhd, fderiv ℝ V x (f x) < 0)
    {x : ℕ → E} {a : ℕ → ℝ} {ξ : ℕ → E} {T_q : ℕ}
    (hx : ∀ k ≥ T_q, x k ∈ K ∧ x (k + 1) = x k + a k • (f (x k) + ξ k))
    (ha_nonneg : ∀ k, 0 ≤ a k) (ha_lim : Tendsto a atTop (𝓝 0))
    (hξ_cauchy : CauchySeq (fun n ↦ ∑ k ∈ Finset.range n, a k • ξ k)) :
    ∃ xhat : ℕ → E, ∃ δ > 0, ∃ ε > 0, ∃ lam > 0,
      ∀ δ' ∈ Set.Ioc 0 δ, ∀ lam' ∈ Set.Ioc 0 lam, ∀ η > 0,
        ∃ T ≥ T_q, (∀ j ≥ T, ‖x j - xhat j‖ ≤ δ') ∧ (∀ j ≥ T, a (j - 1) ≤ lam') ∧
          (∀ j ≥ T, |V (x j) - V (xhat j)| ≤ η) ∧
          (∀ j ≥ T + 1, V (xhat j) ≤ V (xhat (j - 1)) - a (j - 1) * ε +
            (η + a (j - 1) * ε) * Set.indicator N_nbhd (fun _ ↦ (1 : ℝ)) (xhat (j - 1))) := by
  obtain ⟨S_inf, hS_lim⟩ := cauchySeq_tendsto_of_complete hξ_cauchy
  let S : ℕ → E := fun n ↦ ∑ k ∈ Finset.range n, a k • ξ k
  let R : ℕ → E := fun n ↦ S_inf - S n; let xhat : ℕ → E := fun n ↦ x n + R n
  have hR_lim : Tendsto R atTop (𝓝 0) := by
    simpa [R, S] using (tendsto_const_nhds (x := S_inf)).sub hS_lim
  have hx_diff_eq : ∀ j, x j - xhat j = -R j := fun j ↦ by dsimp only [xhat]; abel
  have hxhat_step : ∀ m ≥ T_q, xhat (m + 1) = xhat m + a m • f (x m) := fun m hm ↦ by
    dsimp only [xhat, R, S]; rw [(hx m hm).2, Finset.sum_range_succ, smul_add]; abel
  obtain ⟨r₁, hr₁_pos, hK₁_comp, hK₁_sub⟩ :=
    exists_compact_cthickening_subset_open hK hU (hKX.trans hXU)
  obtain ⟨M_f, hM_f_ge, hM_f⟩ := exists_norm_le_on_compact hK₁_comp (hf.mono hK₁_sub)
  obtain ⟨δ₀, hδ₀_pos, ε, hε_pos, lam, hlam_pos, hparam⟩ :=
    exists_shadowing_params hU hf hV hK (hKX.trans hXU) hN hV_neg hr₁_pos hK₁_comp hK₁_sub
  refine ⟨xhat, min (r₁ / 2) δ₀, lt_min (half_pos hr₁_pos) hδ₀_pos, ε, hε_pos, lam, hlam_pos,
    fun δ' hδ' lam' hlam' η hη ↦ ?_⟩
  obtain ⟨r_V, hr_V_pos, hr_V_unif⟩ := Metric.uniformContinuousOn_iff.mp
    (hK₁_comp.uniformContinuousOn_of_continuous (hV.continuousOn.mono hK₁_sub)) η hη
  obtain ⟨N_R, hN_R⟩ := Metric.tendsto_atTop.mp hR_lim
    (min δ' (min (r₁ / 2) r_V)) (lt_min hδ'.1 (lt_min (half_pos hr₁_pos) hr_V_pos))
  obtain ⟨N_a, hN_a⟩ := Metric.tendsto_atTop.mp ha_lim (min lam' ((r_V / 2) / M_f))
    (lt_min hlam'.1 (div_pos (half_pos hr_V_pos) (zero_lt_one.trans_le hM_f_ge)))
  have hN_R' : ∀ j ≥ N_R, ‖R j‖ < min δ' (min (r₁ / 2) r_V) := fun j hj ↦ by
    simpa [dist_eq_norm] using hN_R j hj
  have hN_a' : ∀ j ≥ N_a, a j ≤ min lam' ((r_V / 2) / M_f) := fun j hj ↦ by
    have h := hN_a j hj; rw [Real.dist_eq, sub_zero, abs_of_nonneg (ha_nonneg j)] at h; exact h.le
  let T : ℕ := max (T_q + 1) (max N_R (N_a + 1)); refine ⟨T, by omega,
    fun j hj ↦ by rw [hx_diff_eq, norm_neg]; exact (hN_R' j (by omega)).le.trans (min_le_left _ _),
    fun j hj ↦ (hN_a' (j - 1) (by omega)).trans (min_le_left _ _), fun j hj ↦ ?_, fun j hj ↦ ?_⟩
  · have hdist_lt : dist (xhat j) (x j) < min (r₁ / 2) r_V := by
      rw [dist_comm, dist_eq_norm, hx_diff_eq, norm_neg]
      exact (hN_R' j (by omega)).trans_le (min_le_right _ _)
    rw [← Real.dist_eq, dist_comm]; exact (hr_V_unif (xhat j) (mem_cthickening_of_dist_le
      (hx j (by omega)).1 (hdist_lt.le.trans ((min_le_left _ _).trans (half_le_self hr₁_pos.le))))
      (x j) (Metric.self_subset_cthickening K (hx j (by omega)).1)
      (hdist_lt.trans_le (min_le_right _ _))).le
  · let m : ℕ := j - 1; have hm_Tq : T_q ≤ m := by omega
    rw [show j = m + 1 by omega]; simp only [Nat.add_sub_cancel]
    have hxm_K : x m ∈ K := (hx m hm_Tq).1
    have hRm_lt : ‖R m‖ < min δ' (min (r₁ / 2) r_V) := hN_R' m (by omega)
    have hdist_m : dist (xhat m) (x m) ≤ δ₀ := by
      dsimp only [xhat]; rw [dist_eq_norm, add_sub_cancel_left]
      exact ((hRm_lt.le.trans (min_le_left _ _)).trans hδ'.2).trans (min_le_right _ _)
    rcases hparam (x m) (xhat m) (a m) hxm_K hdist_m (ha_nonneg m)
        (((hN_a' m (by omega)).trans (min_le_left _ _)).trans hlam'.2) with hxhatm_N | hdesc
    · rw [Set.indicator_of_mem hxhatm_N, mul_one]
      have hstep_dist : dist (xhat (m + 1)) (xhat m) < r_V := by
        rw [hxhat_step m hm_Tq, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (ha_nonneg m)]
        have h1 : a m * ‖f (x m)‖ ≤ ((r_V / 2) / M_f) * M_f := mul_le_mul
          ((hN_a' m (by omega)).trans (min_le_right _ _))
          (hM_f (x m) (Metric.self_subset_cthickening K hxm_K)) (norm_nonneg _) (by positivity)
        rw [div_mul_cancel₀ _ (by positivity)] at h1; linarith [half_lt_self hr_V_pos]
      have hr1_le : min (r₁ / 2) r_V ≤ r₁ := (min_le_left _ _).trans (half_le_self hr₁_pos.le)
      have hxhat1_K₁ : xhat (m + 1) ∈ Metric.cthickening r₁ K :=
        mem_cthickening_of_dist_le (hx (m + 1) (by omega)).1 (by
          dsimp only [xhat]; rw [dist_eq_norm, add_sub_cancel_left]
          exact (hN_R' (m + 1) (by omega)).le.trans ((min_le_right _ _).trans hr1_le))
      have hxhatm_K₁ : xhat m ∈ Metric.cthickening r₁ K := mem_cthickening_of_dist_le hxm_K (by
        dsimp only [xhat]; rw [dist_eq_norm, add_sub_cancel_left]
        exact hRm_lt.le.trans ((min_le_right _ _).trans hr1_le))
      have hV_diff := hr_V_unif (xhat (m + 1)) hxhat1_K₁ (xhat m) hxhatm_K₁ hstep_dist
      rw [Real.dist_eq] at hV_diff; linarith [(abs_lt.mp hV_diff).2]
    · rw [hxhat_step m hm_Tq]
      by_cases hxhatm_N : xhat m ∈ N_nbhd
      · rw [Set.indicator_of_mem hxhatm_N, mul_one]; linarith [mul_nonneg (ha_nonneg m) hε_pos.le]
      · rw [Set.indicator_of_notMem hxhatm_N, mul_zero, add_zero]; exact hdesc

end OpenLyapunovShadowing

end ProbabilityTheory
