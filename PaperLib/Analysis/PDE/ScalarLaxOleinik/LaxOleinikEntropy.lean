module

public import PaperLib.Analysis.PDE.ScalarLaxOleinik.FiniteMinEntropy

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Space-Time Measurability and Grid-Limit Kružkov Entropy Inequality

Proves space-time Borel measurability of the Lax–Oleinik argmins and solution profile on
$(0, \infty) \times \mathbb{R}$, passes `finiteMinSol_smooth_entropy_ineq` to the exact Kružkov
entropy inequality for finite-minimum approximations, and passes uniform-grid finite-minimum
approximations to the full Lax–Oleinik solution `TauCeti.PDE.laxOleinikSol` for any superlinear
$C^2$ flux with $f'' > 0$ everywhere.

## Main declarations

* `TauCeti.PDE.finiteMinSol_kruzkov_entropy_ineq`: Kružkov entropy inequality for `finiteMinSol`
  via smooth convex regularizations $\eta_\delta(u) = \sqrt{(u - k)^2 + \delta^2}$.
* `TauCeti.PDE.measurable_laxOleinikMinArg`, `TauCeti.PDE.measurable_laxOleinikMaxArg`,
  `TauCeti.PDE.measurable_laxOleinikSol`, `TauCeti.PDE.ae_laxOleinikMinArg_eq_maxArg`:
  space-time measurability and a.e. minimizer uniqueness on $(0, \infty) \times \mathbb{R}$.
* `TauCeti.PDE.continuous_kruzkovFlux`: continuity of $u \mapsto \mathrm{sgn}(u - k)(f(u) - f(k))$
  for any continuous flux $f$.
* `TauCeti.PDE.laxOleinikSol_kruzkov_entropy_ineq_of_deriv2_pos`: Kružkov entropy inequality for
  superlinear $C^2$ fluxes with $f'' > 0$ everywhere via uniform-grid finite-minimum limits.
-/

@[expose] public section

noncomputable section

namespace TauCeti.PDE

open Set Filter Topology MeasureTheory
open scoped ContDiff NNReal ENNReal

/-! ### Section 1: 1D Kružkov Entropy Inequality for `finiteMinSol` -/

section FiniteMinKruzkov

/-- **1D Kružkov entropy inequality for `finiteMinSol`**: passing `δ → 0⁺` in the smooth convex
regularizations `η_δ(u) = √((u - k)² + δ²)` yields the exact Kružkov entropy inequality for
every `k ∈ ℝ` and every non-negative `φ ∈ C_c^∞((0, ∞) × ℝ)`. -/
theorem finiteMinSol_kruzkov_entropy_ineq {n : ℕ} {f : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (hf'' : ∀ u, 0 < deriv (deriv f) u)
    (hTop : Tendsto (deriv f) atTop atTop) (hBot : Tendsto (deriv f) atBot atBot)
    {y : Fin (n + 1) → ℝ} (hy : StrictMono y) (c : Fin (n + 1) → ℝ)
    (k : ℝ) {φ : ℝ × ℝ → ℝ} (hφ : IsNonnegSmoothCompactTestOn (Ioi (0 : ℝ) ×ˢ univ) φ) :
    0 ≤ ∫ p in Ioi (0 : ℝ) ×ˢ univ,
      (|finiteMinSol (scalarLegendre f) y c p.1 p.2 - k| * deriv (fun s ↦ φ (s, p.2)) p.1 +
        kruzkovFlux f k (finiteMinSol (scalarLegendre f) y c p.1 p.2) *
          deriv (fun w ↦ φ (p.1, w)) p.2) := by
  let L := scalarLegendre f
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have hfc : StrictConvexOn ℝ univ f :=
    (strictMono_of_deriv_pos hf'').strictConvexOn_univ_of_deriv hf.continuous
  have hL1 : ContDiff ℝ 1 L := contDiff_scalarLegendre hf1 hfc hTop hBot
  have hφ1 : ContDiff ℝ 1 φ := hφ.isSmoothCompactTestOn.contDiff.of_le (by simp)
  let δseq : ℕ → ℝ := fun m ↦ ((m : ℝ) + 1)⁻¹
  have hδ_pos : ∀ m, 0 < δseq m := fun m ↦ by dsimp only [δseq]; positivity
  have hδ_le1 : ∀ m, δseq m ≤ 1 := fun m ↦ by
    dsimp only [δseq]; exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) m])
  let η : ℕ → ℝ → ℝ := fun m u ↦ √((u - k) ^ 2 + (δseq m) ^ 2)
  let q : ℕ → ℝ → ℝ := fun m u ↦
    ∫ s in k..u, ((s - k) / √((s - k) ^ 2 + (δseq m) ^ 2)) * deriv f s
  have hη_ineq : ∀ m, 0 ≤ ∫ p in Ioi (0 : ℝ) ×ˢ univ,
      (η m (finiteMinSol L y c p.1 p.2) * deriv (fun s ↦ φ (s, p.2)) p.1 +
        q m (finiteMinSol L y c p.1 p.2) * deriv (fun w ↦ φ (p.1, w)) p.2) := by
    intro m
    have hpos : ∀ u : ℝ, 0 < (u - k) ^ 2 + (δseq m) ^ 2 := fun u ↦ by
      have := hδ_pos m; positivity
    have hη_cd : ContDiff ℝ 2 (η m) :=
      (((contDiff_id.sub contDiff_const).pow 2).add contDiff_const).sqrt fun u ↦ (hpos u).ne'
    have hη_d1 : ∀ u, HasDerivAt (η m) ((u - k) / √((u - k) ^ 2 + (δseq m) ^ 2)) u := fun u ↦ by
      have h1 : HasDerivAt (fun v : ℝ ↦ (v - k) ^ 2 + (δseq m) ^ 2) (2 * (u - k) ^ 1 * 1) u :=
        (((hasDerivAt_id u).sub_const k).pow 2).add_const _
      have h2 := (Real.hasDerivAt_sqrt (hpos u).ne').comp u h1
      have hval : 1 / (2 * √((u - k) ^ 2 + (δseq m) ^ 2)) * (2 * (u - k) ^ 1 * 1) =
          (u - k) / √((u - k) ^ 2 + (δseq m) ^ 2) := by
        have hrt : √((u - k) ^ 2 + (δseq m) ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (hpos u)).ne'
        field_simp
      exact hval ▸ h2
    have hη_d2 : ∀ u, HasDerivAt (deriv (η m))
        ((δseq m) ^ 2 / √((u - k) ^ 2 + (δseq m) ^ 2) ^ 3) u := fun u ↦ by
      have heq : deriv (η m) = fun v ↦ (v - k) / √((v - k) ^ 2 + (δseq m) ^ 2) :=
        funext fun v ↦ (hη_d1 v).deriv
      rw [heq]
      have hrt_pos : 0 < √((u - k) ^ 2 + (δseq m) ^ 2) := Real.sqrt_pos.mpr (hpos u)
      have h1 := ((hasDerivAt_id u).sub_const k).div (hη_d1 u) hrt_pos.ne'
      have hsq : √((u - k) ^ 2 + (δseq m) ^ 2) ^ 2 = (u - k) ^ 2 + (δseq m) ^ 2 :=
        Real.sq_sqrt (hpos u).le
      have hrt : √((u - k) ^ 2 + (δseq m) ^ 2) ≠ 0 := hrt_pos.ne'
      have hval : (1 * η m u - (id u - k) * ((u - k) / √((u - k) ^ 2 + (δseq m) ^ 2))) /
          (η m u) ^ 2 = (δseq m) ^ 2 / √((u - k) ^ 2 + (δseq m) ^ 2) ^ 3 := by
        dsimp only [η, id]; field_simp; nlinarith [hsq]
      exact hval ▸ h1
    have hη'' : ∀ u, 0 ≤ deriv (deriv (η m)) u := fun u ↦ by
      rw [(hη_d2 u).deriv]
      have hrt_pos : 0 < √((u - k) ^ 2 + (δseq m) ^ 2) := Real.sqrt_pos.mpr (hpos u)
      positivity
    have hq_cont_in : Continuous (fun s ↦
        ((s - k) / √((s - k) ^ 2 + (δseq m) ^ 2)) * deriv f s) :=
      ((continuous_id.sub continuous_const).div
        ((((continuous_id.sub continuous_const).pow 2).add continuous_const).sqrt)
        fun s ↦ (Real.sqrt_pos.mpr (hpos s)).ne').mul (hf1.continuous_deriv le_rfl)
    have hq_d : ∀ u, HasDerivAt (q m)
        (((u - k) / √((u - k) ^ 2 + (δseq m) ^ 2)) * deriv f u) u := fun u ↦
      intervalIntegral.integral_hasDerivAt_right (hq_cont_in.intervalIntegrable _ _)
        (hq_cont_in.stronglyMeasurableAtFilter volume (𝓝 u)) hq_cont_in.continuousAt
    have hq_cd : ContDiff ℝ 1 (q m) := by
      rw [contDiff_one_iff_deriv]
      refine ⟨fun u ↦ (hq_d u).differentiableAt, ?_⟩
      have heq : deriv (q m) = fun u ↦ ((u - k) / √((u - k) ^ 2 + (δseq m) ^ 2)) * deriv f u :=
        funext fun u ↦ (hq_d u).deriv
      exact heq ▸ hq_cont_in
    have hcompat : ∀ u, deriv (q m) u = deriv (η m) u * deriv f u := fun u ↦ by
      rw [(hq_d u).deriv, (hη_d1 u).deriv]
    exact finiteMinSol_smooth_entropy_ineq hf hf'' hTop hBot hy c hη_cd hη'' hq_cd hcompat hφ
  have hts_comp : IsCompact (tsupport φ) := hφ.isSmoothCompactTestOn.hasCompactSupport.isCompact
  have hts_sub : tsupport φ ⊆ Ioi (0 : ℝ) ×ˢ univ := hφ.isSmoothCompactTestOn.tsupport_subset
  by_cases hts_empty : tsupport φ = ∅
  · have hφ0 : ∀ p, φ p = 0 := fun p ↦ eq_zero_of_notMem_tsupport (by simp [hts_empty])
    have hdt0 : ∀ p : ℝ × ℝ, deriv (fun s ↦ φ (s, p.2)) p.1 = 0 := fun p ↦ by
      simp [show (fun s ↦ φ (s, p.2)) = 0 from funext fun _ ↦ hφ0 _]
    have hdx0 : ∀ p : ℝ × ℝ, deriv (fun w ↦ φ (p.1, w)) p.2 = 0 := fun p ↦ by
      simp [show (fun w ↦ φ (p.1, w)) = 0 from funext fun _ ↦ hφ0 _]
    simp [hdt0, hdx0]
  have hδ0 : Tendsto δseq atTop (𝓝 0) := tendsto_inv_atTop_zero.comp
    (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
  have hη_tend : ∀ u : ℝ, Tendsto (fun m ↦ η m u) atTop (𝓝 |u - k|) := fun u ↦ by
    have hsq : Tendsto (fun m ↦ (u - k) ^ 2 + (δseq m) ^ 2) atTop (𝓝 ((u - k) ^ 2 + 0 ^ 2)) :=
      tendsto_const_nhds.add (hδ0.pow 2)
    simpa [Function.comp_def, η, Real.sqrt_sq_eq_abs] using
      (Real.continuous_sqrt.tendsto _).comp hsq
  have hq_tend : ∀ u : ℝ, Tendsto (fun m ↦ q m u) atTop (𝓝 (kruzkovFlux f k u)) := fun u ↦ by
    have hfk : kruzkovFlux f k u =
        ∫ s in k..u, (if k ≤ u then deriv f s else -deriv f s) := by
      rw [kruzkovFlux_apply]
      split_ifs with hku
      · exact (intervalIntegral.integral_deriv_eq_sub
          (fun s _ ↦ hf1.differentiable one_ne_zero s)
          ((hf1.continuous_deriv le_rfl).intervalIntegrable _ _)).symm
      · rw [intervalIntegral.integral_neg, intervalIntegral.integral_deriv_eq_sub
          (fun s _ ↦ hf1.differentiable one_ne_zero s)
          ((hf1.continuous_deriv le_rfl).intervalIntegrable _ _)]
        ring
    rw [hfk]
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (bound := fun s ↦ |deriv f s|) ?_ ?_
      ((hf1.continuous_deriv le_rfl).abs.intervalIntegrable _ _) ?_
    · refine Eventually.of_forall fun m ↦ ?_
      have hpos : ∀ s : ℝ, 0 < (s - k) ^ 2 + (δseq m) ^ 2 := fun s ↦ by
        have := hδ_pos m; positivity
      exact (((continuous_id.sub continuous_const).div
        ((((continuous_id.sub continuous_const).pow 2).add continuous_const).sqrt)
        fun s ↦ (Real.sqrt_pos.mpr (hpos s)).ne').mul
        (hf1.continuous_deriv le_rfl)).aestronglyMeasurable
    · refine Eventually.of_forall fun m ↦ Eventually.of_forall fun s _ ↦ ?_
      rw [Real.norm_eq_abs, abs_mul]
      have hle1 : |(s - k) / √((s - k) ^ 2 + (δseq m) ^ 2)| ≤ 1 := by
        have hpos : 0 < (s - k) ^ 2 + (δseq m) ^ 2 := by have := hδ_pos m; positivity
        rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr hpos), div_le_one (Real.sqrt_pos.mpr hpos),
          ← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (δseq m)])
      exact mul_le_of_le_one_left (abs_nonneg _) hle1
    · have hne_k : ∀ᵐ s ∂volume, s ≠ k := ae_iff.mpr (by simp)
      filter_upwards [hne_k] with s hs_ne hs_mem
      have hrt : Tendsto (fun m ↦ √((s - k) ^ 2 + (δseq m) ^ 2)) atTop (𝓝 |s - k|) := hη_tend s
      have habs_ne : |s - k| ≠ 0 := abs_ne_zero.mpr (sub_ne_zero.mpr hs_ne)
      have hlim : Tendsto (fun m ↦ (s - k) / √((s - k) ^ 2 + (δseq m) ^ 2) * deriv f s) atTop
          (𝓝 ((s - k) / |s - k| * deriv f s)) :=
        (tendsto_const_nhds.div hrt habs_ne).mul tendsto_const_nhds
      rw [mem_uIoc] at hs_mem
      split_ifs with hku
      · have hs_gt : k < s := by
          rcases hs_mem with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact h1
          · exact False.elim (lt_irrefl k (hku.trans_lt (by linarith)))
        have hval : (s - k) / |s - k| * deriv f s = deriv f s := by
          rw [abs_of_pos (sub_pos.mpr hs_gt), div_self (sub_ne_zero.mpr hs_gt.ne'), one_mul]
        rwa [hval] at hlim
      · push Not at hku
        have hs_lt : s < k := by
          rcases hs_mem with ⟨h1, h2⟩ | ⟨_, h2⟩
          · linarith
          · exact lt_of_le_of_ne h2 hs_ne
        have hval : (s - k) / |s - k| * deriv f s = -deriv f s := by
          rw [abs_of_neg (sub_neg.mpr hs_lt), div_neg, div_self (sub_ne_zero.mpr hs_lt.ne)]
          ring
        rwa [hval] at hlim
  have hts_ne : (tsupport φ).Nonempty := ne_empty_iff_nonempty.mp hts_empty
  obtain ⟨p_min, hp_min, hp_min_le⟩ := hts_comp.exists_isMinOn hts_ne continuous_fst.continuousOn
  obtain ⟨p_max, hp_max, hp_max_ge⟩ := hts_comp.exists_isMaxOn hts_ne continuous_fst.continuousOn
  obtain ⟨Rφ, hRφ⟩ := hts_comp.isBounded.subset_closedBall (0 : ℝ × ℝ)
  let t₁ : ℝ := p_min.1 / 2
  let t₂ : ℝ := p_max.1 + 1
  let K : ℝ := max Rφ 0 + 1
  have ht₁ : 0 < t₁ := half_pos (hts_sub hp_min).1
  let Kbox : Set (ℝ × ℝ) := Icc t₁ t₂ ×ˢ Icc (-K) K
  have hKbox_comp : IsCompact Kbox := isCompact_Icc.prod isCompact_Icc
  have hφ_sub : tsupport φ ⊆ Kbox := fun p hp ↦ by
    have h1 : p_min.1 ≤ p.1 := hp_min_le hp
    have h2 : p.1 ≤ p_max.1 := hp_max_ge hp
    have h3 : |p.2| ≤ Rφ := by
      have hm := hRφ hp
      rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs,
        Real.norm_eq_abs] at hm
      exact (le_max_right _ _).trans hm
    have hpos : 0 < p_min.1 := (hts_sub hp_min).1
    exact ⟨⟨by dsimp only [t₁]; linarith, by dsimp only [t₂]; linarith⟩,
      ⟨by dsimp only [K]; linarith [(abs_le.mp h3).1, le_max_left Rφ 0],
       by dsimp only [K]; linarith [(abs_le.mp h3).2, le_max_left Rφ 0]⟩⟩
  have hmeas_sol := measurable_finiteMinSol hL1 y c
  have hdt_c : Continuous (fun p : ℝ × ℝ ↦ deriv (fun s ↦ φ (s, p.2)) p.1) := by
    have heq : (fun p : ℝ × ℝ ↦ deriv (fun s ↦ φ (s, p.2)) p.1) = fun p ↦ fderiv ℝ φ p (1, 0) :=
      funext (deriv_fst_eq_fderiv hφ1)
    rw [heq]; fun_prop
  have hdx_c : Continuous (fun p : ℝ × ℝ ↦ deriv (fun w ↦ φ (p.1, w)) p.2) := by
    have heq : (fun p : ℝ × ℝ ↦ deriv (fun w ↦ φ (p.1, w)) p.2) = fun p ↦ fderiv ℝ φ p (0, 1) :=
      funext (deriv_snd_eq_fderiv hφ1)
    rw [heq]; fun_prop
  have hex_v : ∀ j : Fin (n + 1), ∃ Mv : ℝ, ∀ p ∈ Kbox,
      |finiteMinBranchVel L y j p.1 p.2| ≤ Mv := fun j ↦
    hKbox_comp.exists_bound_of_continuousOn
      ((hL1.continuous_deriv le_rfl).comp_continuousOn (ContinuousOn.div
        (continuousOn_snd.sub continuousOn_const) continuousOn_fst
        fun p hp ↦ (ht₁.trans_le hp.1.1).ne'))
  choose Mv hMv using hex_v
  let Msol : ℝ := max (Finset.univ.sup' Finset.univ_nonempty Mv) 0
  have hMsol : ∀ p ∈ Kbox, |finiteMinSol L y c p.1 p.2| ≤ Msol := fun p hp ↦
    (hMv (finiteMinArg L y c p.1 p.2) p hp).trans
      ((Finset.le_sup' Mv (Finset.mem_univ _)).trans (le_max_left _ _))
  let Rbd : ℝ := Msol + |k| + 1
  obtain ⟨Mf', hMf'⟩ := (isCompact_Icc (a := -Rbd) (b := Rbd)).exists_bound_of_continuousOn
    (hf1.continuous_deriv le_rfl).continuousOn
  obtain ⟨Mdt, hMdt⟩ := hKbox_comp.exists_bound_of_continuousOn hdt_c.continuousOn
  obtain ⟨Mdx, hMdx⟩ := hKbox_comp.exists_bound_of_continuousOn hdx_c.continuousOn
  let B : ℝ := (Rbd + 1) * max Mdt 0 + (max Mf' 0 * Rbd) * max Mdx 0
  have hlim_int : Tendsto (fun m ↦ ∫ p in Ioi (0 : ℝ) ×ˢ univ,
      (η m (finiteMinSol L y c p.1 p.2) * deriv (fun s ↦ φ (s, p.2)) p.1 +
        q m (finiteMinSol L y c p.1 p.2) * deriv (fun w ↦ φ (p.1, w)) p.2)) atTop
      (𝓝 (∫ p in Ioi (0 : ℝ) ×ˢ univ,
        (|finiteMinSol L y c p.1 p.2 - k| * deriv (fun s ↦ φ (s, p.2)) p.1 +
          kruzkovFlux f k (finiteMinSol L y c p.1 p.2) *
            deriv (fun w ↦ φ (p.1, w)) p.2))) := by
    refine tendsto_integral_of_dominated_convergence (Kbox.indicator fun _ ↦ B) ?_
      (((integrableOn_const (C := B) hKbox_comp.measure_lt_top.ne
        ).integrable_indicator hKbox_comp.measurableSet).integrableOn) ?_ ?_
    · intro m
      have hη_c : Continuous (η m) :=
        (((continuous_id.sub continuous_const).pow 2).add continuous_const).sqrt
      have hpos : ∀ s : ℝ, 0 < (s - k) ^ 2 + (δseq m) ^ 2 := fun s ↦ by
        have := hδ_pos m; positivity
      have hq_in_c : Continuous (fun s ↦
          ((s - k) / √((s - k) ^ 2 + (δseq m) ^ 2)) * deriv f s) :=
        ((continuous_id.sub continuous_const).div
          ((((continuous_id.sub continuous_const).pow 2).add continuous_const).sqrt)
          fun s ↦ (Real.sqrt_pos.mpr (hpos s)).ne').mul (hf1.continuous_deriv le_rfl)
      have hq_c : Continuous (q m) := continuous_iff_continuousAt.mpr fun u ↦
        (intervalIntegral.integral_hasDerivAt_right (hq_in_c.intervalIntegrable _ _)
          (hq_in_c.stronglyMeasurableAtFilter volume (𝓝 u)) hq_in_c.continuousAt).continuousAt
      exact (((hη_c.measurable.comp hmeas_sol).mul hdt_c.measurable).add
        ((hq_c.measurable.comp hmeas_sol).mul hdx_c.measurable)).aestronglyMeasurable
    · intro m
      refine Eventually.of_forall fun p ↦ ?_
      by_cases hp : p ∈ Kbox
      · rw [indicator_of_mem hp]
        set u := finiteMinSol L y c p.1 p.2
        have hu_bd : |u| ≤ Msol := hMsol p hp
        have huk : |u - k| ≤ Rbd := (abs_sub u k).trans (by dsimp only [Rbd]; linarith)
        have hη_bd : |η m u| ≤ Rbd + 1 := by
          rw [abs_of_nonneg (Real.sqrt_nonneg _)]
          calc √((u - k) ^ 2 + (δseq m) ^ 2)
              ≤ √((Rbd + 1) ^ 2) := Real.sqrt_le_sqrt (by
                have h1 : (u - k) ^ 2 ≤ Rbd ^ 2 := by nlinarith [abs_le.mp huk, abs_nonneg (u - k)]
                have h2 : (δseq m) ^ 2 ≤ 1 := by nlinarith [hδ_pos m, hδ_le1 m]
                have h3 : 0 ≤ Rbd := by dsimp only [Rbd, Msol]; positivity
                nlinarith)
            _ = Rbd + 1 := Real.sqrt_sq (by dsimp only [Rbd, Msol]; positivity)
        have hq_bd : |q m u| ≤ max Mf' 0 * Rbd := by
          have hpt : ∀ s ∈ uIoc k u,
              ‖((s - k) / √((s - k) ^ 2 + (δseq m) ^ 2)) * deriv f s‖ ≤ max Mf' 0 := fun s hs ↦ by
            have hs_mem : s ∈ Icc (-Rbd) Rbd := by
              have h1 := uIoc_subset_uIcc hs; rw [mem_uIcc] at h1
              have hu_le := abs_le.mp hu_bd; dsimp only [Rbd]
              rcases h1 with ⟨a, b⟩ | ⟨a, b⟩ <;> constructor <;>
                linarith [le_abs_self k, neg_abs_le k, abs_nonneg k, hu_le.1, hu_le.2]
            rw [Real.norm_eq_abs, abs_mul]
            have hle1 : |(s - k) / √((s - k) ^ 2 + (δseq m) ^ 2)| ≤ 1 := by
              have hpos : 0 < (s - k) ^ 2 + (δseq m) ^ 2 := by have := hδ_pos m; positivity
              rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr hpos),
                div_le_one (Real.sqrt_pos.mpr hpos), ← Real.sqrt_sq_eq_abs]
              exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (δseq m)])
            exact (mul_le_of_le_one_left (abs_nonneg _) hle1).trans
              ((hMf' s hs_mem).trans (le_max_left _ _))
          have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hpt
          rw [Real.norm_eq_abs] at hnorm
          exact hnorm.trans (mul_le_mul_of_nonneg_left huk (le_max_right _ _))
        have hdt_bd : |deriv (fun s ↦ φ (s, p.2)) p.1| ≤ max Mdt 0 :=
          (hMdt p hp).trans (le_max_left Mdt 0)
        have hdx_bd : |deriv (fun w ↦ φ (p.1, w)) p.2| ≤ max Mdx 0 :=
          (hMdx p hp).trans (le_max_left Mdx 0)
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
          exact mul_le_mul hη_bd hdt_bd (abs_nonneg _) (by dsimp only [Rbd, Msol]; positivity)
        · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
          exact mul_le_mul hq_bd hdx_bd (abs_nonneg _)
            (mul_nonneg (le_max_right _ _) (by dsimp only [Rbd, Msol]; positivity))
      · rw [indicator_of_notMem hp]
        have hnot : p ∉ tsupport φ := fun hm ↦ hp (hφ_sub hm)
        have hfd0 := fderiv_eq_zero_of_notMem_tsupport hnot
        have hdt0 : deriv (fun s ↦ φ (s, p.2)) p.1 = 0 := by
          rw [deriv_fst_eq_fderiv hφ1 p, hfd0]; simp
        have hdx0 : deriv (fun w ↦ φ (p.1, w)) p.2 = 0 := by
          rw [deriv_snd_eq_fderiv hφ1 p, hfd0]; simp
        simp [hdt0, hdx0]
    · refine Eventually.of_forall fun p ↦ ?_
      exact ((hη_tend _).mul tendsto_const_nhds).add ((hq_tend _).mul tendsto_const_nhds)
  exact ge_of_tendsto hlim_int (Eventually.of_forall hη_ineq)

end FiniteMinKruzkov

/-! ### Section 2: Space-Time Measurability of Argmins and `laxOleinikSol` -/

section Measurability

/-- Joint measurability of `p ↦ if 0 < p.1 then laxOleinikMinArg L U₀ p.1 p.2 else 0` via
lower semicontinuity of `y_-` on `(0, ∞) × ℝ`. -/
theorem measurable_laxOleinikMinArg {L U₀ : ℝ → ℝ} {M : NNReal} {C : ℝ}
    (hL_cont : Continuous L) (hU₀ : LipschitzWith M U₀)
    (hL : ∀ v, ((M : ℝ) + 1) * |v| - C ≤ L v) :
    Measurable (fun p : ℝ × ℝ ↦ if 0 < p.1 then laxOleinikMinArg L U₀ p.1 p.2 else 0) := by
  have hU_cont : ContinuousOn (fun p : ℝ × ℝ ↦ laxOleinikValue L U₀ p.1 p.2)
      (Ioi (0 : ℝ) ×ˢ univ) := continuousOn_laxOleinikValue hL_cont hU₀ hL
  refine measurable_of_Iic fun a ↦ ?_
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.1 ∧ laxOleinikMinArg L U₀ p.1 p.2 ≤ a}
  have hS_meas : MeasurableSet S := by
    have hS_eq : S = (Ioi (0 : ℝ) ×ˢ univ) ∩ closure S := by
      refine Subset.antisymm (fun p hp ↦ ⟨⟨hp.1, trivial⟩, subset_closure hp⟩) ?_
      rintro ⟨t, x⟩ ⟨⟨ht, _⟩, hcl⟩
      rw [mem_closure_iff_seq_limit] at hcl
      obtain ⟨p_seq, hp_mem, hp_lim⟩ := hcl
      have ht_lim : Tendsto (fun m ↦ (p_seq m).1) atTop (𝓝 t) :=
        continuous_fst.continuousAt.tendsto.comp hp_lim
      have hx_lim : Tendsto (fun m ↦ (p_seq m).2) atTop (𝓝 x) :=
        continuous_snd.continuousAt.tendsto.comp hp_lim
      obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (ht_lim.eventually (Ioo_mem_nhds (half_lt_self ht)
        (lt_add_of_pos_right t one_pos)))
      obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (hx_lim.eventually (Ioo_mem_nhds
        (sub_lt_self x one_pos) (lt_add_of_pos_right x one_pos)))
      let N := max N₁ N₂
      let R : ℝ := |x| + 1 + (t + 1) * (L 0 + C)
      have hmem_Icc : ∀ m ≥ N, laxOleinikMinArg L U₀ (p_seq m).1 (p_seq m).2 ∈ Icc (-R) R := by
        intro m hm
        have ht_m := hN₁ m ((le_max_left _ _).trans hm)
        have hx_m := hN₂ m ((le_max_right _ _).trans hm)
        have hrad := (laxOleinikArgmin_compact_nonempty hL_cont hU₀ hL (hp_mem m).1
          (p_seq m).2).2.2 _ (laxOleinikMinArg_mem hL_cont hU₀ hL (hp_mem m).1 (p_seq m).2)
        have hLC : 0 ≤ L 0 + C := by have := hL 0; simp only [abs_zero, mul_zero] at this; linarith
        have hx_bd : |(p_seq m).2| ≤ |x| + 1 := abs_le.mpr
          ⟨by linarith [neg_abs_le x, hx_m.1], by linarith [le_abs_self x, hx_m.2]⟩
        have hy_bd : |laxOleinikMinArg L U₀ (p_seq m).1 (p_seq m).2| ≤ R := by
          have h1 : (p_seq m).1 * (L 0 + C) ≤ (t + 1) * (L 0 + C) :=
            mul_le_mul_of_nonneg_right ht_m.2.le hLC
          have h2 : |laxOleinikMinArg L U₀ (p_seq m).1 (p_seq m).2| - |(p_seq m).2| ≤
              |(p_seq m).2 - laxOleinikMinArg L U₀ (p_seq m).1 (p_seq m).2| := by
            rw [abs_sub_comm]; exact abs_sub_abs_le_abs_sub _ _
          dsimp only [R]; linarith
        exact abs_le.mp hy_bd
      obtain ⟨yStar, _, φ, hφ_mono, hy_lim⟩ := isCompact_Icc.tendsto_subseq
        (fun k ↦ hmem_Icc (k + N) (Nat.le_add_left N k))
      have hp_sub : Tendsto (fun k ↦ p_seq (φ k + N)) atTop (𝓝 (t, x)) :=
        hp_lim.comp (tendsto_atTop_mono (fun k ↦ Nat.le_add_right (φ k) N) hφ_mono.tendsto_atTop)
      have hG_lim : Tendsto (fun k ↦ laxOleinikFunctional L U₀ (p_seq (φ k + N)).1
          (p_seq (φ k + N)).2 (laxOleinikMinArg L U₀ (p_seq (φ k + N)).1 (p_seq (φ k + N)).2))
          atTop (𝓝 (laxOleinikFunctional L U₀ t x yStar)) := by
        have ht_s : Tendsto (fun k ↦ (p_seq (φ k + N)).1) atTop (𝓝 t) :=
          continuous_fst.continuousAt.tendsto.comp hp_sub
        have hx_s : Tendsto (fun k ↦ (p_seq (φ k + N)).2) atTop (𝓝 x) :=
          continuous_snd.continuousAt.tendsto.comp hp_sub
        exact (hU₀.continuous.tendsto yStar |>.comp hy_lim).add
          (ht_s.mul ((hL_cont.tendsto _).comp ((hx_s.sub hy_lim).div ht_s ht.ne')))
      have hU_lim : Tendsto (fun k ↦ laxOleinikValue L U₀ (p_seq (φ k + N)).1 (p_seq (φ k + N)).2)
          atTop (𝓝 (laxOleinikValue L U₀ t x)) :=
        (hU_cont.continuousAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨ht, trivial⟩)).tendsto.comp
          hp_sub
      have heq_seq : ∀ k, laxOleinikFunctional L U₀ (p_seq (φ k + N)).1 (p_seq (φ k + N)).2
          (laxOleinikMinArg L U₀ (p_seq (φ k + N)).1 (p_seq (φ k + N)).2) =
          laxOleinikValue L U₀ (p_seq (φ k + N)).1 (p_seq (φ k + N)).2 := fun k ↦
        laxOleinikMinArg_mem hL_cont hU₀ hL (hp_mem (φ k + N)).1 (p_seq (φ k + N)).2
      have hmem_star : yStar ∈ laxOleinikArgmin L U₀ t x :=
        tendsto_nhds_unique (by simpa only [heq_seq] using hG_lim) hU_lim
      have hy_le_a : yStar ≤ a := le_of_tendsto hy_lim
        (Eventually.of_forall fun k ↦ (hp_mem (φ k + N)).2)
      exact ⟨ht, (laxOleinikMinArg_le_of_mem hL_cont hU₀ hL ht hmem_star).1.trans hy_le_a⟩
    rw [hS_eq]
    exact (isOpen_Ioi.prod isOpen_univ).measurableSet.inter isClosed_closure.measurableSet
  have hpre : (fun p : ℝ × ℝ ↦ if 0 < p.1 then laxOleinikMinArg L U₀ p.1 p.2 else 0) ⁻¹' Iic a =
      S ∪ (if 0 ≤ a then {p : ℝ × ℝ | ¬ 0 < p.1} else ∅) := by
    ext p; simp only [mem_preimage, mem_Iic, mem_union, S, mem_ofPred_eq]
    by_cases hp : 0 < p.1
    · split_ifs <;> simp [hp]
    · split_ifs with ha <;> simp [hp, ha, not_lt.mp hp]
  rw [hpre]
  refine hS_meas.union ?_
  split_ifs
  · exact (measurableSet_lt measurable_const measurable_fst).compl
  · exact MeasurableSet.empty

/-- Joint measurability of `p ↦ if 0 < p.1 then laxOleinikMaxArg L U₀ p.1 p.2 else 0` via
upper semicontinuity of `y_+` on `(0, ∞) × ℝ`. -/
theorem measurable_laxOleinikMaxArg {L U₀ : ℝ → ℝ} {M : NNReal} {C : ℝ}
    (hL_cont : Continuous L) (hU₀ : LipschitzWith M U₀)
    (hL : ∀ v, ((M : ℝ) + 1) * |v| - C ≤ L v) :
    Measurable (fun p : ℝ × ℝ ↦ if 0 < p.1 then laxOleinikMaxArg L U₀ p.1 p.2 else 0) := by
  have hU_cont : ContinuousOn (fun p : ℝ × ℝ ↦ laxOleinikValue L U₀ p.1 p.2)
      (Ioi (0 : ℝ) ×ˢ univ) := continuousOn_laxOleinikValue hL_cont hU₀ hL
  refine measurable_of_Ici fun a ↦ ?_
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.1 ∧ a ≤ laxOleinikMaxArg L U₀ p.1 p.2}
  have hS_meas : MeasurableSet S := by
    have hS_eq : S = (Ioi (0 : ℝ) ×ˢ univ) ∩ closure S := by
      refine Subset.antisymm (fun p hp ↦ ⟨⟨hp.1, trivial⟩, subset_closure hp⟩) ?_
      rintro ⟨t, x⟩ ⟨⟨ht, _⟩, hcl⟩
      rw [mem_closure_iff_seq_limit] at hcl
      obtain ⟨p_seq, hp_mem, hp_lim⟩ := hcl
      have ht_lim : Tendsto (fun m ↦ (p_seq m).1) atTop (𝓝 t) :=
        continuous_fst.continuousAt.tendsto.comp hp_lim
      have hx_lim : Tendsto (fun m ↦ (p_seq m).2) atTop (𝓝 x) :=
        continuous_snd.continuousAt.tendsto.comp hp_lim
      obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (ht_lim.eventually (Ioo_mem_nhds (half_lt_self ht)
        (lt_add_of_pos_right t one_pos)))
      obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (hx_lim.eventually (Ioo_mem_nhds
        (sub_lt_self x one_pos) (lt_add_of_pos_right x one_pos)))
      let N := max N₁ N₂
      let R : ℝ := |x| + 1 + (t + 1) * (L 0 + C)
      have hmem_Icc : ∀ m ≥ N, laxOleinikMaxArg L U₀ (p_seq m).1 (p_seq m).2 ∈ Icc (-R) R := by
        intro m hm
        have ht_m := hN₁ m ((le_max_left _ _).trans hm)
        have hx_m := hN₂ m ((le_max_right _ _).trans hm)
        have hrad := (laxOleinikArgmin_compact_nonempty hL_cont hU₀ hL (hp_mem m).1
          (p_seq m).2).2.2 _ (laxOleinikMaxArg_mem hL_cont hU₀ hL (hp_mem m).1 (p_seq m).2)
        have hLC : 0 ≤ L 0 + C := by have := hL 0; simp only [abs_zero, mul_zero] at this; linarith
        have hx_bd : |(p_seq m).2| ≤ |x| + 1 := abs_le.mpr
          ⟨by linarith [neg_abs_le x, hx_m.1], by linarith [le_abs_self x, hx_m.2]⟩
        have hy_bd : |laxOleinikMaxArg L U₀ (p_seq m).1 (p_seq m).2| ≤ R := by
          have h1 : (p_seq m).1 * (L 0 + C) ≤ (t + 1) * (L 0 + C) :=
            mul_le_mul_of_nonneg_right ht_m.2.le hLC
          have h2 : |laxOleinikMaxArg L U₀ (p_seq m).1 (p_seq m).2| - |(p_seq m).2| ≤
              |(p_seq m).2 - laxOleinikMaxArg L U₀ (p_seq m).1 (p_seq m).2| := by
            rw [abs_sub_comm]; exact abs_sub_abs_le_abs_sub _ _
          dsimp only [R]; linarith
        exact abs_le.mp hy_bd
      obtain ⟨yStar, _, φ, hφ_mono, hy_lim⟩ := isCompact_Icc.tendsto_subseq
        (fun k ↦ hmem_Icc (k + N) (Nat.le_add_left N k))
      have hp_sub : Tendsto (fun k ↦ p_seq (φ k + N)) atTop (𝓝 (t, x)) :=
        hp_lim.comp (tendsto_atTop_mono (fun k ↦ Nat.le_add_right (φ k) N) hφ_mono.tendsto_atTop)
      have hG_lim : Tendsto (fun k ↦ laxOleinikFunctional L U₀ (p_seq (φ k + N)).1
          (p_seq (φ k + N)).2 (laxOleinikMaxArg L U₀ (p_seq (φ k + N)).1 (p_seq (φ k + N)).2))
          atTop (𝓝 (laxOleinikFunctional L U₀ t x yStar)) := by
        have ht_s : Tendsto (fun k ↦ (p_seq (φ k + N)).1) atTop (𝓝 t) :=
          continuous_fst.continuousAt.tendsto.comp hp_sub
        have hx_s : Tendsto (fun k ↦ (p_seq (φ k + N)).2) atTop (𝓝 x) :=
          continuous_snd.continuousAt.tendsto.comp hp_sub
        exact (hU₀.continuous.tendsto yStar |>.comp hy_lim).add
          (ht_s.mul ((hL_cont.tendsto _).comp ((hx_s.sub hy_lim).div ht_s ht.ne')))
      have hU_lim : Tendsto (fun k ↦ laxOleinikValue L U₀ (p_seq (φ k + N)).1 (p_seq (φ k + N)).2)
          atTop (𝓝 (laxOleinikValue L U₀ t x)) :=
        (hU_cont.continuousAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨ht, trivial⟩)).tendsto.comp
          hp_sub
      have heq_seq : ∀ k, laxOleinikFunctional L U₀ (p_seq (φ k + N)).1 (p_seq (φ k + N)).2
          (laxOleinikMaxArg L U₀ (p_seq (φ k + N)).1 (p_seq (φ k + N)).2) =
          laxOleinikValue L U₀ (p_seq (φ k + N)).1 (p_seq (φ k + N)).2 := fun k ↦
        laxOleinikMaxArg_mem hL_cont hU₀ hL (hp_mem (φ k + N)).1 (p_seq (φ k + N)).2
      have hmem_star : yStar ∈ laxOleinikArgmin L U₀ t x :=
        tendsto_nhds_unique (by simpa only [heq_seq] using hG_lim) hU_lim
      have ha_le : a ≤ yStar := ge_of_tendsto hy_lim
        (Eventually.of_forall fun k ↦ (hp_mem (φ k + N)).2)
      exact ⟨ht, ha_le.trans (laxOleinikMinArg_le_of_mem hL_cont hU₀ hL ht hmem_star).2⟩
    rw [hS_eq]
    exact (isOpen_Ioi.prod isOpen_univ).measurableSet.inter isClosed_closure.measurableSet
  have hpre : (fun p : ℝ × ℝ ↦ if 0 < p.1 then laxOleinikMaxArg L U₀ p.1 p.2 else 0) ⁻¹' Ici a =
      S ∪ (if a ≤ 0 then {p : ℝ × ℝ | ¬ 0 < p.1} else ∅) := by
    ext p; simp only [mem_preimage, mem_Ici, mem_union, S, mem_ofPred_eq]
    by_cases hp : 0 < p.1
    · split_ifs <;> simp [hp]
    · split_ifs with ha <;> simp [hp, ha, not_lt.mp hp]
  rw [hpre]
  refine hS_meas.union ?_
  split_ifs
  · exact (measurableSet_lt measurable_const measurable_fst).compl
  · exact MeasurableSet.empty

/-- Joint Borel measurability of `p ↦ if 0 < p.1 then laxOleinikSol L U₀ p.1 p.2 else 0`. -/
theorem measurable_laxOleinikSol {L U₀ : ℝ → ℝ} {M : NNReal} {C : ℝ}
    (hL1 : ContDiff ℝ 1 L) (hU₀ : LipschitzWith M U₀)
    (hL : ∀ v, ((M : ℝ) + 1) * |v| - C ≤ L v) :
    Measurable (fun p : ℝ × ℝ ↦ if 0 < p.1 then laxOleinikSol L U₀ p.1 p.2 else 0) := by
  have hy_m := measurable_laxOleinikMinArg hL1.continuous hU₀ hL
  have hmain : Measurable (fun p : ℝ × ℝ ↦
      deriv L ((p.2 - (if 0 < p.1 then laxOleinikMinArg L U₀ p.1 p.2 else 0)) / p.1)) :=
    (hL1.continuous_deriv le_rfl).measurable.comp ((measurable_snd.sub hy_m).div measurable_fst)
  have heq : (fun p : ℝ × ℝ ↦ if 0 < p.1 then laxOleinikSol L U₀ p.1 p.2 else 0) =
      fun p ↦ if 0 < p.1 then
        deriv L ((p.2 - (if 0 < p.1 then laxOleinikMinArg L U₀ p.1 p.2 else 0)) / p.1) else 0 := by
    ext p; by_cases hp : 0 < p.1 <;> simp [hp, laxOleinikSol_apply]
  rw [heq]
  exact Measurable.ite (measurableSet_lt measurable_const measurable_fst) hmain measurable_const

/-- Almost everywhere on `(0, ∞) × ℝ`, the minimal and maximal Lax–Oleinik argmins coincide. -/
theorem ae_laxOleinikMinArg_eq_maxArg {L U₀ : ℝ → ℝ} {M : NNReal} {C : ℝ}
    (hL_cont : Continuous L) (hL_sc : StrictConvexOn ℝ univ L) (hU₀ : LipschitzWith M U₀)
    (hL : ∀ v, ((M : ℝ) + 1) * |v| - C ≤ L v) :
    ∀ᵐ p ∂volume.restrict (Ioi (0 : ℝ) ×ˢ univ),
      laxOleinikMinArg L U₀ p.1 p.2 = laxOleinikMaxArg L U₀ p.1 p.2 := by
  let ym : ℝ × ℝ → ℝ := fun p ↦ if 0 < p.1 then laxOleinikMinArg L U₀ p.1 p.2 else 0
  let yM : ℝ × ℝ → ℝ := fun p ↦ if 0 < p.1 then laxOleinikMaxArg L U₀ p.1 p.2 else 0
  have hmeas_eq : MeasurableSet {p : ℝ × ℝ | ym p = yM p} :=
    measurableSet_eq_fun (measurable_laxOleinikMinArg hL_cont hU₀ hL)
      (measurable_laxOleinikMaxArg hL_cont hU₀ hL)
  have hprod_eq : (volume : Measure (ℝ × ℝ)).restrict (Ioi (0 : ℝ) ×ˢ univ) =
      (volume.restrict (Ioi (0 : ℝ))).prod volume := by
    rw [Measure.volume_eq_prod, ← Measure.restrict_prod_eq_prod_univ]
  have hae_prod : ∀ᵐ p ∂(volume.restrict (Ioi (0 : ℝ))).prod volume, ym p = yM p := by
    rw [Measure.ae_prod_iff_ae_ae hmeas_eq]
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    have hcnt := countable_laxOleinikMinArg_ne_maxArg hL_cont hL_sc hU₀ hL ht
    have hnull : volume {x : ℝ | laxOleinikMinArg L U₀ t x ≠ laxOleinikMaxArg L U₀ t x} = 0 :=
      hcnt.measure_zero volume
    have hae_x : ∀ᵐ x ∂volume, laxOleinikMinArg L U₀ t x = laxOleinikMaxArg L U₀ t x := by
      rw [ae_iff]; simpa [not_not] using hnull
    exact hae_x.mono fun x hx ↦ by simp [ym, yM, ht, hx]
  rw [← hprod_eq] at hae_prod
  filter_upwards [hae_prod, ae_restrict_mem (isOpen_Ioi.prod isOpen_univ).measurableSet] with
    p hp hpos
  have hp1 : 0 < p.1 := hpos.1
  simpa [ym, yM, hp1] using hp

end Measurability

/-! ### Section 3: Kružkov Entropy Inequality for `laxOleinikSol` (`f'' > 0`) -/

section LaxOleinikKruzkov

/-- For any continuous scalar flux `f` and `k ∈ ℝ`, `kruzkovFlux f k` is continuous on `ℝ`. -/
theorem continuous_kruzkovFlux {f : ℝ → ℝ} (hf : Continuous f) (k : ℝ) :
    Continuous (kruzkovFlux f k) := by
  rw [continuous_iff_continuousAt]
  intro u
  rcases lt_trichotomy u k with hlt | rfl | hgt
  · have hEq : kruzkovFlux f k =ᶠ[𝓝 u] fun v ↦ f k - f v :=
      Filter.eventually_of_mem (Iio_mem_nhds hlt) fun v hv ↦ by
        simp [kruzkovFlux_apply, not_le.mpr hv]
    exact ((continuous_const.sub hf).continuousAt).congr hEq.symm
  · rw [Metric.continuousAt_iff]
    intro ε hε
    obtain ⟨δ, hδ, hcont⟩ := Metric.continuousAt_iff.mp hf.continuousAt ε hε
    refine ⟨δ, hδ, fun v hv ↦ ?_⟩
    have hval : |kruzkovFlux f u v - kruzkovFlux f u u| = |f v - f u| := by
      rw [kruzkovFlux_self, sub_zero, kruzkovFlux_apply]
      split_ifs <;> simp [abs_sub_comm]
    rw [Real.dist_eq, hval]
    exact hcont hv
  · have hEq : kruzkovFlux f k =ᶠ[𝓝 u] fun v ↦ f v - f k :=
      Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun v hv ↦ by
        simp [kruzkovFlux_apply, hv.le]
    exact ((hf.sub continuous_const).continuousAt).congr hEq.symm

/-- A sequence in a compact interval `Icc a b` whose every convergent subsequence has limit `l`
converges to `l`. -/
lemma tendsto_of_mem_Icc_of_subseq_eq {a b l : ℝ} {u : ℕ → ℝ} (hu : ∀ m, u m ∈ Icc a b)
    (hsub : ∀ (φ : ℕ → ℕ) (z : ℝ), StrictMono φ → Tendsto (u ∘ φ) atTop (𝓝 z) → z = l) :
    Tendsto u atTop (𝓝 l) := by
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot; push Not at hnot
  obtain ⟨ε, hε, hfreq⟩ := hnot
  have hfreq' : ∃ᶠ m in atTop, ε ≤ dist (u m) l := by
    rw [frequently_atTop]; exact hfreq
  obtain ⟨φ, hφ_mono, hφ_ge⟩ := extraction_of_frequently_atTop hfreq'
  obtain ⟨z, _, ψ, hψ_mono, hz_lim⟩ := isCompact_Icc.tendsto_subseq (fun k ↦ hu (φ k))
  have hz_eq : z = l := hsub (φ ∘ ψ) z (hφ_mono.comp hψ_mono) hz_lim
  have hdist_lim : Tendsto (fun k ↦ dist (u (φ (ψ k))) l) atTop (𝓝 (dist z l)) :=
    hz_lim.dist tendsto_const_nhds
  have hge : ε ≤ dist z l := ge_of_tendsto hdist_lim (Eventually.of_forall fun k ↦ hφ_ge (ψ k))
  rw [hz_eq, dist_self] at hge
  linarith

/-- **Grid-limit Kružkov entropy inequality**: for any superlinear $C^2$ flux `f` with
`deriv (deriv f) u > 0` everywhere and any Lipschitz `U₀`, `laxOleinikSol` satisfies the 1D
Kružkov entropy inequality for every `k ∈ ℝ` and every non-negative `φ ∈ C_c^∞((0, ∞) × ℝ)`. -/
theorem laxOleinikSol_kruzkov_entropy_ineq_of_deriv2_pos {f U₀ : ℝ → ℝ} {M : NNReal}
    (hf : ContDiff ℝ 2 f) (hf'' : ∀ u, 0 < deriv (deriv f) u)
    (hTop : Tendsto (deriv f) atTop atTop) (hBot : Tendsto (deriv f) atBot atBot)
    (hU₀ : LipschitzWith M U₀) (k : ℝ) {φ : ℝ × ℝ → ℝ}
    (hφ : IsNonnegSmoothCompactTestOn (Ioi (0 : ℝ) ×ˢ univ) φ) :
    0 ≤ ∫ p in Ioi (0 : ℝ) ×ˢ univ,
      (|laxOleinikSol (scalarLegendre f) U₀ p.1 p.2 - k| * deriv (fun s ↦ φ (s, p.2)) p.1 +
        kruzkovFlux f k (laxOleinikSol (scalarLegendre f) U₀ p.1 p.2) *
          deriv (fun w ↦ φ (p.1, w)) p.2) := by
  let L := scalarLegendre f
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have hfc : StrictConvexOn ℝ univ f :=
    (strictMono_of_deriv_pos hf'').strictConvexOn_univ_of_deriv hf.continuous
  have hL1 : ContDiff ℝ 1 L := contDiff_scalarLegendre hf1 hfc hTop hBot
  have hLsc : StrictConvexOn ℝ univ L := strictConvexOn_scalarLegendre hf1 hfc hTop hBot
  obtain ⟨C, hC⟩ := exists_linear_le_scalarLegendre hf1 hfc hTop hBot ((M : ℝ) + 1)
  have hφ1 : ContDiff ℝ 1 φ := hφ.isSmoothCompactTestOn.contDiff.of_le (by simp)
  have hts_comp : IsCompact (tsupport φ) := hφ.isSmoothCompactTestOn.hasCompactSupport.isCompact
  have hts_sub : tsupport φ ⊆ Ioi (0 : ℝ) ×ˢ univ := hφ.isSmoothCompactTestOn.tsupport_subset
  by_cases hts_empty : tsupport φ = ∅
  · have hφ0 : ∀ p, φ p = 0 := fun p ↦ eq_zero_of_notMem_tsupport (by simp [hts_empty])
    have hdt0 : ∀ p : ℝ × ℝ, deriv (fun s ↦ φ (s, p.2)) p.1 = 0 := fun p ↦ by
      simp [show (fun s ↦ φ (s, p.2)) = 0 from funext fun _ ↦ hφ0 _]
    have hdx0 : ∀ p : ℝ × ℝ, deriv (fun w ↦ φ (p.1, w)) p.2 = 0 := fun p ↦ by
      simp [show (fun w ↦ φ (p.1, w)) = 0 from funext fun _ ↦ hφ0 _]
    simp [hdt0, hdx0]
  have hts_ne : (tsupport φ).Nonempty := ne_empty_iff_nonempty.mp hts_empty
  obtain ⟨p_min, hp_min, hp_min_le⟩ := hts_comp.exists_isMinOn hts_ne continuous_fst.continuousOn
  obtain ⟨p_max, hp_max, hp_max_ge⟩ := hts_comp.exists_isMaxOn hts_ne continuous_fst.continuousOn
  obtain ⟨Rφ, hRφ⟩ := hts_comp.isBounded.subset_closedBall (0 : ℝ × ℝ)
  let t₁ : ℝ := p_min.1 / 2
  let t₂ : ℝ := p_max.1 + 1
  let K : ℝ := max Rφ 0 + 1
  have ht₁ : 0 < t₁ := half_pos (hts_sub hp_min).1
  have hLC : 0 ≤ L 0 + C := by have := hC 0; simp only [abs_zero, mul_zero] at this; linarith
  let Kbox : Set (ℝ × ℝ) := Icc t₁ t₂ ×ˢ Icc (-K) K
  have hKbox_comp : IsCompact Kbox := isCompact_Icc.prod isCompact_Icc
  have hφ_sub : tsupport φ ⊆ Kbox := fun p hp ↦ by
    have h1 : p_min.1 ≤ p.1 := hp_min_le hp
    have h2 : p.1 ≤ p_max.1 := hp_max_ge hp
    have h3 : |p.2| ≤ Rφ := by
      have hm := hRφ hp
      rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs,
        Real.norm_eq_abs] at hm
      exact (le_max_right _ _).trans hm
    have hpos : 0 < p_min.1 := (hts_sub hp_min).1
    exact ⟨⟨by dsimp only [t₁]; linarith, by dsimp only [t₂]; linarith⟩,
      ⟨by dsimp only [K]; linarith [(abs_le.mp h3).1, le_max_left Rφ 0],
       by dsimp only [K]; linarith [(abs_le.mp h3).2, le_max_left Rφ 0]⟩⟩
  let R : ℝ := K + t₂ * (L 0 + C) + 2
  have hR_pos : 0 < R := by
    have ht₂_nn : 0 ≤ t₂ := by
      have hpmax : 0 < p_max.1 := (hts_sub hp_max).1
      dsimp only [t₂]; linarith
    have hK_pos : 0 < K := by dsimp only [K]; positivity
    dsimp only [R]; positivity
  have harg_in_R : ∀ p ∈ Kbox, ∀ z ∈ laxOleinikArgmin L U₀ p.1 p.2, z ∈ Icc (-R) R :=
    fun p hp z hz ↦ by
      have hrad := (laxOleinikArgmin_compact_nonempty hL1.continuous hU₀ hC
        (ht₁.trans_le hp.1.1) p.2).2.2 z hz
      have h1 : p.1 * (L 0 + C) ≤ t₂ * (L 0 + C) := mul_le_mul_of_nonneg_right hp.1.2 hLC
      have h2 : |p.2| ≤ K := abs_le.mpr hp.2
      have h3 : |z| ≤ R := by
        have htri : |z| - |p.2| ≤ |p.2 - z| := by
          rw [abs_sub_comm]; exact abs_sub_abs_le_abs_sub _ _
        dsimp only [R]; linarith
      exact abs_le.mp h3
  let yGrid : (m : ℕ) → Fin (m + 2) → ℝ :=
    fun m i ↦ -R + (2 * R / ((m : ℝ) + 1)) * (i.val : ℝ)
  let cGrid : (m : ℕ) → Fin (m + 2) → ℝ := fun m i ↦ U₀ (yGrid m i)
  have hyGrid_sm : ∀ m, StrictMono (yGrid m) := fun m i j hij ↦ by
    dsimp only [yGrid]
    have hstep : 0 < 2 * R / ((m : ℝ) + 1) := by positivity
    have hlt : (i.val : ℝ) < (j.val : ℝ) := Nat.cast_lt.mpr (Fin.lt_def.mp hij)
    nlinarith
  have hyGrid_mem : ∀ m (i : Fin (m + 2)), yGrid m i ∈ Icc (-R) R := fun m i ↦ by
    dsimp only [yGrid]
    have hle : (i.val : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast Nat.lt_succ_iff.mp i.isLt
    have hden : 0 < (m : ℝ) + 1 := by positivity
    constructor
    · have : 0 ≤ 2 * R / ((m : ℝ) + 1) * (i.val : ℝ) := by positivity
      linarith
    · have h1 : 2 * R / ((m : ℝ) + 1) * (i.val : ℝ) ≤ 2 * R := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hden]; nlinarith
      linarith
  have hineq_m : ∀ m, 0 ≤ ∫ p in Ioi (0 : ℝ) ×ˢ univ,
      (|finiteMinSol L (yGrid m) (cGrid m) p.1 p.2 - k| * deriv (fun s ↦ φ (s, p.2)) p.1 +
        kruzkovFlux f k (finiteMinSol L (yGrid m) (cGrid m) p.1 p.2) *
          deriv (fun w ↦ φ (p.1, w)) p.2) :=
    fun m ↦ finiteMinSol_kruzkov_entropy_ineq hf hf'' hTop hBot (hyGrid_sm m) (cGrid m) k hφ
  let Vbd : ℝ := (K + R) / t₁
  obtain ⟨Mvel, hMvel⟩ := (isCompact_Icc (a := -Vbd) (b := Vbd)).exists_bound_of_continuousOn
    (hL1.continuous_deriv le_rfl).continuousOn
  let Msol : ℝ := max Mvel 0
  have hMsol_m : ∀ m, ∀ p ∈ Kbox, |finiteMinSol L (yGrid m) (cGrid m) p.1 p.2| ≤ Msol := by
    intro m p hp
    have hgi := hyGrid_mem m (finiteMinArg L (yGrid m) (cGrid m) p.1 p.2)
    have hpx : |p.2| ≤ K := abs_le.mpr hp.2
    have hgy : |yGrid m (finiteMinArg L (yGrid m) (cGrid m) p.1 p.2)| ≤ R := abs_le.mpr hgi
    have hv_bd : |(p.2 - yGrid m (finiteMinArg L (yGrid m) (cGrid m) p.1 p.2)) / p.1| ≤ Vbd := by
      have hp1 : 0 < p.1 := ht₁.trans_le hp.1.1
      rw [abs_div, abs_of_pos hp1]
      calc |p.2 - yGrid m (finiteMinArg L (yGrid m) (cGrid m) p.1 p.2)| / p.1
          ≤ (K + R) / p.1 := div_le_div_of_nonneg_right
            ((abs_sub _ _).trans (by linarith)) hp1.le
        _ ≤ (K + R) / t₁ := div_le_div_of_nonneg_left (by positivity) ht₁ hp.1.1
    rw [finiteMinSol_apply, finiteMinBranchVel_apply]
    exact (hMvel _ (abs_le.mp hv_bd)).trans (le_max_left Mvel 0)
  have hdt_c : Continuous (fun p : ℝ × ℝ ↦ deriv (fun s ↦ φ (s, p.2)) p.1) := by
    have heq : (fun p : ℝ × ℝ ↦ deriv (fun s ↦ φ (s, p.2)) p.1) = fun p ↦ fderiv ℝ φ p (1, 0) :=
      funext (deriv_fst_eq_fderiv hφ1)
    rw [heq]; fun_prop
  have hdx_c : Continuous (fun p : ℝ × ℝ ↦ deriv (fun w ↦ φ (p.1, w)) p.2) := by
    have heq : (fun p : ℝ × ℝ ↦ deriv (fun w ↦ φ (p.1, w)) p.2) = fun p ↦ fderiv ℝ φ p (0, 1) :=
      funext (deriv_snd_eq_fderiv hφ1)
    rw [heq]; fun_prop
  obtain ⟨Mdt, hMdt⟩ := hKbox_comp.exists_bound_of_continuousOn hdt_c.continuousOn
  obtain ⟨Mdx, hMdx⟩ := hKbox_comp.exists_bound_of_continuousOn hdx_c.continuousOn
  obtain ⟨Mf, hMf⟩ := (isCompact_Icc (a := -Msol) (b := Msol)).exists_bound_of_continuousOn
    hf1.continuous.continuousOn
  let B : ℝ := (Msol + |k|) * max Mdt 0 + (max Mf 0 + |f k|) * max Mdx 0
  have hkf_c : Continuous (kruzkovFlux f k) := continuous_kruzkovFlux hf1.continuous k
  have hae_uniq := ae_laxOleinikMinArg_eq_maxArg hL1.continuous hLsc hU₀ hC
  have hlim_int : Tendsto (fun m ↦ ∫ p in Ioi (0 : ℝ) ×ˢ univ,
      (|finiteMinSol L (yGrid m) (cGrid m) p.1 p.2 - k| * deriv (fun s ↦ φ (s, p.2)) p.1 +
        kruzkovFlux f k (finiteMinSol L (yGrid m) (cGrid m) p.1 p.2) *
          deriv (fun w ↦ φ (p.1, w)) p.2)) atTop
      (𝓝 (∫ p in Ioi (0 : ℝ) ×ˢ univ,
        (|laxOleinikSol L U₀ p.1 p.2 - k| * deriv (fun s ↦ φ (s, p.2)) p.1 +
          kruzkovFlux f k (laxOleinikSol L U₀ p.1 p.2) * deriv (fun w ↦ φ (p.1, w)) p.2))) := by
    refine tendsto_integral_of_dominated_convergence (Kbox.indicator fun _ ↦ B) ?_
      (((integrableOn_const (C := B) hKbox_comp.measure_lt_top.ne
        ).integrable_indicator hKbox_comp.measurableSet).integrableOn) ?_ ?_
    · intro m
      have hmeas_m := measurable_finiteMinSol hL1 (yGrid m) (cGrid m)
      exact (((continuous_abs.measurable.comp (hmeas_m.sub measurable_const)).mul
        hdt_c.measurable).add
        ((hkf_c.measurable.comp hmeas_m).mul hdx_c.measurable)).aestronglyMeasurable
    · intro m
      refine Eventually.of_forall fun p ↦ ?_
      by_cases hp : p ∈ Kbox
      · rw [indicator_of_mem hp]
        set u := finiteMinSol L (yGrid m) (cGrid m) p.1 p.2
        have hu_bd : |u| ≤ Msol := hMsol_m m p hp
        have h1 : |u - k| ≤ Msol + |k| := (abs_sub u k).trans (by linarith)
        have h2 : |kruzkovFlux f k u| ≤ max Mf 0 + |f k| := by
          have habs : |kruzkovFlux f k u| = |f u - f k| := by
            rw [kruzkovFlux_apply]; split_ifs <;> simp [abs_sub_comm]
          rw [habs]
          exact (abs_sub (f u) (f k)).trans (add_le_add
            ((hMf u (abs_le.mp hu_bd)).trans (le_max_left Mf 0)) le_rfl)
        have hdt_bd : |deriv (fun s ↦ φ (s, p.2)) p.1| ≤ max Mdt 0 :=
          (hMdt p hp).trans (le_max_left Mdt 0)
        have hdx_bd : |deriv (fun w ↦ φ (p.1, w)) p.2| ≤ max Mdx 0 :=
          (hMdx p hp).trans (le_max_left Mdx 0)
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_abs]
          exact mul_le_mul h1 hdt_bd (abs_nonneg _) (by dsimp only [Msol]; positivity)
        · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
          exact mul_le_mul h2 hdx_bd (abs_nonneg _) (by positivity)
      · rw [indicator_of_notMem hp]
        have hnot : p ∉ tsupport φ := fun hm ↦ hp (hφ_sub hm)
        have hfd0 := fderiv_eq_zero_of_notMem_tsupport hnot
        have hdt0 : deriv (fun s ↦ φ (s, p.2)) p.1 = 0 := by
          rw [deriv_fst_eq_fderiv hφ1 p, hfd0]; simp
        have hdx0 : deriv (fun w ↦ φ (p.1, w)) p.2 = 0 := by
          rw [deriv_snd_eq_fderiv hφ1 p, hfd0]; simp
        simp [hdt0, hdx0]
    · filter_upwards [hae_uniq, ae_restrict_mem (isOpen_Ioi.prod isOpen_univ).measurableSet] with
        p hp_uniq hp_pos
      by_cases hp : p ∈ Kbox
      · set yStar := laxOleinikMinArg L U₀ p.1 p.2
        have hyStar_mem : yStar ∈ laxOleinikArgmin L U₀ p.1 p.2 :=
          laxOleinikMinArg_mem hL1.continuous hU₀ hC hp_pos.1 p.2
        have hyStar_R : yStar ∈ Icc (-R) R := harg_in_R p hp yStar hyStar_mem
        have hex_i : ∀ m : ℕ, ∃ i : Fin (m + 2),
            |yGrid m i - yStar| ≤ 2 * R / ((m : ℝ) + 1) := fun m ↦ by
          let step : ℝ := 2 * R / ((m : ℝ) + 1)
          have hstep : 0 < step := by dsimp only [step]; positivity
          let k_nat : ℕ := min (m + 1) (Nat.floor ((yStar + R) / step))
          refine ⟨⟨k_nat, Nat.lt_succ_of_le (Nat.min_le_left _ _)⟩, ?_⟩
          have hnn : 0 ≤ (yStar + R) / step := div_nonneg (by linarith [hyStar_R.1]) hstep.le
          have htop : (yStar + R) / step ≤ (m : ℝ) + 1 := by
            rw [div_le_iff₀ hstep]; dsimp only [step]
            have hden : ((m : ℝ) + 1) ≠ 0 := by positivity
            have hmul : 2 * R / ((m : ℝ) + 1) * ((m : ℝ) + 1) = 2 * R := by field_simp
            linarith [hyStar_R.2]
          have hfl_le : Nat.floor ((yStar + R) / step) ≤ m + 1 := by
            have hcast : ((Nat.floor ((yStar + R) / step) : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by
              have h1 := (Nat.floor_le hnn).trans htop
              simpa [Nat.cast_add, Nat.cast_one] using h1
            exact_mod_cast hcast
          have hk_eq : k_nat = Nat.floor ((yStar + R) / step) := Nat.min_eq_right hfl_le
          have h1 : (k_nat : ℝ) ≤ (yStar + R) / step := by rw [hk_eq]; exact Nat.floor_le hnn
          have h2 : (yStar + R) / step < (k_nat : ℝ) + 1 := by
            rw [hk_eq]; exact Nat.lt_floor_add_one _
          have hval : yGrid m ⟨k_nat, Nat.lt_succ_of_le (Nat.min_le_left _ _)⟩ - yStar =
              step * (k_nat : ℝ) - (yStar + R) := by dsimp only [yGrid, step]; ring
          rw [hval, abs_le]
          exact ⟨by have := (div_lt_iff₀ hstep).mp h2; linarith,
            by have := (le_div_iff₀ hstep).mp h1; linarith⟩
        choose i_fn hi_fn using hex_i
        have hi_lim : Tendsto (fun m ↦ yGrid m (i_fn m)) atTop (𝓝 yStar) := by
          rw [Metric.tendsto_atTop]; intro ε hε
          obtain ⟨N, hN⟩ := exists_nat_gt (2 * R / ε)
          refine ⟨N, fun m hm ↦ ?_⟩
          rw [Real.dist_eq]
          refine (hi_fn m).trans_lt ?_
          have hden : 0 < (m : ℝ) + 1 := by positivity
          rw [div_lt_iff₀ hden]
          have hmR : 2 * R / ε < (m : ℝ) + 1 :=
            hN.trans_le (by exact_mod_cast (Nat.le_succ N).trans (Nat.succ_le_succ hm))
          linarith [(div_lt_iff₀ hε).mp hmR]
        let ym : ℕ → ℝ := fun m ↦ yGrid m (finiteMinArg L (yGrid m) (cGrid m) p.1 p.2)
        have hG_cont_y : Continuous (laxOleinikFunctional L U₀ p.1 p.2) :=
          hU₀.continuous.add (continuous_const.mul
            (hL1.continuous.comp ((continuous_const.sub continuous_id).div_const p.1)))
        have hym_lim : Tendsto ym atTop (𝓝 yStar) := by
          refine tendsto_of_mem_Icc_of_subseq_eq (fun m ↦ hyGrid_mem m _)
            fun ψ z hψ_mono hz_lim ↦ ?_
          have hGz_lim : Tendsto (fun k ↦ laxOleinikFunctional L U₀ p.1 p.2 (ym (ψ k))) atTop
              (𝓝 (laxOleinikFunctional L U₀ p.1 p.2 z)) := (hG_cont_y.tendsto z).comp hz_lim
          have hGi_lim : Tendsto
              (fun k ↦ laxOleinikFunctional L U₀ p.1 p.2 (yGrid (ψ k) (i_fn (ψ k))))
              atTop (𝓝 (laxOleinikValue L U₀ p.1 p.2)) := by
            have h1 := (hG_cont_y.tendsto yStar).comp (hi_lim.comp hψ_mono.tendsto_atTop)
            rwa [mem_laxOleinikArgmin_iff.mp hyStar_mem] at h1
          have hle_seq : ∀ k, laxOleinikValue L U₀ p.1 p.2 ≤
              laxOleinikFunctional L U₀ p.1 p.2 (ym (ψ k)) ∧
              laxOleinikFunctional L U₀ p.1 p.2 (ym (ψ k)) ≤
                laxOleinikFunctional L U₀ p.1 p.2 (yGrid (ψ k) (i_fn (ψ k))) := fun k ↦ by
            constructor
            · exact laxOleinikValue_le hU₀ hC hp_pos.1 p.2 (ym (ψ k))
            · have hbr := finiteMinBranch_finiteMinArg L (yGrid (ψ k)) (cGrid (ψ k)) p.1 p.2
              have hinf : finiteMinValue L (yGrid (ψ k)) (cGrid (ψ k)) p.1 p.2 ≤
                  finiteMinBranch L (yGrid (ψ k)) (cGrid (ψ k)) (i_fn (ψ k)) p.1 p.2 :=
                Finset.inf'_le _ (Finset.mem_univ _)
              rw [← hbr] at hinf
              simpa [ym, finiteMinBranch_apply, cGrid, laxOleinikFunctional_apply] using hinf
          have hGz_eq : laxOleinikFunctional L U₀ p.1 p.2 z = laxOleinikValue L U₀ p.1 p.2 :=
            le_antisymm (le_of_tendsto_of_tendsto hGz_lim hGi_lim
              (Eventually.of_forall fun k ↦ (hle_seq k).2))
              (ge_of_tendsto hGz_lim (Eventually.of_forall fun k ↦ (hle_seq k).1))
          have hz_mem : z ∈ laxOleinikArgmin L U₀ p.1 p.2 := hGz_eq
          have hbd_z := laxOleinikMinArg_le_of_mem hL1.continuous hU₀ hC hp_pos.1 hz_mem
          linarith [hp_uniq, hbd_z.1, hbd_z.2]
        have hu_lim : Tendsto (fun m ↦ finiteMinSol L (yGrid m) (cGrid m) p.1 p.2) atTop
            (𝓝 (laxOleinikSol L U₀ p.1 p.2)) := by
          have heq : (fun m ↦ finiteMinSol L (yGrid m) (cGrid m) p.1 p.2) =
              fun m ↦ deriv L ((p.2 - ym m) / p.1) := funext fun m ↦ rfl
          rw [heq, laxOleinikSol_apply]
          exact ((hL1.continuous_deriv le_rfl).tendsto _).comp
            ((tendsto_const_nhds.sub hym_lim).div_const p.1)
        exact ((((hu_lim.sub tendsto_const_nhds).abs).mul tendsto_const_nhds).add
          (((hkf_c.tendsto _).comp hu_lim).mul tendsto_const_nhds))
      · have hnot : p ∉ tsupport φ := fun hm ↦ hp (hφ_sub hm)
        have hfd0 := fderiv_eq_zero_of_notMem_tsupport hnot
        have hdt0 : deriv (fun s ↦ φ (s, p.2)) p.1 = 0 := by
          rw [deriv_fst_eq_fderiv hφ1 p, hfd0]; simp
        have hdx0 : deriv (fun w ↦ φ (p.1, w)) p.2 = 0 := by
          rw [deriv_snd_eq_fderiv hφ1 p, hfd0]; simp
        simp [hdt0, hdx0]
  exact ge_of_tendsto hlim_int (Eventually.of_forall hineq_m)

end LaxOleinikKruzkov

end TauCeti.PDE
