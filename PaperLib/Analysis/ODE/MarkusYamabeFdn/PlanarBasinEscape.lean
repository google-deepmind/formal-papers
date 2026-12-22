/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.MarkusYamabeFdn.TransversalMonotonicity

/-!
# Planar Poincaré–Bendixson Limit Set and Frontier Basin Escape

This module develops transversal $\omega$-limit uniqueness, forward/backward trapping from
consecutive crossings, and two-sided escape to infinity on the frontier of the basin of attraction
$\partial\mathcal{A}(p_0)$ for $C^1$ Hurwitz vector fields on $\mathbb{R}^2$, under standard Lean
axioms (`propext`, `Classical.choice`, and `Quot.sound`):

* `omegaLimitSet_inter_transversalSegment_subsingleton`
* `escapesToInfinity_of_mem_frontier_regionOfAttraction`

## References

* Pranav Agarwal, Gheorghe Craciun, Abhishek Deshpande, Jiaxin Jin, *Extinction in Reaction
  Network Models*, arXiv:2601.08801 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped Manifold NNReal

namespace PaperLib.Analysis.ODE.MarkusYamabeFdn.PlanarBasinEscape

open PaperLib.Analysis.ODE.MarkusYamabeFdn.HurwitzInjectivityBendixson
open PaperLib.Analysis.ODE.MarkusYamabeFdn.HalfReebExclusion
open PaperLib.Analysis.ODE.MarkusYamabeFdn.RescaledFlow
open PaperLib.Analysis.ODE.MarkusYamabeFdn.TransversalMonotonicity

private lemma planarDot_eq (u v : ℝ × ℝ) : planarDot u v = u.1 * v.1 + u.2 * v.2 := rfl

private lemma exists_transversal_crossing_near {V : ℝ × ℝ → ℝ × ℝ} (hV : ContDiff ℝ 1 V)
    {w : ℝ × ℝ} (hw : V w ≠ 0) {δ' c_dot : ℝ}
    (hpos : ∀ p ∈ Metric.closedBall w (δ' * ‖(-(V w).2, (V w).1)‖),
      c_dot ≤ planarDot (V p) (V w))
    (hc_dot : 0 < c_dot)
    {γ : ℝ → ℝ × ℝ} (hγ : PaperLib.ODE.IsTwoSidedODESol V Set.univ (γ 0) γ)
    {p₀ : ℝ × ℝ} {s₀ : ℝ} (hs₀ : s₀ ∈ Icc (-δ') δ')
    (hp₀ : p₀ = w + s₀ • (-(V w).2, (V w).1))
    {ε_s : ℝ} (hε_s : 0 < ε_s)
    (hs₀_margin : s₀ - ε_s ∈ Icc (-δ') δ' ∧ s₀ + ε_s ∈ Icc (-δ') δ') :
    ∃ η ρ : ℝ, 0 < η ∧ 0 < ρ ∧ ∀ t : ℝ, dist (γ t) p₀ < ρ →
      ∃ t' ∈ Ioo (t - η) (t + η), ∃ s' ∈ Icc (-δ') δ',
        γ t' = w + s' • (-(V w).2, (V w).1) ∧ |s' - s₀| < ε_s := by
  let n : ℝ × ℝ := (-(V w).2, (V w).1)
  have hn0 : n ≠ 0 := by
    intro h; apply hw; ext
    · simpa [n] using congrArg Prod.snd h
    · have := congrArg Prod.fst h; simp only [n, Prod.fst_zero, neg_eq_zero] at this; exact this
  have hn_pos : 0 < ‖n‖ := norm_pos_iff.mpr hn0
  let f : ℝ × ℝ → ℝ := fun p ↦ planarDot (V p) (V w)
  have hf_cont : Continuous f :=
    ((continuous_fst.comp hV.continuous).mul continuous_const).add
      ((continuous_snd.comp hV.continuous).mul continuous_const)
  have hp₀_ball : p₀ ∈ Metric.closedBall w (δ' * ‖n‖) := by
    rw [hp₀, mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (abs_le.mpr hs₀) hn_pos.le
  obtain ⟨r₁, hr₁, hball_pos⟩ := Metric.continuousAt_iff.mp hf_cont.continuousAt (c_dot / 2)
    (half_pos hc_dot)
  have hr₁_half : ∀ p ∈ Metric.closedBall p₀ (r₁ / 2), c_dot / 2 ≤ f p := fun p hp ↦ by
    have h1 := hball_pos (mem_closedBall.mp hp |>.trans_lt (half_lt_self hr₁))
    rw [Real.dist_eq, abs_lt] at h1
    linarith [hpos p₀ hp₀_ball, h1.1]
  let K : Set (ℝ × ℝ) := Metric.closedBall p₀ (r₁ / 2)
  have hK : IsCompact K := isCompact_closedBall p₀ (r₁ / 2)
  obtain ⟨M_V, hM_V⟩ := (hK.image hV.continuous).isBounded.subset_closedBall 0
  set M := max (‖(0 : ℝ × ℝ)‖ + M_V) 1
  have hM : 0 < M := by positivity
  have hV_bd : ∀ p ∈ K, ‖V p‖ ≤ M := fun p hp ↦ by
    have := mem_closedBall_zero_iff.mp (hM_V ⟨p, hp, rfl⟩)
    exact this.trans (by linarith [le_max_left (‖(0 : ℝ × ℝ)‖ + M_V) 1, norm_zero (E := ℝ × ℝ)])
  set η := min (r₁ / (4 * M)) (ε_s * ‖n‖ / (4 * M))
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  have hηM_r : η * M ≤ r₁ / 4 := by
    calc η * M ≤ (r₁ / (4 * M)) * M := mul_le_mul_of_nonneg_right (min_le_left _ _) hM.le
      _ = r₁ / 4 := by field_simp [hM.ne']
  have hηM_s : η * M ≤ ε_s * ‖n‖ / 4 := by
    calc η * M ≤ (ε_s * ‖n‖ / (4 * M)) * M := mul_le_mul_of_nonneg_right (min_le_right _ _) hM.le
      _ = ε_s * ‖n‖ / 4 := by field_simp [hM.ne']
  set vw_norm := |(V w).1| + |(V w).2| + 1
  have hvw_pos : 0 < vw_norm := by positivity
  set ρ := min (r₁ / 4) (min (ε_s * ‖n‖ / 4) (c_dot * η / (4 * vw_norm)))
  have hρ : 0 < ρ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  refine ⟨η, ρ, hη, hρ, fun t ht ↦ ?_⟩
  let ℓ : ℝ × ℝ → ℝ := fun q ↦ planarDot (q - w) (V w)
  have h_trap : ∀ u ∈ Icc (t - η) (t + η), γ u ∈ K := by
    intro u hu
    by_contra hnot
    let S_bad := {x ∈ Icc 0 η | γ (t + x) ∉ K ∨ γ (t - x) ∉ K}
    have hS_ne : S_bad.Nonempty := by
      rcases le_or_gt t u with htu | hut
      · exact ⟨u - t, ⟨sub_nonneg.mpr htu, by linarith [hu.2]⟩, Or.inl (by simpa)⟩
      · exact ⟨t - u, ⟨sub_nonneg.mpr hut.le, by linarith [hu.1]⟩, Or.inr (by simpa)⟩
    have hK_open : IsOpen (Kᶜ) := isClosed_closedBall.isOpen_compl
    set x₀ := sInf S_bad
    have hx₀_mem : x₀ ∈ Icc 0 η :=
      ⟨le_csInf hS_ne fun _ h ↦ h.1.1,
        (csInf_le (⟨0, fun _ h ↦ h.1.1⟩ : BddBelow S_bad) hS_ne.some_mem).trans
          hS_ne.some_mem.1.2⟩
    -- Actually simpler: x₀ = sInf S_bad is ≤ any element of S_bad, and γ t ∈ interior K!
    have hγt_int : γ t ∈ Metric.ball p₀ (r₁ / 4) := by
      rw [mem_ball]; exact ht.trans_le (min_le_left _ _)
    have hx₀_pos : 0 < x₀ := by
      have h1 : IsOpen {x : ℝ | dist (γ (t + x)) p₀ < r₁ / 2 ∧ dist (γ (t - x)) p₀ < r₁ / 2} :=
        (isOpen_lt ((continuous_dist.comp ((hγ.continuous.comp (continuous_const.add
          continuous_id)).prodMk continuous_const))) continuous_const).inter
          (isOpen_lt ((continuous_dist.comp ((hγ.continuous.comp (continuous_const.sub
            continuous_id)).prodMk continuous_const))) continuous_const)
      have h0_mem : (0 : ℝ) ∈
          {x : ℝ | dist (γ (t + x)) p₀ < r₁ / 2 ∧ dist (γ (t - x)) p₀ < r₁ / 2} := by
        simp only [mem_ofPred_eq, add_zero, sub_zero]
        exact ⟨ht.trans_le ((min_le_left _ _).trans (by linarith [hr₁])),
          ht.trans_le ((min_le_left _ _).trans (by linarith [hr₁]))⟩
      obtain ⟨δ₀, hδ₀, hδ₀_ball⟩ := Metric.isOpen_iff.mp h1 0 h0_mem
      refine lt_of_lt_of_le hδ₀ (le_csInf hS_ne fun x hx ↦ ?_)
      by_contra hlt
      have hmem_ball : x ∈ Metric.ball (0 : ℝ) δ₀ := mem_ball.mpr
        (by rw [Real.dist_eq, sub_zero, abs_of_nonneg hx.1.1]; exact lt_of_not_ge hlt)
      have hmem := hδ₀_ball hmem_ball
      rcases hx.2 with hbad | hbad
      · exact hbad (mem_closedBall.mpr hmem.1.le)
      · exact hbad (mem_closedBall.mpr hmem.2.le)
    have h_stay_pos : ∀ x ∈ Ico 0 x₀, γ (t + x) ∈ K := fun x hx ↦ by
      by_contra hbad
      have hS_lb : BddBelow S_bad := ⟨0, fun _ h ↦ h.1.1⟩
      exact (not_lt_of_ge (csInf_le hS_lb ⟨⟨hx.1, hx.2.le.trans hx₀_mem.2⟩, Or.inl hbad⟩)) hx.2
    have h_stay_neg : ∀ x ∈ Ico 0 x₀, γ (t - x) ∈ K := fun x hx ↦ by
      by_contra hbad
      have hS_lb : BddBelow S_bad := ⟨0, fun _ h ↦ h.1.1⟩
      exact (not_lt_of_ge (csInf_le hS_lb ⟨⟨hx.1, hx.2.le.trans hx₀_mem.2⟩, Or.inr hbad⟩)) hx.2
    have h_stay_x0_pos : γ (t + x₀) ∈ K := by
      have hlim : Tendsto (fun x ↦ γ (t + x)) (𝓝[<] x₀) (𝓝 (γ (t + x₀))) :=
        (hγ.continuous.comp (continuous_const.add continuous_id)).continuousAt.tendsto.mono_left
          nhdsWithin_le_nhds
      refine isClosed_closedBall.mem_of_tendsto hlim ?_
      filter_upwards [Ico_mem_nhdsLT hx₀_pos] with x hx
      exact h_stay_pos x hx
    have h_stay_x0_neg : γ (t - x₀) ∈ K := by
      have hlim : Tendsto (fun x ↦ γ (t - x)) (𝓝[<] x₀) (𝓝 (γ (t - x₀))) :=
        (hγ.continuous.comp (continuous_const.sub continuous_id)).continuousAt.tendsto.mono_left
          nhdsWithin_le_nhds
      refine isClosed_closedBall.mem_of_tendsto hlim ?_
      filter_upwards [Ico_mem_nhdsLT hx₀_pos] with x hx
      exact h_stay_neg x hx
    have hmv_pos : ‖γ (t + x₀) - γ t‖ ≤ M * x₀ := by
      have h1 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun x ↦ γ (t + x)) (f' := fun x ↦ V (γ (t + x)))
        (fun x _ ↦ by
          simpa [Function.comp_def] using
            ((hγ.hasDerivAt (t + x)).scomp x ((hasDerivAt_id' x).const_add t)).hasDerivWithinAt)
        (fun x hx ↦ by
          rcases eq_or_lt_of_le hx.2 with rfl | hx_lt
          · exact hV_bd _ h_stay_x0_pos
          · exact hV_bd _ (h_stay_pos x ⟨hx.1, hx_lt⟩))
        (convex_Icc 0 x₀) (left_mem_Icc.mpr hx₀_pos.le) (right_mem_Icc.mpr hx₀_pos.le)
      simpa [Real.norm_of_nonneg hx₀_pos.le, mul_comm] using h1
    have hmv_neg : ‖γ (t - x₀) - γ t‖ ≤ M * x₀ := by
      have h1 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun x ↦ γ (t - x)) (f' := fun x ↦ -V (γ (t - x)))
        (fun x _ ↦ by
          simpa [Function.comp_def] using
            ((hγ.hasDerivAt (t - x)).scomp x
              ((hasDerivAt_const x t).sub (hasDerivAt_id' x))).hasDerivWithinAt)
        (fun x hx ↦ by
          rw [norm_neg]
          rcases eq_or_lt_of_le hx.2 with rfl | hx_lt
          · exact hV_bd _ h_stay_x0_neg
          · exact hV_bd _ (h_stay_neg x ⟨hx.1, hx_lt⟩))
        (convex_Icc 0 x₀) (left_mem_Icc.mpr hx₀_pos.le) (right_mem_Icc.mpr hx₀_pos.le)
      simpa [Real.norm_of_nonneg hx₀_pos.le, mul_comm] using h1
    have hρ_le_r : ρ ≤ r₁ / 4 := min_le_left _ _
    have hMx₀_le : M * x₀ ≤ r₁ / 4 :=
      (mul_le_mul_of_nonneg_left hx₀_mem.2 hM.le).trans (by rw [mul_comm]; exact hηM_r)
    have hx₀_lt_pos : dist (γ (t + x₀)) p₀ < r₁ / 2 := by
      calc dist (γ (t + x₀)) p₀ ≤ ‖γ (t + x₀) - γ t‖ + dist (γ t) p₀ := by
            simpa [dist_eq_norm] using dist_triangle (γ (t + x₀)) (γ t) p₀
        _ < M * x₀ + ρ := add_lt_add_of_le_of_lt hmv_pos ht
        _ ≤ r₁ / 2 := by linarith [hMx₀_le, hρ_le_r]
    have hx₀_lt_neg : dist (γ (t - x₀)) p₀ < r₁ / 2 := by
      calc dist (γ (t - x₀)) p₀ ≤ ‖γ (t - x₀) - γ t‖ + dist (γ t) p₀ := by
            simpa [dist_eq_norm] using dist_triangle (γ (t - x₀)) (γ t) p₀
        _ < M * x₀ + ρ := add_lt_add_of_le_of_lt hmv_neg ht
        _ ≤ r₁ / 2 := by linarith [hMx₀_le, hρ_le_r]
    have hopen : IsOpen {x : ℝ | dist (γ (t + x)) p₀ < r₁ / 2 ∧ dist (γ (t - x)) p₀ < r₁ / 2} :=
      (isOpen_lt ((continuous_dist.comp ((hγ.continuous.comp (continuous_const.add
        continuous_id)).prodMk continuous_const))) continuous_const).inter
        (isOpen_lt ((continuous_dist.comp ((hγ.continuous.comp (continuous_const.sub
          continuous_id)).prodMk continuous_const))) continuous_const)
    obtain ⟨δ₁, hδ₁, hδ₁_ball⟩ := Metric.isOpen_iff.mp hopen x₀ ⟨hx₀_lt_pos, hx₀_lt_neg⟩
    obtain ⟨x_bad, hx_bad_mem, hx_bad_lt⟩ :=
      exists_lt_of_csInf_lt hS_ne (lt_add_of_pos_right x₀ hδ₁)
    have hx_le : x₀ ≤ x_bad := csInf_le ⟨0, fun _ h ↦ h.1.1⟩ hx_bad_mem
    have hgood := hδ₁_ball (mem_ball.mpr
      (by rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx_le)]; linarith))
    rcases hx_bad_mem.2 with hbad | hbad
    · exact hbad (mem_closedBall.mpr hgood.1.le)
    · exact hbad (mem_closedBall.mpr hgood.2.le)
  have hℓ_deriv : ∀ u : ℝ, HasDerivAt (ℓ ∘ γ) (f (γ u)) u := fun u ↦ by
    have hd : HasFDerivAt ℓ
        ((V w).1 • ContinuousLinearMap.fst ℝ ℝ ℝ + (V w).2 • ContinuousLinearMap.snd ℝ ℝ ℝ)
        (γ u) := by
      convert (((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.const_mul (V w).1).add
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.const_mul (V w).2)).comp (γ u)
        ((hasFDerivAt_id (γ u)).sub (hasFDerivAt_const w (γ u))) using 1
      · funext q; simp [ℓ, planarDot_eq]; ring
      · ext <;> simp
    convert hd.comp_hasDerivAt u (hγ.hasDerivAt u) using 1
    simp [f, planarDot_eq]; ring
  have hℓ_p0 : ℓ p₀ = 0 := by
    rw [hp₀]
    simp only [ℓ, add_sub_cancel_left, planarDot_eq, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul]; ring
  have hℓ_t_abs : |ℓ (γ t)| < c_dot * η / 4 := by
    have hdiff : ℓ (γ t) = planarDot (γ t - p₀) (V w) := by
      have : γ t - w = (γ t - p₀) + (p₀ - w) := by abel
      simp only [ℓ, this, planarDot_eq, Prod.fst_add, Prod.snd_add] at hℓ_p0 ⊢
      linarith
    rw [hdiff, planarDot_eq]
    have h1 : |(γ t - p₀).1| ≤ ‖γ t - p₀‖ := Real.norm_eq_abs _ ▸ norm_fst_le (γ t - p₀)
    have h2 : |(γ t - p₀).2| ≤ ‖γ t - p₀‖ := Real.norm_eq_abs _ ▸ norm_snd_le (γ t - p₀)
    have hle : |(γ t - p₀).1 * (V w).1 + (γ t - p₀).2 * (V w).2| ≤
        ‖γ t - p₀‖ * (|(V w).1| + |(V w).2|) := by
      calc |(γ t - p₀).1 * (V w).1 + (γ t - p₀).2 * (V w).2|
          ≤ |(γ t - p₀).1 * (V w).1| + |(γ t - p₀).2 * (V w).2| := abs_add_le _ _
        _ = |(γ t - p₀).1| * |(V w).1| + |(γ t - p₀).2| * |(V w).2| := by simp [abs_mul]
        _ ≤ ‖γ t - p₀‖ * |(V w).1| + ‖γ t - p₀‖ * |(V w).2| := by gcongr
        _ = ‖γ t - p₀‖ * (|(V w).1| + |(V w).2|) := by ring
    have hρ3 : ρ ≤ c_dot * η / (4 * vw_norm) :=
      (min_le_right _ _).trans (min_le_right _ _)
    have hvw_eq : vw_norm = |(V w).1| + |(V w).2| + 1 := rfl
    calc |((γ t - p₀).1 * (V w).1 + (γ t - p₀).2 * (V w).2)|
        ≤ ‖γ t - p₀‖ * (|(V w).1| + |(V w).2|) := hle
      _ < ρ * vw_norm := by
          have hlt : ‖γ t - p₀‖ < ρ := by simpa [dist_eq_norm] using ht
          have : |(V w).1| + |(V w).2| < vw_norm := by linarith
          nlinarith [norm_nonneg (γ t - p₀), hρ]
      _ ≤ c_dot * η / 4 := by
          calc ρ * vw_norm ≤ (c_dot * η / (4 * vw_norm)) * vw_norm :=
                mul_le_mul_of_nonneg_right hρ3 hvw_pos.le
            _ = c_dot * η / 4 := by field_simp [hvw_pos.ne']
  have hℓ_cont : ContinuousOn (ℓ ∘ γ) (Icc (t - η) (t + η)) :=
    (continuous_iff_continuousAt.mpr fun u ↦ (hℓ_deriv u).continuousAt).continuousOn
  have hℓ_neg : ℓ (γ (t - η)) < 0 := by
    obtain ⟨c, hc_ioo, hc_eq⟩ := exists_hasDerivAt_eq_slope (ℓ ∘ γ) (fun x ↦ f (γ x))
      (by linarith : t - η < t) (hℓ_cont.mono (Icc_subset_Icc_right (by linarith)))
      (fun x _ ↦ hℓ_deriv x)
    have hc_in : c ∈ Icc (t - η) t := Ioo_subset_Icc_self hc_ioo
    have hf_ge : c_dot / 2 ≤ f (γ c) := hr₁_half _ (h_trap c ⟨hc_in.1, hc_in.2.trans (by linarith)⟩)
    have hdiff_eq : (ℓ (γ t) - ℓ (γ (t - η))) = f (γ c) * η := by
      have := (div_eq_iff (by linarith : t - (t - η) ≠ 0)).mp hc_eq.symm
      simpa [Function.comp_def, sub_sub_cancel] using this
    nlinarith [hf_ge, hη, (abs_lt.mp hℓ_t_abs).2]
  have hℓ_pos : 0 < ℓ (γ (t + η)) := by
    obtain ⟨c, hc_ioo, hc_eq⟩ := exists_hasDerivAt_eq_slope (ℓ ∘ γ) (fun x ↦ f (γ x))
      (by linarith : t < t + η) (hℓ_cont.mono (Icc_subset_Icc_left (by linarith)))
      (fun x _ ↦ hℓ_deriv x)
    have hc_in : c ∈ Icc t (t + η) := Ioo_subset_Icc_self hc_ioo
    have hf_ge : c_dot / 2 ≤ f (γ c) :=
      hr₁_half _ (h_trap c ⟨(by linarith : t - η ≤ t).trans hc_in.1, hc_in.2⟩)
    have hdiff_eq : ℓ (γ (t + η)) - ℓ (γ t) = f (γ c) * η := by
      have := (div_eq_iff (by linarith : (t + η) - t ≠ 0)).mp hc_eq.symm
      simpa [Function.comp_def, add_sub_cancel_left] using this
    nlinarith [hf_ge, hη, (abs_lt.mp hℓ_t_abs).1]
  have hiv : (0 : ℝ) ∈ Icc (ℓ (γ (t - η))) (ℓ (γ (t + η))) := ⟨hℓ_neg.le, hℓ_pos.le⟩
  obtain ⟨t', ht'_mem, ht'_eq⟩ := intermediate_value_Icc (by linarith : t - η ≤ t + η) hℓ_cont hiv
  have ht'_ioo : t' ∈ Ioo (t - η) (t + η) := by
    refine ⟨lt_of_le_of_ne ht'_mem.1 ?_, lt_of_le_of_ne ht'_mem.2 ?_⟩
    · intro h; rw [← h] at ht'_eq; exact absurd ht'_eq (by dsimp [Function.comp_def]; linarith)
    · intro h; rw [h] at ht'_eq; exact absurd ht'_eq (by dsimp [Function.comp_def]; linarith)
  have hγt'_K : γ t' ∈ K := h_trap t' ht'_mem
  have hmv_t' : ‖γ t' - γ t‖ ≤ M * η := by
    rcases le_or_gt t t' with htt' | ht't
    · have h1 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (s := Icc t t') (f := γ) (f' := fun x ↦ V (γ x))
        (fun x _ ↦ (hγ.hasDerivAt x).hasDerivWithinAt)
        (fun x hx ↦ hV_bd _ (h_trap x ⟨(by linarith : t - η ≤ t).trans hx.1,
          hx.2.trans ht'_mem.2⟩))
        (convex_Icc t t') (left_mem_Icc.mpr htt') (right_mem_Icc.mpr htt')
      have hle : ‖t' - t‖ ≤ η := by
        rw [Real.norm_of_nonneg (sub_nonneg.mpr htt')]; linarith [ht'_mem.2]
      exact h1.trans (mul_le_mul_of_nonneg_left hle hM.le)
    · have h1 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (s := Icc t' t) (f := γ) (f' := fun x ↦ V (γ x))
        (fun x _ ↦ (hγ.hasDerivAt x).hasDerivWithinAt)
        (fun x hx ↦ hV_bd _ (h_trap x ⟨ht'_mem.1.trans hx.1,
          hx.2.trans (by linarith : t ≤ t + η)⟩))
        (convex_Icc t' t) (left_mem_Icc.mpr ht't.le) (right_mem_Icc.mpr ht't.le)
      rw [norm_sub_rev] at h1
      have hle : ‖t - t'‖ ≤ η := by
        rw [Real.norm_of_nonneg (sub_nonneg.mpr ht't.le)]; linarith [ht'_mem.1]
      exact h1.trans (mul_le_mul_of_nonneg_left hle hM.le)
  have hdist_p0 : ‖γ t' - p₀‖ < ε_s * ‖n‖ := by
    have hρ2 : ρ ≤ ε_s * ‖n‖ / 4 := (min_le_right _ _).trans (min_le_left _ _)
    calc ‖γ t' - p₀‖ ≤ ‖γ t' - γ t‖ + ‖γ t - p₀‖ := norm_sub_le_norm_sub_add_norm_sub _ (γ t) _
      _ < M * η + ρ := add_lt_add_of_le_of_lt hmv_t' (by simpa [dist_eq_norm] using ht)
      _ < ε_s * ‖n‖ := by
          rw [mul_comm M η]
          linarith [hηM_s, hρ2, mul_pos hε_s hn_pos]
  have h_decomp := ortho_basis_decomp (V w) (γ t' - w) hw
  have hγt'_eq : γ t' = w + (planarDot (γ t' - w) n / ((V w).1 ^ 2 + (V w).2 ^ 2)) • n := by
    have h1 : γ t' - w = (planarDot (γ t' - w) n / ((V w).1 ^ 2 + (V w).2 ^ 2)) • n := by
      dsimp only [ℓ, Function.comp_def] at ht'_eq
      dsimp only at h_decomp
      rw [ht'_eq, zero_div, zero_smul, add_zero] at h_decomp
      exact h_decomp
    exact eq_add_of_sub_eq' h1
  set s' := planarDot (γ t' - w) n / ((V w).1 ^ 2 + (V w).2 ^ 2)
  have hs'_dist : |s' - s₀| < ε_s := by
    have hdiff : γ t' - p₀ = (s' - s₀) • n := by rw [hγt'_eq, hp₀]; module
    rw [hdiff, norm_smul, Real.norm_eq_abs] at hdist_p0
    exact (mul_lt_mul_iff_left₀ hn_pos).mp hdist_p0
  have hs'_mem : s' ∈ Icc (-δ') δ' := by
    have h1 := abs_lt.mp hs'_dist
    exact ⟨by linarith [hs₀_margin.1.1], by linarith [hs₀_margin.2.2]⟩
  exact ⟨t', ht'_ioo, s', hs'_mem, hγt'_eq, hs'_dist⟩

/-- For any non-periodic two-sided orbit `γ` of a $C^1$ planar vector field `V`, the ω-limit set
`ODE.omegaLimitSet γ` intersects any small transversal segment `Σ` in at most one point. -/
theorem omegaLimitSet_inter_transversalSegment_subsingleton
    {V : ℝ × ℝ → ℝ × ℝ} (hV : ContDiff ℝ 1 V)
    {w : ℝ × ℝ} (hw : V w ≠ 0) {δ : ℝ} (hδ : 0 < δ)
    (hpos : ∀ p ∈ Metric.closedBall w (δ * ‖(-(V w).2, (V w).1)‖),
      0 < planarDot (V p) (V w))
    {γ : ℝ → ℝ × ℝ} (hγ : PaperLib.ODE.IsTwoSidedODESol V Set.univ (γ 0) γ)
    (hinj : Function.Injective γ) :
    (_root_.ODE.omegaLimitSet γ ∩
      {p : ℝ × ℝ | ∃ s ∈ Icc (-δ) δ, p = w + s • (-(V w).2, (V w).1)}).Subsingleton := by
  let n : ℝ × ℝ := (-(V w).2, (V w).1)
  have hn0 : n ≠ 0 := by
    intro h; apply hw; ext
    · simpa [n] using congrArg Prod.snd h
    · have := congrArg Prod.fst h; simp only [n, Prod.fst_zero, neg_eq_zero] at this; exact this
  intro p₁ hp₁ p₂ hp₂
  by_contra hne
  obtain ⟨hp₁_ω, s₁, hs₁, hp₁_eq⟩ := hp₁
  obtain ⟨hp₂_ω, s₂, hs₂, hp₂_eq⟩ := hp₂
  have hs₁₂ : s₁ ≠ s₂ := fun h ↦ hne (hp₁_eq.trans (by rw [h, ← hp₂_eq]))
  obtain ⟨r_w, c_dot, δ', hr_w, hc_dot, hδ', hmargin⟩ :=
    closedBall_transversal_pos_margin hV hδ hpos
  have hpos' : ∀ p ∈ Metric.closedBall w (δ' * ‖n‖), c_dot ≤ planarDot (V p) (V w) :=
    fun p hp ↦ hmargin p ⟨p, hp, by simpa using hr_w⟩
  have hpos_strict' : ∀ p ∈ Metric.closedBall w (δ' * ‖n‖), 0 < planarDot (V p) (V w) :=
    fun p hp ↦ lt_of_lt_of_le hc_dot (hpos' p hp)
  set ε_s := min ((δ' - δ) / 2) (|s₁ - s₂| / 3)
  have hε_s : 0 < ε_s :=
    lt_min (by linarith) (div_pos (abs_pos.mpr (sub_ne_zero.mpr hs₁₂)) (by norm_num))
  have hε_s_le1 : ε_s ≤ (δ' - δ) / 2 := min_le_left _ _
  have hε_s_le2 : ε_s ≤ |s₁ - s₂| / 3 := min_le_right _ _
  have hm₁ : s₁ - ε_s ∈ Icc (-δ') δ' ∧ s₁ + ε_s ∈ Icc (-δ') δ' :=
    ⟨⟨by linarith [hs₁.1], by linarith [hs₁.2, hε_s]⟩,
      ⟨by linarith [hs₁.1, hε_s], by linarith [hs₁.2]⟩⟩
  have hm₂ : s₂ - ε_s ∈ Icc (-δ') δ' ∧ s₂ + ε_s ∈ Icc (-δ') δ' :=
    ⟨⟨by linarith [hs₂.1], by linarith [hs₂.2, hε_s]⟩,
      ⟨by linarith [hs₂.1, hε_s], by linarith [hs₂.2]⟩⟩
  obtain ⟨η₁, ρ₁, hη₁, hρ₁, hx₁⟩ := exists_transversal_crossing_near hV hw hpos' hc_dot hγ
    ⟨(by linarith : -δ' ≤ -δ).trans hs₁.1, hs₁.2.trans hδ'.le⟩ hp₁_eq hε_s hm₁
  obtain ⟨η₂, ρ₂, hη₂, hρ₂, hx₂⟩ := exists_transversal_crossing_near hV hw hpos' hc_dot hγ
    ⟨(by linarith : -δ' ≤ -δ).trans hs₂.1, hs₂.2.trans hδ'.le⟩ hp₂_eq hε_s hm₂
  have h_freq : ∀ (q : ℝ × ℝ) (r : ℝ), 0 < r → ∀ (T : ℝ),
      q ∈ _root_.ODE.omegaLimitSet γ → ∃ t ≥ T, dist (γ t) q < r := by
    intro q r hr T hq
    rw [_root_.ODE.mem_omegaLimitSet_iff_exists_seq_ge T] at hq
    obtain ⟨tseq, ht_ge, -, ht_lim⟩ := hq
    obtain ⟨N, hN⟩ := (ht_lim.eventually (Metric.ball_mem_nhds q hr)).exists
    exact ⟨tseq N, ht_ge N, mem_ball.mp hN⟩
  obtain ⟨T₁, _, hT₁⟩ := h_freq p₁ ρ₁ hρ₁ 0 hp₁_ω
  obtain ⟨t₁', ht₁'_mem, s₁', hs₁', hγ₁', hs₁'_dist⟩ := hx₁ T₁ hT₁
  obtain ⟨T₂, hT₂_ge, hT₂⟩ := h_freq p₂ ρ₂ hρ₂ (t₁' + η₁ + η₂ + 1) hp₂_ω
  obtain ⟨t₂', ht₂'_mem, s₂', hs₂', hγ₂', hs₂'_dist⟩ := hx₂ T₂ hT₂
  obtain ⟨T₃, hT₃_ge, hT₃⟩ := h_freq p₁ ρ₁ hρ₁ (t₂' + η₁ + η₂ + 1) hp₁_ω
  obtain ⟨t₃', ht₃'_mem, s₃', hs₃', hγ₃', hs₃'_dist⟩ := hx₁ T₃ hT₃
  have ht₁₂ : t₁' < t₂' := by linarith [ht₁'_mem.2, ht₂'_mem.1, hT₂_ge, hη₁, hη₂]
  have ht₂₃ : t₂' < t₃' := by linarith [ht₂'_mem.2, ht₃'_mem.1, hT₃_ge, hη₁, hη₂]
  have hmono := transversalSegment_monotone_of_isTwoSidedODESol hV hw (hδ.trans hδ') hpos_strict'
    hγ hinj ht₁₂ ht₂₃ hs₁' hs₂' hs₃' hγ₁' hγ₂' hγ₃'
  rcases hmono with ⟨h12, h23⟩ | ⟨h32, h21⟩
  · have := abs_lt.mp hs₁'_dist; have := abs_lt.mp hs₂'_dist; have := abs_lt.mp hs₃'_dist
    rcases lt_or_gt_of_ne hs₁₂ with hlt | hgt
    · rw [abs_of_neg (sub_neg.mpr hlt)] at hε_s_le2; linarith
    · rw [abs_of_pos (sub_pos.mpr hgt)] at hε_s_le2; linarith
  · have := abs_lt.mp hs₁'_dist; have := abs_lt.mp hs₂'_dist; have := abs_lt.mp hs₃'_dist
    rcases lt_or_gt_of_ne hs₁₂ with hlt | hgt
    · rw [abs_of_neg (sub_neg.mpr hlt)] at hε_s_le2; linarith
    · rw [abs_of_pos (sub_pos.mpr hgt)] at hε_s_le2; linarith

private lemma transversal_consecutive_trap {V : ℝ × ℝ → ℝ × ℝ} (hV : ContDiff ℝ 1 V)
    {w : ℝ × ℝ} (hw : V w ≠ 0) {δ : ℝ} (hδ : 0 < δ)
    (hpos : ∀ p ∈ Metric.closedBall w (δ * ‖(-(V w).2, (V w).1)‖),
      0 < planarDot (V p) (V w))
    {γ : ℝ → ℝ × ℝ} (hγ : PaperLib.ODE.IsTwoSidedODESol V Set.univ (γ 0) γ)
    (hinj : Function.Injective γ)
    {t₁ t₂ s₁ s₂ : ℝ} (ht₁₂ : t₁ < t₂)
    (hs₁ : s₁ ∈ Icc (-δ) δ) (hs₂ : s₂ ∈ Icc (-δ) δ)
    (hγ₁ : γ t₁ = w + s₁ • (-(V w).2, (V w).1))
    (hγ₂ : γ t₂ = w + s₂ • (-(V w).2, (V w).1))
    (hmiss : ∀ t ∈ Ioo t₁ t₂, ∀ s ∈ Icc (-δ) δ, γ t ≠ w + s • (-(V w).2, (V w).1)) :
    let seg : ℝ → ℝ × ℝ := fun u ↦ (1 - u) • γ t₂ + u • γ t₁
    let C : Set (ℝ × ℝ) := (γ '' Icc t₁ t₂) ∪ (seg '' Icc 0 1)
    (∀ t ≥ t₂, γ t ∈ closure (_root_.ODE.planarJordanInside C)) ∨
    (∀ t ≤ t₁, γ t ∈ closure (_root_.ODE.planarJordanInside C)) := by
  intro seg C
  let n : ℝ × ℝ := (-(V w).2, (V w).1)
  let ℓ : ℝ × ℝ → ℝ := fun q ↦ planarDot (q - w) (V w)
  have hn0 : n ≠ 0 := by
    intro h; apply hw; ext
    · simpa [n] using congrArg Prod.snd h
    · have := congrArg Prod.fst h; simp only [n, Prod.fst_zero, neg_eq_zero] at this; exact this
  have hne : s₁ ≠ s₂ := fun h ↦ ht₁₂.ne (hinj (hγ₁.trans (by rw [h, ← hγ₂])))
  have hmiss_seg : ∀ t ∈ Ioo t₁ t₂, ∀ u ∈ Icc (0 : ℝ) 1, γ t ≠ seg u := by
    intro t ht u hu heq
    apply hmiss t ht ((1 - u) * s₂ + u * s₁) ⟨by nlinarith [hs₁.1, hs₂.1, hu.1, hu.2],
      by nlinarith [hs₁.2, hs₂.2, hu.1, hu.2]⟩
    rw [heq]; simp only [seg, hγ₁, hγ₂]; module
  have hC : _root_.ODE.IsPlanarJordanCurve C :=
    isPlanarJordanCurve_orbit_segment ht₁₂ hγ.continuous hinj hne hγ₁ hγ₂ hn0 hmiss_seg
  obtain ⟨δ', _, hδ', _, hnear⟩ := strict_sign_near_transversal hV hw hδ hpos hγ
  let transSeg := {p : ℝ × ℝ | ∃ s ∈ Icc (-δ) δ, p = w + s • n}
  have hℓ_pos_near : ∀ t : ℝ, γ t ∈ transSeg → ∃ ε > 0,
      (∀ u ∈ Ico (t - ε) t, ℓ (γ u) < 0) ∧ (∀ u ∈ Ioc t (t + ε), 0 < ℓ (γ u)) := by
    rintro t ⟨s, hs, hγs⟩
    obtain ⟨ε, hε, _, h1, h2⟩ := hnear t ⟨s, ⟨(by linarith : -δ' ≤ -δ).trans hs.1,
      hs.2.trans hδ'.le⟩, hγs⟩
    exact ⟨ε, hε, h1, h2⟩
  obtain ⟨ε₂, hε₂, hℓ₂_neg, hℓ₂_pos⟩ := hℓ_pos_near t₂ ⟨s₂, hs₂, hγ₂⟩
  obtain ⟨ε₁, hε₁, hℓ₁_neg, hℓ₁_pos⟩ := hℓ_pos_near t₁ ⟨s₁, hs₁, hγ₁⟩
  rcases transversal_side_dichotomy hw hγ.continuous hinj ht₁₂ hne hγ₁ hγ₂ hmiss_seg with
    hUp | hUm
  · left
    obtain ⟨r₂, hr₂, hb_up, _⟩ := transversal_endpoint_pos_side hw hγ.continuous hinj
      ht₁₂ hne hγ₁ hγ₂ hmiss_seg hε₂ hℓ₂_neg
    obtain ⟨δ₂, hδ₂, hδ₂_ball⟩ := Metric.continuousAt_iff.mp hγ.continuous.continuousAt r₂ hr₂
    set η := min (ε₂ / 2) (δ₂ / 2)
    have hη : 0 < η := lt_min (half_pos hε₂) (half_pos hδ₂)
    have hη_le1 : η ≤ ε₂ / 2 := min_le_left _ _
    have hη_le2 : η ≤ δ₂ / 2 := min_le_right _ _
    have h_init : ∀ t ∈ Ioc t₂ (t₂ + η), γ t ∈ _root_.ODE.planarJordanInside C := by
      intro t ht
      refine (hb_up hUp) ⟨hδ₂_ball (by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht.1)]; linarith [ht.2, hδ₂]), ?_⟩
      exact hℓ₂_pos t ⟨ht.1, ht.2.trans (by linarith [hε₂])⟩
    have h_all : ∀ t > t₂, γ t ∈ _root_.ODE.planarJordanInside C := by
      intro t ht
      by_contra hnot
      let B := {u : ℝ | t₂ < u ∧ γ u ∉ _root_.ODE.planarJordanInside C}
      have hB_ne : B.Nonempty := ⟨t, ht, hnot⟩
      have hB_bdd : ∀ u ∈ B, t₂ + η ≤ u := fun u hu ↦ by
        by_contra hlt
        exact hu.2 (h_init u ⟨hu.1, (not_le.mp hlt).le⟩)
      set t_star := sInf B
      have ht_star_ge : t₂ + η ≤ t_star := le_csInf hB_ne hB_bdd
      have ht_star_gt : t₂ < t_star := by linarith
      have h_before : ∀ u ∈ Ioo t₂ t_star, γ u ∈ _root_.ODE.planarJordanInside C := fun u hu ↦ by
        by_contra hbad
        have hB_lb : BddBelow B := ⟨t₂, fun _ h ↦ h.1.le⟩
        exact (not_lt_of_ge (csInf_le hB_lb ⟨hu.1, hbad⟩)) hu.2
      have h_in_cl : γ t_star ∈ closure (_root_.ODE.planarJordanInside C) := by
        have hlim : Tendsto γ (𝓝[<] t_star) (𝓝 (γ t_star)) :=
          hγ.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        refine isClosed_closure.mem_of_tendsto hlim ?_
        filter_upwards [Ioo_mem_nhdsLT ht_star_gt] with u hu
        exact subset_closure (h_before u hu)
      have h_not_in : γ t_star ∉ _root_.ODE.planarJordanInside C := by
        intro hin
        obtain ⟨δs, hδs, hδs_ball⟩ := Metric.isOpen_iff.mp
          (hC.isOpen_planarJordanInside.preimage hγ.continuous) t_star hin
        obtain ⟨u, hu_mem, hu_lt⟩ := exists_lt_of_csInf_lt hB_ne (lt_add_of_pos_right t_star hδs)
        have h_le : t_star ≤ u := csInf_le (⟨t₂, fun _ h ↦ h.1.le⟩ : BddBelow B) hu_mem
        exact hu_mem.2 (hδs_ball (mem_ball.mpr (by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr h_le)]; linarith)))
      have h_fr : γ t_star ∈ frontier (_root_.ODE.planarJordanInside C) :=
        ⟨h_in_cl, by simpa [hC.isOpen_planarJordanInside.interior_eq] using h_not_in⟩
      rw [hC.frontier_planarJordanInside] at h_fr
      have h_seg : γ t_star ∈ seg '' Ioo (0 : ℝ) 1 := by
        rcases h_fr with ⟨s, hs, hseq⟩ | ⟨u, hu, hueq⟩
        · exfalso; have := hinj hseq; subst this; linarith [hs.2]
        · rcases eq_or_lt_of_le hu.1 with rfl | hu0
          · exfalso; simp only [seg, sub_zero, one_smul, zero_smul, add_zero] at hueq
            have := hinj hueq; linarith
          · rcases eq_or_lt_of_le hu.2 with rfl | hu1
            · exfalso; simp only [seg, sub_self, zero_smul, one_smul, zero_add] at hueq
              have := hinj hueq; linarith [ht₁₂]
            · exact ⟨u, ⟨hu0, hu1⟩, hueq⟩
      obtain ⟨r_s, hr_s, _, hs_out⟩ := hUp (γ t_star) h_seg
      have h_mem_seg : γ t_star ∈ transSeg := by
        obtain ⟨u, hu, hueq⟩ := h_seg
        refine ⟨(1 - u) * s₂ + u * s₁, ⟨by nlinarith [hs₁.1, hs₂.1, hu.1.le, hu.2.le],
          by nlinarith [hs₁.2, hs₂.2, hu.1.le, hu.2.le]⟩, ?_⟩
        rw [← hueq]; simp only [seg, hγ₁, hγ₂]; module
      obtain ⟨ε_s, hε_s, hℓs_neg, _⟩ := hℓ_pos_near t_star h_mem_seg
      obtain ⟨δ_s, hδ_s, hδs_ball⟩ := Metric.continuousAt_iff.mp hγ.continuous.continuousAt r_s hr_s
      set τ := min (min (ε_s / 2) (δ_s / 2)) ((t_star - t₂) / 2)
      have hτ : 0 < τ :=
        lt_min (lt_min (half_pos hε_s) (half_pos hδ_s)) (half_pos (sub_pos.mpr ht_star_gt))
      have hτ_le1 : τ ≤ ε_s / 2 := (min_le_left _ _).trans (min_le_left _ _)
      have hτ_le2 : τ ≤ δ_s / 2 := (min_le_left _ _).trans (min_le_right _ _)
      have hτ_le3 : τ ≤ (t_star - t₂) / 2 := min_le_right _ _
      have h1_in := h_before (t_star - τ) ⟨by linarith, by linarith⟩
      have h2_out : γ (t_star - τ) ∈ _root_.ODE.planarJordanOutside C := hs_out
        ⟨hδs_ball (by rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hτ]
                      linarith [hδ_s]),
          hℓs_neg (t_star - τ) ⟨by linarith [hε_s], by linarith⟩⟩
      exact (Set.disjoint_left.mp (_root_.ODE.disjoint_planarJordanInside_planarJordanOutside C))
        h1_in h2_out
    intro t ht
    rcases eq_or_lt_of_le ht with rfl | ht_gt
    · rw [hC.closure_planarJordanInside]
      exact Or.inr (Or.inl ⟨t₂, right_mem_Icc.mpr ht₁₂.le, rfl⟩)
    · exact subset_closure (h_all t ht_gt)
  · right
    obtain ⟨r₁, hr₁, _, hb_um⟩ := transversal_endpoint_neg_side hw hγ.continuous hinj
      ht₁₂ hne hγ₁ hγ₂ hmiss_seg hε₁ hℓ₁_pos
    obtain ⟨δ₁, hδ₁, hδ₁_ball⟩ := Metric.continuousAt_iff.mp hγ.continuous.continuousAt r₁ hr₁
    set η := min (ε₁ / 2) (δ₁ / 2)
    have hη : 0 < η := lt_min (half_pos hε₁) (half_pos hδ₁)
    have hη_le1 : η ≤ ε₁ / 2 := min_le_left _ _
    have hη_le2 : η ≤ δ₁ / 2 := min_le_right _ _
    have h_init : ∀ t ∈ Ico (t₁ - η) t₁, γ t ∈ _root_.ODE.planarJordanInside C := by
      intro t ht
      refine (hb_um hUm) ⟨hδ₁_ball (by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht.2), neg_sub]; linarith [ht.1, hδ₁]), ?_⟩
      exact hℓ₁_neg t ⟨ht.1.trans' (by linarith [hε₁]), ht.2⟩
    have h_all : ∀ t < t₁, γ t ∈ _root_.ODE.planarJordanInside C := by
      intro t ht
      by_contra hnot
      let B := {u : ℝ | u < t₁ ∧ γ u ∉ _root_.ODE.planarJordanInside C}
      have hB_ne : B.Nonempty := ⟨t, ht, hnot⟩
      have hB_bdd : ∀ u ∈ B, u ≤ t₁ - η := fun u hu ↦ by
        by_contra hgt
        exact hu.2 (h_init u ⟨(not_le.mp hgt).le, hu.1⟩)
      set t_star := sSup B
      have ht_star_le : t_star ≤ t₁ - η := csSup_le hB_ne hB_bdd
      have ht_star_lt : t_star < t₁ := by linarith
      have h_after : ∀ u ∈ Ioo t_star t₁, γ u ∈ _root_.ODE.planarJordanInside C := fun u hu ↦ by
        by_contra hbad
        have hB_ub : BddAbove B := ⟨t₁, fun _ h ↦ h.1.le⟩
        exact (not_lt_of_ge (le_csSup hB_ub ⟨hu.2, hbad⟩)) hu.1
      have h_in_cl : γ t_star ∈ closure (_root_.ODE.planarJordanInside C) := by
        have hlim : Tendsto γ (𝓝[>] t_star) (𝓝 (γ t_star)) :=
          hγ.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        refine isClosed_closure.mem_of_tendsto hlim ?_
        filter_upwards [Ioo_mem_nhdsGT ht_star_lt] with u hu
        exact subset_closure (h_after u hu)
      have h_not_in : γ t_star ∉ _root_.ODE.planarJordanInside C := by
        intro hin
        obtain ⟨δs, hδs, hδs_ball⟩ := Metric.isOpen_iff.mp
          (hC.isOpen_planarJordanInside.preimage hγ.continuous) t_star hin
        obtain ⟨u, hu_mem, hu_gt⟩ := exists_lt_of_lt_csSup hB_ne (sub_lt_self t_star hδs)
        have h_le : u ≤ t_star := le_csSup (⟨t₁, fun _ h ↦ h.1.le⟩ : BddAbove B) hu_mem
        exact hu_mem.2 (hδs_ball (mem_ball.mpr (by
          rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr h_le), neg_sub]; linarith)))
      have h_fr : γ t_star ∈ frontier (_root_.ODE.planarJordanInside C) :=
        ⟨h_in_cl, by simpa [hC.isOpen_planarJordanInside.interior_eq] using h_not_in⟩
      rw [hC.frontier_planarJordanInside] at h_fr
      have h_seg : γ t_star ∈ seg '' Ioo (0 : ℝ) 1 := by
        rcases h_fr with ⟨s, hs, hseq⟩ | ⟨u, hu, hueq⟩
        · exfalso; have := hinj hseq; subst this; linarith [hs.1]
        · rcases eq_or_lt_of_le hu.1 with rfl | hu0
          · exfalso; simp only [seg, sub_zero, one_smul, zero_smul, add_zero] at hueq
            have := hinj hueq; linarith [ht₁₂]
          · rcases eq_or_lt_of_le hu.2 with rfl | hu1
            · exfalso; simp only [seg, sub_self, zero_smul, one_smul, zero_add] at hueq
              have := hinj hueq; linarith
            · exact ⟨u, ⟨hu0, hu1⟩, hueq⟩
      obtain ⟨r_s, hr_s, _, hs_out⟩ := hUm (γ t_star) h_seg
      have h_mem_seg : γ t_star ∈ transSeg := by
        obtain ⟨u, hu, hueq⟩ := h_seg
        refine ⟨(1 - u) * s₂ + u * s₁, ⟨by nlinarith [hs₁.1, hs₂.1, hu.1.le, hu.2.le],
          by nlinarith [hs₁.2, hs₂.2, hu.1.le, hu.2.le]⟩, ?_⟩
        rw [← hueq]; simp only [seg, hγ₁, hγ₂]; module
      obtain ⟨ε_s, hε_s, _, hℓs_pos⟩ := hℓ_pos_near t_star h_mem_seg
      obtain ⟨δ_s, hδ_s, hδs_ball⟩ := Metric.continuousAt_iff.mp hγ.continuous.continuousAt r_s hr_s
      set τ := min (min (ε_s / 2) (δ_s / 2)) ((t₁ - t_star) / 2)
      have hτ : 0 < τ :=
        lt_min (lt_min (half_pos hε_s) (half_pos hδ_s)) (half_pos (sub_pos.mpr ht_star_lt))
      have hτ_le1 : τ ≤ ε_s / 2 := (min_le_left _ _).trans (min_le_left _ _)
      have hτ_le2 : τ ≤ δ_s / 2 := (min_le_left _ _).trans (min_le_right _ _)
      have hτ_le3 : τ ≤ (t₁ - t_star) / 2 := min_le_right _ _
      have h1_in := h_after (t_star + τ) ⟨by linarith, by linarith⟩
      have h2_out : γ (t_star + τ) ∈ _root_.ODE.planarJordanOutside C := hs_out
        ⟨hδs_ball (by rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hτ]; linarith [hδ_s]),
          hℓs_pos (t_star + τ) ⟨by linarith, by linarith [hε_s]⟩⟩
      exact (Set.disjoint_left.mp (_root_.ODE.disjoint_planarJordanInside_planarJordanOutside C))
        h1_in h2_out
    intro t ht
    rcases eq_or_lt_of_le ht with h_eq | ht_lt
    · rw [h_eq, hC.closure_planarJordanInside]
      exact Or.inr (Or.inl ⟨t₁, left_mem_Icc.mpr ht₁₂.le, rfl⟩)
    · exact subset_closure (h_all t ht_lt)

private lemma rescaled_no_periodicOrbit_of_hurwitz {F : ℝ × ℝ → ℝ × ℝ} (hF : ContDiff ℝ 1 F)
    (hH : ∀ p, IsHurwitz2 (planarJac F p)) :
    ¬ ∃ (η : ℝ → ℝ × ℝ) (T : ℝ), 0 < T ∧ Function.Periodic η T ∧
      (¬ ∃ c, ∀ t, η t = c) ∧ ∀ t, HasDerivAt η (rescaledField F (η t)) t := by
  rintro ⟨η, T, hT, hper, hnc, hη⟩
  let d : ℝ × ℝ → ℝ := fun q ↦ 1 + (F q).1 ^ 2 + (F q).2 ^ 2
  have hd_pos : ∀ q, 0 < d q := fun q ↦ by positivity
  have hη_cont : Continuous η := continuous_iff_continuousAt.mpr fun t ↦ (hη t).continuousAt
  have hd_cont : Continuous (fun u ↦ d (η u)) := by
    have hFc := hF.continuous
    exact (continuous_const.add ((continuous_fst.comp (hFc.comp hη_cont)).pow 2)).add
      ((continuous_snd.comp (hFc.comp hη_cont)).pow 2)
  let τ : ℝ → ℝ := fun s ↦ ∫ u in (0 : ℝ)..s, (d (η u))⁻¹
  have hdinv_cont : Continuous (fun u ↦ (d (η u))⁻¹) :=
    hd_cont.inv₀ fun u ↦ (hd_pos (η u)).ne'
  have hτ_deriv : ∀ s : ℝ, HasDerivAt τ (d (η s))⁻¹ s := fun s ↦
    intervalIntegral.integral_hasDerivAt_right (hdinv_cont.intervalIntegrable 0 s)
      (hdinv_cont.stronglyMeasurableAtFilter volume (𝓝 s)) hdinv_cont.continuousAt
  have hτ_cont : Continuous τ := continuous_iff_continuousAt.mpr fun s ↦ (hτ_deriv s).continuousAt
  have hτ_smono : StrictMono τ :=
    strictMono_of_deriv_pos fun s ↦ by rw [(hτ_deriv s).deriv]; exact inv_pos.mpr (hd_pos _)
  have hτ0 : τ 0 = 0 := intervalIntegral.integral_same
  have hτ_T_pos : 0 < τ T := by simpa [hτ0] using hτ_smono hT
  have hτ_per : ∀ s : ℝ, τ (s + T) = τ s + τ T := fun s ↦ by
    have hd_per : Function.Periodic (fun u ↦ (d (η u))⁻¹) T := fun u ↦ by simp only [d, hper u]
    have h1 : ∀ x, HasDerivAt (fun z ↦ τ (z + T) - τ z) 0 x := fun x ↦ by
      have hcomp := (hτ_deriv (x + T)).comp x ((hasDerivAt_id x).add_const T)
      convert hcomp.fun_sub (hτ_deriv x) using 1
      · rfl
      · rw [mul_one, hper x, sub_self]
    have hc := is_const_of_deriv_eq_zero (fun u ↦ (h1 u).differentiableAt)
      (fun u ↦ (h1 u).deriv) s 0
    rw [zero_add, hτ0, sub_zero] at hc
    linarith
  have hτ_nat : ∀ k : ℕ, τ ((k : ℝ) * T) = (k : ℝ) * τ T := fun k ↦ by
    induction k with
    | zero => simp [hτ0]
    | succ k ih =>
      rw [Nat.cast_succ, add_mul, one_mul, hτ_per, ih, add_mul, one_mul]
  have hτ_neg_nat : ∀ k : ℕ, τ (-((k : ℝ) * T)) = -((k : ℝ) * τ T) := fun k ↦ by
    induction k with
    | zero => simp [hτ0]
    | succ k ih =>
      have hsub : -(((k + 1 : ℕ) : ℝ) * T) + T = -((k : ℝ) * T) := by
        rw [Nat.cast_succ]; ring
      have h2 := hτ_per (-(((k + 1 : ℕ) : ℝ) * T))
      rw [hsub, ih] at h2
      rw [Nat.cast_succ] at h2 ⊢; linarith
  have hτ_surj : Function.Surjective τ := fun y ↦ by
    obtain ⟨N, hN⟩ := exists_nat_gt (|y| / τ T)
    have hNy : |y| < (N : ℝ) * τ T := (div_lt_iff₀ hτ_T_pos).mp hN
    have hy_abs := abs_lt.mp hNy
    have hy_mem : y ∈ Icc (τ (-((N : ℝ) * T))) (τ ((N : ℝ) * T)) := by
      rw [hτ_neg_nat, hτ_nat]; exact ⟨hy_abs.1.le, hy_abs.2.le⟩
    obtain ⟨s, _, hs_eq⟩ := intermediate_value_Icc
      (by nlinarith [hT.le] : -((N : ℝ) * T) ≤ (N : ℝ) * T) hτ_cont.continuousOn hy_mem
    exact ⟨s, hs_eq⟩
  let σ : ℝ → ℝ := Function.surjInv hτ_surj
  have hτσ : ∀ t, τ (σ t) = t := Function.surjInv_eq hτ_surj
  have hστ : ∀ s, σ (τ s) = s := fun s ↦ hτ_smono.injective (hτσ (τ s))
  have hσ_smono : StrictMono σ := fun a b hab ↦ by
    by_contra hle
    have h1 := hτ_smono.monotone (not_lt.mp hle)
    rw [hτσ, hτσ] at h1
    linarith
  have hσ_cont : Continuous σ := by
    rw [continuous_iff_continuousAt]
    intro t₀
    rw [Metric.continuousAt_iff]
    intro ε hε
    set a := τ (σ t₀ - ε)
    set b := τ (σ t₀ + ε)
    have ha : a < t₀ := by simpa [a, hτσ] using hτ_smono (sub_lt_self (σ t₀) hε)
    have hb : t₀ < b := by simpa [b, hτσ] using hτ_smono (lt_add_of_pos_right (σ t₀) hε)
    refine ⟨min (t₀ - a) (b - t₀), lt_min (sub_pos.mpr ha) (sub_pos.mpr hb), fun t ht ↦ ?_⟩
    rw [Real.dist_eq, abs_lt] at ht ⊢
    have ha_le : min (t₀ - a) (b - t₀) ≤ t₀ - a := min_le_left _ _
    have hb_le : min (t₀ - a) (b - t₀) ≤ b - t₀ := min_le_right _ _
    have h1 : σ t₀ - ε < σ t := hτ_smono.lt_iff_lt.mp (by rw [hτσ]; dsimp [a] at *; linarith)
    have h2 : σ t < σ t₀ + ε := hτ_smono.lt_iff_lt.mp (by rw [hτσ]; dsimp [b] at *; linarith)
    exact ⟨by linarith, by linarith⟩
  have hσ_deriv : ∀ t₀, HasDerivAt σ (d (η (σ t₀))) t₀ := fun t₀ ↦ by
    rw [hasDerivAt_iff_tendsto_slope]
    have ht_tend : Tendsto (slope τ (σ t₀)) (𝓝[≠] (σ t₀)) (𝓝 (d (η (σ t₀)))⁻¹) :=
      hasDerivAt_iff_tendsto_slope.mp (hτ_deriv (σ t₀))
    have hσ_tend : Tendsto σ (𝓝[≠] t₀) (𝓝[≠] (σ t₀)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (hσ_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        (eventually_nhdsWithin_of_forall fun t ht ↦ hσ_smono.injective.ne ht)
    have hinv : Tendsto (fun t ↦ (slope τ (σ t₀) (σ t))⁻¹) (𝓝[≠] t₀) (𝓝 (d (η (σ t₀)))) := by
      simpa using (ht_tend.comp hσ_tend).inv₀ (inv_ne_zero (hd_pos _).ne')
    refine hinv.congr' (eventually_nhdsWithin_of_forall fun t ht ↦ ?_)
    have hne_t : t - t₀ ≠ 0 := sub_ne_zero.mpr ht
    have hne_s : σ t - σ t₀ ≠ 0 := sub_ne_zero.mpr (hσ_smono.injective.ne ht)
    simp only [slope_def_field, hτσ]
    field_simp [hne_t, hne_s]
  let x : ℝ → ℝ × ℝ := η ∘ σ
  have hx_deriv : ∀ t, HasDerivAt x (F (x t)) t := fun t ↦ by
    convert (hη (σ t)).scomp t (hσ_deriv t) using 1
    rw [rescaledField_def, smul_smul]
    dsimp only [x, d]
    rw [mul_inv_cancel₀ (hd_pos _).ne', one_smul]; rfl
  have hx_per : Function.Periodic x (τ T) := fun t ↦ by
    dsimp only [x]
    have hσ_per : σ (t + τ T) = σ t + T := by
      apply hτ_smono.injective
      rw [hτσ, hτ_per, hτσ]
    simpa [Function.comp_def, hσ_per] using hper (σ t)
  have hx_nc : ¬ ∃ c, ∀ t, x t = c := by
    rintro ⟨c, hc⟩
    apply hnc
    refine ⟨c, fun s ↦ ?_⟩
    have h1 := hc (τ s)
    dsimp only [x, Function.comp_def] at h1
    rwa [hστ] at h1
  exact no_periodicOrbit_of_hurwitz F hF hH ⟨x, τ T, hτ_T_pos, hx_per, hx_nc, hx_deriv⟩

/-- A $C^1$ planar vector field `V` with no equilibria and no non-constant periodic orbits inside
a closed set `S` admits no two-sided orbit staying in `S` whose forward trajectory remains inside
a compact subset `K`. -/
theorem not_bdd_forward_of_invariant_no_periodic {V : ℝ × ℝ → ℝ × ℝ}
    (hV : ContDiff ℝ 1 V) {S : Set (ℝ × ℝ)} (hS : IsClosed S)
    (hV_ne : ∀ p ∈ S, V p ≠ 0)
    (hno_per : ¬ ∃ (η : ℝ → ℝ × ℝ) (T : ℝ), 0 < T ∧ Function.Periodic η T ∧
      (¬ ∃ c, ∀ t, η t = c) ∧ (∀ t, η t ∈ S) ∧ ∀ t, HasDerivAt η (V (η t)) t)
    {γ : ℝ → ℝ × ℝ} (hγ : PaperLib.ODE.IsTwoSidedODESol V Set.univ (γ 0) γ)
    (hγS : ∀ t, γ t ∈ S) {t₀ : ℝ} {K : Set (ℝ × ℝ)} (hK : IsCompact K)
    (hγK : ∀ t ≥ t₀, γ t ∈ K) : False := by
  have hv_lip : LocallyLipschitzOn Set.univ V := fun x _ ↦
    let ⟨L, s, hs, hLs⟩ := (hV.contDiffAt (x := x)).exists_lipschitzOnWith
    ⟨L, s, nhdsWithin_le_nhds hs, hLs⟩
  have hinj_sol : ∀ {α : ℝ → ℝ × ℝ},
      PaperLib.ODE.IsTwoSidedODESol V Set.univ (α 0) α → (∀ t, α t ∈ S) →
      Function.Injective α := fun {α} hα hαS ↦ by
    rcases PaperLib.ODE.injective_or_periodic_of_isTwoSidedODESol hv_lip hα with
      hinj | ⟨T, hT, hper⟩
    · exact hinj
    · exfalso
      apply hno_per
      refine ⟨α, T, hT, hper, ?_, hαS, hα.hasDerivAt⟩
      rintro ⟨c, hc⟩
      have hαc : α = fun _ ↦ c := funext hc
      have hderiv0 : HasDerivAt α 0 0 := hαc ▸ hasDerivAt_const (0 : ℝ) c
      exact hV_ne (α 0) (hαS 0) (hderiv0.unique (hα.hasDerivAt 0)).symm
  have hγ_inj : Function.Injective γ := hinj_sol hγ hγS
  let γ_sh : ℝ → ℝ × ℝ := fun t ↦ γ (t + t₀)
  have hγ_sh_K : ∀ t ≥ 0, γ_sh t ∈ K := fun t ht ↦ hγK (t + t₀) (by linarith)
  have hγ_sh_deriv : ∀ t ≥ 0, HasDerivWithinAt γ_sh (V (γ_sh t)) (Ici 0) t := fun t _ ↦
    ((hγ.shift t₀).hasDerivAt t).hasDerivWithinAt
  obtain ⟨⟨p, hp⟩, _, _, _, hω_inv⟩ := PaperLib.ODE.omegaLimitSet_isCompact_isConnected_invariant
    hK hV.continuous.continuousOn hγ_sh_K hγ_sh_deriv
  obtain ⟨η, hη_sol, hη_ω⟩ := hω_inv p hp
  have hω_sub : _root_.ODE.omegaLimitSet γ_sh ⊆ _root_.ODE.omegaLimitSet γ := by
    intro q hq
    rw [_root_.ODE.mem_omegaLimitSet_iff_exists_seq] at hq ⊢
    obtain ⟨u, hu_tend, hlim⟩ := hq
    refine ⟨fun k ↦ u k + t₀, ?_, hlim⟩
    exact tendsto_atTop_add_const_right _ t₀ hu_tend
  have hωS : _root_.ODE.omegaLimitSet γ ⊆ S := by
    refine Subset.trans ((_root_.ODE.omegaLimitSet_eq_iInter_closure γ).le.trans
      (iInter_subset _ (0 : ℝ))) ?_
    exact hS.closure_subset_iff.mpr (image_subset_iff.mpr fun t _ ↦ hγS t)
  have hη_S : ∀ t, η t ∈ S := fun t ↦ hωS (hω_sub (hη_ω t))
  have hη_univ : PaperLib.ODE.IsTwoSidedODESol V Set.univ (η 0) η :=
    ⟨rfl, fun _ ↦ mem_univ _, hη_sol.hasDerivAt⟩
  have hη_inj : Function.Injective η := hinj_sol hη_univ hη_S
  have hη_comp : IsCompact (closure (η '' Ici 0)) :=
    hK.of_isClosed_subset isClosed_closure (hK.isClosed.closure_subset_iff.mpr
      (image_subset_iff.mpr fun t _ ↦ hη_sol.mem_domain t))
  obtain ⟨w₀, hw₀⟩ := _root_.ODE.nonempty_omegaLimitSet_of_isCompact_closure hη_comp
  have hw₀_ω : w₀ ∈ _root_.ODE.omegaLimitSet γ := by
    have hsub_cl : _root_.ODE.omegaLimitSet η ⊆ _root_.ODE.omegaLimitSet γ := by
      refine Subset.trans ((_root_.ODE.omegaLimitSet_eq_iInter_closure η).le.trans
        (iInter_subset _ (0 : ℝ))) ?_
      exact (_root_.ODE.isClosed_omegaLimitSet γ).closure_subset_iff.mpr
        (image_subset_iff.mpr fun t _ ↦ hω_sub (hη_ω t))
    exact hsub_cl hw₀
  have hw₀S : w₀ ∈ S := hωS hw₀_ω
  have hw₀_ne : V w₀ ≠ 0 := hV_ne w₀ hw₀S
  let n : ℝ × ℝ := (-(V w₀).2, (V w₀).1)
  have hn0 : n ≠ 0 := by
    intro h; apply hw₀_ne; ext
    · simpa [n] using congrArg Prod.snd h
    · have := congrArg Prod.fst h; simp only [n, Prod.fst_zero, neg_eq_zero] at this; exact this
  have hn_pos : 0 < ‖n‖ := norm_pos_iff.mpr hn0
  have hf_cont : Continuous (fun q ↦ planarDot (V q) (V w₀)) :=
    ((continuous_fst.comp hV.continuous).mul continuous_const).add
      ((continuous_snd.comp hV.continuous).mul continuous_const)
  have hdot_pos : 0 < planarDot (V w₀) (V w₀) := by
    have h1 : (V w₀).1 ^ 2 = 0 → (V w₀).2 ^ 2 = 0 → False := fun h1 h2 ↦ hw₀_ne <| by
      ext <;> exact sq_eq_zero_iff.mp (by assumption)
    by_contra hle
    simp only [planarDot_eq, not_lt] at hle
    exact h1 (by linarith [sq_nonneg (V w₀).1, sq_nonneg (V w₀).2])
      (by linarith [sq_nonneg (V w₀).1, sq_nonneg (V w₀).2])
  obtain ⟨r_b, hr_b, hball_pos⟩ := Metric.continuousAt_iff.mp hf_cont.continuousAt
    (planarDot (V w₀) (V w₀) / 2) (half_pos hdot_pos)
  set δ := r_b / (2 * ‖n‖)
  have hδ : 0 < δ := by positivity
  have hδ_norm : δ * ‖n‖ = r_b / 2 := by dsimp only [δ]; field_simp [hn_pos.ne']
  have hpos : ∀ q ∈ Metric.closedBall w₀ (δ * ‖n‖), 0 < planarDot (V q) (V w₀) := fun q hq ↦ by
    have hq_lt : dist q w₀ < r_b :=
      (mem_closedBall.mp hq).trans_lt (by rw [hδ_norm]; exact half_lt_self hr_b)
    have h1 := hball_pos hq_lt
    rw [Real.dist_eq, abs_lt] at h1
    linarith
  obtain ⟨r_w, c_dot, δ', hr_w, hc_dot, hδ', hmargin⟩ :=
    closedBall_transversal_pos_margin hV hδ hpos
  have hpos' : ∀ q ∈ Metric.closedBall w₀ (δ' * ‖n‖), c_dot ≤ planarDot (V q) (V w₀) :=
    fun q hq ↦ hmargin q ⟨q, hq, by simpa using hr_w⟩
  set ε_s := min ((δ' - δ) / 2) (δ / 2)
  have hε_s : 0 < ε_s := lt_min (by linarith) (half_pos hδ)
  have hε_s_le1 : ε_s ≤ (δ' - δ) / 2 := min_le_left _ _
  have hε_s_le2 : ε_s ≤ δ / 2 := min_le_right _ _
  have hm₀ : (0 : ℝ) - ε_s ∈ Icc (-δ') δ' ∧ (0 : ℝ) + ε_s ∈ Icc (-δ') δ' :=
    ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  obtain ⟨η_t, ρ_t, hη_t, hρ_t, hcross⟩ := exists_transversal_crossing_near hV hw₀_ne hpos' hc_dot
    (p₀ := w₀) (s₀ := 0) hη_univ (hs₀ := ⟨by linarith, by linarith⟩) (by simp) hε_s hm₀
  have h_freq : ∀ T : ℝ, ∃ t ≥ T, dist (η t) w₀ < ρ_t := fun T ↦ by
    rw [_root_.ODE.mem_omegaLimitSet_iff_exists_seq_ge T] at hw₀
    obtain ⟨tseq, ht_ge, -, ht_lim⟩ := hw₀
    obtain ⟨N, hN⟩ := (ht_lim.eventually (Metric.ball_mem_nhds w₀ hρ_t)).exists
    exact ⟨tseq N, ht_ge N, mem_ball.mp hN⟩
  obtain ⟨T₁, _, hT₁⟩ := h_freq 0
  obtain ⟨u₁, hu₁_mem, s₁, -, hη₁, hs₁_dist⟩ := hcross T₁ hT₁
  obtain ⟨T₂, hT₂_ge, hT₂⟩ := h_freq (u₁ + η_t + 1)
  obtain ⟨u₂, hu₂_mem, s₂, -, hη₂, hs₂_dist⟩ := hcross T₂ hT₂
  have hu₁₂ : u₁ < u₂ := by linarith [hu₂_mem.1, hT₂_ge, hη_t]
  have hs₁_cc : s₁ ∈ Icc (-δ) δ := by
    have := abs_lt.mp hs₁_dist; exact ⟨by linarith, by linarith⟩
  have hs₂_cc : s₂ ∈ Icc (-δ) δ := by
    have := abs_lt.mp hs₂_dist; exact ⟨by linarith, by linarith⟩
  have hsub := omegaLimitSet_inter_transversalSegment_subsingleton hV hw₀_ne hδ hpos hγ hγ_inj
  have hmem₁ : η u₁ ∈ _root_.ODE.omegaLimitSet γ ∩
      {p : ℝ × ℝ | ∃ s ∈ Icc (-δ) δ, p = w₀ + s • (-(V w₀).2, (V w₀).1)} :=
    ⟨hω_sub (hη_ω u₁), s₁, hs₁_cc, hη₁⟩
  have hmem₂ : η u₂ ∈ _root_.ODE.omegaLimitSet γ ∩
      {p : ℝ × ℝ | ∃ s ∈ Icc (-δ) δ, p = w₀ + s • (-(V w₀).2, (V w₀).1)} :=
    ⟨hω_sub (hη_ω u₂), s₂, hs₂_cc, hη₂⟩
  exact hu₁₂.ne (hη_inj (hsub hmem₁ hmem₂))

private lemma escapesToInfinity_of_invariant_no_periodic {V : ℝ × ℝ → ℝ × ℝ}
    (hV : ContDiff ℝ 1 V) {S : Set (ℝ × ℝ)} (hS : IsClosed S)
    (hV_ne : ∀ p ∈ S, V p ≠ 0)
    (hno_per : ¬ ∃ (η : ℝ → ℝ × ℝ) (T : ℝ), 0 < T ∧ Function.Periodic η T ∧
      (¬ ∃ c, ∀ t, η t = c) ∧ (∀ t, η t ∈ S) ∧ ∀ t, HasDerivAt η (V (η t)) t)
    {γ : ℝ → ℝ × ℝ} (hγ : PaperLib.ODE.IsTwoSidedODESol V Set.univ (γ 0) γ)
    (hγS : ∀ t, γ t ∈ S) :
    EscapesToInfinity γ := by
  by_contra hnot_esc
  have hv_lip : LocallyLipschitzOn Set.univ V := fun x _ ↦
    let ⟨L, s, hs, hLs⟩ := (hV.contDiffAt (x := x)).exists_lipschitzOnWith
    ⟨L, s, nhdsWithin_le_nhds hs, hLs⟩
  have hinj : Function.Injective γ := by
    rcases PaperLib.ODE.injective_or_periodic_of_isTwoSidedODESol hv_lip hγ with
      h | ⟨T, hT, hper⟩
    · exact h
    · exfalso
      apply hno_per
      refine ⟨γ, T, hT, hper, ?_, hγS, hγ.hasDerivAt⟩
      rintro ⟨c, hc⟩
      have hγc : γ = fun _ ↦ c := funext hc
      have hd0 : HasDerivAt γ 0 0 := hγc ▸ hasDerivAt_const (0 : ℝ) c
      exact hV_ne (γ 0) (hγS 0) (hd0.unique (hγ.hasDerivAt 0)).symm
  change ¬ Tendsto (fun t ↦ ‖γ t‖) atTop atTop at hnot_esc
  rw [tendsto_atTop_atTop] at hnot_esc
  push Not at hnot_esc
  obtain ⟨R, hR⟩ := hnot_esc
  choose tseq ht_ge ht_lt using fun k : ℕ ↦ hR (k : ℝ)
  have hmem_ball : ∀ k : ℕ, γ (tseq k) ∈ Metric.closedBall (0 : ℝ × ℝ) (max R 0) := fun k ↦
    mem_closedBall_zero_iff.mpr ((ht_lt k).le.trans (le_max_left R 0))
  obtain ⟨w, -, φ, hφ_mono, hφ_lim⟩ :=
    (isCompact_closedBall (0 : ℝ × ℝ) (max R 0)).tendsto_subseq hmem_ball
  have hw_ω : w ∈ _root_.ODE.omegaLimitSet γ := by
    rw [_root_.ODE.mem_omegaLimitSet_iff_exists_seq]
    refine ⟨tseq ∘ φ, tendsto_atTop_atTop.mpr fun b ↦ ?_, hφ_lim⟩
    obtain ⟨N, hN⟩ := exists_nat_ge b
    exact ⟨N, fun n hn ↦ hN.trans (le_trans (Nat.cast_le.mpr (hn.trans (hφ_mono.id_le n)))
      (ht_ge (φ n)))⟩
  have hωS : _root_.ODE.omegaLimitSet γ ⊆ S := by
    refine Subset.trans ((_root_.ODE.omegaLimitSet_eq_iInter_closure γ).le.trans
      (iInter_subset _ (0 : ℝ))) ?_
    exact hS.closure_subset_iff.mpr (image_subset_iff.mpr fun t _ ↦ hγS t)
  have hwS : w ∈ S := hωS hw_ω
  have hw_ne : V w ≠ 0 := hV_ne w hwS
  let n : ℝ × ℝ := (-(V w).2, (V w).1)
  have hn0 : n ≠ 0 := by
    intro h; apply hw_ne; ext
    · simpa [n] using congrArg Prod.snd h
    · have := congrArg Prod.fst h; simp only [n, Prod.fst_zero, neg_eq_zero] at this; exact this
  have hn_pos : 0 < ‖n‖ := norm_pos_iff.mpr hn0
  have hf_cont : Continuous (fun q ↦ planarDot (V q) (V w)) :=
    ((continuous_fst.comp hV.continuous).mul continuous_const).add
      ((continuous_snd.comp hV.continuous).mul continuous_const)
  have hdot_pos : 0 < planarDot (V w) (V w) := by
    by_contra hle
    simp only [planarDot_eq, not_lt] at hle
    have h1 : (V w).1 ^ 2 = 0 := by linarith [sq_nonneg (V w).1, sq_nonneg (V w).2]
    have h2 : (V w).2 ^ 2 = 0 := by linarith [sq_nonneg (V w).1, sq_nonneg (V w).2]
    exact hw_ne (by ext <;> exact sq_eq_zero_iff.mp (by assumption))
  obtain ⟨r_b, hr_b, hball_pos⟩ := Metric.continuousAt_iff.mp hf_cont.continuousAt
    (planarDot (V w) (V w) / 2) (half_pos hdot_pos)
  set δ := r_b / (2 * ‖n‖)
  have hδ : 0 < δ := by positivity
  have hδ_norm : δ * ‖n‖ = r_b / 2 := by dsimp only [δ]; field_simp [hn_pos.ne']
  have hpos : ∀ q ∈ Metric.closedBall w (δ * ‖n‖), 0 < planarDot (V q) (V w) := fun q hq ↦ by
    have h1 :=
      hball_pos ((mem_closedBall.mp hq).trans_lt (by rw [hδ_norm]; exact half_lt_self hr_b))
    rw [Real.dist_eq, abs_lt] at h1
    linarith
  obtain ⟨r_w, c_dot, δ', hr_w, hc_dot, hδ', hmargin⟩ :=
    closedBall_transversal_pos_margin hV hδ hpos
  have hpos' : ∀ q ∈ Metric.closedBall w (δ' * ‖n‖), c_dot ≤ planarDot (V q) (V w) :=
    fun q hq ↦ hmargin q ⟨q, hq, by simpa using hr_w⟩
  set ε_s := min ((δ' - δ) / 2) (δ / 2)
  have hε_s : 0 < ε_s := lt_min (by linarith) (half_pos hδ)
  have hε_s_le1 : ε_s ≤ (δ' - δ) / 2 := min_le_left _ _
  have hε_s_le2 : ε_s ≤ δ / 2 := min_le_right _ _
  have hm₀ : (0 : ℝ) - ε_s ∈ Icc (-δ') δ' ∧ (0 : ℝ) + ε_s ∈ Icc (-δ') δ' :=
    ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  obtain ⟨η_t, ρ_t, hη_t, hρ_t, hcross⟩ := exists_transversal_crossing_near hV hw_ne hpos' hc_dot
    (p₀ := w) (s₀ := 0) hγ (hs₀ := ⟨by linarith, by linarith⟩) (by simp) hε_s hm₀
  have h_freq : ∀ T : ℝ, ∃ t ≥ T, dist (γ t) w < ρ_t := fun T ↦ by
    rw [_root_.ODE.mem_omegaLimitSet_iff_exists_seq_ge T] at hw_ω
    obtain ⟨u, hu_ge, -, hu_lim⟩ := hw_ω
    obtain ⟨N, hN⟩ := (hu_lim.eventually (Metric.ball_mem_nhds w hρ_t)).exists
    exact ⟨u N, hu_ge N, mem_ball.mp hN⟩
  obtain ⟨T₁, _, hT₁⟩ := h_freq 0
  obtain ⟨t₁, ht₁_mem, s₁, -, hγ₁, hs₁_dist⟩ := hcross T₁ hT₁
  obtain ⟨T₂, hT₂_ge, hT₂⟩ := h_freq (t₁ + η_t + 1)
  obtain ⟨t₂, ht₂_mem, s₂, -, hγ₂, hs₂_dist⟩ := hcross T₂ hT₂
  have ht₁₂ : t₁ < t₂ := by linarith [ht₂_mem.1, hT₂_ge, hη_t]
  have hs₁_cc : s₁ ∈ Icc (-δ) δ := by
    have := abs_lt.mp hs₁_dist; exact ⟨by linarith, by linarith⟩
  have hs₂_cc : s₂ ∈ Icc (-δ) δ := by
    have := abs_lt.mp hs₂_dist; exact ⟨by linarith, by linarith⟩
  let transSeg := {p : ℝ × ℝ | ∃ s ∈ Icc (-δ) δ, p = w + s • n}
  let A : Set ℝ := {t ∈ Icc t₁ t₂ | γ t ∈ transSeg}
  obtain ⟨δ'', _, hδ'', _, hnear⟩ := strict_sign_near_transversal hV hw_ne hδ hpos hγ
  have hℓ_pos_near : ∀ t : ℝ, γ t ∈ transSeg → ∃ ε > 0,
      (∀ u ∈ Ico (t - ε) t, planarDot (γ u - w) (V w) < 0) ∧
      (∀ u ∈ Ioc t (t + ε), 0 < planarDot (γ u - w) (V w)) := by
    rintro t ⟨s, hs, hγs⟩
    obtain ⟨ε, hε, _, h1, h2⟩ := hnear t ⟨s, ⟨(by linarith : -δ'' ≤ -δ).trans hs.1,
      hs.2.trans hδ''.le⟩, hγs⟩
    exact ⟨ε, hε, h1, h2⟩
  have htransSeg_closed : IsClosed transSeg := by
    have heq : transSeg = (fun s : ℝ ↦ w + s • n) '' Icc (-δ) δ := by
      ext p; simp [transSeg, eq_comm]
    rw [heq]
    exact (isCompact_Icc.image (by fun_prop : Continuous fun s : ℝ ↦ w + s • n)).isClosed
  have hA_comp : IsCompact A := isCompact_Icc.inter_right (htransSeg_closed.preimage hγ.continuous)
  have hA_fin : A.Finite := by
    have hcov : ∀ t ∈ A, ∃ U : Set ℝ, IsOpen U ∧ t ∈ U ∧ A ∩ U ⊆ {t} := fun t ht ↦ by
      obtain ⟨ε, hε, hneg, hpos_l⟩ := hℓ_pos_near t ht.2
      refine ⟨Ioo (t - ε) (t + ε), isOpen_Ioo, ⟨by linarith, by linarith⟩, ?_⟩
      rintro u ⟨⟨_, ⟨su, _, hγu⟩⟩, hu⟩
      by_contra hne
      have hℓu : planarDot (γ u - w) (V w) = 0 := by
        rw [hγu]
        simp only [add_sub_cancel_left, planarDot_eq, n, Prod.smul_fst, Prod.smul_snd,
          smul_eq_mul]; ring
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · linarith [hneg u ⟨hu.1.le, hlt⟩]
      · linarith [hpos_l u ⟨hgt, hu.2.le⟩]
    choose U hU_open hU_mem hU_sub using fun t : A ↦ hcov t.val t.property
    obtain ⟨F, hF⟩ := hA_comp.elim_finite_subcover (fun t : A ↦ U t) (fun t ↦ hU_open t)
      (fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, hU_mem ⟨x, hx⟩⟩)
    refine (F.finite_toSet.image Subtype.val).subset fun x hx ↦ ?_
    obtain ⟨t, htF, hxt⟩ := mem_iUnion₂.mp (hF hx)
    have heq : x = t.val := mem_singleton_iff.mp (hU_sub t ⟨hx, hxt⟩)
    exact heq ▸ ⟨t, htF, rfl⟩
  let B : Set ℝ := A ∩ Ioc t₁ t₂
  have hB_fin : B.Finite := hA_fin.subset inter_subset_left
  let Bfin : Finset ℝ := hB_fin.toFinset
  have hB_ne : Bfin.Nonempty := ⟨t₂, hB_fin.mem_toFinset.mpr
    ⟨⟨⟨ht₁₂.le, le_rfl⟩, ⟨s₂, hs₂_cc, hγ₂⟩⟩, ⟨ht₁₂, le_rfl⟩⟩⟩
  set t₂' := Bfin.min' hB_ne
  have ht₂'_mem : t₂' ∈ B := hB_fin.mem_toFinset.mp (Bfin.min'_mem hB_ne)
  have ht₁₂' : t₁ < t₂' := ht₂'_mem.2.1
  obtain ⟨s₂', hs₂'_cc, hγ₂'⟩ := ht₂'_mem.1.2
  have hmiss : ∀ t ∈ Ioo t₁ t₂', ∀ s ∈ Icc (-δ) δ, γ t ≠ w + s • (-(V w).2, (V w).1) := by
    intro t ht s hs heq
    have htB : t ∈ Bfin := hB_fin.mem_toFinset.mpr
      ⟨⟨⟨ht.1.le, ht.2.le.trans ht₂'_mem.2.2⟩, ⟨s, hs, heq⟩⟩, ⟨ht.1, ht.2.le.trans ht₂'_mem.2.2⟩⟩
    have hle : t₂' ≤ t := Bfin.min'_le t htB
    linarith [ht.2]
  have htrap := transversal_consecutive_trap hV hw_ne hδ hpos hγ hinj ht₁₂' hs₁_cc hs₂'_cc
    hγ₁ hγ₂' hmiss
  let seg : ℝ → ℝ × ℝ := fun u ↦ (1 - u) • γ t₂' + u • γ t₁
  let C : Set (ℝ × ℝ) := (γ '' Icc t₁ t₂') ∪ (seg '' Icc 0 1)
  have hne_s : s₁ ≠ s₂' := fun h ↦ ht₁₂'.ne (hinj (hγ₁.trans (by rw [h, ← hγ₂'])))
  have hmiss_seg : ∀ t ∈ Ioo t₁ t₂', ∀ u ∈ Icc (0 : ℝ) 1, γ t ≠ seg u := fun t ht u hu heq ↦ by
    apply hmiss t ht ((1 - u) * s₂' + u * s₁) ⟨by nlinarith [hs₁_cc.1, hs₂'_cc.1, hu.1, hu.2],
      by nlinarith [hs₁_cc.2, hs₂'_cc.2, hu.1, hu.2]⟩
    rw [heq]; simp only [seg, hγ₁, hγ₂']; module
  have hC : _root_.ODE.IsPlanarJordanCurve C :=
    isPlanarJordanCurve_orbit_segment ht₁₂' hγ.continuous hinj hne_s hγ₁ hγ₂' hn0 hmiss_seg
  have hK_comp : IsCompact (closure (_root_.ODE.planarJordanInside C)) :=
    hC.isCompact_closure_planarJordanInside
  rcases htrap with hfwd | hbwd
  · exact not_bdd_forward_of_invariant_no_periodic hV hS hV_ne hno_per hγ hγS hK_comp hfwd
  · have hno_per_neg : ¬ ∃ (η : ℝ → ℝ × ℝ) (T : ℝ), 0 < T ∧ Function.Periodic η T ∧
        (¬ ∃ c, ∀ t, η t = c) ∧ (∀ t, η t ∈ S) ∧ ∀ t, HasDerivAt η ((-V) (η t)) t := by
      rintro ⟨η, T, hT, hper, hnc, hηS, hη⟩
      apply hno_per
      refine ⟨fun t ↦ η (-t), T, hT, fun t ↦ ?_,
        fun ⟨c, hc⟩ ↦ hnc ⟨c, fun t ↦ by simpa using hc (-t)⟩, fun t ↦ hηS (-t), fun t ↦ ?_⟩
      · have h1 := hper (-t - T)
        rw [sub_add_cancel] at h1
        dsimp only
        rw [show -(t + T) = -t - T by ring]
        exact h1.symm
      · have hd := (hη (-t)).scomp t (hasDerivAt_neg t)
        rw [Pi.neg_apply, neg_one_smul, neg_neg] at hd
        exact hd
    have hV_neg : ContDiff ℝ 1 (-V) := hV.neg
    have hγ_neg : PaperLib.ODE.IsTwoSidedODESol (-V) Set.univ
        (γ (-0)) (fun t ↦ γ (-t)) := by
      simpa using hγ.neg
    exact not_bdd_forward_of_invariant_no_periodic hV_neg hS
      (fun p hp ↦ neg_ne_zero.mpr (hV_ne p hp)) hno_per_neg hγ_neg (fun t ↦ hγS (-t)) hK_comp
      (t₀ := -t₁) (fun t ht ↦ hbwd (-t) (by linarith))

/-- For any point `q` in the frontier of `ODE.regionOfAttraction F p₀` of a planar $C^1$
everywhere-Hurwitz vector field, the full two-sided rescaled orbit `t ↦ rescaledFlow F t q` stays
in `frontier (ODE.regionOfAttraction F p₀)` and escapes to infinity in both forward and backward
time. -/
theorem escapesToInfinity_of_mem_frontier_regionOfAttraction
    {F : ℝ × ℝ → ℝ × ℝ} (hF : ContDiff ℝ 1 F)
    {p₀ : ℝ × ℝ} (h0 : F p₀ = 0) (hH : ∀ p, IsHurwitz2 (planarJac F p))
    {q : ℝ × ℝ} (hq : q ∈ frontier (_root_.ODE.regionOfAttraction F p₀)) :
    (∀ t : ℝ, rescaledFlow F t q ∈ frontier (_root_.ODE.regionOfAttraction F p₀)) ∧
      EscapesToInfinity (fun t ↦ rescaledFlow F t q) ∧
      EscapesToInfinity (fun t ↦ rescaledFlow F (-t) q) := by
  let A := _root_.ODE.regionOfAttraction F p₀
  have hA_eq : A = {p : ℝ × ℝ | Tendsto (fun s : ℝ ↦ rescaledFlow F s p) atTop (𝓝 p₀)} :=
    regionOfAttraction_eq_rescaled hF h0
  have h_inv_mem : ∀ (t : ℝ) (p : ℝ × ℝ), p ∈ A ↔ rescaledFlow F t p ∈ A := fun t p ↦ by
    rw [hA_eq]; simp only [mem_ofPred_eq]
    have hshift : (fun s : ℝ ↦ rescaledFlow F s (rescaledFlow F t p)) =
        (fun s : ℝ ↦ rescaledFlow F (s + t) p) := by
      funext s; exact (rescaledFlow_add hF s t p).symm
    rw [hshift]
    have hid_add : ∀ c : ℝ, Tendsto (fun s : ℝ ↦ s + c) atTop atTop := fun c ↦
      tendsto_atTop_add_const_right atTop c tendsto_id
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · simpa [Function.comp_def] using h.comp (hid_add t)
    · simpa [Function.comp_def, neg_add_cancel_right] using h.comp (hid_add (-t))
  have hflow_cont : Continuous (fun q : ℝ × (ℝ × ℝ) ↦ rescaledFlow F q.1 q.2) :=
    rescaledFlow_continuous hF
  have hfront : ∀ t : ℝ, rescaledFlow F t q ∈ frontier A := fun t ↦ by
    let φ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) :=
      { toFun := fun p ↦ rescaledFlow F t p
        invFun := fun p ↦ rescaledFlow F (-t) p
        left_inv := fun p ↦ by
          dsimp only
          rw [← rescaledFlow_add hF (-t) t p, neg_add_cancel]
          exact (rescaledFlow_isTwoSidedODESol hF p).apply_zero
        right_inv := fun p ↦ by
          dsimp only
          rw [← rescaledFlow_add hF t (-t) p, add_neg_cancel]
          exact (rescaledFlow_isTwoSidedODESol hF p).apply_zero
        continuous_toFun := hflow_cont.comp (continuous_const.prodMk continuous_id)
        continuous_invFun := hflow_cont.comp (continuous_const.prodMk continuous_id) }
    have hpre : φ ⁻¹' A = A := by ext p; exact (h_inv_mem t p).symm
    have h1 : q ∈ φ ⁻¹' frontier A := by rwa [φ.preimage_frontier, hpre]
    exact h1
  have hV := rescaledField_contDiff hF
  have hS : IsClosed (frontier A) := isClosed_frontier
  have hV_ne : ∀ p ∈ frontier A, rescaledField F p ≠ 0 := fun p hp heq ↦ by
    have hne := frontier_regionOfAttraction_ne_zero_of_hurwitz hF h0 (fun q _ ↦ hH q) p hp
    apply hne
    have hmul : (1 + (F p).1 ^ 2 + (F p).2 ^ 2) • rescaledField F p = F p := by
      rw [rescaledField_def, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
    rw [← hmul, heq, smul_zero]
  have hno_per : ¬ ∃ (η : ℝ → ℝ × ℝ) (T : ℝ), 0 < T ∧ Function.Periodic η T ∧
      (¬ ∃ c, ∀ t, η t = c) ∧ (∀ t, η t ∈ frontier A) ∧
      ∀ t, HasDerivAt η (rescaledField F (η t)) t := by
    rintro ⟨η, T, hT, hper, hnc, _, hη⟩
    exact rescaled_no_periodicOrbit_of_hurwitz hF hH ⟨η, T, hT, hper, hnc, hη⟩
  have hno_per_neg : ¬ ∃ (η : ℝ → ℝ × ℝ) (T : ℝ), 0 < T ∧ Function.Periodic η T ∧
      (¬ ∃ c, ∀ t, η t = c) ∧ (∀ t, η t ∈ frontier A) ∧
      ∀ t, HasDerivAt η ((-rescaledField F) (η t)) t := by
    rintro ⟨η, T, hT, hper, hnc, _, hη⟩
    apply rescaled_no_periodicOrbit_of_hurwitz hF hH
    refine ⟨fun t ↦ η (-t), T, hT, fun t ↦ ?_,
      fun ⟨c, hc⟩ ↦ hnc ⟨c, fun t ↦ by simpa using hc (-t)⟩, fun t ↦ ?_⟩
    · have h1 := hper (-t - T)
      rw [sub_add_cancel] at h1
      dsimp only
      rw [show -(t + T) = -t - T by ring]
      exact h1.symm
    · have hd := (hη (-t)).scomp t (hasDerivAt_neg t)
      rw [Pi.neg_apply, neg_one_smul, neg_neg] at hd
      exact hd
  have hV_neg : ContDiff ℝ 1 (-rescaledField F) := hV.neg
  have hγ_sol := rescaledFlow_isTwoSidedODESol hF q
  have hγ_fwd : PaperLib.ODE.IsTwoSidedODESol (rescaledField F) Set.univ
      (rescaledFlow F 0 q) (fun t ↦ rescaledFlow F t q) := by
    simpa [hγ_sol.apply_zero] using hγ_sol
  have hγ_bwd : PaperLib.ODE.IsTwoSidedODESol (-rescaledField F) Set.univ
      (rescaledFlow F (-0) q) (fun t ↦ rescaledFlow F (-t) q) := by
    simpa [hγ_sol.apply_zero] using hγ_sol.neg
  refine ⟨hfront, ?_, ?_⟩
  · exact escapesToInfinity_of_invariant_no_periodic hV hS hV_ne hno_per hγ_fwd hfront
  · exact escapesToInfinity_of_invariant_no_periodic hV_neg hS
      (fun p hp ↦ neg_ne_zero.mpr (hV_ne p hp)) hno_per_neg hγ_bwd (fun t ↦ hfront (-t))

private lemma norm_exp_mul_I_sub_one (θ : ℝ) :
    ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ = 2 * |Real.sin (θ / 2)| := by
  rw [Complex.norm_eq_sqrt_sq_add_sq]
  simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  have hid : (Real.cos θ - 1) ^ 2 + Real.sin θ ^ 2 = (2 * Real.sin (θ / 2)) ^ 2 := by
    have h1 := Real.cos_two_mul (θ / 2)
    have h2 := Real.sin_two_mul (θ / 2)
    have h3 := Real.sin_sq_add_cos_sq (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at h1 h2
    have h4 : Real.cos (θ / 2) ^ 2 - 1 = -(Real.sin (θ / 2) ^ 2) := by linarith
    calc (Real.cos θ - 1) ^ 2 + Real.sin θ ^ 2
        = 4 * (Real.cos (θ / 2) ^ 2 - 1) ^ 2 +
            4 * Real.sin (θ / 2) ^ 2 * Real.cos (θ / 2) ^ 2 := by rw [h1, h2]; ring
      _ = 4 * Real.sin (θ / 2) ^ 2 * (Real.sin (θ / 2) ^ 2 + Real.cos (θ / 2) ^ 2) := by
            rw [h4]; ring
      _ = (2 * Real.sin (θ / 2)) ^ 2 := by rw [h3]; ring
  rw [hid, Real.sqrt_sq_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]

/-- Near a circular boundary point `w` (`‖w‖ = R₀`) of a Jordan curve `C` avoiding
`ball w r ∩ {z | R₀ < ‖z‖}`, every outer point `z ∈ ball w (r / 4)` with `R₀ < ‖z‖` lies on the
same side of `C` (`jordanInside C` or `jordanOutside C`) as `((R₀ + r / 4) / R₀) w`. -/
theorem radial_crescent_same_side {C : Set ℂ} (hJC : TauCeti.IsJordanCurve C)
    {w : ℂ} {R₀ r : ℝ} (hw : ‖w‖ = R₀) (hR₀ : 0 < R₀) (hr : 0 < r) (hrR : r < R₀)
    (hC_out : ∀ z ∈ Metric.ball w r, R₀ < ‖z‖ → z ∉ C)
    {z : ℂ} (hz_ball : dist z w < r / 4) (hz_gt : R₀ < ‖z‖) :
    z ∈ TauCeti.jordanInside C ↔
      (((R₀ + r / 4) / R₀ : ℝ) : ℂ) * w ∈ TauCeti.jordanInside C := by
  let p_out : ℂ := (((R₀ + r / 4) / R₀ : ℝ) : ℂ) * w
  let p_z : ℂ := (((R₀ + r / 4) / ‖z‖ : ℝ) : ℂ) * z
  let w_z : ℂ := ((R₀ / ‖z‖ : ℝ) : ℂ) * z
  have hz_pos : 0 < ‖z‖ := hR₀.trans hz_gt
  have hwz_norm : ‖w_z‖ = R₀ := by
    dsimp only [w_z]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hR₀, abs_of_pos hz_pos,
      div_mul_cancel₀ _ hz_pos.ne']
  have hz_w_le : ‖z‖ - R₀ ≤ dist z w := by
    rw [← hw, dist_eq_norm]
    have htri := norm_add_le (z - w) w
    rw [sub_add_cancel] at htri
    linarith
  have hwz_dist : ‖w_z - w‖ < r / 2 := by
    have h1 : ‖w_z - z‖ = ‖z‖ - R₀ := by
      have heq : w_z - z = (((R₀ - ‖z‖) / ‖z‖ : ℝ) : ℂ) * z := by
        dsimp only [w_z]; push_cast; ring_nf; field_simp [hz_pos.ne']
      rw [heq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div,
        abs_of_pos hz_pos, abs_of_nonpos (sub_nonpos.mpr hz_gt.le), neg_sub]
      field_simp [hz_pos.ne']
    calc ‖w_z - w‖ ≤ ‖w_z - z‖ + ‖z - w‖ := norm_sub_le_norm_sub_add_norm_sub _ z _
      _ = (‖z‖ - R₀) + dist z w := by rw [h1, dist_eq_norm]
      _ ≤ 2 * dist z w := by linarith
      _ < r / 2 := by linarith
  let u : ℂ := w / w_z
  have hwz_ne : w_z ≠ 0 := by rw [← norm_pos_iff, hwz_norm]; exact hR₀
  have hu_norm : ‖u‖ = 1 := by simp [u, hw, hwz_norm, hR₀.ne']
  have hu_re : 0 < u.re := by
    have h1 : ‖u - 1‖ < 1 / 2 := by
      rw [show u - 1 = (w - w_z) / w_z by simp [u, div_sub_one hwz_ne], norm_div, hwz_norm,
        norm_sub_rev]
      exact (div_lt_div_of_pos_right hwz_dist hR₀).trans (by
        rw [div_lt_div_iff₀ hR₀ (by norm_num : (0 : ℝ) < 2)]; linarith)
    have h2 := (Complex.abs_re_le_norm (u - 1)).trans_lt h1
    rw [Complex.sub_re, Complex.one_re, abs_lt] at h2
    linarith
  let δ : ℝ := Complex.arg u
  have hδ_abs : |δ| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hu_re)
  have hu_exp : Complex.exp ((δ : ℂ) * Complex.I) = u := by
    simpa [δ, hu_norm] using Complex.norm_mul_exp_arg_mul_I u
  let γ₁ : ℝ → ℂ := fun t ↦ ((((1 - t) * ‖z‖ + t * (R₀ + r / 4)) / ‖z‖ : ℝ) : ℂ) * z
  let γ₂ : ℝ → ℂ := fun t ↦ p_z * Complex.exp (((t - 1) * δ : ℝ) * Complex.I)
  let γ : ℝ → ℂ := fun t ↦ if t ≤ 1 then γ₁ t else γ₂ t
  have hγ_cont : ContinuousOn γ (Icc 0 2) := by
    have h1 : ContinuousOn γ₁ (Icc 0 1) := by fun_prop
    have h2 : ContinuousOn γ₂ (Icc 1 2) := by fun_prop
    have h12 : γ₁ 1 = γ₂ 1 := by simp [γ₁, γ₂, p_z]
    refine ContinuousOn.if (fun t ht ↦ ?_) (h1.mono (fun t ht ↦ ?_)) (h2.mono (fun t ht ↦ ?_))
    · rw [show {a : ℝ | a ≤ 1} = Iic 1 from rfl, frontier_Iic] at ht
      rcases ht.2 with rfl
      exact h12
    · have hcl : t ∈ Iic (1 : ℝ) := by
        simpa only [show {a : ℝ | a ≤ 1} = Iic 1 from rfl, isClosed_Iic.closure_eq] using ht.2
      exact ⟨ht.1.1, hcl⟩
    · have hcl : t ∈ Ici (1 : ℝ) := by
        have h2 := ht.2
        rw [show {a : ℝ | ¬a ≤ 1} = Ioi 1 from by ext; simp, closure_Ioi] at h2
        exact h2
      exact ⟨hcl, ht.1.2⟩
  have hγ_avoid : Disjoint (γ '' Icc 0 2) C := by
    rw [Set.disjoint_left]
    rintro _ ⟨t, ht, rfl⟩ hC
    rcases le_or_gt t 1 with ht1 | ht1
    · simp only [γ, ht1, ↓reduceIte] at hC
      have hrad : R₀ < ‖γ₁ t‖ := by
        have hpos : 0 < (1 - t) * ‖z‖ + t * (R₀ + r / 4) := by
          nlinarith [ht.1, ht1, hz_pos, hR₀, hr]
        have hnorm : ‖γ₁ t‖ = (1 - t) * ‖z‖ + t * (R₀ + r / 4) := by
          dsimp only [γ₁]
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hpos,
            abs_of_pos hz_pos, div_mul_cancel₀ _ hz_pos.ne']
        rw [hnorm]
        rcases eq_or_lt_of_le ht1 with rfl | ht_lt
        · linarith
        · nlinarith [ht.1, ht_lt, hz_gt, hr]
      have hball : γ₁ t ∈ Metric.ball w r := by
        rw [Metric.mem_ball, dist_eq_norm]
        have hdiff : γ₁ t - w_z =
            ((((1 - t) * (‖z‖ - R₀) + t * (r / 4)) / ‖z‖ : ℝ) : ℂ) * z := by
          dsimp only [γ₁, w_z]; push_cast
          field_simp [Complex.ofReal_ne_zero.mpr hz_pos.ne']; ring
        have hd_pos : 0 ≤ (1 - t) * (‖z‖ - R₀) + t * (r / 4) := by
          nlinarith [ht.1, ht1, hz_gt, hr]
        have hdn : ‖γ₁ t - w_z‖ ≤ r / 4 := by
          rw [hdiff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hz_pos,
            abs_of_nonneg hd_pos]
          calc ((1 - t) * (‖z‖ - R₀) + t * (r / 4)) / ‖z‖ * ‖z‖
              = (1 - t) * (‖z‖ - R₀) + t * (r / 4) := by field_simp [hz_pos.ne']
            _ ≤ (1 - t) * (r / 4) + t * (r / 4) := by
                  gcongr; exact hz_w_le.trans hz_ball.le
            _ = r / 4 := by ring
        calc ‖γ₁ t - w‖ ≤ ‖γ₁ t - w_z‖ + ‖w_z - w‖ := norm_sub_le_norm_sub_add_norm_sub _ w_z _
          _ < r / 4 + r / 2 := add_lt_add_of_le_of_lt hdn hwz_dist
          _ < r := by linarith
      exact hC_out _ hball hrad hC
    · simp only [γ, not_le.mpr ht1, ↓reduceIte] at hC
      have hrad : R₀ < ‖γ₂ t‖ := by
        have hnorm : ‖γ₂ t‖ = R₀ + r / 4 := by
          dsimp only [γ₂, p_z]
          rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, norm_mul, Complex.norm_real,
            Real.norm_eq_abs, abs_div, abs_of_pos (by linarith : 0 < R₀ + r / 4),
            abs_of_pos hz_pos, div_mul_cancel₀ _ hz_pos.ne']
        linarith [hr]
      have hball : γ₂ t ∈ Metric.ball w r := by
        rw [Metric.mem_ball, dist_eq_norm]
        let q : ℂ := w_z * Complex.exp (((t - 1) * δ : ℝ) * Complex.I)
        have hq_diff : ‖γ₂ t - q‖ = r / 4 := by
          have heq : γ₂ t - q = (((r / 4) / ‖z‖ : ℝ) : ℂ) * z *
              Complex.exp (((t - 1) * δ : ℝ) * Complex.I) := by
            dsimp only [γ₂, p_z, q, w_z]; push_cast; ring
          rw [heq, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
            Real.norm_eq_abs, abs_div, abs_of_pos (by linarith : 0 < r / 4), abs_of_pos hz_pos]
          field_simp [hz_pos.ne']
        have hqw : ‖q - w‖ = R₀ * ‖Complex.exp (((2 - t) * δ : ℝ) * Complex.I) - 1‖ := by
          have heq : q - w = -(w_z * Complex.exp (((t - 1) * δ : ℝ) * Complex.I) *
              (Complex.exp (((2 - t) * δ : ℝ) * Complex.I) - 1)) := by
            have hexp : Complex.exp (((t - 1) * δ : ℝ) * Complex.I) *
                Complex.exp (((2 - t) * δ : ℝ) * Complex.I) =
                Complex.exp ((δ : ℂ) * Complex.I) := by
              rw [← Complex.exp_add]; congr 1; push_cast; ring
            calc q - w = q - w_z * u := by simp [u, mul_div_cancel₀ w hwz_ne]
              _ = q - w_z * Complex.exp ((δ : ℂ) * Complex.I) := by rw [hu_exp]
              _ = _ := by rw [← hexp]; dsimp only [q]; ring
          rw [heq, norm_neg, norm_mul, norm_mul, hwz_norm, Complex.norm_exp_ofReal_mul_I, mul_one]
        have habs_sin : ∀ x : ℝ, |x| ≤ Real.pi / 2 → |Real.sin x| = Real.sin |x| := fun x hx ↦ by
          rcases le_total 0 x with h | h
          · have hxp : x ≤ Real.pi := by linarith [(abs_le.mp hx).2, Real.pi_pos]
            rw [abs_of_nonneg h, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h hxp)]
          · have hnxp : -x ≤ Real.pi := by linarith [(abs_le.mp hx).1, Real.pi_pos]
            rw [abs_of_nonpos h, show |Real.sin x| = |Real.sin (-x)| by rw [Real.sin_neg, abs_neg],
              abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (neg_nonneg.mpr h) hnxp)]
        have hsin : |Real.sin ((2 - t) * δ / 2)| ≤ |Real.sin (δ / 2)| := by
          have h1b : |(2 - t) * δ / 2| ≤ Real.pi / 2 := by
            rw [abs_div, abs_mul, abs_of_nonneg (by linarith [ht.2] : 0 ≤ 2 - t),
              abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            have h2t : 2 - t ≤ 1 := by linarith [ht1]
            nlinarith [abs_lt.mp hδ_abs, abs_nonneg δ, Real.pi_pos]
          have h2b : |δ / 2| ≤ Real.pi / 2 := by
            rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            linarith [abs_lt.mp hδ_abs, Real.pi_pos]
          rw [habs_sin _ h1b, habs_sin _ h2b]
          have hle : |(2 - t) * δ / 2| ≤ |δ / 2| := by
            rw [abs_div, abs_div, abs_mul, abs_of_nonneg (by linarith [ht.2] : 0 ≤ 2 - t)]
            gcongr
            exact mul_le_of_le_one_left (abs_nonneg δ) (by linarith [ht1])
          exact Real.strictMonoOn_sin.monotoneOn
            ⟨by linarith [abs_nonneg ((2 - t) * δ / 2), Real.pi_pos], h1b⟩
            ⟨by linarith [abs_nonneg (δ / 2), Real.pi_pos], h2b⟩ hle
        have hwz_norm_eq : ‖w_z - w‖ = R₀ * ‖Complex.exp ((δ : ℂ) * Complex.I) - 1‖ := by
          have heq : w_z - w = -(w_z * (Complex.exp ((δ : ℂ) * Complex.I) - 1)) := by
            rw [hu_exp]; dsimp only [u]; field_simp [hwz_ne]; ring
          rw [heq, norm_neg, norm_mul, hwz_norm]
        have hqw_lt : ‖q - w‖ < r / 2 := by
          rw [hqw, norm_exp_mul_I_sub_one]
          calc R₀ * (2 * |Real.sin ((2 - t) * δ / 2)|)
              ≤ R₀ * (2 * |Real.sin (δ / 2)|) := by gcongr
            _ = ‖w_z - w‖ := by rw [hwz_norm_eq, norm_exp_mul_I_sub_one]
            _ < r / 2 := hwz_dist
        calc ‖γ₂ t - w‖ ≤ ‖γ₂ t - q‖ + ‖q - w‖ := norm_sub_le_norm_sub_add_norm_sub _ q _
          _ < r / 4 + r / 2 := by linarith
          _ < r := by linarith
      exact hC_out _ hball hrad hC
  have hpre : IsPreconnected (γ '' Icc 0 2) :=
    (isConnected_Icc (by norm_num)).isPreconnected.image _ hγ_cont
  have hz_mem : z ∈ γ '' Icc 0 2 := ⟨0, ⟨le_rfl, by norm_num⟩, by simp [γ, γ₁, hz_pos.ne']⟩
  have hp_mem : p_out ∈ γ '' Icc 0 2 := by
    refine ⟨2, ⟨by norm_num, le_rfl⟩, ?_⟩
    simp only [γ, show ¬(2 : ℝ) ≤ 1 by norm_num, ↓reduceIte, γ₂]
    rw [show (((2 : ℝ) - 1) * δ : ℝ) = δ by ring, hu_exp]
    dsimp only [p_z, p_out, u, w_z]
    push_cast
    have hz_ne : z ≠ 0 := by rw [← norm_pos_iff]; exact hz_pos
    field_simp [Complex.ofReal_ne_zero.mpr hz_pos.ne', Complex.ofReal_ne_zero.mpr hR₀.ne',
      hwz_ne, hz_ne]
  rcases hJC.subset_jordanInside_or_jordanOutside hpre hγ_avoid with hin | hout
  · exact iff_of_true (hin hz_mem) (hin hp_mem)
  · have hno1 : z ∉ TauCeti.jordanInside C :=
      Set.disjoint_left.mp (TauCeti.disjoint_jordanInside_jordanOutside C).symm (hout hz_mem)
    have hno2 : p_out ∉ TauCeti.jordanInside C :=
      Set.disjoint_left.mp (TauCeti.disjoint_jordanInside_jordanOutside C).symm (hout hp_mem)
    exact iff_of_false hno1 hno2

end PaperLib.Analysis.ODE.MarkusYamabeFdn.PlanarBasinEscape
