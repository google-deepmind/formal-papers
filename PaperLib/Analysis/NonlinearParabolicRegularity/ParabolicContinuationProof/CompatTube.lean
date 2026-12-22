/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import
  PaperLib.Analysis.NonlinearParabolicRegularity.ParabolicContinuationProof.CompatPoly

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Nonlinear Compatibility Jet Tube and Small-Time `HolderSpace` Bounds

Constructs compact 2-jet tubes around the initial 2-jet of `u₀` for the first nonlinear
parabolic compatibility polynomial `nlCompatPoly F u₀ 1`, and establishes small-time
`O(τ^(1 - α / 2))` `HolderSpace α` bounds on closed parabolic cylinders for smooth functions
vanishing at `t = 0`, including the PDE residual and 2-jet deviation of `nlCompatPoly F u₀ 1`.

## Main declarations

* `PaperLib.Analysis.NonlinearParabolicRegularity.exists_cylHolder_small_time_bound`
* `PaperLib.Analysis.NonlinearParabolicRegularity.exists_compatPolyOne_jetTube`
* `PaperLib.Analysis.NonlinearParabolicRegularity.exists_compatPolyOne_residual_cylHolder_bound`
* `PaperLib.Analysis.NonlinearParabolicRegularity.exists_compatPolyOne_jetDiff_cylHolder_bounds`
-/

noncomputable section

namespace PaperLib.Analysis.NonlinearParabolicRegularity

open Filter Function Matrix Metric Set Topology TauCeti TauCeti.ParabolicSpaceTime TauCeti.PDE
open scoped ContDiff Matrix.Norms.Elementwise NNReal ENNReal BoundedContinuousFunction

variable {n : ℕ}

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

private abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

private abbrev Jet4 (n : ℕ) := Euc n × ℝ × Euc n × Mat n

private lemma mem_closure_cylSet_iff {Q : Set (Euc n)} {τ : ℝ} (hτ : 0 < τ)
    {p : ParabolicSpaceTime (Euc n)} :
    p ∈ closure (coordsHomeomorph ⁻¹' (Q ×ˢ Ioo 0 τ)) ↔
      p.space ∈ closure Q ∧ p.time ∈ Icc 0 τ := by
  rw [← coordsHomeomorph.preimage_closure, closure_prod_eq, closure_Ioo hτ.ne]; simp

/-- Constructs a `HolderSpace α (closure (coordsHomeomorph ⁻¹' (Q ×ˢ Ioo 0 τ))) ℝ`
element with explicit `O(τ^(1 - α / 2))` norm bound from a smooth function `f(x, t)` vanishing
at `t = 0` on `closure Q × [0, τ₁]`. -/
public theorem exists_cylHolder_small_time_bound {Q : Set (EuclideanSpace ℝ (Fin n))} {α : ℝ≥0}
    (hα₀ : 0 < α) (hα₁ : α < 1) {τ₁ : ℝ} (hτ₁_pos : 0 < τ₁) (hτ₁_le : τ₁ ≤ 1)
    {f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hf0 : ∀ x ∈ closure Q, f x 0 = 0)
    (hf_cd : ∀ z ∈ closure Q ×ˢ Set.Icc (0 : ℝ) τ₁, ContDiffAt ℝ ∞ (Function.uncurry f) z)
    (hQ_comp : IsCompact (closure Q)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ τ : ℝ, 0 < τ → τ ≤ τ₁ →
      ∃ g : TauCeti.HolderSpace α
          (closure (TauCeti.ParabolicSpaceTime.coordsHomeomorph ⁻¹' (Q ×ˢ Set.Ioo 0 τ))) ℝ,
        (∀ p : closure (TauCeti.ParabolicSpaceTime.coordsHomeomorph ⁻¹' (Q ×ˢ Set.Ioo 0 τ)),
          g p = f p.val.space p.val.time) ∧
        ‖g‖ ≤ M * τ ^ (1 - (α : ℝ) / 2) := by
  have hK_comp : IsCompact (closure Q ×ˢ Icc (0 : ℝ) τ₁) := hQ_comp.prod isCompact_Icc
  have hdt_cont : ContinuousOn (fun z : Euc n × ℝ ↦ |parDeriv1 none f z.1 z.2|)
      (closure Q ×ˢ Icc (0 : ℝ) τ₁) := fun z hz ↦
    ((contDiffAt_parDeriv1_top (hf_cd z hz) none).continuousAt.abs).continuousWithinAt
  obtain ⟨M_t0, hMt0⟩ := hK_comp.exists_bound_of_continuousOn hdt_cont
  let M_t : ℝ := max M_t0 0
  have hMt_nn : 0 ≤ M_t := le_max_right _ _
  have hdiff_t : ∀ x ∈ closure Q, ∀ s ∈ Icc (0 : ℝ) τ₁, DifferentiableAt ℝ (f x) s :=
    fun x hx s hs ↦ ((hf_cd (x, s) ⟨hx, hs⟩).differentiableAt (by decide)).comp s
      ((differentiableAt_const x).prodMk differentiableAt_id)
  have hMt_bd : ∀ x ∈ closure Q, ∀ t ∈ Icc (0 : ℝ) τ₁, |deriv (f x) t| ≤ M_t := fun x hx t ht ↦ by
    rw [← parDeriv1_none_eq_deriv ((hf_cd (x, t) ⟨hx, ht⟩).differentiableAt (by decide))]
    have h1 : |parDeriv1 none f x t| ≤ M_t0 := by
      simpa [Real.norm_eq_abs] using hMt0 (x, t) ⟨hx, ht⟩
    exact h1.trans (le_max_left _ _)
  have htime_lip : ∀ x ∈ closure Q, ∀ t₁ ∈ Icc (0 : ℝ) τ₁, ∀ t₂ ∈ Icc (0 : ℝ) τ₁,
      |f x t₁ - f x t₂| ≤ M_t * |t₁ - t₂| := fun x hx t₁ ht₁ t₂ ht₂ ↦ by
    simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_deriv_le
      (hdiff_t x hx) (fun t ht ↦ by rw [Real.norm_eq_abs]; exact hMt_bd x hx t ht)
      (convex_Icc 0 τ₁) ht₂ ht₁
  have hloc : LocallyLipschitzOn (closure Q ×ˢ Icc (0 : ℝ) τ₁)
      (uncurry (parDeriv1 none f)) := fun z hz ↦ by
    have h1 : ContDiffAt ℝ (1 : ℕ) (uncurry (parDeriv1 none f)) z :=
      (contDiffAt_parDeriv1_top (hf_cd z hz) none).of_le (by simp)
    obtain ⟨L₀, t, ht, hlip⟩ := h1.exists_lipschitzOnWith
    exact ⟨L₀, t, nhdsWithin_le_nhds ht, hlip⟩
  obtain ⟨L_lip, hL_lip⟩ := hloc.exists_lipschitzOnWith_of_compact hK_comp
  let L_x : ℝ := L_lip
  have hLx_nn : 0 ≤ L_x := L_lip.coe_nonneg
  have hLx_bd : ∀ x₁ ∈ closure Q, ∀ x₂ ∈ closure Q, ∀ s ∈ Icc (0 : ℝ) τ₁,
      |parDeriv1 none f x₁ s - parDeriv1 none f x₂ s| ≤ L_x * ‖x₁ - x₂‖ :=
    fun x₁ hx₁ x₂ hx₂ s hs ↦ by
      simpa [Real.dist_eq, Prod.dist_eq, dist_eq_norm, L_x] using
        hL_lip.dist_le_mul (x₁, s) ⟨hx₁, hs⟩ (x₂, s) ⟨hx₂, hs⟩
  have hspace_lip : ∀ x₁ ∈ closure Q, ∀ x₂ ∈ closure Q, ∀ t ∈ Icc (0 : ℝ) τ₁,
      |f x₁ t - f x₂ t| ≤ L_x * t * ‖x₁ - x₂‖ := fun x₁ hx₁ x₂ hx₂ t ht ↦ by
    let h : ℝ → ℝ := fun s ↦ f x₁ s - f x₂ s
    have hh0 : h 0 = 0 := by simp [h, hf0 x₁ hx₁, hf0 x₂ hx₂]
    have hdiff_h : ∀ s ∈ Icc (0 : ℝ) t, DifferentiableAt ℝ h s := fun s hs ↦
      (hdiff_t x₁ hx₁ s ⟨hs.1, hs.2.trans ht.2⟩).sub (hdiff_t x₂ hx₂ s ⟨hs.1, hs.2.trans ht.2⟩)
    have hderiv_h : ∀ s ∈ Icc (0 : ℝ) t, ‖deriv h s‖ ≤ L_x * ‖x₁ - x₂‖ := fun s hs ↦ by
      have hs' : s ∈ Icc (0 : ℝ) τ₁ := ⟨hs.1, hs.2.trans ht.2⟩
      rw [Real.norm_eq_abs, deriv_fun_sub (hdiff_t x₁ hx₁ s hs') (hdiff_t x₂ hx₂ s hs'),
        ← parDeriv1_none_eq_deriv ((hf_cd (x₁, s) ⟨hx₁, hs'⟩).differentiableAt (by decide)),
        ← parDeriv1_none_eq_deriv ((hf_cd (x₂, s) ⟨hx₂, hs'⟩).differentiableAt (by decide))]
      exact hLx_bd x₁ hx₁ x₂ hx₂ s hs'
    have h1 := Convex.norm_image_sub_le_of_norm_deriv_le hdiff_h hderiv_h
      (convex_Icc 0 t) (left_mem_Icc.mpr ht.1) (right_mem_Icc.mpr ht.1)
    rw [hh0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ht.1] at h1
    linarith
  let M_sp : ℝ := max L_x (2 * M_t)
  have hMsp_nn : 0 ≤ M_sp := le_trans hLx_nn (le_max_left _ _)
  let M : ℝ := 2 * M_t + M_sp
  refine ⟨M, by positivity, fun τ hτ_pos hτ_le ↦ ?_⟩
  have hα_pos : (0 : ℝ) < (α : ℝ) := hα₀
  have hα_lt1 : (α : ℝ) < 1 := hα₁
  have hexp_pos : (0 : ℝ) < 1 - (α : ℝ) / 2 := by linarith
  have hτ_rpow : τ ≤ τ ^ (1 - (α : ℝ) / 2) := by
    have h1 : τ ^ (1 : ℝ) ≤ τ ^ (1 - (α : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_ge hτ_pos (hτ_le.trans hτ₁_le) (by linarith)
    simpa only [Real.rpow_one] using h1
  let F_pt : ParabolicSpaceTime (Euc n) → ℝ := fun p ↦ f p.space p.time
  have hsup_bd : ∀ p ∈ closure (coordsHomeomorph ⁻¹' (Q ×ˢ Ioo 0 τ)),
      |F_pt p| ≤ M_t * τ ^ (1 - (α : ℝ) / 2) := fun p hp ↦ by
    obtain ⟨hpx, hpt⟩ := (mem_closure_cylSet_iff hτ_pos).mp hp
    have h1 := htime_lip p.space hpx p.time ⟨hpt.1, hpt.2.trans hτ_le⟩ 0
      (left_mem_Icc.mpr hτ₁_pos.le)
    rw [hf0 p.space hpx, sub_zero, sub_zero, abs_of_nonneg hpt.1] at h1
    exact (h1.trans (mul_le_mul_of_nonneg_left hpt.2 hMt_nn)).trans
      (mul_le_mul_of_nonneg_left hτ_rpow hMt_nn)
  have hhold_bd : ∀ p ∈ closure (coordsHomeomorph ⁻¹' (Q ×ˢ Ioo 0 τ)),
      ∀ q ∈ closure (coordsHomeomorph ⁻¹' (Q ×ˢ Ioo 0 τ)),
      |F_pt p - F_pt q| ≤ (M_t + M_sp) * τ ^ (1 - (α : ℝ) / 2) * dist p q ^ (α : ℝ) := by
    intro p hp q hq
    obtain ⟨hpx, hpt⟩ := (mem_closure_cylSet_iff hτ_pos).mp hp
    obtain ⟨hqx, hqt⟩ := (mem_closure_cylSet_iff hτ_pos).mp hq
    have hpt1 : p.time ∈ Icc (0 : ℝ) τ₁ := ⟨hpt.1, hpt.2.trans hτ_le⟩
    have hqt1 : q.time ∈ Icc (0 : ℝ) τ₁ := ⟨hqt.1, hqt.2.trans hτ_le⟩
    have htime_part : |f p.space p.time - f p.space q.time| ≤
        M_t * τ ^ (1 - (α : ℝ) / 2) * dist p q ^ (α : ℝ) := by
      by_cases hteq : p.time = q.time
      · rw [hteq, sub_self, abs_zero]
        exact mul_nonneg (mul_nonneg hMt_nn (Real.rpow_nonneg hτ_pos.le _))
          (Real.rpow_nonneg dist_nonneg _)
      · have hdt_pos : 0 < |p.time - q.time| := abs_pos.mpr (sub_ne_zero.mpr hteq)
        have hdt_abs : |p.time - q.time| ≤ τ := by
          rw [abs_le]; constructor <;> linarith [hpt.1, hpt.2, hqt.1, hqt.2]
        have hsplit : |p.time - q.time| =
            |p.time - q.time| ^ (1 - (α : ℝ) / 2) * (√|p.time - q.time|) ^ (α : ℝ) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hdt_pos.le, ← Real.rpow_add hdt_pos,
            show 1 - (α : ℝ) / 2 + 1 / 2 * (α : ℝ) = 1 by ring, Real.rpow_one]
        calc |f p.space p.time - f p.space q.time|
            ≤ M_t * |p.time - q.time| := htime_lip p.space hpx p.time hpt1 q.time hqt1
          _ = M_t * (|p.time - q.time| ^ (1 - (α : ℝ) / 2) * (√|p.time - q.time|) ^ (α : ℝ)) := by
              rw [← hsplit]
          _ ≤ M_t * (τ ^ (1 - (α : ℝ) / 2) * dist p q ^ (α : ℝ)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul
                (Real.rpow_le_rpow hdt_pos.le hdt_abs hexp_pos.le)
                (Real.rpow_le_rpow (Real.sqrt_nonneg _) (sqrt_abs_time_sub_le_dist p q) hα_pos.le)
                (Real.rpow_nonneg (Real.sqrt_nonneg _) _) (Real.rpow_nonneg hτ_pos.le _)) hMt_nn
          _ = M_t * τ ^ (1 - (α : ℝ) / 2) * dist p q ^ (α : ℝ) := by ring
    have hspace_part : |f p.space q.time - f q.space q.time| ≤
        M_sp * τ ^ (1 - (α : ℝ) / 2) * dist p q ^ (α : ℝ) := by
      have hdist_x : ‖p.space - q.space‖ ≤ dist p q := by
        simpa [dist_eq_norm] using dist_space_le p q
      by_cases hle1 : ‖p.space - q.space‖ ≤ 1
      · have hnx_pow : ‖p.space - q.space‖ ≤ ‖p.space - q.space‖ ^ (α : ℝ) := by
          by_cases hx0 : ‖p.space - q.space‖ = 0
          · rw [hx0, Real.zero_rpow hα_pos.ne']
          · simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge
              (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hx0)) hle1 hα_lt1.le
        calc |f p.space q.time - f q.space q.time|
            ≤ L_x * q.time * ‖p.space - q.space‖ := hspace_lip p.space hpx q.space hqx q.time hqt1
          _ ≤ M_sp * τ * dist p q ^ (α : ℝ) :=
              mul_le_mul (mul_le_mul (le_max_left _ _) hqt.2 hqt.1 hMsp_nn)
                (hnx_pow.trans (Real.rpow_le_rpow (norm_nonneg _) hdist_x hα_pos.le))
                (norm_nonneg _) (mul_nonneg hMsp_nn hτ_pos.le)
          _ ≤ M_sp * τ ^ (1 - (α : ℝ) / 2) * dist p q ^ (α : ℝ) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hτ_rpow hMsp_nn)
                (Real.rpow_nonneg dist_nonneg _)
      · push Not at hle1
        have hpt0 : ∀ y ∈ closure Q, |f y q.time| ≤ M_t * τ := fun y hy ↦ by
          have := htime_lip y hy q.time hqt1 0 (left_mem_Icc.mpr hτ₁_pos.le)
          rw [hf0 y hy, sub_zero, sub_zero, abs_of_nonneg hqt.1] at this
          exact this.trans (mul_le_mul_of_nonneg_left hqt.2 hMt_nn)
        calc |f p.space q.time - f q.space q.time|
            ≤ |f p.space q.time| + |f q.space q.time| := abs_sub _ _
          _ ≤ 2 * M_t * τ := by linarith [hpt0 p.space hpx, hpt0 q.space hqx]
          _ ≤ M_sp * τ := mul_le_mul_of_nonneg_right (le_max_right _ _) hτ_pos.le
          _ ≤ M_sp * τ ^ (1 - (α : ℝ) / 2) := mul_le_mul_of_nonneg_left hτ_rpow hMsp_nn
          _ = M_sp * τ ^ (1 - (α : ℝ) / 2) * 1 := (mul_one _).symm
          _ ≤ M_sp * τ ^ (1 - (α : ℝ) / 2) * dist p q ^ (α : ℝ) :=
              mul_le_mul_of_nonneg_left (Real.one_le_rpow (hle1.le.trans hdist_x) hα_pos.le)
                (mul_nonneg hMsp_nn (Real.rpow_nonneg hτ_pos.le _))
    have htri : |F_pt p - F_pt q| ≤
        |f p.space p.time - f p.space q.time| + |f p.space q.time - f q.space q.time| := by
      simpa [F_pt] using abs_sub_le (f p.space p.time) (f p.space q.time) (f q.space q.time)
    linarith [htri, htime_part, hspace_part]
  have hcont : ContinuousOn F_pt (closure (coordsHomeomorph ⁻¹' (Q ×ˢ Ioo 0 τ))) := fun p hp ↦ by
    obtain ⟨hpx, hpt⟩ := (mem_closure_cylSet_iff hτ_pos).mp hp
    have hc : ContinuousAt (fun q : ParabolicSpaceTime (Euc n) ↦ (q.space, q.time)) p :=
      continuous_space.continuousAt.prodMk continuous_time.continuousAt
    exact (ContinuousAt.comp (f := fun q : ParabolicSpaceTime (Euc n) ↦ (q.space, q.time))
      (g := uncurry f)
      (hf_cd (p.space, p.time) ⟨hpx, ⟨hpt.1, hpt.2.trans hτ_le⟩⟩).continuousAt
        hc).continuousWithinAt
  let C_sup : ℝ := M_t * τ ^ (1 - (α : ℝ) / 2)
  let C_hold : ℝ≥0 := ⟨(M_t + M_sp) * τ ^ (1 - (α : ℝ) / 2), by positivity⟩
  let gBCF : closure (coordsHomeomorph ⁻¹' (Q ×ˢ Ioo 0 τ)) →ᵇ ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup (fun p ↦ F_pt p.val)
      (continuousOn_iff_continuous_domRestrict.mp hcont) C_sup fun p ↦ by
        rw [Real.norm_eq_abs]; exact hsup_bd p.val p.property
  have hholdWith :
      HolderWith C_hold α (gBCF : closure (coordsHomeomorph ⁻¹' (Q ×ˢ Ioo 0 τ)) → ℝ) :=
      fun p q ↦ by
    rw [edist_dist, edist_dist, Real.dist_eq]
    have h1 := hhold_bd p.val p.property q.val q.property
    have hdp : dist p q = dist p.val q.val := rfl
    change ENNReal.ofReal |F_pt p.val - F_pt q.val| ≤
      (C_hold : ENNReal) * ENNReal.ofReal (dist p q) ^ (α : ℝ)
    rw [hdp, ENNReal.ofReal_rpow_of_nonneg (dist_nonneg (x := p.val) (y := q.val)) hα_pos.le,
      ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C_hold.coe_nonneg]
    exact ENNReal.ofReal_le_ofReal h1
  let g : HolderSpace α (closure (coordsHomeomorph ⁻¹' (Q ×ˢ Ioo 0 τ))) ℝ :=
    HolderSpace.ofBoundedContinuousFunction gBCF hholdWith.memHolder
  refine ⟨g, fun p ↦ ?_, ?_⟩
  · simp [g, gBCF, F_pt]; rfl
  · rw [HolderSpace.norm_def]
    simp only [g, HolderSpace.toBoundedContinuousFunction_ofBoundedContinuousFunction]
    have hbcf_le : ‖gBCF‖ ≤ C_sup :=
      BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ (by positivity) _
    have hnn_le : (nnHolderNorm α (gBCF : closure (coordsHomeomorph ⁻¹' (Q ×ˢ Ioo 0 τ)) → ℝ) : ℝ) ≤
        (C_hold : ℝ) := by
      exact_mod_cast ENNReal.toNNReal_mono ENNReal.coe_ne_top hholdWith.eHolderNorm_le
    have hsum : C_sup + (C_hold : ℝ) = M * τ ^ (1 - (α : ℝ) / 2) := by
      change M_t * τ ^ (1 - (α : ℝ) / 2) + (M_t + M_sp) * τ ^ (1 - (α : ℝ) / 2) =
        (2 * M_t + M_sp) * τ ^ (1 - (α : ℝ) / 2)
      ring
    linarith

/-- Constructs an explicit compact 2-jet tube `K_tube ⊆ Ω_jet` around the space-time 2-jet of
`P₁ = nlCompatPoly F u₀ 1` on `closure Q × [0, τ₁]` for a small time horizon `τ₁ ∈ (0, 1]`. -/
public theorem exists_compatPolyOne_jetTube
    {Q : Set (EuclideanSpace ℝ (Fin n))}
    {Ω_jet : Set (EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) ×
      Matrix (Fin n) (Fin n) ℝ)}
    {F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ → ℝ}
    {u₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hQ_comp : IsCompact (closure Q)) (hΩ : IsOpen Ω_jet)
    (hF_sm : ContDiffOn ℝ ∞ (fun q : _ × _ × _ × _ ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2) Ω_jet)
    (hu₀_sm : ∀ x ∈ closure Q, ContDiffAt ℝ ∞ u₀ x)
    (hjet_init : ∀ x ∈ closure Q,
      (x, u₀ x, gradient u₀ x, TauCeti.PDE.hessianMatrix u₀ x) ∈ Ω_jet) :
    let P₁ := TauCeti.PDE.nlCompatPoly F u₀ 1
    ∃ (τ₁ r_jet : ℝ)
      (K_tube : Set (EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) ×
        Matrix (Fin n) (Fin n) ℝ)),
      0 < τ₁ ∧ τ₁ ≤ 1 ∧ 0 < r_jet ∧ IsCompact K_tube ∧ K_tube ⊆ Ω_jet ∧
      (∀ x ∈ closure Q, ∀ t ∈ Set.Icc (0 : ℝ) τ₁,
        ∀ z p R,
          |z - P₁ x t| + ‖p - gradient (fun y ↦ P₁ y t) x‖ +
            (∑ i, ∑ j, |R i j - TauCeti.PDE.hessianMatrix (fun y ↦ P₁ y t) x i j|) ≤ r_jet →
          (x, z, p, R) ∈ K_tube) := by
  intro P₁
  have hP₁_sm : ∀ x ∈ closure Q, ∀ t : ℝ, ContDiffAt ℝ ∞ (uncurry P₁) (x, t) := fun x hx t ↦
    contDiffAt_nlCompatPoly hΩ hF_sm (hu₀_sm x hx) (hjet_init x hx) 1 t
  let J₀ : Euc n → Jet4 n := fun x ↦ parJet2 P₁ (x, 0)
  have hJ₀_cont : ContinuousOn J₀ (closure Q) := fun x hx ↦
    (ContinuousAt.comp (f := fun y : Euc n ↦ (y, (0 : ℝ))) (g := parJet2 P₁)
      (contDiffAt_parJet2_top (hP₁_sm x hx 0)).continuousAt
      (continuousAt_id.prodMk continuousAt_const)).continuousWithinAt
  have hK₀_comp : IsCompact (J₀ '' closure Q) := hQ_comp.image_of_continuousOn hJ₀_cont
  have hK₀_sub : J₀ '' closure Q ⊆ Ω_jet := by
    rintro _ ⟨x, hx, rfl⟩
    dsimp only [J₀]; rw [parJet2_nlCompatPoly_at_zero]; exact hjet_init x hx
  obtain ⟨ε₀, hε₀_pos, hthick_open⟩ := hK₀_comp.exists_thickening_subset_open hΩ hK₀_sub
  let δ : ℝ := ε₀ / 4
  have hδ_pos : 0 < δ := by positivity
  let K_tube : Set (Jet4 n) := Metric.cthickening (2 * δ) (J₀ '' closure Q)
  have hK_tube_sub : K_tube ⊆ Ω_jet := fun q hq ↦
    hthick_open (Metric.cthickening_subset_thickening' hε₀_pos (by dsimp only [δ]; linarith) _ hq)
  have hK_tube_comp : IsCompact K_tube :=
    Metric.isCompact_of_isClosed_isBounded Metric.isClosed_cthickening
      hK₀_comp.isBounded.cthickening
  have hP₁_jet_cont : ContinuousOn (parJet2 P₁) (closure Q ×ˢ Icc (0 : ℝ) 1) := fun z hz ↦
    (contDiffAt_parJet2_top (hP₁_sm z.1 hz.1 z.2)).continuousAt.continuousWithinAt
  have hP₁_jet_ucont : UniformContinuousOn (parJet2 P₁) (closure Q ×ˢ Icc (0 : ℝ) 1) :=
    (hQ_comp.prod isCompact_Icc).uniformContinuousOn_of_continuous hP₁_jet_cont
  obtain ⟨η, hη_pos, hη_uc⟩ := Metric.uniformContinuousOn_iff.mp hP₁_jet_ucont δ hδ_pos
  let τ₁ : ℝ := min 1 (η / 2)
  have hτ₁_pos : 0 < τ₁ := lt_min one_pos (by positivity)
  have hτ₁_le1 : τ₁ ≤ 1 := min_le_left _ _
  have hjet_close : ∀ x ∈ closure Q, ∀ t ∈ Icc (0 : ℝ) τ₁,
      dist (parJet2 P₁ (x, t)) (J₀ x) ≤ δ := fun x hx t ht ↦ by
    have hd_lt : dist (x, t) (x, (0 : ℝ)) < η := by
      rw [Prod.dist_eq, dist_self, Real.dist_eq, sub_zero, abs_of_nonneg ht.1, max_eq_right ht.1]
      exact lt_of_le_of_lt (ht.2.trans (min_le_right _ _)) (by linarith)
    exact (hη_uc (x, t) ⟨hx, ⟨ht.1, ht.2.trans hτ₁_le1⟩⟩
      (x, 0) ⟨hx, ⟨le_rfl, zero_le_one⟩⟩ hd_lt).le
  refine ⟨τ₁, δ, K_tube, hτ₁_pos, hτ₁_le1, hδ_pos, hK_tube_comp, hK_tube_sub, ?_⟩
  intro x hx t ht z p R hdist_sum
  have hmat_dist : dist R (hessianMatrix (fun y ↦ P₁ y t) x) ≤
      ∑ i, ∑ j, |R i j - hessianMatrix (fun y ↦ P₁ y t) x i j| := by
    rw [dist_eq_norm, Matrix.norm_le_iff (Finset.sum_nonneg fun i _ ↦
      Finset.sum_nonneg fun j _ ↦ abs_nonneg _)]
    intro i j
    rw [Matrix.sub_apply, Real.norm_eq_abs]
    exact (Finset.single_le_sum (f := fun b ↦ |R i b - hessianMatrix (fun y ↦ P₁ y t) x i b|)
      (fun b _ ↦ abs_nonneg _) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun a ↦ ∑ b, |R a b - hessianMatrix (fun y ↦ P₁ y t) x a b|)
        (fun a _ ↦ Finset.sum_nonneg fun b _ ↦ abs_nonneg _) (Finset.mem_univ i))
  have hd1 : dist (x, z, p, R) (parJet2 P₁ (x, t)) ≤ δ := by
    simp only [parJet2_apply, Prod.dist_eq, dist_self]
    have hz_nn : 0 ≤ |z - P₁ x t| := abs_nonneg _
    have hp_nn : 0 ≤ ‖p - gradient (fun y ↦ P₁ y t) x‖ := norm_nonneg _
    have hR_nn : 0 ≤ ∑ i, ∑ j, |R i j - hessianMatrix (fun y ↦ P₁ y t) x i j| :=
      Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg _
    refine max_le (by linarith) (max_le ?_ (max_le ?_ ?_))
    · rw [Real.dist_eq]; linarith
    · rw [dist_eq_norm]; linarith
    · exact hmat_dist.trans (by linarith)
  have htri : dist (x, z, p, R) (J₀ x) ≤ 2 * δ := by
    calc dist (x, z, p, R) (J₀ x)
        ≤ dist (x, z, p, R) (parJet2 P₁ (x, t)) + dist (parJet2 P₁ (x, t)) (J₀ x) :=
          dist_triangle _ _ _
      _ ≤ δ + δ := add_le_add hd1 (hjet_close x hx t ht)
      _ = 2 * δ := by ring
  have hmem_J₀ : J₀ x ∈ J₀ '' closure Q := ⟨x, hx, rfl⟩
  exact Metric.mem_cthickening_iff.mpr ((Metric.infEDist_le_edist_of_mem hmem_J₀).trans
    (by rw [edist_dist]; exact ENNReal.ofReal_le_ofReal htri))

/-- Small-time `O(τ^(1 - α / 2))` `HolderSpace α` bound for the PDE residual
`r₁(x, t) = ∂_t P₁(x, t) - nlOp F P₁ x t` of the first compatibility polynomial
`P₁ = nlCompatPoly F u₀ 1` on `closure (coordsHomeomorph ⁻¹' (Q ×ˢ Ioo 0 τ))`. -/
public theorem exists_compatPolyOne_residual_cylHolder_bound
    {Q : Set (EuclideanSpace ℝ (Fin n))}
    {Ω_jet : Set (EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) ×
      Matrix (Fin n) (Fin n) ℝ)}
    {F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ → ℝ}
    {u₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hQ_comp : IsCompact (closure Q)) (hΩ : IsOpen Ω_jet)
    (hF_sm : ContDiffOn ℝ ∞ (fun q : _ × _ × _ × _ ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2) Ω_jet)
    (hu₀_sm : ∀ x ∈ closure Q, ContDiffAt ℝ ∞ u₀ x)
    (hjet_init : ∀ x ∈ closure Q,
      (x, u₀ x, gradient u₀ x, TauCeti.PDE.hessianMatrix u₀ x) ∈ Ω_jet)
    {τ₁ : ℝ} (hτ₁_pos : 0 < τ₁) (hτ₁_le : τ₁ ≤ 1)
    (hP₁_in_Ω : ∀ z ∈ closure Q ×ˢ Set.Icc (0 : ℝ) τ₁,
      TauCeti.PDE.parJet2 (TauCeti.PDE.nlCompatPoly F u₀ 1) z ∈ Ω_jet)
    {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1) :
    let P₁ := TauCeti.PDE.nlCompatPoly F u₀ 1
    let r₁ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ :=
      fun x t ↦ deriv (P₁ x) t - TauCeti.PDE.nlOp F P₁ x t
    ∃ M_res : ℝ, 0 ≤ M_res ∧ ∀ τ : ℝ, 0 < τ → τ ≤ τ₁ →
      ∃ r₁_cyl : TauCeti.HolderSpace α
          (closure (TauCeti.ParabolicSpaceTime.coordsHomeomorph ⁻¹' (Q ×ˢ Set.Ioo 0 τ))) ℝ,
        (∀ p : closure (TauCeti.ParabolicSpaceTime.coordsHomeomorph ⁻¹' (Q ×ˢ Set.Ioo 0 τ)),
          r₁_cyl p = r₁ p.val.space p.val.time) ∧
        ‖r₁_cyl‖ ≤ M_res * τ ^ (1 - (α : ℝ) / 2) := by
  intro P₁ r₁
  have hP₁_sm : ∀ x ∈ closure Q, ∀ t : ℝ, ContDiffAt ℝ ∞ (uncurry P₁) (x, t) := fun x hx t ↦
    contDiffAt_nlCompatPoly hΩ hF_sm (hu₀_sm x hx) (hjet_init x hx) 1 t
  have hr₁_zero : ∀ x ∈ closure Q, r₁ x 0 = 0 := fun x hx ↦ by
    have h0 := (nlCompatPoly_residual_deriv_zero hΩ hF_sm hu₀_sm le_rfl hx
      (hjet_init x hx)).1 [] (by simp)
    simpa only [qbPDeriv_nil] using h0
  have hr₁_cd : ∀ z ∈ closure Q ×ˢ Icc (0 : ℝ) τ₁, ContDiffAt ℝ ∞ (uncurry r₁) z := fun z hz ↦ by
    have hP := hP₁_sm z.1 hz.1 z.2
    have hev : uncurry r₁ =ᶠ[𝓝 z] uncurry (fun x t ↦ parDeriv1 none P₁ x t - nlOp F P₁ x t) :=
      ((hP.of_le (by simp) : ContDiffAt ℝ (1 : ℕ) _ _).eventually (by simp)).mono fun w hw ↦ by
        simp only [uncurry, r₁, parDeriv1_none_eq_deriv (hw.differentiableAt (by decide))]
    exact ((contDiffAt_parDeriv1_top hP none).sub
      (contDiffAt_nlOp_top hΩ hF_sm hP (hP₁_in_Ω z hz))).congr_of_eventuallyEq hev
  exact exists_cylHolder_small_time_bound hα₀ hα₁ hτ₁_pos hτ₁_le hr₁_zero hr₁_cd hQ_comp

/-- Small-time `O(τ^(1 - α / 2))` `HolderSpace α` bounds for the 2-jet differences between
`P₁ = nlCompatPoly F u₀ 1` and the initial datum `u₀` on
`closure (coordsHomeomorph ⁻¹' (Q ×ˢ Ioo 0 τ))`. -/
public theorem exists_compatPolyOne_jetDiff_cylHolder_bounds
    {Q : Set (EuclideanSpace ℝ (Fin n))}
    {Ω_jet : Set (EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) ×
      Matrix (Fin n) (Fin n) ℝ)}
    {F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ → ℝ}
    {u₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hQ_comp : IsCompact (closure Q)) (hΩ : IsOpen Ω_jet)
    (hF_sm : ContDiffOn ℝ ∞ (fun q : _ × _ × _ × _ ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2) Ω_jet)
    (hu₀_sm : ∀ x ∈ closure Q, ContDiffAt ℝ ∞ u₀ x)
    (hjet_init : ∀ x ∈ closure Q,
      (x, u₀ x, gradient u₀ x, TauCeti.PDE.hessianMatrix u₀ x) ∈ Ω_jet)
    {τ₁ : ℝ} (hτ₁_pos : 0 < τ₁) (hτ₁_le : τ₁ ≤ 1)
    {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1) :
    let P₁ := TauCeti.PDE.nlCompatPoly F u₀ 1
    ∃ M_jet : ℝ, 0 ≤ M_jet ∧ ∀ τ : ℝ, 0 < τ → τ ≤ τ₁ →
      (∃ d0 : TauCeti.HolderSpace α
          (closure (TauCeti.ParabolicSpaceTime.coordsHomeomorph ⁻¹' (Q ×ˢ Set.Ioo 0 τ))) ℝ,
        (∀ p : closure (TauCeti.ParabolicSpaceTime.coordsHomeomorph ⁻¹' (Q ×ˢ Set.Ioo 0 τ)),
          d0 p = P₁ p.val.space p.val.time - u₀ p.val.space) ∧
        ‖d0‖ ≤ M_jet * τ ^ (1 - (α : ℝ) / 2)) ∧
      (∀ i : Fin n, ∃ d1 : TauCeti.HolderSpace α
          (closure (TauCeti.ParabolicSpaceTime.coordsHomeomorph ⁻¹' (Q ×ˢ Set.Ioo 0 τ))) ℝ,
        (∀ p : closure (TauCeti.ParabolicSpaceTime.coordsHomeomorph ⁻¹' (Q ×ˢ Set.Ioo 0 τ)),
          d1 p = (gradient (fun y ↦ P₁ y p.val.time) p.val.space - gradient u₀ p.val.space) i) ∧
        ‖d1‖ ≤ M_jet * τ ^ (1 - (α : ℝ) / 2)) ∧
      (∀ i j : Fin n, ∃ d2 : TauCeti.HolderSpace α
          (closure (TauCeti.ParabolicSpaceTime.coordsHomeomorph ⁻¹' (Q ×ˢ Set.Ioo 0 τ))) ℝ,
        (∀ p : closure (TauCeti.ParabolicSpaceTime.coordsHomeomorph ⁻¹' (Q ×ˢ Set.Ioo 0 τ)),
          d2 p = TauCeti.PDE.hessianMatrix (fun y ↦ P₁ y p.val.time) p.val.space i j -
            TauCeti.PDE.hessianMatrix u₀ p.val.space i j) ∧
        ‖d2‖ ≤ M_jet * τ ^ (1 - (α : ℝ) / 2)) := by
  intro P₁
  have hP₁_sm : ∀ x ∈ closure Q, ∀ t : ℝ, ContDiffAt ℝ ∞ (uncurry P₁) (x, t) := fun x hx t ↦
    contDiffAt_nlCompatPoly hΩ hF_sm (hu₀_sm x hx) (hjet_init x hx) 1 t
  have hP₁_init : ∀ x ∈ closure Q, P₁ x 0 = u₀ x := fun x _ ↦ nlCompatPoly_at_zero F u₀ 1 x
  have hd0_cd : ∀ z ∈ closure Q ×ˢ Icc (0 : ℝ) τ₁,
      ContDiffAt ℝ ∞ (uncurry (fun x t ↦ P₁ x t - u₀ x)) z := fun z hz ↦
    (hP₁_sm z.1 hz.1 z.2).sub ((hu₀_sm z.1 hz.1).comp z contDiffAt_fst)
  have hjet0_cd : ∀ z ∈ closure Q ×ˢ Icc (0 : ℝ) τ₁,
      ContDiffAt ℝ ∞ (fun w : Euc n × ℝ ↦ parJet2 P₁ (w.1, 0)) z := fun z hz ↦
    (contDiffAt_parJet2_top (hP₁_sm z.1 hz.1 0)).comp z (contDiffAt_fst.prodMk contDiffAt_const)
  have hP₁0_fun : (fun y ↦ P₁ y 0) = u₀ := funext fun y ↦ nlCompatPoly_at_zero F u₀ 1 y
  have hd1_cd : ∀ i : Fin n, ∀ z ∈ closure Q ×ˢ Icc (0 : ℝ) τ₁,
      ContDiffAt ℝ ∞ (uncurry (fun x t ↦
        (gradient (fun y ↦ P₁ y t) x - gradient u₀ x) i)) z := fun i z hz ↦ by
    have heq : uncurry (fun x t ↦ (gradient (fun y ↦ P₁ y t) x - gradient u₀ x) i) =
        fun w : Euc n × ℝ ↦
          EuclideanSpace.proj i ((parJet2 P₁ w).2.2.1 - (parJet2 P₁ (w.1, 0)).2.2.1) := by
      ext w; simp [uncurry, parJet2_apply, hP₁0_fun]
    rw [heq]
    have h1 := contDiffAt_fst.comp _ (contDiffAt_snd.comp _ (contDiffAt_snd.comp _
      (contDiffAt_parJet2_top (hP₁_sm z.1 hz.1 z.2))))
    have h0 := contDiffAt_fst.comp _ (contDiffAt_snd.comp _ (contDiffAt_snd.comp _ (hjet0_cd z hz)))
    exact (EuclideanSpace.proj i).contDiff.contDiffAt.comp z (h1.sub h0)
  have hd2_cd : ∀ i j : Fin n, ∀ z ∈ closure Q ×ˢ Icc (0 : ℝ) τ₁,
      ContDiffAt ℝ ∞ (uncurry (fun x t ↦
        hessianMatrix (fun y ↦ P₁ y t) x i j - hessianMatrix u₀ x i j)) z := fun i j z hz ↦ by
    let ev : Mat n →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
      ⟨⟨fun M : Mat n ↦ M i j, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
    have heq : uncurry (fun x t ↦ hessianMatrix (fun y ↦ P₁ y t) x i j - hessianMatrix u₀ x i j) =
        fun w : Euc n × ℝ ↦ ev ((parJet2 P₁ w).2.2.2 - (parJet2 P₁ (w.1, 0)).2.2.2) := by
      ext w
      change hessianMatrix (fun y ↦ P₁ y w.2) w.1 i j - hessianMatrix u₀ w.1 i j =
        hessianMatrix (fun y ↦ P₁ y w.2) w.1 i j - hessianMatrix (fun y ↦ P₁ y 0) w.1 i j
      rw [hP₁0_fun]
    rw [heq]
    have h1 := contDiffAt_snd.comp _ (contDiffAt_snd.comp _ (contDiffAt_snd.comp _
      (contDiffAt_parJet2_top (hP₁_sm z.1 hz.1 z.2))))
    have h0 := contDiffAt_snd.comp _ (contDiffAt_snd.comp _ (contDiffAt_snd.comp _ (hjet0_cd z hz)))
    exact ev.contDiff.contDiffAt.comp z (h1.sub h0)
  obtain ⟨M_0, hM0_nn, hM0⟩ := exists_cylHolder_small_time_bound hα₀ hα₁ hτ₁_pos hτ₁_le
    (fun x hx ↦ by simp [hP₁_init x hx]) hd0_cd hQ_comp
  choose M_1 hM1_nn hM1 using fun i : Fin n ↦
    exists_cylHolder_small_time_bound hα₀ hα₁ hτ₁_pos hτ₁_le
      (fun x _ ↦ by simp [hP₁0_fun]) (hd1_cd i) hQ_comp
  choose M_2 hM2_nn hM2 using fun i j : Fin n ↦
    exists_cylHolder_small_time_bound hα₀ hα₁ hτ₁_pos hτ₁_le
      (fun x _ ↦ by simp [hP₁0_fun]) (hd2_cd i j) hQ_comp
  let S1 : ℝ := ∑ i : Fin n, M_1 i
  let S2 : ℝ := ∑ i : Fin n, ∑ j : Fin n, M_2 i j
  have hS1_nn : 0 ≤ S1 := Finset.sum_nonneg fun i _ ↦ hM1_nn i
  have hS2_nn : 0 ≤ S2 := Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hM2_nn i j
  let M_jet : ℝ := M_0 + S1 + S2
  refine ⟨M_jet, by positivity, fun τ hτ_pos hτ_le ↦ ?_⟩
  have hτp_nn : 0 ≤ τ ^ (1 - (α : ℝ) / 2) := Real.rpow_nonneg hτ_pos.le _
  refine ⟨?_, fun i ↦ ?_, fun i j ↦ ?_⟩
  · obtain ⟨g, hg_eq, hg_bd⟩ := hM0 τ hτ_pos hτ_le
    exact ⟨g, hg_eq,
      hg_bd.trans (mul_le_mul_of_nonneg_right (by dsimp only [M_jet]; linarith) hτp_nn)⟩
  · obtain ⟨g, hg_eq, hg_bd⟩ := hM1 i τ hτ_pos hτ_le
    have hi : M_1 i ≤ S1 := Finset.single_le_sum (fun k _ ↦ hM1_nn k) (Finset.mem_univ i)
    exact ⟨g, hg_eq,
      hg_bd.trans (mul_le_mul_of_nonneg_right (by dsimp only [M_jet]; linarith) hτp_nn)⟩
  · obtain ⟨g, hg_eq, hg_bd⟩ := hM2 i j τ hτ_pos hτ_le
    have hj : M_2 i j ≤ ∑ b : Fin n, M_2 i b :=
      Finset.single_le_sum (fun b _ ↦ hM2_nn i b) (Finset.mem_univ j)
    have hi : (∑ b : Fin n, M_2 i b) ≤ S2 :=
      Finset.single_le_sum (fun a _ ↦ Finset.sum_nonneg fun b _ ↦ hM2_nn a b) (Finset.mem_univ i)
    exact ⟨g, hg_eq,
      hg_bd.trans (mul_le_mul_of_nonneg_right (by dsimp only [M_jet]; linarith) hτp_nn)⟩

end PaperLib.Analysis.NonlinearParabolicRegularity
end
