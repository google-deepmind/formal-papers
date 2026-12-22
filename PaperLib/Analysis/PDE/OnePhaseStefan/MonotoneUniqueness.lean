/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.OnePhaseStefan.VolterraExistence
public import PaperLib.Analysis.PDE.OnePhaseStefan.MaximumPrinciple

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Monotone Comparison, Data Regularization, and Uniqueness for the One-Phase Stefan Problem

Affine nondimensionalization, strict monotone comparison via a tilted-sine parabolic barrier,
quadratic `C¹` initial-data majorants, and global classical well-posedness for the one-phase Stefan
problem (under standard Lean axioms):

1. **Affine nondimensionalization and general existence**
   (`exists_isOnePhaseStefanSolution_general`): transfers normalized existence from `(1, 1, 1, 0)`
   to arbitrary positive parameters `(α, β, k, Tm)`.
2. **Strict monotone comparison** (`strict_comparison_normalized`): for `0 < s₀₁ < s₀₂`,
   `0 ≤ u₀₁ ≤ u₀₂`, and `0 ≤ q₁ ≤ q₂`, proves `s₁ t < s₂ t` and `u₁ · t ≤ u₂ · t` on `[0, s₁ t]`
   for all `t ≥ 0` via enthalpy conservation and a tilted-sine Hopf barrier at any hypothetical
   first interface contact time.
3. **`C¹([0, s₀ + δ])` majorants and uniqueness** (`isOnePhaseStefanSolution_normalized_unique`,
   `isOnePhaseStefanSolution_general_unique`, `exists_unique_isOnePhaseStefanSolution`):
   regularizing `(s₀, u₀)` from above by `(s₀ + δ, u₀_δ)` (`δ → 0⁺`) proves physical-domain
   uniqueness and completes Cannon–Fasano–Primicerio global classical well-posedness.

## Main declarations

- `PaperLib.PDE.strict_comparison_normalized`.
- `PaperLib.PDE.exists_isOnePhaseStefanSolution_general`,
  `PaperLib.PDE.isOnePhaseStefanSolution_normalized_unique`,
  `PaperLib.PDE.isOnePhaseStefanSolution_general_unique`,
  `PaperLib.PDE.exists_unique_isOnePhaseStefanSolution`.

## References

* Shumon Koga, Cenk Demir, Miroslav Krstic, *Event-Triggered Safe Stabilizing Boundary Control
  for the Stefan PDE System with Actuator Dynamics*, arXiv:2210.01454 (2022) (source licensed
  under CC BY 4.0).
-/

public section

namespace PaperLib.PDE

open Filter MeasureTheory Set
open scoped Topology ContDiff

/-! ### 1. Affine Nondimensionalization and General Classical Existence -/

private theorem isOnePhaseStefanSolution_rescale {α β k₁ k₂ Tm₁ Tm₂ s₀ lam mu : ℝ}
    {T₀ q : ℝ → ℝ} {T : ℝ → ℝ → ℝ} {s : ℝ → ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    (hsol : PDE.IsOnePhaseStefanSolution α β k₁ Tm₁ s₀ T₀ q T s) :
    PDE.IsOnePhaseStefanSolution (lam ^ 2 * α) (lam ^ 2 * β / mu) k₂ Tm₂ (lam * s₀)
      (fun x ↦ Tm₂ + mu * (T₀ (x / lam) - Tm₁))
      (fun t ↦ (k₂ * mu / (k₁ * lam)) * q t)
      (fun x t ↦ Tm₂ + mu * (T (x / lam) t - Tm₁))
      (fun t ↦ lam * s t) := by
  obtain ⟨Tx, Txx, Tt, hTxx, hTt, hTx_rlat, hTx_s, hint, hstefan, hleft⟩ :=
    hsol.exists_derivatives
  let s' : ℝ → ℝ := fun t ↦ lam * s t
  let T' : ℝ → ℝ → ℝ := fun x t ↦ Tm₂ + mu * (T (x / lam) t - Tm₁)
  let Tx' : ℝ → ℝ → ℝ := fun x t ↦ (mu / lam) * Tx (x / lam) t
  let Txx' : ℝ → ℝ → ℝ := fun x t ↦ (mu / lam ^ 2) * Txx (x / lam) t
  let Tt' : ℝ → ℝ → ℝ := fun x t ↦ mu * Tt (x / lam) t
  let φ : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1 / lam, p.2)
  have hφ_cont : Continuous φ := (continuous_fst.div_const lam).prodMk continuous_snd
  have hdiv_Icc : ∀ {b x : ℝ}, x ∈ Set.Icc 0 (lam * b) → x / lam ∈ Set.Icc 0 b := by
    intro b x hx
    refine ⟨div_nonneg hx.1 hlam.le, (div_le_iff₀ hlam).mpr ?_⟩
    linarith [hx.2, mul_comm lam b]
  have hdiv_Ioo : ∀ {b x : ℝ}, x ∈ Set.Ioo 0 (lam * b) → x / lam ∈ Set.Ioo 0 b := by
    intro b x hx
    refine ⟨div_pos hx.1 hlam, (div_lt_iff₀ hlam).mpr ?_⟩
    linarith [hx.2, mul_comm lam b]
  have hdiv_Ioc : ∀ {b x : ℝ}, x ∈ Set.Ioc 0 (lam * b) → x / lam ∈ Set.Ioc 0 b := by
    intro b x hx
    refine ⟨div_pos hx.1 hlam, (div_le_iff₀ hlam).mpr ?_⟩
    linarith [hx.2, mul_comm lam b]
  have hmap_closed : MapsTo φ (PDE.stefanClosedDomain s') (PDE.stefanClosedDomain s) :=
    fun _ hp ↦ ⟨hp.1, hdiv_Icc hp.2⟩
  have hmap_open : MapsTo φ (PDE.stefanOpenDomain s') (PDE.stefanOpenDomain s) :=
    fun _ hp ↦ ⟨hp.1, hdiv_Ioo hp.2⟩
  have hmap_rlat : MapsTo φ (PDE.stefanRightLateralDomain s') (PDE.stefanRightLateralDomain s) :=
    fun _ hp ↦ ⟨hp.1, hdiv_Ioc hp.2⟩
  have hmap_pos : MapsTo φ (PDE.stefanPosTimeDomain s') (PDE.stefanPosTimeDomain s) :=
    fun _ hp ↦ ⟨hp.1, hdiv_Icc hp.2⟩
  have hT'_cont : ContinuousOn (Function.uncurry T') (PDE.stefanClosedDomain s') :=
    (continuousOn_const.add (continuousOn_const.mul
      ((hsol.continuousOn_T.comp hφ_cont.continuousOn hmap_closed).sub
        continuousOn_const))).congr fun _ _ ↦ rfl
  have hTxx'_cont : ContinuousOn (Function.uncurry Txx') (PDE.stefanOpenDomain s') :=
    (continuousOn_const.mul (hTxx.comp hφ_cont.continuousOn hmap_open)).congr fun _ _ ↦ rfl
  have hTt'_cont : ContinuousOn (Function.uncurry Tt') (PDE.stefanOpenDomain s') :=
    (continuousOn_const.mul (hTt.comp hφ_cont.continuousOn hmap_open)).congr fun _ _ ↦ rfl
  have hTx'_rlat : ContinuousOn (Function.uncurry Tx') (PDE.stefanRightLateralDomain s') :=
    (continuousOn_const.mul (hTx_rlat.comp hφ_cont.continuousOn hmap_rlat)).congr fun _ _ ↦ rfl
  have hTx'_s : ContinuousOn (fun t ↦ Tx' (s' t) t) (Set.Ici 0) := by
    refine (hTx_s.const_mul (mu / lam)).congr fun t _ ↦ ?_
    dsimp only [Tx', s']
    rw [mul_div_cancel_left₀ (s t) hlam.ne']
  have hdw_scale : ∀ {y₀ t : ℝ},
      HasDerivWithinAt (fun y ↦ T y t) (Tx (y₀ / lam) t) (Set.Icc 0 (s t)) (y₀ / lam) →
      HasDerivWithinAt (fun y ↦ T' y t) (Tx' y₀ t) (Set.Icc 0 (s' t)) y₀ := by
    intro y₀ t hd
    have hlin : HasDerivWithinAt (fun y : ℝ ↦ y / lam) (1 / lam) (Set.Icc 0 (s' t)) y₀ := by
      simpa [one_div] using (hasDerivWithinAt_id y₀ (Set.Icc 0 (s' t))).div_const lam
    have hc := (((hd.comp y₀ hlin fun _ hy ↦ hdiv_Icc hy).sub_const Tm₁).const_mul mu).const_add
      Tm₂
    refine (hc.congr (fun _ _ ↦ rfl) rfl).congr_deriv ?_
    dsimp only [Tx']
    field_simp [hlam.ne']
  refine ⟨congrArg (lam * ·) hsol.s_zero, fun t ht ↦ mul_pos hlam (hsol.s_pos ht), hT'_cont,
    fun x hx ↦ congrArg (fun z ↦ Tm₂ + mu * (z - Tm₁)) (hsol.init_eq (hdiv_Icc hx)),
    fun t ht ↦ by
      dsimp only [T', s']
      rw [mul_div_cancel_left₀ (s t) hlam.ne', hsol.interface_eq ht, sub_self, mul_zero, add_zero],
    Tx', Txx', Tt', hTxx'_cont, hTt'_cont, hTx'_rlat, hTx'_s,
    fun t ht x hx ↦ ?_, fun t ht ↦ ?_, fun t ht hq'_at ↦ ?_⟩
  · obtain ⟨hd1, hd2, hd3, hpde⟩ := hint t ht (x / lam) (hdiv_Ioo hx)
    have hlin : HasDerivAt (fun y : ℝ ↦ y / lam) (1 / lam) x := by
      simpa [one_div] using (hasDerivAt_id x).div_const lam
    have h1 : HasDerivAt (fun y ↦ T' y t) (Tx' x t) x := by
      refine (((hd1.comp x hlin).sub_const Tm₁).const_mul mu |>.const_add Tm₂).congr_deriv ?_
      dsimp only [Tx']
      field_simp [hlam.ne']
    have h2 : HasDerivAt (fun y ↦ Tx' y t) (Txx' x t) x := by
      refine ((hd2.comp x hlin).const_mul (mu / lam)).congr_deriv ?_
      dsimp only [Txx']
      field_simp [hlam.ne']
    have h4 : Tt' x t = (lam ^ 2 * α) * Txx' x t := by
      dsimp only [Tt', Txx']
      rw [hpde]
      field_simp [hlam.ne']
    exact ⟨h1, h2, ((hd3.sub_const Tm₁).const_mul mu).const_add Tm₂, h4⟩
  · have hd_s0 : HasDerivWithinAt (fun y ↦ T y t) (Tx (s' t / lam) t)
        (Set.Icc 0 (s t)) (s' t / lam) := by
      dsimp only [s']
      rw [mul_div_cancel_left₀ (s t) hlam.ne']
      exact (hstefan t ht).1
    refine ⟨hdw_scale hd_s0, ((hstefan t ht).2.const_mul lam).congr_deriv ?_⟩
    dsimp only [Tx', s']
    rw [mul_div_cancel_left₀ (s t) hlam.ne']
    field_simp [hlam.ne', hmu.ne']
  · set c_q : ℝ := k₂ * mu / (k₁ * lam)
    have hc_q_pos : 0 < c_q := by positivity
    have hq_at : ContinuousAt q t := by
      refine (hq'_at.const_mul c_q⁻¹).congr (Eventually.of_forall fun τ ↦ ?_)
      change c_q⁻¹ * (c_q * q τ) = q τ
      field_simp [hc_q_pos.ne']
    obtain ⟨hc_left, hd0, hfk⟩ := hleft t ht hq_at
    have hφ0 : φ (0, t) = (0, t) := by simp [φ]
    have hc_left' : ContinuousWithinAt (Function.uncurry Tx') (PDE.stefanPosTimeDomain s')
        (0, t) :=
      (((hφ0 ▸ hc_left).comp hφ_cont.continuousWithinAt hmap_pos).const_mul (mu / lam)).congr
        (fun _ _ ↦ rfl) rfl
    have hfk' : -k₂ * Tx' 0 t = (k₂ * mu / (k₁ * lam)) * q t := by
      dsimp only [Tx']
      rw [zero_div, ← hfk]
      field_simp [hk₁.ne', hlam.ne']
    exact ⟨hc_left', hdw_scale (by simpa only [zero_div] using hd0), hfk'⟩

/-- **Global classical existence for general physical parameters**: transfers normalized global
existence from `(1, 1, 1, 0)` to arbitrary positive `(α, β, k)` and real `Tm`. -/
theorem exists_isOnePhaseStefanSolution_general {α β k Tm s₀ : ℝ} {T₀ q : ℝ → ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hk : 0 < k) (hs₀ : 0 < s₀)
    (hT₀_reg : ContDiffOn ℝ 1 T₀ (Set.Icc 0 s₀))
    (hT₀_ge : ∀ x ∈ Set.Icc 0 s₀, Tm ≤ T₀ x)
    (hT₀_bc : T₀ s₀ = Tm)
    (hq_pc : PDE.IsPiecewiseContinuousOnIci q)
    (hq_nn : ∀ t ≥ 0, 0 ≤ q t)
    (hq_bdd : ∃ B : ℝ, ∀ t ≥ 0, q t ≤ B) :
    ∃ (T : ℝ → ℝ → ℝ) (s : ℝ → ℝ),
      PDE.IsOnePhaseStefanSolution α β k Tm s₀ T₀ q T s := by
  set σ : ℝ := Real.sqrt α
  have hσ : 0 < σ := Real.sqrt_pos.mpr hα
  have hσ_sq : σ ^ 2 = α := Real.sq_sqrt hα.le
  set s₀_hat : ℝ := s₀ / σ
  have hs₀_hat : 0 < s₀_hat := div_pos hs₀ hσ
  let u₀ : ℝ → ℝ := fun y ↦ (β / α) * (T₀ (σ * y) - Tm)
  let q_hat : ℝ → ℝ := fun t ↦ (β / (k * σ)) * q t
  have hmaps_init : MapsTo (fun y : ℝ ↦ σ * y) (Set.Icc 0 s₀_hat) (Set.Icc 0 s₀) := by
    intro y hy
    refine ⟨mul_nonneg hσ.le hy.1, ?_⟩
    calc
      σ * y ≤ σ * (s₀ / σ) := mul_le_mul_of_nonneg_left hy.2 hσ.le
      _ = s₀ := mul_div_cancel₀ s₀ hσ.ne'
  have hu₀_reg : ContDiffOn ℝ 1 u₀ (Set.Icc 0 s₀_hat) :=
    (contDiffOn_const.mul ((hT₀_reg.comp (contDiff_const.mul contDiff_id).contDiffOn
      hmaps_init).sub contDiffOn_const)).congr fun _ _ ↦ rfl
  have hu₀_nn : ∀ y ∈ Set.Icc 0 s₀_hat, 0 ≤ u₀ y :=
    fun y hy ↦ mul_nonneg (div_nonneg hβ.le hα.le) (sub_nonneg.mpr (hT₀_ge _ (hmaps_init hy)))
  have hu₀_bc : u₀ s₀_hat = 0 := by
    dsimp only [u₀, s₀_hat]
    rw [mul_div_cancel₀ s₀ hσ.ne', hT₀_bc, sub_self, mul_zero]
  have hq_hat_pc : PDE.IsPiecewiseContinuousOnIci q_hat := hq_pc.const_mul (β / (k * σ))
  have hq_hat_nn : ∀ t ≥ 0, 0 ≤ q_hat t :=
    fun t ht ↦ mul_nonneg (by positivity) (hq_nn t ht)
  obtain ⟨B, hB⟩ := hq_bdd
  have hq_hat_bdd : ∃ B_hat : ℝ, ∀ t ≥ 0, q_hat t ≤ B_hat :=
    ⟨(β / (k * σ)) * B, fun t ht ↦ mul_le_mul_of_nonneg_left (hB t ht) (by positivity)⟩
  obtain ⟨u, s_hat, hsol_norm⟩ := exists_isOnePhaseStefanSolution_normalized hs₀_hat hu₀_reg
    hu₀_nn hu₀_bc hq_hat_pc hq_hat_nn hq_hat_bdd
  have hres := isOnePhaseStefanSolution_rescale hσ (div_pos hα hβ) one_pos hk
    (k₂ := k) (Tm₂ := Tm) hsol_norm
  have hp1 : σ ^ 2 * 1 = α := by rw [mul_one, hσ_sq]
  have hp2 : α / (α / β) = β := by field_simp [hα.ne', hβ.ne']
  have hp3 : σ * s₀_hat = s₀ := mul_div_cancel₀ s₀ hσ.ne'
  rw [hp1, hp2, hp3] at hres
  refine ⟨fun x t ↦ Tm + (α / β) * (u (x / σ) t - 0), fun t ↦ σ * s_hat t,
    hres.congr_data (fun x _ ↦ ?_) (fun t _ ↦ ?_)⟩
  · dsimp only [u₀]
    rw [sub_zero, mul_div_cancel₀ x hσ.ne']
    field_simp [hα.ne', hβ.ne']
    ring
  · dsimp only [q_hat]
    have hss : σ * σ = α := Real.mul_self_sqrt hα.le
    calc
      (k * (α / β) / (1 * σ)) * ((β / (k * σ)) * q t) =
          (α / (σ * σ)) * q t := by
        field_simp [hα.ne', hβ.ne', hk.ne', hσ.ne']
      _ = q t := by rw [hss, div_self hα.ne', one_mul]

/-! ### 2. Tilted-Sine Hopf Barrier and Strict Monotone Comparison -/


private theorem tilted_parallelogram_nonneg {t₁ t₂ r : ℝ} {γ : ℝ → ℝ}
    {d dx dxx dt : ℝ → ℝ → ℝ}
    (ht₁₂ : t₁ < t₂) (_hr : 0 < r) (hγ_cont : ContinuousOn γ (Set.Icc t₁ t₂))
    (hd_cont : ContinuousOn (Function.uncurry d)
      {p : ℝ × ℝ | p.2 ∈ Set.Icc t₁ t₂ ∧ p.1 ∈ Set.Icc (γ p.2 - r) (γ p.2)})
    (hd_init : ∀ x ∈ Set.Icc (γ t₁ - r) (γ t₁), 0 ≤ d x t₁)
    (hd_left : ∀ t ∈ Set.Ioc t₁ t₂, 0 ≤ d (γ t - r) t)
    (hd_right : ∀ t ∈ Set.Ioc t₁ t₂, 0 ≤ d (γ t) t)
    (hd_pde : ∀ t ∈ Set.Ioc t₁ t₂, ∀ x ∈ Set.Ioo (γ t - r) (γ t),
      HasDerivAt (fun y ↦ d y t) (dx x t) x ∧
      HasDerivAt (fun y ↦ dx y t) (dxx x t) x ∧
      HasDerivAt (fun τ ↦ d x τ) (dt x t) t ∧
      dxx x t ≤ dt x t) :
    ∀ p ∈ {p : ℝ × ℝ | p.2 ∈ Set.Icc t₁ t₂ ∧ p.1 ∈ Set.Icc (γ p.2 - r) (γ p.2)},
      0 ≤ d p.1 p.2 := by
  let K : Set (ℝ × ℝ) := {p | p.2 ∈ Set.Icc t₁ t₂ ∧ p.1 ∈ Set.Icc (γ p.2 - r) (γ p.2)}
  let Φ : ℝ × ℝ → ℝ × ℝ := fun q ↦ (γ q.2 - r + q.1, q.2)
  have hΦ_cont : ContinuousOn Φ (Set.Icc 0 r ×ˢ Set.Icc t₁ t₂) :=
    (((hγ_cont.comp continuousOn_snd mapsTo_snd_prod).sub continuousOn_const).add
      continuousOn_fst).prodMk continuousOn_snd
  have hK_eq : K = Φ '' (Set.Icc 0 r ×ˢ Set.Icc t₁ t₂) := by
    ext ⟨x, t⟩
    simp only [K, Φ, Set.mem_ofPred, Set.mem_image, Set.mem_prod, Set.mem_Icc, Prod.mk.injEq]
    refine ⟨fun ⟨ht, hx1, hx2⟩ ↦ ⟨(x - (γ t - r), t), ⟨⟨by linarith [hx1], by linarith [hx2]⟩, ht⟩,
      by ring, rfl⟩, ?_⟩
    rintro ⟨⟨z, τ⟩, ⟨⟨hz1, hz2⟩, hτ⟩, rfl, rfl⟩
    exact ⟨hτ, by linarith, by linarith⟩
  have hK_comp : IsCompact K := by
    rw [hK_eq]
    exact (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn hΦ_cont
  intro p₀ hp₀
  by_contra! hneg_p₀
  set ε : ℝ := (-d p₀.1 p₀.2) / (2 * (t₂ - t₁))
  have hε : 0 < ε := div_pos (neg_pos.mpr hneg_p₀) (by linarith)
  let φ : ℝ × ℝ → ℝ := fun p ↦ d p.1 p.2 + ε * (p.2 - t₁)
  have hφ_cont : ContinuousOn φ K :=
    hd_cont.add (continuousOn_const.mul (continuousOn_snd.sub continuousOn_const))
  obtain ⟨⟨xs, ts⟩, hmem_s, hmin_s⟩ := hK_comp.exists_isMinOn ⟨p₀, hp₀⟩ hφ_cont
  obtain ⟨hts_Icc, hxs_lo, hxs_hi⟩ : ts ∈ Set.Icc t₁ t₂ ∧ γ ts - r ≤ xs ∧ xs ≤ γ ts := hmem_s
  have hφ_le : φ (xs, ts) ≤ φ p₀ := isMinOn_iff.mp hmin_s p₀ hp₀
  have hφ_nn : 0 ≤ φ (xs, ts) := by
    rcases eq_or_lt_of_le hts_Icc.1 with hts_eq | hts_gt
    · rw [← hts_eq] at hxs_lo hxs_hi ⊢
      dsimp only [φ]
      rw [sub_self, mul_zero, add_zero]
      exact hd_init xs ⟨hxs_lo, hxs_hi⟩
    · rcases eq_or_lt_of_le hxs_lo with hxs_eq_l | hxs_gt_l
      · rw [← hxs_eq_l]
        dsimp only [φ]
        have hd_nn := hd_left ts ⟨hts_gt, hts_Icc.2⟩
        have ht_nn : 0 ≤ ε * (ts - t₁) := mul_nonneg hε.le (by linarith)
        linarith
      · rcases eq_or_lt_of_le hxs_hi with hxs_eq_r | hxs_lt_r
        · rw [hxs_eq_r]
          dsimp only [φ]
          have hd_nn := hd_right ts ⟨hts_gt, hts_Icc.2⟩
          have ht_nn : 0 ≤ ε * (ts - t₁) := mul_nonneg hε.le (by linarith)
          linarith
        · exfalso
          have hmin_x : IsMinOn (fun y ↦ φ (y, ts)) (Set.Ioo (γ ts - r) (γ ts)) xs :=
            fun y hy ↦ isMinOn_iff.mp hmin_s (y, ts) ⟨hts_Icc, hy.1.le, hy.2.le⟩
          have hdw_x : ∀ y ∈ Set.Ioo (γ ts - r) (γ ts),
              HasDerivAt (fun z ↦ φ (z, ts)) (dx y ts) y :=
            fun y hy ↦ (hd_pde ts ⟨hts_gt, hts_Icc.2⟩ y hy).1.add_const (ε * (ts - t₁))
          have hdxx_nn : 0 ≤ dxx xs ts :=
            second_deriv_nonneg_of_isMinOn_Ioo ⟨hxs_gt_l, hxs_lt_r⟩ hmin_x hdw_x
              (hd_pde ts ⟨hts_gt, hts_Icc.2⟩ xs ⟨hxs_gt_l, hxs_lt_r⟩).2.1
          set η_x : ℝ := min (xs - (γ ts - r)) (γ ts - xs)
          have hη_x : 0 < η_x := lt_min (by linarith) (by linarith)
          obtain ⟨δ₀, hδ₀, hγ_osc⟩ := Metric.continuousWithinAt_iff.mp (hγ_cont ts hts_Icc)
            η_x hη_x
          set δ : ℝ := min (δ₀ / 2) ((ts - t₁) / 2)
          have hδ_pos : 0 < δ := lt_min (half_pos hδ₀) (half_pos (sub_pos.mpr hts_gt))
          have hmin_t : IsMinOn (fun τ ↦ φ (xs, τ)) (Set.Icc (ts - δ) ts) ts := fun τ hτ ↦ by
            have hδ_t : δ ≤ (ts - t₁) / 2 := min_le_right _ _
            have hδ_0 : δ ≤ δ₀ / 2 := min_le_left _ _
            have hτ_Icc : τ ∈ Set.Icc t₁ t₂ := ⟨by linarith [hτ.1], hτ.2.trans hts_Icc.2⟩
            have hdist : dist τ ts < δ₀ := by
              rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hτ.2)]
              linarith [hτ.1]
            have hosc : |γ τ - γ ts| < η_x := by
              simpa only [Real.dist_eq] using hγ_osc hτ_Icc hdist
            have h1 : η_x ≤ xs - (γ ts - r) := min_le_left _ _
            have h2 : η_x ≤ γ ts - xs := min_le_right _ _
            exact isMinOn_iff.mp hmin_s (xs, τ)
              ⟨hτ_Icc, by linarith [(abs_lt.mp hosc).2], by linarith [(abs_lt.mp hosc).1]⟩
          have hdw_t : HasDerivWithinAt (fun τ ↦ φ (xs, τ)) (dt xs ts + ε)
              (Set.Icc (ts - δ) ts) ts := by
            have hlin : HasDerivWithinAt (fun τ : ℝ ↦ ε * (τ - t₁)) ε
                (Set.Icc (ts - δ) ts) ts := by
              simpa using ((hasDerivWithinAt_id ts (Set.Icc (ts - δ) ts)).sub_const t₁).const_mul ε
            exact (hd_pde ts ⟨hts_gt, hts_Icc.2⟩ xs ⟨hxs_gt_l, hxs_lt_r⟩).2.2.1.hasDerivWithinAt.add
              hlin
          have hle_t := derivWithin_Icc_right_nonpos_of_isMinOn
            (by linarith : ts - δ < ts) hmin_t hdw_t
          have hpde := (hd_pde ts ⟨hts_gt, hts_Icc.2⟩ xs ⟨hxs_gt_l, hxs_lt_r⟩).2.2.2
          linarith
  have hp₀_t : p₀.2 - t₁ ≤ t₂ - t₁ := by linarith [hp₀.1.2]
  have hmul : ε * (p₀.2 - t₁) ≤ (-d p₀.1 p₀.2) / 2 := by
    calc
      ε * (p₀.2 - t₁) ≤ ε * (t₂ - t₁) := mul_le_mul_of_nonneg_left hp₀_t hε.le
      _ = (-d p₀.1 p₀.2) / 2 := by
        dsimp only [ε]
        field_simp [(sub_pos.mpr ht₁₂).ne']
  dsimp only [φ] at hφ_le
  linarith

private theorem u_le_on_slab_of_s_le {s₀₁ s₀₂ T : ℝ} {u₀₁ u₀₂ q₁ q₂ s₁ s₂ : ℝ → ℝ}
    {u₁ u₂ : ℝ → ℝ → ℝ}
    (hT : 0 ≤ T)
    (hsol₁ : PDE.IsOnePhaseStefanSolution 1 1 1 0 s₀₁ u₀₁ q₁ u₁ s₁)
    (hsol₂ : PDE.IsOnePhaseStefanSolution 1 1 1 0 s₀₂ u₀₂ q₂ u₂ s₂)
    (hu₀_le : ∀ x ∈ Set.Icc 0 s₀₁, u₀₁ x ≤ u₀₂ x)
    (hu₀₂_nn : ∀ x ∈ Set.Icc 0 s₀₂, 0 ≤ u₀₂ x)
    (hq₁_pc : PDE.IsPiecewiseContinuousOnIci q₁)
    (hq₂_pc : PDE.IsPiecewiseContinuousOnIci q₂)
    (hq₁_nn : ∀ t ≥ 0, 0 ≤ q₁ t)
    (hq_le : ∀ t ≥ 0, q₁ t ≤ q₂ t)
    (hs_le : ∀ t ∈ Set.Icc 0 T, s₁ t ≤ s₂ t) :
    ∀ t ∈ Set.Icc 0 T, ∀ x ∈ Set.Icc 0 (s₁ t), u₁ x t ≤ u₂ x t := by
  have hq₂_nn : ∀ t ≥ 0, 0 ≤ q₂ t := fun t ht ↦ (hq₁_nn t ht).trans (hq_le t ht)
  have hu₂_nn : ∀ t ≥ 0, ∀ x ∈ Set.Icc 0 (s₂ t), 0 ≤ u₂ x t :=
    hsol₂.le_temp_of_nonneg_flux one_pos one_pos hu₀₂_nn hq₂_pc hq₂_nn
  obtain ⟨u₁x, u₁xx, u₁t, _, _, _, _, hint₁, _, hleft₁⟩ := hsol₁.exists_derivatives
  obtain ⟨u₂x, u₂xx, u₂t, _, _, _, _, hint₂, _, hleft₂⟩ := hsol₂.exists_derivatives
  obtain ⟨D₁, hD₁⟩ := hq₁_pc.exists_finset_continuousAt_Ioc hT
  obtain ⟨D₂, hD₂⟩ := hq₂_pc.exists_finset_continuousAt_Ioc hT
  classical
  let D : Finset ℝ := D₁ ∪ D₂
  let w : ℝ → ℝ → ℝ := fun x t ↦ u₂ x t - u₁ x t
  have hw_slab_cont : ContinuousOn (Function.uncurry w) (PDE.stefanSlab s₁ 0 T) := by
    have hsub₁ : PDE.stefanSlab s₁ 0 T ⊆ PDE.stefanClosedDomain s₁ :=
      PDE.stefanSlab_subset_stefanClosedDomain le_rfl
    have hsub₂ : PDE.stefanSlab s₁ 0 T ⊆ PDE.stefanClosedDomain s₂ :=
      fun p hp ↦ ⟨hp.1.1, hp.2.1, hp.2.2.trans (hs_le p.2 hp.1)⟩
    exact (hsol₂.continuousOn_T.mono hsub₂).sub (hsol₁.continuousOn_T.mono hsub₁)
  let P : ℝ → ℝ → Prop := fun a b ↦
    b ≤ T → (∀ x ∈ Set.Icc 0 (s₁ a), 0 ≤ w x a) → ∀ x ∈ Set.Icc 0 (s₁ b), 0 ≤ w x b
  have hstep : ∀ ⦃a b : ℝ⦄, 0 ≤ a → a < b → (∀ τ ∈ Set.Ioo a b, τ ∉ D) → P a b := by
    intro a b ha hab hnoD hbT ha_nn x hx
    have h_lt : ∀ τ ∈ Set.Ico a b, ∀ y ∈ Set.Icc 0 (s₁ τ), 0 ≤ w y τ := by
      intro τ hτ y hy
      rcases eq_or_lt_of_le hτ.1 with rfl | haτ
      · exact ha_nn y hy
      · set b' : ℝ := (τ + b) / 2
        have hτb' : τ < b' := by
          dsimp only [b']
          linarith [hτ.2]
        have hb'b : b' < b := by
          dsimp only [b']
          linarith [hτ.2]
        have hab' : a < b' := haτ.trans hτb'
        have hsub_K : PDE.stefanSlab s₁ a b' ⊆ PDE.stefanSlab s₁ 0 T :=
          fun p hp ↦ ⟨⟨ha.trans hp.1.1, hp.1.2.trans (hb'b.le.trans hbT)⟩, hp.2⟩
        have hnonneg := stefanSlab_nonneg_of_supersolution
          (wx := fun y u ↦ u₂x y u - u₁x y u)
          (wxx := fun y u ↦ u₂xx y u - u₁xx y u)
          (wt := fun y u ↦ u₂t y u - u₁t y u)
          hab'
          (hsol₁.continuousOn_s.mono fun u hu ↦ ha.trans hu.1)
          (fun u hu ↦ hsol₁.s_pos (ha.trans hu.1))
          (hw_slab_cont.mono hsub_K)
          ha_nn
          (fun u hu ↦ by
            have hu_nn : 0 ≤ u := ha.trans hu.1.le
            have hu_T : u ∈ Set.Icc 0 T := ⟨hu_nn, (hu.2.trans_lt hb'b).le.trans hbT⟩
            dsimp only [w]
            rw [hsol₁.interface_eq hu_nn, sub_zero]
            exact hu₂_nn u hu_nn (s₁ u) ⟨hsol₁.s_nonneg hu_nn, hs_le u hu_T⟩)
          (fun u hu ↦ by
            have hu_pos : 0 < u := ha.trans_lt hu.1
            have hu_Ioc : u ∈ Set.Ioc 0 T := ⟨hu_pos, (hu.2.trans_lt hb'b).le.trans hbT⟩
            have hnotD : u ∉ D := hnoD u ⟨hu.1, hu.2.trans_lt hb'b⟩
            rw [Finset.mem_union, not_or] at hnotD
            obtain ⟨_, hd₁_0, hfk₁⟩ := hleft₁ u hu_pos (hD₁ u hu_Ioc hnotD.1)
            obtain ⟨_, hd₂_0, hfk₂⟩ := hleft₂ u hu_pos (hD₂ u hu_Ioc hnotD.2)
            have hs_u : s₁ u ≤ s₂ u := hs_le u ⟨hu_pos.le, hu_Ioc.2⟩
            have hd₂_sub := hd₂_0.mono (Set.Icc_subset_Icc_right hs_u)
            refine ⟨u₂x 0 u - u₁x 0 u, ?_, hd₂_sub.sub hd₁_0⟩
            have hq_u := hq_le u hu_pos.le
            linarith)
          (fun u hu y hy_oo ↦ by
            have hu_pos : 0 < u := ha.trans_lt hu.1
            have hs_u : s₁ u ≤ s₂ u := hs_le u ⟨hu_pos.le, (hu.2.trans_lt hb'b).le.trans hbT⟩
            have hy_oo2 : y ∈ Set.Ioo 0 (s₂ u) := ⟨hy_oo.1, hy_oo.2.trans_le hs_u⟩
            obtain ⟨h1x, h1xx, h1t, h1pde⟩ := hint₁ u hu_pos y hy_oo
            obtain ⟨h2x, h2xx, h2t, h2pde⟩ := hint₂ u hu_pos y hy_oo2
            exact ⟨h2x.sub h1x, h2xx.sub h1xx, (h2t.sub h1t).hasDerivWithinAt, by linarith⟩)
        exact hnonneg (y, τ) ⟨⟨haτ.le, hτb'.le⟩, hy⟩
    have hs_at : ContinuousWithinAt s₁ (Set.Ico a b) b :=
      (hsol₁.continuousOn_s b (ha.trans hab.le)).mono fun τ (hτ : τ ∈ Set.Ico a b) ↦ ha.trans hτ.1
    have hcurve_lim : Tendsto (fun τ : ℝ ↦ (min x (s₁ τ), τ)) (𝓝[Set.Ico a b] b) (𝓝 (x, b)) := by
      simpa [min_eq_left hx.2] using
        (((continuousWithinAt_const : ContinuousWithinAt (fun _ : ℝ ↦ x) (Set.Ico a b) b).inf
          hs_at).prodMk continuousWithinAt_id).tendsto
    have hw_at := hw_slab_cont (x, b) ⟨⟨ha.trans hab.le, hbT⟩, hx⟩
    have hmaps : MapsTo (fun τ : ℝ ↦ (min x (s₁ τ), τ)) (Set.Ico a b) (PDE.stefanSlab s₁ 0 T) :=
      fun τ hτ ↦ ⟨⟨ha.trans hτ.1, hτ.2.le.trans hbT⟩,
        le_min hx.1 (hsol₁.s_nonneg (ha.trans hτ.1)), min_le_right x (s₁ τ)⟩
    have hw_lim : Tendsto (fun τ : ℝ ↦ w (min x (s₁ τ)) τ) (𝓝[Set.Ico a b] b) (𝓝 (w x b)) :=
      (hw_at.tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hcurve_lim,
        eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun τ hτ ↦ hmaps hτ)⟩)).congr
        fun _ ↦ rfl
    have hne : (𝓝[Set.Ico a b] b).NeBot :=
      (mem_closure_iff_nhdsWithin_neBot.mp
        (closure_Ioo hab.ne ▸ right_mem_Icc.mpr hab.le)).mono
        (nhdsWithin_mono b Set.Ioo_subset_Ico_self)
    refine ge_of_tendsto hw_lim ?_
    filter_upwards [self_mem_nhdsWithin] with τ hτ
    exact h_lt τ hτ (min x (s₁ τ))
      ⟨le_min hx.1 (hsol₁.s_nonneg (ha.trans hτ.1)), min_le_right x (s₁ τ)⟩
  have hmain : ∀ (n : ℕ) ⦃a b : ℝ⦄, 0 ≤ a → a ≤ b →
      (D.filter fun τ ↦ a < τ ∧ τ < b).card = n → P a b := by
    intro n
    refine Nat.strong_induction_on n fun n ih a b ha hab hcard ↦ ?_
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact fun _ h ↦ h
    · set B_fin : Finset ℝ := D.filter fun τ ↦ a < τ ∧ τ < b
      rcases B_fin.eq_empty_or_nonempty with hemp | ⟨c, hc⟩
      · refine hstep ha hlt fun τ hτ htD ↦ ?_
        have hmem : τ ∈ B_fin := Finset.mem_filter.mpr ⟨htD, hτ.1, hτ.2⟩
        rw [hemp] at hmem
        exact Finset.notMem_empty τ hmem
      · obtain ⟨_, hac, hcb⟩ := Finset.mem_filter.mp hc
        let B₁ : Finset ℝ := D.filter fun τ ↦ a < τ ∧ τ < c
        let B₂ : Finset ℝ := D.filter fun τ ↦ c < τ ∧ τ < b
        have hlt₁ : B₁.card < n := by
          rw [← hcard]
          refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun τ hτ ↦ ?_, ?_⟩)
          · obtain ⟨hτD, h1, h2⟩ := Finset.mem_filter.mp hτ
            exact Finset.mem_filter.mpr ⟨hτD, h1, h2.trans hcb⟩
          · intro heq
            exact (lt_irrefl c) (Finset.mem_filter.mp (heq ▸ hc)).2.2
        have hlt₂ : B₂.card < n := by
          rw [← hcard]
          refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun τ hτ ↦ ?_, ?_⟩)
          · obtain ⟨hτD, h1, h2⟩ := Finset.mem_filter.mp hτ
            exact Finset.mem_filter.mpr ⟨hτD, hac.trans h1, h2⟩
          · intro heq
            exact (lt_irrefl c) (Finset.mem_filter.mp (heq ▸ hc)).2.1
        intro hbT ha_nn
        exact ih B₂.card hlt₂ (ha.trans hac.le) hcb.le rfl hbT
          (ih B₁.card hlt₁ ha hac.le rfl (hcb.le.trans hbT) ha_nn)
  intro t ht x hx
  have hw0 : ∀ y ∈ Set.Icc 0 (s₁ 0), 0 ≤ w y 0 := by
    rw [hsol₁.s_zero]
    intro y hy
    dsimp only [w]
    rw [hsol₁.init_eq hy, hsol₂.init_eq ⟨hy.1, hy.2.trans (by
      have h0 := hs_le 0 ⟨le_rfl, hT⟩
      rwa [hsol₁.s_zero, hsol₂.s_zero] at h0)⟩]
    exact sub_nonneg.mpr (hu₀_le y hy)
  have hres := hmain _ le_rfl ht.1 rfl ht.2 hw0 x hx
  dsimp only [w] at hres
  linarith

private theorem tiltedSine_derivs_and_heat {c r ε₀ x₀ t₁ : ℝ} (hr : r ≠ 0) :
    let k_w := Real.pi / r
    let lam_t := -(c ^ 2 / 4 + k_w ^ 2)
    let γ := fun t ↦ x₀ + c * (t - t₁)
    let F := fun ξ ↦ Real.exp ((c / 2) * ξ) * Real.sin (k_w * ξ)
    let F' := fun ξ ↦ Real.exp ((c / 2) * ξ) *
      ((c / 2) * Real.sin (k_w * ξ) + k_w * Real.cos (k_w * ξ))
    let F'' := fun ξ ↦ Real.exp ((c / 2) * ξ) *
      (((c / 2) ^ 2 - k_w ^ 2) * Real.sin (k_w * ξ) + c * k_w * Real.cos (k_w * ξ))
    let ψ := fun x t ↦ ε₀ * Real.exp (lam_t * (t - t₁)) * F (γ t - x)
    let ψx := fun x t ↦ -ε₀ * Real.exp (lam_t * (t - t₁)) * F' (γ t - x)
    let ψxx := fun x t ↦ ε₀ * Real.exp (lam_t * (t - t₁)) * F'' (γ t - x)
    Continuous (Function.uncurry ψ) ∧
    (∀ t : ℝ, ψ (γ t) t = 0 ∧ ψ (γ t - r) t = 0 ∧
      ψx (γ t) t = -ε₀ * k_w * Real.exp (lam_t * (t - t₁))) ∧
    ∀ x t : ℝ,
      HasDerivAt (fun y ↦ ψ y t) (ψx x t) x ∧
      HasDerivAt (fun y ↦ ψx y t) (ψxx x t) x ∧
      HasDerivAt (fun τ ↦ ψ x τ) (ψxx x t) t := by
  intro k_w lam_t γ F F' F'' ψ ψx ψxx
  have he_d : ∀ ξ : ℝ, HasDerivAt (fun z : ℝ ↦ Real.exp ((c / 2) * z))
      (Real.exp ((c / 2) * ξ) * (c / 2)) ξ := fun ξ ↦
    (Real.hasDerivAt_exp _).comp ξ (by simpa using (hasDerivAt_id ξ).const_mul (c / 2))
  have hs_d : ∀ ξ : ℝ, HasDerivAt (fun z : ℝ ↦ Real.sin (k_w * z))
      (Real.cos (k_w * ξ) * k_w) ξ := fun ξ ↦
    (Real.hasDerivAt_sin _).comp ξ (by simpa using (hasDerivAt_id ξ).const_mul k_w)
  have hc_d : ∀ ξ : ℝ, HasDerivAt (fun z : ℝ ↦ Real.cos (k_w * z))
      (-Real.sin (k_w * ξ) * k_w) ξ := fun ξ ↦
    (Real.hasDerivAt_cos _).comp ξ (by simpa using (hasDerivAt_id ξ).const_mul k_w)
  have hdF : ∀ ξ : ℝ, HasDerivAt F (F' ξ) ξ := fun ξ ↦ by
    refine ((he_d ξ).mul (hs_d ξ)).congr_deriv ?_
    dsimp only [F']
    ring
  have hdF' : ∀ ξ : ℝ, HasDerivAt F' (F'' ξ) ξ := fun ξ ↦ by
    refine ((he_d ξ).mul (((hs_d ξ).const_mul (c / 2)).add ((hc_d ξ).const_mul k_w))).congr_deriv ?_
    dsimp only [F'', F, Pi.add_apply]
    ring
  have hψ_cont : Continuous (Function.uncurry ψ) := by
    have hξ : Continuous (fun p : ℝ × ℝ ↦ γ p.2 - p.1) :=
      (continuous_const.add (continuous_const.mul (continuous_snd.sub continuous_const))).sub
        continuous_fst
    have hF_c : Continuous F :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        (Real.continuous_sin.comp (continuous_const.mul continuous_id))
    exact ((continuous_const.mul
      (Real.continuous_exp.comp (continuous_const.mul (continuous_snd.sub continuous_const)))).mul
      (hF_c.comp hξ))
  refine ⟨hψ_cont, fun t ↦ ⟨?_, ?_, ?_⟩, fun x t ↦ ?_⟩
  · dsimp only [ψ, F]
    rw [sub_self, mul_zero, mul_zero, Real.sin_zero, mul_zero, mul_zero]
  · dsimp only [ψ, F, k_w]
    rw [sub_sub_cancel, div_mul_cancel₀ Real.pi hr, Real.sin_pi, mul_zero, mul_zero]
  · dsimp only [ψx, F']
    rw [sub_self, mul_zero, mul_zero, Real.exp_zero, Real.sin_zero, Real.cos_zero]
    ring
  · have hsub_x : HasDerivAt (fun y : ℝ ↦ γ t - y) (-1) x := by
      simpa using (hasDerivAt_id x).const_sub (γ t)
    have hx1 : HasDerivAt (fun y ↦ ψ y t) (ψx x t) x := by
      refine (((hdF (γ t - x)).comp x hsub_x).const_mul
        (ε₀ * Real.exp (lam_t * (t - t₁)))).congr_deriv ?_
      dsimp only [ψx]
      ring
    have hx2 : HasDerivAt (fun y ↦ ψx y t) (ψxx x t) x := by
      refine (((hdF' (γ t - x)).comp x hsub_x).const_mul
        (-ε₀ * Real.exp (lam_t * (t - t₁)))).congr_deriv ?_
      dsimp only [ψxx]
      ring
    have he_t : HasDerivAt (fun τ : ℝ ↦ ε₀ * Real.exp (lam_t * (τ - t₁)))
        (ε₀ * Real.exp (lam_t * (t - t₁)) * lam_t) t := by
      have h1 : HasDerivAt (fun τ : ℝ ↦ lam_t * (τ - t₁)) lam_t t := by
        simpa using ((hasDerivAt_id t).sub_const t₁).const_mul lam_t
      refine ((Real.hasDerivAt_exp _).comp t h1 |>.const_mul ε₀).congr_deriv ?_
      ring
    have hγ_t : HasDerivAt (fun τ : ℝ ↦ γ τ - x) c t := by
      dsimp only [γ]
      simpa using (((hasDerivAt_id t).sub_const t₁).const_mul c |>.const_add x₀).sub_const x
    have ht1 : HasDerivAt (fun τ ↦ ψ x τ) (ψxx x t) t := by
      refine (he_t.mul ((hdF (γ t - x)).comp t hγ_t)).congr_deriv ?_
      dsimp only [ψxx, lam_t, F, F', F'', Function.comp_apply]
      ring
    exact ⟨hx1, hx2, ht1⟩

/-- **Strict monotone comparison for normalized classical solutions**: if `s₀₁ < s₀₂`,
`u₀₁ ≤ u₀₂` on `[0, s₀₁]`, `0 ≤ u₀₂` on `[0, s₀₂]`, and `0 ≤ q₁ ≤ q₂` are piecewise
continuous on `[0, ∞)`, then `s₁ t < s₂ t` and `u₁ · t ≤ u₂ · t` on `[0, s₁ t]` for all `t ≥ 0`. -/
theorem strict_comparison_normalized {s₀₁ s₀₂ : ℝ} {u₀₁ u₀₂ q₁ q₂ s₁ s₂ : ℝ → ℝ}
    {u₁ u₂ : ℝ → ℝ → ℝ}
    (hsol₁ : PDE.IsOnePhaseStefanSolution 1 1 1 0 s₀₁ u₀₁ q₁ u₁ s₁)
    (hsol₂ : PDE.IsOnePhaseStefanSolution 1 1 1 0 s₀₂ u₀₂ q₂ u₂ s₂)
    (hs₀_lt : s₀₁ < s₀₂)
    (hu₀_le : ∀ x ∈ Set.Icc 0 s₀₁, u₀₁ x ≤ u₀₂ x)
    (hu₀₂_nn : ∀ x ∈ Set.Icc 0 s₀₂, 0 ≤ u₀₂ x)
    (hq₁_pc : PDE.IsPiecewiseContinuousOnIci q₁)
    (hq₂_pc : PDE.IsPiecewiseContinuousOnIci q₂)
    (hq₁_nn : ∀ t ≥ 0, 0 ≤ q₁ t)
    (hq_le : ∀ t ≥ 0, q₁ t ≤ q₂ t) :
    (∀ t ≥ 0, s₁ t < s₂ t) ∧
      ∀ t ≥ 0, ∀ x ∈ Set.Icc 0 (s₁ t), u₁ x t ≤ u₂ x t := by
  have hs_strict : ∀ t ≥ 0, s₁ t < s₂ t := by
    by_contra! hbad
    obtain ⟨T_bad, hT_bad_nn, hT_bad_le⟩ := hbad
    let S_bad : Set ℝ := Set.Icc 0 T_bad ∩ (fun t ↦ s₂ t - s₁ t) ⁻¹' Set.Iic 0
    have hS_ne : S_bad.Nonempty := ⟨T_bad, ⟨hT_bad_nn, le_rfl⟩, sub_nonpos.mpr hT_bad_le⟩
    have hS_closed : IsClosed S_bad :=
      ((hsol₂.continuousOn_s.sub hsol₁.continuousOn_s).mono
        Set.Icc_subset_Ici_self).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    have hS_bdd : BddBelow S_bad := ⟨0, fun _ ht ↦ ht.1.1⟩
    set t_hit : ℝ := sInf S_bad
    have ht_hit_mem : t_hit ∈ S_bad := hS_closed.csInf_mem hS_ne hS_bdd
    have ht_hit_nn : 0 ≤ t_hit := ht_hit_mem.1.1
    have hs_hit_le : s₂ t_hit ≤ s₁ t_hit := sub_nonpos.mp ht_hit_mem.2
    have ht_hit_pos : 0 < t_hit := by
      refine lt_of_le_of_ne ht_hit_nn fun h0 ↦ ?_
      rw [← h0, hsol₁.s_zero, hsol₂.s_zero] at hs_hit_le
      linarith
    have hs_lt_before : ∀ t ∈ Set.Ico 0 t_hit, s₁ t < s₂ t := by
      intro t ht
      by_contra! hge
      have hmem : t ∈ S_bad := ⟨⟨ht.1, ht.2.le.trans ht_hit_mem.1.2⟩, sub_nonpos.mpr hge⟩
      exact not_lt_of_ge (csInf_le hS_bdd hmem) ht.2
    have hs_le_Icc : ∀ t ∈ Set.Icc 0 t_hit, s₁ t ≤ s₂ t := by
      intro t ht
      rcases eq_or_lt_of_le ht.2 with rfl | hlt
      · have hne : (𝓝[Set.Ioo 0 t_hit] t_hit).NeBot :=
          mem_closure_iff_nhdsWithin_neBot.mp
            (closure_Ioo ht_hit_pos.ne ▸ right_mem_Icc.mpr ht_hit_pos.le)
        have hdiff_cont : ContinuousWithinAt (fun τ ↦ s₂ τ - s₁ τ) (Set.Ioo 0 t_hit) t_hit :=
          ((hsol₂.continuousOn_s.sub hsol₁.continuousOn_s) t_hit ht_hit_nn).mono
            fun _ hτ ↦ hτ.1.le
        have hge0 : 0 ≤ s₂ t_hit - s₁ t_hit :=
          ge_of_tendsto hdiff_cont.tendsto
            (eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun τ hτ ↦
              sub_nonneg.mpr (hs_lt_before τ ⟨hτ.1.le, hτ.2⟩).le))
        linarith
      · exact (hs_lt_before t ⟨ht.1, hlt⟩).le
    have hs_hit_eq : s₁ t_hit = s₂ t_hit := le_antisymm (hs_le_Icc t_hit ⟨ht_hit_nn, le_rfl⟩)
      hs_hit_le
    have hu_le_slab := u_le_on_slab_of_s_le ht_hit_nn hsol₁ hsol₂ hu₀_le hu₀₂_nn hq₁_pc hq₂_pc
      hq₁_nn hq_le hs_le_Icc
    have hbal₁ := hsol₁.stefanTotalEnthalpy_sub_zero_eq_integral one_pos one_pos one_pos hq₁_pc
      ht_hit_nn
    have hbal₂ := hsol₂.stefanTotalEnthalpy_sub_zero_eq_integral one_pos one_pos one_pos hq₂_pc
      ht_hit_nn
    rw [PDE.stefanTotalEnthalpy_zero_of_isOnePhaseStefanSolution hsol₁,
      PDE.stefanTotalEnthalpy_apply] at hbal₁
    rw [PDE.stefanTotalEnthalpy_zero_of_isOnePhaseStefanSolution hsol₂,
      PDE.stefanTotalEnthalpy_apply] at hbal₂
    simp only [div_one, one_mul, sub_zero] at hbal₁ hbal₂
    have hi_u1 := hsol₁.intervalIntegrable_T_slice ht_hit_nn
    have hi_u2 : IntervalIntegrable (fun x ↦ u₂ x t_hit) volume 0 (s₁ t_hit) := by
      rw [hs_hit_eq]
      exact hsol₂.intervalIntegrable_T_slice ht_hit_nn
    have hi_01 : IntervalIntegrable u₀₁ volume 0 s₀₁ := by
      have hc : ContinuousOn u₀₁ (Set.Icc 0 s₀₁) :=
        (hsol₁.s_zero ▸ hsol₁.continuousOn_T_slice le_rfl).congr fun x hx ↦
          (hsol₁.init_eq hx).symm
      exact hc.intervalIntegrable_of_Icc hsol₁.s₀_pos.le
    have hc_u02 : ContinuousOn u₀₂ (Set.Icc 0 s₀₂) :=
      (hsol₂.s_zero ▸ hsol₂.continuousOn_T_slice le_rfl).congr fun x hx ↦
        (hsol₂.init_eq hx).symm
    have hi_02_a : IntervalIntegrable u₀₂ volume 0 s₀₁ :=
      (hc_u02.mono (Set.Icc_subset_Icc_right hs₀_lt.le)).intervalIntegrable_of_Icc
        hsol₁.s₀_pos.le
    have hi_02_b : IntervalIntegrable u₀₂ volume s₀₁ s₀₂ :=
      (hc_u02.mono (Set.Icc_subset_Icc_left hsol₁.s₀_pos.le)).intervalIntegrable_of_Icc hs₀_lt.le
    have hint_pos : 0 < ∫ x in (0 : ℝ)..(s₁ t_hit), (u₂ x t_hit - u₁ x t_hit) := by
      rw [intervalIntegral.integral_sub hi_u2 hi_u1]
      have hsplit_02 := intervalIntegral.integral_add_adjacent_intervals hi_02_a hi_02_b
      have hnn_a : 0 ≤ ∫ x in (0 : ℝ)..s₀₁, (u₀₂ x - u₀₁ x) :=
        intervalIntegral.integral_nonneg hsol₁.s₀_pos.le fun x hx ↦ sub_nonneg.mpr (hu₀_le x hx)
      rw [intervalIntegral.integral_sub hi_02_a hi_01] at hnn_a
      have hnn_b : 0 ≤ ∫ x in s₀₁..s₀₂, u₀₂ x :=
        intervalIntegral.integral_nonneg hs₀_lt.le fun x hx ↦
          hu₀₂_nn x ⟨hsol₁.s₀_pos.le.trans hx.1, hx.2⟩
      have hq_mono : ∫ τ in (0 : ℝ)..t_hit, q₁ τ ≤ ∫ τ in (0 : ℝ)..t_hit, q₂ τ :=
        intervalIntegral.integral_mono_on ht_hit_nn (hq₁_pc.intervalIntegrable le_rfl ht_hit_nn)
          (hq₂_pc.intervalIntegrable le_rfl ht_hit_nn) fun τ hτ ↦ hq_le τ hτ.1
      rw [← hs_hit_eq] at hbal₂
      linarith
    let w : ℝ → ℝ → ℝ := fun x t ↦ u₂ x t - u₁ x t
    have hw_slice_cont : ContinuousOn (fun x ↦ w x t_hit) (Set.Icc 0 (s₁ t_hit)) :=
      (hs_hit_eq ▸ hsol₂.continuousOn_T_slice ht_hit_nn).sub
        (hsol₁.continuousOn_T_slice ht_hit_nn)
    have hex_x₀ : ∃ x₀ ∈ Set.Ioo 0 (s₁ t_hit), 0 < w x₀ t_hit := by
      by_contra! hall_le
      have hall_zero_oo : ∀ x ∈ Set.Ioo 0 (s₁ t_hit), w x t_hit = 0 := fun x hx ↦
        le_antisymm (hall_le x hx)
          (sub_nonneg.mpr (hu_le_slab t_hit ⟨ht_hit_nn, le_rfl⟩ x ⟨hx.1.le, hx.2.le⟩))
      have hall_zero : ∀ x ∈ Set.Icc 0 (s₁ t_hit), w x t_hit = 0 := by
        have hcl : Set.Icc 0 (s₁ t_hit) = closure (Set.Ioo 0 (s₁ t_hit)) :=
          (closure_Ioo (hsol₁.s_pos ht_hit_nn).ne).symm
        intro x hx
        have hne : (𝓝[Set.Ioo 0 (s₁ t_hit)] x).NeBot :=
          mem_closure_iff_nhdsWithin_neBot.mp (hcl ▸ hx)
        have htend : Tendsto (fun y ↦ w y t_hit) (𝓝[Set.Ioo 0 (s₁ t_hit)] x) (𝓝 (w x t_hit)) :=
          (hw_slice_cont x hx).mono Set.Ioo_subset_Icc_self
        exact tendsto_nhds_unique htend
          (tendsto_const_nhds.congr' (eventually_nhdsWithin_iff.mpr
            (Eventually.of_forall fun y hy ↦ (hall_zero_oo y hy).symm)))
      have hint_zero : ∫ x in (0 : ℝ)..(s₁ t_hit), w x t_hit = 0 := by
        refine (intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun x hx ↦ ?_).trans
          intervalIntegral.integral_zero
        rw [Set.uIcc_of_le (hsol₁.s_nonneg ht_hit_nn)] at hx
        exact hall_zero x hx
      dsimp only [w] at hint_zero
      linarith
    obtain ⟨x₀, hx₀_mem, hw_x₀_pos⟩ := hex_x₀
    have hw_slab_cont : ContinuousOn (Function.uncurry w) (PDE.stefanSlab s₁ 0 t_hit) :=
      (hsol₂.continuousOn_T.mono fun p (hp : p ∈ PDE.stefanSlab s₁ 0 t_hit) ↦
        ⟨hp.1.1, hp.2.1, hp.2.2.trans (hs_le_Icc p.2 hp.1)⟩).sub
        (hsol₁.continuousOn_T.mono (PDE.stefanSlab_subset_stefanClosedDomain le_rfl))
    set μ : ℝ := w x₀ t_hit / 2
    have hμ_pos : 0 < μ := half_pos hw_x₀_pos
    obtain ⟨δ_w, hδ_w_pos, hw_osc⟩ := Metric.continuousWithinAt_iff.mp
      (hw_slab_cont (x₀, t_hit) ⟨⟨ht_hit_nn, le_rfl⟩, hx₀_mem.1.le, hx₀_mem.2.le⟩) μ hμ_pos
    set r : ℝ := min (x₀ / 2) (min ((s₁ t_hit - x₀) / 2) (δ_w / 2))
    have hr_pos : 0 < r :=
      lt_min (half_pos hx₀_mem.1) (lt_min (half_pos (sub_pos.mpr hx₀_mem.2)) (half_pos hδ_w_pos))
    have hxr_pos : 0 < x₀ - r := by
      have : r ≤ x₀ / 2 := min_le_left _ _
      linarith [hx₀_mem.1]
    obtain ⟨τ_ms, _, hmax_ms⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr ht_hit_nn⟩
      (continuous_abs.comp_continuousOn
        (hsol₁.continuousOn_derivWithin_s.mono Set.Icc_subset_Ici_self))
    obtain ⟨M_s, hM_s_def⟩ : ∃ M_s : ℝ, M_s = |derivWithin s₁ (Set.Ici 0) τ_ms| := ⟨_, rfl⟩
    have hM_s_nn : 0 ≤ M_s := hM_s_def ▸ abs_nonneg _
    have hs₁_lip : ∀ t ∈ Set.Icc 0 t_hit, s₁ t_hit - M_s * (t_hit - t) ≤ s₁ t := by
      intro t ht
      have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := s₁) (f' := fun τ ↦ derivWithin s₁ (Set.Ici 0) τ)
        (s := Set.Icc 0 t_hit) (x := t) (y := t_hit) (C := M_s)
        (fun τ hτ ↦ by
          have hd := hsol₁.hasDerivWithinAt_s hτ.1
          rw [← hd.derivWithin (uniqueDiffOn_Ici 0 τ hτ.1)] at hd
          exact hd.mono Set.Icc_subset_Ici_self)
        (fun τ hτ ↦ by
          rw [Real.norm_eq_abs, hM_s_def]
          exact isMaxOn_iff.mp hmax_ms τ hτ)
        (convex_Icc 0 t_hit) ht ⟨ht_hit_nn, le_rfl⟩
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht.2)] at hmvt
      have h1 := (le_abs_self _).trans hmvt
      linarith
    set δ₁ : ℝ := min (t_hit / 2) (min (δ_w / 2) ((s₁ t_hit - x₀) / (M_s + 1)))
    have hδ₁_pos : 0 < δ₁ := lt_min (half_pos ht_hit_pos)
      (lt_min (half_pos hδ_w_pos) (div_pos (sub_pos.mpr hx₀_mem.2) (by positivity)))
    set t₁ : ℝ := t_hit - δ₁
    have ht₁_pos : 0 < t₁ := by
      have : δ₁ ≤ t_hit / 2 := min_le_left _ _
      dsimp only [t₁]
      linarith
    have ht₁_lt : t₁ < t_hit := by
      dsimp only [t₁]
      linarith
    set c : ℝ := (s₁ t_hit - x₀) / (t_hit - t₁)
    have hc_pos : 0 < c := div_pos (sub_pos.mpr hx₀_mem.2) (sub_pos.mpr ht₁_lt)
    have hc_ge_M : M_s ≤ c := by
      have h1 : t_hit - t₁ ≤ (s₁ t_hit - x₀) / (M_s + 1) := by
        have : δ₁ ≤ (s₁ t_hit - x₀) / (M_s + 1) :=
          (min_le_right _ _).trans (min_le_right _ _)
        dsimp only [t₁]
        linarith
      have h2 := (le_div_iff₀ (by positivity : 0 < M_s + 1)).mp h1
      have h3 : M_s + 1 ≤ c := by
        dsimp only [c]
        rw [le_div_iff₀ (sub_pos.mpr ht₁_lt)]
        linarith
      linarith
    let γ : ℝ → ℝ := fun t ↦ x₀ + c * (t - t₁)
    have hγ_t₁ : γ t₁ = x₀ := by simp [γ]
    have hγ_hit : γ t_hit = s₁ t_hit := by
      dsimp only [γ, c]
      rw [div_mul_cancel₀ _ (sub_pos.mpr ht₁_lt).ne']
      ring
    have hγ_le_s₁ : ∀ t ∈ Set.Icc t₁ t_hit, γ t ≤ s₁ t := by
      intro t ht
      have hrew : γ t = s₁ t_hit - c * (t_hit - t) := by
        rw [← hγ_hit]
        dsimp only [γ]
        ring
      have hmul : M_s * (t_hit - t) ≤ c * (t_hit - t) :=
        mul_le_mul_of_nonneg_right hc_ge_M (sub_nonneg.mpr ht.2)
      linarith [hrew, hs₁_lip t ⟨ht₁_pos.le.trans ht.1, ht.2⟩]
    have hγ_ge_x₀ : ∀ t ∈ Set.Icc t₁ t_hit, x₀ ≤ γ t := fun t ht ↦ by
      dsimp only [γ]
      have : 0 ≤ c * (t - t₁) := mul_nonneg hc_pos.le (sub_nonneg.mpr ht.1)
      linarith
    have hw_init_t₁ : ∀ x ∈ Set.Icc (γ t₁ - r) (γ t₁), μ ≤ w x t₁ := by
      rw [hγ_t₁]
      intro x hx
      have hx_slab : (x, t₁) ∈ PDE.stefanSlab s₁ 0 t_hit :=
        ⟨⟨ht₁_pos.le, ht₁_lt.le⟩, (hxr_pos.le).trans hx.1,
          hx.2.trans (hγ_t₁ ▸ hγ_le_s₁ t₁ ⟨le_rfl, ht₁_lt.le⟩)⟩
      have hdist : dist (x, t₁) (x₀, t_hit) < δ_w := by
        rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq,
          abs_of_nonpos (sub_nonpos.mpr hx.2), abs_of_nonpos (sub_nonpos.mpr ht₁_lt.le)]
        have hr_d : r ≤ δ_w / 2 := (min_le_right _ _).trans (min_le_right _ _)
        have hδ₁_d : δ₁ ≤ δ_w / 2 := (min_le_right _ _).trans (min_le_left _ _)
        dsimp only [t₁]
        exact ⟨by linarith [hx.1], by linarith⟩
      have hd_lt : |w x t₁ - w x₀ t_hit| < μ := by
        simpa only [Function.uncurry, Real.dist_eq] using hw_osc hx_slab hdist
      have : μ = w x₀ t_hit / 2 := by rfl
      linarith [(abs_lt.mp hd_lt).1]
    set ε₀ : ℝ := (μ / 2) * Real.exp (-(c / 2) * r)
    have hε₀_pos : 0 < ε₀ := mul_pos (half_pos hμ_pos) (Real.exp_pos _)
    obtain ⟨hψ_cont, hψ_bd, hψ_pde⟩ := tiltedSine_derivs_and_heat (c := c) (ε₀ := ε₀)
      (x₀ := x₀) (t₁ := t₁) hr_pos.ne'
    let k_w : ℝ := Real.pi / r
    let lam_t : ℝ := -(c ^ 2 / 4 + k_w ^ 2)
    let F : ℝ → ℝ := fun ξ ↦ Real.exp ((c / 2) * ξ) * Real.sin (k_w * ξ)
    let F' : ℝ → ℝ := fun ξ ↦ Real.exp ((c / 2) * ξ) *
      ((c / 2) * Real.sin (k_w * ξ) + k_w * Real.cos (k_w * ξ))
    let F'' : ℝ → ℝ := fun ξ ↦ Real.exp ((c / 2) * ξ) *
      (((c / 2) ^ 2 - k_w ^ 2) * Real.sin (k_w * ξ) + c * k_w * Real.cos (k_w * ξ))
    let ψ : ℝ → ℝ → ℝ := fun x t ↦ ε₀ * Real.exp (lam_t * (t - t₁)) * F (γ t - x)
    let ψx : ℝ → ℝ → ℝ := fun x t ↦ -ε₀ * Real.exp (lam_t * (t - t₁)) * F' (γ t - x)
    let ψxx : ℝ → ℝ → ℝ := fun x t ↦ ε₀ * Real.exp (lam_t * (t - t₁)) * F'' (γ t - x)
    obtain ⟨u₁x, u₁xx, u₁t, _, _, _, _, hint₁, hstefan₁, _⟩ := hsol₁.exists_derivatives
    obtain ⟨u₂x, u₂xx, u₂t, _, _, _, _, hint₂, hstefan₂, _⟩ := hsol₂.exists_derivatives
    have hd_nonneg : ∀ p ∈ {p : ℝ × ℝ | p.2 ∈ Set.Icc t₁ t_hit ∧
        p.1 ∈ Set.Icc (γ p.2 - r) (γ p.2)}, 0 ≤ w p.1 p.2 - ψ p.1 p.2 := by
      have hK_sub : {p : ℝ × ℝ | p.2 ∈ Set.Icc t₁ t_hit ∧
          p.1 ∈ Set.Icc (γ p.2 - r) (γ p.2)} ⊆ PDE.stefanSlab s₁ 0 t_hit := fun p hp ↦
        ⟨⟨ht₁_pos.le.trans hp.1.1, hp.1.2⟩,
          (hxr_pos.le.trans (sub_le_sub_right (hγ_ge_x₀ p.2 hp.1) r)).trans hp.2.1,
          hp.2.2.trans (hγ_le_s₁ p.2 hp.1)⟩
      refine tilted_parallelogram_nonneg (γ := γ) (d := fun x t ↦ w x t - ψ x t)
        (dx := fun x t ↦ u₂x x t - u₁x x t - ψx x t)
        (dxx := fun x t ↦ u₂xx x t - u₁xx x t - ψxx x t)
        (dt := fun x t ↦ u₂t x t - u₁t x t - ψxx x t)
        ht₁_lt hr_pos
        (continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))
          |>.continuousOn)
        (((hw_slab_cont.mono hK_sub).sub hψ_cont.continuousOn).congr fun _ _ ↦ rfl)
        (fun x hx ↦ ?_)
        (fun t ht ↦ ?_)
        (fun t ht ↦ ?_)
        (fun t ht x hx ↦ ?_)
      · have hw_ge := hw_init_t₁ x hx
        have hψ_le : ψ x t₁ ≤ μ / 2 := by
          dsimp only [ψ, F, ε₀]
          rw [sub_self, mul_zero, Real.exp_zero, mul_one]
          have hξ_le : γ t₁ - x ≤ r := by linarith [hx.1]
          have hexp_le : Real.exp ((c / 2) * (γ t₁ - x)) ≤ Real.exp ((c / 2) * r) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hξ_le (by positivity))
          have hsin_le : Real.sin (k_w * (γ t₁ - x)) ≤ 1 := Real.sin_le_one _
          calc
            (μ / 2) * Real.exp (-(c / 2) * r) *
                (Real.exp ((c / 2) * (γ t₁ - x)) * Real.sin (k_w * (γ t₁ - x)))
              ≤ (μ / 2) * Real.exp (-(c / 2) * r) * (Real.exp ((c / 2) * r) * 1) := by
                have h1 : Real.exp ((c / 2) * (γ t₁ - x)) * Real.sin (k_w * (γ t₁ - x)) ≤
                    Real.exp ((c / 2) * r) * 1 := by
                  rcases le_or_gt (Real.sin (k_w * (γ t₁ - x))) 0 with hnp | hsp
                  · exact (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hnp).trans
                      (by positivity)
                  · exact mul_le_mul hexp_le hsin_le hsp.le (Real.exp_pos _).le
                exact mul_le_mul_of_nonneg_left h1 (by positivity)
            _ = μ / 2 := by
                rw [mul_one, mul_assoc, ← Real.exp_add, show -(c / 2) * r + (c / 2) * r = 0 by ring,
                  Real.exp_zero, mul_one]
        linarith
      · have hψl : ψ (γ t - r) t = 0 := (hψ_bd t).2.1
        rw [hψl, sub_zero]
        exact sub_nonneg.mpr (hu_le_slab t ⟨ht₁_pos.le.trans ht.1.le, ht.2⟩ (γ t - r)
          ⟨hxr_pos.le.trans (sub_le_sub_right (hγ_ge_x₀ t ⟨ht.1.le, ht.2⟩) r),
            (by linarith : γ t - r ≤ γ t).trans (hγ_le_s₁ t ⟨ht.1.le, ht.2⟩)⟩)
      · have hψr : ψ (γ t) t = 0 := (hψ_bd t).1
        rw [hψr, sub_zero]
        exact sub_nonneg.mpr (hu_le_slab t ⟨ht₁_pos.le.trans ht.1.le, ht.2⟩ (γ t)
          ⟨(hx₀_mem.1.le).trans (hγ_ge_x₀ t ⟨ht.1.le, ht.2⟩), hγ_le_s₁ t ⟨ht.1.le, ht.2⟩⟩)
      · have ht_pos : 0 < t := ht₁_pos.trans ht.1
        have hx_pos : 0 < x := by linarith [hxr_pos, hγ_ge_x₀ t ⟨ht.1.le, ht.2⟩, hx.1]
        have hx_lt1 : x < s₁ t := hx.2.trans_le (hγ_le_s₁ t ⟨ht.1.le, ht.2⟩)
        have hx_lt2 : x < s₂ t := hx_lt1.trans_le (hs_le_Icc t ⟨ht_pos.le, ht.2⟩)
        obtain ⟨h1x, h1xx, h1t, h1pde⟩ := hint₁ t ht_pos x ⟨hx_pos, hx_lt1⟩
        obtain ⟨h2x, h2xx, h2t, h2pde⟩ := hint₂ t ht_pos x ⟨hx_pos, hx_lt2⟩
        obtain ⟨hψ1, hψ2, hψt⟩ := hψ_pde x t
        exact ⟨(h2x.sub h1x).sub hψ1, (h2xx.sub h1xx).sub hψ2, (h2t.sub h1t).sub hψt,
          by linarith⟩
    have hmin_hit : IsMinOn (fun y ↦ w y t_hit - ψ y t_hit)
        (Set.Icc (s₁ t_hit - r) (s₁ t_hit)) (s₁ t_hit) := by
      rw [isMinOn_iff]
      intro y hy
      have hψ_hit0 : ψ (γ t_hit) t_hit = 0 := (hψ_bd t_hit).1
      have h0 : w (s₁ t_hit) t_hit - ψ (s₁ t_hit) t_hit = 0 := by
        dsimp only [w]
        rw [hsol₁.interface_eq ht_hit_nn, hs_hit_eq, hsol₂.interface_eq ht_hit_nn, sub_self,
          ← hs_hit_eq, ← hγ_hit, hψ_hit0, sub_zero]
      rw [h0]
      exact hd_nonneg (y, t_hit) ⟨⟨ht₁_lt.le, le_rfl⟩, hγ_hit.symm ▸ hy⟩
    have hsub_hit : Set.Icc (s₁ t_hit - r) (s₁ t_hit) ⊆ Set.Icc 0 (s₁ t_hit) :=
      Set.Icc_subset_Icc_left (hxr_pos.le.trans
        (sub_le_sub_right (hγ_hit ▸ hγ_ge_x₀ t_hit ⟨ht₁_lt.le, le_rfl⟩) r))
    have hd1_hit := (hstefan₁ t_hit ht_hit_nn).1.mono hsub_hit
    have hd2_hit : HasDerivWithinAt (fun y ↦ u₂ y t_hit) (u₂x (s₁ t_hit) t_hit)
        (Set.Icc (s₁ t_hit - r) (s₁ t_hit)) (s₁ t_hit) := by
      have h := (hstefan₂ t_hit ht_hit_nn).1
      rw [← hs_hit_eq] at h
      exact h.mono hsub_hit
    have hdψ_hit : HasDerivWithinAt (fun y ↦ ψ y t_hit) (ψx (s₁ t_hit) t_hit)
        (Set.Icc (s₁ t_hit - r) (s₁ t_hit)) (s₁ t_hit) :=
      (hψ_pde (s₁ t_hit) t_hit).1.hasDerivWithinAt
    have hgrad_le := derivWithin_Icc_right_nonpos_of_isMinOn (by linarith : s₁ t_hit - r < s₁ t_hit)
      hmin_hit ((hd2_hit.sub hd1_hit).sub hdψ_hit)
    have hψx_neg : ψx (s₁ t_hit) t_hit < 0 := by
      have hψx_eq : ψx (γ t_hit) t_hit = -ε₀ * k_w * Real.exp (lam_t * (t_hit - t₁)) :=
        (hψ_bd t_hit).2.2
      rw [← hγ_hit, hψx_eq]
      have hk_pos : 0 < k_w := div_pos Real.pi_pos hr_pos
      have hp : 0 < ε₀ * k_w * Real.exp (lam_t * (t_hit - t₁)) :=
        mul_pos (mul_pos hε₀_pos hk_pos) (Real.exp_pos _)
      linarith
    have hmin_s_diff : IsMinOn (fun t ↦ s₂ t - s₁ t) (Set.Icc 0 t_hit) t_hit := by
      rw [isMinOn_iff]
      intro t ht
      rw [hs_hit_eq, sub_self]
      exact sub_nonneg.mpr (hs_le_Icc t ht)
    have hds1 := ((hstefan₁ t_hit ht_hit_nn).2.hasDerivAt
      (Ici_mem_nhds ht_hit_pos)).hasDerivWithinAt (s := Set.Icc 0 t_hit)
    have hds2 := ((hstefan₂ t_hit ht_hit_nn).2.hasDerivAt
      (Ici_mem_nhds ht_hit_pos)).hasDerivWithinAt (s := Set.Icc 0 t_hit)
    rw [← hs_hit_eq] at hds2
    have hs_deriv_np :=
      derivWithin_Icc_right_nonpos_of_isMinOn ht_hit_pos hmin_s_diff (hds2.sub hds1)
    linarith
  exact ⟨hs_strict, fun t ht ↦ u_le_on_slab_of_s_le ht hsol₁ hsol₂ hu₀_le hu₀₂_nn hq₁_pc hq₂_pc
    hq₁_nn hq_le (fun τ hτ ↦ (hs_strict τ hτ.1).le) t ⟨ht, le_rfl⟩⟩

/-! ### 3. Quadratic `C¹` Data Regularization and Uniqueness -/

private theorem contDiffOn_one_of_hasDerivWithinAt_Icc {f g : ℝ → ℝ} {b : ℝ} (hb : 0 < b)
    (hg : ContinuousOn g (Set.Icc 0 b))
    (hd : ∀ x ∈ Set.Icc 0 b, HasDerivWithinAt f (g x) (Set.Icc 0 b) x) :
    ContDiffOn ℝ 1 f (Set.Icc 0 b) := by
  rw [show (1 : ℕ∞ω) = (0 : ℕ) + 1 from rfl,
    contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn (uniqueDiffOn_Icc hb)]
  refine ⟨by simp, fun x ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (g x), ?_,
    fun x hx ↦ (hd x hx).hasFDerivWithinAt⟩
  rw [show ((0 : ℕ) : ℕ∞ω) = 0 from rfl, contDiffOn_zero]
  exact (ContinuousLinearMap.smulRightL ℝ ℝ ℝ ℝ ℝ (1 : ℝ →L[ℝ] ℝ)).continuous.comp_continuousOn hg

private theorem exists_c1_majorant_init {s₀ G : ℝ} {u₀ : ℝ → ℝ}
    (hs₀ : 0 < s₀) (hu₀ : ContDiffOn ℝ 1 u₀ (Set.Icc 0 s₀))
    (hu₀_nn : ∀ x ∈ Set.Icc 0 s₀, 0 ≤ u₀ x) (hbc : u₀ s₀ = 0)
    (hG_gt1 : 1 ≤ G)
    (hG : ∀ y ∈ Set.Icc 0 s₀, |derivWithin u₀ (Set.Icc 0 s₀) y| ≤ G - 1)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ u₀_δ : ℝ → ℝ,
      ContDiffOn ℝ 1 u₀_δ (Set.Icc 0 (s₀ + δ)) ∧
      u₀_δ (s₀ + δ) = 0 ∧
      (∀ x ∈ Set.Icc 0 s₀, u₀_δ x = u₀ x + G * δ) ∧
      (∀ x ∈ Set.Icc 0 (s₀ + δ), 0 ≤ u₀_δ x) ∧
      ∀ x ∈ Set.Icc s₀ (s₀ + δ), u₀_δ x ≤ 3 * G * δ := by
  set m : ℝ := derivWithin u₀ (Set.Icc 0 s₀) s₀
  have hm_abs : |m| ≤ G - 1 := hG s₀ ⟨hs₀.le, le_rfl⟩
  have hm_lo : -(G - 1) ≤ m := (abs_le.mp hm_abs).1
  have hm_hi : m ≤ G - 1 := (abs_le.mp hm_abs).2
  have hG_pos : 0 < G := zero_lt_one.trans_le hG_gt1
  let P : ℝ → ℝ := fun x ↦ G * δ + m * (x - s₀) - ((m + G) / δ) * (x - s₀) ^ 2
  let P' : ℝ → ℝ := fun x ↦ m - 2 * ((m + G) / δ) * (x - s₀)
  let u₀_δ : ℝ → ℝ := fun x ↦ if x ≤ s₀ then u₀ x + G * δ else P x
  let g : ℝ → ℝ := fun x ↦ if x ≤ s₀ then derivWithin u₀ (Set.Icc 0 s₀) x else P' x
  have hP_s₀ : P s₀ = G * δ := by simp [P]
  have hP'_s₀ : P' s₀ = m := by simp [P']
  have hdP : ∀ x : ℝ, HasDerivAt P (P' x) x := fun x ↦ by
    have hsub : HasDerivAt (fun y : ℝ ↦ y - s₀) 1 x := (hasDerivAt_id x).sub_const s₀
    have hsq : HasDerivAt (fun y : ℝ ↦ (y - s₀) ^ 2) (2 * (x - s₀)) x := by
      refine ((hsub.pow 2).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
      push_cast
      ring
    refine (((hsub.const_mul m).const_add (G * δ)).sub
      (hsq.const_mul ((m + G) / δ))).congr_deriv ?_
    dsimp only [P']
    ring
  have hg_cont : ContinuousOn g (Set.Icc 0 (s₀ + δ)) := by
    have hu₀'_cont : ContinuousOn (derivWithin u₀ (Set.Icc 0 s₀)) (Set.Icc 0 s₀) :=
      hu₀.continuousOn_derivWithin (uniqueDiffOn_Icc hs₀) le_rfl
    have hg_left : ContinuousOn g (Set.Icc 0 s₀) :=
      hu₀'_cont.congr fun x hx ↦ by simp only [g, hx.2, ↓reduceIte]
    have hg_right : ContinuousOn g (Set.Icc s₀ (s₀ + δ)) := by
      have hP'_c : Continuous P' := continuous_const.sub
        (continuous_const.mul (continuous_id.sub continuous_const))
      refine hP'_c.continuousOn.congr fun x hx ↦ ?_
      dsimp only [g]
      split_ifs with hle
      · have hx_eq : x = s₀ := le_antisymm hle hx.1
        rw [hx_eq, hP'_s₀]
      · rfl
    rw [← Icc_union_Icc_eq_Icc hs₀.le (by linarith : s₀ ≤ s₀ + δ)]
    intro x hx
    rw [ContinuousWithinAt, nhdsWithin_union, tendsto_sup]
    rcases lt_trichotomy x s₀ with hlt | hx_eq | hgt
    · refine ⟨hg_left x ⟨hx.resolve_right (fun h ↦ not_lt_of_ge h.1 hlt) |>.1, hlt.le⟩, ?_⟩
      have hemp : 𝓝[Set.Icc s₀ (s₀ + δ)] x = ⊥ := by
        rw [← Filter.empty_mem_iff_bot]
        have h_inter := Filter.inter_mem (nhdsWithin_le_nhds (Iio_mem_nhds hlt))
          (self_mem_nhdsWithin (s := Set.Icc s₀ (s₀ + δ)) (a := x))
        have h_eq : Set.Iio s₀ ∩ Set.Icc s₀ (s₀ + δ) = ∅ := by
          ext y
          simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Icc, Set.mem_empty_iff_false,
            iff_false]
          intro ⟨h1, h2, _⟩
          linarith
        rwa [h_eq] at h_inter
      rw [hemp]
      exact tendsto_bot
    · rw [hx_eq]
      exact ⟨hg_left s₀ ⟨hs₀.le, le_rfl⟩, hg_right s₀ ⟨le_rfl, by linarith⟩⟩
    · refine ⟨?_, hg_right x ⟨hgt.le, hx.resolve_left (fun h ↦ not_lt_of_ge h.2 hgt) |>.2⟩⟩
      have hemp : 𝓝[Set.Icc 0 s₀] x = ⊥ := by
        rw [← Filter.empty_mem_iff_bot]
        have h_inter := Filter.inter_mem (nhdsWithin_le_nhds (Ioi_mem_nhds hgt))
          (self_mem_nhdsWithin (s := Set.Icc 0 s₀) (a := x))
        have h_eq : Set.Ioi s₀ ∩ Set.Icc 0 s₀ = ∅ := by
          ext y
          simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Icc, Set.mem_empty_iff_false,
            iff_false]
          intro ⟨h1, _, h2⟩
          linarith
        rwa [h_eq] at h_inter
      rw [hemp]
      exact tendsto_bot
  have hd_all : ∀ x ∈ Set.Icc 0 (s₀ + δ),
      HasDerivWithinAt u₀_δ (g x) (Set.Icc 0 (s₀ + δ)) x := by
    intro x hx
    rcases lt_trichotomy x s₀ with hlt | hx_eq | hgt
    · simp only [g, hlt.le, ↓reduceIte]
      have hd1 : HasDerivWithinAt (fun y ↦ u₀ y + G * δ) (derivWithin u₀ (Set.Icc 0 s₀) x)
          (Set.Icc 0 s₀) x :=
        ((hu₀.differentiableOn one_ne_zero x ⟨hx.1, hlt.le⟩).hasDerivWithinAt).add_const (G * δ)
      rw [hasDerivWithinAt_iff_tendsto_slope, ← nhdsWithin_inter_of_mem
        (nhdsWithin_le_nhds (Iio_mem_nhds hlt))]
      have hd_sub := (hasDerivWithinAt_iff_tendsto_slope.mp hd1).mono_left
        (nhdsWithin_mono x fun y
          (hy : y ∈ Set.Iio s₀ ∩ (Set.Icc 0 (s₀ + δ) \ {x})) ↦ ⟨⟨hy.2.1.1, hy.1.le⟩, hy.2.2⟩)
      refine hd_sub.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y ⟨hy_lt, _⟩
      have hy_le : y ≤ s₀ := hy_lt.le
      simp only [slope_def_field, u₀_δ, hy_le, hlt.le, ↓reduceIte]
    · rw [hx_eq]
      simp only [g, le_rfl, ↓reduceIte]
      have hd_l : HasDerivWithinAt u₀_δ m (Set.Icc 0 s₀) s₀ := by
        have h1 : HasDerivWithinAt (fun y ↦ u₀ y + G * δ) m (Set.Icc 0 s₀) s₀ :=
          ((hu₀.differentiableOn one_ne_zero s₀ ⟨hs₀.le, le_rfl⟩).hasDerivWithinAt).add_const
            (G * δ)
        exact h1.congr (fun y hy ↦ by simp only [u₀_δ, hy.2, ↓reduceIte])
          (by simp only [u₀_δ, le_rfl, ↓reduceIte])
      have hd_r : HasDerivWithinAt u₀_δ m (Set.Icc s₀ (s₀ + δ)) s₀ := by
        have h2 : HasDerivWithinAt P m (Set.Icc s₀ (s₀ + δ)) s₀ :=
          hP'_s₀ ▸ (hdP s₀).hasDerivWithinAt
        refine h2.congr (fun y hy ↦ ?_)
          (by simp only [u₀_δ, le_rfl, ↓reduceIte, hbc, zero_add, hP_s₀])
        dsimp only [u₀_δ]
        split_ifs with hle
        · have hy_eq : y = s₀ := le_antisymm hle hy.1
          rw [hy_eq, hbc, zero_add, hP_s₀]
        · rfl
      rw [← Icc_union_Icc_eq_Icc hs₀.le (by linarith : s₀ ≤ s₀ + δ),
        hasDerivWithinAt_iff_tendsto_slope, Set.union_sdiff_distrib, nhdsWithin_union]
      exact tendsto_sup.mpr
        ⟨hasDerivWithinAt_iff_tendsto_slope.mp hd_l, hasDerivWithinAt_iff_tendsto_slope.mp hd_r⟩
    · simp only [g, not_le.mpr hgt, ↓reduceIte]
      have hev : u₀_δ =ᶠ[𝓝 x] P := by
        filter_upwards [Ioi_mem_nhds hgt] with y (hy : s₀ < y)
        simp only [u₀_δ, not_le.mpr hy, ↓reduceIte]
      exact ((hdP x).congr_of_eventuallyEq hev).hasDerivWithinAt
  have hP_factor : ∀ x : ℝ, P x =
      δ * (1 - (x - s₀) / δ) * (G + (m + G) * ((x - s₀) / δ)) := fun x ↦ by
    dsimp only [P]
    field_simp [hδ.ne']
    ring
  refine ⟨u₀_δ, contDiffOn_one_of_hasDerivWithinAt_Icc (by linarith) hg_cont hd_all,
    ?_, fun x hx ↦ by simp only [u₀_δ, hx.2, ↓reduceIte], fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · dsimp only [u₀_δ]
    simp only [not_le.mpr (by linarith : s₀ < s₀ + δ), ↓reduceIte, hP_factor]
    rw [add_sub_cancel_left, div_self hδ.ne', sub_self, mul_zero, zero_mul]
  · dsimp only [u₀_δ]
    split_ifs with hle
    · have := hu₀_nn x ⟨hx.1, hle⟩
      positivity
    · rw [hP_factor]
      set θ : ℝ := (x - s₀) / δ
      have hθ_nn : 0 ≤ θ := div_nonneg (by linarith) hδ.le
      have hθ_le1 : θ ≤ 1 := (div_le_one hδ).mpr (by linarith [hx.2])
      have hmG : 0 ≤ m + G := by linarith
      have hfac2 : 0 ≤ G + (m + G) * θ := add_nonneg hG_pos.le (mul_nonneg hmG hθ_nn)
      exact mul_nonneg (mul_nonneg hδ.le (by linarith)) hfac2
  · dsimp only [u₀_δ]
    split_ifs with hle
    · have hx_eq : x = s₀ := le_antisymm hle hx.1
      rw [hx_eq, hbc, zero_add]
      nlinarith
    · rw [hP_factor]
      set θ : ℝ := (x - s₀) / δ
      have hθ_nn : 0 ≤ θ := div_nonneg (by linarith [hx.1]) hδ.le
      have hθ_le1 : θ ≤ 1 := (div_le_one hδ).mpr (by linarith [hx.2])
      have hmG_hi : m + G ≤ 2 * G := by linarith
      have h1 : 1 - θ ≤ 1 := by linarith
      have h2 : G + (m + G) * θ ≤ 3 * G := by
        have hmul : (m + G) * θ ≤ 2 * G * 1 :=
          mul_le_mul hmG_hi hθ_le1 hθ_nn (by positivity)
        linarith
      have hmG_nn : 0 ≤ m + G := by linarith
      have hfac2_nn : 0 ≤ G + (m + G) * θ := add_nonneg hG_pos.le (mul_nonneg hmG_nn hθ_nn)
      have hprod : (1 - θ) * (G + (m + G) * θ) ≤ 1 * (3 * G) :=
        mul_le_mul h1 h2 hfac2_nn zero_le_one
      calc
        δ * (1 - θ) * (G + (m + G) * θ) = δ * ((1 - θ) * (G + (m + G) * θ)) := mul_assoc _ _ _
        _ ≤ δ * (3 * G) := mul_le_mul_of_nonneg_left (by linarith) hδ.le
        _ = 3 * G * δ := by ring

private theorem eq_zero_on_Icc_of_nonneg_integral_zero {f : ℝ → ℝ} {b : ℝ} (hb : 0 < b)
    (hf_cont : ContinuousOn f (Set.Icc 0 b)) (hf_nn : ∀ x ∈ Set.Icc 0 b, 0 ≤ f x)
    (hint : ∫ x in (0 : ℝ)..b, f x = 0) : ∀ x ∈ Set.Icc 0 b, f x = 0 := by
  intro x₀ hx₀
  by_contra hne
  have hpos : 0 < f x₀ := lt_of_le_of_ne (hf_nn x₀ hx₀) (Ne.symm hne)
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousWithinAt_iff.mp (hf_cont x₀ hx₀) (f x₀ / 2)
    (half_pos hpos)
  set u : ℝ := max 0 (x₀ - δ / 2)
  set v : ℝ := min b (x₀ + δ / 2)
  have huv : u < v :=
    lt_min (max_lt hb (by linarith [hx₀.2])) (max_lt (by linarith [hx₀.1]) (by linarith))
  have hu_ge : 0 ≤ u := le_max_left _ _
  have hv_le : v ≤ b := min_le_left _ _
  have hf_ge : ∀ x ∈ Set.Icc u v, f x₀ / 2 ≤ f x := fun x hx ↦ by
    have hx_Icc : x ∈ Set.Icc 0 b := ⟨hu_ge.trans hx.1, hx.2.trans hv_le⟩
    have hdist : dist x x₀ < δ := by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [hx.1, le_max_right 0 (x₀ - δ / 2)],
        by linarith [hx.2, min_le_right b (x₀ + δ / 2)]⟩
    have hd : |f x - f x₀| < f x₀ / 2 := by simpa [Real.dist_eq] using hclose hx_Icc hdist
    linarith [(abs_lt.mp hd).1]
  have hint0u : IntervalIntegrable f volume 0 u :=
    (hf_cont.mono (Set.Icc_subset_Icc_right (huv.le.trans hv_le))).intervalIntegrable_of_Icc hu_ge
  have hintuv : IntervalIntegrable f volume u v :=
    (hf_cont.mono (Set.Icc_subset_Icc hu_ge hv_le)).intervalIntegrable_of_Icc huv.le
  have hintvb : IntervalIntegrable f volume v b :=
    (hf_cont.mono (Set.Icc_subset_Icc_left (hu_ge.trans huv.le))).intervalIntegrable_of_Icc hv_le
  have hint_uv : (f x₀ / 2) * (v - u) ≤ ∫ x in u..v, f x := by
    have hmono := intervalIntegral.integral_mono_on huv.le intervalIntegrable_const hintuv hf_ge
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    linarith
  have h0u : 0 ≤ ∫ x in (0 : ℝ)..u, f x := intervalIntegral.integral_nonneg hu_ge fun x hx ↦
    hf_nn x ⟨hx.1, hx.2.trans (huv.le.trans hv_le)⟩
  have hvb : 0 ≤ ∫ x in v..b, f x :=
    intervalIntegral.integral_nonneg hv_le fun x hx ↦
      hf_nn x ⟨(hu_ge.trans huv.le).trans hx.1, hx.2⟩
  have hsum : (∫ x in (0 : ℝ)..b, f x) =
      (∫ x in (0 : ℝ)..u, f x) + (∫ x in u..v, f x) + ∫ x in v..b, f x := by
    rw [intervalIntegral.integral_add_adjacent_intervals hint0u hintuv,
      intervalIntegral.integral_add_adjacent_intervals (hint0u.trans hintuv) hintvb]
  have hpos_prod : 0 < (f x₀ / 2) * (v - u) := mul_pos (half_pos hpos) (sub_pos.mpr huv)
  linarith

/-- **Physical-domain uniqueness for normalized classical solutions**: under `0 < s₀`,
`u₀ ∈ C¹([0, s₀])` (`u₀ ≥ 0`, `u₀(s₀) = 0`), and piecewise continuous bounded `q ≥ 0`, any two
classical solutions `(u₁, s₁)` and `(u₂, s₂)` agree on `[0, ∞)` and `stefanClosedDomain s₁`. -/
theorem isOnePhaseStefanSolution_normalized_unique {s₀ : ℝ} {u₀ q s₁ s₂ : ℝ → ℝ}
    {u₁ u₂ : ℝ → ℝ → ℝ}
    (hs₀ : 0 < s₀) (hu₀ : ContDiffOn ℝ 1 u₀ (Set.Icc 0 s₀))
    (hu₀_nn : ∀ x ∈ Set.Icc 0 s₀, 0 ≤ u₀ x) (hbc : u₀ s₀ = 0)
    (hq_pc : PDE.IsPiecewiseContinuousOnIci q)
    (hq_nn : ∀ t ≥ 0, 0 ≤ q t)
    (hq_bdd : ∃ B : ℝ, ∀ t ≥ 0, q t ≤ B)
    (hsol₁ : PDE.IsOnePhaseStefanSolution 1 1 1 0 s₀ u₀ q u₁ s₁)
    (hsol₂ : PDE.IsOnePhaseStefanSolution 1 1 1 0 s₀ u₀ q u₂ s₂) :
    Set.EqOn s₁ s₂ (Set.Ici 0) ∧
      ∀ t ≥ 0, Set.EqOn (fun x ↦ u₁ x t) (fun x ↦ u₂ x t) (Set.Icc 0 (s₁ t)) := by
  obtain ⟨y_G, _, hmax_G⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr hs₀.le⟩
    (continuous_abs.comp_continuousOn (hu₀.continuousOn_derivWithin (uniqueDiffOn_Icc hs₀) le_rfl))
  obtain ⟨G, hG_def⟩ : ∃ G : ℝ, G = |derivWithin u₀ (Set.Icc 0 s₀) y_G| + 1 := ⟨_, rfl⟩
  have hG_gt1 : 1 ≤ G := by
    rw [hG_def]
    linarith [abs_nonneg (derivWithin u₀ (Set.Icc 0 s₀) y_G)]
  have hG_pos : 0 < G := zero_lt_one.trans_le hG_gt1
  have hG_bdd : ∀ y ∈ Set.Icc 0 s₀, |derivWithin u₀ (Set.Icc 0 s₀) y| ≤ G - 1 := by
    intro y hy
    have hmy : |derivWithin u₀ (Set.Icc 0 s₀) y| ≤ |derivWithin u₀ (Set.Icc 0 s₀) y_G| :=
      isMaxOn_iff.mp hmax_G y hy
    linarith [hG_def]
  set C_err : ℝ := 1 + G * s₀ + 3 * G
  have hC_err_pos : 0 < C_err := by positivity
  have hmaj_bound : ∀ {u : ℝ → ℝ → ℝ} {s : ℝ → ℝ},
      PDE.IsOnePhaseStefanSolution 1 1 1 0 s₀ u₀ q u s →
      ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 →
      ∀ {u₀_δ : ℝ → ℝ},
      ContDiffOn ℝ 1 u₀_δ (Set.Icc 0 (s₀ + δ)) →
      (∀ x ∈ Set.Icc 0 s₀, u₀_δ x = u₀ x + G * δ) →
      (∀ x ∈ Set.Icc 0 (s₀ + δ), 0 ≤ u₀_δ x) →
      (∀ x ∈ Set.Icc s₀ (s₀ + δ), u₀_δ x ≤ 3 * G * δ) →
      ∀ {u_d : ℝ → ℝ → ℝ} {s_d : ℝ → ℝ},
      PDE.IsOnePhaseStefanSolution 1 1 1 0 (s₀ + δ) u₀_δ q u_d s_d →
      ∀ t ≥ 0,
        0 < s_d t - s t ∧
        (∀ x ∈ Set.Icc 0 (s t), 0 ≤ u_d x t - u x t) ∧
        (s_d t - s t) + (∫ x in (0 : ℝ)..(s t), (u_d x t - u x t)) ≤ C_err * δ := by
    intro u s hsol δ hδ hδ1 u₀_δ hu₀_d_reg hu₀_d_eq hu₀_d_nn hu₀_d_hi u_d s_d hsol_d t ht
    have hcomp := strict_comparison_normalized hsol hsol_d (by linarith)
      (fun x hx ↦ by
        rw [hu₀_d_eq x hx]
        linarith [mul_pos hG_pos hδ])
      hu₀_d_nn hq_pc hq_pc hq_nn (fun _ _ ↦ le_rfl)
    have hs_lt : s t < s_d t := hcomp.1 t ht
    have hu_le : ∀ x ∈ Set.Icc 0 (s t), u x t ≤ u_d x t := hcomp.2 t ht
    have hu_d_nn : ∀ x ∈ Set.Icc 0 (s_d t), 0 ≤ u_d x t :=
      hsol_d.le_temp_of_nonneg_flux one_pos one_pos hu₀_d_nn hq_pc hq_nn t ht
    have hbal := hsol.stefanTotalEnthalpy_sub_zero_eq_integral one_pos one_pos one_pos hq_pc ht
    have hbal_d := hsol_d.stefanTotalEnthalpy_sub_zero_eq_integral one_pos one_pos one_pos hq_pc ht
    rw [PDE.stefanTotalEnthalpy_zero_of_isOnePhaseStefanSolution hsol,
      PDE.stefanTotalEnthalpy_apply] at hbal
    rw [PDE.stefanTotalEnthalpy_zero_of_isOnePhaseStefanSolution hsol_d,
      PDE.stefanTotalEnthalpy_apply] at hbal_d
    simp only [div_one, one_mul, sub_zero] at hbal hbal_d
    have hi_ud_1 : IntervalIntegrable (fun x ↦ u_d x t) volume 0 (s t) :=
      ((hsol_d.continuousOn_T_slice ht).mono
        (Set.Icc_subset_Icc_right hs_lt.le)).intervalIntegrable_of_Icc (hsol.s_nonneg ht)
    have hi_ud_2 : IntervalIntegrable (fun x ↦ u_d x t) volume (s t) (s_d t) :=
      ((hsol_d.continuousOn_T_slice ht).mono
        (Set.Icc_subset_Icc_left (hsol.s_nonneg ht))).intervalIntegrable_of_Icc hs_lt.le
    have hsplit_t := intervalIntegral.integral_add_adjacent_intervals hi_ud_1 hi_ud_2
    have htail_nn : 0 ≤ ∫ x in (s t)..(s_d t), u_d x t :=
      intervalIntegral.integral_nonneg hs_lt.le fun x hx ↦
        hu_d_nn x ⟨(hsol.s_nonneg ht).trans hx.1, hx.2⟩
    have hi_u : IntervalIntegrable (fun x ↦ u x t) volume 0 (s t) :=
      hsol.intervalIntegrable_T_slice ht
    have hdiff_t := intervalIntegral.integral_sub hi_ud_1 hi_u
    have hi_0d_1 : IntervalIntegrable u₀_δ volume 0 s₀ :=
      (hu₀_d_reg.continuousOn.mono
        (Set.Icc_subset_Icc_right (by linarith))).intervalIntegrable_of_Icc hs₀.le
    have hi_0d_2 : IntervalIntegrable u₀_δ volume s₀ (s₀ + δ) :=
      (hu₀_d_reg.continuousOn.mono (Set.Icc_subset_Icc_left hs₀.le)).intervalIntegrable_of_Icc
        (by linarith)
    have hsplit_0 := intervalIntegral.integral_add_adjacent_intervals hi_0d_1 hi_0d_2
    have hi_u0 : IntervalIntegrable u₀ volume 0 s₀ :=
      hu₀.continuousOn.intervalIntegrable_of_Icc hs₀.le
    have h0_eq : ∫ x in (0 : ℝ)..s₀, u₀_δ x = (∫ x in (0 : ℝ)..s₀, u₀ x) + G * δ * s₀ := by
      have hcongr : ∫ x in (0 : ℝ)..s₀, u₀_δ x = ∫ x in (0 : ℝ)..s₀, (u₀ x + G * δ) :=
        intervalIntegral.integral_congr fun x hx ↦ by
          rw [Set.uIcc_of_le hs₀.le] at hx
          exact hu₀_d_eq x hx
      rw [hcongr, intervalIntegral.integral_add hi_u0 intervalIntegrable_const,
        intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm s₀ (G * δ)]
    have h0_tail : ∫ x in s₀..(s₀ + δ), u₀_δ x ≤ 3 * G * δ := by
      have hm := intervalIntegral.integral_mono_on (by linarith : s₀ ≤ s₀ + δ) hi_0d_2
        intervalIntegrable_const hu₀_d_hi
      rw [intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul] at hm
      have hsq : δ * (3 * G * δ) ≤ 3 * G * δ := by
        calc
          δ * (3 * G * δ) ≤ 1 * (3 * G * δ) := mul_le_mul_of_nonneg_right hδ1 (by positivity)
          _ = 3 * G * δ := one_mul _
      linarith
    refine ⟨sub_pos.mpr hs_lt, fun x hx ↦ sub_nonneg.mpr (hu_le x hx), ?_⟩
    have hC_def : C_err * δ = δ + G * δ * s₀ + 3 * G * δ := by
      dsimp only [C_err]
      ring
    linarith [hC_def]
  have hpair_eps : ∀ t ≥ 0, ∀ ε > 0, |s₁ t - s₂ t| ≤ ε ∧
      (s₁ t = s₂ t → ∫ x in (0 : ℝ)..(s₁ t), |u₁ x t - u₂ x t| ≤ ε) := by
    intro t ht ε hε
    set δ : ℝ := min 1 (ε / (2 * C_err))
    have hδ_pos : 0 < δ := lt_min one_pos (by positivity)
    obtain ⟨u₀_δ, hu₀_d_reg, hu₀_d_bc, hu₀_d_eq, hu₀_d_nn, hu₀_d_hi⟩ :=
      exists_c1_majorant_init hs₀ hu₀ hu₀_nn hbc hG_gt1 hG_bdd hδ_pos
    obtain ⟨u_d, s_d, hsol_d⟩ := exists_isOnePhaseStefanSolution_normalized (by linarith)
      hu₀_d_reg hu₀_d_nn hu₀_d_bc hq_pc hq_nn hq_bdd
    obtain ⟨hs1_pos, hu1_nn, hb1⟩ := hmaj_bound hsol₁ hδ_pos (min_le_left _ _) hu₀_d_reg hu₀_d_eq
      hu₀_d_nn hu₀_d_hi hsol_d t ht
    obtain ⟨hs2_pos, hu2_nn, hb2⟩ := hmaj_bound hsol₂ hδ_pos (min_le_left _ _) hu₀_d_reg hu₀_d_eq
      hu₀_d_nn hu₀_d_hi hsol_d t ht
    have hCδ_le : C_err * δ ≤ ε / 2 := by
      calc
        C_err * δ ≤ C_err * (ε / (2 * C_err)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) hC_err_pos.le
        _ = ε / 2 := by field_simp [hC_err_pos.ne']
    refine ⟨?_, fun hs_t ↦ ?_⟩
    · have hi1_nn : 0 ≤ ∫ x in (0 : ℝ)..(s₁ t), (u_d x t - u₁ x t) :=
        intervalIntegral.integral_nonneg (hsol₁.s_nonneg ht) hu1_nn
      have hi2_nn : 0 ≤ ∫ x in (0 : ℝ)..(s₂ t), (u_d x t - u₂ x t) :=
        intervalIntegral.integral_nonneg (hsol₂.s_nonneg ht) hu2_nn
      have hrew : s₁ t - s₂ t = (s_d t - s₂ t) - (s_d t - s₁ t) := by ring
      rw [hrew]
      have htri := abs_sub (s_d t - s₂ t) (s_d t - s₁ t)
      rw [abs_of_pos hs2_pos, abs_of_pos hs1_pos] at htri
      linarith
    · rw [← hs_t] at hu2_nn hb2
      have hf_c : ContinuousOn (fun x ↦ |u₁ x t - u₂ x t|) (Set.Icc 0 (s₁ t)) :=
        continuous_abs.comp_continuousOn
          ((hsol₁.continuousOn_T_slice ht).sub (hs_t ▸ hsol₂.continuousOn_T_slice ht))
      have hi_abs : IntervalIntegrable (fun x ↦ |u₁ x t - u₂ x t|) volume 0 (s₁ t) :=
        hf_c.intervalIntegrable_of_Icc (hsol₁.s_nonneg ht)
      have hi_d1 : IntervalIntegrable (fun x ↦ u_d x t - u₁ x t) volume 0 (s₁ t) :=
        (((hsol_d.continuousOn_T_slice ht).mono
          (Set.Icc_subset_Icc_right (sub_pos.mp hs1_pos).le)).sub
          (hsol₁.continuousOn_T_slice ht)).intervalIntegrable_of_Icc (hsol₁.s_nonneg ht)
      have hi_d2 : IntervalIntegrable (fun x ↦ u_d x t - u₂ x t) volume 0 (s₁ t) :=
        (((hsol_d.continuousOn_T_slice ht).mono
          (Set.Icc_subset_Icc_right (sub_pos.mp hs1_pos).le)).sub
          (hs_t ▸ hsol₂.continuousOn_T_slice ht)).intervalIntegrable_of_Icc (hsol₁.s_nonneg ht)
      have hmono := intervalIntegral.integral_mono_on (hsol₁.s_nonneg ht) hi_abs (hi_d1.add hi_d2)
        fun x hx ↦ by
          have hrew : u₁ x t - u₂ x t = (u_d x t - u₂ x t) - (u_d x t - u₁ x t) := by ring
          rw [hrew]
          have htri := abs_sub (u_d x t - u₂ x t) (u_d x t - u₁ x t)
          rw [abs_of_nonneg (hu2_nn x hx), abs_of_nonneg (hu1_nn x hx)] at htri
          linarith
      rw [intervalIntegral.integral_add hi_d1 hi_d2] at hmono
      linarith
  have hs_eq : Set.EqOn s₁ s₂ (Set.Ici 0) :=
    fun t ht ↦ eq_of_forall_dist_le fun ε hε ↦ Real.dist_eq (s₁ t) (s₂ t) ▸ (hpair_eps t ht ε hε).1
  refine ⟨hs_eq, fun t ht x hx ↦ ?_⟩
  have hf_cont : ContinuousOn (fun x ↦ |u₁ x t - u₂ x t|) (Set.Icc 0 (s₁ t)) :=
    continuous_abs.comp_continuousOn
      ((hsol₁.continuousOn_T_slice ht).sub (hs_eq ht ▸ hsol₂.continuousOn_T_slice ht))
  have hint_zero : ∫ x in (0 : ℝ)..(s₁ t), |u₁ x t - u₂ x t| = 0 := by
    refine le_antisymm ?_ (intervalIntegral.integral_nonneg (hsol₁.s_nonneg ht)
      fun _ _ ↦ abs_nonneg _)
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add]
    exact (hpair_eps t ht ε hε).2 (hs_eq ht)
  have h0 := eq_zero_on_Icc_of_nonneg_integral_zero (hsol₁.s_pos ht) hf_cont
    (fun _ _ ↦ abs_nonneg _) hint_zero x hx
  exact sub_eq_zero.mp (abs_eq_zero.mp h0)

/-- **Physical-domain uniqueness for general positive parameters**: transfers normalized uniqueness
from `(1, 1, 1, 0)` to arbitrary positive `(α, β, k)` and real `Tm`. -/
theorem isOnePhaseStefanSolution_general_unique {α β k Tm s₀ : ℝ} {T₀ q s₁ s₂ : ℝ → ℝ}
    {T₁ T₂ : ℝ → ℝ → ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hk : 0 < k) (hs₀ : 0 < s₀)
    (hT₀_reg : ContDiffOn ℝ 1 T₀ (Set.Icc 0 s₀))
    (hT₀_ge : ∀ x ∈ Set.Icc 0 s₀, Tm ≤ T₀ x)
    (hT₀_bc : T₀ s₀ = Tm)
    (hq_pc : PDE.IsPiecewiseContinuousOnIci q)
    (hq_nn : ∀ t ≥ 0, 0 ≤ q t)
    (hq_bdd : ∃ B : ℝ, ∀ t ≥ 0, q t ≤ B)
    (hsol₁ : PDE.IsOnePhaseStefanSolution α β k Tm s₀ T₀ q T₁ s₁)
    (hsol₂ : PDE.IsOnePhaseStefanSolution α β k Tm s₀ T₀ q T₂ s₂) :
    Set.EqOn s₁ s₂ (Set.Ici 0) ∧
      ∀ t ≥ 0, Set.EqOn (fun x ↦ T₁ x t) (fun x ↦ T₂ x t) (Set.Icc 0 (s₁ t)) := by
  set σ : ℝ := Real.sqrt α
  have hσ : 0 < σ := Real.sqrt_pos.mpr hα
  have hσ_sq : σ ^ 2 = α := Real.sq_sqrt hα.le
  set lam : ℝ := 1 / σ
  have hlam : 0 < lam := one_div_pos.mpr hσ
  have hp1 : lam ^ 2 * α = 1 := by
    dsimp only [lam]
    field_simp [hσ.ne']
    exact hσ_sq.symm
  have hp2 : lam ^ 2 * β / (β / α) = 1 := by
    dsimp only [lam]
    field_simp [hα.ne', hβ.ne', hσ.ne']
    rw [hσ_sq]
  have hs₀_hat : 0 < lam * s₀ := mul_pos hlam hs₀
  let u₀ : ℝ → ℝ := fun y ↦ 0 + (β / α) * (T₀ (y / lam) - Tm)
  let q_hat : ℝ → ℝ := fun t ↦ (1 * (β / α) / (k * lam)) * q t
  have hres₁ := isOnePhaseStefanSolution_rescale hlam (div_pos hβ hα) hk one_pos
    (k₂ := 1) (Tm₂ := 0) hsol₁
  have hres₂ := isOnePhaseStefanSolution_rescale hlam (div_pos hβ hα) hk one_pos
    (k₂ := 1) (Tm₂ := 0) hsol₂
  rw [hp1, hp2] at hres₁ hres₂
  have hmaps_init : MapsTo (fun y : ℝ ↦ y / lam) (Set.Icc 0 (lam * s₀)) (Set.Icc 0 s₀) := by
    intro y hy
    refine ⟨div_nonneg hy.1 hlam.le, (div_le_iff₀ hlam).mpr ?_⟩
    linarith [hy.2, mul_comm lam s₀]
  have hu₀_reg : ContDiffOn ℝ 1 u₀ (Set.Icc 0 (lam * s₀)) :=
    (contDiffOn_const.add (contDiffOn_const.mul
      ((hT₀_reg.comp (contDiff_id.div_const lam).contDiffOn hmaps_init).sub
        contDiffOn_const))).congr fun _ _ ↦ rfl
  have hu₀_nn : ∀ y ∈ Set.Icc 0 (lam * s₀), 0 ≤ u₀ y := fun y hy ↦ by
    dsimp only [u₀]
    rw [zero_add]
    exact mul_nonneg (div_nonneg hβ.le hα.le) (sub_nonneg.mpr (hT₀_ge _ (hmaps_init hy)))
  have hu₀_bc : u₀ (lam * s₀) = 0 := by
    dsimp only [u₀]
    rw [zero_add, mul_div_cancel_left₀ s₀ hlam.ne', hT₀_bc, sub_self, mul_zero]
  have hq_hat_pc : PDE.IsPiecewiseContinuousOnIci q_hat :=
    hq_pc.const_mul (1 * (β / α) / (k * lam))
  have hc_q_nn : 0 ≤ 1 * (β / α) / (k * lam) := by positivity
  have hq_hat_nn : ∀ t ≥ 0, 0 ≤ q_hat t := fun t ht ↦ mul_nonneg hc_q_nn (hq_nn t ht)
  obtain ⟨B, hB⟩ := hq_bdd
  have hq_hat_bdd : ∃ B_hat : ℝ, ∀ t ≥ 0, q_hat t ≤ B_hat :=
    ⟨(1 * (β / α) / (k * lam)) * B, fun t ht ↦ mul_le_mul_of_nonneg_left (hB t ht) hc_q_nn⟩
  obtain ⟨hs_hat_eq, hu_eq⟩ := isOnePhaseStefanSolution_normalized_unique hs₀_hat hu₀_reg hu₀_nn
    hu₀_bc hq_hat_pc hq_hat_nn hq_hat_bdd hres₁ hres₂
  refine ⟨fun t ht ↦ mul_left_cancel₀ hlam.ne' (hs_hat_eq ht), fun t ht x hx ↦ ?_⟩
  have hx_hat : lam * x ∈ Set.Icc 0 (lam * s₁ t) :=
    ⟨mul_nonneg hlam.le hx.1, mul_le_mul_of_nonneg_left hx.2 hlam.le⟩
  have heq := hu_eq t ht hx_hat
  dsimp only at heq
  rw [zero_add, zero_add, mul_div_cancel_left₀ x hlam.ne'] at heq
  have hsub := mul_left_cancel₀ (div_pos hβ hα).ne' heq
  linarith

/-- **Complete proof of Cannon–Fasano–Primicerio global classical well-posedness**: combines
`exists_isOnePhaseStefanSolution_general` and `isOnePhaseStefanSolution_general_unique`. -/
theorem exists_unique_isOnePhaseStefanSolution
    {α β k Tm s₀ : ℝ} {T₀ q : ℝ → ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hk : 0 < k) (hs₀ : 0 < s₀)
    (hT₀_reg : ContDiffOn ℝ 1 T₀ (Set.Icc 0 s₀))
    (hT₀_ge : ∀ x ∈ Set.Icc 0 s₀, Tm ≤ T₀ x)
    (hT₀_bc : T₀ s₀ = Tm)
    (hq_pc : PDE.IsPiecewiseContinuousOnIci q)
    (hq_nn : ∀ t ≥ 0, 0 ≤ q t)
    (hq_bdd : ∃ B : ℝ, ∀ t ≥ 0, q t ≤ B) :
    (∃ (T : ℝ → ℝ → ℝ) (s : ℝ → ℝ),
      PDE.IsOnePhaseStefanSolution α β k Tm s₀ T₀ q T s) ∧
    (∀ (T₁ : ℝ → ℝ → ℝ) (s₁ : ℝ → ℝ) (T₂ : ℝ → ℝ → ℝ) (s₂ : ℝ → ℝ),
      PDE.IsOnePhaseStefanSolution α β k Tm s₀ T₀ q T₁ s₁ →
      PDE.IsOnePhaseStefanSolution α β k Tm s₀ T₀ q T₂ s₂ →
      Set.EqOn s₁ s₂ (Set.Ici 0) ∧
        ∀ t ≥ 0, Set.EqOn (fun x ↦ T₁ x t) (fun x ↦ T₂ x t) (Set.Icc 0 (s₁ t))) :=
  ⟨exists_isOnePhaseStefanSolution_general hα hβ hk hs₀ hT₀_reg hT₀_ge hT₀_bc hq_pc hq_nn hq_bdd,
    fun _ _ _ _ h₁ h₂ ↦ isOnePhaseStefanSolution_general_unique hα hβ hk hs₀ hT₀_reg hT₀_ge
      hT₀_bc hq_pc hq_nn hq_bdd h₁ h₂⟩

end PaperLib.PDE
