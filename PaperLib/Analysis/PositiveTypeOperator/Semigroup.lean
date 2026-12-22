module

public import PaperLib.Analysis.PositiveTypeOperator.Basic

import PaperLib.Analysis.SpecialFunctions.CotangentIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.SpecialFunctions.Integrals.RationalMellin

/-!
# Semigroup Law and Exponential Growth Bound for Positive-Type Operators

This module establishes the exponential operator-norm growth bound, operator-norm continuity on
$(0, 1]$, and the full semigroup law $G^p \circ G^q = G^{p + q}$ ($p, q \ge 0$) for the
Balakrishnan fractional powers of a positive-type bounded linear operator $G \in \mathcal{L}(E)$ on
a real Banach space $E$, without requiring $G$ to have dense range.

## Main declarations

* `ContinuousLinearMap.norm_posTypePow_le_exp`: exponential operator-norm growth bound
  $\|G^p\| \le 2(\kappa + 1) e^{\max(0, \log \|G\|) p}$ for all $p \ge 0$.
* `ContinuousLinearMap.continuousOn_balakrishnanPosPow`,
  `ContinuousLinearMap.tendsto_balakrishnanPosPow_one`: operator-norm continuity of
  $p \mapsto G^p$ on $(0, 1)$ and left limit $\lim_{r \uparrow 1} G^r = G$.
* `ContinuousLinearMap.posTypePow_comp_posTypePow`: full semigroup law $G^p \circ G^q = G^{p + q}$
  for all $p, q \ge 0$.

## References

* Bernd Hofmann, Chantal Klinkhammer, Robert Plato, *New results for variational regularization
  with oversmoothing penalty term in Banach spaces*, arXiv:2305.00232 (2023) (source licensed
  under CC BY 4.0).
-/

public section
noncomputable section

open Filter MeasureTheory Set Topology

namespace ContinuousLinearMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### 1. Exponential growth bound and norm continuity on `(0, 1]` -/

section GrowthAndContinuity

/-- Exponential operator-norm growth bound for Balakrishnan fractional powers: for all `p ≥ 0`,
`‖G.posTypePow p‖ ≤ 2 * (κ + 1) * Real.exp (max 0 (Real.log ‖G‖) * p)`. -/
theorem norm_posTypePow_le_exp [CompleteSpace E] {G : E →L[ℝ] E} {κ p : ℝ}
    (hG : G.IsPositiveType κ) (hp : 0 ≤ p) :
    ‖G.posTypePow p‖ ≤ 2 * (κ + 1) * Real.exp (max 0 (Real.log ‖G‖) * p) := by
  have hκ : 0 < κ := hG.pos
  set ω : ℝ := max 0 (Real.log ‖G‖)
  have hω_nn : 0 ≤ ω := le_max_left _ _
  have hG_le_exp : ‖G‖ ≤ Real.exp ω := by
    by_cases hG0 : G = 0
    · simp only [hG0, norm_zero]
      exact (Real.exp_pos ω).le
    · have hGpos : 0 < ‖G‖ := norm_pos_iff.mpr hG0
      calc ‖G‖ = Real.exp (Real.log ‖G‖) := (Real.exp_log hGpos).symm
        _ ≤ Real.exp ω := Real.exp_le_exp.mpr (le_max_right _ _)
  have hpow_le : ∀ n : ℕ, ‖G ^ n‖ ≤ Real.exp (ω * (n : ℝ)) := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [pow_zero, Nat.cast_zero, mul_zero, Real.exp_zero, ContinuousLinearMap.one_def]
      exact norm_id_le
    · calc ‖G ^ n‖ ≤ ‖G‖ ^ n := norm_pow_le' G hn
        _ ≤ (Real.exp ω) ^ n := pow_le_pow_left₀ (norm_nonneg G) hG_le_exp n
        _ = Real.exp ((n : ℝ) * ω) := (Real.exp_natCast_mul n ω).symm
        _ = Real.exp (ω * (n : ℝ)) := by ring_nf
  rw [posTypePow_def, ite_eq_right (not_lt.mpr hp)]
  split_ifs with hfl
  · have h1 : (1 : ℝ) ≤ 2 * (κ + 1) := by linarith
    calc ‖G ^ ⌊p⌋₊‖ ≤ 1 * Real.exp (ω * (⌊p⌋₊ : ℝ)) := by simpa using hpow_le ⌊p⌋₊
      _ ≤ 2 * (κ + 1) * Real.exp (ω * (⌊p⌋₊ : ℝ)) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = 2 * (κ + 1) * Real.exp (ω * p) := by rw [← hfl]
  · have hfl_le : (⌊p⌋₊ : ℝ) ≤ p := Nat.floor_le hp
    set θ : ℝ := p - (⌊p⌋₊ : ℝ)
    have hθ0 : 0 < θ := sub_pos.mpr (lt_of_le_of_ne hfl_le (Ne.symm hfl))
    have hθ1 : θ < 1 := sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one p)
    have hrpow : ‖G‖ ^ θ ≤ Real.exp (ω * θ) := by
      calc ‖G‖ ^ θ ≤ (Real.exp ω) ^ θ := Real.rpow_le_rpow (norm_nonneg G) hG_le_exp hθ0.le
        _ = Real.exp (ω * θ) := (Real.exp_mul ω θ).symm
    calc ‖(G.balakrishnanPosPow θ).comp (G ^ ⌊p⌋₊)‖
        ≤ ‖G.balakrishnanPosPow θ‖ * ‖G ^ ⌊p⌋₊‖ := opNorm_comp_le _ _
      _ ≤ (2 * (κ + 1) * ‖G‖ ^ θ) * Real.exp (ω * (⌊p⌋₊ : ℝ)) :=
          mul_le_mul (norm_balakrishnanPosPow_le hG hθ0 hθ1) (hpow_le ⌊p⌋₊)
            (norm_nonneg _) (by positivity)
      _ ≤ (2 * (κ + 1) * Real.exp (ω * θ)) * Real.exp (ω * (⌊p⌋₊ : ℝ)) := by gcongr
      _ = 2 * (κ + 1) * (Real.exp (ω * θ) * Real.exp (ω * (⌊p⌋₊ : ℝ))) := by ring
      _ = 2 * (κ + 1) * Real.exp (ω * θ + ω * (⌊p⌋₊ : ℝ)) := by rw [← Real.exp_add]
      _ = 2 * (κ + 1) * Real.exp (ω * p) := by congr 2; dsimp [θ]; ring

/-- Operator-norm continuity of `r ↦ G.balakrishnanPosPow r` on `(0, 1)`. -/
theorem continuousOn_balakrishnanPosPow {G : E →L[ℝ] E} {κ : ℝ} (hG : G.IsPositiveType κ) :
    ContinuousOn (fun r : ℝ ↦ G.balakrishnanPosPow r) (Ioo 0 1) := by
  intro r₀ hr₀
  have hκ : 0 < κ := hG.pos
  set a : ℝ := r₀ / 2
  set b : ℝ := (r₀ + 1) / 2
  have ha0 : 0 < a := half_pos hr₀.1
  have hab : a < b := by dsimp [a, b]; linarith [hr₀.1, hr₀.2]
  have hb1 : b < 1 := by dsimp [b]; linarith [hr₀.2]
  have hr₀_mem : r₀ ∈ Ioo a b := ⟨by dsimp [a]; linarith [hr₀.1], by dsimp [b]; linarith [hr₀.2]⟩
  let F : ℝ → ℝ → (E →L[ℝ] E) := fun r s ↦ s ^ (r - 1) • ((G.posResolvent s).comp G)
  let bound : ℝ → ℝ := fun s ↦
    if s ≤ 1 then (κ + 1) * s ^ (a - 1) else κ * ‖G‖ * s ^ (b - 2)
  have hbound_int : IntegrableOn bound (Ioi 0) := by
    have hsplit : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
    rw [hsplit, integrableOn_union]
    constructor
    · have h1 : IntegrableOn (fun s : ℝ ↦ (κ + 1) * s ^ (a - 1)) (Ioc 0 1) :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
          ((intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul _)
      refine h1.congr_fun (fun s hs ↦ ?_) measurableSet_Ioc
      simp only [bound, ite_eq_left hs.2]
    · have h2 : IntegrableOn (fun s : ℝ ↦ κ * ‖G‖ * s ^ (b - 2)) (Ioi 1) :=
        (integrableOn_Ioi_rpow_of_lt (by linarith : b - 2 < -1) zero_lt_one).const_mul (κ * ‖G‖)
      refine h2.congr_fun (fun s hs ↦ ?_) measurableSet_Ioi
      simp only [bound, ite_eq_right (not_le.mpr hs)]
  have hint_cont : ContinuousOn (fun r : ℝ ↦ ∫ s in Ioi (0 : ℝ), F r s) (Icc a b) := by
    refine continuousOn_of_dominated (bound := bound) ?_ ?_ hbound_int ?_
    · intro r hr
      exact (integrableOn_balakrishnanPosPow hG (ha0.trans_le hr.1) (hr.2.trans_lt hb1)).1
    · intro r hr
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
      rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hs.le _)]
      by_cases hs1 : s ≤ 1
      · simp only [bound, ite_eq_left hs1]
        have hpow : s ^ (r - 1) ≤ s ^ (a - 1) :=
          Real.rpow_le_rpow_of_exponent_ge hs hs1 (by linarith [hr.1])
        calc s ^ (r - 1) * ‖(G.posResolvent s).comp G‖
            ≤ s ^ (a - 1) * (κ + 1) :=
              mul_le_mul hpow (norm_posResolvent_comp_self_le hG hs) (norm_nonneg _)
                (Real.rpow_nonneg hs.le _)
          _ = (κ + 1) * s ^ (a - 1) := mul_comm _ _
      · simp only [bound, ite_eq_right hs1]
        push Not at hs1
        have hpow : s ^ (r - 1) / s ≤ s ^ (b - 2) := by
          have hr1 : s ^ (r - 1) / s = s ^ (r - 2) := by
            rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hs]; ring_nf
          rw [hr1]
          exact Real.rpow_le_rpow_of_exponent_le hs1.le (by linarith [hr.2])
        calc s ^ (r - 1) * ‖(G.posResolvent s).comp G‖
            ≤ s ^ (r - 1) * (κ * ‖G‖ / s) :=
              mul_le_mul_of_nonneg_left (norm_posResolvent_comp_self_le_div hG hs)
                (Real.rpow_nonneg hs.le _)
          _ = κ * ‖G‖ * (s ^ (r - 1) / s) := by ring
          _ ≤ κ * ‖G‖ * s ^ (b - 2) :=
              mul_le_mul_of_nonneg_left hpow (mul_nonneg hκ.le (norm_nonneg G))
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
      intro r _
      have hrpow : ContinuousAt (fun x : ℝ ↦ s ^ (x - 1)) r :=
        ContinuousAt.rpow continuousAt_const (continuousAt_id.sub continuousAt_const)
          (Or.inl hs.ne')
      exact (hrpow.smul continuousAt_const).continuousWithinAt
  have hcont_at : ContinuousAt (fun r : ℝ ↦ G.balakrishnanPosPow r) r₀ := by
    have hcoeff : ContinuousAt (fun r : ℝ ↦ Real.sin (Real.pi * r) / Real.pi) r₀ := by
      fun_prop
    have hint_at : ContinuousAt (fun r : ℝ ↦ ∫ s in Ioi (0 : ℝ), F r s) r₀ :=
      hint_cont.continuousAt (Icc_mem_nhds hr₀_mem.1 hr₀_mem.2)
    have heq : (fun r : ℝ ↦ G.balakrishnanPosPow r) =
        fun r : ℝ ↦ (Real.sin (Real.pi * r) / Real.pi) • ∫ s in Ioi (0 : ℝ), F r s :=
      funext fun r ↦ balakrishnanPosPow_def G r
    rw [heq]
    exact hcoeff.smul hint_at
  exact hcont_at.continuousWithinAt

private theorem posResolvent_comp_self_sub_div_self {G : E →L[ℝ] E} {κ s : ℝ}
    (hG : G.IsPositiveType κ) (hs : 0 < s) :
    (G.posResolvent s).comp G - (1 + s)⁻¹ • G =
      (1 + s)⁻¹ • ((G.posResolvent s).comp (G.comp (ContinuousLinearMap.id ℝ E - G))) := by
  have h1s : (1 + s : ℝ) ≠ 0 := by linarith
  have hleft : (G.posResolvent s).comp
      (((1 + s) • G) - (G + s • ContinuousLinearMap.id ℝ E).comp G) =
      (1 + s) • ((G.posResolvent s).comp G) - G := by
    rw [comp_sub, comp_smul, ← comp_assoc, posResolvent_comp_add_smul_id hG hs, id_comp]
  have hmid : (1 + s) • G - (G + s • ContinuousLinearMap.id ℝ E).comp G =
      G.comp (ContinuousLinearMap.id ℝ E - G) := by
    ext u
    simp only [sub_apply, smul_apply, comp_apply, add_apply, id_apply]
    rw [add_smul, one_smul, map_sub]
    abel
  rw [hmid] at hleft
  have hscaled := congrArg (fun T : E →L[ℝ] E ↦ (1 + s)⁻¹ • T) hleft
  rw [smul_sub, smul_smul, inv_mul_cancel₀ h1s, one_smul] at hscaled
  exact hscaled.symm

/-- Explicit operator-norm bound for `balakrishnanPosPow G r - G` on `(0, 1)`. -/
private theorem norm_balakrishnanPosPow_sub_self_le [CompleteSpace E] {G : E →L[ℝ] E} {κ r : ℝ}
    (hG : G.IsPositiveType κ) (hr0 : 0 < r) (hr1 : r < 1) :
    ‖G.balakrishnanPosPow r - G‖ ≤
      (Real.sin (Real.pi * r) / Real.pi) *
        (((κ + 1) / r) * ‖ContinuousLinearMap.id ℝ E - G‖ +
          (κ / (2 - r)) * ‖G.comp (ContinuousLinearMap.id ℝ E - G)‖) := by
  have hκ : 0 < κ := hG.pos
  have hsin_pos' : 0 < Real.sin (Real.pi * r) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hr0) (by nlinarith [Real.pi_pos])
  have hsin_pos : 0 < Real.sin (Real.pi * r) / Real.pi := div_pos hsin_pos' Real.pi_pos
  have hbeta : (Real.sin (Real.pi * r) / Real.pi) *
      ∫ s in Ioi (0 : ℝ), s ^ (r - 1) / (s + 1) = 1 := by
    rw [TauCeti.integral_rpow_div_add r 1 hr0 hr1 zero_lt_one, Real.one_rpow, one_mul]
    field_simp [Real.pi_ne_zero, hsin_pos'.ne']
  have hint_beta : IntegrableOn (fun s : ℝ ↦ s ^ (r - 1) • ((1 + s)⁻¹ • G)) (Ioi 0) := by
    have h : IntegrableOn (fun s : ℝ ↦ (s ^ (r - 1) / (s + 1)) • G) (Ioi 0) :=
      (TauCeti.integrableOn_rpow_div_add r 1 hr0 hr1 zero_lt_one).smul_const G
    refine h.congr_fun (fun s _ ↦ ?_) measurableSet_Ioi
    dsimp only; rw [div_eq_mul_inv, add_comm, mul_smul]
  have hG_eq : G = (Real.sin (Real.pi * r) / Real.pi) •
      ∫ s in Ioi (0 : ℝ), s ^ (r - 1) • ((1 + s)⁻¹ • G) := by
    have hcongr : ∫ s in Ioi (0 : ℝ), s ^ (r - 1) • ((1 + s)⁻¹ • G) =
        (∫ s in Ioi (0 : ℝ), s ^ (r - 1) / (s + 1)) • G := by
      rw [← integral_smul_const (f := fun s : ℝ ↦ s ^ (r - 1) / (s + 1)) (c := G)]
      refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
      rw [div_eq_mul_inv, add_comm, mul_smul]
    rw [hcongr, smul_smul, hbeta, one_smul]
  set f : ℝ → (E →L[ℝ] E) := fun s ↦
    (s ^ (r - 1) * (1 + s)⁻¹) • ((G.posResolvent s).comp (G.comp (ContinuousLinearMap.id ℝ E - G)))
  have hdiff : G.balakrishnanPosPow r - G =
      (Real.sin (Real.pi * r) / Real.pi) • ∫ s in Ioi (0 : ℝ), f s := by
    calc G.balakrishnanPosPow r - G
        = (Real.sin (Real.pi * r) / Real.pi) •
            (∫ s in Ioi (0 : ℝ), s ^ (r - 1) • ((G.posResolvent s).comp G)) -
          (Real.sin (Real.pi * r) / Real.pi) •
            (∫ s in Ioi (0 : ℝ), s ^ (r - 1) • ((1 + s)⁻¹ • G)) := by
          rw [balakrishnanPosPow_def]; conv_lhs => rhs; rw [hG_eq]
      _ = (Real.sin (Real.pi * r) / Real.pi) •
            ((∫ s in Ioi (0 : ℝ), s ^ (r - 1) • ((G.posResolvent s).comp G)) -
              ∫ s in Ioi (0 : ℝ), s ^ (r - 1) • ((1 + s)⁻¹ • G)) := (smul_sub _ _ _).symm
      _ = (Real.sin (Real.pi * r) / Real.pi) •
            ∫ s in Ioi (0 : ℝ), (s ^ (r - 1) • ((G.posResolvent s).comp G) -
              s ^ (r - 1) • ((1 + s)⁻¹ • G)) := by
          rw [integral_sub (integrableOn_balakrishnanPosPow hG hr0 hr1) hint_beta]
      _ = (Real.sin (Real.pi * r) / Real.pi) • ∫ s in Ioi (0 : ℝ), f s := by
          congr 1
          refine setIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_
          rw [← smul_sub, posResolvent_comp_self_sub_div_self hG hs, smul_smul]
  have hint_f : IntegrableOn f (Ioi 0) := by
    have hsub : IntegrableOn (fun s : ℝ ↦ s ^ (r - 1) • ((G.posResolvent s).comp G) -
        s ^ (r - 1) • ((1 + s)⁻¹ • G)) (Ioi 0) :=
      (integrableOn_balakrishnanPosPow hG hr0 hr1).sub hint_beta
    refine hsub.congr_fun (fun s (hs : 0 < s) ↦ ?_) measurableSet_Ioi
    dsimp only; rw [← smul_sub, posResolvent_comp_self_sub_div_self hG hs, smul_smul]
  rw [hdiff, norm_smul, Real.norm_of_nonneg hsin_pos.le,
    show Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 from (Ioc_union_Ioi_eq_Ioi zero_le_one).symm,
    setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hint_f.mono_set Ioc_subset_Ioi_self) (hint_f.mono_set (Ioi_subset_Ioi zero_le_one))]
  have hpart1 : ‖∫ s in Ioc (0 : ℝ) 1, f s‖ ≤
      ((κ + 1) / r) * ‖ContinuousLinearMap.id ℝ E - G‖ := by
    have hint1 : IntegrableOn (fun s : ℝ ↦ (κ + 1) * ‖ContinuousLinearMap.id ℝ E - G‖ *
        s ^ (r - 1)) (Ioc 0 1) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        ((intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul _)
    refine (norm_integral_le_of_norm_le hint1 ?_).trans (le_of_eq ?_)
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have hs0 : 0 < s := hs.1
      have h1s_le : (1 + s)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      dsimp only [f]
      rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hs0.le _) (by positivity)),
        ← comp_assoc]
      have hnorm_op : ‖((G.posResolvent s).comp G).comp (ContinuousLinearMap.id ℝ E - G)‖ ≤
          (κ + 1) * ‖ContinuousLinearMap.id ℝ E - G‖ :=
        (opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_right (norm_posResolvent_comp_self_le hG hs0) (norm_nonneg _))
      calc s ^ (r - 1) * (1 + s)⁻¹ *
              ‖((G.posResolvent s).comp G).comp (ContinuousLinearMap.id ℝ E - G)‖
          ≤ s ^ (r - 1) * 1 * ((κ + 1) * ‖ContinuousLinearMap.id ℝ E - G‖) := by
            gcongr
        _ = (κ + 1) * ‖ContinuousLinearMap.id ℝ E - G‖ * s ^ (r - 1) := by ring
    · rw [integral_const_mul, ← intervalIntegral.integral_of_le zero_le_one,
        integral_rpow (Or.inl (by linarith : -1 < r - 1)), Real.one_rpow,
        Real.zero_rpow (by linarith : r - 1 + 1 ≠ 0), sub_zero, show r - 1 + 1 = r by ring]
      ring
  have hpart2 : ‖∫ s in Ioi (1 : ℝ), f s‖ ≤
      (κ / (2 - r)) * ‖G.comp (ContinuousLinearMap.id ℝ E - G)‖ := by
    have hint2 : IntegrableOn (fun s : ℝ ↦ κ * ‖G.comp (ContinuousLinearMap.id ℝ E - G)‖ *
        s ^ (r - 3)) (Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith : r - 3 < -1) zero_lt_one).const_mul _
    refine (norm_integral_le_of_norm_le hint2 ?_).trans (le_of_eq ?_)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 1 < s)
      have hs0 : 0 < s := zero_lt_one.trans hs
      have h1s_le : (1 + s)⁻¹ ≤ s⁻¹ := inv_anti₀ hs0 (by linarith)
      dsimp only [f]
      rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hs0.le _) (by positivity))]
      have hnorm_op : ‖(G.posResolvent s).comp (G.comp (ContinuousLinearMap.id ℝ E - G))‖ ≤
          (κ / s) * ‖G.comp (ContinuousLinearMap.id ℝ E - G)‖ :=
        (opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_right (norm_posResolvent_le hG hs0) (norm_nonneg _))
      have hrpow : s ^ (r - 1) * s⁻¹ * s⁻¹ = s ^ (r - 3) := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add hs0, ← Real.rpow_add hs0]; ring_nf
      calc s ^ (r - 1) * (1 + s)⁻¹ *
              ‖(G.posResolvent s).comp (G.comp (ContinuousLinearMap.id ℝ E - G))‖
          ≤ s ^ (r - 1) * s⁻¹ * ((κ / s) * ‖G.comp (ContinuousLinearMap.id ℝ E - G)‖) := by
            gcongr
        _ = κ * ‖G.comp (ContinuousLinearMap.id ℝ E - G)‖ * (s ^ (r - 1) * s⁻¹ * s⁻¹) := by
            rw [div_eq_mul_inv]; ring
        _ = κ * ‖G.comp (ContinuousLinearMap.id ℝ E - G)‖ * s ^ (r - 3) := by rw [hrpow]
    · rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith : r - 3 < -1) zero_lt_one,
        Real.one_rpow, show r - 3 + 1 = -(2 - r) by ring]
      have h2r : (2 - r : ℝ) ≠ 0 := by linarith
      field_simp [h2r]
  exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hpart1 hpart2)) hsin_pos.le

/-- Left operator-norm limit at `1`: `G.balakrishnanPosPow r → G` as `r → 1⁻`. -/
theorem tendsto_balakrishnanPosPow_one [CompleteSpace E] {G : E →L[ℝ] E} {κ : ℝ}
    (hG : G.IsPositiveType κ) :
    Tendsto (fun r : ℝ ↦ G.balakrishnanPosPow r) (𝓝[<] 1) (𝓝 G) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  let g : ℝ → ℝ := fun r ↦
    (Real.sin (Real.pi * r) / Real.pi) *
      (((κ + 1) / r) * ‖ContinuousLinearMap.id ℝ E - G‖ +
        (κ / (2 - r)) * ‖G.comp (ContinuousLinearMap.id ℝ E - G)‖)
  refine squeeze_zero_norm' (a := g) ?_ ?_
  · have hmem : Ioo (0 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) := Ioo_mem_nhdsLT zero_lt_one
    filter_upwards [hmem] with r hr
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact norm_balakrishnanPosPow_sub_self_le hG hr.1 hr.2
  · have hg : ContinuousAt g 1 := by
      dsimp only [g]
      have h1 : (1 : ℝ) ≠ 0 := one_ne_zero
      have h2 : (2 - 1 : ℝ) ≠ 0 := by norm_num
      fun_prop (disch := assumption)
    have hg1 : g 1 = 0 := by simp [g]
    simpa [hg1] using hg.continuousWithinAt.tendsto

end GrowthAndContinuity

/-! ### 2. Euler cotangent integral identity and the semigroup law -/

section SemigroupLaw

/-- Convergence of the principal-value integral `J_ε(α)` to `π * cot (π * α)` as `ε → 0⁺`. -/
private theorem tendsto_pv_integral {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Tendsto (fun ε : ℝ ↦
        (∫ v in Ioo (0 : ℝ) (1 - ε), v ^ (α - 1) / (1 - v)) +
        (∫ v in Ioi ((1 - ε)⁻¹), v ^ (α - 1) / (1 - v)))
      (𝓝[>] 0) (𝓝 (Real.pi * Real.cot (Real.pi * α))) := by
  let g : ℝ → ℝ := fun w ↦ (w ^ (α - 1) - w ^ (-α)) / (1 - w)
  have hg_int : IntegrableOn g (Ioo 0 1) :=
    Real.integrableOn_rpow_sub_rpow_div_one_sub_Ioo (by linarith) (by linarith)
  have hg_val : ∫ w in Ioo (0 : ℝ) 1, g w = Real.pi * Real.cot (Real.pi * α) := by
    have hint := Real.integral_rpow_sub_neg_sub_one_div_one_sub_Ioo
      (by linarith : -1 < α - 1) (by linarith : α - 1 < 0)
    have hneg : -(α - 1) - 1 = -α := by ring
    have hcot : Real.cot (Real.pi * (α - 1)) = Real.cot (Real.pi * α) := by
      rw [show Real.pi * (α - 1) = Real.pi * α - Real.pi by ring,
        Real.cot_eq_cos_div_sin, Real.cos_sub_pi, Real.sin_sub_pi,
        neg_div_neg_eq, ← Real.cot_eq_cos_div_sin]
    rwa [hneg, hcot] at hint
  -- For `0 < ε < 1/2`, change variable `v = 1 / w` in the tail integral.
  have hJ_eq : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (∫ v in Ioo (0 : ℝ) (1 - ε), v ^ (α - 1) / (1 - v)) +
        (∫ v in Ioi ((1 - ε)⁻¹), v ^ (α - 1) / (1 - v)) =
      ∫ w in Ioo (0 : ℝ) (1 - ε), g w := by
    have hmem : Ioo (0 : ℝ) (1 / 2) ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT (by norm_num)
    filter_upwards [hmem] with ε hε
    have h1ε : 0 < 1 - ε := by linarith [hε.2]
    have h1ε_lt1 : 1 - ε < 1 := by linarith [hε.1]
    -- Change of variable `v = w⁻¹` maps `Ioo 0 (1 - ε)` onto `Ioi ((1 - ε)⁻¹)`.
    have himg : (fun w : ℝ ↦ w⁻¹) '' Ioo (0 : ℝ) (1 - ε) = Ioi ((1 - ε)⁻¹) := by
      ext v
      constructor
      · rintro ⟨w, ⟨hw0, hw1⟩, rfl⟩
        exact inv_strictAnti₀ hw0 hw1
      · intro hv
        have hv0 : 0 < v := lt_trans (inv_pos.mpr h1ε) hv
        refine ⟨v⁻¹, ⟨inv_pos.mpr hv0, ?_⟩, inv_inv v⟩
        rw [inv_lt_comm₀ hv0 h1ε]
        exact hv
    have hderiv : ∀ w ∈ Ioo (0 : ℝ) (1 - ε),
        HasDerivWithinAt (fun w : ℝ ↦ w⁻¹) (-(w ^ 2)⁻¹) (Ioo 0 (1 - ε)) w := fun w hw ↦
      (hasDerivAt_inv hw.1.ne').hasDerivWithinAt
    have hinj : InjOn (fun w : ℝ ↦ w⁻¹) (Ioo 0 (1 - ε)) :=
      inv_injective.injOn
    have hsub_int : ∫ v in Ioi ((1 - ε)⁻¹), v ^ (α - 1) / (1 - v) =
        ∫ w in Ioo (0 : ℝ) (1 - ε), -(w ^ (-α) / (1 - w)) := by
      rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj]
      refine setIntegral_congr_fun measurableSet_Ioo fun w hw ↦ ?_
      have hw0 : 0 < w := hw.1
      have hw1 : w < 1 := hw.2.trans h1ε_lt1
      have h1w : (1 - w : ℝ) ≠ 0 := sub_ne_zero.mpr hw1.ne'
      rw [smul_eq_mul, abs_neg, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hw0)),
        Real.inv_rpow hw0.le, ← Real.rpow_neg hw0.le]
      have hpow : (w ^ 2)⁻¹ * w ^ (-(α - 1)) = w ^ (-α) * w⁻¹ := by
        have h1 : (w ^ 2)⁻¹ = w ^ (-2 : ℝ) := by
          rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hw0.le, Real.rpow_natCast]
        rw [h1, ← Real.rpow_neg_one, ← Real.rpow_add hw0, ← Real.rpow_add hw0]
        congr 1; ring
      have hden : 1 - w⁻¹ = -(1 - w) * w⁻¹ := by field_simp [hw0.ne']; ring
      rw [div_eq_mul_inv, ← mul_assoc, hpow, hden]
      field_simp [hw0.ne', h1w]
    rw [hsub_int]
    have hi1 : IntegrableOn (fun v : ℝ ↦ v ^ (α - 1) / (1 - v)) (Ioo 0 (1 - ε)) := by
      have hrp : IntegrableOn (fun v : ℝ ↦ v ^ (α - 1)) (Ioo 0 (1 - ε)) :=
        (intervalIntegrable_iff_integrableOn_Ioo_of_le h1ε.le).mp
          (intervalIntegral.intervalIntegrable_rpow' (by linarith))
      refine (hrp.const_mul ε⁻¹).mono' ?_ ?_
      · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
        intro v hv
        exact ((Real.continuousAt_rpow_const v (α - 1) (Or.inl hv.1.ne')).div
          (continuousAt_const.sub continuousAt_id)
          (sub_ne_zero.mpr (hv.2.trans h1ε_lt1).ne')).continuousWithinAt
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
        have h1v : ε < 1 - v := by linarith [hv.2]
        rw [Real.norm_eq_abs, abs_of_pos (div_pos (Real.rpow_pos_of_pos hv.1 _) (by linarith)),
          div_eq_mul_inv, mul_comm]
        exact mul_le_mul_of_nonneg_right (inv_anti₀ hε.1 h1v.le) (Real.rpow_nonneg hv.1.le _)
    have hi2 : IntegrableOn (fun w : ℝ ↦ -(w ^ (-α) / (1 - w))) (Ioo 0 (1 - ε)) := by
      have hrp : IntegrableOn (fun w : ℝ ↦ w ^ (-α)) (Ioo 0 (1 - ε)) :=
        (intervalIntegrable_iff_integrableOn_Ioo_of_le h1ε.le).mp
          (intervalIntegral.intervalIntegrable_rpow' (by linarith))
      refine (hrp.const_mul ε⁻¹).mono' ?_ ?_
      · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
        intro w hw
        exact (((Real.continuousAt_rpow_const w (-α) (Or.inl hw.1.ne')).div
          (continuousAt_const.sub continuousAt_id)
          (sub_ne_zero.mpr (hw.2.trans h1ε_lt1).ne')).neg).continuousWithinAt
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with w hw
        have h1w : ε < 1 - w := by linarith [hw.2]
        rw [Real.norm_eq_abs, abs_neg,
          abs_of_pos (div_pos (Real.rpow_pos_of_pos hw.1 _) (by linarith)),
          div_eq_mul_inv, mul_comm]
        exact mul_le_mul_of_nonneg_right (inv_anti₀ hε.1 h1w.le) (Real.rpow_nonneg hw.1.le _)
    rw [← integral_add hi1 hi2]
    refine setIntegral_congr_fun measurableSet_Ioo fun w _ ↦ ?_
    dsimp only [g]
    ring
  rw [← hg_val]
  refine Tendsto.congr' (hJ_eq.mono fun _ h ↦ h.symm) ?_
  have hgoal : Tendsto (fun ε : ℝ ↦ ∫ w in Ioo (0 : ℝ) 1, (Ioo (0 : ℝ) (1 - ε)).indicator g w)
      (𝓝[>] 0) (𝓝 (∫ w in Ioo (0 : ℝ) 1, g w)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun w ↦ ‖g w‖) ?_ ?_ hg_int.norm ?_
    · filter_upwards with ε
      exact hg_int.1.indicator measurableSet_Ioo
    · filter_upwards with ε
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with w _
      exact norm_indicator_le_norm_self g w
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with w hw
      have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (Ioo (0 : ℝ) (1 - ε)).indicator g w = g w := by
        filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hw.2)] with ε hε
        have hw_mem : w ∈ Ioo (0 : ℝ) (1 - ε) := ⟨hw.1, by linarith [hε.2]⟩
        exact indicator_of_mem hw_mem g
      exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
  refine hgoal.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ε hε
  have hsub : Ioo (0 : ℝ) (1 - ε) ⊆ Ioo (0 : ℝ) 1 := Ioo_subset_Ioo_right (by linarith [hε.1])
  rw [setIntegral_indicator measurableSet_Ioo, inter_eq_right.mpr hsub]

/-- Algebraic double-resolvent identity: for `s, t > 0` with `s ≠ t`,
`(G.posResolvent s ∘ G.posResolvent t) ∘ G^2 = (t - s)⁻¹ • (t • (R_t G) - s • (R_s G))`. -/
private theorem posResolvent_comp_posResolvent_comp_sq {G : E →L[ℝ] E} {κ s t : ℝ}
    (hG : G.IsPositiveType κ) (hs : 0 < s) (ht : 0 < t) (hst : s ≠ t) :
    ((G.posResolvent s).comp G).comp ((G.posResolvent t).comp G) =
      (t - s)⁻¹ • (t • ((G.posResolvent t).comp G) - s • ((G.posResolvent s).comp G)) := by
  have hts : t - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hst)
  have h1 := posResolvent_sub_posResolvent hG hs ht
  have hmul : (t - s) • (((G.posResolvent s).comp G).comp ((G.posResolvent t).comp G)) =
      t • ((G.posResolvent t).comp G) - s • ((G.posResolvent s).comp G) := by
    have hcomm : ((G.posResolvent s).comp G).comp ((G.posResolvent t).comp G) =
        (((G.posResolvent s).comp (G.posResolvent t)).comp G).comp G := by
      calc ((G.posResolvent s).comp G).comp ((G.posResolvent t).comp G)
          = (G.posResolvent s).comp ((G.comp (G.posResolvent t)).comp G) := by
            simp only [comp_assoc]
        _ = (G.posResolvent s).comp (((G.posResolvent t).comp G).comp G) := by
            rw [posResolvent_comm_self hG ht]
        _ = (((G.posResolvent s).comp (G.posResolvent t)).comp G).comp G := by
            simp only [comp_assoc]
    rw [hcomm, ← smul_comp, ← smul_comp, ← h1, sub_comp, sub_comp]
    have hRs : ((G.posResolvent s).comp G).comp G = G - s • ((G.posResolvent s).comp G) := by
      nth_rw 1 [posResolvent_comp_self_eq hG hs]; rw [sub_comp, id_comp, smul_comp]
    have hRt : ((G.posResolvent t).comp G).comp G = G - t • ((G.posResolvent t).comp G) := by
      nth_rw 1 [posResolvent_comp_self_eq hG ht]; rw [sub_comp, id_comp, smul_comp]
    rw [hRs, hRt]
    abel
  rw [← hmul, smul_smul, inv_mul_cancel₀ hts, one_smul]

/-- Integrability of the scalar kernel `v ↦ v ^ (α - 1) / |1 - v|` on
`(0, 1 - ε) ∪ ((1 - ε)⁻¹, ∞)`. -/
private theorem integrableOn_pv_abs {α ε : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    IntegrableOn (fun v : ℝ ↦ v ^ (α - 1) / |1 - v|)
      (Ioo (0 : ℝ) (1 - ε) ∪ Ioi ((1 - ε)⁻¹)) := by
  have h1ε : 0 < 1 - ε := by linarith
  have h1ε_lt1 : 1 - ε < 1 := by linarith
  have hinv_gt1 : 1 < (1 - ε)⁻¹ := one_lt_inv₀ h1ε |>.mpr h1ε_lt1
  rw [integrableOn_union]
  constructor
  · have hrp : IntegrableOn (fun v : ℝ ↦ v ^ (α - 1)) (Ioo 0 (1 - ε)) :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le h1ε.le).mp
        (intervalIntegral.intervalIntegrable_rpow' (by linarith))
    refine (hrp.const_mul ε⁻¹).mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
      intro v hv
      exact ((Real.continuousAt_rpow_const v (α - 1) (Or.inl hv.1.ne')).div
        (continuous_abs.continuousAt.comp (continuousAt_const.sub continuousAt_id))
        (abs_ne_zero.mpr (sub_ne_zero.mpr (hv.2.trans h1ε_lt1).ne'))).continuousWithinAt
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
      have h1v : ε < 1 - v := by linarith [hv.2]
      rw [Real.norm_eq_abs, abs_div, abs_abs, abs_of_pos (Real.rpow_pos_of_pos hv.1 _),
        abs_of_pos (by linarith : 0 < 1 - v), div_eq_mul_inv, mul_comm]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ hε0 h1v.le) (Real.rpow_nonneg hv.1.le _)
  · have hrp : IntegrableOn (fun v : ℝ ↦ v ^ (α - 2)) (Ioi ((1 - ε)⁻¹)) :=
      integrableOn_Ioi_rpow_of_lt (by linarith : α - 2 < -1) (inv_pos.mpr h1ε)
    refine (hrp.const_mul ε⁻¹).mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      intro v (hv : (1 - ε)⁻¹ < v)
      have hv1 : 1 < v := hinv_gt1.trans hv
      exact ((Real.continuousAt_rpow_const v (α - 1) (Or.inl (zero_lt_one.trans hv1).ne')).div
        (continuous_abs.continuousAt.comp (continuousAt_const.sub continuousAt_id))
        (abs_ne_zero.mpr (sub_ne_zero.mpr hv1.ne))).continuousWithinAt
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v (hv : (1 - ε)⁻¹ < v)
      have hv1 : 1 < v := hinv_gt1.trans hv
      have hv0 : 0 < v := zero_lt_one.trans hv1
      have hvε : ε * v < v - 1 := by
        have : 1 < (1 - ε) * v := by
          calc (1 : ℝ) = (1 - ε) * (1 - ε)⁻¹ := (mul_inv_cancel₀ h1ε.ne').symm
            _ < (1 - ε) * v := mul_lt_mul_of_pos_left hv h1ε
        linarith
      rw [Real.norm_eq_abs, abs_div, abs_abs, abs_of_pos (Real.rpow_pos_of_pos hv0 _),
        abs_of_neg (sub_neg.mpr hv1), neg_sub]
      have hpow : v ^ (α - 1) / (ε * v) = ε⁻¹ * v ^ (α - 2) := by
        have h1 : v ^ (α - 1) * v⁻¹ = v ^ (α - 2) := by
          rw [← Real.rpow_neg_one, ← Real.rpow_add hv0]; ring_nf
        rw [div_eq_mul_inv, mul_inv, mul_comm ε⁻¹ v⁻¹, ← mul_assoc, h1, mul_comm]
      rw [← hpow]
      exact div_le_div_of_nonneg_left (Real.rpow_nonneg hv0.le _) (mul_pos hε0 hv0) hvε.le

/-- Stage 1 of the semigroup law: `G.balakrishnanPosPow p ∘ G.balakrishnanPosPow q =
G.balakrishnanPosPow (p + q)` for `0 < p, q` with `p + q < 1`. -/
private theorem balakrishnanPosPow_comp_of_add_lt_one [CompleteSpace E] {G : E →L[ℝ] E} {κ p q : ℝ}
    (hG : G.IsPositiveType κ) (hp0 : 0 < p) (hq0 : 0 < q) (hpq1 : p + q < 1) :
    (G.balakrishnanPosPow p).comp (G.balakrishnanPosPow q) = G.balakrishnanPosPow (p + q) := by
  have hp1 : p < 1 := by linarith
  have hq1 : q < 1 := by linarith
  have hpq0 : 0 < p + q := add_pos hp0 hq0
  let A : ℝ → (E →L[ℝ] E) := fun s ↦ (G.posResolvent s).comp G
  let fp : ℝ → (E →L[ℝ] E) := fun s ↦ s ^ (p - 1) • A s
  let fq : ℝ → (E →L[ℝ] E) := fun t ↦ t ^ (q - 1) • A t
  have hfp_int : IntegrableOn fp (Ioi 0) := integrableOn_balakrishnanPosPow hG hp0 hp1
  have hfq_int : IntegrableOn fq (Ioi 0) := integrableOn_balakrishnanPosPow hG hq0 hq1
  have hfpq_int : IntegrableOn (fun s : ℝ ↦ s ^ (p + q - 1) • A s) (Ioi 0) :=
    integrableOn_balakrishnanPosPow hG hpq0 hpq1
  let μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let F : ℝ × ℝ → (E →L[ℝ] E) := fun x ↦ (x.1 ^ (p - 1) * x.2 ^ (q - 1)) • ((A x.1).comp (A x.2))
  -- Product integrability of `F` on `(0, ∞) × (0, ∞)`.
  have hF_meas : AEStronglyMeasurable F (μ.prod μ) := by
    have hcont : ContinuousOn F (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) := by
      intro x hx
      have hs : 0 < x.1 := hx.1
      have ht : 0 < x.2 := hx.2
      have h1 : ContinuousWithinAt (fun y : ℝ × ℝ ↦ y.1 ^ (p - 1))
          (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) x :=
        ((Real.continuousAt_rpow_const x.1 (p - 1) (Or.inl hs.ne')).comp
          continuousAt_fst).continuousWithinAt
      have h2 : ContinuousWithinAt (fun y : ℝ × ℝ ↦ y.2 ^ (q - 1))
          (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) x :=
        ((Real.continuousAt_rpow_const x.2 (q - 1) (Or.inl ht.ne')).comp
          continuousAt_snd).continuousWithinAt
      have hA : ContinuousOn A (Ioi 0) :=
        ((ContinuousLinearMap.compL ℝ E E E).flip G).continuous.comp_continuousOn
          (continuousOn_posResolvent hG)
      have hA1 : ContinuousWithinAt (fun y : ℝ × ℝ ↦ A y.1) (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) x :=
        (hA x.1 hs).comp continuousWithinAt_fst (fun _ hy ↦ hy.1)
      have hA2 : ContinuousWithinAt (fun y : ℝ × ℝ ↦ A y.2) (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) x :=
        (hA x.2 ht).comp continuousWithinAt_snd (fun _ hy ↦ hy.2)
      have hcomp : ContinuousWithinAt (fun y : ℝ × ℝ ↦ (A y.1).comp (A y.2))
          (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) x :=
        ((ContinuousLinearMap.compL ℝ E E E).continuous₂.continuousAt).comp_continuousWithinAt
          (hA1.prodMk hA2)
      exact (h1.mul h2).smul hcomp
    have hmeas_set : MeasurableSet (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) :=
      measurableSet_Ioi.prod measurableSet_Ioi
    rw [show μ.prod μ = (volume.prod volume).restrict (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) from
      Measure.prod_restrict _ _]
    exact hcont.aestronglyMeasurable hmeas_set
  have hF_int : Integrable F (μ.prod μ) := by
    have hprod_norm : Integrable (fun x : ℝ × ℝ ↦ ‖fp x.1‖ * ‖fq x.2‖) (μ.prod μ) :=
      hfp_int.norm.mul_prod hfq_int.norm
    refine hprod_norm.mono' hF_meas ?_
    have hmem : ∀ᵐ x : ℝ × ℝ ∂(μ.prod μ), x ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) := by
      rw [show μ.prod μ = (volume.prod volume).restrict (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) from
        Measure.prod_restrict _ _]
      exact ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)
    filter_upwards [hmem] with x hx
    dsimp only [F, fp, fq]
    rw [norm_smul, norm_smul, norm_smul,
      Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hx.1.le _) (Real.rpow_nonneg hx.2.le _)),
      Real.norm_of_nonneg (Real.rpow_nonneg hx.1.le _),
      Real.norm_of_nonneg (Real.rpow_nonneg hx.2.le _)]
    calc x.1 ^ (p - 1) * x.2 ^ (q - 1) * ‖(A x.1).comp (A x.2)‖
        ≤ x.1 ^ (p - 1) * x.2 ^ (q - 1) * (‖A x.1‖ * ‖A x.2‖) :=
          mul_le_mul_of_nonneg_left (opNorm_comp_le _ _)
            (mul_nonneg (Real.rpow_nonneg hx.1.le _) (Real.rpow_nonneg hx.2.le _))
      _ = x.1 ^ (p - 1) * ‖A x.1‖ * (x.2 ^ (q - 1) * ‖A x.2‖) := by ring
  -- Rewrite `(G.balakrishnanPosPow p).comp (G.balakrishnanPosPow q)` as a double Bochner integral.
  have hdouble : (∫ s, fp s ∂μ).comp (∫ t, fq t ∂μ) = ∫ x, F x ∂(μ.prod μ) := by
    rw [integral_prod F hF_int]
    let L : (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E) :=
      (ContinuousLinearMap.compL ℝ E E E).flip (∫ t, fq t ∂μ)
    have h1 : (∫ s, fp s ∂μ).comp (∫ t, fq t ∂μ) = ∫ s, (fp s).comp (∫ t, fq t ∂μ) ∂μ :=
      (L.integral_comp_comm hfp_int).symm
    rw [h1]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s _
    let Ls : (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E) := ContinuousLinearMap.compL ℝ E E E (fp s)
    have hLs : (fp s).comp (∫ t, fq t ∂μ) = ∫ t, (fp s).comp (fq t) ∂μ :=
      (Ls.integral_comp_comm hfq_int).symm
    rw [hLs]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
    change (s ^ (p - 1) • A s).comp (t ^ (q - 1) • A t) =
      (s ^ (p - 1) * t ^ (q - 1)) • ((A s).comp (A t))
    rw [smul_comp, comp_smul, smul_smul]
  -- Excised domain `D ε = {(s, t) | s / t ∈ E ε}` with `E ε = (0, 1 - ε) ∪ ((1 - ε)⁻¹, ∞)`.
  let Eset : ℝ → Set ℝ := fun ε ↦ Ioo (0 : ℝ) (1 - ε) ∪ Ioi ((1 - ε)⁻¹)
  let D : ℝ → Set (ℝ × ℝ) := fun ε ↦ {x : ℝ × ℝ | x.1 / x.2 ∈ Eset ε}
  have hD_meas : ∀ ε : ℝ, MeasurableSet (D ε) := fun ε ↦
    (measurableSet_Ioo.union measurableSet_Ioi).preimage (measurable_fst.div measurable_snd)
  -- Dominated convergence: `∫_{D ε} F → ∫ F` as `ε → 0⁺`.
  have hdom_conv : Tendsto (fun ε : ℝ ↦ ∫ x, (D ε).indicator F x ∂(μ.prod μ))
      (𝓝[>] 0) (𝓝 (∫ x, F x ∂(μ.prod μ))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ ‖F x‖) ?_ ?_ hF_int.norm ?_
    · filter_upwards with ε
      exact hF_meas.indicator (hD_meas ε)
    · filter_upwards with ε
      filter_upwards with x
      exact norm_indicator_le_norm_self F x
    · have hdiag : ∀ᵐ x : ℝ × ℝ ∂(μ.prod μ), x.1 ∈ Ioi (0 : ℝ) ∧ x.2 ∈ Ioi (0 : ℝ) ∧
          x.1 ≠ x.2 := by
        have hpos : ∀ᵐ x : ℝ × ℝ ∂(μ.prod μ), x.1 ∈ Ioi (0 : ℝ) ∧ x.2 ∈ Ioi (0 : ℝ) := by
          rw [show μ.prod μ = (volume.prod volume).restrict (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) from
            Measure.prod_restrict _ _]
          exact ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)
        have hne : ∀ᵐ x : ℝ × ℝ ∂(μ.prod μ), x.1 ≠ x.2 := by
          rw [Measure.ae_prod_iff_ae_ae (p := fun x : ℝ × ℝ ↦ x.1 ≠ x.2)
            (isClosed_diagonal.measurableSet.compl)]
          filter_upwards with s
          have hzero : volume ({s} : Set ℝ) = 0 := Real.volume_singleton
          have hμs : μ ({s} : Set ℝ) = 0 :=
            le_antisymm ((Measure.restrict_apply_le _ _).trans hzero.le) bot_le
          exact ae_iff.mpr (by simp [ne_eq, hμs])
        filter_upwards [hpos, hne] with x hp hne using ⟨hp.1, hp.2, hne⟩
      filter_upwards [hdiag] with x ⟨hx1, hx2, hxne⟩
      have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (D ε).indicator F x = F x := by
        rcases lt_or_gt_of_ne hxne with hlt | hgt
        · have hratio_lt : x.1 / x.2 < 1 := (div_lt_one hx2).mpr hlt
          filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hratio_lt)] with ε hε
          exact indicator_of_mem (Or.inl ⟨div_pos hx1 hx2, by linarith [hε.2]⟩) F
        · have hratio_gt : 1 < x.1 / x.2 := (one_lt_div hx2).mpr hgt
          have hinv_lt : (x.1 / x.2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hratio_gt
          filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hinv_lt)] with ε hε
          have h1ε_pos : 0 < 1 - ε := by
            have : 0 < (x.1 / x.2)⁻¹ := inv_pos.mpr (div_pos hx1 hx2)
            linarith [hε.2]
          have hgt_inv : (1 - ε)⁻¹ < x.1 / x.2 := by
            rw [inv_lt_comm₀ h1ε_pos (div_pos hx1 hx2)]
            linarith [hε.2]
          exact indicator_of_mem (Or.inr hgt_inv) F
      exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
  -- For `0 < ε < 1/2`, evaluate `∫_{D ε} F` as `(J ε p + J ε q) • ∫ s^(p+q-1) A s`.
  let J : ℝ → ℝ → ℝ := fun ε α ↦
    (∫ v in Ioo (0 : ℝ) (1 - ε), v ^ (α - 1) / (1 - v)) +
      (∫ v in Ioi ((1 - ε)⁻¹), v ^ (α - 1) / (1 - v))
  have hIε_eq : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∫ x, (D ε).indicator F x ∂(μ.prod μ) =
        (J ε p + J ε q) • ∫ s in Ioi (0 : ℝ), s ^ (p + q - 1) • A s := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ε hε
    have hε0 : 0 < ε := hε.1
    have hε1 : ε < 1 / 2 := hε.2
    have h1ε : 0 < 1 - ε := by linarith
    have h1ε_lt1 : 1 - ε < 1 := by linarith
    have hinv_gt1 : 1 < (1 - ε)⁻¹ := one_lt_inv₀ h1ε |>.mpr h1ε_lt1
    have hE_disj : Disjoint (Ioo (0 : ℝ) (1 - ε)) (Ioi ((1 - ε)⁻¹)) :=
      Set.disjoint_left.mpr fun v hv1 (hv2 : (1 - ε)⁻¹ < v) ↦ by linarith [hv1.2, h1ε_lt1, hinv_gt1]
    have hE_symm : ∀ s t : ℝ, 0 < s → 0 < t → (s / t ∈ Eset ε ↔ t / s ∈ Eset ε) := by
      intro s t hs ht
      have h1 : ∀ a b : ℝ, 0 < a → 0 < b → a / b ∈ Eset ε → b / a ∈ Eset ε := by
        intro a b ha hb h
        rcases h with ⟨_, hlt⟩ | hgt
        · refine Or.inr ?_
          rw [show b / a = (a / b)⁻¹ by field_simp]
          exact inv_strictAnti₀ (div_pos ha hb) hlt
        · refine Or.inl ⟨div_pos hb ha, ?_⟩
          rw [show b / a = (a / b)⁻¹ by field_simp, inv_lt_comm₀ (div_pos ha hb) h1ε]
          exact hgt
      exact ⟨h1 s t hs ht, h1 t s ht hs⟩
    -- Define the two separated integrands on `D ε`.
    let F1 : ℝ × ℝ → (E →L[ℝ] E) := fun x ↦
      (D ε).indicator (fun y : ℝ × ℝ ↦
        (y.1 ^ (p - 1) * y.2 ^ q / (y.2 - y.1)) • A y.2) x
    let F2 : ℝ × ℝ → (E →L[ℝ] E) := fun x ↦
      (D ε).indicator (fun y : ℝ × ℝ ↦
        (y.2 ^ (q - 1) * y.1 ^ p / (y.1 - y.2)) • A y.1) x
    have hF_split : ∀ᵐ x : ℝ × ℝ ∂(μ.prod μ), (D ε).indicator F x = F1 x + F2 x := by
      have hpos : ∀ᵐ x : ℝ × ℝ ∂(μ.prod μ), x.1 ∈ Ioi (0 : ℝ) ∧ x.2 ∈ Ioi (0 : ℝ) := by
        rw [show μ.prod μ = (volume.prod volume).restrict (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) from
          Measure.prod_restrict _ _]
        exact ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)
      filter_upwards [hpos] with x ⟨hs, ht⟩
      by_cases hxD : x ∈ D ε
      · have hne : x.1 ≠ x.2 := by
          intro heq
          have h1 : x.1 / x.2 = 1 := by rw [heq, div_self ht.ne']
          rcases hxD with ⟨_, hlt⟩ | (hgt : (1 - ε)⁻¹ < x.1 / x.2)
          · linarith [h1, hlt, h1ε_lt1]
          · linarith [h1, hgt, hinv_gt1]
        simp only [F1, F2, indicator_of_mem hxD, F]
        rw [posResolvent_comp_posResolvent_comp_sq hG hs ht hne, smul_smul, smul_sub,
          smul_smul, smul_smul]
        have hpt1 : x.1 ^ (p - 1) * x.2 ^ (q - 1) * (x.2 - x.1)⁻¹ * x.2 =
            x.1 ^ (p - 1) * x.2 ^ q / (x.2 - x.1) := by
          have hxq : x.2 ^ (q - 1) * x.2 = x.2 ^ q := by
            rw [Real.rpow_sub_one ht.ne', div_mul_cancel₀ _ ht.ne']
          rw [div_eq_mul_inv]
          linear_combination x.1 ^ (p - 1) * (x.2 - x.1)⁻¹ * hxq
        have hpt2 : -(x.1 ^ (p - 1) * x.2 ^ (q - 1) * (x.2 - x.1)⁻¹ * x.1) =
            x.2 ^ (q - 1) * x.1 ^ p / (x.1 - x.2) := by
          have hxp : x.1 ^ (p - 1) * x.1 = x.1 ^ p := by
            rw [Real.rpow_sub_one hs.ne', div_mul_cancel₀ _ hs.ne']
          have hsub : -((x.2 - x.1)⁻¹) = (x.1 - x.2)⁻¹ := by
            rw [← inv_neg, neg_sub]
          rw [div_eq_mul_inv]
          calc -(x.1 ^ (p - 1) * x.2 ^ (q - 1) * (x.2 - x.1)⁻¹ * x.1)
              = x.2 ^ (q - 1) * (x.1 ^ (p - 1) * x.1) * -((x.2 - x.1)⁻¹) := by ring
            _ = x.2 ^ (q - 1) * x.1 ^ p * (x.1 - x.2)⁻¹ := by rw [hxp, hsub]
        rw [sub_eq_add_neg, ← neg_smul, hpt1, hpt2]
      · simp [F1, F2, indicator_of_notMem hxD]
    -- Helper: integrability & evaluation of `F1`-type term for arbitrary `(α, β)`.
    have hF1_eval : ∀ (α β : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hαβ1 : α + β < 1),
        let H : ℝ × ℝ → (E →L[ℝ] E) := fun x ↦
          (D ε).indicator (fun y : ℝ × ℝ ↦
            (y.1 ^ (α - 1) * y.2 ^ β / (y.2 - y.1)) • A y.2) x
        Integrable H (μ.prod μ) ∧
          ∫ x, H x ∂(μ.prod μ) = J ε α • ∫ t in Ioi (0 : ℝ), t ^ (α + β - 1) • A t := by
      intro α β hα0 hα1 hβ0 hαβ1 H
      have hαβ_int : IntegrableOn (fun t : ℝ ↦ t ^ (α + β - 1) • A t) (Ioi 0) :=
        integrableOn_balakrishnanPosPow hG (add_pos hα0 hβ0) hαβ1
      have hE_abs : IntegrableOn (fun v : ℝ ↦ v ^ (α - 1) / |1 - v|) (Eset ε) :=
        integrableOn_pv_abs hα0 hα1 hε0 hε1
      have hE_signed : IntegrableOn (fun v : ℝ ↦ v ^ (α - 1) / (1 - v)) (Eset ε) := by
        refine hE_abs.mono' ?_ ?_
        · refine ContinuousOn.aestronglyMeasurable ?_ (measurableSet_Ioo.union measurableSet_Ioi)
          intro v hv
          have hv0 : 0 < v := by
            rcases hv with hv1 | hv2
            · exact hv1.1
            · exact lt_trans (inv_pos.mpr h1ε) hv2
          have hvne : (1 - v : ℝ) ≠ 0 := by
            rcases hv with hv1 | hv2
            · exact sub_ne_zero.mpr (hv1.2.trans h1ε_lt1).ne'
            · exact sub_ne_zero.mpr (hinv_gt1.trans hv2).ne
          exact ((Real.continuousAt_rpow_const v (α - 1) (Or.inl hv0.ne')).div
            (continuousAt_const.sub continuousAt_id) hvne).continuousWithinAt
        · filter_upwards [ae_restrict_mem (measurableSet_Ioo.union measurableSet_Ioi)] with v hv
          have hv0 : 0 < v := by
            rcases hv with hv1 | hv2
            · exact hv1.1
            · exact lt_trans (inv_pos.mpr h1ε) hv2
          rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.rpow_pos_of_pos hv0 _)]
      -- Slice computation for fixed `t > 0`: substitute `s = t * v`.
      have hslice_norm : ∀ t : ℝ, 0 < t →
          Integrable (fun s : ℝ ↦ H (s, t)) μ ∧
          ∫ s, ‖H (s, t)‖ ∂μ =
            (∫ v in Eset ε, v ^ (α - 1) / |1 - v|) * (t ^ (α + β - 1) * ‖A t‖) ∧
          ∫ s, H (s, t) ∂μ =
            J ε α • (t ^ (α + β - 1) • A t) := by
        intro t ht
        have hslice_eq : ∀ s ∈ Ioi (0 : ℝ),
            H (s, t) = ((Eset ε).indicator (fun v : ℝ ↦ v ^ (α - 1) / (1 - v)) (s / t)) •
              (t ^ (α + β - 2) • A t) := by
          intro s (hs : 0 < s)
          by_cases hst : s / t ∈ Eset ε
          · have hmemD : (s, t) ∈ D ε := hst
            simp only [H, indicator_of_mem hmemD, indicator_of_mem hst, smul_smul]
            congr 1
            have hpow1 : (s / t) ^ (α - 1) * t ^ (α + β - 2) = s ^ (α - 1) * t ^ (β - 1) := by
              rw [Real.div_rpow hs.le ht.le, div_eq_mul_inv, mul_assoc,
                ← Real.rpow_neg ht.le, ← Real.rpow_add ht]
              congr 2; ring
            have h1st : 1 - s / t = (t - s) / t := by field_simp [ht.ne']
            have htq : t ^ (β - 1) * t = t ^ β := by
              rw [Real.rpow_sub_one ht.ne', div_mul_cancel₀ _ ht.ne']
            rw [div_mul_eq_mul_div, hpow1, h1st, div_div_eq_mul_div, mul_assoc, htq]
          · have hnotD : (s, t) ∉ D ε := hst
            simp only [H, indicator_of_notMem hnotD, indicator_of_notMem hst, zero_smul]
        have hslice_int : Integrable (fun s : ℝ ↦ H (s, t)) μ := by
          have hsc : IntegrableOn
              (fun s : ℝ ↦ (Eset ε).indicator (fun v : ℝ ↦ v ^ (α - 1) / (1 - v)) (s / t))
              (Ioi 0) := by
            have h1 : IntegrableOn (fun v : ℝ ↦ (Eset ε).indicator
                (fun v : ℝ ↦ v ^ (α - 1) / (1 - v)) v) (Ioi 0) :=
              ((integrable_indicator_iff (s := Eset ε)
                (measurableSet_Ioo.union measurableSet_Ioi)).mpr hE_signed).integrableOn
            have h2 := (integrableOn_Ioi_comp_mul_left_iff
              (fun v : ℝ ↦ (Eset ε).indicator (fun v : ℝ ↦ v ^ (α - 1) / (1 - v)) v) (0 : ℝ)
              (inv_pos.mpr ht)).mpr (by simpa [mul_zero] using h1)
            refine h2.congr_fun (fun s _ ↦ ?_) measurableSet_Ioi
            dsimp only
            rw [inv_mul_eq_div]
          have hsc' : IntegrableOn (fun s : ℝ ↦
              ((Eset ε).indicator (fun v : ℝ ↦ v ^ (α - 1) / (1 - v)) (s / t)) •
                (t ^ (α + β - 2) • A t)) (Ioi 0) := hsc.smul_const _
          exact hsc'.congr_fun (fun s hs ↦ (hslice_eq s hs).symm) measurableSet_Ioi
        have hslice_n : ∫ s, ‖H (s, t)‖ ∂μ =
            (∫ v in Eset ε, v ^ (α - 1) / |1 - v|) * (t ^ (α + β - 1) * ‖A t‖) := by
          have hcongr : ∫ s, ‖H (s, t)‖ ∂μ =
              (∫ s in Ioi (0 : ℝ),
                (Eset ε).indicator (fun v : ℝ ↦ v ^ (α - 1) / |1 - v|) (s / t)) *
                (t ^ (α + β - 2) * ‖A t‖) := by
            rw [← integral_mul_const]
            refine setIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_
            rw [hslice_eq s hs, norm_smul, norm_smul,
              Real.norm_of_nonneg (Real.rpow_nonneg ht.le _)]
            by_cases hst : s / t ∈ Eset ε
            · simp only [indicator_of_mem hst, Real.norm_eq_abs, abs_div,
                abs_of_pos (Real.rpow_pos_of_pos (div_pos hs ht) _)]
            · simp [indicator_of_notMem hst]
          rw [hcongr]
          have hsub := integral_comp_mul_left_Ioi
            (fun v : ℝ ↦ (Eset ε).indicator (fun v : ℝ ↦ v ^ (α - 1) / |1 - v|) v) 0
            (inv_pos.mpr ht)
          rw [mul_zero, inv_inv, smul_eq_mul] at hsub
          have hsub' : ∫ s in Ioi (0 : ℝ),
              (Eset ε).indicator (fun v : ℝ ↦ v ^ (α - 1) / |1 - v|) (s / t) =
              t * ∫ v in Eset ε, v ^ (α - 1) / |1 - v| := by
            have heq : (fun s : ℝ ↦
                (Eset ε).indicator (fun v : ℝ ↦ v ^ (α - 1) / |1 - v|) (t⁻¹ * s)) =
                (fun s : ℝ ↦
                (Eset ε).indicator (fun v : ℝ ↦ v ^ (α - 1) / |1 - v|) (s / t)) := by
              ext s; rw [inv_mul_eq_div]
            rw [heq] at hsub
            rw [hsub, setIntegral_indicator (measurableSet_Ioo.union measurableSet_Ioi),
              inter_eq_right.mpr (union_subset Ioo_subset_Ioi_self
                (Ioi_subset_Ioi (inv_pos.mpr h1ε).le))]
          rw [hsub']
          have htpow : t * t ^ (α + β - 2) = t ^ (α + β - 1) := by
            rw [mul_comm, show α + β - 2 = (α + β - 1) - 1 by ring,
              Real.rpow_sub_one ht.ne', div_mul_cancel₀ _ ht.ne']
          linear_combination (∫ v in Eset ε, v ^ (α - 1) / |1 - v|) * ‖A t‖ * htpow
        have hslice_v : ∫ s, H (s, t) ∂μ = J ε α • (t ^ (α + β - 1) • A t) := by
          have hcongr : ∫ s, H (s, t) ∂μ =
              (∫ s in Ioi (0 : ℝ),
                (Eset ε).indicator (fun v : ℝ ↦ v ^ (α - 1) / (1 - v)) (s / t)) •
                (t ^ (α + β - 2) • A t) := by
            rw [← integral_smul_const (f := fun s : ℝ ↦
                (Eset ε).indicator (fun v : ℝ ↦ v ^ (α - 1) / (1 - v)) (s / t))
              (c := t ^ (α + β - 2) • A t)]
            exact setIntegral_congr_fun measurableSet_Ioi hslice_eq
          rw [hcongr]
          have hsub := integral_comp_mul_left_Ioi
            (fun v : ℝ ↦ (Eset ε).indicator (fun v : ℝ ↦ v ^ (α - 1) / (1 - v)) v) 0
            (inv_pos.mpr ht)
          rw [mul_zero, inv_inv, smul_eq_mul] at hsub
          have hsub' : ∫ s in Ioi (0 : ℝ),
              (Eset ε).indicator (fun v : ℝ ↦ v ^ (α - 1) / (1 - v)) (s / t) =
              t * J ε α := by
            have heq : (fun s : ℝ ↦
                (Eset ε).indicator (fun v : ℝ ↦ v ^ (α - 1) / (1 - v)) (t⁻¹ * s)) =
                (fun s : ℝ ↦
                (Eset ε).indicator (fun v : ℝ ↦ v ^ (α - 1) / (1 - v)) (s / t)) := by
              ext s; rw [inv_mul_eq_div]
            rw [heq] at hsub
            rw [hsub, setIntegral_indicator (measurableSet_Ioo.union measurableSet_Ioi),
              inter_eq_right.mpr (union_subset Ioo_subset_Ioi_self
                (Ioi_subset_Ioi (inv_pos.mpr h1ε).le)),
              setIntegral_union hE_disj measurableSet_Ioi
                (hE_signed.mono_set subset_union_left) (hE_signed.mono_set subset_union_right)]
          rw [hsub', smul_smul, smul_smul]
          congr 1
          have htpow : t * t ^ (α + β - 2) = t ^ (α + β - 1) := by
            rw [mul_comm, show α + β - 2 = (α + β - 1) - 1 by ring,
              Real.rpow_sub_one ht.ne', div_mul_cancel₀ _ ht.ne']
          linear_combination J ε α * htpow
        exact ⟨hslice_int, hslice_n, hslice_v⟩
      have hH_meas : AEStronglyMeasurable H (μ.prod μ) := by
        have hcont : ContinuousOn (fun y : ℝ × ℝ ↦
            (y.1 ^ (α - 1) * y.2 ^ β / (y.2 - y.1)) • A y.2)
            ((Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) ∩ {y : ℝ × ℝ | y.1 ≠ y.2}) := by
          intro y hy
          have hs : 0 < y.1 := hy.1.1
          have ht : 0 < y.2 := hy.1.2
          have hne : y.2 - y.1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hy.2)
          have h1 : ContinuousAt (fun z : ℝ × ℝ ↦ z.1 ^ (α - 1)) y :=
            (Real.continuousAt_rpow_const y.1 (α - 1) (Or.inl hs.ne')).comp continuousAt_fst
          have h2 : ContinuousAt (fun z : ℝ × ℝ ↦ z.2 ^ β) y :=
            (Real.continuousAt_rpow_const y.2 β (Or.inl ht.ne')).comp continuousAt_snd
          have h3 : ContinuousAt (fun z : ℝ × ℝ ↦ z.2 - z.1) y :=
            continuousAt_snd.sub continuousAt_fst
          have hA : ContinuousOn A (Ioi 0) :=
            ((ContinuousLinearMap.compL ℝ E E E).flip G).continuous.comp_continuousOn
              (continuousOn_posResolvent hG)
          have hA2 : ContinuousWithinAt (fun z : ℝ × ℝ ↦ A z.2)
              ((Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) ∩ {z : ℝ × ℝ | z.1 ≠ z.2}) y :=
            (hA y.2 ht).comp continuousWithinAt_snd (fun _ hz ↦ hz.1.2)
          exact (((h1.mul h2).div h3 hne).continuousWithinAt).smul hA2
        have hopen : MeasurableSet ((Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) ∩ D ε) :=
          (measurableSet_Ioi.prod measurableSet_Ioi).inter (hD_meas ε)
        have hsub : (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) ∩ D ε ⊆
            (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) ∩ {y : ℝ × ℝ | y.1 ≠ y.2} := by
          rintro y ⟨⟨hs, ht⟩, hyD⟩
          refine ⟨⟨hs, ht⟩, fun heq ↦ ?_⟩
          have h1 : y.1 / y.2 = 1 := by rw [heq, div_self ht.ne']
          rcases hyD with ⟨_, hlt⟩ | (hgt : (1 - ε)⁻¹ < y.1 / y.2)
          · linarith [h1, hlt, h1ε_lt1]
          · linarith [h1, hgt, hinv_gt1]
        have hm1 : AEStronglyMeasurable (fun y : ℝ × ℝ ↦
            (y.1 ^ (α - 1) * y.2 ^ β / (y.2 - y.1)) • A y.2)
            ((volume.prod volume).restrict ((Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) ∩ D ε)) :=
          (hcont.mono hsub).aestronglyMeasurable hopen
        rw [show μ.prod μ = (volume.prod volume).restrict (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) from
          Measure.prod_restrict _ _]
        rw [aestronglyMeasurable_indicator_iff (hD_meas ε),
          Measure.restrict_restrict (hD_meas ε), inter_comm]
        exact hm1
      have hH_int : Integrable H (μ.prod μ) := by
        rw [integrable_prod_iff' hH_meas]
        refine ⟨?_, ?_⟩
        · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          exact (hslice_norm t ht).1
        · have hint_rhs : Integrable
              (fun t : ℝ ↦ (∫ v in Eset ε, v ^ (α - 1) / |1 - v|) *
                (t ^ (α + β - 1) * ‖A t‖)) μ := by
            have hnorm_t : Integrable (fun t : ℝ ↦ t ^ (α + β - 1) * ‖A t‖) μ := by
              refine hαβ_int.norm.congr ?_
              filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
              rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg ht.le _)]
            exact hnorm_t.const_mul _
          refine hint_rhs.congr ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          exact (hslice_norm t ht).2.1.symm
      refine ⟨hH_int, ?_⟩
      rw [integral_prod_symm H hH_int]
      have hcongr : ∫ t, (∫ s, H (s, t) ∂μ) ∂μ =
          ∫ t, J ε α • (t ^ (α + β - 1) • A t) ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        exact (hslice_norm t ht).2.2
      rw [hcongr, integral_smul]
    obtain ⟨hF1_int, hF1_val⟩ := hF1_eval p q hp0 hp1 hq0 hpq1
    obtain ⟨hF2_swap_int, hF2_swap_val⟩ := hF1_eval q p hq0 hq1 hp0 (by linarith)
    -- `F2 x = F2_swap (Prod.swap x)` a.e. on `μ.prod μ`.
    let F2_swap : ℝ × ℝ → (E →L[ℝ] E) := fun x ↦
      (D ε).indicator (fun y : ℝ × ℝ ↦
        (y.1 ^ (q - 1) * y.2 ^ p / (y.2 - y.1)) • A y.2) x
    have hF2_comp : ∀ᵐ x : ℝ × ℝ ∂(μ.prod μ), F2 x = F2_swap (Prod.swap x) := by
      have hpos : ∀ᵐ x : ℝ × ℝ ∂(μ.prod μ), x.1 ∈ Ioi (0 : ℝ) ∧ x.2 ∈ Ioi (0 : ℝ) := by
        rw [show μ.prod μ = (volume.prod volume).restrict (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) from
          Measure.prod_restrict _ _]
        exact ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)
      filter_upwards [hpos] with x ⟨hs, ht⟩
      dsimp only [F2, F2_swap, Prod.swap]
      by_cases hx : x.1 / x.2 ∈ Eset ε
      · have hx' : x.2 / x.1 ∈ Eset ε := (hE_symm x.1 x.2 hs ht).mp hx
        simp [D, hx, hx']
      · have hx' : x.2 / x.1 ∉ Eset ε := fun h ↦ hx ((hE_symm x.1 x.2 hs ht).mpr h)
        simp [D, hx, hx']
    have hF2_int : Integrable F2 (μ.prod μ) :=
      (Integrable.swap hF2_swap_int).congr (hF2_comp.mono fun _ h ↦ h.symm)
    have hF2_val : ∫ x, F2 x ∂(μ.prod μ) =
        J ε q • ∫ s in Ioi (0 : ℝ), s ^ (p + q - 1) • A s := by
      rw [integral_congr_ae hF2_comp, integral_prod_swap F2_swap, hF2_swap_val]
      congr 1
      refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
      rw [add_comm q p]
    rw [integral_congr_ae hF_split, integral_add hF1_int hF2_int, hF1_val, hF2_val, ← add_smul]
  -- Pass to the limit `ε → 0⁺`.
  have hJ_lim : Tendsto (fun ε : ℝ ↦ (J ε p + J ε q) •
      ∫ s in Ioi (0 : ℝ), s ^ (p + q - 1) • A s) (𝓝[>] 0)
      (𝓝 ((Real.pi * Real.cot (Real.pi * p) + Real.pi * Real.cot (Real.pi * q)) •
        ∫ s in Ioi (0 : ℝ), s ^ (p + q - 1) • A s)) :=
    ((tendsto_pv_integral hp0 hp1).add (tendsto_pv_integral hq0 hq1)).smul_const _
  have hI_eq : ∫ x, F x ∂(μ.prod μ) =
      (Real.pi * Real.cot (Real.pi * p) + Real.pi * Real.cot (Real.pi * q)) •
        ∫ s in Ioi (0 : ℝ), s ^ (p + q - 1) • A s :=
    tendsto_nhds_unique hdom_conv (hJ_lim.congr' (hIε_eq.mono fun _ h ↦ h.symm))
  -- Combine prefactors using `sin(π p) sin(π q) (cot(π p) + cot(π q)) = sin(π(p + q))`.
  have hsin_p : Real.sin (Real.pi * p) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hp0) (by nlinarith [Real.pi_pos])).ne'
  have hsin_q : Real.sin (Real.pi * q) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hq0) (by nlinarith [Real.pi_pos])).ne'
  have htrig : (Real.sin (Real.pi * p) / Real.pi) * (Real.sin (Real.pi * q) / Real.pi) *
      (Real.pi * Real.cot (Real.pi * p) + Real.pi * Real.cot (Real.pi * q)) =
      Real.sin (Real.pi * (p + q)) / Real.pi := by
    rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, mul_add Real.pi p q, Real.sin_add]
    field_simp [Real.pi_ne_zero, hsin_p, hsin_q]
    ring
  rw [balakrishnanPosPow_def, balakrishnanPosPow_def, balakrishnanPosPow_def,
    smul_comp, comp_smul, smul_smul]
  change ((Real.sin (Real.pi * p) / Real.pi) * (Real.sin (Real.pi * q) / Real.pi)) •
      ((∫ s, fp s ∂μ).comp (∫ t, fq t ∂μ)) =
    (Real.sin (Real.pi * (p + q)) / Real.pi) • ∫ s in Ioi (0 : ℝ), s ^ (p + q - 1) • A s
  rw [hdouble, hI_eq, smul_smul, htrig]

/-- Stage 2 of the semigroup law: `G.balakrishnanPosPow p ∘ G.balakrishnanPosPow q = G` for
`0 < p, q < 1` with `p + q = 1`. -/
private theorem balakrishnanPosPow_comp_of_add_eq_one [CompleteSpace E] {G : E →L[ℝ] E} {κ p q : ℝ}
    (hG : G.IsPositiveType κ) (hp0 : 0 < p) (hq0 : 0 < q) (hpq : p + q = 1) :
    (G.balakrishnanPosPow p).comp (G.balakrishnanPosPow q) = G := by
  have hp1 : p < 1 := by linarith
  have hq1 : q < 1 := by linarith
  have hlim_lhs : Tendsto (fun q' : ℝ ↦ (G.balakrishnanPosPow p).comp (G.balakrishnanPosPow q'))
      (𝓝[<] q) (𝓝 ((G.balakrishnanPosPow p).comp (G.balakrishnanPosPow q))) := by
    have hcont_q : ContinuousAt (fun r : ℝ ↦ G.balakrishnanPosPow r) q :=
      (continuousOn_balakrishnanPosPow hG).continuousAt (Ioo_mem_nhds hq0 hq1)
    exact (ContinuousLinearMap.compL ℝ E E E
      (G.balakrishnanPosPow p)).continuous.continuousAt.tendsto.comp
      (hcont_q.tendsto.mono_left nhdsWithin_le_nhds)
  have hlim_rhs : Tendsto (fun q' : ℝ ↦ G.balakrishnanPosPow (p + q')) (𝓝[<] q) (𝓝 G) := by
    have hmap : Tendsto (fun q' : ℝ ↦ p + q') (𝓝[<] q) (𝓝[<] (1 : ℝ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have h : ContinuousAt (fun q' : ℝ ↦ p + q') q :=
          (continuous_const.add continuous_id).continuousAt
        have h' : Tendsto (fun q' : ℝ ↦ p + q') (𝓝 q) (𝓝 (1 : ℝ)) := by
          simpa [hpq] using h.tendsto
        exact h'.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with q' (hq' : q' < q)
        change p + q' < 1
        linarith
    exact (tendsto_balakrishnanPosPow_one hG).comp hmap
  have heq : ∀ᶠ q' in 𝓝[<] q,
      (G.balakrishnanPosPow p).comp (G.balakrishnanPosPow q') = G.balakrishnanPosPow (p + q') := by
    filter_upwards [Ioo_mem_nhdsLT hq0] with q' hq'
    exact balakrishnanPosPow_comp_of_add_lt_one hG hp0 hq'.1 (by linarith [hq'.2])
  exact tendsto_nhds_unique hlim_lhs (hlim_rhs.congr' (heq.mono fun _ h ↦ h.symm))

/-- Stage 3 of the semigroup law: for `0 < p, q < 1` with `1 < p + q`,
`G.balakrishnanPosPow p ∘ G.balakrishnanPosPow q = G.balakrishnanPosPow (p + q - 1) ∘ G`. -/
private theorem balakrishnanPosPow_comp_of_one_lt_add [CompleteSpace E] {G : E →L[ℝ] E}
    {κ p q : ℝ} (hG : G.IsPositiveType κ) (hp1 : p < 1) (hq0 : 0 < q)
    (hq1 : q < 1) (hpq : 1 < p + q) :
    (G.balakrishnanPosPow p).comp (G.balakrishnanPosPow q) =
      (G.balakrishnanPosPow (p + q - 1)).comp G := by
  set r : ℝ := p + q - 1
  have hr0 : 0 < r := sub_pos.mpr hpq
  have h1q0 : 0 < 1 - q := sub_pos.mpr hq1
  have hr1q : r + (1 - q) = p := by dsimp [r]; ring
  calc (G.balakrishnanPosPow p).comp (G.balakrishnanPosPow q)
      = ((G.balakrishnanPosPow r).comp (G.balakrishnanPosPow (1 - q))).comp
          (G.balakrishnanPosPow q) := by
        rw [balakrishnanPosPow_comp_of_add_lt_one hG hr0 h1q0 (by linarith), hr1q]
    _ = (G.balakrishnanPosPow r).comp
          ((G.balakrishnanPosPow (1 - q)).comp (G.balakrishnanPosPow q)) := comp_assoc _ _ _
    _ = (G.balakrishnanPosPow r).comp G := by
        rw [balakrishnanPosPow_comp_of_add_eq_one hG h1q0 hq0 (sub_add_cancel 1 q)]

/-- Decompose `G.posTypePow p` into its fractional and integer parts for `p ≥ 0`. -/
private theorem posTypePow_eq_frac_comp_pow (G : E →L[ℝ] E) {p : ℝ} (hp : 0 ≤ p) :
    G.posTypePow p = (G.posTypePow (p - (⌊p⌋₊ : ℝ))).comp (G ^ ⌊p⌋₊) := by
  rw [posTypePow_def, ite_eq_right (not_lt.mpr hp)]
  split_ifs with hfl
  · rw [← hfl, sub_self, posTypePow_zero, id_comp]
  · have hα0 : 0 < p - (⌊p⌋₊ : ℝ) :=
      sub_pos.mpr (lt_of_le_of_ne (Nat.floor_le hp) (Ne.symm hfl))
    have hα1 : p - (⌊p⌋₊ : ℝ) < 1 := sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one p)
    rw [posTypePow_eq_balakrishnanPosPow G hα0 hα1]

/-- **Semigroup law** for Balakrishnan fractional powers: for all `p, q ≥ 0`,
`(G.posTypePow p).comp (G.posTypePow q) = G.posTypePow (p + q)`. -/
theorem posTypePow_comp_posTypePow [CompleteSpace E] {G : E →L[ℝ] E} {κ p q : ℝ}
    (hG : G.IsPositiveType κ) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    (G.posTypePow p).comp (G.posTypePow q) = G.posTypePow (p + q) := by
  set m : ℕ := ⌊p⌋₊
  set n : ℕ := ⌊q⌋₊
  set α : ℝ := p - (m : ℝ)
  set β : ℝ := q - (n : ℝ)
  have hα_nn : 0 ≤ α := sub_nonneg.mpr (Nat.floor_le hp)
  have hα_lt1 : α < 1 := sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one p)
  have hβ_nn : 0 ≤ β := sub_nonneg.mpr (Nat.floor_le hq)
  have hβ_lt1 : β < 1 := sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one q)
  have hp_eq : p = α + (m : ℝ) := (sub_add_cancel p (m : ℝ)).symm
  have hq_eq : q = β + (n : ℝ) := (sub_add_cancel q (n : ℝ)).symm
  have hcomm_mn : (G ^ m).comp (G.posTypePow β) = (G.posTypePow β).comp (G ^ m) := by
    have hGm : (G ^ m).comp G = G.comp (G ^ m) := by
      change G ^ m * G = G * G ^ m
      rw [← pow_succ, ← pow_succ']
    exact posTypePow_comm_of_comm hG hGm β
  have hpow_add : (G ^ m).comp (G ^ n) = G ^ (m + n) := by
    change G ^ m * G ^ n = G ^ (m + n); exact (pow_add G m n).symm
  have hfactor : (G.posTypePow p).comp (G.posTypePow q) =
      ((G.posTypePow α).comp (G.posTypePow β)).comp (G ^ (m + n)) := by
    rw [posTypePow_eq_frac_comp_pow G hp, posTypePow_eq_frac_comp_pow G hq]
    calc ((G.posTypePow α).comp (G ^ m)).comp ((G.posTypePow β).comp (G ^ n))
        = (G.posTypePow α).comp (((G ^ m).comp (G.posTypePow β)).comp (G ^ n)) := by
          simp only [comp_assoc]
      _ = (G.posTypePow α).comp (((G.posTypePow β).comp (G ^ m)).comp (G ^ n)) := by rw [hcomm_mn]
      _ = ((G.posTypePow α).comp (G.posTypePow β)).comp ((G ^ m).comp (G ^ n)) := by
          simp only [comp_assoc]
      _ = ((G.posTypePow α).comp (G.posTypePow β)).comp (G ^ (m + n)) := by rw [hpow_add]
  rw [hfactor]
  -- Case split on `α + β < 1`, `α + β = 1`, `1 < α + β`.
  have hpq_eq : p + q = (α + β) + ((m + n : ℕ) : ℝ) := by
    push_cast; linarith
  rcases lt_trichotomy (α + β) 1 with hlt | heq | hgt
  · have hfl : ⌊p + q⌋₊ = m + n := by
      rw [hpq_eq, Nat.floor_add_natCast (add_nonneg hα_nn hβ_nn),
        Nat.floor_eq_zero.mpr hlt, zero_add]
    rw [posTypePow_eq_frac_comp_pow G (add_nonneg hp hq), hfl,
      show p + q - ((m + n : ℕ) : ℝ) = α + β by linarith]
    congr 1
    rcases eq_or_lt_of_le hα_nn with hα0 | hα0
    · rw [← hα0, zero_add, posTypePow_zero, id_comp]
    rcases eq_or_lt_of_le hβ_nn with hβ0 | hβ0
    · rw [← hβ0, add_zero, posTypePow_zero, comp_id]
    rw [posTypePow_eq_balakrishnanPosPow G hα0 hα_lt1,
      posTypePow_eq_balakrishnanPosPow G hβ0 hβ_lt1,
      posTypePow_eq_balakrishnanPosPow G (add_pos hα0 hβ0) hlt]
    exact balakrishnanPosPow_comp_of_add_lt_one hG hα0 hβ0 hlt
  · have hα0 : 0 < α := by linarith
    have hβ0 : 0 < β := by linarith
    have hpq_nat : p + q = ((m + n + 1 : ℕ) : ℝ) := by push_cast; linarith
    rw [posTypePow_eq_balakrishnanPosPow G hα0 hα_lt1,
      posTypePow_eq_balakrishnanPosPow G hβ0 hβ_lt1,
      balakrishnanPosPow_comp_of_add_eq_one hG hα0 hβ0 heq, hpq_nat, posTypePow_natCast]
    change G * G ^ (m + n) = G ^ (m + n + 1)
    rw [← pow_succ']
  · have hα0 : 0 < α := by linarith
    have hβ0 : 0 < β := by linarith
    have hr0 : 0 < α + β - 1 := sub_pos.mpr hgt
    have hr1 : α + β - 1 < 1 := by linarith
    have hfl : ⌊p + q⌋₊ = m + n + 1 := by
      have hpq' : p + q = (α + β - 1) + ((m + n + 1 : ℕ) : ℝ) := by push_cast; linarith
      rw [hpq', Nat.floor_add_natCast hr0.le, Nat.floor_eq_zero.mpr hr1, zero_add]
    rw [posTypePow_eq_balakrishnanPosPow G hα0 hα_lt1,
      posTypePow_eq_balakrishnanPosPow G hβ0 hβ_lt1,
      balakrishnanPosPow_comp_of_one_lt_add hG hα_lt1 hβ0 hβ_lt1 hgt,
      posTypePow_eq_frac_comp_pow G (add_nonneg hp hq), hfl,
      show p + q - ((m + n + 1 : ℕ) : ℝ) = α + β - 1 by push_cast; linarith,
      posTypePow_eq_balakrishnanPosPow G hr0 hr1, comp_assoc]
    congr 1
    change G * G ^ (m + n) = G ^ (m + n + 1)
    rw [← pow_succ']

end SemigroupLaw

end ContinuousLinearMap
