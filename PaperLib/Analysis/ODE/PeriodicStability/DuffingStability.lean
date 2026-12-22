module

public import PaperLib.Analysis.ODE.PeriodicStability.AntiMaximum
public import PaperLib.Analysis.ODE.PeriodicStability.PoincareStability

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Calculus.PeriodicDeriv
import TauCeti.Analysis.ODE.Gronwall
import TauCeti.LinearAlgebra.Matrix.Charpoly.FinTwo

/-!
# Existence and Stability of Periodic Solutions for Damped Duffing Equations

Nonlinear damped Duffing periodic-orbit existence and stability theorem of Torres (2004) and
Njoku--Omari (2003) on top of the damped Hill anti-maximum principle, damped Hill disconjugacy,
and planar Poincaré orbital stability, proved under standard Lean axioms:

* `ODE.exists_extremal_periodic_sols_of_duffingTorres`: minimal and maximal `2π`-periodic `C²`
  solutions `uMin ≤ uMax` inside `(β, α)` with non-strict Schur--Cohn monodromy bounds.
* `ODE.isNonautAsymptoticallyStableOn_duffing_of_schurCohn`: strict Schur--Cohn monodromy
  implies local asymptotic stability on `Set.Ici t₀` for every `t₀ : ℝ`.
* `ODE.exists_asymptoticallyStable_periodic_sol_of_duffingTorres`: existence and local asymptotic
  stability under non-degeneracy `(1 - M).det ≠ 0` or `0 ≤ ∂_x g(t, u(t))` with
  `ODE.IsPosPeriodicAE (2 * π)`.
* `ODE.witness_duffingTorres_nonaut`: concrete non-autonomous witness
  `x'' + x' + (1 / 4) x + (1 / 8) cos t = 0` on `[-1, 1]`.

## Main declarations

* `ODE.exists_extremal_periodic_sols_of_duffingTorres`
* `ODE.isNonautAsymptoticallyStableOn_duffing_of_schurCohn`
* `ODE.exists_asymptoticallyStable_periodic_sol_of_duffingTorres`
* `ODE.witness_duffingTorres_nonaut`

## References

* Ivan Polekhin, *Asymptotically Stable Non-Falling Solutions of the Kapitza-Whitney Pendulum*,
  arXiv:2205.12057 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter Function intervalIntegral Matrix MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Matrix.Norms.Operator NNReal

namespace ODE

section DuffingHelpers

private lemma periodic_shift_mem_Icc {T : ℝ} (hT : 0 < T) (t₀ t : ℝ) :
    ∃ k : ℤ, t - (k : ℝ) * T ∈ Icc t₀ (t₀ + T) := by
  refine ⟨⌊(t - t₀) / T⌋, ?_, ?_⟩
  · have h := Int.floor_le ((t - t₀) / T); rw [le_div_iff₀ hT] at h; linarith
  · have h := Int.lt_floor_add_one ((t - t₀) / T); rw [div_lt_iff₀ hT] at h; linarith

private lemma periodic_sub_int_mul {T : ℝ} {f : ℝ → ℝ} (hf : Function.Periodic f T) (k : ℤ)
    (t : ℝ) : f (t - (k : ℝ) * T) = f t := by
  have hp := hf.int_mul k (t - (k : ℝ) * T)
  rw [sub_add_cancel] at hp
  exact hp.symm

private lemma contDiff_one_deriv_of_two {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u) :
    ContDiff ℝ 1 (deriv u) :=
  (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1 + 1) u from hu)).2.2

private lemma contDiff_two_of_deriv {u du d2u : ℝ → ℝ} (hd1 : ∀ t, HasDerivAt u (du t) t)
    (hd2 : ∀ t, HasDerivAt du (d2u t) t) (hc : Continuous d2u) : ContDiff ℝ 2 u := by
  have hdu_c1 : ContDiff ℝ 1 du := contDiff_one_iff_deriv.mpr
    ⟨fun t ↦ (hd2 t).differentiableAt,
      by rw [show deriv du = d2u from funext fun t ↦ (hd2 t).deriv]; exact hc⟩
  exact (contDiff_succ_iff_deriv (n := 1)).mpr ⟨fun t ↦ (hd1 t).differentiableAt,
    fun h ↦ by simp at h, (show deriv u = du from funext fun t ↦ (hd1 t).deriv) ▸ hdu_c1⟩

private lemma deriv_x_eq_fderiv_uncurry {g : ℝ → ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hg : ContDiffOn ℝ 1 (Function.uncurry g) (univ ×ˢ U)) {t x : ℝ} (hx : x ∈ U) :
    HasDerivAt (fun y ↦ g t y) (fderiv ℝ (Function.uncurry g) (t, x) (0, 1)) x := by
  have hmem : (t, x) ∈ (univ : Set ℝ) ×ˢ U := ⟨trivial, hx⟩
  have hd : DifferentiableAt ℝ (Function.uncurry g) (t, x) :=
    (hg.contDiffAt ((isOpen_univ.prod hU).mem_nhds hmem)).differentiableAt one_ne_zero
  exact ((hd.hasFDerivAt.comp x (hasFDerivAt_prodMk_right t x)).hasDerivAt).congr_deriv (by simp)

private lemma continuousOn_fderiv_x_uncurry {g : ℝ → ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hg : ContDiffOn ℝ 1 (Function.uncurry g) (univ ×ˢ U)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry g) p (0, 1)) (univ ×ˢ U) := by
  have hopen : IsOpen ((univ : Set ℝ) ×ˢ U) := isOpen_univ.prod hU
  have h1 := (hg.continuousOn_iteratedFDerivWithin (m := 1) le_rfl
    hopen.uniqueDiffOn).congr fun p hp ↦ (iteratedFDerivWithin_of_isOpen 1 hopen hp).symm
  have hfun : (fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry g) p) =
      (continuousMultilinearCurryFin1 ℝ (ℝ × ℝ) ℝ) ∘
        (fun p : ℝ × ℝ ↦ iteratedFDeriv ℝ 1 (Function.uncurry g) p) := by
    funext p; refine ContinuousLinearMap.ext fun v ↦ ?_
    simp [continuousMultilinearCurryFin1_apply]
  have hc : ContinuousOn (fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry g) p) (univ ×ˢ U) := by
    rw [hfun]
    exact (continuousMultilinearCurryFin1 ℝ (ℝ × ℝ) ℝ).continuous.comp_continuousOn h1
  exact (ContinuousLinearMap.apply ℝ ℝ ((0, 1) : ℝ × ℝ)).continuous.comp_continuousOn hc

private lemma continuous_deriv_g_comp {g : ℝ → ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hg_c1 : ContDiffOn ℝ 1 (Function.uncurry g) (univ ×ˢ U)) {u : ℝ → ℝ}
    (hu_cont : Continuous u) (hu_U : ∀ t, u t ∈ U) :
    Continuous (fun t ↦ deriv (fun y ↦ g t y) (u t)) :=
  ((continuousOn_fderiv_x_uncurry hU hg_c1).comp_continuous (continuous_id.prodMk hu_cont)
    fun t ↦ ⟨trivial, hu_U t⟩).congr fun t ↦
      (deriv_x_eq_fderiv_uncurry (g := g) (t := t) hU hg_c1 (hu_U t)).deriv.symm

private lemma continuous_sup_Icc_of_continuousOn {β α : ℝ} (hβα : β < α) {U : Set ℝ}
    (hIccU : Icc β α ⊆ U) {G : ℝ × ℝ → ℝ} (hG : ContinuousOn G (univ ×ˢ U))
    (hG_per : ∀ t, ∀ x ∈ Icc β α, G (t + 2 * Real.pi, x) = G (t, x)) :
    Continuous (fun t ↦ sSup ((fun x ↦ G (t, x)) '' Icc β α)) := by
  let b : ℝ → ℝ := fun t ↦ sSup ((fun x ↦ G (t, x)) '' Icc β α)
  have hne_Icc : (Icc β α).Nonempty := nonempty_Icc.mpr hβα.le
  have hb_per : Function.Periodic b (2 * Real.pi) := fun t ↦ by
    dsimp [b]; rw [image_congr fun x hx ↦ hG_per t x hx]
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  let K : Set (ℝ × ℝ) := Icc (-1) (2 * Real.pi + 1) ×ˢ Icc β α
  have hK_cpt : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hK_sub : K ⊆ univ ×ˢ U := fun p hp ↦ ⟨trivial, hIccU hp.2⟩
  have huc := hK_cpt.uniformContinuousOn_of_continuous (hG.mono hK_sub)
  rw [Metric.uniformContinuousOn_iff] at huc
  rw [continuous_iff_continuousAt]
  intro t
  obtain ⟨k, hk⟩ := periodic_shift_mem_Icc h2pi 0 t
  rw [zero_add] at hk
  let t₀ : ℝ := t - (k : ℝ) * (2 * Real.pi)
  have hb_shift : ∀ s : ℝ, b s = b (s - (k : ℝ) * (2 * Real.pi)) := fun s ↦
    (periodic_sub_int_mul hb_per k s).symm
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨δ, hδ, hδ_uc⟩ := huc (ε / 2) (half_pos hε)
  refine ⟨min δ (1 / 2), lt_min hδ (by norm_num), fun s hs ↦ ?_⟩
  change |b s - b t| < ε
  rw [hb_shift s, hb_shift t]
  have ht₀_mem : t₀ ∈ Icc (-1) (2 * Real.pi + 1) := ⟨by linarith [hk.1], by linarith [hk.2]⟩
  have hs₀_dist : dist (s - (k : ℝ) * (2 * Real.pi)) t₀ < min δ (1 / 2) := by
    rw [Real.dist_eq] at hs ⊢
    simpa [t₀, sub_sub_sub_cancel_right] using hs
  have hs₀_mem : s - (k : ℝ) * (2 * Real.pi) ∈ Icc (-1) (2 * Real.pi + 1) := by
    rw [Real.dist_eq, abs_lt] at hs₀_dist
    exact ⟨by linarith [hk.1, hs₀_dist.1, min_le_right δ (1 / 2)],
      by linarith [hk.2, hs₀_dist.2, min_le_right δ (1 / 2)]⟩
  have hdiff : ∀ x ∈ Icc β α,
      |G (s - (k : ℝ) * (2 * Real.pi), x) - G (t₀, x)| < ε / 2 := fun x hx ↦ by
    have hpd : dist (s - (k : ℝ) * (2 * Real.pi), x) (t₀, x) < δ := by
      rw [Prod.dist_eq, dist_self]
      exact max_lt (hs₀_dist.trans_le (min_le_left _ _)) hδ
    exact hδ_uc _ ⟨hs₀_mem, hx⟩ _ ⟨ht₀_mem, hx⟩ hpd
  have hBdd_t : BddAbove ((fun x ↦ G (t₀, x)) '' Icc β α) :=
    isCompact_Icc.bddAbove_image (hG.comp (continuous_const.prodMk continuous_id).continuousOn
      fun x hx ↦ ⟨trivial, hIccU hx⟩)
  have hBdd_s : BddAbove ((fun x ↦ G (s - (k : ℝ) * (2 * Real.pi), x)) '' Icc β α) :=
    isCompact_Icc.bddAbove_image (hG.comp (continuous_const.prodMk continuous_id).continuousOn
      fun x hx ↦ ⟨trivial, hIccU hx⟩)
  have h1 : b (s - (k : ℝ) * (2 * Real.pi)) ≤ b t₀ + ε / 2 := by
    refine csSup_le (hne_Icc.image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    linarith [(abs_lt.mp (hdiff x hx)).2, le_csSup hBdd_t ⟨x, hx, rfl⟩]
  have h2 : b t₀ ≤ b (s - (k : ℝ) * (2 * Real.pi)) + ε / 2 := by
    refine csSup_le (hne_Icc.image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    linarith [(abs_lt.mp (hdiff x hx)).1, le_csSup hBdd_s ⟨x, hx, rfl⟩]
  rw [abs_lt]; exact ⟨by linarith, by linarith⟩

private lemma periodic_deriv_le_of_damped_bound {c M : ℝ} (hc : 0 < c) {v : ℝ → ℝ}
    (hv_c2 : ContDiff ℝ 2 v) (hv_per : Function.Periodic v (2 * Real.pi))
    (hM : ∀ t, |deriv (deriv v) t + c * deriv v t| ≤ M) :
    ∀ t, |deriv v t| ≤ 2 * Real.pi * Real.exp (2 * Real.pi * c) * M := by
  have hv_c1 : ContDiff ℝ 1 v := hv_c2.of_le (by norm_num)
  have hv'_c1 : ContDiff ℝ 1 (deriv v) := contDiff_one_deriv_of_two hv_c2
  have hv'_cont : Continuous (deriv v) := hv'_c1.continuous
  have hv'_per : Function.Periodic (deriv v) (2 * Real.pi) := hv_per.deriv
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  obtain ⟨t₀, _, ht₀_deriv⟩ := exists_hasDerivAt_eq_zero h2pi hv_c1.continuous.continuousOn
    (by simpa only [zero_add] using (hv_per 0).symm)
    fun s _ ↦ (hv_c1.differentiable one_ne_zero s).hasDerivAt
  have hv'_t0' : deriv v t₀ = 0 := ht₀_deriv
  have hbound_Icc : ∀ t ∈ Icc t₀ (t₀ + 2 * Real.pi),
      |deriv v t| ≤ 2 * Real.pi * Real.exp (2 * Real.pi * c) * M := fun t ht ↦ by
    let w : ℝ → ℝ := fun s ↦ Real.exp (c * s) * deriv v s
    have hw_deriv : ∀ s, HasDerivAt w
        (Real.exp (c * s) * (deriv (deriv v) s + c * deriv v s)) s := fun s ↦ by
      have hexp : HasDerivAt (fun r ↦ Real.exp (c * r)) (c * Real.exp (c * s)) s :=
        (((hasDerivAt_id' s).const_mul c).exp).congr_deriv (by ring)
      exact (hexp.mul (hv'_c1.differentiable one_ne_zero s).hasDerivAt).congr_deriv (by ring)
    have hftc : ∫ s in t₀..t, Real.exp (c * s) * (deriv (deriv v) s + c * deriv v s) =
        w t - w t₀ := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hw_deriv s) ?_
      exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        ((hv'_c1.continuous_deriv le_rfl).add
          (continuous_const.mul hv'_cont))).intervalIntegrable t₀ t
    have hwt₀ : w t₀ = 0 := by simp [w, hv'_t0']
    rw [hwt₀, sub_zero] at hftc
    have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun s ↦ Real.exp (c * s) * (deriv (deriv v) s + c * deriv v s))
      (C := Real.exp (c * t) * Real.exp (2 * Real.pi * c) * M) (a := t₀) (b := t) fun s hs ↦ by
        rw [uIoc_of_le ht.1] at hs
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        have hexp_le : Real.exp (c * s) ≤ Real.exp (c * t) * Real.exp (2 * Real.pi * c) := by
          rw [← Real.exp_add]
          exact Real.exp_le_exp.mpr (by nlinarith [hs.1.le, hs.2, ht.2, hc.le])
        exact mul_le_mul hexp_le (hM s) (abs_nonneg _) (by positivity)
    rw [hftc, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht.1)] at hnorm
    have hwt : |w t| = Real.exp (c * t) * |deriv v t| := by
      dsimp [w]; rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    rw [hwt] at hnorm
    have hle1 : Real.exp (c * t) * |deriv v t| ≤
        Real.exp (c * t) * (2 * Real.pi * Real.exp (2 * Real.pi * c) * M) :=
      calc Real.exp (c * t) * |deriv v t|
          ≤ Real.exp (c * t) * Real.exp (2 * Real.pi * c) * M * (t - t₀) := hnorm
        _ ≤ Real.exp (c * t) * Real.exp (2 * Real.pi * c) * M * (2 * Real.pi) :=
            mul_le_mul_of_nonneg_left (by linarith [ht.2]) (by positivity)
        _ = Real.exp (c * t) * (2 * Real.pi * Real.exp (2 * Real.pi * c) * M) := by ring
    exact le_of_mul_le_mul_left hle1 (Real.exp_pos _)
  intro t
  obtain ⟨k, hk⟩ := periodic_shift_mem_Icc h2pi t₀ t
  rw [← periodic_sub_int_mul hv'_per k t]
  exact hbound_Icc _ hk

end DuffingHelpers

section DuffingExistenceAndStability

private noncomputable def dampedTorresGreenOp {k : ℝ≥0∞} {c : ℝ} (hc : 0 < c) {m : ℝ → ℝ}
    (hm_cont : Continuous m) (hm_per : Function.Periodic m (2 * Real.pi))
    (hm_pos : ∀ t, 0 < m t) (hm_mem : MemDampedTorresSet k c m) (h : ℝ → ℝ) : ℝ → ℝ := by
  classical
  exact if hh : Continuous h ∧ Function.Periodic h (2 * Real.pi) then
    Classical.choose (existsUnique_periodic_sol_and_pos_of_dampedTorres hc hm_cont hm_per hm_pos
      hm_mem hh.1 hh.2).1
  else 0

private lemma dampedTorresGreenOp_spec {k : ℝ≥0∞} {c : ℝ} (hc : 0 < c) {m : ℝ → ℝ}
    (hm_cont : Continuous m) (hm_per : Function.Periodic m (2 * Real.pi))
    (hm_pos : ∀ t, 0 < m t) (hm_mem : MemDampedTorresSet k c m) {h : ℝ → ℝ}
    (hh_cont : Continuous h) (hh_per : Function.Periodic h (2 * Real.pi)) :
    let v := dampedTorresGreenOp hc hm_cont hm_per hm_pos hm_mem h
    ContDiff ℝ 2 v ∧ Function.Periodic v (2 * Real.pi) ∧
      ∀ t, deriv (deriv v) t + c * deriv v t + m t * v t = h t := by
  classical
  intro v; dsimp only [v, dampedTorresGreenOp]
  split_ifs with hcond
  · exact (Classical.choose_spec (existsUnique_periodic_sol_and_pos_of_dampedTorres hc hm_cont
      hm_per hm_pos hm_mem hh_cont hh_per).1).1
  · exact absurd ⟨hh_cont, hh_per⟩ hcond

private lemma dampedTorresGreenOp_unique {k : ℝ≥0∞} {c : ℝ} (hc : 0 < c) {m : ℝ → ℝ}
    (hm_cont : Continuous m) (hm_per : Function.Periodic m (2 * Real.pi))
    (hm_pos : ∀ t, 0 < m t) (hm_mem : MemDampedTorresSet k c m) {h u : ℝ → ℝ}
    (hh_cont : Continuous h) (hh_per : Function.Periodic h (2 * Real.pi))
    (hu_c2 : ContDiff ℝ 2 u) (hu_per : Function.Periodic u (2 * Real.pi))
    (hu_eq : ∀ t, deriv (deriv u) t + c * deriv u t + m t * u t = h t) :
    u = dampedTorresGreenOp hc hm_cont hm_per hm_pos hm_mem h := by
  have hu := existsUnique_periodic_sol_and_pos_of_dampedTorres hc hm_cont hm_per hm_pos hm_mem
    hh_cont hh_per
  have hv := dampedTorresGreenOp_spec hc hm_cont hm_per hm_pos hm_mem hh_cont hh_per
  exact hu.1.unique ⟨hu_c2, hu_per, hu_eq⟩ hv

private lemma dampedTorresGreenOp_lt_of_lt {k : ℝ≥0∞} {c : ℝ} (hc : 0 < c) {m : ℝ → ℝ}
    (hm_cont : Continuous m) (hm_per : Function.Periodic m (2 * Real.pi))
    (hm_pos : ∀ t, 0 < m t) (hm_mem : MemDampedTorresSet k c m) {h₁ h₂ : ℝ → ℝ}
    (hh₁_cont : Continuous h₁) (hh₁_per : Function.Periodic h₁ (2 * Real.pi))
    (hh₂_cont : Continuous h₂) (hh₂_per : Function.Periodic h₂ (2 * Real.pi))
    (hle : ∀ t, h₁ t ≤ h₂ t) (hlt : ∃ t, h₁ t < h₂ t) :
    ∀ t, dampedTorresGreenOp hc hm_cont hm_per hm_pos hm_mem h₁ t <
      dampedTorresGreenOp hc hm_cont hm_per hm_pos hm_mem h₂ t := by
  let v₁ := dampedTorresGreenOp hc hm_cont hm_per hm_pos hm_mem h₁
  let v₂ := dampedTorresGreenOp hc hm_cont hm_per hm_pos hm_mem h₂
  have hv₁ := dampedTorresGreenOp_spec hc hm_cont hm_per hm_pos hm_mem hh₁_cont hh₁_per
  have hv₂ := dampedTorresGreenOp_spec hc hm_cont hm_per hm_pos hm_mem hh₂_cont hh₂_per
  let d : ℝ → ℝ := v₂ - v₁
  have hd_c2 : ContDiff ℝ 2 d := hv₂.1.sub hv₁.1
  have hd_per : Function.Periodic d (2 * Real.pi) := hv₂.2.1.sub hv₁.2.1
  have hd_eq : ∀ t, deriv (deriv d) t + c * deriv d t + m t * d t = h₂ t - h₁ t := fun t ↦ by
    have h1 : deriv d = deriv v₂ - deriv v₁ := funext fun s ↦
      deriv_sub (hv₂.1.differentiable (by norm_num) s) (hv₁.1.differentiable (by norm_num) s)
    have h2 : deriv (deriv d) t = deriv (deriv v₂) t - deriv (deriv v₁) t := by
      rw [h1]
      exact deriv_sub ((contDiff_one_deriv_of_two hv₂.1).differentiable one_ne_zero t)
        ((contDiff_one_deriv_of_two hv₁.1).differentiable one_ne_zero t)
    rw [h2, h1]; simp only [Pi.sub_apply, d]; linarith [hv₁.2.2 t, hv₂.2.2 t]
  have hpos := (existsUnique_periodic_sol_and_pos_of_dampedTorres hc hm_cont hm_per hm_pos hm_mem
    (hh₂_cont.sub hh₁_cont) (hh₂_per.sub hh₁_per)).2 (fun t ↦ sub_nonneg.mpr (hle t))
    (let ⟨t, ht⟩ := hlt; ⟨t, sub_pos.mpr ht⟩) d hd_c2 hd_per hd_eq
  exact fun t ↦ sub_pos.mp (hpos t)

private lemma exists_minimal_periodic_sol_of_duffingTorres {k : ℝ≥0∞} {c α β : ℝ} (hc : 0 < c)
    (hβα : β < α) {U : Set ℝ} (hU : IsOpen U) (hIccU : Icc β α ⊆ U) {g : ℝ → ℝ → ℝ}
    (hg_c1 : ContDiffOn ℝ 1 (Function.uncurry g) (univ ×ˢ U))
    (hg_per : ∀ t x, g (t + 2 * Real.pi) x = g t x)
    (hg_alpha : ∀ t, 0 < g t α) (hg_beta : ∀ t, g t β < 0)
    {m : ℝ → ℝ} (hm_cont : Continuous m) (hm_per : Function.Periodic m (2 * Real.pi))
    (hm_pos : ∀ t, 0 < m t) (hm_mem : MemDampedTorresSet k c m)
    (hm_gt : ∀ t, ∀ x ∈ Icc β α, fderiv ℝ (Function.uncurry g) (t, x) (0, 1) < m t) :
    ∃ uMin : ℝ → ℝ, ContDiff ℝ 2 uMin ∧ Function.Periodic uMin (2 * Real.pi) ∧
      (∀ t, uMin t ∈ Ioo β α) ∧
      (∀ t, deriv (deriv uMin) t + c * deriv uMin t + g t (uMin t) = 0) ∧
      (∀ u : ℝ → ℝ, ContDiff ℝ 2 u → Function.Periodic u (2 * Real.pi) →
        (∀ t, u t ∈ Icc β α) →
        (∀ t, deriv (deriv u) t + c * deriv u t + g t (u t) = 0) →
        ∀ t, uMin t ≤ u t) ∧
      (∀ w : ℝ → ℝ, Continuous w → Function.Periodic w (2 * Real.pi) →
        (∀ t, w t ∈ Icc β α) →
        (∀ t, dampedTorresGreenOp hc hm_cont hm_per hm_pos hm_mem
          (fun s ↦ m s * w s - g s (w s)) t ≤ w t) →
        ∀ t, uMin t ≤ w t) := by
  let gx : ℝ → ℝ → ℝ := fun t x ↦ fderiv ℝ (Function.uncurry g) (t, x) (0, 1)
  let hfn : (ℝ → ℝ) → (ℝ → ℝ) := fun u t ↦ m t * u t - g t (u t)
  let T : (ℝ → ℝ) → (ℝ → ℝ) := fun u ↦
    dampedTorresGreenOp hc hm_cont hm_per hm_pos hm_mem (hfn u)
  have hhfn_props : ∀ {u : ℝ → ℝ}, Continuous u → Function.Periodic u (2 * Real.pi) →
      (∀ t, u t ∈ Icc β α) → Continuous (hfn u) ∧ Function.Periodic (hfn u) (2 * Real.pi) := by
    intro u hu_cont hu_per hu_mem
    have hg_cont : Continuous (fun t ↦ g t (u t)) :=
      hg_c1.continuousOn.comp_continuous (continuous_id.prodMk hu_cont)
        fun t ↦ ⟨trivial, hIccU (hu_mem t)⟩
    refine ⟨(hm_cont.mul hu_cont).sub hg_cont, fun t ↦ ?_⟩
    dsimp [hfn]; rw [hm_per t, hu_per t, hg_per t]
  have hT_props : ∀ {u : ℝ → ℝ}, Continuous u → Function.Periodic u (2 * Real.pi) →
      (∀ t, u t ∈ Icc β α) →
      ContDiff ℝ 2 (T u) ∧ Function.Periodic (T u) (2 * Real.pi) ∧
      ∀ t, deriv (deriv (T u)) t + c * deriv (T u) t + m t * T u t = m t * u t - g t (u t) := by
    intro u hu_cont hu_per hu_mem
    obtain ⟨hc1, hp1⟩ := hhfn_props hu_cont hu_per hu_mem
    exact dampedTorresGreenOp_spec hc hm_cont hm_per hm_pos hm_mem hc1 hp1
  have hfn_mono : ∀ t, ∀ x y : ℝ, x ∈ Icc β α → y ∈ Icc β α → x ≤ y →
      m t * x - g t x ≤ m t * y - g t y ∧
        (x < y → m t * x - g t x < m t * y - g t y) := by
    intro t x y hx hy hxy
    let φ : ℝ → ℝ := fun z ↦ m t * z - g t z
    have hφ_deriv : ∀ z ∈ Icc x y, HasDerivAt φ (m t - gx t z) z := fun z hz ↦ by
      have hzU : z ∈ U := hIccU ⟨hx.1.trans hz.1, hz.2.trans hy.2⟩
      exact (((hasDerivAt_id' z).const_mul (m t)).fun_sub
        (deriv_x_eq_fderiv_uncurry (g := g) (t := t) hU hg_c1 hzU)).congr_deriv (by ring)
    have hφ_pos : ∀ z ∈ Icc x y, 0 < m t - gx t z := fun z hz ↦
      sub_pos.mpr (hm_gt t z ⟨hx.1.trans hz.1, hz.2.trans hy.2⟩)
    rcases hxy.eq_or_lt with rfl | hlt
    · exact ⟨le_rfl, fun h ↦ absurd h (lt_irrefl _)⟩
    · obtain ⟨ξ, hξ, hmv⟩ := exists_hasDerivAt_eq_slope φ (m t - gx t ·) hlt
        (fun z hz ↦ (hφ_deriv z hz).continuousAt.continuousWithinAt)
        fun z hz ↦ hφ_deriv z (Ioo_subset_Icc_self hz)
      have hpos : 0 < φ y - φ x := by
        rw [eq_div_iff (sub_pos.mpr hlt).ne'] at hmv
        nlinarith [hφ_pos ξ (Ioo_subset_Icc_self hξ), sub_pos.mpr hlt]
      exact ⟨by linarith, fun _ ↦ by linarith⟩
  have hT_mono : ∀ {u₁ u₂ : ℝ → ℝ}, Continuous u₁ → Function.Periodic u₁ (2 * Real.pi) →
      (∀ t, u₁ t ∈ Icc β α) → Continuous u₂ → Function.Periodic u₂ (2 * Real.pi) →
      (∀ t, u₂ t ∈ Icc β α) → (∀ t, u₁ t ≤ u₂ t) → ∀ t, T u₁ t ≤ T u₂ t := by
    intro u₁ u₂ hu₁c hu₁p hu₁m hu₂c hu₂p hu₂m hle t
    by_cases heq : ∀ s, u₁ s = u₂ s
    · have h1 : hfn u₁ = hfn u₂ := funext fun s ↦ by simp [hfn, heq s]
      simp [T, h1]
    · push Not at heq
      obtain ⟨s₀, hs₀⟩ := heq
      have hs₀_lt : u₁ s₀ < u₂ s₀ := lt_of_le_of_ne (hle s₀) hs₀
      obtain ⟨hc1, hp1⟩ := hhfn_props hu₁c hu₁p hu₁m
      obtain ⟨hc2, hp2⟩ := hhfn_props hu₂c hu₂p hu₂m
      exact (dampedTorresGreenOp_lt_of_lt hc hm_cont hm_per hm_pos hm_mem hc1 hp1 hc2 hp2
        (fun s ↦ (hfn_mono s (u₁ s) (u₂ s) (hu₁m s) (hu₂m s) (hle s)).1)
        ⟨s₀, (hfn_mono s₀ (u₁ s₀) (u₂ s₀) (hu₁m s₀) (hu₂m s₀) (hle s₀)).2 hs₀_lt⟩ t).le
  have hbeta_lt : ∀ t, β < T (fun _ ↦ β) t := by
    have hconst : (fun _ : ℝ ↦ β) = dampedTorresGreenOp hc hm_cont hm_per hm_pos hm_mem
        (fun t ↦ m t * β) :=
      dampedTorresGreenOp_unique hc hm_cont hm_per hm_pos hm_mem (hm_cont.mul_const β)
        (fun t ↦ by simp [hm_per t]) contDiff_const (fun _ ↦ rfl) fun t ↦ by simp [deriv_const]
    obtain ⟨hc1, hp1⟩ := hhfn_props continuous_const (fun _ ↦ rfl) fun _ ↦ ⟨le_rfl, hβα.le⟩
    intro t
    have hlt := dampedTorresGreenOp_lt_of_lt hc hm_cont hm_per hm_pos hm_mem
      (hm_cont.mul_const β) (fun t ↦ by simp [hm_per t]) hc1 hp1
      (fun s ↦ show m s * β ≤ m s * β - g s β by linarith [hg_beta s])
      ⟨0, show m 0 * β < m 0 * β - g 0 β by linarith [hg_beta 0]⟩ t
    dsimp only [T]; rwa [← hconst] at hlt
  have halpha_gt : ∀ t, T (fun _ ↦ α) t < α := by
    have hconst : (fun _ : ℝ ↦ α) = dampedTorresGreenOp hc hm_cont hm_per hm_pos hm_mem
        (fun t ↦ m t * α) :=
      dampedTorresGreenOp_unique hc hm_cont hm_per hm_pos hm_mem (hm_cont.mul_const α)
        (fun t ↦ by simp [hm_per t]) contDiff_const (fun _ ↦ rfl) fun t ↦ by simp [deriv_const]
    obtain ⟨hc1, hp1⟩ := hhfn_props continuous_const (fun _ ↦ rfl) fun _ ↦ ⟨hβα.le, le_rfl⟩
    intro t
    have hlt := dampedTorresGreenOp_lt_of_lt hc hm_cont hm_per hm_pos hm_mem
      hc1 hp1 (hm_cont.mul_const α) (fun t ↦ by simp [hm_per t])
      (fun s ↦ show m s * α - g s α ≤ m s * α by linarith [hg_alpha s])
      ⟨0, show m 0 * α - g 0 α < m 0 * α by linarith [hg_alpha 0]⟩ t
    dsimp only [T]; rwa [← hconst] at hlt
  let uSeq : ℕ → ℝ → ℝ := fun n ↦ T^[n] (fun _ ↦ β)
  have huSeq_props : ∀ n : ℕ, ContDiff ℝ 2 (uSeq n) ∧ Function.Periodic (uSeq n) (2 * Real.pi) ∧
      (∀ t, uSeq n t ∈ Icc β α) ∧ (∀ t, uSeq n t ≤ T (fun _ ↦ α) t) ∧
      (∀ t, uSeq n t ≤ uSeq (n + 1) t) := by
    intro n
    induction n with
    | zero =>
      have hm1 : ∀ t, T (fun _ ↦ β) t ≤ T (fun _ ↦ α) t := hT_mono continuous_const
        (fun _ ↦ rfl) (fun _ ↦ ⟨le_rfl, hβα.le⟩) continuous_const (fun _ ↦ rfl)
        (fun _ ↦ ⟨hβα.le, le_rfl⟩) (fun _ ↦ hβα.le)
      refine ⟨contDiff_const, fun _ ↦ rfl, fun _ ↦ ⟨le_rfl, hβα.le⟩,
        fun t ↦ (hbeta_lt t).le.trans (hm1 t), fun t ↦ by simpa [uSeq] using (hbeta_lt t).le⟩
    | succ k ih =>
      have hk_eq : uSeq (k + 1) = T (uSeq k) := Function.iterate_succ_apply' T k (fun _ ↦ β)
      have hk_T := hT_props ih.1.continuous ih.2.1 ih.2.2.1
      rw [← hk_eq] at hk_T
      have hk1_le_alpha : ∀ t, uSeq (k + 1) t ≤ T (fun _ ↦ α) t := fun t ↦ hk_eq ▸
        hT_mono ih.1.continuous ih.2.1 ih.2.2.1 continuous_const (fun _ ↦ rfl)
          (fun _ ↦ ⟨hβα.le, le_rfl⟩) (fun s ↦ (ih.2.2.1 s).2) t
      have hk1_mem : ∀ t, uSeq (k + 1) t ∈ Icc β α := fun t ↦
        ⟨(ih.2.2.1 t).1.trans (ih.2.2.2.2 t), (hk1_le_alpha t).trans (halpha_gt t).le⟩
      have hk1_step : ∀ t, uSeq (k + 1) t ≤ uSeq (k + 2) t := fun t ↦ by
        have hk2_eq : uSeq (k + 2) = T (uSeq (k + 1)) :=
          Function.iterate_succ_apply' T (k + 1) (fun _ ↦ β)
        rw [hk_eq, hk2_eq]
        exact hT_mono ih.1.continuous ih.2.1 ih.2.2.1 hk_T.1.continuous hk_T.2.1 hk1_mem
          (fun s ↦ hk_eq ▸ ih.2.2.2.2 s) t
      exact ⟨hk_T.1, hk_T.2.1, hk1_mem, hk1_le_alpha, hk1_step⟩
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  let K_box : Set (ℝ × ℝ) := Icc 0 (2 * Real.pi) ×ˢ Icc β α
  have hK_cpt : IsCompact K_box := isCompact_Icc.prod isCompact_Icc
  obtain ⟨Mg, hMg⟩ := hK_cpt.bddAbove_image
    (hg_c1.continuousOn.norm.mono fun p hp ↦ ⟨trivial, hIccU hp.2⟩)
  obtain ⟨Mm, hMm⟩ := isCompact_Icc.bddAbove_image
    (hm_cont.abs.continuousOn (s := Icc 0 (2 * Real.pi)))
  have hg_bd : ∀ t x, x ∈ Icc β α → |g t x| ≤ max Mg 0 := fun t x hx ↦ by
    obtain ⟨k, hk⟩ := periodic_shift_mem_Icc h2pi 0 t
    rw [zero_add] at hk
    have hper_g : Function.Periodic (fun r ↦ g r x) (2 * Real.pi) := fun r ↦ hg_per r x
    rw [← periodic_sub_int_mul hper_g k t]
    exact (hMg ⟨(_, x), ⟨hk, hx⟩, rfl⟩).trans (le_max_left _ _)
  have hm_bd : ∀ t, |m t| ≤ max Mm 0 := fun t ↦ by
    obtain ⟨k, hk⟩ := periodic_shift_mem_Icc h2pi 0 t
    rw [zero_add] at hk
    rw [← periodic_sub_int_mul hm_per k t]
    exact (hMm ⟨_, hk, rfl⟩).trans (le_max_left _ _)
  let M_val : ℝ := max |β| |α|
  let M_rhs : ℝ := 2 * max Mm 0 * M_val + max Mg 0
  have hM_rhs_nonneg : 0 ≤ M_rhs := by positivity
  let D₁ : ℝ := 2 * Real.pi * Real.exp (2 * Real.pi * c) * M_rhs
  have hD₁_nonneg : 0 ≤ D₁ := by positivity
  let D₂ : ℝ := c * D₁ + M_rhs
  have hD₂_nonneg : 0 ≤ D₂ := by positivity
  have huSeq_rhs_bd : ∀ n : ℕ, ∀ t,
      |deriv (deriv (uSeq (n + 1))) t + c * deriv (uSeq (n + 1)) t| ≤ M_rhs := fun n t ↦ by
    have hn_eq : uSeq (n + 1) = T (uSeq n) := Function.iterate_succ_apply' T n (fun _ ↦ β)
    have heq := (hT_props (huSeq_props n).1.continuous (huSeq_props n).2.1
      (huSeq_props n).2.2.1).2.2 t
    rw [show deriv (deriv (uSeq (n + 1))) t + c * deriv (uSeq (n + 1)) t =
      m t * uSeq n t - m t * uSeq (n + 1) t - g t (uSeq n t) by rw [hn_eq]; linarith]
    have hmul_bd : ∀ u ∈ Icc β α, |m t * u| ≤ max Mm 0 * M_val := fun u hu ↦ by
      rw [abs_mul]
      exact mul_le_mul (hm_bd t) (abs_le.mpr ⟨by linarith [hu.1, neg_abs_le β,
        (le_max_left |β| |α|)], by linarith [hu.2, le_abs_self α, (le_max_right |β| |α|)]⟩)
        (abs_nonneg _) (by positivity)
    have h1 := hmul_bd _ ((huSeq_props n).2.2.1 t)
    have h2 := hmul_bd _ ((huSeq_props (n + 1)).2.2.1 t)
    have h3 : |g t (uSeq n t)| ≤ max Mg 0 := hg_bd t _ ((huSeq_props n).2.2.1 t)
    calc |m t * uSeq n t - m t * uSeq (n + 1) t - g t (uSeq n t)|
        ≤ |m t * uSeq n t - m t * uSeq (n + 1) t| + |g t (uSeq n t)| := abs_sub _ _
      _ ≤ (|m t * uSeq n t| + |m t * uSeq (n + 1) t|) + |g t (uSeq n t)| :=
          add_le_add (abs_sub _ _) le_rfl
      _ ≤ M_rhs := by dsimp [M_rhs]; linarith
  have huSeq_d1_bd : ∀ n : ℕ, ∀ t, |deriv (uSeq (n + 1)) t| ≤ D₁ := fun n t ↦
    periodic_deriv_le_of_damped_bound hc (huSeq_props (n + 1)).1 (huSeq_props (n + 1)).2.1
      (huSeq_rhs_bd n) t
  have huSeq_d2_bd : ∀ n : ℕ, ∀ t, |deriv (deriv (uSeq (n + 1))) t| ≤ D₂ := fun n t ↦ by
    have h1 := huSeq_rhs_bd n t; have h2 := huSeq_d1_bd n t
    have hsub : |deriv (deriv (uSeq (n + 1))) t| ≤
        |deriv (deriv (uSeq (n + 1))) t + c * deriv (uSeq (n + 1)) t| +
          |c * deriv (uSeq (n + 1)) t| := by
      simpa only [add_sub_cancel_right] using
        abs_sub (deriv (deriv (uSeq (n + 1))) t + c * deriv (uSeq (n + 1)) t)
          (c * deriv (uSeq (n + 1)) t)
    rw [abs_mul, abs_of_pos hc] at hsub
    have hle : M_rhs + c * D₁ = D₂ := by dsimp [D₂]; ring
    nlinarith [hc.le]
  let uMin : ℝ → ℝ := fun t ↦ ⨆ n : ℕ, uSeq n t
  have huSeq_mono : ∀ t, Monotone (fun n ↦ uSeq n t) := fun t ↦
    monotone_nat_of_le_succ fun n ↦ (huSeq_props n).2.2.2.2 t
  have huSeq_bdd : ∀ t, BddAbove (range fun n ↦ uSeq n t) := fun t ↦
    ⟨α, by rintro _ ⟨n, rfl⟩; exact ((huSeq_props n).2.2.1 t).2⟩
  have huMin_lim : ∀ t, Tendsto (fun n ↦ uSeq n t) atTop (𝓝 (uMin t)) := fun t ↦
    tendsto_atTop_ciSup (huSeq_mono t) (huSeq_bdd t)
  have huMin_per : Function.Periodic uMin (2 * Real.pi) := fun t ↦ by
    dsimp [uMin]
    congr 1; funext n; exact (huSeq_props n).2.1 t
  have huMin_mem : ∀ t, uMin t ∈ Ioo β α := fun t ↦ by
    have h1 : β < uSeq 1 t := by simpa [uSeq] using hbeta_lt t
    have h2 : uSeq 1 t ≤ uMin t := le_ciSup (huSeq_bdd t) 1
    have h3 : uMin t ≤ T (fun _ ↦ α) t := ciSup_le fun n ↦ (huSeq_props n).2.2.2.1 t
    exact ⟨h1.trans_le h2, h3.trans_lt (halpha_gt t)⟩
  have huMin_cont : Continuous uMin := by
    rw [Metric.continuous_iff]
    intro x ε hε
    refine ⟨ε / (D₁ + 1), div_pos hε (by linarith), fun y hy ↦ ?_⟩
    have hu_lip : ∀ n : ℕ, |uSeq (n + 1) y - uSeq (n + 1) x| ≤ D₁ * |y - x| := fun n ↦ by
      have hd := (huSeq_props (n + 1)).1.differentiable (by norm_num)
      simpa only [Real.norm_eq_abs] using convex_univ.norm_image_sub_le_of_norm_deriv_le
        (fun s _ ↦ hd s) (fun s _ ↦ by simpa only [Real.norm_eq_abs] using huSeq_d1_bd n s)
        trivial trivial
    have hlim : Tendsto (fun n ↦ |uSeq (n + 1) y - uSeq (n + 1) x|) atTop
        (𝓝 |uMin y - uMin x|) :=
      ((huMin_lim y).comp (tendsto_add_atTop_nat 1)).sub
        ((huMin_lim x).comp (tendsto_add_atTop_nat 1)) |>.abs
    have hle : |uMin y - uMin x| ≤ D₁ * |y - x| :=
      le_of_tendsto hlim (Eventually.of_forall hu_lip)
    rw [Real.dist_eq] at hy ⊢
    rcases eq_or_lt_of_le hD₁_nonneg with h0 | hpos
    · rw [← h0, zero_mul] at hle; exact hle.trans_lt hε
    · have h1 : D₁ * |y - x| < D₁ * (ε / (D₁ + 1)) := mul_lt_mul_of_pos_left hy hpos
      have h2 : D₁ * (ε / (D₁ + 1)) < ε := by
        rw [mul_div_assoc', div_lt_iff₀ (by linarith)]; nlinarith
      exact hle.trans_lt (h1.trans h2)
  let J : Set ℝ := Icc (-1) (2 * Real.pi + 1)
  have hJ_le : (-1 : ℝ) ≤ 2 * Real.pi + 1 := by linarith [Real.pi_pos]
  have : CompactSpace J := isCompact_iff_compactSpace.mp isCompact_Icc
  have huSeq_unif : TendstoUniformlyOn uSeq uMin atTop J := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    let Uopen : ℕ → Set J := fun n ↦ {t : J | uMin t.val - uSeq n t.val < ε}
    have hUopen : ∀ n, IsOpen (Uopen n) := fun n ↦
      isOpen_lt ((huMin_cont.sub (huSeq_props n).1.continuous).comp continuous_subtypeVal)
        continuous_const
    have hUcov : (univ : Set J) ⊆ ⋃ n : ℕ, Uopen n := fun t _ ↦ by
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (huMin_lim t.val) ε hε
      refine mem_iUnion.mpr ⟨N, ?_⟩
      change uMin t.val - uSeq N t.val < ε
      have hd := hN N le_rfl
      rw [Real.dist_eq, abs_sub_comm] at hd
      exact (le_abs_self _).trans_lt hd
    obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover Uopen hUopen hUcov
    let N : ℕ := s.sup id
    refine eventually_atTop.mpr ⟨N, fun k hk t ht ↦ ?_⟩
    obtain ⟨n, hns, hnt⟩ := mem_iUnion₂.mp (hs (mem_univ (⟨t, ht⟩ : J)))
    have hnN : n ≤ N := Finset.le_sup (f := id) hns
    have hmono : uSeq n t ≤ uSeq k t := huSeq_mono t (hnN.trans hk)
    have hle_u : uSeq k t ≤ uMin t := le_ciSup (huSeq_bdd t) k
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hle_u)]
    change uMin t - uSeq n t < ε at hnt
    linarith
  let vBCF : ℕ → BoundedContinuousFunction J ℝ := fun n ↦
    BoundedContinuousFunction.mkOfCompact
      ⟨fun t ↦ deriv (uSeq (n + 1)) t.val,
        (contDiff_one_deriv_of_two (huSeq_props (n + 1)).1).continuous.comp continuous_subtypeVal⟩
  let A : Set (BoundedContinuousFunction J ℝ) := range vBCF
  have hA_in : ∀ f ∈ A, ∀ t : J, f t ∈ Icc (-D₁) D₁ := by
    rintro _ ⟨n, rfl⟩ t; exact abs_le.mp (huSeq_d1_bd n t.val)
  have hA_eq : Equicontinuous ((↑) : A → J → ℝ) := by
    refine (Metric.uniformEquicontinuous_iff.mpr fun ε hε ↦ ?_).equicontinuous
    refine ⟨ε / (D₂ + 1), div_pos hε (by linarith), fun x y hxy f ↦ ?_⟩
    obtain ⟨n, hn⟩ := f.property
    have hd_lip : ∀ a b : ℝ,
        |deriv (uSeq (n + 1)) b - deriv (uSeq (n + 1)) a| ≤ D₂ * |b - a| := fun a b ↦ by
      have hd1 : Differentiable ℝ (deriv (uSeq (n + 1))) :=
        (contDiff_one_deriv_of_two (huSeq_props (n + 1)).1).differentiable one_ne_zero
      simpa only [Real.norm_eq_abs] using
        convex_univ.norm_image_sub_le_of_norm_deriv_le (fun s _ ↦ hd1 s)
          (fun s _ ↦ by simpa only [Real.norm_eq_abs] using huSeq_d2_bd n s)
          trivial trivial
    have hdist : dist ((f : BoundedContinuousFunction J ℝ) x)
        ((f : BoundedContinuousFunction J ℝ) y) ≤ D₂ * dist x y := by
      rw [← hn]
      change |deriv (uSeq (n + 1)) x.val - deriv (uSeq (n + 1)) y.val| ≤ D₂ * dist x y
      simpa only [Subtype.dist_eq, Real.dist_eq, abs_sub_comm] using hd_lip y.val x.val
    rcases eq_or_lt_of_le hD₂_nonneg with h0 | hpos
    · rw [← h0, zero_mul] at hdist; exact hdist.trans_lt hε
    · calc dist ((f : BoundedContinuousFunction J ℝ) x) ((f : BoundedContinuousFunction J ℝ) y)
          ≤ D₂ * dist x y := hdist
        _ < D₂ * (ε / (D₂ + 1)) := mul_lt_mul_of_pos_left hxy hpos
        _ < ε := by rw [mul_div_assoc', div_lt_iff₀ (by linarith)]; nlinarith
  have hA_cpt : IsCompact (closure A) :=
    BoundedContinuousFunction.arzela_ascoli (Icc (-D₁) D₁) isCompact_Icc A
      (fun f t hf ↦ hA_in f hf t) hA_eq
  obtain ⟨wBCF, _, φ, hφ_mono, hφ_lim⟩ :=
    hA_cpt.tendsto_subseq fun n ↦ subset_closure ⟨n, rfl⟩
  let w : ℝ → ℝ := fun t ↦ wBCF (projIcc (-1) (2 * Real.pi + 1) hJ_le t)
  have hw_cont : Continuous w := wBCF.continuous.comp (continuous_projIcc (h := hJ_le))
  have hw_eq_on_J : ∀ t (ht : t ∈ J), w t = wBCF ⟨t, ht⟩ := fun t ht ↦ by
    dsimp [w]; rw [projIcc_of_mem hJ_le ht]
  have hw_unif : TendstoUniformlyOn (fun k ↦ deriv (uSeq (φ k + 1))) w atTop J := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hφ_lim ε hε
    refine eventually_atTop.mpr ⟨N, fun k hk t ht ↦ ?_⟩
    rw [hw_eq_on_J t ht, dist_comm]
    exact (BoundedContinuousFunction.dist_coe_le_dist (f := vBCF (φ k)) (g := wBCF)
      ⟨t, ht⟩).trans_lt (hN k hk)
  have hw_lim : ∀ s ∈ J, Tendsto (fun k ↦ deriv (uSeq (φ k + 1)) s) atTop (𝓝 (w s)) :=
    fun s hs ↦ Metric.tendsto_atTop.mpr fun ε hε ↦ by
      obtain ⟨N, hN⟩ := eventually_atTop.mp ((Metric.tendstoUniformlyOn_iff.mp hw_unif) ε hε)
      exact ⟨N, fun k hk ↦ by rw [dist_comm]; exact hN k hk s hs⟩
  have hint_unif_lim : ∀ {F : ℕ → ℝ → ℝ} {F₀ : ℝ → ℝ},
      (∀ k, Continuous (F k)) → Continuous F₀ → TendstoUniformlyOn F F₀ atTop J →
      ∀ t ∈ J, Tendsto (fun k ↦ ∫ s in (-1)..t, F k s) atTop (𝓝 (∫ s in (-1)..t, F₀ s)) := by
    intro F F₀ hF_c hF₀_c hF_unif t ht
    rw [Metric.tendsto_atTop]
    intro ε hε
    let L : ℝ := 2 * Real.pi + 2
    have hL_pos : 0 < L := by dsimp [L]; positivity
    have hη_pos : 0 < ε / (L + 1) := div_pos hε (by linarith)
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      ((Metric.tendstoUniformlyOn_iff.mp hF_unif) (ε / (L + 1)) hη_pos)
    refine ⟨N, fun k hk ↦ ?_⟩
    have hsub : (∫ s in (-1)..t, F k s) - (∫ s in (-1)..t, F₀ s) =
        ∫ s in (-1)..t, (F k s - F₀ s) :=
      (intervalIntegral.integral_sub ((hF_c k).intervalIntegrable _ _)
        (hF₀_c.intervalIntegrable _ _)).symm
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (f := fun s ↦ F k s - F₀ s)
      (C := ε / (L + 1)) (a := -1) (b := t) fun s hs ↦ by
        rw [uIoc_of_le ht.1] at hs
        rw [Real.norm_eq_abs, ← Real.dist_eq, dist_comm]
        exact (hN k hk s ⟨hs.1.le, hs.2.trans ht.2⟩).le
    rw [Real.dist_eq, hsub]
    have hlen : |t - (-1)| ≤ L := by
      rw [abs_of_nonneg (by linarith [ht.1])]; dsimp [L]; linarith [ht.2]
    have hlt : (ε / (L + 1)) * |t - (-1)| < ε := by
      have h1 := mul_le_mul_of_nonneg_left hlen hη_pos.le
      have h2 : (ε / (L + 1)) * L < ε := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]; nlinarith
      exact h1.trans_lt h2
    exact hnorm.trans_lt hlt
  have huMin_int : ∀ t ∈ J, uMin t = uMin (-1) + ∫ s in (-1)..t, w s := by
    intro t ht
    have h1 : Tendsto (fun k ↦ uSeq (φ k + 1) t - uSeq (φ k + 1) (-1)) atTop
        (𝓝 (uMin t - uMin (-1))) :=
      ((huMin_lim t).comp ((tendsto_add_atTop_nat 1).comp hφ_mono.tendsto_atTop)).sub
        ((huMin_lim (-1)).comp ((tendsto_add_atTop_nat 1).comp hφ_mono.tendsto_atTop))
    have h2 : ∀ k, uSeq (φ k + 1) t - uSeq (φ k + 1) (-1) =
        ∫ s in (-1)..t, deriv (uSeq (φ k + 1)) s := fun k ↦
      (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦
        ((huSeq_props (φ k + 1)).1.differentiable (by norm_num) s).hasDerivAt)
        ((contDiff_one_deriv_of_two (huSeq_props (φ k + 1)).1).continuous.intervalIntegrable
          _ _)).symm
    have h3 := hint_unif_lim
      (fun k ↦ (contDiff_one_deriv_of_two (huSeq_props (φ k + 1)).1).continuous)
      hw_cont hw_unif t ht
    linarith [tendsto_nhds_unique h1 (h3.congr fun k ↦ (h2 k).symm)]
  let rhsMin : ℝ → ℝ := fun t ↦ -c * w t - g t (uMin t)
  let rhsSeq : ℕ → ℝ → ℝ := fun k t ↦
    -c * deriv (uSeq (φ k + 1)) t + m t * (uSeq (φ k) t - uSeq (φ k + 1) t) -
      g t (uSeq (φ k) t)
  have hrhs_cont : Continuous rhsMin :=
    (continuous_const.mul hw_cont).sub
      (hg_c1.continuousOn.comp_continuous (continuous_id.prodMk huMin_cont)
        fun t ↦ ⟨trivial, hIccU (Ioo_subset_Icc_self (huMin_mem t))⟩)
  have hrhsSeq_cont : ∀ k, Continuous (rhsSeq k) := fun k ↦ by
    have hdc := (contDiff_one_deriv_of_two (huSeq_props (φ k + 1)).1).continuous
    exact ((continuous_const.mul hdc).add
      (hm_cont.mul ((huSeq_props (φ k)).1.continuous.sub
        (huSeq_props (φ k + 1)).1.continuous))).sub
      (hg_c1.continuousOn.comp_continuous (continuous_id.prodMk (huSeq_props (φ k)).1.continuous)
        fun t ↦ ⟨trivial, hIccU ((huSeq_props (φ k)).2.2.1 t)⟩)
  have hrhs_unif : TendstoUniformlyOn rhsSeq rhsMin atTop J := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hg_uc := ((isCompact_Icc (a := (-1 : ℝ)) (b := 2 * Real.pi + 1)).prod
      (isCompact_Icc (a := β) (b := α))).uniformContinuousOn_of_continuous
        (hg_c1.continuousOn.mono fun p hp ↦ ⟨trivial, hIccU hp.2⟩)
    obtain ⟨δg, hδg, hδg_uc⟩ := Metric.uniformContinuousOn_iff.mp hg_uc (ε / 3) (by positivity)
    have hε3_w : 0 < ε / (3 * (c + 1)) := div_pos hε (by linarith)
    obtain ⟨N1, hN1⟩ := eventually_atTop.mp
      ((Metric.tendstoUniformlyOn_iff.mp hw_unif) (ε / (3 * (c + 1))) hε3_w)
    have hη_u : 0 < min (δg / 2) (ε / (6 * (max Mm 0 + 1))) :=
      lt_min (half_pos hδg) (div_pos hε (by positivity))
    obtain ⟨N2, hN2⟩ := eventually_atTop.mp
      ((Metric.tendstoUniformlyOn_iff.mp huSeq_unif) _ hη_u)
    refine eventually_atTop.mpr ⟨max N1 (max N2 (N2 + 1)), fun k hk t ht ↦ ?_⟩
    have hk1 : N1 ≤ k := (le_max_left _ _).trans hk
    have hk2 : N2 ≤ φ k := (le_trans (le_max_left _ _) (le_max_right _ _)).trans hk |>.trans
      (hφ_mono.id_le k)
    have hk3 : N2 ≤ φ k + 1 := le_trans hk2 (Nat.le_succ _)
    have hdw : |-c * w t - (-c * deriv (uSeq (φ k + 1)) t)| < ε / 3 := by
      have h1 : |-c * w t - (-c * deriv (uSeq (φ k + 1)) t)| =
          c * dist (w t) (deriv (uSeq (φ k + 1)) t) := by
        rw [Real.dist_eq, show -c * w t - (-c * deriv (uSeq (φ k + 1)) t) =
          -(c * (w t - deriv (uSeq (φ k + 1)) t)) by ring, abs_neg, abs_mul, abs_of_pos hc]
      rw [h1]
      have h2 := mul_lt_mul_of_pos_left (hN1 k hk1 t ht) hc
      have h3 : c * (ε / (3 * (c + 1))) < ε / 3 := by
        rw [mul_div_assoc', div_lt_iff₀ (by linarith)]; nlinarith
      exact h2.trans h3
    have hdm : |m t * (uSeq (φ k) t - uSeq (φ k + 1) t)| < ε / 3 := by
      have h1 : |uSeq (φ k) t - uSeq (φ k + 1) t| ≤
          dist (uMin t) (uSeq (φ k) t) + dist (uMin t) (uSeq (φ k + 1) t) := by
        rw [Real.dist_eq, Real.dist_eq, abs_sub_comm (uMin t) (uSeq (φ k) t)]
        exact abs_sub_le _ (uMin t) _
      have h2 : |uSeq (φ k) t - uSeq (φ k + 1) t| < 2 * (ε / (6 * (max Mm 0 + 1))) := by
        linarith [(hN2 (φ k) hk2 t ht).trans_le (min_le_right _ _),
          (hN2 (φ k + 1) hk3 t ht).trans_le (min_le_right _ _)]
      rw [abs_mul]
      have h3 : |m t| * |uSeq (φ k) t - uSeq (φ k + 1) t| ≤
          max Mm 0 * |uSeq (φ k) t - uSeq (φ k + 1) t| :=
        mul_le_mul_of_nonneg_right (hm_bd t) (abs_nonneg _)
      have h4 : max Mm 0 * |uSeq (φ k) t - uSeq (φ k + 1) t| <
          (max Mm 0 + 1) * (2 * (ε / (6 * (max Mm 0 + 1)))) := by
        have hpos1 : 0 < max Mm 0 + 1 := by positivity
        nlinarith [le_max_right Mm 0, abs_nonneg (uSeq (φ k) t - uSeq (φ k + 1) t)]
      have h5 : (max Mm 0 + 1) * (2 * (ε / (6 * (max Mm 0 + 1)))) = ε / 3 := by
        have hpos1 : max Mm 0 + 1 ≠ 0 := by positivity
        field_simp [hpos1]; ring
      linarith
    have hdg : |g t (uMin t) - g t (uSeq (φ k) t)| < ε / 3 := by
      have hdist_pt : dist (t, uMin t) (t, uSeq (φ k) t) < δg := by
        rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
        exact (hN2 (φ k) hk2 t ht).trans_le ((min_le_left _ _).trans (by linarith))
      exact hδg_uc (t, uMin t) ⟨ht, Ioo_subset_Icc_self (huMin_mem t)⟩
        (t, uSeq (φ k) t) ⟨ht, (huSeq_props (φ k)).2.2.1 t⟩ hdist_pt
    rw [Real.dist_eq]
    have htri : |rhsMin t - rhsSeq k t| ≤
        |-c * w t - (-c * deriv (uSeq (φ k + 1)) t)| +
          |m t * (uSeq (φ k) t - uSeq (φ k + 1) t)| + |g t (uMin t) - g t (uSeq (φ k) t)| := by
      dsimp [rhsMin, rhsSeq]
      have hid : -c * w t - g t (uMin t) -
          (-c * deriv (uSeq (φ k + 1)) t + m t * (uSeq (φ k) t - uSeq (φ k + 1) t) -
            g t (uSeq (φ k) t)) =
          (-c * w t - (-c * deriv (uSeq (φ k + 1)) t)) -
            (m t * (uSeq (φ k) t - uSeq (φ k + 1) t)) - (g t (uMin t) - g t (uSeq (φ k) t)) := by
        ring
      rw [hid]; exact (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    linarith
  have hw_int : ∀ t ∈ J, w t = w (-1) + ∫ s in (-1)..t, rhsMin s := fun t ht ↦ by
    have h1 := (hw_lim t ht).sub (hw_lim (-1) ⟨le_rfl, hJ_le⟩)
    have h2 : ∀ k, deriv (uSeq (φ k + 1)) t - deriv (uSeq (φ k + 1)) (-1) =
        ∫ s in (-1)..t, rhsSeq k s := fun k ↦ by
      have hid : (fun s ↦ rhsSeq k s) = deriv (deriv (uSeq (φ k + 1))) := funext fun s ↦ by
        have hk_eq : uSeq (φ k + 1) = T (uSeq (φ k)) :=
          Function.iterate_succ_apply' T (φ k) (fun _ ↦ β)
        have heq := (hT_props (huSeq_props (φ k)).1.continuous (huSeq_props (φ k)).2.1
          (huSeq_props (φ k)).2.2.1).2.2 s
        rw [← hk_eq] at heq
        dsimp [rhsSeq]; linarith
      rw [hid]
      exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦
        ((contDiff_one_deriv_of_two (huSeq_props (φ k + 1)).1).differentiable
          one_ne_zero s).hasDerivAt)
        ((contDiff_one_iff_deriv.mp
          (contDiff_one_deriv_of_two (huSeq_props (φ k + 1)).1)).2.intervalIntegrable _ _)).symm
    have h3 := hint_unif_lim hrhsSeq_cont hrhs_cont hrhs_unif t ht
    linarith [tendsto_nhds_unique h1 (h3.congr fun k ↦ (h2 k).symm)]
  have huMin_deriv_Ioo : ∀ t ∈ Ioo (-1) (2 * Real.pi + 1), HasDerivAt uMin (w t) t := fun t ht ↦
    (((intervalIntegral.integral_hasDerivAt_right (hw_cont.intervalIntegrable _ _)
      (hw_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hw_cont.continuousAt).const_add
        (uMin (-1))) |>.congr_of_eventuallyEq (by
        filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
        exact huMin_int s (Ioo_subset_Icc_self hs)))
  have hw_deriv_Ioo : ∀ t ∈ Ioo (-1) (2 * Real.pi + 1), HasDerivAt w (rhsMin t) t := fun t ht ↦
    (((intervalIntegral.integral_hasDerivAt_right (hrhs_cont.intervalIntegrable _ _)
      (hrhs_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hrhs_cont.continuousAt).const_add
        (w (-1))) |>.congr_of_eventuallyEq (by
        filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
        exact hw_int s (Ioo_subset_Icc_self hs)))
  have hIcc_sub_Ioo : Icc (0 : ℝ) (2 * Real.pi) ⊆ Ioo (-1) (2 * Real.pi + 1) := fun s hs ↦
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have huMin_d1 : ∀ t : ℝ, HasDerivAt uMin (deriv uMin t) t := fun t ↦ by
    obtain ⟨k, hk⟩ := periodic_shift_mem_Icc h2pi 0 t
    rw [zero_add] at hk
    have hcomp : HasDerivAt (fun s ↦ uMin (s - (k : ℝ) * (2 * Real.pi)))
        (w (t - (k : ℝ) * (2 * Real.pi))) t := by
      simpa only [Function.comp_def, one_mul, mul_one] using
        (huMin_deriv_Ioo _ (hIcc_sub_Ioo hk)).comp (h := fun s ↦ s - (k : ℝ) * (2 * Real.pi)) t
          ((hasDerivAt_id' t).sub_const ((k : ℝ) * (2 * Real.pi)))
    rw [show (fun s ↦ uMin (s - (k : ℝ) * (2 * Real.pi))) = uMin from
      funext fun s ↦ periodic_sub_int_mul huMin_per k s] at hcomp
    rwa [hcomp.deriv]
  have hw_eq_deriv : ∀ t ∈ Ioo (-1) (2 * Real.pi + 1), deriv uMin t = w t := fun t ht ↦
    (huMin_deriv_Ioo t ht).deriv
  have huMin_d2 : ∀ t : ℝ,
      HasDerivAt (deriv uMin) (-c * deriv uMin t - g t (uMin t)) t := fun t ↦ by
    obtain ⟨k, hk⟩ := periodic_shift_mem_Icc h2pi 0 t
    rw [zero_add] at hk
    let t₀ : ℝ := t - (k : ℝ) * (2 * Real.pi)
    have ht₀_Ioo : t₀ ∈ Ioo (-1) (2 * Real.pi + 1) := hIcc_sub_Ioo hk
    have hd_u' : HasDerivAt (deriv uMin) (rhsMin t₀) t₀ :=
      (hw_deriv_Ioo t₀ ht₀_Ioo).congr_of_eventuallyEq
        (by filter_upwards [isOpen_Ioo.mem_nhds ht₀_Ioo] with s hs; exact hw_eq_deriv s hs)
    have hd_per : Function.Periodic (deriv uMin) (2 * Real.pi) := huMin_per.deriv
    have hcomp : HasDerivAt (fun s ↦ deriv uMin (s - (k : ℝ) * (2 * Real.pi))) (rhsMin t₀) t := by
      simpa only [Function.comp_def, one_mul, mul_one] using
        hd_u'.comp (h := fun s ↦ s - (k : ℝ) * (2 * Real.pi)) t
          ((hasDerivAt_id' t).sub_const ((k : ℝ) * (2 * Real.pi)))
    rw [show (fun s ↦ deriv uMin (s - (k : ℝ) * (2 * Real.pi))) = deriv uMin from
      funext fun s ↦ periodic_sub_int_mul hd_per k s] at hcomp
    refine hcomp.congr_deriv ?_
    have hu_eq : uMin t = uMin t₀ := (periodic_sub_int_mul huMin_per k t).symm
    have hdu_eq : deriv uMin t = deriv uMin t₀ := (periodic_sub_int_mul hd_per k t).symm
    have hg_eq : g t (uMin t) = g t₀ (uMin t₀) := by
      rw [hu_eq]
      let gt₀ : ℝ → ℝ := fun r ↦ g r (uMin t₀)
      have hgt₀ : Function.Periodic gt₀ (2 * Real.pi) := fun r ↦ hg_per r (uMin t₀)
      exact (periodic_sub_int_mul hgt₀ k t).symm
    dsimp [rhsMin]; rw [← hw_eq_deriv t₀ ht₀_Ioo, hdu_eq, hg_eq]
  have huMin_c2 : ContDiff ℝ 2 uMin :=
    contDiff_two_of_deriv huMin_d1 huMin_d2 <|
      (continuous_const.mul (continuous_iff_continuousAt.mpr fun t ↦ (huMin_d2 t).continuousAt)).sub
        (hg_c1.continuousOn.comp_continuous (continuous_id.prodMk huMin_cont)
          fun t ↦ ⟨trivial, hIccU (Ioo_subset_Icc_self (huMin_mem t))⟩)
  have huMin_ode : ∀ t, deriv (deriv uMin) t + c * deriv uMin t + g t (uMin t) = 0 := fun t ↦ by
    rw [(huMin_d2 t).deriv]; ring
  have hseq_upper : ∀ w : ℝ → ℝ, Continuous w → Function.Periodic w (2 * Real.pi) →
      (∀ t, w t ∈ Icc β α) → (∀ t, T w t ≤ w t) → ∀ t, uMin t ≤ w t := by
    intro w hw_c hw_p hw_m hw_le t
    have hle_seq : ∀ n : ℕ, ∀ s, uSeq n s ≤ w s := by
      intro n
      induction n with
      | zero => intro s; exact (hw_m s).1
      | succ k ih =>
        intro s
        rw [show uSeq (k + 1) = T (uSeq k) from Function.iterate_succ_apply' T k (fun _ ↦ β)]
        exact (hT_mono (huSeq_props k).1.continuous (huSeq_props k).2.1 (huSeq_props k).2.2.1
          hw_c hw_p hw_m ih s).trans (hw_le s)
    exact ciSup_le fun n ↦ hle_seq n t
  refine ⟨uMin, huMin_c2, huMin_per, huMin_mem, huMin_ode, ?_, hseq_upper⟩
  intro u hu_c2 hu_per hu_mem hu_ode t
  have hu_fix : u = T u := dampedTorresGreenOp_unique hc hm_cont hm_per hm_pos hm_mem
    (hhfn_props hu_c2.continuous hu_per hu_mem).1
    (hhfn_props hu_c2.continuous hu_per hu_mem).2 hu_c2 hu_per fun s ↦ by
      dsimp [hfn]; linarith [hu_ode s]
  exact hseq_upper u hu_c2.continuous hu_per hu_mem (fun s ↦ (congrFun hu_fix s).symm.le) t

private lemma dysonSeriesLeft_eq_of_eqOn {n : Type*} [Fintype n] [DecidableEq n]
    {A₁ A₂ : ℝ → Matrix n n ℝ} (hA₁ : Continuous A₁) (hA₂ : Continuous A₂) {T : ℝ} (hT : 0 ≤ T)
    (heq : ∀ t ∈ Icc 0 T, A₁ t = A₂ t) :
    TauCeti.dysonSeriesLeft A₁ T = TauCeti.dysonSeriesLeft A₂ T := by
  let D : ℝ → Matrix n n ℝ := fun t ↦ TauCeti.dysonSeriesLeft A₁ t - TauCeti.dysonSeriesLeft A₂ t
  obtain ⟨K, hK⟩ := isCompact_Icc.bddAbove_image (hA₁.norm.continuousOn (s := Icc 0 T))
  have hD_deriv : ∀ t ∈ Icc 0 T, HasDerivWithinAt D (A₁ t * D t) (Icc 0 T) t := fun t ht ↦ by
    have hd1 := TauCeti.hasDerivAt_dysonSeriesLeft hA₁ t
    have hd2 := TauCeti.hasDerivAt_dysonSeriesLeft hA₂ t
    have hmul : A₁ t * TauCeti.dysonSeriesLeft A₁ t - A₂ t * TauCeti.dysonSeriesLeft A₂ t =
        A₁ t * D t := by
      rw [← heq t ht]; dsimp [D]; rw [mul_sub]
    exact hmul ▸ (hd1.sub hd2).hasDerivWithinAt
  have hD_bd : ∀ t ∈ Icc 0 T, ‖A₁ t * D t‖ ≤ max K 0 * ‖D t‖ := fun t ht ↦ by
    have h1 : ‖A₁ t‖ ≤ max K 0 := (hK ⟨t, ht, rfl⟩).trans (le_max_left _ _)
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))
  have hD0 : D 0 = 0 := by simp [D, TauCeti.dysonSeriesLeft_zero]
  exact sub_eq_zero.mp (TauCeti.eq_zero_of_norm_deriv_le_mul_norm_self_of_mem_Icc hD_deriv hD_bd
    (left_mem_Icc.mpr hT) hD0 T (right_mem_Icc.mpr hT))

private lemma fderiv_x_uncurry_periodic {g : ℝ → ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hg_c1 : ContDiffOn ℝ 1 (Function.uncurry g) (univ ×ˢ U))
    (hg_per : ∀ t x, g (t + 2 * Real.pi) x = g t x) {x : ℝ} (hx : x ∈ U) :
    Function.Periodic (fun t ↦ fderiv ℝ (Function.uncurry g) (t, x) (0, 1)) (2 * Real.pi) :=
  fun t ↦ by
    have h1 := deriv_x_eq_fderiv_uncurry (g := g) (t := t + 2 * Real.pi) hU hg_c1 hx
    have h2 := deriv_x_eq_fderiv_uncurry (g := g) (t := t) hU hg_c1 hx
    have hfun : (fun y ↦ g (t + 2 * Real.pi) y) = fun y ↦ g t y := funext fun y ↦ hg_per t y
    rw [hfun] at h1
    exact h1.unique h2

private lemma monodromy_schurCohn_nonstrict_of_minimal_duffingTorres {k : ℝ≥0∞} {c α β : ℝ}
    (hc : 0 < c) (_hβα : β < α) {U : Set ℝ} (hU : IsOpen U) (hIccU : Icc β α ⊆ U)
    {g : ℝ → ℝ → ℝ} (hg_c1 : ContDiffOn ℝ 1 (Function.uncurry g) (univ ×ˢ U))
    (hg_per : ∀ t x, g (t + 2 * Real.pi) x = g t x)
    {m : ℝ → ℝ} (hm_cont : Continuous m) (hm_per : Function.Periodic m (2 * Real.pi))
    (hm_pos : ∀ t, 0 < m t) (hm_mem : MemDampedTorresSet k c m)
    (hm_gt : ∀ t, ∀ x ∈ Icc β α, fderiv ℝ (Function.uncurry g) (t, x) (0, 1) < m t)
    {uMin : ℝ → ℝ} (hu_c2 : ContDiff ℝ 2 uMin) (hu_per : Function.Periodic uMin (2 * Real.pi))
    (hu_mem : ∀ t, uMin t ∈ Ioo β α)
    (hu_ode : ∀ t, deriv (deriv uMin) t + c * deriv uMin t + g t (uMin t) = 0)
    (hseq_upper : ∀ w : ℝ → ℝ, Continuous w → Function.Periodic w (2 * Real.pi) →
      (∀ t, w t ∈ Icc β α) →
      (∀ t, dampedTorresGreenOp hc hm_cont hm_per hm_pos hm_mem
        (fun s ↦ m s * w s - g s (w s)) t ≤ w t) →
      ∀ t, uMin t ≤ w t) :
    let q : ℝ → ℝ := fun t ↦ deriv (fun y ↦ g t y) (uMin t)
    let M := TauCeti.monodromyOp (dampedHillCompanion q c) (2 * Real.pi) 0
    M.det ∈ Ioo 0 1 ∧ 0 < 1 + M.trace + M.det ∧ 0 ≤ 1 - M.trace + M.det := by
  intro q M
  let gx : ℝ × ℝ → ℝ := fun p ↦ fderiv ℝ (Function.uncurry g) p (0, 1)
  have hgx_cont : ContinuousOn gx (univ ×ˢ U) := continuousOn_fderiv_x_uncurry hU hg_c1
  have hq_eq : q = fun t ↦ gx (t, uMin t) := funext fun t ↦
    (deriv_x_eq_fderiv_uncurry (g := g) (t := t) hU hg_c1
      (hIccU (Ioo_subset_Icc_self (hu_mem t)))).deriv
  have hq_cont : Continuous q := continuous_deriv_g_comp hU hg_c1 hu_c2.continuous
    fun t ↦ hIccU (Ioo_subset_Icc_self (hu_mem t))
  have hq_per : Function.Periodic q (2 * Real.pi) := fun t ↦ by
    rw [hq_eq]; dsimp only
    rw [hu_per t]
    exact fderiv_x_uncurry_periodic hU hg_c1 hg_per (hIccU (Ioo_subset_Icc_self (hu_mem t))) t
  have hqm : ∀ t, q t < m t := fun t ↦ by
    rw [hq_eq]
    exact hm_gt t (uMin t) (Ioo_subset_Icc_self (hu_mem t))
  have hSC := schurCohn_monodromy_of_le_dampedTorres hc hm_cont hm_per hm_pos hm_mem hq_cont
    hq_per (fun t ↦ (hqm t).le)
  have hM_eq : M = TauCeti.monodromyOp (fun t ↦ Matrix.of ![![(0 : ℝ), 1], ![-q t, -c]])
      (2 * Real.pi) 0 := by
    dsimp [M]; rw [show dampedHillCompanion q c = fun t ↦ Matrix.of ![![0, 1], ![-q t, -c]]
      from funext (dampedHillCompanion_def q c)]
  refine ⟨hM_eq ▸ hSC.1, hM_eq ▸ hSC.2.1, ?_⟩
  by_contra hneg
  push Not at hneg
  let q_s : ℝ → ℝ → ℝ := fun s τ ↦ (1 - s) * q τ + s * m τ
  let F : ℝ → ℝ := fun s ↦
    (1 - TauCeti.dysonSeriesLeft (fun t ↦ dampedHillCompanion (q_s s) c t) (2 * Real.pi)).det
  have hF_cont : Continuous F := by
    have hA_un : Continuous (Function.uncurry
        fun (s : ℝ) (t : ℝ) ↦ dampedHillCompanion (q_s s) c t) := by
      refine continuous_matrix fun i j ↦ ?_
      fin_cases i <;> fin_cases j <;> simp only [dampedHillCompanion_def]
      · exact continuous_const
      · exact continuous_const
      · exact (((continuous_const.sub continuous_fst).mul (hq_cont.comp continuous_snd)).add
          (continuous_fst.mul (hm_cont.comp continuous_snd))).neg
      · exact continuous_const
    have hd_cont : Continuous (fun s : ℝ ↦ TauCeti.dysonSeriesLeft
        (fun t ↦ dampedHillCompanion (q_s s) c t) (2 * Real.pi)) :=
      (TauCeti.continuous_parametric_dysonSeriesLeft hA_un).comp
        (continuous_id.prodMk continuous_const)
    exact (continuous_const.sub hd_cont).matrix_det
  have hF0 : F 0 < 0 := by
    have hq0 : q_s 0 = q := funext fun τ ↦ by dsimp [q_s]; ring
    dsimp [F]
    rw [hq0, ← TauCeti.monodromyOp_zero_right, Matrix.det_one_sub_fin_two]
    exact hneg
  have hF1 : 0 < F 1 := by
    have hq1 : q_s 1 = m := funext fun τ ↦ by dsimp [q_s]; ring
    have hSC_m := schurCohn_monodromy_of_le_dampedTorres hc hm_cont hm_per hm_pos hm_mem hm_cont
      hm_per (fun _ ↦ le_rfl)
    have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
    have hplus := hSC_m.2.2 (fun t ↦ (hm_pos t).le)
      (IsPosPeriodicAE.of_pos_on_Ioo h2pi fun t _ ↦ hm_pos t)
    dsimp [F]
    rw [hq1, ← TauCeti.monodromyOp_zero_right, Matrix.det_one_sub_fin_two]
    simpa [dampedHillCompanion_def] using hplus
  obtain ⟨s₀, hs₀, hFs₀⟩ := intermediate_value_Icc zero_le_one hF_cont.continuousOn
    ⟨hF0.le, hF1.le⟩
  have hs₀_pos : 0 < s₀ := lt_of_le_of_ne hs₀.1 fun h ↦ by rw [← h] at hFs₀; linarith
  have hs₀_lt : s₀ < 1 := lt_of_le_of_ne hs₀.2 fun h ↦ by rw [h] at hFs₀; linarith
  obtain ⟨v₀, hv₀_ne, hv₀_eig⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hFs₀
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at hv₀_eig
  have hqs₀_cont : Continuous (q_s s₀) :=
    (continuous_const.mul hq_cont).add (continuous_const.mul hm_cont)
  have hqs₀_per : Function.Periodic (q_s s₀) (2 * Real.pi) := fun τ ↦ by
    dsimp [q_s]; rw [hq_per τ, hm_per τ]
  have hqs₀_le : ∀ τ, q_s s₀ τ ≤ m τ := fun τ ↦ by
    dsimp [q_s]; nlinarith [hs₀_pos.le, hs₀_lt.le, hqm τ]
  let X : ℝ → Fin 2 → ℝ :=
    fun t ↦ TauCeti.dysonSeriesLeft (fun τ ↦ dampedHillCompanion (q_s s₀) c τ) t *ᵥ v₀
  have hX_per : ∀ t, X (t + 2 * Real.pi) = X t := fun t ↦ by
    dsimp only [X]
    rw [TauCeti.dysonSeriesLeft_add_of_periodic (continuous_dampedHillCompanion hqs₀_cont c)
      (periodic_dampedHillCompanion hqs₀_per c) t, ← Matrix.mulVec_mulVec, ← hv₀_eig]
  let φ₀ : ℝ → ℝ := fun t ↦ X t 0
  let φ₀' : ℝ → ℝ := fun t ↦ X t 1
  have hφ₀_ode := fun t ↦ hasDerivAt_dampedHill_mulVec hqs₀_cont c v₀ t
  have hφ₀_cont : Continuous φ₀ :=
    continuous_iff_continuousAt.mpr fun t ↦ (hφ₀_ode t).1.continuousAt
  have hφ₀_ne : ∀ t, φ₀ t ≠ 0 := by
    intro t ht
    have ht2 : φ₀ (t + 2 * Real.pi) = 0 := by
      have h1 : φ₀ (t + 2 * Real.pi) = φ₀ t := congrFun (hX_per t) 0
      rw [h1, ht]
    have hzero := eq_zero_of_damped_hill_two_zeros hc hm_cont hm_per hm_pos hm_mem hqs₀_cont
      hqs₀_le (fun s ↦ (hφ₀_ode s).1) (fun s ↦ (hφ₀_ode s).2)
      (by linarith [Real.pi_pos] : t < t + 2 * Real.pi) (by ring_nf; rfl) ht ht2
    have h0' : φ₀' 0 = 0 := (hφ₀_ode 0).1.unique
      ((hasDerivAt_const 0 (0 : ℝ)).congr_of_eventuallyEq (Eventually.of_forall hzero))
    have hv0 : v₀ = 0 := by
      have hx0 : X 0 = v₀ := by simp [X, TauCeti.dysonSeriesLeft_zero]
      ext i; fin_cases i
      · simpa [φ₀, hx0] using hzero 0
      · simpa [φ₀', hx0] using h0'
    exact hv₀_ne hv0
  let sgn : ℝ := if 0 < φ₀ 0 then 1 else -1
  let φ : ℝ → ℝ := fun t ↦ sgn * φ₀ t
  have hφ_cont : Continuous φ := continuous_const.mul hφ₀_cont
  have hφ_0 : 0 < φ 0 := by
    dsimp [φ, sgn]; split_ifs with h0
    · linarith
    · have hlt := lt_of_le_of_ne (not_lt.mp h0) (hφ₀_ne 0); linarith
  have hφ_ne : ∀ t, φ t ≠ 0 := fun t ht ↦ hφ₀_ne t <| by
    have hsgn : sgn ≠ 0 := by dsimp [sgn]; split_ifs <;> norm_num
    exact (mul_eq_zero.mp ht).resolve_left hsgn
  have hφ_pos : ∀ t, 0 < φ t := fun t ↦ by
    by_contra hle
    have hlt : φ t < 0 := lt_of_le_of_ne (not_lt.mp hle) (hφ_ne t)
    rcases le_total 0 t with ht | ht
    · obtain ⟨r, _, hr⟩ := intermediate_value_Icc' ht hφ_cont.continuousOn ⟨hlt.le, hφ_0.le⟩
      exact hφ_ne r hr
    · obtain ⟨r, _, hr⟩ := intermediate_value_Icc ht hφ_cont.continuousOn ⟨hlt.le, hφ_0.le⟩
      exact hφ_ne r hr
  have hφ_d1 : ∀ t, HasDerivAt φ (sgn * φ₀' t) t := fun t ↦ (hφ₀_ode t).1.const_mul sgn
  have hφ_d2 : ∀ t, HasDerivAt (fun s ↦ sgn * φ₀' s)
      (-c * (sgn * φ₀' t) - q_s s₀ t * φ t) t := fun t ↦
    ((hφ₀_ode t).2.const_mul sgn).congr_deriv (by dsimp [φ]; ring)
  have hφ_per : Function.Periodic φ (2 * Real.pi) := fun t ↦ by
    dsimp [φ, φ₀]; rw [congrFun (hX_per t) 0]
  have hφ_c2 : ContDiff ℝ 2 φ :=
    contDiff_two_of_deriv hφ_d1 hφ_d2 <|
      (continuous_const.mul (continuous_iff_continuousAt.mpr fun t ↦ (hφ_d2 t).continuousAt)).sub
        (hqs₀_cont.mul hφ_cont)
  have hφ_ode : ∀ t, deriv (deriv φ) t + c * deriv φ t + q_s s₀ t * φ t = 0 := fun t ↦ by
    rw [show deriv φ = fun s ↦ sgn * φ₀' s from funext fun s ↦ (hφ_d1 s).deriv,
      (hφ_d2 t).deriv]
    ring
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  obtain ⟨t_gap, _, ht_gap⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr h2pi.le)
    ((hu_c2.continuous.sub continuous_const).continuousOn (s := Icc 0 (2 * Real.pi)))
  let δ_gap : ℝ := uMin t_gap - β
  have hδ_gap_pos : 0 < δ_gap := sub_pos.mpr (hu_mem t_gap).1
  have hu_gap : ∀ t, β + δ_gap ≤ uMin t := fun t ↦ by
    obtain ⟨k₀, hk₀⟩ := periodic_shift_mem_Icc h2pi 0 t; rw [zero_add] at hk₀
    have hle := ht_gap hk₀
    change uMin t_gap - β ≤ uMin (t - (k₀ : ℝ) * (2 * Real.pi)) - β at hle
    rw [periodic_sub_int_mul hu_per k₀ t] at hle; linarith
  obtain ⟨t_φ, _, ht_φ⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr h2pi.le)
    (hφ_c2.continuous.continuousOn (s := Icc 0 (2 * Real.pi)))
  let M_φ : ℝ := φ t_φ
  have hM_φ_pos : 0 < M_φ := hφ_pos t_φ
  have hφ_le : ∀ t, φ t ≤ M_φ := fun t ↦ by
    obtain ⟨k₀, hk₀⟩ := periodic_shift_mem_Icc h2pi 0 t; rw [zero_add] at hk₀
    rw [← periodic_sub_int_mul hφ_per k₀ t]; exact ht_φ hk₀
  obtain ⟨t_c0, _, ht_c0⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr h2pi.le)
    (((continuous_const (y := s₀)).mul (hm_cont.sub hq_cont)).continuousOn
      (s := Icc 0 (2 * Real.pi)))
  let c₀ : ℝ := s₀ * (m t_c0 - q t_c0)
  have hc₀_pos : 0 < c₀ := mul_pos hs₀_pos (sub_pos.mpr (hqm t_c0))
  have hc₀_le : ∀ t, c₀ ≤ s₀ * (m t - q t) := fun t ↦ by
    obtain ⟨k₀, hk₀⟩ := periodic_shift_mem_Icc h2pi 0 t; rw [zero_add] at hk₀
    have hle := ht_c0 hk₀
    simp only [Set.mem_ofPred_eq, Pi.mul_apply, Pi.sub_apply] at hle
    rwa [periodic_sub_int_mul hm_per k₀ t, periodic_sub_int_mul hq_per k₀ t] at hle
  have hgx_uc := ((isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).prod
    (isCompact_Icc (a := β) (b := α))).uniformContinuousOn_of_continuous
      (hgx_cont.mono fun p hp ↦ ⟨trivial, hIccU hp.2⟩)
  obtain ⟨η, hη_pos, hη_uc⟩ :=
    Metric.uniformContinuousOn_iff.mp hgx_uc (c₀ / 2) (half_pos hc₀_pos)
  let ε : ℝ := min (δ_gap / (2 * M_φ)) (η / (2 * M_φ))
  have hε_pos : 0 < ε :=
    lt_min (div_pos hδ_gap_pos (by positivity)) (div_pos hη_pos (by positivity))
  let w : ℝ → ℝ := fun t ↦ uMin t - ε * φ t
  have hw_c2 : ContDiff ℝ 2 w := hu_c2.sub (contDiff_const.mul hφ_c2)
  have hw_per : Function.Periodic w (2 * Real.pi) := fun t ↦ by
    dsimp [w]; rw [hu_per t, hφ_per t]
  have hw_mem : ∀ t, w t ∈ Icc β α := fun t ↦ by
    have h1 : ε * φ t ≤ (δ_gap / (2 * M_φ)) * M_φ :=
      mul_le_mul (min_le_left _ _) (hφ_le t) (hφ_pos t).le (by positivity)
    have h2 : (δ_gap / (2 * M_φ)) * M_φ = δ_gap / 2 := by field_simp [hM_φ_pos.ne']
    exact ⟨by linarith [hu_gap t], by linarith [(hu_mem t).2, mul_pos hε_pos (hφ_pos t)]⟩
  let h_src : ℝ → ℝ := fun t ↦ deriv (deriv w) t + c * deriv w t + g t (w t)
  have hh_cont : Continuous h_src := by
    have hdw := contDiff_one_deriv_of_two hw_c2
    have hd2w := (contDiff_one_iff_deriv.mp hdw).2
    exact (hd2w.add (continuous_const.mul hdw.continuous)).add
      (hg_c1.continuousOn.comp_continuous (continuous_id.prodMk hw_c2.continuous)
        fun t ↦ ⟨trivial, hIccU (hw_mem t)⟩)
  have hh_per : Function.Periodic h_src (2 * Real.pi) := fun t ↦ by
    dsimp [h_src]; rw [hw_per.deriv t, hw_per.deriv.deriv t, hw_per t, hg_per t]
  have hh_pos : ∀ t, 0 < h_src t := fun t ↦ by
    have hdw_fn : deriv w = fun s ↦ deriv uMin s - ε * deriv φ s := funext fun s ↦ by
      have hd := (hu_c2.differentiable (by norm_num) s).hasDerivAt.sub
        ((hφ_c2.differentiable (by norm_num) s).hasDerivAt.const_mul ε)
      exact hd.deriv
    have hdw_eq : deriv w t = deriv uMin t - ε * deriv φ t := congrFun hdw_fn t
    have hd2w_eq : deriv (deriv w) t = deriv (deriv uMin) t - ε * deriv (deriv φ) t := by
      rw [hdw_fn]
      exact (((contDiff_one_deriv_of_two hu_c2).differentiable one_ne_zero t).hasDerivAt.sub
        (((contDiff_one_deriv_of_two hφ_c2).differentiable one_ne_zero t).hasDerivAt.const_mul
          ε)).deriv
    have hlt_w : w t < uMin t := by dsimp [w]; linarith [mul_pos hε_pos (hφ_pos t)]
    obtain ⟨ξ, hξ, hmv⟩ := exists_hasDerivAt_eq_slope (fun x ↦ g t x) (fun x ↦ gx (t, x)) hlt_w
      (fun x hx ↦
        (deriv_x_eq_fderiv_uncurry (g := g) (t := t) hU hg_c1
          (hIccU ⟨(hw_mem t).1.trans hx.1,
            hx.2.trans (hu_mem t).2.le⟩)).continuousAt.continuousWithinAt)
      fun x hx ↦ deriv_x_eq_fderiv_uncurry (g := g) (t := t) hU hg_c1
        (hIccU ⟨(hw_mem t).1.trans hx.1.le, hx.2.le.trans (hu_mem t).2.le⟩)
    have hmv' : g t (uMin t) - g t (w t) = gx (t, ξ) * (ε * φ t) := by
      have hsub : uMin t - w t = ε * φ t := by dsimp [w]; ring
      rw [hmv, hsub, div_mul_cancel₀ _ (mul_pos hε_pos (hφ_pos t)).ne']
    have hsrc_id : h_src t = ε * φ t * (s₀ * (m t - q t) + (q t - gx (t, ξ))) := by
      have h_id1 : deriv (deriv w) t + c * deriv w t + g t (w t) =
          (deriv (deriv uMin) t + c * deriv uMin t + g t (uMin t)) -
            ε * (deriv (deriv φ) t + c * deriv φ t + q_s s₀ t * φ t) +
            (ε * q_s s₀ t * φ t - (g t (uMin t) - g t (w t))) := by
        rw [hd2w_eq, hdw_eq]; ring
      dsimp [h_src]; rw [h_id1, hu_ode t, hφ_ode t, hmv']; dsimp [q_s]; ring
    obtain ⟨k₀, ht₀_Icc⟩ := periodic_shift_mem_Icc h2pi 0 t
    rw [zero_add] at ht₀_Icc
    let t₀ : ℝ := t - (k₀ : ℝ) * (2 * Real.pi)
    have hξ_mem : ξ ∈ Icc β α := ⟨(hw_mem t).1.trans hξ.1.le, hξ.2.le.trans (hu_mem t).2.le⟩
    have hdist_pt : dist (t₀, uMin t) (t₀, ξ) < η := by
      rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq,
        abs_of_pos (sub_pos.mpr hξ.2)]
      have h1 : uMin t - ξ ≤ ε * φ t := by dsimp [w] at hξ; linarith [hξ.1]
      have h2 : ε * φ t ≤ (η / (2 * M_φ)) * M_φ :=
        mul_le_mul (min_le_right _ _) (hφ_le t) (hφ_pos t).le (by positivity)
      have h3 : (η / (2 * M_φ)) * M_φ = η / 2 := by field_simp [hM_φ_pos.ne']
      linarith
    have hgx_t0_u : gx (t₀, uMin t) = q t := by
      rw [hq_eq]
      exact periodic_sub_int_mul
        (fderiv_x_uncurry_periodic hU hg_c1 hg_per (hIccU (Ioo_subset_Icc_self (hu_mem t)))) k₀ t
    have hgx_t0_ξ : gx (t₀, ξ) = gx (t, ξ) :=
      periodic_sub_int_mul (fderiv_x_uncurry_periodic hU hg_c1 hg_per (hIccU hξ_mem)) k₀ t
    have hdiff_gx : |q t - gx (t, ξ)| < c₀ / 2 := by
      rw [← hgx_t0_u, ← hgx_t0_ξ]
      exact hη_uc (t₀, uMin t) ⟨ht₀_Icc, Ioo_subset_Icc_self (hu_mem t)⟩
        (t₀, ξ) ⟨ht₀_Icc, hξ_mem⟩ hdist_pt
    have hpos_fac : 0 < s₀ * (m t - q t) + (q t - gx (t, ξ)) := by
      linarith [hc₀_le t, (abs_lt.mp hdiff_gx).1]
    rw [hsrc_id]
    exact mul_pos (mul_pos hε_pos (hφ_pos t)) hpos_fac
  have hw_cont' : Continuous w := hw_c2.continuous
  let h_Tw : ℝ → ℝ := fun s ↦ m s * w s - g s (w s)
  let Tw := dampedTorresGreenOp hc hm_cont hm_per hm_pos hm_mem h_Tw
  have hTw_spec := dampedTorresGreenOp_spec hc hm_cont hm_per hm_pos hm_mem (h := h_Tw)
    ((hm_cont.mul hw_cont').sub (hg_c1.continuousOn.comp_continuous (continuous_id.prodMk hw_cont')
      fun t ↦ ⟨trivial, hIccU (hw_mem t)⟩))
    (fun t ↦ by dsimp [h_Tw]; rw [hm_per t, hw_per t, hg_per t])
  let diff := w - Tw
  have hdiff_eq : ∀ t, deriv (deriv diff) t + c * deriv diff t + m t * diff t = h_src t := by
    intro t
    have h1 : deriv diff = deriv w - deriv Tw := funext fun s ↦
      deriv_sub (hw_c2.differentiable (by norm_num) s) (hTw_spec.1.differentiable (by norm_num) s)
    have h2 : deriv (deriv diff) t = deriv (deriv w) t - deriv (deriv Tw) t := by
      rw [h1]
      exact deriv_sub ((contDiff_one_deriv_of_two hw_c2).differentiable one_ne_zero t)
        ((contDiff_one_deriv_of_two hTw_spec.1).differentiable one_ne_zero t)
    rw [h2, h1]; simp only [Pi.sub_apply, diff, h_src]; linarith [hTw_spec.2.2 t]
  have hdiff_pos :=
    (existsUnique_periodic_sol_and_pos_of_dampedTorres hc hm_cont hm_per hm_pos hm_mem
      hh_cont hh_per).2 (fun t ↦ (hh_pos t).le) ⟨0, hh_pos 0⟩ diff (hw_c2.sub hTw_spec.1)
      (hw_per.sub hTw_spec.2.1) hdiff_eq
  have hTw_le : ∀ t, Tw t ≤ w t := fun t ↦ by
    have hpos_t : 0 < w t - Tw t := hdiff_pos t
    linarith
  have hu_le_w := hseq_upper w hw_cont' hw_per hw_mem hTw_le 0
  have hcontr : uMin 0 ≤ uMin 0 - ε * φ 0 := hu_le_w
  linarith [mul_pos hε_pos (hφ_pos 0)]

private lemma exists_duffing_torres_envelope {k : ℝ≥0∞} {c α β : ℝ} (hβα : β < α)
    {U : Set ℝ} (hU : IsOpen U) (hIccU : Icc β α ⊆ U) {g : ℝ → ℝ → ℝ}
    (hg_c1 : ContDiffOn ℝ 1 (Function.uncurry g) (univ ×ˢ U))
    (hg_per : ∀ t x, g (t + 2 * Real.pi) x = g t x)
    {f : ℝ → ℝ} (hf_mem : MemDampedTorresSet k c f)
    (hg_le : ∀ᵐ t ∂Measure.restrict volume (Ioo 0 (2 * Real.pi)),
      ∀ x ∈ Icc β α, deriv (fun y ↦ g t y) x ≤ f t) :
    ∃ m : ℝ → ℝ, Continuous m ∧ Function.Periodic m (2 * Real.pi) ∧ (∀ t, 0 < m t) ∧
      MemDampedTorresSet k c m ∧
      ∀ t, ∀ x ∈ Icc β α, fderiv ℝ (Function.uncurry g) (t, x) (0, 1) < m t := by
  let gx : ℝ × ℝ → ℝ := fun p ↦ fderiv ℝ (Function.uncurry g) p (0, 1)
  have hgx_cont : ContinuousOn gx (univ ×ˢ U) := continuousOn_fderiv_x_uncurry hU hg_c1
  have hgx_per : ∀ t, ∀ x ∈ Icc β α, gx (t + 2 * Real.pi, x) = gx (t, x) := fun t x hx ↦
    fderiv_x_uncurry_periodic hU hg_c1 hg_per (hIccU hx) t
  let b : ℝ → ℝ := fun t ↦ sSup ((fun x ↦ gx (t, x)) '' Icc β α)
  have hb_cont : Continuous b := continuous_sup_Icc_of_continuousOn hβα hIccU hgx_cont hgx_per
  have hb_per : Function.Periodic b (2 * Real.pi) := fun t ↦ by
    dsimp [b]; rw [image_congr fun x hx ↦ hgx_per t x hx]
  have hbf : ∀ᵐ t ∂Measure.restrict volume (Ioo 0 (2 * Real.pi)), b t ≤ f t := by
    filter_upwards [hg_le] with t ht
    refine csSup_le ((nonempty_Icc.mpr hβα.le).image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    dsimp [gx]
    rw [← (deriv_x_eq_fderiv_uncurry (g := g) (t := t) hU hg_c1 (hIccU hx)).deriv]
    exact ht x hx
  obtain ⟨m, hm_cont, hm_per, hm_pos, hbm, hm_mem⟩ :=
    exists_continuous_periodic_gt_memDampedTorresSet hf_mem hb_cont hb_per hbf
  refine ⟨m, hm_cont, hm_per, hm_pos, hm_mem, fun t x hx ↦ ?_⟩
  have hbdd : BddAbove ((fun y ↦ gx (t, y)) '' Icc β α) :=
    isCompact_Icc.bddAbove_image
      (hgx_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        fun y hy ↦ ⟨trivial, hIccU hy⟩)
  exact (le_csSup hbdd ⟨x, hx, rfl⟩).trans_lt (hbm t)

/-- **Minimal and maximal `2π`-periodic solutions for damped Duffing equations**:
under Torres's boundary and one-sided `L^k` slope conditions, there exist extremal `2π`-periodic
`C²` solutions `uMin ≤ uMax` lying strictly inside `(β, α)`, with `M.det ∈ (0, 1)`,
`0 < 1 + M.trace + M.det`, and `0 ≤ 1 - M.trace + M.det` for both variational monodromy matrices. -/
theorem exists_extremal_periodic_sols_of_duffingTorres {k : ℝ≥0∞} {c α β : ℝ} (hc : 0 < c)
    (hβα : β < α) {U : Set ℝ} (hU : IsOpen U) (hIccU : Icc β α ⊆ U) {g : ℝ → ℝ → ℝ}
    (hg_c1 : ContDiffOn ℝ 1 (Function.uncurry g) (univ ×ˢ U))
    (hg_per : ∀ t x, g (t + 2 * Real.pi) x = g t x)
    (hg_alpha : ∀ t, 0 < g t α) (hg_beta : ∀ t, g t β < 0)
    {f : ℝ → ℝ} (hf_mem : MemDampedTorresSet k c f)
    (hg_le : ∀ᵐ t ∂Measure.restrict volume (Ioo 0 (2 * Real.pi)),
      ∀ x ∈ Icc β α, deriv (fun y ↦ g t y) x ≤ f t) :
    ∃ uMin uMax : ℝ → ℝ,
      ContDiff ℝ 2 uMin ∧ Function.Periodic uMin (2 * Real.pi) ∧ (∀ t, uMin t ∈ Ioo β α) ∧
      (∀ t, deriv (deriv uMin) t + c * deriv uMin t + g t (uMin t) = 0) ∧
      ContDiff ℝ 2 uMax ∧ Function.Periodic uMax (2 * Real.pi) ∧ (∀ t, uMax t ∈ Ioo β α) ∧
      (∀ t, deriv (deriv uMax) t + c * deriv uMax t + g t (uMax t) = 0) ∧
      (∀ t, uMin t ≤ uMax t) ∧
      (∀ u : ℝ → ℝ, ContDiff ℝ 2 u → Function.Periodic u (2 * Real.pi) →
        (∀ t, u t ∈ Icc β α) →
        (∀ t, deriv (deriv u) t + c * deriv u t + g t (u t) = 0) →
        ∀ t, uMin t ≤ u t ∧ u t ≤ uMax t) ∧
      (let M_min := TauCeti.monodromyOp (dampedHillCompanion
        (fun t ↦ deriv (fun y ↦ g t y) (uMin t)) c) (2 * Real.pi) 0
      M_min.det ∈ Ioo 0 1 ∧ 0 < 1 + M_min.trace + M_min.det ∧
        0 ≤ 1 - M_min.trace + M_min.det) ∧
      (let M_max := TauCeti.monodromyOp (dampedHillCompanion
        (fun t ↦ deriv (fun y ↦ g t y) (uMax t)) c) (2 * Real.pi) 0
      M_max.det ∈ Ioo 0 1 ∧ 0 < 1 + M_max.trace + M_max.det ∧
        0 ≤ 1 - M_max.trace + M_max.det) := by
  obtain ⟨m, hm_cont, hm_per, hm_pos, hm_mem, hm_gt⟩ :=
    exists_duffing_torres_envelope hβα hU hIccU hg_c1 hg_per hf_mem hg_le
  obtain ⟨uMin, huMin_c2, huMin_per, huMin_mem, huMin_ode, huMin_least, huMin_upper⟩ :=
    exists_minimal_periodic_sol_of_duffingTorres hc hβα hU hIccU hg_c1 hg_per hg_alpha hg_beta
      hm_cont hm_per hm_pos hm_mem hm_gt
  have hM_min := monodromy_schurCohn_nonstrict_of_minimal_duffingTorres hc hβα hU hIccU hg_c1
    hg_per hm_cont hm_per hm_pos hm_mem hm_gt huMin_c2 huMin_per huMin_mem huMin_ode huMin_upper
  let Uneg : Set ℝ := Neg.neg ⁻¹' U
  have hUneg : IsOpen Uneg := hU.preimage continuous_neg
  have hIccUneg : Icc (-α) (-β) ⊆ Uneg := fun x hx ↦
    hIccU ⟨by linarith [hx.2], by linarith [hx.1]⟩
  let gNeg : ℝ → ℝ → ℝ := fun t x ↦ -g t (-x)
  have hgNeg_c1 : ContDiffOn ℝ 1 (Function.uncurry gNeg) (univ ×ˢ Uneg) :=
    (hg_c1.comp (contDiff_fst.prodMk contDiff_snd.neg :
        ContDiff ℝ 1 fun p : ℝ × ℝ ↦ (p.1, -p.2)).contDiffOn
      fun (p : ℝ × ℝ) (hp : p ∈ univ ×ˢ Uneg) ↦ ⟨trivial, hp.2⟩).neg
  have hgNeg_per : ∀ t x, gNeg (t + 2 * Real.pi) x = gNeg t x := fun t x ↦ by
    dsimp [gNeg]; rw [hg_per t]
  have hgNeg_deriv : ∀ t x, x ∈ Uneg →
      deriv (fun y ↦ gNeg t y) x = deriv (fun y ↦ g t y) (-x) := fun t x hx ↦ by
    have hd := deriv_x_eq_fderiv_uncurry (g := g) (t := t) hU hg_c1 hx
    have hdc : HasDerivAt (fun y ↦ -g t (-y))
        (-(fderiv ℝ (Function.uncurry g) (t, -x) (0, 1) * (-1))) x :=
      (hd.comp x (hasDerivAt_id' x).neg).neg
    rw [show (-(fderiv ℝ (Function.uncurry g) (t, -x) (0, 1) * (-1))) =
      fderiv ℝ (Function.uncurry g) (t, -x) (0, 1) by ring] at hdc
    exact hdc.deriv.trans hd.deriv.symm
  have hm_gt_neg : ∀ t, ∀ x ∈ Icc (-α) (-β),
      fderiv ℝ (Function.uncurry gNeg) (t, x) (0, 1) < m t := fun t x hx ↦ by
    rw [← (deriv_x_eq_fderiv_uncurry (g := gNeg) (t := t) hUneg hgNeg_c1 (hIccUneg hx)).deriv,
      hgNeg_deriv t x (hIccUneg hx),
      (deriv_x_eq_fderiv_uncurry (g := g) (t := t) hU hg_c1
        (hIccU ⟨by linarith [hx.2], by linarith [hx.1]⟩)).deriv]
    exact hm_gt t (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
  obtain ⟨vMin, hvMin_c2, hvMin_per, hvMin_mem, hvMin_ode, hvMin_least, hvMin_upper⟩ :=
    exists_minimal_periodic_sol_of_duffingTorres hc (neg_lt_neg hβα) hUneg hIccUneg hgNeg_c1
      hgNeg_per (fun t ↦ by simp only [gNeg, neg_neg]; linarith [hg_beta t])
      (fun t ↦ by simp only [gNeg, neg_neg]; linarith [hg_alpha t])
      hm_cont hm_per hm_pos hm_mem hm_gt_neg
  have hM_vMin := monodromy_schurCohn_nonstrict_of_minimal_duffingTorres hc (neg_lt_neg hβα)
    hUneg hIccUneg hgNeg_c1 hgNeg_per hm_cont hm_per hm_pos hm_mem hm_gt_neg
    hvMin_c2 hvMin_per hvMin_mem hvMin_ode hvMin_upper
  let uMax : ℝ → ℝ := fun t ↦ -vMin t
  have huMax_ode : ∀ t, deriv (deriv uMax) t + c * deriv uMax t + g t (uMax t) = 0 := fun t ↦ by
    have hd1 : deriv uMax = fun s ↦ -deriv vMin s := funext fun _ ↦ deriv.neg
    have hd2 : deriv (deriv uMax) t = -deriv (deriv vMin) t := hd1 ▸ deriv.neg
    rw [hd2, hd1]; dsimp [uMax]; linarith [hvMin_ode t]
  have huMax_greatest : ∀ u : ℝ → ℝ, ContDiff ℝ 2 u → Function.Periodic u (2 * Real.pi) →
      (∀ t, u t ∈ Icc β α) → (∀ t, deriv (deriv u) t + c * deriv u t + g t (u t) = 0) →
      ∀ t, u t ≤ uMax t := fun u hu_c2 hu_per hu_mem hu_ode t ↦ by
    have hneg_ode : ∀ s, deriv (deriv (-u)) s + c * deriv (-u) s + gNeg s ((-u) s) = 0 :=
      fun s ↦ by
        have hd1 : deriv (-u) = fun r ↦ -deriv u r := funext fun _ ↦ deriv.neg
        rw [show deriv (deriv (-u)) s = -deriv (deriv u) s from hd1 ▸ deriv.neg, hd1]
        dsimp [gNeg]; simp only [neg_neg]; linarith [hu_ode s]
    have hv := hvMin_least (-u) hu_c2.neg (fun r ↦ by simp [hu_per r])
      (fun s ↦ show -u s ∈ Icc (-α) (-β) from
        ⟨by linarith [(hu_mem s).2], by linarith [(hu_mem s).1]⟩) hneg_ode t
    dsimp [uMax]; simp only [Pi.neg_apply] at hv; linarith
  have hM_max_eq : (fun t ↦ deriv (fun y ↦ gNeg t y) (vMin t)) =
      fun t ↦ deriv (fun y ↦ g t y) (uMax t) := funext fun t ↦
    hgNeg_deriv t (vMin t) (hIccUneg (Ioo_subset_Icc_self (hvMin_mem t)))
  refine ⟨uMin, uMax, huMin_c2, huMin_per, huMin_mem, huMin_ode, hvMin_c2.neg,
    fun t ↦ by dsimp [uMax]; rw [hvMin_per t],
    fun t ↦ ⟨by linarith [(hvMin_mem t).2], by linarith [(hvMin_mem t).1]⟩, huMax_ode,
    fun t ↦ huMax_greatest uMin huMin_c2 huMin_per
      (fun s ↦ Ioo_subset_Icc_self (huMin_mem s)) huMin_ode t,
    fun u hu_c2 hu_per hu_mem hu_ode t ↦
      ⟨huMin_least u hu_c2 hu_per hu_mem hu_ode t,
        huMax_greatest u hu_c2 hu_per hu_mem hu_ode t⟩,
    hM_min, hM_max_eq ▸ hM_vMin⟩

/-- **Poincaré orbital asymptotic stability for damped Duffing periodic orbits**: any `2π`-periodic
`C²` solution `u` of `u'' + c u' + g(t, u) = 0` taking values in `U` whose variational monodromy
matrix `M` satisfies `|M.det| < 1` and `|M.trace| < 1 + M.det` defines a locally asymptotically
stable periodic orbit `(u, u')` on `Set.Ici t₀` for every `t₀ : ℝ`. -/
theorem isNonautAsymptoticallyStableOn_duffing_of_schurCohn {c : ℝ} {U : Set ℝ} (hU : IsOpen U)
    {g : ℝ → ℝ → ℝ} (hg_c1 : ContDiffOn ℝ 1 (Function.uncurry g) (univ ×ˢ U))
    (hg_per : ∀ t x, g (t + 2 * Real.pi) x = g t x) {u : ℝ → ℝ}
    (hu_c2 : ContDiff ℝ 2 u) (hu_per : Function.Periodic u (2 * Real.pi))
    (hu_U : ∀ t ∈ Icc (0 : ℝ) (2 * Real.pi), u t ∈ U)
    (hu_ode : ∀ t, deriv (deriv u) t + c * deriv u t + g t (u t) = 0)
    (hSC : let M := TauCeti.monodromyOp (dampedHillCompanion
      (fun t ↦ deriv (fun y ↦ g t y) (u t)) c) (2 * Real.pi) 0
      |M.det| < 1 ∧ |M.trace| < 1 + M.det)
    (t₀ : ℝ) :
    IsNonautAsymptoticallyStableOn (fun t (z : ℝ × ℝ) ↦ (z.2, -c * z.2 - g t z.1))
      (fun t ↦ (u t, deriv u t)) t₀ := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  let f : ℝ → (ℝ × ℝ) → (ℝ × ℝ) := fun t z ↦ (z.2, -c * z.2 - g t z.1)
  let W : Set (ℝ × (ℝ × ℝ)) := univ ×ˢ (U ×ˢ univ)
  have hW : IsOpen W := isOpen_univ.prod (hU.prod isOpen_univ)
  have hf_c1 : ContDiffOn ℝ 1 (Function.uncurry f) W := by
    have hcomp : ContDiffOn ℝ 1 (fun q : ℝ × (ℝ × ℝ) ↦ Function.uncurry g (q.1, q.2.1)) W :=
      hg_c1.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)).contDiffOn
        fun q hq ↦ ⟨trivial, hq.2.1⟩
    exact (contDiff_snd.comp contDiff_snd).contDiffOn.prodMk
      (((contDiff_const.mul (contDiff_snd.comp contDiff_snd)).contDiffOn).sub hcomp)
  have hf_per : ∀ t z, f (t + 2 * Real.pi) z = f t z := fun t z ↦ by
    dsimp [f]; rw [hg_per t z.1]
  let xStar : ℝ → ℝ × ℝ := fun t ↦ (u t, deriv u t)
  have hxStar : IsNonautPeriodicODESol (2 * Real.pi) f xStar := by
    refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
    · dsimp [xStar]; rw [hu_per t, hu_per.deriv t]
    · have hd1 : HasDerivAt u (deriv u t) t := (hu_c2.differentiable (by norm_num) t).hasDerivAt
      have hd2 : HasDerivAt (deriv u) (-c * deriv u t - g t (u t)) t :=
        ((contDiff_one_deriv_of_two hu_c2).differentiable one_ne_zero t).hasDerivAt.congr_deriv
          (by linarith [hu_ode t])
      exact hd1.prodMk hd2
  let q : ℝ → ℝ := fun t ↦ deriv (fun y ↦ g t y) (u t)
  have hq_cont_on : ContinuousOn q (Icc 0 (2 * Real.pi)) := by
    have hgx := continuousOn_fderiv_x_uncurry hU hg_c1
    exact (hgx.comp (continuous_id.prodMk hu_c2.continuous).continuousOn
      fun t ht ↦ ⟨trivial, hu_U t ht⟩).congr fun t ht ↦
        (deriv_x_eq_fderiv_uncurry (g := g) (t := t) hU hg_c1 (hu_U t ht)).deriv
  let A₁ : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦
    Matrix.of fun i j : Fin 2 ↦
      let vec := fderiv ℝ (fun z ↦ f (projIcc 0 (2 * Real.pi) h2pi.le t) z)
        (xStar (projIcc 0 (2 * Real.pi) h2pi.le t)) (if j = 0 then (1, 0) else (0, 1))
      if i = 0 then vec.1 else vec.2
  let q_p : ℝ → ℝ := fun t ↦ q (projIcc 0 (2 * Real.pi) h2pi.le t)
  have hqp_cont : Continuous q_p :=
    hq_cont_on.comp_continuous (continuous_subtypeVal.comp (continuous_projIcc (h := h2pi.le)))
      fun t ↦ (projIcc 0 (2 * Real.pi) h2pi.le t).property
  let A₂ : ℝ → Matrix (Fin 2) (Fin 2) ℝ := dampedHillCompanion q_p c
  have hA_eq : ∀ t : ℝ, A₁ t = A₂ t := fun t ↦ by
    let s : ℝ := projIcc 0 (2 * Real.pi) h2pi.le t
    have hsU : u s ∈ U := hu_U s (projIcc 0 (2 * Real.pi) h2pi.le t).property
    have hdg := (deriv_x_eq_fderiv_uncurry (g := g) (t := s) hU hg_c1 hsU).deriv
    let qs : ℝ := deriv (fun y ↦ g s y) (u s)
    have hdg' : HasDerivAt (fun y ↦ g s y) qs (u s) := by
      dsimp [qs]; rw [hdg]; exact deriv_x_eq_fderiv_uncurry (g := g) (t := s) hU hg_c1 hsU
    have hf_s : HasFDerivAt (fun z : ℝ × ℝ ↦ f s z)
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod
          ((-c) • ContinuousLinearMap.snd ℝ ℝ ℝ -
            qs • ContinuousLinearMap.fst ℝ ℝ ℝ)) (xStar s) := by
      have h1 : HasFDerivAt (fun z : ℝ × ℝ ↦ z.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (xStar s) :=
        (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
      have h2 : HasFDerivAt (fun z : ℝ × ℝ ↦ -c * z.2)
          ((-c) • ContinuousLinearMap.snd ℝ ℝ ℝ) (xStar s) := h1.const_smul (-c)
      have h3 : HasFDerivAt (fun z : ℝ × ℝ ↦ g s z.1)
          (qs • ContinuousLinearMap.fst ℝ ℝ ℝ) (xStar s) := by
        have h3' := (hdg'.hasFDerivAt).comp (xStar s)
          (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
        refine h3'.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
        simp [smul_eq_mul, mul_comm]
      exact h1.prodMk (h2.sub h3)
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A₁, A₂, hf_s.fderiv, s, q_p, q, qs]
  have hA₁_cont : Continuous A₁ := by
    rw [show A₁ = A₂ from funext hA_eq]
    exact continuous_dampedHillCompanion hqp_cont c
  have hq_cont_all : Continuous q :=
    continuous_deriv_g_comp hU hg_c1 hu_c2.continuous fun t ↦ by
      obtain ⟨k, hk⟩ := periodic_shift_mem_Icc h2pi 0 t; rw [zero_add] at hk
      rw [← periodic_sub_int_mul hu_per k t]; exact hu_U _ hk
  have hMon_eq : TauCeti.monodromyOp A₁ (2 * Real.pi) 0 =
      TauCeti.monodromyOp (dampedHillCompanion q c) (2 * Real.pi) 0 := by
    rw [TauCeti.monodromyOp_zero_right, TauCeti.monodromyOp_zero_right]
    refine dysonSeriesLeft_eq_of_eqOn hA₁_cont (continuous_dampedHillCompanion hq_cont_all c)
      h2pi.le fun t ht ↦ ?_
    rw [hA_eq t]; dsimp [A₂]
    rw [dampedHillCompanion_def, dampedHillCompanion_def]
    simp only [q_p, projIcc_of_mem h2pi.le ht]
  exact isNonautAsymptoticallyStableOn_of_monodromy_schurCohn h2pi hW hf_c1 hf_per hxStar
    (fun t ht ↦ ⟨trivial, hu_U t ht, trivial⟩) (hMon_eq ▸ hSC.1) (hMon_eq ▸ hSC.2) t₀

/-- **Torres–Njoku–Omari existence and asymptotic stability for damped Duffing equations**:
under Torres's boundary and one-sided `L^k` slope conditions together with either variational
non-degeneracy `(1 - M).det ≠ 0` or the nonnegative-restoring condition `0 ≤ ∂_x g(t, u(t))`
with `ODE.IsPosPeriodicAE (2 * π)`, there exists a `2π`-periodic `C²` solution `u` inside
`(β, α)` whose monodromy matrix satisfies the strict Schur–Cohn inequalities and whose phase orbit
`(u, u')` is locally asymptotically stable on `Set.Ici t₀` for every `t₀ : ℝ`. -/
theorem exists_asymptoticallyStable_periodic_sol_of_duffingTorres {k : ℝ≥0∞} {c α β : ℝ}
    (hc : 0 < c) (hβα : β < α) {U : Set ℝ} (hU : IsOpen U) (hIccU : Icc β α ⊆ U)
    {g : ℝ → ℝ → ℝ} (hg_c1 : ContDiffOn ℝ 1 (Function.uncurry g) (univ ×ˢ U))
    (hg_per : ∀ t x, g (t + 2 * Real.pi) x = g t x)
    (hg_alpha : ∀ t, 0 < g t α) (hg_beta : ∀ t, g t β < 0)
    {f : ℝ → ℝ} (hf_mem : MemDampedTorresSet k c f)
    (hg_le : ∀ᵐ t ∂Measure.restrict volume (Ioo 0 (2 * Real.pi)),
      ∀ x ∈ Icc β α, deriv (fun y ↦ g t y) x ≤ f t)
    (hnondeg : ∀ u : ℝ → ℝ, ContDiff ℝ 2 u → Function.Periodic u (2 * Real.pi) →
      (∀ t, u t ∈ Ioo β α) → (∀ t, deriv (deriv u) t + c * deriv u t + g t (u t) = 0) →
      let q : ℝ → ℝ := fun t ↦ deriv (fun y ↦ g t y) (u t)
      let M := TauCeti.monodromyOp (dampedHillCompanion q c) (2 * Real.pi) 0
      (1 - M).det ≠ 0 ∨ ((∀ t, 0 ≤ q t) ∧ IsPosPeriodicAE (2 * Real.pi) q)) :
    ∃ u : ℝ → ℝ, ContDiff ℝ 2 u ∧ Function.Periodic u (2 * Real.pi) ∧ (∀ t, u t ∈ Ioo β α) ∧
      (∀ t, deriv (deriv u) t + c * deriv u t + g t (u t) = 0) ∧
      (let M := TauCeti.monodromyOp (dampedHillCompanion
        (fun t ↦ deriv (fun y ↦ g t y) (u t)) c) (2 * Real.pi) 0
      |M.det| < 1 ∧ |M.trace| < 1 + M.det) ∧
      ∀ t₀ : ℝ, IsNonautAsymptoticallyStableOn
        (fun t (z : ℝ × ℝ) ↦ (z.2, -c * z.2 - g t z.1)) (fun t ↦ (u t, deriv u t)) t₀ := by
  obtain ⟨m, hm_cont, hm_per, hm_pos, hm_mem, hm_gt⟩ :=
    exists_duffing_torres_envelope hβα hU hIccU hg_c1 hg_per hf_mem hg_le
  obtain ⟨uMin, huMin_c2, huMin_per, huMin_mem, huMin_ode, _, huMin_upper⟩ :=
    exists_minimal_periodic_sol_of_duffingTorres hc hβα hU hIccU hg_c1 hg_per hg_alpha hg_beta
      hm_cont hm_per hm_pos hm_mem hm_gt
  obtain ⟨hdet_Ioo, hplus, hminus_ge⟩ := monodromy_schurCohn_nonstrict_of_minimal_duffingTorres
    hc hβα hU hIccU hg_c1 hg_per hm_cont hm_per hm_pos hm_mem hm_gt
    huMin_c2 huMin_per huMin_mem huMin_ode huMin_upper
  let q : ℝ → ℝ := fun t ↦ deriv (fun y ↦ g t y) (uMin t)
  let M := TauCeti.monodromyOp (dampedHillCompanion q c) (2 * Real.pi) 0
  have hminus_pos : 0 < 1 - M.trace + M.det := by
    rcases hnondeg uMin huMin_c2 huMin_per huMin_mem huMin_ode with hdet_ne | ⟨hq0, hqpos⟩
    · rw [Matrix.det_one_sub_fin_two] at hdet_ne
      exact lt_of_le_of_ne hminus_ge hdet_ne.symm
    · have hq_cont : Continuous q := continuous_deriv_g_comp hU hg_c1 huMin_c2.continuous
        fun t ↦ hIccU (Ioo_subset_Icc_self (huMin_mem t))
      have hq_per : Function.Periodic q (2 * Real.pi) := fun t ↦ by
        dsimp [q]
        rw [show (fun y ↦ g (t + 2 * Real.pi) y) = fun y ↦ g t y from funext (hg_per t),
          huMin_per t]
      have hqm : ∀ t, q t ≤ m t := fun t ↦ by
        rw [show q t = fderiv ℝ (Function.uncurry g) (t, uMin t) (0, 1) from
          (deriv_x_eq_fderiv_uncurry (g := g) (t := t) hU hg_c1
            (hIccU (Ioo_subset_Icc_self (huMin_mem t)))).deriv]
        exact (hm_gt t (uMin t) (Ioo_subset_Icc_self (huMin_mem t))).le
      have hSC := schurCohn_monodromy_of_le_dampedTorres hc hm_cont hm_per hm_pos hm_mem
        hq_cont hq_per hqm
      have hM_eq : M = TauCeti.monodromyOp (fun t ↦ Matrix.of ![![(0 : ℝ), 1], ![-q t, -c]])
          (2 * Real.pi) 0 := by
        dsimp [M]; rw [show dampedHillCompanion q c = fun t ↦ Matrix.of ![![0, 1], ![-q t, -c]]
          from funext (dampedHillCompanion_def q c)]
      exact hM_eq ▸ hSC.2.2 hq0 hqpos
  have hSC_strict : |M.det| < 1 ∧ |M.trace| < 1 + M.det :=
    ⟨abs_lt.mpr ⟨by linarith [hdet_Ioo.1], hdet_Ioo.2⟩,
      abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  refine ⟨uMin, huMin_c2, huMin_per, huMin_mem, huMin_ode, hSC_strict, fun t₀ ↦ ?_⟩
  exact isNonautAsymptoticallyStableOn_duffing_of_schurCohn hU hg_c1 hg_per huMin_c2 huMin_per
    (fun t _ ↦ hIccU (Ioo_subset_Icc_self (huMin_mem t))) huMin_ode hSC_strict t₀

/-- **Intended-domain active witness (`c = 1`, `g(t, x) = (1 / 4) x + (1 / 8) cos t` on
`[-1, 1]`)**: establishes that `x'' + x' + (1 / 4) x + (1 / 8) cos t = 0` admits a `2π`-periodic
`C²` solution taking values strictly in `(-1, 1)` whose monodromy matrix satisfies the strict
Schur–Cohn inequalities and whose orbit `(u, u')` is locally asymptotically stable on `Set.Ici t₀`
for every `t₀ : ℝ`. -/
theorem witness_duffingTorres_nonaut :
    let g : ℝ → ℝ → ℝ := fun t x ↦ (1 / 4 : ℝ) * x + (1 / 8 : ℝ) * Real.cos t
    ∃ u : ℝ → ℝ, ContDiff ℝ 2 u ∧ Function.Periodic u (2 * Real.pi) ∧ (∀ t, u t ∈ Ioo (-1) 1) ∧
      (∀ t, deriv (deriv u) t + deriv u t + g t (u t) = 0) ∧
      (let M := TauCeti.monodromyOp (dampedHillCompanion
        (fun t ↦ deriv (fun y ↦ g t y) (u t)) 1) (2 * Real.pi) 0
      |M.det| < 1 ∧ |M.trace| < 1 + M.det) ∧
      ∀ t₀ : ℝ, IsNonautAsymptoticallyStableOn
        (fun t (z : ℝ × ℝ) ↦ (z.2, -z.2 - g t z.1)) (fun t ↦ (u t, deriv u t)) t₀ := by
  intro g
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  set μ_m : Measure ℝ := Measure.restrict volume (Ioo 0 (2 * Real.pi))
  have hμ_ne : μ_m ≠ 0 := by
    intro h0
    have h1 : μ_m univ = 0 := by simp [h0]
    rw [Measure.restrict_apply_univ, Real.volume_Ioo, ENNReal.ofReal_eq_zero] at h1
    linarith
  let f : ℝ → ℝ := fun _ ↦ 1 / 4
  have hf_mem : MemDampedTorresSet ⊤ 1 f := by
    refine ⟨le_top, IsPosPeriodicAE.of_pos_on_Ioo h2pi (fun _ _ ↦ by norm_num),
      memLp_const (1 / 4 : ℝ), ?_⟩
    rw [eLpNorm_exponent_top aestronglyMeasurable_const, eLpNormEssSup_const (1 / 4 : ℝ) hμ_ne]
    simp [dampedTorresBound_top]; norm_num
  have hg_c1 : ContDiffOn ℝ 1 (Function.uncurry g) (univ ×ˢ univ) :=
    ((contDiff_const.mul contDiff_snd).add
      (contDiff_const.mul (Real.contDiff_cos.comp contDiff_fst))).contDiffOn
  have hg_per : ∀ t x, g (t + 2 * Real.pi) x = g t x := fun t x ↦ by
    dsimp [g]; rw [Real.cos_add_two_pi]
  have hg_deriv : ∀ t x, deriv (fun y ↦ g t y) x = 1 / 4 := fun t x ↦ by
    have hd : HasDerivAt (fun y : ℝ ↦ (1 / 4 : ℝ) * y + (1 / 8 : ℝ) * Real.cos t) (1 / 4) x := by
      simpa only [mul_one] using ((hasDerivAt_id' x).const_mul (1 / 4 : ℝ)).add_const _
    exact hd.deriv
  obtain ⟨u, hu_c2, hu_per, hu_mem, hu_ode, hSC, hstab⟩ :=
    exists_asymptoticallyStable_periodic_sol_of_duffingTorres (by norm_num : (0 : ℝ) < 1)
      (by norm_num : (-1 : ℝ) < 1) isOpen_univ (subset_univ _) hg_c1 hg_per
      (fun t ↦ by dsimp [g]; linarith [Real.neg_one_le_cos t])
      (fun t ↦ by dsimp [g]; linarith [Real.cos_le_one t]) hf_mem
      (Eventually.of_forall fun t x _ ↦ by rw [hg_deriv t x])
      (fun u _ _ _ _ ↦ Or.inr ⟨fun t ↦ by dsimp only; rw [hg_deriv]; norm_num, by
        have hq : (fun t ↦ deriv (fun y ↦ g t y) (u t)) = fun _ ↦ 1 / 4 := funext fun t ↦
          hg_deriv t (u t)
        rw [hq]; exact IsPosPeriodicAE.of_pos_on_Ioo h2pi fun _ _ ↦ by norm_num⟩)
  refine ⟨u, hu_c2, hu_per, hu_mem, fun t ↦ ?_, hSC, fun t₀ ↦ ?_⟩
  · simpa only [one_mul] using hu_ode t
  · simpa only [neg_one_mul, one_mul] using hstab t₀

end DuffingExistenceAndStability

end ODE
