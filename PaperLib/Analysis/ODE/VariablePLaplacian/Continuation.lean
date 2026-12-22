/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.VariablePLaplacian.PhiLaplacian
public import PaperLib.Analysis.ODE.VariablePLaplacian.PeriodicC1Space
public import PaperLib.Analysis.ODE.VariablePLaplacian.ZeroMeanSobolev
public import PaperLib.Dynamics.FixedPoints.LeraySchauderIndex
public import PaperLib.Dynamics.FixedPoints.RealDegree
public import Mathlib.MeasureTheory.Function.UniformIntegrable

import PaperLib.Dynamics.FixedPoints.EuclideanDegree
import PaperLib.Dynamics.FixedPoints.FixedPointIndex
import PaperLib.Dynamics.FixedPoints.IntervalDegree
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.MeasureTheory.Function.UniformIntegrable
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Continuation Theorem for Periodic Variable-Exponent $p(t)$-Laplacian Equations

This module develops the topological continuation framework for $T$-periodic variable-exponent
$p(t)$-Laplacian differential equations $(\phi_{p(t)}(u'(t)))' = \ell(t, u(t), u'(t))$ on
$[0, T]$ with $p(0) = p(T)$:

1. **Carathéodory periodic solutions and classical regularity**:
   `PaperLib.ODE.IsPeriodicPLaplacianSol`, its Volterra integral equivalence
   `PaperLib.ODE.isPeriodicPLaplacianSol_iff_integral`, the necessary mean-zero condition
   `PaperLib.ODE.integral_eq_zero_of_isPeriodicPLaplacianSol`, and classical everywhere
   differentiability `PaperLib.ODE.hasDerivWithinAt_phiPower_of_continuousOn`.
2. **Zero-mean normalization shift `PaperLib.ODE.vplShift`**: existence, uniqueness, order bounds,
   translation equivariance, oddness, monotonicity, and $1$-Lipschitz continuity.
3. **Nemytskii operator, projections, uniform integrability, and compact inverse $K$**:
   `PaperLib.ODE.nemytskiiFun`, `PaperLib.ODE.meanProjQ`,
   `PaperLib.ODE.uniformIntegrable_image_nemytskii_of_bounded`, and `PaperLib.ODE.vplInvOp`.
4. **Fixed-point reformulation, continuation theorem, and witnesses**:
   `PaperLib.ODE.vplFixedPointOp`, `PaperLib.ODE.vplHomotopyOp`,
   `PaperLib.ODE.exists_periodicPLaplacianSol_of_brouwerDegree_ne_zero`,
   `PaperLib.ODE.exists_periodicPLaplacianSol_ball_of_sign_change`, and concrete witnesses.

## References

* Petru Jebelean, Jean Mawhin, Calin Serban, *Periodic solutions for p(t)-Lienard equations with
  a singular nonlinearity of attractive type*, arXiv:2506.04927 (2025) (CC BY 4.0). -/

public section

open Filter Function MeasureTheory Set Topology
open scoped Pointwise

namespace PaperLib.ODE

/-! ### Part 1: Carathéodory Periodic Solutions and Classical Regularity -/
section CaratheodorySolutions
/-- A function $u \in C_T^1$ is a Carathéodory periodic solution of
$(\phi_{p(t)}(u'(t)))' = \ell(t, u(t), u'(t))$ on $[0, T]$ if $0 \le T$,
$t \mapsto \phi_{p(t)}(u'(t))$ is absolutely continuous on $[0, T]$, and its derivative equals
$\ell(t, u(t), u'(t))$ for Lebesgue-almost every $t \in [0, T]$. -/
@[expose] def IsPeriodicPLaplacianSol (T : ℝ) (p : ℝ → ℝ) (ℓ : ℝ → ℝ → ℝ → ℝ)
    (u : PeriodicC1 T) : Prop := ∃ hT : 0 ≤ T,
    AbsolutelyContinuousOnInterval (fun t ↦ phiPower (p t) (u.derivVal hT t)) 0 T ∧
    ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Icc 0 T),
      HasDerivAt (fun s ↦ phiPower (p s) (u.derivVal hT s)) (ℓ t (u.val hT t) (u.derivVal hT t)) t
/-- Definitional unfolding of `PaperLib.ODE.IsPeriodicPLaplacianSol`. -/
theorem isPeriodicPLaplacianSol_def (T : ℝ) (p : ℝ → ℝ) (ℓ : ℝ → ℝ → ℝ → ℝ)
    (u : PeriodicC1 T) : IsPeriodicPLaplacianSol T p ℓ u = (∃ hT : 0 ≤ T,
        AbsolutelyContinuousOnInterval (fun t ↦ phiPower (p t) (u.derivVal hT t)) 0 T ∧
        ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Icc 0 T),
          HasDerivAt (fun s ↦ phiPower (p s) (u.derivVal hT s))
            (ℓ t (u.val hT t) (u.derivVal hT t)) t) := by rfl
/-- Characterization of Carathéodory periodic solutions via the Volterra integral equation on
$[0, T]$. -/
theorem isPeriodicPLaplacianSol_iff_integral {T : ℝ} (hT : 0 < T) {p : ℝ → ℝ}
    {ℓ : ℝ → ℝ → ℝ → ℝ} (hℓ : IsCaratheodoryOn T ℓ) (u : PeriodicC1 T) :
    IsPeriodicPLaplacianSol T p ℓ u ↔ ∀ t ∈ Set.Icc 0 T,
        phiPower (p t) (u.derivVal hT.le t) = phiPower (p 0) (u.derivVal hT.le 0) +
            ∫ s in (0 : ℝ)..t, ℓ s (u.val hT.le s) (u.derivVal hT.le s) := by
  let g : ℝ → ℝ := fun s ↦ ℓ s (u.val hT.le s) (u.derivVal hT.le s)
  have hg_int : IntervalIntegrable g volume 0 T :=
    hℓ.intervalIntegrable_comp hT.le (u.continuous_val hT.le).continuousOn
      (u.continuous_derivVal hT.le).continuousOn
  constructor
  · rintro ⟨_, hac, hae⟩ t ht; have hae' : ∀ᵐ s, s ∈ uIoc 0 t →
        HasDerivAt (fun r ↦ phiPower (p r) (u.derivVal hT.le r)) (g s) s := by
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hae] with s hs hs_ioc
      rw [uIoc_of_le ht.1] at hs_ioc; exact hs ⟨hs_ioc.1.le, hs_ioc.2.trans ht.2⟩
    have hftc := (hac.mono (by
      rw [uIcc_of_le hT.le, uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2)
      ).integral_eq_sub_of_ae_hasDerivAt hae'
    change ∫ s in (0 : ℝ)..t, g s =
      phiPower (p t) (u.derivVal hT.le t) - phiPower (p 0) (u.derivVal hT.le 0) at hftc
    linarith
  · intro heq
    refine ⟨hT.le, (((LipschitzWith.const (phiPower (p 0) (u.derivVal hT.le 0))).lipschitzOnWith
      ).absolutelyContinuousOnInterval.add
      (hg_int.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)).congr
      fun t ht ↦ by rw [uIcc_of_le hT.le] at ht; exact (heq t ht).symm, ?_⟩
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [IntervalIntegrable.ae_hasDerivAt_integral hg_int,
      (by simp [ae_iff, measure_singleton] : ∀ᵐ t, t ≠ (0 : ℝ)),
      (by simp [ae_iff, measure_singleton] : ∀ᵐ t, t ≠ T)] with t hdt ht0 htT ht_mem
    refine ((hdt (by rw [uIcc_of_le hT.le]; exact ht_mem) 0 left_mem_uIcc).const_add
      (phiPower (p 0) (u.derivVal hT.le 0))).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds (lt_of_le_of_ne ht_mem.1 ht0.symm)
      (lt_of_le_of_ne ht_mem.2 htT)] with r hr
    exact heq r (Ioo_subset_Icc_self hr)
/-- Necessary zero-mean condition for periodic solutions: if $u$ solves
$(\phi_{p(t)}(u'(t)))' = \ell(t, u(t), u'(t))$ on $[0, T]$ and $p(0) = p(T)$, then
$\int_0^T \ell(s, u(s), u'(s))\,ds = 0$. -/
theorem integral_eq_zero_of_isPeriodicPLaplacianSol {T : ℝ} (hT : 0 < T) {p : ℝ → ℝ}
    {ℓ : ℝ → ℝ → ℝ → ℝ} (hℓ : IsCaratheodoryOn T ℓ) (hp_per : p 0 = p T)
    {u : PeriodicC1 T} (hsol : IsPeriodicPLaplacianSol T p ℓ u) :
    ∫ s in (0 : ℝ)..T, ℓ s (u.val hT.le s) (u.derivVal hT.le s) = 0 := by
  have h := (isPeriodicPLaplacianSol_iff_integral hT hℓ u).mp hsol T (right_mem_Icc.mpr hT.le)
  rw [← hp_per, ← u.derivVal_zero_eq_derivVal_T hT.le] at h; linarith
/-- Classical regularity: if $\ell$ is jointly continuous on $[0, T] \times \mathbb{R}^2$ and
$u$ is a Carathéodory periodic solution on $[0, T]$, then $t \mapsto \phi_{p(t)}(u'(t))$ is
everywhere differentiable within $[0, T]$ with derivative $\ell(t, u(t), u'(t))$. -/
theorem hasDerivWithinAt_phiPower_of_continuousOn {T : ℝ} (hT : 0 < T) {p : ℝ → ℝ}
    {ℓ : ℝ → ℝ → ℝ → ℝ}
    (hcont : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ ℓ q.1 q.2.1 q.2.2) (Set.Icc 0 T ×ˢ Set.univ))
    {u : PeriodicC1 T} (hsol : IsPeriodicPLaplacianSol T p ℓ u) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    HasDerivWithinAt (fun s ↦ phiPower (p s) (u.derivVal hT.le s))
      (ℓ t (u.val hT.le t) (u.derivVal hT.le t)) (Set.Icc 0 T) t := by
  have hℓ := isCaratheodoryOn_of_continuousOn hcont
  let g : ℝ → ℝ := fun s ↦ ℓ s (u.val hT.le s) (u.derivVal hT.le s)
  have hg_cont : ContinuousOn g (Set.Icc 0 T) :=
    hcont.comp (continuousOn_id.prodMk ((u.continuous_val hT.le).continuousOn.prodMk
      (u.continuous_derivVal hT.le).continuousOn)) fun _ hs ↦ ⟨hs, trivial⟩
  let gMap : C(Set.Icc (0 : ℝ) T, ℝ) := ⟨fun s : Set.Icc (0 : ℝ) T ↦ g s.val, hg_cont.domRestrict⟩
  have hgExt_cont : Continuous (Set.IccExtend hT.le gMap) :=
    continuous_IccExtend_iff.mpr gMap.continuous
  have hprim : HasDerivAt (fun s ↦ phiPower (p 0) (u.derivVal hT.le 0) +
      ∫ r in (0 : ℝ)..s, Set.IccExtend hT.le gMap r) (Set.IccExtend hT.le gMap t) t := by
    simpa using (intervalIntegral.integral_hasDerivAt_right
      (hgExt_cont.intervalIntegrable 0 t) (hgExt_cont.stronglyMeasurableAtFilter volume (𝓝 t))
      hgExt_cont.continuousAt).const_add (phiPower (p 0) (u.derivVal hT.le 0))
  have hint_eq : ∀ s ∈ Set.Icc 0 T,
      phiPower (p 0) (u.derivVal hT.le 0) + ∫ r in (0 : ℝ)..s, Set.IccExtend hT.le gMap r =
        phiPower (p s) (u.derivVal hT.le s) := fun s hs ↦ by
    have hcongr : ∫ r in (0 : ℝ)..s, Set.IccExtend hT.le gMap r = ∫ r in (0 : ℝ)..s, g r :=
      intervalIntegral.integral_congr fun r hr ↦ by
        rw [uIcc_of_le hs.1] at hr; exact Set.IccExtend_of_mem hT.le gMap ⟨hr.1, hr.2.trans hs.2⟩
    rw [hcongr, ← (isPeriodicPLaplacianSol_iff_integral hT hℓ u).mp hsol s hs]
  rw [Set.IccExtend_of_mem hT.le gMap ht] at hprim
  exact hprim.hasDerivWithinAt.congr (fun s hs ↦ (hint_eq s hs).symm) (hint_eq t ht).symm
end CaratheodorySolutions

/-! ### Part 2: Zero-Mean Normalization Shift `vplShift` -/

section VplShift
private noncomputable def shiftIntegral (T : ℝ) (p w : ℝ → ℝ) (c : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T, phiPower (conjExp (p t)) (w t - c)
private lemma intervalIntegrable_shiftIntegrand {T : ℝ} (hT : 0 < T) {p w : ℝ → ℝ}
    (hp_cont : ContinuousOn p (Set.Icc 0 T)) (hp : ∀ t ∈ Set.Icc 0 T, 1 < p t)
    (hw_cont : ContinuousOn w (Set.Icc 0 T)) (c : ℝ) :
    IntervalIntegrable (fun t ↦ phiPower (conjExp (p t)) (w t - c)) volume 0 T :=
  (continuousOn_phiPower_conjExp_comp hp_cont hp
    (hw_cont.sub continuousOn_const)).intervalIntegrable_of_Icc hT.le
private lemma strictAnti_shiftIntegral {T : ℝ} (hT : 0 < T) {p w : ℝ → ℝ}
    (hp_cont : ContinuousOn p (Set.Icc 0 T)) (hp : ∀ t ∈ Set.Icc 0 T, 1 < p t)
    (hw_cont : ContinuousOn w (Set.Icc 0 T)) : StrictAnti (shiftIntegral T p w) := fun _ _ hc ↦
  intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hT
    (continuousOn_phiPower_conjExp_comp hp_cont hp (hw_cont.sub continuousOn_const))
    (continuousOn_phiPower_conjExp_comp hp_cont hp (hw_cont.sub continuousOn_const))
    (fun t ht ↦ (strictMono_phiPower (one_lt_conjExp (hp t (Ioc_subset_Icc_self ht)))
      ).le_iff_le.mpr (by linarith)) ⟨0, left_mem_Icc.mpr hT.le,
      strictMono_phiPower (one_lt_conjExp (hp 0 (left_mem_Icc.mpr hT.le))) (by linarith)⟩
private lemma continuous_shiftIntegral {T : ℝ} (hT : 0 < T) {p w : ℝ → ℝ}
    (hp_cont : ContinuousOn p (Set.Icc 0 T)) (hp : ∀ t ∈ Set.Icc 0 T, 1 < p t)
    (hw_cont : ContinuousOn w (Set.Icc 0 T)) : Continuous (shiftIntegral T p w) := by
  rw [continuous_iff_continuousAt]; intro c₀; rw [Metric.continuousAt_iff]; intro ε hε
  let K : Set (ℝ × ℝ) := Set.Icc 0 T ×ˢ Set.Icc (c₀ - 1) (c₀ + 1)
  have hG_cont : ContinuousOn (fun q : ℝ × ℝ ↦ phiPower (conjExp (p q.1)) (w q.1 - q.2)) K :=
    continuousOn_phiPower_conjExp_comp (hp_cont.comp continuousOn_fst fun _ (hq : _ ∈ K) ↦ hq.1)
      (fun q hq ↦ hp q.1 hq.1)
      ((hw_cont.comp continuousOn_fst fun _ (hq : _ ∈ K) ↦ hq.1).sub continuousOn_snd)
  obtain ⟨δ₁, hδ₁_pos, hunif⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hG_cont)
    (ε / T) (div_pos hε hT)
  refine ⟨min 1 δ₁, lt_min zero_lt_one hδ₁_pos, fun {c} hc ↦ ?_⟩; rw [Real.dist_eq] at hc ⊢
  have hc_lt1 : |c - c₀| < 1 := hc.trans_le (min_le_left _ _)
  rw [shiftIntegral, shiftIntegral, ← intervalIntegral.integral_sub
    (intervalIntegrable_shiftIntegrand hT hp_cont hp hw_cont c)
    (intervalIntegrable_shiftIntegrand hT hp_cont hp hw_cont c₀)]
  obtain ⟨t₀, ht₀, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hT.le)
    ((continuousOn_phiPower_conjExp_comp hp_cont hp (hw_cont.sub continuousOn_const)).sub
      (continuousOn_phiPower_conjExp_comp hp_cont hp (hw_cont.sub continuousOn_const))).abs
  have hint' := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun t ↦ phiPower (conjExp (p t)) (w t - c) - phiPower (conjExp (p t)) (w t - c₀))
    (C := |phiPower (conjExp (p t₀)) (w t₀ - c) - phiPower (conjExp (p t₀)) (w t₀ - c₀)|)
    fun t ht ↦ by rw [uIoc_of_le hT.le] at ht; exact hmax (Ioc_subset_Icc_self ht)
  rw [Real.norm_eq_abs, sub_zero, abs_of_pos hT] at hint'
  exact hint'.trans_lt ((mul_lt_mul_of_pos_right
    (hunif (t₀, c) ⟨ht₀, ⟨by linarith [(abs_lt.mp hc_lt1).1], by linarith [(abs_lt.mp hc_lt1).2]⟩⟩
      (t₀, c₀) ⟨ht₀, ⟨by linarith, by linarith⟩⟩
      (by rw [Prod.dist_eq, dist_self, Real.dist_eq, max_eq_right (abs_nonneg _)]
          exact hc.trans_le (min_le_right _ _))) hT).trans_eq (div_mul_cancel₀ _ hT.ne'))
private lemma shiftIntegral_nonpos_of_forall_le {T b : ℝ} (hT : 0 < T) {p w : ℝ → ℝ}
    (hp : ∀ t ∈ Set.Icc 0 T, 1 < p t) (hle : ∀ t ∈ Set.Icc 0 T, w t ≤ b) :
    shiftIntegral T p w b ≤ 0 := by
  have hnonneg : 0 ≤ ∫ t in (0 : ℝ)..T, phiPower (conjExp (p t)) (b - w t) :=
    intervalIntegral.integral_nonneg hT.le fun t ht ↦
      (phiPower_nonneg_iff (one_lt_conjExp (hp t ht))).mpr (sub_nonneg.mpr (hle t ht))
  have hneg_eq : shiftIntegral T p w b =
      -∫ t in (0 : ℝ)..T, phiPower (conjExp (p t)) (b - w t) := by
    dsimp [shiftIntegral]; rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun t _ ↦ by
      rw [show w t - b = -(b - w t) by ring, phiPower_neg]
  linarith

/-- Existence and uniqueness of the zero-mean normalization shift $c \in \mathbb{R}$ solving
$\int_0^T \phi_{p(t)'}(w(t) - c)\,dt = 0$ for any $w \in C([0, T])$. -/
theorem existsUnique_vplShift {T : ℝ} (hT : 0 < T) {p w : ℝ → ℝ}
    (hp_cont : ContinuousOn p (Set.Icc 0 T)) (hp : ∀ t ∈ Set.Icc 0 T, 1 < p t)
    (hw_cont : ContinuousOn w (Set.Icc 0 T)) :
    ∃! c : ℝ, ∫ t in (0 : ℝ)..T, phiPower (conjExp (p t)) (w t - c) = 0 := by
  have hne : (Set.Icc 0 T).Nonempty := nonempty_Icc.mpr hT.le
  obtain ⟨t_min, _, hmin⟩ := isCompact_Icc.exists_isMinOn hne hw_cont
  obtain ⟨t_max, ht_max, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hw_cont
  have hFa : 0 ≤ shiftIntegral T p w (w t_min) :=
    intervalIntegral.integral_nonneg hT.le fun t ht ↦
      (phiPower_nonneg_iff (one_lt_conjExp (hp t ht))).mpr (sub_nonneg.mpr (hmin ht))
  obtain ⟨c, _, hc⟩ := intermediate_value_Icc' (hmin ht_max)
    (continuous_shiftIntegral hT hp_cont hp hw_cont).continuousOn
    ⟨shiftIntegral_nonpos_of_forall_le hT hp fun t ht ↦ hmax ht, hFa⟩
  exact ⟨c, hc, fun c' hc' ↦
    (strictAnti_shiftIntegral hT hp_cont hp hw_cont).injective (hc'.trans hc.symm)⟩

/-- The zero-mean normalization shift `PaperLib.ODE.vplShift T p w : ℝ`, defined as the unique real
number $c$ solving $\int_0^T \phi_{p(t)'}(w(t) - c)\,dt = 0$ when $T > 0$, $p \in C([0, T];
(1, \infty))$, and $w \in C([0, T])$, and `0` otherwise. -/
noncomputable def vplShift (T : ℝ) (p w : ℝ → ℝ) : ℝ :=
  @dite ℝ (0 < T ∧ ContinuousOn p (Set.Icc 0 T) ∧ (∀ t ∈ Set.Icc 0 T, 1 < p t) ∧
    ContinuousOn w (Set.Icc 0 T)) (Classical.propDecidable _)
    (fun h ↦ (existsUnique_vplShift h.1 h.2.1 h.2.2.1 h.2.2.2).exists.choose) (fun _ ↦ 0)

/-- Definitional characterization of `PaperLib.ODE.vplShift` on its valid parameter domain. -/
theorem vplShift_def {T : ℝ} (hT : 0 < T) {p w : ℝ → ℝ}
    (hp_cont : ContinuousOn p (Set.Icc 0 T)) (hp : ∀ t ∈ Set.Icc 0 T, 1 < p t)
    (hw_cont : ContinuousOn w (Set.Icc 0 T)) :
    vplShift T p w = (existsUnique_vplShift hT hp_cont hp hw_cont).exists.choose := by
  classical
  have hv : 0 < T ∧ ContinuousOn p (Set.Icc 0 T) ∧ (∀ t ∈ Set.Icc 0 T, 1 < p t) ∧
      ContinuousOn w (Set.Icc 0 T) := ⟨hT, hp_cont, hp, hw_cont⟩
  dsimp only [vplShift]; split_ifs; rfl

/-- Defining integral equation $\int_0^T \phi_{p(t)'}(w(t) - \mathrm{vplShift}(T, p, w))\,dt = 0$.
-/
theorem vplShift_spec {T : ℝ} (hT : 0 < T) {p w : ℝ → ℝ}
    (hp_cont : ContinuousOn p (Set.Icc 0 T)) (hp : ∀ t ∈ Set.Icc 0 T, 1 < p t)
    (hw_cont : ContinuousOn w (Set.Icc 0 T)) :
    ∫ t in (0 : ℝ)..T, phiPower (conjExp (p t)) (w t - vplShift T p w) = 0 := by
  rw [vplShift_def hT hp_cont hp hw_cont]
  exact (existsUnique_vplShift hT hp_cont hp hw_cont).exists.choose_spec

/-- Uniqueness characterization: any $c \in \mathbb{R}$ satisfying
$\int_0^T \phi_{p(t)'}(w(t) - c)\,dt = 0$ equals `PaperLib.ODE.vplShift T p w`. -/
theorem vplShift_eq_of_integral_eq_zero {T c : ℝ} (hT : 0 < T) {p w : ℝ → ℝ}
    (hp_cont : ContinuousOn p (Set.Icc 0 T)) (hp : ∀ t ∈ Set.Icc 0 T, 1 < p t)
    (hw_cont : ContinuousOn w (Set.Icc 0 T))
    (hc : ∫ t in (0 : ℝ)..T, phiPower (conjExp (p t)) (w t - c) = 0) : vplShift T p w = c :=
  (existsUnique_vplShift hT hp_cont hp hw_cont).unique (vplShift_spec hT hp_cont hp hw_cont) hc
private lemma vplShift_congr {T : ℝ} (hT : 0 < T) {p w₁ w₂ : ℝ → ℝ}
    (hp_cont : ContinuousOn p (Set.Icc 0 T)) (hp : ∀ t ∈ Set.Icc 0 T, 1 < p t)
    (hw₁ : ContinuousOn w₁ (Set.Icc 0 T)) (heq : Set.EqOn w₁ w₂ (Set.Icc 0 T)) :
    vplShift T p w₁ = vplShift T p w₂ :=
  (vplShift_eq_of_integral_eq_zero hT hp_cont hp (hw₁.congr fun _ ht ↦ (heq ht).symm)
    ((intervalIntegral.integral_congr fun t ht ↦ by
      rw [uIcc_of_le hT.le] at ht; rw [heq ht]).trans (vplShift_spec hT hp_cont hp hw₁))).symm

/-- Lower bound on `PaperLib.ODE.vplShift`: if $a \le w(t)$ on $[0, T]$, then
$a \le \mathrm{vplShift}(T, p, w)$. -/
theorem le_vplShift_of_forall_le {T a : ℝ} (hT : 0 < T) {p w : ℝ → ℝ}
    (hp_cont : ContinuousOn p (Set.Icc 0 T)) (hp : ∀ t ∈ Set.Icc 0 T, 1 < p t)
    (hw_cont : ContinuousOn w (Set.Icc 0 T)) (hle : ∀ t ∈ Set.Icc 0 T, a ≤ w t) :
    a ≤ vplShift T p w := by
  have hFa : 0 ≤ shiftIntegral T p w a := intervalIntegral.integral_nonneg hT.le fun t ht ↦
    (phiPower_nonneg_iff (one_lt_conjExp (hp t ht))).mpr (sub_nonneg.mpr (hle t ht))
  have hFc : shiftIntegral T p w (vplShift T p w) = 0 := vplShift_spec hT hp_cont hp hw_cont
  exact (strictAnti_shiftIntegral hT hp_cont hp hw_cont).le_iff_ge.mp (hFc ▸ hFa)

/-- Upper bound on `PaperLib.ODE.vplShift`: if $w(t) \le b$ on $[0, T]$, then
$\mathrm{vplShift}(T, p, w) \le b$. -/
theorem vplShift_le_of_forall_ge {T b : ℝ} (hT : 0 < T) {p w : ℝ → ℝ}
    (hp_cont : ContinuousOn p (Set.Icc 0 T)) (hp : ∀ t ∈ Set.Icc 0 T, 1 < p t)
    (hw_cont : ContinuousOn w (Set.Icc 0 T)) (hle : ∀ t ∈ Set.Icc 0 T, w t ≤ b) :
    vplShift T p w ≤ b := by
  have hFc : shiftIntegral T p w (vplShift T p w) = 0 := vplShift_spec hT hp_cont hp hw_cont
  exact (strictAnti_shiftIntegral hT hp_cont hp hw_cont).le_iff_ge.mp
    (hFc.symm ▸ shiftIntegral_nonpos_of_forall_le hT hp hle)

/-- Absolute-value bound on `PaperLib.ODE.vplShift` from a uniform bound on $[0, T]$. -/
theorem abs_vplShift_le_of_forall_abs_le {T M : ℝ} (hT : 0 < T) {p w : ℝ → ℝ}
    (hp_cont : ContinuousOn p (Set.Icc 0 T)) (hp : ∀ t ∈ Set.Icc 0 T, 1 < p t)
    (hw_cont : ContinuousOn w (Set.Icc 0 T)) (hle : ∀ t ∈ Set.Icc 0 T, |w t| ≤ M) :
    |vplShift T p w| ≤ M :=
  abs_le.mpr ⟨le_vplShift_of_forall_le hT hp_cont hp hw_cont fun t ht ↦ (abs_le.mp (hle t ht)).1,
    vplShift_le_of_forall_ge hT hp_cont hp hw_cont fun t ht ↦ (abs_le.mp (hle t ht)).2⟩

/-- Shift of a constant function: $\mathrm{vplShift}(T, p, a) = a$. -/
theorem vplShift_const {T a : ℝ} (hT : 0 < T) {p : ℝ → ℝ}
    (hp_cont : ContinuousOn p (Set.Icc 0 T)) (hp : ∀ t ∈ Set.Icc 0 T, 1 < p t) :
    vplShift T p (fun _ ↦ a) = a :=
  vplShift_eq_of_integral_eq_zero hT hp_cont hp continuousOn_const (by simp)

/-- Translation equivariance: $\mathrm{vplShift}(T, p, w + a) = \mathrm{vplShift}(T, p, w) + a$. -/
theorem vplShift_add_const {T a : ℝ} (hT : 0 < T) {p w : ℝ → ℝ}
    (hp_cont : ContinuousOn p (Set.Icc 0 T)) (hp : ∀ t ∈ Set.Icc 0 T, 1 < p t)
    (hw_cont : ContinuousOn w (Set.Icc 0 T)) :
    vplShift T p (fun t ↦ w t + a) = vplShift T p w + a :=
  vplShift_eq_of_integral_eq_zero hT hp_cont hp (hw_cont.add continuousOn_const)
    ((intervalIntegral.integral_congr fun t _ ↦ by
      rw [show w t + a - (vplShift T p w + a) = w t - vplShift T p w by ring]).trans
      (vplShift_spec hT hp_cont hp hw_cont))

/-- Oddness of `PaperLib.ODE.vplShift`:
$\mathrm{vplShift}(T, p, -w) = -\mathrm{vplShift}(T, p, w)$. -/
theorem vplShift_neg {T : ℝ} (hT : 0 < T) {p w : ℝ → ℝ}
    (hp_cont : ContinuousOn p (Set.Icc 0 T)) (hp : ∀ t ∈ Set.Icc 0 T, 1 < p t)
    (hw_cont : ContinuousOn w (Set.Icc 0 T)) : vplShift T p (fun t ↦ -w t) = -vplShift T p w :=
  vplShift_eq_of_integral_eq_zero hT hp_cont hp hw_cont.neg
    ((intervalIntegral.integral_congr fun t _ ↦ by
      rw [show -w t - -vplShift T p w = -(w t - vplShift T p w) by ring, phiPower_neg]).trans
      (by rw [intervalIntegral.integral_neg, vplShift_spec hT hp_cont hp hw_cont, neg_zero]))

/-- Monotonicity of `PaperLib.ODE.vplShift`: if $w_1 \le w_2$ on $[0, T]$, then
$\mathrm{vplShift}(T, p, w_1) \le \mathrm{vplShift}(T, p, w_2)$. -/
theorem vplShift_mono {T : ℝ} (hT : 0 < T) {p w₁ w₂ : ℝ → ℝ}
    (hp_cont : ContinuousOn p (Set.Icc 0 T)) (hp : ∀ t ∈ Set.Icc 0 T, 1 < p t)
    (hw₁ : ContinuousOn w₁ (Set.Icc 0 T)) (hw₂ : ContinuousOn w₂ (Set.Icc 0 T))
    (hle : ∀ t ∈ Set.Icc 0 T, w₁ t ≤ w₂ t) : vplShift T p w₁ ≤ vplShift T p w₂ := by
  by_contra! hgt
  have hlt_int := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hT
    (continuousOn_phiPower_conjExp_comp hp_cont hp
      (hw₁.sub (continuousOn_const (c := vplShift T p w₁))))
    (continuousOn_phiPower_conjExp_comp hp_cont hp
      (hw₂.sub (continuousOn_const (c := vplShift T p w₂))))
    (fun t ht ↦ (strictMono_phiPower (one_lt_conjExp (hp t (Ioc_subset_Icc_self ht)))
      ).le_iff_le.mpr (by dsimp only [Pi.sub_apply]; linarith [hle t (Ioc_subset_Icc_self ht)]))
    ⟨0, left_mem_Icc.mpr hT.le,
      strictMono_phiPower (one_lt_conjExp (hp 0 (left_mem_Icc.mpr hT.le)))
        (by dsimp only [Pi.sub_apply]; linarith [hle 0 (left_mem_Icc.mpr hT.le)])⟩
  dsimp only [Pi.sub_apply] at hlt_int
  rw [vplShift_spec hT hp_cont hp hw₁, vplShift_spec hT hp_cont hp hw₂] at hlt_int
  exact lt_irrefl 0 hlt_int

/-- $1$-Lipschitz continuity of `PaperLib.ODE.vplShift` in the supremum norm on $[0, T]$. -/
theorem abs_vplShift_sub_le {T M : ℝ} (hT : 0 < T) {p w₁ w₂ : ℝ → ℝ}
    (hp_cont : ContinuousOn p (Set.Icc 0 T)) (hp : ∀ t ∈ Set.Icc 0 T, 1 < p t)
    (hw₁ : ContinuousOn w₁ (Set.Icc 0 T)) (hw₂ : ContinuousOn w₂ (Set.Icc 0 T))
    (hdiff : ∀ t ∈ Set.Icc 0 T, |w₁ t - w₂ t| ≤ M) : |vplShift T p w₁ - vplShift T p w₂| ≤ M := by
  have h1 := vplShift_mono hT hp_cont hp (hw₂.add (continuousOn_const (c := -M))) hw₁
    fun t ht ↦ by dsimp only [Pi.add_apply]; linarith [(abs_le.mp (hdiff t ht)).1]
  have h2 := vplShift_mono hT hp_cont hp hw₁ (hw₂.add (continuousOn_const (c := M)))
    fun t ht ↦ by dsimp only [Pi.add_apply]; linarith [(abs_le.mp (hdiff t ht)).2]
  dsimp only [Pi.add_def] at h1 h2; rw [vplShift_add_const hT hp_cont hp hw₂] at h1 h2
  exact abs_le.mpr ⟨by linarith, by linarith⟩
end VplShift

/-! ### Part 3: Nemytskii Operator, Projections, Equi-Integrability, and Compact Inverse $K$ -/

section NemytskiiAndInverse
/-- The Nemytskii composition operator $N_\ell(u)(t) = \ell(t, u(t), u'(t))$ for $u \in C_T^1$. -/
@[expose] noncomputable def nemytskiiFun {T : ℝ} (ℓ : ℝ → ℝ → ℝ → ℝ) (u : PeriodicC1 T) (t : ℝ) :
    ℝ :=
  if hT : 0 ≤ T then ℓ t (u.val hT t) (u.derivVal hT t) else 0

/-- Definitional unfolding of `PaperLib.ODE.nemytskiiFun`. -/
theorem nemytskiiFun_def {T : ℝ} (ℓ : ℝ → ℝ → ℝ → ℝ) (u : PeriodicC1 T) :
    nemytskiiFun ℓ u = fun t ↦ if hT : 0 ≤ T then ℓ t (u.val hT t) (u.derivVal hT t) else 0 := rfl

/-- Evaluation of `PaperLib.ODE.nemytskiiFun` when `0 ≤ T`. -/
@[simp, grind =] theorem nemytskiiFun_apply_of_nonneg {T : ℝ} (hT : 0 ≤ T) (ℓ : ℝ → ℝ → ℝ → ℝ)
    (u : PeriodicC1 T) (t : ℝ) : nemytskiiFun ℓ u t = ℓ t (u.val hT t) (u.derivVal hT t) := by
  simp [nemytskiiFun, hT]
private lemma intervalIntegrable_nemytskiiFun {T : ℝ} (hT : 0 ≤ T) {ℓ : ℝ → ℝ → ℝ → ℝ}
    (hℓ : IsCaratheodoryOn T ℓ) (u : PeriodicC1 T) :
    IntervalIntegrable (nemytskiiFun ℓ u) volume 0 T :=
  (hℓ.intervalIntegrable_comp hT (u.continuous_val hT).continuousOn
    (u.continuous_derivVal hT).continuousOn).congr fun t _ ↦
    (nemytskiiFun_apply_of_nonneg hT ℓ u t).symm

/-- The mean-value projection $Q(h) = \iota\bigl(\frac{1}{T}\int_0^T h(t)\,dt\bigr) \in C_T^1$. -/
@[expose] noncomputable def meanProjQ (T : ℝ) (h : ℝ → ℝ) : PeriodicC1 T :=
  PeriodicC1.const T (intervalMean T h)

/-- Definitional unfolding of `PaperLib.ODE.meanProjQ`. -/
theorem meanProjQ_def (T : ℝ) (h : ℝ → ℝ) :
    meanProjQ T h = PeriodicC1.const T (intervalMean T h) := rfl

/-- The Nemytskii image of any bounded subset of $C_T^1$ under a Carathéodory nonlinearity is
uniformly integrable in $L^1([0, T])$. -/
theorem uniformIntegrable_image_nemytskii_of_bounded {T : ℝ} (hT : 0 < T)
    {ℓ : ℝ → ℝ → ℝ → ℝ} (hℓ : IsCaratheodoryOn T ℓ)
    {S : Set (PeriodicC1 T)} (hS : Bornology.IsBounded S) :
    UniformIntegrable (Subtype.val : (nemytskiiFun ℓ '' S) → ℝ → ℝ) 1
      (MeasureTheory.volume.restrict (Set.Icc 0 T)) := by
  obtain ⟨R, hR⟩ := hS.subset_closedBall (0 : PeriodicC1 T); set ρ : ℝ := max R 0 + 1
  obtain ⟨α, hα_int, hα_ae⟩ := hℓ.2.2 ρ (by positivity)
  refine (memLp_one_iff_integrable.mpr hα_int).uniformIntegrable_of_eNorm_le le_rfl
    ENNReal.one_ne_top ?_ ?_
  · rintro ⟨_, u, _, rfl⟩
    exact (hℓ.aestronglyMeasurable_comp (u.continuous_val hT.le).continuousOn
      (u.continuous_derivVal hT.le).continuousOn).congr ((ae_restrict_iff' measurableSet_Icc).mpr
      (Eventually.of_forall fun t _ ↦ (nemytskiiFun_apply_of_nonneg hT.le ℓ u t).symm))
  · rintro ⟨_, u, huS, rfl⟩; have huR : ‖u‖ ≤ max R 0 :=
      (by simpa [Metric.mem_closedBall, dist_zero_right] using hR huS : ‖u‖ ≤ R).trans
        (le_max_left R 0)
    filter_upwards [hα_ae, ae_restrict_mem measurableSet_Icc] with t ht hmem
    rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs, nemytskiiFun_apply_of_nonneg hT.le]
    exact ENNReal.ofReal_le_ofReal ((ht _ _
      ((u.val_of_mem_Icc hT.le hmem ▸ u.abs_toFun_le_norm ⟨t, hmem⟩).trans
        (huR.trans (by linarith)))
      ((u.derivVal_of_mem_Icc hT.le hmem ▸ u.abs_derivFun_le_norm ⟨t, hmem⟩).trans
        (huR.trans (by linarith)))).trans (le_abs_self _))

private lemma integral_abs_le_of_uniformIntegrable {T : ℝ} (hT : 0 ≤ T) {ℰ : Set (ℝ → ℝ)}
    (hℰ : UniformIntegrable (Subtype.val : ℰ → ℝ → ℝ) 1 (volume.restrict (Set.Icc 0 T))) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ h ∈ ℰ, ∫ t in (0 : ℝ)..T, |h t| ≤ M := by
  refine ⟨(⨆ i : ℰ, eLpNorm i.val 1 (volume.restrict (Set.Icc 0 T))).toReal,
    ENNReal.toReal_nonneg, fun h hh ↦ ?_⟩
  have hlt : eLpNorm h 1 (volume.restrict (Set.Icc 0 T)) < ⊤ :=
    (le_iSup (fun i : ℰ ↦ eLpNorm i.val 1 (volume.restrict (Set.Icc 0 T))) ⟨h, hh⟩).trans_lt
      hℰ.iSup_eLpNorm_lt
  have hmeas : AEStronglyMeasurable h (volume.restrict (Set.Icc 0 T)) :=
    ((memLp_iff_eLpNorm_of_pos zero_lt_one).mpr hlt).aestronglyMeasurable
  rw [intervalIntegral.integral_of_le hT, ← integral_Icc_eq_integral_Ioc,
    show (fun t ↦ |h t|) = fun t ↦ ‖h t‖ from rfl,
    integral_norm_eq_lintegral_eNorm hmeas, ← eLpNorm_one_eq_lintegral_eNorm hmeas]
  exact ENNReal.toReal_mono hℰ.iSup_eLpNorm_lt.ne
    (le_iSup (fun i : ℰ ↦ eLpNorm i.val 1 (volume.restrict (Set.Icc 0 T))) ⟨h, hh⟩)
private lemma continuous_indicator_primitive {T : ℝ} (hT : 0 < T) {h : ℝ → ℝ}
    (hh : IntervalIntegrable h volume 0 T) : Continuous (fun t : ℝ ↦
      ∫ s in (0 : ℝ)..t, Set.indicator (Set.Icc 0 T) (fun r ↦ h r - intervalMean T h) s) :=
  intervalIntegral.continuous_primitive (fun _ _ ↦
    ((MeasureTheory.integrable_indicator_iff measurableSet_Icc).mpr
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mp
        (hh.sub intervalIntegrable_const))).intervalIntegrable) 0
private lemma indicator_primitive_eq_of_mem_Icc (T : ℝ) (h : ℝ → ℝ)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    (∫ s in (0 : ℝ)..t, Set.indicator (Set.Icc 0 T) (fun r ↦ h r - intervalMean T h) s) =
      ∫ s in (0 : ℝ)..t, (h s - intervalMean T h) := intervalIntegral.integral_congr fun s hs ↦ by
    rw [uIcc_of_le ht.1] at hs
    exact Set.indicator_of_mem (⟨hs.1, hs.2.trans ht.2⟩ : s ∈ Set.Icc 0 T) _

/-- The nonlinear right-inverse operator $K : L^1([0, T]) \to C_T^1$ sending $h$ to the unique
$T$-periodic $C^1$ function $v$ with $v(0) = 0$ and
$v'(t) = \phi_{p(t)'}\bigl(\int_0^t (h(s) - \overline{h})\,ds - c_h\bigr)$, where
$c_h = \mathrm{vplShift}\bigl(T, p, \int_0^\cdot (h(s) - \overline{h})\,ds\bigr)$. -/
noncomputable def vplInvOp (T : ℝ) (p h : ℝ → ℝ) : PeriodicC1 T := @dite (PeriodicC1 T)
    (0 < T ∧ ContinuousOn p (Set.Icc 0 T) ∧ (∀ t ∈ Set.Icc 0 T, 1 < p t) ∧
      p 0 = p T ∧ IntervalIntegrable h volume 0 T) (Classical.propDecidable _)
    (fun hv ↦ let hT := hv.1; let hp_cont := hv.2.1; let hp := hv.2.2.1
      let hp_per := hv.2.2.2.1; let hh := hv.2.2.2.2
      let w : ℝ → ℝ := fun t ↦
        ∫ s in (0 : ℝ)..t, Set.indicator (Set.Icc 0 T) (fun r ↦ h r - intervalMean T h) s
      have hw_cont : ContinuousOn w (Set.Icc 0 T) :=
        (intervalIntegral.continuous_primitive (fun _ _ ↦
          ((MeasureTheory.integrable_indicator_iff measurableSet_Icc).mpr
            ((intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mp
              (hh.sub intervalIntegrable_const))).intervalIntegrable) 0).continuousOn
      let k : C(Set.Icc (0 : ℝ) T, ℝ) :=
        ⟨fun t : Set.Icc (0 : ℝ) T ↦ phiPower (conjExp (p t.val)) (w t.val - vplShift T p w),
          continuousOn_iff_continuous_domRestrict.mp
            (continuousOn_phiPower_conjExp_comp hp_cont hp (hw_cont.sub continuousOn_const))⟩
      have hk_per : k ⟨0, left_mem_Icc.mpr hT.le⟩ = k ⟨T, right_mem_Icc.mpr hT.le⟩ := by
        have hwT : w T = 0 :=
          (intervalIntegral.integral_congr (g := zeroMeanPart T h) fun s hs ↦ by
            rw [uIcc_of_le hT.le] at hs; exact Set.indicator_of_mem hs _).trans
            (integral_zeroMeanPart_eq_zero hT.ne' hh)
        change phiPower (conjExp (p 0)) (w 0 - vplShift T p w) =
          phiPower (conjExp (p T)) (w T - vplShift T p w)
        rw [show w 0 = 0 from intervalIntegral.integral_same, hwT, hp_per]
      have hk_int : ∫ s in (0 : ℝ)..T, Set.IccExtend hT.le k s = 0 :=
        (intervalIntegral.integral_congr fun s hs ↦ by
          rw [uIcc_of_le hT.le] at hs; exact Set.IccExtend_of_mem hT.le k hs).trans
          (vplShift_spec hT hp_cont hp hw_cont)
      PeriodicC1.ofIntegral hT.le 0 k hk_per hk_int)
    (fun _ ↦ 0)

/-- Underlying `toFun` normalization at $0$: `(vplInvOp T p h).toFun ⟨0, _⟩ = 0`. -/
@[simp] theorem vplInvOp_toFun_zero {T : ℝ} (hT : 0 ≤ T) (p h : ℝ → ℝ) :
    (vplInvOp T p h).toFun ⟨0, left_mem_Icc.mpr hT⟩ = 0 := by
  classical
  dsimp only [vplInvOp]; split_ifs
  · exact PeriodicC1.ofIntegral_toFun_zero _ _ _ _ _
  · rfl

/-- Initial value normalization: `(vplInvOp T p h).evalZero T hT = 0` for all $T \ge 0$. -/
theorem vplInvOp_eval_zero {T : ℝ} (hT : 0 ≤ T) (p h : ℝ → ℝ) :
    (vplInvOp T p h).evalZero T hT = 0 := by
  rw [PeriodicC1.evalZero_apply, vplInvOp_toFun_zero hT]

/-- Derivative evaluation formula for `PaperLib.ODE.vplInvOp` on $[0, T]$. -/
theorem vplInvOp_derivVal {T : ℝ} (hT : 0 < T) {p h : ℝ → ℝ}
    (hp_cont : ContinuousOn p (Set.Icc 0 T)) (hp : ∀ t ∈ Set.Icc 0 T, 1 < p t)
    (hp_per : p 0 = p T) (hh : IntervalIntegrable h volume 0 T)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) : (vplInvOp T p h).derivVal hT.le t = phiPower (conjExp (p t))
        ((∫ s in (0 : ℝ)..t, (h s - intervalMean T h)) -
          vplShift T p (fun r ↦ ∫ s in (0 : ℝ)..r, (h s - intervalMean T h))) := by
  classical
  have hv : 0 < T ∧ ContinuousOn p (Set.Icc 0 T) ∧ (∀ t ∈ Set.Icc 0 T, 1 < p t) ∧
      p 0 = p T ∧ IntervalIntegrable h volume 0 T := ⟨hT, hp_cont, hp, hp_per, hh⟩
  dsimp only [vplInvOp]; split_ifs; rw [PeriodicC1.derivVal_of_mem_Icc _ hT.le ht]
  change phiPower (conjExp (p t))
    ((∫ s in (0 : ℝ)..t, Set.indicator (Set.Icc 0 T) (fun r ↦ h r - intervalMean T h) s) -
      vplShift T p (fun r ↦
        ∫ s in (0 : ℝ)..r, Set.indicator (Set.Icc 0 T) (fun r ↦ h r - intervalMean T h) s)) = _
  rw [indicator_primitive_eq_of_mem_Icc T h ht,
    vplShift_congr hT hp_cont hp (continuous_indicator_primitive hT hh).continuousOn
      fun r hr ↦ indicator_primitive_eq_of_mem_Icc T h hr]

/-- Vanishing at zero: `vplInvOp T p 0 = 0`. -/
@[simp] theorem vplInvOp_zero (T : ℝ) (p : ℝ → ℝ) : vplInvOp T p 0 = 0 := by
  by_cases hv : 0 < T ∧ ContinuousOn p (Set.Icc 0 T) ∧ (∀ t ∈ Set.Icc 0 T, 1 < p t) ∧
      p 0 = p T ∧ IntervalIntegrable (0 : ℝ → ℝ) volume 0 T
  · obtain ⟨hT, hp_cont, hp, hp_per, hh⟩ := hv; apply PeriodicC1.ext_toFun hT; ext t
    rw [PeriodicC1.toFun_zero, zero_apply,
      (vplInvOp T p 0).eq_add_integral' hT.le t,
      ← PeriodicC1.evalZero_apply hT.le, vplInvOp_eval_zero, zero_add]
    refine (intervalIntegral.integral_congr fun s hs ↦ ?_).trans intervalIntegral.integral_zero
    rw [uIcc_of_le t.property.1] at hs; have hs' : s ∈ Set.Icc 0 T :=
        ⟨hs.1, hs.2.trans t.property.2⟩
    rw [Set.IccExtend_of_mem hT.le _ hs', ← PeriodicC1.derivVal_of_mem_Icc _ hT.le hs',
      vplInvOp_derivVal hT hp_cont hp hp_per hh hs',
      show (fun r ↦ ∫ u in (0 : ℝ)..r, ((0 : ℝ → ℝ) u - intervalMean T 0)) =
        fun _ ↦ (0 : ℝ) from funext fun r ↦ by
          simp [show (0 : ℝ → ℝ) = fun _ ↦ 0 from rfl, intervalMean_zero],
      vplShift_const hT hp_cont hp]
    simp [show (0 : ℝ → ℝ) = fun _ ↦ 0 from rfl, intervalMean_zero]
  · classical dsimp only [vplInvOp]; split_ifs; rfl
private lemma abs_zeroMeanPrimitive_sub_le {T : ℝ} (hT : 0 < T) {h₁ h₂ : ℝ → ℝ}
    (hh₁ : IntervalIntegrable h₁ volume 0 T) (hh₂ : IntervalIntegrable h₂ volume 0 T)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) : |(∫ s in (0 : ℝ)..t, (h₁ s - intervalMean T h₁)) -
      (∫ s in (0 : ℝ)..t, (h₂ s - intervalMean T h₂))| ≤
      2 * ∫ s in (0 : ℝ)..T, |h₁ s - h₂ s| := by
  have hsub_icc : uIcc 0 t ⊆ uIcc 0 T := by
    rw [uIcc_of_le hT.le, uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2
  rw [← intervalIntegral.integral_sub ((hh₁.sub intervalIntegrable_const).mono_set hsub_icc)
    ((hh₂.sub intervalIntegrable_const).mono_set hsub_icc),
    show (fun s ↦ (h₁ s - intervalMean T h₁) - (h₂ s - intervalMean T h₂)) =
      fun s ↦ (h₁ s - h₂ s) - (intervalMean T h₁ - intervalMean T h₂) from funext fun _ ↦ by ring,
    intervalIntegral.integral_sub ((hh₁.sub hh₂).mono_set hsub_icc) intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  have h1 : |∫ s in (0 : ℝ)..t, (h₁ s - h₂ s)| ≤ ∫ s in (0 : ℝ)..T, |h₁ s - h₂ s| :=
    (show |∫ s in (0 : ℝ)..t, (h₁ s - h₂ s)| ≤ ∫ s in (0 : ℝ)..t, |h₁ s - h₂ s| from by
      simpa only [Real.norm_eq_abs] using
        intervalIntegral.norm_integral_le_integral_norm (f := fun s ↦ h₁ s - h₂ s) ht.1).trans
      (intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
        (Eventually.of_forall fun _ ↦ abs_nonneg _) (hh₁.sub hh₂).norm)
  have h2 : |t * (intervalMean T h₁ - intervalMean T h₂)| ≤ ∫ s in (0 : ℝ)..T, |h₁ s - h₂ s| := by
    rw [abs_mul, abs_of_nonneg ht.1, ← intervalMean_sub hh₁ hh₂]
    have hdiv : (t / T) * ∫ s in (0 : ℝ)..T, |h₁ s - h₂ s| ≤ ∫ s in (0 : ℝ)..T, |h₁ s - h₂ s| :=
      (mul_le_mul_of_nonneg_right ((div_le_one hT).mpr ht.2)
        (intervalIntegral.integral_nonneg hT.le fun _ _ ↦ abs_nonneg _)).trans_eq (one_mul _)
    exact (mul_le_mul_of_nonneg_left (abs_intervalMean_le hT _) ht.1).trans
      ((by rw [← mul_assoc, div_eq_mul_inv] : t * (T⁻¹ * ∫ s in (0 : ℝ)..T, |h₁ s - h₂ s|) =
          (t / T) * ∫ s in (0 : ℝ)..T, |h₁ s - h₂ s|) ▸ hdiv)
  linarith [abs_sub (∫ s in (0 : ℝ)..t, (h₁ s - h₂ s))
    (t * (intervalMean T h₁ - intervalMean T h₂))]

/-- Continuity of `PaperLib.ODE.vplInvOp T p` with respect to the $L^1([0, T])$ norm. -/
theorem norm_vplInvOp_sub_le_of_norm_sub_lt {T : ℝ} (hT : 0 < T) {p : ℝ → ℝ}
    (hp_cont : ContinuousOn p (Set.Icc 0 T)) (hp : ∀ t ∈ Set.Icc 0 T, 1 < p t)
    (hp_per : p 0 = p T) {h₀ : ℝ → ℝ} (hh₀ : IntervalIntegrable h₀ volume 0 T)
    {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ {h : ℝ → ℝ}, IntervalIntegrable h volume 0 T →
      ∫ t in (0 : ℝ)..T, |h t - h₀ t| < δ → ‖vplInvOp T p h - vplInvOp T p h₀‖ < ε := by
  have hne : (Set.Icc 0 T).Nonempty := nonempty_Icc.mpr hT.le
  have hq_cont : ContinuousOn (fun t ↦ conjExp (p t)) (Set.Icc 0 T) :=
    hp_cont.div (hp_cont.sub continuousOn_const) fun t ht ↦ (sub_pos.mpr (hp t ht)).ne'
  obtain ⟨t_min, ht_min, hq_min⟩ := isCompact_Icc.exists_isMinOn hne hq_cont
  obtain ⟨t_max, ht_max, hq_max⟩ := isCompact_Icc.exists_isMaxOn hne hq_cont
  set M₀ : ℝ := ∫ t in (0 : ℝ)..T, |h₀ t|
  have hM₀_nonneg : 0 ≤ M₀ := intervalIntegral.integral_nonneg hT.le fun _ _ ↦ abs_nonneg _
  set B : ℝ := 4 * (M₀ + 1); obtain ⟨δ₁, hδ₁, hunif⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous
      (continuousOn_phiPower.mono fun q (hq : q ∈ Set.Icc (conjExp (p t_min))
        (conjExp (p t_max)) ×ˢ Set.Icc (-B) B) ↦
        ⟨(one_lt_conjExp (hp t_min ht_min)).trans_le hq.1.1, trivial⟩))
    (ε / (2 * (T + 1))) (div_pos hε (by positivity))
  refine ⟨min 1 (δ₁ / 4), lt_min zero_lt_one (div_pos hδ₁ (by norm_num)), fun {h} hh hdiff ↦ ?_⟩
  have hh_norm : ∫ t in (0 : ℝ)..T, |h t| ≤ M₀ + 1 := by
    have htri := intervalIntegral.integral_mono_on hT.le hh.abs ((hh.sub hh₀).abs.add hh₀.abs)
      fun t _ ↦ by simpa [sub_add_cancel] using abs_add_le (h t - h₀ t) (h₀ t)
    rw [intervalIntegral.integral_add (hh.sub hh₀).abs hh₀.abs] at htri
    linarith [hdiff.trans_le (min_le_left _ _)]
  let w : ℝ → ℝ := fun r ↦ ∫ s in (0 : ℝ)..r, (h s - intervalMean T h)
  let w₀ : ℝ → ℝ := fun r ↦ ∫ s in (0 : ℝ)..r, (h₀ s - intervalMean T h₀)
  have hwc : ∀ {g : ℝ → ℝ}, IntervalIntegrable g volume 0 T →
      ContinuousOn (fun r ↦ ∫ s in (0 : ℝ)..r, (g s - intervalMean T g)) (Set.Icc 0 T) :=
    fun hg ↦ (continuous_indicator_primitive hT hg).continuousOn.congr fun r hr ↦
      (indicator_primitive_eq_of_mem_Icc T _ hr).symm
  have hwb : ∀ {g : ℝ → ℝ}, IntervalIntegrable g volume 0 T → (∫ t in (0 : ℝ)..T, |g t|) ≤ M₀ + 1 →
      ∀ t ∈ Set.Icc 0 T, |∫ s in (0 : ℝ)..t, (g s - intervalMean T g)| ≤ 2 * (M₀ + 1) :=
    fun hg hgn t ht ↦ by
      have h1 := abs_zeroMeanPrimitive_sub_le hT hg (intervalIntegrable_const (c := (0 : ℝ))) ht
      simp only [intervalMean_zero, sub_zero, intervalIntegral.integral_zero] at h1; linarith
  have hw_bound := hwb hh hh_norm; have hw₀_bound := hwb hh₀ (by dsimp [M₀]; linarith)
  have hc_bound := abs_vplShift_le_of_forall_abs_le hT hp_cont hp (hwc hh) hw_bound
  have hc₀_bound := abs_vplShift_le_of_forall_abs_le hT hp_cont hp (hwc hh₀) hw₀_bound
  have hderiv_bound : ‖(vplInvOp T p h).derivFun - (vplInvOp T p h₀).derivFun‖ ≤
      ε / (2 * (T + 1)) := by
    rw [ContinuousMap.norm_le _ (by positivity)]; intro ⟨t, ht⟩
    rw [sub_apply, Real.norm_eq_abs,
      ← PeriodicC1.derivVal_of_mem_Icc _ hT.le ht, ← PeriodicC1.derivVal_of_mem_Icc _ hT.le ht,
      vplInvOp_derivVal hT hp_cont hp hp_per hh ht, vplInvOp_derivVal hT hp_cont hp hp_per hh₀ ht]
    have hydist : dist (conjExp (p t), w t - vplShift T p w)
        (conjExp (p t), w₀ t - vplShift T p w₀) < δ₁ := by
      rw [Prod.dist_eq, dist_self, Real.dist_eq, max_eq_right (abs_nonneg _),
        show (w t - vplShift T p w) - (w₀ t - vplShift T p w₀) =
          (w t - w₀ t) - (vplShift T p w - vplShift T p w₀) by ring]
      have htri_y := (abs_sub _ _).trans (add_le_add (abs_zeroMeanPrimitive_sub_le hT hh hh₀ ht)
        (abs_vplShift_sub_le hT hp_cont hp (hwc hh) (hwc hh₀)
          fun s hs ↦ abs_zeroMeanPrimitive_sub_le hT hh hh₀ hs))
      linarith [hdiff.trans_le (min_le_right _ _)]
    exact (hunif _ ⟨⟨hq_min ht, hq_max ht⟩,
      abs_le.mp ((abs_sub _ _).trans (by linarith [hw_bound t ht]))⟩ _ ⟨⟨hq_min ht, hq_max ht⟩,
      abs_le.mp ((abs_sub _ _).trans (by linarith [hw₀_bound t ht]))⟩ hydist).le
  have htoFun_bound : ‖(vplInvOp T p h).toFun - (vplInvOp T p h₀).toFun‖ ≤
      (ε / (2 * (T + 1))) * T := by
    rw [ContinuousMap.norm_le _ (by positivity)]; intro ⟨t, ht⟩
    rw [sub_apply, Real.norm_eq_abs]
    have hdiff_u := (vplInvOp T p h - vplInvOp T p h₀).eq_add_integral' hT.le ⟨t, ht⟩
    have h0_u : (vplInvOp T p h - vplInvOp T p h₀).toFun ⟨0, left_mem_Icc.mpr hT.le⟩ = 0 := by
      rw [PeriodicC1.toFun_sub, sub_apply, ← PeriodicC1.evalZero_apply hT.le,
        ← PeriodicC1.evalZero_apply hT.le, vplInvOp_eval_zero, vplInvOp_eval_zero, sub_self]
    rw [h0_u, zero_add, PeriodicC1.derivFun_sub, PeriodicC1.toFun_sub,
      sub_apply] at hdiff_u
    rw [hdiff_u]; have hi := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun s ↦ Set.IccExtend hT.le
        ((vplInvOp T p h).derivFun - (vplInvOp T p h₀).derivFun) s) (a := (0 : ℝ)) (b := t)
      (C := ‖(vplInvOp T p h).derivFun - (vplInvOp T p h₀).derivFun‖) fun s _ ↦
        ((vplInvOp T p h).derivFun - (vplInvOp T p h₀).derivFun).norm_coe_le_norm
          (Set.projIcc 0 T hT.le s)
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg ht.1] at hi
    exact hi.trans (mul_le_mul hderiv_bound ht.2 ht.1 (by positivity))
  rw [PeriodicC1.norm_eq, PeriodicC1.toFun_sub, PeriodicC1.derivFun_sub]
  have hT1 : (0 : ℝ) < T + 1 := by linarith
  have hsum_le : (ε / (2 * (T + 1))) * T + ε / (2 * (T + 1)) = ε / 2 := by field_simp [hT1.ne']
  linarith

/-- Relative compactness in $C_T^1$ of the image `vplInvOp T p '' ℰ` of any uniformly integrable
family `ℰ` in $L^1([0, T])$. -/
theorem isCompact_closure_vplInvOp_image_of_uniformIntegrable {T : ℝ} (hT : 0 < T)
    {p : ℝ → ℝ} (hp_cont : ContinuousOn p (Set.Icc 0 T)) (hp : ∀ t ∈ Set.Icc 0 T, 1 < p t)
    (hp_per : p 0 = p T) {ℰ : Set (ℝ → ℝ)}
    (hℰ : UniformIntegrable (Subtype.val : ℰ → ℝ → ℝ) 1
      (MeasureTheory.volume.restrict (Set.Icc 0 T))) :
    IsCompact (closure (vplInvOp T p '' ℰ)) := by
  have hmemLp : ∀ h ∈ ℰ, MemLp h 1 (volume.restrict (Set.Icc 0 T)) := fun h hh ↦
    (memLp_iff_eLpNorm_of_pos zero_lt_one).mpr
      ((le_iSup (fun i : ℰ ↦ eLpNorm i.val 1 (volume.restrict (Set.Icc 0 T))) ⟨h, hh⟩).trans_lt
        hℰ.iSup_eLpNorm_lt)
  have hℰ_int : ∀ h ∈ ℰ, IntervalIntegrable h volume 0 T := fun h hh ↦
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr
      (memLp_one_iff_integrable.mp (hmemLp h hh))
  obtain ⟨M₀, hM₀_nonneg, hM₀⟩ := integral_abs_le_of_uniformIntegrable hT.le hℰ
  have hne : (Set.Icc 0 T).Nonempty := nonempty_Icc.mpr hT.le
  have hq_cont : ContinuousOn (fun t ↦ conjExp (p t)) (Set.Icc 0 T) :=
    hp_cont.div (hp_cont.sub continuousOn_const) fun t ht ↦ (sub_pos.mpr (hp t ht)).ne'
  obtain ⟨t_min, ht_min, hq_min⟩ := isCompact_Icc.exists_isMinOn hne hq_cont
  obtain ⟨t_max, ht_max, hq_max⟩ := isCompact_Icc.exists_isMaxOn hne hq_cont; set B : ℝ := 4 * M₀
  let K : Set (ℝ × ℝ) := Set.Icc (conjExp (p t_min)) (conjExp (p t_max)) ×ˢ Set.Icc (-B) B
  have hphi_cont : ContinuousOn (fun q : ℝ × ℝ ↦ phiPower q.1 q.2) K :=
    continuousOn_phiPower.mono fun q hq ↦
      ⟨(one_lt_conjExp (hp t_min ht_min)).trans_le hq.1.1, trivial⟩
  obtain ⟨M₁, hM₁⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hphi_cont
  have hw_bound : ∀ {h : ℝ → ℝ}, h ∈ ℰ → ∀ t ∈ Set.Icc 0 T,
      |(∫ s in (0 : ℝ)..t, (h s - intervalMean T h)) -
        vplShift T p (fun r ↦ ∫ s in (0 : ℝ)..r, (h s - intervalMean T h))| ≤ B := by
    intro h hh t ht
    have hw_c : ContinuousOn (fun r ↦ ∫ s in (0 : ℝ)..r, (h s - intervalMean T h))
        (Set.Icc 0 T) := (continuous_indicator_primitive hT (hℰ_int h hh)).continuousOn.congr
      fun r hr ↦ (indicator_primitive_eq_of_mem_Icc T h hr).symm
    have h1 : ∀ r ∈ Set.Icc 0 T, |∫ s in (0 : ℝ)..r, (h s - intervalMean T h)| ≤ 2 * M₀ :=
      fun r hr ↦ by
        have hb := abs_zeroMeanPrimitive_sub_le hT (hℰ_int h hh)
          (intervalIntegrable_const (c := (0 : ℝ))) hr
        simp only [intervalMean_zero, sub_zero, intervalIntegral.integral_zero] at hb
        linarith [hM₀ h hh]
    have hc := abs_vplShift_le_of_forall_abs_le hT hp_cont hp hw_c h1
    exact (abs_sub _ _).trans (by dsimp [B]; linarith [h1 t ht])
  refine PeriodicC1.isCompact_closure_of_equicontinuous hT.le ⟨0, ?_⟩ ⟨max M₁ 0, ?_⟩ ?_
  · rintro _ ⟨h, _, rfl⟩
    change |(vplInvOp T p h).evalZero T hT.le| ≤ 0; rw [vplInvOp_eval_zero, abs_zero]
  · rintro _ ⟨h, hh, rfl⟩; rw [ContinuousMap.norm_le _ (le_max_right M₁ 0)]; intro ⟨t, ht⟩
    rw [Real.norm_eq_abs, ← PeriodicC1.derivVal_of_mem_Icc _ hT.le ht,
      vplInvOp_derivVal hT hp_cont hp hp_per (hℰ_int h hh) ht]
    exact (Real.norm_eq_abs _ ▸ hM₁ (conjExp (p t), _)
      ⟨⟨hq_min ht, hq_max ht⟩, abs_le.mp (hw_bound hh t ht)⟩).trans (le_max_left M₁ 0)
  · rintro ⟨t₂, ht₂⟩; rw [Metric.equicontinuousAt_iff]; intro ε hε
    obtain ⟨η, hη, hunif_phi⟩ := Metric.uniformContinuousOn_iff.mp
      ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hphi_cont) ε hε
    obtain ⟨δ₁, hδ₁, hunif_q⟩ := Metric.uniformContinuousOn_iff.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous hq_cont) η hη
    obtain ⟨δ₂e, hδ₂e_pos, hsmall⟩ := unifIntegrable_iff.mp hℰ.unifIntegrable
      (ENNReal.ofReal (η / 4)) (ENNReal.ofReal_pos.mpr (by positivity))
    set δ₂ : ℝ := (min δ₂e 1).toReal
    have hδ₂ : 0 < δ₂ := ENNReal.toReal_pos (lt_min hδ₂e_pos zero_lt_one).ne'
      (lt_of_le_of_lt (min_le_right _ _) ENNReal.one_lt_top).ne
    set δ₃ : ℝ := (η * T) / (2 * (M₀ + 1))
    have hδ₃ : 0 < δ₃ := by positivity
    refine ⟨min δ₁ (min δ₂ δ₃), lt_min hδ₁ (lt_min hδ₂ hδ₃), ?_⟩
    rintro ⟨t₁, ht₁⟩ hdist ⟨_, h, hh, rfl⟩; rw [Subtype.dist_eq, Real.dist_eq] at hdist
    rw [Real.dist_eq, abs_sub_comm, ← PeriodicC1.derivVal_of_mem_Icc _ hT.le ht₁,
      ← PeriodicC1.derivVal_of_mem_Icc _ hT.le ht₂,
      vplInvOp_derivVal hT hp_cont hp hp_per (hℰ_int h hh) ht₁,
      vplInvOp_derivVal hT hp_cont hp hp_per (hℰ_int h hh) ht₂]
    let w : ℝ → ℝ := fun r ↦ ∫ s in (0 : ℝ)..r, (h s - intervalMean T h)
    let c : ℝ := vplShift T p w; have hq_lt : |conjExp (p t₁) - conjExp (p t₂)| < η := by
      simpa [Real.dist_eq] using hunif_q t₁ ht₁ t₂ ht₂
        (by simpa [Real.dist_eq] using hdist.trans_le (min_le_left _ _))
    have hy_lt : |(w t₁ - c) - (w t₂ - c)| < η := by
      rw [show (w t₁ - c) - (w t₂ - c) = w t₁ - w t₂ by ring]
      have hsub_int : w t₁ - w t₂ = ∫ s in t₂..t₁, (h s - intervalMean T h) :=
        intervalIntegral.integral_interval_sub_left
          (((hℰ_int h hh).sub intervalIntegrable_const).mono_set
            (by rw [uIcc_of_le ht₁.1, uIcc_of_le hT.le]; exact Icc_subset_Icc_right ht₁.2))
          (((hℰ_int h hh).sub intervalIntegrable_const).mono_set
            (by rw [uIcc_of_le ht₂.1, uIcc_of_le hT.le]; exact Icc_subset_Icc_right ht₂.2))
      have hi12 : IntervalIntegrable h volume t₂ t₁ :=
        (hℰ_int h hh).mono_set (by rw [uIcc_of_le hT.le]; exact uIcc_subset_Icc ht₂ ht₁)
      rw [hsub_int, intervalIntegral.integral_sub hi12 intervalIntegrable_const,
        intervalIntegral.integral_const, smul_eq_mul]
      have hpart1 : |∫ s in t₂..t₁, h s| < η / 2 := by
        have habs_int : |∫ s in t₂..t₁, h s| ≤ ∫ s in uIoc t₂ t₁, |h s| := by
          rcases le_total t₂ t₁ with hle | hge
          · rw [intervalIntegral.integral_of_le hle, uIoc_of_le hle]
            simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm h
          · rw [intervalIntegral.integral_symm, abs_neg, intervalIntegral.integral_of_le hge,
              uIoc_of_ge hge]
            simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm h
        have hsub_icc : uIoc t₂ t₁ ⊆ Set.Icc 0 T := uIoc_subset_uIcc.trans (uIcc_subset_Icc ht₂ ht₁)
        have hvol_le : (volume.restrict (Set.Icc 0 T)) (uIoc t₂ t₁) ≤ δ₂e := by
          rw [Measure.restrict_apply measurableSet_uIoc, inter_eq_left.mpr hsub_icc,
            Real.volume_uIoc]
          calc ENNReal.ofReal |t₁ - t₂|
              ≤ ENNReal.ofReal δ₂ := ENNReal.ofReal_le_ofReal
                (hdist.trans_le ((min_le_right _ _).trans (min_le_left _ _))).le
            _ = min δ₂e 1 := ENNReal.ofReal_toReal
                (lt_of_le_of_lt (min_le_right _ _) ENNReal.one_lt_top).ne
            _ ≤ δ₂e := min_le_left _ _
        have hnorm_le := hsmall ⟨h, hh⟩ (uIoc t₂ t₁) hvol_le
        rw [Measure.restrict_restrict measurableSet_uIoc, inter_eq_left.mpr hsub_icc] at hnorm_le
        have hmeas_u : AEStronglyMeasurable h (volume.restrict (uIoc t₂ t₁)) :=
          (hmemLp h hh).aestronglyMeasurable.mono_measure (Measure.restrict_mono hsub_icc le_rfl)
        have hint_le : ∫ s in uIoc t₂ t₁, |h s| ≤ η / 4 := by
          rw [show (fun s ↦ |h s|) = fun s ↦ ‖h s‖ from rfl,
            integral_norm_eq_lintegral_eNorm hmeas_u, ← eLpNorm_one_eq_lintegral_eNorm hmeas_u]
          exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hnorm_le).trans_eq
            (ENNReal.toReal_ofReal (by positivity))
        exact habs_int.trans_lt (hint_le.trans_lt (by linarith))
      have hpart2 : |(t₁ - t₂) * intervalMean T h| < η / 2 := by
        rw [abs_mul]; have hmean_le := (abs_intervalMean_le hT h).trans
          (mul_le_mul_of_nonneg_left (hM₀ h hh) (inv_nonneg.mpr hT.le))
        have hlt_half : δ₃ * (T⁻¹ * M₀) < η / 2 := by
          rw [show δ₃ * (T⁻¹ * M₀) = (η * M₀) / (2 * (M₀ + 1)) by dsimp [δ₃]; field_simp [hT.ne'],
            div_lt_div_iff₀ (by positivity) zero_lt_two]; nlinarith [hη, hM₀_nonneg]
        exact (mul_le_mul (hdist.trans_le ((min_le_right _ _).trans (min_le_right _ _))).le
          hmean_le (abs_nonneg _) hδ₃.le).trans_lt hlt_half
      linarith [(abs_sub (∫ s in t₂..t₁, h s) ((t₁ - t₂) * intervalMean T h)).trans_lt
        (add_lt_add hpart1 hpart2)]
    simpa [Real.dist_eq] using hunif_phi (conjExp (p t₁), w t₁ - c)
      ⟨⟨hq_min ht₁, hq_max ht₁⟩, abs_le.mp (hw_bound hh t₁ ht₁)⟩
      (conjExp (p t₂), w t₂ - c) ⟨⟨hq_min ht₂, hq_max ht₂⟩, abs_le.mp (hw_bound hh t₂ ht₂)⟩
      (by rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]; exact max_lt hq_lt hy_lt)
end NemytskiiAndInverse

/-! ### Part 4: Fixed-Point Reformulation and Continuation Theorem -/

section Continuation
/-- The fixed-point operator $\mathcal{F}(u) = P u + Q N_\ell(u) + K(N_\ell(u))$ on $C_T^1$. -/
noncomputable def vplFixedPointOp (T : ℝ) (p : ℝ → ℝ) (ℓ : ℝ → ℝ → ℝ → ℝ)
    (u : PeriodicC1 T) : PeriodicC1 T := if hT : 0 ≤ T then
    PeriodicC1.projP T hT u + meanProjQ T (nemytskiiFun ℓ u) + vplInvOp T p (nemytskiiFun ℓ u)
  else 0

/-- Definitional unfolding of `PaperLib.ODE.vplFixedPointOp` for `0 ≤ T`. -/
theorem vplFixedPointOp_def {T : ℝ} (hT : 0 ≤ T) (p : ℝ → ℝ) (ℓ : ℝ → ℝ → ℝ → ℝ)
    (u : PeriodicC1 T) : vplFixedPointOp T p ℓ u =
      PeriodicC1.projP T hT u + meanProjQ T (nemytskiiFun ℓ u) +
        vplInvOp T p (nemytskiiFun ℓ u) := by simp [vplFixedPointOp, hT]

/-- The homotopy operator
$\mathcal{H}(\lambda, u) = P u + Q N_\ell(u) + K(\lambda N_\ell(u))$ on $[0, 1] \times C_T^1$. -/
noncomputable def vplHomotopyOp (T : ℝ) (p : ℝ → ℝ) (ℓ : ℝ → ℝ → ℝ → ℝ)
    (lam : ℝ) (u : PeriodicC1 T) : PeriodicC1 T := if hT : 0 ≤ T then
    PeriodicC1.projP T hT u + meanProjQ T (nemytskiiFun ℓ u) +
      vplInvOp T p (fun t ↦ lam * nemytskiiFun ℓ u t) else 0

/-- Definitional unfolding of `PaperLib.ODE.vplHomotopyOp` for `0 ≤ T`. -/
theorem vplHomotopyOp_def {T : ℝ} (hT : 0 ≤ T) (p : ℝ → ℝ) (ℓ : ℝ → ℝ → ℝ → ℝ)
    (lam : ℝ) (u : PeriodicC1 T) : vplHomotopyOp T p ℓ lam u =
      PeriodicC1.projP T hT u + meanProjQ T (nemytskiiFun ℓ u) +
        vplInvOp T p (fun t ↦ lam * nemytskiiFun ℓ u t) := by simp [vplHomotopyOp, hT]

/-- At $\lambda = 1$, `PaperLib.ODE.vplHomotopyOp` coincides with `PaperLib.ODE.vplFixedPointOp`. -/
@[simp] theorem vplHomotopyOp_one (T : ℝ) (p : ℝ → ℝ) (ℓ : ℝ → ℝ → ℝ → ℝ) (u : PeriodicC1 T) :
    vplHomotopyOp T p ℓ 1 u = vplFixedPointOp T p ℓ u := by simp [vplHomotopyOp, vplFixedPointOp]

/-- At $\lambda = 0$, `PaperLib.ODE.vplHomotopyOp` reduces to the finite-dimensional map
$u \mapsto P u + Q N_\ell(u)$. -/
theorem vplHomotopyOp_zero {T : ℝ} (hT : 0 ≤ T) (p : ℝ → ℝ) (ℓ : ℝ → ℝ → ℝ → ℝ)
    (u : PeriodicC1 T) :
    vplHomotopyOp T p ℓ 0 u = PeriodicC1.projP T hT u + meanProjQ T (nemytskiiFun ℓ u) := by
  have hz : (fun t : ℝ ↦ (0 : ℝ) * nemytskiiFun ℓ u t) = (0 : ℝ → ℝ) := by ext t; simp
  rw [vplHomotopyOp_def hT, hz, vplInvOp_zero, add_zero]
private lemma derivVal_add_of_mem_Icc {T : ℝ} (hT : 0 ≤ T) (a b : PeriodicC1 T)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    (a + b).derivVal hT t = a.derivVal hT t + b.derivVal hT t := by
  rw [PeriodicC1.derivVal_of_mem_Icc _ hT ht, PeriodicC1.derivVal_of_mem_Icc _ hT ht,
    PeriodicC1.derivVal_of_mem_Icc _ hT ht]; rfl
private lemma derivVal_const_of_mem_Icc {T a : ℝ} (hT : 0 ≤ T)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) : (PeriodicC1.const T a).derivVal hT t = 0 := by
  rw [PeriodicC1.derivVal_of_mem_Icc _ hT ht]; rfl

/-- Fixed-point equivalence for $\lambda \in (0, 1]$: $\mathcal{H}(\lambda, u) = u$ if and only
if $u$ is a Carathéodory periodic solution of
$(\phi_{p(t)}(u'(t)))' = \lambda \ell(t, u(t), u'(t))$. -/
theorem vplHomotopyOp_fixed_iff {T : ℝ} (hT : 0 < T) {p : ℝ → ℝ}
    (hp_cont : ContinuousOn p (Set.Icc 0 T)) (hp : ∀ t ∈ Set.Icc 0 T, 1 < p t)
    (hp_per : p 0 = p T) {ℓ : ℝ → ℝ → ℝ → ℝ} (hℓ : IsCaratheodoryOn T ℓ)
    {lam : ℝ} (hlam : lam ∈ Set.Ioc (0 : ℝ) 1) (u : PeriodicC1 T) :
    vplHomotopyOp T p ℓ lam u = u ↔
      IsPeriodicPLaplacianSol T p (fun t x y ↦ lam * ℓ t x y) u := by
  let h : ℝ → ℝ := nemytskiiFun ℓ u; let h_lam : ℝ → ℝ := fun t ↦ lam * h t
  have hh_int := intervalIntegrable_nemytskiiFun hT.le hℓ u
  have hh_lam_int := hh_int.const_mul lam
  have hint_eq : ∀ t : ℝ, ∫ s in (0 : ℝ)..t, lam * ℓ s (u.val hT.le s) (u.derivVal hT.le s) =
      ∫ s in (0 : ℝ)..t, h_lam s := fun t ↦ intervalIntegral.integral_congr fun s _ ↦ by
    dsimp [h_lam, h]; rw [nemytskiiFun_apply_of_nonneg hT.le]
  constructor
  · intro hfix; have hev0 := congrArg (fun v : PeriodicC1 T ↦ v.evalZero T hT.le) hfix
    rw [vplHomotopyOp_def hT.le, PeriodicC1.evalZero_apply hT.le, PeriodicC1.evalZero_apply hT.le,
      PeriodicC1.toFun_add, PeriodicC1.toFun_add, add_apply,
      add_apply, PeriodicC1.projP_apply, PeriodicC1.const_toFun,
      ContinuousMap.const_apply, meanProjQ_def, PeriodicC1.const_toFun,
      ContinuousMap.const_apply, ← PeriodicC1.evalZero_apply hT.le (vplInvOp T p h_lam),
      vplInvOp_eval_zero, add_zero] at hev0
    have hmean_h : intervalMean T h = 0 := by linarith
    have hmean_lam : intervalMean T h_lam = 0 := by
      dsimp [h_lam]; rw [intervalMean_const_mul, hmean_h, mul_zero]
    rw [isPeriodicPLaplacianSol_iff_integral hT (hℓ.const_mul lam) u]
    let c := vplShift T p (fun r ↦ ∫ s in (0 : ℝ)..r, (h_lam s - intervalMean T h_lam))
    have hderiv_at : ∀ {t : ℝ} (ht : t ∈ Set.Icc 0 T),
        phiPower (p t) (u.derivVal hT.le t) = (∫ s in (0 : ℝ)..t, h_lam s) - c := fun {t} ht ↦ by
      have hdt := congrArg (fun v : PeriodicC1 T ↦ v.derivVal hT.le t) hfix
      rw [vplHomotopyOp_def hT.le, derivVal_add_of_mem_Icc hT.le _ _ ht,
        derivVal_add_of_mem_Icc hT.le _ _ ht, PeriodicC1.projP_apply, meanProjQ_def,
        derivVal_const_of_mem_Icc hT.le ht, derivVal_const_of_mem_Icc hT.le ht,
        zero_add, zero_add, vplInvOp_derivVal hT hp_cont hp hp_per hh_lam_int ht] at hdt
      have h1 := congrArg (phiPower (p t)) hdt; rw [phiPower_phiPower_conjExp (hp t ht)] at h1
      dsimp only [c, h_lam, h] at hmean_lam ⊢; simp only [hmean_lam, sub_zero] at h1 ⊢
      exact h1.symm
    intro t ht; have h0 := hderiv_at (left_mem_Icc.mpr hT.le)
    simp only [intervalIntegral.integral_same, zero_sub] at h0
    rw [hderiv_at ht, h0, hint_eq t]; ring
  · intro hsol; have hmean_lam : intervalMean T h_lam = 0 := by
      rw [intervalMean_def, ← hint_eq T,
        integral_eq_zero_of_isPeriodicPLaplacianSol hT (hℓ.const_mul lam) hp_per hsol, mul_zero]
    have hmean_h : intervalMean T h = 0 :=
      (mul_eq_zero.mp ((intervalMean_const_mul T lam h).symm.trans hmean_lam)).resolve_left
        hlam.1.ne'
    let c₀ : ℝ := -phiPower (p 0) (u.derivVal hT.le 0)
    let w : ℝ → ℝ := fun r ↦ ∫ s in (0 : ℝ)..r, (h_lam s - intervalMean T h_lam)
    have hdu_eq : ∀ t ∈ Set.Icc 0 T,
        u.derivVal hT.le t = phiPower (conjExp (p t)) (w t - c₀) := fun t ht ↦ by
      have hvol := (isPeriodicPLaplacianSol_iff_integral hT (hℓ.const_mul lam) u).mp hsol t ht
      rw [hint_eq t, show ∫ s in (0 : ℝ)..t, h_lam s = w t by dsimp [w]; simp [hmean_lam]] at hvol
      have h2 := congrArg (phiPower (conjExp (p t)))
        (by dsimp [c₀]; linarith : phiPower (p t) (u.derivVal hT.le t) = w t - c₀)
      rwa [phiPower_conjExp_phiPower (hp t ht)] at h2
    have hw_cont : ContinuousOn w (Set.Icc 0 T) :=
      (continuous_indicator_primitive hT hh_lam_int).continuousOn.congr fun r hr ↦
        (indicator_primitive_eq_of_mem_Icc T h_lam hr).symm
    have hc_eq : vplShift T p w = c₀ := vplShift_eq_of_integral_eq_zero hT hp_cont hp hw_cont <|
        (intervalIntegral.integral_congr fun t ht ↦ by
          rw [uIcc_of_le hT.le] at ht; exact (hdu_eq t ht).symm).trans
          (u.integral_derivVal_eq_zero hT.le)
    rw [vplHomotopyOp_def hT.le, meanProjQ_def, hmean_h, PeriodicC1.const_zero, add_zero]
    have hderiv_rhs : ∀ s ∈ Set.Icc 0 T,
        (PeriodicC1.projP T hT.le u + vplInvOp T p h_lam).derivVal hT.le s =
          u.derivVal hT.le s := fun s hs ↦ by
      rw [derivVal_add_of_mem_Icc hT.le _ _ hs, PeriodicC1.projP_apply,
        derivVal_const_of_mem_Icc hT.le hs, zero_add,
        vplInvOp_derivVal hT hp_cont hp hp_per hh_lam_int hs]
      change phiPower (conjExp (p s)) (w s - vplShift T p w) = u.derivVal hT.le s
      rw [hc_eq, ← hdu_eq s hs]
    ext ⟨t, ht⟩
    · have h0_eq : (PeriodicC1.projP T hT.le u + vplInvOp T p h_lam).toFun
          ⟨0, left_mem_Icc.mpr hT.le⟩ = u.toFun ⟨0, left_mem_Icc.mpr hT.le⟩ := by
        rw [PeriodicC1.toFun_add, add_apply, PeriodicC1.projP_apply,
          PeriodicC1.const_toFun, ContinuousMap.const_apply,
          ← PeriodicC1.evalZero_apply hT.le (vplInvOp T p h_lam), vplInvOp_eval_zero, add_zero]
      rw [(PeriodicC1.projP T hT.le u + vplInvOp T p h_lam).eq_add_integral' hT.le ⟨t, ht⟩,
        u.eq_add_integral' hT.le ⟨t, ht⟩, h0_eq]
      congr 1; refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le ht.1] at hs; rw [← PeriodicC1.derivVal_def, ← PeriodicC1.derivVal_def]
      exact hderiv_rhs s ⟨hs.1, hs.2.trans ht.2⟩
    · rw [← PeriodicC1.derivVal_of_mem_Icc _ hT.le ht, ← PeriodicC1.derivVal_of_mem_Icc _ hT.le ht]
      exact hderiv_rhs t ht

/-- Fixed-point characterization of `PaperLib.ODE.vplFixedPointOp`: $\mathcal{F}(u) = u$ if and
only if $u$ is a Carathéodory periodic solution of
$(\phi_{p(t)}(u'(t)))' = \ell(t, u(t), u'(t))$. -/
theorem vplFixedPointOp_fixed_iff {T : ℝ} (hT : 0 < T) {p : ℝ → ℝ}
    (hp_cont : ContinuousOn p (Set.Icc 0 T)) (hp : ∀ t ∈ Set.Icc 0 T, 1 < p t)
    (hp_per : p 0 = p T) {ℓ : ℝ → ℝ → ℝ → ℝ} (hℓ : IsCaratheodoryOn T ℓ)
    (u : PeriodicC1 T) : vplFixedPointOp T p ℓ u = u ↔ IsPeriodicPLaplacianSol T p ℓ u := by
  rw [← vplHomotopyOp_one]
  simpa using vplHomotopyOp_fixed_iff hT hp_cont hp hp_per hℓ ⟨zero_lt_one, le_rfl⟩ u

/-- Fixed-point characterization at $\lambda = 0$: $\mathcal{H}(0, u) = u$ if and only if
$u = \iota(a)$ is a constant function solving the averaged equation
$\frac{1}{T}\int_0^T \ell(t, a, 0)\,dt = 0$. -/
theorem vplHomotopyOp_zero_fixed_iff {T : ℝ} (hT : 0 < T) (p : ℝ → ℝ)
    (ℓ : ℝ → ℝ → ℝ → ℝ) (u : PeriodicC1 T) : vplHomotopyOp T p ℓ 0 u = u ↔
      ∃ a : ℝ, u = PeriodicC1.const T a ∧ intervalMean T (fun t ↦ ℓ t a 0) = 0 := by
  rw [vplHomotopyOp_zero hT.le]
  have hmean_const : ∀ a : ℝ, intervalMean T (nemytskiiFun ℓ (PeriodicC1.const T a)) =
        intervalMean T (fun t ↦ ℓ t a 0) := fun a ↦ by
    rw [intervalMean_def, intervalMean_def]; congr 1
    refine intervalIntegral.integral_congr fun t ht ↦ ?_; rw [uIcc_of_le hT.le] at ht
    rw [nemytskiiFun_apply_of_nonneg hT.le, PeriodicC1.val_of_mem_Icc _ hT.le ht,
      PeriodicC1.derivVal_of_mem_Icc _ hT.le ht]; rfl
  constructor
  · intro hfix
    set a : ℝ := u.toFun ⟨0, left_mem_Icc.mpr hT.le⟩ + intervalMean T (nemytskiiFun ℓ u)
    have hu_eq : u = PeriodicC1.const T a := by
      rw [← hfix, PeriodicC1.projP_apply, meanProjQ_def, ← PeriodicC1.const_add]
    have ha0 : u.toFun ⟨0, left_mem_Icc.mpr hT.le⟩ = a := by simp [hu_eq]
    exact ⟨a, hu_eq, by rw [← hmean_const a, ← hu_eq, (by dsimp [a] at ha0; linarith :
      intervalMean T (nemytskiiFun ℓ u) = 0)]⟩
  · rintro ⟨a, rfl, hmean⟩
    rw [PeriodicC1.projP_const, meanProjQ_def, hmean_const a, hmean, PeriodicC1.const_zero,
      add_zero]
private lemma continuous_nemytskii_integral_abs_sub {T : ℝ} (hT : 0 < T)
    {ℓ : ℝ → ℝ → ℝ → ℝ} (hℓ : IsCaratheodoryOn T ℓ) {u₀ : PeriodicC1 T}
    {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ u : PeriodicC1 T, ‖u - u₀‖ < δ →
      ∫ t in (0 : ℝ)..T, |nemytskiiFun ℓ u t - nemytskiiFun ℓ u₀ t| < ε := by
  by_contra! hno
  choose u_seq hu_norm hu_ge using fun n : ℕ ↦ hno (1 / ((n : ℝ) + 1)) (by positivity)
  have hu_tend : Tendsto u_seq atTop (𝓝 u₀) := tendsto_iff_norm_sub_tendsto_zero.mpr <|
    squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ (hu_norm n).le)
      (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  have hlim_u : TendstoUniformlyOn (fun n ↦ (u_seq n).val hT.le)
      (u₀.val hT.le) atTop (Set.Icc 0 T) := by
    rw [Metric.tendstoUniformlyOn_iff]; intro η hη
    filter_upwards [Metric.tendsto_nhds.mp hu_tend η hη] with n hn t ht
    rw [Real.dist_eq, abs_sub_comm, PeriodicC1.val_of_mem_Icc _ hT.le ht,
      PeriodicC1.val_of_mem_Icc _ hT.le ht, ← sub_apply, ← PeriodicC1.toFun_sub]
    exact ((u_seq n - u₀).abs_toFun_le_norm ⟨t, ht⟩).trans_lt (by simpa [dist_eq_norm] using hn)
  have hlim_du : TendstoUniformlyOn (fun n ↦ (u_seq n).derivVal hT.le)
      (u₀.derivVal hT.le) atTop (Set.Icc 0 T) := by
    rw [Metric.tendstoUniformlyOn_iff]; intro η hη
    filter_upwards [Metric.tendsto_nhds.mp hu_tend η hη] with n hn t ht
    rw [Real.dist_eq, abs_sub_comm, PeriodicC1.derivVal_of_mem_Icc _ hT.le ht,
      PeriodicC1.derivVal_of_mem_Icc _ hT.le ht, ← sub_apply,
      ← PeriodicC1.derivFun_sub]
    exact ((u_seq n - u₀).abs_derivFun_le_norm ⟨t, ht⟩).trans_lt (by simpa [dist_eq_norm] using hn)
  have htend := hℓ.tendsto_integral_abs_sub hT.le
    (fun n ↦ ((u_seq n).continuous_val hT.le).continuousOn)
    (fun n ↦ ((u_seq n).continuous_derivVal hT.le).continuousOn)
    (u₀.continuous_val hT.le).continuousOn (u₀.continuous_derivVal hT.le).continuousOn
    hlim_u hlim_du
  have heq_seq : (fun n ↦ ∫ t in (0 : ℝ)..T,
      |ℓ t ((u_seq n).val hT.le t) ((u_seq n).derivVal hT.le t) -
        ℓ t (u₀.val hT.le t) (u₀.derivVal hT.le t)|) =
      fun n ↦ ∫ t in (0 : ℝ)..T, |nemytskiiFun ℓ (u_seq n) t - nemytskiiFun ℓ u₀ t| := by
    ext n; exact intervalIntegral.integral_congr fun t _ ↦ by
      simp [nemytskiiFun_apply_of_nonneg hT.le]
  rw [heq_seq] at htend; linarith [ge_of_tendsto' htend hu_ge]
private lemma continuous_intervalMean_nemytskii {T : ℝ} (hT : 0 < T)
    {ℓ : ℝ → ℝ → ℝ → ℝ} (hℓ : IsCaratheodoryOn T ℓ) :
    Continuous (fun u : PeriodicC1 T ↦ intervalMean T (nemytskiiFun ℓ u)) := by
  refine continuous_iff_continuousAt.mpr fun u₀ ↦ Metric.continuousAt_iff.mpr fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hN⟩ := continuous_nemytskii_integral_abs_sub hT hℓ (show 0 < ε * T by positivity)
  refine ⟨δ, hδ, fun {u} hu ↦ ?_⟩
  rw [Real.dist_eq, ← intervalMean_sub (intervalIntegrable_nemytskiiFun hT.le hℓ u)
    (intervalIntegrable_nemytskiiFun hT.le hℓ u₀)]
  exact (abs_intervalMean_le hT _).trans_lt
    ((mul_lt_mul_of_pos_left (hN u (by simpa [dist_eq_norm] using hu)) (inv_pos.mpr hT)).trans_eq
      (by field_simp [hT.ne']))
private lemma continuous_vplHomotopyOp {T : ℝ} (hT : 0 < T) {p : ℝ → ℝ}
    (hp_cont : ContinuousOn p (Set.Icc 0 T)) (hp : ∀ t ∈ Set.Icc 0 T, 1 < p t)
    (hp_per : p 0 = p T) {ℓ : ℝ → ℝ → ℝ → ℝ} (hℓ : IsCaratheodoryOn T ℓ) :
    Continuous (fun q : ℝ × PeriodicC1 T ↦ vplHomotopyOp T p ℓ q.1 q.2) := by
  rw [continuous_iff_continuousAt]; rintro ⟨lam₀, u₀⟩; rw [Metric.continuousAt_iff]; intro ε hε
  let h₀ := nemytskiiFun ℓ u₀
  have hh₀_int : IntervalIntegrable h₀ volume 0 T := intervalIntegrable_nemytskiiFun hT.le hℓ u₀
  set M₀ : ℝ := ∫ t in (0 : ℝ)..T, |h₀ t|
  have hM₀_nonneg : 0 ≤ M₀ := intervalIntegral.integral_nonneg hT.le fun _ _ ↦ abs_nonneg _
  obtain ⟨δ_K, hδ_K, hK_cont⟩ := norm_vplInvOp_sub_le_of_norm_sub_lt hT hp_cont hp hp_per
    (hh₀_int.const_mul lam₀) (div_pos hε (by norm_num : (0 : ℝ) < 3))
  obtain ⟨δ_N, hδ_N, hN_cont⟩ := continuous_nemytskii_integral_abs_sub hT hℓ
    (show 0 < min (δ_K / (2 * (|lam₀| + 1))) ((ε / 3) * T) by positivity)
  set δ_lam : ℝ := min 1 (δ_K / (2 * (M₀ + 1)))
  refine ⟨min (ε / 3) (min δ_N δ_lam), by positivity, fun {q} hdist ↦ ?_⟩; rcases q with ⟨lam, u⟩
  rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm, Real.norm_eq_abs, max_lt_iff] at hdist
  rcases hdist with ⟨hlam_lt, hu_lt⟩; let h := nemytskiiFun ℓ u
  have hh_int : IntervalIntegrable h volume 0 T := intervalIntegrable_nemytskiiFun hT.le hℓ u
  have hN_small := hN_cont u (hu_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have hN_nonneg : 0 ≤ ∫ t in (0 : ℝ)..T, |h t - h₀ t| :=
    intervalIntegral.integral_nonneg hT.le fun _ _ ↦ abs_nonneg _
  have hP_est : ‖PeriodicC1.projP T hT.le u - PeriodicC1.projP T hT.le u₀‖ < ε / 3 := by
    rw [← map_sub]; exact ((PeriodicC1.projP T hT.le).le_opNorm _).trans_lt
      ((mul_le_mul_of_nonneg_right ((ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul (PeriodicC1.opNorm_constCLM_le T) (PeriodicC1.opNorm_evalZero_le hT.le)
          (norm_nonneg _) zero_le_one)) (norm_nonneg _)).trans_lt
        (by simpa using hu_lt.trans_le (min_le_left _ _)))
  have hQ_est : ‖meanProjQ T h - meanProjQ T h₀‖ < ε / 3 := by
    rw [meanProjQ_def, meanProjQ_def, ← PeriodicC1.const_sub, PeriodicC1.norm_const hT.le,
      ← intervalMean_sub hh_int hh₀_int]
    exact (abs_intervalMean_le hT _).trans_lt
      ((mul_lt_mul_of_pos_left (hN_small.trans_le (min_le_right _ _))
        (inv_pos.mpr hT)).trans_eq (by field_simp [hT.ne']))
  have hL1_lam : ∫ t in (0 : ℝ)..T, |lam * h t - lam₀ * h₀ t| < δ_K := by
    have hsplit := intervalIntegral.integral_mono_on hT.le
      ((hh_int.const_mul lam).sub (hh₀_int.const_mul lam₀)).abs
      (((hh_int.sub hh₀_int).abs.const_mul |lam|).add (hh₀_int.abs.const_mul |lam - lam₀|))
      fun t _ ↦ by
        rw [show lam * h t - lam₀ * h₀ t = lam * (h t - h₀ t) + (lam - lam₀) * h₀ t by ring,
          ← abs_mul, ← abs_mul]; exact abs_add_le _ _
    rw [intervalIntegral.integral_add ((hh_int.sub hh₀_int).abs.const_mul |lam|)
      (hh₀_int.abs.const_mul |lam - lam₀|),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hsplit
    have hlam_lt_d := hlam_lt.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have hlam_bnd : |lam| ≤ |lam₀| + 1 := by
      have := hlam_lt_d.trans_le (min_le_left _ _); linarith [abs_sub_abs_le_abs_sub lam lam₀]
    have h1_ne : |lam₀| + 1 ≠ 0 := by positivity
    have h2_ne : M₀ + 1 ≠ 0 := by positivity
    have hterm1 : |lam| * (∫ t in (0 : ℝ)..T, |h t - h₀ t|) < δ_K / 2 :=
      (mul_le_mul_of_nonneg_right hlam_bnd hN_nonneg).trans_lt
        ((mul_lt_mul_of_pos_left (hN_small.trans_le (min_le_left _ _)) (by positivity)).trans_eq
          (by field_simp [h1_ne]))
    have hterm2 : |lam - lam₀| * M₀ < δ_K / 2 :=
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (abs_nonneg _)).trans_lt
        ((mul_lt_mul_of_pos_right (hlam_lt_d.trans_le (min_le_right _ _)) (by positivity)).trans_eq
          (by field_simp [h2_ne]))
    linarith
  have hK_est := hK_cont (hh_int.const_mul lam) hL1_lam
  rw [dist_eq_norm, vplHomotopyOp_def hT.le, vplHomotopyOp_def hT.le, add_sub_add_comm,
    add_sub_add_comm]
  exact ((norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)).trans_lt (by linarith)

/-- Compact admissibility of the homotopy $\mathcal{H}(\lambda, u)$ on any bounded open
subset $\Omega \subset C_T^1$ having no fixed points on $\partial\Omega$ for
$\lambda \in [0, 1]$. -/
theorem isCompactAdmissibleHomotopyOn_vplHomotopyOp {T : ℝ} (hT : 0 < T) {p : ℝ → ℝ}
    (hp_cont : ContinuousOn p (Set.Icc 0 T)) (hp : ∀ t ∈ Set.Icc 0 T, 1 < p t)
    (hp_per : p 0 = p T) {ℓ : ℝ → ℝ → ℝ → ℝ} (hℓ : IsCaratheodoryOn T ℓ)
    {Ω : Set (PeriodicC1 T)} (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hfr : ∀ lam ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ frontier Ω, vplHomotopyOp T p ℓ lam u ≠ u) :
    Dynamics.IsCompactAdmissibleHomotopyOn (vplHomotopyOp T p ℓ) Ω := by
  have hcont := continuous_vplHomotopyOp hT hp_cont hp hp_per hℓ
  obtain ⟨M₀, _, hM₀⟩ := integral_abs_le_of_uniformIntegrable hT.le
    (uniformIntegrable_image_nemytskii_of_bounded hT hℓ hΩ_bdd)
  let ℰ_lam : Set (ℝ → ℝ) :=
    {g | ∃ lam ∈ Set.Icc (0 : ℝ) 1, ∃ u ∈ Ω, g = fun t ↦ lam * nemytskiiFun ℓ u t}
  have hequi_lam : UniformIntegrable (Subtype.val : ℰ_lam → ℝ → ℝ) 1
      (volume.restrict (Set.Icc 0 T)) := by
    obtain ⟨R, hR⟩ := hΩ_bdd.subset_closedBall (0 : PeriodicC1 T); set ρ : ℝ := max R 0 + 1
    obtain ⟨α, hα_int, hα_ae⟩ := hℓ.2.2 ρ (by positivity)
    refine (memLp_one_iff_integrable.mpr hα_int).uniformIntegrable_of_eNorm_le le_rfl
      ENNReal.one_ne_top ?_ ?_
    · rintro ⟨_, lam, _, u, _, rfl⟩
      exact ((hℓ.aestronglyMeasurable_comp (u.continuous_val hT.le).continuousOn
        (u.continuous_derivVal hT.le).continuousOn).const_mul lam).congr
        ((ae_restrict_iff' measurableSet_Icc).mpr
          (Eventually.of_forall fun t _ ↦ by dsimp only; rw [nemytskiiFun_apply_of_nonneg hT.le]))
    · rintro ⟨_, lam, hlam, u, huΩ, rfl⟩; have huR : ‖u‖ ≤ max R 0 :=
        (by simpa [Metric.mem_closedBall, dist_zero_right] using hR huΩ : ‖u‖ ≤ R).trans
          (le_max_left R 0)
      filter_upwards [hα_ae, ae_restrict_mem measurableSet_Icc] with t ht hmem
      rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs, abs_mul, abs_of_nonneg hlam.1,
        nemytskiiFun_apply_of_nonneg hT.le]
      exact ENNReal.ofReal_le_ofReal (((mul_le_of_le_one_left (abs_nonneg _) hlam.2).trans (ht _ _
        ((u.val_of_mem_Icc hT.le hmem ▸ u.abs_toFun_le_norm ⟨t, hmem⟩).trans
          (huR.trans (by linarith)))
        ((u.derivVal_of_mem_Icc hT.le hmem ▸ u.abs_derivFun_le_norm ⟨t, hmem⟩).trans
          (huR.trans (by linarith))))).trans (le_abs_self _))
  let K_box : Set (PeriodicC1 T) := (closure (PeriodicC1.projP T hT.le '' Ω) +
      PeriodicC1.const T '' Set.Icc (-(T⁻¹ * M₀)) (T⁻¹ * M₀)) + closure (vplInvOp T p '' ℰ_lam)
  have hK_sum : IsCompact K_box := ((PeriodicC1.isCompact_closure_projP_image hT.le hΩ_bdd).add
      (isCompact_Icc.image (PeriodicC1.constCLM T).continuous)).add
      (isCompact_closure_vplInvOp_image_of_uniformIntegrable hT hp_cont hp hp_per hequi_lam)
  let K_img : Set (PeriodicC1 T) := closure
    ((fun q : ℝ × PeriodicC1 T ↦ vplHomotopyOp T p ℓ q.1 q.2) '' (Set.Icc (0 : ℝ) 1 ×ˢ Ω))
  have hcomp_img : IsCompact K_img := hK_sum.of_isClosed_subset isClosed_closure
    (closure_minimal (by
      rintro _ ⟨⟨lam, u⟩, ⟨hlam, huΩ⟩, rfl⟩; dsimp only [K_box]; rw [vplHomotopyOp_def hT.le]
      exact Set.add_mem_add (Set.add_mem_add (subset_closure ⟨u, huΩ, rfl⟩)
        ⟨intervalMean T (nemytskiiFun ℓ u), abs_le.mp ((abs_intervalMean_le hT _).trans
          (mul_le_mul_of_nonneg_left (hM₀ _ ⟨u, huΩ, rfl⟩) (inv_nonneg.mpr hT.le))), rfl⟩)
        (subset_closure ⟨_, ⟨lam, hlam, u, huΩ, rfl⟩, rfl⟩)) hK_sum.isClosed)
  refine ⟨hΩ_open, hcont.continuousOn, hcomp_img, ?_⟩
  let Z : Set (ℝ × PeriodicC1 T) := (Set.Icc (0 : ℝ) 1 ×ˢ (closure Ω ∩ K_img)) ∩
    (fun q : ℝ × PeriodicC1 T ↦ (vplHomotopyOp T p ℓ q.1 q.2, q.2)) ⁻¹' diagonal (PeriodicC1 T)
  have hZ_comp : IsCompact Z := (isCompact_Icc.prod (hcomp_img.inter_left isClosed_closure)
    ).inter_right ((isClosed_diagonal (X := PeriodicC1 T)).preimage (hcont.prodMk continuous_snd))
  have hfix_eq : {u ∈ Ω | ∃ lam ∈ Set.Icc (0 : ℝ) 1, vplHomotopyOp T p ℓ lam u = u} =
      Prod.snd '' Z := by
    ext u; refine ⟨fun ⟨huΩ, lam, hlam, hfix⟩ ↦ ⟨(lam, u), ⟨⟨hlam, subset_closure huΩ,
      subset_closure ⟨(lam, u), ⟨hlam, huΩ⟩, hfix⟩⟩, hfix⟩, rfl⟩, ?_⟩
    rintro ⟨⟨lam, v⟩, ⟨⟨hlam, hv_cl, _⟩, hv_fix⟩, rfl⟩; refine ⟨?_, lam, hlam, hv_fix⟩
    by_contra hv_not; exact hfr lam hlam v ⟨hv_cl, by rwa [hΩ_open.interior_eq]⟩ hv_fix
  rw [hfix_eq]; exact hZ_comp.image continuous_snd
private lemma leraySchauderIndex_real_eq_finiteDimFixedPointIndex
    {φ : ℝ → ℝ} (hφ : Continuous φ) {V : Set ℝ} (hV_open : IsOpen V)
    (hV_bdd : Bornology.IsBounded V) (hfr : ∀ x ∈ frontier V, φ x ≠ x) :
    Dynamics.leraySchauderIndex φ V = Dynamics.finiteDimFixedPointIndex φ V := by
  have hfix_cl : {x ∈ V | φ x = x} = {x ∈ closure V | φ x = x} := by
    ext x; refine ⟨fun h ↦ ⟨subset_closure h.1, h.2⟩, fun h ↦ ⟨?_, h.2⟩⟩
    by_contra hx; exact hfr x ⟨h.1, by rwa [hV_open.interior_eq]⟩ h.2
  have hcl_comp : IsCompact (closure V) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure hV_bdd.closure
  have hfix_comp : IsCompact {x ∈ V | φ x = x} :=
    hfix_cl ▸ hcl_comp.inter_right (isClosed_diagonal.preimage (hφ.prodMk continuous_id))
  choose W hWo hWb hFW hWcl using (show ∃ W : Set ℝ,
      IsOpen W ∧ Bornology.IsBounded W ∧ {x ∈ V | φ x = x} ⊆ W ∧ closure W ⊆ V from by
    have hpt : ∀ x : {x ∈ V | φ x = x}, ∃ r > 0, Metric.closedBall x.val r ⊆ V := fun x ↦ by
      obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.mp hV_open x.val x.property.1
      exact ⟨min (δ / 2) 1, lt_min (half_pos hδ) zero_lt_one,
        (Metric.closedBall_subset_ball ((min_le_left _ _).trans_lt (half_lt_self hδ))).trans hb⟩
    choose r hr_pos hr_sub using hpt; obtain ⟨s, hsK⟩ := hfix_comp.elim_finite_subcover
      (fun x : {x ∈ V | φ x = x} ↦ Metric.ball x.val (r x)) (fun _ ↦ Metric.isOpen_ball)
      fun y hy ↦ mem_iUnion.mpr ⟨⟨y, hy⟩, Metric.mem_ball_self (hr_pos ⟨y, hy⟩)⟩
    exact ⟨⋃ x ∈ s, Metric.ball x.val (r x), isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball,
      (Bornology.isBounded_biUnion_finset s).mpr fun _ _ ↦ Metric.isBounded_ball, hsK,
      (closure_minimal (iUnion₂_mono fun _ _ ↦ Metric.ball_subset_closedBall)
        (isClosed_biUnion_finset fun _ _ ↦ Metric.isClosed_closedBall)).trans
        (iUnion₂_subset fun x _ ↦ hr_sub x)⟩)
  let V₀ : Submodule ℝ ℝ := ⊤; rw [Dynamics.leraySchauderIndex_eq_of_approx
    ⟨hV_open, hφ.continuousOn, Metric.isCompact_of_isClosed_isBounded isClosed_closure
      ((hcl_comp.image hφ).isBounded.subset (image_mono subset_closure)).closure, hfix_comp⟩
    ⟨hWo, hWb, hFW, hWcl, inferInstance, hφ.continuousOn, fun _ _ ↦ Submodule.mem_top, fun x hx ↦ by
      rw [sub_self, norm_zero, norm_pos_iff, sub_ne_zero]
      exact fun hEq ↦ hx.2 (hWo.interior_eq.symm ▸ hFW ⟨hWcl hx.1, hEq.symm⟩)⟩]
  let eTop : V₀ ≃L[ℝ] ℝ := Submodule.topEquiv.toContinuousLinearEquiv
  have hrest_eq : Dynamics.restrictToSubmodule V₀ φ = eTop.symm ∘ φ ∘ eTop := by
    ext x : 1; exact Subtype.ext (Dynamics.restrictToSubmodule_coe (g := φ) Submodule.mem_top)
  have hadm_V : Dynamics.IsIterateAdmissiblePair 1 φ V := by
    rw [Dynamics.isIterateAdmissiblePair_one_iff_isDegreeAdmissiblePair]
    refine ⟨hV_open, continuousOn_id.sub hφ.continuousOn, fun x ⟨hfx, hxcl⟩ ↦ ?_, ?_⟩
    · rw [mem_preimage, mem_singleton_iff, Dynamics.displacementMap_apply, sub_eq_zero] at hfx
      by_contra hxV; exact hfr x ⟨hxcl, by rwa [hV_open.interior_eq]⟩ hfx.symm
    · rw [(by ext x; simp [Dynamics.degreeZeroLocus_def, Dynamics.displacementMap_apply,
        sub_eq_zero, eq_comm, and_comm] :
        Dynamics.degreeZeroLocus (Dynamics.displacementMap φ) V = {x ∈ closure V | φ x = x})]
      exact hfix_cl ▸ hfix_comp
  have hadm_W : Dynamics.IsIterateAdmissiblePair 1 φ W :=
    hadm_V.of_subset_union_disjoint_left hWo isOpen_empty (subset_closure.trans hWcl)
      (Set.disjoint_empty W) fun x hx ↦ Or.inl (hFW ⟨hx.2, hx.1⟩)
  have hadm_V₀ : Dynamics.IsIterateAdmissiblePair 1 (eTop.symm ∘ φ ∘ eTop)
      ((Subtype.val : V₀ → ℝ) ⁻¹' W) := hadm_W.comapHomeomorph eTop.symm.toHomeomorph
  rw [hrest_eq]; have hcomp := Dynamics.finiteDimFixedPointIndex_comp_eq (f := (eTop : V₀ → ℝ))
    (g := (eTop.symm ∘ φ : ℝ → V₀)) (by simpa [Function.comp_assoc] using hadm_V₀)
    (by rwa [show (eTop : V₀ → ℝ) ∘ (eTop.symm ∘ φ) = φ by ext x; simp] :
      Dynamics.IsIterateAdmissiblePair 1 ((eTop : V₀ → ℝ) ∘ (eTop.symm ∘ φ)) W)
    eTop.continuous.continuousOn (eTop.symm.continuous.comp hφ).continuousOn
    (fun _ hx ↦ hadm_V₀.subset hx)
    (fun y hy ↦ by change φ y ∈ W; rw [show φ y = y from hy.1]; exact hadm_W.subset hy)
  rw [(by convert hcomp using 2 <;> (ext x; simp) :
    Dynamics.finiteDimFixedPointIndex (eTop.symm ∘ φ ∘ eTop)
      ((Subtype.val : V₀ → ℝ) ⁻¹' W) = Dynamics.finiteDimFixedPointIndex φ W)]
  refine ((Dynamics.isFixedPointIndex_finiteDimFixedPointIndex ℝ).excision
    hadm_V hWo (subset_closure.trans hWcl) ?_).symm
  rw [hadm_V.iterateFixedLocus_one_eq_fixedPoints_inter]; exact fun x hx ↦ hFW ⟨hx.2, hx.1⟩
private lemma finiteDimFixedPointIndex_real_add_eq_brouwerDegree1D
    {L : ℝ → ℝ} (hL : Continuous L) {V : Set ℝ} (hV_open : IsOpen V)
    (hV_bdd : Bornology.IsBounded V) (hfr : ∀ x ∈ frontier V, L x ≠ 0) :
    Dynamics.finiteDimFixedPointIndex (fun a ↦ a + L a) V =
      Dynamics.brouwerDegree1D (fun a ↦ -L a) V 0 := by
  have huniq := Dynamics.isBrouwerDegree_eq_brouwerDegree1D
    (((Dynamics.isFixedPointIndex_finiteDimFixedPointIndex ℝ).displacementTransfer
      ).isBrouwerDegree fun hfg ↦ by
        simp only [Dynamics.displacementTransfer_apply]
        exact Dynamics.finiteDimFixedPointIndex_congr_eqOn fun x hx ↦ by
          simp [Dynamics.displacementMap_apply, hfg (subset_closure hx)])
    hV_open hV_bdd hL.neg.continuousOn
    (by rintro ⟨x, hxfr, hfx⟩; exact hfr x hxfr (neg_eq_zero.mp hfx))
  simp only [Dynamics.displacementTransfer_apply] at huniq
  rwa [(by ext a; simp [Dynamics.displacementMap_apply, sub_eq_add_neg] :
    Dynamics.displacementMap (Dynamics.affineShift (-L) 0) = fun a ↦ a + L a)] at huniq
private lemma brouwerDegree1D_neg {L : ℝ → ℝ} (hL : Continuous L) {V : Set ℝ}
    (hV_open : IsOpen V) (hV_bdd : Bornology.IsBounded V) (hfr : ∀ x ∈ frontier V, L x ≠ 0) :
    Dynamics.brouwerDegree1D (fun a ↦ -L a) V 0 = -Dynamics.brouwerDegree1D L V 0 := by
  obtain ⟨B, h, hh_pos, hB_disj, hB_props, hy₀_diff⟩ :=
    Dynamics.exists_finset_pairwiseDisjoint_Ioo_subset_and_notMem_image_diff
      hV_open hV_bdd hL.continuousOn (by rintro ⟨x, hxfr, hfx⟩; exact hfr x hxfr hfx)
  have hdeg : ∀ (g : ℝ → ℝ), Continuous g → (∀ p ∈ B, g ((p.1 : ℝ) * h) ≠ 0) →
      (∀ p ∈ B, g ((p.2 : ℝ) * h) ≠ 0) → (0 : ℝ) ∉ g '' (closure V \ ⋃ p ∈ B,
        Set.Ioo ((p.1 : ℝ) * h) ((p.2 : ℝ) * h)) → Dynamics.brouwerDegree1D g V 0 = ∑ p ∈ B,
        Dynamics.intervalBrouwerDegree g ((p.1 : ℝ) * h) ((p.2 : ℝ) * h) 0 := fun g hg h1 h2 hd ↦ by
    rw [← Dynamics.brouwerDegree_real_eq_brouwerDegree1D]
    exact @Dynamics.brouwerDegree_eq_sum_intervalBrouwerDegree_of_subset
      Dynamics.instBrouwerDegreeTheoryReal (ℤ × ℤ) B
      (fun p ↦ (p.1 : ℝ) * h) (fun p ↦ (p.2 : ℝ) * h) g V 0 hV_open hV_bdd hg.continuousOn
      (fun p hp ↦ Set.Ioo_subset_Icc_self.trans (hB_props p hp).2.1) (fun _ _ ↦ hg.continuousOn)
      h1 h2 hB_disj hd
  change Dynamics.brouwerDegree1D (-L) V 0 = -Dynamics.brouwerDegree1D L V 0
  rw [hdeg (-L) hL.neg (fun p hp ↦ neg_ne_zero.mpr (hB_props p hp).2.2.1)
      (fun p hp ↦ neg_ne_zero.mpr (hB_props p hp).2.2.2)
      (by rintro ⟨x, hx, hfx⟩; exact hy₀_diff ⟨x, hx, neg_eq_zero.mp hfx⟩),
    hdeg L hL (fun p hp ↦ (hB_props p hp).2.2.1) (fun p hp ↦ (hB_props p hp).2.2.2) hy₀_diff,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun p hp ↦ ?_; have hlt : (p.1 : ℝ) * h < (p.2 : ℝ) * h :=
    mul_lt_mul_of_pos_right (by exact_mod_cast (hB_props p hp).1) hh_pos
  rcases lt_or_gt_of_ne (hB_props p hp).2.2.1 with ha_lt | ha_gt <;>
    rcases lt_or_gt_of_ne (hB_props p hp).2.2.2 with hb_lt | hb_gt
  · simp [Dynamics.intervalBrouwerDegree_eq_zero_of_lt_of_lt (f := L) ha_lt hb_lt,
      Dynamics.intervalBrouwerDegree_eq_zero_of_gt_of_gt (f := -L)
        (neg_pos.mpr ha_lt) (neg_pos.mpr hb_lt)]
  · simp [Dynamics.intervalBrouwerDegree_eq_one_of_lt_of_lt (f := L) hlt ha_lt hb_gt,
      Dynamics.intervalBrouwerDegree_eq_neg_one_of_gt_of_lt (f := -L) hlt
        (neg_pos.mpr ha_lt) (neg_neg_of_pos hb_gt)]
  · simp [Dynamics.intervalBrouwerDegree_eq_neg_one_of_gt_of_lt (f := L) hlt ha_gt hb_lt,
      Dynamics.intervalBrouwerDegree_eq_one_of_lt_of_lt (f := -L) hlt
        (neg_neg_of_pos ha_gt) (neg_pos.mpr hb_lt)]
  · simp [Dynamics.intervalBrouwerDegree_eq_zero_of_gt_of_gt (f := L) ha_gt hb_gt,
      Dynamics.intervalBrouwerDegree_eq_zero_of_lt_of_lt (f := -L)
        (neg_neg_of_pos ha_gt) (neg_neg_of_pos hb_gt)]

/-- **Continuation theorem for periodic variable-exponent $p(t)$-Laplacian equations.**
Let $\Omega \subset C_T^1$ be open and bounded such that:
* $(H_1)$ for every $\lambda \in (0, 1)$, $(\phi_{p(t)}(u'(t)))' = \lambda \ell(t, u(t), u'(t))$
  has no solution $u \in \partial\Omega$;
* $(H_2)$ for every $a \in \mathbb{R}$ with $\iota(a) \in \partial\Omega$,
  $\frac{1}{T}\int_0^T \ell(t, a, 0)\,dt \neq 0$;
* $(H_3)$ $\deg_{\mathrm{B}}(a \mapsto \frac{1}{T}\int_0^T \ell(t, a, 0)\,dt,\,
  \iota^{-1}(\Omega),\, 0) \neq 0$.

Then $(\phi_{p(t)}(u'(t)))' = \ell(t, u(t), u'(t))$ admits at least one Carathéodory
$T$-periodic solution $u \in \overline{\Omega}$. -/
theorem exists_periodicPLaplacianSol_of_brouwerDegree_ne_zero {T : ℝ} (hT : 0 < T)
    {p : ℝ → ℝ} (hp_cont : ContinuousOn p (Set.Icc 0 T)) (hp : ∀ t ∈ Set.Icc 0 T, 1 < p t)
    (hp_per : p 0 = p T) {ℓ : ℝ → ℝ → ℝ → ℝ} (hℓ : IsCaratheodoryOn T ℓ)
    {Ω : Set (PeriodicC1 T)} (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hH₁ : ∀ lam ∈ Set.Ioo (0 : ℝ) 1, ∀ u ∈ frontier Ω,
      ¬ IsPeriodicPLaplacianSol T p (fun t x y ↦ lam * ℓ t x y) u)
    (hH₂ : ∀ a ∈ (PeriodicC1.const T) ⁻¹' frontier Ω, intervalMean T (fun t ↦ ℓ t a 0) ≠ 0)
    (hH₃ : Dynamics.brouwerDegree1D (fun a ↦ intervalMean T (fun t ↦ ℓ t a 0))
      ((PeriodicC1.const T) ⁻¹' Ω) 0 ≠ 0) : ∃ u ∈ closure Ω, IsPeriodicPLaplacianSol T p ℓ u := by
  by_cases hbdry : ∃ u ∈ frontier Ω, IsPeriodicPLaplacianSol T p ℓ u
  · obtain ⟨u, hu_fr, hsol⟩ := hbdry; exact ⟨u, frontier_subset_closure hu_fr, hsol⟩
  · push Not at hbdry
    have hH_adm := isCompactAdmissibleHomotopyOn_vplHomotopyOp hT hp_cont hp hp_per hℓ
      hΩ_open hΩ_bdd fun lam hlam u hu hfix ↦ by
        rcases eq_or_lt_of_le hlam.1 with rfl | hlam_pos
        · obtain ⟨a, rfl, hmean⟩ := (vplHomotopyOp_zero_fixed_iff hT p ℓ u).mp hfix
          exact hH₂ a hu hmean
        · rcases eq_or_lt_of_le hlam.2 with rfl | hlam_lt
          · rw [vplHomotopyOp_one] at hfix
            exact hbdry u hu ((vplFixedPointOp_fixed_iff hT hp_cont hp hp_per hℓ u).mp hfix)
          · exact hH₁ lam ⟨hlam_pos, hlam_lt⟩ u hu
              ((vplHomotopyOp_fixed_iff hT hp_cont hp hp_per hℓ ⟨hlam_pos, hlam.2⟩ u).mp hfix)
    let f : PeriodicC1 T → ℝ := fun u ↦ u.evalZero T hT.le + intervalMean T (nemytskiiFun ℓ u)
    let g : ℝ → PeriodicC1 T := PeriodicC1.const T; let V : Set ℝ := (PeriodicC1.const T) ⁻¹' Ω
    let L : ℝ → ℝ := fun a ↦ intervalMean T (fun t ↦ ℓ t a 0); have hf_cont : Continuous f :=
      (PeriodicC1.evalZero T hT.le).continuous.add (continuous_intervalMean_nemytskii hT hℓ)
    have hg_cont : Continuous g := (PeriodicC1.constCLM T).continuous
    have hV_open : IsOpen V := PeriodicC1.isOpen_preimage_const T hΩ_open
    have hV_bdd : Bornology.IsBounded V := PeriodicC1.isBounded_preimage_const hT.le hΩ_bdd
    have hfg_eq : f ∘ g = fun a ↦ a + L a := by
      ext a
      dsimp [f, g, L]
      rw [PeriodicC1.evalZero_apply, PeriodicC1.const_toFun, ContinuousMap.const_apply,
        intervalMean_def, intervalMean_def]
      congr 2
      exact intervalIntegral.integral_congr fun t ht ↦ by
        rw [uIcc_of_le hT.le] at ht
        rw [nemytskiiFun_apply_of_nonneg hT.le, PeriodicC1.val_of_mem_Icc _ hT.le ht,
          PeriodicC1.derivVal_of_mem_Icc _ hT.le ht, PeriodicC1.const_toFun,
          PeriodicC1.const_derivFun, ContinuousMap.const_apply, zero_apply]
    have hL_cont : Continuous L :=
      (by ext a; rw [hfg_eq]; dsimp; ring : (fun a : ℝ ↦ (f ∘ g) a - a) = L) ▸
        (hf_cont.comp hg_cont).sub continuous_id
    have hfr_L : ∀ a ∈ frontier V, L a ≠ 0 := fun a ha ↦
      hH₂ a (PeriodicC1.frontier_preimage_const_subset T Ω ha)
    have hgf_eq : g ∘ f = vplHomotopyOp T p ℓ 0 := by
      ext u ⟨t, ht⟩ <;> simp [g, f, vplHomotopyOp_zero hT.le, PeriodicC1.projP_apply,
        meanProjQ_def, PeriodicC1.evalZero_apply]
    have hcomp_f : IsCompact (closure (f '' Ω)) := by
      obtain ⟨R, hR⟩ := hΩ_bdd.subset_closedBall (0 : PeriodicC1 T)
      obtain ⟨M₀, _, hM₀⟩ := integral_abs_le_of_uniformIntegrable hT.le
        (uniformIntegrable_image_nemytskii_of_bounded hT hℓ hΩ_bdd)
      refine Metric.isCompact_of_isClosed_isBounded isClosed_closure
        ((Metric.isBounded_closedBall (x := (0 : ℝ)) (r := max R 0 + T⁻¹ * M₀)).subset ?_).closure
      rintro _ ⟨u, huΩ, rfl⟩; rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
      have huR : ‖u‖ ≤ max R 0 :=
        (by simpa [Metric.mem_closedBall, dist_zero_right] using hR huΩ : ‖u‖ ≤ R).trans
          (le_max_left R 0)
      exact (abs_add_le _ _).trans (add_le_add ((u.abs_toFun_le_norm ⟨0, left_mem_Icc.mpr hT.le⟩
        ).trans huR) ((abs_intervalMean_le hT _).trans
          (mul_le_mul_of_nonneg_left (hM₀ _ ⟨u, huΩ, rfl⟩) (inv_nonneg.mpr hT.le))))
    have hfg_adm : Dynamics.IsCompactAdmissibleOn (f ∘ g) (Set.univ ∩ g ⁻¹' Ω) := by
      rw [univ_inter]
      have hcl_V := Metric.isCompact_of_isClosed_isBounded isClosed_closure hV_bdd.closure
      refine ⟨hV_open, (hf_cont.comp hg_cont).continuousOn,
        Metric.isCompact_of_isClosed_isBounded isClosed_closure
          ((hcl_V.image (hf_cont.comp hg_cont)).isBounded.subset
            (image_mono subset_closure)).closure,
        ?_⟩
      rw [(by ext a; refine ⟨fun h ↦ ⟨subset_closure h.1, h.2⟩, fun h ↦ ⟨?_, h.2⟩⟩
              by_contra ha_not; exact hfr_L a ⟨h.1, by rwa [hV_open.interior_eq]⟩
                (by rw [hfg_eq] at h; dsimp at h; linarith [h.2]) :
        {a ∈ V | (f ∘ g) a = a} = {a ∈ closure V | (f ∘ g) a = a})]
      exact hcl_V.inter_right
        (isClosed_diagonal.preimage ((hf_cont.comp hg_cont).prodMk continuous_id))
    have hcomm := Dynamics.leraySchauderIndex_comp_eq hΩ_open isOpen_univ
      hf_cont.continuousOn hg_cont.continuousOn
      (by simpa [hgf_eq] using hH_adm.at_mem ⟨le_rfl, zero_le_one⟩)
      hfg_adm (by simpa using hcomp_f)
    simp only [preimage_univ, inter_univ, univ_inter] at hcomm
    have hidx_1 : Dynamics.leraySchauderIndex (vplHomotopyOp T p ℓ 1) Ω =
        -Dynamics.brouwerDegree1D L V 0 := by
      rw [← Dynamics.leraySchauderIndex_homotopy hH_adm, ← hgf_eq, hcomm, hfg_eq]
      change Dynamics.leraySchauderIndex (id + L) V = -Dynamics.brouwerDegree1D L V 0
      rw [leraySchauderIndex_real_eq_finiteDimFixedPointIndex (continuous_id.add hL_cont)
          hV_open hV_bdd (fun a ha hfix ↦ hfr_L a ha (by dsimp at hfix; linarith))]
      change Dynamics.finiteDimFixedPointIndex (fun a ↦ a + L a) V = -Dynamics.brouwerDegree1D L V 0
      rw [finiteDimFixedPointIndex_real_add_eq_brouwerDegree1D hL_cont hV_open hV_bdd hfr_L,
        brouwerDegree1D_neg hL_cont hV_open hV_bdd hfr_L]
    obtain ⟨u, huΩ, hfix1⟩ := Dynamics.exists_fixedPoint_of_leraySchauderIndex_ne_zero
      (hH_adm.at_mem ⟨zero_le_one, le_rfl⟩) (hidx_1 ▸ neg_ne_zero.mpr hH₃)
    rw [vplHomotopyOp_one] at hfix1
    exact ⟨u, subset_closure huΩ, (vplFixedPointOp_fixed_iff hT hp_cont hp hp_per hℓ u).mp hfix1⟩

/-- **Ball sign-change corollary.** On $\Omega = B(0, R) \subset C_T^1$ ($R > 0$), if $(H_1)$
holds on $\partial B(0, R)$ and the averaged reaction changes sign between $-R$ and $R$, i.e.
$\bigl(\frac{1}{T}\int_0^T \ell(t, -R, 0)\,dt\bigr)\bigl(\frac{1}{T}\int_0^T \ell(t, R, 0)\,dt\bigr)
< 0$, then $(\phi_{p(t)}(u'(t)))' = \ell(t, u(t), u'(t))$ admits at least one Carathéodory
$T$-periodic solution $u \in \overline{B}(0, R)$. -/
theorem exists_periodicPLaplacianSol_ball_of_sign_change {T : ℝ} (hT : 0 < T)
    {p : ℝ → ℝ} (hp_cont : ContinuousOn p (Set.Icc 0 T)) (hp : ∀ t ∈ Set.Icc 0 T, 1 < p t)
    (hp_per : p 0 = p T) {ℓ : ℝ → ℝ → ℝ → ℝ} (hℓ : IsCaratheodoryOn T ℓ) {R : ℝ} (hR : 0 < R)
    (hH₁ : ∀ lam ∈ Set.Ioo (0 : ℝ) 1, ∀ u ∈ frontier (Metric.ball (0 : PeriodicC1 T) R),
      ¬ IsPeriodicPLaplacianSol T p (fun t x y ↦ lam * ℓ t x y) u)
    (hsign : intervalMean T (fun t ↦ ℓ t (-R) 0) * intervalMean T (fun t ↦ ℓ t R 0) < 0) :
    ∃ u ∈ Metric.closedBall (0 : PeriodicC1 T) R, IsPeriodicPLaplacianSol T p ℓ u := by
  let L : ℝ → ℝ := fun a ↦ intervalMean T (fun t ↦ ℓ t a 0)
  have hpre : (PeriodicC1.const T) ⁻¹' Metric.ball (0 : PeriodicC1 T) R = Set.Ioo (-R) R := by
    ext a; simp only [mem_preimage, Metric.mem_ball, dist_zero_right,
      PeriodicC1.norm_const hT.le, mem_Ioo, abs_lt]
  have hH₂ : ∀ a ∈ (PeriodicC1.const T) ⁻¹' frontier (Metric.ball (0 : PeriodicC1 T) R),
      L a ≠ 0 := fun a ha ↦ by
    have hcl := Metric.closure_ball_subset_closedBall ha.1
    have hnot := ha.2; rw [Metric.isOpen_ball.interior_eq] at hnot
    rw [Metric.mem_closedBall, dist_zero_right, PeriodicC1.norm_const hT.le] at hcl
    rw [Metric.mem_ball, dist_zero_right, PeriodicC1.norm_const hT.le] at hnot
    rcases (abs_eq hR.le).mp (le_antisymm hcl (not_lt.mp hnot)) with rfl | rfl
    · exact right_ne_zero_of_mul hsign.ne
    · exact left_ne_zero_of_mul hsign.ne
  have hL_cont : Continuous L := by
    have heqL : (fun a : ℝ ↦ intervalMean T (nemytskiiFun ℓ (PeriodicC1.const T a))) = L := by
      ext a; dsimp [L]; rw [intervalMean_def, intervalMean_def]; congr 1
      exact intervalIntegral.integral_congr fun t ht ↦ by
        rw [uIcc_of_le hT.le] at ht; rw [nemytskiiFun_apply_of_nonneg hT.le,
          PeriodicC1.val_of_mem_Icc _ hT.le ht, PeriodicC1.derivVal_of_mem_Icc _ hT.le ht]; rfl
    exact heqL ▸ (continuous_intervalMean_nemytskii hT hℓ).comp (PeriodicC1.constCLM T).continuous
  have hH₃ : Dynamics.brouwerDegree1D L
      ((PeriodicC1.const T) ⁻¹' Metric.ball (0 : PeriodicC1 T) R) 0 ≠ 0 := by
    rw [hpre, ← Dynamics.brouwerDegree_real_eq_brouwerDegree1D,
      Dynamics.brouwerDegree_Ioo_eq_intervalBrouwerDegree (f := L)
        hL_cont.continuousOn (left_ne_zero_of_mul hsign.ne) (right_ne_zero_of_mul hsign.ne)]
    rcases mul_neg_iff.mp hsign with ⟨hpos1, hneg2⟩ | ⟨hneg1, hpos2⟩
    · rw [Dynamics.intervalBrouwerDegree_eq_neg_one_of_gt_of_lt (f := L) (by linarith) hpos1 hneg2]
      decide
    · rw [Dynamics.intervalBrouwerDegree_eq_one_of_lt_of_lt (f := L) (by linarith) hneg1 hpos2]
      decide
  obtain ⟨u, hu_cl, hsol⟩ := exists_periodicPLaplacianSol_of_brouwerDegree_ne_zero
    hT hp_cont hp hp_per hℓ Metric.isOpen_ball Metric.isBounded_ball hH₁ hH₂ hH₃
  exact ⟨u, Metric.closure_ball_subset_closedBall hu_cl, hsol⟩
end Continuation

/-! ### Part 5: Concrete Non-Vacuity Witnesses -/

section Witnesses
/-- Concrete witness for `PaperLib.ODE.vplShift`: on $[0, 1]$ with $p(t) = 2$, the shift of the
constant function $w(t) = 3$ equals $3$. -/
private theorem vplShift_const_witness :
    vplShift 1 (fun _ ↦ (2 : ℝ)) (fun _ ↦ (3 : ℝ)) = 3 :=
  vplShift_const zero_lt_one continuousOn_const fun _ _ ↦ by norm_num

/-- Concrete solution witness: $u = 0 \in C_1^1$ is a $1$-periodic solution of
$(\phi_2(u'(t)))' = 0$. -/
theorem exists_periodicPLaplacianSol_trivial_zero :
    IsPeriodicPLaplacianSol 1 (fun _ ↦ (2 : ℝ)) (fun _ _ _ ↦ (0 : ℝ)) 0 := by
  rw [isPeriodicPLaplacianSol_iff_integral zero_lt_one
    (isCaratheodoryOn_of_continuousOn continuousOn_const) 0]
  intro t ht; rw [PeriodicC1.derivVal_of_mem_Icc _ zero_le_one ht,
    PeriodicC1.derivVal_of_mem_Icc _ zero_le_one (left_mem_Icc.mpr zero_le_one)]
  simp

/-- Concrete witness for `PaperLib.ODE.exists_periodicPLaplacianSol_ball_of_sign_change`: on
$\overline{B}(0, 1) \subset C_1^1$, the $1$-periodic linear equation $u'' = u$ admits a solution. -/
private theorem exists_periodicPLaplacianSol_linear_ball_witness :
    ∃ u ∈ Metric.closedBall (0 : PeriodicC1 1) 1,
      IsPeriodicPLaplacianSol 1 (fun _ ↦ (2 : ℝ)) (fun _ x _ ↦ x) u := by
  have hℓ : IsCaratheodoryOn 1 (fun _ x _ ↦ x) :=
    isCaratheodoryOn_of_continuousOn (continuous_fst.comp continuous_snd).continuousOn
  refine exists_periodicPLaplacianSol_ball_of_sign_change zero_lt_one
    continuousOn_const (fun _ _ ↦ by norm_num) rfl hℓ zero_lt_one ?_ ?_
  · intro lam hlam u hu_fr hsol
    have hvol := (isPeriodicPLaplacianSol_iff_integral zero_lt_one (hℓ.const_mul lam) u).mp hsol
    have hu_deriv_eq : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        u.derivVal zero_le_one t = u.derivVal zero_le_one 0 +
          ∫ s in (0 : ℝ)..t, lam * u.val zero_le_one s := fun t ht ↦ by
      simpa [phiPower_two] using hvol t ht
    have hgv_cont : Continuous (fun s : ℝ ↦ lam * u.val zero_le_one s) :=
      continuous_const.mul (u.continuous_val zero_le_one)
    have hdu_hasDeriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        HasDerivAt (u.derivVal zero_le_one) (lam * u.val zero_le_one t) t := fun t ht ↦ by
      refine ((intervalIntegral.integral_hasDerivAt_right (hgv_cont.intervalIntegrable 0 t)
        (hgv_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hgv_cont.continuousAt).const_add
        (u.derivVal zero_le_one 0)).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with r hr
      exact hu_deriv_eq r (Ioo_subset_Icc_self hr)
    let E_int : ℝ → ℝ := fun t ↦ u.derivVal zero_le_one t * u.derivVal zero_le_one t +
        lam * (u.val zero_le_one t * u.val zero_le_one t)
    have hE_cont : Continuous E_int :=
      ((u.continuous_derivVal zero_le_one).mul (u.continuous_derivVal zero_le_one)).add
        (continuous_const.mul ((u.continuous_val zero_le_one).mul (u.continuous_val zero_le_one)))
    have hE_nonneg : ∀ t : ℝ, 0 ≤ E_int t := fun t ↦
      add_nonneg (mul_self_nonneg _) (mul_nonneg hlam.1.le (mul_self_nonneg _))
    have hE_int_zero : ∫ t in (0 : ℝ)..1, E_int t = 0 := by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
        (f := fun t ↦ u.val zero_le_one t * u.derivVal zero_le_one t) (f' := E_int) zero_le_one
        ((u.continuous_val zero_le_one).mul (u.continuous_derivVal zero_le_one)).continuousOn
        (fun t ht ↦ by
          convert (u.hasDerivAt_val zero_lt_one ht).fun_mul (hdu_hasDeriv t ht) using 1
          dsimp [E_int]; ring) (hE_cont.intervalIntegrable 0 1)
      rwa [u.val_zero_eq_val_T zero_le_one, u.derivVal_zero_eq_derivVal_T zero_le_one, sub_self]
        at hftc
    rw [intervalIntegral.integral_of_le zero_le_one] at hE_int_zero
    have hE0_null : volume (Set.Ioc (0 : ℝ) 1 ∩ {s | E_int s ≠ 0}) = 0 := by
      rw [inter_comm, ← Measure.restrict_apply' measurableSet_Ioc]
      exact ae_iff.mp ((MeasureTheory.integral_eq_zero_iff_of_nonneg
        hE_nonneg hE_cont.integrableOn_Ioc).mp hE_int_zero)
    have hE0 : ∀ t ∈ Set.Icc (0 : ℝ) 1, E_int t = 0 := fun t ht ↦ by
      by_contra hne
      obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hE_cont.continuousAt (E_int t)
        (lt_of_le_of_ne (hE_nonneg t) (Ne.symm hne))
      have hlt_ioo : max 0 (t - δ / 2) < min 1 (t + δ / 2) := by
        simp only [lt_min_iff, max_lt_iff]
        exact ⟨⟨zero_lt_one, by linarith [ht.2]⟩, ⟨by linarith [ht.1], by linarith⟩⟩
      have hsub_vol : volume (Set.Ioc (0 : ℝ) 1 ∩ Metric.ball t δ) = 0 :=
        measure_mono_null (fun s hs ↦ And.intro hs.1 fun hs0 ↦ by
          have hd := hball hs.2; rw [Real.dist_eq, abs_lt, hs0] at hd; linarith) hE0_null
      have hsub_ioo : Set.Ioo (max 0 (t - δ / 2)) (min 1 (t + δ / 2)) ⊆
          Set.Ioc (0 : ℝ) 1 ∩ Metric.ball t δ := fun s hs ↦ by
        simp only [mem_Ioo, lt_min_iff, max_lt_iff] at hs; exact ⟨⟨hs.1.1, hs.2.1.le⟩, by
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩⟩
      exact (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hlt_ioo) :
        0 < volume (Set.Ioo (max 0 (t - δ / 2)) (min 1 (t + δ / 2)))).ne'
        (measure_mono_null hsub_ioo hsub_vol)
    have hu_zero : u = 0 := by
      ext ⟨t, ht⟩
      · have h0 := hE0 t ht; dsimp [E_int] at h0
        rw [← PeriodicC1.val_of_mem_Icc u zero_le_one ht, PeriodicC1.toFun_zero,
          zero_apply]
        exact sq_eq_zero_iff.mp (by
          nlinarith [hlam.1, sq_nonneg (u.derivVal zero_le_one t), sq_nonneg (u.val zero_le_one t)])
      · have h0 := hE0 t ht; dsimp [E_int] at h0
        rw [← PeriodicC1.derivVal_of_mem_Icc u zero_le_one ht, PeriodicC1.derivFun_zero,
          zero_apply]
        nlinarith [hlam.1, sq_nonneg (u.derivVal zero_le_one t), sq_nonneg (u.val zero_le_one t)]
    have hnot : u ∉ Metric.ball (0 : PeriodicC1 1) 1 := by
      have hn := hu_fr.2; rwa [Metric.isOpen_ball.interior_eq] at hn
    rw [hu_zero] at hnot; exact hnot (Metric.mem_ball_self zero_lt_one)
  · simp [intervalMean_const one_ne_zero]
end Witnesses
end PaperLib.ODE
