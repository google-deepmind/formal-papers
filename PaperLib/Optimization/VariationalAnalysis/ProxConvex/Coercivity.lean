/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.VariationalAnalysis.ProxConvex.Basic

import PaperLib.Optimization.VariationalAnalysis.InfimalConvolution
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import TauCeti.Analysis.GradientFlow.MoreauYosida.Existence

/-!
# Strong Quasiconvexity Coercivity, Uniqueness, and Proximal Existence

This module establishes the foundational existence and coercivity theorems bridging strong
quasiconvexity, `2`-supercoercivity, `2`-weak coercivity, and constrained Moreau–Yosida
resolvents `PaperLib.VariationalAnalysis.proxSetOn`:

1. **Strong quasiconvexity implies `2`-supercoercivity**:
   - In any real normed space, if `h : E → EReal` is `γ`-strongly quasiconvex (`γ > 0`) on a
     convex set `K` with `K ∩ dom h` nonempty, never takes `⊥` on `K`, and is bounded below on
     every closed-ball slice `K ∩ closedBall x₀ r`, then `h` is `2`-supercoercive on `K`.
   - In a proper real normed space (`[ProperSpace E]`), lower semicontinuity on closed convex `K`
     automatically supplies local boundedness below, yielding `2`-supercoercivity and existence and
     uniqueness of the global minimizer of `h` on `K`.
2. **Existence of constrained proximal points under `2`-weak coercivity**:
   - In a proper real normed space, if `K` is closed, `h` is lower semicontinuous on `K`,
     `∀ y, h y ≠ ⊥`, `K ∩ dom h` is nonempty, and `h` is `2`-weakly coercive on `K`, then
     `proxSetOn h K β z` is nonempty for every `β > 0` and `z : E`.
3. **Concrete witnesses**: on `ℝ`, `x ↦ x ^ 2` is strongly quasiconvex, `2`-supercoercive, and
   uniquely minimized, whereas `x ↦ -x ^ 2` fails `2`-weak coercivity and has empty `proxSetOn`.

## Main results

- `PaperLib.VariationalAnalysis.IsStronglyQuasiconvexERealOn.isTwoSupercoerciveOn_of_bddBelow`
- `PaperLib.VariationalAnalysis.IsStronglyQuasiconvexERealOn.isTwoSupercoerciveOn`
- `PaperLib.VariationalAnalysis.IsStronglyQuasiconvexERealOn.existsUnique_isMinOn`
- `PaperLib.VariationalAnalysis.IsTwoWeaklyCoerciveOn.nonempty_proxSetOn`
- `PaperLib.VariationalAnalysis.sq_isStronglyQuasiconvexERealOn_and_existsUnique_isMinOn`
- `PaperLib.VariationalAnalysis.neg_sq_not_isTwoWeaklyCoercive_and_proxSetOn_empty`

## References

- Felipe Lara, *On Strongly Quasiconvex Functions: Existence Results and Proximal Point
  Algorithms*, J. Optim. Theory Appl. 192 (2022), 891–911, doi:10.1007/s10957-021-01996-8.
- Constantin Zălinescu, *Convex Analysis in General Vector Spaces*, World Scientific, 2002,
  doi:10.1142/5021.
- R. Tyrrell Rockafellar and Roger J.-B. Wets, *Variational Analysis*, Grundlehren der
  mathematischen Wissenschaften, Springer, 1998, doi:10.1007/978-3-642-02431-3.
* José de Brito, Felipe Lara, Tran Van Thang, *Splitting Proximal Point Algorithms for the Sum
  of Prox-Convex Functions*, arXiv:2601.06970 (2026) (source licensed under CC0 1.0).
-/

public section

open Bornology Filter Function Metric Set Topology VariationalAnalysis
open scoped ENNReal NNReal

namespace PaperLib.VariationalAnalysis

section CompactLSC

private lemma exists_coe_le_on_compact_lsc {E : Type*} [TopologicalSpace E]
    {S : Set E} (hScomp : IsCompact S) {φ : E → EReal}
    (hbot : ∀ x ∈ S, φ x ≠ ⊥) (hφ_lsc : LowerSemicontinuousOn φ S) :
    ∃ m : ℝ, ∀ x ∈ S, (m : EReal) ≤ φ x := by
  by_cases hSne : S.Nonempty
  · obtain ⟨x₀, hx₀S, hmin⟩ := hφ_lsc.exists_isMinOn hSne hScomp
    cases hx : φ x₀ with
    | bot => exact absurd hx (hbot x₀ hx₀S)
    | coe r => exact ⟨r, fun x hxS ↦ hx ▸ isMinOn_iff.mp hmin x hxS⟩
    | top => exact ⟨0, fun x hxS ↦ (le_top.trans_eq hx.symm).trans (isMinOn_iff.mp hmin x hxS)⟩
  · exact ⟨0, fun x hxS ↦ False.elim (hSne ⟨x, hxS⟩)⟩

private lemma lowerSemicontinuousOn_add_charIndicator {E : Type*} [TopologicalSpace E]
    {K : Set E} (hK : IsClosed K) {h : E → EReal}
    (hbot : ∀ y, h y ≠ ⊥) (hlsc : LowerSemicontinuousOn h K) :
    LowerSemicontinuous (fun y ↦ h y + charIndicator K y) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro a
  rcases eq_or_ne a ⊤ with rfl | ha_top
  · convert isClosed_univ using 1; ext y; simp
  · have hpre : (fun y ↦ h y + charIndicator K y) ⁻¹' Iic a = K ∩ h ⁻¹' Iic a := by
      ext y
      by_cases hyK : y ∈ K
      · simp [hyK]
      · simp only [mem_preimage, mem_Iic, charIndicator_of_notMem hyK,
          EReal.add_top_of_ne_bot (hbot y), top_le_iff, mem_inter_iff, hyK, false_and, iff_false]
        exact ha_top
    rw [hpre]
    obtain ⟨v, hv_closed, hv_eq⟩ := lowerSemicontinuousOn_iff_preimage_Iic.mp hlsc a
    exact hv_eq ▸ hK.inter hv_closed

end CompactLSC

section LaraTheorem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma lt_of_sq_norm_sub_gt {γ : ℝ} {h : E → EReal} {K : Set E} {x₀ : E} {m₁ R₀ : ℝ}
    (hγ : 0 < γ) (hbot : ∀ y ∈ K, h y ≠ ⊥) (hx₀K : x₀ ∈ K) (hx₀t : h x₀ ≠ ⊤)
    (hh : IsStronglyQuasiconvexERealOn γ h K)
    (hm₁ : ∀ y ∈ K, dist y x₀ ≤ 1 → (m₁ : EReal) ≤ h y)
    (hR₀_two : 2 ≤ R₀) (hR₀_gap : (4 / γ) * ((h x₀).toReal - m₁) + 1 ≤ R₀)
    {z : E} (hzK : z ∈ K) (hzt : h z ≠ ⊤) (hzR : R₀ < ‖z - x₀‖) :
    h x₀ < h z := by
  have hKconv : Convex ℝ {y ∈ K | h y ≠ ⊤} := (isStronglyQuasiconvexERealOn_iff.mp hh).2.1
  have hnorm_pos : 0 < ‖z - x₀‖ := lt_of_lt_of_le (by linarith) hzR.le
  set t : ℝ := ‖z - x₀‖⁻¹
  have ht0 : 0 ≤ t := inv_nonneg.mpr hnorm_pos.le
  have ht_half : t < 1 / 2 := by
    rw [inv_lt_comm₀ hnorm_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith
  have ht1 : t ≤ 1 := ht_half.le.trans (by norm_num)
  set y : E := t • z + (1 - t) • x₀
  have hy_mem : y ∈ {w ∈ K | h w ≠ ⊤} :=
    hKconv ⟨hzK, hzt⟩ ⟨hx₀K, hx₀t⟩ ht0 (sub_nonneg.mpr ht1) (add_sub_cancel t 1)
  have hy_dist : dist y x₀ ≤ 1 := by
    have hsub : y - x₀ = t • (z - x₀) := by dsimp only [y]; module
    rw [dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg ht0,
      inv_mul_cancel₀ hnorm_pos.ne']
  have hy_lb : (m₁ : EReal) ≤ h y := hm₁ y hy_mem.1 hy_dist
  have hsq : h y ≤ max (h z) (h x₀) - ((t * (1 - t) * (γ / 2) * ‖x₀ - z‖ ^ 2 : ℝ) : EReal) :=
    (isStronglyQuasiconvexERealOn_iff.mp hh).2.2 hx₀K hzK hx₀t hzt ht0 ht1
  have hdrop : (γ / 4) * ‖z - x₀‖ ≤ t * (1 - t) * (γ / 2) * ‖x₀ - z‖ ^ 2 := by
    have h1t : (1 / 2 : ℝ) ≤ 1 - t := by linarith
    have hnorm_eq : ‖x₀ - z‖ = ‖z - x₀‖ := norm_sub_rev x₀ z
    have hcancel : t * ‖z - x₀‖ = 1 := inv_mul_cancel₀ hnorm_pos.ne'
    calc (γ / 4) * ‖z - x₀‖ = (1 / 2) * (γ / 2) * (t * ‖z - x₀‖) * ‖z - x₀‖ := by
          rw [hcancel]; ring
      _ ≤ (1 - t) * (γ / 2) * (t * ‖z - x₀‖) * ‖z - x₀‖ := by
          gcongr
      _ = t * (1 - t) * (γ / 2) * ‖x₀ - z‖ ^ 2 := by rw [hnorm_eq]; ring
  by_contra hle
  have hmax : max (h z) (h x₀) = h x₀ := max_eq_right (not_lt.mp hle)
  rw [hmax] at hsq
  have hle_drop : h y ≤ ((h x₀).toReal - (γ / 4) * ‖z - x₀‖ : ℝ) := by
    refine hsq.trans ?_
    conv_lhs => rw [← EReal.coe_toReal hx₀t (hbot x₀ hx₀K)]
    rw [← EReal.coe_sub, EReal.coe_le_coe_iff]
    linarith
  have hm₁_le : m₁ ≤ (h x₀).toReal - (γ / 4) * ‖z - x₀‖ :=
    EReal.coe_le_coe_iff.mp (hy_lb.trans hle_drop)
  have hdiv : ‖z - x₀‖ ≤ (4 / γ) * ((h x₀).toReal - m₁) := by
    have hmul : (γ / 4) * ‖z - x₀‖ ≤ (h x₀).toReal - m₁ := by linarith
    have h4 : 0 < γ / 4 := by positivity
    calc ‖z - x₀‖ ≤ ((h x₀).toReal - m₁) / (γ / 4) := (le_div_iff₀' h4).mpr hmul
      _ = (4 / γ) * ((h x₀).toReal - m₁) := by ring
  linarith

private lemma quadratic_growth_beyond_radius {γ : ℝ} {h : E → EReal} {K : Set E} {x₀ : E}
    {m₁ mR R₀ : ℝ} (hγ : 0 < γ) (hbot : ∀ y ∈ K, h y ≠ ⊥) (hx₀K : x₀ ∈ K) (hx₀t : h x₀ ≠ ⊤)
    (hh : IsStronglyQuasiconvexERealOn γ h K)
    (hm₁ : ∀ y ∈ K, dist y x₀ ≤ 1 → (m₁ : EReal) ≤ h y)
    (hmR : ∀ y ∈ K, dist y x₀ ≤ R₀ → (mR : EReal) ≤ h y)
    (hR₀_two : 2 ≤ R₀) (hR₀_gap : (4 / γ) * ((h x₀).toReal - m₁) + 1 ≤ R₀) :
    ∀ k : ℕ, ∀ z ∈ K, h z ≠ ⊤ → ‖z - x₀‖ ≤ (2 : ℝ) ^ k * R₀ →
      ((mR + (γ / 8) * (‖z - x₀‖ ^ 2 - R₀ ^ 2) : ℝ) : EReal) ≤ h z := by
  intro k
  induction k with
  | zero =>
    intro z hzK hzt hnorm
    rw [pow_zero, one_mul] at hnorm
    have hsub : mR + (γ / 8) * (‖z - x₀‖ ^ 2 - R₀ ^ 2) ≤ mR := by
      have hsq : ‖z - x₀‖ ^ 2 ≤ R₀ ^ 2 := by nlinarith [norm_nonneg (z - x₀)]
      nlinarith [sq_nonneg R₀]
    exact (EReal.coe_le_coe_iff.mpr hsub).trans (hmR z hzK (by simpa [dist_eq_norm] using hnorm))
  | succ k ih =>
    intro z hzK hzt hnorm
    rcases le_or_gt ‖z - x₀‖ R₀ with hz_le | hz_gt
    · have hsub : mR + (γ / 8) * (‖z - x₀‖ ^ 2 - R₀ ^ 2) ≤ mR := by
        have hsq : ‖z - x₀‖ ^ 2 ≤ R₀ ^ 2 := by nlinarith [norm_nonneg (z - x₀)]
        nlinarith [sq_nonneg R₀]
      exact (EReal.coe_le_coe_iff.mpr hsub).trans (hmR z hzK (by simpa [dist_eq_norm] using hz_le))
    · have hlt : h x₀ < h z :=
        lt_of_sq_norm_sub_gt hγ hbot hx₀K hx₀t hh hm₁ hR₀_two hR₀_gap hzK hzt hz_gt
      set w : E := ((1 / 2 : ℝ)) • z + ((1 / 2 : ℝ)) • x₀
      have hw_mem : w ∈ {y ∈ K | h y ≠ ⊤} :=
        (isStronglyQuasiconvexERealOn_iff.mp hh).2.1 ⟨hzK, hzt⟩ ⟨hx₀K, hx₀t⟩ (by norm_num)
          (by norm_num) (by norm_num)
      have hw_sub : w - x₀ = (1 / 2 : ℝ) • (z - x₀) := by dsimp only [w]; module
      have hw_norm : ‖w - x₀‖ = (1 / 2 : ℝ) * ‖z - x₀‖ := by
        rw [hw_sub, norm_smul, Real.norm_of_nonneg (by norm_num)]
      have hw_bound : ‖w - x₀‖ ≤ (2 : ℝ) ^ k * R₀ := by
        rw [hw_norm, pow_succ'] at *
        linarith
      have hw_ih := ih w hw_mem.1 hw_mem.2 hw_bound
      have hsq := (isStronglyQuasiconvexERealOn_iff.mp hh).2.2 hx₀K hzK hx₀t hzt (t := (1 / 2 : ℝ))
        (by norm_num) (by norm_num)
      rw [max_eq_left hlt.le, show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num] at hsq
      have hcoef : (1 / 2 : ℝ) * (1 / 2 : ℝ) * (γ / 2) * ‖x₀ - z‖ ^ 2 =
          (γ / 8) * ‖z - x₀‖ ^ 2 := by
        rw [norm_sub_rev x₀ z]; ring
      change h w ≤ _ at hsq
      rw [← EReal.coe_toReal hzt (hbot z hzK), ← EReal.coe_toReal hw_mem.2 (hbot w hw_mem.1),
        ← EReal.coe_sub, EReal.coe_le_coe_iff] at hsq
      rw [← EReal.coe_toReal hw_mem.2 (hbot w hw_mem.1), EReal.coe_le_coe_iff] at hw_ih
      rw [← EReal.coe_toReal hzt (hbot z hzK), EReal.coe_le_coe_iff]
      rw [hcoef] at hsq
      have hw_sq : ‖w - x₀‖ ^ 2 = (1 / 4 : ℝ) * ‖z - x₀‖ ^ 2 := by rw [hw_norm]; ring
      nlinarith [sq_nonneg R₀]

/-- **Strong quasiconvexity implies `2`-supercoercivity (general normed space form)**: if `h` is
`γ`-strongly quasiconvex on a set `K` (`γ > 0`) with `K ∩ dom h` nonempty, avoids `⊥` on `K`, and
is bounded below on every closed-ball slice `K ∩ closedBall x₀ r`, then `h` is `2`-supercoercive on
`K`. -/
theorem IsStronglyQuasiconvexERealOn.isTwoSupercoerciveOn_of_bddBelow
    {γ : ℝ} {h : E → EReal} {K : Set E} (hγ : 0 < γ)
    (hh : IsStronglyQuasiconvexERealOn γ h K)
    (hbot : ∀ y ∈ K, h y ≠ ⊥) (hdom : ∃ x₀ ∈ K, h x₀ ≠ ⊤)
    (hbdd : ∀ x₀ ∈ K, ∀ r : ℝ, ∃ m : ℝ, ∀ y ∈ K, dist y x₀ ≤ r → (m : EReal) ≤ h y) :
    IsTwoSupercoerciveOn h K := by
  obtain ⟨x₀, hx₀K, hx₀t⟩ := hdom
  obtain ⟨m₁, hm₁⟩ := hbdd x₀ hx₀K 1
  set R₀ : ℝ := max 2 ((4 / γ) * ((h x₀).toReal - m₁) + 1)
  have hR₀_two : 2 ≤ R₀ := le_max_left _ _
  have hR₀_gap : (4 / γ) * ((h x₀).toReal - m₁) + 1 ≤ R₀ := le_max_right _ _
  have hR₀_pos : 0 < R₀ := by linarith
  obtain ⟨mR, hmR⟩ := hbdd x₀ hx₀K R₀
  have hgrowth : ∀ z ∈ K, ((mR + (γ / 8) * (‖z - x₀‖ ^ 2 - R₀ ^ 2) : ℝ) : EReal) ≤ h z := by
    intro z hzK
    by_cases hzt : h z = ⊤
    · rw [hzt]; exact le_top
    · obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (‖z - x₀‖ / R₀) one_lt_two
      have hzk : ‖z - x₀‖ ≤ (2 : ℝ) ^ k * R₀ := (div_le_iff₀ hR₀_pos).mp hk.le
      exact quadratic_growth_beyond_radius hγ hbot hx₀K hx₀t hh hm₁ hmR hR₀_two hR₀_gap k z hzK
        hzt hzk
  refine isTwoSupercoerciveOn_iff_exists_radius.mpr ?_
  set c : ℝ := γ / 64
  have hc : 0 < c := by positivity
  set M : ℝ := max (4 * ‖x₀‖) (Real.sqrt (max 0 ((γ / 8) * R₀ ^ 2 - mR) / (γ / 64)) + 1)
  refine ⟨c, hc, M, fun z hzK hzM ↦ ?_⟩
  have h4x₀ : 4 * ‖x₀‖ < ‖z‖ := (le_max_left _ _).trans_lt hzM
  have hhalf : (1 / 2 : ℝ) * ‖z‖ ≤ ‖z - x₀‖ := by
    have htri : ‖z‖ - ‖x₀‖ ≤ ‖z - x₀‖ := norm_sub_norm_le z x₀
    linarith [norm_nonneg z]
  have hz_sq_half : (1 / 4 : ℝ) * ‖z‖ ^ 2 ≤ ‖z - x₀‖ ^ 2 := by
    nlinarith [norm_nonneg z, norm_nonneg (z - x₀)]
  have hM2 : Real.sqrt (max 0 ((γ / 8) * R₀ ^ 2 - mR) / (γ / 64)) < ‖z‖ := by
    have hM_right : Real.sqrt (max 0 ((γ / 8) * R₀ ^ 2 - mR) / (γ / 64)) + 1 ≤ M :=
      le_max_right _ _
    linarith
  have hC_le : max 0 ((γ / 8) * R₀ ^ 2 - mR) ≤ (γ / 64) * ‖z‖ ^ 2 := by
    have hsq_sqrt : max 0 ((γ / 8) * R₀ ^ 2 - mR) / (γ / 64) ≤ ‖z‖ ^ 2 := by
      have h0 : 0 ≤ max 0 ((γ / 8) * R₀ ^ 2 - mR) / (γ / 64) := by positivity
      calc max 0 ((γ / 8) * R₀ ^ 2 - mR) / (γ / 64)
          = (Real.sqrt (max 0 ((γ / 8) * R₀ ^ 2 - mR) / (γ / 64))) ^ 2 :=
            (Real.sq_sqrt h0).symm
        _ ≤ ‖z‖ ^ 2 := by
            nlinarith [Real.sqrt_nonneg (max 0 ((γ / 8) * R₀ ^ 2 - mR) / (γ / 64))]
    exact (div_le_iff₀' (by positivity : 0 < γ / 64)).mp hsq_sqrt
  have hreal : c * ‖z‖ ^ 2 ≤ mR + (γ / 8) * (‖z - x₀‖ ^ 2 - R₀ ^ 2) := by
    have h1 : (γ / 8) * ((1 / 4 : ℝ) * ‖z‖ ^ 2) ≤ (γ / 8) * ‖z - x₀‖ ^ 2 := by gcongr
    have h2 : (γ / 8) * R₀ ^ 2 - mR ≤ (γ / 64) * ‖z‖ ^ 2 :=
      (le_max_right 0 ((γ / 8) * R₀ ^ 2 - mR)).trans hC_le
    dsimp only [c]
    linarith
  exact (EReal.coe_le_coe_iff.mpr hreal).trans (hgrowth z hzK)

/-- **Strong quasiconvexity implies `2`-supercoercivity (`ProperSpace` form)**: on a proper real
normed space, every lower semicontinuous `γ`-strongly quasiconvex functional (`γ > 0`) on a closed
set `K` with `K ∩ dom h` nonempty and `h ≠ ⊥` on `K` is `2`-supercoercive on `K`. -/
theorem IsStronglyQuasiconvexERealOn.isTwoSupercoerciveOn [ProperSpace E]
    {γ : ℝ} {h : E → EReal} {K : Set E} (hγ : 0 < γ)
    (hK : IsClosed K) (hlsc : LowerSemicontinuousOn h K)
    (hh : IsStronglyQuasiconvexERealOn γ h K)
    (hbot : ∀ y ∈ K, h y ≠ ⊥) (hdom : ∃ x₀ ∈ K, h x₀ ≠ ⊤) :
    IsTwoSupercoerciveOn h K := by
  refine hh.isTwoSupercoerciveOn_of_bddBelow hγ hbot hdom fun x₀ _ r ↦ ?_
  have hcomp : IsCompact (K ∩ Metric.closedBall x₀ r) :=
    (isCompact_closedBall x₀ r).inter_left hK
  obtain ⟨m, hm⟩ := exists_coe_le_on_compact_lsc hcomp
    (fun y hy ↦ hbot y hy.1) (hlsc.mono Set.inter_subset_left)
  exact ⟨m, fun y hyK hyr ↦ hm y ⟨hyK, hyr⟩⟩

/-- **Existence and uniqueness of global minimizers for strongly quasiconvex functions**: on a
proper real normed space, if `K` is closed, `h` is lower semicontinuous on `K`, `h ≠ ⊥` on `K`,
`K ∩ dom h` is nonempty, and `h` is `γ`-strongly quasiconvex on `K` (`γ > 0`), then `h` attains
a unique global minimum on `K`. -/
theorem IsStronglyQuasiconvexERealOn.existsUnique_isMinOn [ProperSpace E]
    {γ : ℝ} {h : E → EReal} {K : Set E} (hγ : 0 < γ)
    (hK : IsClosed K) (hlsc : LowerSemicontinuousOn h K)
    (hh : IsStronglyQuasiconvexERealOn γ h K)
    (hbot : ∀ y ∈ K, h y ≠ ⊥) (hdom : ∃ x₀ ∈ K, h x₀ ≠ ⊤) :
    ∃! x_star : E, x_star ∈ K ∧ IsMinOn h K x_star := by
  obtain ⟨x₀, hx₀K, hx₀t⟩ := hdom
  have hsc : IsTwoSupercoerciveOn h K :=
    hh.isTwoSupercoerciveOn hγ hK hlsc hbot ⟨x₀, hx₀K, hx₀t⟩
  have hnc : TauCeti.IsNormCoerciveOn h K := hsc.isNormCoerciveOn
  set S : Set E := {y ∈ K | h y ≤ h x₀}
  have hSne : S.Nonempty := ⟨x₀, hx₀K, le_rfl⟩
  have hSclosed : IsClosed S := by
    obtain ⟨v, hv_closed, hv_eq⟩ := lowerSemicontinuousOn_iff_preimage_Iic.mp hlsc (h x₀)
    change IsClosed (K ∩ h ⁻¹' Iic (h x₀))
    exact hv_eq ▸ hK.inter hv_closed
  have hSbdd : Bornology.IsBounded S := by
    have heq : S = {x ∈ K | h x ≤ ((h x₀).toReal : EReal)} := by
      rw [EReal.coe_toReal hx₀t (hbot x₀ hx₀K)]
    rw [heq]
    exact (TauCeti.isNormCoerciveOn_iff.mp hnc) (h x₀).toReal
  have hScomp : IsCompact S := isCompact_of_isClosed_isBounded hSclosed hSbdd
  have hSK : S ⊆ K := fun _ hy ↦ hy.1
  obtain ⟨x_star, hx_starS, hminS⟩ :=
    (hlsc.mono hSK).exists_isMinOn hSne hScomp
  have hminK : IsMinOn h K x_star := isMinOn_iff.mpr fun y hyK ↦ by
    by_cases hy : h y ≤ h x₀
    · exact isMinOn_iff.mp hminS y ⟨hyK, hy⟩
    · exact hx_starS.2.trans (not_le.mp hy).le
  refine ⟨x_star, ⟨hx_starS.1, hminK⟩, fun y ⟨hyK, hymin⟩ ↦ ?_⟩
  by_contra hyx
  have hxt : h x_star ≠ ⊤ := ne_top_of_le_ne_top hx₀t (isMinOn_iff.mp hminK x₀ hx₀K)
  have hyt : h y ≠ ⊤ := ne_top_of_le_ne_top hx₀t (isMinOn_iff.mp hymin x₀ hx₀K)
  have hmid_mem : (1 / 2 : ℝ) • y + (1 - 1 / 2 : ℝ) • x_star ∈ {w ∈ K | h w ≠ ⊤} :=
    (isStronglyQuasiconvexERealOn_iff.mp hh).2.1 ⟨hyK, hyt⟩ ⟨hx_starS.1, hxt⟩ (by norm_num)
      (by norm_num) (by norm_num)
  have hmid :=
    (isStronglyQuasiconvexERealOn_iff.mp hh).2.2 hx_starS.1 hyK hxt hyt (t := (1 / 2 : ℝ))
      (by norm_num) (by norm_num)
  have hmin_eq : h x_star = h y :=
    le_antisymm (isMinOn_iff.mp hminK y hyK) (isMinOn_iff.mp hymin x_star hx_starS.1)
  rw [hmin_eq, max_self] at hmid
  have hpos : 0 < (1 / 2 : ℝ) * (1 - 1 / 2) * (γ / 2) * ‖x_star - y‖ ^ 2 := by
    have hnorm : 0 < ‖x_star - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hyx))
    positivity
  have hle_mid : h y ≤ h ((1 / 2 : ℝ) • y + (1 - 1 / 2 : ℝ) • x_star) :=
    isMinOn_iff.mp hymin _ hmid_mem.1
  have hstrict : h y - (((1 / 2 : ℝ) * (1 - 1 / 2) * (γ / 2) * ‖x_star - y‖ ^ 2 : ℝ) : EReal) <
      h y := by
    rw [← EReal.coe_toReal hyt (hbot y hyK), ← EReal.coe_sub, EReal.coe_lt_coe_iff]
    linarith
  exact not_lt_of_ge hle_mid (hmid.trans_lt hstrict)

end LaraTheorem

section GL1Existence

variable {E : Type*} [NormedAddCommGroup E]

/-- **Existence of constrained proximal points under `2`-weak coercivity**: in a proper real normed
space, if `K` is closed, `h` is lower semicontinuous on `K`, `h ≠ ⊥` everywhere, `K ∩ dom h` is
nonempty, and `h` is `2`-weakly coercive on `K`, then `proxSetOn h K β z` is nonempty for every
`β > 0` and every `z : E`. -/
theorem IsTwoWeaklyCoerciveOn.nonempty_proxSetOn [ProperSpace E]
    {h : E → EReal} {K : Set E} (hK : IsClosed K) (hlsc : LowerSemicontinuousOn h K)
    (hbot : ∀ y, h y ≠ ⊥) (hdom : ∃ x₀ ∈ K, h x₀ ≠ ⊤)
    (hwc : IsTwoWeaklyCoerciveOn h K) {β : ℝ≥0} (hβ : 0 < β) (z : E) :
    (proxSetOn h K β z).Nonempty := by
  obtain ⟨x₀, hx₀K, _⟩ := hdom
  set φ : E → EReal := fun y ↦ h y + charIndicator K y
  have hφ_lsc : LowerSemicontinuous φ := lowerSemicontinuousOn_add_charIndicator hK hbot hlsc
  set τ₀ : ℝ≥0 := 2 * β
  have hβτ₀ : β < τ₀ := by
    change (β : ℝ) < (2 : ℝ) * β
    linarith [NNReal.coe_pos.mpr hβ]
  have hτ₀_pos : (0 : ℝ) < τ₀ := by
    change 0 < (2 : ℝ) * β
    linarith [NNReal.coe_pos.mpr hβ]
  set ε : ℝ := (4 * (τ₀ : ℝ))⁻¹
  have hε : 0 < ε := by positivity
  obtain ⟨R, hR⟩ := isTwoWeaklyCoerciveOn_iff_forall_radius.mp hwc ε hε
  set R₁ : ℝ := max 0 R
  have hcompact : IsCompact (K ∩ Metric.closedBall 0 R₁) :=
    (isCompact_closedBall 0 R₁).inter_left hK
  obtain ⟨m_ball, hm_ball⟩ := exists_coe_le_on_compact_lsc hcompact
    (fun y _ ↦ hbot y) (hlsc.mono Set.inter_subset_left)
  have hquad_lb : ∀ y ∈ K, ((-(ε * ‖y‖ ^ 2) + min m_ball 0 : ℝ) : EReal) ≤ h y := by
    intro y hyK
    rcases le_or_gt ‖y‖ R₁ with hyR | hyR
    · have h1 : ((-(ε * ‖y‖ ^ 2) + min m_ball 0 : ℝ) : EReal) ≤ (m_ball : EReal) := by
        rw [EReal.coe_le_coe_iff]
        have hεy : 0 ≤ ε * ‖y‖ ^ 2 := by positivity
        linarith [min_le_left m_ball 0]
      exact h1.trans (hm_ball y ⟨hyK, mem_closedBall_zero_iff.mpr hyR⟩)
    · have hyR' : R < ‖y‖ := lt_of_le_of_lt (le_max_right 0 R) hyR
      have hmin : ((-(ε * ‖y‖ ^ 2) + min m_ball 0 : ℝ) : EReal) ≤
          ((-(ε * ‖y‖ ^ 2) : ℝ) : EReal) := by
        rw [EReal.coe_le_coe_iff]
        linarith [min_le_right m_ball 0]
      exact hmin.trans (hR y hyK hyR')
  have hM_ne_bot : TauCeti.moreauYosida φ τ₀ x₀ ≠ ⊥ := by
    set B : ℝ := min m_ball 0 - (1 / (2 * (τ₀ : ℝ))) * ‖x₀‖ ^ 2
    have hB_le : (B : EReal) ≤ TauCeti.moreauYosida φ τ₀ x₀ := by
      refine TauCeti.le_moreauYosida_iff.mpr fun y _ ↦ ?_
      rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div (lt_trans hβ hβτ₀), dist_eq_norm]
      by_cases hyK : y ∈ K
      · simp only [φ, charIndicator_of_mem hyK, add_zero]
        have htri : (‖y‖ - ‖x₀‖) ^ 2 ≤ ‖x₀ - y‖ ^ 2 := by
          have h1 : |‖y‖ - ‖x₀‖| ≤ ‖x₀ - y‖ := by
            simpa only [norm_sub_rev] using abs_norm_sub_norm_le y x₀
          calc (‖y‖ - ‖x₀‖) ^ 2 = |‖y‖ - ‖x₀‖| ^ 2 := (sq_abs _).symm
            _ ≤ ‖x₀ - y‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
        have hyoung : 0 ≤ (‖y‖ - 2 * ‖x₀‖) ^ 2 := sq_nonneg _
        have hnorm_sq : (1 / 2 : ℝ) * ‖y‖ ^ 2 - ‖x₀‖ ^ 2 ≤ ‖x₀ - y‖ ^ 2 := by
          rw [← sq_abs (‖y‖ - ‖x₀‖)] at htri
          linarith [sq_abs (‖y‖ - ‖x₀‖)]
        have hreal : B ≤ -(ε * ‖y‖ ^ 2) + min m_ball 0 + ‖x₀ - y‖ ^ 2 / (2 * (τ₀ : ℝ)) := by
          have hdiv_le : ((1 / 2 : ℝ) * ‖y‖ ^ 2 - ‖x₀‖ ^ 2) / (2 * (τ₀ : ℝ)) ≤
              ‖x₀ - y‖ ^ 2 / (2 * (τ₀ : ℝ)) := by gcongr
          have hcalc : (-(ε * ‖y‖ ^ 2) + min m_ball 0) +
              ((1 / 2 : ℝ) * ‖y‖ ^ 2 - ‖x₀‖ ^ 2) / (2 * (τ₀ : ℝ)) = B := by
            dsimp only [ε, B]
            field_simp [hτ₀_pos.ne']
            ring
          linarith
        exact (EReal.coe_le_coe_iff.mpr hreal).trans
          ((EReal.coe_add _ _).symm ▸ add_le_add_left (hquad_lb y hyK) _)
      · simp only [φ, charIndicator_of_notMem hyK, EReal.add_top_of_ne_bot (hbot y),
          EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
        exact le_top
    exact fun hb ↦ EReal.coe_ne_bot B (le_bot_iff.mp (hB_le.trans_eq hb))
  simpa only [proxSetOn_def] using
    TauCeti.moreauYosidaResolvent_nonempty_of_lowerSemicontinuous hφ_lsc hβτ₀ hM_ne_bot

end GL1Existence

section Witnesses

/-- Concrete witness for strong quasiconvexity coercivity: on `ℝ`, `x ↦ x ^ 2` is `2`-strongly
quasiconvex, `2`-supercoercive, and attains a unique global minimum at `0`. -/
theorem sq_isStronglyQuasiconvexERealOn_and_existsUnique_isMinOn :
    IsStronglyQuasiconvexERealOn 2 (fun x : ℝ ↦ ((x ^ 2 : ℝ) : EReal)) Set.univ ∧
      IsTwoSupercoercive (fun x : ℝ ↦ ((x ^ 2 : ℝ) : EReal)) ∧
      ∃! x_star : ℝ, x_star ∈ (Set.univ : Set ℝ) ∧
        IsMinOn (fun x : ℝ ↦ ((x ^ 2 : ℝ) : EReal)) Set.univ x_star := by
  have hsc : StrongConvexOn (Set.univ : Set ℝ) 2 (fun x : ℝ ↦ x ^ 2) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul, Real.norm_eq_abs, sq_abs]
    have hid : a * x ^ 2 + b * y ^ 2 - (a * x + b * y) ^ 2 = a * b * (x - y) ^ 2 := by
      calc a * x ^ 2 + b * y ^ 2 - (a * x + b * y) ^ 2
          = (a + b) * (a * x ^ 2 + b * y ^ 2) - (a * x + b * y) ^ 2 := by rw [hab, one_mul]
        _ = a * b * (x - y) ^ 2 := by ring
    linarith [sq_nonneg (x - y)]
  have hsqc : IsStronglyQuasiconvexERealOn 2 (fun x : ℝ ↦ ((x ^ 2 : ℝ) : EReal)) Set.univ :=
    StrongConvexOn.isStronglyQuasiconvexERealOn (by norm_num) hsc
  have hlsc : LowerSemicontinuousOn (fun x : ℝ ↦ ((x ^ 2 : ℝ) : EReal)) Set.univ :=
    (continuous_coe_real_ereal.comp (continuous_pow 2)).lowerSemicontinuous.lowerSemicontinuousOn _
  refine ⟨hsqc, ?_, ?_⟩
  · rw [isTwoSupercoercive_def]
    exact hsqc.isTwoSupercoerciveOn (by norm_num) isClosed_univ hlsc
      (fun _ _ ↦ EReal.coe_ne_bot _) ⟨0, mem_univ 0, EReal.coe_ne_top _⟩
  · exact hsqc.existsUnique_isMinOn (by norm_num) isClosed_univ hlsc
      (fun _ _ ↦ EReal.coe_ne_bot _) ⟨0, mem_univ 0, EReal.coe_ne_top _⟩

/-- Sharpness witness for proximal existence under `2`-weak coercivity: on `ℝ`, `x ↦ -x ^ 2` fails
`2`-weak coercivity, and at `β = 1` its Moreau–Yosida resolvent
`proxSetOn (fun x ↦ (-x ^ 2 : EReal)) univ 1 0` is empty. -/
theorem neg_sq_not_isTwoWeaklyCoercive_and_proxSetOn_empty :
    ¬ IsTwoWeaklyCoercive (fun x : ℝ ↦ ((-x ^ 2 : ℝ) : EReal)) ∧
      proxSetOn (fun x : ℝ ↦ ((-x ^ 2 : ℝ) : EReal)) Set.univ 1 0 = ∅ := by
  constructor
  · intro hwc
    rw [isTwoWeaklyCoercive_iff] at hwc
    have hwc' : IsTwoWeaklyCoerciveOn (fun x : ℝ ↦ ((-x ^ 2 : ℝ) : EReal)) Set.univ :=
      isTwoWeaklyCoerciveOn_iff.mpr fun ε hε ↦ (hwc ε hε).mono fun x hx _ ↦ hx
    obtain ⟨R, hR⟩ := isTwoWeaklyCoerciveOn_iff_forall_radius.mp hwc' (1 / 2) (by norm_num)
    set x : ℝ := max (R + 1) 1
    have hxR : R < ‖x‖ := by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      linarith [le_max_left (R + 1) 1]
    have hle := EReal.coe_le_coe_iff.mp (hR x (mem_univ x) hxR)
    rw [Real.norm_eq_abs, sq_abs] at hle
    have hx1 : 1 ≤ x := le_max_right _ _
    nlinarith
  · ext xbar
    simp only [mem_empty_iff_false, iff_false]
    intro hxbar
    have hmin := (mem_proxSetOn_iff_isMinOn (one_pos : (0 : ℝ≥0) < 1)).mp hxbar
    set y : ℝ := |xbar| + 1
    have hle := isMinOn_iff.mp hmin y (mem_univ y)
    simp only [charIndicator_univ, Pi.zero_apply, add_zero, NNReal.coe_one, mul_one,
      dist_zero_left, Real.norm_eq_abs, sq_abs, ← EReal.coe_add, EReal.coe_le_coe_iff] at hle
    dsimp only [y] at hle
    have hsq : (|xbar| + 1) ^ 2 = xbar ^ 2 + 2 * |xbar| + 1 := by
      calc (|xbar| + 1) ^ 2 = |xbar| ^ 2 + 2 * |xbar| + 1 := by ring
        _ = xbar ^ 2 + 2 * |xbar| + 1 := by rw [sq_abs]
    rw [hsq] at hle
    linarith [abs_nonneg xbar]

end Witnesses

end PaperLib.VariationalAnalysis
