module

public import PaperLib.Probability.SingularSPDE.WholeLineSHE.Defs
public import PaperLib.Probability.SingularSPDE.WholeLineSHE.PosMartingale
public import PaperLib.Probability.SingularSPDE.WholeLineSHE.DuhamelCutoff
import PaperLib.Probability.SingularSPDE.WholeLineSHE.HeatEstimates
import PaperLib.Probability.SingularSPDE.WholeLineSHE.WalshShift
import PaperLib.Probability.SingularSPDE.WholeLineSHE.WalshCalculus
import PaperLib.Probability.SingularSPDE.WholeLineSHE.WalshFubini
import PaperLib.Probability.SingularSPDE.WholeLineSHE.WalshMoments

/-!
# Finite-Horizon Truncated Backward Heat-Kernel Duhamel Identity

This module establishes Step 1 of the positive-time weak-to-mild Duhamel argument: on any compact
subinterval $[a, t] \subseteq (0, T]$ and spatial cutoff radius $R \ge 1$, dyadic telescoping of the
martingale representation against $\Phi_R(s, y) = \chi_R(y) G_\alpha(t + \delta - s, x - y)$
converges pointwise (by Heine–Cantor) on the pathwise side and in $L^2$ with summable $O(4^{-m})$
error on the Walsh integral side, yielding the truncated Duhamel identity on $[a, t]$.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

namespace ProbabilityTheory

section Step1TruncatedDuhamel

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

private lemma sum_Ioc_grid_eval {g : ℕ → ℝ} (hmono : ∀ k, g k ≤ g (k + 1)) (f : ℕ → ℝ) :
    ∀ (n : ℕ) (s : ℝ),
      (s ∈ Ioc (g 0) (g n) → ∃ k < n, s ∈ Ioc (g k) (g (k + 1)) ∧
        (∑ j ∈ Finset.range n, if s ∈ Ioc (g j) (g (j + 1)) then f j else 0) = f k) ∧
      (s ∉ Ioc (g 0) (g n) →
        (∑ j ∈ Finset.range n, if s ∈ Ioc (g j) (g (j + 1)) then f j else 0) = 0) := by
  have hg_mono : Monotone g := monotone_nat_of_le_succ hmono
  intro n
  induction n with
  | zero =>
    intro s; refine ⟨fun hs ↦ absurd hs.1 (not_lt.mpr hs.2), fun _ ↦ by simp⟩
  | succ n ih =>
    intro s
    have h0n : g 0 ≤ g n := hg_mono (Nat.zero_le n)
    have hnn1 : g n ≤ g (n + 1) := hmono n
    refine ⟨fun hs ↦ ?_, fun hns ↦ ?_⟩
    · rw [Finset.sum_range_succ]
      by_cases hlast : s ∈ Ioc (g n) (g (n + 1))
      · have hnot : s ∉ Ioc (g 0) (g n) := fun h ↦ not_lt.mpr h.2 hlast.1
        rw [(ih s).2 hnot, zero_add, ite_eq_left hlast]
        exact ⟨n, Nat.lt_succ_self n, hlast, rfl⟩
      · have hprev : s ∈ Ioc (g 0) (g n) := by
          refine ⟨hs.1, le_of_not_gt fun hgt ↦ hlast ⟨hgt, hs.2⟩⟩
        obtain ⟨k, hkn, hk_mem, hk_eq⟩ := (ih s).1 hprev
        rw [ite_eq_right hlast, add_zero]
        exact ⟨k, Nat.lt_succ_of_lt hkn, hk_mem, hk_eq⟩
    · rw [Finset.sum_range_succ]
      have hnot1 : s ∉ Ioc (g 0) (g n) := fun h ↦ hns ⟨h.1, h.2.trans hnn1⟩
      have hnot2 : s ∉ Ioc (g n) (g (n + 1)) := fun h ↦ hns ⟨h0n.trans_lt h.1, h.2⟩
      rw [(ih s).2 hnot1, ite_eq_right hnot2, add_zero]

private lemma integral_eq_setIntegral_Icc_of_zero_outside {R : ℝ} (hR : 0 ≤ R) {f : ℝ → ℝ}
    (hf : ∀ y : ℝ, R < |y| → f y = 0) :
    ∫ y : ℝ, f y = ∫ y in Icc (-R) R, f y := by
  rw [← integral_indicator measurableSet_Icc]
  congr 1; ext y
  by_cases hy : y ∈ Icc (-R) R
  · rw [indicator_of_mem hy]
  · rw [indicator_of_notMem hy]
    refine hf y ?_
    rw [mem_Icc, not_and_or, not_le, not_le] at hy
    rcases hy with h1 | h2
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith


private lemma truncHeat_cont_supp {α δ R : ℝ} (a t x : ℝ) (hα : 0 < α) (hδ : 0 < δ) (hR : 1 ≤ R) :
    ContinuousOn (fun p : ℝ × ℝ ↦ truncHeatPhi α t δ x R p.1 p.2) (Icc a t ×ˢ univ) ∧
    ContinuousOn (fun p : ℝ × ℝ ↦ truncHeatDs α t δ x R p.1 p.2) (Icc a t ×ˢ univ) ∧
    ContinuousOn (fun p : ℝ × ℝ ↦ truncHeatDyy α t δ x R p.1 p.2) (Icc a t ×ˢ univ) ∧
    ContinuousOn (fun p : ℝ × ℝ ↦ truncHeatErr α t δ x R p.1 p.2) (Icc a t ×ˢ univ) ∧
    ∀ s y : ℝ, 2 * R < |y| →
      truncHeatPhi α t δ x R s y = 0 ∧ truncHeatDs α t δ x R s y = 0 ∧
      truncHeatDyy α t δ x R s y = 0 ∧ truncHeatErr α t δ x R s y = 0 := by
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hG_cont : ContinuousOn (fun p : ℝ × ℝ ↦ lineHeatKernel α (t + δ - p.1) (x - p.2))
      (Icc a t ×ˢ univ) := by
    have heq : EqOn (fun p : ℝ × ℝ ↦ lineHeatKernel α (t + δ - p.1) (x - p.2))
        (fun p : ℝ × ℝ ↦ (2 * Real.pi * α * (t + δ - p.1)) ^ (-(1 / 2 : ℝ)) *
          Real.exp (-((x - p.2) ^ 2) / (2 * α * (t + δ - p.1)))) (Icc a t ×ˢ univ) :=
      fun p hp ↦ lineHeatKernel_of_pos hα (by linarith [hp.1.2]) _
    refine ContinuousOn.congr (ContinuousOn.mul ?_ ?_) heq
    · refine ContinuousOn.rpow_const (by fun_prop) fun p hp ↦ Or.inl ?_
      have : 0 < t + δ - p.1 := by linarith [hp.1.2]
      positivity
    · refine Real.continuous_exp.comp_continuousOn
        (ContinuousOn.div (by fun_prop) (by fun_prop) fun p hp ↦ ?_)
      have : 0 < t + δ - p.1 := by linarith [hp.1.2]
      positivity
  have hPhi_cont : ContinuousOn (fun p : ℝ × ℝ ↦ truncHeatPhi α t δ x R p.1 p.2)
      (Icc a t ×ˢ univ) :=
    ((cutoffChi_contDiff R).continuous.comp continuous_snd).continuousOn.mul hG_cont
  have hDs_cont : ContinuousOn (fun p : ℝ × ℝ ↦ truncHeatDs α t δ x R p.1 p.2)
      (Icc a t ×ˢ univ) := by
    have heq : EqOn (fun p : ℝ × ℝ ↦ truncHeatDs α t δ x R p.1 p.2)
        (fun p : ℝ × ℝ ↦ (1 / (2 * (t + δ - p.1)) - (x - p.2) ^ 2 / (2 * α * (t + δ - p.1) ^ 2)) *
          truncHeatPhi α t δ x R p.1 p.2) (Icc a t ×ˢ univ) := by
      intro p _; dsimp only; rw [truncHeatDs_def, truncHeatPhi_def]; ring
    refine ContinuousOn.congr (ContinuousOn.mul ?_ hPhi_cont) heq
    refine ContinuousOn.sub
      (ContinuousOn.div continuousOn_const (by fun_prop) fun p hp ↦ ?_)
      (ContinuousOn.div (by fun_prop) (by fun_prop) fun p hp ↦ ?_)
    · have : 0 < t + δ - p.1 := by linarith [hp.1.2]
      positivity
    · have : 0 < t + δ - p.1 := by linarith [hp.1.2]
      positivity
  have hd1_cont : Continuous (deriv (cutoffChi R)) :=
    (cutoffChi_contDiff R).continuous_deriv (by simp)
  have hd2_cont : Continuous (deriv (deriv (cutoffChi R))) := by
    have hcd2 : ContDiff ℝ (2 : ℕ) (cutoffChi R) := (cutoffChi_contDiff R).of_le (by simp)
    have hcd1 : ContDiff ℝ (1 : ℕ) (deriv (cutoffChi R)) := (contDiff_succ_iff_deriv.mp hcd2).2.2
    exact hcd1.continuous_deriv (by simp)
  have hDyy_cont : ContinuousOn (fun p : ℝ × ℝ ↦ truncHeatDyy α t δ x R p.1 p.2)
      (Icc a t ×ˢ univ) := by
    simp_rw [truncHeatDyy_def]
    refine ContinuousOn.add (ContinuousOn.add
      ((hd2_cont.comp continuous_snd).continuousOn.mul hG_cont) ?_) ?_
    · refine ((continuous_const.mul (hd1_cont.comp continuous_snd)).continuousOn).mul
        ((ContinuousOn.div (by fun_prop) (by fun_prop) fun p hp ↦ ?_).mul hG_cont)
      have : 0 < t + δ - p.1 := by linarith [hp.1.2]
      positivity
    · refine ((cutoffChi_contDiff R).continuous.comp continuous_snd).continuousOn.mul
        ((ContinuousOn.sub
          (ContinuousOn.div (by fun_prop) (by fun_prop) fun p hp ↦ ?_)
          (ContinuousOn.div continuousOn_const (by fun_prop) fun p hp ↦ ?_)).mul hG_cont)
      · have : 0 < t + δ - p.1 := by linarith [hp.1.2]
        positivity
      · have : 0 < t + δ - p.1 := by linarith [hp.1.2]
        positivity
  have hErr_cont : ContinuousOn (fun p : ℝ × ℝ ↦ truncHeatErr α t δ x R p.1 p.2)
      (Icc a t ×ˢ univ) := by
    have heq : EqOn (fun p : ℝ × ℝ ↦ truncHeatErr α t δ x R p.1 p.2)
        (fun p : ℝ × ℝ ↦ truncHeatDs α t δ x R p.1 p.2 +
          (α / 2) * truncHeatDyy α t δ x R p.1 p.2) (Icc a t ×ˢ univ) :=
      fun p hp ↦ (truncHeat_pde hα (by linarith [hp.1.2])).symm
    exact (hDs_cont.add (continuousOn_const.mul hDyy_cont)).congr heq
  obtain ⟨Cb, _, hCb_bd⟩ := exists_cutoffChi_deriv_bound
  have hsupp_all : ∀ s y : ℝ, 2 * R < |y| →
      truncHeatPhi α t δ x R s y = 0 ∧ truncHeatDs α t δ x R s y = 0 ∧
      truncHeatDyy α t δ x R s y = 0 ∧ truncHeatErr α t δ x R s y = 0 := fun s y hy ↦ by
    have h0 := cutoffChi_eq_zero_of_abs_ge hR_pos hy.le
    have hd := (hCb_bd R hR y).2.2.2 hy
    rw [truncHeatPhi_def, truncHeatDs_def, truncHeatDyy_def, truncHeatErr_def]
    rw [h0, hd.1, hd.2]; simp
  exact ⟨hPhi_cont, hDs_cont, hDyy_cont, hErr_cont, hsupp_all⟩

private noncomputable def dyadicGrid (a t : ℝ) (m k : ℕ) : ℝ :=
  a + (k : ℝ) * (t - a) / ((2 ^ m : ℕ) : ℝ)

private lemma dyadicGrid_props {a t : ℝ} (hat : a ≤ t) :
    (∀ m, dyadicGrid a t m 0 = a) ∧
    (∀ m, dyadicGrid a t m (2 ^ m) = t) ∧
    (∀ m k, dyadicGrid a t m k ≤ dyadicGrid a t m (k + 1)) ∧
    (∀ m k, k ≤ 2 ^ m → dyadicGrid a t m k ∈ Icc a t) ∧
    (∀ m k, dyadicGrid a t m (k + 1) - dyadicGrid a t m k = (t - a) / ((2 ^ m : ℕ) : ℝ)) := by
  refine ⟨fun m ↦ by simp [dyadicGrid], fun m ↦ ?_, fun m k ↦ ?_, fun m k hk ↦ ?_, fun m k ↦ ?_⟩
  · dsimp only [dyadicGrid]; have hne : ((2 ^ m : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hne]; ring
  · dsimp only [dyadicGrid]
    have hstep : 0 ≤ (t - a) / ((2 ^ m : ℕ) : ℝ) :=
      div_nonneg (sub_nonneg.mpr hat) (by positivity)
    have hadd : a + ((k + 1 : ℕ) : ℝ) * (t - a) / ((2 ^ m : ℕ) : ℝ) =
        a + (k : ℝ) * (t - a) / ((2 ^ m : ℕ) : ℝ) + (t - a) / ((2 ^ m : ℕ) : ℝ) := by
      push_cast; ring
    linarith
  · dsimp only [dyadicGrid]
    have hk_le : (k : ℝ) ≤ ((2 ^ m : ℕ) : ℝ) := Nat.cast_le.mpr hk
    have hdiv_nn : 0 ≤ (k : ℝ) * (t - a) / ((2 ^ m : ℕ) : ℝ) :=
      div_nonneg (mul_nonneg (Nat.cast_nonneg k) (sub_nonneg.mpr hat)) (by positivity)
    have hdiv_le : (k : ℝ) * (t - a) / ((2 ^ m : ℕ) : ℝ) ≤ t - a := by
      rw [div_le_iff₀ (by positivity), mul_comm (t - a)]
      exact mul_le_mul_of_nonneg_right hk_le (sub_nonneg.mpr hat)
    exact ⟨by linarith, by linarith⟩
  · dsimp only [dyadicGrid]; push_cast; ring

private noncomputable def truncDuhamelRem {T : ℝ} (α a t δ x R : ℝ)
    (ha : 0 < a) (hat : a ≤ t) (ht : t ≤ T)
    (Z : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))) (m : ℕ) (om : Ω) : ℝ :=
  ∑ k : Fin (2 ^ m),
    ((∫ s in dyadicGrid a t m k.val..dyadicGrid a t m (k.val + 1), lineSpatialPairing
        (fun y ↦ Z om ⟨dyadicGrid a t m k.val,
          ha.trans_le ((dyadicGrid_props hat).2.2.2.1 m k.val k.isLt.le).1,
          ((dyadicGrid_props hat).2.2.2.1 m k.val k.isLt.le).2.trans ht⟩ y -
          (if hs : s ∈ Ioc (0 : ℝ) T then Z om ⟨s, hs⟩ y else 0)) (truncHeatDs α t δ x R s)) +
      (α / 2) * ∫ s in dyadicGrid a t m k.val..dyadicGrid a t m (k.val + 1), lineSpatialPairing
        (if hs : s ∈ Ioc (0 : ℝ) T then Z om ⟨s, hs⟩ else 0)
        (fun y ↦ truncHeatDyy α t δ x R (dyadicGrid a t m (k.val + 1)) y -
          truncHeatDyy α t δ x R s y))

omit mΩ in
private lemma step1_trunc_pathwise_tel {T α a t δ x R : ℝ}
    {Z : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))}
    (hα : 0 < α) (ha : 0 < a) (hat : a ≤ t) (ht : t ≤ T) (hδ : 0 < δ) (hR : 1 ≤ R)
    (m : ℕ) (om : Ω) :
    (lineSpatialPairing (Z om ⟨t, ha.trans_le hat, ht⟩) (truncHeatPhi α t δ x R t) -
      lineSpatialPairing (Z om ⟨a, ha, hat.trans ht⟩) (truncHeatPhi α t δ x R a) -
      ∫ s in a..t, lineSpatialPairing
        (if hs : s ∈ Ioc (0 : ℝ) T then Z om ⟨s, hs⟩ else 0) (truncHeatErr α t δ x R s)) =
    (∑ k : Fin (2 ^ m),
      shePosLinearMartingale α (dyadicGrid a t m k.val) Z
        (truncHeatPhi α t δ x R (dyadicGrid a t m (k.val + 1)))
        (dyadicGrid a t m (k.val + 1)) om) +
    truncDuhamelRem α a t δ x R ha hat ht Z m om := by
  let grid := dyadicGrid a t
  have hgp := dyadicGrid_props hat
  have hgrid_0 : ∀ m, grid m 0 = a := hgp.1
  have hgrid_end : ∀ m, grid m (2 ^ m) = t := hgp.2.1
  have hgrid_mono : ∀ m k, grid m k ≤ grid m (k + 1) := hgp.2.2.1
  have hgrid_mem : ∀ m k, k ≤ 2 ^ m → grid m k ∈ Icc a t := hgp.2.2.2.1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  obtain ⟨hPhi_cont, hDs_cont, hDyy_cont, hErr_cont, hsupp_all⟩ :=
    truncHeat_cont_supp a t x hα hδ hR
  let LHS : Ω → ℝ := fun om ↦
    lineSpatialPairing (Z om ⟨t, ha.trans_le hat, ht⟩) (truncHeatPhi α t δ x R t) -
    lineSpatialPairing (Z om ⟨a, ha, hat.trans ht⟩) (truncHeatPhi α t δ x R a) -
    ∫ s in a..t, lineSpatialPairing
      (if hs : s ∈ Ioc (0 : ℝ) T then Z om ⟨s, hs⟩ else 0) (truncHeatErr α t δ x R s)
  let Rem := truncDuhamelRem α a t δ x R ha hat ht Z
  change LHS om = _ + Rem m om
  have hZ_cont_box : ContinuousOn (fun p : ℝ × ℝ ↦
      (if hs : p.1 ∈ Ioc (0 : ℝ) T then (Z om ⟨p.1, hs⟩ : ℝ → ℝ) else 0) p.2)
      (Icc a t ×ˢ univ) := by
    have h1 : ContinuousOn (fun p : ℝ × ℝ ↦
        Z om ⟨max a (min t p.1), ha.trans_le (le_max_left _ _),
          max_le (hat.trans ht) ((min_le_left _ _).trans ht)⟩ p.2) (Icc a t ×ˢ univ) :=
      ((Z om).uncurry.continuous.comp ((by fun_prop : Continuous fun p : ℝ × ℝ ↦
        (⟨max a (min t p.1), ha.trans_le (le_max_left _ _),
          max_le (hat.trans ht) ((min_le_left _ _).trans ht)⟩ : Ioc (0 : ℝ) T)).prodMk
          continuous_snd)).continuousOn
    refine h1.congr fun p hp ↦ ?_
    have hmem : p.1 ∈ Ioc (0 : ℝ) T := ⟨ha.trans_le hp.1.1, hp.1.2.trans ht⟩
    dsimp only; rw [dite_eq_left hmem]
    congr 2; ext; dsimp only; rw [min_eq_right hp.1.2, max_eq_right hp.1.1]
  have hpair_cont : ∀ (F : ℝ → ℝ → ℝ), ContinuousOn (fun p : ℝ × ℝ ↦ F p.1 p.2)
      (Icc a t ×ˢ univ) → (∀ s y, 2 * R < |y| → F s y = 0) →
      ContinuousOn (fun s ↦ ∫ y, F s y) (Icc a t) := fun F hFc hF0 ↦ by
    have hcomp : IsCompact (Icc a t ×ˢ Icc (-(2 * R)) (2 * R)) := isCompact_Icc.prod isCompact_Icc
    obtain ⟨B, hB⟩ := hcomp.exists_bound_of_continuousOn
      (hFc.mono (Set.prod_mono_right (subset_univ _)))
    have heq : EqOn (fun s ↦ ∫ y, F s y) (fun s ↦ ∫ y in Icc (-(2 * R)) (2 * R), F s y)
        (Icc a t) := fun s _ ↦
      integral_eq_setIntegral_Icc_of_zero_outside (R := 2 * R) (by positivity) (hF0 s)
    refine ContinuousOn.congr (f := fun s ↦ ∫ y in Icc (-(2 * R)) (2 * R), F s y) ?_ heq
    refine continuousOn_iff_continuous_domRestrict.mpr (continuous_of_dominated
      (bound := fun _ ↦ max B 0) (fun s ↦ ?_) (fun s ↦ ?_)
      (integrableOn_const (hs := measure_Icc_lt_top.ne)) (.of_forall fun y ↦ ?_))
    · exact (hFc.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun y _ ↦ ⟨s.property, mem_univ y⟩)).aestronglyMeasurable measurableSet_Icc
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
      exact (by simpa [Real.norm_eq_abs] using hB (s.val, y) ⟨s.property, hy⟩ :
        |F s.val y| ≤ B).trans (le_max_left B 0)
    · exact continuousOn_univ.mp
        (hFc.comp (continuous_subtypeVal.prodMk continuous_const).continuousOn
          fun r _ ↦ ⟨r.property, mem_univ y⟩)
  have hErr_pair_cont : ContinuousOn (fun s ↦ lineSpatialPairing
      (if hs : s ∈ Ioc (0 : ℝ) T then Z om ⟨s, hs⟩ else 0) (truncHeatErr α t δ x R s))
      (Icc a t) :=
    hpair_cont _ (hZ_cont_box.mul hErr_cont) fun s y hy ↦ by
      rw [(hsupp_all s y hy).2.2.2, mul_zero]
  -- Sum of interval integrals of Err = integral from a to t
  have hsum_err : (∑ k : Fin (2 ^ m), ∫ s in grid m k.val..grid m (k.val + 1),
      lineSpatialPairing (if hs : s ∈ Ioc (0 : ℝ) T then Z om ⟨s, hs⟩ else 0)
        (truncHeatErr α t δ x R s)) =
      ∫ s in a..t, lineSpatialPairing
        (if hs : s ∈ Ioc (0 : ℝ) T then Z om ⟨s, hs⟩ else 0) (truncHeatErr α t δ x R s) := by
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ ∫ s in grid m k..grid m (k + 1),
      lineSpatialPairing (if hs : s ∈ Ioc (0 : ℝ) T then Z om ⟨s, hs⟩ else 0)
        (truncHeatErr α t δ x R s))]
    have h := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (a := grid m)
      (n := 2 ^ m)
      fun k hk ↦ (hErr_pair_cont.mono (by
        rw [uIcc_of_le (hgrid_mono m k)]
        exact Icc_subset_Icc
          (hgrid_mem m k hk.le).1 (hgrid_mem m (k + 1) hk).2)).intervalIntegrable
    rwa [hgrid_0 m, hgrid_end m] at h
  -- Telescoping sum of boundary pairings
  have htel_bd : (∑ k : Fin (2 ^ m),
      (lineSpatialPairing (Z om ⟨grid m (k.val + 1), ha.trans_le (hgrid_mem m (k.val + 1) k.isLt).1,
          (hgrid_mem m (k.val + 1) k.isLt).2.trans ht⟩)
          (truncHeatPhi α t δ x R (grid m (k.val + 1))) -
       lineSpatialPairing (Z om ⟨grid m k.val, ha.trans_le (hgrid_mem m k.val k.isLt.le).1,
          (hgrid_mem m k.val k.isLt.le).2.trans ht⟩) (truncHeatPhi α t δ x R (grid m k.val)))) =
      lineSpatialPairing (Z om ⟨t, ha.trans_le hat, ht⟩) (truncHeatPhi α t δ x R t) -
      lineSpatialPairing (Z om ⟨a, ha, hat.trans ht⟩) (truncHeatPhi α t δ x R a) := by
    let Fb : ℕ → ℝ := fun k ↦ if hk : k ≤ 2 ^ m then
      lineSpatialPairing (Z om ⟨grid m k, ha.trans_le (hgrid_mem m k hk).1,
        (hgrid_mem m k hk).2.trans ht⟩) (truncHeatPhi α t δ x R (grid m k)) else 0
    have hsub := Finset.sum_range_sub Fb (2 ^ m)
    have hF0 : Fb 0 = lineSpatialPairing (Z om ⟨a, ha, hat.trans ht⟩)
        (truncHeatPhi α t δ x R a) := by
      dsimp only [Fb]; rw [dite_eq_left (Nat.zero_le _)]; simp [hgrid_0 m]
    have hFn : Fb (2 ^ m) = lineSpatialPairing (Z om ⟨t, ha.trans_le hat, ht⟩)
        (truncHeatPhi α t δ x R t) := by
      dsimp only [Fb]; rw [dite_eq_left le_rfl]; simp [hgrid_end m]
    rw [← hF0, ← hFn, ← hsub, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [Fb]; rw [dite_eq_left (Nat.succ_le_of_lt k.isLt), dite_eq_left k.isLt.le]
  -- Per-step exact identity for each k : Fin (2 ^ m)
  have hstep_k : ∀ k : Fin (2 ^ m),
      (lineSpatialPairing (Z om ⟨grid m (k.val + 1), ha.trans_le (hgrid_mem m (k.val + 1) k.isLt).1,
          (hgrid_mem m (k.val + 1) k.isLt).2.trans ht⟩) (truncHeatPhi α t δ x R (grid m (k.val +
              1))) -
       lineSpatialPairing (Z om ⟨grid m k.val, ha.trans_le (hgrid_mem m k.val k.isLt.le).1,
          (hgrid_mem m k.val k.isLt.le).2.trans ht⟩) (truncHeatPhi α t δ x R (grid m k.val)) -
       ∫ s in grid m k.val..grid m (k.val + 1), lineSpatialPairing
          (if hs : s ∈ Ioc (0 : ℝ) T then Z om ⟨s, hs⟩ else 0) (truncHeatErr α t δ x R s)) =
      shePosLinearMartingale α (grid m k.val) Z (truncHeatPhi α t δ x R (grid m (k.val + 1)))
        (grid m (k.val + 1)) om +
      ((∫ s in grid m k.val..grid m (k.val + 1), lineSpatialPairing
          (fun y ↦ Z om ⟨grid m k.val, ha.trans_le (hgrid_mem m k.val k.isLt.le).1,
            (hgrid_mem m k.val k.isLt.le).2.trans ht⟩ y -
            (if hs : s ∈ Ioc (0 : ℝ) T then Z om ⟨s, hs⟩ y else 0))
          (truncHeatDs α t δ x R s)) +
        (α / 2) * ∫ s in grid m k.val..grid m (k.val + 1), lineSpatialPairing
          (if hs : s ∈ Ioc (0 : ℝ) T then Z om ⟨s, hs⟩ else 0)
          (fun y ↦ truncHeatDyy α t δ x R (grid m (k.val + 1)) y -
            truncHeatDyy α t δ x R s y)) := fun k ↦ by
    let sk := grid m k.val
    let sk1 := grid m (k.val + 1)
    have hsk_mem : sk ∈ Icc a t := hgrid_mem m k.val k.isLt.le
    have hsk1_mem : sk1 ∈ Icc a t := hgrid_mem m (k.val + 1) k.isLt
    have hsk_le : sk ≤ sk1 := hgrid_mono m k.val
    have hpos_k : 0 < sk ∧ sk ≤ sk1 ∧ sk1 ≤ T :=
      ⟨ha.trans_le hsk_mem.1, hsk_le, hsk1_mem.2.trans ht⟩
    rw [shePosLinearMartingale_of_mem α sk Z (truncHeatPhi α t δ x R sk1) hpos_k om]
    -- FTC + Fubini for ⟨Z_{sk}, Φ(sk1) - Φ(sk)⟩
    let Zsk : ℝ → ℝ := Z om ⟨sk, ha.trans_le hsk_mem.1, hsk_mem.2.trans ht⟩
    have hftc_y : ∀ y : ℝ, truncHeatPhi α t δ x R sk1 y - truncHeatPhi α t δ x R sk y =
        ∫ s in sk..sk1, truncHeatDs α t δ x R s y := fun y ↦ by
      refine (intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun s ↦ truncHeatPhi α t δ x R s y) (fun s hs ↦ ?_) ?_).symm
      · rw [uIcc_of_le hsk_le] at hs
        exact hasDerivAt_truncHeatPhi_s hα (by linarith [hs.2, hsk1_mem.2])
      · exact (hDs_cont.comp (continuous_id.prodMk continuous_const).continuousOn
          (fun s hs ↦ by
            rw [uIcc_of_le hsk_le] at hs
            exact ⟨⟨hsk_mem.1.trans hs.1, hs.2.trans hsk1_mem.2⟩, mem_univ y⟩)).intervalIntegrable
    have hdiff_pair : lineSpatialPairing Zsk (truncHeatPhi α t δ x R sk1) -
        lineSpatialPairing Zsk (truncHeatPhi α t δ x R sk) =
        ∫ s in sk..sk1, lineSpatialPairing Zsk (truncHeatDs α t δ x R s) := by
      have hint1 : Integrable (fun y ↦ Zsk y * truncHeatPhi α t δ x R sk1 y) :=
        ((Z om _).continuous.mul (truncHeatPhi_contDiff_y hα
          (by linarith [hsk1_mem.2])).continuous).integrable_of_hasCompactSupport
          ((cutoffChi_hasCompactSupport hR_pos).mul_right.mul_left)
      have hint2 : Integrable (fun y ↦ Zsk y * truncHeatPhi α t δ x R sk y) :=
        ((Z om _).continuous.mul (truncHeatPhi_contDiff_y hα
          (by linarith [hsk_mem.2])).continuous).integrable_of_hasCompactSupport
          ((cutoffChi_hasCompactSupport hR_pos).mul_right.mul_left)
      rw [lineSpatialPairing_def, lineSpatialPairing_def, ← integral_sub hint1 hint2]
      have hsub_y : (fun y ↦ Zsk y * truncHeatPhi α t δ x R sk1 y -
            Zsk y * truncHeatPhi α t δ x R sk y) =
          fun y ↦ ∫ s in sk..sk1, Zsk y * truncHeatDs α t δ x R s y := by
        ext y; rw [← mul_sub, hftc_y y, intervalIntegral.integral_const_mul]
      rw [hsub_y, integral_eq_setIntegral_Icc_of_zero_outside (R := 2 * R) (by positivity)
        fun y hy ↦ by
          simp_rw [(hsupp_all _ y hy).2.1, mul_zero, intervalIntegral.integral_zero]]
      simp_rw [intervalIntegral.integral_of_le hsk_le]
      have hprod_int : Integrable (Function.uncurry fun (y s : ℝ) ↦
          Zsk y * truncHeatDs α t δ x R s y)
          ((volume.restrict (Icc (-(2 * R)) (2 * R))).prod (volume.restrict (Ioc sk sk1))) := by
        have hbox : IsCompact (Icc (-(2 * R)) (2 * R) ×ˢ Icc sk sk1) :=
          isCompact_Icc.prod isCompact_Icc
        have hfc : ContinuousOn (fun p : ℝ × ℝ ↦ Zsk p.1 * truncHeatDs α t δ x R p.2 p.1)
            (Icc (-(2 * R)) (2 * R) ×ˢ Icc sk sk1) :=
          ((Z om _).continuous.comp continuous_fst).continuousOn.mul
            (hDs_cont.comp (continuous_snd.prodMk continuous_fst).continuousOn
              fun p hp ↦ ⟨⟨hsk_mem.1.trans hp.2.1, hp.2.2.trans hsk1_mem.2⟩, mem_univ p.1⟩)
        obtain ⟨B, hB⟩ := hbox.exists_bound_of_continuousOn hfc
        have hmeas : AEStronglyMeasurable (Function.uncurry fun y s ↦
            Zsk y * truncHeatDs α t δ x R s y)
            ((volume.restrict (Icc (-(2 * R)) (2 * R))).prod (volume.restrict (Ioc sk sk1))) := by
          rw [Measure.prod_restrict]
          exact (hfc.mono (Set.prod_mono_right Ioc_subset_Icc_self)).aestronglyMeasurable
            (measurableSet_Icc.prod measurableSet_Ioc)
        refine (integrable_const (max B 0)).mono' hmeas ?_
        rw [Measure.prod_restrict]
        filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Ioc)] with p hp
        exact (by simpa [Real.norm_eq_abs] using hB p ⟨hp.1, Ioc_subset_Icc_self hp.2⟩ :
          |Zsk p.1 * truncHeatDs α t δ x R p.2 p.1| ≤ B).trans (le_max_left B 0)
      rw [integral_integral_swap hprod_int]
      refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
      rw [lineSpatialPairing_def,
        integral_eq_setIntegral_Icc_of_zero_outside (R := 2 * R) (by positivity) fun y hy ↦ by
          rw [(hsupp_all s y hy).2.1, mul_zero]]
    -- Rewrite deriv (deriv (truncHeatPhi sk1)) = truncHeatDyy sk1 inside martingale term
    have hderiv_eq : deriv (deriv (truncHeatPhi α t δ x R sk1)) = truncHeatDyy α t δ x R sk1 := by
      ext y; exact deriv_deriv_truncHeatPhi_y hα hR_pos (by linarith [hsk1_mem.2])
    rw [hderiv_eq]
    -- Combine interval integrals on [sk, sk1] using truncHeat_pde
    have hi_Zsk_ds : IntervalIntegrable (fun s ↦ lineSpatialPairing Zsk
        (truncHeatDs α t δ x R s)) volume sk sk1 :=
      ((hpair_cont (fun s y ↦ Zsk y * truncHeatDs α t δ x R s y)
        (((Z om _).continuous.comp continuous_snd).continuousOn.mul hDs_cont)
        fun s y hy ↦ by rw [(hsupp_all s y hy).2.1, mul_zero]).mono (by
          rw [uIcc_of_le hsk_le]; exact Icc_subset_Icc hsk_mem.1 hsk1_mem.2)).intervalIntegrable
    have hi_Zs_ds : IntervalIntegrable (fun s ↦ lineSpatialPairing
        (if hs : s ∈ Ioc (0 : ℝ) T then Z om ⟨s, hs⟩ else 0)
        (truncHeatDs α t δ x R s)) volume sk sk1 :=
      ((hpair_cont _ (hZ_cont_box.mul hDs_cont)
        fun s y hy ↦ by rw [(hsupp_all s y hy).2.1, mul_zero]).mono (by
          rw [uIcc_of_le hsk_le]; exact Icc_subset_Icc hsk_mem.1 hsk1_mem.2)).intervalIntegrable
    have hi_Zs_dyy1 : IntervalIntegrable (fun s ↦ lineSpatialPairing
        (if hs : s ∈ Ioc (0 : ℝ) T then Z om ⟨s, hs⟩ else 0)
        (truncHeatDyy α t δ x R sk1)) volume sk sk1 :=
      ((hpair_cont _ (hZ_cont_box.mul (hDyy_cont.comp
          (continuous_const.prodMk continuous_snd).continuousOn
          fun p _ ↦ ⟨hsk1_mem, mem_univ p.2⟩))
        fun _ y hy ↦ by rw [(hsupp_all sk1 y hy).2.2.1, mul_zero]).mono (by
          rw [uIcc_of_le hsk_le]; exact Icc_subset_Icc hsk_mem.1 hsk1_mem.2)).intervalIntegrable
    have hi_Zs_dyy : IntervalIntegrable (fun s ↦ lineSpatialPairing
        (if hs : s ∈ Ioc (0 : ℝ) T then Z om ⟨s, hs⟩ else 0)
        (truncHeatDyy α t δ x R s)) volume sk sk1 :=
      ((hpair_cont _ (hZ_cont_box.mul hDyy_cont)
        fun s y hy ↦ by rw [(hsupp_all s y hy).2.2.1, mul_zero]).mono (by
          rw [uIcc_of_le hsk_le]; exact Icc_subset_Icc hsk_mem.1 hsk1_mem.2)).intervalIntegrable
    have hi_sub1 : ∫ s in sk..sk1, lineSpatialPairing
        (fun y ↦ Zsk y - (if hs : s ∈ Ioc (0 : ℝ) T then Z om ⟨s, hs⟩ y else 0))
        (truncHeatDs α t δ x R s) =
        (∫ s in sk..sk1, lineSpatialPairing Zsk (truncHeatDs α t δ x R s)) -
        ∫ s in sk..sk1, lineSpatialPairing
          (if hs : s ∈ Ioc (0 : ℝ) T then Z om ⟨s, hs⟩ else 0) (truncHeatDs α t δ x R s) := by
      rw [← intervalIntegral.integral_sub hi_Zsk_ds hi_Zs_ds]
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le hsk_le] at hs
      have hsm : s ∈ Ioc (0 : ℝ) T := ⟨ha.trans_le (hsk_mem.1.trans hs.1),
        (hs.2.trans hsk1_mem.2).trans ht⟩
      rw [lineSpatialPairing_def, lineSpatialPairing_def, lineSpatialPairing_def]
      simp_rw [dite_eq_left hsm]
      have hDs_c : Continuous (truncHeatDs α t δ x R s) :=
        continuousOn_univ.mp (hDs_cont.comp
          (continuous_const.prodMk continuous_id).continuousOn
          fun y _ ↦ ⟨⟨hsk_mem.1.trans hs.1, hs.2.trans hsk1_mem.2⟩, mem_univ y⟩)
      have hsupp_ds : HasCompactSupport (truncHeatDs α t δ x R s) :=
        hasCompactSupport_of_zero_outside (by positivity) fun y hy ↦ (hsupp_all s y hy).2.1
      have h1 : Integrable (fun y ↦ Zsk y * truncHeatDs α t δ x R s y) :=
        ((Z om _).continuous.mul hDs_c).integrable_of_hasCompactSupport hsupp_ds.mul_left
      have h2 : Integrable (fun y ↦ Z om ⟨s, hsm⟩ y * truncHeatDs α t δ x R s y) :=
        ((Z om ⟨s, hsm⟩).continuous.mul hDs_c).integrable_of_hasCompactSupport hsupp_ds.mul_left
      rw [← integral_sub h1 h2]
      congr 1 with y; ring
    have hi_sub2 : ∫ s in sk..sk1, lineSpatialPairing
        (if hs : s ∈ Ioc (0 : ℝ) T then Z om ⟨s, hs⟩ else 0)
        (fun y ↦ truncHeatDyy α t δ x R sk1 y - truncHeatDyy α t δ x R s y) =
        (∫ s in sk..sk1, lineSpatialPairing
          (if hs : s ∈ Ioc (0 : ℝ) T then Z om ⟨s, hs⟩ else 0) (truncHeatDyy α t δ x R sk1)) -
        ∫ s in sk..sk1, lineSpatialPairing
          (if hs : s ∈ Ioc (0 : ℝ) T then Z om ⟨s, hs⟩ else 0) (truncHeatDyy α t δ x R s) := by
      rw [← intervalIntegral.integral_sub hi_Zs_dyy1 hi_Zs_dyy]
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le hsk_le] at hs
      have hsm : s ∈ Ioc (0 : ℝ) T := ⟨ha.trans_le (hsk_mem.1.trans hs.1),
        (hs.2.trans hsk1_mem.2).trans ht⟩
      rw [lineSpatialPairing_def, lineSpatialPairing_def, lineSpatialPairing_def]
      simp_rw [dite_eq_left hsm]
      have hsupp_dyy : ∀ s' ∈ Icc a t, HasCompactSupport (truncHeatDyy α t δ x R s') :=
        fun s' _ ↦ hasCompactSupport_of_zero_outside (by positivity) fun y hy ↦
          (hsupp_all s' y hy).2.2.1
      have hDyy1_c : Continuous (truncHeatDyy α t δ x R sk1) :=
        continuousOn_univ.mp (hDyy_cont.comp
          (continuous_const.prodMk continuous_id).continuousOn fun y _ ↦ ⟨hsk1_mem, mem_univ y⟩)
      have hDyys_c : Continuous (truncHeatDyy α t δ x R s) :=
        continuousOn_univ.mp (hDyy_cont.comp
          (continuous_const.prodMk continuous_id).continuousOn
          fun y _ ↦ ⟨⟨hsk_mem.1.trans hs.1, hs.2.trans hsk1_mem.2⟩, mem_univ y⟩)
      have h1 : Integrable (fun y ↦ Z om ⟨s, hsm⟩ y * truncHeatDyy α t δ x R sk1 y) :=
        ((Z om ⟨s, hsm⟩).continuous.mul hDyy1_c).integrable_of_hasCompactSupport
          ((hsupp_dyy sk1 hsk1_mem).mul_left)
      have h2 : Integrable (fun y ↦ Z om ⟨s, hsm⟩ y * truncHeatDyy α t δ x R s y) :=
        ((Z om ⟨s, hsm⟩).continuous.mul hDyys_c).integrable_of_hasCompactSupport
          ((hsupp_dyy s ⟨hsk_mem.1.trans hs.1, hs.2.trans hsk1_mem.2⟩).mul_left)
      rw [← integral_sub h1 h2]
      congr 1 with y; ring
    have hi_err : ∫ s in sk..sk1, lineSpatialPairing
        (if hs : s ∈ Ioc (0 : ℝ) T then Z om ⟨s, hs⟩ else 0) (truncHeatErr α t δ x R s) =
        (∫ s in sk..sk1, lineSpatialPairing
          (if hs : s ∈ Ioc (0 : ℝ) T then Z om ⟨s, hs⟩ else 0) (truncHeatDs α t δ x R s)) +
        (α / 2) * ∫ s in sk..sk1, lineSpatialPairing
          (if hs : s ∈ Ioc (0 : ℝ) T then Z om ⟨s, hs⟩ else 0) (truncHeatDyy α t δ x R s) := by
      rw [← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add hi_Zs_ds (hi_Zs_dyy.const_mul (α / 2))]
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le hsk_le] at hs
      have hsm : s ∈ Ioc (0 : ℝ) T := ⟨ha.trans_le (hsk_mem.1.trans hs.1),
        (hs.2.trans hsk1_mem.2).trans ht⟩
      rw [lineSpatialPairing_def, lineSpatialPairing_def, lineSpatialPairing_def]
      simp_rw [dite_eq_left hsm]
      have hDs_c : Continuous (truncHeatDs α t δ x R s) :=
        continuousOn_univ.mp (hDs_cont.comp
          (continuous_const.prodMk continuous_id).continuousOn
          fun y _ ↦ ⟨⟨hsk_mem.1.trans hs.1, hs.2.trans hsk1_mem.2⟩, mem_univ y⟩)
      have hDyy_c : Continuous (truncHeatDyy α t δ x R s) :=
        continuousOn_univ.mp (hDyy_cont.comp
          (continuous_const.prodMk continuous_id).continuousOn
          fun y _ ↦ ⟨⟨hsk_mem.1.trans hs.1, hs.2.trans hsk1_mem.2⟩, mem_univ y⟩)
      have h1 : Integrable (fun y ↦ Z om ⟨s, hsm⟩ y * truncHeatDs α t δ x R s y) :=
        ((Z om ⟨s, hsm⟩).continuous.mul hDs_c).integrable_of_hasCompactSupport
          ((hasCompactSupport_of_zero_outside (by positivity) fun y hy ↦
            (hsupp_all s y hy).2.1).mul_left)
      have h2 : Integrable (fun y ↦ Z om ⟨s, hsm⟩ y * truncHeatDyy α t δ x R s y) :=
        ((Z om ⟨s, hsm⟩).continuous.mul hDyy_c).integrable_of_hasCompactSupport
          ((hasCompactSupport_of_zero_outside (by positivity) fun y hy ↦
            (hsupp_all s y hy).2.2.1).mul_left)
      rw [← integral_const_mul, ← integral_add h1 (h2.const_mul (α / 2))]
      congr 1 with y
      rw [← truncHeat_pde hα (by linarith [hs.2, hsk1_mem.2])]; ring
    rw [hi_sub1, hi_sub2, hi_err]
    linarith [hdiff_pair]
  -- Sum hstep_k over k : Fin (2 ^ m)
  have hsum_step := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin (2 ^ m)))) rfl
    fun k _ ↦ hstep_k k
  rw [Finset.sum_add_distrib] at hsum_step
  dsimp only [LHS, Rem, truncDuhamelRem]
  rw [← htel_bd, ← hsum_err, ← Finset.sum_sub_distrib]
  exact hsum_step

omit mΩ in
private lemma step1_trunc_rem_tendsto {T α a t δ x R : ℝ}
    {Z : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))}
    (hα : 0 < α) (ha : 0 < a) (hat_lt : a < t) (ht : t ≤ T) (hδ : 0 < δ) (hR : 1 ≤ R)
    (om : Ω) :
    Tendsto (fun m : ℕ ↦ truncDuhamelRem α a t δ x R ha hat_lt.le ht Z m om) atTop (𝓝 0) := by
  have hat : a ≤ t := hat_lt.le
  let grid := dyadicGrid a t
  have hgp := dyadicGrid_props hat
  have hgrid_mono : ∀ m k, grid m k ≤ grid m (k + 1) := hgp.2.2.1
  have hgrid_mem : ∀ m k, k ≤ 2 ^ m → grid m k ∈ Icc a t := hgp.2.2.2.1
  have hgrid_step : ∀ m k, grid m (k + 1) - grid m k = (t - a) / ((2 ^ m : ℕ) : ℝ) := hgp.2.2.2.2
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  obtain ⟨_, hDs_cont, hDyy_cont, _, hsupp_all⟩ := truncHeat_cont_supp a t x hα hδ hR
  let Rem := truncDuhamelRem α a t δ x R ha hat ht Z
  change Tendsto (fun m ↦ Rem m om) atTop (𝓝 0)
  let Kbox : Set (ℝ × ℝ) := Icc a t ×ˢ Icc (-(2 * R)) (2 * R)
  have hKcomp : IsCompact Kbox := isCompact_Icc.prod isCompact_Icc
  let Zf : ℝ × ℝ → ℝ := fun p ↦ Z om ⟨max a (min t p.1), ha.trans_le (le_max_left _ _),
    max_le (hat.trans ht) ((min_le_left _ _).trans ht)⟩ p.2
  have hZf_cont : Continuous Zf :=
    (Z om).uncurry.continuous.comp ((by fun_prop : Continuous fun p : ℝ × ℝ ↦
      (⟨max a (min t p.1), ha.trans_le (le_max_left _ _),
        max_le (hat.trans ht) ((min_le_left _ _).trans ht)⟩ : Ioc (0 : ℝ) T)).prodMk
      continuous_snd)
  have hZf_eq : ∀ s (hs : s ∈ Icc a t) y, Zf (s, y) =
      Z om ⟨s, ha.trans_le hs.1, hs.2.trans ht⟩ y := fun s hs y ↦ by
    dsimp only [Zf]; congr 2; ext; dsimp only; rw [min_eq_right hs.2, max_eq_right hs.1]
  obtain ⟨MZ, hMZ⟩ := hKcomp.exists_bound_of_continuousOn hZf_cont.continuousOn
  obtain ⟨MDs, hMDs⟩ := hKcomp.exists_bound_of_continuousOn
    (hDs_cont.mono (Set.prod_mono_right (subset_univ _)))
  have hZ_uc := hKcomp.uniformContinuousOn_of_continuous hZf_cont.continuousOn
  have hDyy_uc := hKcomp.uniformContinuousOn_of_continuous
    (hDyy_cont.mono (Set.prod_mono_right (subset_univ _)))
  let Mtot : ℝ := max MDs 0 + (α / 2) * max MZ 0 + 1
  have hMtot_pos : 0 < Mtot := by positivity
  rw [Metric.tendsto_atTop]
  intro ε hε
  let η : ℝ := ε / (2 * (t - a) * (4 * R) * Mtot)
  have hη_pos : 0 < η := by
    have : 0 < t - a := sub_pos.mpr hat_lt
    positivity
  obtain ⟨δ1, hδ1_pos, hδ1⟩ := Metric.uniformContinuousOn_iff.mp hZ_uc η hη_pos
  obtain ⟨δ2, hδ2_pos, hδ2⟩ := Metric.uniformContinuousOn_iff.mp hDyy_uc η hη_pos
  let δu : ℝ := min δ1 δ2
  have hδu_pos : 0 < δu := lt_min hδ1_pos hδ2_pos
  obtain ⟨N0, hN0⟩ := exists_nat_gt ((t - a) / δu)
  refine ⟨N0, fun m hm ↦ ?_⟩
  have hstep_lt : (t - a) / ((2 ^ m : ℕ) : ℝ) < δu := by
    rw [div_lt_iff₀ (by positivity)]
    have h2m : (N0 : ℝ) < ((2 ^ m : ℕ) : ℝ) := by
      exact_mod_cast lt_of_le_of_lt hm (Nat.lt_two_pow_self (n := m))
    have h1 : t - a < δu * (N0 : ℝ) := by
      rw [div_lt_iff₀ hδu_pos] at hN0; linarith
    nlinarith
  have hRem_le : |Rem m om| ≤ (t - a) * (4 * R) * Mtot * η := by
    dsimp only [Rem, truncDuhamelRem]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hsum_le : ∑ k : Fin (2 ^ m),
        |(∫ s in grid m k.val..grid m (k.val + 1), lineSpatialPairing
            (fun y ↦ Z om ⟨grid m k.val, ha.trans_le (hgrid_mem m k.val k.isLt.le).1,
              (hgrid_mem m k.val k.isLt.le).2.trans ht⟩ y -
              (if hs : s ∈ Ioc (0 : ℝ) T then Z om ⟨s, hs⟩ y else 0))
            (truncHeatDs α t δ x R s)) +
          (α / 2) * ∫ s in grid m k.val..grid m (k.val + 1), lineSpatialPairing
            (if hs : s ∈ Ioc (0 : ℝ) T then Z om ⟨s, hs⟩ else 0)
            (fun y ↦ truncHeatDyy α t δ x R (grid m (k.val + 1)) y -
              truncHeatDyy α t δ x R s y)| ≤
        ∑ _k : Fin (2 ^ m), ((t - a) / ((2 ^ m : ℕ) : ℝ)) * ((4 * R) * Mtot * η) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          let sk := grid m k.val
          let sk1 := grid m (k.val + 1)
          have hsk_m : sk ∈ Icc a t := hgrid_mem m k.val k.isLt.le
          have hsk1_m : sk1 ∈ Icc a t := hgrid_mem m (k.val + 1) k.isLt
          have hsk_le : sk ≤ sk1 := hgrid_mono m k.val
          have h1 : |∫ s in sk..sk1, lineSpatialPairing
              (fun y ↦ Z om ⟨sk, ha.trans_le hsk_m.1, hsk_m.2.trans ht⟩ y -
                (if hs : s ∈ Ioc (0 : ℝ) T then Z om ⟨s, hs⟩ y else 0))
              (truncHeatDs α t δ x R s)| ≤
              (max MDs 0 * η * (4 * R)) * (sk1 - sk) := by
            rw [← Real.norm_eq_abs, ← abs_of_nonneg (sub_nonneg.mpr hsk_le)]
            refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
            rw [Real.norm_eq_abs]
            rw [uIoc_of_le hsk_le] at hs
            have hs_at : s ∈ Icc a t := ⟨hsk_m.1.trans hs.1.le, hs.2.trans hsk1_m.2⟩
            have hsm : s ∈ Ioc (0 : ℝ) T := ⟨ha.trans_le hs_at.1, hs_at.2.trans ht⟩
            rw [lineSpatialPairing_def,
              integral_eq_setIntegral_Icc_of_zero_outside (R := 2 * R) (by positivity)
                fun y hy ↦ by rw [(hsupp_all s y hy).2.1, mul_zero]]
            simp_rw [dite_eq_left hsm]
            calc |∫ y in Icc (-(2 * R)) (2 * R), _|
                ≤ ∫ y in Icc (-(2 * R)) (2 * R), max MDs 0 * η := by
                  refine (abs_integral_le_integral_abs).trans
                    (setIntegral_mono_on ?_ (integrableOn_const (hs := measure_Icc_lt_top.ne))
                      measurableSet_Icc fun y hy ↦ ?_)
                  · have hDs_c : Continuous (truncHeatDs α t δ x R s) :=
                      continuousOn_univ.mp (hDs_cont.comp
                        (continuous_const.prodMk continuous_id).continuousOn
                        fun y _ ↦ ⟨hs_at, mem_univ y⟩)
                    exact ((((Z om ⟨sk, ha.trans_le hsk_m.1, hsk_m.2.trans ht⟩).continuous.sub
                      (Z om ⟨s, hsm⟩).continuous).mul hDs_c).continuousOn.integrableOn_Icc).abs
                  · rw [abs_mul]
                    have hdist : dist (sk, y) (s, y) < δ1 := by
                      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq,
                        abs_of_nonpos (by linarith [hs.1]), neg_sub]
                      calc s - sk ≤ sk1 - sk := by linarith [hs.2]
                        _ = (t - a) / ((2 ^ m : ℕ) : ℝ) := hgrid_step m k.val
                        _ < δu := hstep_lt
                        _ ≤ δ1 := min_le_left _ _
                    have hZ_eta : |Z om ⟨sk, ha.trans_le hsk_m.1, hsk_m.2.trans ht⟩ y -
                        Z om ⟨s, hsm⟩ y| ≤ η := by
                      have := hδ1 (sk, y) ⟨hsk_m, hy⟩ (s, y) ⟨hs_at, hy⟩ hdist
                      rw [Real.dist_eq, hZf_eq sk hsk_m y, hZf_eq s hs_at y] at this
                      exact this.le
                    have hDs_bd : |truncHeatDs α t δ x R s y| ≤ max MDs 0 :=
                      (by simpa [Real.norm_eq_abs] using hMDs (s, y) ⟨hs_at, hy⟩ :
                        |truncHeatDs α t δ x R s y| ≤ MDs).trans (le_max_left _ _)
                    calc _ ≤ η * max MDs 0 :=
                          mul_le_mul hZ_eta hDs_bd (abs_nonneg _) hη_pos.le
                      _ = max MDs 0 * η := mul_comm _ _
              _ = max MDs 0 * η * (4 * R) := by
                  rw [setIntegral_const, Measure.real_def, Real.volume_Icc,
                    show 2 * R - -(2 * R) = 4 * R by ring, ENNReal.toReal_ofReal (by positivity),
                    smul_eq_mul, mul_comm]
          have h2 : |∫ s in sk..sk1, lineSpatialPairing
              (if hs : s ∈ Ioc (0 : ℝ) T then Z om ⟨s, hs⟩ else 0)
              (fun y ↦ truncHeatDyy α t δ x R sk1 y - truncHeatDyy α t δ x R s y)| ≤
              (max MZ 0 * η * (4 * R)) * (sk1 - sk) := by
            rw [← Real.norm_eq_abs, ← abs_of_nonneg (sub_nonneg.mpr hsk_le)]
            refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
            rw [Real.norm_eq_abs]
            rw [uIoc_of_le hsk_le] at hs
            have hs_at : s ∈ Icc a t := ⟨hsk_m.1.trans hs.1.le, hs.2.trans hsk1_m.2⟩
            have hsm : s ∈ Ioc (0 : ℝ) T := ⟨ha.trans_le hs_at.1, hs_at.2.trans ht⟩
            rw [lineSpatialPairing_def,
              integral_eq_setIntegral_Icc_of_zero_outside (R := 2 * R) (by positivity)
                fun y hy ↦ by
                  rw [(hsupp_all sk1 y hy).2.2.1, (hsupp_all s y hy).2.2.1, sub_self, mul_zero]]
            simp_rw [dite_eq_left hsm]
            calc |∫ y in Icc (-(2 * R)) (2 * R), _|
                ≤ ∫ y in Icc (-(2 * R)) (2 * R), max MZ 0 * η := by
                  refine (abs_integral_le_integral_abs).trans
                    (setIntegral_mono_on ?_ (integrableOn_const (hs := measure_Icc_lt_top.ne))
                      measurableSet_Icc fun y hy ↦ ?_)
                  · have hD1 : Continuous (truncHeatDyy α t δ x R sk1) :=
                      continuousOn_univ.mp (hDyy_cont.comp
                        (continuous_const.prodMk continuous_id).continuousOn
                        fun y _ ↦ ⟨hsk1_m, mem_univ y⟩)
                    have hDs : Continuous (truncHeatDyy α t δ x R s) :=
                      continuousOn_univ.mp (hDyy_cont.comp
                        (continuous_const.prodMk continuous_id).continuousOn
                        fun y _ ↦ ⟨hs_at, mem_univ y⟩)
                    exact (((Z om ⟨s, hsm⟩).continuous.mul
                      (hD1.sub hDs)).continuousOn.integrableOn_Icc).abs
                  · rw [abs_mul]
                    have hdist : dist (sk1, y) (s, y) < δ2 := by
                      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq,
                        abs_of_nonneg (sub_nonneg.mpr hs.2)]
                      calc sk1 - s ≤ sk1 - sk := by linarith [hs.1]
                        _ = (t - a) / ((2 ^ m : ℕ) : ℝ) := hgrid_step m k.val
                        _ < δu := hstep_lt
                        _ ≤ δ2 := min_le_right _ _
                    have hD_eta : |truncHeatDyy α t δ x R sk1 y -
                        truncHeatDyy α t δ x R s y| ≤ η := by
                      have := hδ2 (sk1, y) ⟨hsk1_m, hy⟩ (s, y) ⟨hs_at, hy⟩ hdist
                      rw [Real.dist_eq] at this; exact this.le
                    have hZ_bd : |Z om ⟨s, hsm⟩ y| ≤ max MZ 0 := by
                      have := hMZ (s, y) ⟨hs_at, hy⟩
                      rw [Real.norm_eq_abs, hZf_eq s hs_at y] at this
                      exact this.trans (le_max_left _ _)
                    exact mul_le_mul hZ_bd hD_eta (abs_nonneg _) (le_max_right _ _)
              _ = max MZ 0 * η * (4 * R) := by
                  rw [setIntegral_const, Measure.real_def, Real.volume_Icc,
                    show 2 * R - -(2 * R) = 4 * R by ring, ENNReal.toReal_ofReal (by positivity),
                    smul_eq_mul, mul_comm]
          have habs : |(∫ s in sk..sk1, lineSpatialPairing
                (fun y ↦ Z om ⟨sk, ha.trans_le hsk_m.1, hsk_m.2.trans ht⟩ y -
                  (if hs : s ∈ Ioc (0 : ℝ) T then Z om ⟨s, hs⟩ y else 0))
                (truncHeatDs α t δ x R s)) +
              (α / 2) * ∫ s in sk..sk1, lineSpatialPairing
                (if hs : s ∈ Ioc (0 : ℝ) T then Z om ⟨s, hs⟩ else 0)
                (fun y ↦ truncHeatDyy α t δ x R sk1 y - truncHeatDyy α t δ x R s y)| ≤
              (max MDs 0 * η * (4 * R)) * (sk1 - sk) +
                (α / 2) * ((max MZ 0 * η * (4 * R)) * (sk1 - sk)) := by
            refine (abs_add_le _ _).trans ?_
            rw [abs_mul, abs_of_pos (by positivity : 0 < α / 2)]
            exact add_le_add h1 (mul_le_mul_of_nonneg_left h2 (by positivity))
          refine habs.trans ?_
          rw [hgrid_step m k.val]; dsimp only [Mtot]
          have hnn : 0 ≤ (t - a) / ((2 ^ m : ℕ) : ℝ) * (4 * R * η) := by positivity
          nlinarith
    refine hsum_le.trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hne : ((2 ^ m : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hne]
  rw [Real.dist_eq, sub_zero]
  refine hRem_le.trans_lt ?_
  dsimp only [η]
  have hne : 2 * (t - a) * (4 * R) * Mtot ≠ 0 := by
    have : 0 < t - a := sub_pos.mpr hat_lt
    positivity
  have heq : (t - a) * (4 * R) * Mtot * (ε / (2 * (t - a) * (4 * R) * Mtot)) = ε / 2 := by
    field_simp [hne]
  rw [heq]; linarith

/-- **Step 1 (Truncated Duhamel identity on $[a, t]$)**: for any positive-time SHE martingale
solution `Z` satisfying the Walsh martingale representation on $C_c^\infty$, testing against the
truncated backward heat kernel $\Phi_R(s, y) = \chi_R(y) G_\alpha(t + \delta - s, x - y)$
yields predictability of the truncated Walsh integrand and the truncated Duhamel identity. -/
public theorem step1_trunc_duhamel {μ : Measure Ω} {ℱ : Filtration ℝ mΩ} {T α lam : ℝ}
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    {Z : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))}
    (hα : 0 < α) (hJ : IsLineWalshIntegralFor μ ℱ T W J)
    (hZ : IsPosTimeSheMartingale μ ℱ T α lam Z)
    (hRep : ∀ (a b : ℝ) (ha : 0 < a) (_ : a ≤ b) (hb : b ≤ T) (φ : ℝ → ℝ)
      (_ : ContDiff ℝ ∞ φ) (_ : HasCompactSupport φ),
      let H : ℝ × ℝ → Ω → ℝ := fun z om ↦
        if h : z.1 ∈ Ioc a b then lam * Z om ⟨z.1, ha.trans h.1, h.2.trans hb⟩ z.2 * φ z.2 else 0
      IsLinePredictableWalshIntegrand μ ℱ T H ∧ shePosLinearMartingale α a Z φ b =ᵐ[μ] J H)
    {a t δ x R : ℝ} (ha : 0 < a) (hat : a ≤ t) (ht : t ≤ T) (hδ : 0 < δ) (hR : 1 ≤ R) :
    let HaR : ℝ × ℝ → Ω → ℝ := fun z om ↦
      if h : z.1 ∈ Ioc a t then
        lam * Z om ⟨z.1, ha.trans h.1, h.2.trans ht⟩ z.2 * truncHeatPhi α t δ x R z.1 z.2
      else 0
    IsLinePredictableWalshIntegrand μ ℱ T HaR ∧
    (fun om ↦ lineSpatialPairing (Z om ⟨t, ha.trans_le hat, ht⟩) (truncHeatPhi α t δ x R t) -
      lineSpatialPairing (Z om ⟨a, ha, hat.trans ht⟩) (truncHeatPhi α t δ x R a) -
      ∫ s in a..t, lineSpatialPairing
        (if hs : s ∈ Ioc (0 : ℝ) T then Z om ⟨s, hs⟩ else 0) (truncHeatErr α t δ x R s))
      =ᵐ[μ] J HaR := by
  have : IsProbabilityMeasure μ := hZ.isProbabilityMeasure
  let ν := posHalfLineSpaceTimeMeasure
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  rcases eq_or_lt_of_le hat with rfl | hat_lt
  · dsimp only
    have hHaR0 : (fun (z : ℝ × ℝ) (om : Ω) ↦ if h : z.1 ∈ Ioc a a then
        lam * Z om ⟨z.1, ha.trans h.1, h.2.trans ht⟩ z.2 *
          truncHeatPhi α a δ x R z.1 z.2 else 0) = 0 := by
      ext z om
      rw [dite_eq_right fun h ↦ not_lt.mpr h.2 h.1]; rfl
    refine ⟨by rw [hHaR0]; exact isLinePredictableWalshIntegrand_zero μ ℱ T, ?_⟩
    rw [hHaR0]
    filter_upwards [hJ.map_zero_ae_eq] with om hom
    simp only [intervalIntegral.integral_same, sub_self]
    exact hom.symm
  let HaR : ℝ × ℝ → Ω → ℝ := fun z om ↦
    if h : z.1 ∈ Ioc a t then
      lam * Z om ⟨z.1, ha.trans h.1, h.2.trans ht⟩ z.2 * truncHeatPhi α t δ x R z.1 z.2
    else 0
  -- Dyadic grid
  obtain ⟨hPhi_cont, hDs_cont, hDyy_cont, hErr_cont, hsupp_all⟩ :=
    truncHeat_cont_supp a t x hα hδ hR
  let grid := dyadicGrid a t
  have hgp := dyadicGrid_props hat
  have hgrid_0 : ∀ m, grid m 0 = a := hgp.1
  have hgrid_end : ∀ m, grid m (2 ^ m) = t := hgp.2.1
  have hgrid_mono : ∀ m k, grid m k ≤ grid m (k + 1) := hgp.2.2.1
  have hgrid_mem : ∀ m k, k ≤ 2 ^ m → grid m k ∈ Icc a t := hgp.2.2.2.1
  have hgrid_step : ∀ m k, grid m (k + 1) - grid m k = (t - a) / ((2 ^ m : ℕ) : ℝ) := hgp.2.2.2.2
  let Hpiece : ∀ m, Fin (2 ^ m) → ℝ × ℝ → Ω → ℝ := fun m k z om ↦
    if h : z.1 ∈ Ioc (grid m k.val) (grid m (k.val + 1)) then
      lam * Z om ⟨z.1, (ha.trans_le (hgrid_mem m k.val k.isLt.le).1).trans h.1,
        h.2.trans ((hgrid_mem m (k.val + 1) k.isLt).2.trans ht)⟩ z.2 *
        truncHeatPhi α t δ x R (grid m (k.val + 1)) z.2
    else 0
  let Hm : ℕ → ℝ × ℝ → Ω → ℝ := fun m ↦ ∑ k : Fin (2 ^ m), Hpiece m k
  have hHpiece_rep : ∀ m (k : Fin (2 ^ m)),
      IsLinePredictableWalshIntegrand μ ℱ T (Hpiece m k) ∧
      shePosLinearMartingale α (grid m k.val) Z (truncHeatPhi α t δ x R (grid m (k.val + 1)))
        (grid m (k.val + 1)) =ᵐ[μ] J (Hpiece m k) := fun m k ↦
    hRep (grid m k.val) (grid m (k.val + 1)) (ha.trans_le (hgrid_mem m k.val k.isLt.le).1)
      (hgrid_mono m k.val) ((hgrid_mem m (k.val + 1) k.isLt).2.trans ht)
      (truncHeatPhi α t δ x R (grid m (k.val + 1)))
      (truncHeatPhi_contDiff_y hα (by linarith [(hgrid_mem m (k.val + 1) k.isLt).2]))
      ((cutoffChi_hasCompactSupport hR_pos).mul_right)
  have hHm_pred : ∀ m, IsLinePredictableWalshIntegrand μ ℱ T (Hm m) := fun m ↦
    IsLinePredictableWalshIntegrand.finset_sum Finset.univ fun k _ ↦ (hHpiece_rep m k).1
  -- MemLp of HaR and O(4^{-m}) L² error bound between Hm m and HaR
  obtain ⟨Mloc, hMloc_nn, hMloc⟩ := hZ.local_L2 a (2 * R) ha (by positivity)
  obtain ⟨L, hL_nn, hL⟩ := abs_lineHeatKernel_sub_le_of_ge hα hδ
  have hHaR_meas : Measurable (Function.uncurry HaR) := by
    have hset : MeasurableSet {p : (ℝ × ℝ) × Ω | p.1.1 ∈ Ioc a t} :=
      measurableSet_Ioc.preimage (measurable_fst.comp measurable_fst)
    let cl : ℝ → Ioc (0 : ℝ) T := fun s ↦
      ⟨max a (min t s), ha.trans_le (le_max_left _ _),
        max_le (hat.trans ht) ((min_le_left _ _).trans ht)⟩
    have hcl_m : Measurable cl := by fun_prop
    have hK_m : Measurable (fun p : (ℝ × ℝ) × Ω ↦ truncHeatPhi α t δ x R p.1.1 p.1.2) :=
      ((cutoffChi_contDiff R).continuous.measurable.comp (measurable_snd.comp measurable_fst)).mul
        ((measurable_lineHeatKernel α).comp
          ((measurable_const.sub (measurable_fst.comp measurable_fst)).prodMk
            (measurable_const.sub (measurable_snd.comp measurable_fst))))
    have hZ_m : Measurable (fun p : (ℝ × ℝ) × Ω ↦ Z p.2 (cl p.1.1) p.1.2) :=
      (measurable_eval_Ioc_path hZ.measurable).comp
        (((hcl_m.comp (measurable_fst.comp measurable_fst)).prodMk
          (measurable_snd.comp measurable_fst)).prodMk measurable_snd)
    have heq : Function.uncurry HaR = fun p ↦ if p.1.1 ∈ Ioc a t then
        lam * Z p.2 (cl p.1.1) p.1.2 * truncHeatPhi α t δ x R p.1.1 p.1.2 else 0 := by
      ext p; dsimp only [Function.uncurry, HaR]
      by_cases h : p.1.1 ∈ Ioc a t
      · rw [dite_eq_left h, ite_eq_left h]
        have hcleq : cl p.1.1 = ⟨p.1.1, ha.trans h.1, h.2.trans ht⟩ := by
          ext; dsimp only [cl]; rw [min_eq_right h.2, max_eq_right h.1.le]
        rw [hcleq]
      · rw [dite_eq_right h, ite_eq_right h]
    rw [heq]; exact ((measurable_const.mul hZ_m).mul hK_m).ite hset measurable_const
  have hHaR_lp : MemLp (Function.uncurry HaR) 2 (ν.prod μ) := by
    let Bphi : ℝ := (2 * Real.pi * α * δ) ^ (-(1 / 2 : ℝ))
    have hBphi_nn : 0 ≤ Bphi := by positivity
    have hlint : ∫⁻ p, ENNReal.ofReal ((HaR p.1 p.2) ^ 2) ∂(ν.prod μ) ≤
        ENNReal.ofReal ((lam ^ 2 * Bphi ^ 2 * Mloc) * ((t - a) * (4 * R))) := by
      have hm_sq : Measurable (fun p : (ℝ × ℝ) × Ω ↦ ENNReal.ofReal ((HaR p.1 p.2) ^ 2)) :=
        ENNReal.measurable_ofReal.comp (hHaR_meas.pow_const 2)
      rw [lintegral_prod _ hm_sq.aemeasurable]
      dsimp only [ν]; rw [posHalfLineSpaceTimeMeasure_def]
      rw [lintegral_prod _ hm_sq.lintegral_prod_right'.aemeasurable]
      have hbd_sy : ∀ s : ℝ, s ∈ Ioi (0 : ℝ) → ∀ y : ℝ,
          ∫⁻ om, ENNReal.ofReal ((HaR (s, y) om) ^ 2) ∂μ ≤
            (Ioc a t).indicator (fun _ ↦ (Icc (-(2 * R)) (2 * R)).indicator
              (fun _ ↦ ENNReal.ofReal (lam ^ 2 * Bphi ^ 2 * Mloc)) y) s := fun s _ y ↦ by
        by_cases hs : s ∈ Ioc a t
        · rw [indicator_of_mem hs]
          by_cases hy : y ∈ Icc (-(2 * R)) (2 * R)
          · rw [indicator_of_mem hy]
            have hy_abs : |y| ≤ 2 * R := abs_le.mpr hy
            have hPhi_bd : |truncHeatPhi α t δ x R s y| ≤ Bphi := by
              rw [truncHeatPhi_def]
              rw [abs_mul, abs_of_nonneg (cutoffChi_nonneg _ _),
                abs_of_nonneg (lineHeatKernel_nonneg _ _ _)]
              calc cutoffChi R y * lineHeatKernel α (t + δ - s) (x - y)
                  ≤ 1 * (2 * Real.pi * α * (t + δ - s)) ^ (-(1 / 2 : ℝ)) :=
                    mul_le_mul (cutoffChi_le_one _ _)
                      (lineHeatKernel_le hα (by linarith [hs.2]) _)
                      (lineHeatKernel_nonneg _ _ _) zero_le_one
                _ ≤ Bphi := by
                    rw [one_mul]; dsimp only [Bphi]
                    exact Real.rpow_le_rpow_of_nonpos (by positivity)
                      (mul_le_mul_of_nonneg_left (by linarith [hs.2]) (by positivity))
                      (by norm_num)
            have hZ_loc := hMloc ⟨s, ha.trans hs.1, hs.2.trans ht⟩ y hs.1.le hy_abs
            have hsq_eq : (fun om ↦ (HaR (s, y) om) ^ 2) =
                fun om ↦ (lam ^ 2 * truncHeatPhi α t δ x R s y ^ 2) *
                  (Z om ⟨s, ha.trans hs.1, hs.2.trans ht⟩ y) ^ 2 := by
              ext om; dsimp only [HaR]; rw [dite_eq_left hs]; ring
            have hint : Integrable (fun om ↦ (HaR (s, y) om) ^ 2) μ := by
              rw [hsq_eq]; exact hZ_loc.1.integrable_sq.const_mul _
            rw [← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ sq_nonneg _),
              hsq_eq, integral_const_mul]
            refine ENNReal.ofReal_le_ofReal ?_
            have hphsq : truncHeatPhi α t δ x R s y ^ 2 ≤ Bphi ^ 2 := by
              rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hPhi_bd 2
            exact mul_le_mul (mul_le_mul_of_nonneg_left hphsq (sq_nonneg _)) hZ_loc.2
              (integral_nonneg fun _ ↦ sq_nonneg _) (by positivity)
          · rw [indicator_of_notMem hy]
            have hy_gt : 2 * R < |y| := by
              rw [mem_Icc, not_and_or, not_le, not_le] at hy
              rcases hy with h1 | h2
              · rw [abs_of_neg (by linarith)]; linarith
              · rw [abs_of_pos (by linarith)]; linarith
            have h0 : ∀ om, HaR (s, y) om = 0 := fun om ↦ by
              dsimp only [HaR]; rw [dite_eq_left hs, (hsupp_all s y hy_gt).1, mul_zero]
            simp [h0]
        · rw [indicator_of_notMem hs]
          have h0 : ∀ om, HaR (s, y) om = 0 := fun om ↦ by
            dsimp only [HaR]; rw [dite_eq_right hs]
          simp [h0]
      calc ∫⁻ s in Ioi (0 : ℝ), ∫⁻ y : ℝ, ∫⁻ om, ENNReal.ofReal ((HaR (s, y) om) ^ 2) ∂μ
          ≤ ∫⁻ s in Ioi (0 : ℝ), ∫⁻ y : ℝ,
              (Ioc a t).indicator (fun _ ↦ (Icc (-(2 * R)) (2 * R)).indicator
                (fun _ ↦ ENNReal.ofReal (lam ^ 2 * Bphi ^ 2 * Mloc)) y) s := by
            refine setLIntegral_mono' measurableSet_Ioi fun s hs ↦
              lintegral_mono fun y ↦ hbd_sy s hs y
        _ = ENNReal.ofReal ((lam ^ 2 * Bphi ^ 2 * Mloc) * ((t - a) * (4 * R))) := by
            have hinner : ∀ s : ℝ, ∫⁻ y : ℝ,
                (Ioc a t).indicator (fun _ ↦ (Icc (-(2 * R)) (2 * R)).indicator
                  (fun _ ↦ ENNReal.ofReal (lam ^ 2 * Bphi ^ 2 * Mloc)) y) s =
                (Ioc a t).indicator (fun _ ↦
                  ENNReal.ofReal (lam ^ 2 * Bphi ^ 2 * Mloc) * ENNReal.ofReal (4 * R)) s :=
              fun s ↦ by
                by_cases hs : s ∈ Ioc a t
                · simp_rw [indicator_of_mem hs]
                  rw [lintegral_indicator measurableSet_Icc, setLIntegral_const, Real.volume_Icc,
                    show 2 * R - -(2 * R) = 4 * R by ring]
                · simp_rw [indicator_of_notMem hs]; exact lintegral_zero
            simp_rw [hinner]
            rw [lintegral_indicator measurableSet_Ioc, setLIntegral_const,
              Measure.restrict_apply measurableSet_Ioc,
              inter_eq_self_of_subset_left (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi ha.le)),
              Real.volume_Ioc, ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_mul (by positivity)]
            congr 1; ring
    refine (memLp_two_iff_integrable_sq hHaR_meas.aestronglyMeasurable).mpr
      ⟨(hHaR_meas.pow_const 2).aestronglyMeasurable,
        (hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ sq_nonneg _)).mpr
          (hlint.trans_lt ENNReal.ofReal_lt_top)⟩
  -- O(4^{-m}) L² error bound for Hm m - HaR
  let C_err : ℝ := lam ^ 2 * L ^ 2 * (t - a) ^ 2 * Mloc * ((t - a) * (4 * R))
  have hC_err_nn : 0 ≤ C_err := by positivity
  have hHm_diff_sq : ∀ m : ℕ,
      ∫ p, (Hm m p.1 p.2 - HaR p.1 p.2) ^ 2 ∂(ν.prod μ) ≤ C_err * ((1 / 4 : ℝ) ^ m) := fun m ↦ by
    have hpt_bd : ∀ s y om, (Hm m (s, y) om - HaR (s, y) om) ^ 2 ≤
        if h : s ∈ Ioc a t ∧ y ∈ Icc (-(2 * R)) (2 * R) then
          (lam ^ 2 * L ^ 2 * ((t - a) / ((2 ^ m : ℕ) : ℝ)) ^ 2) *
            (Z om ⟨s, ha.trans h.1.1, h.1.2.trans ht⟩ y) ^ 2
        else 0 := fun s y om ↦ by
      have hsum_eq : Hm m (s, y) om = ∑ j ∈ Finset.range (2 ^ m),
          if s ∈ Ioc (grid m j) (grid m (j + 1)) then
            (if h : s ∈ Ioc a t then lam * Z om ⟨s, ha.trans h.1, h.2.trans ht⟩ y *
              truncHeatPhi α t δ x R (grid m (j + 1)) y else 0)
          else 0 := by
        dsimp only [Hm]
        simp only [Finset.sum_apply]
        rw [← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        dsimp only [Hpiece]
        by_cases hk : s ∈ Ioc (grid m k.val) (grid m (k.val + 1))
        · have hs_at : s ∈ Ioc a t :=
            ⟨(hgrid_mem m k.val k.isLt.le).1.trans_lt hk.1, hk.2.trans (hgrid_mem m (k.val +
                1) k.isLt).2⟩
          rw [dite_eq_left hk, ite_eq_left hk, dite_eq_left hs_at]
        · rw [dite_eq_right hk, ite_eq_right hk]
      rw [hsum_eq]
      have hgrid_ev := sum_Ioc_grid_eval (hgrid_mono m)
        (fun j ↦ if h : s ∈ Ioc a t then lam * Z om ⟨s, ha.trans h.1, h.2.trans ht⟩ y *
          truncHeatPhi α t δ x R (grid m (j + 1)) y else 0) (2 ^ m) s
      rw [hgrid_0 m, hgrid_end m] at hgrid_ev
      by_cases hs : s ∈ Ioc a t
      · obtain ⟨k, hk, hk_mem, hk_eq⟩ := hgrid_ev.1 hs
        rw [hk_eq, dite_eq_left hs]
        by_cases hy : y ∈ Icc (-(2 * R)) (2 * R)
        · rw [dite_eq_left ⟨hs, hy⟩]
          dsimp only [HaR]; rw [dite_eq_left hs]
          have hsub_eq : lam * Z om ⟨s, ha.trans hs.1, hs.2.trans ht⟩ y *
                truncHeatPhi α t δ x R (grid m (k + 1)) y -
              lam * Z om ⟨s, ha.trans hs.1, hs.2.trans ht⟩ y * truncHeatPhi α t δ x R s y =
              lam * Z om ⟨s, ha.trans hs.1, hs.2.trans ht⟩ y *
                (truncHeatPhi α t δ x R (grid m (k + 1)) y - truncHeatPhi α t δ x R s y) := by ring
          rw [hsub_eq]
          have hphi_lip : |truncHeatPhi α t δ x R (grid m (k + 1)) y - truncHeatPhi α t δ x R s y| ≤
              L * ((t - a) / ((2 ^ m : ℕ) : ℝ)) := by
            rw [truncHeatPhi_def, truncHeatPhi_def]
            rw [← mul_sub, abs_mul, abs_of_nonneg (cutoffChi_nonneg _ _)]
            have hr1 : δ ≤ t + δ - grid m (k + 1) := by linarith [(hgrid_mem m (k + 1) hk).2]
            have hr2 : δ ≤ t + δ - s := by linarith [hs.2]
            have hK := hL (t + δ - grid m (k + 1)) (t + δ - s) (x - y) (x - y) hr1 hr2
            rw [sub_self, abs_zero, add_zero] at hK
            have habs_s : |(t + δ - grid m (k + 1)) - (t + δ - s)| ≤
                (t - a) / ((2 ^ m : ℕ) : ℝ) := by
              rw [show (t + δ - grid m (k + 1)) - (t + δ - s) = -(grid m (k + 1) - s) by ring,
                abs_neg, abs_of_nonneg (sub_nonneg.mpr hk_mem.2), ← hgrid_step m k]
              linarith [hk_mem.1]
            calc cutoffChi R y * |lineHeatKernel α (t + δ - grid m (k + 1)) (x - y) -
                    lineHeatKernel α (t + δ - s) (x - y)|
                ≤ 1 * (L * |(t + δ - grid m (k + 1)) - (t + δ - s)|) :=
                  mul_le_mul (cutoffChi_le_one _ _) hK (abs_nonneg _) zero_le_one
              _ ≤ L * ((t - a) / ((2 ^ m : ℕ) : ℝ)) := by
                  rw [one_mul]; exact mul_le_mul_of_nonneg_left habs_s hL_nn
          have hsq_le : (truncHeatPhi α t δ x R (grid m (k + 1)) y -
                truncHeatPhi α t δ x R s y) ^ 2 ≤
              (L * ((t - a) / ((2 ^ m : ℕ) : ℝ))) ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hphi_lip 2
          calc (lam * Z om ⟨s, ha.trans hs.1, hs.2.trans ht⟩ y *
                (truncHeatPhi α t δ x R (grid m (k + 1)) y - truncHeatPhi α t δ x R s y)) ^ 2
              = lam ^ 2 * Z om ⟨s, ha.trans hs.1, hs.2.trans ht⟩ y ^ 2 *
                  (truncHeatPhi α t δ x R (grid m (k + 1)) y - truncHeatPhi α t δ x R s y) ^ 2 := by
                ring
            _ ≤ lam ^ 2 * Z om ⟨s, ha.trans hs.1, hs.2.trans ht⟩ y ^ 2 *
                  (L * ((t - a) / ((2 ^ m : ℕ) : ℝ))) ^ 2 :=
                mul_le_mul_of_nonneg_left hsq_le (by positivity)
            _ = lam ^ 2 * L ^ 2 * ((t - a) / ((2 ^ m : ℕ) : ℝ)) ^ 2 *
                  Z om ⟨s, ha.trans hs.1, hs.2.trans ht⟩ y ^ 2 := by ring
        · rw [dite_eq_right fun hc ↦ hy hc.2]
          have hy_gt : 2 * R < |y| := by
            rw [mem_Icc, not_and_or, not_le, not_le] at hy
            rcases hy with h1 | h2
            · rw [abs_of_neg (by linarith)]; linarith
            · rw [abs_of_pos (by linarith)]; linarith
          dsimp only [HaR]
          rw [dite_eq_left hs, (hsupp_all _ y hy_gt).1, (hsupp_all _ y hy_gt).1]
          simp
      · rw [hgrid_ev.2 hs, dite_eq_right fun hc ↦ hs hc.1]
        dsimp only [HaR]; rw [dite_eq_right hs]; simp
    have hdiff_lp : MemLp (fun p : (ℝ × ℝ) × Ω ↦ Hm m p.1 p.2 - HaR p.1 p.2) 2 (ν.prod μ) :=
      (hHm_pred m).memLp.sub hHaR_lp
    have hlint : ∫⁻ p, ENNReal.ofReal ((Hm m p.1 p.2 - HaR p.1 p.2) ^ 2) ∂(ν.prod μ) ≤
        ENNReal.ofReal (C_err * ((1 / 4 : ℝ) ^ m)) := by
      have hm_sq : AEMeasurable (fun p : (ℝ × ℝ) × Ω ↦
          ENNReal.ofReal ((Hm m p.1 p.2 - HaR p.1 p.2) ^ 2)) (ν.prod μ) :=
        (hdiff_lp.aestronglyMeasurable.aemeasurable.pow_const 2).ennreal_ofReal
      rw [lintegral_prod _ hm_sq]
      dsimp only [ν]; rw [posHalfLineSpaceTimeMeasure_def]
      rw [lintegral_prod _ hm_sq.lintegral_prod_right']
      let c_step : ℝ := lam ^ 2 * L ^ 2 * ((t - a) / ((2 ^ m : ℕ) : ℝ)) ^ 2 * Mloc
      have hc_nn : 0 ≤ c_step := by positivity
      have hsy : ∀ s ∈ Ioi (0 : ℝ), ∀ y : ℝ,
          ∫⁻ om, ENNReal.ofReal ((Hm m (s, y) om - HaR (s, y) om) ^ 2) ∂μ ≤
            (Ioc a t).indicator (fun _ ↦ (Icc (-(2 * R)) (2 * R)).indicator
              (fun _ ↦ ENNReal.ofReal c_step) y) s := fun s _ y ↦ by
        by_cases hs : s ∈ Ioc a t
        · rw [indicator_of_mem hs]
          by_cases hy : y ∈ Icc (-(2 * R)) (2 * R)
          · rw [indicator_of_mem hy]
            have hZ_loc := hMloc ⟨s, ha.trans hs.1, hs.2.trans ht⟩ y hs.1.le (abs_le.mpr hy)
            have hdom : ∀ om, ENNReal.ofReal ((Hm m (s, y) om - HaR (s, y) om) ^ 2) ≤
                ENNReal.ofReal ((lam ^ 2 * L ^ 2 * ((t - a) / ((2 ^ m : ℕ) : ℝ)) ^ 2) *
                  (Z om ⟨s, ha.trans hs.1, hs.2.trans ht⟩ y) ^ 2) := fun om ↦ by
              refine ENNReal.ofReal_le_ofReal ?_
              have := hpt_bd s y om; rwa [dite_eq_left ⟨hs, hy⟩] at this
            calc ∫⁻ om, ENNReal.ofReal ((Hm m (s, y) om - HaR (s, y) om) ^ 2) ∂μ
                ≤ ∫⁻ om, ENNReal.ofReal ((lam ^ 2 * L ^ 2 * ((t - a) / ((2 ^ m : ℕ) : ℝ)) ^ 2) *
                    (Z om ⟨s, ha.trans hs.1, hs.2.trans ht⟩ y) ^ 2) ∂μ := lintegral_mono hdom
              _ = ENNReal.ofReal ((lam ^ 2 * L ^ 2 * ((t - a) / ((2 ^ m : ℕ) : ℝ)) ^ 2) *
                    ∫ om, (Z om ⟨s, ha.trans hs.1, hs.2.trans ht⟩ y) ^ 2 ∂μ) := by
                  rw [← ofReal_integral_eq_lintegral_ofReal
                    (hZ_loc.1.integrable_sq.const_mul _) (.of_forall fun _ ↦ by positivity),
                    integral_const_mul]
              _ ≤ ENNReal.ofReal c_step := ENNReal.ofReal_le_ofReal
                    (mul_le_mul_of_nonneg_left hZ_loc.2 (by positivity))
          · rw [indicator_of_notMem hy]
            have h0 : ∀ om, (Hm m (s, y) om - HaR (s, y) om) ^ 2 = 0 := fun om ↦
              le_antisymm (by have := hpt_bd s y om; rwa [dite_eq_right fun hc ↦ hy hc.2] at this)
                (sq_nonneg _)
            simp [h0]
        · rw [indicator_of_notMem hs]
          have h0 : ∀ om, (Hm m (s, y) om - HaR (s, y) om) ^ 2 = 0 := fun om ↦
            le_antisymm (by have := hpt_bd s y om; rwa [dite_eq_right fun hc ↦ hs hc.1] at this)
              (sq_nonneg _)
          simp [h0]
      calc ∫⁻ s in Ioi (0 : ℝ), ∫⁻ y : ℝ,
              ∫⁻ om, ENNReal.ofReal ((Hm m (s, y) om - HaR (s, y) om) ^ 2) ∂μ
          ≤ ∫⁻ s in Ioi (0 : ℝ), ∫⁻ y : ℝ,
              (Ioc a t).indicator (fun _ ↦ (Icc (-(2 * R)) (2 * R)).indicator
                (fun _ ↦ ENNReal.ofReal c_step) y) s :=
            setLIntegral_mono' measurableSet_Ioi fun s hs ↦ lintegral_mono fun y ↦ hsy s hs y
        _ = ENNReal.ofReal (C_err * ((1 / 4 : ℝ) ^ m)) := by
            have hinner : ∀ s : ℝ, ∫⁻ y : ℝ,
                (Ioc a t).indicator (fun _ ↦ (Icc (-(2 * R)) (2 * R)).indicator
                  (fun _ ↦ ENNReal.ofReal c_step) y) s =
                (Ioc a t).indicator (fun _ ↦ ENNReal.ofReal c_step * ENNReal.ofReal (4 * R)) s :=
              fun s ↦ by
                by_cases hs : s ∈ Ioc a t
                · simp_rw [indicator_of_mem hs]
                  rw [lintegral_indicator measurableSet_Icc, setLIntegral_const, Real.volume_Icc,
                    show 2 * R - -(2 * R) = 4 * R by ring]
                · simp_rw [indicator_of_notMem hs]; exact lintegral_zero
            simp_rw [hinner]
            rw [lintegral_indicator measurableSet_Ioc, setLIntegral_const,
              Measure.restrict_apply measurableSet_Ioc,
              inter_eq_self_of_subset_left (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi ha.le)),
              Real.volume_Ioc, ← ENNReal.ofReal_mul hc_nn, ← ENNReal.ofReal_mul (by positivity)]
            congr 1; dsimp only [c_step, C_err]
            have hpow : (((2 ^ m : ℕ) : ℝ) ^ 2)⁻¹ = (1 / 4 : ℝ) ^ m := by
              push_cast; rw [one_div, inv_pow, ← pow_mul, mul_comm m 2, pow_mul]; norm_num
            rw [div_pow, div_eq_mul_inv, hpow]; ring
    have hof := ofReal_integral_eq_lintegral_ofReal hdiff_lp.integrable_sq
      (.of_forall fun _ ↦ sq_nonneg _)
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (hof.symm ▸ hlint)
  have hHm_tend0 : Tendsto (fun m ↦ ∫ p, (Hm m p.1 p.2 - HaR p.1 p.2) ^ 2 ∂(ν.prod μ))
      atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) hHm_diff_sq
      (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
        (by norm_num : (1 / 4 : ℝ) < 1)).const_mul C_err)
  have hHaR_pred : IsLinePredictableWalshIntegrand μ ℱ T HaR :=
    isLinePredictableWalshIntegrand_of_tendsto_L2 hHm_pred hHaR_lp hHm_tend0
  refine ⟨hHaR_pred, ?_⟩
  -- Almost sure convergence J (Hm m) → J HaR via summable O(4^{-m}) L² error
  have hJ_ae_tend : ∀ᵐ om ∂μ, Tendsto (fun m ↦ J (Hm m) om) atTop (𝓝 (J HaR om)) := by
    have hJ_sq : ∀ m, ∫ om, (J (Hm m) om - J HaR om) ^ 2 ∂μ ≤ C_err * (1 / 4 : ℝ) ^ m := fun m ↦ by
      have hisom := (hJ.isometry (Hm m - HaR) ((hHm_pred m).sub hHaR_pred)).2.2
      have hcongr : ∫ om, (J (Hm m) om - J HaR om) ^ 2 ∂μ = ∫ om, (J (Hm m - HaR) om) ^ 2 ∂μ :=
        integral_congr_ae ((hJ.map_sub (hHm_pred m) hHaR_pred).mono fun om h ↦ by
          dsimp only; have : J (Hm m - HaR) om = J (Hm m) om - J HaR om := h; rw [this])
      rw [hcongr, hisom]; exact hHm_diff_sq m
    have hmeas : ∀ m, AEMeasurable (fun om ↦ ENNReal.ofReal ((J (Hm m) om - J HaR om) ^ 2)) μ :=
      fun m ↦ ((((hJ.isometry _ (hHm_pred m)).1.sub
        (hJ.isometry _ hHaR_pred).1).aestronglyMeasurable.aemeasurable.pow_const 2).ennreal_ofReal)
    have htsum_lt : ∫⁻ om, ∑' m : ℕ, ENNReal.ofReal ((J (Hm m) om - J HaR om) ^ 2) ∂μ < ⊤ := by
      rw [lintegral_tsum hmeas]
      calc ∑' m : ℕ, ∫⁻ om, ENNReal.ofReal ((J (Hm m) om - J HaR om) ^ 2) ∂μ
          ≤ ∑' m : ℕ, ENNReal.ofReal (C_err * (1 / 4 : ℝ) ^ m) := by
            refine tsum_le_tsum fun m ↦ ?_
            have hint : Integrable (fun om ↦ (J (Hm m) om - J HaR om) ^ 2) μ :=
              ((hJ.isometry _ (hHm_pred m)).1.sub (hJ.isometry _ hHaR_pred).1).integrable_sq
            rw [← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ sq_nonneg _)]
            exact ENNReal.ofReal_le_ofReal (hJ_sq m)
        _ = ENNReal.ofReal (∑' m : ℕ, C_err * (1 / 4 : ℝ) ^ m) :=
            (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
              ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left C_err)).symm
        _ < ⊤ := ENNReal.ofReal_lt_top
    have htsum_aem : AEMeasurable
        (fun om ↦ ∑' m : ℕ, ENNReal.ofReal ((J (Hm m) om - J HaR om) ^ 2)) μ := by
      have heq : (fun om ↦ ∑' m : ℕ, ENNReal.ofReal ((J (Hm m) om - J HaR om) ^ 2)) =
          fun om ↦ ⨆ s : Finset ℕ, ∑ m ∈ s, ENNReal.ofReal ((J (Hm m) om - J HaR om) ^ 2) := by
        ext om; exact tsum_eq_iSup_sum
      rw [heq]; exact AEMeasurable.iSup fun s ↦ Finset.aemeasurable_fun_sum s fun m _ ↦ hmeas m
    filter_upwards [ae_lt_top' htsum_aem htsum_lt.ne] with om hom
    have hsum : Summable (fun m : ℕ ↦ (J (Hm m) om - J HaR om) ^ 2) := by
      refine summable_of_sum_le (fun _ ↦ sq_nonneg _)
        (c := (∑' m : ℕ, ENNReal.ofReal ((J (Hm m) om - J HaR om) ^ 2)).toReal) fun s ↦ ?_
      have hle : ∑ m ∈ s, ENNReal.ofReal ((J (Hm m) om - J HaR om) ^ 2) ≤
          ∑' m : ℕ, ENNReal.ofReal ((J (Hm m) om - J HaR om) ^ 2) := sum_le_tsum s
      rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _] at hle
      exact (ENNReal.ofReal_le_iff_le_toReal hom.ne).mp hle
    have hsq0 : Tendsto (fun m ↦ (J (Hm m) om - J HaR om) ^ 2) atTop (𝓝 0) :=
      hsum.tendsto_atTop_zero
    have habs0 : Tendsto (fun m ↦ |J (Hm m) om - J HaR om|) atTop (𝓝 0) := by
      simpa [Real.sqrt_sq_eq_abs, Real.sqrt_zero] using hsq0.sqrt
    simpa [Metric.tendsto_atTop, Real.dist_eq] using habs0
  -- Exact telescoping + Heine–Cantor remainder for every ω
  let LHS : Ω → ℝ := fun om ↦
    lineSpatialPairing (Z om ⟨t, ha.trans_le hat, ht⟩) (truncHeatPhi α t δ x R t) -
    lineSpatialPairing (Z om ⟨a, ha, hat.trans ht⟩) (truncHeatPhi α t δ x R a) -
    ∫ s in a..t, lineSpatialPairing
      (if hs : s ∈ Ioc (0 : ℝ) T then Z om ⟨s, hs⟩ else 0) (truncHeatErr α t δ x R s)
  let Rem := truncDuhamelRem α a t δ x R ha hat ht Z
  have htel : ∀ m om, LHS om = (∑ k : Fin (2 ^ m),
      shePosLinearMartingale α (grid m k.val) Z (truncHeatPhi α t δ x R (grid m (k.val + 1)))
        (grid m (k.val + 1)) om) + Rem m om :=
    step1_trunc_pathwise_tel hα ha hat ht hδ hR
  have hRem_tend : ∀ om, Tendsto (fun m ↦ Rem m om) atTop (𝓝 0) :=
    step1_trunc_rem_tendsto hα ha hat_lt ht hδ hR
  -- Countable intersection over m : ℕ of a.e. martingale-representation equality
  have hLHS_ae_all : ∀ᵐ om ∂μ, ∀ m : ℕ, LHS om = J (Hm m) om + Rem m om := by
    rw [ae_all_iff]
    intro m
    have hsum_ae : (fun om ↦ ∑ k : Fin (2 ^ m),
        shePosLinearMartingale α (grid m k.val) Z (truncHeatPhi α t δ x R (grid m (k.val + 1)))
          (grid m (k.val + 1)) om) =ᵐ[μ] J (Hm m) := by
      have h1 : ∀ᵐ om ∂μ, ∀ k : Fin (2 ^ m),
          shePosLinearMartingale α (grid m k.val) Z (truncHeatPhi α t δ x R (grid m (k.val + 1)))
            (grid m (k.val + 1)) om = J (Hpiece m k) om :=
        ae_all_iff.mpr fun k ↦ (hHpiece_rep m k).2
      have h2 := hJ.map_finset_sum Finset.univ fun k _ ↦ (hHpiece_rep m k).1
      filter_upwards [h1, h2] with om h1o h2o
      rw [h2o]; exact Finset.sum_congr rfl fun k _ ↦ h1o k
    filter_upwards [hsum_ae] with om hom
    rw [htel m om, hom]
  filter_upwards [hLHS_ae_all, hJ_ae_tend] with om hall htend
  have hconst : Tendsto (fun _ : ℕ ↦ LHS om) atTop (𝓝 (LHS om)) := tendsto_const_nhds
  have hrhs : Tendsto (fun m ↦ J (Hm m) om + Rem m om) atTop (𝓝 (J HaR om + 0)) :=
    htend.add (hRem_tend om)
  rw [add_zero] at hrhs
  have hcongr : (fun _ : ℕ ↦ LHS om) = fun m ↦ J (Hm m) om + Rem m om := funext hall
  rw [hcongr] at hconst
  exact tendsto_nhds_unique hconst hrhs

end Step1TruncatedDuhamel


end ProbabilityTheory
