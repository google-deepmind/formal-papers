module

public import PaperLib.Analysis.Normed.LipschitzFreeP.PMetricSpace
public import PaperLib.Analysis.MetricGraph.RealTree

import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Quantitative Lipschitz Extension from Real Trees into `p`-Banach Spaces

This module establishes the quantitative Lipschitz extension theorem from arbitrary subsets of a
real tree (`Metric.IsRealTree`) into any `p`-Banach space (`PaperLib.NormedSpace.IsPBanachSpace`,
`0 < p ≤ 1`), proved unconditionally under standard Lean axioms via a locally finite dyadic
tent-and-height partition of unity and `0`-thin geodesic segment components.

## Main declarations

* `Metric.IsRealTree.bimaTreeExtensionConst`: explicit quantitative Lipschitz extension factor
  `(16 : ℝ) ^ (1 / p) * 36` (`bimaTreeExtensionConst_def`, `bimaTreeExtensionConst_apply`,
  `bimaTreeExtensionConst_pos`, `one_le_bimaTreeExtensionConst`).
* `Metric.IsRealTree.exists_lipschitz_extension_pBanach`,
  `Metric.IsRealTree.exists_lipschitz_extension_pBanach_const`: every `L`-Lipschitz map from a
  subset `S ⊆ T` of a real tree `T` into a `p`-Banach space `X` (`0 < p ≤ 1`) extends to a globally
  `((16 : ℝ) ^ (1 / p) * 36 * L)`-Lipschitz map `F : T → X` agreeing with `f` on `S`.
* `Metric.IsRealTree.exists_lipschitz_extension_real_pair_pBanach`,
  `Metric.IsRealTree.exists_lipschitz_extension_real_pair_ellHalfTwo`: nontrivial positive
  extension witnesses on `ℝ` (`IsRealTree ℝ`) from `{0, 1}` into arbitrary `p`-Banach spaces and
  $\ell^{1/2}_2$ achieving Lipschitz constant `L` (and in particular `7 * 12 ^ (1 / p - 1) * L`).

## References

* Y. Benyamini and J. Lindenstrauss, *Geometric Nonlinear Functional Analysis*, Vol. 1, Amer.
  Math. Soc. Colloq. Publ. **48**, 1999, DOI `10.1090/coll/048`.
* J. R. Lee and A. Naor, *Extending Lipschitz functions via random metric partitions*, Invent.
  Math. **160** (2005), no. 1, 59–95, DOI `10.1007/s00222-004-0400-5`.
* F. Albiac and N. J. Kalton, *Lipschitz structure of quasi-Banach spaces*, Israel J. Math.
  **170** (2009), 317–335, DOI `10.1007/s11856-009-0031-z`.
* A. Brudnyi and Y. Brudnyi, *Methods of Geometric Analysis in Extension and Trace Problems*,
  Monogr. Math. **102**, Birkhäuser/Springer, Basel, 2011, DOI `10.1007/978-3-0348-0209-3`.
-/

public section

open Filter Finset Function Set
open scoped Topology

namespace Metric.IsRealTree

/-! ### 1. Quantitative Extension Constant -/

/-- Quantitative Lipschitz extension constant `(16 : ℝ) ^ (1 / p) * 36` for extending Lipschitz
maps from subsets of real trees into `p`-Banach spaces (`0 < p ≤ 1`). -/
noncomputable def bimaTreeExtensionConst (p : ℝ) : ℝ := (16 : ℝ) ^ (1 / p) * 36

theorem bimaTreeExtensionConst_def :
    bimaTreeExtensionConst = fun p : ℝ ↦ (16 : ℝ) ^ (1 / p) * 36 := by rfl

@[simp, grind =]
theorem bimaTreeExtensionConst_apply (p : ℝ) :
    bimaTreeExtensionConst p = (16 : ℝ) ^ (1 / p) * 36 := by rfl

/-- Strict positivity of `bimaTreeExtensionConst p` for every `p : ℝ`. -/
theorem bimaTreeExtensionConst_pos (p : ℝ) : 0 < bimaTreeExtensionConst p := by
  rw [bimaTreeExtensionConst_apply]; positivity

/-- Lower bound `1 ≤ bimaTreeExtensionConst p` for `0 < p`. -/
theorem one_le_bimaTreeExtensionConst {p : ℝ} (hp0 : 0 < p) : 1 ≤ bimaTreeExtensionConst p := by
  rw [bimaTreeExtensionConst_apply]
  linarith [Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 16) (one_div_pos.mpr hp0).le]

/-! ### 2. Closure Extension into `p`-Banach Spaces -/

private lemma exists_closure_lipschitz_extension {M X : Type*} [MetricSpace M]
    [AddCommGroup X] [Module ℝ X] [Norm X] {p : ℝ} (hp0 : 0 < p)
    (hX : PaperLib.NormedSpace.IsPBanachSpace X p) {S : Set M} {L : ℝ} (hL : 0 ≤ L) {f : M → X}
    (hf : ∀ u ∈ S, ∀ v ∈ S, ‖f u - f v‖ ≤ L * dist u v) :
    ∃ g : M → X, Set.EqOn g f S ∧
      ∀ u ∈ closure S, ∀ v ∈ closure S, ‖g u - g v‖ ≤ L * dist u v := by
  classical
  have hseq_all : ∀ x ∈ closure S, ∃ u : ℕ → M, (∀ n, u n ∈ S) ∧
      Filter.Tendsto (fun n ↦ dist (u n) x) Filter.atTop (𝓝 0) := fun x hx ↦ by
    choose u huS hud using fun n : ℕ ↦
      Metric.mem_closure_iff.mp hx (1 / ((n : ℝ) + 1)) (by positivity)
    exact ⟨u, huS, squeeze_zero (fun _ ↦ dist_nonneg)
      (fun n ↦ by rw [dist_comm]; exact (hud n).le) tendsto_one_div_add_atTop_nhds_zero_nat⟩
  have hlim_all : ∀ x ∈ closure S, ∃ l : X, ∀ (u : ℕ → M), (∀ n, u n ∈ S) →
      Filter.Tendsto (fun n ↦ dist (u n) x) Filter.atTop (𝓝 0) →
      NormedSpace.QuasiTendsto (fun n ↦ f (u n)) l := fun x hx ↦ by
    obtain ⟨u₀, hu₀S, hu₀_tend⟩ := hseq_all x hx
    have hqc : NormedSpace.IsQuasiCauchy (fun n ↦ f (u₀ n)) := by
      rw [NormedSpace.isQuasiCauchy_iff]; intro ε hε
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hu₀_tend (ε / (2 * (L + 1))) (by positivity)
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      have hdm : dist (u₀ m) x < ε / (2 * (L + 1)) := by
        simpa [Real.dist_0_eq_abs, abs_of_nonneg dist_nonneg] using hN m hm
      have hdn : dist (u₀ n) x < ε / (2 * (L + 1)) := by
        simpa [Real.dist_0_eq_abs, abs_of_nonneg dist_nonneg] using hN n hn
      have hmn : dist (u₀ m) (u₀ n) < ε / (L + 1) := by
        have hsum : ε / (2 * (L + 1)) + ε / (2 * (L + 1)) = ε / (L + 1) := by field_simp; ring
        linarith [dist_triangle_right (u₀ m) (u₀ n) x]
      calc ‖f (u₀ m) - f (u₀ n)‖ ≤ (L + 1) * dist (u₀ m) (u₀ n) :=
            (hf _ (hu₀S m) _ (hu₀S n)).trans (mul_le_mul_of_nonneg_right (by linarith) dist_nonneg)
        _ < (L + 1) * (ε / (L + 1)) := mul_lt_mul_of_pos_left hmn (by positivity)
        _ = ε := mul_div_cancel₀ ε (by positivity)
    obtain ⟨l, hl⟩ := (NormedSpace.isQuasiComplete_iff X).mp hX.isQuasiComplete _ hqc
    refine ⟨l, fun u huS hu_tend ↦ hX.isQuasiNorm.quasiTendsto_iff_forall_lt.mpr fun ε hε ↦ ?_⟩
    let K := (2 : ℝ) ^ (1 / p - 1)
    have hK : 0 < K := hX.isQuasiNorm.pos
    obtain ⟨N₁, hN₁⟩ := hX.isQuasiNorm.quasiTendsto_iff_forall_lt.mp hl (ε / (2 * K))
      (by positivity)
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hu₀_tend (ε / (4 * K * (L + 1))) (by positivity)
    obtain ⟨N₃, hN₃⟩ := Metric.tendsto_atTop.mp hu_tend (ε / (4 * K * (L + 1))) (by positivity)
    refine ⟨max N₁ (max N₂ N₃), fun n hn ↦ ?_⟩
    have hd0 : dist (u₀ n) x < ε / (4 * K * (L + 1)) := by
      simpa [Real.dist_0_eq_abs, abs_of_nonneg dist_nonneg] using
        hN₂ n ((le_max_left _ _).trans ((le_max_right _ _).trans hn))
    have hd1 : dist (u n) x < ε / (4 * K * (L + 1)) := by
      simpa [Real.dist_0_eq_abs, abs_of_nonneg dist_nonneg] using
        hN₃ n ((le_max_right _ _).trans ((le_max_right _ _).trans hn))
    have htri : dist (u n) (u₀ n) < ε / (2 * K * (L + 1)) := by
      have hsum : ε / (4 * K * (L + 1)) + ε / (4 * K * (L + 1)) = ε / (2 * K * (L + 1)) := by
        have : K ≠ 0 := hK.ne'; field_simp; ring
      linarith [dist_triangle_right (u n) (u₀ n) x]
    have hdiff : ‖f (u n) - f (u₀ n)‖ < ε / (2 * K) :=
      calc ‖f (u n) - f (u₀ n)‖ ≤ (L + 1) * dist (u n) (u₀ n) :=
            (hf _ (huS n) _ (hu₀S n)).trans (mul_le_mul_of_nonneg_right (by linarith) dist_nonneg)
        _ < (L + 1) * (ε / (2 * K * (L + 1))) := mul_lt_mul_of_pos_left htri (by positivity)
        _ = ε / (2 * K) := by field_simp
    calc ‖f (u n) - l‖ ≤ K * (‖f (u n) - f (u₀ n)‖ + ‖f (u₀ n) - l‖) :=
          hX.isQuasiNorm.norm_sub_le_sub_add_sub _ _ _
      _ < K * (ε / (2 * K) + ε / (2 * K)) :=
          mul_lt_mul_of_pos_left (add_lt_add hdiff (hN₁ n ((le_max_left _ _).trans hn))) hK
      _ = ε := by field_simp; ring
  let g : M → X := fun x ↦ if hx : x ∈ closure S then (hlim_all x hx).choose else f x
  refine ⟨g, fun x hxS ↦ ?_, fun x hx y hy ↦ ?_⟩
  · have hxcl : x ∈ closure S := subset_closure hxS
    rw [show g x = (hlim_all x hxcl).choose from dite_eq_left_of_eq_true (eq_true hxcl)]
    exact hX.isQuasiNorm.eq_of_quasiTendsto
      ((hlim_all x hxcl).choose_spec (fun _ ↦ x) (fun _ ↦ hxS) (by simp))
      (NormedSpace.QuasiTendsto.const hX.norm_zero (f x))
  · rw [show g x = (hlim_all x hx).choose from dite_eq_left_of_eq_true (eq_true hx),
      show g y = (hlim_all y hy).choose from dite_eq_left_of_eq_true (eq_true hy)]
    set lx := (hlim_all x hx).choose; set ly := (hlim_all y hy).choose
    obtain ⟨ux, huxS, hux_t⟩ := hseq_all x hx
    obtain ⟨uy, huyS, huy_t⟩ := hseq_all y hy
    have hfx := (hlim_all x hx).choose_spec ux huxS hux_t
    have hfy := (hlim_all y hy).choose_spec uy huyS huy_t
    suffices hpow : ‖lx - ly‖ ^ p ≤ (L * dist x y) ^ p by
      have hle := Real.rpow_le_rpow (Real.rpow_nonneg (hX.norm_nonneg _) p) hpow
        (one_div_pos.mpr hp0).le
      rwa [← Real.rpow_mul (hX.norm_nonneg _), ← Real.rpow_mul (mul_nonneg hL dist_nonneg),
        mul_one_div_cancel hp0.ne', Real.rpow_one, Real.rpow_one] at hle
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨N₁, hN₁⟩ := hX.isQuasiNorm.quasiTendsto_iff_forall_lt.mp hfx
      ((ε / 3) ^ (1 / p)) (Real.rpow_pos_of_pos (by positivity) _)
    obtain ⟨N₂, hN₂⟩ := hX.isQuasiNorm.quasiTendsto_iff_forall_lt.mp hfy
      ((ε / 3) ^ (1 / p)) (Real.rpow_pos_of_pos (by positivity) _)
    have hd_xy : Filter.Tendsto (fun n ↦ dist (ux n) (uy n)) Filter.atTop (𝓝 (dist x y)) := by
      refine Metric.tendsto_atTop.mpr fun η hη ↦ ?_
      obtain ⟨M₁, hM₁⟩ := Metric.tendsto_atTop.mp hux_t (η / 2) (by positivity)
      obtain ⟨M₂, hM₂⟩ := Metric.tendsto_atTop.mp huy_t (η / 2) (by positivity)
      refine ⟨max M₁ M₂, fun n hn ↦ ?_⟩
      have d1 : dist (ux n) x < η / 2 := by
        simpa [Real.dist_0_eq_abs, abs_of_nonneg dist_nonneg] using
          hM₁ n ((le_max_left _ _).trans hn)
      have d2 : dist (uy n) y < η / 2 := by
        simpa [Real.dist_0_eq_abs, abs_of_nonneg dist_nonneg] using
          hM₂ n ((le_max_right _ _).trans hn)
      rw [Real.dist_eq, abs_lt]
      have t1 := dist_triangle4 (ux n) x y (uy n); have t2 := dist_triangle4 x (ux n) (uy n) y
      rw [dist_comm y (uy n)] at t1; rw [dist_comm x (ux n)] at t2
      exact ⟨by linarith, by linarith⟩
    have hdist_tend : Filter.Tendsto (fun n ↦ (L * dist (ux n) (uy n)) ^ p)
        Filter.atTop (𝓝 ((L * dist x y) ^ p)) :=
      ((continuous_const.mul continuous_id).tendsto (dist x y) |>.comp hd_xy).rpow_const
        (Or.inr hp0.le)
    obtain ⟨N₃, hN₃⟩ := Metric.tendsto_atTop.mp hdist_tend (ε / 3) (by positivity)
    let n := max N₁ (max N₂ N₃)
    have hrpow_eps : (((ε / 3) ^ (1 / p))) ^ p = ε / 3 := by
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hp0.ne', Real.rpow_one]
    have hb1 : ‖lx - f (ux n)‖ ^ p < ε / 3 := by
      rw [hX.norm_sub_rev, ← hrpow_eps]
      exact Real.rpow_lt_rpow (hX.norm_nonneg _) (hN₁ n (le_max_left _ _)) hp0
    have hb2 : ‖f (uy n) - ly‖ ^ p < ε / 3 := by
      rw [← hrpow_eps]
      exact Real.rpow_lt_rpow (hX.norm_nonneg _)
        (hN₂ n ((le_max_left _ _).trans (le_max_right _ _))) hp0
    have hb3 : ‖f (ux n) - f (uy n)‖ ^ p < (L * dist x y) ^ p + ε / 3 := by
      have hle := Real.rpow_le_rpow (hX.norm_nonneg _) (hf _ (huxS n) _ (huyS n)) hp0.le
      have hlt := hN₃ n ((le_max_right _ _).trans (le_max_right _ _))
      rw [Real.dist_eq] at hlt; linarith [(abs_lt.mp hlt).2]
    have htri : ‖lx - ly‖ ^ p ≤
        ‖lx - f (ux n)‖ ^ p + ‖f (ux n) - f (uy n)‖ ^ p + ‖f (uy n) - ly‖ ^ p := by
      rw [show lx - ly = (lx - f (ux n)) + (f (ux n) - f (uy n)) + (f (uy n) - ly) by abel]
      exact (hX.norm_add_rpow_le _ _).trans (add_le_add (hX.norm_add_rpow_le _ _) le_rfl)
    linarith

/-! ### 3. Dyadic Tent and Height Partitions of Unity -/

private noncomputable def dyadicTent (t : ℝ) : ℝ := max 0 (min (2 * t - 1) (2 - t))

private lemma dyadicTent_nonneg (t : ℝ) : 0 ≤ dyadicTent t := le_max_left 0 _

private lemma dyadicTent_le_one (t : ℝ) : dyadicTent t ≤ 1 := by
  unfold dyadicTent; refine max_le zero_le_one ?_
  rcases le_total t 1 with ht | ht
  · exact (min_le_left _ _).trans (by linarith)
  · exact (min_le_right _ _).trans (by linarith)

private lemma dyadicTent_pos_iff {t : ℝ} : 0 < dyadicTent t ↔ 1 / 2 < t ∧ t < 2 := by
  unfold dyadicTent; rw [lt_max_iff]; simp only [lt_irrefl, false_or, lt_min_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

private lemma dyadicTent_lipschitz (s t : ℝ) : |dyadicTent s - dyadicTent t| ≤ 2 * |s - t| := by
  unfold dyadicTent
  have h1 := abs_max_sub_max_le_max 0 (min (2 * s - 1) (2 - s)) 0 (min (2 * t - 1) (2 - t))
  rw [sub_self, abs_zero] at h1
  have h2 := abs_min_sub_min_le_max (2 * s - 1) (2 - s) (2 * t - 1) (2 - t)
  have ha : |(2 * s - 1) - (2 * t - 1)| = 2 * |s - t| := by
    rw [show (2 * s - 1) - (2 * t - 1) = 2 * (s - t) by ring, abs_mul, abs_of_nonneg zero_le_two]
  have hb : |(2 - s) - (2 - t)| ≤ 2 * |s - t| := by
    rw [show (2 - s) - (2 - t) = -(s - t) by ring, abs_neg]; linarith [abs_nonneg (s - t)]
  exact (h1.trans (max_le (by positivity) h2)).trans (max_le ha.le hb)

private noncomputable def dyadicIdx (d : ℝ) : ℤ := ⌊Real.logb 2 d⌋

private lemma dyadicIdx_bounds {d : ℝ} (hd : 0 < d) :
    (2 : ℝ) ^ dyadicIdx d ≤ d ∧ d < (2 : ℝ) ^ (dyadicIdx d + 1) := by
  have h1 := Real.rpow_le_rpow_of_exponent_le one_le_two (Int.floor_le (Real.logb 2 d))
  rw [Real.rpow_intCast, Real.rpow_logb two_pos one_lt_two.ne' hd] at h1
  have h2 := Real.rpow_lt_rpow_of_exponent_lt one_lt_two (Int.lt_floor_add_one (Real.logb 2 d))
  rw [Real.rpow_logb two_pos one_lt_two.ne' hd] at h2
  exact ⟨h1, by exact_mod_cast h2⟩

private lemma dyadicTent_eq_zero_of_ne_pair {d : ℝ} (hd : 0 < d) {k : ℤ}
    (hk0 : k ≠ dyadicIdx d) (hk1 : k ≠ dyadicIdx d + 1) :
    dyadicTent (d / (2 : ℝ) ^ k) = 0 := by
  obtain ⟨hlo, hhi⟩ := dyadicIdx_bounds hd
  unfold dyadicTent; refine max_eq_left ?_
  rcases lt_or_gt_of_ne hk0 with hlt | hgt
  · have hkpow := zpow_le_zpow_right₀ (a := (2 : ℝ)) one_le_two (Int.add_one_le_iff.mpr hlt)
    rw [zpow_add_one₀ two_ne_zero] at hkpow
    have hge : 2 ≤ d / (2 : ℝ) ^ k := (le_div_iff₀ (zpow_pos two_pos k)).mpr (by linarith)
    exact (min_le_right _ _).trans (by linarith)
  · have hkpow := zpow_le_zpow_right₀ (a := (2 : ℝ)) one_le_two (by omega : dyadicIdx d + 2 ≤ k)
    have hsplit : (2 : ℝ) ^ (dyadicIdx d + 2) = 2 * (2 : ℝ) ^ (dyadicIdx d + 1) := by
      rw [show dyadicIdx d + 2 = (dyadicIdx d + 1) + 1 by ring, zpow_add_one₀ two_ne_zero]; ring
    have hle : d / (2 : ℝ) ^ k ≤ 1 / 2 := (div_le_iff₀ (zpow_pos two_pos k)).mpr (by linarith)
    exact (min_le_left _ _).trans (by linarith)

private lemma dyadicTent_pair_sum {d : ℝ} (hd : 0 < d) :
    dyadicTent (d / (2 : ℝ) ^ dyadicIdx d) +
      dyadicTent (d / (2 : ℝ) ^ (dyadicIdx d + 1)) = 1 := by
  obtain ⟨hlo, hhi⟩ := dyadicIdx_bounds hd
  have hkpos : 0 < (2 : ℝ) ^ dyadicIdx d := zpow_pos two_pos _
  rw [zpow_add_one₀ two_ne_zero] at hhi ⊢
  have ht1 : 1 ≤ d / (2 : ℝ) ^ dyadicIdx d := (one_le_div hkpos).mpr hlo
  have ht2 : d / (2 : ℝ) ^ dyadicIdx d ≤ 2 := (div_le_iff₀ hkpos).mpr (by linarith)
  rw [div_mul_eq_div_div]; unfold dyadicTent
  rw [min_eq_right (by linarith), max_eq_right (by linarith),
    show 2 * (d / (2 : ℝ) ^ dyadicIdx d / 2) - 1 = d / (2 : ℝ) ^ dyadicIdx d - 1 by ring,
    min_eq_left (by linarith), max_eq_right (by linarith)]
  ring

private noncomputable def heightHat (u : ℝ) : ℝ := max 0 (1 - |u|)

private lemma heightHat_nonneg (u : ℝ) : 0 ≤ heightHat u := le_max_left 0 _

private lemma heightHat_le_one (u : ℝ) : heightHat u ≤ 1 :=
  max_le zero_le_one (by linarith [abs_nonneg u])

private lemma heightHat_pos_iff {u : ℝ} : 0 < heightHat u ↔ |u| < 1 := by
  unfold heightHat; rw [lt_max_iff]; simp only [lt_irrefl, false_or, sub_pos]

private lemma heightHat_lipschitz (u v : ℝ) : |heightHat u - heightHat v| ≤ |u - v| := by
  unfold heightHat
  have h1 := abs_max_sub_max_le_max 0 (1 - |u|) 0 (1 - |v|)
  rw [sub_self, abs_zero] at h1
  have h2 : |(1 - |u|) - (1 - |v|)| ≤ |u - v| := by
    rw [show (1 - |u|) - (1 - |v|) = -(|u| - |v|) by ring, abs_neg]
    exact abs_abs_sub_abs_le_abs_sub u v
  exact h1.trans (max_le (abs_nonneg _) h2)

private lemma heightHat_eq_zero_of_ne_pair (r : ℝ) {m : ℤ}
    (hm0 : m ≠ ⌊r⌋) (hm1 : m ≠ ⌊r⌋ + 1) : heightHat (r - m) = 0 := by
  unfold heightHat; refine max_eq_left ?_
  have hlo : (⌊r⌋ : ℝ) ≤ r := Int.floor_le r
  have hhi : r < (⌊r⌋ : ℝ) + 1 := Int.lt_floor_add_one r
  rcases lt_or_gt_of_ne hm0 with hlt | hgt
  · have hmle : (m : ℝ) + 1 ≤ (⌊r⌋ : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
    linarith [(by linarith : 1 ≤ r - m).trans (le_abs_self _)]
  · have hmge : (⌊r⌋ : ℝ) + 2 ≤ (m : ℝ) := by exact_mod_cast (by omega : ⌊r⌋ + 2 ≤ m)
    linarith [(by linarith : 1 ≤ -(r - m)).trans (neg_le_abs _)]

private lemma heightHat_pair_sum (r : ℝ) :
    heightHat (r - (⌊r⌋ : ℝ)) + heightHat (r - ((⌊r⌋ + 1 : ℤ) : ℝ)) = 1 := by
  unfold heightHat
  have hlo : (⌊r⌋ : ℝ) ≤ r := Int.floor_le r
  have hhi : r < (⌊r⌋ : ℝ) + 1 := Int.lt_floor_add_one r
  push_cast
  rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith),
    max_eq_right (by linarith), max_eq_right (by linarith)]
  ring

private noncomputable def activeGrid (d h : ℝ) : Finset (ℤ × ℤ) :=
  (({dyadicIdx d, dyadicIdx d + 1} : Finset ℤ).sigma fun k ↦
    ({⌊(5 / 2 : ℝ) * h / (2 : ℝ) ^ k⌋, ⌊(5 / 2 : ℝ) * h / (2 : ℝ) ^ k⌋ + 1} : Finset ℤ)).image
      fun p ↦ (p.1, p.2)

private lemma card_activeGrid_le_four (d h : ℝ) : (activeGrid d h).card ≤ 4 := by
  unfold activeGrid; refine Finset.card_image_le.trans ?_; rw [Finset.card_sigma]
  calc ∑ k ∈ ({dyadicIdx d, dyadicIdx d + 1} : Finset ℤ),
        ({⌊(5 / 2 : ℝ) * h / (2 : ℝ) ^ k⌋,
          ⌊(5 / 2 : ℝ) * h / (2 : ℝ) ^ k⌋ + 1} : Finset ℤ).card
      ≤ ∑ _k ∈ ({dyadicIdx d, dyadicIdx d + 1} : Finset ℤ), 2 :=
        Finset.sum_le_sum fun _ _ ↦ Finset.card_le_two
    _ = ({dyadicIdx d, dyadicIdx d + 1} : Finset ℤ).card * 2 := by
        rw [Finset.sum_const, smul_eq_mul]
    _ ≤ 2 * 2 := Nat.mul_le_mul_right 2 Finset.card_le_two

private noncomputable def gridWeight (d h : ℝ) (km : ℤ × ℤ) : ℝ :=
  dyadicTent (d / (2 : ℝ) ^ km.1) * heightHat ((5 / 2 : ℝ) * h / (2 : ℝ) ^ km.1 - km.2)

private lemma gridWeight_nonneg (d h : ℝ) (km : ℤ × ℤ) : 0 ≤ gridWeight d h km :=
  mul_nonneg (dyadicTent_nonneg _) (heightHat_nonneg _)

private lemma gridWeight_le_one (d h : ℝ) (km : ℤ × ℤ) : gridWeight d h km ≤ 1 := by
  unfold gridWeight
  exact (mul_le_mul (dyadicTent_le_one _) (heightHat_le_one _)
    (heightHat_nonneg _) zero_le_one).trans_eq (one_mul 1)

private lemma gridWeight_pos_bounds {d h : ℝ} {km : ℤ × ℤ} (hw : 0 < gridWeight d h km) :
    (2 : ℝ) ^ km.1 < 2 * d ∧ d < 2 * (2 : ℝ) ^ km.1 ∧
      ((km.2 : ℝ) - 1) * (2 : ℝ) ^ km.1 < (5 / 2 : ℝ) * h ∧
      (5 / 2 : ℝ) * h < ((km.2 : ℝ) + 1) * (2 : ℝ) ^ km.1 := by
  unfold gridWeight at hw
  have hpos1 : 0 < dyadicTent (d / (2 : ℝ) ^ km.1) := by
    by_contra hle
    rw [le_antisymm (not_lt.mp hle) (dyadicTent_nonneg _), zero_mul] at hw; exact lt_irrefl 0 hw
  have hpos2 : 0 < heightHat ((5 / 2 : ℝ) * h / (2 : ℝ) ^ km.1 - km.2) := by
    by_contra hle
    rw [le_antisymm (not_lt.mp hle) (heightHat_nonneg _), mul_zero] at hw; exact lt_irrefl 0 hw
  have hkpos : 0 < (2 : ℝ) ^ km.1 := zpow_pos two_pos km.1
  obtain ⟨hd1, hd2⟩ := dyadicTent_pos_iff.mp hpos1
  obtain ⟨hh1, hh2⟩ := abs_lt.mp (heightHat_pos_iff.mp hpos2)
  have hd1' := (lt_div_iff₀ hkpos).mp hd1
  exact ⟨by linarith, (div_lt_iff₀ hkpos).mp hd2,
    (lt_div_iff₀ hkpos).mp (by linarith), (div_lt_iff₀ hkpos).mp (by linarith)⟩

private lemma gridWeight_eq_zero_of_notMem_activeGrid {d : ℝ} (hd : 0 < d) (h : ℝ)
    {km : ℤ × ℤ} (hnot : km ∉ activeGrid d h) : gridWeight d h km = 0 := by
  unfold gridWeight
  by_cases hk : km.1 ∈ ({dyadicIdx d, dyadicIdx d + 1} : Finset ℤ)
  · have hm : km.2 ∉ ({⌊(5 / 2 : ℝ) * h / (2 : ℝ) ^ km.1⌋,
        ⌊(5 / 2 : ℝ) * h / (2 : ℝ) ^ km.1⌋ + 1} : Finset ℤ) := fun hm_in ↦
      hnot (Finset.mem_image.mpr ⟨⟨km.1, km.2⟩, Finset.mem_sigma.mpr ⟨hk, hm_in⟩, rfl⟩)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
    rw [heightHat_eq_zero_of_ne_pair ((5 / 2 : ℝ) * h / (2 : ℝ) ^ km.1) hm.1 hm.2, mul_zero]
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    rw [dyadicTent_eq_zero_of_ne_pair hd hk.1 hk.2, zero_mul]

private lemma sum_gridWeight_superset {d : ℝ} (hd : 0 < d) (h : ℝ)
    {Γ : Finset (ℤ × ℤ)} (hsub : activeGrid d h ⊆ Γ) : ∑ km ∈ Γ, gridWeight d h km = 1 := by
  rw [← Finset.sum_subset hsub (fun _ _ hnot ↦ gridWeight_eq_zero_of_notMem_activeGrid hd h hnot)]
  unfold activeGrid gridWeight
  rw [Finset.sum_image (fun p _ q _ hpq ↦ by
    rcases p with ⟨k₁, m₁⟩; rcases q with ⟨k₂, m₂⟩
    rcases Prod.mk.inj hpq with ⟨rfl, rfl⟩; rfl), Finset.sum_sigma]
  have hinner : ∀ k : ℤ, ∑ m ∈ ({⌊(5 / 2 : ℝ) * h / (2 : ℝ) ^ k⌋,
      ⌊(5 / 2 : ℝ) * h / (2 : ℝ) ^ k⌋ + 1} : Finset ℤ),
      dyadicTent (d / (2 : ℝ) ^ k) * heightHat ((5 / 2 : ℝ) * h / (2 : ℝ) ^ k - m) =
      dyadicTent (d / (2 : ℝ) ^ k) := fun k ↦ by
    rw [Finset.sum_pair (by omega), ← mul_add,
      heightHat_pair_sum ((5 / 2 : ℝ) * h / (2 : ℝ) ^ k), mul_one]
  simp_rw [hinner]; rw [Finset.sum_pair (by omega)]; exact dyadicTent_pair_sum hd

private lemma gridWeight_lipschitz (d₁ h₁ d₂ h₂ : ℝ) (km : ℤ × ℤ) :
    |gridWeight d₁ h₁ km - gridWeight d₂ h₂ km| ≤
      (2 * |d₁ - d₂| + (5 / 2 : ℝ) * |h₁ - h₂|) / (2 : ℝ) ^ km.1 := by
  unfold gridWeight
  set φ₁ := dyadicTent (d₁ / (2 : ℝ) ^ km.1); set φ₂ := dyadicTent (d₂ / (2 : ℝ) ^ km.1)
  set ψ₁ := heightHat ((5 / 2 : ℝ) * h₁ / (2 : ℝ) ^ km.1 - km.2)
  set ψ₂ := heightHat ((5 / 2 : ℝ) * h₂ / (2 : ℝ) ^ km.1 - km.2)
  have hkpos : 0 < (2 : ℝ) ^ km.1 := zpow_pos two_pos km.1
  have hφ : |φ₁ - φ₂| ≤ 2 * |d₁ - d₂| / (2 : ℝ) ^ km.1 :=
    (dyadicTent_lipschitz _ _).trans_eq (by rw [← sub_div, abs_div, abs_of_pos hkpos]; ring)
  have hψ : |ψ₁ - ψ₂| ≤ (5 / 2 : ℝ) * |h₁ - h₂| / (2 : ℝ) ^ km.1 :=
    (heightHat_lipschitz _ _).trans_eq (by
      rw [show ((5 / 2 : ℝ) * h₁ / (2 : ℝ) ^ km.1 - (km.2 : ℝ)) -
          ((5 / 2 : ℝ) * h₂ / (2 : ℝ) ^ km.1 - km.2) =
          (5 / 2 : ℝ) * (h₁ - h₂) / (2 : ℝ) ^ km.1 by ring,
        abs_div, abs_of_pos hkpos, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 5 / 2)])
  calc |φ₁ * ψ₁ - φ₂ * ψ₂| = |(φ₁ - φ₂) * ψ₁ + φ₂ * (ψ₁ - ψ₂)| := by ring_nf
    _ ≤ |(φ₁ - φ₂) * ψ₁| + |φ₂ * (ψ₁ - ψ₂)| := abs_add_le _ _
    _ = |φ₁ - φ₂| * ψ₁ + φ₂ * |ψ₁ - ψ₂| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (heightHat_nonneg _),
          abs_of_nonneg (dyadicTent_nonneg _)]
    _ ≤ |φ₁ - φ₂| * 1 + 1 * |ψ₁ - ψ₂| :=
        add_le_add (mul_le_mul_of_nonneg_left (heightHat_le_one _) (abs_nonneg _))
          (mul_le_mul_of_nonneg_right (dyadicTent_le_one _) (abs_nonneg _))
    _ ≤ (2 * |d₁ - d₂| + (5 / 2 : ℝ) * |h₁ - h₂|) / (2 : ℝ) ^ km.1 := by
        rw [add_div]; linarith

/-! ### 4. Geodesic Cell Components and Diameter Bound on Real Trees -/

section RealTreeCells

variable {T : Type*} [MetricSpace T]

private def dyadicShellCell (S : Set T) (r₀ : T) (km : ℤ × ℤ) : Set T :=
  {z : T | Metric.infDist z S < (7 / 3 : ℝ) * (2 : ℝ) ^ km.1 ∧
    ((2 / 5 : ℝ) * (km.2 : ℝ) - 11 / 15) * (2 : ℝ) ^ km.1 < dist r₀ z ∧
    dist r₀ z < ((2 / 5 : ℝ) * (km.2 : ℝ) + 11 / 15) * (2 : ℝ) ^ km.1}

private lemma mem_dyadicShellCell_of_gridWeight_pos {S : Set T} {r₀ x : T} {km : ℤ × ℤ}
    (hw : 0 < gridWeight (Metric.infDist x S) (dist r₀ x) km) :
    x ∈ dyadicShellCell S r₀ km := by
  obtain ⟨_, hd2, hh1, hh2⟩ := gridWeight_pos_bounds hw
  have hkpos : 0 < (2 : ℝ) ^ km.1 := zpow_pos two_pos km.1
  exact ⟨by linarith, by linarith, by linarith⟩

private lemma metricSegment_subset_dyadicShellCell_of_dist_lt {S : Set T} {r₀ x y : T}
    {km : ℤ × ℤ} (hwx : 0 < gridWeight (Metric.infDist x S) (dist r₀ x) km)
    (hwy : 0 < gridWeight (Metric.infDist y S) (dist r₀ y) km)
    (hxy : dist x y < max (Metric.infDist x S) (Metric.infDist y S) / 3) :
    Metric.metricSegment T x y ⊆ dyadicShellCell S r₀ km := by
  obtain ⟨_, hdx2, hhx1, hhx2⟩ := gridWeight_pos_bounds hwx
  obtain ⟨_, hdy2, hhy1, hhy2⟩ := gridWeight_pos_bounds hwy
  have hxy_lt : dist x y < (2 / 3 : ℝ) * (2 : ℝ) ^ km.1 := by linarith [max_lt hdx2 hdy2]
  intro z hz
  have hz_seg := Metric.mem_metricSegment_iff.mp hz
  rcases le_total (dist x z) (dist z y) with hle | hle
  · have hxz : dist x z ≤ (1 / 3 : ℝ) * (2 : ℝ) ^ km.1 := by
      linarith [dist_nonneg (x := x) (y := z)]
    have hd2 := Metric.infDist_le_infDist_add_dist (x := z) (y := x) (s := S)
    have hr1 := dist_triangle r₀ x z; have hr2 := dist_triangle r₀ z x
    rw [dist_comm z x] at hd2 hr2; exact ⟨by linarith, by linarith, by linarith⟩
  · have hzy : dist z y ≤ (1 / 3 : ℝ) * (2 : ℝ) ^ km.1 := by
      linarith [dist_nonneg (x := z) (y := y)]
    have hd2 := Metric.infDist_le_infDist_add_dist (x := z) (y := y) (s := S)
    have hr1 := dist_triangle r₀ y z; have hr2 := dist_triangle r₀ z y
    rw [dist_comm y z] at hr1; exact ⟨by linarith, by linarith, by linarith⟩

variable [IsRealTree T]

private lemma exists_tripod_median (r₀ x y : T) :
    ∃ m₀ : T, m₀ ∈ Metric.metricSegment T r₀ x ∧
      m₀ ∈ Metric.metricSegment T r₀ y ∧ m₀ ∈ Metric.metricSegment T x y := by
  let g := (dist r₀ x + dist r₀ y - dist x y) / 2
  have htri_xy : dist x y ≤ dist r₀ x + dist r₀ y := by
    simpa [dist_comm x r₀] using dist_triangle x r₀ y
  have htri_rx : dist r₀ x ≤ dist r₀ y + dist x y := by
    simpa [dist_comm x y] using dist_triangle r₀ y x
  let m₀ := pointAtDist r₀ x ⟨g, by dsimp only [g]; linarith,
    by dsimp only [g]; linarith [dist_triangle r₀ x y]⟩
  have hdm₀_r : dist r₀ m₀ = g := dist_left_pointAtDist r₀ x _
  have hdm₀_x : dist m₀ x = dist r₀ x - g := dist_pointAtDist_right r₀ x _
  have hgp : dist r₀ x + dist r₀ y - dist x y = 2 * g := by dsimp only [g]; ring
  have hdm₀_y : dist m₀ y ≤ dist r₀ y - g := by
    rcases le_max_iff.mp (four_point_ineq m₀ y r₀ x) with h | h
    · linarith [dist_comm m₀ r₀, dist_comm y x]
    · linarith [dist_comm y r₀]
  exact ⟨m₀, pointAtDist_mem_metricSegment r₀ x _,
    Metric.mem_metricSegment_iff.mpr (by linarith [dist_triangle r₀ m₀ y]),
    Metric.mem_metricSegment_iff.mpr (by linarith [dist_triangle x m₀ y, dist_comm x m₀])⟩

private lemma dist_lt_zpow_of_metricSegment_subset_dyadicShellCell {S : Set T}
    {r₀ x y : T} {km : ℤ × ℤ} (hsub : Metric.metricSegment T x y ⊆ dyadicShellCell S r₀ km) :
    dist x y < (44 / 15 : ℝ) * (2 : ℝ) ^ km.1 := by
  have hx := hsub (Metric.left_mem_metricSegment x y)
  have hy := hsub (Metric.right_mem_metricSegment x y)
  obtain ⟨m₀, hm₀_rx, hm₀_ry, hm₀_xy⟩ := exists_tripod_median r₀ x y
  have hm₀ := hsub hm₀_xy; have hxy := Metric.mem_metricSegment_iff.mp hm₀_xy
  rw [dist_comm x m₀] at hxy
  linarith [Metric.mem_metricSegment_iff.mp hm₀_rx, Metric.mem_metricSegment_iff.mp hm₀_ry,
    hx.2.2, hy.2.2, hm₀.2.1]

private def cellRel (S : Set T) (r₀ : T) (km : ℤ × ℤ) (a b : dyadicShellCell S r₀ km) : Prop :=
  Metric.metricSegment T a.val b.val ⊆ dyadicShellCell S r₀ km

private def cellSetoid (S : Set T) (r₀ : T) (km : ℤ × ℤ) :
    Setoid (dyadicShellCell S r₀ km) where
  r := cellRel S r₀ km
  iseqv := {
    refl := fun a ↦ by
      rw [cellRel, Metric.metricSegment_self]; exact Set.singleton_subset_iff.mpr a.property
    symm := fun hab ↦ by rwa [cellRel, Metric.metricSegment_comm]
    trans := fun {a b c} hab hbc ↦
      (metricSegment_subset_union a.val b.val c.val).trans (Set.union_subset hab hbc)
  }

private noncomputable def cellAnchor {S : Set T} (hS : S.Nonempty) (r₀ : T) (km : ℤ × ℤ)
    (c : Quotient (cellSetoid S r₀ km)) : T :=
  Classical.choose ((Metric.infDist_lt_iff hS).mp (Classical.choose
      (Quotient.exists_rep c)).property.1)

private lemma cellAnchor_mem_and_dist_lt {S : Set T} (hS : S.Nonempty) (r₀ : T) (km : ℤ × ℤ)
    (a : dyadicShellCell S r₀ km) :
    cellAnchor hS r₀ km (Quotient.mk (cellSetoid S r₀ km) a) ∈ S ∧
      dist a.val (cellAnchor hS r₀ km (Quotient.mk (cellSetoid S r₀ km) a)) <
        (79 / 15 : ℝ) * (2 : ℝ) ^ km.1 := by
  let c := Quotient.mk (cellSetoid S r₀ km) a
  let b := Classical.choose (Quotient.exists_rep c)
  have hab : dist a.val b.val < (44 / 15 : ℝ) * (2 : ℝ) ^ km.1 :=
    dist_lt_zpow_of_metricSegment_subset_dyadicShellCell ((cellSetoid S r₀ km).iseqv.symm
      (Quotient.exact (Classical.choose_spec (Quotient.exists_rep c))))
  obtain ⟨hs_mem, hs_dist⟩ := Classical.choose_spec ((Metric.infDist_lt_iff hS).mp b.property.1)
  have hanchor_eq : cellAnchor hS r₀ km c =
      Classical.choose ((Metric.infDist_lt_iff hS).mp b.property.1) := rfl
  refine ⟨hanchor_eq ▸ hs_mem, ?_⟩
  rw [hanchor_eq]
  linarith [dist_triangle a.val b.val (Classical.choose
      ((Metric.infDist_lt_iff hS).mp b.property.1))]

private noncomputable def pointAnchor {S : Set T} (hS : S.Nonempty) (r₀ x : T)
    (km : ℤ × ℤ) : T :=
  if hw : 0 < gridWeight (Metric.infDist x S) (dist r₀ x) km then
    cellAnchor hS r₀ km
      (Quotient.mk (cellSetoid S r₀ km) ⟨x, mem_dyadicShellCell_of_gridWeight_pos hw⟩)
  else r₀

private lemma pointAnchor_mem {S : Set T} (hS : S.Nonempty) {r₀ : T} (hr₀ : r₀ ∈ S)
    (x : T) (km : ℤ × ℤ) : pointAnchor hS r₀ x km ∈ S := by
  unfold pointAnchor; split_ifs with hw
  · exact (cellAnchor_mem_and_dist_lt hS r₀ km ⟨x, mem_dyadicShellCell_of_gridWeight_pos hw⟩).1
  · exact hr₀

private lemma dist_pointAnchor_lt_of_gridWeight_pos {S : Set T} (hS : S.Nonempty) (r₀ x : T)
    {km : ℤ × ℤ} (hw : 0 < gridWeight (Metric.infDist x S) (dist r₀ x) km) :
    dist x (pointAnchor hS r₀ x km) < (79 / 15 : ℝ) * (2 : ℝ) ^ km.1 := by
  rw [show pointAnchor hS r₀ x km = cellAnchor hS r₀ km
      (Quotient.mk (cellSetoid S r₀ km) ⟨x, mem_dyadicShellCell_of_gridWeight_pos hw⟩) from
    dite_eq_left_of_eq_true (eq_true hw)]
  exact (cellAnchor_mem_and_dist_lt hS r₀ km ⟨x, mem_dyadicShellCell_of_gridWeight_pos hw⟩).2

private lemma dist_pointAnchor_lt_mul_infDist {S : Set T} (hS : S.Nonempty) (r₀ x : T)
    {km : ℤ × ℤ} (hw : 0 < gridWeight (Metric.infDist x S) (dist r₀ x) km) :
    dist x (pointAnchor hS r₀ x km) < (158 / 15 : ℝ) * Metric.infDist x S := by
  linarith [dist_pointAnchor_lt_of_gridWeight_pos hS r₀ x hw, (gridWeight_pos_bounds hw).1]

private lemma pointAnchor_eq_of_dist_lt {S : Set T} (hS : S.Nonempty) (r₀ x y : T)
    {km : ℤ × ℤ} (hwx : 0 < gridWeight (Metric.infDist x S) (dist r₀ x) km)
    (hwy : 0 < gridWeight (Metric.infDist y S) (dist r₀ y) km)
    (hxy : dist x y < max (Metric.infDist x S) (Metric.infDist y S) / 3) :
    pointAnchor hS r₀ x km = pointAnchor hS r₀ y km := by
  rw [show pointAnchor hS r₀ x km = cellAnchor hS r₀ km
        (Quotient.mk (cellSetoid S r₀ km) ⟨x, mem_dyadicShellCell_of_gridWeight_pos hwx⟩) from
      dite_eq_left_of_eq_true (eq_true hwx),
    show pointAnchor hS r₀ y km = cellAnchor hS r₀ km
        (Quotient.mk (cellSetoid S r₀ km) ⟨y, mem_dyadicShellCell_of_gridWeight_pos hwy⟩) from
      dite_eq_left_of_eq_true (eq_true hwy)]
  exact congrArg (cellAnchor hS r₀ km)
    (Quotient.sound (metricSegment_subset_dyadicShellCell_of_dist_lt hwx hwy hxy))

end RealTreeCells

/-! ### 5. Extension from Closed Subsets and Main Quantitative Theorem -/

section ClosedSubsetExtension

private lemma finite_sum_rpow_le_card_mul {ι : Type*} {p M : ℝ} (hp0 : 0 < p)
    (Γ : Finset ι) {g : ι → ℝ} (hg0 : ∀ i ∈ Γ, 0 ≤ g i) (hg : ∀ i ∈ Γ, g i ≤ M) :
    ∑ i ∈ Γ, g i ^ p ≤ (Γ.card : ℝ) * M ^ p := by
  calc ∑ i ∈ Γ, g i ^ p ≤ ∑ _i ∈ Γ, M ^ p :=
        Finset.sum_le_sum fun i hi ↦ Real.rpow_le_rpow (hg0 i hi) (hg i hi) hp0.le
    _ = (Γ.card : ℝ) * M ^ p := by rw [Finset.sum_const, nsmul_eq_mul]

private lemma norm_le_of_rpow_le_mul {X : Type*} [Norm X] {p A M : ℝ} (hp0 : 0 < p)
    (hX0 : ∀ v : X, 0 ≤ ‖v‖) (hA : 0 ≤ A) (hM : 0 ≤ M) {v : X}
    (hle : ‖v‖ ^ p ≤ A * M ^ p) : ‖v‖ ≤ A ^ (1 / p) * M := by
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (hX0 v) p) hle (one_div_pos.mpr hp0).le
  rwa [← Real.rpow_mul (hX0 v), mul_one_div_cancel hp0.ne', Real.rpow_one,
    Real.mul_rpow hA (Real.rpow_nonneg hM p), ← Real.rpow_mul hM,
    mul_one_div_cancel hp0.ne', Real.rpow_one] at hpow

private lemma exists_lipschitz_extension_closed_pBanach {T X : Type*} [MetricSpace T]
    [IsRealTree T] [AddCommGroup X] [Module ℝ X] [Norm X] {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hX : PaperLib.NormedSpace.IsPBanachSpace X p) {S : Set T} (hS_closed : IsClosed S)
    (hS : S.Nonempty) {L : ℝ} (hL : 0 ≤ L) {f : T → X}
    (hf : ∀ u ∈ S, ∀ v ∈ S, ‖f u - f v‖ ≤ L * dist u v) :
    ∃ F : T → X, Set.EqOn F f S ∧
      ∀ x y : T, ‖F x - F y‖ ≤ (16 : ℝ) ^ (1 / p) * 36 * L * dist x y := by
  classical
  let r₀ : T := hS.some; have hr₀ : r₀ ∈ S := hS.some_mem
  let w : T → ℤ × ℤ → ℝ := fun x km ↦ gridWeight (Metric.infDist x S) (dist r₀ x) km
  let Γx : T → Finset (ℤ × ℤ) := fun x ↦ activeGrid (Metric.infDist x S) (dist r₀ x)
  let F : T → X := fun x ↦
    if x ∈ S then f x else ∑ km ∈ Γx x, w x km • f (pointAnchor hS r₀ x km)
  have h16_ge16 : (16 : ℝ) ≤ (16 : ℝ) ^ (1 / p) := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 16) ((one_le_div hp0).mpr hp1)
  have hC1 : (1 : ℝ) ≤ (16 : ℝ) ^ (1 / p) * 36 := by linarith
  have hrpow_le_16 : ∀ a : ℝ, 0 ≤ a → a ≤ 16 → a ^ (1 / p) ≤ (16 : ℝ) ^ (1 / p) :=
    fun a ha0 ha ↦ Real.rpow_le_rpow ha0 ha (one_div_pos.mpr hp0).le
  have hdiff_vs_S : ∀ x ∉ S, ∀ s ∈ S, ∀ Γ : Finset (ℤ × ℤ), Γx x ⊆ Γ →
      F x - f s = ∑ km ∈ Γ, w x km • (f (pointAnchor hS r₀ x km) - f s) := by
    intro x hx s _ Γ hsub
    have hδx : 0 < Metric.infDist x S := (hS_closed.notMem_iff_infDist_pos hS).mp hx
    have hFx : F x = ∑ km ∈ Γ, w x km • f (pointAnchor hS r₀ x km) := by
      rw [show F x = ∑ km ∈ Γx x, w x km • f (pointAnchor hS r₀ x km) from
        ite_eq_right_iff.mpr fun h ↦ (hx h).elim]
      exact Finset.sum_subset hsub fun km _ hnot ↦ by
        dsimp only [w]; rw [gridWeight_eq_zero_of_notMem_activeGrid hδx _ hnot, zero_smul]
    have hfs : f s = ∑ km ∈ Γ, w x km • f s := by
      rw [← Finset.sum_smul, sum_gridWeight_superset hδx (dist r₀ x) hsub, one_smul]
    conv_lhs => rw [hFx, hfs]
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ (smul_sub _ _ _).symm
  have hrpow_vs_S : ∀ z ∉ S, ∀ sz ∈ S, ∀ B : ℝ, 0 ≤ B →
      (158 / 15 : ℝ) * Metric.infDist z S + dist z sz ≤ B →
      ‖F z - f sz‖ ^ p ≤ 4 * (L * B) ^ p := by
    intro z hzS sz hszS B hB hB_bound
    have hLB : 0 ≤ L * B := mul_nonneg hL hB
    have hterm : ∀ km ∈ Γx z, ‖w z km • (f (pointAnchor hS r₀ z km) - f sz)‖ ≤ L * B := by
      intro km _; rw [hX.norm_smul, abs_of_nonneg (gridWeight_nonneg _ _ _)]
      by_cases hw : 0 < w z km
      · have htri := dist_triangle (pointAnchor hS r₀ z km) z sz
        rw [dist_comm (pointAnchor hS r₀ z km) z] at htri
        have hd_as : dist (pointAnchor hS r₀ z km) sz ≤ B := by
          linarith [dist_pointAnchor_lt_mul_infDist hS r₀ z hw]
        exact (mul_le_mul (gridWeight_le_one _ _ _) (hf _ (pointAnchor_mem hS hr₀ z km) sz hszS)
          (hX.norm_nonneg _) zero_le_one).trans (by linarith [mul_le_mul_of_nonneg_left hd_as hL])
      · have hw0 : w z km = 0 := le_antisymm (not_lt.mp hw) (gridWeight_nonneg _ _ _)
        dsimp only [w] at hw0; rw [hw0, zero_mul]; exact hLB
    rw [hdiff_vs_S z hzS sz hszS (Γx z) Finset.Subset.rfl]
    exact (hX.norm_sum_rpow_le _ _).trans ((finite_sum_rpow_le_card_mul hp0 _
      (fun _ _ ↦ hX.norm_nonneg _) hterm).trans (mul_le_mul_of_nonneg_right
        (by exact_mod_cast card_activeGrid_le_four (Metric.infDist z S) (dist r₀ z))
        (Real.rpow_nonneg hLB p)))
  have hpoint_vs_S : ∀ x ∉ S, ∀ s ∈ S,
      ‖F x - f s‖ ≤ (16 : ℝ) ^ (1 / p) * 36 * L * dist x s := by
    intro x hx s hs
    have hrpow : ‖F x - f s‖ ^ p ≤ 4 * (L * (12 * dist x s)) ^ p :=
      hrpow_vs_S x hx s hs (12 * dist x s) (by positivity)
        (by linarith [Metric.infDist_le_dist_of_mem hs (x := x), dist_nonneg (x := x) (y := s)])
    have h4_16 := hrpow_le_16 4 (by norm_num) (by norm_num)
    calc ‖F x - f s‖
        ≤ (4 : ℝ) ^ (1 / p) * (L * (12 * dist x s)) :=
          norm_le_of_rpow_le_mul hp0 hX.norm_nonneg (by norm_num) (by positivity) hrpow
      _ = ((4 : ℝ) ^ (1 / p) * 12) * (L * dist x s) := by ring
      _ ≤ ((16 : ℝ) ^ (1 / p) * 36) * (L * dist x s) :=
          mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hL dist_nonneg)
      _ = (16 : ℝ) ^ (1 / p) * 36 * L * dist x s := by ring
  have houtside_ordered : ∀ x y : T, x ∉ S → y ∉ S →
      Metric.infDist x S ≤ Metric.infDist y S →
      ‖F x - F y‖ ≤ (16 : ℝ) ^ (1 / p) * 36 * L * dist x y := by
    intro x y hxS hyS hδ_le
    have hδx : 0 < Metric.infDist x S := (hS_closed.notMem_iff_infDist_pos hS).mp hxS
    have hδy : 0 < Metric.infDist y S := (hS_closed.notMem_iff_infDist_pos hS).mp hyS
    have hM_nn : 0 ≤ 36 * L * dist x y := by positivity
    rcases le_or_gt (max (Metric.infDist x S) (Metric.infDist y S) / 3) (dist x y) with
      hfar | hnear
    · obtain ⟨sx, hsxS, hdsx⟩ := (Metric.infDist_lt_iff hS).mp
        (by linarith : Metric.infDist x S < (10 / 9 : ℝ) * Metric.infDist x S)
      obtain ⟨sy, hsyS, hdsy⟩ := (Metric.infDist_lt_iff hS).mp
        (by linarith : Metric.infDist y S < (10 / 9 : ℝ) * Metric.infDist y S)
      have hδy_le3 : Metric.infDist y S ≤ 3 * dist x y := by
        linarith [le_max_right (Metric.infDist x S) (Metric.infDist y S)]
      have hδx_le3 : Metric.infDist x S ≤ 3 * dist x y := hδ_le.trans hδy_le3
      have hrpow_x : ‖F x - f sx‖ ^ p ≤ 4 * (36 * L * dist x y) ^ p := by
        rw [show 36 * L * dist x y = L * (36 * dist x y) by ring]
        exact hrpow_vs_S x hxS sx hsxS (36 * dist x y) (by positivity) (by linarith)
      have hrpow_y : ‖f sy - F y‖ ^ p ≤ 4 * (36 * L * dist x y) ^ p := by
        rw [hX.norm_sub_rev, show 36 * L * dist x y = L * (36 * dist x y) by ring]
        exact hrpow_vs_S y hyS sy hsyS (36 * dist x y) (by positivity) (by linarith)
      have hdsxy : dist sx sy ≤ 36 * dist x y := by
        have htri1 := dist_triangle sx x y; rw [dist_comm sx x] at htri1
        linarith [dist_triangle sx y sy, dist_nonneg (x := x) (y := y)]
      have hrpow_s : ‖f sx - f sy‖ ^ p ≤ (36 * L * dist x y) ^ p :=
        Real.rpow_le_rpow (hX.norm_nonneg _)
          ((hf sx hsxS sy hsyS).trans ((mul_le_mul_of_nonneg_left hdsxy hL).trans_eq (by ring)))
          hp0.le
      have htotal_rpow : ‖F x - F y‖ ^ p ≤ 9 * (36 * L * dist x y) ^ p := by
        rw [show F x - F y = (F x - f sx) + (f sx - f sy) + (f sy - F y) by abel]
        linarith [(hX.norm_add_rpow_le (F x - f sx + (f sx - f sy)) (f sy - F y)).trans
          (add_le_add (hX.norm_add_rpow_le _ _) le_rfl)]
      exact (norm_le_of_rpow_le_mul hp0 hX.norm_nonneg (by norm_num) hM_nn htotal_rpow).trans
        ((mul_le_mul_of_nonneg_right (hrpow_le_16 9 (by norm_num) (by norm_num)) hM_nn).trans_eq
          (by ring))
    · let Γ := Γx x ∪ Γx y
      obtain ⟨s₀, hs₀S, hds₀⟩ := (Metric.infDist_lt_iff hS).mp
        (by linarith : Metric.infDist x S < (61 / 60 : ℝ) * Metric.infDist x S)
      let axy : ℤ × ℤ → T := fun km ↦
        if 0 < w x km then pointAnchor hS r₀ x km else pointAnchor hS r₀ y km
      have hFxFy : F x - F y = ∑ km ∈ Γ, (w x km - w y km) • (f (axy km) - f s₀) := by
        rw [show F x - F y = (F x - f s₀) - (F y - f s₀) by abel,
          hdiff_vs_S x hxS s₀ hs₀S Γ Finset.subset_union_left,
          hdiff_vs_S y hyS s₀ hs₀S Γ Finset.subset_union_right, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun km _ ↦ ?_
        by_cases hwx : 0 < w x km
        · rw [show axy km = pointAnchor hS r₀ x km from ite_eq_left_iff.mpr fun h ↦ (h hwx).elim]
          by_cases hwy : 0 < w y km
          · rw [← pointAnchor_eq_of_dist_lt hS r₀ x y hwx hwy hnear, sub_smul]
          · rw [show w y km = 0 from le_antisymm (not_lt.mp hwy) (gridWeight_nonneg _ _ _),
              zero_smul, sub_zero, sub_zero]
        · rw [show axy km = pointAnchor hS r₀ y km from ite_eq_right_iff.mpr fun h ↦ (hwx h).elim,
            show w x km = 0 from le_antisymm (not_lt.mp hwx) (gridWeight_nonneg _ _ _),
            zero_smul, zero_sub, zero_sub, neg_smul]
      have hterm_le : ∀ km ∈ Γ,
          ‖(w x km - w y km) • (f (axy km) - f s₀)‖ ≤ 36 * L * dist x y := by
        intro km _; rw [hX.norm_smul]
        by_cases hboth : w x km = 0 ∧ w y km = 0
        · rw [hboth.1, hboth.2, sub_self, abs_zero, zero_mul]; exact hM_nn
        · have hpos_or : 0 < w x km ∨ 0 < w y km := by
            by_contra hnone; push Not at hnone
            exact hboth ⟨le_antisymm hnone.1 (gridWeight_nonneg _ _ _),
              le_antisymm hnone.2 (gridWeight_nonneg _ _ _)⟩
          have hkpos : 0 < (2 : ℝ) ^ km.1 := zpow_pos two_pos km.1
          have hw_lip : |w x km - w y km| ≤ (9 / 2 : ℝ) * dist x y / (2 : ℝ) ^ km.1 := by
            have hd_diff : |Metric.infDist x S - Metric.infDist y S| ≤ dist x y :=
              abs_sub_le_iff.mpr
                ⟨by linarith [Metric.infDist_le_infDist_add_dist (x := x) (y := y) (s := S)],
                  by linarith [Metric.infDist_le_infDist_add_dist (x := y) (y := x) (s := S),
                    dist_comm x y]⟩
            have hh_diff : |dist r₀ x - dist r₀ y| ≤ dist x y := by
              rw [dist_comm r₀ x, dist_comm r₀ y]; exact abs_dist_sub_le x y r₀
            exact (gridWeight_lipschitz _ _ _ _ km).trans
              (div_le_div_of_nonneg_right (by linarith) hkpos.le)
          have haxy_mem : axy km ∈ S := by
            dsimp only [axy]; split_ifs <;> exact pointAnchor_mem hS hr₀ _ km
          have haxy_dist : dist (axy km) s₀ ≤ 8 * (2 : ℝ) ^ km.1 := by
            by_cases hwx : 0 < w x km
            · rw [show axy km = pointAnchor hS r₀ x km from
                ite_eq_left_iff.mpr fun h ↦ (h hwx).elim]
              have htri := dist_triangle (pointAnchor hS r₀ x km) x s₀
              rw [dist_comm (pointAnchor hS r₀ x km) x] at htri
              linarith [dist_pointAnchor_lt_of_gridWeight_pos hS r₀ x hwx,
                (gridWeight_pos_bounds hwx).2.1]
            · have hwy : 0 < w y km := hpos_or.resolve_left hwx
              rw [show axy km = pointAnchor hS r₀ y km from
                ite_eq_right_iff.mpr fun h ↦ (hwx h).elim]
              have hdy2 : Metric.infDist y S < 2 * (2 : ℝ) ^ km.1 :=
                (gridWeight_pos_bounds hwy).2.1
              have hxy_lt : dist x y < (2 / 3 : ℝ) * (2 : ℝ) ^ km.1 := by
                linarith [max_eq_right hδ_le]
              have hd_ya := dist_pointAnchor_lt_of_gridWeight_pos hS r₀ y hwy
              have htri1 := dist_triangle (pointAnchor hS r₀ y km) y x
              have htri2 := dist_triangle (pointAnchor hS r₀ y km) x s₀
              rw [dist_comm (pointAnchor hS r₀ y km) y, dist_comm y x] at htri1; linarith
          calc |w x km - w y km| * ‖f (axy km) - f s₀‖
              ≤ ((9 / 2 : ℝ) * dist x y / (2 : ℝ) ^ km.1) * (L * dist (axy km) s₀) :=
                mul_le_mul hw_lip (hf _ haxy_mem s₀ hs₀S) (hX.norm_nonneg _) (by positivity)
            _ ≤ ((9 / 2 : ℝ) * dist x y / (2 : ℝ) ^ km.1) * (L * (8 * (2 : ℝ) ^ km.1)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left haxy_dist hL) (by positivity)
            _ = 36 * L * dist x y := by have : (2 : ℝ) ^ km.1 ≠ 0 := hkpos.ne'; field_simp; ring
      have hrpow_xy : ‖F x - F y‖ ^ p ≤ 8 * (36 * L * dist x y) ^ p := by
        rw [hFxFy]
        have hcard_nat : Γ.card ≤ 8 := (Finset.card_union_le _ _).trans
          (Nat.add_le_add (card_activeGrid_le_four _ _) (card_activeGrid_le_four _ _))
        exact (hX.norm_sum_rpow_le _ _).trans ((finite_sum_rpow_le_card_mul hp0 _
          (fun _ _ ↦ hX.norm_nonneg _) hterm_le).trans
          (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_nat) (Real.rpow_nonneg hM_nn p)))
      exact (norm_le_of_rpow_le_mul hp0 hX.norm_nonneg (by norm_num) hM_nn hrpow_xy).trans
        ((mul_le_mul_of_nonneg_right (hrpow_le_16 8 (by norm_num) (by norm_num)) hM_nn).trans_eq
          (by ring))
  refine ⟨F, fun x hx ↦ ite_eq_left_iff.mpr fun hnot ↦ (hnot hx).elim, fun x y ↦ ?_⟩
  by_cases hxS : x ∈ S
  · by_cases hyS : y ∈ S
    · rw [show F x = f x from ite_eq_left_iff.mpr fun h ↦ (h hxS).elim,
        show F y = f y from ite_eq_left_iff.mpr fun h ↦ (h hyS).elim]
      exact (hf x hxS y hyS).trans (((one_mul _).symm.le.trans
        (mul_le_mul_of_nonneg_right hC1 (mul_nonneg hL dist_nonneg))).trans_eq (by ring))
    · rw [show F x = f x from ite_eq_left_iff.mpr fun h ↦ (h hxS).elim, hX.norm_sub_rev, dist_comm]
      exact hpoint_vs_S y hyS x hxS
  · by_cases hyS : y ∈ S
    · rw [show F y = f y from ite_eq_left_iff.mpr fun h ↦ (h hyS).elim]
      exact hpoint_vs_S x hxS y hyS
    · rcases le_total (Metric.infDist x S) (Metric.infDist y S) with hle | hle
      · exact houtside_ordered x y hxS hyS hle
      · rw [hX.norm_sub_rev, dist_comm]; exact houtside_ordered y x hyS hxS hle

end ClosedSubsetExtension

/-- **Quantitative Lipschitz extension from real trees into `p`-Banach spaces**: for every real
tree `T`, every `p`-Banach space `X` (`0 < p ≤ 1`), every subset `S ⊆ T`, and every `L`-Lipschitz
map `f : T → X` on `S` (`0 ≤ L`), there exists `F : T → X` agreeing with `f` on `S` and satisfying
`‖F x - F y‖ ≤ (16 : ℝ) ^ (1 / p) * 36 * L * dist x y` for all `x, y : T`. -/
theorem exists_lipschitz_extension_pBanach {T X : Type*} [MetricSpace T] [IsRealTree T]
    [AddCommGroup X] [Module ℝ X] [Norm X] {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hX : PaperLib.NormedSpace.IsPBanachSpace X p) {S : Set T} {L : ℝ} (hL : 0 ≤ L) {f : T → X}
    (hf : ∀ u ∈ S, ∀ v ∈ S, ‖f u - f v‖ ≤ L * dist u v) :
    ∃ F : T → X, Set.EqOn F f S ∧
      ∀ x y : T, ‖F x - F y‖ ≤ (16 : ℝ) ^ (1 / p) * 36 * L * dist x y := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · refine ⟨0, Set.eqOn_empty 0 f, fun x y ↦ ?_⟩
    simp only [Pi.zero_apply, sub_self, hX.norm_zero]; positivity
  · obtain ⟨g, hg_eq, hg_lip⟩ := exists_closure_lipschitz_extension hp0 hX hL hf
    obtain ⟨F, hF_eq, hF_lip⟩ := exists_lipschitz_extension_closed_pBanach hp0 hp1 hX
      isClosed_closure hS.closure hL hg_lip
    exact ⟨F, (hF_eq.mono subset_closure).trans hg_eq, hF_lip⟩

/-- Quantitative Lipschitz extension from real trees into `p`-Banach spaces phrased in terms of
`bimaTreeExtensionConst p = (16 : ℝ) ^ (1 / p) * 36`. -/
theorem exists_lipschitz_extension_pBanach_const {T X : Type*} [MetricSpace T] [IsRealTree T]
    [AddCommGroup X] [Module ℝ X] [Norm X] {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hX : PaperLib.NormedSpace.IsPBanachSpace X p) {S : Set T} {L : ℝ} (hL : 0 ≤ L) {f : T → X}
    (hf : ∀ u ∈ S, ∀ v ∈ S, ‖f u - f v‖ ≤ L * dist u v) :
    ∃ F : T → X, Set.EqOn F f S ∧
      ∀ x y : T, ‖F x - F y‖ ≤ bimaTreeExtensionConst p * L * dist x y := by
  simpa only [bimaTreeExtensionConst_apply] using
    exists_lipschitz_extension_pBanach hp0 hp1 hX hL hf

/-! ### 6. Nontrivial Positive Witnesses on `ℝ` and $\ell^{1/2}_2$ -/

/-- **Explicit Lipschitz extension witness on `ℝ` (`IsRealTree ℝ`) into any `p`-Banach space**:
every `L`-Lipschitz map from `{0, 1} ⊆ ℝ` into a `p`-Banach space `X` (`0 < p ≤ 1`) extends via
clamped affine interpolation to a globally `L`-Lipschitz map `F : ℝ → X` (and in particular
satisfies the sharp `7 * 12 ^ (1 / p - 1) * L` bound). -/
theorem exists_lipschitz_extension_real_pair_pBanach {X : Type*} [AddCommGroup X] [Module ℝ X]
    [Norm X] {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hX : PaperLib.NormedSpace.IsPBanachSpace X p)
    {L : ℝ} (hL : 0 ≤ L) {f : ℝ → X}
    (hf : ∀ u ∈ ({0, 1} : Set ℝ), ∀ v ∈ ({0, 1} : Set ℝ), ‖f u - f v‖ ≤ L * dist u v) :
    ∃ F : ℝ → X, Set.EqOn F f ({0, 1} : Set ℝ) ∧
      (∀ x y : ℝ, ‖F x - F y‖ ≤ L * dist x y) ∧
      ∀ x y : ℝ, ‖F x - F y‖ ≤ 7 * (12 : ℝ) ^ (1 / p - 1) * L * dist x y := by
  let clamp : ℝ → ℝ := fun t ↦ max 0 (min 1 t)
  let F : ℝ → X := fun t ↦ f 0 + clamp t • (f 1 - f 0)
  have hclamp_lip : ∀ x y : ℝ, |clamp x - clamp y| ≤ dist x y := fun x y ↦ by
    have h1 := abs_max_sub_max_le_max 0 (min 1 x) 0 (min 1 y)
    have h2 := abs_min_sub_min_le_max 1 x 1 y
    rw [sub_self, abs_zero] at h1 h2; rw [Real.dist_eq]
    exact h1.trans (max_le (abs_nonneg _) (h2.trans (max_le (abs_nonneg _) le_rfl)))
  have hf10 : ‖f 1 - f 0‖ ≤ L := by simpa [Real.dist_eq] using hf 1 (by simp) 0 (by simp)
  have hF_lip : ∀ x y : ℝ, ‖F x - F y‖ ≤ L * dist x y := fun x y ↦ by
    rw [show F x - F y = (clamp x - clamp y) • (f 1 - f 0) by dsimp only [F]; rw [sub_smul]; abel,
      hX.norm_smul, mul_comm L]
    exact mul_le_mul (hclamp_lip x y) hf10 (hX.norm_nonneg _) dist_nonneg
  have hsharp : 1 ≤ 7 * (12 : ℝ) ^ (1 / p - 1) := by
    linarith [Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 12)
      (sub_nonneg.mpr ((one_le_div hp0).mpr hp1))]
  refine ⟨F, fun x hx ↦ by rcases hx with rfl | rfl <;> simp [F, clamp], hF_lip, fun x y ↦ ?_⟩
  calc ‖F x - F y‖ ≤ 1 * (L * dist x y) := by simpa only [one_mul] using hF_lip x y
    _ ≤ (7 * (12 : ℝ) ^ (1 / p - 1)) * (L * dist x y) :=
        mul_le_mul_of_nonneg_right hsharp (mul_nonneg hL dist_nonneg)
    _ = 7 * (12 : ℝ) ^ (1 / p - 1) * L * dist x y := by ring

/-- **Concrete non-normable `(1/2)`-Banach extension witness on `ℝ` into $\ell^{1/2}_2$**:
every `L`-Lipschitz map from `{0, 1} ⊆ ℝ` (`IsRealTree ℝ`) into `NormedSpace.EllHalfTwo` extends
to `F : ℝ → NormedSpace.EllHalfTwo` with Lipschitz constant `L` (and `84 * L` at `p = 1 / 2`). -/
theorem exists_lipschitz_extension_real_pair_ellHalfTwo {L : ℝ} (hL : 0 ≤ L)
    {f : ℝ → NormedSpace.EllHalfTwo}
    (hf : ∀ u ∈ ({0, 1} : Set ℝ), ∀ v ∈ ({0, 1} : Set ℝ), ‖f u - f v‖ ≤ L * dist u v) :
    ∃ F : ℝ → NormedSpace.EllHalfTwo, Set.EqOn F f ({0, 1} : Set ℝ) ∧
      (∀ x y : ℝ, ‖F x - F y‖ ≤ L * dist x y) ∧
      ∀ x y : ℝ, ‖F x - F y‖ ≤ 84 * L * dist x y := by
  obtain ⟨F, hF_eq, hF_lip, hF_sharp⟩ := exists_lipschitz_extension_real_pair_pBanach
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
    PaperLib.NormedSpace.isPBanachSpace_ellHalfTwo hL hf
  have h84 : (7 : ℝ) * (12 : ℝ) ^ ((1 : ℝ) / (1 / 2) - 1) = 84 := by norm_num
  exact ⟨F, hF_eq, hF_lip, fun x y ↦ by have h := hF_sharp x y; rwa [h84] at h⟩

end Metric.IsRealTree
