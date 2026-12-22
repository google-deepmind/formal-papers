/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Interlacing.Wagner

import PaperLib.Analysis.Polynomial.RootLocation
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.Complex.Conformal.Rouche

/-!
# Fell's Common-Interlacer Theorem via Rouché Root Counting

Establishes Fell's common-interlacer characterization (Marcus–Spielman–Srivastava 2015,
Lemma 4.2) over `ℝ[X]` on top of Brändén interlacing (`Polynomial.BrandenInterlaces`),
Obreschkoff coprime factorization, and Rouché complex root counting (`TauCeti.rouche`):

* `Polynomial.exists_common_interlacer_of_pairwise_convex_splits`: every nonempty finite family
  `(f i)_{i ∈ s}` of positive-leading real-rooted polynomials of equal degree `d` whose pairwise
  convex combinations `(1 - t) f i + t f j` (`t ∈ [0, 1]`) all split over `ℝ` admits a monic
  common left interlacer `h` of degree `d - 1` (`1` when `d = 0`).

## Main declarations

* `Polynomial.exists_common_interlacer_of_pairwise_convex_splits`.
-/

public section

open Filter Topology

namespace Polynomial

section FellCommonInterlacer

private lemma natDegree_convexComb_eq {f g : ℝ[X]} {d : ℕ} (hf_deg : f.natDegree = d)
    (hg_deg : g.natDegree = d) (hf_lc : 0 < f.leadingCoeff) (hg_lc : 0 < g.leadingCoeff)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (C (1 - t) * f + C t * g).natDegree = d ∧
      min f.leadingCoeff g.leadingCoeff ≤ (C (1 - t) * f + C t * g).leadingCoeff := by
  set q := C (1 - t) * f + C t * g
  have hle : q.natDegree ≤ d :=
    (natDegree_add_le _ _).trans
      (max_le ((natDegree_C_mul_le _ f).trans hf_deg.le)
        ((natDegree_C_mul_le _ g).trans hg_deg.le))
  have hfd : f.coeff d = f.leadingCoeff := by rw [← hf_deg, coeff_natDegree]
  have hgd : g.coeff d = g.leadingCoeff := by rw [← hg_deg, coeff_natDegree]
  have hcd : q.coeff d = (1 - t) * f.leadingCoeff + t * g.leadingCoeff := by
    rw [show q = C (1 - t) * f + C t * g from rfl, coeff_add, coeff_C_mul, coeff_C_mul, hfd, hgd]
  have hmin_le : min f.leadingCoeff g.leadingCoeff ≤ q.coeff d := by
    rw [hcd]
    have h1 : (1 - t) * min f.leadingCoeff g.leadingCoeff ≤ (1 - t) * f.leadingCoeff :=
      mul_le_mul_of_nonneg_left (min_le_left _ _) (by linarith)
    have h2 : t * min f.leadingCoeff g.leadingCoeff ≤ t * g.leadingCoeff :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) ht0
    linarith
  have hpos_d : 0 < q.coeff d := lt_of_lt_of_le (lt_min hf_lc hg_lc) hmin_le
  have hge : d ≤ q.natDegree := le_natDegree_of_ne_zero hpos_d.ne'
  have hdeg_eq : q.natDegree = d := le_antisymm hle hge
  refine ⟨hdeg_eq, ?_⟩
  change min f.leadingCoeff g.leadingCoeff ≤ q.coeff q.natDegree
  rw [hdeg_eq]
  exact hmin_le

private lemma uniform_root_bound_convexComb {f g : ℝ[X]} {d : ℕ} (hf_deg : f.natDegree = d)
    (hg_deg : g.natDegree = d) (hf_lc : 0 < f.leadingCoeff) (hg_lc : 0 < g.leadingCoeff) (c : ℝ) :
    ∃ M : ℝ, c < M ∧ 0 < M ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x : ℝ, M ≤ |x| →
        (C (1 - t) * f + C t * g).eval x ≠ 0 := by
  let L : ℝ := min f.leadingCoeff g.leadingCoeff
  have hL : 0 < L := lt_min hf_lc hg_lc
  let B : ℝ := ∑ k ∈ Finset.range d, max |f.coeff k| |g.coeff k|
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ ↦ le_max_of_le_left (abs_nonneg _)
  let M : ℝ := max (|c| + 1) (2 + B / L)
  have hcM : c < M :=
    lt_of_le_of_lt (le_abs_self c) (lt_of_lt_of_le (by linarith) (le_max_left _ _))
  have hM2 : 2 ≤ M :=
    le_trans (by linarith [div_nonneg hB hL.le]) (le_max_right _ _)
  refine ⟨M, hcM, by linarith, fun t ⟨ht0, ht1⟩ x hx hzero ↦ ?_⟩
  set q := C (1 - t) * f + C t * g
  obtain ⟨hq_deg, hq_lc⟩ := natDegree_convexComb_eq hf_deg hg_deg hf_lc hg_lc ht0 ht1
  have hq_cd : L ≤ |q.coeff d| :=
    hq_lc.trans (by rw [← hq_deg, coeff_natDegree]; exact le_abs_self _)
  have hx1 : 1 ≤ |x| := by linarith
  have hx_pos : 0 < |x| := by linarith
  have heval : q.eval x = q.coeff d * x ^ d + ∑ k ∈ Finset.range d, q.coeff k * x ^ k := by
    rw [eval_eq_sum_range' (Nat.lt_succ_of_le hq_deg.le), Finset.sum_range_succ, add_comm]
  have hpow_le : ∀ k ∈ Finset.range d, |q.coeff k * x ^ k| ≤
      max |f.coeff k| |g.coeff k| * |x| ^ (d - 1) := fun k hk ↦ by
    have hkd : k ≤ d - 1 := Nat.le_pred_of_lt (Finset.mem_range.mp hk)
    have hck : |q.coeff k| ≤ max |f.coeff k| |g.coeff k| := by
      simp only [q, coeff_add, coeff_C_mul]
      calc |(1 - t) * f.coeff k + t * g.coeff k|
          ≤ |(1 - t) * f.coeff k| + |t * g.coeff k| := abs_add_le _ _
        _ = (1 - t) * |f.coeff k| + t * |g.coeff k| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg ht0]
        _ ≤ (1 - t) * max |f.coeff k| |g.coeff k| + t * max |f.coeff k| |g.coeff k| :=
            add_le_add
              (mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith))
              (mul_le_mul_of_nonneg_left (le_max_right _ _) ht0)
        _ = max |f.coeff k| |g.coeff k| := by ring
    rw [abs_mul, abs_pow]
    exact mul_le_mul hck (pow_le_pow_right₀ hx1 hkd) (by positivity)
      (le_max_of_le_left (abs_nonneg _))
  have hsum_abs : |∑ k ∈ Finset.range d, q.coeff k * x ^ k| ≤ B * |x| ^ (d - 1) := by
    calc |∑ k ∈ Finset.range d, q.coeff k * x ^ k|
        ≤ ∑ k ∈ Finset.range d, |q.coeff k * x ^ k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range d, max |f.coeff k| |g.coeff k| * |x| ^ (d - 1) :=
          Finset.sum_le_sum hpow_le
      _ = B * |x| ^ (d - 1) := (Finset.sum_mul _ _ _).symm
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · simp only [Finset.range_zero, Finset.sum_empty, add_zero, pow_zero, mul_one] at heval
    rw [heval] at hzero
    rw [hzero, abs_zero] at hq_cd
    linarith
  · have htop_eq : |q.coeff d * x ^ d| = |q.coeff d| * |x| * |x| ^ (d - 1) := by
      have hpow : |x| ^ d = |x| ^ (d - 1) * |x| := by
        conv_lhs => rw [show d = (d - 1) + 1 from (Nat.sub_add_cancel hd_pos).symm, pow_succ]
      rw [abs_mul, abs_pow, hpow]
      ring
    have hBL : B + L ≤ L * |x| := by
      have hx_ge : 2 + B / L ≤ |x| := (le_max_right (|c| + 1) (2 + B / L)).trans hx
      have hmul := mul_le_mul_of_nonneg_left hx_ge hL.le
      rw [mul_add, mul_div_cancel₀ _ hL.ne'] at hmul
      linarith
    have hlt_top : B * |x| ^ (d - 1) < |q.coeff d * x ^ d| := by
      rw [htop_eq]
      have h1 : B < L * |x| := by linarith
      have h2 : L * |x| ≤ |q.coeff d| * |x| := mul_le_mul_of_nonneg_right hq_cd hx_pos.le
      exact mul_lt_mul_of_pos_right (lt_of_lt_of_le h1 h2) (pow_pos hx_pos _)
    have hsum_eq : ∑ k ∈ Finset.range d, q.coeff k * x ^ k = -(q.coeff d * x ^ d) :=
      eq_neg_of_add_eq_zero_right (heval ▸ hzero)
    rw [hsum_eq, abs_neg] at hsum_abs
    linarith

private lemma dist_real_lt_iff_of_lt {c M r : ℝ} :
    dist (r : ℂ) (((c + M) / 2 : ℝ) : ℂ) < (M - c) / 2 ↔ c < r ∧ r < M := by
  rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]
  constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

private lemma sphere_ofReal_eq_iff {c M r : ℝ} (hcM : c ≤ M) :
    dist (r : ℂ) (((c + M) / 2 : ℝ) : ℂ) = (M - c) / 2 ↔ r = c ∨ r = M := by
  rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  constructor
  · intro h
    rcases abs_eq (by linarith : 0 ≤ (M - c) / 2) |>.mp h with h1 | h2
    · exact Or.inr (by linarith)
    · exact Or.inl (by linarith)
  · rintro (rfl | rfl)
    · rw [show r - (r + M) / 2 = -((M - r) / 2) by ring, abs_neg]
      exact abs_of_nonneg (by linarith)
    · rw [show r - (c + r) / 2 = (r - c) / 2 by ring]
      exact abs_of_nonneg (by linarith)

private lemma card_roots_gt_eq_finsum_ball {q : ℝ[X]} (hq : q.IsPosLeadRealRooted)
    {c M : ℝ} (hroot_lt : ∀ r ∈ q.roots, r < M) :
    (q.roots.filter fun r ↦ c < r).card =
      ∑ᶠ w ∈ Metric.ball (((c + M) / 2 : ℝ) : ℂ) ((M - c) / 2),
        analyticOrderNatAt (fun z ↦ (q.map (algebraMap ℝ ℂ)).eval z) w := by
  set qC : ℂ[X] := q.map (algebraMap ℝ ℂ)
  have hqC0 : qC ≠ 0 := Polynomial.map_ne_zero hq.ne_zero
  rw [Polynomial.finsum_analyticOrderNatAt_eval_ball hqC0]
  have hroots : qC.roots = q.roots.map (algebraMap ℝ ℂ) := hq.splits.roots_map (algebraMap ℝ ℂ)
  rw [hroots, Multiset.filter_map, Multiset.card_map]
  congr 1
  refine Multiset.filter_congr fun r hr ↦ ?_
  rw [Function.comp_apply, show (algebraMap ℝ ℂ) r = (r : ℂ) from rfl, dist_real_lt_iff_of_lt]
  exact ⟨fun hcr ↦ ⟨hcr, hroot_lt r hr⟩, And.left⟩

private lemma card_roots_gt_eventually_eq_convex {f g : ℝ[X]} {d : ℕ}
    (hf : f.IsPosLeadRealRooted) (hg : g.IsPosLeadRealRooted)
    (hf_deg : f.natDegree = d) (hg_deg : g.natDegree = d)
    (hsplits : ∀ t ∈ Set.Icc (0 : ℝ) 1, (C (1 - t) * f + C t * g).Splits)
    {c M : ℝ} (hcM : c < M)
    (hroot_lt : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ r ∈ (C (1 - t) * f + C t * g).roots, r < M)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc (0 : ℝ) 1)
    (hc_ne : (C (1 - t₀) * f + C t₀ * g).eval c ≠ 0)
    (hM_ne : (C (1 - t₀) * f + C t₀ * g).eval M ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, |t - t₀| < δ →
      ((C (1 - t) * f + C t * g).roots.filter fun r ↦ c < r).card =
        ((C (1 - t₀) * f + C t₀ * g).roots.filter fun r ↦ c < r).card := by
  let p : ℝ → ℝ[X] := fun t ↦ C (1 - t) * f + C t * g
  let pC : ℝ → ℂ[X] := fun t ↦ (p t).map (algebraMap ℝ ℂ)
  let ctr : ℂ := (((c + M) / 2 : ℝ) : ℂ)
  let rad : ℝ := (M - c) / 2
  have hrad : 0 < rad := by dsimp [rad]; linarith
  have hp_pos (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : (p t).IsPosLeadRealRooted := by
    have hlc := (natDegree_convexComb_eq hf_deg hg_deg hf.leadingCoeff_pos
      hg.leadingCoeff_pos ht.1 ht.2).2
    exact ⟨hsplits t ht, lt_of_lt_of_le (lt_min hf.leadingCoeff_pos hg.leadingCoeff_pos) hlc⟩
  have hsp_ne : ∀ w ∈ Metric.sphere ctr rad, (pC t₀).eval w ≠ 0 := by
    intro w hw hzero
    have hw_mem : w ∈ (pC t₀).roots :=
      (mem_roots (Polynomial.map_ne_zero (hp_pos t₀ ht₀).ne_zero)).mpr hzero
    rw [(hp_pos t₀ ht₀).splits.roots_map (algebraMap ℝ ℂ), Multiset.mem_map] at hw_mem
    obtain ⟨r, hr, rfl⟩ := hw_mem
    rcases (sphere_ofReal_eq_iff hcM.le).mp (Metric.mem_sphere.mp hw) with rfl | rfl
    · exact hc_ne ((mem_roots (hp_pos t₀ ht₀).ne_zero).mp hr)
    · exact hM_ne ((mem_roots (hp_pos t₀ ht₀).ne_zero).mp hr)
  have hK_ne : (Metric.sphere ctr rad).Nonempty :=
    ⟨ctr + (rad : ℂ), by simp [abs_of_pos hrad]⟩
  obtain ⟨w₀, hw₀_mem, hw₀_min⟩ :=
    (isCompact_sphere ctr rad).exists_isMinOn hK_ne (pC t₀).continuous.norm.continuousOn
  set μ : ℝ := ‖(pC t₀).eval w₀‖
  have hμ : 0 < μ := norm_pos_iff.mpr (hsp_ne w₀ hw₀_mem)
  let diffC : ℂ[X] := (g - f).map (algebraMap ℝ ℂ)
  obtain ⟨w₁, _, hw₁_max⟩ :=
    (isCompact_sphere ctr rad).exists_isMaxOn hK_ne diffC.continuous.norm.continuousOn
  set K_bd : ℝ := ‖diffC.eval w₁‖
  have hK_bd : 0 ≤ K_bd := norm_nonneg _
  refine ⟨μ / (K_bd + 1), div_pos hμ (by linarith), fun t ht hdt ↦ ?_⟩
  have hpC_diff (w : ℂ) : (pC t₀).eval w - (pC t).eval w = -((t - t₀ : ℝ) : ℂ) * diffC.eval w := by
    have halg (r : ℝ) : (algebraMap ℝ ℂ) r = (r : ℂ) := rfl
    simp only [pC, p, diffC, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_sub,
      Polynomial.map_C, eval_add, eval_mul, eval_sub, eval_C, halg]
    push_cast
    ring
  have hsphere_lt : ∀ w ∈ Metric.sphere ctr rad,
      ‖(pC t₀).eval w - (pC t).eval w‖ < ‖(pC t₀).eval w‖ := fun w hw ↦ by
    rw [hpC_diff w, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
    have h1 : |t - t₀| * ‖diffC.eval w‖ ≤ |t - t₀| * K_bd :=
      mul_le_mul_of_nonneg_left (hw₁_max hw) (abs_nonneg _)
    have h2 : |t - t₀| * K_bd < (μ / (K_bd + 1)) * (K_bd + 1) := by
      rcases eq_or_lt_of_le (abs_nonneg (t - t₀)) with h0 | _
      · rw [← h0, zero_mul]
        exact mul_pos (div_pos hμ (by linarith)) (by linarith)
      · exact mul_lt_mul' hdt.le (by linarith) hK_bd (div_pos hμ (by linarith))
    rw [div_mul_cancel₀ _ (by linarith)] at h2
    exact (h1.trans_lt h2).trans_le (hw₀_min hw)
  have hrouche := TauCeti.rouche
    ((AnalyticOnNhd.eval_polynomial (pC t₀)).mono (Set.subset_univ _))
    ((AnalyticOnNhd.eval_polynomial (pC t)).mono (Set.subset_univ _))
    hsphere_lt
  rw [card_roots_gt_eq_finsum_ball (hp_pos t ht) (hroot_lt t ht),
    card_roots_gt_eq_finsum_ball (hp_pos t₀ ht₀) (hroot_lt t₀ ht₀)]
  exact hrouche.symm

private lemma card_roots_gt_eq_of_convex_splits {f g : ℝ[X]} {d : ℕ}
    (hf : f.IsPosLeadRealRooted) (hg : g.IsPosLeadRealRooted)
    (hf_deg : f.natDegree = d) (hg_deg : g.natDegree = d)
    (hsplits : ∀ t ∈ Set.Icc (0 : ℝ) 1, (C (1 - t) * f + C t * g).Splits)
    {c : ℝ} (hc : ∀ t ∈ Set.Icc (0 : ℝ) 1, (C (1 - t) * f + C t * g).eval c ≠ 0) :
    (f.roots.filter fun r ↦ c < r).card = (g.roots.filter fun r ↦ c < r).card := by
  obtain ⟨M, hcM, _, hM_eval⟩ := uniform_root_bound_convexComb hf_deg hg_deg
    hf.leadingCoeff_pos hg.leadingCoeff_pos c
  let p : ℝ → ℝ[X] := fun t ↦ C (1 - t) * f + C t * g
  have hM_ne (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : (p t).eval M ≠ 0 :=
    hM_eval t ht M (le_trans (by linarith) (le_abs_self M))
  have hroot_lt (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (r : ℝ) (hr : r ∈ (p t).roots) : r < M := by
    by_contra! hle
    have hlc := (natDegree_convexComb_eq hf_deg hg_deg hf.leadingCoeff_pos
      hg.leadingCoeff_pos ht.1 ht.2).2
    have hp0 : p t ≠ 0 := leadingCoeff_ne_zero.mp
      (lt_of_lt_of_le (lt_min hf.leadingCoeff_pos hg.leadingCoeff_pos) hlc).ne'
    exact hM_eval t ht r (hle.trans (le_abs_self r)) ((mem_roots hp0).mp hr)
  have hconn (cnt : ℝ → ℕ)
      (hloc : ∀ t₀ ∈ Set.Icc (0 : ℝ) 1,
        ∃ δ > 0, ∀ t ∈ Set.Icc (0 : ℝ) 1, |t - t₀| < δ → cnt t = cnt t₀) :
      cnt 1 = cnt 0 := by
    let m₀ : ℕ := cnt 0
    let U : Set ℝ := {t : ℝ | cnt t = m₀}
    let V : Set ℝ := {t : ℝ | cnt t ≠ m₀}
    have hU_open : IsOpen ((Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) ⁻¹' U) := by
      rw [Metric.isOpen_iff]
      rintro ⟨t₀, ht₀⟩ ht₀U
      obtain ⟨δ, hδ, hconst⟩ := hloc t₀ ht₀
      refine ⟨δ, hδ, fun ⟨t, ht⟩ hdist ↦ ?_⟩
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq] at hdist
      exact (hconst t ht hdist).trans ht₀U
    have hV_open : IsOpen ((Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) ⁻¹' V) := by
      rw [Metric.isOpen_iff]
      rintro ⟨t₀, ht₀⟩ ht₀V
      obtain ⟨δ, hδ, hconst⟩ := hloc t₀ ht₀
      refine ⟨δ, hδ, fun ⟨t, ht⟩ hdist ↦ ?_⟩
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq] at hdist
      change cnt t ≠ m₀
      rwa [hconst t ht hdist]
    let S := (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) ⁻¹' U
    let T := (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) ⁻¹' V
    have huniv : (Set.univ : Set (Set.Icc (0 : ℝ) 1)) ⊆ S ∪ T := fun ⟨t, _⟩ _ ↦ by
      by_cases h : cnt t = m₀ <;> [exact Or.inl h; exact Or.inr h]
    have hST_disj : Disjoint S T := Set.disjoint_left.mpr fun ⟨_, _⟩ htS htT ↦ htT htS
    have hpre_sub : (Set.univ : Set (Set.Icc (0 : ℝ) 1)) ⊆ S :=
      isPreconnected_univ.subset_left_of_subset_union hU_open hV_open hST_disj huniv
        ⟨⟨0, ⟨le_rfl, zero_le_one⟩⟩, trivial, rfl⟩
    exact hpre_sub (Set.mem_univ ⟨1, ⟨zero_le_one, le_rfl⟩⟩)
  have h1 := hconn (fun t ↦ ((p t).roots.filter fun r ↦ c < r).card) fun t₀ ht₀ ↦
    card_roots_gt_eventually_eq_convex hf hg hf_deg hg_deg hsplits hcM hroot_lt ht₀
      (hc t₀ ht₀) (hM_ne t₀ ht₀)
  have hp0 : p 0 = f := by simp [p]
  have hp1 : p 1 = g := by simp [p]
  rw [hp1, hp0] at h1
  exact h1.symm

private lemma convexComb_eval_sub_ne_zero {f g : ℝ[X]} (hsplits : ∀ t ∈ Set.Icc (0 : ℝ) 1,
    (C (1 - t) * f + C t * g).Splits)
    {a b : ℝ} (ha : 0 ≤ a) (hb : a ≤ b) (hb1 : b ≤ 1) :
    let f₁ := C (1 - a) * f + C a * g
    let g₁ := C (1 - b) * f + C b * g
    ∀ s ∈ Set.Icc (0 : ℝ) 1, (C (1 - s) * f₁ + C s * g₁).Splits := by
  intro f₁ g₁ s ⟨hs0, hs1⟩
  have hlin : C (1 - s) * f₁ + C s * g₁ =
      C (1 - ((1 - s) * a + s * b)) * f + C ((1 - s) * a + s * b) * g := by
    simp only [f₁, g₁, C_sub, C_add, C_mul, C_1]
    ring
  rw [hlin]
  refine hsplits ((1 - s) * a + s * b) ⟨?_, ?_⟩ <;> nlinarith

private lemma count_roots_eq_one_of_eval_eq_zero_of_derivative_ne_zero {q : ℝ[X]}
    (hq0 : q ≠ 0) {c : ℝ} (hqc : q.eval c = 0) (hqdc : q.derivative.eval c ≠ 0) :
    q.roots.count c = 1 := by
  rw [count_roots]
  obtain ⟨r, hqr, _⟩ := q.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hq0 c
  set k := q.rootMultiplicity c
  have hk_pos : 1 ≤ k := (rootMultiplicity_pos hq0).mpr hqc
  have hk_le : k ≤ 1 := by
    by_contra! h2
    have hk2 : k = (k - 2) + 2 := by omega
    have hkpow : (X - C c) ^ k = (X - C c) ^ (k - 2) * (X - C c) ^ 2 := by
      conv_lhs => rw [hk2]
      exact pow_add _ _ _
    have hqr' : q = (X - C c) * (X - C c) * ((X - C c) ^ (k - 2) * r) := by
      rw [hqr, hkpow, pow_two]
      ring
    have hderiv := congrArg derivative hqr'
    have hc0 : ((X - C c) * (X - C c) * ((X - C c) ^ (k - 2) * r)).derivative.eval c = 0 := by
      simp [derivative_mul]
    rw [← hderiv] at hc0
    exact hqdc hc0
  omega

private lemma multiset_card_filter_le_of_imp {α : Type*} (m : Multiset α) (p q : α → Prop)
    [DecidablePred p] [DecidablePred q] (hpq : ∀ x ∈ m, p x → q x) :
    (m.filter p).card ≤ (m.filter q).card := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    have hsub := ih fun x hx ↦ hpq x (Multiset.mem_cons_of_mem hx)
    by_cases hp : p a <;> by_cases hq : q a
    · simp [hp, hq]
      omega
    · exact absurd (hpq a (Multiset.mem_cons_self a t) hp) hq
    · simp [hp, hq]
      omega
    · simp [hp, hq, hsub]

private lemma multiset_card_filter_split {α : Type*} (m : Multiset α) (p q : α → Prop)
    [DecidablePred p] [DecidablePred q] :
    (m.filter p).card =
      (m.filter fun x ↦ p x ∧ q x).card + (m.filter fun x ↦ p x ∧ ¬ q x).card := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    simp only [Multiset.filter_cons]
    by_cases hp : p a <;> by_cases hq : q a <;> simp [hp, hq, ih] <;> omega

private lemma card_roots_gt_diff_le_one_of_convex_splits {f g : ℝ[X]} {d : ℕ}
    (hf : f.IsPosLeadRealRooted) (hg : g.IsPosLeadRealRooted)
    (hf_deg : f.natDegree = d) (hg_deg : g.natDegree = d)
    (hsplits : ∀ t ∈ Set.Icc (0 : ℝ) 1, (C (1 - t) * f + C t * g).Splits)
    {c : ℝ} (hfc : f.eval c ≠ 0) (hgc : g.eval c ≠ 0)
    (hwron : (f.derivative * g - f * g.derivative).eval c ≠ 0) :
    (g.roots.filter fun r ↦ c < r).card ≤ (f.roots.filter fun r ↦ c < r).card + 1 := by
  classical
  let p : ℝ → ℝ[X] := fun t ↦ C (1 - t) * f + C t * g
  by_cases hsame : 0 < f.eval c * g.eval c
  · have hc_ne : ∀ t ∈ Set.Icc (0 : ℝ) 1, (p t).eval c ≠ 0 := fun t ⟨ht0, ht1⟩ heq ↦ by
      have hev : (1 - t) * f.eval c + t * g.eval c = 0 := by
        simpa [p, eval_add, eval_mul, eval_C] using heq
      rcases lt_or_gt_of_ne hfc with hfn | hfp
      · have hgn : g.eval c < 0 := by nlinarith
        rcases eq_or_lt_of_le ht0 with rfl | ht_pos <;> nlinarith
      · have hgp : 0 < g.eval c := by nlinarith
        rcases eq_or_lt_of_le ht0 with rfl | ht_pos <;> nlinarith
    rw [card_roots_gt_eq_of_convex_splits hf hg hf_deg hg_deg hsplits hc_ne]
    exact Nat.le_succ _
  · push Not at hsame
    have hopp : f.eval c * g.eval c < 0 := lt_of_le_of_ne hsame (mul_ne_zero hfc hgc)
    have hfg_ne : f.eval c - g.eval c ≠ 0 := fun h ↦ by
      have heq : f.eval c = g.eval c := sub_eq_zero.mp h
      rw [heq] at hopp
      linarith [sq_nonneg (g.eval c)]
    let t₀ : ℝ := f.eval c / (f.eval c - g.eval c)
    have h1sub_eq : 1 - t₀ = -g.eval c / (f.eval c - g.eval c) := by
      dsimp [t₀]
      field_simp [hfg_ne]
      ring
    have ht₀_gt : 0 < t₀ := by
      dsimp [t₀]
      rcases lt_or_gt_of_ne hfc with hfn | hfp
      · have hgp : 0 < g.eval c := by nlinarith
        exact div_pos_of_neg_of_neg hfn (by linarith)
      · have hgn : g.eval c < 0 := by nlinarith
        exact div_pos hfp (by linarith)
    have ht₀_lt : t₀ < 1 := by
      have hpos : 0 < 1 - t₀ := by
        rw [h1sub_eq]
        rcases lt_or_gt_of_ne hfc with hfn | hfp
        · have hgp : 0 < g.eval c := by nlinarith
          exact div_pos_of_neg_of_neg (by linarith) (by linarith)
        · have hgn : g.eval c < 0 := by nlinarith
          exact div_pos (by linarith) (by linarith)
      linarith
    have ht₀_mem : t₀ ∈ Set.Icc (0 : ℝ) 1 := ⟨ht₀_gt.le, ht₀_lt.le⟩
    have hp_pos (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : (p t).IsPosLeadRealRooted := by
      have hlc := (natDegree_convexComb_eq hf_deg hg_deg hf.leadingCoeff_pos
        hg.leadingCoeff_pos ht.1 ht.2).2
      exact ⟨hsplits t ht, lt_of_lt_of_le (lt_min hf.leadingCoeff_pos hg.leadingCoeff_pos) hlc⟩
    have hp_deg (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : (p t).natDegree = d :=
      (natDegree_convexComb_eq hf_deg hg_deg hf.leadingCoeff_pos hg.leadingCoeff_pos ht.1 ht.2).1
    have hpt_eval_zero_iff (t : ℝ) : (p t).eval c = 0 ↔ t = t₀ := by
      have hev : (p t).eval c = f.eval c - t * (f.eval c - g.eval c) := by
        simp only [p, eval_add, eval_mul, eval_C]
        ring
      rw [hev, sub_eq_zero, eq_comm]
      exact (eq_div_iff hfg_ne).symm
    have hpt₀_c : (p t₀).eval c = 0 := (hpt_eval_zero_iff t₀).mpr rfl
    have hpt₀_deriv : (p t₀).derivative.eval c ≠ 0 := fun hzero ↦ by
      have hd_eq : (p t₀).derivative = C (1 - t₀) * f.derivative + C t₀ * g.derivative := by
        simp [p]
      have hlin : (1 - t₀) * f.derivative.eval c + t₀ * g.derivative.eval c = 0 := by
        simpa [hd_eq, eval_add, eval_mul, eval_C] using hzero
      have hw : (f.derivative * g - f * g.derivative).eval c = 0 := by
        simp only [eval_sub, eval_mul]
        calc f.derivative.eval c * g.eval c - f.eval c * g.derivative.eval c
            = -(f.eval c - g.eval c) *
                ((1 - t₀) * f.derivative.eval c + t₀ * g.derivative.eval c) := by
              rw [h1sub_eq]
              dsimp [t₀]
              field_simp [hfg_ne]
              ring
          _ = 0 := by rw [hlin, mul_zero]
      exact hwron hw
    have hcount_c : (p t₀).roots.count c = 1 :=
      count_roots_eq_one_of_eval_eq_zero_of_derivative_ne_zero (hp_pos t₀ ht₀_mem).ne_zero
        hpt₀_c hpt₀_deriv
    let S : Finset ℝ := (p t₀).roots.toFinset.erase c
    let ρ : ℝ := min (1 / 2) (if hS : S.Nonempty then (S.inf' hS fun r ↦ |r - c|) / 2 else 1)
    have hρ_pos : 0 < ρ := by
      refine lt_min (by norm_num) ?_
      split_ifs with hS
      · apply half_pos
        rw [Finset.lt_inf'_iff hS]
        intro r hr
        exact abs_sub_pos.mpr (Finset.mem_erase.mp hr).1
      · norm_num
    have hρ_le_half : ρ ≤ 1 / 2 := min_le_left _ _
    have hroot_sep : ∀ r ∈ (p t₀).roots, r ≠ c → ρ < |r - c| := fun r hr hrc ↦ by
      have hrS : r ∈ S := Finset.mem_erase.mpr ⟨hrc, Multiset.mem_toFinset.mpr hr⟩
      have hS_ne : S.Nonempty := ⟨r, hrS⟩
      have hinf : (S.inf' hS_ne fun x ↦ |x - c|) ≤ |r - c| :=
        Finset.inf'_le (fun x ↦ |x - c|) hrS
      have hinf_pos : 0 < S.inf' hS_ne fun x ↦ |x - c| := by
        rw [Finset.lt_inf'_iff hS_ne]
        intro x hx
        exact abs_sub_pos.mpr (Finset.mem_erase.mp hx).1
      have hρ_le : ρ ≤ (S.inf' hS_ne fun x ↦ |x - c|) / 2 := by
        refine (min_le_right _ _).trans ?_
        simp [hS_ne]
      linarith
    have hcm_ne : (p t₀).eval (c - ρ) ≠ 0 := fun hzero ↦ by
      have hmem := (mem_roots (hp_pos t₀ ht₀_mem).ne_zero).mpr hzero
      by_cases heq : c - ρ = c
      · linarith
      · have hlt := hroot_sep (c - ρ) hmem heq
        rw [sub_sub_cancel_left, abs_neg, abs_of_pos hρ_pos] at hlt
        linarith
    have hcp_ne : (p t₀).eval (c + ρ) ≠ 0 := fun hzero ↦ by
      have hmem := (mem_roots (hp_pos t₀ ht₀_mem).ne_zero).mpr hzero
      by_cases heq : c + ρ = c
      · linarith
      · have hlt := hroot_sep (c + ρ) hmem heq
        rw [add_sub_cancel_left, abs_of_pos hρ_pos] at hlt
        linarith
    let K : ℕ := ((p t₀).roots.filter fun r ↦ c + ρ < r).card
    have hK_step : ((p t₀).roots.filter fun r ↦ c - ρ < r).card = K + 1 := by
      rw [multiset_card_filter_split (p t₀).roots (fun r ↦ c - ρ < r) (fun r ↦ r = c)]
      have h1 : ((p t₀).roots.filter fun r ↦ c - ρ < r ∧ r = c).card = 1 := by
        rw [Multiset.filter_congr (q := fun r ↦ c = r) fun r _ ↦
          ⟨fun h ↦ h.2.symm, fun h ↦ ⟨by linarith, h.symm⟩⟩, ← Multiset.count_eq_card_filter_eq]
        exact hcount_c
      have h2 : ((p t₀).roots.filter fun r ↦ c - ρ < r ∧ r ≠ c).card = K := by
        dsimp [K]
        congr 1
        refine Multiset.filter_congr fun r hr ↦ ?_
        constructor
        · rintro ⟨hgt, hne⟩
          have hsep := hroot_sep r hr hne
          rcases le_or_gt 0 (r - c) with hnn | hneg
          · rw [abs_of_nonneg hnn] at hsep
            linarith
          · rw [abs_of_neg hneg] at hsep
            linarith
        · intro hgt
          exact ⟨by linarith, by linarith⟩
      rw [h1, h2]
      ring
    obtain ⟨M, hcM, _, hM_eval⟩ := uniform_root_bound_convexComb hf_deg hg_deg
      hf.leadingCoeff_pos hg.leadingCoeff_pos (c + 1)
    have hcmM : c - ρ < M := by linarith
    have hcpM : c + ρ < M := by linarith
    have hM_ne : (p t₀).eval M ≠ 0 := hM_eval t₀ ht₀_mem M (by linarith [le_abs_self M])
    have hroot_lt : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ r ∈ (p t).roots, r < M := by
      intro t ht r hr
      by_contra! hle
      exact hM_eval t ht r (hle.trans (le_abs_self r)) ((mem_roots (hp_pos t ht).ne_zero).mp hr)
    obtain ⟨δ₁, hδ₁, hconst₁⟩ := card_roots_gt_eventually_eq_convex hf hg hf_deg hg_deg hsplits
      hcmM hroot_lt ht₀_mem hcm_ne hM_ne
    obtain ⟨δ₂, hδ₂, hconst₂⟩ := card_roots_gt_eventually_eq_convex hf hg hf_deg hg_deg hsplits
      hcpM hroot_lt ht₀_mem hcp_ne hM_ne
    let η : ℝ := min (δ₁ / 2) (min (δ₂ / 2) (min (t₀ / 2) ((1 - t₀) / 2)))
    have hη_pos : 0 < η :=
      lt_min (half_pos hδ₁)
        (lt_min (half_pos hδ₂) (lt_min (half_pos ht₀_gt) (half_pos (by linarith))))
    let t₁ : ℝ := t₀ - η
    let t₂ : ℝ := t₀ + η
    have ht₁_pos : 0 < t₁ := by
      have : η ≤ t₀ / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
      linarith
    have ht₁_lt : t₁ < t₀ := by linarith
    have ht₁_mem : t₁ ∈ Set.Icc (0 : ℝ) 1 := ⟨ht₁_pos.le, by linarith⟩
    have ht₂_gt : t₀ < t₂ := by linarith
    have ht₂_lt1 : t₂ < 1 := by
      have : η ≤ (1 - t₀) / 2 :=
        (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
      linarith
    have ht₂_mem : t₂ ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, ht₂_lt1.le⟩
    have hdt₁_δ₂ : |t₁ - t₀| < δ₂ := by
      have : η ≤ δ₂ / 2 := (min_le_right _ _).trans (min_le_left _ _)
      rw [show t₁ - t₀ = -η by ring, abs_neg, abs_of_pos hη_pos]
      linarith
    have hdt₂_δ₁ : |t₂ - t₀| < δ₁ := by
      have : η ≤ δ₁ / 2 := min_le_left _ _
      rw [show t₂ - t₀ = η by ring, abs_of_pos hη_pos]
      linarith
    have hcnt_f_t₁ :
        (f.roots.filter fun r ↦ c < r).card = ((p t₁).roots.filter fun r ↦ c < r).card := by
      have h0 : C (1 - (0 : ℝ)) * f + C (0 : ℝ) * g = f := by simp
      have hc01 : ∀ s ∈ Set.Icc (0 : ℝ) 1,
          (C (1 - s) * f + C s * p t₁).eval c ≠ 0 := fun s ⟨hs0, hs1⟩ hev ↦ by
        have hlin : C (1 - s) * f + C s * p t₁ = p (s * t₁) := by
          simp only [p, C_sub, C_mul, C_1]
          ring
        rw [hlin, hpt_eval_zero_iff] at hev
        have hst₁_lt : s * t₁ < t₀ := by nlinarith
        linarith
      refine card_roots_gt_eq_of_convex_splits hf (hp_pos t₁ ht₁_mem) hf_deg (hp_deg t₁ ht₁_mem)
        ?_ hc01
      simpa only [h0] using convexComb_eval_sub_ne_zero hsplits le_rfl ht₁_pos.le ht₁_mem.2
    have hcnt_t₂_g :
        ((p t₂).roots.filter fun r ↦ c < r).card = (g.roots.filter fun r ↦ c < r).card := by
      have h1 : C (1 - (1 : ℝ)) * f + C (1 : ℝ) * g = g := by simp
      have hc21 : ∀ s ∈ Set.Icc (0 : ℝ) 1,
          (C (1 - s) * p t₂ + C s * g).eval c ≠ 0 := fun s ⟨hs0, hs1⟩ hev ↦ by
        have hlin : C (1 - s) * p t₂ + C s * g = p ((1 - s) * t₂ + s) := by
          simp only [p, C_sub, C_add, C_mul, C_1]
          ring
        rw [hlin, hpt_eval_zero_iff] at hev
        have ht₀_lt_comb : t₀ < (1 - s) * t₂ + s := by nlinarith
        linarith
      refine card_roots_gt_eq_of_convex_splits (hp_pos t₂ ht₂_mem) hg (hp_deg t₂ ht₂_mem) hg_deg
        ?_ hc21
      simpa only [h1] using convexComb_eval_sub_ne_zero hsplits ht₂_mem.1 ht₂_lt1.le le_rfl
    have hK_le_f : K ≤ (f.roots.filter fun r ↦ c < r).card := by
      dsimp [K, p]
      rw [hcnt_f_t₁, ← hconst₂ t₁ ht₁_mem hdt₁_δ₂]
      exact multiset_card_filter_le_of_imp (p t₁).roots (fun r ↦ c + ρ < r) (fun r ↦ c < r)
        fun r _ hr ↦ by linarith
    have hg_le_K1 : (g.roots.filter fun r ↦ c < r).card ≤ K + 1 := by
      dsimp [K, p]
      rw [← hcnt_t₂_g, ← hK_step, ← hconst₁ t₂ ht₂_mem hdt₂_δ₁]
      exact multiset_card_filter_le_of_imp (p t₂).roots (fun r ↦ c < r) (fun r ↦ c - ρ < r)
        fun r _ hr ↦ by linarith
    omega

private lemma card_filter_roots_gt_eq_finset (f : ℝ[X]) (c : ℝ) :
    (f.roots.filter fun r ↦ c < r).card =
      (Finset.univ.filter fun j : Fin f.sortedRootsDesc.length ↦
        c < f.sortedRootsDesc[j.val]).card := by
  classical
  set S : Finset (Fin f.sortedRootsDesc.length) :=
    Finset.univ.filter fun j ↦ c < f.sortedRootsDesc[j.val]
  rw [show (f.roots.filter fun r ↦ c < r).card =
      (f.sortedRootsDesc.filter fun x ↦ decide (c < x)).length by
    rw [← coe_sortedRootsDesc f, Multiset.filter_coe, Multiset.coe_card]]
  have hmap : f.sortedRootsDesc = (List.finRange f.sortedRootsDesc.length).map
      fun j ↦ f.sortedRootsDesc[j.val] := List.ext_getElem (by simp) fun _ _ _ ↦ by simp
  conv_lhs => rw [hmap, List.filter_map, List.length_map]
  rw [← Finset.length_toList S]
  exact ((List.perm_ext_iff_of_nodup ((List.nodup_finRange _).filter _)
    (Finset.nodup_toList S)).mpr fun j ↦ by simp [S]).length_eq

private lemma card_fin_filter_lt' {L k : ℕ} (hk : k ≤ L) :
    (Finset.univ.filter fun j : Fin L ↦ j.val < k).card = k := by
  rw [← Finset.card_image_of_injective _ Fin.val_injective,
    show (Finset.univ.filter fun j : Fin L ↦ j.val < k).image Fin.val = Finset.range k by
      ext m
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
      exact ⟨fun ⟨_, hj, h⟩ ↦ h ▸ hj, fun hm ↦ ⟨⟨m, by omega⟩, hm, rfl⟩⟩,
    Finset.card_range]

private lemma card_roots_gt_ge_of_lt_sortedRootsDesc {f : ℝ[X]} {c : ℝ} {j : ℕ}
    (hj : j < f.sortedRootsDesc.length) (hc : c < f.sortedRootsDesc[j]) :
    j + 1 ≤ (f.roots.filter fun r ↦ c < r).card := by
  rw [card_filter_roots_gt_eq_finset]
  have hsub : (Finset.univ.filter fun i : Fin f.sortedRootsDesc.length ↦ i.val < j + 1) ⊆
      Finset.univ.filter fun i : Fin f.sortedRootsDesc.length ↦
        c < f.sortedRootsDesc[i.val] := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact lt_of_lt_of_le hc (sortedRootsDesc_antitone i.isLt hj (by omega))
  have hle := Finset.card_le_card hsub
  rwa [card_fin_filter_lt' (by omega)] at hle

private lemma card_roots_gt_le_of_sortedRootsDesc_le {f : ℝ[X]} {c : ℝ} {j : ℕ}
    (hj : j < f.sortedRootsDesc.length) (hc : f.sortedRootsDesc[j] ≤ c) :
    (f.roots.filter fun r ↦ c < r).card ≤ j := by
  rw [card_filter_roots_gt_eq_finset]
  have hsub : (Finset.univ.filter fun i : Fin f.sortedRootsDesc.length ↦
        c < f.sortedRootsDesc[i.val]) ⊆
      Finset.univ.filter fun i : Fin f.sortedRootsDesc.length ↦ i.val < j := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    by_contra! hle
    have := sortedRootsDesc_antitone hj i.isLt hle
    linarith
  have hle := Finset.card_le_card hsub
  rwa [card_fin_filter_lt' hj.le] at hle

private lemma wronskian_ne_zero_of_isCoprime {f g : ℝ[X]}
    (hf : f.IsPosLeadRealRooted) (hcop : IsCoprime f g) (hdeg : 1 ≤ f.natDegree) :
    f.derivative * g - f * g.derivative ≠ 0 := by
  intro h0
  have heq : f.derivative * g = f * g.derivative := sub_eq_zero.mp h0
  have hdvd : f ∣ f.derivative := hcop.dvd_of_dvd_mul_right ⟨g.derivative, heq⟩
  have hderiv0 : f.derivative ≠ 0 := by
    intro hd0
    have hcoeff := congrArg (fun p : ℝ[X] ↦ p.coeff (f.natDegree - 1)) hd0
    rw [coeff_derivative, Nat.sub_add_cancel hdeg, coeff_natDegree, coeff_zero] at hcoeff
    have hcast : ((f.natDegree - 1 : ℕ) : ℝ) + 1 = (f.natDegree : ℝ) := by
      have : f.natDegree - 1 + 1 = f.natDegree := Nat.sub_add_cancel hdeg
      exact_mod_cast this
    rw [hcast] at hcoeff
    have hnat_pos : (0 : ℝ) < (f.natDegree : ℝ) := by exact_mod_cast hdeg
    exact (mul_pos hf.leadingCoeff_pos hnat_pos).ne' hcoeff
  have hdeg_le := natDegree_le_of_dvd hdvd hderiv0
  have hdeg_lt := natDegree_derivative_lt (by omega : f.natDegree ≠ 0)
  omega

private lemma sum_univ_fin_singleton {m : ℕ} (r : Fin m → ℝ) :
    (∑ k : Fin m, ({r k} : Multiset ℝ)) = ((List.ofFn r : List ℝ) : Multiset ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_succ, ih fun k ↦ r k.succ, List.ofFn_succ, Multiset.singleton_add]
    rfl

private lemma prod_X_sub_C_sortedRootsDesc {m : ℕ} (r : Fin m → ℝ)
    (hanti : ∀ i j : Fin m, i ≤ j → r j ≤ r i) :
    let q : ℝ[X] := ∏ k : Fin m, (X - C (r k))
    q.Monic ∧ q.IsPosLeadRealRooted ∧ q.natDegree = m ∧ q.sortedRootsDesc = List.ofFn r := by
  intro q
  have hmonic : q.Monic := monic_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _
  have hsplits : q.Splits :=
    Finset.prod_induction _ Polynomial.Splits (fun _ _ ha hb ↦ ha.mul hb) Splits.one
      fun _ _ ↦ Splits.X_sub_C _
  have hpos : q.IsPosLeadRealRooted := ⟨hsplits, hmonic.leadingCoeff ▸ zero_lt_one⟩
  have hroots : q.roots = ((List.ofFn r : List ℝ) : Multiset ℝ) := by
    rw [roots_prod _ _ (Finset.prod_ne_zero_iff.mpr fun k _ ↦ X_sub_C_ne_zero (r k))]
    simp only [roots_X_sub_C]
    exact sum_univ_fin_singleton r
  have hdeg : q.natDegree = m := by
    rw [hpos.splits.natDegree_eq_card_roots, hroots, Multiset.coe_card, List.length_ofFn]
  have hperm : q.sortedRootsDesc.Perm (List.ofFn r) := by
    rw [← Multiset.coe_eq_coe, coe_sortedRootsDesc, hroots]
  have hpair : (List.ofFn r).Pairwise (· ≥ ·) := by
    rw [List.pairwise_ofFn]
    intro i j hij
    exact hanti i j hij.le
  have hsorted : q.sortedRootsDesc = List.ofFn r :=
    hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ le_antisymm h2 h1)
      (pairwise_ge_sortedRootsDesc q) hpair
  exact ⟨hmonic, hpos, hdeg, hsorted⟩

private lemma sortedRootsDesc_succ_le_of_convex_splits_pair {f g : ℝ[X]} {d : ℕ}
    (hf : f.IsPosLeadRealRooted) (hg : g.IsPosLeadRealRooted)
    (hf_deg : f.natDegree = d) (hg_deg : g.natDegree = d)
    (hsplits : ∀ t ∈ Set.Icc (0 : ℝ) 1, (C (1 - t) * f + C t * g).Splits)
    {k : ℕ} (hk1 : k + 1 < d) :
    f.sortedRootsDesc[k + 1]'(by
      rw [length_sortedRootsDesc_of_splits hf.splits, hf_deg]; exact hk1) ≤
      g.sortedRootsDesc[k]'(by
        rw [length_sortedRootsDesc_of_splits hg.splits, hg_deg]
        exact Nat.lt_of_succ_lt hk1) := by
  obtain ⟨D, f₀, g₀, hD, hf₀, hg₀, hcop, rfl, rfl⟩ :=
    exists_isCoprime_factor_of_isPosLeadRealRooted hf hg
  have hf₀_deg : f₀.natDegree = g₀.natDegree := by
    have hf_mul : (D * f₀).natDegree = D.natDegree + f₀.natDegree :=
      natDegree_mul hD.ne_zero hf₀.ne_zero
    have hg_mul : (D * g₀).natDegree = D.natDegree + g₀.natDegree :=
      natDegree_mul hD.ne_zero hg₀.ne_zero
    omega
  set d₀ : ℕ := f₀.natDegree
  rcases Nat.eq_zero_or_pos d₀ with hd₀ | hd₀_pos
  · have hfd₀ : f₀.natDegree = 0 := hd₀
    have hgd₀ : g₀.natDegree = 0 := hf₀_deg.symm.trans hd₀
    have hf₀_eq : f₀ = C f₀.leadingCoeff := by
      rw [leadingCoeff, hfd₀]
      exact eq_C_of_natDegree_eq_zero hfd₀
    have hg₀_eq : g₀ = C g₀.leadingCoeff := by
      rw [leadingCoeff, hgd₀]
      exact eq_C_of_natDegree_eq_zero hgd₀
    have hroots_eq : (D * f₀).roots = (D * g₀).roots := by
      rw [hf₀_eq, hg₀_eq, mul_comm D (C _), mul_comm D (C _),
        roots_C_mul D hf₀.leadingCoeff_pos.ne', roots_C_mul D hg₀.leadingCoeff_pos.ne']
    have hlist_eq : (D * f₀).sortedRootsDesc = (D * g₀).sortedRootsDesc := by
      rw [sortedRootsDesc_def, sortedRootsDesc_def, hroots_eq]
    simp only [hlist_eq]
    exact sortedRootsDesc_antitone
      (by rw [length_sortedRootsDesc_of_splits hg.splits, hg_deg]; exact Nat.lt_of_succ_lt hk1)
      (by rw [length_sortedRootsDesc_of_splits hg.splits, hg_deg]; exact hk1)
      (Nat.le_succ k)
  · have hsplits₀ : ∀ t ∈ Set.Icc (0 : ℝ) 1, (C (1 - t) * f₀ + C t * g₀).Splits := by
      intro t ht
      have hcomb := hsplits t ht
      rw [show C (1 - t) * (D * f₀) + C t * (D * g₀) =
          D * (C (1 - t) * f₀ + C t * g₀) by ring] at hcomb
      exact (splits_mul_iff_right hD.ne_zero hD.splits).mp hcomb
    have hwron_ne : f₀.derivative * g₀ - f₀ * g₀.derivative ≠ 0 :=
      wronskian_ne_zero_of_isCoprime hf₀ hcop hd₀_pos
    have hwron_sym_ne : g₀.derivative * f₀ - g₀ * f₀.derivative ≠ 0 := by
      intro h0
      exact hwron_ne (by linear_combination -h0)
    have hstep (u v : ℝ[X]) (hu : u.IsPosLeadRealRooted) (hv : v.IsPosLeadRealRooted)
        (hu_deg : u.natDegree = d₀) (hv_deg : v.natDegree = d₀)
        (huv_splits : ∀ t ∈ Set.Icc (0 : ℝ) 1, (C (1 - t) * u + C t * v).Splits)
        (hwuv : (v.derivative * u - v * u.derivative) ≠ 0) :
        ∀ j : ℕ, (hj1 : j + 1 < d₀) →
          u.sortedRootsDesc[j + 1]'(by
            rw [length_sortedRootsDesc_of_splits hu.splits, hu_deg]; exact hj1) ≤
          v.sortedRootsDesc[j]'(by
            rw [length_sortedRootsDesc_of_splits hv.splits, hv_deg]
            exact Nat.lt_of_succ_lt hj1) := by
      intro j hj1
      by_contra! hgt
      let W : ℝ[X] := v.derivative * u - v * u.derivative
      have hP_ne : u * v * W ≠ 0 := mul_ne_zero (mul_ne_zero hu.ne_zero hv.ne_zero) hwuv
      obtain ⟨c, hcIoo, hc_notMem⟩ :=
        (Set.Ioo_infinite hgt).exists_notMem_finset (u * v * W).roots.toFinset
      have hc_notRoot : (u * v * W).eval c ≠ 0 := fun h0 ↦
        hc_notMem (Multiset.mem_toFinset.mpr ((mem_roots hP_ne).mpr h0))
      simp only [ne_eq, eval_mul, mul_eq_zero, not_or] at hc_notRoot
      obtain ⟨⟨huc, hvc⟩, hwron_c⟩ := hc_notRoot
      have hvu_splits : ∀ t ∈ Set.Icc (0 : ℝ) 1, (C (1 - t) * v + C t * u).Splits := by
        intro t ht
        have hlin : C (1 - t) * v + C t * u =
            C (1 - (1 - t)) * u + C (1 - t) * v := by
          simp only [C_sub, C_1]
          ring
        rw [hlin]
        exact huv_splits (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
      have hdiff := card_roots_gt_diff_le_one_of_convex_splits hv hu hv_deg hu_deg hvu_splits
        hvc huc hwron_c
      have hcnt_u := card_roots_gt_ge_of_lt_sortedRootsDesc
        (by rw [length_sortedRootsDesc_of_splits hu.splits, hu_deg]; exact hj1) hcIoo.2
      have hcnt_v := card_roots_gt_le_of_sortedRootsDesc_le
        (by rw [length_sortedRootsDesc_of_splits hv.splits, hv_deg]; exact Nat.lt_of_succ_lt hj1)
        hcIoo.1.le
      omega
    have hfg₀ := hstep f₀ g₀ hf₀ hg₀ rfl hf₀_deg.symm hsplits₀ hwron_sym_ne
    have hgf₀ := hstep g₀ f₀ hg₀ hf₀ hf₀_deg.symm rfl (fun t ht ↦ by
      have hlin : C (1 - t) * g₀ + C t * f₀ =
          C (1 - (1 - t)) * f₀ + C (1 - t) * g₀ := by
        simp only [C_sub, C_1]
        ring
      rw [hlin]
      exact hsplits₀ (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩) hwron_ne
    let r : Fin (d₀ - 1) → ℝ := fun j ↦
      max (f₀.sortedRootsDesc[j.val + 1]'(by
        rw [length_sortedRootsDesc_of_splits hf₀.splits]; omega))
        (g₀.sortedRootsDesc[j.val + 1]'(by
          rw [length_sortedRootsDesc_of_splits hg₀.splits, ← hf₀_deg]; omega))
    have hr_anti : ∀ i j : Fin (d₀ - 1), i ≤ j → r j ≤ r i := fun i j hij ↦ by
      refine max_le_max ?_ ?_
      · exact sortedRootsDesc_antitone
          (by rw [length_sortedRootsDesc_of_splits hf₀.splits]; omega)
          (by rw [length_sortedRootsDesc_of_splits hf₀.splits]; omega)
          (Nat.add_le_add_right hij 1)
      · exact sortedRootsDesc_antitone
          (by rw [length_sortedRootsDesc_of_splits hg₀.splits, ← hf₀_deg]; omega)
          (by rw [length_sortedRootsDesc_of_splits hg₀.splits, ← hf₀_deg]; omega)
          (Nat.add_le_add_right hij 1)
    let q₀ : ℝ[X] := ∏ j : Fin (d₀ - 1), (X - C (r j))
    obtain ⟨_, hq₀_pos, hq₀_deg, hq₀_sorted⟩ := prod_X_sub_C_sortedRootsDesc r hr_anti
    have hlen_q₀ : q₀.sortedRootsDesc.length = d₀ - 1 := by
      rw [hq₀_sorted, List.length_ofFn]
    have hget_q₀ (i : ℕ) (hi : i < q₀.sortedRootsDesc.length) :
        q₀.sortedRootsDesc[i] = r ⟨i, by omega⟩ := by
      have h1 : (List.ofFn r)[i]? = some (q₀.sortedRootsDesc[i]) := by
        conv_lhs => rw [← hq₀_sorted]
        exact List.getElem?_eq_getElem hi
      have h2 : ((List.ofFn r)[i]? : Option ℝ) = some (r ⟨i, by omega⟩) := by
        simp [show i < d₀ - 1 by omega]
      exact Option.some.inj (h1.symm.trans h2)
    have hq₀_int_f : q₀.BrandenInterlaces f₀ := by
      refine brandenInterlaces_of_hasInterlacingRoots hq₀_pos hf₀ ?_
      rw [hasInterlacingRoots_iff]
      have hlen_f₀ : f₀.sortedRootsDesc.length = d₀ := length_sortedRootsDesc_of_splits hf₀.splits
      refine ⟨Or.inr (by omega), fun i hi hi' ↦ ?_, fun i hi hi' ↦ ?_⟩
      · rw [hget_q₀ i hi]
        refine max_le ?_ ?_
        · exact sortedRootsDesc_antitone hi' (by omega) (Nat.le_succ i)
        · exact hgf₀ i (by omega)
      · rw [hget_q₀ i hi]
        exact le_max_left _ _
    have hq₀_int_g : q₀.BrandenInterlaces g₀ := by
      refine brandenInterlaces_of_hasInterlacingRoots hq₀_pos hg₀ ?_
      rw [hasInterlacingRoots_iff]
      have hlen_g₀ : g₀.sortedRootsDesc.length = d₀ :=
        (length_sortedRootsDesc_of_splits hg₀.splits).trans hf₀_deg.symm
      refine ⟨Or.inr (by omega), fun i hi hi' ↦ ?_, fun i hi hi' ↦ ?_⟩
      · rw [hget_q₀ i hi]
        refine max_le ?_ ?_
        · exact hfg₀ i (by omega)
        · exact sortedRootsDesc_antitone hi' (by omega) (Nat.le_succ i)
      · rw [hget_q₀ i hi]
        exact le_max_right _ _
    let q : ℝ[X] := D * q₀
    have hq_pos : q.IsPosLeadRealRooted := isPosLeadRealRooted_mul hD hq₀_pos
    have hq_deg : q.natDegree = d - 1 := by
      have hmul : q.natDegree = D.natDegree + q₀.natDegree :=
        natDegree_mul hD.ne_zero hq₀_pos.ne_zero
      have hfmul : d = D.natDegree + d₀ :=
        hf_deg.symm.trans (natDegree_mul hD.ne_zero hf₀.ne_zero)
      change q₀.natDegree = d₀ - 1 at hq₀_deg
      omega
    have hq_has_f : q.HasInterlacingRoots (D * f₀) :=
      (hq₀_int_f.mul_common_left hD).hasInterlacingRoots hq_pos.ne_zero hf.ne_zero
    have hq_has_g : q.HasInterlacingRoots (D * g₀) :=
      (hq₀_int_g.mul_common_left hD).hasInterlacingRoots hq_pos.ne_zero hg.ne_zero
    have hk_q : k < q.sortedRootsDesc.length := by
      rw [length_sortedRootsDesc_of_splits hq_pos.splits, hq_deg]
      omega
    have hk1_f : k + 1 < (D * f₀).sortedRootsDesc.length := by
      rw [length_sortedRootsDesc_of_splits hf.splits, hf_deg]
      exact hk1
    have hk_g : k < (D * g₀).sortedRootsDesc.length := by
      rw [length_sortedRootsDesc_of_splits hg.splits, hg_deg]
      exact Nat.lt_of_succ_lt hk1
    exact (hq_has_f.2.2 k hk_q hk1_f).trans (hq_has_g.2.1 k hk_q hk_g)

/-- **Fell's common-interlacer theorem** (Fell 1980; Marcus–Spielman–Srivastava 2015, Lemma 4.2):
for any nonempty finite family `(f i)_{i ∈ s}` of positive-leading real-rooted polynomials of equal
degree `d` such that every pairwise convex combination `(1 - t) f i + t f j` (`t ∈ [0, 1]`)
splits over `ℝ`, there exists a monic common left interlacer `h` of degree `d - 1` (`1` when
`d = 0`). -/
theorem exists_common_interlacer_of_pairwise_convex_splits {ι : Type*} (s : Finset ι)
    (hs : s.Nonempty) (f : ι → ℝ[X]) {d : ℕ}
    (hf : ∀ i ∈ s, (f i).IsPosLeadRealRooted) (hdeg : ∀ i ∈ s, (f i).natDegree = d)
    (hsplits : ∀ i ∈ s, ∀ j ∈ s, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (C (1 - t) * f i + C t * f j).Splits) :
    ∃ h : ℝ[X], h.Monic ∧ h.IsPosLeadRealRooted ∧ h.natDegree = d - 1 ∧
      ∀ i ∈ s, h.BrandenInterlaces (f i) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · refine ⟨1, monic_one, isPosLeadRealRooted_one, by simp, fun i hi ↦ ?_⟩
    refine brandenInterlaces_of_hasInterlacingRoots isPosLeadRealRooted_one (hf i hi) ?_
    rw [hasInterlacingRoots_iff]
    have hlen1 : (1 : ℝ[X]).sortedRootsDesc.length = 0 := by
      rw [length_sortedRootsDesc_of_splits Splits.one, natDegree_one]
    have hlenf : (f i).sortedRootsDesc.length = 0 := by
      rw [length_sortedRootsDesc_of_splits (hf i hi).splits, hdeg i hi]
    exact ⟨Or.inl (by omega), fun _ h0 _ ↦ absurd h0 (by omega),
      fun _ h0 _ ↦ absurd h0 (by omega)⟩
  · have hpair : ∀ (i : ι) (hi : i ∈ s) (j : ι) (hj : j ∈ s) (k : ℕ) (hk1 : k + 1 < d),
        (f i).sortedRootsDesc[k + 1]'(by
          rw [length_sortedRootsDesc_of_splits (hf i hi).splits, hdeg i hi]; exact hk1) ≤
        (f j).sortedRootsDesc[k]'(by
          rw [length_sortedRootsDesc_of_splits (hf j hj).splits, hdeg j hj]
          exact Nat.lt_of_succ_lt hk1) := fun i hi j hj k hk1 ↦
      sortedRootsDesc_succ_le_of_convex_splits_pair (hf i hi) (hf j hj) (hdeg i hi) (hdeg j hj)
        (hsplits i hi j hj) hk1
    let hs_att : s.attach.Nonempty := Finset.attach_nonempty_iff.mpr hs
    let r : Fin (d - 1) → ℝ := fun k ↦
      s.attach.sup' hs_att fun i ↦ (f i.val).sortedRootsDesc[k.val + 1]'(by
        rw [length_sortedRootsDesc_of_splits (hf i.val i.property).splits, hdeg i.val i.property]
        omega)
    have hr_anti : ∀ j₁ j₂ : Fin (d - 1), j₁ ≤ j₂ → r j₂ ≤ r j₁ := by
      intro j₁ j₂ hj₁₂
      refine Finset.sup'_le hs_att _ fun i _ ↦ ?_
      refine le_trans (sortedRootsDesc_antitone
        (by rw [length_sortedRootsDesc_of_splits
            (hf i.val i.property).splits, hdeg i.val i.property]; omega)
        (by rw [length_sortedRootsDesc_of_splits
            (hf i.val i.property).splits, hdeg i.val i.property]; omega)
        (Nat.add_le_add_right hj₁₂ 1)) ?_
      exact Finset.le_sup' (fun a : {x // x ∈ s} ↦ (f a.val).sortedRootsDesc[j₁.val + 1]'(by
        rw [length_sortedRootsDesc_of_splits
            (hf a.val a.property).splits, hdeg a.val a.property]; omega))
        (Finset.mem_attach s i)
    let h : ℝ[X] := ∏ k : Fin (d - 1), (X - C (r k))
    obtain ⟨hh_monic, hh_pos, hh_deg, hh_sorted⟩ := prod_X_sub_C_sortedRootsDesc r hr_anti
    have hlen_h : h.sortedRootsDesc.length = d - 1 := by
      rw [hh_sorted, List.length_ofFn]
    have hget_h (k : ℕ) (hk : k < h.sortedRootsDesc.length) :
        h.sortedRootsDesc[k] = r ⟨k, by omega⟩ := by
      have h1 : (List.ofFn r)[k]? = some (h.sortedRootsDesc[k]) := by
        conv_lhs => rw [← hh_sorted]
        exact List.getElem?_eq_getElem hk
      have h2 : ((List.ofFn r)[k]? : Option ℝ) = some (r ⟨k, by omega⟩) := by
        simp [show k < d - 1 by omega]
      exact Option.some.inj (h1.symm.trans h2)
    refine ⟨h, hh_monic, hh_pos, hh_deg, fun i hi ↦ ?_⟩
    refine brandenInterlaces_of_hasInterlacingRoots hh_pos (hf i hi) ?_
    rw [hasInterlacingRoots_iff]
    have hlen_fi : (f i).sortedRootsDesc.length = d :=
      length_sortedRootsDesc_of_splits (hf i hi).splits |>.trans (hdeg i hi)
    refine ⟨Or.inr (by omega), fun k hk hk' ↦ ?_, fun k hk hk' ↦ ?_⟩
    · rw [hget_h k hk]
      refine Finset.sup'_le hs_att _ fun j _ ↦ ?_
      exact hpair j.val j.property i hi k (by omega)
    · rw [hget_h k hk]
      exact Finset.le_sup' (fun a : {x // x ∈ s} ↦ (f a.val).sortedRootsDesc[k + 1]'(by
        rw [length_sortedRootsDesc_of_splits
            (hf a.val a.property).splits, hdeg a.val a.property]; omega))
        (Finset.mem_attach s ⟨i, hi⟩)

end FellCommonInterlacer

end Polynomial
