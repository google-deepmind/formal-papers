/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Semigroups.AccretiveOperator.MildSolution

/-!
# The Crandall–Liggett–Bénilan Generation Theorem

This module proves the Crandall–Liggett–Bénilan existence and uniqueness theorem for mild
solutions of the nonlinear Cauchy problem `u'(t) + A u(t) ∋ f(t)`, `u(0) = u₀` in a real Banach
space `E`, both on compact intervals `[0, T]` (`T > 0`) and globally on `[0, ∞)`.

Working under either a subset-invariant range condition `HasRangeConditionOn A C` on a cone-like
invariant set `C` (`x, y ∈ C, r > 0 → x + r • y ∈ C`) or full $m$-accretivity (`IsMAccretive A`),
we extend `f` past `T` by `u₀`, build sampled implicit Euler chains on `[0, T + 1]` via Evans's
sampling lemma (`exists_sampledEpsDiscretization_avoiding`) avoiding any null set where `f ∉ C`,
pass to the uniform limit using `kobayashi_Icc_bound`, and patch compact-interval solutions to
`[0, ∞)` using `eqOn_of_isMildSolutionOn` and `IsSampledMildSolutionOn.mono_interval`.

## Main declarations

* `exists_sampledMildSolutionOn_of_hasRangeConditionOn`: existence on `[0, T]` with range in
  `closure C ∩ closure (dom A)`.
* `existsUnique_sampledMildSolutionOn_of_hasRangeConditionOn`: existence of a sampled mild
  solution unique among all mild solutions on `[0, T]`.
* `existsUnique_sampledMildSolutionOn_of_isMAccretive`: specialization to $m$-accretive `A`.
* `exists_globalSampledMildSolution_of_hasRangeConditionOn`: global existence and uniqueness on
  `[0, ∞)` under `HasRangeConditionOn`.
* `existsUnique_globalSampledMildSolution_of_isMAccretive`: global $m$-accretive generation.
* `existsUnique_globalSampledMildSolution_realSignum_zero`,
  `not_isMildSolutionOn_id_realSignum_zero`: non-vacuity and separation witnesses on `ℝ`.

## References

* V. Barbu, *Nonlinear Differential Equations of Monotone Types in Banach Spaces*, Springer, 2010.
* P. Bénilan, *Équations d'évolution dans un espace de Banach quelconque et applications*,
  Ph.D. thesis, Université de Paris-Sud, Orsay, 1972.
* P. Bénilan, M. G. Crandall, and A. Pazy, *Nonlinear Evolution Equations Governed by Accretive
  Operators*, 1988.
* M. G. Crandall and T. M. Liggett, *Generation of semi-groups of nonlinear transformations on
  general Banach spaces*, Amer. J. Math. 93 (1971), 265–298.
* Davide Bianchi, Alberto G. Setti, Radosław K. Wojciechowski, *The generalized porous medium
  equation on graphs: existence and uniqueness of solutions with ℓ^1 data*, arXiv:2112.01733
  (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped NNReal Topology

namespace AccretiveOperator

/-! ### Crandall–Liggett–Bénilan generation theorem -/

section Helpers

private noncomputable def clEpsSeq (k : ℕ) : ℝ := (4 * ((k : ℝ) + 1))⁻¹

private lemma clEpsSeq_pos (k : ℕ) : 0 < clEpsSeq k := by dsimp [clEpsSeq]; positivity

private lemma clEpsSeq_le (k : ℕ) : clEpsSeq k ≤ 1 / 4 := by
  dsimp [clEpsSeq]
  have hk : (4 : ℝ) ≤ 4 * ((k : ℝ) + 1) := by linarith [Nat.cast_nonneg (α := ℝ) k]
  calc (4 * ((k : ℝ) + 1))⁻¹ ≤ 4⁻¹ := inv_anti₀ (by norm_num) hk
    _ = 1 / 4 := by norm_num

private lemma clEpsSeq_tendsto : Filter.Tendsto clEpsSeq atTop (nhds 0) := by
  have h1 : Filter.Tendsto (fun k : ℕ ↦ 4 * ((k : ℝ) + 1)) atTop atTop :=
    tendsto_const_nhds.pos_mul_atTop (by norm_num)
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hdiv : Filter.Tendsto (fun k : ℕ ↦ (1 : ℝ) / (4 * ((k : ℝ) + 1))) atTop (nhds 0) :=
    (tendsto_const_nhds (x := (1 : ℝ))).div_atTop h1
  rwa [show (fun k : ℕ ↦ (1 : ℝ) / (4 * ((k : ℝ) + 1))) = clEpsSeq from
    funext fun k ↦ one_div _] at hdiv

private lemma integrableOn_ext_u0 {E : Type*} [NormedAddCommGroup E] {f : ℝ → E} {T : ℝ}
    (hT : 0 ≤ T) (hf : IntegrableOn f (Set.Icc 0 T)) (u₀ : E) :
    IntegrableOn (fun r ↦ if r ≤ T then f r else u₀) (Set.Icc 0 (T + 1)) := by
  have hIcc_eq : Set.Icc 0 (T + 1) = Set.Icc 0 T ∪ Set.Ioc T (T + 1) := by
    ext r; simp only [Set.mem_Icc, Set.mem_union, Set.mem_Ioc]
    constructor
    · rintro ⟨h0, hT1⟩
      rcases le_or_gt r T with hle | hlt
      · exact .inl ⟨h0, hle⟩
      · exact .inr ⟨hlt, hT1⟩
    · rintro (⟨h0, hle⟩ | ⟨hlt, hT1⟩)
      · exact ⟨h0, by linarith⟩
      · exact ⟨by linarith, hT1⟩
  rw [hIcc_eq]
  refine IntegrableOn.union ?_ ?_
  · exact hf.congr_fun (fun r hr ↦ by simp only [hr.2, ↓reduceIte]) measurableSet_Icc
  · exact (integrableOn_const (C := u₀) (hs := measure_Ioc_lt_top.ne)).congr_fun
      (fun r hr ↦ by simp only [not_le.mpr hr.1, ↓reduceIte]) measurableSet_Ioc

private lemma volume_ext_notMem_zero {E : Type*} {f : ℝ → E} {T : ℝ} {C : Set E} {u₀ : E}
    (hu₀C : u₀ ∈ C) (hfC : ∀ᵐ r ∂volume.restrict (Set.Icc 0 T), f r ∈ C) :
    volume {r ∈ Set.Icc 0 (T + 1) | (if r ≤ T then f r else u₀) ∉ C} = 0 := by
  have hsub : {r ∈ Set.Icc 0 (T + 1) | (if r ≤ T then f r else u₀) ∉ C} ⊆
      {r | f r ∉ C} ∩ Set.Icc 0 T := fun r hr ↦ by
    rcases hr with ⟨⟨h0, _⟩, hnot⟩
    rcases le_or_gt r T with hle | hlt
    · exact ⟨fun hmem ↦ hnot (by simpa only [hle, ↓reduceIte] using hmem), h0, hle⟩
    · exact absurd hu₀C (by simpa only [not_le.mpr hlt, ↓reduceIte] using hnot)
  have hnull : volume ({r | f r ∉ C} ∩ Set.Icc 0 T) = 0 := by
    rw [← Measure.restrict_apply' measurableSet_Icc]
    exact ae_iff.mp hfC
  exact measure_mono_null hsub hnull

end Helpers

section CrandallLiggettExistence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma approxSeq_cauchy_bound {A : E → Set E} (hA : IsAccretive A) {f_ext : ℝ → E}
    {T : ℝ} (_hT : 0 < T) (hf_ext : IntegrableOn f_ext (Set.Icc 0 (T + 1))) {u₀ : E}
    {nSeq : ℕ → ℕ} {tSeq : ∀ k, Fin (nSeq k + 1) → ℝ} {fSeq : ∀ k, Fin (nSeq k) → E}
    {uSeq : ∀ k, Fin (nSeq k + 1) → E}
    (hApprox : ∀ k, IsSampledApproxSolutionOn A f_ext (T + 1) (clEpsSeq k) u₀
      (tSeq k) (fSeq k) (uSeq k))
    (hLast : ∀ k, T + 1 / 2 ≤ tSeq k (Fin.last (nSeq k)))
    {x w_x : E} (hwx : w_x ∈ A x) {L : ℝ≥0} {M : ℝ} {F : ℝ → E}
    (hF_lip : LipschitzWith L F) (hF_bd : ∀ r : ℝ, ‖F r‖ ≤ M)
    (k l : ℕ) {r₁ r₂ : ℝ} (hr₁ : r₁ ∈ Set.Icc 0 (T + 1 / 2)) (hr₂ : r₂ ∈ Set.Icc 0 (T + 1 / 2)) :
    ‖piecewiseConstApprox (tSeq k) (uSeq k) r₁ - piecewiseConstApprox (tSeq l) (uSeq l) r₂‖ ≤
      2 * ‖u₀ - x‖ + clEpsSeq k + clEpsSeq l +
        4 * (∫ τ in Set.Icc 0 (T + 1), ‖f_ext τ - F τ‖) +
        (3 * clEpsSeq k + clEpsSeq l) * (L : ℝ) * (T + 1) +
        (M + M + ‖w_x‖ + (L : ℝ) * (2 * (T + 1))) *
          Real.sqrt ((|r₁ - r₂| + clEpsSeq k + clEpsSeq l) ^ 2 +
            (clEpsSeq k + clEpsSeq l) * (T + 1)) := by
  have hk_disc := (hApprox k).isSampledEpsDiscretization.isEpsDiscretization
  have hl_disc := (hApprox l).isSampledEpsDiscretization.isEpsDiscretization
  have hk_int := hk_disc.isIntervalEpsDiscretization (clEpsSeq_pos k).le
  have hl_int := hl_disc.isIntervalEpsDiscretization (clEpsSeq_pos l).le
  rw [isEpsDiscretization_iff, isPartition_iff] at hk_disc hl_disc
  have hr₁_t : r₁ ∈ Set.Icc (tSeq k 0) (tSeq k (Fin.last (nSeq k))) := by
    rw [hk_disc.1.1]; exact ⟨hr₁.1, hr₁.2.trans (hLast k)⟩
  have hr₂_s : r₂ ∈ Set.Icc (tSeq l 0) (tSeq l (Fin.last (nSeq l))) := by
    rw [hl_disc.1.1]; exact ⟨hr₂.1, hr₂.2.trans (hLast l)⟩
  obtain ⟨i, hi_app, hi_le, hi_eps, _⟩ :=
    exists_node_of_mem_Icc hk_int.strictMono (clEpsSeq_pos k).le hk_int.stepSize_le (uSeq k) hr₁_t
  obtain ⟨j, hj_app, hj_le, hj_eps, _⟩ :=
    exists_node_of_mem_Icc hl_int.strictMono (clEpsSeq_pos l).le hl_int.stepSize_le (uSeq l) hr₂_s
  have hkob := kobayashi_Icc_bound hA hf_ext hf_ext (clEpsSeq_pos k).le (clEpsSeq_pos l).le
    hk_int.strictMono hl_int.strictMono hk_int.mem_Icc hl_int.mem_Icc hk_int.stepSize_le
    hl_int.stepSize_le hk_int.integral_err_le hl_int.integral_err_le (hApprox k).chain
    (hApprox l).chain (Fin.zero_le i) (Fin.zero_le j) hwx hF_lip hF_lip hF_bd hF_bd
  have hf_zero : ∫ τ in tSeq k 0..tSeq k i, ‖f_ext τ - f_ext τ‖ = 0 := by simp
  rw [hf_zero] at hkob
  simp only [hk_disc.1.1, hl_disc.1.1, (hApprox k).initial, (hApprox l).initial,
    sub_self, norm_zero, sub_zero, abs_zero, mul_zero, zero_mul, add_zero, zero_add] at hkob
  have hdiff : |tSeq k i - tSeq l j| ≤ |r₁ - r₂| + clEpsSeq k + clEpsSeq l := by
    have h1 : tSeq k i - tSeq l j = (r₁ - r₂) + (tSeq k i - r₁) - (tSeq l j - r₂) := by ring
    rw [h1]
    have h_sub1 := abs_sub ((r₁ - r₂) + (tSeq k i - r₁)) (tSeq l j - r₂)
    have h_add1 := abs_add_le (r₁ - r₂) (tSeq k i - r₁)
    rw [abs_of_nonneg (sub_nonneg.mpr hi_le)] at h_add1
    rw [abs_of_nonneg (sub_nonneg.mpr hj_le)] at h_sub1
    linarith
  have hsq : (tSeq k i - tSeq l j) ^ 2 ≤ (|r₁ - r₂| + clEpsSeq k + clEpsSeq l) ^ 2 := by
    rw [← sq_abs (tSeq k i - tSeq l j)]
    exact pow_le_pow_left₀ (abs_nonneg _) hdiff 2
  have hM_nonneg : 0 ≤ M := (norm_nonneg (F 0)).trans (hF_bd 0)
  let K : ℝ := M + M + ‖w_x‖ + (L : ℝ) * (2 * (T + 1))
  have hK_nonneg : 0 ≤ K := by positivity
  have hsqrt :
      Real.sqrt ((tSeq k i - tSeq l j) ^ 2 + clEpsSeq k * (T + 1) + clEpsSeq l * (T + 1)) ≤
        Real.sqrt ((|r₁ - r₂| + clEpsSeq k + clEpsSeq l) ^ 2 +
          (clEpsSeq k + clEpsSeq l) * (T + 1)) :=
    Real.sqrt_le_sqrt (by linarith)
  have hprod := mul_le_mul_of_nonneg_left hsqrt hK_nonneg
  dsimp [K] at hprod
  have hL_eq : 3 * (L : ℝ) * clEpsSeq k * (T + 1) + (L : ℝ) * clEpsSeq l * (T + 1) =
      (3 * clEpsSeq k + clEpsSeq l) * (L : ℝ) * (T + 1) := by ring
  rw [hi_app, hj_app]
  linarith

private lemma sampledMild_limit_approx {A : E → Set E} (hA : IsAccretive A) {C : Set E}
    (hRC : HasRangeConditionOn A C)
    (hC : ∀ ⦃x y : E⦄, x ∈ C → y ∈ C → ∀ ⦃r : ℝ⦄, 0 < r → x + r • y ∈ C)
    {f f_ext : ℝ → E} {T : ℝ} (hT : 0 < T) (hf : IntegrableOn f (Set.Icc 0 T))
    (hf_ext : IntegrableOn f_ext (Set.Icc 0 (T + 1)))
    (hf_agree : ∀ r, r ≤ T → f_ext r = f r)
    {u₀ : E} (hu₀C : u₀ ∈ C) (hu₀dom : u₀ ∈ closure (dom A))
    (hfC : ∀ᵐ r ∂volume.restrict (Set.Icc 0 T), f r ∈ C)
    {nSeq : ℕ → ℕ} {tSeq : ∀ k, Fin (nSeq k + 1) → ℝ} {fSeq : ∀ k, Fin (nSeq k) → E}
    {uSeq : ∀ k, Fin (nSeq k + 1) → E}
    (hApprox : ∀ k, IsSampledApproxSolutionOn A f_ext (T + 1) (clEpsSeq k) u₀
      (tSeq k) (fSeq k) (uSeq k))
    (hLast : ∀ k, T + 1 / 2 ≤ tSeq k (Fin.last (nSeq k)))
    {u : ℝ → E}
    (hu_lim : ∀ r ∈ Set.Icc 0 (T + 1 / 2),
      Filter.Tendsto (fun k ↦ piecewiseConstApprox (tSeq k) (uSeq k) r) atTop (nhds (u r)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (s : Fin (m + 1) → ℝ) (g_disc : Fin m → E) (v_disc : Fin (m + 1) → E),
      IsSampledApproxSolutionOn A f T ε u₀ s g_disc v_disc ∧
        ∀ r ∈ Set.Icc 0 (s (Fin.last m)), ‖u r - piecewiseConstApprox s v_disc r‖ < ε := by
  obtain ⟨x, hx_dom, hux⟩ := Metric.mem_closure_iff.mp hu₀dom (ε / 8) (by positivity)
  obtain ⟨w_x, hwx⟩ := hx_dom
  obtain ⟨L, M, F, hF_lip, hF_bd, hF_int⟩ :=
    exists_lipschitzWith_integral_sub_le (by linarith : (0 : ℝ) ≤ T + 1) hf_ext
      (by positivity : 0 < ε / 16)
  let K : ℝ := M + M + ‖w_x‖ + (L : ℝ) * (2 * (T + 1))
  have hK_nonneg : 0 ≤ K := by
    have hM_nonneg : 0 ≤ M := (norm_nonneg (F 0)).trans (hF_bd 0); positivity
  let D : ℝ := 1 + 3 * (L : ℝ) * (T + 1)
  have hD_pos : 0 < D := by positivity
  let C₂ : ℝ := K ^ 2 * (1 + (T + 1))
  let ε' : ℝ := min ε (min 1 (min ((ε / 8) / D) ((ε / 8) ^ 2 / (C₂ + 1))))
  have hε'_pos : 0 < ε' := by positivity
  have hε'_le_ε : ε' ≤ ε := min_le_left _ _
  have hε'_le_one : ε' ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  let S : Set ℝ := {r ∈ Set.Icc 0 T | f r ∉ C}
  have hS : volume S = 0 := by
    have hsub : S = {r | f r ∉ C} ∩ Set.Icc 0 T := by
      ext r; simp only [S, Set.mem_ofPred_eq, Set.mem_inter_iff]; tauto
    rw [hsub, ← Measure.restrict_apply' measurableSet_Icc]
    exact ae_iff.mp hfC
  obtain ⟨m, s, g_disc, _, hdisc, _, havoid⟩ :=
    exists_sampledEpsDiscretization_avoiding hT hε'_pos hf hS
  have hs_part := hdisc.isEpsDiscretization
  rw [isSampledEpsDiscretization_iff, isEpsDiscretization_iff, isPartition_iff] at hdisc
  have hgC : ∀ j : Fin m, g_disc j ∈ C := fun j ↦ by
    rw [hdisc.2 j]
    by_contra hnot
    exact havoid j ⟨(hs_part.1.mem_Icc j.succ), hnot⟩
  obtain ⟨v_disc, hv0, _, hv_chain⟩ :=
    exists_eulerChain_of_hasRangeConditionOn hRC hC hdisc.1.1.2.1 hu₀C hgC
  have hs_sol : IsSampledApproxSolutionOn A f T ε' u₀ s g_disc v_disc :=
    ⟨(isSampledEpsDiscretization_iff.mpr hdisc), hv0, hv_chain⟩
  refine ⟨m, s, g_disc, v_disc, hs_sol.mono_eps hε'_le_ε, fun r hr ↦ ?_⟩
  have hr_s : r ∈ Set.Icc (s 0) (s (Fin.last m)) := ⟨hdisc.1.1.1 ▸ hr.1, hr.2⟩
  have hr_half : r ∈ Set.Icc 0 (T + 1 / 2) := ⟨hr.1, by linarith [hr.2, hdisc.1.1.2.2]⟩
  have h_diff_k : ∀ k : ℕ,
      ‖piecewiseConstApprox s v_disc r - piecewiseConstApprox (tSeq k) (uSeq k) r‖ ≤
        2 * ‖u₀ - x‖ + ε' + clEpsSeq k +
          4 * (∫ τ in Set.Icc 0 (T + 1), ‖f_ext τ - F τ‖) +
          (3 * ε' + clEpsSeq k) * (L : ℝ) * (T + 1) +
          K * Real.sqrt ((ε' + clEpsSeq k) ^ 2 + (ε' + clEpsSeq k) * (T + 1)) := fun k ↦ by
    have hk_disc := (hApprox k).isSampledEpsDiscretization.isEpsDiscretization
    have hk_int := hk_disc.isIntervalEpsDiscretization (clEpsSeq_pos k).le
    rw [isEpsDiscretization_iff, isPartition_iff] at hk_disc
    have hr_tk : r ∈ Set.Icc (tSeq k 0) (tSeq k (Fin.last (nSeq k))) := by
      rw [hk_disc.1.1]; exact ⟨hr.1, hr.2.trans (hdisc.1.1.2.2.trans (by linarith [hLast k]))⟩
    obtain ⟨j, hj_app, hj_le, hj_eps, _⟩ :=
      exists_node_of_mem_Icc hdisc.1.1.2.1 hε'_pos.le hdisc.1.2.1 v_disc hr_s
    obtain ⟨i, hi_app, hi_le, hi_eps, _⟩ :=
      exists_node_of_mem_Icc hk_int.strictMono (clEpsSeq_pos k).le hk_int.stepSize_le
        (uSeq k) hr_tk
    have hs_Icc : ∀ l : Fin (m + 1), s l ∈ Set.Icc 0 (T + 1) := fun l ↦
      ⟨(hs_part.1.mem_Icc l).1, (hs_part.1.mem_Icc l).2.trans (by linarith)⟩
    have hs_err_ext :
        (∑ l : Fin m, ∫ τ in s l.castSucc..s l.succ, ‖f_ext τ - g_disc l‖) ≤ ε' := by
      refine (Finset.sum_congr rfl fun l _ ↦ intervalIntegral.integral_congr fun τ hτ ↦ ?_).trans_le
        hdisc.1.2.2.2
      rw [Set.uIcc_of_le (hdisc.1.1.2.1 (Fin.castSucc_lt_succ (i := l))).le] at hτ
      have hτ_le_T : τ ≤ T := hτ.2.trans (hs_part.1.mem_Icc l.succ).2
      simp [hf_agree τ hτ_le_T]
    have hkob := kobayashi_Icc_bound hA hf_ext hf_ext hε'_pos.le (clEpsSeq_pos k).le
      hdisc.1.1.2.1 hk_int.strictMono hs_Icc hk_int.mem_Icc hdisc.1.2.1 hk_int.stepSize_le
      hs_err_ext hk_int.integral_err_le hv_chain (hApprox k).chain (Fin.zero_le j) (Fin.zero_le i)
      hwx hF_lip hF_lip hF_bd hF_bd
    have hf_zero : ∫ τ in s 0..s j, ‖f_ext τ - f_ext τ‖ = 0 := by simp
    rw [hf_zero] at hkob
    simp only [hdisc.1.1.1, hk_disc.1.1, hv0, (hApprox k).initial,
      sub_self, norm_zero, sub_zero, abs_zero, mul_zero, zero_mul, add_zero, zero_add] at hkob
    have hdiff : |s j - tSeq k i| ≤ ε' + clEpsSeq k := by rw [abs_le]; constructor <;> linarith
    have hsq : (s j - tSeq k i) ^ 2 ≤ (ε' + clEpsSeq k) ^ 2 := by
      rw [← sq_abs (s j - tSeq k i)]; exact pow_le_pow_left₀ (abs_nonneg _) hdiff 2
    have hsqrt : Real.sqrt ((s j - tSeq k i) ^ 2 + ε' * (T + 1) + clEpsSeq k * (T + 1)) ≤
        Real.sqrt ((ε' + clEpsSeq k) ^ 2 + (ε' + clEpsSeq k) * (T + 1)) :=
      Real.sqrt_le_sqrt (by linarith)
    have hprod := mul_le_mul_of_nonneg_left hsqrt hK_nonneg
    dsimp [K] at hprod
    have hL_eq : 3 * (L : ℝ) * ε' * (T + 1) + (L : ℝ) * clEpsSeq k * (T + 1) =
        (3 * ε' + clEpsSeq k) * (L : ℝ) * (T + 1) := by ring
    rw [hj_app, hi_app]
    linarith
  have hlhs_tend :
      Filter.Tendsto (fun k ↦ ‖piecewiseConstApprox s v_disc r -
        piecewiseConstApprox (tSeq k) (uSeq k) r‖) atTop
        (nhds ‖piecewiseConstApprox s v_disc r - u r‖) :=
    (tendsto_const_nhds.sub (hu_lim r hr_half)).norm
  have hrhs_tend : Filter.Tendsto (fun k ↦ 2 * ‖u₀ - x‖ + ε' + clEpsSeq k +
      4 * (∫ τ in Set.Icc 0 (T + 1), ‖f_ext τ - F τ‖) +
      (3 * ε' + clEpsSeq k) * (L : ℝ) * (T + 1) +
      K * Real.sqrt ((ε' + clEpsSeq k) ^ 2 + (ε' + clEpsSeq k) * (T + 1))) atTop
      (nhds (2 * ‖u₀ - x‖ + ε' + 4 * (∫ τ in Set.Icc 0 (T + 1), ‖f_ext τ - F τ‖) +
        3 * ε' * (L : ℝ) * (T + 1) + K * Real.sqrt (ε' ^ 2 + ε' * (T + 1)))) := by
    have hsqrt_t : Filter.Tendsto (fun k ↦ Real.sqrt ((ε' + clEpsSeq k) ^ 2 +
        (ε' + clEpsSeq k) * (T + 1))) atTop (nhds (Real.sqrt (ε' ^ 2 + ε' * (T + 1)))) := by
      simpa [add_zero] using ((((tendsto_const_nhds (x := ε')).add clEpsSeq_tendsto).pow 2).add
        (((tendsto_const_nhds (x := ε')).add clEpsSeq_tendsto).mul_const (T + 1))).sqrt
    simpa [zero_add, add_zero, mul_assoc] using
      ((((((tendsto_const_nhds.add clEpsSeq_tendsto).add tendsto_const_nhds).add
        (((tendsto_const_nhds (x := 3 * ε')).add clEpsSeq_tendsto).mul_const
          ((L : ℝ) * (T + 1)))).add
        (tendsto_const_nhds.mul hsqrt_t))))
  have hle := le_of_tendsto_of_tendsto' hlhs_tend hrhs_tend h_diff_k
  have hux_norm : ‖u₀ - x‖ < ε / 8 := by simpa [dist_eq_norm] using hux
  have hD_bd : ε' + 3 * ε' * (L : ℝ) * (T + 1) ≤ ε / 8 := by
    have h1 : ε' ≤ (ε / 8) / D :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    calc ε' + 3 * ε' * (L : ℝ) * (T + 1) = D * ε' := by dsimp [D]; ring
      _ ≤ D * ((ε / 8) / D) := mul_le_mul_of_nonneg_left h1 hD_pos.le
      _ = ε / 8 := mul_div_cancel₀ _ hD_pos.ne'
  have hK_bd : K * Real.sqrt (ε' ^ 2 + ε' * (T + 1)) ≤ ε / 8 := by
    have hsq_rad : ε' ^ 2 + ε' * (T + 1) ≤ ε' * (1 + (T + 1)) := by
      nlinarith [hε'_pos.le, hε'_le_one]
    have hε_C2 : ε' ≤ (ε / 8) ^ 2 / (C₂ + 1) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have hC2_pos : 0 < C₂ + 1 := by dsimp [C₂]; positivity
    have hεC2 : ε' * C₂ ≤ (ε / 8) ^ 2 := by
      calc ε' * C₂ ≤ ((ε / 8) ^ 2 / (C₂ + 1)) * C₂ :=
            mul_le_mul_of_nonneg_right hε_C2 (by dsimp [C₂]; positivity)
        _ = (ε / 8) ^ 2 * (C₂ / (C₂ + 1)) := by ring
        _ ≤ (ε / 8) ^ 2 * 1 := mul_le_mul_of_nonneg_left
            ((div_le_one hC2_pos).mpr (by linarith)) (sq_nonneg _)
        _ = (ε / 8) ^ 2 := by ring
    have hprod_le : K ^ 2 * (ε' ^ 2 + ε' * (T + 1)) ≤ (ε / 8) ^ 2 :=
      (mul_le_mul_of_nonneg_left hsq_rad (sq_nonneg K)).trans
        (le_trans (by dsimp [C₂]; ring_nf; rfl) hεC2)
    rw [show K * Real.sqrt (ε' ^ 2 + ε' * (T + 1)) =
        Real.sqrt (K ^ 2 * (ε' ^ 2 + ε' * (T + 1))) by
      rw [Real.sqrt_mul (sq_nonneg K), Real.sqrt_sq hK_nonneg]]
    exact (Real.sqrt_le_sqrt hprod_le).trans_eq (Real.sqrt_sq (by positivity))
  rw [norm_sub_rev] at hle
  linarith [hF_int]

variable [CompleteSpace E]

/-- **Crandall–Liggett–Bénilan existence theorem on `[0, T]`**: if `A` is accretive and
satisfies `HasRangeConditionOn A C` on a subset `C` closed under `x + r • y` (`0 < r`),
`f ∈ L¹([0, T]; E)` takes values in `C` a.e. on `[0, T]`, `u₀ ∈ C ∩ closure (dom A)`, and `0 < T`,
then there exists a sampled mild solution `u` on `[0, T]` with `u r ∈ closure C ∩ closure (dom A)`
for all `r ∈ [0, T]`. -/
theorem exists_sampledMildSolutionOn_of_hasRangeConditionOn
    {A : E → Set E} (hA : IsAccretive A) {C : Set E} (hRC : HasRangeConditionOn A C)
    (hC : ∀ ⦃x y : E⦄, x ∈ C → y ∈ C → ∀ ⦃r : ℝ⦄, 0 < r → x + r • y ∈ C)
    {f : ℝ → E} {T : ℝ} (hT : 0 < T) (hf : IntegrableOn f (Set.Icc 0 T))
    {u₀ : E} (hu₀C : u₀ ∈ C) (hu₀dom : u₀ ∈ closure (dom A))
    (hfC : ∀ᵐ r ∂volume.restrict (Set.Icc 0 T), f r ∈ C) :
    ∃ u : ℝ → E, IsSampledMildSolutionOn A f T u₀ u ∧
      (∀ r ∈ Set.Icc 0 T, u r ∈ closure C) ∧
      (∀ r ∈ Set.Icc 0 T, u r ∈ closure (dom A)) := by
  let f_ext : ℝ → E := fun r ↦ if r ≤ T then f r else u₀
  have hf_ext_int : IntegrableOn f_ext (Set.Icc 0 (T + 1)) := integrableOn_ext_u0 hT.le hf u₀
  have hS_ext : volume {r ∈ Set.Icc 0 (T + 1) | f_ext r ∉ C} = 0 :=
    volume_ext_notMem_zero hu₀C hfC
  have hstep : ∀ k : ℕ, ∃ (n : ℕ) (t : Fin (n + 1) → ℝ) (f_disc : Fin n → E)
      (u_disc : Fin (n + 1) → E),
      IsSampledApproxSolutionOn A f_ext (T + 1) (clEpsSeq k) u₀ t f_disc u_disc ∧
      (∀ i : Fin (n + 1), u_disc i ∈ C) ∧ T + 1 / 2 ≤ t (Fin.last n) := fun k ↦ by
    obtain ⟨n, t, f_disc, _, hdisc, _, havoid⟩ := exists_sampledEpsDiscretization_avoiding
      (by linarith : 0 < T + 1) (clEpsSeq_pos k) hf_ext_int hS_ext
    have hdisc' := hdisc
    rw [isSampledEpsDiscretization_iff, isEpsDiscretization_iff, isPartition_iff] at hdisc'
    have hf_disc_C : ∀ i : Fin n, f_disc i ∈ C := fun i ↦ by
      rw [hdisc'.2 i]
      by_contra hnot
      exact havoid i ⟨(hdisc.isEpsDiscretization.1.mem_Icc i.succ), hnot⟩
    obtain ⟨u_disc, hu0, huC, hchain⟩ := exists_eulerChain_of_hasRangeConditionOn hRC hC
      hdisc'.1.1.2.1 hu₀C hf_disc_C
    have hlast : T + 1 / 2 ≤ t (Fin.last n) := by linarith [hdisc'.1.2.2.1, clEpsSeq_le k]
    exact ⟨n, t, f_disc, u_disc, ⟨hdisc, hu0, hchain⟩, huC, hlast⟩
  choose nSeq tSeq fSeq uSeq hApproxSeq hCSeq hLastSeq using hstep
  let U : ℕ → ℝ → E := fun k r ↦ piecewiseConstApprox (tSeq k) (uSeq k) r
  have hU_cauchy : ∀ r ∈ Set.Icc 0 (T + 1 / 2), CauchySeq (fun k ↦ U k r) := fun r hr ↦ by
    rw [Metric.cauchySeq_iff]
    intro η hη
    obtain ⟨x, hx_dom, hux⟩ := Metric.mem_closure_iff.mp hu₀dom (η / 8) (by positivity)
    obtain ⟨w_x, hwx⟩ := hx_dom
    obtain ⟨L, M, F, hF_lip, hF_bd, hF_int⟩ :=
      exists_lipschitzWith_integral_sub_le (by linarith : (0 : ℝ) ≤ T + 1) hf_ext_int
        (by positivity : 0 < η / 16)
    let K : ℝ := M + M + ‖w_x‖ + (L : ℝ) * (2 * (T + 1))
    have hK_nonneg : 0 ≤ K := by
      have hM_nonneg : 0 ≤ M := (norm_nonneg (F 0)).trans (hF_bd 0); positivity
    have hrem_tend : Filter.Tendsto
        (fun p : ℕ × ℕ ↦ (clEpsSeq p.1 + clEpsSeq p.2) * (1 + 3 * (L : ℝ) * (T + 1)) +
          K * Real.sqrt ((clEpsSeq p.1 + clEpsSeq p.2) ^ 2 +
            (clEpsSeq p.1 + clEpsSeq p.2) * (T + 1)))
        (atTop ×ˢ atTop) (nhds 0) := by
      have h12 := (clEpsSeq_tendsto.comp tendsto_fst).add (clEpsSeq_tendsto.comp tendsto_snd)
      simpa using ((h12.mul_const (1 + 3 * (L : ℝ) * (T + 1))).add
        (tendsto_const_nhds.mul (((h12.pow 2).add (h12.mul_const (T + 1))).sqrt)))
    rw [Filter.tendsto_iff_forall_eventually_mem] at hrem_tend
    have hball := hrem_tend (Set.Iio (η / 4)) (Iio_mem_nhds (by positivity))
    rw [Filter.eventually_prod_iff] at hball
    obtain ⟨P, hP, Q, hQ, hPQ⟩ := hball
    rw [Filter.eventually_atTop] at hP hQ
    obtain ⟨N₁, hN₁⟩ := hP
    obtain ⟨N₂, hN₂⟩ := hQ
    refine ⟨max N₁ N₂, fun k hk l hl ↦ ?_⟩
    have hbd := approxSeq_cauchy_bound hA hT hf_ext_int hApproxSeq hLastSeq hwx hF_lip hF_bd
      k l hr hr
    rw [sub_self, abs_zero, zero_add] at hbd
    have hux_norm : ‖u₀ - x‖ < η / 8 := by simpa [dist_eq_norm] using hux
    have hrem_lt : (clEpsSeq k + clEpsSeq l) * (1 + 3 * (L : ℝ) * (T + 1)) +
        K * Real.sqrt ((clEpsSeq k + clEpsSeq l) ^ 2 + (clEpsSeq k + clEpsSeq l) * (T + 1)) <
        η / 4 :=
      hPQ (hN₁ _ ((le_max_left _ _).trans hk)) (hN₂ _ ((le_max_right _ _).trans hl))
    have hpos3 : 0 ≤ clEpsSeq l * (L : ℝ) * (T + 1) := by
      have hL_nn : 0 ≤ (L : ℝ) := L.coe_nonneg
      have he_nn : 0 ≤ clEpsSeq l := (clEpsSeq_pos l).le
      positivity
    have h3 : (3 * clEpsSeq k + clEpsSeq l) * (L : ℝ) * (T + 1) ≤
        (clEpsSeq k + clEpsSeq l) * (3 * (L : ℝ) * (T + 1)) := by linarith
    rw [dist_eq_norm]
    change _ ≤ _ + _ + _ + _ + _ + K * _ at hbd
    linarith
  let u : ℝ → E := fun r ↦ limUnder atTop (fun k ↦ U k r)
  have hu_lim : ∀ r ∈ Set.Icc 0 (T + 1 / 2), Filter.Tendsto (fun k ↦ U k r) atTop (nhds (u r)) :=
    fun r hr ↦ (hU_cauchy r hr).tendsto_limUnder
  have hu_init : u 0 = u₀ := by
    have h0 : (fun k ↦ U k 0) = fun _ ↦ u₀ := funext fun k ↦ by
      have hk := (hApproxSeq k).isSampledEpsDiscretization.isEpsDiscretization
      rw [isEpsDiscretization_iff, isPartition_iff] at hk
      dsimp [U]
      rw [← hk.1.1, piecewiseConstApprox_zero, (hApproxSeq k).initial]
    have htend := hu_lim 0 ⟨le_rfl, by linarith⟩
    rw [h0] at htend
    exact tendsto_nhds_unique htend tendsto_const_nhds
  have hu_cont : ContinuousOn u (Set.Icc 0 T) := by
    rw [Metric.continuousOn_iff]
    intro r₁ hr₁ η hη
    obtain ⟨x, hx_dom, hux⟩ := Metric.mem_closure_iff.mp hu₀dom (η / 8) (by positivity)
    obtain ⟨w_x, hwx⟩ := hx_dom
    obtain ⟨L, M, F, hF_lip, hF_bd, hF_int⟩ :=
      exists_lipschitzWith_integral_sub_le (by linarith : (0 : ℝ) ≤ T + 1) hf_ext_int
        (by positivity : 0 < η / 16)
    let K : ℝ := M + M + ‖w_x‖ + (L : ℝ) * (2 * (T + 1))
    have hK_nonneg : 0 ≤ K := by
      have hM_nonneg : 0 ≤ M := (norm_nonneg (F 0)).trans (hF_bd 0); positivity
    let δ : ℝ := (η / 4) / (K + 1)
    refine ⟨δ, by positivity, fun r₂ hr₂ hdist ↦ ?_⟩
    have hr₁_half : r₁ ∈ Set.Icc 0 (T + 1 / 2) := ⟨hr₁.1, by linarith [hr₁.2]⟩
    have hr₂_half : r₂ ∈ Set.Icc 0 (T + 1 / 2) := ⟨hr₂.1, by linarith [hr₂.2]⟩
    have hrhs_tend : Filter.Tendsto (fun k ↦ 2 * ‖u₀ - x‖ + clEpsSeq k + clEpsSeq k +
        4 * (∫ τ in Set.Icc 0 (T + 1), ‖f_ext τ - F τ‖) +
        (3 * clEpsSeq k + clEpsSeq k) * (L : ℝ) * (T + 1) +
        K * Real.sqrt ((|r₁ - r₂| + clEpsSeq k + clEpsSeq k) ^ 2 +
          (clEpsSeq k + clEpsSeq k) * (T + 1))) atTop
        (nhds (2 * ‖u₀ - x‖ + 4 * (∫ τ in Set.Icc 0 (T + 1), ‖f_ext τ - F τ‖) +
          K * |r₁ - r₂|)) := by
      have hsqrt_t : Filter.Tendsto (fun k ↦ Real.sqrt ((|r₁ - r₂| + clEpsSeq k + clEpsSeq k) ^ 2 +
          (clEpsSeq k + clEpsSeq k) * (T + 1))) atTop (nhds |r₁ - r₂|) := by
        simpa [Real.sqrt_sq_eq_abs] using
          (((((tendsto_const_nhds (x := |r₁ - r₂|)).add clEpsSeq_tendsto).add
            clEpsSeq_tendsto).pow 2).add
            ((clEpsSeq_tendsto.add clEpsSeq_tendsto).mul_const (T + 1))).sqrt
      have hc1 : Filter.Tendsto (fun k ↦ 2 * ‖u₀ - x‖ + clEpsSeq k + clEpsSeq k +
          4 * (∫ τ in Set.Icc 0 (T + 1), ‖f_ext τ - F τ‖)) atTop
          (nhds (2 * ‖u₀ - x‖ + 4 * (∫ τ in Set.Icc 0 (T + 1), ‖f_ext τ - F τ‖))) := by
        simpa using ((tendsto_const_nhds.add clEpsSeq_tendsto).add clEpsSeq_tendsto).add
          tendsto_const_nhds
      have hc2 : Filter.Tendsto (fun k ↦ (3 * clEpsSeq k + clEpsSeq k) * (L : ℝ) * (T + 1)) atTop
          (nhds 0) := by
        simpa [mul_assoc] using ((clEpsSeq_tendsto.const_mul 3).add clEpsSeq_tendsto).mul_const
          ((L : ℝ) * (T + 1))
      simpa [add_assoc] using (hc1.add hc2).add (tendsto_const_nhds.mul hsqrt_t)
    have hlhs_tend : Filter.Tendsto (fun k ↦ ‖U k r₁ - U k r₂‖) atTop (nhds ‖u r₁ - u r₂‖) :=
      ((hu_lim r₁ hr₁_half).sub (hu_lim r₂ hr₂_half)).norm
    have hle := le_of_tendsto_of_tendsto' hlhs_tend hrhs_tend fun k ↦
      approxSeq_cauchy_bound hA hT hf_ext_int hApproxSeq hLastSeq hwx hF_lip hF_bd k k
        hr₁_half hr₂_half
    have hux_norm : ‖u₀ - x‖ < η / 8 := by simpa [dist_eq_norm] using hux
    have hK_r : K * |r₁ - r₂| < η / 4 := by
      have hr_lt : |r₁ - r₂| < δ := by simpa [Real.dist_eq, abs_sub_comm] using hdist
      calc K * |r₁ - r₂| ≤ K * δ := mul_le_mul_of_nonneg_left hr_lt.le hK_nonneg
        _ = (η / 4) * (K / (K + 1)) := by dsimp [δ]; ring
        _ < (η / 4) * 1 := mul_lt_mul_of_pos_left ((div_lt_one (by positivity)).mpr (by linarith))
            (by positivity)
        _ = η / 4 := by ring
    rw [dist_eq_norm, norm_sub_rev]
    linarith
  have hu_C : ∀ r ∈ Set.Icc 0 T, u r ∈ closure C := fun r hr ↦ by
    have hr_half : r ∈ Set.Icc 0 (T + 1 / 2) := ⟨hr.1, by linarith [hr.2]⟩
    refine isClosed_closure.mem_of_tendsto (hu_lim r hr_half) (Eventually.of_forall fun k ↦ ?_)
    have hk := (hApproxSeq k).isSampledEpsDiscretization.isEpsDiscretization
    rw [isEpsDiscretization_iff, isPartition_iff] at hk
    have hr_t : r ∈ Set.Icc (tSeq k 0) (tSeq k (Fin.last (nSeq k))) := by
      rw [hk.1.1]; exact ⟨hr.1, hr.2.trans (by linarith [hLastSeq k])⟩
    obtain ⟨m, hm⟩ := piecewiseConstApprox_mem_range hk.1.2.1 (uSeq k) hr_t
    dsimp [U]
    rw [← hm]
    exact subset_closure (hCSeq k m)
  have hu_sampled : IsSampledMildSolutionOn A f T u₀ u :=
    ⟨hu_cont, hu_init, fun ε hε ↦ sampledMild_limit_approx hA hRC hC hT hf hf_ext_int
      (fun r hr ↦ by simp only [f_ext, hr, ↓reduceIte]) hu₀C hu₀dom hfC hApproxSeq hLastSeq
      hu_lim hε⟩
  exact ⟨u, hu_sampled, hu_C, hu_sampled.isMildSolutionOn.mem_closure_dom hT⟩

/-- **Unique existence on `[0, T]` under `HasRangeConditionOn`**: combines
`exists_sampledMildSolutionOn_of_hasRangeConditionOn` with `eqOn_of_isMildSolutionOn` so the
solution is unique across all `IsMildSolutionOn` (not only sampled ones) on `[0, T]`. -/
theorem existsUnique_sampledMildSolutionOn_of_hasRangeConditionOn
    {A : E → Set E} (hA : IsAccretive A) {C : Set E} (hRC : HasRangeConditionOn A C)
    (hC : ∀ ⦃x y : E⦄, x ∈ C → y ∈ C → ∀ ⦃r : ℝ⦄, 0 < r → x + r • y ∈ C)
    {f : ℝ → E} {T : ℝ} (hT : 0 < T) (hf : IntegrableOn f (Set.Icc 0 T))
    {u₀ : E} (hu₀C : u₀ ∈ C) (hu₀dom : u₀ ∈ closure (dom A))
    (hfC : ∀ᵐ r ∂volume.restrict (Set.Icc 0 T), f r ∈ C) :
    ∃ u : ℝ → E, IsSampledMildSolutionOn A f T u₀ u ∧
      (∀ r ∈ Set.Icc 0 T, u r ∈ closure C) ∧
      (∀ v : ℝ → E, IsMildSolutionOn A f T u₀ v → Set.EqOn v u (Set.Icc 0 T)) := by
  obtain ⟨u, hu, huC, _⟩ :=
    exists_sampledMildSolutionOn_of_hasRangeConditionOn hA hRC hC hT hf hu₀C hu₀dom hfC
  exact ⟨u, hu, huC, fun v hv ↦ eqOn_of_isMildSolutionOn hA hT hf hv hu.isMildSolutionOn⟩

/-- **Unique existence on `[0, T]` for an $m$-accretive operator `A`**. -/
theorem existsUnique_sampledMildSolutionOn_of_isMAccretive
    {A : E → Set E} (hA : IsMAccretive A) {f : ℝ → E} {T : ℝ} (hT : 0 < T)
    (hf : IntegrableOn f (Set.Icc 0 T)) {u₀ : E} (hu₀dom : u₀ ∈ closure (dom A)) :
    ∃ u : ℝ → E, IsSampledMildSolutionOn A f T u₀ u ∧
      ∀ v : ℝ → E, IsMildSolutionOn A f T u₀ v → Set.EqOn v u (Set.Icc 0 T) := by
  obtain ⟨u, hu, _, huniq⟩ := existsUnique_sampledMildSolutionOn_of_hasRangeConditionOn
    hA.isAccretive hA.hasRangeConditionOn_univ (fun _ _ _ _ _ _ ↦ Set.mem_univ _) hT hf
    (Set.mem_univ u₀) hu₀dom (ae_of_all _ fun _ ↦ Set.mem_univ _)
  exact ⟨u, hu, huniq⟩

/-- **Global Crandall–Liggett–Bénilan existence on `[0, ∞)` under `HasRangeConditionOn`**:
patches compact `[0, m + 1]` solutions into a unique global sampled mild solution on `[0, ∞)`. -/
theorem exists_globalSampledMildSolution_of_hasRangeConditionOn
    {A : E → Set E} (hA : IsAccretive A) {C : Set E} (hRC : HasRangeConditionOn A C)
    (hC : ∀ ⦃x y : E⦄, x ∈ C → y ∈ C → ∀ ⦃r : ℝ⦄, 0 < r → x + r • y ∈ C)
    {f : ℝ → E} (hf : ∀ a > 0, IntegrableOn f (Set.Icc 0 a))
    {u₀ : E} (hu₀C : u₀ ∈ C) (hu₀dom : u₀ ∈ closure (dom A))
    (hfC : ∀ a > 0, ∀ᵐ r ∂volume.restrict (Set.Icc 0 a), f r ∈ C) :
    ∃ u : ℝ → E, IsGlobalSampledMildSolution A f u₀ u ∧
      (∀ r ≥ 0, u r ∈ closure C) ∧
      (∀ r ≥ 0, u r ∈ closure (dom A)) ∧
      (∀ v : ℝ → E, IsGlobalMildSolution A f u₀ v → Set.EqOn v u (Set.Ici 0)) := by
  have hcomp : ∀ n : ℕ, ∃ u_n : ℝ → E, IsSampledMildSolutionOn A f ((n : ℝ) + 1) u₀ u_n ∧
      ∀ r ∈ Set.Icc 0 ((n : ℝ) + 1), u_n r ∈ closure C := fun n ↦ by
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    obtain ⟨un, hun, hunC, _⟩ := exists_sampledMildSolutionOn_of_hasRangeConditionOn hA hRC hC hn
      (hf _ hn) hu₀C hu₀dom (hfC _ hn)
    exact ⟨un, hun, hunC⟩
  choose uSeq huSeq huCSeq using hcomp
  let u : ℝ → E := fun r ↦ uSeq (Nat.ceil r) r
  have hu_agree : ∀ {n : ℕ} {r : ℝ}, 0 ≤ r → r ≤ (n : ℝ) + 1 → u r = uSeq n r :=
    fun {n} {r} hr hle ↦ by
      let m : ℕ := Nat.ceil r
      have hm_le : r ≤ (m : ℝ) + 1 := (Nat.le_ceil r).trans (by linarith)
      let N : ℕ := max m n
      have hmN : (m : ℝ) + 1 ≤ (N : ℝ) + 1 := by
        have h1 : m ≤ N := le_max_left m n
        exact_mod_cast Nat.succ_le_succ h1
      have hnN : (n : ℝ) + 1 ≤ (N : ℝ) + 1 := by
        have h1 : n ≤ N := le_max_right m n
        exact_mod_cast Nat.succ_le_succ h1
      have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have h_res_m := (huSeq N).mono_interval hm_pos hmN
      have h_res_n := (huSeq N).mono_interval hn_pos hnN
      have hm_eq := eqOn_of_isMildSolutionOn hA hm_pos (hf _ hm_pos)
        (huSeq m).isMildSolutionOn h_res_m.isMildSolutionOn ⟨hr, hm_le⟩
      have hn_eq := eqOn_of_isMildSolutionOn hA hn_pos (hf _ hn_pos)
        h_res_n.isMildSolutionOn (huSeq n).isMildSolutionOn ⟨hr, hle⟩
      exact hm_eq.trans hn_eq
  have hu_global : IsGlobalSampledMildSolution A f u₀ u := fun a ha ↦ by
    let N : ℕ := Nat.ceil a
    have haN : a ≤ (N : ℝ) + 1 := (Nat.le_ceil a).trans (by linarith)
    have h_eqOn : Set.EqOn (uSeq N) u (Set.Icc 0 a) := fun r hr ↦
      (hu_agree hr.1 (hr.2.trans haN)).symm
    exact ((huSeq N).mono_interval ha haN).congr_eqOn ha.le h_eqOn
  exact ⟨u, hu_global,
    fun r hr ↦ huCSeq (Nat.ceil r) r ⟨hr, (Nat.le_ceil r).trans (by linarith)⟩,
    fun r hr ↦ (hu_global (by linarith : 0 < r + 1)).isMildSolutionOn.mem_closure_dom
      (by linarith) r ⟨hr, by linarith⟩,
    fun v hv ↦ eqOn_of_isGlobalMildSolution hA hf hv hu_global.isGlobalMildSolution⟩

/-- **Unique global existence on `[0, ∞)` for an $m$-accretive operator `A`**. -/
theorem existsUnique_globalSampledMildSolution_of_isMAccretive
    {A : E → Set E} (hA : IsMAccretive A)
    {f : ℝ → E} (hf : ∀ a > 0, IntegrableOn f (Set.Icc 0 a))
    {u₀ : E} (hu₀dom : u₀ ∈ closure (dom A)) :
    ∃ u : ℝ → E, IsGlobalSampledMildSolution A f u₀ u ∧
      ∀ v : ℝ → E, IsGlobalMildSolution A f u₀ v → Set.EqOn v u (Set.Ici 0) := by
  obtain ⟨u, hu, _, _, huniq⟩ := exists_globalSampledMildSolution_of_hasRangeConditionOn
    hA.isAccretive hA.hasRangeConditionOn_univ (fun _ _ _ _ _ _ ↦ Set.mem_univ _) hf
    (Set.mem_univ u₀) hu₀dom (fun _ _ ↦ ae_of_all _ fun _ ↦ Set.mem_univ _)
  exact ⟨u, hu, huniq⟩

end CrandallLiggettExistence

/-! ### Non-vacuity and separation witnesses on `ℝ` -/

section RealWitnesses

/-- Non-vacuity witness: the Cauchy problem `u' + realSignum u ∋ 0`, `u 0 = 0` on `ℝ` admits
a unique global sampled mild solution `u ≡ 0`. -/
theorem existsUnique_globalSampledMildSolution_realSignum_zero :
    IsGlobalSampledMildSolution realSignum (fun _ : ℝ ↦ (0 : ℝ)) 0 (fun _ : ℝ ↦ (0 : ℝ)) ∧
      ∀ v : ℝ → ℝ, IsGlobalMildSolution realSignum (fun _ : ℝ ↦ (0 : ℝ)) 0 v →
        Set.EqOn v (fun _ : ℝ ↦ (0 : ℝ)) (Set.Ici 0) := by
  have hzero : IsGlobalSampledMildSolution realSignum (fun _ : ℝ ↦ (0 : ℝ)) 0
      (fun _ : ℝ ↦ (0 : ℝ)) := fun a ha ↦ by
    refine ⟨continuousOn_const, rfl, fun ε hε ↦ ?_⟩
    obtain ⟨n, t, f_disc, _, hdisc⟩ := exists_sampledEpsDiscretization ha hε
      (continuousOn_const (c := (0 : ℝ))).integrableOn_Icc
    have hdisc' := hdisc
    rw [isSampledEpsDiscretization_iff, isEpsDiscretization_iff, isPartition_iff] at hdisc'
    refine ⟨n, t, f_disc, fun _ ↦ 0, ⟨hdisc, rfl, fun i ↦ ⟨0, by simp [mem_realSignum_iff], ?_⟩⟩,
      fun r hr ↦ ?_⟩
    · simp [hdisc'.2 i]
    · have hpca : piecewiseConstApprox t (fun _ : Fin (n + 1) ↦ (0 : ℝ)) r = 0 := by
        obtain ⟨k, hk⟩ := piecewiseConstApprox_mem_range hdisc'.1.1.2.1
          (fun _ : Fin (n + 1) ↦ (0 : ℝ)) (by simpa [hdisc'.1.1.1] using hr)
        exact hk.symm
      simpa [hpca] using hε
  exact ⟨hzero, fun v hv ↦ eqOn_of_isGlobalMildSolution isAccretive_realSignum
    (fun _ _ ↦ continuousOn_const.integrableOn_Icc) hv hzero.isGlobalMildSolution⟩

/-- Non-tautology witness: `r ↦ r` is not a mild solution of `u' + realSignum u ∋ 0`, `u 0 = 0`
on `[0, 1]`. -/
theorem not_isMildSolutionOn_id_realSignum_zero :
    ¬ IsMildSolutionOn realSignum (fun _ : ℝ ↦ (0 : ℝ)) 1 0 (fun r : ℝ ↦ r) := fun hid ↦ by
  have heq := eqOn_of_isMildSolutionOn isAccretive_realSignum zero_lt_one
    (continuousOn_const (c := (0 : ℝ))).integrableOn_Icc hid
    (existsUnique_globalSampledMildSolution_realSignum_zero.1 zero_lt_one).isMildSolutionOn
  have h1 := heq ⟨zero_le_one, le_rfl⟩
  norm_num at h1

end RealWitnesses

end AccretiveOperator
