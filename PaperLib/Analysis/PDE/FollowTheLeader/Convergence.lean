/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.FollowTheLeader.Basic
public import PaperLib.Analysis.PDE.FollowTheLeader.Variation
public import PaperLib.Analysis.PDE.FollowTheLeader.Wasserstein
public import PaperLib.Analysis.PDE.FollowTheLeader.DiscreteKruzkov
public import PaperLib.Analysis.PDE.ScalarLaxOleinik.KruzkovBridge
public import PaperLib.Analysis.BoundedVariation.Helly.Selection

import Mathlib.Analysis.BoundedVariation
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Convergence of Follow-the-Leader Approximations to the LWR Entropy Solution

Extracts uniform-in-time $L^1(\mathbb{R})$ subsequential limits of Follow-the-Leader Eulerian
densities via Helly selection and Cantor diagonalization, identifies every subsequential limit
as the unique global $1\mathrm{D}$ Kružkov entropy solution of
$\partial_t \rho + \partial_x(\rho v(\rho)) = 0$ using
`PaperLib.Analysis.PDE.FollowTheLeader.DiscreteKruzkov`, upgrades to full-sequence convergence in
$C([0, T]; L^1(\mathbb{R}))$, $L^1(\mathbb{R})$, $\mathrm{W}_{L,1}$, and
$L^1_{\mathrm{loc}}((0, \infty) \times \mathbb{R})$, proves strict quantile atomization
convergence, and supplies active and negative witnesses.

## Main declarations

* `FollowTheLeader.tendsto_ftlEulerianDensity_lwr_of_solution`,
  `FollowTheLeader.tendsto_ftlEulerianDensity_lwr`,
  `FollowTheLeader.tendsto_ftlEulerianDensity_strictAtomization_lwr`.
* `FollowTheLeader.ftlEulerianDensity_discrete_kruzkov_ineq_witness`,
  `FollowTheLeader.ftlEulerianDensity_strictAtomization_lwr_witness`,
  `FollowTheLeader.not_isKruzkovEntropySolution1D_greenshields_downward_step`.

## References

* Nail Baloul, Amaury Hayat, Thibault Liard, Pierre Lissy, *Traffic Flow Reconstruction from
  Limited Collected Data*, arXiv:2602.11336 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ContDiff ENNReal NNReal

namespace FollowTheLeader

open TauCeti.PDE

/-! ### 3. Subsequential Limits and Kružkov Solution Verification -/

section SubsequentialLimit

private noncomputable def nnRatSeq (j : ℕ) : ℝ :=
  (j.unpair.1 : ℝ) / ((j.unpair.2 : ℝ) + 1)

private lemma nnRatSeq_nonneg (j : ℕ) : 0 ≤ nnRatSeq j := by
  dsimp only [nnRatSeq]; positivity

private lemma uniform_cauchy_of_rational_cauchy {F : ℕ → ℝ → ℝ → ℝ} {T Lt : ℝ}
    (_hT : 0 ≤ T) (hLt : 0 ≤ Lt)
    (hInt : ∀ k t, 0 ≤ t → Integrable (F k t) volume)
    (hLip : ∀ k {s t}, 0 ≤ s → 0 ≤ t → ∫ z, |F k t z - F k s z| ≤ Lt * |t - s|)
    (hCauchy : ∀ j, ∀ ε > 0, ∃ N, ∀ k ≥ N, ∀ l ≥ N,
      ∫ z, |F k (nnRatSeq j) z - F l (nnRatSeq j) z| < ε) :
    ∀ ε > 0, ∃ N, ∀ k ≥ N, ∀ l ≥ N, ∀ t ∈ Set.Icc 0 T,
      ∫ z, |F k t z - F l t z| < ε := by
  intro ε hε; let δ : ℝ := ε / (3 * (Lt + 1)); have hδ : 0 < δ := by positivity
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
  obtain ⟨P, hP⟩ := exists_nat_gt (T * ((m : ℝ) + 1))
  choose N₀ hN₀ using fun p : ℕ ↦ hCauchy (Nat.pair p m) (ε / 3) (by positivity)
  refine ⟨(Finset.range (P + 1)).sup N₀, fun k hk l hl t ht ↦ ?_⟩
  let p : ℕ := Nat.floor (t * ((m : ℝ) + 1))
  have hp_le_P : p ≤ P := Nat.le_of_lt_succ (by
    rw [← @Nat.cast_lt ℝ]
    have h1 : (p : ℝ) ≤ t * ((m : ℝ) + 1) := Nat.floor_le (by positivity [ht.1])
    have h2 : t * ((m : ℝ) + 1) ≤ T * ((m : ℝ) + 1) :=
      mul_le_mul_of_nonneg_right ht.2 (by positivity)
    linarith [hP, show (P : ℝ) + 1 = ((P + 1 : ℕ) : ℝ) by push_cast; ring])
  let j : ℕ := Nat.pair p m
  have hN_j : N₀ p ≤ (Finset.range (P + 1)).sup N₀ :=
    Finset.le_sup (Finset.mem_range.mpr (Nat.lt_succ_of_le hp_le_P))
  have hq_dist : |t - nnRatSeq j| < δ := by
    rw [show nnRatSeq j = (p : ℝ) / ((m : ℝ) + 1) by simp [nnRatSeq, j, Nat.unpair_pair]]
    have hlo : (p : ℝ) ≤ t * ((m : ℝ) + 1) := Nat.floor_le (by positivity [ht.1])
    have hhi : t * ((m : ℝ) + 1) < (p : ℝ) + 1 := Nat.lt_floor_add_one _
    have hm1 : 0 < (m : ℝ) + 1 := by positivity
    rw [abs_of_nonneg (sub_nonneg.mpr ((div_le_iff₀ hm1).mpr hlo))]
    calc t - (p : ℝ) / ((m : ℝ) + 1) < ((p : ℝ) + 1) / ((m : ℝ) + 1) - (p : ℝ) / ((m : ℝ) + 1) :=
          by gcongr; exact (lt_div_iff₀ hm1).mpr hhi
      _ = 1 / ((m : ℝ) + 1) := by ring
      _ < δ := hm
  have hkt := hLip k (nnRatSeq_nonneg j) ht.1
  have hlt_l := hLip l ht.1 (nnRatSeq_nonneg j)
  have hkl : ∫ z, |F k (nnRatSeq j) z - F l (nnRatSeq j) z| < ε / 3 :=
    hN₀ p k (hN_j.trans hk) l (hN_j.trans hl)
  have i1 : Integrable (fun z ↦ |F k t z - F k (nnRatSeq j) z|) volume :=
    ((hInt k t ht.1).sub (hInt k _ (nnRatSeq_nonneg j))).abs
  have i2 : Integrable (fun z ↦ |F k (nnRatSeq j) z - F l (nnRatSeq j) z|) volume :=
    ((hInt k _ (nnRatSeq_nonneg j)).sub (hInt l _ (nnRatSeq_nonneg j))).abs
  have i3 : Integrable (fun z ↦ |F l (nnRatSeq j) z - F l t z|) volume :=
    ((hInt l _ (nnRatSeq_nonneg j)).sub (hInt l t ht.1)).abs
  have htri : ∫ z, |F k t z - F l t z| ≤
      (∫ z, |F k t z - F k (nnRatSeq j) z|) +
        (∫ z, |F k (nnRatSeq j) z - F l (nnRatSeq j) z|) +
        ∫ z, |F l (nnRatSeq j) z - F l t z| :=
    calc ∫ z, |F k t z - F l t z|
        ≤ ∫ z, (|F k t z - F k (nnRatSeq j) z| + |F k (nnRatSeq j) z - F l (nnRatSeq j) z| +
            |F l (nnRatSeq j) z - F l t z|) :=
          integral_mono ((hInt k t ht.1).sub (hInt l t ht.1)).abs ((i1.add i2).add i3) fun z ↦ by
            have h1 := abs_sub_le (F k t z) (F k (nnRatSeq j) z) (F l t z)
            have h2 := abs_sub_le (F k (nnRatSeq j) z) (F l (nnRatSeq j) z) (F l t z)
            linarith
      _ = (∫ z, |F k t z - F k (nnRatSeq j) z|) +
            (∫ z, |F k (nnRatSeq j) z - F l (nnRatSeq j) z|) +
            ∫ z, |F l (nnRatSeq j) z - F l t z| := by
          exact (integral_add (i1.add i2) i3).trans
            (congrArg (· + ∫ z, |F l (nnRatSeq j) z - F l t z|) (integral_add i1 i2))
  have hLt_δ : Lt * δ ≤ ε / 3 := by
    dsimp only [δ]; rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith [hLt, hε]
  rw [abs_sub_comm (nnRatSeq j) t] at hlt_l
  have h_le1 := hkt.trans (mul_le_mul_of_nonneg_left hq_dist.le hLt)
  have h_le2 := hlt_l.trans (mul_le_mul_of_nonneg_left hq_dist.le hLt)
  linarith

private lemma exists_ftlEulerianDensity_subseq_lwr
    {v vExt : ℝ → ℝ} {vMax : ℝ} (hv : IsFtLVelocity v vMax)
    (hvExt : ContDiff ℝ 1 vExt) (hvExt_eq : Set.EqOn vExt v (Set.Ici 0))
    {ρ₀ : ℝ → ℝ} {a b L M V₀ : ℝ} (hab : a ≤ b) (hM : 0 < M) (hV₀ : 0 ≤ V₀)
    (hρ_supp : ∀ z ∉ Set.Icc a b, ρ₀ z = 0) (hρ_int : Integrable ρ₀ volume)
    (hρ_mass : ∫ z in a..b, ρ₀ z = L)
    {n : ℕ → ℕ} (hn : ∀ N, 0 < n N) {w : ∀ N, Fin (n N) → ℝ} (hw : ∀ N i, 0 < w N i)
    (hw_sum : ∀ N, ∑ i, w N i = L)
    (hδ : Tendsto (fun N ↦ Finset.univ.sup' ⟨⟨0, hn N⟩, Finset.mem_univ _⟩ (w N)) atTop (𝓝 0))
    {x₀ : ∀ N, Fin (n N + 1) → ℝ} (hx₀ : ∀ N, StrictMono (x₀ N))
    (hx₀_a : ∀ N, a ≤ x₀ N 0) (hx₀_b : ∀ N, x₀ N ⟨n N, Nat.lt_succ_self (n N)⟩ ≤ b)
    (hM_bd : ∀ N, ftlMaxInitialDensity (hn N) (w N) (x₀ N) ≤ M)
    (hTV_bd : ∀ N, ftlDiscreteTV (ftlDiscreteDensity (w N) (x₀ N)) ≤ V₀)
    (hW1_init : Tendsto (fun N ↦ wassersteinL1Dist (ftlEulerianDensity (w N) (x₀ N)) ρ₀)
      atTop (𝓝 0))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    ∃ (ψ : ℕ → ℕ) (ρ : ℝ → ℝ → ℝ), StrictMono ψ ∧ Measurable (Function.uncurry ρ) ∧
      IsKruzkovEntropySolution1D (fun r ↦ r * vExt r) ρ₀ ρ ∧
      (∀ t ≥ 0, ∀ z, 0 ≤ ρ t z ∧ ρ t z ≤ M) ∧
      (∀ t ≥ 0, ∀ z ∉ Set.Icc (a + v M * t) (b + vMax * t), ρ t z = 0) ∧
      (∀ t ≥ 0, ∫ z, ρ t z = L) ∧
      (∀ T ≥ 0, ∀ ε > 0, ∃ K₀, ∀ k ≥ K₀, ∀ t ∈ Set.Icc 0 T,
        ∫ z, |ftlEulerianDensity (w (φ (ψ k)))
          (ftlTraj v vMax (w (φ (ψ k))) (x₀ (φ (ψ k))) t) z - ρ t z| < ε) := by
  let U : ℕ → ℝ → ℝ → ℝ := fun N t z ↦
    ftlEulerianDensity (w N) (ftlTraj v vMax (w N) (x₀ N) t) z
  let VMax : ℝ := max |vMax| |v M|
  have hVMax_vMax : |vMax| ≤ VMax := le_max_left _ _
  have hVMax_vM : ∀ N, |v (ftlMaxInitialDensity (hn N) (w N) (x₀ N))| ≤ VMax := fun N ↦ by
    have hM_N := (ftlMaxInitialDensity_pos (hn N) (hw N) (hx₀ N)).le
    have h1 : v M ≤ v (ftlMaxInitialDensity (hn N) (w N) (x₀ N)) :=
      hv.antitoneOn hM_N hM.le (hM_bd N)
    have h2 : v (ftlMaxInitialDensity (hn N) (w N) (x₀ N)) ≤ vMax := by
      simpa only [hv.zero_eq] using hv.antitoneOn le_rfl hM_N hM_N
    have hlo : -VMax ≤ v M := neg_le_of_abs_le (le_max_right |vMax| |v M|)
    have hhi : vMax ≤ VMax := (le_abs_self vMax).trans hVMax_vMax
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  obtain ⟨Kv, hKv⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := M)).exists_bound_of_continuousOn
    (hvExt.continuous_deriv le_rfl).continuousOn
  have hKv_lip : ∀ x ∈ Set.Icc 0 M, ∀ y ∈ Set.Icc 0 M, |v x - v y| ≤ max Kv 0 * |x - y| := by
    intro x hx y hy
    have h1 := Convex.norm_image_sub_le_of_norm_deriv_le (f := vExt)
      (fun s _ ↦ (hvExt.differentiable one_ne_zero).differentiableAt)
      (fun s hs ↦ by simpa only [Real.norm_eq_abs] using (hKv s hs).trans (le_max_left Kv 0))
      (convex_Icc 0 M) hy hx
    simpa only [Real.norm_eq_abs, hvExt_eq hx.1, hvExt_eq hy.1] using h1
  let Lt : ℝ := (M * max Kv 0 + VMax) * V₀
  have hVMax_nn : 0 ≤ VMax := (abs_nonneg vMax).trans hVMax_vMax
  have hKv_nn : 0 ≤ max Kv 0 := le_max_right Kv 0
  have hLt_nn : 0 ≤ Lt := by positivity
  have hU_mem : ∀ N {t} (_ht : 0 ≤ t) z, 0 ≤ U N t z ∧ U N t z ≤ M := fun N {t} ht z ↦
    ⟨ftlEulerianDensity_nonneg (fun i ↦ (hw N i).le)
        (strictMono_ftlTraj hv (hw N) (hx₀ N) ht).monotone z,
      (ftlEulerianDensity_ftlTraj_le (hn N) hv (hw N) (hx₀ N) ht z).trans (hM_bd N)⟩
  have hU_supp : ∀ N {t} (_ht : 0 ≤ t) z,
      z ∉ Set.Icc (a + v M * t) (b + vMax * t) → U N t z = 0 := fun N {t} ht z hz ↦ by
    refine ftlEulerianDensity_ftlTraj_eq_zero_of_notMem_Icc (hn N) hv (hw N) (hx₀ N) ht ?_
    intro hm; apply hz
    have hv_ge : v M ≤ v (ftlMaxInitialDensity (hn N) (w N) (x₀ N)) :=
      hv.antitoneOn (ftlMaxInitialDensity_pos (hn N) (hw N) (hx₀ N)).le hM.le (hM_bd N)
    exact ⟨by linarith [hm.1, hx₀_a N, mul_le_mul_of_nonneg_right hv_ge ht],
      by linarith [hm.2, hx₀_b N]⟩
  have hU_int : ∀ N t, 0 ≤ t → Integrable (U N t) volume := fun N t _ ↦
    integrable_ftlEulerianDensity (w N) (ftlTraj v vMax (w N) (x₀ N) t)
  have hU_lip : ∀ N {s t}, 0 ≤ s → 0 ≤ t → ∫ z, |U N t z - U N s z| ≤ Lt * |t - s| := by
    intro N s t hs ht
    have h := integral_abs_ftlEulerianDensity_sub_le (hn N) hv (hw N) (hx₀ N)
      (fun a ha b hb ↦ hKv_lip a ⟨ha.1, ha.2.trans (hM_bd N)⟩ b ⟨hb.1, hb.2.trans (hM_bd N)⟩)
      hVMax_vMax (hVMax_vM N) hs ht
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
    exact mul_le_mul (add_le_add (mul_le_mul_of_nonneg_right (hM_bd N) hKv_nn) le_rfl)
      (hTV_bd N) (ftlDiscreteTV_nonneg _) (by positivity)
  have hU_tv : ∀ N {t}, 0 ≤ t → eVariationOn (U N t) Set.univ ≤ V₀.toNNReal := fun N {t} ht ↦ by
    rw [eVariationOn_ftlEulerianDensity (hw N) (strictMono_ftlTraj hv (hw N) (hx₀ N) ht)]
    calc ENNReal.ofReal (ftlDiscreteTV (ftlDiscreteDensity (w N) (ftlTraj v vMax (w N) (x₀ N) t)))
        ≤ ENNReal.ofReal (ftlDiscreteTV (ftlDiscreteDensity (w N) (x₀ N))) :=
          ENNReal.ofReal_le_ofReal (ftlDiscreteTV_le_init (hn N) hv (hw N) (hx₀ N) ht)
      _ ≤ ENNReal.ofReal V₀ := ENNReal.ofReal_le_ofReal (hTV_bd N)
      _ = (V₀.toNNReal : ℝ≥0∞) := rfl
  obtain ⟨σ, g_rat, hσ_mono, hg_rat⟩ :=
    exists_diagonal_subseq (F := fun k j ↦ U (φ k) (nnRatSeq j)) fun j φ' _ ↦ by
      obtain ⟨ψ', g, hψ', -, hg, -, -⟩ := BoundedVariationOn.exists_subseq_tendsto_univ
        (f := fun k ↦ U (φ (φ' k)) (nnRatSeq j)) (x₀ := 0) (M := M) (V := V₀.toNNReal)
        (fun k ↦ by simpa only [Real.norm_eq_abs, abs_of_nonneg (hU_mem _ (nnRatSeq_nonneg j)
          0).1] using (hU_mem _ (nnRatSeq_nonneg j) 0).2)
        (fun k ↦ hU_tv _ (nnRatSeq_nonneg j))
      exact ⟨ψ', hψ', g, hg⟩
  have hU_meas_t : ∀ N t, Measurable (U N t) := fun N t ↦
    (measurable_ftlEulerianDensity v vMax (w N) (x₀ N)).comp (measurable_const.prodMk measurable_id)
  have hRat_cauchy : ∀ j, ∀ ε > 0, ∃ N₀, ∀ k ≥ N₀, ∀ l ≥ N₀,
      ∫ z, |U (φ (σ k)) (nnRatSeq j) z - U (φ (σ l)) (nnRatSeq j) z| < ε := by
    intro j ε hε; have hq_nn := nnRatSeq_nonneg j
    let A := a + v M * nnRatSeq j; let B := b + vMax * nnRatSeq j
    let bound : ℝ → ℝ := (Set.Icc A B).indicator fun _ ↦ 2 * M
    have hbound_int : Integrable bound volume :=
      (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
    have hmeas_g : Measurable (g_rat j) := measurable_of_tendsto_metrizable
      (fun k ↦ hU_meas_t (φ (σ k)) (nnRatSeq j)) (tendsto_pi_nhds.mpr (hg_rat j))
    have hg_bd : ∀ z, z ∈ Set.Icc A B → 0 ≤ g_rat j z ∧ g_rat j z ≤ M := fun z _ ↦
      ⟨ge_of_tendsto (hg_rat j z) (Eventually.of_forall fun m ↦ (hU_mem _ hq_nn z).1),
       le_of_tendsto (hg_rat j z) (Eventually.of_forall fun m ↦ (hU_mem _ hq_nn z).2)⟩
    have hg_supp : ∀ z ∉ Set.Icc A B, g_rat j z = 0 := fun z hz ↦
      tendsto_nhds_unique (hg_rat j z) (Tendsto.congr' (Eventually.of_forall fun m ↦
        (hU_supp (φ (σ m)) hq_nn z hz).symm) tendsto_const_nhds)
    have hgm : Integrable (g_rat j) volume := hbound_int.mono' hmeas_g.aestronglyMeasurable
      (Eventually.of_forall fun z ↦ by
        dsimp only [bound]
        by_cases hz : z ∈ Set.Icc A B
        · rw [Set.indicator_of_mem hz, Real.norm_eq_abs, abs_of_nonneg (hg_bd z hz).1]
          linarith [(hg_bd z hz).2, hM]
        · rw [Set.indicator_of_notMem hz, hg_supp z hz, norm_zero])
    have hg_l1 : Tendsto (fun k ↦ ∫ z, |U (φ (σ k)) (nnRatSeq j) z - g_rat j z|) atTop (𝓝 0) := by
      have hlim := tendsto_integral_of_dominated_convergence bound
        (F := fun k z ↦ |U (φ (σ k)) (nnRatSeq j) z - g_rat j z|)
        (fun k ↦ (continuous_abs.measurable.comp ((hU_meas_t (φ (σ k)) (nnRatSeq j)).sub
          hmeas_g)).aestronglyMeasurable)
        hbound_int (fun k ↦ Eventually.of_forall fun z ↦ by
          dsimp only [bound]
          by_cases hz : z ∈ Set.Icc A B
          · rw [Set.indicator_of_mem hz, Real.norm_eq_abs, abs_abs]
            exact (abs_sub _ _).trans (by
              rw [abs_of_nonneg (hU_mem (φ (σ k)) hq_nn z).1, abs_of_nonneg (hg_bd z hz).1]
              linarith [(hU_mem (φ (σ k)) hq_nn z).2, (hg_bd z hz).2])
          · rw [Set.indicator_of_notMem hz, hU_supp (φ (σ k)) hq_nn z hz, hg_supp z hz,
              sub_zero, abs_zero, norm_zero])
        (Eventually.of_forall fun z ↦ by
          simpa only [sub_self, abs_zero] using ((hg_rat j z).sub_const (g_rat j z)).abs)
      simpa only [show ∫ _ : ℝ, (0 : ℝ) = 0 by simp] using hlim
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hg_l1 (ε / 2) (half_pos hε)
    refine ⟨N₀, fun k hk l hl ↦ ?_⟩
    have h1 : ∫ z, |U (φ (σ k)) (nnRatSeq j) z - g_rat j z| < ε / 2 := by
      have := hN₀ k hk; rwa [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦
        abs_nonneg _)] at this
    have h2 : ∫ z, |U (φ (σ l)) (nnRatSeq j) z - g_rat j z| < ε / 2 := by
      have := hN₀ l hl; rwa [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦
        abs_nonneg _)] at this
    have ik : Integrable (fun z ↦ |U (φ (σ k)) (nnRatSeq j) z - g_rat j z|) volume :=
      ((hU_int (φ (σ k)) (nnRatSeq j) hq_nn).sub hgm).abs
    have il : Integrable (fun z ↦ |U (φ (σ l)) (nnRatSeq j) z - g_rat j z|) volume :=
      ((hU_int (φ (σ l)) (nnRatSeq j) hq_nn).sub hgm).abs
    have htri : ∫ z, |U (φ (σ k)) (nnRatSeq j) z - U (φ (σ l)) (nnRatSeq j) z| ≤
        (∫ z, |U (φ (σ k)) (nnRatSeq j) z - g_rat j z|) +
          ∫ z, |U (φ (σ l)) (nnRatSeq j) z - g_rat j z| := by
      rw [← integral_add ik il]
      refine integral_mono ((hU_int (φ (σ k)) (nnRatSeq j) hq_nn).sub
        (hU_int (φ (σ l)) (nnRatSeq j) hq_nn)).abs (ik.add il) fun z ↦ ?_
      simpa only [abs_sub_comm (g_rat j z)] using
        abs_sub_le (U (φ (σ k)) (nnRatSeq j) z) (g_rat j z) (U (φ (σ l)) (nnRatSeq j) z)
    linarith
  have hUnif_cauchy : ∀ m : ℕ, ∃ N_m, ∀ k ≥ N_m, ∀ l ≥ N_m, ∀ t ∈ Set.Icc 0 ((m : ℝ) + 1),
      ∫ z, |U (φ (σ k)) t z - U (φ (σ l)) t z| < (2 : ℝ) ^ (-(m : ℤ)) := fun m ↦
    uniform_cauchy_of_rational_cauchy (F := fun k ↦ U (φ (σ k)))
      (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1) hLt_nn (fun k t ht ↦ hU_int _ t ht)
      (fun k {_ _} hs ht ↦ hU_lip _ hs ht) hRat_cauchy ((2 : ℝ) ^ (-(m : ℤ))) (by positivity)
  choose N_seq hN_seq using hUnif_cauchy
  let τ_seq : ℕ → ℕ := Nat.rec (N_seq 0) fun m prev ↦ max (prev + 1) (N_seq (m + 1))
  have hτ_mono : StrictMono τ_seq := strictMono_nat_of_lt_succ fun m ↦
    Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have hN_le_τ : ∀ m, N_seq m ≤ τ_seq m := fun m ↦ by
    induction m with
    | zero => exact le_rfl
    | succ m _ => exact le_max_right _ _
  let ψ : ℕ → ℕ := σ ∘ τ_seq
  have hψ_mono : StrictMono ψ := hσ_mono.comp hτ_mono
  let V : ℕ → ℝ → ℝ → ℝ := fun m t z ↦ U (φ (ψ m)) t z
  have hV_step : ∀ m : ℕ, ∀ t ∈ Set.Icc 0 ((m : ℝ) + 1),
      ∫ z, |V (m + 1) t z - V m t z| < (2 : ℝ) ^ (-(m : ℤ)) := fun m t ht ↦
    hN_seq m (τ_seq (m + 1)) ((hN_le_τ m).trans (hτ_mono (Nat.lt_succ_self m)).le)
      (τ_seq m) (hN_le_τ m) t ht
  let ρ : ℝ → ℝ → ℝ := fun t z ↦ (Filter.liminf (fun m ↦ ENNReal.ofReal (V m t z)) atTop).toReal
  have hρ_meas : Measurable (Function.uncurry ρ) :=
    ENNReal.measurable_toReal.comp (Measurable.liminf fun m ↦ ENNReal.measurable_ofReal.comp
      (measurable_ftlEulerianDensity v vMax (w (φ (ψ m))) (x₀ (φ (ψ m)))))
  have hρ_mem : ∀ t ≥ 0, ∀ z, 0 ≤ ρ t z ∧ ρ t z ≤ M := fun t ht z ↦
    ⟨ENNReal.toReal_nonneg, by
      have hlim_le : Filter.liminf (fun m ↦ ENNReal.ofReal (V m t z)) atTop ≤ ENNReal.ofReal M :=
        Filter.liminf_le_of_frequently_le (Eventually.frequently (Eventually.of_forall fun m ↦
          ENNReal.ofReal_le_ofReal (hU_mem _ ht z).2))
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hlim_le).trans_eq
        (ENNReal.toReal_ofReal hM.le)⟩
  have hρ_supp_t : ∀ t ≥ 0, ∀ z ∉ Set.Icc (a + v M * t) (b + vMax * t), ρ t z = 0 :=
    fun t ht z hz ↦ by
    have h0 : ∀ m, ENNReal.ofReal (V m t z) = 0 := fun m ↦ by
      dsimp only [V]; rw [hU_supp _ ht z hz, ENNReal.ofReal_zero]
    simp [ρ, h0]
  have hρ_int_t : ∀ {t : ℝ}, 0 ≤ t → Integrable (ρ t) volume := fun {t} ht ↦ by
    let bound : ℝ → ℝ := (Set.Icc (a + v M * t) (b + vMax * t)).indicator fun _ ↦ M
    have hbound : Integrable bound volume :=
      (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
    refine hbound.mono' (hρ_meas.comp (measurable_const.prodMk measurable_id)
      ).aestronglyMeasurable (Eventually.of_forall fun z ↦ ?_)
    dsimp only [bound]
    by_cases hz : z ∈ Set.Icc (a + v M * t) (b + vMax * t)
    · rw [Set.indicator_of_mem hz, Real.norm_eq_abs, abs_of_nonneg (hρ_mem t ht z).1]
      exact (hρ_mem t ht z).2
    · rw [Set.indicator_of_notMem hz, hρ_supp_t t ht z hz, norm_zero]
  have h_l1_geom : ∀ {t : ℝ}, 0 ≤ t → ∀ {k : ℕ}, t ≤ (k : ℝ) + 1 →
      ∫ z, |V k t z - ρ t z| ≤ (2 : ℝ) ^ (-(k : ℤ)) * 2 := by
    intro t ht k hk
    let D : ℝ → ℝ≥0∞ := fun z ↦ ∑' j : ℕ, ‖V (k + j + 1) t z - V (k + j) t z‖ₑ
    have hDm : ∀ j : ℕ, Measurable (fun z ↦ ‖V (k + j + 1) t z - V (k + j) t z‖ₑ) := fun j ↦
      ((hU_meas_t _ t).sub (hU_meas_t _ t)).eNorm
    have hD_int : ∫⁻ z, D z ≤ (2⁻¹ : ℝ≥0∞) ^ k * 2 := by
      rw [lintegral_tsum fun j ↦ (hDm j).aemeasurable]
      have hterm : ∀ j : ℕ, ∫⁻ z, ‖V (k + j + 1) t z - V (k + j) t z‖ₑ ≤
          (2⁻¹ : ℝ≥0∞) ^ (k + j) := fun j ↦ by
        have hint_j : Integrable (fun z ↦ V (k + j + 1) t z - V (k + j) t z) volume :=
          (hU_int (φ (ψ (k + j + 1))) t ht).sub (hU_int (φ (ψ (k + j))) t ht)
        rw [← ofReal_integral_norm_eq_lintegral_eNorm hint_j]
        have hstep_j := hV_step (k + j) t ⟨ht, by
          have : (k : ℝ) + 1 ≤ ((k + j : ℕ) : ℝ) + 1 := by push_cast; linarith
          exact hk.trans this⟩
        have hzpow : ENNReal.ofReal ((2 : ℝ) ^ (-((k + j : ℕ) : ℤ))) = (2⁻¹ : ℝ≥0∞) ^ (k + j) := by
          rw [zpow_neg, zpow_natCast, ← inv_pow, ENNReal.ofReal_pow (by norm_num),
            ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
        exact (ENNReal.ofReal_le_ofReal hstep_j.le).trans_eq hzpow
      calc ∑' j : ℕ, ∫⁻ z, ‖V (k + j + 1) t z - V (k + j) t z‖ₑ
          ≤ ∑' j : ℕ, (2⁻¹ : ℝ≥0∞) ^ (k + j) := tsum_le_tsum hterm
        _ = (2⁻¹ : ℝ≥0∞) ^ k * ∑' j : ℕ, (2⁻¹ : ℝ≥0∞) ^ j := by
            simp_rw [pow_add, ENNReal.tsum_mul_left]
        _ = (2⁻¹ : ℝ≥0∞) ^ k * 2 := by
            rw [ENNReal.tsum_geometric]; congr 1
            have hhalf : (1 : ℝ≥0∞) - 2⁻¹ = 2⁻¹ := by
              rw [← ENNReal.toReal_eq_toReal_iff' (ENNReal.sub_ne_top (by simp)) (by simp)]
              norm_num
            rw [hhalf, inv_inv]
    have hD_top : ∫⁻ z, D z < ⊤ :=
      hD_int.trans_lt (ENNReal.mul_lt_top (ENNReal.pow_lt_top (by simp)) (by simp))
    have hD_fin : ∀ᵐ z ∂volume, D z ≠ ⊤ :=
      (ae_lt_top' (AEMeasurable.tsum fun j ↦ (hDm j).aemeasurable) hD_top.ne).mono
        fun _ hz ↦ hz.ne
    have hae_le : ∀ᵐ z ∂volume, ‖V k t z - ρ t z‖ₑ ≤ D z := by
      filter_upwards [hD_fin] with z hz_top
      have hs_nn : Summable (fun j ↦ ‖V (k + j + 1) t z - V (k + j) t z‖₊) := by
        rw [← ENNReal.tsum_coe_ne_top_iff_summable]
        simpa only [eNorm_eq_nnNorm, D] using hz_top
      have hs_real : Summable (fun n : ℕ ↦ dist (V (k + n) t z) (V (k + (n + 1)) t z)) := by
        refine (NNReal.summable_coe.mpr hs_nn).congr fun n ↦ ?_
        rw [Real.dist_eq, coe_nnNorm, Real.norm_eq_abs, abs_sub_comm, Nat.add_assoc]
      have hcs : CauchySeq (fun j ↦ V (k + j) t z) := cauchySeq_of_summable_dist hs_real
      obtain ⟨L_z, hL_z⟩ := cauchySeq_tendsto_of_complete hcs
      have hL_nn : 0 ≤ L_z :=
        ge_of_tendsto hL_z (Eventually.of_forall fun j ↦ (hU_mem _ ht z).1)
      have hL_ofReal : Tendsto (fun j ↦ ENNReal.ofReal (V (k + j) t z)) atTop
          (𝓝 (ENNReal.ofReal L_z)) := ENNReal.continuous_ofReal.tendsto L_z |>.comp hL_z
      have hliminf_eq : Filter.liminf (fun m ↦ ENNReal.ofReal (V m t z)) atTop =
          ENNReal.ofReal L_z := by
        have hL_ofReal' : Tendsto (fun j ↦ ENNReal.ofReal (V (j + k) t z)) atTop
            (𝓝 (ENNReal.ofReal L_z)) := by simpa only [add_comm k] using hL_ofReal
        exact ((Filter.tendsto_add_atTop_iff_nat k).mp hL_ofReal').liminf_eq
      have hρ_eq : ρ t z = L_z := by
        dsimp only [ρ]; rw [hliminf_eq, ENNReal.toReal_ofReal hL_nn]
      rw [hρ_eq, eNorm_sub_rev]
      have hj_le : ∀ j : ℕ, ‖V (k + j) t z - V k t z‖ₑ ≤ D z := fun j ↦ by
        have htel : V (k + j) t z - V k t z =
            ∑ m ∈ Finset.range j, (V (k + m + 1) t z - V (k + m) t z) := by
          induction j with
          | zero => simp
          | succ j ih => rw [Finset.sum_range_succ, ← ih, ← Nat.add_assoc]; ring
        rw [htel]
        calc ‖∑ m ∈ Finset.range j, (V (k + m + 1) t z - V (k + m) t z)‖ₑ
            ≤ ∑ m ∈ Finset.range j, ‖V (k + m + 1) t z - V (k + m) t z‖ₑ := eNorm_sum_le _ _
          _ ≤ D z := sum_le_tsum (Finset.range j)
      have hcont_enorm : Tendsto (fun j ↦ ‖V (k + j) t z - V k t z‖ₑ) atTop
          (𝓝 ‖L_z - V k t z‖ₑ) := (hL_z.sub_const (V k t z)).eNorm
      exact le_of_tendsto hcont_enorm (Eventually.of_forall hj_le)
    have hint_diff : Integrable (fun z ↦ V k t z - ρ t z) volume :=
      (hU_int (φ (ψ k)) t ht).sub (hρ_int_t ht)
    have hlint_le : ENNReal.ofReal (∫ z, |V k t z - ρ t z|) ≤
        ENNReal.ofReal ((2 : ℝ) ^ (-(k : ℤ)) * 2) := by
      simp_rw [← Real.norm_eq_abs]
      rw [ofReal_integral_norm_eq_lintegral_eNorm hint_diff]
      calc ∫⁻ z, ‖V k t z - ρ t z‖ₑ ≤ ∫⁻ z, D z := lintegral_mono_ae hae_le
        _ ≤ (2⁻¹ : ℝ≥0∞) ^ k * 2 := hD_int
        _ = ENNReal.ofReal ((2 : ℝ) ^ (-(k : ℤ)) * 2) := by
            rw [ENNReal.ofReal_mul (by positivity), zpow_neg, zpow_natCast, ← inv_pow,
              ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos (by norm_num)]
            simp
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hlint_le
  have hUnif_l1 : ∀ T ≥ 0, ∀ ε > 0, ∃ K₀, ∀ k ≥ K₀, ∀ t ∈ Set.Icc 0 T,
      ∫ z, |V k t z - ρ t z| < ε := by
    intro T hT ε hε
    have hpow : Tendsto (fun k : ℕ ↦ ((2⁻¹ : ℝ) ^ k) * 2) atTop (𝓝 0) := by
      simpa only [zero_mul] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2⁻¹ : ℝ)) (by norm_num)
          (by norm_num)).mul_const 2
    obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.mp hpow ε hε
    refine ⟨max (Nat.ceil T) K₁, fun k hk t ht ↦ ?_⟩
    have htk : t ≤ (k : ℝ) + 1 := ht.2.trans ((Nat.le_ceil T).trans (by
      have : Nat.ceil T ≤ k := (le_max_left _ _).trans hk
      exact_mod_cast this.trans (Nat.le_succ k)))
    have h1 := h_l1_geom ht.1 htk
    have h2 : (2 : ℝ) ^ (-(k : ℤ)) * 2 < ε := by
      have hk1 := hK₁ k ((le_max_right _ _).trans hk)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hk1
      simpa only [zpow_neg, zpow_natCast, ← inv_pow] using hk1
    exact h1.trans_lt h2
  have hρ_mass_t : ∀ t ≥ 0, ∫ z, ρ t z = L := fun t ht ↦ by
    have hconv : Tendsto (fun k ↦ ∫ z, V k t z) atTop (𝓝 (∫ z, ρ t z)) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨K₀, hK₀⟩ := hUnif_l1 t ht ε hε
      refine ⟨K₀, fun k hk ↦ ?_⟩
      rw [Real.dist_eq, show (∫ z, V k t z) - ∫ z, ρ t z = ∫ z, (V k t z - ρ t z) from
        (integral_sub (hU_int _ t ht) (hρ_int_t ht)).symm]
      calc ‖∫ z, (V k t z - ρ t z)‖ ≤ ∫ z, ‖V k t z - ρ t z‖ := norm_integral_le_integral_norm _
        _ = ∫ z, |V k t z - ρ t z| := by simp only [Real.norm_eq_abs]
        _ < ε := hK₀ k hk t ⟨ht, le_rfl⟩
    have hconst_L : Tendsto (fun k ↦ ∫ z, V k t z) atTop (𝓝 L) := by
      have heq : (fun _ : ℕ ↦ L) = fun k ↦ ∫ z, V k t z := funext fun k ↦ by
        dsimp only [V, U]
        exact ((integral_ftlEulerianDensity_ftlTraj_eq_sum hv (hw _) (hx₀ _) ht).trans
          (hw_sum _)).symm
      rw [← heq]; exact tendsto_const_nhds
    exact tendsto_nhds_unique hconv hconst_L
  have hρ_init : ρ 0 =ᵐ[volume] ρ₀ := by
    have hρ0_supp : ∀ᵐ z ∂volume, z ∉ Set.Icc a b → ρ 0 z = 0 :=
      Eventually.of_forall fun z hz ↦ hρ_supp_t 0 le_rfl z (by simpa using hz)
    have hρ₀_ae_supp : ∀ᵐ z ∂volume, z ∉ Set.Icc a b → ρ₀ z = 0 := Eventually.of_forall hρ_supp
    have hρ₀_tot : ∫ z, ρ₀ z = L := by
      rw [← hρ_mass, integral_eq_intervalIntegral_of_ae_zero_outside hρ_int hρ₀_ae_supp]
    have hW0 : wassersteinL1Dist (ρ 0) ρ₀ = 0 := by
      refine le_antisymm ?_ (wassersteinL1Dist_nonneg _ _)
      have hconv : Tendsto (fun k ↦ wassersteinL1Dist (ρ 0) (V k 0) +
          wassersteinL1Dist (V k 0) ρ₀) atTop (𝓝 0) := by
        have h1_int : Tendsto (fun k ↦ ∫ z, |ρ 0 z - V k 0 z|) atTop (𝓝 0) := by
          rw [Metric.tendsto_atTop]; intro ε hε
          obtain ⟨K₀, hK₀⟩ := hUnif_l1 0 le_rfl ε hε
          refine ⟨K₀, fun k hk ↦ ?_⟩
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)]
          simpa only [abs_sub_comm] using hK₀ k hk 0 ⟨le_rfl, le_rfl⟩
        have h1 : Tendsto (fun k ↦ (b - a) * ∫ z, |ρ 0 z - V k 0 z|) atTop (𝓝 0) := by
          simpa only [mul_zero] using (tendsto_const_nhds (x := b - a)).mul h1_int
        have h1' : Tendsto (fun k ↦ wassersteinL1Dist (ρ 0) (V k 0)) atTop (𝓝 0) :=
          tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1
            (fun k ↦ wassersteinL1Dist_nonneg _ _) fun k ↦ by
              refine wassersteinL1Dist_le_sub_mul_integral_abs_sub hab (hρ_int_t le_rfl)
                (hU_int _ 0 le_rfl) hρ0_supp (Eventually.of_forall fun z hz ↦
                  hU_supp _ le_rfl z (by simpa using hz)) ?_
              rw [hρ_mass_t 0 le_rfl]; dsimp only [V, U]
              rw [integral_ftlEulerianDensity_ftlTraj_eq_sum hv (hw _) (hx₀ _) le_rfl, hw_sum _]
        have h2' : Tendsto (fun k ↦ wassersteinL1Dist (V k 0) ρ₀) atTop (𝓝 0) := by
          have : (fun k ↦ wassersteinL1Dist (V k 0) ρ₀) =
              fun k ↦ wassersteinL1Dist (ftlEulerianDensity (w (φ (ψ k))) (x₀ (φ (ψ k)))) ρ₀ :=
            funext fun k ↦ by dsimp only [V, U]; rw [ftlTraj_zero]
          rw [this]; exact hW1_init.comp (hφ.comp hψ_mono).tendsto_atTop
        simpa only [add_zero] using h1'.add h2'
      refine ge_of_tendsto hconv (Eventually.of_forall fun k ↦ ?_)
      refine wassersteinL1Dist_triangle ?_ ?_
      · exact integrable_cdfDensity_sub (hρ_int_t le_rfl) (hU_int _ 0 le_rfl) hρ0_supp
          (Eventually.of_forall fun z hz ↦ hU_supp _ le_rfl z (by simpa using hz)) (by
            rw [hρ_mass_t 0 le_rfl]; dsimp only [V, U]
            rw [integral_ftlEulerianDensity_ftlTraj_eq_sum hv (hw _) (hx₀ _) le_rfl, hw_sum _])
      · exact integrable_cdfDensity_sub (hU_int _ 0 le_rfl) hρ_int
          (Eventually.of_forall fun z hz ↦ hU_supp _ le_rfl z (by simpa using hz))
          hρ₀_ae_supp (by
            rw [hρ₀_tot]; dsimp only [V, U]
            rw [integral_ftlEulerianDensity_ftlTraj_eq_sum hv (hw _) (hx₀ _) le_rfl, hw_sum _])
    have hcdf_int_zero : ∫ z, |cdfDensity (ρ 0) z - cdfDensity ρ₀ z| = 0 := by
      simpa only [wassersteinL1Dist_def] using hW0
    have hcdf_int : Integrable (fun z ↦ cdfDensity (ρ 0) z - cdfDensity ρ₀ z) volume :=
      integrable_cdfDensity_sub (hρ_int_t le_rfl) hρ_int hρ0_supp hρ₀_ae_supp
        (by rw [hρ_mass_t 0 le_rfl, hρ₀_tot])
    have hae_cdf : (fun z ↦ |cdfDensity (ρ 0) z - cdfDensity ρ₀ z|) =ᵐ[volume] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ ↦ abs_nonneg _) hcdf_int.abs).mp hcdf_int_zero
    have hcdf_eq : ∀ z, cdfDensity (ρ 0) z = cdfDensity ρ₀ z := fun z ↦ sub_eq_zero.mp <|
      congrFun (Measure.eq_of_ae_eq (by
        filter_upwards [hae_cdf] with y hy; simpa using abs_eq_zero.mp hy)
        ((continuous_cdfDensity (hρ_int_t le_rfl)).sub (continuous_cdfDensity hρ_int))
        continuous_zero) z
    exact ae_eq_of_cdfDensity_eq (hρ_int_t le_rfl) hρ_int hcdf_eq
  have hρ_lip : ∀ {s t}, 0 ≤ s → 0 ≤ t → ∫ z, |ρ t z - ρ s z| ≤ Lt * |t - s| := fun {s t} hs ht ↦ by
    have hlim : Tendsto (fun k ↦ ∫ z, |V k t z - V k s z|) atTop (𝓝 (∫ z, |ρ t z - ρ s z|)) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨K₁, hK₁⟩ := hUnif_l1 t ht (ε / 2) (half_pos hε)
      obtain ⟨K₂, hK₂⟩ := hUnif_l1 s hs (ε / 2) (half_pos hε)
      refine ⟨max K₁ K₂, fun k hk ↦ ?_⟩
      have h1 := hK₁ k ((le_max_left _ _).trans hk) t ⟨ht, le_rfl⟩
      have h2 := hK₂ k ((le_max_right _ _).trans hk) s ⟨hs, le_rfl⟩
      have iV : Integrable (fun z ↦ |V k t z - V k s z|) volume :=
        ((hU_int (φ (ψ k)) t ht).sub (hU_int (φ (ψ k)) s hs)).abs
      have iρ : Integrable (fun z ↦ |ρ t z - ρ s z|) volume :=
        ((hρ_int_t ht).sub (hρ_int_t hs)).abs
      have i1 : Integrable (fun z ↦ |V k t z - ρ t z|) volume :=
        ((hU_int (φ (ψ k)) t ht).sub (hρ_int_t ht)).abs
      have i2 : Integrable (fun z ↦ |V k s z - ρ s z|) volume :=
        ((hU_int (φ (ψ k)) s hs).sub (hρ_int_t hs)).abs
      have idiff : Integrable (fun z ↦ |V k t z - ρ t z| + |V k s z - ρ s z|) volume := i1.add i2
      have hbd : |(∫ z, |V k t z - V k s z|) - (∫ z, |ρ t z - ρ s z|)| ≤
          (∫ z, |V k t z - ρ t z|) + ∫ z, |V k s z - ρ s z| := by
        rw [← integral_sub iV iρ, ← integral_add i1 i2]
        refine (norm_integral_le_integral_norm _).trans (integral_mono (iV.sub iρ).norm idiff
          fun z ↦ ?_)
        rw [Real.norm_eq_abs]
        have hrew : (V k t z - V k s z) - (ρ t z - ρ s z) =
            (V k t z - ρ t z) - (V k s z - ρ s z) := by ring
        calc |(|V k t z - V k s z| - |ρ t z - ρ s z|)|
            ≤ |(V k t z - V k s z) - (ρ t z - ρ s z)| := abs_abs_sub_abs_le_abs_sub _ _
          _ = |(V k t z - ρ t z) - (V k s z - ρ s z)| := by rw [hrew]
          _ ≤ |V k t z - ρ t z| + |V k s z - ρ s z| := abs_sub _ _
      rw [Real.dist_eq]; exact hbd.trans_lt (by linarith)
    exact le_of_tendsto hlim (Eventually.of_forall fun k ↦ hU_lip _ hs ht)
  let f : ℝ → ℝ := fun r ↦ r * vExt r
  have hf1 : ContDiff ℝ 1 f := contDiff_id.mul hvExt
  have hKruz : IsKruzkovEntropySolution1D f ρ₀ ρ := by
    refine ⟨?_, fun t ht ↦ (hρ_int_t ht).locallyIntegrable, hρ_init, ?_, ?_⟩
    · refine memLp_top_of_bound
        (hρ_meas.aestronglyMeasurable.mono_measure Measure.restrict_le_self) M ?_
      filter_upwards [ae_restrict_mem (isOpen_Ioi.prod isOpen_univ).measurableSet] with p hp
      rw [Function.uncurry_apply_pair, Real.norm_eq_abs, abs_of_nonneg (hρ_mem p.1 hp.1.le p.2).1]
      exact (hρ_mem p.1 hp.1.le p.2).2
    · intro K _ t₀ ht₀
      have hlim0 : Tendsto (fun t : ℝ ↦ ENNReal.ofReal (Lt * |t - t₀|)) (𝓝[Set.Ici 0] t₀) (𝓝 0) :=
        by
          have hsub : Tendsto (fun t : ℝ ↦ Lt * |t - t₀|) (𝓝 t₀) (𝓝 (Lt * |t₀ - t₀|)) :=
            ((continuous_const.mul (continuous_id.sub continuous_const).abs).continuousAt).tendsto
          have h0 : Tendsto (fun t : ℝ ↦ Lt * |t - t₀|) (𝓝[Set.Ici 0] t₀) (𝓝 0) := by
            simpa only [sub_self, abs_zero, mul_zero] using hsub.mono_left nhdsWithin_le_nhds
          simpa only [Function.comp_def, ENNReal.ofReal_zero] using
            (ENNReal.continuous_ofReal.tendsto 0).comp h0
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim0
        (Eventually.of_forall fun _ ↦ bot_le) ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 ≤ t)
      have he1 : eLpNorm (fun x ↦ ρ t x - ρ t₀ x) 1 (volume.restrict K) ≤
          eLpNorm (fun x ↦ ρ t x - ρ t₀ x) 1 volume :=
        eLpNorm_mono_measure _ Measure.restrict_le_self
      refine he1.trans ?_
      have hint_sub : Integrable (fun x ↦ ρ t x - ρ t₀ x) volume :=
        (hρ_int_t ht).sub (hρ_int_t ht₀)
      rw [eLpNorm_one_eq_lintegral_eNorm, ← ofReal_integral_norm_eq_lintegral_eNorm hint_sub]
      · exact ENNReal.ofReal_le_ofReal (hρ_lip ht₀ ht)
      · exact hint_sub.aestronglyMeasurable
    · obtain ⟨Mf, hMf⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := M)).exists_bound_of_continuousOn
        hf1.continuous.continuousOn
      obtain ⟨Mf', hMf'⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := M)).exists_bound_of_continuousOn
        (hf1.continuous_deriv le_rfl).continuousOn
      have hloc_bd : ∀ {g : ℝ × ℝ → ℝ}, Measurable g → (∀ p ∈ Set.Ioi (0 : ℝ) ×ˢ Set.univ,
          |g p| ≤ max Mf M) → LocallyIntegrableOn g (Set.Ioi 0 ×ˢ Set.univ) volume := by
        intro g hg_m hg_bd p _
        refine ⟨(Set.Ioi 0 ×ˢ Set.univ) ∩ Metric.closedBall p 1,
          inter_mem_nhdsWithin _ (Metric.closedBall_mem_nhds p zero_lt_one), ?_⟩
        have hconst : IntegrableOn (fun _ : ℝ × ℝ ↦ max Mf M)
            ((Set.Ioi 0 ×ˢ Set.univ) ∩ Metric.closedBall p 1) volume :=
          (integrableOn_const (hs := (isCompact_closedBall p 1).measure_lt_top.ne)
            (C := max Mf M)).mono_set Set.inter_subset_right
        refine hconst.mono' (hg_m.aestronglyMeasurable.mono_measure Measure.restrict_le_self) ?_
        filter_upwards [ae_restrict_mem ((isOpen_Ioi.prod isOpen_univ).measurableSet.inter
          measurableSet_closedBall)] with q hq
        rw [Real.norm_eq_abs]; exact hg_bd q hq.1
      refine ⟨hloc_bd hρ_meas fun p hp ↦ ?_, hloc_bd (hf1.continuous.measurable.comp hρ_meas)
        fun p hp ↦ ?_, fun k₀ φtest hφtest ↦ ?_⟩
      · rw [Function.uncurry_apply_pair, abs_of_nonneg (hρ_mem p.1 hp.1.le p.2).1]
        exact (hρ_mem p.1 hp.1.le p.2).2.trans (le_max_right _ _)
      · rw [Function.comp_apply, Function.uncurry_apply_pair]
        exact (Real.norm_eq_abs _ ▸ hMf _ (hρ_mem p.1 hp.1.le p.2)).trans (le_max_left _ _)
      have hφ1 : ContDiff ℝ 1 φtest := hφtest.isSmoothCompactTestOn.contDiff.of_le (by simp)
      let φt : ℝ × ℝ → ℝ := fun p ↦ deriv (fun s ↦ φtest (s, p.2)) p.1
      let φx : ℝ × ℝ → ℝ := fun p ↦ deriv (fun y ↦ φtest (p.1, y)) p.2
      have hφt_eq : φt = fun p ↦ fderiv ℝ φtest p (1, 0) := funext (deriv_fst_eq_fderiv hφ1)
      have hφx_eq : φx = fun p ↦ fderiv ℝ φtest p (0, 1) :=
        funext fun p ↦ (hasDerivAt_snd_of_contDiff hφ1 p).deriv
      have hφt_c : Continuous φt := by
        rw [hφt_eq]; exact ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).continuous).comp
          (hφ1.continuous_fderiv one_ne_zero)
      have hφx_c : Continuous φx := by
        rw [hφx_eq]; exact ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).continuous).comp
          (hφ1.continuous_fderiv one_ne_zero)
      by_cases hts_empty : tsupport φtest = ∅
      · have h0t : ∀ p : ℝ × ℝ, deriv (fun s ↦ φtest (s, p.2)) p.1 = 0 := fun p ↦ by
          have hf0 := fderiv_eq_zero_of_notMem_tsupport (by simp [hts_empty] : p ∉ tsupport φtest)
          change φt p = 0; rw [congrFun hφt_eq p, hf0]; simp
        have h0x : ∀ p : ℝ × ℝ, deriv (fun y ↦ φtest (p.1, y)) p.2 = 0 := fun p ↦ by
          have hf0 := fderiv_eq_zero_of_notMem_tsupport (by simp [hts_empty] : p ∉ tsupport φtest)
          change φx p = 0; rw [congrFun hφx_eq p, hf0]; simp
        simp only [h0t, h0x, mul_zero, add_zero, integral_zero, le_refl]
      have hts_ne : (tsupport φtest).Nonempty := ne_empty_iff_nonempty.mp hts_empty
      have hts_comp := hφtest.isSmoothCompactTestOn.hasCompactSupport.isCompact
      obtain ⟨p_max, hp_max, hp_max_ge⟩ :=
        hts_comp.exists_isMaxOn hts_ne continuous_fst.continuousOn
      let T : ℝ := p_max.1 + 1
      have hT : 0 < T := by
        have hp_pos : (0 : ℝ) < p_max.1 := (hφtest.isSmoothCompactTestOn.tsupport_subset hp_max).1
        dsimp only [T]; linarith
      have hφ_T : tsupport φtest ⊆ Set.Ioo 0 T ×ˢ Set.univ := fun p hp ↦
        ⟨⟨(hφtest.isSmoothCompactTestOn.tsupport_subset hp).1,
          lt_of_le_of_lt (hp_max_ge hp) (lt_add_one p_max.1)⟩, trivial⟩
      obtain ⟨Cφt, hCφt⟩ := hts_comp.exists_bound_of_continuousOn hφt_c.continuousOn
      obtain ⟨Cφx, hCφx⟩ := hts_comp.exists_bound_of_continuousOn hφx_c.continuousOn
      let Mt : ℝ := max Cφt 0; let Mx : ℝ := max Cφx 0
      have hCφt_all : ∀ p : ℝ × ℝ, |φt p| ≤ Mt := fun p ↦ by
        by_cases hp : p ∈ tsupport φtest
        · exact (hCφt p hp).trans (le_max_left _ _)
        · have hf0 := fderiv_eq_zero_of_notMem_tsupport hp
          rw [show φt p = 0 by rw [congrFun hφt_eq p, hf0]; simp, abs_zero]
          exact le_max_right _ _
      have hCφx_all : ∀ p : ℝ × ℝ, |φx p| ≤ Mx := fun p ↦ by
        by_cases hp : p ∈ tsupport φtest
        · exact (hCφx p hp).trans (le_max_left _ _)
        · have hf0 := fderiv_eq_zero_of_notMem_tsupport hp
          rw [show φx p = 0 by rw [congrFun hφx_eq p, hf0]; simp, abs_zero]
          exact le_max_right _ _
      have hf_lip : ∀ x ∈ Set.Icc 0 M, ∀ y ∈ Set.Icc 0 M, |f x - f y| ≤ max Mf' 0 * |x - y| :=
        fun x hx y hy ↦ by
          simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_deriv_le
            (fun s _ ↦ (hf1.differentiable one_ne_zero).differentiableAt)
            (fun s hs ↦ by simpa only [Real.norm_eq_abs] using (hMf' s hs).trans (le_max_left _ _))
            (convex_Icc 0 M) hy hx
      have hdisc : ∀ m : ℕ,
          -(T * (Finset.univ.sup' ⟨⟨0, hn (φ (ψ m))⟩, Finset.mem_univ _⟩ (w (φ (ψ m)))) *
              max Kv 0 * V₀ * Mx) ≤
            ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.univ,
              (|V m p.1 p.2 - k₀| * φt p + kruzkovFlux f k₀ (V m p.1 p.2) * φx p) := fun m ↦ by
        have h1 := ftlEulerianDensity_discrete_kruzkov_ineq (hn (φ (ψ m))) hv hvExt hvExt_eq
          (hw (φ (ψ m))) (hx₀ (φ (ψ m))) (Kv := max Kv 0) (T := T) (Cφx := Mx)
          (fun a ha b hb ↦ hKv_lip a ⟨ha.1, ha.2.trans (hM_bd _)⟩ b ⟨hb.1, hb.2.trans (hM_bd _)⟩)
          hT hφtest hφ_T (fun p ↦ hCφx_all p) k₀
        refine le_trans ?_ h1
        have hW_nn : 0 ≤ Finset.univ.sup' ⟨⟨0, hn (φ (ψ m))⟩, Finset.mem_univ _⟩ (w (φ (ψ m))) :=
          (hw _ ⟨0, hn _⟩).le.trans (Finset.le_sup' _ (Finset.mem_univ _))
        have h_nn1 : 0 ≤ T * Finset.univ.sup' ⟨⟨0, hn (φ (ψ m))⟩, Finset.mem_univ _⟩
            (w (φ (ψ m))) * max Kv 0 :=
          mul_nonneg (mul_nonneg hT.le hW_nn) (le_max_right _ _)
        rw [neg_le_neg_iff]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hTV_bd _) h_nn1)
          (le_max_right _ _)
      have hLHS_lim : Tendsto (fun m ↦ -(T *
            (Finset.univ.sup' ⟨⟨0, hn (φ (ψ m))⟩, Finset.mem_univ _⟩ (w (φ (ψ m)))) *
            max Kv 0 * V₀ * Mx)) atTop (𝓝 0) := by
        have hδ' : Tendsto (fun m ↦ Finset.univ.sup'
            ⟨⟨0, hn (φ (ψ m))⟩, Finset.mem_univ _⟩ (w (φ (ψ m)))) atTop (𝓝 0) :=
          hδ.comp (hφ.comp hψ_mono).tendsto_atTop
        have h0 : Tendsto (fun m ↦ T *
            (Finset.univ.sup' ⟨⟨0, hn (φ (ψ m))⟩, Finset.mem_univ _⟩ (w (φ (ψ m)))) *
            max Kv 0 * V₀ * Mx) atTop (𝓝 0) := by
          have h1 := ((tendsto_const_nhds (x := T).mul hδ').mul_const (max Kv 0)).mul_const V₀
            |>.mul_const Mx
          simpa only [mul_zero, zero_mul] using h1
        simpa only [neg_zero] using h0.neg
      have hRHS_lim : Tendsto (fun m ↦ ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.univ,
            (|V m p.1 p.2 - k₀| * φt p + kruzkovFlux f k₀ (V m p.1 p.2) * φx p)) atTop
          (𝓝 (∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.univ,
            (|ρ p.1 p.2 - k₀| * φt p + kruzkovFlux f k₀ (ρ p.1 p.2) * φx p))) := by
        let R_T : ℝ := max (|a| + |v M| * T) (|b| + |vMax| * T) + 1
        have hR_box : ∀ p : ℝ × ℝ, p.1 ∈ Set.Icc 0 T → p.2 ∉ Set.Icc (-R_T) R_T →
            p.2 ∉ Set.Icc (a + v M * p.1) (b + vMax * p.1) := fun p hp1 hp2 hm ↦ by
          apply hp2
          have hml := le_max_left (|a| + |v M| * T) (|b| + |vMax| * T)
          have hmr := le_max_right (|a| + |v M| * T) (|b| + |vMax| * T)
          have h1 : |a + v M * p.1| ≤ R_T := by
            calc |a + v M * p.1| ≤ |a| + |v M * p.1| := abs_add_le _ _
              _ = |a| + |v M| * p.1 := by rw [abs_mul, abs_of_nonneg hp1.1]
              _ ≤ |a| + |v M| * T := by gcongr; exact hp1.2
              _ ≤ R_T := by dsimp only [R_T]; linarith
          have h2 : |b + vMax * p.1| ≤ R_T := by
            calc |b + vMax * p.1| ≤ |b| + |vMax * p.1| := abs_add_le _ _
              _ = |b| + |vMax| * p.1 := by rw [abs_mul, abs_of_nonneg hp1.1]
              _ ≤ |b| + |vMax| * T := by gcongr; exact hp1.2
              _ ≤ R_T := by dsimp only [R_T]; linarith
          exact ⟨by linarith [(abs_le.mp h1).1, hm.1], by linarith [(abs_le.mp h2).2, hm.2]⟩
        let S_box : Set (ℝ × ℝ) := Set.Ioc 0 T ×ˢ Set.Icc (-R_T) R_T
        have hS_comp : IsCompact (Set.Icc 0 T ×ˢ Set.Icc (-R_T) R_T) :=
          isCompact_Icc.prod isCompact_Icc
        have h_diff_int : ∀ m : ℕ, IntegrableOn (fun p : ℝ × ℝ ↦ |V m p.1 p.2 - ρ p.1 p.2|)
            (Set.Ioc 0 T ×ˢ Set.univ) volume := fun m ↦ by
          have hm_meas : Measurable (fun p : ℝ × ℝ ↦ |V m p.1 p.2 - ρ p.1 p.2|) :=
            continuous_abs.measurable.comp ((measurable_ftlEulerianDensity v vMax (w (φ (ψ m)))
              (x₀ (φ (ψ m)))).sub hρ_meas)
          have hsub : IntegrableOn (fun _ : ℝ × ℝ ↦ 2 * M) S_box volume :=
            (integrableOn_const (hs := hS_comp.measure_lt_top.ne)).mono_set
              (Set.prod_mono Set.Ioc_subset_Icc_self Subset.rfl)
          have hbox_int : Integrable (S_box.indicator fun _ : ℝ × ℝ ↦ 2 * M) volume :=
            hsub.integrable_indicator (measurableSet_Ioc.prod measurableSet_Icc)
          refine hbox_int.integrableOn.mono'
            (hm_meas.aestronglyMeasurable.mono_measure Measure.restrict_le_self) ?_
          filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod MeasurableSet.univ)] with p hp
          by_cases hps : p ∈ S_box
          · rw [Set.indicator_of_mem hps, Real.norm_eq_abs, abs_abs]
            have hVm_bd := hU_mem (φ (ψ m)) hp.1.1.le p.2
            have hρ_bd' := hρ_mem p.1 hp.1.1.le p.2
            exact (abs_sub _ _).trans (by
              change |V m p.1 p.2| + |ρ p.1 p.2| ≤ 2 * M
              rw [abs_of_nonneg hVm_bd.1, abs_of_nonneg hρ_bd'.1]
              linarith [hVm_bd.2, hρ_bd'.2])
          · have hz_not : p.2 ∉ Set.Icc (-R_T) R_T := fun hm ↦ hps ⟨hp.1, hm⟩
            have hr := hR_box p ⟨hp.1.1.le, hp.1.2⟩ hz_not
            rw [Set.indicator_of_notMem hps, Real.norm_eq_abs, abs_abs]
            change |U (φ (ψ m)) p.1 p.2 - ρ p.1 p.2| ≤ 0
            rw [hU_supp (φ (ψ m)) hp.1.1.le p.2 hr, hρ_supp_t p.1 hp.1.1.le p.2 hr, sub_self,
              abs_zero]
        have h_int_Vm : ∀ m : ℕ, IntegrableOn (fun p : ℝ × ℝ ↦
              |V m p.1 p.2 - k₀| * φt p + kruzkovFlux f k₀ (V m p.1 p.2) * φx p)
            (Set.Ioi 0 ×ˢ Set.univ) volume := fun m ↦
          (integrable_ftl_kruzkov_pair (hn (φ (ψ m))) hv (hw (φ (ψ m))) (hx₀ (φ (ψ m)))
            hφtest (continuous_abs.comp (continuous_id.sub continuous_const)).continuousOn
            (continuous_abs.comp (continuous_id.sub continuous_const)).measurable
            (continuous_kruzkovFlux hf1.continuous k₀).continuousOn
            (continuous_kruzkovFlux hf1.continuous k₀).measurable).integrableOn
        obtain ⟨Mq₀, hMq₀⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := M)).exists_bound_of_continuousOn
          (continuous_kruzkovFlux hf1.continuous k₀).continuousOn
        have h_int_ρ : IntegrableOn (fun p : ℝ × ℝ ↦
              |ρ p.1 p.2 - k₀| * φt p + kruzkovFlux f k₀ (ρ p.1 p.2) * φx p)
            (Set.Ioi 0 ×ˢ Set.univ) volume := by
          have hg_m : Measurable (fun p : ℝ × ℝ ↦
              |ρ p.1 p.2 - k₀| * φt p + kruzkovFlux f k₀ (ρ p.1 p.2) * φx p) :=
            ((continuous_abs.measurable.comp (hρ_meas.sub measurable_const)).mul
              hφt_c.measurable).add (((continuous_kruzkovFlux hf1.continuous k₀).measurable.comp
                hρ_meas).mul hφx_c.measurable)
          let Cφ : ℝ := (M + |k₀|) * Mt + max Mq₀ 0 * Mx
          have hg_bd_int : Integrable ((tsupport φtest).indicator fun _ : ℝ × ℝ ↦ Cφ) volume :=
            (integrableOn_const (hs := hts_comp.measure_lt_top.ne) (C := Cφ)
              ).integrable_indicator hts_comp.measurableSet
          refine hg_bd_int.integrableOn.mono'
            (hg_m.aestronglyMeasurable.mono_measure Measure.restrict_le_self) ?_
          filter_upwards [ae_restrict_mem (isOpen_Ioi.prod isOpen_univ).measurableSet] with p hp_pos
          by_cases hpk : p ∈ tsupport φtest
          · rw [Set.indicator_of_mem hpk, Real.norm_eq_abs]
            have h1 : |ρ p.1 p.2 - k₀| ≤ M + |k₀| := (abs_sub _ _).trans (by
              rw [abs_of_nonneg (hρ_mem p.1 hp_pos.1.le p.2).1]
              linarith [(hρ_mem p.1 hp_pos.1.le p.2).2])
            have h2 : |kruzkovFlux f k₀ (ρ p.1 p.2)| ≤ max Mq₀ 0 :=
              (Real.norm_eq_abs _ ▸ hMq₀ _ (hρ_mem p.1 hp_pos.1.le p.2)).trans (le_max_left _ _)
            refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
            · rw [abs_mul, abs_abs]
              exact mul_le_mul h1 (hCφt_all p) (abs_nonneg _) (add_nonneg hM.le (abs_nonneg k₀))
            · rw [abs_mul]
              exact mul_le_mul h2 (hCφx_all p) (abs_nonneg _) (le_max_right _ _)
          · rw [Set.indicator_of_notMem hpk]; have hf0 := fderiv_eq_zero_of_notMem_tsupport hpk
            simp [show φt p = 0 by rw [congrFun hφt_eq p, hf0]; simp,
              show φx p = 0 by rw [congrFun hφx_eq p, hf0]; simp]
        rw [Metric.tendsto_atTop]; intro ε hε
        let K_lip : ℝ := Mt + max Mf' 0 * Mx
        have hK_lip : 0 ≤ K_lip := by
          have : 0 ≤ Mt := le_max_right _ _; have : 0 ≤ max Mf' 0 := le_max_right _ _
          have : 0 ≤ Mx := le_max_right _ _; positivity
        obtain ⟨K₀, hK₀⟩ := hUnif_l1 T hT.le (ε / ((K_lip + 1) * T + 1)) (by positivity)
        refine ⟨K₀, fun m hm ↦ ?_⟩
        let G_V : ℕ → ℝ × ℝ → ℝ := fun m p ↦
          |V m p.1 p.2 - k₀| * φt p + kruzkovFlux f k₀ (V m p.1 p.2) * φx p
        let G_ρ : ℝ × ℝ → ℝ := fun p ↦
          |ρ p.1 p.2 - k₀| * φt p + kruzkovFlux f k₀ (ρ p.1 p.2) * φx p
        have h_sub_eq : (∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.univ, G_V m p) -
            (∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.univ, G_ρ p) =
            ∫ p in Set.Ioc 0 T ×ˢ Set.univ, (G_V m p - G_ρ p) := by
          rw [← integral_sub (h_int_Vm m) h_int_ρ,
            ← integral_indicator (isOpen_Ioi.prod isOpen_univ).measurableSet,
            ← integral_indicator (measurableSet_Ioc.prod MeasurableSet.univ)]
          congr 1; ext p
          by_cases hpi : p ∈ Set.Ioc (0 : ℝ) T ×ˢ (Set.univ : Set ℝ)
          · rw [Set.indicator_of_mem hpi,
              Set.indicator_of_mem (s := Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set ℝ))
                ⟨hpi.1.1, Set.mem_univ _⟩]
          · rw [Set.indicator_of_notMem hpi]
            by_cases hp0 : p ∈ Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set ℝ)
            · have hnot_ts : p ∉ tsupport φtest := fun hmem ↦
                hpi (Set.prod_mono Set.Ioo_subset_Ioc_self Subset.rfl (hφ_T hmem))
              have hf0 := fderiv_eq_zero_of_notMem_tsupport hnot_ts
              have h0t : φt p = 0 := by rw [congrFun hφt_eq p, hf0]; simp
              have h0x : φx p = 0 := by rw [congrFun hφx_eq p, hf0]; simp
              rw [Set.indicator_of_mem hp0, h0t, h0x]; ring
            · rw [Set.indicator_of_notMem hp0]
        have h_pt_diff : ∀ p ∈ Set.Ioc (0 : ℝ) T ×ˢ (Set.univ : Set ℝ),
            |G_V m p - G_ρ p| ≤ K_lip * |V m p.1 p.2 - ρ p.1 p.2| := fun p hp ↦ by
          dsimp only [G_V, G_ρ, K_lip]
          rw [show (|V m p.1 p.2 - k₀| * φt p + kruzkovFlux f k₀ (V m p.1 p.2) * φx p) -
              (|ρ p.1 p.2 - k₀| * φt p + kruzkovFlux f k₀ (ρ p.1 p.2) * φx p) =
              (|V m p.1 p.2 - k₀| - |ρ p.1 p.2 - k₀|) * φt p +
                (kruzkovFlux f k₀ (V m p.1 p.2) - kruzkovFlux f k₀ (ρ p.1 p.2)) * φx p by ring]
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul]
          have hq_sub := abs_kruzkovFlux_sub_le_Icc hf_lip k₀ (hU_mem (φ (ψ m)) hp.1.1.le p.2)
            (hρ_mem p.1 hp.1.1.le p.2)
          have h_abs_tri : |(|V m p.1 p.2 - k₀| - |ρ p.1 p.2 - k₀|)| ≤
              |V m p.1 p.2 - ρ p.1 p.2| :=
            (abs_abs_sub_abs_le_abs_sub (V m p.1 p.2 - k₀) (ρ p.1 p.2 - k₀)).trans_eq (by ring_nf)
          calc |(|V m p.1 p.2 - k₀| - |ρ p.1 p.2 - k₀|)| * |φt p| +
                |kruzkovFlux f k₀ (V m p.1 p.2) - kruzkovFlux f k₀ (ρ p.1 p.2)| * |φx p|
              ≤ |V m p.1 p.2 - ρ p.1 p.2| * Mt + (max Mf' 0 * |V m p.1 p.2 - ρ p.1 p.2|) * Mx :=
                add_le_add (mul_le_mul h_abs_tri (hCφt_all p)
                  (abs_nonneg _) (abs_nonneg _)) (mul_le_mul hq_sub (hCφx_all p)
                  (abs_nonneg _) (mul_nonneg (le_max_right _ _) (abs_nonneg _)))
            _ = (Mt + max Mf' 0 * Mx) * |V m p.1 p.2 - ρ p.1 p.2| := by ring
        have h_diff_prod : Integrable (fun p : ℝ × ℝ ↦ |V m p.1 p.2 - ρ p.1 p.2|)
            ((volume.restrict (Set.Ioc 0 T)).prod (volume.restrict Set.univ)) := by
          rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
          exact h_diff_int m
        have h_fub : ∫ p in Set.Ioc (0 : ℝ) T ×ˢ Set.univ, |V m p.1 p.2 - ρ p.1 p.2| =
            ∫ t in Set.Ioc 0 T, ∫ z, |V m t z - ρ t z| := by
          have h1 : ∫ p in Set.Ioc (0 : ℝ) T ×ˢ Set.univ, |V m p.1 p.2 - ρ p.1 p.2| =
              ∫ p, |V m p.1 p.2 - ρ p.1 p.2| ∂((volume.restrict (Set.Ioc (0 : ℝ) T)).prod
                (volume.restrict Set.univ)) := by
            rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
          rw [h1, integral_prod _ h_diff_prod]
          simp only [Measure.restrict_univ]
        have h_t_bd : ∫ t in Set.Ioc 0 T, ∫ z, |V m t z - ρ t z| ≤
            T * (ε / ((K_lip + 1) * T + 1)) := by
          have h_diff_prod' : Integrable (fun p : ℝ × ℝ ↦ |V m p.1 p.2 - ρ p.1 p.2|)
              ((volume.restrict (Set.Ioc 0 T)).prod volume) := by
            simpa only [Measure.restrict_univ] using h_diff_prod
          calc ∫ t in Set.Ioc 0 T, ∫ z, |V m t z - ρ t z|
              ≤ ∫ _ in Set.Ioc 0 T, (ε / ((K_lip + 1) * T + 1)) :=
                setIntegral_mono_on h_diff_prod'.integral_prod_left
                  (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc
                  fun t ht ↦ (hK₀ m hm t ⟨ht.1.le, ht.2⟩).le
            _ = T * (ε / ((K_lip + 1) * T + 1)) := by
                rw [setIntegral_const, Real.volume_real_Ioc, sub_zero, max_eq_left hT.le,
                  smul_eq_mul]
        rw [Real.dist_eq]
        change |(∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.univ, G_V m p) -
            ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.univ, G_ρ p| < ε
        rw [h_sub_eq]
        calc |∫ p in Set.Ioc 0 T ×ˢ Set.univ, (G_V m p - G_ρ p)|
            ≤ ∫ p in Set.Ioc 0 T ×ˢ Set.univ, |G_V m p - G_ρ p| := by
              simpa only [Real.norm_eq_abs] using
                (norm_integral_le_integral_norm (fun p ↦ G_V m p - G_ρ p)
                  (μ := volume.restrict (Set.Ioc 0 T ×ˢ Set.univ)))
          _ ≤ ∫ p in Set.Ioc 0 T ×ˢ Set.univ, K_lip * |V m p.1 p.2 - ρ p.1 p.2| :=
              setIntegral_mono_on ((h_int_Vm m).mono_set (Set.prod_mono Set.Ioc_subset_Ioi_self
                Subset.rfl) |>.sub (h_int_ρ.mono_set (Set.prod_mono Set.Ioc_subset_Ioi_self
                Subset.rfl))).norm ((h_diff_int m).const_mul K_lip)
                (measurableSet_Ioc.prod MeasurableSet.univ) h_pt_diff
          _ = K_lip * ∫ t in Set.Ioc 0 T, ∫ z, |V m t z - ρ t z| := by
              rw [integral_const_mul, h_fub]
          _ ≤ K_lip * (T * (ε / ((K_lip + 1) * T + 1))) :=
              mul_le_mul_of_nonneg_left h_t_bd hK_lip
          _ < ε := by
              have hpos : 0 < (K_lip + 1) * T + 1 := by positivity
              rw [← mul_assoc, show K_lip * T * (ε / ((K_lip + 1) * T + 1)) =
                  (K_lip * T * ε) / ((K_lip + 1) * T + 1) by ring, div_lt_iff₀ hpos]
              nlinarith [hK_lip, hT, hε]
      have hgoal : (∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.univ,
            (|ρ p.1 p.2 - k₀| * φt p + kruzkovFlux f k₀ (ρ p.1 p.2) * φx p)) - 0 =
          ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.univ,
            (|Function.uncurry ρ p - k₀| * deriv (fun s ↦ φtest (s, p.2)) p.1 +
              kruzkovFlux f k₀ (Function.uncurry ρ p) * deriv (fun w ↦ φtest (p.1, w)) p.2) := by
        rw [sub_zero]; rfl
      exact (ge_of_tendsto (hRHS_lim.sub hLHS_lim)
        (Eventually.of_forall fun m ↦ sub_nonneg.mpr (hdisc m))).trans_eq hgoal
  exact ⟨ψ, ρ, hψ_mono, hρ_meas, hKruz, hρ_mem, hρ_supp_t, hρ_mass_t, hUnif_l1⟩

end SubsequentialLimit

/-! ### 4. Full-Sequence LWR Convergence and Strict Atomization -/

section LWRConvergence

private lemma exists_strictMono_subseq {P : ℕ → Prop} (hP : ∀ N₀, ∃ N ≥ N₀, P N) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k, P (φ k) := by
  classical
  let φ : ℕ → ℕ := Nat.rec (hP 0).choose fun _ prev ↦ (hP (prev + 1)).choose
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦
    Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (hP (φ k + 1)).choose_spec.1
  have hφ_P : ∀ k, P (φ k) := fun k ↦ by
    cases k with
    | zero => exact (hP 0).choose_spec.2
    | succ k => exact (hP (φ k + 1)).choose_spec.2
  exact ⟨φ, hφ_mono, hφ_P⟩

/-- **Full-sequence convergence to a prescribed Kružkov entropy solution**: given any `C¹`
velocity extension `vExt` matching `v` on `[0, ∞)` and any `Measurable` `1D` Kružkov entropy
solution `ρ` with `L^∞` compactly supported BV initial datum `ρ₀`, the Follow-the-Leader Eulerian
densities converge to `ρ` uniformly in `C([0, T]; L^1(ℝ))`, in `L^1(ℝ)` and `W_{L,1}` at every
`t ≥ 0`, and in `L^1_loc((0, ∞) × ℝ)`. -/
theorem tendsto_ftlEulerianDensity_lwr_of_solution
    {v vExt : ℝ → ℝ} {vMax : ℝ} (hv : IsFtLVelocity v vMax)
    (hvExt : ContDiff ℝ 1 vExt) (hvExt_eq : Set.EqOn vExt v (Set.Ici 0))
    {ρ₀ : ℝ → ℝ} {a b L M V₀ : ℝ} (hab : a ≤ b) (hM : 0 < M) (hV₀ : 0 ≤ V₀)
    (hρ_supp : ∀ z ∉ Set.Icc a b, ρ₀ z = 0) (hρ_int : Integrable ρ₀ volume)
    (hρ₀_memLp : MemLp ρ₀ ∞ volume) (hρ_mass : ∫ z in a..b, ρ₀ z = L)
    {n : ℕ → ℕ} (hn : ∀ N, 0 < n N) {w : ∀ N, Fin (n N) → ℝ} (hw : ∀ N i, 0 < w N i)
    (hw_sum : ∀ N, ∑ i, w N i = L)
    (hδ : Tendsto (fun N ↦ Finset.univ.sup' ⟨⟨0, hn N⟩, Finset.mem_univ _⟩ (w N)) atTop (𝓝 0))
    {x₀ : ∀ N, Fin (n N + 1) → ℝ} (hx₀ : ∀ N, StrictMono (x₀ N))
    (hx₀_a : ∀ N, a ≤ x₀ N 0) (hx₀_b : ∀ N, x₀ N ⟨n N, Nat.lt_succ_self (n N)⟩ ≤ b)
    (hM_bd : ∀ N, ftlMaxInitialDensity (hn N) (w N) (x₀ N) ≤ M)
    (hTV_bd : ∀ N, ftlDiscreteTV (ftlDiscreteDensity (w N) (x₀ N)) ≤ V₀)
    (hW1_init : Tendsto (fun N ↦ wassersteinL1Dist (ftlEulerianDensity (w N) (x₀ N)) ρ₀)
      atTop (𝓝 0))
    {ρ : ℝ → ℝ → ℝ} (hρ_meas : Measurable (Function.uncurry ρ))
    (hρ_sol : IsKruzkovEntropySolution1D (fun r ↦ r * vExt r) ρ₀ ρ) :
    (∀ T ≥ 0, ∀ ε > 0, ∃ N₀, ∀ N ≥ N₀, ∀ t ∈ Set.Icc 0 T,
      ∫ z, |ftlEulerianDensity (w N) (ftlTraj v vMax (w N) (x₀ N) t) z - ρ t z| < ε) ∧
    (∀ t ≥ 0, Tendsto (fun N ↦
      ∫ z, |ftlEulerianDensity (w N) (ftlTraj v vMax (w N) (x₀ N) t) z - ρ t z|)
      atTop (𝓝 0)) ∧
    (∀ t ≥ 0, Tendsto (fun N ↦
      wassersteinL1Dist (ftlEulerianDensity (w N) (ftlTraj v vMax (w N) (x₀ N) t)) (ρ t))
      atTop (𝓝 0)) ∧
    (∀ K : Set (ℝ × ℝ), IsCompact K → K ⊆ Set.Ioi 0 ×ˢ Set.univ →
      Tendsto (fun N ↦ ∫ p in K,
        |ftlEulerianDensity (w N) (ftlTraj v vMax (w N) (x₀ N) p.1) p.2 - ρ p.1 p.2|)
        atTop (𝓝 0)) := by
  let U : ℕ → ℝ → ℝ → ℝ := fun N t z ↦
    ftlEulerianDensity (w N) (ftlTraj v vMax (w N) (x₀ N) t) z
  let f : ℝ → ℝ := fun r ↦ r * vExt r
  have hf1 : ContDiff ℝ 1 f := contDiff_id.mul hvExt
  have hUnif : ∀ T ≥ 0, ∀ ε > 0, ∃ N₀, ∀ N ≥ N₀, ∀ t ∈ Set.Icc 0 T,
      ∫ z, |U N t z - ρ t z| < ε := by
    intro T hT ε hε; by_contra! hbad
    obtain ⟨φ, hφ_mono, hφ_bad⟩ := exists_strictMono_subseq hbad
    obtain ⟨ψ, ρ_sub, hψ_mono, -, hρ_sub_sol, -, -, -, hsub_unif⟩ :=
      exists_ftlEulerianDensity_subseq_lwr hv hvExt hvExt_eq hab hM hV₀ hρ_supp hρ_int hρ_mass
        hn hw hw_sum hδ hx₀ hx₀_a hx₀_b hM_bd hTV_bd hW1_init hφ_mono
    obtain ⟨K₀, hK₀⟩ := hsub_unif T hT ε hε
    obtain ⟨t, ht, ht_le⟩ := hφ_bad (ψ K₀)
    have hae := kruzkov1D_uniqueness_ae hf1 hρ₀_memLp hρ_sol hρ_sub_sol ht.1
    have hcongr : ∫ z, |U (φ (ψ K₀)) t z - ρ t z| = ∫ z, |U (φ (ψ K₀)) t z - ρ_sub t z| := by
      refine integral_congr_ae ?_
      filter_upwards [hae] with z hz; rw [hz]
    linarith [hK₀ K₀ le_rfl t ht]
  have hL1_t : ∀ t ≥ 0, Tendsto (fun N ↦ ∫ z, |U N t z - ρ t z|) atTop (𝓝 0) := fun t ht ↦ by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N₀, hN₀⟩ := hUnif t ht ε hε
    refine ⟨N₀, fun N hN ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)]
    exact hN₀ N hN t ⟨ht, le_rfl⟩
  obtain ⟨_, ρ_ref, -, hρ_ref_meas, hρ_ref_sol, hρ_ref_mem, hρ_ref_supp, hρ_ref_mass, -⟩ :=
    exists_ftlEulerianDensity_subseq_lwr hv hvExt hvExt_eq hab hM hV₀ hρ_supp hρ_int hρ_mass
      hn hw hw_sum hδ hx₀ hx₀_a hx₀_b hM_bd hTV_bd hW1_init strictMono_id
  have hρ_ae_t : ∀ t ≥ 0, ρ t =ᵐ[volume] ρ_ref t := fun t ht ↦
    (kruzkov1D_uniqueness_ae hf1 hρ₀_memLp hρ_sol hρ_ref_sol ht).symm
  have hW1_t : ∀ t ≥ 0, Tendsto (fun N ↦ wassersteinL1Dist (U N t) (ρ t)) atTop (𝓝 0) :=
    fun t ht ↦ by
      have h_ab_t : a + v M * t ≤ b + vMax * t := by
        have hv_le : v M ≤ vMax := by
          simpa only [hv.zero_eq] using hv.antitoneOn le_rfl hM.le hM.le
        linarith [mul_le_mul_of_nonneg_right hv_le ht]
      have hU_int : ∀ N, Integrable (U N t) volume := fun N ↦
        integrable_ftlEulerianDensity (w N) (ftlTraj v vMax (w N) (x₀ N) t)
      have hU_supp : ∀ N, ∀ᵐ z ∂volume,
          z ∉ Set.Icc (a + v M * t) (b + vMax * t) → U N t z = 0 := fun N ↦
        Eventually.of_forall fun z hz ↦ by
          refine ftlEulerianDensity_ftlTraj_eq_zero_of_notMem_Icc (hn N) hv (hw N) (hx₀ N) ht ?_
          intro hm; apply hz
          have hv_ge : v M ≤ v (ftlMaxInitialDensity (hn N) (w N) (x₀ N)) :=
            hv.antitoneOn (ftlMaxInitialDensity_pos (hn N) (hw N) (hx₀ N)).le hM.le (hM_bd N)
          exact ⟨by linarith [hm.1, hx₀_a N, mul_le_mul_of_nonneg_right hv_ge ht],
            by linarith [hm.2, hx₀_b N]⟩
      have hρ_ref_int : Integrable (ρ_ref t) volume := by
        let bound : ℝ → ℝ := (Set.Icc (a + v M * t) (b + vMax * t)).indicator fun _ ↦ M
        have hbound : Integrable bound volume :=
          (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
        refine hbound.mono' (hρ_ref_meas.comp (measurable_const.prodMk measurable_id)
          ).aestronglyMeasurable (Eventually.of_forall fun z ↦ ?_)
        dsimp only [bound]
        by_cases hz : z ∈ Set.Icc (a + v M * t) (b + vMax * t)
        · rw [Set.indicator_of_mem hz, Real.norm_eq_abs, abs_of_nonneg (hρ_ref_mem t ht z).1]
          exact (hρ_ref_mem t ht z).2
        · rw [Set.indicator_of_notMem hz, hρ_ref_supp t ht z hz, norm_zero]
      have hρ_int_t : Integrable (ρ t) volume := hρ_ref_int.congr (hρ_ae_t t ht).symm
      have hρ_supp_t : ∀ᵐ z ∂volume, z ∉ Set.Icc (a + v M * t) (b + vMax * t) → ρ t z = 0 := by
        filter_upwards [hρ_ae_t t ht] with z hz hnot
        rw [hz, hρ_ref_supp t ht z hnot]
      have hρ_mass_t : ∫ z, ρ t z = L := by
        rw [integral_congr_ae (hρ_ae_t t ht), hρ_ref_mass t ht]
      have hbd : ∀ N, wassersteinL1Dist (U N t) (ρ t) ≤
          (b + vMax * t - (a + v M * t)) * ∫ z, |U N t z - ρ t z| := fun N ↦
        wassersteinL1Dist_le_sub_mul_integral_abs_sub h_ab_t (hU_int N) hρ_int_t (hU_supp N)
          hρ_supp_t (by
            rw [hρ_mass_t]; dsimp only [U]
            rw [integral_ftlEulerianDensity_ftlTraj_eq_sum hv (hw N) (hx₀ N) ht, hw_sum N])
      have hlim_rhs : Tendsto (fun N ↦ (b + vMax * t - (a + v M * t)) *
          ∫ z, |U N t z - ρ t z|) atTop (𝓝 0) := by
        simpa only [mul_zero] using tendsto_const_nhds.mul (hL1_t t ht)
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_rhs
        (fun N ↦ wassersteinL1Dist_nonneg _ _) hbd
  have hL1_loc : ∀ K : Set (ℝ × ℝ), IsCompact K → K ⊆ Set.Ioi 0 ×ˢ Set.univ →
      Tendsto (fun N ↦ ∫ p in K, |U N p.1 p.2 - ρ p.1 p.2|) atTop (𝓝 0) := fun K hK hK_sub ↦ by
    by_cases hK_empty : K = ∅
    · simp [hK_empty]
    have hK_ne : K.Nonempty := ne_empty_iff_nonempty.mp hK_empty
    obtain ⟨p_max, -, hp_max⟩ := hK.exists_isMaxOn hK_ne continuous_fst.continuousOn
    let T : ℝ := max p_max.1 0
    have hT_nn : 0 ≤ T := le_max_right _ _
    have hK_box : K ⊆ Set.Ioc 0 T ×ˢ Set.univ := fun p hp ↦
      ⟨⟨(hK_sub hp).1, (hp_max hp).trans (le_max_left _ _)⟩, trivial⟩
    have hae_prod :
        (fun p : ℝ × ℝ ↦ ρ p.1 p.2) =ᵐ[volume.restrict (Set.Ioc (0 : ℝ) T ×ˢ (Set.univ : Set ℝ))]
          fun p ↦ ρ_ref p.1 p.2 := by
      have h_ae : (fun p : ℝ × ℝ ↦ ρ p.1 p.2) =ᵐ[(volume.restrict (Set.Ioc (0 : ℝ) T)).prod
          (volume.restrict (Set.univ : Set ℝ))] fun p ↦ ρ_ref p.1 p.2 := by
        rw [Measure.restrict_univ]
        change ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (Set.Ioc (0 : ℝ) T)).prod volume),
          ρ p.1 p.2 = ρ_ref p.1 p.2
        have hs_meas : MeasurableSet {p : ℝ × ℝ | ρ p.1 p.2 ≠ ρ_ref p.1 p.2} := by
          have heq : {p : ℝ × ℝ | ρ p.1 p.2 ≠ ρ_ref p.1 p.2} =
              ((Function.uncurry ρ - Function.uncurry ρ_ref) ⁻¹' {0})ᶜ := by
            ext p; simp [sub_eq_zero, Function.uncurry]
          rw [heq]
          exact ((measurableSet_singleton (0 : ℝ)).preimage (hρ_meas.sub hρ_ref_meas)).compl
        rw [ae_iff, Measure.measure_prod_null hs_meas]
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        change volume {y : ℝ | ρ t y ≠ ρ_ref t y} = 0
        exact ae_iff.mp (hρ_ae_t t ht.1.le)
      rwa [Measure.prod_restrict, ← Measure.volume_eq_prod] at h_ae
    have hae_K : (fun p : ℝ × ℝ ↦ ρ p.1 p.2) =ᵐ[volume.restrict K] fun p ↦ ρ_ref p.1 p.2 :=
      ae_mono (Measure.restrict_mono hK_box le_rfl) hae_prod
    have hU_unif_ref : ∀ ε > 0, ∃ N₀, ∀ N ≥ N₀, ∀ t ∈ Set.Icc 0 T,
        ∫ z, |U N t z - ρ_ref t z| < ε := fun ε hε ↦ by
      obtain ⟨N₀, hN₀⟩ := hUnif T hT_nn ε hε
      refine ⟨N₀, fun N hN t ht ↦ ?_⟩
      have hcongr : ∫ z, |U N t z - ρ_ref t z| = ∫ z, |U N t z - ρ t z| := by
        refine integral_congr_ae ?_; filter_upwards [hρ_ae_t t ht.1] with z hz; rw [hz]
      rw [hcongr]; exact hN₀ N hN t ht
    have h_diff_int : ∀ N : ℕ, IntegrableOn (fun p : ℝ × ℝ ↦ |U N p.1 p.2 - ρ_ref p.1 p.2|)
        (Set.Ioc 0 T ×ˢ Set.univ) volume := fun N ↦
      integrableOn_abs_sub_Ioc_prod_of_supp
        (measurable_ftlEulerianDensity v vMax (w N) (x₀ N)) hρ_ref_meas
        (fun t ht z ↦
          ⟨ftlEulerianDensity_nonneg (fun i ↦ (hw N i).le)
              (strictMono_ftlTraj hv (hw N) (hx₀ N) ht).monotone z,
            (ftlEulerianDensity_ftlTraj_le (hn N) hv (hw N) (hx₀ N) ht z).trans (hM_bd N)⟩)
        hρ_ref_mem (fun t ht z hz ↦ by
          refine ftlEulerianDensity_ftlTraj_eq_zero_of_notMem_Icc (hn N) hv (hw N) (hx₀ N) ht ?_
          intro hm; apply hz
          have hv_ge : v M ≤ v (ftlMaxInitialDensity (hn N) (w N) (x₀ N)) :=
            hv.antitoneOn (ftlMaxInitialDensity_pos (hn N) (hw N) (hx₀ N)).le hM.le (hM_bd N)
          exact ⟨by linarith [hm.1, hx₀_a N, mul_le_mul_of_nonneg_right hv_ge ht],
            by linarith [hm.2, hx₀_b N]⟩)
        hρ_ref_supp
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N₀, hN₀⟩ := hU_unif_ref (ε / (T + 1)) (by positivity)
    refine ⟨N₀, fun N hN ↦ ?_⟩
    have hcongr : ∫ p in K, |U N p.1 p.2 - ρ p.1 p.2| =
        ∫ p in K, |U N p.1 p.2 - ρ_ref p.1 p.2| := by
      refine integral_congr_ae ?_
      filter_upwards [hae_K] with p hp; rw [hp]
    have h_mono : ∫ p in K, |U N p.1 p.2 - ρ_ref p.1 p.2| ≤
        ∫ p in Set.Ioc (0 : ℝ) T ×ˢ Set.univ, |U N p.1 p.2 - ρ_ref p.1 p.2| :=
      setIntegral_mono_set (h_diff_int N) (Eventually.of_forall fun _ ↦ abs_nonneg _)
        hK_box.eventuallySubset
    have h_t_bd : ∫ p in Set.Ioc (0 : ℝ) T ×ˢ Set.univ, |U N p.1 p.2 - ρ_ref p.1 p.2| ≤
        T * (ε / (T + 1)) :=
      setIntegral_Ioc_prod_le_mul hT_nn (h_diff_int N) fun t ht ↦ (hN₀ N hN t ht).le
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _), hcongr]
    exact (h_mono.trans h_t_bd).trans_lt (by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith [hT_nn, hε])
  exact ⟨hUnif, hL1_t, hW1_t, hL1_loc⟩

/-- **Existence and full-sequence convergence to the global LWR Kružkov entropy solution**
(Di Francesco–Rosini Theorem 1): under deterministic Follow-the-Leader particle atomizations
approximating an `L^∞ ∩ BV` compactly supported initial datum `ρ₀` in `W_{L, 1}`, there exists a
unique global 1D Kružkov entropy solution `ρ` of `∂_t ρ + ∂_x(ρ v(ρ)) = 0` such that the entire
sequence of Eulerian densities converges to `ρ` uniformly in `C([0, T]; L^1(ℝ))`, in `L^1(ℝ)` and
`W_{L,1}` at every `t ≥ 0`, and in `L^1_loc((0, ∞) × ℝ)`. -/
theorem tendsto_ftlEulerianDensity_lwr
    {v vExt : ℝ → ℝ} {vMax : ℝ} (hv : IsFtLVelocity v vMax)
    (hvExt : ContDiff ℝ 1 vExt) (hvExt_eq : Set.EqOn vExt v (Set.Ici 0))
    {ρ₀ : ℝ → ℝ} {a b L M V₀ : ℝ} (hab : a ≤ b) (hM : 0 < M) (hV₀ : 0 ≤ V₀)
    (hρ_supp : ∀ z ∉ Set.Icc a b, ρ₀ z = 0) (hρ_int : Integrable ρ₀ volume)
    (hρ₀_memLp : MemLp ρ₀ ∞ volume) (hρ_mass : ∫ z in a..b, ρ₀ z = L)
    {n : ℕ → ℕ} (hn : ∀ N, 0 < n N) {w : ∀ N, Fin (n N) → ℝ} (hw : ∀ N i, 0 < w N i)
    (hw_sum : ∀ N, ∑ i, w N i = L)
    (hδ : Tendsto (fun N ↦ Finset.univ.sup' ⟨⟨0, hn N⟩, Finset.mem_univ _⟩ (w N)) atTop (𝓝 0))
    {x₀ : ∀ N, Fin (n N + 1) → ℝ} (hx₀ : ∀ N, StrictMono (x₀ N))
    (hx₀_a : ∀ N, a ≤ x₀ N 0) (hx₀_b : ∀ N, x₀ N ⟨n N, Nat.lt_succ_self (n N)⟩ ≤ b)
    (hM_bd : ∀ N, ftlMaxInitialDensity (hn N) (w N) (x₀ N) ≤ M)
    (hTV_bd : ∀ N, ftlDiscreteTV (ftlDiscreteDensity (w N) (x₀ N)) ≤ V₀)
    (hW1_init : Tendsto (fun N ↦ wassersteinL1Dist (ftlEulerianDensity (w N) (x₀ N)) ρ₀)
      atTop (𝓝 0)) :
    ∃ ρ : ℝ → ℝ → ℝ, Measurable (Function.uncurry ρ) ∧
      IsKruzkovEntropySolution1D (fun r ↦ r * vExt r) ρ₀ ρ ∧
      (∀ t ≥ 0, ∀ z, 0 ≤ ρ t z ∧ ρ t z ≤ M) ∧
      (∀ t ≥ 0, ∀ z ∉ Set.Icc (a + v M * t) (b + vMax * t), ρ t z = 0) ∧
      (∀ t ≥ 0, ∫ z, ρ t z = L) ∧
      (∀ T ≥ 0, ∀ ε > 0, ∃ N₀, ∀ N ≥ N₀, ∀ t ∈ Set.Icc 0 T,
        ∫ z, |ftlEulerianDensity (w N) (ftlTraj v vMax (w N) (x₀ N) t) z - ρ t z| < ε) ∧
      (∀ t ≥ 0, Tendsto (fun N ↦
        ∫ z, |ftlEulerianDensity (w N) (ftlTraj v vMax (w N) (x₀ N) t) z - ρ t z|)
        atTop (𝓝 0)) ∧
      (∀ t ≥ 0, Tendsto (fun N ↦
        wassersteinL1Dist (ftlEulerianDensity (w N) (ftlTraj v vMax (w N) (x₀ N) t)) (ρ t))
        atTop (𝓝 0)) ∧
      (∀ K : Set (ℝ × ℝ), IsCompact K → K ⊆ Set.Ioi 0 ×ˢ Set.univ →
        Tendsto (fun N ↦ ∫ p in K,
          |ftlEulerianDensity (w N) (ftlTraj v vMax (w N) (x₀ N) p.1) p.2 - ρ p.1 p.2|)
          atTop (𝓝 0)) := by
  obtain ⟨_, ρ, -, hρ_meas, hρ_sol, hρ_mem, hρ_supp_t, hρ_mass_t, -⟩ :=
    exists_ftlEulerianDensity_subseq_lwr hv hvExt hvExt_eq hab hM hV₀ hρ_supp hρ_int hρ_mass
      hn hw hw_sum hδ hx₀ hx₀_a hx₀_b hM_bd hTV_bd hW1_init strictMono_id
  obtain ⟨hUnif, hL1, hW1, hLoc⟩ := tendsto_ftlEulerianDensity_lwr_of_solution hv hvExt hvExt_eq
    hab hM hV₀ hρ_supp hρ_int hρ₀_memLp hρ_mass hn hw hw_sum hδ hx₀ hx₀_a hx₀_b hM_bd hTV_bd
    hW1_init hρ_meas hρ_sol
  exact ⟨ρ, hρ_meas, hρ_sol, hρ_mem, hρ_supp_t, hρ_mass_t, hUnif, hL1, hW1, hLoc⟩

/-- **Strict quantile atomization convergence**: for any `0 ≤ ρ₀ ≤ M` a.e. supported in `[a, b]`
with finite variation `eVariationOn ρ₀ Set.univ ≤ ENNReal.ofReal V₀` and total mass `L`, using
canonical strict quantile particle positions `x₀ N := strictAtomizationPts ρ₀ a b (w N)`
automatically yields full-sequence convergence to the global LWR Kružkov entropy solution. -/
theorem tendsto_ftlEulerianDensity_strictAtomization_lwr
    {v vExt : ℝ → ℝ} {vMax : ℝ} (hv : IsFtLVelocity v vMax)
    (hvExt : ContDiff ℝ 1 vExt) (hvExt_eq : Set.EqOn vExt v (Set.Ici 0))
    {ρ₀ : ℝ → ℝ} {a b L M V₀ : ℝ} (hab : a ≤ b) (hM : 0 < M) (hV₀ : 0 ≤ V₀)
    (hρ_nn : ∀ z, 0 ≤ ρ₀ z) (hρ_bd : ∀ᵐ z ∂volume, ρ₀ z ≤ M)
    (hρ_supp : ∀ z ∉ Set.Icc a b, ρ₀ z = 0) (hρ_int : Integrable ρ₀ volume)
    (hρ_mass : ∫ z in a..b, ρ₀ z = L) (hρ_tv : eVariationOn ρ₀ Set.univ ≤ ENNReal.ofReal V₀)
    {n : ℕ → ℕ} (hn : ∀ N, 0 < n N) {w : ∀ N, Fin (n N) → ℝ} (hw : ∀ N i, 0 < w N i)
    (hw_sum : ∀ N, ∑ i, w N i = L)
    (hδ : Tendsto (fun N ↦ Finset.univ.sup' ⟨⟨0, hn N⟩, Finset.mem_univ _⟩ (w N)) atTop (𝓝 0)) :
    let x₀ := fun N ↦ strictAtomizationPts ρ₀ a b (w N)
    ∃ ρ : ℝ → ℝ → ℝ, Measurable (Function.uncurry ρ) ∧
      IsKruzkovEntropySolution1D (fun r ↦ r * vExt r) ρ₀ ρ ∧
      (∀ t ≥ 0, ∀ z, 0 ≤ ρ t z ∧ ρ t z ≤ M) ∧
      (∀ t ≥ 0, ∀ z ∉ Set.Icc (a + v M * t) (b + vMax * t), ρ t z = 0) ∧
      (∀ t ≥ 0, ∫ z, ρ t z = L) ∧
      (∀ T ≥ 0, ∀ ε > 0, ∃ N₀, ∀ N ≥ N₀, ∀ t ∈ Set.Icc 0 T,
        ∫ z, |ftlEulerianDensity (w N) (ftlTraj v vMax (w N) (x₀ N) t) z - ρ t z| < ε) ∧
      (∀ t ≥ 0, Tendsto (fun N ↦
        ∫ z, |ftlEulerianDensity (w N) (ftlTraj v vMax (w N) (x₀ N) t) z - ρ t z|)
        atTop (𝓝 0)) ∧
      (∀ t ≥ 0, Tendsto (fun N ↦
        wassersteinL1Dist (ftlEulerianDensity (w N) (ftlTraj v vMax (w N) (x₀ N) t)) (ρ t))
        atTop (𝓝 0)) ∧
      (∀ K : Set (ℝ × ℝ), IsCompact K → K ⊆ Set.Ioi 0 ×ˢ Set.univ →
        Tendsto (fun N ↦ ∫ p in K,
          |ftlEulerianDensity (w N) (ftlTraj v vMax (w N) (x₀ N) p.1) p.2 - ρ p.1 p.2|)
          atTop (𝓝 0)) := by
  intro x₀
  have hρ₀_memLp : MemLp ρ₀ ∞ volume :=
    memLp_top_of_bound hρ_int.aestronglyMeasurable M (by
      filter_upwards [hρ_bd] with z hz
      rw [Real.norm_eq_abs, abs_of_nonneg (hρ_nn z)]; exact hz)
  have hx₀ : ∀ N, StrictMono (x₀ N) := fun N ↦
    strictMono_strictAtomizationPts hab hρ_int hρ_mass (hw N) (hw_sum N)
  have hx₀_a : ∀ N, a ≤ x₀ N 0 := fun N ↦ by simp [x₀, strictAtomizationPts_zero]
  have hx₀_b : ∀ N, x₀ N ⟨n N, Nat.lt_succ_self (n N)⟩ ≤ b := fun N ↦
    strictAtomizationPts_last_le hab (hw N)
  have hM_bd : ∀ N, ftlMaxInitialDensity (hn N) (w N) (x₀ N) ≤ M := fun N ↦ by
    rw [ftlMaxInitialDensity_def]
    exact Finset.sup'_le _ _ fun i _ ↦ ftlDiscreteDensity_strictAtomizationPts_le hab hρ_int
      hρ_mass (hw N) (hw_sum N) hρ_bd i
  have hTV_bd : ∀ N, ftlDiscreteTV (ftlDiscreteDensity (w N) (x₀ N)) ≤ V₀ := fun N ↦ by
    refine (ENNReal.ofReal_le_ofReal_iff hV₀).mp ((ftlDiscreteTV_init_le_eVariationOn_Icc (hn N)
      (hx₀ N) (hx₀_a N) (hx₀_b N) hρ_supp hρ_int
      (integral_strictAtomizationPts_eq hab hρ_int hρ_mass (hw N) (hw_sum N))).trans hρ_tv)
  have hW1_init : Tendsto (fun N ↦ wassersteinL1Dist (ftlEulerianDensity (w N) (x₀ N)) ρ₀)
      atTop (𝓝 0) := by
    have hlim : Tendsto (fun N ↦ (Finset.univ.sup' ⟨⟨0, hn N⟩, Finset.mem_univ _⟩ (w N)) *
        (b - a)) atTop (𝓝 0) := by simpa only [zero_mul] using hδ.mul_const (b - a)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun N ↦ wassersteinL1Dist_nonneg _ _) fun N ↦ ?_
    have h1 := wassersteinL1Dist_ftlEulerianDensity_strictAtomization_le (hn N) hab hρ_nn hρ_int
      hρ_supp hρ_mass (hw N) (hw_sum N)
    have hW_nn : 0 ≤ Finset.univ.sup' ⟨⟨0, hn N⟩, Finset.mem_univ _⟩ (w N) :=
      (hw N ⟨0, hn N⟩).le.trans (Finset.le_sup' (w N) (Finset.mem_univ _))
    exact h1.trans (mul_le_mul_of_nonneg_left (by linarith [hx₀_b N]) hW_nn)
  exact tendsto_ftlEulerianDensity_lwr hv hvExt hvExt_eq hab hM hV₀ hρ_supp hρ_int hρ₀_memLp
    hρ_mass hn hw hw_sum hδ hx₀ hx₀_a hx₀_b hM_bd hTV_bd hW1_init

end LWRConvergence

/-! ### 5. Concrete Active and Negative Witnesses -/

section Witnesses

private lemma isFtLVelocity_greenshields : IsFtLVelocity (fun r : ℝ ↦ 1 - r) 1 :=
  ⟨(contDiff_const.sub contDiff_id).contDiffOn.of_le le_top,
    fun a _ b _ hab ↦ by linarith, by norm_num⟩

private lemma greenshields_test_bump :
    let bt : ContDiffBump (1 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
    let bx : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
    let φ : ℝ × ℝ → ℝ := fun p ↦ bt p.1 * bx p.2
    IsNonnegSmoothCompactTestOn (Set.Ioi (0 : ℝ) ×ˢ Set.univ) φ ∧
      tsupport φ ⊆ Set.Ioo (0 : ℝ) 2 ×ˢ Set.univ := by
  let bt : ContDiffBump (1 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  let bx : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let φ : ℝ × ℝ → ℝ := fun p ↦ bt p.1 * bx p.2
  have hbt_ts : tsupport bt ⊆ Set.Ioo (0 : ℝ) 2 := by
    rw [bt.tsupport_eq]
    intro t ht; rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at ht
    dsimp only [bt] at ht
    exact ⟨by linarith, by linarith⟩
  have htest := isNonnegSmoothCompactTestOn_mul (E := ℝ) bt.contDiff bt.hasCompactSupport
    (fun t ↦ bt.nonneg) (hbt_ts.trans Set.Ioo_subset_Ioi_self) bx.contDiff bx.hasCompactSupport
    (fun x ↦ bx.nonneg)
  have hsub_T : tsupport φ ⊆ Set.Ioo (0 : ℝ) 2 ×ˢ Set.univ := by
    have hcl : tsupport φ ⊆ tsupport bt ×ˢ Set.univ :=
      closure_minimal (fun q hq ↦ ⟨subset_tsupport bt fun h0 ↦ hq (by simp [φ, h0]), trivial⟩)
        ((isClosed_tsupport bt).prod isClosed_univ)
    exact fun p hp ↦ ⟨hbt_ts (hcl hp).1, trivial⟩
  exact ⟨htest, hsub_T⟩

/-- **Active discrete Kružkov entropy witness** on Greenshields velocity `v(r) = 1 - r` with
`n = 2` particles, uniform weights `1 / 2`, initial positions `[0, 1, 2]`, and explicit bump test
function `φ ∈ C_c^∞((0, 2) × ℝ)`. -/
theorem ftlEulerianDensity_discrete_kruzkov_ineq_witness :
    let bt : ContDiffBump (1 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
    let bx : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
    let φ : ℝ × ℝ → ℝ := fun p ↦ bt p.1 * bx p.2
    let w : Fin 2 → ℝ := fun _ ↦ 1 / 2
    let x₀ : Fin 3 → ℝ := ![0, 1, 2];
    -(2 * (1 / 2) * 1 * ftlDiscreteTV (ftlDiscreteDensity w x₀) *
        sSup ((fun p : ℝ × ℝ ↦ |deriv (fun y ↦ φ (p.1, y)) p.2|) '' tsupport φ)) ≤
      ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.univ,
        (|ftlEulerianDensity w (ftlTraj (fun r ↦ 1 - r) 1 w x₀ p.1) p.2 - 1 / 4| *
            deriv (fun s ↦ φ (s, p.2)) p.1 +
          kruzkovFlux (fun r ↦ r * (1 - r)) (1 / 4)
              (ftlEulerianDensity w (ftlTraj (fun r ↦ 1 - r) 1 w x₀ p.1) p.2) *
            deriv (fun y ↦ φ (p.1, y)) p.2) := by
  intro bt bx φ w x₀
  have htest := greenshields_test_bump
  have hsup : Finset.univ.sup' ⟨⟨0, by decide⟩, Finset.mem_univ _⟩ w = 1 / 2 :=
    le_antisymm (Finset.sup'_le _ _ fun _ _ ↦ le_rfl) (Finset.le_sup' w (Finset.mem_univ 0))
  have hx₀ : StrictMono x₀ :=
    Fin.strictMono_iff_lt_succ.mpr fun i ↦ by fin_cases i <;> norm_num [x₀]
  have hres := ftlEulerianDensity_discrete_kruzkov_ineq_sSup (n := 2) (by decide)
    (v := fun r ↦ 1 - r) (vMax := 1) (vExt := fun r ↦ 1 - r) (w := w) (x₀ := x₀)
    isFtLVelocity_greenshields (contDiff_const.sub contDiff_id)
    (fun _ _ ↦ rfl) (fun _ ↦ by norm_num) hx₀ (Kv := 1)
    (fun a _ b _ ↦ by rw [show (1 - a) - (1 - b) = -(a - b) by ring, abs_neg, one_mul])
    (by norm_num) htest.1 htest.2 (1 / 4)
  simpa only [hsup] using hres

/-- **Active strict-atomization convergence witness** for Greenshields LWR `∂_t ρ + ∂_x(ρ(1-ρ)) = 0`
starting from the unit box `ρ₀ = 1_{[0, 1]}` with `n(N) = N + 1` equal-mass particles. -/
theorem ftlEulerianDensity_strictAtomization_lwr_witness :
    let ρ₀ : ℝ → ℝ := fun z ↦ if z ∈ Set.Icc (0 : ℝ) 1 then 1 else 0
    let w : ∀ N, Fin (N + 1) → ℝ := fun N _ ↦ ((N : ℝ) + 1)⁻¹
    let x₀ := fun N ↦ strictAtomizationPts ρ₀ 0 1 (w N)
    ∃ ρ : ℝ → ℝ → ℝ, Measurable (Function.uncurry ρ) ∧
      IsKruzkovEntropySolution1D (fun r ↦ r * (1 - r)) ρ₀ ρ ∧
      (∀ t ≥ 0, ∫ z, ρ t z = 1) ∧
      (∀ t ≥ 0, Tendsto (fun N ↦
        wassersteinL1Dist (ftlEulerianDensity (w N) (ftlTraj (fun r ↦ 1 - r) 1 (w N) (x₀ N) t))
          (ρ t)) atTop (𝓝 0)) := by
  intro ρ₀ w x₀
  have hρ_eq : ρ₀ = (Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) := by
    ext z; simp [ρ₀, Set.indicator_apply]
  have hρ_int : Integrable ρ₀ volume := by
    rw [hρ_eq]; exact (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator
      measurableSet_Icc
  have hρ_mass : ∫ z in (0 : ℝ)..1, ρ₀ z = 1 := by
    rw [intervalIntegral.integral_of_le zero_le_one, setIntegral_congr_fun measurableSet_Ioc
      fun z hz ↦ ite_eq_left ⟨hz.1.le, hz.2⟩, setIntegral_const, Real.volume_real_Ioc]
    norm_num
  have hρ_tv : eVariationOn ρ₀ Set.univ ≤ ENNReal.ofReal 2 := by
    refine iSup_le ?_; rintro ⟨m, u, hu, _⟩
    have hstep_ed : ∀ a b : ℝ, edist (ρ₀ a) (ρ₀ b) ≤ 1 := fun a b ↦ by
      dsimp only [ρ₀]; split_ifs <;> simp [edist_dist]
    have h0 : ∀ x, x < 0 → ρ₀ x = 0 := fun x hx ↦ by
      dsimp only [ρ₀]; rw [ite_eq_right (fun hm ↦ hx.not_ge hm.1)]
    have h1_eq : ∀ x, 0 ≤ x → x ≤ 1 → ρ₀ x = 1 := fun x h0x hx1 ↦ by
      dsimp only [ρ₀]; rw [ite_eq_left ⟨h0x, hx1⟩]
    have h2 : ∀ x, 1 < x → ρ₀ x = 0 := fun x hx ↦ by
      dsimp only [ρ₀]; rw [ite_eq_right (fun hm ↦ hx.not_ge hm.2)]
    have hind : ∀ k : ℕ, ∑ i ∈ Finset.range k, edist (ρ₀ (u (i + 1))) (ρ₀ (u i)) ≤
        if u k < 0 then 0 else if u k ≤ 1 then 1 else 2 := by
      intro k; induction k with
      | zero => simp
      | succ k ih =>
        have hle := hu (Nat.le_succ k)
        rw [Finset.sum_range_succ]
        rcases lt_or_ge (u (k + 1)) 0 with ha | ha <;> rcases lt_or_ge (u k) 0 with hb | hb
        · simp only [ha, hb, ↓reduceIte] at ih ⊢
          rw [h0 _ ha, h0 _ hb, edist_self]; simpa using ih
        · exfalso; linarith
        · simp only [ha.not_gt, ↓reduceIte, hb] at ih ⊢
          split_ifs <;> exact (add_le_add ih (hstep_ed _ _)).trans (by norm_num)
        · simp only [ha.not_gt, hb.not_gt, ↓reduceIte] at ih ⊢
          rcases le_or_gt (u (k + 1)) 1 with ha1 | ha1 <;> rcases le_or_gt (u k) 1 with hb1 | hb1
          · simp only [ha1, hb1, ↓reduceIte] at ih ⊢
            rw [h1_eq _ ha ha1, h1_eq _ hb hb1, edist_self, add_zero]; exact ih
          · exfalso; linarith
          · simp only [ha1.not_ge, hb1, ↓reduceIte] at ih ⊢
            exact (add_le_add ih (hstep_ed _ _)).trans (by norm_num)
          · simp only [ha1.not_ge, hb1.not_ge, ↓reduceIte] at ih ⊢
            rw [h2 _ ha1, h2 _ hb1, edist_self, add_zero]; exact ih
    refine (hind m).trans ?_; split_ifs <;> norm_num
  have hδ : Tendsto (fun N ↦ Finset.univ.sup' ⟨⟨0, Nat.succ_pos N⟩, Finset.mem_univ _⟩ (w N))
      atTop (𝓝 0) := by
    have hsup : ∀ N, Finset.univ.sup' ⟨⟨0, Nat.succ_pos N⟩, Finset.mem_univ _⟩ (w N) =
        ((N : ℝ) + 1)⁻¹ := fun N ↦
      le_antisymm (Finset.sup'_le _ _ fun _ _ ↦ le_rfl) (Finset.le_sup' (w N) (Finset.mem_univ 0))
    simp_rw [hsup]
    exact tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
  obtain ⟨ρ, hρ_meas, hρ_sol, -, -, hρ_mass_t, -, -, hW1, -⟩ :=
    tendsto_ftlEulerianDensity_strictAtomization_lwr isFtLVelocity_greenshields
      (contDiff_const.sub contDiff_id) (fun _ _ ↦ rfl) zero_le_one one_pos
      (by norm_num : (0 : ℝ) ≤ 2) (fun z ↦ by dsimp only [ρ₀]; split_ifs <;> norm_num)
      (Eventually.of_forall fun z ↦ by dsimp only [ρ₀]; split_ifs <;> norm_num)
      (fun z hz ↦ by dsimp only [ρ₀]; rw [ite_eq_right hz]) hρ_int hρ_mass hρ_tv
      (fun N ↦ Nat.succ_pos N) (fun N _ ↦ by dsimp only [w]; positivity)
      (fun N ↦ by
        dsimp only [w]
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        push_cast; rw [mul_inv_cancel₀ (by positivity)]) hδ
  exact ⟨ρ, hρ_meas, hρ_sol, hρ_mass_t, hW1⟩

/-- **Negative witness (non-entropic stationary downward shock)**: for Greenshields flux
`f(r) = r(1 - r)`, the stationary downward step `u(t, x) = 1_{x < 0}` is a Rankine–Hugoniot weak
solution that fails `IsKruzkovEntropySolution1D` at `k = 1 / 2`. -/
theorem not_isKruzkovEntropySolution1D_greenshields_downward_step :
    let u₀ : ℝ → ℝ := fun x ↦ if x < 0 then 1 else 0
    let u : ℝ → ℝ → ℝ := fun _ x ↦ u₀ x
    ¬ IsKruzkovEntropySolution1D (fun r ↦ r * (1 - r)) u₀ u := by
  intro u₀ u hu
  obtain ⟨htest, hsub_T⟩ := greenshields_test_bump
  let bt : ContDiffBump (1 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  let bx : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let φ : ℝ × ℝ → ℝ := fun p ↦ bt p.1 * bx p.2
  have hineq := hu.satisfiesKruzkovEntropy1DOn.entropy_ineq (1 / 2) htest
  have h1 : ∀ x : ℝ, |u₀ x - 1 / 2| = 1 / 2 := fun x ↦ by
    dsimp only [u₀]; split_ifs <;> norm_num
  have h2 : ∀ x : ℝ, kruzkovFlux (fun r ↦ r * (1 - r)) (1 / 2) (u₀ x) =
      if x < 0 then -(1 / 4 : ℝ) else 1 / 4 := fun x ↦ by
    dsimp only [u₀]; split_ifs <;> rw [kruzkovFlux_apply] <;> norm_num
  have hbx1 : ContDiff ℝ 1 bx := bx.contDiff
  have hφx : ∀ p : ℝ × ℝ, deriv (fun y ↦ φ (p.1, y)) p.2 = bt p.1 * deriv bx p.2 := fun p ↦
    ((hbx1.differentiable one_ne_zero p.2).hasDerivAt.const_mul (bt p.1)).deriv
  have h_eq : ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.univ,
        (|u p.1 p.2 - 1 / 2| * deriv (fun s ↦ φ (s, p.2)) p.1 +
          kruzkovFlux (fun r ↦ r * (1 - r)) (1 / 2) (u p.1 p.2) *
            deriv (fun y ↦ φ (p.1, y)) p.2) =
      -(1 / 2 : ℝ) * ∫ t in Set.Ioi (0 : ℝ), bt t := by
    let g_x : ℝ → ℝ := fun x ↦ (if x < 0 then -(1 / 4 : ℝ) else 1 / 4) * deriv bx x
    have hbt_int : IntegrableOn bt (Set.Ioi 0) volume :=
      (bt.continuous.integrable_of_hasCompactSupport bt.hasCompactSupport).integrableOn
    have hbx_deriv_cont : Continuous (deriv bx) := hbx1.continuous_deriv le_rfl
    have hgx_m : Measurable g_x :=
      ((Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
        measurable_const).mul hbx_deriv_cont.measurable)
    have hbx_supp_2 : ∀ x ∉ Set.Ioc (-2 : ℝ) 2, deriv bx x = 0 := fun x hx ↦ by
      refine deriv_eq_zero_of_notMem_tsupport fun hm ↦ hx ?_
      have h1 := bx.tsupport_eq ▸ hm
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le] at h1
      dsimp only [bx] at h1
      exact ⟨by linarith, by linarith⟩
    have hgx_int : Integrable g_x volume := by
      have h_comp : IsCompact (Set.Icc (-2 : ℝ) 2) := isCompact_Icc
      obtain ⟨Mg, hMg⟩ := h_comp.exists_bound_of_continuousOn hbx_deriv_cont.continuousOn
      refine ((integrableOn_const (hs := h_comp.measure_lt_top.ne) (C := max Mg 0)
        ).integrable_indicator measurableSet_Icc).mono' hgx_m.aestronglyMeasurable
        (Eventually.of_forall fun x ↦ ?_)
      by_cases hx : x ∈ Set.Icc (-2 : ℝ) 2
      · rw [Set.indicator_of_mem hx, Real.norm_eq_abs, abs_mul]
        have hq : |if x < 0 then -(1 / 4 : ℝ) else 1 / 4| ≤ 1 := by split_ifs <;> norm_num
        exact (mul_le_of_le_one_left (abs_nonneg _) hq).trans ((hMg x hx).trans (le_max_left _ _))
      · have hnot : x ∉ Set.Ioc (-2 : ℝ) 2 := fun hm ↦ hx ⟨hm.1.le, hm.2⟩
        rw [Set.indicator_of_notMem hx, show g_x x = 0 by simp [g_x, hbx_supp_2 x hnot], norm_zero]
    have hint1 : IntegrableOn (fun p : ℝ × ℝ ↦ (1 / 2 : ℝ) * deriv (fun s ↦ φ (s, p.2)) p.1)
        (Set.Ioi 0 ×ˢ Set.univ) volume :=
      ((integrable_deriv_t_smoothCompactTest htest.isSmoothCompactTestOn).const_mul
        (1 / 2)).integrableOn
    have hint2 : IntegrableOn (fun p : ℝ × ℝ ↦ bt p.1 * g_x p.2)
        (Set.Ioi 0 ×ˢ Set.univ) volume := by
      have hprod := hbt_int.mul_prod (hgx_int.integrableOn (s := (Set.univ : Set ℝ)))
      rwa [Measure.prod_restrict, ← Measure.volume_eq_prod] at hprod
    have h1_zero : ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.univ,
        (1 / 2 : ℝ) * deriv (fun s ↦ φ (s, p.2)) p.1 = 0 := by
      rw [integral_const_mul,
        integral_deriv_t_smoothCompactTest_eq_zero htest.isSmoothCompactTestOn, mul_zero]
    have h2_fub : ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.univ, bt p.1 * g_x p.2 =
        (∫ t in Set.Ioi (0 : ℝ), bt t) * ∫ x, g_x x := by
      have hprod : ∫ p in Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set ℝ), bt p.1 * g_x p.2 =
          ∫ p, bt p.1 * g_x p.2 ∂((volume.restrict (Set.Ioi (0 : ℝ))).prod
            (volume.restrict (Set.univ : Set ℝ))) := by
        rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      rw [hprod, integral_prod_mul]
      simp only [Measure.restrict_univ]
    have hgx_val : ∫ x, g_x x = -(1 / 2 : ℝ) := by
      have h_iv : ∫ x, g_x x = ∫ x in (-2 : ℝ)..2, g_x x := by
        rw [intervalIntegral.integral_of_le (by norm_num),
          setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
            simp [g_x, hbx_supp_2 x hx]]
      have h_left : ∫ x in (-2 : ℝ)..0, g_x x =
          -(1 / 4 : ℝ) * (bx 0 - bx (-2)) := by
        rw [intervalIntegral.integral_of_le (by norm_num),
          show ∫ x in Set.Ioc (-2 : ℝ) 0, g_x x =
            ∫ x in Set.Ioc (-2 : ℝ) 0, -(1 / 4 : ℝ) * deriv bx x from
            setIntegral_congr_ae measurableSet_Ioc (by
              filter_upwards [volume.ae_ne 0] with x hne hx
              have hx0 : x < 0 := lt_of_le_of_ne hx.2 hne
              simp [g_x, hx0]),
          ← intervalIntegral.integral_of_le (by norm_num), intervalIntegral.integral_const_mul,
          intervalIntegral.integral_deriv_eq_sub
            (fun x _ ↦ hbx1.differentiable one_ne_zero x)
            (hbx_deriv_cont.intervalIntegrable _ _)]
      have h_right : ∫ x in (0 : ℝ)..2, g_x x = (1 / 4 : ℝ) * (bx 2 - bx 0) := by
        rw [intervalIntegral.integral_of_le (by norm_num),
          show ∫ x in Set.Ioc (0 : ℝ) 2, g_x x =
            ∫ x in Set.Ioc (0 : ℝ) 2, (1 / 4 : ℝ) * deriv bx x from
            setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ by
              simp [g_x, not_lt.mpr hx.1.le],
          ← intervalIntegral.integral_of_le (by norm_num), intervalIntegral.integral_const_mul,
          intervalIntegral.integral_deriv_eq_sub
            (fun x _ ↦ hbx1.differentiable one_ne_zero x)
            (hbx_deriv_cont.intervalIntegrable _ _)]
      have hbx0 : bx 0 = 1 := bx.one_of_mem_closedBall (by dsimp only [bx]; norm_num)
      have hbx_m2 : bx (-2) = 0 := bx.zero_of_le_dist (by dsimp only [bx]; norm_num [Real.dist_eq])
      have hbx_p2 : bx 2 = 0 := bx.zero_of_le_dist (by dsimp only [bx]; norm_num [Real.dist_eq])
      rw [h_iv, ← intervalIntegral.integral_add_adjacent_intervals (b := 0)
        hgx_int.intervalIntegrable hgx_int.intervalIntegrable, h_left, h_right,
        hbx0, hbx_m2, hbx_p2]
      ring
    calc _ = ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.univ,
          ((1 / 2 : ℝ) * deriv (fun s ↦ φ (s, p.2)) p.1 + bt p.1 * g_x p.2) :=
          setIntegral_congr_fun (isOpen_Ioi.prod isOpen_univ).measurableSet fun p _ ↦ by
            dsimp only [u, g_x]; rw [h1 p.2, h2 p.2, hφx p]; ring
      _ = (∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.univ, (1 / 2 : ℝ) * deriv (fun s ↦ φ (s, p.2)) p.1) +
            ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.univ, bt p.1 * g_x p.2 := integral_add hint1 hint2
      _ = 0 + (∫ t in Set.Ioi (0 : ℝ), bt t) * (-(1 / 2 : ℝ)) := by rw [h1_zero, h2_fub, hgx_val]
      _ = _ := by ring
  have hbt_pos : 0 < ∫ t in Set.Ioi (0 : ℝ), bt t := by
    have hsupp_pos : 0 < volume (Function.support bt ∩ Set.Ioi (0 : ℝ)) := by
      have h_sub : Set.Ioo (1 / 2 : ℝ) (3 / 2) ⊆ Function.support bt ∩ Set.Ioi (0 : ℝ) :=
        fun t ht ↦ ⟨(bt.pos_of_mem_ball (by
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          dsimp only [bt]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩)).ne',
          show (0 : ℝ) < t by linarith [ht.1]⟩
      refine lt_of_lt_of_le ?_ (measure_mono h_sub)
      rw [Real.volume_Ioo]; norm_num
    exact (setIntegral_pos_iff_support_of_nonneg_ae
      (Eventually.of_forall fun _ ↦ bt.nonneg)
      (bt.continuous.integrable_of_hasCompactSupport bt.hasCompactSupport).integrableOn).mpr
      hsupp_pos
  dsimp only [Function.uncurry] at hineq
  rw [h_eq] at hineq
  linarith

end Witnesses

end FollowTheLeader
