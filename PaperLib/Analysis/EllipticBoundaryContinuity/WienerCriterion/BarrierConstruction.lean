/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticBoundaryContinuity.WienerCriterion.EquilibriumMeasure
public import TauCeti.Analysis.PDE.Perron.Barrier

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Regular
import TauCeti.Analysis.InnerProductSpace.Harmonic.Dilation
import TauCeti.Analysis.InnerProductSpace.Harmonic.Subharmonic
import TauCeti.Analysis.PDE.Perron.Regular

/-!
# Necessity, Barrier Construction, and Wiener's Criterion

Combines the necessity and sufficiency proofs of Wiener's capacity criterion in `ℝ^{m+3}` (`m ≥ 0`)
and transfers the equivalence to any finite-dimensional real inner product space of dimension at
least `3`.
-/

public section

noncomputable section

open Filter Metric Module Set TopologicalSpace MeasureTheory InnerProductSpace
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace TauCeti.Wiener

open PaperLib.Analysis.EllipticBoundaryContinuity.WienerCriterion

section WienerProof

variable {m : ℕ}

private abbrev ESp (m : ℕ) := EuclideanSpace ℝ (Fin (m + 3))

private abbrev capV (m : ℕ) := dirichletCapacity (volume : Measure (ESp m))

private lemma subharmonicOn_neg_finset_sum {ι : Type*} (I : Finset ι)
    (f : ι → ESp m → ℝ) {U : Set (ESp m)} (hU : IsOpen U)
    (hcont : ∀ i ∈ I, ContinuousOn (f i) U)
    (havg : ∀ i ∈ I, ∀ x ∈ U, ∀ᶠ r in 𝓝[>] (0 : ℝ), ⨍ y in ball x r, f i y ≤ f i x) :
    TauCeti.SubharmonicOn (-fun x => ∑ i ∈ I, f i x) U := by
  refine ⟨(continuousOn_finsetSum I hcont).neg, fun x hx => ?_⟩
  obtain ⟨r₀, hr₀, hr₀U⟩ := nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hx)
  refine Filter.Eventually.frequently <|
    (Filter.Eventually.and (Ioo_mem_nhdsGT hr₀) ((Filter.eventually_all_finset I).mpr
      fun i hi => havg i hi x hx)).mono fun r ⟨hr, hri⟩ => ?_
  have hint : ∀ i ∈ I, IntegrableOn (f i) (ball x r) volume := fun i hi =>
    (((hcont i hi).mono ((closedBall_subset_closedBall hr.2.le).trans hr₀U)).integrableOn_compact
      (isCompact_closedBall x r)).mono_set ball_subset_closedBall
  simp only [Pi.neg_apply, setAverage_eq, smul_eq_mul, integral_neg, mul_neg]
  rw [integral_finsetSum I hint, Finset.mul_sum]
  exact neg_le_neg (Finset.sum_le_sum fun i hi => by simpa [setAverage_eq] using hri i hi)

private lemma exists_ball_measure_gt_half_of_not_hasWienerConditionAt
    {Ω : Set (ESp m)} (hΩ : IsOpen Ω) (hnotW : ¬ HasWienerConditionAt (volume : Measure (ESp m)) Ω
      0) :
    ∃ K₁ : ℕ, ∀ k ≥ K₁, (1 / 2 : ℝ) * volume.real (ball (0 : ESp m) ((2 : ℝ)⁻¹ ^ k)) <
      volume.real (Ω ∩ ball (0 : ESp m) ((2 : ℝ)⁻¹ ^ k)) := by
  have htsum_ne : wienerSeries (volume : Measure (ESp m)) Ω 0 ≠ ⊤ := by
    rwa [hasWienerConditionAt_iff] at hnotW
  set C_cap : ℝ≥0∞ := capV m (closedBall 0 1) ⟨ball 0 2, isOpen_ball⟩
  have hC_pos : 0 < C_cap := by
    simpa only [mul_one] using
      dirichletCapacity_closedBall_pos (volume : Measure (ESp m)) 0 zero_lt_one
  have hC_lt : C_cap < ⊤ := by
    simpa only [mul_one] using
      dirichletCapacity_closedBall_lt_top (volume : Measure (ESp m)) 0 zero_lt_one
  have hC_R_pos : 0 < C_cap.toReal := ENNReal.toReal_pos hC_pos.ne' hC_lt.ne
  set V₁ : ℝ := volume.real (ball (0 : ESp m) 1)
  have hV₁_pos : 0 < V₁ :=
    ENNReal.toReal_pos (measure_ball_pos volume 0 zero_lt_one).ne' measure_ball_lt_top.ne
  set term : ℕ → ℝ≥0∞ := fun k =>
    capV m (Ωᶜ ∩ closedBall 0 ((2 : ℝ)⁻¹ ^ k)) ⟨ball 0 (2 * (2 : ℝ)⁻¹ ^ k), isOpen_ball⟩ /
    capV m (closedBall 0 ((2 : ℝ)⁻¹ ^ k)) ⟨ball 0 (2 * (2 : ℝ)⁻¹ ^ k), isOpen_ball⟩
  have htend : Tendsto (fun k => (term k).toReal) atTop (𝓝 0) :=
    (ENNReal.summable_toReal (by simpa [wienerSeries_def, term] using htsum_ne)).tendsto_atTop_zero
  obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.mp htend (V₁ / (8 * C_cap.toReal)) (by positivity)
  refine ⟨K₁, fun k hk => ?_⟩
  set r : ℝ := (2 : ℝ)⁻¹ ^ k
  have hr : 0 < r := by positivity
  have ht_lt : (term k).toReal < V₁ / (8 * C_cap.toReal) := by
    simpa [Real.dist_eq, abs_of_nonneg ENNReal.toReal_nonneg] using hK₁ k hk
  set c_k := capV m (Ωᶜ ∩ closedBall 0 r) ⟨ball 0 (2 * r), isOpen_ball⟩
  set d_k := capV m (closedBall 0 r) ⟨ball 0 (2 * r), isOpen_ball⟩
  have hd_pos : 0 < d_k := dirichletCapacity_closedBall_pos (volume : Measure (ESp m)) 0 hr
  have hd_lt : d_k < ⊤ := dirichletCapacity_closedBall_lt_top (volume : Measure (ESp m)) 0 hr
  have hc_lt : c_k < ⊤ := (dirichletCapacity_mono_left volume inter_subset_right _).trans_lt hd_lt
  have hpoin := mul_le_mul_of_nonneg_left (a := ENNReal.ofReal (4 * r ^ 2))
    (measure_div_four_sq_le_dirichletCapacity_ball (volume : Measure (ESp m)) 0 hr
      (K := Ωᶜ ∩ closedBall 0 r) (inter_subset_right.trans (closedBall_subset_ball (by linarith))))
    zero_le
  rw [ENNReal.mul_div_cancel (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    ENNReal.ofReal_ne_top] at hpoin
  have hvol_compl_cball : volume.real (Ωᶜ ∩ closedBall (0 : ESp m) r) ≤ 4 * r ^ 2 * c_k.toReal := by
    simpa [measureReal_def, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg r)]
      using ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hc_lt.ne) hpoin
  have hdk_eq : d_k.toReal = r ^ (((m + 3 : ℕ) : ℝ) - 2) * C_cap.toReal := by
    rw [show d_k = ENNReal.ofReal (r ^ (((m + 3 : ℕ) : ℝ) - 2)) * C_cap from
      dirichletCapacity_closedBall_eq_rpow_mul (n := m + 3) hr,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg hr.le _)]
  have hck_eq : c_k.toReal = d_k.toReal * (term k).toReal := by
    have hdR : 0 < d_k.toReal := ENNReal.toReal_pos hd_pos.ne' hd_lt.ne
    rw [show term k = c_k / d_k from rfl, ENNReal.toReal_div]; field_simp [hdR.ne']
  have hvol_ball : volume.real (ball (0 : ESp m) r) = r ^ (m + 3) * V₁ := by
    rw [measureReal_def, Measure.addHaar_ball_of_pos volume 0 hr, finrank_euclideanSpace_fin,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr.le _), ← measureReal_def]
  have hsub : volume.real (Ωᶜ ∩ ball (0 : ESp m) r) ≤ volume.real (Ωᶜ ∩ closedBall (0 : ESp m) r) :=
    measureReal_mono (inter_subset_inter_right Ωᶜ ball_subset_closedBall)
      ((measure_mono inter_subset_right).trans_lt measure_closedBall_lt_top).ne
  have hr_pow : r ^ 2 * r ^ (((m + 3 : ℕ) : ℝ) - 2) = r ^ (m + 3) := by
    rw [← Real.rpow_natCast r 2, ← Real.rpow_add hr,
      show ((2 : ℕ) : ℝ) + (((m + 3 : ℕ) : ℝ) - 2) = ((m + 3 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast]
  have hlt_half : volume.real (Ωᶜ ∩ ball (0 : ESp m) r) <
    (1 / 2 : ℝ) * volume.real (ball (0 : ESp m) r) := by
    have h1 : 4 * C_cap.toReal * (term k).toReal < (1 / 2 : ℝ) * V₁ := by
      rw [lt_div_iff₀ (by positivity)] at ht_lt; linarith
    have h2 : 4 * r ^ 2 * c_k.toReal = 4 * C_cap.toReal * r ^ (m + 3) * (term k).toReal := by
      rw [hck_eq, hdk_eq, ← hr_pow]; ring
    rw [hvol_ball]; nlinarith [pow_pos hr (m + 3), hsub.trans hvol_compl_cball]
  have hadd : volume.real (ball (0 : ESp m) r) =
      volume.real (Ω ∩ ball (0 : ESp m) r) + volume.real (Ωᶜ ∩ ball (0 : ESp m) r) := by
    conv_lhs => rw [show ball (0 : ESp m) r = (Ω ∩ ball 0 r) ∪ (Ωᶜ ∩ ball 0 r) by
      rw [← union_inter_distrib_right, union_compl_self, univ_inter]]
    rw [measureReal_union ((disjoint_compl_right.inter_left _).inter_right _)
      (hΩ.isClosed_compl.measurableSet.inter measurableSet_ball)
      ((measure_mono inter_subset_right).trans_lt measure_ball_lt_top).ne
      ((measure_mono inter_subset_right).trans_lt measure_ball_lt_top).ne]
  linarith

private lemma exists_mem_perronFamily_gt_on_compact {Ω L : Set (ESp m)} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) {g : ESp m → ℝ} (hg0 : ∀ x, 0 ≤ g x) (hg1 : ∀ x, g x ≤ 1)
    (hL : IsCompact L) (hLΩ : L ⊆ Ω) {c : ℝ} (hgt : ∀ x ∈ L, c < TauCeti.perronSolution Ω g x) :
    ∃ v ∈ TauCeti.perronFamily Ω g, ∀ x ∈ L, c < v x := by
  have h0 : (fun _ : ESp m => (0 : ℝ)) ∈ TauCeti.perronFamily Ω g :=
    TauCeti.mem_perronFamily.2 ⟨(harmonicOnNhd_const 0).subharmonicOn, continuousOn_const,
      fun x _ => hg0 x⟩
  have hex : ∀ x ∈ L, ∃ v ∈ TauCeti.perronFamily Ω g, c < v x := fun x hx => by
    have hbdd : BddAbove ((fun v : ESp m → ℝ => v x) '' TauCeti.perronFamily Ω g) :=
      ⟨1, by rintro _ ⟨v, hv, rfl⟩; have hv' := TauCeti.mem_perronFamily.1 hv
             exact hv'.1.le_of_le_frontier hΩ hb hv'.2.1 (harmonicOnNhd_const 1) continuousOn_const
               (fun y hy => (hv'.2.2 y hy).trans (hg1 y)) x (subset_closure (hLΩ hx))⟩
    have hlt := hgt x hx
    rw [TauCeti.perronSolution_def, lt_csSup_iff hbdd ⟨0, _, h0, rfl⟩] at hlt
    obtain ⟨_, ⟨v, hv, rfl⟩, hvc⟩ := hlt
    exact ⟨v, hv, hvc⟩
  choose v_of hv_mem hv_gt using hex
  let U_of : L → Set (ESp m) := fun x => Ω ∩ {y | c < v_of x.val x.property y}
  have hU_open : ∀ x : L, IsOpen (U_of x) := fun x => isOpen_iff_mem_nhds.mpr fun y hy =>
    Filter.inter_mem (hΩ.mem_nhds hy.1)
      (((TauCeti.mem_perronFamily.1 (hv_mem x.val x.property)).1.continuousOn.continuousAt
        (hΩ.mem_nhds hy.1)).eventually (lt_mem_nhds hy.2))
  obtain ⟨t, ht⟩ := hL.elim_finite_subcover U_of hU_open fun x hx =>
    mem_iUnion.mpr ⟨⟨x, hx⟩, hLΩ hx, hv_gt x hx⟩
  have hfold : ∀ s : Finset L, ∃ w ∈ TauCeti.perronFamily Ω g, ∀ x ∈ s, ∀ y,
    v_of x.val x.property y ≤ w y := by
    intro s; induction s using Finset.cons_induction with
    | empty => exact ⟨fun _ => 0, h0, fun _ h => absurd h (Finset.notMem_empty _)⟩
    | cons a s _ ih =>
      obtain ⟨w, hw, hws⟩ := ih
      exact ⟨v_of a.val a.property ⊔ w, TauCeti.sup_mem_perronFamily hΩ
          (hv_mem a.val a.property) hw, fun x hx y =>
        (Finset.mem_cons.mp hx).elim (fun h => h ▸ le_sup_left) fun h =>
          (hws x h y).trans le_sup_right⟩
  obtain ⟨w, hw, hwt⟩ := hfold t
  refine ⟨w, hw, fun y hy => ?_⟩
  obtain ⟨x, hx⟩ := mem_iUnion.mp (ht hy)
  obtain ⟨hxt, _, hygt⟩ := mem_iUnion.mp hx
  exact hygt.trans_le (hwt x hxt y)

private lemma not_exists_isBarrier_of_not_hasWienerConditionAt
    {Ω : Set (ESp m)} (hΩ : IsOpen Ω) (hΩ_sub : Ω ⊆ ball (0 : ESp m) (1 / 4))
    (hnotW : ¬ HasWienerConditionAt (volume : Measure (ESp m)) Ω 0) :
    ¬ ∃ w : ESp m → ℝ, TauCeti.IsBarrier Ω 0 w := by
  classical
  rintro ⟨w_bar, hw_bar⟩
  have hb : Bornology.IsBounded Ω := isBounded_ball.subset hΩ_sub
  set C_cap : ℝ≥0∞ := capV m (closedBall 0 1) ⟨ball 0 2, isOpen_ball⟩
  have hC_pos : 0 < C_cap := by
    simpa only [mul_one] using
      dirichletCapacity_closedBall_pos (volume : Measure (ESp m)) 0 zero_lt_one
  have hC_lt : C_cap < ⊤ := by
    simpa only [mul_one] using
      dirichletCapacity_closedBall_lt_top (volume : Measure (ESp m)) 0 zero_lt_one
  set C_capR : ℝ := C_cap.toReal
  have hC_capR_pos : 0 < C_capR := ENNReal.toReal_pos hC_pos.ne' hC_lt.ne
  have hC_N_pos : 0 < newtonConst (m + 3) := newtonConst_pos m
  obtain ⟨C_B, hC_B_pos, hball_avg⟩ := exists_ballAverage_le_rpow_mul_cap m
  set M₀ : ℝ := C_capR * max (newtonConst (m + 3) * (8 : ℝ) ^ (m + 1)) (C_B * (4 : ℝ) ^ (m + 1))
  have hM₀_pos : 0 < M₀ := mul_pos hC_capR_pos (lt_of_lt_of_le (by positivity) (le_max_left _ _))
  set r : ℕ → ℝ := fun k => (2 : ℝ)⁻¹ ^ k
  have hr_pos : ∀ k, 0 < r k := fun k => by positivity
  set term : ℕ → ℝ≥0∞ := fun k =>
    capV m (Ωᶜ ∩ closedBall 0 (r k)) ⟨ball 0 (2 * r k), isOpen_ball⟩ /
    capV m (closedBall 0 (r k)) ⟨ball 0 (2 * r k), isOpen_ball⟩
  have hsumm : Summable (fun k => (term k).toReal) :=
    ENNReal.summable_toReal (by simpa [wienerSeries_def, term, r,
      hasWienerConditionAt_iff] using hnotW)
  set ε : ℝ := 1 / (48 * M₀)
  have hε_pos : 0 < ε := by positivity
  obtain ⟨K₁, hK₁⟩ := exists_ball_measure_gt_half_of_not_hasWienerConditionAt hΩ hnotW
  have htail : Tendsto (fun K => ∑' n, (term (K + n)).toReal) atTop (𝓝 0) :=
    (tendsto_sum_nat_add (fun k => (term k).toReal)).congr fun K => tsum_congr fun n =>
      by rw [add_comm]
  obtain ⟨K₂, hK₂⟩ := Metric.tendsto_atTop.mp htail ε hε_pos
  set K : ℕ := max 3 (max K₁ K₂)
  have hK3 : 3 ≤ K := le_max_left _ _
  have hKK₁ : K₁ ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hKK₂ : K₂ ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  have htail_K : ∑' n, (term (K + n)).toReal < ε := by
    have hK₂_lt : ∑' n, (term (K₂ + n)).toReal < ε := by
      simpa [Real.dist_eq, abs_of_nonneg (tsum_nonneg fun _ =>
        ENNReal.toReal_nonneg)] using hK₂ K₂ le_rfl
    refine lt_of_le_of_lt (le_of_tendsto (hsumm.comp_injective (add_right_injective
      K)).hasSum.tendsto_sum_nat
      (.of_forall fun N => ?_)) hK₂_lt
    have hsh : ∑ n ∈ Finset.range N, (term (K + n)).toReal =
        ∑ i ∈ (Finset.range N).image (fun n => (K - K₂) + n), (term (K₂ + i)).toReal := by
      rw [Finset.sum_image (fun _ _ _ _ h => by omega)]
      exact Finset.sum_congr rfl fun n _ => by congr 2; omega
    dsimp only [Function.comp_def]; rw [hsh]
    exact (hsumm.comp_injective (add_right_injective K₂)).sum_le_tsum _ fun _ _ =>
      ENNReal.toReal_nonneg
  have hexp_eq : 2 - ((m + 3 : ℕ) : ℝ) = -((m + 1 : ℕ) : ℝ) := by push_cast; ring
  have h2r_lt1 : ∀ k, 3 ≤ k → 2 * r k < 1 := fun k hk => by
    dsimp only [r]
    have h := pow_le_pow_of_le_one (a := (2 : ℝ)⁻¹) (by norm_num) (by norm_num) hk
    norm_num at h; linarith
  -- Cutoff `g` and Perron solution `> 3/4` on `Ω ∩ ball 0 (r j)`.
  let g : ESp m → ℝ := fun x => max 0 (min 1 (2 - ‖x‖ / r (K + 1)))
  have hg_cont : Continuous g :=
    continuous_const.max (continuous_const.min (continuous_const.sub (continuous_norm.div_const _)))
  have hg0 : ∀ x, 0 ≤ g x := fun x => le_max_left _ _
  have hg1 : ∀ x, g x ≤ 1 := fun x => max_le zero_le_one (min_le_left _ _)
  have hg_out : ∀ x, r K ≤ ‖x‖ → g x = 0 := fun x hx => by
    have hrK : r K = 2 * r (K + 1) := by dsimp [r]; rw [pow_succ]; ring
    exact max_eq_left ((min_le_right _ _).trans (by
      have := (le_div_iff₀ (hr_pos (K + 1))).mpr (by linarith : 2 * r (K + 1) ≤ ‖x‖); linarith))
  have hg_bdd : Bornology.IsBounded (g '' frontier Ω) :=
    (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).mpr ⟨1, by
      rintro _ ⟨x, -, rfl⟩; simp [Real.norm_eq_abs, abs_of_nonneg (hg0 x), hg1 x]⟩
  have htend_P :=
    TauCeti.tendsto_perronSolution_of_isBarrier hΩ hb hg_bdd hw_bar hg_cont.continuousWithinAt
  rw [show g 0 = 1 by simp [g]] at htend_P
  obtain ⟨δ, hδ, hδP⟩ :=
    Metric.mem_nhdsWithin_iff.mp (Metric.tendsto_nhds.mp htend_P (1 / 4) (by norm_num))
  have hr_tend : Tendsto r atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨J₀, hJ₀⟩ := Metric.tendsto_atTop.mp hr_tend δ hδ
  set j : ℕ := max (K + 3) J₀
  have hrj_lt : r j < δ := by
    simpa [Real.dist_eq, abs_of_pos (hr_pos j)] using hJ₀ j (le_max_right _ _)
  have hP_gt : ∀ x ∈ Ω ∩ ball (0 : ESp m) (r j), (3 / 4 : ℝ) < TauCeti.perronSolution Ω g x := by
    intro x ⟨hxΩ, hxB⟩
    have h : dist (TauCeti.perronSolution Ω g x) 1 < 1 / 4 :=
      hδP ⟨ball_subset_ball hrj_lt.le hxB, subset_closure hxΩ⟩
    rw [Real.dist_eq, abs_lt] at h; linarith
  -- Inner regularity gives compact `L ⊆ Ω ∩ ball 0 (r j)` with `volume.real L > (1/3) * volume.real
  -- (ball 0 (r j))`.
  have hvol_j_pos : 0 < volume.real (ball (0 : ESp m) (r j)) :=
    ENNReal.toReal_pos (measure_ball_pos volume 0 (hr_pos j)).ne' measure_ball_lt_top.ne
  have hmeas_fin : volume (Ω ∩ ball (0 : ESp m) (r j)) ≠ ⊤ :=
    ((measure_mono inter_subset_right).trans_lt measure_ball_lt_top).ne
  obtain ⟨L, hL_sub, hL_cpt, hL_diff⟩ :=
    (hΩ.inter isOpen_ball).measurableSet.exists_isCompact_sdiff_lt hmeas_fin
      (ENNReal.ofReal_pos.mpr (by positivity : (0 : ℝ) <
        (1 / 6) * volume.real (ball (0 : ESp m) (r j)))).ne'
  have hL_vol : (1 / 3 : ℝ) * volume.real (ball (0 : ESp m) (r j)) < volume.real L := by
    have hdiff_r : volume.real ((Ω ∩ ball (0 : ESp m) (r j)) \ L) <
        (1 / 6 : ℝ) * volume.real (ball (0 : ESp m) (r j)) := by
      simpa [measureReal_def, ENNReal.toReal_ofReal (by positivity :
        (0 : ℝ) ≤ (1 / 6) * volume.real (ball (0 : ESp m) (r j)))] using
        ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hL_diff
    have hsdiff := measureReal_sdiff hL_sub hL_cpt.measurableSet hmeas_fin
    dsimp only [r] at hdiff_r hsdiff ⊢
    linarith [hK₁ j (hKK₁.trans (by omega))]
  obtain ⟨v, hv_mem, hv_gt⟩ := exists_mem_perronFamily_gt_on_compact hΩ hb hg0 hg1 hL_cpt
    (hL_sub.trans inter_subset_left) fun x hx => hP_gt x (hL_sub hx)
  -- Pick `N > j + 2` for center-ball average `< 1/16`.
  have htend_N : Tendsto (fun N => C_B * C_capR * (r N / r j) ^ (m + 1)) atTop (𝓝 0) := by
    simpa using ((hr_tend.div_const (r j)).pow (m + 1)).const_mul (C_B * C_capR)
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp htend_N (1 / 16) (by norm_num)
  set N : ℕ := max (j + 3) N₀
  have hcenter_lt : C_B * C_capR * (r N / r j) ^ (m + 1) < 1 / 16 := by
    have h := hN₀ N (le_max_right _ _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
    exact h
  -- Annulus covers and capacitary potentials indexed by `i : ℕ` for scale `K + i`.
  have hcover : ∀ i : ℕ, ∃ (s : Finset (ESp m × ℝ)) (D : CapacitaryPotential m s),
      isFiniteClosedBallUnionIn s (ball (0 : ESp m) (2 * r (K + i)) \ closedBall 0 (r (K + i + 2)))
        ∧
      (Ωᶜ ∩ (closedBall (0 : ESp m) (r (K + i)) \ ball 0 (r (K + i + 1)))) ⊆ closedBallUnion s ∧
      (capV m (closedBallUnion s) (unitBallOpen m)).toReal ≤
        C_capR * (r (K + i)) ^ (m + 1) * ((term (K + i)).toReal + ε * (2 : ℝ)⁻¹ ^ (K + i)) := by
    intro i; set k := K + i
    set A_k : Set (ESp m) := Ωᶜ ∩ (closedBall 0 (r k) \ ball 0 (r (k + 1)))
    set V_k : Set (ESp m) := ball 0 (2 * r k) \ closedBall 0 (r (k + 2))
    set U_k : Opens (ESp m) := ⟨ball 0 (2 * r k), isOpen_ball⟩
    have hAk_cpt : IsCompact A_k := (isCompact_closedBall 0 (r k)).of_isClosed_subset
      (hΩ.isClosed_compl.inter (isClosed_closedBall.sdiff isOpen_ball)) (inter_subset_right.trans
        sdiff_subset)
    have hAk_sub : A_k ⊆ V_k := by
      rintro x ⟨-, hle, hgt⟩
      rw [mem_closedBall_zero_iff] at hle; rw [mem_ball_zero_iff, not_lt] at hgt
      have hr2 : r (k + 2) < r (k + 1) := by
        dsimp only [r]; rw [pow_succ]; linarith [pow_pos (by norm_num : (0 : ℝ) < 2⁻¹) (k + 1)]
      exact ⟨mem_ball_zero_iff.mpr (by linarith [hr_pos k]), fun hm =>
        by linarith [mem_closedBall_zero_iff.mp hm]⟩
    have hUk_le : U_k ≤ unitBallOpen m := ball_subset_ball (h2r_lt1 k (by omega)).le
    set c_k := capV m (Ωᶜ ∩ closedBall 0 (r k)) U_k
    set d_k := capV m (closedBall 0 (r k)) U_k
    have hd_lt : d_k < ⊤ := dirichletCapacity_closedBall_lt_top volume 0 (hr_pos k)
    have hc_lt : c_k < ⊤ :=
      (dirichletCapacity_mono_left volume inter_subset_right U_k).trans_lt hd_lt
    set δ_k : ℝ := C_capR * (r k) ^ (m + 1) * (ε * (2 : ℝ)⁻¹ ^ k)
    have hcap_lt : capV m A_k U_k < c_k + ENNReal.ofReal δ_k :=
      (dirichletCapacity_mono_left volume (inter_subset_inter_right Ωᶜ sdiff_subset) U_k).trans_lt
        (ENNReal.lt_add_right hc_lt.ne (ENNReal.ofReal_pos.mpr (by positivity)).ne')
    obtain ⟨s, hs_Vk, hAk_int, hs_cap⟩ := exists_finiteClosedBallUnion_dirichletCapacity_lt
      (volume : Measure (ESp m)) hAk_cpt (isOpen_ball.sdiff isClosed_closedBall) hAk_sub hcap_lt
    obtain ⟨D⟩ := exists_capacitaryPotential (fun p hp =>
      ⟨(hs_Vk p hp).1, (hs_Vk p hp).2.trans (sdiff_subset.trans hUk_le)⟩)
    refine ⟨s, D, hs_Vk, hAk_int.trans interior_subset, ?_⟩
    have hto := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hc_lt.ne, ENNReal.ofReal_ne_top⟩)
      ((dirichletCapacity_anti_right volume _ hUk_le).trans hs_cap.le)
    rw [ENNReal.toReal_add hc_lt.ne ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (by positivity)] at hto
    have hdk_eq : d_k.toReal = (r k) ^ (m + 1) * C_capR := by
      rw [show d_k = ENNReal.ofReal ((r k) ^ (((m + 3 : ℕ) : ℝ) - 2)) * C_cap from
        dirichletCapacity_closedBall_eq_rpow_mul (n := m + 3) (hr_pos k),
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg (hr_pos k).le _),
        show (((m + 3 : ℕ) : ℝ) - 2) = ((m + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
    have hck_eq : c_k.toReal = C_capR * (r k) ^ (m + 1) * (term k).toReal := by
      have hdR : 0 < d_k.toReal :=
        ENNReal.toReal_pos (dirichletCapacity_closedBall_pos volume 0 (hr_pos k)).ne' hd_lt.ne
      rw [show term k = c_k / d_k from rfl, ENNReal.toReal_div]; rw [hdk_eq] at hdR ⊢
      have hrp : (r k) ^ (m + 1) ≠ 0 := (pow_pos (hr_pos k) _).ne'
      field_simp [hC_capR_pos.ne', hrp]
    dsimp only [δ_k] at hto; linarith
  choose s_of D_of hs_Vk hA_sub hcap_of using hcover
  -- Center ball cover `s_star = {(0, r N)}` and potential `D_star`.
  let s_star : Finset (ESp m × ℝ) := {(0, r N)}
  have hs_star_B1 : isFiniteClosedBallUnionIn s_star (ball 0 1) := by
    intro p hp; rcases Finset.mem_singleton.mp hp with rfl
    exact ⟨hr_pos N, closedBall_subset_ball (by linarith [hr_pos N, h2r_lt1 N (by omega)])⟩
  obtain ⟨D_star⟩ := exists_capacitaryPotential hs_star_B1
  have hcap_star : (capV m (closedBallUnion s_star) (unitBallOpen m)).toReal ≤
    C_capR * (r N) ^ (m + 1) := by
    rw [closedBallUnion_singleton]
    have hUN : (⟨ball (0 : ESp m) (2 * r N), isOpen_ball⟩ : Opens (ESp m)) ≤ unitBallOpen m :=
      ball_subset_ball (h2r_lt1 N (by omega)).le
    have hto := ENNReal.toReal_mono
      (dirichletCapacity_closedBall_lt_top (volume : Measure (ESp m)) 0 (hr_pos N)).ne
      (dirichletCapacity_anti_right (volume : Measure (ESp m)) (closedBall (0 : ESp m) (r N)) hUN)
    rw [dirichletCapacity_closedBall_eq_rpow_mul (n := m + 3) (hr_pos N),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg (hr_pos N).le _),
      show (((m + 3 : ℕ) : ℝ) - 2) = ((m + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast] at hto
    linarith
  -- Finite sum `S x = D_star.u x + ∑ i ∈ range (N - K), (D_of i).u x` indexed by `range (N - K +
  -- 1)`.
  let piece : ℕ → ESp m → ℝ
    | 0 => D_star.u
    | i + 1 => (D_of i).u
  let S : ESp m → ℝ := fun x => ∑ t ∈ Finset.range (N - K + 1), piece t x
  have hpiece_cont : ∀ t, ContinuousOn (piece t) (closedBall 0 1) := by
    rintro (_ | i); exacts [D_star.continuousOn_closedBall, (D_of i).continuousOn_closedBall]
  have hpiece_nn : ∀ t, ∀ x ∈ closedBall (0 : ESp m) 1, 0 ≤ piece t x := by
    rintro (_ | i) x hx; exacts [D_star.nonneg x hx, (D_of i).nonneg x hx]
  have hS_cont : ContinuousOn S (closedBall 0 1) :=
    continuousOn_finsetSum _ fun t _ => hpiece_cont t
  have hS_nn : ∀ x ∈ closedBall (0 : ESp m) 1, 0 ≤ S x := fun x hx =>
    Finset.sum_nonneg fun t _ => hpiece_nn t x hx
  have hS_subneg : TauCeti.SubharmonicOn (-S) (ball 0 1) :=
    subharmonicOn_neg_finset_sum _ piece isOpen_ball (fun t _ =>
      (hpiece_cont t).mono ball_subset_closedBall)
      fun t _ x hx => by
        rcases t with _ | i
        · exact D_star.eventually_setAverage_le hx
        · exact (D_of i).eventually_setAverage_le hx
  -- Comparison `v ≤ S` on `closure Ω`.
  have hclΩ_sub : closure Ω ⊆ ball (0 : ESp m) 1 :=
    (closure_minimal (hΩ_sub.trans ball_subset_closedBall) isClosed_closedBall).trans
      (closedBall_subset_ball (by norm_num))
  have hv_le_S : ∀ x ∈ closure Ω, v x ≤ S x := by
    have hv := TauCeti.mem_perronFamily.1 hv_mem
    refine hv.1.le_of_le_frontier_of_subharmonicOn_neg hΩ hb hv.2.1
      (hS_subneg.mono (hΩ_sub.trans (ball_subset_ball (by norm_num))))
      (hS_cont.mono (hclΩ_sub.trans ball_subset_closedBall)) fun x hx => ?_
    have hxB1 : x ∈ closedBall (0 : ESp m) 1 :=
      ball_subset_closedBall (hclΩ_sub (frontier_subset_closure hx))
    by_cases hxK : ‖x‖ ≤ r K
    · refine (hv.2.2 x hx).trans ((hg1 x).trans ?_)
      by_cases hxN : ‖x‖ ≤ r N
      · exact (D_star.eq_one_on x (by
            rw [closedBallUnion_singleton]; exact mem_closedBall_zero_iff.mpr hxN)).symm.le.trans
          (Finset.single_le_sum (fun t _ =>
            hpiece_nn t x hxB1) (Finset.mem_range.mpr (by omega) : 0 ∈ _))
      · push Not at hxN
        have hne : ((Finset.range (N - K)).filter fun i => ‖x‖ ≤ r (K + i)).Nonempty :=
          ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by simpa using hxK⟩⟩
        obtain ⟨i, hi_mem, hi_max⟩ := Finset.exists_max_image _ id hne
        obtain ⟨hi_r, hi_le⟩ := Finset.mem_filter.mp hi_mem
        rw [Finset.mem_range] at hi_r
        have hi_lo : r (K + i + 1) ≤ ‖x‖ := by
          by_contra hlt; push Not at hlt
          by_cases hi1 : i + 1 < N - K
          · have :=
              hi_max (i + 1) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi1,
                by simpa [add_assoc] using hlt.le⟩)
            simp at this
          · rw [show K + i + 1 = N by omega] at hlt; linarith
        have hxA : x ∈ Ωᶜ ∩ (closedBall (0 : ESp m) (r (K + i)) \ ball 0 (r (K + i + 1))) :=
          ⟨(hΩ.frontier_eq ▸ hx).2, mem_closedBall_zero_iff.mpr hi_le,
            fun h => by linarith [mem_ball_zero_iff.mp h]⟩
        exact ((D_of i).eq_one_on x (hA_sub i hxA)).symm.le.trans
          (Finset.single_le_sum (fun t _ => hpiece_nn t x hxB1)
            (Finset.mem_range.mpr (by omega) : i + 1 ∈ _))
    · exact (hv.2.2 x hx).trans ((hg_out x (not_le.mp hxK).le).le.trans (hS_nn x hxB1))
  -- Lower bound `1/4 < ⨍_{ball 0 (r j)} S`.
  have h2rj_lt1 : 2 * r j < 1 := h2r_lt1 j (by omega)
  have hbj_sub : closedBall (0 : ESp m) (r j) ⊆ closedBall 0 1 :=
    closedBall_subset_closedBall (by linarith [hr_pos j])
  have hS_int_j : IntegrableOn S (ball (0 : ESp m) (r j)) volume :=
    ((hS_cont.mono hbj_sub).integrableOn_compact (isCompact_closedBall 0 (r j))).mono_set
      ball_subset_closedBall
  have havg_lower : (1 / 4 : ℝ) < ⨍ z in ball (0 : ESp m) (r j), S z := by
    have hL_ball : L ⊆ ball (0 : ESp m) (r j) := hL_sub.trans inter_subset_right
    have hint_L : (3 / 4 : ℝ) * volume.real L ≤ ∫ z in L, S z := by
      calc (3 / 4 : ℝ) * volume.real L = ∫ _ in L, (3 / 4 : ℝ) := by simp [mul_comm]
        _ ≤ ∫ z in L, S z := setIntegral_mono_on (integrableOn_const hL_cpt.measure_lt_top.ne)
            ((hS_cont.mono (hL_ball.trans (ball_subset_closedBall.trans
              hbj_sub))).integrableOn_compact hL_cpt)
            hL_cpt.measurableSet fun z hz =>
              (hv_gt z hz).le.trans (hv_le_S z (subset_closure (hL_sub hz).1))
    have hint_le : ∫ z in L, S z ≤ ∫ z in ball (0 : ESp m) (r j), S z :=
      setIntegral_mono_set hS_int_j
        ((ae_restrict_mem measurableSet_ball).mono fun z hz =>
          hS_nn z (hbj_sub (ball_subset_closedBall hz)))
        (.of_forall hL_ball)
    rw [setAverage_eq, smul_eq_mul, ← div_eq_inv_mul, lt_div_iff₀ hvol_j_pos]
    nlinarith [hL_vol, hint_L, hint_le]
  -- Split `⨍ S = ⨍ D_star.u + ∑ i ∈ range (N - K), ⨍ (D_of i).u`.
  have havg_split : ⨍ z in ball (0 : ESp m) (r j), S z =
      (⨍ z in ball (0 : ESp m) (r j), D_star.u z) +
        ∑ i ∈ Finset.range (N - K), ⨍ z in ball (0 : ESp m) (r j), (D_of i).u z := by
    have hp_int : ∀ t ∈ Finset.range (N - K + 1),
      IntegrableOn (piece t) (ball (0 : ESp m) (r j)) volume :=
      fun t _ => (((hpiece_cont t).mono hbj_sub).integrableOn_compact
        (isCompact_closedBall 0 (r j))).mono_set ball_subset_closedBall
    simp_rw [S, setAverage_eq, smul_eq_mul]
    rw [integral_finsetSum _ hp_int, Finset.mul_sum, Finset.sum_range_succ', add_comm]
  have hrj_pow : (r j) ^ (2 - ((m + 3 : ℕ) : ℝ)) = ((r j) ^ (m + 1))⁻¹ := by
    rw [hexp_eq, Real.rpow_neg (hr_pos j).le, Real.rpow_natCast]
  have hstar_avg : ⨍ z in ball (0 : ESp m) (r j), D_star.u z < 1 / 16 := by
    have h1 := hball_avg hs_star_B1 D_star (hr_pos j) h2rj_lt1
    have h2 : C_B * (r j) ^ (2 - ((m + 3 : ℕ) : ℝ)) * (capV m (closedBallUnion s_star)
      (unitBallOpen m)).toReal ≤
        C_B * C_capR * (r N / r j) ^ (m + 1) := by
      rw [hrj_pow, div_pow, div_eq_mul_inv]
      linarith [mul_le_mul_of_nonneg_left hcap_star (by positivity : (0 : ℝ) ≤
        C_B * ((r j) ^ (m + 1))⁻¹)]
    exact h1.trans_lt (h2.trans_lt hcenter_lt)
  have hann_avg : ∀ i ∈ Finset.range (N - K),
      ⨍ z in ball (0 : ESp m) (r j), (D_of i).u z ≤
        M₀ * ((term (K + i)).toReal + ε * (2 : ℝ)⁻¹ ^ (K + i)) := by
    intro i _; set k := K + i
    have hs_B1 : isFiniteClosedBallUnionIn (s_of i) (ball 0 1) := fun p hp =>
      ⟨(hs_Vk i p hp).1,
        (hs_Vk i p hp).2.trans (sdiff_subset.trans (ball_subset_ball (h2r_lt1 k (by omega)).le))⟩
    by_cases hkj : k + 3 ≤ j
    · have hpt : ∀ z ∈ ball (0 : ESp m) (r j),
          (D_of i).u z ≤ M₀ * ((term k).toReal + ε * (2 : ℝ)⁻¹ ^ k) := by
        intro z hz
        have hznorm : ‖z‖ < r j := mem_ball_zero_iff.mp hz
        have hrj_le : r j ≤ r (k + 3) := pow_le_pow_of_le_one (by norm_num) (by norm_num) hkj
        have hzB1 : z ∈ ball (0 : ESp m) 1 \ closedBallUnion (s_of i) :=
          ⟨mem_ball_zero_iff.mpr (by linarith [hr_pos j]), fun hm => by
            have hy := closedBallUnion_subset (hs_Vk i) hm
            have : r (k + 3) < r (k + 2) := by
              have hpos := hr_pos (k + 2); dsimp only [r] at hpos ⊢; rw [pow_succ]; linarith
            linarith [not_le.mp fun h => hy.2 (mem_closedBall_zero_iff.mpr h)]⟩
        have hker : ∀ y ∈ closedBallUnion (s_of i), 0 ≤ ballGreenKernel (m + 3) z y ∧
            ballGreenKernel (m + 3) z y ≤
              newtonConst (m + 3) * (8 : ℝ) ^ (m + 1) * ((r k) ^ (m + 1))⁻¹ := by
          intro y hy
          have hyn : r (k + 2) < ‖y‖ := not_le.mp fun h =>
            (closedBallUnion_subset (hs_Vk i) hy).2 (mem_closedBall_zero_iff.mpr h)
          have hdist : r (k + 3) < ‖z - y‖ := by
            have htri := norm_sub_norm_le y z; rw [norm_sub_rev] at htri
            have : r (k + 2) = 2 * r (k + 3) := by dsimp [r]; rw [pow_succ]; ring
            linarith
          have hzy : y ≠ z :=
            fun h => by subst h; rw [sub_self, norm_zero] at hdist; linarith [hr_pos (k + 3)]
          refine ⟨(ballGreenKernel_pos (n := m + 3) (by omega) (mem_ball_zero_iff.mp hzB1.1)
            (mem_ball_zero_iff.mp (closedBallUnion_subset hs_B1 hy)) hzy).le, ?_⟩
          have hle_n : ballGreenKernel (m + 3) z y ≤ newtonianKernel (m + 3) (y - z) := by
            rw [ballGreenKernel_def]; linarith [ballGreenCorrector_nonneg m z y]
          refine hle_n.trans ?_
          rw [newtonianKernel_eq_newtonConst_mul, norm_sub_rev]
          have hpow := Real.rpow_le_rpow_of_nonpos (z := 2 - ((m + 3 : ℕ) : ℝ))
            (hr_pos (k + 3)) hdist.le (by rw [hexp_eq]; exact neg_nonpos.mpr (Nat.cast_nonneg _))
          have h3 : (r (k + 3)) ^ (2 - ((m + 3 : ℕ) : ℝ)) =
            (8 : ℝ) ^ (m + 1) * ((r k) ^ (m + 1))⁻¹ := by
            rw [hexp_eq, Real.rpow_neg (hr_pos (k + 3)).le, Real.rpow_natCast,
              show r (k + 3) = (8 : ℝ)⁻¹ * r k by dsimp [r]; rw [pow_add]; ring,
              mul_pow, mul_inv, inv_pow, inv_inv]
          calc newtonConst (m + 3) * ‖z - y‖ ^ (2 - ((m + 3 : ℕ) : ℝ))
              ≤ newtonConst (m + 3) * (r (k + 3)) ^ (2 - ((m + 3 : ℕ) : ℝ)) :=
                mul_le_mul_of_nonneg_left hpow hC_N_pos.le
            _ = _ := by rw [h3]; ring
        have hbd := ((D_of i).bounds_of_ballGreenKernel_on hs_B1 hzB1 hker).2
        have hmul := mul_le_mul_of_nonneg_left (hcap_of i)
          (by positivity : (0 : ℝ) ≤ newtonConst (m + 3) * (8 : ℝ) ^ (m + 1) * ((r k) ^ (m + 1))⁻¹)
        have hcan : newtonConst (m + 3) * (8 : ℝ) ^ (m + 1) * ((r k) ^ (m + 1))⁻¹ *
            (C_capR * (r k) ^ (m + 1) * ((term k).toReal + ε * (2 : ℝ)⁻¹ ^ k)) =
            C_capR * (newtonConst (m + 3) * (8 : ℝ) ^ (m + 1)) * ((term k).toReal + ε * (2 : ℝ)⁻¹ ^
              k) := by
          have hrp : (r k) ^ (m + 1) ≠ 0 := (pow_pos (hr_pos k) _).ne'
          field_simp [hrp]
        have hM : C_capR * (newtonConst (m + 3) * (8 : ℝ) ^ (m + 1)) ≤ M₀ :=
          mul_le_mul_of_nonneg_left (le_max_left _ _) hC_capR_pos.le
        exact hbd.trans ((by linarith : _ ≤
          C_capR * (newtonConst (m + 3) * (8 : ℝ) ^ (m + 1)) * _).trans
          (mul_le_mul_of_nonneg_right hM (by positivity)))
      have hint_k : IntegrableOn (D_of i).u (ball (0 : ESp m) (r j)) volume :=
        (((D_of i).continuousOn_closedBall.mono hbj_sub).integrableOn_compact
          (isCompact_closedBall 0 (r j))).mono_set ball_subset_closedBall
      rw [setAverage_eq, smul_eq_mul, ← div_eq_inv_mul, div_le_iff₀ hvol_j_pos]
      simpa [setIntegral_const, mul_comm] using
        setIntegral_mono_on hint_k (integrableOn_const measure_ball_lt_top.ne) measurableSet_ball
          hpt
    · have hratio : r k / r j ≤ 4 := by
        have h1 : r (k + 2) ≤ r j := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        have h2 : r k = 4 * r (k + 2) := by dsimp [r]; rw [pow_add]; ring
        rw [div_le_iff₀ (hr_pos j)]; linarith
      have hst1 : C_B * (r j) ^ (2 - ((m + 3 : ℕ) : ℝ)) *
          (capV m (closedBallUnion (s_of i)) (unitBallOpen m)).toReal ≤
          C_capR * (C_B * (r k / r j) ^ (m + 1)) * ((term k).toReal + ε * (2 : ℝ)⁻¹ ^ k) := by
        rw [hrj_pow, div_pow, div_eq_mul_inv]
        linarith [mul_le_mul_of_nonneg_left (hcap_of i) (by positivity : (0 : ℝ) ≤
          C_B * ((r j) ^ (m + 1))⁻¹)]
      have hst2 : C_capR * (C_B * (r k / r j) ^ (m + 1)) ≤ M₀ :=
        mul_le_mul_of_nonneg_left
          ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hratio _) hC_B_pos.le).trans
            (le_max_right _ _)) hC_capR_pos.le
      exact (hball_avg hs_B1 (D_of i) (hr_pos j) h2rj_lt1).trans
        (hst1.trans (mul_le_mul_of_nonneg_right hst2 (by positivity)))
  have hann_sum : ∑ i ∈ Finset.range (N - K), ⨍ z in ball (0 : ESp m) (r j),
    (D_of i).u z < 1 / 16 := by
    have hsum1 : ∑ i ∈ Finset.range (N - K), ⨍ z in ball (0 : ESp m) (r j), (D_of i).u z ≤
        M₀ * (∑ i ∈ Finset.range (N - K), (term (K + i)).toReal +
          ε * ∑ i ∈ Finset.range (N - K), (2 : ℝ)⁻¹ ^ (K + i)) := by
      refine (Finset.sum_le_sum hann_avg).trans_eq ?_
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hts : ∑ i ∈ Finset.range (N - K), (term (K + i)).toReal < ε :=
      ((hsumm.comp_injective (add_right_injective K)).sum_le_tsum _ fun _ _ =>
        ENNReal.toReal_nonneg).trans_lt htail_K
    have hgs : ∑ i ∈ Finset.range (N - K), (2 : ℝ)⁻¹ ^ (K + i) ≤ 2 := by
      have hgsumm := (summable_geometric_of_lt_one (r := (2 : ℝ)⁻¹)
        (by norm_num) (by norm_num)).comp_injective (add_right_injective K)
      refine (hgsumm.sum_le_tsum _ fun _ _ => pow_nonneg (by norm_num) _).trans ?_
      calc ∑' i, (2 : ℝ)⁻¹ ^ (K + i) ≤ ∑' k : ℕ, (2 : ℝ)⁻¹ ^ k :=
            hgsumm.tsum_le_tsum_of_inj (K + ·) (add_right_injective K)
              (fun _ _ => pow_nonneg (by norm_num) _) (fun _ => le_rfl)
              (summable_geometric_of_lt_one (by norm_num) (by norm_num))
        _ = 2 := by rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
    have h3 : M₀ * (3 * ε) = 1 / 16 := by dsimp [ε]; field_simp [hM₀_pos.ne']; ring
    have hlt : ∑ i ∈ Finset.range (N - K), (term (K + i)).toReal +
        ε * ∑ i ∈ Finset.range (N - K), (2 : ℝ)⁻¹ ^ (K + i) < 3 * ε := by
      linarith [mul_le_mul_of_nonneg_left hgs hε_pos.le]
    exact hsum1.trans_lt ((mul_lt_mul_of_pos_left hlt hM₀_pos).trans_eq h3)
  linarith [havg_lower, havg_split, hstar_avg, hann_sum]

/-! ### Sufficiency of Wiener's Criterion in `ℝ^{m+3}` -/

private lemma exists_mod5_tsum_eq_top {a : ℕ → ℝ≥0∞} (h : ∑' k, a k = ⊤) :
    ∃ r : Fin 5, ∑' j : ℕ, a (5 * j + r.val) = ⊤ := by
  let e : ℕ × Fin 5 ≃ ℕ :=
    { toFun := fun p => 5 * p.1 + p.2.val
      invFun := fun k => (k / 5, ⟨k % 5, Nat.mod_lt k (by omega)⟩)
      left_inv := fun ⟨j, ⟨r, hr⟩⟩ => by ext <;> dsimp only <;> omega
      right_inv := fun k => by dsimp only; omega }
  have hsum : ∑ r : Fin 5, ∑' j : ℕ, a (5 * j + r.val) = ⊤ := by
    rw [← tsum_fintype (L := SummationFilter.unconditional _), tsum_comm]
    change ∑' (j : ℕ) (r : Fin 5), (a ∘ e) (j, r) = ⊤
    rw [← tsum_prod', Function.comp_def, e.tsum_eq a]
    exact h
  by_contra hnot; push Not at hnot
  exact (ENNReal.sum_lt_top.mpr fun r _ => (hnot r).lt_top).ne hsum

private def decayCoeff (γ : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | j + 1 => decayCoeff γ j * (1 - (1 / 4) * γ j)

private lemma decayCoeff_pos {γ : ℕ → ℝ} (hγ1 : ∀ j, γ j ≤ 1) : ∀ j, 0 < decayCoeff γ j
  | 0 => by simp [decayCoeff]
  | j + 1 => mul_pos (decayCoeff_pos hγ1 j) (by linarith [hγ1 j])

private lemma decayCoeff_le_exp {γ : ℕ → ℝ} (hγ1 : ∀ j, γ j ≤ 1) :
    ∀ n, decayCoeff γ n ≤ Real.exp (-(1 / 4) * ∑ j ∈ Finset.range n, γ j)
  | 0 => by simp [decayCoeff]
  | n + 1 => by
      simp only [decayCoeff, Finset.sum_range_succ]
      calc decayCoeff γ n * (1 - (1 / 4) * γ n)
          ≤ Real.exp (-(1 / 4) * ∑ j ∈ Finset.range n, γ j) * Real.exp (-(1 / 4) * γ n) :=
            mul_le_mul (decayCoeff_le_exp hγ1 n) (by linarith [Real.add_one_le_exp (-(1 / 4) * γ
              n)])
              (by linarith [hγ1 n]) (Real.exp_nonneg _)
        _ = Real.exp (-(1 / 4) * (∑ j ∈ Finset.range n, γ j + γ n)) := by
            rw [← Real.exp_add]; congr 1; ring

private def barrierSeq (r_rad M : ℕ → ℝ) (h : ℕ → ESp m → ℝ) : ℕ → ESp m → ℝ
  | 0, _ => 1
  | j + 1, x => @ite ℝ (x ∈ ball (0 : ESp m) (2 * r_rad j)) (Classical.propDecidable _)
      (min (barrierSeq r_rad M h j x) (M j * h j x)) (barrierSeq r_rad M h j x)

private lemma barrierSeq_antitone (r_rad M : ℕ → ℝ) (h : ℕ → ESp m → ℝ)
    {j₁ j₂ : ℕ} (h12 : j₁ ≤ j₂) (x : ESp m) :
    barrierSeq r_rad M h j₂ x ≤ barrierSeq r_rad M h j₁ x := by
  induction h12 with
  | refl => exact le_rfl
  | step _ ih =>
    refine le_trans ?_ ih
    simp only [barrierSeq]; split_ifs <;> [exact min_le_left _ _; exact le_rfl]

private lemma exists_isBarrier_of_hasWienerConditionAt
    {Ω : Set (ESp m)} (hΩ : IsOpen Ω) (h0 : (0 : ESp m) ∈ frontier Ω)
    (hW : HasWienerConditionAt (volume : Measure (ESp m)) Ω 0) :
    ∃ w : ESp m → ℝ, TauCeti.IsBarrier Ω 0 w := by
  classical
  obtain ⟨c₀, hc₀, hpot_all⟩ := exists_continuous_capacitary_potential (n := m + 3) (by omega)
    (r := 1 / 2) (R := 1) (r₁ := 1 / 4) (r₂ := 4) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  have hpot := @hpot_all 0
  let s : ℕ → ℝ := fun k => (2 : ℝ)⁻¹ * (2 : ℝ) ^ k
  have hs_pos : ∀ k, 0 < s k := fun k => by positivity
  let K' : ℕ → Set (ESp m) := fun k => (s k • ·) '' (Ωᶜ ∩ closedBall 0 ((2 : ℝ)⁻¹ ^ k))
  have hK'_cpt : ∀ k, IsCompact (K' k) := fun k =>
    ((isCompact_closedBall 0 _).of_isClosed_subset
      (hΩ.isClosed_compl.inter isClosed_closedBall) inter_subset_right).image
        (continuous_const_smul (s k))
  have hK'_sub : ∀ k, K' k ⊆ closedBall (0 : ESp m) (1 / 2) := by
    rintro k _ ⟨x, hx, rfl⟩
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (hs_pos k).le]
    have hmul : s k * (2 : ℝ)⁻¹ ^ k = 1 / 2 := by dsimp [s]; rw [mul_assoc, ← mul_pow]; norm_num
    nlinarith [mem_closedBall_zero_iff.mp hx.2, hs_pos k]
  have hchoose : ∀ k, ∃ p : (ESp m → ℝ) × ℝ, Continuous p.1 ∧ HarmonicOnNhd p.1 (K' k)ᶜ ∧
      (∀ x, 0 ≤ p.1 x ∧ p.1 x ≤ 1) ∧ c₀ * (capV m (K' k) (unitBallOpen m)).toReal ≤ p.2 ∧
      0 ≤ p.2 ∧ p.2 ≤ 1 ∧ (∀ x ∈ closedBall 0 (1 / 4), p.2 ≤ p.1 x) ∧
      (∀ x, 4 ≤ ‖x - 0‖ → p.1 x ≤ p.2 / 2) := fun k => by
    obtain ⟨u, h1, h2, h3, γ, h4, h5, h6, h7, h8⟩ := hpot (hK'_cpt k) (hK'_sub k)
    exact ⟨⟨u, γ⟩, h1, h2, h3, h4, h5, h6, h7, h8⟩
  let u := fun k => (Classical.choose (hchoose k)).1
  let γ := fun k => (Classical.choose (hchoose k)).2
  have hu := fun k => Classical.choose_spec (hchoose k)
  let v : ℕ → ESp m → ℝ := fun k x => u k (s k • x)
  have hv_harm : ∀ k, HarmonicOnNhd (v k) Ω := fun k =>
    ((TauCeti.harmonicOnNhd_comp_smul_right_iff (s k) (hs_pos k).ne').2 (hu k).2.1).mono fun x hxΩ
      h => by
      rcases h with ⟨z, hzK, hzeq⟩
      exact hzK.1 ((smul_right_injective _ (hs_pos k).ne' hzeq) ▸ hxΩ)
  have hv_lo : ∀ k, ∀ x ∈ closedBall (0 : ESp m) ((2 : ℝ)⁻¹ ^ (k + 1)), γ k ≤ v k x :=
    fun k x hx => by
    refine (hu k).2.2.2.2.2.2.1 (s k • x) ?_
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (hs_pos k).le]
    have hmul : s k * (2 : ℝ)⁻¹ ^ (k + 1) = 1 / 4 := by
      dsimp [s]; rw [pow_succ, ← mul_assoc, mul_assoc (2 : ℝ)⁻¹, ← mul_pow]; norm_num
    nlinarith [mem_closedBall_zero_iff.mp hx, hs_pos k]
  have hv_hi : ∀ k, ∀ x : ESp m, 8 * (2 : ℝ)⁻¹ ^ k ≤ ‖x‖ → v k x ≤ γ k / 2 := fun k x hx => by
    refine (hu k).2.2.2.2.2.2.2 (s k • x) ?_
    rw [sub_zero, norm_smul, Real.norm_of_nonneg (hs_pos k).le]
    have hmul : s k * (8 * (2 : ℝ)⁻¹ ^ k) = 4 := by
      dsimp [s]; have : (2 : ℝ) ^ k * (2 : ℝ)⁻¹ ^ k = 1 := by rw [← mul_pow]; norm_num
      linarith
    nlinarith [hs_pos k]
  -- Divergence of `∑' k, ENNReal.ofReal (γ k)`.
  have hγ_top : ∑' k, ENNReal.ofReal (γ k) = ⊤ := by
    set C₁ := capV m (closedBall 0 (1 / 2)) (unitBallOpen m)
    have hC₁_pos : 0 < C₁ := by
      dsimp only [C₁]; rw [unitBallOpen_eq_ball_two_mul_half m]
      exact dirichletCapacity_closedBall_pos (volume : Measure (ESp m)) 0 (by norm_num)
    have hC₁_lt : C₁ < ⊤ := by
      dsimp only [C₁]; rw [unitBallOpen_eq_ball_two_mul_half m]
      exact dirichletCapacity_closedBall_lt_top (volume : Measure (ESp m)) 0 (by norm_num)
    have hconst_ne : (ENNReal.ofReal c₀ * C₁)⁻¹ ≠ ⊤ := by
      rw [ne_eq, ENNReal.inv_eq_top]
      exact (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hc₀).ne' hC₁_pos.ne').ne'
    have hterm_le : ∀ k, capV m (Ωᶜ ∩ closedBall 0 ((2 : ℝ)⁻¹ ^ k)) ⟨ball 0 (2 * (2 : ℝ)⁻¹ ^ k),
      isOpen_ball⟩ /
        capV m (closedBall 0 ((2 : ℝ)⁻¹ ^ k)) ⟨ball 0 (2 * (2 : ℝ)⁻¹ ^ k), isOpen_ball⟩ ≤
        (ENNReal.ofReal c₀ * C₁)⁻¹ * ENNReal.ofReal (γ k) := fun k => by
      rw [wienerSeries_term_eq_unitBall Ω k]
      have hcap_lt : capV m (K' k) (unitBallOpen m) < ⊤ :=
        (dirichletCapacity_mono_left volume (hK'_sub k) _).trans_lt hC₁_lt
      have hcap_le : ENNReal.ofReal c₀ * capV m (K' k) (unitBallOpen m) ≤ ENNReal.ofReal (γ k) := by
        rw [← ENNReal.ofReal_toReal hcap_lt.ne, ← ENNReal.ofReal_mul hc₀.le]
        exact ENNReal.ofReal_le_ofReal (hu k).2.2.2.1
      rw [ENNReal.div_eq_inv_mul, ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.mpr hc₀).ne')
        (Or.inl ENNReal.ofReal_ne_top)]
      calc C₁⁻¹ * capV m (K' k) (unitBallOpen m)
          = C₁⁻¹ * ((ENNReal.ofReal c₀)⁻¹ * (ENNReal.ofReal c₀ * capV m (K' k) (unitBallOpen m)))
            := by
            rw [← mul_assoc (ENNReal.ofReal c₀)⁻¹,
              ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hc₀).ne' ENNReal.ofReal_ne_top,
                one_mul]
        _ ≤ C₁⁻¹ * ((ENNReal.ofReal c₀)⁻¹ * ENNReal.ofReal (γ k)) := by gcongr
        _ = _ := by ring
    have hle_top : (⊤ : ℝ≥0∞) ≤ (ENNReal.ofReal c₀ * C₁)⁻¹ * ∑' k, ENNReal.ofReal (γ k) := by
      rw [← (hW : wienerSeries (volume : Measure (ESp m)) Ω 0 = ⊤), wienerSeries_def,
        ← ENNReal.tsum_mul_left]
      exact tsum_le_tsum hterm_le
    by_contra hne
    exact (hle_top.trans_lt (ENNReal.mul_lt_top hconst_ne.lt_top (lt_top_iff_ne_top.mpr hne))).false
  obtain ⟨r, hr_top⟩ := exists_mod5_tsum_eq_top hγ_top
  let kseq : ℕ → ℕ := fun j => 5 * j + r.val
  let γ' : ℕ → ℝ := fun j => γ (kseq j)
  let r_rad : ℕ → ℝ := fun j => 8 * (2 : ℝ)⁻¹ ^ (kseq j)
  let ρ_rad : ℕ → ℝ := fun j => (2 : ℝ)⁻¹ ^ (kseq j + 1)
  have hr_pos : ∀ j, 0 < r_rad j := fun j => by positivity
  have htwo_r_eq_ρ : ∀ j, 2 * r_rad (j + 1) = ρ_rad j := fun j => by
    dsimp [r_rad, ρ_rad, kseq]; rw [show 5 * (j + 1) + r.val = (5 * j + r.val) + 5 by omega,
      pow_add, pow_succ]; ring
  have hr_anti : ∀ j, r_rad (j + 1) ≤ r_rad j := fun j => by
    dsimp [r_rad, kseq]; rw [show 5 * (j + 1) + r.val = (5 * j + r.val) + 5 by omega, pow_add]
    nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹) (5 * j + r.val)]
  have hr_tendsto : Tendsto r_rad atTop (𝓝 0) := by
    have h1 := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹ ^ 5)
      (by positivity) (by norm_num)).const_mul (8 * (2 : ℝ)⁻¹ ^ r.val)
    rw [mul_zero] at h1
    exact h1.congr fun j => by dsimp [r_rad, kseq]; rw [pow_add, pow_mul]; ring
  let M : ℕ → ℝ := decayCoeff γ'
  have hγ'0 : ∀ j, 0 ≤ γ' j := fun j => (hu (kseq j)).2.2.2.2.1
  have hγ'1 : ∀ j, γ' j ≤ 1 := fun j => (hu (kseq j)).2.2.2.2.2.1
  have hM_pos : ∀ j, 0 < M j := decayCoeff_pos hγ'1
  have hM_anti : ∀ j, M (j + 1) ≤ M j := fun j => by
    simp only [M, decayCoeff]; nlinarith [hM_pos j, hγ'0 j]
  have hM_zero : Tendsto M atTop (𝓝 0) := by
    have hsum : Tendsto (fun n => ∑ j ∈ Finset.range n, γ' j) atTop atTop := by
      rw [tendsto_atTop_atTop]; intro B
      have hlt : ENNReal.ofReal (max B 0) < ∑' j, ENNReal.ofReal (γ' j) :=
        hr_top.symm ▸ ENNReal.ofReal_lt_top
      rw [ENNReal.tsum_eq_iSup_nat] at hlt
      obtain ⟨N, hN⟩ := lt_iSup_iff.mp hlt
      rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => hγ'0 j] at hN
      refine ⟨N, fun n hn => (le_max_left B 0).trans ((le_of_not_gt fun h =>
        (ENNReal.ofReal_le_ofReal h.le).not_gt hN).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hn) fun j _ _ => hγ'0 j))⟩
    have hatBot : Tendsto (fun n => -(1 / 4 : ℝ) * ∑ j ∈ Finset.range n, γ' j) atTop atBot :=
      (tendsto_neg_atTop_atBot.comp
        (Tendsto.const_mul_atTop (r := (1 / 4 : ℝ)) (by norm_num) hsum)).congr fun _ => by
          dsimp; ring
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (Real.tendsto_exp_atBot.comp hatBot) (fun j => (hM_pos j).le) (decayCoeff_le_exp hγ'1)
  let h : ℕ → ESp m → ℝ := fun j x => 1 + (1 / 4) * γ' j - (1 / 2) * v (kseq j) x
  have hh_cont : ∀ j, Continuous (h j) := fun j =>
    continuous_const.sub (continuous_const.mul ((hu (kseq j)).1.comp (continuous_const_smul _)))
  have hh_harm : ∀ j, HarmonicOnNhd (h j) Ω := fun j =>
    (harmonicOnNhd_const _).sub (HarmonicOnNhd.const_smul (c := (1 / 2 : ℝ)) (hv_harm (kseq j)))
  have hh_ge_one : ∀ j x, r_rad j ≤ ‖x‖ → 1 ≤ h j x := fun j x hx => by
    dsimp [h]; linarith [hv_hi (kseq j) x hx]
  let W_seq := barrierSeq r_rad M h
  have hW_ind : ∀ j, (∀ x ∈ closedBall (0 : ESp m) (2 * r_rad j), W_seq j x ≤ M j) ∧
      (∀ x,
        (1 / 2) * M j ≤ W_seq j x) ∧ Continuous (W_seq j) ∧ TauCeti.SubharmonicOn (-W_seq j) Ω := by
    intro j; induction j with
    | zero =>
      exact ⟨fun _ _ => le_rfl, fun _ => by dsimp [W_seq, barrierSeq, M, decayCoeff]; norm_num,
        continuous_const, (harmonicOnNhd_const (-1 : ℝ)).subharmonicOn⟩
    | succ j ih =>
      rcases ih with ⟨ih_le, ih_lo, ih_cont, ih_sub⟩
      have h_out : ∀ x : ESp m, r_rad j ≤ ‖x‖ → W_seq (j + 1) x = W_seq j x := fun x hx => by
        dsimp [W_seq, barrierSeq]; split_ifs with hm
        · exact min_eq_left ((ih_le x (ball_subset_closedBall hm)).trans
            (by nlinarith [hh_ge_one j x hx, hM_pos j]))
        · rfl
      have hcover : ∀ x : ESp m, x ∈ ball 0 (2 * r_rad j) ∨ x ∈ (closedBall 0 (r_rad j))ᶜ :=
        fun x => by
        by_cases hm : x ∈ ball 0 (2 * r_rad j)
        · exact Or.inl hm
        · exact Or.inr fun hc =>
          hm (mem_ball_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp hc, hr_pos j]))
      have h_near : EqOn (W_seq (j + 1)) (fun x =>
        min (W_seq j x) (M j * h j x)) (ball 0 (2 * r_rad j)) :=
        fun x hx => by dsimp [W_seq, barrierSeq]; simp [hx]
      have h_far : EqOn (W_seq (j + 1)) (W_seq j) (closedBall 0 (r_rad j))ᶜ := fun x hx =>
        h_out x (not_le.mp (mem_closedBall_zero_iff.not.mp hx)).le
      refine ⟨fun x hx => ?_, fun x => ?_, ?_, ?_⟩
      · have hx_ρ : x ∈ closedBall (0 : ESp m) (ρ_rad j) := htwo_r_eq_ρ j ▸ hx
        have hx_b : x ∈ ball (0 : ESp m) (2 * r_rad j) := mem_ball_zero_iff.mpr
          ((mem_closedBall_zero_iff.mp hx_ρ).trans_lt (by
            dsimp [ρ_rad,
              r_rad]; rw [pow_succ]; linarith [pow_pos (by norm_num : (0 : ℝ) <
              (2 : ℝ)⁻¹) (kseq j)]))
        rw [h_near hx_b]
        exact (min_le_right _ _).trans (mul_le_mul_of_nonneg_left
          (by dsimp [h]; linarith [hv_lo (kseq j) x hx_ρ]) (hM_pos j).le)
      · have hMs : (1 / 2) * M (j + 1) ≤ (1 / 2) * M j := by linarith [hM_anti j]
        dsimp [W_seq, barrierSeq]; split_ifs
        · exact le_min (hMs.trans (ih_lo x)) (hMs.trans (by
            have : (1 / 2 : ℝ) ≤ h j x :=
              by dsimp [h]; linarith [hγ'0 j, ((hu (kseq j)).2.2.1 (s (kseq j) • x)).2]
            nlinarith [hM_pos j]))
        · exact hMs.trans (ih_lo x)
      · rw [continuous_iff_continuousAt]; intro x
        rcases hcover x with hx | hx
        · exact (ih_cont.min (continuous_const.mul (hh_cont j))).continuousAt.congr
            (Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hx) fun y hy => (h_near hy).symm)
        · exact ih_cont.continuousAt.congr
            (Filter.eventuallyEq_of_mem (isClosed_closedBall.isOpen_compl.mem_nhds hx) fun y hy =>
              (h_far hy).symm)
      · refine TauCeti.subharmonicOn_of_locally_subharmonicOn fun x _ => ?_
        rcases hcover x with hx | hx
        · refine ⟨ball 0 (2 * r_rad j), isOpen_ball, hx,
            ((ih_sub.mono inter_subset_left).sup
              ((HarmonicOnNhd.const_smul (c :=
                M j) (hh_harm j)).neg.mono inter_subset_left).subharmonicOn
              (hΩ.inter isOpen_ball)).congr (hΩ.inter isOpen_ball) fun y hy => ?_⟩
          simp [h_near hy.2, max_neg_neg]
        · exact ⟨(closedBall 0 (r_rad j))ᶜ, isClosed_closedBall.isOpen_compl, hx,
            (ih_sub.mono inter_subset_left).congr (hΩ.inter isClosed_closedBall.isOpen_compl)
              fun y hy => by simp [h_far hy.2]⟩
  have hW_stab : ∀ {j₁ j₂ : ℕ}, j₁ ≤ j₂ → ∀ x : ESp m, r_rad j₁ < ‖x‖ → W_seq j₂ x = W_seq j₁ x :=
    by
    intro j₁ j₂ h12 x hx; induction h12 with
    | refl => rfl
    | @step k hk ih =>
      have hrk : r_rad k ≤ r_rad j₁ := by
        clear ih; induction hk with | refl => exact le_rfl | step _ ih' =>
          exact (hr_anti _).trans ih'
      refine Eq.trans ?_ ih
      dsimp [W_seq, barrierSeq]; split_ifs with hm
      · exact min_eq_left (((hW_ind k).1 x (ball_subset_closedBall hm)).trans
          (by nlinarith [hh_ge_one k x (hrk.trans hx.le), hM_pos k]))
      · rfl
  have hex_j : ∀ {x : ESp m}, x ≠ 0 → ∃ j : ℕ, r_rad j < ‖x‖ := fun hx =>
    (Filter.eventually_atTop.mp (hr_tendsto.eventually (gt_mem_nhds (norm_pos_iff.mpr hx)))).imp
      fun j hj => hj j le_rfl
  let W : ESp m → ℝ := fun x => if hx : x = 0 then 0 else W_seq (Classical.choose (hex_j hx)) x
  have hW_eq : ∀ j, EqOn W (W_seq j) (closedBall (0 : ESp m) (r_rad j))ᶜ := fun j x hx => by
    have hlt : r_rad j < ‖x‖ := not_le.mp (mem_closedBall_zero_iff.not.mp hx)
    have hx0 : x ≠ 0 := fun h0 => by subst h0; simp at hlt; linarith [hr_pos j]
    simp only [W, hx0, ↓reduceDIte]
    exact (hW_stab (le_max_right j _) x (Classical.choose_spec (hex_j hx0))).symm.trans
      (hW_stab (le_max_left j _) x hlt)
  have hW_pos : ∀ x : ESp m, x ≠ 0 → 0 < W x := fun x hx => by
    obtain ⟨j, hj⟩ := hex_j hx
    rw [hW_eq j (by simpa [mem_closedBall_zero_iff] using hj)]
    linarith [(hW_ind j).2.1 x, hM_pos j]
  have hW_cont : Continuous W := continuous_iff_continuousAt.mpr fun x => by
    by_cases hx0 : x = 0
    · subst hx0; rw [Metric.continuousAt_iff]; intro ε hε
      obtain ⟨J, hJ⟩ := Filter.eventually_atTop.mp (hM_zero.eventually (gt_mem_nhds hε))
      refine ⟨2 * r_rad J, by linarith [hr_pos J], fun y hy => ?_⟩
      have hWnn : 0 ≤ W y := if h : y = 0 then by simp [W, h] else (hW_pos y h).le
      have hWle : W y ≤ M J := by
        refine le_trans ?_ ((hW_ind J).1 y (mem_closedBall_zero_iff.mpr (dist_zero_right y ▸
          hy).le))
        by_cases hy0 : y = 0
        · subst hy0; simp [W]; linarith [(hW_ind J).2.1 0, hM_pos J]
        · simp only [W, hy0, ↓reduceDIte]
          rw [← hW_stab (le_max_right J _) y (Classical.choose_spec (hex_j hy0))]
          exact barrierSeq_antitone r_rad M h (le_max_left J _) y
      simpa [W, Real.dist_eq, abs_of_nonneg hWnn] using hWle.trans_lt (hJ J le_rfl)
    · obtain ⟨j, hj⟩ := hex_j hx0
      have hxmem : x ∈ (closedBall (0 : ESp m) (r_rad j))ᶜ := by
        simpa [mem_closedBall_zero_iff] using hj
      exact (hW_ind j).2.2.1.continuousAt.congr
        (Filter.eventuallyEq_of_mem (isClosed_closedBall.isOpen_compl.mem_nhds hxmem) fun y hy =>
          (hW_eq j hy).symm)
  have hW_sub : TauCeti.SubharmonicOn (-W) Ω :=
    TauCeti.subharmonicOn_of_locally_subharmonicOn fun x hxΩ => by
      obtain ⟨j, hj⟩ := hex_j (fun h => h0.2 (hΩ.interior_eq.symm ▸ h ▸ hxΩ))
      have hxmem : x ∈ (closedBall (0 : ESp m) (r_rad j))ᶜ := by
        simpa [mem_closedBall_zero_iff] using hj
      exact ⟨(closedBall 0 (r_rad j))ᶜ, isClosed_closedBall.isOpen_compl, hxmem,
        ((hW_ind j).2.2.2.mono inter_subset_left).congr (hΩ.inter isClosed_closedBall.isOpen_compl)
          fun y hy => by simp [hW_eq j hy.2]⟩
  exact ⟨W, hW_sub, hW_cont.continuousOn, by simp [W], fun x _ hx0 => hW_pos x hx0⟩

/-- **Wiener's Capacity Criterion (1924)** (pure proof under standard Lean axioms): in any
finite-dimensional real inner
product space `E` of dimension at least `3` with an additive Haar measure `mu`, a boundary point
`x₀ ∈ frontier Ω` of a bounded open set `Ω ⊆ E` admits a Laplacian Perron barrier if and only if
Wiener's dyadic `2`-capacity series diverges at `x₀`. -/
theorem wiener_criterion_iff_proved
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (mu : Measure E) [mu.IsAddHaarMeasure]
    (hdim : 3 ≤ Module.finrank ℝ E)
    {Ω : Set E} (hΩ : IsOpen Ω) (_hb : Bornology.IsBounded Ω)
    {x₀ : E} (hx₀ : x₀ ∈ frontier Ω) :
    (∃ w : E → ℝ, TauCeti.IsBarrier Ω x₀ w) ↔
      MeasureTheory.HasWienerConditionAt mu Ω x₀ := by
  let m : ℕ := Module.finrank ℝ E - 3
  let e : E ≃ₗᵢ[ℝ] ESp m :=
    (stdOrthonormalBasis ℝ E).equiv (EuclideanSpace.basisFun (Fin (m + 3)) ℝ) (finCongr (by omega))
  let T : E ≃ₜ ESp m := (Homeomorph.subRight x₀).trans e.toHomeomorph
  let Ω' : Set (ESp m) := (fun x => e (x - x₀)) '' Ω
  have hΩ' : IsOpen Ω' := T.isOpenMap Ω hΩ
  have h0_fr' : (0 : ESp m) ∈ frontier Ω' := by
    have hTx₀ : T x₀ = 0 := by simp [T]
    rw [← hTx₀, show Ω' = T '' Ω from rfl, ← T.image_frontier]
    exact mem_image_of_mem T hx₀
  rw [exists_isBarrier_iff_linearIsometryEquiv_sub e Ω x₀,
    hasWienerConditionAt_iff_linearIsometryEquiv_sub mu (volume : Measure (ESp m)) e Ω x₀]
  let V : Set (ESp m) := ball 0 (1 / 4)
  have hV : V ∈ 𝓝 (0 : ESp m) := isOpen_ball.mem_nhds (mem_ball_self (by norm_num))
  let Ω₁ : Set (ESp m) := Ω' ∩ V
  have hΩ₁ : IsOpen Ω₁ := hΩ'.inter isOpen_ball
  have hinter : Ω' ∩ V = Ω₁ ∩ V := by simp [Ω₁]
  have h0_fr₁ : (0 : ESp m) ∈ frontier Ω₁ :=
    ⟨by have h : (0 : ESp m) ∈ closure (V ∩ Ω') :=
          isOpen_ball.inter_closure ⟨mem_ball_self (by norm_num), h0_fr'.1⟩
        rwa [inter_comm] at h,
      fun h => h0_fr'.2 (hΩ'.interior_eq.symm ▸ (interior_subset h).1)⟩
  rw [TauCeti.exists_isBarrier_iff_of_inter_eq hΩ' hΩ₁ hV hinter,
    hasWienerConditionAt_iff_of_inter_eq (volume : Measure (ESp m)) hV hinter]
  exact ⟨fun hbar => by_contra fun hnotW =>
      not_exists_isBarrier_of_not_hasWienerConditionAt hΩ₁ inter_subset_right hnotW hbar,
    exists_isBarrier_of_hasWienerConditionAt hΩ₁ h0_fr₁⟩

end WienerProof

end TauCeti.Wiener

end
