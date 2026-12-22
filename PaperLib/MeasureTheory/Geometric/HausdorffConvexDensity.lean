/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Hausdorff

import Mathlib.MeasureTheory.Covering.Vitali

/-!
# Upper Set and Closed-Interval Densities for Hausdorff Measure

This module develops the classical upper set (convex) density theorem for Hausdorff measure
(Falconer, *The Geometry of Fractal Sets*, Theorem 2.3; Mattila, *Geometry of Sets and Measures in
Euclidean Spaces*, Remark 6.4(3); Federer, *Geometric Measure Theory*, 2.10.19), all under standard
Lean axioms.

On any Borel metric space $X$, for a Borel measure $\mu$, an exponent $t \in \mathbb{R}$, a
background set $S \subseteq X$, and a point $x \in X$, the upper $t$-dimensional set density
$\overline{D}^t(\mu, S, x)$ is defined as the $\limsup_{r \to 0^+}$ of $\mu(U) / |U|^t$ over
subsets $U \subseteq S$ containing $x$ with $0 < |U| \le r$. For any $t \ge 0$ and any set
$E \subseteq X$ of finite $t$-dimensional Hausdorff measure ($\mathcal{H}^t(E) < \infty$), we prove
via the Vitali covering lemma that $\overline{D}^t(\mathcal{H}^t|_E, S, x) \le 1$ for
$\mathcal{H}^t|_E$-almost every $x$. On $\mathbb{R}$, specializing to closed subintervals
$[a, b] \subseteq [a_0, b_0]$ yields the upper closed-interval density
$\overline{D}^t_{\mathrm{Icc}}(\mu, I, x)$; for any $t \ge 0$, $a_0 < b_0$, and
$E \subseteq [a_0, b_0]$ with $\mathcal{H}^t(E) < \infty$, the matching lower bound
$\overline{D}^t_{\mathrm{Icc}}(\mathcal{H}^t|_E, [a_0, b_0], x) \ge 1$ holds
$\mathcal{H}^t|_E$-almost everywhere, whence
$\overline{D}^t_{\mathrm{Icc}}(\mathcal{H}^t|_E, [a_0, b_0], x) = 1$ for
$\mathcal{H}^t|_E$-almost every $x$.

## Main definitions

- `MeasureTheory.Measure.upperSetDensity`: upper $t$-dimensional set density
  $\overline{D}^t(\mu, S, x)$ relative to subsets $U \subseteq S$.
- `MeasureTheory.Measure.upperClosedIntervalDensity`: upper $t$-dimensional closed-interval
  density $\overline{D}^t_{\mathrm{Icc}}(\mu, I, x)$ on $\mathbb{R}$ relative to nondegenerate
  closed subintervals $[a, b] \subseteq I$.

## Main results

- `MeasureTheory.Measure.upperSetDensity_def`,
  `MeasureTheory.Measure.upperSetDensity_eq_iInf`,
  `MeasureTheory.Measure.upperSetDensity_smul`: basic API for `upperSetDensity`.
- `MeasureTheory.Measure.ae_upperSetDensity_restrict_hausdorffMeasure_le_one`: upper set density
  bound $\overline{D}^t(\mathcal{H}^t|_E, S, x) \le 1$ for $\mathcal{H}^t|_E$-a.e. $x$.
- `MeasureTheory.Measure.upperClosedIntervalDensity_def`,
  `MeasureTheory.Measure.upperClosedIntervalDensity_eq_iInf`,
  `MeasureTheory.Measure.upperClosedIntervalDensity_le_upperSetDensity`,
  `MeasureTheory.Measure.upperClosedIntervalDensity_smul`: basic API for
  `upperClosedIntervalDensity`.
- `MeasureTheory.Measure.ae_one_le_upperClosedIntervalDensity_restrict_hausdorffMeasure`,
  `MeasureTheory.Measure.ae_upperClosedIntervalDensity_restrict_hausdorffMeasure_eq_one`:
  a.e. lower bound $\ge 1$ and exact a.e. equality $= 1$ on closed intervals
  $[a_0, b_0] \subseteq \mathbb{R}$.
- `MeasureTheory.Measure.upperClosedIntervalDensity_hausdorffMeasure_one_Icc_zero_one`:
  non-vacuity witness on $[0, 1]$ with $t = 1$.
- `MeasureTheory.Measure.not_ae_upperClosedIntervalDensity_le_one_of_infinite_measure`:
  sharpness witness showing $\mathcal{H}^t(E) < \infty$ cannot be dropped.

## References

- K. J. Falconer, *The Geometry of Fractal Sets*, Cambridge Tracts in Mathematics 85, Cambridge
  University Press, 1985, Theorem 2.3. DOI: `10.1017/cbo9780511623738`.
- P. Mattila, *Geometry of Sets and Measures in Euclidean Spaces*, Cambridge Studies in Advanced
  Mathematics 44, Cambridge University Press, 1995, Remark 6.4(3).
  DOI: `10.1017/CBO9780511623813`, ISBN `0-521-46576-1`.
- H. Federer, *Geometric Measure Theory*, Classics in Mathematics, Springer, 1996, 2.10.19.
  DOI: `10.1007/978-3-642-62010-2`.
* Daniel Ingebretson, *The Hausdorff and packing measure of some digital expansions*,
  arXiv:2204.04725 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter Metric Set
open scoped ENNReal MeasureTheory NNReal Topology

namespace MeasureTheory.Measure

section Auxiliary

private lemma limsup_nhdsGT_zero_eq_iInf {f : ℝ → ℝ≥0∞} (hf : Monotone f) :
    limsup f (𝓝[>] 0) = ⨅ (r : ℝ) (_ : 0 < r), f r := by
  refine le_antisymm (le_iInf₂ fun r hr ↦ limsup_le_of_le (by isBoundedDefault) ?_)
    (le_limsup_of_frequently_le
      (eventually_nhdsWithin_of_forall fun r hr ↦
        iInf₂_le (f := fun r (_ : 0 < r) ↦ f r) r hr).frequently (by isBoundedDefault))
  filter_upwards [Ioo_mem_nhdsGT hr] with s hs
  exact hf hs.2.le

private lemma restrict_eq_restrict_inter_of_subset {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {E F : Set X} (hEF : E ⊆ F) (hE : μ E ≠ ⊤) :
    μ.restrict E = μ.restrict (toMeasurable μ E ∩ F) := by
  refine le_antisymm (Measure.restrict_mono (subset_inter (subset_toMeasurable μ E) hEF) le_rfl) ?_
  calc μ.restrict (toMeasurable μ E ∩ F)
      ≤ μ.restrict (toMeasurable μ E) := Measure.restrict_mono inter_subset_left le_rfl
    _ = μ.restrict E := Measure.restrict_toMeasurable hE

private lemma ediam_eq_ofReal_diam_of_diam_pos {X : Type*} [PseudoMetricSpace X] {U : Set X}
    (hU : 0 < Metric.diam U) :
    Metric.ediam U = ENNReal.ofReal (Metric.diam U) := by
  have hne : Metric.ediam U ≠ ⊤ := fun htop ↦ by
    rw [Metric.diam, htop, ENNReal.toReal_top] at hU
    exact lt_irrefl 0 hU
  rw [Metric.diam, ENNReal.ofReal_toReal hne]

private lemma isBounded_of_diam_pos {X : Type*} [PseudoMetricSpace X] {U : Set X}
    (hU : 0 < Metric.diam U) : Bornology.IsBounded U := by
  rw [Metric.isBounded_iff_ediam_ne_top, ediam_eq_ofReal_diam_of_diam_pos hU]
  exact ENNReal.ofReal_ne_top

private lemma ediam_closedBall_le_two_mul {X : Type*} [PseudoMetricSpace X] (x : X) {r : ℝ} :
    Metric.ediam (closedBall x r) ≤ 2 * ENNReal.ofReal r :=
  Metric.ediam_le fun y hy z hz ↦ by
    calc edist y z ≤ edist y x + edist x z := edist_triangle y x z
      _ ≤ ENNReal.ofReal r + ENNReal.ofReal r := by
          rw [edist_dist, edist_dist, dist_comm x z]
          exact add_le_add (ENNReal.ofReal_le_ofReal (mem_closedBall.mp hy))
            (ENNReal.ofReal_le_ofReal (mem_closedBall.mp hz))
      _ = 2 * ENNReal.ofReal r := (two_mul _).symm

end Auxiliary

section UpperSetDensity

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- The upper $t$-dimensional set density $\overline{D}^t(\mu, S, x)$ of a measure $\mu$ at
$x \in X$ relative to subsets of $S$. -/
@[expose] noncomputable def upperSetDensity (μ : Measure X) (t : ℝ) (S : Set X) (x : X) :
    ℝ≥0∞ :=
  limsup (fun r : ℝ ↦
    ⨆ (U : Set X) (_ : U ⊆ S ∧ x ∈ U ∧ 0 < Metric.diam U ∧ Metric.diam U ≤ r),
      μ U / ENNReal.ofReal (Metric.diam U) ^ t) (𝓝[>] 0)

/-- Definitional unfolding of `MeasureTheory.Measure.upperSetDensity`. -/
lemma upperSetDensity_def (μ : Measure X) (t : ℝ) (S : Set X) (x : X) :
    upperSetDensity μ t S x =
      limsup (fun r : ℝ ↦
        ⨆ (U : Set X) (_ : U ⊆ S ∧ x ∈ U ∧ 0 < Metric.diam U ∧ Metric.diam U ≤ r),
          μ U / ENNReal.ofReal (Metric.diam U) ^ t) (𝓝[>] 0) :=
  rfl

/-- Infimum characterization of `upperSetDensity`. -/
theorem upperSetDensity_eq_iInf (μ : Measure X) (t : ℝ) (S : Set X) (x : X) :
    upperSetDensity μ t S x =
      ⨅ (r : ℝ) (_ : 0 < r),
        ⨆ (U : Set X) (_ : U ⊆ S ∧ x ∈ U ∧ 0 < Metric.diam U ∧ Metric.diam U ≤ r),
          μ U / ENNReal.ofReal (Metric.diam U) ^ t := by
  rw [upperSetDensity_def]
  refine limsup_nhdsGT_zero_eq_iInf fun r₁ r₂ h₁₂ ↦ iSup_mono fun U ↦ iSup_le fun hU ↦ ?_
  exact le_iSup_of_le ⟨hU.1, hU.2.1, hU.2.2.1, hU.2.2.2.trans h₁₂⟩ le_rfl

/-- Scaling of `upperSetDensity` under multiplication of the measure by a finite constant. -/
theorem upperSetDensity_smul (μ : Measure X) {c : ℝ≥0∞} (hc : c ≠ ⊤) (t : ℝ) (S : Set X)
    (x : X) :
    upperSetDensity (c • μ) t S x = c * upperSetDensity μ t S x := by
  have : Nonempty {r : ℝ // 0 < r} := ⟨⟨1, zero_lt_one⟩⟩
  rw [upperSetDensity_eq_iInf, upperSetDensity_eq_iInf, iInf_subtype', iInf_subtype',
    ENNReal.mul_iInf (fun htop ↦ absurd htop hc)]
  refine iInf_congr fun _ ↦ ?_
  simp only [ENNReal.mul_iSup, smul_apply, smul_eq_mul, mul_div_assoc]

end UpperSetDensity

section UpperSetDensityBound

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

private lemma hausdorffMeasure_eq_iSup_pre (t : ℝ) (E : Set X) :
    μH[t] E = ⨆ (r : ℝ≥0∞) (_ : 0 < r),
      OuterMeasure.mkMetric'.pre (fun s : Set X ↦ Metric.ediam s ^ t) r E := by
  change (Measure.mkMetric (fun r : ℝ≥0∞ ↦ r ^ t)) E = _
  rw [← OuterMeasure.coe_mkMetric, OuterMeasure.mkMetric, OuterMeasure.mkMetric']
  simp only [OuterMeasure.iSup_apply]

private lemma exists_closed_witness_of_lt_upperSetDensity {t : ℝ} (ht : 0 ≤ t)
    {E S : Set X} {x : X} {ε : ℝ≥0∞} {δ₀ : ℝ} (hδ₀_pos : 0 < δ₀)
    (hx : 1 + ε < upperSetDensity (μH[t].restrict E) t S x) :
    ∃ V : Set X, x ∈ V ∧ IsClosed V ∧ 0 < Metric.diam V ∧ Metric.diam V ≤ δ₀ / 10 ∧
      (1 + ε) * ENNReal.ofReal (Metric.diam V) ^ t ≤ μH[t] (E ∩ V) := by
  rw [upperSetDensity_eq_iInf] at hx
  obtain ⟨U, hU⟩ := lt_iSup_iff.mp (lt_of_lt_of_le hx (iInf₂_le (δ₀ / 10) (by positivity)))
  obtain ⟨⟨_, hxU, hdiam_pos, hdiam_le⟩, hratio⟩ := lt_iSup_iff.mp hU
  refine ⟨closure U, subset_closure hxU, isClosed_closure,
    (Metric.diam_closure U).symm ▸ hdiam_pos, (Metric.diam_closure U).symm ▸ hdiam_le, ?_⟩
  have hd_pos : 0 < ENNReal.ofReal (Metric.diam U) ^ t :=
    ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr hdiam_pos) ENNReal.ofReal_ne_top
  have hd_top : ENNReal.ofReal (Metric.diam U) ^ t ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg ht ENNReal.ofReal_ne_top
  rw [Metric.diam_closure]
  calc (1 + ε) * ENNReal.ofReal (Metric.diam U) ^ t
      ≤ (μH[t].restrict E) U :=
        (ENNReal.le_div_iff_mul_le (Or.inl hd_pos.ne') (Or.inl hd_top)).mp hratio.le
    _ ≤ (μH[t].restrict E) (closure U) := measure_mono subset_closure
    _ = μH[t] (E ∩ closure U) := by
          rw [Measure.restrict_apply isClosed_closure.measurableSet, inter_comm]

private lemma pre_hausdorffMeasure_highSetDensity_le {t : ℝ} (ht : 0 ≤ t) {E S : Set X}
    (hE : μH[t] E ≠ ⊤) {ε : ℝ≥0∞} {δ η : ℝ≥0∞} (hδ : 0 < δ) (hη0 : 0 < η) :
    let H := OuterMeasure.mkMetric'.pre (fun s : Set X ↦ Metric.ediam s ^ t)
    ε * H δ {x ∈ E | 1 + ε < upperSetDensity (μH[t].restrict E) t S x} ≤
      (10 : ℝ≥0∞) ^ t * η := by
  intro H
  set A := {x ∈ E | 1 + ε < upperSetDensity (μH[t].restrict E) t S x}
  have hH_le : ∀ {r : ℝ≥0∞}, 0 < r → ∀ F : Set X, H r F ≤ μH[t] F := fun {r} hr F ↦ by
    rw [hausdorffMeasure_eq_iSup_pre]
    exact le_iSup₂ (f := fun r (_ : 0 < r) ↦ H r F) r hr
  -- Step 1: Pick a finite scale `r₀ ≤ min δ 1` where `H r₀ E` approximates `μH[t] E` within `η`.
  have hex_r₁ : ∃ r₁ : ℝ≥0∞, 0 < r₁ ∧ μH[t] E ≤ H r₁ E + η := by
    by_cases hle : μH[t] E ≤ η
    · exact ⟨1, zero_lt_one, hle.trans le_add_self⟩
    · have hlt : μH[t] E - η < μH[t] E :=
        ENNReal.sub_lt_self hE (pos_of_gt (lt_of_not_ge hle)).ne' hη0.ne'
      rw [hausdorffMeasure_eq_iSup_pre] at hlt
      obtain ⟨r₁, hr₁⟩ := lt_iSup_iff.mp hlt
      obtain ⟨hr₁_pos, hr₁_lt⟩ := lt_iSup_iff.mp hr₁
      exact ⟨r₁, hr₁_pos, by
        rw [hausdorffMeasure_eq_iSup_pre]; exact tsub_le_iff_right.mp hr₁_lt.le⟩
  obtain ⟨r₁, hr₁_pos, hr₁_le⟩ := hex_r₁
  set r₀ : ℝ≥0∞ := min (min δ r₁) 1
  have hr₀_pos : 0 < r₀ := lt_min (lt_min hδ hr₁_pos) zero_lt_one
  have hr₀_top : r₀ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  have hr₀_δ : r₀ ≤ δ := (min_le_left _ _).trans (min_le_left _ _)
  have hr₀_r₁ : r₀ ≤ r₁ := (min_le_left _ _).trans (min_le_right _ _)
  have hE_r₀ : μH[t] E ≤ H r₀ E + η :=
    hr₁_le.trans (add_le_add (OuterMeasure.mkMetric'.mono_pre _ hr₀_r₁ E) le_rfl)
  set δ₀ : ℝ := r₀.toReal
  have hδ₀_pos : 0 < δ₀ := ENNReal.toReal_pos hr₀_pos.ne' hr₀_top
  have hr₀_eq : ENNReal.ofReal δ₀ = r₀ := ENNReal.ofReal_toReal hr₀_top
  -- Step 2: Apply Vitali covering to witnessing closed sets `V` with `diam V ≤ δ₀ / 10`.
  set T : Set (X × Set X) :=
    {p | p.1 ∈ A ∧ p.1 ∈ p.2 ∧ IsClosed p.2 ∧ 0 < Metric.diam p.2 ∧
      Metric.diam p.2 ≤ δ₀ / 10 ∧
      (1 + ε) * ENNReal.ofReal (Metric.diam p.2) ^ t ≤ μH[t] (E ∩ p.2)}
  have hA_T : ∀ x ∈ A, ∃ V : Set X, (x, V) ∈ T := fun x hx ↦
    let ⟨V, hxV, hVc, hdp, hdl, hmeas⟩ :=
      exists_closed_witness_of_lt_upperSetDensity ht hδ₀_pos hx.2
    ⟨V, hx, hxV, hVc, hdp, hdl, hmeas⟩
  obtain ⟨J, hJT, hJ_disj_ball, hJ_cov⟩ :=
    Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall
      T (fun p ↦ p.1) (fun p ↦ Metric.diam p.2) (δ₀ / 10) (fun p hp ↦ hp.2.2.2.2.1)
      5 (by norm_num)
  have hp_sub_ball : ∀ p ∈ T, p.2 ⊆ closedBall p.1 (Metric.diam p.2) := fun p hp _ hy ↦
    mem_closedBall.mpr (Metric.dist_le_diam_of_mem (isBounded_of_diam_pos hp.2.2.2.1) hy hp.2.1)
  have hJ_disj : J.PairwiseDisjoint (fun p ↦ p.2) := fun p hp q hq hpq ↦
    (hJ_disj_ball hp hq hpq).mono (hp_sub_ball p (hJT hp)) (hp_sub_ball q (hJT hq))
  have hJ_cnt : J.Countable := by
    have hcnt := Measure.countable_meas_pos_of_disjoint_of_meas_iUnion_ne_top (μH[t].restrict E)
      (As := fun p : J ↦ p.val.2) (fun p ↦ (hJT p.property).2.2.1.measurableSet)
      (fun p q hpq ↦ hJ_disj p.property q.property (Subtype.coe_ne_coe.mpr hpq))
      (ne_top_of_le_ne_top (by rwa [Measure.restrict_apply_univ]) (measure_mono (subset_univ _)))
    have hall : {p : J | 0 < (μH[t].restrict E) p.val.2} = univ := eq_univ_of_forall fun p ↦ by
      have hp := hJT p.property
      change 0 < (μH[t].restrict E) p.val.2
      rw [Measure.restrict_apply hp.2.2.1.measurableSet, inter_comm]
      have h1ε : (0 : ℝ≥0∞) < 1 + ε := zero_lt_one.trans_le le_self_add
      have hd_pos : 0 < ENNReal.ofReal (Metric.diam p.val.2) ^ t :=
        ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr hp.2.2.2.1) ENNReal.ofReal_ne_top
      exact (ENNReal.mul_pos h1ε.ne' hd_pos.ne').trans_le hp.2.2.2.2.2
    rw [hall] at hcnt
    exact Set.countable_coe_iff.mp (countable_univ_iff.mp hcnt)
  -- Step 3: Bound `ε * ∑' p : J, (diam p.2)^t ≤ η` via finite-subsum cancellation.
  have htsum_bound : ε * ∑' p : J, ENNReal.ofReal (Metric.diam p.val.2) ^ t ≤ η := by
    rw [tsum_eq_iSup_sum, ENNReal.mul_iSup]
    refine iSup_le fun F ↦ ?_
    set S_F : ℝ≥0∞ := ∑ p ∈ F, ENNReal.ofReal (Metric.diam p.val.2) ^ t
    set K_F : Set X := ⋃ p ∈ F, p.val.2
    have hK_meas : MeasurableSet K_F :=
      Finset.measurableSet_biUnion F fun p _ ↦ (hJT p.property).2.2.1.measurableSet
    have hF_disj : (F : Set J).PairwiseDisjoint (fun p : J ↦ p.val.2) :=
      fun p _ q _ hpq ↦ hJ_disj p.property q.property (Subtype.coe_ne_coe.mpr hpq)
    have hSF_le : (1 + ε) * S_F ≤ μH[t] (E ∩ K_F) := by
      calc (1 + ε) * S_F
          = ∑ p ∈ F, (1 + ε) * ENNReal.ofReal (Metric.diam p.val.2) ^ t := Finset.mul_sum _ _ _
        _ ≤ ∑ p ∈ F, μH[t] (E ∩ p.val.2) := Finset.sum_le_sum fun p _ ↦ (hJT p.property).2.2.2.2.2
        _ = ∑ p ∈ F, (μH[t].restrict E) p.val.2 := Finset.sum_congr rfl fun p _ ↦ by
              rw [Measure.restrict_apply (hJT p.property).2.2.1.measurableSet, inter_comm]
        _ = (μH[t].restrict E) K_F :=
              (measure_biUnion_finset hF_disj fun p _ ↦ (hJT p.property).2.2.1.measurableSet).symm
        _ = μH[t] (E ∩ K_F) := by rw [Measure.restrict_apply hK_meas, inter_comm]
    have hH_KF : H r₀ K_F ≤ S_F :=
      (measure_biUnion_finset_le F _).trans <| Finset.sum_le_sum fun p _ ↦ by
        have hp := hJT p.property
        have hed := ediam_eq_ofReal_diam_of_diam_pos hp.2.2.2.1
        have hed_le : Metric.ediam p.val.2 ≤ r₀ := by
          rw [hed, ← hr₀_eq]
          exact ENNReal.ofReal_le_ofReal (by linarith [hp.2.2.2.2.1])
        exact (OuterMeasure.mkMetric'.pre_le hed_le).trans_eq (by rw [hed])
    have hH_E : H r₀ E ≤ S_F + μH[t] (E \ K_F) := by
      calc H r₀ E ≤ H r₀ (K_F ∪ (E \ K_F)) :=
            OuterMeasure.mono _ fun x hx ↦ by
              by_cases hxK : x ∈ K_F
              · exact Or.inl hxK
              · exact Or.inr ⟨hx, hxK⟩
        _ ≤ H r₀ K_F + H r₀ (E \ K_F) := measure_union_le _ _
        _ ≤ S_F + μH[t] (E \ K_F) := add_le_add hH_KF (hH_le hr₀_pos (E \ K_F))
    have hchain : ε * S_F + (S_F + μH[t] (E \ K_F)) ≤ η + (S_F + μH[t] (E \ K_F)) := by
      calc ε * S_F + (S_F + μH[t] (E \ K_F))
          = (1 + ε) * S_F + μH[t] (E \ K_F) := by rw [add_mul, one_mul]; ring
        _ ≤ μH[t] (E ∩ K_F) + μH[t] (E \ K_F) := add_le_add hSF_le le_rfl
        _ = μH[t] E := measure_inter_add_sdiff E hK_meas
        _ ≤ H r₀ E + η := hE_r₀
        _ ≤ (S_F + μH[t] (E \ K_F)) + η := add_le_add hH_E le_rfl
        _ = η + (S_F + μH[t] (E \ K_F)) := add_comm _ _
    have hSF_ne_top : S_F ≠ ⊤ := ne_top_of_le_ne_top hE <|
      ((one_mul S_F).symm.trans_le (by gcongr; exact le_self_add)).trans
        (hSF_le.trans (measure_mono inter_subset_left))
    have hdiff_ne_top : μH[t] (E \ K_F) ≠ ⊤ :=
      ne_top_of_le_ne_top hE (measure_mono sdiff_subset)
    exact (ENNReal.add_le_add_iff_right (ENNReal.add_ne_top.mpr ⟨hSF_ne_top, hdiff_ne_top⟩)).mp
      hchain
  -- Step 4: Cover `A` by the `5`-fold enlarged balls of diameter ≤ `δ`.
  have hA_cov : A ⊆ ⋃ p : J, closedBall p.val.1 (5 * Metric.diam p.val.2) := fun x hx ↦ by
    obtain ⟨V, hV⟩ := hA_T x hx
    obtain ⟨b, hbJ, hsub⟩ := hJ_cov (x, V) hV
    exact mem_iUnion.mpr ⟨⟨b, hbJ⟩, hsub (mem_closedBall_self hV.2.2.2.1.le)⟩
  have : Countable J := hJ_cnt.to_subtype
  have hH_A : H δ A ≤ (10 : ℝ≥0∞) ^ t * ∑' p : J, ENNReal.ofReal (Metric.diam p.val.2) ^ t := by
    calc H δ A ≤ H δ (⋃ p : J, closedBall p.val.1 (5 * Metric.diam p.val.2)) :=
          OuterMeasure.mono _ hA_cov
      _ ≤ ∑' p : J, H δ (closedBall p.val.1 (5 * Metric.diam p.val.2)) := measure_iUnion_le _
      _ ≤ ∑' p : J, (10 : ℝ≥0∞) ^ t * ENNReal.ofReal (Metric.diam p.val.2) ^ t :=
            tsum_le_tsum fun p ↦ by
              have hp := hJT p.property
              have hdiam_ball : Metric.ediam (closedBall p.val.1 (5 * Metric.diam p.val.2)) ≤
                  10 * ENNReal.ofReal (Metric.diam p.val.2) :=
                (ediam_closedBall_le_two_mul _).trans_eq <| by
                  rw [ENNReal.ofReal_mul (by norm_num), ← mul_assoc]; norm_num
              have hdiam_le_δ : Metric.ediam (closedBall p.val.1 (5 * Metric.diam p.val.2)) ≤ δ :=
                hdiam_ball.trans <| le_trans (by
                  rw [← hr₀_eq, show (10 : ℝ≥0∞) = ENNReal.ofReal 10 by norm_num,
                    ← ENNReal.ofReal_mul (by norm_num)]
                  exact ENNReal.ofReal_le_ofReal (by linarith [hp.2.2.2.2.1])) hr₀_δ
              exact (OuterMeasure.mkMetric'.pre_le hdiam_le_δ).trans <|
                (ENNReal.rpow_le_rpow hdiam_ball ht).trans_eq
                  (ENNReal.mul_rpow_of_nonneg _ _ ht)
      _ = (10 : ℝ≥0∞) ^ t * ∑' p : J, ENNReal.ofReal (Metric.diam p.val.2) ^ t :=
          ENNReal.tsum_mul_left
  calc ε * H δ A
      ≤ ε * ((10 : ℝ≥0∞) ^ t * ∑' p : J, ENNReal.ofReal (Metric.diam p.val.2) ^ t) := by gcongr
    _ = (10 : ℝ≥0∞) ^ t * (ε * ∑' p : J, ENNReal.ofReal (Metric.diam p.val.2) ^ t) := by ring
    _ ≤ (10 : ℝ≥0∞) ^ t * η := by gcongr

private lemma hausdorffMeasure_highSetDensity_eq_zero {t : ℝ} (ht : 0 ≤ t) {E S : Set X}
    (hE : μH[t] E ≠ ⊤) {ε : ℝ≥0∞} (hε0 : 0 < ε) :
    μH[t] {x ∈ E | 1 + ε < upperSetDensity (μH[t].restrict E) t S x} = 0 := by
  set A := {x ∈ E | 1 + ε < upperSetDensity (μH[t].restrict E) t S x}
  set H : ℝ≥0∞ → OuterMeasure X :=
    fun r ↦ OuterMeasure.mkMetric'.pre (fun s : Set X ↦ Metric.ediam s ^ t) r
  rw [hausdorffMeasure_eq_iSup_pre]
  refine le_antisymm (iSup₂_le fun δ hδ ↦ ?_) zero_le
  have h10_ne_top : (10 : ℝ≥0∞) ^ t ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg ht (by simp)
  have hεH : ε * H δ A = 0 := by
    refine le_antisymm (le_of_forall_pos_le_add fun c hc ↦ ?_) zero_le
    rw [zero_add]
    let c' : ℝ≥0∞ := min c 1
    have hc'0 : 0 < c' := lt_min hc zero_lt_one
    have hdenom : (10 : ℝ≥0∞) ^ t + 1 ≠ 0 := by positivity
    have hdenom_top : (10 : ℝ≥0∞) ^ t + 1 ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨h10_ne_top, ENNReal.one_ne_top⟩
    let η : ℝ≥0∞ := c' / ((10 : ℝ≥0∞) ^ t + 1)
    calc ε * H δ A
        ≤ (10 : ℝ≥0∞) ^ t * η :=
          pre_hausdorffMeasure_highSetDensity_le ht hE hδ (ENNReal.div_pos hc'0.ne' hdenom_top)
      _ ≤ ((10 : ℝ≥0∞) ^ t + 1) * η := by gcongr; exact le_self_add
      _ = c' := ENNReal.mul_div_cancel hdenom hdenom_top
      _ ≤ c := min_le_left _ _
  exact ((mul_eq_zero.mp hεH).resolve_left hε0.ne').le

/-- **Upper set (convex) density bound for Hausdorff measure** (Falconer, Theorem 2.3; Mattila,
Remark 6.4(3); Federer, 2.10.19). On any Borel metric space $X$, for $t \ge 0$ and any subset
$E \subseteq X$ with $\mathcal{H}^t(E) < \infty$, the upper $t$-dimensional set density of
$\mathcal{H}^t|_E$ relative to any family $S \subseteq X$ is at most $1$ almost everywhere. -/
theorem ae_upperSetDensity_restrict_hausdorffMeasure_le_one {t : ℝ} (ht : 0 ≤ t)
    {E S : Set X} (hE : μH[t] E ≠ ⊤) :
    ∀ᵐ x ∂(μH[t].restrict E), upperSetDensity (μH[t].restrict E) t S x ≤ 1 := by
  let E' := toMeasurable μH[t] E
  have hE'_meas : MeasurableSet E' := measurableSet_toMeasurable μH[t] E
  have hE'_fin : μH[t] E' ≠ ⊤ := by rwa [measure_toMeasurable]
  have hrestr : μH[t].restrict E = μH[t].restrict E' := (Measure.restrict_toMeasurable hE).symm
  rw [hrestr, ae_restrict_iff' hE'_meas, ae_iff]
  have hsub : {x : X | ¬ (x ∈ E' → upperSetDensity (μH[t].restrict E') t S x ≤ 1)} ⊆
      ⋃ m : ℕ, {x ∈ E' | 1 + ((m : ℝ≥0∞) + 1)⁻¹ < upperSetDensity (μH[t].restrict E') t S x} := by
    intro x hx
    simp only [mem_ofPred_eq, not_imp, not_le] at hx
    obtain ⟨r, hr0, hrlt⟩ := exists_between (tsub_pos_of_lt hx.2)
    have hrtop : r ≠ ⊤ := ne_top_of_lt hrlt
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (ENNReal.toReal_pos hr0.ne' hrtop)
    refine mem_iUnion.mpr ⟨m, hx.1, (ENNReal.add_lt_add_left ENNReal.one_ne_top ?_).trans_eq
      (add_tsub_cancel_of_le hx.2.le)⟩
    refine lt_trans ?_ hrlt
    rw [← ENNReal.ofReal_toReal hrtop, show ((m : ℝ≥0∞) + 1)⁻¹ = ENNReal.ofReal (1 / ((m : ℝ) + 1))
      by rw [one_div, ENNReal.ofReal_inv_of_pos (by positivity),
        ENNReal.ofReal_add (Nat.cast_nonneg m) zero_le_one, ENNReal.ofReal_natCast,
        ENNReal.ofReal_one]]
    exact (ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_pos hr0.ne' hrtop)).mpr hm
  refine measure_mono_null hsub (measure_iUnion_null fun m ↦ ?_)
  exact hausdorffMeasure_highSetDensity_eq_zero ht hE'_fin
    (ENNReal.inv_pos.mpr (ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top m, ENNReal.one_ne_top⟩))

end UpperSetDensityBound

section UpperClosedIntervalDensity

/-- The upper $t$-dimensional closed-interval density $\overline{D}^t_{\mathrm{Icc}}(\mu, I, x)$
of a Borel measure $\mu$ on $\mathbb{R}$ at $x \in \mathbb{R}$ relative to nondegenerate closed
subintervals $[a, b] \subseteq I$. -/
@[expose] noncomputable def upperClosedIntervalDensity (μ : Measure ℝ) (t : ℝ) (I : Set ℝ)
    (x : ℝ) : ℝ≥0∞ :=
  limsup (fun r : ℝ ↦
    ⨆ (a : ℝ) (b : ℝ) (_ : Icc a b ⊆ I ∧ x ∈ Icc a b ∧ a < b ∧ b - a ≤ r),
      μ (Icc a b) / ENNReal.ofReal (b - a) ^ t) (𝓝[>] 0)

/-- Definitional unfolding of `MeasureTheory.Measure.upperClosedIntervalDensity`. -/
lemma upperClosedIntervalDensity_def (μ : Measure ℝ) (t : ℝ) (I : Set ℝ) (x : ℝ) :
    upperClosedIntervalDensity μ t I x =
      limsup (fun r : ℝ ↦
        ⨆ (a : ℝ) (b : ℝ) (_ : Icc a b ⊆ I ∧ x ∈ Icc a b ∧ a < b ∧ b - a ≤ r),
          μ (Icc a b) / ENNReal.ofReal (b - a) ^ t) (𝓝[>] 0) :=
  rfl

/-- Infimum characterization of `upperClosedIntervalDensity`. -/
theorem upperClosedIntervalDensity_eq_iInf (μ : Measure ℝ) (t : ℝ) (I : Set ℝ) (x : ℝ) :
    upperClosedIntervalDensity μ t I x =
      ⨅ (r : ℝ) (_ : 0 < r),
        ⨆ (a : ℝ) (b : ℝ) (_ : Icc a b ⊆ I ∧ x ∈ Icc a b ∧ a < b ∧ b - a ≤ r),
          μ (Icc a b) / ENNReal.ofReal (b - a) ^ t := by
  rw [upperClosedIntervalDensity_def]
  refine limsup_nhdsGT_zero_eq_iInf fun r₁ r₂ h₁₂ ↦
    iSup_mono fun a ↦ iSup_mono fun b ↦ iSup_le fun hab ↦ ?_
  exact le_iSup_of_le ⟨hab.1, hab.2.1, hab.2.2.1, hab.2.2.2.trans h₁₂⟩ le_rfl

/-- Closed-interval density is bounded above by the full set density. -/
theorem upperClosedIntervalDensity_le_upperSetDensity (μ : Measure ℝ) (t : ℝ) (I : Set ℝ)
    (x : ℝ) :
    upperClosedIntervalDensity μ t I x ≤ upperSetDensity μ t I x := by
  rw [upperClosedIntervalDensity_eq_iInf, upperSetDensity_eq_iInf]
  refine iInf₂_mono fun _ _ ↦ iSup₂_le fun a b ↦ iSup_le fun ⟨hI, hx, hab, hle⟩ ↦ ?_
  have hdiam : Metric.diam (Icc a b) = b - a := Real.diam_Icc hab.le
  refine le_iSup_of_le (Icc a b) <|
    le_iSup_of_le ⟨hI, hx, hdiam.symm ▸ sub_pos.mpr hab, hdiam.symm ▸ hle⟩ (by rw [hdiam])

/-- Scaling of `upperClosedIntervalDensity` under multiplication of the measure by a finite
constant. -/
theorem upperClosedIntervalDensity_smul (μ : Measure ℝ) {c : ℝ≥0∞} (hc : c ≠ ⊤) (t : ℝ)
    (I : Set ℝ) (x : ℝ) :
    upperClosedIntervalDensity (c • μ) t I x = c * upperClosedIntervalDensity μ t I x := by
  have : Nonempty {r : ℝ // 0 < r} := ⟨⟨1, zero_lt_one⟩⟩
  rw [upperClosedIntervalDensity_eq_iInf, upperClosedIntervalDensity_eq_iInf,
    iInf_subtype', iInf_subtype', ENNReal.mul_iInf (fun htop ↦ absurd htop hc)]
  refine iInf_congr fun _ ↦ ?_
  simp only [ENNReal.mul_iSup, smul_apply, smul_eq_mul, mul_div_assoc]

private lemma exists_subinterval_containing {a₀ b₀ x r : ℝ} (hab : a₀ < b₀)
    (hx : x ∈ Icc a₀ b₀) (hr : 0 < r) :
    ∃ a b : ℝ, Icc a b ⊆ Icc a₀ b₀ ∧ x ∈ Icc a b ∧ a < b ∧ b - a ≤ r := by
  let δ : ℝ := min r (b₀ - a₀)
  have hδ_pos : 0 < δ := lt_min hr (sub_pos.mpr hab)
  have hδ_le_r : δ ≤ r := min_le_left _ _
  have hδ_le_len : δ ≤ b₀ - a₀ := min_le_right _ _
  by_cases hright : x + δ ≤ b₀
  · exact ⟨x, x + δ, Icc_subset_Icc hx.1 hright, ⟨le_rfl, by linarith⟩, by linarith, by linarith⟩
  · exact ⟨b₀ - δ, b₀, Icc_subset_Icc (by linarith) le_rfl, ⟨by linarith, hx.2⟩,
      by linarith, by linarith⟩

private lemma hausdorffMeasure_inter_lowIntervalDensity_le {t : ℝ} (ht : 0 < t)
    {a₀ b₀ r₀ : ℝ} (hr₀ : 0 < r₀) {E : Set ℝ} (hE_sub : E ⊆ Icc a₀ b₀) {c : ℝ≥0∞}
    {U : Set ℝ} (hU_diam : Metric.ediam U ≤ ENNReal.ofReal r₀) :
    let B := {x ∈ E | ∀ a b : ℝ, Icc a b ⊆ Icc a₀ b₀ → x ∈ Icc a b → a < b → b - a ≤ r₀ →
      μH[t] (E ∩ Icc a b) ≤ c * ENNReal.ofReal (b - a) ^ t}
    μH[t] (U ∩ B) ≤ c * ⨆ _ : U.Nonempty, Metric.ediam U ^ t := by
  intro B
  by_cases hsub : (U ∩ B).Subsingleton
  · have : NullSingletonClass μH[t] := nullSingletonClass_hausdorff ℝ ht
    rcases hsub.eq_empty_or_singleton with hempty | ⟨x, hxeq⟩
    · rw [hempty, measure_empty]; exact zero_le
    · rw [hxeq, measure_singleton]; exact zero_le
  · rw [Set.not_subsingleton_iff] at hsub
    obtain ⟨x₁, hx₁, x₂, hx₂, hxne⟩ := hsub
    have hne_inter : (U ∩ B).Nonempty := ⟨x₁, hx₁⟩
    have hUB_sub : U ∩ B ⊆ Icc a₀ b₀ := fun _ hz ↦ hE_sub hz.2.1
    set a := sInf (U ∩ B)
    set b := sSup (U ∩ B)
    have ha_ge : a₀ ≤ a := le_csInf hne_inter fun _ hz ↦ (hUB_sub hz).1
    have hb_le : b ≤ b₀ := csSup_le hne_inter fun _ hz ↦ (hUB_sub hz).2
    have hUB_Icc : U ∩ B ⊆ Icc a b := fun _ hz ↦
      ⟨csInf_le ⟨a₀, fun _ h ↦ (hUB_sub h).1⟩ hz, le_csSup ⟨b₀, fun _ h ↦ (hUB_sub h).2⟩ hz⟩
    have hab : a < b := by
      have h1 := hUB_Icc hx₁; have h2 := hUB_Icc hx₂
      rcases lt_or_gt_of_ne hxne with hlt | hgt
      · exact h1.1.trans_lt (hlt.trans_le h2.2)
      · exact h2.1.trans_lt (hgt.trans_le h1.2)
    have htop : Metric.ediam U ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hU_diam
    have hU_bdd : Bornology.IsBounded U := Metric.isBounded_iff_ediam_ne_top.mpr htop
    have hba_diam : b - a ≤ Metric.diam U := by
      have hle_y : ∀ y ∈ U ∩ B, b - Metric.diam U ≤ y := fun y hy ↦ by
        have hsup_le : b ≤ y + Metric.diam U := csSup_le hne_inter fun z hz ↦ by
          have hdist := Metric.dist_le_diam_of_mem hU_bdd hz.1 hy.1
          rw [Real.dist_eq] at hdist
          linarith [(le_abs_self (z - y)).trans hdist]
        linarith
      linarith [le_csInf hne_inter hle_y]
    have hba_r₀ : b - a ≤ r₀ := hba_diam.trans (by
      rw [Metric.diam]; exact ENNReal.toReal_le_of_le_ofReal hr₀.le hU_diam)
    have hofReal_le : ENNReal.ofReal (b - a) ≤ Metric.ediam U := by
      rw [← ENNReal.ofReal_toReal htop]; exact ENNReal.ofReal_le_ofReal hba_diam
    calc μH[t] (U ∩ B)
        ≤ μH[t] (E ∩ Icc a b) := measure_mono fun _ hz ↦ ⟨hz.2.1, hUB_Icc hz⟩
      _ ≤ c * ENNReal.ofReal (b - a) ^ t :=
          hx₁.2.2 a b (Icc_subset_Icc ha_ge hb_le) (hUB_Icc hx₁) hab hba_r₀
      _ ≤ c * Metric.ediam U ^ t := by gcongr
      _ = c * ⨆ _ : U.Nonempty, Metric.ediam U ^ t := by rw [ciSup_pos ⟨x₁, hx₁.1⟩]

private lemma hausdorffMeasure_lowIntervalDensity_eq_zero {t : ℝ} (ht : 0 < t)
    {a₀ b₀ : ℝ} {E : Set ℝ} (hE_sub : E ⊆ Icc a₀ b₀) (hE_fin : μH[t] E ≠ ⊤)
    {c : ℝ≥0∞} (hc0 : c ≠ 0) (hc1 : c < 1) {r₀ : ℝ} (hr₀ : 0 < r₀) :
    μH[t] {x ∈ E | ∀ a b : ℝ, Icc a b ⊆ Icc a₀ b₀ → x ∈ Icc a b → a < b → b - a ≤ r₀ →
      μH[t] (E ∩ Icc a b) ≤ c * ENNReal.ofReal (b - a) ^ t} = 0 := by
  set B := {x ∈ E | ∀ a b : ℝ, Icc a b ⊆ Icc a₀ b₀ → x ∈ Icc a b → a < b → b - a ≤ r₀ →
    μH[t] (E ∩ Icc a b) ≤ c * ENNReal.ofReal (b - a) ^ t}
  have hc_top : c ≠ ⊤ := ne_top_of_lt (hc1.trans ENNReal.one_lt_top)
  have hB_fin : μH[t] B ≠ ⊤ := ne_top_of_le_ne_top hE_fin (measure_mono fun _ hx ↦ hx.1)
  have hdiv_le : μH[t] B / c ≤ μH[t] B := by
    conv_rhs => rw [hausdorffMeasure_apply]
    refine le_trans ?_ (le_iSup₂ (ENNReal.ofReal r₀) (ENNReal.ofReal_pos.mpr hr₀))
    refine le_iInf₂ fun u hu_cov ↦ le_iInf fun hu_diam ↦ ?_
    rw [ENNReal.div_le_iff hc0 hc_top, mul_comm, ← ENNReal.tsum_mul_left]
    have hB_cov : B ⊆ ⋃ n, u n ∩ B := fun x hx ↦
      let ⟨n, hn⟩ := mem_iUnion.mp (hu_cov hx); mem_iUnion.mpr ⟨n, hn, hx⟩
    exact (measure_mono (μ := μH[t]) hB_cov).trans
      ((measure_iUnion_le _).trans (tsum_le_tsum fun n ↦
        hausdorffMeasure_inter_lowIntervalDensity_le ht hr₀ hE_sub (hu_diam n)))
  have hmul : μH[t] B ≤ μH[t] B * c := by
    calc μH[t] B = c * (μH[t] B / c) := (ENNReal.mul_div_cancel hc0 hc_top).symm
      _ ≤ c * μH[t] B := by gcongr
      _ = μH[t] B * c := mul_comm _ _
  by_contra hB0
  have hlt : μH[t] B * c < μH[t] B * 1 := ENNReal.mul_lt_mul_right hB0 hB_fin hc1
  rw [mul_one] at hlt
  exact (hmul.trans_lt hlt).false

/-- **Lower closed-interval density bound for Hausdorff measure on $\mathbb{R}$.** For $t \ge 0$,
$a_0 < b_0$, and any subset $E \subseteq [a_0, b_0]$ with $\mathcal{H}^t(E) < \infty$, the upper
closed-interval density of $\mathcal{H}^t|_E$ relative to $[a_0, b_0]$ is at least $1$ almost
everywhere. -/
theorem ae_one_le_upperClosedIntervalDensity_restrict_hausdorffMeasure {t : ℝ} (ht : 0 ≤ t)
    {a₀ b₀ : ℝ} (hab : a₀ < b₀) {E : Set ℝ} (hE_sub : E ⊆ Icc a₀ b₀) (hE : μH[t] E ≠ ⊤) :
    ∀ᵐ x ∂(μH[t].restrict E),
      1 ≤ upperClosedIntervalDensity (μH[t].restrict E) t (Icc a₀ b₀) x := by
  let E' := toMeasurable μH[t] E ∩ Icc a₀ b₀
  have hE'_meas : MeasurableSet E' := (measurableSet_toMeasurable μH[t] E).inter measurableSet_Icc
  have hE'_sub : E' ⊆ Icc a₀ b₀ := inter_subset_right
  have hE'_fin : μH[t] E' ≠ ⊤ :=
    ne_top_of_le_ne_top (by rwa [measure_toMeasurable]) (measure_mono inter_subset_left)
  rw [restrict_eq_restrict_inter_of_subset μH[t] hE_sub hE]
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · refine ae_restrict_of_forall_mem hE'_meas fun x hx ↦ ?_
    rw [upperClosedIntervalDensity_eq_iInf]
    refine le_iInf₂ fun r hr ↦ ?_
    obtain ⟨a, b, hI, hxI, hab', hle⟩ := exists_subinterval_containing hab (hE'_sub hx) hr
    refine le_iSup_of_le a (le_iSup_of_le b (le_iSup_of_le ⟨hI, hxI, hab', hle⟩ ?_))
    rw [ENNReal.rpow_zero, div_one, Measure.restrict_apply measurableSet_Icc]
    exact (hausdorffMeasure_zero_singleton x).symm.trans_le
      (measure_mono (singleton_subset_iff.mpr ⟨hxI, hx⟩))
  · rw [ae_restrict_iff' hE'_meas, ae_iff]
    let c : ℕ → ℝ≥0∞ := fun m ↦ ENNReal.ofReal (((m : ℝ) + 1) / ((m : ℝ) + 2))
    have hsub : {x : ℝ | ¬ (x ∈ E' →
        1 ≤ upperClosedIntervalDensity (μH[t].restrict E') t (Icc a₀ b₀) x)} ⊆
        ⋃ m : ℕ, ⋃ k : ℕ,
          {x ∈ E' | ∀ a b : ℝ, Icc a b ⊆ Icc a₀ b₀ → x ∈ Icc a b → a < b →
            b - a ≤ 1 / ((k : ℝ) + 1) →
            μH[t] (E' ∩ Icc a b) ≤ c m * ENNReal.ofReal (b - a) ^ t} := by
      intro x hx
      simp only [mem_ofPred_eq, not_imp, not_le] at hx
      have hd_top : upperClosedIntervalDensity (μH[t].restrict E') t (Icc a₀ b₀) x ≠ ⊤ :=
        ne_top_of_lt (hx.2.trans ENNReal.one_lt_top)
      have hd_lt1 : (upperClosedIntervalDensity (μH[t].restrict E') t (Icc a₀ b₀) x).toReal < 1 :=
        (ENNReal.toReal_lt_toReal hd_top ENNReal.one_ne_top).mpr hx.2
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.mpr hd_lt1)
      have hdc : upperClosedIntervalDensity (μH[t].restrict E') t (Icc a₀ b₀) x < c m := by
        rw [← ENNReal.ofReal_toReal hd_top]
        refine (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr ?_
        have hstep : 1 / ((m : ℝ) + 2) < 1 / ((m : ℝ) + 1) :=
          one_div_lt_one_div_of_lt (by positivity) (by linarith)
        have hfrac : ((m : ℝ) + 1) / ((m : ℝ) + 2) = 1 - 1 / ((m : ℝ) + 2) := by
          field_simp; ring
        linarith
      rw [upperClosedIntervalDensity_eq_iInf] at hdc
      obtain ⟨r, hr⟩ := iInf_lt_iff.mp hdc
      obtain ⟨hr_pos, hr_lt⟩ := iInf_lt_iff.mp hr
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hr_pos
      refine mem_iUnion.mpr ⟨m, mem_iUnion.mpr ⟨k, hx.1, fun a b hI hxI hab' hba ↦ ?_⟩⟩
      have hrat_le : (μH[t].restrict E') (Icc a b) / ENNReal.ofReal (b - a) ^ t ≤ c m := by
        have hstep : (μH[t].restrict E') (Icc a b) / ENNReal.ofReal (b - a) ^ t ≤
            ⨆ (a : ℝ) (b : ℝ) (_ : Icc a b ⊆ Icc a₀ b₀ ∧ x ∈ Icc a b ∧ a < b ∧ b - a ≤ r),
              (μH[t].restrict E') (Icc a b) / ENNReal.ofReal (b - a) ^ t :=
          le_iSup_of_le a (le_iSup_of_le b
            (le_iSup_of_le ⟨hI, hxI, hab', hba.trans hk.le⟩ le_rfl))
        exact hstep.trans hr_lt.le
      have hden0 : ENNReal.ofReal (b - a) ^ t ≠ 0 :=
        (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab')) ENNReal.ofReal_ne_top).ne'
      have hden_top : ENNReal.ofReal (b - a) ^ t ≠ ⊤ :=
        ENNReal.rpow_ne_top_of_nonneg ht_pos.le ENNReal.ofReal_ne_top
      rw [Measure.restrict_apply measurableSet_Icc, inter_comm] at hrat_le
      exact (ENNReal.div_le_iff hden0 hden_top).mp hrat_le
    refine measure_mono_null hsub (measure_iUnion_null fun m ↦ measure_iUnion_null fun k ↦ ?_)
    refine hausdorffMeasure_lowIntervalDensity_eq_zero ht_pos hE'_sub hE'_fin
      (ENNReal.ofReal_pos.mpr (by positivity)).ne' ?_ (by positivity)
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr
      ((div_lt_one (by positivity)).mpr (by linarith))

/-- **Exact a.e. closed-interval Hausdorff density on $\mathbb{R}$** (Falconer, Theorem 2.3;
Mattila, Remark 6.4(3)). For $t \ge 0$, $a_0 < b_0$, and any subset $E \subseteq [a_0, b_0]$ with
$\mathcal{H}^t(E) < \infty$, the upper $t$-dimensional closed-interval density of $\mathcal{H}^t|_E$
relative to $[a_0, b_0]$ equals $1$ for $\mathcal{H}^t|_E$-almost every $x$. -/
theorem ae_upperClosedIntervalDensity_restrict_hausdorffMeasure_eq_one {t : ℝ} (ht : 0 ≤ t)
    {a₀ b₀ : ℝ} (hab : a₀ < b₀) {E : Set ℝ} (hE_sub : E ⊆ Icc a₀ b₀) (hE : μH[t] E ≠ ⊤) :
    ∀ᵐ x ∂(μH[t].restrict E),
      upperClosedIntervalDensity (μH[t].restrict E) t (Icc a₀ b₀) x = 1 := by
  filter_upwards [ae_upperSetDensity_restrict_hausdorffMeasure_le_one ht (S := Icc a₀ b₀) hE,
    ae_one_le_upperClosedIntervalDensity_restrict_hausdorffMeasure ht hab hE_sub hE] with x hup hlow
  exact le_antisymm ((upperClosedIntervalDensity_le_upperSetDensity _ _ _ _).trans hup) hlow

end UpperClosedIntervalDensity

section Witnesses

/-- Non-vacuity witness: on $[0, 1] \subseteq \mathbb{R}$, $\mathcal{H}^1([0, 1]) = 1$ and the
upper $1$-dimensional closed-interval density of $\mathcal{H}^1|_{[0, 1]}$ equals $1$ at every
$x \in [0, 1]$. -/
theorem upperClosedIntervalDensity_hausdorffMeasure_one_Icc_zero_one :
    μH[1] (Icc (0 : ℝ) 1) = 1 ∧
      ∀ x ∈ Icc (0 : ℝ) 1,
        upperClosedIntervalDensity (μH[1].restrict (Icc (0 : ℝ) 1)) 1 (Icc (0 : ℝ) 1) x = 1 := by
  have hH1 : μH[1] (Icc (0 : ℝ) 1) = 1 := by
    rw [hausdorffMeasure_real, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]
  refine ⟨hH1, fun x hx ↦ ?_⟩
  rw [upperClosedIntervalDensity_eq_iInf]
  have hrat : ∀ {a b : ℝ}, Icc a b ⊆ Icc (0 : ℝ) 1 → a < b →
      (μH[1].restrict (Icc (0 : ℝ) 1)) (Icc a b) / ENNReal.ofReal (b - a) ^ (1 : ℝ) = 1 := by
    intro a b hI hab
    rw [hausdorffMeasure_real, Measure.restrict_apply measurableSet_Icc, inter_eq_left.mpr hI,
      Real.volume_Icc, ENNReal.rpow_one,
      ENNReal.div_self (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne' ENNReal.ofReal_ne_top]
  refine le_antisymm
    (iInf₂_le_of_le 1 zero_lt_one (iSup₂_le fun _ _ ↦ iSup_le fun ⟨hI, _, hab, _⟩ ↦
      (hrat hI hab).le))
    (le_iInf₂ fun r hr ↦ by
      obtain ⟨a, b, hI, hxI, hab, hle⟩ := exists_subinterval_containing zero_lt_one hx hr
      exact le_iSup_of_le a (le_iSup_of_le b (le_iSup_of_le ⟨hI, hxI, hab, hle⟩ (hrat hI hab).ge)))

/-- Sharpness witness for the finite-measure hypothesis $\mathcal{H}^t(E) < \infty$: for $t = 0$
and $E = \{0\} \cup \{1 / (n + 2) : n \in \mathbb{N}\} \subseteq [0, 1]$, one has
$\mathcal{H}^0(E) = \infty$, $\overline{D}^0_{\mathrm{Icc}}(\mathcal{H}^0|_E, [0, 1], 0) = \infty$,
and the bound $\overline{D}^0_{\mathrm{Icc}}(\mathcal{H}^0|_E, [0, 1], x) \le 1$ fails on a set of
positive $\mathcal{H}^0|_E$-measure. -/
theorem not_ae_upperClosedIntervalDensity_le_one_of_infinite_measure :
    let E : Set ℝ := insert (0 : ℝ) (range fun n : ℕ ↦ 1 / ((n : ℝ) + 2))
    E ⊆ Icc (0 : ℝ) 1 ∧
      μH[0] E = ⊤ ∧
      upperClosedIntervalDensity (μH[0].restrict E) 0 (Icc (0 : ℝ) 1) 0 = ⊤ ∧
      ¬ ∀ᵐ x ∂(μH[0].restrict E),
          upperClosedIntervalDensity (μH[0].restrict E) 0 (Icc (0 : ℝ) 1) x ≤ 1 := by
  intro E
  have hE_sub : E ⊆ Icc (0 : ℝ) 1 := by
    rintro x (rfl | ⟨n, rfl⟩)
    · exact left_mem_Icc.mpr zero_le_one
    · exact ⟨by positivity, (div_le_one (by positivity)).mpr (by linarith)⟩
  have hinf_seg : ∀ δ : ℝ, 0 < δ → μH[0] (E ∩ Icc 0 δ) = ⊤ := fun δ hδ ↦ by
    refine eq_top_iff.mpr (le_of_forall_lt_imp_le_of_dense fun b hb ↦ ?_)
    lift b to ℝ≥0 using hb.ne
    obtain ⟨M, hM⟩ := exists_nat_one_div_lt hδ
    let N : ℕ := ⌈(b : ℝ)⌉₊ + 1
    let f : Fin N → ℝ := fun i ↦ 1 / (((M + (i : ℕ) : ℕ) : ℝ) + 2)
    have hf_inj : Function.Injective f := fun i j hij ↦ by
      have h1 : (((M + (i : ℕ) : ℕ) : ℝ) + 2) = (((M + (j : ℕ) : ℕ) : ℝ) + 2) := by
        simpa only [f, one_div, inv_inv] using congrArg Inv.inv hij
      exact Fin.ext (Nat.add_left_cancel (by exact_mod_cast (add_right_cancel h1)))
    have hdisj : ((Finset.univ : Finset (Fin N)) : Set (Fin N)).PairwiseDisjoint
        (fun i ↦ ({f i} : Set ℝ)) := fun i _ j _ hij ↦ disjoint_singleton.mpr (hf_inj.ne hij)
    have hN_le : (N : ℝ≥0∞) ≤ μH[0] (E ∩ Icc 0 δ) := by
      calc (N : ℝ≥0∞) = ∑ i : Fin N, μH[0] ({f i} : Set ℝ) := by
            simp [hausdorffMeasure_zero_singleton]
        _ = μH[0] (⋃ i ∈ (Finset.univ : Finset (Fin N)), ({f i} : Set ℝ)) :=
              (measure_biUnion_finset hdisj fun _ _ ↦ measurableSet_singleton _).symm
        _ ≤ μH[0] (E ∩ Icc 0 δ) := measure_mono (iUnion₂_subset fun i _ ↦
              singleton_subset_iff.mpr ⟨Or.inr ⟨M + (i : ℕ), rfl⟩, by positivity,
                (one_div_le_one_div_of_le (by positivity) (by push_cast; linarith)).trans hM.le⟩)
    have hb_le : (b : ℝ≥0∞) ≤ (N : ℝ≥0∞) := by
      have hb_real : (b : ℝ) ≤ (N : ℝ) := by
        have hceil : (b : ℝ) ≤ (⌈(b : ℝ)⌉₊ : ℝ) := Nat.le_ceil (b : ℝ)
        dsimp [N]; push_cast; linarith
      exact_mod_cast hb_real
    exact hb_le.trans hN_le
  have hE_top : μH[0] E = ⊤ :=
    top_unique ((hinf_seg 1 zero_lt_one).symm.trans_le (measure_mono inter_subset_left))
  have hD0_top : upperClosedIntervalDensity (μH[0].restrict E) 0 (Icc (0 : ℝ) 1) 0 = ⊤ := by
    rw [upperClosedIntervalDensity_eq_iInf, eq_top_iff]
    refine le_iInf₂ fun r hr ↦ ?_
    let δ : ℝ := min r 1
    have hδ_pos : 0 < δ := lt_min hr zero_lt_one
    refine le_iSup_of_le 0 (le_iSup_of_le δ (le_iSup_of_le
      ⟨Icc_subset_Icc le_rfl (min_le_right _ _), ⟨le_rfl, hδ_pos.le⟩, hδ_pos,
        by rw [sub_zero]; exact min_le_left r 1⟩ ?_))
    rw [ENNReal.rpow_zero, div_one, Measure.restrict_apply measurableSet_Icc, inter_comm,
      hinf_seg δ hδ_pos]
  have hE_meas : MeasurableSet E :=
    (measurableSet_singleton (0 : ℝ)).union (countable_range _).measurableSet
  refine ⟨hE_sub, hE_top, hD0_top, fun hae ↦ ?_⟩
  rw [ae_restrict_iff' hE_meas, ae_iff] at hae
  have h0_mem : (0 : ℝ) ∈ {x : ℝ | ¬ (x ∈ E →
      upperClosedIntervalDensity (μH[0].restrict E) 0 (Icc (0 : ℝ) 1) x ≤ 1)} := by
    simp only [mem_ofPred_eq, not_imp, not_le]
    exact ⟨Or.inl rfl, hD0_top ▸ ENNReal.one_lt_top⟩
  have h1 : (1 : ℝ≥0∞) ≤ 0 := by
    calc (1 : ℝ≥0∞) = μH[0] ({(0 : ℝ)} : Set ℝ) := (hausdorffMeasure_zero_singleton 0).symm
      _ ≤ μH[0] {x : ℝ | ¬ (x ∈ E →
          upperClosedIntervalDensity (μH[0].restrict E) 0 (Icc (0 : ℝ) 1) x ≤ 1)} :=
            measure_mono (singleton_subset_iff.mpr h0_mem)
      _ = 0 := hae
  exact one_ne_zero (le_antisymm h1 zero_le)

end Witnesses

end MeasureTheory.Measure

end
