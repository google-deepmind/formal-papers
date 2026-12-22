module

public import PaperLib.Topology.MetricSpace.FMetricSpace.InducedTopology

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
# Banach and Local Ball Contraction Principles in $\mathcal{F}$-Metric Spaces

Building on `PaperLib.Topology.MetricSpace.FMetricSpace.InducedTopology`, this module establishes
global and local contraction fixed-point theorems in Jleli--Samet $\mathcal{F}$-metric spaces:

1. **Global Banach contraction principle**: unique fixed-point existence
   (`PaperLib.FMetric.IsFMetric.existsUnique_fixedPt_of_contraction`) and Picard orbit convergence
   (`PaperLib.FMetric.IsFMetric.tendsto_iterate_of_contraction`) for $k$-contractions
   ($0 < k < 1$) on nonempty complete $\mathcal{F}$-metric spaces.
2. **Local ball contraction principles**: fixed-point existence on an open ball $B_D(x_0, r)$ under
   `PaperLib.FMetric.HasLimsupLowerBound` and completeness when either the control function $f$ is
   strictly increasing
   (`PaperLib.FMetric.IsFMetricWith.exists_fixedPt_on_ball_of_strictMonoOn`) or the step
   inequality $f(k\varepsilon + D(x_0, g(x_0))) < f(\varepsilon) - \alpha$ is strict
   (`PaperLib.FMetric.IsFMetricWith.exists_fixedPt_on_ball_of_strict_ineq`).
3. **Metric regularity and sharpness**: `PaperLib.FMetric.hasLimsupLowerBound_dist` showing every
   metric satisfies `PaperLib.FMetric.HasLimsupLowerBound`, and
   `PaperLib.FMetric.exists_contraction_on_ball_no_fixedPt` constructing an explicit local
   $1/2$-contraction on $(-2, 2) \subset \mathbb{R}$ without a fixed point when $f \in \mathcal{F}$
   has a flat interval and the step inequality is non-strict.

## Main results

- `PaperLib.FMetric.IsFMetric.existsUnique_fixedPt_of_contraction`: unique fixed point for global
  contractions on nonempty complete $\mathcal{F}$-metric spaces.
- `PaperLib.FMetric.IsFMetric.tendsto_iterate_of_contraction`: convergence of Picard iterates to
  the unique fixed point.
- `PaperLib.FMetric.IsFMetricWith.exists_fixedPt_on_ball_of_strictMonoOn`: local ball contraction
  fixed-point theorem under strict monotonicity of the control function.
- `PaperLib.FMetric.IsFMetricWith.exists_fixedPt_on_ball_of_strict_ineq`: local ball contraction
  fixed-point theorem under a strict step inequality.
- `PaperLib.FMetric.hasLimsupLowerBound_dist`: every metric satisfies the $\limsup$ lower-bound
  property.
- `PaperLib.FMetric.exists_contraction_on_ball_no_fixedPt`: sharpness counterexample when the
  control function is not strictly increasing and the step inequality is non-strict.

## References

- M. Jleli and B. Samet, *On a new generalization of metric spaces*, J. Fixed Point Theory Appl.
  20 (2018), Art. 128, `doi:10.1007/s11784-018-0606-6`.
- S. Banach, *Sur les opérations dans les ensembles abstraits et leur application aux équations
  intégrales*, Fund. Math. 3 (1922), 133--181, `doi:10.4064/fm-3-1-133-181`.
- A. Granas and J. Dugundji, *Fixed Point Theory*, Springer Monographs in Mathematics,
  Springer-Verlag, New York, 2003, `doi:10.1007/978-0-387-21593-8`.
-/

public section

open Filter Set
open scoped Topology

namespace PaperLib.FMetric

/-! ### Banach and Local Ball Contraction Principles -/

section Contractions

variable {X : Type*}

private lemma iterate_dist_le_pow_mul {D : X → X → ℝ} (hD : IsFMetric D)
    {g : X → X} {k : ℝ} (hk0 : 0 ≤ k) (hg : ∀ x y, D (g x) (g y) ≤ k * D x y)
    (x y : X) : ∀ n : ℕ, D (g^[n] x) (g^[n] y) ≤ k ^ n * D x y
  | 0 => by simp
  | n + 1 => by
      have ih := iterate_dist_le_pow_mul hD hk0 hg x y n
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      calc
        D (g (g^[n] x)) (g (g^[n] y)) ≤ k * D (g^[n] x) (g^[n] y) := hg _ _
        _ ≤ k * (k ^ n * D x y) := mul_le_mul_of_nonneg_left ih hk0
        _ = k ^ (n + 1) * D x y := by ring

private lemma iterate_isCauchySeq_of_contraction {D : X → X → ℝ} (hD : IsFMetric D)
    {g : X → X} {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1)
    (hg : ∀ x y, D (g x) (g y) ≤ k * D x y) (x₀ : X) :
    BMetric.IsCauchySeq D (fun n ↦ g^[n] x₀) := by
  let x : ℕ → X := fun n ↦ g^[n] x₀
  have hstep : ∀ n : ℕ, D (x n) (x (n + 1)) ≤ k ^ n * D (x 0) (x 1) := by
    intro n
    simpa only [x, Function.iterate_succ_apply, Function.iterate_zero_apply] using
      iterate_dist_le_pow_mul hD hk0.le hg x₀ (g x₀) n
  obtain ⟨f, α, hf⟩ := hD
  intro ε hε
  obtain ⟨δ, hδ, hlt⟩ := hf.isControlFunction.exists_delta_lt (α := α) hε
  have h1k_pos : 0 < 1 - k := sub_pos.mpr hk1
  have htend : Tendsto (fun n : ℕ ↦ k ^ n * (D (x 0) (x 1) / (1 - k))) atTop (nhds 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hk0.le hk1).mul_const (D (x 0) (x 1) / (1 - k))
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend) δ hδ
  have hN_lt : k ^ N * (D (x 0) (x 1) / (1 - k)) < δ := by
    have hdist := hN N le_rfl
    have hnn : 0 ≤ k ^ N * (D (x 0) (x 1) / (1 - k)) :=
      mul_nonneg (pow_nonneg hk0.le N) (div_nonneg (hf.nonneg _ _) h1k_pos.le)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hdist
  have hordered : ∀ m n : ℕ, N ≤ m → m ≤ n → D (x m) (x n) < ε := by
    intro m n hm hmn
    by_cases heq : x m = x n
    · rw [heq, hf.self (x n)]
      exact hε
    · have hpos : 0 < D (x m) (x n) := hf.pos_of_ne heq
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
      have hd_pos : 1 ≤ d := by
        by_contra hd0
        have hd_eq : d = 0 := by omega
        subst hd_eq
        exact heq rfl
      let u : Fin (d + 1) → X := fun i ↦ x (m + i.val)
      have hchain : f (D (x m) (x (m + d))) ≤
          f (∑ i : Fin d, D (u ⟨i.val, by omega⟩) (u ⟨i.val + 1, by omega⟩)) + α :=
        hf.chain_le_fin (x := x m) (y := x (m + d)) (N := d + 1)
          (by omega) u rfl (by simp [u]) hpos
      set S : ℝ := ∑ i : Fin d, D (u ⟨i.val, by omega⟩) (u ⟨i.val + 1, by omega⟩)
      have hS_pos : 0 < S := by
        by_contra hle
        push Not at hle
        have hS0 : S = 0 := le_antisymm hle
          (Finset.sum_nonneg fun i _ ↦ hf.nonneg _ _)
        have hzero_all : ∀ i : Fin d,
            D (u ⟨i.val, by omega⟩) (u ⟨i.val + 1, by omega⟩) = 0 := fun i ↦
          (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ hf.nonneg _ _)).mp hS0 i
            (Finset.mem_univ i)
        have hstep_eq : ∀ j ≤ d, x (m + j) = x m := by
          intro j hj
          induction j with
          | zero => simp
          | succ j ih =>
            have hj_lt : j < d := by omega
            have hij := hf.eq_zero_iff.mp (hzero_all ⟨j, hj_lt⟩)
            have hj_eq : u ⟨j + 1, by omega⟩ = u ⟨j, by omega⟩ := hij.symm
            change x (m + (j + 1)) = x (m + j) at hj_eq
            exact hj_eq.trans (ih (by omega))
        exact heq (hstep_eq d le_rfl).symm
      have hS_le : S ≤ k ^ N * (D (x 0) (x 1) / (1 - k)) := by
        have hterm : ∀ i : Fin d,
            D (u ⟨i.val, by omega⟩) (u ⟨i.val + 1, by omega⟩) ≤
              k ^ (m + i.val) * D (x 0) (x 1) := by
          intro i
          change D (x (m + i.val)) (x (m + i.val + 1)) ≤ k ^ (m + i.val) * D (x 0) (x 1)
          exact hstep (m + i.val)
        have hsum1 : S ≤ ∑ i : Fin d, k ^ (m + i.val) * D (x 0) (x 1) :=
          Finset.sum_le_sum fun i _ ↦ hterm i
        have hsum2 : (∑ i : Fin d, k ^ (m + i.val) * D (x 0) (x 1)) =
            k ^ m * (∑ i ∈ Finset.range d, k ^ i) * D (x 0) (x 1) := by
          rw [← Fin.sum_univ_eq_sum_range (fun i ↦ k ^ i), Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [pow_add]
        have hgeom_mul : ∀ n : ℕ, (∑ i ∈ Finset.range n, k ^ i) * (1 - k) = 1 - k ^ n := by
          intro n
          induction n with
          | zero => simp
          | succ n ih =>
            rw [Finset.sum_range_succ, add_mul, ih]
            ring
        have hgeom : (∑ i ∈ Finset.range d, k ^ i) ≤ 1 / (1 - k) := by
          rw [le_div_iff₀ h1k_pos]
          have hpow_nn : 0 ≤ k ^ d := pow_nonneg hk0.le d
          linarith [hgeom_mul d]
        have hpow_le : k ^ m ≤ k ^ N := pow_le_pow_of_le_one hk0.le hk1.le hm
        have hDx_nn : 0 ≤ D (x 0) (x 1) := hf.nonneg _ _
        have hmul1 : k ^ m * (∑ i ∈ Finset.range d, k ^ i) * D (x 0) (x 1) ≤
            k ^ m * (1 / (1 - k)) * D (x 0) (x 1) := by
          refine mul_le_mul_of_nonneg_right ?_ hDx_nn
          exact mul_le_mul_of_nonneg_left hgeom (pow_nonneg hk0.le m)
        have hmul2 : k ^ m * (1 / (1 - k)) * D (x 0) (x 1) ≤
            k ^ N * (1 / (1 - k)) * D (x 0) (x 1) := by
          refine mul_le_mul_of_nonneg_right ?_ hDx_nn
          exact mul_le_mul_of_nonneg_right hpow_le (one_div_nonneg.mpr h1k_pos.le)
        have heq_rhs : k ^ N * (1 / (1 - k)) * D (x 0) (x 1) =
            k ^ N * (D (x 0) (x 1) / (1 - k)) := by ring
        linarith
      have hS_lt : S < δ := hS_le.trans_lt hN_lt
      have hf_lt : f (D (x m) (x (m + d))) < f ε := by linarith [hlt hS_pos hS_lt]
      exact hf.isControlFunction.lt_of_lt_of_pos hε hf_lt
  refine ⟨N, fun m hm n hn ↦ ?_⟩
  rcases le_total m n with hmn | hnm
  · exact hordered m n hm hmn
  · rw [hf.symm (x m) (x n)]
    exact hordered n m hn hnm

private lemma isFixedPt_of_convergesTo_iterate {D : X → X → ℝ} (hD : IsFMetric D)
    {g : X → X} {k : ℝ} (hk0 : 0 < k) (hg : ∀ x y, D (g x) (g y) ≤ k * D x y)
    {x₀ xStar : X} (hx : BMetric.ConvergesTo D (fun n ↦ g^[n] x₀) xStar) :
    g xStar = xStar := by
  by_contra hne
  obtain ⟨f, α, hf⟩ := hD
  have hpos : 0 < D (g xStar) xStar := hf.pos_of_ne hne
  let t : ℕ → ℝ := fun n ↦ k * D (g^[n] x₀) xStar + D (g^[n + 1] x₀) xStar
  have ht_pos : ∀ n, 0 < t n := by
    intro n
    by_contra hle
    push Not at hle
    have hk_nn : 0 ≤ k * D (g^[n] x₀) xStar := mul_nonneg hk0.le (hf.nonneg _ _)
    have hd_nn : 0 ≤ D (g^[n + 1] x₀) xStar := hf.nonneg _ _
    have h1 : k * D (g^[n] x₀) xStar = 0 := le_antisymm (by linarith) hk_nn
    have h2 : D (g^[n + 1] x₀) xStar = 0 := le_antisymm (by linarith) hd_nn
    have hdn : D (g^[n] x₀) xStar = 0 := (mul_eq_zero.mp h1).resolve_left hk0.ne'
    have hxn : g^[n] x₀ = xStar := hf.eq_zero_iff.mp hdn
    have hxsucc : g^[n + 1] x₀ = xStar := hf.eq_zero_iff.mp h2
    rw [Function.iterate_succ_apply', hxn] at hxsucc
    exact hne hxsucc
  have hbound : ∀ n, f (D (g xStar) xStar) ≤ f (t n) + α := by
    intro n
    have hstep_pos : 0 < D (g xStar) (g^[n + 1] x₀) + D (g^[n + 1] x₀) xStar := by
      by_contra hle
      push Not at hle
      have h1 : D (g xStar) (g^[n + 1] x₀) = 0 :=
        le_antisymm (by linarith [hf.nonneg (g^[n + 1] x₀) xStar]) (hf.nonneg _ _)
      have h2 : D (g^[n + 1] x₀) xStar = 0 :=
        le_antisymm (by linarith [hf.nonneg (g xStar) (g^[n + 1] x₀)]) (hf.nonneg _ _)
      exact hne ((hf.eq_zero_iff.mp h1).trans (hf.eq_zero_iff.mp h2))
    have hstep_le : D (g xStar) (g^[n + 1] x₀) + D (g^[n + 1] x₀) xStar ≤ t n := by
      have hcon : D (g xStar) (g^[n + 1] x₀) ≤ k * D (g^[n] x₀) xStar := by
        rw [Function.iterate_succ_apply', ← hf.symm xStar (g^[n] x₀)]
        exact hg xStar (g^[n] x₀)
      linarith
    have htri := hf.triangle (g xStar) xStar (g^[n + 1] x₀) hpos
    have hmono := hf.isControlFunction.le_of_le hstep_pos hstep_le
    linarith
  have ht0 : Tendsto t atTop (nhds 0) := by
    have h1 : Tendsto (fun n ↦ D (g^[n] x₀) xStar) atTop (nhds 0) :=
      BMetric.convergesTo_iff.mp hx
    have h2 : Tendsto (fun n ↦ D (g^[n + 1] x₀) xStar) atTop (nhds 0) :=
      BMetric.convergesTo_iff.mp (hx.shift 1)
    simpa only [t, mul_zero, add_zero] using (tendsto_const_nhds.mul h1).add h2
  have hbot : Tendsto (f ∘ t) atTop atBot :=
    hf.isControlFunction.tendsto_atBot_of_tendsto_zero ht_pos ht0
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (hbot.eventually (eventually_lt_atBot (f (D (g xStar) xStar) - α)))
  have hN' : f (t N) < f (D (g xStar) xStar) - α := hN N le_rfl
  linarith [hbound N, hN']

/-- Banach fixed-point theorem on $\mathcal{F}$-metric spaces: every contraction $g \colon X \to X$
with constant $k \in (0, 1)$ on a nonempty complete $\mathcal{F}$-metric space $(X, D)$ admits a
unique fixed point. -/
theorem IsFMetric.existsUnique_fixedPt_of_contraction {X : Type*} [Nonempty X]
    {D : X → X → ℝ} (hD : IsFMetric D) (hc : BMetric.IsComplete D)
    {g : X → X} {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1)
    (hg : ∀ x y, D (g x) (g y) ≤ k * D x y) :
    ∃! xStar : X, g xStar = xStar := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have hcauchy := iterate_isCauchySeq_of_contraction hD hk0 hk1 hg x₀
  obtain ⟨xStar, hxStar⟩ := hc (fun n ↦ g^[n] x₀) hcauchy
  have hfix : g xStar = xStar := isFixedPt_of_convergesTo_iterate hD hk0 hg hxStar
  refine ⟨xStar, hfix, fun y hy ↦ ?_⟩
  by_contra hne
  have hpos : 0 < D y xStar := hD.pos_of_ne hne
  have hle : D y xStar ≤ k * D y xStar := by
    calc
      D y xStar = D (g y) (g xStar) := by rw [hy, hfix]
      _ ≤ k * D y xStar := hg y xStar
  nlinarith

/-- Convergence of Picard iterates: for every contraction $g \colon X \to X$ with constant
$k \in (0, 1)$ on a nonempty complete $\mathcal{F}$-metric space $(X, D)$ and fixed point $x^*$,
every Picard orbit $(g^n(x_0))_{n \in \mathbb{N}}$ converges to $x^*$. -/
theorem IsFMetric.tendsto_iterate_of_contraction {X : Type*}
    {D : X → X → ℝ} (hD : IsFMetric D) (hc : BMetric.IsComplete D)
    {g : X → X} {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1)
    (hg : ∀ x y, D (g x) (g y) ≤ k * D x y)
    {xStar : X} (hxStar : g xStar = xStar) (x₀ : X) :
    BMetric.ConvergesTo D (fun n ↦ g^[n] x₀) xStar := by
  obtain ⟨p, hp⟩ := hc (fun n ↦ g^[n] x₀)
    (iterate_isCauchySeq_of_contraction hD hk0 hk1 hg x₀)
  have hp_fix : g p = p := isFixedPt_of_convergesTo_iterate hD hk0 hg hp
  have hp_eq : p = xStar := by
    by_contra hne
    have hpos : 0 < D p xStar := hD.pos_of_ne hne
    have hle : D p xStar ≤ k * D p xStar := by
      calc
        D p xStar = D (g p) (g xStar) := by rw [hp_fix, hxStar]
        _ ≤ k * D p xStar := hg p xStar
    nlinarith
  rwa [← hp_eq]

private theorem exists_fixedPt_on_ball_aux
    {X : Type*} {f : ℝ → ℝ} {α : ℝ} {D : X → X → ℝ}
    (hD : IsFMetricWith f α D)
    (hlim : HasLimsupLowerBound D) (hc : BMetric.IsComplete D)
    (x₀ : X) {r : ℝ} (hr : 0 < r) (g : BMetric.bBall D x₀ r → X)
    {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1)
    (hg : ∀ x y : BMetric.bBall D x₀ r, D (g x) (g y) ≤ k * D x.val y.val)
    {ε : ℝ} (hε0 : 0 < ε) (hεr : ε < r)
    (hstep_imp : ∀ t : ℝ, 0 < t →
      f t ≤ f (k * ε + D x₀ (g ⟨x₀, BMetric.mem_bBall_iff.mpr (by rw [hD.self]; exact hr)⟩)) + α →
      t ≤ ε) :
    ∃ x : BMetric.bBall D x₀ r, g x = x.val := by
  let Y : Set X := closedBall D x₀ ε
  have hY_sub : Y ⊆ BMetric.bBall D x₀ r := closedBall_subset_bBall hεr
  have hY_ne : Nonempty Y := ⟨⟨x₀, mem_closedBall_self hD.isFMetric x₀ hε0.le⟩⟩
  have hY_closed : @IsClosed X (BMetric.inducedTopology D) Y :=
    hD.isFMetric.isClosed_closedBall hlim x₀ hε0
  have hY_complete : BMetric.IsComplete (fun x y : Y ↦ D x.val y.val) :=
    hD.isFMetric.isComplete_subtype_of_isClosed hc hY_closed
  have hY_fmetric : IsFMetric (fun x y : Y ↦ D x.val y.val) := hD.isFMetric.subtype Y
  let x₀B : BMetric.bBall D x₀ r :=
    ⟨x₀, BMetric.mem_bBall_iff.mpr (by rw [hD.self]; exact hr)⟩
  have hg_maps : ∀ x : Y, g ⟨x.val, hY_sub x.property⟩ ∈ Y := by
    intro x
    rw [mem_closedBall_iff]
    rcases (hD.nonneg x₀ (g ⟨x.val, hY_sub x.property⟩)).eq_or_lt with hzero | hpos
    · exact hzero ▸ hε0.le
    · have hsum_pos : 0 < D x₀ (g x₀B) + D (g x₀B) (g ⟨x.val, hY_sub x.property⟩) := by
        by_contra hle
        push Not at hle
        have h1 : D x₀ (g x₀B) = 0 :=
          le_antisymm (by linarith [hD.nonneg (g x₀B) (g ⟨x.val, hY_sub x.property⟩)])
              (hD.nonneg _ _)
        have h2 : D (g x₀B) (g ⟨x.val, hY_sub x.property⟩) = 0 :=
          le_antisymm (by linarith [hD.nonneg x₀ (g x₀B)]) (hD.nonneg _ _)
        have heq : x₀ = g ⟨x.val, hY_sub x.property⟩ :=
          (hD.eq_zero_iff.mp h1).trans (hD.eq_zero_iff.mp h2)
        rw [← heq, hD.self x₀] at hpos
        exact lt_irrefl 0 hpos
      have hcon : D (g x₀B) (g ⟨x.val, hY_sub x.property⟩) ≤ k * ε := by
        calc
          D (g x₀B) (g ⟨x.val, hY_sub x.property⟩) ≤ k * D x₀ x.val :=
              hg x₀B ⟨x.val, hY_sub x.property⟩
          _ ≤ k * ε := mul_le_mul_of_nonneg_left x.property hk0.le
      have hsum_le : D x₀ (g x₀B) + D (g x₀B) (g ⟨x.val, hY_sub x.property⟩) ≤
          k * ε + D x₀ (g x₀B) := by linarith
      have htri := hD.triangle x₀ (g ⟨x.val, hY_sub x.property⟩) (g x₀B) hpos
      have hmono := hD.isControlFunction.le_of_le hsum_pos hsum_le
      exact hstep_imp (D x₀ (g ⟨x.val, hY_sub x.property⟩)) hpos (by linarith)
  let gY : Y → Y := fun x ↦ ⟨g ⟨x.val, hY_sub x.property⟩, hg_maps x⟩
  have hgY : ∀ x y : Y, D (gY x).val (gY y).val ≤ k * D x.val y.val :=
    fun x y ↦ hg ⟨x.val, hY_sub x.property⟩ ⟨y.val, hY_sub y.property⟩
  obtain ⟨xStar, hxStar, _⟩ :=
    hY_fmetric.existsUnique_fixedPt_of_contraction hY_complete hk0 hk1 hgY
  exact ⟨⟨xStar.val, hY_sub xStar.property⟩, congrArg Subtype.val hxStar⟩

/-- Local ball contraction principle under strict monotonicity of the control function $f$: if
$f$ is strictly increasing on $(0, +\infty)$, $D$ satisfies the $\limsup$ lower-bound property,
$(X, D)$ is complete, $g \colon B_D(x_0, r) \to X$ is a $k$-contraction ($0 < k < 1$), and
$f(k\varepsilon + D(x_0, g(x_0))) \le f(\varepsilon) - \alpha$ for some $\varepsilon \in (0, r)$,
then $g$ has a fixed point in $B_D(x_0, r)$. -/
theorem IsFMetricWith.exists_fixedPt_on_ball_of_strictMonoOn
    {X : Type*} {f : ℝ → ℝ} {α : ℝ} {D : X → X → ℝ}
    (hD : IsFMetricWith f α D) (hf_strict : StrictMonoOn f (Ioi 0))
    (hlim : HasLimsupLowerBound D) (hc : BMetric.IsComplete D)
    (x₀ : X) {r : ℝ} (hr : 0 < r) (g : BMetric.bBall D x₀ r → X)
    {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1)
    (hg : ∀ x y : BMetric.bBall D x₀ r, D (g x) (g y) ≤ k * D x.val y.val)
    {ε : ℝ} (hε0 : 0 < ε) (hεr : ε < r)
    (hstep : f (k * ε + D x₀ (g ⟨x₀, BMetric.mem_bBall_iff.mpr (by rw [hD.self]; exact hr)⟩)) ≤
      f ε - α) :
    ∃ x : BMetric.bBall D x₀ r, g x = x.val := by
  refine exists_fixedPt_on_ball_aux hD hlim hc x₀ hr g hk0 hk1 hg hε0 hεr fun t ht hft ↦ ?_
  by_contra hlt
  push Not at hlt
  have hlt_f : f ε < f t := hf_strict hε0 ht hlt
  linarith

/-- Local ball contraction principle under a strict step inequality: if $D$ satisfies the $\limsup$
lower-bound property, $(X, D)$ is complete, $g \colon B_D(x_0, r) \to X$ is a $k$-contraction
($0 < k < 1$), and $f(k\varepsilon + D(x_0, g(x_0))) < f(\varepsilon) - \alpha$ for some
$\varepsilon \in (0, r)$ (without requiring $f$ to be strictly increasing), then $g$ has a fixed
point in $B_D(x_0, r)$. -/
theorem IsFMetricWith.exists_fixedPt_on_ball_of_strict_ineq
    {X : Type*} {f : ℝ → ℝ} {α : ℝ} {D : X → X → ℝ}
    (hD : IsFMetricWith f α D)
    (hlim : HasLimsupLowerBound D) (hc : BMetric.IsComplete D)
    (x₀ : X) {r : ℝ} (hr : 0 < r) (g : BMetric.bBall D x₀ r → X)
    {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1)
    (hg : ∀ x y : BMetric.bBall D x₀ r, D (g x) (g y) ≤ k * D x.val y.val)
    {ε : ℝ} (hε0 : 0 < ε) (hεr : ε < r)
    (hstep : f (k * ε + D x₀ (g ⟨x₀, BMetric.mem_bBall_iff.mpr (by rw [hD.self]; exact hr)⟩)) <
      f ε - α) :
    ∃ x : BMetric.bBall D x₀ r, g x = x.val := by
  refine exists_fixedPt_on_ball_aux hD hlim hc x₀ hr g hk0 hk1 hg hε0 hεr fun t _ hft ↦ ?_
  have hlt_f : f t < f ε := by linarith
  exact (hD.isControlFunction.lt_of_lt_of_pos hε0 hlt_f).le

private noncomputable def ballCounterControl (t : ℝ) : ℝ :=
  min (1 - 1 / t) 0 + max (t - 2) 0

private lemma isControlFunction_ballCounterControl :
    IsControlFunction ballCounterControl := by
  refine isControlFunction_iff_tendsto_nhdsWithin.mpr ⟨fun a ha b _ hab ↦ ?_, ?_⟩
  · have h1 : 1 - 1 / a ≤ 1 - 1 / b := by
      have hdiv : 1 / b ≤ 1 / a := one_div_le_one_div_of_le ha hab
      linarith
    exact add_le_add (min_le_min_right 0 h1) (max_le_max_right 0 (by linarith))
  · rw [tendsto_atBot]
    intro C
    have hCpos : (0 : ℝ) < |C| + 2 := add_pos_of_nonneg_of_pos (abs_nonneg C) (by norm_num)
    let δ : ℝ := min 1 (1 / (|C| + 2))
    have hδ : 0 < δ := lt_min zero_lt_one (one_div_pos.mpr hCpos)
    have hmem : Ioo (0 : ℝ) δ ∈ nhdsWithin (0 : ℝ) (Ioi 0) := by
      rw [← Ioi_inter_Iio]
      exact inter_mem_nhdsWithin (Ioi 0) (Iio_mem_nhds hδ)
    refine Filter.mem_of_superset hmem fun t ⟨ht0, htδ⟩ ↦ ?_
    have ht1 : t < 1 := lt_of_lt_of_le htδ (min_le_left _ _)
    have ht2 : t < 1 / (|C| + 2) := lt_of_lt_of_le htδ (min_le_right _ _)
    have hmax : max (t - 2) 0 = 0 := max_eq_right (by linarith)
    have hmul : t * (|C| + 2) < 1 := by
      have h := (lt_div_iff₀ hCpos).mp ht2
      linarith
    have hrecip : |C| + 2 < 1 / t := (lt_div_iff₀ ht0).mpr (by linarith)
    have hC : -C ≤ |C| := neg_le_abs C
    have hmin : min (1 - 1 / t) 0 ≤ 1 - 1 / t := min_le_left _ _
    change ballCounterControl t ≤ C
    dsimp only [ballCounterControl]
    linarith

/-- On any metric space $X$, `dist` satisfies `PaperLib.FMetric.HasLimsupLowerBound`. -/
theorem hasLimsupLowerBound_dist [MetricSpace X] :
    HasLimsupLowerBound (dist : X → X → ℝ) := by
  refine (hasLimsupLowerBound_iff_real (fun _ _ ↦ dist_nonneg)).mpr
    fun x l hx y _ ↦ ?_
  have hlim_x : Tendsto x atTop (nhds l) := BMetric.convergesTo_dist_iff.mp hx
  have hlim_dist : Tendsto (fun n ↦ dist (x n) y) atTop (nhds (dist l y)) :=
    hlim_x.dist tendsto_const_nhds
  exact hlim_dist.limsup_eq.symm.le

private lemma hasLimsupLowerBound_real_abs :
    HasLimsupLowerBound (fun x y : ℝ ↦ |x - y|) := by
  have heq : (fun x y : ℝ ↦ |x - y|) = (dist : ℝ → ℝ → ℝ) :=
    funext fun x ↦ funext fun y ↦ (Real.dist_eq x y).symm
  rw [heq]
  exact hasLimsupLowerBound_dist

private lemma isComplete_real_abs :
    BMetric.IsComplete (fun x y : ℝ ↦ |x - y|) := by
  have heq : (fun x y : ℝ ↦ |x - y|) = (dist : ℝ → ℝ → ℝ) :=
    funext fun x ↦ funext fun y ↦ (Real.dist_eq x y).symm
  rw [heq]
  exact BMetric.isComplete_dist_iff.mpr inferInstance

/-- Sharpness counterexample on $(\mathbb{R}, |x - y|)$: when the control function $f$ is only
nondecreasing (not strictly increasing on $(0, +\infty)$) and the step inequality is non-strict
($\le$), a local contraction on an open ball $B_D(x_0, r)$ need not admit a fixed point. -/
theorem exists_contraction_on_ball_no_fixedPt :
    ∃ (f : ℝ → ℝ) (α x₀ r k ε : ℝ)
      (g : BMetric.bBall (fun x y : ℝ ↦ |x - y|) x₀ r → ℝ),
      IsFMetricWith f α (fun x y : ℝ ↦ |x - y|) ∧
      HasLimsupLowerBound (fun x y : ℝ ↦ |x - y|) ∧
      BMetric.IsComplete (fun x y : ℝ ↦ |x - y|) ∧
      0 < r ∧ 0 < k ∧ k < 1 ∧
      (∀ x y : BMetric.bBall (fun x y : ℝ ↦ |x - y|) x₀ r,
        |g x - g y| ≤ k * |x.val - y.val|) ∧
      0 < ε ∧ ε < r ∧
      (∀ hx₀ : x₀ ∈ BMetric.bBall (fun x y : ℝ ↦ |x - y|) x₀ r,
        f (k * ε + |x₀ - g ⟨x₀, hx₀⟩|) ≤ f ε - α) ∧
      ¬ ∃ x : BMetric.bBall (fun x y : ℝ ↦ |x - y|) x₀ r, g x = x.val := by
  let D : ℝ → ℝ → ℝ := fun x y ↦ |x - y|
  let g : BMetric.bBall D 0 2 → ℝ := fun x ↦ x.val / 2 + 1
  have hD : IsFMetricWith ballCounterControl 0 D := by
    refine ⟨isControlFunction_ballCounterControl, le_rfl, fun x y ↦ abs_nonneg _,
      fun x y ↦ abs_eq_zero.trans sub_eq_zero, fun x y ↦ abs_sub_comm _ _,
      fun x y zs hxy ↦ ?_⟩
    have hD_dist : D = (dist : ℝ → ℝ → ℝ) :=
      funext fun u ↦ funext fun v ↦ (Real.dist_eq u v).symm
    have hchain : D x y ≤ PaperLib.QuasiUniformity.chainSum D x zs y := by
      rw [hD_dist]
      simpa only [one_mul] using
        (PaperLib.QuasiUniformity.isQuasiPseudometricType_dist (X := ℝ)).chain_le x y zs
    have hle := isControlFunction_ballCounterControl.le_of_le hxy hchain
    linarith
  refine ⟨ballCounterControl, 0, 0, 2, 1 / 2, 1, g, hD, hasLimsupLowerBound_real_abs,
    isComplete_real_abs, by norm_num, by norm_num, by norm_num, fun x y ↦ ?_,
    by norm_num, by norm_num, fun hx₀ ↦ ?_, ?_⟩
  · have heq : |(x.val / 2 + 1) - (y.val / 2 + 1)| = (1 / 2 : ℝ) * |x.val - y.val| := by
      have hsub : (x.val / 2 + 1) - (y.val / 2 + 1) = (1 / 2 : ℝ) * (x.val - y.val) := by ring
      rw [hsub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    change |(x.val / 2 + 1) - (y.val / 2 + 1)| ≤ (1 / 2 : ℝ) * |x.val - y.val|
    exact heq.le
  · have hg0 : g ⟨0, hx₀⟩ = 1 := by
      change (0 : ℝ) / 2 + 1 = 1
      norm_num
    rw [hg0]
    dsimp only [ballCounterControl]
    norm_num
  · rintro ⟨⟨x, hx⟩, hfix⟩
    change x / 2 + 1 = x at hfix
    have hx2 : x = 2 := by linarith
    rw [BMetric.mem_bBall_iff] at hx
    change |(0 : ℝ) - x| < 2 at hx
    rw [hx2] at hx
    norm_num at hx

end Contractions

end PaperLib.FMetric
