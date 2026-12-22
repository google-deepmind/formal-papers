module

public import PaperLib.Dynamics.Flow.CompleteLyapunov.SmoothApprox

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Order.Lattice
import TauCeti.Analysis.SpecialFunctions.SmoothTransition

/-!
# Conley Separation and Smooth Pair Lyapunov Functions on Open Domains

This module constructs smooth pair Lyapunov functions separating points outside the chain-recurrent
set $\mathcal{R}_X$ and pairs of non-chain-equivalent points inside $\mathcal{R}_X$ for any
complete $C^1$ autonomous vector field $X$ on an open subset $U \subseteq E$ of a
finite-dimensional real inner product space, under standard Lean axioms:

1. **Strict local gauge chains and non-equivalence dichotomy**:
   `ODE.exists_strictLocalGaugeChain_to_localFlow_of_isChainRecurrentOn` proves that any chain
   recurrent point reaches every point on its two-sided orbit by strict $(\varepsilon, T)$-chains
   for any prescribed $T > 0$ and continuous positive gauge $\varepsilon : U \to (0, \infty)$;
   `ODE.chainTransitiveRelOn_not_dichotomy` extracts a directed strict chain obstruction between
   any two non-chain-equivalent points of $\mathcal{R}_X$.
2. **Strict forward-reachable sets and trapping neighborhoods**:
   `ODE.strictForwardReachableOn`, openness (`ODE.isOpen_strictForwardReachableOn`), eventual
   trapping from closure (`ODE.localFlow_mem_strictForwardReachableOn_of_mem_closure`), and gauge
   shrinking for closed separation (`ODE.exists_strictForwardReachableOn_notMem_closure`).
3. **Component constancy of $\{0, 1\}$-valued-on-$\mathcal{R}_X$ Lyapunov functions**:
   `ODE.IsLyapunovOn.eq_of_chainTransitiveRelOn_of_image_subset_zero_one` shows that any
   $C^1$-Lyapunov function strictly decreasing along orbits whenever $\beta \in (0, 1)$ and
   mapping $\mathcal{R}_X$ into $\{0, 1\}$ is constant on every chain-transitive component.
4. **Smooth pair Lyapunov existence**:
   `ODE.exists_pairLyapunovOn_of_notMem_chainRecurrentSetOn` and
   `ODE.exists_pairLyapunovOn_of_not_chainTransitiveRelOn` produce $C^\infty$-Lyapunov functions
   $\beta \in C^\infty(U, [0, 1])$ constant on chain-transitive components with
   $\beta(\mathcal{R}_X) \subseteq \{0, 1\}$, $\nabla \beta|_{\mathcal{R}_X} \equiv 0$, and either
   $\dot{\beta}_X(p) < 0$ (off $\mathcal{R}_X$) or $|\beta(q_1) - \beta(q_2)| = 1$ (on
   non-equivalent pairs).

## Main declarations

* `ODE.exists_strictLocalGaugeChain_to_localFlow_of_isChainRecurrentOn`,
  `ODE.chainTransitiveRelOn_not_dichotomy`
* `ODE.strictForwardReachableOn`, `ODE.isOpen_strictForwardReachableOn`,
  `ODE.localFlow_mem_strictForwardReachableOn_of_mem_closure`,
  `ODE.exists_strictForwardReachableOn_notMem_closure`
* `ODE.IsLyapunovOn.eq_of_chainTransitiveRelOn_of_image_subset_zero_one`
* `ODE.exists_pairLyapunovOn_of_notMem_chainRecurrentSetOn`,
  `ODE.exists_pairLyapunovOn_of_not_chainTransitiveRelOn`

## References

* Peter Giesl, Sigurdur Hafstein, Stefan Suhr, *Existence of complete Lyapunov functions with
  prescribed orbital derivative*, arXiv:2107.00634 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Function InnerProductSpace MeasureTheory Metric Real Set TopologicalSpace
open scoped ContDiff Gradient Interval RealInnerProductSpace Topology

namespace ODE

/-! ### Part 1: Strict-jump chains, dichotomy, and strict forward-reachable sets -/

section StrictReachable

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A chain-recurrent point $p \in \mathcal{R}_X$ on an open set $U$ can reach any point
`localFlow U X s p` on its two-sided orbit by a strict $(\varepsilon, T)$-chain for any
prescribed $T > 0$ and continuous positive gauge $\varepsilon : U \to (0, \infty)$. -/
theorem exists_strictLocalGaugeChain_to_localFlow_of_isChainRecurrentOn [CompleteSpace E]
    {U : Set E} (hU : IsOpen U) {X : E → E} (hX : ContDiffOn ℝ 1 X U) (hc : IsCompleteOn U X)
    {p : E} (hp : p ∈ chainRecurrentSetOn U X) {T : ℝ} (hT : 0 < T) (s : ℝ)
    {ε : E → ℝ} (hε_cont : ContinuousOn ε U) (hε_pos : ∀ x ∈ U, 0 < ε x) :
    ∃ (m : ℕ) (pts : ℕ → E) (times : ℕ → ℝ), 1 ≤ m ∧ (∀ i ≤ m, pts i ∈ U) ∧
      (∀ i < m, T ≤ times i ∧ (∀ r ∈ Icc 0 (times i), (r, pts i) ∈ localFlowDomain U X) ∧
        dist (localFlow U X (times i) (pts i)) (pts (i + 1)) <
          ε (localFlow U X (times i) (pts i))) ∧
      pts 0 = p ∧ pts m = localFlow U X s p := by
  have hp_cr_on : IsChainRecurrentOn U X p := mem_chainRecurrentSetOn_iff.mp hp
  have hpU : p ∈ U := hp_cr_on.mem
  let φ := completeFlow hU hX hc
  let pU : U := ⟨p, hpU⟩
  have hp_cr : pU ∈ Flow.chainRecurrentSet φ :=
    Flow.mem_chainRecurrentSet_iff.mpr
      ((isChainRecurrentOn_iff_completeFlow hU hX hc pU).mp hp_cr_on)
  have hcont_s : ContinuousAt (fun y ↦ localFlow U X s y) p := by
    have hcd := (hc.contDiffOn_localFlow (l := 1) le_rfl hU hX).continuousOn
    have hmap : ContinuousOn (fun y ↦ (s, y)) U := continuousOn_const.prodMk continuousOn_id
    have hcomp : ContinuousOn (fun y ↦ localFlow U X s y) U :=
      hcd.comp hmap fun y hy ↦ ⟨trivial, hy⟩
    exact hcomp.continuousAt (hU.mem_nhds hpU)
  have hcont_εφ : ContinuousAt (fun y ↦ ε (localFlow U X s y)) p :=
    (hε_cont.continuousAt (hU.mem_nhds (hc.localFlow_mem s hpU))).comp hcont_s
  have hspU : localFlow U X s p ∈ U := hc.localFlow_mem s hpU
  have hpos_sp : 0 < ε (localFlow U X s p) := hε_pos _ hspU
  obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.eventually_nhds_iff.mp
    (hcont_s.eventually (ball_mem_nhds (localFlow U X s p) (half_pos hpos_sp)))
  obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.eventually_nhds_iff.mp
    (hcont_εφ.eventually (lt_mem_nhds (half_lt_self hpos_sp)))
  let η : ℝ := min δ₁ δ₂ / 2
  have hη : 0 < η := half_pos (lt_min hδ₁ hδ₂)
  let ε' : E → ℝ := fun x ↦ min (ε x / 2) η
  have hε'_cont : ContinuousOn ε' U := (hε_cont.div_const 2).inf continuousOn_const
  have hε'_pos : ∀ x ∈ U, 0 < ε' x := fun x hx ↦ lt_min (half_pos (hε_pos x hx)) hη
  let T₁ : ℝ := T + |s| + 1
  have hT₁ : 0 < T₁ := by dsimp only [T₁]; linarith [abs_nonneg s]
  obtain ⟨m, pts, times, hch, h0, hm⟩ :=
    (isChainRecurrentOn_iff.mp hp_cr_on).2 T₁ hT₁ ε' hε'_cont hε'_pos
  let pts' : ℕ → E := fun i ↦ if i = m then localFlow U X s p else pts i
  let times' : ℕ → ℝ := fun i ↦ if i = m - 1 then times (m - 1) + s else times i
  refine ⟨m, pts', times', hch.one_le, fun i hi ↦ ?_, fun i hi ↦ ?_, ?_, ?_⟩
  · dsimp only [pts']
    split_ifs
    · exact hspU
    · exact hch.pts_mem hi
  · by_cases hi_pre : i = m - 1
    · subst hi_pre
      have hsucc : m - 1 + 1 = m := by have := hch.one_le; omega
      have hne_m : m - 1 ≠ m := by have := hch.one_le; omega
      simp only [times', ↓reduceIte, pts', hne_m, hsucc]
      have hτ_pre : T₁ ≤ times (m - 1) := hch.le_time (by omega)
      refine ⟨by dsimp only [T₁] at hτ_pre; linarith [neg_le_abs s],
        fun r _ ↦ (isCompleteOn_iff.mp hc) _ (hch.pts_mem (by omega)) r, ?_⟩
      let w : E := localFlow U X (times (m - 1)) (pts (m - 1))
      have hw_dist : dist w p ≤ η := by
        have hstep := hch.dist_le (i := m - 1) (by omega)
        change dist (localFlow U X (times (m - 1)) (pts (m - 1))) (pts (m - 1 + 1)) ≤ _ at hstep
        rw [hsucc, hm] at hstep
        exact hstep.trans (min_le_right _ _)
      have hw_lt₁ : dist w p < δ₁ :=
        hw_dist.trans_lt (by dsimp only [η]; linarith [min_le_left δ₁ δ₂])
      have hw_lt₂ : dist w p < δ₂ :=
        hw_dist.trans_lt (by dsimp only [η]; linarith [min_le_right δ₁ δ₂])
      have hflow_pre : localFlow U X (times (m - 1) + s) (pts (m - 1)) = localFlow U X s w := by
        dsimp only [w]
        rw [hc.localFlow_add hU hX (times (m - 1)) s (hch.pts_mem (by omega))]
      rw [hflow_pre]
      exact (hball₁ hw_lt₁).trans (hball₂ hw_lt₂)
    · have hi_ne_m : i ≠ m := hi.ne
      have hi1_ne_m : i + 1 ≠ m := by omega
      simp only [times', hi_pre, ↓reduceIte, pts', hi_ne_m, hi1_ne_m]
      refine ⟨(by dsimp only [T₁]; linarith [abs_nonneg s] : T ≤ T₁).trans (hch.le_time hi),
        fun r _ ↦ (isCompleteOn_iff.mp hc) _ (hch.pts_mem hi.le) r, ?_⟩
      have hstep := hch.dist_le hi
      have hmem_fl : localFlow U X (times i) (pts i) ∈ U :=
        hc.localFlow_mem (times i) (hch.pts_mem hi.le)
      exact hstep.trans_lt ((min_le_left _ _).trans_lt (half_lt_self (hε_pos _ hmem_fl)))
  · have h0_ne_m : (0 : ℕ) ≠ m := (Nat.pos_of_ne_zero (by have := hch.one_le; omega)).ne
    simp [pts', h0_ne_m, h0]
  · simp [pts']

/-- Set of points $y \in U$ reachable from $p$ by a strict $(\varepsilon, T)$-local gauge chain on
$U$ under $X$. -/
def strictForwardReachableOn (U : Set E) (X : E → E) (ε : E → ℝ) (T : ℝ) (p : E) : Set E :=
  {y ∈ U | ∃ (m : ℕ) (pts : ℕ → E) (times : ℕ → ℝ), 1 ≤ m ∧ (∀ i ≤ m, pts i ∈ U) ∧
    (∀ i < m, T ≤ times i ∧ (∀ s ∈ Icc 0 (times i), (s, pts i) ∈ localFlowDomain U X) ∧
      dist (localFlow U X (times i) (pts i)) (pts (i + 1)) <
        ε (localFlow U X (times i) (pts i))) ∧
    pts 0 = p ∧ pts m = y}

/-- Definitional expansion of `ODE.strictForwardReachableOn`. -/
lemma strictForwardReachableOn_def (U : Set E) (X : E → E) (ε : E → ℝ) (T : ℝ) (p : E) :
    strictForwardReachableOn U X ε T p =
      {y ∈ U | ∃ (m : ℕ) (pts : ℕ → E) (times : ℕ → ℝ), 1 ≤ m ∧ (∀ i ≤ m, pts i ∈ U) ∧
        (∀ i < m, T ≤ times i ∧ (∀ s ∈ Icc 0 (times i), (s, pts i) ∈ localFlowDomain U X) ∧
          dist (localFlow U X (times i) (pts i)) (pts (i + 1)) <
            ε (localFlow U X (times i) (pts i))) ∧
        pts 0 = p ∧ pts m = y} := by rfl

/-- Membership characterization for `ODE.strictForwardReachableOn`. -/
@[simp, grind =]
lemma mem_strictForwardReachableOn_iff {U : Set E} {X : E → E} {ε : E → ℝ} {T : ℝ} {p y : E} :
    y ∈ strictForwardReachableOn U X ε T p ↔
      y ∈ U ∧ ∃ (m : ℕ) (pts : ℕ → E) (times : ℕ → ℝ), 1 ≤ m ∧ (∀ i ≤ m, pts i ∈ U) ∧
        (∀ i < m, T ≤ times i ∧ (∀ s ∈ Icc 0 (times i), (s, pts i) ∈ localFlowDomain U X) ∧
          dist (localFlow U X (times i) (pts i)) (pts (i + 1)) <
            ε (localFlow U X (times i) (pts i))) ∧
        pts 0 = p ∧ pts m = y := Iff.rfl

/-- `ODE.strictForwardReachableOn U X ε T p` is contained in $U$. -/
theorem strictForwardReachableOn_subset (U : Set E) (X : E → E) (ε : E → ℝ) (T : ℝ) (p : E) :
    strictForwardReachableOn U X ε T p ⊆ U :=
  fun _ hy ↦ hy.1

/-- Dichotomy for non-chain-equivalent points $q_1, q_2 \in \mathcal{R}_X$: for $T = 1$, either
some continuous positive gauge blocks strict $(ε, 1)$-chains from $q_1$ to $q_2$, or some
continuous positive gauge blocks strict $(ε, 1)$-chains from $q_2$ to $q_1$. -/
theorem chainTransitiveRelOn_not_dichotomy {U : Set E} {X : E → E}
    {q₁ q₂ : E} (hq₁ : q₁ ∈ chainRecurrentSetOn U X) (hq₂ : q₂ ∈ chainRecurrentSetOn U X)
    (hnot : ¬ ChainTransitiveRelOn U X q₁ q₂) :
    (∃ ε : E → ℝ, ContinuousOn ε U ∧ (∀ x ∈ U, 0 < ε x) ∧
        q₂ ∉ strictForwardReachableOn U X ε 1 q₁) ∨
      (∃ ε : E → ℝ, ContinuousOn ε U ∧ (∀ x ∈ U, 0 < ε x) ∧
        q₁ ∉ strictForwardReachableOn U X ε 1 q₂) := by
  by_contra hboth
  push Not at hboth
  rcases hboth with ⟨h12, h21⟩
  apply hnot
  refine (chainTransitiveRelOn_iff_strict).mpr ⟨mem_chainRecurrentSetOn_iff.mp hq₁,
    mem_chainRecurrentSetOn_iff.mp hq₂, 1, one_pos, fun ε hε_cont hε_pos ↦ ?_⟩
  obtain ⟨-, m₁, pts₁, times₁, hm₁, hpts₁, hsteps₁, h0₁, hm₁_eq⟩ := h12 ε hε_cont hε_pos
  obtain ⟨-, m₂, pts₂, times₂, hm₂, hpts₂, hsteps₂, h0₂, hm₂_eq⟩ := h21 ε hε_cont hε_pos
  refine ⟨m₁ + m₂, Flow.appendPts m₁ pts₁ pts₂, Flow.appendTimes m₁ times₁ times₂,
    by omega, fun i hi ↦ ?_, fun i hi ↦ ?_, ?_, ?_, m₁, by omega, ?_⟩
  · simp only [Flow.appendPts_apply]
    split_ifs with hin
    · exact hpts₁ i hin
    · exact hpts₂ (i - m₁) (by omega)
  · by_cases hin : i < m₁
    · have hi1 : i + 1 ≤ m₁ := hin
      simp only [Flow.appendTimes_apply, hin, ↓reduceIte, Flow.appendPts_apply, hin.le, hi1]
      exact hsteps₁ i hin
    · have hj : i - m₁ < m₂ := by omega
      have hnot1 : ¬ i + 1 ≤ m₁ := by omega
      have hsub1 : i + 1 - m₁ = i - m₁ + 1 := by omega
      simp only [Flow.appendTimes_apply, hin, ↓reduceIte]
      by_cases heq : i = m₁
      · subst heq
        have hnot_succ : ¬ i + 1 ≤ i := by omega
        simp only [Flow.appendPts_apply, le_refl, ↓reduceIte, hnot_succ, Nat.sub_self,
          add_tsub_cancel_left]
        rw [hm₁_eq, ← h0₂]
        exact hsteps₂ 0 hm₂
      · have hnot0 : ¬ i ≤ m₁ := by omega
        simp only [Flow.appendPts_apply, hnot0, ↓reduceIte, hnot1, hsub1]
        exact hsteps₂ (i - m₁) hj
  · simp [Flow.appendPts_apply, h0₁]
  · rw [Flow.appendPts_add_of_pos m₁ pts₁ pts₂ hm₂, hm₂_eq]
  · rw [Flow.appendPts_of_le _ _ le_rfl, hm₁_eq]

/-- Openness of `ODE.strictForwardReachableOn U X ε T p` when $U$ is open. -/
theorem isOpen_strictForwardReachableOn {U : Set E} (hU : IsOpen U) {X : E → E}
    {ε : E → ℝ} {T : ℝ} (p : E) :
    IsOpen (strictForwardReachableOn U X ε T p) := by
  refine Metric.isOpen_iff.mpr fun y hy ↦ ?_
  rcases hy with ⟨hyU, m, pts, times, hm1, hptsU, hsteps, h0, hm⟩
  have hlast_lt : m - 1 < m := by omega
  obtain ⟨ht_last, hdom_last, hdist_last⟩ := hsteps (m - 1) hlast_lt
  let z : E := localFlow U X (times (m - 1)) (pts (m - 1))
  have hsucc : m - 1 + 1 = m := by omega
  rw [hsucc, hm] at hdist_last
  change dist z y < ε z at hdist_last
  let r₀ : ℝ := ε z - dist z y
  have hr₀ : 0 < r₀ := sub_pos.mpr hdist_last
  obtain ⟨r₁, hr₁, hball_U⟩ := Metric.isOpen_iff.mp hU y hyU
  refine ⟨min r₀ r₁, lt_min hr₀ hr₁, fun y' hy' ↦ ?_⟩
  have hy'_r0 : dist y' y < r₀ := (Metric.mem_ball.mp hy').trans_le (min_le_left _ _)
  have hy'_r1 : y' ∈ Metric.ball y r₁ :=
    Metric.mem_ball.mpr ((Metric.mem_ball.mp hy').trans_le (min_le_right _ _))
  have hy'U : y' ∈ U := hball_U hy'_r1
  let pts' : ℕ → E := fun i ↦ if i = m then y' else pts i
  refine ⟨hy'U, m, pts', times, hm1, fun i hi ↦ ?_, fun i hi ↦ ?_, ?_, by simp [pts']⟩
  · dsimp only [pts']
    split_ifs
    · exact hy'U
    · exact hptsU i hi
  · have hi_ne : i ≠ m := hi.ne
    simp only [pts', hi_ne, ↓reduceIte]
    by_cases hi1 : i + 1 = m
    · have him : i = m - 1 := by omega
      subst him
      simp only [hsucc, ↓reduceIte]
      refine ⟨ht_last, hdom_last, ?_⟩
      calc dist z y' ≤ dist z y + dist y y' := dist_triangle z y y'
        _ < dist z y + r₀ := by linarith [dist_comm y y', hy'_r0]
        _ = ε z := by dsimp only [r₀]; ring
    · simp only [hi1, ↓reduceIte]
      exact hsteps i hi
  · have h0_ne : (0 : ℕ) ≠ m := (Nat.pos_of_ne_zero (by omega)).ne
    simp [pts', h0_ne, h0]

/-- Eventual trapping of `ODE.strictForwardReachableOn`: if $y \in \overline{A_\varepsilon(p)}
\cap U$ and $r \ge T$, then `localFlow U X r y ∈ strictForwardReachableOn U X ε T p`. -/
theorem localFlow_mem_strictForwardReachableOn_of_mem_closure [CompleteSpace E]
    {U : Set E} (hU : IsOpen U) {X : E → E} (hX : ContDiffOn ℝ 1 X U) (hc : IsCompleteOn U X)
    {ε : E → ℝ} (hε_cont : ContinuousOn ε U) (hε_pos : ∀ x ∈ U, 0 < ε x)
    {T r : ℝ} (hr : T ≤ r) {p y : E}
    (hy : y ∈ closure (strictForwardReachableOn U X ε T p) ∩ U) :
    localFlow U X r y ∈ strictForwardReachableOn U X ε T p := by
  have hyU : y ∈ U := hy.2
  have hryU : localFlow U X r y ∈ U := hc.localFlow_mem r hyU
  have hcont_r : ContinuousAt (fun z ↦ localFlow U X r z) y := by
    have hcd := (hc.contDiffOn_localFlow (l := 1) le_rfl hU hX).continuousOn
    have hcomp : ContinuousOn (fun z ↦ localFlow U X r z) U :=
      hcd.comp (continuousOn_const.prodMk continuousOn_id) fun z hz ↦ ⟨trivial, hz⟩
    exact hcomp.continuousAt (hU.mem_nhds hyU)
  have hcont_εr : ContinuousAt (fun z ↦ ε (localFlow U X r z)) y :=
    (hε_cont.continuousAt (hU.mem_nhds hryU)).comp hcont_r
  have hpos_ry : 0 < ε (localFlow U X r y) := hε_pos _ hryU
  obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.eventually_nhds_iff.mp
    (hcont_r.eventually (ball_mem_nhds (localFlow U X r y) (half_pos hpos_ry)))
  obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.eventually_nhds_iff.mp
    (hcont_εr.eventually (lt_mem_nhds (half_lt_self hpos_ry)))
  obtain ⟨w, hwA, hwy⟩ := Metric.mem_closure_iff.mp hy.1 (min δ₁ δ₂) (lt_min hδ₁ hδ₂)
  have hw_dist : dist w y < min δ₁ δ₂ := by rwa [dist_comm]
  have hw_jump : dist (localFlow U X r w) (localFlow U X r y) < ε (localFlow U X r w) :=
    (hball₁ (hw_dist.trans_le (min_le_left _ _))).trans
      (hball₂ (hw_dist.trans_le (min_le_right _ _)))
  rcases hwA with ⟨hwU, m, pts, times, hm1, hptsU, hsteps, h0, hm⟩
  let pts' : ℕ → E := fun i ↦ if i ≤ m then pts i else localFlow U X r y
  let times' : ℕ → ℝ := fun i ↦ if i < m then times i else r
  refine ⟨hryU, m + 1, pts', times', by omega, fun i hi ↦ ?_, fun i hi ↦ ?_, ?_, ?_⟩
  · dsimp only [pts']; split_ifs with him
    · exact hptsU i him
    · exact hryU
  · by_cases him : i < m
    · simp only [times', him, ↓reduceIte, pts', him.le, (Nat.succ_le_of_lt him)]
      exact hsteps i him
    · have hieq : i = m := by omega
      subst hieq
      have hnot : ¬ i + 1 ≤ i := by omega
      simp only [times', lt_irrefl, ↓reduceIte, pts', le_rfl, hnot, hm]
      exact ⟨hr, fun s _ ↦ (isCompleteOn_iff.mp hc) w hwU s, hw_jump⟩
  · simp [pts', h0]
  · have hnot : ¬ m + 1 ≤ m := by omega
    simp [pts', hnot]

/-- Closed separation of a point not in `ODE.strictForwardReachableOn U X ε T p`: shrinking
$\varepsilon$ near $q$ produces a continuous positive gauge $\varepsilon_1 \le \varepsilon$ on $U$
such that $q \notin \overline{A_{\varepsilon_1}(p)}$. -/
theorem exists_strictForwardReachableOn_notMem_closure
    {U : Set E} (hU : IsOpen U) {X : E → E} {ε : E → ℝ}
    (hε_cont : ContinuousOn ε U) (hε_pos : ∀ x ∈ U, 0 < ε x)
    {T : ℝ} {p q : E} (hqU : q ∈ U)
    (hq_not : q ∉ strictForwardReachableOn U X ε T p) :
    ∃ ε₁ : E → ℝ, ContinuousOn ε₁ U ∧ (∀ x ∈ U, 0 < ε₁ x) ∧
      (∀ x ∈ U, ε₁ x ≤ ε x) ∧ q ∉ closure (strictForwardReachableOn U X ε₁ T p) := by
  obtain ⟨r₁, hr₁, hball_U⟩ := Metric.isOpen_iff.mp hU q hqU
  have hεq_pos : 0 < ε q := hε_pos q hqU
  obtain ⟨δ, hδ, hball_ε⟩ := Metric.eventually_nhds_iff.mp
    ((hε_cont.continuousAt (hU.mem_nhds hqU)).eventually (lt_mem_nhds (half_lt_self hεq_pos)))
  let r : ℝ := min r₁ δ
  have hr : 0 < r := lt_min hr₁ hδ
  let c : ℝ := min (r / 2) (ε q / 4)
  have hc_pos : 0 < c := lt_min (half_pos hr) (by linarith)
  let ε₁ : E → ℝ := fun x ↦ min (ε x) c
  have hε₁_cont : ContinuousOn ε₁ U := hε_cont.inf continuousOn_const
  refine ⟨ε₁, hε₁_cont, fun x hx ↦ lt_min (hε_pos x hx) hc_pos,
    fun x _ ↦ min_le_left _ _, fun hq_cl ↦ hq_not ?_⟩
  obtain ⟨y, hyA, hyq⟩ := Metric.mem_closure_iff.mp hq_cl c hc_pos
  have hyq' : dist y q < c := by rwa [dist_comm]
  rcases hyA with ⟨_, m, pts, times, hm1, hptsU, hsteps, h0, hm⟩
  have hlast_lt : m - 1 < m := by omega
  obtain ⟨ht_last, hdom_last, hdist_last⟩ := hsteps (m - 1) hlast_lt
  let z : E := localFlow U X (times (m - 1)) (pts (m - 1))
  have hsucc : m - 1 + 1 = m := by omega
  rw [hsucc, hm] at hdist_last
  change dist z y < ε₁ z at hdist_last
  have hz_y : dist z y < c := hdist_last.trans_le (min_le_right _ _)
  have hzq_r : dist z q < r := by
    calc dist z q ≤ dist z y + dist y q := dist_triangle z y q
      _ < c + c := add_lt_add hz_y hyq'
      _ ≤ r / 2 + r / 2 := add_le_add (min_le_left _ _) (min_le_left _ _)
      _ = r := add_halves r
  have hz_ε : ε q / 2 < ε z := hball_ε (hzq_r.trans_le (min_le_right _ _))
  have hzq_ε : dist z q < ε z := by
    calc dist z q ≤ dist z y + dist y q := dist_triangle z y q
      _ < c + c := add_lt_add hz_y hyq'
      _ ≤ ε q / 4 + ε q / 4 := add_le_add (min_le_right _ _) (min_le_right _ _)
      _ = ε q / 2 := by ring
      _ < ε z := hz_ε
  let pts' : ℕ → E := fun i ↦ if i = m then q else pts i
  refine ⟨hqU, m, pts', times, hm1, fun i hi ↦ ?_, fun i hi ↦ ?_, ?_, by simp [pts']⟩
  · dsimp only [pts']; split_ifs; exacts [hqU, hptsU i hi]
  · have hi_ne : i ≠ m := hi.ne
    simp only [pts', hi_ne, ↓reduceIte]
    by_cases hi1 : i + 1 = m
    · have him : i = m - 1 := by omega
      subst him
      simp only [hsucc, ↓reduceIte]
      exact ⟨ht_last, hdom_last, hzq_ε⟩
    · simp only [hi1, ↓reduceIte]
      have hst := hsteps i hi
      exact ⟨hst.1, hst.2.1, hst.2.2.trans_le (min_le_left _ _)⟩
  · have h0_ne : (0 : ℕ) ≠ m := (Nat.pos_of_ne_zero (by omega)).ne
    simp [pts', h0_ne, h0]

end StrictReachable

/-! ### Part 2: Component constancy of $[0, 1]$-valued Lyapunov functions -/

section ComponentConstancy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private lemma antitoneOn_comp_localFlow_of_isLyapunovOn {l : ℕ∞} (hl : 1 ≤ l)
    {U : Set E} (hU : IsOpen U) {X : E → E} (hX : ContDiffOn ℝ 1 X U) (hc : IsCompleteOn U X)
    {β : E → ℝ} (hβ : IsLyapunovOn l U X β) {x : E} (hx : x ∈ U) :
    Antitone (fun t ↦ β (localFlow U X t x)) := by
  have hβ_diff : DifferentiableOn ℝ β U :=
    (hβ.contDiffOn.of_le (by exact_mod_cast hl)).differentiableOn one_ne_zero
  intro a b hab
  have hcont : ContinuousOn (fun s ↦ β (localFlow U X s x)) (Icc a b) := fun t _ ↦
    (hasDerivAt_comp_localFlow hU hX hβ_diff
      ((isCompleteOn_iff.mp hc) x hx t)).continuousAt.continuousWithinAt
  have hanti : AntitoneOn (fun s ↦ β (localFlow U X s x)) (Icc a b) :=
    antitoneOn_of_deriv_nonpos (convex_Icc a b) hcont
      (fun t _ ↦ (hasDerivAt_comp_localFlow hU hX hβ_diff
        ((isCompleteOn_iff.mp hc) x hx t)).differentiableAt.differentiableWithinAt)
      fun t _ ↦ by
        have hd := hasDerivAt_comp_localFlow hU hX hβ_diff ((isCompleteOn_iff.mp hc) x hx t)
        rw [hd.deriv]
        exact hβ.orbitalDeriv_nonpos (hc.localFlow_mem t hx)
  exact hanti ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab

/-- Any $C^l$-Lyapunov function ($1 \le l$) on open $U$ whose orbital derivative is strictly
negative whenever $\beta(x) \in (0, 1)$ and which maps $\mathcal{R}_X$ into $\{0, 1\}$ is
constant on every chain-transitive component of a complete $C^1$ vector field $X$ on $U$. -/
theorem IsLyapunovOn.eq_of_chainTransitiveRelOn_of_image_subset_zero_one
    {l : ℕ∞} (hl : 1 ≤ l) {U : Set E} (hU : IsOpen U) {X : E → E}
    (hX : ContDiffOn ℝ 1 X U) (hc : IsCompleteOn U X) {β : E → ℝ} (hβ : IsLyapunovOn l U X β)
    (hβ_strict : ∀ x ∈ U, β x ∈ Ioo 0 1 → Dynamics.orbitalDeriv X β x < 0)
    (hβ_R : ∀ x ∈ chainRecurrentSetOn U X, β x = 0 ∨ β x = 1)
    {p q : E} (hpq : ChainTransitiveRelOn U X p q) :
    β p = β q := by
  by_contra hne
  have hpR : p ∈ chainRecurrentSetOn U X :=
    mem_chainRecurrentSetOn_iff.mpr (chainTransitiveRelOn_iff.mp hpq).1
  have hqR : q ∈ chainRecurrentSetOn U X :=
    mem_chainRecurrentSetOn_iff.mpr (chainTransitiveRelOn_iff.mp hpq).2.1
  suffices hzero_one : ∀ a b : E, ChainTransitiveRelOn U X a b → β a = 0 → β b = 1 → False by
    rcases hβ_R p hpR with hp0 | hp1 <;> rcases hβ_R q hqR with hq0 | hq1
    · exact hne (hp0.trans hq0.symm)
    · exact hzero_one p q hpq hp0 hq1
    · exact hzero_one q p hpq.symm hq0 hp1
    · exact hne (hp1.trans hq1.symm)
  intro a b hab ha0 hb1
  obtain ⟨haR, hbR, T, hT, hchain⟩ := chainTransitiveRelOn_iff.mp hab
  let K₀ : Set E := {x ∈ U | β x ≤ 1 / 2}
  let O₀ : Set E := {x ∈ U | β x < 1 / 2}
  have hβ_cont : ContinuousOn β U := hβ.contDiffOn.continuousOn
  have hO₀_open : IsOpen O₀ := hβ_cont.isOpen_inter_preimage hU isOpen_Iio
  have hOK_open : IsOpen (U \ K₀) := by
    have heq : U \ K₀ = U ∩ β ⁻¹' Ioi (1 / 2 : ℝ) := by
      ext x
      simp only [Set.mem_sdiff, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioi,
        Set.mem_ofPred_eq, K₀, not_and, not_le]
      exact ⟨fun ⟨hxU, h⟩ ↦ ⟨hxU, h hxU⟩, fun ⟨hxU, hgt⟩ ↦ ⟨hxU, fun _ ↦ hgt⟩⟩
    rw [heq]
    exact hβ_cont.isOpen_inter_preimage hU isOpen_Ioi
  have hβ_diff : DifferentiableOn ℝ β U :=
    (hβ.contDiffOn.of_le (by exact_mod_cast hl)).differentiableOn one_ne_zero
  have hanti : ∀ x ∈ U, Antitone (fun t ↦ β (localFlow U X t x)) := fun x hx ↦
    antitoneOn_comp_localFlow_of_isLyapunovOn hl hU hX hc hβ hx
  have htrap_T : ∀ x ∈ K₀, localFlow U X T x ∈ O₀ := by
    intro x ⟨hxU, hx_le⟩
    refine ⟨hc.localFlow_mem T hxU, ?_⟩
    have hle_half : β (localFlow U X T x) ≤ 1 / 2 := (hanti x hxU hT.le).trans (by
      simpa using hx_le)
    rcases eq_or_lt_of_le hle_half with heq_half | hlt_half
    · have hx_ge : 1 / 2 ≤ β x := by
        simpa using heq_half.symm.le.trans (hanti x hxU hT.le)
      have hx_eq : β x = 1 / 2 := le_antisymm hx_le hx_ge
      have hconst_Icc : EqOn (fun t ↦ β (localFlow U X t x)) (fun _ ↦ (1 / 2 : ℝ)) (Icc 0 T) := by
        intro t ht
        have h1 : 1 / 2 ≤ β (localFlow U X t x) := by
          simpa using heq_half.symm.le.trans (hanti x hxU ht.2)
        have h2 : β (localFlow U X t x) ≤ 1 / 2 :=
          (hanti x hxU ht.1).trans (by simpa [localFlow_zero] using hx_le)
        exact le_antisymm h2 h1
      have hd0 : HasDerivWithinAt (fun t ↦ β (localFlow U X t x))
          (Dynamics.orbitalDeriv X β x) (Icc 0 T) 0 := by
        simpa [localFlow_zero] using
          (hasDerivAt_comp_localFlow hU hX hβ_diff
            ((isCompleteOn_iff.mp hc) x hxU 0)).hasDerivWithinAt
      have hd_const : HasDerivWithinAt (fun _ : ℝ ↦ (1 / 2 : ℝ)) 0 (Icc 0 T) 0 :=
        hasDerivWithinAt_const 0 (Icc 0 T) (1 / 2 : ℝ)
      have hd0' : HasDerivWithinAt (fun t ↦ β (localFlow U X t x)) 0 (Icc 0 T) 0 :=
        hd_const.congr hconst_Icc (hconst_Icc ⟨le_rfl, hT.le⟩)
      have horb0 : Dynamics.orbitalDeriv X β x = 0 :=
        (uniqueDiffOn_Icc hT 0 ⟨le_rfl, hT.le⟩).eq_deriv (Icc 0 T) hd0 hd0'
      have hx_Ioo : β x ∈ Ioo 0 1 := by rw [hx_eq]; exact ⟨by norm_num, by norm_num⟩
      exact absurd horb0 (hβ_strict x hxU hx_Ioo).ne
    · exact hlt_half
  let S : Set E := localFlow U X T '' K₀
  have hS_ne : S.Nonempty := ⟨localFlow U X T a, a, ⟨haR.mem, by linarith⟩, rfl⟩
  have hO₀c_ne : O₀ᶜ.Nonempty := ⟨b, fun hb ↦ by
    have : β b < 1 / 2 := hb.2
    linarith⟩
  have hS_cl_O₀ : closure S ∩ U ⊆ O₀ := by
    intro z ⟨hz_cl, hzU⟩
    let w : E := localFlow U X (-T) z
    have hwU : w ∈ U := hc.localFlow_mem (-T) hzU
    have hcont_negT : ContinuousWithinAt (fun x ↦ localFlow U X (-T) x) U z := by
      have hcd := (hc.contDiffOn_localFlow (l := 1) le_rfl hU hX).continuousOn
      exact (hcd.comp (continuousOn_const.prodMk continuousOn_id)
        fun x hx ↦ ⟨trivial, hx⟩).continuousWithinAt hzU
    have hcont_at : ContinuousAt (fun x ↦ localFlow U X (-T) x) z :=
      hcont_negT.continuousAt (hU.mem_nhds hzU)
    have hw_cl_K₀ : w ∈ closure K₀ := by
      rw [Metric.mem_closure_iff] at hz_cl ⊢
      intro δ hδ
      obtain ⟨r, hr, hball_r⟩ := Metric.eventually_nhds_iff.mp
        (hcont_at.eventually (ball_mem_nhds w hδ))
      obtain ⟨s, hsS, hsz⟩ := hz_cl r hr
      rcases hsS with ⟨u, huK₀, rfl⟩
      have hback : localFlow U X (-T) (localFlow U X T u) = u :=
        localFlow_neg_localFlow hU hX ((isCompleteOn_iff.mp hc) u huK₀.1 T)
      refine ⟨u, huK₀, ?_⟩
      rw [← hback, dist_comm]
      exact hball_r (by rwa [dist_comm])
    have hwK₀ : w ∈ K₀ := by
      by_contra hw_not
      have hw_open : w ∈ U \ K₀ := ⟨hwU, hw_not⟩
      obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hOK_open w hw_open
      obtain ⟨u, huK₀, huw⟩ := Metric.mem_closure_iff.mp hw_cl_K₀ r hr
      exact (hsub (by rw [Metric.mem_ball, dist_comm]; exact huw)).2 huK₀
    have hz_eq : localFlow U X T w = z :=
      localFlow_neg_localFlow hU hX ((isCompleteOn_iff.mp hc) z hzU (-T)) |> fun h ↦ by
        simpa [neg_neg] using h
    rw [← hz_eq]
    exact htrap_T w hwK₀
  let ε : E → ℝ := fun z ↦ (infDist z O₀ᶜ + infDist z (closure S)) / 2
  have hε_cont : ContinuousOn ε U :=
    (((continuous_infDist_pt O₀ᶜ).add
      (continuous_infDist_pt (closure S))).div_const 2).continuousOn
  have hε_pos : ∀ z ∈ U, 0 < ε z := by
    intro z hzU
    by_cases hzS : z ∈ closure S
    · have hzO₀ : z ∈ O₀ := hS_cl_O₀ ⟨hzS, hzU⟩
      have h1 : 0 < infDist z O₀ᶜ := by
        rw [← infDist_pos_iff_notMem_closure hO₀c_ne, hO₀_open.isClosed_compl.closure_eq]
        exact fun h ↦ h hzO₀
      have h2 : 0 ≤ infDist z (closure S) := infDist_nonneg
      dsimp only [ε]
      linarith
    · have h1 : 0 ≤ infDist z O₀ᶜ := infDist_nonneg
      have h2 : 0 < infDist z (closure S) := by
        rw [← infDist_pos_iff_notMem_closure hS_ne.closure, isClosed_closure.closure_eq]
        exact hzS
      dsimp only [ε]
      linarith
  obtain ⟨m, pts, times, hch, h0, hm, k, hk, hpts_k⟩ :=
    hchain ε hε_cont hε_pos
  have hpts_K₀ : ∀ i ≤ m, pts i ∈ K₀ := by
    intro i
    induction i with
    | zero =>
      intro _
      rw [h0]
      exact ⟨haR.mem, by linarith⟩
    | succ i ih =>
      intro hi
      have hi_lt : i < m := by omega
      have hpi : pts i ∈ K₀ := ih hi_lt.le
      have hti : T ≤ times i := hch.le_time hi_lt
      have hdist := hch.dist_le hi_lt
      let z : E := localFlow U X (times i) (pts i)
      let w : E := localFlow U X (times i - T) (pts i)
      have hwK₀ : w ∈ K₀ :=
        ⟨hc.localFlow_mem (times i - T) hpi.1,
          (hanti (pts i) hpi.1 (sub_nonneg.mpr hti)).trans (by simpa [localFlow_zero] using hpi.2)⟩
      have hz_eq : z = localFlow U X T w := by
        dsimp only [z, w]
        rw [hc.localFlow_add hU hX (times i - T) T hpi.1, sub_add_cancel]
      have hzS : z ∈ S := ⟨w, hwK₀, hz_eq.symm⟩
      have hz_infS : infDist z (closure S) = 0 :=
        infDist_zero_of_mem (subset_closure hzS)
      have hzO₀ : z ∈ O₀ := hz_eq ▸ htrap_T w hwK₀
      have hz_infO_pos : 0 < infDist z O₀ᶜ := by
        rw [← infDist_pos_iff_notMem_closure hO₀c_ne, hO₀_open.isClosed_compl.closure_eq]
        exact fun h ↦ h hzO₀
      have hεz : ε z = infDist z O₀ᶜ / 2 := by
        dsimp only [ε]
        rw [hz_infS, add_zero]
      have hdist_lt : dist z (pts (i + 1)) < infDist z O₀ᶜ := by
        calc dist z (pts (i + 1)) ≤ ε z := hdist
          _ = infDist z O₀ᶜ / 2 := hεz
          _ < infDist z O₀ᶜ := half_lt_self hz_infO_pos
      have hnot_O₀c : pts (i + 1) ∉ O₀ᶜ := by
        intro hmem
        exact (Metric.infDist_le_dist_of_mem hmem).not_gt hdist_lt
      have hp1_O₀ : pts (i + 1) ∈ O₀ := not_not.mp hnot_O₀c
      exact ⟨hp1_O₀.1, hp1_O₀.2.le⟩
  have hqk : b ∈ K₀ := hpts_k ▸ hpts_K₀ k hk
  have hble : β b ≤ 1 / 2 := hqk.2
  linarith

end ComponentConstancy

/-! ### Part 3: Smooth pair Lyapunov construction -/

section PairConstruction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma exists_pairLyapunovOn_of_notMem_closure_strictForwardReachableOn
    {U : Set E} (hU : IsOpen U) {X : E → E} (hX : ContDiffOn ℝ 1 X U) (hc : IsCompleteOn U X)
    {ε₁ : E → ℝ} (hε₁_cont : ContinuousOn ε₁ U) (hε₁_pos : ∀ x ∈ U, 0 < ε₁ x)
    {T : ℝ} (hT : 0 < T) {p q : E} (hpU : p ∈ U) (hqU : q ∈ U)
    (hq_not_cl : q ∉ closure (strictForwardReachableOn U X ε₁ T p))
    (hcase : (q = p) ∨ (p ∈ chainRecurrentSetOn U X ∧ q ∈ chainRecurrentSetOn U X)) :
    ∃ β : E → ℝ, IsLyapunovOn (⊤ : ℕ∞) U X β ∧ (∀ x ∈ U, 0 ≤ β x ∧ β x ≤ 1) ∧
      (∀ x ∈ chainRecurrentSetOn U X, (β x = 0 ∨ β x = 1) ∧ gradient β x = 0) ∧
      (∀ x ∈ chainRecurrentSetOn U X, ∀ y ∈ chainRecurrentSetOn U X,
        ChainTransitiveRelOn U X x y → β x = β y) ∧
      (q = p → Dynamics.orbitalDeriv X β p < 0) ∧
      (p ∈ chainRecurrentSetOn U X → q ∈ chainRecurrentSetOn U X → β p = 0 ∧ β q = 1) := by
  let A : Set E := strictForwardReachableOn U X ε₁ T p
  have hA_open : IsOpen A := isOpen_strictForwardReachableOn hU p
  have hA_U : A ⊆ U := strictForwardReachableOn_subset U X ε₁ T p
  have hA_trap : ∀ y ∈ closure A ∩ U, ∀ r ≥ T, localFlow U X r y ∈ A := fun y hy r hr ↦
    localFlow_mem_strictForwardReachableOn_of_mem_closure hU hX hc hε₁_cont hε₁_pos hr hy
  have hp_reach : ∀ r ≥ T, localFlow U X r p ∈ A := fun r hr ↦ by
    refine ⟨hc.localFlow_mem r hpU, 1, fun i ↦ if i = 0 then p else localFlow U X r p,
      fun _ ↦ r, le_rfl, fun i _ ↦ ?_, fun i hi ↦ ?_, rfl, by simp⟩
    · by_cases hi0 : i = 0 <;> simp [hi0, hpU, hc.localFlow_mem r hpU]
    · have hi0 : i = 0 := by omega
      subst hi0
      simp only [↓reduceIte]
      exact ⟨hr, fun s _ ↦ (isCompleteOn_iff.mp hc) p hpU s,
        by simpa [dist_self] using hε₁_pos _ (hc.localFlow_mem r hpU)⟩
  let W₁ : Set E := {x ∈ U | ∀ t ∈ Icc 0 T, localFlow U X t x ∈ A}
  have hW₁_open : IsOpen W₁ := by
    refine isOpen_iff_forall_mem_open.mpr fun x hxW ↦ ?_
    let N : Set (ℝ × E) := {q ∈ Set.univ ×ˢ U | localFlow U X q.1 q.2 ∈ A}
    have hN_open : IsOpen N :=
      ((hc.contDiffOn_localFlow (l := 1) le_rfl hU hX).continuousOn).isOpen_inter_preimage
        (isOpen_univ.prod hU) hA_open
    have hprod_sub : Icc 0 T ×ˢ ({x} : Set E) ⊆ N := by
      rintro ⟨t, y⟩ ⟨ht, hy⟩
      rcases mem_singleton_iff.mp hy with rfl
      exact ⟨⟨trivial, hxW.1⟩, hxW.2 t ht⟩
    obtain ⟨u, v, _, hv_open, hu_sub, hxv, huv_sub⟩ :=
      generalized_tube_lemma isCompact_Icc isCompact_singleton hN_open hprod_sub
    refine ⟨v, fun y hyv ↦ ?_, hv_open, hxv (mem_singleton x)⟩
    have hmem0 : ((0 : ℝ), y) ∈ N := huv_sub (mk_mem_prod (hu_sub ⟨le_rfl, hT.le⟩) hyv)
    exact ⟨hmem0.1.2, fun t ht ↦ (huv_sub (mk_mem_prod (hu_sub ht) hyv)).2⟩
  have hW₁_A : W₁ ⊆ A := fun x hx ↦ by simpa [localFlow_zero] using hx.2 0 ⟨le_rfl, hT.le⟩
  have hW₁_U : W₁ ⊆ U := hW₁_A.trans hA_U
  have hW₁_finv : ∀ x ∈ W₁, ∀ s ≥ 0, localFlow U X s x ∈ W₁ := by
    intro x hxW s hs
    refine ⟨hc.localFlow_mem s hxW.1, fun t ht ↦ ?_⟩
    rw [hc.localFlow_add hU hX s t hxW.1]
    rcases le_or_gt (s + t) T with hle | hgt
    · exact hxW.2 (s + t) ⟨add_nonneg hs ht.1, hle⟩
    · exact hA_trap x ⟨subset_closure (hW₁_A hxW), hxW.1⟩ (s + t) hgt.le
  let F₀ : Set E := closure W₁ ∩ U
  have hF₀_U : F₀ ⊆ U := inter_subset_right
  have hF₀_finv : ∀ x ∈ F₀, ∀ s ≥ 0, localFlow U X s x ∈ F₀ := by
    intro x ⟨hx_cl, hxU⟩ s hs
    refine ⟨?_, hc.localFlow_mem s hxU⟩
    have hcont_s : ContinuousWithinAt (fun z ↦ localFlow U X s z) U x := by
      have hcd := (hc.contDiffOn_localFlow (l := 1) le_rfl hU hX).continuousOn
      exact (hcd.comp (continuousOn_const.prodMk continuousOn_id)
        fun z hz ↦ ⟨trivial, hz⟩).continuousWithinAt hxU
    have hcont_at : ContinuousAt (fun z ↦ localFlow U X s z) x :=
      hcont_s.continuousAt (hU.mem_nhds hxU)
    rw [Metric.mem_closure_iff] at hx_cl ⊢
    intro δ hδ
    obtain ⟨r, hr, hball_r⟩ := Metric.eventually_nhds_iff.mp
      (hcont_at.eventually (ball_mem_nhds (localFlow U X s x) hδ))
    obtain ⟨w, hwW, hwx⟩ := hx_cl r hr
    have hdist_sw : dist (localFlow U X s w) (localFlow U X s x) < δ :=
      hball_r (by rwa [dist_comm])
    rw [dist_comm] at hdist_sw
    exact ⟨localFlow U X s w, hW₁_finv w hwW s hs, hdist_sw⟩
  have hF₀_trap : ∀ x ∈ F₀, localFlow U X T x ∈ W₁ := by
    intro x ⟨hx_cl, hxU⟩
    refine ⟨hc.localFlow_mem T hxU, fun t ht ↦ ?_⟩
    rw [hc.localFlow_add hU hX T t hxU]
    exact hA_trap x ⟨closure_mono hW₁_A hx_cl, hxU⟩ (T + t) (by linarith [ht.1])
  let V₁ : Set E := {x ∈ U | localFlow U X T x ∈ W₁}
  have hV₁_open : IsOpen V₁ := by
    have hcd := (hc.contDiffOn_localFlow (l := 1) le_rfl hU hX).continuousOn
    have hcont_T : ContinuousOn (fun x ↦ localFlow U X T x) U :=
      hcd.comp (continuousOn_const.prodMk continuousOn_id) fun x hx ↦ ⟨trivial, hx⟩
    exact hcont_T.isOpen_inter_preimage hU hW₁_open
  have hF₀_V₁ : F₀ ⊆ V₁ := fun x hx ↦ ⟨hx.2, hF₀_trap x hx⟩
  let F₁ : Set E := U \ V₁
  have hF₀_open : IsOpen (U \ F₀) := by
    have heq : U \ F₀ = U \ closure W₁ := by
      ext x
      simp [F₀]
    rw [heq]
    exact hU.sdiff isClosed_closure
  have hF₁_open : IsOpen (U \ F₁) := by
    have heq : U \ F₁ = V₁ := by
      ext x
      simp only [Set.mem_sdiff, F₁, not_and, not_not]
      exact ⟨fun ⟨hxU, h⟩ ↦ h hxU, fun hxV ↦ ⟨hxV.1, fun _ ↦ hxV⟩⟩
    rw [heq]
    exact hV₁_open
  have hdisj : Disjoint F₀ F₁ := Set.disjoint_left.mpr fun x hx₀ hx₁ ↦ hx₁.2 (hF₀_V₁ hx₀)
  obtain ⟨u₀, hu₀_cd, hu₀_bds, hu₀_sep⟩ :=
    exists_contDiffOn_zero_one_separated hF₀_open hF₁_open hdisj
  let α : E → ℝ := fun x ↦ T⁻¹ * ∫ s in (0 : ℝ)..T, u₀ (localFlow U X s x)
  have hα_cd : ContDiffOn ℝ 1 α U := by
    let g_un : E × ℝ → ℝ := fun q ↦ u₀ (localFlow U X q.2 q.1)
    have hmap_cd : ContDiffOn ℝ 1 (fun q : E × ℝ ↦ (q.2, q.1)) (U ×ˢ [[0, T]]) :=
      (contDiffOn_snd.prodMk contDiffOn_fst)
    have hflow_cd : ContDiffOn ℝ 1 (fun q : ℝ × E ↦ localFlow U X q.1 q.2) (Set.univ ×ˢ U) :=
      hc.contDiffOn_localFlow le_rfl hU hX
    have hfl_comp : ContDiffOn ℝ 1 (fun q : E × ℝ ↦ localFlow U X q.2 q.1) (U ×ˢ [[0, T]]) :=
      hflow_cd.comp hmap_cd fun q hq ↦ ⟨trivial, hq.1⟩
    have hg_cd : ContDiffOn ℝ 1 g_un (U ×ˢ [[0, T]]) :=
      (hu₀_cd.of_le (by simp)).comp hfl_comp fun q hq ↦ hc.localFlow_mem q.2 hq.1
    have hint_cd : ContDiffOn ℝ 1 (fun x ↦ ∫ s in (0 : ℝ)..T, u₀ (localFlow U X s x)) U :=
      ContDiffOn.parametric_intervalIntegral hU hg_cd
    exact contDiffOn_const.mul hint_cd
  have hα_diff : DifferentiableOn ℝ α U := hα_cd.differentiableOn one_ne_zero
  have hα_bds : ∀ x ∈ U, 0 ≤ α x ∧ α x ≤ 1 := by
    intro x hxU
    let γ : ℝ → ℝ := fun s ↦ u₀ (localFlow U X s x)
    have hγ_cont : Continuous γ := by
      have hcd := (hc.contDiffOn_localFlow (l := 1) le_rfl hU hX).continuousOn
      have hfl : Continuous (fun s : ℝ ↦ localFlow U X s x) :=
        hcd.comp_continuous (continuous_id.prodMk continuous_const) fun s ↦ ⟨trivial, hxU⟩
      exact hu₀_cd.continuousOn.comp_continuous hfl fun s ↦ hc.localFlow_mem s hxU
    have hγ_int : IntervalIntegrable γ volume 0 T := hγ_cont.intervalIntegrable 0 T
    have hlo : 0 ≤ ∫ s in (0 : ℝ)..T, γ s := by
      have h0 : ∫ _ in (0 : ℝ)..T, (0 : ℝ) ≤ ∫ s in (0 : ℝ)..T, γ s :=
        intervalIntegral.integral_mono_on hT.le intervalIntegrable_const hγ_int fun s _ ↦
          (hu₀_bds _ (hc.localFlow_mem s hxU)).1
      simpa using h0
    have hhi : ∫ s in (0 : ℝ)..T, γ s ≤ T := by
      have h1 : ∫ s in (0 : ℝ)..T, γ s ≤ ∫ _ in (0 : ℝ)..T, (1 : ℝ) :=
        intervalIntegral.integral_mono_on hT.le hγ_int intervalIntegrable_const fun s _ ↦
          (hu₀_bds _ (hc.localFlow_mem s hxU)).2
      simpa using h1
    refine ⟨mul_nonneg (inv_pos.mpr hT).le hlo, ?_⟩
    calc T⁻¹ * ∫ s in (0 : ℝ)..T, γ s ≤ T⁻¹ * T := mul_le_mul_of_nonneg_left hhi (inv_pos.mpr hT).le
      _ = 1 := inv_mul_cancel₀ hT.ne'
  have hα_orb : ∀ x ∈ U, Dynamics.orbitalDeriv X α x = (u₀ (localFlow U X T x) - u₀ x) / T := by
    intro x hxU
    let γ : ℝ → ℝ := fun u ↦ u₀ (localFlow U X u x)
    have hγ_cont : Continuous γ := by
      have hcd := (hc.contDiffOn_localFlow (l := 1) le_rfl hU hX).continuousOn
      have hfl : Continuous (fun s : ℝ ↦ localFlow U X s x) :=
        hcd.comp_continuous (continuous_id.prodMk continuous_const) fun s ↦ ⟨trivial, hxU⟩
      exact hu₀_cd.continuousOn.comp_continuous hfl fun s ↦ hc.localFlow_mem s hxU
    have hflow_comp : HasDerivAt (fun h ↦ α (localFlow U X h x))
        (Dynamics.orbitalDeriv X α x) 0 := by
      simpa [localFlow_zero] using
        hasDerivAt_comp_localFlow hU hX hα_diff ((isCompleteOn_iff.mp hc) x hxU 0)
    have hα_eq : (fun h ↦ α (localFlow U X h x)) =
        fun h ↦ T⁻¹ * ((∫ u in (0 : ℝ)..(T + h), γ u) - ∫ u in (0 : ℝ)..h, γ u) := by
      funext h
      have hsub : (fun s ↦ u₀ (localFlow U X s (localFlow U X h x))) = fun s ↦ γ (s + h) := by
        funext s
        dsimp only [γ]
        rw [hc.localFlow_add hU hX h s hxU, add_comm]
      have hint_eq : ∫ s in (0 : ℝ)..T, u₀ (localFlow U X s (localFlow U X h x)) =
          ∫ u in h..(T + h), γ u := by
        rw [hsub, intervalIntegral.integral_comp_add_right γ h, zero_add]
      have hadj : ∫ u in h..(T + h), γ u =
          (∫ u in (0 : ℝ)..(T + h), γ u) - ∫ u in (0 : ℝ)..h, γ u :=
        (intervalIntegral.integral_interval_sub_left
          (hγ_cont.intervalIntegrable 0 (T + h)) (hγ_cont.intervalIntegrable 0 h)).symm
      dsimp only [α]
      rw [hint_eq, hadj]
    have hd1 : HasDerivAt (fun h ↦ ∫ u in (0 : ℝ)..(T + h), γ u) (γ T) 0 := by
      have hbase := intervalIntegral.integral_hasDerivAt_right
        (hγ_cont.intervalIntegrable 0 (T + 0))
        (hγ_cont.stronglyMeasurableAtFilter volume (𝓝 (T + 0))) hγ_cont.continuousAt
      have hlin : HasDerivAt (fun h : ℝ ↦ T + h) 1 0 := (hasDerivAt_id 0).const_add T
      have hcomp : HasDerivAt ((fun u ↦ ∫ x in (0 : ℝ)..u, γ x) ∘ fun h ↦ T + h)
          (γ (T + 0) * 1) 0 := hbase.comp 0 hlin
      simpa [Function.comp_def] using hcomp
    have hd2 : HasDerivAt (fun h ↦ ∫ u in (0 : ℝ)..h, γ u) (γ 0) 0 :=
      intervalIntegral.integral_hasDerivAt_right
        (hγ_cont.intervalIntegrable 0 0) (hγ_cont.stronglyMeasurableAtFilter volume (𝓝 0))
        hγ_cont.continuousAt
    have hd_rhs : HasDerivAt
        (fun h ↦ T⁻¹ * ((∫ u in (0 : ℝ)..(T + h), γ u) - ∫ u in (0 : ℝ)..h, γ u))
        (T⁻¹ * (γ T - γ 0)) 0 :=
      (hd1.sub hd2).const_mul T⁻¹
    rw [hα_eq] at hflow_comp
    have huniq := hflow_comp.unique hd_rhs
    simpa [γ, localFlow_zero, div_eq_mul_inv, mul_comm] using huniq
  have hα_nonpos : ∀ x ∈ U, Dynamics.orbitalDeriv X α x ≤ 0 := by
    intro x hxU
    rw [hα_orb x hxU]
    refine div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ?_) hT.le
    by_cases hxV : x ∈ V₁
    · have hu_T : u₀ (localFlow U X T x) = 0 :=
        ((hu₀_sep _ (hc.localFlow_mem T hxU)).1).mpr ⟨subset_closure hxV.2,
          hc.localFlow_mem T hxU⟩
      rw [hu_T]
      exact (hu₀_bds x hxU).1
    · have hxF₁ : x ∈ F₁ := ⟨hxU, hxV⟩
      have hu_x : u₀ x = 1 := ((hu₀_sep x hxU).2).mpr hxF₁
      rw [hu_x]
      exact (hu₀_bds _ (hc.localFlow_mem T hxU)).2
  let U₁ : Set E := W₁
  let U₀ : Set E := {x ∈ U | localFlow U X (2 * T) x ∉ closure W₁}
  have hU₁_open : IsOpen U₁ := hW₁_open
  have hU₀_open : IsOpen U₀ := by
    have hcd := (hc.contDiffOn_localFlow (l := 1) le_rfl hU hX).continuousOn
    have hcont_2T : ContinuousOn (fun x ↦ localFlow U X (2 * T) x) U :=
      hcd.comp (continuousOn_const.prodMk continuousOn_id) fun x hx ↦ ⟨trivial, hx⟩
    exact hcont_2T.isOpen_inter_preimage hU isClosed_closure.isOpen_compl
  have hα_eq_one_of_notMem_W₁ : ∀ x ∈ U, localFlow U X (2 * T) x ∉ W₁ → α x = 1 := by
    intro x hxU h_notW₁
    have h_all_F₁ : ∀ s ∈ Icc 0 T, localFlow U X s x ∈ F₁ := by
      intro s hs
      refine ⟨hc.localFlow_mem s hxU, fun hV ↦ h_notW₁ ?_⟩
      have hT_s : localFlow U X (T + s) x ∈ W₁ := by
        rw [add_comm, ← hc.localFlow_add hU hX s T hxU]
        exact hV.2
      have h2T_eq : localFlow U X (2 * T) x =
          localFlow U X (T - s) (localFlow U X (T + s) x) := by
        rw [hc.localFlow_add hU hX (T + s) (T - s) hxU]
        congr 1; ring
      rw [h2T_eq]
      exact hW₁_finv _ hT_s (T - s) (sub_nonneg.mpr hs.2)
    have hconst : ∫ s in (0 : ℝ)..T, u₀ (localFlow U X s x) = ∫ _ in (0 : ℝ)..T, (1 : ℝ) :=
      intervalIntegral.integral_congr fun s hs ↦ by
        have hs_Icc : s ∈ Icc 0 T := by
          rw [Set.uIcc_of_le hT.le] at hs
          exact hs
        exact ((hu₀_sep _ (hc.localFlow_mem s hxU)).2).mpr (h_all_F₁ s hs_Icc)
    dsimp only [α]
    rw [hconst, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one,
      inv_mul_cancel₀ hT.ne']
  have hU₀_α : ∀ x ∈ U₀, α x = 1 := fun x ⟨hxU, hx_not_cl⟩ ↦
    hα_eq_one_of_notMem_W₁ x hxU fun hW ↦ hx_not_cl (subset_closure hW)
  have hU₁_α : ∀ x ∈ U₁, α x = 0 := by
    intro x hxW
    have hconst : ∫ s in (0 : ℝ)..T, u₀ (localFlow U X s x) = ∫ _ in (0 : ℝ)..T, (0 : ℝ) :=
      intervalIntegral.integral_congr fun s hs ↦ by
        have hs_Icc : s ∈ Icc 0 T := by
          rw [Set.uIcc_of_le hT.le] at hs
          exact hs
        exact ((hu₀_sep _ (hc.localFlow_mem s hxW.1)).1).mpr
          ⟨subset_closure (hW₁_finv x hxW s hs_Icc.1), hc.localFlow_mem s hxW.1⟩
    dsimp only [α]
    rw [hconst, intervalIntegral.integral_zero, mul_zero]
  have hα_strict : ∀ x ∈ U, α x ∈ Ioo 0 1 → Dynamics.orbitalDeriv X α x < 0 := by
    intro x hxU hx_Ioo
    refine lt_of_le_of_ne (hα_nonpos x hxU) fun horb0 ↦ ?_
    rw [hα_orb x hxU, div_eq_zero_iff, sub_eq_zero] at horb0
    have hu_eq : u₀ (localFlow U X T x) = u₀ x := horb0.resolve_right hT.ne'
    by_cases hxV : x ∈ V₁
    · have hu_T : u₀ (localFlow U X T x) = 0 :=
        ((hu₀_sep _ (hc.localFlow_mem T hxU)).1).mpr ⟨subset_closure hxV.2,
          hc.localFlow_mem T hxU⟩
      have hu_x : u₀ x = 0 := hu_eq.symm.trans hu_T
      have hxF₀ : x ∈ F₀ := ((hu₀_sep x hxU).1).mp hu_x
      have hconst : ∫ s in (0 : ℝ)..T, u₀ (localFlow U X s x) = ∫ _ in (0 : ℝ)..T, (0 : ℝ) :=
        intervalIntegral.integral_congr fun s hs ↦ by
          have hs_Icc : s ∈ Icc 0 T := by
            rw [Set.uIcc_of_le hT.le] at hs
            exact hs
          exact ((hu₀_sep _ (hc.localFlow_mem s hxU)).1).mpr (hF₀_finv x hxF₀ s hs_Icc.1)
      have hα0 : α x = 0 := by dsimp only [α]; rw [hconst, intervalIntegral.integral_zero, mul_zero]
      exact hx_Ioo.1.ne' hα0
    · have hxF₁ : x ∈ F₁ := ⟨hxU, hxV⟩
      have hu_x : u₀ x = 1 := ((hu₀_sep x hxU).2).mpr hxF₁
      have hu_T : u₀ (localFlow U X T x) = 1 := hu_eq.trans hu_x
      have hT_F₁ : localFlow U X T x ∈ F₁ :=
        ((hu₀_sep _ (hc.localFlow_mem T hxU)).2).mp hu_T
      have h2T_not : localFlow U X (2 * T) x ∉ W₁ := by
        intro h2T_W₁
        have h2T_eq : localFlow U X (2 * T) x = localFlow U X T (localFlow U X T x) := by
          rw [hc.localFlow_add hU hX T T hxU]; congr 1; ring
        rw [h2T_eq] at h2T_W₁
        exact hT_F₁.2 ⟨hc.localFlow_mem T hxU, h2T_W₁⟩
      have hα1 : α x = 1 := hα_eq_one_of_notMem_W₁ x hxU h2T_not
      exact hx_Ioo.2.ne hα1
  have hR_cov : chainRecurrentSetOn U X ⊆ U₁ ∪ U₀ := by
    intro x hxR
    have hxU : x ∈ U := (mem_chainRecurrentSetOn_iff.mp hxR).mem
    by_cases hxU₀ : x ∈ U₀
    · exact Or.inr hxU₀
    · left
      have hx2T_cl : localFlow U X (2 * T) x ∈ closure W₁ := by
        by_contra hnot
        exact hxU₀ ⟨hxU, hnot⟩
      have hx2T_F₀ : localFlow U X (2 * T) x ∈ F₀ := ⟨hx2T_cl, hc.localFlow_mem (2 * T) hxU⟩
      have hx3T_W₁ : localFlow U X (3 * T) x ∈ W₁ := by
        have h3T_eq : localFlow U X (3 * T) x = localFlow U X T (localFlow U X (2 * T) x) := by
          rw [hc.localFlow_add hU hX (2 * T) T hxU]; congr 1; ring
        rw [h3T_eq]
        exact hF₀_trap _ hx2T_F₀
      have hx3T_A : localFlow U X (3 * T) x ∈ A := hW₁_A hx3T_W₁
      have hx3T_R : localFlow U X (3 * T) x ∈ chainRecurrentSetOn U X :=
        (localFlow_mem_chainRecurrentSetOn_iff_of_isCompleteOn hU hX hc (3 * T) hxU).mpr hxR
      refine ⟨hxU, fun t ht ↦ ?_⟩
      obtain ⟨m₂, pts₂, times₂, hm₂, hptsU₂, hsteps₂, h0₂, hm₂_eq⟩ :=
        exists_strictLocalGaugeChain_to_localFlow_of_isChainRecurrentOn hU hX hc hx3T_R hT
          (t - 3 * T) hε₁_cont hε₁_pos
      have hdest : localFlow U X (t - 3 * T) (localFlow U X (3 * T) x) = localFlow U X t x := by
        rw [hc.localFlow_add hU hX (3 * T) (t - 3 * T) hxU, add_sub_cancel]
      rw [hdest] at hm₂_eq
      rcases hx3T_A with ⟨_, m₁, pts₁, times₁, hm₁, hptsU₁, hsteps₁, h0₁, hm₁_eq⟩
      refine ⟨hc.localFlow_mem t hxU, m₁ + m₂, Flow.appendPts m₁ pts₁ pts₂,
        Flow.appendTimes m₁ times₁ times₂, by omega, fun i hi ↦ ?_, fun i hi ↦ ?_, ?_, ?_⟩
      · simp only [Flow.appendPts_apply]; split_ifs with hin
        · exact hptsU₁ i hin
        · exact hptsU₂ (i - m₁) (by omega)
      · by_cases hin : i < m₁
        · have hi1 : i + 1 ≤ m₁ := hin
          simp only [Flow.appendTimes_apply, hin, ↓reduceIte, Flow.appendPts_apply, hin.le, hi1]
          exact hsteps₁ i hin
        · have hj : i - m₁ < m₂ := by omega
          have hnot1 : ¬ i + 1 ≤ m₁ := by omega
          have hsub1 : i + 1 - m₁ = i - m₁ + 1 := by omega
          simp only [Flow.appendTimes_apply, hin, ↓reduceIte]
          by_cases heq : i = m₁
          · subst heq
            have hnot_succ : ¬ i + 1 ≤ i := by omega
            simp only [Flow.appendPts_apply, le_refl, ↓reduceIte, hnot_succ, Nat.sub_self,
              add_tsub_cancel_left]
            rw [hm₁_eq, ← h0₂]
            exact hsteps₂ 0 hm₂
          · have hnot0 : ¬ i ≤ m₁ := by omega
            simp only [Flow.appendPts_apply, hnot0, ↓reduceIte, hnot1, hsub1]
            exact hsteps₂ (i - m₁) hj
      · simp [Flow.appendPts_apply, h0₁]
      · rw [Flow.appendPts_add_of_pos m₁ pts₁ pts₂ hm₂, hm₂_eq]
  -- Choose cutoff thresholds `(a, b, δ₀)` and smooth tolerance `η`
  have hparams : ∃ a b δ₀ : ℝ, 0 < a ∧ a < b ∧ b < 1 ∧ 0 < δ₀ ∧
      δ₀ ≤ a / 4 ∧ δ₀ ≤ (1 - b) / 4 ∧ (q = p → a < α p ∧ α p < b ∧ δ₀ ≤ α p - a ∧ δ₀ ≤ b - α p) :=
    by
      rcases hcase with rfl | ⟨hpR, _⟩
      · have hp_T_W₁ : localFlow U X T q ∈ W₁ := by
          refine ⟨hc.localFlow_mem T hqU, fun t ht ↦ ?_⟩
          rw [hc.localFlow_add hU hX T t hqU]
          exact hp_reach (T + t) (by linarith [ht.1])
        have hp_T_F₀ : localFlow U X T q ∈ F₀ :=
          ⟨subset_closure hp_T_W₁, hc.localFlow_mem T hqU⟩
        have hu_T : u₀ (localFlow U X T q) = 0 :=
          ((hu₀_sep _ (hc.localFlow_mem T hqU)).1).mpr hp_T_F₀
        have hu_q_ne0 : u₀ q ≠ 0 := by
          intro h0
          have hqF₀ : q ∈ F₀ := ((hu₀_sep q hqU).1).mp h0
          exact hq_not_cl (closure_mono hW₁_A hqF₀.1)
        have hu_q_pos : 0 < u₀ q := lt_of_le_of_ne (hu₀_bds q hqU).1 hu_q_ne0.symm
        let γ : ℝ → ℝ := fun s ↦ u₀ (localFlow U X s q)
        have hγ_cont : Continuous γ := by
          have hcd := (hc.contDiffOn_localFlow (l := 1) le_rfl hU hX).continuousOn
          have hfl : Continuous (fun s : ℝ ↦ localFlow U X s q) :=
            hcd.comp_continuous (continuous_id.prodMk continuous_const) fun s ↦ ⟨trivial, hqU⟩
          exact hu₀_cd.continuousOn.comp_continuous hfl fun s ↦ hc.localFlow_mem s hqU
        have hint_pos : 0 < ∫ s in (0 : ℝ)..T, γ s :=
          intervalIntegral.integral_pos hT hγ_cont.continuousOn
            (fun s _ ↦ (hu₀_bds _ (hc.localFlow_mem s hqU)).1)
            ⟨0, ⟨le_rfl, hT.le⟩, by simpa [γ, localFlow_zero] using hu_q_pos⟩
        have hdiff_pos : 0 < ∫ s in (0 : ℝ)..T, (1 - γ s) :=
          intervalIntegral.integral_pos hT (continuousOn_const.sub hγ_cont.continuousOn)
            (fun s _ ↦ sub_nonneg.mpr (hu₀_bds _ (hc.localFlow_mem s hqU)).2)
            ⟨T, ⟨hT.le, le_rfl⟩, by simp [γ, hu_T]⟩
        have hint_lt : ∫ s in (0 : ℝ)..T, γ s < T := by
          have heq : ∫ s in (0 : ℝ)..T, (1 - γ s) = T - ∫ s in (0 : ℝ)..T, γ s := by
            rw [intervalIntegral.integral_sub intervalIntegrable_const
              (hγ_cont.intervalIntegrable 0 T)]
            simp
          linarith
        have hαp_pos : 0 < α q := mul_pos (inv_pos.mpr hT) hint_pos
        have hαp_lt : α q < 1 := by
          calc α q = T⁻¹ * ∫ s in (0 : ℝ)..T, γ s := rfl
            _ < T⁻¹ * T := mul_lt_mul_of_pos_left hint_lt (inv_pos.mpr hT)
            _ = 1 := inv_mul_cancel₀ hT.ne'
        let a : ℝ := α q / 2
        let b : ℝ := (1 + α q) / 2
        have ha0 : 0 < a := by dsimp only [a]; linarith
        have hab : a < b := by dsimp only [a, b]; linarith
        have hb1 : b < 1 := by dsimp only [b]; linarith
        have hαa : 0 < α q - a := by dsimp only [a]; linarith
        have hbα : 0 < b - α q := by dsimp only [b]; linarith
        let δ₀ : ℝ := min (a / 4) (min ((1 - b) / 4) (min (α q - a) (b - α q)))
        refine ⟨a, b, δ₀, ha0, hab, hb1,
          lt_min (by linarith) (lt_min (by linarith) (lt_min hαa hbα)),
          min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
          fun _ ↦ ⟨by linarith, by linarith,
            (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),
            (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))⟩⟩
      · refine ⟨1 / 3, 2 / 3, 1 / 12, by norm_num, by norm_num, by norm_num, by norm_num,
          by norm_num, by norm_num, fun hqp ↦ ?_⟩
        exfalso
        subst hqp
        obtain ⟨m, pts, times, hm1, hptsU, hsteps, h0, hm⟩ :=
          exists_strictLocalGaugeChain_to_localFlow_of_isChainRecurrentOn hU hX hc hpR hT 0
            hε₁_cont hε₁_pos
        rw [localFlow_zero] at hm
        exact hq_not_cl (subset_closure ⟨hqU, m, pts, times, hm1, hptsU, hsteps, h0, hm⟩)
  obtain ⟨a, b, δ₀, ha0, hab, hb1, hδ₀_pos, hδ₀_a, hδ₀_b, hδ₀_p⟩ := hparams
  let η : E → ℝ := fun x ↦
    min δ₀ ((-Dynamics.orbitalDeriv X α x / 2 + max 0 (a / 2 - α x) + max 0 (α x - (1 + b) / 2)) /
      (1 + ‖X x‖))
  have hη_cont : ContinuousOn η U := by
    have horb_cont : ContinuousOn (Dynamics.orbitalDeriv X α) U :=
      Dynamics.continuousOn_orbitalDeriv hU hX.continuousOn hα_cd
    have hmax1_cont : ContinuousOn (fun x ↦ max (0 : ℝ) (a / 2 - α x)) U :=
      continuousOn_const.sup (continuousOn_const.sub hα_cd.continuousOn)
    have hmax2_cont : ContinuousOn (fun x ↦ max (0 : ℝ) (α x - (1 + b) / 2)) U :=
      continuousOn_const.sup (hα_cd.continuousOn.sub continuousOn_const)
    have hnum_cont : ContinuousOn
        (fun x ↦ -Dynamics.orbitalDeriv X α x / 2 + max 0 (a / 2 - α x) +
          max 0 (α x - (1 + b) / 2)) U :=
      ((horb_cont.neg.div_const 2).add hmax1_cont).add hmax2_cont
    have hden_cont : ContinuousOn (fun x ↦ 1 + ‖X x‖) U :=
      continuousOn_const.add hX.continuousOn.norm
    have hdiv_cont : ContinuousOn
        (fun x ↦ (-Dynamics.orbitalDeriv X α x / 2 + max 0 (a / 2 - α x) +
          max 0 (α x - (1 + b) / 2)) / (1 + ‖X x‖)) U :=
      hnum_cont.div hden_cont fun x _ ↦ by positivity
    exact continuousOn_const.inf hdiv_cont
  have hη_pos : ∀ x ∈ U, 0 < η x := by
    intro x hxU
    refine lt_min hδ₀_pos (div_pos ?_ (by positivity))
    rcases lt_or_ge (α x) (a / 2) with hlt_lo | hge_lo
    · have h1 : 0 ≤ -Dynamics.orbitalDeriv X α x / 2 := by linarith [hα_nonpos x hxU]
      have h2 : 0 < max 0 (a / 2 - α x) := lt_max_of_lt_right (sub_pos.mpr hlt_lo)
      have h3 : 0 ≤ max 0 (α x - (1 + b) / 2) := le_max_left _ _
      linarith
    · rcases lt_or_ge ((1 + b) / 2) (α x) with hgt_hi | hle_hi
      · have h1 : 0 ≤ -Dynamics.orbitalDeriv X α x / 2 := by linarith [hα_nonpos x hxU]
        have h2 : 0 ≤ max 0 (a / 2 - α x) := le_max_left _ _
        have h3 : 0 < max 0 (α x - (1 + b) / 2) := lt_max_of_lt_right (sub_pos.mpr hgt_hi)
        linarith
      · have hα_Ioo : α x ∈ Ioo 0 1 := ⟨(by linarith : 0 < a / 2).trans_le hge_lo,
          hle_hi.trans_lt (by linarith)⟩
        have h1 : 0 < -Dynamics.orbitalDeriv X α x / 2 := by linarith [hα_strict x hxU hα_Ioo]
        have h2 : 0 ≤ max 0 (a / 2 - α x) := le_max_left _ _
        have h3 : 0 ≤ max 0 (α x - (1 + b) / 2) := le_max_left _ _
        linarith
  obtain ⟨ã, hã_cd, hã_c0, hã_c1⟩ := exists_contDiffOn_c1_approx hU hα_cd hη_cont hη_pos
  have hã_diff : DifferentiableOn ℝ ã U :=
    (hã_cd.of_le (by simp)).differentiableOn one_ne_zero
  let β : E → ℝ := fun x ↦ Real.smoothTransition ((ã x - a) / (b - a))
  have hβ_cd : ContDiffOn ℝ (⊤ : ℕ∞) β U :=
    Real.smoothTransition.contDiff.contDiffOn.comp
      ((hã_cd.sub contDiffOn_const).div_const (b - a)) fun _ _ ↦ mem_univ _
  have hβ_bds : ∀ x ∈ U, 0 ≤ β x ∧ β x ≤ 1 := fun x _ ↦
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hã_orb_neg : ∀ x ∈ U, ã x ∈ Ioo a b → Dynamics.orbitalDeriv X ã x < 0 := by
    intro x hxU ⟨hx_gt, hx_lt⟩
    have h0 := hã_c0 x hxU
    have h1 := hã_c1 x hxU
    have hη_le_δ : η x ≤ δ₀ := min_le_left _ _
    have hn : ‖ã x - α x‖ < η x := h0
    rw [Real.norm_eq_abs] at hn
    have hdiff_abs : |ã x - α x| < δ₀ := hn.trans_le hη_le_δ
    have hα_gt : a / 2 < α x := by
      have := (abs_lt.mp hdiff_abs).2
      linarith
    have hα_lt : α x < (1 + b) / 2 := by
      have := (abs_lt.mp hdiff_abs).1
      linarith
    have hmax1 : max 0 (a / 2 - α x) = 0 := max_eq_left (sub_nonpos.mpr hα_gt.le)
    have hmax2 : max 0 (α x - (1 + b) / 2) = 0 := max_eq_left (sub_nonpos.mpr hα_lt.le)
    have hη_le_orb : η x ≤ (-Dynamics.orbitalDeriv X α x / 2) / (1 + ‖X x‖) := by
      calc η x ≤ (-Dynamics.orbitalDeriv X α x / 2 + max 0 (a / 2 - α x) +
            max 0 (α x - (1 + b) / 2)) / (1 + ‖X x‖) := min_le_right _ _
        _ = (-Dynamics.orbitalDeriv X α x / 2) / (1 + ‖X x‖) := by
          rw [hmax1, hmax2, add_zero, add_zero]
    have hden_pos : 0 < 1 + ‖X x‖ := by positivity
    have hα_Ioo : α x ∈ Ioo 0 1 := ⟨(by linarith : 0 < a / 2).trans hα_gt,
      hα_lt.trans (by linarith)⟩
    have hα_neg : Dynamics.orbitalDeriv X α x < 0 := hα_strict x hxU hα_Ioo
    have horb_diff : |Dynamics.orbitalDeriv X ã x - Dynamics.orbitalDeriv X α x| ≤
        ‖fderiv ℝ ã x - fderiv ℝ α x‖ * ‖X x‖ := by
      rw [Dynamics.orbitalDeriv_def, Dynamics.orbitalDeriv_def, ← sub_apply]
      exact (fderiv ℝ ã x - fderiv ℝ α x).le_opNorm (X x)
    have hprod_lt :
        ‖fderiv ℝ ã x - fderiv ℝ α x‖ * ‖X x‖ < -Dynamics.orbitalDeriv X α x / 2 := by
      calc ‖fderiv ℝ ã x - fderiv ℝ α x‖ * ‖X x‖
          ≤ ‖fderiv ℝ ã x - fderiv ℝ α x‖ * (1 + ‖X x‖) :=
            mul_le_mul_of_nonneg_left (by linarith [norm_nonneg (X x)]) (norm_nonneg _)
        _ < η x * (1 + ‖X x‖) := mul_lt_mul_of_pos_right h1 hden_pos
        _ ≤ ((-Dynamics.orbitalDeriv X α x / 2) / (1 + ‖X x‖)) * (1 + ‖X x‖) :=
            mul_le_mul_of_nonneg_right hη_le_orb hden_pos.le
        _ = -Dynamics.orbitalDeriv X α x / 2 := div_mul_cancel₀ _ hden_pos.ne'
    linarith [(abs_lt.mp (horb_diff.trans_lt hprod_lt)).2]
  have hβ_fderiv : ∀ x ∈ U,
      fderiv ℝ β x = (deriv Real.smoothTransition ((ã x - a) / (b - a)) * (b - a)⁻¹) •
        fderiv ℝ ã x := by
    intro x hxU
    have hã_at : DifferentiableAt ℝ ã x := hã_diff.differentiableAt (hU.mem_nhds hxU)
    have ht_fd : HasFDerivAt (fun y ↦ (ã y - a) / (b - a)) ((b - a)⁻¹ • fderiv ℝ ã x) x := by
      simpa [div_eq_mul_inv, mul_comm] using
        ((hã_at.hasFDerivAt.sub (hasFDerivAt_const a x)).const_mul (b - a)⁻¹)
    have hcomp := ht_fd.smoothTransition
    simpa [β, smul_smul] using hcomp.fderiv
  have hβ_orb_eq : ∀ x ∈ U,
      Dynamics.orbitalDeriv X β x =
        (deriv Real.smoothTransition ((ã x - a) / (b - a)) * (b - a)⁻¹) *
          Dynamics.orbitalDeriv X ã x := by
    intro x hxU
    rw [Dynamics.orbitalDeriv_def, hβ_fderiv x hxU, smul_apply, smul_eq_mul,
      Dynamics.orbitalDeriv_def]
  have hβ_strict : ∀ x ∈ U, β x ∈ Ioo 0 1 → Dynamics.orbitalDeriv X β x < 0 := by
    intro x hxU ⟨hx_pos, hx_lt1⟩
    let t : ℝ := (ã x - a) / (b - a)
    have ht_pos : 0 < t := by
      by_contra hle
      exact hx_pos.ne' (Real.smoothTransition.zero_of_nonpos (not_lt.mp hle))
    have ht_lt1 : t < 1 := by
      by_contra hge
      exact hx_lt1.ne (Real.smoothTransition.one_of_one_le (not_lt.mp hge))
    have ht_Ioo : t ∈ Ioo 0 1 := ⟨ht_pos, ht_lt1⟩
    have hã_Ioo : ã x ∈ Ioo a b := by
      have h1 : 0 < ã x - a := (div_pos_iff_of_pos_right (sub_pos.mpr hab)).mp ht_pos
      have h2 : ã x - a < b - a := (div_lt_one (sub_pos.mpr hab)).mp ht_lt1
      exact ⟨by linarith, by linarith⟩
    rw [hβ_orb_eq x hxU]
    have hd_pos : 0 < deriv Real.smoothTransition t * (b - a)⁻¹ :=
      mul_pos (smoothTransition_deriv_pos_iff.mpr ht_Ioo) (inv_pos.mpr (sub_pos.mpr hab))
    exact mul_neg_of_pos_of_neg hd_pos (hã_orb_neg x hxU hã_Ioo)
  have hβ_lyap : IsLyapunovOn (⊤ : ℕ∞) U X β := by
    refine isLyapunovOn_iff.mpr ⟨hβ_cd, fun x hxU ↦ ?_, fun x hxU hg ↦ ?_⟩
    · by_cases ht : (ã x - a) / (b - a) ∈ Ioo 0 1
      · have hβ_Ioo : β x ∈ Ioo 0 1 :=
          ⟨Real.smoothTransition.pos_of_pos ht.1, Real.smoothTransition.lt_one_of_lt_one ht.2⟩
        exact (hβ_strict x hxU hβ_Ioo).le
      · rw [hβ_orb_eq x hxU, smoothTransition_deriv_eq_zero_iff.mpr ht, zero_mul, zero_mul]
    · have ht : (ã x - a) / (b - a) ∈ Ioo 0 1 := by
        by_contra hnot
        have hfd0 : fderiv ℝ β x = 0 := by
          rw [hβ_fderiv x hxU, smoothTransition_deriv_eq_zero_iff.mpr hnot, zero_mul, zero_smul]
        exact hg (by rw [gradient, hfd0, map_zero])
      exact hβ_strict x hxU
        ⟨Real.smoothTransition.pos_of_pos ht.1, Real.smoothTransition.lt_one_of_lt_one ht.2⟩
  have hβ_U₁ : ∀ x ∈ U₁, β x = 0 := fun x hxU₁ ↦ by
    have h0 := hã_c0 x (hW₁_U hxU₁)
    have hα0 : α x = 0 := hU₁_α x hxU₁
    have hη_le : η x ≤ δ₀ := min_le_left _ _
    have hã_le : ã x ≤ a := by
      have hn : ‖ã x - α x‖ < η x := h0
      rw [Real.norm_eq_abs] at hn
      have hdiff : |ã x - α x| < δ₀ := hn.trans_le hη_le
      have := (abs_lt.mp hdiff).2
      linarith
    exact Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hã_le) (sub_pos.mpr hab).le)
  have hβ_U₀ : ∀ x ∈ U₀, β x = 1 := fun x hxU₀ ↦ by
    have h0 := hã_c0 x hxU₀.1
    have hα1 : α x = 1 := hU₀_α x hxU₀
    have hη_le : η x ≤ δ₀ := min_le_left _ _
    have hã_ge : b ≤ ã x := by
      have hn : ‖ã x - α x‖ < η x := h0
      rw [Real.norm_eq_abs] at hn
      have hdiff : |ã x - α x| < δ₀ := hn.trans_le hη_le
      have := (abs_lt.mp hdiff).1
      linarith
    exact Real.smoothTransition.one_of_one_le
      ((one_le_div (sub_pos.mpr hab)).mpr (by linarith))
  have hβ_R : ∀ x ∈ chainRecurrentSetOn U X, (β x = 0 ∨ β x = 1) ∧ gradient β x = 0 := by
    intro x hxR
    rcases hR_cov hxR with hx₁ | hx₀
    · refine ⟨Or.inl (hβ_U₁ x hx₁), ?_⟩
      have hev := Set.EqOn.eventuallyEq_of_mem hβ_U₁ (hU₁_open.mem_nhds hx₁)
      simp only [gradient, hev.fderiv_eq, fderiv_const_apply, map_zero]
    · refine ⟨Or.inr (hβ_U₀ x hx₀), ?_⟩
      have hev := Set.EqOn.eventuallyEq_of_mem hβ_U₀ (hU₀_open.mem_nhds hx₀)
      simp only [gradient, hev.fderiv_eq, fderiv_const_apply, map_zero]
  refine ⟨β, hβ_lyap, hβ_bds, hβ_R, fun x _ y _ hxy ↦
      hβ_lyap.eq_of_chainTransitiveRelOn_of_image_subset_zero_one le_top hU hX hc hβ_strict
        (fun z hz ↦ (hβ_R z hz).1) hxy,
    fun hqp ↦ ?_, fun hpR hqR ↦ ?_⟩
  · subst hqp
    obtain ⟨hpa, hpb, hδ_a, hδ_b⟩ := hδ₀_p rfl
    have h0 := hã_c0 q hqU
    have hη_le : η q ≤ δ₀ := min_le_left _ _
    have hn : ‖ã q - α q‖ < η q := h0
    rw [Real.norm_eq_abs] at hn
    have hdiff : |ã q - α q| < δ₀ := hn.trans_le hη_le
    have hã_gt : a < ã q := by linarith [(abs_lt.mp hdiff).1]
    have hã_lt : ã q < b := by linarith [(abs_lt.mp hdiff).2]
    have ht_Ioo : (ã q - a) / (b - a) ∈ Ioo 0 1 :=
      ⟨div_pos (sub_pos.mpr hã_gt) (sub_pos.mpr hab),
        (div_lt_one (sub_pos.mpr hab)).mpr (by linarith)⟩
    exact hβ_strict q hqU
      ⟨Real.smoothTransition.pos_of_pos ht_Ioo.1, Real.smoothTransition.lt_one_of_lt_one ht_Ioo.2⟩
  · have hp_W₁ : p ∈ W₁ := ⟨hpU, fun t ht ↦ by
      obtain ⟨m, pts, times, hm1, hptsU, hsteps, h0, hm⟩ :=
        exists_strictLocalGaugeChain_to_localFlow_of_isChainRecurrentOn hU hX hc hpR hT t
          hε₁_cont hε₁_pos
      exact ⟨hc.localFlow_mem t hpU, m, pts, times, hm1, hptsU, hsteps, h0, hm⟩⟩
    have hq_not_U₁ : q ∉ U₁ := fun hqW₁ ↦ hq_not_cl (subset_closure (hW₁_A hqW₁))
    have hq_U₀ : q ∈ U₀ := (hR_cov hqR).resolve_left hq_not_U₁
    exact ⟨hβ_U₁ p hp_W₁, hβ_U₀ q hq_U₀⟩

/-- Smooth pair Lyapunov function separating a point $p \in U \setminus \mathcal{R}_X$: there
exists $\beta : E \to \mathbb{R}$ which is a $C^\infty$-Lyapunov function on $U$ taking values in
$[0, 1]$, maps $\mathcal{R}_X$ into $\{0, 1\}$ with $\nabla \beta = 0$ on $\mathcal{R}_X$, is
constant on every chain-transitive component, and satisfies $\dot{\beta}_X(p) < 0$. -/
theorem exists_pairLyapunovOn_of_notMem_chainRecurrentSetOn
    {U : Set E} (hU : IsOpen U) {X : E → E} (hX : ContDiffOn ℝ 1 X U) (hc : IsCompleteOn U X)
    {p : E} (hp : p ∈ U \ chainRecurrentSetOn U X) :
    ∃ β : E → ℝ, IsLyapunovOn (⊤ : ℕ∞) U X β ∧ (∀ x ∈ U, 0 ≤ β x ∧ β x ≤ 1) ∧
      (∀ x ∈ chainRecurrentSetOn U X, (β x = 0 ∨ β x = 1) ∧ gradient β x = 0) ∧
      (∀ x ∈ chainRecurrentSetOn U X, ∀ y ∈ chainRecurrentSetOn U X,
        ChainTransitiveRelOn U X x y → β x = β y) ∧
      Dynamics.orbitalDeriv X β p < 0 := by
  have hnot_cr : ¬ IsChainRecurrentOn U X p := fun h ↦ hp.2 (mem_chainRecurrentSetOn_iff.mpr h)
  rw [isChainRecurrentOn_iff_strict] at hnot_cr
  push Not at hnot_cr
  obtain ⟨T, hT, ε, hε_cont, hε_pos, hp_not⟩ := hnot_cr hp.1
  have hp_not_reach : p ∉ strictForwardReachableOn U X ε T p := fun hmem ↦ by
    rcases hmem with ⟨_, m, pts, times, hm1, hptsU, hsteps, h0, hm⟩
    exact hp_not m pts times hm1 hptsU hsteps h0 hm
  obtain ⟨ε₁, hε₁_cont, hε₁_pos, -, hp_not_cl⟩ :=
    exists_strictForwardReachableOn_notMem_closure hU hε_cont hε_pos hp.1 hp_not_reach
  obtain ⟨β, hβ_lyap, hβ_bds, hβ_R, hβ_eq, hβ_neg, -⟩ :=
    exists_pairLyapunovOn_of_notMem_closure_strictForwardReachableOn hU hX hc hε₁_cont hε₁_pos
      hT hp.1 hp.1 hp_not_cl (Or.inl rfl)
  exact ⟨β, hβ_lyap, hβ_bds, hβ_R, hβ_eq, hβ_neg rfl⟩

/-- Smooth pair Lyapunov function separating two non-chain-equivalent points $q_1, q_2 \in
\mathcal{R}_X$: there exists $\beta : E \to \mathbb{R}$ which is a $C^\infty$-Lyapunov function
on $U$ taking values in $[0, 1]$, maps $\mathcal{R}_X$ into $\{0, 1\}$ with $\nabla \beta = 0$
on $\mathcal{R}_X$, is constant on every chain-transitive component, and satisfies
$|\beta(q_1) - \beta(q_2)| = 1$ (in particular $1/2 < |\beta(q_1) - \beta(q_2)|$). -/
theorem exists_pairLyapunovOn_of_not_chainTransitiveRelOn
    {U : Set E} (hU : IsOpen U) {X : E → E} (hX : ContDiffOn ℝ 1 X U) (hc : IsCompleteOn U X)
    {q₁ q₂ : E} (hq₁ : q₁ ∈ chainRecurrentSetOn U X) (hq₂ : q₂ ∈ chainRecurrentSetOn U X)
    (hnot : ¬ ChainTransitiveRelOn U X q₁ q₂) :
    ∃ β : E → ℝ, IsLyapunovOn (⊤ : ℕ∞) U X β ∧ (∀ x ∈ U, 0 ≤ β x ∧ β x ≤ 1) ∧
      (∀ x ∈ chainRecurrentSetOn U X, (β x = 0 ∨ β x = 1) ∧ gradient β x = 0) ∧
      (∀ x ∈ chainRecurrentSetOn U X, ∀ y ∈ chainRecurrentSetOn U X,
        ChainTransitiveRelOn U X x y → β x = β y) ∧
      1 / 2 < |β q₁ - β q₂| := by
  have hq₁U : q₁ ∈ U := (mem_chainRecurrentSetOn_iff.mp hq₁).mem
  have hq₂U : q₂ ∈ U := (mem_chainRecurrentSetOn_iff.mp hq₂).mem
  rcases chainTransitiveRelOn_not_dichotomy hq₁ hq₂ hnot with
    ⟨ε, hε_cont, hε_pos, hq₂_not⟩ | ⟨ε, hε_cont, hε_pos, hq₁_not⟩
  · obtain ⟨ε₁, hε₁_cont, hε₁_pos, -, hq₂_not_cl⟩ :=
      exists_strictForwardReachableOn_notMem_closure hU hε_cont hε_pos hq₂U hq₂_not
    obtain ⟨β, hβ_lyap, hβ_bds, hβ_R, hβ_eq, -, hsep⟩ :=
      exists_pairLyapunovOn_of_notMem_closure_strictForwardReachableOn hU hX hc hε₁_cont hε₁_pos
        one_pos hq₁U hq₂U hq₂_not_cl (Or.inr ⟨hq₁, hq₂⟩)
    obtain ⟨h1, h2⟩ := hsep hq₁ hq₂
    refine ⟨β, hβ_lyap, hβ_bds, hβ_R, hβ_eq, ?_⟩
    rw [h1, h2]
    norm_num
  · obtain ⟨ε₁, hε₁_cont, hε₁_pos, -, hq₁_not_cl⟩ :=
      exists_strictForwardReachableOn_notMem_closure hU hε_cont hε_pos hq₁U hq₁_not
    obtain ⟨β, hβ_lyap, hβ_bds, hβ_R, hβ_eq, -, hsep⟩ :=
      exists_pairLyapunovOn_of_notMem_closure_strictForwardReachableOn hU hX hc hε₁_cont hε₁_pos
        one_pos hq₂U hq₁U hq₁_not_cl (Or.inr ⟨hq₂, hq₁⟩)
    obtain ⟨h2, h1⟩ := hsep hq₂ hq₁
    refine ⟨β, hβ_lyap, hβ_bds, hβ_R, hβ_eq, ?_⟩
    rw [h1, h2]
    norm_num

end PairConstruction

end ODE
