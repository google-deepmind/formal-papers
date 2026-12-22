/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.VariationalAnalysis.LimitingSubdiff
public import TauCeti.Analysis.GradientFlow.MoreauYosida.Basic

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Nonsmooth Kurdyka–Łojasiewicz Descent and Nonconvex Proximal Backtracking

This module develops the Attouch–Bolte–Svaiter / Bolte–Sabach–Teboulle abstract finite-length
convergence framework for nonconvex nonsmooth descent sequences under the subdifferential
Kurdyka–Łojasiewicz (`KL`) property, together with nonconvex proximal optimality, finite-dimensional
resolvent existence, and curvilinear Armijo backtracking:

1. **Omega-limit sets and abstract KL descent convergence**: `PaperLib.Optimization.omegaLimitSet`,
   compactness, nonemptiness, distance decay `infDist (z k) (omegaLimitSet z) → 0` for bounded
   sequences on proper metric spaces, and the abstract finite-length global convergence theorem
   `PaperLib.Optimization.summable_norm_sub_and_tendsto_of_kl_descent`.
2. **Nonconvex proximal optimality and curvilinear Armijo backtracking**: Fréchet and limiting
   subdifferential optimality of `TauCeti.moreauYosidaResolvent` steps
   (`PaperLib.Optimization.innerSL_prox_mem_frechetSubdiff`,
   `PaperLib.Optimization.toDual_prox_mem_frechetSubdiff`,
   `PaperLib.Optimization.toDual_prox_mem_limitingSubdiff`), nonconvex sufficient decrease
   (`PaperLib.Optimization.apply_add_le_sub_of_mem_moreauYosidaResolvent`,
   `PaperLib.Optimization.curvilinear_armijo_of_mul_le`), finite-dimensional resolvent nonemptiness
   (`PaperLib.Optimization.nonempty_moreauYosidaResolvent_of_bddBelow`), and finite termination
   with explicit lower stepsize bounds for curvilinear Armijo backtracking
   (`PaperLib.Optimization.exists_backtracking_step_curvilinear_armijo`,
   `PaperLib.Optimization.curvilinear_armijo_accepted_stepsize_bounds`).

## Main definitions

* `PaperLib.Optimization.omegaLimitSet`: the set of cluster points of a sequence `z : ℕ → X` in
  a topological space `X`.

## Main results

* `PaperLib.Optimization.isClosed_omegaLimitSet`,
  `PaperLib.Optimization.mem_omegaLimitSet_iff_exists_subseq`,
  `PaperLib.Optimization.isCompact_omegaLimitSet_of_isBounded`,
  `PaperLib.Optimization.nonempty_omegaLimitSet_of_isBounded`,
  `PaperLib.Optimization.tendsto_infDist_omegaLimitSet_of_isBounded`.
* `PaperLib.Optimization.summable_norm_sub_and_tendsto_of_kl_descent`: abstract finite-length
  global convergence under the subdifferential KL property.
* `PaperLib.Optimization.innerSL_prox_mem_frechetSubdiff`,
  `PaperLib.Optimization.toDual_prox_mem_frechetSubdiff`,
  `PaperLib.Optimization.toDual_prox_mem_limitingSubdiff`.
* `PaperLib.Optimization.apply_add_le_sub_of_mem_moreauYosidaResolvent`,
  `PaperLib.Optimization.curvilinear_armijo_of_mul_le`,
  `PaperLib.Optimization.exists_backtracking_step_curvilinear_armijo`,
  `PaperLib.Optimization.curvilinear_armijo_accepted_stepsize_bounds`,
  `PaperLib.Optimization.nonempty_moreauYosidaResolvent_of_bddBelow`.

## References

* H. Attouch, J. Bolte, P. Redont, and A. Soubeyran, "Proximal Alternating Minimization and
  Projection Methods for Nonconvex Problems: An Approach Based on the Kurdyka–Łojasiewicz
  Inequality," *Mathematics of Operations Research* 35 (2010), 438–457,
  DOI `10.1287/moor.1100.0449`.
* H. Attouch, J. Bolte, and B. F. Svaiter, "Convergence of descent methods for semi-algebraic
  and tame problems: proximal algorithms, forward-backward splitting, and regularized
  Gauss-Seidel methods," *Mathematical Programming* 137 (2013; published online 2011), 91–129,
  DOI `10.1007/s10107-011-0484-9`.
* J. Bolte, S. Sabach, and M. Teboulle, "Proximal alternating linearized minimization for
  nonconvex and nonsmooth problems," *Mathematical Programming* 146 (2014; published online 2013),
  459–494, DOI `10.1007/s10107-013-0701-9`.
* R. T. Rockafellar and R. J.-B. Wets, *Variational Analysis*, Springer, 1998,
  DOI `10.1007/978-3-642-02431-3`.
* A. Beck, *First-Order Methods in Optimization*, SIAM, 2017,
  DOI `10.1137/1.9781611974997`.
-/

public section

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace PaperLib.Optimization

open TauCeti (moreauYosidaResolvent apply_add_le_apply_add_of_mem_moreauYosidaResolvent
  mem_moreauYosidaResolvent_iff_isMinOn coe_edist_sq_div_eq_coe_dist_sq_div)

/-! ### Omega-limit sets and abstract nonsmooth KL descent convergence -/

section OmegaLimit

/-- The ω-limit set (set of cluster points) of a sequence `z : ℕ → X` in a topological space `X`.
-/
@[expose] def omegaLimitSet {X : Type*} [TopologicalSpace X] (z : ℕ → X) : Set X :=
  {x | MapClusterPt x atTop z}

/-- Defining formula for `PaperLib.Optimization.omegaLimitSet`. -/
theorem omegaLimitSet_def {X : Type*} [TopologicalSpace X] (z : ℕ → X) :
    omegaLimitSet z = {x | MapClusterPt x atTop z} := rfl

/-- Membership characterization for `PaperLib.Optimization.omegaLimitSet`. -/
@[simp, grind =] theorem mem_omegaLimitSet_iff {X : Type*} [TopologicalSpace X]
    {z : ℕ → X} {x : X} : x ∈ omegaLimitSet z ↔ MapClusterPt x atTop z := Iff.rfl

/-- Characterization of `omegaLimitSet` as the decreasing intersection of tail closures. -/
theorem omegaLimitSet_eq_iInter_closure {X : Type*} [TopologicalSpace X] (z : ℕ → X) :
    omegaLimitSet z = ⋂ n : ℕ, closure (z '' Ici n) := by
  ext x
  rw [mem_omegaLimitSet_iff, mem_iInter]
  simp only [MapClusterPt, clusterPt_iff_nonempty, mem_closure_iff_nhds]
  constructor
  · intro hx n U hU
    have hmem : z '' Ici n ∈ map z atTop :=
      Filter.mem_map.2 (eventually_atTop.2 ⟨n, fun m hm ↦ ⟨m, hm, rfl⟩⟩)
    obtain ⟨y, hyU, hyz⟩ := hx hU hmem
    exact ⟨y, hyU, hyz⟩
  · intro hx U hU V hV
    obtain ⟨n, hn⟩ := eventually_atTop.1 (Filter.mem_map.1 hV)
    obtain ⟨y, hyU, ⟨m, hm, rfl⟩⟩ := hx n U hU
    exact ⟨z m, hyU, hn m hm⟩

/-- The ω-limit set of any sequence in a topological space is closed. -/
theorem isClosed_omegaLimitSet {X : Type*} [TopologicalSpace X] (z : ℕ → X) :
    IsClosed (omegaLimitSet z) := by
  rw [omegaLimitSet_eq_iInter_closure]
  exact isClosed_iInter fun _ ↦ isClosed_closure

/-- In a first-countable space, `x ∈ omegaLimitSet z` iff `x` is the limit of a strictly
increasing subsequence of `z`. -/
theorem mem_omegaLimitSet_iff_exists_subseq {X : Type*} [TopologicalSpace X]
    [FirstCountableTopology X] {z : ℕ → X} {x : X} :
    x ∈ omegaLimitSet z ↔ ∃ σ : ℕ → ℕ, StrictMono σ ∧ Tendsto (z ∘ σ) atTop (𝓝 x) :=
  ⟨fun hx ↦ hx.tendsto_subseq,
    fun ⟨_, hσ, hlim⟩ ↦ hlim.mapClusterPt.of_comp hσ.tendsto_atTop⟩

/-- If `z` converges to `x`, then `x ∈ omegaLimitSet z`. -/
theorem mem_omegaLimitSet_of_tendsto {X : Type*} [TopologicalSpace X] {z : ℕ → X} {x : X}
    (h : Tendsto z atTop (𝓝 x)) : x ∈ omegaLimitSet z :=
  h.mapClusterPt

/-- For a bounded sequence on a proper metric space, `omegaLimitSet z` is compact. -/
theorem isCompact_omegaLimitSet_of_isBounded {X : Type*} [MetricSpace X] [ProperSpace X]
    {z : ℕ → X} (hbdd : Bornology.IsBounded (range z)) :
    IsCompact (omegaLimitSet z) := by
  have hsub : omegaLimitSet z ⊆ closure (range z) := by
    rw [omegaLimitSet_eq_iInter_closure]
    exact (iInter_subset _ 0).trans (closure_mono (image_subset_range _ _))
  exact hbdd.isCompact_closure.of_isClosed_subset (isClosed_omegaLimitSet z) hsub

/-- For a bounded sequence on a proper metric space, `omegaLimitSet z` is nonempty. -/
theorem nonempty_omegaLimitSet_of_isBounded {X : Type*} [MetricSpace X] [ProperSpace X]
    {z : ℕ → X} (hbdd : Bornology.IsBounded (range z)) :
    (omegaLimitSet z).Nonempty := by
  have hcomp : IsCompact (closure (range z)) := hbdd.isCompact_closure
  obtain ⟨x, _, σ, hσ, hlim⟩ := hcomp.tendsto_subseq fun k ↦ subset_closure (mem_range_self k)
  exact ⟨x, mem_omegaLimitSet_iff_exists_subseq.2 ⟨σ, hσ, hlim⟩⟩

/-- For a bounded sequence on a proper metric space, `Metric.infDist (z k) (omegaLimitSet z) → 0`.
-/
theorem tendsto_infDist_omegaLimitSet_of_isBounded {X : Type*} [MetricSpace X] [ProperSpace X]
    {z : ℕ → X} (hbdd : Bornology.IsBounded (range z)) :
    Tendsto (fun k ↦ Metric.infDist (z k) (omegaLimitSet z)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  by_contra hnot
  push Not at hnot
  have hex : ∀ n : ℕ, ∃ k ≥ n, ε ≤ Metric.infDist (z k) (omegaLimitSet z) := fun n ↦ by
    obtain ⟨k, hkn, hk⟩ := hnot n
    rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg] at hk
    exact ⟨k, hkn, hk⟩
  choose f hf_ge hf_dist using hex
  let σ : ℕ → ℕ := Nat.rec (f 0) (fun _ prev ↦ f (prev + 1))
  have hσ_mono : StrictMono σ := strictMono_nat_of_lt_succ fun n ↦
    Nat.lt_of_succ_le (hf_ge (σ n + 1))
  have hσ_dist : ∀ n, ε ≤ Metric.infDist (z (σ n)) (omegaLimitSet z) := fun n ↦ by
    cases n with
    | zero => exact hf_dist 0
    | succ n => exact hf_dist (σ n + 1)
  obtain ⟨x, _, τ, hτ, hlim⟩ :=
    hbdd.isCompact_closure.tendsto_subseq fun n ↦ subset_closure (mem_range_self (σ n))
  have hxΩ : x ∈ omegaLimitSet z :=
    mem_omegaLimitSet_iff_exists_subseq.2 ⟨σ ∘ τ, hσ_mono.comp hτ, hlim⟩
  have hdist_lim : Tendsto (fun j ↦ dist (z (σ (τ j))) x) atTop (𝓝 0) := by
    simpa [dist_self] using (hlim.dist (tendsto_const_nhds (x := x)))
  obtain ⟨J, hJ⟩ := Metric.tendsto_atTop.1 hdist_lim ε hε
  have hlt : dist (z (σ (τ J))) x < ε := by
    simpa [Real.dist_eq, abs_of_nonneg dist_nonneg] using hJ J le_rfl
  linarith [Metric.infDist_le_dist_of_mem (x := z (σ (τ J))) hxΩ, hσ_dist (τ J)]

end OmegaLimit

section AbstractKLDescent

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Abstract nonsmooth Kurdyka–Łojasiewicz finite-length convergence theorem**
(Attouch–Bolte–Svaiter 2013; Bolte–Sabach–Teboulle 2014). Let `φ : E → EReal` never take `-∞` and
satisfy `VariationalAnalysis.IsSubdiffKLFun φ` on a finite-dimensional real normed space `E`. If a
bounded sequence `z : ℕ → E` with `∀ k, φ (z k) ≠ ⊤` satisfies:
- (H1, sufficient decrease): `∃ a > 0, ∀ k, φ (z (k + 1)) + a * ‖z (k + 1) - z k‖² ≤ φ (z k)`,
- (H2, relative error): `∃ b > 0, ∀ k, ∃ w ∈ limitingSubdiff φ (z (k + 1)),
  ‖w‖ ≤ b * ‖z (k + 1) - z k‖`,
- (H3, subsequence continuity): every convergent subsequence `z ∘ σ → x` has `φ x ≠ ⊤` and
  `(φ (z (σ j))).toReal → (φ x).toReal`,
then every cluster point of `z` is a critical point of `φ`, `φ` takes a constant finite limit value
on `omegaLimitSet z`, `z` has finite length `Summable (fun k ↦ ‖z (k + 1) - z k‖)`, and `z`
converges to a critical point `z_star` of `φ`. -/
theorem summable_norm_sub_and_tendsto_of_kl_descent {φ : E → EReal} {z : ℕ → E}
    (hbot : ∀ x, φ x ≠ ⊥)
    (hkl : VariationalAnalysis.IsSubdiffKLFun φ)
    (hbdd : Bornology.IsBounded (range z))
    (htop : ∀ k, φ (z k) ≠ ⊤)
    (hH1 : ∃ a > (0 : ℝ), ∀ k,
      φ (z (k + 1)) + ((a * ‖z (k + 1) - z k‖ ^ 2 : ℝ) : EReal) ≤ φ (z k))
    (hH2 : ∃ b > (0 : ℝ), ∀ k,
      ∃ w ∈ VariationalAnalysis.limitingSubdiff φ (z (k + 1)), ‖w‖ ≤ b * ‖z (k + 1) - z k‖)
    (hH3 : ∀ (x : E) (σ : ℕ → ℕ), StrictMono σ → Tendsto (z ∘ σ) atTop (𝓝 x) →
      φ x ≠ ⊤ ∧ Tendsto (fun j ↦ (φ (z (σ j))).toReal) atTop (𝓝 (φ x).toReal)) :
    (∀ x ∈ omegaLimitSet z, (0 : E →L[ℝ] ℝ) ∈ VariationalAnalysis.limitingSubdiff φ x) ∧
      (∃ c_star : ℝ, Tendsto (fun k ↦ (φ (z k)).toReal) atTop (𝓝 c_star) ∧
        ∀ x ∈ omegaLimitSet z, φ x = (c_star : EReal)) ∧
      Summable (fun k ↦ ‖z (k + 1) - z k‖) ∧
      ∃ z_star : E, Tendsto z atTop (𝓝 z_star) ∧
        (0 : E →L[ℝ] ℝ) ∈ VariationalAnalysis.limitingSubdiff φ z_star := by
  rcases hH1 with ⟨a, ha_pos, hdesc⟩
  rcases hH2 with ⟨b, hb_pos, hrel⟩
  let e : ℕ → ℝ := fun k ↦ (φ (z k)).toReal
  have he_desc : ∀ k, e (k + 1) + a * ‖z (k + 1) - z k‖ ^ 2 ≤ e k := fun k ↦ by
    have hk := hdesc k
    rw [← EReal.coe_toReal (htop (k + 1)) (hbot (z (k + 1))),
      ← EReal.coe_toReal (htop k) (hbot (z k)), ← EReal.coe_add, EReal.coe_le_coe_iff] at hk
    exact hk
  have he_anti : Antitone e := antitone_nat_of_succ_le fun k ↦ by
    linarith [he_desc k, mul_nonneg ha_pos.le (sq_nonneg ‖z (k + 1) - z k‖)]
  have hΩ_ne : (omegaLimitSet z).Nonempty := nonempty_omegaLimitSet_of_isBounded hbdd
  have hΩ_comp : IsCompact (omegaLimitSet z) := isCompact_omegaLimitSet_of_isBounded hbdd
  obtain ⟨x₀, hx₀Ω⟩ := hΩ_ne
  obtain ⟨σ₀, hσ₀_mono, hσ₀_lim⟩ := mem_omegaLimitSet_iff_exists_subseq.1 hx₀Ω
  obtain ⟨_, hσ₀_val⟩ := hH3 x₀ σ₀ hσ₀_mono hσ₀_lim
  let c_star : ℝ := (φ x₀).toReal
  have hc_le : ∀ k, c_star ≤ e k := fun k ↦ by
    refine le_of_tendsto hσ₀_val ?_
    filter_upwards [eventually_ge_atTop k] with j hj
    exact he_anti (hj.trans (hσ₀_mono.id_le j))
  have he_lim : Tendsto e atTop (𝓝 c_star) := by
    have hbdd_e : BddBelow (range e) := ⟨c_star, by rintro _ ⟨k, rfl⟩; exact hc_le k⟩
    have hconv := tendsto_atTop_ciInf he_anti hbdd_e
    have heq : (⨅ k, e k) = c_star :=
      tendsto_nhds_unique (hconv.comp hσ₀_mono.tendsto_atTop) hσ₀_val
    rwa [heq] at hconv
  have hΩ_const : ∀ x ∈ omegaLimitSet z, φ x = (c_star : EReal) := by
    intro x hx
    obtain ⟨σ, hσ_mono, hσ_lim⟩ := mem_omegaLimitSet_iff_exists_subseq.1 hx
    obtain ⟨hx_top, hσ_val⟩ := hH3 x σ hσ_mono hσ_lim
    have htr : (φ x).toReal = c_star :=
      tendsto_nhds_unique hσ_val (he_lim.comp hσ_mono.tendsto_atTop)
    rw [← htr, EReal.coe_toReal hx_top (hbot x)]
  have hstep_sq_sum : ∀ N : ℕ, ∑ k ∈ Finset.range N, a * ‖z (k + 1) - z k‖ ^ 2 ≤ e 0 - c_star := by
    intro N
    have htel : ∑ k ∈ Finset.range N, (e k - e (k + 1)) = e 0 - e N := by
      induction N with
      | zero => simp
      | succ N ih => rw [Finset.sum_range_succ, ih]; ring
    calc ∑ k ∈ Finset.range N, a * ‖z (k + 1) - z k‖ ^ 2
        ≤ ∑ k ∈ Finset.range N, (e k - e (k + 1)) :=
          Finset.sum_le_sum fun k _ ↦ by linarith [he_desc k]
      _ = e 0 - e N := htel
      _ ≤ e 0 - c_star := by linarith [hc_le N]
  have hstep_tendsto : Tendsto (fun k ↦ ‖z (k + 1) - z k‖) atTop (𝓝 0) := by
    have hsum_sq : Summable (fun k ↦ a * ‖z (k + 1) - z k‖ ^ 2) :=
      summable_of_sum_range_le (fun k ↦ mul_nonneg ha_pos.le (sq_nonneg _)) hstep_sq_sum
    have hsq0 : Tendsto (fun k ↦ ‖z (k + 1) - z k‖ ^ 2) atTop (𝓝 0) := by
      simpa [inv_mul_cancel_left₀ ha_pos.ne'] using hsum_sq.tendsto_atTop_zero.const_mul a⁻¹
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq0
    rw [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun k ↦ Real.sqrt_sq (norm_nonneg _)
  have hΩ_crit : ∀ x ∈ omegaLimitSet z,
      (0 : E →L[ℝ] ℝ) ∈ VariationalAnalysis.limitingSubdiff φ x := by
    intro x hx
    obtain ⟨σ, hσ_mono, hσ_lim⟩ := mem_omegaLimitSet_iff_exists_subseq.1 hx
    have hσ_succ : ∀ j, ∃ m, σ (j + 1) = m + 1 := fun j ↦
      Nat.exists_eq_succ_of_ne_zero (Nat.pos_of_ne_zero (by
        have hpos : 0 < σ (j + 1) := (Nat.zero_le (σ 0)).trans_lt (hσ_mono (Nat.succ_pos j))
        exact hpos.ne')).ne'
    choose m hm using hσ_succ
    choose w hw_mem hw_norm using hrel
    have hm_tendsto : Tendsto m atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro N
      obtain ⟨J, hJ⟩ := tendsto_atTop_atTop.1 hσ_mono.tendsto_atTop (N + 1)
      refine ⟨J, fun j hj ↦ ?_⟩
      have h1 : N + 1 ≤ σ (j + 1) := hJ (j + 1) (hj.trans (Nat.le_succ j))
      rw [hm j] at h1
      omega
    have hw_zero : Tendsto (fun j ↦ w (m j)) atTop (𝓝 (0 : E →L[ℝ] ℝ)) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun j ↦ hw_norm (m j))
        (by simpa using (hstep_tendsto.comp hm_tendsto).const_mul b)
    have hu_lim : Tendsto (fun j ↦ z (m j + 1)) atTop (𝓝 x) :=
      (hσ_lim.comp (tendsto_add_atTop_nat 1)).congr fun j ↦ by simp [Function.comp_apply, hm j]
    have hval_lim : Tendsto (fun j ↦ (φ (z (m j + 1))).toReal) atTop (𝓝 (φ x).toReal) := by
      have hφx : (φ x).toReal = c_star := by rw [hΩ_const x hx, EReal.toReal_coe]
      rw [hφx]
      exact (he_lim.comp (hσ_mono.tendsto_atTop.comp (tendsto_add_atTop_nat 1))).congr fun j ↦ by
        simp [e, Function.comp_apply, hm j]
    exact VariationalAnalysis.mem_limitingSubdiff_of_tendsto (hbot x)
      (by rw [hΩ_const x hx]; exact EReal.coe_ne_top _) (fun j ↦ hw_mem (m j))
      hu_lim hval_lim hw_zero
  have hsumm : Summable (fun k ↦ ‖z (k + 1) - z k‖) := by
    by_cases hhit : ∃ k₀, e k₀ = c_star
    · rcases hhit with ⟨k₀, hk₀⟩
      have hzero : ∀ k ≥ k₀, ‖z (k + 1) - z k‖ = 0 := fun k hk ↦ by
        have h1 : e (k + 1) = c_star :=
          le_antisymm ((he_anti (hk.trans (Nat.le_succ k))).trans_eq hk₀) (hc_le (k + 1))
        have h2 : e k = c_star := le_antisymm ((he_anti hk).trans_eq hk₀) (hc_le k)
        have hsq : a * ‖z (k + 1) - z k‖ ^ 2 ≤ 0 := by linarith [he_desc k]
        have hsq0 : ‖z (k + 1) - z k‖ ^ 2 = 0 :=
          le_antisymm (nonpos_of_mul_nonpos_right hsq ha_pos) (sq_nonneg _)
        exact sq_eq_zero_iff.1 hsq0
      rw [← summable_nat_add_iff k₀]
      exact (summable_zero (α := ℝ) (β := ℕ)).congr fun k ↦
        (hzero (k + k₀) (Nat.le_add_left k₀ k)).symm
    · push Not at hhit
      have he_gt : ∀ k, c_star < e k := fun k ↦ lt_of_le_of_ne (hc_le k) (Ne.symm (hhit k))
      obtain ⟨ε, hε_pos, η, ψ, hKL⟩ := VariationalAnalysis.exists_uniform_subdiffKL_of_isCompact
        hΩ_comp ⟨x₀, hx₀Ω⟩ hΩ_const (fun x hx ↦ hkl x ⟨0, hΩ_crit x hx⟩)
      have hdist_ev : ∀ᶠ k in atTop, Metric.infDist (z k) (omegaLimitSet z) < ε :=
        (tendsto_infDist_omegaLimitSet_of_isBounded hbdd).eventually (Iio_mem_nhds hε_pos)
      have he_ev : ∀ᶠ k in atTop, e k < c_star + η :=
        he_lim.eventually (Iio_mem_nhds (lt_add_of_pos_right c_star hKL.1.eta_pos))
      obtain ⟨K, hK⟩ := eventually_atTop.1 (hdist_ev.and he_ev)
      let d : ℕ → ℝ := fun k ↦ ‖z (k + 1) - z k‖
      let Δ : ℕ → ℝ := fun k ↦ ψ (e k - c_star) - ψ (e (k + 1) - c_star)
      have hstep_ineq : ∀ m ≥ K, 2 * d (m + 1) ≤ d m + (b / a) * Δ (m + 1) := fun m hm ↦ by
        have hm1 : K ≤ m + 1 := hm.trans (Nat.le_succ m)
        obtain ⟨hdist_m1, he_m1⟩ := hK (m + 1) hm1
        obtain ⟨w, hw_mem, hw_norm⟩ := hrel m
        have he_mem : (φ (z (m + 1))).toReal ∈ Ioo c_star (c_star + η) :=
          ⟨he_gt (m + 1), he_m1⟩
        have hkl_m1 := hKL.2 (z (m + 1)) hdist_m1 (hbot _) (htop _) he_mem w hw_mem
        have hderiv_pos : 0 < deriv ψ (e (m + 1) - c_star) :=
          hKL.1.deriv_pos ⟨sub_pos.2 (he_gt (m + 1)), by linarith⟩
        have h1_le : 1 ≤ deriv ψ (e (m + 1) - c_star) * (b * d m) :=
          hkl_m1.trans (mul_le_mul_of_nonneg_left hw_norm hderiv_pos.le)
        have htan : deriv ψ (e (m + 1) - c_star) * (e (m + 1) - e (m + 2)) ≤ Δ (m + 1) := by
          have h := hKL.1.mul_sub_le_sub (sub_nonneg.2 (hc_le (m + 2)))
            (sub_le_sub_right (he_anti (Nat.le_succ (m + 1))) c_star) (by linarith)
            (sub_pos.2 (he_gt (m + 1)))
          simpa [Δ, sub_sub_sub_cancel_right] using h
        have hΔ_nonneg : 0 ≤ Δ (m + 1) :=
          (mul_nonneg hderiv_pos.le (sub_nonneg.2 (he_anti (Nat.le_succ (m + 1))))).trans htan
        have hquad : d (m + 1) ^ 2 ≤ ((b / a) * Δ (m + 1)) * d m := by
          have ha_d : a * d (m + 1) ^ 2 ≤ e (m + 1) - e (m + 2) := by linarith [he_desc (m + 1)]
          have hmul : a * d (m + 1) ^ 2 ≤
              (deriv ψ (e (m + 1) - c_star) * (b * d m)) * (e (m + 1) - e (m + 2)) :=
            calc a * d (m + 1) ^ 2
                = 1 * (a * d (m + 1) ^ 2) := (one_mul _).symm
              _ ≤ (deriv ψ (e (m + 1) - c_star) * (b * d m)) * (e (m + 1) - e (m + 2)) :=
                  mul_le_mul h1_le ha_d (mul_nonneg ha_pos.le (sq_nonneg _))
                    (mul_nonneg hderiv_pos.le (mul_nonneg hb_pos.le (norm_nonneg _)))
          have hmul2 : a * d (m + 1) ^ 2 ≤ b * d m * Δ (m + 1) := by
            calc a * d (m + 1) ^ 2
                ≤ b * d m * (deriv ψ (e (m + 1) - c_star) * (e (m + 1) - e (m + 2))) := by
                  linarith
              _ ≤ b * d m * Δ (m + 1) :=
                  mul_le_mul_of_nonneg_left htan (mul_nonneg hb_pos.le (norm_nonneg _))
          rw [show ((b / a) * Δ (m + 1)) * d m = (b * d m * Δ (m + 1)) / a by ring]
          exact (le_div_iff₀ ha_pos).2 (by linarith)
        have hC_nn : 0 ≤ (b / a) * Δ (m + 1) := mul_nonneg (div_pos hb_pos ha_pos).le hΔ_nonneg
        have hsq : (2 * d (m + 1)) ^ 2 ≤ (d m + (b / a) * Δ (m + 1)) ^ 2 := by
          nlinarith [sq_nonneg (d m - (b / a) * Δ (m + 1))]
        nlinarith [norm_nonneg (z (m + 2) - z (m + 1)), norm_nonneg (z (m + 1) - z m)]
      have htel_Δ : ∀ N : ℕ, ∑ j ∈ Finset.range N, Δ (K + j + 1) =
          ψ (e (K + 1) - c_star) - ψ (e (K + N + 1) - c_star) := fun N ↦ by
        induction N with
        | zero => simp
        | succ N ih =>
          rw [Finset.sum_range_succ, ih]
          have hidx : K + N + 1 + 1 = K + (N + 1) + 1 := by omega
          simp only [Δ, hidx]
          ring
      have hpartial : ∀ N : ℕ, ∑ j ∈ Finset.range N, d (K + j + 1) ≤
          d K + (b / a) * ψ (e (K + 1) - c_star) := fun N ↦ by
        have hsum_ineq : 2 * ∑ j ∈ Finset.range N, d (K + j + 1) ≤
            (∑ j ∈ Finset.range N, d (K + j)) + (b / a) * ∑ j ∈ Finset.range N, Δ (K + j + 1) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_le_sum fun j _ ↦ hstep_ineq (K + j) (Nat.le_add_right K j)
        have hshift : ∑ j ∈ Finset.range N, d (K + j) ≤
            d K + ∑ j ∈ Finset.range N, d (K + j + 1) := by
          induction N with
          | zero => simp [d, norm_nonneg]
          | succ N _ =>
            rw [Finset.sum_range_succ', Finset.sum_range_succ]
            have hcongr : ∑ j ∈ Finset.range N, d (K + (j + 1)) =
                ∑ j ∈ Finset.range N, d (K + j + 1) := rfl
            rw [add_zero, hcongr]
            linarith [norm_nonneg (z (K + N + 1 + 1) - z (K + N + 1))]
        have hψ_nn : 0 ≤ ψ (e (K + N + 1) - c_star) :=
          hKL.1.nonneg ⟨sub_nonneg.2 (hc_le _), by
            linarith [(hK (K + N + 1) (by omega)).2]⟩
        rw [htel_Δ N] at hsum_ineq
        have hba_nn : 0 ≤ b / a := (div_pos hb_pos ha_pos).le
        nlinarith
      have hsumm_shift : Summable (fun j ↦ d (j + (K + 1))) :=
        summable_of_sum_range_le (fun _ ↦ norm_nonneg _) (fun N ↦ by
          convert hpartial N using 1
          exact Finset.sum_congr rfl fun j _ ↦ by congr 1; omega)
      exact (summable_nat_add_iff (K + 1)).1 hsumm_shift
  have hcauchy : CauchySeq z := cauchySeq_of_summable_dist (by
    simpa [dist_eq_norm, norm_sub_rev] using hsumm)
  obtain ⟨z_star, hz_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  exact ⟨hΩ_crit, ⟨c_star, he_lim, hΩ_const⟩, hsumm, z_star, hz_lim,
    hΩ_crit z_star (mem_omegaLimitSet_of_tendsto hz_lim)⟩

end AbstractKLDescent

/-! ### Nonconvex proximal optimality, descent, and curvilinear Armijo backtracking -/

section NonconvexProximal

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

private lemma hasFDerivAt_half_norm_sq_sub (c : F) (y : F) :
    HasFDerivAt (fun z : F ↦ (1 / 2 : ℝ) * ‖z - c‖ ^ 2) (innerSL ℝ (y - c)) y := by
  have h1 : HasFDerivAt (fun z : F ↦ ‖z - c‖ ^ 2) ((2 : ℝ) • innerSL ℝ (y - c)) y := by
    have hsq := (hasStrictFDerivAt_norm_sq (y - c)).hasFDerivAt
    have hsub : HasFDerivAt (fun z : F ↦ z - c) (ContinuousLinearMap.id ℝ F) y :=
      (hasFDerivAt_id y).sub_const c
    have hcomp : HasFDerivAt (fun z : F ↦ ‖z - c‖ ^ 2)
        ((2 • innerSL ℝ (y - c)).comp (ContinuousLinearMap.id ℝ F)) y := by
      simpa [Function.comp_def] using hsq.comp y hsub
    have heq : (2 • innerSL ℝ (y - c)).comp (ContinuousLinearMap.id ℝ F) =
        (2 : ℝ) • innerSL ℝ (y - c) := by
      ext v
      change (2 : ℕ) • ⟪y - c, v⟫ = 2 * ⟪y - c, v⟫
      simp [nsmul_eq_mul]
    rwa [heq] at hcomp
  have h2 := h1.const_mul (1 / 2 : ℝ)
  convert h2 using 1
  ext v
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
  ring

/-- **Nonconvex proximal Fréchet Fermat optimality** (via `innerSL ℝ`, without completeness): if
`y ∈ moreauYosidaResolvent g (Real.toNNReal α) (x - α • v)` with `0 < α`, `∀ z, g z ≠ ⊥`, and
`g y ≠ ⊤`, then `innerSL ℝ ((1 / α) • (x - y) - v) ∈ VariationalAnalysis.frechetSubdiff g y`. -/
theorem innerSL_prox_mem_frechetSubdiff {g : F → EReal} {α : ℝ} {x y v : F}
    (hα : 0 < α) (hbot : ∀ z, g z ≠ ⊥) (htop : g y ≠ ⊤)
    (hy : y ∈ moreauYosidaResolvent g (Real.toNNReal α) (x - α • v)) :
    innerSL ℝ ((1 / α) • (x - y) - v) ∈ VariationalAnalysis.frechetSubdiff g y := by
  have hτ : (0 : ℝ≥0) < Real.toNNReal α := Real.toNNReal_pos.2 hα
  have hτ_coe : ((Real.toNNReal α : ℝ≥0) : ℝ) = α := Real.coe_toNNReal α hα.le
  let c : F := x - α • v
  let q : F → ℝ := fun z ↦ (1 / α) * ((1 / 2 : ℝ) * ‖z - c‖ ^ 2)
  have hmin : IsLocalMin (fun z ↦ g z + (q z : EReal)) y := by
    refine Eventually.of_forall fun z ↦ ?_
    have h := apply_add_le_apply_add_of_mem_moreauYosidaResolvent hτ hy z
    have hq_eq : ∀ w : F, dist c w ^ 2 / (2 * ((Real.toNNReal α : ℝ≥0) : ℝ)) = q w := fun w ↦ by
      rw [hτ_coe, dist_eq_norm, norm_sub_rev]; dsimp [q]; ring
    rw [hq_eq y, hq_eq z] at h
    exact h
  have h0 : (0 : F →L[ℝ] ℝ) ∈ VariationalAnalysis.frechetSubdiff (fun z ↦ g z + (q z : EReal)) y :=
    VariationalAnalysis.zero_mem_frechetSubdiff_of_isLocalMin
      (EReal.add_ne_bot_iff.2 ⟨hbot y, EReal.coe_ne_bot _⟩)
      (EReal.add_ne_top htop (EReal.coe_ne_top _)) hmin
  have hq_deriv : HasFDerivAt q ((1 / α) • innerSL ℝ (y - c)) y :=
    (hasFDerivAt_half_norm_sq_sub c y).const_mul (1 / α)
  have hsub := (VariationalAnalysis.mem_frechetSubdiff_add_coe_iff_of_hasFDerivAt hq_deriv).1 h0
  have heq : (0 : F →L[ℝ] ℝ) - (1 / α) • innerSL ℝ (y - c) =
      innerSL ℝ ((1 / α) • (x - y) - v) := by
    ext w
    rw [zero_sub]
    change -((1 / α) * ⟪y - c, w⟫) = ⟪(1 / α) • (x - y) - v, w⟫
    have hvec : -((1 / α) • (y - c)) = (1 / α) • (x - y) - v := by
      dsimp [c]
      rw [show y - (x - α • v) = α • v - (x - y) by abel, smul_sub, smul_smul,
        one_div_mul_cancel hα.ne', one_smul, neg_sub]
    rw [← hvec, inner_neg_left, real_inner_smul_left]
  rwa [heq] at hsub

/-- **Nonconvex proximal Fréchet Fermat optimality** (via `InnerProductSpace.toDual` on a Hilbert
space): if `y ∈ moreauYosidaResolvent g (Real.toNNReal α) (x - α • v)` with `0 < α`,
`∀ z, g z ≠ ⊥`, and `g y ≠ ⊤`, then
`InnerProductSpace.toDual ℝ F ((1 / α) • (x - y) - v) ∈ VariationalAnalysis.frechetSubdiff g y`. -/
theorem toDual_prox_mem_frechetSubdiff [CompleteSpace F] {g : F → EReal} {α : ℝ} {x y v : F}
    (hα : 0 < α) (hbot : ∀ z, g z ≠ ⊥) (htop : g y ≠ ⊤)
    (hy : y ∈ moreauYosidaResolvent g (Real.toNNReal α) (x - α • v)) :
    InnerProductSpace.toDual ℝ F ((1 / α) • (x - y) - v) ∈
      VariationalAnalysis.frechetSubdiff g y := by
  have heq : InnerProductSpace.toDual ℝ F ((1 / α) • (x - y) - v) =
      innerSL ℝ ((1 / α) • (x - y) - v) := by
    ext w; exact InnerProductSpace.toDual_apply_apply
  rw [heq]
  exact innerSL_prox_mem_frechetSubdiff hα hbot htop hy

/-- **Nonconvex proximal limiting Fermat optimality**: corollary of
`toDual_prox_mem_frechetSubdiff` in `VariationalAnalysis.limitingSubdiff`. -/
theorem toDual_prox_mem_limitingSubdiff [CompleteSpace F] {g : F → EReal} {α : ℝ} {x y v : F}
    (hα : 0 < α) (hbot : ∀ z, g z ≠ ⊥) (htop : g y ≠ ⊤)
    (hy : y ∈ moreauYosidaResolvent g (Real.toNNReal α) (x - α • v)) :
    InnerProductSpace.toDual ℝ F ((1 / α) • (x - y) - v) ∈
      VariationalAnalysis.limitingSubdiff g y :=
  VariationalAnalysis.frechetSubdiff_subset_limitingSubdiff g y
    (toDual_prox_mem_frechetSubdiff hα hbot htop hy)

/-- **Nonconvex proximal-gradient sufficient decrease lemma**: under the quadratic upper bound
`h y ≤ h x + ⟪gh x, y - x⟫ + L / 2 * ‖y - x‖ ^ 2`, any proximal step
`y ∈ moreauYosidaResolvent g (Real.toNNReal α) (x - α • gh x)` (`0 < α`) satisfies
`(h y : EReal) + g y + ((1 / α - L) / 2 * ‖y - x‖ ^ 2 : ℝ) ≤ (h x : EReal) + g x`. -/
theorem apply_add_le_sub_of_mem_moreauYosidaResolvent {h : F → ℝ} {gh : F → F} {g : F → EReal}
    {L α : ℝ} {x y : F} (hα : 0 < α) (hbot : ∀ z, g z ≠ ⊥)
    (hsmooth : h y ≤ h x + ⟪gh x, y - x⟫ + L / 2 * ‖y - x‖ ^ 2)
    (hy : y ∈ moreauYosidaResolvent g (Real.toNNReal α) (x - α • gh x)) :
    (h y : EReal) + g y + (((1 / α - L) / 2 * ‖y - x‖ ^ 2 : ℝ) : EReal) ≤
      (h x : EReal) + g x := by
  rcases eq_or_ne (g x) ⊤ with hx_top | hx_top
  · rw [hx_top, EReal.coe_add_top]; exact le_top
  have hτ : (0 : ℝ≥0) < Real.toNNReal α := Real.toNNReal_pos.2 hα
  have hτ_coe : ((Real.toNNReal α : ℝ≥0) : ℝ) = α := Real.coe_toNNReal α hα.le
  have hmin := apply_add_le_apply_add_of_mem_moreauYosidaResolvent hτ hy x
  rw [hτ_coe] at hmin
  have hy_top : g y ≠ ⊤ := by
    intro htop
    rw [htop, EReal.top_add_coe, top_le_iff] at hmin
    exact EReal.add_ne_top hx_top (EReal.coe_ne_top _) hmin
  rw [← EReal.coe_toReal hy_top (hbot y), ← EReal.coe_toReal hx_top (hbot x),
    ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hmin
  have hdist1 : dist (x - α • gh x) y ^ 2 =
      ‖y - x‖ ^ 2 + 2 * α * ⟪gh x, y - x⟫ + α ^ 2 * ‖gh x‖ ^ 2 := by
    rw [dist_eq_norm, show x - α • gh x - y = -(y - x) - α • gh x by abel,
      norm_sub_sq_real, norm_neg, norm_smul, Real.norm_of_nonneg hα.le,
      inner_neg_left, real_inner_smul_right, real_inner_comm (y - x) (gh x)]
    ring
  have hdist2 : dist (x - α • gh x) x ^ 2 = α ^ 2 * ‖gh x‖ ^ 2 := by
    rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
      Real.norm_of_nonneg hα.le, mul_pow]
  rw [hdist1, hdist2] at hmin
  have h2α : (0 : ℝ) < 2 * α := by positivity
  have hmul := mul_le_mul_of_nonneg_left hmin h2α.le
  have hcancel1 : 2 * α * ((g y).toReal +
      (‖y - x‖ ^ 2 + 2 * α * ⟪gh x, y - x⟫ + α ^ 2 * ‖gh x‖ ^ 2) / (2 * α)) =
      2 * α * (g y).toReal + ‖y - x‖ ^ 2 + 2 * α * ⟪gh x, y - x⟫ + α ^ 2 * ‖gh x‖ ^ 2 := by
    field_simp [h2α.ne']; ring
  have hcancel2 : 2 * α * ((g x).toReal + α ^ 2 * ‖gh x‖ ^ 2 / (2 * α)) =
      2 * α * (g x).toReal + α ^ 2 * ‖gh x‖ ^ 2 := by
    field_simp [h2α.ne']
  rw [hcancel1, hcancel2] at hmul
  have hg_ineq : (g y).toReal + ‖y - x‖ ^ 2 / (2 * α) + ⟪gh x, y - x⟫ ≤ (g x).toReal := by
    have h1 : ‖y - x‖ ^ 2 ≤ ((g x).toReal - (g y).toReal - ⟪gh x, y - x⟫) * (2 * α) := by
      linarith
    have hdiv := (div_le_iff₀ h2α).2 h1
    linarith
  rw [← EReal.coe_toReal hy_top (hbot y), ← EReal.coe_toReal hx_top (hbot x),
    ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
  have halg : (1 / α - L) / 2 * ‖y - x‖ ^ 2 = ‖y - x‖ ^ 2 / (2 * α) - L / 2 * ‖y - x‖ ^ 2 := by
    field_simp [hα.ne']
  linarith

/-- Curvilinear Armijo decrease holds whenever `0 < α` satisfies `α * L ≤ 1 - δ`. -/
theorem curvilinear_armijo_of_mul_le {h : F → ℝ} {gh : F → F} {g : F → EReal}
    {L α δ : ℝ} {x y : F} (hα : 0 < α) (hbot : ∀ z, g z ≠ ⊥)
    (hsmooth : h y ≤ h x + ⟪gh x, y - x⟫ + L / 2 * ‖y - x‖ ^ 2)
    (hαL : α * L ≤ 1 - δ)
    (hy : y ∈ moreauYosidaResolvent g (Real.toNNReal α) (x - α • gh x)) :
    (h y : EReal) + g y + ((δ / (2 * α) * ‖y - x‖ ^ 2 : ℝ) : EReal) ≤
      (h x : EReal) + g x := by
  have h1 := apply_add_le_sub_of_mem_moreauYosidaResolvent hα hbot hsmooth hy
  have hcoef : δ / (2 * α) ≤ (1 / α - L) / 2 := by
    have h2α : (0 : ℝ) < 2 * α := by positivity
    rw [div_le_div_iff₀ h2α two_pos]
    have : 2 * α * (1 / α - L) = 2 - 2 * (α * L) := by field_simp [hα.ne']
    linarith
  refine le_trans ?_ h1
  gcongr

/-- **Finite termination of curvilinear Armijo backtracking**: for `δ < 1`, `0 < ρ < 1`,
`0 < α_init`, and `L : ℝ`, there exists `j : ℕ` with `ρ ^ j * α_init * L ≤ 1 - δ`, and for every
such `j` any proximal step `y ∈ moreauYosidaResolvent g (toNNReal (ρ ^ j * α_init)) (x - ...)`
satisfies the curvilinear Armijo decrease condition. -/
theorem exists_backtracking_step_curvilinear_armijo {h : F → ℝ} {gh : F → F} {g : F → EReal}
    {L δ ρ α_init : ℝ} {x : F}
    (hδ : δ < 1) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hα : 0 < α_init)
    (hbot : ∀ z, g z ≠ ⊥)
    (hsmooth : ∀ y, h y ≤ h x + ⟪gh x, y - x⟫ + L / 2 * ‖y - x‖ ^ 2) :
    ∃ j : ℕ, ρ ^ j * α_init * L ≤ 1 - δ ∧
      ∀ y ∈ moreauYosidaResolvent g (Real.toNNReal (ρ ^ j * α_init))
        (x - (ρ ^ j * α_init) • gh x),
        (h y : EReal) + g y +
          ((δ / (2 * (ρ ^ j * α_init)) * ‖y - x‖ ^ 2 : ℝ) : EReal) ≤ (h x : EReal) + g x := by
  have h1δ : 0 < 1 - δ := sub_pos.2 hδ
  have hlim : Tendsto (fun j : ℕ ↦ ρ ^ j * α_init * L) atTop (𝓝 0) := by
    simpa [zero_mul] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hρ0.le hρ1).mul_const α_init).mul_const L
  obtain ⟨j, hj⟩ := (hlim.eventually (Iio_mem_nhds h1δ)).exists
  refine ⟨j, hj.le, fun y hy ↦
    curvilinear_armijo_of_mul_le (by positivity) hbot (hsmooth y) hj.le hy⟩

/-- **Explicit lower bound on the accepted curvilinear Armijo stepsize**: if `j_min` is the smallest
nonnegative integer for which a proximal step `y j` with stepsize `ρ ^ j * α_init` satisfies the
curvilinear Armijo condition, then `α_acc := ρ ^ j_min * α_init` satisfies `α_acc ≤ α_init`,
`min α_init (ρ * (1 - δ) / L) ≤ α_acc` when `0 < L`, and `α_acc = α_init` when `L = 0`. -/
theorem curvilinear_armijo_accepted_stepsize_bounds {h : F → ℝ} {gh : F → F} {g : F → EReal}
    {L δ ρ α_init : ℝ} {x : F} {y : ℕ → F}
    (hδ : δ < 1) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hα : 0 < α_init)
    (hbot : ∀ z, g z ≠ ⊥)
    (hsmooth : ∀ w, h w ≤ h x + ⟪gh x, w - x⟫ + L / 2 * ‖w - x‖ ^ 2)
    (hy : ∀ j, y j ∈ moreauYosidaResolvent g (Real.toNNReal (ρ ^ j * α_init))
      (x - (ρ ^ j * α_init) • gh x))
    {j_min : ℕ}
    (hmin : ∀ j < j_min, ¬ ((h (y j) : EReal) + g (y j) +
      ((δ / (2 * (ρ ^ j * α_init)) * ‖y j - x‖ ^ 2 : ℝ) : EReal) ≤ (h x : EReal) + g x)) :
    ρ ^ j_min * α_init ≤ α_init ∧
      (0 < L → min α_init (ρ * (1 - δ) / L) ≤ ρ ^ j_min * α_init) ∧
      (L = 0 → ρ ^ j_min * α_init = α_init) := by
  refine ⟨mul_le_of_le_one_left hα.le (pow_le_one₀ hρ0.le hρ1.le), fun hLpos ↦ ?_, fun hL0 ↦ ?_⟩
  · cases j_min with
    | zero => simp
    | succ m =>
      have hfail := hmin m (Nat.lt_succ_self m)
      have hgt : 1 - δ < ρ ^ m * α_init * L := by
        by_contra! hle
        exact hfail (curvilinear_armijo_of_mul_le (by positivity) hbot (hsmooth (y m)) hle (hy m))
      have hlb : ρ * (1 - δ) / L ≤ ρ ^ (m + 1) * α_init := by
        rw [div_le_iff₀ hLpos, pow_succ]
        nlinarith
      exact (min_le_right _ _).trans hlb
  · cases j_min with
    | zero => simp
    | succ m =>
      exfalso
      have h0 : ρ ^ 0 * α_init * L ≤ 1 - δ := by rw [hL0, mul_zero]; linarith
      exact hmin 0 (Nat.succ_pos m)
        (curvilinear_armijo_of_mul_le (by positivity) hbot (hsmooth (y 0)) h0 (hy 0))

private lemma lowerSemicontinuous_add_coe {X : Type*} [TopologicalSpace X] {g : X → EReal}
    {q : X → ℝ} (hg : LowerSemicontinuous g) (hq : Continuous q) :
    LowerSemicontinuous (fun z ↦ g z + (q z : EReal)) := by
  intro z y hy
  dsimp only at hy
  induction y with
  | bot =>
    have hgz : (⊥ : EReal) < g z := bot_lt_iff_ne_bot.2 fun hb ↦ by
      rw [hb, EReal.bot_add] at hy; exact not_lt_bot hy
    filter_upwards [hg z ⊥ hgz] with w hgw
    exact bot_lt_iff_ne_bot.2 (EReal.add_ne_bot_iff.2 ⟨bot_lt_iff_ne_bot.1 hgw, EReal.coe_ne_bot _⟩)
  | top => exact False.elim (not_top_lt hy)
  | coe r =>
    have hgz : ((r - q z : ℝ) : EReal) < g z := by
      rcases eq_or_ne (g z) ⊥ with hb | hb
      · rw [hb, EReal.bot_add] at hy; exact False.elim (not_lt_bot hy)
      · rcases eq_or_ne (g z) ⊤ with ht | ht
        · rw [ht]; exact EReal.coe_lt_top _
        · rw [← EReal.coe_toReal ht hb, ← EReal.coe_add] at hy
          have hy' : r < (g z).toReal + q z := EReal.coe_lt_coe_iff.1 hy
          rw [← EReal.coe_toReal ht hb, EReal.coe_lt_coe_iff]
          linarith
    obtain ⟨t, ht1, ht2⟩ := exists_between hgz
    have ht_real : ∃ s : ℝ, t = (s : EReal) := by
      induction t with
      | bot => exact False.elim (not_lt_bot ht1)
      | top => exact False.elim (not_top_lt ht2)
      | coe s => exact ⟨s, rfl⟩
    rcases ht_real with ⟨s, rfl⟩
    have hrs : r - q z < s := EReal.coe_lt_coe_iff.1 ht1
    have hq_ev : ∀ᶠ w in 𝓝 z, r - s < q w :=
      (hq.continuousAt (x := z)).eventually (Ioi_mem_nhds (by linarith))
    filter_upwards [hg z (s : EReal) ht2, hq_ev] with w hgw hqw
    calc (r : EReal) = ((s + (r - s) : ℝ) : EReal) := by congr 1; ring
      _ = (s : EReal) + ((r - s : ℝ) : EReal) := EReal.coe_add _ _
      _ < g w + (q w : EReal) :=
          EReal.add_lt_add_of_lt_of_le hgw (EReal.coe_le_coe_iff.2 hqw.le)
            (EReal.coe_ne_bot _) (EReal.coe_ne_top _)

private lemma exists_isMinOn_of_lowerSemicontinuous {X : Type*} [TopologicalSpace X] [T2Space X]
    {K : Set X} (hK : IsCompact K) (hKne : K.Nonempty) {Φ : X → EReal}
    (hΦ : LowerSemicontinuous Φ) : ∃ y ∈ K, IsMinOn Φ K y := by
  let S : K → Set X := fun z ↦ K ∩ {w | Φ w ≤ Φ z.val}
  have hS_closed : ∀ z : K, IsClosed (S z) := fun z ↦
    hK.isClosed.inter (hΦ.isClosed_preimage (Φ z.val))
  have hS_comp : ∀ z : K, IsCompact (S z) := fun z ↦
    hK.inter_right (hΦ.isClosed_preimage (Φ z.val))
  have hS_ne : ∀ z : K, (S z).Nonempty :=
      fun z ↦ ⟨z.val, z.property, show Φ z.val ≤ Φ z.val from le_rfl⟩
  have hS_dir : Directed (· ⊇ ·) S := fun z₁ z₂ ↦ by
    rcases le_total (Φ z₁.val) (Φ z₂.val) with hle | hle
    · exact ⟨z₁, fun w hw ↦ hw, fun w hw ↦ ⟨hw.1, hw.2.trans hle⟩⟩
    · exact ⟨z₂, fun w hw ↦ ⟨hw.1, hw.2.trans hle⟩, fun w hw ↦ hw⟩
  have : Nonempty K := hKne.to_subtype
  obtain ⟨y, hy⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    S hS_dir hS_ne hS_comp hS_closed
  obtain ⟨z₀, hz₀⟩ := hKne
  exact ⟨y, (mem_iInter.1 hy ⟨z₀, hz₀⟩).1, fun z hz ↦ (mem_iInter.1 hy ⟨z, hz⟩).2⟩

/-- **Existence of proximal steps in finite dimensions**: if `g : E → EReal` on a finite-dimensional
real normed space `E` is proper (`∀ z, g z ≠ ⊥` and `∃ z₀, g z₀ ≠ ⊤`), lower semicontinuous, and
bounded below by a real constant, then `moreauYosidaResolvent g τ x` is nonempty for every `τ > 0`
and `x : E`. -/
theorem nonempty_moreauYosidaResolvent_of_bddBelow {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {g : E → EReal} {τ : ℝ≥0} (hτ : 0 < τ)
    (hbot : ∀ z, g z ≠ ⊥) (hex : ∃ z₀, g z₀ ≠ ⊤)
    (hlsc : LowerSemicontinuous g) (hbdd : ∃ m : ℝ, ∀ z, (m : EReal) ≤ g z) (x : E) :
    (moreauYosidaResolvent g τ x).Nonempty := by
  rcases hex with ⟨z₀, hz₀_top⟩
  rcases hbdd with ⟨m, hm⟩
  let q : E → ℝ := fun z ↦ dist x z ^ 2 / (2 * (τ : ℝ))
  let Φ : E → EReal := fun z ↦ g z + (q z : EReal)
  have _hτ' : (0 : ℝ) < τ := NNReal.coe_pos.2 hτ
  have hΦ_lsc : LowerSemicontinuous Φ :=
    lowerSemicontinuous_add_coe hlsc (by fun_prop)
  let c₀ : ℝ := (g z₀).toReal + q z₀
  have hΦz₀ : Φ z₀ = (c₀ : EReal) := by
    simp only [Φ, c₀, EReal.coe_add, EReal.coe_toReal hz₀_top (hbot z₀)]
  let R : ℝ := max (dist x z₀) (Real.sqrt (max 0 (2 * (τ : ℝ) * (c₀ - m))) + 1)
  have hz₀_mem : z₀ ∈ Metric.closedBall x R := by
    rw [Metric.mem_closedBall, dist_comm]
    exact le_max_left _ _
  have hball_ne : (Metric.closedBall x R).Nonempty := ⟨z₀, hz₀_mem⟩
  obtain ⟨y, _, hy_min⟩ :=
    exists_isMinOn_of_lowerSemicontinuous (isCompact_closedBall x R) hball_ne hΦ_lsc
  refine ⟨y, ?_⟩
  rw [mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff]
  intro z
  have hconv : ∀ w : E, g w + ((edist x w ^ 2 / (2 * τ) : ℝ≥0∞) : EReal) = Φ w := fun w ↦ by
    simp only [Φ, q, coe_edist_sq_div_eq_coe_dist_sq_div hτ]
  rw [hconv y, hconv z]
  by_cases hz : z ∈ Metric.closedBall x R
  · exact hy_min hz
  · have hdist_gt : R < dist x z := by
      simpa [Metric.mem_closedBall, dist_comm] using hz
    have hsq_gt : 2 * (τ : ℝ) * (c₀ - m) < dist x z ^ 2 := by
      have hle_R : Real.sqrt (max 0 (2 * (τ : ℝ) * (c₀ - m))) + 1 ≤ R := le_max_right _ _
      have _hR2 : Real.sqrt (max 0 (2 * (τ : ℝ) * (c₀ - m))) < dist x z := by linarith
      have hsq1 : max 0 (2 * (τ : ℝ) * (c₀ - m)) < dist x z ^ 2 := by
        have hsqrt_sq := Real.sq_sqrt (le_max_left (0 : ℝ) (2 * (τ : ℝ) * (c₀ - m)))
        have hsqrt_nn := Real.sqrt_nonneg (max 0 (2 * (τ : ℝ) * (c₀ - m)))
        have _hdist_nn : (0 : ℝ) ≤ dist x z := dist_nonneg
        nlinarith
      exact (le_max_right _ _).trans_lt hsq1
    have hq_gt : c₀ - m < q z := by
      dsimp [q]
      rw [lt_div_iff₀ (by positivity)]
      linarith
    have hΦy_le : Φ y ≤ Φ z₀ := hy_min hz₀_mem
    have hΦz_ge : Φ z₀ ≤ Φ z := by
      rw [hΦz₀]
      calc (c₀ : EReal) ≤ ((m + q z : ℝ) : EReal) := EReal.coe_le_coe_iff.2 (by linarith)
        _ = (m : EReal) + (q z : EReal) := EReal.coe_add _ _
        _ ≤ g z + (q z : EReal) := add_le_add (hm z) le_rfl
    exact hΦy_le.trans hΦz_ge

end NonconvexProximal

end PaperLib.Optimization

end
