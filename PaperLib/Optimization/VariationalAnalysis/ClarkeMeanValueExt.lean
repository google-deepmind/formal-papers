/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.VariationalAnalysis.ClarkeInverse

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.Analysis.Convex.Caratheodory

/-!
# Clarke Vector Mean Value Theorem, Perturbation Bounds, and Finite-Sum Jacobians

This module extends `PaperLib.Optimization.VariationalAnalysis.ClarkeInverse` with Clarke's
vector-valued mean value theorem, Jacobian perturbation and coercivity bounds, finite-sum Clarke
generalized Jacobian decompositions, and nontriviality/sharpness examples. All results are
proved under standard Lean axioms.

1. **Clarke Vector-Valued Mean Value Theorem**: for a map `G : E → F` between finite-dimensional
   real normed spaces that is locally Lipschitz at every point of `segment ℝ x y`, the increment
   `G y - G x` lies in
   `(fun M ↦ M (y - x)) '' convexHull ℝ (⋃ z ∈ segment ℝ x y, clarkeJacobian G z)`, and admits an
   explicit finite convex combination representation along points of `[x, y]`.
2. **Jacobian-deviation perturbation and coercivity bounds**: quantitative bounds on
   `‖G y - G x - A (y - x)‖`, `‖G y - G x‖`, and lower coercivity
   `(μ - δ) * ‖y - x‖ ≤ ‖G y - G x‖` from uniform operator-norm control over
   `⋃ z ∈ segment ℝ x y, clarkeJacobian G z`.
3. **Finite-sum Clarke generalized Jacobian decomposition**: `LocallyLipschitzAt.finset_sum` and
   termwise selector decomposition `exists_sum_mem_clarkeJacobian_eq` for `∑ i ∈ s, G i`.

## Main results

* `VariationalAnalysis.sub_mem_convexHull_clarkeJacobian_apply_segment`: set-valued Clarke vector
  mean value theorem along `segment ℝ x y`.
* `VariationalAnalysis.exists_mem_convexHull_clarkeJacobian_apply_eq`: element form in the convex
  hull of segmentwise Clarke generalized Jacobians.
* `VariationalAnalysis.exists_convex_comb_clarkeJacobian_apply_eq`: explicit finite convex
  combination form along `segment ℝ x y`.
* `VariationalAnalysis.norm_sub_sub_linearMap_le_of_clarkeJacobian`: Jacobian-deviation
  perturbation upper bound.
* `VariationalAnalysis.norm_sub_le_of_clarkeJacobian`: segmentwise Clarke-Jacobian Lipschitz bound.
* `VariationalAnalysis.le_norm_sub_of_clarkeJacobian_sub`: segmentwise coercivity lower bound.
* `VariationalAnalysis.LocallyLipschitzAt.finset_sum`: finite sums preserve `LocallyLipschitzAt`.
* `VariationalAnalysis.exists_sum_mem_clarkeJacobian_eq`: finite-sum Clarke Jacobian
  decomposition.

## References

* F. H. Clarke, *Optimization and Nonsmooth Analysis*, 2nd ed., SIAM, 1990, Section 2.6
  (Proposition 2.6.5).
* G. Lebourg, *Valeur moyenne pour gradient généralisé*, C. R. Acad. Sci. Paris Sér. A-B 281
  (1975), 795–797.
* R. T. Rockafellar and R. J.-B. Wets, *Variational Analysis*, Springer, 1998.
* Jun Fan, Ailing Yan, Xianchao Xiu, Wanquan Liu, *Robust sparse phase retrieval: statistical
  guarantee, optimality theory and convergent algorithm*, arXiv:2505.23273 (2025) (source
  licensed under CC BY 4.0).
-/

public section

open Filter Set
open scoped Topology NNReal Pointwise

namespace VariationalAnalysis

section VectorMVT

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- **Clarke Vector-Valued Mean Value Theorem (set form)**: if `G : E → F` is locally Lipschitz
at every point of `segment ℝ x y`, then `G y - G x` lies in
`(fun M ↦ M (y - x)) '' convexHull ℝ (⋃ z ∈ segment ℝ x y, clarkeJacobian G z)`. -/
theorem sub_mem_convexHull_clarkeJacobian_apply_segment {G : E → F} {x y : E}
    (hG : ∀ z ∈ segment ℝ x y, LocallyLipschitzAt G z) :
    G y - G x ∈ (fun M : E →L[ℝ] F ↦ M (y - x)) ''
      convexHull ℝ (⋃ z ∈ segment ℝ x y, clarkeJacobian G z) := by
  let S : Set (E →L[ℝ] F) := convexHull ℝ (⋃ z ∈ segment ℝ x y, clarkeJacobian G z)
  let ev : (E →L[ℝ] F) →L[ℝ] F := ContinuousLinearMap.apply ℝ F (y - x)
  let C : Set F := ev '' S
  change G y - G x ∈ C
  by_cases hxy : x = y
  · subst hxy
    obtain ⟨M, hM⟩ := (hG x (left_mem_segment ℝ x x)).nonempty_clarkeJacobian
    refine ⟨M, subset_convexHull ℝ _ (mem_biUnion (left_mem_segment ℝ x x) hM), ?_⟩
    simp [ev]
  have hseg_cpt : IsCompact (segment ℝ x y) := by
    rw [segment_eq_image ℝ x y]
    exact isCompact_Icc.image (by fun_prop)
  have hU_cpt : IsCompact (⋃ z ∈ segment ℝ x y, clarkeJacobian G z) :=
    isCompact_biUnion_clarkeJacobian hseg_cpt fun z hz ↦ hG z hz
  have hS_cpt : IsCompact S := hU_cpt.convexHull
  have hC_cpt : IsCompact C := hS_cpt.image ev.continuous
  have hC_conv : Convex ℝ C := (convex_convexHull ℝ _).linear_image ev.toLinearMap
  by_contra hnot
  obtain ⟨Λ, α, hlt, hgt⟩ :=
    geometric_hahn_banach_closed_point hC_conv hC_cpt.isClosed hnot
  have hf_lip : ∀ z ∈ segment ℝ x y, IsLocallyLipschitzAt (Λ ∘ G) z := fun z hz ↦
    locallyLipschitzAt_iff_isLocallyLipschitzAt.1
      ((Λ.lipschitzWith.locallyLipschitzAt (G z)).comp (hG z hz))
  obtain ⟨z, hz_open, ξ, hξ_mem, hξ_eq⟩ := exists_mem_openSegment_clarkeSubdiff_eq hxy hf_lip
  have hz_seg : z ∈ segment ℝ x y := openSegment_subset_segment ℝ x y hz_open
  obtain ⟨K, U, hU, hGlip⟩ := hG z hz_seg
  rw [clarkeSubdiff_comp_eq_of_hasStrictFDerivAt hU hGlip (Λ.hasStrictFDerivAt (x := G z))]
    at hξ_mem
  obtain ⟨M, hM_cj, rfl⟩ := hξ_mem
  have hMe_mem : ev M ∈ C := ⟨M, subset_convexHull ℝ _ (mem_biUnion hz_seg hM_cj), rfl⟩
  have hΛ_lt : Λ (M (y - x)) < α := hlt (ev M) hMe_mem
  have hΛ_eq : Λ (G y - G x) = Λ (M (y - x)) := by
    rw [map_sub]
    exact hξ_eq
  exact absurd (hΛ_eq ▸ hgt) hΛ_lt.not_gt

/-- **Clarke Vector-Valued Mean Value Theorem (element form)**: if `G : E → F` is locally
Lipschitz at every point of `segment ℝ x y`, then there exists
`M ∈ convexHull ℝ (⋃ z ∈ segment ℝ x y, clarkeJacobian G z)` such that `G y - G x = M (y - x)`. -/
theorem exists_mem_convexHull_clarkeJacobian_apply_eq {G : E → F} {x y : E}
    (hG : ∀ z ∈ segment ℝ x y, LocallyLipschitzAt G z) :
    ∃ M ∈ convexHull ℝ (⋃ z ∈ segment ℝ x y, clarkeJacobian G z), G y - G x = M (y - x) := by
  obtain ⟨M, hM, heq⟩ := sub_mem_convexHull_clarkeJacobian_apply_segment hG
  exact ⟨M, hM, heq.symm⟩

/-- **Clarke Vector Mean Value Theorem (explicit finite convex combination form)**: if `G : E → F`
is locally Lipschitz along `segment ℝ x y`, then `G y - G x` equals `(∑ i, w i • M i) (y - x)` for
some finite convex combination of operators `M i ∈ clarkeJacobian G (z i)` at points
`z i ∈ segment ℝ x y`. -/
theorem exists_convex_comb_clarkeJacobian_apply_eq {G : E → F} {x y : E}
    (hG : ∀ z ∈ segment ℝ x y, LocallyLipschitzAt G z) :
    ∃ (m : ℕ) (w : Fin m → ℝ) (z : Fin m → E) (M : Fin m → E →L[ℝ] F),
      (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧
      (∀ i, z i ∈ segment ℝ x y ∧ M i ∈ clarkeJacobian G (z i)) ∧
      G y - G x = (∑ i, w i • M i) (y - x) := by
  classical
  obtain ⟨M₀, hM₀_mem, hM₀_eq⟩ := exists_mem_convexHull_clarkeJacobian_apply_eq hG
  obtain ⟨ι, (_ : Fintype ι), zM, w', hmem, _, hw0, hw1, hcomb⟩ :=
    eq_pos_convex_span_of_mem_convexHull hM₀_mem
  let e := (Fintype.equivFin ι).symm
  have hchoose : ∀ i : ι, ∃ p : E × (E →L[ℝ] F),
      (p.1 ∈ segment ℝ x y ∧ p.2 ∈ clarkeJacobian G p.1) ∧ p.2 = zM i := fun i ↦ by
    obtain ⟨q, hq, hMq⟩ := mem_iUnion₂.1 (hmem (mem_range_self i))
    exact ⟨⟨q, zM i⟩, ⟨hq, hMq⟩, rfl⟩
  choose p hp_spec hp_eq using hchoose
  refine ⟨Fintype.card ι, fun k ↦ w' (e k), fun k ↦ (p (e k)).1, fun k ↦ (p (e k)).2,
    fun k ↦ (hw0 (e k)).le, ?_, fun k ↦ (hp_spec (e k)), ?_⟩
  · rw [Fintype.sum_equiv e (fun k ↦ w' (e k)) w' fun _ ↦ rfl]
    convert hw1
  · have hsum : ∑ k : Fin (Fintype.card ι), w' (e k) • (p (e k)).2 = M₀ := by
      have hcongr : ∀ k : Fin (Fintype.card ι), w' (e k) • (p (e k)).2 = w' (e k) • zM (e k) :=
        fun k ↦ by rw [hp_eq (e k)]
      simp_rw [hcongr]
      rw [Fintype.sum_equiv e (fun k ↦ w' (e k) • zM (e k)) (fun i ↦ w' i • zM i) fun _ ↦ rfl]
      convert hcomb
    rw [hsum, hM₀_eq]

end VectorMVT

section PerturbationAndCoercivity

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- **Jacobian-deviation perturbation bound**: if `G : E → F` is locally Lipschitz along
`segment ℝ x y` and every `M ∈ clarkeJacobian G z` (`z ∈ segment ℝ x y`) satisfies `‖M - A‖ ≤ r`,
then `‖G y - G x - A (y - x)‖ ≤ r * ‖y - x‖`. -/
theorem norm_sub_sub_linearMap_le_of_clarkeJacobian {G : E → F} {x y : E} (A : E →L[ℝ] F)
    {r : ℝ} (hG : ∀ z ∈ segment ℝ x y, LocallyLipschitzAt G z)
    (hdev : ∀ z ∈ segment ℝ x y, ∀ M ∈ clarkeJacobian G z, ‖M - A‖ ≤ r) :
    ‖G y - G x - A (y - x)‖ ≤ r * ‖y - x‖ := by
  obtain ⟨M₀, hM₀_mem, hM₀_eq⟩ := exists_mem_convexHull_clarkeJacobian_apply_eq hG
  have hbd : ‖M₀ - A‖ ≤ r := by
    have hsub : convexHull ℝ (⋃ z ∈ segment ℝ x y, clarkeJacobian G z) ⊆
        Metric.closedBall A r := by
      refine convexHull_min ?_ (convex_closedBall A r)
      intro M hM
      obtain ⟨z, hz, hMz⟩ := mem_iUnion₂.1 hM
      simpa [Metric.mem_closedBall, dist_eq_norm] using hdev z hz M hMz
    simpa [Metric.mem_closedBall, dist_eq_norm] using hsub hM₀_mem
  rw [hM₀_eq, ← sub_apply]
  exact ((M₀ - A).le_opNorm (y - x)).trans (mul_le_mul_of_nonneg_right hbd (norm_nonneg _))

/-- **Segmentwise Clarke-Jacobian Lipschitz increment bound**: if `G : E → F` is locally
Lipschitz along `segment ℝ x y` and every `M ∈ clarkeJacobian G z` (`z ∈ segment ℝ x y`) has
operator norm `≤ r`, then `‖G y - G x‖ ≤ r * ‖y - x‖`. -/
theorem norm_sub_le_of_clarkeJacobian {G : E → F} {x y : E} {r : ℝ}
    (hG : ∀ z ∈ segment ℝ x y, LocallyLipschitzAt G z)
    (hbd : ∀ z ∈ segment ℝ x y, ∀ M ∈ clarkeJacobian G z, ‖M‖ ≤ r) :
    ‖G y - G x‖ ≤ r * ‖y - x‖ := by
  simpa using norm_sub_sub_linearMap_le_of_clarkeJacobian (0 : E →L[ℝ] F) hG fun z hz M hM ↦ by
    simpa using hbd z hz M hM

/-- **Segmentwise Clarke-Jacobian coercivity lower bound**: if `B : E →L[ℝ] F` satisfies
`μ * ‖v‖ ≤ ‖B v‖` for all `v`, `G` is locally Lipschitz along `segment ℝ x y`, and every
`M ∈ clarkeJacobian G z` (`z ∈ segment ℝ x y`) satisfies `‖M - B‖ ≤ δ`, then
`(μ - δ) * ‖y - x‖ ≤ ‖G y - G x‖`. -/
theorem le_norm_sub_of_clarkeJacobian_sub {G : E → F} {x y : E} {B : E →L[ℝ] F} {μ δ : ℝ}
    (hG : ∀ z ∈ segment ℝ x y, LocallyLipschitzAt G z)
    (hB : ∀ v : E, μ * ‖v‖ ≤ ‖B v‖)
    (hdev : ∀ z ∈ segment ℝ x y, ∀ M ∈ clarkeJacobian G z, ‖M - B‖ ≤ δ) :
    (μ - δ) * ‖y - x‖ ≤ ‖G y - G x‖ := by
  have hper := norm_sub_sub_linearMap_le_of_clarkeJacobian B hG hdev
  have htri : ‖B (y - x)‖ ≤ ‖G y - G x‖ + ‖G y - G x - B (y - x)‖ := by
    calc ‖B (y - x)‖ = ‖(G y - G x) - (G y - G x - B (y - x))‖ := by rw [sub_sub_cancel]
      _ ≤ ‖G y - G x‖ + ‖G y - G x - B (y - x)‖ := norm_sub_le _ _
  linarith [hB (y - x)]

end PerturbationAndCoercivity

section FiniteSum

/-- Finite sums preserve `LocallyLipschitzAt`. -/
theorem LocallyLipschitzAt.finset_sum {ι E F : Type*} [PseudoMetricSpace E]
    [SeminormedAddCommGroup F] (s : Finset ι) {G : ι → E → F} {x : E}
    (hG : ∀ i ∈ s, LocallyLipschitzAt (G i) x) :
    LocallyLipschitzAt (fun z ↦ ∑ i ∈ s, G i z) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (LipschitzWith.const (0 : F)).locallyLipschitzAt x
  | @insert a t ha ih =>
    have ha' : LocallyLipschitzAt (G a) x := hG a (Finset.mem_insert_self a t)
    have ht' : LocallyLipschitzAt (fun z ↦ ∑ i ∈ t, G i z) x :=
      ih fun i hi ↦ hG i (Finset.mem_insert_of_mem hi)
    have hfn : (fun z ↦ ∑ i ∈ insert a t, G i z) = G a + fun z ↦ ∑ i ∈ t, G i z :=
      funext fun z ↦ Finset.sum_insert ha
    rw [hfn]
    exact ha'.add ht'

/-- **Finite-sum Clarke generalized Jacobian decomposition**: in finite dimensions, any element
`M ∈ clarkeJacobian (fun z ↦ ∑ i ∈ s, G i z) x` decomposes as `M = ∑ i ∈ s, Ms i` with
`Ms i ∈ clarkeJacobian (G i) x` for all `i ∈ s`. -/
theorem exists_sum_mem_clarkeJacobian_eq {ι E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (s : Finset ι) {G : ι → E → F} {x : E}
    (hG : ∀ i ∈ s, LocallyLipschitzAt (G i) x) {M : E →L[ℝ] F}
    (hM : M ∈ clarkeJacobian (fun z ↦ ∑ i ∈ s, G i z) x) :
    ∃ Ms : ι → E →L[ℝ] F, (∀ i ∈ s, Ms i ∈ clarkeJacobian (G i) x) ∧ M = ∑ i ∈ s, Ms i := by
  classical
  revert M
  induction s using Finset.induction_on with
  | empty =>
    intro M hM
    simp only [Finset.sum_empty] at hM
    have h0 : clarkeJacobian (fun _ : E ↦ (0 : F)) x = {0} := clarkeJacobian_const 0 x
    rw [h0, mem_singleton_iff] at hM
    exact ⟨fun _ ↦ 0, fun _ hi ↦ (Finset.notMem_empty _ hi).elim, by simpa using hM⟩
  | @insert a t ha ih =>
    intro M hM
    have hsum_fn : (fun z ↦ ∑ i ∈ insert a t, G i z) = G a + fun z ↦ ∑ i ∈ t, G i z := by
      ext z; simp [Finset.sum_insert ha]
    have ha_lip : LocallyLipschitzAt (G a) x := hG a (Finset.mem_insert_self a t)
    have ht_lip : LocallyLipschitzAt (fun z ↦ ∑ i ∈ t, G i z) x :=
      LocallyLipschitzAt.finset_sum t fun i hi ↦ hG i (Finset.mem_insert_of_mem hi)
    rw [hsum_fn] at hM
    obtain ⟨A, hA, B, hB, rfl⟩ := ha_lip.clarkeJacobian_add_subset ht_lip hM
    obtain ⟨Ms, hMs, rfl⟩ := ih (fun i hi ↦ hG i (Finset.mem_insert_of_mem hi)) hB
    refine ⟨Function.update Ms a A, fun i hi ↦ ?_, ?_⟩
    · rcases Finset.mem_insert.1 hi with rfl | hit
      · simpa using hA
      · have hne : i ≠ a := fun heq ↦ ha (heq ▸ hit)
        rw [Function.update_of_ne hne]
        exact hMs i hit
    · rw [Finset.sum_insert ha, Function.update_self]
      congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hne : i ≠ a := fun heq ↦ ha (heq ▸ hi)
      exact (Function.update_of_ne hne A Ms).symm

end FiniteSum

section Witnesses

/-- `[Nontrivial]` positive witness: for `G : (Fin 2 → ℝ) → (Fin 2 → ℝ)` defined by
`z ↦ ![z 0, |z 1|]`, across `x = ![0, -1]` and `y = ![0, 1]`, the increment `G y - G x = 0` is
realized in `(fun M ↦ M (y - x)) '' convexHull ℝ (⋃ z ∈ segment ℝ x y, clarkeJacobian G z)`. -/
theorem exists_nontrivial_clarkeMeanValue_witness :
    ∃ (G : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (x y : Fin 2 → ℝ),
      x ≠ y ∧
      (∀ z ∈ segment ℝ x y, LocallyLipschitzAt G z) ∧
      ∃ M ∈ convexHull ℝ (⋃ z ∈ segment ℝ x y, clarkeJacobian G z), G y - G x = M (y - x) := by
  let G : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun z ↦ ![z 0, |z 1|]
  let x : Fin 2 → ℝ := ![0, -1]
  let y : Fin 2 → ℝ := ![0, 1]
  have hxy : x ≠ y := fun h ↦ by
    have h1 := congrFun h 1
    norm_num [x, y] at h1
  have hGlip : LipschitzWith 1 G := by
    refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
    rw [NNReal.coe_one, one_mul, dist_pi_le_iff dist_nonneg]
    intro i
    fin_cases i
    · simpa [G, Real.dist_eq, dist_eq_norm] using norm_le_pi_norm (u - v) 0
    · simpa [G, Real.dist_eq, dist_eq_norm] using
        (abs_abs_sub_abs_le (u 1) (v 1)).trans (norm_le_pi_norm (u - v) 1)
  have hseg : ∀ z ∈ segment ℝ x y, LocallyLipschitzAt G z := fun z _ ↦ hGlip.locallyLipschitzAt z
  obtain ⟨M, hM, heq⟩ := exists_mem_convexHull_clarkeJacobian_apply_eq hseg
  exact ⟨G, x, y, hxy, hseg, M, hM, heq⟩

/-- `[Nontrivial]` sharpness witness for the convex hull in Clarke's vector MVT: for the
smooth curve `G : ℝ → (Fin 2 → ℝ)`, `G t = ![t ^ 2, t ^ 3]`, between `0` and `1`,
`G 1 - G 0 = ![1, 1]` cannot be written as `M (1 - 0)` for any single `M ∈ clarkeJacobian G z`
(`z ∈ segment ℝ 0 1`). Taking the convex hull in the vector MVT is therefore sharp. -/
theorem exists_nontrivial_clarkeMVT_not_single_point_witness :
    ∃ (G : ℝ → (Fin 2 → ℝ)) (x y : ℝ),
      x ≠ y ∧
      (∀ z ∈ segment ℝ x y, LocallyLipschitzAt G z) ∧
      ¬ ∃ z ∈ segment ℝ x y, ∃ M ∈ clarkeJacobian G z, G y - G x = M (y - x) := by
  let G : ℝ → (Fin 2 → ℝ) := fun t ↦ ![t ^ 2, t ^ 3]
  have hC1 : ContDiff ℝ 1 G := by
    refine contDiff_pi.2 fun i ↦ ?_
    fin_cases i
    · change ContDiff ℝ 1 (fun t : ℝ ↦ t ^ 2)
      exact contDiff_id.pow 2
    · change ContDiff ℝ 1 (fun t : ℝ ↦ t ^ 3)
      exact contDiff_id.pow 3
  refine ⟨G, 0, 1, zero_ne_one, fun z _ ↦ (hC1.contDiffAt (n := 1)).locallyLipschitzAt, ?_⟩
  rintro ⟨z, -, M, hM, heq⟩
  rw [(hC1.contDiffAt (n := 1)).clarkeJacobian_eq_singleton, mem_singleton_iff] at hM
  subst hM
  have hderiv : HasDerivAt G ![2 * z, 3 * z ^ 2] z := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · simpa [G] using hasDerivAt_pow 2 z
    · simpa [G] using hasDerivAt_pow 3 z
  rw [sub_zero, hderiv.hasFDerivAt.fderiv, ContinuousLinearMap.toSpanSingleton_apply, one_smul]
    at heq
  have h0 := congrFun heq 0
  have h1 := congrFun heq 1
  simp only [Pi.sub_apply, G, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, one_pow,
    sub_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h0 h1
  have hz : z = 1 / 2 := by linarith
  rw [hz] at h1
  norm_num at h1

/-- `[Nontrivial]` sharpness witness for segmentwise local Lipschitzness: `t ↦ Real.sqrt |t|` on `ℝ`
fails `LocallyLipschitzAt` at `0 ∈ segment ℝ (-1) 1`. -/
theorem exists_nontrivial_not_locallyLipschitzAt_seg_witness :
    ∃ (G : ℝ → ℝ) (x y z : ℝ),
      z ∈ segment ℝ x y ∧ ¬ LocallyLipschitzAt G z :=
  ⟨fun t : ℝ ↦ Real.sqrt |t|, -1, 1, 0,
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by norm_num⟩,
    fun h ↦
      not_isLocallyLipschitzAt_sqrt_norm_zero (locallyLipschitzAt_iff_isLocallyLipschitzAt.1 h)⟩

end Witnesses

end VariationalAnalysis
