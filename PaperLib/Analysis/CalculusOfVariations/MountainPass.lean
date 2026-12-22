/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Variational.Ekeland
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.ContinuousMap.Algebra

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Path-Space Pseudogradients and the Ambrosetti--Rabinowitz Mountain Pass Theorem

This module develops compact-domain minimax path spaces, partition-of-unity tent pseudogradient
vector fields, steepest-descent path deformations without auxiliary Banach ordinary differential
equation flows, the general Ekeland path-space minimax theorem, the unconditional
Ambrosetti--Rabinowitz Mountain Pass theorem on real Banach spaces, the Nehari natural-constraint
manifold, and Palais--Smale sequence norm boundedness under $(\mathrm{AR})_\mu$.

## Main declarations

- `TauCeti.minimaxPathSpace`, `TauCeti.pathSupremum`, `TauCeti.minimaxValue`,
  `TauCeti.tentFunction`: compact-domain minimax path spaces, path suprema, minimax levels, and
  normalized tent cutoffs.
- `TauCeti.exists_tent_pseudogradient`, `TauCeti.exists_pathSupremum_add_smul_le`,
  `TauCeti.exists_approx_critical_point_minimaxValue`,
  `TauCeti.exists_isPalaisSmaleSeqAt_minimaxValue`: tent pseudogradient, steepest-descent step, and
  general Ekeland path-space minimax theorem.
- `TauCeti.mountainPassBoundary`, `TauCeti.straightLinePath`, `TauCeti.originMountainPassPaths`,
  `TauCeti.originMountainPassLevel`, `TauCeti.HasMountainPassGeometry`, `TauCeti.nehariManifold`,
  `TauCeti.HasMountainPassGeometry.exists_isPalaisSmaleSeqAt`,
  `TauCeti.HasMountainPassGeometry.exists_critical_point`,
  `TauCeti.HasMountainPassGeometry.exists_mem_nehariManifold_and_fderiv_eq_zero`: Mountain Pass path
  space, geometry predicate, Nehari manifold, and Ambrosetti--Rabinowitz Mountain Pass theorems.
- `TauCeti.HasAmbrosettiRabinowitz`, `TauCeti.fderiv_half_norm_sq_apply_self`,
  `TauCeti.HasAmbrosettiRabinowitz.coercive_le`,
  `TauCeti.HasAmbrosettiRabinowitz.isBounded_range_of_isPalaisSmaleSeqAt`,
  `TauCeti.exists_mountainPass_nehari_ambrosettiRabinowitz_witnesses`: $(\mathrm{AR})_\mu$
  coercivity, Palais--Smale norm boundedness, and domain-authentic witnesses.

## References

* Yunyan Yang, *Adams type inequalities and related elliptic partial differential equations in
  dimension four*, arXiv:1105.1528 (2011) (source licensed under CC BY 3.0).
-/

@[expose] public section

open Filter Set Topology

namespace TauCeti

/-! ### Compact-domain minimax path spaces, path suprema, and tent cutoffs -/

section MinimaxPathSpace
variable {K E : Type*} [TopologicalSpace K] [TopologicalSpace E]
/-- Given `K₀ ⊆ K` and `g₀ : C(K, E)`, the *admissible minimax path space* consists of all
continuous maps `γ : C(K, E)` agreeing with `g₀` on `K₀`. -/
def minimaxPathSpace (K₀ : Set K) (g₀ : C(K, E)) : Set C(K, E) := {γ | ∀ u ∈ K₀, γ u = g₀ u}

/-- Definitional equality for `TauCeti.minimaxPathSpace`. -/
theorem minimaxPathSpace_def (K₀ : Set K) (g₀ : C(K, E)) :
    minimaxPathSpace K₀ g₀ = {γ : C(K, E) | ∀ u ∈ K₀, γ u = g₀ u} := rfl

/-- Membership characterization for `TauCeti.minimaxPathSpace K₀ g₀`. -/
@[simp, grind =] theorem mem_minimaxPathSpace_iff {K₀ : Set K} {g₀ γ : C(K, E)} :
    γ ∈ minimaxPathSpace K₀ g₀ ↔ ∀ u ∈ K₀, γ u = g₀ u := Iff.rfl

/-- The reference map `g₀` always belongs to `TauCeti.minimaxPathSpace K₀ g₀`. -/
theorem self_mem_minimaxPathSpace (K₀ : Set K) (g₀ : C(K, E)) :
    g₀ ∈ minimaxPathSpace K₀ g₀ := fun _ _ ↦ rfl

/-- The admissible minimax path space `TauCeti.minimaxPathSpace K₀ g₀` is always nonempty. -/
theorem nonempty_minimaxPathSpace (K₀ : Set K) (g₀ : C(K, E)) :
    (minimaxPathSpace K₀ g₀).Nonempty := ⟨g₀, self_mem_minimaxPathSpace K₀ g₀⟩

/-- When `E` is Hausdorff, `TauCeti.minimaxPathSpace K₀ g₀` is closed in `C(K, E)`. -/
theorem isClosed_minimaxPathSpace [T2Space E] (K₀ : Set K) (g₀ : C(K, E)) :
    IsClosed (minimaxPathSpace K₀ g₀) := by
  have heq : minimaxPathSpace K₀ g₀ = ⋂ u ∈ K₀, {γ : C(K, E) | γ u = g₀ u} := by ext γ; simp
  rw [heq]; exact isClosed_biInter fun u _ ↦ isClosed_eq (continuous_eval_const u) continuous_const

/-- Perturbing `γ ∈ minimaxPathSpace K₀ g₀` by `t • W` with `W = 0` on `K₀` stays admissible. -/
theorem add_smul_mem_minimaxPathSpace {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K₀ : Set K} {g₀ γ W : C(K, F)} (hγ : γ ∈ minimaxPathSpace K₀ g₀)
    (hW : ∀ u ∈ K₀, W u = 0) (t : ℝ) : γ + t • W ∈ minimaxPathSpace K₀ g₀ :=
  fun u hu ↦ by simp [hγ u hu, hW u hu]

/-- The *path supremum* `sup_{u ∈ K} φ(γ(u))` of `φ : E → ℝ` along `γ : C(K, E)`. -/
noncomputable def pathSupremum (φ : E → ℝ) (γ : C(K, E)) : ℝ := sSup (range (φ ∘ γ))

/-- Definitional equality for `TauCeti.pathSupremum`. -/
theorem pathSupremum_def (φ : E → ℝ) (γ : C(K, E)) : pathSupremum φ γ = sSup (range (φ ∘ γ)) := rfl

/-- Along a constant map on a nonempty domain, `TauCeti.pathSupremum` equals the constant value. -/
@[simp, grind =] theorem pathSupremum_const [Nonempty K] (φ : E → ℝ) (x : E) :
    pathSupremum φ (ContinuousMap.const K x) = φ x := by
  have hrng : range (φ ∘ ContinuousMap.const K x) = {φ x} := by ext y; simp [Function.comp_def]
  rw [pathSupremum_def, hrng, csSup_singleton]

/-- On a compact domain `K`, continuous `φ` satisfies `φ (γ u) ≤ pathSupremum φ γ` for `u : K`. -/
theorem le_pathSupremum [CompactSpace K] {φ : E → ℝ} (hφ : Continuous φ) (γ : C(K, E)) (u : K) :
    φ (γ u) ≤ pathSupremum φ γ :=
  le_csSup (isCompact_range (hφ.comp γ.continuous)).bddAbove (mem_range_self u)

/-- On nonempty compact `K` with continuous `φ`, `pathSupremum φ γ ≤ M ↔ ∀ u, φ (γ u) ≤ M`. -/
theorem pathSupremum_le_iff [CompactSpace K] [Nonempty K] {φ : E → ℝ} (hφ : Continuous φ)
    {γ : C(K, E)} {M : ℝ} : pathSupremum φ γ ≤ M ↔ ∀ u : K, φ (γ u) ≤ M :=
  ⟨fun h u ↦ (le_pathSupremum hφ γ u).trans h,
    fun h ↦ csSup_le (range_nonempty (φ ∘ γ)) (forall_mem_range.mpr h)⟩

/-- On nonempty compact `K`, `TauCeti.pathSupremum φ γ` is attained whenever `φ` is continuous. -/
theorem exists_eq_pathSupremum [CompactSpace K] [Nonempty K] {φ : E → ℝ} (hφ : Continuous φ)
    (γ : C(K, E)) : ∃ u : K, φ (γ u) = pathSupremum φ γ :=
  mem_range.mp ((isCompact_range (hφ.comp γ.continuous)).sSup_mem (range_nonempty (φ ∘ γ)))

/-- On compact `K`, `TauCeti.pathSupremum φ : C(K, E) → ℝ` is continuous when `φ` is continuous. -/
theorem continuous_pathSupremum [CompactSpace K] {φ : E → ℝ} (hφ : Continuous φ) :
    Continuous (pathSupremum φ : C(K, E) → ℝ) := by
  let Φ : C(E, ℝ) := ⟨φ, hφ⟩
  have hcomp : Continuous (fun p : C(K, E) × K ↦ (Φ.comp p.1) p.2) :=
    continuous_eval.comp (Φ.continuous_postcomp.prodMap continuous_id)
  have hcont := isCompact_univ.continuous_sSup (f := fun (γ : C(K, E)) (u : K) ↦ (Φ.comp γ) u) hcomp
  have heq : (fun γ : C(K, E) ↦ sSup ((fun u : K ↦ (Φ.comp γ) u) '' univ)) = pathSupremum φ := by
    ext γ; simp [pathSupremum_def, Φ, image_univ, Function.comp_def]
  rwa [heq] at hcont

/-- The *minimax value* `inf_{γ ∈ minimaxPathSpace K₀ g₀} pathSupremum φ γ`. -/
noncomputable def minimaxValue (φ : E → ℝ) (K₀ : Set K) (g₀ : C(K, E)) : ℝ :=
  sInf (pathSupremum φ '' minimaxPathSpace K₀ g₀)

/-- Definitional equality for `TauCeti.minimaxValue`. -/
theorem minimaxValue_def (φ : E → ℝ) (K₀ : Set K) (g₀ : C(K, E)) :
    minimaxValue φ K₀ g₀ = sInf (pathSupremum φ '' minimaxPathSpace K₀ g₀) := rfl

/-- When `K₀ = Set.univ`, `TauCeti.minimaxValue` collapses to `pathSupremum φ g₀`. -/
@[simp, grind =] theorem minimaxValue_univ (φ : E → ℝ) (g₀ : C(K, E)) :
    minimaxValue φ univ g₀ = pathSupremum φ g₀ := by
  have hset : minimaxPathSpace univ g₀ = {g₀} := by ext γ; simp [ContinuousMap.ext_iff]
  rw [minimaxValue_def, hset, image_singleton, csInf_singleton]

/-- Under `BddBelow`, `minimaxValue φ K₀ g₀ ≤ pathSupremum φ γ` for `γ ∈ minimaxPathSpace K₀ g₀`. -/
theorem minimaxValue_le_pathSupremum {φ : E → ℝ} {K₀ : Set K} {g₀ γ : C(K, E)}
    (hbdd : BddBelow (pathSupremum φ '' minimaxPathSpace K₀ g₀))
    (hγ : γ ∈ minimaxPathSpace K₀ g₀) : minimaxValue φ K₀ g₀ ≤ pathSupremum φ γ :=
  csInf_le hbdd (mem_image_of_mem (pathSupremum φ) hγ)

/-- Any uniform lower bound on `pathSupremum φ γ` over `minimaxPathSpace K₀ g₀` bounds
`TauCeti.minimaxValue φ K₀ g₀` from below. -/
theorem le_minimaxValue {φ : E → ℝ} {K₀ : Set K} {g₀ : C(K, E)} {M : ℝ}
    (hM : ∀ γ ∈ minimaxPathSpace K₀ g₀, M ≤ pathSupremum φ γ) : M ≤ minimaxValue φ K₀ g₀ :=
  le_csInf ((nonempty_minimaxPathSpace K₀ g₀).image (pathSupremum φ)) <| by
    rintro _ ⟨γ, hγ, rfl⟩; exact hM γ hγ

/-- Under `BddBelow`, `M ≤ minimaxValue φ K₀ g₀` iff `M ≤ pathSupremum φ γ` for admissible `γ`. -/
theorem le_minimaxValue_iff {φ : E → ℝ} {K₀ : Set K} {g₀ : C(K, E)} {M : ℝ}
    (hbdd : BddBelow (pathSupremum φ '' minimaxPathSpace K₀ g₀)) :
    M ≤ minimaxValue φ K₀ g₀ ↔ ∀ γ ∈ minimaxPathSpace K₀ g₀, M ≤ pathSupremum φ γ :=
  ⟨fun h _ hγ ↦ h.trans (minimaxValue_le_pathSupremum hbdd hγ), le_minimaxValue⟩
end MinimaxPathSpace

section TentPseudogradient
variable {K : Type*} [PseudoMetricSpace K]
/-- The *normalized tent function* `w ↦ max 0 (1 - dist w u / r)` centered at `u : K`. -/
noncomputable def tentFunction (u : K) (r : ℝ) : C(K, ℝ) where
  toFun w := max 0 (1 - dist w u / r)
  continuous_toFun :=
    continuous_const.max (continuous_const.sub ((continuous_id.dist continuous_const).div_const r))

/-- Definitional equality for the underlying function of `TauCeti.tentFunction`. -/
theorem tentFunction_def (u : K) (r : ℝ) :
    (tentFunction u r : K → ℝ) = fun w ↦ max 0 (1 - dist w u / r) := rfl

/-- Pointwise evaluation of `TauCeti.tentFunction`. -/
@[simp, grind =] theorem tentFunction_apply (u : K) (r : ℝ) (w : K) :
    tentFunction u r w = max 0 (1 - dist w u / r) := rfl

/-- Normalized tent functions take nonnegative values everywhere. -/
theorem tentFunction_nonneg (u : K) (r : ℝ) (w : K) : 0 ≤ tentFunction u r w := le_max_left 0 _

/-- For `0 ≤ r`, normalized tent functions are bounded above by `1`. -/
theorem tentFunction_le_one (u : K) {r : ℝ} (hr : 0 ≤ r) (w : K) : tentFunction u r w ≤ 1 := by
  rw [tentFunction_apply]; exact max_le zero_le_one (sub_le_self 1 (div_nonneg dist_nonneg hr))

/-- Outside the open ball of radius `r > 0` around `u`, `TauCeti.tentFunction u r` vanishes. -/
theorem tentFunction_eq_zero_of_le_dist {u w : K} {r : ℝ} (hr : 0 < r) (hd : r ≤ dist w u) :
    tentFunction u r w = 0 := by
  rw [tentFunction_apply, max_eq_left_iff, sub_nonpos, one_le_div hr]; exact hd

/-- On the half-radius ball `dist w u < r / 2` (`r > 0`), `1 / 2 ≤ tentFunction u r w`. -/
theorem one_half_le_tentFunction_of_dist_lt {u w : K} {r : ℝ} (hr : 0 < r) (hd : dist w u < r / 2) :
    1 / 2 ≤ tentFunction u r w := by
  have hdiv : dist w u / r < 1 / 2 := by rw [div_lt_iff₀ hr]; linarith
  exact (by linarith : (1 / 2 : ℝ) ≤ 1 - dist w u / r).trans (le_max_right 0 _)

private lemma exists_norm_le_one_and_apply_lt_neg {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {L : E →L[ℝ] ℝ} {m : ℝ} (hm : 0 < m) (hL : m < ‖L‖) :
    ∃ v : E, ‖v‖ ≤ 1 ∧ L v < -m := by
  by_contra! h
  refine hL.not_ge (L.opNorm_le_of_unit_norm hm.le fun x hx ↦ ?_)
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨h x hx.le, by linarith [h (-x) (by simpa only [norm_neg] using hx.le), map_neg L x]⟩

/-- **Partition-of-unity tent pseudogradient lemma.** On a pseudometric space `K`, given closed
`K₀ ⊆ K`, compact `A ⊆ K` disjoint from `K₀`, and continuous `G : K → (E →L[ℝ] ℝ)` satisfying
`m < ‖G u‖` on `A` (`0 < m`), there exists `W : C(K, E)` vanishing on `K₀` with `‖W w‖ ≤ 1` and
`G w (W w) ≤ 0` everywhere, and `G w (W w) ≤ -m` on `A`. -/
theorem exists_tent_pseudogradient {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {K₀ A : Set K} (hK₀ : IsClosed K₀) (hA : IsCompact A) (hdisj : Disjoint A K₀)
    {G : K → (E →L[ℝ] ℝ)} (hG : Continuous G) {m : ℝ} (hm : 0 < m)
    (hnorm : ∀ u ∈ A, m < ‖G u‖) :
    ∃ W : C(K, E), (∀ w ∈ K₀, W w = 0) ∧ (∀ w : K, ‖W w‖ ≤ 1) ∧
      (∀ w : K, G w (W w) ≤ 0) ∧ ∀ w ∈ A, G w (W w) ≤ -m := by
  classical
  have hlocal (u : K) : ∃ (v : E) (r : ℝ), 0 < r ∧ ‖v‖ ≤ 1 ∧
      (u ∈ A → Metric.ball u r ⊆ K₀ᶜ ∧ ∀ w ∈ Metric.ball u r, G w v < -m) := by
    by_cases hu : u ∈ A
    · obtain ⟨v, hv_norm, hv_lt⟩ := exists_norm_le_one_and_apply_lt_neg hm (hnorm u hu)
      obtain ⟨r₁, hr₁_pos, hr₁⟩ :=
        Metric.isOpen_iff.mp hK₀.isOpen_compl u (Disjoint.subset_compl_right hdisj hu)
      have hopen : IsOpen {w : K | G w v < -m} :=
        isOpen_lt ((ContinuousLinearMap.apply ℝ ℝ v).continuous.comp hG) continuous_const
      obtain ⟨r₂, hr₂_pos, hr₂⟩ := Metric.isOpen_iff.mp hopen u hv_lt
      refine ⟨v, min r₁ r₂, lt_min hr₁_pos hr₂_pos, hv_norm, fun _ ↦
        ⟨(Metric.ball_subset_ball (min_le_left r₁ r₂)).trans hr₁,
          fun w hw ↦ hr₂ (Metric.ball_subset_ball (min_le_right r₁ r₂) hw)⟩⟩
    · exact ⟨0, 1, one_pos, by simp, fun h ↦ (hu h).elim⟩
  choose v r hr_pos hv_norm hball using hlocal
  obtain ⟨b, hbA, hb_fin, hA_sub⟩ := hA.elim_finite_subcover_image (fun _ _ ↦ Metric.isOpen_ball)
    fun u hu ↦ mem_biUnion hu (Metric.mem_ball_self (half_pos (hr_pos u)))
  let s : Finset K := hb_fin.toFinset
  let S : K → ℝ := fun w ↦ ∑ u ∈ s, tentFunction u (r u) w
  have hS_cont : Continuous S := by dsimp [S]; fun_prop
  have hS_nonneg (w : K) : 0 ≤ S w := Finset.sum_nonneg fun u _ ↦ tentFunction_nonneg u (r u) w
  let D : K → ℝ := fun w ↦ max (1 / 2 : ℝ) (S w)
  have hD_pos (w : K) : 0 < D w := lt_of_lt_of_le (by norm_num) (le_max_left (1 / 2 : ℝ) (S w))
  have hnum_cont : Continuous (fun w : K ↦ ∑ u ∈ s, tentFunction u (r u) w • v u) := by fun_prop
  let W : C(K, E) := ⟨fun w ↦ (D w)⁻¹ • ∑ u ∈ s, tentFunction u (r u) w • v u,
    ((continuous_const.max hS_cont).inv₀ fun w ↦ (hD_pos w).ne').smul hnum_cont⟩
  have hGW (w : K) : G w (W w) ≤ -m * ((D w)⁻¹ * S w) := by
    change G w ((D w)⁻¹ • ∑ u ∈ s, tentFunction u (r u) w • v u) ≤ _
    rw [map_smul, map_sum, smul_eq_mul]
    have hsum : ∑ u ∈ s, G w (tentFunction u (r u) w • v u) ≤ (-m) * S w := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun u hu ↦ ?_
      rw [map_smul, smul_eq_mul]; have huA : u ∈ A := hbA (hb_fin.mem_toFinset.mp hu)
      by_cases hdist : dist w u < r u
      · nlinarith [(hball u huA).2 w (Metric.mem_ball.mpr hdist), tentFunction_nonneg u (r u) w]
      · rw [tentFunction_eq_zero_of_le_dist (hr_pos u) (not_lt.mp hdist)]; simp
    exact (mul_le_mul_of_nonneg_left hsum (inv_pos.mpr (hD_pos w)).le).trans_eq (by ring)
  refine ⟨W, ?_, ?_, ?_, ?_⟩
  · intro w hw
    have hsum0 : ∑ u ∈ s, tentFunction u (r u) w • v u = 0 := Finset.sum_eq_zero fun u hu ↦ by
      have huA : u ∈ A := hbA (hb_fin.mem_toFinset.mp hu)
      have hnb : w ∉ Metric.ball u (r u) := fun hm ↦ (hball u huA).1 hm hw
      rw [tentFunction_eq_zero_of_le_dist (hr_pos u) (not_lt.mp (Metric.mem_ball.not.mp hnb)),
        zero_smul]
    change (D w)⁻¹ • ∑ u ∈ s, tentFunction u (r u) w • v u = 0; rw [hsum0, smul_zero]
  · intro w; change ‖(D w)⁻¹ • ∑ u ∈ s, tentFunction u (r u) w • v u‖ ≤ 1
    have hinv_pos : 0 < (D w)⁻¹ := inv_pos.mpr (hD_pos w)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hinv_pos]
    have hsum_norm : ‖∑ u ∈ s, tentFunction u (r u) w • v u‖ ≤ S w := by
      refine (norm_sum_le s _).trans (Finset.sum_le_sum fun u _ ↦ ?_)
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (tentFunction_nonneg u (r u) w)]
      exact mul_le_of_le_one_right (tentFunction_nonneg u (r u) w) (hv_norm u)
    calc (D w)⁻¹ * ‖∑ u ∈ s, tentFunction u (r u) w • v u‖
      _ ≤ (D w)⁻¹ * D w := mul_le_mul_of_nonneg_left
          (hsum_norm.trans (le_max_right (1 / 2) (S w))) hinv_pos.le
      _ = 1 := inv_mul_cancel₀ (hD_pos w).ne'
  · intro w; exact (hGW w).trans (by
      nlinarith [mul_nonneg (inv_pos.mpr (hD_pos w)).le (hS_nonneg w)])
  · intro w hw
    obtain ⟨u₀, hu₀_mem⟩ := mem_iUnion.mp (hA_sub hw)
    obtain ⟨hu₀_b, hu₀_ball⟩ := mem_iUnion.mp hu₀_mem
    have hhalf : 1 / 2 ≤ S w :=
      (one_half_le_tentFunction_of_dist_lt (hr_pos u₀) (Metric.mem_ball.mp hu₀_ball)).trans
        (Finset.single_le_sum (fun u _ ↦ tentFunction_nonneg u (r u) w)
          (hb_fin.mem_toFinset.mpr hu₀_b))
    have hcancel : (D w)⁻¹ * S w = 1 := by
      rw [show D w = S w from max_eq_right hhalf]; exact inv_mul_cancel₀ (by linarith)
    simpa only [hcancel, mul_one] using hGW w
end TentPseudogradient

/-! ### Steepest-descent deformation and general Ekeland path-space minimax theorem -/

section PathSpaceMinimax
/-- **Steepest-descent path deformation step.** On nonempty compact `K`, for $C^1$ `φ : E → ℝ`,
`γ₀, W : C(K, E)`, and `δ > 0`, if `fderiv ℝ φ (γ₀ w) (W w) ≤ 0` on `K` and
`fderiv ℝ φ (γ₀ w) (W w) ≤ -(3 / 2) * δ` whenever `pathSupremum φ γ₀ - δ ^ 2 ≤ φ (γ₀ w)`, then
`∃ t > 0, pathSupremum φ (γ₀ + t • W) ≤ pathSupremum φ γ₀ - (5 / 4) * δ * t`. -/
theorem exists_pathSupremum_add_smul_le {K E : Type*} [TopologicalSpace K] [CompactSpace K]
    [Nonempty K] [NormedAddCommGroup E] [NormedSpace ℝ E] {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ)
    {γ₀ W : C(K, E)} {δ : ℝ} (hδ : 0 < δ) (hdesc : ∀ w : K, fderiv ℝ φ (γ₀ w) (W w) ≤ 0)
    (hsteep : ∀ w : K, pathSupremum φ γ₀ - δ ^ 2 ≤ φ (γ₀ w) →
      fderiv ℝ φ (γ₀ w) (W w) ≤ -(3 / 2) * δ) :
    ∃ t > 0, pathSupremum φ (γ₀ + t • W) ≤ pathSupremum φ γ₀ - (5 / 4) * δ * t := by
  let P := K × Icc (0 : ℝ) 1; let ⟨w₀⟩ := ‹Nonempty K›
  have hP_ne : Nonempty P := ⟨(w₀, ⟨0, left_mem_Icc.mpr zero_le_one⟩)⟩
  let F : ℝ → P → ℝ := fun t p ↦
    fderiv ℝ φ (γ₀ p.1 + (t * (p.2 : ℝ)) • W p.1) (W p.1) - fderiv ℝ φ (γ₀ p.1) (W p.1)
  have hW_proj : Continuous (fun q : ℝ × P ↦ W q.2.1) :=
    W.continuous.comp (continuous_fst.comp continuous_snd)
  have hγ_proj : Continuous (fun q : ℝ × P ↦ γ₀ q.2.1) :=
    γ₀.continuous.comp (continuous_fst.comp continuous_snd)
  have hpt : Continuous (fun q : ℝ × P ↦ γ₀ q.2.1 + (q.1 * (q.2.2 : ℝ)) • W q.2.1) :=
    hγ_proj.add ((continuous_fst.mul
      (continuous_subtypeVal.comp (continuous_snd.comp continuous_snd))).smul hW_proj)
  have hdf : Continuous (fderiv ℝ φ) := hφ.continuous_fderiv one_ne_zero
  have hF_cont : Continuous ↿F :=
    (isBoundedBilinearMap_apply.continuous.comp ((hdf.comp hpt).prodMk hW_proj)).sub
      (isBoundedBilinearMap_apply.continuous.comp ((hdf.comp hγ_proj).prodMk hW_proj))
  let ω : ℝ → ℝ := fun t ↦ sSup (F t '' univ)
  have hω_zero : ω 0 = 0 := by
    have himg : F 0 '' univ = {0} := by
      ext y; simp only [F, zero_mul, zero_smul, add_zero, sub_self, mem_image, mem_univ, true_and,
        mem_singleton_iff]
      exact ⟨fun ⟨_, hy⟩ ↦ hy.symm, fun hy ↦ ⟨hP_ne.some, hy.symm⟩⟩
    change sSup (F 0 '' univ) = 0; rw [himg, csSup_singleton]
  obtain ⟨r, hr_pos, hr_lt⟩ := Metric.eventually_nhds_iff.mp <|
    ((isCompact_univ.continuous_sSup hF_cont).tendsto 0).eventually
      (gt_mem_nhds (by rw [hω_zero]; positivity : ω 0 < (1 / 4) * δ))
  let t : ℝ := min (r / 2) (δ / 2)
  have ht_pos : 0 < t := lt_min (half_pos hr_pos) (half_pos hδ)
  have hωt : ω t < (1 / 4) * δ := hr_lt <| by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
    exact (min_le_left _ _).trans_lt (half_lt_self hr_pos)
  have hFt_le (w : K) (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) 1) :
      fderiv ℝ φ (γ₀ w + (t * τ) • W w) (W w) ≤ fderiv ℝ φ (γ₀ w) (W w) + (1 / 4) * δ := by
    have hlt := (le_csSup (isCompact_univ.image (hF_cont.comp (Continuous.prodMk_right t))).bddAbove
      (mem_image_of_mem (F t) (mem_univ (w, ⟨τ, hτ⟩)))).trans_lt hωt
    dsimp only [F] at hlt; linarith
  refine ⟨t, ht_pos, (pathSupremum_le_iff hφ.continuous).mpr fun w ↦ ?_⟩
  let g : ℝ → ℝ := φ ∘ fun s ↦ γ₀ w + (t * s) • W w
  have hg_deriv (s : ℝ) : HasDerivAt g (t * fderiv ℝ φ (γ₀ w + (t * s) • W w) (W w)) s := by
    have hlin : HasDerivAt (fun s : ℝ ↦ γ₀ w + (t * s) • W w) (t • W w) s := by
      simpa only [mul_one] using
        (((hasDerivAt_id' s).const_mul t).smul_const (W w)).const_add (γ₀ w)
    simpa only [map_smul, smul_eq_mul] using
      ((hφ.differentiable one_ne_zero) _).hasFDerivAt.comp_hasDerivAt s hlin
  obtain ⟨τ, hτ, hslope⟩ := exists_hasDerivAt_eq_slope g
    (fun s ↦ t * fderiv ℝ φ (γ₀ w + (t * s) • W w) (W w)) zero_lt_one
    (fun s _ ↦ (hg_deriv s).continuousAt.continuousWithinAt) (fun s _ ↦ hg_deriv s)
  have hstep : φ ((γ₀ + t • W) w) ≤
      φ (γ₀ w) + t * (fderiv ℝ φ (γ₀ w) (W w) + (1 / 4) * δ) := by
    have hg1 : g 1 = φ ((γ₀ + t • W) w) := by
      simp [g, Function.comp_def, add_apply, smul_apply]
    have hg0 : g 0 = φ (γ₀ w) := by simp [g, Function.comp_def]
    linarith [hslope, mul_le_mul_of_nonneg_left (hFt_le w τ (Ioo_subset_Icc_self hτ)) ht_pos.le]
  by_cases hnear : pathSupremum φ γ₀ - δ ^ 2 ≤ φ (γ₀ w)
  · nlinarith [hsteep w hnear, le_pathSupremum hφ.continuous γ₀ w]
  · push Not at hnear; nlinarith [hdesc w, show t ≤ δ / 2 from min_le_right _ _]

section EkelandMinimax
variable {K E : Type*} [PseudoMetricSpace K] [CompactSpace K] [Nonempty K]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **General Ekeland path-space minimax theorem (quantitative approximate critical points).** Let
`E` be a real Banach space, `K` a nonempty compact pseudometric space, `K₀ ⊆ K` closed,
`g₀ : C(K, E)`, and `φ : E → ℝ` of class $C^1$. If `pathSupremum φ '' minimaxPathSpace K₀ g₀` is
bounded below and `φ (g₀ u) < minimaxValue φ K₀ g₀` on `K₀`, then for every `ε > 0` there exists
`x : E` with `|φ x - minimaxValue φ K₀ g₀| ≤ ε` and `‖fderiv ℝ φ x‖ ≤ ε`. -/
theorem exists_approx_critical_point_minimaxValue {K₀ : Set K} (hK₀ : IsClosed K₀) {g₀ : C(K, E)}
    {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hbdd : BddBelow (pathSupremum φ '' minimaxPathSpace K₀ g₀))
    (hboundary : ∀ u ∈ K₀, φ (g₀ u) < minimaxValue φ K₀ g₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ x : E, |φ x - minimaxValue φ K₀ g₀| ≤ ε ∧ ‖fderiv ℝ φ x‖ ≤ ε := by
  let c : ℝ := minimaxValue φ K₀ g₀
  by_contra! hno
  obtain ⟨ε₀, hε₀_pos, hgap⟩ : ∃ ε₀ > 0, ∀ u ∈ K₀, φ (g₀ u) ≤ c - ε₀ := by
    by_cases hK₀_ne : K₀.Nonempty
    · obtain ⟨u_max, hu_mem, hu_max⟩ :=
        hK₀.isCompact.exists_isMaxOn hK₀_ne (hφ.continuous.comp g₀.continuous).continuousOn
      refine ⟨c - φ (g₀ u_max), sub_pos.mpr (hboundary u_max hu_mem), fun u hu ↦ ?_⟩
      linarith [show φ (g₀ u) ≤ φ (g₀ u_max) from isMaxOn_iff.mp hu_max u hu]
    · exact ⟨1, one_pos, fun u hu ↦ (hK₀_ne ⟨u, hu⟩).elim⟩
  let η : ℝ := min (ε / 2) (ε₀ / 2)
  have hη_pos : 0 < η := lt_min (half_pos hε) (half_pos hε₀_pos)
  let δ : ℝ := min (ε / 2) √η
  have hδ_pos : 0 < δ := lt_min (half_pos hε) (Real.sqrt_pos.mpr hη_pos)
  have hδ_le_half : δ ≤ ε / 2 := min_le_left _ _
  have hδ_sq_le : δ ^ 2 ≤ η :=
    (sq_le_sq' (by linarith [Real.sqrt_nonneg η]) (min_le_right _ _)).trans_eq
      (Real.sq_sqrt hη_pos.le)
  have hδ_sq_eps : δ ^ 2 ≤ ε / 2 := hδ_sq_le.trans (min_le_left _ _)
  have hδ_sq_gap : δ ^ 2 ≤ ε₀ / 2 := hδ_sq_le.trans (min_le_right _ _)
  obtain ⟨γ_init, hγ_init, -⟩ :=
    exists_isApproxMinOn (nonempty_minimaxPathSpace K₀ g₀) hbdd (sq_pos_of_pos hδ_pos)
  obtain ⟨γ₀, hγ₀_mem, hγ₀_le, -, hγ₀_ek⟩ :=
    hγ_init.exists_ekeland (isClosed_minimaxPathSpace K₀ g₀)
      ((continuous_pathSupremum hφ.continuous).lowerSemicontinuous.lowerSemicontinuousOn _)
      hbdd (sq_pos_of_pos hδ_pos) hδ_pos
  have hslope_eq : δ ^ 2 / δ = δ := by rw [sq, mul_div_cancel_right₀ δ hδ_pos.ne']
  rw [hslope_eq] at hγ₀_le
  have hc_le_γ₀ : c ≤ pathSupremum φ γ₀ := minimaxValue_le_pathSupremum hbdd hγ₀_mem
  have hγ₀_upper : pathSupremum φ γ₀ ≤ c + δ ^ 2 := by
    have hinit : pathSupremum φ γ_init ≤ c + δ ^ 2 := hγ_init.le_sInf_add
    linarith [mul_nonneg hδ_pos.le (dist_nonneg (x := γ₀) (y := γ_init))]
  let A : Set K := {u : K | pathSupremum φ γ₀ - δ ^ 2 ≤ φ (γ₀ u)}
  have hA_closed : IsClosed A := isClosed_le continuous_const (hφ.continuous.comp γ₀.continuous)
  have hA_disj : Disjoint A K₀ := by
    rw [disjoint_left]; intro u huA huK₀
    have h1 : pathSupremum φ γ₀ - δ ^ 2 ≤ φ (γ₀ u) := huA
    have h2 : φ (γ₀ u) = φ (g₀ u) := by rw [mem_minimaxPathSpace_iff.mp hγ₀_mem u huK₀]
    linarith [hgap u huK₀]
  have hA_grad (u : K) (hu : u ∈ A) : (3 / 2) * δ < ‖fderiv ℝ φ (γ₀ u)‖ := by
    have hlow : pathSupremum φ γ₀ - δ ^ 2 ≤ φ (γ₀ u) := hu
    have hhigh : φ (γ₀ u) ≤ pathSupremum φ γ₀ := le_pathSupremum hφ.continuous γ₀ u
    linarith [hno (γ₀ u) (abs_le.mpr ⟨by linarith, by linarith⟩)]
  have hG_cont : Continuous (fun u : K ↦ fderiv ℝ φ (γ₀ u)) :=
    (hφ.continuous_fderiv one_ne_zero).comp γ₀.continuous
  obtain ⟨W, hW_K₀, hW_norm, hW_desc, hW_steep⟩ :=
    exists_tent_pseudogradient hK₀ hA_closed.isCompact hA_disj hG_cont (by positivity) hA_grad
  obtain ⟨t, ht_pos, ht_deform⟩ :=
    exists_pathSupremum_add_smul_le hφ hδ_pos hW_desc fun w hw ↦ by linarith [hW_steep w hw]
  have hγ₁_mem : γ₀ + t • W ∈ minimaxPathSpace K₀ g₀ :=
    add_smul_mem_minimaxPathSpace hγ₀_mem hW_K₀ t
  have hdist_le : dist (γ₀ + t • W) γ₀ ≤ t := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos]
    exact mul_le_of_le_one_right ht_pos.le ((ContinuousMap.norm_le W zero_le_one).mpr hW_norm)
  have hek_le : pathSupremum φ γ₀ ≤ pathSupremum φ (γ₀ + t • W) + δ * dist (γ₀ + t • W) γ₀ := by
    rcases eq_or_ne (γ₀ + t • W) γ₀ with heq | hne
    · rw [heq]; simp
    · have hlt := hγ₀_ek (γ₀ + t • W) hγ₁_mem hne; rw [hslope_eq] at hlt; exact hlt.le
  linarith [mul_le_mul_of_nonneg_left hdist_le hδ_pos.le, mul_pos hδ_pos ht_pos]

/-- **General Ekeland path-space minimax theorem (Palais--Smale sequence existence).** Under the
hypotheses of `TauCeti.exists_approx_critical_point_minimaxValue`, `φ` admits a Palais--Smale
sequence at the minimax level `minimaxValue φ K₀ g₀`. -/
theorem exists_isPalaisSmaleSeqAt_minimaxValue {K₀ : Set K} (hK₀ : IsClosed K₀) {g₀ : C(K, E)}
    {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hbdd : BddBelow (pathSupremum φ '' minimaxPathSpace K₀ g₀))
    (hboundary : ∀ u ∈ K₀, φ (g₀ u) < minimaxValue φ K₀ g₀) :
    ∃ u : ℕ → E, IsPalaisSmaleSeqAt φ (minimaxValue φ K₀ g₀) u := by
  let c : ℝ := minimaxValue φ K₀ g₀
  choose u hu_val hu_df using fun n : ℕ ↦ exists_approx_critical_point_minimaxValue hK₀ hφ hbdd
    hboundary (ε := ((n : ℝ) + 1)⁻¹) (inv_pos.mpr (by positivity))
  have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    simpa only [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat :
      Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0))
  have hval_lim : Tendsto (φ ∘ u) atTop (𝓝 c) := tendsto_iff_dist_tendsto_zero.mpr <|
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hinv (fun _ ↦ dist_nonneg)
      (fun n ↦ by simpa only [Function.comp_def, Real.dist_eq] using hu_val n)
  have hdf_lim : Tendsto (fun n ↦ ‖fderiv ℝ φ (u n)‖) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hinv
      (fun _ ↦ norm_nonneg _) hu_df
  exact ⟨u, isPalaisSmaleSeqAt_iff.mpr ⟨hval_lim, hdf_lim⟩⟩
end EkelandMinimax
end PathSpaceMinimax

/-! ### Ambrosetti--Rabinowitz Mountain Pass theorem and Nehari manifold -/

section MountainPassPaths
/-- The two-point *Mountain Pass boundary* `{0, 1}` inside `Set.Icc (0 : ℝ) 1`. -/
def mountainPassBoundary : Set (Icc (0 : ℝ) 1) := {t : Icc (0 : ℝ) 1 | (t : ℝ) = 0 ∨ (t : ℝ) = 1}

/-- Definitional equality for `TauCeti.mountainPassBoundary`. -/
theorem mountainPassBoundary_def :
    mountainPassBoundary = {t : Icc (0 : ℝ) 1 | (t : ℝ) = 0 ∨ (t : ℝ) = 1} := rfl

/-- Membership characterization for `TauCeti.mountainPassBoundary`. -/
@[simp, grind =] theorem mem_mountainPassBoundary_iff {t : Icc (0 : ℝ) 1} :
    t ∈ mountainPassBoundary ↔ (t : ℝ) = 0 ∨ (t : ℝ) = 1 := Iff.rfl

/-- The two-point Mountain Pass boundary `TauCeti.mountainPassBoundary` is closed in `[0, 1]`. -/
theorem isClosed_mountainPassBoundary : IsClosed mountainPassBoundary :=
  (isClosed_eq continuous_subtypeVal continuous_const).union
    (isClosed_eq continuous_subtypeVal continuous_const)

variable {E : Type*} [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E] [ContinuousSMul ℝ E]
/-- The *straight-line path* `t ↦ (t : ℝ) • e` in `C(Set.Icc (0 : ℝ) 1, E)` joining `0` to `e`. -/
def straightLinePath (e : E) : C(Icc (0 : ℝ) 1, E) :=
  ⟨fun t ↦ (t : ℝ) • e, continuous_subtypeVal.smul continuous_const⟩

/-- Definitional equality for the underlying function of `TauCeti.straightLinePath`. -/
theorem straightLinePath_def (e : E) :
    (straightLinePath e : Icc (0 : ℝ) 1 → E) = fun t : Icc (0 : ℝ) 1 ↦ (t : ℝ) • e := rfl

/-- Pointwise evaluation of `TauCeti.straightLinePath`. -/
@[simp, grind =] theorem straightLinePath_apply (e : E) (t : Icc (0 : ℝ) 1) :
    straightLinePath e t = (t : ℝ) • e := rfl

/-- The *admissible Mountain Pass path space* joining `0` at `t = 0` to `e` at `t = 1`. -/
def originMountainPassPaths (e : E) : Set C(Icc (0 : ℝ) 1, E) :=
  minimaxPathSpace mountainPassBoundary (straightLinePath e)

/-- Definitional equality for `TauCeti.originMountainPassPaths`. -/
theorem originMountainPassPaths_def (e : E) :
    originMountainPassPaths e = minimaxPathSpace mountainPassBoundary (straightLinePath e) := rfl

/-- Membership characterization for `TauCeti.originMountainPassPaths e` by endpoint values at `0`
and `1`. -/
@[simp, grind =] theorem mem_originMountainPassPaths_iff {e : E} {γ : C(Icc (0 : ℝ) 1, E)} :
    γ ∈ originMountainPassPaths e ↔
      γ ⟨0, left_mem_Icc.mpr zero_le_one⟩ = 0 ∧ γ ⟨1, right_mem_Icc.mpr zero_le_one⟩ = e := by
  rw [originMountainPassPaths_def, mem_minimaxPathSpace_iff]
  refine ⟨fun h ↦ ⟨by simpa using h ⟨0, left_mem_Icc.mpr zero_le_one⟩ (Or.inl rfl),
    by simpa using h ⟨1, right_mem_Icc.mpr zero_le_one⟩ (Or.inr rfl)⟩, fun ⟨h0, h1⟩ t ht ↦ ?_⟩
  rcases ht with ht0 | ht1
  · have hteq : t = ⟨0, left_mem_Icc.mpr zero_le_one⟩ := Subtype.ext ht0; rw [hteq]; simpa using h0
  · have hteq : t = ⟨1, right_mem_Icc.mpr zero_le_one⟩ := Subtype.ext ht1; rw [hteq]; simpa using h1

/-- The straight-line path `TauCeti.straightLinePath e` belongs to
`TauCeti.originMountainPassPaths e`. -/
theorem straightLinePath_mem_mountainPassPaths (e : E) :
    straightLinePath e ∈ originMountainPassPaths e :=
  self_mem_minimaxPathSpace mountainPassBoundary (straightLinePath e)

/-- The set `TauCeti.originMountainPassPaths e` of Mountain Pass paths is always nonempty. -/
theorem nonempty_mountainPassPaths (e : E) : (originMountainPassPaths e).Nonempty :=
  nonempty_minimaxPathSpace mountainPassBoundary (straightLinePath e)

/-- The *Ambrosetti--Rabinowitz Mountain Pass minimax level*
`inf_{γ ∈ TauCeti.originMountainPassPaths e} sup_{t ∈ [0, 1]} φ(γ(t))`. -/
noncomputable def originMountainPassLevel (φ : E → ℝ) (e : E) : ℝ :=
  minimaxValue φ mountainPassBoundary (straightLinePath e)

/-- Definitional equality for `TauCeti.originMountainPassLevel`. -/
theorem originMountainPassLevel_def (φ : E → ℝ) (e : E) :
    originMountainPassLevel φ e = minimaxValue φ mountainPassBoundary (straightLinePath e) := rfl

/-- The Mountain Pass minimax level of a constant functional equals that constant. -/
@[simp] theorem mountainPassLevel_const (c : ℝ) (e : E) :
    originMountainPassLevel (fun _ : E ↦ c) e = c := by
  have : Nonempty (Icc (0 : ℝ) 1) := ⟨⟨0, left_mem_Icc.mpr zero_le_one⟩⟩
  have hconst (γ : C(Icc (0 : ℝ) 1, E)) : pathSupremum (fun _ : E ↦ c) γ = c := by
    have hrng : range ((fun _ : E ↦ c) ∘ γ) = {c} := by ext z; simp [Function.comp_def]
    rw [pathSupremum_def, hrng, csSup_singleton]
  have himg : pathSupremum (fun _ : E ↦ c) '' originMountainPassPaths e = {c} := by
    ext y; simp only [mem_image, hconst, mem_singleton_iff]
    exact ⟨fun ⟨_, _, hy⟩ ↦ hy.symm,
      fun hy ↦ ⟨straightLinePath e, straightLinePath_mem_mountainPassPaths e, hy.symm⟩⟩
  rw [originMountainPassLevel_def, minimaxValue_def, ← originMountainPassPaths_def, himg,
    csInf_singleton]

/-- For continuous `φ : E → ℝ`, `pathSupremum φ '' TauCeti.originMountainPassPaths e` is bounded
below. -/
theorem bddBelow_pathSupremum_mountainPassPaths {φ : E → ℝ} (hφ : Continuous φ) (e : E) :
    BddBelow (pathSupremum φ '' originMountainPassPaths e) := by
  refine ⟨max (φ 0) (φ e), ?_⟩; rintro _ ⟨γ, hγ, rfl⟩
  obtain ⟨h0, h1⟩ := mem_originMountainPassPaths_iff.mp hγ
  exact max_le (h0 ▸ le_pathSupremum hφ γ ⟨0, left_mem_Icc.mpr zero_le_one⟩)
    (h1 ▸ le_pathSupremum hφ γ ⟨1, right_mem_Icc.mpr zero_le_one⟩)

/-- For continuous `φ` and `γ ∈ TauCeti.originMountainPassPaths e`,
`TauCeti.originMountainPassLevel φ e ≤ pathSupremum φ γ`. -/
theorem mountainPassLevel_le_pathSupremum {φ : E → ℝ} (hφ : Continuous φ) {e : E}
    {γ : C(Icc (0 : ℝ) 1, E)} (hγ : γ ∈ originMountainPassPaths e) :
    originMountainPassLevel φ e ≤ pathSupremum φ γ :=
  minimaxValue_le_pathSupremum (bddBelow_pathSupremum_mountainPassPaths hφ e) hγ
end MountainPassPaths

section MountainPassGeometry
/-- A functional `φ : E → ℝ` and endpoint `e : E` satisfy *Ambrosetti--Rabinowitz Mountain Pass
geometry* with sphere radius `ρ > 0` and barrier height `α > 0` if `ρ < ‖e‖`, `φ 0 ≤ 0`,
`φ e ≤ 0`, and `α ≤ φ u` for every `u` on the sphere `‖u‖ = ρ`. -/
def HasMountainPassGeometry {E : Type*} [SeminormedAddCommGroup E] (φ : E → ℝ) (e : E)
    (ρ α : ℝ) : Prop :=
  0 < ρ ∧ 0 < α ∧ ρ < ‖e‖ ∧ φ 0 ≤ 0 ∧ φ e ≤ 0 ∧ ∀ u : E, ‖u‖ = ρ → α ≤ φ u

/-- Characterization of `TauCeti.HasMountainPassGeometry` by its sphere barrier and endpoint
inequalities. -/
@[simp, grind =] theorem hasMountainPassGeometry_iff {E : Type*} [SeminormedAddCommGroup E]
    {φ : E → ℝ} {e : E} {ρ α : ℝ} : HasMountainPassGeometry φ e ρ α ↔
      0 < ρ ∧ 0 < α ∧ ρ < ‖e‖ ∧ φ 0 ≤ 0 ∧ φ e ≤ 0 ∧ ∀ u : E, ‖u‖ = ρ → α ≤ φ u := Iff.rfl

section Seminormed
variable {E : Type*} [SeminormedAddCommGroup E]
private lemma HasMountainPassGeometry.rho_pos {φ : E → ℝ} {e : E} {ρ α : ℝ}
    (h : HasMountainPassGeometry φ e ρ α) : 0 < ρ := h.1

private lemma HasMountainPassGeometry.alpha_pos {φ : E → ℝ} {e : E} {ρ α : ℝ}
    (h : HasMountainPassGeometry φ e ρ α) : 0 < α := h.2.1

private lemma HasMountainPassGeometry.rho_lt_norm {φ : E → ℝ} {e : E} {ρ α : ℝ}
    (h : HasMountainPassGeometry φ e ρ α) : ρ < ‖e‖ := h.2.2.1

private lemma HasMountainPassGeometry.map_zero_le {φ : E → ℝ} {e : E} {ρ α : ℝ}
    (h : HasMountainPassGeometry φ e ρ α) : φ 0 ≤ 0 := h.2.2.2.1

private lemma HasMountainPassGeometry.map_endpoint_le {φ : E → ℝ} {e : E} {ρ α : ℝ}
    (h : HasMountainPassGeometry φ e ρ α) : φ e ≤ 0 := h.2.2.2.2.1

private lemma HasMountainPassGeometry.le_of_norm_eq {φ : E → ℝ} {e : E} {ρ α : ℝ}
    (h : HasMountainPassGeometry φ e ρ α) {u : E} (hu : ‖u‖ = ρ) : α ≤ φ u := h.2.2.2.2.2 u hu

variable [NormedSpace ℝ E]
/-- **Separating-sphere intersection lemma.** Every Mountain Pass path
`γ ∈ TauCeti.originMountainPassPaths e` intersects every intermediate sphere of radius
`ρ ∈ [0, ‖e‖]`. -/
theorem exists_norm_eq_of_mem_mountainPassPaths {e : E} {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρe : ρ ≤ ‖e‖)
    {γ : C(Icc (0 : ℝ) 1, E)} (hγ : γ ∈ originMountainPassPaths e) :
    ∃ t : Icc (0 : ℝ) 1, ‖γ t‖ = ρ := by
  obtain ⟨h0, h1⟩ := mem_originMountainPassPaths_iff.mp hγ
  let g : ℝ → ℝ := fun s ↦ ‖γ (projIcc 0 1 zero_le_one s)‖
  have hg_cont : Continuous g := (γ.continuous.comp continuous_projIcc).norm
  have hg0 : g 0 = 0 := by change ‖γ (projIcc 0 1 zero_le_one 0)‖ = 0; rw [projIcc_left, h0]; simp
  have hg1 : g 1 = ‖e‖ := by change ‖γ (projIcc 0 1 zero_le_one 1)‖ = ‖e‖; rw [projIcc_right, h1]
  have hmem : ρ ∈ Icc (g 0) (g 1) := by rw [hg0, hg1]; exact ⟨hρ₀, hρe⟩
  obtain ⟨s, hs, hgs⟩ := intermediate_value_Icc zero_le_one hg_cont.continuousOn hmem
  exact ⟨⟨s, hs⟩, by simpa only [g, projIcc_of_mem zero_le_one hs] using hgs⟩

/-- Under `TauCeti.HasMountainPassGeometry`, every `γ ∈ TauCeti.originMountainPassPaths e` has
supremum `≥ α`. -/
theorem HasMountainPassGeometry.le_pathSupremum {φ : E → ℝ} {e : E} {ρ α : ℝ}
    (hmp : HasMountainPassGeometry φ e ρ α) (hφ : Continuous φ) {γ : C(Icc (0 : ℝ) 1, E)}
    (hγ : γ ∈ originMountainPassPaths e) : α ≤ pathSupremum φ γ := by
  obtain ⟨t, ht⟩ := exists_norm_eq_of_mem_mountainPassPaths hmp.rho_pos.le hmp.rho_lt_norm.le hγ
  exact (hmp.le_of_norm_eq ht).trans (TauCeti.le_pathSupremum hφ γ t)

/-- Under `TauCeti.HasMountainPassGeometry` and continuous `φ`, path suprema are bounded below. -/
theorem HasMountainPassGeometry.bddBelow {φ : E → ℝ} {e : E} {ρ α : ℝ}
    (hmp : HasMountainPassGeometry φ e ρ α) (hφ : Continuous φ) :
    BddBelow (pathSupremum φ '' originMountainPassPaths e) :=
  ⟨α, by rintro _ ⟨γ, hγ, rfl⟩; exact hmp.le_pathSupremum hφ hγ⟩

/-- Under `TauCeti.HasMountainPassGeometry` and continuity of `φ`,
`α ≤ TauCeti.originMountainPassLevel φ e`. -/
theorem HasMountainPassGeometry.le_mountainPassLevel {φ : E → ℝ} {e : E} {ρ α : ℝ}
    (hmp : HasMountainPassGeometry φ e ρ α) (hφ : Continuous φ) : α ≤ originMountainPassLevel φ e :=
  le_minimaxValue fun _ hγ ↦ hmp.le_pathSupremum hφ hγ

/-- Under `TauCeti.HasMountainPassGeometry` and continuity of `φ`,
`0 < TauCeti.originMountainPassLevel φ e`. -/
theorem HasMountainPassGeometry.mountainPassLevel_pos {φ : E → ℝ} {e : E} {ρ α : ℝ}
    (hmp : HasMountainPassGeometry φ e ρ α) (hφ : Continuous φ) : 0 < originMountainPassLevel φ e :=
  hmp.alpha_pos.trans_le (hmp.le_mountainPassLevel hφ)

private lemma HasMountainPassGeometry.boundary_lt_mountainPassLevel {φ : E → ℝ} {e : E} {ρ α : ℝ}
    (hmp : HasMountainPassGeometry φ e ρ α) (hφ : Continuous φ) :
    ∀ t ∈ mountainPassBoundary, φ (straightLinePath e t) < originMountainPassLevel φ e := by
  have hpos := hmp.mountainPassLevel_pos hφ
  intro t ht; rcases mem_mountainPassBoundary_iff.mp ht with ht0 | ht1
  · rw [straightLinePath_apply, ht0, zero_smul]; exact hmp.map_zero_le.trans_lt hpos
  · rw [straightLinePath_apply, ht1, one_smul]; exact hmp.map_endpoint_le.trans_lt hpos
end Seminormed

section Banach
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- The *Nehari manifold* `{u : E | u ≠ 0 ∧ fderiv ℝ φ u u = 0}` for `φ : E → ℝ`. -/
def nehariManifold (φ : E → ℝ) : Set E := {u : E | u ≠ 0 ∧ fderiv ℝ φ u u = 0}

/-- Definitional equality for `TauCeti.nehariManifold`. -/
theorem nehariManifold_def (φ : E → ℝ) :
    nehariManifold φ = {u : E | u ≠ 0 ∧ fderiv ℝ φ u u = 0} := rfl

/-- Membership characterization for `TauCeti.nehariManifold φ`. -/
@[simp, grind =] theorem mem_nehariManifold_iff {φ : E → ℝ} {u : E} :
    u ∈ nehariManifold φ ↔ u ≠ 0 ∧ fderiv ℝ φ u u = 0 := Iff.rfl

/-- The origin never belongs to `TauCeti.nehariManifold φ`. -/
theorem zero_notMem_nehariManifold (φ : E → ℝ) : (0 : E) ∉ nehariManifold φ := by simp

/-- Every nonzero critical point of `φ` lies on `TauCeti.nehariManifold φ`. -/
theorem mem_nehariManifold_of_fderiv_eq_zero {φ : E → ℝ} {u : E} (hu : u ≠ 0)
    (hcrit : fderiv ℝ φ u = 0) : u ∈ nehariManifold φ := by simp [hu, hcrit]

variable [CompleteSpace E]
/-- **Unconditional Ambrosetti--Rabinowitz Mountain Pass theorem (quantitative approximate critical
points).** For $C^1$ `φ : E → ℝ` on a real Banach space `E` with `HasMountainPassGeometry φ e ρ α`
and `ε > 0`, there exists `u : E` with `|φ u - TauCeti.originMountainPassLevel φ e| ≤ ε` and
`‖fderiv ℝ φ u‖ ≤ ε`. -/
theorem HasMountainPassGeometry.exists_approx_critical_point {φ : E → ℝ} {e : E} {ρ α : ℝ}
    (hmp : HasMountainPassGeometry φ e ρ α) (hφ : ContDiff ℝ 1 φ) {ε : ℝ} (hε : 0 < ε) :
    ∃ u : E, |φ u - originMountainPassLevel φ e| ≤ ε ∧ ‖fderiv ℝ φ u‖ ≤ ε := by
  have : Nonempty (Icc (0 : ℝ) 1) := ⟨⟨0, left_mem_Icc.mpr zero_le_one⟩⟩
  exact exists_approx_critical_point_minimaxValue isClosed_mountainPassBoundary hφ
    (hmp.bddBelow hφ.continuous) (hmp.boundary_lt_mountainPassLevel hφ.continuous) hε

/-- **Unconditional Ambrosetti--Rabinowitz Mountain Pass theorem (Palais--Smale sequence).** Every
$C^1$ `φ : E → ℝ` on a real Banach space `E` with `HasMountainPassGeometry φ e ρ α` admits a
Palais--Smale sequence at `TauCeti.originMountainPassLevel φ e`. -/
theorem HasMountainPassGeometry.exists_isPalaisSmaleSeqAt {φ : E → ℝ} {e : E} {ρ α : ℝ}
    (hmp : HasMountainPassGeometry φ e ρ α) (hφ : ContDiff ℝ 1 φ) :
    ∃ u : ℕ → E, IsPalaisSmaleSeqAt φ (originMountainPassLevel φ e) u := by
  have : Nonempty (Icc (0 : ℝ) 1) := ⟨⟨0, left_mem_Icc.mpr zero_le_one⟩⟩
  exact exists_isPalaisSmaleSeqAt_minimaxValue isClosed_mountainPassBoundary hφ
    (hmp.bddBelow hφ.continuous) (hmp.boundary_lt_mountainPassLevel hφ.continuous)

/-- **Unconditional Ambrosetti--Rabinowitz Mountain Pass theorem (critical-point attainment).** Let
`φ : E → ℝ` be $C^1$ on a real Banach space `E` with `HasMountainPassGeometry φ e ρ α` and
`IsPalaisSmaleAt φ (TauCeti.originMountainPassLevel φ e)`. Then there exists `u : E` distinct from
`0` and `e` attaining `φ u = TauCeti.originMountainPassLevel φ e` with `fderiv ℝ φ u = 0`. -/
theorem HasMountainPassGeometry.exists_critical_point {φ : E → ℝ} {e : E} {ρ α : ℝ}
    (hmp : HasMountainPassGeometry φ e ρ α) (hφ : ContDiff ℝ 1 φ)
    (hps : IsPalaisSmaleAt φ (originMountainPassLevel φ e)) :
    ∃ u : E, u ≠ 0 ∧ u ≠ e ∧ φ u = originMountainPassLevel φ e ∧ fderiv ℝ φ u = 0 := by
  obtain ⟨u_seq, hu_ps⟩ := hmp.exists_isPalaisSmaleSeqAt hφ
  obtain ⟨u, σ, hσ, hlim⟩ := isPalaisSmaleAt_iff.mp hps u_seq hu_ps
  have hsub := hu_ps.comp_strictMono hσ
  have hφu : φ u = originMountainPassLevel φ e :=
    tendsto_nhds_unique ((hφ.continuous.tendsto u).comp hlim) hsub.tendsto_apply
  have hdf_zero : ‖fderiv ℝ φ u‖ = 0 := tendsto_nhds_unique
    (((hφ.continuous_fderiv one_ne_zero).norm.tendsto u).comp hlim) hsub.tendsto_norm_fderiv
  have hc_pos : 0 < φ u := hφu.symm ▸ hmp.mountainPassLevel_pos hφ.continuous
  refine ⟨u, fun h0 ↦ by linarith [h0 ▸ hc_pos, hmp.map_zero_le],
    fun he ↦ by linarith [he ▸ hc_pos, hmp.map_endpoint_le], hφu, norm_eq_zero.mp hdf_zero⟩

/-- Global `TauCeti.IsPalaisSmale` form of `HasMountainPassGeometry.exists_critical_point`. -/
theorem HasMountainPassGeometry.exists_critical_point_of_isPalaisSmale {φ : E → ℝ} {e : E}
    {ρ α : ℝ} (hmp : HasMountainPassGeometry φ e ρ α) (hφ : ContDiff ℝ 1 φ)
    (hps : IsPalaisSmale φ) :
    ∃ u : E, u ≠ 0 ∧ u ≠ e ∧ φ u = originMountainPassLevel φ e ∧ fderiv ℝ φ u = 0 :=
  hmp.exists_critical_point hφ (hps.isPalaisSmaleAt (originMountainPassLevel φ e))

/-- **Mountain Pass critical point on the Nehari manifold.** Under the hypotheses of
`TauCeti.HasMountainPassGeometry.exists_critical_point`, there exists `u ∈ nehariManifold φ`
distinct from `e` satisfying `φ u = TauCeti.originMountainPassLevel φ e` and
`fderiv ℝ φ u = 0`. -/
theorem HasMountainPassGeometry.exists_mem_nehariManifold_and_fderiv_eq_zero {φ : E → ℝ} {e : E}
    {ρ α : ℝ} (hmp : HasMountainPassGeometry φ e ρ α) (hφ : ContDiff ℝ 1 φ)
    (hps : IsPalaisSmaleAt φ (originMountainPassLevel φ e)) :
    ∃ u ∈ nehariManifold φ, u ≠ e ∧ φ u = originMountainPassLevel φ e ∧ fderiv ℝ φ u = 0 := by
  obtain ⟨u, hne0, hnee, hφu, hcrit⟩ := hmp.exists_critical_point hφ hps
  exact ⟨u, mem_nehariManifold_of_fderiv_eq_zero hne0 hcrit, hnee, hφu, hcrit⟩
end Banach
end MountainPassGeometry

/-! ### Ambrosetti--Rabinowitz superquadratic condition and Palais--Smale norm boundedness -/

section AmbrosettiRabinowitz
/-- A nonlinear potential `F : E → ℝ` on a real seminormed space satisfies the
*Ambrosetti--Rabinowitz superquadratic condition* $(\mathrm{AR})_\mu$ outside radius `R` if
`2 < μ`, `0 ≤ R`, and `0 ≤ F u ∧ μ * F u ≤ fderiv ℝ F u u` whenever `R ≤ ‖u‖`. -/
def HasAmbrosettiRabinowitz {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → ℝ) (μ R : ℝ) : Prop :=
  2 < μ ∧ 0 ≤ R ∧ ∀ u : E, R ≤ ‖u‖ → 0 ≤ F u ∧ μ * F u ≤ fderiv ℝ F u u

/-- Characterization of `TauCeti.HasAmbrosettiRabinowitz` by its superquadratic growth and radial
derivative lower bound outside radius `R`. -/
@[simp, grind =] theorem hasAmbrosettiRabinowitz_iff {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {F : E → ℝ} {μ R : ℝ} : HasAmbrosettiRabinowitz F μ R ↔
      2 < μ ∧ 0 ≤ R ∧ ∀ u : E, R ≤ ‖u‖ → 0 ≤ F u ∧ μ * F u ≤ fderiv ℝ F u u := Iff.rfl

section Normed
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- **Euler homogeneity of the half squared norm.** Whenever `v ↦ ‖v‖ ^ 2` is Fréchet
differentiable at `u`, `fderiv ℝ (fun v ↦ (1 / 2) * ‖v‖ ^ 2) u u = ‖u‖ ^ 2`. -/
theorem fderiv_half_norm_sq_apply_self {u : E}
    (hd : DifferentiableAt ℝ (fun v : E ↦ ‖v‖ ^ 2) u) :
    fderiv ℝ (fun v : E ↦ (1 / 2) * ‖v‖ ^ 2) u u = ‖u‖ ^ 2 := by
  have hq : DifferentiableAt ℝ (fun v : E ↦ (1 / 2) * ‖v‖ ^ 2) u := hd.const_mul (1 / 2)
  have hray : HasDerivAt (fun t : ℝ ↦ t • u) u 1 := by
    simpa only [one_smul] using (hasDerivAt_id' (1 : ℝ)).smul_const u
  have hq_at : HasFDerivAt (fun v : E ↦ (1 / 2) * ‖v‖ ^ 2)
      (fderiv ℝ (fun v : E ↦ (1 / 2) * ‖v‖ ^ 2) u) ((1 : ℝ) • u) := by
    simpa only [one_smul] using hq.hasFDerivAt
  have hcomp := hq_at.comp_hasDerivAt 1 hray
  have heq : ((fun v : E ↦ (1 / 2) * ‖v‖ ^ 2) ∘ fun t : ℝ ↦ t • u) =
      fun t : ℝ ↦ (1 / 2) * (t ^ 2 * ‖u‖ ^ 2) := by ext t; simp [norm_smul, mul_pow]
  rw [heq] at hcomp
  have hpoly : HasDerivAt (fun t : ℝ ↦ (1 / 2) * (t ^ 2 * ‖u‖ ^ 2)) (‖u‖ ^ 2) 1 := by
    have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * 1) 1 := by simpa using hasDerivAt_pow 2 (1 : ℝ)
    convert (hsq.mul_const (‖u‖ ^ 2)).const_mul (1 / 2) using 1; ring
  exact hcomp.unique hpoly

/-- **Coercive energy-derivative inequality under $(\mathrm{AR})_\mu$ (smooth-norm Banach space).**
For `φ v = (1 / 2) * ‖v‖ ^ 2 - F v`, if `HasAmbrosettiRabinowitz F μ R` holds, `R ≤ ‖u‖`, and
`v ↦ ‖v‖ ^ 2` is differentiable at `u`, then
`(1 / 2 - 1 / μ) * ‖u‖ ^ 2 ≤ φ u - (1 / μ) * fderiv ℝ φ u u`. -/
theorem HasAmbrosettiRabinowitz.coercive_le_of_differentiableAt_norm_sq {F : E → ℝ} {μ R : ℝ}
    (har : HasAmbrosettiRabinowitz F μ R) {u : E}
    (hd : DifferentiableAt ℝ (fun v : E ↦ ‖v‖ ^ 2) u) (hu : R ≤ ‖u‖) :
    (1 / 2 - 1 / μ) * ‖u‖ ^ 2 ≤ ((1 / 2) * ‖u‖ ^ 2 - F u) -
      (1 / μ) * fderiv ℝ (fun v ↦ (1 / 2) * ‖v‖ ^ 2 - F v) u u := by
  let φ : E → ℝ := fun v ↦ (1 / 2) * ‖v‖ ^ 2 - F v
  change (1 / 2 - 1 / μ) * ‖u‖ ^ 2 ≤ φ u - (1 / μ) * fderiv ℝ φ u u
  obtain ⟨hμ, -, hcond⟩ := hasAmbrosettiRabinowitz_iff.mp har
  obtain ⟨hF_nn, hF_ar⟩ := hcond u hu
  have hμ_pos : 0 < μ := by linarith
  have hq : DifferentiableAt ℝ (fun v : E ↦ (1 / 2) * ‖v‖ ^ 2) u := hd.const_mul (1 / 2)
  by_cases hFu : DifferentiableAt ℝ F u
  · have hfd : fderiv ℝ φ u = fderiv ℝ (fun v ↦ (1 / 2) * ‖v‖ ^ 2) u - fderiv ℝ F u :=
      (hq.hasFDerivAt.sub hFu.hasFDerivAt).fderiv
    have happly : fderiv ℝ φ u u = ‖u‖ ^ 2 - fderiv ℝ F u u := by
      rw [hfd, sub_apply, fderiv_half_norm_sq_apply_self hd]
    have hF_div : F u ≤ (1 / μ) * fderiv ℝ F u u := by
      rw [one_div_mul_eq_div, le_div_iff₀' hμ_pos]; exact hF_ar
    dsimp only [φ]; rw [happly]; linarith
  · have hφ_not : ¬ DifferentiableAt ℝ φ u := fun hφu ↦ hFu <| by
      have heq : F = fun v ↦ (1 / 2) * ‖v‖ ^ 2 - φ v := by ext v; simp [φ]
      rw [heq]; exact hq.sub hφu
    have hfF : fderiv ℝ F u = 0 := fderiv_zero_of_not_differentiableAt hFu
    have hfφ : fderiv ℝ φ u = 0 := fderiv_zero_of_not_differentiableAt hφ_not
    have hF_ar0 : μ * F u ≤ 0 := by simpa only [hfF, zero_apply] using hF_ar
    have hF_zero : F u = 0 := le_antisymm (nonpos_of_mul_nonpos_right hF_ar0 hμ_pos) hF_nn
    dsimp only [φ]; rw [hF_zero, hfφ, zero_apply, mul_zero, sub_zero, sub_zero]
    linarith [show 0 ≤ (1 / μ) * ‖u‖ ^ 2 by positivity]

/-- **Palais--Smale norm boundedness under $(\mathrm{AR})_\mu$ (smooth-norm Banach space).** When
`v ↦ ‖v‖ ^ 2` is everywhere Fréchet differentiable and `HasAmbrosettiRabinowitz F μ R` holds,
every Palais--Smale sequence for `φ v = (1 / 2) * ‖v‖ ^ 2 - F v` has bounded range in `E`. -/
theorem HasAmbrosettiRabinowitz.isBounded_range_of_isPalaisSmaleSeqAt_of_differentiable_norm_sq
    {F : E → ℝ} {μ R c : ℝ} {u : ℕ → E} (har : HasAmbrosettiRabinowitz F μ R)
    (hd : Differentiable ℝ (fun v : E ↦ ‖v‖ ^ 2))
    (hps : IsPalaisSmaleSeqAt (fun v ↦ (1 / 2) * ‖v‖ ^ 2 - F v) c u) :
    Bornology.IsBounded (range u) := by
  let φ : E → ℝ := fun v ↦ (1 / 2) * ‖v‖ ^ 2 - F v
  obtain ⟨hμ, -, -⟩ := hasAmbrosettiRabinowitz_iff.mp har
  have hμ_pos : 0 < μ := by linarith
  let κ : ℝ := 1 / 2 - 1 / μ
  have hκ_pos : 0 < κ := by
    dsimp only [κ]; rw [sub_pos, one_div_lt_one_div hμ_pos zero_lt_two]; exact hμ
  have hinv_le_one : 1 / μ ≤ 1 := by rw [div_le_one hμ_pos]; linarith
  let M : ℝ := |c| + 1
  have hM_pos : 0 < M := by positivity
  have hev_val : ∀ᶠ n in atTop, φ (u n) < M :=
    hps.tendsto_apply.eventually (gt_mem_nhds (by dsimp only [M]; linarith [le_abs_self c]))
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (hev_val.and (hps.tendsto_norm_fderiv.eventually (gt_mem_nhds zero_lt_one)))
  let B₁ : ℝ := max R (max 1 ((M + 1) / κ))
  have htail (n : ℕ) (hn : N ≤ n) : ‖u n‖ ≤ B₁ := by
    by_contra! hgt
    have hR_lt : R < ‖u n‖ := (le_max_left R _).trans_lt hgt
    have h1_lt : 1 < ‖u n‖ := ((le_max_left 1 _).trans (le_max_right R _)).trans_lt hgt
    have hM1 : M + 1 < κ * ‖u n‖ := (div_lt_iff₀' hκ_pos).mp
      (((le_max_right 1 _).trans (le_max_right R _)).trans_lt hgt)
    have hcoerc : κ * ‖u n‖ ^ 2 ≤ φ (u n) - (1 / μ) * fderiv ℝ φ (u n) (u n) :=
      har.coercive_le_of_differentiableAt_norm_sq (hd (u n)) hR_lt.le
    obtain ⟨hφ_lt, hdf_lt⟩ := hN n hn
    have hdf_bound : -(fderiv ℝ φ (u n) (u n)) ≤ ‖u n‖ :=
      ((neg_le_abs _).trans_eq (Real.norm_eq_abs _).symm).trans <|
        ((fderiv ℝ φ (u n)).le_opNorm (u n)).trans <|
          (mul_le_mul_of_nonneg_right hdf_lt.le (norm_nonneg _)).trans_eq (one_mul _)
    have hterm : -((1 / μ) * fderiv ℝ φ (u n) (u n)) ≤ ‖u n‖ := by
      rw [show -((1 / μ) * fderiv ℝ φ (u n) (u n)) = (1 / μ) * -(fderiv ℝ φ (u n) (u n)) by ring]
      exact ((mul_le_mul_of_nonneg_left hdf_bound (by positivity)).trans
        (mul_le_mul_of_nonneg_right hinv_le_one (norm_nonneg _))).trans_eq (one_mul _)
    have hlower : M + ‖u n‖ < κ * ‖u n‖ ^ 2 := by
      calc M + ‖u n‖ < (M + 1) * ‖u n‖ := by nlinarith
        _ < (κ * ‖u n‖) * ‖u n‖ := mul_lt_mul_of_pos_right hM1 (by linarith)
        _ = κ * ‖u n‖ ^ 2 := by ring
    linarith
  let B₀ : ℝ := ∑ k ∈ Finset.range N, ‖u k‖
  refine isBounded_iff_forall_norm_le.mpr ⟨max B₀ B₁, ?_⟩; rintro _ ⟨n, rfl⟩
  by_cases hn : N ≤ n
  · exact (htail n hn).trans (le_max_right B₀ B₁)
  · exact (Finset.single_le_sum (fun k _ ↦ norm_nonneg (u k))
      (Finset.mem_range.mpr (not_le.mp hn))).trans (le_max_left B₀ B₁)
end Normed

section InnerProduct
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
/-- **Coercive energy-derivative inequality under $(\mathrm{AR})_\mu$ on inner product spaces.** -/
theorem HasAmbrosettiRabinowitz.coercive_le {F : E → ℝ} {μ R : ℝ}
    (har : HasAmbrosettiRabinowitz F μ R) {u : E} (hu : R ≤ ‖u‖) :
    (1 / 2 - 1 / μ) * ‖u‖ ^ 2 ≤ ((1 / 2) * ‖u‖ ^ 2 - F u) -
      (1 / μ) * fderiv ℝ (fun v ↦ (1 / 2) * ‖v‖ ^ 2 - F v) u u :=
  har.coercive_le_of_differentiableAt_norm_sq (Differentiable.norm_sq ℝ differentiable_id u) hu

/-- **Palais--Smale norm boundedness under $(\mathrm{AR})_\mu$ on real inner product spaces.** -/
theorem HasAmbrosettiRabinowitz.isBounded_range_of_isPalaisSmaleSeqAt {F : E → ℝ} {μ R c : ℝ}
    {u : ℕ → E} (har : HasAmbrosettiRabinowitz F μ R)
    (hps : IsPalaisSmaleSeqAt (fun v ↦ (1 / 2) * ‖v‖ ^ 2 - F v) c u) :
    Bornology.IsBounded (range u) :=
  har.isBounded_range_of_isPalaisSmaleSeqAt_of_differentiable_norm_sq
    (Differentiable.norm_sq ℝ differentiable_id) hps
end InnerProduct
end AmbrosettiRabinowitz

/-! ### Domain-authentic positive and negative witnesses -/

section Witnesses
private lemma hasFDerivAt_quartic_potential {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (u : E) :
    HasFDerivAt (fun v : E ↦ (1 / 4) * ‖v‖ ^ 4) ((‖u‖ ^ 2) • innerSL ℝ u) u := by
  have heq : (fun v : E ↦ (1 / 4) * ‖v‖ ^ 4) =
      (fun s : ℝ ↦ (1 / 4) * s ^ 2) ∘ (fun v : E ↦ ‖v‖ ^ 2) := by ext v; simp; ring
  rw [heq]
  have hg : HasDerivAt (fun s : ℝ ↦ (1 / 4) * s ^ 2) ((1 / 2) * ‖u‖ ^ 2) (‖u‖ ^ 2) := by
    have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * ‖u‖ ^ 2) (‖u‖ ^ 2) := by
      simpa using hasDerivAt_pow 2 (‖u‖ ^ 2)
    convert hsq.const_mul (1 / 4) using 1; ring
  convert hg.comp_hasFDerivAt u (hasStrictFDerivAt_norm_sq u).hasFDerivAt using 1; ext w; simp; ring

private lemma hasFDerivAt_quartic_action {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (u : E) :
    HasFDerivAt (fun v : E ↦ (1 / 2) * ‖v‖ ^ 2 - (1 / 4) * ‖v‖ ^ 4)
      ((1 - ‖u‖ ^ 2) • innerSL ℝ u) u := by
  have hquad : HasFDerivAt (fun v : E ↦ (1 / 2) * ‖v‖ ^ 2) (innerSL ℝ u) u := by
    convert (hasStrictFDerivAt_norm_sq u).hasFDerivAt.const_mul (1 / 2 : ℝ) using 1; ext w; simp
  convert hquad.sub (hasFDerivAt_quartic_potential u) using 1; ext w; simp; ring

/-- On any real inner product space `E`, `u ↦ (1 / 4) * ‖u‖ ^ 4` satisfies $(\mathrm{AR})_4$
globally (`R = 0`). -/
theorem hasAmbrosettiRabinowitz_quartic (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] : HasAmbrosettiRabinowitz (fun u : E ↦ (1 / 4) * ‖u‖ ^ 4) 4 0 := by
  refine ⟨by norm_num, le_rfl, fun u _ ↦ ⟨by positivity, ?_⟩⟩
  rw [(hasFDerivAt_quartic_potential u).fderiv]
  simp only [smul_apply, innerSL_apply_apply, real_inner_self_eq_norm_sq, smul_eq_mul]
  exact le_of_eq (by ring)

/-- On any nontrivial real inner product space `E`, `u ↦ (1 / 2) * ‖u‖ ^ 2` fails
`TauCeti.HasAmbrosettiRabinowitz` for all `μ` and `R`. -/
theorem not_hasAmbrosettiRabinowitz_half_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Nontrivial E] (μ R : ℝ) :
    ¬ HasAmbrosettiRabinowitz (fun u : E ↦ (1 / 2) * ‖u‖ ^ 2) μ R := by
  intro har; obtain ⟨hμ, hR, hcond⟩ := hasAmbrosettiRabinowitz_iff.mp har
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E)
  have hv₀_pos : 0 < ‖v₀‖ := norm_pos_iff.mpr hv₀
  let u : E := ((R + 1) / ‖v₀‖) • v₀
  have hu_norm : ‖u‖ = R + 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos (by linarith) hv₀_pos),
      div_mul_cancel₀ _ hv₀_pos.ne']
  have hle := (hcond u (by linarith)).2
  rw [fderiv_half_norm_sq_apply_self (Differentiable.norm_sq ℝ differentiable_id u), hu_norm] at hle
  nlinarith [sq_pos_of_pos (by linarith : 0 < R + 1)]

/-- On any seminormed space `E`, `u ↦ (1 / 2) * ‖u‖ ^ 2` never satisfies
`TauCeti.HasMountainPassGeometry`. -/
theorem not_hasMountainPassGeometry_half_norm_sq {E : Type*} [SeminormedAddCommGroup E]
    (e : E) (ρ α : ℝ) : ¬ HasMountainPassGeometry (fun u : E ↦ (1 / 2) * ‖u‖ ^ 2) e ρ α := by
  intro hmp; have he_pos : 0 < ‖e‖ := hmp.rho_pos.trans hmp.rho_lt_norm
  linarith [hmp.map_endpoint_le, show 0 < (1 / 2 : ℝ) * ‖e‖ ^ 2 by positivity]

/-- **Positive and negative witnesses on any nontrivial real inner product space.** The superlinear
model `φ u = (1 / 2) * ‖u‖ ^ 2 - (1 / 4) * ‖u‖ ^ 4` and quadratic model `ψ u = (1 / 2) * ‖u‖ ^ 2`
exhibit $C^1$ positive and negative instances of `TauCeti.HasMountainPassGeometry`,
`TauCeti.nehariManifold` (on nonzero vectors), and `TauCeti.HasAmbrosettiRabinowitz`. -/
theorem exists_mountainPass_nehari_ambrosettiRabinowitz_witnesses (E : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Nontrivial E] :
    ∃ (φ ψ F : E → ℝ) (e₁ e₂ : E),
      ContDiff ℝ 1 φ ∧ e₁ ≠ 0 ∧ e₂ ≠ 0 ∧ HasMountainPassGeometry φ e₂ 1 (1 / 4) ∧
        (∀ (e : E) (ρ α : ℝ), ¬ HasMountainPassGeometry ψ e ρ α) ∧
        e₁ ∈ nehariManifold φ ∧ e₂ ∉ nehariManifold φ ∧ HasAmbrosettiRabinowitz F 4 0 ∧
        (∀ μ R : ℝ, ¬ HasAmbrosettiRabinowitz ψ μ R) := by
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E)
  have hv₀_pos : 0 < ‖v₀‖ := norm_pos_iff.mpr hv₀
  let e₁ : E := ‖v₀‖⁻¹ • v₀
  have he₁_norm : ‖e₁‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv₀_pos), inv_mul_cancel₀ hv₀_pos.ne']
  have he₁_ne : e₁ ≠ 0 := fun h0 ↦ by simp [h0] at he₁_norm
  let e₂ : E := (2 : ℝ) • e₁
  have he₂_norm : ‖e₂‖ = 2 := by rw [norm_smul, Real.norm_eq_abs, he₁_norm]; norm_num
  have he₂_ne : e₂ ≠ 0 := fun h0 ↦ by simp [h0] at he₂_norm
  let φ : E → ℝ := fun u ↦ (1 / 2) * ‖u‖ ^ 2 - (1 / 4) * ‖u‖ ^ 4
  have hφ_smooth : ContDiff ℝ 1 φ := by
    have heq : φ = fun u : E ↦ (1 / 2) * ‖u‖ ^ 2 - (1 / 4) * (‖u‖ ^ 2) ^ 2 := by
      ext u; dsimp only [φ]; ring
    rw [heq]; exact (contDiff_const.mul (contDiff_id.norm_sq ℝ)).sub
      (contDiff_const.mul ((contDiff_id.norm_sq ℝ).pow 2))
  have hmp : HasMountainPassGeometry φ e₂ 1 (1 / 4) := by
    refine ⟨one_pos, by norm_num, by rw [he₂_norm]; norm_num, by simp [φ], ?_, fun u hu ↦ ?_⟩
    · dsimp only [φ]; rw [he₂_norm]; norm_num
    · dsimp only [φ]; rw [hu]; norm_num
  have he₁_nehari : e₁ ∈ nehariManifold φ := by
    rw [mem_nehariManifold_iff, (hasFDerivAt_quartic_action e₁).fderiv]
    exact ⟨he₁_ne, by simp [he₁_norm]⟩
  have he₂_not_nehari : e₂ ∉ nehariManifold φ := by
    rw [mem_nehariManifold_iff, (hasFDerivAt_quartic_action e₂).fderiv]; rintro ⟨-, hzero⟩
    simp only [smul_apply, innerSL_apply_apply, real_inner_self_eq_norm_sq, he₂_norm,
      smul_eq_mul] at hzero
    norm_num at hzero
  exact ⟨φ, fun u ↦ (1 / 2) * ‖u‖ ^ 2, fun u ↦ (1 / 4) * ‖u‖ ^ 4, e₁, e₂, hφ_smooth, he₁_ne,
    he₂_ne, hmp, not_hasMountainPassGeometry_half_norm_sq, he₁_nehari, he₂_not_nehari,
    hasAmbrosettiRabinowitz_quartic E, not_hasAmbrosettiRabinowitz_half_norm_sq⟩

/-- Concrete Euclidean specialization of
`TauCeti.exists_mountainPass_nehari_ambrosettiRabinowitz_witnesses` on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem exists_mountainPass_nehari_ambrosettiRabinowitz_euclidean_fin_two :
    ∃ (φ ψ F : EuclideanSpace ℝ (Fin 2) → ℝ) (e₁ e₂ : EuclideanSpace ℝ (Fin 2)),
      ContDiff ℝ 1 φ ∧ e₁ ≠ 0 ∧ e₂ ≠ 0 ∧ HasMountainPassGeometry φ e₂ 1 (1 / 4) ∧
        (∀ (e : EuclideanSpace ℝ (Fin 2)) (ρ α : ℝ), ¬ HasMountainPassGeometry ψ e ρ α) ∧
        e₁ ∈ nehariManifold φ ∧ e₂ ∉ nehariManifold φ ∧ HasAmbrosettiRabinowitz F 4 0 ∧
        (∀ μ R : ℝ, ¬ HasAmbrosettiRabinowitz ψ μ R) :=
  exists_mountainPass_nehari_ambrosettiRabinowitz_witnesses (EuclideanSpace ℝ (Fin 2))
end Witnesses
end TauCeti
