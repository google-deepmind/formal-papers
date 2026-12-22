/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.BregmanIteration
public import Mathlib.Analysis.Convex.Strong.Basic
public import Mathlib.Analysis.Convex.Strong.InnerProductSpace
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Virtual-Queue Proximal Step and One-Step Online Convex Optimization Inequality

Reusable Layer 3 optimization infrastructure for virtual-queue-regularized proximal steps on real
inner product spaces `E`:

1. **Subgradient Lipschitz continuity and positive-part constraint convexity**: bounded
   Hilbert-space subgradients on `X` imply `LipschitzOnWith` and `ContinuousOn` (even when `X` has
   empty interior), and nonnegative weighted sums of positive parts `∑ k, q k * max (g x k) 0`
   preserve convexity on `X`.
2. **Nondifferentiable convex-quadratic variational optimality**: for any convex function `φ` on a
   convex set `X`, `w ∈ X` minimizes `x ↦ φ x + ‖x - u‖ ^ 2` over `X` if and only if
   `φ w - φ y ≤ ‖y - u‖ ^ 2 - ‖y - w‖ ^ 2 - ‖w - u‖ ^ 2` for all `y ∈ X`, proved via directional
   segment limits without differentiability of `φ`.
3. **Virtual-queue proximal step (`Optimization.vqbStepObj`, `Optimization.vqbStep`)**:
   `2`-strong convexity, continuity, unique attainment on compact convex sets (and bounded closed
   convex sets in finite dimensions), canonical operator API, and the fundamental one-step
   inner-product OCO inequality (`Optimization.vqbStep_one_step_inner_le`,
   `Optimization.vqbStep_one_step_feasible_le`).
4. **Non-vacuity and sharpness witnesses**: concrete `EuclideanSpace ℝ (Fin 2)` witness alongside
   counterexamples showing non-uniqueness without the quadratic proximal term and failure of the
   feasible one-step inequality when `g y k > 0`.

## Main declarations

- `Optimization.convexOn_posPart_comp`, `Optimization.convexOn_sum_mul_posPart`.
- `Optimization.abs_sub_le_of_mem_hilbertSubdiff`,
  `Optimization.lipschitzOnWith_of_hilbertSubdiff_bound`,
  `Optimization.continuousOn_of_hilbertSubdiff_bound`.
- `Optimization.strongConvexOn_norm_sub_sq`, `Optimization.isMinOn_add_norm_sq_iff`.
- `Optimization.vqbStepObj`, `Optimization.vqbStepObj_def`, `Optimization.vqbStepObj_apply`,
  `Optimization.strongConvexOn_vqbStepObj`, `Optimization.continuousOn_vqbStepObj`,
  `Optimization.existsUnique_isMinOn_vqbStepObj`,
  `Optimization.existsUnique_isMinOn_vqbStepObj_of_bounded`.
- `Optimization.vqbStep`, `Optimization.vqbStep_def`, `Optimization.vqbStep_mem_of_exists`,
  `Optimization.isMinOn_vqbStep_of_exists`, `Optimization.vqbStep_mem`,
  `Optimization.isMinOn_vqbStep`, `Optimization.vqbStep_eq_of_isMinOn`.
- `Optimization.vqbStep_one_step_inner_le`, `Optimization.vqbStep_one_step_feasible_le`.
- `Optimization.vqbStep_finTwo_witness`, `Optimization.exists_nonunique_min_without_prox`,
  `Optimization.exists_not_vqbStep_one_step_of_infeasible`.

## References

* Ning Qi, Kaidi Huang, Zhiyuan Fan, Bolun Xu, *Long-Term Energy Management for Microgrid with
  Hybrid Hydrogen-Battery Energy Storage: A Prediction-Free Coordinated Optimization Framework*,
  arXiv:2407.21698 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set
open scoped InnerProductSpace Topology

namespace Optimization

/-! ### Convexity of positive-part constraint penalties and subgradient Lipschitz bounds -/

section PosPartConvexity

variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- Composition of a convex function on `X` with `t ↦ max t 0` remains convex on `X`. -/
theorem convexOn_posPart_comp {X : Set E} {g : E → ℝ} (hg : ConvexOn ℝ X g) :
    ConvexOn ℝ X (fun x ↦ max (g x) 0) :=
  hg.sup (convexOn_const 0 hg.1)

/-- Any nonnegative weighted finite sum of positive parts `∑ k, q k * max (g x k) 0` of convex
functions `g · k` on `X` is convex on `X`. -/
theorem convexOn_sum_mul_posPart {κ : Type*} [Fintype κ] {X : Set E} (hX : Convex ℝ X)
    {g : E → κ → ℝ} {q : κ → ℝ} (hq : ∀ k, 0 ≤ q k)
    (hg : ∀ k, ConvexOn ℝ X (fun x ↦ g x k)) :
    ConvexOn ℝ X (fun x ↦ ∑ k : κ, q k * max (g x k) 0) := by
  refine ⟨hX, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hk := (convexOn_posPart_comp (hg k)).2 hx hy ha hb hab
  simp only [smul_eq_mul] at hk
  have hmul := mul_le_mul_of_nonneg_left hk (hq k)
  linarith

end PosPartConvexity

section SubgradAndPenalty

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Symmetric subgradient bound on `|h x - h y|` from Hilbert-space subgradients at `x` and `y`. -/
theorem abs_sub_le_of_mem_hilbertSubdiff {h : E → ℝ} {x y s₁ s₂ : E}
    (hs₁ : s₁ ∈ hilbertSubdiff h x) (hs₂ : s₂ ∈ hilbertSubdiff h y) :
    |h x - h y| ≤ max ‖s₁‖ ‖s₂‖ * ‖x - y‖ := by
  rw [mem_hilbertSubdiff_iff] at hs₁ hs₂
  have h1 : h x + ⟪s₁, y - x⟫_ℝ ≤ h y := hs₁ y
  have h2 : h y + ⟪s₂, x - y⟫_ℝ ≤ h x := hs₂ x
  have hcs₁ : -⟪s₁, y - x⟫_ℝ ≤ ‖s₁‖ * ‖x - y‖ := by
    rw [← inner_neg_right, neg_sub]
    exact (real_inner_le_norm s₁ (x - y)).trans le_rfl
  have hcs₂ : -⟪s₂, x - y⟫_ℝ ≤ ‖s₂‖ * ‖x - y‖ := by
    rw [← inner_neg_right, neg_sub, norm_sub_rev]
    exact (real_inner_le_norm s₂ (y - x)).trans le_rfl
  rw [abs_le]
  constructor
  · have hle : h y - h x ≤ ‖s₂‖ * ‖x - y‖ := by linarith
    have hmax : ‖s₂‖ * ‖x - y‖ ≤ max ‖s₁‖ ‖s₂‖ * ‖x - y‖ :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
    linarith
  · have hle : h x - h y ≤ ‖s₁‖ * ‖x - y‖ := by linarith
    have hmax : ‖s₁‖ * ‖x - y‖ ≤ max ‖s₁‖ ‖s₂‖ * ‖x - y‖ :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
    linarith

/-- Bounded Hilbert-space subgradients on a set `X` imply Lipschitz continuity on `X`, without
requiring interiority of `X`. -/
theorem lipschitzOnWith_of_hilbertSubdiff_bound {X : Set E} {h : E → ℝ} {G : ℝ}
    (hG : 0 ≤ G) (hsub : ∀ x ∈ X, ∃ s ∈ hilbertSubdiff h x, ‖s‖ ≤ G) :
    LipschitzOnWith G.toNNReal h X := by
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro x hx y hy
  obtain ⟨s₁, hs₁, hn₁⟩ := hsub x hx
  obtain ⟨s₂, hs₂, hn₂⟩ := hsub y hy
  have habs := abs_sub_le_of_mem_hilbertSubdiff hs₁ hs₂
  rw [Real.dist_eq, dist_eq_norm]
  calc
    |h x - h y| ≤ max ‖s₁‖ ‖s₂‖ * ‖x - y‖ := habs
    _ ≤ G * ‖x - y‖ := mul_le_mul_of_nonneg_right (max_le hn₁ hn₂) (norm_nonneg _)
    _ = ↑G.toNNReal * ‖x - y‖ := by rw [Real.coe_toNNReal G hG]

/-- Bounded Hilbert-space subgradients on a set `X` imply `ContinuousOn h X`. -/
theorem continuousOn_of_hilbertSubdiff_bound {X : Set E} {h : E → ℝ} {G : ℝ}
    (hG : 0 ≤ G) (hsub : ∀ x ∈ X, ∃ s ∈ hilbertSubdiff h x, ‖s‖ ≤ G) :
    ContinuousOn h X :=
  (lipschitzOnWith_of_hilbertSubdiff_bound hG hsub).continuousOn

/-! ### Nondifferentiable convex-quadratic variational optimality -/

/-- The squared distance `x ↦ ‖x - u‖ ^ 2` is `2`-strongly convex on any convex set `X`. -/
theorem strongConvexOn_norm_sub_sq {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {X : Set F} (hX : Convex ℝ X) (u : F) :
    StrongConvexOn X 2 (fun x ↦ ‖x - u‖ ^ 2) := by
  refine ⟨hX, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hvec : a • x + b • y - u = a • (x - u) + b • (y - u) := by
    calc
      a • x + b • y - u = a • x + b • y - (a + b) • u := by rw [hab, one_smul]
      _ = a • (x - u) + b • (y - u) := by simp only [add_smul, smul_sub]; abel
  have hid : ‖a • (x - u) + b • (y - u)‖ ^ 2 =
      a * ‖x - u‖ ^ 2 + b * ‖y - u‖ ^ 2 - a * b * ‖x - y‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb,
      inner_smul_left, inner_smul_right]
    have hxy : ‖x - y‖ ^ 2 = ‖x - u‖ ^ 2 - 2 * ⟪x - u, y - u⟫_ℝ + ‖y - u‖ ^ 2 := by
      have hsub : x - y = (x - u) - (y - u) := by abel
      rw [hsub, norm_sub_sq_real]
    have ha1 : a ^ 2 - a = -(a * b) := by nlinarith
    have hb1 : b ^ 2 - b = -(a * b) := by nlinarith
    calc
      (a * ‖x - u‖) ^ 2 + 2 * (a * (b * ⟪x - u, y - u⟫_ℝ)) + (b * ‖y - u‖) ^ 2
          = a ^ 2 * ‖x - u‖ ^ 2 + 2 * a * b * ⟪x - u, y - u⟫_ℝ + b ^ 2 * ‖y - u‖ ^ 2 := by ring
      _ = a * ‖x - u‖ ^ 2 + b * ‖y - u‖ ^ 2 +
            (a ^ 2 - a) * ‖x - u‖ ^ 2 + (b ^ 2 - b) * ‖y - u‖ ^ 2 +
            2 * a * b * ⟪x - u, y - u⟫_ℝ := by ring
      _ = a * ‖x - u‖ ^ 2 + b * ‖y - u‖ ^ 2 -
            a * b * (‖x - u‖ ^ 2 - 2 * ⟪x - u, y - u⟫_ℝ + ‖y - u‖ ^ 2) := by
          rw [ha1, hb1]; ring
      _ = a * ‖x - u‖ ^ 2 + b * ‖y - u‖ ^ 2 - a * b * ‖x - y‖ ^ 2 := by rw [← hxy]
  rw [hvec, hid]
  have h2 : (2 : ℝ) / 2 = 1 := by norm_num
  nlinarith

/-- **Variational characterization of convex-quadratic proximal minimizers** without
differentiability: for a convex function `φ` on `X` and `w ∈ X`, `w` minimizes `φ x + ‖x - u‖ ^ 2`
over `X` if and only if `φ w - φ y ≤ ‖y - u‖ ^ 2 - ‖y - w‖ ^ 2 - ‖w - u‖ ^ 2` for all `y ∈ X`. -/
theorem isMinOn_add_norm_sq_iff {X : Set E} {φ : E → ℝ} {u w : E}
    (hφ : ConvexOn ℝ X φ) (hw : w ∈ X) :
    IsMinOn (fun x ↦ φ x + ‖x - u‖ ^ 2) X w ↔
      ∀ y ∈ X, φ w - φ y ≤ ‖y - u‖ ^ 2 - ‖y - w‖ ^ 2 - ‖w - u‖ ^ 2 := by
  constructor
  · intro hmin y hy
    have hslope : ∀ t ∈ Ioo (0 : ℝ) 1,
        0 ≤ φ y - φ w + 2 * ⟪w - u, y - w⟫_ℝ + t * ‖y - w‖ ^ 2 := by
      intro t ht
      have hmem : (1 - t) • w + t • y ∈ X :=
        hφ.1 hw hy (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
      have hle : φ w + ‖w - u‖ ^ 2 ≤
          φ ((1 - t) • w + t • y) + ‖(1 - t) • w + t • y - u‖ ^ 2 := hmin hmem
      have hconv := hφ.2 hw hy (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
      simp only [smul_eq_mul] at hconv
      have hvec : (1 - t) • w + t • y - u = (w - u) + t • (y - w) := by module
      have hsq : ‖(w - u) + t • (y - w)‖ ^ 2 =
          ‖w - u‖ ^ 2 + 2 * t * ⟪w - u, y - w⟫_ℝ + t ^ 2 * ‖y - w‖ ^ 2 := by
        rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg ht.1.le, inner_smul_right]
        ring
      rw [hvec, hsq] at hle
      have hdiff : 0 ≤ t * (φ y - φ w + 2 * ⟪w - u, y - w⟫_ℝ + t * ‖y - w‖ ^ 2) := by linarith
      exact nonneg_of_mul_nonneg_right hdiff ht.1
    have htend : Tendsto (fun t : ℝ ↦ φ y - φ w + 2 * ⟪w - u, y - w⟫_ℝ + t * ‖y - w‖ ^ 2)
        (𝓝[>] 0) (𝓝 (φ y - φ w + 2 * ⟪w - u, y - w⟫_ℝ + 0 * ‖y - w‖ ^ 2)) :=
      (by fun_prop : Continuous _).continuousWithinAt
    have hlim : 0 ≤ φ y - φ w + 2 * ⟪w - u, y - w⟫_ℝ := by
      have h0 := ge_of_tendsto htend (mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) hslope)
      simpa using h0
    have hid : ‖y - u‖ ^ 2 = ‖w - u‖ ^ 2 + 2 * ⟪w - u, y - w⟫_ℝ + ‖y - w‖ ^ 2 := by
      have hvec : y - u = (w - u) + (y - w) := by abel
      rw [hvec, norm_add_sq_real]
    linarith
  · intro hvi y hy
    have h0 := hvi y hy
    have hnn : 0 ≤ ‖y - w‖ ^ 2 := sq_nonneg _
    change φ w + ‖w - u‖ ^ 2 ≤ φ y + ‖y - u‖ ^ 2
    linarith

end SubgradAndPenalty

section FinsetSumContinuity

private lemma continuousOn_finset_sum_fun {E κ : Type*} [TopologicalSpace E] {X : Set E}
    (S : Finset κ) {f : κ → E → ℝ} (hf : ∀ k ∈ S, ContinuousOn (f k) X) :
    ContinuousOn (fun x ↦ ∑ k ∈ S, f k x) X := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | insert k s hk ih =>
    have hsum : (fun x ↦ ∑ j ∈ insert k s, f j x) = fun x ↦ f k x + ∑ j ∈ s, f j x := by
      ext x; rw [Finset.sum_insert hk]
    rw [hsum]
    exact (hf k (Finset.mem_insert_self k s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

end FinsetSumContinuity

/-! ### Virtual-queue proximal objective, existence, uniqueness, and one-step bound -/

section VqbProxStep

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Virtual-queue proximal step objective:
`x ↦ α * ⟪s, x⟫_ℝ + α * β * ∑ k, q k * max (g x k) 0 + ‖x - u‖ ^ 2`. -/
noncomputable def vqbStepObj {κ : Type*} [Fintype κ] (s : E) (g : E → κ → ℝ)
    (α β : ℝ) (q : κ → ℝ) (u x : E) : ℝ :=
  α * ⟪s, x⟫_ℝ + α * β * (∑ k : κ, q k * max (g x k) 0) + ‖x - u‖ ^ 2

/-- Definitional unfolding of `Optimization.vqbStepObj`. -/
theorem vqbStepObj_def {κ : Type*} [Fintype κ] (s : E) (g : E → κ → ℝ)
    (α β : ℝ) (q : κ → ℝ) (u : E) :
    vqbStepObj s g α β q u =
      fun x ↦ α * ⟪s, x⟫_ℝ + α * β * (∑ k : κ, q k * max (g x k) 0) + ‖x - u‖ ^ 2 :=
  rfl

/-- Pointwise evaluation of `Optimization.vqbStepObj`. -/
@[simp, grind =]
theorem vqbStepObj_apply {κ : Type*} [Fintype κ] (s : E) (g : E → κ → ℝ)
    (α β : ℝ) (q : κ → ℝ) (u x : E) :
    vqbStepObj s g α β q u x =
      α * ⟪s, x⟫_ℝ + α * β * (∑ k : κ, q k * max (g x k) 0) + ‖x - u‖ ^ 2 :=
  rfl

/-- When `g · k` are convex on `X` and `0 ≤ α, 0 ≤ β, ∀ k, 0 ≤ q k`, `vqbStepObj` is
`2`-strongly convex on `X`. -/
theorem strongConvexOn_vqbStepObj {κ : Type*} [Fintype κ] {X : Set E} (s : E)
    {g : E → κ → ℝ} {α β : ℝ} {q : κ → ℝ} (u : E)
    (hX : Convex ℝ X) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hq : ∀ k, 0 ≤ q k)
    (hg : ∀ k, ConvexOn ℝ X (fun x ↦ g x k)) :
    StrongConvexOn X 2 (vqbStepObj s g α β q u) := by
  have hlin : ConvexOn ℝ X (fun x ↦ α * ⟪s, x⟫_ℝ) := by
    refine ⟨hX, fun x _ y _ a b _ _ _ ↦ ?_⟩
    simp only [smul_eq_mul, inner_add_right, real_inner_smul_right]
    linarith
  have hpen : ConvexOn ℝ X (fun x ↦ α * β * ∑ k : κ, q k * max (g x k) 0) :=
    (convexOn_sum_mul_posPart hX hq hg).smul (mul_nonneg hα hβ)
  have hconv := hlin.add hpen
  have hquad := strongConvexOn_norm_sub_sq hX u
  refine ⟨hX, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have h1 := hconv.2 hx hy ha hb hab
  have h2 := hquad.2 hx hy ha hb hab
  simp only [vqbStepObj_apply, Pi.add_apply, smul_eq_mul] at h1 h2 ⊢
  linarith

/-- Continuity of `vqbStepObj s g α β q u` on `X` from coordinatewise continuity of `g` on `X`. -/
theorem continuousOn_vqbStepObj {κ : Type*} [Fintype κ] {X : Set E} (s : E)
    {g : E → κ → ℝ} (α β : ℝ) (q : κ → ℝ) (u : E)
    (hg : ∀ k, ContinuousOn (fun x ↦ g x k) X) :
    ContinuousOn (vqbStepObj s g α β q u) X := by
  rw [vqbStepObj_def]
  have hinner : ContinuousOn (fun x : E ↦ α * ⟪s, x⟫_ℝ) X := by fun_prop
  have hsum : ContinuousOn (fun x : E ↦ ∑ k : κ, q k * max (g x k) 0) X :=
    continuousOn_finset_sum_fun Finset.univ fun k _ ↦
      continuousOn_const.mul ((hg k).sup continuousOn_const)
  have hquad : ContinuousOn (fun x : E ↦ ‖x - u‖ ^ 2) X := by fun_prop
  exact (hinner.add (continuousOn_const.mul hsum)).add hquad

private lemma eq_of_isMinOn_of_strictConvexOn {X : Set E} {F : E → ℝ} {x₁ x₂ : E}
    (hF : StrictConvexOn ℝ X F) (hx₁ : x₁ ∈ X) (hx₂ : x₂ ∈ X)
    (hmin₁ : IsMinOn F X x₁) (hmin₂ : IsMinOn F X x₂) :
    x₁ = x₂ := by
  by_contra hne
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  have hsum : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
  have hmid : (1 / 2 : ℝ) • x₁ + (1 / 2 : ℝ) • x₂ ∈ X :=
    hF.1 hx₁ hx₂ hhalf.le hhalf.le hsum
  have hlt := hF.2 hx₁ hx₂ hne hhalf hhalf hsum
  simp only [smul_eq_mul] at hlt
  have hle₁ : F x₁ ≤ F ((1 / 2 : ℝ) • x₁ + (1 / 2 : ℝ) • x₂) := hmin₁ hmid
  have hle₂ : F x₁ ≤ F x₂ := hmin₁ hx₂
  have hle₃ : F x₂ ≤ F x₁ := hmin₂ hx₁
  linarith

/-- **Existence and uniqueness of the VQB proximal minimizer**: on a nonempty compact convex set
`X`, if `0 ≤ α`, `0 ≤ β`, `∀ k, 0 ≤ q k`, and each `g · k` is convex and continuous on `X`, then
`vqbStepObj s g α β q u` attains a unique minimizer on `X`. -/
theorem existsUnique_isMinOn_vqbStepObj {κ : Type*} [Fintype κ] {X : Set E} (s : E)
    {g : E → κ → ℝ} {α β : ℝ} {q : κ → ℝ} (u : E)
    (hX_comp : IsCompact X) (hX_ne : X.Nonempty) (hX_conv : Convex ℝ X)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hq : ∀ k, 0 ≤ q k)
    (hg_conv : ∀ k, ConvexOn ℝ X (fun x ↦ g x k))
    (hg_cont : ∀ k, ContinuousOn (fun x ↦ g x k) X) :
    ∃! w, w ∈ X ∧ IsMinOn (vqbStepObj s g α β q u) X w := by
  obtain ⟨w, hw, hmin⟩ :=
    hX_comp.exists_isMinOn hX_ne (continuousOn_vqbStepObj s α β q u hg_cont)
  refine ⟨w, ⟨hw, hmin⟩, fun x ⟨hx, hmin_x⟩ ↦ ?_⟩
  have hstrict : StrictConvexOn ℝ X (vqbStepObj s g α β q u) :=
    (strongConvexOn_vqbStepObj s u hX_conv hα hβ hq hg_conv).strictConvexOn (by norm_num)
  exact eq_of_isMinOn_of_strictConvexOn hstrict hx hw hmin_x hmin

/-- Finite-dimensional existence and uniqueness of the VQB proximal minimizer on a nonempty closed
bounded convex set `X` under coordinatewise convexity and bounded subgradients on `X`. -/
theorem existsUnique_isMinOn_vqbStepObj_of_bounded [FiniteDimensional ℝ E] {κ : Type*}
    [Fintype κ] {X : Set E} (s : E) {g : E → κ → ℝ} {α β : ℝ} {q : κ → ℝ} (u : E)
    (hX_closed : IsClosed X) (hX_bdd : Bornology.IsBounded X)
    (hX_ne : X.Nonempty) (hX_conv : Convex ℝ X)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hq : ∀ k, 0 ≤ q k)
    (hg_conv : ∀ k, ConvexOn ℝ X (fun x ↦ g x k))
    {G : ℝ} (hG : 0 ≤ G)
    (hg_sub : ∀ k, ∀ x ∈ X, ∃ p ∈ hilbertSubdiff (fun z ↦ g z k) x, ‖p‖ ≤ G) :
    ∃! w, w ∈ X ∧ IsMinOn (vqbStepObj s g α β q u) X w :=
  existsUnique_isMinOn_vqbStepObj s u
    (Metric.isCompact_of_isClosed_isBounded hX_closed hX_bdd) hX_ne hX_conv hα hβ hq hg_conv
    fun k ↦ continuousOn_of_hilbertSubdiff_bound hG (hg_sub k)

/-- The **VQB proximal step operator** `vqbStep X s g α β q u`, returning the minimizer in `X` of
`vqbStepObj s g α β q u` whenever one exists, and defaulting to `u` otherwise. -/
noncomputable def vqbStep {κ : Type*} [Fintype κ] (X : Set E) (s : E) (g : E → κ → ℝ)
    (α β : ℝ) (q : κ → ℝ) (u : E) : E :=
  @dite E (∃ w ∈ X, IsMinOn (vqbStepObj s g α β q u) X w) (Classical.propDecidable _)
    Classical.choose (fun _ ↦ u)

/-- Definitional unfolding of `Optimization.vqbStep`. -/
theorem vqbStep_def {κ : Type*} [Fintype κ] (X : Set E) (s : E) (g : E → κ → ℝ)
    (α β : ℝ) (q : κ → ℝ) (u : E) :
    vqbStep X s g α β q u =
      @dite E (∃ w ∈ X, IsMinOn (vqbStepObj s g α β q u) X w) (Classical.propDecidable _)
        Classical.choose (fun _ ↦ u) :=
  rfl

/-- Whenever a minimizer on `X` exists, `vqbStep X s g α β q u ∈ X`. -/
theorem vqbStep_mem_of_exists {κ : Type*} [Fintype κ] {X : Set E} {s : E} {g : E → κ → ℝ}
    {α β : ℝ} {q : κ → ℝ} {u : E}
    (h : ∃ w ∈ X, IsMinOn (vqbStepObj s g α β q u) X w) :
    vqbStep X s g α β q u ∈ X := by
  rw [vqbStep_def, dite_eq_left h]
  exact (Classical.choose_spec h).1

/-- Whenever a minimizer on `X` exists, `vqbStep X s g α β q u` minimizes `vqbStepObj` on `X`. -/
theorem isMinOn_vqbStep_of_exists {κ : Type*} [Fintype κ] {X : Set E} {s : E} {g : E → κ → ℝ}
    {α β : ℝ} {q : κ → ℝ} {u : E}
    (h : ∃ w ∈ X, IsMinOn (vqbStepObj s g α β q u) X w) :
    IsMinOn (vqbStepObj s g α β q u) X (vqbStep X s g α β q u) := by
  rw [vqbStep_def, dite_eq_left h]
  exact (Classical.choose_spec h).2

/-- On a nonempty compact set `X` with continuous constraints `g · k`, `vqbStep X s g α β q u ∈ X`.
-/
theorem vqbStep_mem {κ : Type*} [Fintype κ] {X : Set E} (s : E) {g : E → κ → ℝ}
    (α β : ℝ) (q : κ → ℝ) (u : E)
    (hX_comp : IsCompact X) (hX_ne : X.Nonempty)
    (hg_cont : ∀ k, ContinuousOn (fun x ↦ g x k) X) :
    vqbStep X s g α β q u ∈ X :=
  vqbStep_mem_of_exists <|
    hX_comp.exists_isMinOn hX_ne (continuousOn_vqbStepObj s α β q u hg_cont)

/-- On a nonempty compact set `X` with continuous constraints `g · k`, `vqbStep X s g α β q u`
minimizes `vqbStepObj s g α β q u` on `X`. -/
theorem isMinOn_vqbStep {κ : Type*} [Fintype κ] {X : Set E} (s : E) {g : E → κ → ℝ}
    (α β : ℝ) (q : κ → ℝ) (u : E)
    (hX_comp : IsCompact X) (hX_ne : X.Nonempty)
    (hg_cont : ∀ k, ContinuousOn (fun x ↦ g x k) X) :
    IsMinOn (vqbStepObj s g α β q u) X (vqbStep X s g α β q u) :=
  isMinOn_vqbStep_of_exists <|
    hX_comp.exists_isMinOn hX_ne (continuousOn_vqbStepObj s α β q u hg_cont)

/-- Uniqueness identification of `vqbStep`: any minimizer `w ∈ X` of `vqbStepObj s g α β q u`
equals `vqbStep X s g α β q u`. -/
theorem vqbStep_eq_of_isMinOn {κ : Type*} [Fintype κ] {X : Set E} {s : E} {g : E → κ → ℝ}
    {α β : ℝ} {q : κ → ℝ} {u w : E}
    (hX_conv : Convex ℝ X) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hq : ∀ k, 0 ≤ q k)
    (hg_conv : ∀ k, ConvexOn ℝ X (fun x ↦ g x k))
    (hw : w ∈ X) (hmin : IsMinOn (vqbStepObj s g α β q u) X w) :
    vqbStep X s g α β q u = w := by
  have hex : ∃ z ∈ X, IsMinOn (vqbStepObj s g α β q u) X z := ⟨w, hw, hmin⟩
  have hstrict : StrictConvexOn ℝ X (vqbStepObj s g α β q u) :=
    (strongConvexOn_vqbStepObj s u hX_conv hα hβ hq hg_conv).strictConvexOn (by norm_num)
  exact eq_of_isMinOn_of_strictConvexOn hstrict (vqbStep_mem_of_exists hex) hw
    (isMinOn_vqbStep_of_exists hex) hmin

/-- **Unsimplified one-step virtual-queue inner-product inequality**: for any minimizer `w ∈ X` of
`vqbStepObj s g α β q u` over a convex set `X`, with `0 < α`, `0 ≤ β`, `∀ k, 0 ≤ q k`,
`‖s‖ ≤ G`, and `y ∈ X`,
`⟪s, u - y⟫_ℝ ≤ G ^ 2 * α / 2 + (‖y - u‖ ^ 2 - ‖y - w‖ ^ 2) / α + β * ∑ k, q k * max (g y k) 0`
minus `β * ∑ k, q k * max (g w k) 0`. -/
theorem vqbStep_one_step_inner_le {κ : Type*} [Fintype κ] {X : Set E} {s : E} {g : E → κ → ℝ}
    {α β : ℝ} {q : κ → ℝ} {u w y : E} {G : ℝ}
    (hX : Convex ℝ X) (hα : 0 < α) (hβ : 0 ≤ β) (hq : ∀ k, 0 ≤ q k)
    (hg : ∀ k, ConvexOn ℝ X (fun x ↦ g x k))
    (hs : ‖s‖ ≤ G) (hw : w ∈ X) (hy : y ∈ X)
    (hmin : IsMinOn (vqbStepObj s g α β q u) X w) :
    ⟪s, u - y⟫_ℝ ≤
      G ^ 2 * α / 2 + (‖y - u‖ ^ 2 - ‖y - w‖ ^ 2) / α +
        β * ∑ k : κ, q k * max (g y k) 0 - β * ∑ k : κ, q k * max (g w k) 0 := by
  let φ : E → ℝ := fun x ↦ α * ⟪s, x⟫_ℝ + α * β * ∑ k : κ, q k * max (g x k) 0
  have hlin : ConvexOn ℝ X (fun x ↦ α * ⟪s, x⟫_ℝ) := by
    refine ⟨hX, fun x₁ _ x₂ _ a b _ _ _ ↦ ?_⟩
    simp only [smul_eq_mul, inner_add_right, real_inner_smul_right]
    linarith
  have hφ : ConvexOn ℝ X φ :=
    hlin.add ((convexOn_sum_mul_posPart hX hq hg).smul (mul_nonneg hα.le hβ))
  have hvi := (isMinOn_add_norm_sq_iff hφ hw).mp hmin y hy
  have hcs : ⟪s, u - w⟫_ℝ ≤ G * ‖w - u‖ := by
    calc
      ⟪s, u - w⟫_ℝ ≤ ‖s‖ * ‖u - w‖ := real_inner_le_norm s (u - w)
      _ = ‖s‖ * ‖w - u‖ := by rw [norm_sub_rev]
      _ ≤ G * ‖w - u‖ := mul_le_mul_of_nonneg_right hs (norm_nonneg _)
  have ham : G * ‖w - u‖ ≤ G ^ 2 * α / 2 + ‖w - u‖ ^ 2 / (2 * α) := by
    have h2α : 0 < 2 * α := by positivity
    rw [← mul_le_mul_iff_left₀ h2α]
    have hsq : 0 ≤ (G * α - ‖w - u‖) ^ 2 := sq_nonneg _
    have hrhs : (G ^ 2 * α / 2 + ‖w - u‖ ^ 2 / (2 * α)) * (2 * α) =
        (G * α) ^ 2 + ‖w - u‖ ^ 2 := by
      field_simp [hα.ne']
    rw [hrhs]
    nlinarith
  have hdiv : α⁻¹ * (φ w - φ y) ≤ α⁻¹ * (‖y - u‖ ^ 2 - ‖y - w‖ ^ 2 - ‖w - u‖ ^ 2) :=
    mul_le_mul_of_nonneg_left hvi (inv_nonneg.mpr hα.le)
  have hsplit : ⟪s, u - y⟫_ℝ = ⟪s, u - w⟫_ℝ + ⟪s, w - y⟫_ℝ := by
    have hvec : u - y = (u - w) + (w - y) := by abel
    rw [hvec, inner_add_right]
  have hφ_sub : α⁻¹ * (φ w - φ y) =
      ⟪s, w - y⟫_ℝ + β * ∑ k : κ, q k * max (g w k) 0 -
        β * ∑ k : κ, q k * max (g y k) 0 := by
    have hα0 : α ≠ 0 := hα.ne'
    have hsw : ⟪s, w - y⟫_ℝ = ⟪s, w⟫_ℝ - ⟪s, y⟫_ℝ := inner_sub_right s w y
    simp only [φ, hsw]
    field_simp
    ring
  have hrhs : α⁻¹ * (‖y - u‖ ^ 2 - ‖y - w‖ ^ 2 - ‖w - u‖ ^ 2) =
      (‖y - u‖ ^ 2 - ‖y - w‖ ^ 2) / α - ‖w - u‖ ^ 2 / α := by
    field_simp [hα.ne']
  have hnorm_half : ‖w - u‖ ^ 2 / (2 * α) - ‖w - u‖ ^ 2 / α ≤ 0 := by
    have hnn : 0 ≤ ‖w - u‖ ^ 2 := sq_nonneg _
    have heq : ‖w - u‖ ^ 2 / (2 * α) - ‖w - u‖ ^ 2 / α = -(‖w - u‖ ^ 2 / (2 * α)) := by
      field_simp [hα.ne']
      ring
    rw [heq]
    exact neg_nonpos.mpr (div_nonneg hnn (by positivity))
  rw [hφ_sub, hrhs] at hdiv
  linarith

/-- **Feasible one-step virtual-queue inner-product inequality**: when `y ∈ X` satisfies
`∀ k, g y k ≤ 0`, the nonnegative penalty terms drop cleanly to give
`⟪s, u - y⟫_ℝ ≤ G ^ 2 * α / 2 + (‖y - u‖ ^ 2 - ‖y - w‖ ^ 2) / α`. -/
theorem vqbStep_one_step_feasible_le {κ : Type*} [Fintype κ] {X : Set E} {s : E} {g : E → κ → ℝ}
    {α β : ℝ} {q : κ → ℝ} {u w y : E} {G : ℝ}
    (hX : Convex ℝ X) (hα : 0 < α) (hβ : 0 ≤ β) (hq : ∀ k, 0 ≤ q k)
    (hg : ∀ k, ConvexOn ℝ X (fun x ↦ g x k))
    (hs : ‖s‖ ≤ G) (hw : w ∈ X) (hy : y ∈ X) (hgy : ∀ k, g y k ≤ 0)
    (hmin : IsMinOn (vqbStepObj s g α β q u) X w) :
    ⟪s, u - y⟫_ℝ ≤ G ^ 2 * α / 2 + (‖y - u‖ ^ 2 - ‖y - w‖ ^ 2) / α := by
  have hbase := vqbStep_one_step_inner_le hX hα hβ hq hg hs hw hy hmin
  have hy_zero : ∑ k : κ, q k * max (g y k) 0 = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by rw [max_eq_right (hgy k), mul_zero]
  have hw_nonneg : 0 ≤ β * ∑ k : κ, q k * max (g w k) 0 :=
    mul_nonneg hβ (Finset.sum_nonneg fun k _ ↦ mul_nonneg (hq k) (le_max_right _ _))
  rw [hy_zero, mul_zero] at hbase
  linarith

end VqbProxStep

/-! ### Positive and sharpness witnesses -/

section Witnesses

/-- Positive `EuclideanSpace ℝ (Fin 2)` witness for `existsUnique_isMinOn_vqbStepObj_of_bounded`
and `vqbStep_one_step_feasible_le`: minimizing over the closed unit ball with active constraint
`g x 0 = x 0 - 1 / 2` and queue `q 0 = 2`. -/
theorem vqbStep_finTwo_witness :
    let X : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
    let g : EuclideanSpace ℝ (Fin 2) → Fin 1 → ℝ := fun x _ ↦ x 0 - (1 / 2 : ℝ)
    let s : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
    let u : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 / 2 : ℝ)
    let y : EuclideanSpace ℝ (Fin 2) := 0
    let q : Fin 1 → ℝ := fun _ ↦ 2
    ∃! w, w ∈ X ∧ IsMinOn (vqbStepObj s g 1 1 q u) X w ∧
      ⟪s, u - y⟫_ℝ ≤ 1 ^ 2 * 1 / 2 + (‖y - u‖ ^ 2 - ‖y - w‖ ^ 2) / 1 := by
  let X : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
  let g : EuclideanSpace ℝ (Fin 2) → Fin 1 → ℝ := fun x _ ↦ x 0 - (1 / 2 : ℝ)
  let s : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let u : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 / 2 : ℝ)
  let y : EuclideanSpace ℝ (Fin 2) := 0
  let q : Fin 1 → ℝ := fun _ ↦ 2
  have hg_conv : ∀ k : Fin 1, ConvexOn ℝ X (fun x ↦ g x k) := fun k ↦ by
    refine ⟨convex_closedBall 0 1, fun x₁ _ x₂ _ a b _ _ hab ↦ ?_⟩
    simp only [g, smul_eq_mul, PiLp.add_apply, PiLp.smul_apply]
    nlinarith
  have hg_sub : ∀ k : Fin 1, ∀ x ∈ X,
      ∃ p ∈ hilbertSubdiff (fun z ↦ g z k) x, ‖p‖ ≤ (1 : ℝ) := fun k x _ ↦ by
    refine ⟨EuclideanSpace.single 0 (1 : ℝ), ?_, ?_⟩
    · rw [mem_hilbertSubdiff_iff]
      intro z
      have hinner : ⟪EuclideanSpace.single (0 : Fin 2) (1 : ℝ), z - x⟫_ℝ = z 0 - x 0 := by
        simp [PiLp.inner_apply]
      rw [hinner]
      simp only [g]
      linarith
    · simp
  obtain ⟨w, ⟨hwX, hmin⟩, huniq⟩ := existsUnique_isMinOn_vqbStepObj_of_bounded
    (X := X) s (g := g) (α := 1) (β := 1) (q := q) u
    Metric.isClosed_closedBall Metric.isBounded_closedBall ⟨0, by simp [X]⟩
    (convex_closedBall 0 1) zero_le_one zero_le_one (fun _ ↦ by norm_num)
    hg_conv zero_le_one hg_sub
  have hyX : y ∈ X := by simp [X, y]
  have hgy : ∀ k : Fin 1, g y k ≤ 0 := fun _ ↦ by simp [g, y]
  have hs : ‖s‖ ≤ (1 : ℝ) := by simp [s]
  have hone := vqbStep_one_step_feasible_le (convex_closedBall 0 1) zero_lt_one zero_le_one
    (fun _ ↦ by norm_num) hg_conv hs hwX hyX hgy hmin
  exact ⟨w, ⟨hwX, hmin, hone⟩, fun z ⟨hzX, hzmin, _⟩ ↦ huniq z ⟨hzX, hzmin⟩⟩

/-- Sharpness witness: dropping the quadratic proximal term `‖x - u‖ ^ 2` breaks uniqueness even
on a nontrivial compact convex interval with `s = 0` and `q = 0`. -/
theorem exists_nonunique_min_without_prox :
    ∃ (X : Set ℝ), IsCompact X ∧ X.Nonempty ∧ Convex ℝ X ∧
      ¬ ∃! w : ℝ, w ∈ X ∧ IsMinOn (fun x : ℝ ↦ 1 * ⟪(0 : ℝ), x⟫_ℝ + 0) X w := by
  refine ⟨Set.Icc 0 1, isCompact_Icc, ⟨0, by norm_num⟩, convex_Icc 0 1, ?_⟩
  rintro ⟨w, -, hw⟩
  have hmin0 : IsMinOn (fun x : ℝ ↦ 1 * ⟪(0 : ℝ), x⟫_ℝ + 0) (Set.Icc 0 1) 0 := by
    intro x _; simp
  have hmin1 : IsMinOn (fun x : ℝ ↦ 1 * ⟪(0 : ℝ), x⟫_ℝ + 0) (Set.Icc 0 1) 1 := by
    intro x _; simp
  have h0 := hw 0 ⟨⟨le_rfl, zero_le_one⟩, hmin0⟩
  have h1 := hw 1 ⟨⟨zero_le_one, le_rfl⟩, hmin1⟩
  linarith

/-- Sharpness witness: if the comparator `y` violates `g y k ≤ 0`, then the simplified inequality
`vqbStep_one_step_feasible_le` can fail even on `X = [0, 1] ⊆ ℝ`. -/
theorem exists_not_vqbStep_one_step_of_infeasible :
    let X : Set ℝ := Set.Icc 0 1
    let g : ℝ → Fin 1 → ℝ := fun x _ ↦ 1 - x
    let q : Fin 1 → ℝ := fun _ ↦ 10
    let u : ℝ := 0
    let y : ℝ := 0
    let s : ℝ := 0
    let w : ℝ := 1
    Convex ℝ X ∧ w ∈ X ∧ y ∈ X ∧ ‖s‖ ≤ (0 : ℝ) ∧
      IsMinOn (vqbStepObj s g 1 1 q u) X w ∧
      ¬ (⟪s, u - y⟫_ℝ ≤ (0 : ℝ) ^ 2 * 1 / 2 + (‖y - u‖ ^ 2 - ‖y - w‖ ^ 2) / 1) := by
  refine ⟨convex_Icc 0 1, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
    by norm_num, ?_, ?_⟩
  · intro x hx
    change vqbStepObj (0 : ℝ) (fun z _ ↦ 1 - z) 1 1 (fun _ ↦ 10) 0 (1 : ℝ) ≤
      vqbStepObj (0 : ℝ) (fun z _ ↦ 1 - z) 1 1 (fun _ ↦ 10) 0 x
    have hx0 : 0 ≤ 1 - x := sub_nonneg.mpr hx.2
    simp only [vqbStepObj_apply, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue,
      Finset.sum_singleton, RCLike.inner_apply, conj_trivial, mul_zero, zero_add, one_mul,
      max_eq_left hx0, sub_zero, Real.norm_eq_abs, sq_abs]
    have hmax : max (1 - (1 : ℝ)) 0 = 0 := by norm_num
    rw [hmax]
    nlinarith [hx.1, hx.2]
  · simp only [RCLike.inner_apply, conj_trivial, Real.norm_eq_abs]
    norm_num

end Witnesses

end Optimization
