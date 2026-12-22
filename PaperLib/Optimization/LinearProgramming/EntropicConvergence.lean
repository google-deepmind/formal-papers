/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumericalAnalysis.LinearAlgebra.Sparsity.Subspaces
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import TauCeti.Analysis.Convex.Polyhedron.Extreme

import PaperLib.Geometry.Convex.MinkowskiCaratheodory
import Mathlib.Analysis.Convex.Join
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import TauCeti.Analysis.SpecialFunctions.Log.MulLog

/-!
# Polyhedral Extreme Points, Basic-Solution Sparsity, and Entropic LP Convergence

This module establishes the polyhedral, linear-algebraic, and convex-analytic foundations for
entropically regularized linear programming, culminating in Weed's (2018) exponential $\ell_1$
convergence rate:

1. **Polyhedra extreme points & Minkowski–Carathéodory**: extreme-point membership of unique linear
   minimizers and maximizers, closedness, compactness under boundedness, and the finite-vertex
   Minkowski–Carathéodory representation in finite-dimensional real normed spaces (building on
   `TauCeti.finite_extremePoints_polyhedron`).
2. **Basic-solution support bounds**: rank–nullity dimension bound between active-constraint
   nullspaces and dual constraint subspaces (`finrank_le_finrank_of_extremePoint_polyhedron`),
   coordinate support bound (`ncard_support_le_finrank_of_extremePoint_polyhedron`), and matrix
   nonzero count bound (`nnz_le_finrank_of_extremePoint_polyhedron`) via `Matrix.nnz`.
3. **Coordinate negative entropy & splitting inequalities**: `lpNegEntropy`, continuity and strict
   convexity on the nonnegative orthant, and the entropic splitting bounds
   `lpNegEntropy_combo_ge` and `lpNegEntropy_sub_combo_le`.
4. **Entropic LP objective & Weed's (2018) convergence bound**: `lpEntropicObj`, existence
   and uniqueness of the regularized minimizer on compact convex nonnegative domains,
   optimal/non-optimal vertex partitioning (`lpOptVal`, `lpOptVertices`, `lpNonOptVertices`,
   `lpVertexGap`), face-split decomposition (`exists_opt_nonOpt_split_of_mem_convexHull`), and
   exponential $\ell_1$ convergence `entropicLP_l1_dist_to_optFace_le`,
   `entropicLP_l1_dist_to_unique_opt_le`, and their `lpVertexGap` corollaries.
5. **Non-vacuity and sharpness witnesses**: exact closed-form Boltzmann optimizer and Weed bound
   verification on the $\mathbb{R}^2$ simplex, $\mathbb{R}^3$ simplex basic-solution sparsity with
   a non-extreme interior counterexample, and a $2 \times 2$ doubly stochastic matrix witness.

## Main declarations

- `LinearProgramming.mem_extremePoints_of_unique_isMinOn`,
  `LinearProgramming.mem_extremePoints_of_unique_isMaxOn`,
  `LinearProgramming.isClosed_polyhedron`, `LinearProgramming.isCompact_polyhedron`,
  `LinearProgramming.convexHull_extremePoints_polyhedron`,
  `LinearProgramming.exists_finset_extremePoints_polyhedron`.
- `LinearProgramming.finrank_le_finrank_of_extremePoint_polyhedron`,
  `LinearProgramming.ncard_support_le_finrank_of_extremePoint_polyhedron`,
  `LinearProgramming.nnz_le_finrank_of_extremePoint_polyhedron`.
- `LinearProgramming.lpNegEntropy`, `LinearProgramming.lpNegEntropy_def`,
  `LinearProgramming.lpNegEntropy_zero`, `LinearProgramming.continuous_lpNegEntropy`,
  `LinearProgramming.convexOn_lpNegEntropy`, `LinearProgramming.strictConvexOn_lpNegEntropy`,
  `LinearProgramming.lpNegEntropy_combo_ge`, `LinearProgramming.lpNegEntropy_sub_combo_le`.
- `LinearProgramming.lpEntropicObj`, `LinearProgramming.lpEntropicObj_def`,
  `LinearProgramming.continuous_lpEntropicObj`, `LinearProgramming.strictConvexOn_lpEntropicObj`,
  `LinearProgramming.existsUnique_isMinOn_lpEntropicObj`, `LinearProgramming.lpOptVal`,
  `LinearProgramming.lpOptVal_def`, `LinearProgramming.lpOptVal_le_of_mem_convexHull`,
  `LinearProgramming.lpOptVertices`, `LinearProgramming.lpOptVertices_def`,
  `LinearProgramming.mem_lpOptVertices`, `LinearProgramming.lpOptVertices_nonempty`,
  `LinearProgramming.lpNonOptVertices`, `LinearProgramming.lpNonOptVertices_def`,
  `LinearProgramming.mem_lpNonOptVertices`, `LinearProgramming.lpVertexGap`,
  `LinearProgramming.lpVertexGap_def`, `LinearProgramming.lpVertexGap_pos`,
  `LinearProgramming.lpOptVal_add_lpVertexGap_le`,
  `LinearProgramming.exists_opt_nonOpt_split_of_mem_convexHull`,
  `LinearProgramming.entropicLP_l1_dist_to_optFace_le`,
  `LinearProgramming.entropicLP_l1_dist_to_unique_opt_le`,
  `LinearProgramming.entropicLP_l1_dist_to_optFace_le_gap`,
  `LinearProgramming.entropicLP_l1_dist_to_unique_opt_le_gap`.
- `LinearProgramming.boltzmann_isMinOn_simplexTwo`,
  `LinearProgramming.entropicLP_simplexTwo_witness`,
  `LinearProgramming.exists_basicSupport_witness_finThree`,
  `LinearProgramming.exists_nnz_witness_matrixTwo`.

## References

* Xun Tang, Michael Shavlovsky, Holakou Rahmanian, Tesi Xiao, Lexing Ying, *An efficient
  algorithm for entropic optimal transport under martingale-type constraints*, arXiv:2508.17641
  (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace LinearProgramming

/-! ### 1. Polyhedra Extreme Points & Minkowski–Carathéodory -/

section PolyhedronExtreme

section UniqueOptExtreme

variable {𝕜 E : Type*} [Ring 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
  [AddCommGroup E] [Module 𝕜 E]

/-- Any point of a set `S` that uniquely minimizes a linear functional `ℓ : Module.Dual 𝕜 E`
over `S` is an extreme point of `S`. -/
theorem mem_extremePoints_of_unique_isMinOn {S : Set E} {ℓ : Module.Dual 𝕜 E} {x : E}
    (hx : x ∈ S) (hmin : IsMinOn ℓ S x) (huniq : ∀ y ∈ S, IsMinOn ℓ S y → y = x) :
    x ∈ S.extremePoints 𝕜 := by
  refine mem_extremePoints_iff_left.mpr ⟨hx, fun x₁ hx₁ x₂ hx₂ hx_seg ↦ ?_⟩
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hx_seg
  have h1 : ℓ (a • x₁ + b • x₂) ≤ ℓ x₁ := hmin hx₁
  have h2 : ℓ (a • x₁ + b • x₂) ≤ ℓ x₂ := hmin hx₂
  have hlin : ℓ (a • x₁ + b • x₂) = a * ℓ x₁ + b * ℓ x₂ := by
    simp [map_add, map_smul, smul_eq_mul]
  have hid : a * ℓ (a • x₁ + b • x₂) + b * ℓ (a • x₁ + b • x₂) = ℓ (a • x₁ + b • x₂) := by
    rw [← add_mul, hab, one_mul]
  have heq1 : ℓ x₁ = ℓ (a • x₁ + b • x₂) := by
    by_contra hne
    have hlt : ℓ (a • x₁ + b • x₂) < ℓ x₁ := lt_of_le_of_ne h1 (Ne.symm hne)
    have hsum : a * ℓ (a • x₁ + b • x₂) + b * ℓ (a • x₁ + b • x₂) <
        a * ℓ x₁ + b * ℓ x₂ :=
      add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hlt ha)
        (mul_le_mul_of_nonneg_left h2 hb.le)
    rw [hid, ← hlin] at hsum
    exact lt_irrefl _ hsum
  refine huniq x₁ hx₁ fun z hz ↦ ?_
  rw [heq1]
  exact hmin hz

/-- Any point of a set `S` that uniquely maximizes a linear functional `ℓ : Module.Dual 𝕜 E`
over `S` is an extreme point of `S`. -/
theorem mem_extremePoints_of_unique_isMaxOn {S : Set E} {ℓ : Module.Dual 𝕜 E} {x : E}
    (hx : x ∈ S) (hmax : IsMaxOn ℓ S x) (huniq : ∀ y ∈ S, IsMaxOn ℓ S y → y = x) :
    x ∈ S.extremePoints 𝕜 := by
  refine mem_extremePoints_of_unique_isMinOn (ℓ := -ℓ) hx (fun z hz ↦ ?_) (fun y hy hymin ↦ ?_)
  · simpa [neg_le_neg_iff] using hmax hz
  · refine huniq y hy fun z hz ↦ ?_
    have hneg : (-ℓ) y ≤ (-ℓ) z := hymin hz
    simpa [neg_le_neg_iff] using hneg

end UniqueOptExtreme

section RealPolyhedron

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- In a finite-dimensional real normed space, every half-space polyhedron `TauCeti.polyhedron f c`
is topologically closed. -/
theorem isClosed_polyhedron (f : ι → Module.Dual ℝ E) (c : ι → ℝ) :
    IsClosed (TauCeti.polyhedron f c) := by
  have heq : TauCeti.polyhedron f c = ⋂ j : ι, {x : E | c j ≤ f j x} := by
    ext x
    simp [TauCeti.mem_polyhedron]
  rw [heq]
  exact isClosed_iInter fun j ↦
    isClosed_Ici.preimage (f j).continuous_of_finiteDimensional

/-- In a finite-dimensional real normed space, a bounded polyhedron `TauCeti.polyhedron f c`
is compact. -/
theorem isCompact_polyhedron {f : ι → Module.Dual ℝ E} {c : ι → ℝ}
    (hbdd : Bornology.IsBounded (TauCeti.polyhedron f c)) :
    IsCompact (TauCeti.polyhedron f c) :=
  Metric.isCompact_iff_isClosed_bounded.mpr ⟨isClosed_polyhedron f c, hbdd⟩

/-- **Polyhedral Minkowski–Carathéodory Theorem**: every bounded polyhedron
`TauCeti.polyhedron f c` in a finite-dimensional real normed space equals the convex hull of its
extreme points. -/
theorem convexHull_extremePoints_polyhedron {f : ι → Module.Dual ℝ E} {c : ι → ℝ}
    (hbdd : Bornology.IsBounded (TauCeti.polyhedron f c)) :
    convexHull ℝ ((TauCeti.polyhedron f c).extremePoints ℝ) = TauCeti.polyhedron f c :=
  (isCompact_polyhedron hbdd).convexHull_extremePoints TauCeti.convex_polyhedron

/-- Every bounded polyhedron cut out by finitely many half-spaces in a finite-dimensional real
normed space equals the convex hull of a finite `Finset` of its extreme points. -/
theorem exists_finset_extremePoints_polyhedron [Finite ι]
    {f : ι → Module.Dual ℝ E} {c : ι → ℝ}
    (hbdd : Bornology.IsBounded (TauCeti.polyhedron f c)) :
    ∃ V : Finset E, (V : Set E) = (TauCeti.polyhedron f c).extremePoints ℝ ∧
      convexHull ℝ (V : Set E) = TauCeti.polyhedron f c := by
  have hfin : ((TauCeti.polyhedron f c).extremePoints ℝ).Finite :=
    TauCeti.finite_extremePoints_polyhedron
  refine ⟨hfin.toFinset, hfin.coe_toFinset, ?_⟩
  rw [hfin.coe_toFinset]
  exact convexHull_extremePoints_polyhedron hbdd

end RealPolyhedron

end PolyhedronExtreme

/-! ### 2. Basic-Solution Support Bounds -/

section BasicSupportBound

section SubspaceBound

variable {𝕜 E ι : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [FiniteDimensional 𝕜 E] [Finite ι]

/-- **Rank–Nullity Basic-Solution Bound**: at any extreme point `x` of a polyhedron
`TauCeti.polyhedron f c`, if every active functional `f j` either vanishes on a subspace
`V₀ ≤ E` or lies in a dual subspace `S₀ ≤ Module.Dual 𝕜 E`, then
`Module.finrank 𝕜 V₀ ≤ Module.finrank 𝕜 S₀`. -/
theorem finrank_le_finrank_of_extremePoint_polyhedron
    {f : ι → Module.Dual 𝕜 E} {c : ι → 𝕜}
    (V₀ : Submodule 𝕜 E) (S₀ : Submodule 𝕜 (Module.Dual 𝕜 E)) {x : E}
    (hx : x ∈ (TauCeti.polyhedron f c).extremePoints 𝕜)
    (hact : ∀ j ∈ TauCeti.activeSet f c x, (∀ w ∈ V₀, f j w = 0) ∨ f j ∈ S₀) :
    Module.finrank 𝕜 V₀ ≤ Module.finrank 𝕜 S₀ := by
  let Φ : V₀ →ₗ[𝕜] Module.Dual 𝕜 S₀ :=
    { toFun := fun w ↦
        { toFun := fun ℓ ↦ ℓ.val w.val
          map_add' := fun ℓ₁ ℓ₂ ↦ rfl
          map_smul' := fun a ℓ ↦ rfl }
      map_add' := fun w₁ w₂ ↦ by
        ext ℓ
        exact map_add ℓ.val w₁.val w₂.val
      map_smul' := fun a w ↦ by
        ext ℓ
        exact map_smul ℓ.val a w.val }
  have hinj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    have hker : ∀ j ∈ TauCeti.activeSet f c x, f j w.val = 0 := by
      intro j hj
      rcases hact j hj with hzero | hS₀
      · exact hzero w.val w.property
      · have h0 : Φ w ⟨f j, hS₀⟩ = 0 := LinearMap.congr_fun hw ⟨f j, hS₀⟩
        exact h0
    exact Subtype.ext ((TauCeti.mem_extremePoints_polyhedron_iff.mp hx).2 w.val hker)
  have h1 := LinearMap.finrank_le_finrank_of_injective hinj
  exact h1.trans (@Subspace.dual_finrank_eq 𝕜 S₀ _ _ _).le

end SubspaceBound

section CoordinateAndMatrixBound

variable {𝕜 α m n ι : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [Finite ι]

/-- **Coordinate Basic-Solution Support Bound**: at any extreme point `x` of a polyhedron in
`α → 𝕜` (`[Finite α]`), if every active constraint either vanishes on all vectors supported inside
`Function.support x` or lies in `S₀`, then `(Function.support x).ncard ≤ Module.finrank 𝕜 S₀`. -/
theorem ncard_support_le_finrank_of_extremePoint_polyhedron [Finite α]
    {f : ι → Module.Dual 𝕜 (α → 𝕜)} {c : ι → 𝕜}
    (S₀ : Submodule 𝕜 (Module.Dual 𝕜 (α → 𝕜))) {x : α → 𝕜}
    (hx : x ∈ (TauCeti.polyhedron f c).extremePoints 𝕜)
    (hact : ∀ j ∈ TauCeti.activeSet f c x,
      (∀ w : α → 𝕜, (∀ a, x a = 0 → w a = 0) → f j w = 0) ∨ f j ∈ S₀) :
    (Function.support x).ncard ≤ Module.finrank 𝕜 S₀ := by
  classical
  have _inst : Fintype α := Fintype.ofFinite α
  let V₀ : Submodule 𝕜 (α → 𝕜) :=
    { carrier := {w : α → 𝕜 | ∀ a, x a = 0 → w a = 0}
      zero_mem' := fun _ _ ↦ rfl
      add_mem' := fun {u v} hu hv a ha ↦ by simp [hu a ha, hv a ha]
      smul_mem' := fun a {u} hu k hk ↦ by simp [hu k hk] }
  let e : V₀ ≃ₗ[𝕜] (Function.support x → 𝕜) :=
    { toFun := fun w a ↦ w.val a.val
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun g ↦
        ⟨fun a ↦ if h : a ∈ Function.support x then g ⟨a, h⟩ else 0,
          fun a ha ↦ by simp [Function.mem_support, ha]⟩
      left_inv := fun w ↦ by
        apply Subtype.ext
        ext a
        by_cases ha : a ∈ Function.support x
        · simp [ha]
        · have hx0 : x a = 0 := by simpa [Function.mem_support] using ha
          simp [ha, w.property a hx0]
      right_inv := fun g ↦ by
        ext ⟨a, ha⟩
        simp [ha] }
  have hdim : (Function.support x).ncard = Module.finrank 𝕜 V₀ := by
    rw [e.finrank_eq, Module.finrank_fintype_fun_eq_card, Set.fintypeCard_eq_ncard]
  rw [hdim]
  exact finrank_le_finrank_of_extremePoint_polyhedron V₀ S₀ hx fun j hj ↦
    hact j hj

/-- **Matrix Basic-Solution Sparsity Bound**: at any extreme matrix `x` of a polyhedron in
`Matrix m n 𝕜` (`[Finite m] [Finite n]`), if every active constraint either vanishes on
matrices supported in `x.sparsityPattern` or lies in `S₀`, then
`x.nnz ≤ Module.finrank 𝕜 S₀`. -/
theorem nnz_le_finrank_of_extremePoint_polyhedron [Finite m] [Finite n]
    {f : ι → Module.Dual 𝕜 (Matrix m n 𝕜)} {c : ι → 𝕜}
    (S₀ : Submodule 𝕜 (Module.Dual 𝕜 (Matrix m n 𝕜))) {x : Matrix m n 𝕜}
    (hx : x ∈ (TauCeti.polyhedron f c).extremePoints 𝕜)
    (hact : ∀ j ∈ TauCeti.activeSet f c x,
      (∀ w : Matrix m n 𝕜, (∀ i j', x i j' = 0 → w i j' = 0) → f j w = 0) ∨ f j ∈ S₀) :
    x.nnz ≤ Module.finrank 𝕜 S₀ := by
  classical
  have _im : Fintype m := Fintype.ofFinite m
  have _in : Fintype n := Fintype.ofFinite n
  let V₀ : Submodule 𝕜 (Matrix m n 𝕜) := Matrix.sparsitySubmodule 𝕜 x.sparsityPattern
  have hdim : x.nnz = Module.finrank 𝕜 V₀ := by
    rw [Matrix.nnz_def, Matrix.finrank_sparsitySubmodule 𝕜 x.sparsityPattern]
  rw [hdim]
  refine finrank_le_finrank_of_extremePoint_polyhedron V₀ S₀ hx fun j hj ↦ ?_
  rcases hact j hj with hzero | hS₀
  · left
    intro w hw
    refine hzero w fun i j' hx0 ↦ ?_
    exact (Matrix.mem_sparsitySubmodule_iff.mp hw) i j'
      (by simpa [Matrix.mem_sparsityPattern_iff] using hx0)
  · exact Or.inr hS₀

end CoordinateAndMatrixBound

end BasicSupportBound

/-! ### 3. Coordinate Negative Entropy & Splitting Inequalities -/

section NonnegOrthant

variable {ι : Type*}

private lemma convex_nonnegOrthant : Convex ℝ {z : ι → ℝ | ∀ i, 0 ≤ z i} := by
  intro x hx y hy a b ha hb _ i
  exact add_nonneg (mul_nonneg ha (hx i)) (mul_nonneg hb (hy i))

private lemma forall_nonneg_of_mem_convexHull {V : Finset (ι → ℝ)}
    (hV_nn : ∀ v ∈ V, ∀ i, 0 ≤ v i) {z : ι → ℝ} (hz : z ∈ convexHull ℝ (V : Set (ι → ℝ))) :
    ∀ i, 0 ≤ z i :=
  convexHull_min (fun v hv ↦ hV_nn v hv) convex_nonnegOrthant hz

end NonnegOrthant

section CoordinateNegEntropy

variable {ι : Type*} [Fintype ι]

/-- Coordinate negative entropy $H(z) = \sum_i z_i \log z_i$ on `ι → ℝ`, using the continuous
convention `0 * Real.log 0 = 0`. -/
noncomputable def lpNegEntropy (z : ι → ℝ) : ℝ :=
  ∑ i, z i * Real.log (z i)

/-- Definitional equality for `lpNegEntropy`. -/
theorem lpNegEntropy_def (z : ι → ℝ) :
    lpNegEntropy z = ∑ i, z i * Real.log (z i) :=
  rfl

@[simp, grind =]
theorem lpNegEntropy_zero : lpNegEntropy (0 : ι → ℝ) = 0 := by
  simp [lpNegEntropy_def]

/-- `lpNegEntropy` is continuous on `ι → ℝ`. -/
@[fun_prop]
theorem continuous_lpNegEntropy : Continuous (lpNegEntropy : (ι → ℝ) → ℝ) := by
  rw [funext lpNegEntropy_def]
  exact continuous_finsetSum Finset.univ fun i _ ↦
    Real.continuous_mul_log.comp (continuous_apply i)

/-- `lpNegEntropy` is convex on the nonnegative orthant `{z : ι → ℝ | ∀ i, 0 ≤ z i}`. -/
theorem convexOn_lpNegEntropy :
    ConvexOn ℝ {z : ι → ℝ | ∀ i, 0 ≤ z i} lpNegEntropy := by
  refine ⟨convex_nonnegOrthant, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [lpNegEntropy_def, Pi.smul_apply, Pi.add_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simpa [smul_eq_mul] using Real.convexOn_mul_log.2 (hx i) (hy i) ha hb hab

/-- `lpNegEntropy` is strictly convex on the nonnegative orthant `{z : ι → ℝ | ∀ i, 0 ≤ z i}`. -/
theorem strictConvexOn_lpNegEntropy :
    StrictConvexOn ℝ {z : ι → ℝ | ∀ i, 0 ≤ z i} lpNegEntropy := by
  refine ⟨convex_nonnegOrthant, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : ι, x i₀ ≠ y i₀ := by
    by_contra hcon
    push Not at hcon
    exact hxy (funext hcon)
  simp only [lpNegEntropy_def, Pi.smul_apply, Pi.add_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
  · simpa [smul_eq_mul] using Real.convexOn_mul_log.2 (hx i) (hy i) ha.le hb.le hab
  · simpa [smul_eq_mul] using Real.strictConvexOn_mul_log.2 (hx i₀) (hy i₀) hi₀ ha hb hab

end CoordinateNegEntropy

section SplittingInequalities

variable {ι : Type*} [Fintype ι]

/-- **Coordinate entropy convex-combination lower bound**: for `z₁, z₂ ≥ 0` and `α ∈ (0, 1)`,
`lpNegEntropy ((1 - α) • z₁ + α • z₂)` is bounded below by
`(1 - α) * lpNegEntropy z₁ + α * lpNegEntropy z₂ + (1 - α) * log (1 - α) * (∑ i, z₁ i) +`
`α * log α * (∑ i, z₂ i)`. -/
theorem lpNegEntropy_combo_ge {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    {z₁ z₂ : ι → ℝ} (hz₁ : ∀ i, 0 ≤ z₁ i) (hz₂ : ∀ i, 0 ≤ z₂ i) :
    (1 - α) * lpNegEntropy z₁ + α * lpNegEntropy z₂ +
      (1 - α) * Real.log (1 - α) * (∑ i, z₁ i) + α * Real.log α * (∑ i, z₂ i) ≤
      lpNegEntropy ((1 - α) • z₁ + α • z₂) := by
  have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα₁.le
  simp only [lpNegEntropy_def, Finset.mul_sum, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hsum :
      ∑ i, ((1 - α) * (z₁ i * Real.log (z₁ i))) +
        ∑ i, (α * (z₂ i * Real.log (z₂ i))) +
        ∑ i, ((1 - α) * Real.log (1 - α) * z₁ i) +
        ∑ i, (α * Real.log α * z₂ i) =
      ∑ i, ((1 - α) * z₁ i * Real.log ((1 - α) * z₁ i) +
        (α * z₂ i) * Real.log (α * z₂ i)) := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.mul_log_mul, Real.mul_log_mul]
    ring
  rw [hsum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hsub := Real.negMulLog_add_le
    (mul_nonneg h1α (hz₁ i)) (mul_nonneg hα₀.le (hz₂ i))
  simp only [Real.negMulLog_def] at hsub
  linarith

/-- **Weed's entropic splitting upper bound**: for `z₁, z₂ ≥ 0` and `α ∈ (0, 1)`,
`lpNegEntropy z₁ - lpNegEntropy ((1 - α) • z₁ + α • z₂)` is bounded above by
`α * (lpNegEntropy z₁ - lpNegEntropy z₂) + α * (∑ i, z₁ i) + α * Real.log (1 / α) * (∑ i, z₂ i)`. -/
theorem lpNegEntropy_sub_combo_le {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    {z₁ z₂ : ι → ℝ} (hz₁ : ∀ i, 0 ≤ z₁ i) (hz₂ : ∀ i, 0 ≤ z₂ i) :
    lpNegEntropy z₁ - lpNegEntropy ((1 - α) • z₁ + α • z₂) ≤
      α * (lpNegEntropy z₁ - lpNegEntropy z₂) + α * (∑ i, z₁ i) +
        α * Real.log (1 / α) * (∑ i, z₂ i) := by
  have hcombo := lpNegEntropy_combo_ge hα₀ hα₁ hz₁ hz₂
  have hsum1 : 0 ≤ ∑ i, z₁ i := Finset.sum_nonneg fun i _ ↦ hz₁ i
  have hneg_one_sub : -(1 - α) * Real.log (1 - α) ≤ α := by
    have hneg := Real.negMulLog_le_one_sub_self (sub_nonneg.mpr hα₁.le)
    rw [Real.negMulLog_def] at hneg
    linarith
  have hlog_sub : -(1 - α) * Real.log (1 - α) * (∑ i, z₁ i) ≤ α * (∑ i, z₁ i) :=
    mul_le_mul_of_nonneg_right hneg_one_sub hsum1
  have hlog_inv : α * Real.log (1 / α) * (∑ i, z₂ i) = -(α * Real.log α * (∑ i, z₂ i)) := by
    rw [one_div, Real.log_inv]
    ring
  linarith

end SplittingInequalities

/-! ### 4. Entropic LP Objective, Optimal Face, and Weed (2018) Convergence -/

section EntropicLP

variable {ι : Type*} [Fintype ι]

/-- The entropically regularized linear programming objective
$f_\eta(z) = \langle c, z \rangle + \eta^{-1} H(z)$ on `ι → ℝ`. -/
noncomputable def lpEntropicObj (c : ι → ℝ) (η : ℝ) (z : ι → ℝ) : ℝ :=
  (∑ i, c i * z i) + η⁻¹ * lpNegEntropy z

/-- Definitional equality for `lpEntropicObj`. -/
theorem lpEntropicObj_def (c : ι → ℝ) (η : ℝ) (z : ι → ℝ) :
    lpEntropicObj c η z = (∑ i, c i * z i) + η⁻¹ * lpNegEntropy z :=
  rfl

/-- `lpEntropicObj c η` is continuous on `ι → ℝ`. -/
@[fun_prop]
theorem continuous_lpEntropicObj (c : ι → ℝ) (η : ℝ) :
    Continuous (lpEntropicObj c η) := by
  rw [funext (lpEntropicObj_def c η)]
  have hlin : Continuous fun z : ι → ℝ ↦ ∑ i, c i * z i :=
    continuous_finsetSum Finset.univ fun i _ ↦ continuous_const.mul (continuous_apply i)
  have hent : Continuous fun z : ι → ℝ ↦ η⁻¹ * lpNegEntropy z :=
    continuous_const.mul continuous_lpNegEntropy
  exact hlin.add hent

private lemma dotProduct_smul_add (c x y : ι → ℝ) (a b : ℝ) :
    ∑ i, c i * (a • x + b • y) i = a * (∑ i, c i * x i) + b * (∑ i, c i * y i) := by
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
    Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- For `0 < η`, `lpEntropicObj c η` is strictly convex on `{z : ι → ℝ | ∀ i, 0 ≤ z i}`. -/
theorem strictConvexOn_lpEntropicObj (c : ι → ℝ) {η : ℝ} (hη : 0 < η) :
    StrictConvexOn ℝ {z : ι → ℝ | ∀ i, 0 ≤ z i} (lpEntropicObj c η) := by
  refine ⟨convex_nonnegOrthant, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  have hlin := dotProduct_smul_add c x y a b
  have hent := mul_lt_mul_of_pos_left (strictConvexOn_lpNegEntropy.2 hx hy hxy ha hb hab)
    (inv_pos.mpr hη)
  simp only [smul_eq_mul] at hent
  simp only [lpEntropicObj_def, smul_eq_mul, hlin]
  linarith

/-- On any nonempty compact convex subset `Q ⊆ {z : ι → ℝ | ∀ i, 0 ≤ z i}` and for `0 < η`,
`lpEntropicObj c η` admits a unique global minimizer in `Q`. -/
theorem existsUnique_isMinOn_lpEntropicObj (c : ι → ℝ) {η : ℝ} (hη : 0 < η)
    {Q : Set (ι → ℝ)} (hQ_ne : Q.Nonempty) (hQ_comp : IsCompact Q) (hQ_conv : Convex ℝ Q)
    (hQ_sub : Q ⊆ {z : ι → ℝ | ∀ i, 0 ≤ z i}) :
    ∃! z, z ∈ Q ∧ IsMinOn (lpEntropicObj c η) Q z := by
  obtain ⟨z₀, hz₀_mem, hz₀_min⟩ :=
    hQ_comp.exists_isMinOn hQ_ne (continuous_lpEntropicObj c η).continuousOn
  have hstrict : StrictConvexOn ℝ Q (lpEntropicObj c η) :=
    (strictConvexOn_lpEntropicObj c hη).subset hQ_sub hQ_conv
  exact ⟨z₀, ⟨hz₀_mem, hz₀_min⟩, fun y ⟨hy_mem, hy_min⟩ ↦
    hstrict.eq_of_isMinOn hy_min hz₀_min hy_mem hz₀_mem⟩

/-- The LP optimal objective value over a nonempty finite vertex set `V : Finset (ι → ℝ)`. -/
noncomputable def lpOptVal (V : Finset (ι → ℝ)) (hV : V.Nonempty) (c : ι → ℝ) : ℝ :=
  V.inf' hV fun v ↦ ∑ i, c i * v i

/-- Definitional equality for `lpOptVal`. -/
theorem lpOptVal_def (V : Finset (ι → ℝ)) (hV : V.Nonempty) (c : ι → ℝ) :
    lpOptVal V hV c = V.inf' hV fun v ↦ ∑ i, c i * v i :=
  rfl

/-- Every vertex `v ∈ V` has linear objective at least `lpOptVal V hV c`. -/
theorem lpOptVal_le_of_mem {V : Finset (ι → ℝ)} {hV : V.Nonempty} {c v : ι → ℝ} (hv : v ∈ V) :
    lpOptVal V hV c ≤ ∑ i, c i * v i := by
  rw [lpOptVal_def]
  exact Finset.inf'_le _ hv

/-- Every point `z ∈ convexHull ℝ (V : Set (ι → ℝ))` has linear objective at least
`lpOptVal V hV c`. -/
theorem lpOptVal_le_of_mem_convexHull {V : Finset (ι → ℝ)} {hV : V.Nonempty} {c z : ι → ℝ}
    (hz : z ∈ convexHull ℝ (V : Set (ι → ℝ))) :
    lpOptVal V hV c ≤ ∑ i, c i * z i := by
  have hconv : Convex ℝ {x : ι → ℝ | lpOptVal V hV c ≤ ∑ i, c i * x i} := by
    intro x hx y hy a b ha hb hab
    simp only [Set.mem_ofPred_eq, dotProduct_smul_add c x y a b]
    calc
      lpOptVal V hV c = a * lpOptVal V hV c + b * lpOptVal V hV c := by
        rw [← add_mul, hab, one_mul]
      _ ≤ a * (∑ i, c i * x i) + b * (∑ i, c i * y i) :=
        add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
  exact convexHull_min (fun _ hv ↦ lpOptVal_le_of_mem hv) hconv hz

/-- The `Finset` of optimal vertices in `V` attaining `lpOptVal V hV c`. -/
noncomputable def lpOptVertices (V : Finset (ι → ℝ)) (hV : V.Nonempty) (c : ι → ℝ) :
    Finset (ι → ℝ) := by
  classical exact V.filter fun v ↦ ∑ i, c i * v i = lpOptVal V hV c

/-- Membership criterion for `lpOptVertices`. -/
@[simp, grind =]
theorem mem_lpOptVertices {V : Finset (ι → ℝ)} {hV : V.Nonempty} {c v : ι → ℝ} :
    v ∈ lpOptVertices V hV c ↔ v ∈ V ∧ ∑ i, c i * v i = lpOptVal V hV c := by
  classical simp [lpOptVertices]

/-- Set-level characterization of `lpOptVertices`. -/
theorem lpOptVertices_def (V : Finset (ι → ℝ)) (hV : V.Nonempty) (c : ι → ℝ) :
    (lpOptVertices V hV c : Set (ι → ℝ)) =
      {v ∈ (V : Set (ι → ℝ)) | ∑ i, c i * v i = lpOptVal V hV c} := by
  ext v
  simp

/-- The optimal vertex set `lpOptVertices V hV c` is nonempty whenever `V` is nonempty. -/
theorem lpOptVertices_nonempty (V : Finset (ι → ℝ)) (hV : V.Nonempty) (c : ι → ℝ) :
    (lpOptVertices V hV c).Nonempty := by
  obtain ⟨v, hv_mem, hv_eq⟩ := Finset.exists_mem_eq_inf' hV (fun w ↦ ∑ i, c i * w i)
  exact ⟨v, mem_lpOptVertices.mpr ⟨hv_mem, hv_eq.symm⟩⟩

/-- The `Finset` of non-optimal vertices in `V` strictly exceeding `lpOptVal V hV c`. -/
noncomputable def lpNonOptVertices (V : Finset (ι → ℝ)) (hV : V.Nonempty) (c : ι → ℝ) :
    Finset (ι → ℝ) := by
  classical exact V.filter fun v ↦ ∑ i, c i * v i ≠ lpOptVal V hV c

/-- Membership criterion for `lpNonOptVertices`. -/
@[simp, grind =]
theorem mem_lpNonOptVertices {V : Finset (ι → ℝ)} {hV : V.Nonempty} {c v : ι → ℝ} :
    v ∈ lpNonOptVertices V hV c ↔ v ∈ V ∧ ∑ i, c i * v i ≠ lpOptVal V hV c := by
  classical simp [lpNonOptVertices]

/-- Set-level characterization of `lpNonOptVertices`. -/
theorem lpNonOptVertices_def (V : Finset (ι → ℝ)) (hV : V.Nonempty) (c : ι → ℝ) :
    (lpNonOptVertices V hV c : Set (ι → ℝ)) =
      {v ∈ (V : Set (ι → ℝ)) | ∑ i, c i * v i ≠ lpOptVal V hV c} := by
  ext v
  simp

/-- The vertex optimality gap `Δ` between optimal and non-optimal vertices of `V`. -/
noncomputable def lpVertexGap (V : Finset (ι → ℝ)) (hV : V.Nonempty) (c : ι → ℝ)
    (hno : (lpNonOptVertices V hV c).Nonempty) : ℝ :=
  (lpNonOptVertices V hV c).inf' hno (fun v ↦ ∑ i, c i * v i) - lpOptVal V hV c

/-- Definitional equality for `lpVertexGap`. -/
theorem lpVertexGap_def (V : Finset (ι → ℝ)) (hV : V.Nonempty) (c : ι → ℝ)
    (hno : (lpNonOptVertices V hV c).Nonempty) :
    lpVertexGap V hV c hno =
      (lpNonOptVertices V hV c).inf' hno (fun v ↦ ∑ i, c i * v i) - lpOptVal V hV c :=
  rfl

/-- When `lpNonOptVertices V hV c` is nonempty, the vertex optimality gap is strictly positive. -/
theorem lpVertexGap_pos (V : Finset (ι → ℝ)) (hV : V.Nonempty) (c : ι → ℝ)
    (hno : (lpNonOptVertices V hV c).Nonempty) :
    0 < lpVertexGap V hV c hno := by
  obtain ⟨v, hv_mem, hv_eq⟩ := Finset.exists_mem_eq_inf' hno (fun w ↦ ∑ i, c i * w i)
  have hv := mem_lpNonOptVertices.mp hv_mem
  have hle : lpOptVal V hV c ≤ ∑ i, c i * v i := lpOptVal_le_of_mem hv.1
  have hlt : lpOptVal V hV c < ∑ i, c i * v i := lt_of_le_of_ne hle hv.2.symm
  rw [lpVertexGap_def, hv_eq]
  linarith

/-- Every non-optimal vertex exceeds `lpOptVal V hV c` by at least `lpVertexGap V hV c hno`. -/
theorem lpOptVal_add_lpVertexGap_le (V : Finset (ι → ℝ)) (hV : V.Nonempty) (c : ι → ℝ)
    (hno : (lpNonOptVertices V hV c).Nonempty) {v : ι → ℝ} (hv : v ∈ lpNonOptVertices V hV c) :
    lpOptVal V hV c + lpVertexGap V hV c hno ≤ ∑ i, c i * v i := by
  have hinf := Finset.inf'_le (fun w : ι → ℝ ↦ ∑ i, c i * w i) hv
  rw [lpVertexGap_def]
  linarith

/-- Any point `z ∈ convexHull ℝ (V : Set (ι → ℝ))` either belongs to the optimal face
`convexHull ℝ (lpOptVertices V hV c : Set (ι → ℝ))` or decomposes as
`(1 - α) • zO + α • zN` with `0 < α ≤ 1`, `zO` in the optimal face, and `zN` in the convex
hull of `lpNonOptVertices V hV c`. -/
theorem exists_opt_nonOpt_split_of_mem_convexHull {V : Finset (ι → ℝ)} (hV : V.Nonempty)
    (c : ι → ℝ) {z : ι → ℝ} (hz : z ∈ convexHull ℝ (V : Set (ι → ℝ))) :
    z ∈ convexHull ℝ (lpOptVertices V hV c : Set (ι → ℝ)) ∨
      ∃ α : ℝ, 0 < α ∧ α ≤ 1 ∧
        ∃ zO ∈ convexHull ℝ (lpOptVertices V hV c : Set (ι → ℝ)),
        ∃ zN ∈ convexHull ℝ (lpNonOptVertices V hV c : Set (ι → ℝ)),
        (1 - α) • zO + α • zN = z := by
  by_cases hno : (lpNonOptVertices V hV c).Nonempty
  · have hV_eq : (V : Set (ι → ℝ)) =
        (lpOptVertices V hV c : Set (ι → ℝ)) ∪ (lpNonOptVertices V hV c : Set (ι → ℝ)) := by
      ext v
      simp only [Finset.mem_coe, Set.mem_union, mem_lpOptVertices, mem_lpNonOptVertices]
      tauto
    have hz_join : z ∈ convexJoin ℝ (convexHull ℝ (lpOptVertices V hV c : Set (ι → ℝ)))
        (convexHull ℝ (lpNonOptVertices V hV c : Set (ι → ℝ))) := by
      rw [← convexHull_union (Finset.coe_nonempty.mpr (lpOptVertices_nonempty V hV c))
        (Finset.coe_nonempty.mpr hno), ← hV_eq]
      exact hz
    obtain ⟨zO, hzO, zN, hzN, a, b, ha, hb, hab, rfl⟩ := mem_convexJoin.mp hz_join
    rcases hb.eq_or_lt with rfl | hb_pos
    · left
      have ha1 : a = 1 := by linarith
      simpa [ha1] using hzO
    · right
      refine ⟨b, hb_pos, by linarith, zO, hzO, zN, hzN, ?_⟩
      rw [show 1 - b = a by linarith]
  · left
    have hV_sub : (V : Set (ι → ℝ)) ⊆ (lpOptVertices V hV c : Set (ι → ℝ)) := by
      intro v hv
      by_contra hv_not
      have hne : ∑ i, c i * v i ≠ lpOptVal V hV c := fun heq ↦
        hv_not (Finset.mem_coe.mpr (mem_lpOptVertices.mpr ⟨hv, heq⟩))
      exact hno ⟨v, mem_lpNonOptVertices.mpr ⟨hv, hne⟩⟩
    exact convexHull_mono hV_sub hz

private lemma sum_le_of_mem_convexHull {V : Finset (ι → ℝ)} {R₁ : ℝ}
    (hR₁ : ∀ v ∈ V, ∑ i, v i ≤ R₁) {z : ι → ℝ} (hz : z ∈ convexHull ℝ (V : Set (ι → ℝ))) :
    ∑ i, z i ≤ R₁ := by
  have hconv : Convex ℝ {x : ι → ℝ | ∑ i, x i ≤ R₁} := by
    intro x hx y hy a b ha hb hab
    have hsum : ∑ i, (a * x i + b * y i) = a * (∑ i, x i) + b * (∑ i, y i) := by
      simp only [Finset.sum_add_distrib, Finset.mul_sum]
    simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hsum]
    calc
      a * (∑ i, x i) + b * (∑ i, y i) ≤ a * R₁ + b * R₁ :=
        add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
      _ = R₁ := by rw [← add_mul, hab, one_mul]
  exact convexHull_min (fun v hv ↦ hR₁ v hv) hconv hz

private lemma dotProduct_eq_lpOptVal_of_mem_convexHull {V : Finset (ι → ℝ)} (hV : V.Nonempty)
    {c : ι → ℝ} {z : ι → ℝ} (hz : z ∈ convexHull ℝ (lpOptVertices V hV c : Set (ι → ℝ))) :
    ∑ i, c i * z i = lpOptVal V hV c := by
  have hconv : Convex ℝ {x : ι → ℝ | ∑ i, c i * x i = lpOptVal V hV c} := by
    intro x hx y hy a b _ _ hab
    simp only [Set.mem_ofPred_eq, dotProduct_smul_add c x y a b]
    rw [hx, hy, ← add_mul, hab, one_mul]
  exact convexHull_min (fun _ hv ↦ (mem_lpOptVertices.mp hv).2) hconv hz

private lemma lpOptVal_add_le_of_mem_convexHull_nonOpt {V : Finset (ι → ℝ)} (hV : V.Nonempty)
    {c : ι → ℝ} {Δ : ℝ}
    (hΔ : ∀ v ∈ V, ∑ i, c i * v i ≠ lpOptVal V hV c → lpOptVal V hV c + Δ ≤ ∑ i, c i * v i)
    {z : ι → ℝ} (hz : z ∈ convexHull ℝ (lpNonOptVertices V hV c : Set (ι → ℝ))) :
    lpOptVal V hV c + Δ ≤ ∑ i, c i * z i := by
  have hconv : Convex ℝ {x : ι → ℝ | lpOptVal V hV c + Δ ≤ ∑ i, c i * x i} := by
    intro x hx y hy a b ha hb hab
    simp only [Set.mem_ofPred_eq, dotProduct_smul_add c x y a b]
    calc
      lpOptVal V hV c + Δ = a * (lpOptVal V hV c + Δ) + b * (lpOptVal V hV c + Δ) := by
        rw [← add_mul, hab, one_mul]
      _ ≤ a * (∑ i, c i * x i) + b * (∑ i, c i * y i) :=
        add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
  exact convexHull_min (fun _ hv ↦
    let hv' := mem_lpNonOptVertices.mp hv
    hΔ _ hv'.1 hv'.2) hconv hz

/-- **Weed's (2018) Entropic LP $\ell_1$-Exponential Convergence Theorem (Theorem 5)**:
if `V` is a nonempty finite set of nonnegative vertices with $\ell_1$ bound `R₁ > 0`, entropy
oscillation bound `R_H`, and optimality gap constant `Δ`, then any minimizer `z_η` of
`lpEntropicObj c η` over `convexHull ℝ (V : Set (ι → ℝ))` lies within $\ell_1$ distance
`2 * R₁ * Real.exp (-η * Δ / R₁ + 1 + R_H / R₁)` of some point `zStar` in the optimal face. -/
theorem entropicLP_l1_dist_to_optFace_le
    {V : Finset (ι → ℝ)} (hV : V.Nonempty) (hV_nn : ∀ v ∈ V, ∀ i, 0 ≤ v i)
    (c : ι → ℝ) {R₁ R_H Δ η : ℝ} (hR₁_pos : 0 < R₁)
    (hR₁ : ∀ v ∈ V, ∑ i, v i ≤ R₁)
    (hR_H : ∀ x ∈ convexHull ℝ (V : Set (ι → ℝ)), ∀ y ∈ convexHull ℝ (V : Set (ι → ℝ)),
      lpNegEntropy x - lpNegEntropy y ≤ R_H)
    (hΔ : ∀ v ∈ V, ∑ i, c i * v i ≠ lpOptVal V hV c → lpOptVal V hV c + Δ ≤ ∑ i, c i * v i)
    (hη : 0 < η) {z_η : ι → ℝ}
    (hz_mem : z_η ∈ convexHull ℝ (V : Set (ι → ℝ)))
    (hz_min : IsMinOn (lpEntropicObj c η) (convexHull ℝ (V : Set (ι → ℝ))) z_η) :
    ∃ zStar ∈ convexHull ℝ (lpOptVertices V hV c : Set (ι → ℝ)),
      ∑ i, |z_η i - zStar i| ≤ 2 * R₁ * Real.exp (-η * Δ / R₁ + 1 + R_H / R₁) := by
  rcases exists_opt_nonOpt_split_of_mem_convexHull hV c hz_mem with hface | hsplit
  · refine ⟨z_η, hface, ?_⟩
    simp only [sub_self, abs_zero, Finset.sum_const_zero]
    positivity
  · obtain ⟨α, hα_pos, hα_le, zO, hzO, zN, hzN, hz_eq⟩ := hsplit
    refine ⟨zO, hzO, ?_⟩
    have hzO_mem : zO ∈ convexHull ℝ (V : Set (ι → ℝ)) :=
      convexHull_mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)) hzO
    have hzN_mem : zN ∈ convexHull ℝ (V : Set (ι → ℝ)) :=
      convexHull_mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)) hzN
    have hzO_nn : ∀ i, 0 ≤ zO i := forall_nonneg_of_mem_convexHull hV_nn hzO_mem
    have hzN_nn : ∀ i, 0 ≤ zN i := forall_nonneg_of_mem_convexHull hV_nn hzN_mem
    have hzO_sum : ∑ i, zO i ≤ R₁ := sum_le_of_mem_convexHull hR₁ hzO_mem
    have hzN_sum : ∑ i, zN i ≤ R₁ := sum_le_of_mem_convexHull hR₁ hzN_mem
    have hl1_le : ∑ i, |z_η i - zO i| ≤ 2 * R₁ * α := by
      have hdiff : ∀ i, |z_η i - zO i| ≤ α * (zN i + zO i) := fun i ↦ by
        have hcoord : z_η i - zO i = α * (zN i - zO i) := by
          have := congrFun hz_eq i
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
          linarith
        rw [hcoord, abs_mul, abs_of_pos hα_pos]
        refine mul_le_mul_of_nonneg_left ?_ hα_pos.le
        exact (abs_sub (zN i) (zO i)).trans
          (by rw [abs_of_nonneg (hzN_nn i), abs_of_nonneg (hzO_nn i)])
      calc
        ∑ i, |z_η i - zO i| ≤ ∑ i, α * (zN i + zO i) := Finset.sum_le_sum fun i _ ↦ hdiff i
        _ = α * ((∑ i, zN i) + (∑ i, zO i)) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
        _ ≤ α * (R₁ + R₁) := mul_le_mul_of_nonneg_left (add_le_add hzN_sum hzO_sum) hα_pos.le
        _ = 2 * R₁ * α := by ring
    have hcO : ∑ i, c i * zO i = lpOptVal V hV c :=
      dotProduct_eq_lpOptVal_of_mem_convexHull hV hzO
    have hcN : lpOptVal V hV c + Δ ≤ ∑ i, c i * zN i :=
      lpOptVal_add_le_of_mem_convexHull_nonOpt hV hΔ hzN
    have hopt_le : lpEntropicObj c η z_η ≤ lpEntropicObj c η zO := hz_min hzO_mem
    have hlin_gap : α * Δ ≤ (∑ i, c i * z_η i) - (∑ i, c i * zO i) := by
      have hlin_eq : (∑ i, c i * z_η i) - (∑ i, c i * zO i) =
          α * ((∑ i, c i * zN i) - (∑ i, c i * zO i)) := by
        have hsum_eq : ∑ i, c i * z_η i =
            (1 - α) * (∑ i, c i * zO i) + α * (∑ i, c i * zN i) := by
          rw [← hz_eq, dotProduct_smul_add]
        linarith
      rw [hlin_eq]
      exact mul_le_mul_of_nonneg_left (by linarith) hα_pos.le
    have hent_gap : α * Δ ≤ η⁻¹ * (lpNegEntropy zO - lpNegEntropy z_η) := by
      rw [lpEntropicObj_def, lpEntropicObj_def] at hopt_le
      linarith
    have hα_exp : α ≤ Real.exp (-η * Δ / R₁ + 1 + R_H / R₁) := by
      rcases hα_le.eq_or_lt with rfl | hα_lt
      · have hΔ_le : Δ ≤ η⁻¹ * R_H := hent_gap.trans' (by simp) |>.trans <|
          mul_le_mul_of_nonneg_left (hR_H zO hzO_mem z_η hz_mem) (inv_nonneg.mpr hη.le)
        have hηΔ : η * Δ ≤ R_H := by
          have := mul_le_mul_of_nonneg_left hΔ_le hη.le
          rwa [mul_inv_cancel_left₀ hη.ne'] at this
        have hexp_arg : 0 ≤ -η * Δ / R₁ + 1 + R_H / R₁ := by
          have hdiv : η * Δ / R₁ ≤ R_H / R₁ := div_le_div_of_nonneg_right hηΔ hR₁_pos.le
          linarith [show -η * Δ / R₁ = -(η * Δ / R₁) by ring]
        simpa using Real.one_le_exp hexp_arg
      · have hsplit_ent : lpNegEntropy zO - lpNegEntropy z_η ≤
            α * (lpNegEntropy zO - lpNegEntropy zN) + α * (∑ i, zO i) +
              α * Real.log (1 / α) * (∑ i, zN i) := by
          simpa only [hz_eq] using lpNegEntropy_sub_combo_le hα_pos hα_lt hzO_nn hzN_nn
        have hlog_inv_pos : 0 < Real.log (1 / α) :=
          Real.log_pos ((one_lt_div hα_pos).mpr hα_lt)
        have hbound_ent : lpNegEntropy zO - lpNegEntropy z_η ≤
            α * R_H + α * R₁ + α * Real.log (1 / α) * R₁ := by
          refine hsplit_ent.trans (add_le_add (add_le_add ?_ ?_) ?_)
          · exact mul_le_mul_of_nonneg_left (hR_H zO hzO_mem zN hzN_mem) hα_pos.le
          · exact mul_le_mul_of_nonneg_left hzO_sum hα_pos.le
          · exact mul_le_mul_of_nonneg_left hzN_sum (mul_nonneg hα_pos.le hlog_inv_pos.le)
        have hη_mul : η * (α * Δ) ≤ α * (R_H + R₁ + R₁ * Real.log (1 / α)) := by
          have h1 := mul_le_mul_of_nonneg_left hent_gap hη.le
          rw [mul_inv_cancel_left₀ hη.ne'] at h1
          exact h1.trans (by nlinarith)
        have hcancel : η * Δ ≤ R_H + R₁ + R₁ * Real.log (1 / α) := by
          have h1 : α * (η * Δ) ≤ α * (R_H + R₁ + R₁ * Real.log (1 / α)) := by linarith
          exact le_of_mul_le_mul_left h1 hα_pos
        have hdiv : η * Δ / R₁ ≤ R_H / R₁ + 1 + Real.log (1 / α) := by
          rw [div_le_iff₀ hR₁_pos]
          have hmul : (R_H / R₁ + 1 + Real.log (1 / α)) * R₁ =
              R_H + R₁ + R₁ * Real.log (1 / α) := by
            field_simp [hR₁_pos.ne']
          linarith
        have hlog_le : Real.log α ≤ -η * Δ / R₁ + 1 + R_H / R₁ := by
          have hlog_neg : -Real.log (1 / α) = Real.log α := by rw [one_div, Real.log_inv, neg_neg]
          have hneg_div : -η * Δ / R₁ = -(η * Δ / R₁) := by ring
          linarith
        calc
          α = Real.exp (Real.log α) := (Real.exp_log hα_pos).symm
          _ ≤ Real.exp (-η * Δ / R₁ + 1 + R_H / R₁) := Real.exp_le_exp.mpr hlog_le
    calc
      ∑ i, |z_η i - zO i| ≤ 2 * R₁ * α := hl1_le
      _ ≤ 2 * R₁ * Real.exp (-η * Δ / R₁ + 1 + R_H / R₁) :=
        mul_le_mul_of_nonneg_left hα_exp (by positivity)

/-- **Weed's (2018) Corollary 9 (Unique LP Minimizer)**: if `zStar` is the unique minimizer of
`z ↦ ∑ i, c i * z i` over `convexHull ℝ (V : Set (ι → ℝ))`, then `z_η` converges exponentially in
$\ell_1$ directly to `zStar`. -/
theorem entropicLP_l1_dist_to_unique_opt_le
    {V : Finset (ι → ℝ)} (hV : V.Nonempty) (hV_nn : ∀ v ∈ V, ∀ i, 0 ≤ v i)
    (c : ι → ℝ) {R₁ R_H Δ η : ℝ} (hR₁_pos : 0 < R₁)
    (hR₁ : ∀ v ∈ V, ∑ i, v i ≤ R₁)
    (hR_H : ∀ x ∈ convexHull ℝ (V : Set (ι → ℝ)), ∀ y ∈ convexHull ℝ (V : Set (ι → ℝ)),
      lpNegEntropy x - lpNegEntropy y ≤ R_H)
    (hΔ : ∀ v ∈ V, ∑ i, c i * v i ≠ lpOptVal V hV c → lpOptVal V hV c + Δ ≤ ∑ i, c i * v i)
    (hη : 0 < η) {z_η zStar : ι → ℝ}
    (hz_mem : z_η ∈ convexHull ℝ (V : Set (ι → ℝ)))
    (hz_min : IsMinOn (lpEntropicObj c η) (convexHull ℝ (V : Set (ι → ℝ))) z_η)
    (hzStar_mem : zStar ∈ convexHull ℝ (V : Set (ι → ℝ)))
    (hzStar_min : IsMinOn (fun z ↦ ∑ i, c i * z i) (convexHull ℝ (V : Set (ι → ℝ))) zStar)
    (hzStar_uniq : ∀ y ∈ convexHull ℝ (V : Set (ι → ℝ)),
      IsMinOn (fun z ↦ ∑ i, c i * z i) (convexHull ℝ (V : Set (ι → ℝ))) y → y = zStar) :
    ∑ i, |z_η i - zStar i| ≤ 2 * R₁ * Real.exp (-η * Δ / R₁ + 1 + R_H / R₁) := by
  obtain ⟨z', hz'_face, hz'_dist⟩ :=
    entropicLP_l1_dist_to_optFace_le hV hV_nn c hR₁_pos hR₁ hR_H hΔ hη hz_mem hz_min
  obtain ⟨v₀, hv₀⟩ := lpOptVertices_nonempty V hV c
  have hv₀_mem : v₀ ∈ convexHull ℝ (V : Set (ι → ℝ)) :=
    subset_convexHull ℝ (V : Set (ι → ℝ)) (mem_lpOptVertices.mp hv₀).1
  have hvalStar : ∑ i, c i * zStar i = lpOptVal V hV c := by
    have h1 : lpOptVal V hV c ≤ ∑ i, c i * zStar i := lpOptVal_le_of_mem_convexHull hzStar_mem
    have h2 : ∑ i, c i * zStar i ≤ ∑ i, c i * v₀ i := hzStar_min hv₀_mem
    rw [(mem_lpOptVertices.mp hv₀).2] at h2
    exact le_antisymm h2 h1
  have hz'_mem : z' ∈ convexHull ℝ (V : Set (ι → ℝ)) :=
    convexHull_mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)) hz'_face
  have hz'_val : ∑ i, c i * z' i = lpOptVal V hV c :=
    dotProduct_eq_lpOptVal_of_mem_convexHull hV hz'_face
  have hz'_eq : z' = zStar := by
    refine hzStar_uniq z' hz'_mem fun w hw ↦ ?_
    change ∑ i, c i * z' i ≤ ∑ i, c i * w i
    rw [hz'_val, ← hvalStar]
    exact hzStar_min hw
  rwa [← hz'_eq]

/-- **Weed's Entropic LP Convergence via `lpVertexGap`**: specialization of
`entropicLP_l1_dist_to_optFace_le` using the intrinsic gap `lpVertexGap V hV c hno` when
`lpNonOptVertices V hV c` is nonempty. -/
theorem entropicLP_l1_dist_to_optFace_le_gap
    {V : Finset (ι → ℝ)} (hV : V.Nonempty) (hV_nn : ∀ v ∈ V, ∀ i, 0 ≤ v i)
    (c : ι → ℝ) (hno : (lpNonOptVertices V hV c).Nonempty)
    {R₁ R_H η : ℝ} (hR₁_pos : 0 < R₁)
    (hR₁ : ∀ v ∈ V, ∑ i, v i ≤ R₁)
    (hR_H : ∀ x ∈ convexHull ℝ (V : Set (ι → ℝ)), ∀ y ∈ convexHull ℝ (V : Set (ι → ℝ)),
      lpNegEntropy x - lpNegEntropy y ≤ R_H)
    (hη : 0 < η) {z_η : ι → ℝ}
    (hz_mem : z_η ∈ convexHull ℝ (V : Set (ι → ℝ)))
    (hz_min : IsMinOn (lpEntropicObj c η) (convexHull ℝ (V : Set (ι → ℝ))) z_η) :
    ∃ zStar ∈ convexHull ℝ (lpOptVertices V hV c : Set (ι → ℝ)),
      ∑ i, |z_η i - zStar i| ≤
        2 * R₁ * Real.exp (-η * lpVertexGap V hV c hno / R₁ + 1 + R_H / R₁) :=
  entropicLP_l1_dist_to_optFace_le hV hV_nn c hR₁_pos hR₁ hR_H
    (fun _ hv hne ↦ lpOptVal_add_lpVertexGap_le V hV c hno (mem_lpNonOptVertices.mpr ⟨hv, hne⟩))
    hη hz_mem hz_min

/-- **Weed's Unique-Optimum Convergence via `lpVertexGap`**: specialization of
`entropicLP_l1_dist_to_unique_opt_le` using the intrinsic gap `lpVertexGap V hV c hno`. -/
theorem entropicLP_l1_dist_to_unique_opt_le_gap
    {V : Finset (ι → ℝ)} (hV : V.Nonempty) (hV_nn : ∀ v ∈ V, ∀ i, 0 ≤ v i)
    (c : ι → ℝ) (hno : (lpNonOptVertices V hV c).Nonempty)
    {R₁ R_H η : ℝ} (hR₁_pos : 0 < R₁)
    (hR₁ : ∀ v ∈ V, ∑ i, v i ≤ R₁)
    (hR_H : ∀ x ∈ convexHull ℝ (V : Set (ι → ℝ)), ∀ y ∈ convexHull ℝ (V : Set (ι → ℝ)),
      lpNegEntropy x - lpNegEntropy y ≤ R_H)
    (hη : 0 < η) {z_η zStar : ι → ℝ}
    (hz_mem : z_η ∈ convexHull ℝ (V : Set (ι → ℝ)))
    (hz_min : IsMinOn (lpEntropicObj c η) (convexHull ℝ (V : Set (ι → ℝ))) z_η)
    (hzStar_mem : zStar ∈ convexHull ℝ (V : Set (ι → ℝ)))
    (hzStar_min : IsMinOn (fun z ↦ ∑ i, c i * z i) (convexHull ℝ (V : Set (ι → ℝ))) zStar)
    (hzStar_uniq : ∀ y ∈ convexHull ℝ (V : Set (ι → ℝ)),
      IsMinOn (fun z ↦ ∑ i, c i * z i) (convexHull ℝ (V : Set (ι → ℝ))) y → y = zStar) :
    ∑ i, |z_η i - zStar i| ≤
      2 * R₁ * Real.exp (-η * lpVertexGap V hV c hno / R₁ + 1 + R_H / R₁) :=
  entropicLP_l1_dist_to_unique_opt_le hV hV_nn c hR₁_pos hR₁ hR_H
    (fun _ hv hne ↦ lpOptVal_add_lpVertexGap_le V hV c hno (mem_lpNonOptVertices.mpr ⟨hv, hne⟩))
    hη hz_mem hz_min hzStar_mem hzStar_min hzStar_uniq

end EntropicLP

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private lemma convexHull_pair_simplexTwo_eq :
    convexHull ℝ (({![1, 0], ![0, 1]} : Finset (Fin 2 → ℝ)) : Set (Fin 2 → ℝ)) =
      {z : Fin 2 → ℝ | 0 ≤ z 0 ∧ 0 ≤ z 1 ∧ z 0 + z 1 = 1} := by
  ext z
  rw [Finset.coe_insert, Finset.coe_singleton, convexHull_pair, segment_eq_image]
  simp only [Set.mem_image, Set.mem_Icc, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_one, mul_zero, add_zero, zero_add]
    exact ⟨sub_nonneg.mpr ht1, ht0, by ring⟩
  · rintro ⟨hz0, hz1, hsum⟩
    refine ⟨z 1, ⟨hz1, by linarith⟩, ?_⟩
    ext i
    fin_cases i <;> simp
    linarith

/-- **Closed-Form Boltzmann Optimizer on the $\mathbb{R}^2$ Simplex**: for `c = ![0, 1]` and
`η > 0`, the Boltzmann vector `z_η = ![(1 + Real.exp (-η))⁻¹, Real.exp (-η) / (1 + Real.exp (-η))]`
is the unique global minimizer of `lpEntropicObj c η` on the $1$-simplex, achieving value
`-η⁻¹ * Real.log (1 + Real.exp (-η))` and $\ell_1$ distance
`2 * Real.exp (-η) / (1 + Real.exp (-η))` from the unique LP vertex `![1, 0]`. -/
theorem boltzmann_isMinOn_simplexTwo {η : ℝ} (hη : 0 < η) :
    let V : Finset (Fin 2 → ℝ) := {![1, 0], ![0, 1]}
    let c : Fin 2 → ℝ := ![0, 1]
    let p : ℝ := (1 + Real.exp (-η))⁻¹
    let q : ℝ := Real.exp (-η) / (1 + Real.exp (-η))
    let z_η : Fin 2 → ℝ := ![p, q]
    z_η ∈ convexHull ℝ (V : Set (Fin 2 → ℝ)) ∧
      IsMinOn (lpEntropicObj c η) (convexHull ℝ (V : Set (Fin 2 → ℝ))) z_η ∧
      lpEntropicObj c η z_η = -η⁻¹ * Real.log (1 + Real.exp (-η)) ∧
      ∑ i, |z_η i - (![1, 0] : Fin 2 → ℝ) i| = 2 * Real.exp (-η) / (1 + Real.exp (-η)) := by
  intro V c p q z_η
  have hden_pos : 0 < 1 + Real.exp (-η) := by positivity
  have hp_pos : 0 < p := inv_pos.mpr hden_pos
  have hq_pos : 0 < q := div_pos (Real.exp_pos (-η)) hden_pos
  have hpq : p + q = 1 := by
    dsimp [p, q]
    field_simp [hden_pos.ne']
  have hz_mem : z_η ∈ convexHull ℝ (V : Set (Fin 2 → ℝ)) := by
    rw [convexHull_pair_simplexTwo_eq]
    exact ⟨hp_pos.le, hq_pos.le, hpq⟩
  have hlog_p : Real.log p = -Real.log (1 + Real.exp (-η)) := Real.log_inv (1 + Real.exp (-η))
  have hlog_q : Real.log q = -η - Real.log (1 + Real.exp (-η)) := by
    dsimp [q]
    rw [Real.log_div (Real.exp_ne_zero _) hden_pos.ne', Real.log_exp]
  have hobj_z : lpEntropicObj c η z_η = -η⁻¹ * Real.log (1 + Real.exp (-η)) := by
    rw [lpEntropicObj_def, lpNegEntropy_def, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [z_η, c, Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, one_mul, zero_add]
    rw [hlog_p, hlog_q]
    have hcalc : p * -Real.log (1 + Real.exp (-η)) +
        q * (-η - Real.log (1 + Real.exp (-η))) =
        -η * q - Real.log (1 + Real.exp (-η)) := by
      calc
        p * -Real.log (1 + Real.exp (-η)) + q * (-η - Real.log (1 + Real.exp (-η)))
            = -(p + q) * Real.log (1 + Real.exp (-η)) - η * q := by ring
        _ = -η * q - Real.log (1 + Real.exp (-η)) := by rw [hpq]; ring
    rw [hcalc]
    field_simp [hη.ne']
    ring
  have hmin : IsMinOn (lpEntropicObj c η) (convexHull ℝ (V : Set (Fin 2 → ℝ))) z_η := by
    intro z hz
    rw [convexHull_pair_simplexTwo_eq] at hz
    rcases hz with ⟨hz0, hz1, hz_sum⟩
    have hkl0 : z 0 - p ≤ z 0 * (Real.log (z 0) - Real.log p) := by
      have h0 := Real.self_sub_one_le_mul_log (div_nonneg hz0 hp_pos.le)
      rcases hz0.eq_or_lt with hz0_eq | hz0_pos
      · simp [← hz0_eq, hp_pos.le]
      · have hmul := mul_le_mul_of_nonneg_left h0 hp_pos.le
        have hl : p * (z 0 / p - 1) = z 0 - p := by field_simp [hp_pos.ne']
        have hr : p * (z 0 / p * Real.log (z 0 / p)) =
            z 0 * (Real.log (z 0) - Real.log p) := by
          rw [Real.log_div hz0_pos.ne' hp_pos.ne']
          field_simp [hp_pos.ne']
        linarith
    have hkl1 : z 1 - q ≤ z 1 * (Real.log (z 1) - Real.log q) := by
      have h1 := Real.self_sub_one_le_mul_log (div_nonneg hz1 hq_pos.le)
      rcases hz1.eq_or_lt with hz1_eq | hz1_pos
      · simp [← hz1_eq, hq_pos.le]
      · have hmul := mul_le_mul_of_nonneg_left h1 hq_pos.le
        have hl : q * (z 1 / q - 1) = z 1 - q := by field_simp [hq_pos.ne']
        have hr : q * (z 1 / q * Real.log (z 1 / q)) =
            z 1 * (Real.log (z 1) - Real.log q) := by
          rw [Real.log_div hz1_pos.ne' hq_pos.ne']
          field_simp [hq_pos.ne']
        linarith
    have hsum_kl : 0 ≤ z 0 * Real.log (z 0) + z 1 * Real.log (z 1) -
        z 0 * Real.log p - z 1 * Real.log q := by
      linarith
    rw [hlog_p, hlog_q] at hsum_kl
    have hcomb : -Real.log (1 + Real.exp (-η)) ≤
        η * z 1 + (z 0 * Real.log (z 0) + z 1 * Real.log (z 1)) := by
      have hsub : z 0 * -Real.log (1 + Real.exp (-η)) +
          z 1 * (-η - Real.log (1 + Real.exp (-η))) =
          -η * z 1 - Real.log (1 + Real.exp (-η)) := by
        calc
          z 0 * -Real.log (1 + Real.exp (-η)) + z 1 * (-η - Real.log (1 + Real.exp (-η)))
              = -(z 0 + z 1) * Real.log (1 + Real.exp (-η)) - η * z 1 := by ring
          _ = -η * z 1 - Real.log (1 + Real.exp (-η)) := by rw [hz_sum]; ring
      linarith
    have hdiv := mul_le_mul_of_nonneg_left hcomb (inv_nonneg.mpr hη.le)
    change lpEntropicObj c η z_η ≤ lpEntropicObj c η z
    rw [hobj_z, lpEntropicObj_def, lpNegEntropy_def, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [c, Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, one_mul, zero_add]
    have hlhs : η⁻¹ * -Real.log (1 + Real.exp (-η)) = -η⁻¹ * Real.log (1 + Real.exp (-η)) := by
      ring
    have hrhs : η⁻¹ * (η * z 1 + (z 0 * Real.log (z 0) + z 1 * Real.log (z 1))) =
        z 1 + η⁻¹ * (z 0 * Real.log (z 0) + z 1 * Real.log (z 1)) := by
      field_simp [hη.ne']
    linarith
  have hl1 : ∑ i, |z_η i - (![1, 0] : Fin 2 → ℝ) i| = 2 * Real.exp (-η) / (1 + Real.exp (-η)) := by
    rw [Fin.sum_univ_two]
    simp only [z_η, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero]
    have hp1 : p - 1 = -q := by linarith
    rw [hp1, abs_neg, abs_of_pos hq_pos]
    dsimp [q]
    ring
  exact ⟨hz_mem, hmin, hobj_z, hl1⟩

/-- **Joint Non-Vacuity Witness for Weed's Theorem on the $\mathbb{R}^2$ Simplex**: all hypotheses
of `entropicLP_l1_dist_to_unique_opt_le` and `entropicLP_l1_dist_to_unique_opt_le_gap` hold
jointly on `V = {![1, 0], ![0, 1]}` with `c = ![0, 1]`, `R₁ = 1`, `R_H = Real.log 2`, and
`lpVertexGap = 1`. -/
theorem entropicLP_simplexTwo_witness {η : ℝ} (hη : 0 < η) :
    let V : Finset (Fin 2 → ℝ) := {![1, 0], ![0, 1]}
    let hV : V.Nonempty := ⟨![1, 0], by simp [V]⟩
    let c : Fin 2 → ℝ := ![0, 1]
    let z_η : Fin 2 → ℝ := ![(1 + Real.exp (-η))⁻¹, Real.exp (-η) / (1 + Real.exp (-η))]
    (∃ hno : (lpNonOptVertices V hV c).Nonempty,
      lpVertexGap V hV c hno = 1 ∧
      ∑ i, |z_η i - (![1, 0] : Fin 2 → ℝ) i| ≤
        2 * 1 * Real.exp (-η * lpVertexGap V hV c hno / 1 + 1 + Real.log 2 / 1)) := by
  intro V hV c z_η
  have hV_nn : ∀ v ∈ V, ∀ i, 0 ≤ v i := by
    intro v hv i
    simp only [V, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl <;> fin_cases i <;> norm_num
  have hR₁ : ∀ v ∈ V, ∑ i, v i ≤ 1 := by
    intro v hv
    simp only [V, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl <;> simp [Fin.sum_univ_two]
  have hopt_val : lpOptVal V hV c = 0 := by
    rw [lpOptVal_def]
    refine le_antisymm ?_ ?_
    · exact (Finset.inf'_le (fun v : Fin 2 → ℝ ↦ ∑ i, c i * v i)
        (show (![1, 0] : Fin 2 → ℝ) ∈ V by simp [V])).trans_eq (by
        simp [c, Fin.sum_univ_two])
    · refine Finset.le_inf' hV _ fun v hv ↦ ?_
      simp only [V, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl <;> simp [c, Fin.sum_univ_two]
  have hopt_eq : lpOptVal {![1, 0], ![0, 1]} hV ![0, 1] = 0 := hopt_val
  have hnonopt_eq : lpNonOptVertices V hV c = {![0, 1]} := by
    ext v
    rw [mem_lpNonOptVertices]
    simp only [V, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl, hne⟩
      · exfalso
        exact hne (by simp [c, Fin.sum_univ_two, hopt_eq])
      · rfl
    · rintro rfl
      refine ⟨Or.inr rfl, ?_⟩
      simp [c, Fin.sum_univ_two, hopt_eq]
  have hno : (lpNonOptVertices V hV c).Nonempty := by rw [hnonopt_eq]; exact ⟨![0, 1], by simp⟩
  have hgap : lpVertexGap V hV c hno = 1 := by
    rw [lpVertexGap_def, hopt_val, sub_zero]
    have hmem : ∀ w ∈ lpNonOptVertices V hV c, ∑ i, c i * w i = 1 := fun w hw ↦ by
      rw [hnonopt_eq, Finset.mem_singleton] at hw
      subst hw
      simp [c, Fin.sum_univ_two]
    exact le_antisymm
      ((Finset.inf'_le (fun w : Fin 2 → ℝ ↦ ∑ i, c i * w i)
        (show (![0, 1] : Fin 2 → ℝ) ∈ lpNonOptVertices V hV c by rw [hnonopt_eq]; simp)).trans_eq
        (hmem _ (by rw [hnonopt_eq]; simp)))
      (Finset.le_inf' hno _ fun w hw ↦ (hmem w hw).ge)
  have hR_H : ∀ x ∈ convexHull ℝ (V : Set (Fin 2 → ℝ)),
      ∀ y ∈ convexHull ℝ (V : Set (Fin 2 → ℝ)), lpNegEntropy x - lpNegEntropy y ≤ Real.log 2 := by
    intro x hx y hy
    rw [convexHull_pair_simplexTwo_eq] at hx hy
    have hx_le : lpNegEntropy x ≤ 0 := by
      rw [lpNegEntropy_def, Fin.sum_univ_two]
      exact add_nonpos
        (Real.mul_log_nonpos hx.1 (by linarith [hx.2.1, hx.2.2]))
        (Real.mul_log_nonpos hx.2.1 (by linarith [hx.1, hx.2.2]))
    have hy_ge : -Real.log 2 ≤ lpNegEntropy y := by
      have hmid := Real.convexOn_mul_log.2 hy.1 hy.2.1
        (show (0 : ℝ) ≤ 2⁻¹ by norm_num) (show (0 : ℝ) ≤ 2⁻¹ by norm_num) (by norm_num)
      have hhalf : (2⁻¹ : ℝ) • y 0 + (2⁻¹ : ℝ) • y 1 = 2⁻¹ := by
        simp only [smul_eq_mul]
        linarith [hy.2.2]
      dsimp only at hmid
      rw [hhalf, smul_eq_mul, smul_eq_mul, Real.log_inv] at hmid
      rw [lpNegEntropy_def, Fin.sum_univ_two]
      linarith
    linarith
  obtain ⟨hz_mem, hz_min, -, -⟩ := boltzmann_isMinOn_simplexTwo hη
  have hzStar_mem : (![1, 0] : Fin 2 → ℝ) ∈ convexHull ℝ (V : Set (Fin 2 → ℝ)) :=
    subset_convexHull ℝ (V : Set (Fin 2 → ℝ)) (by simp [V])
  have hzStar_min :
      IsMinOn (fun z ↦ ∑ i, c i * z i) (convexHull ℝ (V : Set (Fin 2 → ℝ))) ![1, 0] := by
    intro z hz
    rw [convexHull_pair_simplexTwo_eq] at hz
    simpa [c, Fin.sum_univ_two] using hz.2.1
  have hzStar_uniq : ∀ y ∈ convexHull ℝ (V : Set (Fin 2 → ℝ)),
      IsMinOn (fun z ↦ ∑ i, c i * z i) (convexHull ℝ (V : Set (Fin 2 → ℝ))) y → y = ![1, 0] := by
    intro y hy hymin
    rw [convexHull_pair_simplexTwo_eq] at hy
    have hy1_le : ∑ i, c i * y i ≤ ∑ i, c i * (![1, 0] : Fin 2 → ℝ) i := hymin hzStar_mem
    simp only [c, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, one_mul,
      zero_add] at hy1_le
    have hy1 : y 1 = 0 := le_antisymm hy1_le hy.2.1
    have hy0 : y 0 = 1 := by linarith [hy.2.2]
    ext i
    fin_cases i <;> simp [hy0, hy1]
  exact ⟨hno, hgap, entropicLP_l1_dist_to_unique_opt_le_gap hV hV_nn c hno zero_lt_one hR₁ hR_H hη
    hz_mem hz_min hzStar_mem hzStar_min hzStar_uniq⟩

/-- **$\mathbb{R}^3$ Basic-Solution Sparsity Witness and Non-Extreme Counterexample**: on the
standard $2$-simplex in `Fin 3 → ℝ` constrained by `x ≥ 0` and `x 0 + x 1 + x 2 = 1` with
$1$-dimensional constraint subspace `S₀`, the vertex `![1, 0, 0]` is extreme with support size
`1 ≤ Module.finrank ℝ S₀`, whereas the interior feasible point `![1 / 3, 1 / 3, 1 / 3]` satisfies
the same active-constraint hypothesis yet is not extreme and has support size `3 > 1`. -/
theorem exists_basicSupport_witness_finThree :
    ∃ (f : Fin 5 → Module.Dual ℝ (Fin 3 → ℝ)) (c : Fin 5 → ℝ)
      (S₀ : Submodule ℝ (Module.Dual ℝ (Fin 3 → ℝ))) (x₀ x₁ : Fin 3 → ℝ),
      Module.finrank ℝ S₀ = 1 ∧
      x₀ ∈ (TauCeti.polyhedron f c).extremePoints ℝ ∧
      (Function.support x₀).ncard ≤ Module.finrank ℝ S₀ ∧
      x₁ ∈ TauCeti.polyhedron f c ∧
      (∀ j ∈ TauCeti.activeSet f c x₁,
        (∀ w : Fin 3 → ℝ, (∀ a, x₁ a = 0 → w a = 0) → f j w = 0) ∨ f j ∈ S₀) ∧
      x₁ ∉ (TauCeti.polyhedron f c).extremePoints ℝ ∧
      ¬ (Function.support x₁).ncard ≤ Module.finrank ℝ S₀ := by
  let ℓsum : Module.Dual ℝ (Fin 3 → ℝ) :=
    { toFun := fun x ↦ x 0 + x 1 + x 2
      map_add' := fun x y ↦ by simp; ring
      map_smul' := fun a x ↦ by simp; ring }
  let f : Fin 5 → Module.Dual ℝ (Fin 3 → ℝ) :=
    ![LinearMap.proj 0, LinearMap.proj 1, LinearMap.proj 2, ℓsum, -ℓsum]
  let c : Fin 5 → ℝ := ![0, 0, 0, 1, -1]
  let S₀ : Submodule ℝ (Module.Dual ℝ (Fin 3 → ℝ)) := Submodule.span ℝ {ℓsum}
  let x₀ : Fin 3 → ℝ := ![1, 0, 0]
  let x₁ : Fin 3 → ℝ := ![1 / 3, 1 / 3, 1 / 3]
  have hℓ_ne : ℓsum ≠ 0 := fun h ↦ by
    have h1 := DFunLike.congr_fun h ![1, 0, 0]
    simp [ℓsum] at h1
  have hdim : Module.finrank ℝ S₀ = 1 := finrank_span_singleton hℓ_ne
  have hx₀_poly : x₀ ∈ TauCeti.polyhedron f c := by
    rw [TauCeti.mem_polyhedron]
    intro j
    fin_cases j <;> simp [f, c, x₀, ℓsum]
  have hx₀_ext : x₀ ∈ (TauCeti.polyhedron f c).extremePoints ℝ := by
    rw [TauCeti.mem_extremePoints_polyhedron_iff]
    refine ⟨hx₀_poly, fun w hw ↦ ?_⟩
    have h1 : w 1 = 0 := by simpa [f, c] using hw 1 (by simp [TauCeti.mem_activeSet, f, c, x₀])
    have h2 : w 2 = 0 := by simpa [f, c] using hw 2 (by simp [TauCeti.mem_activeSet, f, c, x₀])
    have h3 : w 0 + w 1 + w 2 = 0 := by
      simpa [f, c, ℓsum] using hw 3 (by simp [TauCeti.mem_activeSet, f, c, x₀, ℓsum])
    ext i
    fin_cases i <;> simp_all
  have hx₀_supp : (Function.support x₀).ncard ≤ Module.finrank ℝ S₀ := by
    refine ncard_support_le_finrank_of_extremePoint_polyhedron S₀ hx₀_ext fun j hj ↦ ?_
    fin_cases j
    · exfalso
      rw [TauCeti.mem_activeSet] at hj
      norm_num [f, c, x₀] at hj
    · left; intro w hw; exact hw 1 (by simp [x₀]) |> fun h ↦ by simp [f, h]
    · left; intro w hw; exact hw 2 (by simp [x₀]) |> fun h ↦ by simp [f, h]
    · right; exact Submodule.subset_span (Set.mem_singleton ℓsum)
    · right; exact neg_mem (Submodule.subset_span (Set.mem_singleton ℓsum))
  have hx₁_poly : x₁ ∈ TauCeti.polyhedron f c := by
    rw [TauCeti.mem_polyhedron]
    intro j
    fin_cases j <;> simp [f, c, x₁, ℓsum] <;> norm_num
  have hx₁_act : ∀ j ∈ TauCeti.activeSet f c x₁,
      (∀ w : Fin 3 → ℝ, (∀ a, x₁ a = 0 → w a = 0) → f j w = 0) ∨ f j ∈ S₀ := by
    intro j hj
    rw [TauCeti.mem_activeSet] at hj
    fin_cases j
    · exfalso; norm_num [f, c, x₁] at hj
    · exfalso; norm_num [f, c, x₁] at hj
    · exfalso; norm_num [f, c, x₁] at hj
    · right; exact Submodule.subset_span (Set.mem_singleton ℓsum)
    · right; exact neg_mem (Submodule.subset_span (Set.mem_singleton ℓsum))
  have hx₁_not_ext : x₁ ∉ (TauCeti.polyhedron f c).extremePoints ℝ := by
    intro hext
    have hker := (TauCeti.mem_extremePoints_polyhedron_iff.mp hext).2 ![1, -1, 0] fun j hj ↦ by
      rw [TauCeti.mem_activeSet] at hj
      fin_cases j
      · exfalso; norm_num [f, c, x₁] at hj
      · exfalso; norm_num [f, c, x₁] at hj
      · exfalso; norm_num [f, c, x₁] at hj
      · simp [f, ℓsum]
      · simp [f, ℓsum]
    have h0 := congrFun hker 0
    norm_num at h0
  have hx₁_supp : Function.support x₁ = Set.univ := by
    ext i
    fin_cases i <;> simp [Function.mem_support, x₁]
  have hx₁_not_le : ¬ (Function.support x₁).ncard ≤ Module.finrank ℝ S₀ := by
    rw [hx₁_supp, hdim, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
    decide
  exact ⟨f, c, S₀, x₀, x₁, hdim, hx₀_ext, hx₀_supp, hx₁_poly, hx₁_act, hx₁_not_ext, hx₁_not_le⟩

/-- **$2 \times 2$ Birkhoff Polytope `Matrix.nnz` Witness and Non-Extreme Counterexample**:
on `Matrix (Fin 2) (Fin 2) ℝ` with row/column sums equal to `1` and entry nonnegativity, the
constraint subspace `S₀` has dimension `3`; the identity matrix `1` is extreme with
`1.nnz ≤ 3`, whereas `Matrix.of (fun _ _ ↦ 1 / 2)` is feasible, satisfies the active-constraint
hypothesis, is not extreme, and has `nnz = 4 > 3`. -/
theorem exists_nnz_witness_matrixTwo :
    ∃ (f : Fin 12 → Module.Dual ℝ (Matrix (Fin 2) (Fin 2) ℝ)) (c : Fin 12 → ℝ)
      (S₀ : Submodule ℝ (Module.Dual ℝ (Matrix (Fin 2) (Fin 2) ℝ)))
      (X₀ X₁ : Matrix (Fin 2) (Fin 2) ℝ),
      Module.finrank ℝ S₀ ≤ 3 ∧
      X₀ ∈ (TauCeti.polyhedron f c).extremePoints ℝ ∧
      X₀.nnz ≤ Module.finrank ℝ S₀ ∧
      X₁ ∈ TauCeti.polyhedron f c ∧
      (∀ j ∈ TauCeti.activeSet f c X₁,
        (∀ w : Matrix (Fin 2) (Fin 2) ℝ,
          (∀ i j', X₁ i j' = 0 → w i j' = 0) → f j w = 0) ∨ f j ∈ S₀) ∧
      X₁ ∉ (TauCeti.polyhedron f c).extremePoints ℝ ∧
      ¬ X₁.nnz ≤ Module.finrank ℝ S₀ := by
  classical
  let evalEntry (i j : Fin 2) : Module.Dual ℝ (Matrix (Fin 2) (Fin 2) ℝ) :=
    { toFun := fun A ↦ A i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have evalEntry_apply (i j : Fin 2) (A : Matrix (Fin 2) (Fin 2) ℝ) : evalEntry i j A = A i j :=
    rfl
  let r0 : Module.Dual ℝ (Matrix (Fin 2) (Fin 2) ℝ) := evalEntry 0 0 + evalEntry 0 1
  let r1 : Module.Dual ℝ (Matrix (Fin 2) (Fin 2) ℝ) := evalEntry 1 0 + evalEntry 1 1
  let c0 : Module.Dual ℝ (Matrix (Fin 2) (Fin 2) ℝ) := evalEntry 0 0 + evalEntry 1 0
  let c1 : Module.Dual ℝ (Matrix (Fin 2) (Fin 2) ℝ) := evalEntry 0 1 + evalEntry 1 1
  let f : Fin 12 → Module.Dual ℝ (Matrix (Fin 2) (Fin 2) ℝ) :=
    ![evalEntry 0 0, evalEntry 0 1, evalEntry 1 0, evalEntry 1 1,
      r0, -r0, r1, -r1, c0, -c0, c1, -c1]
  let c : Fin 12 → ℝ := ![0, 0, 0, 0, 1, -1, 1, -1, 1, -1, 1, -1]
  let S₀Fin : Finset (Module.Dual ℝ (Matrix (Fin 2) (Fin 2) ℝ)) := {r0, r1, c0}
  let S₀ : Submodule ℝ (Module.Dual ℝ (Matrix (Fin 2) (Fin 2) ℝ)) :=
    Submodule.span ℝ (S₀Fin : Set (Module.Dual ℝ (Matrix (Fin 2) (Fin 2) ℝ)))
  have hc1_mem : c1 ∈ S₀ := by
    have hrel : c1 = r0 + r1 - c0 := by
      ext A
      simp [c1, r0, r1, c0, evalEntry_apply]
      ring
    rw [hrel]
    exact sub_mem (add_mem (Submodule.subset_span (by simp [S₀Fin]))
      (Submodule.subset_span (by simp [S₀Fin])))
      (Submodule.subset_span (by simp [S₀Fin]))
  have hdim : Module.finrank ℝ S₀ ≤ 3 :=
    (finrank_span_finset_le_card S₀Fin).trans
      (by simpa [S₀Fin] using (Finset.card_le_three : ({r0, r1, c0} : Finset _).card ≤ 3))
  let X₀ : Matrix (Fin 2) (Fin 2) ℝ := 1
  let X₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1 / 2
  have hX₀_poly : X₀ ∈ TauCeti.polyhedron f c := by
    rw [TauCeti.mem_polyhedron]
    intro j
    fin_cases j <;> simp [f, c, X₀, r0, r1, c0, c1, evalEntry_apply]
  have hX₀_ext : X₀ ∈ (TauCeti.polyhedron f c).extremePoints ℝ := by
    rw [TauCeti.mem_extremePoints_polyhedron_iff]
    refine ⟨hX₀_poly, fun w hw ↦ ?_⟩
    have h01 : w 0 1 = 0 := by
      simpa [f, c, evalEntry_apply] using hw 1 (by
        simp [TauCeti.mem_activeSet, f, c, X₀, evalEntry_apply])
    have h10 : w 1 0 = 0 := by
      simpa [f, c, evalEntry_apply] using hw 2 (by
        simp [TauCeti.mem_activeSet, f, c, X₀, evalEntry_apply])
    have hr0 : w 0 0 + w 0 1 = 0 := by
      simpa [f, c, r0, evalEntry_apply] using hw 4 (by
        simp [TauCeti.mem_activeSet, f, c, X₀, r0, evalEntry_apply])
    have hr1 : w 1 0 + w 1 1 = 0 := by
      simpa [f, c, r1, evalEntry_apply] using hw 6 (by
        simp [TauCeti.mem_activeSet, f, c, X₀, r1, evalEntry_apply])
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> linarith
  have hX₀_nnz : X₀.nnz ≤ Module.finrank ℝ S₀ := by
    refine nnz_le_finrank_of_extremePoint_polyhedron S₀ hX₀_ext fun j hj ↦ ?_
    fin_cases j
    · exfalso; rw [TauCeti.mem_activeSet] at hj; simp [f, c, X₀, evalEntry_apply] at hj
    · left; intro w hw; simpa [f, evalEntry_apply] using hw 0 1 (by simp [X₀])
    · left; intro w hw; simpa [f, evalEntry_apply] using hw 1 0 (by simp [X₀])
    · exfalso; rw [TauCeti.mem_activeSet] at hj; simp [f, c, X₀, evalEntry_apply] at hj
    · right; exact Submodule.subset_span (by simp [f, S₀Fin])
    · right; exact neg_mem (Submodule.subset_span (by simp [S₀Fin]))
    · right; exact Submodule.subset_span (by simp [f, S₀Fin])
    · right; exact neg_mem (Submodule.subset_span (by simp [S₀Fin]))
    · right; exact Submodule.subset_span (by simp [f, S₀Fin])
    · right; exact neg_mem (Submodule.subset_span (by simp [S₀Fin]))
    · right; exact hc1_mem
    · right; exact neg_mem hc1_mem
  have hX₁_poly : X₁ ∈ TauCeti.polyhedron f c := by
    rw [TauCeti.mem_polyhedron]
    intro j
    fin_cases j <;> simp [f, c, X₁, r0, r1, c0, c1, evalEntry_apply] <;> norm_num
  have hX₁_act : ∀ j ∈ TauCeti.activeSet f c X₁,
      (∀ w : Matrix (Fin 2) (Fin 2) ℝ,
        (∀ i j', X₁ i j' = 0 → w i j' = 0) → f j w = 0) ∨ f j ∈ S₀ := by
    intro j hj
    rw [TauCeti.mem_activeSet] at hj
    fin_cases j
    · exfalso; norm_num [f, c, X₁, evalEntry_apply] at hj
    · exfalso; norm_num [f, c, X₁, evalEntry_apply] at hj
    · exfalso; norm_num [f, c, X₁, evalEntry_apply] at hj
    · exfalso; norm_num [f, c, X₁, evalEntry_apply] at hj
    · right; exact Submodule.subset_span (by simp [f, S₀Fin])
    · right; exact neg_mem (Submodule.subset_span (by simp [S₀Fin]))
    · right; exact Submodule.subset_span (by simp [f, S₀Fin])
    · right; exact neg_mem (Submodule.subset_span (by simp [S₀Fin]))
    · right; exact Submodule.subset_span (by simp [f, S₀Fin])
    · right; exact neg_mem (Submodule.subset_span (by simp [S₀Fin]))
    · right; exact hc1_mem
    · right; exact neg_mem hc1_mem
  have hX₁_not_ext : X₁ ∉ (TauCeti.polyhedron f c).extremePoints ℝ := by
    intro hext
    let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 1 else -1
    have hker := (TauCeti.mem_extremePoints_polyhedron_iff.mp hext).2 W fun j hj ↦ by
      rw [TauCeti.mem_activeSet] at hj
      fin_cases j
      · exfalso; norm_num [f, c, X₁, evalEntry_apply] at hj
      · exfalso; norm_num [f, c, X₁, evalEntry_apply] at hj
      · exfalso; norm_num [f, c, X₁, evalEntry_apply] at hj
      · exfalso; norm_num [f, c, X₁, evalEntry_apply] at hj
      · simp [f, r0, evalEntry_apply, W]
      · simp [f, r0, evalEntry_apply, W]
      · simp [f, r1, evalEntry_apply, W]
      · simp [f, r1, evalEntry_apply, W]
      · simp [f, c0, evalEntry_apply, W]
      · simp [f, c0, evalEntry_apply, W]
      · simp [f, c1, evalEntry_apply, W]
      · simp [f, c1, evalEntry_apply, W]
    have h00 := congrFun (congrFun hker 0) 0
    simp [W] at h00
  have hX₁_supp : X₁.sparsityPattern = Set.univ := by
    ext ⟨i, j⟩
    simp [Matrix.mem_sparsityPattern_iff, X₁]
  have hX₁_not_le : ¬ X₁.nnz ≤ Module.finrank ℝ S₀ := by
    rw [Matrix.nnz_def, hX₁_supp, Set.ncard_univ, Nat.card_prod, Nat.card_eq_fintype_card,
      Fintype.card_fin]
    omega
  exact ⟨f, c, S₀, X₀, X₁, hdim, hX₀_ext, hX₀_nnz, hX₁_poly, hX₁_act, hX₁_not_ext, hX₁_not_le⟩

end Witnesses

end LinearProgramming
