module

public import PaperLib.Optimization.GameTheory.Basic
public import PaperLib.Optimization.GameTheory.VariationalInequality
public import Mathlib.Analysis.Calculus.Gradient.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Smooth Concave Games and Rosen's Diagonal Strict Concavity Theorem

This module develops Rosen's variational inequality theory for smooth concave strategic-form games
whose player strategy spaces `E : ι → Type*` are complete real inner product spaces assembled into
the $\ell^2$ direct sum `PiLp 2 E`:

1. **Coordinatewise strategy sets and weighted negative pseudogradients**: `piLpStrategySet S`
   embeds the product feasible set $\prod_{i} S_i$ into `PiLp 2 E`, preserving nonemptiness,
   convexity, closedness, completeness, and compactness. For weights `r : ι → ℝ` and utilities
   `u : ι → (∀ j, E j) → ℝ`, `weightedNegPseudogradient r u` maps `x : PiLp 2 E` to the tuple of
   scaled negative partial Riesz gradients `(-r i) • gradient (fun y ↦ u i (update x i y)) (x i)`,
   inducing diagonal strict concavity (`IsDiagonallyStrictlyConcaveOn`) and $\alpha$-strong diagonal
   concavity (`IsDiagonallyStronglyConcaveOn`) via operator monotonicity on `piLpStrategySet S`.
2. **First-order concave optimality and Rosen's variational inequality equivalence**: on a convex
   subset of a complete real inner product space, global maximization of a differentiable concave
   function is equivalent to nonpositivity of directional gradient inner products
   (`forall_le_iff_inner_gradient_le_zero`), yielding the exact equivalence between constrained pure
   Nash equilibria and Stampacchia variational inequality solutions of `weightedNegPseudogradient`
   for positive weights (`isNashEquilibriumOn_iff_isVariationalInequalitySol_pseudogradient`).
3. **Rosen's finite-dimensional and Hilbert-space uniqueness theorems**: unique pure Nash
   equilibrium existence on nonempty compact strategy sets in finite-dimensional spaces under
   continuous diagonally strictly concave payoffs
   (`existsUnique_isNashEquilibriumOn_of_isDiagonallyStrictlyConcaveOn`), and on arbitrary nonempty
   closed strategy sets in complete real inner product spaces under Lipschitz $\alpha$-strongly
   diagonally concave payoffs
   (`existsUnique_isNashEquilibriumOn_of_isDiagonallyStronglyConcaveOn`).
4. **Quadratic concave game separation witnesses**: a non-potential skew-coupled two-player
   quadratic game (`skewQuadraticPayoff`) with `1`-strongly monotone Lipschitz negative
   pseudogradient and unique equilibrium `0` on `ℝ²` and `[-1, 1]²`, contrasted with a symmetric
   strongly coupled strictly concave quadratic game (`coupledQuadraticPayoff`) on `[-1, 1]²` that
   fails diagonal strict concavity and admits three distinct pure Nash equilibria `(-1, -1)`,
   `(0, 0)`, and `(1, 1)`, together with `[Nontrivial]` separation witnesses for
   `IsDiagonallyStrictlyConcaveOn` and `IsDiagonallyStronglyConcaveOn`.

## Main declarations

- `GameTheory.piLpStrategySet`, `GameTheory.piLpStrategySet_def`,
  `GameTheory.mem_piLpStrategySet_iff`, `GameTheory.nonempty_piLpStrategySet`,
  `GameTheory.convex_piLpStrategySet`, `GameTheory.isClosed_piLpStrategySet`,
  `GameTheory.isComplete_piLpStrategySet`, `GameTheory.isCompact_piLpStrategySet`: coordinatewise
  product strategy sets in `PiLp 2 E` and their convex and topological permanence properties.
- `GameTheory.weightedNegPseudogradient`, `GameTheory.weightedNegPseudogradient_def`,
  `GameTheory.weightedNegPseudogradient_apply`, `GameTheory.inner_weightedNegPseudogradient_left`,
  `GameTheory.IsDiagonallyStrictlyConcaveOn`, `GameTheory.isDiagonallyStrictlyConcaveOn_def`,
  `GameTheory.isDiagonallyStrictlyConcaveOn_iff`,
  `GameTheory.IsDiagonallyStronglyConcaveOn`, `GameTheory.isDiagonallyStronglyConcaveOn_def`,
  `GameTheory.isDiagonallyStronglyConcaveOn_iff`,
  `GameTheory.IsDiagonallyStronglyConcaveOn.isDiagonallyStrictlyConcaveOn`: weighted negative
  pseudogradient operator and diagonal strict and strong concavity predicates.
- `GameTheory.forall_le_iff_inner_gradient_le_zero`,
  `GameTheory.isNashEquilibriumOn_iff_isVariationalInequalitySol_pseudogradient`: first-order
  optimality for differentiable concave functions and Rosen's variational inequality equivalence.
- `GameTheory.existsUnique_isNashEquilibriumOn_of_isDiagonallyStrictlyConcaveOn`,
  `GameTheory.existsUnique_isNashEquilibriumOn_of_isDiagonallyStronglyConcaveOn`: Rosen's compact
  finite-dimensional and strongly concave Hilbert-space equilibrium uniqueness theorems.
- `GameTheory.skewQuadraticPayoff`, `GameTheory.coupledQuadraticPayoff`,
  `GameTheory.isDiagonallyStronglyConcaveOn_skewQuadraticPayoff`,
  `GameTheory.existsUnique_isNashEquilibrium_skewQuadraticPayoff`,
  `GameTheory.not_isDiagonallyStrictlyConcaveOn_Icc_coupledQuadraticPayoff`,
  `GameTheory.exists_nontrivial_isDiagonallyStronglyConcaveOn`,
  `GameTheory.exists_nontrivial_not_isDiagonallyStronglyConcaveOn`,
  `GameTheory.exists_nontrivial_isDiagonallyStrictlyConcaveOn`,
  `GameTheory.exists_nontrivial_not_isDiagonallyStrictlyConcaveOn`: concrete two-player quadratic
  game witnesses and nontrivial separation witnesses.

## References

* Basharat Rashid, Majed Haddad, Shahid Mehraj Shah, *Bayesian Game Formulation of Power
  Allocation in Multiple Access Wiretap Channel with Incomplete CSI*, arXiv:2306.09209 (2023)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Topology

namespace GameTheory

section PiLpStrategySet

variable {ι : Type*} {E : ι → Type*}

/-- Coordinatewise product feasible strategy set $\{x \in \mathrm{PiLp}\ 2\ E : \forall i, x_i \in
S_i\}$ inside the $\ell^2$ direct sum `PiLp 2 E`. -/
def piLpStrategySet (S : ∀ i, Set (E i)) : Set (PiLp 2 E) :=
  {x : PiLp 2 E | ∀ i, x i ∈ S i}

/-- Definitional equality for `GameTheory.piLpStrategySet`. -/
theorem piLpStrategySet_def (S : ∀ i, Set (E i)) :
    piLpStrategySet S = {x : PiLp 2 E | ∀ i, x i ∈ S i} :=
  rfl

/-- Coordinatewise membership characterization for `GameTheory.piLpStrategySet`. -/
@[simp, grind =]
theorem mem_piLpStrategySet_iff {S : ∀ i, Set (E i)} {x : PiLp 2 E} :
    x ∈ piLpStrategySet S ↔ ∀ i, x i ∈ S i :=
  Iff.rfl

/-- If every player's feasible set `S i` is nonempty, then `piLpStrategySet S` is nonempty. -/
theorem nonempty_piLpStrategySet {S : ∀ i, Set (E i)} (hne : ∀ i, (S i).Nonempty) :
    (piLpStrategySet S).Nonempty :=
  ⟨WithLp.toLp 2 (fun i ↦ (hne i).some), fun i ↦ (hne i).some_mem⟩

/-- If every player's feasible set `S i` is convex over `ℝ`, then `piLpStrategySet S` is convex
over `ℝ` in `PiLp 2 E`. -/
theorem convex_piLpStrategySet [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)]
    {S : ∀ i, Set (E i)} (hconv : ∀ i, Convex ℝ (S i)) :
    Convex ℝ (piLpStrategySet S) :=
  fun _ hx _ hy _ _ ha hb hab i ↦ hconv i (hx i) (hy i) ha hb hab

/-- If every player's feasible set `S i` is closed, then `piLpStrategySet S` is closed in
`PiLp 2 E`. -/
theorem isClosed_piLpStrategySet [∀ i, TopologicalSpace (E i)] {S : ∀ i, Set (E i)}
    (hclosed : ∀ i, IsClosed (S i)) : IsClosed (piLpStrategySet S) := by
  have heq : piLpStrategySet S = ⋂ i, (fun x : PiLp 2 E ↦ x i) ⁻¹' S i := by
    ext x
    simp only [mem_piLpStrategySet_iff, Set.mem_iInter, Set.mem_preimage]
  rw [heq]
  exact isClosed_iInter fun i ↦ (hclosed i).preimage (PiLp.continuous_apply 2 E i)

/-- If every ambient space `E i` is complete and every feasible set `S i` is closed, then
`piLpStrategySet S` is complete in `PiLp 2 E`. -/
theorem isComplete_piLpStrategySet [∀ i, UniformSpace (E i)] [∀ i, CompleteSpace (E i)]
    {S : ∀ i, Set (E i)} (hclosed : ∀ i, IsClosed (S i)) :
    IsComplete (piLpStrategySet S) :=
  (isClosed_piLpStrategySet hclosed).isComplete

/-- If every player's feasible set `S i` is compact, then `piLpStrategySet S` is compact in
`PiLp 2 E`. -/
theorem isCompact_piLpStrategySet [∀ i, TopologicalSpace (E i)] {S : ∀ i, Set (E i)}
    (hcomp : ∀ i, IsCompact (S i)) : IsCompact (piLpStrategySet S) := by
  have himg : WithLp.toLp 2 '' Set.pi Set.univ S = piLpStrategySet S := by
    ext x
    simp only [Set.mem_image, Set.mem_pi, Set.mem_univ, forall_const, mem_piLpStrategySet_iff]
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ hy, fun hx ↦ ⟨WithLp.ofLp x, hx, WithLp.toLp_ofLp 2 x⟩⟩
  rw [← himg]
  exact (isCompact_univ_pi hcomp).image (PiLp.continuous_toLp 2 E)

end PiLpStrategySet

section FirstOrderConcaveOptimality

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- First-order optimality characterization for differentiable concave functions on convex subsets
of a complete real inner product space: if `f : F → ℝ` is concave on `C`, `x ∈ C`, and `f` is
Fréchet differentiable at `x`, then `x` maximizes `f` on `C` if and only if
`inner ℝ (gradient f x) (y - x) ≤ 0` for every `y ∈ C`. -/
theorem forall_le_iff_inner_gradient_le_zero {C : Set F} {f : F → ℝ} {x : F}
    (hconc : ConcaveOn ℝ C f) (hx : x ∈ C) (hdiff : DifferentiableAt ℝ f x) :
    (∀ y ∈ C, f y ≤ f x) ↔ ∀ y ∈ C, inner ℝ (gradient f x) (y - x) ≤ 0 := by
  have hline_deriv : ∀ y : F,
      HasDerivAt (fun t : ℝ ↦ f (x + t • (y - x))) (inner ℝ (gradient f x) (y - x)) 0 := by
    intro y
    have hg : HasDerivAt (fun t : ℝ ↦ x + t • (y - x)) (y - x) 0 := by
      simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const (y - x)).const_add x
    have hf0 : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • (y - x)) := by
      simpa only [zero_smul, add_zero] using hdiff.hasFDerivAt
    simpa only [Function.comp_def, inner_gradient_left] using
      HasFDerivAt.comp_hasDerivAt (0 : ℝ) hf0 hg
  refine ⟨fun hmax y hy ↦ ?_, fun hgrad y hy ↦ ?_⟩
  · have htend :=
      (hasDerivWithinAt_iff_tendsto_slope' Set.self_notMem_Ioi).mp (hline_deriv y).hasDerivWithinAt
    refine le_of_tendsto htend ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have hmem : x + t • (y - x) ∈ C := by
      have heq : (1 - t) • x + t • y = x + t • (y - x) := by
        rw [sub_smul, one_smul, smul_sub]
        abel
      rw [← heq]
      exact hconc.1 hx hy (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
    rw [slope_def_field, zero_smul, add_zero, sub_zero]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hmax _ hmem)) ht.1.le
  · have htend :=
      (hasDerivWithinAt_iff_tendsto_slope' Set.self_notMem_Ioi).mp (hline_deriv y).hasDerivWithinAt
    have hle_grad : f y - f x ≤ inner ℝ (gradient f x) (y - x) := by
      refine ge_of_tendsto htend ?_
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      have hconv_ineq := hconc.2 hx hy (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
      have heq : (1 - t) • x + t • y = x + t • (y - x) := by
        rw [sub_smul, one_smul, smul_sub]
        abel
      rw [heq] at hconv_ineq
      rw [slope_def_field, zero_smul, add_zero, sub_zero, le_div_iff₀ ht.1]
      dsimp only [smul_eq_mul] at hconv_ineq
      linarith
    linarith [hgrad y hy]

end FirstOrderConcaveOptimality

section WeightedPseudogradientAndVI

variable {ι : Type*} {E : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)] [∀ i, CompleteSpace (E i)]

/-- The `r`-weighted negative pseudogradient operator on `PiLp 2 E`, mapping a strategy profile `x`
to the coordinatewise negative weighted partial Riesz gradients
`(-r i) • gradient (fun y ↦ u i (Function.update (WithLp.ofLp x) i y)) (x i)`. -/
noncomputable def weightedNegPseudogradient [DecidableEq ι] (r : ι → ℝ)
    (u : ι → (∀ j, E j) → ℝ) (x : PiLp 2 E) : PiLp 2 E :=
  WithLp.toLp 2 (fun i ↦
    (-r i) • gradient (fun y ↦ u i (Function.update (WithLp.ofLp x) i y)) (x i))

/-- Definitional equality for `GameTheory.weightedNegPseudogradient`. -/
theorem weightedNegPseudogradient_def [DecidableEq ι] (r : ι → ℝ)
    (u : ι → (∀ j, E j) → ℝ) (x : PiLp 2 E) :
    weightedNegPseudogradient r u x = WithLp.toLp 2 (fun i ↦
      (-r i) • gradient (fun y ↦ u i (Function.update (WithLp.ofLp x) i y)) (x i)) :=
  rfl

/-- Coordinatewise evaluation of `GameTheory.weightedNegPseudogradient`. -/
@[simp, grind =]
theorem weightedNegPseudogradient_apply [DecidableEq ι] (r : ι → ℝ)
    (u : ι → (∀ j, E j) → ℝ) (x : PiLp 2 E) (i : ι) :
    weightedNegPseudogradient r u x i =
      (-r i) • gradient (fun y ↦ u i (Function.update (WithLp.ofLp x) i y)) (x i) :=
  rfl

/-- Inner product expansion of `weightedNegPseudogradient r u x` against `z : PiLp 2 E` across a
finite player set `ι`. -/
theorem inner_weightedNegPseudogradient_left [Fintype ι] [DecidableEq ι] (r : ι → ℝ)
    (u : ι → (∀ j, E j) → ℝ) (x z : PiLp 2 E) :
    inner ℝ (weightedNegPseudogradient r u x) z =
      ∑ i, (-r i) *
        inner ℝ (gradient (fun y ↦ u i (Function.update (WithLp.ofLp x) i y)) (x i)) (z i) := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [weightedNegPseudogradient_apply, real_inner_smul_left]

/-- A payoff profile `u` is diagonally strictly concave on `S` with weights `r` if its `r`-weighted
negative pseudogradient is strictly monotone on `piLpStrategySet S`. -/
def IsDiagonallyStrictlyConcaveOn [Fintype ι] [DecidableEq ι] (S : ∀ i, Set (E i)) (r : ι → ℝ)
    (u : ι → (∀ j, E j) → ℝ) : Prop :=
  IsStrictlyMonotoneOperatorOn (piLpStrategySet S) (weightedNegPseudogradient r u)

/-- Definitional equality for `GameTheory.IsDiagonallyStrictlyConcaveOn`. -/
theorem isDiagonallyStrictlyConcaveOn_def [Fintype ι] [DecidableEq ι] (S : ∀ i, Set (E i))
    (r : ι → ℝ) (u : ι → (∀ j, E j) → ℝ) :
    IsDiagonallyStrictlyConcaveOn S r u =
      IsStrictlyMonotoneOperatorOn (piLpStrategySet S) (weightedNegPseudogradient r u) :=
  rfl

/-- Logical characterization of `GameTheory.IsDiagonallyStrictlyConcaveOn` via strict monotonicity
of `weightedNegPseudogradient r u` on `piLpStrategySet S`. -/
@[simp, grind =]
theorem isDiagonallyStrictlyConcaveOn_iff [Fintype ι] [DecidableEq ι] {S : ∀ i, Set (E i)}
    {r : ι → ℝ} {u : ι → (∀ j, E j) → ℝ} :
    IsDiagonallyStrictlyConcaveOn S r u ↔
      IsStrictlyMonotoneOperatorOn (piLpStrategySet S) (weightedNegPseudogradient r u) :=
  Iff.rfl

/-- A payoff profile `u` is `α`-strongly diagonally concave on `S` with weights `r` if its
`r`-weighted negative pseudogradient is `α`-strongly monotone on `piLpStrategySet S`. -/
def IsDiagonallyStronglyConcaveOn [Fintype ι] [DecidableEq ι] (S : ∀ i, Set (E i)) (r : ι → ℝ)
    (α : ℝ) (u : ι → (∀ j, E j) → ℝ) : Prop :=
  IsStronglyMonotoneOperatorOn (piLpStrategySet S) α (weightedNegPseudogradient r u)

/-- Definitional equality for `GameTheory.IsDiagonallyStronglyConcaveOn`. -/
theorem isDiagonallyStronglyConcaveOn_def [Fintype ι] [DecidableEq ι] (S : ∀ i, Set (E i))
    (r : ι → ℝ) (α : ℝ) (u : ι → (∀ j, E j) → ℝ) :
    IsDiagonallyStronglyConcaveOn S r α u =
      IsStronglyMonotoneOperatorOn (piLpStrategySet S) α (weightedNegPseudogradient r u) :=
  rfl

/-- Logical characterization of `GameTheory.IsDiagonallyStronglyConcaveOn` via `α`-strong
monotonicity of `weightedNegPseudogradient r u` on `piLpStrategySet S`. -/
@[simp, grind =]
theorem isDiagonallyStronglyConcaveOn_iff [Fintype ι] [DecidableEq ι] {S : ∀ i, Set (E i)}
    {r : ι → ℝ} {α : ℝ} {u : ι → (∀ j, E j) → ℝ} :
    IsDiagonallyStronglyConcaveOn S r α u ↔
      IsStronglyMonotoneOperatorOn (piLpStrategySet S) α (weightedNegPseudogradient r u) :=
  Iff.rfl

/-- Every `α`-strongly diagonally concave game on `S` with modulus `0 < α` is diagonally strictly
concave on `S`. -/
theorem IsDiagonallyStronglyConcaveOn.isDiagonallyStrictlyConcaveOn [Fintype ι] [DecidableEq ι]
    {S : ∀ i, Set (E i)} {r : ι → ℝ} {α : ℝ} {u : ι → (∀ j, E j) → ℝ}
    (h : IsDiagonallyStronglyConcaveOn S r α u) (hα : 0 < α) :
    IsDiagonallyStrictlyConcaveOn S r u := by
  rw [isDiagonallyStrictlyConcaveOn_iff]
  rw [isDiagonallyStronglyConcaveOn_iff] at h
  exact h.isStrictlyMonotoneOperatorOn hα

/-- **Rosen's variational inequality equivalence** for smooth concave games: when player weights
`r i` are strictly positive and every unilateral payoff section `y ↦ u i (Function.update x i y)`
for `x ∈ Set.pi Set.univ S` is concave on `S i` and Fréchet differentiable at `x i`, a profile
`x : PiLp 2 E` is a pure Nash equilibrium on `S` if and only if `x` solves the Stampacchia
variational inequality on `piLpStrategySet S` for `weightedNegPseudogradient r u`. -/
theorem isNashEquilibriumOn_iff_isVariationalInequalitySol_pseudogradient
    [Fintype ι] [DecidableEq ι] {S : ∀ i, Set (E i)} {r : ι → ℝ} {u : ι → (∀ j, E j) → ℝ}
    (hr : ∀ i, 0 < r i)
    (hconc : ∀ i, ∀ x ∈ Set.pi Set.univ S, ConcaveOn ℝ (S i) (fun y ↦ u i (Function.update x i y)))
    (hdiff : ∀ i, ∀ x ∈ Set.pi Set.univ S,
      DifferentiableAt ℝ (fun y ↦ u i (Function.update x i y)) (x i))
    {x : PiLp 2 E} :
    IsNashEquilibriumOn S u (WithLp.ofLp x) ↔
      IsVariationalInequalitySol (piLpStrategySet S) (weightedNegPseudogradient r u) x := by
  rw [isNashEquilibriumOn_iff, isVariationalInequalitySol_iff, mem_piLpStrategySet_iff]
  refine and_congr_right fun hx ↦ ?_
  have hx_pi : WithLp.ofLp x ∈ Set.pi Set.univ S := fun i _ ↦ hx i
  refine ⟨fun hnash y hy ↦ ?_, fun hvi i yi hyi ↦ ?_⟩
  · rw [mem_piLpStrategySet_iff] at hy
    rw [inner_weightedNegPseudogradient_left]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    have hmax : ∀ z ∈ S i,
        u i (Function.update (WithLp.ofLp x) i z) ≤
          u i (Function.update (WithLp.ofLp x) i (x i)) := by
      intro z hz
      rw [Function.update_eq_self]
      exact hnash i z hz
    have hgrad_le := (forall_le_iff_inner_gradient_le_zero
      (hconc i (WithLp.ofLp x) hx_pi) (hx i) (hdiff i (WithLp.ofLp x) hx_pi)).mp hmax (y i) (hy i)
    exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (hr i).le) hgrad_le
  · suffices ∀ z ∈ S i,
        u i (Function.update (WithLp.ofLp x) i z) ≤
          u i (Function.update (WithLp.ofLp x) i (x i)) by
      simpa only [Function.update_eq_self] using this yi hyi
    rw [forall_le_iff_inner_gradient_le_zero
      (hconc i (WithLp.ofLp x) hx_pi) (hx i) (hdiff i (WithLp.ofLp x) hx_pi)]
    intro z hz
    let y : PiLp 2 E := WithLp.toLp 2 (Function.update (WithLp.ofLp x) i z)
    have hy_mem : y ∈ piLpStrategySet S := by
      rw [mem_piLpStrategySet_iff]
      intro j
      rcases eq_or_ne j i with rfl | hne
      · simpa only [y, PiLp.toLp_apply, Function.update_self] using hz
      · simpa only [y, PiLp.toLp_apply, Function.update_of_ne hne] using hx j
    have htest := hvi y hy_mem
    rw [inner_weightedNegPseudogradient_left] at htest
    have hsum : (∑ j, (-r j) *
        inner ℝ (gradient (fun w ↦ u j (Function.update (WithLp.ofLp x) j w)) (x j))
          ((y - x) j)) =
        (-r i) *
          inner ℝ (gradient (fun w ↦ u i (Function.update (WithLp.ofLp x) i w)) (x i))
            (z - x i) := by
      rw [Finset.sum_eq_single i]
      · simp only [y, PiLp.sub_apply, Function.update_self]
      · intro j _ hne
        simp only [y, PiLp.sub_apply, Function.update_of_ne hne, sub_self,
          inner_zero_right, mul_zero]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    rw [hsum, neg_mul, neg_nonneg] at htest
    exact nonpos_of_mul_nonpos_right htest (hr i)

/-- **Strongly concave Hilbert-space uniqueness theorem**: over complete real inner product strategy
spaces `E i` (without finite-dimensionality or compactness), if every `S i` is nonempty and closed,
every weight `r i` is positive, unilateral payoff sections are concave on `S i` and differentiable
at own actions, and `weightedNegPseudogradient r u` is `α`-strongly monotone (`0 < α`) and
`L`-Lipschitz (`α ≤ L`) on `piLpStrategySet S`, then `u` admits a unique pure Nash equilibrium on
`S`. -/
theorem existsUnique_isNashEquilibriumOn_of_isDiagonallyStronglyConcaveOn
    [Fintype ι] [DecidableEq ι] {S : ∀ i, Set (E i)} {r : ι → ℝ} {α L : ℝ}
    {u : ι → (∀ j, E j) → ℝ} (hne : ∀ i, (S i).Nonempty) (hclosed : ∀ i, IsClosed (S i))
    (hr : ∀ i, 0 < r i)
    (hconc : ∀ i, ∀ x ∈ Set.pi Set.univ S, ConcaveOn ℝ (S i) (fun y ↦ u i (Function.update x i y)))
    (hdiff : ∀ i, ∀ x ∈ Set.pi Set.univ S,
      DifferentiableAt ℝ (fun y ↦ u i (Function.update x i y)) (x i))
    (hα : 0 < α) (hL : α ≤ L) (hstrong : IsDiagonallyStronglyConcaveOn S r α u)
    (hlip : ∀ x ∈ piLpStrategySet S, ∀ y ∈ piLpStrategySet S,
      ‖weightedNegPseudogradient r u x - weightedNegPseudogradient r u y‖ ≤ L * ‖x - y‖) :
    ∃! x : ∀ i, E i, IsNashEquilibriumOn S u x := by
  have hx₀ : (fun j ↦ (hne j).some) ∈ Set.pi Set.univ S := fun j _ ↦ (hne j).some_mem
  have hconv : Convex ℝ (piLpStrategySet S) :=
    convex_piLpStrategySet fun i ↦ (hconc i _ hx₀).1
  rw [isDiagonallyStronglyConcaveOn_iff] at hstrong
  obtain ⟨z, hz, hz_uniq⟩ := existsUnique_isVariationalInequalitySol_of_stronglyMonotone
    (nonempty_piLpStrategySet hne) (isComplete_piLpStrategySet hclosed) hconv hα hL hstrong hlip
  refine ⟨WithLp.ofLp z,
    (isNashEquilibriumOn_iff_isVariationalInequalitySol_pseudogradient hr hconc hdiff).mpr hz,
    fun y hy ↦ ?_⟩
  have hy_vi : IsVariationalInequalitySol (piLpStrategySet S) (weightedNegPseudogradient r u)
      (WithLp.toLp 2 y) :=
    (isNashEquilibriumOn_iff_isVariationalInequalitySol_pseudogradient hr hconc hdiff).mp hy
  exact congrArg WithLp.ofLp (hz_uniq (WithLp.toLp 2 y) hy_vi)

end WeightedPseudogradientAndVI

section FiniteDimensionalRosen

variable {ι : Type*} {E : ι → Type*} [Fintype ι] [DecidableEq ι]
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
  [∀ i, FiniteDimensional ℝ (E i)]

/-- **Rosen's compact concave uniqueness theorem**: over finite-dimensional real inner product
strategy spaces `E i`, if every `S i` is nonempty and compact, every weight `r i` is positive,
unilateral payoff sections are concave on `S i` and differentiable at own actions, and
`weightedNegPseudogradient r u` is continuous and diagonally strictly concave on
`piLpStrategySet S`, then `u` admits a unique pure Nash equilibrium on `S`. -/
theorem existsUnique_isNashEquilibriumOn_of_isDiagonallyStrictlyConcaveOn
    {S : ∀ i, Set (E i)} {r : ι → ℝ} {u : ι → (∀ j, E j) → ℝ}
    (hne : ∀ i, (S i).Nonempty) (hcomp : ∀ i, IsCompact (S i)) (hr : ∀ i, 0 < r i)
    (hconc : ∀ i, ∀ x ∈ Set.pi Set.univ S, ConcaveOn ℝ (S i) (fun y ↦ u i (Function.update x i y)))
    (hdiff : ∀ i, ∀ x ∈ Set.pi Set.univ S,
      DifferentiableAt ℝ (fun y ↦ u i (Function.update x i y)) (x i))
    (hcont : ContinuousOn (weightedNegPseudogradient r u) (piLpStrategySet S))
    (hdsc : IsDiagonallyStrictlyConcaveOn S r u) :
    ∃! x : ∀ i, E i, IsNashEquilibriumOn S u x := by
  have hx₀ : (fun j ↦ (hne j).some) ∈ Set.pi Set.univ S := fun j _ ↦ (hne j).some_mem
  have hconv : Convex ℝ (piLpStrategySet S) :=
    convex_piLpStrategySet fun i ↦ (hconc i _ hx₀).1
  obtain ⟨z, hz⟩ := exists_isVariationalInequalitySol_of_compact_convex
    (nonempty_piLpStrategySet hne) (isCompact_piLpStrategySet hcomp) hconv hcont
  rw [isDiagonallyStrictlyConcaveOn_iff] at hdsc
  refine ⟨WithLp.ofLp z,
    (isNashEquilibriumOn_iff_isVariationalInequalitySol_pseudogradient hr hconc hdiff).mpr hz,
    fun y hy ↦ ?_⟩
  have hy_vi : IsVariationalInequalitySol (piLpStrategySet S) (weightedNegPseudogradient r u)
      (WithLp.toLp 2 y) :=
    (isNashEquilibriumOn_iff_isVariationalInequalitySol_pseudogradient hr hconc hdiff).mp hy
  exact congrArg WithLp.ofLp
    (eq_of_isVariationalInequalitySol_of_isStrictlyMonotoneOperatorOn hdsc hy_vi hz)

end FiniteDimensionalRosen

section QuadraticSeparationWitnesses

private lemma strictConcaveOn_neg_half_sq_add_linear (c : ℝ) {C : Set ℝ} (hC : Convex ℝ C) :
    StrictConcaveOn ℝ C (fun y : ℝ ↦ -(1 / 2) * y ^ 2 + c * y) := by
  refine ⟨hC, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  dsimp only [smul_eq_mul]
  have hsq : 0 < (x - y) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hxy)
  have hpos : 0 < (1 / 2) * a * b * (x - y) ^ 2 := by positivity
  have hid : (-(1 / 2) * (a * x + b * y) ^ 2 + c * (a * x + b * y)) -
      (a * (-(1 / 2) * x ^ 2 + c * x) + b * (-(1 / 2) * y ^ 2 + c * y)) =
      (1 / 2) * a * b * (x - y) ^ 2 := by
    have hb_eq : b = 1 - a := by linarith
    rw [hb_eq]
    ring
  linarith

private lemma hasGradientAt_neg_half_sq_add_linear (c x : ℝ) :
    HasGradientAt (fun y : ℝ ↦ -(1 / 2) * y ^ 2 + c * y) (-x + c) x := by
  have hd : HasDerivAt (fun y : ℝ ↦ -(1 / 2) * y ^ 2 + c * y) (-x + c) x := by
    have h1 : HasDerivAt (fun y : ℝ ↦ -(1 / 2) * y ^ 2) (-(1 / 2) * (2 * x ^ 1)) x :=
      (hasDerivAt_pow 2 x).const_mul (-(1 / 2 : ℝ))
    have h2 : HasDerivAt (fun y : ℝ ↦ c * y) (c * 1) x :=
      (hasDerivAt_id' x).const_mul c
    have hsum := h1.add h2
    convert hsum using 1
    ring
  simpa only [RCLike.conj_to_real] using hd.hasGradientAt

/-- Non-potential skew-coupled two-player quadratic concave game on `ℝ²` with payoffs
$u_0(x) = -\frac{1}{2} x_0^2 + \frac{1}{2} x_0 x_1$ and
$u_1(x) = -\frac{1}{2} x_1^2 - \frac{1}{2} x_0 x_1$. -/
noncomputable def skewQuadraticPayoff (i : Fin 2) (x : Fin 2 → ℝ) : ℝ :=
  if i = 0 then -(1 / 2) * (x 0) ^ 2 + (1 / 2) * (x 0 * x 1)
  else -(1 / 2) * (x 1) ^ 2 - (1 / 2) * (x 0 * x 1)

/-- Definitional equality for `GameTheory.skewQuadraticPayoff`. -/
theorem skewQuadraticPayoff_def (i : Fin 2) (x : Fin 2 → ℝ) :
    skewQuadraticPayoff i x =
      if i = 0 then -(1 / 2) * (x 0) ^ 2 + (1 / 2) * (x 0 * x 1)
      else -(1 / 2) * (x 1) ^ 2 - (1 / 2) * (x 0 * x 1) :=
  rfl

/-- Player `0` payoff in `GameTheory.skewQuadraticPayoff`. -/
@[simp, grind =]
theorem skewQuadraticPayoff_zero (x : Fin 2 → ℝ) :
    skewQuadraticPayoff 0 x = -(1 / 2) * (x 0) ^ 2 + (1 / 2) * (x 0 * x 1) :=
  rfl

/-- Player `1` payoff in `GameTheory.skewQuadraticPayoff`. -/
@[simp, grind =]
theorem skewQuadraticPayoff_one (x : Fin 2 → ℝ) :
    skewQuadraticPayoff 1 x = -(1 / 2) * (x 1) ^ 2 - (1 / 2) * (x 0 * x 1) :=
  rfl

private lemma skewQuadraticPayoff_update_zero (x : Fin 2 → ℝ) :
    (fun y ↦ skewQuadraticPayoff 0 (Function.update x 0 y)) =
      fun y : ℝ ↦ -(1 / 2) * y ^ 2 + ((1 / 2) * x 1) * y := by
  ext y
  simp only [skewQuadraticPayoff_zero, Function.update_self,
    Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
  ring

private lemma skewQuadraticPayoff_update_one (x : Fin 2 → ℝ) :
    (fun y ↦ skewQuadraticPayoff 1 (Function.update x 1 y)) =
      fun y : ℝ ↦ -(1 / 2) * y ^ 2 + (-(1 / 2) * x 0) * y := by
  ext y
  simp only [skewQuadraticPayoff_one, Function.update_self,
    Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
  ring

/-- Every unilateral payoff section of `skewQuadraticPayoff` is strictly concave on any convex set
`C ⊆ ℝ`. -/
theorem strictConcaveOn_skewQuadraticPayoff (i : Fin 2) (x : Fin 2 → ℝ) {C : Set ℝ}
    (hC : Convex ℝ C) :
    StrictConcaveOn ℝ C (fun y ↦ skewQuadraticPayoff i (Function.update x i y)) := by
  revert i
  rw [Fin.forall_fin_two]
  refine ⟨?_, ?_⟩
  · rw [skewQuadraticPayoff_update_zero]
    exact strictConcaveOn_neg_half_sq_add_linear _ hC
  · rw [skewQuadraticPayoff_update_one]
    exact strictConcaveOn_neg_half_sq_add_linear _ hC

/-- Every unilateral payoff section of `skewQuadraticPayoff` is Fréchet differentiable
everywhere. -/
theorem differentiableAt_skewQuadraticPayoff (i : Fin 2) (x : Fin 2 → ℝ) (z : ℝ) :
    DifferentiableAt ℝ (fun y ↦ skewQuadraticPayoff i (Function.update x i y)) z := by
  revert i
  rw [Fin.forall_fin_two]
  refine ⟨?_, ?_⟩
  · rw [skewQuadraticPayoff_update_zero]
    exact (hasGradientAt_neg_half_sq_add_linear _ z).differentiableAt
  · rw [skewQuadraticPayoff_update_one]
    exact (hasGradientAt_neg_half_sq_add_linear _ z).differentiableAt

/-- First coordinate of the unit-weight negative pseudogradient of `skewQuadraticPayoff`:
$g_1(x)_0 = x_0 - \frac{1}{2} x_1$. -/
theorem weightedNegPseudogradient_skewQuadraticPayoff_zero (x : EuclideanSpace ℝ (Fin 2)) :
    weightedNegPseudogradient (fun _ ↦ 1) skewQuadraticPayoff x 0 = x 0 - (1 / 2) * x 1 := by
  rw [weightedNegPseudogradient_apply, skewQuadraticPayoff_update_zero,
    (hasGradientAt_neg_half_sq_add_linear ((1 / 2) * x 1) (x 0)).gradient, smul_eq_mul]
  ring

/-- Second coordinate of the unit-weight negative pseudogradient of `skewQuadraticPayoff`:
$g_1(x)_1 = x_1 + \frac{1}{2} x_0$. -/
theorem weightedNegPseudogradient_skewQuadraticPayoff_one (x : EuclideanSpace ℝ (Fin 2)) :
    weightedNegPseudogradient (fun _ ↦ 1) skewQuadraticPayoff x 1 = x 1 + (1 / 2) * x 0 := by
  rw [weightedNegPseudogradient_apply, skewQuadraticPayoff_update_one,
    (hasGradientAt_neg_half_sq_add_linear (-(1 / 2) * x 0) (x 1)).gradient, smul_eq_mul]
  ring

/-- `skewQuadraticPayoff` is `1`-strongly diagonally concave with unit weights on every product
strategy set `S : Fin 2 → Set ℝ`. -/
theorem isDiagonallyStronglyConcaveOn_skewQuadraticPayoff (S : Fin 2 → Set ℝ) :
    IsDiagonallyStronglyConcaveOn S (fun _ ↦ 1) 1 skewQuadraticPayoff := by
  rw [isDiagonallyStronglyConcaveOn_iff, isStronglyMonotoneOperatorOn_iff]
  intro x _ y _
  rw [PiLp.inner_apply, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [PiLp.sub_apply, weightedNegPseudogradient_skewQuadraticPayoff_zero,
    weightedNegPseudogradient_skewQuadraticPayoff_one, RCLike.inner_apply, conj_trivial]
  linarith

/-- `skewQuadraticPayoff` is diagonally strictly concave with unit weights on every product
strategy set `S : Fin 2 → Set ℝ`. -/
theorem isDiagonallyStrictlyConcaveOn_skewQuadraticPayoff (S : Fin 2 → Set ℝ) :
    IsDiagonallyStrictlyConcaveOn S (fun _ ↦ 1) skewQuadraticPayoff :=
  (isDiagonallyStronglyConcaveOn_skewQuadraticPayoff S).isDiagonallyStrictlyConcaveOn one_pos

/-- Exact Euclidean Lipschitz scaling of the unit-weight negative pseudogradient of
`skewQuadraticPayoff` with constant $\frac{\sqrt{5}}{2}$. -/
theorem norm_weightedNegPseudogradient_skewQuadraticPayoff_sub
    (x y : EuclideanSpace ℝ (Fin 2)) :
    ‖weightedNegPseudogradient (fun _ ↦ 1) skewQuadraticPayoff x -
        weightedNegPseudogradient (fun _ ↦ 1) skewQuadraticPayoff y‖ =
      (Real.sqrt 5 / 2) * ‖x - y‖ := by
  have hsq : ‖weightedNegPseudogradient (fun _ ↦ 1) skewQuadraticPayoff x -
        weightedNegPseudogradient (fun _ ↦ 1) skewQuadraticPayoff y‖ ^ 2 =
      ((Real.sqrt 5 / 2) * ‖x - y‖) ^ 2 := by
    rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5),
      EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, weightedNegPseudogradient_skewQuadraticPayoff_zero,
      weightedNegPseudogradient_skewQuadraticPayoff_one]
    ring
  have hnonneg : 0 ≤ (Real.sqrt 5 / 2) * ‖x - y‖ := by positivity
  nlinarith [norm_nonneg (weightedNegPseudogradient (fun _ ↦ 1) skewQuadraticPayoff x -
    weightedNegPseudogradient (fun _ ↦ 1) skewQuadraticPayoff y)]

/-- Continuity of the unit-weight negative pseudogradient of `skewQuadraticPayoff`. -/
theorem continuous_weightedNegPseudogradient_skewQuadraticPayoff :
    Continuous (weightedNegPseudogradient (fun _ ↦ 1) skewQuadraticPayoff) := by
  let c : NNReal := ⟨Real.sqrt 5 / 2, div_nonneg (Real.sqrt_nonneg 5) zero_le_two⟩
  have hlip : LipschitzWith c (weightedNegPseudogradient (fun _ ↦ 1) skewQuadraticPayoff) := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    simp only [c, dist_eq_norm]
    exact (norm_weightedNegPseudogradient_skewQuadraticPayoff_sub x y).le
  exact hlip.continuous

/-- Unbounded unique Nash equilibrium existence for `skewQuadraticPayoff` on `ℝ²` via the strongly
concave Hilbert-space uniqueness theorem. -/
theorem existsUnique_isNashEquilibrium_skewQuadraticPayoff :
    ∃! x : Fin 2 → ℝ, IsNashEquilibrium skewQuadraticPayoff x := by
  have hL : (1 : ℝ) ≤ Real.sqrt 5 / 2 := by
    have h45 : (2 : ℝ) ≤ Real.sqrt 5 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_le_sqrt (by norm_num)
    linarith
  obtain ⟨x, hx, huniq⟩ := existsUnique_isNashEquilibriumOn_of_isDiagonallyStronglyConcaveOn
    (S := fun _ ↦ Set.univ) (r := fun _ ↦ 1) (α := 1) (L := Real.sqrt 5 / 2)
    (fun _ ↦ Set.univ_nonempty) (fun _ ↦ isClosed_univ) (fun _ ↦ one_pos)
    (fun i z _ ↦ (strictConcaveOn_skewQuadraticPayoff i z convex_univ).concaveOn)
    (fun i z _ ↦ differentiableAt_skewQuadraticPayoff i z (z i))
    one_pos hL (isDiagonallyStronglyConcaveOn_skewQuadraticPayoff _)
    (fun x _ y _ ↦ (norm_weightedNegPseudogradient_skewQuadraticPayoff_sub x y).le)
  exact ⟨x, isNashEquilibriumOn_univ_iff.mp hx,
    fun y hy ↦ huniq y (isNashEquilibriumOn_univ_iff.mpr hy)⟩

/-- `(0, 0)` is the unique unconstrained pure Nash equilibrium of `skewQuadraticPayoff` on `ℝ²`. -/
theorem isNashEquilibrium_skewQuadraticPayoff_iff (x : Fin 2 → ℝ) :
    IsNashEquilibrium skewQuadraticPayoff x ↔ x = 0 := by
  have hzero : IsNashEquilibrium skewQuadraticPayoff 0 := by
    rw [isNashEquilibrium_iff, Fin.forall_fin_two]
    refine ⟨fun y ↦ ?_, fun y ↦ ?_⟩
    · simp only [skewQuadraticPayoff_zero, Function.update_self,
        Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0), Pi.zero_apply, mul_zero, add_zero]
      nlinarith [sq_nonneg y]
    · simp only [skewQuadraticPayoff_one, Function.update_self,
        Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1), Pi.zero_apply, zero_mul, mul_zero,
        sub_zero]
      nlinarith [sq_nonneg y]
  obtain ⟨_, _, huniq⟩ := existsUnique_isNashEquilibrium_skewQuadraticPayoff
  exact ⟨fun hx ↦ (huniq x hx).trans (huniq 0 hzero).symm, fun h ↦ h ▸ hzero⟩

/-- Compact-box unique Nash equilibrium existence for `skewQuadraticPayoff` on `[-1, 1]²` via
Rosen's compact finite-dimensional uniqueness theorem. -/
theorem existsUnique_isNashEquilibriumOn_Icc_skewQuadraticPayoff :
    ∃! x : Fin 2 → ℝ, IsNashEquilibriumOn (fun _ ↦ Set.Icc (-1 : ℝ) 1) skewQuadraticPayoff x :=
  existsUnique_isNashEquilibriumOn_of_isDiagonallyStrictlyConcaveOn
    (fun _ ↦ Set.nonempty_Icc.mpr (by norm_num)) (fun _ ↦ isCompact_Icc) (fun _ ↦ one_pos)
    (fun i z _ ↦ (strictConcaveOn_skewQuadraticPayoff i z (convex_Icc (-1) 1)).concaveOn)
    (fun i z _ ↦ differentiableAt_skewQuadraticPayoff i z (z i))
    continuous_weightedNegPseudogradient_skewQuadraticPayoff.continuousOn
    (isDiagonallyStrictlyConcaveOn_skewQuadraticPayoff _)

/-- `skewQuadraticPayoff` admits no exact potential function `Φ : (Fin 2 → ℝ) → ℝ` on `ℝ²`
(confirming that Rosen's diagonal strict concavity covers genuinely non-potential smooth games). -/
theorem not_exists_exact_potential_skewQuadraticPayoff :
    ¬ ∃ Φ : (Fin 2 → ℝ) → ℝ, ∀ (x : Fin 2 → ℝ) (i : Fin 2) (y : ℝ),
        skewQuadraticPayoff i (Function.update x i y) - skewQuadraticPayoff i x =
          Φ (Function.update x i y) - Φ x := by
  rintro ⟨Φ, hΦ⟩
  let p00 : Fin 2 → ℝ := 0
  let p10 : Fin 2 → ℝ := Function.update p00 0 1
  let p01 : Fin 2 → ℝ := Function.update p00 1 1
  have h1 : skewQuadraticPayoff 0 p10 - skewQuadraticPayoff 0 p00 = Φ p10 - Φ p00 :=
    hΦ p00 0 1
  have h2 : skewQuadraticPayoff 1 (Function.update p10 1 1) - skewQuadraticPayoff 1 p10 =
      Φ (Function.update p10 1 1) - Φ p10 :=
    hΦ p10 1 1
  have h3 : skewQuadraticPayoff 1 p01 - skewQuadraticPayoff 1 p00 = Φ p01 - Φ p00 :=
    hΦ p00 1 1
  have h4 : skewQuadraticPayoff 0 (Function.update p01 0 1) - skewQuadraticPayoff 0 p01 =
      Φ (Function.update p01 0 1) - Φ p01 :=
    hΦ p01 0 1
  have hcomm : Function.update p10 1 1 = Function.update p01 0 1 := by
    ext j
    revert j
    rw [Fin.forall_fin_two]
    exact ⟨rfl, rfl⟩
  rw [hcomm] at h2
  simp only [p00, p10, p01, skewQuadraticPayoff_zero, skewQuadraticPayoff_one,
    Function.update_self, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0),
    Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1), Pi.zero_apply] at h1 h2 h3 h4
  linarith

/-- Symmetric strongly coupled two-player strictly concave quadratic game on `ℝ²` with payoffs
$v_0(x) = -\frac{1}{2} x_0^2 + 2 x_0 x_1$ and $v_1(x) = -\frac{1}{2} x_1^2 + 2 x_0 x_1$. -/
noncomputable def coupledQuadraticPayoff (i : Fin 2) (x : Fin 2 → ℝ) : ℝ :=
  if i = 0 then -(1 / 2) * (x 0) ^ 2 + 2 * (x 0 * x 1)
  else -(1 / 2) * (x 1) ^ 2 + 2 * (x 0 * x 1)

/-- Definitional equality for `GameTheory.coupledQuadraticPayoff`. -/
theorem coupledQuadraticPayoff_def (i : Fin 2) (x : Fin 2 → ℝ) :
    coupledQuadraticPayoff i x =
      if i = 0 then -(1 / 2) * (x 0) ^ 2 + 2 * (x 0 * x 1)
      else -(1 / 2) * (x 1) ^ 2 + 2 * (x 0 * x 1) :=
  rfl

/-- Player `0` payoff in `GameTheory.coupledQuadraticPayoff`. -/
@[simp, grind =]
theorem coupledQuadraticPayoff_zero (x : Fin 2 → ℝ) :
    coupledQuadraticPayoff 0 x = -(1 / 2) * (x 0) ^ 2 + 2 * (x 0 * x 1) :=
  rfl

/-- Player `1` payoff in `GameTheory.coupledQuadraticPayoff`. -/
@[simp, grind =]
theorem coupledQuadraticPayoff_one (x : Fin 2 → ℝ) :
    coupledQuadraticPayoff 1 x = -(1 / 2) * (x 1) ^ 2 + 2 * (x 0 * x 1) :=
  rfl

private lemma coupledQuadraticPayoff_update_zero (x : Fin 2 → ℝ) :
    (fun y ↦ coupledQuadraticPayoff 0 (Function.update x 0 y)) =
      fun y : ℝ ↦ -(1 / 2) * y ^ 2 + (2 * x 1) * y := by
  ext y
  simp only [coupledQuadraticPayoff_zero, Function.update_self,
    Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
  ring

private lemma coupledQuadraticPayoff_update_one (x : Fin 2 → ℝ) :
    (fun y ↦ coupledQuadraticPayoff 1 (Function.update x 1 y)) =
      fun y : ℝ ↦ -(1 / 2) * y ^ 2 + (2 * x 0) * y := by
  ext y
  simp only [coupledQuadraticPayoff_one, Function.update_self,
    Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
  ring

/-- Every unilateral payoff section of `coupledQuadraticPayoff` is strictly concave on any convex
set `C ⊆ ℝ`. -/
theorem strictConcaveOn_coupledQuadraticPayoff (i : Fin 2) (x : Fin 2 → ℝ) {C : Set ℝ}
    (hC : Convex ℝ C) :
    StrictConcaveOn ℝ C (fun y ↦ coupledQuadraticPayoff i (Function.update x i y)) := by
  revert i
  rw [Fin.forall_fin_two]
  refine ⟨?_, ?_⟩
  · rw [coupledQuadraticPayoff_update_zero]
    exact strictConcaveOn_neg_half_sq_add_linear _ hC
  · rw [coupledQuadraticPayoff_update_one]
    exact strictConcaveOn_neg_half_sq_add_linear _ hC

/-- Every unilateral payoff section of `coupledQuadraticPayoff` is Fréchet differentiable
everywhere. -/
theorem differentiableAt_coupledQuadraticPayoff (i : Fin 2) (x : Fin 2 → ℝ) (z : ℝ) :
    DifferentiableAt ℝ (fun y ↦ coupledQuadraticPayoff i (Function.update x i y)) z := by
  revert i
  rw [Fin.forall_fin_two]
  refine ⟨?_, ?_⟩
  · rw [coupledQuadraticPayoff_update_zero]
    exact (hasGradientAt_neg_half_sq_add_linear _ z).differentiableAt
  · rw [coupledQuadraticPayoff_update_one]
    exact (hasGradientAt_neg_half_sq_add_linear _ z).differentiableAt

/-- First coordinate of the unit-weight negative pseudogradient of `coupledQuadraticPayoff`:
$g_1(x)_0 = x_0 - 2 x_1$. -/
theorem weightedNegPseudogradient_coupledQuadraticPayoff_zero (x : EuclideanSpace ℝ (Fin 2)) :
    weightedNegPseudogradient (fun _ ↦ 1) coupledQuadraticPayoff x 0 = x 0 - 2 * x 1 := by
  rw [weightedNegPseudogradient_apply, coupledQuadraticPayoff_update_zero,
    (hasGradientAt_neg_half_sq_add_linear (2 * x 1) (x 0)).gradient, smul_eq_mul]
  ring

/-- Second coordinate of the unit-weight negative pseudogradient of `coupledQuadraticPayoff`:
$g_1(x)_1 = x_1 - 2 x_0$. -/
theorem weightedNegPseudogradient_coupledQuadraticPayoff_one (x : EuclideanSpace ℝ (Fin 2)) :
    weightedNegPseudogradient (fun _ ↦ 1) coupledQuadraticPayoff x 1 = x 1 - 2 * x 0 := by
  rw [weightedNegPseudogradient_apply, coupledQuadraticPayoff_update_one,
    (hasGradientAt_neg_half_sq_add_linear (2 * x 0) (x 1)).gradient, smul_eq_mul]
  ring

/-- Despite having strictly concave smooth unilateral payoff sections, `coupledQuadraticPayoff` is
not diagonally strictly concave with unit weights on `[-1, 1]²`. -/
theorem not_isDiagonallyStrictlyConcaveOn_Icc_coupledQuadraticPayoff :
    ¬ IsDiagonallyStrictlyConcaveOn (fun _ ↦ Set.Icc (-1 : ℝ) 1) (fun _ ↦ 1)
        coupledQuadraticPayoff := by
  rw [isDiagonallyStrictlyConcaveOn_iff, isStrictlyMonotoneOperatorOn_iff]
  intro hstrict
  let p1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun _ ↦ 1)
  have hp1_mem : p1 ∈ piLpStrategySet (fun _ ↦ Set.Icc (-1 : ℝ) 1) := by
    rw [mem_piLpStrategySet_iff]
    intro _
    exact ⟨by norm_num, le_rfl⟩
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ piLpStrategySet (fun _ ↦ Set.Icc (-1 : ℝ) 1) := by
    rw [mem_piLpStrategySet_iff]
    intro _
    exact ⟨by norm_num, zero_le_one⟩
  have hne : p1 ≠ 0 := by
    intro h
    have h0 : p1 0 = (0 : EuclideanSpace ℝ (Fin 2)) 0 := congrArg (fun v ↦ v 0) h
    norm_num [p1] at h0
  have hpos := hstrict p1 hp1_mem 0 h0_mem hne
  rw [PiLp.inner_apply, Fin.sum_univ_two] at hpos
  simp only [p1, PiLp.sub_apply, PiLp.zero_apply,
    weightedNegPseudogradient_coupledQuadraticPayoff_zero,
    weightedNegPseudogradient_coupledQuadraticPayoff_one, RCLike.inner_apply, conj_trivial] at hpos
  norm_num at hpos

/-- `coupledQuadraticPayoff` is not `α`-strongly diagonally concave with unit weights on `[-1, 1]²`
for any `0 < α`. -/
theorem not_isDiagonallyStronglyConcaveOn_Icc_coupledQuadraticPayoff {α : ℝ} (hα : 0 < α) :
    ¬ IsDiagonallyStronglyConcaveOn (fun _ ↦ Set.Icc (-1 : ℝ) 1) (fun _ ↦ 1) α
        coupledQuadraticPayoff :=
  fun hstrong ↦ not_isDiagonallyStrictlyConcaveOn_Icc_coupledQuadraticPayoff
    (hstrong.isDiagonallyStrictlyConcaveOn hα)

private lemma nontrivial_Icc_neg_one_one : Nontrivial ↥(Set.Icc (-1 : ℝ) 1) := by
  refine ⟨⟨0, by norm_num, zero_le_one⟩, ⟨1, by norm_num, le_rfl⟩, fun h ↦ ?_⟩
  have hval := congrArg Subtype.val h
  norm_num at hval

/-- `(-1, -1)` is a pure Nash equilibrium of `coupledQuadraticPayoff` on `[-1, 1]²`. -/
theorem isNashEquilibriumOn_Icc_coupledQuadraticPayoff_neg_one :
    IsNashEquilibriumOn (fun _ ↦ Set.Icc (-1 : ℝ) 1) coupledQuadraticPayoff (fun _ ↦ -1) := by
  rw [isNashEquilibriumOn_iff]
  refine ⟨fun _ ↦ ⟨le_rfl, by norm_num⟩, Fin.forall_fin_two.mpr ⟨fun y hy ↦ ?_, fun y hy ↦ ?_⟩⟩
  · rcases hy with ⟨hy_lo, _⟩
    have hprod : 0 ≤ (y + 1) * (y + 3) := mul_nonneg (by linarith) (by linarith)
    simp only [coupledQuadraticPayoff_zero, Function.update_self,
      Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
    nlinarith
  · rcases hy with ⟨hy_lo, _⟩
    have hprod : 0 ≤ (y + 1) * (y + 3) := mul_nonneg (by linarith) (by linarith)
    simp only [coupledQuadraticPayoff_one, Function.update_self,
      Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
    nlinarith

/-- `(0, 0)` is a pure Nash equilibrium of `coupledQuadraticPayoff` on `[-1, 1]²`. -/
theorem isNashEquilibriumOn_Icc_coupledQuadraticPayoff_zero :
    IsNashEquilibriumOn (fun _ ↦ Set.Icc (-1 : ℝ) 1) coupledQuadraticPayoff 0 := by
  rw [isNashEquilibriumOn_iff]
  refine ⟨fun _ ↦ ⟨by norm_num, zero_le_one⟩, Fin.forall_fin_two.mpr ⟨fun y _ ↦ ?_, fun y _ ↦ ?_⟩⟩
  · simp only [coupledQuadraticPayoff_zero, Function.update_self,
      Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0), Pi.zero_apply, mul_zero, add_zero]
    nlinarith [sq_nonneg y]
  · simp only [coupledQuadraticPayoff_one, Function.update_self,
      Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1), Pi.zero_apply, zero_mul, mul_zero,
      add_zero]
    nlinarith [sq_nonneg y]

/-- `(1, 1)` is a pure Nash equilibrium of `coupledQuadraticPayoff` on `[-1, 1]²` (showing that
`coupledQuadraticPayoff` admits at least three distinct pure equilibria `(-1, -1)`, `(0, 0)`, and
`(1, 1)` when diagonal strict concavity fails). -/
theorem isNashEquilibriumOn_Icc_coupledQuadraticPayoff_one :
    IsNashEquilibriumOn (fun _ ↦ Set.Icc (-1 : ℝ) 1) coupledQuadraticPayoff (fun _ ↦ 1) := by
  rw [isNashEquilibriumOn_iff]
  refine ⟨fun _ ↦ ⟨by norm_num, le_rfl⟩, Fin.forall_fin_two.mpr ⟨fun y hy ↦ ?_, fun y hy ↦ ?_⟩⟩
  · rcases hy with ⟨_, hy_hi⟩
    have hprod : 0 ≤ (1 - y) * (3 - y) := mul_nonneg (by linarith) (by linarith)
    simp only [coupledQuadraticPayoff_zero, Function.update_self,
      Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
    nlinarith
  · rcases hy with ⟨_, hy_hi⟩
    have hprod : 0 ≤ (1 - y) * (3 - y) := mul_nonneg (by linarith) (by linarith)
    simp only [coupledQuadraticPayoff_one, Function.update_self,
      Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
    nlinarith

/-- Nontrivial positive witness for `IsDiagonallyStronglyConcaveOn` on a two-player game with
nontrivial strategy intervals. -/
theorem exists_nontrivial_isDiagonallyStronglyConcaveOn :
    ∃ (n : ℕ) (S : Fin n → Set ℝ) (r : Fin n → ℝ) (α : ℝ) (u : Fin n → (Fin n → ℝ) → ℝ),
      Nontrivial (Fin n) ∧ (∀ i, Nontrivial ↥(S i)) ∧ (∀ i, 0 < r i) ∧ 0 < α ∧
        IsDiagonallyStronglyConcaveOn S r α u :=
  ⟨2, fun _ ↦ Set.Icc (-1 : ℝ) 1, fun _ ↦ 1, 1, skewQuadraticPayoff, inferInstance,
    fun _ ↦ nontrivial_Icc_neg_one_one, fun _ ↦ one_pos, one_pos,
    isDiagonallyStronglyConcaveOn_skewQuadraticPayoff _⟩

/-- Nontrivial negative witness for `IsDiagonallyStronglyConcaveOn`: a smooth strictly concave
two-player game on nontrivial compact strategy intervals failing strong diagonal concavity. -/
theorem exists_nontrivial_not_isDiagonallyStronglyConcaveOn :
    ∃ (n : ℕ) (S : Fin n → Set ℝ) (r : Fin n → ℝ) (α : ℝ) (u : Fin n → (Fin n → ℝ) → ℝ),
      Nontrivial (Fin n) ∧ (∀ i, Nontrivial ↥(S i)) ∧ (∀ i, 0 < r i) ∧ 0 < α ∧
        (∀ i x, ConcaveOn ℝ (S i) (fun y ↦ u i (Function.update x i y))) ∧
        ¬ IsDiagonallyStronglyConcaveOn S r α u :=
  ⟨2, fun _ ↦ Set.Icc (-1 : ℝ) 1, fun _ ↦ 1, 1, coupledQuadraticPayoff, inferInstance,
    fun _ ↦ nontrivial_Icc_neg_one_one, fun _ ↦ one_pos, one_pos,
    fun i x ↦ (strictConcaveOn_coupledQuadraticPayoff i x (convex_Icc (-1) 1)).concaveOn,
    not_isDiagonallyStronglyConcaveOn_Icc_coupledQuadraticPayoff one_pos⟩

/-- Nontrivial positive witness for `IsDiagonallyStrictlyConcaveOn` on a two-player game with
nontrivial strategy intervals. -/
theorem exists_nontrivial_isDiagonallyStrictlyConcaveOn :
    ∃ (n : ℕ) (S : Fin n → Set ℝ) (r : Fin n → ℝ) (u : Fin n → (Fin n → ℝ) → ℝ),
      Nontrivial (Fin n) ∧ (∀ i, Nontrivial ↥(S i)) ∧ (∀ i, 0 < r i) ∧
        IsDiagonallyStrictlyConcaveOn S r u :=
  ⟨2, fun _ ↦ Set.Icc (-1 : ℝ) 1, fun _ ↦ 1, skewQuadraticPayoff, inferInstance,
    fun _ ↦ nontrivial_Icc_neg_one_one, fun _ ↦ one_pos,
    isDiagonallyStrictlyConcaveOn_skewQuadraticPayoff _⟩

/-- Nontrivial negative witness for `IsDiagonallyStrictlyConcaveOn`: a smooth strictly concave
two-player game on nontrivial compact strategy intervals failing diagonal strict concavity. -/
theorem exists_nontrivial_not_isDiagonallyStrictlyConcaveOn :
    ∃ (n : ℕ) (S : Fin n → Set ℝ) (r : Fin n → ℝ) (u : Fin n → (Fin n → ℝ) → ℝ),
      Nontrivial (Fin n) ∧ (∀ i, Nontrivial ↥(S i)) ∧ (∀ i, 0 < r i) ∧
        (∀ i x, ConcaveOn ℝ (S i) (fun y ↦ u i (Function.update x i y))) ∧
        ¬ IsDiagonallyStrictlyConcaveOn S r u :=
  ⟨2, fun _ ↦ Set.Icc (-1 : ℝ) 1, fun _ ↦ 1, coupledQuadraticPayoff, inferInstance,
    fun _ ↦ nontrivial_Icc_neg_one_one, fun _ ↦ one_pos,
    fun i x ↦ (strictConcaveOn_coupledQuadraticPayoff i x (convex_Icc (-1) 1)).concaveOn,
    not_isDiagonallyStrictlyConcaveOn_Icc_coupledQuadraticPayoff⟩

end QuadraticSeparationWitnesses

end GameTheory

end

