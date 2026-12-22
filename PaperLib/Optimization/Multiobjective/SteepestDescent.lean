/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.Multiobjective.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Multiobjective Steepest Descent (MGDA), Primal-Dual Geometry, and Convergence

This module develops the coordinate-free theory of multiobjective steepest descent (the
Fliege–Svaiter / Désidéri Multiple Gradient Descent Algorithm, MGDA) on real inner product spaces:

- **Simplex characterization of the gradient convex hull**: exact representation of
  `convexHull ℝ (Set.range g)` as simplex combinations `∑ i, α i • g i`, compactness and
  closedness, and invariance of `0 ∈ convexHull ℝ (Set.range g)` under positive per-objective
  rescaling (`zero_mem_convexHull_smul_iff`).
- **Steepest-descent quadratic subproblem and primal-dual geometry**: the regularized minimax
  subproblem `steepestDescentSubObj g v = max_i ⟪g i, v⟫ + (1 / 2) * ‖v‖ ^ 2`, its unique
  minimizer `steepestDescentDir g` identified with `-u*` where `u*` is the minimum-norm element of
  `convexHull ℝ (Set.range g)`, the exact quadratic lower bound
  `steepestDescentSubObj g d + (1 / 2) * ‖v - d‖ ^ 2 ≤ steepestDescentSubObj g v`, common-descent
  inner-product bounds, optimality value `-(1 / 2) * ‖d‖ ^ 2`, simplex duality, stationarity
  characterizations, and `1`-Lipschitz stability of `g ↦ ‖steepestDescentDir g‖`.
- **Armijo descent, `L`-smooth sufficient decrease, and MGDA convergence**: finite-step Armijo
  backtracking and strong Pareto dominance (`StronglyDominates`) at non-critical points, exact
  quadratic decrease bounds under `TauCeti.HasLipschitzGrad`, summability of squared direction
  norms, convergence `‖steepestDescentDir ...‖ → 0`, and Pareto criticality
  `0 ∈ convexHull ℝ (Set.range fun i ↦ g i xStar)` at every cluster point.
- **Concrete `EuclideanSpace ℝ (Fin 2)` witnesses**: positive and negative `[Nontrivial]` witnesses
  for `steepestDescentDir g = 0` vs `steepestDescentDir g ≠ 0`, and an explicit gradient-scaling
  distortion witness contrasting unnormalized gradients `(100, 1)` and `(0, -1)` against their
  unit-normalized counterparts.

## Main declarations

- `Multiobjective.convexHull_range_eq_simplex`, `Multiobjective.mem_convexHull_range_iff_simplex`,
  `Multiobjective.isCompact_convexHull_range`, `Multiobjective.isClosed_convexHull_range`,
  `Multiobjective.zero_mem_convexHull_smul_iff`.
- `Multiobjective.steepestDescentSubObj`, `Multiobjective.steepestDescentSubObj_def`,
  `Multiobjective.steepestDescentSubObj_apply`, `Multiobjective.exists_min_norm_convexHull_range`,
  `Multiobjective.steepestDescentDir`,
  `Multiobjective.steepestDescentSubObj_ge_add_half_norm_sub_sq`,
  `Multiobjective.isMinOn_steepestDescentSubObj`, `Multiobjective.steepestDescentDir_unique`,
  `Multiobjective.isMinOn_steepestDescentSubObj_iff`,
  `Multiobjective.inner_le_neg_norm_sq_steepestDescentDir`,
  `Multiobjective.steepestDescentSubObj_steepestDescentDir`,
  `Multiobjective.exists_simplex_steepestDescentDir`,
  `Multiobjective.steepestDescentDir_eq_zero_iff`,
  `Multiobjective.steepestDescentDir_eq_zero_iff_simplex`,
  `Multiobjective.steepestDescentDir_eq_iff`,
  `Multiobjective.lipschitzWith_norm_steepestDescentDir`.
- `Multiobjective.exists_armijo_steepestDescent`,
  `Multiobjective.smooth_steepestDescent_step_le`,
  `Multiobjective.smooth_steepestDescent_inv_step_le`,
  `Multiobjective.summable_norm_sq_steepestDescentDir_of_sufficient_decrease`,
  `Multiobjective.tendsto_norm_steepestDescentDir_zero_of_sufficient_decrease`,
  `Multiobjective.mem_convexHull_of_clusterPt_mgda`,
  `Multiobjective.mem_convexHull_of_subseq_mgda`.
- `Multiobjective.steepestDescentDir_eq_zero_witness`,
  `Multiobjective.steepestDescentDir_ne_zero_witness`,
  `Multiobjective.steepestDescentDir_scaling_distortion_witness`.

## References

* Junaid Akhter, Paul David Fährmann, Konstantin Sonntag, Sebastian Peitz, Daniel Schwietert,
  *Common pitfalls to avoid while using multiobjective optimization in machine learning*,
  arXiv:2405.01480 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Multiobjective

open Filter Topology
open scoped RealInnerProductSpace

/-! ### Simplex characterization of the convex hull of a finite family -/

section ConvexHullSimplex

variable {E ι : Type*} [AddCommGroup E] [Module ℝ E] [Fintype ι]

/-- The convex hull of the range of a finite family `g : ι → E` equals the set of all
probability-simplex convex combinations `∑ i, α i • g i`. -/
theorem convexHull_range_eq_simplex (g : ι → E) :
    convexHull ℝ (Set.range g) =
      {u | ∃ α : ι → ℝ, (∀ i, 0 ≤ α i) ∧ ∑ i, α i = 1 ∧ u = ∑ i, α i • g i} := by
  classical
  rw [convexHull_range_eq_exists_affineCombination]
  ext u
  constructor
  · rintro ⟨s, w, hw₀, hw₁, rfl⟩
    let α : ι → ℝ := fun i ↦ if i ∈ s then w i else 0
    refine ⟨α, fun i ↦ ?_, ?_, ?_⟩
    · by_cases hi : i ∈ s
      · simpa [α, hi] using hw₀ i hi
      · simp [α, hi]
    · simp only [α, Finset.sum_ite_mem, Finset.univ_inter]
      exact hw₁
    · rw [Finset.affineCombination_eq_linear_combination s g w hw₁]
      symm
      calc
        ∑ i, α i • g i = ∑ i ∈ Finset.univ, if i ∈ s then w i • g i else 0 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          by_cases hi : i ∈ s <;> simp [α, hi]
        _ = ∑ i ∈ s, w i • g i := by
          simp only [Finset.sum_ite_mem, Finset.univ_inter]
  · rintro ⟨α, hα₀, hα₁, rfl⟩
    refine ⟨Finset.univ, α, fun i _ ↦ hα₀ i, hα₁, ?_⟩
    rw [Finset.affineCombination_eq_linear_combination Finset.univ g α hα₁]

/-- Membership in `convexHull ℝ (Set.range g)` is equivalent to admitting a nonnegative simplex
representation `u = ∑ i, α i • g i` with `∑ i, α i = 1`. -/
theorem mem_convexHull_range_iff_simplex {g : ι → E} {u : E} :
    u ∈ convexHull ℝ (Set.range g) ↔
      ∃ α : ι → ℝ, (∀ i, 0 ≤ α i) ∧ ∑ i, α i = 1 ∧ u = ∑ i, α i • g i := by
  rw [convexHull_range_eq_simplex]
  rfl

end ConvexHullSimplex

section FiniteConvexHull

variable {E ι : Type*} [AddCommGroup E] [Module ℝ E] [Finite ι]

/-- Positive coordinatewise rescaling of a finite family of vectors preserves membership of `0` in
the convex hull of its range (Pareto criticality is invariant under positive gradient rescaling). -/
theorem zero_mem_convexHull_smul_iff {g : ι → E} {c : ι → ℝ} (hc : ∀ i, 0 < c i) :
    (0 : E) ∈ convexHull ℝ (Set.range fun i ↦ c i • g i) ↔
      (0 : E) ∈ convexHull ℝ (Set.range g) := by
  let _ := Fintype.ofFinite ι
  have forward : ∀ {f : ι → E} {a : ι → ℝ}, (∀ i, 0 < a i) →
      (0 : E) ∈ convexHull ℝ (Set.range fun i ↦ a i • f i) →
      (0 : E) ∈ convexHull ℝ (Set.range f) := by
    intro f a ha h0
    rw [mem_convexHull_range_iff_simplex] at h0 ⊢
    rcases h0 with ⟨α, hα₀, hα₁, hsum⟩
    let S : ℝ := ∑ i, α i * a i
    have hS : 0 < S := by
      have hex : ∃ i, 0 < α i := by
        by_contra hall
        push Not at hall
        have hzero : ∑ i, α i = 0 :=
          Finset.sum_eq_zero fun i _ ↦ le_antisymm (hall i) (hα₀ i)
        linarith
      rcases hex with ⟨i₀, hi₀⟩
      have hterm : 0 < α i₀ * a i₀ := mul_pos hi₀ (ha i₀)
      have hle : α i₀ * a i₀ ≤ S :=
        Finset.single_le_sum (f := fun i ↦ α i * a i)
          (fun i _ ↦ mul_nonneg (hα₀ i) (le_of_lt (ha i))) (Finset.mem_univ i₀)
      linarith
    refine ⟨fun i ↦ (α i * a i) / S, fun i ↦ div_nonneg (mul_nonneg (hα₀ i) (le_of_lt (ha i)))
      (le_of_lt hS), ?_, ?_⟩
    · rw [← Finset.sum_div, div_self (ne_of_gt hS)]
    · have hcomb : ∑ i, (α i * a i) • f i = 0 := by
        calc
          ∑ i, (α i * a i) • f i = ∑ i, α i • (a i • f i) :=
            Finset.sum_congr rfl fun i _ ↦ mul_smul (α i) (a i) (f i)
          _ = 0 := hsum.symm
      calc
        (0 : E) = S⁻¹ • (0 : E) := (smul_zero S⁻¹).symm
        _ = S⁻¹ • ∑ i, (α i * a i) • f i := by rw [hcomb]
        _ = ∑ i, S⁻¹ • ((α i * a i) • f i) := Finset.smul_sum
        _ = ∑ i, ((α i * a i) / S) • f i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [smul_smul, div_eq_inv_mul]
  constructor
  · exact forward hc
  · intro h0
    have hinv : ∀ i, 0 < (c i)⁻¹ := fun i ↦ inv_pos.2 (hc i)
    have hfun : (fun i ↦ (c i)⁻¹ • (c i • g i)) = g := by
      funext i
      rw [smul_smul, inv_mul_cancel₀ (ne_of_gt (hc i)), one_smul]
    exact forward hinv (hfun.symm ▸ h0)

end FiniteConvexHull

section ConvexHullTopology

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Finite ι]

/-- The convex hull of the range of a finite family in a real normed space is compact. -/
theorem isCompact_convexHull_range (g : ι → E) : IsCompact (convexHull ℝ (Set.range g)) :=
  (Set.finite_range g).isCompact_convexHull ℝ

/-- The convex hull of the range of a finite family in a real normed space is closed. -/
theorem isClosed_convexHull_range (g : ι → E) : IsClosed (convexHull ℝ (Set.range g)) :=
  (Set.finite_range g).isClosed_convexHull ℝ

end ConvexHullTopology

/-! ### Steepest-descent quadratic subproblem and primal-dual geometry -/

section SteepestDescentProjection

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Finite ι] [Nonempty ι]

/-- Existence of a minimum-norm element of `convexHull ℝ (Set.range g)` via Hilbert projection
onto a nonempty compact convex subset of a real inner product space. -/
theorem exists_min_norm_convexHull_range (g : ι → E) :
    ∃ uStar ∈ convexHull ℝ (Set.range g),
      ‖(0 : E) - uStar‖ = ⨅ w : convexHull ℝ (Set.range g), ‖(0 : E) - w‖ :=
  exists_norm_eq_iInf_of_complete_convex (Set.range_nonempty g).convexHull
    (isCompact_convexHull_range g).isComplete (convex_convexHull ℝ (Set.range g)) 0

end SteepestDescentProjection

section SteepestDescentGeometry

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι] [Nonempty ι]

/-- The multiobjective steepest-descent quadratic subproblem objective
`v ↦ max_{i ∈ ι} ⟪g i, v⟫ + (1 / 2) * ‖v‖ ^ 2`. -/
noncomputable def steepestDescentSubObj (g : ι → E) (v : E) : ℝ :=
  (Finset.univ.sup' Finset.univ_nonempty fun i ↦ ⟪g i, v⟫) + (1 / 2 : ℝ) * ‖v‖ ^ 2

/-- Definitional equality for `Multiobjective.steepestDescentSubObj`. -/
theorem steepestDescentSubObj_def (g : ι → E) (v : E) :
    steepestDescentSubObj g v =
      (Finset.univ.sup' Finset.univ_nonempty fun i ↦ ⟪g i, v⟫) + (1 / 2 : ℝ) * ‖v‖ ^ 2 := rfl

/-- Evaluation formula for `Multiobjective.steepestDescentSubObj`. -/
@[simp, grind =]
theorem steepestDescentSubObj_apply (g : ι → E) (v : E) :
    steepestDescentSubObj g v =
      (Finset.univ.sup' Finset.univ_nonempty fun i ↦ ⟪g i, v⟫) + (1 / 2 : ℝ) * ‖v‖ ^ 2 := rfl

/-- The multiobjective steepest-descent (MGDA) direction associated with a finite family of
gradients `g : ι → E`, defined as `-u*` where `u*` is the unique minimum-norm element of
`convexHull ℝ (Set.range g)`. -/
noncomputable def steepestDescentDir (g : ι → E) : E :=
  -(Classical.choose (exists_min_norm_convexHull_range g))

/-- The negated steepest-descent direction `-steepestDescentDir g` belongs to
`convexHull ℝ (Set.range g)`. -/
theorem neg_steepestDescentDir_mem_convexHull (g : ι → E) :
    -steepestDescentDir g ∈ convexHull ℝ (Set.range g) := by
  simpa only [steepestDescentDir, neg_neg] using
    (Classical.choose_spec (exists_min_norm_convexHull_range g)).1

/-- The steepest-descent direction has minimal norm over `convexHull ℝ (Set.range g)`. -/
theorem norm_steepestDescentDir_le (g : ι → E) {u : E} (hu : u ∈ convexHull ℝ (Set.range g)) :
    ‖steepestDescentDir g‖ ≤ ‖u‖ := by
  let hspec := Classical.choose_spec (exists_min_norm_convexHull_range g)
  have hbdd : BddBelow (Set.range fun w : convexHull ℝ (Set.range g) ↦ ‖(0 : E) - w‖) :=
    ⟨0, Set.forall_mem_range.2 fun _ ↦ norm_nonneg _⟩
  have hle : ⨅ w : convexHull ℝ (Set.range g), ‖(0 : E) - w‖ ≤ ‖(0 : E) - u‖ :=
    ciInf_le hbdd ⟨u, hu⟩
  have heq : ‖steepestDescentDir g‖ = ⨅ w : convexHull ℝ (Set.range g), ‖(0 : E) - w‖ := by
    calc
      ‖steepestDescentDir g‖ =
          ‖(0 : E) - Classical.choose (exists_min_norm_convexHull_range g)‖ := by
        simp only [steepestDescentDir, zero_sub]
      _ = ⨅ w : convexHull ℝ (Set.range g), ‖(0 : E) - w‖ := hspec.2
  rw [heq]
  simpa only [zero_sub, norm_neg] using hle

/-- Variational inequality: every vector in `convexHull ℝ (Set.range g)` has inner product at most
`-‖steepestDescentDir g‖ ^ 2` with `steepestDescentDir g`. -/
theorem inner_le_neg_norm_sq_of_mem_convexHull (g : ι → E) {u : E}
    (hu : u ∈ convexHull ℝ (Set.range g)) :
    ⟪u, steepestDescentDir g⟫ ≤ -‖steepestDescentDir g‖ ^ 2 := by
  let uStar := Classical.choose (exists_min_norm_convexHull_range g)
  have hspec := Classical.choose_spec (exists_min_norm_convexHull_range g)
  have hvar :=
    (norm_eq_iInf_iff_real_inner_le_zero (convex_convexHull ℝ (Set.range g)) hspec.1).1 hspec.2 u hu
  change ⟪(0 : E) - uStar, u - uStar⟫ ≤ 0 at hvar
  rw [zero_sub, inner_sub_right, inner_neg_left, inner_neg_left, real_inner_self_eq_norm_sq,
    real_inner_comm] at hvar
  have hd : steepestDescentDir g = -uStar := rfl
  rw [hd, inner_neg_right, norm_neg]
  linarith

/-- Common-descent inner-product bound: every gradient `g i` satisfies
`⟪g i, steepestDescentDir g⟫ ≤ -‖steepestDescentDir g‖ ^ 2`. -/
theorem inner_le_neg_norm_sq_steepestDescentDir (g : ι → E) (i : ι) :
    ⟪g i, steepestDescentDir g⟫ ≤ -‖steepestDescentDir g‖ ^ 2 :=
  inner_le_neg_norm_sq_of_mem_convexHull g
    (subset_convexHull ℝ (Set.range g) (Set.mem_range_self i))

private lemma inner_le_sup'_of_mem_convexHull {g : ι → E} {u : E}
    (hu : u ∈ convexHull ℝ (Set.range g)) (v : E) :
    ⟪u, v⟫ ≤ Finset.univ.sup' Finset.univ_nonempty fun i ↦ ⟪g i, v⟫ := by
  rw [mem_convexHull_range_iff_simplex] at hu
  rcases hu with ⟨α, hα₀, hα₁, rfl⟩
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i ↦ ⟪g i, v⟫
  calc
    ⟪∑ i, α i • g i, v⟫ = ∑ i, α i * ⟪g i, v⟫ := by
      rw [sum_inner]
      refine Finset.sum_congr rfl fun i _ ↦ real_inner_smul_left (g i) v (α i)
    _ ≤ ∑ i, α i * M := by
      refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (hα₀ i)
      exact Finset.le_sup' (f := fun j ↦ ⟪g j, v⟫) (Finset.mem_univ i)
    _ = (∑ i, α i) * M := (Finset.sum_mul Finset.univ α M).symm
    _ = M := by rw [hα₁, one_mul]

/-- The maximum directional derivative along `steepestDescentDir g` equals
`-‖steepestDescentDir g‖ ^ 2`. -/
theorem sup'_inner_steepestDescentDir (g : ι → E) :
    (Finset.univ.sup' Finset.univ_nonempty fun i ↦ ⟪g i, steepestDescentDir g⟫) =
      -‖steepestDescentDir g‖ ^ 2 := by
  apply le_antisymm
  · exact Finset.sup'_le _ _ fun i _ ↦ inner_le_neg_norm_sq_steepestDescentDir g i
  · have hge := inner_le_sup'_of_mem_convexHull (neg_steepestDescentDir_mem_convexHull g)
      (steepestDescentDir g)
    simpa only [inner_neg_left, real_inner_self_eq_norm_sq] using hge

/-- Optimal value of the steepest-descent subproblem:
`steepestDescentSubObj g (steepestDescentDir g) = -(1 / 2) * ‖steepestDescentDir g‖ ^ 2`. -/
theorem steepestDescentSubObj_steepestDescentDir (g : ι → E) :
    steepestDescentSubObj g (steepestDescentDir g) = -(1 / 2 : ℝ) * ‖steepestDescentDir g‖ ^ 2 := by
  rw [steepestDescentSubObj_apply, sup'_inner_steepestDescentDir]
  ring

/-- Exact quadratic lower bound (1-strong convexity growth) around `steepestDescentDir g`:
`steepestDescentSubObj g d + (1 / 2) * ‖v - d‖ ^ 2 ≤ steepestDescentSubObj g v` for all `v : E`. -/
theorem steepestDescentSubObj_ge_add_half_norm_sub_sq (g : ι → E) (v : E) :
    steepestDescentSubObj g (steepestDescentDir g) +
        (1 / 2 : ℝ) * ‖v - steepestDescentDir g‖ ^ 2 ≤
      steepestDescentSubObj g v := by
  have hsup : ⟪-steepestDescentDir g, v⟫ ≤
      Finset.univ.sup' Finset.univ_nonempty fun i ↦ ⟪g i, v⟫ :=
    inner_le_sup'_of_mem_convexHull (neg_steepestDescentDir_mem_convexHull g) v
  rw [inner_neg_left, real_inner_comm] at hsup
  rw [steepestDescentSubObj_steepestDescentDir, steepestDescentSubObj_apply,
    norm_sub_sq_real]
  linarith

/-- `steepestDescentDir g` is a global minimizer of `steepestDescentSubObj g` on `Set.univ`. -/
theorem isMinOn_steepestDescentSubObj (g : ι → E) :
    IsMinOn (steepestDescentSubObj g) Set.univ (steepestDescentDir g) := by
  rw [isMinOn_iff]
  intro v _
  have hq := steepestDescentSubObj_ge_add_half_norm_sub_sq g v
  have hnn : 0 ≤ (1 / 2 : ℝ) * ‖v - steepestDescentDir g‖ ^ 2 := by positivity
  linarith

/-- Uniqueness of the global minimizer of `steepestDescentSubObj g`. -/
theorem steepestDescentDir_unique {g : ι → E} {v : E}
    (hmin : IsMinOn (steepestDescentSubObj g) Set.univ v) :
    v = steepestDescentDir g := by
  have hle : steepestDescentSubObj g v ≤ steepestDescentSubObj g (steepestDescentDir g) :=
    hmin (Set.mem_univ (steepestDescentDir g))
  have hge := steepestDescentSubObj_ge_add_half_norm_sub_sq g v
  have hsq : ‖v - steepestDescentDir g‖ ^ 2 ≤ 0 := by linarith
  have hnorm : ‖v - steepestDescentDir g‖ = 0 :=
    sq_eq_zero_iff.1 (le_antisymm hsq (sq_nonneg _))
  exact sub_eq_zero.1 (norm_eq_zero.1 hnorm)

/-- Characterization of global minimizers of `steepestDescentSubObj g` as `steepestDescentDir g`. -/
theorem isMinOn_steepestDescentSubObj_iff {g : ι → E} {v : E} :
    IsMinOn (steepestDescentSubObj g) Set.univ v ↔ v = steepestDescentDir g :=
  ⟨steepestDescentDir_unique, fun h ↦ h ▸ isMinOn_steepestDescentSubObj g⟩

/-- Primal-dual simplex representation of `steepestDescentDir g`: there exist nonnegative weights
summing to `1` such that `steepestDescentDir g = -(∑ i, α i • g i)` and `steepestDescentDir g`
achieves the minimum norm over `convexHull ℝ (Set.range g)`. -/
theorem exists_simplex_steepestDescentDir (g : ι → E) :
    ∃ α : ι → ℝ, (∀ i, 0 ≤ α i) ∧ ∑ i, α i = 1 ∧
      steepestDescentDir g = -(∑ i, α i • g i) ∧
      ∀ u ∈ convexHull ℝ (Set.range g), ‖steepestDescentDir g‖ ≤ ‖u‖ := by
  have hmem := (mem_convexHull_range_iff_simplex.1 (neg_steepestDescentDir_mem_convexHull g))
  rcases hmem with ⟨α, hα₀, hα₁, hsum⟩
  refine ⟨α, hα₀, hα₁, ?_, fun u hu ↦ norm_steepestDescentDir_le g hu⟩
  rw [← hsum, neg_neg]

/-- Characterization of Pareto criticality via the steepest-descent direction:
`steepestDescentDir g = 0` if and only if `0 ∈ convexHull ℝ (Set.range g)`. -/
theorem steepestDescentDir_eq_zero_iff (g : ι → E) :
    steepestDescentDir g = 0 ↔ (0 : E) ∈ convexHull ℝ (Set.range g) := by
  constructor
  · intro h0
    have hmem := neg_steepestDescentDir_mem_convexHull g
    rwa [h0, neg_zero] at hmem
  · intro h0
    have hle := norm_steepestDescentDir_le g h0
    rw [norm_zero] at hle
    exact norm_eq_zero.1 (le_antisymm hle (norm_nonneg _))

/-- Simplex characterization of `steepestDescentDir g = 0`: there exist nonnegative weights
summing to `1` with `∑ i, α i • g i = 0`. -/
theorem steepestDescentDir_eq_zero_iff_simplex (g : ι → E) :
    steepestDescentDir g = 0 ↔
      ∃ α : ι → ℝ, (∀ i, 0 ≤ α i) ∧ ∑ i, α i = 1 ∧ ∑ i, α i • g i = 0 := by
  rw [steepestDescentDir_eq_zero_iff, mem_convexHull_range_iff_simplex]
  simp only [eq_comm (a := (0 : E))]

/-- Variational characterization of `steepestDescentDir g = v`: `-v ∈ convexHull ℝ (Set.range g)`
and `⟪g i, v⟫ ≤ -‖v‖ ^ 2` for every `i`. -/
theorem steepestDescentDir_eq_iff {g : ι → E} {v : E} :
    steepestDescentDir g = v ↔
      -v ∈ convexHull ℝ (Set.range g) ∧ ∀ i, ⟪g i, v⟫ ≤ -‖v‖ ^ 2 := by
  constructor
  · rintro rfl
    exact ⟨neg_steepestDescentDir_mem_convexHull g, inner_le_neg_norm_sq_steepestDescentDir g⟩
  · rintro ⟨hmem, hinner⟩
    have hv_le : ∀ u ∈ convexHull ℝ (Set.range g), ⟪u, v⟫ ≤ -‖v‖ ^ 2 := by
      intro u hu
      have hsup := inner_le_sup'_of_mem_convexHull hu v
      have hmax : (Finset.univ.sup' Finset.univ_nonempty fun i ↦ ⟪g i, v⟫) ≤ -‖v‖ ^ 2 :=
        Finset.sup'_le _ _ fun i _ ↦ hinner i
      linarith
    have h1 := hv_le (-steepestDescentDir g) (neg_steepestDescentDir_mem_convexHull g)
    have h2 := inner_le_neg_norm_sq_of_mem_convexHull g hmem
    rw [inner_neg_left] at h1 h2
    rw [real_inner_comm] at h2
    have hsq : ‖steepestDescentDir g - v‖ ^ 2 ≤ 0 := by
      rw [norm_sub_sq_real]
      linarith
    exact sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm hsq (sq_nonneg _))))

/-- Positive per-objective gradient rescaling preserves vanishing of `steepestDescentDir`. -/
theorem steepestDescentDir_smul_eq_zero_iff {g : ι → E} {c : ι → ℝ} (hc : ∀ i, 0 < c i) :
    steepestDescentDir (fun i ↦ c i • g i) = 0 ↔ steepestDescentDir g = 0 := by
  rw [steepestDescentDir_eq_zero_iff, steepestDescentDir_eq_zero_iff]
  exact zero_mem_convexHull_smul_iff hc

/-- Unit normalization of nonzero gradients preserves vanishing of `steepestDescentDir`. -/
theorem steepestDescentDir_normalize_eq_zero_iff {g : ι → E} (hg : ∀ i, g i ≠ 0) :
    steepestDescentDir (fun i ↦ (‖g i‖⁻¹) • g i) = 0 ↔ steepestDescentDir g = 0 :=
  steepestDescentDir_smul_eq_zero_iff fun i ↦ inv_pos.2 (norm_pos_iff.2 (hg i))

/-- The map `g ↦ ‖steepestDescentDir g‖` is `1`-Lipschitz with respect to the product (`sup`) norm
on `ι → E`. -/
theorem lipschitzWith_norm_steepestDescentDir :
    LipschitzWith 1 (fun g : ι → E ↦ ‖steepestDescentDir g‖) := by
  have hstep : ∀ g h : ι → E, ‖steepestDescentDir h‖ - ‖steepestDescentDir g‖ ≤ ‖h - g‖ := by
    intro g h
    rcases exists_simplex_steepestDescentDir g with ⟨α, hα₀, hα₁, hsum, -⟩
    have hw_mem : ∑ i, α i • h i ∈ convexHull ℝ (Set.range h) :=
      mem_convexHull_range_iff_simplex.2 ⟨α, hα₀, hα₁, rfl⟩
    have hle_w : ‖steepestDescentDir h‖ ≤ ‖∑ i, α i • h i‖ :=
      norm_steepestDescentDir_le h hw_mem
    have hsplit : ∑ i, α i • h i = (∑ i, α i • g i) + ∑ i, α i • (h i - g i) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← smul_add, add_sub_cancel]
    have hdiff : ‖∑ i, α i • (h i - g i)‖ ≤ ‖h - g‖ := by
      calc
        ‖∑ i, α i • (h i - g i)‖ ≤ ∑ i, ‖α i • (h i - g i)‖ := norm_sum_le _ _
        _ = ∑ i, α i * ‖h i - g i‖ := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [norm_smul, Real.norm_of_nonneg (hα₀ i)]
        _ ≤ ∑ i, α i * ‖h - g‖ := by
          refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (hα₀ i)
          exact norm_le_pi_norm (h - g) i
        _ = (∑ i, α i) * ‖h - g‖ := (Finset.sum_mul Finset.univ α ‖h - g‖).symm
        _ = ‖h - g‖ := by rw [hα₁, one_mul]
    have htri : ‖∑ i, α i • h i‖ ≤ ‖steepestDescentDir g‖ + ‖h - g‖ := by
      rw [hsplit]
      calc
        ‖(∑ i, α i • g i) + ∑ i, α i • (h i - g i)‖
            ≤ ‖∑ i, α i • g i‖ + ‖∑ i, α i • (h i - g i)‖ := norm_add_le _ _
        _ = ‖steepestDescentDir g‖ + ‖∑ i, α i • (h i - g i)‖ := by rw [hsum, norm_neg]
        _ ≤ ‖steepestDescentDir g‖ + ‖h - g‖ := by linarith
    linarith
  refine LipschitzWith.of_dist_le_mul fun g h ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm]
  refine abs_le.2 ⟨?_, ?_⟩
  · have h1 := hstep g h
    rw [norm_sub_rev] at h1
    linarith
  · exact hstep h g

/-- The norm of the steepest-descent direction depends continuously on the gradient family `g`. -/
theorem continuous_norm_steepestDescentDir :
    Continuous (fun g : ι → E ↦ ‖steepestDescentDir g‖) :=
  lipschitzWith_norm_steepestDescentDir.continuous

end SteepestDescentGeometry

/-! ### Armijo descent, `L`-smooth decrease, and MGDA convergence -/

section DescentAndConvergence

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι] [Nonempty ι]

/-- Finite-step Armijo sufficient decrease and strong Pareto dominance along `steepestDescentDir`
for any Fréchet-differentiable multiobjective map at a non-critical point (`v ≠ 0`) and any
Armijo parameter `c < 1`. -/
theorem exists_armijo_steepestDescent {J : E → ι → ℝ} {g : ι → E → E} {x : E} {c : ℝ}
    (hJ : ∀ i, HasFDerivAt (fun y ↦ J y i) (innerSL ℝ (g i x)) x)
    (hv : steepestDescentDir (fun i ↦ g i x) ≠ 0) (hc : c < 1) :
    ∃ η₀ > 0, ∀ η ∈ Set.Ioo (0 : ℝ) η₀,
      (∀ i, J (x + η • steepestDescentDir (fun j ↦ g j x)) i ≤
        J x i + c * η * ⟪g i x, steepestDescentDir (fun j ↦ g j x)⟫) ∧
      StronglyDominates (J (x + η • steepestDescentDir (fun j ↦ g j x))) (J x) := by
  let v := steepestDescentDir (fun j ↦ g j x)
  let c' : ℝ := max c (1 / 2 : ℝ)
  have hc'_pos : 0 < c' := lt_of_lt_of_le (by norm_num) (le_max_right c (1 / 2 : ℝ))
  have hc'_lt : c' < 1 := max_lt hc (by norm_num)
  have hc_le : c ≤ c' := le_max_left c (1 / 2 : ℝ)
  have hv_sq_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hv)
  have hinner_neg : ∀ i, ⟪g i x, v⟫ < 0 := fun i ↦
    lt_of_le_of_lt (inner_le_neg_norm_sq_steepestDescentDir (fun j ↦ g j x) i)
      (neg_lt_zero.2 hv_sq_pos)
  have hev_i : ∀ i, ∀ᶠ η : ℝ in 𝓝[>] (0 : ℝ),
      J (x + η • v) i ≤ J x i + c' * η * ⟪g i x, v⟫ := by
    intro i
    have hpath : HasDerivAt (fun η : ℝ ↦ x + η • v) v 0 := by
      simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x
    have hf0 : HasFDerivAt (fun y ↦ J y i) (innerSL ℝ (g i x)) (x + (0 : ℝ) • v) := by
      simpa only [zero_smul, add_zero] using hJ i
    have hderiv : HasDerivAt (fun η : ℝ ↦ J (x + η • v) i) ⟪g i x, v⟫ 0 := by
      simpa only [Function.comp_def, innerSL_apply_apply] using hf0.comp_hasDerivAt 0 hpath
    have hslope := hderiv.tendsto_slope_zero_right
    have hlt : ⟪g i x, v⟫ < c' * ⟪g i x, v⟫ := by
      nlinarith [hinner_neg i, hc'_lt]
    have hmem : ∀ᶠ η : ℝ in 𝓝[>] (0 : ℝ),
        η⁻¹ • (J (x + η • v) i - J (x + (0 : ℝ) • v) i) < c' * ⟪g i x, v⟫ := by
      simpa only [zero_add] using hslope.eventually (gt_mem_nhds hlt)
    filter_upwards [hmem, self_mem_nhdsWithin] with η hη hη_pos
    simp only [Set.mem_Ioi] at hη_pos
    simp only [zero_smul, add_zero, smul_eq_mul] at hη
    have hmul := mul_lt_mul_of_pos_left hη hη_pos
    rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hη_pos), one_mul] at hmul
    linarith
  have hev_all : ∀ᶠ η : ℝ in 𝓝[>] (0 : ℝ),
      ∀ i, J (x + η • v) i ≤ J x i + c' * η * ⟪g i x, v⟫ :=
    Filter.eventually_all.2 hev_i
  rcases (nhdsGT_basis (0 : ℝ)).eventually_iff.1 hev_all with ⟨η₀, hη₀_pos, hIoo⟩
  refine ⟨η₀, hη₀_pos, fun η hη ↦ ?_⟩
  have hle' := hIoo hη
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · have hstep : c' * η * ⟪g i x, v⟫ ≤ c * η * ⟪g i x, v⟫ := by
      have hneg : η * ⟪g i x, v⟫ < 0 := mul_neg_of_pos_of_neg hη.1 (hinner_neg i)
      nlinarith
    linarith [hle' i]
  · have hneg : c' * η * ⟪g i x, v⟫ < 0 :=
      mul_neg_of_pos_of_neg (mul_pos hc'_pos hη.1) (hinner_neg i)
    linarith [hle' i]

/-- Exact one-step quadratic upper bound along `steepestDescentDir` for `L`-smooth objectives
(`TauCeti.HasLipschitzGrad`) and any nonnegative step size `η ≥ 0`. -/
theorem smooth_steepestDescent_step_le {L : ℝ} {J : E → ι → ℝ} {g : ι → E → E}
    (hL : ∀ i, TauCeti.HasLipschitzGrad L (fun y ↦ J y i) (g i)) (x : E) {η : ℝ} (hη : 0 ≤ η)
    (i : ι) :
    J (x + η • steepestDescentDir (fun j ↦ g j x)) i ≤
      J x i - (η - L / 2 * η ^ 2) * ‖steepestDescentDir (fun j ↦ g j x)‖ ^ 2 := by
  let v := steepestDescentDir (fun j ↦ g j x)
  have hdesc := (hL i).apply_le_add_inner_add_div_norm_sq x (x + η • v)
  rw [add_sub_cancel_left, inner_smul_right, norm_smul, Real.norm_of_nonneg hη, mul_pow] at hdesc
  have hinner := inner_le_neg_norm_sq_steepestDescentDir (fun j ↦ g j x) i
  have hmul : η * ⟪g i x, v⟫ ≤ η * (-‖v‖ ^ 2) := mul_le_mul_of_nonneg_left hinner hη
  linarith

/-- Guaranteed half-step decrease for `L`-smooth objectives when `0 < L` and `η ∈ [0, 1 / L]`. -/
theorem smooth_steepestDescent_step_le_half {L : ℝ} {J : E → ι → ℝ} {g : ι → E → E}
    (hL : ∀ i, TauCeti.HasLipschitzGrad L (fun y ↦ J y i) (g i)) (hL_pos : 0 < L) (x : E) {η : ℝ}
    (hη : η ∈ Set.Icc (0 : ℝ) (1 / L)) (i : ι) :
    J (x + η • steepestDescentDir (fun j ↦ g j x)) i ≤
      J x i - (η / 2) * ‖steepestDescentDir (fun j ↦ g j x)‖ ^ 2 := by
  have hstep := smooth_steepestDescent_step_le hL x hη.1 i
  have hLη : L * η ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hη.2 (le_of_lt hL_pos)
    rwa [mul_one_div_cancel (ne_of_gt hL_pos)] at this
  have hcoeff : η / 2 ≤ η - L / 2 * η ^ 2 := by
    nlinarith [hη.1]
  have hsq : 0 ≤ ‖steepestDescentDir (fun j ↦ g j x)‖ ^ 2 := sq_nonneg _
  nlinarith

/-- Exact `1 / L`-step sufficient decrease for `L`-smooth multiobjective functions (`0 < L`):
`J (x + (1 / L) • v) i ≤ J x i - (1 / (2 * L)) * ‖v‖ ^ 2` for every criterion `i`. -/
theorem smooth_steepestDescent_inv_step_le {L : ℝ} {J : E → ι → ℝ} {g : ι → E → E}
    (hL : ∀ i, TauCeti.HasLipschitzGrad L (fun y ↦ J y i) (g i)) (hL_pos : 0 < L) (x : E) (i : ι) :
    J (x + (1 / L) • steepestDescentDir (fun j ↦ g j x)) i ≤
      J x i - (1 / (2 * L)) * ‖steepestDescentDir (fun j ↦ g j x)‖ ^ 2 := by
  have hstep := smooth_steepestDescent_step_le hL x (by positivity : 0 ≤ 1 / L) i
  have hcoeff : 1 / L - L / 2 * (1 / L) ^ 2 = 1 / (2 * L) := by
    field_simp [ne_of_gt hL_pos]
    ring
  rwa [hcoeff] at hstep

/-- Under uniform per-iteration sufficient decrease and boundedness below of every objective,
the squared norms of the MGDA steepest-descent directions are summable. -/
theorem summable_norm_sq_steepestDescentDir_of_sufficient_decrease
    {J : E → ι → ℝ} {g : ι → E → E} {x : ℕ → E} {c : ℝ} (hc : 0 < c)
    (hdec : ∀ k i, J (x (k + 1)) i ≤
      J (x k) i - c * ‖steepestDescentDir (fun j ↦ g j (x k))‖ ^ 2)
    (hbdd : ∀ i, BddBelow (Set.range fun y ↦ J y i)) :
    Summable fun k ↦ ‖steepestDescentDir (fun j ↦ g j (x k))‖ ^ 2 := by
  let i₀ : ι := Classical.arbitrary ι
  rcases hbdd i₀ with ⟨m, hm⟩
  refine summable_of_sum_range_le (c := (J (x 0) i₀ - m) / c)
    (fun k ↦ sq_nonneg _) fun N ↦ ?_
  have htel : c * ∑ k ∈ Finset.range N, ‖steepestDescentDir (fun j ↦ g j (x k))‖ ^ 2 ≤
      J (x 0) i₀ - m := by
    calc
      c * ∑ k ∈ Finset.range N, ‖steepestDescentDir (fun j ↦ g j (x k))‖ ^ 2
          = ∑ k ∈ Finset.range N, c * ‖steepestDescentDir (fun j ↦ g j (x k))‖ ^ 2 :=
        Finset.mul_sum _ _ _
      _ ≤ ∑ k ∈ Finset.range N, (J (x k) i₀ - J (x (k + 1)) i₀) := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        linarith [hdec k i₀]
      _ = J (x 0) i₀ - J (x N) i₀ := Finset.sum_range_sub' (fun k ↦ J (x k) i₀) N
      _ ≤ J (x 0) i₀ - m := by
        have hlow : m ≤ J (x N) i₀ := hm ⟨x N, rfl⟩
        linarith
  exact (le_div_iff₀' hc).2 htel

/-- Under uniform per-iteration sufficient decrease and boundedness below of every objective,
the norms of the MGDA steepest-descent directions converge to `0`. -/
theorem tendsto_norm_steepestDescentDir_zero_of_sufficient_decrease
    {J : E → ι → ℝ} {g : ι → E → E} {x : ℕ → E} {c : ℝ} (hc : 0 < c)
    (hdec : ∀ k i, J (x (k + 1)) i ≤
      J (x k) i - c * ‖steepestDescentDir (fun j ↦ g j (x k))‖ ^ 2)
    (hbdd : ∀ i, BddBelow (Set.range fun y ↦ J y i)) :
    Tendsto (fun k ↦ ‖steepestDescentDir (fun j ↦ g j (x k))‖) atTop (𝓝 0) := by
  have hsum := summable_norm_sq_steepestDescentDir_of_sufficient_decrease hc hdec hbdd
  have hsq : Tendsto (fun k ↦ ‖steepestDescentDir (fun j ↦ g j (x k))‖ ^ 2) atTop (𝓝 0) :=
    hsum.tendsto_atTop_zero
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
  simpa only [Function.comp_def, Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using hsqrt

/-- Every cluster point of an MGDA sequence with sufficient decrease and continuous gradients at
`xStar` is Pareto critical (`0 ∈ convexHull ℝ (Set.range fun i ↦ g i xStar)`). -/
theorem mem_convexHull_of_clusterPt_mgda
    {J : E → ι → ℝ} {g : ι → E → E} {x : ℕ → E} {c : ℝ} {xStar : E} (hc : 0 < c)
    (hdec : ∀ k i, J (x (k + 1)) i ≤
      J (x k) i - c * ‖steepestDescentDir (fun j ↦ g j (x k))‖ ^ 2)
    (hbdd : ∀ i, BddBelow (Set.range fun y ↦ J y i))
    (hclust : MapClusterPt xStar atTop x) (hcont : ∀ i, ContinuousAt (g i) xStar) :
    (0 : E) ∈ convexHull ℝ (Set.range fun i ↦ g i xStar) := by
  have h0 := tendsto_norm_steepestDescentDir_zero_of_sufficient_decrease hc hdec hbdd
  have hcont_g : ContinuousAt (fun y ↦ fun i ↦ g i y) xStar := continuousAt_pi.2 hcont
  have hcont_norm : ContinuousAt (fun y ↦ ‖steepestDescentDir (fun i ↦ g i y)‖) xStar :=
    (continuous_norm_steepestDescentDir.continuousAt).comp hcont_g
  have hclust_norm :
      MapClusterPt ‖steepestDescentDir (fun i ↦ g i xStar)‖ atTop
        ((fun y ↦ ‖steepestDescentDir (fun i ↦ g i y)‖) ∘ x) :=
    MapClusterPt.continuousAt_comp (f := fun y ↦ ‖steepestDescentDir (fun i ↦ g i y)‖)
      hcont_norm hclust
  have hneBot : (𝓝 ‖steepestDescentDir (fun i ↦ g i xStar)‖ ⊓ 𝓝 (0 : ℝ)).NeBot :=
    hclust_norm.neBot.mono (inf_le_inf_left _ h0)
  have hnorm_zero : ‖steepestDescentDir (fun i ↦ g i xStar)‖ = 0 := eq_of_nhds_neBot hneBot
  exact (steepestDescentDir_eq_zero_iff (fun i ↦ g i xStar)).1 (norm_eq_zero.1 hnorm_zero)

/-- Every subsequential limit of an MGDA sequence with sufficient decrease and continuous gradients
at `xStar` is Pareto critical (`0 ∈ convexHull ℝ (Set.range fun i ↦ g i xStar)`). -/
theorem mem_convexHull_of_subseq_mgda
    {J : E → ι → ℝ} {g : ι → E → E} {x : ℕ → E} {φ : ℕ → ℕ} {c : ℝ} {xStar : E} (hc : 0 < c)
    (hdec : ∀ k i, J (x (k + 1)) i ≤
      J (x k) i - c * ‖steepestDescentDir (fun j ↦ g j (x k))‖ ^ 2)
    (hbdd : ∀ i, BddBelow (Set.range fun y ↦ J y i))
    (hφ : Tendsto φ atTop atTop) (hsub : Tendsto (x ∘ φ) atTop (𝓝 xStar))
    (hcont : ∀ i, ContinuousAt (g i) xStar) :
    (0 : E) ∈ convexHull ℝ (Set.range fun i ↦ g i xStar) :=
  mem_convexHull_of_clusterPt_mgda hc hdec hbdd (hsub.mapClusterPt.of_comp hφ) hcont

end DescentAndConvergence

/-! ### Concrete `EuclideanSpace ℝ (Fin 2)` witnesses and scaling distortion -/

section Witnesses

private lemma inner_fin2 (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp only [star_trivial, mul_comm]

private lemma norm_sq_fin2 (u : EuclideanSpace ℝ (Fin 2)) :
    ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_fin2]
  ring

/-- Non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` with vanishing steepest-descent direction:
opposing unit gradients `(1, 0)` and `(-1, 0)` satisfy `steepestDescentDir g = 0`. -/
theorem steepestDescentDir_eq_zero_witness :
    let g : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      ![WithLp.toLp 2 ![(1 : ℝ), 0], WithLp.toLp 2 ![(-1 : ℝ), 0]]
    steepestDescentDir g = 0 := by
  intro g
  rw [steepestDescentDir_eq_zero_iff_simplex]
  refine ⟨fun _ ↦ (1 / 2 : ℝ), fun _ ↦ by norm_num, ?_, ?_⟩
  · rw [Fin.sum_univ_two]; norm_num
  · ext k
    rw [Fin.sum_univ_two]
    fin_cases k <;> simp [g]

/-- Non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` with nonzero steepest-descent direction:
gradients `(1, 1)` and `(1, -1)` have exact steepest-descent direction `(-1, 0) ≠ 0`. -/
theorem steepestDescentDir_ne_zero_witness :
    let g : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      ![WithLp.toLp 2 ![(1 : ℝ), 1], WithLp.toLp 2 ![(1 : ℝ), -1]]
    steepestDescentDir g = WithLp.toLp 2 ![(-1 : ℝ), 0] ∧ steepestDescentDir g ≠ 0 := by
  intro g
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(-1 : ℝ), 0]
  have hdir : steepestDescentDir g = v := by
    rw [steepestDescentDir_eq_iff]
    refine ⟨mem_convexHull_range_iff_simplex.2 ⟨fun _ ↦ (1 / 2 : ℝ), fun _ ↦ by norm_num, ?_, ?_⟩,
      fun i ↦ ?_⟩
    · rw [Fin.sum_univ_two]; norm_num
    · ext k
      rw [Fin.sum_univ_two]
      fin_cases k
      · simp [g, v]; norm_num
      · simp [g, v]
    · rw [inner_fin2, norm_sq_fin2]
      fin_cases i <;> simp [g, v]
  refine ⟨hdir, ?_⟩
  intro h0
  have hcoord := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) (hdir.symm.trans h0)
  simp [v] at hcoord

/-- Concrete gradient-scaling distortion witness on `EuclideanSpace ℝ (Fin 2)`:
for `g_raw = ![(100, 1), (0, -1)]`, the unnormalized steepest-descent direction is
`(-50 / 2501, 2500 / 2501)` (tilted `50×` toward the small-norm gradient `(0, -1)`, with
`|⟪g_norm 1, d_raw⟫| > 100 * |⟪g_norm 0, d_raw⟫|`), whereas normalizing each gradient to unit norm
yields the balanced bisector `d_norm = -(1 / 2) • (g_norm 0 + g_norm 1)` satisfying
`⟪g_norm 0, d_norm⟫ = ⟪g_norm 1, d_norm⟫` and `d_norm 1 < -d_norm 0`. -/
theorem steepestDescentDir_scaling_distortion_witness :
    let gRaw : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      ![WithLp.toLp 2 ![(100 : ℝ), 1], WithLp.toLp 2 ![(0 : ℝ), -1]]
    let gNorm : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      fun i ↦ (‖gRaw i‖⁻¹) • gRaw i
    let dRaw := steepestDescentDir gRaw
    let dNorm := steepestDescentDir gNorm
    dRaw = WithLp.toLp 2 ![(-50 / 2501 : ℝ), 2500 / 2501] ∧
      dRaw 1 = 50 * (-dRaw 0) ∧
      dNorm = -(1 / 2 : ℝ) • (gNorm 0 + gNorm 1) ∧
      ⟪gNorm 0, dNorm⟫ = ⟪gNorm 1, dNorm⟫ ∧
      dNorm 1 < -dNorm 0 ∧
      ⟪gNorm 1, dRaw⟫ < 100 * ⟪gNorm 0, dRaw⟫ := by
  intro gRaw gNorm dRaw dNorm
  let vRaw : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(-50 / 2501 : ℝ), 2500 / 2501]
  have hdRaw : dRaw = vRaw := by
    rw [steepestDescentDir_eq_iff]
    refine ⟨mem_convexHull_range_iff_simplex.2
      ⟨![(1 / 5002 : ℝ), 5001 / 5002], fun i ↦ by fin_cases i <;> norm_num, ?_, ?_⟩, fun i ↦ ?_⟩
    · rw [Fin.sum_univ_two]; norm_num
    · ext k
      rw [Fin.sum_univ_two]
      fin_cases k <;> simp [gRaw, vRaw] <;> norm_num
    · rw [inner_fin2, norm_sq_fin2]
      fin_cases i <;> simp [gRaw, vRaw] <;> norm_num
  have hnorm0_sq : ‖gRaw 0‖ ^ 2 = 10001 := by
    rw [norm_sq_fin2]
    simp [gRaw]
    norm_num
  have hnorm0_pos : 0 < ‖gRaw 0‖ := by
    have : ‖gRaw 0‖ ^ 2 ≠ 0 := by rw [hnorm0_sq]; norm_num
    exact norm_pos_iff.2 (norm_ne_zero_iff.1 (pow_ne_zero_iff two_ne_zero |>.1 this))
  have hnorm1 : ‖gRaw 1‖ = 1 := by
    have hsq : ‖gRaw 1‖ ^ 2 = 1 := by
      rw [norm_sq_fin2]
      simp [gRaw]
    nlinarith [norm_nonneg (gRaw 1)]
  have hunit0 : ‖gNorm 0‖ = 1 := by
    rw [show gNorm 0 = ‖gRaw 0‖⁻¹ • gRaw 0 from rfl, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.2 (le_of_lt hnorm0_pos)),
      inv_mul_cancel₀ (ne_of_gt hnorm0_pos)]
  have hunit1 : ‖gNorm 1‖ = 1 := by
    rw [show gNorm 1 = ‖gRaw 1‖⁻¹ • gRaw 1 from rfl, hnorm1, inv_one, one_smul, hnorm1]
  have h0_inner : ⟪gNorm 0, gNorm 0⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, hunit0]; norm_num
  have h1_inner : ⟪gNorm 1, gNorm 1⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, hunit1]; norm_num
  let vNorm : EuclideanSpace ℝ (Fin 2) := -(1 / 2 : ℝ) • (gNorm 0 + gNorm 1)
  have hdNorm : dNorm = vNorm := by
    rw [steepestDescentDir_eq_iff]
    have hnorm_vNorm : ‖vNorm‖ ^ 2 = (1 / 2 : ℝ) * (1 + ⟪gNorm 0, gNorm 1⟫) := by
      have h0 : ‖gNorm 0‖ ^ 2 = 1 := by rw [hunit0]; norm_num
      have h1 : ‖gNorm 1‖ ^ 2 = 1 := by rw [hunit1]; norm_num
      calc
        ‖vNorm‖ ^ 2 = ((1 / 2 : ℝ) * ‖gNorm 0 + gNorm 1‖) ^ 2 := by
          simp only [vNorm, neg_smul, norm_neg, norm_smul,
            Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        _ = (1 / 4 : ℝ) * ‖gNorm 0 + gNorm 1‖ ^ 2 := by ring
        _ = (1 / 4 : ℝ) * (‖gNorm 0‖ ^ 2 + 2 * ⟪gNorm 0, gNorm 1⟫ + ‖gNorm 1‖ ^ 2) := by
          rw [norm_add_sq_real]
        _ = (1 / 2 : ℝ) * (1 + ⟪gNorm 0, gNorm 1⟫) := by rw [h0, h1]; ring
    refine ⟨mem_convexHull_range_iff_simplex.2
      ⟨fun _ ↦ (1 / 2 : ℝ), fun _ ↦ by norm_num, ?_, ?_⟩, fun i ↦ ?_⟩
    · rw [Fin.sum_univ_two]; norm_num
    · rw [Fin.sum_univ_two]
      simp only [vNorm, neg_smul, smul_add]
      abel
    · fin_cases i
      · change ⟪gNorm 0, vNorm⟫ ≤ -‖vNorm‖ ^ 2
        rw [hnorm_vNorm]
        simp only [vNorm, neg_smul, inner_neg_right, inner_smul_right, inner_add_right, h0_inner]
        linarith
      · change ⟪gNorm 1, vNorm⟫ ≤ -‖vNorm‖ ^ 2
        rw [hnorm_vNorm]
        simp only [vNorm, neg_smul, inner_neg_right, inner_smul_right, inner_add_right, h1_inner,
          real_inner_comm (gNorm 1) (gNorm 0)]
        linarith
  have hgt100 : (100 : ℝ) < ‖gRaw 0‖ := by nlinarith [hnorm0_sq, hnorm0_pos]
  have hlt101 : ‖gRaw 0‖ < 101 := by nlinarith [hnorm0_sq, hnorm0_pos]
  have hbal : ⟪gNorm 0, dNorm⟫ = ⟪gNorm 1, dNorm⟫ := by
    rw [hdNorm]
    simp only [vNorm, neg_smul, inner_neg_right, inner_smul_right, inner_add_right, h0_inner,
      h1_inner, real_inner_comm (gNorm 1) (gNorm 0)]
    ring
  have hcoord_norm : dNorm 1 < -dNorm 0 := by
    have hinv_mul : ‖gRaw 0‖ * ‖gRaw 0‖⁻¹ = 1 := mul_inv_cancel₀ (ne_of_gt hnorm0_pos)
    have h0_eval : dNorm 0 = -(1 / 2 : ℝ) * (‖gRaw 0‖⁻¹ * 100) := by
      rw [hdNorm]
      simp [vNorm, gNorm, gRaw]
    have h1_eval : dNorm 1 = -(1 / 2 : ℝ) * (‖gRaw 0‖⁻¹ - 1) := by
      rw [hdNorm]
      simp only [vNorm, gNorm, neg_smul, PiLp.neg_apply, PiLp.smul_apply, PiLp.add_apply,
        smul_eq_mul, hnorm1, inv_one, one_smul]
      simp [gRaw]
      ring
    rw [h0_eval, h1_eval]
    nlinarith [hlt101, hnorm0_pos, hinv_mul]
  have hdistort : ⟪gNorm 1, dRaw⟫ < 100 * ⟪gNorm 0, dRaw⟫ := by
    have hraw0 : ⟪gRaw 0, dRaw⟫ = -2500 / 2501 := by
      rw [hdRaw, inner_fin2]
      simp [gRaw, vRaw]
      norm_num
    have hraw1 : ⟪gRaw 1, dRaw⟫ = -2500 / 2501 := by
      rw [hdRaw, inner_fin2]
      simp [gRaw, vRaw]
      norm_num
    have hn0 : ⟪gNorm 0, dRaw⟫ = ‖gRaw 0‖⁻¹ * (-2500 / 2501) := by
      simp only [gNorm, real_inner_smul_left, hraw0]
    have hn1 : ⟪gNorm 1, dRaw⟫ = -2500 / 2501 := by
      simp only [gNorm, hnorm1, inv_one, one_smul, hraw1]
    rw [hn0, hn1]
    have hlt : 100 * ‖gRaw 0‖⁻¹ < 1 := by
      rw [mul_inv_lt_iff₀ hnorm0_pos]
      linarith
    nlinarith
  refine ⟨hdRaw, ?_, hdNorm, hbal, hcoord_norm, hdistort⟩
  rw [hdRaw]
  simp [vRaw]
  norm_num

end Witnesses

end Multiobjective
