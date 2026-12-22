/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.GameTheory.VariationalInequality
public import PaperLib.Optimization.Multiobjective.SteepestDescent
public import Mathlib.Analysis.Calculus.Gradient.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Jacobian Descent and Unconflicting Projection of Gradients (UPGrad)

This module develops the coordinate-free Hilbert-space theory of Jacobian descent aggregators and
the Quinton–Rey (2024) Unconflicting Projection of Gradients (`upgradDir`) alongside its
finite-dimensional matrix Jacobian specialization (`upgradMatrixAggregator`,
`jacobianDescentUpdate`):

- **Non-conflicting dual cone and Hilbert cone-projection geometry**: for any indexed family of
  objective gradients `g : ι → E` in a real inner product space `E`, `nonconflictingCone g` is the
  closed convex cone `{v : E | ∀ i, 0 ≤ ⟪g i, v⟫}` of non-conflicting directions, complete whenever
  `E` is complete. For any complete convex cone `K ⊆ E`, `GameTheory.hilbertProjection` satisfies
  exact residual orthogonality `⟪z - u, u⟫ = 0`, `⟪z, u⟫ = ‖u‖ ^ 2`, the Pythagorean identity
  `‖z - u‖ ^ 2 + ‖u‖ ^ 2 = ‖z‖ ^ 2`, norm contraction `‖u‖ ≤ ‖z‖`, nonnegative homogeneity, and the
  polar-cone vanishing criterion `u = 0 ↔ ∀ y ∈ K, ⟪z, y⟫ ≤ 0`.
- **UPGrad projected components, aggregator, and matrix Jacobian interface**: `upgradComponent g i`
  projects `g i` onto `nonconflictingCone g`, `upgradDir g = ∑ i, upgradComponent g i` aggregates
  the projected components over `[Fintype ι]`, and `upgradMatrixAggregator` /
  `jacobianDescentUpdate` specialize to column-gradient Jacobians `J : Matrix (Fin P) (Fin r) ℝ` on
  `EuclideanSpace ℝ (Fin P)`.
- **Unconflicting non-ascendancy, componentwise descent bound, homogeneity, and exact vanishing**:
  `upgradDir g ∈ nonconflictingCone g`, `‖upgradComponent g i‖ ^ 2 ≤ ⟪g i, upgradDir g⟫`,
  `∑ i, ‖upgradComponent g i‖ ^ 2 ≤ ⟪∑ i, g i, upgradDir g⟫`, nonnegative and per-objective positive
  homogeneity, and the infinite-dimensional equivalences characterizing `upgradDir g = 0` by
  `∀ i, upgradComponent g i = 0`, `∀ v ∈ nonconflictingCone g, ∀ i, ⟪g i, v⟫ = 0`, and absence of
  any weak-dominating descent direction `d` (`(∀ j, ⟪g j, d⟫ ≤ 0) ∧ (∃ i, ⟪g i, d⟫ < 0)`),
  together with the implication `upgradDir g = 0 → steepestDescentDir g = 0`.
- **First-order strict descent and `K`-smooth quadratic decrease**: strict step-size descent under
  `HasGradientAt` whenever `upgradComponent g i₀ ≠ 0` (yielding `StronglyDominates` when every
  component projection is nonzero), and explicit quadratic decrease bounds under
  `TauCeti.HasLipschitzGrad`.
- **Concrete separation and benchmark witnesses on `EuclideanSpace ℝ (Fin 2)`**: zero-gradient stall
  separation between `steepestDescentDir g = 0` and `upgradDir g = EuclideanSpace.single 0 1 ≠ 0`,
  explicit obtuse-angle conflicting projection (`(4 / 5, 2 / 5)` and `(0, 2)` summing to
  `(4 / 5, 12 / 5)`), and antipodal opposing-gradients equilibrium (`upgradDir g = 0`).

## Main declarations

- `Multiobjective.nonconflictingCone`, `Multiobjective.nonconflictingCone_def`,
  `Multiobjective.mem_nonconflictingCone_iff`, `Multiobjective.zero_mem_nonconflictingCone`,
  `Multiobjective.nonconflictingCone_nonempty`, `Multiobjective.smul_mem_nonconflictingCone`,
  `Multiobjective.add_mem_nonconflictingCone`, `Multiobjective.sum_mem_nonconflictingCone`,
  `Multiobjective.convex_nonconflictingCone`, `Multiobjective.isClosed_nonconflictingCone`,
  `Multiobjective.isComplete_nonconflictingCone`.
- `Multiobjective.inner_sub_hilbertProjection_cone_eq_zero`,
  `Multiobjective.inner_hilbertProjection_cone_eq_norm_sq`,
  `Multiobjective.norm_sub_hilbertProjection_cone_sq_add_norm_sq`,
  `Multiobjective.norm_hilbertProjection_cone_le`,
  `Multiobjective.hilbertProjection_cone_smul`,
  `Multiobjective.hilbertProjection_cone_eq_zero_iff`.
- `Multiobjective.upgradComponent`, `Multiobjective.upgradDir`,
  `Multiobjective.upgradMatrixAggregator`, `Multiobjective.jacobianDescentUpdate`.
- `Multiobjective.upgradComponent_mem_nonconflictingCone`,
  `Multiobjective.upgradDir_mem_nonconflictingCone`,
  `Multiobjective.inner_upgradComponent_eq_norm_sq`,
  `Multiobjective.norm_upgradComponent_sq_le_inner_upgradDir`,
  `Multiobjective.sum_norm_upgradComponent_sq_le_inner_sum_upgradDir`,
  `Multiobjective.upgradComponent_smul`, `Multiobjective.upgradDir_smul`,
  `Multiobjective.upgradDir_eq_zero_iff`,
  `Multiobjective.upgradDir_eq_zero_iff_forall_inner_eq_zero`,
  `Multiobjective.upgradDir_eq_zero_iff_no_dominating_dir`,
  `Multiobjective.steepestDescentDir_eq_zero_of_upgradDir_eq_zero`.
- `Multiobjective.exists_upgrad_strict_descent`,
  `Multiobjective.exists_upgrad_stronglyDominates`,
  `Multiobjective.smooth_upgrad_step_le`,
  `Multiobjective.smooth_upgrad_optimal_step_le`.
- `Multiobjective.exists_steepestDescentDir_eq_zero_and_upgradDir_ne_zero`,
  `Multiobjective.upgradDir_conflicting_fin2_witness`,
  `Multiobjective.upgradDir_opposing_eq_zero_fin2`.

## References

* Carmine Delle Femine, *KKT-Informed Neural Network*, arXiv:2409.09087 (2024) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

namespace Multiobjective

open Filter Topology
open scoped RealInnerProductSpace

/-! ### Non-conflicting dual cone and Hilbert cone-projection geometry -/

section NonconflictingCone

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The non-conflicting dual cone `{v : E | ∀ i, 0 ≤ ⟪g i, v⟫}` associated with an indexed family
of objective gradients `g : ι → E`. -/
def nonconflictingCone (g : ι → E) : Set E :=
  {v : E | ∀ i, 0 ≤ ⟪g i, v⟫}

/-- Definitional unfolding of `Multiobjective.nonconflictingCone`. -/
theorem nonconflictingCone_def (g : ι → E) :
    nonconflictingCone g = {v : E | ∀ i, 0 ≤ ⟪g i, v⟫} := rfl

/-- Membership characterization for `Multiobjective.nonconflictingCone`. -/
@[simp, grind =]
theorem mem_nonconflictingCone_iff {g : ι → E} {v : E} :
    v ∈ nonconflictingCone g ↔ ∀ i, 0 ≤ ⟪g i, v⟫ := Iff.rfl

/-- The zero vector belongs to `nonconflictingCone g` for every family `g : ι → E`. -/
theorem zero_mem_nonconflictingCone (g : ι → E) : (0 : E) ∈ nonconflictingCone g :=
  fun i ↦ by rw [inner_zero_right]

/-- The non-conflicting dual cone `nonconflictingCone g` is always nonempty. -/
theorem nonconflictingCone_nonempty (g : ι → E) : (nonconflictingCone g).Nonempty :=
  ⟨0, zero_mem_nonconflictingCone g⟩

/-- Closure of `nonconflictingCone g` under nonnegative scalar multiplication (`0 ≤ c`). -/
theorem smul_mem_nonconflictingCone {g : ι → E} {c : ℝ} (hc : 0 ≤ c) {v : E}
    (hv : v ∈ nonconflictingCone g) : c • v ∈ nonconflictingCone g :=
  fun i ↦ by
    rw [inner_smul_right]
    exact mul_nonneg hc (hv i)

/-- Closure of `nonconflictingCone g` under vector addition. -/
theorem add_mem_nonconflictingCone {g : ι → E} {u v : E} (hu : u ∈ nonconflictingCone g)
    (hv : v ∈ nonconflictingCone g) : u + v ∈ nonconflictingCone g :=
  fun i ↦ by
    rw [inner_add_right]
    exact add_nonneg (hu i) (hv i)

/-- Closure of `nonconflictingCone g` under finite sums over any `Finset`. -/
theorem sum_mem_nonconflictingCone {κ : Type*} (s : Finset κ) {g : ι → E} {f : κ → E}
    (hf : ∀ k ∈ s, f k ∈ nonconflictingCone g) : (∑ k ∈ s, f k) ∈ nonconflictingCone g :=
  fun i ↦ by
    rw [inner_sum]
    exact Finset.sum_nonneg fun k hk ↦ hf k hk i

/-- Convexity of `nonconflictingCone g` over `ℝ`. -/
theorem convex_nonconflictingCone (g : ι → E) : Convex ℝ (nonconflictingCone g) :=
  fun _ hu _ hv _ _ ha hb _ ↦
    add_mem_nonconflictingCone (smul_mem_nonconflictingCone ha hu)
      (smul_mem_nonconflictingCone hb hv)

/-- Closedness of `nonconflictingCone g` as an intersection of closed half-spaces. -/
theorem isClosed_nonconflictingCone (g : ι → E) : IsClosed (nonconflictingCone g) := by
  have heq : nonconflictingCone g = ⋂ i, {v : E | 0 ≤ ⟪g i, v⟫} := by
    ext v
    simp only [mem_nonconflictingCone_iff, Set.mem_iInter, Set.mem_ofPred_eq]
  rw [heq]
  exact isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_const.inner continuous_id)

/-- For the zero gradient family, `nonconflictingCone 0` is the entire ambient space `Set.univ`. -/
@[simp]
theorem nonconflictingCone_zero : nonconflictingCone (0 : ι → E) = Set.univ := by
  ext v
  simp only [mem_nonconflictingCone_iff, Pi.zero_apply, inner_zero_left, le_rfl, implies_true,
    Set.mem_univ]

/-- Positive per-objective rescaling (`∀ i, 0 < c i`) preserves `nonconflictingCone`. -/
theorem nonconflictingCone_smul_pi_of_pos {g : ι → E} {c : ι → ℝ} (hc : ∀ i, 0 < c i) :
    nonconflictingCone (fun i ↦ c i • g i) = nonconflictingCone g := by
  ext v
  simp only [mem_nonconflictingCone_iff, real_inner_smul_left]
  exact forall_congr' fun i ↦ mul_nonneg_iff_of_pos_left (hc i)

/-- Positive uniform scalar multiplication (`0 < c`) preserves `nonconflictingCone`. -/
theorem nonconflictingCone_smul_of_pos {g : ι → E} {c : ℝ} (hc : 0 < c) :
    nonconflictingCone (c • g) = nonconflictingCone g :=
  nonconflictingCone_smul_pi_of_pos fun _ ↦ hc

end NonconflictingCone

section CompleteNonconflictingCone

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- In a complete real inner product space, `nonconflictingCone g` is complete. -/
theorem isComplete_nonconflictingCone (g : ι → E) : IsComplete (nonconflictingCone g) :=
  (isClosed_nonconflictingCone g).isComplete

end CompleteNonconflictingCone

section HilbertConeProjection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Orthogonality of residual and projection onto a complete convex cone `K`: if `0 ∈ K` and `K` is
closed under nonnegative scalar multiplication, then `⟪z - u, u⟫ = 0` for
`u = GameTheory.hilbertProjection K hne hcomp hconv z`. -/
theorem inner_sub_hilbertProjection_cone_eq_zero {K : Set E} (hne : K.Nonempty)
    (hcomp : IsComplete K) (hconv : Convex ℝ K) (hzero : (0 : E) ∈ K)
    (hcone : ∀ c : ℝ, 0 ≤ c → ∀ v ∈ K, c • v ∈ K) (z : E) :
    ⟪z - GameTheory.hilbertProjection K hne hcomp hconv z,
      GameTheory.hilbertProjection K hne hcomp hconv z⟫ = 0 := by
  set u := GameTheory.hilbertProjection K hne hcomp hconv z
  have hu : u ∈ K := GameTheory.hilbertProjection_mem K hne hcomp hconv z
  have h0 : ⟪z - u, (0 : E) - u⟫ ≤ 0 :=
    GameTheory.inner_hilbertProjection_le_zero hne hcomp hconv z hzero
  rw [zero_sub, inner_neg_right] at h0
  have h2 : ⟪z - u, (2 : ℝ) • u - u⟫ ≤ 0 :=
    GameTheory.inner_hilbertProjection_le_zero hne hcomp hconv z (hcone 2 (by norm_num) u hu)
  have h2_eq : (2 : ℝ) • u - u = u := by rw [two_smul, add_sub_cancel_left]
  rw [h2_eq] at h2
  linarith

/-- Self-inner-product identity for Hilbert projection onto a complete convex cone `K`:
`⟪z, u⟫ = ‖u‖ ^ 2` where `u = GameTheory.hilbertProjection K hne hcomp hconv z`. -/
theorem inner_hilbertProjection_cone_eq_norm_sq {K : Set E} (hne : K.Nonempty)
    (hcomp : IsComplete K) (hconv : Convex ℝ K) (hzero : (0 : E) ∈ K)
    (hcone : ∀ c : ℝ, 0 ≤ c → ∀ v ∈ K, c • v ∈ K) (z : E) :
    ⟪z, GameTheory.hilbertProjection K hne hcomp hconv z⟫ =
      ‖GameTheory.hilbertProjection K hne hcomp hconv z‖ ^ 2 := by
  have h := inner_sub_hilbertProjection_cone_eq_zero hne hcomp hconv hzero hcone z
  rw [inner_sub_left, real_inner_self_eq_norm_sq] at h
  linarith

/-- Exact Pythagorean identity for Hilbert projection onto a complete convex cone `K`:
`‖z - u‖ ^ 2 + ‖u‖ ^ 2 = ‖z‖ ^ 2` where `u = GameTheory.hilbertProjection K hne hcomp hconv z`. -/
theorem norm_sub_hilbertProjection_cone_sq_add_norm_sq {K : Set E} (hne : K.Nonempty)
    (hcomp : IsComplete K) (hconv : Convex ℝ K) (hzero : (0 : E) ∈ K)
    (hcone : ∀ c : ℝ, 0 ≤ c → ∀ v ∈ K, c • v ∈ K) (z : E) :
    ‖z - GameTheory.hilbertProjection K hne hcomp hconv z‖ ^ 2 +
        ‖GameTheory.hilbertProjection K hne hcomp hconv z‖ ^ 2 =
      ‖z‖ ^ 2 := by
  set u := GameTheory.hilbertProjection K hne hcomp hconv z
  have horth := inner_sub_hilbertProjection_cone_eq_zero hne hcomp hconv hzero hcone z
  have hexp := norm_add_sq_real (z - u) u
  rw [sub_add_cancel] at hexp
  linarith

/-- Norm contraction for Hilbert projection onto a complete convex cone `K`: `‖u‖ ≤ ‖z‖`. -/
theorem norm_hilbertProjection_cone_le {K : Set E} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (hzero : (0 : E) ∈ K) (hcone : ∀ c : ℝ, 0 ≤ c → ∀ v ∈ K, c • v ∈ K)
    (z : E) :
    ‖GameTheory.hilbertProjection K hne hcomp hconv z‖ ≤ ‖z‖ := by
  set u := GameTheory.hilbertProjection K hne hcomp hconv z
  have hpyth := norm_sub_hilbertProjection_cone_sq_add_norm_sq hne hcomp hconv hzero hcone z
  have hsq : ‖u‖ ^ 2 ≤ ‖z‖ ^ 2 := by linarith [sq_nonneg ‖z - u‖]
  nlinarith [norm_nonneg u, norm_nonneg z]

/-- Nonnegative scalar homogeneity (`0 ≤ c`) of Hilbert projection onto a complete convex cone. -/
theorem hilbertProjection_cone_smul {K : Set E} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (hcone : ∀ c : ℝ, 0 ≤ c → ∀ v ∈ K, c • v ∈ K) {c : ℝ} (hc : 0 ≤ c)
    (z : E) :
    GameTheory.hilbertProjection K hne hcomp hconv (c • z) =
      c • GameTheory.hilbertProjection K hne hcomp hconv z := by
  set u := GameTheory.hilbertProjection K hne hcomp hconv z
  have hu : u ∈ K := GameTheory.hilbertProjection_mem K hne hcomp hconv z
  symm
  rw [GameTheory.eq_hilbertProjection_iff hne hcomp hconv]
  refine ⟨hcone c hc u hu, fun y hy ↦ ?_⟩
  rcases hc.eq_or_lt with rfl | hc_pos
  · simp
  · have hy_inv : c⁻¹ • y ∈ K := hcone c⁻¹ (inv_nonneg.mpr hc_pos.le) y hy
    have hvi := GameTheory.inner_hilbertProjection_le_zero hne hcomp hconv z hy_inv
    have hsub1 : c • z - c • u = c • (z - u) := (smul_sub c z u).symm
    have hsub2 : y - c • u = c • (c⁻¹ • y - u) := by
      rw [smul_sub, smul_smul, mul_inv_cancel₀ hc_pos.ne', one_smul]
    rw [hsub1, hsub2, real_inner_smul_left, real_inner_smul_right]
    exact mul_nonpos_of_nonneg_of_nonpos hc_pos.le (mul_nonpos_of_nonneg_of_nonpos hc_pos.le hvi)

/-- Polar-cone characterization of vanishing Hilbert projection onto a complete convex cone
containing `0`: `GameTheory.hilbertProjection K hne hcomp hconv z = 0` iff `⟪z, y⟫ ≤ 0` for all
`y ∈ K`. -/
theorem hilbertProjection_cone_eq_zero_iff {K : Set E} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (hzero : (0 : E) ∈ K) (z : E) :
    GameTheory.hilbertProjection K hne hcomp hconv z = 0 ↔ ∀ y ∈ K, ⟪z, y⟫ ≤ 0 := by
  rw [eq_comm, GameTheory.eq_hilbertProjection_iff hne hcomp hconv]
  simp only [hzero, sub_zero, true_and]

end HilbertConeProjection

/-! ### UPGrad projected components, aggregator, and matrix Jacobian interface -/

section UpgradComponents

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The `i`-th UPGrad projected component: the Hilbert metric projection of `g i` onto
`nonconflictingCone g`. -/
noncomputable def upgradComponent (g : ι → E) (i : ι) : E :=
  GameTheory.hilbertProjection (nonconflictingCone g) (nonconflictingCone_nonempty g)
    (isComplete_nonconflictingCone g) (convex_nonconflictingCone g) (g i)

/-- Definitional unfolding of `Multiobjective.upgradComponent`. -/
theorem upgradComponent_def (g : ι → E) (i : ι) :
    upgradComponent g i =
      GameTheory.hilbertProjection (nonconflictingCone g) (nonconflictingCone_nonempty g)
        (isComplete_nonconflictingCone g) (convex_nonconflictingCone g) (g i) := rfl

/-- Every UPGrad projected component `upgradComponent g i` belongs to `nonconflictingCone g`. -/
theorem upgradComponent_mem_nonconflictingCone (g : ι → E) (i : ι) :
    upgradComponent g i ∈ nonconflictingCone g :=
  GameTheory.hilbertProjection_mem (nonconflictingCone g) (nonconflictingCone_nonempty g)
    (isComplete_nonconflictingCone g) (convex_nonconflictingCone g) (g i)

/-- Every objective gradient `g j` has nonnegative inner product with `upgradComponent g i`. -/
theorem inner_upgradComponent_nonneg (g : ι → E) (j i : ι) :
    0 ≤ ⟪g j, upgradComponent g i⟫ :=
  upgradComponent_mem_nonconflictingCone g i j

/-- Residual orthogonality for `upgradComponent`:
`⟪g i - upgradComponent g i, upgradComponent g i⟫ = 0`. -/
theorem inner_sub_upgradComponent_eq_zero (g : ι → E) (i : ι) :
    ⟪g i - upgradComponent g i, upgradComponent g i⟫ = 0 :=
  inner_sub_hilbertProjection_cone_eq_zero (nonconflictingCone_nonempty g)
    (isComplete_nonconflictingCone g) (convex_nonconflictingCone g)
    (zero_mem_nonconflictingCone g) (fun _ hc _ hv ↦ smul_mem_nonconflictingCone hc hv) (g i)

/-- Self-inner-product identity for `upgradComponent`:
`⟪g i, upgradComponent g i⟫ = ‖upgradComponent g i‖ ^ 2`. -/
theorem inner_upgradComponent_eq_norm_sq (g : ι → E) (i : ι) :
    ⟪g i, upgradComponent g i⟫ = ‖upgradComponent g i‖ ^ 2 :=
  inner_hilbertProjection_cone_eq_norm_sq (nonconflictingCone_nonempty g)
    (isComplete_nonconflictingCone g) (convex_nonconflictingCone g)
    (zero_mem_nonconflictingCone g) (fun _ hc _ hv ↦ smul_mem_nonconflictingCone hc hv) (g i)

/-- Pythagorean decomposition for `upgradComponent`:
`‖g i - upgradComponent g i‖ ^ 2 + ‖upgradComponent g i‖ ^ 2 = ‖g i‖ ^ 2`. -/
theorem norm_sub_upgradComponent_sq_add_norm_sq (g : ι → E) (i : ι) :
    ‖g i - upgradComponent g i‖ ^ 2 + ‖upgradComponent g i‖ ^ 2 = ‖g i‖ ^ 2 :=
  norm_sub_hilbertProjection_cone_sq_add_norm_sq (nonconflictingCone_nonempty g)
    (isComplete_nonconflictingCone g) (convex_nonconflictingCone g)
    (zero_mem_nonconflictingCone g) (fun _ hc _ hv ↦ smul_mem_nonconflictingCone hc hv) (g i)

/-- Each UPGrad projected component has norm at most `‖g i‖`. -/
theorem norm_upgradComponent_le (g : ι → E) (i : ι) :
    ‖upgradComponent g i‖ ≤ ‖g i‖ :=
  norm_hilbertProjection_cone_le (nonconflictingCone_nonempty g) (isComplete_nonconflictingCone g)
    (convex_nonconflictingCone g) (zero_mem_nonconflictingCone g)
    (fun _ hc _ hv ↦ smul_mem_nonconflictingCone hc hv) (g i)

/-- If `g i` already lies in `nonconflictingCone g`, then `upgradComponent g i = g i`. -/
theorem upgradComponent_eq_self_of_mem {g : ι → E} {i : ι} (hi : g i ∈ nonconflictingCone g) :
    upgradComponent g i = g i :=
  GameTheory.hilbertProjection_eq_self (nonconflictingCone_nonempty g)
    (isComplete_nonconflictingCone g) (convex_nonconflictingCone g) hi

/-- Vanishing of `upgradComponent` on the zero gradient family. -/
@[simp]
theorem upgradComponent_zero (i : ι) : upgradComponent (0 : ι → E) i = 0 :=
  upgradComponent_eq_self_of_mem (zero_mem_nonconflictingCone 0)

/-- Positive per-objective rescaling (`∀ j, 0 < c j`) scales each `upgradComponent` by `c i`. -/
theorem upgradComponent_smul_pi_of_pos {g : ι → E} {c : ι → ℝ} (hc : ∀ j, 0 < c j) (i : ι) :
    upgradComponent (fun j ↦ c j • g j) i = c i • upgradComponent g i := by
  set u := upgradComponent g i
  have hcone_eq := nonconflictingCone_smul_pi_of_pos (g := g) hc
  have hu_mem : c i • u ∈ nonconflictingCone (fun j ↦ c j • g j) := by
    rw [hcone_eq]
    exact smul_mem_nonconflictingCone (hc i).le (upgradComponent_mem_nonconflictingCone g i)
  symm
  rw [upgradComponent_def, GameTheory.eq_hilbertProjection_iff]
  refine ⟨hu_mem, fun y hy ↦ ?_⟩
  rw [hcone_eq] at hy
  have hy_inv : (c i)⁻¹ • y ∈ nonconflictingCone g :=
    smul_mem_nonconflictingCone (inv_nonneg.mpr (hc i).le) hy
  have hvi := GameTheory.inner_hilbertProjection_le_zero (nonconflictingCone_nonempty g)
    (isComplete_nonconflictingCone g) (convex_nonconflictingCone g) (g i) hy_inv
  have hsub1 : c i • g i - c i • u = c i • (g i - u) := (smul_sub (c i) (g i) u).symm
  have hsub2 : y - c i • u = c i • ((c i)⁻¹ • y - u) := by
    rw [smul_sub, smul_smul, mul_inv_cancel₀ (hc i).ne', one_smul]
  rw [hsub1, hsub2, real_inner_smul_left, real_inner_smul_right]
  exact mul_nonpos_of_nonneg_of_nonpos (hc i).le
    (mul_nonpos_of_nonneg_of_nonpos (hc i).le hvi)

/-- Nonnegative homogeneous scaling (`0 ≤ c`) of `upgradComponent`:
`upgradComponent (c • g) i = c • upgradComponent g i`. -/
theorem upgradComponent_smul {g : ι → E} {c : ℝ} (hc : 0 ≤ c) (i : ι) :
    upgradComponent (c • g) i = c • upgradComponent g i := by
  rcases hc.eq_or_lt with rfl | hc_pos
  · simp
  · exact upgradComponent_smul_pi_of_pos (fun _ ↦ hc_pos) i

/-- Exact vanishing criterion for a single UPGrad projected component:
`upgradComponent g i = 0` if and only if `⟪g i, v⟫ = 0` for every `v ∈ nonconflictingCone g`. -/
theorem upgradComponent_eq_zero_iff (g : ι → E) (i : ι) :
    upgradComponent g i = 0 ↔ ∀ v ∈ nonconflictingCone g, ⟪g i, v⟫ = 0 := by
  rw [upgradComponent_def,
    hilbertProjection_cone_eq_zero_iff (nonconflictingCone_nonempty g)
      (isComplete_nonconflictingCone g) (convex_nonconflictingCone g)
      (zero_mem_nonconflictingCone g)]
  exact forall₂_congr fun v hv ↦ ⟨fun hle ↦ le_antisymm hle (hv i), fun heq ↦ heq.le⟩

end UpgradComponents

section UpgradAggregator

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [Fintype ι]

/-- The Quinton–Rey (2024) UPGrad aggregated direction `∑ i : ι, upgradComponent g i`, subtracted
in Jacobian descent updates `w ↦ w - η • upgradDir g`. -/
noncomputable def upgradDir (g : ι → E) : E :=
  ∑ i : ι, upgradComponent g i

/-- Definitional unfolding of `Multiobjective.upgradDir`. -/
theorem upgradDir_def (g : ι → E) :
    upgradDir g = ∑ i : ι, upgradComponent g i := rfl

/-- The aggregated UPGrad direction `upgradDir g` belongs to `nonconflictingCone g`. -/
theorem upgradDir_mem_nonconflictingCone (g : ι → E) :
    upgradDir g ∈ nonconflictingCone g :=
  sum_mem_nonconflictingCone Finset.univ fun i _ ↦ upgradComponent_mem_nonconflictingCone g i

/-- Non-ascendancy inner-product property: `0 ≤ ⟪g j, upgradDir g⟫` for every criterion `j : ι`. -/
theorem inner_upgradDir_nonneg (g : ι → E) (j : ι) :
    0 ≤ ⟪g j, upgradDir g⟫ :=
  upgradDir_mem_nonconflictingCone g j

/-- Moving along `-η • upgradDir g` for `0 ≤ η` has nonpositive directional derivative
`⟪g j, -η • upgradDir g⟫ ≤ 0` on every objective `j : ι`. -/
theorem inner_neg_smul_upgradDir_nonpos (g : ι → E) {η : ℝ} (hη : 0 ≤ η) (j : ι) :
    ⟪g j, -η • upgradDir g⟫ ≤ 0 := by
  rw [neg_smul, inner_neg_right, inner_smul_right]
  exact neg_nonpos.mpr (mul_nonneg hη (inner_upgradDir_nonneg g j))

/-- Norm stability bound: `‖upgradDir g‖ ≤ ∑ i, ‖g i‖`. -/
theorem norm_upgradDir_le_sum (g : ι → E) :
    ‖upgradDir g‖ ≤ ∑ i : ι, ‖g i‖ :=
  (norm_sum_le Finset.univ (upgradComponent g)).trans
    (Finset.sum_le_sum fun i _ ↦ norm_upgradComponent_le g i)

/-- Conflict-free collapse: when `0 ≤ ⟪g j, g i⟫` for all `j, i : ι`, `upgradDir g = ∑ i, g i`. -/
theorem upgradDir_eq_sum_of_pairwise_nonneg {g : ι → E} (h : ∀ j i, 0 ≤ ⟪g j, g i⟫) :
    upgradDir g = ∑ i : ι, g i :=
  Finset.sum_congr rfl fun i _ ↦ upgradComponent_eq_self_of_mem fun j ↦ h j i

/-- Vanishing of `upgradDir` on the zero gradient family. -/
@[simp]
theorem upgradDir_zero : upgradDir (0 : ι → E) = 0 := by
  simp [upgradDir_def]

/-- **Key unconflicting descent bound**: for every `i : ι`,
`‖upgradComponent g i‖ ^ 2 ≤ ⟪g i, upgradDir g⟫`. -/
theorem norm_upgradComponent_sq_le_inner_upgradDir (g : ι → E) (i : ι) :
    ‖upgradComponent g i‖ ^ 2 ≤ ⟪g i, upgradDir g⟫ := by
  calc
    ‖upgradComponent g i‖ ^ 2 = ⟪g i, upgradComponent g i⟫ :=
      (inner_upgradComponent_eq_norm_sq g i).symm
    _ ≤ ∑ k : ι, ⟪g i, upgradComponent g k⟫ :=
      Finset.single_le_sum (fun k _ ↦ inner_upgradComponent_nonneg g i k) (Finset.mem_univ i)
    _ = ⟪g i, upgradDir g⟫ := by rw [upgradDir_def, inner_sum]

/-- Aggregate unconflicting descent bound summing over all objectives:
`∑ i, ‖upgradComponent g i‖ ^ 2 ≤ ⟪∑ i, g i, upgradDir g⟫`. -/
theorem sum_norm_upgradComponent_sq_le_inner_sum_upgradDir (g : ι → E) :
    ∑ i : ι, ‖upgradComponent g i‖ ^ 2 ≤ ⟪∑ i : ι, g i, upgradDir g⟫ := by
  rw [sum_inner]
  exact Finset.sum_le_sum fun i _ ↦ norm_upgradComponent_sq_le_inner_upgradDir g i

/-- Whenever `upgradComponent g i ≠ 0`, `upgradDir g` achieves a strictly positive inner product
`0 < ⟪g i, upgradDir g⟫` with `g i`. -/
theorem inner_upgradDir_pos_of_upgradComponent_ne_zero {g : ι → E} {i : ι}
    (hi : upgradComponent g i ≠ 0) : 0 < ⟪g i, upgradDir g⟫ :=
  lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr hi))
    (norm_upgradComponent_sq_le_inner_upgradDir g i)

/-- Nonnegative homogeneous scaling (`0 ≤ c`) of `upgradDir`:
`upgradDir (c • g) = c • upgradDir g`. -/
theorem upgradDir_smul {g : ι → E} {c : ℝ} (hc : 0 ≤ c) :
    upgradDir (c • g) = c • upgradDir g := by
  rw [upgradDir_def, upgradDir_def, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ upgradComponent_smul hc i

/-- Under positive per-objective scaling (`∀ j, 0 < c j`), `upgradDir` is the `c`-weighted sum of
the unscaled projected components `upgradComponent g i`. -/
theorem upgradDir_smul_pi_of_pos {g : ι → E} {c : ι → ℝ} (hc : ∀ j, 0 < c j) :
    upgradDir (fun j ↦ c j • g j) = ∑ i : ι, c i • upgradComponent g i := by
  rw [upgradDir_def]
  exact Finset.sum_congr rfl fun i _ ↦ upgradComponent_smul_pi_of_pos hc i

/-- Componentwise vanishing characterization: `upgradDir g = 0` if and only if
`upgradComponent g i = 0` for every `i : ι`. -/
theorem upgradDir_eq_zero_iff (g : ι → E) :
    upgradDir g = 0 ↔ ∀ i, upgradComponent g i = 0 := by
  refine ⟨fun h0 i ↦ ?_, fun hall ↦ ?_⟩
  · have hle := norm_upgradComponent_sq_le_inner_upgradDir g i
    rw [h0, inner_zero_right] at hle
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _)))
  · simp [upgradDir_def, hall]

/-- Dual-cone orthogonality characterization: `upgradDir g = 0` if and only if every vector in
`nonconflictingCone g` is orthogonal to every gradient `g i`. -/
theorem upgradDir_eq_zero_iff_forall_inner_eq_zero (g : ι → E) :
    upgradDir g = 0 ↔ ∀ v ∈ nonconflictingCone g, ∀ i, ⟪g i, v⟫ = 0 := by
  rw [upgradDir_eq_zero_iff]
  simp only [upgradComponent_eq_zero_iff]
  exact ⟨fun h v hv i ↦ h i v hv, fun h i v hv ↦ h v hv i⟩

/-- **First-order weak-dominating descent characterization of `upgradDir g = 0`**:
`upgradDir g = 0` if and only if there exists no direction `d : E` satisfying `⟪g j, d⟫ ≤ 0` for
all `j : ι` and `⟪g i, d⟫ < 0` for at least one `i : ι`. -/
theorem upgradDir_eq_zero_iff_no_dominating_dir (g : ι → E) :
    upgradDir g = 0 ↔ ¬ ∃ d : E, (∀ j, ⟪g j, d⟫ ≤ 0) ∧ ∃ i, ⟪g i, d⟫ < 0 := by
  rw [upgradDir_eq_zero_iff_forall_inner_eq_zero]
  refine ⟨fun hall ⟨d, hle, i, hlt⟩ ↦ ?_, fun hno v hv i ↦ ?_⟩
  · have hmem : -d ∈ nonconflictingCone g := fun j ↦ by
      rw [inner_neg_right]
      exact neg_nonneg.mpr (hle j)
    have hzero := hall (-d) hmem i
    rw [inner_neg_right] at hzero
    linarith
  · apply le_antisymm _ (hv i)
    by_contra! hpos
    refine hno ⟨-v, fun j ↦ ?_, i, ?_⟩
    · rw [inner_neg_right]
      exact neg_nonpos.mpr (hv j)
    · rw [inner_neg_right]
      linarith

/-- Positive per-objective gradient rescaling preserves the exact vanishing condition
`upgradDir g = 0`. -/
theorem upgradDir_smul_pi_eq_zero_iff {g : ι → E} {c : ι → ℝ} (hc : ∀ j, 0 < c j) :
    upgradDir (fun j ↦ c j • g j) = 0 ↔ upgradDir g = 0 := by
  rw [upgradDir_eq_zero_iff, upgradDir_eq_zero_iff]
  refine forall_congr' fun i ↦ ?_
  rw [upgradComponent_smul_pi_of_pos hc i, smul_eq_zero]
  exact or_iff_right (hc i).ne'

/-- On `[Nonempty ι]`, vanishing of `upgradDir g` implies vanishing of the MGDA steepest-descent
direction `steepestDescentDir g`. -/
theorem steepestDescentDir_eq_zero_of_upgradDir_eq_zero [Nonempty ι] {g : ι → E}
    (h : upgradDir g = 0) : steepestDescentDir g = 0 := by
  by_contra hne
  have hno := (upgradDir_eq_zero_iff_no_dominating_dir g).mp h
  let d := steepestDescentDir g
  have hd_pos : 0 < ‖d‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
  let i₀ : ι := Classical.arbitrary ι
  refine hno ⟨d, fun j ↦ ?_, i₀, ?_⟩
  · exact (inner_le_neg_norm_sq_steepestDescentDir g j).trans (neg_nonpos.mpr hd_pos.le)
  · exact lt_of_le_of_lt (inner_le_neg_norm_sq_steepestDescentDir g i₀) (neg_lt_zero.mpr hd_pos)

/-- On `[Nonempty ι]`, vanishing of `upgradDir g` implies Pareto criticality
`0 ∈ convexHull ℝ (Set.range g)`. -/
theorem zero_mem_convexHull_of_upgradDir_eq_zero [Nonempty ι] {g : ι → E}
    (h : upgradDir g = 0) : (0 : E) ∈ convexHull ℝ (Set.range g) :=
  (steepestDescentDir_eq_zero_iff g).mp (steepestDescentDir_eq_zero_of_upgradDir_eq_zero h)

end UpgradAggregator

/-! ### Finite-dimensional matrix Jacobian specialization -/

section MatrixJacobian

/-- Matrix specialization of UPGrad on `EuclideanSpace ℝ (Fin P)`: for a Jacobian matrix
`J : Matrix (Fin P) (Fin r) ℝ` whose `c`-th column is the gradient of objective `c` with respect
to the `P` parameters, `upgradMatrixAggregator J` returns the aggregated update vector. -/
noncomputable def upgradMatrixAggregator {P r : ℕ} (J : Matrix (Fin P) (Fin r) ℝ) :
    EuclideanSpace ℝ (Fin P) :=
  upgradDir (fun c : Fin r ↦ WithLp.toLp 2 fun k ↦ J k c)

/-- Definitional unfolding of `Multiobjective.upgradMatrixAggregator`. -/
theorem upgradMatrixAggregator_def {P r : ℕ} (J : Matrix (Fin P) (Fin r) ℝ) :
    upgradMatrixAggregator J = upgradDir (fun c : Fin r ↦ WithLp.toLp 2 fun k ↦ J k c) := rfl

/-- Vanishing of `upgradMatrixAggregator` on the zero Jacobian matrix. -/
@[simp, grind =]
theorem upgradMatrixAggregator_zero (P r : ℕ) :
    upgradMatrixAggregator (0 : Matrix (Fin P) (Fin r) ℝ) = 0 := by
  have hzero : (fun c : Fin r ↦ WithLp.toLp 2 fun k : Fin P ↦ (0 : Matrix (Fin P) (Fin r) ℝ) k c) =
      0 := by
    ext c k
    rfl
  rw [upgradMatrixAggregator_def, hzero, upgradDir_zero]

/-- Nonnegative scalar homogeneity (`0 ≤ a`) of `upgradMatrixAggregator`. -/
theorem upgradMatrixAggregator_smul {P r : ℕ} {a : ℝ} (ha : 0 ≤ a)
    (J : Matrix (Fin P) (Fin r) ℝ) :
    upgradMatrixAggregator (a • J) = a • upgradMatrixAggregator J := by
  have hsmul : (fun c : Fin r ↦ WithLp.toLp 2 fun k ↦ (a • J) k c) =
      a • (fun c : Fin r ↦ WithLp.toLp 2 fun k ↦ J k c) := by
    ext c k
    rfl
  rw [upgradMatrixAggregator_def, upgradMatrixAggregator_def, hsmul, upgradDir_smul ha]

/-- Matrix non-conflicting inequality `(J.transpose.mulVec (upgradMatrixAggregator J).ofLp) c ≥ 0`
for every column index `c : Fin r`. -/
theorem mulVec_transpose_upgradMatrixAggregator_nonneg {P r : ℕ}
    (J : Matrix (Fin P) (Fin r) ℝ) (c : Fin r) :
    0 ≤ (J.transpose.mulVec (WithLp.ofLp (upgradMatrixAggregator J))) c := by
  have hnn := inner_upgradDir_nonneg (fun j : Fin r ↦ WithLp.toLp 2 fun k ↦ J k j) c
  rw [← upgradMatrixAggregator_def, PiLp.inner_apply] at hnn
  rw [Matrix.mulVec_apply_eq_sum]
  convert hnn using 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Matrix.transpose_apply, RCLike.inner_apply, conj_trivial, mul_comm]

/-- Parameter update step `w - η • A J` of Jacobian descent with aggregator `A` and step size
`η : ℝ` on `EuclideanSpace ℝ (Fin P)`. -/
noncomputable def jacobianDescentUpdate {P r : ℕ}
    (A : Matrix (Fin P) (Fin r) ℝ → EuclideanSpace ℝ (Fin P)) (η : ℝ)
    (w : EuclideanSpace ℝ (Fin P)) (J : Matrix (Fin P) (Fin r) ℝ) : EuclideanSpace ℝ (Fin P) :=
  w - η • A J

/-- Definitional unfolding of `Multiobjective.jacobianDescentUpdate`. -/
theorem jacobianDescentUpdate_def {P r : ℕ}
    (A : Matrix (Fin P) (Fin r) ℝ → EuclideanSpace ℝ (Fin P)) (η : ℝ)
    (w : EuclideanSpace ℝ (Fin P)) (J : Matrix (Fin P) (Fin r) ℝ) :
    jacobianDescentUpdate A η w J = w - η • A J := rfl

/-- Coordinatewise evaluation formula for `Multiobjective.jacobianDescentUpdate`. -/
@[simp, grind =]
theorem jacobianDescentUpdate_apply {P r : ℕ}
    (A : Matrix (Fin P) (Fin r) ℝ → EuclideanSpace ℝ (Fin P)) (η : ℝ)
    (w : EuclideanSpace ℝ (Fin P)) (J : Matrix (Fin P) (Fin r) ℝ) (k : Fin P) :
    jacobianDescentUpdate A η w J k = w k - η * A J k := rfl

/-- At zero step size `η = 0`, `jacobianDescentUpdate` leaves the parameter vector `w` unchanged. -/
@[simp, grind =]
theorem jacobianDescentUpdate_zero_step {P r : ℕ}
    (A : Matrix (Fin P) (Fin r) ℝ → EuclideanSpace ℝ (Fin P))
    (w : EuclideanSpace ℝ (Fin P)) (J : Matrix (Fin P) (Fin r) ℝ) :
    jacobianDescentUpdate A 0 w J = w := by
  simp [jacobianDescentUpdate_def]

end MatrixJacobian

/-! ### First-order strict descent and `K`-smooth quadratic decrease -/

section SmoothAndFirstOrderDescent

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [Fintype ι]

private lemma eventually_upgrad_lt_of_hasGradientAt {f : E → ℝ} {g : ι → E} {w : E} {i₀ : ι}
    (hf : HasGradientAt f (g i₀) w) (hi₀ : upgradComponent g i₀ ≠ 0) :
    ∀ᶠ η : ℝ in 𝓝[>] (0 : ℝ), f (w - η • upgradDir g) < f w := by
  let A := upgradDir g
  have hpath : HasDerivAt (fun η : ℝ ↦ w - η • A) (-A) 0 := by
    have h0 : HasDerivAt ((fun _ : ℝ ↦ w) - fun η : ℝ ↦ η • A) (-A) 0 := by
      simpa only [one_smul, zero_sub] using (hasDerivAt_const (0 : ℝ) w).sub
        ((hasDerivAt_id' (0 : ℝ)).smul_const A)
    exact h0
  have hf0 : HasFDerivAt f (InnerProductSpace.toDual ℝ E (g i₀)) (w - (0 : ℝ) • A) := by
    simpa only [zero_smul, sub_zero] using hf.hasFDerivAt
  have hderiv : HasDerivAt (fun η : ℝ ↦ f (w - η • A)) (-⟪g i₀, A⟫) 0 := by
    have hcomp := hf0.comp_hasDerivAt 0 hpath
    simpa only [Function.comp_def, InnerProductSpace.toDual_apply_apply, inner_neg_right] using
      hcomp
  have hneg : -⟪g i₀, A⟫ < 0 :=
    neg_lt_zero.mpr (inner_upgradDir_pos_of_upgradComponent_ne_zero hi₀)
  have hmem : ∀ᶠ η : ℝ in 𝓝[>] (0 : ℝ),
      η⁻¹ • (f (w - η • A) - f (w - (0 : ℝ) • A)) < 0 := by
    simpa only [zero_add] using hderiv.tendsto_slope_zero_right.eventually (gt_mem_nhds hneg)
  filter_upwards [hmem, self_mem_nhdsWithin] with η hη hη_pos
  simp only [Set.mem_Ioi] at hη_pos
  simp only [zero_smul, sub_zero, smul_eq_mul] at hη
  have hmul := mul_lt_mul_of_pos_left hη hη_pos
  rw [← mul_assoc, mul_inv_cancel₀ hη_pos.ne', one_mul, mul_zero] at hmul
  linarith

/-- First-order strict UPGrad descent on objective `i₀`: if `HasGradientAt (L i) (g i) w` holds for
every `i : ι` and `upgradComponent g i₀ ≠ 0`, then there exists `η₀ > 0` such that
`L i₀ (w - η • upgradDir g) < L i₀ w` for all `η ∈ Set.Ioo 0 η₀`. -/
theorem exists_upgrad_strict_descent {L : ι → E → ℝ} {g : ι → E} {w : E} {i₀ : ι}
    (hgrad : ∀ i, HasGradientAt (L i) (g i) w) (hi₀ : upgradComponent g i₀ ≠ 0) :
    ∃ η₀ > 0, ∀ η ∈ Set.Ioo (0 : ℝ) η₀, L i₀ (w - η • upgradDir g) < L i₀ w :=
  (nhdsGT_basis (0 : ℝ)).eventually_iff.mp (eventually_upgrad_lt_of_hasGradientAt (hgrad i₀) hi₀)

/-- Simultaneous strong Pareto dominance along `-upgradDir g`: if `HasGradientAt (L i) (g i) w` and
`upgradComponent g i ≠ 0` hold for every `i : ι`, then there exists `η₀ > 0` such that
`StronglyDominates (fun i ↦ L i (w - η • upgradDir g)) (fun i ↦ L i w)` for all
`η ∈ Set.Ioo 0 η₀`. -/
theorem exists_upgrad_stronglyDominates {L : ι → E → ℝ} {g : ι → E} {w : E}
    (hgrad : ∀ i, HasGradientAt (L i) (g i) w) (hne : ∀ i, upgradComponent g i ≠ 0) :
    ∃ η₀ > 0, ∀ η ∈ Set.Ioo (0 : ℝ) η₀,
      StronglyDominates (fun i ↦ L i (w - η • upgradDir g)) (fun i ↦ L i w) := by
  have hev : ∀ᶠ η : ℝ in 𝓝[>] (0 : ℝ),
      ∀ i, L i (w - η • upgradDir g) < L i w :=
    Filter.eventually_all.mpr fun i ↦ eventually_upgrad_lt_of_hasGradientAt (hgrad i) (hne i)
  rcases (nhdsGT_basis (0 : ℝ)).eventually_iff.mp hev with ⟨η₀, hη₀, hIoo⟩
  exact ⟨η₀, hη₀, fun η hη ↦ stronglyDominates_iff.mpr (hIoo hη)⟩

/-- On `[Nonempty ι]`, when every `upgradComponent g i ≠ 0`, moving along `-η • upgradDir g` for
small `η > 0` achieves both `StronglyDominates` and strict product Pareto dominance `<`. -/
theorem exists_upgrad_stronglyDominates_and_lt [Nonempty ι] {L : ι → E → ℝ} {g : ι → E} {w : E}
    (hgrad : ∀ i, HasGradientAt (L i) (g i) w) (hne : ∀ i, upgradComponent g i ≠ 0) :
    ∃ η₀ > 0, ∀ η ∈ Set.Ioo (0 : ℝ) η₀,
      StronglyDominates (fun i ↦ L i (w - η • upgradDir g)) (fun i ↦ L i w) ∧
        (fun i ↦ L i (w - η • upgradDir g)) < (fun i ↦ L i w) := by
  rcases exists_upgrad_stronglyDominates hgrad hne with ⟨η₀, hη₀, hdom⟩
  exact ⟨η₀, hη₀, fun η hη ↦ ⟨hdom η hη, (hdom η hη).lt⟩⟩

/-- Exact inner-product quadratic upper bound along `w - η • upgradDir (fun j ↦ G j w)` under
`K`-smoothness (`TauCeti.HasLipschitzGrad K (L i) (G i)`). -/
theorem smooth_upgrad_step_le_sub_inner {K : ℝ} {L : ι → E → ℝ} {G : ι → E → E}
    (hK : ∀ i, TauCeti.HasLipschitzGrad K (L i) (G i)) (w : E) (η : ℝ) (i : ι) :
    L i (w - η • upgradDir (fun j ↦ G j w)) ≤
      L i w - η * ⟪G i w, upgradDir (fun j ↦ G j w)⟫ +
        K / 2 * η ^ 2 * ‖upgradDir (fun j ↦ G j w)‖ ^ 2 := by
  let A := upgradDir (fun j ↦ G j w)
  have hdesc := (hK i).apply_le_add_inner_add_div_norm_sq w (w - η • A)
  have hsub : (w - η • A) - w = -(η • A) := sub_sub_cancel_left w (η • A)
  rw [hsub, inner_neg_right, inner_smul_right, norm_neg, norm_smul, Real.norm_eq_abs, mul_pow,
    sq_abs] at hdesc
  linarith

/-- Componentwise norm-squared quadratic upper bound along `w - η • upgradDir (fun j ↦ G j w)` for
`K`-smooth objectives and any nonnegative step size `0 ≤ η`. -/
theorem smooth_upgrad_step_le {K : ℝ} {L : ι → E → ℝ} {G : ι → E → E}
    (hK : ∀ i, TauCeti.HasLipschitzGrad K (L i) (G i)) (w : E) {η : ℝ} (hη : 0 ≤ η) (i : ι) :
    L i (w - η • upgradDir (fun j ↦ G j w)) ≤
      L i w - η * ‖upgradComponent (fun j ↦ G j w) i‖ ^ 2 +
        K / 2 * η ^ 2 * ‖upgradDir (fun j ↦ G j w)‖ ^ 2 := by
  have h1 := smooth_upgrad_step_le_sub_inner hK w η i
  have h2 := mul_le_mul_of_nonneg_left
    (norm_upgradComponent_sq_le_inner_upgradDir (fun j ↦ G j w) i) hη
  linarith

/-- Explicit strict-descent step-size interval `(0, 2 * ‖u_i‖ ^ 2 / (K * ‖A‖ ^ 2))` for `K`-smooth
objectives with `0 < K` whenever `upgradComponent (fun j ↦ G j w) i ≠ 0`. -/
theorem smooth_upgrad_step_lt_of_mem_Ioo {K : ℝ} {L : ι → E → ℝ} {G : ι → E → E}
    (hK : ∀ j, TauCeti.HasLipschitzGrad K (L j) (G j)) (hK_pos : 0 < K) (w : E) {i : ι}
    (hi : upgradComponent (fun j ↦ G j w) i ≠ 0) {η : ℝ}
    (hη : η ∈ Set.Ioo (0 : ℝ)
      (2 * ‖upgradComponent (fun j ↦ G j w) i‖ ^ 2 /
        (K * ‖upgradDir (fun j ↦ G j w)‖ ^ 2))) :
    L i (w - η • upgradDir (fun j ↦ G j w)) < L i w := by
  let g : ι → E := fun j ↦ G j w
  let u := upgradComponent g i
  let A := upgradDir g
  have hA_ne : A ≠ 0 := fun h0 ↦ hi ((upgradDir_eq_zero_iff g).mp h0 i)
  have hden_pos : 0 < K * ‖A‖ ^ 2 := mul_pos hK_pos (sq_pos_of_pos (norm_pos_iff.mpr hA_ne))
  have hstep := smooth_upgrad_step_le hK w hη.1.le i
  have hlt_mul : η * (K * ‖A‖ ^ 2) < 2 * ‖u‖ ^ 2 := (lt_div_iff₀ hden_pos).mp hη.2
  have hquad_neg : -η * ‖u‖ ^ 2 + K / 2 * η ^ 2 * ‖A‖ ^ 2 < 0 := by
    have hrew : -η * ‖u‖ ^ 2 + K / 2 * η ^ 2 * ‖A‖ ^ 2 =
        (η / 2) * (η * (K * ‖A‖ ^ 2) - 2 * ‖u‖ ^ 2) := by ring
    rw [hrew]
    exact mul_neg_of_pos_of_neg (half_pos hη.1) (sub_neg.mpr hlt_mul)
  linarith

/-- Optimal-step quadratic decrease for `K`-smooth objectives (`0 < K`): at step size
`η* = ‖u_i‖ ^ 2 / (K * ‖A‖ ^ 2)`, objective `L i` decreases by at least
`‖u_i‖ ^ 4 / (2 * K * ‖A‖ ^ 2)`. -/
theorem smooth_upgrad_optimal_step_le {K : ℝ} {L : ι → E → ℝ} {G : ι → E → E}
    (hK : ∀ j, TauCeti.HasLipschitzGrad K (L j) (G j)) (hK_pos : 0 < K) (w : E) (i : ι) :
    let g := fun j ↦ G j w
    let u := upgradComponent g i
    let A := upgradDir g
    let ηStar := ‖u‖ ^ 2 / (K * ‖A‖ ^ 2)
    L i (w - ηStar • A) ≤ L i w - ‖u‖ ^ 4 / (2 * K * ‖A‖ ^ 2) := by
  intro g u A ηStar
  by_cases hA : A = 0
  · have hu : u = 0 := (upgradDir_eq_zero_iff g).mp hA i
    have hη0 : ηStar = 0 := by simp [ηStar, hu]
    simp [hη0, hu]
  · have hA_sq : 0 < ‖A‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hA)
    have hη_nonneg : 0 ≤ ηStar := div_nonneg (sq_nonneg _) (mul_pos hK_pos hA_sq).le
    have hstep := smooth_upgrad_step_le hK w hη_nonneg i
    have halg : L i w - ηStar * ‖u‖ ^ 2 + K / 2 * ηStar ^ 2 * ‖A‖ ^ 2 =
        L i w - ‖u‖ ^ 4 / (2 * K * ‖A‖ ^ 2) := by
      dsimp only [ηStar]
      field_simp [hK_pos.ne', hA_sq.ne']
      ring
    exact hstep.trans_eq halg

end SmoothAndFirstOrderDescent

/-! ### Concrete separation and benchmark witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

private lemma inner_fin2 (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial, mul_comm]

/-- **MGDA-vs-UPGrad zero-gradient stall separation** on `EuclideanSpace ℝ (Fin 2)`:
for `g 0 = EuclideanSpace.single 0 1` and `g 1 = 0`, MGDA stalls with `steepestDescentDir g = 0`
(since `0 ∈ convexHull ℝ (Set.range g)`), whereas `upgradDir g = EuclideanSpace.single 0 1 ≠ 0`
achieves strict descent `⟪g 0, -upgradDir g⟫ = -1 < 0` while preserving
`⟪g 1, -upgradDir g⟫ = 0`. -/
theorem exists_steepestDescentDir_eq_zero_and_upgradDir_ne_zero :
    let g : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![EuclideanSpace.single 0 1, 0]
    steepestDescentDir g = 0 ∧
      upgradDir g = EuclideanSpace.single 0 1 ∧
      upgradDir g ≠ 0 ∧
      ⟪g 0, -upgradDir g⟫ = -1 ∧
      ⟪g 1, -upgradDir g⟫ = 0 := by
  intro g
  have hmgda : steepestDescentDir g = 0 := by
    rw [steepestDescentDir_eq_zero_iff_simplex]
    refine ⟨![0, 1], fun i ↦ by fin_cases i <;> norm_num, ?_, ?_⟩
    · rw [Fin.sum_univ_two]; norm_num
    · rw [Fin.sum_univ_two]
      simp [g]
  have hpair : ∀ j i : Fin 2, 0 ≤ ⟪g j, g i⟫ := by
    intro j i
    fin_cases j <;> fin_cases i
    · rw [inner_fin2]; simp [g]
    · simp [g]
    · simp [g]
    · simp [g]
  have hupgrad : upgradDir g = EuclideanSpace.single 0 1 := by
    rw [upgradDir_eq_sum_of_pairwise_nonneg hpair, Fin.sum_univ_two]
    simp [g]
  have hne : upgradDir g ≠ 0 := by
    intro h0
    have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) (hupgrad.symm.trans h0)
    simp at hcoord
  have hin0 : ⟪g 0, -upgradDir g⟫ = -1 := by
    rw [hupgrad, inner_neg_right, inner_fin2]
    simp [g]
  have hin1 : ⟪g 1, -upgradDir g⟫ = 0 := by
    simp [g]
  exact ⟨hmgda, hupgrad, hne, hin0, hin1⟩

/-- **Conflicting obtuse-angle projection witness** on `EuclideanSpace ℝ (Fin 2)`:
for `g 0 = (1, 0)` and `g 1 = (-1, 2)`, the gradients conflict (`⟪g 0, g 1⟫ = -1 < 0`, so neither
lies in `nonconflictingCone g`), `upgradComponent g 0 = (4 / 5, 2 / 5)`,
`upgradComponent g 1 = (0, 2)`, and `upgradDir g = (4 / 5, 12 / 5)` achieves simultaneous strict
first-order descent on both conflicting objectives. -/
theorem upgradDir_conflicting_fin2_witness :
    let g : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      ![WithLp.toLp 2 ![(1 : ℝ), 0], WithLp.toLp 2 ![(-1 : ℝ), 2]]
    ⟪g 0, g 1⟫ = -1 ∧
      g 0 ∉ nonconflictingCone g ∧
      g 1 ∉ nonconflictingCone g ∧
      upgradComponent g 0 = WithLp.toLp 2 ![(4 / 5 : ℝ), 2 / 5] ∧
      upgradComponent g 1 = WithLp.toLp 2 ![(0 : ℝ), 2] ∧
      upgradDir g = WithLp.toLp 2 ![(4 / 5 : ℝ), 12 / 5] ∧
      ⟪g 0, -upgradDir g⟫ = -4 / 5 ∧
      ⟪g 1, -upgradDir g⟫ = -4 := by
  intro g
  have hconflict : ⟪g 0, g 1⟫ = -1 := by
    rw [inner_fin2]; simp [g]
  have hg0_not : g 0 ∉ nonconflictingCone g := by
    intro hmem
    have h1 := hmem 1
    rw [real_inner_comm, hconflict] at h1
    linarith
  have hg1_not : g 1 ∉ nonconflictingCone g := by
    intro hmem
    have h0 := hmem 0
    rw [hconflict] at h0
    linarith
  let p0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(4 / 5 : ℝ), 2 / 5]
  let p1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(0 : ℝ), 2]
  have hu0 : upgradComponent g 0 = p0 := by
    symm
    rw [upgradComponent_def, GameTheory.eq_hilbertProjection_iff]
    refine ⟨fun i ↦ ?_, fun y hy ↦ ?_⟩
    · rw [inner_fin2]
      fin_cases i <;> simp [g, p0] <;> norm_num
    · have hy1 : 0 ≤ -y 0 + 2 * y 1 := by
        have h := hy 1
        rw [inner_fin2] at h
        simpa [g] using h
      rw [inner_fin2]
      simp [g, p0]
      linarith
  have hu1 : upgradComponent g 1 = p1 := by
    symm
    rw [upgradComponent_def, GameTheory.eq_hilbertProjection_iff]
    refine ⟨fun i ↦ ?_, fun y hy ↦ ?_⟩
    · rw [inner_fin2]
      fin_cases i <;> simp [g, p1]
    · have hy0 : 0 ≤ y 0 := by
        have h := hy 0
        rw [inner_fin2] at h
        simpa [g] using h
      rw [inner_fin2]
      simp [g, p1]
      linarith
  have hdir : upgradDir g = WithLp.toLp 2 ![(4 / 5 : ℝ), 12 / 5] := by
    rw [upgradDir_def, Fin.sum_univ_two, hu0, hu1]
    ext k
    fin_cases k
    · simp [p0, p1]
    · simp [p0, p1]
      norm_num
  have hin0 : ⟪g 0, -upgradDir g⟫ = -4 / 5 := by
    rw [hdir, inner_neg_right, inner_fin2]
    simp [g]
    norm_num
  have hin1 : ⟪g 1, -upgradDir g⟫ = -4 := by
    rw [hdir, inner_neg_right, inner_fin2]
    simp [g]
    norm_num
  exact ⟨hconflict, hg0_not, hg1_not, hu0, hu1, hdir, hin0, hin1⟩

/-- **Antipodal opposing-gradients equilibrium witness** on `EuclideanSpace ℝ (Fin 2)`:
for `g 0 = (1, 0)` and `g 1 = (-1, 0)`, the UPGrad aggregated direction vanishes
(`upgradDir g = 0`). -/
theorem upgradDir_opposing_eq_zero_fin2 :
    let g : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      ![WithLp.toLp 2 ![(1 : ℝ), 0], WithLp.toLp 2 ![(-1 : ℝ), 0]]
    upgradDir g = 0 := by
  intro g
  rw [upgradDir_eq_zero_iff_forall_inner_eq_zero]
  intro v hv i
  have hv0 : 0 ≤ v 0 := by
    have h := hv 0
    rw [inner_fin2] at h
    simpa [g] using h
  have hv1 : 0 ≤ -v 0 := by
    have h := hv 1
    rw [inner_fin2] at h
    simpa [g] using h
  have hv_zero : v 0 = 0 := by linarith
  rw [inner_fin2]
  fin_cases i <;> simp [g, hv_zero]

end Witnesses

end Multiobjective
