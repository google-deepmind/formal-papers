module

public import PaperLib.Optimization.GameTheory.ReplicatorMutator.Defs
public import PaperLib.Optimization.GameTheory.VariationalInequality
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Dynamics.Flow.OfLipschitz

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Convex.SchauderFixedPoint

/-!
# Replicator–Mutator Dynamics: Euclidean Projection, Global Flow, Invariance, and Equilibria

This module constructs the global continuous-time flow of the replicator–mutator vector field on
the joint probability simplex `JointSimplex A`, proves forward positive invariance and strict
interior repulsion, and establishes equilibrium existence via Schauder's fixed-point theorem:

- **Euclidean nearest-point projection onto `JointSimplex A`**: `GameTheory.toEuclideanJoint`
  and `GameTheory.jointSimplexProj`, characterized by the variational projection inequality
  `⟪u - v, w - v⟫_ℝ ≤ 0`, idempotence on `JointSimplex A`, Euclidean nonexpansiveness, and
  explicit global Lipschitz continuity in the ambient sup norm.
- **Lipschitz extension and global flow**: `GameTheory.lipschitzOnWith_rmdField` establishing a
  global Lipschitz constant for `rmdField M c f` on `JointSimplex A` from a Lipschitz bound on
  `f`, the globally Lipschitz projected extension `GameTheory.rmdExt`, and the global flow
  `GameTheory.rmdFlow` constructed via `TauCeti.flowOfLipschitz` with semigroup laws,
  continuity, integral curves, and uniqueness inside `JointSimplex A`.
- **Positive invariance and interior repulsion**: `GameTheory.rmdFlow_mem_jointSimplex` (proving
  that trajectories starting in `JointSimplex A` remain in `JointSimplex A` for all $t \ge 0$ via
  Euler step invariance and Euclidean projection subdivision),
  `GameTheory.rmdFlow_mem_jointSimplexInterior` (showing that under $M_i > 0$ and
  $c \in \mathrm{JointSimplexInterior}\,A$, every trajectory starting anywhere in
  `JointSimplex A` enters `JointSimplexInterior A` immediately for all $t > 0$), and
  `GameTheory.rmdFlow_mem_jointSimplexInterior_of_mem_interior` (interior persistence for all
  $t \ge 0$ whenever $M_i \ge 0$ and $c \in \mathrm{JointSimplex}\,A$).
- **Equilibrium existence**: `GameTheory.exists_isRMDEquilibrium` (every continuous fitness field
  on `JointSimplex A` with $M_i \ge 0$ and $c \in \mathrm{JointSimplex}\,A$ admits a
  replicator–mutator equilibrium, proved via `TauCeti.schauderFixedPoint_closedConvex_continuousOn`
  on small Euler steps)
  and its specialization `GameTheory.exists_isRMDEquilibrium_expectedPayoffFitness`.

## Main declarations

- `GameTheory.toEuclideanJoint`, `GameTheory.jointSimplexProj`, `GameTheory.projLipConst`:
  Euclidean isomorphism and nearest-point projection onto `JointSimplex A`.
- `GameTheory.lipschitzOnWith_rmdField`, `GameTheory.rmdExt`, `GameTheory.rmdFlow`:
  Lipschitz regularity on `JointSimplex A`, projected vector-field extension, and global
  replicator–mutator flow.
- `GameTheory.rmdFlow_mem_jointSimplex`, `GameTheory.eq_rmdFlow_of_mem_jointSimplex`,
  `GameTheory.rmdFlow_mem_jointSimplexInterior`,
  `GameTheory.rmdFlow_mem_jointSimplexInterior_of_mem_interior`: positive invariance, ODE
  uniqueness on the simplex, and interior repulsion.
- `GameTheory.exists_isRMDEquilibrium`, `GameTheory.exists_isRMDEquilibrium_expectedPayoffFitness`:
  equilibrium existence via Kakutani's fixed-point theorem.

## References

* Johann Bauer, Sheldon West, Eduardo Alonso, Mark Broom, *Mutation-Bias Learning in Games*,
  arXiv:2405.18190 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter InnerProductSpace Metric Set Topology
open scoped NNReal

namespace GameTheory

/-! ### 1. Euclidean nearest-point projection onto `JointSimplex A` -/

section EuclideanProjection

/-- Continuous linear equivalence identifying the sup-norm product space
$\prod_{i \in \iota} \mathbb{R}^{A_i}$ with `EuclideanSpace ℝ (Σ i, A i)`. -/
noncomputable def toEuclideanJoint {ι : Type*} {A : ι → Type*} :
    (∀ i, A i → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Σ i, A i) where
  toFun x := WithLp.toLp 2 (fun p : Σ i, A i ↦ x p.1 p.2)
  invFun y i h := y ⟨i, h⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv y := by
    ext ⟨i, h⟩
    rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by
    refine continuous_pi fun i ↦ continuous_pi fun h ↦ ?_
    exact PiLp.continuous_apply 2 (fun _ : Σ j, A j ↦ ℝ) ⟨i, h⟩

/-- Coordinate evaluation of `toEuclideanJoint`. -/
@[simp, grind =]
theorem toEuclideanJoint_apply {ι : Type*} {A : ι → Type*}
    (x : ∀ i, A i → ℝ) (p : Σ i, A i) :
    toEuclideanJoint x p = x p.1 p.2 :=
  rfl

/-- Coordinate evaluation of `toEuclideanJoint.symm`. -/
@[simp, grind =]
theorem toEuclideanJoint_symm_apply {ι : Type*} {A : ι → Type*}
    (y : EuclideanSpace ℝ (Σ i, A i)) (i : ι) (h : A i) :
    toEuclideanJoint.symm y i h = y ⟨i, h⟩ :=
  rfl

/-- Sup-norm bound by the Euclidean norm: `‖x‖ ≤ ‖toEuclideanJoint x‖`. -/
theorem norm_le_norm_toEuclideanJoint {ι : Type*} [Fintype ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] (x : ∀ i, A i → ℝ) :
    ‖x‖ ≤ ‖toEuclideanJoint x‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro i
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro h
  have hsq : ‖x i h‖ ^ 2 ≤ ‖toEuclideanJoint x‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simpa only [Real.norm_eq_abs, sq_abs, toEuclideanJoint_apply] using
      Finset.single_le_sum (fun p _ ↦ sq_nonneg (toEuclideanJoint x p))
        (Finset.mem_univ (⟨i, h⟩ : Σ j, A j))
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Euclidean norm bound by the sup norm: `‖toEuclideanJoint x‖ ≤ √(card (Σ i, A i)) * ‖x‖`. -/
theorem norm_toEuclideanJoint_le {ι : Type*} [Fintype ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] (x : ∀ i, A i → ℝ) :
    ‖toEuclideanJoint x‖ ≤ √(Fintype.card (Σ i, A i) : ℝ) * ‖x‖ := by
  have hsq : ‖toEuclideanJoint x‖ ^ 2 ≤
      (√(Fintype.card (Σ i, A i) : ℝ) * ‖x‖) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    calc
      ∑ p : Σ i, A i, (toEuclideanJoint x p) ^ 2
        ≤ ∑ _p : Σ i, A i, ‖x‖ ^ 2 := by
          refine Finset.sum_le_sum fun p _ ↦ ?_
          have h1 : |x p.1 p.2| ≤ ‖x p.1‖ := by
            simpa only [Real.norm_eq_abs] using norm_le_pi_norm (x p.1) p.2
          have h2 : |x p.1 p.2| ≤ ‖x‖ := h1.trans (norm_le_pi_norm x p.1)
          rw [toEuclideanJoint_apply, ← sq_abs]
          exact sq_le_sq' (by linarith [abs_nonneg (x p.1 p.2)]) h2
      _ = (Fintype.card (Σ i, A i) : ℝ) * ‖x‖ ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

/-- Nearest-point Euclidean projection onto `JointSimplex A` in
$\prod_{i \in \iota} \mathbb{R}^{A_i}$, defined via `GameTheory.hilbertProjection`. -/
noncomputable def jointSimplexProj {ι : Type*} [Fintype ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] (x : ∀ i, A i → ℝ) : ∀ i, A i → ℝ :=
  toEuclideanJoint.symm
    (hilbertProjection ((toEuclideanJoint (ι := ι) (A := A)) '' JointSimplex A)
      ((nonempty_jointSimplex A).image _)
      (((isCompact_jointSimplex A).image toEuclideanJoint.continuous).isClosed.isComplete)
      ((convex_jointSimplex A).linear_image toEuclideanJoint.toLinearMap)
      (toEuclideanJoint x))

/-- Every projected point `jointSimplexProj x` belongs to `JointSimplex A`. -/
theorem jointSimplexProj_mem {ι : Type*} [Fintype ι] {A : ι → Type*} [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] (x : ∀ i, A i → ℝ) :
    jointSimplexProj x ∈ JointSimplex A := by
  rcases hilbertProjection_mem ((toEuclideanJoint (ι := ι) (A := A)) '' JointSimplex A)
      ((nonempty_jointSimplex A).image _)
      (((isCompact_jointSimplex A).image toEuclideanJoint.continuous).isClosed.isComplete)
      ((convex_jointSimplex A).linear_image toEuclideanJoint.toLinearMap)
      (toEuclideanJoint x) with ⟨p, hp, heq⟩
  simpa only [jointSimplexProj, ← heq, ContinuousLinearEquiv.symm_apply_apply] using hp

/-- Variational characterization of `jointSimplexProj x`: for every `y ∈ JointSimplex A`,
`⟪toEuclideanJoint x - toEuclideanJoint (jointSimplexProj x),
  toEuclideanJoint y - toEuclideanJoint (jointSimplexProj x)⟫_ℝ ≤ 0`. -/
theorem inner_sub_jointSimplexProj_le_zero {ι : Type*} [Fintype ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] (x : ∀ i, A i → ℝ)
    {y : ∀ i, A i → ℝ} (hy : y ∈ JointSimplex A) :
    ⟪toEuclideanJoint x - toEuclideanJoint (jointSimplexProj x),
        toEuclideanJoint y - toEuclideanJoint (jointSimplexProj x)⟫_ℝ ≤ 0 := by
  simpa only [jointSimplexProj, ContinuousLinearEquiv.apply_symm_apply] using
    inner_hilbertProjection_le_zero ((nonempty_jointSimplex A).image _)
      (((isCompact_jointSimplex A).image toEuclideanJoint.continuous).isClosed.isComplete)
      ((convex_jointSimplex A).linear_image toEuclideanJoint.toLinearMap) (toEuclideanJoint x)
      ⟨y, hy, rfl⟩

/-- Euclidean distance minimality of `jointSimplexProj x` among all points of `JointSimplex A`. -/
theorem norm_toEuclideanJoint_sub_proj_le {ι : Type*} [Fintype ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] (x : ∀ i, A i → ℝ)
    {y : ∀ i, A i → ℝ} (hy : y ∈ JointSimplex A) :
    ‖toEuclideanJoint x - toEuclideanJoint (jointSimplexProj x)‖ ≤
      ‖toEuclideanJoint x - toEuclideanJoint y‖ := by
  have hinner := inner_sub_jointSimplexProj_le_zero x hy
  have hsq : ‖toEuclideanJoint x - toEuclideanJoint (jointSimplexProj x)‖ ^ 2 ≤
      ‖toEuclideanJoint x - toEuclideanJoint y‖ ^ 2 := by
    have hsplit : toEuclideanJoint x - toEuclideanJoint y =
        (toEuclideanJoint x - toEuclideanJoint (jointSimplexProj x)) -
          (toEuclideanJoint y - toEuclideanJoint (jointSimplexProj x)) := by abel
    rw [hsplit, norm_sub_sq_real (toEuclideanJoint x - toEuclideanJoint (jointSimplexProj x))]
    nlinarith [sq_nonneg ‖toEuclideanJoint y - toEuclideanJoint (jointSimplexProj x)‖]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- `jointSimplexProj` fixes every point of `JointSimplex A`. -/
@[simp]
theorem jointSimplexProj_eq_self {ι : Type*} [Fintype ι] {A : ι → Type*} [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] {x : ∀ i, A i → ℝ} (hx : x ∈ JointSimplex A) :
    jointSimplexProj x = x := by
  simp only [jointSimplexProj,
    hilbertProjection_eq_self ((nonempty_jointSimplex A).image _)
      (((isCompact_jointSimplex A).image toEuclideanJoint.continuous).isClosed.isComplete)
      ((convex_jointSimplex A).linear_image toEuclideanJoint.toLinearMap) ⟨x, hx, rfl⟩,
    ContinuousLinearEquiv.symm_apply_apply]

/-- Nonexpansiveness of `jointSimplexProj` in the Euclidean norm. -/
theorem norm_toEuclideanJoint_proj_sub_le {ι : Type*} [Fintype ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] (x y : ∀ i, A i → ℝ) :
    ‖toEuclideanJoint (jointSimplexProj x) - toEuclideanJoint (jointSimplexProj y)‖ ≤
      ‖toEuclideanJoint x - toEuclideanJoint y‖ := by
  have hlip := (lipschitzWith_one_hilbertProjection
    ((toEuclideanJoint (ι := ι) (A := A)) '' JointSimplex A)
    ((nonempty_jointSimplex A).image _)
    (((isCompact_jointSimplex A).image toEuclideanJoint.continuous).isClosed.isComplete)
    ((convex_jointSimplex A).linear_image toEuclideanJoint.toLinearMap)).dist_le_mul
      (toEuclideanJoint x) (toEuclideanJoint y)
  simpa only [jointSimplexProj, ContinuousLinearEquiv.apply_symm_apply, dist_eq_norm,
    NNReal.coe_one, one_mul] using hlip

/-- Explicit sup-norm Lipschitz constant `√(card (Σ i, A i))` for `jointSimplexProj`. -/
noncomputable def projLipConst (ι : Type*) [Fintype ι] (A : ι → Type*) [∀ i, Fintype (A i)] :
    ℝ≥0 :=
  Real.toNNReal √(Fintype.card (Σ i, A i) : ℝ)

/-- Global Lipschitz continuity of `jointSimplexProj` in the sup norm on
$\prod_{i \in \iota} \mathbb{R}^{A_i}$. -/
theorem lipschitzWith_jointSimplexProj {ι : Type*} [Fintype ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] :
    LipschitzWith (projLipConst ι A) (jointSimplexProj (ι := ι) (A := A)) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, projLipConst, Real.coe_toNNReal _ (Real.sqrt_nonneg _)]
  calc
    ‖jointSimplexProj x - jointSimplexProj y‖
      ≤ ‖toEuclideanJoint (jointSimplexProj x - jointSimplexProj y)‖ :=
        norm_le_norm_toEuclideanJoint _
    _ = ‖toEuclideanJoint (jointSimplexProj x) - toEuclideanJoint (jointSimplexProj y)‖ := by
        rw [map_sub]
    _ ≤ ‖toEuclideanJoint x - toEuclideanJoint y‖ := norm_toEuclideanJoint_proj_sub_le x y
    _ = ‖toEuclideanJoint (x - y)‖ := by rw [map_sub]
    _ ≤ √(Fintype.card (Σ i, A i) : ℝ) * ‖x - y‖ := norm_toEuclideanJoint_le (x - y)

/-- Projected global extension of `rmdField M c f` to $\prod_{i \in \iota} \mathbb{R}^{A_i}$
given by precomposing with `jointSimplexProj`. -/
noncomputable def rmdExt {ι : Type*} [Fintype ι] {A : ι → Type*} [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] (M : ι → ℝ) (c : ∀ i, A i → ℝ)
    (f : (∀ i, A i → ℝ) → ∀ i, A i → ℝ) (x : ∀ i, A i → ℝ) : ∀ i, A i → ℝ :=
  rmdField M c f (jointSimplexProj x)

/-- Definitional equality for `rmdExt`. -/
theorem rmdExt_def {ι : Type*} [Fintype ι] {A : ι → Type*} [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] (M : ι → ℝ) (c : ∀ i, A i → ℝ)
    (f : (∀ i, A i → ℝ) → ∀ i, A i → ℝ) (x : ∀ i, A i → ℝ) :
    rmdExt M c f x = rmdField M c f (jointSimplexProj x) :=
  rfl

/-- Pointwise evaluation formula for `rmdExt`. -/
@[simp, grind =]
theorem rmdExt_apply {ι : Type*} [Fintype ι] {A : ι → Type*} [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] {M : ι → ℝ} {c : ∀ i, A i → ℝ}
    {f : (∀ i, A i → ℝ) → ∀ i, A i → ℝ} {x : ∀ i, A i → ℝ} :
    rmdExt M c f x = rmdField M c f (jointSimplexProj x) :=
  rfl

/-- `rmdExt M c f` coincides with `rmdField M c f` everywhere on `JointSimplex A`. -/
theorem rmdExt_eq_of_mem {ι : Type*} [Fintype ι] {A : ι → Type*} [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] (M : ι → ℝ) (c : ∀ i, A i → ℝ)
    (f : (∀ i, A i → ℝ) → ∀ i, A i → ℝ) {x : ∀ i, A i → ℝ} (hx : x ∈ JointSimplex A) :
    rmdExt M c f x = rmdField M c f x := by
  rw [rmdExt_apply, jointSimplexProj_eq_self hx]

end EuclideanProjection

/-! ### 2. Lipschitz regularity and global replicator–mutator flow -/

section RMDFlow

/-- Any map `f` that is Lipschitz on `JointSimplex A` is uniformly bounded on `JointSimplex A`. -/
theorem bounded_of_lipschitzOnWith_jointSimplex {ι : Type*} [Fintype ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] {f : (∀ i, A i → ℝ) → ∀ i, A i → ℝ}
    {L : ℝ≥0} (hf : LipschitzOnWith L f (JointSimplex A)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ JointSimplex A, ‖f x‖ ≤ B := by
  let x₀ := uniformJointSimplex A
  have hx₀ : x₀ ∈ JointSimplex A := uniformJointSimplex_mem_jointSimplex A
  refine ⟨‖f x₀‖ + L, by positivity, fun x hx ↦ ?_⟩
  have hdist := hf.dist_le_mul x hx x₀ hx₀
  rw [dist_eq_norm, dist_eq_norm] at hdist
  have hsub : ‖x - x₀‖ ≤ 1 := norm_sub_le_one_of_mem_jointSimplex hx hx₀
  have htri : ‖f x‖ ≤ ‖f x - f x₀‖ + ‖f x₀‖ := by
    simpa only [sub_add_cancel] using norm_add_le (f x - f x₀) (f x₀)
  calc
    ‖f x‖ ≤ ‖f x - f x₀‖ + ‖f x₀‖ := htri
    _ ≤ (L : ℝ) * ‖x - x₀‖ + ‖f x₀‖ := by linarith
    _ ≤ (L : ℝ) * 1 + ‖f x₀‖ := by gcongr
    _ = ‖f x₀‖ + L := by ring

/-- If `f` is `L`-Lipschitz on `JointSimplex A`, then `rmdField M c f` is globally Lipschitz on
`JointSimplex A`. -/
theorem lipschitzOnWith_rmdField {ι : Type*} [Fintype ι] {A : ι → Type*} [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] (M : ι → ℝ) (c : ∀ i, A i → ℝ)
    {f : (∀ i, A i → ℝ) → ∀ i, A i → ℝ} {L : ℝ≥0}
    (hf : LipschitzOnWith L f (JointSimplex A)) :
    ∃ K : ℝ≥0, LipschitzOnWith K (rmdField M c f) (JointSimplex A) := by
  obtain ⟨B, hB0, hfB⟩ := bounded_of_lipschitzOnWith_jointSimplex hf
  let M_sum : ℝ := ∑ i : ι, |M i|
  let N_max : ℝ := ∑ i : ι, (Fintype.card (A i) : ℝ)
  let K₀ : ℝ := (N_max + 2) * B + 2 * L + M_sum
  have hK₀ : 0 ≤ K₀ := by positivity
  let K : ℝ≥0 := ⟨K₀, hK₀⟩
  refine ⟨K, LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm]
  have hKcoe : (K : ℝ) = K₀ := rfl
  rw [hKcoe]
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg hK₀ (norm_nonneg (x - y)))]
  intro i
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg hK₀ (norm_nonneg (x - y)))]
  intro h
  rw [Pi.sub_apply, Pi.sub_apply, Real.norm_eq_abs, rmdField_apply, rmdField_apply]
  have hcoord (j : ι) (k : A j) : |x j k - y j k| ≤ ‖x - y‖ := by
    have h1 : |x j k - y j k| ≤ ‖(x - y) j‖ := by
      simpa only [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm ((x - y) j) k
    exact h1.trans (norm_le_pi_norm (x - y) j)
  have hf_bound (z : ∀ j, A j → ℝ) (hz : z ∈ JointSimplex A) (j : ι) (k : A j) :
      |f z j k| ≤ B := by
    have h1 : |f z j k| ≤ ‖f z j‖ := by
      simpa only [Real.norm_eq_abs] using norm_le_pi_norm (f z j) k
    exact (h1.trans (norm_le_pi_norm (f z) j)).trans (hfB z hz)
  have hf_diff (k : A i) : |f x i k - f y i k| ≤ (L : ℝ) * ‖x - y‖ := by
    have h1 : |f x i k - f y i k| ≤ ‖(f x - f y) i‖ := by
      simpa only [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm ((f x - f y) i) k
    have h2 : ‖f x - f y‖ ≤ (L : ℝ) * ‖x - y‖ := by
      simpa only [dist_eq_norm] using hf.dist_le_mul x hx y hy
    exact (h1.trans (norm_le_pi_norm (f x - f y) i)).trans h2
  let avg_x : ℝ := ∑ k, x i k * f x i k
  let avg_y : ℝ := ∑ k, y i k * f y i k
  have havg_x_abs : |avg_x| ≤ B := by
    calc
      |avg_x| ≤ ∑ k, |x i k * f x i k| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ k, x i k * |f x i k| := Finset.sum_congr rfl fun k _ ↦ by
          rw [abs_mul, abs_of_nonneg (JointSimplex.nonneg hx i k)]
      _ ≤ ∑ k, x i k * B := Finset.sum_le_sum fun k _ ↦
          mul_le_mul_of_nonneg_left (hf_bound x hx i k) (JointSimplex.nonneg hx i k)
      _ = B := by rw [← Finset.sum_mul, JointSimplex.sum_eq_one hx i, one_mul]
  have havg_diff : |avg_x - avg_y| ≤ ((Fintype.card (A i) : ℝ) * B + L) * ‖x - y‖ := by
    have hsplit : avg_x - avg_y =
        ∑ k, (x i k - y i k) * f x i k + ∑ k, y i k * (f x i k - f y i k) := by
      simp only [avg_x, avg_y, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    rw [hsplit]
    have h1 : |∑ k, (x i k - y i k) * f x i k| ≤ (Fintype.card (A i) : ℝ) * B * ‖x - y‖ := by
      calc
        |∑ k, (x i k - y i k) * f x i k| ≤ ∑ k, |(x i k - y i k) * f x i k| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k : A i, ‖x - y‖ * B := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            rw [abs_mul]
            exact mul_le_mul (hcoord i k) (hf_bound x hx i k) (abs_nonneg _) (norm_nonneg _)
        _ = (Fintype.card (A i) : ℝ) * B * ‖x - y‖ := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            ring
    have h2 : |∑ k, y i k * (f x i k - f y i k)| ≤ (L : ℝ) * ‖x - y‖ := by
      calc
        |∑ k, y i k * (f x i k - f y i k)| ≤ ∑ k, |y i k * (f x i k - f y i k)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ k, y i k * |f x i k - f y i k| := Finset.sum_congr rfl fun k _ ↦ by
            rw [abs_mul, abs_of_nonneg (JointSimplex.nonneg hy i k)]
        _ ≤ ∑ k, y i k * ((L : ℝ) * ‖x - y‖) := by
            refine Finset.sum_le_sum fun k _ ↦
              mul_le_mul_of_nonneg_left (hf_diff k) (JointSimplex.nonneg hy i k)
        _ = (L : ℝ) * ‖x - y‖ := by
            rw [← Finset.sum_mul, JointSimplex.sum_eq_one hy i, one_mul]
    calc
      |∑ k, (x i k - y i k) * f x i k + ∑ k, y i k * (f x i k - f y i k)|
        ≤ |∑ k, (x i k - y i k) * f x i k| + |∑ k, y i k * (f x i k - f y i k)| :=
          abs_add_le _ _
      _ ≤ (Fintype.card (A i) : ℝ) * B * ‖x - y‖ + (L : ℝ) * ‖x - y‖ := add_le_add h1 h2
      _ = ((Fintype.card (A i) : ℝ) * B + L) * ‖x - y‖ := by ring
  have hrep_split :
      x i h * (f x i h - avg_x) + M i * (c i h - x i h) -
          (y i h * (f y i h - avg_y) + M i * (c i h - y i h)) =
        (x i h - y i h) * (f x i h - avg_x) + y i h * ((f x i h - f y i h) - (avg_x - avg_y)) +
          M i * (y i h - x i h) := by
    ring
  rw [hrep_split]
  have hterm1 : |(x i h - y i h) * (f x i h - avg_x)| ≤ 2 * B * ‖x - y‖ := by
    rw [abs_mul]
    have hfx_avg : |f x i h - avg_x| ≤ 2 * B := by
      calc
        |f x i h - avg_x| ≤ |f x i h| + |avg_x| := abs_sub _ _
        _ ≤ B + B := add_le_add (hf_bound x hx i h) havg_x_abs
        _ = 2 * B := by ring
    calc
      |x i h - y i h| * |f x i h - avg_x| ≤ ‖x - y‖ * (2 * B) :=
          mul_le_mul (hcoord i h) hfx_avg (abs_nonneg _) (norm_nonneg _)
      _ = 2 * B * ‖x - y‖ := by ring
  have hterm2 : |y i h * ((f x i h - f y i h) - (avg_x - avg_y))| ≤
      ((Fintype.card (A i) : ℝ) * B + 2 * L) * ‖x - y‖ := by
    rw [abs_mul, abs_of_nonneg (JointSimplex.nonneg hy i h)]
    have hdiff_sub : |(f x i h - f y i h) - (avg_x - avg_y)| ≤
        ((Fintype.card (A i) : ℝ) * B + 2 * L) * ‖x - y‖ := by
      calc
        |(f x i h - f y i h) - (avg_x - avg_y)| ≤ |f x i h - f y i h| + |avg_x - avg_y| :=
            abs_sub _ _
        _ ≤ (L : ℝ) * ‖x - y‖ + ((Fintype.card (A i) : ℝ) * B + L) * ‖x - y‖ :=
            add_le_add (hf_diff h) havg_diff
        _ = ((Fintype.card (A i) : ℝ) * B + 2 * L) * ‖x - y‖ := by ring
    exact (mul_le_of_le_one_left (abs_nonneg _) (JointSimplex.le_one hy i h)).trans hdiff_sub
  have hterm3 : |M i * (y i h - x i h)| ≤ |M i| * ‖x - y‖ := by
    rw [abs_mul, abs_sub_comm]
    exact mul_le_mul_of_nonneg_left (hcoord i h) (abs_nonneg _)
  have hNi : (Fintype.card (A i) : ℝ) ≤ N_max :=
    Finset.single_le_sum (fun j _ ↦ Nat.cast_nonneg (Fintype.card (A j))) (Finset.mem_univ i)
  have hMi : |M i| ≤ M_sum :=
    Finset.single_le_sum (fun j _ ↦ abs_nonneg (M j)) (Finset.mem_univ i)
  calc
    |(x i h - y i h) * (f x i h - avg_x) + y i h * ((f x i h - f y i h) - (avg_x - avg_y)) +
        M i * (y i h - x i h)|
      ≤ |(x i h - y i h) * (f x i h - avg_x) + y i h * ((f x i h - f y i h) - (avg_x - avg_y))| +
          |M i * (y i h - x i h)| := abs_add_le _ _
    _ ≤ |(x i h - y i h) * (f x i h - avg_x)| +
          |y i h * ((f x i h - f y i h) - (avg_x - avg_y))| + |M i * (y i h - x i h)| :=
        add_le_add (abs_add_le _ _) le_rfl
    _ ≤ 2 * B * ‖x - y‖ + ((Fintype.card (A i) : ℝ) * B + 2 * L) * ‖x - y‖ +
          |M i| * ‖x - y‖ := add_le_add (add_le_add hterm1 hterm2) hterm3
    _ = (((Fintype.card (A i) : ℝ) + 2) * B + 2 * L + |M i|) * ‖x - y‖ := by ring
    _ ≤ K₀ * ‖x - y‖ := by
        dsimp only [K₀]
        gcongr

/-- Global Lipschitz regularity of `rmdExt M c f` on $\prod_{i \in \iota} \mathbb{R}^{A_i}$
whenever `f` is Lipschitz on `JointSimplex A`. -/
theorem exists_lipschitzWith_rmdExt {ι : Type*} [Fintype ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] (M : ι → ℝ) (c : ∀ i, A i → ℝ)
    (f : (∀ i, A i → ℝ) → ∀ i, A i → ℝ)
    (hf : ∃ L : ℝ≥0, LipschitzOnWith L f (JointSimplex A)) :
    ∃ K : ℝ≥0, LipschitzWith K (rmdExt M c f) := by
  obtain ⟨L, hL⟩ := hf
  obtain ⟨K₁, hK₁⟩ := lipschitzOnWith_rmdField M c hL
  refine ⟨K₁ * projLipConst ι A, fun x y ↦ ?_⟩
  calc
    edist (rmdExt M c f x) (rmdExt M c f y)
      ≤ (K₁ : ENNReal) * edist (jointSimplexProj x) (jointSimplexProj y) :=
        hK₁ (jointSimplexProj_mem x) (jointSimplexProj_mem y)
    _ ≤ (K₁ : ENNReal) * ((projLipConst ι A : ENNReal) * edist x y) := by
        gcongr
        exact lipschitzWith_jointSimplexProj.edist_le_mul x y
    _ = ((K₁ * projLipConst ι A : ℝ≥0) : ENNReal) * edist x y := by
        rw [← mul_assoc, ENNReal.coe_mul]

/-- The global continuous-time **replicator–mutator flow** on
$\prod_{i \in \iota} \mathbb{R}^{A_i}$ generated by the projected extension `rmdExt M c f` via
`TauCeti.flowOfLipschitz`. -/
noncomputable def rmdFlow {ι : Type*} [Fintype ι] {A : ι → Type*} [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] (M : ι → ℝ) (c : ∀ i, A i → ℝ)
    (f : (∀ i, A i → ℝ) → ∀ i, A i → ℝ)
    (hf : ∃ L : ℝ≥0, LipschitzOnWith L f (JointSimplex A)) :
    Flow ℝ (∀ i, A i → ℝ) :=
  TauCeti.flowOfLipschitz (rmdExt M c f)
    (Classical.choose_spec (exists_lipschitzWith_rmdExt M c f hf))

/-- Independence of `rmdFlow` from the choice of global Lipschitz witness for `rmdExt`. -/
private lemma rmdFlow_eq_flowOfLipschitz {ι : Type*} [Fintype ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] (M : ι → ℝ) (c : ∀ i, A i → ℝ)
    (f : (∀ i, A i → ℝ) → ∀ i, A i → ℝ)
    (hf : ∃ L : ℝ≥0, LipschitzOnWith L f (JointSimplex A))
    {K : ℝ≥0} (hK : LipschitzWith K (rmdExt M c f)) :
    rmdFlow M c f hf = TauCeti.flowOfLipschitz (rmdExt M c f) hK :=
  TauCeti.flowOfLipschitz_congr _ hK

/-- Identity law for `rmdFlow` at $t = 0$. -/
@[simp]
theorem rmdFlow_zero {ι : Type*} [Fintype ι] {A : ι → Type*} [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] (M : ι → ℝ) (c : ∀ i, A i → ℝ)
    (f : (∀ i, A i → ℝ) → ∀ i, A i → ℝ)
    (hf : ∃ L : ℝ≥0, LipschitzOnWith L f (JointSimplex A)) (x : ∀ i, A i → ℝ) :
    rmdFlow M c f hf 0 x = x :=
  _root_.Flow.map_zero_apply (rmdFlow M c f hf) x

/-- Semigroup law for `rmdFlow`: $\Phi_{t_1 + t_2}(x) = \Phi_{t_1}(\Phi_{t_2}(x))$. -/
@[simp]
theorem rmdFlow_add {ι : Type*} [Fintype ι] {A : ι → Type*} [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] (M : ι → ℝ) (c : ∀ i, A i → ℝ)
    (f : (∀ i, A i → ℝ) → ∀ i, A i → ℝ)
    (hf : ∃ L : ℝ≥0, LipschitzOnWith L f (JointSimplex A)) (t₁ t₂ : ℝ)
    (x : ∀ i, A i → ℝ) :
    rmdFlow M c f hf (t₁ + t₂) x = rmdFlow M c f hf t₁ (rmdFlow M c f hf t₂ x) :=
  _root_.Flow.map_add (rmdFlow M c f hf) t₁ t₂ x

/-- Joint continuity of `(t, x) ↦ rmdFlow M c f hf t x`. -/
@[fun_prop]
theorem continuous_rmdFlow {ι : Type*} [Fintype ι] {A : ι → Type*} [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] (M : ι → ℝ) (c : ∀ i, A i → ℝ)
    (f : (∀ i, A i → ℝ) → ∀ i, A i → ℝ)
    (hf : ∃ L : ℝ≥0, LipschitzOnWith L f (JointSimplex A)) :
    Continuous (Function.uncurry (rmdFlow M c f hf)) :=
  (rmdFlow M c f hf).cont'

/-- Continuity of the time-$t$ map `rmdFlow M c f hf t`. -/
@[fun_prop]
theorem continuous_rmdFlow_apply {ι : Type*} [Fintype ι] {A : ι → Type*} [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] (M : ι → ℝ) (c : ∀ i, A i → ℝ)
    (f : (∀ i, A i → ℝ) → ∀ i, A i → ℝ)
    (hf : ∃ L : ℝ≥0, LipschitzOnWith L f (JointSimplex A)) (t : ℝ) :
    Continuous (rmdFlow M c f hf t) :=
  (rmdFlow M c f hf).continuous_toFun t

/-- Continuity of an orbit `t ↦ rmdFlow M c f hf t x`. -/
@[fun_prop]
theorem continuous_rmdFlow_orbit {ι : Type*} [Fintype ι] {A : ι → Type*} [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] (M : ι → ℝ) (c : ∀ i, A i → ℝ)
    (f : (∀ i, A i → ℝ) → ∀ i, A i → ℝ)
    (hf : ∃ L : ℝ≥0, LipschitzOnWith L f (JointSimplex A)) (x : ∀ i, A i → ℝ) :
    Continuous (fun t ↦ rmdFlow M c f hf t x) :=
  (continuous_rmdFlow M c f hf).comp (continuous_id.prodMk continuous_const)

/-- Every orbit of `rmdFlow` solves the ODE generated by `rmdExt M c f` at every
$t \in \mathbb{R}$. -/
theorem hasDerivAt_rmdExtFlow {ι : Type*} [Fintype ι] {A : ι → Type*} [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] (M : ι → ℝ) (c : ∀ i, A i → ℝ)
    (f : (∀ i, A i → ℝ) → ∀ i, A i → ℝ)
    (hf : ∃ L : ℝ≥0, LipschitzOnWith L f (JointSimplex A)) (x : ∀ i, A i → ℝ) (t : ℝ) :
    HasDerivAt (fun s ↦ rmdFlow M c f hf s x) (rmdExt M c f (rmdFlow M c f hf t x)) t :=
  TauCeti.hasDerivAt_flowOfLipschitz _ x t

/-- At any time $t \in \mathbb{R}$ where `rmdFlow M c f hf t x ∈ JointSimplex A`, the orbit solves
the exact replicator–mutator ODE `(rmdField M c f)`. -/
theorem hasDerivAt_rmdFlow {ι : Type*} [Fintype ι] {A : ι → Type*} [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] (M : ι → ℝ) (c : ∀ i, A i → ℝ)
    (f : (∀ i, A i → ℝ) → ∀ i, A i → ℝ)
    (hf : ∃ L : ℝ≥0, LipschitzOnWith L f (JointSimplex A)) {x : ∀ i, A i → ℝ} {t : ℝ}
    (ht : rmdFlow M c f hf t x ∈ JointSimplex A) :
    HasDerivAt (fun s ↦ rmdFlow M c f hf s x) (rmdField M c f (rmdFlow M c f hf t x)) t := by
  simpa only [rmdExt_eq_of_mem M c f ht] using hasDerivAt_rmdExtFlow M c f hf x t

/-- **Uniqueness on `JointSimplex A`**: any integral curve `γ` of `rmdField M c f` on a time set
`s` containing `uIcc 0 t` that remains in `JointSimplex A` on `uIcc 0 t` coincides at `t` with
`rmdFlow M c f hf t (γ 0)`. -/
theorem eq_rmdFlow_of_mem_jointSimplex {ι : Type*} [Fintype ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] (M : ι → ℝ) (c : ∀ i, A i → ℝ)
    (f : (∀ i, A i → ℝ) → ∀ i, A i → ℝ)
    (hf : ∃ L : ℝ≥0, LipschitzOnWith L f (JointSimplex A))
    {γ : ℝ → ∀ i, A i → ℝ} {s : Set ℝ}
    (hγ : IsIntegralCurveOn γ (fun _ y ↦ rmdField M c f y) s) {t : ℝ} (hst : uIcc 0 t ⊆ s)
    (hmem : ∀ τ ∈ uIcc 0 t, γ τ ∈ JointSimplex A) :
    γ t = rmdFlow M c f hf t (γ 0) := by
  have hγ_ext : IsIntegralCurveOn γ (fun _ y ↦ rmdExt M c f y) (uIcc 0 t) := by
    intro τ hτ
    have h1 := hγ τ (hst hτ)
    have h2 : rmdExt M c f (γ τ) = rmdField M c f (γ τ) := rmdExt_eq_of_mem M c f (hmem τ hτ)
    dsimp only
    rw [h2]
    exact h1.mono hst
  exact TauCeti.eq_flowOfLipschitz_of_isIntegralCurveOn _ hγ_ext le_rfl

/-- Time-$t$ Lipschitz continuity of `rmdFlow`. -/
theorem lipschitzWith_rmdFlow {ι : Type*} [Fintype ι] {A : ι → Type*} [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] (M : ι → ℝ) (c : ∀ i, A i → ℝ)
    (f : (∀ i, A i → ℝ) → ∀ i, A i → ℝ)
    (hf : ∃ L : ℝ≥0, LipschitzOnWith L f (JointSimplex A)) :
    ∃ K : ℝ≥0, ∀ t : ℝ, LipschitzWith (Real.exp (K * |t|)).toNNReal (rmdFlow M c f hf t) :=
  ⟨_, fun t ↦ TauCeti.lipschitzWith_flowOfLipschitz _ t⟩

end RMDFlow

/-! ### 3. Positive invariance and strict interior repulsion -/

section PositiveInvarianceAndRepulsion

/-- Uniform sup-norm bound on `rmdExt M c f` across all of $\prod_i \mathbb{R}^{A_i}$ when
`f` is bounded by $B$ on `JointSimplex A`. -/
private lemma rmdExt_norm_le {ι : Type*} [Fintype ι] {A : ι → Type*} [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] {M : ι → ℝ} {c : ∀ i, A i → ℝ}
    {f : (∀ i, A i → ℝ) → ∀ i, A i → ℝ} (hc : c ∈ JointSimplex A) (hM : ∀ i, 0 ≤ M i)
    {B : ℝ} (hB0 : 0 ≤ B) (hfB : ∀ p ∈ JointSimplex A, ‖f p‖ ≤ B) (y : ∀ i, A i → ℝ) :
    ‖rmdExt M c f y‖ ≤ 2 * B + ∑ i : ι, M i := by
  have hM_sum : 0 ≤ ∑ i : ι, M i := Finset.sum_nonneg fun i _ ↦ hM i
  have hC₀ : 0 ≤ 2 * B + ∑ i : ι, M i := add_nonneg (mul_nonneg zero_le_two hB0) hM_sum
  rw [pi_norm_le_iff_of_nonneg hC₀]
  intro i
  rw [pi_norm_le_iff_of_nonneg hC₀]
  intro h
  rw [Real.norm_eq_abs, rmdExt_apply, rmdField_apply]
  set p := jointSimplexProj y
  have hp : p ∈ JointSimplex A := jointSimplexProj_mem y
  have hfB_coord (k : A i) : |f p i k| ≤ B := by
    have h1 : |f p i k| ≤ ‖f p i‖ := by
      simpa only [Real.norm_eq_abs] using norm_le_pi_norm (f p i) k
    exact (h1.trans (norm_le_pi_norm (f p) i)).trans (hfB p hp)
  have havg : |∑ k, p i k * f p i k| ≤ B := by
    calc
      |∑ k, p i k * f p i k| ≤ ∑ k, |p i k * f p i k| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ k, p i k * |f p i k| := Finset.sum_congr rfl fun k _ ↦ by
          rw [abs_mul, abs_of_nonneg (JointSimplex.nonneg hp i k)]
      _ ≤ ∑ k, p i k * B := Finset.sum_le_sum fun k _ ↦
          mul_le_mul_of_nonneg_left (hfB_coord k) (JointSimplex.nonneg hp i k)
      _ = B := by rw [← Finset.sum_mul, JointSimplex.sum_eq_one hp i, one_mul]
  have hdiff : |c i h - p i h| ≤ 1 := by
    rw [abs_le]
    exact ⟨by linarith [JointSimplex.nonneg hc i h, JointSimplex.le_one hp i h],
      by linarith [JointSimplex.le_one hc i h, JointSimplex.nonneg hp i h]⟩
  have hMi : M i ≤ ∑ j : ι, M j := Finset.single_le_sum (fun j _ ↦ hM j) (Finset.mem_univ i)
  calc
    |p i h * (f p i h - ∑ k, p i k * f p i k) + M i * (c i h - p i h)|
      ≤ |p i h * (f p i h - ∑ k, p i k * f p i k)| + |M i * (c i h - p i h)| :=
        abs_add_le _ _
    _ ≤ 1 * (2 * B) + M i * 1 := by
        rw [abs_mul, abs_mul, abs_of_nonneg (JointSimplex.nonneg hp i h), abs_of_nonneg (hM i)]
        refine add_le_add (mul_le_mul (JointSimplex.le_one hp i h) ?_ (abs_nonneg _) zero_le_one)
          (mul_le_mul_of_nonneg_left hdiff (hM i))
        calc
          |f p i h - ∑ k, p i k * f p i k| ≤ |f p i h| + |∑ k, p i k * f p i k| := abs_sub _ _
          _ ≤ B + B := add_le_add (hfB_coord h) havg
          _ = 2 * B := by ring
    _ ≤ 2 * B + ∑ j : ι, M j := by linarith

/-- One-step Euclidean distance-to-simplex growth bound along `rmdFlow` over a small Euler step
$\theta \ge 0$. -/
private lemma rmdFlow_proj_dist_step_le {ι : Type*} [Fintype ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] {M : ι → ℝ} {c : ∀ i, A i → ℝ}
    {f : (∀ i, A i → ℝ) → ∀ i, A i → ℝ}
    (hf : ∃ L : ℝ≥0, LipschitzOnWith L f (JointSimplex A))
    {K_ext : ℝ≥0} (hK_ext : LipschitzWith K_ext (rmdExt M c f))
    {C₀ : ℝ} (hC₀ : 0 ≤ C₀) (hrmd_bound : ∀ z, ‖rmdExt M c f z‖ ≤ C₀)
    {y : ∀ i, A i → ℝ} {θ : ℝ} (hθ0 : 0 ≤ θ)
    (heuler_mem : jointSimplexProj y + θ • rmdExt M c f y ∈ JointSimplex A) :
    ‖toEuclideanJoint (rmdFlow M c f hf θ y) -
        toEuclideanJoint (jointSimplexProj (rmdFlow M c f hf θ y))‖ ≤
      ‖toEuclideanJoint y - toEuclideanJoint (jointSimplexProj y)‖ +
        √(Fintype.card (Σ i, A i) : ℝ) * ((K_ext : ℝ) * C₀ * θ ^ 2) := by
  have hd_euler :
      ‖toEuclideanJoint (y + θ • rmdExt M c f y) -
          toEuclideanJoint (jointSimplexProj (y + θ • rmdExt M c f y))‖ ≤
        ‖toEuclideanJoint y - toEuclideanJoint (jointSimplexProj y)‖ := by
    calc
      ‖toEuclideanJoint (y + θ • rmdExt M c f y) -
          toEuclideanJoint (jointSimplexProj (y + θ • rmdExt M c f y))‖
        ≤ ‖toEuclideanJoint (y + θ • rmdExt M c f y) -
            toEuclideanJoint (jointSimplexProj y + θ • rmdExt M c f y)‖ :=
          norm_toEuclideanJoint_sub_proj_le _ heuler_mem
      _ = ‖toEuclideanJoint y - toEuclideanJoint (jointSimplexProj y)‖ := by
          congr 1; rw [map_add, map_add]; abel
  have hflow_int :
      rmdFlow M c f hf θ y - (y + θ • rmdExt M c f y) =
        ∫ τ in (0 : ℝ)..θ, (rmdExt M c f (rmdFlow M c f hf τ y) - rmdExt M c f y) := by
    have hfl := TauCeti.flowOfLipschitz_eq_add_integral hK_ext y θ
    rw [← rmdFlow_eq_flowOfLipschitz M c f hf hK_ext] at hfl
    have hint_f : IntervalIntegrable
        (fun τ ↦ rmdExt M c f (rmdFlow M c f hf τ y)) MeasureTheory.volume 0 θ :=
      (hK_ext.continuous.comp (continuous_rmdFlow_orbit M c f hf y)).intervalIntegrable 0 θ
    have hint_c : IntervalIntegrable (fun _ : ℝ ↦ rmdExt M c f y) MeasureTheory.volume 0 θ :=
      intervalIntegrable_const
    rw [intervalIntegral.integral_sub hint_f hint_c, intervalIntegral.integral_const, sub_zero,
      hfl]
    abel
  have hnorm_err : ‖rmdFlow M c f hf θ y - (y + θ • rmdExt M c f y)‖ ≤
      (K_ext : ℝ) * C₀ * θ ^ 2 := by
    rw [hflow_int]
    have hintegrand : ∀ τ ∈ Set.uIoc 0 θ,
        ‖rmdExt M c f (rmdFlow M c f hf τ y) - rmdExt M c f y‖ ≤ (K_ext : ℝ) * C₀ * θ := by
      intro τ hτ
      rw [Set.uIoc_of_le hθ0] at hτ
      have horb_diff : ‖rmdFlow M c f hf τ y - y‖ ≤ C₀ * θ := by
        have hflτ := TauCeti.flowOfLipschitz_eq_add_integral hK_ext y τ
        rw [← rmdFlow_eq_flowOfLipschitz M c f hf hK_ext] at hflτ
        have hsub : rmdFlow M c f hf τ y - y =
            ∫ r in (0 : ℝ)..τ, rmdExt M c f (rmdFlow M c f hf r y) := by
          rw [hflτ]; abel
        rw [hsub]
        have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := τ)
          (C := C₀) (f := fun r ↦ rmdExt M c f (rmdFlow M c f hf r y)) fun r _ ↦ hrmd_bound _
        rw [sub_zero, abs_of_nonneg hτ.1.le] at hint_le
        exact hint_le.trans (mul_le_mul_of_nonneg_left hτ.2 hC₀)
      calc
        ‖rmdExt M c f (rmdFlow M c f hf τ y) - rmdExt M c f y‖
          ≤ (K_ext : ℝ) * ‖rmdFlow M c f hf τ y - y‖ := by
            simpa only [dist_eq_norm] using hK_ext.dist_le_mul _ _
        _ ≤ (K_ext : ℝ) * (C₀ * θ) := mul_le_mul_of_nonneg_left horb_diff (NNReal.coe_nonneg _)
        _ = (K_ext : ℝ) * C₀ * θ := by ring
    have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const hintegrand
    rw [sub_zero, abs_of_nonneg hθ0] at hint_le
    calc
      ‖∫ τ in (0 : ℝ)..θ, (rmdExt M c f (rmdFlow M c f hf τ y) - rmdExt M c f y)‖
        ≤ (K_ext : ℝ) * C₀ * θ * θ := hint_le
      _ = (K_ext : ℝ) * C₀ * θ ^ 2 := by ring
  have hd_lip (z₁ z₂ : ∀ i, A i → ℝ) :
      ‖toEuclideanJoint z₁ - toEuclideanJoint (jointSimplexProj z₁)‖ ≤
        ‖toEuclideanJoint z₂ - toEuclideanJoint (jointSimplexProj z₂)‖ +
          √(Fintype.card (Σ i, A i) : ℝ) * ‖z₁ - z₂‖ := by
    calc
      ‖toEuclideanJoint z₁ - toEuclideanJoint (jointSimplexProj z₁)‖
        ≤ ‖toEuclideanJoint z₁ - toEuclideanJoint (jointSimplexProj z₂)‖ :=
          norm_toEuclideanJoint_sub_proj_le z₁ (jointSimplexProj_mem z₂)
      _ = ‖(toEuclideanJoint z₁ - toEuclideanJoint z₂) +
            (toEuclideanJoint z₂ - toEuclideanJoint (jointSimplexProj z₂))‖ := by
          congr 1; abel
      _ ≤ ‖toEuclideanJoint z₁ - toEuclideanJoint z₂‖ +
            ‖toEuclideanJoint z₂ - toEuclideanJoint (jointSimplexProj z₂)‖ := norm_add_le _ _
      _ = ‖toEuclideanJoint z₂ - toEuclideanJoint (jointSimplexProj z₂)‖ +
            ‖toEuclideanJoint (z₁ - z₂)‖ := by rw [map_sub, add_comm]
      _ ≤ ‖toEuclideanJoint z₂ - toEuclideanJoint (jointSimplexProj z₂)‖ +
            √(Fintype.card (Σ i, A i) : ℝ) * ‖z₁ - z₂‖ :=
          add_le_add le_rfl (norm_toEuclideanJoint_le _)
  calc
    ‖toEuclideanJoint (rmdFlow M c f hf θ y) -
        toEuclideanJoint (jointSimplexProj (rmdFlow M c f hf θ y))‖
      ≤ ‖toEuclideanJoint (y + θ • rmdExt M c f y) -
          toEuclideanJoint (jointSimplexProj (y + θ • rmdExt M c f y))‖ +
          √(Fintype.card (Σ i, A i) : ℝ) *
            ‖rmdFlow M c f hf θ y - (y + θ • rmdExt M c f y)‖ := hd_lip _ _
    _ ≤ ‖toEuclideanJoint y - toEuclideanJoint (jointSimplexProj y)‖ +
          √(Fintype.card (Σ i, A i) : ℝ) * ((K_ext : ℝ) * C₀ * θ ^ 2) :=
        add_le_add hd_euler (mul_le_mul_of_nonneg_left hnorm_err (Real.sqrt_nonneg _))

/-- **Positive invariance of `JointSimplex A`**: when $c \in \mathrm{JointSimplex}\,A$ and
$M_i \ge 0$ for all $i$, every forward trajectory of `rmdFlow` starting in `JointSimplex A` remains
in `JointSimplex A` for all $t \ge 0$. -/
theorem rmdFlow_mem_jointSimplex {ι : Type*} [Fintype ι] {A : ι → Type*} [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] {M : ι → ℝ} {c : ∀ i, A i → ℝ}
    {f : (∀ i, A i → ℝ) → ∀ i, A i → ℝ} (hc : c ∈ JointSimplex A) (hM : ∀ i, 0 ≤ M i)
    (hf : ∃ L : ℝ≥0, LipschitzOnWith L f (JointSimplex A)) {x₀ : ∀ i, A i → ℝ}
    (hx₀ : x₀ ∈ JointSimplex A) {t : ℝ} (ht : 0 ≤ t) :
    rmdFlow M c f hf t x₀ ∈ JointSimplex A := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · simpa only [rmdFlow_zero] using hx₀
  obtain ⟨L, hL⟩ := hf
  obtain ⟨B, hB0, hfB⟩ := bounded_of_lipschitzOnWith_jointSimplex hL
  obtain ⟨K_ext, hK_ext⟩ := exists_lipschitzWith_rmdExt M c f ⟨L, hL⟩
  let d (y : ∀ i, A i → ℝ) : ℝ :=
    ‖toEuclideanJoint y - toEuclideanJoint (jointSimplexProj y)‖
  have hd_zero_iff (y : ∀ i, A i → ℝ) : d y = 0 ↔ y ∈ JointSimplex A := by
    refine ⟨fun hd0 ↦ ?_, fun hy ↦ by simp [d, jointSimplexProj_eq_self hy]⟩
    have heq := sub_eq_zero.mp (norm_le_zero_iff.mp hd0.le)
    rw [toEuclideanJoint.injective heq]
    exact jointSimplexProj_mem y
  have hfB_coord {p : ∀ i, A i → ℝ} (hp : p ∈ JointSimplex A) (i : ι) (h : A i) :
      |f p i h| ≤ B :=
    ((by simpa only [Real.norm_eq_abs] using norm_le_pi_norm (f p i) h : |f p i h| ≤ ‖f p i‖).trans
      (norm_le_pi_norm (f p) i)).trans (hfB p hp)
  let M_sum : ℝ := ∑ i : ι, M i
  have hM_sum : 0 ≤ M_sum := Finset.sum_nonneg fun i _ ↦ hM i
  let C₀ : ℝ := 2 * B + M_sum
  have hC₀ : 0 ≤ C₀ := by positivity
  let C₁ : ℝ := √(Fintype.card (Σ i, A i) : ℝ) * ((K_ext : ℝ) * C₀)
  have hbound_n (n : ℕ) (hn_ge : 1 ≤ n) (htn : t * (2 * B + M_sum + 1) ≤ (n : ℝ)) :
      d (rmdFlow M c f ⟨L, hL⟩ t x₀) ≤ C₁ * t ^ 2 / n := by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hn_ge)
    let θ : ℝ := t / n
    have hθ0 : 0 ≤ θ := div_nonneg ht_pos.le hn_pos.le
    have hθ1 : θ * (2 * B + M_sum + 1) ≤ 1 := by
      dsimp only [θ]; rwa [div_mul_eq_mul_div, div_le_one hn_pos]
    have hstep (y : ∀ i, A i → ℝ) : d (rmdFlow M c f ⟨L, hL⟩ θ y) ≤ d y + C₁ * θ ^ 2 := by
      have hθi (i : ι) : θ * (2 * B + M i) ≤ 1 := by
        have hMi : M i ≤ M_sum := Finset.single_le_sum (fun j _ ↦ hM j) (Finset.mem_univ i)
        nlinarith
      have heuler : jointSimplexProj y + θ • rmdExt M c f y ∈ JointSimplex A := by
        rw [rmdExt_apply]
        exact add_smul_rmdField_mem_jointSimplex (jointSimplexProj_mem y) hc hM
          (fun i h ↦ hfB_coord (jointSimplexProj_mem y) i h) hθ0 hθi
      have hstep' := rmdFlow_proj_dist_step_le ⟨L, hL⟩ hK_ext hC₀
        (rmdExt_norm_le hc hM hB0 hfB) hθ0 heuler
      calc
        d (rmdFlow M c f ⟨L, hL⟩ θ y)
          ≤ d y + √(Fintype.card (Σ i, A i) : ℝ) * ((K_ext : ℝ) * C₀ * θ ^ 2) := hstep'
        _ = d y + C₁ * θ ^ 2 := by dsimp only [C₁]; ring
    have hind : ∀ k : ℕ, d (rmdFlow M c f ⟨L, hL⟩ ((k : ℝ) * θ) x₀) ≤ k * (C₁ * θ ^ 2) := by
      intro k
      induction k with
      | zero => simp only [Nat.cast_zero, zero_mul, rmdFlow_zero]; rw [(hd_zero_iff x₀).mpr hx₀]
      | succ k ih =>
        have hadd : rmdFlow M c f ⟨L, hL⟩ (((k + 1 : ℕ) : ℝ) * θ) x₀ =
            rmdFlow M c f ⟨L, hL⟩ θ (rmdFlow M c f ⟨L, hL⟩ ((k : ℝ) * θ) x₀) := by
          rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm, rmdFlow_add]
        rw [hadd]
        calc
          d (rmdFlow M c f ⟨L, hL⟩ θ (rmdFlow M c f ⟨L, hL⟩ ((k : ℝ) * θ) x₀))
            ≤ d (rmdFlow M c f ⟨L, hL⟩ ((k : ℝ) * θ) x₀) + C₁ * θ ^ 2 := hstep _
          _ ≤ (k : ℝ) * (C₁ * θ ^ 2) + C₁ * θ ^ 2 := add_le_add ih le_rfl
          _ = ((k + 1 : ℕ) : ℝ) * (C₁ * θ ^ 2) := by rw [Nat.cast_add, Nat.cast_one]; ring
    have hkn := hind n
    have hnt : (n : ℝ) * θ = t := by dsimp only [θ]; exact mul_div_cancel₀ t hn_pos.ne'
    rw [hnt] at hkn
    calc
      d (rmdFlow M c f ⟨L, hL⟩ t x₀) ≤ (n : ℝ) * (C₁ * (t / n) ^ 2) := hkn
      _ = C₁ * t ^ 2 / n := by field_simp [hn_pos.ne']
  have hle_zero : d (rmdFlow M c f ⟨L, hL⟩ t x₀) ≤ 0 := by
    by_contra hgt
    have hpos : 0 < d (rmdFlow M c f ⟨L, hL⟩ t x₀) := lt_of_not_ge hgt
    obtain ⟨N₁, hN₁⟩ := exists_nat_gt (C₁ * t ^ 2 / d (rmdFlow M c f ⟨L, hL⟩ t x₀))
    obtain ⟨N₂, hN₂⟩ := exists_nat_ge (t * (2 * B + M_sum + 1))
    let n : ℕ := max (max N₁ N₂) 1
    have hn1 : 1 ≤ n := le_max_right _ _
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hn1)
    have h1 := hbound_n n hn1
      (hN₂.trans (Nat.cast_le.mpr ((le_max_right N₁ N₂).trans (le_max_left _ 1))))
    have h2 : C₁ * t ^ 2 / d (rmdFlow M c f ⟨L, hL⟩ t x₀) < n :=
      hN₁.trans_le (Nat.cast_le.mpr ((le_max_left N₁ N₂).trans (le_max_left _ 1)))
    have h3 : C₁ * t ^ 2 < n * d (rmdFlow M c f ⟨L, hL⟩ t x₀) := by
      rw [div_lt_iff₀ hpos] at h2
      linarith
    have h4 : C₁ * t ^ 2 / n < d (rmdFlow M c f ⟨L, hL⟩ t x₀) := by
      rw [div_lt_iff₀ hn_pos]
      linarith
    linarith
  exact (hd_zero_iff _).mp (le_antisymm hle_zero (norm_nonneg _))

/-- Coordinate projection of `HasDerivAt` for `rmdFlow` inside `JointSimplex A`. -/
private lemma hasDerivAt_rmdFlow_coord {ι : Type*} [Fintype ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] {M : ι → ℝ} {c : ∀ i, A i → ℝ}
    {f : (∀ i, A i → ℝ) → ∀ i, A i → ℝ} (hc : c ∈ JointSimplex A) (hM : ∀ i, 0 ≤ M i)
    (hf : ∃ L : ℝ≥0, LipschitzOnWith L f (JointSimplex A)) {x₀ : ∀ i, A i → ℝ}
    (hx₀ : x₀ ∈ JointSimplex A) {t : ℝ} (ht : 0 ≤ t) (i : ι) (h : A i) :
    HasDerivAt (fun s ↦ rmdFlow M c f hf s x₀ i h)
      (rmdField M c f (rmdFlow M c f hf t x₀) i h) t := by
  have hfull := hasDerivAt_rmdFlow M c f hf (rmdFlow_mem_jointSimplex hc hM hf hx₀ ht)
  let ev : (∀ j, A j → ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) h).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun j ↦ A j → ℝ) i)
  exact ev.hasFDerivAt.comp_hasDerivAt t hfull

/-- **Interior repulsion under positive mutation**: when $M_i > 0$ for all $i$ and
$c \in \mathrm{JointSimplexInterior}\,A$, every forward trajectory starting anywhere in
`JointSimplex A` immediately enters `JointSimplexInterior A` for all $t > 0$. -/
theorem rmdFlow_mem_jointSimplexInterior {ι : Type*} [Fintype ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] {M : ι → ℝ} {c : ∀ i, A i → ℝ}
    {f : (∀ i, A i → ℝ) → ∀ i, A i → ℝ} (hc : c ∈ JointSimplexInterior A)
    (hM : ∀ i, 0 < M i) (hf : ∃ L : ℝ≥0, LipschitzOnWith L f (JointSimplex A))
    {x₀ : ∀ i, A i → ℝ} (hx₀ : x₀ ∈ JointSimplex A) {t : ℝ} (ht : 0 < t) :
    rmdFlow M c f hf t x₀ ∈ JointSimplexInterior A := by
  have hM_nn : ∀ i, 0 ≤ M i := fun i ↦ (hM i).le
  refine ⟨rmdFlow_mem_jointSimplex (JointSimplexInterior.mem_jointSimplex hc) hM_nn hf hx₀ ht.le,
    fun i h ↦ ?_⟩
  obtain ⟨L, hL⟩ := hf
  obtain ⟨B, -, hfB⟩ := bounded_of_lipschitzOnWith_jointSimplex hL
  let K : ℝ := 2 * B + M i
  let ψ : ℝ → ℝ := fun s ↦ rmdFlow M c f ⟨L, hL⟩ s x₀ i h * Real.exp (K * s)
  have hψ_cont : ContinuousOn ψ (Set.Icc 0 t) := by
    refine ((continuous_apply h).comp ((continuous_apply i).comp
      (continuous_rmdFlow_orbit M c f ⟨L, hL⟩ x₀))).continuousOn.mul ?_
    exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  have hψ_deriv : ∀ s ∈ Set.Ioo 0 t,
      HasDerivWithinAt ψ
        ((rmdField M c f (rmdFlow M c f ⟨L, hL⟩ s x₀) i h +
            K * rmdFlow M c f ⟨L, hL⟩ s x₀ i h) * Real.exp (K * s))
        (Set.Ioo 0 t) s := by
    intro s hs
    have hcoord := hasDerivAt_rmdFlow_coord (JointSimplexInterior.mem_jointSimplex hc)
      hM_nn ⟨L, hL⟩ hx₀ hs.1.le i h
    have hexp : HasDerivAt (fun r ↦ Real.exp (K * r)) (K * Real.exp (K * s)) s := by
      simpa only [mul_comm] using (hasDerivAt_const_mul (x := s) K).exp
    have hmul := hcoord.mul hexp
    have heq : rmdField M c f (rmdFlow M c f ⟨L, hL⟩ s x₀) i h * Real.exp (K * s) +
          rmdFlow M c f ⟨L, hL⟩ s x₀ i h * (K * Real.exp (K * s)) =
        (rmdField M c f (rmdFlow M c f ⟨L, hL⟩ s x₀) i h +
          K * rmdFlow M c f ⟨L, hL⟩ s x₀ i h) * Real.exp (K * s) := by ring
    rw [heq] at hmul
    exact hmul.hasDerivWithinAt
  have hψ_pos : ∀ s ∈ interior (Set.Icc 0 t),
      0 < (rmdField M c f (rmdFlow M c f ⟨L, hL⟩ s x₀) i h +
        K * rmdFlow M c f ⟨L, hL⟩ s x₀ i h) * Real.exp (K * s) := by
    intro s hs
    rw [interior_Icc] at hs
    have hmem := rmdFlow_mem_jointSimplex (JointSimplexInterior.mem_jointSimplex hc)
      hM_nn ⟨L, hL⟩ hx₀ hs.1.le
    have hf_bnd (k : A i) : |f (rmdFlow M c f ⟨L, hL⟩ s x₀) i k| ≤ B := by
      have h1 : |f (rmdFlow M c f ⟨L, hL⟩ s x₀) i k| ≤
          ‖f (rmdFlow M c f ⟨L, hL⟩ s x₀) i‖ := by
        simpa only [Real.norm_eq_abs] using norm_le_pi_norm (f (rmdFlow M c f ⟨L, hL⟩ s x₀) i) k
      exact (h1.trans (norm_le_pi_norm (f (rmdFlow M c f ⟨L, hL⟩ s x₀)) i)).trans (hfB _ hmem)
    have havg : |∑ k, rmdFlow M c f ⟨L, hL⟩ s x₀ i k *
        f (rmdFlow M c f ⟨L, hL⟩ s x₀) i k| ≤ B := by
      calc
        |∑ k, rmdFlow M c f ⟨L, hL⟩ s x₀ i k * f (rmdFlow M c f ⟨L, hL⟩ s x₀) i k|
          ≤ ∑ k, |rmdFlow M c f ⟨L, hL⟩ s x₀ i k * f (rmdFlow M c f ⟨L, hL⟩ s x₀) i k| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ k, rmdFlow M c f ⟨L, hL⟩ s x₀ i k * |f (rmdFlow M c f ⟨L, hL⟩ s x₀) i k| :=
            Finset.sum_congr rfl fun k _ ↦ by
              rw [abs_mul, abs_of_nonneg (JointSimplex.nonneg hmem i k)]
        _ ≤ ∑ k, rmdFlow M c f ⟨L, hL⟩ s x₀ i k * B := Finset.sum_le_sum fun k _ ↦
            mul_le_mul_of_nonneg_left (hf_bnd k) (JointSimplex.nonneg hmem i k)
        _ = B := by rw [← Finset.sum_mul, JointSimplex.sum_eq_one hmem i, one_mul]
    have hdiff : -2 * B ≤ f (rmdFlow M c f ⟨L, hL⟩ s x₀) i h -
        ∑ k, rmdFlow M c f ⟨L, hL⟩ s x₀ i k * f (rmdFlow M c f ⟨L, hL⟩ s x₀) i k := by
      linarith [(abs_le.mp (hf_bnd h)).1, (abs_le.mp havg).2]
    have hlower : M i * c i h ≤
        rmdField M c f (rmdFlow M c f ⟨L, hL⟩ s x₀) i h +
          K * rmdFlow M c f ⟨L, hL⟩ s x₀ i h := by
      simp only [rmdField_apply]
      have hterm : rmdFlow M c f ⟨L, hL⟩ s x₀ i h * (2 * B +
          (f (rmdFlow M c f ⟨L, hL⟩ s x₀) i h -
            ∑ k, rmdFlow M c f ⟨L, hL⟩ s x₀ i k * f (rmdFlow M c f ⟨L, hL⟩ s x₀) i k)) ≥ 0 :=
        mul_nonneg (JointSimplex.nonneg hmem i h) (by linarith)
      dsimp only [K]
      linarith
    exact mul_pos (lt_of_lt_of_le (mul_pos (hM i) (JointSimplexInterior.pos hc i h)) hlower)
      (Real.exp_pos _)
  have hmono : StrictMonoOn ψ (Set.Icc 0 t) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 t) hψ_cont ?_ hψ_pos
    intro s hs
    rw [interior_Icc] at hs ⊢
    exact hψ_deriv s hs
  have hlt : ψ 0 < ψ t := hmono (Set.left_mem_Icc.mpr ht.le) (Set.right_mem_Icc.mpr ht.le) ht
  have hψ0 : 0 ≤ ψ 0 := by
    simp only [ψ, rmdFlow_zero, mul_zero, Real.exp_zero, mul_one]
    exact JointSimplex.nonneg hx₀ i h
  have hψt : 0 < rmdFlow M c f ⟨L, hL⟩ t x₀ i h * Real.exp (K * t) := lt_of_le_of_lt hψ0 hlt
  exact pos_of_mul_pos_left hψt (Real.exp_pos _).le

/-- **Interior persistence**: when $c \in \mathrm{JointSimplex}\,A$ and $M_i \ge 0$ for all $i$,
every forward trajectory starting in `JointSimplexInterior A` remains in
`JointSimplexInterior A` for all $t \ge 0$. -/
theorem rmdFlow_mem_jointSimplexInterior_of_mem_interior {ι : Type*} [Fintype ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] {M : ι → ℝ} {c : ∀ i, A i → ℝ}
    {f : (∀ i, A i → ℝ) → ∀ i, A i → ℝ} (hc : c ∈ JointSimplex A) (hM : ∀ i, 0 ≤ M i)
    (hf : ∃ L : ℝ≥0, LipschitzOnWith L f (JointSimplex A)) {x₀ : ∀ i, A i → ℝ}
    (hx₀ : x₀ ∈ JointSimplexInterior A) {t : ℝ} (ht : 0 ≤ t) :
    rmdFlow M c f hf t x₀ ∈ JointSimplexInterior A := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · simpa only [rmdFlow_zero] using hx₀
  refine ⟨rmdFlow_mem_jointSimplex hc hM hf (JointSimplexInterior.mem_jointSimplex hx₀) ht_pos.le,
    fun i h ↦ ?_⟩
  obtain ⟨L, hL⟩ := hf
  obtain ⟨B, -, hfB⟩ := bounded_of_lipschitzOnWith_jointSimplex hL
  let K : ℝ := 2 * B + M i
  let ψ : ℝ → ℝ := fun s ↦ rmdFlow M c f ⟨L, hL⟩ s x₀ i h * Real.exp (K * s)
  have hψ_cont : ContinuousOn ψ (Set.Icc 0 t) := by
    refine ((continuous_apply h).comp ((continuous_apply i).comp
      (continuous_rmdFlow_orbit M c f ⟨L, hL⟩ x₀))).continuousOn.mul ?_
    exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  have hψ_deriv : ∀ s ∈ interior (Set.Icc 0 t),
      HasDerivWithinAt ψ
        ((rmdField M c f (rmdFlow M c f ⟨L, hL⟩ s x₀) i h +
            K * rmdFlow M c f ⟨L, hL⟩ s x₀ i h) * Real.exp (K * s))
        (interior (Set.Icc 0 t)) s := by
    intro s hs
    rw [interior_Icc] at hs ⊢
    have hcoord := hasDerivAt_rmdFlow_coord hc hM ⟨L, hL⟩
      (JointSimplexInterior.mem_jointSimplex hx₀) hs.1.le i h
    have hexp : HasDerivAt (fun r ↦ Real.exp (K * r)) (K * Real.exp (K * s)) s := by
      simpa only [mul_comm] using (hasDerivAt_const_mul (x := s) K).exp
    have hmul := hcoord.mul hexp
    have heq : rmdField M c f (rmdFlow M c f ⟨L, hL⟩ s x₀) i h * Real.exp (K * s) +
          rmdFlow M c f ⟨L, hL⟩ s x₀ i h * (K * Real.exp (K * s)) =
        (rmdField M c f (rmdFlow M c f ⟨L, hL⟩ s x₀) i h +
          K * rmdFlow M c f ⟨L, hL⟩ s x₀ i h) * Real.exp (K * s) := by ring
    rw [heq] at hmul
    exact hmul.hasDerivWithinAt
  have hψ_nn : ∀ s ∈ interior (Set.Icc 0 t),
      0 ≤ (rmdField M c f (rmdFlow M c f ⟨L, hL⟩ s x₀) i h +
        K * rmdFlow M c f ⟨L, hL⟩ s x₀ i h) * Real.exp (K * s) := by
    intro s hs
    rw [interior_Icc] at hs
    have hmem := rmdFlow_mem_jointSimplex hc hM ⟨L, hL⟩
      (JointSimplexInterior.mem_jointSimplex hx₀) hs.1.le
    have hf_bnd (k : A i) : |f (rmdFlow M c f ⟨L, hL⟩ s x₀) i k| ≤ B := by
      have h1 : |f (rmdFlow M c f ⟨L, hL⟩ s x₀) i k| ≤
          ‖f (rmdFlow M c f ⟨L, hL⟩ s x₀) i‖ := by
        simpa only [Real.norm_eq_abs] using norm_le_pi_norm (f (rmdFlow M c f ⟨L, hL⟩ s x₀) i) k
      exact (h1.trans (norm_le_pi_norm (f (rmdFlow M c f ⟨L, hL⟩ s x₀)) i)).trans (hfB _ hmem)
    have havg : |∑ k, rmdFlow M c f ⟨L, hL⟩ s x₀ i k *
        f (rmdFlow M c f ⟨L, hL⟩ s x₀) i k| ≤ B := by
      calc
        |∑ k, rmdFlow M c f ⟨L, hL⟩ s x₀ i k * f (rmdFlow M c f ⟨L, hL⟩ s x₀) i k|
          ≤ ∑ k, |rmdFlow M c f ⟨L, hL⟩ s x₀ i k * f (rmdFlow M c f ⟨L, hL⟩ s x₀) i k| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ k, rmdFlow M c f ⟨L, hL⟩ s x₀ i k * |f (rmdFlow M c f ⟨L, hL⟩ s x₀) i k| :=
            Finset.sum_congr rfl fun k _ ↦ by
              rw [abs_mul, abs_of_nonneg (JointSimplex.nonneg hmem i k)]
        _ ≤ ∑ k, rmdFlow M c f ⟨L, hL⟩ s x₀ i k * B := Finset.sum_le_sum fun k _ ↦
            mul_le_mul_of_nonneg_left (hf_bnd k) (JointSimplex.nonneg hmem i k)
        _ = B := by rw [← Finset.sum_mul, JointSimplex.sum_eq_one hmem i, one_mul]
    have hdiff : -2 * B ≤ f (rmdFlow M c f ⟨L, hL⟩ s x₀) i h -
        ∑ k, rmdFlow M c f ⟨L, hL⟩ s x₀ i k * f (rmdFlow M c f ⟨L, hL⟩ s x₀) i k := by
      linarith [(abs_le.mp (hf_bnd h)).1, (abs_le.mp havg).2]
    have hlower : 0 ≤ rmdField M c f (rmdFlow M c f ⟨L, hL⟩ s x₀) i h +
          K * rmdFlow M c f ⟨L, hL⟩ s x₀ i h := by
      simp only [rmdField_apply]
      have hterm1 : 0 ≤ rmdFlow M c f ⟨L, hL⟩ s x₀ i h * (2 * B +
          (f (rmdFlow M c f ⟨L, hL⟩ s x₀) i h -
            ∑ k, rmdFlow M c f ⟨L, hL⟩ s x₀ i k * f (rmdFlow M c f ⟨L, hL⟩ s x₀) i k)) :=
        mul_nonneg (JointSimplex.nonneg hmem i h) (by linarith)
      have hterm2 : 0 ≤ M i * c i h := mul_nonneg (hM i) (JointSimplex.nonneg hc i h)
      dsimp only [K]
      linarith
    exact mul_nonneg hlower (Real.exp_pos _).le
  have hmono : MonotoneOn ψ (Set.Icc 0 t) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 t) hψ_cont hψ_deriv hψ_nn
  have hle : ψ 0 ≤ ψ t := hmono (Set.left_mem_Icc.mpr ht_pos.le)
    (Set.right_mem_Icc.mpr ht_pos.le) ht_pos.le
  have hψ0 : 0 < ψ 0 := by
    simp only [ψ, rmdFlow_zero, mul_zero, Real.exp_zero, mul_one]
    exact JointSimplexInterior.pos hx₀ i h
  exact pos_of_mul_pos_left (lt_of_lt_of_le hψ0 hle) (Real.exp_pos _).le

end PositiveInvarianceAndRepulsion

/-! ### 4. Equilibrium existence via Kakutani's fixed-point theorem -/

section EquilibriumExistence

/-- **Existence of replicator–mutator equilibria**: if `ι` is finite, every action set $A_i$ is
nonempty, $c \in \mathrm{JointSimplex}\,A$, $M_i \ge 0$ for all $i$, and $f$ is continuous on
`JointSimplex A`, then there exists $x \in \mathrm{JointSimplex}\,A$ satisfying
`IsRMDEquilibrium M c f x`. -/
theorem exists_isRMDEquilibrium {ι : Type*} [Finite ι] {A : ι → Type*} [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] {M : ι → ℝ} {c : ∀ i, A i → ℝ}
    {f : (∀ i, A i → ℝ) → ∀ i, A i → ℝ} (hc : c ∈ JointSimplex A) (hM : ∀ i, 0 ≤ M i)
    (hf : ContinuousOn f (JointSimplex A)) :
    ∃ x, IsRMDEquilibrium M c f x := by
  let _ : Fintype ι := Fintype.ofFinite ι
  let K : Set (∀ i, A i → ℝ) := JointSimplex A
  have hK_ne : K.Nonempty := nonempty_jointSimplex A
  have hK_comp : IsCompact K := isCompact_jointSimplex A
  have hK_conv : Convex ℝ K := convex_jointSimplex A
  have hK_bdd : Bornology.IsBounded (f '' K) :=
    (hK_comp.image_of_continuousOn hf).isBounded
  obtain ⟨B, hB⟩ := hK_bdd.exists_norm_le
  have hB0 : 0 ≤ B := by
    obtain ⟨x₀, hx₀⟩ := hK_ne
    exact (norm_nonneg (f x₀)).trans (hB (f x₀) ⟨x₀, hx₀, rfl⟩)
  let M_sum : ℝ := ∑ i : ι, M i
  have hM_sum : 0 ≤ M_sum := Finset.sum_nonneg fun i _ ↦ hM i
  let θ : ℝ := 1 / (2 * B + M_sum + 1)
  have hθ_pos : 0 < θ := div_pos one_pos (by positivity)
  let g : (∀ i, A i → ℝ) → ∀ i, A i → ℝ := fun x ↦ x + θ • rmdField M c f x
  have hg_mem : Set.MapsTo g K K := by
    intro x hx
    have hfB : ∀ i h, |f x i h| ≤ B := by
      intro i h
      have h1 : |f x i h| ≤ ‖f x i‖ := by
        simpa only [Real.norm_eq_abs] using norm_le_pi_norm (f x i) h
      exact (h1.trans (norm_le_pi_norm (f x) i)).trans (hB (f x) ⟨x, hx, rfl⟩)
    have hθi : ∀ i, θ * (2 * B + M i) ≤ 1 := by
      intro i
      have hMi : M i ≤ M_sum := Finset.single_le_sum (fun j _ ↦ hM j) (Finset.mem_univ i)
      dsimp only [θ]
      rw [one_div, inv_mul_le_one₀ (by positivity)]
      linarith
    exact add_smul_rmdField_mem_jointSimplex hx hc hM hfB hθ_pos.le hθi
  have hg_cont : ContinuousOn g K := by
    have hrmd_cont : ContinuousOn (rmdField M c f) K := by
      refine continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun h ↦ ?_
      have hf_coord (k : A i) : ContinuousOn (fun x ↦ f x i k) K :=
        Continuous.comp_continuousOn
          (by fun_prop : Continuous (fun y : ∀ j, A j → ℝ ↦ y i k)) hf
      have hx_coord (k : A i) : ContinuousOn (fun x : ∀ j, A j → ℝ ↦ x i k) K :=
        (by fun_prop : Continuous (fun y : ∀ j, A j → ℝ ↦ y i k)).continuousOn
      have havg_s : ∀ s : Finset (A i),
          ContinuousOn (fun x ↦ ∑ k ∈ s, x i k * f x i k) K := by
        intro s
        classical
        refine Finset.induction_on s continuousOn_const fun k s hks ih ↦ ?_
        simp_rw [Finset.sum_insert hks]
        exact ((hx_coord k).mul (hf_coord k)).add ih
      have hrep : ContinuousOn (fun x ↦ x i h * (f x i h - ∑ k, x i k * f x i k)) K :=
        (hx_coord h).mul ((hf_coord h).sub (havg_s Finset.univ))
      have hmut : ContinuousOn (fun x ↦ M i * (c i h - x i h)) K :=
        continuousOn_const.mul (continuousOn_const.sub (hx_coord h))
      have hsum_eq : (fun x ↦ rmdField M c f x i h) =
          (fun x ↦ x i h * (f x i h - ∑ k, x i k * f x i k)) +
            (fun x ↦ M i * (c i h - x i h)) := rfl
      rw [hsum_eq]
      exact hrep.add hmut
    exact continuousOn_id.add ((continuousOn_const (c := θ)).smul hrmd_cont)
  have hg_img_comp : IsCompact (closure (g '' K)) := by
    have hcomp := hK_comp.image_of_continuousOn hg_cont
    rwa [hcomp.isClosed.closure_eq]
  obtain ⟨x, hxK, hx_fix⟩ := TauCeti.schauderFixedPoint_closedConvex_continuousOn
    hK_comp.isClosed hK_conv hK_ne hg_cont hg_mem hg_img_comp
  have hx_eq : x + θ • rmdField M c f x = x := hx_fix
  have hsmul0 : θ • rmdField M c f x = 0 := by
    have : (x + θ • rmdField M c f x) - x = 0 := by rw [hx_eq, sub_self]
    simpa only [add_sub_cancel_left] using this
  have hzero : rmdField M c f x = 0 := (smul_eq_zero.mp hsmul0).resolve_left hθ_pos.ne'
  exact ⟨x, hxK, hzero⟩

/-- Every finite strategic-form game with nonempty action sets admits a replicator–mutator
equilibrium for any nonnegative mutation rates $M_i \ge 0$ and target distributions
$c \in \mathrm{JointSimplex}\,A$. -/
theorem exists_isRMDEquilibrium_expectedPayoffFitness {ι : Type*} [Fintype ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] {M : ι → ℝ} {c : ∀ i, A i → ℝ}
    (u : ι → (∀ j, A j) → ℝ) (hc : c ∈ JointSimplex A) (hM : ∀ i, 0 ≤ M i) :
    ∃ x, IsRMDEquilibrium M c (expectedPayoffFitness u) x :=
  exists_isRMDEquilibrium hc hM (continuous_expectedPayoffFitness u).continuousOn

end EquilibriumExistence

end GameTheory

end
