module

public import PaperLib.Optimization.GameTheory.NashEquilibrium
public import Mathlib.Topology.MetricSpace.Lipschitz
public import TauCeti.Analysis.Convex.StdSimplex

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Replicator–Mutator Dynamics: Joint Simplices, Vector Field, Fitness, and Equilibria

This module establishes the foundational state spaces, vector fields, payoff-induced fitness maps,
and rest-point notions for multi-population continuous-time replicator–mutator dynamics over a
finite player set `ι` with finite action sets `A i`:

- **Joint probability simplices**: `GameTheory.JointSimplex` and its relative interior
  `GameTheory.JointSimplexInterior`, together with compatibility against `Convexity.StdSimplex`
  (`GameTheory.jointSimplex_eq_pi_range`, `GameTheory.ofStdSimplex`), convexity, closedness,
  compactness, sup-norm unit bounds, subspace openness of the interior, and the uniform interior
  barycenter `GameTheory.uniformJointSimplex`.
- **Replicator–mutator vector field**: `GameTheory.rmdField`, combining replicator selection
  `x i h * (f x i h - ∑ k, x i k * f x i k)` with symmetric/target mutation drift
  `M i * (c i h - x i h)`, mass conservation (`GameTheory.sum_rmdField_eq_zero`), and explicit
  forward-Euler simplex invariance (`GameTheory.add_smul_rmdField_mem_jointSimplex`).
- **Expected payoff fitness**: `GameTheory.expectedPayoffFitness`, given by unilateral pure
  evaluation of `GameTheory.multilinearPayoff`, with pure-action fiber decomposition, unilateral
  and diagonal summation identities, continuity, uniform boundedness and Lipschitz continuity on
  `JointSimplex A`, and invariance of `rmdField` under opponent-dependent payoff shifts and
  constant shifts (`GameTheory.rmdField_expectedPayoffFitness_shift`,
  `GameTheory.rmdField_expectedPayoffFitness_add_const`).
- **Replicator–mutator equilibria**: `GameTheory.IsRMDEquilibrium`, strict interiority and
  quantitative coordinate lower bounds under positive mutation (`M i > 0` and
  `c ∈ JointSimplexInterior A`), exact correspondence with mixed Nash equilibria at zero mutation
  (`M = 0`), and concrete `Fin 2` Matching Pennies witnesses.

## Main declarations

- `GameTheory.JointSimplex`, `GameTheory.JointSimplexInterior`, `GameTheory.uniformJointSimplex`,
  `GameTheory.ofStdSimplex`: product probability simplices, relative interiors, uniform centroids,
  and embedding of `Convexity.StdSimplex` profiles.
- `GameTheory.rmdField`, `GameTheory.sum_rmdField_eq_zero`,
  `GameTheory.add_smul_rmdField_mem_jointSimplex`: replicator–mutator vector field, zero-sum
  tangent property, and forward-Euler simplex preservation.
- `GameTheory.expectedPayoffFitness`, `GameTheory.continuous_expectedPayoffFitness`,
  `GameTheory.bounded_expectedPayoffFitness`, `GameTheory.lipschitzOnWith_expectedPayoffFitness`,
  `GameTheory.rmdField_expectedPayoffFitness_shift`: payoff-induced fitness functional, regularity
  on the joint simplex, and payoff-shift invariance of the replicator–mutator field.
- `GameTheory.IsRMDEquilibrium`, `GameTheory.IsRMDEquilibrium.mem_jointSimplexInterior`,
  `GameTheory.isMixedNashEquilibrium_of_isRMDEquilibrium_zero_interior`,
  `GameTheory.isRMDEquilibrium_zero_of_isMixedNashEquilibrium`: rest-point predicate, interiority,
  zero-mutation Nash correspondence, and concrete `Fin 2` witnesses.

## References

* Johann Bauer, Sheldon West, Eduardo Alonso, Mark Broom, *Mutation-Bias Learning in Games*,
  arXiv:2405.18190 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Metric Set Topology
open scoped NNReal

namespace GameTheory

/-! ### 1. Joint probability simplices and relative interiors -/

section JointSimplex

/-- The joint probability simplex $\prod_{i \in \iota} \Delta(A_i)$ embedded in
$\prod_{i \in \iota} \mathbb{R}^{A_i}$, consisting of nonnegative coordinate vectors whose weights
sum to $1$ for each player $i$. -/
def JointSimplex {ι : Type*} (A : ι → Type*) [∀ i, Fintype (A i)] : Set (∀ i, A i → ℝ) :=
  {x | ∀ i, (∀ h, 0 ≤ x i h) ∧ ∑ h, x i h = 1}

/-- Definitional equality for `JointSimplex`. -/
theorem jointSimplex_def {ι : Type*} (A : ι → Type*) [∀ i, Fintype (A i)] :
    JointSimplex A = {x | ∀ i, (∀ h, 0 ≤ x i h) ∧ ∑ h, x i h = 1} :=
  rfl

/-- Membership characterization for `JointSimplex`. -/
@[simp, grind =]
theorem mem_jointSimplex_iff {ι : Type*} {A : ι → Type*} [∀ i, Fintype (A i)]
    {x : ∀ i, A i → ℝ} :
    x ∈ JointSimplex A ↔ ∀ i, (∀ h, 0 ≤ x i h) ∧ ∑ h, x i h = 1 :=
  Iff.rfl

/-- Nonnegativity of every coordinate of a point in `JointSimplex A`. -/
theorem JointSimplex.nonneg {ι : Type*} {A : ι → Type*} [∀ i, Fintype (A i)]
    {x : ∀ i, A i → ℝ} (hx : x ∈ JointSimplex A) (i : ι) (h : A i) : 0 ≤ x i h :=
  (hx i).1 h

/-- Unit total mass for every player at a point in `JointSimplex A`. -/
theorem JointSimplex.sum_eq_one {ι : Type*} {A : ι → Type*} [∀ i, Fintype (A i)]
    {x : ∀ i, A i → ℝ} (hx : x ∈ JointSimplex A) (i : ι) : ∑ h, x i h = 1 :=
  (hx i).2

/-- Upper bound `x i h ≤ 1` for every coordinate of a point in `JointSimplex A`. -/
theorem JointSimplex.le_one {ι : Type*} {A : ι → Type*} [∀ i, Fintype (A i)]
    {x : ∀ i, A i → ℝ} (hx : x ∈ JointSimplex A) (i : ι) (h : A i) : x i h ≤ 1 := by
  calc
    x i h ≤ ∑ k, x i k :=
      Finset.single_le_sum (fun k _ ↦ JointSimplex.nonneg hx i k) (Finset.mem_univ h)
    _ = 1 := JointSimplex.sum_eq_one hx i

/-- Every coordinate action space `A i` is nonempty whenever `JointSimplex A` is inhabited. -/
theorem JointSimplex.nonempty_action {ι : Type*} {A : ι → Type*} [∀ i, Fintype (A i)]
    {x : ∀ i, A i → ℝ} (hx : x ∈ JointSimplex A) (i : ι) : Nonempty (A i) := by
  by_contra hne
  have hemp : IsEmpty (A i) := not_nonempty_iff.mp hne
  have h0 : ∑ h : A i, x i h = 0 := Fintype.sum_empty (fun h ↦ x i h)
  linarith [JointSimplex.sum_eq_one hx i]

/-- `JointSimplex A` coincides with the product of the embedded `Convexity.StdSimplex` weight
sets in $\prod_{i \in \iota} \mathbb{R}^{A_i}$. -/
theorem jointSimplex_eq_pi_range {ι : Type*} (A : ι → Type*) [∀ i, Fintype (A i)] :
    JointSimplex A =
      Set.pi Set.univ
        (fun i ↦ Set.range fun s : Convexity.StdSimplex ℝ (A i) ↦ (⇑s.weights : A i → ℝ)) := by
  ext x
  simp only [mem_jointSimplex_iff, Set.mem_pi, Set.mem_univ, forall_true_left,
    Convexity.StdSimplex.mem_range_toFun_comp_weights_iff]

/-- `JointSimplex A` is convex in $\prod_{i \in \iota} \mathbb{R}^{A_i}$. -/
theorem convex_jointSimplex {ι : Type*} (A : ι → Type*) [∀ i, Fintype (A i)] :
    Convex ℝ (JointSimplex A) := by
  rintro x hx y hy a b ha hb hab i
  refine ⟨fun h ↦ add_nonneg (mul_nonneg ha (JointSimplex.nonneg hx i h))
    (mul_nonneg hb (JointSimplex.nonneg hy i h)), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
    JointSimplex.sum_eq_one hx i, JointSimplex.sum_eq_one hy i, mul_one, hab]

/-- `JointSimplex A` is compact in the product topology on
$\prod_{i \in \iota} \mathbb{R}^{A_i}$. -/
theorem isCompact_jointSimplex {ι : Type*} (A : ι → Type*) [∀ i, Fintype (A i)] :
    IsCompact (JointSimplex A) := by
  rw [jointSimplex_eq_pi_range]
  exact isCompact_univ_pi fun i ↦
    isCompact_range (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ (A i)).continuous

/-- `JointSimplex A` is closed in $\prod_{i \in \iota} \mathbb{R}^{A_i}$. -/
theorem isClosed_jointSimplex {ι : Type*} (A : ι → Type*) [∀ i, Fintype (A i)] :
    IsClosed (JointSimplex A) :=
  (isCompact_jointSimplex A).isClosed

/-- In a finite-player product space, every point of `JointSimplex A` has sup norm at most $1$. -/
theorem norm_le_one_of_mem_jointSimplex {ι : Type*} [Fintype ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] {x : ∀ i, A i → ℝ} (hx : x ∈ JointSimplex A) : ‖x‖ ≤ 1 := by
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro h
  rw [Real.norm_of_nonneg (JointSimplex.nonneg hx i h)]
  exact JointSimplex.le_one hx i h

/-- In a finite-player product space, any two points of `JointSimplex A` are within sup-norm
distance $1$. -/
theorem norm_sub_le_one_of_mem_jointSimplex {ι : Type*} [Fintype ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] {x y : ∀ i, A i → ℝ} (hx : x ∈ JointSimplex A)
    (hy : y ∈ JointSimplex A) : ‖x - y‖ ≤ 1 := by
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro h
  rw [Pi.sub_apply, Pi.sub_apply, Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [JointSimplex.nonneg hx i h, JointSimplex.le_one hy i h],
    by linarith [JointSimplex.le_one hx i h, JointSimplex.nonneg hy i h]⟩

/-- The relative interior of `JointSimplex A`, consisting of joint distributions assigning strictly
positive probability to every pure action of every player. -/
def JointSimplexInterior {ι : Type*} (A : ι → Type*) [∀ i, Fintype (A i)] :
    Set (∀ i, A i → ℝ) :=
  {x ∈ JointSimplex A | ∀ i h, 0 < x i h}

/-- Definitional equality for `JointSimplexInterior`. -/
theorem jointSimplexInterior_def {ι : Type*} (A : ι → Type*) [∀ i, Fintype (A i)] :
    JointSimplexInterior A = {x ∈ JointSimplex A | ∀ i h, 0 < x i h} :=
  rfl

/-- Membership characterization for `JointSimplexInterior`. -/
@[simp, grind =]
theorem mem_jointSimplexInterior_iff {ι : Type*} {A : ι → Type*} [∀ i, Fintype (A i)]
    {x : ∀ i, A i → ℝ} :
    x ∈ JointSimplexInterior A ↔ x ∈ JointSimplex A ∧ ∀ i h, 0 < x i h :=
  Iff.rfl

/-- Every point of `JointSimplexInterior A` lies in `JointSimplex A`. -/
theorem jointSimplexInterior_subset {ι : Type*} (A : ι → Type*) [∀ i, Fintype (A i)] :
    JointSimplexInterior A ⊆ JointSimplex A :=
  fun _ hx ↦ hx.1

/-- Extracting `JointSimplex A` membership from `JointSimplexInterior A`. -/
theorem JointSimplexInterior.mem_jointSimplex {ι : Type*} {A : ι → Type*} [∀ i, Fintype (A i)]
    {x : ∀ i, A i → ℝ} (hx : x ∈ JointSimplexInterior A) : x ∈ JointSimplex A :=
  hx.1

/-- Strict positivity of every coordinate of a point in `JointSimplexInterior A`. -/
theorem JointSimplexInterior.pos {ι : Type*} {A : ι → Type*} [∀ i, Fintype (A i)]
    {x : ∀ i, A i → ℝ} (hx : x ∈ JointSimplexInterior A) (i : ι) (h : A i) : 0 < x i h :=
  hx.2 i h

/-- `JointSimplexInterior A` is convex in $\prod_{i \in \iota} \mathbb{R}^{A_i}$. -/
theorem convex_jointSimplexInterior {ι : Type*} (A : ι → Type*) [∀ i, Fintype (A i)] :
    Convex ℝ (JointSimplexInterior A) := by
  rintro x hx y hy a b ha hb hab
  refine ⟨convex_jointSimplex A hx.1 hy.1 ha hb hab, fun i h ↦ ?_⟩
  rcases ha.eq_or_lt with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    subst hb1
    simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, zero_mul, zero_add, one_mul] using
      JointSimplexInterior.pos hy i h
  · have h1 : 0 < a * x i h := mul_pos ha_pos (JointSimplexInterior.pos hx i h)
    have h2 : 0 ≤ b * y i h := mul_nonneg hb (JointSimplexInterior.pos hy i h).le
    simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using add_pos_of_pos_of_nonneg h1 h2

/-- The strictly positive orthant `{x | ∀ i h, 0 < x i h}` is open in
$\prod_{i \in \iota} \mathbb{R}^{A_i}$ when `ι` and each `A i` are finite. -/
theorem isOpen_forall_pos {ι : Type*} [Finite ι] (A : ι → Type*) [∀ i, Finite (A i)] :
    IsOpen {x : ∀ i, A i → ℝ | ∀ i h, 0 < x i h} := by
  have heq : {x : ∀ i, A i → ℝ | ∀ i h, 0 < x i h} =
      ⋂ i : ι, ⋂ h : A i, {x : ∀ j, A j → ℝ | 0 < x i h} := by
    ext x
    simp
  rw [heq]
  exact isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun h ↦
    isOpen_lt continuous_const ((continuous_apply h).comp (continuous_apply i))

/-- `JointSimplexInterior A` is open in the subspace topology of `↥(JointSimplex A)` when `ι` is
finite. -/
theorem isOpen_jointSimplexInterior_subtype {ι : Type*} [Finite ι] (A : ι → Type*)
    [∀ i, Fintype (A i)] :
    IsOpen {x : ↥(JointSimplex A) | (x : ∀ i, A i → ℝ) ∈ JointSimplexInterior A} := by
  have heq : {x : ↥(JointSimplex A) | (x : ∀ i, A i → ℝ) ∈ JointSimplexInterior A} =
      ((↑) : ↥(JointSimplex A) → ∀ i, A i → ℝ) ⁻¹' {x | ∀ i h, 0 < x i h} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, mem_jointSimplexInterior_iff, and_iff_right
        x.property]
  rw [heq]
  exact (isOpen_forall_pos A).preimage continuous_subtypeVal

/-- The uniform distribution profile assigning weight $|A_i|^{-1}$ to each pure action $h \in A_i$
of player $i$. -/
noncomputable def uniformJointSimplex {ι : Type*} (A : ι → Type*) [∀ i, Fintype (A i)]
    (i : ι) (_ : A i) : ℝ :=
  (Fintype.card (A i) : ℝ)⁻¹

/-- Definitional equality for `uniformJointSimplex`. -/
theorem uniformJointSimplex_def {ι : Type*} (A : ι → Type*) [∀ i, Fintype (A i)]
    (i : ι) (h : A i) :
    uniformJointSimplex A i h = (Fintype.card (A i) : ℝ)⁻¹ :=
  rfl

/-- Pointwise evaluation formula for `uniformJointSimplex`. -/
@[simp, grind =]
theorem uniformJointSimplex_apply {ι : Type*} (A : ι → Type*) [∀ i, Fintype (A i)]
    (i : ι) (h : A i) :
    uniformJointSimplex A i h = (Fintype.card (A i) : ℝ)⁻¹ :=
  rfl

/-- When every action set $A_i$ is nonempty, `uniformJointSimplex A` lies in
`JointSimplexInterior A`. -/
theorem uniformJointSimplex_mem_interior {ι : Type*} (A : ι → Type*) [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] :
    uniformJointSimplex A ∈ JointSimplexInterior A := by
  refine ⟨fun i ↦ ⟨fun h ↦ inv_nonneg.mpr (Nat.cast_nonneg _), ?_⟩, fun i h ↦ ?_⟩
  · have hc : (Fintype.card (A i) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp only [uniformJointSimplex_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_inv_cancel₀ hc]
  · have hc : (0 : ℝ) < Fintype.card (A i) := Nat.cast_pos.mpr Fintype.card_pos
    simpa only [uniformJointSimplex_apply] using inv_pos.mpr hc

/-- When every action set $A_i$ is nonempty, `uniformJointSimplex A` lies in `JointSimplex A`. -/
theorem uniformJointSimplex_mem_jointSimplex {ι : Type*} (A : ι → Type*) [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] :
    uniformJointSimplex A ∈ JointSimplex A :=
  jointSimplexInterior_subset A (uniformJointSimplex_mem_interior A)

/-- Nonemptiness of `JointSimplexInterior A` when every action set $A_i$ is nonempty. -/
theorem nonempty_jointSimplexInterior {ι : Type*} (A : ι → Type*) [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] :
    (JointSimplexInterior A).Nonempty :=
  ⟨uniformJointSimplex A, uniformJointSimplex_mem_interior A⟩

/-- Nonemptiness of `JointSimplex A` when every action set $A_i$ is nonempty. -/
theorem nonempty_jointSimplex {ι : Type*} (A : ι → Type*) [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] :
    (JointSimplex A).Nonempty :=
  ⟨uniformJointSimplex A, uniformJointSimplex_mem_jointSimplex A⟩

/-- Embedding of a mixed-strategy profile $\sigma \in \prod_i \Delta(A_i)$ into
$\prod_i \mathbb{R}^{A_i}$ via its weight vectors. -/
def ofStdSimplex {ι : Type*} {A : ι → Type*}
    (σ : ∀ i, Convexity.StdSimplex ℝ (A i)) (i : ι) (h : A i) : ℝ :=
  (σ i).weights h

/-- Definitional equality for `ofStdSimplex`. -/
theorem ofStdSimplex_def {ι : Type*} {A : ι → Type*}
    (σ : ∀ i, Convexity.StdSimplex ℝ (A i)) (i : ι) (h : A i) :
    ofStdSimplex σ i h = (σ i).weights h :=
  rfl

/-- Pointwise evaluation formula for `ofStdSimplex`. -/
@[simp, grind =]
theorem ofStdSimplex_apply {ι : Type*} {A : ι → Type*}
    (σ : ∀ i, Convexity.StdSimplex ℝ (A i)) (i : ι) (h : A i) :
    ofStdSimplex σ i h = (σ i).weights h :=
  rfl

/-- Every embedded mixed-strategy profile `ofStdSimplex σ` belongs to `JointSimplex A`. -/
theorem ofStdSimplex_mem_jointSimplex {ι : Type*} {A : ι → Type*} [∀ i, Fintype (A i)]
    (σ : ∀ i, Convexity.StdSimplex ℝ (A i)) :
    ofStdSimplex σ ∈ JointSimplex A :=
  fun i ↦ ⟨fun h ↦ (σ i).weights_nonneg h, (σ i).total_of_fintype⟩

/-- The embedding of the profile of barycenters coincides with `uniformJointSimplex A`. -/
@[simp]
theorem ofStdSimplex_barycenter_eq {ι : Type*} (A : ι → Type*) [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] :
    ofStdSimplex (fun i ↦ (Convexity.StdSimplex.barycenter : Convexity.StdSimplex ℝ (A i))) =
      uniformJointSimplex A := by
  ext i h
  simp [Convexity.StdSimplex.weights_barycenter_apply]

/-- Every point `x ∈ JointSimplex A` arises as `ofStdSimplex σ` for a unique profile
`σ : ∀ i, Convexity.StdSimplex ℝ (A i)`. -/
theorem exists_stdSimplex_eq_of_mem_jointSimplex {ι : Type*} {A : ι → Type*} [∀ i, Fintype (A i)]
    {x : ∀ i, A i → ℝ} (hx : x ∈ JointSimplex A) :
    ∃ σ : ∀ i, Convexity.StdSimplex ℝ (A i), ofStdSimplex σ = x := by
  have hx' : ∀ i, x i ∈ Set.range fun s : Convexity.StdSimplex ℝ (A i) ↦ (⇑s.weights : A i → ℝ) :=
    fun i ↦ Convexity.StdSimplex.mem_range_toFun_comp_weights_iff.mpr (hx i)
  choose σ hσ using hx'
  exact ⟨σ, funext hσ⟩

end JointSimplex

/-! ### 2. Replicator–mutator vector field -/

section RMDField

/-- The continuous-time replicator–mutator vector field on $\prod_{i \in \iota} \mathbb{R}^{A_i}$
with mutation rates $M_i$, target mutation distributions $c_i \in \mathbb{R}^{A_i}$, and fitness
functionals $f$:
$$F_i(x)_h = x_i(h)\Bigl(f_i(x)(h) - \sum_{k \in A_i} x_i(k) f_i(x)(k)\Bigr)
  + M_i\bigl(c_i(h) - x_i(h)\bigr).$$ -/
def rmdField {ι : Type*} {A : ι → Type*} [∀ i, Fintype (A i)]
    (M : ι → ℝ) (c : ∀ i, A i → ℝ) (f : (∀ i, A i → ℝ) → ∀ i, A i → ℝ)
    (x : ∀ i, A i → ℝ) (i : ι) (h : A i) : ℝ :=
  x i h * (f x i h - ∑ k, x i k * f x i k) + M i * (c i h - x i h)

/-- Definitional equality for `rmdField`. -/
theorem rmdField_def {ι : Type*} {A : ι → Type*} [∀ i, Fintype (A i)]
    (M : ι → ℝ) (c : ∀ i, A i → ℝ) (f : (∀ i, A i → ℝ) → ∀ i, A i → ℝ)
    (x : ∀ i, A i → ℝ) (i : ι) (h : A i) :
    rmdField M c f x i h = x i h * (f x i h - ∑ k, x i k * f x i k) + M i * (c i h - x i h) :=
  rfl

/-- Pointwise evaluation formula for `rmdField`. -/
@[simp, grind =]
theorem rmdField_apply {ι : Type*} {A : ι → Type*} [∀ i, Fintype (A i)]
    {M : ι → ℝ} {c : ∀ i, A i → ℝ} {f : (∀ i, A i → ℝ) → ∀ i, A i → ℝ}
    {x : ∀ i, A i → ℝ} {i : ι} {h : A i} :
    rmdField M c f x i h = x i h * (f x i h - ∑ k, x i k * f x i k) + M i * (c i h - x i h) :=
  rfl

/-- On states and target distributions with unit mass for player $i$, the coordinate sum of
`rmdField M c f x i` vanishes. -/
theorem sum_rmdField_eq_zero {ι : Type*} {A : ι → Type*} [∀ i, Fintype (A i)]
    (M : ι → ℝ) {c : ∀ i, A i → ℝ} (f : (∀ i, A i → ℝ) → ∀ i, A i → ℝ)
    {x : ∀ i, A i → ℝ} {i : ι} (hx : ∑ h, x i h = 1) (hc : ∑ h, c i h = 1) :
    ∑ h, rmdField M c f x i h = 0 := by
  simp only [rmdField_apply, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum, hx, hc, one_mul, sub_self, add_zero]

/-- Forward-Euler simplex invariance: for $x, c \in \mathrm{JointSimplex}\,A$, nonnegative mutation
rates $M_i \ge 0$, bounded fitness $|f_i(x)_h| \le B$, and step size $\theta \ge 0$ satisfying
$\theta (2 B + M_i) \le 1$ for every $i$, the Euler iterate $x + \theta \cdot \mathrm{rmdField}(x)$
remains in `JointSimplex A`. -/
theorem add_smul_rmdField_mem_jointSimplex {ι : Type*} {A : ι → Type*} [∀ i, Fintype (A i)]
    {M : ι → ℝ} {c : ∀ i, A i → ℝ} {f : (∀ i, A i → ℝ) → ∀ i, A i → ℝ}
    {x : ∀ i, A i → ℝ} {B θ : ℝ}
    (hx : x ∈ JointSimplex A) (hc : c ∈ JointSimplex A) (hM : ∀ i, 0 ≤ M i)
    (hfB : ∀ i h, |f x i h| ≤ B) (hθ0 : 0 ≤ θ) (hθ1 : ∀ i, θ * (2 * B + M i) ≤ 1) :
    x + θ • rmdField M c f x ∈ JointSimplex A := by
  intro i
  refine ⟨fun h ↦ ?_, ?_⟩
  · have havg_abs : |∑ k, x i k * f x i k| ≤ B := by
      calc
        |∑ k, x i k * f x i k| ≤ ∑ k, |x i k * f x i k| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ k, x i k * |f x i k| := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (JointSimplex.nonneg hx i k)]
        _ ≤ ∑ k, x i k * B := Finset.sum_le_sum fun k _ ↦
          mul_le_mul_of_nonneg_left (hfB i k) (JointSimplex.nonneg hx i k)
        _ = B := by rw [← Finset.sum_mul, JointSimplex.sum_eq_one hx i, one_mul]
    have hdiff_ge : -2 * B ≤ f x i h - ∑ k, x i k * f x i k := by
      have h1 := (abs_le.mp (hfB i h)).1
      have h2 := (abs_le.mp havg_abs).2
      linarith
    have hcoeff : 0 ≤ 1 + θ * (f x i h - ∑ k, x i k * f x i k) - θ * M i := by
      have hmul : θ * (-2 * B) ≤ θ * (f x i h - ∑ k, x i k * f x i k) :=
        mul_le_mul_of_nonneg_left hdiff_ge hθ0
      linarith [hθ1 i]
    have hrew : (x + θ • rmdField M c f x) i h =
        x i h * (1 + θ * (f x i h - ∑ k, x i k * f x i k) - θ * M i) + θ * M i * c i h := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, rmdField_apply]
      ring
    rw [hrew]
    exact add_nonneg (mul_nonneg (JointSimplex.nonneg hx i h) hcoeff)
      (mul_nonneg (mul_nonneg hθ0 (hM i)) (JointSimplex.nonneg hc i h))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      sum_rmdField_eq_zero M f (JointSimplex.sum_eq_one hx i) (JointSimplex.sum_eq_one hc i),
      JointSimplex.sum_eq_one hx i]
    ring

end RMDField

/-! ### 3. Expected payoff fitness and payoff-shift invariance -/

section ExpectedPayoffFitness

/-- Expected payoff fitness functional $f_i(x)_h = U_i(x_{-i}, e_h)$ induced by a finite
strategic-form game $u : \prod_i A_i \to \mathbb{R}^\iota$. -/
noncomputable def expectedPayoffFitness {ι : Type*} [Fintype ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] (u : ι → (∀ j, A j) → ℝ) (x : ∀ i, A i → ℝ) (i : ι) (h : A i) : ℝ :=
  let _ : DecidableEq ι := Classical.decEq ι
  let _ : DecidableEq (A i) := Classical.decEq (A i)
  multilinearPayoff u i (Function.update x i (Pi.single h 1))

/-- Explicit definition of `expectedPayoffFitness` using any decidable equality instances. -/
theorem expectedPayoffFitness_def {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] (u : ι → (∀ j, A j) → ℝ)
    (x : ∀ i, A i → ℝ) (i : ι) (h : A i) :
    expectedPayoffFitness u x i h =
      multilinearPayoff u i (Function.update x i (Pi.single h 1)) := by
  dsimp only [expectedPayoffFitness]
  congr 1
  ext j k
  by_cases hji : j = i
  · subst hji
    simp [Pi.single_apply]
  · simp [hji]

/-- Pointwise evaluation formula for `expectedPayoffFitness`. -/
@[grind =]
theorem expectedPayoffFitness_apply {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] {u : ι → (∀ j, A j) → ℝ}
    {x : ∀ i, A i → ℝ} {i : ι} {h : A i} :
    expectedPayoffFitness u x i h = multilinearPayoff u i (Function.update x i (Pi.single h 1)) :=
  expectedPayoffFitness_def u x i h

/-- Fiber sum expansion of `expectedPayoffFitness u x i h` over opponent pure action profiles
with $a_i = h$. -/
theorem expectedPayoffFitness_eq_sum_filter {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] (u : ι → (∀ j, A j) → ℝ)
    (x : ∀ i, A i → ℝ) (i : ι) (h : A i) :
    expectedPayoffFitness u x i h =
      ∑ a : (∀ j, A j) with a i = h, (∏ j ∈ Finset.univ.erase i, x j (a j)) * u i a := by
  rw [expectedPayoffFitness_apply, multilinearPayoff_apply]
  have hfilter :
      (∑ a : (∀ j, A j), (∏ j, Function.update x i (Pi.single h (1 : ℝ)) j (a j)) * u i a) =
        ∑ a : (∀ j, A j) with a i = h,
          (∏ j, Function.update x i (Pi.single h (1 : ℝ)) j (a j)) * u i a := by
    refine (Finset.sum_subset (Finset.filter_subset _ Finset.univ) fun a _ ha ↦ ?_).symm
    have hne : a i ≠ h := fun hah ↦ ha (Finset.mem_filter.mpr ⟨Finset.mem_univ a, hah⟩)
    have h0 : ∏ j, Function.update x i (Pi.single h (1 : ℝ)) j (a j) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i)
        (by simp [Function.update_self, Pi.single_eq_of_ne hne])
    rw [h0, zero_mul]
  rw [hfilter]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have hah : a i = h := (Finset.mem_filter.mp ha).2
  congr 1
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  simp only [Function.update_self, hah, Pi.single_eq_same, one_mul]
  exact Finset.prod_congr rfl fun j hj ↦ by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

/-- Unilateral weighting of `expectedPayoffFitness u x i` by $v \in \mathbb{R}^{A_i}$ recovers the
multilinear payoff `multilinearPayoff u i (Function.update x i v)`. -/
theorem sum_mul_expectedPayoffFitness_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] (u : ι → (∀ j, A j) → ℝ) (x : ∀ i, A i → ℝ)
    (i : ι) (v : A i → ℝ) :
    ∑ h, v h * expectedPayoffFitness u x i h = multilinearPayoff u i (Function.update x i v) := by
  classical
  simp_rw [expectedPayoffFitness_apply]
  exact (multilinearPayoff_update_eq_sum u i x v).symm

/-- Weighting `expectedPayoffFitness u x i` by $x_i$ recovers player $i$'s multilinear expected
payoff `multilinearPayoff u i x`. -/
theorem sum_self_mul_expectedPayoffFitness_eq {ι : Type*} [Fintype ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] (u : ι → (∀ j, A j) → ℝ)
    (x : ∀ i, A i → ℝ) (i : ι) :
    ∑ h, x i h * expectedPayoffFitness u x i h = multilinearPayoff u i x := by
  classical
  simpa only [Function.update_eq_self] using sum_mul_expectedPayoffFitness_eq u x i (x i)

/-- Compatibility between `expectedPayoffFitness` on `ofStdSimplex σ` and unilateral pure
deviations in `mixedPayoff`. -/
theorem expectedPayoffFitness_ofStdSimplex {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] (u : ι → (∀ j, A j) → ℝ)
    (σ : ∀ i, Convexity.StdSimplex ℝ (A i)) (i : ι) (h : A i) :
    expectedPayoffFitness u (ofStdSimplex σ) i h =
      mixedPayoff u i (Function.update σ i (.single h)) := by
  classical
  rw [expectedPayoffFitness_apply, mixedPayoff_eq_multilinearPayoff]
  congr 1
  ext j b
  by_cases hji : j = i
  · subst hji
    simp [Convexity.StdSimplex.weights_single, Finsupp.single_apply, Pi.single_apply]
  · simp [hji]

/-- Continuity of `expectedPayoffFitness u` on $\prod_{i \in \iota} \mathbb{R}^{A_i}$. -/
@[fun_prop]
theorem continuous_expectedPayoffFitness {ι : Type*} [Fintype ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] (u : ι → (∀ j, A j) → ℝ) :
    Continuous (expectedPayoffFitness u) := by
  classical
  refine continuous_pi fun i ↦ continuous_pi fun h ↦ ?_
  have heq : (fun x : ∀ j, A j → ℝ ↦ expectedPayoffFitness u x i h) =
      fun x ↦ multilinearPayoff u i (Function.update x i (Pi.single h 1)) :=
    funext fun x ↦ expectedPayoffFitness_apply
  rw [heq]
  refine (continuous_multilinearPayoff u i).comp (continuous_pi fun j ↦ ?_)
  by_cases hji : j = i
  · subst hji
    simp_rw [Function.update_self]
    exact continuous_const
  · simp_rw [Function.update_of_ne hji]
    exact continuous_apply j

/-- Uniform payoff bound for `expectedPayoffFitness u` on `JointSimplex A`. -/
theorem bounded_expectedPayoffFitness {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] (u : ι → (∀ j, A j) → ℝ) {x : ∀ i, A i → ℝ}
    (hx : x ∈ JointSimplex A) (i : ι) (h : A i) :
    |expectedPayoffFitness u x i h| ≤ ∑ a : (∀ j, A j), |u i a| := by
  classical
  rw [expectedPayoffFitness_eq_sum_filter]
  calc
    |∑ a : (∀ j, A j) with a i = h, (∏ j ∈ Finset.univ.erase i, x j (a j)) * u i a|
      ≤ ∑ a : (∀ j, A j) with a i = h, |(∏ j ∈ Finset.univ.erase i, x j (a j)) * u i a| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a : (∀ j, A j) with a i = h, |u i a| := by
        refine Finset.sum_le_sum fun a _ ↦ ?_
        rw [abs_mul]
        have hprod_nn : 0 ≤ ∏ j ∈ Finset.univ.erase i, x j (a j) :=
          Finset.prod_nonneg fun j _ ↦ JointSimplex.nonneg hx j (a j)
        have hprod_le : ∏ j ∈ Finset.univ.erase i, x j (a j) ≤ 1 :=
          Finset.prod_le_one₀ (fun j _ ↦ JointSimplex.nonneg hx j (a j))
            fun j _ ↦ JointSimplex.le_one hx j (a j)
        rw [abs_of_nonneg hprod_nn]
        exact mul_le_of_le_one_left (abs_nonneg _) hprod_le
    _ ≤ ∑ a : (∀ j, A j), |u i a| :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ abs_nonneg _

/-- Telescoping difference bound for finite products of numbers in $[0, 1]$. -/
private lemma abs_prod_sub_prod_le {α : Type*} (s : Finset α) (p q : α → ℝ)
    (hp0 : ∀ j ∈ s, 0 ≤ p j) (hp1 : ∀ j ∈ s, p j ≤ 1)
    (hq0 : ∀ j ∈ s, 0 ≤ q j) (hq1 : ∀ j ∈ s, q j ≤ 1) :
    |∏ j ∈ s, p j - ∏ j ∈ s, q j| ≤ ∑ j ∈ s, |p j - q j| := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s has ih =>
    rw [Finset.prod_cons, Finset.prod_cons, Finset.sum_cons]
    have hsplit : p a * ∏ j ∈ s, p j - q a * ∏ j ∈ s, q j =
        (p a - q a) * ∏ j ∈ s, p j + q a * (∏ j ∈ s, p j - ∏ j ∈ s, q j) := by ring
    rw [hsplit]
    have hp_prod_abs : |∏ j ∈ s, p j| ≤ 1 := by
      rw [abs_of_nonneg (Finset.prod_nonneg fun j hj ↦ hp0 j (Finset.mem_cons_of_mem hj))]
      exact Finset.prod_le_one₀ (fun j hj ↦ hp0 j (Finset.mem_cons_of_mem hj))
        (fun j hj ↦ hp1 j (Finset.mem_cons_of_mem hj))
    have hqa_abs : |q a| ≤ 1 := by
      rw [abs_of_nonneg (hq0 a (Finset.mem_cons_self a s))]
      exact hq1 a (Finset.mem_cons_self a s)
    have hih := ih (fun j hj ↦ hp0 j (Finset.mem_cons_of_mem hj))
      (fun j hj ↦ hp1 j (Finset.mem_cons_of_mem hj))
      (fun j hj ↦ hq0 j (Finset.mem_cons_of_mem hj))
      (fun j hj ↦ hq1 j (Finset.mem_cons_of_mem hj))
    calc
      |(p a - q a) * ∏ j ∈ s, p j + q a * (∏ j ∈ s, p j - ∏ j ∈ s, q j)|
        ≤ |(p a - q a) * ∏ j ∈ s, p j| + |q a * (∏ j ∈ s, p j - ∏ j ∈ s, q j)| :=
          abs_add_le _ _
      _ = |p a - q a| * |∏ j ∈ s, p j| + |q a| * |∏ j ∈ s, p j - ∏ j ∈ s, q j| := by
          rw [abs_mul, abs_mul]
      _ ≤ |p a - q a| * 1 + 1 * ∑ j ∈ s, |p j - q j| :=
          add_le_add (mul_le_mul_of_nonneg_left hp_prod_abs (abs_nonneg _))
            (mul_le_mul hqa_abs hih (abs_nonneg _) zero_le_one)
      _ = |p a - q a| + ∑ j ∈ s, |p j - q j| := by ring

/-- `expectedPayoffFitness u` is globally Lipschitz on `JointSimplex A`. -/
theorem lipschitzOnWith_expectedPayoffFitness {ι : Type*} [Fintype ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] (u : ι → (∀ j, A j) → ℝ) :
    ∃ L : ℝ≥0, LipschitzOnWith L (expectedPayoffFitness u) (JointSimplex A) := by
  classical
  let B : ℝ := ∑ i : ι, ∑ a : (∀ j, A j), |u i a|
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  let L₀ : ℝ := (Fintype.card ι : ℝ) * B
  have hL₀ : 0 ≤ L₀ := mul_nonneg (Nat.cast_nonneg _) hB
  let L : ℝ≥0 := ⟨L₀, hL₀⟩
  refine ⟨L, LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm]
  have hLcoe : (L : ℝ) = L₀ := rfl
  rw [hLcoe]
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg hL₀ (norm_nonneg (x - y)))]
  intro i
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg hL₀ (norm_nonneg (x - y)))]
  intro h
  rw [Pi.sub_apply, Pi.sub_apply, Real.norm_eq_abs, expectedPayoffFitness_eq_sum_filter,
    expectedPayoffFitness_eq_sum_filter, ← Finset.sum_sub_distrib]
  have hterm (a : ∀ j, A j) :
      |(∏ j ∈ Finset.univ.erase i, x j (a j)) * u i a -
          (∏ j ∈ Finset.univ.erase i, y j (a j)) * u i a| ≤
        (Fintype.card ι : ℝ) * |u i a| * ‖x - y‖ := by
    rw [← sub_mul, abs_mul]
    have hprod := abs_prod_sub_prod_le (Finset.univ.erase i) (fun j ↦ x j (a j))
      (fun j ↦ y j (a j)) (fun j _ ↦ JointSimplex.nonneg hx j (a j))
      (fun j _ ↦ JointSimplex.le_one hx j (a j))
      (fun j _ ↦ JointSimplex.nonneg hy j (a j))
      (fun j _ ↦ JointSimplex.le_one hy j (a j))
    have hsum : ∑ j ∈ Finset.univ.erase i, |x j (a j) - y j (a j)| ≤
        (Fintype.card ι : ℝ) * ‖x - y‖ := by
      calc
        ∑ j ∈ Finset.univ.erase i, |x j (a j) - y j (a j)|
          ≤ ∑ _j ∈ Finset.univ.erase i, ‖x - y‖ := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            have h1 : |x j (a j) - y j (a j)| ≤ ‖(x - y) j‖ := by
              simpa only [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm ((x - y) j) (a j)
            exact h1.trans (norm_le_pi_norm (x - y) j)
        _ = ((Finset.univ.erase i).card : ℝ) * ‖x - y‖ := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (Fintype.card ι : ℝ) * ‖x - y‖ := by
            gcongr
            exact_mod_cast (Finset.card_le_univ (Finset.univ.erase i))
    calc
      |∏ j ∈ Finset.univ.erase i, x j (a j) - ∏ j ∈ Finset.univ.erase i, y j (a j)| * |u i a|
        ≤ ((Fintype.card ι : ℝ) * ‖x - y‖) * |u i a| :=
          mul_le_mul_of_nonneg_right (hprod.trans hsum) (abs_nonneg _)
      _ = (Fintype.card ι : ℝ) * |u i a| * ‖x - y‖ := by ring
  calc
    |∑ a : (∀ j, A j) with a i = h,
        ((∏ j ∈ Finset.univ.erase i, x j (a j)) * u i a -
          (∏ j ∈ Finset.univ.erase i, y j (a j)) * u i a)|
      ≤ ∑ a : (∀ j, A j) with a i = h,
          |(∏ j ∈ Finset.univ.erase i, x j (a j)) * u i a -
            (∏ j ∈ Finset.univ.erase i, y j (a j)) * u i a| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a : (∀ j, A j) with a i = h, (Fintype.card ι : ℝ) * |u i a| * ‖x - y‖ :=
        Finset.sum_le_sum fun a _ ↦ hterm a
    _ ≤ ∑ a : (∀ j, A j), (Fintype.card ι : ℝ) * |u i a| * ‖x - y‖ :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ by
          positivity
    _ = (Fintype.card ι : ℝ) * (∑ a : (∀ j, A j), |u i a|) * ‖x - y‖ := by
        simp only [← Finset.sum_mul, ← Finset.mul_sum]
    _ ≤ L₀ * ‖x - y‖ := by
        dsimp only [L₀]
        gcongr
        exact Finset.single_le_sum
          (fun j _ ↦ Finset.sum_nonneg fun a _ ↦ abs_nonneg (u j a))
          (Finset.mem_univ i)

/-- **Payoff-shift invariance** of the replicator–mutator vector field: adding an opponent-only
payoff shift $\varphi_i(a_{-i})$ (represented via `Function.update a i (a₀ i)`) to each player's
utility leaves `rmdField M c (expectedPayoffFitness u) x` unchanged on `JointSimplex A`. -/
theorem rmdField_expectedPayoffFitness_shift {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] (M : ι → ℝ) (c : ∀ i, A i → ℝ)
    (u : ι → (∀ j, A j) → ℝ) (φ : ι → (∀ j, A j) → ℝ) (a₀ : ∀ i, A i)
    {x : ∀ i, A i → ℝ} (hx : x ∈ JointSimplex A) :
    rmdField M c (expectedPayoffFitness (fun i a ↦ u i a + φ i (Function.update a i (a₀ i)))) x =
      rmdField M c (expectedPayoffFitness u) x := by
  classical
  ext i h
  have hshift (k : A i) :
      expectedPayoffFitness (fun i a ↦ u i a + φ i (Function.update a i (a₀ i))) x i k =
        expectedPayoffFitness u x i k +
          expectedPayoffFitness (fun i a ↦ φ i (Function.update a i (a₀ i))) x i (a₀ i) := by
    rw [expectedPayoffFitness_eq_sum_filter, expectedPayoffFitness_eq_sum_filter,
      expectedPayoffFitness_eq_sum_filter]
    simp_rw [mul_add, Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_nbij (fun a ↦ Function.update a i (a₀ i)) ?_ ?_ ?_ ?_
    · intro a _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Function.update_self i (a₀ i) a⟩
    · intro a₁ ha₁ a₂ ha₂ heq
      dsimp only at heq
      have h1 : a₁ i = k := (Finset.mem_filter.mp ha₁).2
      have h2 : a₂ i = k := (Finset.mem_filter.mp ha₂).2
      calc
        a₁ = Function.update (Function.update a₁ i (a₀ i)) i k := by simp [h1]
        _ = Function.update (Function.update a₂ i (a₀ i)) i k := by rw [heq]
        _ = a₂ := by simp [h2]
    · intro a' ha'
      have ha'i : a' i = a₀ i := (Finset.mem_filter.mp ha').2
      refine ⟨Function.update a' i k,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Function.update_self i k a'⟩, ?_⟩
      simp [ha'i]
    · intro a _
      simp only [Function.update_idem]
      congr 1
      exact Finset.prod_congr rfl fun j hj ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  simp only [rmdField_apply]
  have hsum :
      (∑ k, x i k *
          expectedPayoffFitness (fun i a ↦ u i a + φ i (Function.update a i (a₀ i))) x i k) =
        (∑ k, x i k * expectedPayoffFitness u x i k) +
          expectedPayoffFitness (fun i a ↦ φ i (Function.update a i (a₀ i))) x i (a₀ i) := by
    simp_rw [hshift, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
      JointSimplex.sum_eq_one hx i, one_mul]
  rw [hshift h, hsum]
  ring

/-- Constant payoff shifts `u i a + C i` leave `rmdField M c (expectedPayoffFitness u) x`
invariant on `JointSimplex A`. -/
theorem rmdField_expectedPayoffFitness_add_const {ι : Type*} [Fintype ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] (M : ι → ℝ) (c : ∀ i, A i → ℝ)
    (u : ι → (∀ j, A j) → ℝ) (C : ι → ℝ) {x : ∀ i, A i → ℝ} (hx : x ∈ JointSimplex A) :
    rmdField M c (expectedPayoffFitness (fun i a ↦ u i a + C i)) x =
      rmdField M c (expectedPayoffFitness u) x := by
  classical
  let a₀ : ∀ i, A i := fun i ↦ (JointSimplex.nonempty_action hx i).some
  exact rmdField_expectedPayoffFitness_shift M c u (fun i _ ↦ C i) a₀ hx

end ExpectedPayoffFitness

/-! ### 4. Replicator–mutator equilibria and zero-mutation Nash correspondence -/

section RMDEquilibrium

/-- State $x \in \prod_{i \in \iota} \mathbb{R}^{A_i}$ is a **replicator–mutator equilibrium**
for mutation parameters $(M, c)$ and fitness map $f$ if $x \in \mathrm{JointSimplex}\,A$ and
$\mathrm{rmdField}\,M\,c\,f\,x = 0$. -/
def IsRMDEquilibrium {ι : Type*} {A : ι → Type*} [∀ i, Fintype (A i)]
    (M : ι → ℝ) (c : ∀ i, A i → ℝ) (f : (∀ i, A i → ℝ) → ∀ i, A i → ℝ)
    (x : ∀ i, A i → ℝ) : Prop :=
  x ∈ JointSimplex A ∧ rmdField M c f x = 0

/-- Definitional equality for `IsRMDEquilibrium`. -/
theorem isRMDEquilibrium_def {ι : Type*} {A : ι → Type*} [∀ i, Fintype (A i)]
    (M : ι → ℝ) (c : ∀ i, A i → ℝ) (f : (∀ i, A i → ℝ) → ∀ i, A i → ℝ)
    (x : ∀ i, A i → ℝ) :
    IsRMDEquilibrium M c f x = (x ∈ JointSimplex A ∧ rmdField M c f x = 0) :=
  rfl

/-- Logical characterization of `IsRMDEquilibrium`. -/
@[grind =]
theorem isRMDEquilibrium_iff {ι : Type*} {A : ι → Type*} [∀ i, Fintype (A i)]
    {M : ι → ℝ} {c : ∀ i, A i → ℝ} {f : (∀ i, A i → ℝ) → ∀ i, A i → ℝ}
    {x : ∀ i, A i → ℝ} :
    IsRMDEquilibrium M c f x ↔ x ∈ JointSimplex A ∧ rmdField M c f x = 0 :=
  Iff.rfl

/-- Every replicator–mutator equilibrium belongs to `JointSimplex A`. -/
theorem IsRMDEquilibrium.mem_jointSimplex {ι : Type*} {A : ι → Type*} [∀ i, Fintype (A i)]
    {M : ι → ℝ} {c : ∀ i, A i → ℝ} {f : (∀ i, A i → ℝ) → ∀ i, A i → ℝ}
    {x : ∀ i, A i → ℝ} (hx : IsRMDEquilibrium M c f x) : x ∈ JointSimplex A :=
  hx.1

/-- The replicator–mutator vector field vanishes at every replicator–mutator equilibrium. -/
theorem IsRMDEquilibrium.rmdField_eq_zero {ι : Type*} {A : ι → Type*} [∀ i, Fintype (A i)]
    {M : ι → ℝ} {c : ∀ i, A i → ℝ} {f : (∀ i, A i → ℝ) → ∀ i, A i → ℝ}
    {x : ∀ i, A i → ℝ} (hx : IsRMDEquilibrium M c f x) : rmdField M c f x = 0 :=
  hx.2

/-- Coordinatewise zero equation at a replicator–mutator equilibrium. -/
theorem IsRMDEquilibrium.rmdField_apply_eq_zero {ι : Type*} {A : ι → Type*} [∀ i, Fintype (A i)]
    {M : ι → ℝ} {c : ∀ i, A i → ℝ} {f : (∀ i, A i → ℝ) → ∀ i, A i → ℝ}
    {x : ∀ i, A i → ℝ} (hx : IsRMDEquilibrium M c f x) (i : ι) (h : A i) :
    rmdField M c f x i h = 0 :=
  congrFun (congrFun hx.2 i) h

/-- When every player has positive mutation rate $M_i > 0$ and
$c \in \mathrm{JointSimplexInterior}\,A$, every replicator–mutator equilibrium lies strictly in
`JointSimplexInterior A`. -/
theorem IsRMDEquilibrium.mem_jointSimplexInterior {ι : Type*} {A : ι → Type*} [∀ i, Fintype (A i)]
    {M : ι → ℝ} {c : ∀ i, A i → ℝ} {f : (∀ i, A i → ℝ) → ∀ i, A i → ℝ}
    {x : ∀ i, A i → ℝ} (hx : IsRMDEquilibrium M c f x) (hM : ∀ i, 0 < M i)
    (hc : c ∈ JointSimplexInterior A) :
    x ∈ JointSimplexInterior A := by
  refine ⟨hx.1, fun i h ↦ ?_⟩
  by_contra hle
  have hx0 : x i h = 0 := le_antisymm (not_lt.mp hle) (JointSimplex.nonneg hx.1 i h)
  have heq := hx.rmdField_apply_eq_zero i h
  simp only [rmdField_apply, hx0, zero_mul, sub_zero, zero_add] at heq
  have hpos : 0 < M i * c i h := mul_pos (hM i) (JointSimplexInterior.pos hc i h)
  linarith

/-- Quantitative coordinate lower bound at an equilibrium when $|f_i(x)_h| \le B$:
$M_i c_i(h) \le x_i(h)(2B + M_i)$. -/
theorem IsRMDEquilibrium.mul_le_coord_mul_bound {ι : Type*} {A : ι → Type*} [∀ i, Fintype (A i)]
    {M : ι → ℝ} {c : ∀ i, A i → ℝ} {f : (∀ i, A i → ℝ) → ∀ i, A i → ℝ}
    {x : ∀ i, A i → ℝ} {B : ℝ} (hx : IsRMDEquilibrium M c f x) (hfB : ∀ i h, |f x i h| ≤ B)
    (i : ι) (h : A i) :
    M i * c i h ≤ x i h * (2 * B + M i) := by
  have havg : |∑ k, x i k * f x i k| ≤ B := by
    calc
      |∑ k, x i k * f x i k| ≤ ∑ k, |x i k * f x i k| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ k, x i k * |f x i k| := Finset.sum_congr rfl fun k _ ↦ by
        rw [abs_mul, abs_of_nonneg (JointSimplex.nonneg hx.1 i k)]
      _ ≤ ∑ k, x i k * B := Finset.sum_le_sum fun k _ ↦
        mul_le_mul_of_nonneg_left (hfB i k) (JointSimplex.nonneg hx.1 i k)
      _ = B := by rw [← Finset.sum_mul, JointSimplex.sum_eq_one hx.1 i, one_mul]
  have hle : ∑ k, x i k * f x i k - f x i h ≤ 2 * B := by
    linarith [(abs_le.mp (hfB i h)).1, (abs_le.mp havg).2]
  have heq := hx.rmdField_apply_eq_zero i h
  simp only [rmdField_apply] at heq
  have hM_eq : M i * c i h = x i h * (∑ k, x i k * f x i k - f x i h + M i) := by linarith
  rw [hM_eq]
  exact mul_le_mul_of_nonneg_left (by linarith) (JointSimplex.nonneg hx.1 i h)

/-- Every mixed-strategy Nash equilibrium embeds via `ofStdSimplex` as a zero-mutation
replicator–mutator equilibrium. -/
theorem isRMDEquilibrium_zero_of_isMixedNashEquilibrium {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] {u : ι → (∀ j, A j) → ℝ}
    {σ : ∀ i, Convexity.StdSimplex ℝ (A i)} (hσ : IsMixedNashEquilibrium u σ)
    (c : ∀ i, A i → ℝ) :
    IsRMDEquilibrium (fun _ ↦ 0) c (expectedPayoffFitness u) (ofStdSimplex σ) := by
  refine ⟨ofStdSimplex_mem_jointSimplex σ, ?_⟩
  ext i h
  simp only [rmdField_apply, zero_mul, add_zero, Pi.zero_apply]
  by_cases hh0 : (σ i).weights h = 0
  · simp [ofStdSimplex_apply, hh0]
  · have hpos : 0 < (σ i).weights h := lt_of_le_of_ne ((σ i).weights_nonneg h) (Ne.symm hh0)
    have hind := hσ.mixedPayoff_update_single_eq_of_pos hpos
    have hsum : ∑ k, ofStdSimplex σ i k * expectedPayoffFitness u (ofStdSimplex σ) i k =
        mixedPayoff u i σ := by
      rw [sum_self_mul_expectedPayoffFitness_eq, mixedPayoff_eq_multilinearPayoff]
      rfl
    rw [hsum, expectedPayoffFitness_ofStdSimplex, hind, sub_self, mul_zero]

/-- At zero mutation (`M = 0`), every interior replicator–mutator equilibrium corresponds to a
mixed-strategy Nash equilibrium. -/
theorem isMixedNashEquilibrium_of_isRMDEquilibrium_zero_interior {ι : Type*} [Fintype ι]
    [DecidableEq ι] {A : ι → Type*} [∀ i, Fintype (A i)] {u : ι → (∀ j, A j) → ℝ}
    {c : ∀ i, A i → ℝ} {σ : ∀ i, Convexity.StdSimplex ℝ (A i)}
    (hint : ofStdSimplex σ ∈ JointSimplexInterior A)
    (heq : IsRMDEquilibrium (fun _ ↦ 0) c (expectedPayoffFitness u) (ofStdSimplex σ)) :
    IsMixedNashEquilibrium u σ := by
  rw [isMixedNashEquilibrium_iff_pure]
  intro i h
  have hzero := heq.rmdField_apply_eq_zero i h
  simp only [rmdField_apply, zero_mul, add_zero] at hzero
  rcases mul_eq_zero.mp hzero with hx0 | hdiff
  · exact False.elim ((JointSimplexInterior.pos hint i h).ne' hx0)
  · have hsum : ∑ k, ofStdSimplex σ i k * expectedPayoffFitness u (ofStdSimplex σ) i k =
        mixedPayoff u i σ := by
      rw [sum_self_mul_expectedPayoffFitness_eq, mixedPayoff_eq_multilinearPayoff]
      rfl
    rw [expectedPayoffFitness_ofStdSimplex, hsum, sub_eq_zero] at hdiff
    exact hdiff.le

/-- In Matching Pennies with uniform mutation target `uniformJointSimplex (fun _ ↦ Fin 2)`,
the uniform profile `uniformJointSimplex (fun _ ↦ Fin 2)` is a replicator–mutator equilibrium for
every mutation rate vector $M : \mathrm{Fin}\,2 \to \mathbb{R}$. -/
theorem isRMDEquilibrium_uniform_matchingPennies (M : Fin 2 → ℝ) :
    IsRMDEquilibrium M (uniformJointSimplex (fun _ : Fin 2 ↦ Fin 2))
      (expectedPayoffFitness matchingPenniesPayoff)
      (uniformJointSimplex (fun _ : Fin 2 ↦ Fin 2)) := by
  refine ⟨uniformJointSimplex_mem_jointSimplex _, ?_⟩
  have heq_zero := isRMDEquilibrium_zero_of_isMixedNashEquilibrium
    isMixedNashEquilibrium_barycenter_matchingPennies
    (uniformJointSimplex (fun _ : Fin 2 ↦ Fin 2))
  rw [ofStdSimplex_barycenter_eq] at heq_zero
  ext i h
  have hz := heq_zero.rmdField_apply_eq_zero i h
  simp only [rmdField_apply, zero_mul, add_zero] at hz
  simp only [rmdField_apply, hz, sub_self, mul_zero, add_zero, Pi.zero_apply]

/-- In Matching Pennies with uniform mutation target and positive mutation rate $M_0 > 0$,
the pure strategy profile concentrating on action $0$ is not a replicator–mutator equilibrium. -/
theorem not_isRMDEquilibrium_single_zero_uniform_matchingPennies {M : Fin 2 → ℝ} (hM0 : 0 < M 0) :
    ¬ IsRMDEquilibrium M (uniformJointSimplex (fun _ : Fin 2 ↦ Fin 2))
      (expectedPayoffFitness matchingPenniesPayoff)
      (ofStdSimplex (fun _ : Fin 2 ↦ Convexity.StdSimplex.single (0 : Fin 2))) := by
  intro heq
  have h0 := heq.rmdField_apply_eq_zero 0 1
  have hne : (1 : Fin 2) ≠ 0 := by decide
  simp only [rmdField_apply, ofStdSimplex_apply, Convexity.StdSimplex.weights_single,
    Finsupp.single_apply, hne, ↓reduceIte, zero_mul, sub_zero, zero_add,
    uniformJointSimplex_apply, Fintype.card_fin, Nat.cast_ofNat] at h0
  linarith

/-- Nontrivial positive witness for `IsRMDEquilibrium` on a two-player binary-action game with
strictly positive mutation rate. -/
theorem exists_nontrivial_isRMDEquilibrium :
    ∃ (n m : ℕ) (M : Fin n → ℝ) (c : Fin n → Fin m → ℝ)
      (u : Fin n → (Fin n → Fin m) → ℝ) (x : Fin n → Fin m → ℝ),
      Nontrivial (Fin n) ∧ Nontrivial (Fin m) ∧ (∀ i, 0 < M i) ∧
        c ∈ JointSimplexInterior (fun _ ↦ Fin m) ∧
        IsRMDEquilibrium M c (expectedPayoffFitness u) x :=
  ⟨2, 2, fun _ ↦ 1, uniformJointSimplex _, matchingPenniesPayoff, uniformJointSimplex _,
    inferInstance, inferInstance, fun _ ↦ one_pos, uniformJointSimplex_mem_interior _,
    isRMDEquilibrium_uniform_matchingPennies _⟩

/-- Nontrivial negative witness for `IsRMDEquilibrium` on a two-player binary-action game with
strictly positive mutation rate. -/
theorem exists_nontrivial_not_isRMDEquilibrium :
    ∃ (n m : ℕ) (M : Fin n → ℝ) (c : Fin n → Fin m → ℝ)
      (u : Fin n → (Fin n → Fin m) → ℝ) (x : Fin n → Fin m → ℝ),
      Nontrivial (Fin n) ∧ Nontrivial (Fin m) ∧ (∀ i, 0 < M i) ∧
        c ∈ JointSimplexInterior (fun _ ↦ Fin m) ∧
        x ∈ JointSimplex (fun _ ↦ Fin m) ∧
        ¬ IsRMDEquilibrium M c (expectedPayoffFitness u) x :=
  ⟨2, 2, fun _ ↦ 1, uniformJointSimplex _, matchingPenniesPayoff,
    ofStdSimplex (fun _ : Fin 2 ↦ Convexity.StdSimplex.single (0 : Fin 2)),
    inferInstance, inferInstance, fun _ ↦ one_pos, uniformJointSimplex_mem_interior _,
    ofStdSimplex_mem_jointSimplex _,
    not_isRMDEquilibrium_single_zero_uniform_matchingPennies one_pos⟩

end RMDEquilibrium

end GameTheory

end
