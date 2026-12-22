module

public import PaperLib.NumericalAnalysis.LinearAlgebra.RandomizedSketching
public import Mathlib.Combinatorics.SimpleGraph.Metric

import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Normed.Lp.PiLp.Basic
import TauCeti.Analysis.Normed.Lp.PiLp.Dual
import TauCeti.Analysis.Normed.Lp.PiLp.Lipschitz
import TauCeti.Analysis.Normed.Lp.PiLp.ModuleTopology
import TauCeti.Analysis.Normed.Lp.PiLp.Sign
import TauCeti.Analysis.Normed.Lp.PiLp.Submodule
import TauCeti.Analysis.Normed.Lp.PiLp.Topology

/-!
# Graph-Induced Matrix Bandwidth and Off-Diagonal Decay of Matrix Inverses

For matrices indexed over arbitrary types equipped with vertex-set assignments on an undirected
simple graph `G : SimpleGraph V`, this module develops the algebraic calculus of graph-induced
matrix bandwidth and proves exponential off-diagonal decay of inverses of banded nonsingular real
matrices under standard Lean axioms:

1. **Graph-induced bandwidth and algebraic closure** (`Matrix.HasGraphBandwidth`): monotonicity in
   the bandwidth threshold and graph order; bandwidth `0` of diagonal and identity matrices under
   pairwise-disjoint vertex assignments; closure under zero, addition, negation, subtraction,
   scalar multiplication, finite sums, transposition, conjugate transposition, and reindexed
   submatrix extraction.
2. **Product, power, and minimum graph bandwidth** (`Matrix.HasGraphBandwidth.mul`,
   `Matrix.HasGraphBandwidth.pow`, `Matrix.graphBandwidth`): triangle-inequality subadditivity
   under matrix multiplication and powers (Shin–Anitescu–Zavala 2022), attainment and
   subadditivity of the minimum graph bandwidth `sInf {B | A.HasGraphBandwidth G I J B}`, and
   finite bandwidth existence on finite graphs whenever nonzero entries connect reachable vertices.
3. **Symmetric Gram iteration and Neumann contraction**: invertibility from Euclidean lower bounds,
   singular-value specialization (`Matrix.minSingularValue` and `‖X‖`), symmetry and spectral
   contraction `‖1 - c • (Xᵀ * X)‖ ≤ (σ_max ^ 2 - σ_min ^ 2) / (σ_max ^ 2 + σ_min ^ 2) < 1` at
   `c = 2 / (σ_max ^ 2 + σ_min ^ 2)`, and convergent Neumann representation
   `X⁻¹ = ∑' m : ℕ, c • (M ^ m * Xᵀ)`.
4. **Exponential off-diagonal decay of banded matrix inverses** (Demko–Moss–Smith 1984;
   Shin–Anitescu–Zavala 2022): `ℓ²` operator norm contraction of injective submatrix extraction,
   subblock `ℓ²` operator norm decay bounds, entrywise absolute-value decay bounds, and canonical
   singular-value specializations.
5. **Path-graph witnesses and hypothesis sharpness**: a concrete `Fin 3` path graph (`0 - 1 - 2`),
   an explicit non-symmetric bidiagonal `3 × 3` matrix with dense inverse verifying the decay bound
   strictly at distance `2`, and concrete `3 × 3` sharpness witnesses demonstrating necessity of
   both `HasGraphBandwidth` and `IsUnit` (`0 < σ_min`).

## Main declarations

- `Matrix.HasGraphBandwidth`, `Matrix.hasGraphBandwidth_iff`,
  `Matrix.hasGraphBandwidth_diagonal_of_pairwise_disjoint`,
  `Matrix.hasGraphBandwidth_one_of_pairwise_disjoint`, `Matrix.HasGraphBandwidth.mul`,
  `Matrix.HasGraphBandwidth.pow`.
- `Matrix.graphBandwidth`, `Matrix.hasGraphBandwidth_graphBandwidth`,
  `Matrix.graphBandwidth_le_iff`, `Matrix.exists_hasGraphBandwidth_of_reachable`,
  `Matrix.graphBandwidth_mul_le`.
- `Matrix.isUnit_of_pos_mul_norm_le_toEuclideanLin`,
  `Matrix.minSingularValue_pos_and_norm_toEuclideanLin_bounds_of_isUnit`,
  `Matrix.l2_opNorm_one_sub_two_div_smul_transpose_mul_self_le`,
  `Matrix.summable_gram_neumann_series`, `Matrix.inv_eq_tsum_gram_neumann_series`.
- `Matrix.l2_opNorm_inv_submatrix_le_of_hasGraphBandwidth`,
  `Matrix.l2_opNorm_inv_submatrix_subtype_le_of_hasGraphBandwidth`,
  `Matrix.abs_inv_apply_le_of_hasGraphBandwidth`,
  `Matrix.l2_opNorm_inv_submatrix_le_singularValues_of_hasGraphBandwidth`,
  `Matrix.abs_inv_apply_le_singularValues_of_hasGraphBandwidth`.
- `Matrix.pathGraphFin3`, `Matrix.edist_pathGraphFin3_zero_two`, `Matrix.bidiagDecayWitnessFin3`,
  `Matrix.bidiagDecayWitnessFin3_decay_spec`,
  `Matrix.exists_fin_three_not_hasGraphBandwidth_inv_decay_counterexample`,
  `Matrix.exists_fin_three_not_isUnit_gram_contraction_counterexample`,
  `Matrix.exists_fin_three_hasGraphBandwidth_inv_apply_gt`.

## References

* Lucas Fuentes Valenzuela, Robin Brown, Marco Pavone, *Decentralized Implicit Differentiation*,
  arXiv:2403.01260 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace Matrix

open Function

/-! ### Graph-induced matrix bandwidth and elementary closure -/

section GraphBandwidthBasic

/-- A rectangular matrix `A : Matrix μ ν R` has graph-induced bandwidth `B` with respect to an
undirected graph `G : SimpleGraph V` and row/column vertex-set assignments `I : V → Set μ` and
`J : V → Set ν` if `A i j = 0` whenever `i ∈ I u`, `j ∈ J v`, and `(B : ℕ∞) < G.edist u v`. -/
def HasGraphBandwidth {V μ ν R : Type*} [Zero R] (G : SimpleGraph V) (I : V → Set μ)
    (J : V → Set ν) (A : Matrix μ ν R) (B : ℕ) : Prop :=
  ∀ u v : V, (B : ℕ∞) < G.edist u v → ∀ i ∈ I u, ∀ j ∈ J v, A i j = 0

/-- Definitional expansion of `Matrix.HasGraphBandwidth`. -/
theorem hasGraphBandwidth_def {V μ ν R : Type*} [Zero R] (G : SimpleGraph V) (I : V → Set μ)
    (J : V → Set ν) (A : Matrix μ ν R) (B : ℕ) :
    A.HasGraphBandwidth G I J B =
      (∀ u v : V, (B : ℕ∞) < G.edist u v → ∀ i ∈ I u, ∀ j ∈ J v, A i j = 0) := by
  rfl

/-- Logical characterization of `Matrix.HasGraphBandwidth`. -/
@[simp, grind =]
theorem hasGraphBandwidth_iff {V μ ν R : Type*} [Zero R] {G : SimpleGraph V} {I : V → Set μ}
    {J : V → Set ν} {A : Matrix μ ν R} {B : ℕ} :
    A.HasGraphBandwidth G I J B ↔
      ∀ u v : V, (B : ℕ∞) < G.edist u v → ∀ i ∈ I u, ∀ j ∈ J v, A i j = 0 := by
  rfl

/-- Entry vanishing rule for a matrix satisfying `A.HasGraphBandwidth G I J B`. -/
theorem HasGraphBandwidth.eq_zero_of_lt_edist {V μ ν R : Type*} [Zero R] {G : SimpleGraph V}
    {I : V → Set μ} {J : V → Set ν} {A : Matrix μ ν R} {B : ℕ}
    (hA : A.HasGraphBandwidth G I J B) {u v : V} (hd : (B : ℕ∞) < G.edist u v)
    {i : μ} (hi : i ∈ I u) {j : ν} (hj : j ∈ J v) : A i j = 0 :=
  hA u v hd i hi j hj

/-- Graph bandwidth is monotone in the bandwidth parameter `B₁ ≤ B₂`. -/
theorem HasGraphBandwidth.mono {V μ ν R : Type*} [Zero R] {G : SimpleGraph V} {I : V → Set μ}
    {J : V → Set ν} {A : Matrix μ ν R} {B₁ B₂ : ℕ}
    (hA : A.HasGraphBandwidth G I J B₁) (hB : B₁ ≤ B₂) :
    A.HasGraphBandwidth G I J B₂ :=
  fun u v hd i hi j hj ↦ hA u v (lt_of_le_of_lt (Nat.cast_le.mpr hB) hd) i hi j hj

/-- Adding edges to `G` (`G ≤ G'`) decreases graph distances and therefore preserves
`HasGraphBandwidth`. -/
theorem HasGraphBandwidth.mono_graph {V μ ν R : Type*} [Zero R] {G G' : SimpleGraph V}
    {I : V → Set μ} {J : V → Set ν} {A : Matrix μ ν R} {B : ℕ}
    (hG : G ≤ G') (hA : A.HasGraphBandwidth G I J B) :
    A.HasGraphBandwidth G' I J B :=
  fun u v hd i hi j hj ↦ hA u v (hd.trans_le (SimpleGraph.edist_anti hG)) i hi j hj

/-- The zero matrix has `(G, I, J)`-bandwidth `B` for every `B : ℕ`. -/
theorem hasGraphBandwidth_zero {V μ ν R : Type*} [Zero R] (G : SimpleGraph V) (I : V → Set μ)
    (J : V → Set ν) (B : ℕ) : (0 : Matrix μ ν R).HasGraphBandwidth G I J B :=
  fun _ _ _ _ _ _ _ ↦ rfl

/-- When the vertex sets `I : V → Set μ` are pairwise disjoint, every diagonal matrix
`diagonal d` has `(G, I, I)`-bandwidth `0`. -/
theorem hasGraphBandwidth_diagonal_of_pairwise_disjoint {V μ R : Type*} [DecidableEq μ] [Zero R]
    {G : SimpleGraph V} {I : V → Set μ} (hI : Pairwise (Disjoint on I)) (d : μ → R) :
    (diagonal d).HasGraphBandwidth G I I 0 := by
  intro u v hd i hi j hj
  have huv : u ≠ v := fun heq ↦ by simp [heq] at hd
  exact diagonal_apply_ne d ((hI huv).ne_of_mem hi hj)

/-- When the vertex sets `I : V → Set μ` are pairwise disjoint, the identity matrix
`(1 : Matrix μ μ R)` has `(G, I, I)`-bandwidth `0`. -/
theorem hasGraphBandwidth_one_of_pairwise_disjoint {V μ R : Type*} [DecidableEq μ] [Zero R] [One R]
    {G : SimpleGraph V} {I : V → Set μ} (hI : Pairwise (Disjoint on I)) :
    (1 : Matrix μ μ R).HasGraphBandwidth G I I 0 := by
  rw [← diagonal_one]
  exact hasGraphBandwidth_diagonal_of_pairwise_disjoint hI 1

/-- Matrices of `(G, I, J)`-bandwidth `B` are closed under matrix addition. -/
theorem HasGraphBandwidth.add {V μ ν R : Type*} [AddZeroClass R] {G : SimpleGraph V}
    {I : V → Set μ} {J : V → Set ν} {A C : Matrix μ ν R} {B : ℕ}
    (hA : A.HasGraphBandwidth G I J B) (hC : C.HasGraphBandwidth G I J B) :
    (A + C).HasGraphBandwidth G I J B :=
  fun u v hd i hi j hj ↦ by simp [hA u v hd i hi j hj, hC u v hd i hi j hj]

/-- Matrices of `(G, I, J)`-bandwidth `B` are closed under negation. -/
theorem HasGraphBandwidth.neg {V μ ν R : Type*} [NegZeroClass R] {G : SimpleGraph V}
    {I : V → Set μ} {J : V → Set ν} {A : Matrix μ ν R} {B : ℕ}
    (hA : A.HasGraphBandwidth G I J B) : (-A).HasGraphBandwidth G I J B :=
  fun u v hd i hi j hj ↦ by simp [hA u v hd i hi j hj]

/-- Over an involutive negation type with `-0 = 0`, `(-A)` has bandwidth `B` iff `A` does. -/
@[grind =]
theorem hasGraphBandwidth_neg_iff {V μ ν R : Type*} [SubtractionMonoid R] {G : SimpleGraph V}
    {I : V → Set μ} {J : V → Set ν} {A : Matrix μ ν R} {B : ℕ} :
    (-A).HasGraphBandwidth G I J B ↔ A.HasGraphBandwidth G I J B :=
  ⟨fun h ↦ neg_neg A ▸ h.neg, HasGraphBandwidth.neg⟩

/-- Matrices of `(G, I, J)`-bandwidth `B` are closed under matrix subtraction. -/
theorem HasGraphBandwidth.sub {V μ ν R : Type*} [SubNegZeroMonoid R] {G : SimpleGraph V}
    {I : V → Set μ} {J : V → Set ν} {A C : Matrix μ ν R} {B : ℕ}
    (hA : A.HasGraphBandwidth G I J B) (hC : C.HasGraphBandwidth G I J B) :
    (A - C).HasGraphBandwidth G I J B :=
  fun u v hd i hi j hj ↦ by simp [hA u v hd i hi j hj, hC u v hd i hi j hj]

/-- Matrices of `(G, I, J)`-bandwidth `B` are closed under left scalar multiplication. -/
theorem HasGraphBandwidth.smul {V μ ν α R : Type*} [Zero R] [SMulZeroClass α R]
    {G : SimpleGraph V} {I : V → Set μ} {J : V → Set ν} {A : Matrix μ ν R} {B : ℕ}
    (c : α) (hA : A.HasGraphBandwidth G I J B) : (c • A).HasGraphBandwidth G I J B :=
  fun u v hd i hi j hj ↦ by simp [hA u v hd i hi j hj]

/-- Finite sums of matrices of `(G, I, J)`-bandwidth `B` have `(G, I, J)`-bandwidth `B`. -/
theorem HasGraphBandwidth.sum {V μ ν ι R : Type*} [AddCommMonoid R] {G : SimpleGraph V}
    {I : V → Set μ} {J : V → Set ν} {B : ℕ} (s : Finset ι) (F : ι → Matrix μ ν R)
    (hF : ∀ x ∈ s, (F x).HasGraphBandwidth G I J B) :
    (∑ x ∈ s, F x).HasGraphBandwidth G I J B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hF a (Finset.mem_insert_self a s)).add
      (ih fun x hx ↦ hF x (Finset.mem_insert_of_mem hx))

/-- Transposition swaps `(G, I, J)`-bandwidth `B` to `(G, J, I)`-bandwidth `B`. -/
theorem HasGraphBandwidth.transpose {V μ ν R : Type*} [Zero R] {G : SimpleGraph V}
    {I : V → Set μ} {J : V → Set ν} {A : Matrix μ ν R} {B : ℕ}
    (hA : A.HasGraphBandwidth G I J B) : Aᵀ.HasGraphBandwidth G J I B :=
  fun u v hd j hj i hi ↦ hA v u (G.edist_comm ▸ hd) i hi j hj

/-- `Aᵀ` has `(G, J, I)`-bandwidth `B` if and only if `A` has `(G, I, J)`-bandwidth `B`. -/
@[grind =]
theorem hasGraphBandwidth_transpose_iff {V μ ν R : Type*} [Zero R] {G : SimpleGraph V}
    {I : V → Set μ} {J : V → Set ν} {A : Matrix μ ν R} {B : ℕ} :
    Aᵀ.HasGraphBandwidth G J I B ↔ A.HasGraphBandwidth G I J B :=
  ⟨fun h ↦ transpose_transpose A ▸ h.transpose, HasGraphBandwidth.transpose⟩

/-- Conjugate transposition swaps `(G, I, J)`-bandwidth `B` to `(G, J, I)`-bandwidth `B`. -/
theorem HasGraphBandwidth.conjTranspose {V μ ν R : Type*} [AddMonoid R] [StarAddMonoid R]
    {G : SimpleGraph V} {I : V → Set μ} {J : V → Set ν} {A : Matrix μ ν R} {B : ℕ}
    (hA : A.HasGraphBandwidth G I J B) : Aᴴ.HasGraphBandwidth G J I B :=
  fun u v hd j hj i hi ↦ by
    simp [conjTranspose_apply, hA v u (G.edist_comm ▸ hd) i hi j hj]

/-- `Aᴴ` has `(G, J, I)`-bandwidth `B` if and only if `A` has `(G, I, J)`-bandwidth `B`. -/
@[grind =]
theorem hasGraphBandwidth_conjTranspose_iff {V μ ν R : Type*} [AddMonoid R] [StarAddMonoid R]
    {G : SimpleGraph V} {I : V → Set μ} {J : V → Set ν} {A : Matrix μ ν R} {B : ℕ} :
    Aᴴ.HasGraphBandwidth G J I B ↔ A.HasGraphBandwidth G I J B :=
  ⟨fun h ↦ conjTranspose_conjTranspose A ▸ h.conjTranspose, HasGraphBandwidth.conjTranspose⟩

/-- Reindexing a matrix of `(G, I, J)`-bandwidth `B` via `f : μ' → μ` and `g : ν' → ν` yields a
submatrix of `(G, fun u ↦ f ⁻¹' I u, fun v ↦ g ⁻¹' J v)`-bandwidth `B`. -/
theorem HasGraphBandwidth.submatrix {V μ ν μ' ν' R : Type*} [Zero R] {G : SimpleGraph V}
    {I : V → Set μ} {J : V → Set ν} {A : Matrix μ ν R} {B : ℕ}
    (hA : A.HasGraphBandwidth G I J B) (f : μ' → μ) (g : ν' → ν) :
    (A.submatrix f g).HasGraphBandwidth G (fun u ↦ f ⁻¹' I u) (fun v ↦ g ⁻¹' J v) B :=
  fun u v hd a ha b hb ↦ hA u v hd (f a) ha (g b) hb

end GraphBandwidthBasic

/-! ### Product, power, and minimum graph bandwidth algebra -/

section GraphBandwidthAlgebra

/-- **Product bandwidth subadditivity** (Shin–Anitescu–Zavala 2022): when the intermediate vertex
sets `K : V → Set κ` cover `κ`, the product `A * C` of matrices of `(G, I, K)`-bandwidth `B₁` and
`(G, K, J)`-bandwidth `B₂` has `(G, I, J)`-bandwidth `B₁ + B₂`. -/
theorem HasGraphBandwidth.mul {V μ κ ν R : Type*} [Fintype κ] [NonUnitalNonAssocSemiring R]
    {G : SimpleGraph V} {I : V → Set μ} {K : V → Set κ} {J : V → Set ν}
    {A : Matrix μ κ R} {C : Matrix κ ν R} {B₁ B₂ : ℕ}
    (hK : ∀ k : κ, ∃ w : V, k ∈ K w)
    (hA : A.HasGraphBandwidth G I K B₁) (hC : C.HasGraphBandwidth G K J B₂) :
    (A * C).HasGraphBandwidth G I J (B₁ + B₂) := by
  intro u v hd i hi j hj
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  obtain ⟨w, hw⟩ := hK k
  have hsplit : (B₁ : ℕ∞) < G.edist u w ∨ (B₂ : ℕ∞) < G.edist w v := by
    by_contra! hle
    have htri : G.edist u v ≤ ((B₁ + B₂ : ℕ) : ℕ∞) := by
      rw [Nat.cast_add]
      exact G.edist_triangle.trans (add_le_add hle.1 hle.2)
    exact hd.not_ge htri
  rcases hsplit with huw | hwv
  · rw [hA u w huw i hi k hw, zero_mul]
  · rw [hC w v hwv k hw j hj, mul_zero]

/-- **Power bandwidth bound**: when `I : V → Set μ` consists of pairwise disjoint sets covering
`μ`, `A.HasGraphBandwidth G I I B` implies `(A ^ m).HasGraphBandwidth G I I (m * B)` for all
`m : ℕ`. -/
theorem HasGraphBandwidth.pow {V μ R : Type*} [Fintype μ] [DecidableEq μ] [Semiring R]
    {G : SimpleGraph V} {I : V → Set μ} {A : Matrix μ μ R} {B : ℕ}
    (hdisj : Pairwise (Disjoint on I)) (hcov : ∀ i : μ, ∃ u : V, i ∈ I u)
    (hA : A.HasGraphBandwidth G I I B) (m : ℕ) :
    (A ^ m).HasGraphBandwidth G I I (m * B) := by
  induction m with
  | zero =>
    simpa only [pow_zero, zero_mul] using hasGraphBandwidth_one_of_pairwise_disjoint hdisj
  | succ m ih =>
    rw [pow_succ, Nat.succ_mul]
    exact ih.mul hcov hA

/-- The minimum `(G, I, J)`-bandwidth `sInf {B : ℕ | A.HasGraphBandwidth G I J B}` of a matrix `A`
(taking the natural-number totalization value `0` when no finite bandwidth exists). -/
noncomputable def graphBandwidth {V μ ν R : Type*} [Zero R] (G : SimpleGraph V)
    (I : V → Set μ) (J : V → Set ν) (A : Matrix μ ν R) : ℕ :=
  sInf {B : ℕ | A.HasGraphBandwidth G I J B}

/-- Definitional expansion of `Matrix.graphBandwidth`. -/
theorem graphBandwidth_def {V μ ν R : Type*} [Zero R] (G : SimpleGraph V)
    (I : V → Set μ) (J : V → Set ν) (A : Matrix μ ν R) :
    A.graphBandwidth G I J = sInf {B : ℕ | A.HasGraphBandwidth G I J B} := by
  rfl

/-- Whenever `A` admits at least one finite `(G, I, J)`-bandwidth, `A` attains its minimum
bandwidth `A.graphBandwidth G I J`. -/
theorem hasGraphBandwidth_graphBandwidth {V μ ν R : Type*} [Zero R] {G : SimpleGraph V}
    {I : V → Set μ} {J : V → Set ν} {A : Matrix μ ν R}
    (h : ∃ B : ℕ, A.HasGraphBandwidth G I J B) :
    A.HasGraphBandwidth G I J (A.graphBandwidth G I J) := by
  obtain ⟨B, hB⟩ := h
  exact Nat.sInf_mem (s := {B : ℕ | A.HasGraphBandwidth G I J B}) ⟨B, hB⟩

/-- Every valid `(G, I, J)`-bandwidth `B` of `A` bounds `A.graphBandwidth G I J` from above. -/
theorem graphBandwidth_le {V μ ν R : Type*} [Zero R] {G : SimpleGraph V}
    {I : V → Set μ} {J : V → Set ν} {A : Matrix μ ν R} {B : ℕ}
    (h : A.HasGraphBandwidth G I J B) : A.graphBandwidth G I J ≤ B :=
  Nat.sInf_le h

/-- Under existence of a finite bandwidth, `A.graphBandwidth G I J ≤ B` characterizes
`A.HasGraphBandwidth G I J B`. -/
theorem graphBandwidth_le_iff {V μ ν R : Type*} [Zero R] {G : SimpleGraph V}
    {I : V → Set μ} {J : V → Set ν} {A : Matrix μ ν R}
    (h : ∃ B : ℕ, A.HasGraphBandwidth G I J B) {B : ℕ} :
    A.graphBandwidth G I J ≤ B ↔ A.HasGraphBandwidth G I J B :=
  ⟨fun hle ↦ (hasGraphBandwidth_graphBandwidth h).mono hle, graphBandwidth_le⟩

/-- The minimum graph bandwidth of the zero matrix is `0`. -/
@[simp, grind =]
theorem graphBandwidth_zero {V μ ν R : Type*} [Zero R] (G : SimpleGraph V)
    (I : V → Set μ) (J : V → Set ν) :
    (0 : Matrix μ ν R).graphBandwidth G I J = 0 :=
  Nat.le_zero.mp (graphBandwidth_le (hasGraphBandwidth_zero G I J 0))

/-- When `I : V → Set μ` is pairwise disjoint, every diagonal matrix has `graphBandwidth = 0`. -/
theorem graphBandwidth_diagonal_eq_zero_of_pairwise_disjoint {V μ R : Type*} [DecidableEq μ]
    [Zero R] {G : SimpleGraph V} {I : V → Set μ} (hI : Pairwise (Disjoint on I)) (d : μ → R) :
    (diagonal d).graphBandwidth G I I = 0 :=
  Nat.le_zero.mp (graphBandwidth_le (hasGraphBandwidth_diagonal_of_pairwise_disjoint hI d))

/-- When `I : V → Set μ` is pairwise disjoint, `(1 : Matrix μ μ R)` has `graphBandwidth = 0`. -/
theorem graphBandwidth_one_eq_zero_of_pairwise_disjoint {V μ R : Type*} [DecidableEq μ] [Zero R]
    [One R] {G : SimpleGraph V} {I : V → Set μ} (hI : Pairwise (Disjoint on I)) :
    (1 : Matrix μ μ R).graphBandwidth G I I = 0 :=
  Nat.le_zero.mp (graphBandwidth_le (hasGraphBandwidth_one_of_pairwise_disjoint hI))

/-- On a finite vertex set `V`, if every nonzero entry `A i j ≠ 0` (`i ∈ I u`, `j ∈ J v`) connects
vertices `u` and `v` in the same connected component (`G.Reachable u v`), then `A` admits a finite
`(G, I, J)`-bandwidth. -/
theorem exists_hasGraphBandwidth_of_reachable {V μ ν R : Type*} [Finite V] [Zero R]
    {G : SimpleGraph V} {I : V → Set μ} {J : V → Set ν} {A : Matrix μ ν R}
    (hr : ∀ u v : V, ∀ i ∈ I u, ∀ j ∈ J v, A i j ≠ 0 → G.Reachable u v) :
    ∃ B : ℕ, A.HasGraphBandwidth G I J B := by
  let _ : Fintype V := Fintype.ofFinite V
  refine ⟨Finset.univ.sup fun p : V × V ↦ G.dist p.1 p.2, fun u v hd i hi j hj ↦ ?_⟩
  by_contra hne
  have hreach : G.Reachable u v := hr u v i hi j hj hne
  have hdist : G.dist u v ≤ Finset.univ.sup fun p : V × V ↦ G.dist p.1 p.2 :=
    Finset.le_sup (f := fun p : V × V ↦ G.dist p.1 p.2) (Finset.mem_univ (u, v))
  have hedist : G.edist u v ≤ ↑(Finset.univ.sup fun p : V × V ↦ G.dist p.1 p.2) := by
    rw [← hreach.coe_dist_eq_edist]
    exact Nat.cast_le.mpr hdist
  exact hd.not_ge hedist

/-- On a finite connected graph `G`, every matrix `A` admits a finite `(G, I, J)`-bandwidth. -/
theorem exists_hasGraphBandwidth_of_connected {V μ ν R : Type*} [Finite V] [Zero R]
    {G : SimpleGraph V} (hconn : G.Connected) (I : V → Set μ) (J : V → Set ν)
    (A : Matrix μ ν R) : ∃ B : ℕ, A.HasGraphBandwidth G I J B :=
  exists_hasGraphBandwidth_of_reachable fun u v _ _ _ _ _ ↦ hconn u v

/-- **Subadditivity of minimum graph bandwidth under matrix multiplication**. -/
theorem graphBandwidth_mul_le {V μ κ ν R : Type*} [Fintype κ] [NonUnitalNonAssocSemiring R]
    {G : SimpleGraph V} {I : V → Set μ} {K : V → Set κ} {J : V → Set ν}
    {A : Matrix μ κ R} {C : Matrix κ ν R}
    (hK : ∀ k : κ, ∃ w : V, k ∈ K w)
    (hA : ∃ B : ℕ, A.HasGraphBandwidth G I K B)
    (hC : ∃ B : ℕ, C.HasGraphBandwidth G K J B) :
    (A * C).graphBandwidth G I J ≤ A.graphBandwidth G I K + C.graphBandwidth G K J :=
  graphBandwidth_le
    ((hasGraphBandwidth_graphBandwidth hA).mul hK (hasGraphBandwidth_graphBandwidth hC))

/-- **Minimum graph bandwidth bound for matrix powers**. -/
theorem graphBandwidth_pow_le {V μ R : Type*} [Fintype μ] [DecidableEq μ] [Semiring R]
    {G : SimpleGraph V} {I : V → Set μ} {A : Matrix μ μ R}
    (hdisj : Pairwise (Disjoint on I)) (hcov : ∀ i : μ, ∃ u : V, i ∈ I u)
    (hA : ∃ B : ℕ, A.HasGraphBandwidth G I I B) (m : ℕ) :
    (A ^ m).graphBandwidth G I I ≤ m * A.graphBandwidth G I I :=
  graphBandwidth_le ((hasGraphBandwidth_graphBandwidth hA).pow hdisj hcov m)

end GraphBandwidthAlgebra

/-! ### Symmetric Gram iteration and Neumann contraction -/

section GramNeumannContraction

open scoped Matrix.Norms.L2Operator InnerProductSpace

/-- **Euclidean coercivity implies matrix invertibility**: if `0 < σ_min` and
`σ_min * ‖v‖ ≤ ‖X.toEuclideanLin v‖` for all `v : EuclideanSpace ℝ μ`, then `IsUnit X`. -/
theorem isUnit_of_pos_mul_norm_le_toEuclideanLin {μ : Type*} [Fintype μ] [DecidableEq μ]
    {X : Matrix μ μ ℝ} {σ_min : ℝ} (hmin : 0 < σ_min)
    (hlo : ∀ v : EuclideanSpace ℝ μ, σ_min * ‖v‖ ≤ ‖X.toEuclideanLin v‖) :
    IsUnit X := by
  refine X.mulVec_injective_iff_isUnit.mp fun x y hxy ↦ ?_
  let v : EuclideanSpace ℝ μ := WithLp.toLp 2 (x - y)
  have hXv : X.toEuclideanLin v = 0 := by
    apply WithLp.ofLp_injective 2
    change X *ᵥ (x - y) = 0
    rw [mulVec_sub, hxy, sub_self]
  have hv_le : σ_min * ‖v‖ ≤ 0 := by simpa [hXv] using hlo v
  have hv0 : v = 0 := norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right hv_le hmin)
  exact sub_eq_zero.mp (congr_arg WithLp.ofLp hv0)

/-- An upper Euclidean operator bound `‖X.toEuclideanLin v‖ ≤ σ_max * ‖v‖` (`0 ≤ σ_max`) implies
`‖X‖ ≤ σ_max` in `Matrix.Norms.L2Operator`. -/
theorem l2_opNorm_le_of_norm_toEuclideanLin_le {μ ν 𝕜 : Type*} [RCLike 𝕜] [Fintype μ] [Fintype ν]
    [DecidableEq ν] {X : Matrix μ ν 𝕜} {σ_max : ℝ} (hmax : 0 ≤ σ_max)
    (hhi : ∀ v : EuclideanSpace 𝕜 ν, ‖X.toEuclideanLin v‖ ≤ σ_max * ‖v‖) :
    ‖X‖ ≤ σ_max := by
  rw [l2_opNorm_def]
  exact ContinuousLinearMap.opNorm_le_bound _ hmax hhi

/-- **Extreme singular-value sandwich for nonsingular matrices**: on `[Nonempty μ]`, every
invertible `X : Matrix μ μ ℝ` satisfies `0 < X.minSingularValue`, `X.minSingularValue ≤ ‖X‖`, and
`X.minSingularValue * ‖v‖ ≤ ‖X.toEuclideanLin v‖ ≤ ‖X‖ * ‖v‖` for all `v`. -/
theorem minSingularValue_pos_and_norm_toEuclideanLin_bounds_of_isUnit {μ : Type*} [Fintype μ]
    [DecidableEq μ] [Nonempty μ] {X : Matrix μ μ ℝ} (hX : IsUnit X) :
    0 < X.minSingularValue ∧
      X.minSingularValue ≤ ‖X‖ ∧
      ∀ v : EuclideanSpace ℝ μ,
        X.minSingularValue * ‖v‖ ≤ ‖X.toEuclideanLin v‖ ∧
          ‖X.toEuclideanLin v‖ ≤ ‖X‖ * ‖v‖ := by
  have hinj : Function.Injective X.toEuclideanLin := fun x y hxy ↦
    WithLp.ofLp_injective 2 (X.mulVec_injective_iff_isUnit.mpr hX (congr_arg WithLp.ofLp hxy))
  refine ⟨(X.minSingularValue_pos_iff).mpr ⟨inferInstance, hinj⟩, X.minSingularValue_le_opNorm,
    fun v ↦ ⟨X.minSingularValue_mul_norm_le v, ?_⟩⟩
  have h := X.l2_opNorm_mulVec v.ofLp
  change ‖X.toEuclideanLin v‖ ≤ ‖X‖ * ‖v‖ at h
  exact h

/-- For every real matrix `X : Matrix μ μ ℝ` and scalar `c : ℝ`, the damped Gram iteration matrix
`1 - c • (Xᵀ * X)` is symmetric. -/
theorem isSymm_one_sub_smul_transpose_mul_self {μ : Type*} [Fintype μ] [DecidableEq μ]
    (X : Matrix μ μ ℝ) (c : ℝ) :
    ((1 : Matrix μ μ ℝ) - c • (Xᵀ * X)).IsSymm := by
  rw [IsSymm, transpose_sub, transpose_one, transpose_smul, transpose_mul, transpose_transpose]

/-- For every real matrix `X : Matrix μ μ ℝ` and scalar `c : ℝ`, `1 - c • (Xᵀ * X)` is Hermitian. -/
theorem isHermitian_one_sub_smul_transpose_mul_self {μ : Type*} [Fintype μ] [DecidableEq μ]
    (X : Matrix μ μ ℝ) (c : ℝ) :
    ((1 : Matrix μ μ ℝ) - c • (Xᵀ * X)).IsHermitian := by
  have hsymm := isSymm_one_sub_smul_transpose_mul_self X c
  ext i j
  simpa [conjTranspose_apply] using congr_fun (congr_fun hsymm i) j

/-- **Optimal two-sided Gram operator contraction**: if `0 < σ_min ≤ σ_max` bound
`‖X.toEuclideanLin v‖` below and above on `EuclideanSpace ℝ μ`, then for
`c = 2 / (σ_max ^ 2 + σ_min ^ 2)`, the symmetric Gram iteration matrix `M = 1 - c • (Xᵀ * X)`
satisfies `‖M‖ ≤ (σ_max ^ 2 - σ_min ^ 2) / (σ_max ^ 2 + σ_min ^ 2)` in `Matrix.Norms.L2Operator`. -/
theorem l2_opNorm_one_sub_two_div_smul_transpose_mul_self_le {μ : Type*} [Fintype μ]
    [DecidableEq μ] {X : Matrix μ μ ℝ} {σ_min σ_max : ℝ}
    (hmin : 0 < σ_min) (hle : σ_min ≤ σ_max)
    (hX : ∀ v : EuclideanSpace ℝ μ,
      σ_min * ‖v‖ ≤ ‖X.toEuclideanLin v‖ ∧ ‖X.toEuclideanLin v‖ ≤ σ_max * ‖v‖) :
    ‖(1 : Matrix μ μ ℝ) - (2 / (σ_max ^ 2 + σ_min ^ 2)) • (Xᵀ * X)‖ ≤
      (σ_max ^ 2 - σ_min ^ 2) / (σ_max ^ 2 + σ_min ^ 2) := by
  let c : ℝ := 2 / (σ_max ^ 2 + σ_min ^ 2)
  let q : ℝ := (σ_max ^ 2 - σ_min ^ 2) / (σ_max ^ 2 + σ_min ^ 2)
  let M : Matrix μ μ ℝ := 1 - c • (Xᵀ * X)
  have hmax_pos : 0 < σ_max := hmin.trans_le hle
  have hden_pos : 0 < σ_max ^ 2 + σ_min ^ 2 := by positivity
  have hc_pos : 0 < c := div_pos zero_lt_two hden_pos
  have hsq_le : σ_min ^ 2 ≤ σ_max ^ 2 := sq_le_sq₀ hmin.le hmax_pos.le |>.mpr hle
  have hq_nonneg : 0 ≤ q := div_nonneg (sub_nonneg.mpr hsq_le) hden_pos.le
  have hM_herm : M.IsHermitian := isHermitian_one_sub_smul_transpose_mul_self X c
  change ‖M‖ ≤ q
  rw [hM_herm.l2_opNorm_eq_norm_eigenvalues]
  refine (pi_norm_le_iff_of_nonneg hq_nonneg).mpr fun i ↦ ?_
  let u : EuclideanSpace ℝ μ := hM_herm.eigenvectorBasis i
  have hu_norm : ‖u‖ = 1 := hM_herm.eigenvectorBasis.norm_eq_one i
  have hMu : M.toEuclideanLin u = hM_herm.eigenvalues i • u := by
    apply WithLp.ofLp_injective 2
    simpa [u] using hM_herm.mulVec_eigenvectorBasis i
  have hquad_M : ⟪u, M.toEuclideanLin u⟫_ℝ = hM_herm.eigenvalues i := by
    rw [hMu, real_inner_smul_right, real_inner_self_eq_norm_sq, hu_norm, one_pow, mul_one]
  have hquad_gram : ⟪u, (Xᵀ * X).toEuclideanLin u⟫_ℝ = ‖X.toEuclideanLin u‖ ^ 2 := by
    have h := X.inner_toEuclideanLin_toEuclideanLin (1 : Matrix μ μ ℝ) u
    simpa [toEuclideanLin, toLpLin_one, LinearMap.id_apply, Matrix.mul_one,
      real_inner_self_eq_norm_sq] using h.symm
  have heig_eq : hM_herm.eigenvalues i = 1 - c * ‖X.toEuclideanLin u‖ ^ 2 := by
    rw [← hquad_M]
    have hexp : M.toEuclideanLin u = u - c • (Xᵀ * X).toEuclideanLin u := by
      apply WithLp.ofLp_injective 2
      simp [M]
    rw [hexp, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hu_norm, one_pow,
      hquad_gram]
  have hXu_lo : σ_min ^ 2 ≤ ‖X.toEuclideanLin u‖ ^ 2 := by
    have h := (hX u).1
    rw [hu_norm, mul_one] at h
    exact sq_le_sq₀ hmin.le (norm_nonneg _) |>.mpr h
  have hXu_hi : ‖X.toEuclideanLin u‖ ^ 2 ≤ σ_max ^ 2 := by
    have h := (hX u).2
    rw [hu_norm, mul_one] at h
    exact sq_le_sq₀ (norm_nonneg _) hmax_pos.le |>.mpr h
  rw [Real.norm_eq_abs, abs_le, heig_eq]
  constructor
  · have h1 : -q = 1 - c * σ_max ^ 2 := by
      dsimp [q, c]
      field_simp [hden_pos.ne']
      ring
    rw [h1]
    nlinarith [mul_le_mul_of_nonneg_left hXu_hi hc_pos.le]
  · have h2 : q = 1 - c * σ_min ^ 2 := by
      dsimp [q, c]
      field_simp [hden_pos.ne']
      ring
    rw [h2]
    nlinarith [mul_le_mul_of_nonneg_left hXu_lo hc_pos.le]

/-- Under `0 < σ_min ≤ σ_max`, the damped Gram iteration matrix `1 - c • (Xᵀ * X)` is a strict
contraction (`‖M‖ < 1`) in `Matrix.Norms.L2Operator`. -/
theorem l2_opNorm_one_sub_two_div_smul_transpose_mul_self_lt_one {μ : Type*} [Fintype μ]
    [DecidableEq μ] {X : Matrix μ μ ℝ} {σ_min σ_max : ℝ}
    (hmin : 0 < σ_min) (hle : σ_min ≤ σ_max)
    (hX : ∀ v : EuclideanSpace ℝ μ,
      σ_min * ‖v‖ ≤ ‖X.toEuclideanLin v‖ ∧ ‖X.toEuclideanLin v‖ ≤ σ_max * ‖v‖) :
    ‖(1 : Matrix μ μ ℝ) - (2 / (σ_max ^ 2 + σ_min ^ 2)) • (Xᵀ * X)‖ < 1 := by
  have hden_pos : 0 < σ_max ^ 2 + σ_min ^ 2 := by
    have : 0 < σ_min ^ 2 := sq_pos_of_pos hmin
    positivity
  have hq_lt : (σ_max ^ 2 - σ_min ^ 2) / (σ_max ^ 2 + σ_min ^ 2) < 1 := by
    rw [div_lt_one hden_pos]
    have : 0 < σ_min ^ 2 := sq_pos_of_pos hmin
    linarith
  exact (l2_opNorm_one_sub_two_div_smul_transpose_mul_self_le hmin hle hX).trans_lt hq_lt

/-- **Summability of the damped Gram Neumann series**: under `0 < σ_min ≤ σ_max` and two-sided
Euclidean bounds on `X`, `fun m : ℕ ↦ c • (M ^ m * Xᵀ)` is summable in `Matrix μ μ ℝ`. -/
theorem summable_gram_neumann_series {μ : Type*} [Fintype μ] [DecidableEq μ]
    {X : Matrix μ μ ℝ} {σ_min σ_max : ℝ}
    (hmin : 0 < σ_min) (hle : σ_min ≤ σ_max)
    (hX : ∀ v : EuclideanSpace ℝ μ,
      σ_min * ‖v‖ ≤ ‖X.toEuclideanLin v‖ ∧ ‖X.toEuclideanLin v‖ ≤ σ_max * ‖v‖) :
    let c : ℝ := 2 / (σ_max ^ 2 + σ_min ^ 2)
    let M : Matrix μ μ ℝ := 1 - c • (Xᵀ * X)
    Summable fun m : ℕ ↦ c • (M ^ m * Xᵀ) := by
  dsimp only
  let c : ℝ := 2 / (σ_max ^ 2 + σ_min ^ 2)
  let M : Matrix μ μ ℝ := 1 - c • (Xᵀ * X)
  have hlt : ‖M‖ < 1 := l2_opNorm_one_sub_two_div_smul_transpose_mul_self_lt_one hmin hle hX
  exact (((summable_geometric_of_norm_lt_one hlt).hasSum.mul_right Xᵀ).const_smul c).summable

/-- **Damped Gram Neumann representation of `X⁻¹`**: under `0 < σ_min ≤ σ_max` and two-sided
Euclidean bounds on `X`, `X⁻¹ = ∑' m : ℕ, c • (M ^ m * Xᵀ)` where
`c = 2 / (σ_max ^ 2 + σ_min ^ 2)` and `M = 1 - c • (Xᵀ * X)`. -/
theorem inv_eq_tsum_gram_neumann_series {μ : Type*} [Fintype μ] [DecidableEq μ]
    {X : Matrix μ μ ℝ} {σ_min σ_max : ℝ}
    (hmin : 0 < σ_min) (hle : σ_min ≤ σ_max)
    (hX : ∀ v : EuclideanSpace ℝ μ,
      σ_min * ‖v‖ ≤ ‖X.toEuclideanLin v‖ ∧ ‖X.toEuclideanLin v‖ ≤ σ_max * ‖v‖) :
    let c : ℝ := 2 / (σ_max ^ 2 + σ_min ^ 2)
    let M : Matrix μ μ ℝ := 1 - c • (Xᵀ * X)
    X⁻¹ = ∑' m : ℕ, c • (M ^ m * Xᵀ) := by
  dsimp only
  let c : ℝ := 2 / (σ_max ^ 2 + σ_min ^ 2)
  let M : Matrix μ μ ℝ := 1 - c • (Xᵀ * X)
  have hlt : ‖M‖ < 1 := l2_opNorm_one_sub_two_div_smul_transpose_mul_self_lt_one hmin hle hX
  have hsum : HasSum (fun m : ℕ ↦ c • (M ^ m * Xᵀ)) (c • ((∑' m : ℕ, M ^ m) * Xᵀ)) :=
    ((summable_geometric_of_norm_lt_one hlt).hasSum.mul_right Xᵀ).const_smul c
  rw [hsum.tsum_eq]
  refine Matrix.inv_eq_left_inv ?_
  calc
    c • ((∑' m : ℕ, M ^ m) * Xᵀ) * X
      = (∑' m : ℕ, M ^ m) * (c • (Xᵀ * X)) := by
        rw [smul_mul_assoc, Matrix.mul_assoc, mul_smul_comm]
    _ = (∑' m : ℕ, M ^ m) * (1 - M) := by
        have h1M : 1 - M = c • (Xᵀ * X) := sub_sub_cancel 1 (c • (Xᵀ * X))
        rw [h1M]
    _ = 1 := geom_series_mul_neg M hlt

end GramNeumannContraction

/-! ### Exponential off-diagonal decay of banded matrix inverses -/

section ExponentialInverseDecay

open scoped Matrix.Norms.L2Operator

/-- **Bandwidth propagation for Gram Neumann summands**: if `X` has `(G, I, J)`-bandwidth `B`, `I`
and `J` cover `μ`, and `J` is pairwise disjoint, then for every `c : ℝ` and `m : ℕ`,
`c • ((1 - c • (Xᵀ * X)) ^ m * Xᵀ)` has `(G, J, I)`-bandwidth `(2 * m + 1) * B`. -/
theorem hasGraphBandwidth_gram_neumann_term {V μ : Type*} [Fintype μ] [DecidableEq μ]
    {G : SimpleGraph V} {I J : V → Set μ}
    (hJ_disj : Pairwise (Disjoint on J))
    (hI_cov : ∀ i : μ, ∃ u : V, i ∈ I u)
    (hJ_cov : ∀ j : μ, ∃ v : V, j ∈ J v)
    {X : Matrix μ μ ℝ} {B : ℕ} (hX_bw : X.HasGraphBandwidth G I J B)
    (c : ℝ) (m : ℕ) :
    (c • (((1 : Matrix μ μ ℝ) - c • (Xᵀ * X)) ^ m * Xᵀ)).HasGraphBandwidth G J I
      ((2 * m + 1) * B) := by
  have hXt : Xᵀ.HasGraphBandwidth G J I B := hX_bw.transpose
  have hXtX : (Xᵀ * X).HasGraphBandwidth G J J (2 * B) := by
    rw [two_mul]
    exact hXt.mul hI_cov hX_bw
  have h1 : (1 : Matrix μ μ ℝ).HasGraphBandwidth G J J (2 * B) :=
    (hasGraphBandwidth_one_of_pairwise_disjoint hJ_disj).mono (Nat.zero_le _)
  have hM : ((1 : Matrix μ μ ℝ) - c • (Xᵀ * X)).HasGraphBandwidth G J J (2 * B) :=
    h1.sub (hXtX.smul c)
  have hMm : (((1 : Matrix μ μ ℝ) - c • (Xᵀ * X)) ^ m).HasGraphBandwidth G J J (m * (2 * B)) :=
    hM.pow hJ_disj hJ_cov m
  have hprod : (((1 : Matrix μ μ ℝ) - c • (Xᵀ * X)) ^ m * Xᵀ).HasGraphBandwidth G J I
      ((2 * m + 1) * B) := by
    have h := hMm.mul hJ_cov hXt
    rwa [show m * (2 * B) + B = (2 * m + 1) * B by ring] at h
  exact hprod.smul c

private lemma two_mul_add_one_mul_lt_of_lt_toNat_ceil {d B m : ℕ} (hB : 1 ≤ B)
    (hm : m < Int.toNat ⌈((d : ℝ) - B) / (2 * B)⌉) :
    (2 * m + 1) * B < d := by
  set z : ℤ := ⌈((d : ℝ) - B) / (2 * B)⌉
  have hz_pos : 0 < z := by
    by_contra hle
    have h0 : Int.toNat z = 0 := Int.toNat_of_nonpos (not_lt.mp hle)
    rw [h0] at hm
    exact Nat.not_lt_zero m hm
  have hmz : (m : ℤ) < z := by
    have h1 : (m : ℤ) < (Int.toNat z : ℤ) := Int.ofNat_lt.mpr hm
    rwa [Int.toNat_of_nonneg hz_pos.le] at h1
  have hm_real : (m : ℝ) < ((d : ℝ) - B) / (2 * B) := by
    simpa [z] using Int.lt_ceil.mp hmz
  have h2B_pos : (0 : ℝ) < 2 * B := by
    have : (0 : ℝ) < B := Nat.cast_pos.mpr (Nat.one_le_iff_ne_zero.mp hB |> Nat.pos_of_ne_zero)
    positivity
  have hmul : (2 * (m : ℝ) + 1) * B < d := by
    have h := (lt_div_iff₀ h2B_pos).mp hm_real
    linarith
  exact_mod_cast hmul

/-- **Exponential off-diagonal subblock `ℓ²` decay of banded matrix inverses**
(Demko–Moss–Smith 1984; Shin–Anitescu–Zavala 2022): for `X : Matrix μ μ ℝ` of `(G, I, J)`-bandwidth
`B ≥ 1` satisfying two-sided Euclidean norm bounds `0 < σ_min ≤ σ_max`, and injective maps
`f : α → μ`, `g : β → μ` into `J v` and `I u` at graph distance `G.edist u v ≥ d`,
`‖(X⁻¹).submatrix f g‖ ≤ (σ_max / σ_min ^ 2) * q ^ Int.toNat ⌈(d - B) / (2 * B)⌉`. -/
theorem l2_opNorm_inv_submatrix_le_of_hasGraphBandwidth {V μ α β : Type*}
    [Fintype μ] [DecidableEq μ] [Fintype α] [Fintype β] [DecidableEq β]
    {G : SimpleGraph V} {I J : V → Set μ}
    (hJ_disj : Pairwise (Disjoint on J))
    (hI_cov : ∀ i : μ, ∃ u : V, i ∈ I u)
    (hJ_cov : ∀ j : μ, ∃ v : V, j ∈ J v)
    {X : Matrix μ μ ℝ} {B : ℕ} (hX_bw : X.HasGraphBandwidth G I J B) (hB : 1 ≤ B)
    {σ_min σ_max : ℝ} (hmin : 0 < σ_min) (hle : σ_min ≤ σ_max)
    (hX_norm : ∀ w : EuclideanSpace ℝ μ,
      σ_min * ‖w‖ ≤ ‖X.toEuclideanLin w‖ ∧ ‖X.toEuclideanLin w‖ ≤ σ_max * ‖w‖)
    {u v : V} {d : ℕ} (hd : (d : ℕ∞) ≤ G.edist u v)
    {f : α → μ} {g : β → μ} (hf : Function.Injective f) (hg : Function.Injective g)
    (hf_range : Set.range f ⊆ J v) (hg_range : Set.range g ⊆ I u) :
    ‖(X⁻¹).submatrix f g‖ ≤
      (σ_max / σ_min ^ 2) *
        ((σ_max ^ 2 - σ_min ^ 2) / (σ_max ^ 2 + σ_min ^ 2)) ^
          Int.toNat ⌈((d : ℝ) - B) / (2 * B)⌉ := by
  let c : ℝ := 2 / (σ_max ^ 2 + σ_min ^ 2)
  let q : ℝ := (σ_max ^ 2 - σ_min ^ 2) / (σ_max ^ 2 + σ_min ^ 2)
  let M : Matrix μ μ ℝ := 1 - c • (Xᵀ * X)
  let K : ℕ := Int.toNat ⌈((d : ℝ) - B) / (2 * B)⌉
  let F : ℕ → Matrix μ μ ℝ := fun m ↦ c • (M ^ m * Xᵀ)
  let S : ℕ → Matrix α β ℝ := fun m ↦ (F m).submatrix f g
  have hmax_pos : 0 < σ_max := hmin.trans_le hle
  have hden_pos : 0 < σ_max ^ 2 + σ_min ^ 2 := by positivity
  have hc_pos : 0 < c := div_pos zero_lt_two hden_pos
  have hsq_le : σ_min ^ 2 ≤ σ_max ^ 2 := sq_le_sq₀ hmin.le hmax_pos.le |>.mpr hle
  have hq_nonneg : 0 ≤ q := div_nonneg (sub_nonneg.mpr hsq_le) hden_pos.le
  have hq_lt_one : q < 1 := by
    dsimp [q]
    rw [div_lt_one hden_pos]
    have : 0 < σ_min ^ 2 := sq_pos_of_pos hmin
    linarith
  have hM_le : ‖M‖ ≤ q := l2_opNorm_one_sub_two_div_smul_transpose_mul_self_le hmin hle hX_norm
  have hXt_le : ‖Xᵀ‖ ≤ σ_max := by
    have hX_le : ‖X‖ ≤ σ_max :=
      l2_opNorm_le_of_norm_toEuclideanLin_le hmax_pos.le fun w ↦ (hX_norm w).2
    have htr_eq : Xᵀ = Xᴴ := by ext i j; simp
    have htr : ‖Xᵀ‖ = ‖X‖ := by rw [htr_eq, l2_opNorm_conjTranspose]
    exact htr.trans_le hX_le
  have hSm_le : ∀ m : ℕ, ‖S m‖ ≤ c * σ_max * q ^ m := fun m ↦ by
    have h1 : ‖S m‖ ≤ ‖F m‖ := l2_opNorm_submatrix_le (F m) hf hg
    have h2 : ‖F m‖ ≤ c * (q ^ m * σ_max) := by
      dsimp [F]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc_pos]
      refine mul_le_mul_of_nonneg_left ?_ hc_pos.le
      calc
        ‖M ^ m * Xᵀ‖ ≤ ‖M ^ m‖ * ‖Xᵀ‖ := norm_mul_le (M ^ m) Xᵀ
        _ ≤ ‖M‖ ^ m * ‖Xᵀ‖ :=
          mul_le_mul_of_nonneg_right (l2_opNorm_pow_le M m) (norm_nonneg Xᵀ)
        _ ≤ q ^ m * σ_max :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg M) hM_le m) hXt_le (norm_nonneg Xᵀ)
            (pow_nonneg hq_nonneg m)
    exact h1.trans (h2.trans_eq (by ring))
  have hF_sum : Summable F := summable_gram_neumann_series hmin hle hX_norm
  let subHom : Matrix μ μ ℝ →+ Matrix α β ℝ :=
    { toFun := fun A ↦ A.submatrix f g
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  have hsub_cont : Continuous subHom :=
    continuous_pi fun a ↦ continuous_pi fun b ↦
      (continuous_apply (g b)).comp (continuous_apply (f a))
  have hS_hasSum : HasSum S ((X⁻¹).submatrix f g) := by
    rw [inv_eq_tsum_gram_neumann_series hmin hle hX_norm]
    exact hF_sum.hasSum.map subHom hsub_cont
  have hS_zero : ∀ m < K, S m = 0 := fun m hm ↦ by
    ext a b
    have hlt_d : (2 * m + 1) * B < d := two_mul_add_one_mul_lt_of_lt_toNat_ceil hB hm
    have hlt_edist : (((2 * m + 1) * B : ℕ) : ℕ∞) < G.edist v u := by
      rw [G.edist_comm]
      exact (Nat.cast_lt.mpr hlt_d).trans_le hd
    have hbw := hasGraphBandwidth_gram_neumann_term hJ_disj hI_cov hJ_cov hX_bw c m
    exact hbw v u hlt_edist (f a) (hf_range ⟨a, rfl⟩) (g b) (hg_range ⟨b, rfl⟩)
  have htail_eq : (X⁻¹).submatrix f g = ∑' m : ℕ, S (m + K) := by
    rw [← hS_hasSum.tsum_eq, ← hS_hasSum.summable.sum_add_tsum_nat_add K]
    have hsum0 : ∑ m ∈ Finset.range K, S m = 0 :=
      Finset.sum_eq_zero fun m hm ↦ hS_zero m (Finset.mem_range.mp hm)
    rw [hsum0, zero_add]
  have hgeom_sum : Summable fun m : ℕ ↦ c * σ_max * q ^ K * q ^ m :=
    (summable_geometric_of_lt_one hq_nonneg hq_lt_one).mul_left (c * σ_max * q ^ K)
  have htail_bound : ∀ m : ℕ, ‖S (m + K)‖ ≤ c * σ_max * q ^ K * q ^ m := fun m ↦
    (hSm_le (m + K)).trans_eq (by rw [pow_add]; ring)
  have hnorm_sum : Summable fun m : ℕ ↦ ‖S (m + K)‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) htail_bound hgeom_sum
  calc
    ‖(X⁻¹).submatrix f g‖ = ‖∑' m : ℕ, S (m + K)‖ := by rw [htail_eq]
    _ ≤ ∑' m : ℕ, ‖S (m + K)‖ := norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' m : ℕ, (c * σ_max * q ^ K * q ^ m) :=
      hnorm_sum.tsum_le_tsum htail_bound hgeom_sum
    _ = c * σ_max * q ^ K * (1 - q)⁻¹ := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one hq_nonneg hq_lt_one]
    _ = (σ_max / σ_min ^ 2) * q ^ K := by
      have h1q : 1 - q = 2 * σ_min ^ 2 / (σ_max ^ 2 + σ_min ^ 2) := by
        dsimp [q]
        field_simp [hden_pos.ne']
        ring
      have hσ_ne : σ_min ^ 2 ≠ 0 := (sq_pos_of_pos hmin).ne'
      rw [h1q]
      dsimp [c]
      field_simp [hden_pos.ne', hσ_ne]

/-- **Subset-subblock `ℓ²` operator norm decay bound**: for subsets `S ⊆ J v` and `T ⊆ I u` at
graph distance `G.edist u v ≥ d`, the submatrix `(X⁻¹).submatrix Subtype.val Subtype.val` satisfies
the exponential decay bound in `Matrix.Norms.L2Operator`. -/
theorem l2_opNorm_inv_submatrix_subtype_le_of_hasGraphBandwidth {V μ : Type*}
    [Fintype μ] [DecidableEq μ] {G : SimpleGraph V} {I J : V → Set μ}
    (hJ_disj : Pairwise (Disjoint on J))
    (hI_cov : ∀ i : μ, ∃ u : V, i ∈ I u)
    (hJ_cov : ∀ j : μ, ∃ v : V, j ∈ J v)
    {X : Matrix μ μ ℝ} {B : ℕ} (hX_bw : X.HasGraphBandwidth G I J B) (hB : 1 ≤ B)
    {σ_min σ_max : ℝ} (hmin : 0 < σ_min) (hle : σ_min ≤ σ_max)
    (hX_norm : ∀ w : EuclideanSpace ℝ μ,
      σ_min * ‖w‖ ≤ ‖X.toEuclideanLin w‖ ∧ ‖X.toEuclideanLin w‖ ≤ σ_max * ‖w‖)
    {u v : V} {d : ℕ} (hd : (d : ℕ∞) ≤ G.edist u v)
    (S T : Set μ) [Fintype S] [Fintype T] [DecidableEq T]
    (hS : S ⊆ J v) (hT : T ⊆ I u) :
    ‖(X⁻¹).submatrix (Subtype.val : S → μ) (Subtype.val : T → μ)‖ ≤
      (σ_max / σ_min ^ 2) *
        ((σ_max ^ 2 - σ_min ^ 2) / (σ_max ^ 2 + σ_min ^ 2)) ^
          Int.toNat ⌈((d : ℝ) - B) / (2 * B)⌉ :=
  l2_opNorm_inv_submatrix_le_of_hasGraphBandwidth hJ_disj hI_cov hJ_cov hX_bw hB hmin hle
    hX_norm hd Subtype.val_injective Subtype.val_injective
    (Subtype.range_coe.trans_subset hS) (Subtype.range_coe.trans_subset hT)

/-- **Entrywise exponential off-diagonal decay of banded matrix inverses**
(Demko–Moss–Smith 1984; Shin–Anitescu–Zavala 2022): for `j ∈ J v` and `i ∈ I u` at graph distance
`G.edist u v ≥ d`, `|(X⁻¹) j i| ≤ (σ_max / σ_min ^ 2) * q ^ Int.toNat ⌈(d - B) / (2 * B)⌉`. -/
theorem abs_inv_apply_le_of_hasGraphBandwidth {V μ : Type*} [Fintype μ] [DecidableEq μ]
    {G : SimpleGraph V} {I J : V → Set μ}
    (hJ_disj : Pairwise (Disjoint on J))
    (hI_cov : ∀ i : μ, ∃ u : V, i ∈ I u)
    (hJ_cov : ∀ j : μ, ∃ v : V, j ∈ J v)
    {X : Matrix μ μ ℝ} {B : ℕ} (hX_bw : X.HasGraphBandwidth G I J B) (hB : 1 ≤ B)
    {σ_min σ_max : ℝ} (hmin : 0 < σ_min) (hle : σ_min ≤ σ_max)
    (hX_norm : ∀ w : EuclideanSpace ℝ μ,
      σ_min * ‖w‖ ≤ ‖X.toEuclideanLin w‖ ∧ ‖X.toEuclideanLin w‖ ≤ σ_max * ‖w‖)
    {u v : V} {d : ℕ} (hd : (d : ℕ∞) ≤ G.edist u v)
    {j i : μ} (hj : j ∈ J v) (hi : i ∈ I u) :
    |(X⁻¹) j i| ≤
      (σ_max / σ_min ^ 2) *
        ((σ_max ^ 2 - σ_min ^ 2) / (σ_max ^ 2 + σ_min ^ 2)) ^
          Int.toNat ⌈((d : ℝ) - B) / (2 * B)⌉ := by
  let f : Fin 1 → μ := fun _ ↦ j
  let g : Fin 1 → μ := fun _ ↦ i
  have hf_inj : Function.Injective f := fun a b _ ↦ Subsingleton.elim a b
  have hg_inj : Function.Injective g := fun a b _ ↦ Subsingleton.elim a b
  have hf_mem : Set.range f ⊆ J v := by rintro _ ⟨_, rfl⟩; exact hj
  have hg_mem : Set.range g ⊆ I u := by rintro _ ⟨_, rfl⟩; exact hi
  have hentry : |(X⁻¹) j i| ≤ ‖(X⁻¹).submatrix f g‖ := by
    simpa [Real.norm_eq_abs, f, g] using norm_apply_le_l2_opNorm ((X⁻¹).submatrix f g) 0 0
  exact hentry.trans (l2_opNorm_inv_submatrix_le_of_hasGraphBandwidth hJ_disj hI_cov hJ_cov
    hX_bw hB hmin hle hX_norm hd hf_inj hg_inj hf_mem hg_mem)

/-- **Canonical singular-value subblock `ℓ²` decay bound**: on `[Nonempty μ]` for nonsingular
`X : Matrix μ μ ℝ` of `(G, I, I)`-bandwidth `B ≥ 1` under a pairwise-disjoint cover `I`,
specializing `σ_max = (toEuclideanLin X).singularValues 0` and `σ_min = X.minSingularValue`. -/
theorem l2_opNorm_inv_submatrix_le_singularValues_of_hasGraphBandwidth {V μ α β : Type*}
    [Fintype μ] [DecidableEq μ] [Nonempty μ] [Fintype α] [Fintype β] [DecidableEq β]
    {G : SimpleGraph V} {I : V → Set μ}
    (hI_disj : Pairwise (Disjoint on I))
    (hI_cov : ∀ i : μ, ∃ u : V, i ∈ I u)
    {X : Matrix μ μ ℝ} (hX_unit : IsUnit X)
    {B : ℕ} (hX_bw : X.HasGraphBandwidth G I I B) (hB : 1 ≤ B)
    {u v : V} {d : ℕ} (hd : (d : ℕ∞) ≤ G.edist u v)
    {f : α → μ} {g : β → μ} (hf : Function.Injective f) (hg : Function.Injective g)
    (hf_range : Set.range f ⊆ I v) (hg_range : Set.range g ⊆ I u) :
    let σ_max : ℝ := (toEuclideanLin X).singularValues 0
    let σ_min : ℝ := X.minSingularValue
    ‖(X⁻¹).submatrix f g‖ ≤
      (σ_max / σ_min ^ 2) *
        ((σ_max ^ 2 - σ_min ^ 2) / (σ_max ^ 2 + σ_min ^ 2)) ^
          Int.toNat ⌈((d : ℝ) - B) / (2 * B)⌉ := by
  dsimp only
  rw [← l2_opNorm_eq_singularValues_zero X]
  obtain ⟨hpos, hle, hbounds⟩ := minSingularValue_pos_and_norm_toEuclideanLin_bounds_of_isUnit
    hX_unit
  exact l2_opNorm_inv_submatrix_le_of_hasGraphBandwidth hI_disj hI_cov hI_cov hX_bw hB hpos hle
    hbounds hd hf hg hf_range hg_range

/-- **Canonical singular-value entrywise decay bound**: on `[Nonempty μ]` for nonsingular
`X : Matrix μ μ ℝ` of `(G, I, I)`-bandwidth `B ≥ 1` under a pairwise-disjoint cover `I`,
specializing `σ_max = (toEuclideanLin X).singularValues 0` and `σ_min = X.minSingularValue`. -/
theorem abs_inv_apply_le_singularValues_of_hasGraphBandwidth {V μ : Type*}
    [Fintype μ] [DecidableEq μ] [Nonempty μ]
    {G : SimpleGraph V} {I : V → Set μ}
    (hI_disj : Pairwise (Disjoint on I))
    (hI_cov : ∀ i : μ, ∃ u : V, i ∈ I u)
    {X : Matrix μ μ ℝ} (hX_unit : IsUnit X)
    {B : ℕ} (hX_bw : X.HasGraphBandwidth G I I B) (hB : 1 ≤ B)
    {u v : V} {d : ℕ} (hd : (d : ℕ∞) ≤ G.edist u v)
    {j i : μ} (hj : j ∈ I v) (hi : i ∈ I u) :
    let σ_max : ℝ := (toEuclideanLin X).singularValues 0
    let σ_min : ℝ := X.minSingularValue
    |(X⁻¹) j i| ≤
      (σ_max / σ_min ^ 2) *
        ((σ_max ^ 2 - σ_min ^ 2) / (σ_max ^ 2 + σ_min ^ 2)) ^
          Int.toNat ⌈((d : ℝ) - B) / (2 * B)⌉ := by
  dsimp only
  rw [← l2_opNorm_eq_singularValues_zero X]
  obtain ⟨hpos, hle, hbounds⟩ := minSingularValue_pos_and_norm_toEuclideanLin_bounds_of_isUnit
    hX_unit
  exact abs_inv_apply_le_of_hasGraphBandwidth hI_disj hI_cov hI_cov hX_bw hB hpos hle hbounds hd
    hj hi

/-- **`ℓ²` operator-norm form of the singular-value subblock decay bound** (`σ_max = ‖X‖`,
`σ_min = X.minSingularValue`). -/
theorem l2_opNorm_inv_submatrix_le_opNorm_of_hasGraphBandwidth {V μ α β : Type*}
    [Fintype μ] [DecidableEq μ] [Nonempty μ] [Fintype α] [Fintype β] [DecidableEq β]
    {G : SimpleGraph V} {I : V → Set μ}
    (hI_disj : Pairwise (Disjoint on I))
    (hI_cov : ∀ i : μ, ∃ u : V, i ∈ I u)
    {X : Matrix μ μ ℝ} (hX_unit : IsUnit X)
    {B : ℕ} (hX_bw : X.HasGraphBandwidth G I I B) (hB : 1 ≤ B)
    {u v : V} {d : ℕ} (hd : (d : ℕ∞) ≤ G.edist u v)
    {f : α → μ} {g : β → μ} (hf : Function.Injective f) (hg : Function.Injective g)
    (hf_range : Set.range f ⊆ I v) (hg_range : Set.range g ⊆ I u) :
    ‖(X⁻¹).submatrix f g‖ ≤
      (‖X‖ / X.minSingularValue ^ 2) *
        ((‖X‖ ^ 2 - X.minSingularValue ^ 2) / (‖X‖ ^ 2 + X.minSingularValue ^ 2)) ^
          Int.toNat ⌈((d : ℝ) - B) / (2 * B)⌉ := by
  rw [l2_opNorm_eq_singularValues_zero X]
  exact l2_opNorm_inv_submatrix_le_singularValues_of_hasGraphBandwidth hI_disj hI_cov hX_unit
    hX_bw hB hd hf hg hf_range hg_range

/-- **`ℓ²` operator-norm form of the singular-value entrywise decay bound** (`σ_max = ‖X‖`,
`σ_min = X.minSingularValue`). -/
theorem abs_inv_apply_le_opNorm_of_hasGraphBandwidth {V μ : Type*}
    [Fintype μ] [DecidableEq μ] [Nonempty μ]
    {G : SimpleGraph V} {I : V → Set μ}
    (hI_disj : Pairwise (Disjoint on I))
    (hI_cov : ∀ i : μ, ∃ u : V, i ∈ I u)
    {X : Matrix μ μ ℝ} (hX_unit : IsUnit X)
    {B : ℕ} (hX_bw : X.HasGraphBandwidth G I I B) (hB : 1 ≤ B)
    {u v : V} {d : ℕ} (hd : (d : ℕ∞) ≤ G.edist u v)
    {j i : μ} (hj : j ∈ I v) (hi : i ∈ I u) :
    |(X⁻¹) j i| ≤
      (‖X‖ / X.minSingularValue ^ 2) *
        ((‖X‖ ^ 2 - X.minSingularValue ^ 2) / (‖X‖ ^ 2 + X.minSingularValue ^ 2)) ^
          Int.toNat ⌈((d : ℝ) - B) / (2 * B)⌉ := by
  rw [l2_opNorm_eq_singularValues_zero X]
  exact abs_inv_apply_le_singularValues_of_hasGraphBandwidth hI_disj hI_cov hX_unit hX_bw hB hd
    hj hi

end ExponentialInverseDecay

/-! ### Path-graph base-case and hypothesis-sharpness witnesses on `Fin 3` -/

section PathGraphWitnesses

open scoped Matrix.Norms.L2Operator

/-- The three-vertex linear path graph `0 - 1 - 2` on `Fin 3`. -/
def pathGraphFin3 : SimpleGraph (Fin 3) where
  Adj i j := (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun i h ↦ by rcases h with h | h <;> omega⟩

private instance instDecidableRelPathGraphFin3Adj : DecidableRel pathGraphFin3.Adj :=
  fun i j ↦ inferInstanceAs (Decidable ((i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ)))

/-- On `pathGraphFin3`, the shortest-walk distance between endpoints `0` and `2` equals `2`. -/
theorem edist_pathGraphFin3_zero_two : pathGraphFin3.edist 0 2 = 2 := by
  rw [SimpleGraph.edist_eq_two_iff]
  refine ⟨by decide, by decide, ⟨1, ?_⟩⟩
  rw [SimpleGraph.mem_commonNeighbors]
  exact ⟨Or.inl rfl, Or.inr rfl⟩

private lemma pathGraphFin3_one_lt_edist_cases {u v : Fin 3}
    (hd : (1 : ℕ∞) < pathGraphFin3.edist u v) :
    (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) := by
  fin_cases u <;> fin_cases v <;> dsimp at hd ⊢
  · simp at hd
  · have h1 : pathGraphFin3.edist 0 1 = 1 :=
      SimpleGraph.edist_eq_one_iff_adj.mpr (Or.inl rfl)
    rw [h1] at hd; exact False.elim (lt_irrefl _ hd)
  · exact Or.inl ⟨rfl, rfl⟩
  · have h1 : pathGraphFin3.edist 1 0 = 1 :=
      SimpleGraph.edist_eq_one_iff_adj.mpr (Or.inr rfl)
    rw [h1] at hd; exact False.elim (lt_irrefl _ hd)
  · simp at hd
  · have h1 : pathGraphFin3.edist 1 2 = 1 :=
      SimpleGraph.edist_eq_one_iff_adj.mpr (Or.inl rfl)
    rw [h1] at hd; exact False.elim (lt_irrefl _ hd)
  · exact Or.inr ⟨rfl, rfl⟩
  · have h1 : pathGraphFin3.edist 2 1 = 1 :=
      SimpleGraph.edist_eq_one_iff_adj.mpr (Or.inr rfl)
    rw [h1] at hd; exact False.elim (lt_irrefl _ hd)
  · simp at hd

/-- Explicit non-symmetric upper-bidiagonal `3 × 3` real matrix with diagonal entries `4` and
superdiagonal entries `1`, having bandwidth `1` on `pathGraphFin3` and dense upper-triangular
inverse. -/
def bidiagDecayWitnessFin3 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![4, 1, 0], ![0, 4, 1], ![0, 0, 4]]

/-- **Non-symmetric tridiagonal witness on `pathGraphFin3`**: `bidiagDecayWitnessFin3` is
nonsingular and non-symmetric, has exact `graphBandwidth = 1` wrt singleton vertex sets, satisfies
`3 * ‖v‖ ≤ ‖X.toEuclideanLin v‖ ≤ 5 * ‖v‖`, has strictly nonzero fill-in entry
`|(X⁻¹) 0 2| = 1 / 64 > 0` at graph distance `2`, and strictly satisfies the exponential decay
bound `|(X⁻¹) 0 2| < 40 / 153 = (5 / 3 ^ 2) * ((5 ^ 2 - 3 ^ 2) / (5 ^ 2 + 3 ^ 2)) ^ 1`. -/
theorem bidiagDecayWitnessFin3_decay_spec :
    let I : Fin 3 → Set (Fin 3) := fun u ↦ {u}
    let X := bidiagDecayWitnessFin3
    ¬ X.IsSymm ∧
      IsUnit X ∧
      X.HasGraphBandwidth pathGraphFin3 I I 1 ∧
      X.graphBandwidth pathGraphFin3 I I = 1 ∧
      (∀ v : EuclideanSpace ℝ (Fin 3),
        3 * ‖v‖ ≤ ‖X.toEuclideanLin v‖ ∧ ‖X.toEuclideanLin v‖ ≤ 5 * ‖v‖) ∧
      (X⁻¹) 0 2 = 1 / 64 ∧
      0 < |(X⁻¹) 0 2| ∧
      |(X⁻¹) 0 2| <
        ((5 : ℝ) / 3 ^ 2) *
          (((5 : ℝ) ^ 2 - 3 ^ 2) / ((5 : ℝ) ^ 2 + 3 ^ 2)) ^
            Int.toNat ⌈((2 : ℝ) - (1 : ℕ)) / (2 * (1 : ℕ))⌉ := by
  dsimp only
  let I : Fin 3 → Set (Fin 3) := fun u ↦ {u}
  let X := bidiagDecayWitnessFin3
  have hnot_symm : ¬ X.IsSymm := fun h ↦ by
    have h01 : Xᵀ 0 1 = X 0 1 := congr_fun (congr_fun h 0) 1
    norm_num [X, bidiagDecayWitnessFin3] at h01
  let Xinv : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of ![![1 / 4, -(1 / 16), 1 / 64], ![0, 1 / 4, -(1 / 16)], ![0, 0, 1 / 4]]
  have hmul : X * Xinv = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [X, Xinv, bidiagDecayWitnessFin3, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  have hunit : IsUnit X := by
    rw [X.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    have hdet : X.det * Xinv.det = 1 := by rw [← det_mul, hmul, det_one]
    intro h0; rw [h0, zero_mul] at hdet; norm_num at hdet
  have hinv_eq : X⁻¹ = Xinv := Matrix.inv_eq_right_inv hmul
  have hbw1 : X.HasGraphBandwidth pathGraphFin3 I I 1 := by
    intro u v hd i hi j hj
    rw [Set.mem_singleton_iff] at hi hj
    subst hi hj
    rcases pathGraphFin3_one_lt_edist_cases hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [X, bidiagDecayWitnessFin3]
  have hnot_bw0 : ¬ X.HasGraphBandwidth pathGraphFin3 I I 0 := fun h0 ↦ by
    have hed01 : (0 : ℕ∞) < pathGraphFin3.edist 0 1 := by
      rw [SimpleGraph.edist_eq_one_iff_adj.mpr (Or.inl rfl)]
      decide
    have hzero := h0 0 1 hed01 0 rfl 1 rfl
    norm_num [X, bidiagDecayWitnessFin3] at hzero
  have hgbw : X.graphBandwidth pathGraphFin3 I I = 1 := by
    have hle1 : X.graphBandwidth pathGraphFin3 I I ≤ 1 := graphBandwidth_le hbw1
    have hne0 : X.graphBandwidth pathGraphFin3 I I ≠ 0 := fun h0 ↦
      hnot_bw0 (h0 ▸ hasGraphBandwidth_graphBandwidth ⟨1, hbw1⟩)
    omega
  have hbounds : ∀ v : EuclideanSpace ℝ (Fin 3),
      3 * ‖v‖ ≤ ‖X.toEuclideanLin v‖ ∧ ‖X.toEuclideanLin v‖ ≤ 5 * ‖v‖ := fun v ↦ by
    have hv_sq : ‖v‖ ^ 2 = v.ofLp 0 ^ 2 + v.ofLp 1 ^ 2 + v.ofLp 2 ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
      simp [Real.norm_eq_abs, sq_abs]
    have hXv_sq : ‖X.toEuclideanLin v‖ ^ 2 =
        (4 * v.ofLp 0 + v.ofLp 1) ^ 2 + (4 * v.ofLp 1 + v.ofLp 2) ^ 2 +
          (4 * v.ofLp 2) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
      simp [X, bidiagDecayWitnessFin3, toEuclideanLin, toLpLin_apply, dotProduct,
        Fin.sum_univ_three, Real.norm_eq_abs, mul_pow, sq_abs]
    set v₀ : ℝ := v.ofLp 0
    set v₁ : ℝ := v.ofLp 1
    set v₂ : ℝ := v.ofLp 2
    constructor
    · refine (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp ?_
      rw [mul_pow, hv_sq, hXv_sq]
      nlinarith [sq_nonneg (2 * v₀ + 2 * v₁), sq_nonneg v₀,
        sq_nonneg (2 * v₁ + 2 * v₂), sq_nonneg v₂]
    · refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
      rw [mul_pow, hv_sq, hXv_sq]
      nlinarith [sq_nonneg (2 * v₀ - 2 * v₁), sq_nonneg v₀,
        sq_nonneg (2 * v₁ - 2 * v₂), sq_nonneg v₂]
  have h02 : (X⁻¹) 0 2 = 1 / 64 := by simp [hinv_eq, Xinv]
  have hceil : Int.toNat ⌈((2 : ℝ) - (1 : ℕ)) / (2 * (1 : ℕ))⌉ = 1 := by
    have h12 : ⌈((2 : ℝ) - (1 : ℕ)) / (2 * (1 : ℕ))⌉ = 1 :=
      Int.ceil_eq_iff.mpr ⟨by norm_num, by norm_num⟩
    rw [h12]; rfl
  refine ⟨hnot_symm, hunit, hbw1, hgbw, hbounds, h02, by rw [h02]; norm_num, ?_⟩
  rw [h02, hceil]
  norm_num

/-- **Sharpness witness without `HasGraphBandwidth`**: on `pathGraphFin3` (`edist 0 2 = 2`) with
singleton vertex sets `I u = {u}`, there exists an orthogonal nonsingular matrix
`P : Matrix (Fin 3) (Fin 3) ℝ` (`‖P‖ = 1`, `P.minSingularValue = 1`, `¬ P.HasGraphBandwidth ... 1`)
for which `|(P⁻¹) 0 2| = 1` strictly exceeds the `B = 1`, `d = 2` singular-value decay bound `0`. -/
theorem exists_fin_three_not_hasGraphBandwidth_inv_decay_counterexample :
    let I : Fin 3 → Set (Fin 3) := fun u ↦ {u}
    ∃ P : Matrix (Fin 3) (Fin 3) ℝ,
      IsUnit P ∧
      ¬ P.HasGraphBandwidth pathGraphFin3 I I 1 ∧
      ‖P‖ = 1 ∧
      P.minSingularValue = 1 ∧
      |(P⁻¹) 0 2| >
        (‖P‖ / P.minSingularValue ^ 2) *
          ((‖P‖ ^ 2 - P.minSingularValue ^ 2) / (‖P‖ ^ 2 + P.minSingularValue ^ 2)) ^
            Int.toNat ⌈((2 : ℝ) - (1 : ℕ)) / (2 * (1 : ℕ))⌉ := by
  dsimp only
  let I : Fin 3 → Set (Fin 3) := fun u ↦ {u}
  let P : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![0, 0, 1], ![0, 1, 0], ![1, 0, 0]]
  have hPP : P * P = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [P, Matrix.mul_apply, Fin.sum_univ_three]
  have hunit : IsUnit P := by
    rw [P.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    have hdet : P.det * P.det = 1 := by rw [← det_mul, hPP, det_one]
    intro h0; rw [h0, zero_mul] at hdet; norm_num at hdet
  have hPinv : P⁻¹ = P := Matrix.inv_eq_right_inv hPP
  have hnot_bw : ¬ P.HasGraphBandwidth pathGraphFin3 I I 1 := fun hbw ↦ by
    have hed : (1 : ℕ∞) < pathGraphFin3.edist 0 2 := by
      rw [edist_pathGraphFin3_zero_two]; decide
    have h0 := hbw 0 2 hed 0 rfl 2 rfl
    norm_num [P] at h0
  have hiso : ∀ v : EuclideanSpace ℝ (Fin 3), ‖P.toEuclideanLin v‖ = ‖v‖ := fun v ↦ by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three, Fin.sum_univ_three]
    simp [P, toEuclideanLin, toLpLin_apply, dotProduct, Fin.sum_univ_three,
      Real.norm_eq_abs, sq_abs]
    ring
  have hnorm_le : ‖P‖ ≤ 1 :=
    l2_opNorm_le_of_norm_toEuclideanLin_le zero_le_one fun v ↦ by rw [hiso v, one_mul]
  have he0 : ‖(PiLp.single 2 (0 : Fin 3) (1 : ℝ) : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
    simp [PiLp.norm_single]
  have hnorm_ge : 1 ≤ ‖P‖ := by
    let e0 : EuclideanSpace ℝ (Fin 3) := PiLp.single 2 0 1
    have h1 := P.l2_opNorm_mulVec e0.ofLp
    change ‖P.toEuclideanLin e0‖ ≤ ‖P‖ * ‖e0‖ at h1
    rw [hiso e0, he0, mul_one] at h1
    exact h1
  have hP_norm : ‖P‖ = 1 := le_antisymm hnorm_le hnorm_ge
  have hP_min : P.minSingularValue = 1 := by
    have hinv_norm := l2_opNorm_inv_eq_inv_singularValues_pred hunit
    rw [hPinv, hP_norm] at hinv_norm
    have hdef : P.minSingularValue = (toEuclideanLin P).singularValues (3 - 1) := by
      simp [P.minSingularValue_def]
    rw [hdef]
    exact inv_eq_one.mp hinv_norm.symm
  have hceil : Int.toNat ⌈((2 : ℝ) - (1 : ℕ)) / (2 * (1 : ℕ))⌉ = 1 := by
    have h12 : ⌈((2 : ℝ) - (1 : ℕ)) / (2 * (1 : ℕ))⌉ = 1 :=
      Int.ceil_eq_iff.mpr ⟨by norm_num, by norm_num⟩
    rw [h12]; rfl
  refine ⟨P, hunit, hnot_bw, hP_norm, hP_min, ?_⟩
  rw [hPinv, hP_norm, hP_min, hceil]
  simp [P]

/-- **Sharpness witness without `IsUnit` (failure of Gram Neumann contraction)**: there exists a
singular diagonal matrix `S : Matrix (Fin 3) (Fin 3) ℝ` of `pathGraphFin3`-bandwidth `1` and
`‖S‖ = 1` such that `1 ≤ ‖1 - c • (Sᵀ * S)‖` for every step size `c : ℝ`. -/
theorem exists_fin_three_not_isUnit_gram_contraction_counterexample :
    let I : Fin 3 → Set (Fin 3) := fun u ↦ {u}
    ∃ S : Matrix (Fin 3) (Fin 3) ℝ,
      ¬ IsUnit S ∧
      S.HasGraphBandwidth pathGraphFin3 I I 1 ∧
      ‖S‖ = 1 ∧
      ∀ c : ℝ, 1 ≤ ‖(1 : Matrix (Fin 3) (Fin 3) ℝ) - c • (Sᵀ * S)‖ := by
  dsimp only
  let I : Fin 3 → Set (Fin 3) := fun u ↦ {u}
  let S : Matrix (Fin 3) (Fin 3) ℝ := diagonal ![1, 1, 0]
  have hdisj : Pairwise (Disjoint on I) := fun _ _ huv ↦ Set.disjoint_singleton.mpr huv
  have hbw : S.HasGraphBandwidth pathGraphFin3 I I 1 :=
    (hasGraphBandwidth_diagonal_of_pairwise_disjoint hdisj ![1, 1, 0]).mono (Nat.zero_le 1)
  have hdet0 : S.det = 0 := by simp [S, det_diagonal, Fin.prod_univ_three]
  have hnot_unit : ¬ IsUnit S := fun hu ↦
    isUnit_iff_ne_zero.mp (S.isUnit_iff_isUnit_det.mp hu) hdet0
  have hS_norm : ‖S‖ = 1 := by
    rw [l2_opNorm_diagonal]
    refine le_antisymm ?_ ?_
    · refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_
      fin_cases i <;> simp
    · simpa using norm_le_pi_norm (![1, 1, (0 : ℝ)]) 0
  refine ⟨S, hnot_unit, hbw, hS_norm, fun c ↦ ?_⟩
  let M : Matrix (Fin 3) (Fin 3) ℝ := 1 - c • (Sᵀ * S)
  have hM22 : M 2 2 = 1 := by simp [M, S, diagonal_transpose, diagonal_mul_diagonal]
  have hle := norm_apply_le_l2_opNorm M 2 2
  simpa [hM22] using hle

/-- **Sharpness of uniform positive lower singular value**: for every bound `C : ℝ`, there exists
an invertible matrix `X : Matrix (Fin 3) (Fin 3) ℝ` with `pathGraphFin3`-bandwidth `1` and
`‖X‖ ≤ 2` whose off-diagonal inverse entry at distance `2` satisfies `|(X⁻¹) 0 2| > C`. -/
theorem exists_fin_three_hasGraphBandwidth_inv_apply_gt (C : ℝ) :
    let I : Fin 3 → Set (Fin 3) := fun u ↦ {u}
    ∃ X : Matrix (Fin 3) (Fin 3) ℝ,
      IsUnit X ∧
      X.HasGraphBandwidth pathGraphFin3 I I 1 ∧
      ‖X‖ ≤ 2 ∧
      C < |(X⁻¹) 0 2| := by
  dsimp only
  let I : Fin 3 → Set (Fin 3) := fun u ↦ {u}
  let ε : ℝ := min (1 / 2) ((|C| + 1)⁻¹)
  have hC1_pos : 0 < |C| + 1 := by positivity
  have hε_pos : 0 < ε := lt_min (by norm_num) (inv_pos.mpr hC1_pos)
  have hε_le_half : ε ≤ 1 / 2 := min_le_left _ _
  have hε_le_inv : ε ≤ (|C| + 1)⁻¹ := min_le_right _ _
  have hε_le_one : ε ≤ 1 := hε_le_half.trans (by norm_num)
  let X : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![ε, 1, 0], ![0, ε, 1], ![0, 0, ε]]
  let Xinv : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of ![![ε⁻¹, -(ε ^ 2)⁻¹, (ε ^ 3)⁻¹], ![0, ε⁻¹, -(ε ^ 2)⁻¹], ![0, 0, ε⁻¹]]
  have hmul : X * Xinv = 1 := by
    have hε_ne : ε ≠ 0 := hε_pos.ne'
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [X, Xinv, Matrix.mul_apply, Fin.sum_univ_three] <;>
      field_simp [hε_ne] <;> ring
  have hunit : IsUnit X := by
    rw [X.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    have hdet : X.det * Xinv.det = 1 := by rw [← det_mul, hmul, det_one]
    intro h0; rw [h0, zero_mul] at hdet; norm_num at hdet
  have hinv_eq : X⁻¹ = Xinv := Matrix.inv_eq_right_inv hmul
  have hbw : X.HasGraphBandwidth pathGraphFin3 I I 1 := by
    intro u v hd i hi j hj
    rw [Set.mem_singleton_iff] at hi hj
    subst hi hj
    rcases pathGraphFin3_one_lt_edist_cases hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [X]
  have hnorm_le : ‖X‖ ≤ 2 := by
    refine l2_opNorm_le_of_norm_toEuclideanLin_le (by norm_num) fun v ↦ ?_
    have hv_sq : ‖v‖ ^ 2 = v.ofLp 0 ^ 2 + v.ofLp 1 ^ 2 + v.ofLp 2 ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
      simp [Real.norm_eq_abs, sq_abs]
    have hXv_sq : ‖X.toEuclideanLin v‖ ^ 2 =
        (ε * v.ofLp 0 + v.ofLp 1) ^ 2 + (ε * v.ofLp 1 + v.ofLp 2) ^ 2 +
          (ε * v.ofLp 2) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
      simp [X, toEuclideanLin, toLpLin_apply, dotProduct, Fin.sum_univ_three,
        Real.norm_eq_abs, mul_pow, sq_abs]
    set v₀ : ℝ := v.ofLp 0
    set v₁ : ℝ := v.ofLp 1
    set v₂ : ℝ := v.ofLp 2
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [mul_pow, hv_sq, hXv_sq]
    have h01 : (ε * v₀ + v₁) ^ 2 ≤ 2 * (ε ^ 2 * v₀ ^ 2 + v₁ ^ 2) := by
      nlinarith [sq_nonneg (ε * v₀ - v₁)]
    have h12 : (ε * v₁ + v₂) ^ 2 ≤ 2 * (ε ^ 2 * v₁ ^ 2 + v₂ ^ 2) := by
      nlinarith [sq_nonneg (ε * v₁ - v₂)]
    have hε_sq : ε ^ 2 ≤ 1 / 4 := by nlinarith [hε_pos, hε_le_half]
    nlinarith [sq_nonneg v₀, sq_nonneg v₁, sq_nonneg v₂,
      mul_le_mul_of_nonneg_right hε_sq (sq_nonneg v₀),
      mul_le_mul_of_nonneg_right hε_sq (sq_nonneg v₁),
      mul_le_mul_of_nonneg_right hε_sq (sq_nonneg v₂)]
  refine ⟨X, hunit, hbw, hnorm_le, ?_⟩
  have h02 : |(X⁻¹) 0 2| = (ε ^ 3)⁻¹ := by
    rw [hinv_eq]
    have hpos3 : 0 < (ε ^ 3)⁻¹ := by positivity
    simp [Xinv, abs_of_pos hpos3]
  rw [h02]
  have hpow3 : ε ^ 3 ≤ ε := by nlinarith [hε_pos, hε_le_one, sq_nonneg ε]
  have hinv_ge : ε⁻¹ ≤ (ε ^ 3)⁻¹ := inv_anti₀ (by positivity) hpow3
  have hC_le : |C| + 1 ≤ ε⁻¹ := by
    have h := inv_anti₀ hε_pos hε_le_inv
    rwa [inv_inv] at h
  linarith [le_abs_self C]

end PathGraphWitnesses

end Matrix
