module

public import TauCeti.Algebra.Cluster.ExchangeMatrix.Mutation.Basic
public import TauCeti.Algebra.Cluster.ExchangeMatrix.Mutation.Class
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.Order.Basic

import Mathlib.Topology.Order.Lattice

/-!
# Ordered-Ring Square Matrix Mutation and Mutation Classes

Extends Fomin--Zelevinsky square matrix mutation from `Matrix K K ℤ` to `Matrix K K R` over any
linearly ordered ring `R`, developing single-step mutation, finite-word mutation, mutation classes,
mutation equivalence, monotone ring-homomorphism equivariance, and continuity over ordered
topological rings.

## Main declarations

- `Matrix.orderedMatrixMutation`, `Matrix.orderedMatrixMutation_int`,
  `Matrix.orderedMatrixMutation_orderedMatrixMutation`, `Matrix.orderedMatrixMutation_neg`,
  `Matrix.orderedMatrixMutation_submatrix`, `Matrix.transpose_orderedMatrixMutation`,
  `Matrix.skewSymm_orderedMatrixMutation`, `Matrix.map_orderedMatrixMutation`,
  `Matrix.orderedMatrixMutation_map_intCast`, `Matrix.continuous_orderedMatrixMutation`
- `Matrix.orderedMatrixAtWord`, `Matrix.orderedMatrixAtWord_reverse_cancel`,
  `Matrix.orderedMatrixAtWord_submatrix`, `Matrix.map_orderedMatrixAtWord`,
  `Matrix.orderedMutationClass`, `Matrix.IsOrderedMutationEquiv`,
  `Matrix.orderedMutationClass_eq_of_mem`, `Matrix.equivalence_isOrderedMutationEquiv`,
  `Matrix.continuous_orderedMatrixAtWord`
- `Matrix.exists_matrix_fin_two_orderedMatrixMutation_ne_neg`

## Source correspondence

- `sec:ca-ordered-mutation`: entire module.
- `def:ca-ordered-matrix-mutation`: `Matrix.orderedMatrixMutation`, `Matrix.orderedMatrixAtWord`,
  `Matrix.orderedMutationClass`, `Matrix.IsOrderedMutationEquiv`.
- `prop:ca-ordered-mutation-properties`: `Matrix.orderedMatrixMutation_int`,
  `Matrix.orderedMatrixMutation_apply_of_apply_col_eq_zero`,
  `Matrix.orderedMatrixMutation_apply_of_apply_row_eq_zero`,
  `Matrix.orderedMatrixMutation_zero`, `Matrix.orderedMatrixMutation_orderedMatrixMutation`,
  `Matrix.orderedMatrixMutation_neg`, `Matrix.orderedMatrixMutation_submatrix`,
  `Matrix.transpose_orderedMatrixMutation`, `Matrix.skewSymm_orderedMatrixMutation`,
  `Matrix.map_orderedMatrixMutation`, `Matrix.orderedMatrixMutation_map_intCast`,
  `Matrix.continuous_orderedMatrixMutation`, `Matrix.orderedMatrixAtWord_reverse_cancel`,
  `Matrix.orderedMatrixAtWord_neg`, `Matrix.orderedMatrixAtWord_submatrix`,
  `Matrix.map_orderedMatrixAtWord`, `Matrix.skewSymm_orderedMatrixAtWord`,
  `Matrix.skewSymm_of_mem_orderedMutationClass`, `Matrix.orderedMatrixAtWord_map_intCast`,
  `Matrix.orderedMutationClass_eq_of_mem`, `Matrix.equivalence_isOrderedMutationEquiv`,
  `Matrix.continuous_orderedMatrixAtWord`.
- `rem:ca-ordered-mutation-sharpness`:
  `Matrix.exists_matrix_fin_two_orderedMatrixMutation_ne_neg`.

## References

* Roger Casals, Kenton Ke, *Boundedness criteria for real quivers of rank 3*, arXiv:2505.16955
  (2025) (source licensed under CC BY 4.0).
-/

public section

namespace Matrix

/-! ### 1. Ordered-Ring Square Matrix Mutation -/

section OrderedMatrixMutationBasic
variable {K K' R : Type*} [DecidableEq K] [Ring R] [LinearOrder R]

/-- Fomin--Zelevinsky square matrix mutation of `B : Matrix K K R` in direction `k : K`. -/
def orderedMatrixMutation (B : Matrix K K R) (k : K) : Matrix K K R :=
  Matrix.of fun i j ↦
    if i = k ∨ j = k then -B i j else B i j + (B i k)⁺ * (B k j)⁺ - (B i k)⁻ * (B k j)⁻

theorem orderedMatrixMutation_def (B : Matrix K K R) (k : K) :
    B.orderedMatrixMutation k = Matrix.of fun i j ↦
      if i = k ∨ j = k then -B i j else B i j + (B i k)⁺ * (B k j)⁺ - (B i k)⁻ * (B k j)⁻ := by
  rfl

theorem orderedMatrixMutation_apply (B : Matrix K K R) (k i j : K) :
    B.orderedMatrixMutation k i j =
      if i = k ∨ j = k then -B i j else B i j + (B i k)⁺ * (B k j)⁺ - (B i k)⁻ * (B k j)⁻ := by
  rfl

@[simp, grind =] theorem orderedMatrixMutation_apply_row (B : Matrix K K R) (k j : K) :
    B.orderedMatrixMutation k k j = -B k j := by simp [orderedMatrixMutation_apply]

@[simp, grind =] theorem orderedMatrixMutation_apply_col (B : Matrix K K R) (k i : K) :
    B.orderedMatrixMutation k i k = -B i k := by simp [orderedMatrixMutation_apply]

theorem orderedMatrixMutation_apply_of_ne (B : Matrix K K R) {k i j : K} (hi : i ≠ k)
    (hj : j ≠ k) :
    B.orderedMatrixMutation k i j = B i j + (B i k)⁺ * (B k j)⁺ - (B i k)⁻ * (B k j)⁻ := by
  simp [orderedMatrixMutation_apply, hi, hj]

/-- Mutation in direction `k` fixes every row `i ≠ k` whose `k`-th column entry vanishes. -/
theorem orderedMatrixMutation_apply_of_apply_col_eq_zero {B : Matrix K K R} {k i : K}
    (hi : i ≠ k) (h : B i k = 0) (j : K) : B.orderedMatrixMutation k i j = B i j := by
  by_cases hj : j = k <;> simp [orderedMatrixMutation_apply, hi, hj, h]

/-- Mutation in direction `k` fixes every column `j ≠ k` whose `k`-th row entry vanishes. -/
theorem orderedMatrixMutation_apply_of_apply_row_eq_zero {B : Matrix K K R} {k j : K}
    (hj : j ≠ k) (h : B k j = 0) (i : K) : B.orderedMatrixMutation k i j = B i j := by
  by_cases hi : i = k <;> simp [orderedMatrixMutation_apply, hi, hj, h]

/-- Mutating the zero matrix in any direction yields the zero matrix. -/
@[simp, grind =] theorem orderedMatrixMutation_zero (k : K) :
    (0 : Matrix K K R).orderedMatrixMutation k = 0 := by
  ext i j; simp [orderedMatrixMutation_apply]

/-- Mutating twice in the same direction `k` recovers `B` over any linearly ordered ring `R`. -/
@[simp, grind =] theorem orderedMatrixMutation_orderedMatrixMutation (B : Matrix K K R)
    (k : K) : (B.orderedMatrixMutation k).orderedMatrixMutation k = B := by
  ext i j
  obtain rfl | hi := eq_or_ne i k; · simp
  obtain rfl | hj := eq_or_ne j k; · simp
  simp only [orderedMatrixMutation_apply_of_ne _ hi hj, orderedMatrixMutation_apply_row,
    orderedMatrixMutation_apply_col, posPart_neg, negPart_neg]
  abel

theorem orderedMatrixMutation_involutive (k : K) :
    Function.Involutive fun B : Matrix K K R ↦ B.orderedMatrixMutation k :=
  fun B ↦ B.orderedMatrixMutation_orderedMatrixMutation k

/-- Ordered-ring matrix mutation commutes with matrix negation. -/
@[simp, grind =] theorem orderedMatrixMutation_neg (B : Matrix K K R) (k : K) :
    (-B).orderedMatrixMutation k = -B.orderedMatrixMutation k := by
  refine Matrix.ext fun i j ↦ ?_
  obtain rfl | hi := eq_or_ne i k; · simp
  obtain rfl | hj := eq_or_ne j k; · simp
  simp only [orderedMatrixMutation_apply_of_ne _ hi hj, Matrix.neg_apply, posPart_neg, negPart_neg]
  abel

/-- Ordered-ring matrix mutation commutes with injective principal submatrix restriction. -/
theorem orderedMatrixMutation_submatrix [DecidableEq K'] {f : K' → K}
    (hf : Function.Injective f) (B : Matrix K K R) (k : K') :
    (B.submatrix f f).orderedMatrixMutation k =
      (B.orderedMatrixMutation (f k)).submatrix f f := by
  ext i j; simp only [orderedMatrixMutation_apply, submatrix_apply, hf.eq_iff]

@[simp, grind =] theorem orderedMatrixMutation_submatrix_equiv [DecidableEq K'] (σ : K' ≃ K)
    (B : Matrix K K R) (k : K') :
    (B.submatrix σ σ).orderedMatrixMutation k =
      (B.orderedMatrixMutation (σ k)).submatrix σ σ :=
  orderedMatrixMutation_submatrix σ.injective B k

end OrderedMatrixMutationBasic

section OrderedMatrixMutationExtra
variable {K : Type*} [DecidableEq K]

/-- Over `ℤ`, `orderedMatrixMutation` agrees with `TauCeti.matrixMutation` along `refl K`. -/
@[simp, grind =] theorem orderedMatrixMutation_int (B : Matrix K K ℤ) (k : K) :
    B.orderedMatrixMutation k = TauCeti.matrixMutation (Function.Embedding.refl K) B k := by
  ext i j; simp [orderedMatrixMutation_apply, TauCeti.matrixMutation_apply]

/-- Over a linearly ordered commutative ring, matrix mutation commutes with transposition. -/
theorem transpose_orderedMatrixMutation {R : Type*} [CommRing R] [LinearOrder R]
    (B : Matrix K K R) (k : K) :
    (B.orderedMatrixMutation k)ᵀ = Bᵀ.orderedMatrixMutation k := by
  ext i j
  obtain rfl | hi := eq_or_ne i k; · simp
  obtain rfl | hj := eq_or_ne j k; · simp
  simp only [transpose_apply, orderedMatrixMutation_apply_of_ne _ hj hi,
    orderedMatrixMutation_apply_of_ne _ hi hj]
  ring

/-- Over a linearly ordered commutative ring, matrix mutation preserves skew-symmetry. -/
theorem skewSymm_orderedMatrixMutation {R : Type*} [CommRing R] [LinearOrder R]
    {B : Matrix K K R} (hB : Bᵀ = -B) (k : K) :
    (B.orderedMatrixMutation k)ᵀ = -B.orderedMatrixMutation k := by
  rw [transpose_orderedMatrixMutation, hB, orderedMatrixMutation_neg]

private lemma posPart_apply_mono {R S : Type*} [Ring R] [LinearOrder R] [Ring S] [LinearOrder S]
    {φ : R → S} (hφ : Monotone φ) (h0 : φ 0 = 0) (a : R) : φ (a⁺) = (φ a)⁺ := by
  rcases le_total a 0 with ha | ha
  · rw [posPart_eq_zero.mpr ha, h0, posPart_eq_zero.mpr (h0 ▸ hφ ha)]
  · rw [posPart_eq_self.mpr ha, posPart_eq_self.mpr (h0 ▸ hφ ha)]

private lemma negPart_apply_mono {R S : Type*} [Ring R] [LinearOrder R] [Ring S] [LinearOrder S]
    {φ : R → S} (hφ : Monotone φ) (h0 : φ 0 = 0) (hneg : ∀ x, φ (-x) = -φ x) (a : R) :
    φ (a⁻) = (φ a)⁻ := by
  rw [← posPart_neg, posPart_apply_mono hφ h0, hneg, posPart_neg]

/-- Monotone ring homomorphisms commute with `orderedMatrixMutation`. -/
theorem map_orderedMatrixMutation {R S F : Type*} [Ring R] [LinearOrder R] [Ring S]
    [LinearOrder S] [FunLike F R S] [RingHomClass F R S] [OrderHomClass F R S] (φ : F)
    (B : Matrix K K R) (k : K) :
    (B.orderedMatrixMutation k).map φ = (B.map φ).orderedMatrixMutation k := by
  ext i j
  by_cases h : i = k ∨ j = k <;> simp [orderedMatrixMutation_apply, h,
    posPart_apply_mono (OrderHomClass.mono φ) (map_zero φ),
    negPart_apply_mono (OrderHomClass.mono φ) (map_zero φ) (map_neg φ)]

/-- Over any strictly ordered ring `R`, `orderedMatrixMutation` commutes with `Int.cast`. -/
@[simp, grind =] theorem orderedMatrixMutation_map_intCast {R : Type*} [Ring R] [LinearOrder R]
    [IsStrictOrderedRing R] (B : Matrix K K ℤ) (k : K) :
    (B.map (Int.cast : ℤ → R)).orderedMatrixMutation k =
      (TauCeti.matrixMutation (Function.Embedding.refl K) B k).map Int.cast := by
  ext i j
  by_cases h : i = k ∨ j = k <;> simp [orderedMatrixMutation_apply, TauCeti.matrixMutation_apply,
    h, posPart_apply_mono (Int.cast_mono (R := R)) Int.cast_zero,
    negPart_apply_mono (Int.cast_mono (R := R)) Int.cast_zero Int.cast_neg]

/-- `orderedMatrixMutation` in direction `k` is continuous over an ordered topological ring. -/
theorem continuous_orderedMatrixMutation {R : Type*} [TopologicalSpace R] [Ring R]
    [LinearOrder R] [OrderTopology R] [IsTopologicalRing R] (k : K) :
    Continuous fun B : Matrix K K R ↦ B.orderedMatrixMutation k := by
  refine continuous_matrix fun i j ↦ ?_
  let e (a b : K) : Continuous fun B : Matrix K K R ↦ B a b := continuous_id.matrix_elem a b
  by_cases h : i = k ∨ j = k
  · simp only [orderedMatrixMutation_apply, h, ↓reduceIte]; exact (e i j).neg
  · simp only [orderedMatrixMutation_apply, h, ↓reduceIte, posPart_def, negPart_def]
    exact ((e i j).add (((e i k).sup continuous_const).mul ((e k j).sup continuous_const))).sub
      (((e i k).neg.sup continuous_const).mul ((e k j).neg.sup continuous_const))

end OrderedMatrixMutationExtra

/-! ### 2. Word Mutations and Mutation Classes -/

section OrderedWordBasic
variable {K K' R : Type*} [DecidableEq K] [Ring R] [LinearOrder R]

/-- Left-to-right iterated matrix mutation along a finite word `w : List K`. -/
def orderedMatrixAtWord (B : Matrix K K R) (w : List K) : Matrix K K R :=
  w.foldl orderedMatrixMutation B

theorem orderedMatrixAtWord_def (B : Matrix K K R) (w : List K) :
    B.orderedMatrixAtWord w = w.foldl orderedMatrixMutation B := by rfl

@[simp, grind =] theorem orderedMatrixAtWord_nil (B : Matrix K K R) :
    B.orderedMatrixAtWord [] = B := by rfl

@[simp, grind =] theorem orderedMatrixAtWord_cons (B : Matrix K K R) (k : K) (w : List K) :
    B.orderedMatrixAtWord (k :: w) = (B.orderedMatrixMutation k).orderedMatrixAtWord w := by rfl

@[simp, grind =] theorem orderedMatrixAtWord_append (B : Matrix K K R) (w₁ w₂ : List K) :
    B.orderedMatrixAtWord (w₁ ++ w₂) = (B.orderedMatrixAtWord w₁).orderedMatrixAtWord w₂ := by
  exact List.foldl_append

/-- Mutating along `w` and then along `w.reverse` recovers `B`. -/
@[simp, grind =] theorem orderedMatrixAtWord_reverse_cancel (B : Matrix K K R) (w : List K) :
    (B.orderedMatrixAtWord w).orderedMatrixAtWord w.reverse = B := by
  induction w generalizing B with
  | nil => rfl
  | cons k w ih =>
    rw [orderedMatrixAtWord_cons, List.reverse_cons, orderedMatrixAtWord_append, ih]
    exact B.orderedMatrixMutation_orderedMatrixMutation k

@[simp, grind =] theorem orderedMatrixAtWord_neg (B : Matrix K K R) (w : List K) :
    (-B).orderedMatrixAtWord w = -B.orderedMatrixAtWord w := by
  induction w generalizing B with
  | nil => rfl
  | cons k w ih => rw [orderedMatrixAtWord_cons, orderedMatrixMutation_neg, ih]; rfl

/-- Word mutation commutes with injective principal submatrix restriction. -/
theorem orderedMatrixAtWord_submatrix [DecidableEq K'] {f : K' → K}
    (hf : Function.Injective f) (B : Matrix K K R) (w : List K') :
    (B.submatrix f f).orderedMatrixAtWord w =
      (B.orderedMatrixAtWord (w.map f)).submatrix f f := by
  induction w generalizing B with
  | nil => rfl
  | cons k w ih =>
    simp only [orderedMatrixAtWord_cons, List.map_cons, orderedMatrixMutation_submatrix hf, ih]

theorem orderedMatrixAtWord_submatrix_equiv [DecidableEq K'] (σ : K' ≃ K) (B : Matrix K K R)
    (w : List K') :
    (B.submatrix σ σ).orderedMatrixAtWord w =
      (B.orderedMatrixAtWord (w.map σ)).submatrix σ σ :=
  orderedMatrixAtWord_submatrix σ.injective B w

/-- The mutation class (orbit under all finite mutation words) of `B : Matrix K K R`. -/
def orderedMutationClass (B : Matrix K K R) : Set (Matrix K K R) :=
  Set.range B.orderedMatrixAtWord

theorem orderedMutationClass_def (B : Matrix K K R) :
    B.orderedMutationClass = Set.range B.orderedMatrixAtWord := by rfl

/-- Mutation equivalence of matrices `B, B' : Matrix K K R`: `B' ∈ B.orderedMutationClass`. -/
def IsOrderedMutationEquiv (B B' : Matrix K K R) : Prop := B' ∈ B.orderedMutationClass

theorem isOrderedMutationEquiv_def (B B' : Matrix K K R) :
    B.IsOrderedMutationEquiv B' ↔ B' ∈ B.orderedMutationClass := by rfl

theorem isOrderedMutationEquiv_iff {B B' : Matrix K K R} :
    B.IsOrderedMutationEquiv B' ↔ B' ∈ B.orderedMutationClass := by rfl

theorem mem_orderedMutationClass_iff {B B' : Matrix K K R} :
    B' ∈ B.orderedMutationClass ↔ ∃ w : List K, B.orderedMatrixAtWord w = B' := by rfl

@[simp] theorem self_mem_orderedMutationClass (B : Matrix K K R) : B ∈ B.orderedMutationClass := by
  exact ⟨[], rfl⟩

theorem orderedMatrixMutation_mem_orderedMutationClass (B : Matrix K K R) (k : K) :
    B.orderedMatrixMutation k ∈ B.orderedMutationClass := by exact ⟨[k], rfl⟩

theorem orderedMatrixAtWord_mem_orderedMutationClass (B : Matrix K K R) (w : List K) :
    B.orderedMatrixAtWord w ∈ B.orderedMutationClass := by exact ⟨w, rfl⟩

theorem orderedMatrixMutation_mem_orderedMutationClass_of_mem {B B' : Matrix K K R}
    (h : B' ∈ B.orderedMutationClass) (k : K) :
    B'.orderedMatrixMutation k ∈ B.orderedMutationClass := by
  rcases h with ⟨w, rfl⟩; exact ⟨w ++ [k], by rw [orderedMatrixAtWord_append]; rfl⟩

theorem orderedMatrixAtWord_mem_orderedMutationClass_of_mem {B B' : Matrix K K R}
    (h : B' ∈ B.orderedMutationClass) (w : List K) :
    B'.orderedMatrixAtWord w ∈ B.orderedMutationClass := by
  rcases h with ⟨w₀, rfl⟩; exact ⟨w₀ ++ w, B.orderedMatrixAtWord_append w₀ w⟩

/-- Any member `B'` of `B.orderedMutationClass` generates the exact same mutation class. -/
theorem orderedMutationClass_eq_of_mem {B B' : Matrix K K R}
    (h : B' ∈ B.orderedMutationClass) :
    B'.orderedMutationClass = B.orderedMutationClass := by
  rcases h with ⟨w, rfl⟩
  ext A
  refine ⟨fun ⟨w', hA⟩ ↦ ⟨w ++ w', by rw [orderedMatrixAtWord_append, hA]⟩, fun ⟨w', hA⟩ ↦ ?_⟩
  exact ⟨w.reverse ++ w', by
    rw [orderedMatrixAtWord_append, orderedMatrixAtWord_reverse_cancel, hA]⟩

@[simp, grind =] theorem orderedMutationClass_orderedMatrixMutation (B : Matrix K K R) (k : K) :
    (B.orderedMatrixMutation k).orderedMutationClass = B.orderedMutationClass :=
  orderedMutationClass_eq_of_mem (B.orderedMatrixMutation_mem_orderedMutationClass k)

protected theorem IsOrderedMutationEquiv.refl (B : Matrix K K R) :
    B.IsOrderedMutationEquiv B :=
  B.self_mem_orderedMutationClass

protected theorem IsOrderedMutationEquiv.symm {B B' : Matrix K K R}
    (h : B.IsOrderedMutationEquiv B') : B'.IsOrderedMutationEquiv B := by
  rw [isOrderedMutationEquiv_iff, orderedMutationClass_eq_of_mem h]
  exact B.self_mem_orderedMutationClass

protected theorem IsOrderedMutationEquiv.trans {B₁ B₂ B₃ : Matrix K K R}
    (h₁₂ : B₁.IsOrderedMutationEquiv B₂) (h₂₃ : B₂.IsOrderedMutationEquiv B₃) :
    B₁.IsOrderedMutationEquiv B₃ := by
  rwa [isOrderedMutationEquiv_iff, ← orderedMutationClass_eq_of_mem h₁₂]

/-- `IsOrderedMutationEquiv` is an equivalence relation on `Matrix K K R`. -/
theorem equivalence_isOrderedMutationEquiv :
    Equivalence (IsOrderedMutationEquiv (K := K) (R := R)) :=
  ⟨IsOrderedMutationEquiv.refl, IsOrderedMutationEquiv.symm, IsOrderedMutationEquiv.trans⟩

@[simp, grind =] theorem neg_mem_orderedMutationClass_neg_iff {B B' : Matrix K K R} :
    -B' ∈ (-B).orderedMutationClass ↔ B' ∈ B.orderedMutationClass :=
  ⟨fun ⟨w, hw⟩ ↦ ⟨w, neg_inj.mp ((B.orderedMatrixAtWord_neg w).symm.trans hw)⟩,
    fun ⟨w, hw⟩ ↦ ⟨w, (B.orderedMatrixAtWord_neg w).trans (congrArg Neg.neg hw)⟩⟩

theorem mem_orderedMutationClass_neg_iff {B B' : Matrix K K R} :
    B' ∈ (-B).orderedMutationClass ↔ -B' ∈ B.orderedMutationClass := by
  rw [← neg_mem_orderedMutationClass_neg_iff, neg_neg]

private lemma submatrix_equiv_mem_orderedMutationClass [DecidableEq K'] (σ : K' ≃ K)
    {B B' : Matrix K K R} (h : B' ∈ B.orderedMutationClass) :
    B'.submatrix σ σ ∈ (B.submatrix σ σ).orderedMutationClass := by
  rcases h with ⟨w, rfl⟩
  have hcomp : (σ ∘ σ.symm : K → K) = id := funext σ.apply_symm_apply
  exact ⟨w.map σ.symm, by
    rw [orderedMatrixAtWord_submatrix_equiv, List.map_map, hcomp, List.map_id]⟩

@[simp, grind =] theorem submatrix_equiv_mem_orderedMutationClass_iff [DecidableEq K']
    (σ : K' ≃ K) {B B' : Matrix K K R} :
    B'.submatrix σ σ ∈ (B.submatrix σ σ).orderedMutationClass ↔ B' ∈ B.orderedMutationClass :=
  ⟨fun h ↦ by simpa using submatrix_equiv_mem_orderedMutationClass σ.symm h,
    submatrix_equiv_mem_orderedMutationClass σ⟩

theorem mem_orderedMutationClass_submatrix_equiv_iff [DecidableEq K'] (σ : K' ≃ K)
    {B : Matrix K K R} {B' : Matrix K' K' R} :
    B' ∈ (B.submatrix σ σ).orderedMutationClass ↔
      B'.submatrix σ.symm σ.symm ∈ B.orderedMutationClass := by
  rw [← submatrix_equiv_mem_orderedMutationClass_iff σ]; simp

end OrderedWordBasic

section OrderedWordExtra
variable {K : Type*} [DecidableEq K]

/-- Monotone ring homomorphisms commute with `orderedMatrixAtWord`. -/
theorem map_orderedMatrixAtWord {R S F : Type*} [Ring R] [LinearOrder R] [Ring S]
    [LinearOrder S] [FunLike F R S] [RingHomClass F R S] [OrderHomClass F R S] (φ : F)
    (B : Matrix K K R) (w : List K) :
    (B.orderedMatrixAtWord w).map φ = (B.map φ).orderedMatrixAtWord w := by
  induction w generalizing B with
  | nil => rfl
  | cons k w ih => rw [orderedMatrixAtWord_cons, ih, map_orderedMatrixMutation]; rfl

/-- Word mutation preserves skew-symmetry over a linearly ordered commutative ring. -/
theorem skewSymm_orderedMatrixAtWord {R : Type*} [CommRing R] [LinearOrder R]
    {B : Matrix K K R} (hB : Bᵀ = -B) (w : List K) :
    (B.orderedMatrixAtWord w)ᵀ = -B.orderedMatrixAtWord w := by
  induction w generalizing B with
  | nil => exact hB
  | cons k w ih => exact ih (skewSymm_orderedMatrixMutation hB k)

/-- Every matrix in the mutation class of a skew-symmetric matrix is skew-symmetric. -/
theorem skewSymm_of_mem_orderedMutationClass {R : Type*} [CommRing R] [LinearOrder R]
    {B B' : Matrix K K R} (hB : Bᵀ = -B) (hB' : B' ∈ B.orderedMutationClass) :
    B'ᵀ = -B' := by
  rcases hB' with ⟨w, rfl⟩; exact skewSymm_orderedMatrixAtWord hB w

/-- Over a strictly ordered ring `R`, word mutation commutes with `Int.cast`. -/
@[simp, grind =] theorem orderedMatrixAtWord_map_intCast {R : Type*} [Ring R] [LinearOrder R]
    [IsStrictOrderedRing R] (B : Matrix K K ℤ) (w : List K) :
    (B.map (Int.cast : ℤ → R)).orderedMatrixAtWord w =
      (B.orderedMatrixAtWord w).map Int.cast := by
  induction w generalizing B with
  | nil => rfl
  | cons k w ih =>
    rw [orderedMatrixAtWord_cons, orderedMatrixMutation_map_intCast, ← orderedMatrixMutation_int,
      ih, orderedMatrixAtWord_cons]

/-- Word mutation along `w` is continuous over an ordered topological ring. -/
theorem continuous_orderedMatrixAtWord {R : Type*} [TopologicalSpace R] [Ring R]
    [LinearOrder R] [OrderTopology R] [IsTopologicalRing R] (w : List K) :
    Continuous fun B : Matrix K K R ↦ B.orderedMatrixAtWord w := by
  induction w with
  | nil => exact continuous_id
  | cons k w ih => exact ih.comp (continuous_orderedMatrixMutation k)

/-- Sharpness of skew-symmetry on `2 × 2` matrices: mutating `(1 : Matrix (Fin 2) (Fin 2) ℤ)`
at `0` does not equal `-1`. -/
theorem exists_matrix_fin_two_orderedMatrixMutation_ne_neg :
    ∃ B : Matrix (Fin 2) (Fin 2) ℤ, B.orderedMatrixMutation 0 ≠ -B := by
  refine ⟨1, fun h ↦ ?_⟩
  have h11 := congr_fun (congr_fun h 1) 1
  simp [orderedMatrixMutation_apply] at h11

end OrderedWordExtra

end Matrix
