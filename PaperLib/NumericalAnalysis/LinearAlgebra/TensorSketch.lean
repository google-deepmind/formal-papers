module

public import PaperLib.LinearAlgebra.TensorProduct.TuckerOperator
public import PaperLib.NumericalAnalysis.LinearAlgebra.SubspaceEmbedding
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# CountSketch and Pagh's TensorSketch for Kronecker-Structured Linear Algebra

This module develops CountSketch (Charikar–Chen–Farach-Colton; Clarkson–Woodruff) and Pagh's
order-$d$ TensorSketch (Pagh; Avron–Nguyen–Woodruff) for approximate matrix multiplication and
oblivious subspace embeddings under standard Lean axioms:

1. **CountSketch (`Matrix.countSketchOp`)**: sparse sign-hashing matrices, measurability,
   bucket-wise action, and Gram formula $(\Phi^{\top}\Phi)_{ij} = \mathbf{1}_{h(i)=h(j)} s(i)s(j)$.
2. **Order-$d$ TensorSketch (`Matrix.tensorSketchMatrix`)**: modular sum hashes, product signs,
   measurability, and cyclic convolution for $\Phi (A_1 \otimes \cdots \otimes A_d)$.
3. **Hash and Rademacher families (`Matrix.IsThreeWiseUniformHash`,
   `Matrix.IsFourWiseRademacherSign`)**: collision probabilities, 4-moment Wick pairing, i.i.d.
   constructors, and finite product probability spaces.
4. **Second-moment AMM and subspace embeddings**: norm preservation
   $\mathbb{E}[\|\Phi A\|_{\mathrm{F}}^2] = \|A\|_{\mathrm{F}}^2$, the Avron–Nguyen–Woodruff
   $(2 + 3^d)/m$ TensorSketch and $2/m$ CountSketch bounds, Markov corollaries, and CountSketch
   $\gamma$-subspace embeddings on orthonormal ranges.

## Main declarations

- `Matrix.countSketchOp`, `Matrix.measurable_countSketchOp`,
  `Matrix.countSketchOp_mulVec`, `Matrix.countSketchOp_mul_apply`,
  `Matrix.transpose_countSketchOp_mul_countSketchOp_apply`.
- `Matrix.tensorSketchHash`, `Matrix.tensorSketchSign`, `Matrix.tensorSketchMatrix`,
  `Matrix.measurable_tensorSketchMatrix`, `Matrix.tensorSketchMatrix_mul_modeKronOp`.
- `Matrix.IsThreeWiseUniformHash` (`.measureReal_pair_eq`, `.measureReal_triple_eq`,
  `.measureReal_collide_eq`), `Matrix.IsFourWiseRademacherSign` (`.integral_mul_two`,
  `.integral_mul_three`, `.integral_mul_four`), `Matrix.isThreeWiseUniformHash_of_iIndepFun`,
  `Matrix.isFourWiseRademacherSign_of_iIndepFun`, `Matrix.exists_tensorSketch_prob_space`,
  `Matrix.exists_tensorSketch_fin_four_witness`.
- `Matrix.integral_frobenius_norm_sq_countSketch_mul`,
  `Matrix.integral_frobenius_norm_sq_sub_tensorSketch_le`,
  `Matrix.measureReal_frobenius_norm_sq_sub_tensorSketch_le`,
  `Matrix.integral_frobenius_norm_sq_sub_countSketch_le`,
  `Matrix.measureReal_frobenius_norm_sq_sub_countSketch_le`,
  `Matrix.measureReal_countSketch_subspaceEmbedding_orthonormal`.

## References

* Linjian Ma, Edgar Solomonik, *Fast and Accurate Randomized Algorithms for Low-rank Tensor
  Decompositions*, arXiv:2104.01101 (2021) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Matrix InnerProductSpace

namespace Matrix

/-! ### 1. CountSketch matrix and algebraic identities -/

section CountSketch

/-- The `m × n` CountSketch matrix determined by a bucket hash `h : n → Fin m` and column signs
`s : n → R`, with `(b, i)`-entry equal to `s i` if `b = h i` and `0` otherwise. -/
def countSketchOp {m : ℕ} {n R : Type*} [Zero R] (h : n → Fin m) (s : n → R) :
    Matrix (Fin m) n R := Matrix.of fun b i ↦ if b = h i then s i else 0

/-- Definitional expansion of `Matrix.countSketchOp`. -/
theorem countSketchOp_def {m : ℕ} {n R : Type*} [Zero R] (h : n → Fin m) (s : n → R) :
    countSketchOp h s = Matrix.of fun b i ↦ if b = h i then s i else 0 := by rfl

@[simp, grind =]
theorem countSketchOp_apply {m : ℕ} {n R : Type*} [Zero R] (h : n → Fin m) (s : n → R)
    (b : Fin m) (i : n) : countSketchOp h s b i = if b = h i then s i else 0 := by rfl

/-- Entrywise measurability of `ω ↦ countSketchOp (h ω) (s ω)` from coordinate measurability. -/
theorem measurable_countSketchOp {Ω : Type*} [MeasurableSpace Ω] {m : ℕ} {n R : Type*}
    [MeasurableSpace R] [Zero R] {h : Ω → n → Fin m} {s : Ω → n → R}
    (hh : ∀ i, Measurable fun ω ↦ h ω i) (hs : ∀ i, Measurable fun ω ↦ s ω i) :
    Measurable fun ω ↦ countSketchOp (h ω) (s ω) := by
  rw [Matrix.measurable_iff]; intro b i
  have hset : MeasurableSet {ω | b = h ω i} := by
    convert (hh i) (measurableSet_singleton b) using 1; ext ω; simp [eq_comm]
  simpa only [countSketchOp_apply] using Measurable.ite hset (hs i) measurable_const

/-- Bucket-wise formula for `Matrix.countSketchOp` acting on a vector by `mulVec`. -/
theorem countSketchOp_mulVec {m : ℕ} {n R : Type*} [Fintype n] [NonUnitalNonAssocSemiring R]
    (h : n → Fin m) (s : n → R) (v : n → R) (b : Fin m) :
    (countSketchOp h s *ᵥ v) b = ∑ i ∈ Finset.univ.filter (fun i ↦ h i = b), s i * v i := by
  rw [mulVec, dotProduct, Finset.sum_filter]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases eq_or_ne b (h i) with rfl | hb <;> [simp; simp [hb, hb.symm]]

/-- Entrywise formula for left-multiplying a matrix `A` by `Matrix.countSketchOp`. -/
theorem countSketchOp_mul_apply {m : ℕ} {n p R : Type*} [Fintype n]
    [NonUnitalNonAssocSemiring R] (h : n → Fin m) (s : n → R) (A : Matrix n p R)
    (b : Fin m) (j : p) :
    (countSketchOp h s * A) b j = ∑ i ∈ Finset.univ.filter (fun i ↦ h i = b), s i * A i j := by
  simpa only [Matrix.mul_apply, mulVec, dotProduct] using countSketchOp_mulVec h s (A · j) b

/-- Entrywise Gram formula `((countSketchOp h s)ᵀ * countSketchOp h s) i j =
if h i = h j then s i * s j else 0`. -/
theorem transpose_countSketchOp_mul_countSketchOp_apply {m : ℕ} {n R : Type*}
    [NonUnitalNonAssocSemiring R] (h : n → Fin m) (s : n → R) (i j : n) :
    ((countSketchOp h s)ᵀ * countSketchOp h s) i j =
      if h i = h j then s i * s j else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (h i)]
  · simp only [transpose_apply, countSketchOp_apply, ↓reduceIte]; split_ifs <;> simp
  · intro b _ hb; simp [transpose_apply, countSketchOp_apply, hb]
  · intro hmem; exact absurd (Finset.mem_univ (h i)) hmem

end CountSketch

/-! ### 2. Pagh's order-`d` TensorSketch and Kronecker cyclic convolution -/

section TensorSketchAlgebra

/-- Modular sum hash `i ↦ ∑ k, H k (i k)` in `Fin m` for an order-`d` TensorSketch. -/
def tensorSketchHash {d m : ℕ} [NeZero m] {α : Fin d → Type*}
    (H : (k : Fin d) → α k → Fin m) (i : (k : Fin d) → α k) : Fin m := ∑ k : Fin d, H k (i k)

/-- Definitional expansion of `Matrix.tensorSketchHash`. -/
theorem tensorSketchHash_def {d m : ℕ} [NeZero m] {α : Fin d → Type*}
    (H : (k : Fin d) → α k → Fin m) : tensorSketchHash H = fun i ↦ ∑ k : Fin d, H k (i k) := by rfl

@[simp, grind =]
theorem tensorSketchHash_apply {d m : ℕ} [NeZero m] {α : Fin d → Type*}
    (H : (k : Fin d) → α k → Fin m) (i : (k : Fin d) → α k) :
    tensorSketchHash H i = ∑ k : Fin d, H k (i k) := by rfl

/-- Product sign `i ↦ ∏ k, S k (i k)` for an order-`d` TensorSketch. -/
def tensorSketchSign {d : ℕ} {α : Fin d → Type*} {R : Type*} [CommMonoid R]
    (S : (k : Fin d) → α k → R) (i : (k : Fin d) → α k) : R := ∏ k : Fin d, S k (i k)

/-- Definitional expansion of `Matrix.tensorSketchSign`. -/
theorem tensorSketchSign_def {d : ℕ} {α : Fin d → Type*} {R : Type*} [CommMonoid R]
    (S : (k : Fin d) → α k → R) : tensorSketchSign S = fun i ↦ ∏ k : Fin d, S k (i k) := by rfl

@[simp, grind =]
theorem tensorSketchSign_apply {d : ℕ} {α : Fin d → Type*} {R : Type*} [CommMonoid R]
    (S : (k : Fin d) → α k → R) (i : (k : Fin d) → α k) :
    tensorSketchSign S i = ∏ k : Fin d, S k (i k) := by rfl

/-- Pagh's order-`d` TensorSketch matrix from mode hashes `H` and mode signs `S`. -/
def tensorSketchMatrix {d m : ℕ} [NeZero m] {α : Fin d → Type*} {R : Type*} [CommSemiring R]
    (H : (k : Fin d) → α k → Fin m) (S : (k : Fin d) → α k → R) :
    Matrix (Fin m) ((k : Fin d) → α k) R :=
  countSketchOp (tensorSketchHash H) (tensorSketchSign S)

/-- Definitional expansion of `Matrix.tensorSketchMatrix`. -/
theorem tensorSketchMatrix_def {d m : ℕ} [NeZero m] {α : Fin d → Type*} {R : Type*}
    [CommSemiring R] (H : (k : Fin d) → α k → Fin m) (S : (k : Fin d) → α k → R) :
    tensorSketchMatrix H S = countSketchOp (tensorSketchHash H) (tensorSketchSign S) := by rfl

@[simp, grind =]
theorem tensorSketchMatrix_apply {d m : ℕ} [NeZero m] {α : Fin d → Type*} {R : Type*}
    [CommSemiring R] (H : (k : Fin d) → α k → Fin m) (S : (k : Fin d) → α k → R)
    (b : Fin m) (i : (k : Fin d) → α k) :
    tensorSketchMatrix H S b i =
      if b = ∑ k : Fin d, H k (i k) then ∏ k : Fin d, S k (i k) else 0 := by rfl

/-- Entrywise measurability of Pagh's order-`d` TensorSketch matrix from mode measurability. -/
theorem measurable_tensorSketchMatrix {Ω : Type*} [MeasurableSpace Ω] {d m : ℕ} [NeZero m]
    {α : Fin d → Type*} {R : Type*} [CommSemiring R] [MeasurableSpace R] [MeasurableMul₂ R]
    {H : (k : Fin d) → Ω → α k → Fin m} {S : (k : Fin d) → Ω → α k → R}
    (hH : ∀ k i, Measurable fun ω ↦ H k ω i) (hS : ∀ k i, Measurable fun ω ↦ S k ω i) :
    Measurable fun ω ↦ tensorSketchMatrix (fun k ↦ H k ω) (fun k ↦ S k ω) := by
  simp only [tensorSketchMatrix_def]
  exact measurable_countSketchOp
    (fun i ↦ by simpa only [tensorSketchHash_apply] using
      Finset.measurable_sum Finset.univ fun k _ ↦ hH k (i k))
    (fun i ↦ by simpa only [tensorSketchSign_apply] using
      Finset.measurable_prod Finset.univ fun k _ ↦ hS k (i k))

/-- **Pagh's cyclic convolution identity for Kronecker products.** Applying an order-`d`
TensorSketch matrix to `modeKronOp A` equals the `d`-fold cyclic convolution over `Fin m` of the
mode-wise CountSketched factors `countSketchOp (H k) (S k) * A k`. -/
theorem tensorSketchMatrix_mul_modeKronOp {d m : ℕ} [NeZero m] {α β : Fin d → Type*}
    [∀ k, Fintype (α k)] {R : Type*} [CommSemiring R]
    (H : (k : Fin d) → α k → Fin m) (S : (k : Fin d) → α k → R)
    (A : (k : Fin d) → Matrix (α k) (β k) R) (b : Fin m) (j : (k : Fin d) → β k) :
    (tensorSketchMatrix H S * modeKronOp A) b j =
      ∑ c ∈ Finset.univ.filter (fun c : Fin d → Fin m ↦ ∑ k, c k = b),
        ∏ k : Fin d, (countSketchOp (H k) (S k) * A k) (c k) (j k) := by
  classical
  simp only [Matrix.mul_apply, Fintype.prod_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : (∑ k : Fin d, H k (i k)) = b
  · rw [Finset.sum_eq_single (fun k ↦ H k (i k))]
    · simp [hi.symm, Finset.prod_mul_distrib]
    · intro c _ hc; obtain ⟨k, hk⟩ := Function.ne_iff.mp hc
      exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])
    · intro hmem; exact absurd (by simp [hi]) hmem
  · simp only [tensorSketchMatrix_apply, show b ≠ ∑ k : Fin d, H k (i k) from Ne.symm hi,
      ↓reduceIte, zero_mul]
    refine (Finset.sum_eq_zero fun c hc ↦ ?_).symm
    obtain ⟨k, hk⟩ := Function.ne_iff.mp
      (show c ≠ fun k ↦ H k (i k) from fun heq ↦ hi (heq ▸ (Finset.mem_filter.mp hc).2))
    exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])

end TensorSketchAlgebra

/-! ### 3. Limited-independence hashes, Rademacher signs, moments, and witnesses -/

section HashAndSignFamilies

/-- A random hash family `H : Ω → α → Fin m` is *3-wise independent uniform* under `μ` if every
coordinate is measurable, uniformly distributed on `Fin m`, and pairwise and 3-wise independent. -/
def IsThreeWiseUniformHash {Ω α : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {m : ℕ} (H : Ω → α → Fin m) : Prop :=
  (∀ i, Measurable fun ω ↦ H ω i) ∧ (∀ i b, μ.real {ω | H ω i = b} = 1 / (m : ℝ)) ∧
  (∀ i₁ i₂, i₁ ≠ i₂ → IndepFun (fun ω ↦ H ω i₁) (fun ω ↦ H ω i₂) μ) ∧
  (∀ i₁ i₂ i₃, i₁ ≠ i₂ → i₁ ≠ i₃ → i₂ ≠ i₃ →
    IndepFun (fun ω ↦ (H ω i₁, H ω i₂)) (fun ω ↦ H ω i₃) μ)

/-- Definitional characterization of `Matrix.IsThreeWiseUniformHash`. -/
theorem isThreeWiseUniformHash_def {Ω α : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {m : ℕ} (H : Ω → α → Fin m) : IsThreeWiseUniformHash μ H ↔
      (∀ i, Measurable fun ω ↦ H ω i) ∧ (∀ i b, μ.real {ω | H ω i = b} = 1 / (m : ℝ)) ∧
      (∀ i₁ i₂, i₁ ≠ i₂ → IndepFun (fun ω ↦ H ω i₁) (fun ω ↦ H ω i₂) μ) ∧
      (∀ i₁ i₂ i₃, i₁ ≠ i₂ → i₁ ≠ i₃ → i₂ ≠ i₃ →
        IndepFun (fun ω ↦ (H ω i₁, H ω i₂)) (fun ω ↦ H ω i₃) μ) := by rfl

@[simp, grind =]
theorem isThreeWiseUniformHash_iff {Ω α : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {m : ℕ} {H : Ω → α → Fin m} : IsThreeWiseUniformHash μ H ↔
      (∀ i, Measurable fun ω ↦ H ω i) ∧ (∀ i b, μ.real {ω | H ω i = b} = 1 / (m : ℝ)) ∧
      (∀ i₁ i₂, i₁ ≠ i₂ → IndepFun (fun ω ↦ H ω i₁) (fun ω ↦ H ω i₂) μ) ∧
      (∀ i₁ i₂ i₃, i₁ ≠ i₂ → i₁ ≠ i₃ → i₂ ≠ i₃ →
        IndepFun (fun ω ↦ (H ω i₁, H ω i₂)) (fun ω ↦ H ω i₃) μ) := by rfl

/-- Coordinate measurability of a 3-wise independent uniform hash family. -/
theorem IsThreeWiseUniformHash.measurable {Ω α : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {m : ℕ} {H : Ω → α → Fin m} (hH : IsThreeWiseUniformHash μ H) (i : α) :
    Measurable fun ω ↦ H ω i := (isThreeWiseUniformHash_iff.mp hH).1 i

/-- Product-space measurability of `H : Ω → α → Fin m` for a 3-wise independent uniform hash. -/
theorem IsThreeWiseUniformHash.measurable_pi {Ω α : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {m : ℕ} {H : Ω → α → Fin m} (hH : IsThreeWiseUniformHash μ H) :
    Measurable H := measurable_pi_iff.mpr hH.measurable

/-- Marginal bucket probability `1 / m` of a 3-wise independent uniform hash family. -/
theorem IsThreeWiseUniformHash.measureReal_eq {Ω α : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {m : ℕ} {H : Ω → α → Fin m} (hH : IsThreeWiseUniformHash μ H) (i : α) (b : Fin m) :
    μ.real {ω | H ω i = b} = 1 / (m : ℝ) := (isThreeWiseUniformHash_iff.mp hH).2.1 i b

/-- Pairwise joint bucket probability `1 / m ^ 2` for distinct keys under a 3-wise uniform hash. -/
theorem IsThreeWiseUniformHash.measureReal_pair_eq {Ω α : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {m : ℕ} {H : Ω → α → Fin m} (hH : IsThreeWiseUniformHash μ H)
    {i₁ i₂ : α} (hne : i₁ ≠ i₂) (b₁ b₂ : Fin m) :
    μ.real {ω | H ω i₁ = b₁ ∧ H ω i₂ = b₂} = 1 / (m : ℝ) ^ 2 := by
  have hreal := congrArg ENNReal.toReal (indepFun_iff_measure_inter_preimage_eq_mul.mp
    ((isThreeWiseUniformHash_iff.mp hH).2.2.1 i₁ i₂ hne) {b₁} {b₂}
    (measurableSet_singleton b₁) (measurableSet_singleton b₂))
  rw [ENNReal.toReal_mul] at hreal
  change μ.real {ω | H ω i₁ = b₁ ∧ H ω i₂ = b₂} =
    μ.real {ω | H ω i₁ = b₁} * μ.real {ω | H ω i₂ = b₂} at hreal
  rw [hreal, hH.measureReal_eq i₁ b₁, hH.measureReal_eq i₂ b₂]; ring

/-- Triple joint bucket probability `1 / m ^ 3` for pairwise distinct keys. -/
theorem IsThreeWiseUniformHash.measureReal_triple_eq {Ω α : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {m : ℕ} {H : Ω → α → Fin m} (hH : IsThreeWiseUniformHash μ H)
    {i₁ i₂ i₃ : α} (h12 : i₁ ≠ i₂) (h13 : i₁ ≠ i₃) (h23 : i₂ ≠ i₃) (b₁ b₂ b₃ : Fin m) :
    μ.real {ω | H ω i₁ = b₁ ∧ H ω i₂ = b₂ ∧ H ω i₃ = b₃} = 1 / (m : ℝ) ^ 3 := by
  have hreal := congrArg ENNReal.toReal (indepFun_iff_measure_inter_preimage_eq_mul.mp
    ((isThreeWiseUniformHash_iff.mp hH).2.2.2 i₁ i₂ i₃ h12 h13 h23) {(b₁, b₂)} {b₃}
    (measurableSet_singleton (b₁, b₂)) (measurableSet_singleton b₃))
  rw [ENNReal.toReal_mul] at hreal
  change μ.real ((fun ω ↦ (H ω i₁, H ω i₂)) ⁻¹' {(b₁, b₂)} ∩ (fun ω ↦ H ω i₃) ⁻¹' {b₃}) =
    μ.real ((fun ω ↦ (H ω i₁, H ω i₂)) ⁻¹' {(b₁, b₂)}) * μ.real {ω | H ω i₃ = b₃} at hreal
  rw [show ((fun ω ↦ (H ω i₁, H ω i₂)) ⁻¹' {(b₁, b₂)} ∩ (fun ω ↦ H ω i₃) ⁻¹' {b₃}) =
      {ω | H ω i₁ = b₁ ∧ H ω i₂ = b₂ ∧ H ω i₃ = b₃} by ext ω; simp [and_assoc],
    show (fun ω ↦ (H ω i₁, H ω i₂)) ⁻¹' {(b₁, b₂)} = {ω | H ω i₁ = b₁ ∧ H ω i₂ = b₂} by ext ω; simp,
    hH.measureReal_pair_eq h12 b₁ b₂, hH.measureReal_eq i₃ b₃] at hreal; rw [hreal]; ring

/-- Pairwise hash collision probability `μ.real {ω | H ω i₁ = H ω i₂} = 1 / m` for `i₁ ≠ i₂`. -/
theorem IsThreeWiseUniformHash.measureReal_collide_eq {Ω α : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {m : ℕ} [NeZero m] {H : Ω → α → Fin m}
    (hH : IsThreeWiseUniformHash μ H) {i₁ i₂ : α} (hne : i₁ ≠ i₂) :
    μ.real {ω | H ω i₁ = H ω i₂} = 1 / (m : ℝ) := by
  rw [show {ω | H ω i₁ = H ω i₂} =
      ⋃ b ∈ (Finset.univ : Finset (Fin m)), {ω | H ω i₁ = b ∧ H ω i₂ = b} by ext ω; simp [eq_comm],
    measureReal_biUnion_finset]
  · simp only [hH.measureReal_pair_eq hne, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m); field_simp
  · intro b₁ _ b₂ _ hb; exact Set.disjoint_left.mpr fun _ hω₁ hω₂ ↦ hb (hω₁.1.symm.trans hω₂.1)
  · exact fun b _ ↦ ((hH.measurable i₁) (measurableSet_singleton b)).inter
      ((hH.measurable i₂) (measurableSet_singleton b))

/-- A random sign family `S : Ω → α → ℝ` is a *4-wise independent Rademacher family* under `μ` if
every coordinate is measurable, `{1, -1}`-valued, centered, and `2`-, `3`-, `4`-wise independent. -/
def IsFourWiseRademacherSign {Ω α : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (S : Ω → α → ℝ) : Prop :=
  (∀ i, Measurable fun ω ↦ S ω i) ∧ (∀ ω i, S ω i = 1 ∨ S ω i = -1) ∧ (∀ i, ∫ ω, S ω i ∂μ = 0) ∧
  (∀ i₁ i₂, i₁ ≠ i₂ → IndepFun (fun ω ↦ S ω i₁) (fun ω ↦ S ω i₂) μ) ∧
  (∀ i₁ i₂ i₃, Function.Injective ![i₁, i₂, i₃] →
    iIndepFun (fun t : Fin 3 ↦ fun ω ↦ S ω (![i₁, i₂, i₃] t)) μ) ∧
  (∀ i₁ i₂ i₃ i₄, Function.Injective ![i₁, i₂, i₃, i₄] →
    iIndepFun (fun t : Fin 4 ↦ fun ω ↦ S ω (![i₁, i₂, i₃, i₄] t)) μ)

/-- Definitional characterization of `Matrix.IsFourWiseRademacherSign`. -/
theorem isFourWiseRademacherSign_def {Ω α : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (S : Ω → α → ℝ) : IsFourWiseRademacherSign μ S ↔
      (∀ i, Measurable fun ω ↦ S ω i) ∧ (∀ ω i, S ω i = 1 ∨ S ω i = -1) ∧ (∀ i, ∫ ω, S ω i ∂μ = 0) ∧
      (∀ i₁ i₂, i₁ ≠ i₂ → IndepFun (fun ω ↦ S ω i₁) (fun ω ↦ S ω i₂) μ) ∧
      (∀ i₁ i₂ i₃, Function.Injective ![i₁, i₂, i₃] →
        iIndepFun (fun t : Fin 3 ↦ fun ω ↦ S ω (![i₁, i₂, i₃] t)) μ) ∧
      (∀ i₁ i₂ i₃ i₄, Function.Injective ![i₁, i₂, i₃, i₄] →
        iIndepFun (fun t : Fin 4 ↦ fun ω ↦ S ω (![i₁, i₂, i₃, i₄] t)) μ) := by rfl

@[simp, grind =]
theorem isFourWiseRademacherSign_iff {Ω α : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {S : Ω → α → ℝ} : IsFourWiseRademacherSign μ S ↔
      (∀ i, Measurable fun ω ↦ S ω i) ∧ (∀ ω i, S ω i = 1 ∨ S ω i = -1) ∧ (∀ i, ∫ ω, S ω i ∂μ = 0) ∧
      (∀ i₁ i₂, i₁ ≠ i₂ → IndepFun (fun ω ↦ S ω i₁) (fun ω ↦ S ω i₂) μ) ∧
      (∀ i₁ i₂ i₃, Function.Injective ![i₁, i₂, i₃] →
        iIndepFun (fun t : Fin 3 ↦ fun ω ↦ S ω (![i₁, i₂, i₃] t)) μ) ∧
      (∀ i₁ i₂ i₃ i₄, Function.Injective ![i₁, i₂, i₃, i₄] →
        iIndepFun (fun t : Fin 4 ↦ fun ω ↦ S ω (![i₁, i₂, i₃, i₄] t)) μ) := by rfl

/-- Coordinate measurability of a 4-wise independent Rademacher sign family. -/
theorem IsFourWiseRademacherSign.measurable {Ω α : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {S : Ω → α → ℝ} (hS : IsFourWiseRademacherSign μ S) (i : α) :
    Measurable fun ω ↦ S ω i := (isFourWiseRademacherSign_iff.mp hS).1 i

/-- Product-space measurability of `S : Ω → α → ℝ` for a 4-wise independent Rademacher family. -/
theorem IsFourWiseRademacherSign.measurable_pi {Ω α : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {S : Ω → α → ℝ} (hS : IsFourWiseRademacherSign μ S) :
    Measurable S := measurable_pi_iff.mpr hS.measurable

private lemma IsFourWiseRademacherSign.mul_self_eq_one {Ω α : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {S : Ω → α → ℝ} (hS : IsFourWiseRademacherSign μ S) (ω : Ω) (i : α) :
    S ω i * S ω i = 1 := by
  rcases (isFourWiseRademacherSign_iff.mp hS).2.1 ω i with h | h <;> simp [h]

private lemma IsFourWiseRademacherSign.abs_eq_one {Ω α : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {S : Ω → α → ℝ} (hS : IsFourWiseRademacherSign μ S) (ω : Ω) (i : α) :
    |S ω i| = 1 := by rcases (isFourWiseRademacherSign_iff.mp hS).2.1 ω i with h | h <;> simp [h]

/-- Second-moment orthogonality `∫ ω, S ω a * S ω b ∂μ = if a = b then 1 else 0`. -/
theorem IsFourWiseRademacherSign.integral_mul_two {Ω α : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] [DecidableEq α] {S : Ω → α → ℝ}
    (hS : IsFourWiseRademacherSign μ S) (a b : α) :
    ∫ ω, S ω a * S ω b ∂μ = if a = b then 1 else 0 := by
  have hS' := isFourWiseRademacherSign_iff.mp hS
  by_cases hab : a = b
  · subst hab; simp [hS.mul_self_eq_one]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hab]
    have hind := (hS'.2.2.2.1 a b hab).integral_mul_eq_mul_integral
      (hS.measurable a).aestronglyMeasurable (hS.measurable b).aestronglyMeasurable
    change ∫ ω, S ω a * S ω b ∂μ = (∫ ω, S ω a ∂μ) * ∫ ω, S ω b ∂μ at hind
    rw [hind, hS'.2.2.1 a, zero_mul]

/-- Third moments of a 4-wise independent Rademacher family vanish. -/
theorem IsFourWiseRademacherSign.integral_mul_three {Ω α : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {S : Ω → α → ℝ} (hS : IsFourWiseRademacherSign μ S) (a b c : α) :
    ∫ ω, S ω a * S ω b * S ω c ∂μ = 0 := by
  have hS' := isFourWiseRademacherSign_iff.mp hS
  by_cases hab : a = b
  · subst hab; simpa only [hS.mul_self_eq_one, one_mul] using hS'.2.2.1 c
  by_cases hac : a = c
  · subst hac; rw [integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ show
      S ω a * S ω b * S ω a = S ω b by linear_combination S ω b * hS.mul_self_eq_one ω a)]
    exact hS'.2.2.1 b
  by_cases hbc : b = c
  · subst hbc; rw [integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by
      rw [mul_assoc, hS.mul_self_eq_one, mul_one])]; exact hS'.2.2.1 a
  have hpw : Function.Injective ![a, b, c] := by
    intro x y hxy; fin_cases x <;> fin_cases y <;> simp_all [Ne.symm]
  have hind := (hS'.2.2.2.2.1 a b c hpw).integral_prod_eq_prod_integral
    fun t ↦ (hS.measurable (![a, b, c] t)).aestronglyMeasurable
  change ∫ ω, ∏ t : Fin 3, S ω (![a, b, c] t) ∂μ = ∏ t : Fin 3, ∫ ω, S ω (![a, b, c] t) ∂μ at hind
  rw [show (fun ω ↦ ∏ t : Fin 3, S ω (![a, b, c] t)) = fun ω ↦ S ω a * S ω b * S ω c by
      ext ω; simp [Fin.prod_univ_three, mul_assoc], Fin.prod_univ_three] at hind
  rw [hind]; simp [hS'.2.2.1]

/-- **4-moment Wick pairing identity for 4-wise independent Rademacher signs.** Under a probability
measure `μ`, `∫ ω, S ω a * S ω b * S ω c * S ω e ∂μ` equals `1` if `(a, b, c, e)` pairs into two
equal pairs and `0` otherwise. -/
theorem IsFourWiseRademacherSign.integral_mul_four {Ω α : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] [DecidableEq α] {S : Ω → α → ℝ}
    (hS : IsFourWiseRademacherSign μ S) (a b c e : α) :
    ∫ ω, S ω a * S ω b * S ω c * S ω e ∂μ =
      if (a = b ∧ c = e) ∨ (a = c ∧ b = e) ∨ (a = e ∧ b = c) then 1 else 0 := by
  have hS' := isFourWiseRademacherSign_iff.mp hS
  have hred (x u v : α)
      (heq : ∀ ω, S ω a * S ω b * S ω c * S ω e = (S ω x * S ω x) * (S ω u * S ω v)) :
      ∫ ω, S ω a * S ω b * S ω c * S ω e ∂μ = if u = v then 1 else 0 := by
    rw [integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by
      rw [heq ω, hS.mul_self_eq_one, one_mul]), hS.integral_mul_two u v]
  by_cases hab : a = b
  · rw [hred a c e (fun ω ↦ by subst hab; ring)]
    refine if_congr ⟨fun h ↦ Or.inl ⟨hab, h⟩, ?_⟩ rfl rfl
    rintro (⟨_, h⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) <;>
      [exact h; exact h1.symm.trans (hab.trans h2); exact h2.symm.trans (hab.symm.trans h1)]
  by_cases hac : a = c
  · rw [hred a b e (fun ω ↦ by subst hac; ring)]
    refine if_congr ⟨fun h ↦ Or.inr (Or.inl ⟨hac, h⟩), ?_⟩ rfl rfl
    rintro (⟨h1, _⟩ | ⟨_, h⟩ | ⟨_, h2⟩) <;>
      [exact absurd h1 hab; exact h; exact absurd (hac.trans h2.symm) hab]
  by_cases hae : a = e
  · rw [hred a b c (fun ω ↦ by subst hae; ring)]
    refine if_congr ⟨fun h ↦ Or.inr (Or.inr ⟨hae, h⟩), ?_⟩ rfl rfl
    rintro (⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h⟩) <;>
      [exact absurd h1 hab; exact absurd h1 hac; exact h]
  simp only [hab, hac, hae, false_and, or_self, ↓reduceIte]
  by_cases hbc : b = c
  · rw [hred b a e (fun ω ↦ by subst hbc; ring), ite_eq_right_iff.mpr fun h ↦ absurd h hae]
  by_cases hbe : b = e
  · rw [hred b a c (fun ω ↦ by subst hbe; ring), ite_eq_right_iff.mpr fun h ↦ absurd h hac]
  by_cases hce : c = e
  · rw [hred c a b (fun ω ↦ by subst hce; ring), ite_eq_right_iff.mpr fun h ↦ absurd h hab]
  have hpw : Function.Injective ![a, b, c, e] := by
    intro x y hxy; fin_cases x <;> fin_cases y <;> simp_all [Ne.symm]
  have hind := (hS'.2.2.2.2.2 a b c e hpw).integral_prod_eq_prod_integral
    fun t ↦ (hS.measurable (![a, b, c, e] t)).aestronglyMeasurable
  change ∫ ω, ∏ t : Fin 4, S ω (![a, b, c, e] t) ∂μ =
    ∏ t : Fin 4, ∫ ω, S ω (![a, b, c, e] t) ∂μ at hind
  rw [show (fun ω ↦ ∏ t : Fin 4, S ω (![a, b, c, e] t)) = fun ω ↦ S ω a * S ω b * S ω c * S ω e by
      ext ω; simp [Fin.prod_univ_four, mul_assoc], Fin.prod_univ_four] at hind
  rw [hind]; simp [hS'.2.2.1]

/-- Mutually independent (`iIndepFun`) uniform bucket hashes form a 3-wise independent uniform hash
family. -/
theorem isThreeWiseUniformHash_of_iIndepFun {Ω α : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {m : ℕ} {H : Ω → α → Fin m} (hmeas : ∀ i, Measurable fun ω ↦ H ω i)
    (hunif : ∀ i b, μ.real {ω | H ω i = b} = 1 / (m : ℝ)) (hind : iIndepFun (fun i ω ↦ H ω i) μ) :
    IsThreeWiseUniformHash μ H :=
  isThreeWiseUniformHash_iff.mpr ⟨hmeas, hunif, fun _ _ hne ↦ hind.indepFun hne,
    fun i₁ i₂ i₃ _ h13 h23 ↦ hind.indepFun_prodMk hmeas i₁ i₂ i₃ h13 h23⟩

/-- Mutually independent (`iIndepFun`) Rademacher random variables form a 4-wise independent
Rademacher sign family. -/
theorem isFourWiseRademacherSign_of_iIndepFun {Ω α : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {S : Ω → α → ℝ} (hmeas : ∀ i, Measurable fun ω ↦ S ω i)
    (hval : ∀ ω i, S ω i = 1 ∨ S ω i = -1) (hmean : ∀ i, ∫ ω, S ω i ∂μ = 0)
    (hind : iIndepFun (fun i ω ↦ S ω i) μ) : IsFourWiseRademacherSign μ S :=
  isFourWiseRademacherSign_iff.mpr ⟨hmeas, hval, hmean, fun _ _ hne ↦ hind.indepFun hne,
    fun _ _ _ hpw ↦ hind.precomp hpw, fun _ _ _ _ hpw ↦ hind.precomp hpw⟩

private def finUniformMeasure (m : ℕ) : Measure (Fin m) := (m : ℝ≥0∞)⁻¹ • Measure.count

private lemma isProbabilityMeasure_finUniformMeasure (m : ℕ) [NeZero m] :
    IsProbabilityMeasure (finUniformMeasure m) := ⟨by
  simp only [finUniformMeasure, smul_apply, Measure.count_univ, ENat.card_eq_coe_fintype_card,
    Fintype.card_fin, ENat.toENNReal_coe, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (NeZero.ne m)) (ENNReal.natCast_ne_top m)⟩

private lemma finUniformMeasure_real_singleton (m : ℕ) (b : Fin m) :
    (finUniformMeasure m).real {b} = 1 / (m : ℝ) := by
  simp [Measure.real, finUniformMeasure, smul_apply]

private lemma iIndepFun_of_measurePreserving {X Y ι : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] {μX : Measure X} {μY : Measure Y} {g : X → Y}
    (hg : MeasurePreserving g μX μY) {β : ι → Type*} [∀ i, MeasurableSpace (β i)]
    {f : ∀ i, Y → β i} (hf_meas : ∀ i, Measurable (f i)) (hf : iIndepFun f μY) :
    iIndepFun (fun i x ↦ f i (g x)) μX := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hf ⊢; intro T sets hsets
  have hm_inter := Finset.measurableSet_biInter T fun i hi ↦ hf_meas i (hsets i hi)
  rw [show (⋂ i ∈ T, (fun x ↦ f i (g x)) ⁻¹' sets i) = g ⁻¹' (⋂ i ∈ T, f i ⁻¹' sets i) by
      ext x; simp, hg.measure_preimage hm_inter.nullMeasurableSet, hf T hsets]
  exact Finset.prod_congr rfl fun i hi ↦
    (hg.measure_preimage (hf_meas i (hsets i hi)).nullMeasurableSet).symm

/-- **Joint probability-space existence for Pagh's order-`d` TensorSketch.** For every order `d`,
bucket count `m` (`[NeZero m]`), and finite mode index family `α : Fin d → Type u`, there exist a
probability space `(Ω, μ)` and hash/sign families `(H, S)` jointly satisfying all independence,
3-wise uniformity, and 4-wise Rademacher assumptions. -/
theorem exists_tensorSketch_prob_space.{u} (d m : ℕ) [NeZero m] (α : Fin d → Type u)
    [∀ k, Finite (α k)] :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (μ : Measure Ω)
      (H : (k : Fin d) → Ω → α k → Fin m) (S : (k : Fin d) → Ω → α k → ℝ),
      IsProbabilityMeasure μ ∧ iIndepFun (fun k ω ↦ (H k ω, S k ω)) μ ∧
      (∀ k, IndepFun (H k) (S k) μ) ∧ (∀ k, IsThreeWiseUniformHash μ (H k)) ∧
      (∀ k, IsFourWiseRademacherSign μ (S k)) := by
  let _ : ∀ k, Fintype (α k) := fun k ↦ Fintype.ofFinite (α k)
  let _ : IsProbabilityMeasure (finUniformMeasure m) := isProbabilityMeasure_finUniformMeasure m
  let _ : IsProbabilityMeasure (finUniformMeasure 2) := isProbabilityMeasure_finUniformMeasure 2
  let μH : ∀ k : Fin d, Measure (α k → Fin m) := fun k ↦ Measure.pi fun _ ↦ finUniformMeasure m
  let μB : ∀ k : Fin d, Measure (α k → Fin 2) := fun k ↦ Measure.pi fun _ ↦ finUniformMeasure 2
  let μMode : ∀ k : Fin d, Measure ((α k → Fin m) × (α k → Fin 2)) := fun k ↦ (μH k).prod (μB k)
  let Ω : Type u := ∀ k : Fin d, (α k → Fin m) × (α k → Fin 2)
  let μ : Measure Ω := Measure.pi μMode
  let rad : Fin 2 → ℝ := fun t ↦ if t = 0 then 1 else -1
  have hrad_meas : Measurable rad := measurable_of_finite rad
  let H : (k : Fin d) → Ω → α k → Fin m := fun k ω ↦ (ω k).1
  let S : (k : Fin d) → Ω → α k → ℝ := fun k ω i ↦ rad ((ω k).2 i)
  have hmeas_eval : ∀ k : Fin d, Measurable (fun ω : Ω ↦ ω k) := measurable_pi_apply
  refine ⟨Ω, inferInstance, μ, H, S, inferInstance, ?_, ?_, ?_, ?_⟩
  · exact (iIndepFun_pi fun _ ↦ measurable_id.aemeasurable).comp
      (fun (k : Fin d) (p : (α k → Fin m) × (α k → Fin 2)) ↦ (p.1, fun i ↦ rad (p.2 i)))
      fun k ↦ measurable_fst.prodMk (measurable_pi_iff.mpr fun i ↦
        hrad_meas.comp ((measurable_pi_apply i).comp measurable_snd))
  · intro k
    have hmp_mode := measurePreserving_eval μMode k
    have hcompS : Measurable (fun b : α k → Fin 2 ↦ fun i ↦ rad (b i)) :=
      measurable_pi_iff.mpr fun i ↦ hrad_meas.comp (measurable_pi_apply i)
    have hprod' := (indepFun_prod (μ := μH k) (ν := μB k) measurable_id measurable_id).comp
      measurable_id hcompS
    rw [indepFun_iff_measure_inter_preimage_eq_mul] at hprod' ⊢; intro s t hs ht
    let fS : (α k → Fin m) × (α k → Fin 2) → α k → ℝ := fun p i ↦ rad (p.2 i)
    have hfS_meas : Measurable fS := hcompS.comp measurable_snd
    rw [show H k ⁻¹' s = Function.eval k ⁻¹' (Prod.fst ⁻¹' s) from rfl,
      show S k ⁻¹' t = Function.eval k ⁻¹' (fS ⁻¹' t) from rfl, ← Set.preimage_inter,
      hmp_mode.measure_preimage ((measurable_fst hs).inter (hfS_meas ht)).nullMeasurableSet,
      hmp_mode.measure_preimage (measurable_fst hs).nullMeasurableSet,
      hmp_mode.measure_preimage (hfS_meas ht).nullMeasurableSet]
    exact hprod' s t hs ht
  · intro k
    have hmp_H : MeasurePreserving (Prod.fst ∘ Function.eval k) μ (μH k) :=
      (MeasureTheory.measurePreserving_fst (μ := μH k) (ν := μB k)).comp
        (measurePreserving_eval μMode k)
    refine isThreeWiseUniformHash_of_iIndepFun
      (fun i ↦ (measurable_pi_apply i).comp (measurable_fst.comp (hmeas_eval k))) (fun i b ↦ ?_)
      (iIndepFun_of_measurePreserving hmp_H measurable_pi_apply
        (iIndepFun_pi fun _ ↦ measurable_id.aemeasurable))
    have hmp_i := (measurePreserving_eval (fun _ : α k ↦ finUniformMeasure m) i).comp hmp_H
    rw [show {ω : Ω | H k ω i = b} = (Function.eval i ∘ Prod.fst ∘ Function.eval k) ⁻¹'
        ({b} : Set (Fin m)) from rfl, Measure.real,
      hmp_i.measure_preimage (measurableSet_singleton b).nullMeasurableSet, ← Measure.real,
      finUniformMeasure_real_singleton]
  · intro k
    have hmp_B : MeasurePreserving (Prod.snd ∘ Function.eval k) μ (μB k) :=
      (MeasureTheory.measurePreserving_snd (μ := μH k) (ν := μB k)).comp
        (measurePreserving_eval μMode k)
    have hmeas_Bk : Measurable (fun ω : Ω ↦ (ω k).2) := measurable_snd.comp (hmeas_eval k)
    refine isFourWiseRademacherSign_of_iIndepFun
      (fun i ↦ hrad_meas.comp ((measurable_pi_apply i).comp hmeas_Bk))
      (fun ω i ↦ by dsimp [S, rad]; split_ifs <;> simp) (fun i ↦ ?_)
      (iIndepFun_of_measurePreserving hmp_B (fun i ↦ hrad_meas.comp (measurable_pi_apply i))
        (iIndepFun_pi fun _ ↦ hrad_meas.aemeasurable))
    have hmp_i := (measurePreserving_eval (fun _ : α k ↦ finUniformMeasure 2) i).comp hmp_B
    have hmeas_i : Measurable (fun ω : Ω ↦ (ω k).2 i) := (measurable_pi_apply i).comp hmeas_Bk
    have hs0 : MeasurableSet {ω : Ω | (ω k).2 i = 0} := hmeas_i (measurableSet_singleton 0)
    have hs1 : MeasurableSet {ω : Ω | (ω k).2 i = 1} := hmeas_i (measurableSet_singleton 1)
    have hpt (ω : Ω) : S k ω i = {ω : Ω | (ω k).2 i = 0}.indicator (fun _ ↦ (1 : ℝ)) ω -
        {ω : Ω | (ω k).2 i = 1}.indicator (fun _ ↦ (1 : ℝ)) ω := by
      dsimp [S, rad]; rcases Fin.eq_zero_or_eq_succ ((ω k).2 i) with h0 | ⟨j, hj⟩ <;>
        [simp [h0]; simp [show (ω k).2 i = 1 by rw [hj, Subsingleton.elim j 0]; rfl]]
    rw [integral_congr_ae (Filter.Eventually.of_forall hpt),
      integral_sub ((integrable_const (1 : ℝ)).indicator hs0)
        ((integrable_const (1 : ℝ)).indicator hs1)]
    change ∫ ω, ({ω : Ω | (ω k).2 i = 0}.indicator (1 : Ω → ℝ) ω) ∂μ -
      ∫ ω, ({ω : Ω | (ω k).2 i = 1}.indicator (1 : Ω → ℝ) ω) ∂μ = 0
    rw [integral_indicator_one hs0, integral_indicator_one hs1,
      show {ω : Ω | (ω k).2 i = 0} = (Function.eval i ∘ Prod.snd ∘ Function.eval k) ⁻¹'
        ({0} : Set (Fin 2)) from rfl,
      show {ω : Ω | (ω k).2 i = 1} = (Function.eval i ∘ Prod.snd ∘ Function.eval k) ⁻¹'
        ({1} : Set (Fin 2)) from rfl, Measure.real, Measure.real,
      hmp_i.measure_preimage (measurableSet_singleton 0).nullMeasurableSet,
      hmp_i.measure_preimage (measurableSet_singleton 1).nullMeasurableSet, ← Measure.real,
      ← Measure.real]; simp [finUniformMeasure_real_singleton]

/-- Non-vacuity witness on `d = 2`, `m = 2`, and `α k = Fin 4` (where 4 pairwise distinct keys
exist in every mode), exhibiting a concrete probability space jointly inhabiting all TensorSketch
hash and Rademacher hypotheses. -/
theorem exists_tensorSketch_fin_four_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω)
      (H : (k : Fin 2) → Ω → Fin 4 → Fin 2) (S : (k : Fin 2) → Ω → Fin 4 → ℝ),
      IsProbabilityMeasure μ ∧ iIndepFun (fun k ω ↦ (H k ω, S k ω)) μ ∧
      (∀ k, IndepFun (H k) (S k) μ) ∧ (∀ k, IsThreeWiseUniformHash μ (H k)) ∧
      (∀ k, IsFourWiseRademacherSign μ (S k)) :=
  exists_tensorSketch_prob_space 2 2 (fun _ ↦ Fin 4)

end HashAndSignFamilies

/-! ### 4. Pagh / Avron–Nguyen–Woodruff second-moment and AMM bounds -/

section SecondMomentAndAMM

open scoped Matrix.Norms.Frobenius in
private lemma frobenius_norm_sq_eq_sum_sq {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) : ‖A‖ ^ 2 = ∑ i : m, ∑ j : n, A i j ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, frobenius_real_inner_eq_sum_mul]; simp only [sq]

private lemma integrable_of_abs_le_one {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {f : Ω → ℝ} (hf : Measurable f) (hb : ∀ ω, |f ω| ≤ 1) : Integrable f μ :=
  Integrable.of_mem_Icc (-1) 1 hf.aemeasurable
    (Filter.Eventually.of_forall fun ω ↦ abs_le.mp (hb ω))

private lemma measurable_ite_eq_one {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    [MeasurableSingletonClass β] [DecidableEq β] {f : Ω → β} (hf : Measurable f) (b : β) :
    Measurable fun ω ↦ if f ω = b then (1 : ℝ) else 0 :=
  Measurable.ite (hf (measurableSet_singleton b)) measurable_const measurable_const

private lemma measurable_ite_eq {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    {f g : Ω → Fin m} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun ω ↦ if f ω = g ω then (1 : ℝ) else 0 :=
  Measurable.ite ((hf.prodMk hg) (t := {ab : Fin m × Fin m | ab.1 = ab.2}) .of_discrete)
    measurable_const measurable_const

open scoped Matrix.Norms.Frobenius in
/-- **Exact Frobenius second-moment norm preservation for CountSketch.** Under a probability
measure `μ`, if `H : Ω → n → Fin m` is coordinatewise measurable, `S : Ω → n → ℝ` is a 4-wise
independent Rademacher sign family, and `H` is independent of `S`, then
`∫ ω, ‖countSketchOp (H ω) (S ω) * A‖ ^ 2 ∂μ = ‖A‖ ^ 2`. -/
theorem integral_frobenius_norm_sq_countSketch_mul {Ω n p : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {m : ℕ} [Fintype n] [Fintype p]
    {H : Ω → n → Fin m} {S : Ω → n → ℝ}
    (hH : ∀ i, Measurable fun ω ↦ H ω i) (hS : IsFourWiseRademacherSign μ S)
    (hind : IndepFun H S μ) (A : Matrix n p ℝ) :
    ∫ ω, ‖countSketchOp (H ω) (S ω) * A‖ ^ 2 ∂μ = ‖A‖ ^ 2 := by
  classical
  let cH : Ω → n → n → ℝ := fun ω i i' ↦ if H ω i = H ω i' then 1 else 0
  have hcH_meas (i i' : n) : Measurable fun ω ↦ cH ω i i' := measurable_ite_eq (hH i) (hH i')
  have hpoint (ω : Ω) : ‖countSketchOp (H ω) (S ω) * A‖ ^ 2 =
      ∑ i : n, ∑ j : p, ∑ i' : n, (A i j * A i' j) * (cH ω i i' * (S ω i * S ω i')) := by
    rw [frobenius_norm_sq_eq_sum_sq, Finset.sum_comm]
    have hcol (j : p) : (∑ b : Fin m, (countSketchOp (H ω) (S ω) * A) b j ^ 2) =
        ∑ i : n, ∑ i' : n, (A i j * A i' j) * (cH ω i i' * (S ω i * S ω i')) := by
      simp_rw [Matrix.mul_apply, sq, Finset.sum_mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i' _ ↦ ?_
      have hgram := transpose_countSketchOp_mul_countSketchOp_apply (H ω) (S ω) i i'
      rw [Matrix.mul_apply] at hgram; simp only [transpose_apply] at hgram
      rw [show (∑ b : Fin m, countSketchOp (H ω) (S ω) b i * A i j *
            (countSketchOp (H ω) (S ω) b i' * A i' j)) =
          (A i j * A i' j) * ∑ b : Fin m,
            countSketchOp (H ω) (S ω) b i * countSketchOp (H ω) (S ω) b i' by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring, hgram]
      dsimp [cH]; split_ifs <;> ring
    simp_rw [hcol]; exact Finset.sum_comm
  have hint_term (i i' : n) : Integrable (fun ω ↦ cH ω i i' * (S ω i * S ω i')) μ :=
    integrable_of_abs_le_one ((hcH_meas i i').mul ((hS.measurable i).mul (hS.measurable i')))
      fun ω ↦ by simp only [abs_mul, hS.abs_eq_one, mul_one]; dsimp [cH]; split_ifs <;> norm_num
  rw [integral_congr_ae (Filter.Eventually.of_forall hpoint),
    integral_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦
      integrable_finsetSum Finset.univ fun i' _ ↦ (hint_term i i').const_mul _,
    frobenius_norm_sq_eq_sum_sq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [integral_finsetSum Finset.univ fun j _ ↦
    integrable_finsetSum Finset.univ fun i' _ ↦ (hint_term i i').const_mul _]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [integral_finsetSum Finset.univ fun i' _ ↦
    (hint_term i i').const_mul _]
  have heval (i' : n) : ∫ ω, (A i j * A i' j) * (cH ω i i' * (S ω i * S ω i')) ∂μ =
      if i' = i then A i j ^ 2 else 0 := by
    rw [integral_const_mul]
    rcases eq_or_ne i' i with rfl | hii'
    · rw [show (fun ω ↦ cH ω i' i' * (S ω i' * S ω i')) = fun _ ↦ (1 : ℝ) by
        ext ω; simp [cH, hS.mul_self_eq_one]]; simp [sq]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hii']
      have hfac := (hind.comp (measurable_ite_eq (measurable_pi_apply i) (measurable_pi_apply i'))
        ((measurable_pi_apply i).mul (measurable_pi_apply i'))).integral_mul_eq_mul_integral
        (hcH_meas i i').aestronglyMeasurable
        ((hS.measurable i).mul (hS.measurable i')).aestronglyMeasurable
      change ∫ ω, cH ω i i' * (S ω i * S ω i') ∂μ =
        (∫ ω, cH ω i i' ∂μ) * ∫ ω, S ω i * S ω i' ∂μ at hfac
      rw [hfac, hS.integral_mul_two i i',
        ite_eq_right_iff.mpr fun h ↦ absurd h.symm hii', mul_zero, mul_zero]
  simp_rw [heval]; simp

private lemma sum_mul_le_sqrt_mul_sqrt {ι : Type*} [Fintype ι] (f g : ι → ℝ)
    (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i) :
    ∑ i : ι, f i * g i ≤ Real.sqrt (∑ i : ι, f i ^ 2) * Real.sqrt (∑ i : ι, g i ^ 2) := by
  rw [← Real.sqrt_mul (Finset.sum_nonneg fun i _ ↦ sq_nonneg (f i))]
  exact (Real.le_sqrt (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hf i) (hg i))
    (mul_nonneg (Finset.sum_nonneg fun i _ ↦ sq_nonneg (f i))
      (Finset.sum_nonneg fun i _ ↦ sq_nonneg (g i)))).mpr
    (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f g)

private def modeSplitEquiv {d : ℕ} {α : Fin d → Type*} (σ : Fin d → Fin 3) :
    ((k : Fin d) → α k) ≃ ((k : {k : Fin d // σ k = 0}) → α k.val) ×
      ((k : {k : Fin d // σ k = 1}) → α k.val) × ((k : {k : Fin d // σ k = 2}) → α k.val) where
  toFun i := (fun k ↦ i k.val, fun k ↦ i k.val, fun k ↦ i k.val)
  invFun x k := if h0 : σ k = 0 then x.1 ⟨k, h0⟩ else if h1 : σ k = 1 then x.2.1 ⟨k, h1⟩
    else x.2.2 ⟨k, by have := (σ k).isLt; omega⟩
  left_inv i := by ext k; dsimp; split_ifs <;> rfl
  right_inv := by
    rintro ⟨x0, x1, x2⟩
    refine Prod.ext (by ext ⟨k, hk⟩; simp [hk]) (Prod.ext (by ext ⟨k, hk⟩; simp [hk]) ?_)
    ext ⟨k, hk⟩; simp [show σ k ≠ 0 by rw [hk]; decide, show σ k ≠ 1 by rw [hk]; decide]

private lemma modeSplit_sum_sq {d : ℕ} {α : Fin d → Type*} [∀ k, Fintype (α k)]
    {r : Type*} [Fintype r] (σ : Fin d → Fin 3) (M : ((k : Fin d) → α k) → r → ℝ) :
    (∑ z2 : (k : {k : Fin d // σ k = 2}) → α k.val,
      Real.sqrt (∑ xu : ((k : {k : Fin d // σ k = 1}) → α k.val) × r,
        Real.sqrt (∑ x0 : (k : {k : Fin d // σ k = 0}) → α k.val,
          M ((modeSplitEquiv σ).symm (x0, xu.1, z2)) xu.2 ^ 2) ^ 2) ^ 2) =
    ∑ i, ∑ u : r, M i u ^ 2 := by
  have hsq (z2 : (k : {k : Fin d // σ k = 2}) → α k.val) :
      Real.sqrt (∑ xu : ((k : {k : Fin d // σ k = 1}) → α k.val) × r,
        Real.sqrt (∑ x0, M ((modeSplitEquiv σ).symm (x0, xu.1, z2)) xu.2 ^ 2) ^ 2) ^ 2 =
      ∑ xu : ((k : {k : Fin d // σ k = 1}) → α k.val) × r,
        ∑ x0, M ((modeSplitEquiv σ).symm (x0, xu.1, z2)) xu.2 ^ 2 := by
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    exact Finset.sum_congr rfl fun _ _ ↦ Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  simp_rw [hsq, Fintype.sum_prod_type]
  rw [← (modeSplitEquiv (α := α) σ).symm.sum_comp (fun i ↦ ∑ u : r, M i u ^ 2)]
  simp only [Fintype.sum_prod_type]
  exact (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans
    ((Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans
      (Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm)))

private abbrev modeMatch {d : ℕ} {α : Fin d → Type*} (σ : Fin d → Fin 3)
    (i₁ j₁ i₂ j₂ : (k : Fin d) → α k) : Prop :=
  ∀ k : Fin d, (σ k = 0 → i₁ k = j₁ k ∧ i₂ k = j₂ k) ∧
    (σ k = 1 → i₁ k = i₂ k ∧ j₁ k = j₂ k) ∧ (σ k = 2 → i₁ k = j₂ k ∧ j₁ k = i₂ k)

private abbrev ModeQuad {d : ℕ} (α : Fin d → Type*) : Type _ :=
  (((k : Fin d) → α k) × ((k : Fin d) → α k)) × (((k : Fin d) → α k) × ((k : Fin d) → α k))

private lemma sum_modeMatch_abs_le {d : ℕ} {α : Fin d → Type*} [∀ k, Fintype (α k)]
    [∀ k, DecidableEq (α k)] {p q : Type*} [Fintype p] [Fintype q] (σ : Fin d → Fin 3)
    (pVal : ((k : Fin d) → α k) → p → ℝ) (bVal : ((k : Fin d) → α k) → q → ℝ) :
    (∑ x : ModeQuad α,
      if modeMatch σ x.1.1 x.1.2 x.2.1 x.2.2 then
        ∑ u : p, ∑ v : q, |pVal x.1.1 u * bVal x.1.2 v * pVal x.2.1 u * bVal x.2.2 v|
      else 0) ≤ (∑ i, ∑ u, pVal i u ^ 2) * (∑ j, ∑ v, bVal j v ^ 2) := by
  classical
  let T0 := (k : {k : Fin d // σ k = 0}) → α k.val
  let T1 := (k : {k : Fin d // σ k = 1}) → α k.val
  let T2 := (k : {k : Fin d // σ k = 2}) → α k.val
  let e := modeSplitEquiv (α := α) σ
  let m : T0 × T1 × T2 → (k : Fin d) → α k := e.symm
  let pack : (T0 × T1 × T2) × (T0 × T1 × T2) → ModeQuad α := fun w ↦
    ((m (w.1.1, w.1.2.1, w.1.2.2), m (w.1.1, w.2.2.1, w.2.2.2)),
     (m (w.2.1, w.1.2.1, w.2.2.2), m (w.2.1, w.2.2.1, w.1.2.2)))
  let unpk : ModeQuad α → (T0 × T1 × T2) × (T0 × T1 × T2) := fun x ↦
    ((fun k ↦ x.1.1 k.val, fun k ↦ x.1.1 k.val, fun k ↦ x.1.1 k.val),
     (fun k ↦ x.2.1 k.val, fun k ↦ x.1.2 k.val, fun k ↦ x.1.2 k.val))
  let S_match : Finset (ModeQuad α) :=
    Finset.univ.filter fun x ↦ modeMatch σ x.1.1 x.1.2 x.2.1 x.2.2
  have hleft : ∀ x ∈ S_match, pack (unpk x) = x := by
    intro x hx; have hm := (Finset.mem_filter.mp hx).2
    refine Prod.ext (Prod.ext (e.symm_apply_apply x.1.1) ?_) (Prod.ext ?_ ?_)
    · ext k; dsimp [pack, unpk, m, e, modeSplitEquiv]
      split_ifs with h0 h1 <;> [exact ((hm k).1 h0).1; rfl; rfl]
    · ext k; dsimp [pack, unpk, m, e, modeSplitEquiv]
      split_ifs with h0 h1 <;> [rfl; exact ((hm k).2.1 h1).1;
        exact ((hm k).2.2 (by have := (σ k).isLt; omega)).2]
    · ext k; dsimp [pack, unpk, m, e, modeSplitEquiv]
      split_ifs with h0 h1 <;> [exact ((hm k).1 h0).2; exact ((hm k).2.1 h1).2;
        exact ((hm k).2.2 (by have := (σ k).isLt; omega)).1]
  have hinj : Set.InjOn unpk S_match := fun a ha b hb hab ↦ by rw [← hleft a ha, ← hleft b hb, hab]
  let F : ModeQuad α → ℝ :=
    fun x ↦ ∑ u : p, ∑ v : q, |pVal x.1.1 u * bVal x.1.2 v * pVal x.2.1 u * bVal x.2.2 v|
  have hle1 : (∑ x : ModeQuad α, if modeMatch σ x.1.1 x.1.2 x.2.1 x.2.2 then F x else 0) ≤
      ∑ w : (T0 × T1 × T2) × (T0 × T1 × T2), F (pack w) := by
    rw [← Finset.sum_filter, show ∑ x ∈ S_match, F x = ∑ x ∈ S_match, F (pack (unpk x)) from
      Finset.sum_congr rfl fun x hx ↦ by rw [hleft x hx],
      ← Finset.sum_image (f := fun w ↦ F (pack w)) hinj]
    exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  refine hle1.trans ?_
  let reorder : (((T0 × T1 × T2) × (T0 × T1 × T2)) × (p × q)) ≃
      ((T2 × T2) × ((T1 × p) × (T1 × q)) × (T0 × T0)) :=
    { toFun := fun ⟨⟨⟨x0, x1, x2⟩, ⟨y0, y1, y2⟩⟩, ⟨u, v⟩⟩ ↦ ((x2, y2), ((x1, u), (y1, v)), (x0, y0))
      invFun := fun ⟨⟨x2, y2⟩, ⟨⟨x1, u⟩, ⟨y1, v⟩⟩, ⟨x0, y0⟩⟩ ↦
        (((x0, x1, x2), (y0, y1, y2)), (u, v))
      left_inv := fun ⟨⟨⟨_, _, _⟩, ⟨_, _, _⟩⟩, ⟨_, _⟩⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨⟨_, _⟩, ⟨_, _⟩⟩, ⟨_, _⟩⟩ ↦ rfl }
  have hreord : (∑ w : (T0 × T1 × T2) × (T0 × T1 × T2), F (pack w)) =
      ∑ z2 : T2 × T2, ∑ xy1 : (T1 × p) × (T1 × q),
        (∑ x0 : T0, |pVal (m (x0, xy1.1.1, z2.1)) xy1.1.2| *
          |bVal (m (x0, xy1.2.1, z2.2)) xy1.2.2|) *
        (∑ y0 : T0, |pVal (m (y0, xy1.1.1, z2.2)) xy1.1.2| *
          |bVal (m (y0, xy1.2.1, z2.1)) xy1.2.2|) := by
    dsimp [F]
    simp_rw [← Fintype.sum_prod_type' (fun (u : p) (v : q) ↦
      |pVal _ u * bVal _ v * pVal _ u * bVal _ v|)]
    rw [← Fintype.sum_prod_type' (fun w (uv : p × q) ↦
        |pVal (pack w).1.1 uv.1 * bVal (pack w).1.2 uv.2 *
          pVal (pack w).2.1 uv.1 * bVal (pack w).2.2 uv.2|), ← reorder.symm.sum_comp]
    simp only [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x2 _ ↦ Finset.sum_congr rfl fun y2 _ ↦
      Finset.sum_congr rfl fun x1 _ ↦ Finset.sum_congr rfl fun u _ ↦
      Finset.sum_congr rfl fun y1 _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun x0 _ ↦ Finset.sum_congr rfl fun y0 _ ↦ by
      dsimp [reorder, pack]; simp only [abs_mul]; ring
  rw [hreord]
  let p1 : (T1 × p) → T2 → ℝ := fun xu z2 ↦ Real.sqrt (∑ x0, pVal (m (x0, xu.1, z2)) xu.2 ^ 2)
  let b1 : (T1 × q) → T2 → ℝ := fun yv w2 ↦ Real.sqrt (∑ x0, bVal (m (x0, yv.1, w2)) yv.2 ^ 2)
  let p2 : T2 → ℝ := fun z2 ↦ Real.sqrt (∑ xu : T1 × p, p1 xu z2 ^ 2)
  let b2 : T2 → ℝ := fun w2 ↦ Real.sqrt (∑ yv : T1 × q, b1 yv w2 ^ 2)
  have hcs0 (xu : T1 × p) (yv : T1 × q) (a2 b2' : T2) :
      (∑ x0 : T0, |pVal (m (x0, xu.1, a2)) xu.2| * |bVal (m (x0, yv.1, b2')) yv.2|) ≤
        p1 xu a2 * b1 yv b2' := by
    simpa only [sq_abs, p1, b1] using sum_mul_le_sqrt_mul_sqrt
      (fun x0 ↦ |pVal (m (x0, xu.1, a2)) xu.2|) (fun x0 ↦ |bVal (m (x0, yv.1, b2')) yv.2|)
      (fun _ ↦ abs_nonneg _) (fun _ ↦ abs_nonneg _)
  refine (Finset.sum_le_sum (g := fun z2 : T2 × T2 ↦ (p2 z2.1 * b2 z2.1) * (p2 z2.2 * b2 z2.2))
    fun z2 _ ↦ ?_).trans ?_
  · refine (?_ : _ ≤ (∑ xu : T1 × p, p1 xu z2.1 * p1 xu z2.2) *
        (∑ yv : T1 × q, b1 yv z2.2 * b1 yv z2.1)).trans ?_
    · rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
      refine Finset.sum_le_sum fun xu _ ↦ Finset.sum_le_sum fun yv _ ↦ ?_
      exact (mul_le_mul (hcs0 xu yv z2.1 z2.2) (hcs0 xu yv z2.2 z2.1)
        (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)).trans_eq (by ring)
    · exact (mul_le_mul
        (sum_mul_le_sqrt_mul_sqrt _ _ (fun _ ↦ Real.sqrt_nonneg _) (fun _ ↦ Real.sqrt_nonneg _))
        (sum_mul_le_sqrt_mul_sqrt _ _ (fun _ ↦ Real.sqrt_nonneg _) (fun _ ↦ Real.sqrt_nonneg _))
        (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)).trans_eq (by ring)
  · simp only [Fintype.sum_prod_type, ← Finset.sum_mul_sum]
    have hcs2 := sum_mul_le_sqrt_mul_sqrt p2 b2 (fun _ ↦ Real.sqrt_nonneg _)
      (fun _ ↦ Real.sqrt_nonneg _)
    refine (mul_le_mul hcs2 hcs2 (Finset.sum_nonneg fun _ _ ↦ by positivity)
      (by positivity)).trans_eq ?_
    rw [show (Real.sqrt (∑ x : T2, p2 x ^ 2) * Real.sqrt (∑ x : T2, b2 x ^ 2)) *
        (Real.sqrt (∑ x : T2, p2 x ^ 2) * Real.sqrt (∑ x : T2, b2 x ^ 2)) =
        Real.sqrt (∑ x : T2, p2 x ^ 2) ^ 2 * Real.sqrt (∑ x : T2, b2 x ^ 2) ^ 2 by ring,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    dsimp only [p2, p1, b2, b1, m, e]; rw [modeSplit_sum_sq σ pVal, modeSplit_sum_sq σ bVal]

private lemma integral_hash_collision_tensorSketch_eq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {d m : ℕ} [NeZero m] {α : Fin d → Type*}
    {H : (k : Fin d) → Ω → α k → Fin m} {S : (k : Fin d) → Ω → α k → ℝ}
    (hind_modes : iIndepFun (fun k ω ↦ (H k ω, S k ω)) μ)
    (hH : ∀ k, IsThreeWiseUniformHash μ (H k)) {i₁ j₁ : (k : Fin d) → α k} (hne : i₁ ≠ j₁) :
    ∫ ω, (if tensorSketchHash (fun k ↦ H k ω) i₁ = tensorSketchHash (fun k ↦ H k ω) j₁
      then (1 : ℝ) else 0) ∂μ = 1 / (m : ℝ) := by
  classical
  obtain ⟨k₀, hk₀⟩ := Function.ne_iff.mp hne
  let D : Fin d → Ω → Fin m := fun k ω ↦ H k ω (i₁ k) - H k ω (j₁ k)
  have hD_meas (k : Fin d) : Measurable (D k) :=
    ((hH k).measurable (i₁ k)).sub ((hH k).measurable (j₁ k))
  have hD_indep : iIndepFun D μ :=
    hind_modes.comp (fun (k : Fin d) (p : (α k → Fin m) × (α k → ℝ)) ↦ p.1 (i₁ k) - p.1 (j₁ k))
      fun k ↦ (((measurable_pi_apply (i₁ k)).comp measurable_fst).sub
        ((measurable_pi_apply (j₁ k)).comp measurable_fst))
  let q : Fin d → Fin m → ℝ := fun k b ↦ ∫ ω, (if D k ω = b then (1 : ℝ) else 0) ∂μ
  have hq_sum (k : Fin d) : ∑ b : Fin m, q k b = 1 := by
    dsimp [q]; rw [← integral_finsetSum Finset.univ fun b _ ↦ integrable_of_abs_le_one
      (measurable_ite_eq_one (hD_meas k) b) (fun _ ↦ by split_ifs <;> norm_num),
      show (fun ω ↦ ∑ b : Fin m, if D k ω = b then (1 : ℝ) else 0) = fun _ ↦ 1 by ext ω; simp]
    simp
  have hq_k₀ (b : Fin m) : q k₀ b = 1 / (m : ℝ) := by
    have hpt (ω : Ω) : (if D k₀ ω = b then (1 : ℝ) else 0) =
        ∑ b₂ : Fin m, if H k₀ ω (i₁ k₀) = b + b₂ ∧ H k₀ ω (j₁ k₀) = b₂ then (1 : ℝ) else 0 := by
      rw [Finset.sum_eq_single (H k₀ ω (j₁ k₀)) (fun b₂ _ hb₂ ↦ by simp [hb₂.symm])
        (fun hmem ↦ absurd (Finset.mem_univ _) hmem)]; simp [D, sub_eq_iff_eq_add]
    have hmeas_pair (b₂ : Fin m) :
        MeasurableSet {ω | H k₀ ω (i₁ k₀) = b + b₂ ∧ H k₀ ω (j₁ k₀) = b₂} :=
      (((hH k₀).measurable (i₁ k₀)) (measurableSet_singleton (b + b₂))).inter
        (((hH k₀).measurable (j₁ k₀)) (measurableSet_singleton b₂))
    dsimp [q]; rw [integral_congr_ae (Filter.Eventually.of_forall hpt),
      integral_finsetSum Finset.univ fun b₂ _ ↦ integrable_of_abs_le_one
        (Measurable.ite (hmeas_pair b₂) measurable_const measurable_const)
        (fun _ ↦ by split_ifs <;> norm_num)]
    have hpair (b₂ : Fin m) :
        ∫ ω, (if H k₀ ω (i₁ k₀) = b + b₂ ∧ H k₀ ω (j₁ k₀) = b₂ then (1 : ℝ) else 0) ∂μ =
          1 / (m : ℝ) ^ 2 := by
      rw [show (fun ω ↦ if H k₀ ω (i₁ k₀) = b + b₂ ∧ H k₀ ω (j₁ k₀) = b₂ then (1 : ℝ) else 0) =
          {ω | H k₀ ω (i₁ k₀) = b + b₂ ∧ H k₀ ω (j₁ k₀) = b₂}.indicator 1 by
          ext ω; simp [Set.indicator_apply],
        integral_indicator_one (hmeas_pair b₂), (hH k₀).measureReal_pair_eq hk₀ (b + b₂) b₂]
    simp_rw [hpair]; simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m); field_simp
  have hexp (ω : Ω) : (if tensorSketchHash (fun k ↦ H k ω) i₁ = tensorSketchHash (fun k ↦ H k ω) j₁
      then (1 : ℝ) else 0) = ∑ c : Fin d → Fin m, (if ∑ k : Fin d, c k = 0 then (1 : ℝ) else 0) *
        ∏ k : Fin d, (if D k ω = c k then (1 : ℝ) else 0) := by
    rw [Finset.sum_eq_single (fun k ↦ D k ω)]
    · simp [tensorSketchHash_apply, show (∑ k : Fin d, H k ω (i₁ k) = ∑ k : Fin d, H k ω (j₁ k)) ↔
        ∑ k : Fin d, D k ω = 0 by rw [← sub_eq_zero, ← Finset.sum_sub_distrib]]
    · intro c _ hc; obtain ⟨k, hk⟩ := Function.ne_iff.mp hc
      rw [Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk.symm]), mul_zero]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hint_prod (c : Fin d → Fin m) :
      Integrable (fun ω ↦ ∏ k : Fin d, if D k ω = c k then (1 : ℝ) else 0) μ := by
    refine integrable_of_abs_le_one
      (Finset.measurable_prod Finset.univ fun k _ ↦ measurable_ite_eq_one (hD_meas k) (c k))
      fun ω ↦ ?_
    by_cases h : ∀ k, D k ω = c k
    · simp [h]
    · push Not at h; obtain ⟨k, hk⟩ := h
      rw [Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk]), abs_zero]; norm_num
  rw [integral_congr_ae (Filter.Eventually.of_forall hexp),
    integral_finsetSum Finset.univ fun c _ ↦ (hint_prod c).const_mul _]
  have hprod_int (c : Fin d → Fin m) :
      ∫ ω, (∏ k : Fin d, if D k ω = c k then (1 : ℝ) else 0) ∂μ = ∏ k : Fin d, q k (c k) := by
    simpa only [Finset.prod_apply, Function.comp_apply, q] using
      (hD_indep.comp (fun k b ↦ if b = c k then (1 : ℝ) else 0)
        fun _ ↦ measurable_of_finite _).integral_prod_eq_prod_integral fun k ↦
        (measurable_ite_eq_one (hD_meas k) (c k)).aestronglyMeasurable
  simp_rw [integral_const_mul, hprod_int]
  let split := (Equiv.funSplitAt k₀ (Fin m)).symm
  rw [← split.sum_comp, Fintype.sum_prod_type_right]
  have hmem_er (x : Fin d) : x ∈ Finset.univ.erase k₀ ↔ x ≠ k₀ := by simp
  have hinner (c_rest : {j : Fin d // j ≠ k₀} → Fin m) :
      (∑ b₀ : Fin m, (if ∑ k : Fin d, split (b₀, c_rest) k = 0 then (1 : ℝ) else 0) *
        ∏ k : Fin d, q k (split (b₀, c_rest) k)) =
      (1 / (m : ℝ)) * ∏ j : {j : Fin d // j ≠ k₀}, q j.val (c_rest j) := by
    let s_rest : Fin m := ∑ j : {j : Fin d // j ≠ k₀}, c_rest j
    have hsum_split (b₀ : Fin m) : ∑ k : Fin d, split (b₀, c_rest) k = b₀ + s_rest := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₀),
        Finset.sum_subtype (Finset.univ.erase k₀) hmem_er]
      exact congrArg₂ (· + ·) (by simp [split, Equiv.funSplitAt, Equiv.piSplitAt])
        (Finset.sum_congr rfl fun j _ ↦ by simp [split, Equiv.funSplitAt, Equiv.piSplitAt,
            j.property])
    rw [Finset.sum_eq_single (-s_rest)]
    · have hprod_split : (∏ k : Fin d, q k (split (-s_rest, c_rest) k)) =
          q k₀ (-s_rest) * ∏ j : {j : Fin d // j ≠ k₀}, q j.val (c_rest j) := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k₀),
          Finset.prod_subtype (Finset.univ.erase k₀) hmem_er]
        exact congrArg₂ (· * ·) (by simp [split, Equiv.funSplitAt, Equiv.piSplitAt])
          (Finset.prod_congr rfl fun j _ ↦ by simp [split, Equiv.funSplitAt, Equiv.piSplitAt,
              j.property])
      rw [hsum_split, neg_add_cancel, hprod_split, hq_k₀]; simp
    · intro b₀ _ hb₀; rw [hsum_split]
      simp [show b₀ + s_rest ≠ 0 from fun h0 ↦ hb₀ (eq_neg_of_add_eq_zero_left h0)]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  simp_rw [hinner, ← Finset.mul_sum, ← Fintype.prod_sum, hq_sum]; simp

private lemma integral_hash_sign_four_factor {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {d m : ℕ} [NeZero m] {α : Fin d → Type*}
    {H : (k : Fin d) → Ω → α k → Fin m} {S : (k : Fin d) → Ω → α k → ℝ}
    (hind_modes : iIndepFun (fun k ω ↦ (H k ω, S k ω)) μ) (hind_HS : ∀ k, IndepFun (H k) (S k) μ)
    (hH : ∀ k, IsThreeWiseUniformHash μ (H k)) (hS : ∀ k, IsFourWiseRademacherSign μ (S k))
    (i₁ j₁ i₂ j₂ : (k : Fin d) → α k) :
    ∫ ω, ((if tensorSketchHash (fun k ↦ H k ω) i₁ = tensorSketchHash (fun k ↦ H k ω) j₁
          then (1 : ℝ) else 0) *
        (if tensorSketchHash (fun k ↦ H k ω) i₂ = tensorSketchHash (fun k ↦ H k ω) j₂
          then (1 : ℝ) else 0)) *
      (tensorSketchSign (fun k ↦ S k ω) i₁ * tensorSketchSign (fun k ↦ S k ω) j₁ *
        (tensorSketchSign (fun k ↦ S k ω) i₂ * tensorSketchSign (fun k ↦ S k ω) j₂)) ∂μ =
      (∫ ω, (if tensorSketchHash (fun k ↦ H k ω) i₁ = tensorSketchHash (fun k ↦ H k ω) j₁
          then (1 : ℝ) else 0) *
        (if tensorSketchHash (fun k ↦ H k ω) i₂ = tensorSketchHash (fun k ↦ H k ω) j₂
          then (1 : ℝ) else 0) ∂μ) *
      ∏ k : Fin d, ∫ ω, S k ω (i₁ k) * S k ω (j₁ k) * S k ω (i₂ k) * S k ω (j₂ k) ∂μ := by
  classical
  let cH2 : Ω → ℝ := fun ω ↦
    (if tensorSketchHash (fun k ↦ H k ω) i₁ = tensorSketchHash (fun k ↦ H k ω) j₁ then 1 else 0) *
      (if tensorSketchHash (fun k ↦ H k ω) i₂ = tensorSketchHash (fun k ↦ H k ω) j₂ then 1 else 0)
  change ∫ ω, cH2 ω * (tensorSketchSign (fun k ↦ S k ω) i₁ * tensorSketchSign (fun k ↦ S k ω) j₁ *
      (tensorSketchSign (fun k ↦ S k ω) i₂ * tensorSketchSign (fun k ↦ S k ω) j₂)) ∂μ =
    (∫ ω, cH2 ω ∂μ) *
      ∏ k : Fin d, ∫ ω, S k ω (i₁ k) * S k ω (j₁ k) * S k ω (i₂ k) * S k ω (j₂ k) ∂μ
  let B4 := Fin m × Fin m × Fin m × Fin m
  let proj4 : ∀ k : Fin d, (α k → Fin m) → B4 := fun k h ↦ (h (i₁ k), h (j₁ k), h (i₂ k), h (j₂ k))
  let U : Fin d → Ω → B4 := fun k ω ↦ proj4 k (H k ω)
  let fV : ∀ k : Fin d, (α k → ℝ) → ℝ := fun k s ↦ s (i₁ k) * s (j₁ k) * s (i₂ k) * s (j₂ k)
  have hproj4 (k : Fin d) : Measurable (proj4 k) :=
    ((measurable_pi_apply (i₁ k)).prodMk ((measurable_pi_apply (j₁ k)).prodMk
      ((measurable_pi_apply (i₂ k)).prodMk (measurable_pi_apply (j₂ k)))))
  have hU_meas (k : Fin d) : Measurable (U k) := (hproj4 k).comp (hH k).measurable_pi
  have hfV (k : Fin d) : Measurable (fV k) :=
    (((measurable_pi_apply (i₁ k)).mul (measurable_pi_apply (j₁ k))).mul
      (measurable_pi_apply (i₂ k))).mul (measurable_pi_apply (j₂ k))
  let good : (Fin d → B4) → ℝ := fun u ↦
    (if (∑ k : Fin d, (u k).1) = ∑ k : Fin d, (u k).2.1 then 1 else 0) *
      (if (∑ k : Fin d, (u k).2.2.1) = ∑ k : Fin d, (u k).2.2.2 then 1 else 0)
  have hhash_exp (ω : Ω) :
      cH2 ω = ∑ u : Fin d → B4, good u * ∏ k : Fin d, (if U k ω = u k then (1 : ℝ) else 0) := by
    rw [Finset.sum_eq_single (fun k ↦ U k ω)]
    · simp [cH2, good, U, proj4, tensorSketchHash_apply]
    · intro u _ hu; obtain ⟨k, hk⟩ := Function.ne_iff.mp hu
      rw [Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk.symm]), mul_zero]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hpt_both (ω : Ω) :
      cH2 ω * (tensorSketchSign (fun k ↦ S k ω) i₁ * tensorSketchSign (fun k ↦ S k ω) j₁ *
        (tensorSketchSign (fun k ↦ S k ω) i₂ * tensorSketchSign (fun k ↦ S k ω) j₂)) =
      ∑ u : Fin d → B4,
        good u * ∏ k : Fin d, ((if U k ω = u k then (1 : ℝ) else 0) * fV k (S k ω)) := by
    have hsign : tensorSketchSign (fun k ↦ S k ω) i₁ * tensorSketchSign (fun k ↦ S k ω) j₁ *
        (tensorSketchSign (fun k ↦ S k ω) i₂ * tensorSketchSign (fun k ↦ S k ω) j₂) =
        ∏ k : Fin d, fV k (S k ω) := by
      simp only [tensorSketchSign_apply, fV, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun _ _ ↦ by ring
    rw [hhash_exp ω, hsign, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [mul_assoc, ← Finset.prod_mul_distrib]
  have hfactor_gen (w : ∀ k : Fin d, (α k → ℝ) → ℝ) (hw : ∀ k, Measurable (w k))
      (hw_abs : ∀ k ω, |w k (S k ω)| = 1) (u : Fin d → B4) :
      Integrable (fun ω ↦ ∏ k : Fin d, ((if U k ω = u k then (1 : ℝ) else 0) * w k (S k ω))) μ ∧
      ∫ ω, (∏ k : Fin d, ((if U k ω = u k then (1 : ℝ) else 0) * w k (S k ω))) ∂μ =
        (∏ k : Fin d, ∫ ω, (if U k ω = u k then (1 : ℝ) else 0) ∂μ) *
          ∏ k : Fin d, ∫ ω, w k (S k ω) ∂μ := by
    have hmeas_k (k : Fin d) :
        Measurable fun ω ↦ (if U k ω = u k then (1 : ℝ) else 0) * w k (S k ω) :=
      (measurable_ite_eq_one (hU_meas k) (u k)).mul ((hw k).comp (hS k).measurable_pi)
    refine ⟨integrable_of_abs_le_one (Finset.measurable_prod Finset.univ fun k _ ↦ hmeas_k k)
      fun ω ↦ ?_, ?_⟩
    · by_cases h : ∀ k, U k ω = u k
      · simp [h, Finset.abs_prod, hw_abs]
      · push Not at h; obtain ⟨k, hk⟩ := h
        rw [Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk]), abs_zero]; norm_num
    · have hfUk (k : Fin d) := measurable_ite_eq_one (hproj4 k) (u k)
      let p1 (k : Fin d) : (α k → Fin m) × (α k → ℝ) → α k → Fin m := Prod.fst
      let p2 (k : Fin d) : (α k → Fin m) × (α k → ℝ) → α k → ℝ := Prod.snd
      let g : ∀ k : Fin d, (α k → Fin m) × (α k → ℝ) → ℝ :=
        fun k p ↦ (if proj4 k (p1 k p) = u k then (1 : ℝ) else 0) * w k (p2 k p)
      have hg (k : Fin d) : Measurable (g k) :=
        ((hfUk k).comp (measurable_fst : Measurable (p1 k))).mul
          ((hw k).comp (measurable_snd : Measurable (p2 k)))
      have h1' : ∫ ω, (∏ k : Fin d, ((if U k ω = u k then (1 : ℝ) else 0) * w k (S k ω))) ∂μ =
          ∏ k : Fin d, ∫ ω, (if U k ω = u k then (1 : ℝ) else 0) * w k (S k ω) ∂μ := by
        simpa only [Finset.prod_apply, Function.comp_apply, g, U, p1, p2] using
          (hind_modes.comp g hg).integral_prod_eq_prod_integral fun k ↦
            (hmeas_k k).aestronglyMeasurable
      rw [h1', ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun k _ ↦
        ((hind_HS k).comp (hfUk k) (hw k)).integral_mul_eq_mul_integral
          (measurable_ite_eq_one (hU_meas k) (u k)).aestronglyMeasurable
          ((hw k).comp (hS k).measurable_pi).aestronglyMeasurable
  have hfV_abs (k : Fin d) (ω : Ω) : |fV k (S k ω)| = 1 := by
    dsimp [fV]; simp only [abs_mul, (hS k).abs_eq_one, mul_one]
  have hUV := hfactor_gen fV hfV hfV_abs
  have hU1 := hfactor_gen (fun _ _ ↦ 1) (fun _ ↦ measurable_const) (fun _ _ ↦ by norm_num)
  have hint_U (u : Fin d → B4) :
      Integrable (fun ω ↦ ∏ k : Fin d, if U k ω = u k then (1 : ℝ) else 0) μ := by
    simpa only [mul_one] using (hU1 u).1
  have hmode_U (u : Fin d → B4) :
      ∫ ω, (∏ k : Fin d, if U k ω = u k then (1 : ℝ) else 0) ∂μ =
        ∏ k : Fin d, ∫ ω, (if U k ω = u k then (1 : ℝ) else 0) ∂μ := by
    have h := (hU1 u).2; simp only [mul_one, integral_const, Measure.real] at h; simpa using h
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt_both),
    integral_finsetSum Finset.univ fun u _ ↦ ((hUV u).1).const_mul _,
    integral_congr_ae (Filter.Eventually.of_forall hhash_exp),
    integral_finsetSum Finset.univ fun u _ ↦ (hint_U u).const_mul _, Finset.sum_mul]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [integral_const_mul, (hUV u).2, integral_const_mul, hmode_U u]; exact (mul_assoc _ _ _).symm

private lemma sq_sum_offDiag_eq_sum_modeQuad {d : ℕ} {α : Fin d → Type*} [∀ k, Fintype (α k)]
    [∀ k, DecidableEq (α k)] {p q : Type*} [Fintype p] [Fintype q]
    (pVal : ((k : Fin d) → α k) → p → ℝ) (bVal : ((k : Fin d) → α k) → q → ℝ)
    (c : ((k : Fin d) → α k) → ((k : Fin d) → α k) → ℝ) :
    (∑ u : p, ∑ v : q, (∑ i, ∑ j, if i = j then 0 else pVal i u * bVal j v * c i j) ^ 2) =
    ∑ x : ModeQuad α,
      (if x.1.1 ≠ x.1.2 ∧ x.2.1 ≠ x.2.2 then
        ∑ u : p, ∑ v : q, pVal x.1.1 u * bVal x.1.2 v * pVal x.2.1 u * bVal x.2.2 v
      else 0) * (c x.1.1 x.1.2 * c x.2.1 x.2.2) := by
  have hpair (u : p) (v : q) : (∑ i, ∑ j, if i = j then 0 else pVal i u * bVal j v * c i j) =
      ∑ ij : ((k : Fin d) → α k) × ((k : Fin d) → α k),
        if ij.1 = ij.2 then 0 else pVal ij.1 u * bVal ij.2 v * c ij.1 ij.2 :=
    (Fintype.sum_prod_type' fun i j ↦ if i = j then 0 else pVal i u * bVal j v * c i j).symm
  simp_rw [hpair, sq, Finset.sum_mul_sum]
  rw [Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ (Fintype.sum_prod_type' _).symm,
    (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm), Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : x.1.1 ≠ x.1.2 ∧ x.2.1 ≠ x.2.2
  · simp only [hx.1, hx.2, ne_eq, not_false_eq_true, and_self, ↓reduceIte, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  · have hzero (u : p) (v : q) :
        (if x.1.1 = x.1.2 then 0 else pVal x.1.1 u * bVal x.1.2 v * c x.1.1 x.1.2) *
        (if x.2.1 = x.2.2 then 0 else pVal x.2.1 u * bVal x.2.2 v * c x.2.1 x.2.2) = 0 := by
      by_cases h1 : x.1.1 = x.1.2 <;>
        [simp [h1]; simp [show x.2.1 = x.2.2 by by_contra h2; exact hx ⟨h1, h2⟩]]
    rw [Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun v _ ↦ hzero u v,
      ite_eq_right_iff.mpr fun h ↦ absurd h hx, zero_mul]

open scoped Matrix.Norms.Frobenius in
private lemma integral_frobenius_norm_sq_sub_tensorSketch_le_three_pow_sub_one
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {d m : ℕ} [NeZero m] {α : Fin d → Type*} [∀ k, Fintype (α k)]
    {p q : Type*} [Fintype p] [Fintype q]
    {H : (k : Fin d) → Ω → α k → Fin m} {S : (k : Fin d) → Ω → α k → ℝ}
    (hind_modes : iIndepFun (fun k ω ↦ (H k ω, S k ω)) μ) (hind_HS : ∀ k, IndepFun (H k) (S k) μ)
    (hH : ∀ k, IsThreeWiseUniformHash μ (H k)) (hS : ∀ k, IsFourWiseRademacherSign μ (S k))
    (P : Matrix ((k : Fin d) → α k) p ℝ) (B : Matrix ((k : Fin d) → α k) q ℝ) :
    ∫ ω, ‖Pᵀ * (tensorSketchMatrix (fun k ↦ H k ω) (fun k ↦ S k ω))ᵀ *
        tensorSketchMatrix (fun k ↦ H k ω) (fun k ↦ S k ω) * B - Pᵀ * B‖ ^ 2 ∂μ ≤
      (((3 : ℝ) ^ d - 1) / (m : ℝ)) * ‖P‖ ^ 2 * ‖B‖ ^ 2 := by
  classical
  let Φ : Ω → Matrix (Fin m) ((k : Fin d) → α k) ℝ :=
    fun ω ↦ tensorSketchMatrix (fun k ↦ H k ω) (fun k ↦ S k ω)
  change ∫ ω, ‖Pᵀ * (Φ ω)ᵀ * Φ ω * B - Pᵀ * B‖ ^ 2 ∂μ ≤
    (((3 : ℝ) ^ d - 1) / (m : ℝ)) * ‖P‖ ^ 2 * ‖B‖ ^ 2
  let cH : Ω → ((k : Fin d) → α k) → ((k : Fin d) → α k) → ℝ := fun ω i j ↦
    if tensorSketchHash (fun k ↦ H k ω) i = tensorSketchHash (fun k ↦ H k ω) j then 1 else 0
  let cS : Ω → ((k : Fin d) → α k) → ((k : Fin d) → α k) → ℝ := fun ω i j ↦
    tensorSketchSign (fun k ↦ S k ω) i * tensorSketchSign (fun k ↦ S k ω) j
  have hcH_meas (i j : (k : Fin d) → α k) : Measurable fun ω ↦ cH ω i j :=
    measurable_ite_eq (Finset.measurable_sum Finset.univ fun k _ ↦ (hH k).measurable (i k))
      (Finset.measurable_sum Finset.univ fun k _ ↦ (hH k).measurable (j k))
  have hcS_meas (i j : (k : Fin d) → α k) : Measurable fun ω ↦ cS ω i j :=
    (Finset.measurable_prod Finset.univ fun k _ ↦ (hS k).measurable (i k)).mul
      (Finset.measurable_prod Finset.univ fun k _ ↦ (hS k).measurable (j k))
  have hcS_self (ω : Ω) (i : (k : Fin d) → α k) : cS ω i i = 1 := by
    simp only [cS, tensorSketchSign_apply, ← Finset.prod_mul_distrib, (hS _).mul_self_eq_one,
      Finset.prod_const_one]
  have hentry (ω : Ω) (u : p) (v : q) : (Pᵀ * (Φ ω)ᵀ * Φ ω * B - Pᵀ * B) u v =
      ∑ i, ∑ j, if i = j then 0 else P i u * B j v * (cH ω i j * cS ω i j) := by
    have hmul : (Pᵀ * (Φ ω)ᵀ * Φ ω * B) u v =
        ∑ i, ∑ j, P i u * B j v * (cH ω i j * cS ω i j) := by
      rw [show Pᵀ * (Φ ω)ᵀ * Φ ω * B = Pᵀ * (((Φ ω)ᵀ * Φ ω) * B) by simp only [Matrix.mul_assoc],
        Matrix.mul_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [Φ]
      rw [tensorSketchMatrix_def, transpose_countSketchOp_mul_countSketchOp_apply,
        transpose_apply]
      dsimp [cH, cS]; split_ifs <;> ring
    rw [Matrix.sub_apply, hmul,
      show (Pᵀ * B) u v = ∑ i, ∑ j, if i = j then P i u * B j v else 0 by
        simp [Matrix.mul_apply, transpose_apply], ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rcases eq_or_ne i j with rfl | hij <;> [simp [cH, hcS_self]; simp [hij]]
  let Q4 : ModeQuad α → ℝ := fun x ↦
    if x.1.1 ≠ x.1.2 ∧ x.2.1 ≠ x.2.2 then
      ∑ u : p, ∑ v : q, P x.1.1 u * B x.1.2 v * P x.2.1 u * B x.2.2 v
    else 0
  have hnorm_pt (ω : Ω) : ‖Pᵀ * (Φ ω)ᵀ * Φ ω * B - Pᵀ * B‖ ^ 2 = ∑ x : ModeQuad α,
      Q4 x * ((cH ω x.1.1 x.1.2 * cH ω x.2.1 x.2.2) * (cS ω x.1.1 x.1.2 * cS ω x.2.1 x.2.2)) := by
    rw [frobenius_norm_sq_eq_sum_sq]; simp_rw [hentry ω]
    rw [sq_sum_offDiag_eq_sum_modeQuad (fun i u ↦ P i u) (fun j v ↦ B j v)
      (fun i j ↦ cH ω i j * cS ω i j)]
    exact Finset.sum_congr rfl fun _ _ ↦ by dsimp only [Q4]; ring
  have hint_Z (x : ModeQuad α) : Integrable (fun ω ↦ (cH ω x.1.1 x.1.2 * cH ω x.2.1 x.2.2) *
      (cS ω x.1.1 x.1.2 * cS ω x.2.1 x.2.2)) μ := by
    refine integrable_of_abs_le_one
      (((hcH_meas x.1.1 x.1.2).mul (hcH_meas x.2.1 x.2.2)).mul
        ((hcS_meas x.1.1 x.1.2).mul (hcS_meas x.2.1 x.2.2))) fun ω ↦ ?_
    have hcS_abs (i j : (k : Fin d) → α k) : |cS ω i j| = 1 := by
      simp only [cS, tensorSketchSign_apply, abs_mul, Finset.abs_prod, (hS _).abs_eq_one,
        Finset.prod_const_one, mul_one]
    simp only [abs_mul, hcS_abs, mul_one]; dsimp [cH]; split_ifs <;> norm_num
  rw [integral_congr_ae (Filter.Eventually.of_forall hnorm_pt),
    integral_finsetSum Finset.univ fun x _ ↦ (hint_Z x).const_mul _]
  let S0 : Finset (Fin d → Fin 3) := Finset.univ.erase (fun _ ↦ 0)
  have hterm_le (x : ModeQuad α) :
      Q4 x * (∫ ω, (cH ω x.1.1 x.1.2 * cH ω x.2.1 x.2.2) *
        (cS ω x.1.1 x.1.2 * cS ω x.2.1 x.2.2) ∂μ) ≤
      (1 / (m : ℝ)) * ∑ σ ∈ S0, if modeMatch σ x.1.1 x.1.2 x.2.1 x.2.2 then
        ∑ u : p, ∑ v : q, |P x.1.1 u * B x.1.2 v * P x.2.1 u * B x.2.2 v| else 0 := by
    dsimp only [Q4]
    by_cases hx : x.1.1 ≠ x.1.2 ∧ x.2.1 ≠ x.2.2
    · simp only [hx.1, hx.2, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
      rw [integral_hash_sign_four_factor hind_modes hind_HS hH hS x.1.1 x.1.2 x.2.1 x.2.2]
      have hH_nn : 0 ≤ ∫ ω, cH ω x.1.1 x.1.2 * cH ω x.2.1 x.2.2 ∂μ :=
        integral_nonneg fun _ ↦ by dsimp [cH]; split_ifs <;> norm_num
      have hH_le : ∫ ω, cH ω x.1.1 x.1.2 * cH ω x.2.1 x.2.2 ∂μ ≤ 1 / (m : ℝ) :=
        (integral_mono
          (integrable_of_abs_le_one ((hcH_meas x.1.1 x.1.2).mul (hcH_meas x.2.1 x.2.2))
            fun _ ↦ by dsimp [cH]; split_ifs <;> norm_num)
          (integrable_of_abs_le_one (hcH_meas x.1.1 x.1.2)
            fun _ ↦ by dsimp [cH]; split_ifs <;> norm_num)
          fun _ ↦ by dsimp [cH]; split_ifs <;> norm_num).trans
          (le_of_eq (integral_hash_collision_tensorSketch_eq hind_modes hH hx.1))
      have hwick_nn : 0 ≤ ∏ k : Fin d, ∫ ω, S k ω (x.1.1 k) * S k ω (x.1.2 k) *
          S k ω (x.2.1 k) * S k ω (x.2.2 k) ∂μ :=
        Finset.prod_nonneg fun k _ ↦ by rw [(hS k).integral_mul_four]; split_ifs <;> norm_num
      have hwick_le : (∏ k : Fin d, ∫ ω, S k ω (x.1.1 k) * S k ω (x.1.2 k) *
          S k ω (x.2.1 k) * S k ω (x.2.2 k) ∂μ) ≤
          ∑ σ ∈ S0, if modeMatch σ x.1.1 x.1.2 x.2.1 x.2.2 then (1 : ℝ) else 0 := by
        by_cases hall : ∀ k : Fin d, (x.1.1 k = x.1.2 k ∧ x.2.1 k = x.2.2 k) ∨
            (x.1.1 k = x.2.1 k ∧ x.1.2 k = x.2.2 k) ∨ (x.1.1 k = x.2.2 k ∧ x.1.2 k = x.2.1 k)
        · rw [Finset.prod_eq_one fun k _ ↦ by
            rw [(hS k).integral_mul_four, ite_eq_left_iff.mpr fun hnot ↦ absurd (hall k) hnot]]
          let σ₀ : Fin d → Fin 3 := fun k ↦
            if x.1.1 k = x.1.2 k ∧ x.2.1 k = x.2.2 k then 0
            else if x.1.1 k = x.2.1 k ∧ x.1.2 k = x.2.2 k then 1 else 2
          have hσ₀_match : modeMatch σ₀ x.1.1 x.1.2 x.2.1 x.2.2 := fun k ↦ by
            dsimp [σ₀]; split_ifs with h0' h1'
            · simp [h0']
            · simp [h1']
            · rcases hall k with h0 | h1 | h2 <;>
                [exact absurd h0 h0'; exact absurd h1 h1'; simp [h2]]
          have hσ₀_ne : σ₀ ≠ fun _ ↦ 0 := fun heq ↦
            hx.1 (funext fun k ↦ ((hσ₀_match k).1 (congrFun heq k)).1)
          have hle := Finset.single_le_sum (f := fun σ : Fin d → Fin 3 ↦
              if modeMatch σ x.1.1 x.1.2 x.2.1 x.2.2 then (1 : ℝ) else 0)
            (fun _ _ ↦ by split_ifs <;> norm_num)
            (Finset.mem_erase.mpr ⟨hσ₀_ne, Finset.mem_univ σ₀⟩)
          rwa [ite_eq_left_iff.mpr fun h ↦ absurd hσ₀_match h] at hle
        · obtain ⟨k, hk⟩ := not_forall.mp hall
          rw [Finset.prod_eq_zero (Finset.mem_univ k) (by
            rw [(hS k).integral_mul_four, ite_eq_right_iff.mpr fun h ↦ absurd h hk])]
          exact Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num
      refine (mul_le_mul (Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ le_abs_self _)
        (mul_le_mul hH_le hwick_le hwick_nn (by positivity)) (mul_nonneg hH_nn hwick_nn)
        (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)).trans_eq ?_
      rw [← mul_assoc, mul_comm _ (1 / (m : ℝ)), mul_assoc, Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
    · simp only [hx, ↓reduceIte, zero_mul]
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity)
  simp_rw [integral_const_mul]; refine (Finset.sum_le_sum fun x _ ↦ hterm_le x).trans ?_
  rw [← Finset.mul_sum, Finset.sum_comm]
  refine (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum (g := fun _ ↦ ‖P‖ ^ 2 * ‖B‖ ^ 2) fun σ _ ↦ ?_) (by positivity)).trans_eq ?_
  · rw [frobenius_norm_sq_eq_sum_sq P, frobenius_norm_sq_eq_sum_sq B]
    exact sum_modeMatch_abs_le σ (fun i u ↦ P i u) (fun j v ↦ B j v)
  · have hcard : (S0.card : ℝ) = (3 : ℝ) ^ d - 1 := by
      rw [show S0.card = 3 ^ d - 1 by simp [S0, Finset.card_erase_of_mem (Finset.mem_univ _)],
        Nat.cast_sub (Nat.one_le_pow d 3 (by decide))]; simp
    rw [Finset.sum_const, nsmul_eq_mul, hcard]; ring

open scoped Matrix.Norms.Frobenius in
/-- **Avron–Nguyen–Woodruff Frobenius second-moment approximate matrix multiplication bound for
Pagh's order-`d` TensorSketch.** Under independent mode pairs `(H k, S k)` where each `H k` is a
3-wise independent uniform hash into `Fin m` and each `S k` is an independent 4-wise independent
Rademacher sign family,
`∫ ω, ‖Pᵀ * (Φ ω)ᵀ * Φ ω * B - Pᵀ * B‖ ^ 2 ∂μ ≤ ((2 + 3 ^ d) / m) * ‖P‖ ^ 2 * ‖B‖ ^ 2`. -/
theorem integral_frobenius_norm_sq_sub_tensorSketch_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {d m : ℕ} [NeZero m] {α : Fin d → Type*} [∀ k, Fintype (α k)]
    {p q : Type*} [Fintype p] [Fintype q]
    {H : (k : Fin d) → Ω → α k → Fin m} {S : (k : Fin d) → Ω → α k → ℝ}
    (hind_modes : iIndepFun (fun k ω ↦ (H k ω, S k ω)) μ) (hind_HS : ∀ k, IndepFun (H k) (S k) μ)
    (hH : ∀ k, IsThreeWiseUniformHash μ (H k)) (hS : ∀ k, IsFourWiseRademacherSign μ (S k))
    (P : Matrix ((k : Fin d) → α k) p ℝ) (B : Matrix ((k : Fin d) → α k) q ℝ) :
    ∫ ω, ‖Pᵀ * (tensorSketchMatrix (fun k ↦ H k ω) (fun k ↦ S k ω))ᵀ *
        tensorSketchMatrix (fun k ↦ H k ω) (fun k ↦ S k ω) * B - Pᵀ * B‖ ^ 2 ∂μ ≤
      ((2 + 3 ^ d : ℝ) / (m : ℝ)) * ‖P‖ ^ 2 * ‖B‖ ^ 2 := by
  refine (integral_frobenius_norm_sq_sub_tensorSketch_le_three_pow_sub_one
    hind_modes hind_HS hH hS P B).trans ?_
  have hpow : ((3 : ℝ) ^ d - 1) / (m : ℝ) ≤ (2 + 3 ^ d : ℝ) / (m : ℝ) := by gcongr; linarith
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hpow (by positivity)

open scoped Matrix.Norms.Frobenius in
private lemma measureReal_frobenius_norm_sq_sub_countSketch_of_integral_le
    {Ω n p q : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {m : ℕ} [NeZero m] [Fintype n] [Fintype p] [Fintype q]
    {h : Ω → n → Fin m} {s : Ω → n → ℝ} (P : Matrix n p ℝ) (B : Matrix n q ℝ) {K ε δ : ℝ}
    (hint : ∫ ω, ‖Pᵀ * (countSketchOp (h ω) (s ω))ᵀ * countSketchOp (h ω) (s ω) * B -
        Pᵀ * B‖ ^ 2 ∂μ ≤ (K / (m : ℝ)) * ‖P‖ ^ 2 * ‖B‖ ^ 2)
    (hh : ∀ i, Measurable fun ω ↦ h ω i) (hs : ∀ i, Measurable fun ω ↦ s ω i)
    (hs_abs : ∀ ω i, |s ω i| ≤ 1) (hε : 0 < ε) (hδ : 0 < δ) (hm : K / (ε ^ 2 * δ) ≤ (m : ℝ)) :
    1 - δ ≤ μ.real {ω |
      ‖Pᵀ * (countSketchOp (h ω) (s ω))ᵀ * countSketchOp (h ω) (s ω) * B -
        Pᵀ * B‖ ^ 2 ≤ ε ^ 2 * ‖P‖ ^ 2 * ‖B‖ ^ 2} := by
  let Φ : Ω → Matrix (Fin m) n ℝ := fun ω ↦ countSketchOp (h ω) (s ω)
  let Z : Ω → ℝ := fun ω ↦ ‖Pᵀ * (Φ ω)ᵀ * Φ ω * B - Pᵀ * B‖ ^ 2
  let c : ℝ := ε ^ 2 * ‖P‖ ^ 2 * ‖B‖ ^ 2
  by_cases hc0 : c = 0
  · have hPB0 : P = 0 ∨ B = 0 := (mul_eq_zero.mp hc0).imp
      (fun h1 ↦ norm_eq_zero.mp (sq_eq_zero_iff.mp
        ((mul_eq_zero.mp h1).resolve_left (pow_ne_zero 2 hε.ne'))))
      (fun hB2 ↦ norm_eq_zero.mp (sq_eq_zero_iff.mp hB2))
    have hset : {ω | Z ω ≤ c} = Set.univ := Set.eq_univ_of_forall fun ω ↦ by
      rcases hPB0 with rfl | rfl <;> simp [Z, hc0]
    change 1 - δ ≤ μ.real {ω | Z ω ≤ c}; rw [hset]; simp [Measure.real]; linarith
  · have hc_pos : 0 < c := lt_of_le_of_ne (by positivity) (Ne.symm hc0)
    have hΦ_meas : Measurable Φ := measurable_countSketchOp hh hs
    have hZ_meas : Measurable Z := by
      rw [show Z = fun ω ↦ ∑ u : p, ∑ v : q, ((Pᵀ * (Φ ω)ᵀ * Φ ω * B - Pᵀ * B) u v) ^ 2 by
        ext ω; exact frobenius_norm_sq_eq_sum_sq _]
      refine Finset.measurable_sum Finset.univ fun _ _ ↦
        Finset.measurable_sum Finset.univ fun _ _ ↦ Measurable.pow_const ?_ 2
      simp only [Matrix.sub_apply, Matrix.mul_apply, transpose_apply]
      exact ((Finset.measurable_sum Finset.univ fun _ _ ↦
        (Finset.measurable_sum Finset.univ fun _ _ ↦
          (Finset.measurable_sum Finset.univ fun _ _ ↦
            measurable_const.mul hΦ_meas.eval_matrix).mul hΦ_meas.eval_matrix).mul
          measurable_const).sub measurable_const)
    let CΦ : ℝ := Real.sqrt ((m : ℝ) * (Fintype.card n : ℝ))
    have hΦ_norm (ω : Ω) : ‖Φ ω‖ ≤ CΦ ∧ ‖(Φ ω)ᵀ‖ ≤ CΦ := by
      have hle : ∑ b : Fin m, ∑ i : n, Φ ω b i ^ 2 ≤ (m : ℝ) * (Fintype.card n : ℝ) := by
        refine (Finset.sum_le_sum (g := fun _ ↦ (Fintype.card n : ℝ))
          fun _ _ ↦ ?_).trans_eq (by simp)
        refine (Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun i _ ↦ ?_).trans_eq (by simp)
        dsimp [Φ]; rw [countSketchOp_apply]; split_ifs
        · have hbd := abs_le.mp (hs_abs ω i); nlinarith
        · norm_num
      refine ⟨(Real.le_sqrt (norm_nonneg _) (by positivity)).mpr
          (by rwa [frobenius_norm_sq_eq_sum_sq]),
        (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr ?_⟩
      rw [frobenius_norm_sq_eq_sum_sq, Finset.sum_comm]; simpa only [transpose_apply] using hle
    have hZ_int : Integrable Z μ := by
      refine Integrable.of_mem_Icc 0 ((‖Pᵀ‖ * CΦ * CΦ * ‖B‖ + ‖Pᵀ * B‖) ^ 2) hZ_meas.aemeasurable
        (Filter.Eventually.of_forall fun ω ↦ ⟨sq_nonneg _, ?_⟩)
      refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr ((norm_sub_le _ _).trans
        (add_le_add_left ?_ _))
      exact ((frobenius_norm_mul (Pᵀ * (Φ ω)ᵀ * Φ ω) B).trans
        (mul_le_mul_of_nonneg_right ((frobenius_norm_mul (Pᵀ * (Φ ω)ᵀ) (Φ ω)).trans
          (mul_le_mul (frobenius_norm_mul Pᵀ (Φ ω)ᵀ) (hΦ_norm ω).1 (norm_nonneg _)
            (by positivity))) (norm_nonneg B))).trans (by gcongr; exact (hΦ_norm ω).2)
    have hm_pos : 0 < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne m))
    have hKc : (K / (m : ℝ)) * ‖P‖ ^ 2 * ‖B‖ ^ 2 ≤ δ * c := by
      have h1 : K ≤ (m : ℝ) * (ε ^ 2 * δ) := (div_le_iff₀ (by positivity)).mp hm
      have h2 : K / (m : ℝ) ≤ δ * ε ^ 2 := (div_le_iff₀ hm_pos).mpr (by linarith)
      exact (show (K / (m : ℝ)) * ‖P‖ ^ 2 * ‖B‖ ^ 2 = (K / (m : ℝ)) * (‖P‖ ^ 2 * ‖B‖ ^ 2) by
        ring).trans_le
        ((mul_le_mul_of_nonneg_right h2 (by positivity)).trans_eq (by dsimp [c]; ring))
    have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := μ) (f := Z)
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _) hZ_int c
    have hsub : {ω | Z ω ≤ c}ᶜ ⊆ {ω | c ≤ Z ω} := fun _ hω ↦ by
      simp only [Set.mem_compl_iff, Set.mem_ofPred, not_le] at hω; exact hω.le
    have hcompl_le : μ.real {ω | Z ω ≤ c}ᶜ ≤ δ := (measureReal_mono hsub (measure_ne_top μ _)).trans
      (le_of_mul_le_mul_left (by linarith [hmarkov, show ∫ ω, Z ω ∂μ ≤ _ from hint, hKc]) hc_pos)
    have hadd := measureReal_add_measureReal_compl (μ := μ) (s := {ω | Z ω ≤ c})
      (hZ_meas (measurableSet_Iic (a := c)))
    rw [show μ.real (Set.univ : Set Ω) = 1 by simp [Measure.real]] at hadd
    change 1 - δ ≤ μ.real {ω | Z ω ≤ c}; linarith

open scoped Matrix.Norms.Frobenius in
/-- **High-probability approximate matrix multiplication for Pagh's order-`d` TensorSketch.**
For `0 < ε`, `0 < δ`, and `((2 + 3 ^ d) / (ε ^ 2 * δ)) ≤ m`,
`1 - δ ≤ μ.real {ω | ‖Pᵀ * (Φ ω)ᵀ * Φ ω * B - Pᵀ * B‖ ^ 2 ≤ ε ^ 2 * ‖P‖ ^ 2 * ‖B‖ ^ 2}`. -/
theorem measureReal_frobenius_norm_sq_sub_tensorSketch_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {d m : ℕ} [NeZero m] {α : Fin d → Type*} [∀ k, Fintype (α k)]
    {p q : Type*} [Fintype p] [Fintype q]
    {H : (k : Fin d) → Ω → α k → Fin m} {S : (k : Fin d) → Ω → α k → ℝ}
    (hind_modes : iIndepFun (fun k ω ↦ (H k ω, S k ω)) μ) (hind_HS : ∀ k, IndepFun (H k) (S k) μ)
    (hH : ∀ k, IsThreeWiseUniformHash μ (H k)) (hS : ∀ k, IsFourWiseRademacherSign μ (S k))
    (P : Matrix ((k : Fin d) → α k) p ℝ) (B : Matrix ((k : Fin d) → α k) q ℝ)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hm : ((2 + 3 ^ d : ℝ) / (ε ^ 2 * δ)) ≤ (m : ℝ)) :
    1 - δ ≤ μ.real {ω |
      ‖Pᵀ * (tensorSketchMatrix (fun k ↦ H k ω) (fun k ↦ S k ω))ᵀ *
        tensorSketchMatrix (fun k ↦ H k ω) (fun k ↦ S k ω) * B - Pᵀ * B‖ ^ 2 ≤
        ε ^ 2 * ‖P‖ ^ 2 * ‖B‖ ^ 2} := by
  have hint := integral_frobenius_norm_sq_sub_tensorSketch_le hind_modes hind_HS hH hS P B
  simp only [tensorSketchMatrix_def] at hint ⊢
  exact measureReal_frobenius_norm_sq_sub_countSketch_of_integral_le P B hint
    (fun i ↦ Finset.measurable_sum Finset.univ fun k _ ↦ (hH k).measurable (i k))
    (fun i ↦ Finset.measurable_prod Finset.univ fun k _ ↦ (hS k).measurable (i k))
    (fun _ _ ↦ by simp [tensorSketchSign_apply, Finset.abs_prod, (hS _).abs_eq_one]) hε hδ hm

private lemma submatrix_id_mul_submatrix_id {n r t : Type*} [Fintype n]
    (e : (Fin 1 → n) ≃ n) (M : Matrix r n ℝ) (N : Matrix n t ℝ) :
    M.submatrix id e * N.submatrix e id = M * N := by
  ext u v; simp only [Matrix.mul_apply, submatrix_apply, id_eq]
  exact e.sum_comp (fun i : n ↦ M u i * N i v)

open scoped Matrix.Norms.Frobenius in
private lemma submatrix_equiv_norm_sq {m' n r : Type*} [Fintype m'] [Fintype n] [Fintype r]
    (e : m' ≃ n) (M : Matrix n r ℝ) : ‖M.submatrix e id‖ ^ 2 = ‖M‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_sum_sq, frobenius_norm_sq_eq_sum_sq,
    ← e.sum_comp (fun x ↦ ∑ j : r, M x j ^ 2)]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by simp [submatrix_apply]

open scoped Matrix.Norms.Frobenius in
/-- **CountSketch Frobenius second-moment approximate matrix multiplication bound (`2 / m`).**
For an independent pair `(h, s)` of a 3-wise uniform hash `h` and 4-wise Rademacher sign `s`,
`∫ ω, ‖Pᵀ * (countSketchOp (h ω) (s ω))ᵀ * countSketchOp (h ω) (s ω) * B - Pᵀ * B‖ ^ 2 ∂μ
≤ (2 / m) * ‖P‖ ^ 2 * ‖B‖ ^ 2`. -/
theorem integral_frobenius_norm_sq_sub_countSketch_le
    {Ω n p q : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {m : ℕ} [NeZero m] [Fintype n] [Fintype p] [Fintype q] {h : Ω → n → Fin m} {s : Ω → n → ℝ}
    (hind : IndepFun h s μ) (hh : IsThreeWiseUniformHash μ h) (hs : IsFourWiseRademacherSign μ s)
    (P : Matrix n p ℝ) (B : Matrix n q ℝ) :
    ∫ ω, ‖Pᵀ * (countSketchOp (h ω) (s ω))ᵀ * countSketchOp (h ω) (s ω) * B -
        Pᵀ * B‖ ^ 2 ∂μ ≤ (2 / (m : ℝ)) * ‖P‖ ^ 2 * ‖B‖ ^ 2 := by
  let e : (Fin 1 → n) ≃ n := Equiv.funUnique (Fin 1) n
  have hmain := integral_frobenius_norm_sq_sub_tensorSketch_le_three_pow_sub_one
    (α := fun _ : Fin 1 ↦ n) (H := fun _ ↦ h) (S := fun _ ↦ s) iIndepFun.of_subsingleton
    (fun _ ↦ hind) (fun _ ↦ hh) (fun _ ↦ hs) (P.submatrix e id) (B.submatrix e id)
  have hmat_eq (ω : Ω) :
      (P.submatrix e id)ᵀ * (tensorSketchMatrix (fun _ : Fin 1 ↦ h ω) (fun _ : Fin 1 ↦ s ω))ᵀ *
        tensorSketchMatrix (fun _ : Fin 1 ↦ h ω) (fun _ : Fin 1 ↦ s ω) * B.submatrix e id -
        (P.submatrix e id)ᵀ * B.submatrix e id =
      Pᵀ * (countSketchOp (h ω) (s ω))ᵀ * countSketchOp (h ω) (s ω) * B - Pᵀ * B := by
    have hΦ : tensorSketchMatrix (fun _ : Fin 1 ↦ h ω) (fun _ : Fin 1 ↦ s ω) =
        (countSketchOp (h ω) (s ω)).submatrix id e := by
      ext b i; simp [tensorSketchMatrix_apply, countSketchOp_apply, e]
    have hPt : (P.submatrix e id)ᵀ = Pᵀ.submatrix id e := by ext; simp
    have hΦt : ((countSketchOp (h ω) (s ω)).submatrix id e)ᵀ =
        (countSketchOp (h ω) (s ω))ᵀ.submatrix e id := by ext; simp
    rw [hPt, hΦ, hΦt, submatrix_id_mul_submatrix_id e Pᵀ _, submatrix_id_mul_submatrix_id e Pᵀ B,
      Matrix.mul_assoc, submatrix_id_mul_submatrix_id e _ B, ← Matrix.mul_assoc]
  rw [integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ congrArg (‖·‖ ^ 2) (hmat_eq ω)),
    submatrix_equiv_norm_sq e P, submatrix_equiv_norm_sq e B] at hmain
  rwa [show (((3 : ℝ) ^ 1 - 1) / (m : ℝ)) = 2 / (m : ℝ) by ring] at hmain

open scoped Matrix.Norms.Frobenius in
/-- **High-probability approximate matrix multiplication for CountSketch (`m ≥ 2 / (ε ^ 2 * δ)`).**
For `0 < ε`, `0 < δ`, and `2 / (ε ^ 2 * δ) ≤ m`,
`1 - δ ≤ μ.real {ω | ‖Pᵀ * (Φ ω)ᵀ * Φ ω * B - Pᵀ * B‖ ^ 2 ≤ ε ^ 2 * ‖P‖ ^ 2 * ‖B‖ ^ 2}`. -/
theorem measureReal_frobenius_norm_sq_sub_countSketch_le
    {Ω n p q : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {m : ℕ} [NeZero m] [Fintype n] [Fintype p] [Fintype q] {h : Ω → n → Fin m} {s : Ω → n → ℝ}
    (hind : IndepFun h s μ) (hh : IsThreeWiseUniformHash μ h) (hs : IsFourWiseRademacherSign μ s)
    (P : Matrix n p ℝ) (B : Matrix n q ℝ)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hm : (2 : ℝ) / (ε ^ 2 * δ) ≤ (m : ℝ)) :
    1 - δ ≤ μ.real {ω |
      ‖Pᵀ * (countSketchOp (h ω) (s ω))ᵀ * countSketchOp (h ω) (s ω) * B -
        Pᵀ * B‖ ^ 2 ≤ ε ^ 2 * ‖P‖ ^ 2 * ‖B‖ ^ 2} :=
  measureReal_frobenius_norm_sq_sub_countSketch_of_integral_le P B
    (integral_frobenius_norm_sq_sub_countSketch_le hind hh hs P B)
    hh.measurable hs.measurable (fun ω i ↦ (hs.abs_eq_one ω i).le) hε hδ hm

private lemma norm_sq_toEuclideanLin_eq_inner {s r : Type*} [Fintype s] [Fintype r]
    [DecidableEq r] (M : Matrix s r ℝ) (x : EuclideanSpace ℝ r) :
    ‖M.toEuclideanLin x‖ ^ 2 = ⟪x, (Mᵀ * M).toEuclideanLin x⟫_ℝ := by
  classical
  simpa only [toEuclideanLin, toLpLin_one, LinearMap.id_apply, Matrix.mul_one,
    conjTranspose_eq_transpose_of_trivial, real_inner_self_eq_norm_sq] using
    M.inner_toEuclideanLin_toEuclideanLin (1 : Matrix s s ℝ) x

/-- **CountSketch oblivious subspace embedding guarantee on orthonormal-column ranges.**
For `Q.IsOrthonormalCols`, `0 < γ < 1`, `0 < δ`, and `2 * R ^ 2 / (γ ^ 2 * δ) ≤ m`, CountSketch is
a `γ`-subspace embedding for `LinearMap.range Q.toEuclideanLin` with probability `≥ 1 - δ`. -/
theorem measureReal_countSketch_subspaceEmbedding_orthonormal
    {Ω n : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {m R : ℕ} [NeZero m] [Fintype n] [DecidableEq n] {h : Ω → n → Fin m} {s : Ω → n → ℝ}
    (hind : IndepFun h s μ) (hh : IsThreeWiseUniformHash μ h) (hs : IsFourWiseRademacherSign μ s)
    {Q : Matrix n (Fin R) ℝ} (hQ : Q.IsOrthonormalCols) {γ δ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hδ : 0 < δ) (hm : 2 * (R : ℝ) ^ 2 / (γ ^ 2 * δ) ≤ (m : ℝ)) :
    1 - δ ≤ μ.real {ω | (countSketchOp (h ω) (s ω)).IsSubspaceEmbedding
      (LinearMap.range Q.toEuclideanLin) γ} := by
  open scoped Matrix.Norms.Frobenius in
  by_cases hR : R = 0
  · subst hR; have hset : {ω | (countSketchOp (h ω) (s ω)).IsSubspaceEmbedding
        (LinearMap.range Q.toEuclideanLin) γ} = Set.univ := Set.eq_univ_of_forall fun ω ↦
      isSubspaceEmbedding_iff.mpr ⟨hγ0.le, hγ1, by rintro _ ⟨x, rfl⟩; simp [Subsingleton.elim x 0]⟩
    rw [hset]; simp [Measure.real]; linarith
  · have hR_pos : 0 < (R : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hR)
    have hQ_gram : Qᵀ * Q = 1 := isOrthonormalCols_iff.mp hQ
    have hQ_norm_sq : ‖Q‖ ^ 2 = (R : ℝ) := by
      rw [← real_inner_self_eq_norm_sq, frobenius_inner_eq_trace_conjTranspose_mul,
        conjTranspose_eq_transpose_of_trivial, hQ_gram, trace_one, Fintype.card_fin]
    have hm_ε : (2 : ℝ) / ((γ / (R : ℝ)) ^ 2 * δ) ≤ (m : ℝ) := by
      rwa [show (2 : ℝ) / ((γ / (R : ℝ)) ^ 2 * δ) = 2 * (R : ℝ) ^ 2 / (γ ^ 2 * δ) by
        field_simp [hR_pos.ne', hγ0.ne', hδ.ne']]
    refine (measureReal_frobenius_norm_sq_sub_countSketch_le hind hh hs Q Q
      (div_pos hγ0 hR_pos) hδ hm_ε).trans (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top μ _))
    simp only [Set.mem_ofPred] at hω ⊢
    rw [hQ_norm_sq, show (γ / (R : ℝ)) ^ 2 * (R : ℝ) * (R : ℝ) = γ ^ 2 by
      field_simp [hR_pos.ne']] at hω
    let Φ : Matrix (Fin m) n ℝ := countSketchOp (h ω) (s ω)
    let E : Matrix (Fin R) (Fin R) ℝ := Qᵀ * Φᵀ * Φ * Q - Qᵀ * Q
    have hE_norm : ‖E‖ ≤ γ := (sq_le_sq₀ (norm_nonneg E) hγ0.le).mp hω
    refine isSubspaceEmbedding_iff.mpr ⟨hγ0.le, hγ1, ?_⟩; rintro _ ⟨x, rfl⟩
    have hone_R : (1 : Matrix (Fin R) (Fin R) ℝ).toEuclideanLin = LinearMap.id := by
      simp [toEuclideanLin, toLpLin_one]
    have hQx_norm : ‖Q.toEuclideanLin x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [norm_sq_toEuclideanLin_eq_inner, hQ_gram, hone_R, LinearMap.id_apply,
        real_inner_self_eq_norm_sq]
    have hΦQx_sub : ‖Φ.toEuclideanLin (Q.toEuclideanLin x)‖ ^ 2 - ‖Q.toEuclideanLin x‖ ^ 2 =
        ⟪x, E.toEuclideanLin x⟫_ℝ := by
      rw [show Φ.toEuclideanLin (Q.toEuclideanLin x) = (Φ * Q).toEuclideanLin x by
          simp only [toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply],
        norm_sq_toEuclideanLin_eq_inner, show (Φ * Q)ᵀ * (Φ * Q) = Qᵀ * Φᵀ * Φ * Q by
          simp only [transpose_mul, Matrix.mul_assoc], hQx_norm,
        show E.toEuclideanLin x = (Qᵀ * Φᵀ * Φ * Q).toEuclideanLin x - x by
          simp only [E, hQ_gram, map_sub, hone_R, LinearMap.sub_apply, LinearMap.id_apply],
        inner_sub_right, real_inner_self_eq_norm_sq]
    have hEx_norm : ‖E.toEuclideanLin x‖ ≤ ‖E‖ * ‖x‖ := by
      refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp ?_
      rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        frobenius_norm_sq_eq_sum_sq, Finset.sum_mul]
      refine Finset.sum_le_sum fun r _ ↦ ?_
      rw [show (E.toEuclideanLin x) r = ∑ c : Fin R, E r c * x c by
        simp [toEuclideanLin, toLpLin_apply, mulVec, dotProduct], Real.norm_eq_abs, sq_abs]
      simpa only [Real.norm_eq_abs, sq_abs] using
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun c ↦ E r c) (fun c ↦ x c)
    obtain ⟨hlo, hhi⟩ := abs_le.mp (show
        |‖Φ.toEuclideanLin (Q.toEuclideanLin x)‖ ^ 2 - ‖Q.toEuclideanLin x‖ ^ 2| ≤
          γ * ‖Q.toEuclideanLin x‖ ^ 2 by
      rw [hΦQx_sub, hQx_norm]
      exact (abs_real_inner_le_norm x (E.toEuclideanLin x)).trans
        ((mul_le_mul_of_nonneg_left hEx_norm (norm_nonneg x)).trans
          ((show ‖x‖ * (‖E‖ * ‖x‖) = ‖E‖ * ‖x‖ ^ 2 by ring).trans_le
            (mul_le_mul_of_nonneg_right hE_norm (sq_nonneg ‖x‖)))))
    exact ⟨by linarith, by linarith⟩

end SecondMomentAndAMM

end Matrix
