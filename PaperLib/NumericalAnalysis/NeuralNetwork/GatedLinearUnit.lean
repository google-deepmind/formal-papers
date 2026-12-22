module

public import PaperLib.NumericalAnalysis.CircularConvolution
public import Mathlib.LinearAlgebra.Matrix.Hadamard

/-!
# Gated Linear Unit Forward Pass, Rank-One Decomposition, and Pruning Invariance

This module develops the algebraic theory of Gated Linear Unit (GLU) feedforward layers over
matrices using Mathlib's Hadamard product (`Matrix.hadamard`, `⊙`) and entrywise map (`Matrix.map`),
including the Swish-GLU forward pass (reusing `NeuralNetwork.swish` from
`PaperLib.NumericalAnalysis.CircularConvolution`), the rank-one hidden-neuron additive
decomposition, exact structured pruning invariance under simultaneous column-and-row masking
(`NeuralNetwork.gluZeroCols`, `NeuralNetwork.gluZeroRows`) and injective submatrix compression
(`NeuralNetwork.gluPruneCols`, `NeuralNetwork.gluPruneRows`), and a concrete $2 \times 3 \times 2$
Swish-GLU structured pruning witness.

## Main declarations

- **GLU forward pass and compression operators**: `NeuralNetwork.gluForward`,
  `NeuralNetwork.swishGluForward`, `NeuralNetwork.gluNeuronTerm`, `NeuralNetwork.gluZeroCols`,
  `NeuralNetwork.gluZeroRows`, `NeuralNetwork.gluPruneCols`, `NeuralNetwork.gluPruneRows`.
- **Rank-one decomposition and pruning invariance**:
  `NeuralNetwork.gluZeroCols_eq_self_of_mul_diagonal_eq_zero`,
  `NeuralNetwork.gluForward_eq_sum_gluNeuronTerm`,
  `NeuralNetwork.gluForward_zeroRows_of_mul_diagonal_eq_zero`,
  `NeuralNetwork.gluForward_zeroCols_zeroRows_of_mul_diagonal_eq_zero`,
  `NeuralNetwork.gluForward_pruneCols_pruneRows`.
- **Concrete witness**: `NeuralNetwork.swishGluForward_prune_fin_three_to_two_witness`.

## References

* Hanyu Hu, Xiaoming Yuan, *SPAP: Structured Pruning via Alternating Optimization and Penalty
  Methods*, arXiv:2505.03373 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace NeuralNetwork

open scoped Matrix

section GluForwardAndPruning

/-- Gated Linear Unit (GLU) forward pass
`Wdown * ((Wup * X) ⊙ (Wgate * X).map act)` for an entrywise scalar activation `act`. -/
def gluForward {m n p R : Type*} [CommSemiring R] [Fintype m] [Fintype n]
    (act : R → R) (Wdown : Matrix m n R) (Wup Wgate : Matrix n m R)
    (X : Matrix m p R) : Matrix m p R :=
  Wdown * ((Wup * X) ⊙ (Wgate * X).map act)

/-- Unfolded definition of `NeuralNetwork.gluForward`. -/
theorem gluForward_def {m n p R : Type*} [CommSemiring R] [Fintype m] [Fintype n]
    (act : R → R) (Wdown : Matrix m n R) (Wup Wgate : Matrix n m R)
    (X : Matrix m p R) :
    gluForward act Wdown Wup Wgate X =
      Wdown * ((Wup * X) ⊙ (Wgate * X).map act) := rfl

@[simp, grind =]
theorem gluForward_apply {m n p R : Type*} [CommSemiring R] [Fintype m] [Fintype n]
    (act : R → R) (Wdown : Matrix m n R) (Wup Wgate : Matrix n m R)
    (X : Matrix m p R) (a : m) (b : p) :
    gluForward act Wdown Wup Wgate X a b =
      ∑ i : n, Wdown a i *
        ((∑ c : m, Wup i c * X c b) * act (∑ c : m, Wgate i c * X c b)) := by
  simp [gluForward_def, Matrix.mul_apply]

/-- Swish-GLU forward pass specializing `NeuralNetwork.gluForward` to `NeuralNetwork.swish`. -/
noncomputable def swishGluForward {m n p : Type*} [Fintype m] [Fintype n]
    (Wdown : Matrix m n ℝ) (Wup Wgate : Matrix n m ℝ) (X : Matrix m p ℝ) : Matrix m p ℝ :=
  gluForward swish Wdown Wup Wgate X

/-- Unfolded definition of `NeuralNetwork.swishGluForward`. -/
theorem swishGluForward_def {m n p : Type*} [Fintype m] [Fintype n]
    (Wdown : Matrix m n ℝ) (Wup Wgate : Matrix n m ℝ) (X : Matrix m p ℝ) :
    swishGluForward Wdown Wup Wgate X = gluForward swish Wdown Wup Wgate X := rfl

@[simp, grind =]
theorem swishGluForward_apply {m n p : Type*} [Fintype m] [Fintype n]
    (Wdown : Matrix m n ℝ) (Wup Wgate : Matrix n m ℝ) (X : Matrix m p ℝ)
    (a : m) (b : p) :
    swishGluForward Wdown Wup Wgate X a b =
      ∑ i : n, Wdown a i *
        ((∑ c : m, Wup i c * X c b) * swish (∑ c : m, Wgate i c * X c b)) := by
  simp [swishGluForward_def]

/-- Rank-one hidden-neuron contribution `T_{act, i}` to a GLU forward pass. -/
def gluNeuronTerm {m n p R : Type*} [CommSemiring R] [Fintype m]
    (act : R → R) (Wdown : Matrix m n R) (Wup Wgate : Matrix n m R)
    (X : Matrix m p R) (i : n) : Matrix m p R :=
  Matrix.of fun a b ↦
    Wdown a i * ((∑ c : m, Wup i c * X c b) * act (∑ c : m, Wgate i c * X c b))

/-- Unfolded definition of `NeuralNetwork.gluNeuronTerm`. -/
theorem gluNeuronTerm_def {m n p R : Type*} [CommSemiring R] [Fintype m]
    (act : R → R) (Wdown : Matrix m n R) (Wup Wgate : Matrix n m R)
    (X : Matrix m p R) (i : n) :
    gluNeuronTerm act Wdown Wup Wgate X i =
      Matrix.of fun a b ↦
        Wdown a i * ((∑ c : m, Wup i c * X c b) * act (∑ c : m, Wgate i c * X c b)) := rfl

@[simp, grind =]
theorem gluNeuronTerm_apply {m n p R : Type*} [CommSemiring R] [Fintype m]
    (act : R → R) (Wdown : Matrix m n R) (Wup Wgate : Matrix n m R)
    (X : Matrix m p R) (i : n) (a : m) (b : p) :
    gluNeuronTerm act Wdown Wup Wgate X i a b =
      Wdown a i * ((∑ c : m, Wup i c * X c b) * act (∑ c : m, Wgate i c * X c b)) := rfl

/-- Column-masked matrix zeroing column `i` whenever `s i ≠ 0`. -/
noncomputable def gluZeroCols {m n R : Type*} [Zero R]
    (W : Matrix m n R) (s : n → R) : Matrix m n R := by
  classical
  exact Matrix.of fun r i ↦ if s i = 0 then W r i else 0

/-- Unfolded definition of `NeuralNetwork.gluZeroCols`. -/
theorem gluZeroCols_def {m n R : Type*} [Zero R] [DecidableEq R]
    (W : Matrix m n R) (s : n → R) :
    gluZeroCols W s = Matrix.of fun r i ↦ if s i = 0 then W r i else 0 := by
  ext r i
  by_cases h : s i = 0 <;> simp [gluZeroCols, h]

@[simp, grind =]
theorem gluZeroCols_apply {m n R : Type*} [Zero R] [DecidableEq R]
    (W : Matrix m n R) (s : n → R) (r : m) (i : n) :
    gluZeroCols W s r i = if s i = 0 then W r i else 0 := by
  by_cases h : s i = 0 <;> simp [gluZeroCols, h]

/-- Row-masked matrix zeroing row `i` whenever `s i ≠ 0`. -/
noncomputable def gluZeroRows {n m R : Type*} [Zero R]
    (W : Matrix n m R) (s : n → R) : Matrix n m R := by
  classical
  exact Matrix.of fun i c ↦ if s i = 0 then W i c else 0

/-- Unfolded definition of `NeuralNetwork.gluZeroRows`. -/
theorem gluZeroRows_def {n m R : Type*} [Zero R] [DecidableEq R]
    (W : Matrix n m R) (s : n → R) :
    gluZeroRows W s = Matrix.of fun i c ↦ if s i = 0 then W i c else 0 := by
  ext i c
  by_cases h : s i = 0 <;> simp [gluZeroRows, h]

@[simp, grind =]
theorem gluZeroRows_apply {n m R : Type*} [Zero R] [DecidableEq R]
    (W : Matrix n m R) (s : n → R) (i : n) (c : m) :
    gluZeroRows W s i c = if s i = 0 then W i c else 0 := by
  by_cases h : s i = 0 <;> simp [gluZeroRows, h]

/-- Column-compressed submatrix selecting columns along `ι : r → n`. -/
def gluPruneCols {m n r R : Type*} (W : Matrix m n R) (ι : r → n) : Matrix m r R :=
  W.submatrix id ι

/-- Unfolded definition of `NeuralNetwork.gluPruneCols`. -/
theorem gluPruneCols_def {m n r R : Type*} (W : Matrix m n R) (ι : r → n) :
    gluPruneCols W ι = W.submatrix id ι := rfl

@[simp, grind =]
theorem gluPruneCols_apply {m n r R : Type*} (W : Matrix m n R) (ι : r → n) (a : m) (k : r) :
    gluPruneCols W ι a k = W a (ι k) := rfl

/-- Row-compressed submatrix selecting rows along `ι : r → n`. -/
def gluPruneRows {n m r R : Type*} (W : Matrix n m R) (ι : r → n) : Matrix r m R :=
  W.submatrix ι id

/-- Unfolded definition of `NeuralNetwork.gluPruneRows`. -/
theorem gluPruneRows_def {n m r R : Type*} (W : Matrix n m R) (ι : r → n) :
    gluPruneRows W ι = W.submatrix ι id := rfl

@[simp, grind =]
theorem gluPruneRows_apply {n m r R : Type*} (W : Matrix n m R) (ι : r → n) (k : r) (c : m) :
    gluPruneRows W ι k c = W (ι k) c := rfl

/-- If `W * Matrix.diagonal s = 0` over a ring without zero divisors, then every entry `W a i`
with `s i ≠ 0` vanishes, so `gluZeroCols W s = W`. -/
theorem gluZeroCols_eq_self_of_mul_diagonal_eq_zero {m n R : Type*}
    [Semiring R] [NoZeroDivisors R] [Fintype n] [DecidableEq n]
    {W : Matrix m n R} {s : n → R} (h : W * Matrix.diagonal s = 0) :
    gluZeroCols W s = W := by
  classical
  ext a i
  by_cases hsi : s i = 0
  · simp [hsi]
  · have hai : (W * Matrix.diagonal s) a i = 0 := congrArg (fun M ↦ M a i) h
    rw [Matrix.mul_diagonal] at hai
    have hW : W a i = 0 := (mul_eq_zero.mp hai).resolve_right hsi
    simp [hsi, hW]

/-- **Rank-one additive decomposition of a GLU layer**: the forward pass decomposes as the sum
over hidden neurons `i : n` of `NeuralNetwork.gluNeuronTerm`. -/
theorem gluForward_eq_sum_gluNeuronTerm {m n p R : Type*} [CommSemiring R]
    [Fintype m] [Fintype n] (act : R → R) (Wdown : Matrix m n R)
    (Wup Wgate : Matrix n m R) (X : Matrix m p R) :
    gluForward act Wdown Wup Wgate X =
      ∑ i : n, gluNeuronTerm act Wdown Wup Wgate X i := by
  ext a b
  simp [Matrix.sum_apply]

/-- **Simultaneous row-zeroing invariance**: if `Wdown * Matrix.diagonal s = 0` over a domain
`R`, then zeroing rows `i` of both `Wup` and `Wgate` where `s i ≠ 0` preserves the GLU forward
pass identically for any activation function `act`. -/
theorem gluForward_zeroRows_of_mul_diagonal_eq_zero {m n p R : Type*}
    [CommRing R] [NoZeroDivisors R] [Fintype m] [Fintype n] [DecidableEq n]
    (act : R → R) {Wdown : Matrix m n R} {s : n → R}
    (h : Wdown * Matrix.diagonal s = 0) (Wup Wgate : Matrix n m R) (X : Matrix m p R) :
    gluForward act Wdown (gluZeroRows Wup s) (gluZeroRows Wgate s) X =
      gluForward act Wdown Wup Wgate X := by
  classical
  ext a b
  simp only [gluForward_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hsi : s i = 0
  · simp [hsi]
  · have hai : (Wdown * Matrix.diagonal s) a i = 0 := congrArg (fun M ↦ M a i) h
    rw [Matrix.mul_diagonal] at hai
    have hW : Wdown a i = 0 := (mul_eq_zero.mp hai).resolve_right hsi
    simp [hW]

/-- **Simultaneous column-and-row zeroing invariance**: if `Wdown * Matrix.diagonal s = 0` over a
domain `R`, masking `Wdown` columns and `Wup`, `Wgate` rows along `s` preserves `gluForward`. -/
theorem gluForward_zeroCols_zeroRows_of_mul_diagonal_eq_zero {m n p R : Type*}
    [CommRing R] [NoZeroDivisors R] [Fintype m] [Fintype n] [DecidableEq n]
    (act : R → R) {Wdown : Matrix m n R} {s : n → R}
    (h : Wdown * Matrix.diagonal s = 0) (Wup Wgate : Matrix n m R) (X : Matrix m p R) :
    gluForward act (gluZeroCols Wdown s) (gluZeroRows Wup s) (gluZeroRows Wgate s) X =
      gluForward act Wdown Wup Wgate X := by
  rw [gluZeroCols_eq_self_of_mul_diagonal_eq_zero h]
  exact gluForward_zeroRows_of_mul_diagonal_eq_zero act h Wup Wgate X

/-- **Structured submatrix compression invariance**: if `ι : r → n` is injective and every
dropped column `i ∉ Set.range ι` of `Wdown` is identically zero, then evaluating `gluForward` on
the compressed matrices `gluPruneCols Wdown ι`, `gluPruneRows Wup ι`, `gluPruneRows Wgate ι`
produces the exact same output as the uncompressed network. -/
theorem gluForward_pruneCols_pruneRows {m n p r R : Type*} [CommSemiring R]
    [Fintype m] [Fintype n] [Fintype r]
    (act : R → R) {Wdown : Matrix m n R} {ι : r → n}
    (hι : Function.Injective ι) (hzero : ∀ i, i ∉ Set.range ι → ∀ a, Wdown a i = 0)
    (Wup Wgate : Matrix n m R) (X : Matrix m p R) :
    gluForward act (gluPruneCols Wdown ι) (gluPruneRows Wup ι) (gluPruneRows Wgate ι) X =
      gluForward act Wdown Wup Wgate X := by
  classical
  ext a b
  simp only [gluForward_apply, gluPruneCols_apply, gluPruneRows_apply]
  have himg :
      (∑ k : r, Wdown a (ι k) *
        ((∑ c : m, Wup (ι k) c * X c b) * act (∑ c : m, Wgate (ι k) c * X c b))) =
      ∑ i ∈ Finset.univ.image ι, Wdown a i *
        ((∑ c : m, Wup i c * X c b) * act (∑ c : m, Wgate i c * X c b)) := by
    rw [Finset.sum_image (fun k₁ _ k₂ _ hk ↦ hι hk)]
  rw [himg]
  refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
  have hiRange : i ∉ Set.range ι := by
    intro ⟨k, hk⟩
    exact hi (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, hk⟩)
  rw [hzero i hiRange a, zero_mul]

end GluForwardAndPruning

section Witnesses

/-- Concrete $2 \times 3 \times 2$ Swish-GLU structured pruning witness: eliminating the middle
hidden neuron (`1 : Fin 3`) via `Fin.succAbove 1` when column `1` of `Wdown` is zero yields
identical outputs between the $3$-neuron forward pass and the compressed $2$-neuron forward pass
for nonzero weight and activation matrices. -/
theorem swishGluForward_prune_fin_three_to_two_witness :
    let Wdown : Matrix (Fin 2) (Fin 3) ℝ :=
      Matrix.of ![![1, 0, -2], ![0, 0, 3]]
    let Wup : Matrix (Fin 3) (Fin 2) ℝ :=
      Matrix.of ![![1, 2], ![5, -7], ![-1, 4]]
    let Wgate : Matrix (Fin 3) (Fin 2) ℝ :=
      Matrix.of ![![0, 1], ![-3, 2], ![2, -1]]
    let X : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of ![![1, -1], ![2, 3]]
    let ι : Fin 2 → Fin 3 := Fin.succAbove 1
    swishGluForward (gluPruneCols Wdown ι) (gluPruneRows Wup ι) (gluPruneRows Wgate ι) X =
      swishGluForward Wdown Wup Wgate X ∧
    Wup ≠ 0 ∧ Wgate ≠ 0 ∧ X ≠ 0 := by
  intro Wdown Wup Wgate X ι
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine gluForward_pruneCols_pruneRows swish (Fin.succAbove_right_injective) ?_ Wup Wgate X
    intro i hi a
    fin_cases i
    · exact absurd ⟨0, rfl⟩ hi
    · fin_cases a <;> rfl
    · exact absurd ⟨1, rfl⟩ hi
  · intro h
    have h00 : Wup 0 0 = 0 := by simp [h]
    norm_num [Wup] at h00
  · intro h
    have h01 : Wgate 0 1 = 0 := by simp [h]
    norm_num [Wgate] at h01
  · intro h
    have h00 : X 0 0 = 0 := by simp [h]
    norm_num [X] at h00

end Witnesses

end NeuralNetwork
