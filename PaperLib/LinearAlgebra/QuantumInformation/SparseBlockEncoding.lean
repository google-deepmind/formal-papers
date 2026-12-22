module

public import PaperLib.LinearAlgebra.QuantumInformation.BlockEncoding
public import PaperLib.LinearAlgebra.QuantumInformation.MultiQubitGates
public import Mathlib.Analysis.CStarAlgebra.Matrix

import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Approximate, Exact, and Sparse-Oracle Matrix Block Encodings

This module extends `QuantumInformation.topLeftBlock` and
`QuantumInformation.IsUnitaryBlockEncoding` from
`PaperLib.LinearAlgebra.QuantumInformation.BlockEncoding` with approximate and exact
$(\alpha, \varepsilon)$-block-encodings and canonical sparse-oracle unitary dilations on multi-qubit
registers:

1. **Block-extraction linearity, post-selection action, and contraction**: `topLeftBlock_zero`,
   `topLeftBlock_add`, `topLeftBlock_sub`, `topLeftBlock_neg`, `topLeftBlock_mulVec_eq`, and the
   general Euclidean operator-norm bound `l2_opNorm_topLeftBlock_le`.
2. **General $(\alpha, \varepsilon)$-block-encodings and exact block-encodings**:
   `IsBlockEncoding` and `IsExactBlockEncoding` formalize approximate and exact unitary dilations
   $\lVert A - s \cdot \mathrm{topLeftBlock}_{a_0}(U) \rVert \le \varepsilon$, including entrywise
   characterizations, positive rescaling (`IsExactBlockEncoding.inv_smul`), spectral-norm bounds
   (`IsBlockEncoding.l2_opNorm_le`, `IsExactBlockEncoding.l2_opNorm_le`), post-selection
   norm-squared identity (`IsExactBlockEncoding.ancilla_postselect_norm_sq`), and equivalence with
   `IsUnitaryBlockEncoding` when `0 < scale`.
3. **Sparse-oracle block encodings**: `sparseBlockEncoding` constructs the canonical unitary block
   encoding $(I_2 \otimes D_s \otimes I_{2^n})(I_2 \otimes O_c) O_A (I_2 \otimes D_s \otimes
   I_{2^n})$ from a column-index oracle $O_c$ and entry-rotation oracle $O_A$, proving unitarity
   (`sparseBlockEncoding_mem_unitaryGroup`), the $(0^{m+1})$-ancilla amplitude sum formula
   (`sparseBlockEncoding_entry_sum`), exact $(2^m, 0)$-block-encoding under unique sparse column
   indexing (`isExactBlockEncoding_sparse`), concrete multi-qubit witnesses, and a sharpness
   counterexample showing entry double-counting when distinct sparsity indices collide.

## Main declarations

- `QuantumInformation.topLeftBlock_mulVec_eq`, `QuantumInformation.l2_opNorm_topLeftBlock_le`.
- `QuantumInformation.IsBlockEncoding`, `QuantumInformation.IsExactBlockEncoding`,
  `QuantumInformation.IsExactBlockEncoding.entry_eq`,
  `QuantumInformation.isExactBlockEncoding_of_entry_eq`,
  `QuantumInformation.IsExactBlockEncoding.inv_smul`,
  `QuantumInformation.IsBlockEncoding.l2_opNorm_le`,
  `QuantumInformation.IsExactBlockEncoding.l2_opNorm_le`,
  `QuantumInformation.IsExactBlockEncoding.ancilla_postselect_norm_sq`,
  `QuantumInformation.isExactBlockEncoding_iff_isUnitaryBlockEncoding`.
- `QuantumInformation.sparseBlockEncoding`,
  `QuantumInformation.sparseBlockEncoding_mem_unitaryGroup`,
  `QuantumInformation.sparseBlockEncoding_entry_sum`,
  `QuantumInformation.isExactBlockEncoding_sparse`.

## References

* Diyi Liu, Weijie Du, Lin Lin, James P. Vary, Chao Yang, *An Efficient Quantum Circuit for
  Block Encoding a Pairing Hamiltonian*, arXiv:2402.11205 (2024) (source licensed under CC BY
  4.0).
-/

public section

open scoped Matrix Kronecker Matrix.Norms.L2Operator

namespace QuantumInformation

/-! ### 1. Linearity, post-selection action, and norm contraction for `topLeftBlock` -/

section TopLeftBlockExtras

/-- Extracting the $(a_0, a_0)$ block of the zero matrix gives the zero matrix. -/
lemma topLeftBlock_zero {α β 𝕜 : Type*} [Zero 𝕜] (a₀ : α) :
    topLeftBlock a₀ (0 : Matrix (α × β) (α × β) 𝕜) = 0 := by
  ext i j; simp

/-- Principal ancilla block extraction preserves matrix addition. -/
lemma topLeftBlock_add {α β 𝕜 : Type*} [Add 𝕜] (a₀ : α)
    (U V : Matrix (α × β) (α × β) 𝕜) :
    topLeftBlock a₀ (U + V) = topLeftBlock a₀ U + topLeftBlock a₀ V := by
  ext i j; simp

/-- Principal ancilla block extraction preserves matrix subtraction. -/
lemma topLeftBlock_sub {α β 𝕜 : Type*} [Sub 𝕜] (a₀ : α)
    (U V : Matrix (α × β) (α × β) 𝕜) :
    topLeftBlock a₀ (U - V) = topLeftBlock a₀ U - topLeftBlock a₀ V := by
  ext i j; simp

/-- Principal ancilla block extraction commutes with negation. -/
lemma topLeftBlock_neg {α β 𝕜 : Type*} [Neg 𝕜] (a₀ : α) (U : Matrix (α × β) (α × β) 𝕜) :
    topLeftBlock a₀ (-U) = -topLeftBlock a₀ U := by
  ext i j; simp

/-- Post-selecting the ancilla coordinate on `a₀` after applying `U` to the embedded state
`|a₀⟩ ⊗ x` computes `(topLeftBlock a₀ U *ᵥ x) i`. -/
theorem topLeftBlock_mulVec_eq {α β 𝕜 : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    [NonAssocSemiring 𝕜] (a₀ : α) (U : Matrix (α × β) (α × β) 𝕜) (x : β → 𝕜) (i : β) :
    (U *ᵥ fun (a, j) ↦ if a = a₀ then x j else 0) (a₀, i) = (topLeftBlock a₀ U *ᵥ x) i := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    Finset.sum_eq_single a₀ (fun a _ ha ↦ by simp [ha]) (by simp)]
  simp [Matrix.mulVec, dotProduct]

/-- Extracting the $(a_0, a_0)$ block does not increase the $\ell^2$ operator norm. -/
theorem l2_opNorm_topLeftBlock_le {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (a₀ : α) (U : Matrix (α × β) (α × β) ℂ) :
    ‖topLeftBlock a₀ U‖ ≤ ‖U‖ :=
  Matrix.l2_opNorm_submatrix_le U (Prod.mk_right_injective a₀) (Prod.mk_right_injective a₀)

end TopLeftBlockExtras

/-! ### 2. Approximate and exact $(\alpha, \varepsilon)$-block-encodings -/

section ApproximateBlockEncoding

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- `U` is a `(scale, ε)`-block-encoding of `A` with ancilla reference state `a₀` if `0 ≤ scale`,
`0 ≤ ε`, `U` is unitary on `α × β`, and `‖A - scale • topLeftBlock a₀ U‖ ≤ ε` in the $\ell^2$
operator norm. -/
def IsBlockEncoding (a₀ : α) (scale ε : ℝ) (U : Matrix (α × β) (α × β) ℂ)
    (A : Matrix β β ℂ) : Prop :=
  0 ≤ scale ∧ 0 ≤ ε ∧ U ∈ Matrix.unitaryGroup (α × β) ℂ ∧
    ‖A - (scale : ℂ) • topLeftBlock a₀ U‖ ≤ ε

/-- Unfolding characterization of `IsBlockEncoding`. -/
@[simp, grind =]
lemma isBlockEncoding_iff (a₀ : α) (scale ε : ℝ) (U : Matrix (α × β) (α × β) ℂ)
    (A : Matrix β β ℂ) :
    IsBlockEncoding a₀ scale ε U A ↔
      0 ≤ scale ∧ 0 ≤ ε ∧ U ∈ Matrix.unitaryGroup (α × β) ℂ ∧
        ‖A - (scale : ℂ) • topLeftBlock a₀ U‖ ≤ ε := by rfl

/-- `U` is an exact `scale`-block-encoding (`ε = 0`) of `A` with ancilla reference state `a₀`. -/
def IsExactBlockEncoding (a₀ : α) (scale : ℝ) (U : Matrix (α × β) (α × β) ℂ)
    (A : Matrix β β ℂ) : Prop :=
  IsBlockEncoding a₀ scale 0 U A

/-- Characterization of `IsExactBlockEncoding`: `0 ≤ scale`, `U` is unitary, and
`A = (scale : ℂ) • topLeftBlock a₀ U`. -/
@[simp, grind =]
theorem isExactBlockEncoding_iff (a₀ : α) (scale : ℝ) (U : Matrix (α × β) (α × β) ℂ)
    (A : Matrix β β ℂ) :
    IsExactBlockEncoding a₀ scale U A ↔
      0 ≤ scale ∧ U ∈ Matrix.unitaryGroup (α × β) ℂ ∧
        A = (scale : ℂ) • topLeftBlock a₀ U := by
  rw [IsExactBlockEncoding, isBlockEncoding_iff]
  simp [norm_le_zero_iff, sub_eq_zero]

/-- Entrywise identity `(scale : ℂ) * U (a₀, i) (a₀, j) = A i j` for an exact block-encoding. -/
theorem IsExactBlockEncoding.entry_eq {a₀ : α} {scale : ℝ} {U : Matrix (α × β) (α × β) ℂ}
    {A : Matrix β β ℂ} (h : IsExactBlockEncoding a₀ scale U A) (i j : β) :
    (scale : ℂ) * U (a₀, i) (a₀, j) = A i j := by
  rcases (isExactBlockEncoding_iff a₀ scale U A).mp h with ⟨_, _, rfl⟩
  simp

/-- Constructs an `IsExactBlockEncoding` from `0 ≤ scale`, unitarity of `U`, and the entrywise
identity `∀ i j, (scale : ℂ) * U (a₀, i) (a₀, j) = A i j`. -/
theorem isExactBlockEncoding_of_entry_eq {a₀ : α} {scale : ℝ} {U : Matrix (α × β) (α × β) ℂ}
    {A : Matrix β β ℂ} (hscale : 0 ≤ scale) (hU : U ∈ Matrix.unitaryGroup (α × β) ℂ)
    (hA : ∀ i j, (scale : ℂ) * U (a₀, i) (a₀, j) = A i j) :
    IsExactBlockEncoding a₀ scale U A :=
  (isExactBlockEncoding_iff a₀ scale U A).mpr ⟨hscale, hU, Matrix.ext fun i j ↦ (hA i j).symm⟩

/-- Rescaling an exact `scale`-block-encoding with `0 < scale` yields a normalized `(1, 0)`-block
encoding of `scale⁻¹ • A` by the same unitary `U`. -/
theorem IsExactBlockEncoding.inv_smul {a₀ : α} {scale : ℝ} {U : Matrix (α × β) (α × β) ℂ}
    {A : Matrix β β ℂ} (hpos : 0 < scale) (h : IsExactBlockEncoding a₀ scale U A) :
    IsExactBlockEncoding a₀ 1 U (((scale⁻¹ : ℝ) : ℂ) • A) := by
  rcases (isExactBlockEncoding_iff a₀ scale U A).mp h with ⟨_, hU, rfl⟩
  rw [isExactBlockEncoding_iff]
  refine ⟨zero_le_one, hU, ?_⟩
  have hne : (scale : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
  rw [Complex.ofReal_inv, Complex.ofReal_one, smul_smul, inv_mul_cancel₀ hne]

/-- Equivalence between `IsExactBlockEncoding a₀ scale U A` and `IsUnitaryBlockEncoding U a₀ A
scale` whenever `0 < scale`. -/
theorem isExactBlockEncoding_iff_isUnitaryBlockEncoding {a₀ : α} {scale : ℝ} (hpos : 0 < scale)
    {U : Matrix (α × β) (α × β) ℂ} {A : Matrix β β ℂ} :
    IsExactBlockEncoding a₀ scale U A ↔ IsUnitaryBlockEncoding U a₀ A scale := by
  rw [isExactBlockEncoding_iff, isUnitaryBlockEncoding_iff]
  have hne : (scale : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
  constructor
  · rintro ⟨_, hU, rfl⟩
    refine ⟨hpos, hU, ?_⟩
    rw [smul_smul, Complex.ofReal_inv, inv_mul_cancel₀ hne, one_smul]
  · rintro ⟨_, hU, hblk⟩
    refine ⟨hpos.le, hU, ?_⟩
    rw [hblk, smul_smul, Complex.ofReal_inv, mul_inv_cancel₀ hne, one_smul]

/-- Every `IsUnitaryBlockEncoding U a₀ A scale` yields an `IsExactBlockEncoding a₀ scale U A`. -/
theorem IsUnitaryBlockEncoding.isExactBlockEncoding {a₀ : α} {scale : ℝ}
    {U : Matrix (α × β) (α × β) ℂ} {A : Matrix β β ℂ}
    (h : IsUnitaryBlockEncoding U a₀ A scale) :
    IsExactBlockEncoding a₀ scale U A :=
  (isExactBlockEncoding_iff_isUnitaryBlockEncoding h.pos_alpha).mpr h

/-- Any `(scale, ε)`-block-encoded matrix satisfies the $\ell^2$ operator-norm bound
`‖A‖ ≤ scale + ε`. -/
theorem IsBlockEncoding.l2_opNorm_le {a₀ : α} {scale ε : ℝ} {U : Matrix (α × β) (α × β) ℂ}
    {A : Matrix β β ℂ} (h : IsBlockEncoding a₀ scale ε U A) : ‖A‖ ≤ scale + ε := by
  rcases h with ⟨hscale, _, hU, herr⟩
  have hdecomp :
      A = (scale : ℂ) • topLeftBlock a₀ U + (A - (scale : ℂ) • topLeftBlock a₀ U) := by
    abel
  have hblk : ‖(scale : ℂ) • topLeftBlock a₀ U‖ ≤ scale := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hscale]
    exact mul_le_of_le_one_right hscale (l2_opNorm_topLeftBlock_le_one hU a₀)
  calc
    ‖A‖ = ‖(scale : ℂ) • topLeftBlock a₀ U + (A - (scale : ℂ) • topLeftBlock a₀ U)‖ := by
      rw [← hdecomp]
    _ ≤ ‖(scale : ℂ) • topLeftBlock a₀ U‖ + ‖A - (scale : ℂ) • topLeftBlock a₀ U‖ :=
      norm_add_le _ _
    _ ≤ scale + ε := add_le_add hblk herr

/-- Any matrix admitting an exact `scale`-block-encoding satisfies `‖A‖ ≤ scale`. -/
theorem IsExactBlockEncoding.l2_opNorm_le {a₀ : α} {scale : ℝ} {U : Matrix (α × β) (α × β) ℂ}
    {A : Matrix β β ℂ} (h : IsExactBlockEncoding a₀ scale U A) : ‖A‖ ≤ scale := by
  simpa using IsBlockEncoding.l2_opNorm_le h

/-- Post-selection norm identity: when `U` is a `(1, 0)`-block-encoding of `A` on ancilla `a₀`,
the total squared amplitude of measuring the ancilla in state `a₀` after applying `U` to
`|a₀⟩ ⊗ x` equals `‖Matrix.toEuclideanLin A x‖ ^ 2`. -/
theorem IsExactBlockEncoding.ancilla_postselect_norm_sq {a₀ : α} {U : Matrix (α × β) (α × β) ℂ}
    {A : Matrix β β ℂ} (h : IsExactBlockEncoding a₀ 1 U A) (x : EuclideanSpace ℂ β) :
    (∑ i : β, ‖(U *ᵥ fun (a, j) ↦ if a = a₀ then x.ofLp j else 0) (a₀, i)‖ ^ 2) =
      ‖Matrix.toEuclideanLin A x‖ ^ 2 := by
  rcases (isExactBlockEncoding_iff a₀ 1 U A).mp h with ⟨_, _, hA⟩
  rw [Complex.ofReal_one, one_smul] at hA
  rw [PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [topLeftBlock_mulVec_eq, ← hA]
  simp only [Matrix.ofLp_toLpLin]

end ApproximateBlockEncoding

/-! ### 3. Sparse-oracle unitary block encodings on multi-qubit registers -/

section SparseBlockEncoding

/-- Canonical multi-qubit sparse-oracle block-encoding circuit
$(I_2 \otimes D_s \otimes I_{2^n})(I_2 \otimes O_c) O_A (I_2 \otimes D_s \otimes I_{2^n})$
on `Bool × ((Fin m → Bool) × (Fin n → Bool))`, where `m` is the sparsity-index register size,
`n` is the system register size, `O_c` is the column-index oracle, and `O_A` is the single-ancilla
entry-value rotation oracle. -/
noncomputable def sparseBlockEncoding (m n : ℕ)
    (O_c : Matrix ((Fin m → Bool) × (Fin n → Bool)) ((Fin m → Bool) × (Fin n → Bool)) ℂ)
    (O_A : Matrix (Bool × ((Fin m → Bool) × (Fin n → Bool)))
      (Bool × ((Fin m → Bool) × (Fin n → Bool))) ℂ) :
    Matrix (Bool × ((Fin m → Bool) × (Fin n → Bool)))
      (Bool × ((Fin m → Bool) × (Fin n → Bool))) ℂ :=
  ((1 : Matrix Bool Bool ℂ) ⊗ₖ
      (diffusionOp m ⊗ₖ (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ))) *
    ((1 : Matrix Bool Bool ℂ) ⊗ₖ O_c) * O_A *
    ((1 : Matrix Bool Bool ℂ) ⊗ₖ
      (diffusionOp m ⊗ₖ (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)))

/-- Definitional expansion of `sparseBlockEncoding`. -/
lemma sparseBlockEncoding_def (m n : ℕ)
    (O_c : Matrix ((Fin m → Bool) × (Fin n → Bool)) ((Fin m → Bool) × (Fin n → Bool)) ℂ)
    (O_A : Matrix (Bool × ((Fin m → Bool) × (Fin n → Bool)))
      (Bool × ((Fin m → Bool) × (Fin n → Bool))) ℂ) :
    sparseBlockEncoding m n O_c O_A =
      ((1 : Matrix Bool Bool ℂ) ⊗ₖ
          (diffusionOp m ⊗ₖ (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ))) *
        ((1 : Matrix Bool Bool ℂ) ⊗ₖ O_c) * O_A *
        ((1 : Matrix Bool Bool ℂ) ⊗ₖ
          (diffusionOp m ⊗ₖ (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ))) := by rfl

/-- `sparseBlockEncoding m n O_c O_A` is unitary whenever `O_c` and `O_A` are unitary. -/
theorem sparseBlockEncoding_mem_unitaryGroup (m n : ℕ)
    {O_c : Matrix ((Fin m → Bool) × (Fin n → Bool)) ((Fin m → Bool) × (Fin n → Bool)) ℂ}
    {O_A : Matrix (Bool × ((Fin m → Bool) × (Fin n → Bool)))
      (Bool × ((Fin m → Bool) × (Fin n → Bool))) ℂ}
    (hOc : O_c ∈ Matrix.unitaryGroup ((Fin m → Bool) × (Fin n → Bool)) ℂ)
    (hOA : O_A ∈ Matrix.unitaryGroup (Bool × ((Fin m → Bool) × (Fin n → Bool))) ℂ) :
    sparseBlockEncoding m n O_c O_A ∈
      Matrix.unitaryGroup (Bool × ((Fin m → Bool) × (Fin n → Bool))) ℂ := by
  have hD := Matrix.kronecker_mem_unitary (OneMemClass.one_mem (Matrix.unitaryGroup Bool ℂ))
    (Matrix.kronecker_mem_unitary (diffusionOp_mem_unitaryGroup m)
      (OneMemClass.one_mem (Matrix.unitaryGroup (Fin n → Bool) ℂ)))
  have hC := Matrix.kronecker_mem_unitary (OneMemClass.one_mem (Matrix.unitaryGroup Bool ℂ)) hOc
  exact mul_mem (mul_mem (mul_mem hD hC) hOA) hD

private lemma diffusionOp_zero_entry (m : ℕ) (ℓ : Fin m → Bool) :
    diffusionOp m (fun _ ↦ false) ℓ = (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) ^ m := by
  rw [diffusionOp_apply]
  have hterm : ∀ r : Fin m, hadamardBool false (ℓ r) = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := fun r ↦ by
    cases ℓ r <;> simp
  simp_rw [hterm, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private lemma diffusionOp_entry_zero (m : ℕ) (ℓ : Fin m → Bool) :
    diffusionOp m ℓ (fun _ ↦ false) = (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) ^ m := by
  rw [(diffusionOp_isHermitian m).symm]
  simp only [Matrix.conjTranspose_apply, diffusionOp_zero_entry, star_pow, star_inv₀,
    Complex.star_def, Complex.conj_ofReal]

private lemma one_kronecker_diffusion_mulVec_zero (m n : ℕ) (j : Fin n → Bool) :
    ((1 : Matrix Bool Bool ℂ) ⊗ₖ
        (diffusionOp m ⊗ₖ (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ))) *ᵥ
      Pi.single (false, (fun _ : Fin m ↦ false, j)) 1 =
      ((((Real.sqrt 2 : ℝ) : ℂ)⁻¹) ^ m) •
        ∑ ℓ : Fin m → Bool, Pi.single (false, (ℓ, j)) 1 := by
  ext ⟨b, ⟨ℓ, k⟩⟩
  rw [Matrix.mulVec_single_one, Matrix.col_apply]
  simp only [Matrix.kronecker_apply, Matrix.one_apply, diffusionOp_entry_zero, Pi.smul_apply,
    Finset.sum_apply, smul_eq_mul]
  rw [Finset.sum_eq_single ℓ (fun ℓ' _ hℓ' ↦ by simp [Prod.ext_iff, hℓ'.symm]) (by simp)]
  by_cases hb : b = false <;> by_cases hk : k = j <;> simp [hb, hk, Prod.ext_iff]

private lemma one_kronecker_mulVec_single {β : Type*} [Fintype β] [DecidableEq β]
    (M : Matrix β β ℂ) (b : Bool) (x y : β) (hM : M *ᵥ Pi.single x 1 = Pi.single y 1) :
    ((1 : Matrix Bool Bool ℂ) ⊗ₖ M) *ᵥ Pi.single (b, x) 1 = Pi.single (b, y) 1 := by
  ext ⟨b', z⟩
  have hz := congrFun hM z
  rw [Matrix.mulVec_single_one, Matrix.col_apply] at hz ⊢
  rw [Matrix.kronecker_apply, hz]
  by_cases hb : b' = b
  · subst hb; simp [Pi.single_apply, Prod.ext_iff]
  · simp [hb, Prod.ext_iff]

/-- Matrix element formula on the `|0⟩|0^m⟩` ancilla subspace: when `O_c` maps
`|ℓ⟩|j⟩ ↦ |ℓ⟩|c(j, ℓ)⟩` and `O_A` maps `|0⟩|ℓ⟩|j⟩ ↦ val(ℓ, j)|0⟩|ℓ⟩|j⟩ + rem(ℓ, j)|1⟩|ℓ⟩|j⟩`,
the `(0, 0^m, i; 0, 0^m, j)` entry of `sparseBlockEncoding m n O_c O_A` equals
`2^{-m} ∑ ℓ, if c j ℓ = i then val ℓ j else 0`. -/
theorem sparseBlockEncoding_entry_sum (m n : ℕ)
    {O_c : Matrix ((Fin m → Bool) × (Fin n → Bool)) ((Fin m → Bool) × (Fin n → Bool)) ℂ}
    {O_A : Matrix (Bool × ((Fin m → Bool) × (Fin n → Bool)))
      (Bool × ((Fin m → Bool) × (Fin n → Bool))) ℂ}
    (c : (Fin n → Bool) → (Fin m → Bool) → (Fin n → Bool))
    (val rem : (Fin m → Bool) → (Fin n → Bool) → ℂ)
    (hOc : ∀ ℓ j, O_c *ᵥ Pi.single (ℓ, j) 1 = Pi.single (ℓ, c j ℓ) 1)
    (hOA : ∀ ℓ j, O_A *ᵥ Pi.single (false, (ℓ, j)) 1 =
      val ℓ j • Pi.single (false, (ℓ, j)) 1 + rem ℓ j • Pi.single (true, (ℓ, j)) 1)
    (i j : Fin n → Bool) :
    sparseBlockEncoding m n O_c O_A (false, (fun _ ↦ false, i)) (false, (fun _ ↦ false, j)) =
      (2 ^ m : ℂ)⁻¹ * ∑ ℓ : Fin m → Bool, if c j ℓ = i then val ℓ j else 0 := by
  let D : Matrix (Bool × ((Fin m → Bool) × (Fin n → Bool)))
      (Bool × ((Fin m → Bool) × (Fin n → Bool))) ℂ :=
    (1 : Matrix Bool Bool ℂ) ⊗ₖ (diffusionOp m ⊗ₖ (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ))
  have happly :
      sparseBlockEncoding m n O_c O_A (false, (fun _ ↦ false, i)) (false, (fun _ ↦ false, j)) =
        (D *ᵥ (((1 : Matrix Bool Bool ℂ) ⊗ₖ O_c) *ᵥ
          (O_A *ᵥ (D *ᵥ Pi.single (false, (fun _ ↦ false, j)) 1))))
          (false, (fun _ ↦ false, i)) := by
    symm
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      Matrix.mulVec_single_one, Matrix.col_apply]
    rfl
  rw [happly, one_kronecker_diffusion_mulVec_zero m n j, Matrix.mulVec_smul, Matrix.mulVec_sum]
  simp_rw [hOA]
  rw [Matrix.mulVec_smul, Matrix.mulVec_sum]
  simp_rw [Matrix.mulVec_add, Matrix.mulVec_smul,
    fun ℓ ↦ one_kronecker_mulVec_single O_c false (ℓ, j) (ℓ, c j ℓ) (hOc ℓ j),
    fun ℓ ↦ one_kronecker_mulVec_single O_c true (ℓ, j) (ℓ, c j ℓ) (hOc ℓ j)]
  rw [Matrix.mulVec_sum]
  simp_rw [Matrix.mulVec_add, Matrix.mulVec_smul]
  simp only [Pi.smul_apply, Finset.sum_apply, Pi.add_apply, smul_eq_mul]
  have hD_false : ∀ ℓ : Fin m → Bool,
      (D *ᵥ Pi.single (false, (ℓ, c j ℓ)) 1) (false, (fun _ ↦ false, i)) =
        if c j ℓ = i then (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) ^ m else 0 := fun ℓ ↦ by
    rw [Matrix.mulVec_single_one, Matrix.col_apply]; simp [D, Matrix.one_apply, eq_comm]
  have hD_true : ∀ ℓ : Fin m → Bool,
      (D *ᵥ Pi.single (true, (ℓ, c j ℓ)) 1) (false, (fun _ ↦ false, i)) = 0 := fun ℓ ↦ by
    rw [Matrix.mulVec_single_one, Matrix.col_apply]; simp [D, Matrix.one_apply]
  simp_rw [hD_false, hD_true, mul_zero, add_zero]
  have hpull : (∑ x : Fin m → Bool,
      val x j * if c j x = i then (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) ^ m else 0) =
      ((((Real.sqrt 2 : ℝ) : ℂ)⁻¹) ^ m) *
        ∑ x : Fin m → Bool, if c j x = i then val x j else 0 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_; split_ifs <;> ring
  have hsq : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num), Complex.ofReal_ofNat]
  rw [hpull, ← mul_assoc, ← mul_pow, hsq, inv_pow]

/-- Exact sparse-oracle block-encoding theorem: if `O_c` and `O_A` are unitary oracles encoding
the column-index map `c` and matrix entries `A (c j ℓ) j` with unique sparsity index `ℓ` for every
nonzero entry `A i j ≠ 0`, then reindexing `sparseBlockEncoding m n O_c O_A` by
`(Equiv.prodAssoc _ _ _).symm` gives an exact `2 ^ m`-block-encoding of `A` and an exact
`1`-block-encoding of `(2 ^ m)⁻¹ • A` on the `(false, 0^m)` ancilla state. -/
theorem isExactBlockEncoding_sparse (m n : ℕ)
    {O_c : Matrix ((Fin m → Bool) × (Fin n → Bool)) ((Fin m → Bool) × (Fin n → Bool)) ℂ}
    {O_A : Matrix (Bool × ((Fin m → Bool) × (Fin n → Bool)))
      (Bool × ((Fin m → Bool) × (Fin n → Bool))) ℂ}
    {A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (c : (Fin n → Bool) → (Fin m → Bool) → (Fin n → Bool))
    (hc : ∀ i j, A i j ≠ 0 → ∃! ℓ : Fin m → Bool, c j ℓ = i)
    (hOc_unitary : O_c ∈ Matrix.unitaryGroup ((Fin m → Bool) × (Fin n → Bool)) ℂ)
    (hOA_unitary : O_A ∈ Matrix.unitaryGroup (Bool × ((Fin m → Bool) × (Fin n → Bool))) ℂ)
    (hOc : ∀ ℓ j, O_c *ᵥ Pi.single (ℓ, j) 1 = Pi.single (ℓ, c j ℓ) 1)
    (hOA : ∀ ℓ j, O_A *ᵥ Pi.single (false, (ℓ, j)) 1 =
      A (c j ℓ) j • Pi.single (false, (ℓ, j)) 1 +
        (Real.sqrt (1 - ‖A (c j ℓ) j‖ ^ 2) : ℂ) • Pi.single (true, (ℓ, j)) 1) :
    IsExactBlockEncoding (false, fun _ : Fin m ↦ false) (2 ^ m : ℝ)
        ((sparseBlockEncoding m n O_c O_A).reindex
          (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm) A ∧
      IsExactBlockEncoding (false, fun _ : Fin m ↦ false) 1
        ((sparseBlockEncoding m n O_c O_A).reindex
          (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm)
        (((2 ^ m : ℝ)⁻¹ : ℂ) • A) := by
  have hU : (sparseBlockEncoding m n O_c O_A).reindex
      (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm ∈
      Matrix.unitaryGroup ((Bool × (Fin m → Bool)) × (Fin n → Bool)) ℂ :=
    (reindex_mem_unitaryGroup_iff _ _).mpr
      (sparseBlockEncoding_mem_unitaryGroup m n hOc_unitary hOA_unitary)
  have hmain : IsExactBlockEncoding (false, fun _ : Fin m ↦ false) (2 ^ m : ℝ)
      ((sparseBlockEncoding m n O_c O_A).reindex
        (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm) A := by
    refine isExactBlockEncoding_of_entry_eq (pow_nonneg (by norm_num) m) hU fun i j ↦ ?_
    have hre : ((sparseBlockEncoding m n O_c O_A).reindex
        (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm)
        ((false, fun _ : Fin m ↦ false), i) ((false, fun _ : Fin m ↦ false), j) =
        sparseBlockEncoding m n O_c O_A (false, (fun _ ↦ false, i)) (false, (fun _ ↦ false, j)) :=
      rfl
    rw [hre, sparseBlockEncoding_entry_sum m n c (fun ℓ k ↦ A (c k ℓ) k)
      (fun ℓ k ↦ (Real.sqrt (1 - ‖A (c k ℓ) k‖ ^ 2) : ℂ)) hOc hOA i j]
    have hcongr : (∑ ℓ : Fin m → Bool, if c j ℓ = i then A (c j ℓ) j else 0) =
        ∑ ℓ : Fin m → Bool, if c j ℓ = i then A i j else 0 :=
      Finset.sum_congr rfl fun ℓ _ ↦ by by_cases hℓ : c j ℓ = i <;> simp [hℓ]
    rw [hcongr]
    by_cases hAij : A i j = 0
    · simp [hAij]
    · obtain ⟨ℓ₀, hℓ₀, huniq⟩ := hc i j hAij
      rw [Finset.sum_eq_single ℓ₀
        (fun ℓ _ hne ↦ by
          have hne' : c j ℓ ≠ i := fun hℓ ↦ hne (huniq ℓ hℓ)
          simp [hne']) (by simp)]
      simp only [hℓ₀, ↓reduceIte]
      have hcast : ((2 ^ m : ℝ) : ℂ) = (2 : ℂ) ^ m := by
        rw [Complex.ofReal_pow, Complex.ofReal_ofNat]
      rw [hcast, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero m two_ne_zero), one_mul]
  have h2 := hmain.inv_smul (pow_pos (by norm_num) m)
  rw [Complex.ofReal_inv] at h2
  exact ⟨hmain, h2⟩

end SparseBlockEncoding

/-! ### 4. Concrete multi-qubit witnesses and sharpness of unique sparse column indexing -/

section SparseWitnesses

/-- Non-vacuity at `m = 0` (`1`-sparse identity matrix on `n` qubits): trivial identity oracles
`O_c = 1` and `O_A = 1` satisfy all hypotheses of `isExactBlockEncoding_sparse` and yield an exact
`(1, 0)`-block-encoding of the `2^n × 2^n` identity matrix. -/
theorem isExactBlockEncoding_sparse_one_zero (n : ℕ) :
    IsExactBlockEncoding (false, fun _ : Fin 0 ↦ false) 1
      ((sparseBlockEncoding 0 n 1 1).reindex
        (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm)
      (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := by
  have h := (isExactBlockEncoding_sparse 0 n (A := (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ))
    (fun j _ ↦ j)
    (fun i j hij ↦ ⟨fun k ↦ Fin.elim0 k,
      by by_contra hne; exact hij (Matrix.one_apply_ne (Ne.symm hne)),
      fun ℓ _ ↦ funext fun k ↦ Fin.elim0 k⟩)
    (OneMemClass.one_mem _) (OneMemClass.one_mem _) (fun _ _ ↦ Matrix.one_mulVec _)
    (fun _ _ ↦ by rw [Matrix.one_mulVec]; simp)).1
  simpa using h

private lemma rotYBool_half_kronecker_one_mulVec (ℓ j : Fin 1 → Bool) :
    (rotYBool (2 * Real.arccos (1 / 2)) ⊗ₖ
      (1 : Matrix ((Fin 1 → Bool) × (Fin 1 → Bool)) ((Fin 1 → Bool) × (Fin 1 → Bool)) ℂ)) *ᵥ
      Pi.single (false, (ℓ, j)) 1 =
      (1 / 2 : ℂ) • Pi.single (false, (ℓ, j)) 1 +
        (Real.sqrt (1 - (1 / 2 : ℝ) ^ 2) : ℂ) • Pi.single (true, (ℓ, j)) 1 := by
  have hrot := rotYBool_two_arccos_mulVec_zero (v := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  ext ⟨b, p⟩
  have hb := congrFun hrot b
  rw [Matrix.mulVec_single_one, Matrix.col_apply] at hb ⊢
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hb ⊢
  rw [Matrix.kronecker_apply]
  by_cases hp : p = (ℓ, j)
  · subst hp; simpa [Pi.single_apply] using hb
  · simp [hp, Prod.ext_iff]

/-- Non-vacuity at `m = 1, n = 1` (`2`-sparse matrix with all entries `1 / 2` on `1` qubit):
using `O_c = cnotChain 1` and `O_A = rotYBool (2 * Real.arccos (1 / 2)) ⊗ₖ 1`, all hypotheses of
`isExactBlockEncoding_sparse` hold jointly on a non-diagonal matrix with nontrivial unitary
oracles. -/
theorem isExactBlockEncoding_sparse_halfAllOnes :
    IsExactBlockEncoding (false, fun _ : Fin 1 ↦ false) 2
      ((sparseBlockEncoding 1 1 (cnotChain 1)
        (rotYBool (2 * Real.arccos (1 / 2)) ⊗ₖ 1)).reindex
          (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm)
      (Matrix.of fun _ _ ↦ (1 / 2 : ℂ)) := by
  have hOA_unitary :
      (rotYBool (2 * Real.arccos (1 / 2)) ⊗ₖ
        (1 : Matrix ((Fin 1 → Bool) × (Fin 1 → Bool)) ((Fin 1 → Bool) × (Fin 1 → Bool)) ℂ)) ∈
        Matrix.unitaryGroup (Bool × ((Fin 1 → Bool) × (Fin 1 → Bool))) ℂ :=
    Matrix.kronecker_mem_unitary (rotYBool_mem_unitaryGroup _) (OneMemClass.one_mem _)
  have hc_uniq :
      ∀ i j : Fin 1 → Bool, (Matrix.of fun _ _ : Fin 1 → Bool ↦ (1 / 2 : ℂ)) i j ≠ 0 →
        ∃! ℓ : Fin 1 → Bool, (fun k : Fin 1 ↦ xor (ℓ k) (j k)) = i := fun i j _ ↦
    ⟨fun k ↦ xor (i k) (j k),
      by ext k; dsimp only; cases i k <;> cases j k <;> rfl,
      fun ℓ hℓ ↦ by subst hℓ; ext k; dsimp only; cases ℓ k <;> cases j k <;> rfl⟩
  have hnorm : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
  have h := (isExactBlockEncoding_sparse 1 1 (O_c := cnotChain 1)
    (O_A := rotYBool (2 * Real.arccos (1 / 2)) ⊗ₖ 1) (A := Matrix.of fun _ _ ↦ (1 / 2 : ℂ))
    (fun j ℓ k ↦ xor (ℓ k) (j k)) hc_uniq (cnotChain_mem_unitaryGroup 1) hOA_unitary
    (fun ℓ j ↦ cnotChain_mulVec_single 1 ℓ j)
    (fun ℓ j ↦ by simpa [hnorm] using rotYBool_half_kronecker_one_mulVec ℓ j)).1
  simpa using h

/-- Sharpness of the unique sparse column-index hypothesis in `isExactBlockEncoding_sparse`:
at `m = 1, n = 1`, if two distinct sparsity indices `ℓ` (`fun _ ↦ false` and `fun _ ↦ true`) map
`c j ℓ = j` via the unitary oracle `O_c = 1` for a matrix `A` with nonzero diagonal entry
`A j j = 1 / 2`, then `sparseBlockEncoding` double-counts that entry (producing `(1 / 2 : ℂ)` in
the ancilla block instead of `2⁻¹ * (1 / 2) = 1 / 4`), so it is neither a `2 ^ 1`-block-encoding
of `A` nor a `1`-block-encoding of `(2 ^ 1)⁻¹ • A`. -/
theorem sparseBlockEncoding_double_count_not_isExactBlockEncoding :
    let A : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ := Matrix.of fun _ _ ↦ (1 / 2 : ℂ)
    let O_A : Matrix (Bool × ((Fin 1 → Bool) × (Fin 1 → Bool)))
        (Bool × ((Fin 1 → Bool) × (Fin 1 → Bool))) ℂ :=
      rotYBool (2 * Real.arccos (1 / 2)) ⊗ₖ 1
    let U := (sparseBlockEncoding 1 1
      (1 : Matrix ((Fin 1 → Bool) × (Fin 1 → Bool)) ((Fin 1 → Bool) × (Fin 1 → Bool)) ℂ)
      O_A).reindex (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm
    let z₁ : Fin 1 → Bool := fun _ ↦ false
    topLeftBlock (false, z₁) U z₁ z₁ = (1 / 2 : ℂ) ∧
      ¬ IsExactBlockEncoding (false, z₁) (2 ^ 1 : ℝ) U A ∧
      ¬ IsExactBlockEncoding (false, z₁) 1 U (((2 ^ 1 : ℝ)⁻¹ : ℂ) • A) := by
  intro A O_A U z₁
  have hentry : topLeftBlock (false, z₁) U z₁ z₁ = (1 / 2 : ℂ) := by
    simp only [topLeftBlock_apply, U, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.symm_symm, Equiv.prodAssoc_apply]
    rw [sparseBlockEncoding_entry_sum 1 1 (fun j _ ↦ j) (fun _ _ ↦ (1 / 2 : ℂ))
      (fun _ _ ↦ (Real.sqrt (1 - (1 / 2 : ℝ) ^ 2) : ℂ)) (fun _ _ ↦ Matrix.one_mulVec _)
      rotYBool_half_kronecker_one_mulVec z₁ z₁]
    simp only [↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_bool, pow_one]
    norm_num
  refine ⟨hentry, fun h2 ↦ ?_, fun h1 ↦ ?_⟩
  · have heq := h2.entry_eq z₁ z₁
    rw [← topLeftBlock_apply (false, z₁) U z₁ z₁, hentry] at heq
    simp only [A, Matrix.of_apply] at heq; norm_num at heq
  · have heq := h1.entry_eq z₁ z₁
    rw [← topLeftBlock_apply (false, z₁) U z₁ z₁, hentry] at heq
    simp only [A, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul] at heq; norm_num at heq

end SparseWitnesses

end QuantumInformation
