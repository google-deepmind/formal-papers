module

public import PaperLib.Combinatorics.HadamardMatrix.Basic
public import PaperLib.Combinatorics.Discrepancy.Basic
public import PaperLib.InformationTheory.Coding.SpherePacking

/-!
# Hadamard Bent Sequences, Self-Duality, Walsh–Sylvester Bridge, and Covering Radius

This module develops real Hadamard bent sequences, self-dual bent sequences, their bridge to bent
Boolean functions and Hadamard code covering radii, and canonical existence conjectures on top of
`PaperLib.Combinatorics.HadamardMatrix.Basic`, `PaperLib.Combinatorics.Discrepancy.Basic`,
and `PaperLib.InformationTheory.Coding.SpherePacking`:

1. **Sign vectors and Boolean bridge**: `Discrepancy.IsSignVector` dot-product/Hamming identities
   and the Hamming-isometric equivalence `Matrix.boolToSignVec` / `Matrix.boolToSignVecEquiv` via
   `CommunicationComplexity.boolSign`.
2. **Hadamard bent and self-dual bent sequences**: `Matrix.dualBentSeq`, `Matrix.IsBentSeq`,
   `Matrix.IsSelfDualBentSeq`, closures under negation, reindexing, Kronecker products, and
   transposition, and the square / $4u^2$ order conditions.
3. **Regular and Bush-type constructions**: all-ones self-dual bent sequences for regular
   Hadamard matrices of nonnegative line sum and the $2^{2u}$ block-constant self-dual family for
   Bush-type Hadamard matrices.
4. **Sylvester–Walsh bridge**: identification of `Matrix.dualBentSeq` on `Matrix.sylvesterZMod2 h`
   with `BooleanFunction.walshHadamardTransform`, equivalence with `BooleanFunction.IsBentFunction`,
   and the even-arity theorem `BooleanFunction.IsBentFunction.even`.
5. **Hadamard codes and covering radius**: `Matrix.hadamardColCode`, `Matrix.hadamardRowCode`,
   Hamming distance identities, universal covering upper bound $(|n| - s)/2$, and exact
   covering-radius characterizations.
6. **Open conjectures and concrete witnesses**: `Matrix.KharaghaniBushConjecture`,
   `Matrix.SelfDualBentConjecture`, `Matrix.selfDualBentConjecture_of_kharaghaniBushConjecture`,
   positive witnesses on `hadamardFourRegular`, `hadamardSixteenRegular`, `sylvesterZMod2 2`,
   and `sylvesterMatrix 2`, plus sharpness witnesses `hadamardFourSkew` and `hadamardFourDiagFlip`.

## Main declarations

- `Discrepancy.IsSignVector.mul`, `Discrepancy.IsSignVector.dotProduct_self_eq_card`,
  `Discrepancy.IsSignVector.dotProduct_eq_card_sub_two_mul_hammingDist`,
  `Matrix.boolToSignVec`, `Matrix.boolToSignVecEquiv`, `Matrix.hammingDist_boolToSignVec`:
  sign-vector dot-product identities and Hamming-preserving Boolean bridge.
- `Matrix.dualBentSeq`, `Matrix.IsBentSeq`, `Matrix.IsSelfDualBentSeq`,
  `Matrix.IsBentSeq.isSquare_card`, `Matrix.IsBentSeq.exists_four_mul_sq`: bent and self-dual
  bent sequences, duality, closures, and order conditions.
- `Matrix.IsRegularHadamard.isSelfDualBentSeq_const_one`,
  `Matrix.IsBushTypeHadamard.isSelfDualBentSeq_blockConst`,
  `Matrix.IsBushTypeHadamard.two_pow_le_card_selfDualBentSeq`: regular and Bush-type constructions.
- `Matrix.dualBentSeq_sylvesterZMod2_eq`, `Matrix.isBentSeq_sylvesterZMod2_iff`,
  `Matrix.isSelfDualBentSeq_sylvesterZMod2_iff`, `BooleanFunction.IsBentFunction.even`:
  Sylvester–Walsh bridge and even-arity theorem.
- `Matrix.hadamardColCode`, `Matrix.hadamardRowCode`,
  `Matrix.IsHadamard.isBentSeq_transpose_iff_hammingDistInf_hadamardColCode_eq`,
  `Matrix.IsHadamard.coveringRadius_hadamardColCode_eq_iff`,
  `Matrix.IsHadamard.isBentSeq_iff_hammingDistInf_hadamardRowCode_eq`,
  `Matrix.IsHadamard.coveringRadius_hadamardRowCode_eq_iff`: Hadamard codes and covering radius.
- `Matrix.KharaghaniBushConjecture`, `Matrix.SelfDualBentConjecture`,
  `Matrix.selfDualBentConjecture_of_kharaghaniBushConjecture`: open conjectures and implication.

## References

* Minjia Shi, Yaya Li, Wei Cheng, Dean Crnković, Denis Krotov, et al., *Self-dual Hadamard bent
  sequences*, arXiv:2203.16439 (2022) (source licensed under CC BY 4.0).
-/

public section

/-! ### 1. Sign Vector Dot-Product Helpers and Boolean Sign Bridge -/

namespace Discrepancy

section SignVectorDotProduct

variable {n : Type*} {X Y : n → ℝ}

/-- Every entry of a sign vector equals $1$ or $-1$. -/
theorem IsSignVector.eq_one_or_neg_one (hX : IsSignVector X) (i : n) : X i = 1 ∨ X i = -1 := hX i

/-- The entrywise product of two sign vectors is a sign vector. -/
theorem IsSignVector.mul (hX : IsSignVector X) (hY : IsSignVector Y) :
    IsSignVector (fun i ↦ X i * Y i) := fun i ↦ by
  rcases hX i with hx | hx <;> rcases hY i with hy | hy <;> simp [hx, hy]

/-- Euclidean self-dot product of a sign vector equals `Fintype.card n`. -/
theorem IsSignVector.dotProduct_self_eq_card [Fintype n] (hX : IsSignVector X) :
    X ⬝ᵥ X = (Fintype.card n : ℝ) := by
  have hmul : ∀ i : n, X i * X i = 1 := fun i ↦ by simpa [sq] using hX.sq_eq_one i
  simp [dotProduct, hmul]

/-- Dot product of two sign vectors in terms of Hamming distance:
$X \cdot Y = |n| - 2\, d_{\mathrm{H}}(X, Y)$. -/
theorem IsSignVector.dotProduct_eq_card_sub_two_mul_hammingDist [Fintype n]
    (hX : IsSignVector X) (hY : IsSignVector Y) :
    X ⬝ᵥ Y = (Fintype.card n : ℝ) - 2 * (hammingDist X Y : ℝ) := by
  have hterm : ∀ i : n, X i * Y i = 1 - if X i ≠ Y i then (2 : ℝ) else 0 := fun i ↦ by
    rcases hX i with hx | hx <;> rcases hY i with hy | hy <;>
      simp [hx, hy, show (-1 : ℝ) ≠ 1 by norm_num, show (1 : ℝ) ≠ -1 by norm_num] <;>
      norm_num
  rw [dotProduct]
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one]
  congr 1
  rw [hammingDist, Finset.card_filter]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs <;> norm_num

/-- Over a finite index type $n$, the subtype `Discrepancy.SignVec n` is finite. -/
theorem finite_signVec {n : Type*} [Finite n] : Finite (SignVec n) :=
  Finite.of_equiv (n → Bool) signVecEquiv

end SignVectorDotProduct

end Discrepancy

namespace Matrix

open scoped Kronecker

section SignVecBridge

/-- Every row of a real Hadamard matrix is a sign vector. -/
theorem IsHadamard.isSignVector_row {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℝ} (hH : H.IsHadamard) (i : n) : Discrepancy.IsSignVector (H.row i) :=
  fun j ↦ hH.apply_eq_one_or_neg_one_of_trivialStar i j

/-- Every column of a real Hadamard matrix is a sign vector. -/
theorem IsHadamard.isSignVector_col {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℝ} (hH : H.IsHadamard) (j : n) : Discrepancy.IsSignVector (H.col j) :=
  fun i ↦ hH.apply_eq_one_or_neg_one_of_trivialStar i j

private lemma boolSign_injective : Function.Injective CommunicationComplexity.boolSign := by
  rintro ⟨⟩ ⟨⟩ h <;> simp_all
  · norm_num at h
  · norm_num at h

/-- Converts a Boolean vector $b : n \to \mathrm{Bool}$ to the $\pm 1$ sign vector
$i \mapsto (-1)^{b_i}$ via `CommunicationComplexity.boolSign` (mapping `false ↦ 1, true ↦ -1`). -/
@[expose] def boolToSignVec {n : Type*} (b : n → Bool) : n → ℝ :=
  fun i ↦ CommunicationComplexity.boolSign (b i)

/-- Definitional unfolding of `Matrix.boolToSignVec`. -/
theorem boolToSignVec_def {n : Type*} (b : n → Bool) :
    boolToSignVec b = fun i ↦ CommunicationComplexity.boolSign (b i) := by rfl

/-- Coordinatewise evaluation of `Matrix.boolToSignVec`. -/
@[simp, grind =]
theorem boolToSignVec_apply {n : Type*} (b : n → Bool) (i : n) :
    boolToSignVec b i = CommunicationComplexity.boolSign (b i) := by rfl

/-- Every vector produced by `Matrix.boolToSignVec` is a sign vector. -/
theorem isSignVector_boolToSignVec {n : Type*} (b : n → Bool) :
    Discrepancy.IsSignVector (boolToSignVec b) :=
  fun i ↦ CommunicationComplexity.boolSign_eq_one_or_neg_one (b i)

/-- `Matrix.boolToSignVec` is injective. -/
theorem boolToSignVec_injective {n : Type*} : Function.Injective (boolToSignVec (n := n)) :=
  fun _ _ huv ↦ funext fun i ↦ boolSign_injective (congrFun huv i)

/-- Equality of `Matrix.boolToSignVec` images is equivalent to equality of Boolean vectors. -/
@[simp]
theorem boolToSignVec_inj {n : Type*} {u v : n → Bool} :
    boolToSignVec u = boolToSignVec v ↔ u = v :=
  boolToSignVec_injective.eq_iff

/-- `Matrix.boolToSignVec` preserves Hamming distance between Boolean vectors. -/
@[simp]
theorem hammingDist_boolToSignVec {n : Type*} [Fintype n] (u v : n → Bool) :
    hammingDist (boolToSignVec u) (boolToSignVec v) = hammingDist u v :=
  hammingDist_comp (fun (_ : n) ↦ CommunicationComplexity.boolSign) fun _ ↦ boolSign_injective

/-- Canonical equivalence between Boolean vectors $n \to \mathrm{Bool}$ and `Discrepancy.SignVec n`
under the `false ↦ 1, true ↦ -1` Walsh–Hadamard convention. -/
@[expose] noncomputable def boolToSignVecEquiv {n : Type*} :
    (n → Bool) ≃ Discrepancy.SignVec n where
  toFun b := ⟨boolToSignVec b, isSignVector_boolToSignVec b⟩
  invFun X i := decide (X.val i = -1)
  left_inv b := by
    ext i
    cases hb : b i <;> simp [boolToSignVec, hb]
    norm_num
  right_inv X := by
    ext i
    rcases X.property i with h | h <;> simp [boolToSignVec, h]
    norm_num

/-- Underlying real vector of `Matrix.boolToSignVecEquiv b`. -/
@[simp, grind =]
theorem coe_boolToSignVecEquiv {n : Type*} (b : n → Bool) :
    ((boolToSignVecEquiv b : Discrepancy.SignVec n) : n → ℝ) = boolToSignVec b := by rfl

/-- Coordinatewise evaluation of `Matrix.boolToSignVecEquiv.symm`. -/
@[simp, grind =]
theorem boolToSignVecEquiv_symm_apply {n : Type*} (X : Discrepancy.SignVec n) (i : n) :
    boolToSignVecEquiv.symm X i = decide (X.val i = -1) := by rfl

/-- Applying `Matrix.boolToSignVec` to `Matrix.boolToSignVecEquiv.symm X` recovers `X`. -/
@[simp, grind =]
theorem boolToSignVec_boolToSignVecEquiv_symm {n : Type*} (X : Discrepancy.SignVec n) :
    boolToSignVec (boolToSignVecEquiv.symm X) = X.val :=
  congrArg Subtype.val (boolToSignVecEquiv.apply_symm_apply X)

/-- A real vector is a `Discrepancy.IsSignVector` iff it is in the image of
`Matrix.boolToSignVec`. -/
theorem isSignVector_iff_exists_boolToSignVec {n : Type*} {X : n → ℝ} :
    Discrepancy.IsSignVector X ↔ ∃ b : n → Bool, boolToSignVec b = X :=
  ⟨fun hX ↦ ⟨boolToSignVecEquiv.symm ⟨X, hX⟩, boolToSignVec_boolToSignVecEquiv_symm ⟨X, hX⟩⟩,
    fun ⟨b, hb⟩ ↦ hb ▸ isSignVector_boolToSignVec b⟩

end SignVecBridge

/-! ### 2. Hadamard Bent Sequences and Self-Dual Bent Sequences -/

section DualBentSeq

variable {m n : Type*} [Fintype m] [Fintype n]

/-- The normalized Hadamard dual of a vector $X : n \to \mathbb{R}$ with respect to
$H \in M_{n \times n}(\mathbb{R})$, defined by $|n|^{-1/2} H X$. -/
@[expose] noncomputable def dualBentSeq (H : Matrix n n ℝ) (X : n → ℝ) : n → ℝ :=
  (Real.sqrt (Fintype.card n : ℝ))⁻¹ • (H *ᵥ X)

/-- Definitional unfolding of `Matrix.dualBentSeq`. -/
theorem dualBentSeq_def (H : Matrix n n ℝ) (X : n → ℝ) :
    dualBentSeq H X = (Real.sqrt (Fintype.card n : ℝ))⁻¹ • (H *ᵥ X) := by rfl

/-- Coordinatewise evaluation of `Matrix.dualBentSeq`. -/
@[simp, grind =]
theorem dualBentSeq_apply (H : Matrix n n ℝ) (X : n → ℝ) (i : n) :
    dualBentSeq H X i = (Real.sqrt (Fintype.card n : ℝ))⁻¹ * (H *ᵥ X) i := by rfl

/-- Over an empty index type, `Matrix.dualBentSeq` is identically zero. -/
theorem dualBentSeq_eq_zero_of_isEmpty [IsEmpty n] (H : Matrix n n ℝ) (X : n → ℝ) :
    dualBentSeq H X = 0 :=
  funext fun i ↦ isEmptyElim i

/-- Negating the matrix negates `Matrix.dualBentSeq`. -/
@[simp]
theorem dualBentSeq_neg_matrix (H : Matrix n n ℝ) (X : n → ℝ) :
    dualBentSeq (-H) X = -dualBentSeq H X := by
  ext i; simp [Matrix.neg_mulVec]

/-- Negating the vector negates `Matrix.dualBentSeq`. -/
@[simp]
theorem dualBentSeq_neg_vec (H : Matrix n n ℝ) (X : n → ℝ) :
    dualBentSeq H (-X) = -dualBentSeq H X := by
  ext i; simp [Matrix.mulVec_neg]

/-- Reindexing rows and columns commutes with `Matrix.dualBentSeq`. -/
theorem dualBentSeq_reindex (e₁ e₂ : n ≃ m) (H : Matrix n n ℝ) (X : n → ℝ) :
    dualBentSeq (Matrix.reindex e₁ e₂ H) (X ∘ e₂.symm) = (dualBentSeq H X) ∘ e₁.symm := by
  ext i
  simp only [dualBentSeq_apply, Function.comp_apply, Fintype.card_congr e₁]
  congr 1
  simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply]
  exact Equiv.sum_comp e₂.symm (fun k ↦ H (e₁.symm i) k * X k)

/-- The normalized Hadamard dual of a Kronecker product vector factors entrywise. -/
theorem dualBentSeq_kronecker (H₁ : Matrix m m ℝ) (H₂ : Matrix n n ℝ)
    (X₁ : m → ℝ) (X₂ : n → ℝ) :
    dualBentSeq (H₁ ⊗ₖ H₂) (fun p ↦ X₁ p.1 * X₂ p.2) =
      fun p ↦ dualBentSeq H₁ X₁ p.1 * dualBentSeq H₂ X₂ p.2 := by
  ext ⟨i₁, i₂⟩
  have hsqrt : Real.sqrt (Fintype.card (m × n) : ℝ) =
      Real.sqrt (Fintype.card m : ℝ) * Real.sqrt (Fintype.card n : ℝ) := by
    rw [Fintype.card_prod, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _)]
  have hmul : ((H₁ ⊗ₖ H₂) *ᵥ (fun p ↦ X₁ p.1 * X₂ p.2)) (i₁, i₂) =
      (H₁ *ᵥ X₁) i₁ * (H₂ *ᵥ X₂) i₂ := by
    calc
      ((H₁ ⊗ₖ H₂) *ᵥ (fun p ↦ X₁ p.1 * X₂ p.2)) (i₁, i₂)
          = ∑ j₁ : m, ∑ j₂ : n, (H₁ i₁ j₁ * X₁ j₁) * (H₂ i₂ j₂ * X₂ j₂) := by
            simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kronecker_apply]
            refine Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦ by ring
      _ = (H₁ *ᵥ X₁) i₁ * (H₂ *ᵥ X₂) i₂ := by rw [← Finset.sum_mul_sum]; rfl
  rw [dualBentSeq_apply, dualBentSeq_apply, dualBentSeq_apply, hsqrt, hmul, mul_inv]
  ring

end DualBentSeq

section BentSequences

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- A vector $X : n \to \mathbb{R}$ is a *bent sequence* relative to
$H \in M_{n \times n}(\mathbb{R})$ if $H$ is a real Hadamard matrix, $X$ is a $\pm 1$ sign
vector, and its normalized dual $|n|^{-1/2} H X$ is also a $\pm 1$ sign vector. -/
@[expose] def IsBentSeq (H : Matrix n n ℝ) (X : n → ℝ) : Prop :=
  H.IsHadamard ∧ Discrepancy.IsSignVector X ∧ Discrepancy.IsSignVector (dualBentSeq H X)

/-- Definitional unfolding of `Matrix.IsBentSeq`. -/
theorem isBentSeq_def (H : Matrix n n ℝ) (X : n → ℝ) :
    H.IsBentSeq X =
      (H.IsHadamard ∧ Discrepancy.IsSignVector X ∧ Discrepancy.IsSignVector (dualBentSeq H X)) :=
  by rfl

/-- Logical characterization of `Matrix.IsBentSeq`. -/
@[simp, grind =]
theorem isBentSeq_iff {H : Matrix n n ℝ} {X : n → ℝ} :
    H.IsBentSeq X ↔
      H.IsHadamard ∧ Discrepancy.IsSignVector X ∧ Discrepancy.IsSignVector (dualBentSeq H X) :=
  by rfl

namespace IsBentSeq

/-- Underlying `Matrix.IsHadamard` witness of a bent sequence. -/
theorem isHadamard {H : Matrix n n ℝ} {X : n → ℝ} (hHX : H.IsBentSeq X) : H.IsHadamard := hHX.1

/-- Underlying `Discrepancy.IsSignVector` witness of a bent sequence. -/
theorem isSignVector {H : Matrix n n ℝ} {X : n → ℝ} (hHX : H.IsBentSeq X) :
    Discrepancy.IsSignVector X := hHX.2.1

/-- The normalized Hadamard dual of a bent sequence is a `Discrepancy.IsSignVector`. -/
theorem isSignVector_dual {H : Matrix n n ℝ} {X : n → ℝ} (hHX : H.IsBentSeq X) :
    Discrepancy.IsSignVector (dualBentSeq H X) := hHX.2.2

end IsBentSeq

/-- Matrix-vector characterization of `Matrix.IsBentSeq`: $(H X)_i \in \{\pm\sqrt{|n|}\}$. -/
theorem isBentSeq_iff_mulVec {H : Matrix n n ℝ} {X : n → ℝ} :
    H.IsBentSeq X ↔
      H.IsHadamard ∧ Discrepancy.IsSignVector X ∧
        ∀ i, (H *ᵥ X) i = Real.sqrt (Fintype.card n : ℝ) ∨
          (H *ᵥ X) i = -Real.sqrt (Fintype.card n : ℝ) := by
  rw [isBentSeq_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  rcases isEmpty_or_nonempty n with hE | hN
  · simp
  · have hne : Real.sqrt (Fintype.card n : ℝ) ≠ 0 :=
      (Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)).ne'
    refine forall_congr' fun i ↦ ?_
    rw [dualBentSeq_apply]
    constructor
    · rintro (h | h) <;> [left; right] <;>
        have h' := congrArg (fun t ↦ Real.sqrt (Fintype.card n : ℝ) * t) h <;>
        simpa [mul_inv_cancel_left₀ hne] using h'
    · rintro (h | h) <;> [left; right] <;> simp [h, hne]

/-- Absolute-value characterization of `Matrix.IsBentSeq`. -/
theorem isBentSeq_iff_abs_mulVec {H : Matrix n n ℝ} {X : n → ℝ} :
    H.IsBentSeq X ↔
      H.IsHadamard ∧ Discrepancy.IsSignVector X ∧
        ∀ i, |(H *ᵥ X) i| = Real.sqrt (Fintype.card n : ℝ) := by
  rw [isBentSeq_iff_mulVec]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall_congr' fun i ↦ ?_
  exact (abs_eq (Real.sqrt_nonneg _)).symm

/-- Squared-entry characterization of `Matrix.IsBentSeq`. -/
theorem isBentSeq_iff_sq_mulVec {H : Matrix n n ℝ} {X : n → ℝ} :
    H.IsBentSeq X ↔
      H.IsHadamard ∧ Discrepancy.IsSignVector X ∧
        ∀ i, (H *ᵥ X) i ^ 2 = (Fintype.card n : ℝ) := by
  rw [isBentSeq_iff_abs_mulVec]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall_congr' fun i ↦ ?_
  exact ⟨fun h ↦ by rw [← sq_abs, h, Real.sq_sqrt (Nat.cast_nonneg _)],
    fun h ↦ by rw [← Real.sqrt_sq_eq_abs, h]⟩

/-- Negating a bent sequence preserves `Matrix.IsBentSeq`. -/
theorem IsBentSeq.neg {H : Matrix n n ℝ} {X : n → ℝ} (hHX : H.IsBentSeq X) :
    H.IsBentSeq (-X) :=
  ⟨hHX.isHadamard, hHX.isSignVector.neg,
    by simpa [dualBentSeq_neg_vec] using hHX.isSignVector_dual.neg⟩

/-- Negating the sequence preserves `Matrix.IsBentSeq`. -/
theorem isBentSeq_neg {H : Matrix n n ℝ} {X : n → ℝ} : H.IsBentSeq (-X) ↔ H.IsBentSeq X :=
  ⟨fun h ↦ by simpa using h.neg, IsBentSeq.neg⟩

/-- Negating the Hadamard matrix preserves `Matrix.IsBentSeq`. -/
theorem IsBentSeq.neg_matrix {H : Matrix n n ℝ} {X : n → ℝ} (hHX : H.IsBentSeq X) :
    (-H).IsBentSeq X :=
  ⟨hHX.isHadamard.neg, hHX.isSignVector, by simpa using hHX.isSignVector_dual.neg⟩

/-- Negating the matrix preserves `Matrix.IsBentSeq`. -/
theorem isBentSeq_neg_matrix {H : Matrix n n ℝ} {X : n → ℝ} : (-H).IsBentSeq X ↔ H.IsBentSeq X :=
  ⟨fun h ↦ by simpa using h.neg_matrix, IsBentSeq.neg_matrix⟩

/-- Reindexing a Hadamard matrix and bent sequence preserves `Matrix.IsBentSeq`. -/
theorem IsBentSeq.reindex (e₁ e₂ : n ≃ m) {H : Matrix n n ℝ} {X : n → ℝ} (hHX : H.IsBentSeq X) :
    (Matrix.reindex e₁ e₂ H).IsBentSeq (X ∘ e₂.symm) := by
  refine ⟨hHX.isHadamard.reindex e₁ e₂,
    (Discrepancy.isSignVector_comp_equiv_iff e₂.symm).mpr hHX.isSignVector, ?_⟩
  rw [dualBentSeq_reindex, Discrepancy.isSignVector_comp_equiv_iff]
  exact hHX.isSignVector_dual

/-- Reindexing invariance of `Matrix.IsBentSeq`. -/
theorem isBentSeq_reindex (e₁ e₂ : n ≃ m) {H : Matrix n n ℝ} {X : n → ℝ} :
    (Matrix.reindex e₁ e₂ H).IsBentSeq (X ∘ e₂.symm) ↔ H.IsBentSeq X := by
  refine ⟨fun h ↦ ?_, IsBentSeq.reindex e₁ e₂⟩
  have h' := h.reindex e₁.symm e₂.symm
  have heq : Matrix.reindex e₁.symm e₂.symm (Matrix.reindex e₁ e₂ H) = H := by
    ext i j; simp [Matrix.reindex_apply]
  have hX : (X ∘ e₂.symm) ∘ e₂.symm.symm = X := by ext i; simp
  rwa [heq, hX] at h'

/-- The Kronecker product of bent sequences is a bent sequence for the Kronecker product matrix. -/
theorem isBentSeq_kronecker {H₁ : Matrix m m ℝ} {H₂ : Matrix n n ℝ}
    {X₁ : m → ℝ} {X₂ : n → ℝ} (h₁ : H₁.IsBentSeq X₁) (h₂ : H₂.IsBentSeq X₂) :
    (H₁ ⊗ₖ H₂).IsBentSeq (fun p ↦ X₁ p.1 * X₂ p.2) := by
  refine ⟨h₁.isHadamard.kronecker h₂.isHadamard,
    (h₁.isSignVector.comp Prod.fst).mul (h₂.isSignVector.comp Prod.snd), ?_⟩
  rw [dualBentSeq_kronecker]
  exact (h₁.isSignVector_dual.comp Prod.fst).mul (h₂.isSignVector_dual.comp Prod.snd)

/-- Applying the normalized dual of $H^\top$ to `Matrix.dualBentSeq H X` recovers $X$ whenever
$H$ is a real Hadamard matrix on a nonempty finite index type. -/
theorem dualBentSeq_dualBentSeq [Nonempty n] {H : Matrix n n ℝ} (hH : H.IsHadamard) (X : n → ℝ) :
    dualBentSeq Hᵀ (dualBentSeq H X) = X := by
  have hpos : (0 : ℝ) < (Fintype.card n : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hmul : Hᵀ *ᵥ (H *ᵥ X) = (Fintype.card n : ℝ) • X := by
    rw [Matrix.mulVec_mulVec, hH.transpose_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  rw [dualBentSeq_def, dualBentSeq_def, Matrix.mulVec_smul, hmul, smul_smul, smul_smul,
    ← mul_inv, Real.mul_self_sqrt hpos.le, inv_mul_cancel₀ hpos.ne', one_smul]

/-- The normalized dual of a bent sequence for $H$ is a bent sequence for $H^\top$. -/
theorem dualBentSeq_isBentSeq {H : Matrix n n ℝ} {X : n → ℝ} (hHX : H.IsBentSeq X) :
    Hᵀ.IsBentSeq (dualBentSeq H X) := by
  refine ⟨hHX.isHadamard.transpose, hHX.isSignVector_dual, ?_⟩
  rcases isEmpty_or_nonempty n with hE | hN
  · intro i; exact isEmptyElim i
  · rw [dualBentSeq_dualBentSeq hHX.isHadamard X]; exact hHX.isSignVector

/-- Every coordinate of $H X$ for a Hadamard matrix $H$ and sign vector $X$ is an integer. -/
theorem IsHadamard.exists_int_mulVec_apply {H : Matrix n n ℝ} (hH : H.IsHadamard)
    {X : n → ℝ} (hX : Discrepancy.IsSignVector X) (i : n) : ∃ k : ℤ, (H *ᵥ X) i = (k : ℝ) := by
  refine ⟨∑ j : n, if H i j * X j = 1 then 1 else -1, ?_⟩
  have hterm : ∀ j : n, ((if H i j * X j = 1 then (1 : ℤ) else -1 : ℤ) : ℝ) = H i j * X j := by
    intro j
    rcases hH.apply_eq_one_or_neg_one_of_trivialStar i j with hh | hh <;>
      rcases hX j with hx | hx <;> simp [hh, hx, show (-1 : ℝ) ≠ 1 by norm_num]
  simp only [Matrix.mulVec, dotProduct, Int.cast_sum, hterm]

/-- **Necessary square-order condition for Hadamard bent sequences**: if
$H \in M_{n \times n}(\mathbb{R})$ admits a bent sequence, then $|n|$ is a perfect square. -/
theorem IsBentSeq.isSquare_card {H : Matrix n n ℝ} {X : n → ℝ} (hHX : H.IsBentSeq X) :
    IsSquare (Fintype.card n) := by
  rcases isEmpty_or_nonempty n with hE | hN
  · exact ⟨0, by simp⟩
  · obtain ⟨i₀⟩ := hN
    obtain ⟨k, hk⟩ := hHX.isHadamard.exists_int_mulVec_apply hHX.isSignVector i₀
    have hsq : (Fintype.card n : ℝ) = (k : ℝ) ^ 2 := by
      simpa [hk] using ((isBentSeq_iff_sq_mulVec.mp hHX).2.2 i₀).symm
    have hsqZ : (Fintype.card n : ℤ) = k ^ 2 :=
      Int.cast_injective (α := ℝ) (by push_cast; exact hsq)
    rw [← Int.natAbs_sq k] at hsqZ
    have hnat : Fintype.card n = k.natAbs ^ 2 := Int.ofNat.inj (by simpa using hsqZ)
    exact ⟨k.natAbs, by rw [← sq]; exact hnat⟩

/-- **Necessary $4u^2$ order condition for Hadamard bent sequences**: if
$H \in M_{n \times n}(\mathbb{R})$ of order $|n| > 2$ admits a bent sequence, then $|n| = 4u^2$
for some positive integer $u$. -/
theorem IsBentSeq.exists_four_mul_sq {H : Matrix n n ℝ} {X : n → ℝ} (hHX : H.IsBentSeq X)
    (hcard : 2 < Fintype.card n) : ∃ u : ℕ, 0 < u ∧ Fintype.card n = 4 * u ^ 2 := by
  obtain ⟨r, hr⟩ := hHX.isSquare_card
  have hr2 : Fintype.card n = r ^ 2 := by simpa [sq] using hr
  have h4 : 4 ∣ Fintype.card n :=
    PaperLib.Matrix.IsHadamard.four_dvd_card_of_real hHX.isHadamard hcard
  obtain ⟨u, rfl⟩ := Nat.Prime.dvd_of_dvd_pow Nat.prime_two
    (dvd_trans (by decide : 2 ∣ 4) (hr2 ▸ h4))
  refine ⟨u, ?_, by rw [hr2]; ring⟩
  by_contra hu0
  have hu : u = 0 := Nat.eq_zero_of_not_pos hu0
  rw [hu] at hr2
  omega

/-- A bent sequence $X$ for $H$ is *self-dual* if `Matrix.dualBentSeq H X = X`. -/
@[expose] def IsSelfDualBentSeq (H : Matrix n n ℝ) (X : n → ℝ) : Prop :=
  H.IsBentSeq X ∧ dualBentSeq H X = X

/-- Definitional unfolding of `Matrix.IsSelfDualBentSeq`. -/
theorem isSelfDualBentSeq_def (H : Matrix n n ℝ) (X : n → ℝ) :
    H.IsSelfDualBentSeq X = (H.IsBentSeq X ∧ dualBentSeq H X = X) := by rfl

/-- Logical characterization of `Matrix.IsSelfDualBentSeq`. -/
@[simp, grind =]
theorem isSelfDualBentSeq_iff {H : Matrix n n ℝ} {X : n → ℝ} :
    H.IsSelfDualBentSeq X ↔ H.IsBentSeq X ∧ dualBentSeq H X = X := by rfl

namespace IsSelfDualBentSeq

/-- Underlying `Matrix.IsBentSeq` witness of a self-dual bent sequence. -/
theorem isBentSeq {H : Matrix n n ℝ} {X : n → ℝ} (h : H.IsSelfDualBentSeq X) :
    H.IsBentSeq X := h.1

/-- Underlying `Matrix.IsHadamard` witness of a self-dual bent sequence. -/
theorem isHadamard {H : Matrix n n ℝ} {X : n → ℝ} (h : H.IsSelfDualBentSeq X) :
    H.IsHadamard := h.1.isHadamard

/-- Underlying `Discrepancy.IsSignVector` witness of a self-dual bent sequence. -/
theorem isSignVector {H : Matrix n n ℝ} {X : n → ℝ} (h : H.IsSelfDualBentSeq X) :
    Discrepancy.IsSignVector X := h.1.isSignVector

/-- Self-duality equation `Matrix.dualBentSeq H X = X`. -/
theorem dualBentSeq_eq {H : Matrix n n ℝ} {X : n → ℝ} (h : H.IsSelfDualBentSeq X) :
    dualBentSeq H X = X := h.2

end IsSelfDualBentSeq

/-- Matrix-vector characterization of `Matrix.IsSelfDualBentSeq`: $X$ is self-dual bent for $H$ if
and only if $H$ is Hadamard, $X$ is a sign vector, and $H X = \sqrt{|n|}\, X$. -/
theorem isSelfDualBentSeq_iff_mulVec {H : Matrix n n ℝ} {X : n → ℝ} :
    H.IsSelfDualBentSeq X ↔
      H.IsHadamard ∧ Discrepancy.IsSignVector X ∧
        H *ᵥ X = Real.sqrt (Fintype.card n : ℝ) • X := by
  constructor
  · intro h
    refine ⟨h.isHadamard, h.isSignVector, ?_⟩
    rcases isEmpty_or_nonempty n with hE | hN
    · ext i; exact isEmptyElim i
    · have hne : Real.sqrt (Fintype.card n : ℝ) ≠ 0 :=
        (Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)).ne'
      ext i
      have hi := congrFun h.dualBentSeq_eq i
      rw [dualBentSeq_apply] at hi
      simpa [mul_inv_cancel_left₀ hne] using
        congrArg (fun t ↦ Real.sqrt (Fintype.card n : ℝ) * t) hi
  · rintro ⟨hH, hX, hmv⟩
    have hdual : dualBentSeq H X = X := by
      rcases isEmpty_or_nonempty n with hE | hN
      · ext i; exact isEmptyElim i
      · have hne : Real.sqrt (Fintype.card n : ℝ) ≠ 0 :=
          (Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)).ne'
        ext i
        rw [dualBentSeq_apply, congrFun hmv i, Pi.smul_apply, smul_eq_mul,
          inv_mul_cancel_left₀ hne]
    exact ⟨⟨hH, hX, by rwa [hdual]⟩, hdual⟩

/-- Transposing the matrix preserves `Matrix.IsSelfDualBentSeq`. -/
theorem IsSelfDualBentSeq.transpose {H : Matrix n n ℝ} {X : n → ℝ} (h : H.IsSelfDualBentSeq X) :
    Hᵀ.IsSelfDualBentSeq X := by
  refine ⟨by have h' := dualBentSeq_isBentSeq h.isBentSeq; rwa [h.dualBentSeq_eq] at h', ?_⟩
  rcases isEmpty_or_nonempty n with hE | hN
  · ext i; exact isEmptyElim i
  · have hdd := dualBentSeq_dualBentSeq h.isHadamard X; rwa [h.dualBentSeq_eq] at hdd

/-- Transposition invariance of `Matrix.IsSelfDualBentSeq`. -/
theorem isSelfDualBentSeq_transpose {H : Matrix n n ℝ} {X : n → ℝ} :
    Hᵀ.IsSelfDualBentSeq X ↔ H.IsSelfDualBentSeq X :=
  ⟨fun h ↦ by simpa using h.transpose, IsSelfDualBentSeq.transpose⟩

/-- Negating a self-dual bent sequence preserves `Matrix.IsSelfDualBentSeq`. -/
theorem IsSelfDualBentSeq.neg {H : Matrix n n ℝ} {X : n → ℝ} (h : H.IsSelfDualBentSeq X) :
    H.IsSelfDualBentSeq (-X) :=
  ⟨h.isBentSeq.neg, by rw [dualBentSeq_neg_vec, h.dualBentSeq_eq]⟩

/-- Negating the sequence preserves `Matrix.IsSelfDualBentSeq`. -/
theorem isSelfDualBentSeq_neg {H : Matrix n n ℝ} {X : n → ℝ} :
    H.IsSelfDualBentSeq (-X) ↔ H.IsSelfDualBentSeq X :=
  ⟨fun h ↦ by simpa using h.neg, IsSelfDualBentSeq.neg⟩

/-- Simultaneous row-and-column reindexing preserves `Matrix.IsSelfDualBentSeq`. -/
theorem IsSelfDualBentSeq.reindex (e : n ≃ m) {H : Matrix n n ℝ} {X : n → ℝ}
    (h : H.IsSelfDualBentSeq X) :
    (Matrix.reindex e e H).IsSelfDualBentSeq (X ∘ e.symm) :=
  ⟨h.isBentSeq.reindex e e, by rw [dualBentSeq_reindex, h.dualBentSeq_eq]⟩

/-- Simultaneous row-and-column reindexing invariance of `Matrix.IsSelfDualBentSeq`. -/
theorem isSelfDualBentSeq_reindex (e : n ≃ m) {H : Matrix n n ℝ} {X : n → ℝ} :
    (Matrix.reindex e e H).IsSelfDualBentSeq (X ∘ e.symm) ↔ H.IsSelfDualBentSeq X := by
  refine ⟨fun h ↦ ?_, IsSelfDualBentSeq.reindex e⟩
  have h' := h.reindex e.symm
  have heq : Matrix.reindex e.symm e.symm (Matrix.reindex e e H) = H := by
    ext i j; simp [Matrix.reindex_apply]
  have hX : (X ∘ e.symm) ∘ e.symm.symm = X := by ext i; simp
  rwa [heq, hX] at h'

/-- The Kronecker product of self-dual bent sequences is self-dual bent for the Kronecker
product matrix. -/
theorem isSelfDualBentSeq_kronecker {H₁ : Matrix m m ℝ} {H₂ : Matrix n n ℝ}
    {X₁ : m → ℝ} {X₂ : n → ℝ} (h₁ : H₁.IsSelfDualBentSeq X₁)
    (h₂ : H₂.IsSelfDualBentSeq X₂) :
    (H₁ ⊗ₖ H₂).IsSelfDualBentSeq (fun p ↦ X₁ p.1 * X₂ p.2) :=
  ⟨isBentSeq_kronecker h₁.isBentSeq h₂.isBentSeq,
    by rw [dualBentSeq_kronecker, h₁.dualBentSeq_eq, h₂.dualBentSeq_eq]⟩

end BentSequences

/-! ### 3. Regular and Bush-Type Hadamard Constructions -/

section RegularAndBushConstructions

/-- For any regular Hadamard matrix of line sum $\sigma$, the all-ones vector is a bent
sequence. -/
theorem IsRegularHadamard.isBentSeq_const_one {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℝ} {σ : ℝ} (hH : H.IsRegularHadamard σ) :
    H.IsBentSeq (fun _ : n ↦ 1) := by
  rw [isBentSeq_iff_sq_mulVec]
  refine ⟨hH.isHadamard, Discrepancy.isSignVector_const_one n, fun i ↦ ?_⟩
  have hne : Nonempty n := ⟨i⟩
  rw [congrFun hH.mulVec_const_one i, Pi.smul_apply, smul_eq_mul, mul_one, hH.card_eq_sq]

/-- For a regular Hadamard matrix of nonnegative line sum $\sigma \ge 0$, the all-ones vector is
a self-dual bent sequence. -/
theorem IsRegularHadamard.isSelfDualBentSeq_const_one {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℝ} {σ : ℝ} (hH : H.IsRegularHadamard σ) (hσ : 0 ≤ σ) :
    H.IsSelfDualBentSeq (fun _ : n ↦ 1) := by
  rw [isSelfDualBentSeq_iff_mulVec]
  refine ⟨hH.isHadamard, Discrepancy.isSignVector_const_one n, ?_⟩
  rcases isEmpty_or_nonempty n with hE | hN
  · ext i; exact isEmptyElim i
  · rw [hH.mulVec_const_one, hH.card_eq_sq, Real.sqrt_sq hσ]

/-- Specialization of `Matrix.IsRegularHadamard.isSelfDualBentSeq_const_one` to line sum
$\sigma = 2u$. -/
theorem IsRegularHadamard.isSelfDualBentSeq_const_one_two_mul {n : Type*} [Fintype n]
    [DecidableEq n] {H : Matrix n n ℝ} {u : ℕ} (hH : H.IsRegularHadamard (2 * (u : ℝ))) :
    H.IsSelfDualBentSeq (fun _ : n ↦ 1) :=
  hH.isSelfDualBentSeq_const_one (by positivity)

/-- Every block-constant sign vector $(i, r) \mapsto \varepsilon(i)$ is a self-dual bent sequence
for a Bush-type Hadamard matrix of order $4u^2$. -/
theorem IsBushTypeHadamard.isSelfDualBentSeq_blockConst {u : ℕ}
    {H : Matrix (Fin (2 * u) × Fin (2 * u)) (Fin (2 * u) × Fin (2 * u)) ℝ}
    (hH : H.IsBushTypeHadamard u) (ε : Fin (2 * u) → ℝ) (hε : Discrepancy.IsSignVector ε) :
    H.IsSelfDualBentSeq (fun p ↦ ε p.1) := by
  rw [isSelfDualBentSeq_iff_mulVec]
  refine ⟨hH.isHadamard, hε.comp Prod.fst, ?_⟩
  rw [hH.mulVec_blockConst ε]
  have hcard :
      Real.sqrt (Fintype.card (Fin (2 * u) × Fin (2 * u)) : ℝ) = 2 * (u : ℝ) := by
    rw [Fintype.card_prod, Fintype.card_fin, ← sq]
    push_cast
    exact Real.sqrt_sq (by positivity)
  rw [hcard]

/-- Every Bush-type Hadamard matrix of order $4u^2$ admits at least $2^{2u}$ self-dual bent
sequences. -/
theorem IsBushTypeHadamard.two_pow_le_card_selfDualBentSeq {u : ℕ}
    {H : Matrix (Fin (2 * u) × Fin (2 * u)) (Fin (2 * u) × Fin (2 * u)) ℝ}
    (hH : H.IsBushTypeHadamard u) :
    2 ^ (2 * u) ≤ Nat.card {X : Fin (2 * u) × Fin (2 * u) → ℝ // H.IsSelfDualBentSeq X} := by
  have hfin : Finite {X : Fin (2 * u) × Fin (2 * u) → ℝ // H.IsSelfDualBentSeq X} := by
    have hfin_sv := Discrepancy.finite_signVec (n := Fin (2 * u) × Fin (2 * u))
    exact Finite.of_injective
      (fun X : {X : Fin (2 * u) × Fin (2 * u) → ℝ // H.IsSelfDualBentSeq X} ↦
        (⟨X.val, X.property.isSignVector⟩ : Discrepancy.SignVec (Fin (2 * u) × Fin (2 * u))))
      fun _ _ h ↦ Subtype.ext (congrArg (fun p : Discrepancy.SignVec _ ↦ p.val) h)
  let φ : (Fin (2 * u) → Bool) →
      {X : Fin (2 * u) × Fin (2 * u) → ℝ // H.IsSelfDualBentSeq X} :=
    fun b ↦ ⟨fun p ↦ boolToSignVec b p.1,
      hH.isSelfDualBentSeq_blockConst (boolToSignVec b) (isSignVector_boolToSignVec b)⟩
  have hinj : Function.Injective φ := fun _ _ h ↦ boolToSignVec_injective <| funext fun i ↦ by
    have hi := congrFun (congrArg Subtype.val h) (i, i)
    simpa [φ] using hi
  have hcard : Nat.card (Fin (2 * u) → Bool) = 2 ^ (2 * u) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  rw [← hcard]
  exact Nat.card_le_card_of_injective φ hinj

end RegularAndBushConstructions

/-! ### 4. Sylvester–Walsh Bridge to `BooleanFunction.IsBentFunction` -/

section SylvesterWalshBridge

/-- Under `BooleanFunction.boolVecEquivZMod2 h`, the normalized Hadamard dual of a Boolean
function under `Matrix.sylvesterZMod2 h` equals its normalized Walsh–Hadamard transform. -/
theorem dualBentSeq_sylvesterZMod2_eq (h : ℕ) (f : (Fin h → Bool) → Bool) :
    dualBentSeq (sylvesterZMod2 h)
        (boolToSignVec (f ∘ (BooleanFunction.boolVecEquivZMod2 h).symm)) =
      fun y ↦ BooleanFunction.walshHadamardTransform f
        ((BooleanFunction.boolVecEquivZMod2 h).symm y) := by
  have hcard :
      Real.sqrt (Fintype.card (Fin h → ZMod 2) : ℝ) = (2 : ℝ) ^ ((h : ℝ) / 2) := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
    push_cast
    refine Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity) |>.mpr ?_
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      show (h : ℝ) / 2 + (h : ℝ) / 2 = (h : ℝ) by ring, Real.rpow_natCast]
  ext y
  rw [dualBentSeq_apply, hcard]
  have hmv := congrFun (sylvesterZMod2_mulVec_boolSign h f) y
  rw [show (fun u ↦ CommunicationComplexity.boolSign
      (f ((BooleanFunction.boolVecEquivZMod2 h).symm u))) =
      boolToSignVec (f ∘ (BooleanFunction.boolVecEquivZMod2 h).symm) from rfl] at hmv
  rw [hmv, inv_mul_cancel_left₀ (by positivity)]

/-- A Boolean function $f : (\mathrm{Fin}\,h \to \mathrm{Bool}) \to \mathrm{Bool}$ is bent if and
only if its sign vector transported along `BooleanFunction.boolVecEquivZMod2 h` is a bent
sequence for `Matrix.sylvesterZMod2 h`. -/
theorem isBentSeq_sylvesterZMod2_iff (h : ℕ) (f : (Fin h → Bool) → Bool) :
    (sylvesterZMod2 h).IsBentSeq
        (boolToSignVec (f ∘ (BooleanFunction.boolVecEquivZMod2 h).symm)) ↔
      BooleanFunction.IsBentFunction f := by
  rw [isBentSeq_iff, BooleanFunction.isBentFunction_iff]
  simp only [isHadamard_sylvesterZMod2 h, isSignVector_boolToSignVec _, true_and,
    dualBentSeq_sylvesterZMod2_eq, Discrepancy.isSignVector_iff]
  constructor
  · intro hy ω
    have hω := hy (BooleanFunction.boolVecEquivZMod2 h ω)
    rw [Equiv.symm_apply_apply] at hω
    rcases hω with h1 | h1 <;> simp [h1]
  · intro hω y
    exact (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp
      (hω ((BooleanFunction.boolVecEquivZMod2 h).symm y))

/-- A Boolean function $f : (\mathrm{Fin}\,h \to \mathrm{Bool}) \to \mathrm{Bool}$ yields a
self-dual bent sequence for `Matrix.sylvesterZMod2 h` if and only if
$\mathcal{W}_f(\omega) = (-1)^{f(\omega)}$ for all $\omega$. -/
theorem isSelfDualBentSeq_sylvesterZMod2_iff (h : ℕ) (f : (Fin h → Bool) → Bool) :
    (sylvesterZMod2 h).IsSelfDualBentSeq
        (boolToSignVec (f ∘ (BooleanFunction.boolVecEquivZMod2 h).symm)) ↔
      ∀ ω : Fin h → Bool,
        BooleanFunction.walshHadamardTransform f ω = CommunicationComplexity.boolSign (f ω) := by
  rw [isSelfDualBentSeq_iff, isBentSeq_sylvesterZMod2_iff]
  constructor
  · rintro ⟨_, heq⟩ ω
    have hω := congrFun heq (BooleanFunction.boolVecEquivZMod2 h ω)
    rw [dualBentSeq_sylvesterZMod2_eq] at hω
    simpa [Equiv.symm_apply_apply, boolToSignVec_apply] using hω
  · intro hself
    refine ⟨fun ω ↦ by rw [hself ω, CommunicationComplexity.abs_boolSign], ?_⟩
    ext y
    rw [dualBentSeq_sylvesterZMod2_eq, boolToSignVec_apply, Function.comp_apply]
    exact hself ((BooleanFunction.boolVecEquivZMod2 h).symm y)

end SylvesterWalshBridge

end Matrix

namespace BooleanFunction

/-- **Even-arity obstruction for bent Boolean functions**: every bent Boolean function on
$\mathrm{Fin}\,h \to \mathrm{Bool}$ has even arity `Even h`. -/
theorem IsBentFunction.even {h : ℕ} {f : (Fin h → Bool) → Bool} (hf : IsBentFunction f) :
    Even h := by
  have hbent := (Matrix.isBentSeq_sylvesterZMod2_iff h f).mpr hf
  obtain ⟨r, hr⟩ := hbent.isSquare_card
  have hpow : 2 ^ h = r * r := by
    simpa [Fintype.card_fun, ZMod.card, Fintype.card_fin] using hr
  have haux : ∀ m : ℕ, (∃ r : ℕ, 2 ^ m = r * r) → Even m := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      rintro ⟨r, hr⟩
      rcases m with _ | _ | m'
      · exact ⟨0, rfl⟩
      · rcases r with _ | _ | r
        · simp at hr
        · simp at hr
        · have h2 : (r + 2) * (r + 2) = 2 := by simpa using hr.symm
          nlinarith
      · have h2dvd : 2 ∣ r * r := by
          rw [← hr, show 2 ^ (m' + 2) = 2 * (2 * 2 ^ m') by ring]
          exact dvd_mul_right 2 _
        obtain ⟨r', rfl⟩ := (Nat.Prime.dvd_mul Nat.prime_two).mp h2dvd |>.elim id id
        have hstep : 2 ^ m' = r' * r' := by
          have h4 : 4 * 2 ^ m' = 4 * (r' * r') := by
            calc
              4 * 2 ^ m' = 2 ^ (m' + 2) := by ring
              _ = (2 * r') * (2 * r') := hr
              _ = 4 * (r' * r') := by ring
          omega
        obtain ⟨k, hk⟩ := ih m' (by omega) ⟨r', hstep⟩
        exact ⟨k + 1, by omega⟩
  exact haux h ⟨r, hpow⟩

end BooleanFunction

namespace Matrix

/-! ### 5. Hadamard Codes and Covering Radius Characterization -/

section HadamardCodes

/-- The binary Hadamard column code associated to $H \in M_{n \times n}(\mathbb{R})$, consisting
of all Boolean words $c : n \to \mathrm{Bool}$ whose $\pm 1$ sign vector equals $\pm H_{\cdot j}$
for some column $j \in n$. -/
@[expose] def hadamardColCode {n : Type*} (H : Matrix n n ℝ) : Set (n → Bool) :=
  {c | ∃ (s : Bool) (j : n), boolToSignVec c = CommunicationComplexity.boolSign s • H.col j}

/-- Definitional unfolding of `Matrix.hadamardColCode`. -/
theorem hadamardColCode_def {n : Type*} (H : Matrix n n ℝ) :
    hadamardColCode H =
      {c | ∃ (s : Bool) (j : n),
        boolToSignVec c = CommunicationComplexity.boolSign s • H.col j} := by rfl

/-- Membership characterization for `Matrix.hadamardColCode`. -/
@[simp, grind =]
theorem mem_hadamardColCode {n : Type*} {H : Matrix n n ℝ} {c : n → Bool} :
    c ∈ hadamardColCode H ↔
      ∃ (s : Bool) (j : n),
        boolToSignVec c = CommunicationComplexity.boolSign s • H.col j := by rfl

/-- The binary Hadamard row code associated to $H \in M_{n \times n}(\mathbb{R})$, defined as
`Matrix.hadamardColCode Hᵀ`. -/
@[expose] def hadamardRowCode {n : Type*} (H : Matrix n n ℝ) : Set (n → Bool) :=
  hadamardColCode Hᵀ

/-- Definitional unfolding of `Matrix.hadamardRowCode`. -/
theorem hadamardRowCode_def {n : Type*} (H : Matrix n n ℝ) :
    hadamardRowCode H = hadamardColCode Hᵀ := by rfl

/-- Membership characterization for `Matrix.hadamardRowCode`. -/
@[simp, grind =]
theorem mem_hadamardRowCode {n : Type*} {H : Matrix n n ℝ} {c : n → Bool} :
    c ∈ hadamardRowCode H ↔
      ∃ (s : Bool) (i : n),
        boolToSignVec c = CommunicationComplexity.boolSign s • H.row i := by rfl

section CodeProperties

variable {n : Type*} [Fintype n] [DecidableEq n] {H : Matrix n n ℝ}

/-- For a real Hadamard matrix on a nonempty finite index type, `Matrix.hadamardColCode H` is
nonempty. -/
theorem IsHadamard.hadamardColCode_nonempty [Nonempty n] (hH : H.IsHadamard) :
    (hadamardColCode H).Nonempty := by
  obtain ⟨j⟩ := ‹Nonempty n›
  obtain ⟨c, hc⟩ := isSignVector_iff_exists_boolToSignVec.mp (hH.isSignVector_col j)
  exact ⟨c, false, j, by simp [hc]⟩

/-- For a real Hadamard matrix on a nonempty finite index type, `Matrix.hadamardRowCode H` is
nonempty. -/
theorem IsHadamard.hadamardRowCode_nonempty [Nonempty n] (hH : H.IsHadamard) :
    (hadamardRowCode H).Nonempty :=
  hH.transpose.hadamardColCode_nonempty

/-- For a real Hadamard matrix $H \in M_{n \times n}(\mathbb{R})$, the column code
`Matrix.hadamardColCode H` has exact cardinality $2 |n|$. -/
theorem IsHadamard.natCard_hadamardColCode (hH : H.IsHadamard) :
    Nat.card (hadamardColCode H) = 2 * Fintype.card n := by
  rcases isEmpty_or_nonempty n with hE | hN
  · have hemp : hadamardColCode H = ∅ := by
      ext c
      simp only [mem_hadamardColCode, Set.mem_empty_iff_false, iff_false]
      rintro ⟨_, j, _⟩; exact isEmptyElim j
    rw [hemp, Nat.card_eq_fintype_card, Fintype.card_of_isEmpty, Fintype.card_eq_zero, mul_zero]
  · have hpos : (Fintype.card n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    let ψ : Bool × n → hadamardColCode H := fun p ↦
      ⟨boolToSignVecEquiv.symm
          ⟨CommunicationComplexity.boolSign p.1 • H.col p.2, fun i ↦ by
            rcases CommunicationComplexity.boolSign_eq_one_or_neg_one p.1 with hs | hs <;>
              rcases hH.apply_eq_one_or_neg_one_of_trivialStar i p.2 with hh | hh <;>
              simp [hs, hh]⟩,
        p.1, p.2, boolToSignVec_boolToSignVecEquiv_symm _⟩
    have hbij : Function.Bijective ψ := by
      constructor
      · rintro ⟨s₁, j₁⟩ ⟨s₂, j₂⟩ heq
        have hv : CommunicationComplexity.boolSign s₁ • H.col j₁ =
            CommunicationComplexity.boolSign s₂ • H.col j₂ := by
          simpa [ψ] using congrArg (fun c : hadamardColCode H ↦ boolToSignVec c.val) heq
        have hdot : (CommunicationComplexity.boolSign s₁ • H.col j₁) ⬝ᵥ H.col j₁ =
            (CommunicationComplexity.boolSign s₂ • H.col j₂) ⬝ᵥ H.col j₁ := by rw [hv]
        have hcol_dot : ∀ a b : n, H.col a ⬝ᵥ H.col b =
            if a = b then (Fintype.card n : ℝ) else 0 := fun a b ↦ by
          simpa [Matrix.mul_apply, dotProduct, Matrix.col_apply, Matrix.smul_apply,
            Matrix.one_apply, eq_comm] using congrFun (congrFun hH.transpose_mul a) b
        simp only [smul_dotProduct, smul_eq_mul, hcol_dot, ite_true] at hdot
        by_cases hj : j₁ = j₂
        · subst hj
          simp only [ite_true] at hdot
          exact Prod.ext (boolSign_injective (mul_right_cancel₀ hpos hdot)) rfl
        · have hj' : j₂ ≠ j₁ := Ne.symm hj
          simp only [hj', ite_false, mul_zero] at hdot
          rcases mul_eq_zero.mp hdot with hsign | h0
          · rcases CommunicationComplexity.boolSign_eq_one_or_neg_one s₁ with h1 | h1 <;> linarith
          · exact False.elim (hpos h0)
      · rintro ⟨c, s, j, hc⟩
        refine ⟨(s, j), Subtype.ext (boolToSignVec_injective ?_)⟩
        simpa [ψ] using hc.symm
    have hcard := Nat.card_congr (Equiv.ofBijective ψ hbij)
    rw [← hcard, Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_bool]

/-- For a real Hadamard matrix $H \in M_{n \times n}(\mathbb{R})$, the row code
`Matrix.hadamardRowCode H` has exact cardinality $2 |n|$. -/
theorem IsHadamard.natCard_hadamardRowCode (hH : H.IsHadamard) :
    Nat.card (hadamardRowCode H) = 2 * Fintype.card n :=
  hH.transpose.natCard_hadamardColCode

/-- **Column dot-product Hamming distance identity**: for a real Hadamard matrix $H$ and a sign
vector $x$, $(H^\top x)_j = |n| - 2\, d_{\mathrm{H}}(x, H_{\cdot j})$. -/
theorem IsHadamard.transpose_mulVec_apply_eq_card_sub_two_mul_hammingDist
    (hH : H.IsHadamard) {x : n → ℝ} (hx : Discrepancy.IsSignVector x) (j : n) :
    (Hᵀ *ᵥ x) j = (Fintype.card n : ℝ) - 2 * (hammingDist x (H.col j) : ℝ) := by
  have hdot : (Hᵀ *ᵥ x) j = x ⬝ᵥ H.col j := by
    simp [Matrix.mulVec, dotProduct, Matrix.col_apply, mul_comm]
  rw [hdot, hx.dotProduct_eq_card_sub_two_mul_hammingDist (hH.isSignVector_col j)]

/-- **Row dot-product Hamming distance identity**: for a real Hadamard matrix $H$ and a sign
vector $x$, $(H x)_i = |n| - 2\, d_{\mathrm{H}}(x, H_{i \cdot})$. -/
theorem IsHadamard.mulVec_apply_eq_card_sub_two_mul_hammingDist
    (hH : H.IsHadamard) {x : n → ℝ} (hx : Discrepancy.IsSignVector x) (i : n) :
    (H *ᵥ x) i = (Fintype.card n : ℝ) - 2 * (hammingDist x (H.row i) : ℝ) := by
  simpa using hH.transpose.transpose_mulVec_apply_eq_card_sub_two_mul_hammingDist hx i

omit [DecidableEq n] in
/-- Exact Hamming distance identity between a Boolean word $X$ and a column-code word
$c$ with $\sigma(c) = \sigma(s) H_{\cdot j}$:
$\sigma(s)\,(H^\top \sigma(X))_j = |n| - 2\, d_{\mathrm{H}}(X, c)$. -/
theorem boolSign_mul_transpose_mulVec_eq {H : Matrix n n ℝ} {X c : n → Bool} {s : Bool} {j : n}
    (hc : boolToSignVec c = CommunicationComplexity.boolSign s • H.col j) :
    CommunicationComplexity.boolSign s * (Hᵀ *ᵥ boolToSignVec X) j =
      (Fintype.card n : ℝ) - 2 * (hammingDist X c : ℝ) := by
  have hdot : CommunicationComplexity.boolSign s * (Hᵀ *ᵥ boolToSignVec X) j =
      boolToSignVec X ⬝ᵥ boolToSignVec c := by
    rw [hc, dotProduct_smul, smul_eq_mul]
    congr 1
    simp [Matrix.mulVec, dotProduct, Matrix.col_apply, mul_comm]
  rw [hdot, (isSignVector_boolToSignVec X).dotProduct_eq_card_sub_two_mul_hammingDist
    (isSignVector_boolToSignVec c), hammingDist_boolToSignVec]

private lemma hadamard_parseval_sq_sum (hH : H.IsHadamard) {x : n → ℝ}
    (hx : Discrepancy.IsSignVector x) :
    ∑ j : n, ((Hᵀ *ᵥ x) j) ^ 2 = (Fintype.card n : ℝ) ^ 2 := by
  have hdot : ∑ j : n, ((Hᵀ *ᵥ x) j) ^ 2 = (Hᵀ *ᵥ x) ⬝ᵥ (Hᵀ *ᵥ x) := by
    simp [dotProduct, sq]
  rw [hdot, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose,
    Matrix.mulVec_mulVec, hH.mul_transpose, Matrix.smul_mulVec, Matrix.one_mulVec,
    smul_dotProduct, smul_eq_mul, hx.dotProduct_self_eq_card, sq]

private lemma exists_colCode_two_mul_hammingDist_eq (hH : H.IsHadamard) (X : n → Bool) (j : n) :
    ∃ c ∈ hadamardColCode H,
      2 * (hammingDist X c : ℝ) = (Fintype.card n : ℝ) - |(Hᵀ *ᵥ boolToSignVec X) j| := by
  let s : Bool := decide ((Hᵀ *ᵥ boolToSignVec X) j < 0)
  have hs_mul : CommunicationComplexity.boolSign s * (Hᵀ *ᵥ boolToSignVec X) j =
      |(Hᵀ *ᵥ boolToSignVec X) j| := by
    by_cases hneg : (Hᵀ *ᵥ boolToSignVec X) j < 0
    · simp [s, hneg, abs_of_neg hneg]
    · push Not at hneg; simp [s, not_lt.mpr hneg, abs_of_nonneg hneg]
  have hcVec : Discrepancy.IsSignVector (CommunicationComplexity.boolSign s • H.col j) :=
    fun i ↦ by
      rcases CommunicationComplexity.boolSign_eq_one_or_neg_one s with hs | hs <;>
        rcases hH.apply_eq_one_or_neg_one_of_trivialStar i j with hh | hh <;> simp [hs, hh]
  let c : n → Bool := boolToSignVecEquiv.symm ⟨_, hcVec⟩
  have hc : boolToSignVec c = CommunicationComplexity.boolSign s • H.col j :=
    boolToSignVec_boolToSignVecEquiv_symm ⟨_, hcVec⟩
  refine ⟨c, ⟨s, j, hc⟩, ?_⟩
  have hid := boolSign_mul_transpose_mulVec_eq (H := H) (X := X) hc
  rw [hs_mul] at hid
  linarith

omit [DecidableEq n] in
private lemma two_mul_hammingDist_ge_of_mem_hadamardColCode (X : n → Bool) {c : n → Bool}
    (hc : c ∈ hadamardColCode H) :
    ∃ j : n, (Fintype.card n : ℝ) - |(Hᵀ *ᵥ boolToSignVec X) j| ≤ 2 * (hammingDist X c : ℝ) := by
  obtain ⟨s, j, hcj⟩ := hc
  refine ⟨j, ?_⟩
  have hid := boolSign_mul_transpose_mulVec_eq (H := H) (X := X) hcj
  have hle : CommunicationComplexity.boolSign s * (Hᵀ *ᵥ boolToSignVec X) j ≤
      |(Hᵀ *ᵥ boolToSignVec X) j| := by
    rcases CommunicationComplexity.boolSign_eq_one_or_neg_one s with hs | hs
    · rw [hs, one_mul]; exact le_abs_self _
    · rw [hs, neg_one_mul]; exact neg_le_abs _
  linarith

private lemma two_mul_half_sub_sq {s : ℕ} : 2 * ((s ^ 2 - s) / 2) = s ^ 2 - s := by
  have heq : s ^ 2 - s = s * (s - 1) := by
    cases s with
    | zero => rfl
    | succ k => have : (k + 1) ^ 2 - (k + 1) = (k + 1) * k := by ring_nf; omega
                simpa using this
  rw [heq]
  exact Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_pred_self s))

/-- Universal Hamming distance upper bound to the Hadamard column code when $|n| = s^2 > 0$:
every binary word $X$ satisfies $d_{\mathrm{H}}(X, C_{\mathrm{col}}(H)) \le (|n| - s)/2$. -/
theorem IsHadamard.hammingDistInf_hadamardColCode_le (hH : H.IsHadamard) {s : ℕ}
    (hs : Fintype.card n = s ^ 2) (hs_pos : 0 < s) (X : n → Bool) :
    TauCeti.hammingDistInf X (hadamardColCode H) ≤ (Fintype.card n - s) / 2 := by
  have hne : Nonempty n := Fintype.card_pos_iff.mp (by rw [hs]; positivity)
  have hsum : ∑ j : n, ((Hᵀ *ᵥ boolToSignVec X) j) ^ 2 = ∑ _j : n, (s : ℝ) ^ 2 := by
    rw [hadamard_parseval_sq_sum hH (isSignVector_boolToSignVec X), Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, hs, Nat.cast_pow, sq]
  have hex : ∃ j : n, (s : ℝ) ^ 2 ≤ ((Hᵀ *ᵥ boolToSignVec X) j) ^ 2 := by
    by_contra! hlt
    have hlt_sum := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ ↦ hlt j
    linarith
  obtain ⟨j, hj⟩ := hex
  have habs : (s : ℝ) ≤ |(Hᵀ *ᵥ boolToSignVec X) j| := by
    have hsq_abs : (s : ℝ) ^ 2 ≤ |(Hᵀ *ᵥ boolToSignVec X) j| ^ 2 := by simpa [sq_abs] using hj
    nlinarith [abs_nonneg ((Hᵀ *ᵥ boolToSignVec X) j), (Nat.cast_nonneg s : (0 : ℝ) ≤ s)]
  obtain ⟨c, hc, hdist⟩ := exists_colCode_two_mul_hammingDist_eq hH X j
  have hs_le : s ≤ Fintype.card n := by rw [hs]; nlinarith
  have h2nat : 2 * hammingDist X c ≤ Fintype.card n - s := by
    exact_mod_cast show (2 * hammingDist X c : ℝ) ≤ ((Fintype.card n - s : ℕ) : ℝ) by
      rw [Nat.cast_sub hs_le]; linarith
  have h2 : 2 * ((Fintype.card n - s) / 2) = Fintype.card n - s := by
    rw [hs]; exact two_mul_half_sub_sq
  exact (TauCeti.hammingDistInf_le hc).trans (by omega)

/-- Universal covering radius upper bound for the Hadamard column code when $|n| = s^2 > 0$:
$\rho(C_{\mathrm{col}}(H)) \le (|n| - s)/2$. -/
theorem IsHadamard.coveringRadius_hadamardColCode_le (hH : H.IsHadamard) {s : ℕ}
    (hs : Fintype.card n = s ^ 2) (hs_pos : 0 < s) :
    TauCeti.coveringRadius (hadamardColCode H) ≤ (Fintype.card n - s) / 2 := by
  have hne : Nonempty n := Fintype.card_pos_iff.mp (by rw [hs]; positivity)
  rw [TauCeti.coveringRadius_le_iff hH.hadamardColCode_nonempty]
  intro X
  obtain ⟨c, hc, hdist⟩ :=
    TauCeti.exists_mem_hammingDist_eq_hammingDistInf X hH.hadamardColCode_nonempty
  refine ⟨c, hc, TauCeti.mem_hammingBall.mpr ?_⟩
  rw [hammingDist_comm, hdist]
  exact hH.hammingDistInf_hadamardColCode_le hs hs_pos X

/-- **Bent-sequence / covering-distance duality for column codes**: when $|n| = s^2 > 0$,
$\sigma(X)$ is a bent sequence for $H^\top$ if and only if $X$ attains the maximum possible
Hamming distance $(|n| - s)/2$ from `Matrix.hadamardColCode H`. -/
theorem IsHadamard.isBentSeq_transpose_iff_hammingDistInf_hadamardColCode_eq
    (hH : H.IsHadamard) {s : ℕ} (hs : Fintype.card n = s ^ 2) (hs_pos : 0 < s) (X : n → Bool) :
    Hᵀ.IsBentSeq (boolToSignVec X) ↔
      TauCeti.hammingDistInf X (hadamardColCode H) = (Fintype.card n - s) / 2 := by
  have hne : Nonempty n := Fintype.card_pos_iff.mp (by rw [hs]; positivity)
  have hC : (hadamardColCode H).Nonempty := hH.hadamardColCode_nonempty
  have hs_le : s ≤ Fintype.card n := by rw [hs]; nlinarith
  have h2 : 2 * ((Fintype.card n - s) / 2) = Fintype.card n - s := by
    rw [hs]; exact two_mul_half_sub_sq
  have hsqrt : Real.sqrt (Fintype.card n : ℝ) = (s : ℝ) := by
    rw [hs]; push_cast; exact Real.sqrt_sq (Nat.cast_nonneg s)
  constructor
  · intro hbent
    refine le_antisymm (hH.hammingDistInf_hadamardColCode_le hs hs_pos X) ?_
    obtain ⟨c, hc, hdist⟩ := TauCeti.exists_mem_hammingDist_eq_hammingDistInf X hC
    rw [← hdist]
    obtain ⟨j, hge⟩ := two_mul_hammingDist_ge_of_mem_hadamardColCode X hc
    have habs : |(Hᵀ *ᵥ boolToSignVec X) j| = (s : ℝ) := by
      simpa [hsqrt] using (isBentSeq_iff_abs_mulVec.mp hbent).2.2 j
    have h2nat : Fintype.card n - s ≤ 2 * hammingDist X c := by
      exact_mod_cast show ((Fintype.card n - s : ℕ) : ℝ) ≤ (2 * hammingDist X c : ℝ) by
        rw [Nat.cast_sub hs_le]; linarith
    omega
  · intro heq
    have hle_all : ∀ j : n, ((Hᵀ *ᵥ boolToSignVec X) j) ^ 2 ≤ (s : ℝ) ^ 2 := fun j ↦ by
      obtain ⟨c, hc, hdist⟩ := exists_colCode_two_mul_hammingDist_eq hH X j
      have hinf_le : (Fintype.card n - s) / 2 ≤ hammingDist X c := by
        rw [← heq]; exact TauCeti.hammingDistInf_le hc
      have hreal : ((Fintype.card n - s : ℕ) : ℝ) ≤ (2 * hammingDist X c : ℝ) := by
        exact_mod_cast (by omega : Fintype.card n - s ≤ 2 * hammingDist X c)
      rw [Nat.cast_sub hs_le] at hreal
      have habs : |(Hᵀ *ᵥ boolToSignVec X) j| ≤ (s : ℝ) := by linarith
      rw [← sq_abs ((Hᵀ *ᵥ boolToSignVec X) j)]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    have hsum : ∑ j : n, ((Hᵀ *ᵥ boolToSignVec X) j) ^ 2 = ∑ _j : n, (s : ℝ) ^ 2 := by
      rw [hadamard_parseval_sq_sum hH (isSignVector_boolToSignVec X), Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, hs, Nat.cast_pow, sq]
    have heq_sq := (Finset.sum_eq_sum_iff_of_le fun j _ ↦ hle_all j).mp hsum
    rw [isBentSeq_iff_sq_mulVec]
    refine ⟨hH.transpose, isSignVector_boolToSignVec X, fun j ↦ ?_⟩
    rw [hs, Nat.cast_pow]
    exact heq_sq j (Finset.mem_univ j)

/-- **Covering radius equals $(|n| - s)/2$ iff $H^\top$ admits a bent sequence**: when
$|n| = s^2 > 0$, $\rho(C_{\mathrm{col}}(H)) = (|n| - s)/2$ if and only if $H^\top$ admits a bent
sequence. -/
theorem IsHadamard.coveringRadius_hadamardColCode_eq_iff (hH : H.IsHadamard) {s : ℕ}
    (hs : Fintype.card n = s ^ 2) (hs_pos : 0 < s) :
    TauCeti.coveringRadius (hadamardColCode H) = (Fintype.card n - s) / 2 ↔
      ∃ X : n → ℝ, Hᵀ.IsBentSeq X := by
  have hne : Nonempty n := Fintype.card_pos_iff.mp (by rw [hs]; positivity)
  have hC : (hadamardColCode H).Nonempty := hH.hadamardColCode_nonempty
  constructor
  · intro hrad
    set r : ℕ := (Fintype.card n - s) / 2
    have hex : ∃ X : n → Bool, TauCeti.hammingDistInf X (hadamardColCode H) = r := by
      rcases Nat.eq_zero_or_pos r with hr0 | hrpos
      · refine ⟨fun _ ↦ false, ?_⟩
        have hle := hH.hammingDistInf_hadamardColCode_le hs hs_pos (fun _ ↦ false)
        omega
      · by_contra! hlt
        have hle_pred : ∀ X : n → Bool, TauCeti.hammingDistInf X (hadamardColCode H) ≤ r - 1 :=
          fun X ↦ Nat.le_pred_of_lt (lt_of_le_of_ne
            (hH.hammingDistInf_hadamardColCode_le hs hs_pos X) (hlt X))
        have hcov : TauCeti.coveringRadius (hadamardColCode H) ≤ r - 1 := by
          rw [TauCeti.coveringRadius_le_iff hC]
          intro X
          obtain ⟨c, hc, hdist⟩ := TauCeti.exists_mem_hammingDist_eq_hammingDistInf X hC
          exact ⟨c, hc, TauCeti.mem_hammingBall.mpr
            (by rw [hammingDist_comm, hdist]; exact hle_pred X)⟩
        omega
    obtain ⟨X, hX⟩ := hex
    exact ⟨boolToSignVec X,
      (hH.isBentSeq_transpose_iff_hammingDistInf_hadamardColCode_eq hs hs_pos X).mpr hX⟩
  · rintro ⟨X, hX⟩
    obtain ⟨b, rfl⟩ := isSignVector_iff_exists_boolToSignVec.mp hX.isSignVector
    have hb := (hH.isBentSeq_transpose_iff_hammingDistInf_hadamardColCode_eq hs hs_pos b).mp hX
    refine le_antisymm (hH.coveringRadius_hadamardColCode_le hs hs_pos) ?_
    rw [← hb]
    exact TauCeti.hammingDistInf_le_coveringRadius hC b

/-- Universal Hamming distance upper bound to the Hadamard row code when $|n| = s^2 > 0$. -/
theorem IsHadamard.hammingDistInf_hadamardRowCode_le (hH : H.IsHadamard) {s : ℕ}
    (hs : Fintype.card n = s ^ 2) (hs_pos : 0 < s) (X : n → Bool) :
    TauCeti.hammingDistInf X (hadamardRowCode H) ≤ (Fintype.card n - s) / 2 :=
  hH.transpose.hammingDistInf_hadamardColCode_le hs hs_pos X

/-- Universal covering radius upper bound for the Hadamard row code when $|n| = s^2 > 0$. -/
theorem IsHadamard.coveringRadius_hadamardRowCode_le (hH : H.IsHadamard) {s : ℕ}
    (hs : Fintype.card n = s ^ 2) (hs_pos : 0 < s) :
    TauCeti.coveringRadius (hadamardRowCode H) ≤ (Fintype.card n - s) / 2 :=
  hH.transpose.coveringRadius_hadamardColCode_le hs hs_pos

/-- **Bent-sequence / covering-distance duality for row codes**: when $|n| = s^2 > 0$,
$\sigma(X)$ is a bent sequence for $H$ if and only if $X$ attains Hamming distance $(|n| - s)/2$
from `Matrix.hadamardRowCode H`. -/
theorem IsHadamard.isBentSeq_iff_hammingDistInf_hadamardRowCode_eq (hH : H.IsHadamard) {s : ℕ}
    (hs : Fintype.card n = s ^ 2) (hs_pos : 0 < s) (X : n → Bool) :
    H.IsBentSeq (boolToSignVec X) ↔
      TauCeti.hammingDistInf X (hadamardRowCode H) = (Fintype.card n - s) / 2 := by
  simpa [hadamardRowCode_def] using
    hH.transpose.isBentSeq_transpose_iff_hammingDistInf_hadamardColCode_eq hs hs_pos X

/-- **Covering radius equals $(|n| - s)/2$ iff $H$ admits a bent sequence**: when $|n| = s^2 > 0$,
$\rho(C_{\mathrm{row}}(H)) = (|n| - s)/2$ if and only if $H$ admits a bent sequence. -/
theorem IsHadamard.coveringRadius_hadamardRowCode_eq_iff (hH : H.IsHadamard) {s : ℕ}
    (hs : Fintype.card n = s ^ 2) (hs_pos : 0 < s) :
    TauCeti.coveringRadius (hadamardRowCode H) = (Fintype.card n - s) / 2 ↔
      ∃ X : n → ℝ, H.IsBentSeq X := by
  simpa [hadamardRowCode_def] using
    hH.transpose.coveringRadius_hadamardColCode_eq_iff hs hs_pos

end CodeProperties

end HadamardCodes

/-! ### 6. Open Conjectures -/

section OpenConjectures

/-- **Kharaghani's Bush-Type Hadamard Conjecture** (Kharaghani, 2000): for every positive integer
$u \in \mathbb{N}$, there exists a Bush-type Hadamard matrix of order $4u^2$. -/
def KharaghaniBushConjecture : Prop :=
  ∀ u : ℕ, 0 < u →
    ∃ H : Matrix (Fin (2 * u) × Fin (2 * u)) (Fin (2 * u) × Fin (2 * u)) ℝ,
      H.IsBushTypeHadamard u

/-- Definitional unfolding of `Matrix.KharaghaniBushConjecture`. -/
lemma kharaghaniBushConjecture_def :
    KharaghaniBushConjecture =
      ∀ u : ℕ, 0 < u →
        ∃ H : Matrix (Fin (2 * u) × Fin (2 * u)) (Fin (2 * u) × Fin (2 * u)) ℝ,
          H.IsBushTypeHadamard u := by rfl

/-- Logical characterization of `Matrix.KharaghaniBushConjecture`. -/
@[simp, grind =]
lemma kharaghaniBushConjecture_iff :
    KharaghaniBushConjecture ↔
      ∀ u : ℕ, 0 < u →
        ∃ H : Matrix (Fin (2 * u) × Fin (2 * u)) (Fin (2 * u) × Fin (2 * u)) ℝ,
          H.IsBushTypeHadamard u := by rfl

/-- **Self-Dual Bent Sequence Existence Conjecture**: for every positive integer $u \in \mathbb{N}$,
there exist a real Hadamard matrix $H$ of order $4u^2$ and a self-dual bent sequence $X$ for $H$. -/
def SelfDualBentConjecture : Prop :=
  ∀ u : ℕ, 0 < u →
    ∃ (H : Matrix (Fin (4 * u ^ 2)) (Fin (4 * u ^ 2)) ℝ) (X : Fin (4 * u ^ 2) → ℝ),
      H.IsSelfDualBentSeq X

/-- Definitional unfolding of `Matrix.SelfDualBentConjecture`. -/
lemma selfDualBentConjecture_def :
    SelfDualBentConjecture =
      ∀ u : ℕ, 0 < u →
        ∃ (H : Matrix (Fin (4 * u ^ 2)) (Fin (4 * u ^ 2)) ℝ) (X : Fin (4 * u ^ 2) → ℝ),
          H.IsSelfDualBentSeq X := by rfl

/-- Logical characterization of `Matrix.SelfDualBentConjecture`. -/
@[simp, grind =]
lemma selfDualBentConjecture_iff :
    SelfDualBentConjecture ↔
      ∀ u : ℕ, 0 < u →
        ∃ (H : Matrix (Fin (4 * u ^ 2)) (Fin (4 * u ^ 2)) ℝ) (X : Fin (4 * u ^ 2) → ℝ),
          H.IsSelfDualBentSeq X := by rfl

/-- Kharaghani's Bush-type Hadamard conjecture implies the self-dual bent sequence existence
conjecture. -/
theorem selfDualBentConjecture_of_kharaghaniBushConjecture :
    KharaghaniBushConjecture → SelfDualBentConjecture := by
  intro hKB u hu
  obtain ⟨H, hH⟩ := hKB u hu
  have hsd := hH.isSelfDualBentSeq_blockConst (fun _ ↦ 1) (Discrepancy.isSignVector_const_one _)
  let e : Fin (2 * u) × Fin (2 * u) ≃ Fin (4 * u ^ 2) :=
    (@finProdFinEquiv (2 * u) (2 * u)).trans (finCongr (by ring : 2 * u * (2 * u) = 4 * u ^ 2))
  exact ⟨Matrix.reindex e e H, (fun _ ↦ 1) ∘ e.symm, hsd.reindex e⟩

end OpenConjectures

/-! ### 7. Concrete Positive and Sharpness Witnesses -/

section Witnesses

private lemma sqrt_four_eq_two : Real.sqrt (4 : ℝ) = 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- The all-ones vector is a self-dual bent sequence for `Matrix.hadamardFourRegular`. -/
theorem isSelfDualBentSeq_hadamardFourRegular_const_one :
    hadamardFourRegular.IsSelfDualBentSeq (fun _ : Fin 4 ↦ 1) :=
  isRegularHadamard_hadamardFourRegular.isSelfDualBentSeq_const_one (by norm_num)

/-- The all-minus-ones vector is a self-dual bent sequence for `Matrix.hadamardFourRegular`. -/
theorem isSelfDualBentSeq_hadamardFourRegular_const_neg_one :
    hadamardFourRegular.IsSelfDualBentSeq (fun _ : Fin 4 ↦ -1) := by
  have heq : (fun _ : Fin 4 ↦ (-1 : ℝ)) = -(fun _ : Fin 4 ↦ (1 : ℝ)) := rfl
  rw [heq, isSelfDualBentSeq_neg]
  exact isSelfDualBentSeq_hadamardFourRegular_const_one

/-- Every block-constant sign vector $(i, r) \mapsto \varepsilon(i)$ is self-dual bent for the
Bush-type reindexing of `Matrix.hadamardFourRegular` (yielding $2^2 = 4$ self-dual bent
sequences, including $(1, 1, -1, -1)$). -/
theorem isSelfDualBentSeq_hadamardFourRegular_bush_blockConst (ε : Fin 2 → ℝ)
    (hε : Discrepancy.IsSignVector ε) :
    (Matrix.reindex
        ((@finProdFinEquiv (2 * 1) (2 * 1)).symm : Fin 4 ≃ Fin (2 * 1) × Fin (2 * 1))
        ((@finProdFinEquiv (2 * 1) (2 * 1)).symm.trans
          (Equiv.prodCongr (Equiv.swap (0 : Fin (2 * 1)) 1) (Equiv.refl (Fin (2 * 1)))))
        hadamardFourRegular).IsSelfDualBentSeq (fun p ↦ ε p.1) :=
  isBushTypeHadamard_hadamardFourRegular.isSelfDualBentSeq_blockConst ε hε

/-- The balanced vector $(1, 1, -1, -1)$ is a bent sequence for `Matrix.hadamardFourRegular`. -/
theorem isBentSeq_hadamardFourRegular_two_two :
    hadamardFourRegular.IsBentSeq (fun i : Fin 4 ↦ if (i : ℕ) < 2 then 1 else -1) := by
  rw [isBentSeq_iff_mulVec]
  refine ⟨isHadamard_hadamardFourRegular, fun i ↦ by fin_cases i <;> simp, fun i ↦ ?_⟩
  rw [Fintype.card_fin]
  norm_num [sqrt_four_eq_two]
  fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_four]

/-- The balanced vector $(1, 1, -1, -1)$ is bent for `Matrix.hadamardFourRegular` but not
self-dual (`Matrix.dualBentSeq` negates it). -/
theorem not_isSelfDualBentSeq_hadamardFourRegular_two_two :
    ¬ hadamardFourRegular.IsSelfDualBentSeq (fun i : Fin 4 ↦ if (i : ℕ) < 2 then 1 else -1) := by
  intro h
  have h0 := congrFun (isSelfDualBentSeq_iff_mulVec.mp h).2.2 0
  rw [Fintype.card_fin] at h0
  norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_four, sqrt_four_eq_two] at h0

/-- The vector $(-1, 1, 1, 1)$ is not a bent sequence for `Matrix.hadamardFourRegular`. -/
theorem not_isBentSeq_hadamardFourRegular_single_neg :
    ¬ hadamardFourRegular.IsBentSeq (fun i : Fin 4 ↦ if i = 0 then -1 else 1) := by
  intro h
  have h0 := (isBentSeq_iff_sq_mulVec.mp h).2.2 0
  norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_four] at h0

/-- The all-ones vector is a self-dual bent sequence for `Matrix.hadamardSixteenRegular`. -/
theorem isSelfDualBentSeq_hadamardSixteenRegular_const_one :
    hadamardSixteenRegular.IsSelfDualBentSeq (fun _ : Fin 16 ↦ 1) :=
  isRegularHadamard_hadamardSixteenRegular.isSelfDualBentSeq_const_one (by norm_num)

/-- The $2$-variable conjunction `BooleanFunction.andTwoBent` induces a self-dual bent sequence
for `Matrix.sylvesterZMod2 2`. -/
theorem isSelfDualBentSeq_sylvesterZMod2_two_andTwoBent :
    (sylvesterZMod2 2).IsSelfDualBentSeq
      (boolToSignVec (BooleanFunction.andTwoBent ∘ (BooleanFunction.boolVecEquivZMod2 2).symm)) :=
  (isSelfDualBentSeq_sylvesterZMod2_iff 2 BooleanFunction.andTwoBent).mpr
    BooleanFunction.walshHadamardTransform_andTwoBent

/-- The vector $(1, 1, 1, -1)$ is a self-dual bent sequence for `Matrix.sylvesterMatrix 2`. -/
theorem isSelfDualBentSeq_sylvesterMatrix_two :
    (Matrix.sylvesterMatrix 2).IsSelfDualBentSeq (fun i : Fin 4 ↦ if i = 3 then -1 else 1) := by
  have h0 := isSelfDualBentSeq_sylvesterZMod2_two_andTwoBent.reindex (zmodTwoFunEquivFin 2)
  rw [sylvesterZMod2_reindex_eq_sylvesterMatrix 2] at h0
  have hz : ∀ x : Fin 2 → ZMod 2,
      zmodTwoFunEquivFin 2 x = 3 ↔ x 0 = 1 ∧ x 1 = 1 := by decide
  have hvec :
      boolToSignVec (BooleanFunction.andTwoBent ∘ (BooleanFunction.boolVecEquivZMod2 2).symm) ∘
          (zmodTwoFunEquivFin 2).symm =
        fun i : Fin 4 ↦ if i = 3 then -1 else 1 := by
    ext i
    obtain ⟨x, rfl⟩ := (zmodTwoFunEquivFin 2).surjective i
    rw [Function.comp_apply, Equiv.symm_apply_apply, boolToSignVec_apply,
      Function.comp_apply, BooleanFunction.andTwoBent_def,
      BooleanFunction.boolVecEquivZMod2_symm_apply, BooleanFunction.boolVecEquivZMod2_symm_apply,
      CommunicationComplexity.boolSign_def]
    by_cases h3 : zmodTwoFunEquivFin 2 x = 3
    · have ⟨hx0, hx1⟩ := (hz x).mp h3
      simp [h3, hx0, hx1]
    · have hnot : ¬ (x 0 = 1 ∧ x 1 = 1) := fun h ↦ h3 ((hz x).mpr h)
      have hb : ((x 0 == 1) && (x 1 == 1)) = false := by
        rw [Bool.and_eq_false_iff]; simpa [beq_iff_eq] using not_and_or.mp hnot
      simp [h3, hb]
  rwa [hvec] at h0

/-- A $4 \times 4$ skew-type real Hadamard matrix with $+1$ on the diagonal and $H_{ij} = -H_{ji}$
for $i \ne j$. -/
@[expose] def hadamardFourSkew : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    if i = j then 1
    else if i = 0 then 1
    else if j = 0 then -1
    else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 1) then -1
    else 1

/-- Definitional unfolding of `Matrix.hadamardFourSkew`. -/
theorem hadamardFourSkew_def :
    hadamardFourSkew =
      Matrix.of fun (i j : Fin 4) ↦
        if i = j then 1
        else if i = 0 then 1
        else if j = 0 then -1
        else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 1) then -1
        else 1 := by rfl

/-- Entrywise evaluation of `Matrix.hadamardFourSkew`. -/
@[simp, grind =]
theorem hadamardFourSkew_apply (i j : Fin 4) :
    hadamardFourSkew i j =
      if i = j then 1
      else if i = 0 then 1
      else if j = 0 then -1
      else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 1) then -1
      else 1 := by rfl

/-- `Matrix.hadamardFourSkew` is a real Hadamard matrix. -/
theorem isHadamard_hadamardFourSkew : hadamardFourSkew.IsHadamard := by
  refine ⟨fun i j ↦ ?_, ?_, ?_⟩
  · rw [Unitary.mem_iff_eq_one_or_eq_neg_one]
    fin_cases i <;> fin_cases j <;> simp
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_four]
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_four]

/-- `Matrix.hadamardFourSkew` admits $(1, 1, 1, -1)$ as a bent sequence. -/
theorem isBentSeq_hadamardFourSkew :
    hadamardFourSkew.IsBentSeq (fun i : Fin 4 ↦ if i = 3 then -1 else 1) := by
  rw [isBentSeq_iff_mulVec]
  refine ⟨isHadamard_hadamardFourSkew, fun i ↦ by fin_cases i <;> simp, fun i ↦ ?_⟩
  rw [Fintype.card_fin]
  norm_num [sqrt_four_eq_two]
  fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_four]

/-- **Negative sharpness witness**: `Matrix.hadamardFourSkew` admits no self-dual bent sequences at
all (showing `Matrix.IsBentSeq` does not imply `Matrix.IsSelfDualBentSeq`). -/
theorem not_isSelfDualBentSeq_hadamardFourSkew (X : Fin 4 → ℝ) :
    ¬ hadamardFourSkew.IsSelfDualBentSeq X := by
  intro h
  have h4 : X ⬝ᵥ (hadamardFourSkew *ᵥ X) = 4 := by
    have hsum :
        X ⬝ᵥ (hadamardFourSkew *ᵥ X) = X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2 + X 3 ^ 2 := by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_four]
      ring
    rw [hsum, h.isSignVector.sq_eq_one 0, h.isSignVector.sq_eq_one 1,
      h.isSignVector.sq_eq_one 2, h.isSignVector.sq_eq_one 3]
    norm_num
  have hmv := (isSelfDualBentSeq_iff_mulVec.mp h).2.2
  have h8 : X ⬝ᵥ (hadamardFourSkew *ᵥ X) = 8 := by
    rw [hmv, dotProduct_smul, smul_eq_mul, h.isSignVector.dotProduct_self_eq_card,
      Fintype.card_fin]
    norm_num [sqrt_four_eq_two]
  linarith

/-- Row-sign-flipped $4 \times 4$ regular Hadamard matrix $\mathrm{diag}(-1, 1, 1, 1) H_4$, whose
zeroth column is all-ones. -/
@[expose] def hadamardFourDiagFlip : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal (fun i : Fin 4 ↦ if i = 0 then (-1 : ℝ) else 1) * hadamardFourRegular

/-- Definitional unfolding of `Matrix.hadamardFourDiagFlip`. -/
theorem hadamardFourDiagFlip_def :
    hadamardFourDiagFlip =
      Matrix.diagonal (fun i : Fin 4 ↦ if i = 0 then (-1 : ℝ) else 1) *
        hadamardFourRegular := by rfl

/-- Entrywise evaluation of `Matrix.hadamardFourDiagFlip`. -/
@[simp, grind =]
theorem hadamardFourDiagFlip_apply (i j : Fin 4) :
    hadamardFourDiagFlip i j = (if i = 0 then (-1 : ℝ) else 1) * hadamardFourRegular i j := by
  rw [hadamardFourDiagFlip_def, Matrix.diagonal_mul]

/-- `Matrix.hadamardFourDiagFlip` is a real Hadamard matrix. -/
theorem isHadamard_hadamardFourDiagFlip : hadamardFourDiagFlip.IsHadamard := by
  refine ⟨fun i j ↦ ?_, ?_, ?_⟩
  · rw [Unitary.mem_iff_eq_one_or_eq_neg_one]
    fin_cases i <;> fin_cases j <;> norm_num
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_four]
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_four]

/-- The all-ones vector is bent for `Matrix.hadamardFourDiagFlip`. -/
theorem isBentSeq_hadamardFourDiagFlip_const_one :
    hadamardFourDiagFlip.IsBentSeq (fun _ : Fin 4 ↦ 1) := by
  rw [isBentSeq_iff_mulVec]
  refine ⟨isHadamard_hadamardFourDiagFlip, Discrepancy.isSignVector_const_one _, fun i ↦ ?_⟩
  rw [Fintype.card_fin]
  norm_num [sqrt_four_eq_two]
  fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_four]

/-- The all-ones vector is NOT bent for `hadamardFourDiagFlipᵀ`, separating row and column bent
sequences. -/
theorem not_isBentSeq_hadamardFourDiagFlip_transpose_const_one :
    ¬ hadamardFourDiagFlipᵀ.IsBentSeq (fun _ : Fin 4 ↦ 1) := by
  intro h
  have h0 := (isBentSeq_iff_sq_mulVec.mp h).2.2 0
  norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_four] at h0

/-- The all-false word lies in `hadamardColCode hadamardFourDiagFlip` and therefore has distance $0$
to the column code, while having distance $1$ to the row code. -/
theorem hammingDistInf_const_false_hadamardColCode_hadamardFourDiagFlip :
    TauCeti.hammingDistInf (fun _ : Fin 4 ↦ false) (hadamardColCode hadamardFourDiagFlip) = 0 := by
  refine TauCeti.hammingDistInf_eq_zero_of_mem ⟨false, 0, ?_⟩
  ext i
  fin_cases i <;> simp

/-- The all-false word attains the covering distance $1$ to `hadamardRowCode hadamardFourDiagFlip`,
witnessing the column-versus-row distinction. -/
theorem hammingDistInf_const_false_hadamardRowCode_hadamardFourDiagFlip :
    TauCeti.hammingDistInf (fun _ : Fin 4 ↦ false) (hadamardRowCode hadamardFourDiagFlip) = 1 := by
  have hX : boolToSignVec (fun _ : Fin 4 ↦ false) = (fun _ : Fin 4 ↦ 1) := by ext i; simp
  have hbent := isBentSeq_hadamardFourDiagFlip_const_one
  rw [← hX] at hbent
  simpa using (isHadamard_hadamardFourDiagFlip.isBentSeq_iff_hammingDistInf_hadamardRowCode_eq
    (s := 2) (by decide) (by norm_num) (fun _ : Fin 4 ↦ false)).mp hbent

end Witnesses

end Matrix
