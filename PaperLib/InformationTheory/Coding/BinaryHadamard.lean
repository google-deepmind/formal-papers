module

public import PaperLib.Combinatorics.SimpleGraph.SubcubeIsoperimetry.BinaryCube
public import PaperLib.InformationTheory.Coding.BinaryHamming

/-!
# Binary Hadamard Codes, Generator Invariants, and Boolean Hadamard Matrices

This module develops the binary Hadamard code $H_m \le \mathbb{F}_2^{\mathbb{F}_2^m}$ of length
$2^m$, its constant-weight and minimum-distance properties, invariants of arbitrary generator
matrices whose row code is permutation-equivalent to $H_m$, and the big-endian Boolean-form
Hadamard generator matrix $M_B$:

1. **Binary Hadamard evaluation and code**: `TauCeti.hadamardEvalLinearMap`, injectivity
   `TauCeti.hadamardEvalLinearMap_injective`, the linear code `TauCeti.binaryHadamardCode`,
   the encoding isomorphism `TauCeti.hadamardEncodingEquiv`, exact dimension `m`, and cardinality
   `2 ^ m`.
2. **Constant weight, minimum distance, and extended Hamming dual**: the affine-linear weight
   formula `TauCeti.hammingNorm_dotProduct_add_const`, constant weight `2 ^ (m - 1)` on nonzero
   codewords, exact minimum distance `2 ^ (m - 1)` for `1 ≤ m`, and inclusion
   `TauCeti.binaryHadamardCode m ≤ Submodule.euclideanDual (TauCeti.extendedBinaryHammingCode m)`.
3. **Canonical generator matrix and permutation-equivalence invariants**:
   `TauCeti.hadamardGeneratorMatrix`, full row rank, and for any matrix `G` over `ZMod 2` whose
   generated code is permutation-equivalent to `binaryHadamardCode m`, row linear independence,
   constant row weight `2 ^ (m - 1)`, exact total `1`-entry count `m * 2 ^ (m - 1)`, matrix
   factorization `G = A * (hadamardGeneratorMatrix m).submatrix id e`, and column bijectivity.
4. **Big-endian binary enumeration and Boolean Hadamard matrix $M_B$**:
   `TauCeti.bigEndianBitVecEquiv`, lexicographic strict monotonicity
   `TauCeti.bigEndianBitVecEquiv_strictMono_lex`, `TauCeti.booleanHadamardMatrix`, bitwise and
   modular-threshold entry formulas, permutation equivalence with `binaryHadamardCode m`, and
   resulting dimension, minimum distance, column bijectivity, and `1`-entry count.
5. **Concrete parameters and non-equivalence separation**: `[4, 2, 2]_2` and `[8, 3, 4]_2`
   parameter bundles, `m = 0` sharpness `TauCeti.hammingMinDist_binaryHadamardCode_zero`, and an
   explicit `[8, 3, 4]_2` binary linear code not permutation-equivalent to `binaryHadamardCode 3`.

## Main declarations

* `TauCeti.hadamardEvalLinearMap`, `TauCeti.hadamardEvalLinearMap_def`,
  `TauCeti.hadamardEvalLinearMap_apply`, `TauCeti.hadamardEvalLinearMap_injective`,
  `TauCeti.binaryHadamardCode`, `TauCeti.binaryHadamardCode_def`,
  `TauCeti.mem_binaryHadamardCode_iff`, `TauCeti.hadamardEncodingEquiv`,
  `TauCeti.coe_hadamardEncodingEquiv_apply`, `TauCeti.finrank_binaryHadamardCode`,
  `TauCeti.natCard_binaryHadamardCode`.
* `TauCeti.hammingNorm_dotProduct_add_const`, `TauCeti.hammingNorm_hadamardEvalLinearMap`,
  `TauCeti.hammingNorm_eq_of_mem_binaryHadamardCode`, `TauCeti.binaryHadamardCode_ne_bot`,
  `TauCeti.hammingMinDist_binaryHadamardCode`,
  `TauCeti.binaryHadamardCode_le_euclideanDual_extendedBinaryHammingCode`.
* `TauCeti.hadamardGeneratorMatrix`, `TauCeti.hadamardGeneratorMatrix_def`,
  `TauCeti.hadamardGeneratorMatrix_apply`, `TauCeti.col_hadamardGeneratorMatrix`,
  `TauCeti.isGeneratorMatrix_hadamardGeneratorMatrix`,
  `TauCeti.linearIndependent_row_hadamardGeneratorMatrix`,
  `TauCeti.linearIndependent_row_of_isPermutationEquivalent_binaryHadamardCode`,
  `TauCeti.hammingNorm_row_of_isPermutationEquivalent_binaryHadamardCode`,
  `TauCeti.card_filter_eq_one_of_isPermutationEquivalent_binaryHadamardCode`,
  `TauCeti.exists_isUnit_mul_submatrix_eq_of_isPermutationEquivalent_binaryHadamardCode`,
  `TauCeti.bijective_col_of_isPermutationEquivalent_binaryHadamardCode`.
* `TauCeti.bigEndianBitVecEquiv`, `TauCeti.bigEndianBitVecEquiv_def`,
  `TauCeti.bigEndianBitVecEquiv_apply`, `TauCeti.coe_bigEndianBitVecEquiv_symm_apply`,
  `TauCeti.bigEndianBitVecEquiv_zero`, `TauCeti.bigEndianBitVecEquiv_last`,
  `TauCeti.bigEndianBitVecEquiv_strictMono_lex`,
  `TauCeti.exists_first_diff_bigEndianBitVecEquiv_of_lt`, `TauCeti.booleanHadamardMatrix`,
  `TauCeti.booleanHadamardMatrix_def`, `TauCeti.booleanHadamardMatrix_apply`,
  `TauCeti.booleanHadamardMatrix_apply_eq_ite_testBit`,
  `TauCeti.booleanHadamardMatrix_apply_eq_mod`,
  `TauCeti.isPermutationEquivalent_generatedBy_booleanHadamardMatrix`,
  `TauCeti.finrank_generatedBy_booleanHadamardMatrix`,
  `TauCeti.hammingMinDist_generatedBy_booleanHadamardMatrix`,
  `TauCeti.bijective_col_booleanHadamardMatrix`,
  `TauCeti.card_filter_eq_one_booleanHadamardMatrix`.
* `TauCeti.parameters_binaryHadamardCode_two`, `TauCeti.parameters_binaryHadamardCode_three`,
  `TauCeti.hammingMinDist_binaryHadamardCode_zero`,
  `TauCeti.exists_eight_three_four_not_isPermutationEquivalent_binaryHadamardCode`.

## References

* Cristina Flaut, Dana Piciu, Bianca Liana Bercea, *Some applications of fuzzy sets in
  residuated lattices*, arXiv:2401.15643 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset Function Matrix

namespace TauCeti

/-! ### Binary Hadamard evaluation and code -/

section BinaryHadamardCode

/-- The binary Hadamard evaluation linear map sending a message `a : Fin m → ZMod 2` to the
linear functional word `fun x ↦ dotProduct a x` on `Fin m → ZMod 2`. -/
def hadamardEvalLinearMap (m : ℕ) :
    (Fin m → ZMod 2) →ₗ[ZMod 2] ((Fin m → ZMod 2) → ZMod 2) where
  toFun a x := dotProduct a x
  map_add' a b := funext fun x ↦ add_dotProduct a b x
  map_smul' c a := funext fun x ↦ smul_dotProduct c a x

/-- Definitional expansion of `TauCeti.hadamardEvalLinearMap`. -/
theorem hadamardEvalLinearMap_def (m : ℕ) :
    hadamardEvalLinearMap m =
      { toFun := fun a x ↦ dotProduct a x
        map_add' := fun a b ↦ funext fun x ↦ add_dotProduct a b x
        map_smul' := fun c a ↦ funext fun x ↦ smul_dotProduct c a x } := rfl

@[simp, grind =]
theorem hadamardEvalLinearMap_apply (m : ℕ) (a x : Fin m → ZMod 2) :
    hadamardEvalLinearMap m a x = dotProduct a x := rfl

/-- The binary Hadamard evaluation map `hadamardEvalLinearMap m` is injective for every `m`. -/
theorem hadamardEvalLinearMap_injective (m : ℕ) :
    Function.Injective (hadamardEvalLinearMap m) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  ext i
  have hi := congrFun ha (Pi.single i 1)
  simpa [hadamardEvalLinearMap_apply, dotProduct_single_one] using hi

/-- The binary Hadamard code $H_m \le \mathbb{F}_2^{\mathbb{F}_2^m}$ of length $2^m$, defined as
the range of the linear evaluation map `hadamardEvalLinearMap m`. -/
def binaryHadamardCode (m : ℕ) : LinearCode (ZMod 2) (Fin m → ZMod 2) :=
  LinearMap.range (hadamardEvalLinearMap m)

/-- Definitional expansion of `TauCeti.binaryHadamardCode`. -/
theorem binaryHadamardCode_def (m : ℕ) :
    binaryHadamardCode m = LinearMap.range (hadamardEvalLinearMap m) := rfl

@[simp, grind =]
theorem mem_binaryHadamardCode_iff {m : ℕ} {w : (Fin m → ZMod 2) → ZMod 2} :
    w ∈ binaryHadamardCode m ↔ ∃ a : Fin m → ZMod 2, (fun x ↦ dotProduct a x) = w :=
  LinearMap.mem_range

/-- Linear encoding isomorphism `(Fin m → ZMod 2) ≃ₗ[ZMod 2] binaryHadamardCode m`. -/
noncomputable def hadamardEncodingEquiv (m : ℕ) :
    (Fin m → ZMod 2) ≃ₗ[ZMod 2] binaryHadamardCode m :=
  LinearEquiv.ofInjective (hadamardEvalLinearMap m) (hadamardEvalLinearMap_injective m)

@[simp]
theorem coe_hadamardEncodingEquiv_apply (m : ℕ) (a : Fin m → ZMod 2) :
    (hadamardEncodingEquiv m a : (Fin m → ZMod 2) → ZMod 2) = hadamardEvalLinearMap m a := rfl

/-- The binary Hadamard code `binaryHadamardCode m` has dimension `m`. -/
@[simp]
theorem finrank_binaryHadamardCode (m : ℕ) :
    Module.finrank (ZMod 2) (binaryHadamardCode m) = m := by
  rw [← (hadamardEncodingEquiv m).finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

/-- The binary Hadamard code `binaryHadamardCode m` has `2 ^ m` codewords. -/
@[simp↓]
theorem natCard_binaryHadamardCode (m : ℕ) :
    Nat.card (binaryHadamardCode m) = 2 ^ m := by
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2), finrank_binaryHadamardCode,
    Nat.card_eq_fintype_card, ZMod.card]

end BinaryHadamardCode

/-! ### Constant weight, minimum distance, and extended Hamming dual -/

section WeightsAndDual

private lemma zmod_two_ne_zero_iff_eq_one (c : ZMod 2) : c ≠ 0 ↔ c = 1 := by
  revert c; decide

private lemma zmod_two_add_one_eq_zero_iff (c : ZMod 2) : c + 1 = 0 ↔ c ≠ 0 := by
  revert c; decide

private lemma zmod_two_add_one_ne_zero_iff (c : ZMod 2) : c + 1 ≠ 0 ↔ c = 0 := by
  revert c; decide

private lemma zmod_two_add_one_add_one (c : ZMod 2) : c + 1 + 1 = c := by
  revert c; decide

/-- Every non-constant affine linear function `x ↦ dotProduct a x + c` (`a ≠ 0`) on
`Fin m → ZMod 2` has exact Hamming weight `2 ^ (m - 1)`. -/
theorem hammingNorm_dotProduct_add_const {m : ℕ} {a : Fin m → ZMod 2} (ha : a ≠ 0) (c : ZMod 2) :
    hammingNorm (fun x : Fin m → ZMod 2 ↦ dotProduct a x + c) = 2 ^ (m - 1) := by
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp ha
  have ha_j₀ : a j₀ = 1 := (zmod_two_ne_zero_iff_eq_one (a j₀)).mp hj₀
  let σ : (Fin m → ZMod 2) → (Fin m → ZMod 2) := fun x ↦ Function.update x j₀ (x j₀ + 1)
  have hσ_eq (x : Fin m → ZMod 2) : σ x = x + Pi.single j₀ 1 := by
    ext j
    by_cases hj : j = j₀
    · subst hj; simp [σ]
    · simp [σ, hj]
  have hσ_inv (x : Fin m → ZMod 2) : σ (σ x) = x := by
    ext j
    by_cases hj : j = j₀
    · subst hj; simp [σ, zmod_two_add_one_add_one]
    · simp [σ, hj]
  let f : (Fin m → ZMod 2) → ZMod 2 := fun x ↦ dotProduct a x + c
  have hfσ (x : Fin m → ZMod 2) : f (σ x) = f x + 1 := by
    dsimp only [f]
    rw [hσ_eq, dotProduct_add, dotProduct_single_one, ha_j₀]
    ring
  let s₁ := Finset.univ.filter fun x : Fin m → ZMod 2 ↦ f x ≠ 0
  let s₀ := Finset.univ.filter fun x : Fin m → ZMod 2 ↦ f x = 0
  have hcard_eq : s₁.card = s₀.card := by
    refine Finset.card_nbij' σ σ ?_ ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_coe, s₁, s₀, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      rwa [hfσ, zmod_two_add_one_eq_zero_iff]
    · intro x hx
      simp only [Finset.mem_coe, s₁, s₀, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      rwa [hfσ, zmod_two_add_one_ne_zero_iff]
    · intro x _; exact hσ_inv x
    · intro x _; exact hσ_inv x
  have hpart : s₁.card + s₀.card = Fintype.card (Fin m → ZMod 2) := by
    have h := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (fun x : Fin m → ZMod 2 ↦ f x ≠ 0)
    simpa [s₁, s₀] using h
  have hcard_univ : Fintype.card (Fin m → ZMod 2) = 2 ^ m := by
    simp [ZMod.card]
  have hj₀_lt : j₀.val < m := j₀.isLt
  have hm_pos : 1 ≤ m := by omega
  have hpow : 2 ^ m = 2 * 2 ^ (m - 1) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm_pos
    simp [pow_succ']
  change s₁.card = 2 ^ (m - 1)
  omega

/-- Every nonzero evaluation `hadamardEvalLinearMap m a` (`a ≠ 0`) has Hamming weight
`2 ^ (m - 1)`. -/
theorem hammingNorm_hadamardEvalLinearMap {m : ℕ} {a : Fin m → ZMod 2} (ha : a ≠ 0) :
    hammingNorm (hadamardEvalLinearMap m a) = 2 ^ (m - 1) := by
  convert hammingNorm_dotProduct_add_const ha 0 using 1
  congr 1
  ext x
  simp [hadamardEvalLinearMap_apply]

/-- **Constant-weight property of `binaryHadamardCode m`**: every nonzero codeword `w` in
`binaryHadamardCode m` has exact Hamming weight `2 ^ (m - 1)`. -/
theorem hammingNorm_eq_of_mem_binaryHadamardCode {m : ℕ} {w : (Fin m → ZMod 2) → ZMod 2}
    (hw : w ∈ binaryHadamardCode m) (hw0 : w ≠ 0) : hammingNorm w = 2 ^ (m - 1) := by
  obtain ⟨a, rfl⟩ := mem_binaryHadamardCode_iff.mp hw
  have ha : a ≠ 0 := fun h0 ↦ hw0 (by subst h0; ext x; simp)
  simpa using hammingNorm_dotProduct_add_const ha 0

/-- When `1 ≤ m`, `binaryHadamardCode m` is nonzero (`≠ ⊥`). -/
theorem binaryHadamardCode_ne_bot {m : ℕ} (hm : 1 ≤ m) : binaryHadamardCode m ≠ ⊥ := by
  intro hbot
  have hdim := finrank_binaryHadamardCode m
  rw [hbot, finrank_bot] at hdim
  omega

/-- When `1 ≤ m`, `binaryHadamardCode m` has exact minimum distance `2 ^ (m - 1)`. -/
@[simp]
theorem hammingMinDist_binaryHadamardCode {m : ℕ} (hm : 1 ≤ m) :
    (binaryHadamardCode m : Set ((Fin m → ZMod 2) → ZMod 2)).hammingMinDist = 2 ^ (m - 1) := by
  have hne : (binaryHadamardCode m).toAddSubgroup ≠ ⊥ :=
    fun h ↦ binaryHadamardCode_ne_bot hm (Submodule.toAddSubgroup_injective h)
  obtain ⟨w, hw, hw0, hmin⟩ := Set.exists_hammingNorm_eq_hammingMinDist hne
  rw [Submodule.coe_toAddSubgroup] at hmin
  rw [← hmin]
  exact hammingNorm_eq_of_mem_binaryHadamardCode hw hw0

/-- Every codeword of `binaryHadamardCode m` belongs to the Euclidean dual of the extended binary
Hamming code `extendedBinaryHammingCode m`. -/
theorem binaryHadamardCode_le_euclideanDual_extendedBinaryHammingCode (m : ℕ) :
    binaryHadamardCode m ≤ Submodule.euclideanDual (extendedBinaryHammingCode m) := by
  intro w hw
  obtain ⟨a, rfl⟩ := mem_binaryHadamardCode_iff.mp hw
  exact mem_euclideanDual_extendedBinaryHammingCode_iff.mpr ⟨a, 0, by simp⟩

end WeightsAndDual

/-! ### Canonical generator matrix and invariants under permutation equivalence -/

section GeneratorInvariants

/-- The canonical $m \times 2^m$ generator matrix of `binaryHadamardCode m`, whose column indexed
by `v : Fin m → ZMod 2` is `v` itself. -/
def hadamardGeneratorMatrix (m : ℕ) : Matrix (Fin m) (Fin m → ZMod 2) (ZMod 2) :=
  Matrix.of fun i v ↦ v i

/-- Definitional expansion of `TauCeti.hadamardGeneratorMatrix`. -/
theorem hadamardGeneratorMatrix_def (m : ℕ) :
    hadamardGeneratorMatrix m = Matrix.of fun i v ↦ v i := rfl

@[simp, grind =]
theorem hadamardGeneratorMatrix_apply (m : ℕ) (i : Fin m) (v : Fin m → ZMod 2) :
    hadamardGeneratorMatrix m i v = v i := rfl

@[simp]
theorem col_hadamardGeneratorMatrix (m : ℕ) (v : Fin m → ZMod 2) :
    (hadamardGeneratorMatrix m).col v = v := rfl

private lemma vecMulLinear_hadamardGeneratorMatrix (m : ℕ) :
    (hadamardGeneratorMatrix m).vecMulLinear = hadamardEvalLinearMap m := by
  ext a v
  simp [Matrix.vecMul, dotProduct]

/-- `hadamardGeneratorMatrix m` is a generator matrix for `binaryHadamardCode m`. -/
theorem isGeneratorMatrix_hadamardGeneratorMatrix (m : ℕ) :
    (binaryHadamardCode m).IsGeneratorMatrix (hadamardGeneratorMatrix m) := by
  rw [LinearCode.isGeneratorMatrix_def, Matrix.generatedBy_def,
    vecMulLinear_hadamardGeneratorMatrix, binaryHadamardCode_def]

/-- The rows of `hadamardGeneratorMatrix m` are linearly independent over `ZMod 2`. -/
theorem linearIndependent_row_hadamardGeneratorMatrix (m : ℕ) :
    LinearIndependent (ZMod 2) (hadamardGeneratorMatrix m).row := by
  rw [Fintype.linearIndependent_iff]
  intro a ha
  have hvec : (hadamardGeneratorMatrix m).vecMulLinear a = 0 := by
    rw [Matrix.vecMulLinear_apply, Matrix.vecMul_eq_sum]
    simpa [Matrix.row_apply'] using ha
  rw [vecMulLinear_hadamardGeneratorMatrix] at hvec
  have ha0 := hadamardEvalLinearMap_injective m (hvec.trans (map_zero _).symm)
  intro i
  exact congrFun ha0 i

/-- Any $m$-row binary matrix generating a code permutation-equivalent to `binaryHadamardCode m`
has linearly independent rows. -/
theorem linearIndependent_row_of_isPermutationEquivalent_binaryHadamardCode
    {m : ℕ} {ι : Type*} {G : Matrix (Fin m) ι (ZMod 2)}
    (hG : IsPermutationEquivalent G.generatedBy (binaryHadamardCode m)) :
    LinearIndependent (ZMod 2) G.row := by
  apply linearIndependent_iff_card_eq_finrank_span.mpr
  rw [Fintype.card_fin, Set.finrank, ← Matrix.generatedBy_eq_span_rows, hG.finrank_eq,
    finrank_binaryHadamardCode]

/-- Every row of an $m$-row binary matrix generating a code permutation-equivalent to
`binaryHadamardCode m` has Hamming weight `2 ^ (m - 1)`. -/
theorem hammingNorm_row_of_isPermutationEquivalent_binaryHadamardCode
    {m : ℕ} {ι : Type*} [Fintype ι] {G : Matrix (Fin m) ι (ZMod 2)}
    (hG : IsPermutationEquivalent G.generatedBy (binaryHadamardCode m)) (i : Fin m) :
    hammingNorm (G.row i) = 2 ^ (m - 1) := by
  have hli := linearIndependent_row_of_isPermutationEquivalent_binaryHadamardCode hG
  have hi_ne : G.row i ≠ 0 := hli.ne_zero i
  obtain ⟨e, he⟩ := isPermutationEquivalent_iff.mp hG
  let φ := LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) e.symm
  have hw_mem : φ (G.row i) ∈ binaryHadamardCode m := by
    rw [← he]
    exact Submodule.mem_map_of_mem (G.row_mem_generatedBy i)
  have hw_ne : φ (G.row i) ≠ 0 := by
    intro h0
    exact hi_ne (φ.injective (h0.trans (map_zero φ).symm))
  have hnorm : hammingNorm (φ (G.row i)) = hammingNorm (G.row i) :=
    Equiv.hammingNorm_funLeft e.symm (G.row i)
  rw [← hnorm]
  exact hammingNorm_eq_of_mem_binaryHadamardCode hw_mem hw_ne

/-- Any $m$-row binary matrix generating a code permutation-equivalent to `binaryHadamardCode m`
contains exactly `m * 2 ^ (m - 1)` ones. -/
theorem card_filter_eq_one_of_isPermutationEquivalent_binaryHadamardCode
    {m : ℕ} {ι : Type*} [Fintype ι] {G : Matrix (Fin m) ι (ZMod 2)}
    (hG : IsPermutationEquivalent G.generatedBy (binaryHadamardCode m)) :
    (Finset.univ.filter fun p : Fin m × ι ↦ G p.1 p.2 = 1).card = m * 2 ^ (m - 1) := by
  rw [Finset.card_filter, Fintype.sum_prod_type]
  have hrow (i : Fin m) :
      ∑ j : ι, (if G i j = 1 then 1 else 0) = hammingNorm (G.row i) := by
    rw [hammingNorm, Finset.card_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [Matrix.row_apply, zmod_two_ne_zero_iff_eq_one]
  simp_rw [hrow, hammingNorm_row_of_isPermutationEquivalent_binaryHadamardCode hG]
  simp

/-- Structural factorization: any $m$-row binary matrix generating a code permutation-equivalent to
`binaryHadamardCode m` has the form `A * (hadamardGeneratorMatrix m).submatrix id e` for an
invertible matrix `A : Matrix (Fin m) (Fin m) (ZMod 2)` and a coordinate equivalence
`e : ι ≃ (Fin m → ZMod 2)`. -/
theorem exists_isUnit_mul_submatrix_eq_of_isPermutationEquivalent_binaryHadamardCode
    {m : ℕ} {ι : Type*} {G : Matrix (Fin m) ι (ZMod 2)}
    (hG : IsPermutationEquivalent G.generatedBy (binaryHadamardCode m)) :
    ∃ (A : Matrix (Fin m) (Fin m) (ZMod 2)) (e : ι ≃ (Fin m → ZMod 2)),
      IsUnit A ∧ G = A * (hadamardGeneratorMatrix m).submatrix id e := by
  obtain ⟨e, he⟩ := isPermutationEquivalent_iff.mp hG
  let G' : Matrix (Fin m) (Fin m → ZMod 2) (ZMod 2) := G.submatrix id e.symm
  have hG'_gen : G'.generatedBy = binaryHadamardCode m := by
    dsimp only [G']
    rw [Matrix.generatedBy_submatrix_equiv, he]
  have hG'_li : LinearIndependent (ZMod 2) G'.row :=
    linearIndependent_row_of_isPermutationEquivalent_binaryHadamardCode
      (hG'_gen ▸ IsPermutationEquivalent.refl _)
  let decode : Fin m → (Fin m → ZMod 2) := fun i ↦
    (hadamardEncodingEquiv m).symm ⟨G'.row i, hG'_gen ▸ G'.row_mem_generatedBy i⟩
  let A : Matrix (Fin m) (Fin m) (ZMod 2) := Matrix.of fun i k ↦ decode i k
  have hmul' : A * hadamardGeneratorMatrix m = G' := by
    ext i v
    have hrow_eq : hadamardEvalLinearMap m (decode i) = G'.row i := by
      rw [← coe_hadamardEncodingEquiv_apply]
      exact congrArg Subtype.val ((hadamardEncodingEquiv m).apply_symm_apply
        ⟨G'.row i, hG'_gen ▸ G'.row_mem_generatedBy i⟩)
    have hv := congrFun hrow_eq v
    simpa [A, Matrix.mul_apply, dotProduct] using hv
  have hA_inj : Function.Injective A.vecMul := by
    rw [← Matrix.coe_vecMulLinear, injective_iff_map_eq_zero]
    intro c hc
    have hc' : c ᵥ* A = 0 := hc
    have hvec : c ᵥ* G' = 0 := by
      rw [← hmul', ← Matrix.vecMul_vecMul, hc', Matrix.zero_vecMul]
    have hsum : ∑ i : Fin m, c i • G'.row i = 0 := by
      rw [Matrix.vecMul_eq_sum] at hvec
      simpa [Matrix.row_apply'] using hvec
    ext i
    exact (Fintype.linearIndependent_iff.mp hG'_li c hsum) i
  have hA_unit : IsUnit A := Matrix.vecMul_injective_iff_isUnit.mp hA_inj
  refine ⟨A, e, hA_unit, ?_⟩
  ext i j
  have hij := congrFun (congrFun hmul' i) (e j)
  simpa [G', Matrix.mul_apply] using hij.symm

/-- Every $m$-row binary matrix generating a code permutation-equivalent to `binaryHadamardCode m`
has bijective column map `j ↦ G.col j : ι → (Fin m → ZMod 2)`. -/
theorem bijective_col_of_isPermutationEquivalent_binaryHadamardCode
    {m : ℕ} {ι : Type*} {G : Matrix (Fin m) ι (ZMod 2)}
    (hG : IsPermutationEquivalent G.generatedBy (binaryHadamardCode m)) :
    Function.Bijective G.col := by
  obtain ⟨A, e, hA, rfl⟩ :=
    exists_isUnit_mul_submatrix_eq_of_isPermutationEquivalent_binaryHadamardCode hG
  have hcol : (A * (hadamardGeneratorMatrix m).submatrix id e).col = A.mulVec ∘ e := by
    ext j i
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  rw [hcol]
  exact ⟨(Matrix.mulVec_injective_iff_isUnit.mpr hA).comp e.injective,
    (Matrix.mulVec_surjective_iff_isUnit.mpr hA).comp e.surjective⟩

end GeneratorInvariants

/-! ### Big-endian binary enumeration and Boolean Hadamard matrix -/

section BooleanHadamard

/-- Big-endian bijection `Fin (2 ^ m) ≃ (Fin m → Bool)` reading index `i : Fin m` at bit
position `Fin.rev i` (`m - 1 - i.1`). -/
def bigEndianBitVecEquiv (m : ℕ) : Fin (2 ^ m) ≃ (Fin m → Bool) where
  toFun j i := PaperLib.Nat.binVec m j.val (Fin.rev i)
  invFun x := (PaperLib.Nat.finTwoPowEquivBoolVec m).symm (fun r ↦ x (Fin.rev r))
  left_inv j := by
    have hfun : (fun r ↦ PaperLib.Nat.binVec m j.val (Fin.rev (Fin.rev r))) =
        PaperLib.Nat.binVec m j.val := by
      ext r; rw [Fin.rev_rev]
    dsimp only
    rw [hfun]
    exact (PaperLib.Nat.finTwoPowEquivBoolVec m).left_inv j
  right_inv x := by
    ext i
    dsimp only
    rw [PaperLib.Nat.binVec_apply, PaperLib.Nat.coe_finTwoPowEquivBoolVec_symm_apply]
    have hbin := congrFun (PaperLib.Nat.binVec_ofBoolVec (fun r ↦ x (Fin.rev r))) (Fin.rev i)
    rw [PaperLib.Nat.binVec_apply] at hbin
    simpa [Fin.rev_rev] using hbin

/-- Definitional expansion of `TauCeti.bigEndianBitVecEquiv`. -/
theorem bigEndianBitVecEquiv_def (m : ℕ) :
    bigEndianBitVecEquiv m =
      { toFun := fun j i ↦ PaperLib.Nat.binVec m j.val (Fin.rev i)
        invFun := fun x ↦ (PaperLib.Nat.finTwoPowEquivBoolVec m).symm (fun r ↦ x (Fin.rev r))
        left_inv := (bigEndianBitVecEquiv m).left_inv
        right_inv := (bigEndianBitVecEquiv m).right_inv } := rfl

@[simp]
theorem bigEndianBitVecEquiv_apply (m : ℕ) (j : Fin (2 ^ m)) (i : Fin m) :
    bigEndianBitVecEquiv m j i = j.val.testBit (m - 1 - i.val) := by
  simp only [bigEndianBitVecEquiv, Equiv.coe_fn_mk, PaperLib.Nat.binVec_apply, Fin.val_rev]
  congr 1
  omega

@[simp]
theorem coe_bigEndianBitVecEquiv_symm_apply {m : ℕ} (x : Fin m → Bool) :
    ((bigEndianBitVecEquiv m).symm x : ℕ) = PaperLib.Nat.ofBoolVec (fun r ↦ x (Fin.rev r)) := rfl

/-- Zero index maps to the all-`false` vector under `bigEndianBitVecEquiv m`. -/
@[simp]
theorem bigEndianBitVecEquiv_zero (m : ℕ) :
    bigEndianBitVecEquiv m 0 = fun _ ↦ false := by
  ext i
  simp

/-- The last index `2 ^ m - 1` maps to the all-`true` vector under `bigEndianBitVecEquiv m`. -/
theorem bigEndianBitVecEquiv_last (m : ℕ) :
    bigEndianBitVecEquiv m ⟨2 ^ m - 1, Nat.sub_lt (Nat.two_pow_pos m) Nat.one_pos⟩ =
      fun _ ↦ true := by
  ext i
  simp [Nat.testBit_two_pow_sub_one]
  omega

/-- Componentwise first-difference characterization: if `j₁ < j₂` in `Fin (2 ^ m)`, then at the
smallest coordinate `i : Fin m` where `bigEndianBitVecEquiv m j₁` and `bigEndianBitVecEquiv m j₂`
differ, the former is `false` and the latter is `true`. -/
theorem exists_first_diff_bigEndianBitVecEquiv_of_lt {m : ℕ} {j₁ j₂ : Fin (2 ^ m)}
    (h : j₁ < j₂) :
    ∃ i : Fin m,
      (∀ k : Fin m, k < i → bigEndianBitVecEquiv m j₁ k = bigEndianBitVecEquiv m j₂ k) ∧
        bigEndianBitVecEquiv m j₁ i = false ∧ bigEndianBitVecEquiv m j₂ i = true := by
  let S : Finset (Fin m) :=
    Finset.univ.filter fun i : Fin m ↦ bigEndianBitVecEquiv m j₁ i ≠ bigEndianBitVecEquiv m j₂ i
  have hS : S.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hne
    have heq : bigEndianBitVecEquiv m j₁ = bigEndianBitVecEquiv m j₂ := funext fun i ↦ by
      by_contra hdiff
      exact hne (Finset.mem_univ i) hdiff
    exact h.ne ((bigEndianBitVecEquiv m).injective heq)
  let i₀ := S.min' hS
  have hi₀_mem : i₀ ∈ S := Finset.min'_mem S hS
  have hi₀_ne : bigEndianBitVecEquiv m j₁ i₀ ≠ bigEndianBitVecEquiv m j₂ i₀ :=
    (Finset.mem_filter.mp hi₀_mem).2
  have hprefix : ∀ k : Fin m, k < i₀ →
      bigEndianBitVecEquiv m j₁ k = bigEndianBitVecEquiv m j₂ k := by
    intro k hk
    by_contra hdiff
    have hk_mem : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hdiff⟩
    exact absurd (Finset.min'_le S k hk_mem) (not_le_of_gt hk)
  refine ⟨i₀, hprefix, ?_⟩
  cases hb₁ : bigEndianBitVecEquiv m j₁ i₀ <;> cases hb₂ : bigEndianBitVecEquiv m j₂ i₀
  · exact absurd (hb₁.trans hb₂.symm) hi₀_ne
  · exact ⟨rfl, rfl⟩
  · exfalso
    have hgt : j₂.val < j₁.val := by
      refine Nat.lt_of_testBit (m - 1 - i₀.val) ?_ ?_ fun r hr ↦ ?_
      · simpa [bigEndianBitVecEquiv_apply] using hb₂
      · simpa [bigEndianBitVecEquiv_apply] using hb₁
      · by_cases hrm : r < m
        · let k : Fin m := ⟨m - 1 - r, by omega⟩
          have hk_lt : k < i₀ := by
            change m - 1 - r < i₀.val
            omega
          have hkeq := hprefix k hk_lt
          simp only [bigEndianBitVecEquiv_apply, k] at hkeq
          have hkval : m - 1 - (m - 1 - r) = r := by omega
          simpa [hkval] using hkeq.symm
        · have hle : m ≤ r := Nat.le_of_not_lt hrm
          have hpow : 2 ^ m ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) hle
          rw [Nat.testBit_eq_false_of_lt (j₂.isLt.trans_le hpow),
            Nat.testBit_eq_false_of_lt (j₁.isLt.trans_le hpow)]
    exact absurd hgt (not_lt_of_gt h)
  · exact absurd (hb₁.trans hb₂.symm) hi₀_ne

/-- `bigEndianBitVecEquiv m` is strictly increasing into `Lex (Fin m → Bool)`. -/
theorem bigEndianBitVecEquiv_strictMono_lex (m : ℕ) :
    StrictMono (fun j : Fin (2 ^ m) ↦ toLex (bigEndianBitVecEquiv m j)) := by
  intro j₁ j₂ h
  obtain ⟨i, hprefix, hb₁, hb₂⟩ := exists_first_diff_bigEndianBitVecEquiv_of_lt h
  refine ⟨i, fun k hk ↦ ?_, ?_⟩
  · simpa using hprefix k hk
  · simp [hb₁, hb₂]

/-- The $m \times 2^m$ Boolean-form Hadamard generator matrix $M_B$, whose $(i, j)$-entry is
`1` when `(j / 2 ^ (m - 1 - i)) % 2 = 0` and `0` otherwise. -/
def booleanHadamardMatrix (m : ℕ) : Matrix (Fin m) (Fin (2 ^ m)) (ZMod 2) :=
  Matrix.of fun i j ↦ if (j.val / 2 ^ (m - 1 - i.val)) % 2 = 0 then 1 else 0

/-- Definitional expansion of `TauCeti.booleanHadamardMatrix`. -/
theorem booleanHadamardMatrix_def (m : ℕ) :
    booleanHadamardMatrix m =
      Matrix.of fun i j ↦ if (j.val / 2 ^ (m - 1 - i.val)) % 2 = 0 then 1 else 0 := rfl

@[simp, grind =]
theorem booleanHadamardMatrix_apply (m : ℕ) (i : Fin m) (j : Fin (2 ^ m)) :
    booleanHadamardMatrix m i j = if (j.val / 2 ^ (m - 1 - i.val)) % 2 = 0 then 1 else 0 := rfl

private lemma testBit_eq_false_iff_div_mod_two (n k : ℕ) :
    n.testBit k = false ↔ (n / 2 ^ k) % 2 = 0 := by
  simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two, bne_eq_false_iff_eq]

/-- Bitwise form of the entries of `booleanHadamardMatrix m`:
`booleanHadamardMatrix m i j = if j.1.testBit (m - 1 - i.1) then 0 else 1`. -/
theorem booleanHadamardMatrix_apply_eq_ite_testBit (m : ℕ) (i : Fin m) (j : Fin (2 ^ m)) :
    booleanHadamardMatrix m i j = if j.val.testBit (m - 1 - i.val) then 0 else 1 := by
  rw [booleanHadamardMatrix_apply]
  cases hbit : j.val.testBit (m - 1 - i.val)
  · simp [(testBit_eq_false_iff_div_mod_two j.val (m - 1 - i.val)).mp hbit]
  · have hne : (j.val / 2 ^ (m - 1 - i.val)) % 2 ≠ 0 := by
      intro h0
      have hf := (testBit_eq_false_iff_div_mod_two j.val (m - 1 - i.val)).mpr h0
      rw [hbit] at hf
      cases hf
    simp [hne]

/-- Modular-threshold form of the entries of `booleanHadamardMatrix m`:
`booleanHadamardMatrix m i j = if j.1 % 2 ^ (m - i.1) < 2 ^ (m - 1 - i.1) then 1 else 0`. -/
theorem booleanHadamardMatrix_apply_eq_mod (m : ℕ) (i : Fin m) (j : Fin (2 ^ m)) :
    booleanHadamardMatrix m i j =
      if j.val % 2 ^ (m - i.val) < 2 ^ (m - 1 - i.val) then 1 else 0 := by
  rw [booleanHadamardMatrix_apply]
  have hsub : m - i.val = (m - 1 - i.val) + 1 := by omega
  have hpow : 2 ^ (m - i.val) = 2 ^ (m - 1 - i.val) * 2 := by rw [hsub, pow_succ]
  set k := 2 ^ (m - 1 - i.val)
  have hk : 0 < k := Nat.two_pow_pos _
  have hdiv : j.val / k = 2 * (j.val / (k * 2)) + (j.val % (k * 2)) / k := by
    have hsplit : j.val = k * (2 * (j.val / (k * 2))) + j.val % (k * 2) := by
      have hdm := Nat.div_add_mod j.val (k * 2)
      linarith
    conv_lhs => rw [hsplit, Nat.mul_add_div hk]
  have hmod_lt : j.val % (k * 2) < k * 2 := Nat.mod_lt j.val (by omega)
  have hq_lt : (j.val % (k * 2)) / k < 2 := Nat.div_lt_of_lt_mul (by linarith)
  have hmod2 : (j.val / k) % 2 = (j.val % (k * 2)) / k := by
    rw [hdiv, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hq_lt]
  rw [hpow, hmod2]
  by_cases hlt : j.val % (k * 2) < k
  · have hq0 : (j.val % (k * 2)) / k = 0 := Nat.div_eq_of_lt hlt
    simp [hlt, hq0]
  · have hge : k ≤ j.val % (k * 2) := Nat.le_of_not_lt hlt
    have hq_pos : 0 < (j.val % (k * 2)) / k := Nat.div_pos hge hk
    have hq_ne : (j.val % (k * 2)) / k ≠ 0 := Nat.ne_of_gt hq_pos
    simp [hlt, hq_ne]

/-- The row code generated by `booleanHadamardMatrix m` is permutation-equivalent to
`binaryHadamardCode m`. -/
theorem isPermutationEquivalent_generatedBy_booleanHadamardMatrix (m : ℕ) :
    IsPermutationEquivalent (booleanHadamardMatrix m).generatedBy (binaryHadamardCode m) := by
  let e : Fin (2 ^ m) ≃ (Fin m → ZMod 2) :=
    { toFun := fun j i ↦ if bigEndianBitVecEquiv m j i then 0 else 1
      invFun := fun v ↦ (bigEndianBitVecEquiv m).symm (fun i ↦ decide (v i = 0))
      left_inv := fun j ↦ by
        have hfun :
            (fun i ↦ decide ((if bigEndianBitVecEquiv m j i then (0 : ZMod 2) else 1) = 0)) =
            bigEndianBitVecEquiv m j := by
          ext i; cases bigEndianBitVecEquiv m j i <;> decide
        dsimp only
        rw [hfun]
        exact (bigEndianBitVecEquiv m).left_inv j
      right_inv := fun v ↦ by
        ext i
        dsimp only
        have h := congrFun ((bigEndianBitVecEquiv m).apply_symm_apply
          (fun k ↦ decide (v k = 0))) i
        rw [h]
        generalize v i = c
        revert c
        decide }
  have hmat : booleanHadamardMatrix m = (hadamardGeneratorMatrix m).submatrix id e := by
    ext i j
    rw [booleanHadamardMatrix_apply_eq_ite_testBit]
    simp [e, bigEndianBitVecEquiv_apply]
  have hgen : (booleanHadamardMatrix m).generatedBy = reindex (binaryHadamardCode m) e := by
    rw [hmat, Matrix.generatedBy_submatrix_equiv,
      (LinearCode.isGeneratorMatrix_def _ _).mp (isGeneratorMatrix_hadamardGeneratorMatrix m),
      reindex_def]
  rw [hgen]
  exact isPermutationEquivalent_reindex (binaryHadamardCode m) e

/-- The code generated by `booleanHadamardMatrix m` has dimension `m`. -/
theorem finrank_generatedBy_booleanHadamardMatrix (m : ℕ) :
    Module.finrank (ZMod 2) (booleanHadamardMatrix m).generatedBy = m :=
  (isPermutationEquivalent_generatedBy_booleanHadamardMatrix m).finrank_eq.trans
    (finrank_binaryHadamardCode m)

/-- When `1 ≤ m`, the code generated by `booleanHadamardMatrix m` has exact minimum distance
`2 ^ (m - 1)`. -/
@[simp]
theorem hammingMinDist_generatedBy_booleanHadamardMatrix {m : ℕ} (hm : 1 ≤ m) :
    ((booleanHadamardMatrix m).generatedBy : Set (Fin (2 ^ m) → ZMod 2)).hammingMinDist =
      2 ^ (m - 1) :=
  (isPermutationEquivalent_generatedBy_booleanHadamardMatrix m).hammingMinDist_eq.trans
    (hammingMinDist_binaryHadamardCode hm)

/-- The columns of `booleanHadamardMatrix m` biject onto `Fin m → ZMod 2`. -/
theorem bijective_col_booleanHadamardMatrix (m : ℕ) :
    Function.Bijective (booleanHadamardMatrix m).col :=
  bijective_col_of_isPermutationEquivalent_binaryHadamardCode
    (isPermutationEquivalent_generatedBy_booleanHadamardMatrix m)

/-- The matrix `booleanHadamardMatrix m` contains exactly `m * 2 ^ (m - 1)` ones. -/
theorem card_filter_eq_one_booleanHadamardMatrix (m : ℕ) :
    (Finset.univ.filter fun p : Fin m × Fin (2 ^ m) ↦
      booleanHadamardMatrix m p.1 p.2 = 1).card = m * 2 ^ (m - 1) :=
  card_filter_eq_one_of_isPermutationEquivalent_binaryHadamardCode
    (isPermutationEquivalent_generatedBy_booleanHadamardMatrix m)

end BooleanHadamard

/-! ### Concrete parameters and non-equivalence separation witnesses -/

section ConcreteWitnesses

/-- Concrete `[4, 2, 2]_2` witness: `binaryHadamardCode 2` has length `4`, dimension `2`, and
minimum distance `2`. -/
theorem parameters_binaryHadamardCode_two :
    Fintype.card (Fin 2 → ZMod 2) = 4 ∧
      Module.finrank (ZMod 2) (binaryHadamardCode 2) = 2 ∧
      (binaryHadamardCode 2 : Set ((Fin 2 → ZMod 2) → ZMod 2)).hammingMinDist = 2 :=
  ⟨by simp [ZMod.card], by simp, by simp⟩

/-- Concrete `[8, 3, 4]_2` witness: `binaryHadamardCode 3` has length `8`, dimension `3`, and
minimum distance `4`. -/
theorem parameters_binaryHadamardCode_three :
    Fintype.card (Fin 3 → ZMod 2) = 8 ∧
      Module.finrank (ZMod 2) (binaryHadamardCode 3) = 3 ∧
      (binaryHadamardCode 3 : Set ((Fin 3 → ZMod 2) → ZMod 2)).hammingMinDist = 4 :=
  ⟨by simp [ZMod.card], by simp, by simp⟩

/-- Sharpness at `m = 0`: `binaryHadamardCode 0` has minimum distance `0 ≠ 2 ^ (0 - 1)`, showing
that `1 ≤ m` cannot be omitted in `hammingMinDist_binaryHadamardCode`. -/
theorem hammingMinDist_binaryHadamardCode_zero :
    (binaryHadamardCode 0 : Set ((Fin 0 → ZMod 2) → ZMod 2)).hammingMinDist = 0 := by
  have hbot : binaryHadamardCode 0 = ⊥ := Submodule.finrank_eq_zero.mp (by simp)
  rw [hbot, Submodule.bot_coe, Set.hammingMinDist_singleton]

/-- Separation witness: there exists a `3 × 8` binary matrix `G` generating an `[8, 3, 4]_2` linear
code with `16` ones in `G` (instead of `12`) that is not permutation-equivalent to
`binaryHadamardCode 3`. -/
theorem exists_eight_three_four_not_isPermutationEquivalent_binaryHadamardCode :
    ∃ G : Matrix (Fin 3) (Fin 8) (ZMod 2),
      Module.finrank (ZMod 2) G.generatedBy = 3 ∧
        (G.generatedBy : Set (Fin 8 → ZMod 2)).hammingMinDist = 4 ∧
        (Finset.univ.filter fun p : Fin 3 × Fin 8 ↦ G p.1 p.2 = 1).card = 16 ∧
        ¬ IsPermutationEquivalent G.generatedBy (binaryHadamardCode 3) := by
  let G : Matrix (Fin 3) (Fin 8) (ZMod 2) := Matrix.of fun i j ↦
    match i with
    | 0 => 1
    | 1 => if j.val < 4 then 1 else 0
    | 2 => if j.val % 4 < 2 then 1 else 0
  have hwt : ∀ a : Fin 3 → ZMod 2, a ≠ 0 → 4 ≤ hammingNorm (a ᵥ* G) := by decide
  have hli : LinearIndependent (ZMod 2) G.row := by
    rw [Fintype.linearIndependent_iff]
    intro a ha
    by_contra ha0
    have ha_ne : a ≠ 0 := fun h ↦ ha0 (fun i ↦ congrFun h i)
    have hzero : a ᵥ* G = 0 := by
      rw [Matrix.vecMul_eq_sum]
      simpa [Matrix.row_apply'] using ha
    have h4 := hwt a ha_ne
    rw [hzero, hammingNorm_zero] at h4
    omega
  have hdim : Module.finrank (ZMod 2) G.generatedBy = 3 := by
    rw [Matrix.finrank_generatedBy, hli.rank_matrix, Fintype.card_fin]
  have hrow1_wt : hammingNorm (G.row 1) = 4 := by decide
  have hrow1_ne : G.row 1 ≠ 0 := hli.ne_zero 1
  have hmindist : (G.generatedBy : Set (Fin 8 → ZMod 2)).hammingMinDist = 4 := by
    have hne : G.generatedBy.toAddSubgroup ≠ ⊥ := fun hbot ↦
      hrow1_ne (AddSubgroup.mem_bot.mp (hbot ▸ G.row_mem_generatedBy 1))
    refine le_antisymm ?_ ?_
    · exact (Set.hammingMinDist_le_hammingNorm G.generatedBy.zero_mem
        (G.row_mem_generatedBy 1) hrow1_ne).trans hrow1_wt.le
    · rw [← Submodule.coe_toAddSubgroup, Set.le_hammingMinDist_iff_hammingNorm hne]
      intro w hw hw0
      obtain ⟨a, rfl⟩ := Matrix.mem_generatedBy_iff.mp hw
      have ha0 : a ≠ 0 := fun h0 ↦ hw0 (by subst h0; simp)
      exact hwt a ha0
  have hones : (Finset.univ.filter fun p : Fin 3 × Fin 8 ↦ G p.1 p.2 = 1).card = 16 := by decide
  have hrow0_wt : hammingNorm (G.row 0) = 8 := by decide
  have hrow0_ne : G.row 0 ≠ 0 := hli.ne_zero 0
  have hnot_equiv : ¬ IsPermutationEquivalent G.generatedBy (binaryHadamardCode 3) := by
    intro heq
    obtain ⟨e, he⟩ := isPermutationEquivalent_iff.mp heq
    let φ := LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) e.symm
    have hw_mem : φ (G.row 0) ∈ binaryHadamardCode 3 := by
      rw [← he]
      exact Submodule.mem_map_of_mem (G.row_mem_generatedBy 0)
    have hw_ne : φ (G.row 0) ≠ 0 := fun h0 ↦
      hrow0_ne (φ.injective (h0.trans (map_zero φ).symm))
    have h4 := hammingNorm_eq_of_mem_binaryHadamardCode hw_mem hw_ne
    have hnorm : hammingNorm (φ (G.row 0)) = hammingNorm (G.row 0) :=
      Equiv.hammingNorm_funLeft e.symm (G.row 0)
    rw [hnorm, hrow0_wt] at h4
    omega
  exact ⟨G, hdim, hmindist, hones, hnot_equiv⟩

end ConcreteWitnesses

end TauCeti
