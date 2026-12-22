module

public import PaperLib.Combinatorics.AssociationScheme.CoherentConfig
public import PaperLib.Combinatorics.HadamardMatrix.TypeII
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Nomura Algebras, Nomura Duality, and the Jones Graph of Type-II Matrices

This module develops the Nomura algebra `Matrix.nomuraSubalgebra` and Jones graph
`Matrix.jonesGraph` of a Type-II matrix over a field under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Nomura vectors, eigenvalues, dual, and subalgebra**: `Matrix.nomuraVector`,
   `Matrix.nomuraEigenvalue`, `Matrix.nomuraDual`, and `Matrix.nomuraSubalgebra`, with entrywise
   evaluation and scalar-scaling invariance.
2. **Nomura duality and coherent-algebra closure**: over any field `K` (and with `(Fintype.card X
   : K) ≠ 0` or `[CharZero K]` for full involution), `W.nomuraDual` maps `W.nomuraSubalgebra`
   to `Wᵀ.nomuraSubalgebra` with double-dual identity `Wᵀ.nomuraDual (W.nomuraDual M) =
   (Fintype.card X : K) • Mᵀ`, intertwining matrix multiplication with Hadamard multiplication,
   transpose with transpose, and `1` with `allOnes X K`, yielding commutativity and the complex
   `AssociationScheme.CoherentAlgebra` structure `IsTypeII.nomuraCoherentAlgebra`.
3. **Jones graph, symmetry, and primitivity**: `Matrix.jonesGraph` (with off-diagonal swap
   edges `(x, y) ~ (y, x)`), the Jaeger–Matsumoto–Nomura symmetry criterion via self-pairings
   `dotProduct (W.nomuraVector b c) (W.nomuraVector b c) ≠ 0`, and constancy of Nomura
   eigenvalues across connected components, forcing `finrank = 2` and `span {1, allOnes}` when
   off-diagonal vertices form a single connected component.
4. **Equivalence invariance and generalized tensor product obstruction**: `Matrix.IsTypeIIEquiv`
   induces an `AlgEquiv` on Nomura algebras preserving `Module.finrank`, while any nontrivial
   generalized tensor product `Matrix.genTensorProd` or `Matrix.genTensorProdLeft` contains a
   proper projection in its Nomura algebra (`2 < finrank`), obstructing Type-II and Hadamard
   equivalence with any rank-`2` matrix, illustrated by explicit order-`2` and order-`4` witnesses.

## References

* Takuya Ikuta, Akihiro Munemasa, *Complex Hadamard matrices attached to even orthogonal schemes
  of class 4*, arXiv:1612.00926 (2016) (source licensed under CC BY 4.0).
-/

public section

open scoped Matrix BigOperators
open AssociationScheme

namespace Matrix

/-! ### 1. Nomura Vectors, Eigenvalues, Dual Matrix, and Subalgebra -/

section NomuraBasic

/-- Nomura ratio vector `Y_{a, b}` of a square matrix `W`, with `x`-th entry `W x a / W x b`. -/
def nomuraVector {X K : Type*} [Div K] (W : Matrix X X K) (a b : X) : X → K :=
  fun x ↦ W x a / W x b

/-- Definitional unfolding of `Matrix.nomuraVector`. -/
theorem nomuraVector_def {X K : Type*} [Div K] (W : Matrix X X K) (a b : X) :
    W.nomuraVector a b = fun x ↦ W x a / W x b := by rfl

/-- Entrywise evaluation of `Matrix.nomuraVector`. -/
@[simp, grind =]
theorem nomuraVector_apply {X K : Type*} [Div K] (W : Matrix X X K) (a b x : X) :
    W.nomuraVector a b x = W x a / W x b := by rfl

/-- On a diagonal pair `(a, a)`, every entry of `W.nomuraVector a a` equals `1` provided every
entry in column `a` is nonzero. -/
theorem nomuraVector_self {X K : Type*} [GroupWithZero K] {W : Matrix X X K} {a : X}
    (hcol : ∀ x, W x a ≠ 0) : W.nomuraVector a a = fun _ ↦ 1 :=
  funext fun x ↦ div_self (hcol x)

/-- Scaling `W` by a nonzero scalar preserves `Matrix.nomuraVector`. -/
theorem nomuraVector_smul {X K : Type*} [Field K] {c : K} (hc : c ≠ 0) (W : Matrix X X K)
    (a b : X) : (c • W).nomuraVector a b = W.nomuraVector a b :=
  funext fun x ↦ by simp [nomuraVector_apply, mul_div_mul_left _ _ hc]

/-- Candidate Nomura eigenvalue of `M` on `W.nomuraVector a b`, computed explicitly from the
`a`-th coordinate as `(M *ᵥ W.nomuraVector a b) a / W.nomuraVector a b a`. -/
def nomuraEigenvalue {X K : Type*} [Fintype X] [Field K] (W M : Matrix X X K) (a b : X) : K :=
  (M *ᵥ W.nomuraVector a b) a / W.nomuraVector a b a

/-- Definitional unfolding of `Matrix.nomuraEigenvalue`. -/
theorem nomuraEigenvalue_def {X K : Type*} [Fintype X] [Field K] (W M : Matrix X X K)
    (a b : X) : W.nomuraEigenvalue M a b = (M *ᵥ W.nomuraVector a b) a / W.nomuraVector a b a := by
  rfl

/-- Entrywise evaluation of `Matrix.nomuraEigenvalue`. -/
@[simp, grind =]
theorem nomuraEigenvalue_apply {X K : Type*} [Fintype X] [Field K] (W M : Matrix X X K)
    (a b : X) : W.nomuraEigenvalue M a b = (M *ᵥ W.nomuraVector a b) a / W.nomuraVector a b a := by
  rfl

/-- The Nomura dual matrix `W.nomuraDual M`, whose `(a, b)`-entry is the Nomura eigenvalue
`W.nomuraEigenvalue M a b`. -/
def nomuraDual {X K : Type*} [Fintype X] [Field K] (W M : Matrix X X K) : Matrix X X K :=
  Matrix.of fun a b ↦ W.nomuraEigenvalue M a b

/-- Definitional unfolding of `Matrix.nomuraDual`. -/
theorem nomuraDual_def {X K : Type*} [Fintype X] [Field K] (W M : Matrix X X K) :
    W.nomuraDual M = Matrix.of fun a b ↦ W.nomuraEigenvalue M a b := by rfl

/-- Entrywise evaluation of `Matrix.nomuraDual`. -/
@[simp, grind =]
theorem nomuraDual_apply {X K : Type*} [Fintype X] [Field K] (W M : Matrix X X K)
    (a b : X) : W.nomuraDual M a b = W.nomuraEigenvalue M a b := by rfl

/-- Additivity of `Matrix.nomuraDual` in the matrix argument. -/
theorem nomuraDual_add {X K : Type*} [Fintype X] [Field K] (W M N : Matrix X X K) :
    W.nomuraDual (M + N) = W.nomuraDual M + W.nomuraDual N := by
  ext a b
  simp only [nomuraDual_apply, nomuraEigenvalue_apply, Matrix.add_apply, Matrix.add_mulVec,
    Pi.add_apply, add_div]

/-- `K`-homogeneity of `Matrix.nomuraDual` in the matrix argument. -/
theorem nomuraDual_smul {X K : Type*} [Fintype X] [Field K] (W : Matrix X X K) (c : K)
    (M : Matrix X X K) : W.nomuraDual (c • M) = c • W.nomuraDual M := by
  ext a b
  simp only [nomuraDual_apply, nomuraEigenvalue_apply, Matrix.smul_apply, Matrix.smul_mulVec,
    Pi.smul_apply, smul_eq_mul, mul_div_assoc]

/-- The Nomura algebra of `W : Matrix X X K`: the unital `K`-subalgebra of `Matrix X X K`
consisting of all matrices having every Nomura vector `W.nomuraVector a b` as a scalar
eigenvector. -/
def nomuraSubalgebra {X K : Type*} [Fintype X] [DecidableEq X] [Field K] (W : Matrix X X K) :
    Subalgebra K (Matrix X X K) where
  carrier :=
    {M : Matrix X X K | ∀ a b : X, ∃ c : K, M *ᵥ W.nomuraVector a b = c • W.nomuraVector a b}
  one_mem' _ _ := ⟨1, by simp⟩
  mul_mem' {M N} hM hN a b := by
    obtain ⟨c₁, hc₁⟩ := hM a b
    obtain ⟨c₂, hc₂⟩ := hN a b
    refine ⟨c₂ * c₁, ?_⟩
    rw [← Matrix.mulVec_mulVec, hc₂, Matrix.mulVec_smul, hc₁, smul_smul]
  add_mem' {M N} hM hN a b := by
    obtain ⟨c₁, hc₁⟩ := hM a b
    obtain ⟨c₂, hc₂⟩ := hN a b
    exact ⟨c₁ + c₂, by rw [Matrix.add_mulVec, hc₁, hc₂, add_smul]⟩
  zero_mem' _ _ := ⟨0, by simp⟩
  algebraMap_mem' r a b := ⟨r, by
    rw [Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, Matrix.one_mulVec]⟩

/-- Definitional unfolding of `Matrix.nomuraSubalgebra`. -/
theorem nomuraSubalgebra_def {X K : Type*} [Fintype X] [DecidableEq X] [Field K]
    (W : Matrix X X K) :
    (W.nomuraSubalgebra : Set (Matrix X X K)) =
      {M | ∀ a b : X, ∃ c : K, M *ᵥ W.nomuraVector a b = c • W.nomuraVector a b} := by rfl

/-- Membership characterization for `Matrix.nomuraSubalgebra`. -/
@[simp, grind =]
theorem mem_nomuraSubalgebra_iff {X K : Type*} [Fintype X] [DecidableEq X] [Field K]
    {W M : Matrix X X K} :
    M ∈ W.nomuraSubalgebra ↔
      ∀ a b : X, ∃ c : K, M *ᵥ W.nomuraVector a b = c • W.nomuraVector a b := by rfl

/-- Nonzero scalar scaling preserves the Nomura subalgebra. -/
@[simp]
theorem nomuraSubalgebra_smul {X K : Type*} [Fintype X] [DecidableEq X] [Field K] {c : K}
    (hc : c ≠ 0) (W : Matrix X X K) : (c • W).nomuraSubalgebra = W.nomuraSubalgebra := by
  ext M; simp [mem_nomuraSubalgebra_iff, nomuraVector_smul hc]

end NomuraBasic

/-! ### 2. Nomura Duality and Coherent-Algebra Structure -/

section NomuraDuality

private lemma nomuraVector_apply_ne_zero {X K : Type*} [Fintype X] [DecidableEq X] [Field K]
    {W : Matrix X X K} (hW : W.IsTypeII) (a b x : X) : W.nomuraVector a b x ≠ 0 :=
  div_ne_zero (hW.apply_ne_zero x a) (hW.apply_ne_zero x b)

/-- Every Nomura vector `W.nomuraVector a b` of a Type-II matrix is nonzero. -/
theorem IsTypeII.nomuraVector_ne_zero {X K : Type*} [Fintype X] [DecidableEq X] [Field K]
    {W : Matrix X X K} (hW : W.IsTypeII) (a b : X) : W.nomuraVector a b ≠ 0 :=
  fun h ↦ nomuraVector_apply_ne_zero hW a b a (congr_fun h a)

/-- The ordinary dot product of `W.nomuraVector a b` and `W.nomuraVector b a` equals
`(Fintype.card X : K)`. -/
theorem IsTypeII.dotProduct_nomuraVector_swap {X K : Type*} [Fintype X] [DecidableEq X]
    [Field K] {W : Matrix X X K} (hW : W.IsTypeII) (a b : X) :
    dotProduct (W.nomuraVector a b) (W.nomuraVector b a) = (Fintype.card X : K) := by
  simp only [dotProduct, nomuraVector_apply]
  have hterm : ∀ x : X, W x a / W x b * (W x b / W x a) = 1 := fun x ↦ by
    have ha := hW.apply_ne_zero x a; have hb := hW.apply_ne_zero x b
    field_simp [ha, hb]
  simp [hterm]

/-- Entrywise sum formula for `dotProduct (W.nomuraVector b c) (W.nomuraVector b c)`. -/
theorem IsTypeII.dotProduct_nomuraVector_self {X K : Type*} [Fintype X] [DecidableEq X]
    [Field K] {W : Matrix X X K} (_hW : W.IsTypeII) (b c : X) :
    dotProduct (W.nomuraVector b c) (W.nomuraVector b c) = ∑ x : X, W x b ^ 2 / W x c ^ 2 := by
  simp only [dotProduct, nomuraVector_apply]
  exact Finset.sum_congr rfl fun x _ ↦ by ring

/-- For a Type-II matrix `W`, `M ∈ W.nomuraSubalgebra` iff every `W.nomuraVector a b` is an
eigenvector with eigenvalue `W.nomuraEigenvalue M a b`. -/
theorem IsTypeII.mem_nomuraSubalgebra_iff_nomuraEigenvalue {X K : Type*} [Fintype X]
    [DecidableEq X] [Field K] {W M : Matrix X X K} (hW : W.IsTypeII) :
    M ∈ W.nomuraSubalgebra ↔
      ∀ a b : X, M *ᵥ W.nomuraVector a b = W.nomuraEigenvalue M a b • W.nomuraVector a b := by
  refine ⟨fun hM a b ↦ ?_, fun h a b ↦ ⟨W.nomuraEigenvalue M a b, h a b⟩⟩
  obtain ⟨c, hc⟩ := mem_nomuraSubalgebra_iff.mp hM a b
  have hval : W.nomuraEigenvalue M a b = c := by
    have ha := congr_fun hc a
    rw [nomuraEigenvalue_apply, ha, Pi.smul_apply, smul_eq_mul,
      mul_div_cancel_right₀ _ (nomuraVector_apply_ne_zero hW a b a)]
  rwa [hval]

private lemma nomuraDual_mulVec_transpose {X K : Type*} [Fintype X] [DecidableEq X] [Field K]
    {W M : Matrix X X K} (hW : W.IsTypeII) (hM : M ∈ W.nomuraSubalgebra) (x y : X) :
    W.nomuraDual M *ᵥ Wᵀ.nomuraVector x y =
      ((Fintype.card X : K) * M y x) • Wᵀ.nomuraVector x y := by
  have heig := (hW.mem_nomuraSubalgebra_iff_nomuraEigenvalue.mp hM)
  ext a
  have hya : W y a ≠ 0 := hW.apply_ne_zero y a
  have hT : ∀ b : X, W.nomuraDual M a b * (W x b / W y b) =
      (∑ z : X, M y z * (W z a / W z b)) * (W x b / W y a) := fun b ↦ by
    have hpt := congr_fun (heig a b) y
    simp only [Matrix.mulVec, dotProduct, nomuraVector_apply, Pi.smul_apply, smul_eq_mul] at hpt
    rw [nomuraDual_apply, show W.nomuraEigenvalue M a b * (W x b / W y b) =
        (W.nomuraEigenvalue M a b * (W y a / W y b)) * (W x b / W y a) by
      field_simp [hya, hW.apply_ne_zero y b], ← hpt]
  calc
    (W.nomuraDual M *ᵥ Wᵀ.nomuraVector x y) a
        = ∑ b : X, W.nomuraDual M a b * (W x b / W y b) := by
          simp [Matrix.mulVec, dotProduct, nomuraVector_apply, transpose_apply]
    _ = ∑ b : X, (∑ z : X, M y z * (W z a / W z b)) * (W x b / W y a) :=
          Finset.sum_congr rfl fun b _ ↦ hT b
    _ = ∑ z : X, M y z * (W z a / W y a) * ∑ b : X, W x b * (W z b)⁻¹ := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
    _ = ∑ z : X, M y z * (W z a / W y a) * (W * W.schurInvᵀ) x z := by
          refine Finset.sum_congr rfl fun z _ ↦ ?_
          simp [Matrix.mul_apply, transpose_apply, schurInv_apply]
    _ = (Fintype.card X : K) * M y x * (W x a / W y a) := by
          rw [hW.mul_schurInv_transpose]
          simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
          rw [Finset.sum_eq_single x (fun z _ hzx ↦ by simp [Ne.symm hzx]) (by simp)]
          simp only [↓reduceIte]; ring
    _ = (((Fintype.card X : K) * M y x) • Wᵀ.nomuraVector x y) a := by
          simp [nomuraVector_apply, transpose_apply, mul_assoc]

/-- For any Type-II matrix `W`, `W.nomuraDual` maps `W.nomuraSubalgebra` into
`Wᵀ.nomuraSubalgebra`. -/
theorem IsTypeII.nomuraDual_mem_transpose {X K : Type*} [Fintype X] [DecidableEq X] [Field K]
    {W M : Matrix X X K} (hW : W.IsTypeII) (hM : M ∈ W.nomuraSubalgebra) :
    W.nomuraDual M ∈ Wᵀ.nomuraSubalgebra :=
  mem_nomuraSubalgebra_iff.mpr fun x y ↦
    ⟨(Fintype.card X : K) * M y x, nomuraDual_mulVec_transpose hW hM x y⟩

/-- Double-dual identity: `Wᵀ.nomuraDual (W.nomuraDual M) = (Fintype.card X : K) • Mᵀ` for
every `M ∈ W.nomuraSubalgebra`. -/
theorem IsTypeII.nomuraDual_nomuraDual {X K : Type*} [Fintype X] [DecidableEq X] [Field K]
    {W M : Matrix X X K} (hW : W.IsTypeII) (hM : M ∈ W.nomuraSubalgebra) :
    Wᵀ.nomuraDual (W.nomuraDual M) = (Fintype.card X : K) • Mᵀ := by
  ext x y
  rw [nomuraDual_apply, nomuraEigenvalue_apply, nomuraDual_mulVec_transpose hW hM x y,
    Pi.smul_apply, smul_eq_mul,
    mul_div_cancel_right₀ _ (by
      rw [nomuraVector_apply, transpose_apply, transpose_apply]
      exact div_ne_zero (hW.apply_ne_zero x x) (hW.apply_ne_zero y x))]
  simp [Matrix.smul_apply, Matrix.transpose_apply]

/-- For a Type-II matrix `W` over `K` with `(Fintype.card X : K) ≠ 0`, `W.nomuraSubalgebra` is
closed under matrix transpose. -/
theorem IsTypeII.transpose_mem_nomuraSubalgebra_of_ne_zero {X K : Type*} [Fintype X]
    [DecidableEq X] [Field K] {W M : Matrix X X K} (hW : W.IsTypeII)
    (hcard : (Fintype.card X : K) ≠ 0) (hM : M ∈ W.nomuraSubalgebra) :
    Mᵀ ∈ W.nomuraSubalgebra := by
  have hT : W.nomuraDual M ∈ Wᵀ.nomuraSubalgebra := hW.nomuraDual_mem_transpose hM
  have hTT : Wᵀ.nomuraDual (W.nomuraDual M) ∈ Wᵀᵀ.nomuraSubalgebra :=
    (hW.transpose_of_ne_zero hcard).nomuraDual_mem_transpose hT
  rw [transpose_transpose, hW.nomuraDual_nomuraDual hM] at hTT
  simpa [smul_smul, inv_mul_cancel₀ hcard] using
    W.nomuraSubalgebra.smul_mem hTT (Fintype.card X : K)⁻¹

/-- Over a characteristic-zero field `K`, the Nomura subalgebra of a Type-II matrix is closed
under matrix transpose. -/
theorem IsTypeII.transpose_mem_nomuraSubalgebra {X K : Type*} [Fintype X] [DecidableEq X]
    [Field K] [CharZero K] {W M : Matrix X X K} (hW : W.IsTypeII) (hM : M ∈ W.nomuraSubalgebra) :
    Mᵀ ∈ W.nomuraSubalgebra := by
  rcases isEmpty_or_nonempty X with _ | _
  · rw [Subsingleton.elim Mᵀ M]; exact hM
  exact hW.transpose_mem_nomuraSubalgebra_of_ne_zero
    (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) hM

/-- With `(Fintype.card X : K) ≠ 0`, `W.nomuraDual` intertwines transpose on
`W.nomuraSubalgebra`. -/
theorem IsTypeII.nomuraDual_transpose_of_ne_zero {X K : Type*} [Fintype X] [DecidableEq X]
    [Field K] {W M : Matrix X X K} (hW : W.IsTypeII) (hcard : (Fintype.card X : K) ≠ 0)
    (hM : M ∈ W.nomuraSubalgebra) :
    W.nomuraDual Mᵀ = (W.nomuraDual M)ᵀ := by
  have heigM := hW.mem_nomuraSubalgebra_iff_nomuraEigenvalue.mp hM
  have heigMt := hW.mem_nomuraSubalgebra_iff_nomuraEigenvalue.mp
    (hW.transpose_mem_nomuraSubalgebra_of_ne_zero hcard hM)
  ext a b
  have hdot_symm :
      dotProduct (M *ᵥ W.nomuraVector b a) (W.nomuraVector a b) =
        dotProduct (W.nomuraVector b a) (Mᵀ *ᵥ W.nomuraVector a b) := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  rw [heigM b a, heigMt a b, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    dotProduct_comm (W.nomuraVector b a) (W.nomuraVector a b), hW.dotProduct_nomuraVector_swap a b]
    at hdot_symm
  exact mul_right_cancel₀ hcard (by simpa [nomuraDual_apply, transpose_apply] using hdot_symm.symm)

/-- Over a characteristic-zero field `K`, `W.nomuraDual Mᵀ = (W.nomuraDual M)ᵀ` for every
`M ∈ W.nomuraSubalgebra`. -/
theorem IsTypeII.nomuraDual_transpose {X K : Type*} [Fintype X] [DecidableEq X] [Field K]
    [CharZero K] {W M : Matrix X X K} (hW : W.IsTypeII) (hM : M ∈ W.nomuraSubalgebra) :
    W.nomuraDual Mᵀ = (W.nomuraDual M)ᵀ := by
  rcases isEmpty_or_nonempty X with _ | _; · exact Subsingleton.elim _ _
  exact hW.nomuraDual_transpose_of_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) hM

/-- `W.nomuraDual` converts matrix multiplication in `W.nomuraSubalgebra` into entrywise
Hadamard multiplication: `W.nomuraDual (M * N) = W.nomuraDual M ⊙ W.nomuraDual N`. -/
theorem IsTypeII.nomuraDual_mul {X K : Type*} [Fintype X] [DecidableEq X] [Field K]
    {W M N : Matrix X X K} (hW : W.IsTypeII) (hM : M ∈ W.nomuraSubalgebra)
    (hN : N ∈ W.nomuraSubalgebra) :
    W.nomuraDual (M * N) = Matrix.hadamard (W.nomuraDual M) (W.nomuraDual N) := by
  have heigM := hW.mem_nomuraSubalgebra_iff_nomuraEigenvalue.mp hM
  have heigN := hW.mem_nomuraSubalgebra_iff_nomuraEigenvalue.mp hN
  ext a b
  rw [Matrix.hadamard_apply, nomuraDual_apply, nomuraDual_apply, nomuraDual_apply,
    nomuraEigenvalue_apply, ← Matrix.mulVec_mulVec, heigN a b, Matrix.mulVec_smul, heigM a b,
    smul_smul, Pi.smul_apply, smul_eq_mul,
    mul_div_cancel_right₀ _ (nomuraVector_apply_ne_zero hW a b a)]
  exact mul_comm _ _

/-- With `(Fintype.card X : K) ≠ 0`, `W.nomuraSubalgebra` is closed under entrywise Hadamard
multiplication. -/
theorem IsTypeII.hadamard_mem_nomuraSubalgebra_of_ne_zero {X K : Type*} [Fintype X]
    [DecidableEq X] [Field K] {W M N : Matrix X X K} (hW : W.IsTypeII)
    (hcard : (Fintype.card X : K) ≠ 0) (hM : M ∈ W.nomuraSubalgebra)
    (hN : N ∈ W.nomuraSubalgebra) :
    Matrix.hadamard M N ∈ W.nomuraSubalgebra := by
  have hWt := hW.transpose_of_ne_zero hcard
  have hTM : W.nomuraDual M ∈ Wᵀ.nomuraSubalgebra := hW.nomuraDual_mem_transpose hM
  have hTN : W.nomuraDual N ∈ Wᵀ.nomuraSubalgebra := hW.nomuraDual_mem_transpose hN
  have hprod : W.nomuraDual M * W.nomuraDual N ∈ Wᵀ.nomuraSubalgebra :=
    Wᵀ.nomuraSubalgebra.mul_mem hTM hTN
  have hdual := hWt.nomuraDual_mem_transpose hprod
  rw [hWt.nomuraDual_mul hTM hTN, hW.nomuraDual_nomuraDual hM, hW.nomuraDual_nomuraDual hN,
    transpose_transpose] at hdual
  have hhad : ((Fintype.card X : K) * (Fintype.card X : K)) • (Matrix.hadamard M N)ᵀ ∈
      W.nomuraSubalgebra := by
    convert hdual using 1
    ext x y
    simp [Matrix.hadamard_apply, Matrix.smul_apply, Matrix.transpose_apply, mul_assoc,
      mul_left_comm]
  have hinv := W.nomuraSubalgebra.smul_mem hhad ((Fintype.card X : K) * (Fintype.card X : K))⁻¹
  rw [smul_smul, inv_mul_cancel₀ (mul_ne_zero hcard hcard), one_smul] at hinv
  simpa using hW.transpose_mem_nomuraSubalgebra_of_ne_zero hcard hinv

/-- Over a characteristic-zero field `K`, `W.nomuraSubalgebra` is closed under entrywise
Hadamard multiplication. -/
theorem IsTypeII.hadamard_mem_nomuraSubalgebra {X K : Type*} [Fintype X] [DecidableEq X]
    [Field K] [CharZero K] {W M N : Matrix X X K} (hW : W.IsTypeII)
    (hM : M ∈ W.nomuraSubalgebra) (hN : N ∈ W.nomuraSubalgebra) :
    Matrix.hadamard M N ∈ W.nomuraSubalgebra := by
  rcases isEmpty_or_nonempty X with _ | _
  · rw [Subsingleton.elim (Matrix.hadamard M N) 1]; exact W.nomuraSubalgebra.one_mem
  exact hW.hadamard_mem_nomuraSubalgebra_of_ne_zero
    (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) hM hN

/-- For any Type-II matrix `W`, `W.nomuraDual 1 = AssociationScheme.allOnes X K`. -/
theorem IsTypeII.nomuraDual_one {X K : Type*} [Fintype X] [DecidableEq X] [Field K]
    {W : Matrix X X K} (hW : W.IsTypeII) :
    W.nomuraDual 1 = AssociationScheme.allOnes X K := by
  ext a b
  rw [nomuraDual_apply, nomuraEigenvalue_apply, Matrix.one_mulVec,
    div_self (nomuraVector_apply_ne_zero hW a b a), AssociationScheme.allOnes_apply]

/-- With `(Fintype.card X : K) ≠ 0`, `W.nomuraDual (allOnes X K) = (Fintype.card X : K) • 1`. -/
theorem IsTypeII.nomuraDual_allOnes_of_ne_zero {X K : Type*} [Fintype X] [DecidableEq X]
    [Field K] {W : Matrix X X K} (hW : W.IsTypeII) (hcard : (Fintype.card X : K) ≠ 0) :
    W.nomuraDual (AssociationScheme.allOnes X K) = (Fintype.card X : K) • (1 : Matrix X X K) := by
  ext a b
  rw [nomuraDual_apply, nomuraEigenvalue_apply]
  have hnum : (AssociationScheme.allOnes X K *ᵥ W.nomuraVector a b) a =
      if a = b then (Fintype.card X : K) else 0 := by
    have hmul : (W.schurInvᵀ * W) b a = if b = a then (Fintype.card X : K) else 0 := by
      rw [hW.schurInv_transpose_mul_of_ne_zero hcard]; simp [Matrix.one_apply]
    calc
      (AssociationScheme.allOnes X K *ᵥ W.nomuraVector a b) a
          = ∑ y : X, (W y b)⁻¹ * W y a := by
            simp only [Matrix.mulVec, dotProduct, AssociationScheme.allOnes_apply,
              nomuraVector_apply, one_mul]
            exact Finset.sum_congr rfl fun y _ ↦ by ring
      _ = (W.schurInvᵀ * W) b a := by simp [Matrix.mul_apply, transpose_apply, schurInv_apply]
      _ = if a = b then (Fintype.card X : K) else 0 := by
            rw [hmul]; by_cases hab : a = b <;> simp [hab, Ne.symm]
  rw [hnum]
  by_cases hab : a = b
  · subst hab; simp [nomuraVector_apply, div_self (hW.apply_ne_zero a a)]
  · simp [hab]

/-- Over a characteristic-zero field `K`,
`W.nomuraDual (allOnes X K) = (Fintype.card X : K) • 1`. -/
theorem IsTypeII.nomuraDual_allOnes {X K : Type*} [Fintype X] [DecidableEq X] [Field K]
    [CharZero K] {W : Matrix X X K} (hW : W.IsTypeII) :
    W.nomuraDual (AssociationScheme.allOnes X K) = (Fintype.card X : K) • (1 : Matrix X X K) := by
  rcases isEmpty_or_nonempty X with _ | _; · exact Subsingleton.elim _ _
  exact hW.nomuraDual_allOnes_of_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

/-- With `(Fintype.card X : K) ≠ 0`, the all-ones matrix belongs to `W.nomuraSubalgebra`. -/
theorem IsTypeII.allOnes_mem_nomuraSubalgebra_of_ne_zero {X K : Type*} [Fintype X]
    [DecidableEq X] [Field K] {W : Matrix X X K} (hW : W.IsTypeII)
    (hcard : (Fintype.card X : K) ≠ 0) :
    AssociationScheme.allOnes X K ∈ W.nomuraSubalgebra := by
  have hWt := hW.transpose_of_ne_zero hcard
  have hmem := hWt.nomuraDual_mem_transpose (Wᵀ.nomuraSubalgebra.one_mem)
  rw [hWt.nomuraDual_one, transpose_transpose] at hmem
  exact hmem

/-- Over a characteristic-zero field `K`, the all-ones matrix belongs to `W.nomuraSubalgebra`. -/
theorem IsTypeII.allOnes_mem_nomuraSubalgebra {X K : Type*} [Fintype X] [DecidableEq X]
    [Field K] [CharZero K] {W : Matrix X X K} (hW : W.IsTypeII) :
    AssociationScheme.allOnes X K ∈ W.nomuraSubalgebra := by
  rcases isEmpty_or_nonempty X with _ | _
  · rw [Subsingleton.elim (AssociationScheme.allOnes X K) 1]; exact W.nomuraSubalgebra.one_mem
  exact hW.allOnes_mem_nomuraSubalgebra_of_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

/-- With `(Fintype.card X : K) ≠ 0`, the Nomura subalgebra `W.nomuraSubalgebra` is
commutative. -/
theorem IsTypeII.nomuraSubalgebra_comm_of_ne_zero {X K : Type*} [Fintype X] [DecidableEq X]
    [Field K] {W : Matrix X X K} (hW : W.IsTypeII) (hcard : (Fintype.card X : K) ≠ 0)
    {M N : Matrix X X K} (hM : M ∈ W.nomuraSubalgebra) (hN : N ∈ W.nomuraSubalgebra) :
    M * N = N * M := by
  have hdual_eq : W.nomuraDual (M * N) = W.nomuraDual (N * M) := by
    rw [hW.nomuraDual_mul hM hN, hW.nomuraDual_mul hN hM]
    ext a b; simp [Matrix.hadamard_apply, mul_comm]
  have hdd := congr_arg Wᵀ.nomuraDual hdual_eq
  rw [hW.nomuraDual_nomuraDual (W.nomuraSubalgebra.mul_mem hM hN),
    hW.nomuraDual_nomuraDual (W.nomuraSubalgebra.mul_mem hN hM)] at hdd
  have htr : (M * N)ᵀ = (N * M)ᵀ :=
    smul_right_injective (Matrix X X K) hcard hdd
  simpa using congr_arg Matrix.transpose htr

/-- Over a characteristic-zero field `K`, the Nomura subalgebra of a Type-II matrix is
commutative. -/
theorem IsTypeII.nomuraSubalgebra_comm {X K : Type*} [Fintype X] [DecidableEq X] [Field K]
    [CharZero K] {W : Matrix X X K} (hW : W.IsTypeII) {M N : Matrix X X K}
    (hM : M ∈ W.nomuraSubalgebra) (hN : N ∈ W.nomuraSubalgebra) : M * N = N * M := by
  rcases isEmpty_or_nonempty X with _ | _; · exact Subsingleton.elim _ _
  exact hW.nomuraSubalgebra_comm_of_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) hM hN

/-- The Nomura algebra of a complex Type-II matrix `W` packaged as an
`AssociationScheme.CoherentAlgebra`. -/
noncomputable def IsTypeII.nomuraCoherentAlgebra {X : Type*} [Fintype X] [DecidableEq X]
    {W : Matrix X X ℂ} (hW : W.IsTypeII) : AssociationScheme.CoherentAlgebra X where
  toSubalgebra := W.nomuraSubalgebra
  allOnes_mem' := hW.allOnes_mem_nomuraSubalgebra
  transpose_mem' _ hM := hW.transpose_mem_nomuraSubalgebra hM
  hadamard_mem' _ hM _ hN := hW.hadamard_mem_nomuraSubalgebra hM hN

/-- Underlying subalgebra of `hW.nomuraCoherentAlgebra`. -/
@[simp]
theorem IsTypeII.nomuraCoherentAlgebra_toSubalgebra {X : Type*} [Fintype X] [DecidableEq X]
    {W : Matrix X X ℂ} (hW : W.IsTypeII) :
    hW.nomuraCoherentAlgebra.toSubalgebra = W.nomuraSubalgebra := by rfl

/-- Membership characterization for `hW.nomuraCoherentAlgebra`. -/
@[simp, grind =]
theorem IsTypeII.mem_nomuraCoherentAlgebra_iff {X : Type*} [Fintype X] [DecidableEq X]
    {W : Matrix X X ℂ} (hW : W.IsTypeII) {M : Matrix X X ℂ} :
    M ∈ hW.nomuraCoherentAlgebra ↔ M ∈ W.nomuraSubalgebra := by rfl

end NomuraDuality

/-! ### 3. The Jones Graph, Symmetry Criterion, and Primitivity -/

section JonesGraphAndPrimitivity

/-- The Jones graph of `W : Matrix X X K`: the simple graph on `X × X` where distinct pairs
`(a, b) ≠ (c, d)` are adjacent whenever `dotProduct (W.nomuraVector a b) (W.nomuraVector c d) ≠ 0`.
-/
def jonesGraph {X K : Type*} [Fintype X] [Field K] (W : Matrix X X K) :
    SimpleGraph (X × X) where
  Adj p q := p ≠ q ∧ dotProduct (W.nomuraVector p.1 p.2) (W.nomuraVector q.1 q.2) ≠ 0
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [dotProduct_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional unfolding of `Matrix.jonesGraph`. -/
theorem jonesGraph_def {X K : Type*} [Fintype X] [Field K] (W : Matrix X X K) :
    W.jonesGraph =
      { Adj := fun p q ↦ p ≠ q ∧ dotProduct (W.nomuraVector p.1 p.2) (W.nomuraVector q.1 q.2) ≠ 0
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [dotProduct_comm]; exact h.2⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := by rfl

/-- Adjacency characterization for `Matrix.jonesGraph`. -/
@[simp, grind =]
theorem jonesGraph_adj {X K : Type*} [Fintype X] [Field K] (W : Matrix X X K) (p q : X × X) :
    W.jonesGraph.Adj p q ↔
      p ≠ q ∧ dotProduct (W.nomuraVector p.1 p.2) (W.nomuraVector q.1 q.2) ≠ 0 := by rfl

/-- Every off-diagonal vertex `(x, y)` (`x ≠ y`) is adjacent to `(y, x)` in `W.jonesGraph`
whenever `W` is Type-II and `(Fintype.card X : K) ≠ 0`. -/
theorem jonesGraph_adj_swap_of_ne_zero {X K : Type*} [Fintype X] [DecidableEq X] [Field K]
    {W : Matrix X X K} (hW : W.IsTypeII) (hcard : (Fintype.card X : K) ≠ 0)
    {x y : X} (hxy : x ≠ y) : W.jonesGraph.Adj (x, y) (y, x) := by
  refine ⟨fun h ↦ hxy (Prod.ext_iff.mp h).1, ?_⟩
  rw [hW.dotProduct_nomuraVector_swap]; exact hcard

/-- Over a characteristic-zero field `K`, every off-diagonal pair `(x, y)` (`x ≠ y`) of a
Type-II matrix is adjacent to `(y, x)` in `W.jonesGraph`. -/
theorem jonesGraph_adj_swap {X K : Type*} [Fintype X] [DecidableEq X] [Field K] [CharZero K]
    {W : Matrix X X K} (hW : W.IsTypeII) {x y : X} (hxy : x ≠ y) :
    W.jonesGraph.Adj (x, y) (y, x) :=
  jonesGraph_adj_swap_of_ne_zero hW (Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨x⟩).ne') hxy

/-- Jaeger–Matsumoto–Nomura symmetry criterion: if `W` is Type-II with `(Fintype.card X : K) ≠ 0`
and `dotProduct (W.nomuraVector b c) (W.nomuraVector b c) ≠ 0` for all `b ≠ c`, then every matrix
in `W.nomuraSubalgebra` is symmetric. -/
theorem IsTypeII.isSymm_of_dotProduct_nomuraVector_ne_zero_of_ne_zero {X K : Type*} [Fintype X]
    [DecidableEq X] [Field K] {W : Matrix X X K} (hW : W.IsTypeII)
    (hcard : (Fintype.card X : K) ≠ 0)
    (hdot : ∀ b c : X, b ≠ c → dotProduct (W.nomuraVector b c) (W.nomuraVector b c) ≠ 0) :
    ∀ M ∈ W.nomuraSubalgebra, M.IsSymm := by
  intro M hM
  have heigM := hW.mem_nomuraSubalgebra_iff_nomuraEigenvalue.mp hM
  have heigMt := hW.mem_nomuraSubalgebra_iff_nomuraEigenvalue.mp
    (hW.transpose_mem_nomuraSubalgebra_of_ne_zero hcard hM)
  have hdual_symm : (W.nomuraDual M)ᵀ = W.nomuraDual M := by
    ext b c
    by_cases hbc : b = c
    · subst hbc; rfl
    · have h1 := hdot c b (Ne.symm hbc)
      have hds :
          dotProduct (M *ᵥ W.nomuraVector c b) (W.nomuraVector c b) =
            dotProduct (W.nomuraVector c b) (Mᵀ *ᵥ W.nomuraVector c b) := by
        rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      rw [heigM c b, heigMt c b, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
        at hds
      have hmul := mul_right_cancel₀ h1 hds
      have htr := congr_fun (congr_fun (hW.nomuraDual_transpose_of_ne_zero hcard hM) c) b
      simpa [nomuraDual_apply, transpose_apply] using hmul.trans htr
  have hleft : Wᵀ.nomuraDual (W.nomuraDual Mᵀ) = (Fintype.card X : K) • Mᵀᵀ :=
    hW.nomuraDual_nomuraDual (hW.transpose_mem_nomuraSubalgebra_of_ne_zero hcard hM)
  have hright : Wᵀ.nomuraDual (W.nomuraDual M) = (Fintype.card X : K) • Mᵀ :=
    hW.nomuraDual_nomuraDual hM
  have heq : (Fintype.card X : K) • M = (Fintype.card X : K) • Mᵀ := by
    calc
      (Fintype.card X : K) • M = Wᵀ.nomuraDual (W.nomuraDual Mᵀ) := by
        rw [hleft, transpose_transpose]
      _ = Wᵀ.nomuraDual (W.nomuraDual M) := by
        rw [hW.nomuraDual_transpose_of_ne_zero hcard hM, hdual_symm]
      _ = (Fintype.card X : K) • Mᵀ := hright
  exact (smul_right_injective (Matrix X X K) hcard heq).symm

/-- Over a characteristic-zero field `K`, if
`dotProduct (W.nomuraVector b c) (W.nomuraVector b c) ≠ 0`
for all `b ≠ c`, then every matrix in `W.nomuraSubalgebra` is symmetric. -/
theorem IsTypeII.isSymm_of_dotProduct_nomuraVector_ne_zero {X K : Type*} [Fintype X]
    [DecidableEq X] [Field K] [CharZero K] {W : Matrix X X K} (hW : W.IsTypeII)
    (hdot : ∀ b c : X, b ≠ c → dotProduct (W.nomuraVector b c) (W.nomuraVector b c) ≠ 0) :
    ∀ M ∈ W.nomuraSubalgebra, M.IsSymm := by
  rcases isEmpty_or_nonempty X with _ | _
  · intro M _; exact Subsingleton.elim _ _
  exact hW.isSymm_of_dotProduct_nomuraVector_ne_zero_of_ne_zero
    (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) hdot

/-- Adjacent vertices in `W.jonesGraph` have equal Nomura eigenvalues for every symmetric matrix
`M ∈ W.nomuraSubalgebra`. -/
theorem IsTypeII.nomuraEigenvalue_eq_of_isSymm_of_adj {X K : Type*} [Fintype X] [DecidableEq X]
    [Field K] {W M : Matrix X X K} (hW : W.IsTypeII) (hM : M ∈ W.nomuraSubalgebra)
    (hsym : M.IsSymm) {p q : X × X} (hadj : W.jonesGraph.Adj p q) :
    W.nomuraEigenvalue M p.1 p.2 = W.nomuraEigenvalue M q.1 q.2 := by
  have heig := hW.mem_nomuraSubalgebra_iff_nomuraEigenvalue.mp hM
  have hds :
      dotProduct (M *ᵥ W.nomuraVector p.1 p.2) (W.nomuraVector q.1 q.2) =
        dotProduct (W.nomuraVector p.1 p.2) (M *ᵥ W.nomuraVector q.1 q.2) := by
    conv_rhs => rw [← hsym.eq]
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  rw [heig p.1 p.2, heig q.1 q.2, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    at hds
  exact mul_right_cancel₀ ((jonesGraph_adj W p q).mp hadj).2 hds

/-- Reachable vertices in `W.jonesGraph` have equal Nomura eigenvalues for every symmetric matrix
`M ∈ W.nomuraSubalgebra`. -/
theorem IsTypeII.nomuraEigenvalue_eq_of_isSymm_of_reachable {X K : Type*} [Fintype X]
    [DecidableEq X] [Field K] {W M : Matrix X X K} (hW : W.IsTypeII)
    (hM : M ∈ W.nomuraSubalgebra) (hsym : M.IsSymm) {p q : X × X}
    (hreach : W.jonesGraph.Reachable p q) :
    W.nomuraEigenvalue M p.1 p.2 = W.nomuraEigenvalue M q.1 q.2 := by
  rcases hreach with ⟨w⟩
  induction w with
  | nil => rfl
  | cons hadj _ ih => exact (hW.nomuraEigenvalue_eq_of_isSymm_of_adj hM hsym hadj).trans ih

/-- For any `M ∈ W.nomuraSubalgebra`, the diagonal Nomura eigenvalues `W.nomuraEigenvalue M a a`
are all equal. -/
theorem IsTypeII.nomuraEigenvalue_diag_const {X K : Type*} [Fintype X] [DecidableEq X] [Field K]
    {W M : Matrix X X K} (hW : W.IsTypeII) (hM : M ∈ W.nomuraSubalgebra) (a b : X) :
    W.nomuraEigenvalue M a a = W.nomuraEigenvalue M b b := by
  have heig := hW.mem_nomuraSubalgebra_iff_nomuraEigenvalue.mp hM
  have hvec : W.nomuraVector a a = W.nomuraVector b b := by
    rw [nomuraVector_self (fun x ↦ hW.apply_ne_zero x a),
      nomuraVector_self (fun x ↦ hW.apply_ne_zero x b)]
  have h1 : W.nomuraEigenvalue M a a • (fun _ : X ↦ (1 : K)) =
      W.nomuraEigenvalue M b b • (fun _ : X ↦ (1 : K)) := by
    calc
      W.nomuraEigenvalue M a a • (fun _ : X ↦ (1 : K))
          = M *ᵥ W.nomuraVector a a := by
            rw [← nomuraVector_self (fun x ↦ hW.apply_ne_zero x a), heig a a]
      _ = M *ᵥ W.nomuraVector b b := by rw [hvec]
      _ = W.nomuraEigenvalue M b b • (fun _ : X ↦ (1 : K)) := by
            rw [heig b b, nomuraVector_self (fun x ↦ hW.apply_ne_zero x b)]
  simpa using congr_fun h1 a

private lemma span_one_allOnes_eq_finrank_two {X K : Type*} [Fintype X] [DecidableEq X] [Field K]
    (hcard2 : 2 ≤ Fintype.card X) :
    Module.finrank K (Submodule.span K {(1 : Matrix X X K), AssociationScheme.allOnes X K}) =
      2 := by
  obtain ⟨x₀, y₀, hxy⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card X)
  let b : Fin 2 → Matrix X X K := ![1, AssociationScheme.allOnes X K]
  have hrange : Set.range b = {(1 : Matrix X X K), AssociationScheme.allOnes X K} := by
    ext M; simp only [Set.mem_range, Fin.exists_fin_two, b, Matrix.cons_val_zero,
      Matrix.cons_val_one, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  have hli : LinearIndependent K b := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h00 := congr_fun (congr_fun hc x₀) x₀
    have h01 := congr_fun (congr_fun hc x₀) y₀
    simp only [Fin.sum_univ_two, Matrix.sum_apply, Matrix.smul_apply, Matrix.zero_apply,
      smul_eq_mul, b, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_apply_eq,
      AssociationScheme.allOnes_apply, Matrix.one_apply_ne hxy, mul_zero, zero_add, mul_one]
      at h00 h01
    intro i; fin_cases i
    · simpa [h01] using h00
    · exact h01
  rw [← hrange, Module.finrank_eq_card_basis (Module.Basis.span hli), Fintype.card_fin]

/-- If `W` is Type-II with `2 ≤ Fintype.card X` and `(Fintype.card X : K) ≠ 0`, every matrix in
`W.nomuraSubalgebra` is symmetric, and all off-diagonal pairs are connected in `W.jonesGraph`,
then `W.nomuraSubalgebra` equals `Submodule.span K {1, allOnes X K}`. -/
theorem IsTypeII.nomuraSubalgebra_eq_span_one_allOnes_of_reachable_offDiag_of_ne_zero
    {X K : Type*} [Fintype X] [DecidableEq X] [Field K] {W : Matrix X X K} (hW : W.IsTypeII)
    (hcard : (Fintype.card X : K) ≠ 0) (hcard2 : 2 ≤ Fintype.card X)
    (hsym : ∀ M ∈ W.nomuraSubalgebra, M.IsSymm)
    (hconn : ∀ p q : X × X, p.1 ≠ p.2 → q.1 ≠ q.2 → W.jonesGraph.Reachable p q) :
    W.nomuraSubalgebra.toSubmodule =
      Submodule.span K {(1 : Matrix X X K), AssociationScheme.allOnes X K} := by
  refine le_antisymm ?_ ?_
  · intro M hM
    change M ∈ W.nomuraSubalgebra at hM
    obtain ⟨x₀, y₀, hxy⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card X)
    let α := W.nomuraEigenvalue M x₀ x₀
    let β := W.nomuraEigenvalue M x₀ y₀
    have hdual :
        W.nomuraDual M = (α - β) • (1 : Matrix X X K) + β • AssociationScheme.allOnes X K := by
      ext a b
      rw [nomuraDual_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply,
        AssociationScheme.allOnes_apply, smul_eq_mul, smul_eq_mul, mul_one]
      by_cases hab : a = b
      · subst hab; rw [Matrix.one_apply_eq, mul_one, hW.nomuraEigenvalue_diag_const hM a x₀]; ring
      · rw [Matrix.one_apply_ne hab, mul_zero, zero_add]
        exact hW.nomuraEigenvalue_eq_of_isSymm_of_reachable hM (hsym M hM)
          (hconn (a, b) (x₀, y₀) hab hxy)
    have hWt := hW.transpose_of_ne_zero hcard
    have hdd := congr_arg Wᵀ.nomuraDual hdual
    rw [hW.nomuraDual_nomuraDual hM, (hsym M hM).eq, nomuraDual_add, nomuraDual_smul,
      nomuraDual_smul, hWt.nomuraDual_one, hWt.nomuraDual_allOnes_of_ne_zero hcard, smul_smul]
      at hdd
    have hM_eq : M = ((α - β) * (Fintype.card X : K)⁻¹) • AssociationScheme.allOnes X K +
        β • (1 : Matrix X X K) := by
      have hinv := congr_arg ((Fintype.card X : K)⁻¹ • ·) hdd
      rw [smul_smul, inv_mul_cancel₀ hcard, one_smul, smul_add, smul_smul, smul_smul,
        mul_comm _ (α - β), mul_left_comm _ β, inv_mul_cancel₀ hcard, mul_one] at hinv
      exact hinv
    rw [hM_eq]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
  · refine Submodule.span_le.mpr ?_
    rintro M (rfl | rfl)
    · exact W.nomuraSubalgebra.one_mem
    · exact hW.allOnes_mem_nomuraSubalgebra_of_ne_zero hcard

/-- Over a characteristic-zero field `K`, if `2 ≤ Fintype.card X`, every matrix in
`W.nomuraSubalgebra` is symmetric, and all off-diagonal pairs are connected in `W.jonesGraph`,
then `W.nomuraSubalgebra` equals `Submodule.span K {1, allOnes X K}`. -/
theorem IsTypeII.nomuraSubalgebra_eq_span_one_allOnes_of_reachable_offDiag {X K : Type*}
    [Fintype X] [DecidableEq X] [Field K] [CharZero K] {W : Matrix X X K} (hW : W.IsTypeII)
    (hcard2 : 2 ≤ Fintype.card X) (hsym : ∀ M ∈ W.nomuraSubalgebra, M.IsSymm)
    (hconn : ∀ p q : X × X, p.1 ≠ p.2 → q.1 ≠ q.2 → W.jonesGraph.Reachable p q) :
    W.nomuraSubalgebra.toSubmodule =
      Submodule.span K {(1 : Matrix X X K), AssociationScheme.allOnes X K} :=
  hW.nomuraSubalgebra_eq_span_one_allOnes_of_reachable_offDiag_of_ne_zero
    (Nat.cast_ne_zero.mpr (by omega)) hcard2 hsym hconn

/-- With `2 ≤ Fintype.card X` and `(Fintype.card X : K) ≠ 0`, symmetry of `W.nomuraSubalgebra`
together with off-diagonal connectivity of `W.jonesGraph` forces
`Module.finrank K W.nomuraSubalgebra.toSubmodule = 2`. -/
theorem IsTypeII.finrank_nomuraSubalgebra_eq_two_of_reachable_offDiag_of_ne_zero {X K : Type*}
    [Fintype X] [DecidableEq X] [Field K] {W : Matrix X X K} (hW : W.IsTypeII)
    (hcard : (Fintype.card X : K) ≠ 0) (hcard2 : 2 ≤ Fintype.card X)
    (hsym : ∀ M ∈ W.nomuraSubalgebra, M.IsSymm)
    (hconn : ∀ p q : X × X, p.1 ≠ p.2 → q.1 ≠ q.2 → W.jonesGraph.Reachable p q) :
    Module.finrank K W.nomuraSubalgebra.toSubmodule = 2 := by
  rw [hW.nomuraSubalgebra_eq_span_one_allOnes_of_reachable_offDiag_of_ne_zero hcard hcard2 hsym
    hconn]
  exact span_one_allOnes_eq_finrank_two hcard2

/-- Over a characteristic-zero field `K`, symmetry of `W.nomuraSubalgebra` together with
off-diagonal connectivity of `W.jonesGraph` (`2 ≤ Fintype.card X`) forces
`Module.finrank K W.nomuraSubalgebra.toSubmodule = 2`. -/
theorem IsTypeII.finrank_nomuraSubalgebra_eq_two_of_reachable_offDiag {X K : Type*} [Fintype X]
    [DecidableEq X] [Field K] [CharZero K] {W : Matrix X X K} (hW : W.IsTypeII)
    (hcard2 : 2 ≤ Fintype.card X) (hsym : ∀ M ∈ W.nomuraSubalgebra, M.IsSymm)
    (hconn : ∀ p q : X × X, p.1 ≠ p.2 → q.1 ≠ q.2 → W.jonesGraph.Reachable p q) :
    Module.finrank K W.nomuraSubalgebra.toSubmodule = 2 :=
  hW.finrank_nomuraSubalgebra_eq_two_of_reachable_offDiag_of_ne_zero
    (Nat.cast_ne_zero.mpr (by omega)) hcard2 hsym hconn

end JonesGraphAndPrimitivity

/-! ### 4. Equivalence Invariance and Generalized Tensor Product Obstruction -/

section EquivalenceAndTensorObstruction

private lemma submatrix_mem_nomuraSubalgebra_of_equiv {n₁ n₂ K : Type*} [Fintype n₁]
    [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂] [Field K] {A : Matrix n₁ n₁ K}
    {B : Matrix n₂ n₂ K} (e₁ : n₁ ≃ n₂) (e₂ : n₁ ≃ n₂) (u w : n₁ → K)
    (hu : ∀ i, u i ≠ 0) (hw : ∀ j, w j ≠ 0)
    (hA : ∀ i j, A i j = u i * B (e₁ i) (e₂ j) * w j) {M : Matrix n₂ n₂ K}
    (hM : M ∈ B.nomuraSubalgebra) : M.submatrix e₁ e₁ ∈ A.nomuraSubalgebra := by
  intro a b
  obtain ⟨c, hc⟩ := mem_nomuraSubalgebra_iff.mp hM (e₂ a) (e₂ b)
  refine ⟨c, funext fun x ↦ ?_⟩
  have hvec : ∀ z : n₁, A.nomuraVector a b z = (w a / w b) * B.nomuraVector (e₂ a) (e₂ b) (e₁ z) :=
    fun z ↦ by simp only [nomuraVector_apply, hA z a, hA z b]; field_simp [hu z, hw b]
  calc
    (M.submatrix e₁ e₁ *ᵥ A.nomuraVector a b) x
        = ∑ z : n₁, M (e₁ x) (e₁ z) * ((w a / w b) * B.nomuraVector (e₂ a) (e₂ b) (e₁ z)) := by
          simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, hvec]
    _ = (w a / w b) * ∑ y : n₂, M (e₁ x) y * B.nomuraVector (e₂ a) (e₂ b) y := by
          rw [Finset.mul_sum]
          refine (Fintype.sum_equiv e₁ _ _ fun z ↦ ?_)
          ring
    _ = (w a / w b) * (c * B.nomuraVector (e₂ a) (e₂ b) (e₁ x)) := by
          have hx := congr_fun hc (e₁ x)
          simpa [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] using
            congr_arg ((w a / w b) * ·) hx
    _ = (c • A.nomuraVector a b) x := by simp only [Pi.smul_apply, smul_eq_mul, hvec]; ring

/-- Type-II equivalence `A.IsTypeIIEquiv B` over a field `K` induces a `K`-algebra isomorphism
between the Nomura algebras `B.nomuraSubalgebra` and `A.nomuraSubalgebra`. -/
noncomputable def IsTypeIIEquiv.nomuraSubalgebraEquiv {n₁ n₂ K : Type*} [Fintype n₁]
    [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂] [Field K] {A : Matrix n₁ n₁ K}
    {B : Matrix n₂ n₂ K} (h : A.IsTypeIIEquiv B) :
    B.nomuraSubalgebra ≃ₐ[K] A.nomuraSubalgebra := by
  let P := {p : (n₁ ≃ n₂) × (n₁ ≃ n₂) × (n₁ → K) × (n₁ → K) //
    (∀ i, p.2.2.1 i ≠ 0) ∧ (∀ j, p.2.2.2 j ≠ 0) ∧
      ∀ i j, A i j = p.2.2.1 i * B (p.1 i) (p.2.1 j) * p.2.2.2 j}
  have hne : Nonempty P := by
    obtain ⟨e₁, e₂, u, w, hu, hw, hA⟩ := isTypeIIEquiv_iff.mp h
    exact ⟨⟨(e₁, e₂, u, w), hu, hw, hA⟩⟩
  let p := Classical.arbitrary P
  let e₁ := p.val.1
  let e₂ := p.val.2.1
  let u := p.val.2.2.1
  let w := p.val.2.2.2
  have hu : ∀ i, u i ≠ 0 := p.property.1
  have hw : ∀ j, w j ≠ 0 := p.property.2.1
  have hA : ∀ i j, A i j = u i * B (e₁ i) (e₂ j) * w j := p.property.2.2
  let e₁' := e₁.symm
  let e₂' := e₂.symm
  let u' : n₂ → K := fun i ↦ (u (e₁' i))⁻¹
  let w' : n₂ → K := fun j ↦ (w (e₂' j))⁻¹
  have hB : ∀ i j, B i j = u' i * A (e₁' i) (e₂' j) * w' j := fun i j ↦ by
    have hpt := hA (e₁' i) (e₂' j)
    dsimp only [e₁', e₂', u', w'] at hpt ⊢
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hpt
    rw [hpt, ← mul_assoc, inv_mul_cancel_left₀ (hu _), mul_assoc,
      mul_inv_cancel₀ (hw _), mul_one]
  refine
    { toFun := fun M ↦ ⟨M.val.submatrix e₁ e₁,
        submatrix_mem_nomuraSubalgebra_of_equiv e₁ e₂ u w hu hw hA M.property⟩
      invFun := fun N ↦ ⟨N.val.submatrix e₁' e₁',
        submatrix_mem_nomuraSubalgebra_of_equiv e₁' e₂' u' w'
          (fun i ↦ inv_ne_zero (hu _)) (fun j ↦ inv_ne_zero (hw _)) hB N.property⟩
      left_inv := fun M ↦ Subtype.ext (by ext i j; simp [e₁'])
      right_inv := fun N ↦ Subtype.ext (by ext i j; simp [e₁'])
      map_mul' := fun M N ↦ Subtype.ext (by
        ext i j; simp only [Subalgebra.coe_mul, Matrix.mul_apply, Matrix.submatrix_apply]
        exact (Fintype.sum_equiv e₁ _ _ fun _ ↦ rfl).symm)
      map_add' := fun M N ↦ Subtype.ext (by ext i j; simp)
      map_smul' := fun r M ↦ Subtype.ext (by ext i j; simp) }

/-- Type-II-equivalent matrices have equal Nomura algebra dimension. -/
theorem IsTypeIIEquiv.finrank_nomuraSubalgebra {n₁ n₂ K : Type*} [Fintype n₁] [DecidableEq n₁]
    [Fintype n₂] [DecidableEq n₂] [Field K] {A : Matrix n₁ n₁ K} {B : Matrix n₂ n₂ K}
    (h : A.IsTypeIIEquiv B) :
    Module.finrank K A.nomuraSubalgebra.toSubmodule =
      Module.finrank K B.nomuraSubalgebra.toSubmodule :=
  h.nomuraSubalgebraEquiv.symm.toLinearEquiv.finrank_eq

/-- For Type-II families `A` and `B` with `(Fintype.card I : K) ≠ 0`, the `Λ`-diagonal
projection `((i, α), (j, β)) ↦ if α = β then 1 else 0` lies in the Nomura algebra of
`Matrix.genTensorProd A B`. -/
theorem IsTypeII.genTensorProd_proj_mem_nomuraSubalgebra_of_ne_zero {I Λ K : Type*} [Fintype I]
    [DecidableEq I] [Fintype Λ] [DecidableEq Λ] [Field K] {A : Λ → Matrix I I K}
    {B : I → Matrix Λ Λ K} (hA : ∀ α, (A α).IsTypeII) (hB : ∀ j, (B j).IsTypeII)
    (hI : (Fintype.card I : K) ≠ 0) :
    (Matrix.of fun p q : I × Λ ↦ if p.2 = q.2 then (1 : K) else 0) ∈
      (Matrix.genTensorProd A B).nomuraSubalgebra := by
  rintro ⟨a, α₀⟩ ⟨b, β₀⟩
  let P : Matrix (I × Λ) (I × Λ) K := Matrix.of fun p q ↦ if p.2 = q.2 then 1 else 0
  refine ⟨if a = b then (Fintype.card I : K) else 0, funext fun ⟨i, γ⟩ ↦ ?_⟩
  have hcol : ∑ j : I, A γ j a / A γ j b = if a = b then (Fintype.card I : K) else 0 := by
    have hmul : ((A γ).schurInvᵀ * A γ) b a = if b = a then (Fintype.card I : K) else 0 := by
      rw [(hA γ).schurInv_transpose_mul_of_ne_zero hI]; simp [Matrix.one_apply]
    calc
      ∑ j : I, A γ j a / A γ j b = ∑ j : I, (A γ j b)⁻¹ * A γ j a :=
        Finset.sum_congr rfl fun j _ ↦ by rw [div_eq_mul_inv, mul_comm]
      _ = ((A γ).schurInvᵀ * A γ) b a := by simp [Matrix.mul_apply, transpose_apply, schurInv_apply]
      _ = if a = b then (Fintype.card I : K) else 0 := by
        rw [hmul]; by_cases hab : a = b <;> simp [hab, Ne.symm]
  have hsum :
      (P *ᵥ (Matrix.genTensorProd A B).nomuraVector (a, α₀) (b, β₀)) (i, γ) =
        (B a γ α₀ / B b γ β₀) * (if a = b then (Fintype.card I : K) else 0) := by
    calc
      (P *ᵥ (Matrix.genTensorProd A B).nomuraVector (a, α₀) (b, β₀)) (i, γ)
          = ∑ q : I × Λ, (if γ = q.2 then (1 : K) else 0) *
              ((A q.2 q.1 a * B a q.2 α₀) / (A q.2 q.1 b * B b q.2 β₀)) := by
            simp [P, Matrix.mulVec, dotProduct, nomuraVector_apply]
      _ = ∑ j : I, ∑ δ : Λ, (if γ = δ then (1 : K) else 0) *
              ((A δ j a * B a δ α₀) / (A δ j b * B b δ β₀)) := Fintype.sum_prod_type _
      _ = ∑ j : I, (A γ j a * B a γ α₀) / (A γ j b * B b γ β₀) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.sum_eq_single γ (fun δ _ hδ ↦ by simp [Ne.symm hδ]) (by simp)]
            simp
      _ = (B a γ α₀ / B b γ β₀) * ∑ j : I, A γ j a / A γ j b := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ ↦ by
              have hAj := (hA γ).apply_ne_zero j b
              have hBj := (hB b).apply_ne_zero γ β₀
              field_simp [hAj, hBj]
      _ = (B a γ α₀ / B b γ β₀) * (if a = b then (Fintype.card I : K) else 0) := by rw [hcol]
  rw [hsum]
  by_cases hab : a = b
  · subst hab
    have hAi := (hA γ).apply_ne_zero i a
    have hBb := (hB a).apply_ne_zero γ β₀
    simp only [↓reduceIte, Pi.smul_apply, smul_eq_mul, nomuraVector_apply, genTensorProd_apply]
    field_simp [hAi, hBb]
  · simp [hab]

/-- Over a characteristic-zero field `K`, for Type-II families `A` and `B`, the `Λ`-diagonal
projection lies in `(Matrix.genTensorProd A B).nomuraSubalgebra`. -/
theorem IsTypeII.genTensorProd_proj_mem_nomuraSubalgebra {I Λ K : Type*} [Fintype I]
    [DecidableEq I] [Fintype Λ] [DecidableEq Λ] [Field K] [CharZero K] {A : Λ → Matrix I I K}
    {B : I → Matrix Λ Λ K} (hA : ∀ α, (A α).IsTypeII) (hB : ∀ j, (B j).IsTypeII) :
    (Matrix.of fun p q : I × Λ ↦ if p.2 = q.2 then (1 : K) else 0) ∈
      (Matrix.genTensorProd A B).nomuraSubalgebra := by
  rcases isEmpty_or_nonempty I with _ | _
  · intro a; exact IsEmpty.elim inferInstance a.1
  exact IsTypeII.genTensorProd_proj_mem_nomuraSubalgebra_of_ne_zero hA hB
    (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

/-- For Type-II families `A` and `B` with `(Fintype.card Λ : K) ≠ 0`, the `I`-diagonal
projection `((i, α), (j, β)) ↦ if i = j then 1 else 0` lies in the Nomura algebra of
`Matrix.genTensorProdLeft A B`. -/
theorem IsTypeII.genTensorProdLeft_proj_mem_nomuraSubalgebra_of_ne_zero {I Λ K : Type*}
    [Fintype I] [DecidableEq I] [Fintype Λ] [DecidableEq Λ] [Field K] {A : Λ → Matrix I I K}
    {B : I → Matrix Λ Λ K} (hA : ∀ α, (A α).IsTypeII) (hB : ∀ j, (B j).IsTypeII)
    (hΛ : (Fintype.card Λ : K) ≠ 0) :
    (Matrix.of fun p q : I × Λ ↦ if p.1 = q.1 then (1 : K) else 0) ∈
      (Matrix.genTensorProdLeft A B).nomuraSubalgebra := by
  rintro ⟨a, α₀⟩ ⟨b, β₀⟩
  let P : Matrix (I × Λ) (I × Λ) K := Matrix.of fun p q ↦ if p.1 = q.1 then 1 else 0
  refine ⟨if α₀ = β₀ then (Fintype.card Λ : K) else 0, funext fun ⟨i, γ⟩ ↦ ?_⟩
  have hcol : ∑ δ : Λ, B i δ α₀ / B i δ β₀ = if α₀ = β₀ then (Fintype.card Λ : K) else 0 := by
    have hmul : ((B i).schurInvᵀ * B i) β₀ α₀ = if β₀ = α₀ then (Fintype.card Λ : K) else 0 := by
      rw [(hB i).schurInv_transpose_mul_of_ne_zero hΛ]; simp [Matrix.one_apply]
    calc
      ∑ δ : Λ, B i δ α₀ / B i δ β₀ = ∑ δ : Λ, (B i δ β₀)⁻¹ * B i δ α₀ :=
        Finset.sum_congr rfl fun δ _ ↦ by rw [div_eq_mul_inv, mul_comm]
      _ = ((B i).schurInvᵀ * B i) β₀ α₀ := by
        simp [Matrix.mul_apply, transpose_apply, schurInv_apply]
      _ = if α₀ = β₀ then (Fintype.card Λ : K) else 0 := by
        rw [hmul]; by_cases hαβ : α₀ = β₀ <;> simp [hαβ, Ne.symm]
  have hsum :
      (P *ᵥ (Matrix.genTensorProdLeft A B).nomuraVector (a, α₀) (b, β₀)) (i, γ) =
        (A α₀ i a / A β₀ i b) * (if α₀ = β₀ then (Fintype.card Λ : K) else 0) := by
    calc
      (P *ᵥ (Matrix.genTensorProdLeft A B).nomuraVector (a, α₀) (b, β₀)) (i, γ)
          = ∑ q : I × Λ, (if i = q.1 then (1 : K) else 0) *
              ((A α₀ q.1 a * B q.1 q.2 α₀) / (A β₀ q.1 b * B q.1 q.2 β₀)) := by
            simp [P, Matrix.mulVec, dotProduct, nomuraVector_apply]
      _ = ∑ j : I, ∑ δ : Λ, (if i = j then (1 : K) else 0) *
              ((A α₀ j a * B j δ α₀) / (A β₀ j b * B j δ β₀)) := Fintype.sum_prod_type _
      _ = ∑ δ : Λ, (A α₀ i a * B i δ α₀) / (A β₀ i b * B i δ β₀) := by
            rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [Ne.symm hj]) (by simp)]
            simp
      _ = (A α₀ i a / A β₀ i b) * ∑ δ : Λ, B i δ α₀ / B i δ β₀ := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun δ _ ↦ by
              have hAδ := (hA β₀).apply_ne_zero i b
              have hBδ := (hB i).apply_ne_zero δ β₀
              field_simp [hAδ, hBδ]
      _ = (A α₀ i a / A β₀ i b) * (if α₀ = β₀ then (Fintype.card Λ : K) else 0) := by rw [hcol]
  rw [hsum]
  by_cases hαβ : α₀ = β₀
  · subst hαβ
    have hAi := (hA α₀).apply_ne_zero i b
    have hBγ := (hB i).apply_ne_zero γ α₀
    simp only [↓reduceIte, Pi.smul_apply, smul_eq_mul, nomuraVector_apply, genTensorProdLeft_apply]
    field_simp [hAi, hBγ]
  · simp [hαβ]

/-- Over a characteristic-zero field `K`, for Type-II families `A` and `B`, the `I`-diagonal
projection lies in `(Matrix.genTensorProdLeft A B).nomuraSubalgebra`. -/
theorem IsTypeII.genTensorProdLeft_proj_mem_nomuraSubalgebra {I Λ K : Type*} [Fintype I]
    [DecidableEq I] [Fintype Λ] [DecidableEq Λ] [Field K] [CharZero K] {A : Λ → Matrix I I K}
    {B : I → Matrix Λ Λ K} (hA : ∀ α, (A α).IsTypeII) (hB : ∀ j, (B j).IsTypeII) :
    (Matrix.of fun p q : I × Λ ↦ if p.1 = q.1 then (1 : K) else 0) ∈
      (Matrix.genTensorProdLeft A B).nomuraSubalgebra := by
  rcases isEmpty_or_nonempty Λ with _ | _
  · intro a; exact IsEmpty.elim inferInstance a.2
  exact IsTypeII.genTensorProdLeft_proj_mem_nomuraSubalgebra_of_ne_zero hA hB
    (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

private lemma two_lt_finrank_of_extra_mem {X K : Type*} [Fintype X] [DecidableEq X] [Field K]
    (hcard2 : 2 ≤ Fintype.card X) {S : Subalgebra K (Matrix X X K)}
    (hJ : AssociationScheme.allOnes X K ∈ S) {P : Matrix X X K} (hP : P ∈ S)
    (hnot : P ∉ Submodule.span K {(1 : Matrix X X K), AssociationScheme.allOnes X K}) :
    2 < Module.finrank K S.toSubmodule := by
  let V : Submodule K (Matrix X X K) :=
    Submodule.span K {(1 : Matrix X X K), AssociationScheme.allOnes X K}
  have hV_le : V ≤ S.toSubmodule := Submodule.span_le.mpr (by
    rintro M (rfl | rfl)
    · exact S.one_mem
    · exact hJ)
  have hV_lt : V < S.toSubmodule := lt_of_le_of_ne hV_le fun heq ↦
    hnot (by dsimp only [V] at heq; rw [heq]; exact hP)
  have hfin_lt := Submodule.finrank_lt_finrank_of_lt hV_lt
  rwa [span_one_allOnes_eq_finrank_two hcard2] at hfin_lt

private lemma genTensorProd_proj_not_mem_span {I Λ K : Type*} [DecidableEq I] [DecidableEq Λ]
    [Field K] (i₀ i₁ : I) (hi : i₀ ≠ i₁) (α₀ α₁ : Λ) (hα : α₀ ≠ α₁) :
    (Matrix.of fun p q : I × Λ ↦ if p.2 = q.2 then (1 : K) else 0) ∉
      Submodule.span K {(1 : Matrix (I × Λ) (I × Λ) K), AssociationScheme.allOnes (I × Λ) K} := by
  intro hmem
  rw [Submodule.mem_span_pair] at hmem
  obtain ⟨c, d, hcd⟩ := hmem
  have h1 : d = (1 : K) := by simpa [hi] using congr_fun (congr_fun hcd (i₀, α₀)) (i₁, α₀)
  have h2 : d = (0 : K) := by simpa [hα] using congr_fun (congr_fun hcd (i₀, α₀)) (i₀, α₁)
  exact one_ne_zero (h1.symm.trans h2)

private lemma genTensorProdLeft_proj_not_mem_span {I Λ K : Type*} [DecidableEq I] [DecidableEq Λ]
    [Field K] (i₀ i₁ : I) (hi : i₀ ≠ i₁) (α₀ α₁ : Λ) (hα : α₀ ≠ α₁) :
    (Matrix.of fun p q : I × Λ ↦ if p.1 = q.1 then (1 : K) else 0) ∉
      Submodule.span K {(1 : Matrix (I × Λ) (I × Λ) K), AssociationScheme.allOnes (I × Λ) K} := by
  intro hmem
  rw [Submodule.mem_span_pair] at hmem
  obtain ⟨c, d, hcd⟩ := hmem
  have h1 : d = (1 : K) := by simpa [hα] using congr_fun (congr_fun hcd (i₀, α₀)) (i₀, α₁)
  have h2 : d = (0 : K) := by simpa [hi] using congr_fun (congr_fun hcd (i₀, α₀)) (i₁, α₀)
  exact one_ne_zero (h1.symm.trans h2)

/-- Hosoya–Suzuki obstruction: a matrix `W` with
`Module.finrank K W.nomuraSubalgebra.toSubmodule ≤ 2`
is not Type-II equivalent to any nontrivial generalized tensor product `Matrix.genTensorProd A B`
(`2 ≤ |I|, 2 ≤ |Λ|`, `(Fintype.card (I × Λ) : K) ≠ 0`). -/
theorem not_isTypeIIEquiv_genTensorProd_of_ne_zero {n I Λ K : Type*} [Fintype n] [DecidableEq n]
    [Fintype I] [DecidableEq I] [Fintype Λ] [DecidableEq Λ] [Field K] {W : Matrix n n K}
    (hfin : Module.finrank K W.nomuraSubalgebra.toSubmodule ≤ 2) (hI : 2 ≤ Fintype.card I)
    (hΛ : 2 ≤ Fintype.card Λ) (hcard : (Fintype.card (I × Λ) : K) ≠ 0)
    {A : Λ → Matrix I I K} {B : I → Matrix Λ Λ K} (hA : ∀ α, (A α).IsTypeII)
    (hB : ∀ j, (B j).IsTypeII) : ¬ W.IsTypeIIEquiv (Matrix.genTensorProd A B) := by
  intro heq
  have hI_ne : (Fintype.card I : K) ≠ 0 := by
    rw [Fintype.card_prod, Nat.cast_mul] at hcard; exact left_ne_zero_of_mul hcard
  obtain ⟨i₀, i₁, hi⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card I)
  obtain ⟨α₀, α₁, hα⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card Λ)
  have hWgt : 2 < Module.finrank K (Matrix.genTensorProd A B).nomuraSubalgebra.toSubmodule :=
    two_lt_finrank_of_extra_mem
      (by rw [Fintype.card_prod]; nlinarith)
      ((IsTypeII.genTensorProd hA hB).allOnes_mem_nomuraSubalgebra_of_ne_zero hcard)
      (IsTypeII.genTensorProd_proj_mem_nomuraSubalgebra_of_ne_zero hA hB hI_ne)
      (genTensorProd_proj_not_mem_span i₀ i₁ hi α₀ α₁ hα)
  have := heq.finrank_nomuraSubalgebra; omega

/-- Over a characteristic-zero field `K`, a matrix `W` with `Module.finrank K
W.nomuraSubalgebra.toSubmodule ≤ 2` is not Type-II equivalent to any nontrivial generalized tensor
product `Matrix.genTensorProd A B` (`2 ≤ |I|, 2 ≤ |Λ|`). -/
theorem IsTypeII.not_isTypeIIEquiv_genTensorProd {n I Λ K : Type*} [Fintype n] [DecidableEq n]
    [Fintype I] [DecidableEq I] [Fintype Λ] [DecidableEq Λ] [Field K] [CharZero K]
    {W : Matrix n n K} (hfin : Module.finrank K W.nomuraSubalgebra.toSubmodule ≤ 2)
    (hI : 2 ≤ Fintype.card I) (hΛ : 2 ≤ Fintype.card Λ) {A : Λ → Matrix I I K}
    {B : I → Matrix Λ Λ K} (hA : ∀ α, (A α).IsTypeII) (hB : ∀ j, (B j).IsTypeII) :
    ¬ W.IsTypeIIEquiv (Matrix.genTensorProd A B) :=
  not_isTypeIIEquiv_genTensorProd_of_ne_zero hfin hI hΛ
    (Nat.cast_ne_zero.mpr (by rw [Fintype.card_prod]; nlinarith)) hA hB

/-- Hosoya–Suzuki obstruction for `Matrix.genTensorProdLeft` over a field `K` with
`(Fintype.card (I × Λ) : K) ≠ 0`. -/
theorem not_isTypeIIEquiv_genTensorProdLeft_of_ne_zero {n I Λ K : Type*} [Fintype n] [DecidableEq n]
    [Fintype I] [DecidableEq I] [Fintype Λ] [DecidableEq Λ] [Field K] {W : Matrix n n K}
    (hfin : Module.finrank K W.nomuraSubalgebra.toSubmodule ≤ 2) (hI : 2 ≤ Fintype.card I)
    (hΛ : 2 ≤ Fintype.card Λ) (hcard : (Fintype.card (I × Λ) : K) ≠ 0)
    {A : Λ → Matrix I I K} {B : I → Matrix Λ Λ K} (hA : ∀ α, (A α).IsTypeII)
    (hB : ∀ j, (B j).IsTypeII) : ¬ W.IsTypeIIEquiv (Matrix.genTensorProdLeft A B) := by
  intro heq
  have hΛ_ne : (Fintype.card Λ : K) ≠ 0 := by
    rw [Fintype.card_prod, Nat.cast_mul] at hcard; exact right_ne_zero_of_mul hcard
  obtain ⟨i₀, i₁, hi⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card I)
  obtain ⟨α₀, α₁, hα⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card Λ)
  have hWgt : 2 < Module.finrank K (Matrix.genTensorProdLeft A B).nomuraSubalgebra.toSubmodule :=
    two_lt_finrank_of_extra_mem
      (by rw [Fintype.card_prod]; nlinarith)
      ((IsTypeII.genTensorProdLeft hA hB).allOnes_mem_nomuraSubalgebra_of_ne_zero hcard)
      (IsTypeII.genTensorProdLeft_proj_mem_nomuraSubalgebra_of_ne_zero hA hB hΛ_ne)
      (genTensorProdLeft_proj_not_mem_span i₀ i₁ hi α₀ α₁ hα)
  have := heq.finrank_nomuraSubalgebra; omega

/-- Over a characteristic-zero field `K`, a matrix `W` with `Module.finrank K
W.nomuraSubalgebra.toSubmodule ≤ 2` is not Type-II equivalent to any nontrivial generalized tensor
product `Matrix.genTensorProdLeft A B` (`2 ≤ |I|, 2 ≤ |Λ|`). -/
theorem IsTypeII.not_isTypeIIEquiv_genTensorProdLeft {n I Λ K : Type*} [Fintype n] [DecidableEq n]
    [Fintype I] [DecidableEq I] [Fintype Λ] [DecidableEq Λ] [Field K] [CharZero K]
    {W : Matrix n n K} (hfin : Module.finrank K W.nomuraSubalgebra.toSubmodule ≤ 2)
    (hI : 2 ≤ Fintype.card I) (hΛ : 2 ≤ Fintype.card Λ) {A : Λ → Matrix I I K}
    {B : I → Matrix Λ Λ K} (hA : ∀ α, (A α).IsTypeII) (hB : ∀ j, (B j).IsTypeII) :
    ¬ W.IsTypeIIEquiv (Matrix.genTensorProdLeft A B) :=
  not_isTypeIIEquiv_genTensorProdLeft_of_ne_zero hfin hI hΛ
    (Nat.cast_ne_zero.mpr (by rw [Fintype.card_prod]; nlinarith)) hA hB

/-- A complex matrix `W` whose Nomura algebra has dimension `≤ 2` is not Hadamard equivalent to
any nontrivial generalized tensor product `Matrix.genTensorProd A B` of complex Hadamard matrices
(`2 ≤ |I|, 2 ≤ |Λ|`). -/
theorem IsHadamard.not_isHadamardEquiv_genTensorProd {n I Λ : Type*} [Fintype n] [DecidableEq n]
    [Fintype I] [DecidableEq I] [Fintype Λ] [DecidableEq Λ] {W : Matrix n n ℂ}
    (hfin : Module.finrank ℂ W.nomuraSubalgebra.toSubmodule ≤ 2) (hI : 2 ≤ Fintype.card I)
    (hΛ : 2 ≤ Fintype.card Λ) {A : Λ → Matrix I I ℂ} {B : I → Matrix Λ Λ ℂ}
    (hA : ∀ α, (A α).IsHadamard) (hB : ∀ j, (B j).IsHadamard) :
    ¬ W.IsHadamardEquiv (Matrix.genTensorProd A B) := fun heq ↦
  IsTypeII.not_isTypeIIEquiv_genTensorProd hfin hI hΛ
    (fun α ↦ (hA α).isTypeII) (fun j ↦ (hB j).isTypeII) heq.isTypeIIEquiv

/-- A complex matrix `W` whose Nomura algebra has dimension `≤ 2` is not Hadamard equivalent to
any nontrivial generalized tensor product `Matrix.genTensorProdLeft A B` of complex Hadamard
matrices (`2 ≤ |I|, 2 ≤ |Λ|`). -/
theorem IsHadamard.not_isHadamardEquiv_genTensorProdLeft {n I Λ : Type*} [Fintype n]
    [DecidableEq n] [Fintype I] [DecidableEq I] [Fintype Λ] [DecidableEq Λ] {W : Matrix n n ℂ}
    (hfin : Module.finrank ℂ W.nomuraSubalgebra.toSubmodule ≤ 2) (hI : 2 ≤ Fintype.card I)
    (hΛ : 2 ≤ Fintype.card Λ) {A : Λ → Matrix I I ℂ} {B : I → Matrix Λ Λ ℂ}
    (hA : ∀ α, (A α).IsHadamard) (hB : ∀ j, (B j).IsHadamard) :
    ¬ W.IsHadamardEquiv (Matrix.genTensorProdLeft A B) := fun heq ↦
  IsTypeII.not_isTypeIIEquiv_genTensorProdLeft hfin hI hΛ
    (fun α ↦ (hA α).isTypeII) (fun j ↦ (hB j).isTypeII) heq.isTypeIIEquiv

end EquivalenceAndTensorObstruction

/-! ### 5. Concrete Primitivity and Imprimitivity Witnesses -/

section Witnesses

private def sylvesterTwoC : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then (-1 : ℂ) else 1

private lemma isHadamard_sylvesterTwoC : sylvesterTwoC.IsHadamard := by
  refine ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [sylvesterTwoC, Unitary.mem_iff],
    ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [sylvesterTwoC, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

/-- Positive witness: the `2 × 2` complex Sylvester Hadamard matrix has a `2`-dimensional Nomura
algebra spanned by `1` and `allOnes (Fin 2) ℂ`. -/
theorem finrank_nomuraSubalgebra_sylvesterTwo_witness :
    let H₂ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then -1 else 1
    Module.finrank ℂ H₂.nomuraSubalgebra.toSubmodule = 2 := by
  intro H₂
  have hT : H₂.IsTypeII := isHadamard_sylvesterTwoC.isTypeII
  have hsym : ∀ M ∈ H₂.nomuraSubalgebra, M.IsSymm := hT.isSymm_of_dotProduct_nomuraVector_ne_zero
    fun b c hbc ↦ by
      rw [hT.dotProduct_nomuraVector_self b c]
      fin_cases b <;> fin_cases c
      · exact absurd rfl hbc
      · simp [H₂]
      · simp [H₂]
      · exact absurd rfl hbc
  have hconn : ∀ p q : Fin 2 × Fin 2, p.1 ≠ p.2 → q.1 ≠ q.2 → H₂.jonesGraph.Reachable p q := by
    intro ⟨a, b⟩ ⟨c, d⟩ hab hcd
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d
    · exact absurd rfl hab
    · exact absurd rfl hab
    · exact absurd rfl hab
    · exact absurd rfl hab
    · exact absurd rfl hcd
    · exact SimpleGraph.Reachable.refl _
    · exact (jonesGraph_adj_swap hT (by decide : (0 : Fin 2) ≠ 1)).reachable
    · exact absurd rfl hcd
    · exact absurd rfl hcd
    · exact (jonesGraph_adj_swap hT (by decide : (1 : Fin 2) ≠ 0)).reachable
    · exact SimpleGraph.Reachable.refl _
    · exact absurd rfl hcd
    · exact absurd rfl hab
    · exact absurd rfl hab
    · exact absurd rfl hab
    · exact absurd rfl hab
  exact hT.finrank_nomuraSubalgebra_eq_two_of_reachable_offDiag (by decide) hsym hconn

/-- Negative primitivity witness: the `4 × 4` non-Kronecker generalized tensor product of
`2 × 2` complex Hadamard matrices has Nomura algebra dimension strictly greater than `2`. -/
theorem two_lt_finrank_nomuraSubalgebra_genTensorProd_finTwo_witness :
    let H₂ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then -1 else 1
    let B₁ : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of fun i j ↦ if j = 0 then 1 else if i = 0 then Complex.I else -Complex.I
    2 < Module.finrank ℂ
      (genTensorProd (fun _ : Fin 2 ↦ H₂)
        (fun j : Fin 2 ↦ if j = 0 then H₂ else B₁)).nomuraSubalgebra.toSubmodule := by
  intro H₂ B₁
  have hB1 : B₁.IsHadamard := by
    refine ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [B₁, Unitary.mem_iff], ?_, ?_⟩ <;>
      ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [B₁, Matrix.mul_apply, Fin.sum_univ_two, Complex.I_mul_I] <;> norm_num
  have hAT : ∀ α : Fin 2, H₂.IsTypeII := fun _ ↦ isHadamard_sylvesterTwoC.isTypeII
  have hBT : ∀ j : Fin 2, (if j = 0 then H₂ else B₁).IsTypeII := fun j ↦ by
    fin_cases j
    · exact isHadamard_sylvesterTwoC.isTypeII
    · exact hB1.isTypeII
  exact two_lt_finrank_of_extra_mem (by decide)
    (IsTypeII.genTensorProd hAT hBT).allOnes_mem_nomuraSubalgebra
    (IsTypeII.genTensorProd_proj_mem_nomuraSubalgebra hAT hBT)
    (genTensorProd_proj_not_mem_span (0 : Fin 2) 1 (by decide) (0 : Fin 2) 1 (by decide))

/-- Obstruction witness: the `2 × 2` complex Sylvester Hadamard matrix is not Hadamard equivalent
to any nontrivial generalized tensor product of complex Hadamard matrices. -/
theorem not_isHadamardEquiv_sylvesterTwo_genTensorProd_witness :
    let H₂ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then -1 else 1
    ∀ {I Λ : Type*} [Fintype I] [DecidableEq I] [Fintype Λ] [DecidableEq Λ],
      2 ≤ Fintype.card I → 2 ≤ Fintype.card Λ →
      ∀ (A : Λ → Matrix I I ℂ) (B : I → Matrix Λ Λ ℂ),
        (∀ α, (A α).IsHadamard) → (∀ j, (B j).IsHadamard) →
        ¬ H₂.IsHadamardEquiv (genTensorProd A B) := by
  intro H₂ I Λ _ _ _ _ hI hΛ A B hA hB
  exact IsHadamard.not_isHadamardEquiv_genTensorProd
    finrank_nomuraSubalgebra_sylvesterTwo_witness.le hI hΛ hA hB

end Witnesses

end Matrix
