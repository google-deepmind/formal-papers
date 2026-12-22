module

public import PaperLib.Analysis.EquiangularTightFrame.Basic
public import PaperLib.Combinatorics.BlockDesign.DifferenceSet
public import Mathlib.Algebra.Algebra.ZMod
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.RingTheory.Trace.Basic

import Mathlib.FieldTheory.Finite.Trace
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import TauCeti.RingTheory.Cyclotomic.Basic
import TauCeti.RingTheory.RootsOfUnity.Orthogonality

/-!
# Abelian Fourier Matrices, Difference-Set ETFs, Paley ETFs, and Chebotarëv's Theorem

Character tables of finite abelian groups, cyclic/product/vector-space/finite-field Fourier
matrices, the equivalence between ETF row-submatrices and abelian difference sets, unitary
modulation orbits and indicator spans, the Paley quadratic-residue ETF with Gauss-sum Gram
entries, and Chebotarëv's theorem for prime-order cyclic Fourier matrices.

## Main declarations

- `Matrix.cyclicFourierMatrix`, `Matrix.piCyclicFourierMatrix`, `Matrix.vecSpaceFourierMatrix`,
  `Matrix.finiteFieldTraceFourierMatrix`, `Matrix.IsAbelianFourierMatrix` (and instances).
- `Matrix.fourierSubmatrix`, `IsAbelianFourierMatrix.isETF_fourierSubmatrix_iff_isDifferenceSet`,
  `IsAbelianFourierMatrix.isETF_params_iff_isDifferenceSet`, `Matrix.fourierModulation`,
  `IsAbelianFourierMatrix.fourierModulationHom`, `Matrix.indicatorFourierMatrix`,
  `IsAbelianFourierMatrix.isTightFrame_indicatorFourierMatrix_span`,
  `IsAbelianFourierMatrix.hasConstantCoherence_indicatorFourierMatrix_span_iff`.
- `Matrix.paleyETF`, `Matrix.paleyTraceSum`, `Matrix.isETF_paleyETF`, `Matrix.paleyETF_gram_apply`,
  `Matrix.det_submatrix_cyclicFourierMatrix_ne_zero`.

## References

* Emily J. King, *$k$-Homogeneous Equiangular Tight Frames*, arXiv:2505.00160 (2025) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open scoped ComplexConjugate InnerProductSpace Kronecker

namespace Matrix

/-! ### Concrete abelian Fourier matrices, submatrices, and modulations -/

section ConcreteFourierMatrices

private lemma pow_zmod_val_eq_pow {m : ℕ} {ζ : ℂ} (hζ : ζ ^ m = 1) (n : ℕ) :
    ζ ^ (n : ZMod m).val = ζ ^ n := by
  rw [ZMod.val_natCast]
  conv_rhs => rw [← Nat.div_add_mod n m, pow_add, pow_mul, hζ, one_pow, one_mul]

private lemma pow_zmod_val_add {m : ℕ} [NeZero m] {ζ : ℂ} (hζ : ζ ^ m = 1) (a b : ZMod m) :
    ζ ^ (a + b).val = ζ ^ a.val * ζ ^ b.val := by
  rw [← show ((a.val + b.val : ℕ) : ZMod m) = a + b by push_cast; simp,
    pow_zmod_val_eq_pow hζ, pow_add]

private lemma pow_zmod_val_mul {m : ℕ} [NeZero m] {ζ : ℂ} (hζ : ζ ^ m = 1) (a b : ZMod m) :
    ζ ^ (a * b).val = ζ ^ (a.val * b.val) := by
  rw [← show ((a.val * b.val : ℕ) : ZMod m) = a * b by push_cast; simp, pow_zmod_val_eq_pow hζ]

private lemma pow_zmod_val_mul_star {m : ℕ} [NeZero m] {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m)
    (a b : ZMod m) : ζ ^ a.val * star (ζ ^ b.val) = ζ ^ (a - b).val := by
  rw [star_pow, Complex.star_def, ← Complex.inv_eq_conj (hζ.norm'_eq_one (NeZero.ne m)), inv_pow,
    ← show ζ ^ (a - b).val * ζ ^ b.val = ζ ^ a.val by
      rw [← pow_zmod_val_add hζ.pow_eq_one, sub_add_cancel],
    mul_inv_cancel_right₀ (pow_ne_zero _ (hζ.ne_zero (NeZero.ne m)))]

/-- The cyclic `m × m` Fourier matrix with `(i, j)`-entry `ζ ^ (i.val * j.val)`. -/
def cyclicFourierMatrix (m : ℕ) (ζ : ℂ) : Matrix (ZMod m) (ZMod m) ℂ :=
  Matrix.of fun i j ↦ ζ ^ (i.val * j.val)

theorem cyclicFourierMatrix_def (m : ℕ) (ζ : ℂ) :
    cyclicFourierMatrix m ζ = Matrix.of fun i j ↦ ζ ^ (i.val * j.val) := rfl

@[simp, grind =] theorem cyclicFourierMatrix_apply (m : ℕ) (ζ : ℂ) (i j : ZMod m) :
    cyclicFourierMatrix m ζ i j = ζ ^ (i.val * j.val) := rfl

/-- The product cyclic Fourier matrix on `∀ r : Fin k, ZMod (m r)`. -/
def piCyclicFourierMatrix {k : ℕ} (m : Fin k → ℕ) (ζ : Fin k → ℂ) :
    Matrix (∀ r, ZMod (m r)) (∀ r, ZMod (m r)) ℂ :=
  Matrix.of fun x y ↦ ∏ r, ζ r ^ ((x r).val * (y r).val)

theorem piCyclicFourierMatrix_def {k : ℕ} (m : Fin k → ℕ) (ζ : Fin k → ℂ) :
    piCyclicFourierMatrix m ζ = Matrix.of fun x y ↦ ∏ r, ζ r ^ ((x r).val * (y r).val) := rfl

@[simp, grind =] theorem piCyclicFourierMatrix_apply {k : ℕ} (m : Fin k → ℕ) (ζ : Fin k → ℂ)
    (x y : ∀ r, ZMod (m r)) :
    piCyclicFourierMatrix m ζ x y = ∏ r, ζ r ^ ((x r).val * (y r).val) := rfl

/-- For `k = 2`, `piCyclicFourierMatrix` is the Kronecker product under `piFinTwoEquiv`. -/
theorem piCyclicFourierMatrix_reindex_finTwo (m : Fin 2 → ℕ) (ζ : Fin 2 → ℂ) :
    Matrix.reindex (piFinTwoEquiv fun r ↦ ZMod (m r)) (piFinTwoEquiv fun r ↦ ZMod (m r))
        (piCyclicFourierMatrix m ζ) =
      cyclicFourierMatrix (m 0) (ζ 0) ⊗ₖ cyclicFourierMatrix (m 1) (ζ 1) := by
  ext ⟨x₀, x₁⟩ ⟨y₀, y₁⟩; simp [Matrix.reindex_apply, Fin.prod_univ_two]

/-- The Fourier matrix on `(Fin s → ZMod p, +)` with `(x, y)`-entry `ζ ^ (dotProduct x y).val`. -/
def vecSpaceFourierMatrix (p s : ℕ) (ζ : ℂ) : Matrix (Fin s → ZMod p) (Fin s → ZMod p) ℂ :=
  Matrix.of fun x y ↦ ζ ^ (dotProduct x y).val

theorem vecSpaceFourierMatrix_def (p s : ℕ) (ζ : ℂ) :
    vecSpaceFourierMatrix p s ζ = Matrix.of fun x y ↦ ζ ^ (dotProduct x y).val := rfl

@[simp, grind =] theorem vecSpaceFourierMatrix_apply (p s : ℕ) (ζ : ℂ) (x y : Fin s → ZMod p) :
    vecSpaceFourierMatrix p s ζ x y = ζ ^ (dotProduct x y).val := rfl

/-- When `NeZero p` and `ζ ^ p = 1`, `vecSpaceFourierMatrix` equals `piCyclicFourierMatrix`. -/
theorem vecSpaceFourierMatrix_eq_piCyclicFourierMatrix {p s : ℕ} [NeZero p] {ζ : ℂ}
    (hζ : ζ ^ p = 1) :
    vecSpaceFourierMatrix p s ζ = piCyclicFourierMatrix (fun _ ↦ p) (fun _ ↦ ζ) := by
  ext x y; simp only [vecSpaceFourierMatrix_apply, piCyclicFourierMatrix_apply]
  rw [← show ((∑ r : Fin s, (x r).val * (y r).val : ℕ) : ZMod p) = dotProduct x y by
      simp [dotProduct, Nat.cast_sum, Nat.cast_mul],
    pow_zmod_val_eq_pow hζ, Finset.prod_pow_eq_pow_sum]

/-- The finite-field trace Fourier matrix on `F` with `(x, y)`-entry
`ζ ^ (Algebra.trace (ZMod (ringChar F)) F (x * y)).val`. -/
noncomputable def finiteFieldTraceFourierMatrix (F : Type*) [Field F] (ζ : ℂ) :
    Matrix F F ℂ :=
  let _ : Algebra (ZMod (ringChar F)) F := @ZMod.algebra F _ (ringChar F) (ringChar.charP F)
  Matrix.of fun x y ↦ ζ ^ (Algebra.trace (ZMod (ringChar F)) F (x * y)).val

theorem finiteFieldTraceFourierMatrix_def (F : Type*) [Field F] (ζ : ℂ) :
    finiteFieldTraceFourierMatrix F ζ =
      let _ : Algebra (ZMod (ringChar F)) F := @ZMod.algebra F _ (ringChar F) (ringChar.charP F)
      Matrix.of fun x y ↦ ζ ^ (Algebra.trace (ZMod (ringChar F)) F (x * y)).val := rfl

theorem finiteFieldTraceFourierMatrix_apply (F : Type*) [Field F]
    [alg : Algebra (ZMod (ringChar F)) F] (ζ : ℂ) (x y : F) :
    finiteFieldTraceFourierMatrix F ζ x y =
      ζ ^ (Algebra.trace (ZMod (ringChar F)) F (x * y)).val := by
  have heq : alg = @ZMod.algebra F _ (ringChar F) (ringChar.charP F) := Subsingleton.elim _ _
  subst heq; rfl

/-- Over `ZMod p` for prime `p` with `ζ ^ p = 1`, `finiteFieldTraceFourierMatrix` equals
`cyclicFourierMatrix p ζ`. -/
theorem finiteFieldTraceFourierMatrix_zmod_eq {p : ℕ} [Fact p.Prime] {ζ : ℂ} (hζ : ζ ^ p = 1) :
    finiteFieldTraceFourierMatrix (ZMod p) ζ = cyclicFourierMatrix p ζ := by
  have hchar : ringChar (ZMod p) = p := ZMod.ringChar_zmod_n p
  have _ : Fact (ringChar (ZMod p)).Prime := ⟨by rw [hchar]; exact Fact.out⟩
  have _ : Algebra (ZMod (ringChar (ZMod p))) (ZMod p) :=
    @ZMod.algebra (ZMod p) _ (ringChar (ZMod p)) (ringChar.charP (ZMod p))
  have hcard : Module.finrank (ZMod (ringChar (ZMod p))) (ZMod p) = 1 :=
    (Nat.pow_right_injective (Fact.out : p.Prime).one_lt (by
      simpa [Nat.card_zmod, pow_one, ← hchar] using
        Module.natCard_eq_pow_finrank (K := ZMod (ringChar (ZMod p))) (V := ZMod p))).symm
  have hcast (z : ZMod (ringChar (ZMod p))) :
      (algebraMap (ZMod (ringChar (ZMod p))) (ZMod p) z).val = z.val := by
    rw [show (algebraMap (ZMod (ringChar (ZMod p))) (ZMod p) z : ZMod p) = ((z.val : ℕ) : ZMod p)
        by conv_lhs => rw [← ZMod.natCast_zmod_val z]; rw [map_natCast],
      ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_lt_of_eq (ZMod.val_lt z) hchar)]
  ext x y; rw [finiteFieldTraceFourierMatrix_apply, cyclicFourierMatrix_apply, ← hcast,
    FiniteField.algebraMap_trace_eq_sum_pow, hcard, Finset.sum_range_one, pow_zero, pow_one,
    pow_zmod_val_mul hζ]

/-- The row-submatrix of `F : Matrix G G ℂ` indexed by rows in `X : Finset G`. -/
def fourierSubmatrix {G : Type*} (F : Matrix G G ℂ) (X : Finset G) : Matrix X G ℂ :=
  F.submatrix Subtype.val id

theorem fourierSubmatrix_def {G : Type*} (F : Matrix G G ℂ) (X : Finset G) :
    fourierSubmatrix F X = F.submatrix Subtype.val id := rfl

@[simp, grind =] theorem fourierSubmatrix_apply {G : Type*} (F : Matrix G G ℂ) (X : Finset G)
    (x : X) (y : G) : fourierSubmatrix F X x y = F x.val y := rfl

/-- The diagonal modulation operator `M_j : Matrix X X ℂ` with diagonal entries `F x.1 j`. -/
def fourierModulation {G : Type*} [DecidableEq G] (F : Matrix G G ℂ) (X : Finset G) (j : G) :
    Matrix X X ℂ := Matrix.diagonal fun x ↦ F x.val j

theorem fourierModulation_def {G : Type*} [DecidableEq G] (F : Matrix G G ℂ) (X : Finset G)
    (j : G) : fourierModulation F X j = Matrix.diagonal fun x ↦ F x.val j := rfl

@[simp, grind =] theorem fourierModulation_apply {G : Type*} [DecidableEq G] (F : Matrix G G ℂ)
    (X : Finset G) (j : G) (x y : X) :
    fourierModulation F X j x y = if x = y then F x.val j else 0 := Matrix.diagonal_apply _ x y

theorem fourierModulation_mulVec_one {G : Type*} [DecidableEq G] (F : Matrix G G ℂ) (X : Finset G)
    (j : G) :
    fourierModulation F X j *ᵥ (fun _ : X ↦ (1 : ℂ)) = fun x : X ↦ fourierSubmatrix F X x j := by
  ext x; simp [fourierModulation_def, Matrix.mulVec_diagonal]

/-- Zeroing out rows outside `X` in `F : Matrix G G ℂ` yields `indicatorFourierMatrix F X`. -/
def indicatorFourierMatrix {G : Type*} [DecidableEq G] (F : Matrix G G ℂ) (X : Finset G) :
    Matrix G G ℂ := Matrix.of fun x y ↦ if x ∈ X then F x y else 0

theorem indicatorFourierMatrix_def {G : Type*} [DecidableEq G] (F : Matrix G G ℂ) (X : Finset G) :
    indicatorFourierMatrix F X = Matrix.of fun x y ↦ if x ∈ X then F x y else 0 := rfl

@[simp, grind =] theorem indicatorFourierMatrix_apply {G : Type*} [DecidableEq G]
    (F : Matrix G G ℂ) (X : Finset G) (x y : G) :
    indicatorFourierMatrix F X x y = if x ∈ X then F x y else 0 := rfl

/-- The indicator-masked Fourier matrix has the same Gram matrix as `fourierSubmatrix F X`. -/
theorem indicatorFourierMatrix_gram_eq {G : Type*} [Fintype G] [DecidableEq G]
    (F : Matrix G G ℂ) (X : Finset G) :
    (indicatorFourierMatrix F X)ᴴ * indicatorFourierMatrix F X =
      (fourierSubmatrix F X)ᴴ * fourierSubmatrix F X := by
  ext y z; simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, indicatorFourierMatrix_apply,
    fourierSubmatrix_apply]
  rw [Finset.sum_congr rfl fun x _ ↦ show star (if x ∈ X then F x y else 0) *
      (if x ∈ X then F x z else 0) = if x ∈ X then star (F x y) * F x z else 0 by
        by_cases hx : x ∈ X <;> simp [hx],
    Finset.sum_ite_mem, Finset.univ_inter, ← Finset.sum_coe_sort X fun x ↦ star (F x y) * F x z]

/-- Modulating the indicator vector `1_X` yields column `j` of `indicatorFourierMatrix F X`. -/
theorem toEuclideanLin_diagonal_indicator {G : Type*} [Fintype G] [DecidableEq G]
    (F : Matrix G G ℂ) (X : Finset G) (j : G) :
    Matrix.toEuclideanLin (Matrix.diagonal fun x ↦ F x j)
        (WithLp.toLp 2 fun x : G ↦ if x ∈ X then (1 : ℂ) else 0) =
      frameCol (indicatorFourierMatrix F X) j := by
  ext x; simp only [Matrix.toLpLin_apply, Matrix.mulVec_diagonal, frameCol_apply,
    indicatorFourierMatrix_apply]; by_cases hx : x ∈ X <;> simp [hx]

private lemma card_filter_sub_zero {G : Type*} [AddCommGroup G] [DecidableEq G] (X : Finset G) :
    ((X ×ˢ X).filter fun p ↦ p.1 - p.2 = 0).card = X.card :=
  Finset.card_bij (fun p _ ↦ p.1) (fun _ hp ↦ (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1)
    (fun _ hp₁ _ hp₂ h ↦ Prod.ext h ((sub_eq_zero.mp (Finset.mem_filter.mp hp₁).2).symm.trans
      (h.trans (sub_eq_zero.mp (Finset.mem_filter.mp hp₂).2))))
    (fun x hx ↦ ⟨(x, x), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hx⟩, sub_self x⟩, rfl⟩)

private lemma card_filter_sub_le {G : Type*} [AddCommGroup G] [DecidableEq G] (X : Finset G)
    (g : G) : ((X ×ˢ X).filter fun p ↦ p.1 - p.2 = g).card ≤ X.card :=
  Finset.card_le_card_of_injOn Prod.fst
    (fun _ hp ↦ (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1) fun p₁ hp₁ _ hp₂ h ↦
      Prod.ext h ((sub_right_inj (a := p₁.1)).mp
        ((Finset.mem_filter.mp hp₁).2.trans (h ▸ (Finset.mem_filter.mp hp₂).2.symm)))

end ConcreteFourierMatrices

/-! ### Abstract abelian Fourier matrices, difference-set ETFs, and modulation orbits -/

section AbstractFourier

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- An abelian Fourier matrix on `(G, +)` is a multiplicative bicharacter satisfying
row orthogonality `F * Fᴴ = (Fintype.card G : ℂ) • 1`. -/
def IsAbelianFourierMatrix (F : Matrix G G ℂ) : Prop :=
  (∀ x y z, F x (y + z) = F x y * F x z) ∧ (∀ x y z, F (x + y) z = F x z * F y z) ∧
    F * Fᴴ = (Fintype.card G : ℂ) • (1 : Matrix G G ℂ)

theorem isAbelianFourierMatrix_def (F : Matrix G G ℂ) :
    IsAbelianFourierMatrix F = ((∀ x y z, F x (y + z) = F x y * F x z) ∧
      (∀ x y z, F (x + y) z = F x z * F y z) ∧
      F * Fᴴ = (Fintype.card G : ℂ) • (1 : Matrix G G ℂ)) := rfl

theorem isAbelianFourierMatrix_iff {F : Matrix G G ℂ} :
    IsAbelianFourierMatrix F ↔ (∀ x y z, F x (y + z) = F x y * F x z) ∧
      (∀ x y z, F (x + y) z = F x z * F y z) ∧
      F * Fᴴ = (Fintype.card G : ℂ) • (1 : Matrix G G ℂ) := Iff.rfl

namespace IsAbelianFourierMatrix

variable {F : Matrix G G ℂ} (hF : IsAbelianFourierMatrix F)
include hF

theorem map_add_right (x y z : G) : F x (y + z) = F x y * F x z := hF.1 x y z

theorem map_add_left (x y z : G) : F (x + y) z = F x z * F y z := hF.2.1 x y z

theorem mul_conjTranspose : F * Fᴴ = (Fintype.card G : ℂ) • (1 : Matrix G G ℂ) := hF.2.2

/-- Column orthogonality `Fᴴ * F = (Fintype.card G : ℂ) • 1`. -/
theorem conjTranspose_mul : Fᴴ * F = (Fintype.card G : ℂ) • (1 : Matrix G G ℂ) := by
  have hne : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hleft := mul_eq_one_comm.mp (show F * ((Fintype.card G : ℂ)⁻¹ • Fᴴ) = 1 by
    rw [Matrix.mul_smul, hF.mul_conjTranspose, smul_smul, inv_mul_cancel₀ hne, one_smul])
  rw [Matrix.smul_mul] at hleft
  rw [← one_smul ℂ (Fᴴ * F), ← mul_inv_cancel₀ hne, mul_smul, hleft]

theorem apply_zero_right (x : G) : F x 0 = 1 := by
  have hdiag : ∑ y : G, F x y * star (F x y) = (Fintype.card G : ℂ) := by
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using
      congrFun (congrFun hF.mul_conjTranspose x) x
  obtain ⟨y, _, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (hdiag ▸ Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  exact mul_right_cancel₀ (left_ne_zero_of_mul hy)
    (by rw [← hF.map_add_right x 0 y, zero_add, one_mul])

private theorem apply_nsmul_right (x y : G) (n : ℕ) : F x (n • y) = F x y ^ n := by
  induction n with
  | zero => simp [hF.apply_zero_right]
  | succ n ih => rw [succ_nsmul, hF.map_add_right, ih, pow_succ]

theorem pow_card_eq_one (x y : G) : F x y ^ Fintype.card G = 1 := by
  rw [← hF.apply_nsmul_right, card_nsmul_eq_zero, hF.apply_zero_right]

theorem apply_ne_zero (x y : G) : F x y ≠ 0 := fun h0 ↦ zero_ne_one <| by
  have hp := hF.pow_card_eq_one x y; rwa [h0, zero_pow Fintype.card_ne_zero] at hp

theorem apply_zero_left (y : G) : F 0 y = 1 :=
  mul_right_cancel₀ (hF.apply_ne_zero 0 y) (by rw [← hF.map_add_left 0 0 y, zero_add, one_mul])

theorem norm_apply (x y : G) : ‖F x y‖ = 1 :=
  Complex.norm_eq_one_of_pow_eq_one (hF.pow_card_eq_one x y) Fintype.card_ne_zero

theorem star_apply_eq_neg_right (x y : G) : star (F x y) = F x (-y) :=
  mul_left_cancel₀ (hF.apply_ne_zero x y) <| by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hF.norm_apply, one_pow,
      Complex.ofReal_one, ← hF.map_add_right, add_neg_cancel, hF.apply_zero_right]

theorem star_apply_eq_neg_left (x y : G) : star (F x y) = F (-x) y :=
  mul_left_cancel₀ (hF.apply_ne_zero x y) <| by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hF.norm_apply, one_pow,
      Complex.ofReal_one, ← hF.map_add_left, add_neg_cancel, hF.apply_zero_left]

theorem map_sub_right (x y z : G) : F x (y - z) = F x y * star (F x z) := by
  rw [sub_eq_add_neg, hF.map_add_right, hF.star_apply_eq_neg_right]

theorem map_sub_left (x y z : G) : F (x - y) z = F x z * star (F y z) := by
  rw [sub_eq_add_neg, hF.map_add_left, hF.star_apply_eq_neg_left]

theorem sum_row_eq_ite (x : G) :
    ∑ y : G, F x y = if x = 0 then (Fintype.card G : ℂ) else 0 := by
  simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, hF.apply_zero_left, Matrix.one_apply] using
    congrFun (congrFun hF.mul_conjTranspose x) 0

theorem sum_col_eq_ite (y : G) :
    ∑ x : G, F x y = if y = 0 then (Fintype.card G : ℂ) else 0 := by
  simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, hF.apply_zero_right, Matrix.one_apply,
    eq_comm] using congrFun (congrFun hF.conjTranspose_mul 0) y

theorem sum_mul_star_row (x₁ x₂ : G) :
    ∑ y : G, F x₁ y * star (F x₂ y) = if x₁ = x₂ then (Fintype.card G : ℂ) else 0 := by
  simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using
    congrFun (congrFun hF.mul_conjTranspose x₁) x₂

theorem sum_star_col_mul (y₁ y₂ : G) :
    ∑ x : G, star (F x y₁) * F x y₂ = if y₁ = y₂ then (Fintype.card G : ℂ) else 0 := by
  simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using
    congrFun (congrFun hF.conjTranspose_mul y₁) y₂

private lemma sum_erase_zero_col {y : G} (hy : y ≠ 0) :
    ∑ x ∈ Finset.univ.erase (0 : G), F x y = -1 := by
  have htot := hF.sum_col_eq_ite y
  rw [ite_eq_right_iff.mpr fun h ↦ (hy h).elim,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : G)), hF.apply_zero_left] at htot
  exact eq_neg_of_add_eq_zero_right htot

private lemma sum_erase_zero_star_row {x : G} (hx : x ≠ 0) :
    ∑ y ∈ Finset.univ.erase (0 : G), star (F x y) = -1 := by
  have htot := congrArg star (hF.sum_row_eq_ite x)
  rw [ite_eq_right_iff.mpr fun h ↦ (hx h).elim, star_zero, star_sum,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : G)),
    hF.apply_zero_right, star_one] at htot
  exact eq_neg_of_add_eq_zero_right htot

/-- Row `x` of `F` bundled as an `AddChar G ℂ`. -/
def rowAddChar (x : G) : AddChar G ℂ where
  toFun := F x
  map_zero_eq_one' := hF.apply_zero_right x
  map_add_eq_mul' := hF.map_add_right x

@[simp, grind =] theorem rowAddChar_apply (x y : G) : hF.rowAddChar x y = F x y := rfl

/-- Every row-submatrix of an abelian Fourier matrix is a `|G|`-tight frame matrix. -/
theorem isTightFrameMatrix_fourierSubmatrix (X : Finset G) :
    IsTightFrameMatrix (fourierSubmatrix F X) (Fintype.card G) := by
  refine ⟨Nat.cast_pos.mpr Fintype.card_pos, ?_⟩
  ext x₁ x₂; simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, fourierSubmatrix_apply,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, hF.sum_mul_star_row x₁.val x₂.val]
  by_cases h : x₁ = x₂
  · subst h; simp
  · simp [h, show x₁.val ≠ x₂.val from fun hval ↦ h (Subtype.ext hval)]

theorem norm_frameCol_sq_fourierSubmatrix (X : Finset G) (j : G) :
    ‖frameCol (fourierSubmatrix F X) j‖ ^ 2 = (X.card : ℝ) := by
  simp [EuclideanSpace.norm_sq_eq, hF.norm_apply]

private lemma eq_card_of_isETF_fourierSubmatrix {X : Finset G} (hX : X.Nonempty) {A b a : ℝ}
    (hETF : IsETF (fourierSubmatrix F X) A b a) : A = Fintype.card G ∧ b = X.card := by
  obtain ⟨x₀, hx₀⟩ := hX
  refine ⟨?_, by rw [← hF.norm_frameCol_sq_fourierSubmatrix X 0, hETF.2.norm_frameCol_sq 0]⟩
  have h1 := congrFun (congrFun hETF.1.2 ⟨x₀, hx₀⟩) ⟨x₀, hx₀⟩
  have h2 := congrFun (congrFun (hF.isTightFrameMatrix_fourierSubmatrix X).2 ⟨x₀, hx₀⟩) ⟨x₀, hx₀⟩
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h1 h2
  exact Complex.ofReal_inj.mp (h1.symm.trans h2)

/-- Column inner products of `fourierSubmatrix F X` express as character sums over `X`. -/
theorem inner_frameCol_fourierSubmatrix (X : Finset G) (y z : G) :
    ⟪frameCol (fourierSubmatrix F X) y, frameCol (fourierSubmatrix F X) z⟫_ℂ =
      ∑ x ∈ X, F x (z - y) := by
  rw [inner_frameCol_eq_conjTranspose_mul]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, fourierSubmatrix_apply]
  rw [Finset.sum_coe_sort X fun x ↦ star (F x y) * F x z]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [hF.star_apply_eq_neg_right, ← hF.map_add_right, neg_add_eq_sub]

/-- Squared inner-product norms of `fourierSubmatrix F X` expand as the Fourier transform of the
difference multiplicity function. -/
theorem norm_sq_inner_frameCol_fourierSubmatrix (X : Finset G) (y z : G) :
    ((‖⟪frameCol (fourierSubmatrix F X) y, frameCol (fourierSubmatrix F X) z⟫_ℂ‖ ^ 2 : ℝ) : ℂ) =
      ∑ g : G, (((X ×ˢ X).filter fun p ↦ p.1 - p.2 = g).card : ℂ) * F g (z - y) := by
  rw [hF.inner_frameCol_fourierSubmatrix, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj,
    ← Complex.star_def, star_sum, Finset.sum_mul]
  simp_rw [Finset.mul_sum, hF.star_apply_eq_neg_left, ← hF.map_add_left, ← sub_eq_add_neg]
  rw [← Finset.sum_product',
    ← Finset.sum_fiberwise (X ×ˢ X) (fun p ↦ p.1 - p.2) fun p ↦ F (p.1 - p.2) (z - y)]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [Finset.sum_congr rfl fun _ hp ↦ by rw [(Finset.mem_filter.mp hp).2],
      Finset.sum_const, nsmul_eq_mul]

/-- Forward difference-set ETF theorem: a nonempty `(v, k, l)`-difference set yields a
`(v, k, √(k - l))`-ETF. -/
theorem isETF_fourierSubmatrix_of_isDifferenceSet {X : Finset G} (hX : X.Nonempty)
    {l : ℕ} (hD : X.IsDifferenceSet (Fintype.card G) X.card l) :
    IsETF (fourierSubmatrix F X) (Fintype.card G) X.card (√((X.card : ℝ) - l)) := by
  refine ⟨hF.isTightFrameMatrix_fourierSubmatrix X, ⟨Nat.cast_pos.mpr hX.card_pos,
    Real.sqrt_nonneg _, hF.norm_frameCol_sq_fourierSubmatrix X, fun y z hyz ↦ ?_⟩⟩
  have hsq : ((‖⟪frameCol (fourierSubmatrix F X) y, frameCol (fourierSubmatrix F X) z⟫_ℂ‖ ^ 2 :
      ℝ) : ℂ) = (((X.card : ℝ) - l : ℝ) : ℂ) := by
    rw [hF.norm_sq_inner_frameCol_fourierSubmatrix,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : G)), card_filter_sub_zero,
      hF.apply_zero_left, mul_one,
      Finset.sum_congr rfl fun _ hg ↦ by rw [hD.card_filter_sub_eq (Finset.mem_erase.mp hg).1],
      ← Finset.mul_sum, hF.sum_erase_zero_col (sub_ne_zero.mpr hyz.symm)]; push_cast; ring
  rw [← Real.sqrt_sq (norm_nonneg _), Complex.ofReal_inj.mp hsq]

/-- Reverse difference-set ETF theorem: when `1 < Fintype.card G`, any ETF row-submatrix of `F`
arises from a difference set `X` with `A = |G|`, `b = #X`, and `a = √(#X - l)`. -/
theorem isDifferenceSet_of_isETF_fourierSubmatrix {X : Finset G} (hv : 1 < Fintype.card G)
    {A b a : ℝ} (hETF : IsETF (fourierSubmatrix F X) A b a) :
    A = Fintype.card G ∧ b = X.card ∧
      ∃ l ≤ X.card, X.IsDifferenceSet (Fintype.card G) X.card l ∧ a = √((X.card : ℝ) - l) := by
  have hkpos : 0 < X.card := by
    have hcol := hF.norm_frameCol_sq_fourierSubmatrix X 0; rw [hETF.2.norm_frameCol_sq 0] at hcol
    exact_mod_cast (hcol ▸ hETF.2.sq_norm_pos : (0 : ℝ) < X.card)
  obtain ⟨hA, hb⟩ := hF.eq_card_of_isETF_fourierSubmatrix (Finset.card_pos.mp hkpos) hETF
  refine ⟨hA, hb, ?_⟩
  have hinv (d : G) (hd : d ≠ 0) :
      (Fintype.card G : ℝ) * (((X ×ˢ X).filter fun p ↦ p.1 - p.2 = d).card : ℝ) =
        (X.card : ℝ) ^ 2 - a ^ 2 := by
    have hfourier :
        ∑ w : G, ((‖⟪frameCol (fourierSubmatrix F X) 0,
            frameCol (fourierSubmatrix F X) w⟫_ℂ‖ ^ 2 : ℝ) : ℂ) * star (F d w) =
          (Fintype.card G : ℂ) * (((X ×ˢ X).filter fun p ↦ p.1 - p.2 = d).card : ℂ) := by
      simp_rw [hF.norm_sq_inner_frameCol_fourierSubmatrix, sub_zero, Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum, hF.sum_mul_star_row]
      rw [Finset.sum_eq_single d (fun _ _ h ↦ by simp [h]) (by simp)]; simp [mul_comm]
    have heval :
        ∑ w : G, ((‖⟪frameCol (fourierSubmatrix F X) 0,
            frameCol (fourierSubmatrix F X) w⟫_ℂ‖ ^ 2 : ℝ) : ℂ) * star (F d w) =
          (X.card : ℂ) ^ 2 - (a : ℂ) ^ 2 := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : G)),
        inner_self_eq_norm_sq_to_K, hF.apply_zero_right, star_one, mul_one, norm_pow,
        RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _), hF.norm_frameCol_sq_fourierSubmatrix,
        Finset.sum_congr rfl fun _ hw ↦ by
          rw [hETF.2.norm_inner_frameCol_of_ne (Finset.ne_of_mem_erase hw).symm],
        ← Finset.mul_sum, hF.sum_erase_zero_star_row hd]; push_cast; ring
    exact Complex.ofReal_inj.mp (by simpa using hfourier.symm.trans heval)
  obtain ⟨d₀, hd₀⟩ := Fintype.exists_ne_of_one_lt_card hv 0
  set l := ((X ×ˢ X).filter fun p ↦ p.1 - p.2 = d₀).card
  have hD : X.IsDifferenceSet (Fintype.card G) X.card l := ⟨rfl, rfl, fun d hd ↦ by
    exact_mod_cast mul_left_cancel₀ (Nat.cast_pos.mpr Fintype.card_pos).ne'
      ((hinv d hd).trans (hinv d₀ hd₀).symm)⟩
  have hmul : (X.card : ℝ) * (X.card - 1) = l * (Fintype.card G - 1) := by
    have hcast : ((X.card * (X.card - 1) : ℕ) : ℝ) = ((l * (Fintype.card G - 1) : ℕ) : ℝ) :=
      congrArg Nat.cast hD.mul_sub_one_eq
    push_cast [show 1 ≤ X.card from hkpos, hv.le] at hcast; exact hcast
  exact ⟨l, card_filter_sub_le X d₀, hD, by
    rw [← show a ^ 2 = (X.card : ℝ) - l by linarith [hinv d₀ hd₀],
      Real.sqrt_sq hETF.2.coherence_nonneg]⟩

/-- Equivalence between difference sets in `(G, +)` and ETF row-submatrices of `F`. -/
theorem isETF_fourierSubmatrix_iff_isDifferenceSet {X : Finset G} (hX : X.Nonempty) :
    (∃ a, IsETF (fourierSubmatrix F X) (Fintype.card G) X.card a) ↔
      ∃ l, X.IsDifferenceSet (Fintype.card G) X.card l := by
  by_cases hv : 1 < Fintype.card G
  · refine ⟨fun ⟨a, ha⟩ ↦ ?_, fun ⟨l, hD⟩ ↦ ⟨_, hF.isETF_fourierSubmatrix_of_isDifferenceSet hX hD⟩⟩
    obtain ⟨_, _, l, _, hD, _⟩ := hF.isDifferenceSet_of_isETF_fourierSubmatrix hv ha; exact ⟨l, hD⟩
  · have hsub : Subsingleton G := Fintype.card_le_one_iff_subsingleton.mp (not_lt.mp hv)
    refine ⟨fun _ ↦ ⟨0, rfl, rfl, fun d hd ↦ (hd (Subsingleton.elim d 0)).elim⟩, fun _ ↦
      ⟨0, hF.isTightFrameMatrix_fourierSubmatrix X, ⟨Nat.cast_pos.mpr hX.card_pos, le_rfl,
        hF.norm_frameCol_sq_fourierSubmatrix X, fun y z hyz ↦ (hyz (Subsingleton.elim y z)).elim⟩⟩⟩

/-- Parameter-free equivalence: `fourierSubmatrix F X` is an ETF for some `(A, b, a)` iff `X` is a
difference set (when `X.Nonempty`). -/
theorem isETF_params_iff_isDifferenceSet {X : Finset G} (hX : X.Nonempty) :
    (∃ A b a, IsETF (fourierSubmatrix F X) A b a) ↔
      ∃ l, X.IsDifferenceSet (Fintype.card G) X.card l := by
  rw [← hF.isETF_fourierSubmatrix_iff_isDifferenceSet hX]
  refine ⟨fun ⟨A, b, a, hETF⟩ ↦ ?_, fun ⟨a, ha⟩ ↦ ⟨Fintype.card G, X.card, a, ha⟩⟩
  obtain ⟨hA, hb⟩ := hF.eq_card_of_isETF_fourierSubmatrix hX hETF; exact ⟨a, hA ▸ hb ▸ hETF⟩

theorem fourierModulation_zero (X : Finset G) : fourierModulation F X 0 = 1 := by
  ext x y; simp [Matrix.one_apply, hF.apply_zero_right]

theorem fourierModulation_add (X : Finset G) (j k : G) :
    fourierModulation F X (j + k) = fourierModulation F X j * fourierModulation F X k := by
  simp only [fourierModulation_def, Matrix.diagonal_mul_diagonal]
  congr 1; ext x; exact hF.map_add_right x.val j k

theorem fourierModulation_neg (X : Finset G) (j : G) :
    fourierModulation F X (-j) = (fourierModulation F X j)ᴴ := by
  ext x y; by_cases hxy : x = y
  · subst hxy; simp [hF.star_apply_eq_neg_right]
  · simp [hxy, Ne.symm hxy]

/-- Every modulation matrix `fourierModulation F X j` is unitary. -/
theorem fourierModulation_mem_unitaryGroup (X : Finset G) (j : G) :
    fourierModulation F X j ∈ Matrix.unitaryGroup X ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  change fourierModulation F X j * (fourierModulation F X j)ᴴ = 1
  rw [← hF.fourierModulation_neg, ← hF.fourierModulation_add, add_neg_cancel,
    hF.fourierModulation_zero]

/-- The unitary representation `Multiplicative G →* Matrix.unitaryGroup X ℂ` of modulations. -/
def fourierModulationHom (X : Finset G) : Multiplicative G →* Matrix.unitaryGroup X ℂ where
  toFun j := ⟨fourierModulation F X j.toAdd, hF.fourierModulation_mem_unitaryGroup X j.toAdd⟩
  map_one' := Subtype.ext (hF.fourierModulation_zero X)
  map_mul' j k := Subtype.ext (hF.fourierModulation_add X j.toAdd k.toAdd)

@[simp, grind =] theorem coe_fourierModulationHom_apply (X : Finset G) (j : G) :
    (hF.fourierModulationHom X (Multiplicative.ofAdd j) : Matrix X X ℂ) =
      fourierModulation F X j := rfl

/-- Applying `fourierModulation F X j` to `frameCol (fourierSubmatrix F X) k` yields column
`j + k`. -/
theorem toEuclideanLin_fourierModulation_frameCol (X : Finset G) (j k : G) :
    Matrix.toEuclideanLin (fourierModulation F X j) (frameCol (fourierSubmatrix F X) k) =
      frameCol (fourierSubmatrix F X) (j + k) := by
  ext x; change (fourierModulation F X j *ᵥ fun y : X ↦ F y.val k) x = F x.val (j + k)
  rw [fourierModulation_def, Matrix.mulVec_diagonal, hF.map_add_right]

/-- The modulated indicator orbit is a `(Fintype.card G)`-tight frame for its span. -/
theorem isTightFrame_indicatorFourierMatrix_span (X : Finset G) :
    InnerProductSpace.IsTightFrame ℂ
      (fun j : G ↦ (⟨frameCol (indicatorFourierMatrix F X) j,
        Submodule.subset_span ⟨j, rfl⟩⟩ :
          Submodule.span ℂ (Set.range (frameCol (indicatorFourierMatrix F X)))))
      (Fintype.card G) := by
  rw [InnerProductSpace.isTightFrame_iff, InnerProductSpace.isHilbertFrame_iff]
  refine ⟨Nat.cast_pos.mpr Fintype.card_pos, le_rfl, fun v ↦ ?_⟩
  let r : EuclideanSpace ℂ X := WithLp.toLp 2 fun x : X ↦ v.val x.val
  have hv_supp : ∀ x ∉ X, v.val x = 0 :=
    (show ∀ u ∈ Submodule.span ℂ (Set.range (frameCol (indicatorFourierMatrix F X))),
        ∀ x ∉ X, u x = 0 from fun u hu ↦ by
      induction hu using Submodule.span_induction with
      | mem _ h => rcases h with ⟨j, rfl⟩; intro _ hx; simp [hx]
      | zero => intro _ _; rfl
      | add _ _ _ _ ih1 ih2 => intro x hx; simp [ih1 x hx, ih2 x hx]
      | smul _ _ _ ih => intro x hx; simp [ih x hx]) v.val v.property
  have htight := isTightFrame_frameCol_iff_isTightFrameMatrix.mpr
    (hF.isTightFrameMatrix_fourierSubmatrix X)
  rw [InnerProductSpace.isTightFrame_iff, InnerProductSpace.isHilbertFrame_iff] at htight
  have htsum := le_antisymm (htight.2.2 r).2.2 (htight.2.2 r).2.1
  rw [tsum_fintype] at htsum
  have hin (j : G) :
      ⟪frameCol (indicatorFourierMatrix F X) j, v.val⟫_ℂ =
        ⟪frameCol (fourierSubmatrix F X) j, r⟫_ℂ := by
    simp only [r, PiLp.inner_apply, RCLike.inner_apply, frameCol_apply,
      indicatorFourierMatrix_apply, fourierSubmatrix_apply]
    rw [Finset.sum_congr rfl fun x _ ↦ show v.val x * (starRingEnd ℂ) (if x ∈ X then F x j else 0) =
        if x ∈ X then v.val x * (starRingEnd ℂ) (F x j) else 0 by by_cases hx : x ∈ X <;> simp [hx],
      Finset.sum_ite_mem, Finset.univ_inter]
    exact (Finset.sum_coe_sort X fun x ↦ v.val x * (starRingEnd ℂ) (F x j)).symm
  have hnorm : ‖r‖ ^ 2 = ‖v‖ ^ 2 := by
    change ‖r‖ ^ 2 = ‖v.val‖ ^ 2
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Finset.sum_coe_sort X fun x ↦ ‖v.val x‖ ^ 2]
    exact Finset.sum_subset (Finset.subset_univ X) fun x _ hx ↦ by
      rw [hv_supp x hx, norm_zero, zero_pow two_ne_zero]
  have hsum_eq : ∑ j : G, ‖⟪frameCol (indicatorFourierMatrix F X) j, v.val⟫_ℂ‖ ^ 2 =
      (Fintype.card G : ℝ) * ‖v‖ ^ 2 := by simp_rw [hin]; rw [htsum, hnorm]
  exact ⟨Summable.of_finite, by rw [tsum_fintype]; exact hsum_eq.ge,
    by rw [tsum_fintype]; exact hsum_eq.le⟩

/-- The modulated indicator orbit has constant coherence iff `X` is a difference set. -/
theorem hasConstantCoherence_indicatorFourierMatrix_span_iff {X : Finset G} (hX : X.Nonempty) :
    (∃ a, InnerProductSpace.HasConstantCoherence ℂ
      (fun j : G ↦ (⟨frameCol (indicatorFourierMatrix F X) j,
        Submodule.subset_span ⟨j, rfl⟩⟩ :
          Submodule.span ℂ (Set.range (frameCol (indicatorFourierMatrix F X))))) a) ↔
      ∃ l, X.IsDifferenceSet (Fintype.card G) X.card l := by
  rw [← hF.isETF_fourierSubmatrix_iff_isDifferenceSet hX]
  refine exists_congr fun a ↦ ?_
  have hinner (j k : G) :
      ⟪frameCol (indicatorFourierMatrix F X) j, frameCol (indicatorFourierMatrix F X) k⟫_ℂ =
        ⟪frameCol (fourierSubmatrix F X) j, frameCol (fourierSubmatrix F X) k⟫_ℂ := by
    rw [inner_frameCol_eq_conjTranspose_mul, inner_frameCol_eq_conjTranspose_mul,
      indicatorFourierMatrix_gram_eq]
  simp only [InnerProductSpace.hasConstantCoherence_iff, isETF_iff, isEquiangular_iff,
    hF.isTightFrameMatrix_fourierSubmatrix, true_and, Nat.cast_pos.mpr hX.card_pos,
    hF.norm_frameCol_sq_fourierSubmatrix, Submodule.coe_inner, hinner, forall_const]

end IsAbelianFourierMatrix

/-- `cyclicFourierMatrix m ζ` is an abelian Fourier matrix when `IsPrimitiveRoot ζ m`. -/
theorem isAbelianFourierMatrix_cyclicFourierMatrix {m : ℕ} [NeZero m] {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ m) : IsAbelianFourierMatrix (cyclicFourierMatrix m ζ) := by
  refine ⟨fun x y z ↦ ?_, fun x y z ↦ ?_, ?_⟩
  · simp only [cyclicFourierMatrix_apply, ← pow_zmod_val_mul hζ.pow_eq_one, mul_add,
      pow_zmod_val_add hζ.pow_eq_one]
  · simp only [cyclicFourierMatrix_apply, ← pow_zmod_val_mul hζ.pow_eq_one, add_mul,
      pow_zmod_val_add hζ.pow_eq_one]
  · ext x y; simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, cyclicFourierMatrix_apply,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, ZMod.card]
    simp_rw [← pow_zmod_val_mul hζ.pow_eq_one, pow_zmod_val_mul_star hζ, ← sub_mul,
      pow_zmod_val_mul hζ.pow_eq_one, pow_mul]
    rw [show (∑ z : ZMod m, (ζ ^ (x - y).val) ^ z.val) = ∑ a : Fin m, (ζ ^ (x - y).val) ^ (a : ℕ)
        by cases m with | zero => exact (NeZero.ne 0 rfl).elim | succ n => rfl,
      hζ.sum_pow_pow_eq]
    by_cases hxy : x = y
    · subst hxy; simp
    · simp [hxy, Nat.not_dvd_of_pos_of_lt
        (Nat.pos_of_ne_zero fun h0 ↦ hxy (sub_eq_zero.mp ((ZMod.val_eq_zero _).mp h0)))
        (ZMod.val_lt _)]

/-- `piCyclicFourierMatrix m ζ` is an abelian Fourier matrix for primitive roots `ζ r`. -/
theorem isAbelianFourierMatrix_piCyclicFourierMatrix {k : ℕ} {m : Fin k → ℕ}
    [∀ r, NeZero (m r)] {ζ : Fin k → ℂ} (hζ : ∀ r, IsPrimitiveRoot (ζ r) (m r)) :
    IsAbelianFourierMatrix (piCyclicFourierMatrix m ζ) := by
  have hcyc (r : Fin k) := isAbelianFourierMatrix_cyclicFourierMatrix (hζ r)
  refine ⟨fun x y z ↦ ?_, fun x y z ↦ ?_, ?_⟩
  · simp only [piCyclicFourierMatrix_apply, Pi.add_apply, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun r _ ↦ (hcyc r).map_add_right (x r) (y r) (z r)
  · simp only [piCyclicFourierMatrix_apply, Pi.add_apply, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun r _ ↦ (hcyc r).map_add_left (x r) (y r) (z r)
  · ext x y; simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, piCyclicFourierMatrix_apply,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fintype.card_pi, ZMod.card]
    let g : ∀ r : Fin k, ZMod (m r) → ℂ := fun r zr ↦
      cyclicFourierMatrix (m r) (ζ r) (x r) zr * star (cyclicFourierMatrix (m r) (ζ r) (y r) zr)
    rw [show (∑ z : ∀ r, ZMod (m r),
          (∏ r, ζ r ^ ((x r).val * (z r).val)) * star (∏ r, ζ r ^ ((y r).val * (z r).val))) =
        ∑ z : ∀ r, ZMod (m r), ∏ r, g r (z r) from
        Finset.sum_congr rfl fun _ _ ↦ by rw [star_prod, ← Finset.prod_mul_distrib]; rfl,
      ← Fintype.prod_sum, Finset.prod_congr rfl fun r _ ↦ by
        simpa [g, ZMod.card] using (hcyc r).sum_mul_star_row (x r) (y r)]
    by_cases hxy : x = y
    · subst hxy; simp [Nat.cast_prod]
    · obtain ⟨r₀, hr₀⟩ : ∃ r, x r ≠ y r := by
        by_contra hall; push Not at hall; exact hxy (funext hall)
      rw [ite_eq_right_iff.mpr fun h ↦ (hxy h).elim, mul_zero]
      exact Finset.prod_eq_zero (Finset.mem_univ r₀) (by simp [hr₀])

/-- `vecSpaceFourierMatrix p s ζ` is an abelian Fourier matrix when `IsPrimitiveRoot ζ p`. -/
theorem isAbelianFourierMatrix_vecSpaceFourierMatrix {p s : ℕ} [NeZero p] {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ p) : IsAbelianFourierMatrix (vecSpaceFourierMatrix p s ζ) := by
  rw [vecSpaceFourierMatrix_eq_piCyclicFourierMatrix hζ.pow_eq_one]
  exact isAbelianFourierMatrix_piCyclicFourierMatrix (fun _ ↦ hζ)

/-- `finiteFieldTraceFourierMatrix F ζ` is an abelian Fourier matrix for a finite field `F` and
primitive `(ringChar F)`-th root of unity `ζ`. -/
theorem isAbelianFourierMatrix_finiteFieldTraceFourierMatrix {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (ringChar F)) :
    IsAbelianFourierMatrix (finiteFieldTraceFourierMatrix F ζ) := by
  have hp : Fact (ringChar F).Prime := ⟨CharP.char_is_prime F _⟩
  have _ : NeZero (ringChar F) := ⟨hp.out.ne_zero⟩
  have _ : Algebra (ZMod (ringChar F)) F := @ZMod.algebra F _ (ringChar F) (ringChar.charP F)
  refine ⟨fun x y z ↦ ?_, fun x y z ↦ ?_, ?_⟩
  · simp only [finiteFieldTraceFourierMatrix_apply, mul_add, map_add,
      pow_zmod_val_add hζ.pow_eq_one]
  · simp only [finiteFieldTraceFourierMatrix_apply, add_mul, map_add,
      pow_zmod_val_add hζ.pow_eq_one]
  · ext x y; simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, finiteFieldTraceFourierMatrix_apply]
    simp_rw [pow_zmod_val_mul_star hζ, ← map_sub, ← sub_mul]
    by_cases hxy : x = y
    · subst hxy; simp
    · simp only [hxy, ↓reduceIte, mul_zero]
      obtain ⟨b, hb⟩ := FiniteField.trace_to_zmod_nondegenerate F (sub_ne_zero.mpr hxy)
      let ψ : F → ℂ := fun z ↦ ζ ^ (Algebra.trace (ZMod (ringChar F)) F ((x - y) * z)).val
      have hshift : ψ b * ∑ z : F, ψ z = ∑ z : F, ψ z := by
        rw [Finset.mul_sum, show ∑ z : F, ψ b * ψ z = ∑ z : F, ψ (b + z) from
          Finset.sum_congr rfl fun _ _ ↦ by
            simp only [ψ, mul_add, map_add, pow_zmod_val_add hζ.pow_eq_one]]
        exact Fintype.sum_bijective (b + ·) (AddGroup.addLeft_bijective b) _ _ fun _ ↦ rfl
      exact eq_zero_of_mul_eq_self_left (fun h1 ↦ Nat.not_dvd_of_pos_of_lt
        (Nat.pos_of_ne_zero fun h0 ↦ hb ((ZMod.val_eq_zero _).mp h0)) (ZMod.val_lt _)
        ((hζ.pow_eq_one_iff_dvd _).mp h1)) hshift

end AbstractFourier

/-! ### Paley quadratic-residue ETF construction and explicit Gauss-sum Gram entries -/

section PaleyETF

variable (F : Type*) [Field F] [Fintype F] [DecidableEq F]

/-- The Paley ETF matrix restricting `finiteFieldTraceFourierMatrix F ζ` to quadratic residues. -/
noncomputable def paleyETF (ζ : ℂ) : Matrix (FiniteField.quadraticResidues F) F ℂ :=
  fourierSubmatrix (finiteFieldTraceFourierMatrix F ζ) (FiniteField.quadraticResidues F)

theorem paleyETF_def (ζ : ℂ) :
    paleyETF F ζ =
      fourierSubmatrix (finiteFieldTraceFourierMatrix F ζ) (FiniteField.quadraticResidues F) := rfl

@[simp, grind =] theorem paleyETF_apply (ζ : ℂ) (x : FiniteField.quadraticResidues F) (y : F) :
    paleyETF F ζ x y = finiteFieldTraceFourierMatrix F ζ x.val y := rfl

/-- The quadratic-residue trace sum `∑ x ∈ QR(F), F_tr(x, 1)`. -/
noncomputable def paleyTraceSum (ζ : ℂ) : ℂ :=
  ∑ x ∈ FiniteField.quadraticResidues F, finiteFieldTraceFourierMatrix F ζ x 1

theorem paleyTraceSum_def (ζ : ℂ) :
    paleyTraceSum F ζ =
      ∑ x ∈ FiniteField.quadraticResidues F, finiteFieldTraceFourierMatrix F ζ x 1 := rfl

variable {F}

/-- **Paley ETF theorem**: when `Fintype.card F % 4 = 3` and `IsPrimitiveRoot ζ (ringChar F)`,
`paleyETF F ζ` is an ETF with parameters `(q, (q - 1) / 2, √((q + 1) / 4))`. -/
theorem isETF_paleyETF {ζ : ℂ} (hq : Fintype.card F % 4 = 3)
    (hζ : IsPrimitiveRoot ζ (ringChar F)) :
    IsETF (paleyETF F ζ) (Fintype.card F) (((Fintype.card F - 1) / 2 : ℕ) : ℝ)
      (√(((Fintype.card F : ℝ) + 1) / 4)) := by
  have hD := FiniteField.isDifferenceSet_quadraticResidues (F := F) hq
  have hETF := (isAbelianFourierMatrix_finiteFieldTraceFourierMatrix (F := F) hζ)
    |>.isETF_fourierSubmatrix_of_isDifferenceSet ⟨1, FiniteField.one_mem_quadraticResidues⟩
      (hD.card ▸ hD)
  rw [hD.card] at hETF; let m := (Fintype.card F - 3) / 4
  rwa [show (((Fintype.card F - 1) / 2 : ℕ) : ℝ) - (((Fintype.card F - 3) / 4 : ℕ) : ℝ) =
      ((Fintype.card F : ℝ) + 1) / 4 by
    rw [show (Fintype.card F - 1) / 2 = 2 * m + 1 by omega,
      show (Fintype.card F - 3) / 4 = m from rfl, show Fintype.card F = 4 * m + 3 by omega]
    push_cast; ring] at hETF

/-- Explicit Gram entries of `paleyETF F ζ` in terms of `paleyTraceSum F ζ`. -/
theorem paleyETF_gram_apply {ζ : ℂ} (hq : Fintype.card F % 4 = 3)
    (hζ : IsPrimitiveRoot ζ (ringChar F)) (y z : F) :
    ((paleyETF F ζ)ᴴ * paleyETF F ζ) y z =
      if y = z then (((Fintype.card F - 1) / 2 : ℕ) : ℂ)
      else if z - y ∈ FiniteField.quadraticResidues F then paleyTraceSum F ζ
      else star (paleyTraceSum F ζ) := by
  have hF := isAbelianFourierMatrix_finiteFieldTraceFourierMatrix (F := F) hζ
  have _ : Algebra (ZMod (ringChar F)) F := @ZMod.algebra F _ (ringChar F) (ringChar.charP F)
  rw [← inner_frameCol_eq_conjTranspose_mul, paleyETF_def, hF.inner_frameCol_fourierSubmatrix]
  by_cases hyz : y = z
  · subst hyz
    simp [hF.apply_zero_right, FiniteField.card_quadraticResidues_of_card_mod_four_eq_three hq]
  · simp only [hyz, ↓reduceIte]
    have hmul (x w : F) :
        finiteFieldTraceFourierMatrix F ζ x w = finiteFieldTraceFourierMatrix F ζ (x * w) 1 := by
      simp only [finiteFieldTraceFourierMatrix_apply, mul_one]
    have hne : z - y ≠ 0 := sub_ne_zero.mpr (Ne.symm hyz)
    by_cases hqr : z - y ∈ FiniteField.quadraticResidues F
    · simp only [hqr, ↓reduceIte, paleyTraceSum_def]
      conv_rhs => rw [← FiniteField.image_mul_left_quadraticResidues hqr]
      rw [Finset.sum_image (fun _ _ _ _ h ↦ mul_left_cancel₀ hne h)]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [hmul, mul_comm]
    · simp only [hqr, ↓reduceIte, paleyTraceSum_def, star_sum]
      have hneg_qr : -(z - y) ∈ FiniteField.quadraticResidues F :=
        (FiniteField.mem_quadraticResidues_neg_iff_mem_quadraticNonResidues hq (z - y)).mpr
          (FiniteField.mem_quadraticNonResidues_iff.mpr
            ⟨hne, fun hsq ↦ hqr (FiniteField.mem_quadraticResidues_iff.mpr ⟨hne, hsq⟩)⟩)
      conv_rhs => rw [← FiniteField.image_mul_left_quadraticResidues hneg_qr]
      rw [Finset.sum_image (fun _ _ _ _ h ↦ mul_left_cancel₀ (neg_ne_zero.mpr hne) h)]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [hF.star_apply_eq_neg_left, hmul]; congr 1; ring

/-- The Paley trace sum satisfies `paleyTraceSum F ζ + star (paleyTraceSum F ζ) = -1`. -/
theorem paleyTraceSum_add_star {ζ : ℂ} (hq : Fintype.card F % 4 = 3)
    (hζ : IsPrimitiveRoot ζ (ringChar F)) :
    paleyTraceSum F ζ + star (paleyTraceSum F ζ) = -1 := by
  have hF := isAbelianFourierMatrix_finiteFieldTraceFourierMatrix (F := F) hζ
  rw [show star (paleyTraceSum F ζ) =
      ∑ x ∈ FiniteField.quadraticNonResidues F, finiteFieldTraceFourierMatrix F ζ x 1 by
    rw [paleyTraceSum_def, star_sum,
      ← FiniteField.image_neg_quadraticResidues_eq_quadraticNonResidues hq,
      Finset.sum_image (fun _ _ _ _ h ↦ neg_inj.mp h)]
    exact Finset.sum_congr rfl fun x _ ↦ hF.star_apply_eq_neg_left x 1,
    paleyTraceSum_def,
    ← Finset.sum_union FiniteField.disjoint_quadraticResidues_quadraticNonResidues,
    FiniteField.union_quadraticResidues_quadraticNonResidues]
  exact hF.sum_erase_zero_col one_ne_zero

/-- The squared norm of `paleyTraceSum F ζ` equals `(Fintype.card F + 1) / 4`. -/
theorem norm_sq_paleyTraceSum {ζ : ℂ} (hq : Fintype.card F % 4 = 3)
    (hζ : IsPrimitiveRoot ζ (ringChar F)) :
    ‖paleyTraceSum F ζ‖ ^ 2 = ((Fintype.card F : ℝ) + 1) / 4 := by
  have hgram := paleyETF_gram_apply (F := F) hq hζ 0 1
  simp only [zero_ne_one, ↓reduceIte, sub_zero, FiniteField.one_mem_quadraticResidues] at hgram
  have hnorm := (isETF_paleyETF (F := F) hq hζ).2.norm_inner_frameCol_of_ne (zero_ne_one (α := F))
  rw [inner_frameCol_eq_conjTranspose_mul, hgram] at hnorm; rw [hnorm, Real.sq_sqrt (by positivity)]

end PaleyETF

/-! ### Chebotarëv's theorem on minors of prime-order cyclic Fourier matrices -/

section Chebotarev

open Polynomial

private lemma not_X_sub_one_pow_dvd_of_card_support_le {p : ℕ} [Fact p.Prime] :
    ∀ k : ℕ, ∀ g : (ZMod p)[X], g ≠ 0 → g.natDegree < p → g.support.card ≤ k →
      ¬ ((X - 1 : (ZMod p)[X]) ^ k ∣ g)
  | 0, g, hg, _, hcard => fun _ ↦
      hg (Polynomial.support_eq_empty.mp (Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)))
  | k + 1, g, hg, hdeg, hcard => fun hdvd ↦ by
      let m := g.natTrailingDegree
      obtain ⟨h, hgh⟩ : X ^ m ∣ g := Polynomial.X_pow_dvd_iff.mpr fun _ hd ↦
        Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hd
      have hh0 : h ≠ 0 := by rintro rfl; exact hg (by simpa using hgh)
      have hh_c0 : h.coeff 0 ≠ 0 := by
        have htr := Polynomial.coeff_natTrailingDegree_ne_zero.mpr hg
        change g.coeff m ≠ 0 at htr; rw [hgh, Polynomial.coeff_X_pow_mul'] at htr; simpa using htr
      have hdvd_h : (X - 1 : (ZMod p)[X]) ^ (k + 1) ∣ h :=
        ((show IsCoprime (X : (ZMod p)[X]) (X - 1) from ⟨1, -1, by ring⟩).pow_left (m := m))
          |>.pow_right.symm.dvd_of_dvd_mul_left (hgh ▸ hdvd)
      have hh_deg : h.natDegree < p := lt_of_le_of_lt
        (by rw [hgh, Polynomial.natDegree_X_pow_mul (n := m) hh0]; omega) hdeg
      have hh_supp : h.support.card ≤ k + 1 :=
        (Finset.card_le_card_of_injOn (· + m) (fun _ hd ↦ by
          rw [Finset.mem_coe, Polynomial.mem_support_iff] at hd ⊢
          rwa [hgh, Polynomial.coeff_X_pow_mul]) (fun _ _ _ _ ↦ add_right_cancel)).trans hcard
      have hh_pos_deg : 0 < h.natDegree := by
        by_contra h0
        obtain ⟨_, hq⟩ := dvd_trans (dvd_pow_self _ (Nat.succ_ne_zero k)) hdvd_h
        exact hh_c0 (by rw [← Polynomial.eval_C (a := h.coeff 0) (x := 1),
          ← Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_not_pos h0)]; simp [hq])
      have hderiv_ne : derivative h ≠ 0 := fun hdz ↦ by
        have hcoef := congrArg (fun f : (ZMod p)[X] ↦ f.coeff (h.natDegree - 1)) hdz
        rw [Polynomial.coeff_zero, Polynomial.coeff_derivative, Nat.sub_add_cancel hh_pos_deg,
          show ((h.natDegree - 1 : ℕ) : ZMod p) + 1 = (h.natDegree : ZMod p) by
            simpa [Nat.cast_add] using congrArg (Nat.cast (R := ZMod p))
              (Nat.sub_add_cancel hh_pos_deg)] at hcoef
        exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hh0) (fun h0 ↦
          Nat.not_dvd_of_pos_of_lt hh_pos_deg hh_deg ((ZMod.natCast_eq_zero_iff _ _).mp h0)) hcoef
      have hderiv_supp : (derivative h).support.card ≤ k := by
        have hle : (derivative h).support.card ≤ (h.support.erase 0).card :=
          Finset.card_le_card_of_injOn (· + 1) (fun d hd ↦ by
            rw [Finset.mem_coe, Polynomial.mem_support_iff, Polynomial.coeff_derivative] at hd
            exact Finset.mem_coe.mpr (Finset.mem_erase.mpr
              ⟨Nat.succ_ne_zero d, Polynomial.mem_support_iff.mpr (left_ne_zero_of_mul hd)⟩))
            (fun _ _ _ _ ↦ Nat.succ.inj)
        rw [Finset.card_erase_of_mem (Polynomial.mem_support_iff.mpr hh_c0)] at hle; omega
      exact not_X_sub_one_pow_dvd_of_card_support_le k (derivative h) hderiv_ne
        (lt_of_le_of_lt ((Polynomial.natDegree_derivative_le h).trans (Nat.sub_le _ _)) hh_deg)
        hderiv_supp (Polynomial.pow_sub_one_dvd_derivative_of_pow_dvd hdvd_h)

private lemma cyclotomic_eval_one_zmod_zero (p : ℕ) [Fact p.Prime] :
    (cyclotomic p ℤ).eval₂ (Int.castRingHom (ZMod p)) 1 = 0 := by
  have h1 := Polynomial.eval₂_hom (Int.castRingHom (ZMod p)) (1 : ℤ) (p := cyclotomic p ℤ)
  simp only [map_one, Polynomial.eval_one_cyclotomic_prime, map_natCast, ZMod.natCast_self] at h1
  exact h1

private lemma cyclotomic_red_ker_and_prime_dvd (p : ℕ) [Fact p.Prime] :
    (∀ x : TauCeti.Cyclotomic p, TauCeti.Cyclotomic.evalRingHom (Int.castRingHom (ZMod p)) 1
      (cyclotomic_eval_one_zmod_zero p) x = 0 → TauCeti.Cyclotomic.zeta p - 1 ∣ x) ∧
    (p : TauCeti.Cyclotomic p) ∣ (TauCeti.Cyclotomic.zeta p - 1) ^ (p - 1) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let z := TauCeti.Cyclotomic.zeta p
  let liftE : ℤ[X] →+* TauCeti.Cyclotomic p :=
    (TauCeti.Cyclotomic.equivAdjoinRoot (e := p)).symm.toRingHom.comp
      (AdjoinRoot.mk (cyclotomic p ℤ))
  have hlift_X : liftE X = z := by simp [liftE, z]
  have hlift_C (n : ℤ) : liftE (C n) = (n : TauCeti.Cyclotomic p) := by
    rw [show C n = (n : ℤ[X]) by simp, map_intCast]
  have hlift_self : liftE (cyclotomic p ℤ) = 0 := by simp [liftE]
  have hlift_eval₂ (f : ℤ[X]) : liftE f = f.eval₂ (Int.castRingHom _) z :=
    congrArg (fun φ : ℤ[X] →+* TauCeti.Cyclotomic p ↦ φ f)
      (show liftE = Polynomial.eval₂RingHom (Int.castRingHom _) z by ext <;> simp [hlift_X])
  have hp_dvd_z : z - 1 ∣ (p : TauCeti.Cyclotomic p) := by
    obtain ⟨r, hr⟩ := Polynomial.X_sub_C_dvd_sub_C_eval (p := cyclotomic p ℤ) (a := (1 : ℤ))
    have hmk := congrArg liftE hr
    rw [map_sub, map_mul, map_sub, hlift_self, hlift_X, hlift_C, hlift_C,
      Polynomial.eval_one_cyclotomic_prime, Int.cast_one, Int.cast_natCast, zero_sub] at hmk
    exact ⟨-liftE r, by rw [mul_neg, ← neg_mul, ← neg_neg (p : TauCeti.Cyclotomic p), hmk, neg_mul]⟩
  refine ⟨fun x hx ↦ ?_, ?_⟩
  · obtain ⟨q, hq⟩ := Polynomial.X_sub_C_dvd_sub_C_eval (p := x.toPolynomial) (a := (1 : ℤ))
    obtain ⟨m, hm⟩ : (p : ℤ) ∣ x.toPolynomial.eval 1 := by
      rw [TauCeti.Cyclotomic.evalRingHom_apply] at hx
      have h1 := Polynomial.eval₂_hom (Int.castRingHom (ZMod p)) (1 : ℤ) (p := x.toPolynomial)
      rw [map_one] at h1; exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (h1.symm.trans hx)
    have hlift_x : liftE x.toPolynomial = x := by
      have hx' := RingHom.congr_fun (show TauCeti.Cyclotomic.evalRingHom (Int.castRingHom _) z
          ((hlift_eval₂ (cyclotomic p ℤ)).symm.trans hlift_self) = RingHom.id _ from
        TauCeti.Cyclotomic.ringHom_ext (by simp [z])) x
      rw [TauCeti.Cyclotomic.evalRingHom_apply, RingHom.id_apply] at hx'
      exact (hlift_eval₂ x.toPolynomial).trans hx'
    have hmk := congrArg liftE hq
    rw [map_sub, map_mul, map_sub, hlift_x, hlift_X, hlift_C, hlift_C, Int.cast_one] at hmk
    rw [eq_add_of_sub_eq' hmk, hm, Int.cast_mul, Int.cast_natCast]
    exact dvd_add (dvd_mul_of_dvd_left hp_dvd_z _) (dvd_mul_right _ _)
  · let f : ℤ[X] := (X - 1 : ℤ[X]) ^ (p - 1) - cyclotomic p ℤ
    have hmap : f.map (Int.castRingHom (ZMod p)) = 0 :=
      (mul_eq_zero.mp (show f.map (Int.castRingHom (ZMod p)) * (X - 1 : (ZMod p)[X]) = 0 by
        simp only [f, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one,
          Polynomial.map_cyclotomic]
        rw [sub_mul, ← pow_succ, Nat.sub_add_cancel (Fact.out : p.Prime).pos,
          Polynomial.cyclotomic_prime_mul_X_sub_one, sub_pow_char, one_pow,
          sub_self])).resolve_right (Polynomial.X_sub_C_ne_zero (1 : ZMod p))
    obtain ⟨q, hq⟩ : C (p : ℤ) ∣ f := (Polynomial.C_dvd_iff_dvd_coeff (p : ℤ) f).mpr fun d ↦
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp <| by
        simpa [Polynomial.coeff_map] using congrArg (fun g : (ZMod p)[X] ↦ g.coeff d) hmap
    have hmk := congrArg liftE hq
    rw [map_sub, map_pow, map_sub, map_mul, hlift_X, map_one, hlift_self, hlift_C,
      Int.cast_natCast, sub_zero] at hmk
    exact ⟨liftE q, hmk⟩

private lemma det_submatrix_cyclicFourierMatrix_complexRoot_ne_zero {p k : ℕ} [Fact p.Prime]
    (rows cols : Fin k ↪ ZMod p) :
    ((cyclicFourierMatrix p (TauCeti.Cyclotomic.complexRoot p)).submatrix rows cols).det ≠ 0 := by
  have hp : p.Prime := Fact.out; have : NeZero p := ⟨hp.ne_zero⟩
  intro hdet
  let R := TauCeti.Cyclotomic p; let z : R := TauCeti.Cyclotomic.zeta p
  let emb : R →+* ℂ := TauCeti.Cyclotomic.complexEmbedding
  have hemb_inj : Function.Injective emb := TauCeti.Cyclotomic.complexEmbedding_injective
  have _ : IsDomain R := Function.Injective.isDomain emb hemb_inj
  have hemb_z : emb z = TauCeti.Cyclotomic.complexRoot p := TauCeti.Cyclotomic.complexEmbedding_zeta
  let red : R →+* ZMod p :=
    TauCeti.Cyclotomic.evalRingHom (Int.castRingHom (ZMod p)) 1 (cyclotomic_eval_one_zmod_zero p)
  have hred_z : red z = 1 := TauCeti.Cyclotomic.evalRingHom_zeta _ _ _
  let M : Matrix (Fin k) (Fin k) R := Matrix.of fun i j ↦ z ^ ((rows i).val * (cols j).val)
  obtain ⟨c₀, hc₀_ne, hc₀_mul⟩ := (Matrix.exists_mulVec_eq_zero_iff (M := M)).mpr (hemb_inj <| by
    rw [map_zero, ← hdet, ← show M.map emb = (cyclicFourierMatrix p _).submatrix rows cols by
      ext i j; simp [M, emb, hemb_z], ← RingHom.mapMatrix_apply, RingHom.map_det])
  obtain ⟨hred_dvd, hp_dvd_pow⟩ := cyclotomic_red_ker_and_prime_dvd p
  have hz1_ne : z - 1 ≠ 0 := fun h0 ↦
    TauCeti.Cyclotomic.isPrimitiveRoot_complexRoot.ne_one hp.one_lt
      (by simpa [hemb_z] using congrArg emb (sub_eq_zero.mp h0))
  obtain ⟨j₀, hj₀_ne⟩ : ∃ j, c₀ j ≠ 0 := by
    by_contra hall; push Not at hall; exact hc₀_ne (funext hall)
  obtain ⟨r, hr⟩ : ∃ r : Fin p.totient, (c₀ j₀).coeff r ≠ 0 := by
    by_contra hall; push Not at hall
    exact hj₀_ne (TauCeti.Cyclotomic.ext fun r ↦ by rw [hall r, TauCeti.Cyclotomic.coeff_zero])
  set m := ((c₀ j₀).coeff r).natAbs + 1
  have hN : ¬ ((z - 1) ^ ((p - 1) * m) ∣ c₀ j₀) := fun hdvd ↦ by
    obtain ⟨w, hw⟩ : ((p : R) ^ m) ∣ c₀ j₀ :=
      dvd_trans (by rw [pow_mul]; exact pow_dvd_pow_of_dvd hp_dvd_pow m) hdvd
    have hcoeff := congrArg (fun u : R ↦ u.coeff r) hw
    rw [show ((p : R) ^ m) = (((p ^ m : ℕ) : ℤ) : R) by push_cast; rfl,
      TauCeti.Cyclotomic.coeff_intCast_mul] at hcoeff
    have hdvd_nat : p ^ m ∣ ((c₀ j₀).coeff r).natAbs := by
      rw [hcoeff, Int.natAbs_mul, Int.natAbs_natCast]; exact dvd_mul_right _ _
    exact not_lt_of_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr hr) hdvd_nat)
      (lt_of_lt_of_le (Nat.lt_succ_self _)
        (lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left hp.two_le _)).le)
  have hprim : ∀ n : ℕ, ∀ c : Fin k → R, M *ᵥ c = 0 → ¬ ((z - 1) ^ n ∣ c j₀) →
      ∃ c' : Fin k → R, M *ᵥ c' = 0 ∧ ∃ j, red (c' j) ≠ 0 := fun n ↦ by
    induction n with
    | zero => intro _ _ hnd; exact (hnd (by simp)).elim
    | succ n ih =>
        intro c hc hnd
        by_cases hred : ∃ j, red (c j) ≠ 0
        · exact ⟨c, hc, hred⟩
        · push Not at hred; choose c' hc' using fun j ↦ hred_dvd (c j) (hred j)
          exact ih c' (funext fun i ↦ (mul_eq_zero.mp <| by
            rw [← show (M *ᵥ c) i = (z - 1) * (M *ᵥ c') i by
              simp only [Matrix.mulVec, dotProduct, hc', Finset.mul_sum]
              exact Finset.sum_congr rfl fun _ _ ↦ by ring]
            exact congrFun hc i).resolve_left hz1_ne) fun hd ↦
              hnd <| by rw [hc' j₀, pow_succ']; exact mul_dvd_mul_left _ hd
  obtain ⟨c, hc_mul, j₁, hj₁⟩ := hprim ((p - 1) * m) c₀ hc₀_mul hN
  let f : R[X] := ∑ j : Fin k, C (c j) * X ^ (cols j).val
  have hf_root (i : Fin k) : f.eval (z ^ (rows i).val) = 0 := by
    have hi := congrFun hc_mul i
    simp only [f, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, ← pow_mul]
    simp only [Matrix.mulVec, dotProduct, M, Matrix.of_apply, Pi.zero_apply] at hi
    rw [← hi]; exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_comm, mul_comm (rows i).val]
  let P : R[X] := ∏ i : Fin k, (X - C (z ^ (rows i).val))
  have hP_monic : P.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _
  have hP_dvd : P ∣ f := by
    have hrem_zero : f %ₘ P = 0 := AddMonoidAlgebra.ext (Finsupp.ext fun d ↦ hemb_inj <| by
      have hrem_map : (f %ₘ P).map emb = 0 := by
        rw [Polynomial.map_modByMonic emb hP_monic,
          Polynomial.modByMonic_eq_zero_iff_dvd (hP_monic.map emb), Polynomial.map_prod,
          Finset.prod_congr rfl fun _ _ ↦ by
            rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, map_pow, hemb_z]]
        exact Finset.prod_dvd_of_coprime (fun i₁ _ i₂ _ hne ↦
          Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr
            fun heq ↦ hne (rows.injective (ZMod.val_injective p
              (TauCeti.Cyclotomic.isPrimitiveRoot_complexRoot.injOn_pow
                (Finset.mem_coe.mpr (Finset.mem_range.mpr (rows i₁).val_lt))
                (Finset.mem_coe.mpr (Finset.mem_range.mpr (rows i₂).val_lt)) heq))))))
          fun i _ ↦ by
            rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot, Polynomial.eval_map,
              ← hemb_z, ← map_pow, Polynomial.eval₂_hom, hf_root i, map_zero]
      simpa [Polynomial.coeff_map] using congrArg (fun q : ℂ[X] ↦ q.coeff d) hrem_map)
    exact ⟨f /ₘ P, by
      have hdiv := Polynomial.modByMonic_add_div f P
      rw [hrem_zero, zero_add] at hdiv; exact hdiv.symm⟩
  let g : (ZMod p)[X] := f.map red
  have hg_coeff (d : ℕ) : g.coeff d = ∑ j : Fin k, if (cols j).val = d then red (c j) else 0 := by
    rw [show g = f.map red from rfl, Polynomial.coeff_map, Polynomial.finsetSum_coeff, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]; by_cases h : (cols j).val = d <;>
        simp [h, Ne.symm]
  have hg_ne : g ≠ 0 := fun hg0 ↦ by
    have hc1 := congrArg (fun q : (ZMod p)[X] ↦ q.coeff (cols j₁).val) hg0
    rw [hg_coeff, Polynomial.coeff_zero, Finset.sum_eq_single j₁ (fun j _ hj ↦
      ite_eq_right_iff.mpr fun heq ↦ (hj (cols.injective (ZMod.val_injective p heq))).elim)
      (by simp)] at hc1; simp [hj₁] at hc1
  have hg_supp_sub : g.support ⊆ Finset.univ.image (fun j : Fin k ↦ (cols j).val) := fun d hd ↦ by
    obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      (by rwa [Polynomial.mem_support_iff, hg_coeff] at hd)
    by_cases hjd : (cols j).val = d
    · exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hjd⟩
    · simp [hjd] at hj
  have hg_deg : g.natDegree < p := by
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp
      (hg_supp_sub (Polynomial.natDegree_mem_support_of_ne_zero hg_ne))
    exact hj ▸ (cols j).val_lt
  exact not_X_sub_one_pow_dvd_of_card_support_le k g hg_ne hg_deg
    ((Finset.card_le_card hg_supp_sub).trans ((Finset.card_image_le).trans (by simp)))
    (by simpa [P, Polynomial.map_prod, hred_z] using Polynomial.map_dvd red hP_dvd)

/-- **Chebotarëv's theorem on prime Fourier matrices**: for any prime `p`, primitive `p`-th root of
unity `ζ : ℂ`, and embeddings `rows cols : Fin k ↪ ZMod p`, the `k × k` submatrix of
`cyclicFourierMatrix p ζ` has nonzero determinant. -/
theorem det_submatrix_cyclicFourierMatrix_ne_zero {p k : ℕ} [Fact p.Prime] {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ p) (rows cols : Fin k ↪ ZMod p) :
    ((cyclicFourierMatrix p ζ).submatrix rows cols).det ≠ 0 := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hroot := TauCeti.Cyclotomic.isPrimitiveRoot_complexRoot (e := p)
  obtain ⟨r, _, hcop, rfl⟩ := hroot.isPrimitiveRoot_iff.mp hζ
  have hr_ne : (r : ZMod p) ≠ 0 := fun h0 ↦ (Fact.out : p.Prime).not_dvd_one
    (hcop.gcd_eq_one ▸ Nat.dvd_gcd ((ZMod.natCast_eq_zero_iff r p).mp h0) dvd_rfl)
  let cols' : Fin k ↪ ZMod p :=
    ⟨fun j ↦ (r : ZMod p) * cols j, fun _ _ h ↦ cols.injective (mul_left_cancel₀ hr_ne h)⟩
  convert det_submatrix_cyclicFourierMatrix_complexRoot_ne_zero rows cols' using 2
  ext i j; simp only [submatrix_apply, cyclicFourierMatrix_apply]
  have hcol : cols' j = (r : ZMod p) * cols j := rfl
  rw [hcol, ← pow_mul, ← pow_zmod_val_mul hroot.pow_eq_one, ← mul_assoc,
    ← show ((r * (rows i).val * (cols j).val : ℕ) : ZMod p) = rows i * ((r : ZMod p) * cols j) by
      push_cast; simp [mul_comm, mul_left_comm], pow_zmod_val_eq_pow hroot.pow_eq_one]

/-- Injective-map form of Chebotarëv's theorem. -/
theorem det_submatrix_cyclicFourierMatrix_ne_zero_of_injective {p k : ℕ} [Fact p.Prime] {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ p) {rows cols : Fin k → ZMod p}
    (hrows : Function.Injective rows) (hcols : Function.Injective cols) :
    ((cyclicFourierMatrix p ζ).submatrix rows cols).det ≠ 0 :=
  det_submatrix_cyclicFourierMatrix_ne_zero hζ ⟨rows, hrows⟩ ⟨cols, hcols⟩

end Chebotarev

/-! ### Concrete witnesses and counterexamples -/
section Witnesses
local instance instFactPrimeThree : Fact (Nat.Prime 3) := ⟨by decide⟩

local instance instFactPrimeSeven : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- For any primitive `7`-th root of unity `ζ`, `paleyETF (ZMod 7) ζ` is a `(7, 3, √2)`-ETF. -/
theorem isETF_paleyETF_zmod_seven {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 7) :
    IsETF (paleyETF (ZMod 7) ζ) 7 3 (√2) := by
  have hchar : ringChar (ZMod 7) = 7 := ZMod.ringChar_zmod_n 7
  simpa [ZMod.card, show ((7 : ℝ) + 1) / 4 = 2 by norm_num] using
    isETF_paleyETF (F := ZMod 7) (by decide) (hchar.symm ▸ hζ)

/-- `fourierSubmatrix (cyclicFourierMatrix 7 ζ) paleySevenDiffSet` is a `(7, 3, √2)`-ETF. -/
theorem isETF_fourierSubmatrix_paleySevenDiffSet {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 7) :
    IsETF (fourierSubmatrix (cyclicFourierMatrix 7 ζ) Finset.paleySevenDiffSet) 7 3 (√2) := by
  have hETF := (isAbelianFourierMatrix_cyclicFourierMatrix hζ)
    |>.isETF_fourierSubmatrix_of_isDifferenceSet (X := Finset.paleySevenDiffSet) ⟨1, by simp⟩
      (by simpa [ZMod.card] using Finset.isDifferenceSet_paleySevenDiffSet)
  simpa [ZMod.card, show (3 : ℝ) - 1 = 2 by norm_num] using hETF

/-- Positive non-vacuity witness: there exists a Paley `(7, 3, √2)`-ETF over `ZMod 7`. -/
theorem exists_isETF_paley_zmod_seven :
    ∃ ζ : ℂ, IsPrimitiveRoot ζ 7 ∧ IsETF (paleyETF (ZMod 7) ζ) 7 3 (√2) :=
  ⟨Complex.exp (2 * Real.pi * Complex.I / 7), Complex.isPrimitiveRoot_exp 7 (by decide),
    isETF_paleyETF_zmod_seven (Complex.isPrimitiveRoot_exp 7 (by decide))⟩

/-- Negative witness: `{0, 1, 2} ⊆ ZMod 7` is not an ETF for any parameters `(A, b, a)`. -/
theorem not_isETF_fourierSubmatrix_zero_one_two_zmod_seven {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 7)
    (A b a : ℝ) :
    ¬ IsETF (fourierSubmatrix (cyclicFourierMatrix 7 ζ) ({0, 1, 2} : Finset (ZMod 7))) A b a := by
  intro hETF
  obtain ⟨_, _, l, _, hD, _⟩ := (isAbelianFourierMatrix_cyclicFourierMatrix hζ
    |>.isDifferenceSet_of_isETF_fourierSubmatrix (by simp) hETF)
  have hcard : ({0, 1, 2} : Finset (ZMod 7)).card = 3 := by decide
  have hmul := hD.mul_sub_one_eq; rw [ZMod.card, hcard] at hmul
  rw [ZMod.card, hcard, show l = 1 by omega] at hD
  exact Finset.not_isDifferenceSet_zero_one_two_zmod_seven hD

/-- Positive Chebotarëv witness for `p = 3`. -/
theorem det_submatrix_cyclicFourierMatrix_three_witness {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3) :
    ((cyclicFourierMatrix 3 ζ).submatrix
      (fun i : Fin 2 ↦ (i.val : ZMod 3)) (fun j : Fin 2 ↦ (j.val : ZMod 3))).det ≠ 0 :=
  det_submatrix_cyclicFourierMatrix_ne_zero_of_injective hζ
    (fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp_all)
    (fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp_all)

/-- Sharpness witness for Chebotarëv's theorem: composite order `m = 4` has a singular minor. -/
theorem det_submatrix_cyclicFourierMatrix_four_eq_zero :
    ((cyclicFourierMatrix 4 Complex.I).submatrix (fun i : Fin 2 ↦ if i = 0 then (0 : ZMod 4) else 2)
      (fun j : Fin 2 ↦ if j = 0 then (0 : ZMod 4) else 2)).det = 0 := by
  rw [Matrix.det_fin_two]; simp [cyclicFourierMatrix_apply, show (2 : ZMod 4).val = 2 by decide]
end Witnesses
end Matrix
