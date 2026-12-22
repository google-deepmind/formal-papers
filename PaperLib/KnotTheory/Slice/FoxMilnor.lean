module

public import PaperLib.KnotTheory.Slice.Metabolic
public import TauCeti.KnotTheory.TristramLevine.Averaged

import TauCeti.KnotTheory.SeifertMatrix.Alexander

/-!
# The Fox–Milnor Theorem, Robertello's Determinant Theorem, and Signature Obstructions

This module establishes the polynomial, determinant, and signature obstructions to metabolicity
and algebraic sliceness of Seifert matrices together with explicit genus-one knot Seifert matrix
witnesses separating these invariants, building on `PaperLib.KnotTheory.Slice.Metabolic`,
`TauCeti.KnotTheory.SeifertMatrix.Alexander`, `TauCeti.KnotTheory.Signature`, and
`TauCeti.KnotTheory.TristramLevine.Averaged`:

1. **Fox–Milnor factorization**: `Δ_V(T) = f(T) f(T⁻¹)` with `f(T) = det(T A - Bᵀ)` and `f(1)² = 1`
   when `det(V - Vᵀ) = ±1`.
2. **Robertello's determinant theorem**: `Δ_V(-1)` is a square, and `Δ_V(-1) = (2k + 1)² ≡ 1`
   modulo `8` when `det(V - Vᵀ) = ±1`.
3. **Signature obstructions**: vanishing of `tristramLevineSignature` away from Alexander roots,
   S-equivalence invariance and slice vanishing of `Matrix.signature` over linearly ordered fields,
   and global unit-circle vanishing and concordance invariance of `averagedTristramLevineSignature`.
4. **Concrete `2 × 2` witnesses**: the stevedore knot `6₁`, right-handed trefoil `3₁`, figure-eight
   knot `4₁` (`σ_ω = 0` everywhere on `Circle` without algebraic sliceness), and a singular
   metabolic matrix witnessing the necessity of nonsingularity.

## Main declarations

* `alexander_eq_mul_invert_of_toBlocks₁₁_eq_zero`, `alexander_eq_mul_invert_of_det_sq_eq_one`,
  `IsMetabolicSeifertMatrix.exists_alexander_eq_mul_invert`,
  `IntegralSquareMatrix.IsAlgebraicallySlice.exists_alexander_eq_mul_invert`:
  the Fox–Milnor factorization theorem.
* `isSquare_eval₂_neg_one_of_eq_mul_invert`, `eval₂_neg_one_modEq_two_eval₂_one`,
  `IsMetabolicSeifertMatrix.eval₂_neg_one_alexander_modEq_eight`,
  `IntegralSquareMatrix.IsAlgebraicallySlice.eval₂_neg_one_alexander_modEq_eight`:
  Robertello's determinant square and modulo-`8` theorem.
* `IsMetabolicSeifertMatrix.tristramLevineSignature_eq_zero`,
  `IntegralSquareMatrix.IsAlgebraicallySlice.tristramLevineSignature_eq_zero`,
  `IsMetabolicSeifertMatrix.signature_eq_zero`, `IntegralSquareMatrix.SEquivalent.signature_eq`,
  `IntegralSquareMatrix.IsAlgebraicallySlice.signature_eq_zero`,
  `IntegralSquareMatrix.IsAlgebraicallySlice.averagedTristramLevineSignature_eq_zero`,
  `IntegralSquareMatrix.AlgebraicallyConcordant.averagedTristramLevineSignature_eq`:
  classical, Tristram–Levine, and averaged Tristram–Levine signature obstructions.
* `alexander_map_eq_zero_iff_of_injective`, `alexander_map_castRingHom_eq_zero_iff`,
  `alexander_map_intCast_eq_zero_iff`, `alexander_neg_eq_zero_iff`,
  `alexander_fromBlocks_zero_ne_zero`, `IntegralSquareMatrix.alexander_neg_eq_zero_iff`,
  `IntegralSquareMatrix.alexander_orthogonalSum_ne_zero`: algebraic nonvanishing of Alexander
  polynomials under injective base change, negation, and block-diagonal / orthogonal sums.
* `stevedoreSeifertMatrix`, `singularMetabolicMatrix`,
  `not_isAlgebraicallySlice_trefoilSeifertMatrix`,
  `tristramLevineSignature_figureEightSeifertMatrix_eq_zero`,
  `not_isAlgebraicallySlice_figureEightSeifertMatrix`: concrete `2 × 2` Seifert matrix witnesses.
-/

@[expose] public section

open Matrix LaurentPolynomial
open scoped ComplexConjugate Topology

namespace TauCeti.KnotTheory

/-! ### Fox–Milnor factorization theorem -/

section FoxMilnor

variable {R : Type*} [CommRing R]

/-- **Fox–Milnor block factorization**: if a square matrix `W` on `κ ⊕ κ` over a commutative ring
`R` has zero top-left block `W.toBlocks₁₁ = 0`, then its Conway-normalized Alexander polynomial
factors as `Δ_W(T) = f(T) * f(T⁻¹)` where `f(T) = det(T • W.toBlocks₁₂ - W.toBlocks₂₁ᵀ)`. -/
theorem alexander_eq_mul_invert_of_toBlocks₁₁_eq_zero {κ : Type*} [Fintype κ] [DecidableEq κ]
    {W : Matrix (κ ⊕ κ) (κ ⊕ κ) R} (hzero : W.toBlocks₁₁ = 0) :
    alexander W =
      ((T 1 : R[T;T⁻¹]) • W.toBlocks₁₂.map C - (W.toBlocks₂₁.map C)ᵀ).det *
        invert ((T 1 : R[T;T⁻¹]) • W.toBlocks₁₂.map C - (W.toBlocks₂₁.map C)ᵀ).det := by
  let A := W.toBlocks₁₂
  let B := W.toBlocks₂₁
  let D := W.toBlocks₂₂
  let M : Matrix κ κ R[T;T⁻¹] := (T 1 : R[T;T⁻¹]) • A.map C - (B.map C)ᵀ
  let N : Matrix κ κ R[T;T⁻¹] := (T 1 : R[T;T⁻¹]) • B.map C - (A.map C)ᵀ
  have hW : W = fromBlocks 0 A B D := by rw [← hzero]; exact W.fromBlocks_toBlocks.symm
  have halexM : alexanderMatrix W =
      fromBlocks 0 M N ((T 1 : R[T;T⁻¹]) • D.map C - (D.map C)ᵀ) := by
    refine Matrix.ext fun r c ↦ ?_
    conv_lhs => rw [hW]
    rcases r with i | i <;> rcases c with j | j <;> simp [M, N, alexanderMatrix_apply]
  have hT : (T 1 : R[T;T⁻¹]) * T (-1) = 1 := by rw [← T_add]; norm_num
  have hN : N = (-T 1 : R[T;T⁻¹]) • (M.map invert)ᵀ := by
    refine Matrix.ext fun i j ↦ ?_
    simp only [M, N, Matrix.smul_apply, Matrix.sub_apply, Matrix.transpose_apply,
      Matrix.map_apply, smul_eq_mul, map_sub, map_mul, invert_T, invert_C, mul_sub, neg_mul]
    rw [← mul_assoc, hT, one_mul]; ring
  have hdetN : N.det = (-1 : R[T;T⁻¹]) ^ Fintype.card κ * T (Fintype.card κ : ℤ) *
      invert M.det := by
    rw [hN, Matrix.det_smul, Matrix.det_transpose, ← AlgEquiv.mapMatrix_apply,
      ← AlgEquiv.map_det, neg_pow, T_pow, mul_one]
  have hcard : Fintype.card (κ ⊕ κ) = 2 * Fintype.card κ := by rw [Fintype.card_sum, two_mul]
  rw [alexander_eq_of_card W hcard, halexM, Matrix.det_fromBlocks_zero₁₁_same, hdetN]
  have hsign : (-1 : R[T;T⁻¹]) ^ Fintype.card κ * (-1) ^ Fintype.card κ = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  have hTpow : (T (-(Fintype.card κ : ℤ)) : R[T;T⁻¹]) * T (Fintype.card κ : ℤ) = 1 := by
    rw [← T_add, neg_add_cancel, T_zero]
  linear_combination (T (-(Fintype.card κ : ℤ)) * T (Fintype.card κ : ℤ) * (M.det * invert M.det))
    * hsign + (M.det * invert M.det) * hTpow

/-- **Fox–Milnor theorem over commutative rings** (explicit witness): if `P * (e_* V) * Pᵀ` has
vanishing top-left block on `κ ⊕ κ` and `P.det ^ 2 = 1`, then `alexander V = f * invert f` for
`f = det(T • A - Bᵀ)` where `A` and `B` are the top-right and bottom-left blocks of
`P * V.submatrix e.symm e.symm * Pᵀ`. -/
theorem alexander_eq_mul_invert_of_det_sq_eq_one {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {V : Matrix ι ι R} (e : ι ≃ κ ⊕ κ)
    {P : Matrix (κ ⊕ κ) (κ ⊕ κ) R} (hP : P.det ^ 2 = 1)
    (hzero : (P * V.submatrix e.symm e.symm * Pᵀ).toBlocks₁₁ = 0) :
    let W := P * V.submatrix e.symm e.symm * Pᵀ
    let f := ((T 1 : R[T;T⁻¹]) • W.toBlocks₁₂.map C - (W.toBlocks₂₁.map C)ᵀ).det
    alexander V = f * invert f := by
  intro W f
  rw [← Matrix.alexander_submatrix_equiv_self V e.symm,
    ← alexander_congruence_of_det_sq_eq_one _ hP]
  exact alexander_eq_mul_invert_of_toBlocks₁₁_eq_zero hzero

/-- **Fox–Milnor theorem over commutative rings** (existential form): if `P * (e_* V) * Pᵀ` has
vanishing top-left block on `κ ⊕ κ` and `P.det ^ 2 = 1`, then `alexander V` factors as
`f * invert f` in `R[T;T⁻¹]`. -/
theorem exists_alexander_eq_mul_invert_of_det_sq_eq_one {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {V : Matrix ι ι R} (e : ι ≃ κ ⊕ κ)
    {P : Matrix (κ ⊕ κ) (κ ⊕ κ) R} (hP : P.det ^ 2 = 1)
    (hzero : (P * V.submatrix e.symm e.symm * Pᵀ).toBlocks₁₁ = 0) :
    ∃ f : R[T;T⁻¹], alexander V = f * invert f :=
  ⟨_, alexander_eq_mul_invert_of_det_sq_eq_one e hP hzero⟩

/-- Evaluating `invert f` at `1` in `R` agrees with evaluating `f` at `1`. -/
theorem eval₂_one_invert (f : R[T;T⁻¹]) :
    eval₂ (RingHom.id R) (1 : Rˣ) (invert f) = eval₂ (RingHom.id R) (1 : Rˣ) f := by
  induction f using LaurentPolynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | C_mul_T n r => simp [invert_T, invert_C]

/-- Evaluating `invert f` at the self-inverse unit `-1` in `R` agrees with evaluating `f` at
`-1`. -/
theorem eval₂_neg_one_invert (f : R[T;T⁻¹]) :
    eval₂ (RingHom.id R) (-1 : Rˣ) (invert f) = eval₂ (RingHom.id R) (-1 : Rˣ) f := by
  induction f using LaurentPolynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | C_mul_T n r =>
      have hneg : ((-1 : Rˣ)⁻¹ : Rˣ) = -1 := by ext; simp
      have hzpow : ((-1 : Rˣ) ^ (-n) : Rˣ) = (-1 : Rˣ) ^ n := by
        rw [_root_.zpow_neg, ← _root_.inv_zpow, hneg]
      simp [invert_T, invert_C, hzpow]

/-- **Robertello's square condition** (general ring form): any Laurent polynomial `Δ = f * invert f`
evaluates at `T = -1` to a square in `R` (`Δ(-1) = f(-1) * f(-1)`). -/
theorem isSquare_eval₂_neg_one_of_eq_mul_invert {Δ f : R[T;T⁻¹]} (h : Δ = f * invert f) :
    IsSquare (eval₂ (RingHom.id R) (-1 : Rˣ) Δ) :=
  ⟨eval₂ (RingHom.id R) (-1 : Rˣ) f, by rw [h, map_mul, eval₂_neg_one_invert]⟩

/-- If `P * (e_* V) * Pᵀ` has zero top-left block and `P.det ^ 2 = 1`, then `Δ_V(-1)` is a square
in `R`. -/
theorem isSquare_eval₂_neg_one_alexander_of_det_sq_eq_one {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {V : Matrix ι ι R} (e : ι ≃ κ ⊕ κ)
    {P : Matrix (κ ⊕ κ) (κ ⊕ κ) R} (hP : P.det ^ 2 = 1)
    (hzero : (P * V.submatrix e.symm e.symm * Pᵀ).toBlocks₁₁ = 0) :
    IsSquare (eval₂ (RingHom.id R) (-1 : Rˣ) (alexander V)) :=
  let ⟨_, hf⟩ := exists_alexander_eq_mul_invert_of_det_sq_eq_one e hP hzero
  isSquare_eval₂_neg_one_of_eq_mul_invert hf

/-- Expressing `Δ_V(-1)` via the determinant of the symmetrized matrix `V + Vᵀ`. -/
theorem eval₂_neg_one_alexander_eq_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Matrix ι ι R) :
    eval₂ (RingHom.id R) (-1 : Rˣ) (alexander V) =
      (-1 : R) ^ (Fintype.card ι / 2 + Fintype.card ι) * (V + Vᵀ).det := by
  have heval := eval₂_alexander (RingHom.id R) (-1 : Rˣ) V
  have hzpow : ((-1 : Rˣ) ^ (-((Fintype.card ι / 2 : ℕ) : ℤ)) : Rˣ).val =
      (-1 : R) ^ (Fintype.card ι / 2) := by
    have hneg : ((-1 : Rˣ)⁻¹ : Rˣ) = -1 := by ext; simp
    rw [_root_.zpow_neg, ← _root_.inv_zpow, hneg, zpow_natCast, Units.val_pow_eq_pow_val,
      Units.val_neg, Units.val_one]
  have hmat : ((-1 : Rˣ) : R) • V.map (RingHom.id R) - (V.map (RingHom.id R))ᵀ = -(V + Vᵀ) := by
    ext i j; simp; ring
  rw [heval, hzpow, hmat, Matrix.det_neg, pow_add, mul_assoc]

end FoxMilnor

/-! ### Fox–Milnor and Robertello over the integers -/

/-- Every integer Laurent polynomial takes congruent values modulo `2` at `T = -1` and `T = 1`. -/
theorem eval₂_neg_one_modEq_two_eval₂_one (f : ℤ[T;T⁻¹]) :
    eval₂ (RingHom.id ℤ) (-1 : ℤˣ) f ≡ eval₂ (RingHom.id ℤ) (1 : ℤˣ) f [ZMOD 2] := by
  induction f using LaurentPolynomial.induction_on' with
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | C_mul_T n r =>
      have hn : (((-1 : ℤˣ) ^ n : ℤˣ) : ℤ) ≡ (1 : ℤ) [ZMOD 2] := by
        rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · have h1 : (-1 : ℤˣ) ^ (k + k) = 1 := by rw [_root_.zpow_add, ← mul_zpow]; simp
          rw [h1, Units.val_one]
        · have h2 : (-1 : ℤˣ) ^ (2 * k + 1) = -1 := by
            rw [_root_.zpow_add, _root_.zpow_one, _root_.zpow_mul]; simp
          rw [h2, Units.val_neg, Units.val_one]; decide
      simpa [eval₂_T, eval₂_C] using hn.mul_left r

/-- Remainder form of `eval₂_neg_one_modEq_two_eval₂_one`: `f(-1) % 2 = f(1) % 2`. -/
theorem eval₂_neg_one_mod_two_eq_eval₂_one_mod_two (f : ℤ[T;T⁻¹]) :
    eval₂ (RingHom.id ℤ) (-1 : ℤˣ) f % 2 = eval₂ (RingHom.id ℤ) (1 : ℤˣ) f % 2 :=
  eval₂_neg_one_modEq_two_eval₂_one f

/-- **Fox–Milnor theorem for metabolic integer matrices**: every metabolic `V : Matrix ι ι ℤ` on a
finite index type satisfies `alexander V = f * invert f` for some `f : ℤ[T;T⁻¹]`. -/
theorem IsMetabolicSeifertMatrix.exists_alexander_eq_mul_invert {ι : Type*} [Fintype ι]
    [DecidableEq ι] {V : Matrix ι ι ℤ} (hV : IsMetabolicSeifertMatrix V) :
    ∃ f : ℤ[T;T⁻¹], alexander V = f * invert f := by
  obtain ⟨g, e, P, hP, hzero⟩ := (isMetabolicSeifertMatrix_iff V).mp hV
  have hPsq : P.det ^ 2 = 1 := by rcases Int.isUnit_eq_one_or hP with hd | hd <;> simp [hd]
  exact exists_alexander_eq_mul_invert_of_det_sq_eq_one e hPsq hzero

private lemma sq_eq_one_of_eq_mul_invert_of_isUnit_eval₂_one {Δ f : ℤ[T;T⁻¹]}
    (hf : Δ = f * invert f) (hu : IsUnit (eval₂ (RingHom.id ℤ) (1 : ℤˣ) Δ)) :
    eval₂ (RingHom.id ℤ) (1 : ℤˣ) f ^ 2 = 1 := by
  have heval : eval₂ (RingHom.id ℤ) (1 : ℤˣ) Δ = eval₂ (RingHom.id ℤ) (1 : ℤˣ) f ^ 2 := by
    rw [hf, map_mul, eval₂_one_invert, sq]
  rcases Int.isUnit_eq_one_or hu with h1 | hm1 <;> nlinarith [sq_nonneg (eval₂ (RingHom.id ℤ) 1 f)]

private lemma odd_sq_of_eq_mul_invert_of_eval₂_one_sq_eq_one {Δ f : ℤ[T;T⁻¹]}
    (hf : Δ = f * invert f) (hf1 : eval₂ (RingHom.id ℤ) (1 : ℤˣ) f ^ 2 = 1) :
    ∃ k : ℤ, eval₂ (RingHom.id ℤ) (-1 : ℤˣ) Δ = (2 * k + 1) ^ 2 := by
  have hmod := eval₂_neg_one_mod_two_eq_eval₂_one_mod_two f
  have h1odd : eval₂ (RingHom.id ℤ) (1 : ℤˣ) f % 2 = 1 := by
    rcases sq_eq_one_iff.mp hf1 with h | h <;> rw [h] <;> decide
  obtain ⟨k, hk⟩ := Int.odd_iff.mpr (hmod.trans h1odd)
  exact ⟨k, by rw [hf, map_mul, eval₂_neg_one_invert, hk, sq]⟩

private lemma odd_sq_mod_eight (k : ℤ) : (2 * k + 1) ^ 2 % 8 = 1 := by
  have h : (2 * k + 1) ^ 2 = 4 * (k * (k + 1)) + 1 := by ring
  rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hm : 4 * ((m + m) * (m + m + 1)) + 1 = 8 * (m * (2 * m + 1)) + 1 := by ring
    rw [h, hm]; omega
  · have hm : 4 * ((2 * m + 1) * (2 * m + 1 + 1)) + 1 = 8 * ((2 * m + 1) * (m + 1)) + 1 := by ring
    rw [h, hm]; omega

/-- **Fox–Milnor theorem with unimodular intersection form** (metabolic case): if `V` is metabolic
over `ℤ` and `det(V - Vᵀ) = ±1`, then `alexander V = f * invert f` with `f(1) ^ 2 = 1`. -/
theorem IsMetabolicSeifertMatrix.exists_alexander_eq_mul_invert_and_eval₂_one_sq {ι : Type*}
    [Fintype ι] [DecidableEq ι] {V : Matrix ι ι ℤ} (hV : IsMetabolicSeifertMatrix V)
    (hdet : IsUnit (V - Vᵀ).det) :
    ∃ f : ℤ[T;T⁻¹], alexander V = f * invert f ∧ eval₂ (RingHom.id ℤ) (1 : ℤˣ) f ^ 2 = 1 := by
  obtain ⟨f, hf⟩ := hV.exists_alexander_eq_mul_invert
  refine ⟨f, hf, sq_eq_one_of_eq_mul_invert_of_isUnit_eval₂_one hf ?_⟩
  rwa [eval₂_one_alexander]

/-- **Robertello's square theorem** for metabolic integer matrices: `Δ_V(-1)` is a square in `ℤ`. -/
theorem IsMetabolicSeifertMatrix.isSquare_eval₂_neg_one_alexander {ι : Type*} [Fintype ι]
    [DecidableEq ι] {V : Matrix ι ι ℤ} (hV : IsMetabolicSeifertMatrix V) :
    IsSquare (eval₂ (RingHom.id ℤ) (-1 : ℤˣ) (alexander V)) :=
  let ⟨_, hf⟩ := hV.exists_alexander_eq_mul_invert; isSquare_eval₂_neg_one_of_eq_mul_invert hf

/-- **Robertello's odd-square theorem** for metabolic integer matrices with unimodular intersection
form: `Δ_V(-1) = (2k + 1) ^ 2` for some `k : ℤ`. -/
theorem IsMetabolicSeifertMatrix.exists_eval₂_neg_one_alexander_eq_odd_sq {ι : Type*} [Fintype ι]
    [DecidableEq ι] {V : Matrix ι ι ℤ} (hV : IsMetabolicSeifertMatrix V)
    (hdet : IsUnit (V - Vᵀ).det) :
    ∃ k : ℤ, eval₂ (RingHom.id ℤ) (-1 : ℤˣ) (alexander V) = (2 * k + 1) ^ 2 :=
  let ⟨_, hf, hf1⟩ := hV.exists_alexander_eq_mul_invert_and_eval₂_one_sq hdet
  odd_sq_of_eq_mul_invert_of_eval₂_one_sq_eq_one hf hf1

/-- **Robertello's modulo-`8` congruence** for metabolic integer matrices with `det(V - Vᵀ) = ±1`:
`Δ_V(-1) ≡ 1 [ZMOD 8]`. -/
theorem IsMetabolicSeifertMatrix.eval₂_neg_one_alexander_modEq_eight {ι : Type*} [Fintype ι]
    [DecidableEq ι] {V : Matrix ι ι ℤ} (hV : IsMetabolicSeifertMatrix V)
    (hdet : IsUnit (V - Vᵀ).det) :
    eval₂ (RingHom.id ℤ) (-1 : ℤˣ) (alexander V) ≡ 1 [ZMOD 8] := by
  obtain ⟨k, hk⟩ := hV.exists_eval₂_neg_one_alexander_eq_odd_sq hdet
  change eval₂ (RingHom.id ℤ) (-1 : ℤˣ) (alexander V) % 8 = 1 % 8; rw [hk, odd_sq_mod_eight]; rfl

/-- Remainder form of Robertello's modulo-`8` theorem for metabolic integer matrices. -/
theorem IsMetabolicSeifertMatrix.eval₂_neg_one_alexander_mod_eight {ι : Type*} [Fintype ι]
    [DecidableEq ι] {V : Matrix ι ι ℤ} (hV : IsMetabolicSeifertMatrix V)
    (hdet : IsUnit (V - Vᵀ).det) :
    eval₂ (RingHom.id ℤ) (-1 : ℤˣ) (alexander V) % 8 = 1 :=
  hV.eval₂_neg_one_alexander_modEq_eight hdet

namespace IntegralSquareMatrix

/-- **Fox–Milnor theorem for algebraically slice integral square matrices**: if `X` is
algebraically slice, then `alexander X.2 = f * invert f` for some `f : ℤ[T;T⁻¹]`. -/
theorem IsAlgebraicallySlice.exists_alexander_eq_mul_invert {X : IntegralSquareMatrix}
    (hX : IsAlgebraicallySlice X) : ∃ f : ℤ[T;T⁻¹], alexander X.2 = f * invert f := by
  obtain ⟨Y, hXY, hY⟩ := (isAlgebraicallySlice_iff X).mp hX
  exact hXY.alexander_eq ▸ hY.exists_alexander_eq_mul_invert

/-- **Fox–Milnor theorem with unimodular intersection form** (algebraically slice case): if `X` is
algebraically slice and `IsUnit (X.2 - X.2ᵀ).det`, then `alexander X.2 = f * invert f` for some
`f : ℤ[T;T⁻¹]` with `f(1) ^ 2 = 1`. -/
theorem IsAlgebraicallySlice.exists_alexander_eq_mul_invert_and_eval₂_one_sq
    {X : IntegralSquareMatrix} (hX : IsAlgebraicallySlice X) (hdet : IsUnit (X.2 - X.2ᵀ).det) :
    ∃ f : ℤ[T;T⁻¹], alexander X.2 = f * invert f ∧ eval₂ (RingHom.id ℤ) (1 : ℤˣ) f ^ 2 = 1 := by
  obtain ⟨f, hf⟩ := hX.exists_alexander_eq_mul_invert
  refine ⟨f, hf, sq_eq_one_of_eq_mul_invert_of_isUnit_eval₂_one hf ?_⟩
  rwa [eval₂_one_alexander]

/-- **Fox–Milnor concordance corollary**: if `X` and `Y` are algebraically concordant, then the
Alexander polynomial of their orthogonal difference factors as `f * invert f`. -/
theorem AlgebraicallyConcordant.exists_alexander_orthogonalSum_neg_eq_mul_invert
    {X Y : IntegralSquareMatrix} (h : AlgebraicallyConcordant X Y) :
    ∃ f : ℤ[T;T⁻¹],
      alexander (IntegralSquareMatrix.orthogonalSum X (IntegralSquareMatrix.neg Y)).2 =
        f * invert f :=
  ((algebraicallyConcordant_iff X Y).mp h).exists_alexander_eq_mul_invert

/-- **Robertello's square theorem** for algebraically slice integral square matrices. -/
theorem IsAlgebraicallySlice.isSquare_eval₂_neg_one_alexander {X : IntegralSquareMatrix}
    (hX : IsAlgebraicallySlice X) : IsSquare (eval₂ (RingHom.id ℤ) (-1 : ℤˣ) (alexander X.2)) := by
  obtain ⟨Y, hXY, hY⟩ := (isAlgebraicallySlice_iff X).mp hX
  exact hXY.alexander_eq ▸ hY.isSquare_eval₂_neg_one_alexander

/-- **Robertello's odd-square theorem** for algebraically slice integral square matrices with
`det(X.2 - X.2ᵀ) = ±1`: `Δ_{X.2}(-1) = (2k + 1) ^ 2` for some `k : ℤ`. -/
theorem IsAlgebraicallySlice.exists_eval₂_neg_one_alexander_eq_odd_sq {X : IntegralSquareMatrix}
    (hX : IsAlgebraicallySlice X) (hdet : IsUnit (X.2 - X.2ᵀ).det) :
    ∃ k : ℤ, eval₂ (RingHom.id ℤ) (-1 : ℤˣ) (alexander X.2) = (2 * k + 1) ^ 2 :=
  let ⟨_, hf, hf1⟩ := hX.exists_alexander_eq_mul_invert_and_eval₂_one_sq hdet
  odd_sq_of_eq_mul_invert_of_eval₂_one_sq_eq_one hf hf1

/-- **Robertello's modulo-`8` congruence** for algebraically slice integral square matrices with
`det(X.2 - X.2ᵀ) = ±1`: `Δ_{X.2}(-1) ≡ 1 [ZMOD 8]`. -/
theorem IsAlgebraicallySlice.eval₂_neg_one_alexander_modEq_eight {X : IntegralSquareMatrix}
    (hX : IsAlgebraicallySlice X) (hdet : IsUnit (X.2 - X.2ᵀ).det) :
    eval₂ (RingHom.id ℤ) (-1 : ℤˣ) (alexander X.2) ≡ 1 [ZMOD 8] := by
  obtain ⟨k, hk⟩ := hX.exists_eval₂_neg_one_alexander_eq_odd_sq hdet
  change eval₂ (RingHom.id ℤ) (-1 : ℤˣ) (alexander X.2) % 8 = 1 % 8; rw [hk, odd_sq_mod_eight]; rfl

/-- Remainder form of Robertello's modulo-`8` theorem for algebraically slice matrices. -/
theorem IsAlgebraicallySlice.eval₂_neg_one_alexander_mod_eight {X : IntegralSquareMatrix}
    (hX : IsAlgebraicallySlice X) (hdet : IsUnit (X.2 - X.2ᵀ).det) :
    eval₂ (RingHom.id ℤ) (-1 : ℤˣ) (alexander X.2) % 8 = 1 :=
  hX.eval₂_neg_one_alexander_modEq_eight hdet

end IntegralSquareMatrix

/-! ### Tristram–Levine, classical Murasugi, and averaged signature obstructions -/

section TristramLevineObstruction

/-- For a real metabolic Seifert matrix `V`, the Tristram–Levine signature vanishes at `ω = 1` and
at every `ω : Circle` that is not a root of `alexander V`. -/
theorem IsMetabolicSeifertMatrix.tristramLevineSignature_eq_zero {ι : Type*} [Fintype ι]
    [DecidableEq ι] {V : Matrix ι ι ℝ} (hV : IsMetabolicSeifertMatrix V) (ω : Circle)
    (hω : ω = 1 ∨ eval₂ Complex.ofRealHom (Circle.toUnits ω) (alexander V) ≠ 0) :
    tristramLevineSignature V ω = 0 := by
  rcases hω with rfl | hΔ
  · exact tristramLevineSignature_one V
  · obtain ⟨g, e, P, hP, hzero⟩ := (isMetabolicSeifertMatrix_iff V).mp hV
    rw [← tristramLevineSignature_submatrix_equiv_self e V]
    refine Matrix.tristramLevineSignature_eq_zero_of_congr_zero_block
      (V.submatrix e.symm e.symm) P hP hzero ω ?_
    rwa [Matrix.alexander_submatrix_equiv_self]

/-- Integer specialization of `IsMetabolicSeifertMatrix.tristramLevineSignature_eq_zero`. -/
theorem IsMetabolicSeifertMatrix.tristramLevineSignature_map_eq_zero {ι : Type*} [Fintype ι]
    [DecidableEq ι] {V : Matrix ι ι ℤ} (hV : IsMetabolicSeifertMatrix V) (ω : Circle)
    (hω : ω = 1 ∨ eval₂ (Int.castRingHom ℂ) (Circle.toUnits ω) (alexander V) ≠ 0) :
    tristramLevineSignature (V.map (Int.castRingHom ℝ)) ω = 0 := by
  refine (hV.map (Int.castRingHom ℝ)).tristramLevineSignature_eq_zero ω ?_
  refine hω.imp id fun hΔ ↦ ?_
  have hcast : Complex.ofRealHom.comp (Int.castRingHom ℝ) = Int.castRingHom ℂ :=
    RingHom.ext_int _ _
  rwa [eval₂_alexander_map, hcast]

/-- **Tristram–Levine signature obstruction**: if `X : IntegralSquareMatrix` is algebraically
slice, then `σ_ω(X) = 0` at `ω = 1` and at every `ω : Circle` where `Δ_X(ω) ≠ 0` in `ℂ`. -/
theorem IntegralSquareMatrix.IsAlgebraicallySlice.tristramLevineSignature_eq_zero
    {X : IntegralSquareMatrix} (hX : IsAlgebraicallySlice X) (ω : Circle)
    (hω : ω = 1 ∨ eval₂ (Int.castRingHom ℂ) (Circle.toUnits ω) (alexander X.2) ≠ 0) :
    tristramLevineSignature (X.2.map ((↑) : ℤ → ℝ)) ω = 0 := by
  obtain ⟨Y, hXY, hY⟩ := (IntegralSquareMatrix.isAlgebraicallySlice_iff X).mp hX
  rw [hXY.tristramLevineSignature_eq]
  change tristramLevineSignature (Y.2.map (Int.castRingHom ℝ)) ω = 0
  refine hY.tristramLevineSignature_map_eq_zero ω ?_
  rwa [← hXY.alexander_eq]

end TristramLevineObstruction

section OrderedFieldSignature

variable {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]

private lemma signature_fromBlocks_zero_diagonal_symm {κ : Type*} [Fintype κ]
    (M : Matrix κ κ 𝕜) :
    Matrix.signature (Matrix.fromBlocks (0 : Matrix κ κ 𝕜) M Mᵀ 0) = 0 := by
  classical
  let P : Matrix (κ ⊕ κ) (κ ⊕ κ) 𝕜 := Matrix.fromBlocks 1 0 0 (-1)
  have hP : IsUnit P.det := by simp [P, det_neg]
  have hcong : P * Matrix.fromBlocks 0 M Mᵀ 0 * Pᵀ = -Matrix.fromBlocks 0 M Mᵀ 0 := by
    simp [P, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_neg]
  have hs := Matrix.signature_congr hP (Matrix.fromBlocks 0 M Mᵀ 0)
  rw [hcong, Matrix.signature_neg] at hs
  omega

private lemma signature_eq_zero_of_symm_fromBlocks_zero₁₁ {κ : Type*} [Fintype κ] [DecidableEq κ]
    {M D : Matrix κ κ 𝕜} (hD : Dᵀ = D)
    (hdet : (Matrix.fromBlocks (0 : Matrix κ κ 𝕜) M Mᵀ D).det ≠ 0) :
    Matrix.signature (Matrix.fromBlocks (0 : Matrix κ κ 𝕜) M Mᵀ D) = 0 := by
  have hMdet : M.det ≠ 0 := by
    rw [Matrix.det_fromBlocks_zero₁₁_same, Matrix.det_transpose] at hdet
    exact fun h0 ↦ hdet (by rw [h0, mul_zero])
  have hM : IsUnit M.det := isUnit_iff_ne_zero.mpr hMdet
  let X : Matrix κ κ 𝕜 := (-(2 : 𝕜)⁻¹) • (D * M⁻¹)
  have hXM : X * M = (-(2 : 𝕜)⁻¹) • D := by
    simp only [X, smul_mul, nonsing_inv_mul_cancel_right _ _ hM]
  have hMX : Mᵀ * Xᵀ = (-(2 : 𝕜)⁻¹) • D := by
    have h := congrArg Matrix.transpose hXM
    simpa only [transpose_mul, transpose_smul, hD] using h
  have hcancel : Mᵀ * Xᵀ + (X * M + D) = 0 := by
    rw [hXM, hMX]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply]
    ring
  let Q : Matrix (κ ⊕ κ) (κ ⊕ κ) 𝕜 := Matrix.fromBlocks 1 0 X 1
  have hQ : IsUnit Q.det := by simp [Q]
  have hcong : Q * Matrix.fromBlocks 0 M Mᵀ D * Qᵀ = Matrix.fromBlocks 0 M Mᵀ 0 := by
    simp [Q, fromBlocks_transpose, fromBlocks_multiply, hcancel]
  rw [← Matrix.signature_congr hQ, hcong, signature_fromBlocks_zero_diagonal_symm]

/-- **Murasugi signature obstruction over linearly ordered fields**: if `V : Matrix ι ι 𝕜` is
metabolic and its symmetrization `V + Vᵀ` is nonsingular (`(V + Vᵀ).det ≠ 0`), then
`Matrix.signature V = 0`. -/
theorem IsMetabolicSeifertMatrix.signature_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : Matrix ι ι 𝕜} (hV : IsMetabolicSeifertMatrix V) (hdet : (V + Vᵀ).det ≠ 0) :
    Matrix.signature V = 0 := by
  obtain ⟨g, e, P, hP, hzero⟩ := (isMetabolicSeifertMatrix_iff V).mp hV
  let W : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) 𝕜 := P * V.submatrix e.symm e.symm * Pᵀ
  have hSW : W + Wᵀ = P * (V + Vᵀ).submatrix e.symm e.symm * Pᵀ := by
    have h1 : (V + Vᵀ).submatrix e.symm e.symm =
        V.submatrix e.symm e.symm + (V.submatrix e.symm e.symm)ᵀ := rfl
    have h2 : Wᵀ = P * (V.submatrix e.symm e.symm)ᵀ * Pᵀ := by
      simp [W, Matrix.transpose_mul, Matrix.mul_assoc]
    rw [h1, h2]
    simp only [W, Matrix.mul_add, Matrix.add_mul]
  have hdetW : (W + Wᵀ).det ≠ 0 := by
    rw [hSW, det_mul, det_mul, det_transpose, det_submatrix_equiv_self]
    exact mul_ne_zero (mul_ne_zero hP.ne_zero hdet) hP.ne_zero
  let M : Matrix (Fin g) (Fin g) 𝕜 := W.toBlocks₁₂ + W.toBlocks₂₁ᵀ
  let D : Matrix (Fin g) (Fin g) 𝕜 := W.toBlocks₂₂ + W.toBlocks₂₂ᵀ
  have hW_block : W + Wᵀ = Matrix.fromBlocks 0 M Mᵀ D := by
    have hW0 : W = Matrix.fromBlocks 0 W.toBlocks₁₂ W.toBlocks₂₁ W.toBlocks₂₂ := by
      rw [← hzero]
      exact W.fromBlocks_toBlocks.symm
    conv_lhs => rw [hW0]
    simp [M, D, fromBlocks_transpose, fromBlocks_add, add_comm]
  have hD : Dᵀ = D := by simp [D, add_comm]
  have hsig : Matrix.signature V = Matrix.signature (W + Wᵀ) := by
    rw [Matrix.signature_add_transpose, ← Matrix.signature_submatrix_equiv_self e V,
      ← Matrix.signature_congr hP]
  rw [hsig, hW_block]
  exact signature_eq_zero_of_symm_fromBlocks_zero₁₁ hD (hW_block ▸ hdetW)

/-- One elementary S-equivalence move preserves `Matrix.signature` over any linearly ordered
field `𝕜`. -/
theorem IntegralSquareMatrix.IsMove.signature_eq {X Y : IntegralSquareMatrix}
    (h : IntegralSquareMatrix.IsMove X Y) :
    Matrix.signature (X.2.map ((↑) : ℤ → 𝕜)) = Matrix.signature (Y.2.map ((↑) : ℤ → 𝕜)) := by
  cases h with
  | congr V P hP =>
      have hP' : IsUnit (P.map (Int.castRingHom 𝕜)).det :=
        RingHom.map_det (Int.castRingHom 𝕜) P ▸ hP.map (Int.castRingHom 𝕜)
      change Matrix.signature (V.map (Int.castRingHom 𝕜)) =
        Matrix.signature ((P * V * Pᵀ).map (Int.castRingHom 𝕜))
      rw [Matrix.map_mul, Matrix.map_mul, transpose_map, Matrix.signature_congr hP']
  | enlargeColumn V ξ =>
      change Matrix.signature (V.map (Int.castRingHom 𝕜)) =
        Matrix.signature ((enlargeColumnFin V ξ).map (Int.castRingHom 𝕜))
      rw [map_enlargeColumnFin, enlargeColumnFin_def, Matrix.signature_submatrix_equiv_self,
        signature_enlargeColumn]
  | enlargeRow V η =>
      change Matrix.signature (V.map (Int.castRingHom 𝕜)) =
        Matrix.signature ((enlargeRowFin V η).map (Int.castRingHom 𝕜))
      rw [map_enlargeRowFin, enlargeRowFin_def, Matrix.signature_submatrix_equiv_self,
        signature_enlargeRow]

/-- **S-equivalence invariance of `Matrix.signature`** over any linearly ordered field `𝕜`. -/
theorem IntegralSquareMatrix.SEquivalent.signature_eq {X Y : IntegralSquareMatrix}
    (h : IntegralSquareMatrix.SEquivalent X Y) :
    Matrix.signature (X.2.map ((↑) : ℤ → 𝕜)) = Matrix.signature (Y.2.map ((↑) : ℤ → 𝕜)) :=
  Relation.eqvGen_le
    (r' := Setoid.ker fun Z : IntegralSquareMatrix ↦ Matrix.signature (Z.2.map ((↑) : ℤ → 𝕜)))
    (fun _ _ hmove ↦ hmove.signature_eq) X Y h

/-- Whenever `Δ_V(-1) ≠ 0`, the symmetrized matrix `V + Vᵀ` is nonsingular over every linearly
ordered field `𝕜` (such as `ℚ` or `ℝ`). -/
theorem det_map_add_transpose_ne_zero_of_eval₂_neg_one_alexander_ne_zero {ι : Type*} [Fintype ι]
    [DecidableEq ι] {V : Matrix ι ι ℤ}
    (hΔ : eval₂ (RingHom.id ℤ) (-1 : ℤˣ) (alexander V) ≠ 0) :
    (V.map (Int.castRingHom 𝕜) + (V.map (Int.castRingHom 𝕜))ᵀ).det ≠ 0 := by
  have hdetZ : (V + Vᵀ).det ≠ 0 := fun h0 ↦ hΔ (by
    rw [eval₂_neg_one_alexander_eq_det, h0, mul_zero])
  have hmap : V.map (Int.castRingHom 𝕜) + (V.map (Int.castRingHom 𝕜))ᵀ =
      (V + Vᵀ).map (Int.castRingHom 𝕜) := by ext; simp
  rw [hmap, ← RingHom.mapMatrix_apply, ← RingHom.map_det, Int.coe_castRingHom]
  exact Int.cast_ne_zero.mpr hdetZ

/-- **Classical Murasugi signature obstruction** for metabolic integer matrices (`Δ_V(-1) ≠ 0`). -/
theorem IsMetabolicSeifertMatrix.signature_map_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : Matrix ι ι ℤ} (hV : IsMetabolicSeifertMatrix V)
    (hΔ : eval₂ (RingHom.id ℤ) (-1 : ℤˣ) (alexander V) ≠ 0) :
    Matrix.signature (V.map ((↑) : ℤ → 𝕜)) = 0 := by
  change Matrix.signature (V.map (Int.castRingHom 𝕜)) = 0
  exact (hV.map (Int.castRingHom 𝕜)).signature_eq_zero
    (det_map_add_transpose_ne_zero_of_eval₂_neg_one_alexander_ne_zero hΔ)

/-- For a metabolic integer matrix with unimodular intersection form `IsUnit (V - Vᵀ).det`,
`Matrix.signature (V.map (↑)) = 0` unconditionally over every linearly ordered field `𝕜`. -/
theorem IsMetabolicSeifertMatrix.signature_map_eq_zero_of_isUnit_det {ι : Type*} [Fintype ι]
    [DecidableEq ι] {V : Matrix ι ι ℤ} (hV : IsMetabolicSeifertMatrix V)
    (hdet : IsUnit (V - Vᵀ).det) :
    Matrix.signature (V.map ((↑) : ℤ → 𝕜)) = 0 :=
  hV.signature_map_eq_zero fun h0 ↦ by
    have hmod := hV.eval₂_neg_one_alexander_mod_eight hdet; rw [h0] at hmod; omega

/-- **Classical Murasugi signature obstruction**: if `X` is algebraically slice and
`Δ_{X.2}(-1) ≠ 0`, then `Matrix.signature (X.2.map (↑)) = 0` over every linearly ordered field `𝕜`
(including `ℚ` and `ℝ`). -/
theorem IntegralSquareMatrix.IsAlgebraicallySlice.signature_eq_zero {X : IntegralSquareMatrix}
    (hX : IntegralSquareMatrix.IsAlgebraicallySlice X)
    (hΔ : eval₂ (RingHom.id ℤ) (-1 : ℤˣ) (alexander X.2) ≠ 0) :
    Matrix.signature (X.2.map ((↑) : ℤ → 𝕜)) = 0 := by
  obtain ⟨Y, hXY, hY⟩ := (IntegralSquareMatrix.isAlgebraicallySlice_iff X).mp hX
  rw [hXY.signature_eq]; refine hY.signature_map_eq_zero ?_; rwa [← hXY.alexander_eq]

/-- For an algebraically slice matrix `X` with `det(X.2 - X.2ᵀ) = ±1`, `Δ_{X.2}(-1) ≡ 1 (mod 8)` is
automatically nonzero and `Matrix.signature (X.2.map (↑)) = 0` over every linearly ordered field
`𝕜`. -/
theorem IntegralSquareMatrix.IsAlgebraicallySlice.signature_eq_zero_of_isUnit_det
    {X : IntegralSquareMatrix} (hX : IntegralSquareMatrix.IsAlgebraicallySlice X)
    (hdet : IsUnit (X.2 - X.2ᵀ).det) :
    Matrix.signature (X.2.map ((↑) : ℤ → 𝕜)) = 0 :=
  hX.signature_eq_zero fun h0 ↦ by
    have hmod := hX.eval₂_neg_one_alexander_mod_eight hdet; rw [h0] at hmod; omega

end OrderedFieldSignature

section AveragedSignatureObstruction

/-- An injective ring homomorphism preserves and reflects vanishing of the Alexander polynomial. -/
theorem alexander_map_eq_zero_iff_of_injective {R S ι : Type*} [CommRing R] [CommRing S]
    [Fintype ι] [DecidableEq ι] {f : R →+* S} (hf : Function.Injective f) (V : Matrix ι ι R) :
    alexander (V.map f) = 0 ↔ alexander V = 0 := by
  rw [← map_alexander]
  exact map_eq_zero_iff _ (by
    rw [AddMonoidAlgebra.coe_mapRingHom]
    exact AddMonoidAlgebra.map_injective f.toAddMonoidHom hf)

/-- Over any characteristic-zero commutative ring `S`, `alexander (V.map (Int.castRingHom S))`
vanishes if and only if `alexander V = 0`. -/
theorem alexander_map_castRingHom_eq_zero_iff {S ι : Type*} [CommRing S] [CharZero S]
    [Fintype ι] [DecidableEq ι] (V : Matrix ι ι ℤ) :
    alexander (V.map (Int.castRingHom S)) = 0 ↔ alexander V = 0 :=
  alexander_map_eq_zero_iff_of_injective Int.cast_injective V

/-- Over any characteristic-zero commutative ring `S`, `alexander (V.map ((↑) : ℤ → S))` vanishes
if and only if `alexander V = 0`. -/
@[simp] theorem alexander_map_intCast_eq_zero_iff {S ι : Type*} [CommRing S] [CharZero S]
    [Fintype ι] [DecidableEq ι] (V : Matrix ι ι ℤ) :
    alexander (V.map ((↑) : ℤ → S)) = 0 ↔ alexander V = 0 :=
  alexander_map_castRingHom_eq_zero_iff V

/-- Negating a finite square matrix preserves and reflects vanishing of its Alexander polynomial
(for arbitrary finite size, even or odd). -/
@[simp] theorem alexander_neg_eq_zero_iff {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    (V : Matrix ι ι R) :
    alexander (-V) = 0 ↔ alexander V = 0 := by
  have hneg : alexanderMatrix (-V) = -alexanderMatrix V := by
    refine Matrix.ext fun i j ↦ ?_
    simp only [alexanderMatrix_apply, Matrix.neg_apply, map_neg]; ring
  rw [alexander_def, alexander_def, hneg, Matrix.det_neg, ← mul_assoc,
    mul_comm (T _), mul_assoc, (isUnit_one.neg.pow (Fintype.card ι)).mul_right_eq_zero]

/-- Over an integral domain `R`, a block-diagonal matrix whose diagonal blocks both have nonzero
Alexander polynomial has nonzero Alexander polynomial (for arbitrary finite block sizes). -/
theorem alexander_fromBlocks_zero_ne_zero {R ι κ : Type*} [CommRing R] [IsDomain R]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {V : Matrix ι ι R} {W : Matrix κ κ R}
    (hV : alexander V ≠ 0) (hW : alexander W ≠ 0) :
    alexander (Matrix.fromBlocks V 0 0 W) ≠ 0 := by
  rw [alexander_def, (isUnit_T _).mul_right_eq_zero.ne] at hV hW ⊢
  rw [alexanderMatrix_fromBlocks_zero, Matrix.det_fromBlocks_zero₂₁]
  exact mul_ne_zero hV hW

/-- Negating an integral square matrix preserves and reflects vanishing of its Alexander
polynomial. -/
@[simp] theorem IntegralSquareMatrix.alexander_neg_eq_zero_iff (X : IntegralSquareMatrix) :
    alexander (IntegralSquareMatrix.neg X).2 = 0 ↔ alexander X.2 = 0 :=
  TauCeti.KnotTheory.alexander_neg_eq_zero_iff X.2

/-- The orthogonal block sum of two integral square matrices with nonzero Alexander polynomials has
nonzero Alexander polynomial. -/
theorem IntegralSquareMatrix.alexander_orthogonalSum_ne_zero {X Y : IntegralSquareMatrix}
    (hX : alexander X.2 ≠ 0) (hY : alexander Y.2 ≠ 0) :
    alexander (IntegralSquareMatrix.orthogonalSum X Y).2 ≠ 0 := by
  change alexander ((Matrix.fromBlocks X.2 0 0 Y.2).submatrix
    finSumFinEquiv.symm finSumFinEquiv.symm) ≠ 0
  rw [Matrix.alexander_submatrix_equiv_self]
  exact alexander_fromBlocks_zero_ne_zero hX hY

/-- For a real metabolic Seifert matrix `V` with nonzero Alexander polynomial, the averaged
Tristram–Levine signature vanishes identically on the entire unit circle. -/
theorem IsMetabolicSeifertMatrix.averagedTristramLevineSignature_eq_zero {ι : Type*} [Fintype ι]
    [DecidableEq ι] {V : Matrix ι ι ℝ} (hV : IsMetabolicSeifertMatrix V) (hΔ : alexander V ≠ 0)
    (ω : Circle) :
    averagedTristramLevineSignature V ω = 0 := by
  obtain ⟨g, e, P, hP, hzero⟩ := (isMetabolicSeifertMatrix_iff V).mp hV
  rw [← averagedTristramLevineSignature_submatrix_equiv_self e V]
  refine averagedTristramLevineSignature_eq_zero_of_congr_zero_block hP hzero ?_
  refine eventually_det_tristramLevineForm_ne_zero ?_ ω
  rwa [Matrix.alexander_submatrix_equiv_self]

/-- Integer specialization of `IsMetabolicSeifertMatrix.averagedTristramLevineSignature_eq_zero`. -/
theorem IsMetabolicSeifertMatrix.averagedTristramLevineSignature_map_eq_zero {ι : Type*}
    [Fintype ι] [DecidableEq ι] {V : Matrix ι ι ℤ} (hV : IsMetabolicSeifertMatrix V)
    (hΔ : alexander V ≠ 0) (ω : Circle) :
    averagedTristramLevineSignature (V.map ((↑) : ℤ → ℝ)) ω = 0 := by
  change averagedTristramLevineSignature (V.map (Int.castRingHom ℝ)) ω = 0
  exact (hV.map (Int.castRingHom ℝ)).averagedTristramLevineSignature_eq_zero
    ((alexander_map_castRingHom_eq_zero_iff V).not.mpr hΔ) ω

namespace IntegralSquareMatrix

/-- **Averaged Tristram–Levine signature obstruction**: for every algebraically slice
`X : IntegralSquareMatrix` with `alexander X.2 ≠ 0`, the averaged Tristram–Levine signature
vanishes identically on `Circle`. -/
theorem IsAlgebraicallySlice.averagedTristramLevineSignature_eq_zero
    {X : IntegralSquareMatrix} (hX : IsAlgebraicallySlice X)
    (hΔ : alexander X.2 ≠ 0) (ω : Circle) :
    averagedTristramLevineSignature (X.2.map ((↑) : ℤ → ℝ)) ω = 0 := by
  obtain ⟨Y, hXY, hY⟩ := (isAlgebraicallySlice_iff X).mp hX
  rw [hXY.averagedTristramLevineSignature_eq]
  refine hY.averagedTristramLevineSignature_map_eq_zero ?_ ω
  rwa [← hXY.alexander_eq]

/-- Whenever `(X.2 - X.2ᵀ).det ≠ 0` (in particular for any knot Seifert matrix with
`det(V - Vᵀ) = ±1`), `alexander X.2 ≠ 0` automatically and the averaged Tristram–Levine signature
of an algebraically slice `X` vanishes identically on `Circle`. -/
theorem IsAlgebraicallySlice.averagedTristramLevineSignature_eq_zero_of_det_ne_zero
    {X : IntegralSquareMatrix} (hX : IsAlgebraicallySlice X)
    (hdet : (X.2 - X.2ᵀ).det ≠ 0) (ω : Circle) :
    averagedTristramLevineSignature (X.2.map ((↑) : ℤ → ℝ)) ω = 0 :=
  hX.averagedTristramLevineSignature_eq_zero
    (fun h0 ↦ hdet (by rw [← eval₂_one_alexander X.2, h0, map_zero])) ω

end IntegralSquareMatrix

/-- **Algebraic concordance invariance of the averaged Tristram–Levine signature**: if `X` and `Y`
are algebraically concordant and both have nonzero Alexander polynomials, then
`σ_ω^avg(X) = σ_ω^avg(Y)` for every `ω : Circle`. -/
theorem IntegralSquareMatrix.AlgebraicallyConcordant.averagedTristramLevineSignature_eq
    {X Y : IntegralSquareMatrix} (hXY : IntegralSquareMatrix.AlgebraicallyConcordant X Y)
    (hΔX : alexander X.2 ≠ 0) (hΔY : alexander Y.2 ≠ 0) (ω : Circle) :
    averagedTristramLevineSignature (X.2.map ((↑) : ℤ → ℝ)) ω =
      averagedTristramLevineSignature (Y.2.map ((↑) : ℤ → ℝ)) ω := by
  have hΔsum :
      alexander (IntegralSquareMatrix.orthogonalSum X (IntegralSquareMatrix.neg Y)).2 ≠ 0 :=
    IntegralSquareMatrix.alexander_orthogonalSum_ne_zero hΔX
      ((IntegralSquareMatrix.alexander_neg_eq_zero_iff Y).not.mpr hΔY)
  have hzero := ((IntegralSquareMatrix.algebraicallyConcordant_iff X Y).mp
    hXY).averagedTristramLevineSignature_eq_zero hΔsum ω
  have hVX : ∀ᶠ z : Circle in 𝓝[≠] ω,
      (tristramLevineForm (X.2.map ((↑) : ℤ → ℝ)) z).det ≠ 0 :=
    eventually_det_tristramLevineForm_ne_zero (by simpa using hΔX) ω
  have hVY : ∀ᶠ z : Circle in 𝓝[≠] ω,
      (tristramLevineForm (-(Y.2.map ((↑) : ℤ → ℝ))) z).det ≠ 0 :=
    (eventually_det_tristramLevineForm_ne_zero (by simpa using hΔY) ω).mono
      fun z hz ↦ (det_tristramLevineForm_neg_ne_zero_iff _ z).mpr hz
  rw [IntegralSquareMatrix.map_orthogonalSum_intCast, IntegralSquareMatrix.map_neg_intCast] at hzero
  have hzero' : averagedTristramLevineSignature
      ((Matrix.fromBlocks (X.2.map ((↑) : ℤ → ℝ)) 0 0 (-(Y.2.map ((↑) : ℤ → ℝ)))).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm) ω = 0 := hzero
  rw [averagedTristramLevineSignature_submatrix_equiv_self,
    averagedTristramLevineSignature_fromBlocks_zero hVX hVY,
    averagedTristramLevineSignature_neg] at hzero'
  linarith

end AveragedSignatureObstruction

/-! ### Concrete `2 × 2` knot Seifert matrix witnesses -/

section Witnesses

/-- The genus-one Seifert matrix `Matrix.of ![![1, 0], ![1, -2]]` of the stevedore knot `6₁`, a
nontrivial slice knot. -/
def stevedoreSeifertMatrix : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![1, 0], ![1, -2]]

/-- Defining formula for `stevedoreSeifertMatrix`. -/
theorem stevedoreSeifertMatrix_def : stevedoreSeifertMatrix = Matrix.of ![![1, 0], ![1, -2]] := rfl

/-- Entrywise evaluation of `stevedoreSeifertMatrix`. -/
@[simp, grind =] theorem stevedoreSeifertMatrix_apply (i j : Fin 2) :
    stevedoreSeifertMatrix i j = Matrix.of ![![(1 : ℤ), 0], ![1, -2]] i j := rfl

/-- `stevedoreSeifertMatrix` mapped into an arbitrary additive group with one. -/
@[simp] theorem map_stevedoreSeifertMatrix {S : Type*} [AddGroupWithOne S] :
    stevedoreSeifertMatrix.map ((↑) : ℤ → S) = Matrix.of ![![1, 0], ![1, -2]] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- The skew-symmetric intersection form of `stevedoreSeifertMatrix` has determinant `1`. -/
theorem det_sub_transpose_stevedoreSeifertMatrix :
    (stevedoreSeifertMatrix - stevedoreSeifertMatrixᵀ).det = 1 := by rw [Matrix.det_fin_two]; simp

/-- The Conway-normalized Alexander polynomial of the stevedore knot `6₁` is `-2 T + 5 - 2 T⁻¹`. -/
theorem alexander_stevedoreSeifertMatrix :
    alexander stevedoreSeifertMatrix = -2 * T 1 + 5 - 2 * T (-1) := by
  rw [alexander_fin_two]; simp; ring

/-- Explicit Fox–Milnor factorization `Δ_{6₁}(T) = (2 T - 1)(2 T⁻¹ - 1)`. -/
theorem alexander_stevedoreSeifertMatrix_factorization :
    alexander stevedoreSeifertMatrix = (2 * T 1 - 1) * invert (2 * T 1 - 1) := by
  have hT : (T 1 : ℤ[T;T⁻¹]) * T (-1) = 1 := by rw [← T_add]; norm_num
  rw [alexander_stevedoreSeifertMatrix]
  simp only [map_sub, map_mul, map_ofNat, map_one, invert_T]
  linear_combination -4 * hT

/-- The determinant `Δ_{6₁}(-1)` of the stevedore knot equals `9 = 3² ≡ 1 (mod 8)`. -/
theorem eval₂_neg_one_alexander_stevedoreSeifertMatrix :
    eval₂ (RingHom.id ℤ) (-1 : ℤˣ) (alexander stevedoreSeifertMatrix) = 9 := by
  rw [alexander_stevedoreSeifertMatrix]; simp [eval₂_T, map_ofNat]

/-- The stevedore Seifert matrix has nontrivial Alexander polynomial `Δ_{6₁}(T) ≠ 1`. -/
theorem alexander_stevedoreSeifertMatrix_ne_one :
    alexander stevedoreSeifertMatrix ≠ 1 := by
  intro h
  have heval := congrArg (eval₂ (RingHom.id ℤ) (-1 : ℤˣ)) h
  rw [eval₂_neg_one_alexander_stevedoreSeifertMatrix, map_one] at heval
  omega

/-- The stevedore Seifert matrix `V_{6₁}` is metabolic (via `P = !![1, 1; 0, 1]`). -/
theorem isMetabolicSeifertMatrix_stevedoreSeifertMatrix :
    IsMetabolicSeifertMatrix stevedoreSeifertMatrix := by
  rw [isMetabolicSeifertMatrix_iff]
  let σ : Fin 2 ≃ Fin 1 ⊕ Fin 1 := (finSumFinEquiv (m := 1) (n := 1)).symm
  let P : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℤ := Matrix.fromBlocks 1 1 0 1
  refine ⟨1, σ, P, by simp [P], Matrix.ext fun i j ↦ ?_⟩
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
  have h0 : σ.symm (Sum.inl 0) = 0 := rfl
  have h1 : σ.symm (Sum.inr 0) = 1 := rfl
  simp [P, toBlocks₁₁, Matrix.mul_apply, Fintype.sum_sum_type, h0, h1]

/-- The stevedore Seifert matrix `(2, V_{6₁})` is algebraically slice. -/
theorem isAlgebraicallySlice_stevedoreSeifertMatrix :
    IntegralSquareMatrix.IsAlgebraicallySlice ⟨2, stevedoreSeifertMatrix⟩ :=
  isMetabolicSeifertMatrix_stevedoreSeifertMatrix.isAlgebraicallySlice

/-- The classical Murasugi signature of `stevedoreSeifertMatrix` vanishes over every linearly
ordered field `𝕜`. -/
theorem signature_stevedoreSeifertMatrix {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] :
    Matrix.signature (stevedoreSeifertMatrix.map ((↑) : ℤ → 𝕜)) = 0 :=
  isMetabolicSeifertMatrix_stevedoreSeifertMatrix.signature_map_eq_zero_of_isUnit_det
    (by rw [det_sub_transpose_stevedoreSeifertMatrix]; exact isUnit_one)

/-- The averaged Tristram–Levine signature of `stevedoreSeifertMatrix` vanishes at every point on
`Circle`. -/
theorem averagedTristramLevineSignature_stevedoreSeifertMatrix_eq_zero (ω : Circle) :
    averagedTristramLevineSignature (stevedoreSeifertMatrix.map ((↑) : ℤ → ℝ)) ω = 0 :=
  isAlgebraicallySlice_stevedoreSeifertMatrix.averagedTristramLevineSignature_eq_zero_of_det_ne_zero
    (by rw [det_sub_transpose_stevedoreSeifertMatrix]; exact one_ne_zero) ω

/-- The skew-symmetric intersection form of `trefoilSeifertMatrix` has determinant `1`. -/
theorem det_sub_transpose_trefoilSeifertMatrix :
    (trefoilSeifertMatrix - trefoilSeifertMatrixᵀ).det = 1 := by rw [Matrix.det_fin_two]; simp

/-- For the right-handed trefoil `3₁`, `Δ_{3₁}(-1) = -3`. -/
theorem eval₂_neg_one_alexander_trefoilSeifertMatrix :
    eval₂ (RingHom.id ℤ) (-1 : ℤˣ) (alexander trefoilSeifertMatrix) = -3 := by
  rw [alexander_trefoilSeifertMatrix]; simp [eval₂_T]

/-- `-3` is not a square in `ℤ`. -/
private lemma not_isSquare_neg_three_int : ¬ IsSquare (-3 : ℤ) := fun ⟨m, hm⟩ ↦ by
  have := mul_self_nonneg m; omega

/-- The trefoil Seifert matrix `V_{3₁}` is not metabolic. -/
theorem not_isMetabolicSeifertMatrix_trefoilSeifertMatrix :
    ¬ IsMetabolicSeifertMatrix trefoilSeifertMatrix := fun h ↦
  not_isSquare_neg_three_int
    (eval₂_neg_one_alexander_trefoilSeifertMatrix ▸ h.isSquare_eval₂_neg_one_alexander)

/-- The trefoil Seifert matrix `(2, V_{3₁})` is not algebraically slice. -/
theorem not_isAlgebraicallySlice_trefoilSeifertMatrix :
    ¬ IntegralSquareMatrix.IsAlgebraicallySlice ⟨2, trefoilSeifertMatrix⟩ := fun h ↦
  not_isSquare_neg_three_int
    (eval₂_neg_one_alexander_trefoilSeifertMatrix ▸ h.isSquare_eval₂_neg_one_alexander)

/-- The skew-symmetric intersection form of `figureEightSeifertMatrix` has determinant `1`. -/
theorem det_sub_transpose_figureEightSeifertMatrix :
    (figureEightSeifertMatrix - figureEightSeifertMatrixᵀ).det = 1 := by
  rw [Matrix.det_fin_two]; simp

/-- **The Tristram–Levine signature of the figure-eight knot `4₁` vanishes at every point on the
unit circle**, even though `4₁` is not algebraically slice. -/
theorem tristramLevineSignature_figureEightSeifertMatrix_eq_zero (ω : Circle) :
    tristramLevineSignature (figureEightSeifertMatrix.map ((↑) : ℤ → ℝ)) ω = 0 := by
  change tristramLevineSignature (figureEightSeifertMatrix.map (Int.castRingHom ℝ)) ω = 0
  by_cases hω : ω = 1
  · subst hω; exact tristramLevineSignature_one _
  · let t : ℝ := if 0 < Complex.arg (ω : ℂ) then Complex.arg (ω : ℂ)
      else Complex.arg (ω : ℂ) + 2 * Real.pi
    have ht_exp : Circle.exp t = ω := by
      dsimp only [t]
      split_ifs with h
      · exact Circle.exp_arg ω
      · rw [Circle.exp_add_two_pi, Circle.exp_arg]
    have ht_mem : t ∈ Set.Ioo (0 : ℝ) (2 * Real.pi) := by
      dsimp only [t]
      split_ifs with h
      · exact ⟨h, by linarith [Complex.arg_le_pi (ω : ℂ), Real.pi_pos]⟩
      · have hne0 : Complex.arg (ω : ℂ) ≠ 0 := mt Circle.arg_eq_zero.mp hω
        have hlt0 : Complex.arg (ω : ℂ) < 0 := lt_of_le_of_ne (not_lt.mp h) hne0
        exact ⟨by linarith [Complex.neg_pi_lt_arg (ω : ℂ)], by linarith⟩
    have hdet : ∀ s ∈ Set.Ioo (0 : ℝ) (2 * Real.pi),
        (tristramLevineForm (figureEightSeifertMatrix.map (Int.castRingHom ℝ))
          (Circle.exp s : ℂ)).det ≠ 0 := by
      intro s hs
      refine det_tristramLevineForm_figureEightSeifertMatrix_ne_zero (Circle.exp s) ?_
      rw [Ne, Circle.exp_eq_one]
      rintro ⟨n, rfl⟩
      rcases lt_trichotomy n 0 with hn | rfl | hn
      · have : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hn
        nlinarith [hs.1, Real.pi_pos]
      · simp at hs
      · have : (1 : ℝ) ≤ n := by exact_mod_cast hn
        nlinarith [hs.2, Real.pi_pos]
    have hpi_mem : Real.pi ∈ Set.Ioo (0 : ℝ) (2 * Real.pi) :=
      ⟨Real.pi_pos, by linarith [Real.pi_pos]⟩
    have hpi_exp : (Circle.exp Real.pi : ℂ) = -1 := by
      simp [Circle.coe_exp, Complex.exp_pi_mul_I]
    have hconn := tristramLevineSignature_comp_eq_of_isPreconnected
      (figureEightSeifertMatrix.map (Int.castRingHom ℝ))
      (γ := fun s : ℝ ↦ (Circle.exp s : ℂ)) (by fun_prop) isPreconnected_Ioo hdet hpi_mem ht_mem
    rw [← ht_exp, hconn, hpi_exp, tristramLevineSignature_neg_one]
    exact signature_figureEightSeifertMatrix

/-- The averaged Tristram–Levine signature of the figure-eight knot `4₁` vanishes identically on
`Circle`. -/
theorem averagedTristramLevineSignature_figureEightSeifertMatrix_eq_zero (ω : Circle) :
    averagedTristramLevineSignature (figureEightSeifertMatrix.map ((↑) : ℤ → ℝ)) ω = 0 := by
  rw [averagedTristramLevineSignature_eq_of_eventually (a := 0) (b := 0)
    (Filter.Eventually.of_forall fun _ ↦
      tristramLevineSignature_figureEightSeifertMatrix_eq_zero _)
    (Filter.Eventually.of_forall fun _ ↦
      tristramLevineSignature_figureEightSeifertMatrix_eq_zero _)]
  simp

/-- For the figure-eight knot `4₁`, `Δ_{4₁}(-1) = 5`. -/
theorem eval₂_neg_one_alexander_figureEightSeifertMatrix :
    eval₂ (RingHom.id ℤ) (-1 : ℤˣ) (alexander figureEightSeifertMatrix) = 5 := by
  rw [alexander_figureEightSeifertMatrix]; simp [eval₂_T, map_ofNat]

/-- The figure-eight Seifert matrix `V_{4₁}` is not metabolic, despite having vanishing
Tristram–Levine signature everywhere on `Circle`. -/
theorem not_isMetabolicSeifertMatrix_figureEightSeifertMatrix :
    ¬ IsMetabolicSeifertMatrix figureEightSeifertMatrix := fun h ↦
  (Int.prime_iff_natAbs_prime.mpr (by decide)).not_isSquare
    (eval₂_neg_one_alexander_figureEightSeifertMatrix ▸ h.isSquare_eval₂_neg_one_alexander)

/-- The figure-eight Seifert matrix `(2, V_{4₁})` is not algebraically slice, separating the
Fox–Milnor/Robertello obstruction from the entire Tristram–Levine signature function. -/
theorem not_isAlgebraicallySlice_figureEightSeifertMatrix :
    ¬ IntegralSquareMatrix.IsAlgebraicallySlice ⟨2, figureEightSeifertMatrix⟩ := fun h ↦
  (Int.prime_iff_natAbs_prime.mpr (by decide)).not_isSquare
    (eval₂_neg_one_alexander_figureEightSeifertMatrix ▸ h.isSquare_eval₂_neg_one_alexander)

/-- Negative witness for algebraic concordance: the trefoil `(2, V_{3₁})` is not algebraically
concordant to the stevedore knot `(2, V_{6₁})`. -/
theorem not_algebraicallyConcordant_trefoil_stevedore :
    ¬ IntegralSquareMatrix.AlgebraicallyConcordant
      ⟨2, trefoilSeifertMatrix⟩ ⟨2, stevedoreSeifertMatrix⟩ := by
  intro h
  have hΔt : alexander trefoilSeifertMatrix ≠ 0 := fun h0 ↦ by
    have := eval₂_neg_one_alexander_trefoilSeifertMatrix; rw [h0, map_zero] at this; omega
  have hΔs : alexander stevedoreSeifertMatrix ≠ 0 := fun h0 ↦ by
    have := eval₂_neg_one_alexander_stevedoreSeifertMatrix; rw [h0, map_zero] at this; omega
  have heq := h.averagedTristramLevineSignature_eq hΔt hΔs (-1)
  rw [averagedTristramLevineSignature_stevedoreSeifertMatrix_eq_zero] at heq
  have hdet : (tristramLevineForm (trefoilSeifertMatrix.map (Int.castRingHom ℝ))
      ((-1 : Circle) : ℂ)).det ≠ 0 := by
    refine (det_tristramLevineForm_trefoilSeifertMatrix_ne_zero_iff (-1) ?_).mpr ?_
    · intro h1; have hc := congrArg (Subtype.val : Circle → ℂ) h1; norm_num at hc
    · norm_num
  have hval :
      averagedTristramLevineSignature (trefoilSeifertMatrix.map ((↑) : ℤ → ℝ)) (-1) = -2 := by
    change averagedTristramLevineSignature (trefoilSeifertMatrix.map (Int.castRingHom ℝ)) (-1) = -2
    have hcoe : ((-1 : Circle) : ℂ) = -1 := by simp
    rw [averagedTristramLevineSignature_eq_of_det_ne_zero hdet, hcoe,
      tristramLevineSignature_neg_one]
    exact_mod_cast signature_trefoilSeifertMatrix (𝕜 := ℝ)
  linarith

/-- The degenerate `2 × 2` singular metabolic matrix `Matrix.of ![![0, 0], ![0, 1]]`, witnessing
the necessity of nonsingularity in `IsMetabolicSeifertMatrix.signature_eq_zero`. -/
def singularMetabolicMatrix : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![0, 0], ![0, 1]]

/-- Defining formula for `singularMetabolicMatrix`. -/
theorem singularMetabolicMatrix_def :
    singularMetabolicMatrix = Matrix.of ![![0, 0], ![0, 1]] := rfl

/-- Entrywise evaluation of `singularMetabolicMatrix`. -/
@[simp, grind =] theorem singularMetabolicMatrix_apply (i j : Fin 2) :
    singularMetabolicMatrix i j = Matrix.of ![![(0 : ℤ), 0], ![0, 1]] i j := rfl

/-- `singularMetabolicMatrix` mapped into an arbitrary additive group with one. -/
@[simp] theorem map_singularMetabolicMatrix {S : Type*} [AddGroupWithOne S] :
    singularMetabolicMatrix.map ((↑) : ℤ → S) = Matrix.of ![![0, 0], ![0, 1]] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- `singularMetabolicMatrix` is metabolic (its top-left `1 × 1` block is `0`). -/
theorem isMetabolicSeifertMatrix_singularMetabolicMatrix :
    IsMetabolicSeifertMatrix singularMetabolicMatrix := by
  rw [isMetabolicSeifertMatrix_iff]
  let σ : Fin 2 ≃ Fin 1 ⊕ Fin 1 := (finSumFinEquiv (m := 1) (n := 1)).symm
  refine ⟨1, σ, 1, by simp, Matrix.ext fun i j ↦ ?_⟩
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
  have h0 : σ.symm (Sum.inl 0) = 0 := rfl
  simp [toBlocks₁₁, h0]

/-- The symmetrization of `singularMetabolicMatrix` is singular: `det(V_sing + V_singᵀ) = 0`. -/
theorem det_add_transpose_singularMetabolicMatrix :
    (singularMetabolicMatrix + singularMetabolicMatrixᵀ).det = 0 := by rw [Matrix.det_fin_two]; simp

/-- Despite being metabolic, `singularMetabolicMatrix` has nonzero Murasugi signature `1` over
every linearly ordered field `𝕜`. -/
theorem signature_singularMetabolicMatrix {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] :
    Matrix.signature (singularMetabolicMatrix.map ((↑) : ℤ → 𝕜)) = 1 := by
  have hd : singularMetabolicMatrix.map ((↑) : ℤ → 𝕜) = Matrix.diagonal ![0, 1] := by
    rw [map_singularMetabolicMatrix (S := 𝕜), Matrix.diagonal_fin_two]; rfl
  rw [hd, Matrix.signature_diagonal, Fin.sum_univ_two]
  norm_num

/-- Despite being metabolic, `singularMetabolicMatrix` has nonzero Tristram–Levine signature `1`
at `ω = -1`. -/
theorem tristramLevineSignature_singularMetabolicMatrix_neg_one :
    tristramLevineSignature (singularMetabolicMatrix.map ((↑) : ℤ → ℝ)) (-1) = 1 := by
  rw [tristramLevineSignature_neg_one, signature_singularMetabolicMatrix]

end Witnesses

end TauCeti.KnotTheory
