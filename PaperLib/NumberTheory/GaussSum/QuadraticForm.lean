module

public import PaperLib.NumberTheory.LegendreSymbol.GaussSum
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import TauCeti.LinearAlgebra.BilinearForm.Diagonalization

import PaperLib.FieldTheory.Finite.QuadraticInvolution
import TauCeti.Data.Matrix.DotProduct
import TauCeti.InformationTheory.Coding.CharacterSum
import TauCeti.LinearAlgebra.Matrix.GaussSum
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.LinearAlgebra.Matrix.Symmetric
import TauCeti.NumberTheory.LegendreSymbol.AddCharacter
import TauCeti.NumberTheory.LegendreSymbol.QuadraticChar.GaussSum
import TauCeti.NumberTheory.LegendreSymbol.QuadraticChar.Quadric

/-!
# Arbitrary-Rank Quadratic-Form Gauss Sums, Punctured Galois Sums, and Affine-Shift Fiber Counts

General-rank theory of quadratic-form additive character sums over odd finite fields $F$ and prime
fields $\mathbb{F}_p$ ($p \ne 2$), allowing degenerate symmetric matrices $H$:

1. **Diagonalization & congruence invariance**:
   rank invariance under congruence (`Matrix.rank_transpose_mul_mul_eq_of_isUnit`), arbitrary-rank
   diagonalization Gauss sums, `∑ t, ψ (t ^ 2) ≠ 0`, and `Matrix.IsSymm.diagQuadChar`.
2. **Exact `ZMod p` evaluations**:
   evaluations of $\sum_x e_p(a\, x^\top H x)$ via `ZMod.quadGaussSum`, `legendreSym`,
   `Complex.I`, $p \equiv 1, 3 \pmod 4$, even/odd rank cases, and Euclidean norms.
3. **Linear-shifted quadratic Gauss sums**:
   $(2 H y + b = 0) \vee (H z = 0 \land b \cdot z \ne 0)$ dichotomy, uniqueness of
   $\frac{1}{2} b \cdot y$, vanishing off $\mathrm{im}(2H)$, and completion-of-the-square on
   $\mathrm{im}(2H)$.
4. **Punctured Galois sums**:
   `Matrix.puncturedQuadGaussSum` over $a \in (\mathbb{Z}/p\mathbb{Z})^\times$ across all
   parity/vanishing regimes plus odd-rank sign symmetry for linear families.
5. **Affine-shift fiber counts**:
   `Matrix.IsSymm.countAffineShift` across rank $0$, even positive rank, and odd rank, plus the
   complex exponential-sum fiber bridge over `ZMod p`.

## Main declarations

- `FiniteField.sum_addChar_sq_ne_zero`
- `Matrix.rank_transpose_mul_mul_eq_of_isUnit`,
  `Matrix.rank_eq_card_filter_of_transpose_mul_mul_eq_diagonal`, `Matrix.IsSymm.diagQuadChar`,
  `Matrix.IsSymm.diagQuadChar_eq_of_transpose_mul_mul_eq_diagonal`,
  `Matrix.IsSymm.sum_addChar_dotProduct_mulVec_eq_diagQuadChar_mul`
- `Matrix.IsSymm.sum_stdAddChar_dotProduct_mulVec_eq`,
  `Matrix.IsSymm.sum_stdAddChar_dotProduct_mulVec_of_rank_eq_two_mul`,
  `Matrix.IsSymm.sum_stdAddChar_dotProduct_mulVec_of_rank_eq_two_mul_add_one`,
  `Matrix.IsSymm.norm_sq_sum_stdAddChar_dotProduct_mulVec`
- `Matrix.IsSymm.exists_two_smul_mulVec_add_eq_zero_or_exists_mulVec_eq_zero_dotProduct_ne_zero`,
  `Matrix.IsSymm.inv_two_mul_dotProduct_eq_of_two_smul_mulVec_add_eq_zero`,
  `Matrix.IsSymm.sum_addChar_dotProduct_mulVec_add_dotProduct_eq_zero`,
  `Matrix.IsSymm.sum_addChar_dotProduct_mulVec_add_dotProduct_eq_mul`
- `Matrix.puncturedQuadGaussSum`,
  `Matrix.IsSymm.sum_erase_zero_sum_stdAddChar_dotProduct_mulVec_of_even_rank`,
  `Matrix.IsSymm.sum_erase_zero_sum_stdAddChar_dotProduct_mulVec_of_odd_rank`,
  `Matrix.IsSymm.card_rank_eq_and_sum_stdAddChar_eq_neg`,
  `Matrix.IsSymm.sum_erase_zero_sum_stdAddChar_dotProduct_mulVec_add_of_even_zero`,
  `Matrix.IsSymm.sum_erase_zero_sum_stdAddChar_dotProduct_mulVec_add_of_even_ne_zero`,
  `Matrix.IsSymm.sum_erase_zero_sum_stdAddChar_dotProduct_mulVec_add_of_odd_zero`,
  `Matrix.IsSymm.sum_erase_zero_sum_stdAddChar_dotProduct_mulVec_add_of_odd_ne_zero`
- `Matrix.IsSymm.countAffineShift`, `Matrix.IsSymm.card_not_exists_two_smul_mulVec_add_eq_zero`,
  `Matrix.IsSymm.countAffineShift_of_rank_zero`,
  `Matrix.IsSymm.countAffineShift_of_rank_eq_two_mul_add_two`,
  `Matrix.IsSymm.countAffineShift_of_rank_eq_two_mul_add_one`,
  `Matrix.IsSymm.card_sum_stdAddChar_dotProduct_mulVec_add_dotProduct_eq`

## References

* Xiaogang Liu, Yuan Luo, *The weight distributions of some cyclic codes with three or four
  nonzeros over F3*, arXiv:1302.0394 (2013) (source licensed under CC BY 3.0).
-/

public section

open Finset
open scoped Matrix

/-! ### 1. Diagonalization and congruence-invariant Gauss sums over finite fields -/

namespace FiniteField

variable {F : Type*} [Field F] [Fintype F]

/-- Over odd `F`, `∑ t : F, ψ (t ^ 2) ≠ 0` for any primitive `ψ : AddChar F ℂ`. -/
theorem sum_addChar_sq_ne_zero (hF : ringChar F ≠ 2) {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive) :
    ∑ t : F, ψ (t ^ 2) ≠ 0 := by
  classical
  intro h0
  have hsq := TauCeti.quadraticExpSum_one_sq hF hψ.ne_one
  rw [TauCeti.quadraticExpSum_one, h0, zero_pow two_ne_zero] at hsq
  have hneg1 : (quadraticChar F (-1) : ℂ) ≠ 0 := by
    rcases quadraticChar_dichotomy (neg_ne_zero.mpr (one_ne_zero (α := F))) with h | h <;> simp [h]
  exact (mul_ne_zero hneg1 (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)) hsq.symm

end FiniteField

namespace Matrix

private lemma isUnit_transpose_iff {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (P : Matrix ι ι R) : IsUnit Pᵀ ↔ IsUnit P := by
  rw [isUnit_iff_isUnit_det, isUnit_iff_isUnit_det, det_transpose]

private lemma ringChar_ne_two_of_invertible {F : Type*} [Field F] [Invertible (2 : F)] :
    ringChar F ≠ 2 := by
  intro h2
  have h0 : (2 : F) = 0 := by simpa using (ringChar.spec F 2).mpr (by rw [h2])
  have h1 := mul_invOf_self (2 : F)
  conv_lhs at h1 => lhs; rw [h0]
  rw [zero_mul] at h1
  exact zero_ne_one h1

private lemma prod_coe_sort_filter_ne_zero {F ι : Type*} [Fintype ι]
    [CommMonoid F] (d : ι → F) (P : ι → Prop) [DecidablePred P] :
    (∏ i : {i : ι // P i}, d i.val) = ∏ i ∈ Finset.univ.filter P, d i := by
  let e : {i : ι // P i} ≃ ↥(Finset.univ.filter P) :=
    Equiv.subtypeEquivRight (by simp)
  rw [Fintype.prod_equiv e (fun i ↦ d i.val) (fun i ↦ d i.val) (fun _ ↦ rfl)]
  exact Finset.prod_coe_sort (Finset.univ.filter P) d

/-- **Rank preservation under congruence**: `(Pᵀ * H * P).rank = H.rank` when `IsUnit P`. -/
theorem rank_transpose_mul_mul_eq_of_isUnit {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (H : Matrix ι ι R) {P : Matrix ι ι R} (hP : IsUnit P) :
    (Pᵀ * H * P).rank = H.rank := by
  have hdetP : IsUnit P.det := (isUnit_iff_isUnit_det P).mp hP
  have hdetPt : IsUnit Pᵀ.det := by rwa [det_transpose]
  rw [rank_mul_eq_left_of_isUnit_det P (Pᵀ * H) hdetP,
    rank_mul_eq_right_of_isUnit_det Pᵀ H hdetPt]

/-- **Rank preservation under right-transpose congruence**: `(M * H * Mᵀ).rank = H.rank`. -/
theorem rank_mul_mul_transpose_eq_of_isUnit {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (H : Matrix ι ι R) {M : Matrix ι ι R} (hM : IsUnit M) :
    (M * H * Mᵀ).rank = H.rank := by
  simpa only [transpose_transpose] using
    rank_transpose_mul_mul_eq_of_isUnit H ((isUnit_transpose_iff M).mpr hM)

/-- If `Pᵀ * H * P = Matrix.diagonal d` with `IsUnit P`, then `#{i | d i ≠ 0} = H.rank`. -/
theorem rank_eq_card_filter_of_transpose_mul_mul_eq_diagonal {F ι : Type*} [Field F]
    [Fintype ι] [DecidableEq ι] [DecidableEq F] {H : Matrix ι ι F} {P : Matrix ι ι F}
    {d : ι → F} (hP : IsUnit P) (hdiag : Pᵀ * H * P = diagonal d) :
    (Finset.univ.filter fun i ↦ d i ≠ 0).card = H.rank := by
  rw [← rank_transpose_mul_mul_eq_of_isUnit H hP, hdiag, rank_diagonal, Fintype.card_subtype]

/-- If `M * H * Mᵀ = Matrix.diagonal d` with `IsUnit M`, then `#{i | d i ≠ 0} = H.rank`. -/
theorem rank_eq_card_filter_of_mul_mul_transpose_eq_diagonal {F ι : Type*} [Field F]
    [Fintype ι] [DecidableEq ι] [DecidableEq F] {H : Matrix ι ι F} {M : Matrix ι ι F}
    {d : ι → F} (hM : IsUnit M) (hdiag : M * H * Mᵀ = diagonal d) :
    (Finset.univ.filter fun i ↦ d i ≠ 0).card = H.rank :=
  rank_eq_card_filter_of_transpose_mul_mul_eq_diagonal
    ((isUnit_transpose_iff M).mpr hM) (by simpa only [transpose_transpose] using hdiag)

namespace IsSymm

section FiniteFieldDiagonal

variable {F ι : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype ι] [DecidableEq ι]

/-- **Arbitrary-rank quadratic Gauss sum via explicit congruence diagonalization.** -/
theorem sum_addChar_dotProduct_mulVec_eq_of_transpose_mul_mul_eq_diagonal
    {H : Matrix ι ι F} {P : Matrix ι ι F} {d : ι → F}
    (hP : IsUnit P) (hdiag : Pᵀ * H * P = diagonal d)
    {R : Type*} [CommRing R] [IsDomain R] {ψ : AddChar F R} (hψ : ψ.IsPrimitive) :
    ∑ x : ι → F, ψ (x ⬝ᵥ H *ᵥ x) =
      (quadraticChar F (∏ i ∈ Finset.univ.filter (fun i ↦ d i ≠ 0), d i) : R) *
        (Fintype.card F : R) ^ (Fintype.card ι - H.rank) *
        (∑ t : F, ψ (t ^ 2)) ^ H.rank := by
  let S : Finset ι := Finset.univ.filter fun i ↦ d i ≠ 0
  have hS : S.card = H.rank := rank_eq_card_filter_of_transpose_mul_mul_eq_diagonal hP hdiag
  have hbij : Function.Bijective P.mulVec :=
    ⟨mulVec_injective_of_isUnit hP, mulVec_surjective_iff_isUnit.mpr hP⟩
  rw [← sum_addChar_dotProduct_transpose_mul_mul_mulVec ψ H hbij, hdiag,
    sum_addChar_dotProduct_diagonal_mulVec,
    ← Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset ι) (fun i ↦ d i ≠ 0)]
  have hnz : ∏ i ∈ S, ∑ y : F, ψ (d i * y ^ 2) =
      (quadraticChar F (∏ i ∈ S, d i) : R) * (∑ t : F, ψ (t ^ 2)) ^ H.rank := by
    have hterm : ∀ i ∈ S, ∑ y : F, ψ (d i * y ^ 2) =
        (quadraticChar F (d i) : R) * ∑ t : F, ψ (t ^ 2) := fun i hi ↦ by
      simpa only [TauCeti.quadraticExpSum_def, one_mul] using
        TauCeti.quadraticExpSum_eq_quadraticChar_mul hψ.ne_one (Finset.mem_filter.mp hi).2
    rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_const, hS,
      ← Int.cast_prod, ← map_prod]
  have hz : ∏ i ∈ Finset.univ.filter (fun i ↦ ¬ d i ≠ 0), ∑ y : F, ψ (d i * y ^ 2) =
      (Fintype.card F : R) ^ (Fintype.card ι - H.rank) := by
    have hterm : ∀ i ∈ Finset.univ.filter (fun i ↦ ¬ d i ≠ 0),
        ∑ y : F, ψ (d i * y ^ 2) = (Fintype.card F : R) := fun i hi ↦ by
      simp [not_not.mp (Finset.mem_filter.mp hi).2]
    have hadd := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset ι))
      (p := fun i ↦ d i ≠ 0)
    rw [Finset.card_univ] at hadd; change S.card + _ = _ at hadd
    have hcard : (Finset.univ.filter (fun i ↦ ¬ d i ≠ 0)).card = Fintype.card ι - H.rank := by omega
    rw [Finset.prod_congr rfl hterm, Finset.prod_const, hcard]
  rw [hnz, hz]; ring

/-- **Arbitrary-rank quadratic Gauss sum via right-transpose diagonalization**. -/
theorem sum_addChar_dotProduct_mulVec_eq_of_mul_mul_transpose_eq_diagonal
    {H : Matrix ι ι F} {M : Matrix ι ι F} {d : ι → F}
    (hM : IsUnit M) (hdiag : M * H * Mᵀ = diagonal d)
    {R : Type*} [CommRing R] [IsDomain R] {ψ : AddChar F R} (hψ : ψ.IsPrimitive) :
    ∑ x : ι → F, ψ (x ⬝ᵥ H *ᵥ x) =
      (quadraticChar F (∏ i ∈ Finset.univ.filter (fun i ↦ d i ≠ 0), d i) : R) *
        (Fintype.card F : R) ^ (Fintype.card ι - H.rank) *
        (∑ t : F, ψ (t ^ 2)) ^ H.rank :=
  sum_addChar_dotProduct_mulVec_eq_of_transpose_mul_mul_eq_diagonal
    ((isUnit_transpose_iff M).mpr hM) (by simpa only [transpose_transpose] using hdiag) hψ

/-- **Congruence invariance of the nonzero-diagonal quadratic character.** -/
theorem quadraticChar_prod_filter_ne_zero_eq_of_diagonal {H : Matrix ι ι F}
    (hF : ringChar F ≠ 2) {P₁ P₂ : Matrix ι ι F} {d₁ d₂ : ι → F}
    (hP₁ : IsUnit P₁) (hdiag₁ : P₁ᵀ * H * P₁ = diagonal d₁)
    (hP₂ : IsUnit P₂) (hdiag₂ : P₂ᵀ * H * P₂ = diagonal d₂) :
    quadraticChar F (∏ i ∈ Finset.univ.filter (fun i ↦ d₁ i ≠ 0), d₁ i) =
      quadraticChar F (∏ i ∈ Finset.univ.filter (fun i ↦ d₂ i ≠ 0), d₂ i) := by
  let ψ := AddChar.FiniteField.stdAddChar F
  have hψ : ψ.IsPrimitive := AddChar.FiniteField.isPrimitive_stdAddChar F
  have heq := (sum_addChar_dotProduct_mulVec_eq_of_transpose_mul_mul_eq_diagonal hP₁ hdiag₁ hψ
    ).symm.trans (sum_addChar_dotProduct_mulVec_eq_of_transpose_mul_mul_eq_diagonal
      hP₂ hdiag₂ hψ)
  have hmul : (Fintype.card F : ℂ) ^ (Fintype.card ι - H.rank) *
      (∑ t : F, ψ (t ^ 2)) ^ H.rank ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
      (pow_ne_zero _ (FiniteField.sum_addChar_sq_ne_zero hF hψ))
  exact Int.cast_injective (mul_right_cancel₀ hmul (by linear_combination heq))

/-- Canonical congruence-invariant quadratic character of the nonzero diagonal entries of any
diagonalization of a symmetric matrix `H` over an odd finite field `F`. -/
@[expose] noncomputable def diagQuadChar [Invertible (2 : F)] {H : Matrix ι ι F}
    (hH : H.IsSymm) : ℤ :=
  let d : ι → F :=
    (Matrix.IsSymm.exists_isUnit_transpose_mul_mul_eq_diagonal hH).choose_spec.choose
  quadraticChar F (∏ i ∈ Finset.univ.filter (fun i ↦ d i ≠ 0), d i)

/-- Defining formula for `Matrix.IsSymm.diagQuadChar`. -/
theorem diagQuadChar_def [Invertible (2 : F)] {H : Matrix ι ι F} (hH : H.IsSymm) :
    hH.diagQuadChar =
      let d : ι → F :=
        (Matrix.IsSymm.exists_isUnit_transpose_mul_mul_eq_diagonal hH).choose_spec.choose
      quadraticChar F (∏ i ∈ Finset.univ.filter (fun i ↦ d i ≠ 0), d i) := rfl

/-- `diagQuadChar` evaluates via `Pᵀ * H * P = Matrix.diagonal d` when `IsUnit P`. -/
theorem diagQuadChar_eq_of_transpose_mul_mul_eq_diagonal [Invertible (2 : F)]
    {H : Matrix ι ι F} (hH : H.IsSymm) {P : Matrix ι ι F} {d : ι → F}
    (hP : IsUnit P) (hdiag : Pᵀ * H * P = diagonal d) :
    hH.diagQuadChar = quadraticChar F (∏ i ∈ Finset.univ.filter (fun i ↦ d i ≠ 0), d i) := by
  rw [diagQuadChar_def]
  have hspec := Classical.choose_spec (Matrix.IsSymm.exists_isUnit_transpose_mul_mul_eq_diagonal hH)
  obtain ⟨hP₀, hdiag₀⟩ := Classical.choose_spec hspec
  exact quadraticChar_prod_filter_ne_zero_eq_of_diagonal
    (ringChar_ne_two_of_invertible (F := F)) hP₀ hdiag₀ hP hdiag

/-- `diagQuadChar` evaluates via `M * H * Mᵀ = Matrix.diagonal d` when `IsUnit M`. -/
theorem diagQuadChar_eq_of_mul_mul_transpose_eq_diagonal [Invertible (2 : F)]
    {H : Matrix ι ι F} (hH : H.IsSymm) {M : Matrix ι ι F} {d : ι → F}
    (hM : IsUnit M) (hdiag : M * H * Mᵀ = diagonal d) :
    hH.diagQuadChar = quadraticChar F (∏ i ∈ Finset.univ.filter (fun i ↦ d i ≠ 0), d i) :=
  hH.diagQuadChar_eq_of_transpose_mul_mul_eq_diagonal ((isUnit_transpose_iff M).mpr hM)
    (by simpa only [transpose_transpose] using hdiag)

/-- `hH.diagQuadChar` equals `1` or `-1`. -/
theorem diagQuadChar_eq_one_or_neg_one [Invertible (2 : F)] {H : Matrix ι ι F} (hH : H.IsSymm) :
    hH.diagQuadChar = 1 ∨ hH.diagQuadChar = -1 := by
  obtain ⟨P, d, hP, hdiag⟩ := Matrix.IsSymm.exists_isUnit_transpose_mul_mul_eq_diagonal hH
  rw [hH.diagQuadChar_eq_of_transpose_mul_mul_eq_diagonal hP hdiag]
  exact quadraticChar_dichotomy (Finset.prod_ne_zero_iff.mpr fun _ hi ↦ (Finset.mem_filter.mp hi).2)

/-- `hH.diagQuadChar ≠ 0`. -/
theorem diagQuadChar_ne_zero [Invertible (2 : F)] {H : Matrix ι ι F} (hH : H.IsSymm) :
    hH.diagQuadChar ≠ 0 := by rcases hH.diagQuadChar_eq_one_or_neg_one with h | h <;> simp [h]

/-- `hH.diagQuadChar ^ 2 = 1`. -/
@[simp, grind =]
theorem diagQuadChar_sq [Invertible (2 : F)] {H : Matrix ι ι F} (hH : H.IsSymm) :
    hH.diagQuadChar ^ 2 = 1 := by rcases hH.diagQuadChar_eq_one_or_neg_one with h | h <;> simp [h]

/-- `diagQuadChar` of the zero matrix is `1`. -/
@[simp, grind =]
theorem diagQuadChar_zero [Invertible (2 : F)] :
    (isSymm_zero : (0 : Matrix ι ι F).IsSymm).diagQuadChar = 1 := by
  rw [diagQuadChar_eq_of_transpose_mul_mul_eq_diagonal _ isUnit_one (d := 0) (by simp)]; simp

/-- `diagQuadChar` of a diagonal matrix `Matrix.diagonal d`. -/
theorem diagQuadChar_diagonal [Invertible (2 : F)] (d : ι → F) :
    (isSymm_diagonal d).diagQuadChar =
      quadraticChar F (∏ i ∈ Finset.univ.filter (fun i ↦ d i ≠ 0), d i) :=
  diagQuadChar_eq_of_transpose_mul_mul_eq_diagonal _ isUnit_one (by simp)

/-- For nondegenerate symmetric `H` (`H.det ≠ 0`), `hH.diagQuadChar = quadraticChar F H.det`. -/
theorem diagQuadChar_eq_quadraticChar_det [Invertible (2 : F)] {H : Matrix ι ι F} (hH : H.IsSymm)
    (hdet : H.det ≠ 0) :
    hH.diagQuadChar = quadraticChar F H.det := by
  obtain ⟨P, d, hP, hdiag⟩ := Matrix.IsSymm.exists_isUnit_transpose_mul_mul_eq_diagonal hH
  have hPdet : P.det ≠ 0 := ((isUnit_iff_isUnit_det P).mp hP).ne_zero
  have hprod : ∏ i : ι, d i = P.det ^ 2 * H.det := by
    rw [← det_diagonal, ← hdiag, det_mul, det_mul, det_transpose]; ring
  have hd : ∀ i : ι, d i ≠ 0 := fun i ↦
    Finset.prod_ne_zero_iff.mp (hprod ▸ mul_ne_zero (pow_ne_zero 2 hPdet) hdet) i
      (Finset.mem_univ i)
  have hfilt : Finset.univ.filter (fun i ↦ d i ≠ 0) = Finset.univ := by ext i; simp [hd i]
  rw [hH.diagQuadChar_eq_of_transpose_mul_mul_eq_diagonal hP hdiag, hfilt, hprod, map_mul,
    quadraticChar_sq_one' hPdet, one_mul]

/-- Congruence invariance of `diagQuadChar` for `Qᵀ * H * Q` when `IsUnit Q`. -/
theorem diagQuadChar_transpose_mul_mul [Invertible (2 : F)] {H : Matrix ι ι F} (hH : H.IsSymm)
    (Q : Matrix ι ι F) (hQ : IsUnit Q) :
    (by
      rw [Matrix.IsSymm, transpose_mul, transpose_mul, transpose_transpose, hH.eq,
        Matrix.mul_assoc] : (Qᵀ * H * Q).IsSymm).diagQuadChar = hH.diagQuadChar := by
  obtain ⟨P, d, hP, hdiag⟩ := Matrix.IsSymm.exists_isUnit_transpose_mul_mul_eq_diagonal hH
  have hQinv : IsUnit Q⁻¹ := (isUnit_nonsing_inv_iff).mpr hQ
  have hcongr : (Q⁻¹ * P)ᵀ * (Qᵀ * H * Q) * (Q⁻¹ * P) = diagonal d := by
    have hQQ : Q * Q⁻¹ = 1 := mul_nonsing_inv Q ((isUnit_iff_isUnit_det Q).mp hQ)
    have hQtQ : (Q⁻¹)ᵀ * Qᵀ = 1 := by rw [← transpose_mul, hQQ, transpose_one]
    rw [transpose_mul]; simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (Q⁻¹)ᵀ Qᵀ, hQtQ, Matrix.one_mul, ← Matrix.mul_assoc Q Q⁻¹, hQQ,
      Matrix.one_mul]
    simpa [Matrix.mul_assoc] using hdiag
  rw [diagQuadChar_eq_of_transpose_mul_mul_eq_diagonal _ (hQinv.mul hP) hcongr,
    hH.diagQuadChar_eq_of_transpose_mul_mul_eq_diagonal hP hdiag]

/-- Scaling law for `diagQuadChar`: for `a ≠ 0`,
`(hH.smul a).diagQuadChar = quadraticChar F a ^ H.rank * hH.diagQuadChar`. -/
theorem diagQuadChar_smul [Invertible (2 : F)] {H : Matrix ι ι F} (hH : H.IsSymm) {a : F}
    (ha : a ≠ 0) :
    (hH.smul a).diagQuadChar = quadraticChar F a ^ H.rank * hH.diagQuadChar := by
  obtain ⟨P, d, hP, hdiag⟩ := Matrix.IsSymm.exists_isUnit_transpose_mul_mul_eq_diagonal hH
  have hdiag_a : Pᵀ * (a • H) * P = diagonal (fun i ↦ a * d i) := by
    rw [Matrix.mul_smul, Matrix.smul_mul, hdiag]
    ext i j; by_cases hij : i = j <;> simp [diagonal, hij]
  have hfilt : (Finset.univ.filter fun i ↦ a * d i ≠ 0) =
      Finset.univ.filter fun i ↦ d i ≠ 0 := by
    ext i; simp [ha]
  rw [diagQuadChar_eq_of_transpose_mul_mul_eq_diagonal _ hP hdiag_a,
    hH.diagQuadChar_eq_of_transpose_mul_mul_eq_diagonal hP hdiag, hfilt, Finset.prod_mul_distrib,
    Finset.prod_const, rank_eq_card_filter_of_transpose_mul_mul_eq_diagonal hP hdiag,
    map_mul, map_pow]

/-- **Canonical arbitrary-rank quadratic Gauss sum over an odd finite field `F`.** -/
theorem sum_addChar_dotProduct_mulVec_eq_diagQuadChar_mul [Invertible (2 : F)]
    {H : Matrix ι ι F} (hH : H.IsSymm)
    {R : Type*} [CommRing R] [IsDomain R] {ψ : AddChar F R} (hψ : ψ.IsPrimitive) :
    ∑ x : ι → F, ψ (x ⬝ᵥ H *ᵥ x) =
      (hH.diagQuadChar : R) * (Fintype.card F : R) ^ (Fintype.card ι - H.rank) *
        (∑ t : F, ψ (t ^ 2)) ^ H.rank := by
  obtain ⟨P, d, hP, hdiag⟩ := Matrix.IsSymm.exists_isUnit_transpose_mul_mul_eq_diagonal hH
  rw [sum_addChar_dotProduct_mulVec_eq_of_transpose_mul_mul_eq_diagonal hP hdiag hψ,
    hH.diagQuadChar_eq_of_transpose_mul_mul_eq_diagonal hP hdiag]

end FiniteFieldDiagonal

end IsSymm

end Matrix

/-! ### 2. Exact Gauss sums over `ZMod p` ($p$ odd prime) -/

namespace ZMod

/-- Over `ZMod p`, `quadraticChar (ZMod p) a = legendreSym p a.val`. -/
theorem quadraticChar_val_eq_legendreSym (p : ℕ) [Fact p.Prime] (a : ZMod p) :
    quadraticChar (ZMod p) a = legendreSym p (a.val : ℤ) := by
  change quadraticChar (ZMod p) a = quadraticChar (ZMod p) ((a.val : ℤ) : ZMod p)
  rw [Int.cast_natCast, ZMod.natCast_zmod_val]

/-- Over `ZMod p` with `p ≠ 2`, `(ZMod.quadGaussSum 1 p) ^ 2 = (legendreSym p (-1) : ℂ) * p`. -/
theorem quadGaussSum_one_sq {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    quadGaussSum 1 p ^ 2 = (legendreSym p (-1) : ℂ) * (p : ℂ) := by
  have h1 : quadGaussSum 1 p = TauCeti.quadraticExpSum (stdAddChar : AddChar (ZMod p) ℂ) 1 := by
    rw [TauCeti.quadraticExpSum_one]
    simpa using quadGaussSum_eq_sum_stdAddChar 1 p
  have hF : ringChar (ZMod p) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
  rw [h1, TauCeti.quadraticExpSum_one_sq hF (isPrimitive_stdAddChar p).ne_one, ZMod.card]
  congr 2; rw [legendreSym]; simp

end ZMod

namespace Matrix.IsSymm

section ZModPrime

variable {p : ℕ} [Fact p.Prime] {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma zmod_two_ne_zero (hp : p ≠ 2) : ringChar (ZMod p) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]

/-- **General `ZMod p` quadratic Gauss sum (`diagQuadChar` form)** via `ZMod.quadGaussSum 1 p`. -/
theorem sum_stdAddChar_dotProduct_mulVec_eq_quadGaussSum [Invertible (2 : ZMod p)]
    {H : Matrix ι ι (ZMod p)} (hH : H.IsSymm) {a : ZMod p} (ha : a ≠ 0) :
    ∑ x : ι → ZMod p, ZMod.stdAddChar (a * (x ⬝ᵥ H *ᵥ x)) =
      (quadraticChar (ZMod p) a : ℂ) ^ H.rank * (hH.diagQuadChar : ℂ) *
        (p : ℂ) ^ (Fintype.card ι - H.rank) * (ZMod.quadGaussSum 1 p) ^ H.rank := by
  have h1 : ∀ x : ι → ZMod p, a * (x ⬝ᵥ H *ᵥ x) = x ⬝ᵥ (a • H) *ᵥ x := fun x ↦ by
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
  simp_rw [h1]
  rw [(hH.smul a).sum_addChar_dotProduct_mulVec_eq_diagQuadChar_mul (ZMod.isPrimitive_stdAddChar p),
    hH.diagQuadChar_smul ha, rank_smul_of_mem_nonZeroDivisors H ha.isUnit.mem_nonZeroDivisors,
    ZMod.card, Int.cast_mul, Int.cast_pow,
    show ZMod.quadGaussSum 1 p = ∑ t : ZMod p, ZMod.stdAddChar (t ^ 2) by
      simpa using ZMod.quadGaussSum_eq_sum_stdAddChar 1 p]

/-- **General `ZMod p` quadratic Gauss sum** in `Complex.I`, `p`, and `Real.sqrt p`. -/
theorem sum_stdAddChar_dotProduct_mulVec_eq [Invertible (2 : ZMod p)]
    {H : Matrix ι ι (ZMod p)} (hH : H.IsSymm) {a : ZMod p} (ha : a ≠ 0) :
    ∑ x : ι → ZMod p, ZMod.stdAddChar (a * (x ⬝ᵥ H *ᵥ x)) =
      (legendreSym p (a.val : ℤ) : ℂ) ^ H.rank * (hH.diagQuadChar : ℂ) *
        Complex.I ^ (H.rank * ((p - 1) / 2 % 2)) *
        (p : ℂ) ^ (Fintype.card ι - H.rank) * (Real.sqrt p : ℂ) ^ H.rank := by
  have hp : p ≠ 2 := fun h2 ↦
    ringChar_ne_two_of_invertible (F := ZMod p) (by rw [ZMod.ringChar_zmod_n, h2])
  rw [hH.sum_stdAddChar_dotProduct_mulVec_eq_quadGaussSum ha,
    ZMod.quadGaussSum_one_of_odd_eq_I_pow ((Fact.out : p.Prime).odd_of_ne_two hp),
    ZMod.quadraticChar_val_eq_legendreSym, mul_pow, ← pow_mul, mul_comm _ H.rank]; ring

/-- **General `ZMod p` quadratic Gauss sum at `a = 1`** (`diagQuadChar` form). -/
theorem sum_stdAddChar_dotProduct_mulVec_one [Invertible (2 : ZMod p)]
    {H : Matrix ι ι (ZMod p)} (hH : H.IsSymm) :
    ∑ x : ι → ZMod p, ZMod.stdAddChar (x ⬝ᵥ H *ᵥ x) =
      (hH.diagQuadChar : ℂ) * Complex.I ^ (H.rank * ((p - 1) / 2 % 2)) *
        (p : ℂ) ^ (Fintype.card ι - H.rank) * (Real.sqrt p : ℂ) ^ H.rank := by
  have h := hH.sum_stdAddChar_dotProduct_mulVec_eq (a := 1) one_ne_zero
  have : Fact (1 < p) := ⟨(Fact.out : p.Prime).one_lt⟩
  simpa [ZMod.val_one] using h

/-- **Explicit congruence-diagonalization `ZMod p` quadratic Gauss sum** (without `Invertible 2`).
-/
theorem sum_stdAddChar_dotProduct_mulVec_eq_of_transpose_mul_mul_eq_diagonal (hp : p ≠ 2)
    {H P : Matrix ι ι (ZMod p)} (hH : H.IsSymm) {d : ι → ZMod p} (hP : IsUnit P)
    (hdiag : Pᵀ * H * P = diagonal d) {a : ZMod p} (ha : a ≠ 0) :
    ∑ x : ι → ZMod p, ZMod.stdAddChar (a * (x ⬝ᵥ H *ᵥ x)) =
      (legendreSym p (a.val : ℤ) : ℂ) ^ H.rank *
        (quadraticChar (ZMod p) (∏ i ∈ Finset.univ.filter (fun i ↦ d i ≠ 0), d i) : ℂ) *
        Complex.I ^ (H.rank * ((p - 1) / 2 % 2)) *
        (p : ℂ) ^ (Fintype.card ι - H.rank) * (Real.sqrt p : ℂ) ^ H.rank := by
  let _ : Invertible (2 : ZMod p) := invertibleOfNonzero (Ring.two_ne_zero (zmod_two_ne_zero hp))
  rw [hH.sum_stdAddChar_dotProduct_mulVec_eq ha,
    hH.diagQuadChar_eq_of_transpose_mul_mul_eq_diagonal hP hdiag]

/-- **Explicit right-transpose congruence `ZMod p` quadratic Gauss sum**. -/
theorem sum_stdAddChar_dotProduct_mulVec_eq_of_mul_mul_transpose_eq_diagonal (hp : p ≠ 2)
    {H M : Matrix ι ι (ZMod p)} (hH : H.IsSymm) {d : ι → ZMod p} (hM : IsUnit M)
    (hdiag : M * H * Mᵀ = diagonal d) {a : ZMod p} (ha : a ≠ 0) :
    ∑ x : ι → ZMod p, ZMod.stdAddChar (a * (x ⬝ᵥ H *ᵥ x)) =
      (legendreSym p (a.val : ℤ) : ℂ) ^ H.rank *
        (quadraticChar (ZMod p) (∏ i ∈ Finset.univ.filter (fun i ↦ d i ≠ 0), d i) : ℂ) *
        Complex.I ^ (H.rank * ((p - 1) / 2 % 2)) *
        (p : ℂ) ^ (Fintype.card ι - H.rank) * (Real.sqrt p : ℂ) ^ H.rank :=
  hH.sum_stdAddChar_dotProduct_mulVec_eq_of_transpose_mul_mul_eq_diagonal hp
    ((isUnit_transpose_iff M).mpr hM) (by simpa only [transpose_transpose] using hdiag) ha

/-- **Scaling law for unshifted `ZMod p` quadratic Gauss sums**:
`∑ x, stdAddChar (a * (x ⬝ᵥ H *ᵥ x)) = χ(a)^r * ∑ x, stdAddChar (x ⬝ᵥ H *ᵥ x)`. -/
theorem sum_stdAddChar_mul_dotProduct_mulVec_eq (hp : p ≠ 2)
    {H : Matrix ι ι (ZMod p)} (hH : H.IsSymm) {a : ZMod p} (ha : a ≠ 0) :
    ∑ x : ι → ZMod p, ZMod.stdAddChar (a * (x ⬝ᵥ H *ᵥ x)) =
      (quadraticChar (ZMod p) a : ℂ) ^ H.rank *
        ∑ x : ι → ZMod p, ZMod.stdAddChar (x ⬝ᵥ H *ᵥ x) := by
  let _ : Invertible (2 : ZMod p) := invertibleOfNonzero (Ring.two_ne_zero (zmod_two_ne_zero hp))
  rw [hH.sum_stdAddChar_dotProduct_mulVec_eq_quadGaussSum ha,
    show ∑ x : ι → ZMod p, ZMod.stdAddChar (x ⬝ᵥ H *ᵥ x) =
      ∑ x : ι → ZMod p, ZMod.stdAddChar (1 * (x ⬝ᵥ H *ᵥ x)) by simp,
    hH.sum_stdAddChar_dotProduct_mulVec_eq_quadGaussSum one_ne_zero]
  simp only [map_one, Int.cast_one, one_pow, one_mul]; ring

/-- **Arbitrary-rank `ZMod p` quadratic Gauss sum when `p % 4 = 1`.** -/
theorem sum_stdAddChar_dotProduct_mulVec_of_mod_four_eq_one [Invertible (2 : ZMod p)]
    (hp4 : p % 4 = 1) {H : Matrix ι ι (ZMod p)} (hH : H.IsSymm) {a : ZMod p} (ha : a ≠ 0) :
    ∑ x : ι → ZMod p, ZMod.stdAddChar (a * (x ⬝ᵥ H *ᵥ x)) =
      (legendreSym p (a.val : ℤ) : ℂ) ^ H.rank * (hH.diagQuadChar : ℂ) *
        (p : ℂ) ^ (Fintype.card ι - H.rank) * (Real.sqrt p : ℂ) ^ H.rank := by
  rw [hH.sum_stdAddChar_dotProduct_mulVec_eq ha, show (p - 1) / 2 % 2 = 0 by omega, mul_zero,
    pow_zero, mul_one]

/-- **Arbitrary-rank `ZMod p` quadratic Gauss sum when `p % 4 = 3`.** -/
theorem sum_stdAddChar_dotProduct_mulVec_of_mod_four_eq_three [Invertible (2 : ZMod p)]
    (hp4 : p % 4 = 3) {H : Matrix ι ι (ZMod p)} (hH : H.IsSymm) {a : ZMod p} (ha : a ≠ 0) :
    ∑ x : ι → ZMod p, ZMod.stdAddChar (a * (x ⬝ᵥ H *ᵥ x)) =
      (legendreSym p (a.val : ℤ) : ℂ) ^ H.rank * (hH.diagQuadChar : ℂ) *
        Complex.I ^ H.rank * (p : ℂ) ^ (Fintype.card ι - H.rank) * (Real.sqrt p : ℂ) ^ H.rank := by
  rw [hH.sum_stdAddChar_dotProduct_mulVec_eq ha, show (p - 1) / 2 % 2 = 1 by omega, mul_one]

/-- **Even-rank `ZMod p` quadratic Gauss sum** (`H.rank = 2 * k`). -/
theorem sum_stdAddChar_dotProduct_mulVec_of_rank_eq_two_mul [Invertible (2 : ZMod p)]
    {H : Matrix ι ι (ZMod p)} (hH : H.IsSymm) {k : ℕ} (hr : H.rank = 2 * k)
    {a : ZMod p} (ha : a ≠ 0) :
    ∑ x : ι → ZMod p, ZMod.stdAddChar (a * (x ⬝ᵥ H *ᵥ x)) =
      (hH.diagQuadChar : ℂ) * (legendreSym p (-1) : ℂ) ^ k *
        (p : ℂ) ^ (Fintype.card ι - k) := by
  have hp : p ≠ 2 := fun h2 ↦
    ringChar_ne_two_of_invertible (F := ZMod p) (by rw [ZMod.ringChar_zmod_n, h2])
  have hle : 2 * k ≤ Fintype.card ι := hr ▸ H.rank_le_card_height
  have hchi : (quadraticChar (ZMod p) a : ℂ) ^ (2 * k) = 1 := by
    rw [pow_mul, ← Int.cast_pow, quadraticChar_sq_one ha, Int.cast_one, one_pow]
  have hsq : (ZMod.quadGaussSum 1 p) ^ (2 * k) =
      (legendreSym p (-1) : ℂ) ^ k * (p : ℂ) ^ k := by
    rw [pow_mul, ZMod.quadGaussSum_one_sq hp, mul_pow]
  have hexp : (p : ℂ) ^ (Fintype.card ι - 2 * k) * (p : ℂ) ^ k =
      (p : ℂ) ^ (Fintype.card ι - k) := by
    rw [← pow_add, show Fintype.card ι - 2 * k + k = Fintype.card ι - k by omega]
  rw [hH.sum_stdAddChar_dotProduct_mulVec_eq_quadGaussSum ha, hr, hchi, one_mul, hsq]
  calc (hH.diagQuadChar : ℂ) * (p : ℂ) ^ (Fintype.card ι - 2 * k) *
        ((legendreSym p (-1) : ℂ) ^ k * (p : ℂ) ^ k)
      = (hH.diagQuadChar : ℂ) * (legendreSym p (-1) : ℂ) ^ k *
          ((p : ℂ) ^ (Fintype.card ι - 2 * k) * (p : ℂ) ^ k) := by ring
    _ = _ := by rw [hexp]

/-- **Odd-rank `ZMod p` quadratic Gauss sum** (`H.rank = 2 * k + 1`). -/
theorem sum_stdAddChar_dotProduct_mulVec_of_rank_eq_two_mul_add_one [Invertible (2 : ZMod p)]
    {H : Matrix ι ι (ZMod p)} (hH : H.IsSymm) {k : ℕ} (hr : H.rank = 2 * k + 1)
    {a : ZMod p} (ha : a ≠ 0) :
    ∑ x : ι → ZMod p, ZMod.stdAddChar (a * (x ⬝ᵥ H *ᵥ x)) =
      (legendreSym p (a.val : ℤ) : ℂ) * (hH.diagQuadChar : ℂ) *
        (legendreSym p (-1) : ℂ) ^ k * (p : ℂ) ^ (Fintype.card ι - k - 1) *
        ZMod.quadGaussSum 1 p := by
  have hp : p ≠ 2 := fun h2 ↦
    ringChar_ne_two_of_invertible (F := ZMod p) (by rw [ZMod.ringChar_zmod_n, h2])
  have hle : 2 * k + 1 ≤ Fintype.card ι := hr ▸ H.rank_le_card_height
  have hchi : (quadraticChar (ZMod p) a : ℂ) ^ (2 * k + 1) = (legendreSym p (a.val : ℤ) : ℂ) := by
    rw [pow_succ, pow_mul, ← Int.cast_pow, quadraticChar_sq_one ha, Int.cast_one, one_pow,
      one_mul, ZMod.quadraticChar_val_eq_legendreSym]
  have hpow : (ZMod.quadGaussSum 1 p) ^ (2 * k + 1) =
      (legendreSym p (-1) : ℂ) ^ k * (p : ℂ) ^ k * ZMod.quadGaussSum 1 p := by
    rw [pow_succ, pow_mul, ZMod.quadGaussSum_one_sq hp, mul_pow]
  have hexp : (p : ℂ) ^ (Fintype.card ι - (2 * k + 1)) * (p : ℂ) ^ k =
      (p : ℂ) ^ (Fintype.card ι - k - 1) := by
    rw [← pow_add, show Fintype.card ι - (2 * k + 1) + k = Fintype.card ι - k - 1 by omega]
  rw [hH.sum_stdAddChar_dotProduct_mulVec_eq_quadGaussSum ha, hr, hchi, hpow]
  calc (legendreSym p (a.val : ℤ) : ℂ) * (hH.diagQuadChar : ℂ) *
        (p : ℂ) ^ (Fintype.card ι - (2 * k + 1)) *
        ((legendreSym p (-1) : ℂ) ^ k * (p : ℂ) ^ k * ZMod.quadGaussSum 1 p)
      = (legendreSym p (a.val : ℤ) : ℂ) * (hH.diagQuadChar : ℂ) *
          (legendreSym p (-1) : ℂ) ^ k *
          ((p : ℂ) ^ (Fintype.card ι - (2 * k + 1)) * (p : ℂ) ^ k) * ZMod.quadGaussSum 1 p := by
        ring
    _ = _ := by rw [hexp]

/-- **Squared Euclidean norm of a `ZMod p` quadratic Gauss sum**. -/
theorem norm_sq_sum_stdAddChar_dotProduct_mulVec (hp : p ≠ 2)
    {H : Matrix ι ι (ZMod p)} (hH : H.IsSymm) {a : ZMod p} (ha : a ≠ 0) :
    ‖∑ x : ι → ZMod p, ZMod.stdAddChar (a * (x ⬝ᵥ H *ᵥ x))‖ ^ 2 =
      (p : ℝ) ^ (2 * Fintype.card ι - H.rank) := by
  let _ : Invertible (2 : ZMod p) := invertibleOfNonzero (Ring.two_ne_zero (zmod_two_ne_zero hp))
  have hle : H.rank ≤ Fintype.card ι := H.rank_le_card_height
  rw [hH.sum_stdAddChar_dotProduct_mulVec_eq ha]
  have ha0 : ((a.val : ℤ) : ZMod p) ≠ 0 := by simpa [ZMod.natCast_zmod_val] using ha
  have hnorm_chi : ‖(legendreSym p (a.val : ℤ) : ℂ)‖ = 1 := by
    rcases legendreSym.eq_one_or_neg_one p ha0 with h | h <;> rw [h] <;> simp
  have hnorm_diag : ‖(hH.diagQuadChar : ℂ)‖ = 1 := by
    rcases hH.diagQuadChar_eq_one_or_neg_one with h | h <;> rw [h] <;> simp
  simp only [norm_mul, norm_pow, hnorm_chi, hnorm_diag, Complex.norm_I, one_pow, one_mul, mul_one,
    Complex.norm_natCast, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  rw [mul_pow, ← pow_mul (p : ℝ), ← pow_mul (Real.sqrt p), mul_comm H.rank 2,
    pow_mul (Real.sqrt p) 2 H.rank, Real.sq_sqrt (Nat.cast_nonneg p), ← pow_add,
    show (Fintype.card ι - H.rank) * 2 + H.rank = 2 * Fintype.card ι - H.rank by omega]

/-- **Euclidean norm of a `ZMod p` quadratic Gauss sum**. -/
theorem norm_sum_stdAddChar_dotProduct_mulVec (hp : p ≠ 2)
    {H : Matrix ι ι (ZMod p)} (hH : H.IsSymm) {a : ZMod p} (ha : a ≠ 0) :
    ‖∑ x : ι → ZMod p, ZMod.stdAddChar (a * (x ⬝ᵥ H *ᵥ x))‖ =
      (p : ℝ) ^ (Fintype.card ι - H.rank) * (Real.sqrt p) ^ H.rank := by
  have hle : H.rank ≤ Fintype.card ι := H.rank_le_card_height
  have hrhs : ((p : ℝ) ^ (Fintype.card ι - H.rank) * (Real.sqrt p) ^ H.rank) ^ 2 =
      (p : ℝ) ^ (2 * Fintype.card ι - H.rank) := by
    rw [mul_pow, ← pow_mul (p : ℝ), ← pow_mul (Real.sqrt p), mul_comm H.rank 2,
      pow_mul (Real.sqrt p) 2 H.rank, Real.sq_sqrt (Nat.cast_nonneg p), ← pow_add,
      show (Fintype.card ι - H.rank) * 2 + H.rank = 2 * Fintype.card ι - H.rank by omega]
  have hlhs := hH.norm_sq_sum_stdAddChar_dotProduct_mulVec hp ha
  nlinarith [sq_nonneg (‖∑ x : ι → ZMod p, ZMod.stdAddChar (a * (x ⬝ᵥ H *ᵥ x))‖ -
    (p : ℝ) ^ (Fintype.card ι - H.rank) * (Real.sqrt p) ^ H.rank),
    norm_nonneg (∑ x : ι → ZMod p, ZMod.stdAddChar (a * (x ⬝ᵥ H *ᵥ x))),
    mul_nonneg (pow_nonneg (Nat.cast_nonneg p) (Fintype.card ι - H.rank))
      (pow_nonneg (Real.sqrt_nonneg p) H.rank), hrhs, hlhs]

/-- Every unshifted `ZMod p` quadratic Gauss sum is nonzero when `p ≠ 2`. -/
theorem sum_stdAddChar_dotProduct_mulVec_ne_zero (hp : p ≠ 2)
    {H : Matrix ι ι (ZMod p)} (hH : H.IsSymm) {a : ZMod p} (ha : a ≠ 0) :
    ∑ x : ι → ZMod p, ZMod.stdAddChar (a * (x ⬝ᵥ H *ᵥ x)) ≠ 0 := by
  intro h0; have hn := hH.norm_sq_sum_stdAddChar_dotProduct_mulVec hp ha
  rw [h0, norm_zero, zero_pow two_ne_zero] at hn
  exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) hn.symm

/-- **Canonical sign classification** for `ZMod p` quadratic Gauss sums. -/
theorem sum_stdAddChar_dotProduct_mulVec_eq_sign_mul (hp : p ≠ 2)
    {H : Matrix ι ι (ZMod p)} (hH : H.IsSymm) {a : ZMod p} (ha : a ≠ 0) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      ∑ x : ι → ZMod p, ZMod.stdAddChar (a * (x ⬝ᵥ H *ᵥ x)) =
        (ε : ℂ) * (p : ℂ) ^ (Fintype.card ι - H.rank) * (Real.sqrt p : ℂ) ^ H.rank *
          (if Even H.rank then 1 else Complex.I ^ ((p - 1) / 2 % 2)) := by
  let _ : Invertible (2 : ZMod p) := invertibleOfNonzero (Ring.two_ne_zero (zmod_two_ne_zero hp))
  have hneg1 : legendreSym p (-1) = 1 ∨ legendreSym p (-1) = -1 :=
    legendreSym.eq_one_or_neg_one p (by simp)
  have hchi : legendreSym p (a.val : ℤ) = 1 ∨ legendreSym p (a.val : ℤ) = -1 :=
    legendreSym.eq_one_or_neg_one p (by simpa [ZMod.natCast_zmod_val] using ha)
  rcases Nat.even_or_odd' H.rank with ⟨k, hr | hr⟩
  · have hε : hH.diagQuadChar * legendreSym p (-1) ^ k = 1 ∨
        hH.diagQuadChar * legendreSym p (-1) ^ k = -1 := by
      rcases hH.diagQuadChar_eq_one_or_neg_one with h1 | h1 <;>
        rcases hneg1 with h2 | h2 <;> rcases Nat.even_or_odd k with hk | hk <;>
        simp [h1, h2, hk.neg_one_pow]
    refine ⟨hH.diagQuadChar * legendreSym p (-1) ^ k, hε, ?_⟩
    have hle : 2 * k ≤ Fintype.card ι := hr ▸ H.rank_le_card_height
    have hI : (if Even (2 * k) then (1 : ℂ) else Complex.I ^ ((p - 1) / 2 % 2)) = 1 := by simp
    have hexp : (p : ℂ) ^ (Fintype.card ι - 2 * k) * (p : ℂ) ^ k =
        (p : ℂ) ^ (Fintype.card ι - k) := by
      rw [← pow_add, show Fintype.card ι - 2 * k + k = Fintype.card ι - k by omega]
    rw [hH.sum_stdAddChar_dotProduct_mulVec_of_rank_eq_two_mul hr ha, hr, hI, mul_one, pow_mul,
      ← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg p), Complex.ofReal_natCast, Int.cast_mul,
      Int.cast_pow, ← hexp]; ring
  · have hε : legendreSym p (a.val : ℤ) * hH.diagQuadChar * legendreSym p (-1) ^ k = 1 ∨
        legendreSym p (a.val : ℤ) * hH.diagQuadChar * legendreSym p (-1) ^ k = -1 := by
      rcases hchi with h0 | h0 <;> rcases hH.diagQuadChar_eq_one_or_neg_one with h1 | h1 <;>
        rcases hneg1 with h2 | h2 <;> rcases Nat.even_or_odd k with hk | hk <;>
        · rw [h0, h1, h2]; simp [hk.neg_one_pow]
    refine ⟨legendreSym p (a.val : ℤ) * hH.diagQuadChar * legendreSym p (-1) ^ k, hε, ?_⟩
    have hI : (if Even (2 * k + 1) then (1 : ℂ) else Complex.I ^ ((p - 1) / 2 % 2)) =
        Complex.I ^ ((p - 1) / 2 % 2) := by simp [Nat.not_even_iff_odd.mpr ⟨k, rfl⟩]
    have hle : 2 * k + 1 ≤ Fintype.card ι := hr ▸ H.rank_le_card_height
    have hp_exp : (p : ℂ) ^ (Fintype.card ι - (2 * k + 1)) * (p : ℂ) ^ k =
        (p : ℂ) ^ (Fintype.card ι - k - 1) := by
      rw [← pow_add, show Fintype.card ι - (2 * k + 1) + k = Fintype.card ι - k - 1 by omega]
    rw [hH.sum_stdAddChar_dotProduct_mulVec_of_rank_eq_two_mul_add_one hr ha,
      ZMod.quadGaussSum_one_of_odd_eq_I_pow ((Fact.out : p.Prime).odd_of_ne_two hp), hr, hI,
      pow_succ, pow_mul, ← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg p),
      Complex.ofReal_natCast, Int.cast_mul, Int.cast_mul, Int.cast_pow, ← hp_exp]; ring

end ZModPrime

/-! ### 3. Linear-shifted quadratic Gauss sums -/

section ShiftedGaussSum

variable {F : Type*} [Field F] {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- **Linear-algebraic solvability vs kernel-obstruction dichotomy.** -/
theorem exists_two_smul_mulVec_add_eq_zero_or_exists_mulVec_eq_zero_dotProduct_ne_zero
    (hF : ringChar F ≠ 2) {H : Matrix ι ι F} (hH : H.IsSymm) (b : ι → F) :
    (∃ y : ι → F, (2 : F) • (H *ᵥ y) + b = 0) ∨
      (∃ z : ι → F, H *ᵥ z = 0 ∧ b ⬝ᵥ z ≠ 0) := by
  classical
  let _ : Invertible (2 : F) := invertibleOfNonzero (Ring.two_ne_zero hF)
  obtain ⟨P, d, hP, hdiag⟩ := Matrix.IsSymm.exists_isUnit_transpose_mul_mul_eq_diagonal hH
  have hPt_inj : Function.Injective Pᵀ.mulVec :=
    mulVec_injective_of_isUnit ((isUnit_transpose_iff P).mpr hP)
  set b' : ι → F := Pᵀ *ᵥ b
  by_cases hcond : ∀ i : ι, d i = 0 → b' i = 0
  · left; let w : ι → F := fun i ↦ -(2 : F)⁻¹ * (d i)⁻¹ * b' i
    refine ⟨P *ᵥ w, hPt_inj ?_⟩
    rw [mulVec_zero, mulVec_add, mulVec_smul, mulVec_mulVec, mulVec_mulVec, hdiag]
    ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mulVec_diagonal, Pi.zero_apply, w]
    by_cases hi : d i = 0
    · have hb'i : (Pᵀ *ᵥ b) i = 0 := hcond i hi
      rw [hi, show b' i = 0 from hb'i, hb'i]; simp only [mul_zero, zero_add]
    · have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF; field_simp [h2, hi]; ring
  · right; push Not at hcond; obtain ⟨i, hdi, hbi⟩ := hcond
    refine ⟨P *ᵥ Pi.single i 1, hPt_inj ?_, ?_⟩
    · rw [mulVec_zero, mulVec_mulVec, mulVec_mulVec, hdiag]
      ext j; simp only [mulVec_diagonal, Pi.single_apply, Pi.zero_apply]
      by_cases hij : j = i <;> simp [hij, hdi]
    · rw [dotProduct_mulVec, ← mulVec_transpose]; simpa [b'] using hbi

omit [DecidableEq ι] in
/-- Equivalence form of the linear-algebraic dichotomy. -/
theorem exists_two_smul_mulVec_add_eq_zero_iff (hF : ringChar F ≠ 2)
    {H : Matrix ι ι F} (hH : H.IsSymm) (b : ι → F) :
    (∃ y : ι → F, (2 : F) • (H *ᵥ y) + b = 0) ↔
      ¬ ∃ z : ι → F, H *ᵥ z = 0 ∧ b ⬝ᵥ z ≠ 0 := by
  constructor
  · rintro ⟨y, hy⟩ ⟨z, hz, hbz⟩; apply hbz
    have hb : b = -((2 : F) • (H *ᵥ y)) := eq_neg_of_add_eq_zero_right hy
    have hsymm : (H *ᵥ y) ⬝ᵥ z = y ⬝ᵥ H *ᵥ z := by
      rw [dotProduct_mulVec, ← mulVec_transpose, hH.eq]
    rw [hb, neg_dotProduct, smul_dotProduct, smul_eq_mul, hsymm, hz, dotProduct_zero, mul_zero,
      neg_zero]
  · intro hnot
    exact (exists_two_smul_mulVec_add_eq_zero_or_exists_mulVec_eq_zero_dotProduct_ne_zero hF hH b
      ).resolve_right hnot

omit [DecidableEq ι] in
/-- **Uniqueness of `b ⬝ᵥ y` across solutions of `2 • (H *ᵥ y) + b = 0`.** -/
theorem dotProduct_eq_of_two_smul_mulVec_add_eq_zero {H : Matrix ι ι F} (hH : H.IsSymm)
    {b y₁ y₂ : ι → F} (hy₁ : (2 : F) • (H *ᵥ y₁) + b = 0)
    (hy₂ : (2 : F) • (H *ᵥ y₂) + b = 0) :
    b ⬝ᵥ y₁ = b ⬝ᵥ y₂ := by
  have hb₁ : b = -((2 : F) • (H *ᵥ y₁)) := eq_neg_of_add_eq_zero_right hy₁
  have hb₂ : b = -((2 : F) • (H *ᵥ y₂)) := eq_neg_of_add_eq_zero_right hy₂
  have hsymm : (H *ᵥ y₁) ⬝ᵥ y₂ = (H *ᵥ y₂) ⬝ᵥ y₁ := by
    rw [dotProduct_comm (H *ᵥ y₁), dotProduct_mulVec, ← mulVec_transpose, hH.eq]
  conv_lhs => rw [hb₂, neg_dotProduct, smul_dotProduct, smul_eq_mul, ← hsymm]
  conv_rhs => rw [hb₁, neg_dotProduct, smul_dotProduct, smul_eq_mul]

omit [DecidableEq ι] in
/-- **Uniqueness of `(2 : F)⁻¹ * (b ⬝ᵥ y)` across solutions of `2 • (H *ᵥ y) + b = 0`.** -/
theorem inv_two_mul_dotProduct_eq_of_two_smul_mulVec_add_eq_zero {H : Matrix ι ι F} (hH : H.IsSymm)
    {b y₁ y₂ : ι → F} (hy₁ : (2 : F) • (H *ᵥ y₁) + b = 0)
    (hy₂ : (2 : F) • (H *ᵥ y₂) + b = 0) :
    (2 : F)⁻¹ * (b ⬝ᵥ y₁) = (2 : F)⁻¹ * (b ⬝ᵥ y₂) := by
  rw [dotProduct_eq_of_two_smul_mulVec_add_eq_zero hH hy₁ hy₂]

omit [DecidableEq ι] in
/-- Algebraic completion-of-the-square identity for `2 • (H *ᵥ y) + b = 0`. -/
theorem dotProduct_mulVec_add_dotProduct_eq_shift (hF : ringChar F ≠ 2)
    {H : Matrix ι ι F} (hH : H.IsSymm) {b y : ι → F} (hy : (2 : F) • (H *ᵥ y) + b = 0) (x : ι → F) :
    (x + y) ⬝ᵥ H *ᵥ (x + y) + b ⬝ᵥ (x + y) = x ⬝ᵥ H *ᵥ x + (2 : F)⁻¹ * (b ⬝ᵥ y) := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  have hb : b = -((2 : F) • (H *ᵥ y)) := eq_neg_of_add_eq_zero_right hy
  have hby : (2 : F)⁻¹ * (b ⬝ᵥ y) = -(y ⬝ᵥ H *ᵥ y) := by
    rw [hb, neg_dotProduct, smul_dotProduct, smul_eq_mul, dotProduct_comm (H *ᵥ y) y,
      mul_neg, ← mul_assoc, inv_mul_cancel₀ h2, one_mul]
  rw [hby, hH.add_dotProduct_mulVec_add, hb, neg_dotProduct, dotProduct_add, smul_dotProduct,
    smul_eq_mul, smul_dotProduct, smul_eq_mul, dotProduct_comm x (H *ᵥ y),
    dotProduct_comm y (H *ᵥ y)]; ring

variable [Fintype F]

/-- **Vanishing of unsolvable affine-shifted quadratic Gauss sums.** -/
theorem sum_addChar_dotProduct_mulVec_add_dotProduct_eq_zero (hF : ringChar F ≠ 2)
    {H : Matrix ι ι F} (hH : H.IsSymm) {b : ι → F}
    (hnot : ¬ ∃ y : ι → F, (2 : F) • (H *ᵥ y) + b = 0)
    {R : Type*} [CommRing R] [IsDomain R] (hcard : (Fintype.card F : R) ≠ 0)
    {ψ : AddChar F R} (hψ : ψ.IsPrimitive) :
    ∑ x : ι → F, ψ (x ⬝ᵥ H *ᵥ x + b ⬝ᵥ x) = 0 := by
  obtain ⟨z, hz, hbz⟩ := not_not.mp ((exists_two_smul_mulVec_add_eq_zero_iff hF hH b).not.mp hnot)
  set S : R := ∑ x : ι → F, ψ (x ⬝ᵥ H *ᵥ x + b ⬝ᵥ x)
  have hshift : ∀ t : F, S = S * ψ (t * (b ⬝ᵥ z)) := fun t ↦ by
    have hreidx := Equiv.sum_comp (Equiv.addRight (t • z))
      (fun x : ι → F ↦ ψ (x ⬝ᵥ H *ᵥ x + b ⬝ᵥ x))
    dsimp only [S]; conv_lhs => rw [← hreidx]
    simp only [Equiv.coe_addRight, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← AddChar.map_add_eq_mul]; congr 1
    rw [hH.add_dotProduct_mulVec_add, mulVec_smul, hz, smul_zero, dotProduct_zero,
      dotProduct_zero, mul_zero, add_zero, add_zero, dotProduct_add, dotProduct_smul, smul_eq_mul]
    ring
  have hsum : (Fintype.card F : R) * S = S * ∑ t : F, ψ (t * (b ⬝ᵥ z)) := by
    calc (Fintype.card F : R) * S = ∑ _t : F, S := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = ∑ t : F, S * ψ (t * (b ⬝ᵥ z)) := Finset.sum_congr rfl fun t _ ↦ hshift t
      _ = S * ∑ t : F, ψ (t * (b ⬝ᵥ z)) := by rw [Finset.mul_sum]
  classical
  have hsum0 : ∑ t : F, ψ (t * (b ⬝ᵥ z)) = 0 := by
    rw [AddChar.sum_mulShift (b ⬝ᵥ z) hψ]; simp [hbz]
  rw [hsum0, mul_zero] at hsum
  exact (mul_eq_zero.mp hsum).resolve_left hcard

/-- Complex specialization of `sum_addChar_dotProduct_mulVec_add_dotProduct_eq_zero`. -/
theorem sum_addChar_dotProduct_mulVec_add_dotProduct_eq_zero_complex (hF : ringChar F ≠ 2)
    {H : Matrix ι ι F} (hH : H.IsSymm) {b : ι → F}
    (hnot : ¬ ∃ y : ι → F, (2 : F) • (H *ᵥ y) + b = 0)
    {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive) :
    ∑ x : ι → F, ψ (x ⬝ᵥ H *ᵥ x + b ⬝ᵥ x) = 0 :=
  hH.sum_addChar_dotProduct_mulVec_add_dotProduct_eq_zero hF hnot
    (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) hψ

/-- **Completion-of-the-square factorization for solvable affine-shifted quadratic Gauss sums.** -/
theorem sum_addChar_dotProduct_mulVec_add_dotProduct_eq_mul (hF : ringChar F ≠ 2)
    {H : Matrix ι ι F} (hH : H.IsSymm) {b y : ι → F} (hy : (2 : F) • (H *ᵥ y) + b = 0)
    {R : Type*} [CommRing R] (ψ : AddChar F R) :
    ∑ x : ι → F, ψ (x ⬝ᵥ H *ᵥ x + b ⬝ᵥ x) =
      ψ ((2 : F)⁻¹ * (b ⬝ᵥ y)) * ∑ x : ι → F, ψ (x ⬝ᵥ H *ᵥ x) := by
  rw [← Equiv.sum_comp (Equiv.addRight y) (fun x : ι → F ↦ ψ (x ⬝ᵥ H *ᵥ x + b ⬝ᵥ x)),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Equiv.coe_addRight, dotProduct_mulVec_add_dotProduct_eq_shift hF hH hy x,
    AddChar.map_add_eq_mul, mul_comm]

end ShiftedGaussSum

end Matrix.IsSymm

/-! ### 4. Punctured Galois sums over `ZMod p` -/

namespace Matrix

/-- Punctured Galois sum over `(ZMod p)ˣ` for a quadratic form with linear shift. -/
@[expose] noncomputable def puncturedQuadGaussSum {p : ℕ} [NeZero p] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (H : Matrix ι ι (ZMod p)) (b : ι → ZMod p) : ℂ :=
  ∑ a ∈ Finset.univ.erase (0 : ZMod p),
    ∑ x : ι → ZMod p, ZMod.stdAddChar (a * (x ⬝ᵥ H *ᵥ x + b ⬝ᵥ x))

/-- Defining formula for `Matrix.puncturedQuadGaussSum`. -/
theorem puncturedQuadGaussSum_def {p : ℕ} [NeZero p] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι (ZMod p)) (b : ι → ZMod p) :
    puncturedQuadGaussSum H b =
      ∑ a ∈ Finset.univ.erase (0 : ZMod p),
        ∑ x : ι → ZMod p, ZMod.stdAddChar (a * (x ⬝ᵥ H *ᵥ x + b ⬝ᵥ x)) := rfl

end Matrix

namespace ZMod

/-- **Punctured odd-prime Legendre-shifted exponential sum** over `a ∈ univ.erase 0`. -/
theorem sum_erase_zero_legendreSym_mul_stdAddChar {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (c : ZMod p) :
    ∑ a ∈ Finset.univ.erase (0 : ZMod p),
        (legendreSym p (a.val : ℤ) : ℂ) * stdAddChar (a * c) =
      if c = 0 then 0 else (legendreSym p (c.val : ℤ) : ℂ) * quadGaussSum 1 p := by
  have hfull : ∑ a ∈ Finset.univ.erase (0 : ZMod p),
        (legendreSym p (a.val : ℤ) : ℂ) * stdAddChar (a * c) =
      ∑ a : ZMod p, (legendreSym p (a.val : ℤ) : ℂ) * stdAddChar (a * c) := by
    rw [← Finset.add_sum_erase (Finset.univ : Finset (ZMod p))
      (fun a ↦ (legendreSym p (a.val : ℤ) : ℂ) * stdAddChar (a * c)) (Finset.mem_univ 0)]
    simp [legendreSym.at_zero]
  rw [hfull]
  split_ifs with hc
  · subst hc
    simp only [mul_zero, AddChar.map_zero_eq_one, mul_one, ← quadraticChar_val_eq_legendreSym,
      ← Int.cast_sum]
    have hchar : ringChar (ZMod p) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
    rw [quadraticChar_sum_zero hchar, Int.cast_zero]
  · have hc' : ((c.val : ℤ) : ZMod p) ≠ 0 := by simpa [ZMod.natCast_zmod_val] using hc
    have hcomm : ∑ a : ZMod p, (legendreSym p (a.val : ℤ) : ℂ) * stdAddChar (a * c) =
        ∑ a : ZMod p, (legendreSym p (a.val : ℤ) : ℂ) *
          stdAddChar (((c.val : ℤ) : ZMod p) * a) := by
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [mul_comm a c, Int.cast_natCast, ZMod.natCast_zmod_val]
    have h1 := sum_legendreSym_mul_stdAddChar_prime hp hc'
    have h2 : ∑ y : ZMod p, (legendreSym p (y.val : ℤ) : ℂ) *
        stdAddChar (((c.val : ℤ) : ZMod p) * y) =
        (legendreSym p (c.val : ℤ) : ℂ) * quadGaussSum 1 p := by
      rw [h1, quadGaussSum_prime hp hc',
        quadGaussSum_one_of_odd_eq_I_pow ((Fact.out : p.Prime).odd_of_ne_two hp), mul_assoc]
    exact hcomm.trans h2

end ZMod

namespace Matrix.IsSymm

section PuncturedGalois

variable {p : ℕ} [Fact p.Prime] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Unshifted punctured Galois sum (even rank)**:
`∑ a ∈ univ.erase 0, ∑ x, stdAddChar (a * (x ⬝ᵥ H *ᵥ x)) = (p - 1) * ∑ x, stdAddChar (x ⬝ᵥ H *ᵥ x)`.
-/
theorem sum_erase_zero_sum_stdAddChar_dotProduct_mulVec_of_even_rank (hp : p ≠ 2)
    {H : Matrix ι ι (ZMod p)} (hH : H.IsSymm) (heven : Even H.rank) :
    ∑ a ∈ Finset.univ.erase (0 : ZMod p),
        ∑ x : ι → ZMod p, ZMod.stdAddChar (a * (x ⬝ᵥ H *ᵥ x)) =
      ((p : ℂ) - 1) * ∑ x : ι → ZMod p, ZMod.stdAddChar (x ⬝ᵥ H *ᵥ x) := by
  obtain ⟨k, hk⟩ := heven
  have hterm : ∀ a ∈ Finset.univ.erase (0 : ZMod p),
      ∑ x : ι → ZMod p, ZMod.stdAddChar (a * (x ⬝ᵥ H *ᵥ x)) =
        ∑ x : ι → ZMod p, ZMod.stdAddChar (x ⬝ᵥ H *ᵥ x) := fun a ha ↦ by
    have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha).1
    rw [hH.sum_stdAddChar_mul_dotProduct_mulVec_eq hp ha0, hk, ← two_mul, pow_mul, ← Int.cast_pow,
      quadraticChar_sq_one ha0, Int.cast_one, one_pow, one_mul]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, ZMod.card, nsmul_eq_mul, Nat.cast_sub (Fact.out : p.Prime).one_le,
    Nat.cast_one]

/-- **Unshifted punctured Galois sum (odd rank)**: vanishes identically. -/
theorem sum_erase_zero_sum_stdAddChar_dotProduct_mulVec_of_odd_rank (hp : p ≠ 2)
    {H : Matrix ι ι (ZMod p)} (hH : H.IsSymm) (hodd : Odd H.rank) :
    ∑ a ∈ Finset.univ.erase (0 : ZMod p),
        ∑ x : ι → ZMod p, ZMod.stdAddChar (a * (x ⬝ᵥ H *ᵥ x)) = 0 := by
  obtain ⟨k, hk⟩ := hodd
  have hterm : ∀ a ∈ Finset.univ.erase (0 : ZMod p),
      ∑ x : ι → ZMod p, ZMod.stdAddChar (a * (x ⬝ᵥ H *ᵥ x)) =
        (quadraticChar (ZMod p) a : ℂ) * ∑ x : ι → ZMod p, ZMod.stdAddChar (x ⬝ᵥ H *ᵥ x) :=
    fun a ha ↦ by
      have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha).1
      rw [hH.sum_stdAddChar_mul_dotProduct_mulVec_eq hp ha0, hk, pow_succ, pow_mul, ← Int.cast_pow,
        quadraticChar_sq_one ha0, Int.cast_one, one_pow, one_mul]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
  have hzero : ∑ a ∈ Finset.univ.erase (0 : ZMod p), (quadraticChar (ZMod p) a : ℂ) = 0 := by
    have hadd := Finset.add_sum_erase (Finset.univ : Finset (ZMod p))
      (fun a ↦ (quadraticChar (ZMod p) a : ℂ)) (Finset.mem_univ 0)
    simp only [quadraticChar_zero, Int.cast_zero, zero_add] at hadd
    rw [hadd, ← Int.cast_sum,
      quadraticChar_sum_zero (by rwa [ZMod.ringChar_zmod_n] : ringChar (ZMod p) ≠ 2), Int.cast_zero]
  rw [hzero, zero_mul]

/-- **Sign-symmetry for odd-rank families (equivariant `(ZMod p)ˣ`-action form).** -/
theorem card_rank_eq_and_sum_stdAddChar_eq_neg_of_action (hp : p ≠ 2) {W : Type*} [Fintype W]
    (f : W → Matrix ι ι (ZMod p)) (hf : ∀ w, (f w).IsSymm)
    (act : (ZMod p)ˣ → W → W) (hbij : ∀ u, Function.Bijective (act u))
    (hact : ∀ u w, f (act u w) = (u : ZMod p) • f w) {r : ℕ} (hr : Odd r) (c : ℂ) :
    #{w : W | (f w).rank = r ∧ ∑ x : ι → ZMod p, ZMod.stdAddChar (x ⬝ᵥ f w *ᵥ x) = c} =
      #{w : W | (f w).rank = r ∧ ∑ x : ι → ZMod p, ZMod.stdAddChar (x ⬝ᵥ f w *ᵥ x) = -c} := by
  classical
  obtain ⟨u, hu⟩ := quadraticChar_exists_neg_one' (zmod_two_ne_zero hp)
  have hsum_act : ∀ w : W, (f (act u w)).rank = (f w).rank ∧ ((f w).rank = r →
      ∑ x : ι → ZMod p, ZMod.stdAddChar (x ⬝ᵥ f (act u w) *ᵥ x) =
        -∑ x : ι → ZMod p, ZMod.stdAddChar (x ⬝ᵥ f w *ᵥ x)) := fun w ↦ by
    rw [hact u w]
    refine ⟨rank_smul_of_mem_nonZeroDivisors (f w) u.isUnit.mem_nonZeroDivisors, fun hwr ↦ ?_⟩
    have hmul : ∀ x : ι → ZMod p,
        x ⬝ᵥ ((u : ZMod p) • f w) *ᵥ x = (u : ZMod p) * (x ⬝ᵥ f w *ᵥ x) := fun x ↦ by
      rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
    simp_rw [hmul]
    rw [(hf w).sum_stdAddChar_mul_dotProduct_mulVec_eq hp u.ne_zero, hu, hwr,
      Int.cast_neg, Int.cast_one, hr.neg_one_pow, neg_one_mul]
  let e : W ≃ W := Equiv.ofBijective (act u) (hbij u)
  refine Finset.card_bij (fun w _ ↦ e w) (fun w hw ↦ ?_) (fun _ _ _ _ h ↦ e.injective h)
    (fun w' hw' ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, e, Equiv.ofBijective_apply] at hw ⊢
    exact ⟨(hsum_act w).1.trans hw.1, ((hsum_act w).2 hw.1).trans (by rw [hw.2])⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, e, Equiv.ofBijective_apply] at hw' ⊢
    obtain ⟨w, rfl⟩ := (hbij u).2 w'
    have h1' : (f w).rank = r := (hsum_act w).1.symm.trans hw'.1
    refine ⟨w, ⟨h1', ?_⟩, rfl⟩
    rw [(hsum_act w).2 h1'] at hw'
    exact neg_inj.mp hw'.2

/-- **Sign-symmetry for odd-rank linear families of symmetric matrices.** -/
theorem card_rank_eq_and_sum_stdAddChar_eq_neg (hp : p ≠ 2)
    {W : Type*} [AddCommGroup W] [Module (ZMod p) W] [Fintype W]
    (f : W →ₗ[ZMod p] Matrix ι ι (ZMod p)) (hf : ∀ w, (f w).IsSymm)
    {r : ℕ} (hr : Odd r) (c : ℂ) :
    #{w : W | (f w).rank = r ∧ ∑ x : ι → ZMod p, ZMod.stdAddChar (x ⬝ᵥ f w *ᵥ x) = c} =
      #{w : W | (f w).rank = r ∧ ∑ x : ι → ZMod p, ZMod.stdAddChar (x ⬝ᵥ f w *ᵥ x) = -c} :=
  card_rank_eq_and_sum_stdAddChar_eq_neg_of_action hp f hf (fun u w ↦ (u : ZMod p) • w)
    (fun u ↦ ⟨fun _ _ h ↦ by
      have h' := congrArg (fun v ↦ ((u⁻¹ : (ZMod p)ˣ) : ZMod p) • v) h
      dsimp only at h'
      rwa [smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul,
        smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul] at h',
      fun w ↦ ⟨((u⁻¹ : (ZMod p)ˣ) : ZMod p) • w, by
        dsimp only
        rw [smul_smul, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_smul]⟩⟩)
    (fun u w ↦ f.map_smul (u : ZMod p) w) hr c

/-- **Sign-symmetry without an explicit rank filter** whenever `‖c‖ ^ 2 = (p : ℝ) ^ (2 * #ι - r)`
with `Odd r` and `r ≤ Fintype.card ι`. -/
theorem card_sum_stdAddChar_eq_of_norm_sq (hp : p ≠ 2)
    {W : Type*} [AddCommGroup W] [Module (ZMod p) W] [Fintype W]
    (f : W →ₗ[ZMod p] Matrix ι ι (ZMod p)) (hf : ∀ w, (f w).IsSymm)
    {r : ℕ} (hr : Odd r) (hr_le : r ≤ Fintype.card ι) {c : ℂ}
    (hc : ‖c‖ ^ 2 = (p : ℝ) ^ (2 * Fintype.card ι - r)) :
    #{w : W | ∑ x : ι → ZMod p, ZMod.stdAddChar (x ⬝ᵥ f w *ᵥ x) = c} =
      #{w : W | ∑ x : ι → ZMod p, ZMod.stdAddChar (x ⬝ᵥ f w *ᵥ x) = -c} := by
  classical
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hforce : ∀ (c' : ℂ), ‖c'‖ ^ 2 = (p : ℝ) ^ (2 * Fintype.card ι - r) →
      ∀ w : W, ∑ x : ι → ZMod p, ZMod.stdAddChar (x ⬝ᵥ f w *ᵥ x) = c' →
        (f w).rank = r := fun c' hc' w hw ↦ by
    have hn := (hf w).norm_sq_sum_stdAddChar_dotProduct_mulVec hp one_ne_zero
    simp only [one_mul] at hn; rw [hw, hc'] at hn
    have hinj := pow_right_strictMono₀ hp1 |>.injective hn
    have hw_le : (f w).rank ≤ Fintype.card ι := (f w).rank_le_card_height
    omega
  have hc_neg : ‖-c‖ ^ 2 = (p : ℝ) ^ (2 * Fintype.card ι - r) := by simpa using hc
  have h1 : #{w : W | ∑ x : ι → ZMod p, ZMod.stdAddChar (x ⬝ᵥ f w *ᵥ x) = c} =
      #{w : W | (f w).rank = r ∧ ∑ x : ι → ZMod p, ZMod.stdAddChar (x ⬝ᵥ f w *ᵥ x) = c} := by
    congr 1; ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hw ↦ ⟨hforce c hc w hw, hw⟩, And.right⟩
  have h2 : #{w : W | ∑ x : ι → ZMod p, ZMod.stdAddChar (x ⬝ᵥ f w *ᵥ x) = -c} =
      #{w : W | (f w).rank = r ∧ ∑ x : ι → ZMod p, ZMod.stdAddChar (x ⬝ᵥ f w *ᵥ x) = -c} := by
    congr 1; ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hw ↦ ⟨hforce (-c) hc_neg w hw, hw⟩, And.right⟩
  rw [h1, h2]
  exact card_rank_eq_and_sum_stdAddChar_eq_neg hp f hf hr c

/-- **Sign-symmetry without an explicit rank filter for canonical odd-rank Gauss-sum values**
`c = (ε : ℂ) * ZMod.quadGaussSum 1 p * (p : ℂ) ^ s`. -/
theorem card_sum_stdAddChar_eq_of_odd_power (hp : p ≠ 2)
    {W : Type*} [AddCommGroup W] [Module (ZMod p) W] [Fintype W]
    (f : W →ₗ[ZMod p] Matrix ι ι (ZMod p)) (hf : ∀ w, (f w).IsSymm)
    {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (s : ℕ) :
    #{w : W | ∑ x : ι → ZMod p, ZMod.stdAddChar (x ⬝ᵥ f w *ᵥ x) =
        (ε : ℂ) * ZMod.quadGaussSum 1 p * (p : ℂ) ^ s} =
      #{w : W | ∑ x : ι → ZMod p, ZMod.stdAddChar (x ⬝ᵥ f w *ᵥ x) =
        -((ε : ℂ) * ZMod.quadGaussSum 1 p * (p : ℂ) ^ s)} := by
  classical
  have hnorm_c : ‖(ε : ℂ) * ZMod.quadGaussSum 1 p * (p : ℂ) ^ s‖ ^ 2 =
      (p : ℝ) ^ (2 * s + 1) := by
    have hnorm_eps : ‖(ε : ℂ)‖ = 1 := by rcases hε with rfl | rfl <;> simp
    have hnorm_G : ‖ZMod.quadGaussSum 1 p‖ ^ 2 = (p : ℝ) := by
      rw [ZMod.quadGaussSum_one_of_odd_eq_I_pow ((Fact.out : p.Prime).odd_of_ne_two hp), norm_mul,
        norm_pow, Complex.norm_I, one_pow, one_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (Nat.cast_nonneg p)]
    rw [norm_mul, norm_mul, hnorm_eps, one_mul, norm_pow, Complex.norm_natCast, mul_pow, hnorm_G,
      ← pow_mul, mul_comm s 2, ← pow_succ']
  by_cases hs : Fintype.card ι ≤ 2 * s + 1 ∧ s < Fintype.card ι
  · let r : ℕ := 2 * Fintype.card ι - (2 * s + 1)
    have hr : Odd r := ⟨Fintype.card ι - s - 1, by dsimp [r]; omega⟩
    have hr_le : r ≤ Fintype.card ι := by dsimp [r]; omega
    refine card_sum_stdAddChar_eq_of_norm_sq hp f hf hr hr_le ?_
    rw [hnorm_c, show 2 * Fintype.card ι - r = 2 * s + 1 by dsimp [r]; omega]
  · have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
    have hempty : ∀ (c' : ℂ), ‖c'‖ ^ 2 = (p : ℝ) ^ (2 * s + 1) →
        (Finset.univ.filter fun w : W ↦
          ∑ x : ι → ZMod p, ZMod.stdAddChar (x ⬝ᵥ f w *ᵥ x) = c') = ∅ := fun c' hc' ↦ by
      rw [Finset.filter_eq_empty_iff]
      intro w _ hw
      have hn := (hf w).norm_sq_sum_stdAddChar_dotProduct_mulVec hp one_ne_zero
      simp only [one_mul] at hn; rw [hw, hc'] at hn
      have hinj := pow_right_strictMono₀ hp1 |>.injective hn
      have hw_le : (f w).rank ≤ Fintype.card ι := (f w).rank_le_card_height
      omega
    change (Finset.univ.filter fun w : W ↦
        ∑ x : ι → ZMod p, ZMod.stdAddChar (x ⬝ᵥ f w *ᵥ x) =
          (ε : ℂ) * ZMod.quadGaussSum 1 p * (p : ℂ) ^ s).card =
      (Finset.univ.filter fun w : W ↦
        ∑ x : ι → ZMod p, ZMod.stdAddChar (x ⬝ᵥ f w *ᵥ x) =
          -((ε : ℂ) * ZMod.quadGaussSum 1 p * (p : ℂ) ^ s)).card
    rw [hempty _ hnorm_c, hempty _ (by simpa using hnorm_c)]

/-- **Scaling law for solvable affine-shifted `ZMod p` quadratic Gauss sums**. -/
theorem sum_stdAddChar_mul_dotProduct_mulVec_add_dotProduct_eq (hp : p ≠ 2)
    {H : Matrix ι ι (ZMod p)} (hH : H.IsSymm) {b y : ι → ZMod p}
    (hy : (2 : ZMod p) • (H *ᵥ y) + b = 0) {a : ZMod p} (ha : a ≠ 0) :
    ∑ x : ι → ZMod p, ZMod.stdAddChar (a * (x ⬝ᵥ H *ᵥ x + b ⬝ᵥ x)) =
      (quadraticChar (ZMod p) a : ℂ) ^ H.rank *
        ZMod.stdAddChar (a * ((2 : ZMod p)⁻¹ * (b ⬝ᵥ y))) *
        ∑ x : ι → ZMod p, ZMod.stdAddChar (x ⬝ᵥ H *ᵥ x) := by
  have hF : ringChar (ZMod p) ≠ 2 := zmod_two_ne_zero hp
  have hshift := hH.sum_addChar_dotProduct_mulVec_add_dotProduct_eq_mul hF hy
    (ZMod.stdAddChar.compAddMonoidHom (AddMonoidHom.mulLeft a))
  have hchar : ∀ t : ZMod p,
      (ZMod.stdAddChar.compAddMonoidHom (AddMonoidHom.mulLeft a)) t = ZMod.stdAddChar (a * t) :=
    fun _ ↦ rfl
  simp only [hchar] at hshift
  rw [hshift, hH.sum_stdAddChar_mul_dotProduct_mulVec_eq hp ha]; ring

/-- **Punctured shifted Galois sum (even rank, vanishing shift invariant `c = 0`)**. -/
theorem sum_erase_zero_sum_stdAddChar_dotProduct_mulVec_add_of_even_zero (hp : p ≠ 2)
    {H : Matrix ι ι (ZMod p)} (hH : H.IsSymm) (heven : Even H.rank)
    {b y : ι → ZMod p} (hy : (2 : ZMod p) • (H *ᵥ y) + b = 0)
    (hc : (2 : ZMod p)⁻¹ * (b ⬝ᵥ y) = 0) :
    ∑ a ∈ Finset.univ.erase (0 : ZMod p),
        ∑ x : ι → ZMod p, ZMod.stdAddChar (a * (x ⬝ᵥ H *ᵥ x + b ⬝ᵥ x)) =
      ((p : ℂ) - 1) * ∑ x : ι → ZMod p, ZMod.stdAddChar (x ⬝ᵥ H *ᵥ x) := by
  obtain ⟨k, hk⟩ := heven
  have hterm : ∀ a ∈ Finset.univ.erase (0 : ZMod p),
      ∑ x : ι → ZMod p, ZMod.stdAddChar (a * (x ⬝ᵥ H *ᵥ x + b ⬝ᵥ x)) =
        ∑ x : ι → ZMod p, ZMod.stdAddChar (x ⬝ᵥ H *ᵥ x) := fun a ha ↦ by
    have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha).1
    rw [hH.sum_stdAddChar_mul_dotProduct_mulVec_add_dotProduct_eq hp hy ha0, hc, mul_zero,
      AddChar.map_zero_eq_one, hk, ← two_mul, pow_mul, ← Int.cast_pow, quadraticChar_sq_one ha0,
      Int.cast_one, one_pow, one_mul, one_mul]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, ZMod.card, nsmul_eq_mul, Nat.cast_sub (Fact.out : p.Prime).one_le,
    Nat.cast_one]

/-- **Punctured shifted Galois sum (even rank, nonzero shift invariant `c ≠ 0`)**. -/
theorem sum_erase_zero_sum_stdAddChar_dotProduct_mulVec_add_of_even_ne_zero (hp : p ≠ 2)
    {H : Matrix ι ι (ZMod p)} (hH : H.IsSymm) (heven : Even H.rank)
    {b y : ι → ZMod p} (hy : (2 : ZMod p) • (H *ᵥ y) + b = 0)
    (hc : (2 : ZMod p)⁻¹ * (b ⬝ᵥ y) ≠ 0) :
    ∑ a ∈ Finset.univ.erase (0 : ZMod p),
        ∑ x : ι → ZMod p, ZMod.stdAddChar (a * (x ⬝ᵥ H *ᵥ x + b ⬝ᵥ x)) =
      -∑ x : ι → ZMod p, ZMod.stdAddChar (x ⬝ᵥ H *ᵥ x) := by
  obtain ⟨k, hk⟩ := heven
  have hterm : ∀ a ∈ Finset.univ.erase (0 : ZMod p),
      ∑ x : ι → ZMod p, ZMod.stdAddChar (a * (x ⬝ᵥ H *ᵥ x + b ⬝ᵥ x)) =
        ZMod.stdAddChar (a * ((2 : ZMod p)⁻¹ * (b ⬝ᵥ y))) *
          ∑ x : ι → ZMod p, ZMod.stdAddChar (x ⬝ᵥ H *ᵥ x) := fun a ha ↦ by
    have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha).1
    rw [hH.sum_stdAddChar_mul_dotProduct_mulVec_add_dotProduct_eq hp hy ha0, hk, ← two_mul,
      pow_mul, ← Int.cast_pow, quadraticChar_sq_one ha0, Int.cast_one, one_pow, one_mul]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul,
    AddChar.sum_mulShift_erase_zero_of_ne_zero (ZMod.isPrimitive_stdAddChar p) hc, neg_one_mul]

private lemma sum_stdAddChar_mul_shift_odd (hp : p ≠ 2) {H : Matrix ι ι (ZMod p)} (hH : H.IsSymm)
    {k : ℕ} (hk : H.rank = 2 * k + 1) {b y : ι → ZMod p}
    (hy : (2 : ZMod p) • (H *ᵥ y) + b = 0) {a : ZMod p} (ha0 : a ≠ 0) :
    ∑ x : ι → ZMod p, ZMod.stdAddChar (a * (x ⬝ᵥ H *ᵥ x + b ⬝ᵥ x)) =
      (legendreSym p (a.val : ℤ) : ℂ) * ZMod.stdAddChar (a * ((2 : ZMod p)⁻¹ * (b ⬝ᵥ y))) *
        ∑ x : ι → ZMod p, ZMod.stdAddChar (x ⬝ᵥ H *ᵥ x) := by
  rw [hH.sum_stdAddChar_mul_dotProduct_mulVec_add_dotProduct_eq hp hy ha0, hk, pow_succ, pow_mul,
    ← Int.cast_pow, quadraticChar_sq_one ha0, Int.cast_one, one_pow, one_mul,
    ZMod.quadraticChar_val_eq_legendreSym]

/-- **Punctured shifted Galois sum (odd rank, vanishing shift invariant `c = 0`)**: vanishes. -/
theorem sum_erase_zero_sum_stdAddChar_dotProduct_mulVec_add_of_odd_zero (hp : p ≠ 2)
    {H : Matrix ι ι (ZMod p)} (hH : H.IsSymm) (hodd : Odd H.rank)
    {b y : ι → ZMod p} (hy : (2 : ZMod p) • (H *ᵥ y) + b = 0)
    (hc : (2 : ZMod p)⁻¹ * (b ⬝ᵥ y) = 0) :
    ∑ a ∈ Finset.univ.erase (0 : ZMod p),
        ∑ x : ι → ZMod p, ZMod.stdAddChar (a * (x ⬝ᵥ H *ᵥ x + b ⬝ᵥ x)) = 0 := by
  obtain ⟨k, hk⟩ := hodd
  have hterm : ∀ a ∈ Finset.univ.erase (0 : ZMod p),
      ∑ x : ι → ZMod p, ZMod.stdAddChar (a * (x ⬝ᵥ H *ᵥ x + b ⬝ᵥ x)) =
        (legendreSym p (a.val : ℤ) : ℂ) * ZMod.stdAddChar (a * 0) *
          ∑ x : ι → ZMod p, ZMod.stdAddChar (x ⬝ᵥ H *ᵥ x) := fun a ha ↦ by
    simpa [hc] using sum_stdAddChar_mul_shift_odd hp hH hk hy (Finset.mem_erase.mp ha).1
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul,
    ZMod.sum_erase_zero_legendreSym_mul_stdAddChar hp (0 : ZMod p)]
  simp

/-- **Punctured shifted Galois sum (odd rank, nonzero shift invariant `c ≠ 0`)** via the unshifted
sum. -/
theorem sum_erase_zero_sum_stdAddChar_dotProduct_mulVec_add_of_odd_ne_zero (hp : p ≠ 2)
    {H : Matrix ι ι (ZMod p)} (hH : H.IsSymm) (hodd : Odd H.rank)
    {b y : ι → ZMod p} (hy : (2 : ZMod p) • (H *ᵥ y) + b = 0)
    (hc : (2 : ZMod p)⁻¹ * (b ⬝ᵥ y) ≠ 0) :
    ∑ a ∈ Finset.univ.erase (0 : ZMod p),
        ∑ x : ι → ZMod p, ZMod.stdAddChar (a * (x ⬝ᵥ H *ᵥ x + b ⬝ᵥ x)) =
      (legendreSym p (((2 : ZMod p)⁻¹ * (b ⬝ᵥ y)).val : ℤ) : ℂ) *
        ZMod.quadGaussSum 1 p * ∑ x : ι → ZMod p, ZMod.stdAddChar (x ⬝ᵥ H *ᵥ x) := by
  obtain ⟨k, hk⟩ := hodd
  set c := (2 : ZMod p)⁻¹ * (b ⬝ᵥ y)
  have hterm : ∀ a ∈ Finset.univ.erase (0 : ZMod p),
      ∑ x : ι → ZMod p, ZMod.stdAddChar (a * (x ⬝ᵥ H *ᵥ x + b ⬝ᵥ x)) =
        (legendreSym p (a.val : ℤ) : ℂ) * ZMod.stdAddChar (a * c) *
          ∑ x : ι → ZMod p, ZMod.stdAddChar (x ⬝ᵥ H *ᵥ x) := fun a ha ↦
    sum_stdAddChar_mul_shift_odd hp hH hk hy (Finset.mem_erase.mp ha).1
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul,
    ZMod.sum_erase_zero_legendreSym_mul_stdAddChar hp c, ite_eq_right_iff.mpr (fun h ↦ absurd h hc)]

omit [DecidableEq ι] in
private lemma legendreSym_mul_quadGaussSum_sq (hp : p ≠ 2) (c : ZMod p) :
    (legendreSym p (c.val : ℤ) : ℂ) * (ZMod.quadGaussSum 1 p * ZMod.quadGaussSum 1 p) =
      (legendreSym p (-(c.val : ℤ)) : ℂ) * (p : ℂ) := by
  rw [← sq, ZMod.quadGaussSum_one_sq hp, ← mul_assoc, ← Int.cast_mul, ← legendreSym.mul,
    mul_neg_one]

/-- **Punctured shifted Galois sum (odd rank, explicit `diagQuadChar` evaluation)** for
`H.rank = 2 * k + 1` and `c ≠ 0`. -/
theorem sum_erase_zero_sum_stdAddChar_dotProduct_mulVec_add_of_odd_ne_zero_eq
    [Invertible (2 : ZMod p)] {H : Matrix ι ι (ZMod p)} (hH : H.IsSymm)
    {k : ℕ} (hr : H.rank = 2 * k + 1) {b y : ι → ZMod p}
    (hy : (2 : ZMod p) • (H *ᵥ y) + b = 0) (hc : (2 : ZMod p)⁻¹ * (b ⬝ᵥ y) ≠ 0) :
    ∑ a ∈ Finset.univ.erase (0 : ZMod p),
        ∑ x : ι → ZMod p, ZMod.stdAddChar (a * (x ⬝ᵥ H *ᵥ x + b ⬝ᵥ x)) =
      (hH.diagQuadChar : ℂ) * (legendreSym p (-1) : ℂ) ^ k *
        (legendreSym p (-(((2 : ZMod p)⁻¹ * (b ⬝ᵥ y)).val : ℤ)) : ℂ) *
        (p : ℂ) ^ (Fintype.card ι - k) := by
  have hp : p ≠ 2 := fun h2 ↦
    ringChar_ne_two_of_invertible (F := ZMod p) (by rw [ZMod.ringChar_zmod_n, h2])
  have hle : 2 * k + 1 ≤ Fintype.card ι := hr ▸ H.rank_le_card_height
  have h1 := hH.sum_stdAddChar_dotProduct_mulVec_of_rank_eq_two_mul_add_one hr one_ne_zero
  have : Fact (1 < p) := ⟨(Fact.out : p.Prime).one_lt⟩
  simp only [ZMod.val_one, Nat.cast_one, legendreSym.at_one, Int.cast_one, one_mul] at h1
  rw [hH.sum_erase_zero_sum_stdAddChar_dotProduct_mulVec_add_of_odd_ne_zero hp ⟨k, hr⟩ hy hc, h1]
  set c := (2 : ZMod p)⁻¹ * (b ⬝ᵥ y)
  have hq := legendreSym_mul_quadGaussSum_sq hp c
  have hexp : (p : ℂ) * (p : ℂ) ^ (Fintype.card ι - k - 1) = (p : ℂ) ^ (Fintype.card ι - k) := by
    rw [← pow_succ', show Fintype.card ι - k - 1 + 1 = Fintype.card ι - k by omega]
  linear_combination (hH.diagQuadChar : ℂ) * (legendreSym p (-1) : ℂ) ^ k *
      (p : ℂ) ^ (Fintype.card ι - k - 1) * hq +
    (hH.diagQuadChar : ℂ) * (legendreSym p (-1) : ℂ) ^ k *
      (legendreSym p (-(c.val : ℤ)) : ℂ) * hexp

/-- **Punctured Legendre-weighted Gauss-sum evaluation** for canonical shifted odd-rank terms. -/
theorem sum_erase_zero_odd_shifted_quadGaussSum (hp : p ≠ 2) (ε : ℤ) (k : ℕ) (c : ZMod p) :
    ∑ a ∈ Finset.univ.erase (0 : ZMod p),
        (ε : ℂ) * (legendreSym p (a.val : ℤ) : ℂ) * ZMod.stdAddChar (a * c) *
          ZMod.quadGaussSum 1 p * (p : ℂ) ^ k =
      if c = 0 then 0
      else (ε : ℂ) * (legendreSym p (-(c.val : ℤ)) : ℂ) * (p : ℂ) ^ (k + 1) := by
  have hfac : ∑ a ∈ Finset.univ.erase (0 : ZMod p),
        (ε : ℂ) * (legendreSym p (a.val : ℤ) : ℂ) * ZMod.stdAddChar (a * c) *
          ZMod.quadGaussSum 1 p * (p : ℂ) ^ k =
      (∑ a ∈ Finset.univ.erase (0 : ZMod p),
          (legendreSym p (a.val : ℤ) : ℂ) * ZMod.stdAddChar (a * c)) *
        ((ε : ℂ) * ZMod.quadGaussSum 1 p * (p : ℂ) ^ k) := by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ ↦ ?_; ring
  rw [hfac, ZMod.sum_erase_zero_legendreSym_mul_stdAddChar hp c]
  split_ifs with hc
  · simp
  · have hq := legendreSym_mul_quadGaussSum_sq hp c
    rw [pow_succ]; linear_combination (ε : ℂ) * (p : ℂ) ^ k * hq

end PuncturedGalois

/-! ### 5. Affine-shift fiber cardinalities and complex-sum bridge -/

section AffineShiftFiber

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Number of shift vectors `b : ι → F` in the image of `-2 • H` with `(2 : F)⁻¹ * (b ⬝ᵥ y) = c`.
-/
@[expose] noncomputable def countAffineShift (H : Matrix ι ι F) (c : F) : ℕ :=
  #{b : ι → F | ∃ y : ι → F, (2 : F) • (H *ᵥ y) + b = 0 ∧ (2 : F)⁻¹ * (b ⬝ᵥ y) = c}

/-- Defining cardinality formula for `Matrix.IsSymm.countAffineShift`. -/
theorem countAffineShift_def (H : Matrix ι ι F) (c : F) :
    countAffineShift H c =
      #{b : ι → F | ∃ y : ι → F, (2 : F) • (H *ᵥ y) + b = 0 ∧ (2 : F)⁻¹ * (b ⬝ᵥ y) = c} :=
  rfl

/-- **Number of unsolvable linear shifts**:
`#{b : ι → F | ¬ ∃ y, (2 : F) • (H *ᵥ y) + b = 0} = #F ^ #ι - #F ^ H.rank`. -/
theorem card_not_exists_two_smul_mulVec_add_eq_zero (hF : ringChar F ≠ 2) (H : Matrix ι ι F) :
    #{b : ι → F | ¬ ∃ y : ι → F, (2 : F) • (H *ᵥ y) + b = 0} =
      Fintype.card F ^ Fintype.card ι - Fintype.card F ^ H.rank := by
  classical
  have hm2 : (-2 : F) ≠ 0 := neg_ne_zero.mpr (Ring.two_ne_zero hF)
  have heq : ∀ b : ι → F, (∃ y : ι → F, (2 : F) • (H *ᵥ y) + b = 0) ↔
      b ∈ Set.range ((-2 : F) • H).mulVec := fun b ↦ by
    refine ⟨fun ⟨y, hy⟩ ↦ ⟨y, ?_⟩, fun ⟨y, hy⟩ ↦ ⟨y, ?_⟩⟩
    · have hb : b = -((2 : F) • (H *ᵥ y)) := eq_neg_of_add_eq_zero_right hy
      rw [hb, smul_mulVec, neg_smul]
    · rw [← hy, smul_mulVec, neg_smul, add_neg_cancel]
  have hsol_card : #{b : ι → F | ∃ y : ι → F, (2 : F) • (H *ᵥ y) + b = 0} =
      Fintype.card F ^ H.rank := by
    have h1 : #{b : ι → F | ∃ y : ι → F, (2 : F) • (H *ᵥ y) + b = 0} =
        Nat.card (Set.range ((-2 : F) • H).mulVec) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      exact congrArg Finset.card (Finset.ext fun b ↦ by simp [heq b])
    rw [h1, Matrix.natCard_range_mulVec_eq_pow_rank, Nat.card_eq_fintype_card,
      rank_smul_of_mem_nonZeroDivisors H hm2.isUnit.mem_nonZeroDivisors]
  have hadd := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (ι → F)))
    (p := fun b ↦ ∃ y : ι → F, (2 : F) • (H *ᵥ y) + b = 0)
  rw [Finset.card_univ, Fintype.card_fun, hsol_card] at hadd; omega

private theorem countAffineShift_eq_card_diagonal_filter (hF : ringChar F ≠ 2)
    {H : Matrix ι ι F} (hH : H.IsSymm) {P : Matrix ι ι F} {d : ι → F}
    (hP : IsUnit P) (hdiag : Pᵀ * H * P = diagonal d) (c : F) :
    countAffineShift H c =
      #{u : {i : ι // d i ≠ 0} → F | ∑ i : {i : ι // d i ≠ 0}, d i.val * u i ^ 2 = -c} := by
  classical
  rw [countAffineShift_def]
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  have hPt : IsUnit Pᵀ := (isUnit_transpose_iff P).mpr hP
  have hPt_det : IsUnit Pᵀ.det := (isUnit_iff_isUnit_det Pᵀ).mp hPt
  have hP_det : IsUnit P.det := (isUnit_iff_isUnit_det P).mp hP
  let b'_of : ({i : ι // d i ≠ 0} → F) → (ι → F) := fun u i ↦
    if hi : d i ≠ 0 then -2 * d i * u ⟨i, hi⟩ else 0
  let φ : ({i : ι // d i ≠ 0} → F) → (ι → F) := fun u ↦ (Pᵀ)⁻¹ *ᵥ b'_of u
  have hφ_mem : ∀ u : {i : ι // d i ≠ 0} → F,
      (∃ y : ι → F, (2 : F) • (H *ᵥ y) + φ u = 0 ∧ (2 : F)⁻¹ * (φ u ⬝ᵥ y) = c) ↔
        ∑ i : {i : ι // d i ≠ 0}, d i.val * u i ^ 2 = -c := fun u ↦ by
    let w : ι → F := fun i ↦ if hi : d i ≠ 0 then u ⟨i, hi⟩ else 0
    let y₀ : ι → F := P *ᵥ w
    have hy₀ : (2 : F) • (H *ᵥ y₀) + φ u = 0 := by
      apply mulVec_injective_of_isUnit hPt
      rw [mulVec_zero, mulVec_add, mulVec_smul, mulVec_mulVec, mulVec_mulVec, hdiag]
      dsimp only [φ]; rw [mulVec_mulVec, mul_nonsing_inv _ hPt_det, one_mulVec]
      ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mulVec_diagonal, Pi.zero_apply,
        b'_of, w]
      split_ifs with hi <;> [ring; simp]
    have hconst : (2 : F)⁻¹ * (φ u ⬝ᵥ y₀) = -∑ i : {i : ι // d i ≠ 0}, d i.val * u i ^ 2 := by
      have hdot : φ u ⬝ᵥ y₀ = b'_of u ⬝ᵥ w := by
        dsimp only [φ, y₀]
        rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, mul_nonsing_inv _ hPt_det,
          one_mulVec]
      rw [hdot, dotProduct]
      have hsum_eq : ∑ i : ι, b'_of u i * w i =
          -2 * ∑ i : {i : ι // d i ≠ 0}, d i.val * u i ^ 2 := by
        have h1 : ∀ i : ι, b'_of u i * w i =
            if hi : d i ≠ 0 then -2 * (d i * u ⟨i, hi⟩ ^ 2) else 0 := fun i ↦ by
          dsimp only [b'_of, w]; split_ifs with hi <;> [ring; simp]
        simp_rw [h1, Finset.sum_dite, Finset.sum_const_zero, add_zero, Finset.mul_sum]
        let e : ↥(Finset.univ.filter fun i : ι ↦ d i ≠ 0) ≃ {i : ι // d i ≠ 0} :=
          (Equiv.subtypeEquivRight (by simp)).symm
        exact Fintype.sum_equiv e _ (fun i ↦ -2 * (d i.val * u i ^ 2)) (fun _ ↦ rfl)
      rw [hsum_eq, ← mul_assoc, mul_neg, inv_mul_cancel₀ h2, neg_one_mul]
    constructor
    · rintro ⟨y, hy, hyc⟩
      have heq := inv_two_mul_dotProduct_eq_of_two_smul_mulVec_add_eq_zero hH hy hy₀
      rw [hyc, hconst] at heq; exact neg_eq_iff_eq_neg.mp heq.symm
    · intro hsum; exact ⟨y₀, hy₀, by rw [hconst, hsum, neg_neg]⟩
  symm
  refine Finset.card_bij (fun (u : {i : ι // d i ≠ 0} → F) _ ↦ φ u) (fun u hu ↦ ?_)
    (fun u₁ _ u₂ _ h ↦ ?_) (fun b hb ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢; exact (hφ_mem u).mpr hu
  · have hb'_eq : b'_of u₁ = b'_of u₂ :=
      mulVec_injective_of_isUnit ((isUnit_nonsing_inv_iff).mpr hPt) h
    funext ⟨i, hi⟩
    have hval : -2 * d i * u₁ ⟨i, hi⟩ = -2 * d i * u₂ ⟨i, hi⟩ := by
      simpa [b'_of, hi] using congrFun hb'_eq i
    exact mul_left_cancel₀ (mul_ne_zero (neg_ne_zero.mpr h2) hi) hval
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    rcases hb with ⟨y, hy, hyc⟩
    let w : ι → F := P⁻¹ *ᵥ y
    let u : {i : ι // d i ≠ 0} → F := fun i ↦ w i.val
    have hPt_b : Pᵀ *ᵥ b = b'_of u := by
      have hy_tr := congrArg Pᵀ.mulVec hy
      rw [mulVec_zero, mulVec_add, mulVec_smul] at hy_tr
      have hyw : P *ᵥ w = y := by
        dsimp only [w]; rw [mulVec_mulVec, mul_nonsing_inv _ hP_det, one_mulVec]
      conv_lhs at hy_tr => arg 1; arg 2; rw [← hyw]
      rw [mulVec_mulVec, mulVec_mulVec, hdiag] at hy_tr
      ext i; have hi := congrFun hy_tr i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mulVec_diagonal, Pi.zero_apply] at hi
      dsimp only [b'_of, u]
      split_ifs with hdi
      · rw [eq_neg_of_add_eq_zero_right hi]; ring
      · rw [not_not.mp hdi, zero_mul, mul_zero, zero_add] at hi; exact hi
    have hφu : φ u = b := by
      dsimp only [φ]; rw [← hPt_b, mulVec_mulVec, nonsing_inv_mul _ hPt_det, one_mulVec]
    refine ⟨u, ?_, hφu⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (hφ_mem u).mp ⟨y, hφu.symm ▸ hy, hφu.symm ▸ hyc⟩

/-- **Affine-shift fiber count in rank `0`**: `countAffineShift H 0 = 1`, else `0`. -/
theorem countAffineShift_of_rank_zero (hF : ringChar F ≠ 2) {H : Matrix ι ι F} (hH : H.IsSymm)
    (hr0 : H.rank = 0) (c : F) :
    countAffineShift H c = if c = 0 then 1 else 0 := by
  let _ : Invertible (2 : F) := invertibleOfNonzero (Ring.two_ne_zero hF)
  obtain ⟨P, d, hP, hdiag⟩ := Matrix.IsSymm.exists_isUnit_transpose_mul_mul_eq_diagonal hH
  rw [countAffineShift_eq_card_diagonal_filter hF hH hP hdiag c]
  have hcard0 : Fintype.card {i : ι // d i ≠ 0} = 0 := by
    rw [Fintype.card_subtype, rank_eq_card_filter_of_transpose_mul_mul_eq_diagonal hP hdiag, hr0]
  have hempty : IsEmpty {i : ι // d i ≠ 0} := Fintype.card_eq_zero_iff.mp hcard0
  split_ifs with hc
  · subst hc; simp
  · have hne : (0 : F) ≠ -c := fun h ↦ hc (neg_eq_zero.mp h.symm)
    simp [hne]

/-- **Affine-shift fiber count in positive even rank (explicit diagonalization)**. -/
theorem countAffineShift_of_rank_eq_two_mul_add_two_of_diagonal (hF : ringChar F ≠ 2)
    {H P : Matrix ι ι F} (hH : H.IsSymm) {d : ι → F} (hP : IsUnit P)
    (hdiag : Pᵀ * H * P = diagonal d) {k : ℕ} (hr : H.rank = 2 * k + 2) (c : F) :
    (countAffineShift H c : ℤ) =
      (Fintype.card F : ℤ) ^ (H.rank - 1) +
        quadraticChar F
          ((-1) ^ (H.rank / 2) * ∏ i ∈ Finset.univ.filter (fun i ↦ d i ≠ 0), d i) *
          (Fintype.card F : ℤ) ^ (H.rank / 2 - 1) *
          if c = 0 then (Fintype.card F : ℤ) - 1 else -1 := by
  rw [countAffineShift_eq_card_diagonal_filter hF hH hP hdiag c]
  have hcard : Fintype.card {i : ι // d i ≠ 0} = 2 * k + 2 := by
    rw [Fintype.card_subtype, rank_eq_card_filter_of_transpose_mul_mul_eq_diagonal hP hdiag, hr]
  rw [TauCeti.card_sum_mul_sq_eq_of_card_eq_two_mul_add_two hF hcard (fun i ↦ i.property) (-c),
    prod_coe_sort_filter_ne_zero d (fun i ↦ d i ≠ 0), hr]
  simp only [show 2 * k + 2 - 1 = 2 * k + 1 by omega, show (2 * k + 2) / 2 = k + 1 by omega,
    show k + 1 - 1 = k by omega, neg_eq_zero]

/-- **Affine-shift fiber count in positive even rank (`diagQuadChar` form)**. -/
theorem countAffineShift_of_rank_eq_two_mul_add_two [Invertible (2 : F)]
    {H : Matrix ι ι F} (hH : H.IsSymm) {k : ℕ} (hr : H.rank = 2 * k + 2) (c : F) :
    (countAffineShift H c : ℤ) =
      (Fintype.card F : ℤ) ^ (H.rank - 1) +
        quadraticChar F ((-1) ^ (H.rank / 2)) * hH.diagQuadChar *
          (Fintype.card F : ℤ) ^ (H.rank / 2 - 1) *
          if c = 0 then (Fintype.card F : ℤ) - 1 else -1 := by
  obtain ⟨P, d, hP, hdiag⟩ := Matrix.IsSymm.exists_isUnit_transpose_mul_mul_eq_diagonal hH
  rw [hH.countAffineShift_of_rank_eq_two_mul_add_two_of_diagonal
      (ringChar_ne_two_of_invertible (F := F)) hP hdiag hr c,
    hH.diagQuadChar_eq_of_transpose_mul_mul_eq_diagonal hP hdiag, map_mul]

/-- **Affine-shift fiber count in odd rank (explicit diagonalization)**. -/
theorem countAffineShift_of_rank_eq_two_mul_add_one_of_diagonal (hF : ringChar F ≠ 2)
    {H P : Matrix ι ι F} (hH : H.IsSymm) {d : ι → F} (hP : IsUnit P)
    (hdiag : Pᵀ * H * P = diagonal d) {k : ℕ} (hr : H.rank = 2 * k + 1) (c : F) :
    (countAffineShift H c : ℤ) =
      (Fintype.card F : ℤ) ^ (H.rank - 1) +
        quadraticChar F
          ((-1) ^ ((H.rank - 1) / 2) *
            (∏ i ∈ Finset.univ.filter (fun i ↦ d i ≠ 0), d i) * (-c)) *
          (Fintype.card F : ℤ) ^ ((H.rank - 1) / 2) := by
  rw [countAffineShift_eq_card_diagonal_filter hF hH hP hdiag c]
  have hcard : Fintype.card {i : ι // d i ≠ 0} = 2 * k + 1 := by
    rw [Fintype.card_subtype, rank_eq_card_filter_of_transpose_mul_mul_eq_diagonal hP hdiag, hr]
  rw [TauCeti.card_sum_mul_sq_eq_of_card_eq_two_mul_add_one hF hcard (fun i ↦ i.property) (-c),
    prod_coe_sort_filter_ne_zero d (fun i ↦ d i ≠ 0), hr]
  simp only [show 2 * k + 1 - 1 = 2 * k by omega, show 2 * k / 2 = k by omega]

/-- **Affine-shift fiber count in odd rank (`diagQuadChar` form)**. -/
theorem countAffineShift_of_rank_eq_two_mul_add_one [Invertible (2 : F)]
    {H : Matrix ι ι F} (hH : H.IsSymm) {k : ℕ} (hr : H.rank = 2 * k + 1) (c : F) :
    (countAffineShift H c : ℤ) =
      (Fintype.card F : ℤ) ^ (H.rank - 1) +
        quadraticChar F ((-1) ^ ((H.rank - 1) / 2)) * hH.diagQuadChar *
          quadraticChar F (-c) * (Fintype.card F : ℤ) ^ ((H.rank - 1) / 2) := by
  obtain ⟨P, d, hP, hdiag⟩ := Matrix.IsSymm.exists_isUnit_transpose_mul_mul_eq_diagonal hH
  rw [hH.countAffineShift_of_rank_eq_two_mul_add_one_of_diagonal
      (ringChar_ne_two_of_invertible (F := F)) hP hdiag hr c,
    hH.diagQuadChar_eq_of_transpose_mul_mul_eq_diagonal hP hdiag, map_mul, map_mul]

section ZModAffineBridge

variable {p : ℕ} [Fact p.Prime]

/-- Characterization of when the shifted `ZMod p` quadratic Gauss sum equals
`ZMod.stdAddChar c * ∑ x, ZMod.stdAddChar (x ⬝ᵥ H *ᵥ x)`. -/
theorem sum_stdAddChar_dotProduct_mulVec_add_dotProduct_eq_iff (hp : p ≠ 2)
    {H : Matrix ι ι (ZMod p)} (hH : H.IsSymm) (b : ι → ZMod p) (c : ZMod p) :
    ∑ x : ι → ZMod p, ZMod.stdAddChar (x ⬝ᵥ H *ᵥ x + b ⬝ᵥ x) =
        ZMod.stdAddChar c * ∑ x : ι → ZMod p, ZMod.stdAddChar (x ⬝ᵥ H *ᵥ x) ↔
      ∃ y : ι → ZMod p, (2 : ZMod p) • (H *ᵥ y) + b = 0 ∧ (2 : ZMod p)⁻¹ * (b ⬝ᵥ y) = c := by
  have hF : ringChar (ZMod p) ≠ 2 := zmod_two_ne_zero hp
  have hS0 : ∑ x : ι → ZMod p, ZMod.stdAddChar (x ⬝ᵥ H *ᵥ x) ≠ 0 := by
    simpa using hH.sum_stdAddChar_dotProduct_mulVec_ne_zero hp (a := 1) one_ne_zero
  constructor
  · intro heq
    by_cases hsol : ∃ y : ι → ZMod p, (2 : ZMod p) • (H *ᵥ y) + b = 0
    · obtain ⟨y, hy⟩ := hsol
      rw [hH.sum_addChar_dotProduct_mulVec_add_dotProduct_eq_mul hF hy ZMod.stdAddChar] at heq
      exact ⟨y, hy, ZMod.injective_stdAddChar (mul_right_cancel₀ hS0 heq)⟩
    · exfalso
      rw [hH.sum_addChar_dotProduct_mulVec_add_dotProduct_eq_zero_complex hF hsol
        (ZMod.isPrimitive_stdAddChar p)] at heq
      have hc0 : ZMod.stdAddChar c ≠ 0 := by rw [ZMod.stdAddChar_apply]; exact Circle.coe_ne_zero _
      exact (mul_ne_zero hc0 hS0) heq.symm
  · rintro ⟨y, hy, rfl⟩
    exact hH.sum_addChar_dotProduct_mulVec_add_dotProduct_eq_mul hF hy ZMod.stdAddChar

/-- **Complex-sum bridge for `countAffineShift` over `ZMod p`**. -/
theorem card_sum_stdAddChar_dotProduct_mulVec_add_dotProduct_eq (hp : p ≠ 2)
    {H : Matrix ι ι (ZMod p)} (hH : H.IsSymm) (c : ZMod p) :
    #{b : ι → ZMod p | ∑ x : ι → ZMod p, ZMod.stdAddChar (x ⬝ᵥ H *ᵥ x + b ⬝ᵥ x) =
        ZMod.stdAddChar c * ∑ x : ι → ZMod p, ZMod.stdAddChar (x ⬝ᵥ H *ᵥ x)} =
      countAffineShift H c := by
  classical
  rw [countAffineShift_def]; congr 1; ext b
  simp [hH.sum_stdAddChar_dotProduct_mulVec_add_dotProduct_eq_iff hp b c]

/-- **Complex-sum bridge for vanishing affine shifts over `ZMod p`**. -/
theorem card_sum_stdAddChar_dotProduct_mulVec_add_dotProduct_eq_zero (hp : p ≠ 2)
    {H : Matrix ι ι (ZMod p)} (hH : H.IsSymm) :
    #{b : ι → ZMod p | ∑ x : ι → ZMod p, ZMod.stdAddChar (x ⬝ᵥ H *ᵥ x + b ⬝ᵥ x) = 0} =
      p ^ Fintype.card ι - p ^ H.rank := by
  classical
  have hF : ringChar (ZMod p) ≠ 2 := zmod_two_ne_zero hp
  have hS0 : ∑ x : ι → ZMod p, ZMod.stdAddChar (x ⬝ᵥ H *ᵥ x) ≠ 0 := by
    simpa using hH.sum_stdAddChar_dotProduct_mulVec_ne_zero hp (a := 1) one_ne_zero
  have hiff : ∀ b : ι → ZMod p, ∑ x : ι → ZMod p, ZMod.stdAddChar (x ⬝ᵥ H *ᵥ x + b ⬝ᵥ x) = 0 ↔
      ¬ ∃ y : ι → ZMod p, (2 : ZMod p) • (H *ᵥ y) + b = 0 := fun b ↦ ⟨fun h0 ⟨y, hy⟩ ↦ by
    rw [hH.sum_addChar_dotProduct_mulVec_add_dotProduct_eq_mul hF hy ZMod.stdAddChar] at h0
    have hc0 : ZMod.stdAddChar ((2 : ZMod p)⁻¹ * (b ⬝ᵥ y)) ≠ 0 := by
      rw [ZMod.stdAddChar_apply]; exact Circle.coe_ne_zero _
    exact (mul_ne_zero hc0 hS0) h0, fun hnot ↦
    hH.sum_addChar_dotProduct_mulVec_add_dotProduct_eq_zero_complex hF hnot
      (ZMod.isPrimitive_stdAddChar p)⟩
  have hcard := card_not_exists_two_smul_mulVec_add_eq_zero hF H
  rw [ZMod.card] at hcard; rw [← hcard]; congr 1; ext b; simp [hiff b]

end ZModAffineBridge

end AffineShiftFiber

end Matrix.IsSymm

/-! ### 6. Concrete non-vacuity and sharpness witnesses over `ZMod 3` and `ZMod 5` -/

section Examples

example : let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    let _ : Invertible (2 : ZMod 5) := invertibleOfNonzero (by decide : (2 : ZMod 5) ≠ 0)
    let H : Matrix (Fin 2) (Fin 2) (ZMod 5) := Matrix.diagonal ![1, 0]
    (Matrix.isSymm_diagonal ![1, 0] : H.IsSymm).diagQuadChar = 1 ∧
      Matrix.IsSymm.countAffineShift H (1 : ZMod 5) = 2 := by
  intro _ _ H
  have hH : H.IsSymm := Matrix.isSymm_diagonal ![1, 0]
  have hrank : H.rank = 1 := by rw [Matrix.rank_diagonal]; decide
  refine ⟨by rw [Matrix.IsSymm.diagQuadChar_diagonal]; decide, ?_⟩
  have hc := hH.countAffineShift_of_rank_eq_two_mul_add_one (k := 0) hrank (1 : ZMod 5)
  rw [hrank, Matrix.IsSymm.diagQuadChar_diagonal] at hc
  exact_mod_cast (show (Matrix.IsSymm.countAffineShift H (1 : ZMod 5) : ℤ) = 2 by
    rw [hc]; decide)

example : let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
    let _ : Invertible (2 : ZMod 3) := invertibleOfNonzero (by decide : (2 : ZMod 3) ≠ 0)
    let H : Matrix (Fin 2) (Fin 2) (ZMod 3) := Matrix.diagonal ![1, 2]
    (Matrix.isSymm_diagonal ![1, 2] : H.IsSymm).diagQuadChar = -1 ∧
      Matrix.IsSymm.countAffineShift H (0 : ZMod 3) = 5 ∧
      Matrix.IsSymm.countAffineShift H (1 : ZMod 3) = 2 := by
  intro _ _ H
  have hH : H.IsSymm := Matrix.isSymm_diagonal ![1, 2]
  have hrank : H.rank = 2 := by rw [Matrix.rank_diagonal]; decide
  refine ⟨by rw [Matrix.IsSymm.diagQuadChar_diagonal]; decide, ?_, ?_⟩
  · have h0 := hH.countAffineShift_of_rank_eq_two_mul_add_two (k := 0) hrank (0 : ZMod 3)
    rw [hrank, Matrix.IsSymm.diagQuadChar_diagonal] at h0
    exact_mod_cast (show (Matrix.IsSymm.countAffineShift H (0 : ZMod 3) : ℤ) = 5 by
      rw [h0]; decide)
  · have h1 := hH.countAffineShift_of_rank_eq_two_mul_add_two (k := 0) hrank (1 : ZMod 3)
    rw [hrank, Matrix.IsSymm.diagQuadChar_diagonal] at h1
    exact_mod_cast (show (Matrix.IsSymm.countAffineShift H (1 : ZMod 3) : ℤ) = 2 by
      rw [h1]; decide)

end Examples
