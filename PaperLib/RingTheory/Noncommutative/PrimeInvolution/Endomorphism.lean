module

public import PaperLib.RingTheory.Noncommutative.PrimeInvolution.Herstein
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose

import PaperLib.RingTheory.SimpleRing.NonUnitalHerstein
import PaperLib.RingTheory.TwoSidedIdeal.Prime
import Mathlib.Algebra.Ring.Center
import Mathlib.Tactic.FinCases

/-!
# Centralizing and Star-Centralizing Ring Endomorphisms in Prime Rings

Develops commutativity criteria for associative (possibly non-unital) prime rings admitting
centralizing or `⋆`-centralizing ring endomorphisms `g : R →ₙ+* R`, together with matrix sharpness
witnesses over `ℂ` and `ZMod 2`:

- **Centralizing and `⋆`-centralizing endomorphisms (`PaperLib.IsPrimeRing`)**:
  - `PaperLib.IsPrimeRing.mul_comm_of_forall_map_sub_mem_center` (characteristic-free): if
    `g ≠ NonUnitalRingHom.id R` and `g x - x ∈ Set.center R` for all `x`, then `R` is commutative.
  - `PaperLib.IsPrimeRing.mul_comm_of_forall_map_add_mem_center`: if
    `PaperLib.Ring.IsNTorsionFree 2 R` and `g x + x ∈ Set.center R` for all `x`, then `R` is
    commutative.
  - `PaperLib.IsPrimeRing.mul_comm_of_forall_map_sub_star_mem_center`: if `[StarRing R]`,
    `PaperLib.Ring.IsNTorsionFree 2 R`, and `g x - star x ∈ Set.center R` for all `x` (valid for
    involutions of both the first and the second kind), then `R` is commutative.
- **Second-kind structure and sign sharpness on `Matrix (Fin 2) (Fin 2) ℂ` (`PaperLib.Matrix`)**:
  - `PaperLib.Matrix.isPrimeRing_fin_two_complex`,
    `PaperLib.Matrix.isNTorsionFree_two_fin_two_complex`,
    `PaperLib.Matrix.instIsSecondKindFinTwoComplex`,
    `PaperLib.Matrix.not_mul_comm_fin_two_complex`, and explicit central skew-adjoint and
    self-adjoint witnesses.
  - The symplectic-conjugate endomorphism `PaperLib.Matrix.symplecticConjEndo`
    (`A ↦ J * A.map star * (-J)`), showing `PaperLib.Matrix.symplecticConjEndo_ne_id` and
    `PaperLib.Matrix.symplecticConjEndo_add_star_mem_center`
    (`g A + star A = star (A 0 0 + A 1 1) • 1`), so changing `g x - star x` to `g x + star x` fails
    even on a `2`-torsion-free prime `⋆`-ring of the second kind.
- **Sharpness of `g ≠ id` and `2`-torsion-freeness**:
  - `PaperLib.Matrix.id_map_sub_mem_center_fin_two_complex` (`g = id` satisfies
    `g A - A ∈ Set.center` on noncommutative `Matrix (Fin 2) (Fin 2) ℂ`).
  - `PaperLib.Matrix.charTwoSwapEndo`, `PaperLib.Matrix.charTwo_map_add_mem_center`, and
    `PaperLib.Matrix.charTwo_map_sub_transpose_mem_center` on `Matrix (Fin 2) (Fin 2) (ZMod 2)`
    with `starRingOfComm` (`star A = Aᵀ`).

## Main definitions

* `PaperLib.Matrix.symplecticConjEndo`, `PaperLib.Matrix.charTwoSwapEndo`

## Main results

* `PaperLib.IsPrimeRing.mul_comm_of_forall_map_sub_mem_center`,
  `PaperLib.IsPrimeRing.mul_comm_of_forall_map_add_mem_center`,
  `PaperLib.IsPrimeRing.mul_comm_of_forall_map_sub_star_mem_center`
* `PaperLib.Matrix.isPrimeRing_fin_two_complex`,
  `PaperLib.Matrix.isNTorsionFree_two_fin_two_complex`,
  `PaperLib.Matrix.not_mul_comm_fin_two_complex`,
  `PaperLib.Matrix.center_fin_two_complex_eq_range`,
  `PaperLib.Matrix.instIsSecondKindFinTwoComplex`,
  `PaperLib.Matrix.exists_mem_skewAdjoint_center_ne_zero_fin_two_complex`,
  `PaperLib.Matrix.exists_mem_selfAdjoint_center_ne_zero_fin_two_complex`
* `PaperLib.Matrix.symplecticConjEndo_def`, `PaperLib.Matrix.symplecticConjEndo_apply`,
  `PaperLib.Matrix.symplecticConjEndo_apply_00`, `PaperLib.Matrix.symplecticConjEndo_apply_01`,
  `PaperLib.Matrix.symplecticConjEndo_apply_10`, `PaperLib.Matrix.symplecticConjEndo_apply_11`,
  `PaperLib.Matrix.symplecticConjEndo_one`, `PaperLib.Matrix.symplecticConjEndo_involutive`,
  `PaperLib.Matrix.symplecticConjEndo_eq_conj`, `PaperLib.Matrix.symplecticConjEndo_ne_id`,
  `PaperLib.Matrix.symplecticConjEndo_add_star_eq_smul`,
  `PaperLib.Matrix.symplecticConjEndo_add_star_mem_center`,
  `PaperLib.Matrix.not_exists_endo_forall_sub_star_mem_center_fin_two_complex`
* `PaperLib.Matrix.id_map_sub_mem_center_fin_two_complex`,
  `PaperLib.Matrix.not_mul_comm_fin_two_zmod_two`,
  `PaperLib.Matrix.not_isNTorsionFree_two_fin_two_zmod_two`,
  `PaperLib.Matrix.charTwoSwapEndo_def`, `PaperLib.Matrix.charTwoSwapEndo_apply`,
  `PaperLib.Matrix.charTwoSwapEndo_one`, `PaperLib.Matrix.charTwoSwapEndo_involutive`,
  `PaperLib.Matrix.charTwoSwapEndo_ne_id`, `PaperLib.Matrix.charTwo_map_add_mem_center`,
  `PaperLib.Matrix.charTwo_map_sub_transpose_mem_center`

## References

* I. N. Herstein, *Jordan derivations of prime rings*, Proc. Amer. Math. Soc. **8** (1957),
  1104–1110, DOI `10.1090/s0002-9939-1957-0095864-2`.
* E. C. Posner, *Derivations in prime rings*, Proc. Amer. Math. Soc. **8** (1957), 1093–1100,
  DOI `10.1090/s0002-9939-1957-0095863-0`.
* S. A. Amitsur, *Rings with involution*, Israel J. Math. **6** (1968), 99–106,
  DOI `10.1007/bf02760175`.
* N. Jacobson, *Structure of Rings*, AMS Colloquium Publications **37** (1956),
  ISBN `978-0-8218-1037-8`.
* T. Y. Lam, *Lectures on Modules and Rings*, Graduate Texts in Mathematics **189**, Springer
  (1999), DOI `10.1007/978-1-4612-0525-8`.
* Gurninder Singh Sandhu, Geetika Gudwani, Mohammadi El Hamdoui, *Commutativity criteria for
  prime rings with involution via pairs of endomorphisms*, arXiv:2601.06576 (2026) (source
  licensed under CC BY 4.0).
-/

public section

namespace PaperLib

/-! ### 1. Centralizing and star-centralizing ring endomorphisms in prime rings -/

namespace IsPrimeRing

section Endomorphisms

variable {R : Type*} [NonUnitalRing R] [IsPrimeRing R]

/-- **Characteristic-free centralizing difference**: in any associative (possibly non-unital)
prime ring `R`, if a non-identity ring endomorphism `g : R →ₙ+* R` satisfies
`g x - x ∈ Set.center R` for all `x : R`, then `R` is commutative. -/
theorem mul_comm_of_forall_map_sub_mem_center (g : R →ₙ+* R)
    (hg : g ≠ NonUnitalRingHom.id R) (h : ∀ x : R, g x - x ∈ Set.center R) :
    ∀ x y : R, x * y = y * x := by
  let d : R → R := fun x ↦ g x - x
  have hd_sub : ∀ a b : R, d (a - b) = d a - d b := fun a b ↦ by
    simp only [d, map_sub]
    abel
  have hd_mul : ∀ x y : R, d (x * y) = x * d y + d x * y + d x * d y := fun x y ↦ by
    simp only [d, map_mul, mul_sub, sub_mul]
    abel
  have hd_mul_comm : ∀ x y : R, d (x * y) = d (y * x) := fun x y ↦ by
    have h1 : x * d y = d y * x := Semigroup.mem_center_iff.mp (h y) x
    have h2 : d x * y = y * d x := (Semigroup.mem_center_iff.mp (h x) y).symm
    have h3 : d x * d y = d y * d x := Semigroup.mem_center_iff.mp (h y) (d x)
    rw [hd_mul x y, hd_mul y x, h1, h2, h3]
    abel
  have hd_lie : ∀ x y : R, d ⁅x, y⁆ = 0 := fun x y ↦ by
    rw [_root_.Ring.lie_def, hd_sub, hd_mul_comm x y, sub_self]
  have hx₀ : ∃ x₀ : R, g x₀ ≠ x₀ := by
    by_contra! hall
    exact hg (DFunLike.ext g (NonUnitalRingHom.id R) hall)
  obtain ⟨x₀, hx₀⟩ := hx₀
  have hd0 : d x₀ ≠ 0 := sub_ne_zero.mpr hx₀
  refine mul_comm_of_forall_lie_mem_center fun y z ↦ ?_
  have hprod : d x₀ * ⁅y, z⁆ ∈ Set.center R := by
    have hid : d (x₀ * ⁅y, z⁆) = d x₀ * ⁅y, z⁆ := by
      rw [hd_mul, hd_lie y z, mul_zero, zero_add, mul_zero, add_zero]
    exact hid ▸ h (x₀ * ⁅y, z⁆)
  exact (mem_center_or_eq_zero_of_mem_center_mul (h x₀) hprod).resolve_right hd0

/-- **Centralizing sum**: in a `2`-torsion-free associative (possibly non-unital) prime ring `R`,
if a ring endomorphism `g : R →ₙ+* R` satisfies `g x + x ∈ Set.center R` for all `x : R`, then
`R` is commutative. -/
theorem mul_comm_of_forall_map_add_mem_center (g : R →ₙ+* R) (h2 : Ring.IsNTorsionFree 2 R)
    (h : ∀ x : R, g x + x ∈ Set.center R) : ∀ x y : R, x * y = y * x := by
  let s : R → R := fun x ↦ g x + x
  have hs_sub : ∀ a b : R, s (a - b) = s a - s b := fun a b ↦ by
    simp only [s, map_sub]
    abel
  have hid : ∀ x y : R,
      s (x * y) - s x * s y + s x * y + x * s y = (2 : ℕ) • (x * y) := fun x y ↦ by
    simp only [s, map_mul, add_mul, mul_add, two_nsmul]
    abel
  refine mul_comm_of_forall_lie_mem_center fun x y ↦ ?_
  have htwo_lie : (2 : ℕ) • ⁅x, y⁆ = s ⁅x, y⁆ := by
    have h1 : s x * s y = s y * s x := Semigroup.mem_center_iff.mp (h y) (s x)
    have h2' : s x * y = y * s x := (Semigroup.mem_center_iff.mp (h x) y).symm
    have h3 : x * s y = s y * x := Semigroup.mem_center_iff.mp (h y) x
    rw [_root_.Ring.lie_def, nsmul_sub, ← hid x y, ← hid y x, h1, h2', h3, hs_sub]
    abel
  exact h2.mem_center_of_two_nsmul_mem_center (htwo_lie ▸ h ⁅x, y⁆)

/-- **Star-centralizing difference (first and second kind)**: in a `2`-torsion-free associative
(possibly non-unital) prime `⋆`-ring `R` (with involution of either kind), if a ring endomorphism
`g : R →ₙ+* R` satisfies `g x - star x ∈ Set.center R` for all `x : R`, then `R` is
commutative. -/
theorem mul_comm_of_forall_map_sub_star_mem_center [StarRing R] (g : R →ₙ+* R)
    (h2 : Ring.IsNTorsionFree 2 R) (h : ∀ x : R, g x - star x ∈ Set.center R) :
    ∀ x y : R, x * y = y * x := by
  let t : R → R := fun x ↦ g x - star x
  have ht_sub : ∀ a b : R, t (a - b) = t a - t b := fun a b ↦ by
    simp only [t, map_sub, star_sub]
    abel
  have hid : ∀ x y : R,
      t (x * y) = ⁅star x, star y⁆ + star x * t y + t x * star y + t x * t y := fun x y ↦ by
    simp only [t, map_mul, star_mul, _root_.Ring.lie_def, mul_sub, sub_mul]
    abel
  have hstar_cent : ∀ x y : R, ⁅star x, star y⁆ ∈ Set.center R := fun x y ↦ by
    have htwo_lie : (2 : ℕ) • ⁅star x, star y⁆ = t ⁅x, y⁆ := by
      have h1 : star x * t y = t y * star x := Semigroup.mem_center_iff.mp (h y) (star x)
      have h2' : t x * star y = star y * t x :=
        (Semigroup.mem_center_iff.mp (h x) (star y)).symm
      have h3 : t x * t y = t y * t x := Semigroup.mem_center_iff.mp (h y) (t x)
      have hflip : ⁅star y, star x⁆ = -⁅star x, star y⁆ := by
        rw [_root_.Ring.lie_def, _root_.Ring.lie_def, neg_sub]
      rw [_root_.Ring.lie_def x y, ht_sub, hid x y, hid y x, h1, h2', h3, hflip, two_nsmul]
      abel
    exact h2.mem_center_of_two_nsmul_mem_center (htwo_lie ▸ h ⁅x, y⁆)
  refine mul_comm_of_forall_lie_mem_center fun x y ↦ ?_
  simpa only [star_star] using hstar_cent (star x) (star y)

end Endomorphisms

end IsPrimeRing

/-! ### 2. Structure and second-kind involution on `Matrix (Fin 2) (Fin 2) ℂ` -/

namespace Matrix

section ComplexMatrixStructure

/-- `Matrix (Fin 2) (Fin 2) ℂ` is a prime ring. -/
theorem isPrimeRing_fin_two_complex : IsPrimeRing (Matrix (Fin 2) (Fin 2) ℂ) := by
  have hC : IsPrimeRing ℂ := _root_.NonUnitalRing.isPrimeRing_iff_forall_mul_mul_eq_zero.mpr
    ⟨inferInstance, fun a b hab ↦ mul_eq_zero.mp (by simpa using hab 1)⟩
  exact (matrix_isPrimeRing_iff (n := Fin 2) (R := ℂ)).mpr hC

/-- `Matrix (Fin 2) (Fin 2) ℂ` is `2`-torsion-free. -/
theorem isNTorsionFree_two_fin_two_complex :
    Ring.IsNTorsionFree 2 (Matrix (Fin 2) (Fin 2) ℂ) := by
  refine Ring.isNTorsionFree_two_iff.mpr fun A hA ↦ ?_
  ext i j
  have hij : (2 : ℕ) • A i j = 0 := by
    simpa only [two_nsmul, Matrix.add_apply, Matrix.zero_apply] using congr($hA i j)
  rw [nsmul_eq_mul, Nat.cast_ofNat] at hij
  exact (mul_eq_zero.mp hij).resolve_left two_ne_zero

/-- `Matrix (Fin 2) (Fin 2) ℂ` is noncommutative, witnessed by `E₀₁` and `E₁₀`. -/
theorem not_mul_comm_fin_two_complex :
    ¬ ∀ A B : Matrix (Fin 2) (Fin 2) ℂ, A * B = B * A := by
  intro hcomm
  let E01 : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
  let E10 : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 1 else 0
  have h00 := congr($(hcomm E01 E10) 0 0)
  simp only [E01, E10, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_two, Fin.isValue] at h00
  norm_num at h00

/-- The center of `Matrix (Fin 2) (Fin 2) ℂ` equals the scalar matrices `Set.range (scalar _)`. -/
theorem center_fin_two_complex_eq_range :
    Set.center (Matrix (Fin 2) (Fin 2) ℂ) = Set.range (Matrix.scalar (Fin 2)) :=
  Matrix.center_eq_range ℂ

/-- Conjugate transposition on `Matrix (Fin 2) (Fin 2) ℂ` is an involution of the second kind,
witnessed by `Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ)`. -/
instance instIsSecondKindFinTwoComplex :
    StarRing.IsSecondKind (Matrix (Fin 2) (Fin 2) ℂ) := by
  refine StarRing.isSecondKind_iff.mpr ⟨Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ), ?_, ?_⟩
  · refine Semigroup.mem_center_iff.mpr fun A ↦ ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]
  · intro hstar
    have h00 := congr($hstar 0 0)
    simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
      Complex.star_def, Complex.conj_I] at h00
    exact (neg_ne_self.mpr Complex.I_ne_zero) h00

/-- Explicit nonzero central skew-adjoint element `(2 * Complex.I) • 1` in
`Matrix (Fin 2) (Fin 2) ℂ`. -/
theorem exists_mem_skewAdjoint_center_ne_zero_fin_two_complex :
    ∃ K ∈ skewAdjoint (Matrix (Fin 2) (Fin 2) ℂ),
      K ∈ Set.center (Matrix (Fin 2) (Fin 2) ℂ) ∧ K ≠ 0 := by
  refine ⟨(2 * Complex.I) • (1 : Matrix (Fin 2) (Fin 2) ℂ), ?_, ?_, ?_⟩
  · rw [skewAdjoint.mem_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, Complex.star_def, map_mul, Complex.conj_ofNat, Complex.conj_I,
      mul_neg, neg_smul]
  · refine Semigroup.mem_center_iff.mpr fun A ↦ ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]
  · intro h0
    have h00 := congr($h0 0 0)
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, Matrix.zero_apply,
      mul_eq_zero, OfNat.ofNat_ne_zero, Complex.I_ne_zero, or_self] at h00

/-- Explicit nonzero central self-adjoint element `(-4 : ℂ) • 1` in
`Matrix (Fin 2) (Fin 2) ℂ`. -/
theorem exists_mem_selfAdjoint_center_ne_zero_fin_two_complex :
    ∃ H ∈ selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ),
      H ∈ Set.center (Matrix (Fin 2) (Fin 2) ℂ) ∧ H ≠ 0 := by
  refine ⟨(-4 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ), ?_, ?_, ?_⟩
  · rw [selfAdjoint.mem_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, Complex.star_def, map_neg, Complex.conj_ofNat]
  · refine Semigroup.mem_center_iff.mpr fun A ↦ ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]
  · intro h0
    have h00 := congr($h0 0 0)
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
      Matrix.zero_apply] at h00
    norm_num at h00

end ComplexMatrixStructure

/-! ### 3. Symplectic-conjugate endomorphism and sign sharpness on `Matrix (Fin 2) (Fin 2) ℂ` -/

section SymplecticConjEndo

/-- The **symplectic-conjugate ring endomorphism** on `Matrix (Fin 2) (Fin 2) ℂ`, sending
`[[a, b], [c, d]]` to `[[star d, -star c], [-star b, star a]]` (equivalently `J * A.map star *
(-J)` for `J = [[0, 1], [-1, 0]]`). -/
def symplecticConjEndo : Matrix (Fin 2) (Fin 2) ℂ →ₙ+* Matrix (Fin 2) (Fin 2) ℂ where
  toFun A := Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then star (A 1 1) else -star (A 1 0))
    else (if j = 0 then -star (A 0 1) else star (A 0 0))
  map_zero' := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  map_add' A B := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring
  map_mul' A B := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- Definitional expansion of `PaperLib.Matrix.symplecticConjEndo`. -/
theorem symplecticConjEndo_def (A : Matrix (Fin 2) (Fin 2) ℂ) :
    symplecticConjEndo A = Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then star (A 1 1) else -star (A 1 0))
      else (if j = 0 then -star (A 0 1) else star (A 0 0)) := by
  rfl

/-- Entrywise evaluation of `PaperLib.Matrix.symplecticConjEndo`. -/
@[simp]
theorem symplecticConjEndo_apply (A : Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin 2) :
    symplecticConjEndo A i j =
      if i = 0 then (if j = 0 then star (A 1 1) else -star (A 1 0))
      else (if j = 0 then -star (A 0 1) else star (A 0 0)) := by
  rfl

/-- `(0, 0)`-entry of `PaperLib.Matrix.symplecticConjEndo A`. -/
theorem symplecticConjEndo_apply_00 (A : Matrix (Fin 2) (Fin 2) ℂ) :
    symplecticConjEndo A 0 0 = star (A 1 1) := by simp

/-- `(0, 1)`-entry of `PaperLib.Matrix.symplecticConjEndo A`. -/
theorem symplecticConjEndo_apply_01 (A : Matrix (Fin 2) (Fin 2) ℂ) :
    symplecticConjEndo A 0 1 = -star (A 1 0) := by simp

/-- `(1, 0)`-entry of `PaperLib.Matrix.symplecticConjEndo A`. -/
theorem symplecticConjEndo_apply_10 (A : Matrix (Fin 2) (Fin 2) ℂ) :
    symplecticConjEndo A 1 0 = -star (A 0 1) := by simp

/-- `(1, 1)`-entry of `PaperLib.Matrix.symplecticConjEndo A`. -/
theorem symplecticConjEndo_apply_11 (A : Matrix (Fin 2) (Fin 2) ℂ) :
    symplecticConjEndo A 1 1 = star (A 0 0) := by simp

/-- `PaperLib.Matrix.symplecticConjEndo` preserves the identity matrix `1`. -/
theorem symplecticConjEndo_one :
    symplecticConjEndo (1 : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- `PaperLib.Matrix.symplecticConjEndo` is an involution
(`symplecticConjEndo (symplecticConjEndo A) = A`). -/
theorem symplecticConjEndo_involutive (A : Matrix (Fin 2) (Fin 2) ℂ) :
    symplecticConjEndo (symplecticConjEndo A) = A := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Matrix conjugation representation of `PaperLib.Matrix.symplecticConjEndo`:
`symplecticConjEndo A = J * A.map star * (-J)` for `J = [[0, 1], [-1, 0]]`. -/
theorem symplecticConjEndo_eq_conj (A : Matrix (Fin 2) (Fin 2) ℂ) :
    let J : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0
    symplecticConjEndo A = J * A.map star * (-J) := by
  intro J
  ext i j
  fin_cases i <;> fin_cases j <;> simp [J, Matrix.mul_apply]

/-- `PaperLib.Matrix.symplecticConjEndo` is not the identity endomorphism. -/
theorem symplecticConjEndo_ne_id :
    symplecticConjEndo ≠ NonUnitalRingHom.id (Matrix (Fin 2) (Fin 2) ℂ) := by
  intro heq
  let E00 : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0
  have h00 := congr($(DFunLike.congr_fun heq E00) 0 0)
  simp only [symplecticConjEndo_apply_00, NonUnitalRingHom.id_apply, E00, Matrix.of_apply,
    Fin.isValue] at h00
  norm_num at h00

/-- Exact scalar-matrix formula for `symplecticConjEndo A + star A`: it equals
`star (A 0 0 + A 1 1) • 1` (conjugate trace times the identity matrix). -/
theorem symplecticConjEndo_add_star_eq_smul (A : Matrix (Fin 2) (Fin 2) ℂ) :
    symplecticConjEndo A + star A =
      star (A 0 0 + A 1 1) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.star_apply, add_comm]

/-- **Sign sharpness for `g x - star x ∈ Set.center R`**: on the noncommutative `2`-torsion-free
prime `⋆`-ring `Matrix (Fin 2) (Fin 2) ℂ` of the second kind, `symplecticConjEndo` satisfies
`symplecticConjEndo A + star A ∈ Set.center (Matrix (Fin 2) (Fin 2) ℂ)` for every matrix `A`. -/
theorem symplecticConjEndo_add_star_mem_center (A : Matrix (Fin 2) (Fin 2) ℂ) :
    symplecticConjEndo A + star A ∈ Set.center (Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [symplecticConjEndo_add_star_eq_smul]
  refine Semigroup.mem_center_iff.mpr fun B ↦ ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]

/-- By `PaperLib.IsPrimeRing.mul_comm_of_forall_map_sub_star_mem_center`, no ring endomorphism `h`
of `Matrix (Fin 2) (Fin 2) ℂ` can satisfy `h A - star A ∈ Set.center (Matrix (Fin 2) (Fin 2) ℂ)`
for all `A`. -/
theorem not_exists_endo_forall_sub_star_mem_center_fin_two_complex :
    ¬ ∃ h : Matrix (Fin 2) (Fin 2) ℂ →ₙ+* Matrix (Fin 2) (Fin 2) ℂ,
      ∀ A : Matrix (Fin 2) (Fin 2) ℂ,
        h A - star A ∈ Set.center (Matrix (Fin 2) (Fin 2) ℂ) := by
  rintro ⟨h, hh⟩
  have : IsPrimeRing (Matrix (Fin 2) (Fin 2) ℂ) := isPrimeRing_fin_two_complex
  exact not_mul_comm_fin_two_complex
    (IsPrimeRing.mul_comm_of_forall_map_sub_star_mem_center h
      isNTorsionFree_two_fin_two_complex hh)

end SymplecticConjEndo

/-! ### 4. Sharpness of `g ≠ id` and `2`-torsion-freeness -/

section Sharpness

/-- **Sharpness of `g ≠ id`**: on the noncommutative prime ring `Matrix (Fin 2) (Fin 2) ℂ`, the
identity endomorphism trivially satisfies `id A - A = 0 ∈ Set.center _`. -/
theorem id_map_sub_mem_center_fin_two_complex :
    (∀ A : Matrix (Fin 2) (Fin 2) ℂ,
      NonUnitalRingHom.id (Matrix (Fin 2) (Fin 2) ℂ) A - A ∈
        Set.center (Matrix (Fin 2) (Fin 2) ℂ)) ∧
      ¬ ∀ A B : Matrix (Fin 2) (Fin 2) ℂ, A * B = B * A := by
  refine ⟨fun A ↦ ?_, not_mul_comm_fin_two_complex⟩
  rw [NonUnitalRingHom.id_apply, sub_self]
  exact Set.zero_mem_center

/-- `Matrix (Fin 2) (Fin 2) (ZMod 2)` is noncommutative. -/
theorem not_mul_comm_fin_two_zmod_two :
    ¬ ∀ A B : Matrix (Fin 2) (Fin 2) (ZMod 2), A * B = B * A := by
  intro hcomm
  let E01 : Matrix (Fin 2) (Fin 2) (ZMod 2) :=
    Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
  let E10 : Matrix (Fin 2) (Fin 2) (ZMod 2) :=
    Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 1 else 0
  have h00 := congr($(hcomm E01 E10) 0 0)
  simp only [E01, E10, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_two, Fin.isValue,
    ↓reduceIte, Fin.reduceEq, and_self, mul_one, and_true, mul_zero, add_zero, true_and] at h00
  exact one_ne_zero h00

/-- `Matrix (Fin 2) (Fin 2) (ZMod 2)` is not `2`-torsion-free. -/
theorem not_isNTorsionFree_two_fin_two_zmod_two :
    ¬ Ring.IsNTorsionFree 2 (Matrix (Fin 2) (Fin 2) (ZMod 2)) := by
  intro htf
  have h1 : (2 : ℕ) • (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) = 0 := by
    rw [two_nsmul]
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  exact one_ne_zero (htf.eq_zero_of_nsmul_eq_zero h1)

/-- Inner conjugation by the swap permutation matrix `J₂ = [[0, 1], [1, 0]]` on
`Matrix (Fin 2) (Fin 2) (ZMod 2)`, sending `[[a, b], [c, d]]` to `[[d, c], [b, a]]`. -/
def charTwoSwapEndo :
    Matrix (Fin 2) (Fin 2) (ZMod 2) →ₙ+* Matrix (Fin 2) (Fin 2) (ZMod 2) where
  toFun A := Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then A 1 1 else A 1 0)
    else (if j = 0 then A 0 1 else A 0 0)
  map_zero' := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  map_add' A B := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  map_mul' A B := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- Definitional expansion of `PaperLib.Matrix.charTwoSwapEndo`. -/
theorem charTwoSwapEndo_def (A : Matrix (Fin 2) (Fin 2) (ZMod 2)) :
    charTwoSwapEndo A = Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then A 1 1 else A 1 0)
      else (if j = 0 then A 0 1 else A 0 0) := by
  rfl

/-- Entrywise evaluation of `PaperLib.Matrix.charTwoSwapEndo`. -/
@[simp]
theorem charTwoSwapEndo_apply (A : Matrix (Fin 2) (Fin 2) (ZMod 2)) (i j : Fin 2) :
    charTwoSwapEndo A i j =
      if i = 0 then (if j = 0 then A 1 1 else A 1 0)
      else (if j = 0 then A 0 1 else A 0 0) := by
  rfl

/-- `PaperLib.Matrix.charTwoSwapEndo` preserves the identity matrix `1`. -/
theorem charTwoSwapEndo_one :
    charTwoSwapEndo (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- `PaperLib.Matrix.charTwoSwapEndo` is an involution
(`charTwoSwapEndo (charTwoSwapEndo A) = A`). -/
theorem charTwoSwapEndo_involutive (A : Matrix (Fin 2) (Fin 2) (ZMod 2)) :
    charTwoSwapEndo (charTwoSwapEndo A) = A := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- `PaperLib.Matrix.charTwoSwapEndo` is not the identity endomorphism. -/
theorem charTwoSwapEndo_ne_id :
    charTwoSwapEndo ≠ NonUnitalRingHom.id (Matrix (Fin 2) (Fin 2) (ZMod 2)) := by
  intro heq
  let E00 : Matrix (Fin 2) (Fin 2) (ZMod 2) :=
    Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0
  have h00 := congr($(DFunLike.congr_fun heq E00) 0 0)
  simp only [charTwoSwapEndo_apply, Fin.isValue, ↓reduceIte, NonUnitalRingHom.id_apply, E00,
    Matrix.of_apply, and_self] at h00
  exact zero_ne_one h00

section CharTwoSharpness

open scoped _root_.Matrix

attribute [local instance] starRingOfComm
local instance instTrivialStarZModTwo : TrivialStar (ZMod 2) := ⟨fun _ ↦ rfl⟩

/-- **Characteristic-`2` sharpness for `g x + x ∈ Set.center R`**: on the noncommutative prime
ring `Matrix (Fin 2) (Fin 2) (ZMod 2)`, `g = NonUnitalRingHom.id _` satisfies
`g A + A = 0 ∈ Set.center _` for every `A`. -/
theorem charTwo_map_add_mem_center :
    IsPrimeRing (Matrix (Fin 2) (Fin 2) (ZMod 2)) ∧
      (¬ ∀ A B : Matrix (Fin 2) (Fin 2) (ZMod 2), A * B = B * A) ∧
      ∀ A : Matrix (Fin 2) (Fin 2) (ZMod 2),
        NonUnitalRingHom.id (Matrix (Fin 2) (Fin 2) (ZMod 2)) A + A ∈
          Set.center (Matrix (Fin 2) (Fin 2) (ZMod 2)) := by
  refine ⟨isPrimeRing_fin_two_zmod_two, not_mul_comm_fin_two_zmod_two, fun A ↦ ?_⟩
  have hzero : NonUnitalRingHom.id (Matrix (Fin 2) (Fin 2) (ZMod 2)) A + A = 0 := by
    ext i j
    simp only [NonUnitalRingHom.id_apply, Matrix.add_apply, Matrix.zero_apply]
    have hz : ∀ z : ZMod 2, z + z = 0 := fun z ↦ by fin_cases z <;> decide
    exact hz (A i j)
  rw [hzero]
  exact Set.zero_mem_center

/-- **Characteristic-`2` sharpness for `g x - star x ∈ Set.center R`**: equipping `ZMod 2` with
`starRingOfComm` (making `star A = Aᵀ` on `Matrix (Fin 2) (Fin 2) (ZMod 2)`), the swap
endomorphism `charTwoSwapEndo` satisfies `charTwoSwapEndo A - star A ∈ Set.center _` and
`charTwoSwapEndo A - Aᵀ ∈ Set.center _` for every `A`. -/
theorem charTwo_map_sub_transpose_mem_center :
    IsPrimeRing (Matrix (Fin 2) (Fin 2) (ZMod 2)) ∧
      (¬ ∀ A B : Matrix (Fin 2) (Fin 2) (ZMod 2), A * B = B * A) ∧
      (∀ A : Matrix (Fin 2) (Fin 2) (ZMod 2), star A = Aᵀ) ∧
      ∀ A : Matrix (Fin 2) (Fin 2) (ZMod 2),
        charTwoSwapEndo A - star A ∈ Set.center (Matrix (Fin 2) (Fin 2) (ZMod 2)) ∧
          charTwoSwapEndo A - Aᵀ ∈ Set.center (Matrix (Fin 2) (Fin 2) (ZMod 2)) := by
  refine ⟨isPrimeRing_fin_two_zmod_two, not_mul_comm_fin_two_zmod_two, fun A ↦ ?_, fun A ↦ ?_⟩
  · rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  · have htr :
        charTwoSwapEndo A - Aᵀ =
          (A 0 0 + A 1 1) • (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) := by
      ext i j
      fin_cases i <;> fin_cases j
      · simp only [Fin.zero_eta, Fin.isValue, Matrix.sub_apply, charTwoSwapEndo_apply, ↓reduceIte,
          Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
        have h00 : ∀ a d : ZMod 2, d - a = a + d := fun a d ↦ by
          fin_cases a <;> fin_cases d <;> decide
        exact h00 (A 0 0) (A 1 1)
      · simp
      · simp
      · simp only [Fin.mk_one, Fin.isValue, Matrix.sub_apply, charTwoSwapEndo_apply, one_ne_zero,
          ↓reduceIte, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
          mul_one]
        have h11 : ∀ a d : ZMod 2, a - d = a + d := fun a d ↦ by
          fin_cases a <;> fin_cases d <;> decide
        exact h11 (A 0 0) (A 1 1)
    have hcent : charTwoSwapEndo A - Aᵀ ∈ Set.center (Matrix (Fin 2) (Fin 2) (ZMod 2)) := by
      rw [htr]
      refine Semigroup.mem_center_iff.mpr fun B ↦ ?_
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact ⟨hcent, hcent⟩

end CharTwoSharpness

end Sharpness

end Matrix

end PaperLib
