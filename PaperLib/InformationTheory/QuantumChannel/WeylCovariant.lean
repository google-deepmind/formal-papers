module

public import PaperLib.InformationTheory.QuantumChannel.Defs
public import PaperLib.InformationTheory.UnitaryDesign.WeylHeisenberg

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite Fourier Transform and Weyl–Heisenberg Covariant Instruments

Standard computational and Fourier-conjugate sharp POVMs on `ZMod d` for arbitrary positive
dimension `d` (`[NeZero d]`), finite Fourier transform unitarity, Weyl–Heisenberg covariance and
twirl identities, Weyl-covariant channels and uniqueness of their noise-weight distributions,
Weyl–Heisenberg twirl-symmetrization of quantum instruments, and the classification of
Weyl–Heisenberg covariant quantum instruments via positive operator-valued measures on `ZMod d`
(`CaHeTo11`, Theorem 1).

## Main declarations

- Standard and Fourier-conjugate bases & operators: `Matrix.stdProj`, `Matrix.stdProj_def`,
  `Matrix.stdProj_apply`, `Matrix.stdProj_eq_single`, `Matrix.isSharpPOVM_stdProj`,
  `Matrix.sum_rootOfUnity_mul`, `Matrix.fourierMatrix`, `Matrix.fourierMatrix_def`,
  `Matrix.fourierMatrix_apply`, `Matrix.fourierMatrix_conjTranspose_mul_self`,
  `Matrix.fourierMatrix_mul_conjTranspose_self`, `Matrix.fourierMatrix_mem_unitaryGroup`,
  `Matrix.fourierProj`, `Matrix.fourierProj_def`, `Matrix.fourierProj_apply`,
  `Matrix.posSemidef_fourierProj`, `Matrix.isSharpPOVM_fourierProj`,
  `Matrix.areMutuallyUnbiasedPOVMs_stdProj_fourierProj`.
- Weyl–Heisenberg covariance, Fourier relations, and channels:
  `Matrix.weylHeisenberg_conj_stdProj`, `Matrix.weylHeisenberg_conj_fourierProj`,
  `Matrix.weylHeisenberg_neg_swap_eq_fourier_conj`,
  `Matrix.weylHeisenberg_zero_left_eq_sum_stdProj`,
  `Matrix.stdProj_eq_sum_weylHeisenberg_zero_left`,
  `Matrix.weylHeisenberg_zero_right_eq_sum_fourierProj`,
  `Matrix.fourierProj_eq_sum_weylHeisenberg_zero_right`,
  `Matrix.sum_weylHeisenberg_conj_eq_card_smul`, `Matrix.weylCovariantChannel`,
  `Matrix.weylCovariantChannel_def`, `Matrix.weylCovariantChannel_apply`,
  `Matrix.weylCovariantChannel_injective`, `Matrix.depolarizingMap_eq_weylCovariantChannel`.
- Weyl–Heisenberg covariant instruments & classification:
  `Matrix.IsWeylCovariantInstrument`, `Matrix.isWeylCovariantInstrument_def`,
  `Matrix.isWeylCovariantInstrument_iff`, `Matrix.weylSymmetrizeInstrument`,
  `Matrix.weylSymmetrizeInstrument_def`, `Matrix.weylSymmetrizeInstrument_apply`,
  `Matrix.isQuantumInstrument_weylSymmetrizeInstrument`,
  `Matrix.isWeylCovariantInstrument_weylSymmetrizeInstrument`,
  `Matrix.isJointInstrument_weylSymmetrizeInstrument`, `Matrix.weylLOperator`,
  `Matrix.weylLOperator_def`, `Matrix.weylLOperator_apply`,
  `Matrix.weylLOperator_conjTranspose_mul_self`, `Matrix.weylLOperator_mul_conjTranspose_self`,
  `Matrix.weylLOperator_mem_unitaryGroup`, `Matrix.weylCovariantInstrumentOfMeasure`,
  `Matrix.weylCovariantInstrumentOfMeasure_def`, `Matrix.weylCovariantInstrumentOfMeasure_apply`,
  `Matrix.weylCovariantInstrumentOfMeasure_apply_eq_sum`,
  `Matrix.weylCovariantInstrumentOfMeasure_entry`,
  `Matrix.isWeylCovariantInstrument_weylCovariantInstrumentOfMeasure`,
  `Matrix.isQuantumInstrument_weylCovariantInstrumentOfMeasure_of`,
  `Matrix.weylCovariantInstrumentOfMeasure_adjointMap_one`,
  `Matrix.weylCovariantInstrumentOfMeasure_sum_eq_weylCovariantChannel`,
  `Matrix.eq_of_weylCovariantInstrumentOfMeasure_eq`,
  `Matrix.isWeylCovariantInstrument_iff_exists_measure`.

## References

* C. Carmeli, T. Heinosaari, A. Toigo, *Postponing the choice: advantage of deferred
  measurements in quantum information processing*, arXiv:2502.19871 (2025) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace Kronecker MatrixOrder

namespace Matrix

private lemma inv_sqrt_mul_inv_sqrt (d : ℕ) :
    ((Real.sqrt d : ℝ)⁻¹ : ℂ) * ((Real.sqrt d : ℝ)⁻¹ : ℂ) = (d : ℂ)⁻¹ := by
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hd,
    Complex.ofReal_inv, Complex.ofReal_natCast]

private lemma star_inv_sqrt (d : ℕ) :
    star ((Real.sqrt d : ℝ)⁻¹ : ℂ) = ((Real.sqrt d : ℝ)⁻¹ : ℂ) := by
  rw [← Complex.ofReal_inv, RCLike.star_def, Complex.conj_ofReal]

private lemma card_zmod_ne_zero (d : ℕ) [NeZero d] : (d : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (NeZero.ne d)

private lemma weylHeisenberg_conj_entry {d : ℕ} [NeZero d] (x y : ZMod d)
    (A : Matrix (ZMod d) (ZMod d) ℂ) (a b : ZMod d) :
    (weylHeisenberg x y * A * (weylHeisenberg x y)ᴴ) a b =
      WeylHeisenberg.rootOfUnity (y * (a - b)) * A (a - x) (b - x) := by
  rw [Matrix.mul_assoc, Matrix.mul_apply, Finset.sum_eq_single (a - x)]
  · rw [weylHeisenberg_apply, ite_eq_left_iff.mpr fun h ↦ absurd (by ring) h, Matrix.mul_apply,
      Finset.sum_eq_single (b - x)]
    · rw [Matrix.conjTranspose_apply, weylHeisenberg_apply,
        ite_eq_left_iff.mpr fun h ↦ absurd (by ring) h, WeylHeisenberg.rootOfUnity_star]
      have hcomm :
          WeylHeisenberg.rootOfUnity (y * (a - x)) *
              (A (a - x) (b - x) * WeylHeisenberg.rootOfUnity (-(y * (b - x)))) =
            (WeylHeisenberg.rootOfUnity (y * (a - x)) *
              WeylHeisenberg.rootOfUnity (-(y * (b - x)))) * A (a - x) (b - x) := by ring
      rw [hcomm, ← WeylHeisenberg.rootOfUnity_add]; congr 2; ring
    · intro r _ hr
      rw [Matrix.conjTranspose_apply, weylHeisenberg_apply,
        ite_eq_right_iff.mpr fun h ↦ absurd (by linear_combination -h) hr, star_zero, mul_zero]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro r _ hr
    rw [weylHeisenberg_apply,
      ite_eq_right_iff.mpr fun h ↦ absurd (by linear_combination -h) hr, zero_mul]
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma conjTranspose_weylHeisenberg_conj_entry {d : ℕ} [NeZero d] (x y : ZMod d)
    (A : Matrix (ZMod d) (ZMod d) ℂ) (a b : ZMod d) :
    ((weylHeisenberg x y)ᴴ * A * weylHeisenberg x y) a b =
      WeylHeisenberg.rootOfUnity (y * (b - a)) * A (a + x) (b + x) := by
  rw [Matrix.mul_assoc, Matrix.mul_apply, Finset.sum_eq_single (a + x)]
  · rw [Matrix.conjTranspose_apply, weylHeisenberg_apply,
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h, WeylHeisenberg.rootOfUnity_star, Matrix.mul_apply,
      Finset.sum_eq_single (b + x)]
    · rw [weylHeisenberg_apply, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      have hcomm :
          WeylHeisenberg.rootOfUnity (-(y * a)) *
              (A (a + x) (b + x) * WeylHeisenberg.rootOfUnity (y * b)) =
            (WeylHeisenberg.rootOfUnity (-(y * a)) * WeylHeisenberg.rootOfUnity (y * b)) *
              A (a + x) (b + x) := by ring
      rw [hcomm, ← WeylHeisenberg.rootOfUnity_add]; congr 2; ring
    · intro r _ hr; rw [weylHeisenberg_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hr, mul_zero]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro r _ hr
    rw [Matrix.conjTranspose_apply, weylHeisenberg_apply,
      ite_eq_right_iff.mpr fun h ↦ absurd h hr, star_zero, zero_mul]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-! ### 1. Standard and Fourier-Conjugate Bases and Operators -/

section FourierBasis

/-- Standard computational basis rank-one projector `|e_z⟩⟨e_z|` on `Matrix (ZMod d) (ZMod d) ℂ`.
-/
def stdProj (d : ℕ) [NeZero d] (z : ZMod d) : Matrix (ZMod d) (ZMod d) ℂ :=
  ketBraProj (EuclideanSpace.basisFun (ZMod d) ℂ z)

/-- Definitional expansion of `Matrix.stdProj`. -/
theorem stdProj_def (d : ℕ) [NeZero d] (z : ZMod d) :
    stdProj d z = ketBraProj (EuclideanSpace.basisFun (ZMod d) ℂ z) := by rfl

/-- `stdProj d z` equals the matrix unit `Matrix.single z z 1`. -/
theorem stdProj_eq_single (d : ℕ) [NeZero d] (z : ZMod d) :
    stdProj d z = Matrix.single z z 1 := by
  ext i j
  rw [stdProj_def, ketBraProj_apply, EuclideanSpace.basisFun_apply, Matrix.single_apply]
  by_cases hi : z = i <;> by_cases hj : z = j <;> simp [PiLp.single_apply, hi, hj, eq_comm]

/-- Entrywise evaluation of `Matrix.stdProj d z` at `(i, j)`. -/
@[simp, grind =]
theorem stdProj_apply (d : ℕ) [NeZero d] (z i j : ZMod d) :
    stdProj d z i j = if z = i ∧ z = j then 1 else 0 := by
  rw [stdProj_eq_single, Matrix.single_apply]

/-- The standard computational projectors `stdProj d` form a sharp POVM on `ZMod d`. -/
theorem isSharpPOVM_stdProj (d : ℕ) [NeZero d] : IsSharpPOVM (stdProj d) :=
  (isSharpPOVM_iff_exists_orthonormalBasis (stdProj d)).mpr
    ⟨EuclideanSpace.basisFun (ZMod d) ℂ, fun _ ↦ rfl⟩

/-- Orthogonality of characters on `ZMod d`: `∑ u, ω^(u * v) = d * δ_{v, 0}`. -/
theorem sum_rootOfUnity_mul {d : ℕ} [NeZero d] (v : ZMod d) :
    ∑ u : ZMod d, WeylHeisenberg.rootOfUnity (u * v) = if v = 0 then (d : ℂ) else 0 := by
  have htr := trace_weylHeisenberg (0 : ZMod d) v
  simp only [true_and, Matrix.trace, Matrix.diag_apply, weylHeisenberg_apply, add_zero,
    ↓reduceIte] at htr
  simpa only [mul_comm v] using htr

/-- Finite Fourier transform matrix `F` on `ZMod d` with entries `F u z = d^(-1/2) * ω^(-u * z)`.
-/
def fourierMatrix (d : ℕ) : Matrix (ZMod d) (ZMod d) ℂ :=
  Matrix.of fun u z ↦ ((Real.sqrt d : ℝ)⁻¹ : ℂ) * WeylHeisenberg.rootOfUnity (-u * z)

/-- Definitional expansion of `Matrix.fourierMatrix`. -/
theorem fourierMatrix_def (d : ℕ) :
    fourierMatrix d =
      Matrix.of fun u z ↦ ((Real.sqrt d : ℝ)⁻¹ : ℂ) * WeylHeisenberg.rootOfUnity (-u * z) := by rfl

/-- Entrywise evaluation of `Matrix.fourierMatrix d` at `(u, z)`. -/
@[simp, grind =]
theorem fourierMatrix_apply (d : ℕ) (u z : ZMod d) :
    fourierMatrix d u z = ((Real.sqrt d : ℝ)⁻¹ : ℂ) * WeylHeisenberg.rootOfUnity (-u * z) := by rfl

/-- Left unitarity of the finite Fourier matrix: `(fourierMatrix d)ᴴ * fourierMatrix d = 1`. -/
@[simp]
theorem fourierMatrix_conjTranspose_mul_self (d : ℕ) [NeZero d] :
    (fourierMatrix d)ᴴ * fourierMatrix d = 1 := by
  ext j k
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hterm : ∀ u : ZMod d, (fourierMatrix d)ᴴ j u * fourierMatrix d u k =
      (d : ℂ)⁻¹ * WeylHeisenberg.rootOfUnity (u * (j - k)) := fun u ↦ by
    rw [Matrix.conjTranspose_apply, fourierMatrix_apply, fourierMatrix_apply, star_mul',
      star_inv_sqrt, WeylHeisenberg.rootOfUnity_star]
    calc (((Real.sqrt d : ℝ)⁻¹ : ℂ) * WeylHeisenberg.rootOfUnity (-(-u * j))) *
          (((Real.sqrt d : ℝ)⁻¹ : ℂ) * WeylHeisenberg.rootOfUnity (-u * k))
        = (((Real.sqrt d : ℝ)⁻¹ : ℂ) * ((Real.sqrt d : ℝ)⁻¹ : ℂ)) *
            (WeylHeisenberg.rootOfUnity (-(-u * j)) * WeylHeisenberg.rootOfUnity (-u * k)) := by
          ring
      _ = (d : ℂ)⁻¹ * WeylHeisenberg.rootOfUnity (-(-u * j) + -u * k) := by
          rw [inv_sqrt_mul_inv_sqrt, ← WeylHeisenberg.rootOfUnity_add]
      _ = (d : ℂ)⁻¹ * WeylHeisenberg.rootOfUnity (u * (j - k)) := by congr 2; ring
  simp_rw [hterm, ← Finset.mul_sum, sum_rootOfUnity_mul]
  by_cases hjk : j = k
  · subst hjk; simp [inv_mul_cancel₀ (card_zmod_ne_zero d)]
  · simp [sub_eq_zero.not.mpr hjk, hjk]

/-- The finite Fourier matrix `fourierMatrix d` is unitary. -/
theorem fourierMatrix_mem_unitaryGroup (d : ℕ) [NeZero d] :
    fourierMatrix d ∈ Matrix.unitaryGroup (ZMod d) ℂ :=
  Matrix.mem_unitaryGroup_iff'.mpr <| by simp [star_eq_conjTranspose]

/-- Right unitarity of the finite Fourier matrix: `fourierMatrix d * (fourierMatrix d)ᴴ = 1`. -/
@[simp]
theorem fourierMatrix_mul_conjTranspose_self (d : ℕ) [NeZero d] :
    fourierMatrix d * (fourierMatrix d)ᴴ = 1 := by
  simpa [star_eq_conjTranspose] using
    Matrix.mem_unitaryGroup_iff.mp (fourierMatrix_mem_unitaryGroup d)

/-- Fourier-conjugate sharp POVM projectors `Fᴴ * stdProj d z * F` on `ZMod d`. -/
def fourierProj (d : ℕ) [NeZero d] (z : ZMod d) : Matrix (ZMod d) (ZMod d) ℂ :=
  (fourierMatrix d)ᴴ * stdProj d z * fourierMatrix d

/-- Definitional expansion of `Matrix.fourierProj`. -/
theorem fourierProj_def (d : ℕ) [NeZero d] (z : ZMod d) :
    fourierProj d z = (fourierMatrix d)ᴴ * stdProj d z * fourierMatrix d := by rfl

/-- Entrywise evaluation of `Matrix.fourierProj d z` at `(i, j)`. -/
@[simp, grind =]
theorem fourierProj_apply (d : ℕ) [NeZero d] (z i j : ZMod d) :
    fourierProj d z i j = (d : ℂ)⁻¹ * WeylHeisenberg.rootOfUnity (z * (i - j)) := by
  rw [fourierProj_def, Matrix.mul_assoc, Matrix.mul_apply, Finset.sum_eq_single z]
  · rw [Matrix.mul_apply, Finset.sum_eq_single z]
    · rw [stdProj_apply, ite_eq_left_iff.mpr fun h ↦ absurd ⟨rfl, rfl⟩ h, one_mul,
        Matrix.conjTranspose_apply, fourierMatrix_apply, fourierMatrix_apply, star_mul',
        star_inv_sqrt, WeylHeisenberg.rootOfUnity_star]
      calc (((Real.sqrt d : ℝ)⁻¹ : ℂ) * WeylHeisenberg.rootOfUnity (-(-z * i))) *
            (((Real.sqrt d : ℝ)⁻¹ : ℂ) * WeylHeisenberg.rootOfUnity (-z * j))
          = (((Real.sqrt d : ℝ)⁻¹ : ℂ) * ((Real.sqrt d : ℝ)⁻¹ : ℂ)) *
              (WeylHeisenberg.rootOfUnity (-(-z * i)) * WeylHeisenberg.rootOfUnity (-z * j)) := by
            ring
        _ = (d : ℂ)⁻¹ * WeylHeisenberg.rootOfUnity (-(-z * i) + -z * j) := by
            rw [inv_sqrt_mul_inv_sqrt, ← WeylHeisenberg.rootOfUnity_add]
        _ = (d : ℂ)⁻¹ * WeylHeisenberg.rootOfUnity (z * (i - j)) := by congr 2; ring
    · intro k _ hk; rw [stdProj_apply, ite_eq_right_iff.mpr fun h ↦ absurd h.2.symm hk, zero_mul]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro k _ hk
    rw [Matrix.mul_apply, Finset.sum_eq_zero fun r _ ↦ by
      rw [stdProj_apply, ite_eq_right_iff.mpr fun h ↦ absurd h.1.symm hk, zero_mul], mul_zero]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Each Fourier-conjugate projector `fourierProj d z` is positive semidefinite. -/
theorem posSemidef_fourierProj (d : ℕ) [NeZero d] (z : ZMod d) :
    (fourierProj d z).PosSemidef := by
  rw [fourierProj_def]
  have hpsd :=
    ((isSharpPOVM_stdProj d).isPOVM.posSemidef z).mul_mul_conjTranspose_same
      (fourierMatrix d)ᴴ
  rwa [conjTranspose_conjTranspose] at hpsd

/-- The Fourier-conjugate projectors `fourierProj d` form a sharp POVM on `ZMod d`. -/
theorem isSharpPOVM_fourierProj (d : ℕ) [NeZero d] : IsSharpPOVM (fourierProj d) := by
  have hQ := isSharpPOVM_stdProj d
  rw [isSharpPOVM_iff, isPOVM_iff]
  refine ⟨⟨fun z ↦ posSemidef_fourierProj d z, ?_⟩, fun z ↦ ⟨?_, ?_⟩⟩
  · simp_rw [fourierProj_def, ← Matrix.sum_mul, ← Matrix.mul_sum, hQ.isPOVM.sum_eq_one,
      Matrix.mul_one, fourierMatrix_conjTranspose_mul_self]
  · rw [fourierProj_def]
    calc ((fourierMatrix d)ᴴ * stdProj d z * fourierMatrix d) *
          ((fourierMatrix d)ᴴ * stdProj d z * fourierMatrix d)
        = (fourierMatrix d)ᴴ * stdProj d z * (fourierMatrix d * (fourierMatrix d)ᴴ) *
            stdProj d z * fourierMatrix d := by simp only [Matrix.mul_assoc]
      _ = (fourierMatrix d)ᴴ * (stdProj d z * stdProj d z) * fourierMatrix d := by
          rw [fourierMatrix_mul_conjTranspose_self, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (fourierMatrix d)ᴴ * stdProj d z * fourierMatrix d := by rw [hQ.mul_self z]
  · rw [fourierProj_def, trace_mul_comm, ← Matrix.mul_assoc,
      fourierMatrix_mul_conjTranspose_self, Matrix.one_mul, hQ.trace_eq_one z]

/-- The standard POVM `stdProj d` and Fourier-conjugate POVM `fourierProj d` are mutually
unbiased: `Tr(stdProj d x * fourierProj d y) = (Fintype.card (ZMod d))⁻¹`. -/
theorem areMutuallyUnbiasedPOVMs_stdProj_fourierProj (d : ℕ) [NeZero d] :
    AreMutuallyUnbiasedPOVMs (stdProj d) (fourierProj d) := by
  rw [areMutuallyUnbiasedPOVMs_iff]
  intro x y
  rw [stdProj_eq_single, Matrix.trace_single_mul, one_smul, fourierProj_apply, sub_self, mul_zero,
    WeylHeisenberg.rootOfUnity_zero, mul_one, ZMod.card d]

end FourierBasis

/-! ### 2. Weyl–Heisenberg Covariance, Fourier Relations, and Weyl-Covariant Channels -/

section WeylIdentities

/-- Conjugation covariance of the standard POVM under Weyl–Heisenberg unitaries:
`W(x, y) * stdProj d z * W(x, y)ᴴ = stdProj d (x + z)`. -/
theorem weylHeisenberg_conj_stdProj {d : ℕ} [NeZero d] (x y z : ZMod d) :
    weylHeisenberg x y * stdProj d z * (weylHeisenberg x y)ᴴ = stdProj d (x + z) := by
  ext i j
  rw [weylHeisenberg_conj_entry, stdProj_apply, stdProj_apply]
  have hiff : (z = i - x ∧ z = j - x) ↔ (x + z = i ∧ x + z = j) :=
    ⟨fun ⟨hi, hj⟩ ↦ ⟨by linear_combination hi, by linear_combination hj⟩,
     fun ⟨hi, hj⟩ ↦ ⟨by linear_combination hi, by linear_combination hj⟩⟩
  split_ifs with h1 h2 h2
  · rw [← h2.1, ← h2.2, sub_self, mul_zero, WeylHeisenberg.rootOfUnity_zero, mul_one]
  · exact (h2 (hiff.mp h1)).elim
  · exact (h1 (hiff.mpr h2)).elim
  · rw [mul_zero]

/-- Conjugation covariance of the Fourier-conjugate POVM under Weyl–Heisenberg unitaries:
`W(x, y) * fourierProj d z * W(x, y)ᴴ = fourierProj d (y + z)`. -/
theorem weylHeisenberg_conj_fourierProj {d : ℕ} [NeZero d] (x y z : ZMod d) :
    weylHeisenberg x y * fourierProj d z * (weylHeisenberg x y)ᴴ = fourierProj d (y + z) := by
  ext i j
  rw [weylHeisenberg_conj_entry, fourierProj_apply, fourierProj_apply, mul_left_comm,
    ← WeylHeisenberg.rootOfUnity_add]
  congr 2; ring

/-- Fourier conjugation identity on Weyl–Heisenberg operators:
`W(-y, x) = ω^(x * y) • (Fᴴ * W(x, y) * F)`. -/
theorem weylHeisenberg_neg_swap_eq_fourier_conj {d : ℕ} [NeZero d] (x y : ZMod d) :
    weylHeisenberg (-y) x =
      WeylHeisenberg.rootOfUnity (x * y) •
        ((fourierMatrix d)ᴴ * weylHeisenberg x y * fourierMatrix d) := by
  ext i j
  rw [Matrix.smul_apply, smul_eq_mul, weylHeisenberg_apply, Matrix.mul_assoc, Matrix.mul_apply]
  have hcol : ∀ a : ZMod d,
      (fourierMatrix d)ᴴ i a * (weylHeisenberg x y * fourierMatrix d) a j =
        (d : ℂ)⁻¹ * WeylHeisenberg.rootOfUnity (a * (i + y - j) - x * (y - j)) := by
    intro a
    rw [Matrix.mul_apply, Finset.sum_eq_single (a - x)]
    · rw [weylHeisenberg_apply, ite_eq_left_iff.mpr fun h ↦ absurd (by ring) h,
        Matrix.conjTranspose_apply, fourierMatrix_apply, fourierMatrix_apply, star_mul',
        star_inv_sqrt, WeylHeisenberg.rootOfUnity_star]
      calc (((Real.sqrt d : ℝ)⁻¹ : ℂ) * WeylHeisenberg.rootOfUnity (-(-a * i))) *
            (WeylHeisenberg.rootOfUnity (y * (a - x)) *
              (((Real.sqrt d : ℝ)⁻¹ : ℂ) * WeylHeisenberg.rootOfUnity (-(a - x) * j)))
          = (((Real.sqrt d : ℝ)⁻¹ : ℂ) * ((Real.sqrt d : ℝ)⁻¹ : ℂ)) *
              (WeylHeisenberg.rootOfUnity (-(-a * i)) * WeylHeisenberg.rootOfUnity (y * (a - x)) *
                WeylHeisenberg.rootOfUnity (-(a - x) * j)) := by ring
        _ = (d : ℂ)⁻¹ * WeylHeisenberg.rootOfUnity (-(-a * i) + y * (a - x) + -(a - x) * j) := by
            rw [inv_sqrt_mul_inv_sqrt, ← WeylHeisenberg.rootOfUnity_add,
              ← WeylHeisenberg.rootOfUnity_add]
        _ = (d : ℂ)⁻¹ * WeylHeisenberg.rootOfUnity (a * (i + y - j) - x * (y - j)) := by
            congr 2; ring
    · intro b _ hb
      rw [weylHeisenberg_apply,
        ite_eq_right_iff.mpr fun h ↦ absurd (by linear_combination -h) hb, zero_mul]
    · intro h; exact (h (Finset.mem_univ _)).elim
  simp_rw [hcol]
  have hpull : ∑ a : ZMod d,
      (d : ℂ)⁻¹ * WeylHeisenberg.rootOfUnity (a * (i + y - j) - x * (y - j)) =
        (d : ℂ)⁻¹ * WeylHeisenberg.rootOfUnity (-(x * (y - j))) *
          ∑ a : ZMod d, WeylHeisenberg.rootOfUnity (a * (i + y - j)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [mul_assoc, ← WeylHeisenberg.rootOfUnity_add]; congr 2; ring
  rw [hpull, sum_rootOfUnity_mul]
  by_cases hij : i = j + -y
  · have hzero : i + y - j = 0 := by linear_combination hij
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hij h, ite_eq_left_iff.mpr fun h ↦ absurd hzero h]
    calc WeylHeisenberg.rootOfUnity (x * j)
        = (d : ℂ)⁻¹ * (d : ℂ) *
            (WeylHeisenberg.rootOfUnity (x * y) *
              WeylHeisenberg.rootOfUnity (-(x * (y - j)))) := by
          rw [inv_mul_cancel₀ (card_zmod_ne_zero d), one_mul, ← WeylHeisenberg.rootOfUnity_add]
          congr 1; ring
      _ = WeylHeisenberg.rootOfUnity (x * y) *
            ((d : ℂ)⁻¹ * WeylHeisenberg.rootOfUnity (-(x * (y - j))) * (d : ℂ)) := by ring
  · have hnz : i + y - j ≠ 0 := fun h ↦ hij (by linear_combination h)
    simp [hij, hnz]

/-- Fourier expansion of `W(0, y)` in the standard basis:
`W(0, y) = ∑ z, ω^(y * z) • stdProj d z`. -/
theorem weylHeisenberg_zero_left_eq_sum_stdProj {d : ℕ} [NeZero d] (y : ZMod d) :
    weylHeisenberg (0 : ZMod d) y =
      ∑ z : ZMod d, WeylHeisenberg.rootOfUnity (y * z) • stdProj d z := by
  ext i j
  rw [weylHeisenberg_apply, add_zero, Matrix.sum_apply]
  simp only [Matrix.smul_apply, stdProj_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, Finset.sum_eq_single i]
    · simp
    · intro z _ hz; simp [hz]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hij]
    exact (Finset.sum_eq_zero fun z _ ↦ by
      have hnot : ¬(z = i ∧ z = j) := fun ⟨h1, h2⟩ ↦ hij (h1.symm.trans h2)
      simp [hnot]).symm

/-- Inverse Fourier expansion of `stdProj d z`:
`stdProj d z = (d : ℂ)⁻¹ • ∑ y, ω^(-y * z) • W(0, y)`. -/
theorem stdProj_eq_sum_weylHeisenberg_zero_left {d : ℕ} [NeZero d] (z : ZMod d) :
    stdProj d z =
      (d : ℂ)⁻¹ • ∑ y : ZMod d, WeylHeisenberg.rootOfUnity (-y * z) •
        weylHeisenberg (0 : ZMod d) y := by
  ext i j
  rw [stdProj_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  simp only [Matrix.smul_apply, weylHeisenberg_apply, add_zero, smul_eq_mul]
  by_cases hij : i = j
  · rcases hij with rfl
    have hterm : ∀ y : ZMod d,
        WeylHeisenberg.rootOfUnity (-y * z) *
          (if i = i then WeylHeisenberg.rootOfUnity (y * i) else 0) =
          WeylHeisenberg.rootOfUnity (y * (i - z)) := fun y ↦ by
      rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, ← WeylHeisenberg.rootOfUnity_add]
      congr 1; ring
    rw [Finset.sum_congr rfl fun y _ ↦ hterm y, sum_rootOfUnity_mul]
    by_cases hiz : z = i
    · subst hiz; simp [inv_mul_cancel₀ (card_zmod_ne_zero d)]
    · have hne : i - z ≠ 0 := sub_ne_zero.mpr (Ne.symm hiz)
      simp [hiz, hne]
  · have hnot : ¬(z = i ∧ z = j) := fun ⟨h1, h2⟩ ↦ hij (h1.symm.trans h2)
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
    simp only [hij, ↓reduceIte, mul_zero, Finset.sum_const_zero]

/-- Fourier expansion of `W(x, 0)` in the Fourier-conjugate basis:
`W(x, 0) = ∑ z, ω^(-x * z) • fourierProj d z`. -/
theorem weylHeisenberg_zero_right_eq_sum_fourierProj {d : ℕ} [NeZero d] (x : ZMod d) :
    weylHeisenberg x (0 : ZMod d) =
      ∑ z : ZMod d, WeylHeisenberg.rootOfUnity (-x * z) • fourierProj d z := by
  ext i j
  rw [weylHeisenberg_apply, zero_mul, WeylHeisenberg.rootOfUnity_zero, Matrix.sum_apply]
  have hterm : ∀ z : ZMod d,
      (WeylHeisenberg.rootOfUnity (-x * z) • fourierProj d z) i j =
        (d : ℂ)⁻¹ * WeylHeisenberg.rootOfUnity (z * (i - j - x)) := fun z ↦ by
    rw [Matrix.smul_apply, fourierProj_apply, smul_eq_mul, mul_left_comm,
      ← WeylHeisenberg.rootOfUnity_add]
    congr 2; ring
  simp_rw [hterm, ← Finset.mul_sum, sum_rootOfUnity_mul]
  by_cases hix : i = j + x
  · have hz : i - j - x = 0 := by linear_combination hix
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hix h, ite_eq_left_iff.mpr fun h ↦ absurd hz h,
      inv_mul_cancel₀ (card_zmod_ne_zero d)]
  · have hnz : i - j - x ≠ 0 := fun h ↦ hix (by linear_combination h)
    simp [hix, hnz]

/-- Inverse Fourier expansion of `fourierProj d z`:
`fourierProj d z = (d : ℂ)⁻¹ • ∑ x, ω^(x * z) • W(x, 0)`. -/
theorem fourierProj_eq_sum_weylHeisenberg_zero_right {d : ℕ} [NeZero d] (z : ZMod d) :
    fourierProj d z =
      (d : ℂ)⁻¹ • ∑ x : ZMod d, WeylHeisenberg.rootOfUnity (x * z) •
        weylHeisenberg x (0 : ZMod d) := by
  ext i j
  rw [fourierProj_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  simp only [Matrix.smul_apply, weylHeisenberg_apply, zero_mul, WeylHeisenberg.rootOfUnity_zero,
    smul_eq_mul]
  rw [Finset.sum_eq_single (i - j)]
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd (by ring) h, mul_one, mul_comm (i - j) z]
  · intro x _ hx
    rw [ite_eq_right_iff.mpr fun h ↦ absurd (eq_sub_of_add_eq' h.symm) hx, mul_zero]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Full-group Weyl–Heisenberg twirl identity:
`∑ xz, W(xz)ᴴ * ρ * W(xz) = d • (Tr(ρ) • 1)`. -/
theorem sum_weylHeisenberg_conj_eq_card_smul {d : ℕ} [NeZero d]
    (ρ : Matrix (ZMod d) (ZMod d) ℂ) :
    ∑ xz : ZMod d × ZMod d, (weylHeisenberg xz.1 xz.2)ᴴ * ρ * weylHeisenberg xz.1 xz.2 =
      (d : ℂ) • (ρ.trace • (1 : Matrix (ZMod d) (ZMod d) ℂ)) := by
  ext i j
  rw [Matrix.sum_apply, Fintype.sum_prod_type]
  simp_rw [conjTranspose_weylHeisenberg_conj_entry, ← Finset.sum_mul, sum_rootOfUnity_mul]
  by_cases hij : i = j
  · subst hij
    have htr : ∑ x : ZMod d, ρ (i + x) (i + x) = ρ.trace :=
      Fintype.sum_equiv (Equiv.addLeft i) _ _ fun _ ↦ rfl
    rw [sub_self, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, ← Finset.mul_sum, htr]
    simp only [Matrix.smul_apply, Matrix.one_apply, ↓reduceIte, smul_eq_mul, mul_one]
  · have hnz : j - i ≠ 0 := sub_ne_zero.mpr (Ne.symm hij)
    simp [hnz, hij]

/-- A Weyl-covariant channel `ρ ↦ ∑ xz, p(xz) • (W(xz)ᴴ * ρ * W(xz))` parameterized by real
weights `p : ZMod d × ZMod d → ℝ`. -/
def weylCovariantChannel (d : ℕ) [NeZero d] (p : ZMod d × ZMod d → ℝ) :
    Matrix (ZMod d) (ZMod d) ℂ →ₗ[ℂ] Matrix (ZMod d) (ZMod d) ℂ where
  toFun ρ := ∑ xz : ZMod d × ZMod d,
    (p xz : ℂ) • ((weylHeisenberg xz.1 xz.2)ᴴ * ρ * weylHeisenberg xz.1 xz.2)
  map_add' _ _ := by
    simp only [Matrix.mul_add, Matrix.add_mul, smul_add, Finset.sum_add_distrib]
  map_smul' c _ := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply, smul_comm c, Finset.smul_sum]

/-- Definitional expansion of `Matrix.weylCovariantChannel`. -/
theorem weylCovariantChannel_def (d : ℕ) [NeZero d] (p : ZMod d × ZMod d → ℝ) :
    ⇑(weylCovariantChannel d p) = fun ρ ↦
      ∑ xz : ZMod d × ZMod d,
        (p xz : ℂ) • ((weylHeisenberg xz.1 xz.2)ᴴ * ρ * weylHeisenberg xz.1 xz.2) := by rfl

/-- Evaluation of `Matrix.weylCovariantChannel d p` on `ρ`. -/
@[simp, grind =]
theorem weylCovariantChannel_apply (d : ℕ) [NeZero d] (p : ZMod d × ZMod d → ℝ)
    (ρ : Matrix (ZMod d) (ZMod d) ℂ) :
    weylCovariantChannel d p ρ =
      ∑ xz : ZMod d × ZMod d,
        (p xz : ℂ) • ((weylHeisenberg xz.1 xz.2)ᴴ * ρ * weylHeisenberg xz.1 xz.2) := by rfl

private lemma weylCovariantChannel_on_weylHeisenberg {d : ℕ} [NeZero d]
    (p : ZMod d × ZMod d → ℝ) (a b : ZMod d) :
    ((weylHeisenberg a b)ᴴ * weylCovariantChannel d p (weylHeisenberg a b)).trace =
      (d : ℂ) * ∑ uv : ZMod d × ZMod d,
        (p uv : ℂ) * WeylHeisenberg.rootOfUnity (uv.1 * b - a * uv.2) := by
  rw [weylCovariantChannel_apply, Matrix.mul_sum, trace_sum]
  have hterm : ∀ uv : ZMod d × ZMod d,
      ((weylHeisenberg a b)ᴴ *
        ((p uv : ℂ) • ((weylHeisenberg uv.1 uv.2)ᴴ * weylHeisenberg a b *
          weylHeisenberg uv.1 uv.2))).trace =
        (d : ℂ) * ((p uv : ℂ) * WeylHeisenberg.rootOfUnity (uv.1 * b - a * uv.2)) := by
    intro ⟨u, v⟩
    have hconj : (weylHeisenberg u v)ᴴ * weylHeisenberg a b * weylHeisenberg u v =
        WeylHeisenberg.rootOfUnity (u * b - a * v) • weylHeisenberg a b := by
      rw [Matrix.mul_assoc, weylHeisenberg_mul_comm a b u v, Matrix.mul_smul,
        ← Matrix.mul_assoc, weylHeisenberg_conjTranspose_mul_self, Matrix.one_mul]
    rw [hconj, smul_smul, Matrix.mul_smul, trace_smul, trace_conjTranspose_weylHeisenberg_mul,
      ite_eq_left_iff.mpr fun h ↦ absurd ⟨rfl, rfl⟩ h, smul_eq_mul]
    ring
  simp_rw [hterm, ← Finset.mul_sum]

/-- Injectivity of `weylCovariantChannel d`: a Weyl-covariant map uniquely determines its real
noise-weight function `p : ZMod d × ZMod d → ℝ`. -/
theorem weylCovariantChannel_injective (d : ℕ) [NeZero d] :
    Function.Injective (weylCovariantChannel d) := by
  intro p₁ p₂ h
  have hinv : ∀ p : ZMod d × ZMod d → ℝ, ∀ u₀ v₀ : ZMod d,
      ∑ ab : ZMod d × ZMod d,
        WeylHeisenberg.rootOfUnity (-(u₀ * ab.2 - ab.1 * v₀)) *
          ((weylHeisenberg ab.1 ab.2)ᴴ *
            weylCovariantChannel d p (weylHeisenberg ab.1 ab.2)).trace =
        (d : ℂ) ^ 3 * (p (u₀, v₀) : ℂ) := by
    intro p u₀ v₀
    simp_rw [weylCovariantChannel_on_weylHeisenberg, ← mul_assoc _ (d : ℂ), mul_comm _ (d : ℂ),
      mul_assoc (d : ℂ)]
    rw [← Finset.mul_sum]
    have hpush :
        ∑ ab : ZMod d × ZMod d,
          WeylHeisenberg.rootOfUnity (-(u₀ * ab.2 - ab.1 * v₀)) *
            ∑ uv : ZMod d × ZMod d,
              (p uv : ℂ) * WeylHeisenberg.rootOfUnity (uv.1 * ab.2 - ab.1 * uv.2) =
          ∑ uv : ZMod d × ZMod d, ∑ ab : ZMod d × ZMod d,
            WeylHeisenberg.rootOfUnity (-(u₀ * ab.2 - ab.1 * v₀)) *
              ((p uv : ℂ) * WeylHeisenberg.rootOfUnity (uv.1 * ab.2 - ab.1 * uv.2)) := by
      simp_rw [Finset.mul_sum]
      exact Finset.sum_comm
    rw [hpush]
    have hinner : ∀ uv : ZMod d × ZMod d,
        ∑ ab : ZMod d × ZMod d,
          WeylHeisenberg.rootOfUnity (-(u₀ * ab.2 - ab.1 * v₀)) *
            ((p uv : ℂ) * WeylHeisenberg.rootOfUnity (uv.1 * ab.2 - ab.1 * uv.2)) =
          if uv = (u₀, v₀) then (d : ℂ) ^ 2 * (p (u₀, v₀) : ℂ) else 0 := by
      intro ⟨u, v⟩
      have hfac : ∀ ab : ZMod d × ZMod d,
          WeylHeisenberg.rootOfUnity (-(u₀ * ab.2 - ab.1 * v₀)) *
            ((p (u, v) : ℂ) * WeylHeisenberg.rootOfUnity (u * ab.2 - ab.1 * v)) =
            (p (u, v) : ℂ) * (WeylHeisenberg.rootOfUnity (ab.1 * (v₀ - v)) *
              WeylHeisenberg.rootOfUnity (ab.2 * (u - u₀))) := fun ⟨a, b⟩ ↦ by
        rw [mul_left_comm, ← WeylHeisenberg.rootOfUnity_add, ← WeylHeisenberg.rootOfUnity_add]
        congr 2; ring
      simp_rw [hfac, ← Finset.mul_sum, Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul, sum_rootOfUnity_mul]
      by_cases huv : (u, v) = (u₀, v₀)
      · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp huv
        simp only [sub_self, ↓reduceIte]; ring
      · rw [ite_eq_right_iff.mpr fun hm ↦ absurd hm huv]
        have hne : v₀ - v ≠ 0 ∨ u - u₀ ≠ 0 := by
          by_contra hcon; push Not at hcon
          exact huv (Prod.ext (sub_eq_zero.mp hcon.2) (sub_eq_zero.mp hcon.1).symm)
        rcases hne with hv | hu
        · simp [hv]
        · simp [hu]
    simp_rw [hinner]
    rw [Finset.sum_ite_eq', ite_eq_left_iff.mpr fun hm ↦ absurd (Finset.mem_univ _) hm]
    ring
  funext ⟨u₀, v₀⟩
  have heq : (d : ℂ) ^ 3 * (p₁ (u₀, v₀) : ℂ) = (d : ℂ) ^ 3 * (p₂ (u₀, v₀) : ℂ) := by
    rw [← hinv p₁ u₀ v₀, ← hinv p₂ u₀ v₀, h]
  exact Complex.ofReal_injective (mul_left_cancel₀ (pow_ne_zero 3 (card_zmod_ne_zero d)) heq)

/-- The depolarizing map `depolarizingMap (ZMod d) t` coincides with the Weyl-covariant channel of
the isotropic distribution `xz ↦ (if xz = (0, 0) then t else 0) + (1 - t) / d ^ 2`. -/
theorem depolarizingMap_eq_weylCovariantChannel (d : ℕ) [NeZero d] (t : ℝ) :
    depolarizingMap (ZMod d) t =
      weylCovariantChannel d
        (fun xz ↦ (if xz = (0, 0) then t else 0) + (1 - t) / (d : ℝ) ^ 2) := by
  ext ρ i j
  rw [depolarizingMap_apply, weylCovariantChannel_apply, ZMod.card d]
  have hadd : ∀ xz : ZMod d × ZMod d,
      (((if xz = (0, 0) then t else 0) + (1 - t) / (d : ℝ) ^ 2 : ℝ) : ℂ) •
        ((weylHeisenberg xz.1 xz.2)ᴴ * ρ * weylHeisenberg xz.1 xz.2) =
        (if xz = (0, 0) then (t : ℂ) • ρ else 0) +
          (((1 - t) / (d : ℝ) ^ 2 : ℝ) : ℂ) •
            ((weylHeisenberg xz.1 xz.2)ᴴ * ρ * weylHeisenberg xz.1 xz.2) := by
    intro xz
    push_cast; rw [add_smul]; congr 1
    by_cases h0 : xz = (0, 0)
    · subst h0; simp
    · simp [h0]
  have hsplit :
      (∑ xz : ZMod d × ZMod d,
        (((if xz = (0, 0) then t else 0) + (1 - t) / (d : ℝ) ^ 2 : ℝ) : ℂ) •
          ((weylHeisenberg xz.1 xz.2)ᴴ * ρ * weylHeisenberg xz.1 xz.2)) =
        (t : ℂ) • ρ +
          (((1 - t) / (d : ℝ) : ℝ) : ℂ) • (ρ.trace • (1 : Matrix (ZMod d) (ZMod d) ℂ)) := by
    simp_rw [hadd, Finset.sum_add_distrib]
    rw [Finset.sum_ite_eq', ite_eq_left_iff.mpr fun hm ↦ absurd (Finset.mem_univ _) hm,
      ← Finset.smul_sum, sum_weylHeisenberg_conj_eq_card_smul, smul_smul]
    have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
    have hcoeff : (((1 - t) / (d : ℝ) ^ 2 : ℝ) : ℂ) * (d : ℂ) =
        (((1 - t) / (d : ℝ) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul]; congr 1; field_simp [hd]
    rw [hcoeff]
  rw [hsplit]

end WeylIdentities

/-! ### 3. Weyl-Covariant Instruments, Symmetrization, and Classification -/

section WeylCovariantInstrument

/-- A family of linear maps
`J : ZMod d → (Matrix (ZMod d) (ZMod d) ℂ →ₗ[ℂ] Matrix (ZMod d) (ZMod d) ℂ)`
is **Weyl–Heisenberg covariant** (`W`-covariant) if
`W(x, y) * J z ρ * W(x, y)ᴴ = J (x + z) (W(x, y) * ρ * W(x, y)ᴴ)` for all `x, y, z, ρ`. -/
def IsWeylCovariantInstrument (d : ℕ) [NeZero d]
    (J : ZMod d → (Matrix (ZMod d) (ZMod d) ℂ →ₗ[ℂ] Matrix (ZMod d) (ZMod d) ℂ)) : Prop :=
  ∀ x y z ρ,
    weylHeisenberg x y * J z ρ * (weylHeisenberg x y)ᴴ =
      J (x + z) (weylHeisenberg x y * ρ * (weylHeisenberg x y)ᴴ)

/-- Definitional expansion of `Matrix.IsWeylCovariantInstrument`. -/
theorem isWeylCovariantInstrument_def (d : ℕ) [NeZero d]
    (J : ZMod d → (Matrix (ZMod d) (ZMod d) ℂ →ₗ[ℂ] Matrix (ZMod d) (ZMod d) ℂ)) :
    IsWeylCovariantInstrument d J = ∀ x y z ρ,
      weylHeisenberg x y * J z ρ * (weylHeisenberg x y)ᴴ =
        J (x + z) (weylHeisenberg x y * ρ * (weylHeisenberg x y)ᴴ) := by rfl

/-- Characterization of `Matrix.IsWeylCovariantInstrument`. -/
theorem isWeylCovariantInstrument_iff (d : ℕ) [NeZero d]
    (J : ZMod d → (Matrix (ZMod d) (ZMod d) ℂ →ₗ[ℂ] Matrix (ZMod d) (ZMod d) ℂ)) :
    IsWeylCovariantInstrument d J ↔ ∀ x y z ρ,
      weylHeisenberg x y * J z ρ * (weylHeisenberg x y)ᴴ =
        J (x + z) (weylHeisenberg x y * ρ * (weylHeisenberg x y)ᴴ) := by rfl

/-- Weyl–Heisenberg twirl-symmetrization of a linear-map family `J` on `ZMod d`:
`z ↦ ρ ↦ d^(-2) • ∑ (x, y), W(x, y) * J (z - x) (W(x, y)ᴴ * ρ * W(x, y)) * W(x, y)ᴴ`. -/
def weylSymmetrizeInstrument (d : ℕ) [NeZero d]
    (J : ZMod d → (Matrix (ZMod d) (ZMod d) ℂ →ₗ[ℂ] Matrix (ZMod d) (ZMod d) ℂ))
    (z : ZMod d) : Matrix (ZMod d) (ZMod d) ℂ →ₗ[ℂ] Matrix (ZMod d) (ZMod d) ℂ where
  toFun ρ := (((d : ℝ) ^ 2)⁻¹ : ℂ) •
    ∑ xy : ZMod d × ZMod d,
      weylHeisenberg xy.1 xy.2 *
        J (z - xy.1) ((weylHeisenberg xy.1 xy.2)ᴴ * ρ * weylHeisenberg xy.1 xy.2) *
        (weylHeisenberg xy.1 xy.2)ᴴ
  map_add' _ _ := by
    simp only [Matrix.mul_add, Matrix.add_mul, map_add, Finset.sum_add_distrib, smul_add]
  map_smul' c _ := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, map_smul, RingHom.id_apply, Finset.smul_sum,
      smul_comm (((d : ℝ) ^ 2)⁻¹ : ℂ) c]

/-- Definitional expansion of `Matrix.weylSymmetrizeInstrument`. -/
theorem weylSymmetrizeInstrument_def (d : ℕ) [NeZero d]
    (J : ZMod d → (Matrix (ZMod d) (ZMod d) ℂ →ₗ[ℂ] Matrix (ZMod d) (ZMod d) ℂ))
    (z : ZMod d) :
    ⇑(weylSymmetrizeInstrument d J z) = fun ρ ↦ (((d : ℝ) ^ 2)⁻¹ : ℂ) •
      ∑ xy : ZMod d × ZMod d,
        weylHeisenberg xy.1 xy.2 *
          J (z - xy.1) ((weylHeisenberg xy.1 xy.2)ᴴ * ρ * weylHeisenberg xy.1 xy.2) *
          (weylHeisenberg xy.1 xy.2)ᴴ := by rfl

/-- Evaluation of `Matrix.weylSymmetrizeInstrument d J z` on `ρ`. -/
@[simp, grind =]
theorem weylSymmetrizeInstrument_apply (d : ℕ) [NeZero d]
    (J : ZMod d → (Matrix (ZMod d) (ZMod d) ℂ →ₗ[ℂ] Matrix (ZMod d) (ZMod d) ℂ))
    (z : ZMod d) (ρ : Matrix (ZMod d) (ZMod d) ℂ) :
    weylSymmetrizeInstrument d J z ρ = (((d : ℝ) ^ 2)⁻¹ : ℂ) •
      ∑ xy : ZMod d × ZMod d,
        weylHeisenberg xy.1 xy.2 *
          J (z - xy.1) ((weylHeisenberg xy.1 xy.2)ᴴ * ρ * weylHeisenberg xy.1 xy.2) *
          (weylHeisenberg xy.1 xy.2)ᴴ := by rfl

private lemma weylSymmetrizeInstrument_eq_real_smul_sum (d : ℕ) [NeZero d]
    (J : ZMod d → (Matrix (ZMod d) (ZMod d) ℂ →ₗ[ℂ] Matrix (ZMod d) (ZMod d) ℂ))
    (z : ZMod d) :
    weylSymmetrizeInstrument d J z =
      (((d : ℝ) ^ 2)⁻¹ : ℝ) •
        ∑ xy : ZMod d × ZMod d,
          (unitaryChannel (weylHeisenberg xy.1 xy.2) ∘ₗ
            (J (z - xy.1) ∘ₗ unitaryChannel (weylHeisenberg xy.1 xy.2)ᴴ)) := by
  ext ρ i j
  simp only [weylSymmetrizeInstrument_apply, LinearMap.smul_apply, LinearMap.sum_apply,
    LinearMap.comp_apply, unitaryChannel_apply, conjTranspose_conjTranspose, Matrix.smul_apply,
    Complex.real_smul, smul_eq_mul]
  push_cast; rfl

/-- Weyl twirl-symmetrization preserves the quantum instrument property. -/
theorem isQuantumInstrument_weylSymmetrizeInstrument {d : ℕ} [NeZero d]
    {J : ZMod d → (Matrix (ZMod d) (ZMod d) ℂ →ₗ[ℂ] Matrix (ZMod d) (ZMod d) ℂ)}
    (hJ : IsQuantumInstrument J) :
    IsQuantumInstrument (weylSymmetrizeInstrument d J) := by
  rw [isQuantumInstrument_iff]
  refine ⟨fun z ↦ ?_, ?_⟩
  · rw [weylSymmetrizeInstrument_eq_real_smul_sum]
    refine IsCompletelyPositiveMap.smul (by positivity) (IsCompletelyPositiveMap.sum fun xy _ ↦ ?_)
    exact (IsCompletelyPositiveMap.unitaryChannel _).comp
      ((hJ.isCompletelyPositiveMap _).comp (IsCompletelyPositiveMap.unitaryChannel _))
  · rw [isTracePreservingMap_iff]
    intro ρ
    simp only [LinearMap.sum_apply, weylSymmetrizeInstrument_apply, trace_smul, trace_sum,
      smul_eq_mul, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    have hxy : ∀ xy : ZMod d × ZMod d,
        (∑ z : ZMod d, (weylHeisenberg xy.1 xy.2 *
          J (z - xy.1) ((weylHeisenberg xy.1 xy.2)ᴴ * ρ * weylHeisenberg xy.1 xy.2) *
          (weylHeisenberg xy.1 xy.2)ᴴ).trace) = ρ.trace := by
      intro ⟨x, y⟩
      have hterm : ∀ z : ZMod d,
          (weylHeisenberg x y *
            J (z - x) ((weylHeisenberg x y)ᴴ * ρ * weylHeisenberg x y) *
            (weylHeisenberg x y)ᴴ).trace =
            (J (z - x) ((weylHeisenberg x y)ᴴ * ρ * weylHeisenberg x y)).trace := fun z ↦ by
        rw [trace_mul_cycle, weylHeisenberg_conjTranspose_mul_self, Matrix.one_mul]
      simp_rw [hterm, ← trace_sum, ← LinearMap.sum_apply]
      have hshift : (∑ z : ZMod d, J (z - x)) = ∑ z : ZMod d, J z :=
        Fintype.sum_equiv (Equiv.subRight x) _ _ fun _ ↦ rfl
      rw [hshift, hJ.sum_isTracePreserving.trace_eq _, trace_mul_cycle,
        weylHeisenberg_mul_conjTranspose_self, Matrix.one_mul]
    simp_rw [hxy, Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card d, nsmul_eq_mul]
    have hcoeff : (((d : ℝ) ^ 2)⁻¹ : ℂ) * ((d * d : ℕ) : ℂ) = 1 := by
      have hd : (d : ℂ) ≠ 0 := card_zmod_ne_zero d
      push_cast; field_simp [hd]
    rw [← mul_assoc, hcoeff, one_mul]

/-- The Weyl twirl-symmetrization `weylSymmetrizeInstrument d J` is always Weyl–Heisenberg
covariant. -/
theorem isWeylCovariantInstrument_weylSymmetrizeInstrument (d : ℕ) [NeZero d]
    (J : ZMod d → (Matrix (ZMod d) (ZMod d) ℂ →ₗ[ℂ] Matrix (ZMod d) (ZMod d) ℂ)) :
    IsWeylCovariantInstrument d (weylSymmetrizeInstrument d J) := by
  rw [isWeylCovariantInstrument_iff]
  intro a b z ρ
  simp only [weylSymmetrizeInstrument_apply, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum,
    Matrix.sum_mul]
  congr 1
  have hterm : ∀ xy : ZMod d × ZMod d,
      weylHeisenberg a b *
          (weylHeisenberg xy.1 xy.2 *
            J (z - xy.1) ((weylHeisenberg xy.1 xy.2)ᴴ * ρ * weylHeisenberg xy.1 xy.2) *
            (weylHeisenberg xy.1 xy.2)ᴴ) *
          (weylHeisenberg a b)ᴴ =
        weylHeisenberg (a + xy.1) (b + xy.2) *
          J ((a + z) - (a + xy.1))
            ((weylHeisenberg (a + xy.1) (b + xy.2))ᴴ *
              (weylHeisenberg a b * ρ * (weylHeisenberg a b)ᴴ) *
              weylHeisenberg (a + xy.1) (b + xy.2)) *
          (weylHeisenberg (a + xy.1) (b + xy.2))ᴴ := by
    intro ⟨x, y⟩
    have hprod : weylHeisenberg a b * weylHeisenberg x y =
        WeylHeisenberg.rootOfUnity (x * b) • weylHeisenberg (a + x) (b + y) :=
      weylHeisenberg_mul a b x y
    have hprod_adj : (weylHeisenberg x y)ᴴ * (weylHeisenberg a b)ᴴ =
        star (WeylHeisenberg.rootOfUnity (x * b)) • (weylHeisenberg (a + x) (b + y))ᴴ := by
      rw [← conjTranspose_mul, hprod, conjTranspose_smul]
    have hphase :
        star (WeylHeisenberg.rootOfUnity (x * b)) * WeylHeisenberg.rootOfUnity (x * b) = 1 := by
      rw [WeylHeisenberg.rootOfUnity_star, ← WeylHeisenberg.rootOfUnity_add, neg_add_cancel,
        WeylHeisenberg.rootOfUnity_zero]
    have hinner : (weylHeisenberg x y)ᴴ * ρ * weylHeisenberg x y =
        (weylHeisenberg (a + x) (b + y))ᴴ *
          (weylHeisenberg a b * ρ * (weylHeisenberg a b)ᴴ) *
          weylHeisenberg (a + x) (b + y) := by
      have hmid : ρ = (weylHeisenberg a b)ᴴ * (weylHeisenberg a b * ρ * (weylHeisenberg a b)ᴴ) *
          weylHeisenberg a b := by
        simp only [← Matrix.mul_assoc, weylHeisenberg_conjTranspose_mul_self, Matrix.one_mul]
        simp only [Matrix.mul_assoc, weylHeisenberg_conjTranspose_mul_self, Matrix.mul_one]
      calc (weylHeisenberg x y)ᴴ * ρ * weylHeisenberg x y
          = ((weylHeisenberg x y)ᴴ * (weylHeisenberg a b)ᴴ) *
              (weylHeisenberg a b * ρ * (weylHeisenberg a b)ᴴ) *
              (weylHeisenberg a b * weylHeisenberg x y) := by
            conv_lhs => rw [hmid]
            simp only [Matrix.mul_assoc]
        _ = (star (WeylHeisenberg.rootOfUnity (x * b)) * WeylHeisenberg.rootOfUnity (x * b)) •
              ((weylHeisenberg (a + x) (b + y))ᴴ *
                (weylHeisenberg a b * ρ * (weylHeisenberg a b)ᴴ) *
                weylHeisenberg (a + x) (b + y)) := by
            rw [hprod_adj, hprod, smul_mul_assoc, Matrix.mul_smul, smul_mul_assoc, smul_smul,
              mul_comm (WeylHeisenberg.rootOfUnity (x * b))]
        _ = _ := by rw [hphase, one_smul]
    rw [hinner, show z - x = (a + z) - (a + x) by ring]
    let M := J ((a + z) - (a + x))
      ((weylHeisenberg (a + x) (b + y))ᴴ * (weylHeisenberg a b * ρ * (weylHeisenberg a b)ᴴ) *
        weylHeisenberg (a + x) (b + y))
    calc weylHeisenberg a b * (weylHeisenberg x y * M * (weylHeisenberg x y)ᴴ) *
          (weylHeisenberg a b)ᴴ
        = (weylHeisenberg a b * weylHeisenberg x y) * M *
            ((weylHeisenberg x y)ᴴ * (weylHeisenberg a b)ᴴ) := by simp only [Matrix.mul_assoc]
      _ = (star (WeylHeisenberg.rootOfUnity (x * b)) * WeylHeisenberg.rootOfUnity (x * b)) •
            (weylHeisenberg (a + x) (b + y) * M * (weylHeisenberg (a + x) (b + y))ᴴ) := by
          rw [hprod, hprod_adj, smul_mul_assoc, smul_mul_assoc, Matrix.mul_smul, smul_smul,
            mul_comm (WeylHeisenberg.rootOfUnity (x * b))]
      _ = weylHeisenberg (a + x) (b + y) * M * (weylHeisenberg (a + x) (b + y))ᴴ := by
          rw [hphase, one_smul]
  simp_rw [hterm]
  exact Fintype.sum_equiv (Equiv.prodCongr (Equiv.addLeft a) (Equiv.addLeft b)) _
    (fun xy : ZMod d × ZMod d ↦
      weylHeisenberg xy.1 xy.2 *
        J ((a + z) - xy.1)
          ((weylHeisenberg xy.1 xy.2)ᴴ *
            (weylHeisenberg a b * ρ * (weylHeisenberg a b)ᴴ) *
            weylHeisenberg xy.1 xy.2) *
        (weylHeisenberg xy.1 xy.2)ᴴ)
    fun _ ↦ rfl

/-- **Weyl symmetrization trick**: if `J` is a joint instrument for a Weyl-covariant POVM `M` and
a Weyl-covariant channel `Φ`, then `weylSymmetrizeInstrument d J` is a Weyl–Heisenberg covariant
joint quantum instrument for `M` and `Φ`. -/
theorem isJointInstrument_weylSymmetrizeInstrument {d : ℕ} [NeZero d]
    {J : ZMod d → (Matrix (ZMod d) (ZMod d) ℂ →ₗ[ℂ] Matrix (ZMod d) (ZMod d) ℂ)}
    {M : ZMod d → Matrix (ZMod d) (ZMod d) ℂ}
    {Φ : Matrix (ZMod d) (ZMod d) ℂ →ₗ[ℂ] Matrix (ZMod d) (ZMod d) ℂ}
    (hJ : IsQuantumInstrument J)
    (hJM : ∀ z, adjointMap (J z) 1 = M z)
    (hJΦ : ∑ z, J z = Φ)
    (hM : ∀ x y z, weylHeisenberg x y * M z * (weylHeisenberg x y)ᴴ = M (x + z))
    (hΦ : ∀ x y ρ,
      weylHeisenberg x y * Φ ρ * (weylHeisenberg x y)ᴴ =
        Φ (weylHeisenberg x y * ρ * (weylHeisenberg x y)ᴴ)) :
    IsQuantumInstrument (weylSymmetrizeInstrument d J) ∧
      IsWeylCovariantInstrument d (weylSymmetrizeInstrument d J) ∧
      (∀ z, adjointMap (weylSymmetrizeInstrument d J z) 1 = M z) ∧
      ∑ z, weylSymmetrizeInstrument d J z = Φ := by
  have hd_inv_real : (((d : ℝ) ^ 2)⁻¹ : ℝ) * ((d * d : ℕ) : ℝ) = 1 := by
    have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
    push_cast; field_simp [hd]
  have hd_inv : (((d : ℝ) ^ 2)⁻¹ : ℂ) * ((d * d : ℕ) : ℂ) = 1 := by
    have hd : (d : ℂ) ≠ 0 := card_zmod_ne_zero d
    push_cast; field_simp [hd]
  refine ⟨isQuantumInstrument_weylSymmetrizeInstrument hJ,
    isWeylCovariantInstrument_weylSymmetrizeInstrument d J, fun z ↦ ?_, ?_⟩
  · rw [weylSymmetrizeInstrument_eq_real_smul_sum, adjointMap_smul, adjointMap_sum,
      LinearMap.smul_apply, LinearMap.sum_apply]
    have hterm : ∀ xy : ZMod d × ZMod d,
        adjointMap (unitaryChannel (weylHeisenberg xy.1 xy.2) ∘ₗ
          (J (z - xy.1) ∘ₗ unitaryChannel (weylHeisenberg xy.1 xy.2)ᴴ)) 1 = M z := by
      intro ⟨x, y⟩
      rw [adjointMap_comp, adjointMap_comp, adjointMap_unitaryChannel,
        adjointMap_unitaryChannel, LinearMap.comp_apply, LinearMap.comp_apply,
        unitaryChannel_apply, unitaryChannel_apply, conjTranspose_conjTranspose, Matrix.mul_one,
        weylHeisenberg_conjTranspose_mul_self, hJM (z - x), hM x y (z - x), add_sub_cancel]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card d,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, hd_inv_real, one_smul]
  · ext ρ i j
    simp only [LinearMap.sum_apply, weylSymmetrizeInstrument_apply]
    rw [← Finset.smul_sum, Finset.sum_comm]
    have hterm : ∀ xy : ZMod d × ZMod d,
        (∑ z : ZMod d, weylHeisenberg xy.1 xy.2 *
          J (z - xy.1) ((weylHeisenberg xy.1 xy.2)ᴴ * ρ * weylHeisenberg xy.1 xy.2) *
          (weylHeisenberg xy.1 xy.2)ᴴ) = Φ ρ := by
      intro ⟨x, y⟩
      rw [← Matrix.sum_mul, ← Matrix.mul_sum]
      have hsum_apply :
          (∑ z : ZMod d,
            J (z - x) ((weylHeisenberg x y)ᴴ * ρ * weylHeisenberg x y)) =
            (∑ z : ZMod d, J (z - x)) ((weylHeisenberg x y)ᴴ * ρ * weylHeisenberg x y) :=
        (LinearMap.sum_apply Finset.univ (fun z ↦ J (z - x)) _).symm
      rw [hsum_apply]
      have hshift : (∑ z : ZMod d, J (z - x)) = ∑ z : ZMod d, J z :=
        Fintype.sum_equiv (Equiv.subRight x) _ _ fun _ ↦ rfl
      rw [hshift, hJΦ, hΦ x y]
      simp only [← Matrix.mul_assoc, weylHeisenberg_mul_conjTranspose_self, Matrix.one_mul]
      simp only [Matrix.mul_assoc, weylHeisenberg_mul_conjTranspose_self, Matrix.mul_one]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card d,
      ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, hd_inv, one_smul]

/-- Controlled Weyl-shift unitary `L = ∑ u, stdProj d u ⊗ₖ W(u, 0)` on `ZMod d × ZMod d`. -/
def weylLOperator (d : ℕ) [NeZero d] :
    Matrix (ZMod d × ZMod d) (ZMod d × ZMod d) ℂ :=
  ∑ u : ZMod d, stdProj d u ⊗ₖ weylHeisenberg u 0

/-- Definitional expansion of `Matrix.weylLOperator`. -/
theorem weylLOperator_def (d : ℕ) [NeZero d] :
    weylLOperator d = ∑ u : ZMod d, stdProj d u ⊗ₖ weylHeisenberg u 0 := by rfl

/-- Entrywise evaluation of `Matrix.weylLOperator d`. -/
@[simp, grind =]
theorem weylLOperator_apply (d : ℕ) [NeZero d] (p q : ZMod d × ZMod d) :
    weylLOperator d p q = if p.1 = q.1 ∧ p.2 = q.2 + p.1 then 1 else 0 := by
  rw [weylLOperator_def, Matrix.sum_apply]
  simp only [kroneckerMap_apply, stdProj_apply, weylHeisenberg_apply, zero_mul,
    WeylHeisenberg.rootOfUnity_zero]
  by_cases h1 : p.1 = q.1
  · rw [Finset.sum_eq_single p.1]
    · by_cases h2 : p.2 = q.2 + p.1 <;> simp [h1, h2]
    · intro u _ hu; simp [hu]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · simp only [h1, false_and, ↓reduceIte]
    exact Finset.sum_eq_zero fun u _ ↦ by
      have hnot : ¬(u = p.1 ∧ u = q.1) := fun ⟨ha, hb⟩ ↦ h1 (ha.symm.trans hb)
      simp [hnot]

/-- Left unitarity `(weylLOperator d)ᴴ * weylLOperator d = 1`. -/
@[simp]
theorem weylLOperator_conjTranspose_mul_self (d : ℕ) [NeZero d] :
    (weylLOperator d)ᴴ * weylLOperator d = 1 := by
  ext ⟨a, b⟩ ⟨a', b'⟩
  rw [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type]
  have hterm : ∀ p₁ p₂ : ZMod d,
      (weylLOperator d)ᴴ (a, b) (p₁, p₂) * weylLOperator d (p₁, p₂) (a', b') =
        if p₁ = a ∧ p₂ = b + a ∧ a = a' ∧ b = b' then 1 else 0 := fun p₁ p₂ ↦ by
    rw [Matrix.conjTranspose_apply, weylLOperator_apply, weylLOperator_apply]
    by_cases h1 : p₁ = a ∧ p₂ = b + p₁
    · rcases h1 with ⟨rfl, rfl⟩
      by_cases h2 : p₁ = a' ∧ b + p₁ = b' + p₁
      · rcases h2 with ⟨rfl, hbb⟩
        have hb : b = b' := add_right_cancel hbb
        subst hb; simp
      · have h3 : ¬(p₁ = a' ∧ b = b') := fun ⟨ha, hb⟩ ↦ h2 ⟨ha, by rw [hb]⟩
        simp [h3]
    · have h3 : ¬(p₁ = a ∧ p₂ = b + a ∧ a = a' ∧ b = b') := by
        rintro ⟨rfl, hb, _, _⟩; exact h1 ⟨rfl, hb⟩
      simp [h1, h3]
  simp_rw [hterm]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single (b + a)]
    · by_cases ha : a = a' <;> by_cases hb : b = b' <;> simp [ha, hb]
    · intro p₂ _ hp₂; simp [hp₂]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro p₁ _ hp₁; exact Finset.sum_eq_zero fun p₂ _ ↦ by simp [hp₁]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- The controlled Weyl-shift operator `weylLOperator d` is unitary. -/
theorem weylLOperator_mem_unitaryGroup (d : ℕ) [NeZero d] :
    weylLOperator d ∈ Matrix.unitaryGroup (ZMod d × ZMod d) ℂ :=
  Matrix.mem_unitaryGroup_iff'.mpr <| by simp [star_eq_conjTranspose]

/-- Right unitarity `weylLOperator d * (weylLOperator d)ᴴ = 1`. -/
@[simp]
theorem weylLOperator_mul_conjTranspose_self (d : ℕ) [NeZero d] :
    weylLOperator d * (weylLOperator d)ᴴ = 1 := by
  simpa [star_eq_conjTranspose] using
    Matrix.mem_unitaryGroup_iff.mp (weylLOperator_mem_unitaryGroup d)

/-- Canonical `W`-covariant instrument associated to an operator-valued family
`S : ZMod d → Matrix (ZMod d) (ZMod d) ℂ`:
`z ↦ ρ ↦ ∑ x, W(x, 0)ᴴ * Tr₂((1 ⊗ₖ stdProj d z) * L * (ρ ⊗ₖ S x) * Lᴴ) * W(x, 0)`. -/
def weylCovariantInstrumentOfMeasure (d : ℕ) [NeZero d]
    (S : ZMod d → Matrix (ZMod d) (ZMod d) ℂ) (z : ZMod d) :
    Matrix (ZMod d) (ZMod d) ℂ →ₗ[ℂ] Matrix (ZMod d) (ZMod d) ℂ where
  toFun ρ := ∑ x : ZMod d,
    (weylHeisenberg x 0)ᴴ *
      partialTraceRight (((1 ⊗ₖ stdProj d z) * weylLOperator d * (ρ ⊗ₖ S x) *
        (weylLOperator d)ᴴ)) *
      weylHeisenberg x 0
  map_add' _ _ := by
    simp only [Matrix.add_kronecker, Matrix.mul_add, Matrix.add_mul, Matrix.partialTraceRight_add,
      Finset.sum_add_distrib]
  map_smul' _ _ := by
    simp only [Matrix.smul_kronecker, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.partialTraceRight_smul, RingHom.id_apply, Finset.smul_sum]

/-- Definitional expansion of `Matrix.weylCovariantInstrumentOfMeasure`. -/
theorem weylCovariantInstrumentOfMeasure_def (d : ℕ) [NeZero d]
    (S : ZMod d → Matrix (ZMod d) (ZMod d) ℂ) (z : ZMod d) :
    ⇑(weylCovariantInstrumentOfMeasure d S z) = fun ρ ↦ ∑ x : ZMod d,
      (weylHeisenberg x 0)ᴴ *
        partialTraceRight (((1 ⊗ₖ stdProj d z) * weylLOperator d * (ρ ⊗ₖ S x) *
          (weylLOperator d)ᴴ)) *
        weylHeisenberg x 0 := by rfl

/-- Evaluation of `Matrix.weylCovariantInstrumentOfMeasure d S z` on `ρ`. -/
@[simp, grind =]
theorem weylCovariantInstrumentOfMeasure_apply (d : ℕ) [NeZero d]
    (S : ZMod d → Matrix (ZMod d) (ZMod d) ℂ) (z : ZMod d)
    (ρ : Matrix (ZMod d) (ZMod d) ℂ) :
    weylCovariantInstrumentOfMeasure d S z ρ = ∑ x : ZMod d,
      (weylHeisenberg x 0)ᴴ *
        partialTraceRight (((1 ⊗ₖ stdProj d z) * weylLOperator d * (ρ ⊗ₖ S x) *
          (weylLOperator d)ᴴ)) *
        weylHeisenberg x 0 := by rfl

private lemma partialTraceRight_finset_sum {ι m n : Type*} [Fintype n]
    (s : Finset ι) (f : ι → Matrix (m × n) (m × n) ℂ) :
    partialTraceRight (∑ i ∈ s, f i) = ∑ i ∈ s, partialTraceRight (f i) := by
  rw [← partialTraceRightLinearMap_apply, map_sum]
  simp only [partialTraceRightLinearMap_apply]

/-- Expanded triple-sum form of `weylCovariantInstrumentOfMeasure d S z ρ`. -/
theorem weylCovariantInstrumentOfMeasure_apply_eq_sum (d : ℕ) [NeZero d]
    (S : ZMod d → Matrix (ZMod d) (ZMod d) ℂ) (z : ZMod d)
    (ρ : Matrix (ZMod d) (ZMod d) ℂ) :
    weylCovariantInstrumentOfMeasure d S z ρ =
      ∑ x : ZMod d, ∑ u : ZMod d, ∑ v : ZMod d,
        ((weylHeisenberg v 0)ᴴ * stdProj d z * weylHeisenberg u 0 * S x).trace •
          ((weylHeisenberg x 0)ᴴ * stdProj d u * ρ * stdProj d v * weylHeisenberg x 0) := by
  rw [weylCovariantInstrumentOfMeasure_apply]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hL : weylLOperator d = ∑ u : ZMod d, stdProj d u ⊗ₖ weylHeisenberg u 0 := by rfl
  have hfirst :
      (1 ⊗ₖ stdProj d z) * weylLOperator d =
        ∑ u : ZMod d, stdProj d u ⊗ₖ (stdProj d z * weylHeisenberg u 0) := by
    rw [hL, Matrix.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
  rw [hfirst, hL, conjTranspose_sum, Matrix.sum_mul, Matrix.sum_mul,
    partialTraceRight_finset_sum, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Matrix.mul_sum, partialTraceRight_finset_sum, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [conjTranspose_kronecker,
    (isSharpPOVM_stdProj d).isPOVM.posSemidef v |>.isHermitian.eq,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, partialTraceRight_kronecker,
    Matrix.mul_smul, Matrix.smul_mul, trace_mul_comm _ ((weylHeisenberg v 0)ᴴ)]
  simp only [← Matrix.mul_assoc]

/-- Entrywise formula for `weylCovariantInstrumentOfMeasure d S z ρ`:
`(weylCovariantInstrumentOfMeasure d S z ρ) a b =`
`∑ x, ρ (a + x) (b + x) * S x (z - a - x) (z - b - x)`. -/
theorem weylCovariantInstrumentOfMeasure_entry (d : ℕ) [NeZero d]
    (S : ZMod d → Matrix (ZMod d) (ZMod d) ℂ) (z : ZMod d)
    (ρ : Matrix (ZMod d) (ZMod d) ℂ) (a b : ZMod d) :
    weylCovariantInstrumentOfMeasure d S z ρ a b =
      ∑ x : ZMod d, ρ (a + x) (b + x) * S x (z - a - x) (z - b - x) := by
  rw [weylCovariantInstrumentOfMeasure_apply_eq_sum]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hmat : ∀ u v : ZMod d,
      ((weylHeisenberg x 0)ᴴ * stdProj d u * ρ * stdProj d v * weylHeisenberg x 0) a b =
        if u = a + x ∧ v = b + x then ρ (a + x) (b + x) else 0 := by
    intro u v
    calc ((weylHeisenberg x 0)ᴴ * stdProj d u * ρ * stdProj d v * weylHeisenberg x 0) a b
        = ((weylHeisenberg x 0)ᴴ * (stdProj d u * ρ * stdProj d v) * weylHeisenberg x 0) a b := by
          simp only [Matrix.mul_assoc]
      _ = (stdProj d u * ρ * stdProj d v) (a + x) (b + x) := by
          rw [conjTranspose_weylHeisenberg_conj_entry, zero_mul, WeylHeisenberg.rootOfUnity_zero,
            one_mul]
      _ = if u = a + x ∧ v = b + x then ρ (a + x) (b + x) else 0 := by
          rw [stdProj_eq_single, stdProj_eq_single, single_mul_mul_single, Matrix.single_apply,
            one_mul, mul_one]
          by_cases h : u = a + x ∧ v = b + x <;> simp [h]
  have htr : ((weylHeisenberg (b + x) 0)ᴴ * stdProj d z * weylHeisenberg (a + x) 0 * S x).trace =
      S x (z - a - x) (z - b - x) := by
    have hmid : (weylHeisenberg (b + x) 0)ᴴ * stdProj d z * weylHeisenberg (a + x) 0 =
        Matrix.single (z - b - x) (z - a - x) 1 := by
      rw [stdProj_eq_single]
      ext p q
      rw [Matrix.mul_assoc, Matrix.mul_apply, Finset.sum_eq_single z]
      · rw [Matrix.conjTranspose_apply, weylHeisenberg_apply, Matrix.mul_apply,
          Finset.sum_eq_single z]
        · rw [Matrix.single_apply, weylHeisenberg_apply, Matrix.single_apply]
          have hp : z = p + (b + x) ↔ z - b - x = p :=
            ⟨fun h ↦ by subst h; ring, fun h ↦ by subst h; ring⟩
          have hq : z = q + (a + x) ↔ z - a - x = q :=
            ⟨fun h ↦ by subst h; ring, fun h ↦ by subst h; ring⟩
          by_cases h1 : z - b - x = p <;> by_cases h2 : z - a - x = q <;> simp [hp, hq, h1, h2]
        · intro r _ hr; simp [hr.symm]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro r _ hr
        rw [Matrix.mul_apply, Finset.sum_eq_zero fun s _ ↦ by simp [hr.symm], mul_zero]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hmid, Matrix.trace_single_mul, one_smul]
  rw [Finset.sum_eq_single (a + x)]
  · rw [Finset.sum_eq_single (b + x)]
    · rw [hmat (a + x) (b + x), ite_eq_left_iff.mpr fun h ↦ absurd ⟨rfl, rfl⟩ h, htr, mul_comm]
    · intro v _ hv; simp [hmat (a + x) v, hv]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro u _ hu; exact Finset.sum_eq_zero fun v _ ↦ by simp [hmat u v, hu]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Every `weylCovariantInstrumentOfMeasure d S` is Weyl–Heisenberg covariant. -/
theorem isWeylCovariantInstrument_weylCovariantInstrumentOfMeasure (d : ℕ) [NeZero d]
    (S : ZMod d → Matrix (ZMod d) (ZMod d) ℂ) :
    IsWeylCovariantInstrument d (weylCovariantInstrumentOfMeasure d S) := by
  rw [isWeylCovariantInstrument_iff]
  intro c y z ρ
  ext a b
  rw [weylHeisenberg_conj_entry, weylCovariantInstrumentOfMeasure_entry,
    weylCovariantInstrumentOfMeasure_entry, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [weylHeisenberg_conj_entry, show (a + x) - (b + x) = a - b by ring,
    show a - c + x = (a + x) - c by ring, show b - c + x = (b + x) - c by ring,
    show z - (a - c) - x = (c + z) - a - x by ring,
    show z - (b - c) - x = (c + z) - b - x by ring]
  ring

private lemma choiMatrix_weylCovariantInstrumentOfMeasure_apply {d : ℕ} [NeZero d]
    (S : ZMod d → Matrix (ZMod d) (ZMod d) ℂ) (z : ZMod d) (p q : ZMod d × ZMod d) :
    PaperLib.Matrix.choiMatrix (weylCovariantInstrumentOfMeasure d S z) p q =
      if p.1 - p.2 = q.1 - q.2 then S (p.1 - p.2) (z - p.1) (z - q.1) else 0 := by
  rcases p with ⟨j, a⟩; rcases q with ⟨k, b⟩
  rw [PaperLib.Matrix.choiMatrix_apply, weylCovariantInstrumentOfMeasure_entry]
  by_cases h : j - a = k - b
  · rw [ite_eq_left_iff.mpr fun hm ↦ absurd h hm, Finset.sum_eq_single (j - a)]
    · have hk : k = b + (j - a) := by linear_combination -h
      rw [Matrix.single_apply, ite_eq_left_iff.mpr fun hm ↦ absurd ⟨by ring, hk⟩ hm, one_mul,
        show z - a - (j - a) = z - j by ring, show z - b - (j - a) = z - k by rw [hk]; ring]
    · intro x _ hx
      rw [Matrix.single_apply, ite_eq_right_iff.mpr]
      · exact zero_mul _
      · rintro ⟨h1, _⟩; exact (hx (by linear_combination -h1)).elim
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  · rw [ite_eq_right_iff.mpr fun hm ↦ absurd hm h]
    exact Finset.sum_eq_zero fun x _ ↦ by
      rw [Matrix.single_apply, ite_eq_right_iff.mpr]
      · exact zero_mul _
      · rintro ⟨h1, h2⟩; exact (h (by linear_combination h1 - h2)).elim

private lemma choiMatrix_weylCovariantInstrumentOfMeasure_isHermitian_iff {d : ℕ} [NeZero d]
    (S : ZMod d → Matrix (ZMod d) (ZMod d) ℂ) (z : ZMod d) :
    (PaperLib.Matrix.choiMatrix (weylCovariantInstrumentOfMeasure d S z)).IsHermitian ↔
      ∀ x : ZMod d, (S x).IsHermitian := by
  constructor
  · intro hC x; ext j k
    have hent := congr_fun₂ hC (z - j, z - j - x) (z - k, z - k - x)
    simp only [Matrix.conjTranspose_apply,
      choiMatrix_weylCovariantInstrumentOfMeasure_apply] at hent
    have h1 : (z - k) - (z - k - x) = (z - j) - (z - j - x) := by ring
    have h2 : (z - j) - (z - j - x) = x := by ring
    rw [ite_eq_left_iff.mpr fun hm ↦ absurd h1 hm, h1, h2,
      ite_eq_left_iff.mpr fun hm ↦ absurd rfl hm,
      show z - (z - k) = k by ring, show z - (z - j) = j by ring] at hent
    exact hent
  · intro hS; ext ⟨j, a⟩ ⟨k, b⟩
    simp only [Matrix.conjTranspose_apply, choiMatrix_weylCovariantInstrumentOfMeasure_apply]
    by_cases h : j - a = k - b
    · rw [ite_eq_left_iff.mpr fun hm ↦ absurd h hm, ite_eq_left_iff.mpr fun hm ↦ absurd h.symm hm,
        h]
      exact (hS (k - b)).apply (z - j) (z - k)
    · simp [h, Ne.symm h]

private lemma choiMatrix_weylCovariantInstrumentOfMeasure_quad {d : ℕ} [NeZero d]
    (S : ZMod d → Matrix (ZMod d) (ZMod d) ℂ) (z : ZMod d) (v : ZMod d × ZMod d → ℂ) :
    star v ⬝ᵥ (PaperLib.Matrix.choiMatrix (weylCovariantInstrumentOfMeasure d S z) *ᵥ v) =
      ∑ x : ZMod d,
        (star (fun j ↦ v (z - j, z - j - x))) ⬝ᵥ (S x *ᵥ fun j ↦ v (z - j, z - j - x)) := by
  simp only [dotProduct, Matrix.mulVec, choiMatrix_weylCovariantInstrumentOfMeasure_apply,
    Pi.star_apply, Fintype.sum_prod_type]
  have hin : ∀ j a : ZMod d,
      ∑ k : ZMod d, ∑ b : ZMod d,
        (if j - a = k - b then S (j - a) (z - j) (z - k) else 0) * v (k, b) =
        ∑ k : ZMod d, S (j - a) (z - j) (z - k) * v (k, k - (j - a)) := fun j a ↦ by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_eq_single (k - (j - a))]
    · rw [ite_eq_left_iff.mpr fun hm ↦ absurd (by ring) hm]
    · intro b _ hb
      rw [ite_eq_right_iff.mpr fun hm ↦ absurd (by linear_combination hm) hb, zero_mul]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  have hre : ∀ j : ZMod d,
      (∑ a : ZMod d, star (v (j, a)) *
        ∑ k : ZMod d, S (j - a) (z - j) (z - k) * v (k, k - (j - a))) =
        ∑ x : ZMod d, star (v (j, j - x)) *
          ∑ k : ZMod d, S x (z - j) (z - k) * v (k, k - x) := fun j ↦
    Fintype.sum_equiv (Equiv.subLeft j) _ _ fun a ↦ by simp
  have hlhs :
      (∑ j : ZMod d, ∑ a : ZMod d, star (v (j, a)) *
        ∑ k : ZMod d, ∑ b : ZMod d,
          (if j - a = k - b then S (j - a) (z - j) (z - k) else 0) * v (k, b)) =
        ∑ x : ZMod d, ∑ j : ZMod d, ∑ k : ZMod d,
          star (v (j, j - x)) * (S x (z - j) (z - k) * v (k, k - x)) := by
    simp_rw [hin, hre]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun j _ ↦ Finset.mul_sum _ _ _
  rw [hlhs]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have h1 : (∑ j : ZMod d, ∑ k : ZMod d,
      star (v (j, j - x)) * (S x (z - j) (z - k) * v (k, k - x))) =
      ∑ j' : ZMod d, ∑ k : ZMod d,
        star (v (z - j', z - j' - x)) * (S x j' (z - k) * v (k, k - x)) :=
    Fintype.sum_equiv (Equiv.subLeft z) _ _ fun j ↦ by simp
  rw [h1]
  refine Finset.sum_congr rfl fun j' _ ↦ ?_
  rw [Finset.mul_sum]
  exact (Fintype.sum_equiv (Equiv.subLeft z) _ _ fun k ↦ by simp).symm

private lemma isCompletelyPositiveMap_weylCovariantInstrumentOfMeasure_iff {d : ℕ} [NeZero d]
    (S : ZMod d → Matrix (ZMod d) (ZMod d) ℂ) (z : ZMod d) :
    IsCompletelyPositiveMap (weylCovariantInstrumentOfMeasure d S z) ↔
      ∀ x : ZMod d, (S x).PosSemidef := by
  rw [isCompletelyPositiveMap_iff_choiMatrix_posSemidef]
  constructor
  · intro hC x
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨(choiMatrix_weylCovariantInstrumentOfMeasure_isHermitian_iff S z).mp
      hC.isHermitian x, fun w ↦ ?_⟩
    classical
    let v : ZMod d × ZMod d → ℂ := fun p ↦ if p.1 - p.2 = x then w (z - p.1) else 0
    have hq := hC.dotProduct_mulVec_nonneg v
    rw [choiMatrix_weylCovariantInstrumentOfMeasure_quad] at hq
    have hsingle : ∀ x' : ZMod d,
        (star (fun j ↦ v (z - j, z - j - x'))) ⬝ᵥ
          (S x' *ᵥ fun j ↦ v (z - j, z - j - x')) =
          if x' = x then star w ⬝ᵥ (S x *ᵥ w) else 0 := by
      intro x'
      by_cases hx : x' = x
      · subst hx
        have hvec : (fun j : ZMod d ↦ v (z - j, z - j - x')) = w := by
          ext j; simp [v, show (z - j) - (z - j - x') = x' by ring]
        simp [hvec]
      · have hvec : (fun j : ZMod d ↦ v (z - j, z - j - x')) = 0 := by
          ext j; simp [v, show (z - j) - (z - j - x') = x' by ring, hx]
        simp [hvec, hx]
    simpa [hsingle] using hq
  · intro hS
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨(choiMatrix_weylCovariantInstrumentOfMeasure_isHermitian_iff S z).mpr
      fun x ↦ (hS x).isHermitian, fun v ↦ ?_⟩
    rw [choiMatrix_weylCovariantInstrumentOfMeasure_quad]
    exact Finset.sum_nonneg fun x _ ↦ (hS x).dotProduct_mulVec_nonneg _

private lemma trace_sum_weylCovariantInstrumentOfMeasure {d : ℕ} [NeZero d]
    (S : ZMod d → Matrix (ZMod d) (ZMod d) ℂ) (ρ : Matrix (ZMod d) (ZMod d) ℂ) :
    ((∑ z : ZMod d, weylCovariantInstrumentOfMeasure d S z) ρ).trace =
      (∑ x : ZMod d, (S x).trace) * ρ.trace := by
  rw [LinearMap.sum_apply, trace_sum]
  simp only [Matrix.trace, Matrix.diag_apply, weylCovariantInstrumentOfMeasure_entry]
  rw [Finset.sum_comm]
  have ha : ∀ a : ZMod d,
      (∑ z : ZMod d, ∑ x : ZMod d, ρ (a + x) (a + x) * S x (z - a - x) (z - a - x)) =
        ∑ x : ZMod d, ρ (a + x) (a + x) * (S x).trace := fun a ↦ by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← Finset.mul_sum]; congr 1
    exact Fintype.sum_equiv (Equiv.subRight (a + x)) _ (fun u ↦ S x u u) fun z ↦ by simp [sub_sub]
  simp_rw [ha]; rw [Finset.sum_comm]
  have hx : ∀ x : ZMod d,
      (∑ a : ZMod d, ρ (a + x) (a + x) * (S x).trace) = (S x).trace * ρ.trace := fun x ↦ by
    rw [← Finset.sum_mul, mul_comm]; congr 1
    exact Fintype.sum_equiv (Equiv.addRight x) _ (fun u ↦ ρ u u) fun _ ↦ rfl
  simp_rw [hx, ← Finset.sum_mul]
  simp only [Matrix.trace, Matrix.diag_apply]

/-- If `S : ZMod d → M_d(ℂ)` consists of positive semidefinite matrices with `∑ x, Tr(S x) = 1`,
then `weylCovariantInstrumentOfMeasure d S` is a quantum instrument. -/
theorem isQuantumInstrument_weylCovariantInstrumentOfMeasure_of {d : ℕ} [NeZero d]
    {S : ZMod d → Matrix (ZMod d) (ZMod d) ℂ}
    (hS : ∀ x : ZMod d, (S x).PosSemidef) (hTr : ∑ x : ZMod d, (S x).trace = 1) :
    IsQuantumInstrument (weylCovariantInstrumentOfMeasure d S) := by
  rw [isQuantumInstrument_iff]
  refine ⟨fun z ↦ (isCompletelyPositiveMap_weylCovariantInstrumentOfMeasure_iff S z).mpr hS, ?_⟩
  rw [isTracePreservingMap_iff]; intro ρ
  rw [trace_sum_weylCovariantInstrumentOfMeasure, hTr, one_mul]

/-- Induced POVM of `weylCovariantInstrumentOfMeasure d S`:
`adjointMap (weylCovariantInstrumentOfMeasure d S z) 1 =`
`∑ u, Tr(stdProj d (z - u) * ∑ x, S x) • stdProj d u`. -/
theorem weylCovariantInstrumentOfMeasure_adjointMap_one (d : ℕ) [NeZero d]
    (S : ZMod d → Matrix (ZMod d) (ZMod d) ℂ) (z : ZMod d) :
    adjointMap (weylCovariantInstrumentOfMeasure d S z) 1 =
      ∑ u : ZMod d, ((stdProj d (z - u) * ∑ x : ZMod d, S x).trace) • stdProj d u := by
  refine Matrix.ext_iff_trace_mul_left.mpr fun A ↦ ?_
  rw [trace_adjointMap_mul, Matrix.mul_one, Matrix.mul_sum, trace_sum]
  simp only [Matrix.trace, Matrix.diag_apply, weylCovariantInstrumentOfMeasure_entry]
  have hL : (∑ a : ZMod d, ∑ x : ZMod d, A (a + x) (a + x) * S x (z - a - x) (z - a - x)) =
      ∑ u : ZMod d, A u u * ∑ x : ZMod d, S x (z - u) (z - u) := by
    rw [Finset.sum_comm]
    have hx : ∀ x : ZMod d,
        (∑ a : ZMod d, A (a + x) (a + x) * S x (z - a - x) (z - a - x)) =
          ∑ u : ZMod d, A u u * S x (z - u) (z - u) := fun x ↦
      Fintype.sum_equiv (Equiv.addRight x) _ _ fun a ↦ by simp [sub_sub]
    simp_rw [hx]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun u _ ↦ (Finset.mul_sum _ _ _).symm
  have hR : (∑ u : ZMod d, (A * (((stdProj d (z - u) * ∑ x : ZMod d, S x).trace) •
      stdProj d u)).trace) = ∑ u : ZMod d, A u u * ∑ x : ZMod d, S x (z - u) (z - u) := by
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Matrix.mul_smul, trace_smul, smul_eq_mul, stdProj_eq_single, stdProj_eq_single,
      Matrix.trace_mul_single, Matrix.trace_single_mul, one_smul, MulOpposite.op_one, one_smul,
      Matrix.sum_apply, mul_comm]
  exact hL.trans hR.symm

/-- Total channel of `weylCovariantInstrumentOfMeasure d S` when each `S x` is positive
semidefinite: it equals the Weyl-covariant channel with weights `Re Tr(fourierProj d z * S x)`. -/
theorem weylCovariantInstrumentOfMeasure_sum_eq_weylCovariantChannel {d : ℕ} [NeZero d]
    {S : ZMod d → Matrix (ZMod d) (ZMod d) ℂ} (hS : ∀ x : ZMod d, (S x).PosSemidef) :
    ∑ z : ZMod d, weylCovariantInstrumentOfMeasure d S z =
      weylCovariantChannel d (fun xz ↦ Complex.re (fourierProj d xz.2 * S xz.1).trace) := by
  have hreal : ∀ x y : ZMod d,
      ((Complex.re (fourierProj d y * S x).trace : ℝ) : ℂ) = (fourierProj d y * S x).trace := by
    intro x y
    have hnonneg : (0 : ℂ) ≤ (fourierProj d y * S x).trace := by
      rw [fourierProj_def, Matrix.mul_assoc, trace_mul_cycle, stdProj_eq_single,
        trace_mul_comm, Matrix.trace_single_mul, one_smul]
      exact ((hS x).mul_mul_conjTranspose_same (fourierMatrix d)).diag_nonneg
    exact Complex.ext rfl (by simpa using (Complex.nonneg_iff.mp hnonneg).2)
  ext ρ a b
  simp only [LinearMap.sum_apply, Matrix.sum_apply, weylCovariantInstrumentOfMeasure_entry,
    weylCovariantChannel_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hL : (∑ z : ZMod d, ρ (a + x) (b + x) * S x (z - a - x) (z - b - x)) =
      ρ (a + x) (b + x) * (S x * weylHeisenberg (a - b) 0).trace := by
    rw [← Finset.mul_sum]; congr 1
    have hshift : (∑ z : ZMod d, S x (z - a - x) (z - b - x)) =
        ∑ u : ZMod d, S x u (u + (a - b)) :=
      Fintype.sum_equiv (Equiv.subRight (a + x)) _ _ fun z ↦ by
        simp [show z - a - x = z - (a + x) by ring,
          show z - b - x = z - (a + x) + (a - b) by ring]
    rw [hshift]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, weylHeisenberg_apply, zero_mul,
      WeylHeisenberg.rootOfUnity_zero]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.sum_eq_single (u + (a - b))]
    · rw [ite_eq_left_iff.mpr fun hm ↦ absurd (by ring) hm, mul_one]
    · intro v _ hv; rw [ite_eq_right_iff.mpr fun hm ↦ absurd hm hv, mul_zero]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hR : (∑ y : ZMod d, ((Complex.re (fourierProj d y * S x).trace : ℝ) : ℂ) *
      ((weylHeisenberg x y)ᴴ * ρ * weylHeisenberg x y) a b) =
      ρ (a + x) (b + x) * (S x * weylHeisenberg (a - b) 0).trace := by
    have hterm : ∀ y : ZMod d,
        ((Complex.re (fourierProj d y * S x).trace : ℝ) : ℂ) *
          ((weylHeisenberg x y)ᴴ * ρ * weylHeisenberg x y) a b =
          ρ (a + x) (b + x) *
            ((S x * (WeylHeisenberg.rootOfUnity (-(a - b) * y) • fourierProj d y)).trace) := by
      intro y
      rw [hreal, conjTranspose_weylHeisenberg_conj_entry, trace_mul_comm (fourierProj d y) (S x),
        Matrix.mul_smul, trace_smul, smul_eq_mul, show y * (b - a) = -(a - b) * y by ring]
      ring
    simp_rw [hterm, ← Finset.mul_sum, ← trace_sum, ← Matrix.mul_sum,
      ← weylHeisenberg_zero_right_eq_sum_fourierProj]
  exact hL.trans hR.symm

/-- Uniqueness of the operator-valued measure `S` representing
`weylCovariantInstrumentOfMeasure d S`. -/
theorem eq_of_weylCovariantInstrumentOfMeasure_eq {d : ℕ} [NeZero d]
    {S₁ S₂ : ZMod d → Matrix (ZMod d) (ZMod d) ℂ}
    (h : weylCovariantInstrumentOfMeasure d S₁ = weylCovariantInstrumentOfMeasure d S₂) :
    S₁ = S₂ := by
  ext x j k
  have hent := congr_fun₂ (DFunLike.congr_fun (congr_fun h 0) (Matrix.single (-j) (-k) 1))
    (-j - x) (-k - x)
  have hval (S : ZMod d → Matrix (ZMod d) (ZMod d) ℂ) :
      weylCovariantInstrumentOfMeasure d S 0 (Matrix.single (-j) (-k) 1) (-j - x) (-k - x) =
        S x j k := by
    rw [weylCovariantInstrumentOfMeasure_entry, Finset.sum_eq_single x]
    · rw [Matrix.single_apply, ite_eq_left_iff.mpr fun hm ↦ absurd ⟨by ring, by ring⟩ hm,
        one_mul, show 0 - (-j - x) - x = j by ring, show 0 - (-k - x) - x = k by ring]
    · intro x' _ hx'
      rw [Matrix.single_apply,
        ite_eq_right_iff.mpr fun ⟨h1, _⟩ ↦ absurd (by linear_combination -h1) hx', zero_mul]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  rw [hval S₁, hval S₂] at hent
  exact hent

/-- **Classification of Weyl–Heisenberg Covariant Quantum Instruments** (Carmeli–Heinosaari–Toigo):
a family `J : ZMod d → (M_d(ℂ) →ₗ[ℂ] M_d(ℂ))` is a Weyl–Heisenberg covariant quantum instrument iff
`J = weylCovariantInstrumentOfMeasure d S` for a (unique) positive semidefinite operator-valued
measure `S : ZMod d → M_d(ℂ)` with `∑ x, Tr(S x) = 1`. -/
theorem isWeylCovariantInstrument_iff_exists_measure {d : ℕ} [NeZero d]
    (J : ZMod d → (Matrix (ZMod d) (ZMod d) ℂ →ₗ[ℂ] Matrix (ZMod d) (ZMod d) ℂ)) :
    IsQuantumInstrument J ∧ IsWeylCovariantInstrument d J ↔
      ∃ S : ZMod d → Matrix (ZMod d) (ZMod d) ℂ,
        (∀ x : ZMod d, (S x).PosSemidef) ∧ (∑ x : ZMod d, (S x).trace = 1) ∧
          J = weylCovariantInstrumentOfMeasure d S := by
  constructor
  · rintro ⟨hQI, hCov⟩
    let S : ZMod d → Matrix (ZMod d) (ZMod d) ℂ :=
      fun x ↦ Matrix.of fun j k ↦ J 0 (Matrix.single (-j) (-k) 1) (-j - x) (-k - x)
    have hJeq : J = weylCovariantInstrumentOfMeasure d S := by
      have h0 : J 0 = weylCovariantInstrumentOfMeasure d S 0 := by
        ext ρ a b
        have hdecomp : ρ = ∑ j : ZMod d, ∑ k : ZMod d, ρ j k • Matrix.single j k (1 : ℂ) := by
          ext p q; simp [Matrix.sum_apply, Matrix.single_apply, ite_and]
        have hsingle : ∀ j k : ZMod d,
            J 0 (Matrix.single j k 1) =
              weylCovariantInstrumentOfMeasure d S 0 (Matrix.single j k 1) := by
          intro j k; ext p q
          have hdiag_vanish : p - q ≠ j - k → J 0 (Matrix.single j k 1) p q = 0 := by
            intro hne
            have hy : ∀ y : ZMod d,
                WeylHeisenberg.rootOfUnity (y * (j - k)) * J 0 (Matrix.single j k 1) p q =
                  WeylHeisenberg.rootOfUnity (y * (p - q)) * J 0 (Matrix.single j k 1) p q := by
              intro y
              have hconj : weylHeisenberg 0 y * Matrix.single j k (1 : ℂ) * (weylHeisenberg 0 y)ᴴ =
                  WeylHeisenberg.rootOfUnity (y * (j - k)) • Matrix.single j k 1 := by
                ext r s
                rw [weylHeisenberg_conj_entry, sub_zero, sub_zero, Matrix.smul_apply,
                  Matrix.single_apply, smul_eq_mul]
                by_cases hr : j = r <;> by_cases hs : k = s <;> simp [hr, hs]
              have hc := congr_fun₂ (hCov 0 y 0 (Matrix.single j k 1)) p q
              rw [zero_add, hconj, map_smul, Matrix.smul_apply, smul_eq_mul,
                weylHeisenberg_conj_entry, sub_zero, sub_zero] at hc
              exact hc.symm
            have hsum : ∑ y : ZMod d, J 0 (Matrix.single j k 1) p q =
                ∑ y : ZMod d, WeylHeisenberg.rootOfUnity (y * ((p - q) - (j - k))) *
                  J 0 (Matrix.single j k 1) p q := by
              refine Finset.sum_congr rfl fun y _ ↦ ?_
              calc J 0 (Matrix.single j k 1) p q
                  = WeylHeisenberg.rootOfUnity (-y * (j - k)) *
                      (WeylHeisenberg.rootOfUnity (y * (j - k)) *
                        J 0 (Matrix.single j k 1) p q) := by
                    rw [← mul_assoc, ← WeylHeisenberg.rootOfUnity_add,
                      show -y * (j - k) + y * (j - k) = 0 by ring,
                      WeylHeisenberg.rootOfUnity_zero, one_mul]
                _ = WeylHeisenberg.rootOfUnity (-y * (j - k)) *
                      (WeylHeisenberg.rootOfUnity (y * (p - q)) *
                        J 0 (Matrix.single j k 1) p q) := by rw [hy y]
                _ = WeylHeisenberg.rootOfUnity (y * ((p - q) - (j - k))) *
                      J 0 (Matrix.single j k 1) p q := by
                    rw [← mul_assoc, ← WeylHeisenberg.rootOfUnity_add]; congr 2; ring
            rw [Finset.sum_const, Finset.card_univ, ZMod.card d, ← Nat.cast_smul_eq_nsmul ℂ,
              smul_eq_mul, ← Finset.sum_mul, sum_rootOfUnity_mul,
              ite_eq_right_iff.mpr fun hm ↦ absurd (sub_eq_zero.mp hm) hne, zero_mul] at hsum
            exact (mul_eq_zero.mp hsum).resolve_left (card_zmod_ne_zero d)
          rw [weylCovariantInstrumentOfMeasure_entry]
          by_cases heq : p - q = j - k
          · rw [Finset.sum_eq_single (j - p)]
            · have hkq : k = q + (j - p) := by linear_combination heq
              rw [Matrix.single_apply, ite_eq_left_iff.mpr fun hm ↦ absurd ⟨by ring, hkq⟩ hm,
                one_mul]
              simp only [S, Matrix.of_apply, show 0 - p - (j - p) = -j by ring,
                show 0 - q - (j - p) = -k by rw [hkq]; ring, neg_neg,
                show j - (j - p) = p by ring, show k - (j - p) = q by rw [hkq]; ring]
            · intro x _ hx
              rw [Matrix.single_apply, ite_eq_right_iff.mpr]
              · exact zero_mul _
              · rintro ⟨h1, _⟩; exact (hx (by linear_combination -h1)).elim
            · intro hm; exact (hm (Finset.mem_univ _)).elim
          · rw [hdiag_vanish heq]
            refine (Finset.sum_eq_zero fun x _ ↦ ?_).symm
            rw [Matrix.single_apply, ite_eq_right_iff.mpr]
            · exact zero_mul _
            · rintro ⟨h1, h2⟩; exact (heq (by linear_combination h2 - h1)).elim
        conv_lhs => rw [hdecomp]
        conv_rhs => rw [hdecomp]
        simp only [map_sum, map_smul, hsingle]
      funext z; ext ρ a b
      have hcov_lhs := congr_fun₂ (hCov z 0 0 ((weylHeisenberg z 0)ᴴ * ρ * weylHeisenberg z 0)) a b
      have hcov_rhs := congr_fun₂
        ((isWeylCovariantInstrument_weylCovariantInstrumentOfMeasure d S) z 0 0
          ((weylHeisenberg z 0)ᴴ * ρ * weylHeisenberg z 0)) a b
      have hunit : weylHeisenberg z 0 * ((weylHeisenberg z 0)ᴴ * ρ * weylHeisenberg z 0) *
          (weylHeisenberg z 0)ᴴ = ρ := by
        simp only [← Matrix.mul_assoc, weylHeisenberg_mul_conjTranspose_self, Matrix.one_mul]
        simp only [Matrix.mul_assoc, weylHeisenberg_mul_conjTranspose_self, Matrix.mul_one]
      rw [add_zero, hunit] at hcov_lhs hcov_rhs
      rw [← hcov_lhs, ← hcov_rhs, h0]
    refine ⟨S, ?_, ?_, hJeq⟩
    · exact (isCompletelyPositiveMap_weylCovariantInstrumentOfMeasure_iff S 0).mp
        (hJeq ▸ hQI.isCompletelyPositiveMap 0)
    · have htr := isTracePreservingMap_iff.mp (hJeq ▸ hQI.sum_isTracePreserving)
        (Matrix.single 0 0 1)
      rw [trace_sum_weylCovariantInstrumentOfMeasure, trace_single_eq_same, mul_one] at htr
      exact htr
  · rintro ⟨S, hS, hTr, rfl⟩
    exact ⟨isQuantumInstrument_weylCovariantInstrumentOfMeasure_of hS hTr,
      isWeylCovariantInstrument_weylCovariantInstrumentOfMeasure d S⟩

end WeylCovariantInstrument

end Matrix
