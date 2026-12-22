module

public import Mathlib.Analysis.Matrix.PosDef
public import TauCeti.LinearAlgebra.Matrix.Pauli

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The Qubit Bloch Ball and Bloch Sphere Parametrization

This module formalizes the Pauli-basis parametrization of `2 × 2` complex Hermitian matrices and
qubit density operators on the Bloch ball and Bloch sphere under standard Lean axioms:

1. **Bloch matrices** (`QuantumInformation.blochMatrix`): the real-linear isomorphism
   `(a₀, v) ↦ a₀ I + v₀ σ₁ + v₁ σ₂ + v₂ σ₃` onto the `2 × 2` complex Hermitian matrices, with
   Hermiticity (`isHermitian_blochMatrix`), trace (`trace_blochMatrix`), determinant
   (`det_blochMatrix`), linearity (`blochMatrix_add`, `blochMatrix_smul`), injectivity
   (`blochMatrix_injective`), surjectivity onto Hermitian matrices
   (`exists_blochMatrix_of_isHermitian`), and Hilbert–Schmidt inner product
   (`re_trace_blochMatrix_mul_blochMatrix`).
2. **Positive semidefiniteness on the Lorentz cone** (`posSemidef_blochMatrix_iff`):
   `blochMatrix a₀ v` is positive semidefinite if and only if `0 ≤ a₀` and `v ⬝ᵥ v ≤ a₀ ^ 2`,
   proved directly via quadratic-form square completion in the sufficiency direction and via trace
   and determinant nonnegativity in the necessity direction.
3. **Bloch states and pure-state rank-one projectors** (`QuantumInformation.blochState`): the
   normalized parametrization `blochState v = (1 / 2) (I + v₀ σ₁ + v₁ σ₂ + v₂ σ₃)`, proving
   Hermiticity, unit trace, Bloch-ball characterization of density matrices
   (`posSemidef_blochState_iff`: `v ⬝ᵥ v ≤ 1`), Bloch-sphere characterization of pure states
   (`blochState_mul_self_eq_self_iff`: `v ⬝ᵥ v = 1`), Born-rule trace inner product
   (`re_trace_blochState_mul`), and two-way correspondence with unit-norm rank-one projectors `ψ ψᴴ`
   (`exists_blochState_of_rankOne`, `exists_rankOne_of_blochState`,
   `norm_sq_dotProduct_eq_re_trace_blochState`).

## Main declarations

- `QuantumInformation.blochMatrix`, `QuantumInformation.isHermitian_blochMatrix`,
  `QuantumInformation.trace_blochMatrix`, `QuantumInformation.det_blochMatrix`,
  `QuantumInformation.blochMatrix_add`, `QuantumInformation.blochMatrix_smul`,
  `QuantumInformation.blochMatrix_injective`,
  `QuantumInformation.exists_blochMatrix_of_isHermitian`,
  `QuantumInformation.re_trace_blochMatrix_mul_blochMatrix`,
  `QuantumInformation.posSemidef_blochMatrix_iff`.
- `QuantumInformation.blochState`, `QuantumInformation.isHermitian_blochState`,
  `QuantumInformation.trace_blochState`, `QuantumInformation.posSemidef_blochState_iff`,
  `QuantumInformation.blochState_mul_self_eq_self_iff`,
  `QuantumInformation.re_trace_blochState_mul`,
  `QuantumInformation.exists_blochState_of_rankOne`,
  `QuantumInformation.exists_rankOne_of_blochState`,
  `QuantumInformation.norm_sq_dotProduct_eq_re_trace_blochState`.

## References

* Sahil Gopalkrishna Naik, Edwin Peter Lobo, Samrat Sen, Ramkrishna Patra, Mir Alimuddin, et
  al., *Composition of multipartite quantum systems: perspective from time-like paradigm*,
  arXiv:2107.08675 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Complex Matrix
open scoped ComplexOrder

namespace QuantumInformation

/-! ### 1. Bloch matrices in the Pauli basis -/

/-- The `2 × 2` complex Hermitian matrix `a₀ I + v₀ σ₁ + v₁ σ₂ + v₂ σ₃` associated with a real
scalar `a₀` and Bloch vector `v : Fin 3 → ℝ`. -/
def blochMatrix (a₀ : ℝ) (v : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (a₀ : ℂ) • 1 + TauCeti.pauli v

/-- Definitional expansion of `QuantumInformation.blochMatrix`. -/
theorem blochMatrix_def (a₀ : ℝ) (v : Fin 3 → ℝ) :
    blochMatrix a₀ v = (a₀ : ℂ) • 1 + TauCeti.pauli v := by
  rfl

/-- Explicit `2 × 2` entry matrix of `QuantumInformation.blochMatrix`. -/
theorem blochMatrix_apply (a₀ : ℝ) (v : Fin 3 → ℝ) :
    blochMatrix a₀ v =
      Matrix.of ![![(a₀ + v 2 : ℂ), (v 0 : ℂ) - (v 1 : ℂ) * I],
        ![(v 0 : ℂ) + (v 1 : ℂ) * I, (a₀ - v 2 : ℂ)]] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [blochMatrix, TauCeti.pauli_apply]
  ring

/-- Every Bloch matrix is Hermitian. -/
theorem isHermitian_blochMatrix (a₀ : ℝ) (v : Fin 3 → ℝ) : (blochMatrix a₀ v).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [blochMatrix_apply, sub_eq_add_neg]

/-- The trace of `blochMatrix a₀ v` is `2 * a₀`. -/
@[simp]
theorem trace_blochMatrix (a₀ : ℝ) (v : Fin 3 → ℝ) : (blochMatrix a₀ v).trace = 2 * (a₀ : ℂ) := by
  rw [blochMatrix_def, trace_add, trace_smul, trace_one, TauCeti.trace_pauli, add_zero, smul_eq_mul,
    Fintype.card_fin, Nat.cast_ofNat, mul_comm]

/-- The determinant of `blochMatrix a₀ v` is `a₀ ^ 2 - v ⬝ᵥ v`. -/
@[simp]
theorem det_blochMatrix (a₀ : ℝ) (v : Fin 3 → ℝ) :
    (blochMatrix a₀ v).det = ((a₀ ^ 2 - v ⬝ᵥ v : ℝ) : ℂ) := by
  simp only [blochMatrix_apply, det_fin_two_of, dotProduct, Fin.sum_univ_three]
  push_cast
  linear_combination (v 1 : ℂ) ^ 2 * Complex.I_sq

/-- Additivity of `blochMatrix` in both arguments. -/
theorem blochMatrix_add (a₀ b₀ : ℝ) (v w : Fin 3 → ℝ) :
    blochMatrix (a₀ + b₀) (v + w) = blochMatrix a₀ v + blochMatrix b₀ w := by
  simp only [blochMatrix_def, Complex.ofReal_add, add_smul, map_add]
  abel

/-- Real scalar compatibility of `blochMatrix`. -/
theorem blochMatrix_smul (c a₀ : ℝ) (v : Fin 3 → ℝ) :
    blochMatrix (c * a₀) (c • v) = c • blochMatrix a₀ v := by
  simp only [blochMatrix_def, Complex.ofReal_mul, map_smul, smul_add, ← Complex.coe_smul,
    smul_smul]

/-- Injectivity of the Bloch parameterization `(a₀, v) ↦ blochMatrix a₀ v`. -/
theorem blochMatrix_injective : Function.Injective (Function.uncurry blochMatrix) := by
  rintro ⟨a₀, v⟩ ⟨b₀, w⟩ h
  dsimp only [Function.uncurry] at h
  have htr : (blochMatrix a₀ v).trace = (blochMatrix b₀ w).trace := congrArg Matrix.trace h
  simp only [trace_blochMatrix, mul_eq_mul_left_iff, OfNat.ofNat_ne_zero, or_false,
    Complex.ofReal_inj] at htr
  subst htr
  have hp : TauCeti.pauli v = TauCeti.pauli w :=
    add_left_cancel (by simpa only [blochMatrix_def] using h)
  exact Prod.ext rfl (TauCeti.pauli_injective hp)

/-- Extensionality equivalence for `blochMatrix`. -/
@[simp]
theorem blochMatrix_eq_iff {a₀ b₀ : ℝ} {v w : Fin 3 → ℝ} :
    blochMatrix a₀ v = blochMatrix b₀ w ↔ a₀ = b₀ ∧ v = w :=
  ⟨fun h => Prod.ext_iff.mp (@blochMatrix_injective (a₀, v) (b₀, w) h),
    fun ⟨h1, h2⟩ => by rw [h1, h2]⟩

/-- Every `2 × 2` complex Hermitian matrix is of the form `blochMatrix a₀ v`. -/
theorem exists_blochMatrix_of_isHermitian {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : A.IsHermitian) :
    ∃ a₀ : ℝ, ∃ v : Fin 3 → ℝ, blochMatrix a₀ v = A := by
  let a₀ : ℝ := (A.trace).re / 2
  let B : Matrix (Fin 2) (Fin 2) ℂ := A - (a₀ : ℂ) • 1
  have ha₀_sa : IsSelfAdjoint (a₀ : ℂ) := Complex.conj_ofReal a₀
  have hB_herm : B.IsHermitian := hA.sub (ha₀_sa.smul isHermitian_one)
  have h00_im : (A 0 0).im = 0 := by
    have := congrArg Complex.im (congrFun₂ hA 0 0)
    simp only [conjTranspose_apply, star_def, Complex.conj_im] at this
    linarith
  have h11_im : (A 1 1).im = 0 := by
    have := congrArg Complex.im (congrFun₂ hA 1 1)
    simp only [conjTranspose_apply, star_def, Complex.conj_im] at this
    linarith
  have htr_im : A.trace.im = 0 := by
    simp [trace_fin_two, h00_im, h11_im]
  have hB_tr : B.trace = 0 := by
    simp only [B, trace_sub, trace_smul, trace_one, smul_eq_mul, Fintype.card_fin,
      Nat.cast_ofNat, a₀]
    apply Complex.ext <;> simp [htr_im]
  refine ⟨a₀, TauCeti.pauliCoord B, ?_⟩
  rw [blochMatrix_def, TauCeti.pauli_pauliCoord hB_herm hB_tr]
  simp [B]

/-- Trace of the product of two Bloch matrices. -/
theorem trace_blochMatrix_mul_blochMatrix (a₀ b₀ : ℝ) (v w : Fin 3 → ℝ) :
    (blochMatrix a₀ v * blochMatrix b₀ w).trace = 2 * ((a₀ * b₀ + v ⬝ᵥ w : ℝ) : ℂ) := by
  have hmul :
      blochMatrix a₀ v * blochMatrix b₀ w =
        ((a₀ * b₀ : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
          (a₀ : ℂ) • TauCeti.pauli w + (b₀ : ℂ) • TauCeti.pauli v +
          TauCeti.pauli v * TauCeti.pauli w := by
    simp only [blochMatrix_def, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add,
      smul_smul, one_mul, mul_one, Complex.ofReal_mul, mul_comm (b₀ : ℂ) (a₀ : ℂ)]
    abel_nf
  rw [hmul, trace_add, trace_add, trace_add, trace_smul, trace_smul, trace_smul, trace_one,
    TauCeti.trace_pauli, TauCeti.trace_pauli, TauCeti.trace_pauli_mul_pauli]
  simp only [smul_eq_mul, Fintype.card_fin, Nat.cast_ofNat, Complex.ofReal_add, Complex.ofReal_mul]
  ring

/-- Real part of the trace of the product of two Bloch matrices. -/
theorem re_trace_blochMatrix_mul_blochMatrix (a₀ b₀ : ℝ) (v w : Fin 3 → ℝ) :
    ((blochMatrix a₀ v * blochMatrix b₀ w).trace).re = 2 * (a₀ * b₀ + v ⬝ᵥ w) := by
  rw [trace_blochMatrix_mul_blochMatrix]
  simp

/-! ### 2. Positive semidefiniteness of Bloch matrices -/

private theorem quadForm_blochMatrix_mul_add (a₀ : ℝ) (v : Fin 3 → ℝ) (x : Fin 2 → ℂ) :
    ((a₀ + v 2 : ℝ) : ℂ) * (star x ⬝ᵥ (blochMatrix a₀ v *ᵥ x)) =
      star (((a₀ + v 2 : ℝ) : ℂ) * x 0 + ((v 0 : ℂ) - (v 1 : ℂ) * I) * x 1) *
          (((a₀ + v 2 : ℝ) : ℂ) * x 0 + ((v 0 : ℂ) - (v 1 : ℂ) * I) * x 1) +
        ((a₀ ^ 2 - v ⬝ᵥ v : ℝ) : ℂ) * (star (x 1) * x 1) := by
  simp [blochMatrix_apply, dotProduct, mulVec, Fin.sum_univ_two, Fin.sum_univ_three]
  linear_combination (v 1 : ℂ) ^ 2 * ((starRingEnd ℂ) (x 1) * x 1) * Complex.I_sq

/-- A Bloch matrix `blochMatrix a₀ v` is positive semidefinite if and only if `0 ≤ a₀` and
`v ⬝ᵥ v ≤ a₀ ^ 2`. -/
theorem posSemidef_blochMatrix_iff (a₀ : ℝ) (v : Fin 3 → ℝ) :
    (blochMatrix a₀ v).PosSemidef ↔ 0 ≤ a₀ ∧ v ⬝ᵥ v ≤ a₀ ^ 2 := by
  constructor
  · intro h
    have htr : 0 ≤ (blochMatrix a₀ v).trace := h.trace_nonneg
    rw [trace_blochMatrix, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul,
      Complex.zero_le_real] at htr
    have hdet : 0 ≤ (blochMatrix a₀ v).det := h.det_nonneg
    rw [det_blochMatrix, Complex.zero_le_real] at hdet
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨ha₀, hv⟩
    refine PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_blochMatrix a₀ v) fun x => ?_
    have hv_expand : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 ≤ a₀ ^ 2 := by
      simpa [dotProduct, Fin.sum_univ_three, sq] using hv
    have hv2_sq : v 2 ^ 2 ≤ a₀ ^ 2 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
    have hv2_ge : -a₀ ≤ v 2 := (abs_le_of_sq_le_sq' hv2_sq ha₀).1
    have hsum_nonneg : 0 ≤ a₀ + v 2 := by linarith
    rcases hsum_nonneg.eq_or_lt with hzero | hpos
    · have hv2_eq : v 2 = -a₀ := by linarith
      have hv01 : v 0 ^ 2 + v 1 ^ 2 ≤ 0 := by nlinarith
      have hv0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
      have hv1 : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
      have hquad : star x ⬝ᵥ (blochMatrix a₀ v *ᵥ x) =
          ((2 * a₀ : ℝ) : ℂ) * (star (x 1) * x 1) := by
        simp [dotProduct, mulVec, Fin.sum_univ_two, blochMatrix_apply, hv0, hv1, hv2_eq]
        ring
      rw [hquad]
      exact mul_nonneg (Complex.zero_le_real.mpr (by linarith)) (star_mul_self_nonneg (x 1))
    · have hprod_nonneg : 0 ≤ ((a₀ + v 2 : ℝ) : ℂ) * (star x ⬝ᵥ (blochMatrix a₀ v *ᵥ x)) := by
        rw [quadForm_blochMatrix_mul_add]
        refine add_nonneg (star_mul_self_nonneg _) ?_
        exact mul_nonneg (Complex.zero_le_real.mpr (sub_nonneg.mpr hv))
          (star_mul_self_nonneg (x 1))
      have hinv_nonneg : (0 : ℂ) ≤ (((a₀ + v 2)⁻¹ : ℝ) : ℂ) :=
        Complex.zero_le_real.mpr (inv_nonneg.mpr hpos.le)
      have hmul := mul_nonneg hinv_nonneg hprod_nonneg
      rwa [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hpos.ne', Complex.ofReal_one,
        one_mul] at hmul

/-! ### 3. Normalized Bloch states and pure-state rank-one projectors -/

/-- The normalized qubit state `blochState v = (1 / 2) (I + v₀ σ₁ + v₁ σ₂ + v₂ σ₃)` associated with
Bloch vector `v : Fin 3 → ℝ`. -/
def blochState (v : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  blochMatrix (1 / 2) ((1 / 2 : ℝ) • v)

/-- Definitional expansion of `QuantumInformation.blochState`. -/
theorem blochState_def (v : Fin 3 → ℝ) :
    blochState v = blochMatrix (1 / 2) ((1 / 2 : ℝ) • v) := by
  rfl

/-- Every Bloch state matrix is Hermitian. -/
@[simp]
theorem isHermitian_blochState (v : Fin 3 → ℝ) : (blochState v).IsHermitian := by
  exact isHermitian_blochMatrix _ _

/-- Every Bloch state matrix has trace `1`. -/
@[simp]
theorem trace_blochState (v : Fin 3 → ℝ) : (blochState v).trace = 1 := by
  rw [blochState_def, trace_blochMatrix]
  norm_num

/-- A Bloch state matrix `blochState v` is positive semidefinite (hence a density matrix) if and
only if `v` lies in the closed unit Bloch ball `v ⬝ᵥ v ≤ 1`. -/
theorem posSemidef_blochState_iff (v : Fin 3 → ℝ) :
    (blochState v).PosSemidef ↔ v ⬝ᵥ v ≤ 1 := by
  rw [blochState_def, posSemidef_blochMatrix_iff]
  have hhalf : (0 : ℝ) ≤ 1 / 2 := by norm_num
  simp only [hhalf, true_and, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  constructor <;> intro h <;> linarith

/-- A Bloch state matrix `blochState v` is idempotent (`ρ * ρ = ρ`, i.e., a pure state) if and
only if `v` lies on the unit Bloch sphere `v ⬝ᵥ v = 1`. -/
theorem blochState_mul_self_eq_self_iff (v : Fin 3 → ℝ) :
    blochState v * blochState v = blochState v ↔ v ⬝ᵥ v = 1 := by
  have hsq : blochState v * blochState v =
      blochMatrix ((1 + v ⬝ᵥ v) / 4) ((1 / 2 : ℝ) • v) := by
    simp only [blochState_def, blochMatrix_def, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
      one_mul, mul_one, map_smul, smul_smul, TauCeti.pauli_mul_self, ← Complex.coe_smul]
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring
  rw [hsq, blochState_def, blochMatrix_eq_iff]
  constructor
  · rintro ⟨h, _⟩
    linarith
  · intro h
    refine ⟨?_, rfl⟩
    linarith

/-- Born-rule overlap between two Bloch states:
`Re tr (blochState v * blochState w) = (1 + v ⬝ᵥ w) / 2`. -/
theorem re_trace_blochState_mul (v w : Fin 3 → ℝ) :
    ((blochState v * blochState w).trace).re = (1 + v ⬝ᵥ w) / 2 := by
  rw [blochState_def, blochState_def, re_trace_blochMatrix_mul_blochMatrix]
  simp only [dotProduct_smul, smul_dotProduct, smul_eq_mul]
  ring

/-- Every rank-one projector `ψ ψᴴ` of a unit vector `ψ : Fin 2 → ℂ` (`star ψ ⬝ᵥ ψ = 1`) equals
`blochState v` for a unit vector `v : Fin 3 → ℝ` on the Bloch sphere (`v ⬝ᵥ v = 1`). -/
theorem exists_blochState_of_rankOne {ψ : Fin 2 → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) :
    ∃ v : Fin 3 → ℝ, v ⬝ᵥ v = 1 ∧ Matrix.vecMulVec ψ (star ψ) = blochState v := by
  let ρ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.vecMulVec ψ (star ψ)
  have hρ_herm : ρ.IsHermitian := by
    ext i j
    simp [ρ, vecMulVec_apply, mul_comm]
  have hρ_tr : ρ.trace = 1 := by
    simpa [ρ, trace_fin_two, vecMulVec_apply, dotProduct, Fin.sum_univ_two, mul_comm] using hψ
  have hρ_idem : ρ * ρ = ρ := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    simp only [ρ, vecMulVec_apply]
    calc
      ψ i * star (ψ 0) * (ψ 0 * star (ψ j)) + ψ i * star (ψ 1) * (ψ 1 * star (ψ j))
          = ψ i * (star (ψ 0) * ψ 0 + star (ψ 1) * ψ 1) * star (ψ j) := by ring
      _ = ψ i * (star ψ ⬝ᵥ ψ) * star (ψ j) := by
          simp only [dotProduct, Fin.sum_univ_two, Pi.star_apply]
      _ = ψ i * star (ψ j) := by rw [hψ, mul_one]
  obtain ⟨a₀, v, hv⟩ := exists_blochMatrix_of_isHermitian hρ_herm
  have ha₀ : a₀ = 1 / 2 := by
    have htr : (blochMatrix a₀ v).trace = ρ.trace := congrArg Matrix.trace hv
    rw [trace_blochMatrix, hρ_tr] at htr
    have hre := congrArg Complex.re htr
    simp only [mul_re, re_ofNat, ofReal_re, im_ofNat, ofReal_im, mul_zero, sub_zero, one_re]
      at hre
    linarith
  subst ha₀
  refine ⟨(2 : ℝ) • v, ?_, ?_⟩
  · have hstate : blochState ((2 : ℝ) • v) = ρ := by
      simpa [blochState_def, smul_smul] using hv
    rw [← blochState_mul_self_eq_self_iff, hstate, hρ_idem]
  · simpa [blochState_def, smul_smul] using hv.symm

/-- Every Bloch state `blochState v` with unit Bloch vector `v ⬝ᵥ v = 1` is the rank-one projector
`ψ ψᴴ` of a unit vector `ψ : Fin 2 → ℂ` (`star ψ ⬝ᵥ ψ = 1`). -/
theorem exists_rankOne_of_blochState {v : Fin 3 → ℝ} (hv : v ⬝ᵥ v = 1) :
    ∃ ψ : Fin 2 → ℂ, star ψ ⬝ᵥ ψ = 1 ∧ Matrix.vecMulVec ψ (star ψ) = blochState v := by
  have hv_sum : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1 := by
    simpa [dotProduct, Fin.sum_univ_three, sq] using hv
  by_cases hv2 : v 2 = -1
  · have hv0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
    have hv1 : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
    refine ⟨![0, 1], by simp [dotProduct, Fin.sum_univ_two], ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [blochState_def, blochMatrix_apply, Matrix.vecMulVec_apply, hv0, hv1, hv2]
    norm_num
  · have hv2_sq : v 2 ^ 2 ≤ 1 ^ 2 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
    have hv2_ge : -1 ≤ v 2 := (abs_le_of_sq_le_sq' hv2_sq zero_le_one).1
    have hpos : 0 < 1 + v 2 := lt_of_le_of_ne (by linarith) (fun h => hv2 (by linarith))
    let r : ℝ := Real.sqrt ((1 + v 2) / 2)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr (by linarith)
    have hr_sq : r ^ 2 = (1 + v 2) / 2 := Real.sq_sqrt (by linarith)
    have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
    have hrC_sq : (r : ℂ) ^ 2 = ((1 + v 2 : ℝ) : ℂ) / 2 := by
      rw [← Complex.ofReal_pow, hr_sq, Complex.ofReal_div, Complex.ofReal_ofNat]
    let ψ : Fin 2 → ℂ := ![(r : ℂ), ((v 0 : ℂ) + (v 1 : ℂ) * Complex.I) / (2 * (r : ℂ))]
    have hψ1_star : star (ψ 1) = ((v 0 : ℂ) - (v 1 : ℂ) * Complex.I) / (2 * (r : ℂ)) := by
      simp [ψ, sub_eq_add_neg]
    have h11 : ψ 1 * star (ψ 1) = ((1 - v 2 : ℝ) : ℂ) / 2 := by
      rw [hψ1_star]
      dsimp only [ψ]
      rw [Matrix.cons_val_one, Matrix.cons_val_zero]
      have hv_sumC : (v 0 : ℂ) ^ 2 + (v 1 : ℂ) ^ 2 + (v 2 : ℂ) ^ 2 = 1 := by
        exact_mod_cast hv_sum
      have hnum : ((v 0 : ℂ) + (v 1 : ℂ) * Complex.I) *
          ((v 0 : ℂ) - (v 1 : ℂ) * Complex.I) = ((1 - v 2 ^ 2 : ℝ) : ℂ) := by
        push_cast
        linear_combination -(v 1 : ℂ) ^ 2 * Complex.I_sq + hv_sumC
      have hden : (2 * (r : ℂ)) * (2 * (r : ℂ)) = 2 * ((1 + v 2 : ℝ) : ℂ) := by
        calc
          (2 * (r : ℂ)) * (2 * (r : ℂ)) = 4 * (r : ℂ) ^ 2 := by ring
          _ = 4 * (((1 + v 2 : ℝ) : ℂ) / 2) := by rw [hrC_sq]
          _ = 2 * ((1 + v 2 : ℝ) : ℂ) := by ring
      have h1v2 : ((1 + v 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
      rw [div_mul_div_comm, hnum, hden]
      field_simp [h1v2]
      push_cast
      ring
    refine ⟨ψ, ?_, ?_⟩
    · simp only [dotProduct, Fin.sum_univ_two, Pi.star_apply]
      rw [mul_comm (star (ψ 0)) (ψ 0), mul_comm (star (ψ 1)) (ψ 1)]
      have h00 : ψ 0 * star (ψ 0) = ((1 + v 2 : ℝ) : ℂ) / 2 := by
        simp [ψ, ← sq, hrC_sq]
      rw [h00, h11]
      push_cast
      ring
    · ext i j
      fin_cases i <;> fin_cases j
      · simp [Matrix.vecMulVec_apply, ψ, ← sq, hrC_sq, blochState_def, blochMatrix_apply]
        ring
      · change ψ 0 * star (ψ 1) = (blochState v) 0 1
        rw [hψ1_star]
        simp only [ψ, Matrix.cons_val_zero, blochState_def, blochMatrix_apply, Matrix.of_apply,
          Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul]
        field_simp [hrC]
        push_cast
        ring
      · change ψ 1 * star (ψ 0) = (blochState v) 1 0
        simp only [ψ, Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.star_def,
          Complex.conj_ofReal, blochState_def, blochMatrix_apply, Matrix.of_apply, Pi.smul_apply,
          smul_eq_mul]
        field_simp [hrC]
        push_cast
        ring
      · change ψ 1 * star (ψ 1) = (blochState v) 1 1
        rw [h11]
        simp [blochState_def, blochMatrix_apply]
        ring

/-- Squared inner-product overlap between unit vectors `ψ₁, ψ₂` representing `blochState u₁` and
`blochState u₂` equals `(1 + u₁ ⬝ᵥ u₂) / 2`. -/
theorem norm_sq_dotProduct_eq_re_trace_blochState
    {ψ₁ ψ₂ : Fin 2 → ℂ} {u₁ u₂ : Fin 3 → ℝ}
    (h1 : Matrix.vecMulVec ψ₁ (star ψ₁) = blochState u₁)
    (h2 : Matrix.vecMulVec ψ₂ (star ψ₂) = blochState u₂) :
    ‖star ψ₁ ⬝ᵥ ψ₂‖ ^ 2 = (1 + u₁ ⬝ᵥ u₂) / 2 := by
  rw [← re_trace_blochState_mul, ← h1, ← h2]
  have htr : (Matrix.vecMulVec ψ₁ (star ψ₁) * Matrix.vecMulVec ψ₂ (star ψ₂)).trace =
      (star ψ₁ ⬝ᵥ ψ₂) * star (star ψ₁ ⬝ᵥ ψ₂) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
      dotProduct, Pi.star_apply, star_sum, star_mul', star_star, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [htr, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

/-! ### 4. Concrete qubit Bloch-ball witnesses -/

/-- The maximally mixed qubit state `blochState 0 = (1 / 2) I` is positive semidefinite and strictly
interior to the Bloch ball (not idempotent). -/
theorem posSemidef_blochState_zero :
    (blochState 0).PosSemidef ∧ blochState 0 * blochState 0 ≠ blochState 0 := by
  refine ⟨(posSemidef_blochState_iff 0).mpr (by simp), ?_⟩
  rw [ne_eq, blochState_mul_self_eq_self_iff]
  simp

/-- The computational basis state `|0⟩⟨0|` corresponds to the north pole `![0, 0, 1]` on the
Bloch sphere. -/
theorem blochState_northPole_eq_vecMulVec :
    blochState ![0, 0, 1] = Matrix.vecMulVec ![1, 0] (star ![1, 0]) ∧
      (blochState ![0, 0, 1]).PosSemidef := by
  refine ⟨?_, (posSemidef_blochState_iff ![0, 0, 1]).mpr
    (by simp [dotProduct, Fin.sum_univ_three])⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [blochState_def, blochMatrix_apply, vecMulVec_apply];
    norm_num

end QuantumInformation
