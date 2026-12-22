module

public import PaperLib.InformationTheory.UnitaryDesign.HaarSphereMoment
public import PaperLib.InformationTheory.UnitaryDesign.HaarTwirl
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.RepresentationTheory.ClassicalGroups.Rational
import TauCeti.RepresentationTheory.ClassicalGroups.Unitary.Trick
import TauCeti.RepresentationTheory.Symmetric.TensorAction.GeneralLinear

/-!
# Unitary Gram Matrix, Weingarten Calculus, and `k`-Fold Haar Twirling

Unitary Weingarten calculus on `Equiv.Perm (Fin k)` for arbitrary finite-dimensional complex
Hilbert spaces `d → ℂ`: the permutation Gram matrix `G(σ, π) = |d|^{c(σ⁻¹ π)}`, its inverse
`Wg = G⁻¹` and Weingarten function `Wg(π) = Wg(1, π)`, Neumann-series invertibility and explicit
`ℓ¹` bounds controlled by the defect `η = k! · symSubspaceDim |d| k / |d|^k - 1`, and the exact
`k`-fold Haar unitary Weingarten twirling identity via Weyl's unitarian trick and Schur--Weyl
duality.

## Main declarations
* `Matrix.unitaryGramMatrix`, `Matrix.weingartenMatrix`, `Matrix.weingartenFn`: unitary Gram
  matrix, Weingarten matrix, and Weingarten function, with trace identification against
  `Matrix.replicaPerm`, symmetry, Hermiticity, translation invariance, and class-function
  invariance.
* `Matrix.weingartenDefect`, `Matrix.isUnit_det_unitaryGramMatrix_of_lt_two`,
  `Matrix.norm_weingartenFn_one_sub_inv_pow_le`, `Matrix.sum_norm_weingartenFn_ne_one_le`,
  `Matrix.weingartenDefect_le_exp_sub_one`, `Matrix.weingartenDefect_le`,
  `Matrix.weingartenDefect_le_half`,
  `Matrix.norm_weingartenFn_one_sub_inv_pow_le_of_four_mul_choose_le`,
  `Matrix.sum_norm_weingartenFn_ne_one_le_of_four_mul_choose_le`,
  `Matrix.sum_norm_weingartenFn_ne_one_le_two_mul_sq`: Neumann-series invertibility when `η < 1`,
  sharp diagonal and off-diagonal `ℓ¹` bounds, and explicit bounds in `Nat.choose k 2 / |d|`.
* `Matrix.commute_forall_unitaryGroup_piKronecker_iff`,
  `Matrix.commute_haarTensorTwirl_unitary_piKronecker`,
  `Matrix.trace_haarTensorTwirl_mul_replicaPerm_conjTranspose`,
  `Matrix.haarTensorTwirl_eq_sum_weingarten`, `Matrix.haarTensorTwirl_eq_sum_weingarten_of_lt_two`,
  `Matrix.trace_mul_haarTensorTwirl_eq_sum_weingarten`: unitary Schur--Weyl commutant and exact
  `k`-fold Haar unitary Weingarten twirling and trace formulas.
* `Matrix.weingarten_fin_three_two_witness`: concrete `d = Fin 3, k = 2` witness
  (`Wg(1) = 1 / 8`, `Wg(swap 0 1) = -1 / 24`, `IsUnit det`).

## References

* Wai-Keong Mok, Tobias Haug, Wen Wei Ho, John Preskill, *Nature is stingy: Universality of
  Scrooge ensembles in quantum many-body systems*, arXiv:2601.00266 (2026) (source licensed
  under CC BY 4.0).
-/

public section
noncomputable section

open MeasureTheory
open scoped Matrix ComplexOrder

namespace Matrix

/-! ### 1. Unitary Gram matrix and Weingarten matrix -/

section GramWeingarten
variable (d : Type*) [Fintype d]

/-- The `k`-th unitary permutation Gram matrix `G(σ, π) = |d|^{orbitCount (σ⁻¹ * π)}`. -/
def unitaryGramMatrix (k : ℕ) : Matrix (Equiv.Perm (Fin k)) (Equiv.Perm (Fin k)) ℂ :=
  Matrix.of fun σ π ↦ (Fintype.card d : ℂ) ^ TauCeti.orbitCount (σ⁻¹ * π)

/-- Definitional expansion of `Matrix.unitaryGramMatrix`. -/
theorem unitaryGramMatrix_def (k : ℕ) :
    unitaryGramMatrix d k =
      Matrix.of fun σ π ↦ (Fintype.card d : ℂ) ^ TauCeti.orbitCount (σ⁻¹ * π) := by rfl

/-- Entrywise evaluation of `Matrix.unitaryGramMatrix`. -/
@[simp, grind =] theorem unitaryGramMatrix_apply (k : ℕ) (σ π : Equiv.Perm (Fin k)) :
    unitaryGramMatrix d k σ π = (Fintype.card d : ℂ) ^ TauCeti.orbitCount (σ⁻¹ * π) := by rfl

/-- The `k`-th unitary Weingarten matrix `(unitaryGramMatrix d k)⁻¹`. -/
def weingartenMatrix (k : ℕ) : Matrix (Equiv.Perm (Fin k)) (Equiv.Perm (Fin k)) ℂ :=
  (unitaryGramMatrix d k)⁻¹

/-- Definitional expansion of `Matrix.weingartenMatrix`. -/
theorem weingartenMatrix_def (k : ℕ) :
    weingartenMatrix d k = (unitaryGramMatrix d k)⁻¹ := by rfl

/-- The unitary Weingarten function `Wg_d(π) = weingartenMatrix d k 1 π`. -/
def weingartenFn (k : ℕ) (π : Equiv.Perm (Fin k)) : ℂ := weingartenMatrix d k 1 π

/-- Definitional expansion of `Matrix.weingartenFn`. -/
theorem weingartenFn_def (k : ℕ) (π : Equiv.Perm (Fin k)) :
    weingartenFn d k π = weingartenMatrix d k 1 π := by rfl

variable {d}

/-- Each entry of `unitaryGramMatrix d k` equals `Tr((replicaPerm σ)ᴴ * replicaPerm π)`. -/
theorem unitaryGramMatrix_eq_trace_replicaPerm [DecidableEq d] {k : ℕ}
    (σ π : Equiv.Perm (Fin k)) :
    unitaryGramMatrix d k σ π = ((replicaPerm (d := d) σ)ᴴ * replicaPerm (d := d) π).trace := by
  rw [conjTranspose_replicaPerm, replicaPerm_mul, trace_replicaPerm_eq_card_pow_orbitCount,
    unitaryGramMatrix_apply]

/-- The unitary Gram matrix is symmetric entrywise. -/
theorem unitaryGramMatrix_symm {k : ℕ} (σ π : Equiv.Perm (Fin k)) :
    unitaryGramMatrix d k π σ = unitaryGramMatrix d k σ π := by
  rw [unitaryGramMatrix_apply, unitaryGramMatrix_apply,
    show π⁻¹ * σ = (σ⁻¹ * π)⁻¹ by group, Equiv.Perm.orbitCount_inv]

/-- The transpose of `unitaryGramMatrix d k` equals itself. -/
theorem unitaryGramMatrix_transpose (k : ℕ) :
    (unitaryGramMatrix d k)ᵀ = unitaryGramMatrix d k := by
  ext σ π; exact unitaryGramMatrix_symm σ π

/-- The conjugate transpose of `unitaryGramMatrix d k` equals itself. -/
@[simp] theorem conjTranspose_unitaryGramMatrix (k : ℕ) :
    (unitaryGramMatrix d k)ᴴ = unitaryGramMatrix d k := by
  ext σ π
  simp only [conjTranspose_apply, unitaryGramMatrix_apply, star_pow, RCLike.star_def, map_natCast]
  rw [show π⁻¹ * σ = (σ⁻¹ * π)⁻¹ by group, Equiv.Perm.orbitCount_inv]

/-- The unitary Gram matrix is Hermitian. -/
theorem isHermitian_unitaryGramMatrix (k : ℕ) : (unitaryGramMatrix d k).IsHermitian :=
  conjTranspose_unitaryGramMatrix k

/-- Left translation invariance of `unitaryGramMatrix d k`. -/
theorem unitaryGramMatrix_mul_left {k : ℕ} (τ σ π : Equiv.Perm (Fin k)) :
    unitaryGramMatrix d k (τ * σ) (τ * π) = unitaryGramMatrix d k σ π := by
  rw [unitaryGramMatrix_apply, unitaryGramMatrix_apply, show (τ * σ)⁻¹ * (τ * π) = σ⁻¹ * π by group]

/-- Right translation invariance of `unitaryGramMatrix d k`. -/
theorem unitaryGramMatrix_mul_right {k : ℕ} (τ σ π : Equiv.Perm (Fin k)) :
    unitaryGramMatrix d k (σ * τ) (π * τ) = unitaryGramMatrix d k σ π := by
  rw [unitaryGramMatrix_apply, unitaryGramMatrix_apply,
    show (σ * τ)⁻¹ * (π * τ) = τ⁻¹ * (σ⁻¹ * π) * τ⁻¹⁻¹ by group, TauCeti.orbitCount_conj]

/-- Every diagonal entry of `unitaryGramMatrix d k` equals `|d| ^ k`. -/
theorem unitaryGramMatrix_apply_self {k : ℕ} (σ : Equiv.Perm (Fin k)) :
    unitaryGramMatrix d k σ σ = (Fintype.card d : ℂ) ^ k := by
  rw [unitaryGramMatrix_apply, inv_mul_cancel, TauCeti.orbitCount_one, Nat.card_eq_fintype_card,
    Fintype.card_fin]

/-- Right inverse identity `unitaryGramMatrix d k * weingartenMatrix d k = 1`. -/
theorem unitaryGramMatrix_mul_weingartenMatrix {k : ℕ} (h : IsUnit (unitaryGramMatrix d k).det) :
    unitaryGramMatrix d k * weingartenMatrix d k = 1 :=
  Matrix.mul_nonsing_inv (unitaryGramMatrix d k) h

/-- Left inverse identity `weingartenMatrix d k * unitaryGramMatrix d k = 1`. -/
theorem weingartenMatrix_mul_unitaryGramMatrix {k : ℕ} (h : IsUnit (unitaryGramMatrix d k).det) :
    weingartenMatrix d k * unitaryGramMatrix d k = 1 :=
  Matrix.nonsing_inv_mul (unitaryGramMatrix d k) h

private lemma eq_weingartenMatrix_of_mul_eq_one {k : ℕ} (h : IsUnit (unitaryGramMatrix d k).det)
    {W : Matrix (Equiv.Perm (Fin k)) (Equiv.Perm (Fin k)) ℂ}
    (hGW : unitaryGramMatrix d k * W = 1) : W = weingartenMatrix d k := by
  calc W = (weingartenMatrix d k * unitaryGramMatrix d k) * W := by
          rw [weingartenMatrix_mul_unitaryGramMatrix h, Matrix.one_mul]
    _ = weingartenMatrix d k * (unitaryGramMatrix d k * W) := Matrix.mul_assoc _ _ _
    _ = weingartenMatrix d k := by rw [hGW, Matrix.mul_one]

private lemma weingartenMatrix_submatrix_eq {k : ℕ} (h : IsUnit (unitaryGramMatrix d k).det)
    (e : Equiv.Perm (Fin k) ≃ Equiv.Perm (Fin k))
    (he : ∀ α β, unitaryGramMatrix d k (e α) (e β) = unitaryGramMatrix d k α β)
    (σ π : Equiv.Perm (Fin k)) :
    weingartenMatrix d k (e σ) (e π) = weingartenMatrix d k σ π := by
  have hGW' : unitaryGramMatrix d k * (weingartenMatrix d k).submatrix e e = 1 := by
    ext α β
    simp only [Matrix.mul_apply, submatrix_apply]
    have hsum : ∑ ρ, unitaryGramMatrix d k α ρ * weingartenMatrix d k (e ρ) (e β) =
        ∑ ρ, unitaryGramMatrix d k (e α) (e ρ) * weingartenMatrix d k (e ρ) (e β) :=
      Finset.sum_congr rfl fun ρ _ ↦ by rw [he α ρ]
    rw [hsum, Equiv.sum_comp e
      (fun ρ ↦ unitaryGramMatrix d k (e α) ρ * weingartenMatrix d k ρ (e β))]
    have h1 := congrFun (congrFun (unitaryGramMatrix_mul_weingartenMatrix h) (e α)) (e β)
    simpa [Matrix.mul_apply, Matrix.one_apply] using h1
  exact congrFun (congrFun (eq_weingartenMatrix_of_mul_eq_one h hGW') σ) π

/-- Left translation invariance of `weingartenMatrix d k` when the Gram matrix is invertible. -/
theorem weingartenMatrix_mul_left {k : ℕ} (h : IsUnit (unitaryGramMatrix d k).det)
    (τ σ π : Equiv.Perm (Fin k)) :
    weingartenMatrix d k (τ * σ) (τ * π) = weingartenMatrix d k σ π :=
  weingartenMatrix_submatrix_eq h (Equiv.mulLeft τ) (fun α β ↦ unitaryGramMatrix_mul_left τ α β) σ π

/-- Right translation invariance of `weingartenMatrix d k` when the Gram matrix is invertible. -/
theorem weingartenMatrix_mul_right {k : ℕ} (h : IsUnit (unitaryGramMatrix d k).det)
    (τ σ π : Equiv.Perm (Fin k)) :
    weingartenMatrix d k (σ * τ) (π * τ) = weingartenMatrix d k σ π :=
  weingartenMatrix_submatrix_eq h (Equiv.mulRight τ)
    (fun α β ↦ unitaryGramMatrix_mul_right τ α β) σ π

/-- Whenever the Gram matrix is invertible, `weingartenMatrix d k σ π = weingartenFn d k (σ⁻¹ * π)`.
-/
theorem weingartenMatrix_eq_weingartenFn {k : ℕ} (h : IsUnit (unitaryGramMatrix d k).det)
    (σ π : Equiv.Perm (Fin k)) :
    weingartenMatrix d k σ π = weingartenFn d k (σ⁻¹ * π) := by
  rw [weingartenFn_def, ← weingartenMatrix_mul_left h σ⁻¹ σ π, inv_mul_cancel]

/-- Whenever the Gram matrix is invertible, `weingartenMatrix d k` is symmetric. -/
theorem weingartenMatrix_transpose {k : ℕ} (h : IsUnit (unitaryGramMatrix d k).det) :
    (weingartenMatrix d k)ᵀ = weingartenMatrix d k :=
  eq_weingartenMatrix_of_mul_eq_one h <| by
    rw [← unitaryGramMatrix_transpose, ← Matrix.transpose_mul,
      weingartenMatrix_mul_unitaryGramMatrix h, Matrix.transpose_one]

/-- Whenever the Gram matrix is invertible, `weingartenMatrix d k` equals its conjugate transpose.
-/
theorem conjTranspose_weingartenMatrix {k : ℕ} (h : IsUnit (unitaryGramMatrix d k).det) :
    (weingartenMatrix d k)ᴴ = weingartenMatrix d k :=
  eq_weingartenMatrix_of_mul_eq_one h <| by
    rw [← conjTranspose_unitaryGramMatrix, ← Matrix.conjTranspose_mul,
      weingartenMatrix_mul_unitaryGramMatrix h, Matrix.conjTranspose_one]

/-- Whenever the Gram matrix is invertible, `weingartenMatrix d k` is Hermitian. -/
theorem isHermitian_weingartenMatrix {k : ℕ} (h : IsUnit (unitaryGramMatrix d k).det) :
    (weingartenMatrix d k).IsHermitian :=
  conjTranspose_weingartenMatrix h

/-- The Weingarten function is invariant under permutation inversion. -/
theorem weingartenFn_inv {k : ℕ} (h : IsUnit (unitaryGramMatrix d k).det) (π : Equiv.Perm (Fin k)) :
    weingartenFn d k π⁻¹ = weingartenFn d k π := by
  calc weingartenFn d k π⁻¹
      = weingartenMatrix d k (π * 1) (π * π⁻¹) := (weingartenMatrix_mul_left h π 1 π⁻¹).symm
    _ = (weingartenMatrix d k)ᵀ 1 π := by simp
    _ = weingartenFn d k π := by rw [weingartenMatrix_transpose h]; rfl

/-- The Weingarten function is a class function on `Equiv.Perm (Fin k)`. -/
theorem weingartenFn_conj {k : ℕ} (h : IsUnit (unitaryGramMatrix d k).det)
    (τ π : Equiv.Perm (Fin k)) :
    weingartenFn d k (τ * π * τ⁻¹) = weingartenFn d k π := by
  calc weingartenFn d k (τ * π * τ⁻¹)
      = weingartenMatrix d k (τ * 1 * τ⁻¹) (τ * π * τ⁻¹) := by simp [weingartenFn_def]
    _ = weingartenMatrix d k (τ * 1) (τ * π) := weingartenMatrix_mul_right h τ⁻¹ (τ * 1) (τ * π)
    _ = weingartenFn d k π := weingartenMatrix_mul_left h τ 1 π
end GramWeingarten

/-! ### 2. Neumann-series invertibility and explicit `ℓ¹` Weingarten bounds -/

section WeingartenDefect
/-- Off-diagonal `ℓ¹` defect `η(D, k) = k! · symSubspaceDim D k / D^k - 1` of `D^{-k} G`. -/
def weingartenDefect (D k : ℕ) : ℝ :=
  ((Nat.factorial k * symSubspaceDim D k : ℝ) / (D : ℝ) ^ k) - 1

/-- Definitional expansion of `Matrix.weingartenDefect`. -/
theorem weingartenDefect_def (D k : ℕ) :
    weingartenDefect D k = ((Nat.factorial k * symSubspaceDim D k : ℝ) / (D : ℝ) ^ k) - 1 := by
  rfl

/-- For `0 < D`, `weingartenDefect D k` is nonnegative. -/
theorem weingartenDefect_nonneg {D : ℕ} (hD : 0 < D) (k : ℕ) : 0 ≤ weingartenDefect D k := by
  rw [weingartenDefect_def, sub_nonneg, one_le_div (pow_pos (Nat.cast_pos.mpr hD) k)]
  exact_mod_cast pow_le_factorial_mul_symSubspaceDim D k

/-- For `0 < D`, `weingartenDefect D k < 1` is equivalent to `k! · symSubspaceDim D k < 2 D^k`. -/
theorem weingartenDefect_lt_one_iff {D : ℕ} (hD : 0 < D) (k : ℕ) :
    weingartenDefect D k < 1 ↔ (Nat.factorial k * symSubspaceDim D k : ℝ) < 2 * (D : ℝ) ^ k := by
  rw [weingartenDefect_def, sub_lt_iff_lt_add, one_add_one_eq_two,
    div_lt_iff₀ (pow_pos (Nat.cast_pos.mpr hD) k)]
end WeingartenDefect

section NeumannBounds
open scoped Matrix.Norms.Operator NNReal

private def weingartenErr (d : Type*) [Fintype d] (k : ℕ) :
    Matrix (Equiv.Perm (Fin k)) (Equiv.Perm (Fin k)) ℂ :=
  Matrix.of fun σ π ↦
    if σ = π then 0 else (Fintype.card d : ℂ) ^ TauCeti.orbitCount (σ⁻¹ * π) /
      (Fintype.card d : ℂ) ^ k

variable {d : Type*} [Fintype d] [Nonempty d]

private lemma unitaryGramMatrix_eq_smul_one_add (k : ℕ) :
    unitaryGramMatrix d k = ((Fintype.card d : ℂ) ^ k) • (1 + weingartenErr d k) := by
  have hpow : (Fintype.card d : ℂ) ^ k ≠ 0 :=
    pow_ne_zero k (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  ext σ π
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, weingartenErr, Matrix.of_apply,
    smul_eq_mul]
  by_cases h : σ = π
  · subst h; simp
  · simp [h, mul_div_cancel₀ _ hpow]

private lemma sum_norm_weingartenErr_row (k : ℕ) (σ : Equiv.Perm (Fin k)) :
    ∑ π : Equiv.Perm (Fin k), ‖weingartenErr d k σ π‖ = weingartenDefect (Fintype.card d) k := by
  have hpow : (Fintype.card d : ℝ) ^ k ≠ 0 :=
    pow_ne_zero k (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  have hdiag : (Fintype.card d : ℝ) ^ TauCeti.orbitCount (σ⁻¹ * σ) /
      (Fintype.card d : ℝ) ^ k = 1 := by
    rw [inv_mul_cancel, TauCeti.orbitCount_one, Nat.card_eq_fintype_card, Fintype.card_fin,
      div_self hpow]
  have hoff : ∑ π ∈ Finset.univ.erase σ, ‖weingartenErr d k σ π‖ =
      ∑ π ∈ Finset.univ.erase σ,
        (Fintype.card d : ℝ) ^ TauCeti.orbitCount (σ⁻¹ * π) / (Fintype.card d : ℝ) ^ k :=
    Finset.sum_congr rfl fun π hπ ↦ by
      have hne : σ ≠ π := (Finset.mem_erase.mp hπ).1.symm
      simp [weingartenErr, hne]
  have hsplit : ∑ π : Equiv.Perm (Fin k), ‖weingartenErr d k σ π‖ + 1 =
      (∑ π : Equiv.Perm (Fin k), (Fintype.card d : ℝ) ^ TauCeti.orbitCount (σ⁻¹ * π)) /
        (Fintype.card d : ℝ) ^ k := by
    rw [Finset.sum_div, ← Finset.add_sum_erase _ _ (Finset.mem_univ σ),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ σ), hoff, hdiag]
    simp [weingartenErr, add_comm]
  have htot : ∑ π : Equiv.Perm (Fin k), (Fintype.card d : ℝ) ^ TauCeti.orbitCount (σ⁻¹ * π) =
      (Nat.factorial k * symSubspaceDim (Fintype.card d) k : ℝ) := by
    calc ∑ π : Equiv.Perm (Fin k), (Fintype.card d : ℝ) ^ TauCeti.orbitCount (σ⁻¹ * π)
        = ∑ ρ : Equiv.Perm (Fin k), (Fintype.card d : ℝ) ^ TauCeti.orbitCount ρ :=
            Equiv.sum_comp (Equiv.mulLeft σ⁻¹)
              (fun ρ ↦ (Fintype.card d : ℝ) ^ TauCeti.orbitCount ρ)
      _ = (Nat.factorial k * symSubspaceDim (Fintype.card d) k : ℝ) := by
            rw [sum_perm_real_pow_orbitCount]; push_cast; rfl
  rw [htot] at hsplit; rw [weingartenDefect_def]; linarith

private lemma linfty_opNorm_weingartenErr (k : ℕ) :
    ‖weingartenErr d k‖ = weingartenDefect (Fintype.card d) k := by
  rw [Matrix.linfty_opNorm_def]
  let η0 : ℝ≥0 := ⟨weingartenDefect (Fintype.card d) k, weingartenDefect_nonneg Fintype.card_pos k⟩
  have hrow (σ : Equiv.Perm (Fin k)) : (∑ π : Equiv.Perm (Fin k), ‖weingartenErr d k σ π‖₊) = η0 :=
    NNReal.eq <| by
      rw [NNReal.coe_sum]
      exact sum_norm_weingartenErr_row (d := d) k σ
  simp_rw [hrow, Finset.sup_const Finset.univ_nonempty]; rfl

private lemma neumann_weingarten_inv {k : ℕ} (hη : weingartenDefect (Fintype.card d) k < 1) :
    IsUnit (unitaryGramMatrix d k).det ∧
      ∃ B : Matrix (Equiv.Perm (Fin k)) (Equiv.Perm (Fin k)) ℂ,
        (1 + weingartenErr d k) * B = 1 ∧
        weingartenMatrix d k = ((Fintype.card d : ℂ) ^ k)⁻¹ • B ∧
        ‖B‖ ≤ (1 - weingartenDefect (Fintype.card d) k)⁻¹ := by
  let E := weingartenErr d k
  have : CompleteSpace (Matrix (Equiv.Perm (Fin k)) (Equiv.Perm (Fin k)) ℂ) :=
    FiniteDimensional.completeSpace ℂ _
  have hEnorm : ‖-E‖ < 1 := by rw [norm_neg, linfty_opNorm_weingartenErr]; exact hη
  let u := Units.oneSub (-E) hEnorm
  have hu : (u : Matrix (Equiv.Perm (Fin k)) (Equiv.Perm (Fin k)) ℂ) = 1 + E := by
    simp [u, sub_neg_eq_add]
  have hpow : (Fintype.card d : ℂ) ^ k ≠ 0 :=
    pow_ne_zero k (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  have hdet_G : IsUnit (unitaryGramMatrix d k).det := by
    rw [unitaryGramMatrix_eq_smul_one_add, Matrix.det_smul]
    exact (IsUnit.mk0 _ (pow_ne_zero _ hpow)).mul
      ((Matrix.isUnit_iff_isUnit_det _).mp (hu ▸ u.isUnit))
  have hmul : (1 + E) * (↑u⁻¹ : Matrix (Equiv.Perm (Fin k)) (Equiv.Perm (Fin k)) ℂ) = 1 := by
    simpa [hu] using u.val_inv
  have hWg : weingartenMatrix d k =
      ((Fintype.card d : ℂ) ^ k)⁻¹ • (↑u⁻¹ : Matrix (Equiv.Perm (Fin k)) (Equiv.Perm (Fin k)) ℂ) :=
    (eq_weingartenMatrix_of_mul_eq_one hdet_G <| by
      rw [unitaryGramMatrix_eq_smul_one_add, smul_mul_smul_comm, mul_inv_cancel₀ hpow, one_smul]
      exact hmul).symm
  have hBnorm : ‖(↑u⁻¹ : Matrix (Equiv.Perm (Fin k)) (Equiv.Perm (Fin k)) ℂ)‖ ≤
      (1 - weingartenDefect (Fintype.card d) k)⁻¹ := by
    have hts := tsum_geometric_le_of_norm_lt_one (-E) hEnorm
    rw [norm_one, sub_self, zero_add, norm_neg, linfty_opNorm_weingartenErr] at hts
    exact hts
  exact ⟨hdet_G, ↑u⁻¹, hmul, hWg, hBnorm⟩

/-- **Neumann-series invertibility of the unitary Gram matrix:** whenever
`k! · symSubspaceDim |d| k < 2 |d|^k` on a nonempty finite type `d`, `unitaryGramMatrix d k` is
invertible (`IsUnit (unitaryGramMatrix d k).det`). -/
theorem isUnit_det_unitaryGramMatrix_of_lt_two {k : ℕ}
    (h : (Nat.factorial k * symSubspaceDim (Fintype.card d) k : ℝ) <
      2 * (Fintype.card d : ℝ) ^ k) :
    IsUnit (unitaryGramMatrix d k).det :=
  (neumann_weingarten_inv ((weingartenDefect_lt_one_iff Fintype.card_pos k).mpr h)).1

/-- **Diagonal Weingarten error bound:** when `η = weingartenDefect |d| k < 1`,
`‖Wg_d(1) - |d|^{-k}‖ ≤ |d|^{-k} · η^2 / (1 - η)`. -/
theorem norm_weingartenFn_one_sub_inv_pow_le {k : ℕ}
    (hη : weingartenDefect (Fintype.card d) k < 1) :
    ‖weingartenFn d k 1 - ((Fintype.card d : ℂ) ^ k)⁻¹‖ ≤
      ((Fintype.card d : ℝ) ^ k)⁻¹ *
        (weingartenDefect (Fintype.card d) k ^ 2 / (1 - weingartenDefect (Fintype.card d) k)) := by
  obtain ⟨_, B, hmul, hWg, hBnorm⟩ := neumann_weingarten_inv (d := d) hη
  let E := weingartenErr d k
  have hEB : E * B = 1 - B := eq_sub_of_add_eq' (by simpa [add_mul, Matrix.one_mul] using hmul)
  have hE2B : B - 1 + E = E * (E * B) := by rw [hEB, mul_sub, Matrix.mul_one, hEB]; abel
  have hdiag : B 1 1 - 1 = (E * (E * B)) 1 1 := by
    simpa [E, weingartenErr] using congrFun (congrFun hE2B 1) 1
  have hnn := weingartenDefect_nonneg (Fintype.card_pos (α := d)) k
  have hB11 : ‖B 1 1 - 1‖ ≤
      weingartenDefect (Fintype.card d) k ^ 2 / (1 - weingartenDefect (Fintype.card d) k) := by
    rw [hdiag, sq, mul_div_assoc, div_eq_mul_inv]
    calc ‖(E * (E * B)) 1 1‖ ≤ ‖E * (E * B)‖ := Matrix.norm_apply_le_linfty_opNorm _ 1 1
      _ ≤ ‖E‖ * ‖E * B‖ := norm_mul_le _ _
      _ ≤ ‖E‖ * (‖E‖ * ‖B‖) := mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _)
      _ = weingartenDefect (Fintype.card d) k * (weingartenDefect (Fintype.card d) k * ‖B‖) := by
            simp only [E, linfty_opNorm_weingartenErr]
      _ ≤ weingartenDefect (Fintype.card d) k *
            (weingartenDefect (Fintype.card d) k * (1 - weingartenDefect (Fintype.card d) k)⁻¹) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hBnorm hnn) hnn
  have hval : weingartenFn d k 1 - ((Fintype.card d : ℂ) ^ k)⁻¹ =
      ((Fintype.card d : ℂ) ^ k)⁻¹ * (B 1 1 - 1) := by
    rw [weingartenFn_def, hWg, Matrix.smul_apply, smul_eq_mul]; ring
  rw [hval, norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left hB11 (inv_nonneg.mpr (pow_nonneg (Nat.cast_nonneg _) k))

/-- **Off-diagonal `ℓ¹` Weingarten sum bound:** when `η = weingartenDefect |d| k < 1`,
`∑_{π ≠ 1} ‖Wg_d(π)‖ ≤ |d|^{-k} · η / (1 - η)`. -/
theorem sum_norm_weingartenFn_ne_one_le {k : ℕ} (hη : weingartenDefect (Fintype.card d) k < 1) :
    ∑ π ∈ Finset.univ.erase (1 : Equiv.Perm (Fin k)), ‖weingartenFn d k π‖ ≤
      ((Fintype.card d : ℝ) ^ k)⁻¹ *
        (weingartenDefect (Fintype.card d) k / (1 - weingartenDefect (Fintype.card d) k)) := by
  obtain ⟨_, B, hmul, hWg, hBnorm⟩ := neumann_weingarten_inv (d := d) hη
  let E := weingartenErr d k
  have hEB : E * B = 1 - B := eq_sub_of_add_eq' (by simpa [add_mul, Matrix.one_mul] using hmul)
  have hterm : ∑ π ∈ Finset.univ.erase (1 : Equiv.Perm (Fin k)), ‖B 1 π‖ =
      ∑ π ∈ Finset.univ.erase (1 : Equiv.Perm (Fin k)), ‖(E * B) 1 π‖ :=
    Finset.sum_congr rfl fun π hπ ↦ by
      have hne : (1 : Equiv.Perm (Fin k)) ≠ π := (Finset.mem_erase.mp hπ).1.symm
      have he := congrFun (congrFun hEB 1) π
      simp only [Matrix.sub_apply, Matrix.one_apply, hne, ↓reduceIte, zero_sub] at he
      rw [he, norm_neg]
  have hle_op : ∑ π : Equiv.Perm (Fin k), ‖(E * B) 1 π‖ ≤ ‖E * B‖ := by
    rw [Matrix.linfty_opNorm_def]
    calc ∑ π : Equiv.Perm (Fin k), ‖(E * B) 1 π‖
        = ((∑ π : Equiv.Perm (Fin k), ‖(E * B) 1 π‖₊ : ℝ≥0) : ℝ) := by simp [NNReal.coe_sum]
      _ ≤ _ := NNReal.coe_le_coe.mpr
            (Finset.le_sup (f := fun σ ↦ ∑ π : Equiv.Perm (Fin k), ‖(E * B) σ π‖₊)
              (Finset.mem_univ (1 : Equiv.Perm (Fin k))))
  have hnn := weingartenDefect_nonneg (Fintype.card_pos (α := d)) k
  have hrow : ∑ π ∈ Finset.univ.erase (1 : Equiv.Perm (Fin k)), ‖B 1 π‖ ≤
      weingartenDefect (Fintype.card d) k / (1 - weingartenDefect (Fintype.card d) k) := by
    rw [div_eq_mul_inv]
    calc ∑ π ∈ Finset.univ.erase (1 : Equiv.Perm (Fin k)), ‖B 1 π‖
        = ∑ π ∈ Finset.univ.erase (1 : Equiv.Perm (Fin k)), ‖(E * B) 1 π‖ := hterm
      _ ≤ ∑ π : Equiv.Perm (Fin k), ‖(E * B) 1 π‖ :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦ norm_nonneg _
      _ ≤ ‖E * B‖ := hle_op
      _ ≤ ‖E‖ * ‖B‖ := norm_mul_le _ _
      _ = weingartenDefect (Fintype.card d) k * ‖B‖ := by rw [linfty_opNorm_weingartenErr]
      _ ≤ weingartenDefect (Fintype.card d) k * (1 - weingartenDefect (Fintype.card d) k)⁻¹ :=
            mul_le_mul_of_nonneg_left hBnorm hnn
  have hsum : ∑ π ∈ Finset.univ.erase (1 : Equiv.Perm (Fin k)), ‖weingartenFn d k π‖ =
      ((Fintype.card d : ℝ) ^ k)⁻¹ *
        ∑ π ∈ Finset.univ.erase (1 : Equiv.Perm (Fin k)), ‖B 1 π‖ := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun π _ ↦ ?_
    rw [weingartenFn_def, hWg, Matrix.smul_apply, smul_eq_mul, norm_mul, norm_inv, norm_pow,
      Complex.norm_natCast]
  rw [hsum]
  exact mul_le_mul_of_nonneg_left hrow (inv_nonneg.mpr (pow_nonneg (Nat.cast_nonneg _) k))
end NeumannBounds

section DefectBounds
/-- Exponential upper bound `weingartenDefect D k ≤ exp(choose k 2 / D) - 1` for all `0 < D`. -/
theorem weingartenDefect_le_exp_sub_one {D : ℕ} (hD : 0 < D) (k : ℕ) :
    weingartenDefect D k ≤ Real.exp ((Nat.choose k 2 : ℝ) / (D : ℝ)) - 1 := by
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hprod : (Nat.factorial k * symSubspaceDim D k : ℝ) / (D : ℝ) ^ k =
      ∏ j ∈ Finset.range k, (1 + (j : ℝ) / (D : ℝ)) := by
    have hc : ((Nat.factorial k * symSubspaceDim D k : ℕ) : ℝ) =
        ∏ j ∈ Finset.range k, ((D + j : ℕ) : ℝ) := by
      rw [factorial_mul_symSubspaceDim D k, Nat.cast_prod]
    have hfac : (Nat.factorial k * symSubspaceDim D k : ℝ) =
        ∏ j ∈ Finset.range k, ((D : ℝ) + (j : ℝ)) := by simpa [Nat.cast_mul, Nat.cast_add] using hc
    rw [hfac, show (D : ℝ) ^ k = ∏ _j ∈ Finset.range k, (D : ℝ) by simp, ← Finset.prod_div_distrib]
    exact Finset.prod_congr rfl fun j _ ↦ by rw [add_div, div_self hDpos.ne']
  rw [weingartenDefect_def, hprod]; refine sub_le_sub_right ?_ 1
  calc ∏ j ∈ Finset.range k, (1 + (j : ℝ) / (D : ℝ))
      ≤ ∏ j ∈ Finset.range k, Real.exp ((j : ℝ) / (D : ℝ)) :=
          Finset.prod_le_prod₀ (fun j _ ↦ by positivity) fun j _ ↦ by
            rw [add_comm]; exact Real.add_one_le_exp _
    _ = Real.exp (∑ j ∈ Finset.range k, (j : ℝ) / (D : ℝ)) := (Real.exp_sum _ _).symm
    _ = Real.exp ((Nat.choose k 2 : ℝ) / (D : ℝ)) := by
          rw [← Finset.sum_div, ← Nat.cast_sum, Finset.sum_range_id, Nat.choose_two_right]

/-- Linear upper bound on `weingartenDefect`: if `2 * choose k 2 ≤ D` and `0 < D`, then
`weingartenDefect D k ≤ 2 * choose k 2 / D`. -/
theorem weingartenDefect_le {D : ℕ} (hD : 0 < D) {k : ℕ}
    (h : 2 * (Nat.choose k 2 : ℝ) ≤ (D : ℝ)) :
    weingartenDefect D k ≤ 2 * (Nat.choose k 2 : ℝ) / (D : ℝ) := by
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  set x : ℝ := (Nat.choose k 2 : ℝ) / (D : ℝ)
  have hx0 : 0 ≤ x := by positivity
  have hx_half : x ≤ 1 / 2 := by rw [div_le_iff₀ hDpos]; linarith
  have hexp : Real.exp x - 1 ≤ 2 * x := by
    have h1 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
    have h1pos : 0 < 1 - x := by linarith
    have h2 : Real.exp x ≤ (1 - x)⁻¹ := by
      rw [← inv_inv (Real.exp x), ← Real.exp_neg]; exact inv_anti₀ h1pos h1
    have h3 : (1 - x)⁻¹ - 1 ≤ 2 * x := by
      rw [inv_eq_one_div, sub_le_iff_le_add, div_le_iff₀ h1pos]; nlinarith
    linarith
  calc weingartenDefect D k ≤ Real.exp x - 1 := weingartenDefect_le_exp_sub_one hD k
    _ ≤ 2 * x := hexp
    _ = 2 * (Nat.choose k 2 : ℝ) / (D : ℝ) := by rw [mul_div_assoc]

/-- When `4 * choose k 2 ≤ D` and `0 < D`, the Weingarten defect satisfies `η ≤ 1 / 2`. -/
theorem weingartenDefect_le_half {D : ℕ} (hD : 0 < D) {k : ℕ}
    (h : 4 * (Nat.choose k 2 : ℝ) ≤ (D : ℝ)) : weingartenDefect D k ≤ 1 / 2 := by
  have h2 : 2 * (Nat.choose k 2 : ℝ) ≤ (D : ℝ) := by
    linarith [Nat.cast_nonneg (α := ℝ) (k.choose 2)]
  calc weingartenDefect D k ≤ 2 * (Nat.choose k 2 : ℝ) / (D : ℝ) := weingartenDefect_le hD h2
    _ ≤ 1 / 2 := by rw [div_le_iff₀ (Nat.cast_pos.mpr hD)]; linarith

/-- Explicit diagonal Weingarten bound `‖Wg_d(1) - |d|^{-k}‖ ≤ |d|^{-k} · 8 (choose k 2 / |d|)^2`
under `4 * choose k 2 ≤ |d|`. -/
theorem norm_weingartenFn_one_sub_inv_pow_le_of_four_mul_choose_le {d : Type*} [Fintype d]
    [Nonempty d] {k : ℕ} (h : 4 * (Nat.choose k 2 : ℝ) ≤ (Fintype.card d : ℝ)) :
    ‖weingartenFn d k 1 - ((Fintype.card d : ℂ) ^ k)⁻¹‖ ≤
      ((Fintype.card d : ℝ) ^ k)⁻¹ *
        (8 * ((Nat.choose k 2 : ℝ) / (Fintype.card d : ℝ)) ^ 2) := by
  have h2 : 2 * (Nat.choose k 2 : ℝ) ≤ (Fintype.card d : ℝ) := by
    linarith [Nat.cast_nonneg (α := ℝ) (k.choose 2)]
  have hhalf := weingartenDefect_le_half (Fintype.card_pos (α := d)) h
  have hlin := weingartenDefect_le (Fintype.card_pos (α := d)) h2
  have hnn := weingartenDefect_nonneg (Fintype.card_pos (α := d)) k
  have hfrac : weingartenDefect (Fintype.card d) k ^ 2 /
      (1 - weingartenDefect (Fintype.card d) k) ≤
      8 * ((Nat.choose k 2 : ℝ) / (Fintype.card d : ℝ)) ^ 2 := by
    have hsq := pow_le_pow_left₀ hnn hlin 2
    rw [div_le_iff₀ (by linarith : 0 < 1 - weingartenDefect (Fintype.card d) k)]
    have hsq2 : (2 * (Nat.choose k 2 : ℝ) / (Fintype.card d : ℝ)) ^ 2 =
        4 * ((Nat.choose k 2 : ℝ) / (Fintype.card d : ℝ)) ^ 2 := by ring
    nlinarith [sq_nonneg ((Nat.choose k 2 : ℝ) / (Fintype.card d : ℝ))]
  exact (norm_weingartenFn_one_sub_inv_pow_le (by linarith)).trans <|
    mul_le_mul_of_nonneg_left hfrac (inv_nonneg.mpr (pow_nonneg (Nat.cast_nonneg _) k))

/-- Explicit off-diagonal `ℓ¹` Weingarten bound `|d|^{-k} · 4 * choose k 2 / |d|` under
`4 * choose k 2 ≤ |d|`. -/
theorem sum_norm_weingartenFn_ne_one_le_of_four_mul_choose_le {d : Type*} [Fintype d]
    [Nonempty d] {k : ℕ} (h : 4 * (Nat.choose k 2 : ℝ) ≤ (Fintype.card d : ℝ)) :
    ∑ π ∈ Finset.univ.erase (1 : Equiv.Perm (Fin k)), ‖weingartenFn d k π‖ ≤
      ((Fintype.card d : ℝ) ^ k)⁻¹ * (4 * (Nat.choose k 2 : ℝ) / (Fintype.card d : ℝ)) := by
  have h2 : 2 * (Nat.choose k 2 : ℝ) ≤ (Fintype.card d : ℝ) := by
    linarith [Nat.cast_nonneg (α := ℝ) (k.choose 2)]
  have hhalf := weingartenDefect_le_half (Fintype.card_pos (α := d)) h
  have hlin := weingartenDefect_le (Fintype.card_pos (α := d)) h2
  have hfrac : weingartenDefect (Fintype.card d) k /
      (1 - weingartenDefect (Fintype.card d) k) ≤
      4 * (Nat.choose k 2 : ℝ) / (Fintype.card d : ℝ) := by
    rw [div_le_iff₀ (by linarith : 0 < 1 - weingartenDefect (Fintype.card d) k), mul_div_assoc]
    rw [mul_div_assoc] at hlin
    have : 0 ≤ (Nat.choose k 2 : ℝ) / (Fintype.card d : ℝ) := by positivity
    nlinarith
  exact (sum_norm_weingartenFn_ne_one_le (by linarith)).trans <|
    mul_le_mul_of_nonneg_left hfrac (inv_nonneg.mpr (pow_nonneg (Nat.cast_nonneg _) k))

/-- Explicit off-diagonal `ℓ¹` Weingarten bound `|d|^{-k} · 2 k^2 / |d|` under
`4 * choose k 2 ≤ |d|`. -/
theorem sum_norm_weingartenFn_ne_one_le_two_mul_sq {d : Type*} [Fintype d] [Nonempty d] {k : ℕ}
    (h : 4 * (Nat.choose k 2 : ℝ) ≤ (Fintype.card d : ℝ)) :
    ∑ π ∈ Finset.univ.erase (1 : Equiv.Perm (Fin k)), ‖weingartenFn d k π‖ ≤
      ((Fintype.card d : ℝ) ^ k)⁻¹ * (2 * (k : ℝ) ^ 2 / (Fintype.card d : ℝ)) := by
  have hnat : 2 * Nat.choose k 2 ≤ k ^ 2 := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self k).two_dvd, sq]
    exact Nat.mul_le_mul_left k (Nat.sub_le k 1)
  have hch : 4 * (Nat.choose k 2 : ℝ) ≤ 2 * (k : ℝ) ^ 2 := by
    have : (2 * Nat.choose k 2 : ℝ) ≤ (k : ℝ) ^ 2 := by exact_mod_cast hnat
    linarith
  exact (sum_norm_weingartenFn_ne_one_le_of_four_mul_choose_le h).trans <|
    mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hch (Nat.cast_nonneg _))
      (inv_nonneg.mpr (pow_nonneg (Nat.cast_nonneg _) k))
end DefectBounds

/-! ### 3. Unitary Schur--Weyl commutant and `k`-fold Haar Weingarten twirling -/

section WeingartenTwirl
open scoped Matrix.Norms.L2Operator TensorProduct

private lemma toMatrixAlgEquiv_permTensorAction {D k : ℕ} (σ : Equiv.Perm (Fin k)) :
    LinearMap.toMatrixAlgEquiv (TauCeti.tensorPowerBasis ℂ D k)
        (TauCeti.permTensorAction ℂ D k σ) = replicaPerm (d := Fin D) σ := by
  ext I J
  rw [LinearMap.toMatrixAlgEquiv_apply, TauCeti.permTensorAction_tensorPowerBasis,
    (TauCeti.tensorPowerBasis ℂ D k).repr_self, Finsupp.single_apply, replicaPerm_apply]
  have hiff : (I = fun r ↦ J (σ.symm r)) ↔ ((fun r ↦ I (σ r)) = J) :=
    ⟨fun h ↦ funext fun r ↦ by rw [h]; simp, fun h ↦ funext fun r ↦ by rw [← h]; simp⟩
  exact if_congr hiff rfl rfl

private lemma toMatrixAlgEquiv_tensorPowerRep {D k : ℕ} (g : GL (Fin D) ℂ) :
    LinearMap.toMatrixAlgEquiv (TauCeti.tensorPowerBasis ℂ D k)
        (TauCeti.tensorPowerRep ℂ D k g) =
      piKronecker (fun _ : Fin k ↦ (g : Matrix (Fin D) (Fin D) ℂ)) := by
  have hkr : ((g : Matrix (Fin D) (Fin D) ℂ)).kroneckerPower (Fin k) =
      piKronecker (fun _ : Fin k ↦ (g : Matrix (Fin D) (Fin D) ℂ)) := by ext I J; simp
  rw [← hkr, TauCeti.tensorPowerRep, Representation.tensorPower_apply]
  simp_rw [TauCeti.stdRep_apply]
  exact Matrix.toMatrix_piTensorProductMap_tensorPowerBasis (g : Matrix (Fin D) (Fin D) ℂ)

private lemma commute_forall_unitaryGroup_piKronecker_fin {D k : ℕ}
    {B : Matrix (Fin k → Fin D) (Fin k → Fin D) ℂ}
    (hB : ∀ U : Matrix.unitaryGroup (Fin D) ℂ,
      B * piKronecker (fun _ : Fin k ↦ (U : Matrix (Fin D) (Fin D) ℂ)) =
        piKronecker (fun _ : Fin k ↦ (U : Matrix (Fin D) (Fin D) ℂ)) * B) :
    ∃ c : Equiv.Perm (Fin k) → ℂ,
      B = ∑ σ : Equiv.Perm (Fin k), c σ • replicaPerm (d := Fin D) σ := by
  let b := TauCeti.tensorPowerBasis ℂ D k
  let eAlg := LinearMap.toMatrixAlgEquiv b
  let φ : Module.End ℂ (⨂[ℂ]^k (Fin D → ℂ)) := eAlg.symm B
  have hφ_B : eAlg φ = B := eAlg.apply_symm_apply B
  have hrat : TauCeti.IsRationalRep (TauCeti.tensorPowerRep ℂ D k) :=
    (TauCeti.isPolynomialRep_tensorPowerRep D k).isRationalRep
  have hU_int : Representation.IsIntertwiningMap
      ((TauCeti.tensorPowerRep ℂ D k).comp
        (Unitary.toUnits : Matrix.unitaryGroup (Fin D) ℂ →* GL (Fin D) ℂ))
      ((TauCeti.tensorPowerRep ℂ D k).comp Unitary.toUnits) φ := by
    refine ⟨fun U v ↦ ?_⟩
    have hmul : φ * TauCeti.tensorPowerRep ℂ D k (Unitary.toUnits U) =
        TauCeti.tensorPowerRep ℂ D k (Unitary.toUnits U) * φ := eAlg.injective <| by
      rw [map_mul, map_mul, hφ_B, toMatrixAlgEquiv_tensorPowerRep]; exact hB U
    exact LinearMap.congr_fun hmul v
  have hGL_int := hrat.isIntertwiningMap_of_comp_toUnits hrat hU_int
  have hcomm : ∀ g : GL (Fin D) ℂ, Commute φ (TauCeti.tensorPowerRep ℂ D k g) := fun g ↦
    LinearMap.ext fun v ↦ hGL_int.isIntertwining g v
  have : NeZero (Nat.factorial k : ℂ) := ⟨Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)⟩
  obtain ⟨a, ha⟩ :=
    (TauCeti.mem_range_permTensorActionAlgHom_iff_forall_commute_tensorPowerRep φ).mpr hcomm
  change TauCeti.permTensorActionAlgHom ℂ D k a = φ at ha
  refine ⟨fun σ ↦ a.coeff σ, ?_⟩
  rw [← hφ_B, ← ha, TauCeti.permTensorActionAlgHom_eq_sum, map_sum]
  exact Finset.sum_congr rfl fun σ _ ↦ by rw [map_smul, toMatrixAlgEquiv_permTensorAction]

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- **Unitary Schur--Weyl commutant characterization:** a matrix `X` on `Fin k → d` commutes with
all `k`-fold unitary Kronecker powers `U^{⊗k}` (`U ∈ Matrix.unitaryGroup d ℂ`) if and only if `X`
lies in the `ℂ`-linear span of the replica permutation matrices `{replicaPerm σ}`. -/
theorem commute_forall_unitaryGroup_piKronecker_iff {k : ℕ} {X : Matrix (Fin k → d) (Fin k → d) ℂ} :
    (∀ V : Matrix.unitaryGroup d ℂ,
        X * piKronecker (fun _ : Fin k ↦ (V : Matrix d d ℂ)) =
          piKronecker (fun _ : Fin k ↦ (V : Matrix d d ℂ)) * X) ↔
      ∃ c : Equiv.Perm (Fin k) → ℂ, X = ∑ σ : Equiv.Perm (Fin k), c σ • replicaPerm (d := d) σ :=
  by
  refine ⟨fun hX ↦ ?_, fun ⟨c, hc⟩ V ↦ ?_⟩
  · let e : d ≃ Fin (Fintype.card d) := Fintype.equivFin d
    let eK : (Fin k → d) ≃ (Fin k → Fin (Fintype.card d)) := Equiv.arrowCongr (Equiv.refl (Fin k)) e
    let B := X.submatrix eK.symm eK.symm
    have hB : ∀ U : Matrix.unitaryGroup (Fin (Fintype.card d)) ℂ,
        B * piKronecker (fun _ : Fin k ↦ (U : Matrix (Fin (Fintype.card d))
            (Fin (Fintype.card d)) ℂ)) =
          piKronecker (fun _ : Fin k ↦ (U : Matrix (Fin (Fintype.card d))
            (Fin (Fintype.card d)) ℂ)) * B := fun U ↦ by
      let Vm : Matrix d d ℂ := (U : Matrix _ _ ℂ).submatrix e e
      have hVm : Vm ∈ Matrix.unitaryGroup d ℂ := by
        rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose,
          show Vmᴴ = (U : Matrix _ _ ℂ)ᴴ.submatrix e e by ext i j; rfl,
          submatrix_mul_equiv _ _ _ e, ← star_eq_conjTranspose, Unitary.mul_star_self_of_mem
              U.property]
        ext i j; simp [Matrix.one_apply]
      let V : Matrix.unitaryGroup d ℂ := ⟨Vm, hVm⟩
      have hpi : (piKronecker (fun _ : Fin k ↦ (V : Matrix d d ℂ))).submatrix eK.symm eK.symm =
          piKronecker (fun _ : Fin k ↦ (U : Matrix _ _ ℂ)) := by
        ext I J; simp [V, Vm, eK, piKronecker_apply]
      have hcommV := congrArg (fun M ↦ M.submatrix eK.symm eK.symm) (hX V)
      rw [← submatrix_mul_equiv _ _ _ eK.symm, ← submatrix_mul_equiv _ _ _ eK.symm, hpi] at hcommV
      exact hcommV
    obtain ⟨c, hc⟩ := commute_forall_unitaryGroup_piKronecker_fin hB
    refine ⟨c, ?_⟩
    rw [show X = B.submatrix eK eK by ext I J; simp [B], hc]
    ext I J
    simp only [submatrix_apply, Matrix.sum_apply, Matrix.smul_apply, replicaPerm_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    have hiff : ((fun r ↦ eK I (σ r)) = eK J) ↔ ((fun r ↦ I (σ r)) = J) :=
      ⟨fun h ↦ funext fun r ↦ e.injective (congrFun h r),
       fun h ↦ funext fun r ↦ congrArg e (congrFun h r)⟩
    simp [hiff]
  · rw [hc, Matrix.sum_mul, Matrix.mul_sum]
    exact Finset.sum_congr rfl fun σ _ ↦ by
      rw [Matrix.smul_mul, Matrix.mul_smul, commute_replicaPerm_kroneckerPower]

private lemma piKronecker_conjTranspose_mul_self_unitary (k : ℕ) (V : Matrix.unitaryGroup d ℂ) :
    (piKronecker (fun _ : Fin k ↦ (V : Matrix d d ℂ)))ᴴ *
        piKronecker (fun _ : Fin k ↦ (V : Matrix d d ℂ)) = 1 := by
  rw [piKronecker_conjTranspose, piKronecker_mul]
  have h1 : (fun _ : Fin k ↦ (V : Matrix d d ℂ)ᴴ * (V : Matrix d d ℂ)) = fun _ ↦ 1 := by
    funext _; rw [← star_eq_conjTranspose, Unitary.star_mul_self_of_mem V.property]
  rw [h1, piKronecker_one]

/-- For every `k`, `A`, and `V ∈ unitaryGroup d ℂ`, `haarTensorTwirl k A` commutes with `V^{⊗k}`. -/
theorem commute_haarTensorTwirl_unitary_piKronecker (k : ℕ)
    (A : Matrix (Fin k → d) (Fin k → d) ℂ) (V : Matrix.unitaryGroup d ℂ) :
    haarTensorTwirl k A * piKronecker (fun _ : Fin k ↦ (V : Matrix d d ℂ)) =
      piKronecker (fun _ : Fin k ↦ (V : Matrix d d ℂ)) * haarTensorTwirl k A := by
  let VK := piKronecker (fun _ : Fin k ↦ (V : Matrix d d ℂ))
  calc haarTensorTwirl k A * VK
      = (VK * haarTensorTwirl k A * VKᴴ) * VK := by
          rw [unitary_piKronecker_conj_haarTensorTwirl k A V]
    _ = VK * haarTensorTwirl k A * (VKᴴ * VK) := by simp only [Matrix.mul_assoc]
    _ = VK * haarTensorTwirl k A := by
          rw [piKronecker_conjTranspose_mul_self_unitary k V, Matrix.mul_one]

private def traceMulRightCLM {m : Type*} [Fintype m] [DecidableEq m] (B : Matrix m m ℂ) :
    Matrix m m ℂ →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun X ↦ (X * B).trace
      map_add' := fun X Y ↦ by simp [add_mul]
      map_smul' := fun c X ↦ by simp }
    ((Fintype.card m : ℝ) * ‖B‖) fun X ↦ by
      calc ‖(X * B).trace‖
          ≤ (Fintype.card m : ℝ) * ‖X * B‖ := norm_trace_le_card_mul_l2_opNorm (X * B)
        _ ≤ (Fintype.card m : ℝ) * (‖X‖ * ‖B‖) :=
              mul_le_mul_of_nonneg_left (l2_opNorm_mul X B) (Nat.cast_nonneg _)
        _ = ((Fintype.card m : ℝ) * ‖B‖) * ‖X‖ := by ring

/-- Pairing `haarTensorTwirl k A` against `(replicaPerm π)ᴴ` under the matrix trace leaves the
inner product unchanged: `Tr(haarTensorTwirl k A * (replicaPerm π)ᴴ) = Tr(A * (replicaPerm π)ᴴ)`.
-/
theorem trace_haarTensorTwirl_mul_replicaPerm_conjTranspose (k : ℕ)
    (A : Matrix (Fin k → d) (Fin k → d) ℂ) (π : Equiv.Perm (Fin k)) :
    (haarTensorTwirl k A * (replicaPerm (d := d) π)ᴴ).trace =
      (A * (replicaPerm (d := d) π)ᴴ).trace := by
  let B := (replicaPerm (d := d) π)ᴴ
  change traceMulRightCLM B (haarTensorTwirl k A) = (A * B).trace
  rw [haarTensorTwirl_def,
    ← (traceMulRightCLM B).integral_comp_comm (integrable_unitaryGroup_piKronecker_conj k A)]
  have hconst (U : Matrix.unitaryGroup d ℂ) :
      traceMulRightCLM B (piKronecker (fun _ : Fin k ↦ (U : Matrix d d ℂ)) * A *
        (piKronecker (fun _ : Fin k ↦ (U : Matrix d d ℂ)))ᴴ) = (A * B).trace := by
    let UK := piKronecker (fun _ : Fin k ↦ (U : Matrix d d ℂ))
    have hcomm : UKᴴ * B = B * UKᴴ := by
      rw [show B = replicaPerm (d := d) π⁻¹ from conjTranspose_replicaPerm π,
        piKronecker_conjTranspose]
      exact (commute_replicaPerm_kroneckerPower π⁻¹ (U : Matrix d d ℂ)ᴴ).symm
    change (UK * A * UKᴴ * B).trace = (A * B).trace
    calc (UK * A * UKᴴ * B).trace
        = (UK * A * (UKᴴ * B)).trace := by simp only [Matrix.mul_assoc]
      _ = ((UK * A * B) * UKᴴ).trace := by rw [hcomm]; simp only [Matrix.mul_assoc]
      _ = ((UKᴴ * UK) * (A * B)).trace := by rw [trace_mul_comm]; simp only [Matrix.mul_assoc]
      _ = (A * B).trace := by rw [piKronecker_conjTranspose_mul_self_unitary k U, Matrix.one_mul]
  simp_rw [hconst]
  rw [integral_const, probReal_univ, one_smul]

/-- **`k`-fold Haar unitary Weingarten twirling identity:** whenever `unitaryGramMatrix d k` is
invertible, the `k`-fold Haar twirl of any `A : Matrix (Fin k → d) (Fin k → d) ℂ` expands as
`∑ σ, ∑ π, (Wg(σ, π) · Tr(A * (replicaPerm π)ᴴ)) • replicaPerm σ`. -/
theorem haarTensorTwirl_eq_sum_weingarten {k : ℕ} (hdet : IsUnit (unitaryGramMatrix d k).det)
    (A : Matrix (Fin k → d) (Fin k → d) ℂ) :
    haarTensorTwirl k A =
      ∑ σ : Equiv.Perm (Fin k), ∑ π : Equiv.Perm (Fin k),
        (weingartenMatrix d k σ π * (A * (replicaPerm (d := d) π)ᴴ).trace) •
          replicaPerm (d := d) σ := by
  obtain ⟨c, hc⟩ := commute_forall_unitaryGroup_piKronecker_iff.mp
    (commute_haarTensorTwirl_unitary_piKronecker k A)
  let t : Equiv.Perm (Fin k) → ℂ := fun π ↦ (A * (replicaPerm (d := d) π)ᴴ).trace
  have hGc : unitaryGramMatrix d k *ᵥ c = t := by
    ext π
    rw [show t π = (haarTensorTwirl k A * (replicaPerm (d := d) π)ᴴ).trace from
        (trace_haarTensorTwirl_mul_replicaPerm_conjTranspose k A π).symm,
      hc, Matrix.sum_mul, trace_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Matrix.smul_mul, trace_smul, smul_eq_mul, mul_comm (c σ), trace_mul_comm,
      ← unitaryGramMatrix_eq_trace_replicaPerm]
  have hc_eq : c = weingartenMatrix d k *ᵥ t := by
    calc c = (weingartenMatrix d k * unitaryGramMatrix d k) *ᵥ c := by
            rw [weingartenMatrix_mul_unitaryGramMatrix hdet, Matrix.one_mulVec]
      _ = weingartenMatrix d k *ᵥ (unitaryGramMatrix d k *ᵥ c) :=
            (Matrix.mulVec_mulVec c (weingartenMatrix d k) (unitaryGramMatrix d k)).symm
      _ = weingartenMatrix d k *ᵥ t := by rw [hGc]
  rw [hc]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [congrFun hc_eq σ]; simp only [mulVec, dotProduct, Finset.sum_smul, t]

/-- `k`-fold Haar unitary Weingarten twirling identity in the Neumann regime
`k! · symSubspaceDim |d| k < 2 |d|^k`. -/
theorem haarTensorTwirl_eq_sum_weingarten_of_lt_two [Nonempty d] {k : ℕ}
    (h : (Nat.factorial k * symSubspaceDim (Fintype.card d) k : ℝ) <
      2 * (Fintype.card d : ℝ) ^ k)
    (A : Matrix (Fin k → d) (Fin k → d) ℂ) :
    haarTensorTwirl k A =
      ∑ σ : Equiv.Perm (Fin k), ∑ π : Equiv.Perm (Fin k),
        (weingartenMatrix d k σ π * (A * (replicaPerm (d := d) π)ᴴ).trace) •
          replicaPerm (d := d) σ :=
  haarTensorTwirl_eq_sum_weingarten (isUnit_det_unitaryGramMatrix_of_lt_two h) A

/-- Trace-paired `k`-fold Haar unitary Weingarten identity: `Tr(B * haarTensorTwirl k A)` equals
`∑ σ, ∑ π, Wg(σ, π) · Tr(A * (replicaPerm π)ᴴ) · Tr(B * replicaPerm σ)`. -/
theorem trace_mul_haarTensorTwirl_eq_sum_weingarten {k : ℕ}
    (hdet : IsUnit (unitaryGramMatrix d k).det) (A B : Matrix (Fin k → d) (Fin k → d) ℂ) :
    (B * haarTensorTwirl k A).trace =
      ∑ σ : Equiv.Perm (Fin k), ∑ π : Equiv.Perm (Fin k),
        weingartenMatrix d k σ π * (A * (replicaPerm (d := d) π)ᴴ).trace *
          (B * replicaPerm (d := d) σ).trace := by
  rw [haarTensorTwirl_eq_sum_weingarten hdet A, Matrix.mul_sum, trace_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Matrix.mul_sum, trace_sum]
  exact Finset.sum_congr rfl fun π _ ↦ by rw [Matrix.mul_smul, trace_smul, smul_eq_mul]
end WeingartenTwirl

/-! ### 4. Concrete witness (`d = Fin 3`, `k = 2`) -/

section Witness
/-- Concrete non-vacuity witness for `d = Fin 3`, `k = 2`: `unitaryGramMatrix (Fin 3) 2` has unit
determinant, `weingartenFn (Fin 3) 2 1 = 1 / 8`, and
`weingartenFn (Fin 3) 2 (Equiv.swap 0 1) = -1 / 24`. -/
theorem weingarten_fin_three_two_witness :
    IsUnit (unitaryGramMatrix (Fin 3) 2).det ∧
      weingartenFn (Fin 3) 2 1 = (1 / 8 : ℂ) ∧
      weingartenFn (Fin 3) 2 (Equiv.swap (0 : Fin 2) 1) = (-1 / 24 : ℂ) := by
  have hlt : (Nat.factorial 2 * symSubspaceDim (Fintype.card (Fin 3)) 2 : ℝ) <
      2 * (Fintype.card (Fin 3) : ℝ) ^ 2 := by
    rw [Fintype.card_fin, symSubspaceDim_def, show Nat.choose (3 + 2 - 1) 2 = 6 by decide]; norm_num
  have hdet : IsUnit (unitaryGramMatrix (Fin 3) 2).det :=
    isUnit_det_unitaryGramMatrix_of_lt_two hlt
  let s : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  have hs_ne : s ≠ 1 := fun h ↦ by have := Equiv.congr_fun h 0; simp [s] at this
  have hfin2 (x : Fin 2) : x = 0 ∨ x = 1 := by fin_cases x <;> simp
  have hperm_cases (ρ : Equiv.Perm (Fin 2)) : ρ = 1 ∨ ρ = s := by
    rcases hfin2 (ρ 0) with h0 | h0 <;> rcases hfin2 (ρ 1) with h1 | h1
    · exact absurd (ρ.injective (h0.trans h1.symm)) (by decide)
    · left; refine Equiv.ext fun i ↦ ?_; fin_cases i <;> simp [h0, h1]
    · right; refine Equiv.ext fun i ↦ ?_; fin_cases i <;> simp [h0, h1, s]
    · exact absurd (ρ.injective (h0.trans h1.symm)) (by decide)
  have horb_s : TauCeti.orbitCount s = 1 := by
    refine TauCeti.orbitCount_eq_one_of_forall_sameCycle fun x y ↦ ?_
    fin_cases x <;> fin_cases y
    · exact Equiv.Perm.SameCycle.refl s 0
    · exact ⟨1, by simp [s]⟩
    · exact ⟨1, by simp [s]⟩
    · exact Equiv.Perm.SameCycle.refl s 1
  have hG_eq (α β : Equiv.Perm (Fin 2)) :
      unitaryGramMatrix (Fin 3) 2 α β = if α = β then (9 : ℂ) else (3 : ℂ) := by
    by_cases hab : α = β
    · subst hab; rw [unitaryGramMatrix_apply_self, Fintype.card_fin]; norm_num
    · have hmul : α⁻¹ * β = s :=
        (hperm_cases (α⁻¹ * β)).resolve_left fun h1 ↦ hab (inv_mul_eq_one.mp h1)
      simp only [hab, ↓reduceIte, unitaryGramMatrix_apply, hmul, horb_s, Fintype.card_fin]; norm_num
  let W₀ : Matrix (Equiv.Perm (Fin 2)) (Equiv.Perm (Fin 2)) ℂ :=
    Matrix.of fun σ π ↦ if σ = π then (1 / 8 : ℂ) else (-1 / 24 : ℂ)
  have hGW₀ : unitaryGramMatrix (Fin 3) 2 * W₀ = 1 := by
    have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, s} := by
      ext ρ; simp [hperm_cases ρ]
    ext α β
    simp only [Matrix.mul_apply, hG_eq, W₀, Matrix.of_apply, Matrix.one_apply, huniv,
      Finset.sum_pair hs_ne.symm]
    rcases hperm_cases α with rfl | rfl <;> rcases hperm_cases β with rfl | rfl <;>
      simp [hs_ne, hs_ne.symm] <;> norm_num
  have hW_eq : weingartenMatrix (Fin 3) 2 = W₀ := (eq_weingartenMatrix_of_mul_eq_one hdet hGW₀).symm
  exact ⟨hdet, by rw [weingartenFn_def, hW_eq]; simp [W₀],
    by rw [weingartenFn_def, hW_eq]; simp [W₀, s, hs_ne.symm]⟩
end Witness

end Matrix
