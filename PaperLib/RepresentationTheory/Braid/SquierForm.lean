module

public import PaperLib.KnotTheory.Burau.HeckeTower
public import Mathlib.RepresentationTheory.Irreducible

import TauCeti.RepresentationTheory.Irreducible

/-!
# Squier's Sesquilinear Pairing and Formanek's Irreducibility Criterion for Reduced Burau Modules

On `n` strands (`m = n - 1`), assembling the Burau-column row pairings `reducedBurauColRow t j` as
columns defines Craig C. Squier's tridiagonal pairing matrix `squierMatrix m t` (`H_m(t)`), whose
radical `squierRadical m t` equals the `BraidGroup n`-fixed subspace and whose determinant is the
cyclotomic sum `∑ k ∈ Finset.range (m + 1), t ^ k` over any commutative ring `R` without unit
assumptions on `t`. Over any field `K` at `t : Kˣ`, every `BraidGroup n`-invariant subspace either
equals `⊤` or lies in `squierRadical (n - 1) (t : K)`, yielding Edward Formanek's sharp
irreducibility criterion in both the Burau-column and tail-coordinate models.

## Main declarations

* `TauCeti.KnotTheory.squierMatrix`, `TauCeti.KnotTheory.squierRadical`,
  `TauCeti.KnotTheory.hermitianSquierMatrix`: Squier's tridiagonal matrix, its radical submodule,
  and its unitary-square-root Hermitian rescaling `s⁻¹ • squierMatrix m (s ^ 2)`.
* `TauCeti.KnotTheory.transpose_squierMatrix`,
  `TauCeti.KnotTheory.reducedBurauCol_transpose_mul_squierMatrix_mul`,
  `TauCeti.KnotTheory.isHermitian_hermitianSquierMatrix`,
  `TauCeti.KnotTheory.reducedBurauCol_conjTranspose_mul_hermitianSquierMatrix_mul`: reciprocal
  transpose symmetry, Squier's sesquilinear identity, and star-ring Hermitian unitarity.
* `TauCeti.KnotTheory.det_squierMatrix_succ_succ`, `TauCeti.KnotTheory.det_squierMatrix`,
  `TauCeti.KnotTheory.isUnit_squierMatrix_iff`: two-step recurrence, exact cyclotomic determinant,
  and invertibility criterion over arbitrary commutative rings.
* `TauCeti.KnotTheory.reducedBurauColRep`, `TauCeti.KnotTheory.reducedBurauColEquiv`,
  `TauCeti.KnotTheory.squierAdjointVec`, `TauCeti.KnotTheory.squierRadicalSubrep`,
  `TauCeti.KnotTheory.isSimpleModule_reducedBurauColRep_iff`,
  `TauCeti.KnotTheory.isSimpleModule_reducedBurau_iff`: module representation, tail-coordinate
  equivalence, universal adjoint vector, invariant subspace dichotomy, and sharp irreducibility.
-/

public section

open Matrix
open scoped MonoidAlgebra

namespace TauCeti.KnotTheory

/-! ### Squier's tridiagonal matrix, radical, and Hermitian rescaling -/

section Ring

variable {R : Type*} [Ring R]

/-- **Squier's tridiagonal matrix** `H_m(t)` of size `m × m` over a ring `R`, with diagonal `t + 1`,
superdiagonal `-1` (`i + 1 = j`), subdiagonal `-t` (`j + 1 = i`), and `0` elsewhere. -/
def squierMatrix (m : ℕ) (t : R) : Matrix (Fin m) (Fin m) R := Matrix.of fun i j : Fin m ↦
  if i = j then t + 1 else if (i : ℕ) + 1 = (j : ℕ) then -1
  else if (j : ℕ) + 1 = (i : ℕ) then -t else 0

/-- Definitional unfolding of `squierMatrix`. -/
theorem squierMatrix_def (m : ℕ) (t : R) :
    squierMatrix m t = Matrix.of fun i j : Fin m ↦
      if i = j then t + 1 else if (i : ℕ) + 1 = (j : ℕ) then -1
      else if (j : ℕ) + 1 = (i : ℕ) then -t else 0 := (rfl)

/-- Entrywise evaluation of `squierMatrix m t`. -/
theorem squierMatrix_apply (m : ℕ) (t : R) (i j : Fin m) : squierMatrix m t i j =
    if i = j then t + 1 else if (i : ℕ) + 1 = (j : ℕ) then -1
    else if (j : ℕ) + 1 = (i : ℕ) then -t else 0 := (rfl)

/-- Diagonal entry of `squierMatrix m t` equals `t + 1`. -/
@[simp, grind =] theorem squierMatrix_self (m : ℕ) (t : R) (i : Fin m) :
    squierMatrix m t i i = t + 1 := by simp [squierMatrix_apply]

/-- Superdiagonal entry (`i + 1 = j`) of `squierMatrix m t` equals `-1`. -/
@[simp, grind =] theorem squierMatrix_of_succ (m : ℕ) (t : R) {i j : Fin m}
    (h : (i : ℕ) + 1 = (j : ℕ)) :
    squierMatrix m t i j = -1 := by
  simp [squierMatrix_apply, show i ≠ j from fun hij ↦ by rw [hij] at h; omega, h]

/-- Subdiagonal entry (`j + 1 = i`) of `squierMatrix m t` equals `-t`. -/
@[simp, grind =] theorem squierMatrix_of_succ_rev (m : ℕ) (t : R) {i j : Fin m}
    (h : (j : ℕ) + 1 = (i : ℕ)) :
    squierMatrix m t i j = -t := by
  simp [squierMatrix_apply, show i ≠ j from fun hij ↦ by rw [hij] at h; omega,
    show (i : ℕ) + 1 ≠ (j : ℕ) by omega, h]

/-- Non-adjacent entry (`|i - j| ≥ 2`) of `squierMatrix m t` equals `0`. -/
@[simp, grind =] theorem squierMatrix_of_not_adjacent (m : ℕ) (t : R) {i j : Fin m}
    (h : (i : ℕ) + 2 ≤ (j : ℕ) ∨ (j : ℕ) + 2 ≤ (i : ℕ)) :
    squierMatrix m t i j = 0 := by
  simp [squierMatrix_apply, show i ≠ j from fun hij ↦ by rw [hij] at h; omega,
    show (i : ℕ) + 1 ≠ (j : ℕ) by omega, show (j : ℕ) + 1 ≠ (i : ℕ) by omega]

/-- The `j`-th column of `squierMatrix (n - 1) t` is `reducedBurauColRow t j`. -/
@[simp] theorem squierMatrix_pred_apply (n : ℕ) (t : R) (i j : Fin (n - 1)) :
    squierMatrix (n - 1) t i j = reducedBurauColRow t j i := by
  by_cases hij : i = j
  · subst hij; rw [squierMatrix_self, reducedBurauColRow_self]
  · by_cases h1 : (i : ℕ) + 1 = (j : ℕ)
    · rw [squierMatrix_of_succ _ _ h1, reducedBurauColRow_of_succ_rev t h1]
    · by_cases h2 : (j : ℕ) + 1 = (i : ℕ)
      · rw [squierMatrix_of_succ_rev _ _ h2, reducedBurauColRow_of_succ t h2]
      · have hna : (i : ℕ) + 2 ≤ (j : ℕ) ∨ (j : ℕ) + 2 ≤ (i : ℕ) := by
          have : (i : ℕ) ≠ (j : ℕ) := fun hv ↦ hij (Fin.ext hv); omega
        rw [squierMatrix_of_not_adjacent _ _ hna, reducedBurauColRow_of_not_adjacent t hna.symm]

end Ring

section CommRing

variable {R : Type*} [CommRing R]

/-- The **Squier radical** `Rad_m(t) = ker(v ↦ H_m(t)ᵀ v)` inside `Fin m → R`. -/
def squierRadical (m : ℕ) (t : R) : Submodule R (Fin m → R) :=
  LinearMap.ker (squierMatrix m t).transpose.mulVecLin

/-- Definitional unfolding of `squierRadical`. -/
theorem squierRadical_def (m : ℕ) (t : R) :
    squierRadical m t = LinearMap.ker (squierMatrix m t).transpose.mulVecLin := (rfl)

/-- Membership characterization `v ∈ squierRadical m t ↔ (squierMatrix m t)ᵀ *ᵥ v = 0`. -/
@[simp, grind =] theorem mem_squierRadical_iff (m : ℕ) (t : R) (v : Fin m → R) :
    v ∈ squierRadical m t ↔ (squierMatrix m t).transpose *ᵥ v = 0 := Iff.rfl

/-- On `n` strands, `v ∈ squierRadical (n - 1) t` iff `v` is orthogonal to every
`reducedBurauColRow t i`. -/
theorem mem_squierRadical_pred_iff (n : ℕ) (t : R) (v : Fin (n - 1) → R) :
    v ∈ squierRadical (n - 1) t ↔ ∀ i : Fin (n - 1), reducedBurauColRow t i ⬝ᵥ v = 0 := by
  rw [mem_squierRadical_iff, funext_iff]
  refine forall_congr' fun i ↦ ?_
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, squierMatrix_pred_apply,
    Pi.zero_apply]

/-- The **Hermitian Squier matrix** `S_m(s) = s⁻¹ • H_m(s²)` associated to a unit square root
`s : Rˣ` of the Burau parameter `t = s²`. -/
def hermitianSquierMatrix (m : ℕ) (s : Rˣ) : Matrix (Fin m) (Fin m) R :=
  ((s⁻¹ : Rˣ) : R) • squierMatrix m ((s : R) ^ 2)

/-- Definitional unfolding of `hermitianSquierMatrix`. -/
theorem hermitianSquierMatrix_def (m : ℕ) (s : Rˣ) :
    hermitianSquierMatrix m s = ((s⁻¹ : Rˣ) : R) • squierMatrix m ((s : R) ^ 2) := (rfl)

/-- Diagonal entry of `hermitianSquierMatrix m s` equals `s + s⁻¹`. -/
@[simp, grind =] theorem hermitianSquierMatrix_self (m : ℕ) (s : Rˣ) (i : Fin m) :
    hermitianSquierMatrix m s i i = (s : R) + ((s⁻¹ : Rˣ) : R) := by
  rw [hermitianSquierMatrix_def, Matrix.smul_apply, squierMatrix_self, smul_eq_mul,
    mul_add, mul_one, sq, ← mul_assoc, Units.inv_mul, one_mul]

/-- Superdiagonal entry (`i + 1 = j`) of `hermitianSquierMatrix m s` equals `-s⁻¹`. -/
@[simp, grind =] theorem hermitianSquierMatrix_of_succ (m : ℕ) (s : Rˣ) {i j : Fin m}
    (h : (i : ℕ) + 1 = (j : ℕ)) :
    hermitianSquierMatrix m s i j = -((s⁻¹ : Rˣ) : R) := by
  rw [hermitianSquierMatrix_def, Matrix.smul_apply, squierMatrix_of_succ _ _ h,
    smul_eq_mul, mul_neg, mul_one]

/-- Subdiagonal entry (`j + 1 = i`) of `hermitianSquierMatrix m s` equals `-s`. -/
@[simp, grind =] theorem hermitianSquierMatrix_of_succ_rev (m : ℕ) (s : Rˣ) {i j : Fin m}
    (h : (j : ℕ) + 1 = (i : ℕ)) :
    hermitianSquierMatrix m s i j = -(s : R) := by
  rw [hermitianSquierMatrix_def, Matrix.smul_apply, squierMatrix_of_succ_rev _ _ h,
    smul_eq_mul, mul_neg, sq, ← mul_assoc, Units.inv_mul, one_mul]

/-- Non-adjacent entry (`|i - j| ≥ 2`) of `hermitianSquierMatrix m s` equals `0`. -/
@[simp, grind =] theorem hermitianSquierMatrix_of_not_adjacent (m : ℕ) (s : Rˣ) {i j : Fin m}
    (h : (i : ℕ) + 2 ≤ (j : ℕ) ∨ (j : ℕ) + 2 ≤ (i : ℕ)) :
    hermitianSquierMatrix m s i j = 0 := by
  rw [hermitianSquierMatrix_def, Matrix.smul_apply, squierMatrix_of_not_adjacent _ _ h, smul_zero]

/-! ### Squier's sesquilinear invariance and cyclotomic determinant -/

/-- Reciprocal transpose symmetry of Squier's matrix: `H_m(t)ᵀ = t • H_m(t⁻¹)` for `t : Rˣ`. -/
theorem transpose_squierMatrix (m : ℕ) (t : Rˣ) :
    (squierMatrix m (t : R)).transpose = (t : R) • squierMatrix m ((t⁻¹ : Rˣ) : R) := by
  ext i j; rw [Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij; rw [squierMatrix_self, squierMatrix_self, mul_add, Units.mul_inv, mul_one, add_comm]
  · by_cases h1 : (i : ℕ) + 1 = (j : ℕ)
    · rw [squierMatrix_of_succ_rev _ _ h1, squierMatrix_of_succ _ _ h1, mul_neg, mul_one]
    · by_cases h2 : (j : ℕ) + 1 = (i : ℕ)
      · rw [squierMatrix_of_succ _ _ h2, squierMatrix_of_succ_rev _ _ h2, mul_neg, Units.mul_inv]
      · have hna : (i : ℕ) + 2 ≤ (j : ℕ) ∨ (j : ℕ) + 2 ≤ (i : ℕ) := by
          have : (i : ℕ) ≠ (j : ℕ) := fun hv ↦ hij (Fin.ext hv); omega
        rw [squierMatrix_of_not_adjacent _ _ hna.symm, squierMatrix_of_not_adjacent _ _ hna,
          mul_zero]

/-- Elementary Squier sesquilinear identity:
`B̄_i(t)ᵀ * H_{n - 1}(t) * B̄_i(t⁻¹) = H_{n - 1}(t)` for every crossing index `i`. -/
theorem reducedBurauColMatrix_transpose_mul_squierMatrix_mul {n : ℕ} (t : Rˣ) (i : Fin (n - 1)) :
    (reducedBurauColMatrix (t : R) i).transpose * squierMatrix (n - 1) (t : R) *
        reducedBurauColMatrix ((t⁻¹ : Rˣ) : R) i =
      squierMatrix (n - 1) (t : R) := by
  have hcol : squierMatrix (n - 1) (t : R) *ᵥ Pi.single i 1 = reducedBurauColRow (t : R) i := by
    ext k; rw [Matrix.mulVec_single_one, Matrix.col_apply, squierMatrix_pred_apply]
  have hrow : Pi.single i (1 : R) ᵥ* squierMatrix (n - 1) (t : R) =
      (t : R) • reducedBurauColRow ((t⁻¹ : Rˣ) : R) i := by
    ext k
    have ht : squierMatrix (n - 1) (t : R) i k =
        (t : R) • squierMatrix (n - 1) ((t⁻¹ : Rˣ) : R) k i :=
      congrArg (fun M : Matrix (Fin (n - 1)) (Fin (n - 1)) R ↦ M k i)
        (transpose_squierMatrix (n - 1) t)
    calc (Pi.single i (1 : R) ᵥ* squierMatrix (n - 1) (t : R)) k
        = squierMatrix (n - 1) (t : R) i k := by simp [Matrix.vecMul, single_dotProduct]
      _ = ((t : R) • reducedBurauColRow ((t⁻¹ : Rˣ) : R) i) k := by
        rw [ht, squierMatrix_pred_apply, Pi.smul_apply]
  rw [reducedBurauColMatrix_def, reducedBurauColMatrix_def, Matrix.transpose_sub,
    Matrix.transpose_one, Matrix.transpose_vecMulVec, Matrix.sub_mul, Matrix.one_mul,
    Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, vecMulVec_mul, mul_vecMulVec, vecMulVec_mul,
    Matrix.vecMul_vecMulVec, hrow, hcol, dotProduct_single_one]
  ext a b
  simp only [Matrix.sub_apply, vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
    reducedBurauColRow_self]
  linear_combination (reducedBurauColRow (t : R) i a *
    reducedBurauColRow ((t⁻¹ : Rˣ) : R) i b) * Units.mul_inv t

/-- Squier's sesquilinear invariance identity on the full braid group:
`β̄_{n, t}(b)ᵀ * H_{n - 1}(t) * β̄_{n, t⁻¹}(b) = H_{n - 1}(t)` for every `b : BraidGroup n`. -/
theorem reducedBurauCol_transpose_mul_squierMatrix_mul {n : ℕ} (t : Rˣ) (b : BraidGroup n) :
    (reducedBurauCol n t b : Matrix (Fin (n - 1)) (Fin (n - 1)) R).transpose *
        squierMatrix (n - 1) (t : R) *
        (reducedBurauCol n t⁻¹ b : Matrix (Fin (n - 1)) (Fin (n - 1)) R) =
      squierMatrix (n - 1) (t : R) := by
  have hpres {A B X Y : Matrix (Fin (n - 1)) (Fin (n - 1)) R}
      (hAB : A.transpose * squierMatrix (n - 1) (t : R) * B = squierMatrix (n - 1) (t : R))
      (hXY : X.transpose * squierMatrix (n - 1) (t : R) * Y = squierMatrix (n - 1) (t : R)) :
      (A * X).transpose * squierMatrix (n - 1) (t : R) * (B * Y) =
        squierMatrix (n - 1) (t : R) := by
    rw [Matrix.transpose_mul]
    calc X.transpose * A.transpose * squierMatrix (n - 1) (t : R) * (B * Y)
        = X.transpose * (A.transpose * squierMatrix (n - 1) (t : R) * B) * Y := by
          simp only [Matrix.mul_assoc]
      _ = squierMatrix (n - 1) (t : R) := by rw [hAB, hXY]
  induction b using BraidGroup.sigma_induction_on with
  | sigma i =>
    rw [coe_reducedBurauCol_sigma, coe_reducedBurauCol_sigma]
    exact reducedBurauColMatrix_transpose_mul_squierMatrix_mul t i
  | one => simp
  | mul b₁ b₂ hb₁ hb₂ =>
    rw [map_mul, map_mul, Units.val_mul, Units.val_mul]; exact hpres hb₁ hb₂
  | inv b hb =>
    have hL : (reducedBurauCol n t b⁻¹ : Matrix (Fin (n - 1)) (Fin (n - 1)) R).transpose *
        (reducedBurauCol n t b : Matrix (Fin (n - 1)) (Fin (n - 1)) R).transpose = 1 := by
      rw [← Matrix.transpose_mul, ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one,
        Units.val_one, Matrix.transpose_one]
    have hR : (reducedBurauCol n t⁻¹ b : Matrix (Fin (n - 1)) (Fin (n - 1)) R) *
        (reducedBurauCol n t⁻¹ b⁻¹ : Matrix (Fin (n - 1)) (Fin (n - 1)) R) = 1 := by
      rw [← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one]
    nth_rw 1 [← hb]
    simp only [← Matrix.mul_assoc, hL, Matrix.one_mul]
    rw [Matrix.mul_assoc, hR, Matrix.mul_one]

/-- Two-step determinant recurrence `det H_{m + 2}(t) = (t + 1) det H_{m + 1}(t) - t det H_m(t)`
over any commutative ring `R` and any `t : R`. -/
theorem det_squierMatrix_succ_succ (m : ℕ) (t : R) :
    (squierMatrix (m + 2) t).det =
      (t + 1) * (squierMatrix (m + 1) t).det - t * (squierMatrix m t).det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.sum_univ_succ]
  have htail : ∑ x : Fin m,
      (-1 : R) ^ (x.succ.succ : ℕ) * squierMatrix (m + 2) t 0 x.succ.succ *
        ((squierMatrix (m + 2) t).submatrix Fin.succ x.succ.succ.succAbove).det = 0 :=
    Finset.sum_eq_zero fun x _ ↦ by
      rw [squierMatrix_of_not_adjacent _ _ (Or.inl (by simp)), mul_zero, zero_mul]
  have hsub0 : (squierMatrix (m + 2) t).submatrix Fin.succ (Fin.succAbove 0) =
      squierMatrix (m + 1) t := by ext i j; simp [squierMatrix_apply, Fin.succ_inj]
  let A : Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
    (squierMatrix (m + 2) t).submatrix Fin.succ (Fin.succAbove 1)
  have hA : A.det = -t * (squierMatrix m t).det := by
    rw [Matrix.det_succ_column A 0, Fin.sum_univ_succ]
    have hAtail : ∑ x : Fin m,
        (-1 : R) ^ ((x.succ : ℕ) + ((0 : Fin (m + 1)) : ℕ)) * A x.succ 0 *
          (A.submatrix x.succ.succAbove (Fin.succAbove 0)).det = 0 :=
      Finset.sum_eq_zero fun x _ ↦ by
        have hAx : A x.succ 0 = 0 := by
          change squierMatrix (m + 2) t x.succ.succ 0 = 0
          exact squierMatrix_of_not_adjacent (m + 2) t (Or.inr (by simp))
        rw [hAx, mul_zero, zero_mul]
    have hA0 : A 0 0 = -t := by
      change squierMatrix (m + 2) t (0 : Fin (m + 1)).succ 0 = -t
      exact squierMatrix_of_succ_rev (m + 2) t rfl
    have hAsub : A.submatrix (Fin.succAbove 0) (Fin.succAbove 0) = squierMatrix m t := by
      ext i j; change squierMatrix (m + 2) t i.succ.succ (Fin.succAbove 1 j.succ) = _
      rw [show Fin.succAbove (1 : Fin (m + 2)) j.succ = j.succ.succ by
        simp [Fin.succAbove, Fin.lt_def]]
      simp [squierMatrix_apply, Fin.succ_inj]
    rw [hAtail, add_zero, hA0, hAsub]
    simp
  rw [htail, add_zero, hsub0]
  change (-1 : R) ^ ((0 : Fin (m + 2)) : ℕ) * squierMatrix (m + 2) t 0 0 *
      (squierMatrix (m + 1) t).det +
    (-1 : R) ^ ((1 : Fin (m + 2)) : ℕ) * squierMatrix (m + 2) t 0 1 * A.det = _
  rw [squierMatrix_self, squierMatrix_of_succ _ _ rfl, hA,
    show ((0 : Fin (m + 2)) : ℕ) = 0 from rfl, show ((1 : Fin (m + 2)) : ℕ) = 1 from rfl]; ring

/-- **Cyclotomic determinant of Squier's matrix**: `det H_m(t) = ∑ k ∈ range (m + 1), t ^ k` over
any commutative ring `R` and any `t : R` (without any invertibility assumption on `t`). -/
@[simp, grind =] theorem det_squierMatrix (m : ℕ) (t : R) :
    (squierMatrix m t).det = ∑ k ∈ Finset.range (m + 1), t ^ k := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases m with _ | _ | m
    · simp
    · rw [Matrix.det_fin_one, squierMatrix_self, Finset.sum_range_succ, Finset.sum_range_one,
        pow_zero, pow_one, add_comm]
    · rw [det_squierMatrix_succ_succ, ih (m + 1) (by omega), ih m (by omega)]
      simp only [Finset.sum_range_succ, pow_succ]; ring

/-- `squierMatrix m t` is invertible in `Matrix (Fin m) (Fin m) R` iff the cyclotomic sum
`∑ k ∈ Finset.range (m + 1), t ^ k` is a unit in `R`. -/
theorem isUnit_squierMatrix_iff (m : ℕ) (t : R) :
    IsUnit (squierMatrix m t) ↔ IsUnit (∑ k ∈ Finset.range (m + 1), t ^ k) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_squierMatrix]

private theorem transpose_squierMatrix_mulVec_apply (m : ℕ) (t : R) (v : Fin m → R) (i : Fin m) :
    ((squierMatrix m t).transpose *ᵥ v) i =
      (if hprev : 0 < (i : ℕ) then -v ⟨(i : ℕ) - 1, by omega⟩ else 0) + (t + 1) * v i +
      (if hnext : (i : ℕ) + 1 < m then -t * v ⟨(i : ℕ) + 1, hnext⟩ else 0) := by
  rw [Matrix.mulVec, dotProduct]
  have hsplit : ∀ j : Fin m, (squierMatrix m t).transpose i j * v j =
      (if (j : ℕ) + 1 = (i : ℕ) then -v j else 0) + (if j = i then (t + 1) * v j else 0) +
      (if (i : ℕ) + 1 = (j : ℕ) then -t * v j else 0) := fun j ↦ by
    rw [Matrix.transpose_apply]
    by_cases hij : j = i
    · subst hij; simp [squierMatrix_self]
    · by_cases h1 : (j : ℕ) + 1 = (i : ℕ)
      · simp [hij, h1, show ¬ ((i : ℕ) + 1 = (j : ℕ)) by omega]
      · by_cases h2 : (i : ℕ) + 1 = (j : ℕ)
        · simp [hij, h1, h2]
        · have hna : (j : ℕ) + 2 ≤ (i : ℕ) ∨ (i : ℕ) + 2 ≤ (j : ℕ) := by
            have : (j : ℕ) ≠ (i : ℕ) := fun hv ↦ hij (Fin.ext hv); omega
          simp [squierMatrix_of_not_adjacent _ _ hna, hij, h1, h2]
  simp_rw [hsplit, Finset.sum_add_distrib]; congr 2
  · by_cases hp : 0 < (i : ℕ)
    · rw [dite_eq_left hp]
      simp_rw [show ∀ j : Fin m, ((j : ℕ) + 1 = (i : ℕ)) ↔ j = ⟨(i : ℕ) - 1, by omega⟩ from
        fun j ↦ by simp only [Fin.ext_iff]; omega]; simp
    · rw [dite_eq_right hp]
      exact Finset.sum_eq_zero fun j _ ↦ by simp [show (j : ℕ) + 1 ≠ (i : ℕ) by omega]
  · simp
  · by_cases hn : (i : ℕ) + 1 < m
    · rw [dite_eq_left hn]
      simp_rw [show ∀ j : Fin m, ((i : ℕ) + 1 = (j : ℕ)) ↔ j = ⟨(i : ℕ) + 1, hn⟩ from
        fun j ↦ by simp only [Fin.ext_iff]; omega]; simp
    · rw [dite_eq_right hn]
      exact Finset.sum_eq_zero fun j _ ↦ by
        simp [show (i : ℕ) + 1 ≠ (j : ℕ) by have := j.isLt; omega]

/-! ### Module representation, tail-coordinate equivalence, fixed subspace, and adjoint vector -/

/-- The reduced Burau representation of `BraidGroup n` on `Fin (n - 1) → R` in the basis of Burau
columns, induced by `TauCeti.KnotTheory.reducedBurauCol n t`. -/
def reducedBurauColRep (n : ℕ) (t : Rˣ) : Representation R (BraidGroup n) (Fin (n - 1) → R) :=
  LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp
    ((LinearMap.GeneralLinearGroup.generalLinearEquiv R (Fin (n - 1) → R)).toMonoidHom.comp
      (Matrix.GeneralLinearGroup.toLin.toMonoidHom.comp (reducedBurauCol n t)))

/-- Definitional unfolding of `reducedBurauColRep`. -/
theorem reducedBurauColRep_def (n : ℕ) (t : Rˣ) :
    reducedBurauColRep n t = LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp
      ((LinearMap.GeneralLinearGroup.generalLinearEquiv R (Fin (n - 1) → R)).toMonoidHom.comp
        (Matrix.GeneralLinearGroup.toLin.toMonoidHom.comp (reducedBurauCol n t))) := (rfl)

/-- Vector evaluation of `reducedBurauColRep n t b` via left matrix-vector multiplication. -/
@[simp, grind =] theorem reducedBurauColRep_apply (n : ℕ) (t : Rˣ) (b : BraidGroup n)
    (v : Fin (n - 1) → R) :
    reducedBurauColRep n t b v =
      (reducedBurauCol n t b : Matrix (Fin (n - 1)) (Fin (n - 1)) R) *ᵥ v := by
  simp [reducedBurauColRep]

/-- Rank-one perturbation formula for `reducedBurauColMatrix t i *ᵥ v`. -/
@[simp] theorem reducedBurauColMatrix_mulVec {n : ℕ} (t : R) (i : Fin (n - 1))
    (v : Fin (n - 1) → R) :
    reducedBurauColMatrix t i *ᵥ v = v - (reducedBurauColRow t i ⬝ᵥ v) • Pi.single i 1 := by
  rw [reducedBurauColMatrix_def, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.vecMulVec_mulVec,
    op_smul_eq_smul]

/-- Action of an elementary braid generator `BraidGroup.sigma i` under `reducedBurauColRep n t`. -/
theorem reducedBurauColRep_sigma_apply {n : ℕ} (t : Rˣ) (i : Fin (n - 1))
    (v : Fin (n - 1) → R) :
    reducedBurauColRep n t (BraidGroup.sigma i) v =
      v - (reducedBurauColRow (t : R) i ⬝ᵥ v) • Pi.single i 1 := by
  rw [reducedBurauColRep_apply, coe_reducedBurauCol_sigma, reducedBurauColMatrix_mulVec]

/-- Explicit `R`-linear coordinate equivalence `(Fin m → R) ≃ₗ[R] (Fin m → R)` sending Burau-column
coordinates `c` to the tail coordinates of `burauColMatrix (m + 1) t *ᵥ c` for any `t : R`. -/
def reducedBurauColLinearEquiv (m : ℕ) (t : R) : (Fin m → R) ≃ₗ[R] (Fin m → R) where
  toFun c := Fin.tail (burauColMatrix (m + 1) t *ᵥ c)
  map_add' c₁ c₂ := by ext i; simp [Fin.tail, Matrix.mulVec_add]
  map_smul' r c := by ext i; simp [Fin.tail, Matrix.mulVec_smul]
  invFun x := burauCoordMatrix (m + 1) t *ᵥ (reducedBurauSpaceEquiv m t x : Fin (m + 1) → R)
  left_inv c := by
    dsimp only
    let y : ReducedBurauSpace (m + 1) t :=
      ⟨burauColMatrix (m + 1) t *ᵥ c, burauColMatrix_mulVec_mem_reducedBurauSpace (m + 1) t c⟩
    have hy := congrArg Subtype.val ((reducedBurauSpaceEquiv m t).apply_symm_apply y)
    rw [reducedBurauSpaceEquiv_symm_apply] at hy
    change burauCoordMatrix (m + 1) t *ᵥ
      ((reducedBurauSpaceEquiv m t) (Fin.tail (burauColMatrix (m + 1) t *ᵥ c)) :
        Fin (m + 1) → R) = c
    rw [hy, Matrix.mulVec_mulVec, burauCoordMatrix_mul_burauColMatrix, Matrix.one_mulVec]
  right_inv x := by
    dsimp only
    have hx := (mem_reducedBurauSpace_iff (m + 1) t _).mp (reducedBurauSpaceEquiv m t x).property
    rw [burauColMatrix_mulVec_burauCoordMatrix_mulVec (m + 1) t _ hx]
    simpa only [reducedBurauSpaceEquiv_symm_apply] using
      (reducedBurauSpaceEquiv m t).symm_apply_apply x

/-- Forward application of `reducedBurauColLinearEquiv m t`. -/
@[simp] theorem reducedBurauColLinearEquiv_apply (m : ℕ) (t : R) (c : Fin m → R) :
    reducedBurauColLinearEquiv m t c = Fin.tail (burauColMatrix (m + 1) t *ᵥ c) := (rfl)

/-- Inverse application of `reducedBurauColLinearEquiv m t`. -/
@[simp] theorem reducedBurauColLinearEquiv_symm_apply (m : ℕ) (t : R) (x : Fin m → R) :
    (reducedBurauColLinearEquiv m t).symm x =
      burauCoordMatrix (m + 1) t *ᵥ (reducedBurauSpaceEquiv m t x : Fin (m + 1) → R) := (rfl)

/-- Explicit equivariant linear equivalence intertwining `reducedBurauColRep (m + 1) t` with
`TauCeti.KnotTheory.reducedBurau m t`. -/
def reducedBurauColEquiv (m : ℕ) (t : Rˣ) :
    (reducedBurauColRep (m + 1) t).Equiv (reducedBurau m t) :=
  Representation.Equiv.mk (reducedBurauColLinearEquiv m (t : R)) fun b ↦
    LinearMap.ext fun c ↦ (reducedBurau_apply_burauColMatrix_mulVec m t b c).symm

/-- Forward application of the representation equivalence `reducedBurauColEquiv m t`. -/
theorem reducedBurauColEquiv_apply (m : ℕ) (t : Rˣ) (c : Fin m → R) :
    reducedBurauColEquiv m t c = Fin.tail (burauColMatrix (m + 1) (t : R) *ᵥ c) := (rfl)

/-- Inverse application of the representation equivalence `reducedBurauColEquiv m t`. -/
theorem reducedBurauColEquiv_symm_apply (m : ℕ) (t : Rˣ) (x : Fin m → R) :
    (reducedBurauColEquiv m t).symm x =
      burauCoordMatrix (m + 1) (t : R) *ᵥ
        (reducedBurauSpaceEquiv m (t : R) x : Fin (m + 1) → R) := (rfl)

/-- A vector `v` is fixed by every braid under `reducedBurauColRep n t` iff it is fixed by every
elementary reduced Burau matrix `reducedBurauColMatrix (t : R) i`. -/
theorem forall_reducedBurauColRep_eq_self_iff_forall_sigma {n : ℕ} (t : Rˣ)
    (v : Fin (n - 1) → R) :
    (∀ b : BraidGroup n, reducedBurauColRep n t b v = v) ↔
      ∀ i : Fin (n - 1), reducedBurauColMatrix (t : R) i *ᵥ v = v := by
  refine ⟨fun h i ↦ ?_, fun h b ↦ ?_⟩
  · simpa only [reducedBurauColRep_apply, coe_reducedBurauCol_sigma] using h (BraidGroup.sigma i)
  · induction b using BraidGroup.sigma_induction_on with
    | sigma i => rw [reducedBurauColRep_apply, coe_reducedBurauCol_sigma, h i]
    | one => simp
    | mul b₁ b₂ hb₁ hb₂ => rw [map_mul, mul_apply_eq_comp, hb₂, hb₁]
    | inv b hb => exact (Representation.inv_apply_eq_iff (reducedBurauColRep n t)).mpr hb.symm

/-- A vector `v` is fixed by every elementary reduced Burau matrix `reducedBurauColMatrix t i` iff
`v` lies in `squierRadical (n - 1) t`. -/
theorem forall_reducedBurauColMatrix_mulVec_eq_self_iff_mem_squierRadical {n : ℕ} (t : R)
    (v : Fin (n - 1) → R) :
    (∀ i : Fin (n - 1), reducedBurauColMatrix t i *ᵥ v = v) ↔
      v ∈ squierRadical (n - 1) t := by
  rw [mem_squierRadical_pred_iff]
  refine forall_congr' fun i ↦ ?_
  rw [reducedBurauColMatrix_def, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.vecMulVec_mulVec,
    op_smul_eq_smul, sub_eq_self]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, zero_smul]⟩
  simpa only [Pi.zero_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one] using
    congrFun h i

/-- **Fixed-point identification with Squier's radical**: `v` is fixed by all of `BraidGroup n`
under `reducedBurauColRep n t` iff `v ∈ squierRadical (n - 1) (t : R)`. -/
theorem forall_reducedBurauColRep_eq_self_iff_mem_squierRadical {n : ℕ} (t : Rˣ)
    (v : Fin (n - 1) → R) :
    (∀ b : BraidGroup n, reducedBurauColRep n t b v = v) ↔
      v ∈ squierRadical (n - 1) (t : R) :=
  (forall_reducedBurauColRep_eq_self_iff_forall_sigma t v).trans
    (forall_reducedBurauColMatrix_mulVec_eq_self_iff_mem_squierRadical (t : R) v)

/-- The **universal adjoint vector** `u^{(m)}(t)` in `Fin m → R` with `k`-th coordinate
`t ^ (m - 1 - k) * ∑ j ∈ Finset.range (k + 1), t ^ j`. -/
def squierAdjointVec (m : ℕ) (t : R) : Fin m → R :=
  fun k ↦ t ^ (m - 1 - (k : ℕ)) * ∑ j ∈ Finset.range ((k : ℕ) + 1), t ^ j

/-- Definitional unfolding of `squierAdjointVec`. -/
theorem squierAdjointVec_def (m : ℕ) (t : R) : squierAdjointVec m t =
    fun k : Fin m ↦ t ^ (m - 1 - (k : ℕ)) * ∑ j ∈ Finset.range ((k : ℕ) + 1), t ^ j := (rfl)

/-- Coordinate evaluation of `squierAdjointVec m t` at index `k`. -/
@[simp, grind =] theorem squierAdjointVec_apply (m : ℕ) (t : R) (k : Fin m) :
    squierAdjointVec m t k = t ^ (m - 1 - (k : ℕ)) * ∑ j ∈ Finset.range ((k : ℕ) + 1), t ^ j :=
  (rfl)

/-- Initial coordinate of `squierAdjointVec (m + 1) t` equals `t ^ m`. -/
theorem squierAdjointVec_zero (m : ℕ) (t : R) :
    squierAdjointVec (m + 1) t 0 = t ^ m := by simp [squierAdjointVec_apply]

/-- Final coordinate of `squierAdjointVec (m + 1) t` equals `∑ j ∈ Finset.range (m + 1), t ^ j`. -/
theorem squierAdjointVec_last (m : ℕ) (t : R) :
    squierAdjointVec (m + 1) t (Fin.last m) = ∑ j ∈ Finset.range (m + 1), t ^ j := by
  simp [squierAdjointVec_apply]

/-- Universal adjoint identity: `H_{m + 1}(t)ᵀ u^{(m + 1)}(t) = (∑_{j = 0}^{m + 1} t^j) e_m` over
any commutative ring `R` and any `t : R`. -/
theorem transpose_squierMatrix_mulVec_squierAdjointVec (m : ℕ) (t : R) :
    (squierMatrix (m + 1) t).transpose *ᵥ squierAdjointVec (m + 1) t =
      (∑ j ∈ Finset.range (m + 2), t ^ j) • Pi.single (Fin.last m) 1 := by
  ext i
  rw [transpose_squierMatrix_mulVec_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
  rcases m with _ | m
  · fin_cases i; simp [squierAdjointVec_apply, Finset.sum_range_succ]; ring
  · by_cases h0 : (i : ℕ) = 0
    · have hi : i = 0 := Fin.ext h0; subst hi
      rw [dite_eq_right (by simp), dite_eq_left (by simp),
        ite_eq_right (by simp [Fin.ext_iff]), mul_zero, zero_add]
      simp only [squierAdjointVec_apply, Fin.val_zero, Nat.add_sub_cancel, Nat.sub_zero,
        Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_succ]; ring
    · have hpos : 0 < (i : ℕ) := by omega
      by_cases hlast : (i : ℕ) + 1 < m + 2
      · rw [dite_eq_left hpos, dite_eq_left hlast,
          ite_eq_right (by simp [Fin.ext_iff]; omega), mul_zero]
        simp only [squierAdjointVec_apply]
        set k := (i : ℕ) - 1; set d := m - k - 1
        rw [show m + 2 - 1 - k = d + 2 by omega, show m + 2 - 1 - (i : ℕ) = d + 1 by omega,
          show m + 2 - 1 - ((i : ℕ) + 1) = d by omega, show (i : ℕ) = k + 1 by omega]
        simp only [Finset.sum_range_succ, pow_succ]; ring
      · have hi_eq : (i : ℕ) = m + 1 := by have := i.isLt; omega
        have hi : i = Fin.last (m + 1) := Fin.ext hi_eq; subst hi
        rw [dite_eq_left hpos, dite_eq_right hlast, ite_eq_left rfl, mul_one]
        simp only [squierAdjointVec_apply, Fin.val_last]
        rw [show m + 2 - 1 - (m + 1 - 1) = 1 by omega, show m + 2 - 1 - (m + 1) = 0 by omega,
          show m + 1 - 1 + 1 = m + 1 by omega]
        simp only [Finset.sum_range_succ, pow_zero, pow_succ]; ring

/-- Proportionality in Squier's radical: when `t : Rˣ`, every `v ∈ squierRadical (m + 1) (t : R)`
satisfies `t ^ m • v = v 0 • squierAdjointVec (m + 1) (t : R)`. -/
theorem pow_smul_eq_squierAdjointVec_of_mem_squierRadical (m : ℕ) (t : Rˣ)
    {v : Fin (m + 1) → R} (hv : v ∈ squierRadical (m + 1) (t : R)) :
    (t : R) ^ m • v = v 0 • squierAdjointVec (m + 1) (t : R) := by
  rw [mem_squierRadical_iff, funext_iff] at hv
  have hcoord : ∀ k : ℕ, (hk : k < m + 1) →
      (t : R) ^ m * v ⟨k, hk⟩ = v 0 * squierAdjointVec (m + 1) (t : R) ⟨k, hk⟩ := by
    intro k; induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk; rcases k with _ | _ | k
      · simp [squierAdjointVec_apply, mul_comm]
      · have h0 := hv 0
        have hlt0 : ((0 : Fin (m + 1)) : ℕ) + 1 < m + 1 := by simpa using hk
        rw [transpose_squierMatrix_mulVec_apply (m + 1) (t : R) v 0, Pi.zero_apply,
          dite_eq_right (by simp), dite_eq_left hlt0, zero_add] at h0
        have ht1 : (t : R) * v ⟨1, hk⟩ = ((t : R) + 1) * v 0 := by
          rw [show (⟨((0 : Fin (m + 1)) : ℕ) + 1, hlt0⟩ : Fin (m + 1)) = ⟨1, hk⟩ from rfl] at h0
          linear_combination -h0
        have hp : (t : R) ^ m = (t : R) ^ (m - 1) * (t : R) := by
          have hexp : m = (m - 1) + 1 := by omega
          conv_lhs => rw [hexp, pow_succ]
        rw [hp, mul_assoc, ht1, squierAdjointVec_apply]
        simp only [Nat.add_sub_cancel, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
          pow_zero, pow_one]; ring
      · have hk1 : k + 1 < m + 1 := by omega
        have hk0 : k < m + 1 := by omega
        have hmid := hv ⟨k + 1, hk1⟩
        rw [transpose_squierMatrix_mulVec_apply (m + 1) (t : R) v ⟨k + 1, hk1⟩, Pi.zero_apply,
          dite_eq_left (by simp), dite_eq_left hk] at hmid
        have hrel : (t : R) * v ⟨k + 2, hk⟩ = ((t : R) + 1) * v ⟨k + 1, hk1⟩ - v ⟨k, hk0⟩ := by
          rw [show (⟨((⟨k + 1, hk1⟩ : Fin (m + 1)) : ℕ) - 1, by omega⟩ : Fin (m + 1)) =
              ⟨k, hk0⟩ from rfl,
            show (⟨((⟨k + 1, hk1⟩ : Fin (m + 1)) : ℕ) + 1, hk⟩ : Fin (m + 1)) =
              ⟨k + 2, hk⟩ from rfl] at hmid
          linear_combination -hmid
        have hstep : (t : R) * ((t : R) ^ m * v ⟨k + 2, hk⟩) =
            (t : R) * (v 0 * squierAdjointVec (m + 1) (t : R) ⟨k + 2, hk⟩) := by
          have hexpand : (t : R) * ((t : R) ^ m * v ⟨k + 2, hk⟩) =
              ((t : R) + 1) * ((t : R) ^ m * v ⟨k + 1, hk1⟩) - (t : R) ^ m * v ⟨k, hk0⟩ := by
            linear_combination (t : R) ^ m * hrel
          rw [hexpand, ih (k + 1) (by omega) hk1, ih k (by omega) hk0]
          simp only [squierAdjointVec_apply]; set d := m - (k + 2)
          rw [show m + 1 - 1 - k = d + 2 by omega, show m + 1 - 1 - (k + 1) = d + 1 by omega,
            show m + 1 - 1 - (k + 2) = d by omega]
          simp only [Finset.sum_range_succ, pow_succ]; ring
        simpa only [← mul_assoc, Units.inv_mul, one_mul] using
          congrArg (((t⁻¹ : Rˣ) : R) * ·) hstep
  ext i; simpa only [Pi.smul_apply, smul_eq_mul] using hcoord i.val i.isLt

end CommRing

/-! ### Star-ring Hermitian unitarity -/

section StarRing

variable {R : Type*} [CommRing R] [StarRing R]

private theorem map_star_mul {m : ℕ} (A B : Matrix (Fin m) (Fin m) R) :
    (A * B).map star = A.map star * B.map star := by ext i j; simp [Matrix.mul_apply]

/-- When `star (t : R) = t⁻¹`, entrywise `star` sends `reducedBurauCol n t b` to
`reducedBurauCol n t⁻¹ b`. -/
theorem star_reducedBurauCol {n : ℕ} {t : Rˣ} (ht : star (t : R) = ((t⁻¹ : Rˣ) : R))
    (b : BraidGroup n) :
    (reducedBurauCol n t b : Matrix (Fin (n - 1)) (Fin (n - 1)) R).map star =
      (reducedBurauCol n t⁻¹ b : Matrix (Fin (n - 1)) (Fin (n - 1)) R) :=
  map_coe_reducedBurauCol_of_eq (starRingEnd R) n ht b

/-- Star-ring Squier unitarity in transpose-star form:
`β̄_{n, t}(b)ᵀ * H_{n - 1}(t) * β̄_{n, t}(b)* = H_{n - 1}(t)` when `star t = t⁻¹`. -/
theorem reducedBurauCol_transpose_mul_squierMatrix_mul_map_star {n : ℕ} {t : Rˣ}
    (ht : star (t : R) = ((t⁻¹ : Rˣ) : R)) (b : BraidGroup n) :
    (reducedBurauCol n t b : Matrix (Fin (n - 1)) (Fin (n - 1)) R).transpose *
        squierMatrix (n - 1) (t : R) *
        (reducedBurauCol n t b : Matrix (Fin (n - 1)) (Fin (n - 1)) R).map star =
      squierMatrix (n - 1) (t : R) := by
  rw [star_reducedBurauCol ht, reducedBurauCol_transpose_mul_squierMatrix_mul]

/-- Star-ring Squier unitarity in conjugate-transpose (`ᴴ`) form:
`β̄_{n, t}(b)ᴴ * H_{n - 1}(t)* * β̄_{n, t}(b) = H_{n - 1}(t)*` when `star t = t⁻¹`. -/
theorem reducedBurauCol_conjTranspose_mul_map_star_squierMatrix_mul {n : ℕ} {t : Rˣ}
    (ht : star (t : R) = ((t⁻¹ : Rˣ) : R)) (b : BraidGroup n) :
    (reducedBurauCol n t b : Matrix (Fin (n - 1)) (Fin (n - 1)) R)ᴴ *
        (squierMatrix (n - 1) (t : R)).map star *
        (reducedBurauCol n t b : Matrix (Fin (n - 1)) (Fin (n - 1)) R) =
      (squierMatrix (n - 1) (t : R)).map star := by
  have h := congrArg (fun M : Matrix (Fin (n - 1)) (Fin (n - 1)) R ↦ M.map star)
    (reducedBurauCol_transpose_mul_squierMatrix_mul_map_star ht b)
  rwa [map_star_mul, map_star_mul, Matrix.map_map, show (star ∘ star : R → R) = id from
    funext star_star, Matrix.map_id] at h

/-- When `s : Rˣ` satisfies `star (s : R) = s⁻¹`, `hermitianSquierMatrix m s` is Hermitian
(`S_m(s)ᴴ = S_m(s)`). -/
theorem isHermitian_hermitianSquierMatrix (m : ℕ) {s : Rˣ}
    (hs : star (s : R) = ((s⁻¹ : Rˣ) : R)) :
    (hermitianSquierMatrix m s).IsHermitian := by
  have hsinv : star ((s⁻¹ : Rˣ) : R) = (s : R) := by rw [← hs, star_star]
  refine Matrix.IsHermitian.ext fun i j ↦ ?_
  by_cases hij : i = j
  · subst hij; rw [hermitianSquierMatrix_self, star_add, hs, hsinv, add_comm]
  · by_cases h1 : (i : ℕ) + 1 = (j : ℕ)
    · rw [hermitianSquierMatrix_of_succ_rev _ _ h1, hermitianSquierMatrix_of_succ _ _ h1, star_neg,
        hs]
    · by_cases h2 : (j : ℕ) + 1 = (i : ℕ)
      · rw [hermitianSquierMatrix_of_succ _ _ h2, hermitianSquierMatrix_of_succ_rev _ _ h2,
          star_neg, hsinv]
      · have hna : (i : ℕ) + 2 ≤ (j : ℕ) ∨ (j : ℕ) + 2 ≤ (i : ℕ) := by
          have : (i : ℕ) ≠ (j : ℕ) := fun hv ↦ hij (Fin.ext hv); omega
        rw [hermitianSquierMatrix_of_not_adjacent _ _ hna.symm,
          hermitianSquierMatrix_of_not_adjacent _ _ hna, star_zero]

/-- Isometric invariance of `hermitianSquierMatrix` in transpose-star form:
`β̄_{n, s²}(b)ᵀ * S_{n - 1}(s) * β̄_{n, s²}(b)* = S_{n - 1}(s)` when `star s = s⁻¹`. -/
theorem reducedBurauCol_transpose_mul_hermitianSquierMatrix_mul_map_star {n : ℕ} {s : Rˣ}
    (hs : star (s : R) = ((s⁻¹ : Rˣ) : R)) (b : BraidGroup n) :
    (reducedBurauCol n (s ^ 2) b : Matrix (Fin (n - 1)) (Fin (n - 1)) R).transpose *
        hermitianSquierMatrix (n - 1) s *
        (reducedBurauCol n (s ^ 2) b : Matrix (Fin (n - 1)) (Fin (n - 1)) R).map star =
      hermitianSquierMatrix (n - 1) s := by
  have hs2 : star (((s ^ 2 : Rˣ) : R)) = (((s ^ 2)⁻¹ : Rˣ) : R) := by
    rw [Units.val_pow_eq_pow_val, star_pow, hs, ← Units.val_pow_eq_pow_val, inv_pow]
  rw [hermitianSquierMatrix_def, (Units.val_pow_eq_pow_val s 2).symm, Matrix.mul_smul,
    Matrix.smul_mul, reducedBurauCol_transpose_mul_squierMatrix_mul_map_star hs2 b]

/-- Conjugate-transpose (`ᴴ`) form of `hermitianSquierMatrix` unitarity at parameter `s²`:
`β̄_{n, s²}(b)ᴴ * S_{n - 1}(s)ᵀ * β̄_{n, s²}(b) = S_{n - 1}(s)ᵀ`. -/
theorem reducedBurauCol_conjTranspose_mul_hermitianSquierMatrix_transpose_mul {n : ℕ} {s : Rˣ}
    (hs : star (s : R) = ((s⁻¹ : Rˣ) : R)) (b : BraidGroup n) :
    (reducedBurauCol n (s ^ 2) b : Matrix (Fin (n - 1)) (Fin (n - 1)) R)ᴴ *
        (hermitianSquierMatrix (n - 1) s).transpose *
        (reducedBurauCol n (s ^ 2) b : Matrix (Fin (n - 1)) (Fin (n - 1)) R) =
      (hermitianSquierMatrix (n - 1) s).transpose := by
  have h := congrArg (fun M : Matrix (Fin (n - 1)) (Fin (n - 1)) R ↦ M.map star)
    (reducedBurauCol_transpose_mul_hermitianSquierMatrix_mul_map_star (n := n) hs b)
  have hstar : (hermitianSquierMatrix (n - 1) s).map star =
      (hermitianSquierMatrix (n - 1) s).transpose := by
    ext i j; rw [Matrix.map_apply, Matrix.transpose_apply, ← Matrix.conjTranspose_apply,
      (isHermitian_hermitianSquierMatrix (n - 1) hs).eq]
  rwa [map_star_mul, map_star_mul, Matrix.map_map, hstar,
    show (star ∘ star : R → R) = id from funext star_star, Matrix.map_id] at h

/-- Direct conjugate-transpose (`ᴴ`) isometry of `hermitianSquierMatrix`:
`β̄_{n, s⁻²}(b)ᴴ * S_{n - 1}(s) * β̄_{n, s⁻²}(b) = S_{n - 1}(s)` when `star s = s⁻¹`. -/
theorem reducedBurauCol_conjTranspose_mul_hermitianSquierMatrix_mul {n : ℕ} {s : Rˣ}
    (hs : star (s : R) = ((s⁻¹ : Rˣ) : R)) (b : BraidGroup n) :
    (reducedBurauCol n (s ^ 2)⁻¹ b : Matrix (Fin (n - 1)) (Fin (n - 1)) R)ᴴ *
        hermitianSquierMatrix (n - 1) s *
        (reducedBurauCol n (s ^ 2)⁻¹ b : Matrix (Fin (n - 1)) (Fin (n - 1)) R) =
      hermitianSquierMatrix (n - 1) s := by
  have hsinv : star (((s⁻¹ : Rˣ) : R)) = ((((s⁻¹)⁻¹ : Rˣ) : R)) := by rw [inv_inv, ← hs, star_star]
  have htrans :
      (hermitianSquierMatrix (n - 1) s⁻¹).transpose = hermitianSquierMatrix (n - 1) s := by
    rw [hermitianSquierMatrix_def, hermitianSquierMatrix_def, Matrix.transpose_smul, inv_inv,
      (Units.val_pow_eq_pow_val s⁻¹ 2).symm, transpose_squierMatrix (n - 1) (s⁻¹ ^ 2), smul_smul,
      show (s : R) * (((s⁻¹ ^ 2 : Rˣ) : R)) = ((s⁻¹ : Rˣ) : R) by
        rw [Units.val_pow_eq_pow_val, sq, ← mul_assoc, Units.mul_inv, one_mul],
      show (((s⁻¹ ^ 2)⁻¹ : Rˣ) : R) = (s : R) ^ 2 by
        rw [← inv_pow, inv_inv, Units.val_pow_eq_pow_val]]
  rw [← htrans, ← inv_pow s 2]
  exact reducedBurauCol_conjTranspose_mul_hermitianSquierMatrix_transpose_mul hsinv b

end StarRing

/-! ### Radical dimension, subrepresentation dichotomy, and Formanek's irreducibility theorem -/

section Field

variable {K : Type*} [Field K]

/-- Over a field `K`, `squierAdjointVec (m + 1) (t : K) ≠ 0` for `t : Kˣ`. -/
theorem squierAdjointVec_ne_zero (m : ℕ) (t : Kˣ) :
    squierAdjointVec (m + 1) (t : K) ≠ 0 := fun h ↦
  pow_ne_zero m t.ne_zero (by simpa [squierAdjointVec_zero] using congrFun h 0)

/-- Over a field `K`, `squierAdjointVec (m + 1) t` belongs to `squierRadical (m + 1) t` iff
`∑ j ∈ Finset.range (m + 2), t ^ j = 0`. -/
theorem squierAdjointVec_mem_squierRadical_iff (m : ℕ) (t : K) :
    squierAdjointVec (m + 1) t ∈ squierRadical (m + 1) t ↔
      ∑ j ∈ Finset.range (m + 2), t ^ j = 0 := by
  rw [mem_squierRadical_iff, transpose_squierMatrix_mulVec_squierAdjointVec, smul_eq_zero]
  refine ⟨fun h ↦ h.resolve_right fun hs ↦ ?_, fun h ↦ Or.inl h⟩
  have hlast := congrFun hs (Fin.last m)
  rw [Pi.single_eq_same, Pi.zero_apply] at hlast
  exact one_ne_zero hlast

/-- Over any field `K` and unit `t : Kˣ`, `squierRadical (m + 1) (t : K) = ⊥` iff
`∑ j ∈ Finset.range (m + 2), (t : K) ^ j ≠ 0`. -/
theorem squierRadical_eq_bot_iff (m : ℕ) (t : Kˣ) :
    squierRadical (m + 1) (t : K) = ⊥ ↔
      ∑ j ∈ Finset.range (m + 2), (t : K) ^ j ≠ 0 := by
  refine ⟨fun h hsum ↦ ?_, fun hsum ↦ ?_⟩
  · have hmem := (squierAdjointVec_mem_squierRadical_iff m (t : K)).mpr hsum
    rw [h, Submodule.mem_bot] at hmem; exact squierAdjointVec_ne_zero m t hmem
  · rw [Submodule.eq_bot_iff]; intro v hv
    exact Matrix.eq_zero_of_mulVec_eq_zero (by rwa [Matrix.det_transpose, det_squierMatrix]) hv

/-- When `∑ j ∈ Finset.range (m + 2), (t : K) ^ j = 0` (`t : Kˣ`), `squierRadical (m + 1) (t : K)`
is spanned over `K` by `squierAdjointVec (m + 1) (t : K)`. -/
theorem squierRadical_eq_span_of_sum_eq_zero (m : ℕ) (t : Kˣ)
    (hsum : ∑ j ∈ Finset.range (m + 2), (t : K) ^ j = 0) :
    squierRadical (m + 1) (t : K) = K ∙ squierAdjointVec (m + 1) (t : K) := by
  refine le_antisymm (fun v hv ↦ ?_) ((Submodule.span_singleton_le_iff_mem _ _).mpr
    ((squierAdjointVec_mem_squierRadical_iff m (t : K)).mpr hsum))
  have hprop := pow_smul_eq_squierAdjointVec_of_mem_squierRadical m t hv
  have hv_eq : v = ((t : K) ^ m)⁻¹ • (v 0 • squierAdjointVec (m + 1) (t : K)) := by
    rw [← hprop, inv_smul_smul₀ (pow_ne_zero m t.ne_zero)]
  rw [hv_eq, smul_smul, Submodule.mem_span_singleton]
  exact ⟨((t : K) ^ m)⁻¹ * v 0, rfl⟩

/-- When `∑ j ∈ Finset.range (m + 2), (t : K) ^ j = 0` (`t : Kˣ`), `squierRadical (m + 1) (t : K)`
has `K`-dimension `1`. -/
theorem finrank_squierRadical_of_sum_eq_zero (m : ℕ) (t : Kˣ)
    (hsum : ∑ j ∈ Finset.range (m + 2), (t : K) ^ j = 0) :
    Module.finrank K (squierRadical (m + 1) (t : K)) = 1 := by
  rw [squierRadical_eq_span_of_sum_eq_zero m t hsum]
  exact finrank_span_singleton (squierAdjointVec_ne_zero m t)

/-- **Subrepresentation dichotomy over a field**: every `BraidGroup n`-invariant `K`-subspace `W`
of `Fin (n - 1) → K` under `reducedBurauColRep n t` satisfies `W = ⊤` or
`W ≤ squierRadical (n - 1) (t : K)`. -/
theorem eq_top_or_le_squierRadical_of_invariant {n : ℕ} (t : Kˣ)
    (W : Submodule K (Fin (n - 1) → K))
    (hW : ∀ b : BraidGroup n, ∀ v ∈ W, reducedBurauColRep n t b v ∈ W) :
    W = ⊤ ∨ W ≤ squierRadical (n - 1) (t : K) := by
  by_cases hle : W ≤ squierRadical (n - 1) (t : K)
  · exact Or.inr hle
  · refine Or.inl (eq_top_iff.mpr ?_)
    have hex : ∃ v ∈ W, ∃ i₀ : Fin (n - 1), reducedBurauColRow (t : K) i₀ ⬝ᵥ v ≠ 0 := by
      by_contra! hall
      exact hle fun v hv ↦ (mem_squierRadical_pred_iff n (t : K) v).mpr (hall v hv)
    obtain ⟨v, hvW, i₀, hc⟩ := hex
    have hstep (i : Fin (n - 1)) {w : Fin (n - 1) → K} (hw : w ∈ W) :
        (reducedBurauColRow (t : K) i ⬝ᵥ w) • Pi.single i (1 : K) ∈ W := by
      have hsig := hW (BraidGroup.sigma i) w hw
      rw [reducedBurauColRep_sigma_apply] at hsig
      simpa only [sub_sub_cancel] using W.sub_mem hw hsig
    have hi₀ : Pi.single i₀ (1 : K) ∈ W := by
      simpa only [inv_smul_smul₀ hc] using
        W.smul_mem (reducedBurauColRow (t : K) i₀ ⬝ᵥ v)⁻¹ (hstep i₀ hvW)
    have hdown : ∀ d : ℕ, ∀ k : Fin (n - 1), (k : ℕ) + d = (i₀ : ℕ) →
        Pi.single k (1 : K) ∈ W := by
      intro d; induction d with
      | zero => intro k hk; rwa [show k = i₀ from Fin.ext (by omega)]
      | succ d ih =>
        intro k hk
        let k1 : Fin (n - 1) := ⟨(k : ℕ) + 1, by have := i₀.isLt; omega⟩
        have hmem := hstep k (ih k1 (by simp [k1]; omega))
        rw [dotProduct_single_one, reducedBurauColRow_of_succ (t : K) rfl] at hmem
        simpa only [inv_smul_smul₀ (neg_ne_zero.mpr t.ne_zero)] using W.smul_mem (-(t : K))⁻¹ hmem
    have hall_single : ∀ j : Fin (n - 1), Pi.single j (1 : K) ∈ W := by
      intro ⟨j, hj⟩; induction j with
      | zero => exact hdown i₀ ⟨0, i₀.pos⟩ (zero_add _)
      | succ j ih =>
        have hmem := hstep ⟨j + 1, hj⟩ (ih (by omega))
        rw [dotProduct_single_one, reducedBurauColRow_of_succ_rev (t : K) rfl, neg_one_smul] at hmem
        simpa only [neg_neg] using W.neg_mem hmem
    intro x _
    rw [show x = ∑ j : Fin (n - 1), x j • Pi.single j (1 : K) by
      ext j; simp [Finset.sum_apply, Pi.single_apply]]
    exact W.sum_mem fun j _ ↦ W.smul_mem (x j) (hall_single j)

/-- Squier's radical is `BraidGroup n`-invariant under `reducedBurauColRep n t`. -/
theorem squierRadical_invariant (n : ℕ) (t : Kˣ) :
    ∀ b : BraidGroup n, ∀ v ∈ squierRadical (n - 1) (t : K),
      reducedBurauColRep n t b v ∈ squierRadical (n - 1) (t : K) := by
  intro b v hv
  rwa [(forall_reducedBurauColRep_eq_self_iff_mem_squierRadical t v).symm.mp hv b]

/-- Complete invariant subspace lattice when `∑ j ∈ Finset.range (m + 2), (t : K) ^ j ≠ 0`:
every subrepresentation of `reducedBurauColRep (m + 2) t` is `⊥` or `⊤`. -/
theorem subrepresentation_eq_bot_or_eq_top_of_sum_ne_zero {m : ℕ} (t : Kˣ)
    (hsum : ∑ j ∈ Finset.range (m + 2), (t : K) ^ j ≠ 0)
    (W : Subrepresentation (reducedBurauColRep (m + 2) t)) :
    W = ⊥ ∨ W = ⊤ := by
  rcases eq_top_or_le_squierRadical_of_invariant t W.toSubmodule
      (fun b v hv ↦ W.apply_mem_toSubmodule b hv) with htop | hle
  · exact Or.inr (Subrepresentation.toSubmodule_injective
      (htop.trans Subrepresentation.toSubmodule_top.symm))
  · change W.toSubmodule ≤ squierRadical (m + 1) (t : K) at hle
    rw [(squierRadical_eq_bot_iff m t).mpr hsum, le_bot_iff] at hle
    exact Or.inl (Subrepresentation.toSubmodule_injective
      (hle.trans Subrepresentation.toSubmodule_bot.symm))

/-- Squier's radical packaged as a `Subrepresentation` of `reducedBurauColRep n t`. -/
def squierRadicalSubrep (n : ℕ) (t : Kˣ) : Subrepresentation (reducedBurauColRep n t) where
  toSubmodule := squierRadical (n - 1) (t : K)
  apply_mem_toSubmodule b _ hv := squierRadical_invariant n t b _ hv

/-- Underlying submodule of `squierRadicalSubrep n t` is `squierRadical (n - 1) (t : K)`. -/
@[simp] theorem squierRadicalSubrep_toSubmodule (n : ℕ) (t : Kˣ) :
    (squierRadicalSubrep n t).toSubmodule = squierRadical (n - 1) (t : K) := (rfl)

/-- Complete invariant subspace lattice when `∑ j ∈ Finset.range (m + 2), (t : K) ^ j = 0`:
every subrepresentation of `reducedBurauColRep (m + 2) t` is `⊥`, `squierRadicalSubrep (m + 2) t`,
or `⊤`. -/
theorem subrepresentation_dichotomy_of_sum_eq_zero {m : ℕ} (t : Kˣ)
    (hsum : ∑ j ∈ Finset.range (m + 2), (t : K) ^ j = 0)
    (W : Subrepresentation (reducedBurauColRep (m + 2) t)) :
    W = ⊥ ∨ W = squierRadicalSubrep (m + 2) t ∨ W = ⊤ := by
  rcases eq_top_or_le_squierRadical_of_invariant t W.toSubmodule
      (fun b v hv ↦ W.apply_mem_toSubmodule b hv) with htop | hle
  · exact Or.inr (Or.inr (Subrepresentation.toSubmodule_injective
      (htop.trans Subrepresentation.toSubmodule_top.symm)))
  · by_cases hbot : W.toSubmodule = ⊥
    · exact Or.inl (Subrepresentation.toSubmodule_injective
        (hbot.trans Subrepresentation.toSubmodule_bot.symm))
    · obtain ⟨v, hvW, hv0⟩ := W.toSubmodule.ne_bot_iff.mp hbot
      have hspan := (Submodule.span_singleton_le_iff_mem v W.toSubmodule).mpr hvW
      have hrad : K ∙ v = squierRadical (m + 1) (t : K) := Submodule.eq_of_le_of_finrank_eq
        (hspan.trans hle) ((finrank_span_singleton hv0).trans
          (finrank_squierRadical_of_sum_eq_zero m t hsum).symm)
      exact Or.inr (Or.inl (Subrepresentation.toSubmodule_injective
        (le_antisymm hle (hrad ▸ hspan) : W.toSubmodule = squierRadical (m + 1) (t : K))))

/-- When `2 ≤ m + 1` (`n ≥ 3`) and `∑ j ∈ Finset.range (m + 2), (t : K) ^ j = 0`,
`squierRadical (m + 1) (t : K)` is strictly between `⊥` and `⊤`. -/
theorem squierRadical_ne_bot_and_ne_top_of_sum_eq_zero {m : ℕ} (hm : 2 ≤ m + 1) (t : Kˣ)
    (hsum : ∑ j ∈ Finset.range (m + 2), (t : K) ^ j = 0) :
    squierRadical (m + 1) (t : K) ≠ ⊥ ∧ squierRadical (m + 1) (t : K) ≠ ⊤ := by
  refine ⟨fun hbot ↦ (squierRadical_eq_bot_iff m t).mp hbot hsum, fun htop ↦ ?_⟩
  have h1 := finrank_squierRadical_of_sum_eq_zero m t hsum
  rw [htop, finrank_top, Module.finrank_fin_fun] at h1; omega

/-- On `n = 2` strands, `reducedBurauColRep 2 t` is irreducible over `K` for every `t : Kˣ`. -/
theorem isSimpleModule_reducedBurauColRep_two (t : Kˣ) :
    IsSimpleModule K[BraidGroup 2] (reducedBurauColRep 2 t).asModule := by
  rw [← Representation.irreducible_iff_isSimpleModule_asModule]
  exact Representation.isIrreducible_of_finrank_eq_one _ (Module.finrank_fin_fun K)

/-- On `n = 2` strands (`m = 1`), `reducedBurau 1 t` is irreducible over `K` for every `t : Kˣ`. -/
theorem isSimpleModule_reducedBurau_one (t : Kˣ) :
    IsSimpleModule K[BraidGroup 2] (reducedBurau 1 t).asModule := by
  rw [← Representation.irreducible_iff_isSimpleModule_asModule]
  exact Representation.isIrreducible_of_finrank_eq_one _ (Module.finrank_fin_fun K)

/-- **Formanek's sharp irreducibility criterion** (Burau-column model): for `3 ≤ n` and any field
`K` and unit `t : Kˣ`, `(reducedBurauColRep n t).asModule` is simple over `K[BraidGroup n]` iff
`∑ j ∈ Finset.range n, (t : K) ^ j ≠ 0`. -/
theorem isSimpleModule_reducedBurauColRep_iff {n : ℕ} (hn : 3 ≤ n) (t : Kˣ) :
    IsSimpleModule K[BraidGroup n] (reducedBurauColRep n t).asModule ↔
      ∑ j ∈ Finset.range n, (t : K) ^ j ≠ 0 := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 3 := ⟨n - 3, by omega⟩
  rw [← Representation.irreducible_iff_isSimpleModule_asModule]
  refine ⟨fun hirr hsum ↦ ?_, fun hsum ↦ ?_⟩
  · have hproper := squierRadical_ne_bot_and_ne_top_of_sum_eq_zero (m := m + 1) (by omega) t hsum
    rcases hirr.eq_bot_or_eq_top (squierRadicalSubrep (m + 3) t) with hbot | htop
    · exact hproper.1 (congrArg Subrepresentation.toSubmodule hbot)
    · exact hproper.2 (congrArg Subrepresentation.toSubmodule htop)
  · have hne : Nonempty (Fin (m + 3 - 1)) := ⟨⟨0, by omega⟩⟩
    have hnt : Nontrivial (Fin (m + 3 - 1) → K) := Function.nontrivial
    have hsubnt : Nontrivial (Subrepresentation (reducedBurauColRep (m + 3) t)) :=
      Subrepresentation.instNontrivial
    exact ⟨fun W ↦ subrepresentation_eq_bot_or_eq_top_of_sum_ne_zero (m := m + 1) t hsum W⟩

/-- **Formanek's sharp irreducibility criterion** (tail-coordinate model): for every `m : ℕ` and
unit `t : Kˣ`, `(reducedBurau (m + 2) t).asModule` is simple over `K[BraidGroup (m + 3)]` iff
`∑ j ∈ Finset.range (m + 3), (t : K) ^ j ≠ 0`. -/
theorem isSimpleModule_reducedBurau_iff (m : ℕ) (t : Kˣ) :
    IsSimpleModule K[BraidGroup (m + 3)] (reducedBurau (m + 2) t).asModule ↔
      ∑ j ∈ Finset.range (m + 3), (t : K) ^ j ≠ 0 := by
  rw [← isSimpleModule_reducedBurauColRep_iff (by omega : 3 ≤ m + 3) t,
    ← Representation.irreducible_iff_isSimpleModule_asModule,
    ← Representation.irreducible_iff_isSimpleModule_asModule]
  exact ⟨Representation.isIrreducible_of_linearEquiv
      (reducedBurauColLinearEquiv (m + 2) (t : K)).symm
      (fun b v ↦ (reducedBurauColEquiv (m + 2) t).symm.toIntertwiningMap.isIntertwining _ _ b v),
    Representation.isIrreducible_of_linearEquiv (reducedBurauColLinearEquiv (m + 2) (t : K))
      (fun b v ↦ (reducedBurauColEquiv (m + 2) t).toIntertwiningMap.isIntertwining _ _ b v)⟩

end Field

/-! ### Concrete `[Nontrivial]` witnesses on `n = 4` strands over `ℚ` -/

/-- Positive irreducibility witness on `n = 4` strands over `ℚ` at `t = 2`. -/
theorem isSimpleModule_reducedBurauColRep_four_rat_two :
    IsSimpleModule ℚ[BraidGroup 4]
      (reducedBurauColRep 4 (Units.mk0 (2 : ℚ) (by norm_num))).asModule := by
  rw [isSimpleModule_reducedBurauColRep_iff (by omega : 3 ≤ 4)]; norm_num [Finset.sum_range_succ]

/-- Negative (reducible) witness on `n = 4` strands over `ℚ` at `t = -1`. -/
theorem not_isSimpleModule_reducedBurauColRep_four_rat_neg_one :
    ¬ IsSimpleModule ℚ[BraidGroup 4] (reducedBurauColRep 4 (-1 : ℚˣ)).asModule := by
  rw [isSimpleModule_reducedBurauColRep_iff (by omega : 3 ≤ 4)]; norm_num [Finset.sum_range_succ]

/-- Positive `[Nontrivial]` radical witness on `n = 4` strands over `ℚ` at `t = -1`: the nonzero
adjoint vector `squierAdjointVec 3 (-1)` lies in `squierRadical 3 (-1)`. -/
theorem exists_nontrivial_mem_squierRadical_four_rat_neg_one :
    ∃ v : Fin 3 → ℚ, v ≠ 0 ∧ v ∈ squierRadical 3 (-1 : ℚ) :=
  ⟨squierAdjointVec 3 ((-1 : ℚˣ) : ℚ), squierAdjointVec_ne_zero 2 (-1 : ℚˣ),
    (squierAdjointVec_mem_squierRadical_iff 2 (-1 : ℚ)).mpr (by norm_num [Finset.sum_range_succ])⟩

/-- Negative `[Nontrivial]` radical witness on `n = 4` strands over `ℚ` at `t = -1`:
`Pi.single 0 1` lies outside `squierRadical 3 (-1)`. -/
theorem exists_not_mem_squierRadical_four_rat_neg_one :
    ∃ v : Fin 3 → ℚ, v ∉ squierRadical 3 (-1 : ℚ) := by
  refine ⟨Pi.single 0 1, ?_⟩
  rw [mem_squierRadical_pred_iff 4 (-1 : ℚ)]
  intro h
  have h1 := h (1 : Fin 3)
  rw [dotProduct_single_one, reducedBurauColRow_of_succ_rev (-1 : ℚ) rfl] at h1
  norm_num at h1

end TauCeti.KnotTheory
