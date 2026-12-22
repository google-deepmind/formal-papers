module

public import PaperLib.NumericalAnalysis.LinearAlgebra.BlockBidiagonal
public import PaperLib.NumericalAnalysis.TimeIntegration.Parareal
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Parareal Time-Parallel Iteration and Strictly Lower-Triangular Toeplitz Contraction

Reusable time-parallel theory for the discrete Parareal time-parallel multiple-shooting algorithm
on arbitrary seminormed additive commutative groups, together with constant-subdiagonal
specialization of `Matrix.blockBidiagNeg` / `Matrix.blockBidiagPosInv` and the algebraic and
operator-norm theory of strict subdiagonal shifts and strictly lower-triangular geometric Toeplitz
matrices over rings and over `ℝ`.

## Main declarations

- `NumericalAnalysis.Parareal.descProd_const`,
  `NumericalAnalysis.Parareal.blockBidiagPosInv_const_apply`,
  `NumericalAnalysis.Parareal.isUnit_blockBidiagNeg`,
  `NumericalAnalysis.Parareal.blockBidiagNeg_inv`,
  `NumericalAnalysis.Parareal.blockBidiagNeg_const_inv_apply`: constant-sequence descending product
  reduction, unitness and nonsingular inverse formulas for `Matrix.blockBidiagNeg`.
- `NumericalAnalysis.Parareal.subdiagShiftMatrix`,
  `NumericalAnalysis.Parareal.strictLowerToeplitz`,
  `NumericalAnalysis.Parareal.blockBidiagPosInv_const_mul_subdiagShiftMatrix`,
  `NumericalAnalysis.Parareal.strictLowerToeplitz_pow_apply`,
  `NumericalAnalysis.Parareal.strictLowerToeplitz_pow_eq_zero`: strict subdiagonal shift
  $S_n(\alpha)$, strictly lower-triangular geometric Toeplitz matrix $T_n(\beta)$, factorization
  $B_+^{-1}(n, \beta) S_n(\alpha) = \alpha \cdot T_n(\beta)$, closed-form entrywise powers via
  Pascal's hockey-stick identity, and finite-step nilpotency $T_n(\beta)^n = 0$ over rings.
- `NumericalAnalysis.Parareal.strictLowerToeplitz_pow_nonneg`,
  `NumericalAnalysis.Parareal.sum_abs_strictLowerToeplitz_pow_le`,
  `NumericalAnalysis.Parareal.linfty_opNorm_strictLowerToeplitz_pow_le`,
  `NumericalAnalysis.Parareal.strictLowerToeplitz_pow_mulVec_le`: entrywise nonnegativity,
  row-sum bounds, $\ell^\infty$ operator-norm contraction estimates, and entrywise vector bounds
  over `ℝ`.
- `NumericalAnalysis.Parareal.pararealError`,
  `NumericalAnalysis.Parareal.pararealError_eq_zero_of_le`,
  `NumericalAnalysis.Parareal.norm_pararealIter_le_sum`,
  `NumericalAnalysis.Parareal.norm_pararealIter_le_of_growth`,
  `NumericalAnalysis.Parareal.pararealError_norm_le_vec`,
  `NumericalAnalysis.Parareal.pararealError_sup_le`: Parareal error relative to `seqTraj` /
  `pararealIter` on seminormed groups, finite-step termination, growth stability, entrywise
  Toeplitz-power error domination, and the Gander–Vandewalle contraction estimate.

## References

* Gobinda Garai, Bankim C. Mandal, *Linear and Nonlinear Parareal Methods for the Cahn-Hilliard
  Equation*, arXiv:2304.14074 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace NumericalAnalysis.Parareal

/-! ### Part 1: Bidiagonal Shift and Strictly Lower-Triangular Toeplitz Matrices -/

section RingMatrices

variable {R : Type*} [Ring R]

/-- Descending product of a constant sequence equals the ordinary ring power:
`Matrix.descProd (fun _ ↦ β) q d = β ^ d`. -/
lemma descProd_const (β : R) (q d : ℕ) :
    Matrix.descProd (fun _ : ℕ ↦ β) q d = β ^ d := by
  induction d with
  | zero => simp
  | succ d ih => simp [ih, pow_succ']

/-- Explicit entrywise formula for the positive lower-triangular inverse
`Matrix.blockBidiagPosInv n (fun _ ↦ β)`. -/
lemma blockBidiagPosInv_const_apply (n : ℕ) (β : R) (i j : Fin n) :
    Matrix.blockBidiagPosInv n (fun _ ↦ β) i j =
      if j.val ≤ i.val then β ^ (i.val - j.val) else 0 := by
  by_cases hij : j.val ≤ i.val
  · rw [Matrix.blockBidiagPosInv_apply_of_le n _ hij, ite_eq_left hij, descProd_const]
  · rw [Matrix.blockBidiagPosInv_apply_of_lt n _ (Fin.val_fin_lt.mp (lt_of_not_ge hij)),
      ite_eq_right hij]

/-- Invertibility (unitness) of `Matrix.blockBidiagNeg n Λ` over any ring `R`. -/
theorem isUnit_blockBidiagNeg (n : ℕ) (Λ : ℕ → R) : IsUnit (Matrix.blockBidiagNeg n Λ) :=
  ⟨⟨Matrix.blockBidiagNeg n Λ, Matrix.blockBidiagPosInv n Λ,
    Matrix.blockBidiagNeg_mul_blockBidiagPosInv n Λ,
    Matrix.blockBidiagPosInv_mul_blockBidiagNeg n Λ⟩, rfl⟩

/-- Strict subdiagonal shift matrix $S_n(\alpha) \in R^{n \times n}$ with $\alpha$ on the first
subdiagonal ($i = j + 1$) and $0$ elsewhere. -/
def subdiagShiftMatrix (n : ℕ) (α : R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ if i.val = j.val + 1 then α else 0

/-- Definitional unfolding of `subdiagShiftMatrix`. -/
lemma subdiagShiftMatrix_def (n : ℕ) (α : R) :
    subdiagShiftMatrix n α = Matrix.of (fun i j ↦ if i.val = j.val + 1 then α else 0) := by
  rfl

/-- Entrywise evaluation of `subdiagShiftMatrix`. -/
@[simp, grind =]
lemma subdiagShiftMatrix_apply (n : ℕ) (α : R) (i j : Fin n) :
    subdiagShiftMatrix n α i j = if i.val = j.val + 1 then α else 0 := by
  rfl

/-- Relates `subdiagShiftMatrix n α` to `1 - Matrix.blockBidiagNeg n (fun _ ↦ α)`. -/
lemma subdiagShiftMatrix_eq_one_sub_blockBidiagNeg (n : ℕ) (α : R) :
    subdiagShiftMatrix n α = 1 - Matrix.blockBidiagNeg n (fun _ ↦ α) := by
  ext i j
  rw [Matrix.sub_apply, subdiagShiftMatrix_apply]
  by_cases h1 : i.val = j.val
  · have hij : i = j := Fin.ext h1
    subst hij
    simp
  · have hij : i ≠ j := fun h ↦ h1 (congrArg Fin.val h)
    by_cases h2 : i.val = j.val + 1
    · rw [ite_eq_left h2, Matrix.one_apply_ne hij,
        Matrix.blockBidiagNeg_apply_subdiag n (fun _ ↦ α) h2, zero_sub, neg_neg]
    · simp [h1, h2, Matrix.one_apply_ne hij]

/-- Strictly lower-triangular geometric Toeplitz matrix $T_n(\beta) \in R^{n \times n}$ with
$(i, j)$ entry $\beta^{i - j - 1}$ for $j < i$ and $0$ for $i \le j$. -/
def strictLowerToeplitz (n : ℕ) (β : R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ if j.val < i.val then β ^ (i.val - j.val - 1) else 0

/-- Definitional unfolding of `strictLowerToeplitz`. -/
lemma strictLowerToeplitz_def (n : ℕ) (β : R) :
    strictLowerToeplitz n β =
      Matrix.of (fun i j ↦ if j.val < i.val then β ^ (i.val - j.val - 1) else 0) := by
  rfl

/-- Entrywise evaluation of `strictLowerToeplitz`. -/
@[simp, grind =]
lemma strictLowerToeplitz_apply (n : ℕ) (β : R) (i j : Fin n) :
    strictLowerToeplitz n β i j = if j.val < i.val then β ^ (i.val - j.val - 1) else 0 := by
  rfl


/-- Entrywise closed-form formula for positive matrix powers $T_n(\beta)^k$ ($k \ge 1$) via
Pascal's hockey-stick identity over any ring `R`. -/
theorem strictLowerToeplitz_pow_apply (n : ℕ) (β : R) :
    ∀ {k : ℕ}, 1 ≤ k → ∀ i j : Fin n,
      (strictLowerToeplitz n β ^ k) i j =
        if j.val + k ≤ i.val then
          ((Nat.choose (i.val - j.val - 1) (k - 1) : ℕ) : R) * β ^ (i.val - j.val - k)
        else 0
  | 0, hk, _, _ => absurd hk (by omega)
  | 1, _, i, j => by
    simp only [pow_one, strictLowerToeplitz_apply, Nat.sub_self, Nat.choose_zero_right,
      Nat.cast_one, one_mul]
    congr 1
  | k + 2, _, i, j => by
    have ih := strictLowerToeplitz_pow_apply n β (k := k + 1) (by omega)
    rw [pow_succ', Matrix.mul_apply]
    have hterm : ∀ r : Fin n,
        strictLowerToeplitz n β i r * (strictLowerToeplitz n β ^ (k + 1)) r j =
          if j.val + (k + 1) ≤ r.val ∧ r.val < i.val then
            ((Nat.choose (r.val - j.val - 1) k : ℕ) : R) * β ^ (i.val - j.val - (k + 2))
          else 0 := by
      intro r
      rw [strictLowerToeplitz_apply, ih r j]
      by_cases h1 : r.val < i.val
      · by_cases h2 : j.val + (k + 1) ≤ r.val
        · have hexp :
              (i.val - r.val - 1) + (r.val - j.val - (k + 1)) = i.val - j.val - (k + 2) := by
            omega
          simp only [h1, h2, Nat.add_sub_cancel, and_self, ite_true]
          rw [← mul_assoc, (Nat.cast_commute (Nat.choose (r.val - j.val - 1) k)
            (β ^ (i.val - r.val - 1))).symm.eq, mul_assoc, ← pow_add, hexp]
        · simp [h1, h2]
      · simp [h1]
    simp_rw [hterm]
    by_cases hij : j.val + (k + 2) ≤ i.val
    · have hfilter :
          (∑ r : Fin n,
            if j.val + (k + 1) ≤ r.val ∧ r.val < i.val then
              ((Nat.choose (r.val - j.val - 1) k : ℕ) : R) * β ^ (i.val - j.val - (k + 2))
            else 0) =
            (∑ r ∈ Finset.Ico (j.val + (k + 1)) i.val,
              ((Nat.choose (r - j.val - 1) k : ℕ) : R)) * β ^ (i.val - j.val - (k + 2)) := by
        rw [Finset.sum_mul, ← Finset.sum_filter]
        refine Finset.sum_bij (fun r _ ↦ r.val) ?_ ?_ ?_ ?_
        · intro r hr
          rw [Finset.mem_filter] at hr
          exact Finset.mem_Ico.mpr hr.2
        · intro r₁ _ r₂ _ h
          exact Fin.ext h
        · intro m hm
          rw [Finset.mem_Ico] at hm
          refine ⟨⟨m, hm.2.trans i.isLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩, rfl⟩
        · intro r _
          rfl
      rw [hfilter, ite_eq_left hij]
      have hk1 : k + 2 - 1 = k + 1 := by omega
      rw [hk1]
      have hcast_sum :
          (∑ r ∈ Finset.Ico (j.val + (k + 1)) i.val, ((Nat.choose (r - j.val - 1) k : ℕ) : R)) =
            ((∑ m ∈ Finset.Icc k (i.val - j.val - 2), Nat.choose m k : ℕ) : R) := by
        rw [Nat.cast_sum]
        refine Finset.sum_bij (fun r _ ↦ r - j.val - 1) ?_ ?_ ?_ ?_
        · intro r hr
          rw [Finset.mem_Ico] at hr
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        · intro r₁ hr₁ r₂ hr₂ h
          rw [Finset.mem_Ico] at hr₁ hr₂
          omega
        · intro m hm
          rw [Finset.mem_Icc] at hm
          refine ⟨m + j.val + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro r _
          rfl
      have hhockey := Nat.sum_Icc_choose (i.val - j.val - 2) k
      have hsub1 : (i.val - j.val - 2) + 1 = i.val - j.val - 1 := by omega
      rw [hsub1] at hhockey
      rw [hcast_sum, hhockey]
    · have hzero :
          (∑ r : Fin n,
            if j.val + (k + 1) ≤ r.val ∧ r.val < i.val then
              ((Nat.choose (r.val - j.val - 1) k : ℕ) : R) * β ^ (i.val - j.val - (k + 2))
            else 0) = 0 :=
        Finset.sum_eq_zero fun r _ ↦ ite_eq_right (by omega)
      rw [hzero, ite_eq_right hij]

/-- Finite-step nilpotency of the strictly lower-triangular Toeplitz matrix: $T_n(\beta)^n = 0$
over any ring `R`. -/
theorem strictLowerToeplitz_pow_eq_zero (n : ℕ) (β : R) :
    strictLowerToeplitz n β ^ n = 0 := by
  cases n with
  | zero => exact Subsingleton.elim _ _
  | succ m =>
    ext i j
    rw [strictLowerToeplitz_pow_apply (m + 1) β (by omega) i j, Matrix.zero_apply]
    exact ite_eq_right (by have := i.isLt; omega)

end RingMatrices

section CommRingMatrices

variable {R : Type*} [CommRing R]

/-- Nonsingular inverse formula `(Matrix.blockBidiagNeg n Λ)⁻¹ = Matrix.blockBidiagPosInv n Λ`
over any commutative ring `R`. -/
theorem blockBidiagNeg_inv (n : ℕ) (Λ : ℕ → R) :
    (Matrix.blockBidiagNeg n Λ)⁻¹ = Matrix.blockBidiagPosInv n Λ :=
  Matrix.inv_eq_right_inv (Matrix.blockBidiagNeg_mul_blockBidiagPosInv n Λ)

/-- Entrywise closed-form inverse of the constant-subdiagonal lower bidiagonal matrix
`Matrix.blockBidiagNeg n (fun _ ↦ β)` over any commutative ring `R`. -/
theorem blockBidiagNeg_const_inv_apply (n : ℕ) (β : R) (i j : Fin n) :
    (Matrix.blockBidiagNeg n (fun _ ↦ β))⁻¹ i j =
      if j.val ≤ i.val then β ^ (i.val - j.val) else 0 := by
  rw [blockBidiagNeg_inv, blockBidiagPosInv_const_apply]

/-- Explicit matrix factorization
`Matrix.blockBidiagPosInv n (fun _ ↦ β) * subdiagShiftMatrix n α = α • strictLowerToeplitz n β`
over any commutative ring `R`. -/
theorem blockBidiagPosInv_const_mul_subdiagShiftMatrix (n : ℕ) (α β : R) :
    Matrix.blockBidiagPosInv n (fun _ ↦ β) * subdiagShiftMatrix n α =
      α • strictLowerToeplitz n β := by
  ext i j
  rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, strictLowerToeplitz_apply]
  by_cases hij : j.val < i.val
  · have hsucc_lt : j.val + 1 < n := by omega
    let r₀ : Fin n := ⟨j.val + 1, hsucc_lt⟩
    rw [Finset.sum_eq_single r₀]
    · have hr0_eq : r₀.val = j.val + 1 := rfl
      have hr0_le : r₀.val ≤ i.val := by omega
      have hexp : i.val - r₀.val = i.val - j.val - 1 := by dsimp [r₀]; omega
      rw [blockBidiagPosInv_const_apply, subdiagShiftMatrix_apply, ite_eq_left hr0_le,
        ite_eq_left hr0_eq, ite_eq_left hij, hexp, mul_comm]
    · intro r _ hne
      have hr_ne : r.val ≠ j.val + 1 := fun h ↦ hne (Fin.ext h)
      rw [subdiagShiftMatrix_apply, ite_eq_right hr_ne, mul_zero]
    · intro hr0
      exact absurd (Finset.mem_univ r₀) hr0
  · rw [ite_eq_right hij, mul_zero]
    exact Finset.sum_eq_zero fun r _ ↦ by
      by_cases hr : r.val = j.val + 1
      · have hnot : ¬ r.val ≤ i.val := by omega
        rw [blockBidiagPosInv_const_apply, subdiagShiftMatrix_apply, ite_eq_right hnot, zero_mul]
      · rw [subdiagShiftMatrix_apply, ite_eq_right hr, mul_zero]

end CommRingMatrices

section RealToeplitzBounds

/-- Entrywise nonnegativity of every matrix power $T_n(\beta)^k$ over `ℝ` when `0 ≤ β`. -/
theorem strictLowerToeplitz_pow_nonneg (n : ℕ) {β : ℝ} (hβ : 0 ≤ β) :
    ∀ (k : ℕ) (i j : Fin n), 0 ≤ (strictLowerToeplitz n β ^ k) i j
  | 0, i, j => by
    rw [pow_zero, Matrix.one_apply]
    split_ifs <;> norm_num
  | k + 1, i, j => by
    rw [strictLowerToeplitz_pow_apply n β (by omega) i j]
    split_ifs
    · positivity
    · exact le_rfl

/-- Row-sum contraction bound for $T_n(\beta)^k$ over `ℝ` when `1 ≤ n` and `0 ≤ β < 1`. -/
theorem sum_abs_strictLowerToeplitz_pow_le {n : ℕ} (hn : 1 ≤ n) {β : ℝ} (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) (k : ℕ) :
    ∀ i : Fin n, ∑ j : Fin n, |(strictLowerToeplitz n β ^ k) i j| ≤
      min (((1 - β ^ (n - 1)) / (1 - β)) ^ k) (Nat.choose (n - 1) k) := by
  have h1mβ : 0 < 1 - β := sub_pos.mpr hβ1
  have hgeom_nonneg : 0 ≤ (1 - β ^ (n - 1)) / (1 - β) :=
    div_nonneg (sub_nonneg.mpr (pow_le_one₀ hβ0 hβ1.le)) h1mβ.le
  have hpow1_row : ∀ i : Fin n,
      ∑ j : Fin n, |(strictLowerToeplitz n β) i j| ≤ (1 - β ^ (n - 1)) / (1 - β) := by
    intro i
    have hrow : ∑ j : Fin n, |(strictLowerToeplitz n β) i j| = ∑ m ∈ Finset.range i.val, β ^ m := by
      have hterm : ∀ j : Fin n,
          |(strictLowerToeplitz n β) i j| =
            if j.val < i.val then β ^ (i.val - j.val - 1) else 0 := by
        intro j
        rw [strictLowerToeplitz_apply]
        split_ifs
        · exact abs_of_nonneg (pow_nonneg hβ0 _)
        · exact abs_zero
      simp_rw [hterm, ← Finset.sum_filter]
      refine Finset.sum_bij (fun j _ ↦ i.val - j.val - 1) ?_ ?_ ?_ ?_
      · intro j hj
        rw [Finset.mem_filter] at hj
        exact Finset.mem_range.mpr (by omega)
      · intro j₁ hj₁ j₂ hj₂ h
        rw [Finset.mem_filter] at hj₁ hj₂
        exact Fin.ext (by omega)
      · intro m hm
        rw [Finset.mem_range] at hm
        have hlt : i.val - 1 - m < n := by have := i.isLt; omega
        refine ⟨⟨i.val - 1 - m, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
          ?_⟩
        dsimp
        omega
      · intro j _
        rfl
    rw [hrow]
    have hle_sum : ∑ m ∈ Finset.range i.val, β ^ m ≤ ∑ m ∈ Finset.range (n - 1), β ^ m :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by have := i.isLt; omega))
        fun _ _ _ ↦ pow_nonneg hβ0 _
    have hgeom : (∑ m ∈ Finset.range (n - 1), β ^ m) = (1 - β ^ (n - 1)) / (1 - β) := by
      have hm := geom_sum_mul_neg β (n - 1)
      exact eq_div_of_mul_eq h1mβ.ne' hm
    exact hle_sum.trans_eq hgeom
  have hgeom_bound : ∀ (m : ℕ) (i : Fin n),
      ∑ j : Fin n, |(strictLowerToeplitz n β ^ m) i j| ≤
        ((1 - β ^ (n - 1)) / (1 - β)) ^ m := by
    intro m
    induction m with
    | zero =>
      intro i
      simp only [pow_zero, Matrix.one_apply, abs_ite, abs_one, abs_zero, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte, le_refl]
    | succ m ih =>
      intro i
      rw [pow_succ']
      calc ∑ j : Fin n, |(strictLowerToeplitz n β * strictLowerToeplitz n β ^ m) i j|
          = ∑ j : Fin n, |∑ r : Fin n, (strictLowerToeplitz n β) i r *
              (strictLowerToeplitz n β ^ m) r j| := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Matrix.mul_apply]
        _ ≤ ∑ j : Fin n, ∑ r : Fin n,
              |(strictLowerToeplitz n β) i r * (strictLowerToeplitz n β ^ m) r j| :=
            Finset.sum_le_sum fun j _ ↦ Finset.abs_sum_le_sum_abs _ _
        _ = ∑ r : Fin n, |(strictLowerToeplitz n β) i r| *
              ∑ j : Fin n, |(strictLowerToeplitz n β ^ m) r j| := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ abs_mul _ _
        _ ≤ ∑ r : Fin n, |(strictLowerToeplitz n β) i r| *
              ((1 - β ^ (n - 1)) / (1 - β)) ^ m :=
            Finset.sum_le_sum fun r _ ↦
              mul_le_mul_of_nonneg_left (ih r) (abs_nonneg _)
        _ = (∑ r : Fin n, |(strictLowerToeplitz n β) i r|) *
              ((1 - β ^ (n - 1)) / (1 - β)) ^ m := (Finset.sum_mul _ _ _).symm
        _ ≤ ((1 - β ^ (n - 1)) / (1 - β)) * ((1 - β ^ (n - 1)) / (1 - β)) ^ m :=
            mul_le_mul_of_nonneg_right (hpow1_row i) (pow_nonneg hgeom_nonneg m)
        _ = ((1 - β ^ (n - 1)) / (1 - β)) ^ (m + 1) := (pow_succ' _ m).symm
  have hbinom_bound : ∀ i : Fin n,
      ∑ j : Fin n, |(strictLowerToeplitz n β ^ k) i j| ≤ (Nat.choose (n - 1) k : ℝ) := by
    intro i
    cases k with
    | zero =>
      simp only [pow_zero, Matrix.one_apply, abs_ite, abs_one, abs_zero, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte, Nat.choose_zero_right, Nat.cast_one, le_refl]
    | succ m =>
      have hterm_le : ∀ j : Fin n,
          |(strictLowerToeplitz n β ^ (m + 1)) i j| ≤
            if j.val + (m + 1) ≤
              i.val then ((Nat.choose (i.val - j.val - 1) m : ℕ) : ℝ) else 0 := by
        intro j
        rw [strictLowerToeplitz_pow_apply n β (by omega) i j]
        split_ifs
        · rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hβ0 _))]
          exact mul_le_of_le_one_right (Nat.cast_nonneg _) (pow_le_one₀ hβ0 hβ1.le)
        · rw [abs_zero]
      have hsum_le := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hterm_le j
      have hbinom_row :
          (∑ j : Fin n,
            if j.val + (m + 1) ≤ i.val then ((Nat.choose (i.val - j.val - 1) m : ℕ) : ℝ) else 0) =
            ((Nat.choose i.val (m + 1) : ℕ) : ℝ) := by
        rw [← Finset.sum_filter]
        by_cases hm_le : m + 1 ≤ i.val
        · have hcast :
              (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val + (m + 1) ≤ i.val),
                ((Nat.choose (i.val - j.val - 1) m : ℕ) : ℝ)) =
                ((∑ r ∈ Finset.Icc m (i.val - 1), Nat.choose r m : ℕ) : ℝ) := by
            rw [Nat.cast_sum]
            refine Finset.sum_bij (fun j _ ↦ i.val - j.val - 1) ?_ ?_ ?_ ?_
            · intro j hj
              rw [Finset.mem_filter] at hj
              exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
            · intro j₁ hj₁ j₂ hj₂ h
              rw [Finset.mem_filter] at hj₁ hj₂
              exact Fin.ext (by omega)
            · intro r hr
              rw [Finset.mem_Icc] at hr
              have hlt : i.val - 1 - r < n := by have := i.isLt; omega
              refine ⟨⟨i.val - 1 - r, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                by dsimp; omega⟩, ?_⟩
              dsimp
              omega
            · intro j _
              rfl
          have hhockey := Nat.sum_Icc_choose (i.val - 1) m
          have hsub : (i.val - 1) + 1 = i.val := by omega
          rw [hsub] at hhockey
          rw [hcast, hhockey]
        · have hzero :
              (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val + (m + 1) ≤ i.val),
                ((Nat.choose (i.val - j.val - 1) m : ℕ) : ℝ)) = 0 :=
            Finset.sum_eq_zero fun j hj ↦ by
              rw [Finset.mem_filter] at hj
              omega
          rw [hzero, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
      have hmono : Nat.choose i.val (m + 1) ≤ Nat.choose (n - 1) (m + 1) :=
        Nat.choose_le_choose (m + 1) (by have := i.isLt; omega)
      exact hsum_le.trans ((hbinom_row.le).trans (Nat.cast_le.mpr hmono))
  intro i
  exact le_min (hgeom_bound k i) (hbinom_bound i)

section OperatorNorm

open scoped Matrix.Norms.Operator

/-- $\ell^\infty$ operator-norm contraction bound for $T_n(\beta)^k$ over `ℝ` when `1 ≤ n` and
`0 ≤ β < 1`. -/
theorem linfty_opNorm_strictLowerToeplitz_pow_le {n : ℕ} (hn : 1 ≤ n) {β : ℝ} (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) (k : ℕ) :
    ‖strictLowerToeplitz n β ^ k‖ ≤
      min (((1 - β ^ (n - 1)) / (1 - β)) ^ k) (Nat.choose (n - 1) k) := by
  rw [Matrix.linfty_opNorm_def]
  have h1mβ : 0 < 1 - β := sub_pos.mpr hβ1
  have hgeom_nonneg : 0 ≤ (1 - β ^ (n - 1)) / (1 - β) :=
    div_nonneg (sub_nonneg.mpr (pow_le_one₀ hβ0 hβ1.le)) h1mβ.le
  have hmin_nonneg :
      0 ≤ min (((1 - β ^ (n - 1)) / (1 - β)) ^ k) (Nat.choose (n - 1) k : ℝ) :=
    le_min (pow_nonneg hgeom_nonneg k) (Nat.cast_nonneg _)
  let rhsNN : NNReal :=
    ⟨min (((1 - β ^ (n - 1)) / (1 - β)) ^ k) (Nat.choose (n - 1) k : ℝ), hmin_nonneg⟩
  have hsup_le :
      (Finset.univ.sup fun i : Fin n ↦ ∑ j : Fin n, ‖(strictLowerToeplitz n β ^ k) i j‖₊) ≤
        rhsNN := by
    refine Finset.sup_le fun i _ ↦ ?_
    rw [← NNReal.coe_le_coe]
    have hrow := sum_abs_strictLowerToeplitz_pow_le hn hβ0 hβ1 k i
    have hcast : ((∑ j : Fin n, ‖(strictLowerToeplitz n β ^ k) i j‖₊ : NNReal) : ℝ) =
        ∑ j : Fin n, |(strictLowerToeplitz n β ^ k) i j| := by
      simp [NNReal.coe_sum, Real.norm_eq_abs]
    rw [hcast]
    exact hrow
  exact NNReal.coe_le_coe.mpr hsup_le

end OperatorNorm

/-- Entrywise vector bound for $T_n(\beta)^k e$ over `ℝ` when `1 ≤ n`, `0 ≤ β < 1`, and
`0 ≤ e j ≤ M` for all `j`. -/
theorem strictLowerToeplitz_pow_mulVec_le {n : ℕ} (hn : 1 ≤ n) {β : ℝ} (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) (k : ℕ) {e : Fin n → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (he : ∀ j : Fin n, 0 ≤ e j ∧ e j ≤ M) :
    ∀ i : Fin n, Matrix.mulVec (strictLowerToeplitz n β ^ k) e i ≤
      min (((1 - β ^ (n - 1)) / (1 - β)) ^ k) (Nat.choose (n - 1) k) * M := by
  intro i
  change (strictLowerToeplitz n β ^ k) i ⬝ᵥ e ≤ _
  rw [dotProduct]
  calc ∑ j : Fin n, (strictLowerToeplitz n β ^ k) i j * e j
      ≤ ∑ j : Fin n, |(strictLowerToeplitz n β ^ k) i j| * M :=
        Finset.sum_le_sum fun j _ ↦ by
          rw [abs_of_nonneg (strictLowerToeplitz_pow_nonneg n hβ0 k i j)]
          exact mul_le_mul_of_nonneg_left (he j).2 (strictLowerToeplitz_pow_nonneg n hβ0 k i j)
    _ = (∑ j : Fin n, |(strictLowerToeplitz n β ^ k) i j|) * M := (Finset.sum_mul _ _ _).symm
    _ ≤ min (((1 - β ^ (n - 1)) / (1 - β)) ^ k) (Nat.choose (n - 1) k) * M :=
        mul_le_mul_of_nonneg_right (sum_abs_strictLowerToeplitz_pow_le hn hβ0 hβ1 k i) hM

end RealToeplitzBounds

/-! ### Part 2: General Discrete Parareal Iteration and Gander–Vandewalle Contraction -/

section PararealGroupDefs

variable {E : Type*} [AddCommGroup E]

/-- Parareal error sequence $E_n^k = U_n - U_n^k$ between the fine trajectory `seqTraj F u₀` and
the coarse-initialized Parareal iterate `pararealIter G F u₀ (seqTraj G u₀)`. -/
def pararealError (G F : ℕ → E → E) (u₀ : E) (k n : ℕ) : E :=
  seqTraj F u₀ n - pararealIter G F u₀ (seqTraj G u₀) k n

/-- Definitional unfolding of `pararealError`. -/
lemma pararealError_def (G F : ℕ → E → E) (u₀ : E) (k n : ℕ) :
    pararealError G F u₀ k n = seqTraj F u₀ n - pararealIter G F u₀ (seqTraj G u₀) k n := by
  rfl

/-- Evaluation of `pararealError` at any iteration and slice. -/
lemma pararealError_apply (G F : ℕ → E → E) (u₀ : E) (k n : ℕ) :
    pararealError G F u₀ k n = seqTraj F u₀ n - pararealIter G F u₀ (seqTraj G u₀) k n := by
  rfl

/-- Initial-slice Parareal error vanishes identically: $E_0^k = 0$. -/
lemma pararealError_slice_zero (G F : ℕ → E → E) (u₀ : E) (k : ℕ) :
    pararealError G F u₀ k 0 = 0 := by
  cases k <;> simp [pararealError_def]

/-- Exact finite-step error vanishing for discrete Parareal: for `n ≤ k`, `E_n^k = 0`. -/
theorem pararealError_eq_zero_of_le (G F : ℕ → E → E) (u₀ : E) {k n : ℕ} (hn : n ≤ k) :
    pararealError G F u₀ k n = 0 := by
  rw [pararealError_def, pararealIter_seqTraj_eq_seqTraj_of_le G F u₀ hn, sub_self]

end PararealGroupDefs

section PararealIteration

variable {E : Type*} [SeminormedAddCommGroup E]

/-- Stability bound in terms of cumulative fine-coarse residual norms. -/
theorem norm_pararealIter_le_sum (G F : ℕ → E → E) (u₀ : E) (yInit : ℕ → E)
    (hG : ∀ j u, ‖G j u‖ ≤ ‖u‖) (k n : ℕ) :
    ‖pararealIter G F u₀ yInit (k + 1) (n + 1)‖ ≤
      ‖u₀‖ + ∑ j ∈ Finset.range (n + 1),
        ‖F j (pararealIter G F u₀ yInit k j) - G j (pararealIter G F u₀ yInit k j)‖ := by
  induction n with
  | zero =>
    rw [Finset.range_one, Finset.sum_singleton, pararealIter_succ, pararealStep_succ,
      ← pararealIter_succ, pararealIter_succ_zero]
    have htri := norm_add_le (G 0 u₀)
      (F 0 (pararealIter G F u₀ yInit k 0) - G 0 (pararealIter G F u₀ yInit k 0))
    have hg := hG 0 u₀
    linarith
  | succ m ih =>
    rw [Finset.sum_range_succ, ← add_assoc]
    have hstep : ‖pararealIter G F u₀ yInit (k + 1) (m + 2)‖ ≤
        ‖pararealIter G F u₀ yInit (k + 1) (m + 1)‖ +
          ‖F (m + 1) (pararealIter G F u₀ yInit k (m + 1)) -
            G (m + 1) (pararealIter G F u₀ yInit k (m + 1))‖ := by
      rw [pararealIter_succ, pararealStep_succ, ← pararealIter_succ]
      have htri := norm_add_le (G (m + 1) (pararealIter G F u₀ yInit (k + 1) (m + 1)))
        (F (m + 1) (pararealIter G F u₀ yInit k (m + 1)) -
          G (m + 1) (pararealIter G F u₀ yInit k (m + 1)))
      have hg := hG (m + 1) (pararealIter G F u₀ yInit (k + 1) (m + 1))
      linarith
    linarith

/-- Growth stability bound for Parareal iterates under coarse contraction/nonexpansiveness and
relative coarse-fine defect growth. -/
theorem norm_pararealIter_le_of_growth (G F : ℕ → E → E) (u₀ : E) (yInit : ℕ → E)
    (hG : ∀ j u, ‖G j u‖ ≤ ‖u‖) {γ : ℝ} (hγ : 0 ≤ γ)
    (hFG : ∀ j u, ‖F j u - G j u‖ ≤ γ * ‖u‖) (k n : ℕ) :
    ‖pararealIter G F u₀ yInit (k + 1) (n + 1)‖ ≤
      ‖u₀‖ + γ * ((n : ℝ) + 1) *
        Finset.sup' (Finset.range (n + 1)) Finset.nonempty_range_add_one
          (fun j ↦ ‖pararealIter G F u₀ yInit k j‖) := by
  have hsum : ∑ j ∈ Finset.range (n + 1),
      ‖F j (pararealIter G F u₀ yInit k j) - G j (pararealIter G F u₀ yInit k j)‖ ≤
      γ * ((n : ℝ) + 1) *
        Finset.sup' (Finset.range (n + 1)) Finset.nonempty_range_add_one
          (fun j ↦ ‖pararealIter G F u₀ yInit k j‖) := by
    calc ∑ j ∈ Finset.range (n + 1),
          ‖F j (pararealIter G F u₀ yInit k j) - G j (pararealIter G F u₀ yInit k j)‖
        ≤ ∑ j ∈ Finset.range (n + 1), γ * ‖pararealIter G F u₀ yInit k j‖ :=
          Finset.sum_le_sum fun j _ ↦ hFG j _
      _ ≤ ∑ _j ∈ Finset.range (n + 1),
            γ * Finset.sup' (Finset.range (n + 1)) Finset.nonempty_range_add_one
              (fun j ↦ ‖pararealIter G F u₀ yInit k j‖) :=
          Finset.sum_le_sum fun j hj ↦
            mul_le_mul_of_nonneg_left
              (Finset.le_sup' (fun r ↦ ‖pararealIter G F u₀ yInit k r‖) hj) hγ
      _ = γ * ((n : ℝ) + 1) *
            Finset.sup' (Finset.range (n + 1)) Finset.nonempty_range_add_one
              (fun j ↦ ‖pararealIter G F u₀ yInit k j‖) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
          ring
  have hbase := norm_pararealIter_le_sum G F u₀ yInit hG k n
  linarith

/-- Entrywise Toeplitz-power domination of Parareal error norms across slices `1, ..., N`. -/
theorem pararealError_norm_le_vec (G F : ℕ → E → E) (u₀ : E) (N : ℕ)
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hG : ∀ n < N, ∀ u v : E, ‖G n u - G n v‖ ≤ β * ‖u - v‖)
    (hFG : ∀ n < N, ∀ u v : E, ‖(F n u - G n u) - (F n v - G n v)‖ ≤ α * ‖u - v‖) :
    let e : ℕ → Fin N → ℝ := fun k i ↦ ‖pararealError G F u₀ k (i.val + 1)‖
    (∀ k (i : Fin N), e (k + 1) i ≤ Matrix.mulVec (α • strictLowerToeplitz N β) (e k) i) ∧
      (∀ k (i : Fin N),
        e (k + 1) i ≤
          α ^ (k + 1) * Matrix.mulVec (strictLowerToeplitz N β ^ (k + 1)) (e 0) i) := by
  intro e
  have hrec : ∀ k (i : Fin N),
      e (k + 1) i ≤
        (if hi : 0 < i.val then β * e (k + 1) ⟨i.val - 1, by omega⟩ else 0) +
          (if hi : 0 < i.val then α * e k ⟨i.val - 1, by omega⟩ else 0) := by
    intro k i
    have herr : pararealError G F u₀ (k + 1) (i.val + 1) =
        (G i.val (seqTraj F u₀ i.val) - G i.val (pararealIter G F u₀ (seqTraj G u₀) (k +
          1) i.val)) +
          ((F i.val (seqTraj F u₀ i.val) - G i.val (seqTraj F u₀ i.val)) -
            (F i.val (pararealIter G F u₀ (seqTraj G u₀) k i.val) -
              G i.val (pararealIter G F u₀ (seqTraj G u₀) k i.val))) := by
      rw [pararealError_def, seqTraj_succ, pararealIter_succ, pararealStep_succ]
      abel
    have h1 : ‖pararealError G F u₀ (k + 1) (i.val + 1)‖ ≤
        β * ‖pararealError G F u₀ (k + 1) i.val‖ + α * ‖pararealError G F u₀ k i.val‖ := by
      rw [herr]
      refine (norm_add_le _ _).trans ?_
      exact add_le_add (hG i.val i.isLt _ _) (hFG i.val i.isLt _ _)
    rcases Nat.eq_zero_or_pos i.val with hi0 | hipos
    · simp only [e, hi0, pararealError_slice_zero, norm_zero, mul_zero, add_zero, lt_self_iff_false,
        ↓reduceDIte] at h1 ⊢
      exact h1
    · have hipred : i.val - 1 + 1 = i.val := Nat.sub_add_cancel hipos
      simp only [e, hipos, ↓reduceDIte]
      simpa [hipred] using h1
  have hone : ∀ k (i : Fin N),
      e (k + 1) i ≤ Matrix.mulVec (α • strictLowerToeplitz N β) (e k) i := by
    intro k i
    have hbidiag : ∀ m ≤ N - 1, ∀ (j : Fin N), j.val ≤ m →
        e (k + 1) j ≤
          Matrix.mulVec (Matrix.blockBidiagPosInv N (fun _ ↦ β))
            (Matrix.mulVec (subdiagShiftMatrix N α) (e k)) j := by
      intro m
      induction m with
      | zero =>
        intro _ j hj
        have hj0 : j.val = 0 := Nat.eq_zero_of_le_zero hj
        have h0 := hrec k j
        simp only [hj0, lt_self_iff_false, ↓reduceDIte, add_zero] at h0
        have hrhs :
            Matrix.mulVec (Matrix.blockBidiagPosInv N (fun _ ↦ β))
              (Matrix.mulVec (subdiagShiftMatrix N α) (e k)) j = 0 := by
          change (Matrix.blockBidiagPosInv N (fun _ ↦ β)) j ⬝ᵥ
            Matrix.mulVec (subdiagShiftMatrix N α) (e k) = 0
          rw [dotProduct]
          exact Finset.sum_eq_zero fun r _ ↦ by
            by_cases hr : r.val ≤ j.val
            · have hr0 : r.val = 0 := by omega
              have hsub0 : Matrix.mulVec (subdiagShiftMatrix N α) (e k) r = 0 := by
                change (subdiagShiftMatrix N α) r ⬝ᵥ (e k) = 0
                rw [dotProduct]
                exact Finset.sum_eq_zero fun s _ ↦ by
                  simp [subdiagShiftMatrix_apply, show r.val ≠ s.val + 1 by omega]
              rw [hsub0, mul_zero]
            · simp [blockBidiagPosInv_const_apply, hr]
        rw [hrhs]
        exact h0
      | succ m ih =>
        intro hm j hj
        rcases lt_or_eq_of_le hj with hj_lt | hj_eq
        · exact ih (by omega) j (Nat.lt_succ_iff.mp hj_lt)
        · have hjpos : 0 < j.val := by omega
          let jpred : Fin N := ⟨j.val - 1, by omega⟩
          have hj_rec := hrec k j
          simp only [hjpos, ↓reduceDIte] at hj_rec
          have hjpred_le : jpred.val ≤ m := by dsimp [jpred]; omega
          have hih := ih (by omega) jpred hjpred_le
          have hmul_ih := mul_le_mul_of_nonneg_left hih hβ
          have hstep1 : e (k + 1) j ≤
              β * Matrix.mulVec (Matrix.blockBidiagPosInv N (fun _ ↦ β))
                (Matrix.mulVec (subdiagShiftMatrix N α) (e k)) jpred +
                α * e k jpred := by
            dsimp [jpred] at hmul_ih
            linarith
          have hsub_j : Matrix.mulVec (subdiagShiftMatrix N α) (e k) j = α * e k jpred := by
            change (subdiagShiftMatrix N α) j ⬝ᵥ (e k) = α * e k jpred
            rw [dotProduct, Finset.sum_eq_single jpred]
            · have hjeq : j.val = jpred.val + 1 := by dsimp [jpred]; omega
              rw [subdiagShiftMatrix_apply, ite_eq_left hjeq]
            · intro s _ hs
              have hne : j.val ≠ s.val + 1 := fun h ↦ hs (Fin.ext (by dsimp [jpred]; omega))
              rw [subdiagShiftMatrix_apply, ite_eq_right hne, zero_mul]
            · intro hs
              exact absurd (Finset.mem_univ jpred) hs
          have hinv_id :
              Matrix.mulVec (Matrix.blockBidiagPosInv N (fun _ ↦ β))
                (Matrix.mulVec (subdiagShiftMatrix N α) (e k)) j =
                β * Matrix.mulVec (Matrix.blockBidiagPosInv N (fun _ ↦ β))
                  (Matrix.mulVec (subdiagShiftMatrix N α) (e k)) jpred +
                  Matrix.mulVec (subdiagShiftMatrix N α) (e k) j := by
            change (Matrix.blockBidiagPosInv N (fun _ ↦ β)) j ⬝ᵥ
                Matrix.mulVec (subdiagShiftMatrix N α) (e k) =
              β * ((Matrix.blockBidiagPosInv N (fun _ ↦ β)) jpred ⬝ᵥ
                  Matrix.mulVec (subdiagShiftMatrix N α) (e k)) +
                Matrix.mulVec (subdiagShiftMatrix N α) (e k) j
            rw [dotProduct, dotProduct, Finset.mul_sum]
            have hj_split :
                ∑ r : Fin N, Matrix.blockBidiagPosInv N (fun _ ↦ β) j r *
                    Matrix.mulVec (subdiagShiftMatrix N α) (e k) r =
                  Matrix.blockBidiagPosInv N (fun _ ↦ β) j j *
                      Matrix.mulVec (subdiagShiftMatrix N α) (e k) j +
                    ∑ r ∈ Finset.univ.erase j,
                      Matrix.blockBidiagPosInv N (fun _ ↦ β) j r *
                        Matrix.mulVec (subdiagShiftMatrix N α) (e k) r :=
              (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)).symm
            have hdiag : Matrix.blockBidiagPosInv N (fun _ ↦ β) j j = 1 := by
              simp
            have hoff :
                ∑ r ∈ Finset.univ.erase j,
                    Matrix.blockBidiagPosInv N (fun _ ↦ β) j r *
                      Matrix.mulVec (subdiagShiftMatrix N α) (e k) r =
                  ∑ r : Fin N,
                    β * (Matrix.blockBidiagPosInv N (fun _ ↦ β) jpred r *
                      Matrix.mulVec (subdiagShiftMatrix N α) (e k) r) := by
              have herase :
                  ∑ r ∈ Finset.univ.erase j,
                      β * (Matrix.blockBidiagPosInv N (fun _ ↦ β) jpred r *
                        Matrix.mulVec (subdiagShiftMatrix N α) (e k) r) =
                    ∑ r : Fin N,
                      β * (Matrix.blockBidiagPosInv N (fun _ ↦ β) jpred r *
                        Matrix.mulVec (subdiagShiftMatrix N α) (e k) r) := by
                have hzero :
                    β * (Matrix.blockBidiagPosInv N (fun _ ↦ β) jpred j *
                      Matrix.mulVec (subdiagShiftMatrix N α) (e k) j) = 0 := by
                  have hnot : ¬ j.val ≤ jpred.val := by dsimp [jpred]; omega
                  simp [blockBidiagPosInv_const_apply, hnot]
                rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j), hzero, zero_add]
              rw [← herase]
              refine Finset.sum_congr rfl fun r hr ↦ ?_
              have hr_ne : r ≠ j := (Finset.mem_erase.mp hr).1
              have hr_val_ne : r.val ≠ j.val := fun h ↦ hr_ne (Fin.ext h)
              by_cases hr_lt : r.val ≤ jpred.val
              · have hr_le : r.val ≤ j.val := by dsimp [jpred] at hr_lt; omega
                have hexp : j.val - r.val = (jpred.val - r.val) + 1 := by dsimp [jpred]; omega
                rw [blockBidiagPosInv_const_apply, blockBidiagPosInv_const_apply,
                  ite_eq_left hr_le, ite_eq_left hr_lt, hexp, pow_succ', mul_assoc]
              · have hnot : ¬ r.val ≤ j.val := by dsimp [jpred] at hr_lt; omega
                rw [blockBidiagPosInv_const_apply, blockBidiagPosInv_const_apply,
                  ite_eq_right hnot, ite_eq_right hr_lt, zero_mul, mul_zero]
            rw [hj_split, hdiag, one_mul, hoff, add_comm]
          rw [hinv_id, hsub_j]
          exact hstep1
    have hmul :
        Matrix.mulVec (Matrix.blockBidiagPosInv N (fun _ ↦ β))
          (Matrix.mulVec (subdiagShiftMatrix N α) (e k)) i =
          Matrix.mulVec (α • strictLowerToeplitz N β) (e k) i := by
      rw [Matrix.mulVec_mulVec, blockBidiagPosInv_const_mul_subdiagShiftMatrix]
    rw [← hmul]
    exact hbidiag (N - 1) le_rfl i (Nat.le_sub_one_of_lt i.isLt)
  refine ⟨hone, fun k i ↦ ?_⟩
  induction k generalizing i with
  | zero =>
    simpa [pow_one, Matrix.smul_mulVec] using hone 0 i
  | succ k ih =>
    have h1 := hone (k + 1) i
    rw [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul] at h1
    have hmono :
        Matrix.mulVec (strictLowerToeplitz N β) (e (k + 1)) i ≤
          Matrix.mulVec (strictLowerToeplitz N β)
            (fun j ↦ α ^ (k + 1) *
              Matrix.mulVec (strictLowerToeplitz N β ^ (k + 1)) (e 0) j) i := by
      change (strictLowerToeplitz N β) i ⬝ᵥ e (k + 1) ≤ (strictLowerToeplitz N β) i ⬝ᵥ _
      rw [dotProduct, dotProduct]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      exact mul_le_mul_of_nonneg_left (ih j) (by
        rw [← pow_one (strictLowerToeplitz N β)]
        exact strictLowerToeplitz_pow_nonneg N hβ 1 i j)
    have hfac :
        Matrix.mulVec (strictLowerToeplitz N β)
          (fun j ↦ α ^ (k + 1) *
            Matrix.mulVec (strictLowerToeplitz N β ^ (k + 1)) (e 0) j) i =
          α ^ (k + 1) * Matrix.mulVec (strictLowerToeplitz N β ^ (k + 2)) (e 0) i := by
      have hsmul :
          (fun j ↦ α ^ (k + 1) * Matrix.mulVec (strictLowerToeplitz N β ^ (k + 1)) (e 0) j) =
            α ^ (k + 1) • Matrix.mulVec (strictLowerToeplitz N β ^ (k + 1)) (e 0) := rfl
      rw [hsmul, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_mulVec,
        ← pow_succ']
    calc e (k + 2) i ≤ α * Matrix.mulVec (strictLowerToeplitz N β) (e (k + 1)) i := h1
      _ ≤ α * (α ^ (k + 1) * Matrix.mulVec (strictLowerToeplitz N β ^ (k + 2)) (e 0) i) :=
          mul_le_mul_of_nonneg_left (hmono.trans_eq hfac) hα
      _ = α ^ (k + 2) * Matrix.mulVec (strictLowerToeplitz N β ^ (k + 2)) (e 0) i := by
          rw [← mul_assoc, ← pow_succ']

/-- Gander–Vandewalle superlinear and geometric contraction bound for discrete Parareal over any
seminormed additive commutative group `E`. -/
theorem pararealError_sup_le (G F : ℕ → E → E) (u₀ : E) {N : ℕ} (hN : 1 ≤ N)
    {α β : ℝ} (hα : 0 ≤ α) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hG : ∀ n < N, ∀ u v : E, ‖G n u - G n v‖ ≤ β * ‖u - v‖)
    (hFG : ∀ n < N, ∀ u v : E, ‖(F n u - G n u) - (F n v - G n v)‖ ≤ α * ‖u - v‖)
    (k : ℕ) :
    Finset.sup' (Finset.Icc 1 N) (Finset.nonempty_Icc.mpr hN)
        (fun j ↦ ‖pararealError G F u₀ (k + 1) j‖) ≤
      α ^ (k + 1) *
        min (((1 - β ^ (N - 1)) / (1 - β)) ^ (k + 1)) (Nat.choose (N - 1) (k + 1)) *
        Finset.sup' (Finset.Icc 1 N) (Finset.nonempty_Icc.mpr hN)
          (fun j ↦ ‖pararealError G F u₀ 0 j‖) := by
  let e : ℕ → Fin N → ℝ := fun r i ↦ ‖pararealError G F u₀ r (i.val + 1)‖
  let M : ℝ := Finset.sup' (Finset.Icc 1 N) (Finset.nonempty_Icc.mpr hN)
    (fun j ↦ ‖pararealError G F u₀ 0 j‖)
  have hM0 : 0 ≤ M :=
    (norm_nonneg _).trans (Finset.le_sup' (fun j ↦ ‖pararealError G F u₀ 0 j‖)
      (Finset.mem_Icc.mpr ⟨le_rfl, hN⟩))
  have he0 : ∀ j : Fin N, 0 ≤ e 0 j ∧ e 0 j ≤ M := fun j ↦
    ⟨norm_nonneg _, Finset.le_sup' (fun r ↦ ‖pararealError G F u₀ 0 r‖)
      (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)⟩
  have hpow_vec := (pararealError_norm_le_vec G F u₀ N hα hβ0 hG hFG).2 k
  refine Finset.sup'_le _ _ fun j hj ↦ ?_
  rw [Finset.mem_Icc] at hj
  let idx : Fin N := ⟨j - 1, by omega⟩
  have hidx_eq : idx.val + 1 = j := by dsimp [idx]; omega
  have hj_le : ‖pararealError G F u₀ (k + 1) j‖ ≤
      α ^ (k + 1) * Matrix.mulVec (strictLowerToeplitz N β ^ (k + 1)) (e 0) idx := by
    simpa [e, hidx_eq] using hpow_vec idx
  have htoe := strictLowerToeplitz_pow_mulVec_le hN hβ0 hβ1 (k + 1) hM0 he0 idx
  exact hj_le.trans ((mul_le_mul_of_nonneg_left htoe (pow_nonneg hα _)).trans_eq (by ring))

end PararealIteration

end NumericalAnalysis.Parareal
