module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Geometry.Euclidean.Volume.OrthogonalGroup
public import TauCeti.LinearAlgebra.ExteriorPower.Plucker

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.FieldTheory.IsRealClosed.Real
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Logic.Equiv.Fintype
import Mathlib.MeasureTheory.Group.Integral
import TauCeti.Algebra.Polynomial.Reverse
import TauCeti.Algebra.Polynomial.Rolle
import TauCeti.FieldTheory.RealClosure.AbstractRolle
import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.Basic
import TauCeti.MeasureTheory.Measure.Haar.Unique
import TauCeti.Order.Hom.PowersetCard

/-!
# Haar-Random Orthogonal Principal Minor Expectations and Newton's Inequalities

Normalizes `TauCeti.orthogonalGroupMeasure` to the Haar probability measure
`ProbabilityTheory.haarOrthogonalMeasure` on `Matrix.orthogonalGroup (Fin n) ℝ`, establishes the
generalized Cauchy–Binet expansion for leading `k × k` principal minors of orthogonally rotated
diagonal matrices (`ProbabilityTheory.det_submatrix_transpose_mul_diagonal_mul`), evaluates exact
Haar expectations of squared Plücker coordinates and principal minors of real symmetric matrices
(`ProbabilityTheory.integral_plucker_sq_haarOrthogonalMeasure`,
`ProbabilityTheory.integral_det_submatrix_transpose_mul_diagonal_mul_haarOrthogonalMeasure`,
`ProbabilityTheory.integral_det_submatrix_transpose_mul_hermitian_mul_haarOrthogonalMeasure`),
proves Newton's inequalities for elementary symmetric sums (`ProbabilityTheory.newton_inequality`)
via repeated real-polynomial differentiation and reversal using
`TauCeti.RealClosure.polynomialRolle_of_isRealClosed`, derives the monotone normalized ratio
sequence connecting the arithmetic mean to the harmonic mean
(`ProbabilityTheory.elemSymmSum_ratio_le`, `ProbabilityTheory.elemSymmSum_ratio_antitone`), and
supplies concrete `Fin 2` non-vacuity witnesses.

## Main declarations

* `ProbabilityTheory.haarOrthogonalMeasure`, `ProbabilityTheory.haarOrthogonalMeasure_def`, and
  `IsProbabilityMeasure`, `IsHaarMeasure`, `IsMulLeftInvariant`, `IsMulRightInvariant`,
  `IsInvInvariant` instances on `Matrix.orthogonalGroup (Fin n) ℝ`.
* `ProbabilityTheory.elemSymmSum` (`_def`, `_zero`, `_one`, `_univ`, `_nonneg_of_nonneg`).
* `ProbabilityTheory.det_submatrix_transpose_mul_diagonal_mul`.
* `ProbabilityTheory.integral_plucker_sq_haarOrthogonalMeasure`,
  `ProbabilityTheory.integral_det_submatrix_transpose_mul_diagonal_mul_haarOrthogonalMeasure`,
  `ProbabilityTheory.integral_det_submatrix_transpose_mul_hermitian_mul_haarOrthogonalMeasure`,
  `ProbabilityTheory.integral_entry_zero_zero_transpose_mul_hermitian_mul_haarOrthogonalMeasure`,
  `ProbabilityTheory.integral_det_submatrix_one_transpose_mul_hermitian_mul_haarOrthogonalMeasure`,
  `ProbabilityTheory.integral_det_submatrix_univ_transpose_mul_hermitian_mul_haarOrthogonalMeasure`.
* `ProbabilityTheory.newton_inequality`, `ProbabilityTheory.elemSymmSumRatio`,
  `ProbabilityTheory.elemSymmSum_ratio_le`, `ProbabilityTheory.elemSymmSum_ratio_antitone`,
  `ProbabilityTheory.harmonicMean_le_arithmeticMean`.
* `Fin 2` non-vacuity witnesses: `ProbabilityTheory.elemSymmSum_fin_two_witness`,
  `ProbabilityTheory.haarOrthogonalMeasure_fin_two_minors_witness`,
  `ProbabilityTheory.newton_inequality_fin_two_witness`,
  `ProbabilityTheory.elemSymmSumRatio_fin_two_witness`.

## References

* Or Ordentlich, Yury Polyanskiy, *High-Rate Quantized Matrix Multiplication II*,
  arXiv:2605.13768 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Polynomial
open scoped BigOperators ENNReal Matrix Topology

namespace ProbabilityTheory

/-! ### Section 1: Normalized Haar probability measure on `O(n)` -/

section HaarMeasure

/-- Normalized Haar probability measure on `Matrix.orthogonalGroup (Fin n) ℝ`, obtained by
rescaling `TauCeti.orthogonalGroupMeasure n` by the inverse of its total mass. -/
def haarOrthogonalMeasure (n : ℕ) : Measure (Matrix.orthogonalGroup (Fin n) ℝ) :=
  (TauCeti.orthogonalGroupMeasure n Set.univ)⁻¹ • TauCeti.orthogonalGroupMeasure n

/-- Definitional unfolding of `haarOrthogonalMeasure`. -/
theorem haarOrthogonalMeasure_def (n : ℕ) :
    haarOrthogonalMeasure n =
      (TauCeti.orthogonalGroupMeasure n Set.univ)⁻¹ • TauCeti.orthogonalGroupMeasure n :=
  rfl

private lemma orthogonalGroupMeasure_univ_ne_zero (n : ℕ) :
    TauCeti.orthogonalGroupMeasure n Set.univ ≠ 0 := by
  intro h
  have hpos := TauCeti.orthogonalGroupVolume_pos n
  rw [TauCeti.orthogonalGroupVolume_def, Measure.real_def, h, ENNReal.toReal_zero] at hpos
  exact lt_irrefl 0 hpos

/-- `haarOrthogonalMeasure n` is a probability measure for every `n : ℕ`. -/
instance instIsProbabilityMeasureHaarOrthogonalMeasure (n : ℕ) :
    IsProbabilityMeasure (haarOrthogonalMeasure n) where
  measure_univ := by
    rw [haarOrthogonalMeasure_def, smul_apply, smul_eq_mul]
    exact ENNReal.inv_mul_cancel (orthogonalGroupMeasure_univ_ne_zero n) (measure_ne_top _ _)

/-- `haarOrthogonalMeasure n` is left-invariant. -/
instance instIsMulLeftInvariantHaarOrthogonalMeasure (n : ℕ) :
    (haarOrthogonalMeasure n).IsMulLeftInvariant := by
  rw [haarOrthogonalMeasure_def]
  infer_instance

/-- `haarOrthogonalMeasure n` is a Haar measure on `Matrix.orthogonalGroup (Fin n) ℝ`. -/
instance instIsHaarMeasureHaarOrthogonalMeasure (n : ℕ) :
    (haarOrthogonalMeasure n).IsHaarMeasure := by
  rw [haarOrthogonalMeasure_def]
  exact Measure.IsHaarMeasure.smul (TauCeti.orthogonalGroupMeasure n)
    (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _))
    (ENNReal.inv_ne_top.mpr (orthogonalGroupMeasure_univ_ne_zero n))

/-- `haarOrthogonalMeasure n` is right-invariant. -/
instance instIsMulRightInvariantHaarOrthogonalMeasure (n : ℕ) :
    (haarOrthogonalMeasure n).IsMulRightInvariant :=
  Measure.isMulRightInvariant_of_isHaarMeasure_of_isFiniteMeasure _

/-- `haarOrthogonalMeasure n` is inversion-invariant. -/
instance instIsInvInvariantHaarOrthogonalMeasure (n : ℕ) :
    (haarOrthogonalMeasure n).IsInvInvariant :=
  Measure.isInvInvariant_of_isHaarMeasure_of_isFiniteMeasure _

end HaarMeasure

/-! ### Section 2: Elementary symmetric sums and Cauchy–Binet expansion -/

section ElementarySymmetric

/-- The `k`-th elementary symmetric sum of `d : Fin n → ℝ`, summing `∏ i ∈ s, d i` over all
`k`-element subsets `s` of `Fin n`. -/
def elemSymmSum {n : ℕ} (d : Fin n → ℝ) (k : ℕ) : ℝ :=
  ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard k, ∏ i ∈ s, d i

/-- Definitional unfolding of `elemSymmSum`. -/
theorem elemSymmSum_def {n : ℕ} (d : Fin n → ℝ) (k : ℕ) :
    elemSymmSum d k = ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard k, ∏ i ∈ s, d i :=
  rfl

/-- The `0`-th elementary symmetric sum is `1`. -/
@[simp, grind =]
theorem elemSymmSum_zero {n : ℕ} (d : Fin n → ℝ) : elemSymmSum d 0 = 1 := by
  simp [elemSymmSum_def]

/-- The `1`-st elementary symmetric sum is the sum of coordinates `∑ i, d i`. -/
@[simp, grind =]
theorem elemSymmSum_one {n : ℕ} (d : Fin n → ℝ) : elemSymmSum d 1 = ∑ i : Fin n, d i := by
  rw [elemSymmSum_def, Finset.powersetCard_one, Finset.sum_map]
  simp

/-- The `n`-th elementary symmetric sum of an `n`-tuple is the full product `∏ i, d i`. -/
@[simp, grind =]
theorem elemSymmSum_univ {n : ℕ} (d : Fin n → ℝ) : elemSymmSum d n = ∏ i : Fin n, d i := by
  have hcard : (Finset.univ : Finset (Fin n)).powersetCard n = {Finset.univ} := by
    simpa [Finset.card_fin] using Finset.powersetCard_self (Finset.univ : Finset (Fin n))
  rw [elemSymmSum_def, hcard, Finset.sum_singleton]

/-- Elementary symmetric sums of nonnegative tuples are nonnegative. -/
theorem elemSymmSum_nonneg_of_nonneg {n : ℕ} {d : Fin n → ℝ} (hd : ∀ i, 0 ≤ d i) (k : ℕ) :
    0 ≤ elemSymmSum d k :=
  Finset.sum_nonneg fun _ _ ↦ Finset.prod_nonneg fun i _ ↦ hd i

/-- Elementary symmetric sums of positive tuples are strictly positive for `k ≤ n`. -/
theorem elemSymmSum_pos_of_pos {n : ℕ} {d : Fin n → ℝ} (hd : ∀ i, 0 < d i) {k : ℕ}
    (hk : k ≤ n) : 0 < elemSymmSum d k := by
  rw [elemSymmSum_def]
  have hne : ((Finset.univ : Finset (Fin n)).powersetCard k).Nonempty :=
    Finset.powersetCard_nonempty.mpr (by simpa using hk)
  exact Finset.sum_pos (fun s _ ↦ Finset.prod_pos fun i _ ↦ hd i) hne

/-- Above `n`, elementary symmetric sums vanish. -/
theorem elemSymmSum_eq_zero_of_lt {n k : ℕ} (hk : n < k) (d : Fin n → ℝ) :
    elemSymmSum d k = 0 := by
  rw [elemSymmSum_def, Finset.powersetCard_eq_empty.mpr (by simpa using hk), Finset.sum_empty]

/-- Reindexing `elemSymmSum d k` as a sum over `Set.powersetCard (Fin n) k`. -/
theorem elemSymmSum_eq_sum_powersetCard {n : ℕ} (d : Fin n → ℝ) (k : ℕ) :
    elemSymmSum d k = ∑ s : Set.powersetCard (Fin n) k, ∏ i ∈ s.val, d i := by
  rw [elemSymmSum_def]
  refine Finset.sum_subtype (Finset.univ.powersetCard k) (fun s ↦ ?_) (fun s ↦ ∏ i ∈ s, d i)
  rw [Finset.mem_powersetCard, Set.powersetCard.mem_iff, and_iff_right (Finset.subset_univ s)]

/-- The `k`-th elementary symmetric sum of the all-ones vector is `Nat.choose n k`. -/
@[simp, grind =]
theorem elemSymmSum_const_one (n k : ℕ) :
    elemSymmSum (fun _ : Fin n ↦ (1 : ℝ)) k = (Nat.choose n k : ℝ) := by
  simp only [elemSymmSum_def, Finset.prod_const_one, Finset.sum_const, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

/-- **Generalized Cauchy–Binet formula for rotated diagonal matrices**: the leading `k × k`
principal minor of `Vᵀ * diagonal d * V` equals the `d`-weighted sum of squared Plücker
coordinates of the first `k` columns of `V`. -/
theorem det_submatrix_transpose_mul_diagonal_mul {n k : ℕ} (hk : k ≤ n)
    (d : Fin n → ℝ) (V : Matrix (Fin n) (Fin n) ℝ) :
    ((Vᵀ * Matrix.diagonal d * V).submatrix (Fin.castLE hk) (Fin.castLE hk)).det =
      ∑ s : Set.powersetCard (Fin n) k,
        (∏ i ∈ s.val, d i) *
          TauCeti.plucker (fun (r : Fin k) (j : Fin n) ↦ V j (Fin.castLE hk r)) s ^ 2 := by
  let x : Fin k → Fin n → ℝ := fun r j ↦ V j (Fin.castLE hk r)
  let y : Fin k → Fin n → ℝ := fun r j ↦ d j * V j (Fin.castLE hk r)
  have hmat :
      (Vᵀ * Matrix.diagonal d * V).submatrix (Fin.castLE hk) (Fin.castLE hk) =
        Matrix.of x * (Matrix.of y)ᵀ := by
    ext r r'
    rw [Matrix.submatrix_apply, Matrix.mul_apply]
    simp_rw [Matrix.mul_diagonal]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, x, y]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hmat, TauCeti.det_mul_transpose_eq_sum_plucker_mul]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  let e : Fin k ↪o Fin n := Set.powersetCard.ofFinEmbEquiv.symm s
  have hpy :
      TauCeti.plucker y s =
        TauCeti.plucker x s * ∏ a : Fin k, d (e a) := by
    rw [TauCeti.plucker_apply, TauCeti.plucker_apply, ← Matrix.det_diagonal, ← Matrix.det_mul]
    congr 1
    ext r a
    simp [Matrix.mul_apply, Matrix.diagonal_apply, x, y, e, mul_comm]
  have hprod : ∏ a : Fin k, d (e a) = ∏ i ∈ s.val, d i :=
    Set.powersetCard.prod_comp_ofFinEmbEquiv_symm s d
  rw [hpy, hprod]
  ring

end ElementarySymmetric

/-! ### Section 3: Exact Haar expectations of rotated principal minors -/

section HaarExpectations

private lemma continuous_plucker_sq {n k : ℕ} (hk : k ≤ n) (s : Set.powersetCard (Fin n) k) :
    Continuous fun V : Matrix.orthogonalGroup (Fin n) ℝ ↦
      TauCeti.plucker
        (fun (r : Fin k) (j : Fin n) ↦ (V : Matrix (Fin n) (Fin n) ℝ) j (Fin.castLE hk r)) s ^
        2 := by
  simp_rw [TauCeti.plucker_apply]
  refine (Continuous.matrix_det ?_).pow 2
  refine continuous_matrix fun r a ↦ ?_
  exact continuous_subtypeVal.matrix_elem _ _

private lemma integrable_plucker_sq {n k : ℕ} (hk : k ≤ n) (s : Set.powersetCard (Fin n) k) :
    Integrable
      (fun V : Matrix.orthogonalGroup (Fin n) ℝ ↦
        TauCeti.plucker
          (fun (r : Fin k) (j : Fin n) ↦
            (V : Matrix (Fin n) (Fin n) ℝ) j (Fin.castLE hk r)) s ^ 2)
      (haarOrthogonalMeasure n) :=
  (continuous_plucker_sq hk s).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

private lemma integral_plucker_sq_eq {n k : ℕ} (hk : k ≤ n)
    (s₁ s₂ : Set.powersetCard (Fin n) k) :
    ∫ V : Matrix.orthogonalGroup (Fin n) ℝ,
      TauCeti.plucker
        (fun (r : Fin k) (j : Fin n) ↦
          (V : Matrix (Fin n) (Fin n) ℝ) j (Fin.castLE hk r)) s₁ ^ 2
        ∂haarOrthogonalMeasure n =
      ∫ V : Matrix.orthogonalGroup (Fin n) ℝ,
        TauCeti.plucker
          (fun (r : Fin k) (j : Fin n) ↦
            (V : Matrix (Fin n) (Fin n) ℝ) j (Fin.castLE hk r)) s₂ ^ 2
          ∂haarOrthogonalMeasure n := by
  let e₁ : Fin k → Fin n := Set.powersetCard.ofFinEmbEquiv.symm s₁
  let e₂ : Fin k → Fin n := Set.powersetCard.ofFinEmbEquiv.symm s₂
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair e₁ e₂
    (Set.powersetCard.ofFinEmbEquiv.symm s₁).injective
    (Set.powersetCard.ofFinEmbEquiv.symm s₂).injective
  let P : Matrix.orthogonalGroup (Fin n) ℝ :=
    ⟨σ.permMatrix ℝ, Matrix.permMatrix_mem_orthogonalGroup ℝ σ⟩
  have hpoint :
      ∀ V : Matrix.orthogonalGroup (Fin n) ℝ,
        TauCeti.plucker
          (fun (r : Fin k) (j : Fin n) ↦
            ((P * V : Matrix.orthogonalGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) j
              (Fin.castLE hk r)) s₁ ^ 2 =
          TauCeti.plucker
            (fun (r : Fin k) (j : Fin n) ↦
              (V : Matrix (Fin n) (Fin n) ℝ) j (Fin.castLE hk r)) s₂ ^ 2 := by
    intro V
    congr 1
    rw [TauCeti.plucker_apply, TauCeti.plucker_apply]
    congr 1
    ext r a
    have hmul :
        ((P * V : Matrix.orthogonalGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) (e₁ a)
            (Fin.castLE hk r) =
          (V : Matrix (Fin n) (Fin n) ℝ) (σ (e₁ a)) (Fin.castLE hk r) := by
      change (σ.permMatrix ℝ * (V : Matrix (Fin n) (Fin n) ℝ)) (e₁ a) (Fin.castLE hk r) = _
      rw [Matrix.mul_apply]
      simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
    change ((P * V : Matrix.orthogonalGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) (e₁ a)
        (Fin.castLE hk r) =
      (V : Matrix (Fin n) (Fin n) ℝ) (e₂ a) (Fin.castLE hk r)
    rw [hmul, hσ a]
  rw [← integral_mul_left_eq_self
    (fun V : Matrix.orthogonalGroup (Fin n) ℝ ↦
      TauCeti.plucker
        (fun (r : Fin k) (j : Fin n) ↦
          (V : Matrix (Fin n) (Fin n) ℝ) j (Fin.castLE hk r)) s₁ ^ 2) P]
  exact integral_congr_ae (Filter.Eventually.of_forall hpoint)

/-- **Exact Haar expectation of squared Plücker coordinates**: for `k ≤ n` and every `k`-element
subset `s` of `Fin n`, the `O(n)` Haar expectation of the squared `k × k` minor on `s` of the
first `k` columns of `V` equals `(Nat.choose n k : ℝ)⁻¹`. -/
theorem integral_plucker_sq_haarOrthogonalMeasure {n k : ℕ} (hk : k ≤ n)
    (s : Set.powersetCard (Fin n) k) :
    ∫ V : Matrix.orthogonalGroup (Fin n) ℝ,
      TauCeti.plucker
        (fun (r : Fin k) (j : Fin n) ↦
          (V : Matrix (Fin n) (Fin n) ℝ) j (Fin.castLE hk r)) s ^ 2
        ∂haarOrthogonalMeasure n =
      (Nat.choose n k : ℝ)⁻¹ := by
  set c : ℝ :=
    ∫ V : Matrix.orthogonalGroup (Fin n) ℝ,
      TauCeti.plucker
        (fun (r : Fin k) (j : Fin n) ↦
          (V : Matrix (Fin n) (Fin n) ℝ) j (Fin.castLE hk r)) s ^ 2
        ∂haarOrthogonalMeasure n
  have hsum_eq :
      ∑ t : Set.powersetCard (Fin n) k,
        ∫ V : Matrix.orthogonalGroup (Fin n) ℝ,
          TauCeti.plucker
            (fun (r : Fin k) (j : Fin n) ↦
              (V : Matrix (Fin n) (Fin n) ℝ) j (Fin.castLE hk r)) t ^ 2
            ∂haarOrthogonalMeasure n =
        (Nat.choose n k : ℝ) * c := by
    have hconst :
        ∀ t ∈ (Finset.univ : Finset (Set.powersetCard (Fin n) k)),
          ∫ V : Matrix.orthogonalGroup (Fin n) ℝ,
            TauCeti.plucker
              (fun (r : Fin k) (j : Fin n) ↦
                (V : Matrix (Fin n) (Fin n) ℝ) j (Fin.castLE hk r)) t ^ 2
              ∂haarOrthogonalMeasure n = c :=
      fun t _ ↦ integral_plucker_sq_eq hk t s
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Fintype.card_eq_nat_card, Set.powersetCard.card, Nat.card_fin]
  have hsum_one :
      ∑ t : Set.powersetCard (Fin n) k,
        ∫ V : Matrix.orthogonalGroup (Fin n) ℝ,
          TauCeti.plucker
            (fun (r : Fin k) (j : Fin n) ↦
              (V : Matrix (Fin n) (Fin n) ℝ) j (Fin.castLE hk r)) t ^ 2
            ∂haarOrthogonalMeasure n = 1 := by
    rw [← integral_finsetSum Finset.univ fun t _ ↦ integrable_plucker_sq hk t]
    have hpoint :
        ∀ V : Matrix.orthogonalGroup (Fin n) ℝ,
          ∑ t : Set.powersetCard (Fin n) k,
            TauCeti.plucker
              (fun (r : Fin k) (j : Fin n) ↦
                (V : Matrix (Fin n) (Fin n) ℝ) j (Fin.castLE hk r)) t ^ 2 = 1 := by
      intro V
      have hcb := det_submatrix_transpose_mul_diagonal_mul hk (fun _ ↦ (1 : ℝ))
        (V : Matrix (Fin n) (Fin n) ℝ)
      simp only [Matrix.diagonal_one, Matrix.mul_one, Finset.prod_const_one, one_mul] at hcb
      have hVV : (V : Matrix (Fin n) (Fin n) ℝ)ᵀ * (V : Matrix (Fin n) (Fin n) ℝ) = 1 :=
        (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).1 V.property
      rw [hVV] at hcb
      have hsub :
          ((1 : Matrix (Fin n) (Fin n) ℝ).submatrix (Fin.castLE hk) (Fin.castLE hk)).det = 1 := by
        have h1 :
            (1 : Matrix (Fin n) (Fin n) ℝ).submatrix (Fin.castLE hk) (Fin.castLE hk) = 1 := by
          ext i j
          simp [Matrix.one_apply, Fin.castLE_inj]
        rw [h1, Matrix.det_one]
      rw [← hcb, hsub]
    simp_rw [hpoint]
    simp
  have hchoose_pos : (0 : ℝ) < Nat.choose n k := by
    exact_mod_cast Nat.choose_pos hk
  have hmul : (Nat.choose n k : ℝ) * c = 1 := hsum_eq.symm.trans hsum_one
  exact eq_inv_of_mul_eq_one_right hmul

/-- **Exact Haar expectation of a rotated diagonal principal minor**: for `k ≤ n` and
`d : Fin n → ℝ`, the expectation of the leading `k × k` principal minor of `Vᵀ * diagonal d * V`
under `haarOrthogonalMeasure n` equals `(Nat.choose n k : ℝ)⁻¹ * elemSymmSum d k`. -/
theorem integral_det_submatrix_transpose_mul_diagonal_mul_haarOrthogonalMeasure
    {n k : ℕ} (hk : k ≤ n) (d : Fin n → ℝ) :
    ∫ V : Matrix.orthogonalGroup (Fin n) ℝ,
      (((V : Matrix (Fin n) (Fin n) ℝ)ᵀ * Matrix.diagonal d *
        (V : Matrix (Fin n) (Fin n) ℝ)).submatrix (Fin.castLE hk) (Fin.castLE hk)).det
        ∂haarOrthogonalMeasure n =
      (Nat.choose n k : ℝ)⁻¹ * elemSymmSum d k := by
  simp_rw [det_submatrix_transpose_mul_diagonal_mul hk d]
  rw [integral_finsetSum Finset.univ fun s _ ↦ (integrable_plucker_sq hk s).const_mul _]
  simp_rw [integral_const_mul, integral_plucker_sq_haarOrthogonalMeasure hk]
  rw [← Finset.sum_mul, mul_comm, elemSymmSum_eq_sum_powersetCard]

/-- **Exact Haar expectation of a rotated Hermitian principal minor**: for `k ≤ n` and any real
symmetric (`IsHermitian`) matrix `A`, the expectation of the leading `k × k` principal minor of
`Vᵀ * A * V` under `haarOrthogonalMeasure n` equals
`(Nat.choose n k : ℝ)⁻¹ * elemSymmSum hA.eigenvalues k`. -/
theorem integral_det_submatrix_transpose_mul_hermitian_mul_haarOrthogonalMeasure
    {n k : ℕ} (hk : k ≤ n) {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) :
    ∫ V : Matrix.orthogonalGroup (Fin n) ℝ,
      (((V : Matrix (Fin n) (Fin n) ℝ)ᵀ * A *
        (V : Matrix (Fin n) (Fin n) ℝ)).submatrix (Fin.castLE hk) (Fin.castLE hk)).det
        ∂haarOrthogonalMeasure n =
      (Nat.choose n k : ℝ)⁻¹ * elemSymmSum hA.eigenvalues k := by
  let U₀ : Matrix.orthogonalGroup (Fin n) ℝ :=
    ⟨(hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ), by
      rw [Matrix.mem_orthogonalGroup_iff]
      have hu := Unitary.coe_mul_star_self hA.eigenvectorUnitary
      simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using hu⟩
  have hspec :
      A = (U₀ : Matrix (Fin n) (Fin n) ℝ) * Matrix.diagonal hA.eigenvalues *
        (U₀ : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
    have hs := hA.spectral_theorem
    simpa [U₀, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, Function.comp_def,
      RCLike.ofReal_real_eq_id] using hs
  have hpoint :
      ∀ V : Matrix.orthogonalGroup (Fin n) ℝ,
        (((V : Matrix (Fin n) (Fin n) ℝ)ᵀ * A *
          (V : Matrix (Fin n) (Fin n) ℝ)).submatrix (Fin.castLE hk) (Fin.castLE hk)).det =
          ((((U₀⁻¹ * V : Matrix.orthogonalGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)ᵀ *
            Matrix.diagonal hA.eigenvalues *
            ((U₀⁻¹ * V : Matrix.orthogonalGroup (Fin n) ℝ) :
              Matrix (Fin n) (Fin n) ℝ)).submatrix (Fin.castLE hk) (Fin.castLE hk)).det := by
    intro V
    congr 2
    have hUinv :
        ((U₀⁻¹ : Matrix.orthogonalGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) =
          (U₀ : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
      simp [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
    have hcoe :
        ((U₀⁻¹ * V : Matrix.orthogonalGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) =
          (U₀ : Matrix (Fin n) (Fin n) ℝ)ᵀ * (V : Matrix (Fin n) (Fin n) ℝ) := by
      rw [Submonoid.coe_mul, hUinv]
    rw [hcoe, Matrix.transpose_mul, Matrix.transpose_transpose]
    conv_lhs => rw [hspec]
    simp only [Matrix.mul_assoc]
  simp_rw [hpoint]
  rw [integral_mul_left_eq_self
    (fun V : Matrix.orthogonalGroup (Fin n) ℝ ↦
      (((V : Matrix (Fin n) (Fin n) ℝ)ᵀ * Matrix.diagonal hA.eigenvalues *
        (V : Matrix (Fin n) (Fin n) ℝ)).submatrix (Fin.castLE hk) (Fin.castLE hk)).det) U₀⁻¹]
  exact integral_det_submatrix_transpose_mul_diagonal_mul_haarOrthogonalMeasure hk hA.eigenvalues

/-- **`k = 1` trace corollary (submatrix determinant form)**: for `1 ≤ n` and real symmetric `A`,
the Haar expectation of the `1 × 1` leading principal minor of `Vᵀ * A * V` equals
`(n : ℝ)⁻¹ * A.trace`. -/
theorem integral_det_submatrix_one_transpose_mul_hermitian_mul_haarOrthogonalMeasure
    {n : ℕ} (hn : 1 ≤ n) {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) :
    ∫ V : Matrix.orthogonalGroup (Fin n) ℝ,
      (((V : Matrix (Fin n) (Fin n) ℝ)ᵀ * A *
        (V : Matrix (Fin n) (Fin n) ℝ)).submatrix (Fin.castLE hn) (Fin.castLE hn)).det
        ∂haarOrthogonalMeasure n =
      (n : ℝ)⁻¹ * A.trace := by
  rw [integral_det_submatrix_transpose_mul_hermitian_mul_haarOrthogonalMeasure hn hA,
    Nat.choose_one_right, elemSymmSum_one, hA.trace_eq_sum_eigenvalues]
  rfl

/-- **`k = 1` trace corollary (diagonal entry form)**: for `1 ≤ n` and real symmetric `A`, the
Haar expectation of `(Vᵀ * A * V) ⟨0, hn⟩ ⟨0, hn⟩` equals `(n : ℝ)⁻¹ * A.trace`. -/
theorem integral_entry_zero_zero_transpose_mul_hermitian_mul_haarOrthogonalMeasure
    {n : ℕ} (hn : 1 ≤ n) {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) :
    ∫ V : Matrix.orthogonalGroup (Fin n) ℝ,
      ((V : Matrix (Fin n) (Fin n) ℝ)ᵀ * A *
        (V : Matrix (Fin n) (Fin n) ℝ)) ⟨0, hn⟩ ⟨0, hn⟩
        ∂haarOrthogonalMeasure n =
      (n : ℝ)⁻¹ * A.trace := by
  have hpoint :
      ∀ V : Matrix.orthogonalGroup (Fin n) ℝ,
        ((V : Matrix (Fin n) (Fin n) ℝ)ᵀ * A *
          (V : Matrix (Fin n) (Fin n) ℝ)) ⟨0, hn⟩ ⟨0, hn⟩ =
          (((V : Matrix (Fin n) (Fin n) ℝ)ᵀ * A *
            (V : Matrix (Fin n) (Fin n) ℝ)).submatrix (Fin.castLE hn) (Fin.castLE hn)).det := by
    intro V
    rw [Matrix.det_unique]
    rfl
  simp_rw [hpoint]
  exact integral_det_submatrix_one_transpose_mul_hermitian_mul_haarOrthogonalMeasure hn hA

/-- **`k = n` determinant corollary**: for real symmetric `A`, the Haar expectation of the
full `n × n` principal minor of `Vᵀ * A * V` equals `A.det`. -/
theorem integral_det_submatrix_univ_transpose_mul_hermitian_mul_haarOrthogonalMeasure
    {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) :
    ∫ V : Matrix.orthogonalGroup (Fin n) ℝ,
      (((V : Matrix (Fin n) (Fin n) ℝ)ᵀ * A *
        (V : Matrix (Fin n) (Fin n) ℝ)).submatrix
          (Fin.castLE le_rfl) (Fin.castLE le_rfl)).det
        ∂haarOrthogonalMeasure n =
      A.det := by
  rw [integral_det_submatrix_transpose_mul_hermitian_mul_haarOrthogonalMeasure le_rfl hA,
    Nat.choose_self, Nat.cast_one, inv_one, one_mul, elemSymmSum_univ,
    hA.det_eq_prod_eigenvalues]
  simp [RCLike.ofReal_real_eq_id]

end HaarExpectations

/-! ### Section 4: Newton's inequalities and monotone ratio sequence -/

section NewtonInequalities

private lemma coeff_prod_C_mul_X_add_one {n : ℕ} (d : Fin n → ℝ) (s : Finset (Fin n)) (r : ℕ) :
    (∏ i ∈ s, (C (d i) * X + 1)).coeff r =
      ∑ t ∈ s.powersetCard r, ∏ i ∈ t, d i := by
  classical
  induction s using Finset.induction_on generalizing r with
  | empty =>
    cases r with
    | zero => simp
    | succ m =>
      have hempty : (∅ : Finset (Fin n)).powersetCard (m + 1) = ∅ :=
        Finset.powersetCard_eq_empty.mpr (by simp)
      simp [coeff_one, hempty]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    cases r with
    | zero =>
      simp only [coeff_zero_eq_eval_zero, eval_mul, eval_add, eval_C, eval_X, eval_one,
        mul_zero, zero_add, one_mul, Finset.powersetCard_zero, Finset.sum_singleton,
        Finset.prod_empty]
      have h0 := ih 0
      simpa [coeff_zero_eq_eval_zero] using h0
    | succ m =>
      have hLHS :
          ((C (d a) * X + 1) * ∏ i ∈ s, (C (d i) * X + 1)).coeff (m + 1) =
            d a * (∏ i ∈ s, (C (d i) * X + 1)).coeff m +
              (∏ i ∈ s, (C (d i) * X + 1)).coeff (m + 1) := by
        rw [add_mul, one_mul, coeff_add, mul_assoc, coeff_C_mul, coeff_X_mul]
      have hdisj :
          Disjoint (s.powersetCard (m + 1)) ((s.powersetCard m).image (insert a)) := by
        rw [Finset.disjoint_left]
        intro t ht1 ht2
        rw [Finset.mem_powersetCard] at ht1
        rw [Finset.mem_image] at ht2
        obtain ⟨u, _, rfl⟩ := ht2
        exact ha (ht1.1 (Finset.mem_insert_self a u))
      have hinj : Set.InjOn (insert a) ((s.powersetCard m : Finset (Finset (Fin n))) :
          Set (Finset (Fin n))) := by
        intro u hu v hv huv
        rw [Finset.mem_coe, Finset.mem_powersetCard] at hu hv
        have hau : a ∉ u := fun hmem ↦ ha (hu.1 hmem)
        have hav : a ∉ v := fun hmem ↦ ha (hv.1 hmem)
        have h := congrArg (fun w : Finset (Fin n) ↦ w.erase a) huv
        simpa [Finset.erase_insert hau, Finset.erase_insert hav] using h
      have hRHS :
          ∑ t ∈ (insert a s).powersetCard (m + 1), ∏ i ∈ t, d i =
            (∑ t ∈ s.powersetCard (m + 1), ∏ i ∈ t, d i) +
              d a * ∑ u ∈ s.powersetCard m, ∏ i ∈ u, d i := by
        rw [Finset.powersetCard_succ_insert ha, Finset.sum_union hdisj, Finset.sum_image hinj,
          Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun u hu ↦ ?_
        rw [Finset.mem_powersetCard] at hu
        exact Finset.prod_insert fun hmem ↦ ha (hu.1 hmem)
      rw [hLHS, hRHS, ih m, ih (m + 1), add_comm]

private lemma card_roots_le_iterate_derivative (p : ℝ[X]) (r : ℕ) :
    Multiset.card p.roots ≤ Multiset.card (derivative^[r] p).roots + r := by
  induction r generalizing p with
  | zero => simp
  | succ r ih =>
    have hstep :=
      (TauCeti.RealClosure.polynomialRolle_of_isRealClosed (R := ℝ)).card_roots_le_derivative p
    have hrec := ih p.derivative
    rw [Function.iterate_succ_apply]
    omega

private lemma natDegree_iterate_derivative_eq (p : ℝ[X]) (r : ℕ) :
    (derivative^[r] p).natDegree = p.natDegree - r := by
  induction r generalizing p with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply, ih p.derivative, natDegree_derivative]
    omega

private lemma descFactorial_zero_right (m : ℕ) : m.descFactorial m = m.factorial :=
  Nat.descFactorial_self m

private lemma descFactorial_one_right (m : ℕ) : (m + 1).descFactorial m = (m + 1).factorial := by
  rw [Nat.descFactorial_eq_factorial_mul_choose,
    ← Nat.choose_symm (by omega : m ≤ m + 1), show m + 1 - m = 1 by omega,
    Nat.choose_one_right, mul_comm, Nat.factorial_succ]

private lemma two_mul_descFactorial_two_right (m : ℕ) :
    2 * (m + 2).descFactorial m = (m + 2).factorial := by
  have h1 := Nat.descFactorial_eq_factorial_mul_choose (m + 2) m
  have h2 : (m + 2).choose m = (m + 2).choose 2 := by
    rw [← Nat.choose_symm (by omega : m ≤ m + 2), show m + 2 - m = 2 by omega]
  have h3 := Nat.choose_mul_factorial_mul_factorial (by omega : 2 ≤ m + 2)
  rw [show m + 2 - 2 = m by omega, show (2 : ℕ).factorial = 2 by decide] at h3
  rw [h1, h2]
  linarith

private lemma newton_inequality_of_forall_ne_zero {n k : ℕ} {d : Fin n → ℝ}
    (hd : ∀ i, d i ≠ 0) (hk1 : 1 ≤ k) (hk : k + 1 ≤ n) :
    (elemSymmSum d (k - 1) / (Nat.choose n (k - 1) : ℝ)) *
      (elemSymmSum d (k + 1) / (Nat.choose n (k + 1) : ℝ)) ≤
        (elemSymmSum d k / (Nat.choose n k : ℝ)) ^ 2 := by
  by_cases he : elemSymmSum d (k - 1) = 0
  · rw [he, zero_div, zero_mul]
    exact sq_nonneg _
  let g : ℝ[X] := ∏ i : Fin n, (C (d i) * X + 1)
  have hg_coeff (j : ℕ) : g.coeff j = elemSymmSum d j := by
    simpa [g, elemSymmSum_def] using coeff_prod_C_mul_X_add_one d Finset.univ j
  have hfac_ne (i : Fin n) : C (d i) * X + 1 ≠ 0 := by
    intro h0
    have hc : d i = 0 := by
      have h1 := congrArg (fun p : ℝ[X] ↦ p.coeff 1) h0
      simpa [coeff_one] using h1
    exact hd i hc
  have hfac_deg (i : Fin n) : (C (d i) * X + 1).natDegree = 1 := by
    have hle : (C (d i) * X + 1).natDegree ≤ 1 := by compute_degree!
    have hge : 1 ≤ (C (d i) * X + 1).natDegree :=
      le_natDegree_of_ne_zero (by simp [coeff_one, hd i])
    omega
  have hg_deg : g.natDegree = n := by
    rw [show g = ∏ i ∈ Finset.univ, (C (d i) * X + 1) from rfl,
      natDegree_prod _ _ (fun i _ ↦ hfac_ne i)]
    simp [hfac_deg]
  have hg_roots_card : Multiset.card g.roots = n := by
    rw [show g = ∏ i ∈ Finset.univ, (C (d i) * X + 1) from rfl,
      roots_prod _ _ (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hfac_ne i)]
    simp only [Multiset.card_bind, Finset.sum_map_val]
    have hcard_i (i : Fin n) : Multiset.card (C (d i) * X + 1).roots = 1 := by
      have hr : (C (d i) * X + 1).roots = {-( (d i)⁻¹ * 1)} := by
        simpa using roots_C_mul_X_add_C (1 : ℝ) (hd i)
      rw [hr]
      simp
    simp [hcard_i]
  let m : ℕ := k - 1
  have hm_add : m + 2 ≤ n := by omega
  let g₁ : ℝ[X] := derivative^[m] g
  have hg₁_deg : g₁.natDegree = n - m := by
    rw [show g₁ = derivative^[m] g from rfl, natDegree_iterate_derivative_eq, hg_deg]
  have hg₁_ne : g₁ ≠ 0 := by
    intro h0
    rw [h0, natDegree_zero] at hg₁_deg
    omega
  have hg₁_roots_ge : n - m ≤ Multiset.card g₁.roots := by
    have h := card_roots_le_iterate_derivative g m
    rw [show derivative^[m] g = g₁ from rfl, hg_roots_card] at h
    omega
  have hg₁_roots_card : Multiset.card g₁.roots = n - m :=
    le_antisymm (by simpa [hg₁_deg] using g₁.card_roots') hg₁_roots_ge
  have hg₁_coeff (s : ℕ) :
      g₁.coeff s = ((s + m).descFactorial m : ℝ) * elemSymmSum d (s + m) := by
    rw [show g₁ = derivative^[m] g from rfl, coeff_iterate_derivative, nsmul_eq_mul, hg_coeff]
  have hg₁_c0 : g₁.coeff 0 ≠ 0 := by
    rw [hg₁_coeff 0, zero_add, descFactorial_zero_right]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)) (by simpa [m] using he)
  let g₂ : ℝ[X] := g₁.reverse
  have hg₂_deg : g₂.natDegree = n - m := by
    rw [show g₂ = g₁.reverse from rfl, reverse_natDegree,
      natTrailingDegree_eq_zero.mpr (Or.inr hg₁_c0), Nat.sub_zero, hg₁_deg]
  have hg₂_ne : g₂ ≠ 0 := reverse_eq_zero.not.mpr hg₁_ne
  have hg₂_roots_ge : n - m ≤ Multiset.card g₂.roots := by
    have hmap : g₁.roots.map Inv.inv ≤ g₂.roots := by
      rw [Multiset.le_iff_count]
      intro b
      by_cases hb : b = 0
      · subst hb
        have h0 : (g₁.roots.map Inv.inv).count 0 = 0 := by
          rw [Multiset.count_eq_zero, Multiset.mem_map]
          rintro ⟨a, ha, ha0⟩
          have ha_ne : a ≠ 0 := by
            intro hzero
            subst hzero
            have hr0 := (mem_roots hg₁_ne).1 ha
            exact hg₁_c0 (by simpa [coeff_zero_eq_eval_zero] using hr0)
          exact inv_ne_zero ha_ne ha0
        rw [h0]
        exact Nat.zero_le _
      · have hinv : (g₁.roots.map Inv.inv).count b = g₁.roots.count b⁻¹ := by
          conv_lhs =>
            rw [← inv_inv b, Multiset.count_map_eq_count' Inv.inv g₁.roots inv_injective b⁻¹]
        rw [hinv, Polynomial.count_roots, ← rootMultiplicity_reverse g₁ (inv_ne_zero hb),
          inv_inv, ← Polynomial.count_roots]
    calc
      n - m = Multiset.card g₁.roots := hg₁_roots_card.symm
      _ = Multiset.card (g₁.roots.map Inv.inv) := (Multiset.card_map _ _).symm
      _ ≤ Multiset.card g₂.roots := Multiset.card_le_card hmap
  have hg₂_roots_card : Multiset.card g₂.roots = n - m :=
    le_antisymm (by simpa [hg₂_deg] using g₂.card_roots') hg₂_roots_ge
  let r : ℕ := n - k - 1
  have hr_add : r + 2 = n - m := by omega
  let q : ℝ[X] := derivative^[r] g₂
  have hq_deg : q.natDegree = 2 := by
    rw [show q = derivative^[r] g₂ from rfl, natDegree_iterate_derivative_eq, hg₂_deg]
    omega
  have hq_ne : q ≠ 0 := by
    intro h0
    rw [h0, natDegree_zero] at hq_deg
    omega
  have hq_roots_ge : 2 ≤ Multiset.card q.roots := by
    have h := card_roots_le_iterate_derivative g₂ r
    rw [show derivative^[r] g₂ = q from rfl, hg₂_roots_card] at h
    omega
  obtain ⟨x, hx⟩ :=
    Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp (by omega : 0 < Multiset.card q.roots))
  have hqx : q.eval x = 0 := (mem_roots hq_ne).1 hx
  have hq_eq : q = C (q.coeff 2) * X ^ 2 + C (q.coeff 1) * X + C (q.coeff 0) := by
    ext i
    match i with
    | 0 => simp
    | 1 => simp
    | 2 => simp
    | i + 3 =>
      rw [coeff_eq_zero_of_natDegree_lt (by omega)]
      simp
  have hquad : q.coeff 2 * (x * x) + q.coeff 1 * x + q.coeff 0 = 0 := by
    have h1 := congrArg (eval x) hq_eq
    rw [hqx] at h1
    simpa [eval_add, eval_mul, eval_C, eval_X, eval_pow, sq] using h1.symm
  have hdisc : 0 ≤ discrim (q.coeff 2) (q.coeff 1) (q.coeff 0) := by
    rw [discrim_eq_sq_of_quadratic_eq_zero hquad]
    exact sq_nonneg _
  have hg₂_coeff (t : ℕ) (ht : t ≤ n - m) :
      g₂.coeff t = g₁.coeff (n - m - t) := by
    rw [show g₂ = g₁.reverse from rfl, coeff_reverse, hg₁_deg, revAt_le ht]
  have hq_c0 :
      q.coeff 0 =
        ((r.factorial * (k + 1).descFactorial (k - 1) : ℕ) : ℝ) * elemSymmSum d (k + 1) := by
    have hr0 : r ≤ n - m := by omega
    rw [show q = derivative^[r] g₂ from rfl, coeff_iterate_derivative, zero_add,
      nsmul_eq_mul, hg₂_coeff r hr0, show n - m - r = 2 by omega, hg₁_coeff 2,
      descFactorial_zero_right, show 2 + m = k + 1 by omega, show m = k - 1 from rfl]
    push_cast
    ring
  have hq_c1 :
      q.coeff 1 =
        (((r + 1).factorial * k.descFactorial (k - 1) : ℕ) : ℝ) * elemSymmSum d k := by
    have hr1 : r + 1 ≤ n - m := by omega
    rw [show q = derivative^[r] g₂ from rfl, coeff_iterate_derivative,
      show 1 + r = r + 1 by omega, nsmul_eq_mul, hg₂_coeff (r + 1) hr1,
      show n - m - (r + 1) = 1 by omega, hg₁_coeff 1, descFactorial_one_right,
      show 1 + m = k by omega, show m = k - 1 from rfl]
    push_cast
    ring
  have hq_c2 :
      q.coeff 2 =
        (((r + 2).descFactorial r * (k - 1).factorial : ℕ) : ℝ) * elemSymmSum d (k - 1) := by
    have hr2 : r + 2 ≤ n - m := by omega
    rw [show q = derivative^[r] g₂ from rfl, coeff_iterate_derivative,
      show 2 + r = r + 2 by omega, nsmul_eq_mul, hg₂_coeff (r + 2) hr2,
      show n - m - (r + 2) = 0 by omega, hg₁_coeff 0, zero_add, descFactorial_zero_right,
      show m = k - 1 from rfl]
    push_cast
    ring
  have hd_fac_k1 : 2 * (k + 1).descFactorial (k - 1) = (k + 1).factorial := by
    have h := two_mul_descFactorial_two_right (k - 1)
    rwa [show k - 1 + 2 = k + 1 by omega] at h
  have hd_fac_k : k.descFactorial (k - 1) = k.factorial := by
    have h := descFactorial_one_right (k - 1)
    rwa [show k - 1 + 1 = k by omega] at h
  have hd_fac_r2 : 2 * (r + 2).descFactorial r = (r + 2).factorial :=
    two_mul_descFactorial_two_right r
  have h4ac :
      4 * q.coeff 2 * q.coeff 0 =
        (((k - 1).factorial * (r + 2).factorial : ℕ) : ℝ) * elemSymmSum d (k - 1) *
          ((((k + 1).factorial * r.factorial : ℕ) : ℝ) * elemSymmSum d (k + 1)) := by
    rw [hq_c2, hq_c0]
    have hnat :
        4 * ((r + 2).descFactorial r * (k - 1).factorial) *
            (r.factorial * (k + 1).descFactorial (k - 1)) =
          ((k - 1).factorial * (r + 2).factorial) *
            ((k + 1).factorial * r.factorial) := by
      calc
        4 * ((r + 2).descFactorial r * (k - 1).factorial) *
            (r.factorial * (k + 1).descFactorial (k - 1)) =
            (k - 1).factorial * (2 * (r + 2).descFactorial r) *
              ((2 * (k + 1).descFactorial (k - 1)) * r.factorial) := by ring
        _ = ((k - 1).factorial * (r + 2).factorial) *
              ((k + 1).factorial * r.factorial) := by rw [hd_fac_r2, hd_fac_k1]
    have hreal :
        (4 : ℝ) * (((r + 2).descFactorial r * (k - 1).factorial : ℕ) : ℝ) *
            ((r.factorial * (k + 1).descFactorial (k - 1) : ℕ) : ℝ) =
          (((k - 1).factorial * (r + 2).factorial : ℕ) : ℝ) *
            (((k + 1).factorial * r.factorial : ℕ) : ℝ) := by
      exact_mod_cast hnat
    linear_combination elemSymmSum d (k - 1) * elemSymmSum d (k + 1) * hreal
  have hb2 :
      q.coeff 1 * q.coeff 1 =
        ((((k.factorial * (r + 1).factorial : ℕ) : ℝ) * elemSymmSum d k) ^ 2) := by
    rw [hq_c1, hd_fac_k]
    push_cast
    ring
  have hdisc_ineq :
      (((k - 1).factorial * (r + 2).factorial : ℕ) : ℝ) * elemSymmSum d (k - 1) *
          ((((k + 1).factorial * r.factorial : ℕ) : ℝ) * elemSymmSum d (k + 1)) ≤
        (((k.factorial * (r + 1).factorial : ℕ) : ℝ) * elemSymmSum d k) ^ 2 := by
    rw [← h4ac, ← hb2]
    rw [discrim] at hdisc
    linarith
  have hch_prev :
      ((n.choose (k - 1) : ℝ) * (((k - 1).factorial * (r + 2).factorial : ℕ) : ℝ)) =
        (n.factorial : ℝ) := by
    have h := Nat.choose_mul_factorial_mul_factorial (by omega : k - 1 ≤ n)
    rw [show n - (k - 1) = r + 2 by omega, mul_assoc] at h
    exact_mod_cast h
  have hch_curr :
      ((n.choose k : ℝ) * ((k.factorial * (r + 1).factorial : ℕ) : ℝ)) =
        (n.factorial : ℝ) := by
    have h := Nat.choose_mul_factorial_mul_factorial (by omega : k ≤ n)
    rw [show n - k = r + 1 by omega, mul_assoc] at h
    exact_mod_cast h
  have hch_next :
      ((n.choose (k + 1) : ℝ) * (((k + 1).factorial * r.factorial : ℕ) : ℝ)) =
        (n.factorial : ℝ) := by
    have h := Nat.choose_mul_factorial_mul_factorial (by omega : k + 1 ≤ n)
    rw [show n - (k + 1) = r by omega, mul_assoc] at h
    exact_mod_cast h
  have hc1_pos : (0 : ℝ) < n.choose (k - 1) := by exact_mod_cast Nat.choose_pos (by omega)
  have hc2_pos : (0 : ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos (by omega)
  have hc3_pos : (0 : ℝ) < n.choose (k + 1) := by exact_mod_cast Nat.choose_pos hk
  have hnf_pos : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hrew_prev :
      elemSymmSum d (k - 1) / (n.choose (k - 1) : ℝ) =
        (((k - 1).factorial * (r + 2).factorial : ℕ) : ℝ) * elemSymmSum d (k - 1) /
          (n.factorial : ℝ) := by
    rw [eq_div_iff hnf_pos.ne']
    have hc1_ne : (n.choose (k - 1) : ℝ) ≠ 0 := hc1_pos.ne'
    calc
      elemSymmSum d (k - 1) / (n.choose (k - 1) : ℝ) * (n.factorial : ℝ)
        = elemSymmSum d (k - 1) / (n.choose (k - 1) : ℝ) *
            ((n.choose (k - 1) : ℝ) * (((k - 1).factorial * (r + 2).factorial : ℕ) : ℝ)) := by
          rw [hch_prev]
      _ = (((k - 1).factorial * (r + 2).factorial : ℕ) : ℝ) * elemSymmSum d (k - 1) := by
          field_simp [hc1_ne]
  have hrew_curr :
      elemSymmSum d k / (n.choose k : ℝ) =
        ((k.factorial * (r + 1).factorial : ℕ) : ℝ) * elemSymmSum d k / (n.factorial : ℝ) := by
    rw [eq_div_iff hnf_pos.ne']
    have hc2_ne : (n.choose k : ℝ) ≠ 0 := hc2_pos.ne'
    calc
      elemSymmSum d k / (n.choose k : ℝ) * (n.factorial : ℝ)
        = elemSymmSum d k / (n.choose k : ℝ) *
            ((n.choose k : ℝ) * ((k.factorial * (r + 1).factorial : ℕ) : ℝ)) := by
          rw [hch_curr]
      _ = ((k.factorial * (r + 1).factorial : ℕ) : ℝ) * elemSymmSum d k := by
          field_simp [hc2_ne]
  have hrew_next :
      elemSymmSum d (k + 1) / (n.choose (k + 1) : ℝ) =
        (((k + 1).factorial * r.factorial : ℕ) : ℝ) * elemSymmSum d (k + 1) /
          (n.factorial : ℝ) := by
    rw [eq_div_iff hnf_pos.ne']
    have hc3_ne : (n.choose (k + 1) : ℝ) ≠ 0 := hc3_pos.ne'
    calc
      elemSymmSum d (k + 1) / (n.choose (k + 1) : ℝ) * (n.factorial : ℝ)
        = elemSymmSum d (k + 1) / (n.choose (k + 1) : ℝ) *
            ((n.choose (k + 1) : ℝ) * (((k + 1).factorial * r.factorial : ℕ) : ℝ)) := by
          rw [hch_next]
      _ = (((k + 1).factorial * r.factorial : ℕ) : ℝ) * elemSymmSum d (k + 1) := by
          field_simp [hc3_ne]
  rw [hrew_prev, hrew_curr, hrew_next, div_mul_div_comm, div_pow, ← sq]
  exact div_le_div_of_nonneg_right hdisc_ineq (sq_nonneg _)

/-- **Newton's inequality**: for every `d : Fin n → ℝ` and `1 ≤ k`, `k + 1 ≤ n`, the normalized
elementary symmetric means `e_r / C(n, r)` are log-concave:
`(e_{k - 1} / C(n, k - 1)) * (e_{k + 1} / C(n, k + 1)) ≤ (e_k / C(n, k)) ^ 2`. -/
theorem newton_inequality {n k : ℕ} (d : Fin n → ℝ) (hk1 : 1 ≤ k) (hk : k + 1 ≤ n) :
    (elemSymmSum d (k - 1) / (Nat.choose n (k - 1) : ℝ)) *
      (elemSymmSum d (k + 1) / (Nat.choose n (k + 1) : ℝ)) ≤
        (elemSymmSum d k / (Nat.choose n k : ℝ)) ^ 2 := by
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i : Fin n, d i + ε ≠ 0 := by
    rw [Filter.eventually_all]
    intro i
    by_cases hdi : d i = 0
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      simpa [hdi] using hε.ne'
    · have hcont : ContinuousAt (fun ε : ℝ ↦ d i + ε) 0 := by fun_prop
      exact nhdsWithin_le_nhds (hcont.eventually_ne (by simpa using hdi))
  have hineq :
      ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        (elemSymmSum (fun i ↦ d i + ε) (k - 1) / (Nat.choose n (k - 1) : ℝ)) *
          (elemSymmSum (fun i ↦ d i + ε) (k + 1) / (Nat.choose n (k + 1) : ℝ)) ≤
            (elemSymmSum (fun i ↦ d i + ε) k / (Nat.choose n k : ℝ)) ^ 2 := by
    filter_upwards [hev] with ε hε
    exact newton_inequality_of_forall_ne_zero hε hk1 hk
  have hcont_elem (m : ℕ) : Continuous fun ε : ℝ ↦ elemSymmSum (fun i ↦ d i + ε) m := by
    unfold elemSymmSum
    fun_prop
  have hcont_lhs :
      Continuous fun ε : ℝ ↦
        (elemSymmSum (fun i ↦ d i + ε) (k - 1) / (Nat.choose n (k - 1) : ℝ)) *
          (elemSymmSum (fun i ↦ d i + ε) (k + 1) / (Nat.choose n (k + 1) : ℝ)) := by
    fun_prop
  have hcont_rhs :
      Continuous fun ε : ℝ ↦
        (elemSymmSum (fun i ↦ d i + ε) k / (Nat.choose n k : ℝ)) ^ 2 := by
    fun_prop
  have htl :
      Tendsto
        (fun ε : ℝ ↦
          (elemSymmSum (fun i ↦ d i + ε) (k - 1) / (Nat.choose n (k - 1) : ℝ)) *
            (elemSymmSum (fun i ↦ d i + ε) (k + 1) / (Nat.choose n (k + 1) : ℝ)))
        (𝓝[>] (0 : ℝ))
        (𝓝 ((elemSymmSum d (k - 1) / (Nat.choose n (k - 1) : ℝ)) *
          (elemSymmSum d (k + 1) / (Nat.choose n (k + 1) : ℝ)))) := by
    simpa using (hcont_lhs.continuousAt (x := (0 : ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  have htr :
      Tendsto (fun ε : ℝ ↦ (elemSymmSum (fun i ↦ d i + ε) k / (Nat.choose n k : ℝ)) ^ 2)
        (𝓝[>] (0 : ℝ)) (𝓝 ((elemSymmSum d k / (Nat.choose n k : ℝ)) ^ 2)) := by
    simpa using (hcont_rhs.continuousAt (x := (0 : ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  exact le_of_tendsto_of_tendsto htl htr hineq

/-- Normalized consecutive ratio `k / (n - k + 1) * (e_k / e_{k - 1})` of elementary symmetric
sums, equal to the ratio `p_k / p_{k - 1}` of normalized symmetric means for `1 ≤ k ≤ n`. -/
def elemSymmSumRatio {n : ℕ} (d : Fin n → ℝ) (k : ℕ) : ℝ :=
  (k : ℝ) / ((n : ℝ) - k + 1) * (elemSymmSum d k / elemSymmSum d (k - 1))

/-- Definitional unfolding of `elemSymmSumRatio`. -/
theorem elemSymmSumRatio_def {n : ℕ} (d : Fin n → ℝ) (k : ℕ) :
    elemSymmSumRatio d k =
      (k : ℝ) / ((n : ℝ) - k + 1) * (elemSymmSum d k / elemSymmSum d (k - 1)) :=
  rfl

/-- At `k = 1` (with `1 ≤ n`), `elemSymmSumRatio d 1` equals the arithmetic mean
`(n : ℝ)⁻¹ * ∑ i, d i`. -/
@[simp, grind =]
theorem elemSymmSumRatio_one {n : ℕ} (hn : 1 ≤ n) (d : Fin n → ℝ) :
    elemSymmSumRatio d 1 = (n : ℝ)⁻¹ * ∑ i : Fin n, d i := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  rw [elemSymmSumRatio_def]
  simp only [Nat.cast_one, Nat.sub_self, elemSymmSum_zero, div_one, elemSymmSum_one]
  have hden : (n : ℝ) - 1 + 1 = (n : ℝ) := by ring
  rw [hden, one_div]

private lemma elemSymmSum_pred_eq_prod_mul_sum_inv {n : ℕ} (hn : 1 ≤ n) {d : Fin n → ℝ}
    (hd : ∀ i, d i ≠ 0) :
    elemSymmSum d (n - 1) = (∏ i : Fin n, d i) * ∑ i : Fin n, (d i)⁻¹ := by
  rw [elemSymmSum_def, Finset.mul_sum]
  symm
  refine Finset.sum_bij (fun i _ ↦ Finset.univ.erase i) ?_ ?_ ?_ ?_
  · intro i _
    rw [Finset.mem_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin]
    exact ⟨Finset.subset_univ _, rfl⟩
  · intro i₁ _ i₂ _ heq
    by_contra hne
    have hmem : i₁ ∈ Finset.univ.erase i₂ := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i₁⟩
    rw [← heq] at hmem
    exact Finset.notMem_erase i₁ Finset.univ hmem
  · intro s hs
    have hcard : s.card = n - 1 := (Finset.mem_powersetCard.mp hs).2
    have hdiff : (Finset.univ \ s).card = 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ s), Finset.card_univ,
        Fintype.card_fin, hcard]
      omega
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hdiff
    refine ⟨i, Finset.mem_univ i, ?_⟩
    ext j
    have hnot : j ∉ s ↔ j = i := by
      rw [← Finset.mem_singleton, ← hi, Finset.mem_sdiff]
      simp
    simp only [Finset.mem_erase, ne_eq, Finset.mem_univ, and_true]
    tauto
  · intro i _
    have hmul := Finset.mul_prod_erase Finset.univ d (Finset.mem_univ i)
    rw [← hmul]
    field_simp [hd i]

/-- At `k = n` (with `1 ≤ n` and `∀ i, 0 < d i`), `elemSymmSumRatio d n` is the harmonic mean
`(n : ℝ) / ∑ i, (d i)⁻¹`. -/
theorem elemSymmSumRatio_self {n : ℕ} (hn : 1 ≤ n) {d : Fin n → ℝ} (hd : ∀ i, 0 < d i) :
    elemSymmSumRatio d n = (n : ℝ) / ∑ i : Fin n, (d i)⁻¹ := by
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hd_ne : ∀ i, d i ≠ 0 := fun i ↦ (hd i).ne'
  have hprod_ne : (∏ i : Fin n, d i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ hd_ne i
  have hsum_ne : (∑ i : Fin n, (d i)⁻¹) ≠ 0 :=
    (Finset.sum_pos (fun i _ ↦ inv_pos.mpr (hd i)) Finset.univ_nonempty).ne'
  rw [elemSymmSumRatio_def, elemSymmSum_univ, elemSymmSum_pred_eq_prod_mul_sum_inv hn hd_ne]
  have hden : (n : ℝ) - n + 1 = 1 := by ring
  rw [hden, div_one]
  field_simp [hprod_ne, hsum_ne]

private lemma elemSymmSumRatio_eq_div_normalized {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (d : Fin n → ℝ) :
    elemSymmSumRatio d k =
      (elemSymmSum d k / (Nat.choose n k : ℝ)) /
        (elemSymmSum d (k - 1) / (Nat.choose n (k - 1) : ℝ)) := by
  have hch_rel :
      (k : ℝ) * (Nat.choose n k : ℝ) = ((n : ℝ) - k + 1) * (Nat.choose n (k - 1) : ℝ) := by
    have hnat := Nat.choose_succ_right_eq n (k - 1)
    rw [show k - 1 + 1 = k by omega] at hnat
    have h1 : (n - (k - 1) : ℕ) = n - k + 1 := by omega
    rw [h1] at hnat
    have hreal : (Nat.choose n k : ℝ) * (k : ℝ) =
        (Nat.choose n (k - 1) : ℝ) * ((n - k + 1 : ℕ) : ℝ) := by
      exact_mod_cast hnat
    have hcast : ((n - k + 1 : ℕ) : ℝ) = (n : ℝ) - k + 1 := by
      have : (k : ℝ) ≤ n := by exact_mod_cast hkn
      rw [Nat.cast_add, Nat.cast_sub hkn, Nat.cast_one]
    rw [hcast] at hreal
    linarith
  have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have hnk_pos : (0 : ℝ) < (n : ℝ) - k + 1 := by
    have : (k : ℝ) ≤ n := by exact_mod_cast hkn
    linarith
  have hc1_ne : (Nat.choose n (k - 1) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega : k - 1 ≤ n)).ne'
  have hc2_ne : (Nat.choose n k : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos hkn).ne'
  rw [elemSymmSumRatio_def]
  have hratio :
      (k : ℝ) / ((n : ℝ) - k + 1) = (Nat.choose n (k - 1) : ℝ) / (Nat.choose n k : ℝ) := by
    rw [div_eq_div_iff hnk_pos.ne' hc2_ne]
    linarith
  rw [hratio]
  simp only [div_eq_mul_inv, mul_inv, inv_inv]
  ring

/-- **Monotonicity of consecutive normalized symmetric ratios**: for `∀ i, 0 < d i`, `1 ≤ k`, and
`k + 1 ≤ n`, `elemSymmSumRatio d (k + 1) ≤ elemSymmSumRatio d k`. -/
theorem elemSymmSum_ratio_le {n k : ℕ} {d : Fin n → ℝ} (hd : ∀ i, 0 < d i)
    (hk1 : 1 ≤ k) (hk : k + 1 ≤ n) :
    elemSymmSumRatio d (k + 1) ≤ elemSymmSumRatio d k := by
  rw [elemSymmSumRatio_eq_div_normalized (by omega : 1 ≤ k + 1) hk,
    elemSymmSumRatio_eq_div_normalized hk1 (by omega : k ≤ n),
    Nat.add_sub_cancel]
  have hp_prev : 0 < elemSymmSum d (k - 1) / (Nat.choose n (k - 1) : ℝ) :=
    div_pos (elemSymmSum_pos_of_pos hd (by omega)) (by exact_mod_cast Nat.choose_pos (by omega))
  have hp_curr : 0 < elemSymmSum d k / (Nat.choose n k : ℝ) :=
    div_pos (elemSymmSum_pos_of_pos hd (by omega)) (by exact_mod_cast Nat.choose_pos (by omega))
  rw [div_le_div_iff₀ hp_curr hp_prev, ← sq]
  simpa only [mul_comm] using newton_inequality d hk1 hk

/-- **Antitonicity of normalized elementary symmetric ratios on `Set.Icc 1 n`**: for
`∀ i, 0 < d i`, the map `k ↦ elemSymmSumRatio d k` is antitone on `{1, ..., n}`. -/
theorem elemSymmSum_ratio_antitone {n : ℕ} {d : Fin n → ℝ} (hd : ∀ i, 0 < d i) :
    AntitoneOn (elemSymmSumRatio d) (Set.Icc 1 n) := by
  intro j hj k hk hjk
  rcases hj with ⟨hj1, _⟩
  rcases hk with ⟨_, hkn⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hjk
  have hstep : ∀ m : ℕ, j + m ≤ n → elemSymmSumRatio d (j + m) ≤ elemSymmSumRatio d j := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      exact (elemSymmSum_ratio_le hd (k := j + m) (by omega) (by omega)).trans (ih (by omega))
  exact hstep m hkn

/-- **Harmonic mean ≤ arithmetic mean** as the endpoint inequality `r_n ≤ r_1` of
`elemSymmSum_ratio_antitone`. -/
theorem harmonicMean_le_arithmeticMean {n : ℕ} (hn : 1 ≤ n) {d : Fin n → ℝ} (hd : ∀ i, 0 < d i) :
    (n : ℝ) / ∑ i : Fin n, (d i)⁻¹ ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, d i := by
  rw [← elemSymmSumRatio_self hn hd, ← elemSymmSumRatio_one hn d]
  exact elemSymmSum_ratio_antitone hd ⟨le_rfl, hn⟩ ⟨hn, le_rfl⟩ hn

end NewtonInequalities

/-! ### Section 5: Non-vacuity `Fin 2` witnesses (`d = ![1, 4]`) -/

section Witnesses

/-- Non-vacuity `Fin 2` witness for `elemSymmSum` on `d = ![1, 4]`. -/
theorem elemSymmSum_fin_two_witness :
    let d : Fin 2 → ℝ := ![1, 4]
    elemSymmSum d 0 = 1 ∧ elemSymmSum d 1 = 5 ∧ elemSymmSum d 2 = 4 := by
  refine ⟨elemSymmSum_zero _, ?_, ?_⟩
  · rw [elemSymmSum_one, Fin.sum_univ_two]
    norm_num
  · rw [elemSymmSum_univ, Fin.prod_univ_two]
    norm_num

/-- Non-vacuity `Fin 2` witness for exact `O(2)` Haar expectations of leading `k × k` principal
minors of `Vᵀ * diag(1, 4) * V` (`2.5` for `k = 1`, `4` for `k = 2`). -/
theorem haarOrthogonalMeasure_fin_two_minors_witness :
    let d : Fin 2 → ℝ := ![1, 4]
    (∫ V : Matrix.orthogonalGroup (Fin 2) ℝ,
      (((V : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * Matrix.diagonal d *
        (V : Matrix (Fin 2) (Fin 2) ℝ)).submatrix
          (Fin.castLE (by decide : 1 ≤ 2)) (Fin.castLE (by decide : 1 ≤ 2))).det
        ∂haarOrthogonalMeasure 2 = 5 / 2) ∧
      (∫ V : Matrix.orthogonalGroup (Fin 2) ℝ,
        (((V : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * Matrix.diagonal d *
          (V : Matrix (Fin 2) (Fin 2) ℝ)).submatrix
            (Fin.castLE (by decide : 2 ≤ 2)) (Fin.castLE (by decide : 2 ≤ 2))).det
          ∂haarOrthogonalMeasure 2 = 4) := by
  intro d
  obtain ⟨_, h1, h2⟩ := elemSymmSum_fin_two_witness
  refine ⟨?_, ?_⟩
  · rw [integral_det_submatrix_transpose_mul_diagonal_mul_haarOrthogonalMeasure
      (by decide : 1 ≤ 2) d, h1]
    norm_num
  · rw [integral_det_submatrix_transpose_mul_diagonal_mul_haarOrthogonalMeasure
      (by decide : 2 ≤ 2) d, h2]
    norm_num

/-- Non-vacuity `Fin 2` witness for Newton's inequality (`4 ≤ (5 / 2)^2`). -/
theorem newton_inequality_fin_two_witness :
    let d : Fin 2 → ℝ := ![1, 4]
    (elemSymmSum d 0 / (Nat.choose 2 0 : ℝ)) * (elemSymmSum d 2 / (Nat.choose 2 2 : ℝ)) = 4 ∧
      (elemSymmSum d 1 / (Nat.choose 2 1 : ℝ)) ^ 2 = (5 / 2 : ℝ) ^ 2 ∧
      (elemSymmSum d 0 / (Nat.choose 2 0 : ℝ)) * (elemSymmSum d 2 / (Nat.choose 2 2 : ℝ)) ≤
        (elemSymmSum d 1 / (Nat.choose 2 1 : ℝ)) ^ 2 := by
  intro d
  obtain ⟨h0, h1, h2⟩ := elemSymmSum_fin_two_witness
  refine ⟨?_, ?_, newton_inequality d le_rfl le_rfl⟩
  · rw [h0, h2]
    norm_num
  · rw [h1]
    norm_num

/-- Non-vacuity `Fin 2` witness for normalized ratio monotonicity (`8 / 5 ≤ 5 / 2`). -/
theorem elemSymmSumRatio_fin_two_witness :
    let d : Fin 2 → ℝ := ![1, 4]
    elemSymmSumRatio d 1 = 5 / 2 ∧
      elemSymmSumRatio d 2 = 8 / 5 ∧
      elemSymmSumRatio d 2 ≤ elemSymmSumRatio d 1 := by
  intro d
  have hd : ∀ i : Fin 2, 0 < d i := fun i ↦ by fin_cases i <;> norm_num [d]
  refine ⟨?_, ?_, elemSymmSum_ratio_le hd le_rfl le_rfl⟩
  · rw [elemSymmSumRatio_one (by decide) d, Fin.sum_univ_two]
    norm_num [d]
  · rw [elemSymmSumRatio_self (by decide) hd, Fin.sum_univ_two]
    norm_num [d]

end Witnesses

end ProbabilityTheory
