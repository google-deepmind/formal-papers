/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Matrix.HermitianInverse
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.Matrix.PosDef

import TauCeti.Analysis.Calculus.Deriv.Second
import TauCeti.Analysis.Calculus.DerivativeTest
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# Smallest Eigenvalue, PSD Frobenius–Trace Bounds, and Viscosity Derivatives

For finite real matrices, this module develops the variational smallest eigenvalue
`Matrix.minEigenvalue` (bridged to `IsHermitian.minEigenvalue` from
`PaperLib.Analysis.Matrix.HermitianInverse`), positive-semidefinite Frobenius–trace
inequalities, a backward-in-time viscosity inequality for `Matrix.minEigenvalue`,
Brendle–Choi–Daskalopoulos first- and second-order spatial viscosity formulas for the smallest
eigenvalue of a smooth family of symmetric matrices, and sharp `Fin 2` non-vacuity and
Schur-complement attainment witnesses.

## Main declarations

* `Matrix.minEigenvalue`, `Matrix.minEigenvalue_def`: variational infimum of the Rayleigh quotient
  `v ⬝ᵥ (A *ᵥ v)` over unit vectors `v ⬝ᵥ v = 1` in `Fin d → ℝ` (with spectral attainment on
  `[NeZero d]`).
* `Matrix.minEigenvalue_le_dotProduct`, `Matrix.minEigenvalue_mul_dotProduct_le`,
  `Matrix.exists_unit_dotProduct_eq_minEigenvalue`: Rayleigh lower bounds and compactness
  attainment on the unit sphere.
* `Matrix.minEigenvalue_eq_inf'_eigenvalues`, `Matrix.minEigenvalue_eq_isHermitian_minEigenvalue`,
  `Matrix.minEigenvalue_nonneg_iff_posSemidef`, `Matrix.minEigenvalue_pos_iff_posDef`: spectral
  identification, bridge to `IsHermitian.minEigenvalue`, and definiteness equivalences for real
  symmetric matrices.
* `Matrix.minEigenvalue_zero`, `Matrix.minEigenvalue_one`, `Matrix.minEigenvalue_add_smul_one`,
  `Matrix.minEigenvalue_smul_of_nonneg`, `Matrix.minEigenvalue_diagonal`,
  `Matrix.minEigenvalue_conj_orthogonal`, `Matrix.abs_minEigenvalue_sub_le`,
  `Matrix.continuous_minEigenvalue`: algebraic, orthogonal, entrywise Lipschitz, and continuity
  properties of `Matrix.minEigenvalue`.
* `Matrix.PosSemidef.sum_sq_le_trace_sq`, `Matrix.PosSemidef.abs_entry_le_trace`,
  `Matrix.PosSemidef.quadForm_le_trace_mul_norm_sq`, `Matrix.trace_sq_le_card_mul_sum_diag_sq`,
  `Matrix.trace_sq_le_card_mul_sum_sq`: Frobenius-versus-trace and Cauchy–Schwarz matrix bounds
  over arbitrary `[Fintype ι]`.
* `Matrix.deriv_ge_of_le_minEigenvalue_left`, `Matrix.deriv_ge_diag_of_le_minEigenvalue_left`:
  backward-in-time viscosity inequalities for `Matrix.minEigenvalue`.
* `Matrix.fderiv_apply_eq_of_le_minEigenvalue`, `Matrix.fderiv_eq_of_le_minEigenvalue`,
  `Matrix.fderiv_offDiag_apply_eq_zero_of_le_minEigenvalue`,
  `Matrix.fderiv_offDiag_eq_zero_of_le_minEigenvalue`,
  `Matrix.fderiv_fderiv_apply_le_of_le_minEigenvalue`,
  `Matrix.fderiv_fderiv_le_of_le_minEigenvalue`,
  `Matrix.fderiv_fderiv_le_of_le_minEigenvalue_ordered`,
  `Matrix.sum_fderiv_fderiv_le_of_le_minEigenvalue`, `Matrix.laplacian_le_of_le_minEigenvalue`:
  Brendle–Choi–Daskalopoulos first- and second-order spatial viscosity formulas.
* `Matrix.posDef_witness_fin_two`, `Matrix.not_posSemidef_witness_fin_two`,
  `Matrix.schurComplement_sharpness_witness_fin_two`: non-vacuity and exact Schur-complement
  attainment witnesses on `Fin 2`.

## References

* Coralia Cartis, Sadok Jerad, Karl Welzel, *On Global Rates for Regularization Methods based on
  Secant Derivative Approximations*, arXiv:2509.07580 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Topology
open scoped Matrix

namespace Matrix

/-! ### Smallest Eigenvalue of a Real Matrix -/

section MinEigenvalue

variable {d : ℕ}

/-- The smallest Rayleigh quotient (and, for symmetric matrices, smallest eigenvalue) of a real
`d × d` matrix. -/
noncomputable def minEigenvalue (A : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  sInf (Set.range fun v : {v : Fin d → ℝ // v ⬝ᵥ v = 1} ↦ v.val ⬝ᵥ (A *ᵥ v.val))

/-- Definitional unfolding of `Matrix.minEigenvalue`. -/
theorem minEigenvalue_def (A : Matrix (Fin d) (Fin d) ℝ) :
    minEigenvalue A =
      sInf (Set.range fun v : {v : Fin d → ℝ // v ⬝ᵥ v = 1} ↦ v.val ⬝ᵥ (A *ᵥ v.val)) := by
  rw [minEigenvalue]

private lemma unitDotProduct_nonempty [NeZero d] : Nonempty {v : Fin d → ℝ // v ⬝ᵥ v = 1} :=
  ⟨⟨Pi.single 0 1, by simp⟩⟩

private lemma abs_entry_le_one_of_dotProduct_eq_one {v : Fin d → ℝ} (hv : v ⬝ᵥ v = 1)
    (i : Fin d) : |v i| ≤ 1 := by
  have hsq : v i * v i ≤ 1 := by
    calc v i * v i
        ≤ ∑ j : Fin d, v j * v j :=
            Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (v j)) (Finset.mem_univ i)
      _ = v ⬝ᵥ v := rfl
      _ = 1 := hv
  exact abs_le_one_iff_mul_self_le_one.mpr hsq

private lemma abs_dotProduct_mulVec_le_of_unit (A : Matrix (Fin d) (Fin d) ℝ)
    {v : Fin d → ℝ} (hv : v ⬝ᵥ v = 1) :
    |v ⬝ᵥ (A *ᵥ v)| ≤ ∑ i, ∑ j, |A i j| := by
  have hform : v ⬝ᵥ (A *ᵥ v) = ∑ i, ∑ j, v i * A i j * v j := by
    simp only [dotProduct, mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hform]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [abs_mul, abs_mul]
  have hi := abs_entry_le_one_of_dotProduct_eq_one hv i
  have hj := abs_entry_le_one_of_dotProduct_eq_one hv j
  calc |v i| * |A i j| * |v j|
      ≤ 1 * |A i j| * 1 := by gcongr
    _ = |A i j| := by ring

private lemma bddBelow_rayleighRange (A : Matrix (Fin d) (Fin d) ℝ) :
    BddBelow (Set.range fun v : {v : Fin d → ℝ // v ⬝ᵥ v = 1} ↦ v.val ⬝ᵥ (A *ᵥ v.val)) := by
  refine ⟨-(∑ i, ∑ j, |A i j|), ?_⟩
  rintro _ ⟨v, rfl⟩
  exact (abs_le.mp (abs_dotProduct_mulVec_le_of_unit A v.property)).1

/-- For any unit vector `v` (`v ⬝ᵥ v = 1`), `minEigenvalue A ≤ v ⬝ᵥ (A *ᵥ v)`. -/
theorem minEigenvalue_le_dotProduct (A : Matrix (Fin d) (Fin d) ℝ)
    {v : Fin d → ℝ} (hv : v ⬝ᵥ v = 1) :
    minEigenvalue A ≤ v ⬝ᵥ (A *ᵥ v) :=
  csInf_le (bddBelow_rayleighRange A) ⟨⟨v, hv⟩, rfl⟩

/-- Quadratic-form lower bound: `minEigenvalue A * (v ⬝ᵥ v) ≤ v ⬝ᵥ (A *ᵥ v)` for every
`v : Fin d → ℝ`. -/
theorem minEigenvalue_mul_dotProduct_le (A : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ) :
    minEigenvalue A * (v ⬝ᵥ v) ≤ v ⬝ᵥ (A *ᵥ v) := by
  have hnonneg : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i)
  by_cases h0 : v ⬝ᵥ v = 0
  · have hv0 : v = 0 := by
      ext i
      have hi : v i * v i = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_self_nonneg (v j)).mp h0
          i (Finset.mem_univ i)
      exact mul_self_eq_zero.mp hi
    simp [hv0]
  · have hpos : 0 < v ⬝ᵥ v := lt_of_le_of_ne hnonneg (Ne.symm h0)
    set r : ℝ := Real.sqrt (v ⬝ᵥ v)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hpos
    have hr_sq : r * r = v ⬝ᵥ v := Real.mul_self_sqrt hnonneg
    set w : Fin d → ℝ := r⁻¹ • v
    have hw_unit : w ⬝ᵥ w = 1 := by
      simp only [w, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      rw [← hr_sq]
      field_simp
    have hle := minEigenvalue_le_dotProduct A hw_unit
    have hquad : w ⬝ᵥ (A *ᵥ w) = r⁻¹ * (r⁻¹ * (v ⬝ᵥ (A *ᵥ v))) := by
      simp only [w, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    rw [hquad] at hle
    have hmul := mul_le_mul_of_nonneg_right hle hnonneg
    calc minEigenvalue A * (v ⬝ᵥ v)
        ≤ r⁻¹ * (r⁻¹ * (v ⬝ᵥ (A *ᵥ v))) * (v ⬝ᵥ v) := hmul
      _ = v ⬝ᵥ (A *ᵥ v) := by
          rw [← hr_sq]
          field_simp

variable [NeZero d]

/-- Compactness of the unit sphere guarantees a unit vector attaining `minEigenvalue A`. -/
theorem exists_unit_dotProduct_eq_minEigenvalue (A : Matrix (Fin d) (Fin d) ℝ) :
    ∃ v : Fin d → ℝ, v ⬝ᵥ v = 1 ∧ v ⬝ᵥ (A *ᵥ v) = minEigenvalue A := by
  let S : Set (Fin d → ℝ) := {v | v ⬝ᵥ v = 1}
  have hdot_cont : Continuous fun v : Fin d → ℝ ↦ v ⬝ᵥ v := by
    change Continuous fun v : Fin d → ℝ ↦ ∑ i, v i * v i
    fun_prop
  have hS_closed : IsClosed S := isClosed_singleton.preimage hdot_cont
  have hS_bdd : Bornology.IsBounded S := by
    refine isBounded_iff_forall_norm_le.mpr ⟨1, fun v hv ↦ ?_⟩
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    rw [Real.norm_eq_abs]
    exact abs_entry_le_one_of_dotProduct_eq_one hv i
  have hS_compact : IsCompact S := Metric.isCompact_iff_isClosed_bounded.mpr ⟨hS_closed, hS_bdd⟩
  have hS_ne : S.Nonempty := ⟨Pi.single 0 1, by simp [S]⟩
  have hf_cont : Continuous fun v : Fin d → ℝ ↦ v ⬝ᵥ (A *ᵥ v) := by
    change Continuous fun v : Fin d → ℝ ↦ ∑ i, v i * ∑ j, A i j * v j
    fun_prop
  obtain ⟨v, hvS, hvMin⟩ := hS_compact.exists_isMinOn hS_ne hf_cont.continuousOn
  refine ⟨v, hvS, le_antisymm ?_ (minEigenvalue_le_dotProduct A hvS)⟩
  have : Nonempty {w : Fin d → ℝ // w ⬝ᵥ w = 1} := unitDotProduct_nonempty
  refine le_csInf (Set.range_nonempty _) ?_
  rintro _ ⟨w, rfl⟩
  exact hvMin w.property

/-- For a real symmetric (Hermitian) matrix `A`, `minEigenvalue A` equals the infimum of its
eigenvalues `hA.eigenvalues`. -/
theorem minEigenvalue_eq_inf'_eigenvalues {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian) :
    minEigenvalue A = Finset.inf' Finset.univ Finset.univ_nonempty hA.eigenvalues := by
  apply le_antisymm
  · refine Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ ?_
    let v : Fin d → ℝ := ⇑(hA.eigenvectorBasis i)
    have hv_unit : v ⬝ᵥ v = 1 := by
      have horth := real_inner_self_eq_norm_sq (hA.eigenvectorBasis i)
      rw [hA.eigenvectorBasis.orthonormal.1 i, one_pow,
        EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at horth
      exact horth
    have hv_eig : A *ᵥ v = hA.eigenvalues i • v := hA.mulVec_eigenvectorBasis i
    have hval : v ⬝ᵥ (A *ᵥ v) = hA.eigenvalues i := by
      rw [hv_eig, dotProduct_smul, smul_eq_mul, hv_unit, mul_one]
    exact hval ▸ minEigenvalue_le_dotProduct A hv_unit
  · have : Nonempty {v : Fin d → ℝ // v ⬝ᵥ v = 1} := unitDotProduct_nonempty
    refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨⟨v, hv⟩, rfl⟩
    let U : Matrix (Fin d) (Fin d) ℝ := hA.eigenvectorUnitary
    let lam : Fin d → ℝ := hA.eigenvalues
    have hU : U * Uᵀ = 1 := Matrix.mem_unitaryGroup_iff.mp hA.eigenvectorUnitary.property
    have hspec : A = U * Matrix.diagonal lam * Uᵀ := hA.spectral_theorem
    let w : Fin d → ℝ := Uᵀ *ᵥ v
    have hw_unit : w ⬝ᵥ w = 1 := by
      calc w ⬝ᵥ w
          = (Uᵀ *ᵥ v) ⬝ᵥ (Uᵀ *ᵥ v) := rfl
        _ = ((Uᵀ *ᵥ v) ᵥ* Uᵀ) ⬝ᵥ v := dotProduct_mulVec (Uᵀ *ᵥ v) Uᵀ v
        _ = (U *ᵥ (Uᵀ *ᵥ v)) ⬝ᵥ v := by rw [vecMul_transpose]
        _ = ((U * Uᵀ) *ᵥ v) ⬝ᵥ v := by rw [mulVec_mulVec]
        _ = v ⬝ᵥ v := by rw [hU, one_mulVec]
        _ = 1 := hv
    have hquad : v ⬝ᵥ (A *ᵥ v) = ∑ i, lam i * (w i * w i) := by
      calc v ⬝ᵥ (A *ᵥ v)
          = v ⬝ᵥ (U *ᵥ (Matrix.diagonal lam *ᵥ (Uᵀ *ᵥ v))) := by
              rw [hspec, ← mulVec_mulVec, ← mulVec_mulVec]
        _ = (v ᵥ* U) ⬝ᵥ (Matrix.diagonal lam *ᵥ w) := dotProduct_mulVec v U _
        _ = w ⬝ᵥ (Matrix.diagonal lam *ᵥ w) := by rw [← mulVec_transpose]
        _ = ∑ i, lam i * (w i * w i) := by
              simp only [dotProduct, mulVec_diagonal]
              exact Finset.sum_congr rfl fun i _ ↦ by ring
    change Finset.inf' Finset.univ Finset.univ_nonempty hA.eigenvalues ≤ v ⬝ᵥ (A *ᵥ v)
    rw [hquad]
    have hinf_le : ∑ i, Finset.inf' Finset.univ Finset.univ_nonempty lam * (w i * w i) ≤
        ∑ i, lam i * (w i * w i) :=
      Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_right (Finset.inf'_le lam (Finset.mem_univ i)) (mul_self_nonneg (w i))
    have hinf_eq : ∑ i, Finset.inf' Finset.univ Finset.univ_nonempty lam * (w i * w i) =
        Finset.inf' Finset.univ Finset.univ_nonempty lam := by
      rw [← Finset.mul_sum]
      change Finset.inf' Finset.univ Finset.univ_nonempty lam * (w ⬝ᵥ w) = _
      rw [hw_unit, mul_one]
    exact hinf_eq ▸ hinf_le

/-- For a real symmetric matrix in nonzero dimension, `minEigenvalue A` coincides with
`IsHermitian.minEigenvalue`. -/
theorem minEigenvalue_eq_isHermitian_minEigenvalue {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsHermitian) :
    minEigenvalue A = hA.minEigenvalue := by
  rw [minEigenvalue_eq_inf'_eigenvalues hA, hA.minEigenvalue_eq_sInf_range]
  have hleast : IsLeast (Set.range hA.eigenvalues)
      (Finset.univ.inf' Finset.univ_nonempty hA.eigenvalues) :=
    ⟨by
      obtain ⟨i, _, hi⟩ :=
        Finset.exists_mem_eq_inf' Finset.univ_nonempty hA.eigenvalues
      exact ⟨i, hi.symm⟩,
    fun _ ⟨i, hi⟩ ↦ hi ▸ Finset.inf'_le _ (Finset.mem_univ i)⟩
  exact hleast.csInf_eq.symm

/-- A real symmetric matrix is positive semidefinite iff `0 ≤ minEigenvalue A`. -/
theorem minEigenvalue_nonneg_iff_posSemidef {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsSymm) :
    0 ≤ minEigenvalue A ↔ A.PosSemidef := by
  have hH : A.IsHermitian := isHermitian_iff_isSymm.mpr hA
  rw [minEigenvalue_eq_inf'_eigenvalues hH, hH.posSemidef_iff_eigenvalues_nonneg,
    Finset.le_inf'_iff]
  simp [Pi.le_def]

/-- A real symmetric matrix is positive definite iff `0 < minEigenvalue A`. -/
theorem minEigenvalue_pos_iff_posDef {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsSymm) :
    0 < minEigenvalue A ↔ A.PosDef := by
  have hH : A.IsHermitian := isHermitian_iff_isSymm.mpr hA
  rw [minEigenvalue_eq_inf'_eigenvalues hH, hH.posDef_iff_eigenvalues_pos,
    Finset.lt_inf'_iff]
  simp

/-- Shifting a matrix by `c • 1` shifts `minEigenvalue` by `c`. -/
theorem minEigenvalue_add_smul_one (A : Matrix (Fin d) (Fin d) ℝ) (c : ℝ) :
    minEigenvalue (A + c • (1 : Matrix (Fin d) (Fin d) ℝ)) = minEigenvalue A + c := by
  have hshift : ∀ (M : Matrix (Fin d) (Fin d) ℝ) (s : ℝ),
      minEigenvalue M + s ≤ minEigenvalue (M + s • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
    intro M s
    have : Nonempty {v : Fin d → ℝ // v ⬝ᵥ v = 1} := unitDotProduct_nonempty
    refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨⟨v, hv⟩, rfl⟩
    change minEigenvalue M + s ≤ v ⬝ᵥ ((M + s • (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ v)
    have hquad : v ⬝ᵥ ((M + s • (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ v) =
        v ⬝ᵥ (M *ᵥ v) + s := by
      simp [add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, hv]
    rw [hquad]
    linarith [minEigenvalue_le_dotProduct M hv]
  refine le_antisymm ?_ (hshift A c)
  have hback := hshift (A + c • (1 : Matrix (Fin d) (Fin d) ℝ)) (-c)
  have hadd : (A + c • (1 : Matrix (Fin d) (Fin d) ℝ)) +
      (-c) • (1 : Matrix (Fin d) (Fin d) ℝ) = A := by
    ext i j
    simp
  rw [hadd] at hback
  linarith

/-- Scaling a matrix by a nonnegative scalar `c ≥ 0` scales `minEigenvalue` by `c`. -/
theorem minEigenvalue_smul_of_nonneg (A : Matrix (Fin d) (Fin d) ℝ) {c : ℝ} (hc : 0 ≤ c) :
    minEigenvalue (c • A) = c * minEigenvalue A := by
  have hscale : ∀ (M : Matrix (Fin d) (Fin d) ℝ) {s : ℝ}, 0 ≤ s →
      s * minEigenvalue M ≤ minEigenvalue (s • M) := by
    intro M s hs
    have : Nonempty {v : Fin d → ℝ // v ⬝ᵥ v = 1} := unitDotProduct_nonempty
    refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨⟨v, hv⟩, rfl⟩
    change s * minEigenvalue M ≤ v ⬝ᵥ ((s • M) *ᵥ v)
    have hquad : v ⬝ᵥ ((s • M) *ᵥ v) = s * (v ⬝ᵥ (M *ᵥ v)) := by
      simp [smul_mulVec, dotProduct_smul, smul_eq_mul]
    rw [hquad]
    exact mul_le_mul_of_nonneg_left (minEigenvalue_le_dotProduct M hv) hs
  rcases hc.eq_or_lt with rfl | hpos
  · simp only [zero_smul, zero_mul]
    obtain ⟨v, hv, hveq⟩ := exists_unit_dotProduct_eq_minEigenvalue (0 : Matrix (Fin d) (Fin d) ℝ)
    simpa using hveq.symm
  · refine le_antisymm ?_ (hscale A hc)
    have hback := hscale (c • A) (inv_nonneg.mpr hc)
    rw [smul_smul, inv_mul_cancel₀ hpos.ne', one_smul] at hback
    have hmul := mul_le_mul_of_nonneg_left hback hc
    rwa [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul] at hmul

/-- The smallest eigenvalue of `0` is `0`. -/
@[simp, grind =]
theorem minEigenvalue_zero : minEigenvalue (0 : Matrix (Fin d) (Fin d) ℝ) = 0 := by
  simpa using minEigenvalue_smul_of_nonneg (0 : Matrix (Fin d) (Fin d) ℝ) le_rfl

/-- The smallest eigenvalue of `1` is `1`. -/
@[simp, grind =]
theorem minEigenvalue_one : minEigenvalue (1 : Matrix (Fin d) (Fin d) ℝ) = 1 := by
  have h := minEigenvalue_add_smul_one (0 : Matrix (Fin d) (Fin d) ℝ) 1
  simpa using h

/-- The smallest eigenvalue of a real diagonal matrix is the infimum of its diagonal entries. -/
@[simp, grind =]
theorem minEigenvalue_diagonal (lam : Fin d → ℝ) :
    minEigenvalue (Matrix.diagonal lam) =
      Finset.inf' Finset.univ Finset.univ_nonempty lam := by
  apply le_antisymm
  · refine Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ ?_
    have hv : (Pi.single i (1 : ℝ) : Fin d → ℝ) ⬝ᵥ Pi.single i 1 = 1 := by simp
    have hle := minEigenvalue_le_dotProduct (Matrix.diagonal lam) hv
    simpa using hle
  · have : Nonempty {v : Fin d → ℝ // v ⬝ᵥ v = 1} := unitDotProduct_nonempty
    refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨⟨v, hv⟩, rfl⟩
    change Finset.inf' Finset.univ Finset.univ_nonempty lam ≤ v ⬝ᵥ (Matrix.diagonal lam *ᵥ v)
    have hquad : v ⬝ᵥ (Matrix.diagonal lam *ᵥ v) = ∑ i, lam i * (v i * v i) := by
      simp only [dotProduct, mulVec_diagonal]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hquad]
    have hinf_le : ∑ i, Finset.inf' Finset.univ Finset.univ_nonempty lam * (v i * v i) ≤
        ∑ i, lam i * (v i * v i) :=
      Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_right (Finset.inf'_le lam (Finset.mem_univ i)) (mul_self_nonneg (v i))
    have hinf_eq : ∑ i, Finset.inf' Finset.univ Finset.univ_nonempty lam * (v i * v i) =
        Finset.inf' Finset.univ Finset.univ_nonempty lam := by
      rw [← Finset.mul_sum]
      change Finset.inf' Finset.univ Finset.univ_nonempty lam * (v ⬝ᵥ v) = _
      rw [hv, mul_one]
    exact hinf_eq ▸ hinf_le

/-- Orthogonal conjugation invariance: if `Qᵀ * Q = 1`, then
`minEigenvalue (Qᵀ * A * Q) = minEigenvalue A`. -/
theorem minEigenvalue_conj_orthogonal (A Q : Matrix (Fin d) (Fin d) ℝ) (hQ : Qᵀ * Q = 1) :
    minEigenvalue (Qᵀ * A * Q) = minEigenvalue A := by
  have hle : ∀ (M U : Matrix (Fin d) (Fin d) ℝ), Uᵀ * U = 1 →
      minEigenvalue M ≤ minEigenvalue (Uᵀ * M * U) := by
    intro M U hU
    have : Nonempty {v : Fin d → ℝ // v ⬝ᵥ v = 1} := unitDotProduct_nonempty
    refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨⟨v, hv⟩, rfl⟩
    let w : Fin d → ℝ := U *ᵥ v
    have hw : w ⬝ᵥ w = 1 := by
      calc w ⬝ᵥ w
          = (U *ᵥ v) ⬝ᵥ (U *ᵥ v) := rfl
        _ = ((U *ᵥ v) ᵥ* U) ⬝ᵥ v := dotProduct_mulVec (U *ᵥ v) U v
        _ = (Uᵀ *ᵥ (U *ᵥ v)) ⬝ᵥ v := by rw [← mulVec_transpose]
        _ = ((Uᵀ * U) *ᵥ v) ⬝ᵥ v := by rw [mulVec_mulVec]
        _ = v ⬝ᵥ v := by rw [hU, one_mulVec]
        _ = 1 := hv
    have hquad : v ⬝ᵥ ((Uᵀ * M * U) *ᵥ v) = w ⬝ᵥ (M *ᵥ w) := by
      calc v ⬝ᵥ ((Uᵀ * M * U) *ᵥ v)
          = v ⬝ᵥ (Uᵀ *ᵥ (M *ᵥ (U *ᵥ v))) := by rw [← mulVec_mulVec, ← mulVec_mulVec]
        _ = (v ᵥ* Uᵀ) ⬝ᵥ (M *ᵥ w) := dotProduct_mulVec v Uᵀ _
        _ = w ⬝ᵥ (M *ᵥ w) := by
              rw [show v ᵥ* Uᵀ = w by
                simpa [w, transpose_transpose] using (mulVec_transpose Uᵀ v).symm]
    change minEigenvalue M ≤ v ⬝ᵥ ((Uᵀ * M * U) *ᵥ v)
    rw [hquad]
    exact minEigenvalue_le_dotProduct M hw
  refine le_antisymm ?_ (hle A Q hQ)
  have hQ' : Q * Qᵀ = 1 := mul_eq_one_comm.mp hQ
  have hback := hle (Qᵀ * A * Q) Qᵀ (by simpa using hQ')
  have hsimp : (Qᵀ)ᵀ * (Qᵀ * A * Q) * Qᵀ = A := by
    calc (Qᵀ)ᵀ * (Qᵀ * A * Q) * Qᵀ
        = (Q * Qᵀ) * A * (Q * Qᵀ) := by
            rw [transpose_transpose]
            simp only [Matrix.mul_assoc]
      _ = A := by rw [hQ', Matrix.one_mul, Matrix.mul_one]
  rwa [hsimp] at hback

/-- Entrywise Lipschitz bound for `Matrix.minEigenvalue`:
`|minEigenvalue A - minEigenvalue B| ≤ ∑ i, ∑ j, |A i j - B i j|`. -/
theorem abs_minEigenvalue_sub_le (A B : Matrix (Fin d) (Fin d) ℝ) :
    |minEigenvalue A - minEigenvalue B| ≤ ∑ i, ∑ j, |A i j - B i j| := by
  have hhalf : ∀ M N : Matrix (Fin d) (Fin d) ℝ,
      minEigenvalue M - minEigenvalue N ≤ ∑ i, ∑ j, |M i j - N i j| := by
    intro M N
    obtain ⟨v, hv, hveq⟩ := exists_unit_dotProduct_eq_minEigenvalue N
    have hminM : minEigenvalue M ≤ v ⬝ᵥ (M *ᵥ v) := minEigenvalue_le_dotProduct M hv
    have hdiff : v ⬝ᵥ (M *ᵥ v) - v ⬝ᵥ (N *ᵥ v) = v ⬝ᵥ ((M - N) *ᵥ v) := by
      simp [sub_mulVec, dotProduct_sub]
    have habs : v ⬝ᵥ ((M - N) *ᵥ v) ≤ ∑ i, ∑ j, |M i j - N i j| := by
      simpa using (abs_le.mp (abs_dotProduct_mulVec_le_of_unit (M - N) hv)).2
    linarith
  refine abs_le.mpr ⟨?_, hhalf A B⟩
  have hBA := hhalf B A
  have hsymm : ∑ i, ∑ j, |B i j - A i j| = ∑ i, ∑ j, |A i j - B i j| :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ abs_sub_comm (B i j) (A i j)
  linarith

/-- Continuity of `Matrix.minEigenvalue` as a function on `Matrix (Fin d) (Fin d) ℝ`. -/
@[fun_prop]
theorem continuous_minEigenvalue : Continuous (minEigenvalue (d := d)) := by
  rw [continuous_iff_continuousAt]
  intro A
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have hsum_cont : Continuous fun B : Matrix (Fin d) (Fin d) ℝ ↦
      ∑ i, ∑ j, |B i j - A i j| := by
    fun_prop
  have hnhds : ∀ᶠ B in 𝓝 A, ∑ i, ∑ j, |B i j - A i j| < ε := by
    have h0 : (∑ i : Fin d, ∑ j : Fin d, |A i j - A i j|) < ε := by simpa using hε
    exact hsum_cont.continuousAt.eventually_lt continuousAt_const h0
  filter_upwards [hnhds] with B hB
  rw [Real.dist_eq]
  exact (abs_minEigenvalue_sub_le B A).trans_lt hB

end MinEigenvalue

/-! ### PSD Frobenius-vs-Trace and Cauchy–Schwarz Matrix Inequalities -/

section FrobeniusTraceInequalities

/-- For any positive-semidefinite real matrix `A`, the squared Frobenius norm is bounded by the
squared trace: `∑ i, ∑ j, (A i j) ^ 2 ≤ (A.trace) ^ 2`. -/
theorem PosSemidef.sum_sq_le_trace_sq {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ}
    (hA : A.PosSemidef) : ∑ i, ∑ j, (A i j) ^ 2 ≤ (A.trace) ^ 2 := by
  classical
  have hsym : Aᵀ = A := hA.isHermitian.eq
  have hsq : ∑ i, ∑ j, (A i j) ^ 2 = (A * A).trace := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hij : A j i = A i j := (congrFun (congrFun hsym j) i).symm
    rw [hij, sq]
  let U : Matrix ι ι ℝ := hA.isHermitian.eigenvectorUnitary
  let lam : ι → ℝ := hA.isHermitian.eigenvalues
  have hU : Uᵀ * U = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp hA.isHermitian.eigenvectorUnitary.property
  have hspec : A = U * Matrix.diagonal lam * Uᵀ := hA.isHermitian.spectral_theorem
  have hAA : (A * A).trace = ∑ i, (lam i) ^ 2 := by
    calc (A * A).trace
        = (U * (Matrix.diagonal lam * (Uᵀ * U) * Matrix.diagonal lam) * Uᵀ).trace := by
            rw [hspec]; simp only [Matrix.mul_assoc]
      _ = (U * (Matrix.diagonal lam * Matrix.diagonal lam) * Uᵀ).trace := by
            rw [hU, Matrix.mul_one]
      _ = (Uᵀ * U * (Matrix.diagonal lam * Matrix.diagonal lam)).trace := by
            rw [Matrix.trace_mul_cycle, Matrix.mul_assoc]
      _ = ∑ i, (lam i) ^ 2 := by
            rw [hU, Matrix.one_mul, Matrix.diagonal_mul_diagonal]
            simp [Matrix.trace, sq]
  have htr : A.trace = ∑ i, lam i := by
    simpa [lam] using hA.isHermitian.trace_eq_sum_eigenvalues
  rw [hsq, hAA, htr, sq, Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [sq]
  exact Finset.single_le_sum
    (fun j _ ↦ mul_nonneg (show 0 ≤ lam i from hA.eigenvalues_nonneg i)
      (show 0 ≤ lam j from hA.eigenvalues_nonneg j))
    (Finset.mem_univ i)

/-- Every entry of a positive-semidefinite real matrix is bounded in absolute value by its
trace: `|A i j| ≤ A.trace`. -/
theorem PosSemidef.abs_entry_le_trace {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ}
    (hA : A.PosSemidef) (i j : ι) : |A i j| ≤ A.trace := by
  have hsq : (A i j) ^ 2 ≤ (A.trace) ^ 2 := by
    calc (A i j) ^ 2
        ≤ ∑ j', (A i j') ^ 2 :=
            Finset.single_le_sum (fun j' _ ↦ sq_nonneg (A i j')) (Finset.mem_univ j)
      _ ≤ ∑ i', ∑ j', (A i' j') ^ 2 :=
            Finset.single_le_sum (fun i' _ ↦ Finset.sum_nonneg fun j' _ ↦ sq_nonneg (A i' j'))
              (Finset.mem_univ i)
      _ ≤ (A.trace) ^ 2 := hA.sum_sq_le_trace_sq
  exact abs_le.mpr (abs_le_of_sq_le_sq' hsq hA.trace_nonneg)

/-- For a positive-semidefinite real matrix `A`, `v ⬝ᵥ (A *ᵥ v) ≤ A.trace * (v ⬝ᵥ v)`. -/
theorem PosSemidef.quadForm_le_trace_mul_norm_sq {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ}
    (hA : A.PosSemidef) (v : ι → ℝ) :
    v ⬝ᵥ (A *ᵥ v) ≤ A.trace * (v ⬝ᵥ v) := by
  have hv_nonneg : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i)
  have hprod_nonneg : 0 ≤ A.trace * (v ⬝ᵥ v) := mul_nonneg hA.trace_nonneg hv_nonneg
  have hcs : (v ⬝ᵥ (A *ᵥ v)) ^ 2 ≤ (A.trace * (v ⬝ᵥ v)) ^ 2 := by
    have h0 : v ⬝ᵥ (A *ᵥ v) = ∑ i, ∑ j, A i j * (v i * v j) := by
      simp only [dotProduct, mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have h1 : v ⬝ᵥ (A *ᵥ v) = ∑ p : ι × ι, A p.1 p.2 * (v p.1 * v p.2) := by
      rw [h0, ← Fintype.sum_prod_type']
    have h2 : (∑ p : ι × ι, (A p.1 p.2) ^ 2) = ∑ i, ∑ j, (A i j) ^ 2 :=
      Fintype.sum_prod_type' (fun i j : ι ↦ (A i j) ^ 2)
    have h3 : (∑ p : ι × ι, (v p.1 * v p.2) ^ 2) = (v ⬝ᵥ v) ^ 2 := by
      rw [Fintype.sum_prod_type' (fun i j : ι ↦ (v i * v j) ^ 2), sq, dotProduct,
        Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    calc (v ⬝ᵥ (A *ᵥ v)) ^ 2
        = (∑ p : ι × ι, A p.1 p.2 * (v p.1 * v p.2)) ^ 2 := by rw [h1]
      _ ≤ (∑ p : ι × ι, (A p.1 p.2) ^ 2) * (∑ p : ι × ι, (v p.1 * v p.2) ^ 2) :=
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun p : ι × ι ↦ A p.1 p.2)
            (fun p : ι × ι ↦ v p.1 * v p.2)
      _ = (∑ i, ∑ j, (A i j) ^ 2) * (v ⬝ᵥ v) ^ 2 := by rw [h2, h3]
      _ ≤ (A.trace) ^ 2 * (v ⬝ᵥ v) ^ 2 :=
          mul_le_mul_of_nonneg_right hA.sum_sq_le_trace_sq (sq_nonneg _)
      _ = (A.trace * (v ⬝ᵥ v)) ^ 2 := by ring
  exact (abs_le_of_sq_le_sq' hcs hprod_nonneg).2

/-- Cauchy–Schwarz bound between the squared trace and the sum of squared diagonal entries:
`(A.trace) ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ i, (A i i) ^ 2`. -/
theorem trace_sq_le_card_mul_sum_diag_sq {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) :
    (A.trace) ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ i, (A i i) ^ 2 := by
  simpa [Matrix.trace, Matrix.diag] using
    Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι)
      (fun _ : ι ↦ (1 : ℝ)) (fun i ↦ A i i)

/-- Cauchy–Schwarz bound between the squared trace and the squared Frobenius norm:
`(A.trace) ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ i, ∑ j, (A i j) ^ 2`. -/
theorem trace_sq_le_card_mul_sum_sq {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) :
    (A.trace) ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ i, ∑ j, (A i j) ^ 2 := by
  refine (trace_sq_le_card_mul_sum_diag_sq A).trans ?_
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (Nat.cast_nonneg _)
  exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (A i j)) (Finset.mem_univ i)

end FrobeniusTraceInequalities

/-! ### Backward-in-Time Viscosity Inequality for `minEigenvalue` -/

section TimeViscosity

/-- **Backward-in-time viscosity inequality for `minEigenvalue`**:
if `φ ≤ minEigenvalue ∘ A` on a left neighborhood `𝓝[≤] t₀` with equality at `t₀`, and `v` is a
unit vector attaining `minEigenvalue (A t₀)`, then
`∑ i, ∑ j, deriv (fun t ↦ A t i j) t₀ * v i * v j ≤ deriv φ t₀`. -/
theorem deriv_ge_of_le_minEigenvalue_left {d : ℕ}
    {A : ℝ → Matrix (Fin d) (Fin d) ℝ} {φ : ℝ → ℝ} {t₀ : ℝ}
    (hA : ∀ i j, DifferentiableAt ℝ (fun t ↦ A t i j) t₀)
    (hφ : DifferentiableAt ℝ φ t₀)
    (hle : ∀ᶠ t in 𝓝[≤] t₀, φ t ≤ minEigenvalue (A t))
    (heq : φ t₀ = minEigenvalue (A t₀))
    {v : Fin d → ℝ} (hv : v ⬝ᵥ v = 1) (hvA : v ⬝ᵥ (A t₀ *ᵥ v) = minEigenvalue (A t₀)) :
    ∑ i, ∑ j, deriv (fun t ↦ A t i j) t₀ * v i * v j ≤ deriv φ t₀ := by
  let q : ℝ → ℝ := fun t ↦ v ⬝ᵥ (A t *ᵥ v)
  have hq_eq : q = fun t ↦ ∑ i, ∑ j, A t i j * v i * v j := by
    ext t
    simp only [q, dotProduct, mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hq_diff : DifferentiableAt ℝ q t₀ := by
    rw [hq_eq]
    exact DifferentiableAt.fun_sum fun i _ ↦ DifferentiableAt.fun_sum fun j _ ↦
      ((hA i j).mul_const (v i)).mul_const (v j)
  have hq_deriv : deriv q t₀ = ∑ i, ∑ j, deriv (fun t ↦ A t i j) t₀ * v i * v j := by
    rw [hq_eq, deriv_fun_sum]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [deriv_fun_sum]
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [deriv_mul_const ((hA i j).mul_const (v i)), deriv_mul_const (hA i j)]
      · intro j _; exact ((hA i j).mul_const (v i)).mul_const (v j)
    · intro i _; exact DifferentiableAt.fun_sum fun j _ ↦
        ((hA i j).mul_const (v i)).mul_const (v j)
  have hmin : IsLocalMinOn (fun t ↦ q t - φ t) (Set.Iic t₀) t₀ := by
    refine hle.mono fun t ht ↦ ?_
    have h0 : (fun s ↦ q s - φ s) t₀ = 0 := by simp [q, hvA, heq]
    rw [h0, sub_nonneg]
    exact ht.trans (minEigenvalue_le_dotProduct (A t) hv)
  have hderiv : deriv (fun t ↦ q t - φ t) t₀ ≤ 0 :=
    hmin.hasDerivWithinAt_Iic_nonpos (hq_diff.sub hφ).hasDerivAt.hasDerivWithinAt
  rw [deriv_fun_sub hq_diff hφ, hq_deriv, sub_nonpos] at hderiv
  exact hderiv

/-- Diagonal specialization of `deriv_ge_of_le_minEigenvalue_left`: when `A t₀` is diagonal with
diagonal entries `lam` and `lam i₀ = minEigenvalue (A t₀)`,
`deriv (fun t ↦ A t i₀ i₀) t₀ ≤ deriv φ t₀`. -/
theorem deriv_ge_diag_of_le_minEigenvalue_left {d : ℕ}
    {A : ℝ → Matrix (Fin d) (Fin d) ℝ} {φ : ℝ → ℝ} {t₀ : ℝ}
    (hA : ∀ i j, DifferentiableAt ℝ (fun t ↦ A t i j) t₀)
    (hφ : DifferentiableAt ℝ φ t₀)
    (hle : ∀ᶠ t in 𝓝[≤] t₀, φ t ≤ minEigenvalue (A t))
    (heq : φ t₀ = minEigenvalue (A t₀))
    {lam : Fin d → ℝ} (hdiag : A t₀ = Matrix.diagonal lam)
    {i₀ : Fin d} (hi₀ : lam i₀ = minEigenvalue (A t₀)) :
    deriv (fun t ↦ A t i₀ i₀) t₀ ≤ deriv φ t₀ := by
  let v : Fin d → ℝ := Pi.single i₀ (1 : ℝ)
  have hv : v ⬝ᵥ v = 1 := by simp [v]
  have hvA : v ⬝ᵥ (A t₀ *ᵥ v) = minEigenvalue (A t₀) := by
    rw [← hi₀, hdiag]
    simp [v]
  have h := deriv_ge_of_le_minEigenvalue_left hA hφ hle heq hv hvA
  have hsum : ∑ i, ∑ j, deriv (fun t ↦ A t i j) t₀ * v i * v j =
      deriv (fun t ↦ A t i₀ i₀) t₀ := by
    simp only [v, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rwa [hsum] at h

end TimeViscosity

/-! ### Spatial Viscosity Derivatives of `minEigenvalue` -/

section SpatialViscosity

private lemma slice_contDiffAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {x₀ : E} (hf : ContDiffAt ℝ 2 f x₀) (u : E) :
    ContDiffAt ℝ 2 (fun t : ℝ ↦ f (x₀ + t • u)) 0 := by
  have hγ : ContDiffAt ℝ 2 (fun t : ℝ ↦ x₀ + t • u) 0 :=
    contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)
  have hf' : ContDiffAt ℝ 2 f ((fun t : ℝ ↦ x₀ + t • u) 0) := by simpa using hf
  exact hf'.comp 0 hγ

private lemma slice_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {x₀ : E} (hf : ContDiffAt ℝ 2 f x₀) (u : E) :
    deriv (fun t : ℝ ↦ f (x₀ + t • u)) 0 = fderiv ℝ f x₀ u := by
  have hf1 : HasFDerivAt f (fderiv ℝ f x₀) ((fun t : ℝ ↦ x₀ + t • u) 0) := by
    simpa using (hf.differentiableAt (by norm_num)).hasFDerivAt
  have hγ1 : HasDerivAt (fun t : ℝ ↦ x₀ + t • u) u 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add x₀
  exact (hf1.comp_hasDerivAt 0 hγ1).deriv

private lemma slice_deriv_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {x₀ : E} (hf : ContDiffAt ℝ 2 f x₀) (u : E) :
    deriv (deriv fun t : ℝ ↦ f (x₀ + t • u)) 0 = fderiv ℝ (fderiv ℝ f) x₀ u u := by
  have hγ : ContDiffAt ℝ 2 (fun t : ℝ ↦ x₀ + t • u) 0 :=
    contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)
  have hcomp := TauCeti.iteratedDeriv_two_comp (f := f) (γ := fun t : ℝ ↦ x₀ + t • u) (t := 0)
    (by simpa using hf) hγ
  have h1 : deriv (fun t : ℝ ↦ x₀ + t • u) 0 = u := by
    rw [TauCeti.deriv_const_add_smul]
  have h2 : iteratedDeriv 2 (fun t : ℝ ↦ x₀ + t • u) 0 = 0 := by
    rw [TauCeti.iteratedDeriv_two_const_add_smul]
    rfl
  simp only [zero_smul, add_zero, h1, h2, map_zero, iteratedDeriv_succ] at hcomp
  exact hcomp

private lemma fderiv_fderiv_one_one_eq_deriv_deriv (f : ℝ → ℝ) (t : ℝ) :
    fderiv ℝ (fderiv ℝ f) t 1 1 = deriv (deriv f) t := by
  have h := TauCeti.fderiv_fderiv_apply_eq_smul_iteratedDeriv f t (1 : ℝ) (1 : ℝ)
  simpa [iteratedDeriv_succ, iteratedDeriv_zero] using h

private lemma deriv_deriv_add_at_zero {f g : ℝ → ℝ}
    (hf : ContDiffAt ℝ 2 f 0) (hg : ContDiffAt ℝ 2 g 0) :
    deriv (deriv (f + g)) 0 = deriv (deriv f) 0 + deriv (deriv g) 0 := by
  have hev : fderiv ℝ (f + g) =ᶠ[𝓝 (0 : ℝ)] fderiv ℝ f + fderiv ℝ g := by
    filter_upwards [(hf.of_le (m := 1) (by norm_num)).eventually (by norm_num),
      (hg.of_le (m := 1) (by norm_num)).eventually (by norm_num)] with t hft hgt
    exact fderiv_add (hft.differentiableAt one_ne_zero) (hgt.differentiableAt one_ne_zero)
  have h := congrArg (fun L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ ↦ L 1 1)
    (((hf.hasFDerivAt_fderiv le_rfl).add (hg.hasFDerivAt_fderiv le_rfl)).congr_of_eventuallyEq
      hev).fderiv
  simp only [add_apply, fderiv_fderiv_one_one_eq_deriv_deriv] at h
  exact h

private lemma deriv_deriv_mul_at_zero {f g : ℝ → ℝ}
    (hf : ContDiffAt ℝ 2 f 0) (hg : ContDiffAt ℝ 2 g 0) :
    deriv (deriv (f * g)) 0 =
      f 0 * deriv (deriv g) 0 + g 0 * deriv (deriv f) 0 + 2 * (deriv f 0 * deriv g 0) := by
  have h := TauCeti.fderiv_fderiv_mul_apply hf hg (1 : ℝ) (1 : ℝ)
  rw [fderiv_fderiv_one_one_eq_deriv_deriv, fderiv_fderiv_one_one_eq_deriv_deriv,
    fderiv_fderiv_one_one_eq_deriv_deriv] at h
  simp only [fderiv_apply_one_eq_deriv] at h
  linarith

private lemma rayleigh_slice_variational {d : ℕ}
    {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {x₀ : EuclideanSpace ℝ (Fin d)}
    (hA : ∀ i j, ContDiffAt ℝ 2 (fun x ↦ A x i j) x₀)
    (hSymm : ∀ᶠ x in 𝓝 x₀, (A x).IsSymm)
    {lam : Fin d → ℝ} (hdiag : A x₀ = Matrix.diagonal lam)
    (hφ : ContDiffAt ℝ 2 φ x₀)
    (hle : ∀ᶠ x in 𝓝 x₀, φ x ≤ minEigenvalue (A x))
    (heq : φ x₀ = minEigenvalue (A x₀))
    {i : Fin d} (hi : lam i = minEigenvalue (A x₀))
    (u : EuclideanSpace ℝ (Fin d)) {w : Fin d → ℝ} (hw : w i = 0) :
    fderiv ℝ φ x₀ u = fderiv ℝ (fun x ↦ A x i i) x₀ u ∧
      fderiv ℝ (fderiv ℝ φ) x₀ u u ≤
        fderiv ℝ (fderiv ℝ (fun x ↦ A x i i)) x₀ u u +
          2 * ∑ m, (2 * w m * fderiv ℝ (fun x ↦ A x m i) x₀ u +
            (lam m - lam i) * w m ^ 2) := by
  let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ x₀ + t • u
  have hγ_tendsto : Tendsto γ (𝓝 (0 : ℝ)) (𝓝 x₀) := by
    have hcont : ContinuousAt γ 0 := by fun_prop
    simpa [γ] using hcont.tendsto
  let a : ℝ → ℝ := fun t ↦ A (γ t) i i - φ (γ t)
  let b : ℝ → ℝ := fun t ↦ ∑ m, w m * A (γ t) m i
  let c : ℝ → ℝ := fun t ↦ w ⬝ᵥ (A (γ t) *ᵥ w) - φ (γ t) * (w ⬝ᵥ w)
  let G : ℝ → ℝ := fun t ↦ a t + 2 * t * b t + t ^ 2 * c t
  have ha_cd : ContDiffAt ℝ 2 a 0 :=
    (slice_contDiffAt (hA i i) u).sub (slice_contDiffAt hφ u)
  have hb_cd : ContDiffAt ℝ 2 b 0 :=
    ContDiffAt.sum fun m _ ↦ contDiffAt_const.mul (slice_contDiffAt (hA m i) u)
  have hc_eq : c = fun t ↦ (∑ m, ∑ n, w m * A (γ t) m n * w n) - φ (γ t) * (w ⬝ᵥ w) := by
    ext t
    simp only [c, dotProduct, mulVec, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ by ring
  have hc_cd : ContDiffAt ℝ 2 c 0 := by
    rw [hc_eq]
    exact (ContDiffAt.sum fun m _ ↦ ContDiffAt.sum fun n _ ↦
      (contDiffAt_const.mul (slice_contDiffAt (hA m n) u)).mul contDiffAt_const).sub
      ((slice_contDiffAt hφ u).mul contDiffAt_const)
  have h1_cd : ContDiffAt ℝ 2 (fun t : ℝ ↦ 2 * t) 0 := contDiffAt_const.mul contDiffAt_id
  have h2_cd : ContDiffAt ℝ 2 (fun t : ℝ ↦ t ^ 2) 0 := contDiffAt_id.pow 2
  have hG_cd : ContDiffAt ℝ 2 G 0 :=
    (ha_cd.add (h1_cd.mul hb_cd)).add (h2_cd.mul hc_cd)
  let v : ℝ → Fin d → ℝ := fun t ↦ Pi.single i (1 : ℝ) + t • w
  have hv_nonneg : ∀ t, 0 ≤ v t ⬝ᵥ v t := fun t ↦
    Finset.sum_nonneg fun m _ ↦ mul_self_nonneg (v t m)
  have hv_norm : ∀ t, v t ⬝ᵥ v t = 1 + t ^ 2 * (w ⬝ᵥ w) := fun t ↦ by
    simp only [v, dotProduct_add, add_dotProduct, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    have h1 : (Pi.single i (1 : ℝ) : Fin d → ℝ) ⬝ᵥ Pi.single i 1 = 1 := by simp
    have h2 : (Pi.single i (1 : ℝ) : Fin d → ℝ) ⬝ᵥ w = 0 := by simp [hw]
    have h3 : w ⬝ᵥ (Pi.single i (1 : ℝ) : Fin d → ℝ) = 0 := by simp [hw]
    rw [h1, h2, h3]
    ring
  have hv_quad : ∀ {t : ℝ}, (A (γ t)).IsSymm →
      v t ⬝ᵥ (A (γ t) *ᵥ v t) =
        A (γ t) i i + 2 * t * b t + t ^ 2 * (w ⬝ᵥ (A (γ t) *ᵥ w)) := fun {t} htSymm ↦ by
    simp only [v, mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct,
      smul_dotProduct, dotProduct_smul, smul_eq_mul]
    have h1 : (Pi.single i (1 : ℝ) : Fin d → ℝ) ⬝ᵥ (A (γ t) *ᵥ Pi.single i 1) =
        A (γ t) i i := by simp
    have h2 : (Pi.single i (1 : ℝ) : Fin d → ℝ) ⬝ᵥ (A (γ t) *ᵥ w) = b t := by
      simp only [b, dotProduct, mulVec, Pi.single_apply, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [htSymm.apply i m, mul_comm]
    have h3 : w ⬝ᵥ (A (γ t) *ᵥ Pi.single i 1) = b t := by
      simp [b, dotProduct]
    rw [h1, h2, h3]
    ring
  have hG_nonneg : ∀ᶠ t in 𝓝 (0 : ℝ), 0 ≤ G t := by
    have : NeZero d := ⟨Nat.ne_zero_of_lt i.isLt⟩
    filter_upwards [hγ_tendsto.eventually hle, hγ_tendsto.eventually hSymm] with
      t hle_t hsymm_t
    have hray : φ (γ t) * (v t ⬝ᵥ v t) ≤ v t ⬝ᵥ (A (γ t) *ᵥ v t) :=
      (mul_le_mul_of_nonneg_right hle_t (hv_nonneg t)).trans
        (minEigenvalue_mul_dotProduct_le (A (γ t)) (v t))
    have hG_eq : G t = v t ⬝ᵥ (A (γ t) *ᵥ v t) - φ (γ t) * (v t ⬝ᵥ v t) := by
      rw [hv_quad hsymm_t, hv_norm t]
      simp only [G, a, c]
      ring
    linarith
  have hG_zero : G 0 = 0 := by
    have hA0 : A (γ 0) i i = lam i := by simp [γ, hdiag]
    have hφ0 : φ (γ 0) = lam i := by simp [γ, heq, hi]
    simp [G, a, hA0, hφ0]
  have hG_min : IsLocalMin G 0 := hG_nonneg.mono fun t ht ↦ by simp [hG_zero, ht]
  have ha_diff : DifferentiableAt ℝ a 0 := ha_cd.differentiableAt (by norm_num)
  have hb_diff : DifferentiableAt ℝ b 0 := hb_cd.differentiableAt (by norm_num)
  have hc_diff : DifferentiableAt ℝ c 0 := hc_cd.differentiableAt (by norm_num)
  have h1_diff : DifferentiableAt ℝ (fun t : ℝ ↦ 2 * t) 0 := h1_cd.differentiableAt (by norm_num)
  have h2_diff : DifferentiableAt ℝ (fun t : ℝ ↦ t ^ 2) 0 := h2_cd.differentiableAt (by norm_num)
  have hb_zero : b 0 = 0 := by
    have hterm : ∀ m, w m * A (γ 0) m i = 0 := fun m ↦ by
      simp only [γ, zero_smul, add_zero, hdiag, Matrix.diagonal_apply]
      split_ifs with hmi
      · subst hmi; simp [hw]
      · ring
    simp [b, hterm]
  have ha_deriv1 : deriv a 0 = fderiv ℝ (fun x ↦ A x i i) x₀ u - fderiv ℝ φ x₀ u := by
    change deriv (fun t ↦ A (γ t) i i - φ (γ t)) 0 = _
    rw [deriv_fun_sub ((slice_contDiffAt (hA i i) u).differentiableAt (by norm_num))
      ((slice_contDiffAt hφ u).differentiableAt (by norm_num))]
    exact congrArg₂ (· - ·) (slice_deriv (hA i i) u) (slice_deriv hφ u)
  have hG_deriv1 : deriv G 0 = deriv a 0 := by
    have hG_fn : G = a + ((fun t : ℝ ↦ 2 * t) * b + (fun t : ℝ ↦ t ^ 2) * c) := by
      ext t; simp [G]; ring
    have hmul1 : deriv ((fun t : ℝ ↦ 2 * t) * b) 0 = 2 * b 0 := by
      simpa using deriv_mul h1_diff hb_diff
    have hmul2 : deriv ((fun t : ℝ ↦ t ^ 2) * c) 0 = 0 := by
      simpa using deriv_mul h2_diff hc_diff
    rw [hG_fn, deriv_add ha_diff ((h1_diff.mul hb_diff).add (h2_diff.mul hc_diff)),
      deriv_add (h1_diff.mul hb_diff) (h2_diff.mul hc_diff), hmul1, hmul2, hb_zero]
    ring
  have hfst : fderiv ℝ φ x₀ u = fderiv ℝ (fun x ↦ A x i i) x₀ u := by
    have h0 := hG_min.deriv_eq_zero
    rw [hG_deriv1, ha_deriv1] at h0
    linarith
  refine ⟨hfst, ?_⟩
  have hG_deriv2 : 0 ≤ deriv (deriv G) 0 :=
    TauCeti.deriv_deriv_nonneg_of_isLocalMin hG_cd.continuousAt hG_min
  have hadd1 := deriv_deriv_add_at_zero (ha_cd.add (h1_cd.mul hb_cd)) (h2_cd.mul hc_cd)
  have hadd2 := deriv_deriv_add_at_zero ha_cd (h1_cd.mul hb_cd)
  have hmul1 := deriv_deriv_mul_at_zero h1_cd hb_cd
  have hmul2 := deriv_deriv_mul_at_zero h2_cd hc_cd
  have hf1_1 : deriv (fun t : ℝ ↦ 2 * t) 0 = 2 := by simp
  have hf1_2 : deriv (deriv fun t : ℝ ↦ 2 * t) 0 = 0 := by simp
  have hf2_1 : deriv (fun t : ℝ ↦ t ^ 2) 0 = 0 := by simp
  have hf2_2 : deriv (deriv fun t : ℝ ↦ t ^ 2) 0 = 2 := by
    have hd : deriv (fun t : ℝ ↦ t ^ 2) = fun t : ℝ ↦ 2 * t := by
      ext t; simp
    rw [hd]; simp
  rw [hf1_1, hf1_2] at hmul1
  simp only [zero_mul, mul_zero, zero_add, add_zero] at hmul1
  rw [hf2_1, hf2_2] at hmul2
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, mul_zero,
    zero_add, add_zero] at hmul2
  have ha_deriv2 : deriv (deriv a) 0 =
      fderiv ℝ (fderiv ℝ (fun x ↦ A x i i)) x₀ u u - fderiv ℝ (fderiv ℝ φ) x₀ u u := by
    have hsub := deriv_deriv_add_at_zero (slice_contDiffAt (hA i i) u) (slice_contDiffAt hφ u).neg
    have hneg : deriv (deriv fun t : ℝ ↦ -φ (γ t)) 0 = -deriv (deriv fun t ↦ φ (γ t)) 0 := by
      have hd1 : deriv (fun t : ℝ ↦ -φ (γ t)) = fun t : ℝ ↦ -deriv (fun s ↦ φ (γ s)) t := by
        ext t; exact deriv.fun_neg
      rw [hd1]
      exact deriv.fun_neg
    have ha_eq : a = (fun t ↦ A (γ t) i i) + fun t ↦ -φ (γ t) := by
      ext t; simp [a, sub_eq_add_neg]
    rw [ha_eq, hsub, hneg, slice_deriv_deriv (hA i i) u, slice_deriv_deriv hφ u, sub_eq_add_neg]
  have hb_deriv1 : deriv b 0 = ∑ m, w m * fderiv ℝ (fun x ↦ A x m i) x₀ u := by
    have hb_eq : b = ∑ m, fun t ↦ w m * A (γ t) m i := by
      ext t; simp [b]
    rw [hb_eq, deriv_sum]
    · refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [deriv_const_mul _ ((slice_contDiffAt (hA m i) u).differentiableAt (by norm_num)),
        slice_deriv (hA m i) u]
    · intro m _
      exact ((slice_contDiffAt (hA m i) u).differentiableAt (by norm_num)).const_mul (w m)
  have hc_zero : c 0 = ∑ m, (lam m - lam i) * w m ^ 2 := by
    have hA0 : w ⬝ᵥ (A (γ 0) *ᵥ w) = ∑ m, lam m * w m ^ 2 := by
      simp only [γ, zero_smul, add_zero, hdiag, dotProduct, mulVec_diagonal]
      exact Finset.sum_congr rfl fun m _ ↦ by ring
    have hφ0 : φ (γ 0) * (w ⬝ᵥ w) = ∑ m, lam i * w m ^ 2 := by
      simp only [γ, zero_smul, add_zero, heq, hi, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ ↦ by ring
    simp only [c, hA0, hφ0, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun m _ ↦ by ring
  have hG_expand : deriv (deriv G) 0 =
      deriv (deriv a) 0 + 4 * deriv b 0 + 2 * c 0 := by
    have hG_fn : G = (fun x ↦ a x + 2 * x * b x) + fun x ↦ x ^ 2 * c x := rfl
    have h1_fn : (fun x ↦ a x + 2 * x * b x) = a + fun x ↦ 2 * x * b x := rfl
    have h2_fn : (fun x ↦ 2 * x * b x) = (fun t : ℝ ↦ 2 * t) * b := rfl
    have h3_fn : (fun x ↦ x ^ 2 * c x) = (fun t : ℝ ↦ t ^ 2) * c := rfl
    rw [hG_fn, hadd1, h1_fn, hadd2, h2_fn, h3_fn, hmul1, hmul2]
    ring
  rw [hG_expand, ha_deriv2, hb_deriv1, hc_zero] at hG_deriv2
  have hsum_eq :
      4 * (∑ m, w m * fderiv ℝ (fun x ↦ A x m i) x₀ u) +
        2 * (∑ m, (lam m - lam i) * w m ^ 2) =
      2 * ∑ m, (2 * w m * fderiv ℝ (fun x ↦ A x m i) x₀ u + (lam m - lam i) * w m ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m _ ↦ by ring
  linarith

/-- **First-order directional viscosity equality**: if `φ ≤ minEigenvalue ∘ A` near `x₀` with
equality at `x₀` and `A x₀ = Matrix.diagonal lam`, then at any `i` attaining `minEigenvalue (A x₀)`,
`fderiv ℝ φ x₀ u = fderiv ℝ (fun x ↦ A x i i) x₀ u` for every direction `u`. -/
theorem fderiv_apply_eq_of_le_minEigenvalue {d : ℕ}
    {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {x₀ : EuclideanSpace ℝ (Fin d)}
    (hA : ∀ i j, ContDiffAt ℝ 2 (fun x ↦ A x i j) x₀)
    (hSymm : ∀ᶠ x in 𝓝 x₀, (A x).IsSymm)
    {lam : Fin d → ℝ} (hdiag : A x₀ = Matrix.diagonal lam)
    (hφ : ContDiffAt ℝ 2 φ x₀)
    (hle : ∀ᶠ x in 𝓝 x₀, φ x ≤ minEigenvalue (A x))
    (heq : φ x₀ = minEigenvalue (A x₀))
    {i : Fin d} (hi : lam i = minEigenvalue (A x₀))
    (u : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ φ x₀ u = fderiv ℝ (fun x ↦ A x i i) x₀ u :=
  (rayleigh_slice_variational hA hSymm hdiag hφ hle heq hi u (w := 0) rfl).1

/-- **First-order coordinate viscosity equality**:
for every coordinate direction `k : Fin d` and minimum-eigenvalue index `i : Fin d`,
`fderiv ℝ φ x₀ (EuclideanSpace.single k 1) =
  fderiv ℝ (fun x ↦ A x i i) x₀ (EuclideanSpace.single k 1)`. -/
theorem fderiv_eq_of_le_minEigenvalue {d : ℕ}
    {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {x₀ : EuclideanSpace ℝ (Fin d)}
    (hA : ∀ i j, ContDiffAt ℝ 2 (fun x ↦ A x i j) x₀)
    (hSymm : ∀ᶠ x in 𝓝 x₀, (A x).IsSymm)
    {lam : Fin d → ℝ} (hdiag : A x₀ = Matrix.diagonal lam)
    (hφ : ContDiffAt ℝ 2 φ x₀)
    (hle : ∀ᶠ x in 𝓝 x₀, φ x ≤ minEigenvalue (A x))
    (heq : φ x₀ = minEigenvalue (A x₀))
    {i : Fin d} (hi : lam i = minEigenvalue (A x₀))
    (k : Fin d) :
    fderiv ℝ φ x₀ (EuclideanSpace.single k 1) =
      fderiv ℝ (fun x ↦ A x i i) x₀ (EuclideanSpace.single k 1) :=
  fderiv_apply_eq_of_le_minEigenvalue hA hSymm hdiag hφ hle heq hi (EuclideanSpace.single k 1)

/-- **Off-diagonal first-derivative vanishing in the minimum eigenspace (directional form)**:
if `i ≠ m` both attain `minEigenvalue (A x₀)`, then `fderiv ℝ (fun x ↦ A x i m) x₀ u = 0` for
every direction `u`. -/
theorem fderiv_offDiag_apply_eq_zero_of_le_minEigenvalue {d : ℕ}
    {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {x₀ : EuclideanSpace ℝ (Fin d)}
    (hA : ∀ i j, ContDiffAt ℝ 2 (fun x ↦ A x i j) x₀)
    (hSymm : ∀ᶠ x in 𝓝 x₀, (A x).IsSymm)
    {lam : Fin d → ℝ} (hdiag : A x₀ = Matrix.diagonal lam)
    (hφ : ContDiffAt ℝ 2 φ x₀)
    (hle : ∀ᶠ x in 𝓝 x₀, φ x ≤ minEigenvalue (A x))
    (heq : φ x₀ = minEigenvalue (A x₀))
    {i m : Fin d} (hi : lam i = minEigenvalue (A x₀))
    (hm : lam m = minEigenvalue (A x₀)) (him : i ≠ m)
    (u : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fun x ↦ A x i m) x₀ u = 0 := by
  have hev_symm : (fun x ↦ A x i m) =ᶠ[𝓝 x₀] fun x ↦ A x m i :=
    hSymm.mono fun x hx ↦ (hx.apply i m).symm
  rw [hev_symm.fderiv_eq]
  set α : ℝ := fderiv ℝ (fun x ↦ A x m i) x₀ u
  by_contra hα
  let r : ℝ :=
    -(fderiv ℝ (fderiv ℝ (fun x ↦ A x i i)) x₀ u u - fderiv ℝ (fderiv ℝ φ) x₀ u u + 1) / (4 * α)
  let w : Fin d → ℝ := Pi.single m r
  have hw : w i = 0 := by simp [w, him]
  have hineq := (rayleigh_slice_variational hA hSymm hdiag hφ hle heq hi u hw).2
  have hsum : ∑ m', (2 * w m' * fderiv ℝ (fun x ↦ A x m' i) x₀ u +
      (lam m' - lam i) * w m' ^ 2) = 2 * r * α := by
    have hterm : ∀ m', (2 * w m' * fderiv ℝ (fun x ↦ A x m' i) x₀ u +
        (lam m' - lam i) * w m' ^ 2) =
        if m' = m then 2 * r * α else 0 := by
      intro m'
      by_cases hm' : m' = m
      · subst hm'
        simp [w, α, hm, hi]
      · simp [w, hm']
    simp [hterm]
  rw [hsum] at hineq
  have hcancel : 2 * (2 * r * α) =
      -(fderiv ℝ (fderiv ℝ (fun x ↦ A x i i)) x₀ u u - fderiv ℝ (fderiv ℝ φ) x₀ u u + 1) := by
    simp only [r]
    field_simp
    ring
  linarith

/-- **Off-diagonal first-derivative vanishing in the minimum eigenspace (coordinate form)**:
for `i ≠ m` with `lam i = lam m = minEigenvalue (A x₀)` and any `k : Fin d`,
`fderiv ℝ (fun x ↦ A x i m) x₀ (EuclideanSpace.single k 1) = 0`. -/
theorem fderiv_offDiag_eq_zero_of_le_minEigenvalue {d : ℕ}
    {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {x₀ : EuclideanSpace ℝ (Fin d)}
    (hA : ∀ i j, ContDiffAt ℝ 2 (fun x ↦ A x i j) x₀)
    (hSymm : ∀ᶠ x in 𝓝 x₀, (A x).IsSymm)
    {lam : Fin d → ℝ} (hdiag : A x₀ = Matrix.diagonal lam)
    (hφ : ContDiffAt ℝ 2 φ x₀)
    (hle : ∀ᶠ x in 𝓝 x₀, φ x ≤ minEigenvalue (A x))
    (heq : φ x₀ = minEigenvalue (A x₀))
    {i m : Fin d} (hi : lam i = minEigenvalue (A x₀))
    (hm : lam m = minEigenvalue (A x₀)) (him : i ≠ m)
    (k : Fin d) :
    fderiv ℝ (fun x ↦ A x i m) x₀ (EuclideanSpace.single k 1) = 0 :=
  fderiv_offDiag_apply_eq_zero_of_le_minEigenvalue hA hSymm hdiag hφ hle heq hi hm him
    (EuclideanSpace.single k 1)

/-- **Directional second-order viscosity inequality for `minEigenvalue`**:
if `φ ≤ minEigenvalue ∘ A` near `x₀` with equality at `x₀`, `A x₀ = Matrix.diagonal lam`, and
`lam i = minEigenvalue (A x₀)`, then for every direction `u`,
`D²φ(x₀)(u, u) ≤ D²(A_{ii})(x₀)(u, u) + 2 * ∑_{λ_i < λ_m} (D(A_{mi})(x₀) u)² / (λ_i - λ_m)`. -/
theorem fderiv_fderiv_apply_le_of_le_minEigenvalue {d : ℕ} [NeZero d]
    {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {x₀ : EuclideanSpace ℝ (Fin d)}
    (hA : ∀ i j, ContDiffAt ℝ 2 (fun x ↦ A x i j) x₀)
    (hSymm : ∀ᶠ x in 𝓝 x₀, (A x).IsSymm)
    {lam : Fin d → ℝ} (hdiag : A x₀ = Matrix.diagonal lam)
    (hφ : ContDiffAt ℝ 2 φ x₀)
    (hle : ∀ᶠ x in 𝓝 x₀, φ x ≤ minEigenvalue (A x))
    (heq : φ x₀ = minEigenvalue (A x₀))
    {i : Fin d} (hi : lam i = minEigenvalue (A x₀))
    (u : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fderiv ℝ φ) x₀ u u ≤
      fderiv ℝ (fderiv ℝ (fun x ↦ A x i i)) x₀ u u +
        2 * ∑ m ∈ Finset.univ.filter (fun m ↦ lam i < lam m),
          (fderiv ℝ (fun x ↦ A x m i) x₀ u) ^ 2 / (lam i - lam m) := by
  let w : Fin d → ℝ := fun m ↦
    if lam i < lam m then fderiv ℝ (fun x ↦ A x m i) x₀ u / (lam i - lam m) else 0
  have hw : w i = 0 := by simp [w]
  have hineq := (rayleigh_slice_variational hA hSymm hdiag hφ hle heq hi u hw).2
  have hmin_le : ∀ m : Fin d, lam i ≤ lam m := fun m ↦ by
    rw [hi, hdiag, minEigenvalue_diagonal]
    exact Finset.inf'_le lam (Finset.mem_univ m)
  have hsum : ∑ m, (2 * w m * fderiv ℝ (fun x ↦ A x m i) x₀ u +
      (lam m - lam i) * w m ^ 2) =
      ∑ m ∈ Finset.univ.filter (fun m ↦ lam i < lam m),
        (fderiv ℝ (fun x ↦ A x m i) x₀ u) ^ 2 / (lam i - lam m) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    by_cases hlt : lam i < lam m
    · have hne : lam i - lam m ≠ 0 := sub_ne_zero.mpr hlt.ne
      simp only [w, hlt, ↓reduceIte]
      field_simp
      ring
    · have hle_m : lam m ≤ lam i := not_lt.mp hlt
      have heq_m : lam m = lam i := le_antisymm hle_m (hmin_le m)
      simp [w, heq_m]
  rwa [hsum] at hineq

/-- **Coordinate second-order viscosity inequality for `minEigenvalue`**:
for every coordinate direction `k : Fin d` and minimum-eigenvalue index `i : Fin d`,
`D²φ(x₀)(e_k, e_k) ≤
  D²(A_{ii})(x₀)(e_k, e_k) + 2 * ∑_{λ_i < λ_m} (D(A_{mi})(x₀) e_k)² / (λ_i - λ_m)`. -/
theorem fderiv_fderiv_le_of_le_minEigenvalue {d : ℕ} [NeZero d]
    {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {x₀ : EuclideanSpace ℝ (Fin d)}
    (hA : ∀ i j, ContDiffAt ℝ 2 (fun x ↦ A x i j) x₀)
    (hSymm : ∀ᶠ x in 𝓝 x₀, (A x).IsSymm)
    {lam : Fin d → ℝ} (hdiag : A x₀ = Matrix.diagonal lam)
    (hφ : ContDiffAt ℝ 2 φ x₀)
    (hle : ∀ᶠ x in 𝓝 x₀, φ x ≤ minEigenvalue (A x))
    (heq : φ x₀ = minEigenvalue (A x₀))
    {i : Fin d} (hi : lam i = minEigenvalue (A x₀))
    (k : Fin d) :
    fderiv ℝ (fderiv ℝ φ) x₀ (EuclideanSpace.single k 1) (EuclideanSpace.single k 1) ≤
      fderiv ℝ (fderiv ℝ (fun x ↦ A x i i)) x₀ (EuclideanSpace.single k 1)
          (EuclideanSpace.single k 1) +
        2 * ∑ m ∈ Finset.univ.filter (fun m ↦ lam i < lam m),
          (fderiv ℝ (fun x ↦ A x m i) x₀ (EuclideanSpace.single k 1)) ^ 2 / (lam i - lam m) :=
  fderiv_fderiv_apply_le_of_le_minEigenvalue hA hSymm hdiag hφ hle heq hi
    (EuclideanSpace.single k 1)

/-- Ordered-multiplicity specialization of the second-order viscosity inequality for
`minEigenvalue`: when the smallest eigenvalue has multiplicity `μ` occupying indices `m.1 < μ` and
strictly larger eigenvalues occupy `μ ≤ m.1`, the correction sum runs over
`Finset.univ.filter (fun m : Fin d ↦ μ ≤ m.1)`. -/
theorem fderiv_fderiv_le_of_le_minEigenvalue_ordered {d : ℕ} [NeZero d]
    {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {x₀ : EuclideanSpace ℝ (Fin d)}
    (hA : ∀ i j, ContDiffAt ℝ 2 (fun x ↦ A x i j) x₀)
    (hSymm : ∀ᶠ x in 𝓝 x₀, (A x).IsSymm)
    {lam : Fin d → ℝ} (hdiag : A x₀ = Matrix.diagonal lam)
    (hφ : ContDiffAt ℝ 2 φ x₀)
    (hle : ∀ᶠ x in 𝓝 x₀, φ x ≤ minEigenvalue (A x))
    (heq : φ x₀ = minEigenvalue (A x₀))
    {μ : ℕ} (hμ_eq : ∀ m : Fin d, m.val < μ → lam m = minEigenvalue (A x₀))
    (hμ_gt : ∀ m : Fin d, μ ≤ m.val → minEigenvalue (A x₀) < lam m)
    {i : Fin d} (hi_lt : i.val < μ) (k : Fin d) :
    fderiv ℝ (fderiv ℝ φ) x₀ (EuclideanSpace.single k 1) (EuclideanSpace.single k 1) ≤
      fderiv ℝ (fderiv ℝ (fun x ↦ A x i i)) x₀ (EuclideanSpace.single k 1)
          (EuclideanSpace.single k 1) +
        2 * ∑ m ∈ Finset.univ.filter (fun m : Fin d ↦ μ ≤ m.val),
          (fderiv ℝ (fun x ↦ A x m i) x₀ (EuclideanSpace.single k 1)) ^ 2 / (lam i - lam m) := by
  have hi : lam i = minEigenvalue (A x₀) := hμ_eq i hi_lt
  have hfilter : Finset.univ.filter (fun m : Fin d ↦ lam i < lam m) =
      Finset.univ.filter (fun m : Fin d ↦ μ ≤ m.val) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hi]
    constructor
    · intro hlt
      by_contra hnot
      have hm_eq := hμ_eq m (Nat.lt_of_not_ge hnot)
      linarith
    · exact hμ_gt m
  rw [← hfilter]
  exact fderiv_fderiv_le_of_le_minEigenvalue hA hSymm hdiag hφ hle heq hi k

/-- Summed second-derivative viscosity inequality over all coordinate directions `k : Fin d`. -/
theorem sum_fderiv_fderiv_le_of_le_minEigenvalue {d : ℕ} [NeZero d]
    {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {x₀ : EuclideanSpace ℝ (Fin d)}
    (hA : ∀ i j, ContDiffAt ℝ 2 (fun x ↦ A x i j) x₀)
    (hSymm : ∀ᶠ x in 𝓝 x₀, (A x).IsSymm)
    {lam : Fin d → ℝ} (hdiag : A x₀ = Matrix.diagonal lam)
    (hφ : ContDiffAt ℝ 2 φ x₀)
    (hle : ∀ᶠ x in 𝓝 x₀, φ x ≤ minEigenvalue (A x))
    (heq : φ x₀ = minEigenvalue (A x₀))
    {i : Fin d} (hi : lam i = minEigenvalue (A x₀)) :
    ∑ k : Fin d, fderiv ℝ (fderiv ℝ φ) x₀ (EuclideanSpace.single k 1)
        (EuclideanSpace.single k 1) ≤
      (∑ k : Fin d, fderiv ℝ (fderiv ℝ (fun x ↦ A x i i)) x₀ (EuclideanSpace.single k 1)
        (EuclideanSpace.single k 1)) +
        2 * ∑ k : Fin d, ∑ m ∈ Finset.univ.filter (fun m ↦ lam i < lam m),
          (fderiv ℝ (fun x ↦ A x m i) x₀ (EuclideanSpace.single k 1)) ^ 2 / (lam i - lam m) := by
  calc ∑ k : Fin d, fderiv ℝ (fderiv ℝ φ) x₀ (EuclideanSpace.single k 1)
        (EuclideanSpace.single k 1)
      ≤ ∑ k : Fin d, (fderiv ℝ (fderiv ℝ (fun x ↦ A x i i)) x₀ (EuclideanSpace.single k 1)
            (EuclideanSpace.single k 1) +
          2 * ∑ m ∈ Finset.univ.filter (fun m ↦ lam i < lam m),
            (fderiv ℝ (fun x ↦ A x m i) x₀ (EuclideanSpace.single k 1)) ^ 2 / (lam i - lam m)) :=
          Finset.sum_le_sum fun k _ ↦
            fderiv_fderiv_le_of_le_minEigenvalue hA hSymm hdiag hφ hle heq hi k
    _ = _ := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]

private lemma laplacian_eq_sum_fderiv_fderiv {d : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    Laplacian.laplacian f x₀ = ∑ k : Fin d, fderiv ℝ (fderiv ℝ f) x₀
      (EuclideanSpace.single k 1) (EuclideanSpace.single k 1) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f
    (EuclideanSpace.basisFun (Fin d) ℝ)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [EuclideanSpace.basisFun_apply, iteratedFDeriv_two_apply]
  rfl

/-- **Laplacian viscosity inequality for `minEigenvalue`**:
summing the second-derivative inequality over all coordinate directions yields
`Δ φ x₀ ≤ Δ (fun x ↦ A x i i) x₀ + 2 * ∑ k, ∑ m ∈ ..., (D(A_{mi})(x₀) e_k)² / (λ_i - λ_m)`. -/
theorem laplacian_le_of_le_minEigenvalue {d : ℕ} [NeZero d]
    {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {x₀ : EuclideanSpace ℝ (Fin d)}
    (hA : ∀ i j, ContDiffAt ℝ 2 (fun x ↦ A x i j) x₀)
    (hSymm : ∀ᶠ x in 𝓝 x₀, (A x).IsSymm)
    {lam : Fin d → ℝ} (hdiag : A x₀ = Matrix.diagonal lam)
    (hφ : ContDiffAt ℝ 2 φ x₀)
    (hle : ∀ᶠ x in 𝓝 x₀, φ x ≤ minEigenvalue (A x))
    (heq : φ x₀ = minEigenvalue (A x₀))
    {i : Fin d} (hi : lam i = minEigenvalue (A x₀)) :
    Laplacian.laplacian φ x₀ ≤
      Laplacian.laplacian (fun x ↦ A x i i) x₀ +
        2 * ∑ k : Fin d, ∑ m ∈ Finset.univ.filter (fun m ↦ lam i < lam m),
          (fderiv ℝ (fun x ↦ A x m i) x₀ (EuclideanSpace.single k 1)) ^ 2 / (lam i - lam m) := by
  rw [laplacian_eq_sum_fderiv_fderiv, laplacian_eq_sum_fderiv_fderiv]
  exact sum_fderiv_fderiv_le_of_le_minEigenvalue hA hSymm hdiag hφ hle heq hi

end SpatialViscosity

/-! ### Non-Vacuity and Exact Schur-Complement Sharpness Witnesses on `Fin 2` -/

section Witnesses

/-- Positive-definite `Fin 2` witness `diag(1, 2)` with `minEigenvalue = 1 > 0`. -/
theorem posDef_witness_fin_two :
    let P : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 2
    Nontrivial (Fin 2) ∧ minEigenvalue P = 1 ∧ 0 < minEigenvalue P ∧
      P.PosDef ∧ P.PosSemidef := by
  intro P
  have hsymm : P.IsSymm := Matrix.isSymm_diagonal _
  have hmin : minEigenvalue P = 1 := by
    rw [minEigenvalue_diagonal]
    have hle : Finset.inf' Finset.univ Finset.univ_nonempty
        (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 2) ≤ 1 :=
      Finset.inf'_le (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 2) (Finset.mem_univ (0 : Fin 2))
    have hge : 1 ≤ Finset.inf' Finset.univ Finset.univ_nonempty
        (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 2) := by
      refine Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ ?_
      fin_cases i <;> norm_num
    exact le_antisymm hle hge
  have hpos : 0 < minEigenvalue P := by rw [hmin]; exact zero_lt_one
  exact ⟨inferInstance, hmin, hpos, (minEigenvalue_pos_iff_posDef hsymm).mp hpos,
    (minEigenvalue_nonneg_iff_posSemidef hsymm).mp hpos.le⟩

/-- Indefinite `Fin 2` negative witness `diag(-1, 2)` with `minEigenvalue = -1 < 0`, failing
both `PosSemidef` and `PosDef`. -/
theorem not_posSemidef_witness_fin_two :
    let N : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then (-1 : ℝ) else 2
    Nontrivial (Fin 2) ∧ minEigenvalue N = -1 ∧ minEigenvalue N < 0 ∧
      ¬ N.PosSemidef ∧ ¬ N.PosDef := by
  intro N
  have hsymm : N.IsSymm := Matrix.isSymm_diagonal _
  have hmin : minEigenvalue N = -1 := by
    rw [minEigenvalue_diagonal]
    have hle : Finset.inf' Finset.univ Finset.univ_nonempty
        (fun i : Fin 2 ↦ if i = 0 then (-1 : ℝ) else 2) ≤ -1 :=
      Finset.inf'_le (fun i : Fin 2 ↦ if i = 0 then (-1 : ℝ) else 2) (Finset.mem_univ (0 : Fin 2))
    have hge : -1 ≤ Finset.inf' Finset.univ Finset.univ_nonempty
        (fun i : Fin 2 ↦ if i = 0 then (-1 : ℝ) else 2) := by
      refine Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ ?_
      fin_cases i <;> norm_num
    exact le_antisymm hle hge
  have hneg : minEigenvalue N < 0 := by rw [hmin]; norm_num
  exact ⟨inferInstance, hmin, hneg,
    fun hpsd ↦ hneg.not_ge ((minEigenvalue_nonneg_iff_posSemidef hsymm).mpr hpsd),
    fun hpd ↦ hneg.not_ge ((minEigenvalue_pos_iff_posDef hsymm).mpr hpd).le⟩

/-- **Exact Schur-complement sharpness witness on `Fin 2`**:
for `A(x) = [[0, x₀], [x₀, 1]]` and `φ(x) = (1 - √(1 + 4 x₀²)) / 2`, we have
`minEigenvalue (A x) = φ x` everywhere, `(A 0) = diag(0, 1)`, `D²φ(0)(e₀, e₀) = -2`,
`D²(A₀₀)(0)(e₀, e₀) = 0`, and exact equality in the Schur-complement viscosity formula:
`D²φ(0)(e₀, e₀) = D²(A₀₀)(0)(e₀, e₀) + 2 * ∑_{λ₀ < λ_m} (D(A_{m0})(0) e₀)² / (λ₀ - λ_m) = -2`. -/
theorem schurComplement_sharpness_witness_fin_two :
    let A : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ := fun x ↦
      Matrix.of fun i j ↦
        if i = 0 ∧ j = 0 then 0
        else if i = 1 ∧ j = 1 then 1
        else x 0
    let φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦
      (1 - Real.sqrt (1 + 4 * (x 0) ^ 2)) / 2
    let lam : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 1
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    (∀ x, minEigenvalue (A x) = φ x) ∧
      A 0 = Matrix.diagonal lam ∧
      fderiv ℝ (fderiv ℝ φ) 0 e₀ e₀ = -2 ∧
      fderiv ℝ (fderiv ℝ (fun x ↦ A x 0 0)) 0 e₀ e₀ = 0 ∧
      fderiv ℝ (fderiv ℝ φ) 0 e₀ e₀ =
        fderiv ℝ (fderiv ℝ (fun x ↦ A x 0 0)) 0 e₀ e₀ +
          2 * ∑ m ∈ Finset.univ.filter (fun m ↦ lam 0 < lam m),
            (fderiv ℝ (fun x ↦ A x m 0) 0 e₀) ^ 2 / (lam 0 - lam m) := by
  intro A φ lam e₀
  have hmin_eq : ∀ x, minEigenvalue (A x) = φ x := by
    intro x
    set r : ℝ := x 0
    set s : ℝ := Real.sqrt (1 + 4 * r ^ 2)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
    have hs_sq : s ^ 2 = 1 + 4 * r ^ 2 := Real.sq_sqrt (by positivity)
    have h1_sub_pos : 0 < 1 - φ x := by
      simp only [φ]
      linarith
    have hge : φ x ≤ minEigenvalue (A x) := by
      have : Nonempty {v : Fin 2 → ℝ // v ⬝ᵥ v = 1} := unitDotProduct_nonempty
      refine le_csInf (Set.range_nonempty _) ?_
      rintro _ ⟨⟨v, hv⟩, rfl⟩
      have hquad : v ⬝ᵥ (A x *ᵥ v) - φ x * (v ⬝ᵥ v) =
          (r * v 0 + (1 - φ x) * v 1) ^ 2 / (1 - φ x) := by
        have hdot : v ⬝ᵥ (A x *ᵥ v) = 2 * r * v 0 * v 1 + v 1 ^ 2 := by
          simp only [dotProduct, mulVec, Fin.sum_univ_two, A, Matrix.of_apply]
          norm_num
          ring
        have hnorm : v ⬝ᵥ v = v 0 ^ 2 + v 1 ^ 2 := by
          simp only [dotProduct, Fin.sum_univ_two]
          ring
        have hprod : (-φ x) * (1 - φ x) = r ^ 2 := by
          simp only [φ]
          calc (-((1 - s) / 2)) * (1 - (1 - s) / 2)
              = (s ^ 2 - 1) / 4 := by ring
            _ = r ^ 2 := by rw [hs_sq]; ring
        rw [hdot, hnorm]
        have hne : 1 - φ x ≠ 0 := h1_sub_pos.ne'
        field_simp
        have hid : (v 1 * (2 * r * v 0 + v 1) - φ x * (v 0 ^ 2 + v 1 ^ 2)) * (1 - φ x) =
            ((-φ x) * (1 - φ x)) * v 0 ^ 2 + 2 * r * (1 - φ x) * v 0 * v 1 +
              (1 - φ x) ^ 2 * v 1 ^ 2 := by ring
        rw [hid, hprod]
        ring
      have hnonneg : 0 ≤ v ⬝ᵥ (A x *ᵥ v) - φ x * (v ⬝ᵥ v) := by
        rw [hquad]
        exact div_nonneg (sq_nonneg _) h1_sub_pos.le
      rw [hv, mul_one, sub_nonneg] at hnonneg
      exact hnonneg
    refine le_antisymm ?_ hge
    let w₀ : Fin 2 → ℝ := ![1 - φ x, -r]
    have hw₀_pos : 0 < w₀ ⬝ᵥ w₀ := by
      simp only [w₀, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hsq_pos : 0 < (1 - φ x) ^ 2 := sq_pos_of_pos h1_sub_pos
      linarith [sq_nonneg (-r)]
    set norm_w : ℝ := Real.sqrt (w₀ ⬝ᵥ w₀)
    have hnw_pos : 0 < norm_w := Real.sqrt_pos.mpr hw₀_pos
    have hnw_sq : norm_w * norm_w = w₀ ⬝ᵥ w₀ := Real.mul_self_sqrt hw₀_pos.le
    let u : Fin 2 → ℝ := norm_w⁻¹ • w₀
    have hu_unit : u ⬝ᵥ u = 1 := by
      simp only [u, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      rw [← hnw_sq]
      field_simp
    have hw₀_quad : w₀ ⬝ᵥ (A x *ᵥ w₀) = φ x * (w₀ ⬝ᵥ w₀) := by
      have hdot : w₀ ⬝ᵥ (A x *ᵥ w₀) = 2 * r * (1 - φ x) * (-r) + (-r) ^ 2 := by
        simp only [w₀, dotProduct, mulVec, Fin.sum_univ_two, A, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        norm_num
        ring
      have hnorm : w₀ ⬝ᵥ w₀ = (1 - φ x) ^ 2 + (-r) ^ 2 := by
        simp only [w₀, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
        ring
      have hprod : (-φ x) * (1 - φ x) = r ^ 2 := by
        simp only [φ, r]
        calc (-((1 - s) / 2)) * (1 - (1 - s) / 2)
            = (s ^ 2 - 1) / 4 := by ring
          _ = r ^ 2 := by rw [hs_sq]; ring
      rw [hdot, hnorm]
      calc 2 * r * (1 - φ x) * (-r) + (-r) ^ 2
          = (-r ^ 2) * (1 - φ x) + φ x * (-r) ^ 2 := by ring
        _ = (-((-φ x) * (1 - φ x))) * (1 - φ x) + φ x * (-r) ^ 2 := by rw [hprod]
        _ = φ x * ((1 - φ x) ^ 2 + (-r) ^ 2) := by ring
    have hu_quad : u ⬝ᵥ (A x *ᵥ u) = φ x := by
      simp only [u, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, hw₀_quad]
      rw [← hnw_sq]
      field_simp
    exact hu_quad ▸ minEigenvalue_le_dotProduct (A x) hu_unit
  have hdiag : A 0 = Matrix.diagonal lam := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, lam]
  have hcoord_cd : ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) := by
    simpa using (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff
  have hA_cd : ∀ i j, ContDiffAt ℝ 2 (fun x ↦ A x i j) 0 := by
    intro i j
    fin_cases i <;> fin_cases j
    · simpa [A] using contDiffAt_const (c := (0 : ℝ))
    · simpa [A] using (hcoord_cd.of_le (by norm_num)).contDiffAt
    · simpa [A] using (hcoord_cd.of_le (by norm_num)).contDiffAt
    · simpa [A] using contDiffAt_const (c := (1 : ℝ))
  have hφ_cd : ContDiffAt ℝ 2 φ 0 := by
    have hinner : ContDiffAt ℝ 2 (fun x : EuclideanSpace ℝ (Fin 2) ↦ 1 + 4 * (x 0) ^ 2) 0 :=
      contDiffAt_const.add (contDiffAt_const.mul ((hcoord_cd.of_le (by norm_num)).contDiffAt.pow 2))
    have hsqrt : ContDiffAt ℝ 2
        (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.sqrt (1 + 4 * (x 0) ^ 2)) 0 :=
      hinner.sqrt (by norm_num)
    exact (contDiffAt_const.sub hsqrt).div_const 2
  have he0_coord : ∀ t : ℝ, ((0 : EuclideanSpace ℝ (Fin 2)) + t • e₀) 0 = t := fun t ↦ by
    simp [e₀]
  have hφ_hess : fderiv ℝ (fderiv ℝ φ) 0 e₀ e₀ = -2 := by
    rw [← slice_deriv_deriv hφ_cd e₀]
    have hslice : (fun t : ℝ ↦ φ ((0 : EuclideanSpace ℝ (Fin 2)) + t • e₀)) =
        fun t : ℝ ↦ (1 - Real.sqrt (1 + 0 * t + 4 * t ^ 2)) / 2 := by
      ext t
      simp only [φ, he0_coord t, zero_mul, add_zero]
    rw [hslice]
    have hsqrt_cd : ContDiffAt ℝ 2 (fun t : ℝ ↦ Real.sqrt (1 + 0 * t + 4 * t ^ 2)) 0 := by
      have hin : ContDiffAt ℝ 2 (fun t : ℝ ↦ 1 + 0 * t + 4 * t ^ 2) 0 :=
        (contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id)).add
          (contDiffAt_const.mul (contDiffAt_id.pow 2))
      exact hin.sqrt (by norm_num)
    have hdiv_eq : (fun t : ℝ ↦ (1 - Real.sqrt (1 + 0 * t + 4 * t ^ 2)) / 2) =
        (fun _ : ℝ ↦ (1 / 2 : ℝ)) +
          fun t : ℝ ↦ (-1 / 2 : ℝ) * Real.sqrt (1 + 0 * t + 4 * t ^ 2) := by
      ext t
      simp only [Pi.add_apply]
      ring
    rw [hdiv_eq, deriv_deriv_add_at_zero contDiffAt_const (contDiffAt_const.mul hsqrt_cd)]
    have hconst2 : deriv (deriv fun _ : ℝ ↦ (1 / 2 : ℝ)) 0 = 0 := by simp
    have hmul2 : deriv (deriv fun t : ℝ ↦
        (-1 / 2 : ℝ) * Real.sqrt (1 + 0 * t + 4 * t ^ 2)) 0 =
        (-1 / 2 : ℝ) * deriv (deriv fun t : ℝ ↦ Real.sqrt (1 + 0 * t + 4 * t ^ 2)) 0 := by
      let g : ℝ → ℝ := fun t ↦ Real.sqrt (1 + 0 * t + 4 * t ^ 2)
      have h := deriv_deriv_mul_at_zero (f := fun _ : ℝ ↦ (-1 / 2 : ℝ)) (g := g)
        contDiffAt_const hsqrt_cd
      simp only [deriv_const', zero_mul, mul_zero, add_zero] at h
      exact h
    rw [hconst2, hmul2, TauCeti.deriv_deriv_sqrt_quadratic_zero (a := 1) (b := 0) (c := 4)
      zero_lt_one]
    norm_num
  have hA00_hess : fderiv ℝ (fderiv ℝ (fun x ↦ A x 0 0)) 0 e₀ e₀ = 0 := by
    have h0 : (fun x ↦ A x 0 0) = fun _ ↦ (0 : ℝ) := by
      ext x; simp [A]
    simp [h0]
  have hA10_grad : fderiv ℝ (fun x ↦ A x 1 0) 0 e₀ = 1 := by
    rw [← slice_deriv (hA_cd 1 0) e₀]
    have hslice : (fun t : ℝ ↦ A ((0 : EuclideanSpace ℝ (Fin 2)) + t • e₀) 1 0) =
        fun t : ℝ ↦ t := by
      ext t
      have h10 : A ((0 : EuclideanSpace ℝ (Fin 2)) + t • e₀) 1 0 =
          ((0 : EuclideanSpace ℝ (Fin 2)) + t • e₀) 0 := by
        simp [A]
      rw [h10, he0_coord t]
    rw [hslice]
    simp
  have hfilter : Finset.univ.filter (fun m : Fin 2 ↦ lam 0 < lam m) = {1} := by
    ext m
    fin_cases m <;> simp [lam]
  refine ⟨hmin_eq, hdiag, hφ_hess, hA00_hess, ?_⟩
  rw [hφ_hess, hA00_hess, hfilter, Finset.sum_singleton, hA10_grad]
  simp [lam]

end Witnesses

end Matrix
