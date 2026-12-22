module

public import PaperLib.Analysis.OperatorSpace.HaagerupTensor.DiscreteSchur
public import Mathlib.Data.Nat.Log
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import PaperLib.Analysis.Matrix.GrothendieckFactorization
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Stability, Algebra Structure, and Separation Witnesses for Discrete Schur Multipliers

Builds on `PaperLib.Analysis.OperatorSpace.HaagerupTensor.DiscreteSchur` to establish the
Banach-algebra axioms, adjoint/transpose/conjugate symmetries, pullback stability, Bochner-integral
averaging, pointwise-limit lower semicontinuity, and the exponential-growth Livshits block-diagonal
separation witness on `ℕ`.

## Main declarations

- **Norm algebra and symmetries (`SchurMultiplier`)**:
  `SchurMultiplier.norm_entry_le_discreteSchurNorm`,
  `SchurMultiplier.isDiscreteSchurMultiplier_zero`, `SchurMultiplier.discreteSchurNorm_zero`,
  `SchurMultiplier.discreteSchurNorm_eq_zero_iff`, `SchurMultiplier.isDiscreteSchurMultiplier_neg`,
  `SchurMultiplier.discreteSchurNorm_neg`, `SchurMultiplier.isDiscreteSchurMultiplier_smul`,
  `SchurMultiplier.discreteSchurNorm_smul`, `SchurMultiplier.isDiscreteSchurMultiplier_add`,
  `SchurMultiplier.discreteSchurNorm_add_le`, `SchurMultiplier.isDiscreteSchurMultiplier_sub`,
  `SchurMultiplier.discreteSchurNorm_sub_le`, `SchurMultiplier.isDiscreteSchurMultiplier_mul`,
  `SchurMultiplier.discreteSchurNorm_mul_le`,
  `SchurMultiplier.isDiscreteSchurMultiplier_transpose`,
  `SchurMultiplier.discreteSchurNorm_transpose`, `SchurMultiplier.isDiscreteSchurMultiplier_conj`,
  `SchurMultiplier.discreteSchurNorm_conj`.
- **Pullbacks, integral averaging, and pointwise limits (`SchurMultiplier`)**:
  `SchurMultiplier.isDiscreteSchurMultiplier_comp`, `SchurMultiplier.discreteSchurNorm_comp_le`,
  `SchurMultiplier.isDiscreteSchurMultiplier_integral`,
  `SchurMultiplier.discreteSchurNorm_integral_le`,
  `SchurMultiplier.isDiscreteSchurMultiplier_integral_of_integrable`,
  `SchurMultiplier.discreteSchurNorm_integral_le_of_integrable`,
  `SchurMultiplier.isDiscreteSchurMultiplier_of_tendsto`,
  `SchurMultiplier.discreteSchurNorm_le_of_tendsto`.
- **Witnesses on `ℕ` (`SchurMultiplier`)**:
  `SchurMultiplier.isDiscreteSchurMultiplier_const_one`,
  `SchurMultiplier.discreteSchurNorm_const_one`, `SchurMultiplier.livshitsCornerPow`,
  `SchurMultiplier.two_div_sqrt_three_pow_le_schurMultiplierNorm_livshitsCornerPow`,
  `SchurMultiplier.livshitsBlockKernel`,
  `SchurMultiplier.not_isDiscreteSchurMultiplier_livshitsBlockKernel`,
  `SchurMultiplier.exists_bounded_entries_not_isDiscreteSchurMultiplier_nat`.

## References

* Aleksei Aleksandrov, Vladimir Peller, *Analytic Schur multipliers*, arXiv:2506.15173 (2025)
  (source licensed under CC0 1.0).
-/

public section

open scoped ENNReal InnerProductSpace Kronecker Matrix Matrix.Norms.L2Operator Topology

namespace SchurMultiplier

/-! ### 1. Norm Axioms, Banach Algebra Structure, and Adjoint Symmetries -/

section NormAndSymmetry

variable {ι κ : Type*}

private noncomputable def discreteSchurSet (Φ : ι → κ → ℂ) : Set ℝ :=
  { r : ℝ | ∃ (T S : lp (fun _ : κ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ι ↦ ℂ) 2),
    ‖T‖ ≤ 1 ∧ (∀ i j, S.matrixEntry i j = Φ i j * T.matrixEntry i j) ∧ r = ‖S‖ }

private lemma discreteSchurSet_nonempty (Φ : ι → κ → ℂ) : (discreteSchurSet Φ).Nonempty :=
  ⟨0, 0, 0, by simp, fun _ _ ↦ by simp, by simp⟩

private noncomputable def opConj
    (T : lp (fun _ : κ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ι ↦ ℂ) 2) :
    lp (fun _ : κ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ι ↦ ℂ) 2 where
  toFun x := star (T (star x))
  map_add' x y := by simp [star_add]
  map_smul' c x := by simp [star_smul]
  cont := continuous_star.comp (T.continuous.comp continuous_star)

private lemma opConj_opConj (T : lp (fun _ : κ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ι ↦ ℂ) 2) :
    opConj (opConj T) = T := by
  ext x; simp [opConj]

private lemma norm_opConj (T : lp (fun _ : κ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ι ↦ ℂ) 2) :
    ‖opConj T‖ = ‖T‖ := by
  have hle (A : lp (fun _ : κ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ι ↦ ℂ) 2) : ‖opConj A‖ ≤ ‖A‖ :=
    ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun x ↦ by
      change ‖star (A (star x))‖ ≤ ‖A‖ * ‖x‖
      rw [norm_star, ← norm_star x]
      exact A.le_opNorm (star x)
  exact le_antisymm (hle T) (by simpa only [opConj_opConj] using hle (opConj T))

private lemma matrixEntry_opConj (T : lp (fun _ : κ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ι ↦ ℂ) 2)
    (i : ι) (j : κ) :
    (opConj T).matrixEntry i j = starRingEnd ℂ (T.matrixEntry i j) := by
  classical
  have hstar_single :
      star (lp.single (E := fun _ : κ ↦ ℂ) 2 j (1 : ℂ)) = lp.single 2 j (1 : ℂ) := by
    ext k; rw [lp.star_apply, lp.single_apply]; by_cases hk : k = j <;> simp [hk]
  rw [ContinuousLinearMap.matrixEntry_eq_apply, ContinuousLinearMap.matrixEntry_eq_apply]
  change (star (T (star (lp.single (E := fun _ : κ ↦ ℂ) 2 j (1 : ℂ))))) i = _
  rw [hstar_single, lp.star_apply, Complex.star_def]

private noncomputable def opTranspose
    (T : lp (fun _ : κ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ι ↦ ℂ) 2) :
    lp (fun _ : ι ↦ ℂ) 2 →L[ℂ] lp (fun _ : κ ↦ ℂ) 2 :=
  opConj T.adjoint

private lemma matrixEntry_opTranspose (T : lp (fun _ : κ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ι ↦ ℂ) 2)
    (j : κ) (i : ι) : (opTranspose T).matrixEntry j i = T.matrixEntry i j := by
  classical
  rw [opTranspose, matrixEntry_opConj, ContinuousLinearMap.matrixEntry_def,
    ContinuousLinearMap.matrixEntry_def, ContinuousLinearMap.adjoint_inner_right,
    inner_conj_symm]

private lemma norm_opTranspose (T : lp (fun _ : κ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ι ↦ ℂ) 2) :
    ‖opTranspose T‖ = ‖T‖ := by
  rw [opTranspose, norm_opConj, ContinuousLinearMap.adjoint.norm_map]

/-- Every entry of a discrete Schur multiplier `Φ` is bounded in modulus by
`discreteSchurNorm Φ`. -/
theorem norm_entry_le_discreteSchurNorm {Φ : ι → κ → ℂ} (hΦ : IsDiscreteSchurMultiplier Φ)
    (i : ι) (j : κ) : ‖Φ i j‖ ≤ discreteSchurNorm Φ := by
  classical
  have hle := ((isDiscreteSchurMultiplier_and_discreteSchurNorm_le_iff Φ
    (discreteSchurNorm_nonneg Φ)).mp ⟨hΦ, le_rfl⟩) {i} {j}
  simpa using (Matrix.norm_entry_le_schurMultiplierNorm
    (Matrix.of fun (a : ({i} : Finset ι)) (b : ({j} : Finset κ)) ↦ Φ a.val b.val)
    ⟨i, Finset.mem_singleton_self i⟩ ⟨j, Finset.mem_singleton_self j⟩).trans hle

/-- The zero kernel is a discrete Schur multiplier. -/
theorem isDiscreteSchurMultiplier_zero : IsDiscreteSchurMultiplier (0 : ι → κ → ℂ) :=
  (isDiscreteSchurMultiplier_def _).mpr fun _ ↦
    (isBoundedMatrix_def _).mpr ⟨0, fun i j ↦ by simp⟩

/-- The zero kernel has discrete Schur multiplier norm `0`. -/
@[simp]
theorem discreteSchurNorm_zero : discreteSchurNorm (0 : ι → κ → ℂ) = 0 := by
  rw [discreteSchurNorm_eq_opNorm isDiscreteSchurMultiplier_zero]
  have hzero : isDiscreteSchurMultiplier_zero (ι := ι) (κ := κ).mulOp = 0 := by
    ext1 T; exact ContinuousLinearMap.ext_of_matrixEntry_eq fun i j ↦ by simp
  rw [hzero, norm_zero]

/-- Definiteness of `discreteSchurNorm` on discrete Schur multipliers:
`discreteSchurNorm Φ = 0` iff `Φ = 0`. -/
@[simp]
theorem discreteSchurNorm_eq_zero_iff {Φ : ι → κ → ℂ} (hΦ : IsDiscreteSchurMultiplier Φ) :
    discreteSchurNorm Φ = 0 ↔ Φ = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ discreteSchurNorm_zero⟩
  funext i j
  exact norm_le_zero_iff.mp (h ▸ norm_entry_le_discreteSchurNorm hΦ i j)

/-- Negation preserves `IsDiscreteSchurMultiplier`. -/
theorem isDiscreteSchurMultiplier_neg {Φ : ι → κ → ℂ} (hΦ : IsDiscreteSchurMultiplier Φ) :
    IsDiscreteSchurMultiplier (-Φ) := (isDiscreteSchurMultiplier_def _).mpr fun T ↦ by
  obtain ⟨S, hS⟩ := (isBoundedMatrix_def _).mp ((isDiscreteSchurMultiplier_def Φ).mp hΦ T)
  exact (isBoundedMatrix_def _).mpr ⟨-S, fun i j ↦ by simp [hS i j]⟩

@[simp]
theorem isDiscreteSchurMultiplier_neg_iff (Φ : ι → κ → ℂ) :
    IsDiscreteSchurMultiplier (-Φ) ↔ IsDiscreteSchurMultiplier Φ :=
  ⟨fun h ↦ by simpa only [neg_neg] using isDiscreteSchurMultiplier_neg h,
    isDiscreteSchurMultiplier_neg⟩

/-- Negation preserves `discreteSchurNorm`. -/
@[simp]
theorem discreteSchurNorm_neg (Φ : ι → κ → ℂ) :
    discreteSchurNorm (-Φ) = discreteSchurNorm Φ := by
  have hset : discreteSchurSet (-Φ) = discreteSchurSet Φ := by
    ext r
    refine ⟨?_, ?_⟩ <;> rintro ⟨T, S, hT, hS, rfl⟩
    · exact ⟨T, -S, hT, fun i j ↦ by simpa [neg_mul] using congrArg Neg.neg (hS i j), by simp⟩
    · exact ⟨T, -S, hT, fun i j ↦ by simp [hS i j], by simp⟩
  rw [discreteSchurNorm_def, discreteSchurNorm_def]
  exact congrArg sSup hset

/-- Scalar multiplication preserves `IsDiscreteSchurMultiplier`. -/
theorem isDiscreteSchurMultiplier_smul (c : ℂ) {Φ : ι → κ → ℂ}
    (hΦ : IsDiscreteSchurMultiplier Φ) :
    IsDiscreteSchurMultiplier (c • Φ) := (isDiscreteSchurMultiplier_def _).mpr fun T ↦ by
  obtain ⟨S, hS⟩ := (isBoundedMatrix_def _).mp ((isDiscreteSchurMultiplier_def Φ).mp hΦ T)
  exact (isBoundedMatrix_def _).mpr ⟨c • S, fun i j ↦ by simp [hS i j, mul_assoc]⟩

/-- Scalar homogeneity of `discreteSchurNorm`. -/
@[simp]
theorem discreteSchurNorm_smul (c : ℂ) (Φ : ι → κ → ℂ) :
    discreteSchurNorm (c • Φ) = ‖c‖ * discreteSchurNorm Φ := by
  by_cases hc : c = 0
  · simp [hc]
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have hmem (r : ℝ) : r ∈ discreteSchurSet (c • Φ) ↔ r / ‖c‖ ∈ discreteSchurSet Φ := by
    constructor
    · rintro ⟨T, S, hT, hS, rfl⟩
      exact ⟨T, c⁻¹ • S, hT, fun i j ↦ by simp [hS i j, ← mul_assoc, hc],
        by rw [norm_smul, norm_inv, div_eq_inv_mul]⟩
    · rintro ⟨T, S, hT, hS, hr⟩
      exact ⟨T, c • S, hT, fun i j ↦ by simp [hS i j, mul_assoc],
        by rw [norm_smul, ← hr, mul_div_cancel₀ _ hc_pos.ne']⟩
  rw [discreteSchurNorm_def, discreteSchurNorm_def]
  change sSup (discreteSchurSet (c • Φ)) = ‖c‖ * sSup (discreteSchurSet Φ)
  by_cases hbdd : BddAbove (discreteSchurSet Φ)
  · have hbdd' : BddAbove (discreteSchurSet (c • Φ)) := by
      obtain ⟨M, hM⟩ := hbdd
      exact ⟨‖c‖ * M, fun r hr ↦ by rw [← div_le_iff₀' hc_pos]; exact hM ((hmem r).mp hr)⟩
    refine le_antisymm ?_ ?_
    · refine csSup_le (discreteSchurSet_nonempty _) fun r hr ↦ ?_
      rw [← div_le_iff₀' hc_pos]; exact le_csSup hbdd ((hmem r).mp hr)
    · rw [← le_div_iff₀' hc_pos]
      refine csSup_le (discreteSchurSet_nonempty _) fun s hs ↦ ?_
      rw [le_div_iff₀' hc_pos]
      exact le_csSup hbdd' ((hmem (‖c‖ * s)).mpr (by simpa [hc_pos.ne'] using hs))
  · have hbdd' : ¬ BddAbove (discreteSchurSet (c • Φ)) := by
      intro ⟨M, hM⟩
      refine hbdd ⟨M / ‖c‖, fun s hs ↦ ?_⟩
      rw [le_div_iff₀' hc_pos]
      exact hM ((hmem (‖c‖ * s)).mpr (by simpa [hc_pos.ne'] using hs))
    rw [Real.sSup_of_not_bddAbove hbdd, Real.sSup_of_not_bddAbove hbdd', mul_zero]

/-- Sum of two discrete Schur multipliers is a discrete Schur multiplier. -/
theorem isDiscreteSchurMultiplier_add {Φ Ψ : ι → κ → ℂ}
    (hΦ : IsDiscreteSchurMultiplier Φ) (hΨ : IsDiscreteSchurMultiplier Ψ) :
    IsDiscreteSchurMultiplier (Φ + Ψ) := (isDiscreteSchurMultiplier_def _).mpr fun T ↦ by
  obtain ⟨S₁, hS₁⟩ := (isBoundedMatrix_def _).mp ((isDiscreteSchurMultiplier_def Φ).mp hΦ T)
  obtain ⟨S₂, hS₂⟩ := (isBoundedMatrix_def _).mp ((isDiscreteSchurMultiplier_def Ψ).mp hΨ T)
  exact (isBoundedMatrix_def _).mpr ⟨S₁ + S₂, fun i j ↦ by simp [hS₁ i j, hS₂ i j, add_mul]⟩

/-- Triangle inequality for `discreteSchurNorm` on discrete Schur multipliers. -/
theorem discreteSchurNorm_add_le {Φ Ψ : ι → κ → ℂ}
    (hΦ : IsDiscreteSchurMultiplier Φ) (hΨ : IsDiscreteSchurMultiplier Ψ) :
    discreteSchurNorm (Φ + Ψ) ≤ discreteSchurNorm Φ + discreteSchurNorm Ψ := by
  have hadd := isDiscreteSchurMultiplier_add hΦ hΨ
  rw [discreteSchurNorm_eq_opNorm hadd, discreteSchurNorm_eq_opNorm hΦ,
    discreteSchurNorm_eq_opNorm hΨ]
  have hop : hadd.mulOp = hΦ.mulOp + hΨ.mulOp := by
    ext1 T; exact ContinuousLinearMap.ext_of_matrixEntry_eq fun i j ↦ by simp [add_mul]
  rw [hop]
  exact norm_add_le hΦ.mulOp hΨ.mulOp

/-- Difference of two discrete Schur multipliers is a discrete Schur multiplier. -/
theorem isDiscreteSchurMultiplier_sub {Φ Ψ : ι → κ → ℂ}
    (hΦ : IsDiscreteSchurMultiplier Φ) (hΨ : IsDiscreteSchurMultiplier Ψ) :
    IsDiscreteSchurMultiplier (Φ - Ψ) := by
  simpa only [sub_eq_add_neg] using
    isDiscreteSchurMultiplier_add hΦ (isDiscreteSchurMultiplier_neg hΨ)

/-- Triangle inequality for the difference of two discrete Schur multipliers. -/
theorem discreteSchurNorm_sub_le {Φ Ψ : ι → κ → ℂ}
    (hΦ : IsDiscreteSchurMultiplier Φ) (hΨ : IsDiscreteSchurMultiplier Ψ) :
    discreteSchurNorm (Φ - Ψ) ≤ discreteSchurNorm Φ + discreteSchurNorm Ψ := by
  simpa only [sub_eq_add_neg, discreteSchurNorm_neg] using
    discreteSchurNorm_add_le hΦ (isDiscreteSchurMultiplier_neg hΨ)

/-- Entrywise (Hadamard) product of two discrete Schur multipliers is a discrete Schur
multiplier. -/
theorem isDiscreteSchurMultiplier_mul {Φ Ψ : ι → κ → ℂ}
    (hΦ : IsDiscreteSchurMultiplier Φ) (hΨ : IsDiscreteSchurMultiplier Ψ) :
    IsDiscreteSchurMultiplier (Φ * Ψ) := (isDiscreteSchurMultiplier_def _).mpr fun T ↦ by
  obtain ⟨S₁, hS₁⟩ := (isBoundedMatrix_def _).mp ((isDiscreteSchurMultiplier_def Ψ).mp hΨ T)
  obtain ⟨S₂, hS₂⟩ := (isBoundedMatrix_def _).mp ((isDiscreteSchurMultiplier_def Φ).mp hΦ S₁)
  exact (isBoundedMatrix_def _).mpr ⟨S₂, fun i j ↦ by simp [hS₂ i j, hS₁ i j, mul_assoc]⟩

/-- Banach-algebra submultiplicativity of `discreteSchurNorm` under entrywise multiplication on
discrete Schur multipliers. -/
theorem discreteSchurNorm_mul_le {Φ Ψ : ι → κ → ℂ}
    (hΦ : IsDiscreteSchurMultiplier Φ) (hΨ : IsDiscreteSchurMultiplier Ψ) :
    discreteSchurNorm (Φ * Ψ) ≤ discreteSchurNorm Φ * discreteSchurNorm Ψ := by
  have hmul := isDiscreteSchurMultiplier_mul hΦ hΨ
  rw [discreteSchurNorm_eq_opNorm hmul, discreteSchurNorm_eq_opNorm hΦ,
    discreteSchurNorm_eq_opNorm hΨ]
  have hop : hmul.mulOp = hΦ.mulOp.comp hΨ.mulOp := by
    ext1 T; exact ContinuousLinearMap.ext_of_matrixEntry_eq fun i j ↦ by simp [mul_assoc]
  rw [hop]
  exact ContinuousLinearMap.opNorm_comp_le _ _

/-- Transposition preserves `IsDiscreteSchurMultiplier`. -/
theorem isDiscreteSchurMultiplier_transpose {Φ : ι → κ → ℂ}
    (hΦ : IsDiscreteSchurMultiplier Φ) :
    IsDiscreteSchurMultiplier (fun j i ↦ Φ i j) := (isDiscreteSchurMultiplier_def _).mpr fun T ↦ by
  obtain ⟨S, hS⟩ :=
    (isBoundedMatrix_def _).mp ((isDiscreteSchurMultiplier_def Φ).mp hΦ (opTranspose T))
  exact (isBoundedMatrix_def _).mpr
    ⟨opTranspose S, fun j i ↦ by simpa [matrixEntry_opTranspose] using hS i j⟩

theorem isDiscreteSchurMultiplier_transpose_iff (Φ : ι → κ → ℂ) :
    IsDiscreteSchurMultiplier (fun j i ↦ Φ i j) ↔ IsDiscreteSchurMultiplier Φ :=
  ⟨fun h ↦ isDiscreteSchurMultiplier_transpose h, isDiscreteSchurMultiplier_transpose⟩

/-- Transposition preserves `discreteSchurNorm`. -/
theorem discreteSchurNorm_transpose (Φ : ι → κ → ℂ) :
    discreteSchurNorm (fun j i ↦ Φ i j) = discreteSchurNorm Φ := by
  have hset : discreteSchurSet (fun j i ↦ Φ i j) = discreteSchurSet Φ := by
    ext r
    refine ⟨?_, ?_⟩ <;> rintro ⟨T, S, hT, hS, rfl⟩
    · exact ⟨opTranspose T, opTranspose S, by rwa [norm_opTranspose],
        fun i j ↦ by simpa [matrixEntry_opTranspose] using hS j i, (norm_opTranspose S).symm⟩
    · exact ⟨opTranspose T, opTranspose S, by rwa [norm_opTranspose],
        fun j i ↦ by simpa [matrixEntry_opTranspose] using hS i j, (norm_opTranspose S).symm⟩
  rw [discreteSchurNorm_def, discreteSchurNorm_def]
  exact congrArg sSup hset

/-- Entrywise complex conjugation preserves `IsDiscreteSchurMultiplier`. -/
theorem isDiscreteSchurMultiplier_conj {Φ : ι → κ → ℂ}
    (hΦ : IsDiscreteSchurMultiplier Φ) :
    IsDiscreteSchurMultiplier (fun i j ↦ starRingEnd ℂ (Φ i j)) :=
  (isDiscreteSchurMultiplier_def _).mpr fun T ↦ by
    obtain ⟨S, hS⟩ :=
      (isBoundedMatrix_def _).mp ((isDiscreteSchurMultiplier_def Φ).mp hΦ (opConj T))
    exact (isBoundedMatrix_def _).mpr ⟨opConj S, fun i j ↦ by
      have h := congrArg (starRingEnd ℂ) (hS i j); simpa [matrixEntry_opConj] using h⟩

@[simp]
theorem isDiscreteSchurMultiplier_conj_iff (Φ : ι → κ → ℂ) :
    IsDiscreteSchurMultiplier (fun i j ↦ starRingEnd ℂ (Φ i j)) ↔ IsDiscreteSchurMultiplier Φ :=
  ⟨fun h ↦ by simpa only [starRingEnd_self_apply] using isDiscreteSchurMultiplier_conj h,
    isDiscreteSchurMultiplier_conj⟩

/-- Entrywise complex conjugation preserves `discreteSchurNorm`. -/
@[simp]
theorem discreteSchurNorm_conj (Φ : ι → κ → ℂ) :
    discreteSchurNorm (fun i j ↦ starRingEnd ℂ (Φ i j)) = discreteSchurNorm Φ := by
  have hset : discreteSchurSet (fun i j ↦ starRingEnd ℂ (Φ i j)) = discreteSchurSet Φ := by
    ext r
    refine ⟨?_, ?_⟩ <;> rintro ⟨T, S, hT, hS, rfl⟩ <;>
      exact ⟨opConj T, opConj S, by rwa [norm_opConj],
        fun i j ↦ by
          have h := congrArg (starRingEnd ℂ) (hS i j); simpa [matrixEntry_opConj] using h,
        (norm_opConj S).symm⟩
  rw [discreteSchurNorm_def, discreteSchurNorm_def]
  exact congrArg sSup hset

end NormAndSymmetry

/-! ### 2. Pullbacks, Integral Averaging, and Pointwise Limits -/

section PullbackIntegralLimit

variable {ι κ : Type*}

private lemma submatrix_schurMultiplierNorm_le [DecidableEq κ] {Φ : ι → κ → ℂ} {C : ℝ}
    (hΦ : IsDiscreteSchurMultiplier Φ) (hle : discreteSchurNorm Φ ≤ C)
    (s : Finset ι) (t : Finset κ) :
    (Matrix.of fun (i : s) (j : t) ↦ Φ i.val j.val).schurMultiplierNorm ≤ C :=
  ((isDiscreteSchurMultiplier_and_discreteSchurNorm_le_iff Φ
    ((discreteSchurNorm_nonneg Φ).trans hle)).mp ⟨hΦ, hle⟩) s t

private lemma isDiscreteSchurMultiplier_and_norm_le_comp {ι' κ' : Type*} {Φ : ι → κ → ℂ}
    (hΦ : IsDiscreteSchurMultiplier Φ) (f : ι' → ι) (g : κ' → κ) :
    IsDiscreteSchurMultiplier (fun i' j' ↦ Φ (f i') (g j')) ∧
      discreteSchurNorm (fun i' j' ↦ Φ (f i') (g j')) ≤ discreteSchurNorm Φ := by
  classical
  refine (isDiscreteSchurMultiplier_and_discreteSchurNorm_le_iff
    (fun i' j' ↦ Φ (f i') (g j')) (discreteSchurNorm_nonneg Φ)).mpr fun s' t' ↦ ?_
  let f' : s' → s'.image f := fun i' ↦ ⟨f i'.val, Finset.mem_image_of_mem f i'.property⟩
  let g' : t' → t'.image g := fun j' ↦ ⟨g j'.val, Finset.mem_image_of_mem g j'.property⟩
  have hsub : Matrix.of (fun (i' : s') (j' : t') ↦ Φ (f i'.val) (g j'.val)) =
      (Matrix.of fun (i : s'.image f) (j : t'.image g) ↦ Φ i.val j.val).submatrix f' g' := by
    ext i' j'; rfl
  rw [hsub]
  exact (Matrix.schurMultiplierNorm_submatrix_le _ f' g').trans
    (submatrix_schurMultiplierNorm_le hΦ le_rfl (s'.image f) (t'.image g))

/-- **Pullback / compression stability**: for arbitrary index maps `f : ι' → ι` and `g : κ' → κ`
(not necessarily injective), pulling back a discrete Schur multiplier yields a discrete Schur
multiplier. -/
theorem isDiscreteSchurMultiplier_comp {ι' κ' : Type*} {Φ : ι → κ → ℂ}
    (hΦ : IsDiscreteSchurMultiplier Φ) (f : ι' → ι) (g : κ' → κ) :
    IsDiscreteSchurMultiplier (fun i' j' ↦ Φ (f i') (g j')) :=
  (isDiscreteSchurMultiplier_and_norm_le_comp hΦ f g).1

/-- **Pullback contraction monotonicity**: for arbitrary index maps `f : ι' → ι` and `g : κ' → κ`
and `hΦ : IsDiscreteSchurMultiplier Φ`,
`discreteSchurNorm (fun i' j' ↦ Φ (f i') (g j')) ≤ discreteSchurNorm Φ`. -/
theorem discreteSchurNorm_comp_le {ι' κ' : Type*} {Φ : ι → κ → ℂ}
    (hΦ : IsDiscreteSchurMultiplier Φ) (f : ι' → ι) (g : κ' → κ) :
    discreteSchurNorm (fun i' j' ↦ Φ (f i') (g j')) ≤ discreteSchurNorm Φ :=
  (isDiscreteSchurMultiplier_and_norm_le_comp hΦ f g).2

private lemma isDiscreteSchurMultiplier_and_norm_le_integral_of_bound
    {ω : Type*} [MeasurableSpace ω] {μ : MeasureTheory.Measure ω}
    {K : ω → ι → κ → ℂ} {g : ω → ℝ}
    (hg_int : MeasureTheory.Integrable g μ)
    (hK_meas : ∀ i j, MeasureTheory.AEStronglyMeasurable (fun x ↦ K x i j) μ)
    (hK_mult : ∀ᵐ x ∂μ, IsDiscreteSchurMultiplier (K x))
    (hK_le : ∀ᵐ x ∂μ, discreteSchurNorm (K x) ≤ g x) :
    IsDiscreteSchurMultiplier (fun i j ↦ ∫ x, K x i j ∂μ) ∧
      discreteSchurNorm (fun i j ↦ ∫ x, K x i j ∂μ) ≤ ∫ x, g x ∂μ := by
  classical
  have hg_int_nonneg : 0 ≤ ∫ x, g x ∂μ :=
    MeasureTheory.integral_nonneg_of_ae
      (hK_le.mono fun x hx ↦ (discreteSchurNorm_nonneg (K x)).trans hx)
  have hK_entry_int (i : ι) (j : κ) : MeasureTheory.Integrable (fun x ↦ K x i j) μ :=
    hg_int.mono' (hK_meas i j)
      (by filter_upwards [hK_mult, hK_le] with x hx_m hx_l
          exact (norm_entry_le_discreteSchurNorm hx_m i j).trans hx_l)
  refine (isDiscreteSchurMultiplier_and_discreteSchurNorm_le_iff
    (fun i j ↦ ∫ x, K x i j ∂μ) hg_int_nonneg).mpr fun s t ↦ ?_
  refine (Matrix.schurMultiplierNorm_le_iff _).mpr fun B hB ↦ ?_
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hg_int_nonneg fun y ↦ ?_
  let w (i : s) (j : t) (x : ω) : EuclideanSpace ℂ s :=
    (K x i.val j.val * (B i j * y.ofLp j)) • PiLp.single 2 i (1 : ℂ)
  let v : ω → EuclideanSpace ℂ s := fun x ↦ ∑ i : s, ∑ j : t, w i j x
  have hv_eq (x : ω) :
      v x = ((Matrix.of fun (i : s) (j : t) ↦ K x i.val j.val) ⊙ B).toEuclideanLin y := by
    ext i
    simp only [v, w, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
      PiLp.ofLp_single, smul_eq_mul, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Matrix.hadamard_apply, Matrix.of_apply, WithLp.ofLp_toLp]
    rw [Finset.sum_eq_single i]
    · simp only [Pi.single_eq_same, mul_one]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    · intro i' _ hi'; exact Finset.sum_eq_zero fun j _ ↦ by rw [Pi.single_eq_of_ne hi'.symm]; simp
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hterm_int (i : s) (j : t) : MeasureTheory.Integrable (w i j) μ :=
    ((hK_entry_int i.val j.val).mul_const (B i j * y.ofLp j)).smul_const _
  have hsum_int (i : s) : MeasureTheory.Integrable (fun x ↦ ∑ j : t, w i j x) μ :=
    MeasureTheory.integrable_finsetSum Finset.univ fun j _ ↦ hterm_int i j
  have hv_int : MeasureTheory.Integrable v μ :=
    MeasureTheory.integrable_finsetSum Finset.univ fun i _ ↦ hsum_int i
  have hv_int_eq :
      ∫ x, v x ∂μ =
        ((Matrix.of fun (i : s) (j : t) ↦ ∫ x, K x i.val j.val ∂μ) ⊙ B).toEuclideanLin y := by
    have hint_sum : ∫ x, v x ∂μ =
        ∑ i : s, ∑ j : t, (∫ x, K x i.val j.val * (B i j * y.ofLp j) ∂μ) •
          (PiLp.single 2 i (1 : ℂ) : EuclideanSpace ℂ s) := by
      calc
        ∫ x, v x ∂μ = ∑ i : s, ∫ x, ∑ j : t, w i j x ∂μ :=
          MeasureTheory.integral_finsetSum Finset.univ fun i _ ↦ hsum_int i
        _ = ∑ i : s, ∑ j : t, ∫ x, w i j x ∂μ :=
          Finset.sum_congr rfl fun i _ ↦
            MeasureTheory.integral_finsetSum Finset.univ fun j _ ↦ hterm_int i j
        _ = ∑ i : s, ∑ j : t, (∫ x, K x i.val j.val * (B i j * y.ofLp j) ∂μ) •
              (PiLp.single 2 i (1 : ℂ) : EuclideanSpace ℂ s) :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
            _root_.integral_smul_const _ _
    ext i
    rw [hint_sum]
    simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
      PiLp.ofLp_single, smul_eq_mul, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Matrix.hadamard_apply, Matrix.of_apply, WithLp.ofLp_toLp]
    rw [Finset.sum_eq_single i]
    · simp only [Pi.single_eq_same, mul_one]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [MeasureTheory.integral_mul_const, mul_assoc]
    · intro i' _ hi'; exact Finset.sum_eq_zero fun j _ ↦ by rw [Pi.single_eq_of_ne hi'.symm]; simp
    · intro hi; exact absurd (Finset.mem_univ i) hi
  change ‖((Matrix.of fun (i : s) (j : t) ↦ ∫ x, K x i.val j.val ∂μ) ⊙ B).toEuclideanLin y‖ ≤
    (∫ x, g x ∂μ) * ‖y‖
  rw [← hv_int_eq, ← MeasureTheory.integral_mul_const]
  refine (MeasureTheory.norm_integral_le_integral_norm v).trans ?_
  refine MeasureTheory.integral_mono_ae hv_int.norm (hg_int.mul_const ‖y‖) ?_
  filter_upwards [hK_mult, hK_le] with x hx_mult hx_le
  rw [hv_eq x]
  calc
    ‖((Matrix.of fun (i : s) (j : t) ↦ K x i.val j.val) ⊙ B).toEuclideanLin y‖
      ≤ ‖(Matrix.of fun (i : s) (j : t) ↦ K x i.val j.val) ⊙ B‖ * ‖y‖ :=
        Matrix.l2_opNorm_mulVec _ y
    _ ≤ (Matrix.of fun (i : s) (j : t) ↦ K x i.val j.val).schurMultiplierNorm * ‖y‖ :=
        mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_hadamard_le_schurMultiplierNorm hB)
          (norm_nonneg y)
    _ ≤ g x * ‖y‖ :=
        mul_le_mul_of_nonneg_right (submatrix_schurMultiplierNorm_le hx_mult hx_le s t)
          (norm_nonneg y)

/-- **Integral averaging stability** on a finite measure space: if `K : ω → ι → κ → ℂ` has
measurable entries, each `K x` is a discrete Schur multiplier with `discreteSchurNorm (K x) ≤ C`,
then the Bochner-averaged kernel `fun i j ↦ ∫ x, K x i j ∂μ` is a discrete Schur multiplier. -/
theorem isDiscreteSchurMultiplier_integral {ω : Type*} [MeasurableSpace ω]
    {μ : MeasureTheory.Measure ω} [MeasureTheory.IsFiniteMeasure μ]
    (K : ω → ι → κ → ℂ) {C : ℝ}
    (hK_meas : ∀ i j, MeasureTheory.AEStronglyMeasurable (fun x ↦ K x i j) μ)
    (hK_mult : ∀ x, IsDiscreteSchurMultiplier (K x))
    (hK_le : ∀ x, discreteSchurNorm (K x) ≤ C) :
    IsDiscreteSchurMultiplier (fun i j ↦ ∫ x, K x i j ∂μ) :=
  (isDiscreteSchurMultiplier_and_norm_le_integral_of_bound (MeasureTheory.integrable_const C)
    hK_meas (Filter.Eventually.of_forall hK_mult) (Filter.Eventually.of_forall hK_le)).1

/-- **Integral averaging norm bound** on a finite measure space: under uniform bound
`discreteSchurNorm (K x) ≤ C`,
`discreteSchurNorm (fun i j ↦ ∫ x, K x i j ∂μ) ≤ μ.real Set.univ * C`. -/
theorem discreteSchurNorm_integral_le {ω : Type*} [MeasurableSpace ω]
    {μ : MeasureTheory.Measure ω} [MeasureTheory.IsFiniteMeasure μ]
    (K : ω → ι → κ → ℂ) {C : ℝ}
    (hK_meas : ∀ i j, MeasureTheory.AEStronglyMeasurable (fun x ↦ K x i j) μ)
    (hK_mult : ∀ x, IsDiscreteSchurMultiplier (K x))
    (hK_le : ∀ x, discreteSchurNorm (K x) ≤ C) :
    discreteSchurNorm (fun i j ↦ ∫ x, K x i j ∂μ) ≤ μ.real Set.univ * C := by
  have hle := (isDiscreteSchurMultiplier_and_norm_le_integral_of_bound
    (MeasureTheory.integrable_const C) hK_meas (Filter.Eventually.of_forall hK_mult)
    (Filter.Eventually.of_forall hK_le)).2
  simpa only [MeasureTheory.integral_const, smul_eq_mul] using hle

/-- **Integral averaging stability (integrable norm bound)**: if `discreteSchurNorm (K ·)` is
integrable with respect to `μ` and each `K x` is a discrete Schur multiplier, then the
averaged kernel is a discrete Schur multiplier. -/
theorem isDiscreteSchurMultiplier_integral_of_integrable {ω : Type*} [MeasurableSpace ω]
    {μ : MeasureTheory.Measure ω} (K : ω → ι → κ → ℂ)
    (hK_meas : ∀ i j, MeasureTheory.AEStronglyMeasurable (fun x ↦ K x i j) μ)
    (hK_mult : ∀ x, IsDiscreteSchurMultiplier (K x))
    (hK_int : MeasureTheory.Integrable (fun x ↦ discreteSchurNorm (K x)) μ) :
    IsDiscreteSchurMultiplier (fun i j ↦ ∫ x, K x i j ∂μ) :=
  (isDiscreteSchurMultiplier_and_norm_le_integral_of_bound hK_int hK_meas
    (Filter.Eventually.of_forall hK_mult) (Filter.Eventually.of_forall fun _ ↦ le_rfl)).1

/-- **Integral averaging norm inequality (integrable norm bound)**:
`discreteSchurNorm (fun i j ↦ ∫ x, K x i j ∂μ) ≤ ∫ x, discreteSchurNorm (K x) ∂μ`. -/
theorem discreteSchurNorm_integral_le_of_integrable {ω : Type*} [MeasurableSpace ω]
    {μ : MeasureTheory.Measure ω} (K : ω → ι → κ → ℂ)
    (hK_meas : ∀ i j, MeasureTheory.AEStronglyMeasurable (fun x ↦ K x i j) μ)
    (hK_mult : ∀ x, IsDiscreteSchurMultiplier (K x))
    (hK_int : MeasureTheory.Integrable (fun x ↦ discreteSchurNorm (K x)) μ) :
    discreteSchurNorm (fun i j ↦ ∫ x, K x i j ∂μ) ≤ ∫ x, discreteSchurNorm (K x) ∂μ :=
  (isDiscreteSchurMultiplier_and_norm_le_integral_of_bound hK_int hK_meas
    (Filter.Eventually.of_forall hK_mult) (Filter.Eventually.of_forall fun _ ↦ le_rfl)).2

private lemma isDiscreteSchurMultiplier_and_norm_le_of_tendsto {α : Type*} {l : Filter α}
    [l.NeBot] {K : α → ι → κ → ℂ} {Φ : ι → κ → ℂ} {C : ℝ}
    (hK_mult : ∀ᶠ a in l, IsDiscreteSchurMultiplier (K a))
    (hK_le : ∀ᶠ a in l, discreteSchurNorm (K a) ≤ C)
    (h_tend : ∀ i j, Filter.Tendsto (fun a ↦ K a i j) l (𝓝 (Φ i j))) :
    IsDiscreteSchurMultiplier Φ ∧ discreteSchurNorm Φ ≤ C := by
  classical
  obtain ⟨a₀, _, ha₀_le⟩ := (hK_mult.and hK_le).exists
  have hC : 0 ≤ C := (discreteSchurNorm_nonneg (K a₀)).trans ha₀_le
  refine (isDiscreteSchurMultiplier_and_discreteSchurNorm_le_iff Φ hC).mpr fun s t ↦ ?_
  refine (Matrix.schurMultiplierNorm_le_iff _).mpr fun B hB ↦ ?_
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun y ↦ ?_
  let v : α → EuclideanSpace ℂ s := fun a ↦
    ((Matrix.of fun (i : s) (j : t) ↦ K a i.val j.val) ⊙ B).toEuclideanLin y
  let vΦ : EuclideanSpace ℂ s :=
    ((Matrix.of fun (i : s) (j : t) ↦ Φ i.val j.val) ⊙ B).toEuclideanLin y
  have hv_tend : Filter.Tendsto v l (𝓝 vΦ) := by
    have hcoord : Filter.Tendsto (fun a ↦ WithLp.ofLp (v a)) l (𝓝 (WithLp.ofLp vΦ)) := by
      refine tendsto_pi_nhds.mpr fun i ↦ ?_
      simp only [v, vΦ, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.hadamard_apply,
        Matrix.of_apply, WithLp.ofLp_toLp]
      exact tendsto_finsetSum Finset.univ fun j _ ↦
        ((h_tend i.val j.val).mul_const (B i j)).mul_const (y.ofLp j)
    exact (PiLp.continuous_toLp 2 (fun _ : s ↦ ℂ)).continuousAt.tendsto.comp hcoord
  have hv_ev : ∀ᶠ a in l, ‖v a‖ ≤ C * ‖y‖ := by
    filter_upwards [hK_mult, hK_le] with a ha_mult ha_le
    calc
      ‖v a‖ ≤ ‖(Matrix.of fun (i : s) (j : t) ↦ K a i.val j.val) ⊙ B‖ * ‖y‖ :=
        Matrix.l2_opNorm_mulVec _ y
      _ ≤ (Matrix.of fun (i : s) (j : t) ↦ K a i.val j.val).schurMultiplierNorm * ‖y‖ :=
        mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_hadamard_le_schurMultiplierNorm hB)
          (norm_nonneg y)
      _ ≤ C * ‖y‖ :=
        mul_le_mul_of_nonneg_right (submatrix_schurMultiplierNorm_le ha_mult ha_le s t)
          (norm_nonneg y)
  exact le_of_tendsto hv_tend.norm hv_ev

/-- **Pointwise limit stability**: along a nontrivial filter `l`, if `K a` is eventually a discrete
Schur multiplier with `discreteSchurNorm (K a) ≤ C` and `K a i j → Φ i j` entrywise, then `Φ` is a
discrete Schur multiplier. -/
theorem isDiscreteSchurMultiplier_of_tendsto {α : Type*} {l : Filter α} [l.NeBot]
    {K : α → ι → κ → ℂ} {Φ : ι → κ → ℂ} {C : ℝ}
    (hK_mult : ∀ᶠ a in l, IsDiscreteSchurMultiplier (K a))
    (hK_le : ∀ᶠ a in l, discreteSchurNorm (K a) ≤ C)
    (h_tend : ∀ i j, Filter.Tendsto (fun a ↦ K a i j) l (𝓝 (Φ i j))) :
    IsDiscreteSchurMultiplier Φ :=
  (isDiscreteSchurMultiplier_and_norm_le_of_tendsto hK_mult hK_le h_tend).1

/-- **Pointwise limit lower semicontinuity**: along a nontrivial filter `l`, if `K a` is eventually
a discrete Schur multiplier with `discreteSchurNorm (K a) ≤ C` and `K a i j → Φ i j` entrywise,
then `discreteSchurNorm Φ ≤ C`. -/
theorem discreteSchurNorm_le_of_tendsto {α : Type*} {l : Filter α} [l.NeBot]
    {K : α → ι → κ → ℂ} {Φ : ι → κ → ℂ} {C : ℝ}
    (hK_mult : ∀ᶠ a in l, IsDiscreteSchurMultiplier (K a))
    (hK_le : ∀ᶠ a in l, discreteSchurNorm (K a) ≤ C)
    (h_tend : ∀ i j, Filter.Tendsto (fun a ↦ K a i j) l (𝓝 (Φ i j))) :
    discreteSchurNorm Φ ≤ C :=
  (isDiscreteSchurMultiplier_and_norm_le_of_tendsto hK_mult hK_le h_tend).2

end PullbackIntegralLimit

/-! ### 3. Positive and Negative Separation Witnesses on `ℕ` -/

section Witnesses

/-- The all-ones kernel is a discrete Schur multiplier on arbitrary index types `ι` and `κ`. -/
theorem isDiscreteSchurMultiplier_const_one {ι κ : Type*} :
    IsDiscreteSchurMultiplier (fun (_ : ι) (_ : κ) ↦ (1 : ℂ)) :=
  (isDiscreteSchurMultiplier_def _).mpr fun T ↦
    (isBoundedMatrix_def _).mpr ⟨T, fun i j ↦ by simp⟩

/-- The all-ones kernel has discrete Schur multiplier norm at most `1`. -/
theorem discreteSchurNorm_const_one_le {ι κ : Type*} :
    discreteSchurNorm (fun (_ : ι) (_ : κ) ↦ (1 : ℂ)) ≤ 1 := by
  rw [discreteSchurNorm_eq_opNorm isDiscreteSchurMultiplier_const_one]
  have hid : isDiscreteSchurMultiplier_const_one (ι := ι) (κ := κ).mulOp =
      ContinuousLinearMap.id ℂ _ := by
    ext1 T; exact ContinuousLinearMap.ext_of_matrixEntry_eq fun i j ↦ by simp
  rw [hid]
  exact ContinuousLinearMap.norm_id_le

/-- On nonempty index types `ι` and `κ` (including `ℕ`), the all-ones kernel has discrete Schur
multiplier norm equal to `1`. -/
theorem discreteSchurNorm_const_one {ι κ : Type*} [Nonempty ι] [Nonempty κ] :
    discreteSchurNorm (fun (_ : ι) (_ : κ) ↦ (1 : ℂ)) = 1 := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  obtain ⟨j₀⟩ := ‹Nonempty κ›
  refine le_antisymm discreteSchurNorm_const_one_le ?_
  have h := norm_entry_le_discreteSchurNorm
    (isDiscreteSchurMultiplier_const_one (ι := ι) (κ := κ)) i₀ j₀
  simpa only [norm_one] using h

/-- The `m`-th Kronecker power $L_2^{\otimes m}$ of the $2 \times 2$ Livshits corner matrix,
indexed by `Fin (2 ^ m)`. -/
def livshitsCornerPow : ∀ m : ℕ, Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ
  | 0 => 1
  | m + 1 =>
      let L₂ : Matrix (Fin 2) (Fin 2) ℂ :=
        Matrix.of fun a b ↦ if a = 0 ∧ b = 1 then 0 else 1
      let e := (finProdFinEquiv.trans (finCongr (pow_succ 2 m).symm)).symm
      (livshitsCornerPow m ⊗ₖ L₂).submatrix e e

private def matKronPow (B : Matrix (Fin 2) (Fin 2) ℂ) :
    ∀ m : ℕ, Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ
  | 0 => 1
  | m + 1 =>
      let e := (finProdFinEquiv.trans (finCongr (pow_succ 2 m).symm)).symm
      (matKronPow B m ⊗ₖ B).submatrix e e

private lemma l2_opNorm_submatrix_equiv_le {p q p' q' : Type*} [Fintype p] [Fintype q]
    [DecidableEq q] [Fintype p'] [Fintype q'] [DecidableEq q']
    (f₁ : p' ≃ p) (f₂ : q' ≃ q) (M : Matrix p q ℂ) :
    ‖M.submatrix f₁ f₂‖ ≤ ‖M‖ := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg M) fun y ↦ ?_
  let y' : EuclideanSpace ℂ q := WithLp.toLp 2 (fun j ↦ y.ofLp (f₂.symm j))
  have hy' : ‖y'‖ = ‖y‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    exact f₂.symm.sum_comp fun j' ↦ ‖y.ofLp j'‖ ^ 2
  have hact : ‖(M.submatrix f₁ f₂).toEuclideanLin y‖ = ‖M.toEuclideanLin y'‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, ← f₁.sum_comp]
    refine Finset.sum_congr rfl fun i' _ ↦ congrArg (fun z : ℂ ↦ ‖z‖ ^ 2) ?_
    simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, y',
      WithLp.ofLp_toLp]
    rw [← f₂.sum_comp]
    exact Finset.sum_congr rfl fun j' _ ↦ by simp
  change ‖(M.submatrix f₁ f₂).toEuclideanLin y‖ ≤ ‖M‖ * ‖y‖
  rw [hact, ← hy']
  exact M.l2_opNorm_mulVec y'

private lemma l2_opNorm_submatrix_equiv {m n m' n' : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] [Fintype m'] [Fintype n'] [DecidableEq n']
    (e₁ : m' ≃ m) (e₂ : n' ≃ n) (A : Matrix m n ℂ) :
    ‖A.submatrix e₁ e₂‖ = ‖A‖ := by
  refine le_antisymm (l2_opNorm_submatrix_equiv_le e₁ e₂ A) ?_
  have hcomp : (A.submatrix e₁ e₂).submatrix e₁.symm e₂.symm = A := by ext i j; simp
  simpa only [hcomp] using l2_opNorm_submatrix_equiv_le e₁.symm e₂.symm (A.submatrix e₁ e₂)

private lemma l2_opNorm_matKronPow (B : Matrix (Fin 2) (Fin 2) ℂ) (m : ℕ) :
    ‖matKronPow B m‖ = ‖B‖ ^ m := by
  induction m with
  | zero =>
    change ‖(1 : Matrix (Fin (2 ^ 0)) (Fin (2 ^ 0)) ℂ)‖ = 1
    refine le_antisymm Matrix.l2_opNorm_one_le ?_
    let z : Fin (2 ^ 0) := ⟨0, Nat.two_pow_pos 0⟩
    simpa only [Matrix.one_apply_eq, norm_one] using
      Matrix.norm_apply_le_l2_opNorm (1 : Matrix (Fin (2 ^ 0)) (Fin (2 ^ 0)) ℂ) z z
  | succ m ih =>
    rw [matKronPow, l2_opNorm_submatrix_equiv _ _ (matKronPow B m ⊗ₖ B),
      Matrix.l2_opNorm_kronecker, ih, pow_succ]

private lemma livshitsCornerPow_hadamard_matKronPow (B : Matrix (Fin 2) (Fin 2) ℂ) (m : ℕ) :
    livshitsCornerPow m ⊙ matKronPow B m =
      matKronPow ((Matrix.of fun (a b : Fin 2) ↦
        if a = 0 ∧ b = 1 then (0 : ℂ) else 1) ⊙ B) m := by
  induction m with
  | zero =>
    ext i j
    by_cases hij : i = j <;> simp [livshitsCornerPow, matKronPow, Matrix.one_apply, hij]
  | succ m ih =>
    ext i j
    simp only [livshitsCornerPow, matKronPow, Matrix.hadamard_apply, Matrix.submatrix_apply,
      Matrix.kroneckerMap_apply]
    let e := (finProdFinEquiv.trans (finCongr (pow_succ 2 m).symm)).symm
    have hih := congrFun (congrFun ih (e i).1) (e j).1
    simp only [Matrix.hadamard_apply] at hih
    change livshitsCornerPow m (e i).1 (e j).1 *
        (if (e i).2 = 0 ∧ (e j).2 = 1 then (0 : ℂ) else 1) *
        (matKronPow B m (e i).1 (e j).1 * B (e i).2 (e j).2) =
      matKronPow ((Matrix.of fun (a b : Fin 2) ↦
        if a = 0 ∧ b = 1 then (0 : ℂ) else 1) ⊙ B) m (e i).1 (e j).1 *
        ((if (e i).2 = 0 ∧ (e j).2 = 1 then (0 : ℂ) else 1) * B (e i).2 (e j).2)
    rw [← hih]
    ring

/-- Exponential Schur-norm growth of `livshitsCornerPow m`:
`(2 / Real.sqrt 3) ^ m ≤ (livshitsCornerPow m).schurMultiplierNorm`. -/
theorem two_div_sqrt_three_pow_le_schurMultiplierNorm_livshitsCornerPow (m : ℕ) :
    (2 / Real.sqrt 3) ^ m ≤ (livshitsCornerPow m).schurMultiplierNorm := by
  let L₂ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun a b ↦ if a = 0 ∧ b = 1 then 0 else 1
  have hL₂_norm : L₂.schurMultiplierNorm = 2 / Real.sqrt 3 := by
    refine Eq.trans ?_ (Matrix.schurMultiplierNorm_livshitsCorner ℂ)
    congr 1
    ext a b
    fin_cases a <;> fin_cases b <;> rfl
  obtain ⟨B, hB_le, hB_eq⟩ := Matrix.exists_l2_opNorm_le_one_hadamard_eq_schurMultiplierNorm L₂
  rw [hL₂_norm] at hB_eq
  have hpow_le : ‖matKronPow B m‖ ≤ 1 := by
    rw [l2_opNorm_matKronPow]
    exact pow_le_one₀ (norm_nonneg B) hB_le
  calc
    (2 / Real.sqrt 3) ^ m = ‖L₂ ⊙ B‖ ^ m := by rw [hB_eq]
    _ = ‖matKronPow (L₂ ⊙ B) m‖ := (l2_opNorm_matKronPow _ m).symm
    _ = ‖livshitsCornerPow m ⊙ matKronPow B m‖ := by rw [livshitsCornerPow_hadamard_matKronPow]
    _ ≤ (livshitsCornerPow m).schurMultiplierNorm :=
      Matrix.l2_opNorm_hadamard_le_schurMultiplierNorm hpow_le

/-- Every entry of `livshitsCornerPow m` is `0` or `1`. -/
theorem livshitsCornerPow_zero_or_one (m : ℕ) (i j : Fin (2 ^ m)) :
    livshitsCornerPow m i j = 0 ∨ livshitsCornerPow m i j = 1 := by
  induction m with
  | zero =>
    simp only [livshitsCornerPow, Matrix.one_apply]
    split_ifs <;> simp
  | succ m ih =>
    let e := (finProdFinEquiv.trans (finCongr (pow_succ 2 m).symm)).symm
    let p := e i
    let q := e j
    change livshitsCornerPow m p.1 q.1 *
        (if p.2 = 0 ∧ q.2 = 1 then (0 : ℂ) else 1) = 0 ∨
      livshitsCornerPow m p.1 q.1 *
        (if p.2 = 0 ∧ q.2 = 1 then (0 : ℂ) else 1) = 1
    rcases ih p.1 q.1 with h | h
    · exact Or.inl (by rw [h, zero_mul])
    · rw [h, one_mul]
      split_ifs <;> simp

private lemma livshitsCornerPow_eq_of_eq {m₁ m₂ : ℕ} (hm : m₁ = m₂)
    {i₁ : Fin (2 ^ m₁)} {i₂ : Fin (2 ^ m₂)} (hi : i₁.val = i₂.val)
    {j₁ : Fin (2 ^ m₁)} {j₂ : Fin (2 ^ m₂)} (hj : j₁.val = j₂.val) :
    livshitsCornerPow m₁ i₁ j₁ = livshitsCornerPow m₂ i₂ j₂ := by
  subst hm
  congr 1 <;> exact Fin.ext ‹_›

/-- Block-diagonal kernel on `ℕ × ℕ` placing the Kronecker power `livshitsCornerPow m` on the
disjoint block `[2^m - 1, 2^(m+1) - 1) × [2^m - 1, 2^(m+1) - 1)` and `0` off the diagonal
blocks. -/
def livshitsBlockKernel (i j : ℕ) : ℂ :=
  let m := Nat.log 2 (i + 1)
  if h : Nat.log 2 (j + 1) = m ∧ i + 1 - 2 ^ m < 2 ^ m ∧ j + 1 - 2 ^ m < 2 ^ m then
    livshitsCornerPow m ⟨i + 1 - 2 ^ m, h.2.1⟩ ⟨j + 1 - 2 ^ m, h.2.2⟩
  else 0

/-- Every entry of `livshitsBlockKernel` equals `0` or `1`. -/
theorem livshitsBlockKernel_zero_or_one (i j : ℕ) :
    livshitsBlockKernel i j = 0 ∨ livshitsBlockKernel i j = 1 := by
  dsimp [livshitsBlockKernel]
  split_ifs
  · exact livshitsCornerPow_zero_or_one _ _ _
  · exact Or.inl rfl

/-- Every entry of `livshitsBlockKernel` has modulus at most `1`. -/
theorem norm_livshitsBlockKernel_le_one (i j : ℕ) : ‖livshitsBlockKernel i j‖ ≤ 1 := by
  rcases livshitsBlockKernel_zero_or_one i j with h | h <;> simp [h]

private lemma livshitsBlockKernel_block_eq (m : ℕ) (a b : Fin (2 ^ m)) :
    livshitsBlockKernel (2 ^ m - 1 + a.val) (2 ^ m - 1 + b.val) = livshitsCornerPow m a b := by
  have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have ha_log : Nat.log 2 (2 ^ m - 1 + a.val + 1) = m := by
    rw [show 2 ^ m - 1 + a.val + 1 = 2 ^ m + a.val by omega]
    exact (Nat.log_eq_iff (Or.inr (by norm_num))).mpr
      ⟨Nat.le_add_right _ _, by rw [pow_succ, mul_two]; omega⟩
  have hb_log : Nat.log 2 (2 ^ m - 1 + b.val + 1) = m := by
    rw [show 2 ^ m - 1 + b.val + 1 = 2 ^ m + b.val by omega]
    exact (Nat.log_eq_iff (Or.inr (by norm_num))).mpr
      ⟨Nat.le_add_right _ _, by rw [pow_succ, mul_two]; omega⟩
  dsimp [livshitsBlockKernel]
  split_ifs with h
  · refine livshitsCornerPow_eq_of_eq ha_log ?_ ?_ <;> (rw [Fin.val_mk, ha_log]; omega)
  · exfalso
    exact h ⟨hb_log.trans ha_log.symm, by rw [ha_log]; omega, by rw [ha_log]; omega⟩

/-- **Negative separation witness on `ℕ`**: `livshitsBlockKernel` is `{0, 1}`-valued (entrywise
bounded by `1`), yet is not a discrete Schur multiplier. -/
theorem not_isDiscreteSchurMultiplier_livshitsBlockKernel :
    ¬ IsDiscreteSchurMultiplier livshitsBlockKernel := by
  intro hmult
  have hbase : 1 < (2 / Real.sqrt 3 : ℝ) := by
    have hsqrt3 : Real.sqrt 3 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    exact (one_lt_div (Real.sqrt_pos.mpr (by norm_num))).mpr hsqrt3
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (discreteSchurNorm livshitsBlockKernel) hbase
  let s : Finset ℕ := Finset.univ.image fun a : Fin (2 ^ m) ↦ 2 ^ m - 1 + a.val
  let f : Fin (2 ^ m) → s :=
    fun a ↦ ⟨2 ^ m - 1 + a.val, Finset.mem_image_of_mem _ (Finset.mem_univ a)⟩
  have hsub : (Matrix.of fun (a : s) (b : s) ↦ livshitsBlockKernel a.val b.val).submatrix f f =
      livshitsCornerPow m := by
    ext a b; exact livshitsBlockKernel_block_eq m a b
  have hfin := ((isDiscreteSchurMultiplier_and_discreteSchurNorm_le_iff livshitsBlockKernel
    (discreteSchurNorm_nonneg _)).mp ⟨hmult, le_rfl⟩) s s
  have hle : (2 / Real.sqrt 3) ^ m ≤ discreteSchurNorm livshitsBlockKernel := by
    calc
      (2 / Real.sqrt 3) ^ m ≤ (livshitsCornerPow m).schurMultiplierNorm :=
        two_div_sqrt_three_pow_le_schurMultiplierNorm_livshitsCornerPow m
      _ = ((Matrix.of fun (a : s) (b : s) ↦ livshitsBlockKernel a.val b.val).submatrix
            f f).schurMultiplierNorm := by rw [hsub]
      _ ≤ (Matrix.of fun (a : s) (b : s) ↦ livshitsBlockKernel a.val b.val).schurMultiplierNorm :=
          Matrix.schurMultiplierNorm_submatrix_le _ f f
      _ ≤ discreteSchurNorm livshitsBlockKernel := hfin
  linarith

/-- Existential separation witness on `ℕ`: there exists an entrywise bounded kernel
`Φ : ℕ → ℕ → ℂ` with `∀ i j, ‖Φ i j‖ ≤ 1` that is not a discrete Schur multiplier. -/
theorem exists_bounded_entries_not_isDiscreteSchurMultiplier_nat :
    ∃ Φ : ℕ → ℕ → ℂ, (∀ i j, ‖Φ i j‖ ≤ 1) ∧ ¬ IsDiscreteSchurMultiplier Φ :=
  ⟨livshitsBlockKernel, norm_livshitsBlockKernel_le_one,
    not_isDiscreteSchurMultiplier_livshitsBlockKernel⟩

end Witnesses

end SchurMultiplier
