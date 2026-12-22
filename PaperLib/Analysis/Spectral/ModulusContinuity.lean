module

public import PaperLib.Analysis.Spectral.DiagonalFredholm

import TauCeti.Analysis.Normed.Lp.Diagonal.Spectrum

/-!
# Worst-Case Error, Modulus of Continuity, and Tautenhahn's Spectral Source Theorem

Modulus-of-continuity theory for linear ill-posed operator equations `T f = g` between normed real
spaces, together with Tautenhahn's sharp Hölder modulus theorem and off-spectrum two-sided gap
bounds for spectral source ellipsoids `M_{r, p}` relative to a diagonalizing Hilbert basis.

## Main declarations

* **Worst-case error & moduli of continuity** (`ContinuousLinearMap`): `worstCaseError`,
  `modulusOfContinuity`, `onePointModulus`, `worstCaseError_def`, `modulusOfContinuity_def`,
  `onePointModulus_def`, `worstCaseError_nonneg`, `modulusOfContinuity_nonneg`,
  `onePointModulus_nonneg`, `bddAbove_onePointModulus`, `bddAbove_modulusOfContinuity`,
  `worstCaseError_mono_delta`, `worstCaseError_mono_set`, `onePointModulus_mono_delta`,
  `onePointModulus_mono_set`, `modulusOfContinuity_mono_delta`, `modulusOfContinuity_mono_set`,
  `modulusOfContinuity_two_mul_eq_two_mul_onePointModulus`,
  `half_modulusOfContinuity_two_mul_le_of_errBound`,
  `half_modulusOfContinuity_two_mul_le_worstCaseError`.
* **Spectral source ellipsoids & Tautenhahn's theorem** (`HilbertBasis`): `spectralSourceSet`,
  `spectralSourceSet_def`, `spectralSourceSet_eq_range`, `zero_mem_spectralSourceSet`,
  `neg_mem_spectralSourceSet`, `convex_spectralSourceSet`, `bddAbove_norm_spectralSourceSet`,
  `onePointModulus_spectralSourceSet_le`, `spectrum_diagonalCLM`,
  `mem_spectrum_diagonalCLM_rpow_iff`, `sq_div_mem_spectrum_diagonalCLM_rpow_iff`,
  `onePointModulus_spectralSourceSet_eq`, `modulusOfContinuity_two_mul_spectralSourceSet_eq`,
  `modulusOfContinuity_spectralSourceSet_eq`, `exists_rpow_le_sq_div_le_rpow`,
  `onePointModulus_spectralSourceSet_two_sided_of_le`,
  `onePointModulus_spectralSourceSet_two_sided_iInf`,
  `modulusOfContinuity_two_mul_spectralSourceSet_two_sided_of_le`,
  `modulusOfContinuity_two_mul_spectralSourceSet_two_sided_iInf`.
* **Concrete non-vacuity and sharpness witnesses** (`HilbertBasis`):
  `stdL2_modulus_exact_witness`, `stdL2_modulus_sharpness_witness`.

## References

* Subhankar Mondal, M. Thamban Nair, *A source identification problem in a bi-parabolic
  equation: convergence rates and some optimal results*, arXiv:2304.08035 (2023) (source
  licensed under CC BY 4.0).
-/

public section

open Filter Topology
open scoped ENNReal RealInnerProductSpace lp

/-! ### 1. Worst-Case Error and Modulus of Continuity for Operator Equations -/

namespace ContinuousLinearMap

section Modulus

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [NormedSpace ℝ H₁]
  [NormedAddCommGroup H₂] [NormedSpace ℝ H₂]

private lemma sSup_le_sSup_of_nonneg {S₁ S₂ : Set ℝ} (hnonneg : ∀ x ∈ S₂, 0 ≤ x)
    (hbdd : BddAbove S₂) (hsub : S₁ ⊆ S₂) : sSup S₁ ≤ sSup S₂ := by
  rcases S₁.eq_empty_or_nonempty with h_empty | h_ne
  · rw [h_empty, Real.sSup_empty]
    exact Real.sSup_nonneg hnonneg
  · exact csSup_le_csSup hbdd h_ne hsub

/-- Worst-case reconstruction error of an arbitrary reconstruction map `R : H₂ → H₁` for the
operator equation `T f = h` over source set `M : Set H₁` at noise level `δ : ℝ`. -/
noncomputable def worstCaseError (T : H₁ →L[ℝ] H₂) (R : H₂ → H₁) (δ : ℝ) (M : Set H₁) : ℝ :=
  sSup {r : ℝ | ∃ f ∈ M, ∃ h : H₂, ‖T f - h‖ ≤ δ ∧ r = ‖R h - f‖}

/-- Definitional unfolding of `ContinuousLinearMap.worstCaseError`. -/
theorem worstCaseError_def (T : H₁ →L[ℝ] H₂) (R : H₂ → H₁) (δ : ℝ) (M : Set H₁) :
    T.worstCaseError R δ M =
      sSup {r : ℝ | ∃ f ∈ M, ∃ h : H₂, ‖T f - h‖ ≤ δ ∧ r = ‖R h - f‖} := by rfl

/-- Two-point modulus of continuity of the inverse problem `T f = g` on `M : Set H₁` at noise
level `δ : ℝ`. -/
noncomputable def modulusOfContinuity (T : H₁ →L[ℝ] H₂) (δ : ℝ) (M : Set H₁) : ℝ :=
  sSup {r : ℝ | ∃ f₁ ∈ M, ∃ f₂ ∈ M, ‖T f₁ - T f₂‖ ≤ δ ∧ r = ‖f₁ - f₂‖}

/-- Definitional unfolding of `ContinuousLinearMap.modulusOfContinuity`. -/
theorem modulusOfContinuity_def (T : H₁ →L[ℝ] H₂) (δ : ℝ) (M : Set H₁) :
    T.modulusOfContinuity δ M =
      sSup {r : ℝ | ∃ f₁ ∈ M, ∃ f₂ ∈ M, ‖T f₁ - T f₂‖ ≤ δ ∧ r = ‖f₁ - f₂‖} := by rfl

/-- One-point modulus of continuity of `T` on `M : Set H₁` at noise level `δ : ℝ`. -/
noncomputable def onePointModulus (T : H₁ →L[ℝ] H₂) (δ : ℝ) (M : Set H₁) : ℝ :=
  sSup {r : ℝ | ∃ f ∈ M, ‖T f‖ ≤ δ ∧ r = ‖f‖}

/-- Definitional unfolding of `ContinuousLinearMap.onePointModulus`. -/
theorem onePointModulus_def (T : H₁ →L[ℝ] H₂) (δ : ℝ) (M : Set H₁) :
    T.onePointModulus δ M = sSup {r : ℝ | ∃ f ∈ M, ‖T f‖ ≤ δ ∧ r = ‖f‖} := by rfl

/-- `worstCaseError` is always nonnegative. -/
theorem worstCaseError_nonneg (T : H₁ →L[ℝ] H₂) (R : H₂ → H₁) (δ : ℝ) (M : Set H₁) :
    0 ≤ T.worstCaseError R δ M := by
  rw [worstCaseError_def]
  exact Real.sSup_nonneg <| by rintro _ ⟨_, _, _, _, rfl⟩; exact norm_nonneg _

/-- `modulusOfContinuity` is always nonnegative. -/
theorem modulusOfContinuity_nonneg (T : H₁ →L[ℝ] H₂) (δ : ℝ) (M : Set H₁) :
    0 ≤ T.modulusOfContinuity δ M := by
  rw [modulusOfContinuity_def]
  exact Real.sSup_nonneg <| by rintro _ ⟨_, _, _, _, _, rfl⟩; exact norm_nonneg _

/-- `onePointModulus` is always nonnegative. -/
theorem onePointModulus_nonneg (T : H₁ →L[ℝ] H₂) (δ : ℝ) (M : Set H₁) :
    0 ≤ T.onePointModulus δ M := by
  rw [onePointModulus_def]
  exact Real.sSup_nonneg <| by rintro _ ⟨_, _, _, rfl⟩; exact norm_nonneg _

@[simp] theorem worstCaseError_empty (T : H₁ →L[ℝ] H₂) (R : H₂ → H₁) (δ : ℝ) :
    T.worstCaseError R δ ∅ = 0 := by simp [worstCaseError_def]

@[simp] theorem modulusOfContinuity_empty (T : H₁ →L[ℝ] H₂) (δ : ℝ) :
    T.modulusOfContinuity δ ∅ = 0 := by simp [modulusOfContinuity_def]

@[simp] theorem onePointModulus_empty (T : H₁ →L[ℝ] H₂) (δ : ℝ) :
    T.onePointModulus δ ∅ = 0 := by simp [onePointModulus_def]

/-- Norm boundedness of `M` transfers `BddAbove` to the defining set of `onePointModulus`. -/
theorem bddAbove_onePointModulus (T : H₁ →L[ℝ] H₂) (δ : ℝ) {M : Set H₁}
    (hM : ∃ K : ℝ, ∀ f ∈ M, ‖f‖ ≤ K) :
    BddAbove {r : ℝ | ∃ f ∈ M, ‖T f‖ ≤ δ ∧ r = ‖f‖} := by
  obtain ⟨K, hK⟩ := hM
  exact ⟨K, by rintro _ ⟨f, hf, -, rfl⟩; exact hK f hf⟩

/-- Norm boundedness of `M` transfers `BddAbove` to the defining set of `modulusOfContinuity`. -/
theorem bddAbove_modulusOfContinuity (T : H₁ →L[ℝ] H₂) (δ : ℝ) {M : Set H₁}
    (hM : ∃ K : ℝ, ∀ f ∈ M, ‖f‖ ≤ K) :
    BddAbove {r : ℝ | ∃ f₁ ∈ M, ∃ f₂ ∈ M, ‖T f₁ - T f₂‖ ≤ δ ∧ r = ‖f₁ - f₂‖} := by
  obtain ⟨K, hK⟩ := hM
  refine ⟨2 * K, ?_⟩
  rintro _ ⟨f₁, hf₁, f₂, hf₂, -, rfl⟩
  linarith [norm_sub_le f₁ f₂, hK f₁ hf₁, hK f₂ hf₂]

/-- Every reconstruction error with `f ∈ M` and `‖T f - h‖ ≤ δ` is bounded by `worstCaseError`,
provided the error set is bounded above. -/
theorem le_worstCaseError (T : H₁ →L[ℝ] H₂) (R : H₂ → H₁) (δ : ℝ) {M : Set H₁}
    (hbdd : BddAbove {r : ℝ | ∃ f ∈ M, ∃ h : H₂, ‖T f - h‖ ≤ δ ∧ r = ‖R h - f‖})
    {f : H₁} (hf : f ∈ M) {h : H₂} (hh : ‖T f - h‖ ≤ δ) :
    ‖R h - f‖ ≤ T.worstCaseError R δ M := by
  rw [worstCaseError_def]; exact le_csSup hbdd ⟨f, hf, h, hh, rfl⟩

/-- Every pair `f₁, f₂ ∈ M` with `‖T f₁ - T f₂‖ ≤ δ` satisfies `‖f₁ - f₂‖ ≤ modulusOfContinuity`,
provided the difference-norm set is bounded above. -/
theorem le_modulusOfContinuity (T : H₁ →L[ℝ] H₂) (δ : ℝ) {M : Set H₁}
    (hbdd : BddAbove {r : ℝ | ∃ f₁ ∈ M, ∃ f₂ ∈ M, ‖T f₁ - T f₂‖ ≤ δ ∧ r = ‖f₁ - f₂‖})
    {f₁ f₂ : H₁} (hf₁ : f₁ ∈ M) (hf₂ : f₂ ∈ M) (hT : ‖T f₁ - T f₂‖ ≤ δ) :
    ‖f₁ - f₂‖ ≤ T.modulusOfContinuity δ M := by
  rw [modulusOfContinuity_def]; exact le_csSup hbdd ⟨f₁, hf₁, f₂, hf₂, hT, rfl⟩

/-- Every `f ∈ M` with `‖T f‖ ≤ δ` satisfies `‖f‖ ≤ onePointModulus`, provided the norm set is
bounded above. -/
theorem le_onePointModulus (T : H₁ →L[ℝ] H₂) (δ : ℝ) {M : Set H₁}
    (hbdd : BddAbove {r : ℝ | ∃ f ∈ M, ‖T f‖ ≤ δ ∧ r = ‖f‖})
    {f : H₁} (hf : f ∈ M) (hT : ‖T f‖ ≤ δ) :
    ‖f‖ ≤ T.onePointModulus δ M := by
  rw [onePointModulus_def]; exact le_csSup hbdd ⟨f, hf, hT, rfl⟩

/-- Monotonicity of `worstCaseError` in the noise level `δ`, guarded by `BddAbove` at `δ₂`. -/
theorem worstCaseError_mono_delta (T : H₁ →L[ℝ] H₂) (R : H₂ → H₁) (M : Set H₁) {δ₁ δ₂ : ℝ}
    (hδ : δ₁ ≤ δ₂)
    (hbdd : BddAbove {r : ℝ | ∃ f ∈ M, ∃ h : H₂, ‖T f - h‖ ≤ δ₂ ∧ r = ‖R h - f‖}) :
    T.worstCaseError R δ₁ M ≤ T.worstCaseError R δ₂ M :=
  sSup_le_sSup_of_nonneg (by rintro _ ⟨_, _, _, _, rfl⟩; exact norm_nonneg _) hbdd
    (by rintro _ ⟨f, hf, h, hh, rfl⟩; exact ⟨f, hf, h, hh.trans hδ, rfl⟩)

/-- Monotonicity of `worstCaseError` in the source set `M`, guarded by `BddAbove` on `M₂`. -/
theorem worstCaseError_mono_set (T : H₁ →L[ℝ] H₂) (R : H₂ → H₁) (δ : ℝ) {M₁ M₂ : Set H₁}
    (hM : M₁ ⊆ M₂)
    (hbdd : BddAbove {r : ℝ | ∃ f ∈ M₂, ∃ h : H₂, ‖T f - h‖ ≤ δ ∧ r = ‖R h - f‖}) :
    T.worstCaseError R δ M₁ ≤ T.worstCaseError R δ M₂ :=
  sSup_le_sSup_of_nonneg (by rintro _ ⟨_, _, _, _, rfl⟩; exact norm_nonneg _) hbdd
    (by rintro _ ⟨f, hf, h, hh, rfl⟩; exact ⟨f, hM hf, h, hh, rfl⟩)

/-- Monotonicity of `onePointModulus` in the noise level `δ`, guarded by `BddAbove` at `δ₂`. -/
theorem onePointModulus_mono_delta (T : H₁ →L[ℝ] H₂) (M : Set H₁) {δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂)
    (hbdd : BddAbove {r : ℝ | ∃ f ∈ M, ‖T f‖ ≤ δ₂ ∧ r = ‖f‖}) :
    T.onePointModulus δ₁ M ≤ T.onePointModulus δ₂ M :=
  sSup_le_sSup_of_nonneg (by rintro _ ⟨_, _, _, rfl⟩; exact norm_nonneg _) hbdd
    (by rintro _ ⟨f, hf, hT, rfl⟩; exact ⟨f, hf, hT.trans hδ, rfl⟩)

/-- Monotonicity of `onePointModulus` in the source set `M`, guarded by `BddAbove` on `M₂`. -/
theorem onePointModulus_mono_set (T : H₁ →L[ℝ] H₂) (δ : ℝ) {M₁ M₂ : Set H₁} (hM : M₁ ⊆ M₂)
    (hbdd : BddAbove {r : ℝ | ∃ f ∈ M₂, ‖T f‖ ≤ δ ∧ r = ‖f‖}) :
    T.onePointModulus δ M₁ ≤ T.onePointModulus δ M₂ :=
  sSup_le_sSup_of_nonneg (by rintro _ ⟨_, _, _, rfl⟩; exact norm_nonneg _) hbdd
    (by rintro _ ⟨f, hf, hT, rfl⟩; exact ⟨f, hM hf, hT, rfl⟩)

/-- Monotonicity of `modulusOfContinuity` in the noise level `δ`, guarded by `BddAbove` at
`δ₂`. -/
theorem modulusOfContinuity_mono_delta (T : H₁ →L[ℝ] H₂) (M : Set H₁) {δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂)
    (hbdd : BddAbove {r : ℝ | ∃ f₁ ∈ M, ∃ f₂ ∈ M, ‖T f₁ - T f₂‖ ≤ δ₂ ∧ r = ‖f₁ - f₂‖}) :
    T.modulusOfContinuity δ₁ M ≤ T.modulusOfContinuity δ₂ M :=
  sSup_le_sSup_of_nonneg (by rintro _ ⟨_, _, _, _, _, rfl⟩; exact norm_nonneg _) hbdd
    (by rintro _ ⟨f₁, hf₁, f₂, hf₂, hT, rfl⟩; exact ⟨f₁, hf₁, f₂, hf₂, hT.trans hδ, rfl⟩)

/-- Monotonicity of `modulusOfContinuity` in the source set `M`, guarded by `BddAbove` on `M₂`. -/
theorem modulusOfContinuity_mono_set (T : H₁ →L[ℝ] H₂) (δ : ℝ) {M₁ M₂ : Set H₁} (hM : M₁ ⊆ M₂)
    (hbdd : BddAbove {r : ℝ | ∃ f₁ ∈ M₂, ∃ f₂ ∈ M₂, ‖T f₁ - T f₂‖ ≤ δ ∧ r = ‖f₁ - f₂‖}) :
    T.modulusOfContinuity δ M₁ ≤ T.modulusOfContinuity δ M₂ :=
  sSup_le_sSup_of_nonneg (by rintro _ ⟨_, _, _, _, _, rfl⟩; exact norm_nonneg _) hbdd
    (by rintro _ ⟨f₁, hf₁, f₂, hf₂, hT, rfl⟩; exact ⟨f₁, hM hf₁, f₂, hM hf₂, hT, rfl⟩)

/-- Monotonicity of `onePointModulus` in `δ` for a norm-bounded source set `M`. -/
theorem onePointModulus_mono_delta_of_bounded (T : H₁ →L[ℝ] H₂) {M : Set H₁}
    (hM : ∃ K : ℝ, ∀ f ∈ M, ‖f‖ ≤ K) {δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂) :
    T.onePointModulus δ₁ M ≤ T.onePointModulus δ₂ M :=
  T.onePointModulus_mono_delta M hδ (T.bddAbove_onePointModulus δ₂ hM)

/-- Monotonicity of `modulusOfContinuity` in `δ` for a norm-bounded source set `M`. -/
theorem modulusOfContinuity_mono_delta_of_bounded (T : H₁ →L[ℝ] H₂) {M : Set H₁}
    (hM : ∃ K : ℝ, ∀ f ∈ M, ‖f‖ ≤ K) {δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂) :
    T.modulusOfContinuity δ₁ M ≤ T.modulusOfContinuity δ₂ M :=
  T.modulusOfContinuity_mono_delta M hδ (T.bddAbove_modulusOfContinuity δ₂ hM)

/-- For a balanced (`0 ∈ M`, `-M ⊆ M`), convex, norm-bounded source set `M` and `δ ≥ 0`, the
two-point modulus of continuity at noise level `2 * δ` equals twice the one-point modulus at
noise level `δ`. -/
theorem modulusOfContinuity_two_mul_eq_two_mul_onePointModulus (T : H₁ →L[ℝ] H₂) (δ : ℝ)
    (M : Set H₁) (h0 : (0 : H₁) ∈ M) (hsym : ∀ f ∈ M, -f ∈ M) (hconv : Convex ℝ M)
    (hδ : 0 ≤ δ) (hbdd : ∃ K : ℝ, ∀ f ∈ M, ‖f‖ ≤ K) :
    T.modulusOfContinuity (2 * δ) M = 2 * T.onePointModulus δ M := by
  have hne1 : {r : ℝ | ∃ f ∈ M, ‖T f‖ ≤ δ ∧ r = ‖f‖}.Nonempty :=
    ⟨0, 0, h0, by simpa using hδ, by simp⟩
  have hne2 : {r : ℝ | ∃ f₁ ∈ M, ∃ f₂ ∈ M, ‖T f₁ - T f₂‖ ≤ 2 * δ ∧ r = ‖f₁ - f₂‖}.Nonempty :=
    ⟨0, 0, h0, 0, h0, by simpa using mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hδ, by simp⟩
  apply le_antisymm
  · refine csSup_le hne2 ?_
    rintro _ ⟨f₁, hf₁, f₂, hf₂, hT, rfl⟩
    let f : H₁ := (1 / 2 : ℝ) • f₁ + (1 / 2 : ℝ) • (-f₂)
    have hf_mem : f ∈ M :=
      (convex_iff_add_mem.mp hconv) hf₁ (hsym f₂ hf₂) (by norm_num) (by norm_num) (by norm_num)
    have hf_eq : f = (1 / 2 : ℝ) • (f₁ - f₂) := by
      dsimp [f]; rw [smul_neg, ← sub_eq_add_neg, smul_sub]
    have hTf : ‖T f‖ ≤ δ := by
      rw [hf_eq, map_smul, map_sub, norm_smul, Real.norm_of_nonneg (by norm_num)]
      linarith
    have hle := T.le_onePointModulus δ (T.bddAbove_onePointModulus δ hbdd) hf_mem hTf
    rw [hf_eq, norm_smul, Real.norm_of_nonneg (by norm_num)] at hle; linarith
  · have hhalf : T.onePointModulus δ M ≤ (1 / 2 : ℝ) * T.modulusOfContinuity (2 * δ) M := by
      refine csSup_le hne1 ?_
      rintro _ ⟨f, hf, hT, rfl⟩
      have hTf : ‖T f - T (-f)‖ ≤ 2 * δ := by
        rw [show T f - T (-f) = (2 : ℝ) • T f by rw [map_neg, sub_neg_eq_add, two_smul],
          norm_smul, Real.norm_of_nonneg (by norm_num)]
        linarith
      have hle := T.le_modulusOfContinuity (2 * δ) (T.bddAbove_modulusOfContinuity (2 * δ) hbdd)
        hf (hsym f hf) hTf
      rw [show f - (-f) = (2 : ℝ) • f by rw [sub_neg_eq_add, two_smul], norm_smul,
        Real.norm_of_nonneg (by norm_num)] at hle
      linarith
    linarith

/-- Any reconstruction method `R : H₂ → H₁` with uniform error bound `B` on `M` at noise level
`δ ≥ 0` satisfies `(1 / 2) * modulusOfContinuity T (2 * δ) M ≤ B`. -/
theorem half_modulusOfContinuity_two_mul_le_of_errBound (T : H₁ →L[ℝ] H₂) (R : H₂ → H₁)
    (δ : ℝ) (M : Set H₁) (hM : M.Nonempty) (hδ : 0 ≤ δ) (B : ℝ)
    (hB : ∀ f ∈ M, ∀ h : H₂, ‖T f - h‖ ≤ δ → ‖R h - f‖ ≤ B) :
    (1 / 2 : ℝ) * T.modulusOfContinuity (2 * δ) M ≤ B := by
  obtain ⟨f₀, hf₀⟩ := hM
  have hB_nonneg : 0 ≤ B := (norm_nonneg _).trans (hB f₀ hf₀ (T f₀) (by simpa using hδ))
  have hsup : T.modulusOfContinuity (2 * δ) M ≤ 2 * B := by
    refine Real.sSup_le ?_ (by linarith)
    rintro _ ⟨f₁, hf₁, f₂, hf₂, hT, rfl⟩
    let h : H₂ := (1 / 2 : ℝ) • (T f₁ + T f₂)
    have hhalf_sub : ∀ x y : H₂, x - (1 / 2 : ℝ) • (x + y) = (1 / 2 : ℝ) • (x - y) := fun x y ↦ by
      have hx : x = (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • x := by rw [← add_smul]; norm_num
      nth_rw 1 [hx]; rw [smul_add, smul_sub]; abel
    have h1 : ‖T f₁ - h‖ ≤ δ := by
      rw [show T f₁ - h = (1 / 2 : ℝ) • (T f₁ - T f₂) from hhalf_sub (T f₁) (T f₂),
        norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith
    have h2 : ‖T f₂ - h‖ ≤ δ := by
      rw [show T f₂ - h = (1 / 2 : ℝ) • (T f₂ - T f₁) by
        dsimp [h]; rw [add_comm (T f₁)]; exact hhalf_sub (T f₂) (T f₁),
        norm_smul, Real.norm_of_nonneg (by norm_num), norm_sub_rev]; linarith
    rw [show f₁ - f₂ = (R h - f₂) - (R h - f₁) by abel]
    linarith [norm_sub_le (R h - f₂) (R h - f₁), hB f₁ hf₁ h h1, hB f₂ hf₂ h h2]
  linarith

/-- Worst-case error lower bound: `(1 / 2) * modulusOfContinuity T (2 * δ) M ≤
worstCaseError T R δ M` whenever the worst-case error set is bounded above. -/
theorem half_modulusOfContinuity_two_mul_le_worstCaseError (T : H₁ →L[ℝ] H₂) (R : H₂ → H₁)
    (δ : ℝ) (M : Set H₁)
    (hbdd : BddAbove {r : ℝ | ∃ f ∈ M, ∃ h : H₂, ‖T f - h‖ ≤ δ ∧ r = ‖R h - f‖}) :
    (1 / 2 : ℝ) * T.modulusOfContinuity (2 * δ) M ≤ T.worstCaseError R δ M := by
  by_cases hM : M.Nonempty
  · by_cases hδ : 0 ≤ δ
    · exact T.half_modulusOfContinuity_two_mul_le_of_errBound R δ M hM hδ
        (T.worstCaseError R δ M) fun f hf h hh ↦ T.le_worstCaseError R δ hbdd hf hh
    · have hempty : {r : ℝ | ∃ f₁ ∈ M, ∃ f₂ ∈ M, ‖T f₁ - T f₂‖ ≤ 2 * δ ∧ r = ‖f₁ - f₂‖} = ∅ := by
        ext r
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
        intro f₁ _ f₂ _ hT _; linarith [norm_nonneg (T f₁ - T f₂)]
      rw [modulusOfContinuity_def, hempty, Real.sSup_empty, mul_zero]
      exact T.worstCaseError_nonneg R δ M
  · rw [Set.not_nonempty_iff_eq_empty.mp hM, modulusOfContinuity_empty, mul_zero]
    exact T.worstCaseError_nonneg R δ ∅

end Modulus

end ContinuousLinearMap

/-! ### 2. Spectral Source Ellipsoids and Tautenhahn's Modulus Theorem -/

namespace HilbertBasis

section SpectralSource

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Spectral source ellipsoid `M_{r, p}` associated with a Hilbert basis `b : HilbertBasis ℕ ℝ H`,
spectral weights `μ : ℕ → ℝ`, radius `r : ℝ`, and smoothness exponent `p : ℝ`. -/
def spectralSourceSet (b : HilbertBasis ℕ ℝ H) (μ : ℕ → ℝ) (r p : ℝ) : Set H :=
  {g : H | b.MemHilbertScale (fun n ↦ |μ n|⁻¹) (p / 2) g ∧
    b.hilbertScaleNorm (fun n ↦ |μ n|⁻¹) (p / 2) g ≤ r}

/-- Definitional unfolding of `HilbertBasis.spectralSourceSet`. -/
theorem spectralSourceSet_def (b : HilbertBasis ℕ ℝ H) (μ : ℕ → ℝ) (r p : ℝ) :
    b.spectralSourceSet μ r p =
      {g : H | b.MemHilbertScale (fun n ↦ |μ n|⁻¹) (p / 2) g ∧
        b.hilbertScaleNorm (fun n ↦ |μ n|⁻¹) (p / 2) g ≤ r} := by rfl

private lemma repr_apply_of_apply_basis (b : HilbertBasis ℕ ℝ H) {T : H →L[ℝ] H} {μ : ℕ → ℝ}
    (hT : ∀ n, T (b n) = μ n • b n) (g : H) (n : ℕ) :
    b.repr (T g) n = μ n * b.repr g n := by
  have hinner : HasSum (fun k : ℕ ↦ ⟪b n, T (b.repr g k • b k)⟫) ⟪b n, T g⟫ :=
    ((b.hasSum_repr g).map T T.continuous).map (innerSL ℝ (b n)) (innerSL ℝ (b n)).continuous
  have hterm : (fun k : ℕ ↦ ⟪b n, T (b.repr g k • b k)⟫) =
      fun k : ℕ ↦ if k = n then μ n * b.repr g n else 0 := by
    ext k
    by_cases hk : k = n
    · subst hk
      simp [map_smul, hT k, inner_smul_right, b.orthonormal.1 k, mul_comm]
    · simp [map_smul, hT k, inner_smul_right, b.orthonormal.2 (Ne.symm hk), hk]
  rw [hterm] at hinner
  simpa only [b.repr_apply_apply] using hinner.unique (hasSum_ite_eq n _)

private lemma hasSum_repr_sq (b : HilbertBasis ℕ ℝ H) (x : H) :
    HasSum (fun n ↦ (b.repr x n) ^ 2) (‖x‖ ^ 2) := by
  have h := lp.hasSum_norm (p := 2) (by norm_num) (b.repr x)
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs, b.repr.norm_map]
    using h

/-- Range representation of `spectralSourceSet`: when `μ n ≠ 0` for all `n`, a vector `g` lies in
`b.spectralSourceSet μ r p` iff `b.repr g n = |μ n| ^ (p / 2) * b.repr v n` for some `v : H`
with `‖v‖ ≤ r`. -/
theorem spectralSourceSet_eq_range (b : HilbertBasis ℕ ℝ H) {μ : ℕ → ℝ}
    (hμne : ∀ n, μ n ≠ 0) (r p : ℝ) (g : H) :
    g ∈ b.spectralSourceSet μ r p ↔
      ∃ v : H, ‖v‖ ≤ r ∧ ∀ n, b.repr g n = |μ n| ^ (p / 2) * b.repr v n := by
  rw [spectralSourceSet_def, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hmem, hnorm⟩
    let c : ℕ → ℝ := fun n ↦ (|μ n|⁻¹) ^ (p / 2) * b.repr g n
    have hc_sq : ∀ n, (c n) ^ 2 = (|μ n|⁻¹) ^ (2 * (p / 2)) * (b.repr g n) ^ 2 := fun n ↦ by
      simp only [c, mul_pow]
      rw [← Real.rpow_two ((|μ n|⁻¹) ^ (p / 2)), ← Real.rpow_mul (by positivity),
        mul_comm (p / 2) 2]
    have hc_mem : Memℓp c 2 := by
      rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
      have hsum : Summable fun n ↦ (|μ n|⁻¹) ^ (2 * (p / 2)) * (b.repr g n) ^ 2 := by
        simpa [memHilbertScale_def] using hmem
      exact hsum.congr fun n ↦ by
        simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs, hc_sq n]
    let v : H := b.repr.symm ⟨c, hc_mem⟩
    have hv_repr : ∀ n, b.repr v n = c n := fun n ↦ by simp [v]
    have hnorm_v : ‖v‖ = b.hilbertScaleNorm (fun n ↦ |μ n|⁻¹) (p / 2) g := by
      rw [← Real.sqrt_sq (norm_nonneg v), hilbertScaleNorm_def, ← (b.hasSum_repr_sq v).tsum_eq]
      congr 1; exact tsum_congr fun n ↦ by rw [hv_repr n, hc_sq n]
    refine ⟨v, hnorm_v ▸ hnorm, fun n ↦ ?_⟩
    have hpos : 0 < |μ n| := abs_pos.mpr (hμne n)
    rw [hv_repr n]; dsimp [c]
    rw [Real.inv_rpow hpos.le, ← mul_assoc, mul_inv_cancel₀ (Real.rpow_pos_of_pos hpos _).ne',
      one_mul]
  · rintro ⟨v, hnorm_v, hcoord⟩
    have hsq : ∀ n, (|μ n|⁻¹) ^ (2 * (p / 2)) * (b.repr g n) ^ 2 = (b.repr v n) ^ 2 := fun n ↦ by
      have hpos : 0 < |μ n| := abs_pos.mpr (hμne n)
      rw [hcoord n, mul_pow, ← Real.rpow_two (|μ n| ^ (p / 2)), ← Real.rpow_mul hpos.le,
        mul_comm (p / 2) 2, Real.inv_rpow hpos.le, ← mul_assoc,
        inv_mul_cancel₀ (Real.rpow_pos_of_pos hpos _).ne', one_mul]
    have hmem : b.MemHilbertScale (fun n ↦ |μ n|⁻¹) (p / 2) g := by
      rw [memHilbertScale_def]; exact (b.hasSum_repr_sq v).summable.congr fun n ↦ (hsq n).symm
    refine ⟨hmem, ?_⟩
    rw [hilbertScaleNorm_def, show (∑' n, (|μ n|⁻¹) ^ (2 * (p / 2)) * (b.repr g n) ^ 2) =
      ‖v‖ ^ 2 by rw [← (b.hasSum_repr_sq v).tsum_eq]; exact tsum_congr hsq,
      Real.sqrt_sq (norm_nonneg v)]
    exact hnorm_v

/-- `0` belongs to `b.spectralSourceSet μ r p` whenever `0 ≤ r`. -/
theorem zero_mem_spectralSourceSet (b : HilbertBasis ℕ ℝ H) (μ : ℕ → ℝ) {r : ℝ} (hr : 0 ≤ r)
    (p : ℝ) : (0 : H) ∈ b.spectralSourceSet μ r p := by
  rw [spectralSourceSet_def, Set.mem_ofPred_eq]
  exact ⟨b.memHilbertScale_zero _ _, by simpa using hr⟩

/-- `b.spectralSourceSet μ r p` is symmetric under negation. -/
theorem neg_mem_spectralSourceSet (b : HilbertBasis ℕ ℝ H) (μ : ℕ → ℝ) (r p : ℝ) {g : H}
    (hg : g ∈ b.spectralSourceSet μ r p) : -g ∈ b.spectralSourceSet μ r p := by
  rw [spectralSourceSet_def, Set.mem_ofPred_eq] at hg ⊢
  exact ⟨b.memHilbertScale_neg _ _ hg.1, by simpa using hg.2⟩

@[simp]
theorem neg_mem_spectralSourceSet_iff (b : HilbertBasis ℕ ℝ H) (μ : ℕ → ℝ) (r p : ℝ) (g : H) :
    -g ∈ b.spectralSourceSet μ r p ↔ g ∈ b.spectralSourceSet μ r p :=
  ⟨fun h ↦ by simpa using b.neg_mem_spectralSourceSet μ r p h, b.neg_mem_spectralSourceSet μ r p⟩

/-- `b.spectralSourceSet μ r p` is convex over `ℝ`. -/
theorem convex_spectralSourceSet (b : HilbertBasis ℕ ℝ H) {μ : ℕ → ℝ} (hμne : ∀ n, μ n ≠ 0)
    (r p : ℝ) : Convex ℝ (b.spectralSourceSet μ r p) := by
  rw [convex_iff_add_mem]
  intro g₁ hg₁ g₂ hg₂ s t hs ht hst
  rw [spectralSourceSet_eq_range b hμne] at hg₁ hg₂ ⊢
  obtain ⟨v₁, hv₁, hc₁⟩ := hg₁
  obtain ⟨v₂, hv₂, hc₂⟩ := hg₂
  refine ⟨s • v₁ + t • v₂, ?_, fun n ↦ ?_⟩
  · calc
      ‖s • v₁ + t • v₂‖ ≤ ‖s • v₁‖ + ‖t • v₂‖ := norm_add_le _ _
      _ = s * ‖v₁‖ + t * ‖v₂‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg hs, Real.norm_of_nonneg ht]
      _ ≤ s * r + t * r :=
        add_le_add (mul_le_mul_of_nonneg_left hv₁ hs) (mul_le_mul_of_nonneg_left hv₂ ht)
      _ = r := by rw [← add_mul, hst, one_mul]
  · simp only [map_add, map_smul, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, hc₁ n, hc₂ n]
    ring

/-- Explicit norm bound on elements of `b.spectralSourceSet μ r p` from a uniform multiplier bound
`∀ n, |μ n| ≤ C`. -/
theorem norm_le_of_mem_spectralSourceSet (b : HilbertBasis ℕ ℝ H) {μ : ℕ → ℝ}
    (hμne : ∀ n, μ n ≠ 0) {C r p : ℝ} (hC : 0 ≤ C) (hbound : ∀ n, |μ n| ≤ C)
    (hp : 0 ≤ p) {g : H} (hg : g ∈ b.spectralSourceSet μ r p) :
    ‖g‖ ≤ C ^ (p / 2) * r := by
  rw [spectralSourceSet_eq_range b hμne] at hg
  obtain ⟨v, hv, hcoord⟩ := hg
  have hr : 0 ≤ r := (norm_nonneg v).trans hv
  have hsq_le : ‖g‖ ^ 2 ≤ (C ^ (p / 2) * r) ^ 2 := by
    rw [← (b.hasSum_repr_sq g).tsum_eq, mul_pow, ← Real.rpow_two (C ^ (p / 2)),
      ← Real.rpow_mul hC, div_mul_cancel₀ _ (by norm_num)]
    calc
      ∑' n : ℕ, (b.repr g n) ^ 2 ≤ ∑' n : ℕ, C ^ p * (b.repr v n) ^ 2 := by
        refine (b.hasSum_repr_sq g).summable.tsum_le_tsum (fun n ↦ ?_)
          ((b.hasSum_repr_sq v).summable.mul_left _)
        rw [hcoord n, mul_pow, ← Real.rpow_two (|μ n| ^ (p / 2)),
          ← Real.rpow_mul (abs_nonneg _), div_mul_cancel₀ _ (by norm_num)]
        exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (abs_nonneg _) (hbound n) hp)
          (sq_nonneg _)
      _ = C ^ p * ‖v‖ ^ 2 := by rw [tsum_mul_left, (b.hasSum_repr_sq v).tsum_eq]
      _ ≤ C ^ p * r ^ 2 :=
        mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith [norm_nonneg v]) hv)
          (Real.rpow_nonneg hC _)
  nlinarith [norm_nonneg g, mul_nonneg (Real.rpow_nonneg hC (p / 2)) hr]

/-- Every spectral source ellipsoid `b.spectralSourceSet μ r p` (`0 ≤ p`) is norm-bounded when
`μ n → 0`. -/
theorem bddAbove_norm_spectralSourceSet (b : HilbertBasis ℕ ℝ H) {μ : ℕ → ℝ}
    (hμne : ∀ n, μ n ≠ 0) (hμtend : Tendsto μ atTop (𝓝 0)) (r p : ℝ)
    (hp : 0 ≤ p) : ∃ K : ℝ, ∀ g ∈ b.spectralSourceSet μ r p, ‖g‖ ≤ K := by
  obtain ⟨C, hC⟩ := bddAbove_abs_of_tendsto_cofinite_zero (Nat.cofinite_eq_atTop ▸ hμtend)
  have hC_nonneg : 0 ≤ C := (abs_nonneg (μ 0)).trans (hC ⟨0, rfl⟩)
  exact ⟨C ^ (p / 2) * r, fun g hg ↦
    b.norm_le_of_mem_spectralSourceSet hμne hC_nonneg (fun n ↦ hC ⟨n, rfl⟩) hp hg⟩

/-- **Universal Hölder upper bound (Tautenhahn)**: for all `0 < r`, `0 < p`, `0 < δ`, the
one-point modulus of continuity on `b.spectralSourceSet μ r p` satisfies
`T.onePointModulus δ (b.spectralSourceSet μ r p) ≤ r ^ (2 / (p + 2)) * δ ^ (p / (p + 2))`. -/
theorem onePointModulus_spectralSourceSet_le (b : HilbertBasis ℕ ℝ H) {T : H →L[ℝ] H}
    {μ : ℕ → ℝ} (hμne : ∀ n, μ n ≠ 0) (hT : ∀ n, T (b n) = μ n • b n)
    {r p δ : ℝ} (hr : 0 < r) (hp : 0 < p) (hδ : 0 < δ) :
    T.onePointModulus δ (b.spectralSourceSet μ r p) ≤ r ^ (2 / (p + 2)) * δ ^ (p / (p + 2)) := by
  rw [ContinuousLinearMap.onePointModulus_def]
  refine Real.sSup_le ?_ (mul_nonneg (Real.rpow_nonneg hr.le _) (Real.rpow_nonneg hδ.le _))
  rintro _ ⟨g, hg, hTg, rfl⟩
  rw [spectralSourceSet_eq_range b hμne] at hg
  obtain ⟨v, hv_norm, hcoord⟩ := hg
  let θ : ℝ := (p + 2) / 2
  let θ' : ℝ := (p + 2) / p
  have hθ_gt : 1 < θ := by dsimp [θ]; rw [one_lt_div (by norm_num)]; linarith
  have hconj : θ.HolderConjugate θ' := by
    rw [Real.holderConjugate_iff]; exact ⟨hθ_gt, by dsimp [θ, θ']; field_simp; ring⟩
  let u : ℕ → ℝ := fun n ↦ ((b.repr v n) ^ 2) ^ (1 / θ)
  let w : ℕ → ℝ := fun n ↦ ((b.repr (T g) n) ^ 2) ^ (1 / θ')
  have hu_pow : (fun n ↦ (u n) ^ θ) = fun n ↦ (b.repr v n) ^ 2 := by
    ext n; dsimp [u]; rw [← Real.rpow_mul (sq_nonneg _), one_div_mul_cancel hconj.ne_zero,
      Real.rpow_one]
  have hw_pow : (fun n ↦ (w n) ^ θ') = fun n ↦ (b.repr (T g) n) ^ 2 := by
    ext n; dsimp [w]; rw [← Real.rpow_mul (sq_nonneg _), one_div_mul_cancel hconj.symm.ne_zero,
      Real.rpow_one]
  have hsum_u : Summable fun n ↦ (u n) ^ θ := by rw [hu_pow]; exact (b.hasSum_repr_sq v).summable
  have hsum_w : Summable fun n ↦ (w n) ^ θ' := by
    rw [hw_pow]; exact (b.hasSum_repr_sq (T g)).summable
  have huw_eq : ∀ n, u n * w n = (b.repr g n) ^ 2 := fun n ↦ by
    have hμ_pos : 0 < |μ n| := abs_pos.mpr (hμne n)
    have hTcoord : (b.repr (T g) n) ^ 2 = |μ n| ^ (p + 2) * (b.repr v n) ^ 2 := by
      rw [repr_apply_of_apply_basis b hT g n, hcoord n, ← mul_assoc, mul_pow, mul_pow,
        ← sq_abs (μ n), ← Real.rpow_two (|μ n| ^ (p / 2)), ← Real.rpow_mul hμ_pos.le,
        div_mul_cancel₀ _ (by norm_num), ← Real.rpow_two |μ n|, ← Real.rpow_add hμ_pos,
        add_comm 2 p]
    have hg_sq : (b.repr g n) ^ 2 = |μ n| ^ p * (b.repr v n) ^ 2 := by
      rw [hcoord n, mul_pow, ← Real.rpow_two (|μ n| ^ (p / 2)),
        ← Real.rpow_mul hμ_pos.le, div_mul_cancel₀ _ (by norm_num)]
    rw [hg_sq]
    by_cases hgn : b.repr v n = 0
    · simp [u, w, hgn, hTcoord, hconj.inv_ne_zero, hconj.symm.inv_ne_zero]
    · have hsq_pos : 0 < (b.repr v n) ^ 2 := sq_pos_of_ne_zero hgn
      dsimp [u, w]
      rw [hTcoord, Real.mul_rpow (Real.rpow_nonneg hμ_pos.le _) hsq_pos.le,
        ← Real.rpow_mul hμ_pos.le, show (p + 2) * (1 / θ') = p by dsimp [θ']; field_simp,
        mul_comm (|μ n| ^ p), ← mul_assoc, ← Real.rpow_add hsq_pos,
        hconj.one_div_add_one_div, div_one, Real.rpow_one, mul_comm]
  have hholder := Real.inner_le_Lp_mul_Lq_tsum_of_nonneg hconj
    (fun n ↦ Real.rpow_nonneg (sq_nonneg _) _) (fun n ↦ Real.rpow_nonneg (sq_nonneg _) _)
    hsum_u hsum_w
  rw [tsum_congr huw_eq, (b.hasSum_repr_sq g).tsum_eq, hu_pow, (b.hasSum_repr_sq v).tsum_eq,
    hw_pow, (b.hasSum_repr_sq (T g)).tsum_eq] at hholder
  have h1 : (‖v‖ ^ 2) ^ (1 / θ) ≤ (r ^ 2) ^ (1 / θ) := Real.rpow_le_rpow (sq_nonneg _)
    (sq_le_sq' (by linarith [norm_nonneg v]) hv_norm) hconj.one_div_nonneg
  have h2 : (‖T g‖ ^ 2) ^ (1 / θ') ≤ (δ ^ 2) ^ (1 / θ') := Real.rpow_le_rpow (sq_nonneg _)
    (sq_le_sq' (by linarith [norm_nonneg (T g)]) hTg) hconj.symm.one_div_nonneg
  have hr_pow : (r ^ 2) ^ (1 / θ) = (r ^ (2 / (p + 2))) ^ 2 := by
    rw [← Real.rpow_two r, ← Real.rpow_mul hr.le, ← Real.rpow_two (r ^ (2 / (p + 2))),
      ← Real.rpow_mul hr.le]; congr 1; dsimp [θ]; field_simp
  have hδ_pow : (δ ^ 2) ^ (1 / θ') = (δ ^ (p / (p + 2))) ^ 2 := by
    rw [← Real.rpow_two δ, ← Real.rpow_mul hδ.le, ← Real.rpow_two (δ ^ (p / (p + 2))),
      ← Real.rpow_mul hδ.le]; congr 1; dsimp [θ']; field_simp
  have hsq_bound : ‖g‖ ^ 2 ≤ (r ^ (2 / (p + 2)) * δ ^ (p / (p + 2))) ^ 2 := calc
    ‖g‖ ^ 2 ≤ (‖v‖ ^ 2) ^ (1 / θ) * (‖T g‖ ^ 2) ^ (1 / θ') := hholder
    _ ≤ (r ^ 2) ^ (1 / θ) * (δ ^ 2) ^ (1 / θ') :=
      mul_le_mul h1 h2 (Real.rpow_nonneg (sq_nonneg _) _) (Real.rpow_nonneg (sq_nonneg _) _)
    _ = (r ^ (2 / (p + 2)) * δ ^ (p / (p + 2))) ^ 2 := by rw [hr_pow, hδ_pow, mul_pow]
  nlinarith [norm_nonneg g, mul_nonneg (Real.rpow_nonneg hr.le (2 / (p + 2)))
    (Real.rpow_nonneg hδ.le (p / (p + 2)))]

/-- The real spectrum of a bounded diagonal operator `b.diagonalCLM ν hν` equals the closure of the
range of `ν`. -/
theorem spectrum_diagonalCLM {ι : Type*} (b : HilbertBasis ι ℝ H) (ν : ι → ℝ)
    (hν : BddAbove (Set.range fun i ↦ |ν i|)) :
    spectrum ℝ (b.diagonalCLM ν hν) = closure (Set.range ν) := by
  let U : lp (fun _ : ι ↦ ℝ) 2 ≃L[ℝ] H := b.repr.symm.toContinuousLinearEquiv
  let e : (lp (fun _ : ι ↦ ℝ) 2 →L[ℝ] lp (fun _ : ι ↦ ℝ) 2) ≃ₐ[ℝ] (H →L[ℝ] H) :=
    U.conjContinuousAlgEquiv.toAlgEquiv
  let d : ℓ^∞(ι, ℝ) := ⟨ν, memℓp_infty_of_bddAbove_abs hν⟩
  have he : e (lp.diagonalCLM (p := 2) d) = b.diagonalCLM ν hν := by
    change U.conjContinuousAlgEquiv (lp.diagonalCLM (p := 2) d) = b.diagonalCLM ν hν
    rw [ContinuousLinearEquiv.conjContinuousAlgEquiv_apply, diagonalCLM_def]
    rfl
  rw [← he, AlgEquiv.spectrum_eq, lp.spectrum_diagonalCLM]
  simp only [d, lp.coe_mk]

private lemma tendsto_abs_rpow_nhds_zero {μ : ℕ → ℝ} (hμtend : Tendsto μ atTop (𝓝 0))
    (q : ℝ) (hq : 0 < q) : Tendsto (fun n ↦ |μ n| ^ q) atTop (𝓝 0) :=
  (by simpa using hμtend.abs : Tendsto (fun n ↦ |μ n|) atTop (𝓝 0)).rpow_const_nhds_zero hq

/-- Characterization of nonzero points in the spectrum of `b.diagonalCLM (fun n ↦ |μ n| ^ (p + 2))`
when `μ n → 0` and `0 < p`: a nonzero real `c` belongs to the spectrum iff `|μ n| ^ (p + 2) = c`
for some `n : ℕ`. -/
theorem mem_spectrum_diagonalCLM_rpow_iff (b : HilbertBasis ℕ ℝ H) {μ : ℕ → ℝ}
    (hμtend : Tendsto μ atTop (𝓝 0)) {p : ℝ} (hp : 0 < p)
    (hbdd : BddAbove (Set.range fun n ↦ |(|μ n| ^ (p + 2))|)) {c : ℝ} (hc : c ≠ 0) :
    c ∈ spectrum ℝ (b.diagonalCLM (fun n ↦ |μ n| ^ (p + 2)) hbdd) ↔
      ∃ n : ℕ, |μ n| ^ (p + 2) = c := by
  rw [b.spectrum_diagonalCLM]
  constructor
  · intro hmem
    by_contra hnone; push Not at hnone
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp
      (tendsto_abs_rpow_nhds_zero hμtend (p + 2) (by positivity)) (|c| / 2) (by positivity)
    let K : Set ℝ := ((fun n ↦ |μ n| ^ (p + 2)) '' Set.Iio N) ∪ Metric.closedBall 0 (|c| / 2)
    have hK_closed : IsClosed K :=
      ((Set.finite_lt_nat N).image _).isClosed.union Metric.isClosed_closedBall
    have hK_sub : Set.range (fun n ↦ |μ n| ^ (p + 2)) ⊆ K := by
      rintro _ ⟨n, rfl⟩
      by_cases hn : n < N
      · exact Or.inl ⟨n, hn, rfl⟩
      · refine Or.inr ?_
        simpa [Metric.mem_closedBall, dist_zero_right] using (hN n (not_lt.mp hn)).le
    rcases closure_minimal hK_sub hK_closed hmem with ⟨n, -, hn_eq⟩ | hball
    · exact hnone n hn_eq
    · rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hball
      linarith [abs_pos.mpr hc]
  · rintro ⟨n, rfl⟩; exact subset_closure ⟨n, rfl⟩

/-- Spectral membership equivalence specialized to `(δ / r) ^ 2` when `δ / r ≠ 0`. -/
theorem sq_div_mem_spectrum_diagonalCLM_rpow_iff (b : HilbertBasis ℕ ℝ H) {μ : ℕ → ℝ}
    (hμtend : Tendsto μ atTop (𝓝 0)) {p : ℝ} (hp : 0 < p)
    (hbdd : BddAbove (Set.range fun n ↦ |(|μ n| ^ (p + 2))|)) {δ r : ℝ} (hdr : δ / r ≠ 0) :
    (δ / r) ^ 2 ∈ spectrum ℝ (b.diagonalCLM (fun n ↦ |μ n| ^ (p + 2)) hbdd) ↔
      ∃ n : ℕ, |μ n| ^ (p + 2) = (δ / r) ^ 2 :=
  b.mem_spectrum_diagonalCLM_rpow_iff hμtend hp hbdd (pow_ne_zero 2 hdr)

private lemma mem_spectralSourceSet_rpow_basis (b : HilbertBasis ℕ ℝ H) {μ : ℕ → ℝ}
    (hμne : ∀ n, μ n ≠ 0) {r : ℝ} (hr : 0 ≤ r) (p : ℝ) (k : ℕ) :
    ((r * |μ k| ^ (p / 2)) • b k) ∈ b.spectralSourceSet μ r p := by
  rw [spectralSourceSet_eq_range b hμne]
  refine ⟨r • b k, ?_, fun j ↦ ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg hr, b.orthonormal.1 k, mul_one]
  · classical
    simp only [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, b.repr_self, lp.single_apply,
      Pi.single_apply]
    by_cases hj : j = k <;> simp [hj, mul_comm]

private lemma norm_apply_rpow_basis (b : HilbertBasis ℕ ℝ H) {T : H →L[ℝ] H} {μ : ℕ → ℝ}
    (hμne : ∀ n, μ n ≠ 0) (hT : ∀ n, T (b n) = μ n • b n) {r : ℝ} (hr : 0 ≤ r) (p : ℝ)
    (k : ℕ) :
    ‖T ((r * |μ k| ^ (p / 2)) • b k)‖ = r * |μ k| ^ ((p + 2) / 2) := by
  have hμ_pos : 0 < |μ k| := abs_pos.mpr (hμne k)
  have hTg_eq : T ((r * |μ k| ^ (p / 2)) • b k) = (r * |μ k| ^ (p / 2) * μ k) • b k := by
    rw [map_smul, hT k, smul_smul]
  rw [hTg_eq, norm_smul, b.orthonormal.1 k, mul_one, Real.norm_eq_abs, abs_mul, abs_mul,
    abs_of_nonneg hr, abs_of_nonneg (Real.rpow_nonneg hμ_pos.le _), mul_assoc]
  nth_rw 2 [← Real.rpow_one |μ k|]
  rw [← Real.rpow_add hμ_pos, show p / 2 + 1 = (p + 2) / 2 by ring]

private lemma norm_rpow_basis (b : HilbertBasis ℕ ℝ H) {r : ℝ} (hr : 0 ≤ r) (p : ℝ) {μ : ℕ → ℝ}
    (k : ℕ) : ‖(r * |μ k| ^ (p / 2)) • b k‖ = r * |μ k| ^ (p / 2) := by
  rw [norm_smul, b.orthonormal.1 k, mul_one, Real.norm_eq_abs, abs_mul, abs_of_nonneg hr,
    abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]

private lemma rpow_half_add_two_sq (x p : ℝ) : (|x| ^ ((p + 2) / 2)) ^ 2 = |x| ^ (p + 2) := by
  rw [← Real.rpow_two (|x| ^ ((p + 2) / 2)), ← Real.rpow_mul (abs_nonneg _),
    div_mul_cancel₀ _ (by norm_num)]

/-- **Exact Tautenhahn formula on the spectrum (one-point modulus)**: if
`|μ n| ^ (p + 2) = (δ / r) ^ 2` for some `n : ℕ`, then
`T.onePointModulus δ (b.spectralSourceSet μ r p) = r ^ (2 / (p + 2)) * δ ^ (p / (p + 2))`. -/
theorem onePointModulus_spectralSourceSet_eq (b : HilbertBasis ℕ ℝ H) {T : H →L[ℝ] H}
    {μ : ℕ → ℝ} (hμne : ∀ n, μ n ≠ 0) (hμtend : Tendsto μ atTop (𝓝 0))
    (hT : ∀ n, T (b n) = μ n • b n) {r p δ : ℝ} (hr : 0 < r) (hp : 0 < p) (hδ : 0 < δ)
    (hex : ∃ n : ℕ, |μ n| ^ (p + 2) = (δ / r) ^ 2) :
    T.onePointModulus δ (b.spectralSourceSet μ r p) =
      r ^ (2 / (p + 2)) * δ ^ (p / (p + 2)) := by
  apply le_antisymm (b.onePointModulus_spectralSourceSet_le hμne hT hr hp hδ)
  obtain ⟨n, hn⟩ := hex
  have hμ_pos : 0 < |μ n| := abs_pos.mpr (hμne n)
  let g : H := (r * |μ n| ^ (p / 2)) • b n
  have hμ_sq : (|μ n| ^ ((p + 2) / 2)) ^ 2 = (δ / r) ^ 2 := by rw [rpow_half_add_two_sq, hn]
  have hμ_eq : |μ n| ^ ((p + 2) / 2) = δ / r := by
    nlinarith [Real.rpow_nonneg hμ_pos.le ((p + 2) / 2), div_nonneg hδ.le hr.le]
  have hδ_eq : δ = r * |μ n| ^ ((p + 2) / 2) := by rw [hμ_eq, mul_div_cancel₀ _ hr.ne']
  have hTg : ‖T g‖ ≤ δ := by rw [b.norm_apply_rpow_basis hμne hT hr.le p n, ← hδ_eq]
  have hnorm_g : ‖g‖ = r ^ (2 / (p + 2)) * δ ^ (p / (p + 2)) := by
    rw [b.norm_rpow_basis hr.le p n, hδ_eq, Real.mul_rpow hr.le (Real.rpow_nonneg hμ_pos.le _),
      ← Real.rpow_mul hμ_pos.le, ← mul_assoc, ← Real.rpow_add hr,
      show 2 / (p + 2) + p / (p + 2) = 1 by field_simp; ring, Real.rpow_one,
      show (p + 2) / 2 * (p / (p + 2)) = p / 2 by field_simp]
  have hbdd := T.bddAbove_onePointModulus δ
    (b.bddAbove_norm_spectralSourceSet hμne hμtend r p hp.le)
  rw [← hnorm_g]
  exact T.le_onePointModulus δ hbdd (b.mem_spectralSourceSet_rpow_basis hμne hr.le p n) hTg

/-- **Exact Tautenhahn formula on the spectrum (two-point modulus at `2 * δ`)**:
if `|μ n| ^ (p + 2) = (δ / r) ^ 2` for some `n : ℕ`, then `T.modulusOfContinuity (2 * δ)`
on `b.spectralSourceSet μ r p` equals `2 * r ^ (2 / (p + 2)) * δ ^ (p / (p + 2))`. -/
theorem modulusOfContinuity_two_mul_spectralSourceSet_eq (b : HilbertBasis ℕ ℝ H) {T : H →L[ℝ] H}
    {μ : ℕ → ℝ} (hμne : ∀ n, μ n ≠ 0) (hμtend : Tendsto μ atTop (𝓝 0))
    (hT : ∀ n, T (b n) = μ n • b n) {r p δ : ℝ} (hr : 0 < r) (hp : 0 < p) (hδ : 0 < δ)
    (hex : ∃ n : ℕ, |μ n| ^ (p + 2) = (δ / r) ^ 2) :
    T.modulusOfContinuity (2 * δ) (b.spectralSourceSet μ r p) =
      2 * r ^ (2 / (p + 2)) * δ ^ (p / (p + 2)) := by
  rw [T.modulusOfContinuity_two_mul_eq_two_mul_onePointModulus δ (b.spectralSourceSet μ r p)
    (b.zero_mem_spectralSourceSet μ hr.le p) (fun _ h ↦ b.neg_mem_spectralSourceSet μ r p h)
    (b.convex_spectralSourceSet hμne r p) hδ.le
    (b.bddAbove_norm_spectralSourceSet hμne hμtend r p hp.le)]
  rw [b.onePointModulus_spectralSourceSet_eq hμne hμtend hT hr hp hδ hex, mul_assoc]

/-- **Exact Tautenhahn formula on the spectrum (two-point modulus at `δ`)**:
if `|μ n| ^ (p + 2) = ((δ / 2) / r) ^ 2` for some `n : ℕ`, then `T.modulusOfContinuity δ` on
`b.spectralSourceSet μ r p` equals `2 ^ (2 / (p + 2)) * r ^ (2 / (p + 2)) * δ ^ (p / (p + 2))`.
-/
theorem modulusOfContinuity_spectralSourceSet_eq (b : HilbertBasis ℕ ℝ H) {T : H →L[ℝ] H}
    {μ : ℕ → ℝ} (hμne : ∀ n, μ n ≠ 0) (hμtend : Tendsto μ atTop (𝓝 0))
    (hT : ∀ n, T (b n) = μ n • b n) {r p δ : ℝ} (hr : 0 < r) (hp : 0 < p) (hδ : 0 < δ)
    (hex : ∃ n : ℕ, |μ n| ^ (p + 2) = ((δ / 2) / r) ^ 2) :
    T.modulusOfContinuity δ (b.spectralSourceSet μ r p) =
      2 ^ (2 / (p + 2)) * r ^ (2 / (p + 2)) * δ ^ (p / (p + 2)) := by
  have h2δ : δ = 2 * (δ / 2) := by ring
  rw [h2δ, b.modulusOfContinuity_two_mul_spectralSourceSet_eq hμne hμtend hT hr hp
    (half_pos hδ) hex, ← h2δ, Real.div_rpow hδ.le (by norm_num : (0 : ℝ) ≤ 2)]
  have hpow2 : (2 : ℝ) * r ^ (2 / (p + 2)) * (δ ^ (p / (p + 2)) / (2 : ℝ) ^ (p / (p + 2))) =
      ((2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (-(p / (p + 2)))) * r ^ (2 / (p + 2)) *
        δ ^ (p / (p + 2)) := by
    rw [Real.rpow_one, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_eq_mul_inv]; ring
  rw [hpow2, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
    show 1 + -(p / (p + 2)) = 2 / (p + 2) by field_simp; ring]

private lemma bddAbove_rpow_half_add_two {μ : ℕ → ℝ} (hμtend : Tendsto μ atTop (𝓝 0))
    {p : ℝ} (hp : 0 < p) : BddAbove (Set.range fun n ↦ |μ n| ^ ((p + 2) / 2)) := by
  obtain ⟨C, hC⟩ := bddAbove_abs_of_tendsto_cofinite_zero
    (Nat.cofinite_eq_atTop ▸ tendsto_abs_rpow_nhds_zero hμtend ((p + 2) / 2) (by positivity))
  exact ⟨C, by rintro _ ⟨n, rfl⟩; exact (le_abs_self _).trans (hC ⟨n, rfl⟩)⟩

/-- Spectral gap bracketing lemma: for `0 < r`, `0 < p`, and
`0 < δ ≤ r * (⨆ n, |μ n| ^ ((p + 2) / 2))`, there exists `n : ℕ` such that
`|μ (n + 1)| ^ (p + 2) ≤ (δ / r) ^ 2 ≤ |μ n| ^ (p + 2)`. -/
theorem exists_rpow_le_sq_div_le_rpow {μ : ℕ → ℝ} (hμne : ∀ n, μ n ≠ 0)
    (hμtend : Tendsto μ atTop (𝓝 0)) {r p δ : ℝ} (hr : 0 < r) (hp : 0 < p) (hδ : 0 < δ)
    (hδle : δ ≤ r * (⨆ n, |μ n| ^ ((p + 2) / 2))) :
    ∃ n : ℕ, |μ (n + 1)| ^ (p + 2) ≤ (δ / r) ^ 2 ∧ (δ / r) ^ 2 ≤ |μ n| ^ (p + 2) := by
  classical
  let f : ℕ → ℝ := fun n ↦ |μ n| ^ ((p + 2) / 2)
  have hf_pos : ∀ n, 0 < f n := fun n ↦ Real.rpow_pos_of_pos (abs_pos.mpr (hμne n)) _
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp
    (tendsto_abs_rpow_nhds_zero hμtend ((p + 2) / 2) (by positivity)) (f 0) (hf_pos 0)
  let s : Finset ℕ := Finset.range (N + 1)
  obtain ⟨n₀, -, hn₀_max⟩ := s.exists_mem_eq_sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩ f
  have hsup_eq : ⨆ n, f n = f n₀ := by
    apply le_antisymm _ (le_ciSup (bddAbove_rpow_half_add_two hμtend hp) n₀)
    refine ciSup_le fun n ↦ ?_; change f n ≤ f n₀; rw [← hn₀_max]
    by_cases hn : n < N + 1
    · exact Finset.le_sup' f (Finset.mem_range.mpr hn)
    · have hdist := hN n (by omega)
      rw [dist_zero_right, Real.norm_of_nonneg (hf_pos n).le] at hdist
      exact hdist.le.trans (Finset.le_sup' f (Finset.mem_range.mpr (Nat.succ_pos N)))
  have hδr_le : δ / r ≤ f n₀ := by rw [div_le_iff₀ hr, mul_comm, ← hsup_eq]; exact hδle
  have hsq_le : (δ / r) ^ 2 ≤ |μ n₀| ^ (p + 2) := by
    have hsq := sq_le_sq' (by linarith [div_pos hδ hr]) hδr_le; rwa [rpow_half_add_two_sq] at hsq
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp
    (tendsto_abs_rpow_nhds_zero hμtend (p + 2) (by positivity))
    ((δ / r) ^ 2) (sq_pos_of_pos (div_pos hδ hr))
  have hex_lt : ∃ k : ℕ, n₀ ≤ k ∧ |μ k| ^ (p + 2) < (δ / r) ^ 2 := by
    refine ⟨max n₀ M, le_max_left _ _, ?_⟩
    have hdist := hM (max n₀ M) (le_max_right _ _)
    rwa [dist_zero_right, Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)] at hdist
  let k := Nat.find hex_lt
  have hk_spec : n₀ ≤ k ∧ |μ k| ^ (p + 2) < (δ / r) ^ 2 := Nat.find_spec hex_lt
  have hk_gt : n₀ < k := by
    by_contra hk_le; rw [le_antisymm (not_lt.mp hk_le) hk_spec.1] at hk_spec; linarith
  refine ⟨k - 1, ?_, ?_⟩
  · rw [Nat.sub_add_cancel (Nat.one_le_of_lt hk_gt)]; exact hk_spec.2.le
  · have hmin := Nat.find_min hex_lt (show k - 1 < k by omega)
    push Not at hmin; exact hmin (by omega)

/-- **Two-sided gap bound off the spectrum (one-point modulus, arbitrary ratio lower bound)**:
for `0 < r`, `0 < p`, `0 < δ ≤ r * (⨆ n, |μ n| ^ ((p + 2) / 2))`, and any uniform lower bound
`c_inf ≤ (|μ (n + 1)| / |μ n|) ^ (p / 2)`, `T.onePointModulus δ (b.spectralSourceSet μ r p)`
lies between `c_inf * r ^ (2 / (p + 2)) * δ ^ (p / (p + 2))` and
`r ^ (2 / (p + 2)) * δ ^ (p / (p + 2))`. -/
theorem onePointModulus_spectralSourceSet_two_sided_of_le (b : HilbertBasis ℕ ℝ H) {T : H →L[ℝ] H}
    {μ : ℕ → ℝ} (hμne : ∀ n, μ n ≠ 0) (hμtend : Tendsto μ atTop (𝓝 0))
    (hT : ∀ n, T (b n) = μ n • b n) {r p δ c_inf : ℝ} (hr : 0 < r) (hp : 0 < p) (hδ : 0 < δ)
    (hδle : δ ≤ r * (⨆ n, |μ n| ^ ((p + 2) / 2)))
    (hc_inf : ∀ n, c_inf ≤ (|μ (n + 1)| / |μ n|) ^ (p / 2)) :
    c_inf * r ^ (2 / (p + 2)) * δ ^ (p / (p + 2)) ≤
        T.onePointModulus δ (b.spectralSourceSet μ r p) ∧
      T.onePointModulus δ (b.spectralSourceSet μ r p) ≤
        r ^ (2 / (p + 2)) * δ ^ (p / (p + 2)) := by
  refine ⟨?_, b.onePointModulus_spectralSourceSet_le hμne hT hr hp hδ⟩
  by_cases hc0 : c_inf ≤ 0
  · exact (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hc0
      (Real.rpow_nonneg hr.le _)) (Real.rpow_nonneg hδ.le _)).trans
      (T.onePointModulus_nonneg δ (b.spectralSourceSet μ r p))
  · have hc_pos : 0 < c_inf := lt_of_not_ge hc0
    obtain ⟨n, hn_low, hn_high⟩ := exists_rpow_le_sq_div_le_rpow hμne hμtend hr hp hδ hδle
    have hμ0 : 0 < |μ n| := abs_pos.mpr (hμne n)
    have hμ1 : 0 < |μ (n + 1)| := abs_pos.mpr (hμne (n + 1))
    let g : H := (r * |μ (n + 1)| ^ (p / 2)) • b (n + 1)
    have hTg : ‖T g‖ ≤ δ := by
      rw [b.norm_apply_rpow_basis hμne hT hr.le p (n + 1)]
      have hsq : (r * |μ (n + 1)| ^ ((p + 2) / 2)) ^ 2 ≤ δ ^ 2 := by
        rw [mul_pow, rpow_half_add_two_sq]
        exact (mul_le_mul_of_nonneg_left hn_low (sq_nonneg r)).trans_eq (by field_simp)
      nlinarith [mul_nonneg hr.le (Real.rpow_nonneg hμ1.le ((p + 2) / 2))]
    have hδ_upper : δ ≤ r * |μ n| ^ ((p + 2) / 2) := by
      have hsq : δ ^ 2 ≤ (r * |μ n| ^ ((p + 2) / 2)) ^ 2 := by
        rw [mul_pow, rpow_half_add_two_sq]
        exact (show δ ^ 2 = r ^ 2 * (δ / r) ^ 2 by field_simp).symm ▸
          mul_le_mul_of_nonneg_left hn_high (sq_nonneg r)
      nlinarith [mul_nonneg hr.le (Real.rpow_nonneg hμ0.le ((p + 2) / 2))]
    have hδ_rpow : δ ^ (p / (p + 2)) ≤ r ^ (p / (p + 2)) * |μ n| ^ (p / 2) := by
      have h1 := Real.rpow_le_rpow hδ.le hδ_upper (by positivity : 0 ≤ p / (p + 2))
      rw [Real.mul_rpow hr.le (Real.rpow_nonneg hμ0.le _), ← Real.rpow_mul hμ0.le,
        show (p + 2) / 2 * (p / (p + 2)) = p / 2 by field_simp] at h1
      exact h1
    have hlow : c_inf * r ^ (2 / (p + 2)) * δ ^ (p / (p + 2)) ≤ ‖g‖ := by
      have hc_n : c_inf ≤ |μ (n + 1)| ^ (p / 2) / |μ n| ^ (p / 2) := by
        have hdiv := hc_inf n; rwa [Real.div_rpow hμ1.le hμ0.le] at hdiv
      have hr_pow : r ^ (2 / (p + 2)) * r ^ (p / (p + 2)) = r := by
        rw [← Real.rpow_add hr, show 2 / (p + 2) + p / (p + 2) = 1 by field_simp; ring,
          Real.rpow_one]
      calc
        c_inf * r ^ (2 / (p + 2)) * δ ^ (p / (p + 2))
            ≤ c_inf * (r ^ (2 / (p + 2)) * (r ^ (p / (p + 2)) * |μ n| ^ (p / 2))) := by
              rw [mul_assoc c_inf]
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hδ_rpow (Real.rpow_nonneg hr.le _)) hc_pos.le
        _ = c_inf * (r * |μ n| ^ (p / 2)) := by rw [← mul_assoc (r ^ (2 / (p + 2))), hr_pow]
        _ ≤ (|μ (n + 1)| ^ (p / 2) / |μ n| ^ (p / 2)) * (r * |μ n| ^ (p / 2)) :=
              mul_le_mul_of_nonneg_right hc_n (mul_nonneg hr.le (Real.rpow_nonneg hμ0.le _))
        _ = r * |μ (n + 1)| ^ (p / 2) := by
              have hne : |μ n| ^ (p / 2) ≠ 0 := (Real.rpow_pos_of_pos hμ0 _).ne'
              field_simp
        _ = ‖g‖ := (b.norm_rpow_basis hr.le p (n + 1)).symm
    have hbdd := T.bddAbove_onePointModulus δ
      (b.bddAbove_norm_spectralSourceSet hμne hμtend r p hp.le)
    exact hlow.trans (T.le_onePointModulus δ hbdd
      (b.mem_spectralSourceSet_rpow_basis hμne hr.le p (n + 1)) hTg)

/-- **Two-sided gap bound off the spectrum (one-point modulus, infimum ratio constant)**. -/
theorem onePointModulus_spectralSourceSet_two_sided_iInf (b : HilbertBasis ℕ ℝ H) {T : H →L[ℝ] H}
    {μ : ℕ → ℝ} (hμne : ∀ n, μ n ≠ 0) (hμtend : Tendsto μ atTop (𝓝 0))
    (hT : ∀ n, T (b n) = μ n • b n) {r p δ : ℝ} (hr : 0 < r) (hp : 0 < p) (hδ : 0 < δ)
    (hδle : δ ≤ r * (⨆ n, |μ n| ^ ((p + 2) / 2))) :
    (⨅ n, (|μ (n + 1)| / |μ n|) ^ (p / 2)) * r ^ (2 / (p + 2)) * δ ^ (p / (p + 2)) ≤
        T.onePointModulus δ (b.spectralSourceSet μ r p) ∧
      T.onePointModulus δ (b.spectralSourceSet μ r p) ≤
        r ^ (2 / (p + 2)) * δ ^ (p / (p + 2)) := by
  have hbdd_below : BddBelow (Set.range fun n ↦ (|μ (n + 1)| / |μ n|) ^ (p / 2)) :=
    ⟨0, by rintro _ ⟨n, rfl⟩; exact Real.rpow_nonneg (div_nonneg (abs_nonneg _) (abs_nonneg _)) _⟩
  exact b.onePointModulus_spectralSourceSet_two_sided_of_le hμne hμtend hT hr hp hδ hδle
    fun n ↦ ciInf_le hbdd_below n

/-- **Two-sided gap bound off the spectrum (two-point modulus at `2 * δ`, arbitrary ratio lower
bound)**. -/
theorem modulusOfContinuity_two_mul_spectralSourceSet_two_sided_of_le (b : HilbertBasis ℕ ℝ H)
    {T : H →L[ℝ] H} {μ : ℕ → ℝ} (hμne : ∀ n, μ n ≠ 0) (hμtend : Tendsto μ atTop (𝓝 0))
    (hT : ∀ n, T (b n) = μ n • b n) {r p δ c_inf : ℝ} (hr : 0 < r) (hp : 0 < p) (hδ : 0 < δ)
    (hδle : δ ≤ r * (⨆ n, |μ n| ^ ((p + 2) / 2)))
    (hc_inf : ∀ n, c_inf ≤ (|μ (n + 1)| / |μ n|) ^ (p / 2)) :
    2 * c_inf * r ^ (2 / (p + 2)) * δ ^ (p / (p + 2)) ≤
        T.modulusOfContinuity (2 * δ) (b.spectralSourceSet μ r p) ∧
      T.modulusOfContinuity (2 * δ) (b.spectralSourceSet μ r p) ≤
        2 * r ^ (2 / (p + 2)) * δ ^ (p / (p + 2)) := by
  rw [T.modulusOfContinuity_two_mul_eq_two_mul_onePointModulus δ (b.spectralSourceSet μ r p)
    (b.zero_mem_spectralSourceSet μ hr.le p) (fun _ h ↦ b.neg_mem_spectralSourceSet μ r p h)
    (b.convex_spectralSourceSet hμne r p) hδ.le
    (b.bddAbove_norm_spectralSourceSet hμne hμtend r p hp.le)]
  have h1 := b.onePointModulus_spectralSourceSet_two_sided_of_le hμne hμtend hT hr hp hδ hδle
    hc_inf
  constructor <;> linarith [h1.1, h1.2]

/-- **Two-sided gap bound off the spectrum (two-point modulus at `2 * δ`, infimum ratio
constant)**. -/
theorem modulusOfContinuity_two_mul_spectralSourceSet_two_sided_iInf (b : HilbertBasis ℕ ℝ H)
    {T : H →L[ℝ] H} {μ : ℕ → ℝ} (hμne : ∀ n, μ n ≠ 0) (hμtend : Tendsto μ atTop (𝓝 0))
    (hT : ∀ n, T (b n) = μ n • b n) {r p δ : ℝ} (hr : 0 < r) (hp : 0 < p) (hδ : 0 < δ)
    (hδle : δ ≤ r * (⨆ n, |μ n| ^ ((p + 2) / 2))) :
    2 * (⨅ n, (|μ (n + 1)| / |μ n|) ^ (p / 2)) * r ^ (2 / (p + 2)) * δ ^ (p / (p + 2)) ≤
        T.modulusOfContinuity (2 * δ) (b.spectralSourceSet μ r p) ∧
      T.modulusOfContinuity (2 * δ) (b.spectralSourceSet μ r p) ≤
        2 * r ^ (2 / (p + 2)) * δ ^ (p / (p + 2)) := by
  have hbdd_below : BddBelow (Set.range fun n ↦ (|μ (n + 1)| / |μ n|) ^ (p / 2)) :=
    ⟨0, by rintro _ ⟨n, rfl⟩; exact Real.rpow_nonneg (div_nonneg (abs_nonneg _) (abs_nonneg _)) _⟩
  exact b.modulusOfContinuity_two_mul_spectralSourceSet_two_sided_of_le hμne hμtend hT hr hp hδ
    hδle fun n ↦ ciInf_le hbdd_below n

end SpectralSource

/-! ### 3. Concrete Non-Vacuity and Sharpness Witnesses on `ℓ²(ℕ, ℝ)` -/

section Witnesses

private noncomputable def invSucc (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹

private theorem invSucc_def (n : ℕ) : invSucc n = ((n : ℝ) + 1)⁻¹ := rfl

private theorem invSucc_ne_zero (n : ℕ) : invSucc n ≠ 0 := by rw [invSucc_def]; positivity

private theorem tendsto_invSucc_atTop : Tendsto invSucc atTop (𝓝 0) := by
  change Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0)
  simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)

private theorem bddAbove_abs_invSucc : BddAbove (Set.range fun n ↦ |invSucc n|) :=
  bddAbove_abs_of_tendsto_cofinite_zero (Nat.cofinite_eq_atTop ▸ tendsto_invSucc_atTop)

private lemma norm_sq_add_smul_basis_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (b : HilbertBasis ℕ ℝ H) {c₀ c₁ : ℝ} (hc₀ : 0 ≤ c₀) (hc₁ : 0 ≤ c₁) :
    ‖c₀ • b 0 + c₁ • b 1‖ ^ 2 = c₀ ^ 2 + c₁ ^ 2 := by
  rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg hc₀, Real.norm_of_nonneg hc₁,
    b.orthonormal.1 0, b.orthonormal.1 1, mul_one, mul_one, inner_smul_left, inner_smul_right,
    b.orthonormal.2 (by decide), mul_zero, mul_zero]
  ring

/-- Positive exactness witness: for `T = diag((n + 1)⁻¹)` on `lp (fun _ : ℕ ↦ ℝ) 2` (`stdL2Basis`),
at `r = 1, δ = 1, p = 2`, the one-point modulus equals `1` and the two-point modulus at `2 * δ = 2`
equals `2`. -/
theorem stdL2_modulus_exact_witness :
    ∃ hbdd : BddAbove (Set.range fun n : ℕ ↦ |((n : ℝ) + 1)⁻¹|),
      let μ : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
      let T := stdL2Basis.diagonalCLM μ hbdd
      T.onePointModulus 1 (stdL2Basis.spectralSourceSet μ 1 2) = 1 ∧
        T.modulusOfContinuity 2 (stdL2Basis.spectralSourceSet μ 1 2) = 2 := by
  refine ⟨bddAbove_abs_invSucc, ?_⟩
  change
    (stdL2Basis.diagonalCLM invSucc bddAbove_abs_invSucc).onePointModulus 1
        (stdL2Basis.spectralSourceSet invSucc 1 2) = 1 ∧
      (stdL2Basis.diagonalCLM invSucc bddAbove_abs_invSucc).modulusOfContinuity 2
        (stdL2Basis.spectralSourceSet invSucc 1 2) = 2
  let T := stdL2Basis.diagonalCLM invSucc bddAbove_abs_invSucc
  have hT : ∀ n, T (stdL2Basis n) = invSucc n • stdL2Basis n := fun n ↦
    stdL2Basis.diagonalCLM_basis invSucc bddAbove_abs_invSucc n
  have hex : ∃ n : ℕ, |invSucc n| ^ ((2 : ℝ) + 2) = (1 / 1 : ℝ) ^ 2 :=
    ⟨0, by simp [invSucc_def]⟩
  have h1 := stdL2Basis.onePointModulus_spectralSourceSet_eq invSucc_ne_zero tendsto_invSucc_atTop
    hT (r := 1) (p := 2) (δ := 1) one_pos (by norm_num) one_pos hex
  have h2 := stdL2Basis.modulusOfContinuity_two_mul_spectralSourceSet_eq invSucc_ne_zero
    tendsto_invSucc_atTop hT (r := 1) (p := 2) (δ := 1) one_pos (by norm_num) one_pos hex
  norm_num at h1 h2
  exact ⟨h1, h2⟩

/-- Sharpness witness: for `T = diag((n + 1)⁻¹)` on `lp (fun _ : ℕ ↦ ℝ) 2` (`stdL2Basis`) at
`r = 1, δ = 1, p = 2`, `(1 : ℝ)` lies in
`spectrum ℝ (stdL2Basis.diagonalCLM (fun n ↦ |((n : ℝ) + 1)⁻¹| ^ (2 + 2)) _)`, yet
`T.modulusOfContinuity 1 (stdL2Basis.spectralSourceSet (fun n ↦ ((n : ℝ) + 1)⁻¹) 1 2) > 1`
(witnessed by `± (Real.sqrt 5)⁻¹ • (stdL2Basis 0 + stdL2Basis 1)` of separation
`Real.sqrt (8 / 5)`). -/
theorem stdL2_modulus_sharpness_witness :
    ∃ (hbddμ : BddAbove (Set.range fun n : ℕ ↦ |((n : ℝ) + 1)⁻¹|))
      (hbdd : BddAbove (Set.range fun n : ℕ ↦ |(|((n : ℝ) + 1)⁻¹| ^ ((2 : ℝ) + 2))|)),
      let μ : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
      let T := stdL2Basis.diagonalCLM μ hbddμ
      (1 : ℝ) ∈ spectrum ℝ (stdL2Basis.diagonalCLM (fun n ↦ |μ n| ^ ((2 : ℝ) + 2)) hbdd) ∧
        (1 : ℝ) < T.modulusOfContinuity 1 (stdL2Basis.spectralSourceSet μ 1 2) := by
  let hbdd : BddAbove (Set.range fun n ↦ |(|invSucc n| ^ ((2 : ℝ) + 2))|) :=
    bddAbove_abs_of_tendsto_cofinite_zero <| Nat.cofinite_eq_atTop ▸
      (by simpa using tendsto_invSucc_atTop.abs :
        Tendsto (fun n ↦ |invSucc n|) atTop (𝓝 0)).rpow_const_nhds_zero (by norm_num)
  refine ⟨bddAbove_abs_invSucc, hbdd, ?_, ?_⟩
  · exact (stdL2Basis.mem_spectrum_diagonalCLM_rpow_iff tendsto_invSucc_atTop (p := 2)
      (by norm_num) hbdd one_ne_zero).mpr ⟨0, by simp [invSucc_def]⟩
  · change (1 : ℝ) <
      (stdL2Basis.diagonalCLM invSucc bddAbove_abs_invSucc).modulusOfContinuity 1
        (stdL2Basis.spectralSourceSet invSucc 1 2)
    let T := stdL2Basis.diagonalCLM invSucc bddAbove_abs_invSucc
    let a : ℝ := (Real.sqrt 5)⁻¹
    let f : lp (fun _ : ℕ ↦ ℝ) 2 := a • stdL2Basis 0 + a • stdL2Basis 1
    let v : lp (fun _ : ℕ ↦ ℝ) 2 := a • stdL2Basis 0 + (2 * a) • stdL2Basis 1
    have ha_sq : a ^ 2 = 1 / 5 := by dsimp [a]; rw [inv_pow, Real.sq_sqrt (by norm_num), one_div]
    have ha_pos : 0 < a := by positivity
    have hv_norm : ‖v‖ ≤ 1 := by
      have hsq : ‖v‖ ^ 2 = 1 := by
        dsimp [v]; rw [norm_sq_add_smul_basis_eq stdL2Basis ha_pos.le (by positivity)]
        nlinarith [ha_sq]
      nlinarith [norm_nonneg v]
    have hf_mem : f ∈ stdL2Basis.spectralSourceSet invSucc 1 2 := by
      rw [spectralSourceSet_eq_range stdL2Basis invSucc_ne_zero]
      refine ⟨v, hv_norm, fun n ↦ ?_⟩
      rw [show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one]
      simp only [stdL2Basis.repr_apply_apply]
      have hinner_add : ∀ c₀ c₁ : ℝ, ⟪stdL2Basis n, c₀ • stdL2Basis 0 + c₁ • stdL2Basis 1⟫ =
          c₀ * ⟪stdL2Basis n, stdL2Basis 0⟫ + c₁ * ⟪stdL2Basis n, stdL2Basis 1⟫ := fun c₀ c₁ ↦ by
        rw [inner_add_right, inner_smul_right, inner_smul_right]
      dsimp [f, v]; rw [hinner_add a a, hinner_add a (2 * a)]
      match n with
      | 0 => rw [real_inner_self_eq_norm_sq, stdL2Basis.orthonormal.1 0, one_pow,
          stdL2Basis.orthonormal.2 (by decide), invSucc_def]; norm_num
      | 1 => rw [stdL2Basis.orthonormal.2 (by decide), real_inner_self_eq_norm_sq,
          stdL2Basis.orthonormal.1 1, one_pow, invSucc_def]; norm_num; ring
      | k + 2 => rw [stdL2Basis.orthonormal.2 (by omega), stdL2Basis.orthonormal.2 (by omega)]; simp
    have hTf : ‖T f - T (-f)‖ ≤ 1 := by
      have hTf_eq : T f = a • stdL2Basis 0 + (a / 2) • stdL2Basis 1 := by
        dsimp [f]
        rw [map_add, map_smul, map_smul, stdL2Basis.diagonalCLM_basis,
          stdL2Basis.diagonalCLM_basis, smul_smul, smul_smul,
          show invSucc 0 = 1 by simp [invSucc_def],
          show invSucc 1 = 1 / 2 by norm_num [invSucc_def], mul_one,
          show a * (1 / 2) = a / 2 by ring]
      have hTf_sq : ‖T f‖ ^ 2 = 1 / 4 := by
        rw [hTf_eq, norm_sq_add_smul_basis_eq stdL2Basis ha_pos.le (by positivity)]
        nlinarith [ha_sq]
      rw [show T f - T (-f) = (2 : ℝ) • T f by rw [map_neg, sub_neg_eq_add, two_smul],
        norm_smul, Real.norm_of_nonneg (by norm_num)]
      nlinarith [norm_nonneg (T f)]
    have hf_norm : (1 : ℝ) < ‖f - (-f)‖ := by
      have hf_sq : ‖f‖ ^ 2 = 2 / 5 := by
        dsimp [f]; rw [norm_sq_add_smul_basis_eq stdL2Basis ha_pos.le ha_pos.le]; nlinarith [ha_sq]
      rw [show f - (-f) = (2 : ℝ) • f by rw [sub_neg_eq_add, two_smul], norm_smul,
        Real.norm_of_nonneg (by norm_num)]
      nlinarith [norm_nonneg f, hf_sq]
    have hbdd_mod := T.bddAbove_modulusOfContinuity 1
      (stdL2Basis.bddAbove_norm_spectralSourceSet invSucc_ne_zero tendsto_invSucc_atTop 1 2
        (by norm_num))
    exact hf_norm.trans_le (T.le_modulusOfContinuity 1 hbdd_mod hf_mem
      (stdL2Basis.neg_mem_spectralSourceSet invSucc 1 2 hf_mem) hTf)

end Witnesses

end HilbertBasis
