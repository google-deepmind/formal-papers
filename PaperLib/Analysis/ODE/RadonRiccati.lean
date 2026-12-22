module

public import PaperLib.Analysis.ODE.MatrixRiccati
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Data.Matrix.ColumnRowPartitioned

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Order-Connected and Autonomous Radon Linearization for Matrix Riccati Equations

Building directly on the canonical rectangular matrix Riccati predicates `ODE.IsMatrixRiccatiSolOn`,
`ODE.IsMatrixRiccatiSol`, `ODE.IsRadonLinearSolOn`, and `ODE.IsRadonLinearSol` from
`PaperLib.Analysis.ODE.MatrixRiccati`, this module establishes:

1. **Entrywise derivative characterizations**: `ODE.isMatrixRiccatiSolOn_iff_entries` and
   `ODE.isRadonLinearSolOn_iff_entries`.
2. **Order-connected interval theory**: extension of uniqueness, forward unit-form correspondence,
   converse Radon reconstruction (requiring continuity only on the top-row blocks `M₁₁, M₁₂` via
   `ODE.exists_isRadonLinearSolOn_of_isMatrixRiccatiSolOn_init`), equivalence, and non-escape
   invertibility criteria from compact `[a, b]` to arbitrary `J.OrdConnected` subsets of `ℝ`.
3. **Autonomous matrix exponential specialization**: closed-form global and restricted solutions
   `NormedSpace.exp ((t - t₀) • Matrix.fromBlocks M₁₁ M₁₂ M₂₁ M₂₂) * Matrix.fromRows Q₀ P₀`,
   uniqueness identification on order-connected intervals, and autonomous Riccati lifts.
4. **Non-square autonomous and non-compact witnesses**: global `2 × 1` hyperbolic witness
   `ODE.radonTanhMatrix` proved via matrix exponentiation, plus open-interval activity and
   half-open `[0, π)` blow-up impossibility for `ODE.radonTanTwoMatrix`.

## Main declarations

* `ODE.isMatrixRiccatiSolOn_iff_entries`, `ODE.isRadonLinearSolOn_iff_entries`.
* `ODE.eqOn_of_isRadonLinearSolOn`, `ODE.IsRadonLinearSolOn.isMatrixRiccatiSolOn_mul_inv`,
  `ODE.exists_isRadonLinearSolOn_of_isMatrixRiccatiSolOn`,
  `ODE.isMatrixRiccatiSolOn_iff_exists_isRadonLinearSolOn_of_ordConnected`,
  `ODE.eqOn_of_isMatrixRiccatiSolOn`, `ODE.isUnit_fst_of_exists_isMatrixRiccatiSolOn`,
  `ODE.det_ne_zero_of_exists_isMatrixRiccatiSolOn`.
* `ODE.isRadonLinearSol_exp_smul`, `ODE.isRadonLinearSolOn_exp_smul`,
  `ODE.eq_exp_smul_of_isRadonLinearSolOn_const`, `ODE.isMatrixRiccatiSolOn_exp_smul_inv`.
* `ODE.radonTanhBlockM₁₂`, `ODE.radonTanhBlockM₁₂_def`, `ODE.radonTanhBlockM₂₁`,
  `ODE.radonTanhBlockM₂₁_def`, `ODE.radonTanhMatrix`, `ODE.radonTanhMatrix_def`,
  `ODE.radonTanhMatrix_isMatrixRiccatiSol`, `ODE.radonTanTwoBlockM₁₂`,
  `ODE.radonTanTwoBlockM₁₂_def`, `ODE.radonTanTwoBlockM₂₁`, `ODE.radonTanTwoBlockM₂₁_def`,
  `ODE.radonTanTwoMatrix`, `ODE.radonTanTwoMatrix_def`,
  `ODE.radonTanTwoMatrix_isMatrixRiccatiSolOn_Ioo`,
  `ODE.not_exists_isMatrixRiccatiSolOn_radonTanTwo_Ico`.

## References

* Maria I. Delova, Olga S. Rozanova, *The Interplay of Regularizing Factors in the Model of
  Upper Hybrid Oscillations of Cold Plasma*, arXiv:2111.07826 (2021) (source licensed under CC
  BY 4.0).
-/

public section

open Set
open scoped Matrix Matrix.Norms.Operator Topology

namespace ODE

/-! ### Private Matrix Exponential Entry Helper -/

section Helpers

section NormedBridge

attribute [local instance] Matrix.linftyOpTopologicalSpace

private noncomputable def evalEntryCLMNormed {p q : Type*} (i : p) (j : q) :
    Matrix p q ℝ →L[ℝ] ℝ where
  toFun A := A i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := (continuous_apply j).comp (continuous_apply i)

private theorem hasDerivAt_exp_smul_entries {p : Type*} [Fintype p] [DecidableEq p]
    (M : Matrix p p ℝ) (t₀ t : ℝ) (i j : p) :
    HasDerivAt (fun τ ↦ NormedSpace.exp ((τ - t₀) • M) i j)
      ((M * NormedSpace.exp ((t - t₀) • M)) i j) t := by
  have hprop := TauCeti.hasDerivAt_linearPropagator_left (p := fun _ : ℝ ↦ M)
    continuous_const t t₀
  simp_rw [TauCeti.linearPropagator_const] at hprop
  exact (evalEntryCLMNormed i j).hasFDerivAt.comp_hasDerivAt t hprop

end NormedBridge

end Helpers

/-! ### Entrywise Characterizations -/

section Entrywise

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Entrywise derivative characterization of `ODE.IsMatrixRiccatiSolOn`. -/
theorem isMatrixRiccatiSolOn_iff_entries (M₁₁ : ℝ → Matrix n n ℝ) (M₁₂ : ℝ → Matrix n m ℝ)
    (M₂₁ : ℝ → Matrix m n ℝ) (M₂₂ : ℝ → Matrix m m ℝ) (W : ℝ → Matrix m n ℝ) (J : Set ℝ) :
    IsMatrixRiccatiSolOn M₁₁ M₁₂ M₂₁ M₂₂ W J ↔
      ∀ t ∈ J, ∀ i j,
        HasDerivWithinAt (fun s ↦ W s i j)
          ((M₂₁ t + M₂₂ t * W t - W t * M₁₁ t - W t * M₁₂ t * W t) i j) J t := by
  rw [isMatrixRiccatiSolOn_iff]
  exact forall₂_congr fun _ _ ↦ hasDerivWithinAt_matrix_iff

/-- Entrywise derivative characterization of `ODE.IsRadonLinearSolOn`. -/
theorem isRadonLinearSolOn_iff_entries (M₁₁ : ℝ → Matrix n n ℝ) (M₁₂ : ℝ → Matrix n m ℝ)
    (M₂₁ : ℝ → Matrix m n ℝ) (M₂₂ : ℝ → Matrix m m ℝ)
    (Q : ℝ → Matrix n n ℝ) (P : ℝ → Matrix m n ℝ) (J : Set ℝ) :
    IsRadonLinearSolOn M₁₁ M₁₂ M₂₁ M₂₂ Q P J ↔
      (∀ t ∈ J, ∀ i j,
        HasDerivWithinAt (fun s ↦ Q s i j) ((M₁₁ t * Q t + M₁₂ t * P t) i j) J t) ∧
      (∀ t ∈ J, ∀ i j,
        HasDerivWithinAt (fun s ↦ P s i j) ((M₂₁ t * Q t + M₂₂ t * P t) i j) J t) := by
  rw [isRadonLinearSolOn_iff]
  exact and_congr (forall₂_congr fun _ _ ↦ hasDerivWithinAt_matrix_iff)
    (forall₂_congr fun _ _ ↦ hasDerivWithinAt_matrix_iff)

end Entrywise

/-! ### Order-Connected Interval Radon Linearization Theorems -/

section OrdConnectedRadon

variable {m n : Type*} [Fintype m] [Fintype n]

/-- **Uniqueness of the Radon linear Cauchy problem on an order-connected interval.**
Two solutions `(Q₁, P₁)` and `(Q₂, P₂)` of `ODE.IsRadonLinearSolOn` on an order-connected set `J`
with continuous coefficients `M₁₁, M₁₂, M₂₁, M₂₂` that agree at `t₀ ∈ J` coincide on `J`. -/
theorem eqOn_of_isRadonLinearSolOn {M₁₁ : ℝ → Matrix n n ℝ} {M₁₂ : ℝ → Matrix n m ℝ}
    {M₂₁ : ℝ → Matrix m n ℝ} {M₂₂ : ℝ → Matrix m m ℝ}
    {Q₁ Q₂ : ℝ → Matrix n n ℝ} {P₁ P₂ : ℝ → Matrix m n ℝ} {J : Set ℝ}
    (hJ : J.OrdConnected) (h11 : ContinuousOn M₁₁ J) (h12 : ContinuousOn M₁₂ J)
    (h21 : ContinuousOn M₂₁ J) (h22 : ContinuousOn M₂₂ J)
    (hS₁ : IsRadonLinearSolOn M₁₁ M₁₂ M₂₁ M₂₂ Q₁ P₁ J)
    (hS₂ : IsRadonLinearSolOn M₁₁ M₁₂ M₂₁ M₂₂ Q₂ P₂ J)
    {t₀ : ℝ} (ht₀ : t₀ ∈ J) (hQ₀ : Q₁ t₀ = Q₂ t₀) (hP₀ : P₁ t₀ = P₂ t₀) :
    EqOn Q₁ Q₂ J ∧ EqOn P₁ P₂ J := by
  have heq : ∀ t ∈ J, Q₁ t = Q₂ t ∧ P₁ t = P₂ t := fun t ht ↦ by
    have hsub : Icc (min t₀ t) (max t₀ t) ⊆ J :=
      hJ.out (min_rec (fun _ ↦ ht₀) (fun _ ↦ ht)) (max_rec (fun _ ↦ ht₀) (fun _ ↦ ht))
    obtain ⟨hQ, hP⟩ := eqOn_Icc_of_isRadonLinearSolOn
      (h11.mono hsub) (h12.mono hsub) (h21.mono hsub) (h22.mono hsub)
      ⟨min_le_left _ _, le_max_left _ _⟩ (hS₁.mono hsub) (hS₂.mono hsub) hQ₀ hP₀
    have ht_mem : t ∈ Icc (min t₀ t) (max t₀ t) := ⟨min_le_right _ _, le_max_right _ _⟩
    exact ⟨hQ ht_mem, hP ht_mem⟩
  exact ⟨fun t ht ↦ (heq t ht).1, fun t ht ↦ (heq t ht).2⟩

/-- **Forward Radon theorem (unit form).** If `(Q, P)` solves `ODE.IsRadonLinearSolOn` on `J` and
`IsUnit (Q t)` for all `t ∈ J`, then `W t := P t * (Q t)⁻¹` solves `ODE.IsMatrixRiccatiSolOn`
on `J` without requiring continuity of the coefficient matrices. -/
theorem IsRadonLinearSolOn.isMatrixRiccatiSolOn_mul_inv [DecidableEq n]
    {M₁₁ : ℝ → Matrix n n ℝ} {M₁₂ : ℝ → Matrix n m ℝ}
    {M₂₁ : ℝ → Matrix m n ℝ} {M₂₂ : ℝ → Matrix m m ℝ}
    {Q : ℝ → Matrix n n ℝ} {P : ℝ → Matrix m n ℝ} {J : Set ℝ}
    (hQP : IsRadonLinearSolOn M₁₁ M₁₂ M₂₁ M₂₂ Q P J) (hQ : ∀ t ∈ J, IsUnit (Q t)) :
    IsMatrixRiccatiSolOn M₁₁ M₁₂ M₂₁ M₂₂ (fun t ↦ P t * (Q t)⁻¹) J :=
  isMatrixRiccatiSolOn_mul_inv_of_isRadonLinearSolOn hQP fun t ht ↦
    isUnit_iff_ne_zero.1 ((Matrix.isUnit_iff_isUnit_det _).1 (hQ t ht))

/-- **Converse Radon reconstruction on an order-connected interval.**
Given continuous top-row coefficients `M₁₁, M₁₂` on an order-connected set `J` with `t₀ ∈ J` and
any `W` solving `ODE.IsMatrixRiccatiSolOn` on `J`, there exist `(Q, P)` solving
`ODE.IsRadonLinearSolOn` on `J` with `Q t₀ = 1`, `P t₀ = W t₀`, `IsUnit (Q t)`, and
`P t = W t * Q t` for all `t ∈ J`. Continuity of `M₂₁` and `M₂₂` is not required. -/
theorem exists_isRadonLinearSolOn_of_isMatrixRiccatiSolOn [DecidableEq n]
    {M₁₁ : ℝ → Matrix n n ℝ} {M₁₂ : ℝ → Matrix n m ℝ}
    {M₂₁ : ℝ → Matrix m n ℝ} {M₂₂ : ℝ → Matrix m m ℝ}
    {W : ℝ → Matrix m n ℝ} {J : Set ℝ} {t₀ : ℝ}
    (hJ : J.OrdConnected) (ht₀ : t₀ ∈ J)
    (h11 : ContinuousOn M₁₁ J) (h12 : ContinuousOn M₁₂ J)
    (hW : IsMatrixRiccatiSolOn M₁₁ M₁₂ M₂₁ M₂₂ W J) :
    ∃ (Q : ℝ → Matrix n n ℝ) (P : ℝ → Matrix m n ℝ),
      IsRadonLinearSolOn M₁₁ M₁₂ M₂₁ M₂₂ Q P J ∧
      Q t₀ = 1 ∧
      P t₀ = W t₀ ∧
      (∀ t ∈ J, IsUnit (Q t)) ∧
      (∀ t ∈ J, P t = W t * Q t) := by
  obtain ⟨Q, P, hQP, hQ₀, hP₀, hunit, hEq⟩ :=
    exists_isRadonLinearSolOn_of_isMatrixRiccatiSolOn_init hJ ht₀ h11 h12 hW 1 isUnit_one
  refine ⟨Q, P, hQP, hQ₀, by simpa only [Matrix.mul_one] using hP₀, hunit, fun t ht ↦ ?_⟩
  have hQd : IsUnit (Q t).det := (Matrix.isUnit_iff_isUnit_det _).1 (hunit t ht)
  rw [hEq t ht, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hQd, Matrix.mul_one]

/-- **Radon's Lemma (order-connected equivalence)**: for continuous `M₁₁, M₁₂` on an
order-connected set `J` and `t₀ ∈ J`, `W` solves `ODE.IsMatrixRiccatiSolOn` on `J` with
`W t₀ = W₀` iff there exists `(Q, P)` solving `ODE.IsRadonLinearSolOn` on `J` with `Q t₀ = 1`,
`P t₀ = W₀`, `(Q t).det ≠ 0`, and `W t = P t * (Q t)⁻¹` on `J`. -/
theorem isMatrixRiccatiSolOn_iff_exists_isRadonLinearSolOn_of_ordConnected [DecidableEq n]
    {M₁₁ : ℝ → Matrix n n ℝ} {M₁₂ : ℝ → Matrix n m ℝ}
    {M₂₁ : ℝ → Matrix m n ℝ} {M₂₂ : ℝ → Matrix m m ℝ}
    {W : ℝ → Matrix m n ℝ} {W₀ : Matrix m n ℝ} {J : Set ℝ} {t₀ : ℝ}
    (hJ : J.OrdConnected) (ht₀ : t₀ ∈ J)
    (h11 : ContinuousOn M₁₁ J) (h12 : ContinuousOn M₁₂ J) :
    (IsMatrixRiccatiSolOn M₁₁ M₁₂ M₂₁ M₂₂ W J ∧ W t₀ = W₀) ↔
      ∃ (Q : ℝ → Matrix n n ℝ) (P : ℝ → Matrix m n ℝ),
        IsRadonLinearSolOn M₁₁ M₁₂ M₂₁ M₂₂ Q P J ∧ Q t₀ = 1 ∧ P t₀ = W₀ ∧
        (∀ t ∈ J, (Q t).det ≠ 0) ∧ ∀ t ∈ J, W t = P t * (Q t)⁻¹ := by
  constructor
  · rintro ⟨hW, hW₀⟩
    obtain ⟨Q, P, hQP, hQ₀, hP₀, hunit, hP⟩ :=
      exists_isRadonLinearSolOn_of_isMatrixRiccatiSolOn hJ ht₀ h11 h12 hW
    have hdet : ∀ t ∈ J, (Q t).det ≠ 0 := fun t ht ↦
      isUnit_iff_ne_zero.1 ((Matrix.isUnit_iff_isUnit_det _).1 (hunit t ht))
    refine ⟨Q, P, hQP, hQ₀, hP₀.trans hW₀, hdet, fun t ht ↦ ?_⟩
    have hQd : IsUnit (Q t).det := (Matrix.isUnit_iff_isUnit_det _).1 (hunit t ht)
    rw [hP t ht, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hQd, Matrix.mul_one]
  · rintro ⟨Q, P, hQP, hQ₀, hP₀, hdet, hEq⟩
    refine ⟨(isMatrixRiccatiSolOn_mul_inv_of_isRadonLinearSolOn hQP hdet).congr
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
      (fun t ht ↦ (hEq t ht).symm), ?_⟩
    rw [hEq t₀ ht₀, hQ₀, hP₀, inv_one, Matrix.mul_one]

/-- **Uniqueness for matrix Riccati solutions on an order-connected set `J`**: under continuous
coefficients on `J`, two solutions of `ODE.IsMatrixRiccatiSolOn` agreeing at `t₀ ∈ J` coincide
throughout `J`. -/
theorem eqOn_of_isMatrixRiccatiSolOn
    {M₁₁ : ℝ → Matrix n n ℝ} {M₁₂ : ℝ → Matrix n m ℝ}
    {M₂₁ : ℝ → Matrix m n ℝ} {M₂₂ : ℝ → Matrix m m ℝ}
    {W₁ W₂ : ℝ → Matrix m n ℝ} {J : Set ℝ} {t₀ : ℝ}
    (hJ : J.OrdConnected) (ht₀ : t₀ ∈ J)
    (h11 : ContinuousOn M₁₁ J) (h12 : ContinuousOn M₁₂ J)
    (h21 : ContinuousOn M₂₁ J) (h22 : ContinuousOn M₂₂ J)
    (hW₁ : IsMatrixRiccatiSolOn M₁₁ M₁₂ M₂₁ M₂₂ W₁ J)
    (hW₂ : IsMatrixRiccatiSolOn M₁₁ M₁₂ M₂₁ M₂₂ W₂ J) (h0 : W₁ t₀ = W₂ t₀) :
    EqOn W₁ W₂ J := by
  classical
  intro t ht
  have hsub : Icc (min t₀ t) (max t₀ t) ⊆ J :=
    hJ.out (min_rec (fun _ ↦ ht₀) (fun _ ↦ ht)) (max_rec (fun _ ↦ ht₀) (fun _ ↦ ht))
  exact eqOn_Icc_of_isMatrixRiccatiSolOn
    (h11.mono hsub) (h12.mono hsub) (h21.mono hsub) (h22.mono hsub)
    ⟨min_le_left _ _, le_max_left _ _⟩ (hW₁.mono hsub) (hW₂.mono hsub) h0
    ⟨min_le_right _ _, le_max_right _ _⟩

/-- **Invertibility criterion when a Riccati solution exists on an order-connected set `J`.**
Under continuous coefficients on `J` (`t₀ ∈ J`), if `W` solves `ODE.IsMatrixRiccatiSolOn` on `J`
and `(Q, P)` solves `ODE.IsRadonLinearSolOn` on `J` with `Q t₀ = 1` and `P t₀ = W t₀`, then
`IsUnit (Q t)` and `W t = P t * (Q t)⁻¹` for every `t ∈ J`. -/
theorem isUnit_fst_of_exists_isMatrixRiccatiSolOn [DecidableEq n]
    {M₁₁ : ℝ → Matrix n n ℝ} {M₁₂ : ℝ → Matrix n m ℝ}
    {M₂₁ : ℝ → Matrix m n ℝ} {M₂₂ : ℝ → Matrix m m ℝ}
    {W : ℝ → Matrix m n ℝ} {Q : ℝ → Matrix n n ℝ} {P : ℝ → Matrix m n ℝ}
    {J : Set ℝ} {t₀ : ℝ} (hJ : J.OrdConnected) (ht₀ : t₀ ∈ J)
    (h11 : ContinuousOn M₁₁ J) (h12 : ContinuousOn M₁₂ J)
    (h21 : ContinuousOn M₂₁ J) (h22 : ContinuousOn M₂₂ J)
    (hW : IsMatrixRiccatiSolOn M₁₁ M₁₂ M₂₁ M₂₂ W J)
    (hQP : IsRadonLinearSolOn M₁₁ M₁₂ M₂₁ M₂₂ Q P J) (hQ₀ : Q t₀ = 1) (hP₀ : P t₀ = W t₀)
    {t : ℝ} (ht : t ∈ J) : IsUnit (Q t) ∧ W t = P t * (Q t)⁻¹ := by
  obtain ⟨Q₁, P₁, hS₁, hQ₁₀, hP₁₀, hQ₁u, hP₁eq⟩ :=
    exists_isRadonLinearSolOn_of_isMatrixRiccatiSolOn hJ ht₀ h11 h12 hW
  obtain ⟨hQeq, hPeq⟩ := eqOn_of_isRadonLinearSolOn hJ h11 h12 h21 h22 hS₁ hQP ht₀
    (hQ₁₀.trans hQ₀.symm) (hP₁₀.trans hP₀.symm)
  have hQt : Q₁ t = Q t := hQeq ht
  have hPt : P₁ t = P t := hPeq ht
  have hQu : IsUnit (Q t) := hQt ▸ hQ₁u t ht
  have hQd : IsUnit (Q t).det := (Matrix.isUnit_iff_isUnit_det _).1 hQu
  refine ⟨hQu, ?_⟩
  rw [← hPt, hP₁eq t ht, hQt, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hQd, Matrix.mul_one]

/-- Determinant nonvanishing form of `ODE.isUnit_fst_of_exists_isMatrixRiccatiSolOn`. -/
theorem det_ne_zero_of_exists_isMatrixRiccatiSolOn [DecidableEq n]
    {M₁₁ : ℝ → Matrix n n ℝ} {M₁₂ : ℝ → Matrix n m ℝ}
    {M₂₁ : ℝ → Matrix m n ℝ} {M₂₂ : ℝ → Matrix m m ℝ}
    {W : ℝ → Matrix m n ℝ} {Q : ℝ → Matrix n n ℝ} {P : ℝ → Matrix m n ℝ}
    {J : Set ℝ} {t₀ : ℝ} (hJ : J.OrdConnected) (ht₀ : t₀ ∈ J)
    (h11 : ContinuousOn M₁₁ J) (h12 : ContinuousOn M₁₂ J)
    (h21 : ContinuousOn M₂₁ J) (h22 : ContinuousOn M₂₂ J)
    (hW : IsMatrixRiccatiSolOn M₁₁ M₁₂ M₂₁ M₂₂ W J)
    (hQP : IsRadonLinearSolOn M₁₁ M₁₂ M₂₁ M₂₂ Q P J) (hQ₀ : Q t₀ = 1) (hP₀ : P t₀ = W t₀)
    {t : ℝ} (ht : t ∈ J) : (Q t).det ≠ 0 :=
  isUnit_iff_ne_zero.1 <| (Matrix.isUnit_iff_isUnit_det _).1 <|
    (isUnit_fst_of_exists_isMatrixRiccatiSolOn hJ ht₀ h11 h12 h21 h22 hW hQP hQ₀ hP₀ ht).1

end OrdConnectedRadon

/-! ### Autonomous Matrix Exponential Specialization -/

section Autonomous

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- **Global autonomous exponential solution of `ODE.IsRadonLinearSol`.**
For constant blocks `M₁₁, M₁₂, M₂₁, M₂₂` and `M := Matrix.fromBlocks M₁₁ M₁₂ M₂₁ M₂₂`,
`Y(t) := NormedSpace.exp ((t - t₀) • M) * Matrix.fromRows Q₀ P₀` yields a global solution of
`ODE.IsRadonLinearSol` on `ℝ` with `Y(t₀).toRows₁ = Q₀` and `Y(t₀).toRows₂ = P₀`. -/
theorem isRadonLinearSol_exp_smul (M₁₁ : Matrix n n ℝ) (M₁₂ : Matrix n m ℝ)
    (M₂₁ : Matrix m n ℝ) (M₂₂ : Matrix m m ℝ) (Q₀ : Matrix n n ℝ) (P₀ : Matrix m n ℝ)
    (t₀ : ℝ) :
    let M := Matrix.fromBlocks M₁₁ M₁₂ M₂₁ M₂₂
    let Y : ℝ → Matrix (n ⊕ m) n ℝ :=
      fun t ↦ NormedSpace.exp ((t - t₀) • M) * Matrix.fromRows Q₀ P₀
    IsRadonLinearSol (fun _ ↦ M₁₁) (fun _ ↦ M₁₂) (fun _ ↦ M₂₁) (fun _ ↦ M₂₂)
      (fun t ↦ (Y t).toRows₁) (fun t ↦ (Y t).toRows₂) ∧
      (Y t₀).toRows₁ = Q₀ ∧ (Y t₀).toRows₂ = P₀ := by
  dsimp only
  let M := Matrix.fromBlocks M₁₁ M₁₂ M₂₁ M₂₂
  let Y : ℝ → Matrix (n ⊕ m) n ℝ :=
    fun t ↦ NormedSpace.exp ((t - t₀) • M) * Matrix.fromRows Q₀ P₀
  have hY : ∀ t : ℝ, HasDerivAt Y (M * Y t) t := fun t ↦ by
    have hexp_deriv : HasDerivAt (fun τ ↦ NormedSpace.exp ((τ - t₀) • M))
        (M * NormedSpace.exp ((t - t₀) • M)) t :=
      hasDerivAt_matrix_iff.2 fun i j ↦ hasDerivAt_exp_smul_entries M t₀ t i j
    refine (hasDerivAt_matrix_mul hexp_deriv
      (hasDerivAt_const t (Matrix.fromRows Q₀ P₀))).congr_deriv ?_
    rw [Matrix.mul_zero, add_zero, Matrix.mul_assoc]
  refine ⟨hasDerivAt_fromBlocks_mul_iff_isRadonLinearSol.1 hY, ?_, ?_⟩
  · simp [Matrix.toRows₁_fromRows]
  · simp [Matrix.toRows₂_fromRows]

/-- **Autonomous exponential solution restricted to `J : Set ℝ`.** -/
theorem isRadonLinearSolOn_exp_smul (M₁₁ : Matrix n n ℝ) (M₁₂ : Matrix n m ℝ)
    (M₂₁ : Matrix m n ℝ) (M₂₂ : Matrix m m ℝ) (Q₀ : Matrix n n ℝ) (P₀ : Matrix m n ℝ)
    (t₀ : ℝ) (J : Set ℝ) :
    let M := Matrix.fromBlocks M₁₁ M₁₂ M₂₁ M₂₂
    let Y : ℝ → Matrix (n ⊕ m) n ℝ :=
      fun t ↦ NormedSpace.exp ((t - t₀) • M) * Matrix.fromRows Q₀ P₀
    IsRadonLinearSolOn (fun _ ↦ M₁₁) (fun _ ↦ M₁₂) (fun _ ↦ M₂₁) (fun _ ↦ M₂₂)
      (fun t ↦ (Y t).toRows₁) (fun t ↦ (Y t).toRows₂) J ∧
      (Y t₀).toRows₁ = Q₀ ∧ (Y t₀).toRows₂ = P₀ := by
  obtain ⟨hsol, hQ₀, hP₀⟩ := isRadonLinearSol_exp_smul M₁₁ M₁₂ M₂₁ M₂₂ Q₀ P₀ t₀
  exact ⟨hsol.isRadonLinearSolOn J, hQ₀, hP₀⟩

/-- Uniqueness identifying any constant-coefficient `ODE.IsRadonLinearSolOn` on an
order-connected interval `J` (`t₀ ∈ J`) with `NormedSpace.exp ((t - t₀) • M) * fromRows Q₀ P₀`. -/
theorem eq_exp_smul_of_isRadonLinearSolOn_const {M₁₁ : Matrix n n ℝ} {M₁₂ : Matrix n m ℝ}
    {M₂₁ : Matrix m n ℝ} {M₂₂ : Matrix m m ℝ} {Q : ℝ → Matrix n n ℝ} {P : ℝ → Matrix m n ℝ}
    {J : Set ℝ} (hJ : J.OrdConnected)
    (hQP : IsRadonLinearSolOn (fun _ ↦ M₁₁) (fun _ ↦ M₁₂) (fun _ ↦ M₂₁) (fun _ ↦ M₂₂) Q P J)
    {t₀ : ℝ} (ht₀ : t₀ ∈ J) {t : ℝ} (ht : t ∈ J) :
    Matrix.fromRows (Q t) (P t) =
      NormedSpace.exp ((t - t₀) • Matrix.fromBlocks M₁₁ M₁₂ M₂₁ M₂₂) *
        Matrix.fromRows (Q t₀) (P t₀) := by
  obtain ⟨hexp, hQ₀, hP₀⟩ := isRadonLinearSolOn_exp_smul M₁₁ M₁₂ M₂₁ M₂₂ (Q t₀) (P t₀) t₀ J
  obtain ⟨hQeq, hPeq⟩ := eqOn_of_isRadonLinearSolOn hJ continuousOn_const continuousOn_const
    continuousOn_const continuousOn_const hQP hexp ht₀ hQ₀.symm hP₀.symm
  rw [hQeq ht, hPeq ht, Matrix.fromRows_toRows]

/-- Autonomous matrix Riccati solution formula along invertible regions of `NormedSpace.exp`. -/
theorem isMatrixRiccatiSolOn_exp_smul_inv (M₁₁ : Matrix n n ℝ) (M₁₂ : Matrix n m ℝ)
    (M₂₁ : Matrix m n ℝ) (M₂₂ : Matrix m m ℝ) (W₀ : Matrix m n ℝ) (t₀ : ℝ) {J : Set ℝ}
    (hunit : ∀ t ∈ J,
      IsUnit (NormedSpace.exp ((t - t₀) • Matrix.fromBlocks M₁₁ M₁₂ M₂₁ M₂₂) *
        Matrix.fromRows (1 : Matrix n n ℝ) W₀).toRows₁) :
    let Y : ℝ → Matrix (n ⊕ m) n ℝ :=
      fun t ↦ NormedSpace.exp ((t - t₀) • Matrix.fromBlocks M₁₁ M₁₂ M₂₁ M₂₂) *
        Matrix.fromRows (1 : Matrix n n ℝ) W₀
    IsMatrixRiccatiSolOn (fun _ ↦ M₁₁) (fun _ ↦ M₁₂) (fun _ ↦ M₂₁) (fun _ ↦ M₂₂)
      (fun t ↦ (Y t).toRows₂ * ((Y t).toRows₁)⁻¹) J :=
  (isRadonLinearSolOn_exp_smul M₁₁ M₁₂ M₂₁ M₂₂ 1 W₀ t₀ J).1.isMatrixRiccatiSolOn_mul_inv hunit

end Autonomous

/-! ### Non-Square Autonomous and Non-Compact Interval Witnesses -/

section NonSquareWitnesses

/-- Constant `(1 × 2)` upper-right block `[1  0]` for the global `2 × 1` `tanh` Riccati
witness. -/
@[expose] def radonTanhBlockM₁₂ : Matrix (Fin 1) (Fin 2) ℝ :=
  Matrix.of fun _ j ↦ if j = 0 then (1 : ℝ) else 0

/-- Definitional expansion of `ODE.radonTanhBlockM₁₂`. -/
theorem radonTanhBlockM₁₂_def :
    radonTanhBlockM₁₂ = Matrix.of fun (_ : Fin 1) (j : Fin 2) ↦ if j = 0 then (1 : ℝ) else 0 :=
  rfl

/-- Entrywise evaluation of `ODE.radonTanhBlockM₁₂`. -/
@[simp, grind =]
theorem radonTanhBlockM₁₂_apply (i : Fin 1) (j : Fin 2) :
    radonTanhBlockM₁₂ i j = if j = 0 then (1 : ℝ) else 0 :=
  rfl

/-- Constant `(2 × 1)` lower-left block `[1; 0]` for the global `2 × 1` `tanh` Riccati witness. -/
@[expose] def radonTanhBlockM₂₁ : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ if i = 0 then (1 : ℝ) else 0

/-- Definitional expansion of `ODE.radonTanhBlockM₂₁`. -/
theorem radonTanhBlockM₂₁_def :
    radonTanhBlockM₂₁ = Matrix.of fun (i : Fin 2) (_ : Fin 1) ↦ if i = 0 then (1 : ℝ) else 0 :=
  rfl

/-- Entrywise evaluation of `ODE.radonTanhBlockM₂₁`. -/
@[simp, grind =]
theorem radonTanhBlockM₂₁_apply (i : Fin 2) (j : Fin 1) :
    radonTanhBlockM₂₁ i j = if i = 0 then (1 : ℝ) else 0 :=
  rfl

/-- Global `(2 × 1)` hyperbolic tangent Riccati curve `t ↦ [tanh t; 0]`. -/
@[expose] noncomputable def radonTanhMatrix (t : ℝ) : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ if i = 0 then Real.tanh t else 0

/-- Definitional expansion of `ODE.radonTanhMatrix`. -/
theorem radonTanhMatrix_def (t : ℝ) :
    radonTanhMatrix t = Matrix.of fun (i : Fin 2) (_ : Fin 1) ↦ if i = 0 then Real.tanh t else 0 :=
  rfl

/-- Entrywise evaluation of `ODE.radonTanhMatrix`. -/
@[simp, grind =]
theorem radonTanhMatrix_apply (t : ℝ) (i : Fin 2) (j : Fin 1) :
    radonTanhMatrix t i j = if i = 0 then Real.tanh t else 0 :=
  rfl

/-- **Global autonomous `2 × 1` matrix-exponential witness**: via
`ODE.eq_exp_smul_of_isRadonLinearSolOn_const` and `ODE.isMatrixRiccatiSolOn_exp_smul_inv`,
`NormedSpace.exp (t • M) * fromRows 1 0` recovers `(cosh t, [sinh t; 0])` globally on `ℝ`, and
`ODE.radonTanhMatrix` solves the global autonomous `2 × 1` Riccati ODE
`W'(t) = M₂₁ - W(t) M₁₂ W(t) = [1 - tanh² t; 0]` on `ℝ`. -/
theorem radonTanhMatrix_isMatrixRiccatiSol :
    IsMatrixRiccatiSol (fun _ ↦ (0 : Matrix (Fin 1) (Fin 1) ℝ)) (fun _ ↦ radonTanhBlockM₁₂)
      (fun _ ↦ radonTanhBlockM₂₁) (fun _ ↦ 0) radonTanhMatrix ∧
      radonTanhMatrix 0 = 0 := by
  let Q : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun t ↦ Matrix.of fun _ _ ↦ Real.cosh t
  let P : ℝ → Matrix (Fin 2) (Fin 1) ℝ :=
    fun t ↦ Matrix.of fun i _ ↦ if i = 0 then Real.sinh t else 0
  have hQP : IsRadonLinearSol (fun _ ↦ (0 : Matrix (Fin 1) (Fin 1) ℝ))
      (fun _ ↦ radonTanhBlockM₁₂) (fun _ ↦ radonTanhBlockM₂₁) (fun _ ↦ 0) Q P := by
    refine ⟨fun t ↦ hasDerivAt_matrix_iff.2 fun i j ↦ ?_,
      fun t ↦ hasDerivAt_matrix_iff.2 fun i j ↦ ?_⟩
    · fin_cases i; fin_cases j
      refine (Real.hasDerivAt_cosh t).congr_deriv ?_
      simp [Q, P, Matrix.mul_apply]
    · fin_cases i <;> fin_cases j
      · refine (Real.hasDerivAt_sinh t).congr_deriv ?_
        simp [Q, Matrix.mul_apply]
      · refine (hasDerivAt_const t (0 : ℝ)).congr_deriv ?_
        simp [Q, Matrix.mul_apply]
  have hQ₀ : Q 0 = 1 := by ext i j; fin_cases i; fin_cases j; simp [Q]
  have hP₀ : P 0 = 0 := by ext i j; fin_cases i <;> fin_cases j <;> simp [P]
  let Y : ℝ → Matrix (Fin 1 ⊕ Fin 2) (Fin 1) ℝ :=
    fun t ↦ NormedSpace.exp ((t - 0) • Matrix.fromBlocks (0 : Matrix (Fin 1) (Fin 1) ℝ)
      radonTanhBlockM₁₂ radonTanhBlockM₂₁ 0) * Matrix.fromRows (1 : Matrix (Fin 1) (Fin 1) ℝ) 0
  have hYeq : ∀ t : ℝ, Matrix.fromRows (Q t) (P t) = Y t := fun t ↦ by
    have h := eq_exp_smul_of_isRadonLinearSolOn_const ordConnected_univ
      (hQP.isRadonLinearSolOn univ) (mem_univ (0 : ℝ)) (mem_univ t)
    simpa [Y, hQ₀, hP₀] using h
  have hQunit : ∀ t ∈ (univ : Set ℝ), IsUnit (Y t).toRows₁ := fun t _ ↦ by
    have h1 : (Y t).toRows₁ = Q t := by
      have := congrArg Matrix.toRows₁ (hYeq t)
      simpa [Matrix.toRows₁_fromRows] using this.symm
    rw [h1, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    simpa [Q] using (Real.cosh_pos t).ne'
  have hric := isMatrixRiccatiSolOn_exp_smul_inv (0 : Matrix (Fin 1) (Fin 1) ℝ)
    radonTanhBlockM₁₂ radonTanhBlockM₂₁ 0 0 0 (J := univ) hQunit
  have hWeq : EqOn (fun t ↦ (Y t).toRows₂ * ((Y t).toRows₁)⁻¹) radonTanhMatrix univ := fun t _ ↦ by
    have h1 : (Y t).toRows₁ = Q t := by
      have := congrArg Matrix.toRows₁ (hYeq t)
      simpa [Matrix.toRows₁_fromRows] using this.symm
    have h2 : (Y t).toRows₂ = P t := by
      have := congrArg Matrix.toRows₂ (hYeq t)
      simpa [Matrix.toRows₂_fromRows] using this.symm
    have hQinv : (Q t)⁻¹ = Matrix.of fun (_ _ : Fin 1) ↦ (Real.cosh t)⁻¹ := by
      refine Matrix.inv_eq_right_inv ?_
      ext i j; fin_cases i; fin_cases j
      simp [Q, Matrix.mul_apply, mul_inv_cancel₀ (Real.cosh_pos t).ne']
    change (Y t).toRows₂ * ((Y t).toRows₁)⁻¹ = radonTanhMatrix t
    rw [h1, h2, hQinv]
    ext i j; fin_cases i <;> fin_cases j
    · simp [P, Matrix.mul_apply, Real.tanh_eq_sinh_div_cosh, div_eq_mul_inv]
    · simp [P, Matrix.mul_apply]
  refine ⟨isMatrixRiccatiSolOn_univ.1 (hric.congr (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) hWeq), ?_⟩
  ext i j; fin_cases i <;> fin_cases j <;> simp [Real.tanh_zero]

/-- Constant `(1 × 2)` upper-right block `[-1  0]` for the `2 × 1` `tan` Riccati witness. -/
@[expose] def radonTanTwoBlockM₁₂ : Matrix (Fin 1) (Fin 2) ℝ :=
  Matrix.of fun _ j ↦ if j = 0 then (-1 : ℝ) else 0

/-- Definitional expansion of `ODE.radonTanTwoBlockM₁₂`. -/
theorem radonTanTwoBlockM₁₂_def :
    radonTanTwoBlockM₁₂ =
      Matrix.of fun (_ : Fin 1) (j : Fin 2) ↦ if j = 0 then (-1 : ℝ) else 0 :=
  rfl

/-- Entrywise evaluation of `ODE.radonTanTwoBlockM₁₂`. -/
@[simp, grind =]
theorem radonTanTwoBlockM₁₂_apply (i : Fin 1) (j : Fin 2) :
    radonTanTwoBlockM₁₂ i j = if j = 0 then (-1 : ℝ) else 0 :=
  rfl

/-- Constant `(2 × 1)` lower-left block `[1; 0]` for the `2 × 1` `tan` Riccati witness. -/
@[expose] def radonTanTwoBlockM₂₁ : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ if i = 0 then (1 : ℝ) else 0

/-- Definitional expansion of `ODE.radonTanTwoBlockM₂₁`. -/
theorem radonTanTwoBlockM₂₁_def :
    radonTanTwoBlockM₂₁ =
      Matrix.of fun (i : Fin 2) (_ : Fin 1) ↦ if i = 0 then (1 : ℝ) else 0 :=
  rfl

/-- Entrywise evaluation of `ODE.radonTanTwoBlockM₂₁`. -/
@[simp, grind =]
theorem radonTanTwoBlockM₂₁_apply (i : Fin 2) (j : Fin 1) :
    radonTanTwoBlockM₂₁ i j = if i = 0 then (1 : ℝ) else 0 :=
  rfl

/-- Concrete `(2 × 1)` tangent Riccati curve `t ↦ [tan t; 0]`. -/
@[expose] noncomputable def radonTanTwoMatrix (t : ℝ) : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ if i = 0 then Real.tan t else 0

/-- Definitional expansion of `ODE.radonTanTwoMatrix`. -/
theorem radonTanTwoMatrix_def (t : ℝ) :
    radonTanTwoMatrix t =
      Matrix.of fun (i : Fin 2) (_ : Fin 1) ↦ if i = 0 then Real.tan t else 0 :=
  rfl

/-- Entrywise evaluation of `ODE.radonTanTwoMatrix`. -/
@[simp, grind =]
theorem radonTanTwoMatrix_apply (t : ℝ) (i : Fin 2) (j : Fin 1) :
    radonTanTwoMatrix t i j = if i = 0 then Real.tan t else 0 :=
  rfl

private theorem isRadonLinearSol_radonTanTwo :
    let Q : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun t ↦ Matrix.of fun _ _ ↦ Real.cos t
    let P : ℝ → Matrix (Fin 2) (Fin 1) ℝ :=
      fun t ↦ Matrix.of fun i _ ↦ if i = 0 then Real.sin t else 0
    IsRadonLinearSol (fun _ ↦ 0) (fun _ ↦ radonTanTwoBlockM₁₂)
      (fun _ ↦ radonTanTwoBlockM₂₁) (fun _ ↦ 0) Q P := by
  intro Q P
  refine ⟨fun t ↦ hasDerivAt_matrix_iff.2 fun i j ↦ ?_,
    fun t ↦ hasDerivAt_matrix_iff.2 fun i j ↦ ?_⟩
  · fin_cases i; fin_cases j
    refine (Real.hasDerivAt_cos t).congr_deriv ?_
    simp [Q, P, Matrix.mul_apply]
  · fin_cases i <;> fin_cases j
    · refine (Real.hasDerivAt_sin t).congr_deriv ?_
      simp [Q, Matrix.mul_apply]
    · refine (hasDerivAt_const t (0 : ℝ)).congr_deriv ?_
      simp [Q, Matrix.mul_apply]

/-- **Open-interval active `2 × 1` witness**: `ODE.radonTanTwoMatrix` solves the rectangular
matrix Riccati ODE on the non-compact open interval `(-π / 2, π / 2)` via
`ODE.IsRadonLinearSolOn.isMatrixRiccatiSolOn_mul_inv`. -/
theorem radonTanTwoMatrix_isMatrixRiccatiSolOn_Ioo :
    IsMatrixRiccatiSolOn (fun _ ↦ 0) (fun _ ↦ radonTanTwoBlockM₁₂)
      (fun _ ↦ radonTanTwoBlockM₂₁) (fun _ ↦ 0)
      radonTanTwoMatrix (Ioo (-Real.pi / 2) (Real.pi / 2)) := by
  let Q : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun t ↦ Matrix.of fun _ _ ↦ Real.cos t
  let P : ℝ → Matrix (Fin 2) (Fin 1) ℝ :=
    fun t ↦ Matrix.of fun i _ ↦ if i = 0 then Real.sin t else 0
  have hQ : ∀ t ∈ Ioo (-Real.pi / 2) (Real.pi / 2), IsUnit (Q t) := by
    intro t ht
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    have hcos : Real.cos t ≠ 0 :=
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1], ht.2⟩).ne'
    simpa [Q] using hcos
  have hric :=
    (isRadonLinearSol_radonTanTwo.isRadonLinearSolOn (Ioo (-Real.pi / 2) (Real.pi / 2)))
      |>.isMatrixRiccatiSolOn_mul_inv hQ
  have hWeq : EqOn (fun s ↦ P s * (Q s)⁻¹) radonTanTwoMatrix
      (Ioo (-Real.pi / 2) (Real.pi / 2)) := by
    intro s hs
    have hcos : Real.cos s ≠ 0 :=
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [hs.1], hs.2⟩).ne'
    have hQinv : (Q s)⁻¹ = Matrix.of fun (_ _ : Fin 1) ↦ (Real.cos s)⁻¹ := by
      refine Matrix.inv_eq_right_inv ?_
      ext i j; fin_cases i; fin_cases j
      simp [Q, Matrix.mul_apply, mul_inv_cancel₀ hcos]
    change P s * (Q s)⁻¹ = radonTanTwoMatrix s
    rw [hQinv]
    ext i j; fin_cases i <;> fin_cases j
    · simp [P, Matrix.mul_apply, Real.tan_eq_sin_div_cos, div_eq_mul_inv]
    · simp [P, Matrix.mul_apply]
  exact hric.congr (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) hWeq

/-- **Half-open non-compact blow-up witness**: no `W : ℝ → Matrix (Fin 2) (Fin 1) ℝ` solves
the `2 × 1` Riccati system on `Ico 0 π` with `W 0 = 0`, proved via
`ODE.det_ne_zero_of_exists_isMatrixRiccatiSolOn` at `t = π / 2 ∈ [0, π)`. -/
theorem not_exists_isMatrixRiccatiSolOn_radonTanTwo_Ico :
    ¬ ∃ W : ℝ → Matrix (Fin 2) (Fin 1) ℝ,
      IsMatrixRiccatiSolOn (fun _ ↦ 0) (fun _ ↦ radonTanTwoBlockM₁₂)
        (fun _ ↦ radonTanTwoBlockM₂₁) (fun _ ↦ 0) W (Ico 0 Real.pi) ∧ W 0 = 0 := by
  rintro ⟨W, hW, hW₀⟩
  let Q : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun t ↦ Matrix.of fun _ _ ↦ Real.cos t
  let P : ℝ → Matrix (Fin 2) (Fin 1) ℝ :=
    fun t ↦ Matrix.of fun i _ ↦ if i = 0 then Real.sin t else 0
  have hQ₀ : Q 0 = 1 := by ext i j; fin_cases i; fin_cases j; simp [Q]
  have hP₀ : P 0 = W 0 := by
    rw [hW₀]; ext i j; fin_cases i <;> fin_cases j <;> simp [P]
  have hdet := det_ne_zero_of_exists_isMatrixRiccatiSolOn (Q := Q) (P := P) ordConnected_Ico
    (left_mem_Ico.mpr Real.pi_pos) continuousOn_const continuousOn_const
    continuousOn_const continuousOn_const hW
    (isRadonLinearSol_radonTanTwo.isRadonLinearSolOn (Ico 0 Real.pi))
    hQ₀ hP₀ (t := Real.pi / 2) ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  simp [Q] at hdet

end NonSquareWitnesses

end ODE
