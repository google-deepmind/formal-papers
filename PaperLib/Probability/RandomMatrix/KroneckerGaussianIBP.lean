module

public import PaperLib.Probability.Gaussian.ComplexCalculus
public import PaperLib.Probability.RandomMatrix.KroneckerCalculus
public import PaperLib.Probability.RandomMatrix.KroneckerResolvent
public import TauCeti.Analysis.Matrix.L2OpNorm

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

/-!
# Complex Gaussian Poincaré–Nash Bounds and IBP Identities for Kronecker Resolvents

Measure-preserving transpose-conjugation symmetry, complex Gaussian Poincaré–Nash variance bounds,
and exact complex Gaussian integration-by-parts (IBP) resolvent identities for diagonal
Kronecker-structured complex Gaussian channels. All results are proved under standard Lean axioms.

## References

* Anastasios Papazafeiropoulos, Pandelis Kourtessis, Dimitra I. Kaklamani, Iakovos S. Venieris,
  *Ergodic Mutual Information and Outage Probability for SIM-Assisted Holographic MIMO
  Communications*, arXiv:2510.20307 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.ProbabilityTheory

open scoped Matrix ComplexOrder ComplexConjugate Matrix.Norms.L2Operator Topology
open Filter MeasureTheory _root_.ProbabilityTheory TauCeti TauCeti.Probability

/-! ### Section 1: Transpose-conjugation symmetry and resolvent trace properties -/

section SymmetryAndBasics

private lemma integrable_sum' {Ω ι E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {μ : Measure Ω} (s : Finset ι) {f : ι → Ω → E} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  induction s using Finset.cons_induction with
  | empty => simp only [Finset.sum_empty]; exact integrable_zero Ω E μ
  | cons a s _ ih =>
    simp_rw [Finset.sum_cons]
    exact (hf a (Finset.mem_cons_self a s)).add (ih fun b hb ↦ hf b (Finset.mem_cons_of_mem hb))

private lemma integral_sum' {Ω ι E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : Measure Ω} (s : Finset ι) {f : ι → Ω → E}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih =>
    simp_rw [Finset.sum_cons]
    rw [integral_add (hf a (Finset.mem_cons_self a s))
      (integrable_sum' s fun b hb ↦ hf b (Finset.mem_cons_of_mem hb)),
      ih fun b hb ↦ hf b (Finset.mem_cons_of_mem hb)]

private lemma memLp_sum' {Ω ι E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {μ : Measure Ω} [IsFiniteMeasure μ] (s : Finset ι) {f : ι → Ω → E}
    (hf : ∀ i ∈ s, MemLp (f i) 2 μ) : MemLp (fun x ↦ ∑ i ∈ s, f i x) 2 μ := by
  induction s using Finset.cons_induction with
  | empty => simp only [Finset.sum_empty]; exact memLp_const 0
  | cons a s _ ih =>
    simp_rw [Finset.sum_cons]
    exact (hf a (Finset.mem_cons_self a s)).add (ih fun b hb ↦ hf b (Finset.mem_cons_of_mem hb))

private def swapConjEquiv (Nr Nt : ℕ) : (Fin Nr × Fin Nt → ℂ) ≃ᵐ (Fin Nt × Fin Nr → ℂ) where
  toFun z p := star (z (p.2, p.1))
  invFun w p := star (w (p.2, p.1))
  left_inv z := by ext ⟨i, j⟩; simp
  right_inv w := by ext ⟨j, i⟩; simp
  measurable_toFun :=
    Measurable.of_eval fun p ↦ continuous_star.measurable.comp (measurable_pi_apply (p.2, p.1))
  measurable_invFun :=
    Measurable.of_eval fun p ↦ continuous_star.measurable.comp (measurable_pi_apply (p.2, p.1))

/-- Transpose-conjugation `z ↦ (p ↦ star (z (p.2, p.1)))` preserves the standard proper complex
Gaussian measure `CN(0, I)`. -/
theorem measurePreserving_swapConj_properComplexGaussian (Nr Nt : ℕ) :
    MeasurePreserving
      (fun (z : Fin Nr × Fin Nt → ℂ) (p : Fin Nt × Fin Nr) ↦ star (z (p.2, p.1)))
      (properComplexGaussianMeasure (0 : Fin Nr × Fin Nt → ℂ) 1)
      (properComplexGaussianMeasure (0 : Fin Nt × Fin Nr → ℂ) 1) := by
  let f₁ : (Fin Nr × Fin Nt → ℂ) → (Fin Nt × Fin Nr → ℂ) := fun z ↦ z ∘ Prod.swap
  have hf₁ : Measurable f₁ := Measurable.of_eval fun p ↦ measurable_pi_apply (p.2, p.1)
  have hf₂ : Measurable (star : (Fin Nt × Fin Nr → ℂ) → (Fin Nt × Fin Nr → ℂ)) :=
    continuous_star.measurable
  have h1 : (properComplexGaussianMeasure (0 : Fin Nr × Fin Nt → ℂ) 1).map f₁ =
      properComplexGaussianMeasure (0 : Fin Nt × Fin Nr → ℂ) 1 := by
    rw [map_comp_properComplexGaussianMeasure 0 Matrix.PosSemidef.one Prod.swap]
    have hsub : (1 : Matrix (Fin Nr × Fin Nt) (Fin Nr × Fin Nt) ℂ).submatrix Prod.swap Prod.swap =
        1 := by
      ext ⟨a, b⟩ ⟨c, d⟩
      by_cases h : (a, b) = (c, d)
      · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; simp
      · have h' : (b, a) ≠ (d, c) := fun heq ↦ h (Prod.ext (Prod.mk.inj heq).2 (Prod.mk.inj heq).1)
        simp [h, h']
    rw [hsub]; rfl
  have h2 : (properComplexGaussianMeasure (0 : Fin Nt × Fin Nr → ℂ) 1).map star =
      properComplexGaussianMeasure (0 : Fin Nt × Fin Nr → ℂ) 1 := by
    rw [map_star_properComplexGaussianMeasure, star_zero, Matrix.transpose_one]
  refine ⟨hf₂.comp hf₁, ?_⟩
  change (properComplexGaussianMeasure (0 : Fin Nr × Fin Nt → ℂ) 1).map (star ∘ f₁) = _
  rw [← Measure.map_map hf₂ hf₁, h1, h2]

/-- Change-of-variables identity for transpose-conjugation under `CN(0, I)`. -/
theorem integral_swapConj {Nr Nt : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : (Fin Nt × Fin Nr → ℂ) → E) :
    ∫ z, g (fun p ↦ star (z (p.2, p.1)))
        ∂properComplexGaussianMeasure (0 : Fin Nr × Fin Nt → ℂ) 1 =
      ∫ w, g w ∂properComplexGaussianMeasure (0 : Fin Nt × Fin Nr → ℂ) 1 :=
  (measurePreserving_swapConj_properComplexGaussian Nr Nt).integral_comp
    (swapConjEquiv Nr Nt).measurableEmbedding g

/-- Applying transpose-conjugation to `z` and swapping `(lamR, lamT)` produces the conjugate
transpose of `kroneckerDiagChannel`. -/
theorem kroneckerDiagChannel_swapConj {Nr Nt : ℕ} (α : ℝ)
    (lamR : Fin Nr → ℝ) (lamT : Fin Nt → ℝ) (z : Fin Nr × Fin Nt → ℂ) :
    kroneckerDiagChannel α lamT lamR (fun p ↦ star (z (p.2, p.1))) =
      (kroneckerDiagChannel α lamR lamT z)ᴴ := by
  ext j i
  simp only [kroneckerDiagChannel_apply, Matrix.conjTranspose_apply, star_mul',
    Complex.star_def, Complex.conj_ofReal]
  rw [mul_right_comm α (lamT j) (lamR i)]

/-- Under transpose-conjugation, the left resolvent becomes the right resolvent. -/
theorem kroneckerLeftRes_swapConj {Nr Nt : ℕ} (α t : ℝ)
    (lamR : Fin Nr → ℝ) (lamT : Fin Nt → ℝ) (z : Fin Nr × Fin Nt → ℂ) :
    kroneckerLeftRes (kroneckerDiagChannel α lamT lamR (fun p ↦ star (z (p.2, p.1)))) t =
      kroneckerRightRes (kroneckerDiagChannel α lamR lamT z) t := by
  rw [kroneckerDiagChannel_swapConj, kroneckerLeftRes_def, kroneckerRightRes_def,
    Matrix.conjTranspose_conjTranspose]

/-- Under transpose-conjugation, the right resolvent becomes the left resolvent. -/
theorem kroneckerRightRes_swapConj {Nr Nt : ℕ} (α t : ℝ)
    (lamR : Fin Nr → ℝ) (lamT : Fin Nt → ℝ) (z : Fin Nr × Fin Nt → ℂ) :
    kroneckerRightRes (kroneckerDiagChannel α lamT lamR (fun p ↦ star (z (p.2, p.1)))) t =
      kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t := by
  rw [kroneckerDiagChannel_swapConj, kroneckerRightRes_def, kroneckerLeftRes_def,
    Matrix.conjTranspose_conjTranspose]

private lemma properComplexGaussian_one_smul {ι : Type*} [Fintype ι] [DecidableEq ι] :
    properComplexGaussianMeasure (0 : ι → ℂ) ((((1 : NNReal) : ℝ) : ℂ) • 1) =
      properComplexGaussianMeasure (0 : ι → ℂ) 1 := by simp

private lemma kroneckerLeftRes_diag_props {Nr Nt : ℕ}
    (H : Matrix (Fin Nr) (Fin Nt) ℂ) {t : ℝ} (ht : 0 ≤ t) (i : Fin Nr) :
    (kroneckerLeftRes H t i i).im = 0 ∧
      0 ≤ (kroneckerLeftRes H t i i).re ∧ (kroneckerLeftRes H t i i).re ≤ 1 := by
  have hPD := posDef_kroneckerLeftRes H ht
  have hstar : star (kroneckerLeftRes H t i i) = kroneckerLeftRes H t i i := by
    simpa only [Matrix.conjTranspose_apply] using congrFun (congrFun hPD.isHermitian.eq i) i
  refine ⟨Complex.conj_eq_iff_im.1 (by rwa [← Complex.star_def]),
    (Complex.le_def.mp hPD.posSemidef.diag_nonneg).1,
    (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans
      ((Matrix.norm_apply_le_l2_opNorm _ i i).trans (norm_kroneckerLeftRes_le_one H ht)))⟩

private lemma trace_diagonal_mul_kroneckerLeftRes_props {Nr Nt : ℕ}
    (H : Matrix (Fin Nr) (Fin Nt) ℂ) {t C_R : ℝ} (ht : 0 ≤ t)
    {lamR : Fin Nr → ℝ} (hR : ∀ i, 0 ≤ lamR i) (hCR : ∀ i, lamR i ≤ C_R) :
    let D := Matrix.diagonal (fun i ↦ (lamR i : ℂ))
    ((D * kroneckerLeftRes H t).trace).im = 0 ∧
      0 ≤ ((D * kroneckerLeftRes H t).trace).re ∧
      ((D * kroneckerLeftRes H t).trace).re ≤ (Nr : ℝ) * C_R := by
  intro D
  rw [show (D * kroneckerLeftRes H t).trace =
      ∑ i : Fin Nr, (lamR i : ℂ) * kroneckerLeftRes H t i i by
    simp [D, Matrix.trace, Matrix.diag, Matrix.diagonal_mul], Complex.im_sum, Complex.re_sum]
  refine ⟨Finset.sum_eq_zero fun i _ ↦ by
      simp [Complex.mul_im, (kroneckerLeftRes_diag_props H ht i).1],
    Finset.sum_nonneg fun i _ ↦ by
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      exact mul_nonneg (hR i) (kroneckerLeftRes_diag_props H ht i).2.1, ?_⟩
  calc ∑ i : Fin Nr, ((lamR i : ℂ) * kroneckerLeftRes H t i i).re
      ≤ ∑ _ : Fin Nr, C_R := Finset.sum_le_sum fun i _ ↦ by
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        exact ((mul_le_mul_of_nonneg_left (kroneckerLeftRes_diag_props H ht i).2.2
          (hR i)).trans_eq (mul_one _)).trans (hCR i)
    _ = (Nr : ℝ) * C_R := by simp

private lemma norm_trace_mul_kroneckerLeftRes_le {Nr Nt : ℕ}
    (H : Matrix (Fin Nr) (Fin Nt) ℂ) {t : ℝ} (ht : 0 ≤ t) (A : Matrix (Fin Nr) (Fin Nr) ℂ) :
    ‖(A * kroneckerLeftRes H t).trace‖ ≤ (Nr : ℝ) * ‖A‖ := by
  have h1 : ‖A * kroneckerLeftRes H t‖ ≤ ‖A‖ := by
    calc ‖A * kroneckerLeftRes H t‖ ≤ ‖A‖ * ‖kroneckerLeftRes H t‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ ‖A‖ * 1 := mul_le_mul_of_nonneg_left (norm_kroneckerLeftRes_le_one H ht) (norm_nonneg A)
      _ = ‖A‖ := mul_one _
  exact (Matrix.norm_trace_le_card_mul_l2_opNorm _).trans <| by
    simpa [Fintype.card_fin] using mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg Nr)

private lemma norm_trace_mul_kroneckerRightRes_le {Nr Nt : ℕ}
    (H : Matrix (Fin Nr) (Fin Nt) ℂ) {t : ℝ} (ht : 0 ≤ t) (B : Matrix (Fin Nt) (Fin Nt) ℂ) :
    ‖(B * kroneckerRightRes H t).trace‖ ≤ (Nt : ℝ) * ‖B‖ := by
  have h1 : ‖B * kroneckerRightRes H t‖ ≤ ‖B‖ := by
    calc ‖B * kroneckerRightRes H t‖ ≤ ‖B‖ * ‖kroneckerRightRes H t‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ ‖B‖ * 1 := mul_le_mul_of_nonneg_left (norm_kroneckerRightRes_le_one H ht) (norm_nonneg B)
      _ = ‖B‖ := mul_one _
  exact (Matrix.norm_trace_le_card_mul_l2_opNorm _).trans <| by
    simpa [Fintype.card_fin] using mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg Nt)

/-- `L²`-integrability of `z ↦ α * tr(A * Q(z))` under `CN(0, I)`. -/
theorem memLp_const_mul_trace_leftRes {Nr Nt : ℕ} {α t : ℝ} (hα : 0 ≤ α) (ht : 0 ≤ t)
    (lamR : Fin Nr → ℝ) (lamT : Fin Nt → ℝ) (A : Matrix (Fin Nr) (Fin Nr) ℂ) :
    MemLp (fun z ↦ (α : ℂ) * (A * kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t).trace)
      2 (properComplexGaussianMeasure (0 : Fin Nr × Fin Nt → ℂ) 1) :=
  MemLp.of_bound
    (continuous_const.mul (contDiff_trace_mul_kroneckerLeftRes α lamR lamT ht A).continuous
      |>.aestronglyMeasurable)
    (α * ((Nr : ℝ) * ‖A‖)) (Eventually.of_forall fun z ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hα]
      exact mul_le_mul_of_nonneg_left (norm_trace_mul_kroneckerLeftRes_le _ ht A) hα)

/-- `L²`-integrability of `z ↦ α * tr(B * Q̃(z))` under `CN(0, I)`. -/
theorem memLp_const_mul_trace_rightRes {Nr Nt : ℕ} {α t : ℝ} (hα : 0 ≤ α) (ht : 0 ≤ t)
    (lamR : Fin Nr → ℝ) (lamT : Fin Nt → ℝ) (B : Matrix (Fin Nt) (Fin Nt) ℂ) :
    MemLp (fun z ↦ (α : ℂ) * (B * kroneckerRightRes (kroneckerDiagChannel α lamR lamT z) t).trace)
      2 (properComplexGaussianMeasure (0 : Fin Nr × Fin Nt → ℂ) 1) :=
  MemLp.of_bound
    (continuous_const.mul (contDiff_trace_mul_kroneckerRightRes α lamR lamT ht B).continuous
      |>.aestronglyMeasurable)
    (α * ((Nt : ℝ) * ‖B‖)) (Eventually.of_forall fun z ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hα]
      exact mul_le_mul_of_nonneg_left (norm_trace_mul_kroneckerRightRes_le _ ht B) hα)

/-- Euclidean operator-norm bound for a real nonnegative diagonal matrix. -/
theorem norm_diagonal_ofReal_le {n : ℕ} {lam : Fin n → ℝ} {C : ℝ}
    (hlam : ∀ i, 0 ≤ lam i) (hC_le : ∀ i, lam i ≤ C) (hC_nn : 0 ≤ C) :
    ‖Matrix.diagonal (fun i ↦ (lam i : ℂ))‖ ≤ C := by
  rw [Matrix.l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg hC_nn).2 fun i ↦ ?_
  rw [Complex.norm_real, Real.norm_of_nonneg (hlam i)]; exact hC_le i

/-- Reality, nonnegativity, and upper bound for the mean trace `𝔼[α tr(D_R Q)]`. -/
theorem integral_beta_props {Nr Nt : ℕ} {α t C_R : ℝ}
    {lamR : Fin Nr → ℝ} {lamT : Fin Nt → ℝ}
    (hα : 0 ≤ α) (ht : 0 ≤ t) (hR : ∀ i, 0 ≤ lamR i) (hCR : ∀ i, lamR i ≤ C_R) :
    let μ := properComplexGaussianMeasure (0 : Fin Nr × Fin Nt → ℂ) 1
    let D_R := Matrix.diagonal (fun i ↦ (lamR i : ℂ))
    let betaBar := ∫ z,
      (α : ℂ) * (D_R * kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t).trace ∂μ
    betaBar = (betaBar.re : ℂ) ∧ 0 ≤ betaBar.re ∧ betaBar.re ≤ ((Nr : ℝ) * α) * C_R := by
  intro μ D_R betaBar
  have hint := (memLp_const_mul_trace_leftRes hα ht lamR lamT D_R).integrable one_le_two
  have him_comm : ∫ z, ((α : ℂ) *
      (D_R * kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t).trace).im ∂μ = betaBar.im :=
    Complex.imCLM.integral_comp_comm hint
  have hre_comm : ∫ z, ((α : ℂ) *
      (D_R * kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t).trace).re ∂μ = betaBar.re :=
    Complex.reCLM.integral_comp_comm hint
  have him : betaBar.im = 0 := by
    rw [← him_comm]; refine integral_eq_zero_of_ae (Eventually.of_forall fun z ↦ ?_)
    dsimp only; rw [Complex.mul_im, Complex.ofReal_im, zero_mul, add_zero]
    have h0 : (D_R * kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t).trace.im = 0 :=
      (trace_diagonal_mul_kroneckerLeftRes_props _ ht hR hCR).1
    rw [h0, mul_zero]; rfl
  refine ⟨Complex.ext rfl (by simp [him]), ?_, ?_⟩
  · rw [← hre_comm]; refine integral_nonneg fun z ↦ ?_
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_nonneg hα (trace_diagonal_mul_kroneckerLeftRes_props _ ht hR hCR).2.1
  · rw [← hre_comm]
    have hle := integral_mono (Complex.reCLM.integrable_comp hint)
      (integrable_const (((Nr : ℝ) * α) * C_R)) fun z ↦ by
        simp only [Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero]
        have h := (trace_diagonal_mul_kroneckerLeftRes_props
          (kroneckerDiagChannel α lamR lamT z) ht hR hCR).2.2
        exact (mul_le_mul_of_nonneg_left h hα).trans_eq (by ring)
    simpa [μ] using hle

/-- Reality, nonnegativity, and upper bound for the mean trace `𝔼[α tr(D_T Q̃)]`. -/
theorem integral_betaT_props {Nr Nt : ℕ} {α t C_T : ℝ}
    {lamR : Fin Nr → ℝ} {lamT : Fin Nt → ℝ}
    (hα : 0 ≤ α) (ht : 0 ≤ t) (hT : ∀ j, 0 ≤ lamT j) (hCT : ∀ j, lamT j ≤ C_T) :
    let μ := properComplexGaussianMeasure (0 : Fin Nr × Fin Nt → ℂ) 1
    let D_T := Matrix.diagonal (fun j ↦ (lamT j : ℂ))
    let betaTBar := ∫ z,
      (α : ℂ) * (D_T * kroneckerRightRes (kroneckerDiagChannel α lamR lamT z) t).trace ∂μ
    betaTBar = (betaTBar.re : ℂ) ∧ 0 ≤ betaTBar.re ∧ betaTBar.re ≤ ((Nt : ℝ) * α) * C_T := by
  intro μ D_T betaTBar
  have heq : betaTBar = ∫ w, (α : ℂ) *
      (D_T * kroneckerLeftRes (kroneckerDiagChannel α lamT lamR w) t).trace
      ∂properComplexGaussianMeasure (0 : Fin Nt × Fin Nr → ℂ) 1 := by
    rw [← integral_swapConj (fun w ↦ (α : ℂ) *
      (D_T * kroneckerLeftRes (kroneckerDiagChannel α lamT lamR w) t).trace)]
    exact integral_congr_ae (Eventually.of_forall fun z ↦ by
      dsimp only; rw [kroneckerLeftRes_swapConj])
  rw [heq]; exact integral_beta_props hα ht hT hCT

end SymmetryAndBasics

/-! ### Section 2: Complex Gaussian Poincaré–Nash variance bounds -/

section PoincareNash

private lemma wirtingerDeriv_const_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (c : ℂ) {f : E → ℂ} {x : E} (hf : DifferentiableAt ℝ f x) (v : E) :
    wirtingerDeriv (fun y ↦ c * f y) x v = c * wirtingerDeriv f x v := by
  have h := TauCeti.wirtingerDeriv_smul_apply (c := fun _ : E ↦ c) (g := f)
    (differentiableAt_const c) hf v
  have h0 : wirtingerDeriv (fun _ : E ↦ c) x v = 0 := by
    rw [wirtingerDeriv_apply, fderiv_const_apply]; simp
  simpa only [smul_eq_mul, h0, zero_mul, add_zero] using h

private lemma conjWirtingerDeriv_const_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (c : ℂ) {f : E → ℂ} {x : E} (hf : DifferentiableAt ℝ f x) (v : E) :
    conjWirtingerDeriv (fun y ↦ c * f y) x v = c * conjWirtingerDeriv f x v := by
  have h := TauCeti.conjWirtingerDeriv_smul_apply (c := fun _ : E ↦ c) (g := f)
    (differentiableAt_const c) hf v
  have h0 : conjWirtingerDeriv (fun _ : E ↦ c) x v = 0 := by
    rw [conjWirtingerDeriv_apply, fderiv_const_apply]; simp
  simpa only [smul_eq_mul, h0, zero_mul, add_zero] using h

private lemma continuous_wirtingerDeriv_of_contDiff {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] {f : E → ℂ} (hf : ContDiff ℝ 1 f) (e : E) :
    Continuous (fun z ↦ wirtingerDeriv f z e) ∧
      Continuous (fun z ↦ conjWirtingerDeriv f z e) := by
  have hfd : Continuous (fderiv ℝ f) := hf.continuous_fderiv one_ne_zero
  have h1 := hfd.clm_apply (continuous_const : Continuous fun _ : E ↦ e)
  have h2 := hfd.clm_apply (continuous_const : Continuous fun _ : E ↦ Complex.I • e)
  refine ⟨?_, ?_⟩
  · rw [show (fun z ↦ wirtingerDeriv f z e) =
        fun z ↦ (2 : ℂ)⁻¹ • (fderiv ℝ f z e - Complex.I • fderiv ℝ f z (Complex.I • e)) from
      funext fun z ↦ wirtingerDeriv_apply f z e]
    exact (h1.sub (h2.const_smul Complex.I)).const_smul (2 : ℂ)⁻¹
  · rw [show (fun z ↦ conjWirtingerDeriv f z e) =
        fun z ↦ (2 : ℂ)⁻¹ • (fderiv ℝ f z e + Complex.I • fderiv ℝ f z (Complex.I • e)) from
      funext fun z ↦ conjWirtingerDeriv_apply f z e]
    exact (h1.add (h2.const_smul Complex.I)).const_smul (2 : ℂ)⁻¹

private lemma frob_weighted_sum_le {m n : ℕ} {α t C₁ C₂ K : ℝ}
    {w₁ : Fin m → ℝ} {w₂ : Fin n → ℝ} (hα : 0 ≤ α) (ht : 0 ≤ t)
    (hw₂ : ∀ j, 0 ≤ w₂ j) (hC₁ : ∀ i, w₁ i ≤ C₁) (hC₂ : ∀ j, w₂ j ≤ C₂)
    (hC₁_nn : 0 ≤ C₁) (hC₂_nn : 0 ≤ C₂)
    (M : Matrix (Fin m) (Fin n) ℂ) (hM : ‖M‖ ≤ K * Real.sqrt t) :
    ∑ i : Fin m, ∑ j : Fin n, α ^ 2 * (α * w₁ i * w₂ j) * ‖M i j‖ ^ 2 ≤
      K ^ 2 * t * ((m : ℝ) * α) * α ^ 2 * C₁ * C₂ := by
  have hle1 : ∑ i : Fin m, ∑ j : Fin n, α ^ 2 * (α * w₁ i * w₂ j) * ‖M i j‖ ^ 2 ≤
      α ^ 3 * C₁ * C₂ * ∑ i : Fin m, ∑ j : Fin n, ‖M i j‖ ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
    have hw : α * w₁ i * w₂ j ≤ α * C₁ * C₂ :=
      mul_le_mul (mul_le_mul_of_nonneg_left (hC₁ i) hα) (hC₂ j) (hw₂ j) (mul_nonneg hα hC₁_nn)
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw (sq_nonneg α))
      (sq_nonneg _)).trans_eq (by ring)
  have hMsq : ‖M‖ ^ 2 ≤ K ^ 2 * t :=
    (pow_le_pow_left₀ (norm_nonneg _) hM 2).trans_eq (by rw [mul_pow, Real.sq_sqrt ht])
  have hfrob : ∑ i : Fin m, ∑ j : Fin n, ‖M i j‖ ^ 2 ≤ (m : ℝ) * (K ^ 2 * t) :=
    (Matrix.sum_sum_norm_sq_le_card_mul_l2_opNorm_sq M).trans <| by
      simpa [Fintype.card_fin] using mul_le_mul_of_nonneg_left hMsq (Nat.cast_nonneg m)
  exact (hle1.trans (mul_le_mul_of_nonneg_left hfrob (by positivity))).trans_eq (by ring)

private lemma poincare_of_matrix_wirtinger {Nr Nt : ℕ} {α t C_R C_T K Mf : ℝ}
    {lamR : Fin Nr → ℝ} {lamT : Fin Nt → ℝ}
    (hα : 0 ≤ α) (ht : 0 ≤ t) (hR : ∀ i, 0 ≤ lamR i) (hT : ∀ j, 0 ≤ lamT j)
    (hCR : ∀ i, lamR i ≤ C_R) (hCT : ∀ j, lamT j ≤ C_T)
    (hCR_nn : 0 ≤ C_R) (hCT_nn : 0 ≤ C_T)
    {f : (Fin Nr × Fin Nt → ℂ) → ℂ} (hf : ContDiff ℝ 1 f) (hfb : ∀ z, ‖f z‖ ≤ Mf)
    (M₁ : (Fin Nr × Fin Nt → ℂ) → Matrix (Fin Nt) (Fin Nr) ℂ)
    (M₂ : (Fin Nr × Fin Nt → ℂ) → Matrix (Fin Nr) (Fin Nt) ℂ)
    (hM₁ : ∀ z, ‖M₁ z‖ ≤ K * Real.sqrt t) (hM₂ : ∀ z, ‖M₂ z‖ ≤ K * Real.sqrt t)
    (hw : ∀ z i j, wirtingerDeriv f z (Pi.single (i, j) 1) =
      (α : ℂ) * ((Real.sqrt (α * lamR i * lamT j) : ℝ) : ℂ) * M₁ z j i)
    (hc : ∀ z i j, conjWirtingerDeriv f z (Pi.single (i, j) 1) =
      (α : ℂ) * ((Real.sqrt (α * lamR i * lamT j) : ℝ) : ℂ) * M₂ z i j) :
    let μ := properComplexGaussianMeasure (0 : Fin Nr × Fin Nt → ℂ) 1
    ∫ z, ‖f z - ∫ y, f y ∂μ‖ ^ 2 ∂μ ≤
      K ^ 2 * t * (((Nr : ℝ) + (Nt : ℝ)) * α) * α ^ 2 * C_R * C_T := by
  intro μ
  have hfm : MemLp f 2 μ :=
    MemLp.of_bound hf.continuous.aestronglyMeasurable Mf (Eventually.of_forall hfb)
  have hsq_le : ∀ i j, Real.sqrt (α * lamR i * lamT j) ≤ Real.sqrt (α * C_R * C_T) := fun i j ↦
    Real.sqrt_le_sqrt (mul_le_mul (mul_le_mul_of_nonneg_left (hCR i) hα) (hCT j) (hT j)
      (mul_nonneg hα hCR_nn))
  have hdw : ∀ p : Fin Nr × Fin Nt, MemLp (fun z ↦ wirtingerDeriv f z (Pi.single p 1)) 2 μ := by
    rintro ⟨i, j⟩
    refine MemLp.of_bound
      (continuous_wirtingerDeriv_of_contDiff hf (Pi.single (i, j) 1)).1.aestronglyMeasurable
      (α * Real.sqrt (α * C_R * C_T) * (K * Real.sqrt t)) (Eventually.of_forall fun z ↦ ?_)
    rw [hw z i j, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hα, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hsq_le i j) hα)
      ((Matrix.norm_apply_le_l2_opNorm (M₁ z) j i).trans (hM₁ z)) (norm_nonneg _)
      (mul_nonneg hα (Real.sqrt_nonneg _))
  have hdc : ∀ p : Fin Nr × Fin Nt, MemLp (fun z ↦ conjWirtingerDeriv f z (Pi.single p 1)) 2 μ := by
    rintro ⟨i, j⟩
    refine MemLp.of_bound
      (continuous_wirtingerDeriv_of_contDiff hf (Pi.single (i, j) 1)).2.aestronglyMeasurable
      (α * Real.sqrt (α * C_R * C_T) * (K * Real.sqrt t)) (Eventually.of_forall fun z ↦ ?_)
    rw [hc z i j, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hα, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hsq_le i j) hα)
      ((Matrix.norm_apply_le_l2_opNorm (M₂ z) i j).trans (hM₂ z)) (norm_nonneg _)
      (mul_nonneg hα (Real.sqrt_nonneg _))
  have hP := integral_norm_sub_integral_sq_le_properComplex (v := (1 : NNReal)) hf
    (by rwa [properComplexGaussian_one_smul])
    (fun p ↦ by rw [properComplexGaussian_one_smul]; exact hdw p)
    (fun p ↦ by rw [properComplexGaussian_one_smul]; exact hdc p)
  rw [properComplexGaussian_one_smul, NNReal.coe_one, one_mul] at hP
  refine hP.trans ?_
  have hint_p : ∀ p : Fin Nr × Fin Nt, Integrable (fun z ↦
      ‖wirtingerDeriv f z (Pi.single p 1)‖ ^ 2 + ‖conjWirtingerDeriv f z (Pi.single p 1)‖ ^ 2) μ :=
    fun p ↦ (hdw p).norm.integrable_sq.add (hdc p).norm.integrable_sq
  rw [← integral_sum' Finset.univ fun p _ ↦ hint_p p]
  have hpt : ∀ z, ∑ p : Fin Nr × Fin Nt,
      (‖wirtingerDeriv f z (Pi.single p 1)‖ ^ 2 + ‖conjWirtingerDeriv f z (Pi.single p 1)‖ ^ 2) ≤
      K ^ 2 * t * (((Nr : ℝ) + (Nt : ℝ)) * α) * α ^ 2 * C_R * C_T := fun z ↦ by
    rw [Finset.sum_add_distrib, Fintype.sum_prod_type, Fintype.sum_prod_type]
    have h1 : ∑ i : Fin Nr, ∑ j : Fin Nt, ‖wirtingerDeriv f z (Pi.single (i, j) 1)‖ ^ 2 ≤
        K ^ 2 * t * ((Nt : ℝ) * α) * α ^ 2 * C_R * C_T := by
      rw [Finset.sum_comm, show ∑ j : Fin Nt, ∑ i : Fin Nr,
            ‖wirtingerDeriv f z (Pi.single (i, j) 1)‖ ^ 2 =
          ∑ j : Fin Nt, ∑ i : Fin Nr, α ^ 2 * (α * lamT j * lamR i) * ‖M₁ z j i‖ ^ 2 from
        Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by
          rw [hw z i j, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, mul_pow, mul_pow,
            Real.norm_eq_abs, sq_abs, Real.norm_eq_abs, sq_abs,
            Real.sq_sqrt (mul_nonneg (mul_nonneg hα (hR i)) (hT j)), mul_right_comm α (lamR i)]]
      exact (frob_weighted_sum_le hα ht hR hCT hCR hCT_nn hCR_nn (M₁ z) (hM₁ z)).trans_eq
        (by ring)
    have h2 : ∑ i : Fin Nr, ∑ j : Fin Nt, ‖conjWirtingerDeriv f z (Pi.single (i, j) 1)‖ ^ 2 ≤
        K ^ 2 * t * ((Nr : ℝ) * α) * α ^ 2 * C_R * C_T := by
      rw [show ∑ i : Fin Nr, ∑ j : Fin Nt, ‖conjWirtingerDeriv f z (Pi.single (i, j) 1)‖ ^ 2 =
          ∑ i : Fin Nr, ∑ j : Fin Nt, α ^ 2 * (α * lamR i * lamT j) * ‖M₂ z i j‖ ^ 2 from
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
          rw [hc z i j, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, mul_pow, mul_pow,
            Real.norm_eq_abs, sq_abs, Real.norm_eq_abs, sq_abs,
            Real.sq_sqrt (mul_nonneg (mul_nonneg hα (hR i)) (hT j))]]
      exact frob_weighted_sum_le hα ht hT hCR hCT hCR_nn hCT_nn (M₂ z) (hM₂ z)
    linarith
  have hint_sum := integrable_sum' Finset.univ fun p _ ↦
    (hdw p).norm.integrable_sq.add (hdc p).norm.integrable_sq
  simpa [μ] using integral_mono hint_sum (integrable_const _) hpt

private lemma norm_smul_conjTranspose_mul_Q_mul_Q_le {Nr Nt : ℕ}
    (H : Matrix (Fin Nr) (Fin Nt) ℂ) {t : ℝ} (ht : 0 ≤ t) (A : Matrix (Fin Nr) (Fin Nr) ℂ) :
    ‖(-(t : ℂ)) • (Hᴴ * kroneckerLeftRes H t * A * kroneckerLeftRes H t)‖ ≤
      (1 / 2) * ‖A‖ * Real.sqrt t := by
  set Q := kroneckerLeftRes H t
  have hsq : ((Real.sqrt t : ℂ) * (Real.sqrt t : ℂ)) = (t : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt ht
  rw [neg_smul, norm_neg, show (t : ℂ) • (Hᴴ * Q * A * Q) =
      (Real.sqrt t : ℂ) • (((Real.sqrt t : ℂ) • (Hᴴ * Q)) * A * Q) by
    simp only [Matrix.smul_mul, smul_smul, hsq],
    norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg t)]
  have h1 : ‖((Real.sqrt t : ℂ) • (Hᴴ * Q)) * A * Q‖ ≤ (1 / 2) * ‖A‖ :=
    (Matrix.l2_opNorm_mul _ _).trans <|
      (mul_le_mul (Matrix.l2_opNorm_mul _ _) (norm_kroneckerLeftRes_le_one H ht) (norm_nonneg _)
        (by positivity)).trans <| by
      rw [mul_one]
      exact mul_le_mul_of_nonneg_right
        (norm_sqrt_smul_conjTranspose_mul_kroneckerLeftRes_le H ht) (norm_nonneg A)
  linarith [mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg t)]

private lemma norm_smul_Q_mul_Q_mul_H_le {Nr Nt : ℕ}
    (H : Matrix (Fin Nr) (Fin Nt) ℂ) {t : ℝ} (ht : 0 ≤ t) (A : Matrix (Fin Nr) (Fin Nr) ℂ) :
    ‖(-(t : ℂ)) • (kroneckerLeftRes H t * A * kroneckerLeftRes H t * H)‖ ≤
      (1 / 2) * ‖A‖ * Real.sqrt t := by
  have h := norm_smul_conjTranspose_mul_Q_mul_Q_le H ht Aᴴ
  rw [Matrix.l2_opNorm_conjTranspose, ← Matrix.l2_opNorm_conjTranspose] at h
  simpa only [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose,
    conjTranspose_kroneckerLeftRes H ht, star_neg, Complex.star_def, Complex.conj_ofReal,
    Matrix.mul_assoc] using h

/-- **Poincaré–Nash variance bound for linear left-resolvent traces**:
`𝔼[‖α tr(A Q) - 𝔼[α tr(A Q)]‖²] ≤ (1/4) t ((Nr + Nt) α) α² C_R C_T ‖A‖²`. -/
theorem variance_trace_mul_kroneckerLeftRes_le {Nr Nt : ℕ} {α t C_R C_T : ℝ}
    {lamR : Fin Nr → ℝ} {lamT : Fin Nt → ℝ}
    (hα : 0 ≤ α) (ht : 0 ≤ t) (hR : ∀ i, 0 ≤ lamR i) (hT : ∀ j, 0 ≤ lamT j)
    (hCR : ∀ i, lamR i ≤ C_R) (hCT : ∀ j, lamT j ≤ C_T)
    (hCR_nn : 0 ≤ C_R) (hCT_nn : 0 ≤ C_T) (A : Matrix (Fin Nr) (Fin Nr) ℂ) :
    let μ := properComplexGaussianMeasure (0 : Fin Nr × Fin Nt → ℂ) 1
    let f := fun z ↦ (α : ℂ) * (A * kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t).trace
    ∫ z, ‖f z - ∫ y, f y ∂μ‖ ^ 2 ∂μ ≤
      (1 / 4) * t * (((Nr : ℝ) + (Nt : ℝ)) * α) * α ^ 2 * C_R * C_T * ‖A‖ ^ 2 := by
  intro μ f
  have hP := poincare_of_matrix_wirtinger (K := (1 / 2) * ‖A‖) (Mf := α * ((Nr : ℝ) * ‖A‖))
    hα ht hR hT hCR hCT hCR_nn hCT_nn
    (contDiff_const.mul (contDiff_trace_mul_kroneckerLeftRes α lamR lamT ht A))
    (fun z ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hα]
      exact mul_le_mul_of_nonneg_left (norm_trace_mul_kroneckerLeftRes_le _ ht A) hα)
    (fun z ↦ (-(t : ℂ)) • ((kroneckerDiagChannel α lamR lamT z)ᴴ *
      kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t * A *
      kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t))
    (fun z ↦ (-(t : ℂ)) • (kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t * A *
      kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t *
      kroneckerDiagChannel α lamR lamT z))
    (fun z ↦ norm_smul_conjTranspose_mul_Q_mul_Q_le _ ht A)
    (fun z ↦ norm_smul_Q_mul_Q_mul_H_le _ ht A)
    (fun z i j ↦ by
      rw [wirtingerDeriv_const_mul (α : ℂ)
        (differentiable_trace_mul_kroneckerLeftRes α lamR lamT ht A z),
        wirtingerDeriv_trace_mul_kroneckerLeftRes α lamR lamT ht A z i j]
      simp only [Matrix.smul_apply, smul_eq_mul]; ring)
    (fun z i j ↦ by
      rw [conjWirtingerDeriv_const_mul (α : ℂ)
        (differentiable_trace_mul_kroneckerLeftRes α lamR lamT ht A z),
        conjWirtingerDeriv_trace_mul_kroneckerLeftRes α lamR lamT ht A z i j]
      simp only [Matrix.smul_apply, smul_eq_mul]; ring)
  exact hP.trans_eq (by ring)

/-- **Poincaré–Nash variance bound for linear right-resolvent traces** (by transpose-conjugation
symmetry): `𝔼[‖α tr(B Q̃) - 𝔼[α tr(B Q̃)]‖²] ≤ (1/4) t ((Nr + Nt) α) α² C_R C_T ‖B‖²`. -/
theorem variance_trace_mul_kroneckerRightRes_le {Nr Nt : ℕ} {α t C_R C_T : ℝ}
    {lamR : Fin Nr → ℝ} {lamT : Fin Nt → ℝ}
    (hα : 0 ≤ α) (ht : 0 ≤ t) (hR : ∀ i, 0 ≤ lamR i) (hT : ∀ j, 0 ≤ lamT j)
    (hCR : ∀ i, lamR i ≤ C_R) (hCT : ∀ j, lamT j ≤ C_T)
    (hCR_nn : 0 ≤ C_R) (hCT_nn : 0 ≤ C_T) (B : Matrix (Fin Nt) (Fin Nt) ℂ) :
    let μ := properComplexGaussianMeasure (0 : Fin Nr × Fin Nt → ℂ) 1
    let f := fun z ↦
      (α : ℂ) * (B * kroneckerRightRes (kroneckerDiagChannel α lamR lamT z) t).trace
    ∫ z, ‖f z - ∫ y, f y ∂μ‖ ^ 2 ∂μ ≤
      (1 / 4) * t * (((Nr : ℝ) + (Nt : ℝ)) * α) * α ^ 2 * C_R * C_T * ‖B‖ ^ 2 := by
  intro μ f
  let μ' := properComplexGaussianMeasure (0 : Fin Nt × Fin Nr → ℂ) 1
  let g : (Fin Nt × Fin Nr → ℂ) → ℂ := fun w ↦
    (α : ℂ) * (B * kroneckerLeftRes (kroneckerDiagChannel α lamT lamR w) t).trace
  have hmean : ∫ y, f y ∂μ = ∫ w, g w ∂μ' := by
    rw [← integral_swapConj g]
    exact integral_congr_ae (Eventually.of_forall fun z ↦ by simp only [f, g,
      kroneckerLeftRes_swapConj])
  have hvar : ∫ z, ‖f z - ∫ y, f y ∂μ‖ ^ 2 ∂μ = ∫ w, ‖g w - ∫ y, g y ∂μ'‖ ^ 2 ∂μ' := by
    rw [hmean, ← integral_swapConj (fun w ↦ ‖g w - ∫ y, g y ∂μ'‖ ^ 2)]
    exact integral_congr_ae (Eventually.of_forall fun z ↦ by simp only [f, g,
      kroneckerLeftRes_swapConj])
  rw [hvar]
  exact (variance_trace_mul_kroneckerLeftRes_le
    hα ht hT hR hCT hCR hCT_nn hCR_nn B).trans_eq (by ring)

/-- **Poincaré–Nash variance bound for bilinear resolvent traces**:
`𝔼[‖α tr(A Q B Q) - 𝔼[α tr(A Q B Q)]‖²] ≤ t ((Nr + Nt) α) α² C_R C_T ‖A‖² ‖B‖²`. -/
theorem variance_trace_mul_kroneckerLeftRes_mul_kroneckerLeftRes_le
    {Nr Nt : ℕ} {α t C_R C_T : ℝ} {lamR : Fin Nr → ℝ} {lamT : Fin Nt → ℝ}
    (hα : 0 ≤ α) (ht : 0 ≤ t) (hR : ∀ i, 0 ≤ lamR i) (hT : ∀ j, 0 ≤ lamT j)
    (hCR : ∀ i, lamR i ≤ C_R) (hCT : ∀ j, lamT j ≤ C_T)
    (hCR_nn : 0 ≤ C_R) (hCT_nn : 0 ≤ C_T) (A B : Matrix (Fin Nr) (Fin Nr) ℂ) :
    let μ := properComplexGaussianMeasure (0 : Fin Nr × Fin Nt → ℂ) 1
    let f := fun z ↦ let Q := kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t
      (α : ℂ) * (A * Q * B * Q).trace
    ∫ z, ‖f z - ∫ y, f y ∂μ‖ ^ 2 ∂μ ≤
      t * (((Nr : ℝ) + (Nt : ℝ)) * α) * α ^ 2 * C_R * C_T * ‖A‖ ^ 2 * ‖B‖ ^ 2 := by
  intro μ f
  have hXY : ∀ (X Y : Matrix (Fin Nr) (Fin Nr) ℂ) (H : Matrix (Fin Nr) (Fin Nt) ℂ),
      ‖X * kroneckerLeftRes H t * Y‖ ≤ ‖X‖ * ‖Y‖ := fun X Y H ↦ by
    have h1 : ‖X * kroneckerLeftRes H t‖ ≤ ‖X‖ :=
      (Matrix.l2_opNorm_mul X _).trans <| by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left
          (norm_kroneckerLeftRes_le_one H ht) (norm_nonneg X)
    exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right h1 (norm_nonneg Y))
  have hP := poincare_of_matrix_wirtinger (K := ‖A‖ * ‖B‖) (Mf := α * ((Nr : ℝ) * (‖A‖ * ‖B‖)))
    hα ht hR hT hCR hCT hCR_nn hCT_nn
    (contDiff_const.mul
      (contDiff_trace_mul_kroneckerLeftRes_mul_kroneckerLeftRes α lamR lamT ht A B))
    (fun z ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hα]
      exact mul_le_mul_of_nonneg_left
        ((norm_trace_mul_kroneckerLeftRes_le _ ht _).trans
          (mul_le_mul_of_nonneg_left (hXY A B _) (Nat.cast_nonneg Nr))) hα)
    (fun z ↦ let H := kroneckerDiagChannel α lamR lamT z
      let Q := kroneckerLeftRes H t
      (-(t : ℂ)) • (Hᴴ * Q * (B * Q * A) * Q) + (-(t : ℂ)) • (Hᴴ * Q * (A * Q * B) * Q))
    (fun z ↦ let H := kroneckerDiagChannel α lamR lamT z
      let Q := kroneckerLeftRes H t
      (-(t : ℂ)) • (Q * (B * Q * A) * Q * H) + (-(t : ℂ)) • (Q * (A * Q * B) * Q * H))
    (fun z ↦ by
      have h1 := norm_smul_conjTranspose_mul_Q_mul_Q_le (kroneckerDiagChannel α lamR lamT z) ht
        (B * kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t * A)
      have h2 := norm_smul_conjTranspose_mul_Q_mul_Q_le (kroneckerDiagChannel α lamR lamT z) ht
        (A * kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t * B)
      have hb1 := hXY B A (kroneckerDiagChannel α lamR lamT z)
      have hb2 := hXY A B (kroneckerDiagChannel α lamR lamT z)
      have htri := (norm_add_le _ _).trans (add_le_add h1 h2)
      nlinarith [Real.sqrt_nonneg t])
    (fun z ↦ by
      have h1 := norm_smul_Q_mul_Q_mul_H_le (kroneckerDiagChannel α lamR lamT z) ht
        (B * kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t * A)
      have h2 := norm_smul_Q_mul_Q_mul_H_le (kroneckerDiagChannel α lamR lamT z) ht
        (A * kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t * B)
      have hb1 := hXY B A (kroneckerDiagChannel α lamR lamT z)
      have hb2 := hXY A B (kroneckerDiagChannel α lamR lamT z)
      have htri := (norm_add_le _ _).trans (add_le_add h1 h2)
      nlinarith [Real.sqrt_nonneg t])
    (fun z i j ↦ by
      rw [wirtingerDeriv_const_mul (α : ℂ)
        (differentiable_trace_mul_kroneckerLeftRes_mul_kroneckerLeftRes α lamR lamT ht A B z),
        wirtingerDeriv_trace_mul_kroneckerLeftRes_mul_kroneckerLeftRes α lamR lamT ht A B z i j]
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_assoc]; ring)
    (fun z i j ↦ by
      rw [conjWirtingerDeriv_const_mul (α : ℂ)
        (differentiable_trace_mul_kroneckerLeftRes_mul_kroneckerLeftRes α lamR lamT ht A B z),
        conjWirtingerDeriv_trace_mul_kroneckerLeftRes_mul_kroneckerLeftRes α lamR lamT ht A B z i j]
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_assoc]; ring)
  exact hP.trans_eq (by ring)

private lemma l2_opNorm_mul5_le {m₁ m₂ m₃ m₄ m₅ m₆ : ℕ}
    (X₁ : Matrix (Fin m₁) (Fin m₂) ℂ) (X₂ : Matrix (Fin m₂) (Fin m₃) ℂ)
    (X₃ : Matrix (Fin m₃) (Fin m₄) ℂ) (X₄ : Matrix (Fin m₄) (Fin m₅) ℂ)
    (X₅ : Matrix (Fin m₅) (Fin m₆) ℂ) :
    ‖X₁ * X₂ * X₃ * X₄ * X₅‖ ≤ ‖X₁‖ * ‖X₂‖ * ‖X₃‖ * ‖X₄‖ * ‖X₅‖ := by
  calc ‖X₁ * X₂ * X₃ * X₄ * X₅‖ ≤ ‖X₁ * X₂ * X₃ * X₄‖ * ‖X₅‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ (‖X₁ * X₂ * X₃‖ * ‖X₄‖) * ‖X₅‖ := by gcongr; exact Matrix.l2_opNorm_mul _ _
    _ ≤ ((‖X₁ * X₂‖ * ‖X₃‖) * ‖X₄‖) * ‖X₅‖ := by gcongr; exact Matrix.l2_opNorm_mul _ _
    _ ≤ (((‖X₁‖ * ‖X₂‖) * ‖X₃‖) * ‖X₄‖) * ‖X₅‖ := by gcongr; exact Matrix.l2_opNorm_mul _ _

private lemma norm_channel_quad_deriv_le {Nr Nt : ℕ} (H : Matrix (Fin Nr) (Fin Nt) ℂ)
    {t : ℝ} (ht : 0 ≤ t) (A : Matrix (Fin Nr) (Fin Nr) ℂ) (B : Matrix (Fin Nt) (Fin Nt) ℂ) :
    let Q := kroneckerLeftRes H t; let Qt := kroneckerRightRes H t
    ‖(t : ℂ) • (Qt * B * Hᴴ * Q * A * Q) -
      ((t : ℂ) ^ 2) • (Hᴴ * Q * A * Q * H * B * Hᴴ * Q)‖ ≤ ‖A‖ * ‖B‖ * Real.sqrt t := by
  intro Q Qt
  have hsq : ((Real.sqrt t : ℂ) * (Real.sqrt t : ℂ)) = (t : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt ht
  have ht1 : ‖(t : ℂ) • (Qt * B * Hᴴ * Q * A * Q)‖ ≤ (1 / 2) * ‖A‖ * ‖B‖ * Real.sqrt t := by
    rw [show (t : ℂ) • (Qt * B * Hᴴ * Q * A * Q) =
        (Real.sqrt t : ℂ) • (Qt * B * ((Real.sqrt t : ℂ) • (Hᴴ * Q)) * A * Q) by
      simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, hsq, Matrix.mul_assoc],
      norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg t)]
    have h : ‖Qt * B * ((Real.sqrt t : ℂ) • (Hᴴ * Q)) * A * Q‖ ≤ (1 / 2) * ‖A‖ * ‖B‖ :=
      (l2_opNorm_mul5_le Qt B ((Real.sqrt t : ℂ) • (Hᴴ * Q)) A Q).trans <|
        (show ‖Qt‖ * ‖B‖ * ‖(Real.sqrt t : ℂ) • (Hᴴ * Q)‖ * ‖A‖ * ‖Q‖ ≤
            1 * ‖B‖ * (1 / 2) * ‖A‖ * 1 by
          gcongr
          · exact norm_kroneckerRightRes_le_one H ht
          · exact norm_sqrt_smul_conjTranspose_mul_kroneckerLeftRes_le H ht
          · exact norm_kroneckerLeftRes_le_one H ht).trans_eq (by ring)
    exact (mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg t)).trans_eq (by ring)
  have ht2 : ‖((t : ℂ) ^ 2) • (Hᴴ * Q * A * Q * H * B * Hᴴ * Q)‖ ≤
      (1 / 8) * ‖A‖ * ‖B‖ * Real.sqrt t := by
    rw [show ((t : ℂ) ^ 2) • (Hᴴ * Q * A * Q * H * B * Hᴴ * Q) =
        (Real.sqrt t : ℂ) • (((Real.sqrt t : ℂ) • (Hᴴ * Q)) * A *
          ((Real.sqrt t : ℂ) • (Q * H)) * B * ((Real.sqrt t : ℂ) • (Hᴴ * Q))) by
      simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_assoc]
      congr 1; rw [sq, ← hsq]; ring,
      norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg t)]
    have h : ‖((Real.sqrt t : ℂ) • (Hᴴ * Q)) * A * ((Real.sqrt t : ℂ) • (Q * H)) * B *
        ((Real.sqrt t : ℂ) • (Hᴴ * Q))‖ ≤ (1 / 8) * ‖A‖ * ‖B‖ :=
      (l2_opNorm_mul5_le ((Real.sqrt t : ℂ) • (Hᴴ * Q)) A
        ((Real.sqrt t : ℂ) • (Q * H)) B ((Real.sqrt t : ℂ) • (Hᴴ * Q))).trans <|
        (show _ ≤ (1 / 2) * ‖A‖ * (1 / 2) * ‖B‖ * (1 / 2) by
          gcongr
          · exact norm_sqrt_smul_conjTranspose_mul_kroneckerLeftRes_le H ht
          · exact norm_sqrt_smul_kroneckerLeftRes_mul_le H ht
          · exact norm_sqrt_smul_conjTranspose_mul_kroneckerLeftRes_le H ht).trans_eq (by ring)
    exact (mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg t)).trans_eq (by ring)
  have htri := (norm_sub_le _ _).trans (add_le_add ht1 ht2)
  have hnn : 0 ≤ ‖A‖ * ‖B‖ * Real.sqrt t := by positivity
  linarith

/-- **Poincaré–Nash variance bound for channel-quadratic resolvent traces**:
`𝔼[‖t α tr(A Q H B Hᴴ Q) - 𝔼[t α tr(A Q H B Hᴴ Q)]‖²] ≤ t ((Nr + Nt) α) α² C_R C_T ‖A‖² ‖B‖²`. -/
theorem variance_trace_kroneckerLeftRes_channel_quad_le
    {Nr Nt : ℕ} {α t C_R C_T : ℝ} {lamR : Fin Nr → ℝ} {lamT : Fin Nt → ℝ}
    (hα : 0 ≤ α) (ht : 0 ≤ t) (hR : ∀ i, 0 ≤ lamR i) (hT : ∀ j, 0 ≤ lamT j)
    (hCR : ∀ i, lamR i ≤ C_R) (hCT : ∀ j, lamT j ≤ C_T)
    (hCR_nn : 0 ≤ C_R) (hCT_nn : 0 ≤ C_T)
    (A : Matrix (Fin Nr) (Fin Nr) ℂ) (B : Matrix (Fin Nt) (Fin Nt) ℂ) :
    let μ := properComplexGaussianMeasure (0 : Fin Nr × Fin Nt → ℂ) 1
    let f := fun z ↦ let H := kroneckerDiagChannel α lamR lamT z; let Q := kroneckerLeftRes H t
      (t : ℂ) * (α : ℂ) * (A * Q * H * B * Hᴴ * Q).trace
    ∫ z, ‖f z - ∫ y, f y ∂μ‖ ^ 2 ∂μ ≤
      t * (((Nr : ℝ) + (Nt : ℝ)) * α) * α ^ 2 * C_R * C_T * ‖A‖ ^ 2 * ‖B‖ ^ 2 := by
  intro μ f
  have hsq : ((Real.sqrt t : ℂ) * (Real.sqrt t : ℂ)) = (t : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt ht
  have hP := poincare_of_matrix_wirtinger (K := ‖A‖ * ‖B‖)
    (Mf := α * ((Nr : ℝ) * ((1 / 4) * ‖A‖ * ‖B‖)))
    hα ht hR hT hCR hCT hCR_nn hCT_nn
    (contDiff_const.mul (contDiff_trace_kroneckerLeftRes_channel_quad α lamR lamT ht A B))
    (fun z ↦ by
      set H := kroneckerDiagChannel α lamR lamT z; set Q := kroneckerLeftRes H t
      rw [show (t : ℂ) * (α : ℂ) * (A * Q * H * B * Hᴴ * Q).trace =
          (α : ℂ) * (A * ((Real.sqrt t : ℂ) • (Q * H)) *
            B * ((Real.sqrt t : ℂ) • (Hᴴ * Q))).trace by
        rw [show A * ((Real.sqrt t : ℂ) • (Q * H)) * B * ((Real.sqrt t : ℂ) • (Hᴴ * Q)) =
            (t : ℂ) • (A * Q * H * B * Hᴴ * Q) by
          simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, hsq, Matrix.mul_assoc],
          Matrix.trace_smul, smul_eq_mul]; ring,
        norm_mul, Complex.norm_real, Real.norm_of_nonneg hα]
      refine mul_le_mul_of_nonneg_left ?_ hα
      have hn : ‖A * ((Real.sqrt t : ℂ) • (Q * H)) * B * ((Real.sqrt t : ℂ) • (Hᴴ * Q))‖ ≤
          (1 / 4) * ‖A‖ * ‖B‖ := by
        have h1 := l2_opNorm_mul5_le (1 : Matrix (Fin Nr) (Fin Nr) ℂ) A
          ((Real.sqrt t : ℂ) • (Q * H)) B ((Real.sqrt t : ℂ) • (Hᴴ * Q))
        rw [Matrix.one_mul] at h1
        exact h1.trans <| (show _ ≤ 1 * ‖A‖ * (1 / 2) * ‖B‖ * (1 / 2) by
          gcongr
          · exact Matrix.l2_opNorm_one_le
          · exact norm_sqrt_smul_kroneckerLeftRes_mul_le H ht
          · exact norm_sqrt_smul_conjTranspose_mul_kroneckerLeftRes_le H ht).trans_eq (by ring)
      exact (Matrix.norm_trace_le_card_mul_l2_opNorm _).trans <| by
        simpa [Fintype.card_fin] using mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg Nr))
    (fun z ↦ let H := kroneckerDiagChannel α lamR lamT z
      let Q := kroneckerLeftRes H t; let Qt := kroneckerRightRes H t
      (t : ℂ) • (Qt * B * Hᴴ * Q * A * Q) - ((t : ℂ) ^ 2) • (Hᴴ * Q * A * Q * H * B * Hᴴ * Q))
    (fun z ↦ let H := kroneckerDiagChannel α lamR lamT z
      let Q := kroneckerLeftRes H t; let Qt := kroneckerRightRes H t
      (t : ℂ) • (Q * A * Q * H * B * Qt) - ((t : ℂ) ^ 2) • (Q * H * B * Hᴴ * Q * A * Q * H))
    (fun z ↦ norm_channel_quad_deriv_le (kroneckerDiagChannel α lamR lamT z) ht A B)
    (fun z ↦ by
      set H := kroneckerDiagChannel α lamR lamT z
      have h := norm_channel_quad_deriv_le H ht Aᴴ Bᴴ
      rw [Matrix.l2_opNorm_conjTranspose A, Matrix.l2_opNorm_conjTranspose B] at h
      rw [← Matrix.l2_opNorm_conjTranspose]
      simpa only [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, conjTranspose_kroneckerLeftRes H ht,
        conjTranspose_kroneckerRightRes H ht, star_pow, Complex.star_def, Complex.conj_ofReal,
        Matrix.mul_assoc] using h)
    (fun z i j ↦ by
      rw [show (fun w ↦ (t : ℂ) * (α : ℂ) *
            (A * kroneckerLeftRes (kroneckerDiagChannel α lamR lamT w) t *
            kroneckerDiagChannel α lamR lamT w * B * (kroneckerDiagChannel α lamR lamT w)ᴴ *
            kroneckerLeftRes (kroneckerDiagChannel α lamR lamT w) t).trace) =
          fun w ↦ ((t : ℂ) * (α : ℂ)) *
            (A * kroneckerLeftRes (kroneckerDiagChannel α lamR lamT w) t *
          kroneckerDiagChannel α lamR lamT w * B * (kroneckerDiagChannel α lamR lamT w)ᴴ *
          kroneckerLeftRes (kroneckerDiagChannel α lamR lamT w) t).trace from rfl,
        wirtingerDeriv_const_mul ((t : ℂ) * (α : ℂ))
          (differentiable_trace_kroneckerLeftRes_channel_quad α lamR lamT ht A B z),
        wirtingerDeriv_trace_kroneckerLeftRes_channel_quad α lamR lamT ht A B z i j]
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring)
    (fun z i j ↦ by
      rw [show (fun w ↦ (t : ℂ) * (α : ℂ) *
            (A * kroneckerLeftRes (kroneckerDiagChannel α lamR lamT w) t *
            kroneckerDiagChannel α lamR lamT w * B * (kroneckerDiagChannel α lamR lamT w)ᴴ *
            kroneckerLeftRes (kroneckerDiagChannel α lamR lamT w) t).trace) =
          fun w ↦ ((t : ℂ) * (α : ℂ)) *
            (A * kroneckerLeftRes (kroneckerDiagChannel α lamR lamT w) t *
          kroneckerDiagChannel α lamR lamT w * B * (kroneckerDiagChannel α lamR lamT w)ᴴ *
          kroneckerLeftRes (kroneckerDiagChannel α lamR lamT w) t).trace from rfl,
        conjWirtingerDeriv_const_mul ((t : ℂ) * (α : ℂ))
          (differentiable_trace_kroneckerLeftRes_channel_quad α lamR lamT ht A B z),
        conjWirtingerDeriv_trace_kroneckerLeftRes_channel_quad α lamR lamT ht A B z i j]
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring)
  exact hP.trans_eq (by ring)

end PoincareNash

/-! ### Section 3: Exact complex Gaussian IBP resolvent identities -/

section GaussianIBP

private lemma memLp_kroneckerLeftRes_mul_channel_apply {Nr Nt : ℕ} {α t : ℝ}
    {lamR : Fin Nr → ℝ} {lamT : Fin Nt → ℝ} (ht : 0 ≤ t) (a : Fin Nr) (j : Fin Nt) :
    MemLp (fun z ↦ (kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t *
      kroneckerDiagChannel α lamR lamT z) a j) 2
      (properComplexGaussianMeasure (0 : Fin Nr × Fin Nt → ℂ) 1) := by
  let μ := properComplexGaussianMeasure (0 : Fin Nr × Fin Nt → ℂ) 1
  have hsum : MemLp (fun z : Fin Nr × Fin Nt → ℂ ↦
      ∑ i : Fin Nr, ‖kroneckerDiagChannel α lamR lamT z i j‖) 2 μ :=
    memLp_sum' Finset.univ fun i _ ↦ by
      rw [show (fun z : Fin Nr × Fin Nt → ℂ ↦ ‖kroneckerDiagChannel α lamR lamT z i j‖) =
          fun z ↦ |Real.sqrt (α * lamR i * lamT j)| * ‖z (i, j)‖ from
        funext fun z ↦ by simp [kroneckerDiagChannel_apply]]
      exact (memLp_apply_properComplexGaussianMeasure 0 1 (i, j) 2 (by simp)).norm.const_mul _
  refine hsum.mono'
    (contDiff_kroneckerLeftRes_mul_apply α lamR lamT ht a j).continuous.aestronglyMeasurable
    (Eventually.of_forall fun z ↦ ?_)
  set H := kroneckerDiagChannel α lamR lamT z
  calc ‖(kroneckerLeftRes H t * H) a j‖
      = ‖∑ i : Fin Nr, kroneckerLeftRes H t a i * H i j‖ := by simp [Matrix.mul_apply]
    _ ≤ ∑ i : Fin Nr, ‖kroneckerLeftRes H t a i * H i j‖ := norm_sum_le _ _
    _ ≤ ∑ i : Fin Nr, ‖H i j‖ := Finset.sum_le_sum fun i _ ↦ by
        rw [norm_mul]
        simpa only [one_mul] using mul_le_mul_of_nonneg_right
          ((Matrix.norm_apply_le_l2_opNorm _ a i).trans (norm_kroneckerLeftRes_le_one H ht))
          (norm_nonneg _)

private lemma integrable_kroneckerLeftRes_mul_channel_mul_star_channel {Nr Nt : ℕ} {α t : ℝ}
    {lamR : Fin Nr → ℝ} {lamT : Fin Nt → ℝ} (ht : 0 ≤ t) (a b : Fin Nr) (j : Fin Nt) :
    Integrable (fun z ↦ (kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t *
        kroneckerDiagChannel α lamR lamT z) a j *
      star (kroneckerDiagChannel α lamR lamT z b j))
      (properComplexGaussianMeasure (0 : Fin Nr × Fin Nt → ℂ) 1) := by
  have h2 : MemLp (fun z : Fin Nr × Fin Nt → ℂ ↦
      star (kroneckerDiagChannel α lamR lamT z b j)) 2
      (properComplexGaussianMeasure (0 : Fin Nr × Fin Nt → ℂ) 1) := by
    rw [show (fun z : Fin Nr × Fin Nt → ℂ ↦ star (kroneckerDiagChannel α lamR lamT z b j)) =
        fun z ↦ ((Real.sqrt (α * lamR b * lamT j) : ℝ) : ℂ) * star (z (b, j)) from
      funext fun z ↦ by
        simp only [kroneckerDiagChannel_apply, star_mul', Complex.star_def, Complex.conj_ofReal,
          mul_comm]]
    exact ((Complex.conjCLE.toContinuousLinearMap).comp_memLp'
      (memLp_apply_properComplexGaussianMeasure 0 1 (b, j) 2 (by simp))).const_mul _
  exact (memLp_kroneckerLeftRes_mul_channel_apply ht a j).integrable_mul h2

private lemma trace_mul_leftRes_channel_expand {Nr Nt : ℕ}
    (M Q : Matrix (Fin Nr) (Fin Nr) ℂ) (H : Matrix (Fin Nr) (Fin Nt) ℂ) :
    (M * Q * H * Hᴴ).trace =
      ∑ b : Fin Nr, ∑ a : Fin Nr, ∑ j : Fin Nt, M b a * ((Q * H) a j * star (H b j)) := by
  rw [Matrix.trace]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Matrix.diag_apply, show (M * Q * H * Hᴴ) b b = (M * ((Q * H) * Hᴴ)) b b by
    simp only [Matrix.mul_assoc], Matrix.mul_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Matrix.mul_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [Matrix.conjTranspose_apply]

/-- Integrability of `z ↦ tr(M * Q * H * Hᴴ)` under `CN(0, I)`. -/
theorem integrable_trace_mul_leftRes_channel_quad {Nr Nt : ℕ} {α t : ℝ}
    {lamR : Fin Nr → ℝ} {lamT : Fin Nt → ℝ} (ht : 0 ≤ t) (M : Matrix (Fin Nr) (Fin Nr) ℂ) :
    Integrable (fun z ↦ (M * kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t *
      kroneckerDiagChannel α lamR lamT z * (kroneckerDiagChannel α lamR lamT z)ᴴ).trace)
      (properComplexGaussianMeasure (0 : Fin Nr × Fin Nt → ℂ) 1) := by
  simp_rw [trace_mul_leftRes_channel_expand]
  exact integrable_sum' _ fun b _ ↦ integrable_sum' _ fun a _ ↦ integrable_sum' _ fun j _ ↦
    (integrable_kroneckerLeftRes_mul_channel_mul_star_channel ht a b j).const_mul _

/-- **Entrywise complex Gaussian IBP resolvent identity**:
`𝔼[(Q H)_{a j} * star (H_{b j})] = α λ^R_b λ^T_j 𝔼[Q_{a b} Q̃_{j j}]`. -/
theorem integral_kroneckerLeftRes_mul_channel_mul_star_channel
    {Nr Nt : ℕ} {α t : ℝ} {lamR : Fin Nr → ℝ} {lamT : Fin Nt → ℝ}
    (hα : 0 ≤ α) (ht : 0 ≤ t) (hR : ∀ i, 0 ≤ lamR i) (hT : ∀ j, 0 ≤ lamT j)
    (a b : Fin Nr) (j : Fin Nt) :
    ∫ z, (kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t *
        kroneckerDiagChannel α lamR lamT z) a j *
      star (kroneckerDiagChannel α lamR lamT z b j)
      ∂properComplexGaussianMeasure (0 : Fin Nr × Fin Nt → ℂ) 1 =
    ((α * lamR b * lamT j : ℝ) : ℂ) *
      ∫ z, kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t a b *
        kroneckerRightRes (kroneckerDiagChannel α lamR lamT z) t j j
      ∂properComplexGaussianMeasure (0 : Fin Nr × Fin Nt → ℂ) 1 := by
  let μ := properComplexGaussianMeasure (0 : Fin Nr × Fin Nt → ℂ) 1
  let f : (Fin Nr × Fin Nt → ℂ) → ℂ := fun z ↦
    (kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t *
      kroneckerDiagChannel α lamR lamT z) a j
  set c : ℝ := Real.sqrt (α * lamR b * lamT j)
  have hf_cd : ContDiff ℝ 1 f := contDiff_kroneckerLeftRes_mul_apply α lamR lamT ht a j
  have hzf : Integrable (fun z ↦ z (b, j) * f z) μ :=
    (memLp_apply_properComplexGaussianMeasure 0 1 (b, j) 2 (by simp)).integrable_mul
      (memLp_kroneckerLeftRes_mul_channel_apply ht a j)
  have hw_int : Integrable (fun z ↦ wirtingerDeriv f z (Pi.single (b, j) 1)) μ :=
    (MemLp.of_bound
      (continuous_wirtingerDeriv_of_contDiff hf_cd (Pi.single (b, j) 1)).1.aestronglyMeasurable
      c (Eventually.of_forall fun z ↦ by
        rw [wirtingerDeriv_kroneckerLeftRes_mul_apply α lamR lamT ht z a b j j,
          norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        calc c * ‖kroneckerLeftRes _ t a b‖ * ‖kroneckerRightRes _ t j j‖ ≤ c * 1 * 1 := by
              gcongr
              · exact (Matrix.norm_apply_le_l2_opNorm _ a b).trans
                  (norm_kroneckerLeftRes_le_one _ ht)
              · exact (Matrix.norm_apply_le_l2_opNorm _ j j).trans
                  (norm_kroneckerRightRes_le_one _ ht)
          _ = c := by ring)).integrable one_le_two
  have hc_int : Integrable (fun z ↦ conjWirtingerDeriv f z (Pi.single (b, j) 1)) μ :=
    (MemLp.of_bound
      (continuous_wirtingerDeriv_of_contDiff hf_cd (Pi.single (b, j) 1)).2.aestronglyMeasurable
      (c * (1 / 4)) (Eventually.of_forall fun z ↦ by
        rw [conjWirtingerDeriv_kroneckerLeftRes_mul_apply α lamR lamT ht z a b j j]
        set H := kroneckerDiagChannel α lamR lamT z; set Q := kroneckerLeftRes H t
        have hsq : ((Real.sqrt t : ℂ) * (Real.sqrt t : ℂ)) = (t : ℂ) := by
          exact_mod_cast Real.mul_self_sqrt ht
        have hrew : -(t : ℂ) * (c : ℂ) * (Q * H) a j * (Q * H) b j =
            -(c : ℂ) * (((Real.sqrt t : ℂ) • (Q * H)) a j * ((Real.sqrt t : ℂ) • (Q * H)) b j) := by
          simp only [Matrix.smul_apply, smul_eq_mul]; rw [← hsq]; ring
        rw [hrew, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
          norm_mul]
        calc c * (‖((Real.sqrt t : ℂ) • (Q * H)) a j‖ * ‖((Real.sqrt t : ℂ) • (Q * H)) b j‖)
            ≤ c * ((1 / 2) * (1 / 2)) := by
              gcongr
              · exact (Matrix.norm_apply_le_l2_opNorm _ a j).trans
                  (norm_sqrt_smul_kroneckerLeftRes_mul_le H ht)
              · exact (Matrix.norm_apply_le_l2_opNorm _ b j).trans
                  (norm_sqrt_smul_kroneckerLeftRes_mul_le H ht)
          _ = c * (1 / 4) := by ring)).integrable one_le_two
  have hd1 : Integrable (fun z ↦ fderiv ℝ f z (Pi.single (b, j) 1)) μ := by
    rw [show (fun z ↦ fderiv ℝ f z (Pi.single (b, j) 1)) =
        fun z ↦ wirtingerDeriv f z (Pi.single (b, j) 1) +
          conjWirtingerDeriv f z (Pi.single (b, j) 1) from
      funext fun z ↦ (wirtingerDeriv_add_conjWirtingerDeriv f z (Pi.single (b, j) 1)).symm]
    exact hw_int.add hc_int
  have hdI : Integrable (fun z ↦ fderiv ℝ f z (Complex.I • Pi.single (b, j) 1)) μ := by
    rw [show (fun z ↦ fderiv ℝ f z (Complex.I • Pi.single (b, j) 1)) =
        fun z ↦ Complex.I • wirtingerDeriv f z (Pi.single (b, j) 1) -
          Complex.I • conjWirtingerDeriv f z (Pi.single (b, j) 1) from funext fun z ↦ by
      rw [← wirtingerDeriv_add_conjWirtingerDeriv f z (Complex.I • Pi.single (b, j) 1),
        (wirtingerDeriv f z).map_smul, (conjWirtingerDeriv f z).map_smulₛₗ,
        Complex.conj_I, neg_smul, sub_eq_add_neg]]
    exact (hw_int.const_mul Complex.I).sub (hc_int.const_mul Complex.I)
  have hibp := integral_star_mul_eq_mul_integral_wirtingerDeriv_properComplex (v := (1 : NNReal))
    (hf_cd.differentiable one_ne_zero) (b, j) (by rwa [properComplexGaussian_one_smul])
    (by rwa [properComplexGaussian_one_smul]) (by rwa [properComplexGaussian_one_smul])
  rw [properComplexGaussian_one_smul, NNReal.coe_one, Complex.ofReal_one, one_mul] at hibp
  change ∫ z, f z * star (kroneckerDiagChannel α lamR lamT z b j) ∂μ = _
  rw [show (fun z ↦ f z * star (kroneckerDiagChannel α lamR lamT z b j)) =
      fun z ↦ (c : ℂ) * (star (z (b, j)) * f z) from funext fun z ↦ by
        simp only [kroneckerDiagChannel_apply, star_mul', Complex.star_def, Complex.conj_ofReal, c]
        ring,
    integral_const_mul, hibp,
    show (fun z ↦ wirtingerDeriv f z (Pi.single (b, j) 1)) =
      fun z ↦ (c : ℂ) * (kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t a b *
        kroneckerRightRes (kroneckerDiagChannel α lamR lamT z) t j j) from funext fun z ↦ by
      rw [wirtingerDeriv_kroneckerLeftRes_mul_apply α lamR lamT ht z a b j j, mul_assoc],
    integral_const_mul, ← mul_assoc]
  congr 1; exact_mod_cast Real.mul_self_sqrt (mul_nonneg (mul_nonneg hα (hR b)) (hT j))

/-- **General matrix-trace Gaussian IBP identity**:
`𝔼[tr(M * Q * H * Hᴴ)] = 𝔼[β̃ * tr(M * Q * D_R)]` where `β̃ = α tr(D_T Q̃)`. -/
theorem integral_trace_mul_kroneckerLeftRes_mul_channel_conjTranspose
    {Nr Nt : ℕ} {α t : ℝ} {lamR : Fin Nr → ℝ} {lamT : Fin Nt → ℝ}
    (hα : 0 ≤ α) (ht : 0 ≤ t) (hR : ∀ i, 0 ≤ lamR i) (hT : ∀ j, 0 ≤ lamT j)
    (M : Matrix (Fin Nr) (Fin Nr) ℂ) :
    let μ := properComplexGaussianMeasure (0 : Fin Nr × Fin Nt → ℂ) 1
    let D_R := Matrix.diagonal (fun i ↦ (lamR i : ℂ))
    let D_T := Matrix.diagonal (fun j ↦ (lamT j : ℂ))
    ∫ z, (M * kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t *
        kroneckerDiagChannel α lamR lamT z * (kroneckerDiagChannel α lamR lamT z)ᴴ).trace ∂μ =
    ∫ z, ((α : ℂ) * (D_T * kroneckerRightRes (kroneckerDiagChannel α lamR lamT z) t).trace) *
        (M * kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t * D_R).trace ∂μ := by
  intro μ D_R D_T
  have htr_rhs : ∀ z,
      ((α : ℂ) * (D_T * kroneckerRightRes (kroneckerDiagChannel α lamR lamT z) t).trace) *
        (M * kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t * D_R).trace =
      ∑ b : Fin Nr, ∑ a : Fin Nr, ∑ j : Fin Nt,
        M b a * (((α * lamR b * lamT j : ℝ) : ℂ) *
          (kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t a b *
            kroneckerRightRes (kroneckerDiagChannel α lamR lamT z) t j j)) := fun z ↦ by
    set H := kroneckerDiagChannel α lamR lamT z
    set Q := kroneckerLeftRes H t; set Qt := kroneckerRightRes H t
    have hDT : (D_T * Qt).trace = ∑ j : Fin Nt, (lamT j : ℂ) * Qt j j := by
      simp [D_T, Matrix.trace, Matrix.diag, Matrix.diagonal_mul]
    have hDR : (M * Q * D_R).trace = ∑ b : Fin Nr, ∑ a : Fin Nr,
        M b a * (lamR b : ℂ) * Q a b := by
      rw [Matrix.trace]; refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Matrix.diag_apply, Matrix.mul_diagonal, Matrix.mul_apply, Finset.sum_mul]
      exact Finset.sum_congr rfl fun a _ ↦ by ring
    rw [hDT, hDR, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by push_cast; ring
  have hQQt_int : ∀ (a b : Fin Nr) (j : Fin Nt),
      Integrable (fun z ↦ kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t a b *
        kroneckerRightRes (kroneckerDiagChannel α lamR lamT z) t j j) μ := fun a b j ↦
    (MemLp.of_bound
      ((contDiff_kroneckerLeftRes_apply α lamR lamT ht a b).continuous.mul
        (contDiff_kroneckerRightRes_apply α lamR lamT ht j j).continuous).aestronglyMeasurable
      1 (Eventually.of_forall fun z ↦ by
        simp only [Pi.mul_apply, norm_mul]
        calc ‖kroneckerLeftRes _ t a b‖ * ‖kroneckerRightRes _ t j j‖ ≤ 1 * 1 := by
              gcongr
              · exact (Matrix.norm_apply_le_l2_opNorm _ a b).trans
                  (norm_kroneckerLeftRes_le_one _ ht)
              · exact (Matrix.norm_apply_le_l2_opNorm _ j j).trans
                  (norm_kroneckerRightRes_le_one _ ht)
          _ = 1 := one_mul 1)).integrable one_le_two
  simp_rw [trace_mul_leftRes_channel_expand, htr_rhs]
  rw [integral_sum' _ fun b _ ↦ integrable_sum' _ fun a _ ↦ integrable_sum' _ fun j _ ↦
        (integrable_kroneckerLeftRes_mul_channel_mul_star_channel ht a b j).const_mul _,
      integral_sum' _ fun b _ ↦ integrable_sum' _ fun a _ ↦ integrable_sum' _ fun j _ ↦
        ((hQQt_int a b j).const_mul _).const_mul _]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [integral_sum' _ fun a _ ↦ integrable_sum' _ fun j _ ↦
        (integrable_kroneckerLeftRes_mul_channel_mul_star_channel ht a b j).const_mul _,
      integral_sum' _ fun a _ ↦ integrable_sum' _ fun j _ ↦
        ((hQQt_int a b j).const_mul _).const_mul _]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [integral_sum' _ fun j _ ↦
        (integrable_kroneckerLeftRes_mul_channel_mul_star_channel ht a b j).const_mul _,
      integral_sum' _ fun j _ ↦ ((hQQt_int a b j).const_mul _).const_mul _]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_const_mul, integral_const_mul, integral_const_mul,
    integral_kroneckerLeftRes_mul_channel_mul_star_channel hα ht hR hT a b j]

/-- **Exact Gaussian IBP identity for the EMI integrand trace**:
`𝔼[tr(H Hᴴ Q)] = (1 / α) 𝔼[β β̃]` for `α > 0` and `t ≥ 0`. -/
theorem integral_trace_channel_mul_conjTranspose_mul_kroneckerLeftRes
    {Nr Nt : ℕ} {α t : ℝ} {lamR : Fin Nr → ℝ} {lamT : Fin Nt → ℝ}
    (hα : 0 < α) (ht : 0 ≤ t) (hR : ∀ i, 0 ≤ lamR i) (hT : ∀ j, 0 ≤ lamT j) :
    let μ := properComplexGaussianMeasure (0 : Fin Nr × Fin Nt → ℂ) 1
    let D_R := Matrix.diagonal (fun i ↦ (lamR i : ℂ))
    let D_T := Matrix.diagonal (fun j ↦ (lamT j : ℂ))
    ∫ z, (kroneckerDiagChannel α lamR lamT z * (kroneckerDiagChannel α lamR lamT z)ᴴ *
        kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t).trace ∂μ =
    ((1 / α : ℝ) : ℂ) *
      ∫ z, ((α : ℂ) * (D_R * kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t).trace) *
        ((α : ℂ) * (D_T * kroneckerRightRes (kroneckerDiagChannel α lamR lamT z) t).trace) ∂μ := by
  intro μ D_R D_T
  have h := integral_trace_mul_kroneckerLeftRes_mul_channel_conjTranspose hα.le ht hR hT
    (1 : Matrix (Fin Nr) (Fin Nr) ℂ)
  rw [← integral_const_mul, show (fun z ↦ (kroneckerDiagChannel α lamR lamT z *
      (kroneckerDiagChannel α lamR lamT z)ᴴ *
      kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t).trace) =
      fun z ↦ (1 * kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t *
        kroneckerDiagChannel α lamR lamT z * (kroneckerDiagChannel α lamR lamT z)ᴴ).trace from
    funext fun z ↦ by
      rw [Matrix.one_mul, Matrix.mul_assoc _ (kroneckerDiagChannel _ _ _ z),
        Matrix.trace_mul_comm (kroneckerLeftRes _ t)], h]
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  dsimp only
  rw [Matrix.one_mul, Matrix.trace_mul_comm (kroneckerLeftRes _ t) D_R]
  have hα_ne : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
  push_cast; field_simp [hα_ne]; dsimp only [D_T]; ring

/-- **Exact complex Gaussian IBP resolvent equation for `𝔼[tr(A Q)]`**:
`𝔼[tr(A Q)] = tr(A R₁) - t 𝔼[(β̃ - betaTBar) tr(A Q D_R R₁)]`,
where `R₁ = kroneckerResolventR D_R (t * betaTBar.re)`. -/
theorem integral_trace_mul_kroneckerLeftRes_eq_sub_cov
    {Nr Nt : ℕ} {α t : ℝ} {lamR : Fin Nr → ℝ} {lamT : Fin Nt → ℝ}
    (hα : 0 ≤ α) (ht : 0 ≤ t) (hR : ∀ i, 0 ≤ lamR i) (hT : ∀ j, 0 ≤ lamT j)
    (A : Matrix (Fin Nr) (Fin Nr) ℂ) :
    let μ := properComplexGaussianMeasure (0 : Fin Nr × Fin Nt → ℂ) 1
    let D_R := Matrix.diagonal (fun i ↦ (lamR i : ℂ))
    let D_T := Matrix.diagonal (fun j ↦ (lamT j : ℂ))
    let betaT := fun z ↦
      (α : ℂ) * (D_T * kroneckerRightRes (kroneckerDiagChannel α lamR lamT z) t).trace
    let betaTBar := ∫ y, betaT y ∂μ
    let R₁ := kroneckerResolventR D_R (t * betaTBar.re)
    ∫ z, (A * kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t).trace ∂μ =
      (A * R₁).trace -
      (t : ℂ) * ∫ z, (betaT z - betaTBar) *
        (A * kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t * D_R * R₁).trace ∂μ := by
  intro μ D_R D_T betaT betaTBar R₁
  obtain ⟨hbetaT_real, hbetaT_nn, _⟩ := integral_betaT_props (lamR := lamR) hα ht hT
    (fun j ↦ Finset.single_le_sum (fun k _ ↦ hT k) (Finset.mem_univ j))
  have hR₁_inv' : (1 + ((t : ℂ) * betaTBar) • D_R) * R₁ = 1 := by
    have hinv : (1 + ((t * betaTBar.re : ℝ) : ℂ) • D_R) * R₁ = 1 := by
      dsimp only [R₁]; rw [kroneckerResolventR_def]
      exact Matrix.mul_nonsing_inv _
        (isUnit_det_one_add_smul_of_posSemidef (posSemidef_diagonal_ofReal hR)
          (mul_nonneg ht hbetaT_nn))
    rwa [show ((t * betaTBar.re : ℝ) : ℂ) = (t : ℂ) * betaTBar by
      push_cast; rw [← hbetaT_real]] at hinv
  have hpt : ∀ z, (A * R₁).trace -
      (A * kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t).trace =
      (t : ℂ) * ((R₁ * A) * kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t *
        kroneckerDiagChannel α lamR lamT z * (kroneckerDiagChannel α lamR lamT z)ᴴ).trace -
      (t : ℂ) * betaTBar *
        (A * kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t * D_R * R₁).trace := fun z ↦ by
    set H := kroneckerDiagChannel α lamR lamT z; set Q := kroneckerLeftRes H t
    have h1 : A * R₁ = A * Q * R₁ + (t : ℂ) • (A * Q * H * Hᴴ * R₁) := by
      calc A * R₁ = A * (Q * (1 + (t : ℂ) • (H * Hᴴ))) * R₁ := by
            rw [kroneckerLeftRes_mul_one_add_smul H ht, Matrix.mul_one]
        _ = _ := by
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.mul_smul,
              Matrix.smul_mul, Matrix.mul_assoc]
    have h2 : A * Q = A * Q * R₁ + ((t : ℂ) * betaTBar) • (A * Q * D_R * R₁) := by
      calc A * Q = A * Q * ((1 + ((t : ℂ) * betaTBar) • D_R) * R₁) := by
            rw [hR₁_inv', Matrix.mul_one]
        _ = _ := by
            simp only [Matrix.add_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_smul,
              Matrix.smul_mul, Matrix.mul_assoc]
    have htr := congrArg Matrix.trace (show A * R₁ - A * Q =
      (t : ℂ) • (A * Q * H * Hᴴ * R₁) - ((t : ℂ) * betaTBar) • (A * Q * D_R * R₁) by
        conv_lhs => arg 1; rw [h1]
        conv_lhs => arg 2; rw [h2]
        abel)
    simp only [Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul] at htr
    rw [htr]; congr 2; rw [Matrix.trace_mul_comm (A * Q * H * Hᴴ) R₁]; simp only [Matrix.mul_assoc]
  have hAQDR_eq : (fun z ↦ (A * kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t *
      D_R * R₁).trace) =
      fun z ↦ ((D_R * R₁ * A) * kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t).trace :=
    funext fun z ↦ by
      rw [Matrix.mul_assoc A, Matrix.mul_assoc A, Matrix.trace_mul_comm A,
        Matrix.mul_assoc (kroneckerLeftRes _ t), Matrix.mul_assoc (kroneckerLeftRes _ t),
        Matrix.trace_mul_comm (kroneckerLeftRes _ t)]
  have hint_AQ : Integrable
      (fun z ↦ (A * kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t).trace) μ :=
    (MemLp.of_bound
      (contDiff_trace_mul_kroneckerLeftRes α lamR lamT ht A).continuous.aestronglyMeasurable
      ((Nr : ℝ) * ‖A‖) (Eventually.of_forall fun z ↦
        norm_trace_mul_kroneckerLeftRes_le _ ht A)).integrable one_le_two
  have hAQDR_mem : MemLp (fun z ↦
      (A * kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t * D_R * R₁).trace) 2 μ := by
    rw [hAQDR_eq]
    exact MemLp.of_bound
      (contDiff_trace_mul_kroneckerLeftRes α lamR lamT ht
        (D_R * R₁ * A)).continuous.aestronglyMeasurable
      ((Nr : ℝ) * ‖D_R * R₁ * A‖) (Eventually.of_forall fun z ↦
        norm_trace_mul_kroneckerLeftRes_le _ ht (D_R * R₁ * A))
  have hint_AQDR := hAQDR_mem.integrable one_le_two
  have hint_HH := integrable_trace_mul_leftRes_channel_quad (α := α) (lamR := lamR) (lamT := lamT)
    ht (R₁ * A)
  have hint_prod : Integrable (fun z ↦ betaT z *
      (A * kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t * D_R * R₁).trace) μ :=
    (memLp_const_mul_trace_rightRes hα ht lamR lamT D_T).integrable_mul hAQDR_mem
  have hint_eq := integral_congr_ae (μ := μ) (Eventually.of_forall hpt)
  rw [integral_sub (integrable_const _) hint_AQ, integral_const,
    integral_sub (hint_HH.const_mul _) (hint_AQDR.const_mul _),
    integral_const_mul, integral_const_mul,
    integral_trace_mul_kroneckerLeftRes_mul_channel_conjTranspose hα ht hR hT (R₁ * A)] at hint_eq
  rw [Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul] at hint_eq
  have hcyc : ∀ z, ((R₁ * A) * kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t *
      Matrix.diagonal (fun i ↦ (lamR i : ℂ))).trace =
      (A * kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t * D_R * R₁).trace := fun z ↦ by
    dsimp only [D_R]; rw [Matrix.mul_assoc R₁, Matrix.mul_assoc R₁, Matrix.trace_mul_comm R₁]
  simp_rw [hcyc] at hint_eq
  have hcov : ∫ z, (betaT z - betaTBar) *
        (A * kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t * D_R * R₁).trace ∂μ =
      ∫ z, betaT z *
          (A * kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t * D_R * R₁).trace ∂μ -
        betaTBar * ∫ z,
          (A * kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t * D_R * R₁).trace ∂μ := by
    rw [show (fun z ↦ (betaT z - betaTBar) *
          (A * kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t * D_R * R₁).trace) =
        fun z ↦ betaT z *
            (A * kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t * D_R * R₁).trace -
          betaTBar *
            (A * kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t * D_R * R₁).trace from
      funext fun z ↦ sub_mul _ _ _, integral_sub hint_prod (hint_AQDR.const_mul _),
        integral_const_mul]
  rw [hcov]; linear_combination -hint_eq

/-- **Symmetric complex Gaussian IBP resolvent equation for `𝔼[tr(B Q̃)]`**:
`𝔼[tr(B Q̃)] = tr(B R₂) - t 𝔼[(β - betaBar) tr(B Q̃ D_T R₂)]`,
where `R₂ = kroneckerResolventR D_T (t * betaBar.re)`. -/
theorem integral_trace_mul_kroneckerRightRes_eq_sub_cov
    {Nr Nt : ℕ} {α t : ℝ} {lamR : Fin Nr → ℝ} {lamT : Fin Nt → ℝ}
    (hα : 0 ≤ α) (ht : 0 ≤ t) (hR : ∀ i, 0 ≤ lamR i) (hT : ∀ j, 0 ≤ lamT j)
    (B : Matrix (Fin Nt) (Fin Nt) ℂ) :
    let μ := properComplexGaussianMeasure (0 : Fin Nr × Fin Nt → ℂ) 1
    let D_R := Matrix.diagonal (fun i ↦ (lamR i : ℂ))
    let D_T := Matrix.diagonal (fun j ↦ (lamT j : ℂ))
    let beta := fun z ↦
      (α : ℂ) * (D_R * kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t).trace
    let betaBar := ∫ y, beta y ∂μ
    let R₂ := kroneckerResolventR D_T (t * betaBar.re)
    ∫ z, (B * kroneckerRightRes (kroneckerDiagChannel α lamR lamT z) t).trace ∂μ =
      (B * R₂).trace -
      (t : ℂ) * ∫ z, (beta z - betaBar) *
        (B * kroneckerRightRes (kroneckerDiagChannel α lamR lamT z) t * D_T * R₂).trace ∂μ := by
  intro μ D_R D_T beta betaBar R₂
  let μ' := properComplexGaussianMeasure (0 : Fin Nt × Fin Nr → ℂ) 1
  let beta' : (Fin Nt × Fin Nr → ℂ) → ℂ := fun w ↦
    (α : ℂ) * (D_R * kroneckerRightRes (kroneckerDiagChannel α lamT lamR w) t).trace
  have hbetaBar : betaBar = ∫ w, beta' w ∂μ' := by
    rw [← integral_swapConj beta']
    exact integral_congr_ae (Eventually.of_forall fun z ↦ by simp only [beta, beta',
      kroneckerRightRes_swapConj])
  have hL : ∫ z, (B * kroneckerRightRes (kroneckerDiagChannel α lamR lamT z) t).trace ∂μ =
      ∫ w, (B * kroneckerLeftRes (kroneckerDiagChannel α lamT lamR w) t).trace ∂μ' := by
    rw [← integral_swapConj (fun w ↦
      (B * kroneckerLeftRes (kroneckerDiagChannel α lamT lamR w) t).trace)]
    exact integral_congr_ae (Eventually.of_forall fun z ↦ by
      dsimp only; rw [kroneckerLeftRes_swapConj])
  have hR_int : ∫ z, (beta z - betaBar) *
        (B * kroneckerRightRes (kroneckerDiagChannel α lamR lamT z) t * D_T * R₂).trace ∂μ =
      ∫ w, (beta' w - ∫ y, beta' y ∂μ') *
        (B * kroneckerLeftRes (kroneckerDiagChannel α lamT lamR w) t * D_T *
          kroneckerResolventR D_T (t * (∫ y, beta' y ∂μ').re)).trace ∂μ' := by
    rw [← integral_swapConj (fun w ↦ (beta' w - ∫ y, beta' y ∂μ') *
      (B * kroneckerLeftRes (kroneckerDiagChannel α lamT lamR w) t * D_T *
        kroneckerResolventR D_T (t * (∫ y, beta' y ∂μ').re)).trace)]
    exact integral_congr_ae (Eventually.of_forall fun z ↦ by
      simp only [beta, beta', R₂, hbetaBar, kroneckerLeftRes_swapConj, kroneckerRightRes_swapConj])
  rw [hL, hR_int, show R₂ = kroneckerResolventR D_T (t * (∫ y, beta' y ∂μ').re) by rw [← hbetaBar]]
  exact integral_trace_mul_kroneckerLeftRes_eq_sub_cov hα ht hT hR B

end GaussianIBP

/-- Complex covariance Cauchy–Schwarz bound from variance upper bounds. -/
theorem norm_integral_mul_centered_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f g : Ω → ℂ} {Vf Vg : ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (hVf : 0 ≤ Vf)
    (hvf : ∫ z, ‖f z - ∫ y, f y ∂μ‖ ^ 2 ∂μ ≤ Vf)
    (hvg : ∫ z, ‖g z - ∫ y, g y ∂μ‖ ^ 2 ∂μ ≤ Vg) :
    ‖∫ z, (f z - ∫ y, f y ∂μ) * g z ∂μ‖ ≤ Real.sqrt Vf * Real.sqrt Vg := by
  let f₀ : Ω → ℂ := fun z ↦ f z - ∫ y, f y ∂μ
  let g₀ : Ω → ℂ := fun z ↦ g z - ∫ y, g y ∂μ
  have hf₀ : MemLp f₀ 2 μ := hf.sub (memLp_const _)
  have hg₀ : MemLp g₀ 2 μ := hg.sub (memLp_const _)
  have hf₀_mean : ∫ z, f₀ z ∂μ = 0 := by
    rw [integral_sub (hf.integrable one_le_two) (integrable_const _), integral_const]; simp
  have hcenter : ∫ z, f₀ z * g z ∂μ = ∫ z, f₀ z * g₀ z ∂μ := by
    have hfg_int : Integrable (fun z ↦ f₀ z * g₀ z) μ := hf₀.integrable_mul hg₀
    rw [show (fun z ↦ f₀ z * g z) = fun z ↦ f₀ z * g₀ z + f₀ z * (∫ y, g y ∂μ) from
      funext fun z ↦ by simp only [g₀]; ring,
      integral_add hfg_int ((hf₀.integrable one_le_two).mul_const _),
      integral_mul_const, hf₀_mean, zero_mul, add_zero]
  rw [hcenter]
  have h1 : ‖∫ z, f₀ z * g₀ z ∂μ‖ ≤ ∫ z, ‖f₀ z‖ * ‖g₀ z‖ ∂μ := by
    simpa only [norm_mul] using norm_integral_le_integral_norm (fun z ↦ f₀ z * g₀ z)
  have hcs : (∫ z, ‖f₀ z‖ * ‖g₀ z‖ ∂μ) ^ 2 ≤ (∫ z, ‖f₀ z‖ ^ 2 ∂μ) * (∫ z, ‖g₀ z‖ ^ 2 ∂μ) := by
    set A := ∫ z, ‖f₀ z‖ ^ 2 ∂μ; set B := ∫ z, ‖g₀ z‖ ^ 2 ∂μ; set C := ∫ z, ‖f₀ z‖ * ‖g₀ z‖ ∂μ
    have hA_int : Integrable (fun z ↦ ‖f₀ z‖ ^ 2) μ := hf₀.norm.integrable_sq
    have hB_int : Integrable (fun z ↦ ‖g₀ z‖ ^ 2) μ := hg₀.norm.integrable_sq
    have hC_int : Integrable (fun z ↦ ‖f₀ z‖ * ‖g₀ z‖) μ := hf₀.norm.integrable_mul hg₀.norm
    have hquad : ∀ s : ℝ, 0 ≤ s ^ 2 * A - 2 * s * C + B := fun s ↦ by
      have hnn : 0 ≤ ∫ z, (s * ‖f₀ z‖ - ‖g₀ z‖) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
      have h1_int : Integrable (fun z ↦ s ^ 2 * ‖f₀ z‖ ^ 2) μ := hA_int.const_mul _
      have h2_int : Integrable (fun z ↦ 2 * s * (‖f₀ z‖ * ‖g₀ z‖)) μ := hC_int.const_mul _
      have h12_int : Integrable (fun z ↦ s ^ 2 * ‖f₀ z‖ ^ 2 - 2 * s * (‖f₀ z‖ * ‖g₀ z‖)) μ :=
        h1_int.sub h2_int
      rw [show (fun z ↦ (s * ‖f₀ z‖ - ‖g₀ z‖) ^ 2) =
          fun z ↦ s ^ 2 * ‖f₀ z‖ ^ 2 - 2 * s * (‖f₀ z‖ * ‖g₀ z‖) + ‖g₀ z‖ ^ 2 from
        funext fun _ ↦ by ring,
        integral_add h12_int hB_int, integral_sub h1_int h2_int,
        integral_const_mul, integral_const_mul] at hnn
      exact hnn
    by_cases hA0 : A = 0
    · have hC0 : C = 0 := by
        by_contra hne
        have h := hquad ((B + 1) / (2 * C))
        rw [hA0, mul_zero, zero_sub] at h
        have : 2 * ((B + 1) / (2 * C)) * C = B + 1 := by field_simp [mul_ne_zero two_ne_zero hne]
        linarith
      rw [hC0, hA0]; norm_num
    · have hA_pos : 0 < A := lt_of_le_of_ne (integral_nonneg fun _ ↦ sq_nonneg _) (Ne.symm hA0)
      have h := hquad (C / A)
      rw [show (C / A) ^ 2 * A - 2 * (C / A) * C + B = (A * B - C ^ 2) / A by
        field_simp [hA_pos.ne']; ring, div_nonneg_iff] at h
      rcases h with ⟨hnum, _⟩ | ⟨_, hden⟩ <;> linarith
  refine h1.trans ?_
  rw [← Real.sqrt_mul hVf]
  exact Real.le_sqrt_of_sq_le
    (hcs.trans (mul_le_mul hvf hvg (integral_nonneg fun _ ↦ sq_nonneg _) hVf))


end PaperLib.ProbabilityTheory
