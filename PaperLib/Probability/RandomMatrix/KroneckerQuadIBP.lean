module

public import PaperLib.Probability.RandomMatrix.KroneckerCalculus
public import PaperLib.Probability.RandomMatrix.KroneckerGaussianIBP
public import PaperLib.Probability.RandomMatrix.KroneckerResolvent
public import TauCeti.Analysis.Matrix.L2OpNorm

import PaperLib.Probability.Gaussian.ComplexCalculus
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

/-!
# Exact Complex Gaussian IBP Identities for Bilinear and Channel-Quadratic Kronecker Traces

Exact complex Gaussian integration-by-parts (IBP) identities for bilinear (`α tr(M Q A Q)`) and
channel-quadratic (`t α tr(A Q H D_T Hᴴ Q)`) resolvent traces of diagonal Kronecker-structured
complex Gaussian channels. All results are proved under standard Lean axioms.

## References

* Anastasios Papazafeiropoulos, Pandelis Kourtessis, Dimitra I. Kaklamani, Iakovos S. Venieris,
  *Ergodic Mutual Information and Outage Probability for SIM-Assisted Holographic MIMO
  Communications*, arXiv:2510.20307 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.ProbabilityTheory

open scoped Matrix ComplexOrder ComplexConjugate Matrix.Norms.L2Operator Topology
open Filter MeasureTheory _root_.ProbabilityTheory TauCeti TauCeti.Probability

section QuadraticIBP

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

private lemma integrable_mul' {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun z ↦ f z * g z) μ := hf.integrable_mul hg

private lemma l2_opNorm_mul3_le {m₁ m₂ m₃ m₄ : ℕ}
    (X₁ : Matrix (Fin m₁) (Fin m₂) ℂ) (X₂ : Matrix (Fin m₂) (Fin m₃) ℂ)
    (X₃ : Matrix (Fin m₃) (Fin m₄) ℂ) :
    ‖X₁ * X₂ * X₃‖ ≤ ‖X₁‖ * ‖X₂‖ * ‖X₃‖ :=
  (Matrix.l2_opNorm_mul _ _).trans
    (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))

private lemma l2_opNorm_mul4_le {m₁ m₂ m₃ m₄ m₅ : ℕ}
    (X₁ : Matrix (Fin m₁) (Fin m₂) ℂ) (X₂ : Matrix (Fin m₂) (Fin m₃) ℂ)
    (X₃ : Matrix (Fin m₃) (Fin m₄) ℂ) (X₄ : Matrix (Fin m₄) (Fin m₅) ℂ) :
    ‖X₁ * X₂ * X₃ * X₄‖ ≤ ‖X₁‖ * ‖X₂‖ * ‖X₃‖ * ‖X₄‖ :=
  (Matrix.l2_opNorm_mul _ _).trans
    (mul_le_mul_of_nonneg_right (l2_opNorm_mul3_le X₁ X₂ X₃) (norm_nonneg _))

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

private lemma properComplexGaussian_one_smul {ι : Type*} [Fintype ι] [DecidableEq ι] :
    properComplexGaussianMeasure (0 : ι → ℂ) ((((1 : NNReal) : ℝ) : ℂ) • 1) =
      properComplexGaussianMeasure (0 : ι → ℂ) 1 := by simp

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

private lemma wirtingerDeriv_finset_sum {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (s : Finset ι) (f : ι → E → ℂ) {x : E} (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) x) (v : E) :
    wirtingerDeriv (fun y ↦ ∑ i ∈ s, f i y) x v = ∑ i ∈ s, wirtingerDeriv (f i) x v := by
  induction s using Finset.cons_induction with
  | empty => simp only [Finset.sum_empty]; rw [wirtingerDeriv_apply, fderiv_const_apply]; simp
  | cons a s _ ih =>
    simp_rw [Finset.sum_cons]
    have ha := hf a (Finset.mem_cons_self a s)
    have hs : DifferentiableAt ℝ (fun y ↦ ∑ i ∈ s, f i y) x :=
      DifferentiableAt.fun_sum fun b hb ↦ hf b (Finset.mem_cons_of_mem hb)
    have hadd := congrFun (congrArg DFunLike.coe (TauCeti.wirtingerDeriv_add ha hs)) v
    change wirtingerDeriv (fun y ↦ f a y + ∑ i ∈ s, f i y) x v = _
    rw [show (fun y ↦ f a y + ∑ i ∈ s, f i y) = f a + (fun y ↦ ∑ i ∈ s, f i y) from rfl, hadd]
    exact congrArg (wirtingerDeriv (f a) x v + ·) (ih fun b hb ↦ hf b (Finset.mem_cons_of_mem hb))

private lemma conjWirtingerDeriv_finset_sum {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (s : Finset ι) (f : ι → E → ℂ) {x : E} (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) x) (v : E) :
    conjWirtingerDeriv (fun y ↦ ∑ i ∈ s, f i y) x v = ∑ i ∈ s, conjWirtingerDeriv (f i) x v := by
  induction s using Finset.cons_induction with
  | empty => simp only [Finset.sum_empty]; rw [conjWirtingerDeriv_apply, fderiv_const_apply]; simp
  | cons a s _ ih =>
    simp_rw [Finset.sum_cons]
    have ha := hf a (Finset.mem_cons_self a s)
    have hs : DifferentiableAt ℝ (fun y ↦ ∑ i ∈ s, f i y) x :=
      DifferentiableAt.fun_sum fun b hb ↦ hf b (Finset.mem_cons_of_mem hb)
    have hadd := congrFun (congrArg DFunLike.coe (TauCeti.conjWirtingerDeriv_add ha hs)) v
    change conjWirtingerDeriv (fun y ↦ f a y + ∑ i ∈ s, f i y) x v = _
    rw [show (fun y ↦ f a y + ∑ i ∈ s, f i y) = f a + (fun y ↦ ∑ i ∈ s, f i y) from rfl, hadd]
    exact congrArg (conjWirtingerDeriv (f a) x v + ·)
      (ih fun b hb ↦ hf b (Finset.mem_cons_of_mem hb))

private lemma norm_trace_leftRes_mul_leftRes_le {Nr Nt : ℕ}
    (H : Matrix (Fin Nr) (Fin Nt) ℂ) {t : ℝ} (ht : 0 ≤ t) (A B : Matrix (Fin Nr) (Fin Nr) ℂ) :
    ‖(A * kroneckerLeftRes H t * B * kroneckerLeftRes H t).trace‖ ≤
      (Nr : ℝ) * (‖A‖ * ‖B‖) := by
  have hn : ‖A * kroneckerLeftRes H t * B * kroneckerLeftRes H t‖ ≤ ‖A‖ * ‖B‖ :=
    (l2_opNorm_mul4_le _ _ _ _).trans <| by
      calc _ ≤ ‖A‖ * 1 * ‖B‖ * 1 := by gcongr <;> exact norm_kroneckerLeftRes_le_one H ht
        _ = ‖A‖ * ‖B‖ := by ring
  exact (Matrix.norm_trace_le_card_mul_l2_opNorm _).trans <| by
    simpa [Fintype.card_fin] using mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg Nr)

private lemma norm_smul_trace_channel_quad_le {Nr Nt : ℕ}
    (H : Matrix (Fin Nr) (Fin Nt) ℂ) {t : ℝ} (ht : 0 ≤ t)
    (A : Matrix (Fin Nr) (Fin Nr) ℂ) (B : Matrix (Fin Nt) (Fin Nt) ℂ) :
    ‖(t : ℂ) * (A * kroneckerLeftRes H t * H * B * Hᴴ * kroneckerLeftRes H t).trace‖ ≤
      (Nr : ℝ) * ((1 / 4) * ‖A‖ * ‖B‖) := by
  set Q := kroneckerLeftRes H t
  have hsq : ((Real.sqrt t : ℂ) * (Real.sqrt t : ℂ)) = (t : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt ht
  rw [show (t : ℂ) * (A * Q * H * B * Hᴴ * Q).trace =
      (A * ((Real.sqrt t : ℂ) • (Q * H)) * B * ((Real.sqrt t : ℂ) • (Hᴴ * Q))).trace by
    rw [show A * ((Real.sqrt t : ℂ) • (Q * H)) * B * ((Real.sqrt t : ℂ) • (Hᴴ * Q)) =
        (t : ℂ) • (A * Q * H * B * Hᴴ * Q) by
      simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, hsq, Matrix.mul_assoc],
      Matrix.trace_smul, smul_eq_mul]]
  have hn : ‖A * ((Real.sqrt t : ℂ) • (Q * H)) * B * ((Real.sqrt t : ℂ) • (Hᴴ * Q))‖ ≤
      (1 / 4) * ‖A‖ * ‖B‖ :=
    (l2_opNorm_mul4_le _ _ _ _).trans <| by
      calc _ ≤ ‖A‖ * (1 / 2) * ‖B‖ * (1 / 2) := by
            gcongr
            · exact norm_sqrt_smul_kroneckerLeftRes_mul_le H ht
            · exact norm_sqrt_smul_conjTranspose_mul_kroneckerLeftRes_le H ht
        _ = (1 / 4) * ‖A‖ * ‖B‖ := by ring
  exact (Matrix.norm_trace_le_card_mul_l2_opNorm _).trans <| by
    simpa [Fintype.card_fin] using mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg Nr)

private lemma memLp_const_mul_trace_leftRes_mul_leftRes {Nr Nt : ℕ} {α t : ℝ}
    (hα : 0 ≤ α) (ht : 0 ≤ t) (lamR : Fin Nr → ℝ) (lamT : Fin Nt → ℝ)
    (A B : Matrix (Fin Nr) (Fin Nr) ℂ) :
    MemLp (fun z ↦ let Q := kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t
      (α : ℂ) * (A * Q * B * Q).trace) 2
      (properComplexGaussianMeasure (0 : Fin Nr × Fin Nt → ℂ) 1) :=
  MemLp.of_bound
    (continuous_const.mul
      (contDiff_trace_mul_kroneckerLeftRes_mul_kroneckerLeftRes α lamR lamT ht A B).continuous
      |>.aestronglyMeasurable)
    (α * ((Nr : ℝ) * (‖A‖ * ‖B‖))) (Eventually.of_forall fun z ↦ by
      dsimp only; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hα]
      exact mul_le_mul_of_nonneg_left (norm_trace_leftRes_mul_leftRes_le _ ht A B) hα)

private lemma memLp_const_mul_trace_channel_quad {Nr Nt : ℕ} {α t : ℝ}
    (hα : 0 ≤ α) (ht : 0 ≤ t) (lamR : Fin Nr → ℝ) (lamT : Fin Nt → ℝ)
    (A : Matrix (Fin Nr) (Fin Nr) ℂ) (B : Matrix (Fin Nt) (Fin Nt) ℂ) :
    MemLp (fun z ↦ let H := kroneckerDiagChannel α lamR lamT z; let Q := kroneckerLeftRes H t
      (t : ℂ) * (α : ℂ) * (A * Q * H * B * Hᴴ * Q).trace) 2
      (properComplexGaussianMeasure (0 : Fin Nr × Fin Nt → ℂ) 1) :=
  MemLp.of_bound
    (continuous_const.mul
      (contDiff_trace_kroneckerLeftRes_channel_quad α lamR lamT ht A B).continuous
      |>.aestronglyMeasurable)
    (α * ((Nr : ℝ) * ((1 / 4) * ‖A‖ * ‖B‖))) (Eventually.of_forall fun z ↦ by
      dsimp only; set H := kroneckerDiagChannel α lamR lamT z; set Q := kroneckerLeftRes H t
      rw [show (t : ℂ) * (α : ℂ) * (A * Q * H * B * Hᴴ * Q).trace =
          (α : ℂ) * ((t : ℂ) * (A * Q * H * B * Hᴴ * Q).trace) by ring,
        norm_mul, Complex.norm_real, Real.norm_of_nonneg hα]
      exact mul_le_mul_of_nonneg_left (norm_smul_trace_channel_quad_le H ht A B) hα)

private lemma norm_ibp_rhs_entry_le {Nr Nt : ℕ} (H : Matrix (Fin Nr) (Fin Nt) ℂ) {t : ℝ}
    (ht : 0 ≤ t) (X Y : Matrix (Fin Nr) (Fin Nr) ℂ) (a b : Fin Nr) (j : Fin Nt) :
    let Q := kroneckerLeftRes H t; let Qt := kroneckerRightRes H t
    ‖(X * Q * Y * Q) a b * Qt j j - (t : ℂ) * (X * Q) a b * (Hᴴ * Q * Y * Q * H) j j‖ ≤
      ‖X‖ * ‖Y‖ + (1 / 4) * ‖X‖ * ‖Y‖ := by
  intro Q Qt
  have hsq : ((Real.sqrt t : ℂ) * (Real.sqrt t : ℂ)) = (t : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt ht
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul]
    have h1 : ‖(X * Q * Y * Q) a b‖ ≤ ‖X‖ * ‖Y‖ :=
      (Matrix.norm_apply_le_l2_opNorm _ a b).trans <| (l2_opNorm_mul4_le X Q Y Q).trans <| by
        calc _ ≤ ‖X‖ * 1 * ‖Y‖ * 1 := by gcongr <;> exact norm_kroneckerLeftRes_le_one H ht
          _ = ‖X‖ * ‖Y‖ := by ring
    have h2 : ‖Qt j j‖ ≤ 1 :=
      (Matrix.norm_apply_le_l2_opNorm _ j j).trans (norm_kroneckerRightRes_le_one H ht)
    calc ‖(X * Q * Y * Q) a b‖ * ‖Qt j j‖ ≤ (‖X‖ * ‖Y‖) * 1 := by gcongr
      _ = ‖X‖ * ‖Y‖ := mul_one _
  · rw [show (t : ℂ) * (X * Q) a b * (Hᴴ * Q * Y * Q * H) j j =
        (X * Q) a b * (((Real.sqrt t : ℂ) • (Hᴴ * Q)) * Y *
          ((Real.sqrt t : ℂ) • (Q * H))) j j by
      rw [show ((Real.sqrt t : ℂ) • (Hᴴ * Q)) * Y * ((Real.sqrt t : ℂ) • (Q * H)) =
          (t : ℂ) • (Hᴴ * Q * Y * Q * H) by
        simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, hsq, Matrix.mul_assoc],
        Matrix.smul_apply, smul_eq_mul]; ring, norm_mul]
    have h1 : ‖(X * Q) a b‖ ≤ ‖X‖ :=
      (Matrix.norm_apply_le_l2_opNorm _ a b).trans <| (Matrix.l2_opNorm_mul X Q).trans <| by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left
          (norm_kroneckerLeftRes_le_one H ht) (norm_nonneg X)
    have h2 : ‖(((Real.sqrt t : ℂ) • (Hᴴ * Q)) * Y *
        ((Real.sqrt t : ℂ) • (Q * H))) j j‖ ≤ (1 / 4) * ‖Y‖ :=
      (Matrix.norm_apply_le_l2_opNorm _ j j).trans <| (l2_opNorm_mul3_le _ Y _).trans <| by
        calc _ ≤ (1 / 2) * ‖Y‖ * (1 / 2) := by
              gcongr
              · exact norm_sqrt_smul_conjTranspose_mul_kroneckerLeftRes_le H ht
              · exact norm_sqrt_smul_kroneckerLeftRes_mul_le H ht
          _ = (1 / 4) * ‖Y‖ := by ring
    calc ‖(X * Q) a b‖ * _ ≤ ‖X‖ * ((1 / 4) * ‖Y‖) := by gcongr
      _ = (1 / 4) * ‖X‖ * ‖Y‖ := by ring

private lemma entry_XQYQH_eq_sum {Nr Nt : ℕ}
    (X Y Q : Matrix (Fin Nr) (Fin Nr) ℂ) (H : Matrix (Fin Nr) (Fin Nt) ℂ)
    (a : Fin Nr) (j : Fin Nt) :
    (X * Q * Y * Q * H) a j =
      ∑ k : Fin Nr, (∑ r : Fin Nr, X a r * Q r k) * (Y * Q * H) k j := by
  rw [show X * Q * Y * Q * H = (X * Q) * (Y * Q * H) by simp only [Matrix.mul_assoc],
    Matrix.mul_apply]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [Matrix.mul_apply]

private lemma contDiff_XQYQH_apply {Nr Nt : ℕ} {α t : ℝ} (ht : 0 ≤ t)
    (lamR : Fin Nr → ℝ) (lamT : Fin Nt → ℝ) (X Y : Matrix (Fin Nr) (Fin Nr) ℂ)
    (a : Fin Nr) (j : Fin Nt) :
    ContDiff ℝ 1 (fun z ↦ let H := kroneckerDiagChannel α lamR lamT z
      (X * kroneckerLeftRes H t * Y * kroneckerLeftRes H t * H) a j) := by
  simp_rw [entry_XQYQH_eq_sum]
  exact ContDiff.sum fun k _ ↦
    (ContDiff.sum fun r _ ↦
      contDiff_const.mul (contDiff_kroneckerLeftRes_apply α lamR lamT ht r k)).mul
    (contDiff_mul_kroneckerLeftRes_mul_apply α lamR lamT ht Y k j)

private lemma wirtingerDeriv_XQYQH_apply {Nr Nt : ℕ} {α t : ℝ} (ht : 0 ≤ t)
    (lamR : Fin Nr → ℝ) (lamT : Fin Nt → ℝ) (X Y : Matrix (Fin Nr) (Fin Nr) ℂ)
    (z : Fin Nr × Fin Nt → ℂ) (a b : Fin Nr) (j : Fin Nt) :
    let H := kroneckerDiagChannel α lamR lamT z
    let Q := kroneckerLeftRes H t; let Qt := kroneckerRightRes H t
    wirtingerDeriv (fun w ↦ let Hw := kroneckerDiagChannel α lamR lamT w
        (X * kroneckerLeftRes Hw t * Y * kroneckerLeftRes Hw t * Hw) a j) z (Pi.single (b, j) 1) =
      ((Real.sqrt (α * lamR b * lamT j) : ℝ) : ℂ) *
        ((X * Q * Y * Q) a b * Qt j j - (t : ℂ) * (X * Q) a b * (Hᴴ * Q * Y * Q * H) j j) := by
  intro H Q Qt
  set c : ℂ := ((Real.sqrt (α * lamR b * lamT j) : ℝ) : ℂ)
  simp_rw [entry_XQYQH_eq_sum]
  have hQ_diff : ∀ r k, DifferentiableAt ℝ
      (fun w ↦ kroneckerLeftRes (kroneckerDiagChannel α lamR lamT w) t r k) z := fun r k ↦
    (differentiable_kroneckerLeftRes_apply α lamR lamT ht r k).differentiableAt
  have hYQH_diff : ∀ k, DifferentiableAt ℝ
      (fun w ↦ (Y * kroneckerLeftRes (kroneckerDiagChannel α lamR lamT w) t *
        kroneckerDiagChannel α lamR lamT w) k j) z := fun k ↦
    (differentiable_mul_kroneckerLeftRes_mul_apply α lamR lamT ht Y k j).differentiableAt
  have hXQ_diff : ∀ k, DifferentiableAt ℝ
      (fun w ↦ ∑ r : Fin Nr, X a r *
        kroneckerLeftRes (kroneckerDiagChannel α lamR lamT w) t r k) z := fun k ↦
    DifferentiableAt.fun_sum fun r _ ↦ (differentiableAt_const _).fun_mul (hQ_diff r k)
  rw [wirtingerDeriv_finset_sum Finset.univ
    (fun k w ↦ (∑ r : Fin Nr, X a r *
        kroneckerLeftRes (kroneckerDiagChannel α lamR lamT w) t r k) *
      (Y * kroneckerLeftRes (kroneckerDiagChannel α lamR lamT w) t *
        kroneckerDiagChannel α lamR lamT w) k j)
    (fun k _ ↦ (hXQ_diff k).fun_mul (hYQH_diff k))]
  have hterm : ∀ k : Fin Nr,
      wirtingerDeriv (fun w ↦ (∑ r : Fin Nr, X a r *
          kroneckerLeftRes (kroneckerDiagChannel α lamR lamT w) t r k) *
        (Y * kroneckerLeftRes (kroneckerDiagChannel α lamR lamT w) t *
          kroneckerDiagChannel α lamR lamT w) k j) z (Pi.single (b, j) 1) =
      c * ((X * Q) a k * (Y * Q) k b * Qt j j) -
        c * (t : ℂ) * (X * Q) a b * ((Hᴴ * Q) j k * (Y * Q * H) k j) := fun k ↦ by
    have hsm := TauCeti.wirtingerDeriv_smul_apply (hXQ_diff k) (hYQH_diff k) (Pi.single (b, j) 1)
    simp only [smul_eq_mul] at hsm
    rw [hsm, wirtingerDeriv_mul_kroneckerLeftRes_mul_apply α lamR lamT ht Y z k b j j,
      wirtingerDeriv_finset_sum Finset.univ
        (fun r w ↦ X a r * kroneckerLeftRes (kroneckerDiagChannel α lamR lamT w) t r k)
        (fun r _ ↦ (differentiableAt_const _).fun_mul (hQ_diff r k))]
    have hsum1 : ∑ r : Fin Nr, wirtingerDeriv (fun w ↦ X a r *
          kroneckerLeftRes (kroneckerDiagChannel α lamR lamT w) t r k) z (Pi.single (b, j) 1) =
        -(t : ℂ) * c * (X * Q) a b * (Hᴴ * Q) j k := by
      rw [Finset.sum_congr rfl fun r _ ↦ by
        rw [wirtingerDeriv_const_mul (X a r) (hQ_diff r k),
          wirtingerDeriv_kroneckerLeftRes_apply α lamR lamT ht z r k b j],
        show (X * Q) a b = ∑ r : Fin Nr, X a r * Q r b from Matrix.mul_apply,
        Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun r _ ↦ by ring
    rw [hsum1, show ∑ r : Fin Nr, X a r * Q r k = (X * Q) a k from Matrix.mul_apply.symm]; ring
  rw [Finset.sum_congr rfl fun k _ ↦ hterm k, Finset.sum_sub_distrib,
    show ∑ k : Fin Nr, c * ((X * Q) a k * (Y * Q) k b * Qt j j) =
      c * ((X * Q * Y * Q) a b * Qt j j) by
      rw [show X * Q * Y * Q = (X * Q) * (Y * Q) by simp only [Matrix.mul_assoc],
        show ((X * Q) * (Y * Q)) a b = ∑ k : Fin Nr, (X * Q) a k * (Y * Q) k b from
          Matrix.mul_apply,
        Finset.sum_mul, Finset.mul_sum],
    show ∑ k : Fin Nr, c * (t : ℂ) * (X * Q) a b * ((Hᴴ * Q) j k * (Y * Q * H) k j) =
      c * ((t : ℂ) * (X * Q) a b * (Hᴴ * Q * Y * Q * H) j j) by
      rw [show Hᴴ * Q * Y * Q * H = (Hᴴ * Q) * (Y * Q * H) by simp only [Matrix.mul_assoc],
        show ((Hᴴ * Q) * (Y * Q * H)) j j = ∑ k : Fin Nr, (Hᴴ * Q) j k * (Y * Q * H) k j from
          Matrix.mul_apply,
        Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring]
  ring

private lemma conjWirtingerDeriv_XQYQH_apply {Nr Nt : ℕ} {α t : ℝ} (ht : 0 ≤ t)
    (lamR : Fin Nr → ℝ) (lamT : Fin Nt → ℝ) (X Y : Matrix (Fin Nr) (Fin Nr) ℂ)
    (z : Fin Nr × Fin Nt → ℂ) (a b : Fin Nr) (j : Fin Nt) :
    let H := kroneckerDiagChannel α lamR lamT z; let Q := kroneckerLeftRes H t
    conjWirtingerDeriv (fun w ↦ let Hw := kroneckerDiagChannel α lamR lamT w
        (X * kroneckerLeftRes Hw t * Y * kroneckerLeftRes Hw t * Hw) a j) z (Pi.single (b, j) 1) =
      -(t : ℂ) * ((Real.sqrt (α * lamR b * lamT j) : ℝ) : ℂ) *
        ((X * Q * H) a j * (Q * Y * Q * H) b j + (X * Q * Y * Q * H) a j * (Q * H) b j) := by
  intro H Q
  set c : ℂ := ((Real.sqrt (α * lamR b * lamT j) : ℝ) : ℂ)
  simp_rw [entry_XQYQH_eq_sum]
  have hQ_diff : ∀ r k, DifferentiableAt ℝ
      (fun w ↦ kroneckerLeftRes (kroneckerDiagChannel α lamR lamT w) t r k) z := fun r k ↦
    (differentiable_kroneckerLeftRes_apply α lamR lamT ht r k).differentiableAt
  have hYQH_diff : ∀ k, DifferentiableAt ℝ
      (fun w ↦ (Y * kroneckerLeftRes (kroneckerDiagChannel α lamR lamT w) t *
        kroneckerDiagChannel α lamR lamT w) k j) z := fun k ↦
    (differentiable_mul_kroneckerLeftRes_mul_apply α lamR lamT ht Y k j).differentiableAt
  have hXQ_diff : ∀ k, DifferentiableAt ℝ
      (fun w ↦ ∑ r : Fin Nr, X a r *
        kroneckerLeftRes (kroneckerDiagChannel α lamR lamT w) t r k) z := fun k ↦
    DifferentiableAt.fun_sum fun r _ ↦ (differentiableAt_const _).fun_mul (hQ_diff r k)
  rw [conjWirtingerDeriv_finset_sum Finset.univ
    (fun k w ↦ (∑ r : Fin Nr, X a r *
        kroneckerLeftRes (kroneckerDiagChannel α lamR lamT w) t r k) *
      (Y * kroneckerLeftRes (kroneckerDiagChannel α lamR lamT w) t *
        kroneckerDiagChannel α lamR lamT w) k j)
    (fun k _ ↦ (hXQ_diff k).fun_mul (hYQH_diff k))]
  have hterm : ∀ k : Fin Nr,
      conjWirtingerDeriv (fun w ↦ (∑ r : Fin Nr, X a r *
          kroneckerLeftRes (kroneckerDiagChannel α lamR lamT w) t r k) *
        (Y * kroneckerLeftRes (kroneckerDiagChannel α lamR lamT w) t *
          kroneckerDiagChannel α lamR lamT w) k j) z (Pi.single (b, j) 1) =
      -(t : ℂ) * c * (X * Q * H) a j * (Q b k * (Y * Q * H) k j) +
        -(t : ℂ) * c * ((X * Q) a k * (Y * Q * H) k j) * (Q * H) b j := fun k ↦ by
    have hsm := TauCeti.conjWirtingerDeriv_smul_apply (hXQ_diff k) (hYQH_diff k)
      (Pi.single (b, j) 1)
    simp only [smul_eq_mul] at hsm
    rw [hsm, conjWirtingerDeriv_mul_kroneckerLeftRes_mul_apply α lamR lamT ht Y z k b j j,
      conjWirtingerDeriv_finset_sum Finset.univ
        (fun r w ↦ X a r * kroneckerLeftRes (kroneckerDiagChannel α lamR lamT w) t r k)
        (fun r _ ↦ (differentiableAt_const _).fun_mul (hQ_diff r k))]
    have hsum1 : ∑ r : Fin Nr, conjWirtingerDeriv (fun w ↦ X a r *
          kroneckerLeftRes (kroneckerDiagChannel α lamR lamT w) t r k) z (Pi.single (b, j) 1) =
        -(t : ℂ) * c * (X * Q * H) a j * Q b k := by
      rw [Finset.sum_congr rfl fun r _ ↦ by
        rw [conjWirtingerDeriv_const_mul (X a r) (hQ_diff r k),
          conjWirtingerDeriv_kroneckerLeftRes_apply α lamR lamT ht z r k b j],
        show X * Q * H = X * (Q * H) by simp only [Matrix.mul_assoc],
        show (X * (Q * H)) a j = ∑ r : Fin Nr, X a r * (Q * H) r j from Matrix.mul_apply,
        Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun r _ ↦ by ring
    rw [hsum1, show ∑ r : Fin Nr, X a r * Q r k = (X * Q) a k from Matrix.mul_apply.symm]; ring
  rw [Finset.sum_congr rfl fun k _ ↦ hterm k, Finset.sum_add_distrib,
    show ∑ k : Fin Nr, -(t : ℂ) * c * (X * Q * H) a j * (Q b k * (Y * Q * H) k j) =
      -(t : ℂ) * c * ((X * Q * H) a j * (Q * Y * Q * H) b j) by
      rw [show Q * Y * Q * H = Q * (Y * Q * H) by simp only [Matrix.mul_assoc],
        show (Q * (Y * Q * H)) b j = ∑ k : Fin Nr, Q b k * (Y * Q * H) k j from Matrix.mul_apply,
        Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring,
    show ∑ k : Fin Nr, -(t : ℂ) * c * ((X * Q) a k * (Y * Q * H) k j) * (Q * H) b j =
      -(t : ℂ) * c * ((∑ k : Fin Nr, (∑ r : Fin Nr, X a r * Q r k) * (Y * Q * H) k j) *
        (Q * H) b j) by
      rw [Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [show (X * Q) a k = ∑ r : Fin Nr, X a r * Q r k from Matrix.mul_apply]; ring]
  ring

private lemma memLp_XQYQH_apply {Nr Nt : ℕ} {α t : ℝ} (ht : 0 ≤ t)
    (lamR : Fin Nr → ℝ) (lamT : Fin Nt → ℝ) (X Y : Matrix (Fin Nr) (Fin Nr) ℂ)
    (a : Fin Nr) (j : Fin Nt) :
    MemLp (fun z ↦ let H := kroneckerDiagChannel α lamR lamT z
      (X * kroneckerLeftRes H t * Y * kroneckerLeftRes H t * H) a j) 2
      (properComplexGaussianMeasure (0 : Fin Nr × Fin Nt → ℂ) 1) := by
  let μ := properComplexGaussianMeasure (0 : Fin Nr × Fin Nt → ℂ) 1
  have hsum : MemLp (fun z : Fin Nr × Fin Nt → ℂ ↦
      ∑ r : Fin Nr, (‖X‖ * ‖Y‖) * ‖kroneckerDiagChannel α lamR lamT z r j‖) 2 μ :=
    memLp_sum' Finset.univ fun r _ ↦ by
      rw [show (fun z : Fin Nr × Fin Nt → ℂ ↦
            (‖X‖ * ‖Y‖) * ‖kroneckerDiagChannel α lamR lamT z r j‖) =
          fun z ↦ ((‖X‖ * ‖Y‖) * |Real.sqrt (α * lamR r * lamT j)|) * ‖z (r, j)‖ from
        funext fun z ↦ by simp [kroneckerDiagChannel_apply, mul_assoc]]
      exact (memLp_apply_properComplexGaussianMeasure 0 1 (r, j) 2 (by simp)).norm.const_mul _
  refine hsum.mono'
    (contDiff_XQYQH_apply ht lamR lamT X Y a j).continuous.aestronglyMeasurable
    (Eventually.of_forall fun z ↦ ?_)
  set H := kroneckerDiagChannel α lamR lamT z; set Q := kroneckerLeftRes H t
  have hXQ_le : ‖X * Q * Y * Q‖ ≤ ‖X‖ * ‖Y‖ := (l2_opNorm_mul4_le X Q Y Q).trans <| by
    calc _ ≤ ‖X‖ * 1 * ‖Y‖ * 1 := by gcongr <;> exact norm_kroneckerLeftRes_le_one H ht
      _ = ‖X‖ * ‖Y‖ := by ring
  calc ‖(X * Q * Y * Q * H) a j‖ = ‖∑ r : Fin Nr, (X * Q * Y * Q) a r * H r j‖ := by
        rw [Matrix.mul_apply]
    _ ≤ ∑ r : Fin Nr, ‖(X * Q * Y * Q) a r * H r j‖ := norm_sum_le _ _
    _ ≤ ∑ r : Fin Nr, (‖X‖ * ‖Y‖) * ‖H r j‖ := Finset.sum_le_sum fun r _ ↦ by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right
          ((Matrix.norm_apply_le_l2_opNorm _ a r).trans hXQ_le) (norm_nonneg _)

private lemma integrable_XQYQH_mul_star_H {Nr Nt : ℕ} {α t : ℝ} (ht : 0 ≤ t)
    (lamR : Fin Nr → ℝ) (lamT : Fin Nt → ℝ) (X Y : Matrix (Fin Nr) (Fin Nr) ℂ)
    (a b : Fin Nr) (j : Fin Nt) :
    Integrable (fun z ↦ let H := kroneckerDiagChannel α lamR lamT z
      (X * kroneckerLeftRes H t * Y * kroneckerLeftRes H t * H) a j * star (H b j))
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
  exact integrable_mul' (memLp_XQYQH_apply ht lamR lamT X Y a j) h2

private lemma integral_XQYQH_mul_star_H {Nr Nt : ℕ} {α t : ℝ}
    {lamR : Fin Nr → ℝ} {lamT : Fin Nt → ℝ}
    (hα : 0 ≤ α) (ht : 0 ≤ t) (hR : ∀ i, 0 ≤ lamR i) (hT : ∀ j, 0 ≤ lamT j)
    (X Y : Matrix (Fin Nr) (Fin Nr) ℂ) (a b : Fin Nr) (j : Fin Nt) :
    let μ := properComplexGaussianMeasure (0 : Fin Nr × Fin Nt → ℂ) 1
    ∫ z, let H := kroneckerDiagChannel α lamR lamT z; let Q := kroneckerLeftRes H t
      (X * Q * Y * Q * H) a j * star (H b j) ∂μ =
    ((α * lamR b * lamT j : ℝ) : ℂ) *
      ∫ z, let H := kroneckerDiagChannel α lamR lamT z
        let Q := kroneckerLeftRes H t; let Qt := kroneckerRightRes H t
        (X * Q * Y * Q) a b * Qt j j - (t : ℂ) * (X * Q) a b * (Hᴴ * Q * Y * Q * H) j j ∂μ := by
  intro μ
  let f : (Fin Nr × Fin Nt → ℂ) → ℂ := fun z ↦
    let H := kroneckerDiagChannel α lamR lamT z
    (X * kroneckerLeftRes H t * Y * kroneckerLeftRes H t * H) a j
  set c : ℝ := Real.sqrt (α * lamR b * lamT j)
  have hsq : ((Real.sqrt t : ℂ) * (Real.sqrt t : ℂ)) = (t : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt ht
  have hf_cd : ContDiff ℝ 1 f := contDiff_XQYQH_apply ht lamR lamT X Y a j
  have hzf : Integrable (fun z ↦ z (b, j) * f z) μ :=
    integrable_mul' (memLp_apply_properComplexGaussianMeasure 0 1 (b, j) 2 (by simp))
      (memLp_XQYQH_apply ht lamR lamT X Y a j)
  have hw_int : Integrable (fun z ↦ wirtingerDeriv f z (Pi.single (b, j) 1)) μ :=
    (MemLp.of_bound
      (continuous_wirtingerDeriv_of_contDiff hf_cd (Pi.single (b, j) 1)).1.aestronglyMeasurable
      (c * (‖X‖ * ‖Y‖ + (1 / 4) * ‖X‖ * ‖Y‖)) (Eventually.of_forall fun z ↦ by
        rw [wirtingerDeriv_XQYQH_apply ht lamR lamT X Y z a b j, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        exact mul_le_mul_of_nonneg_left (norm_ibp_rhs_entry_le _ ht X Y a b j)
          (Real.sqrt_nonneg _))).integrable one_le_two
  have hc_int : Integrable (fun z ↦ conjWirtingerDeriv f z (Pi.single (b, j) 1)) μ :=
    (MemLp.of_bound
      (continuous_wirtingerDeriv_of_contDiff hf_cd (Pi.single (b, j) 1)).2.aestronglyMeasurable
      (c * ((1 / 4) * ‖X‖ * ‖Y‖ + (1 / 4) * ‖X‖ * ‖Y‖)) (Eventually.of_forall fun z ↦ by
        rw [conjWirtingerDeriv_XQYQH_apply ht lamR lamT X Y z a b j]
        set H := kroneckerDiagChannel α lamR lamT z; set Q := kroneckerLeftRes H t
        rw [show -(t : ℂ) * (c : ℂ) * ((X * Q * H) a j * (Q * Y * Q * H) b j +
            (X * Q * Y * Q * H) a j * (Q * H) b j) =
            -(c : ℂ) * ((X * ((Real.sqrt t : ℂ) • (Q * H))) a j *
                (Q * Y * ((Real.sqrt t : ℂ) • (Q * H))) b j +
              (X * Q * Y * ((Real.sqrt t : ℂ) • (Q * H))) a j *
                ((Real.sqrt t : ℂ) • (Q * H)) b j) by
          simp only [Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul, Matrix.mul_assoc]
          have : (t : ℂ) = (Real.sqrt t : ℂ) * (Real.sqrt t : ℂ) := hsq.symm
          rw [this]; ring,
          norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add ?_ ?_))
          (Real.sqrt_nonneg _)
        · rw [norm_mul]
          have h1 : ‖(X * ((Real.sqrt t : ℂ) • (Q * H))) a j‖ ≤ (1 / 2) * ‖X‖ :=
            (Matrix.norm_apply_le_l2_opNorm _ a j).trans <| (Matrix.l2_opNorm_mul _ _).trans <| by
              calc _ ≤ ‖X‖ * (1 / 2) := by
                    gcongr; exact norm_sqrt_smul_kroneckerLeftRes_mul_le H ht
                _ = (1 / 2) * ‖X‖ := by ring
          have h2 : ‖(Q * Y * ((Real.sqrt t : ℂ) • (Q * H))) b j‖ ≤ (1 / 2) * ‖Y‖ :=
            (Matrix.norm_apply_le_l2_opNorm _ b j).trans <| (l2_opNorm_mul3_le _ _ _).trans <| by
              calc _ ≤ 1 * ‖Y‖ * (1 / 2) := by
                    gcongr
                    · exact norm_kroneckerLeftRes_le_one H ht
                    · exact norm_sqrt_smul_kroneckerLeftRes_mul_le H ht
                _ = (1 / 2) * ‖Y‖ := by ring
          calc _ ≤ ((1 / 2) * ‖X‖) * ((1 / 2) * ‖Y‖) := by gcongr
            _ = (1 / 4) * ‖X‖ * ‖Y‖ := by ring
        · rw [norm_mul]
          have h1 : ‖(X * Q * Y * ((Real.sqrt t : ℂ) • (Q * H))) a j‖ ≤ (1 / 2) * ‖X‖ * ‖Y‖ :=
            (Matrix.norm_apply_le_l2_opNorm _ a j).trans <| (l2_opNorm_mul4_le _ _ _ _).trans <| by
              calc _ ≤ ‖X‖ * 1 * ‖Y‖ * (1 / 2) := by
                    gcongr
                    · exact norm_kroneckerLeftRes_le_one H ht
                    · exact norm_sqrt_smul_kroneckerLeftRes_mul_le H ht
                _ = (1 / 2) * ‖X‖ * ‖Y‖ := by ring
          have h2 : ‖((Real.sqrt t : ℂ) • (Q * H)) b j‖ ≤ 1 / 2 :=
            (Matrix.norm_apply_le_l2_opNorm _ b j).trans
              (norm_sqrt_smul_kroneckerLeftRes_mul_le H ht)
          calc _ ≤ ((1 / 2) * ‖X‖ * ‖Y‖) * (1 / 2) := by gcongr
            _ = (1 / 4) * ‖X‖ * ‖Y‖ := by ring)).integrable one_le_two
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
      fun z ↦ (c : ℂ) * (let H := kroneckerDiagChannel α lamR lamT z
        let Q := kroneckerLeftRes H t; let Qt := kroneckerRightRes H t
        (X * Q * Y * Q) a b * Qt j j - (t : ℂ) * (X * Q) a b * (Hᴴ * Q * Y * Q * H) j j) from
      funext fun z ↦ wirtingerDeriv_XQYQH_apply ht lamR lamT X Y z a b j,
    integral_const_mul, ← mul_assoc]
  congr 1; exact_mod_cast Real.mul_self_sqrt (mul_nonneg (mul_nonneg hα (hR b)) (hT j))

private lemma integral_trace_XQYQHBH_eq {Nr Nt : ℕ} {α t : ℝ}
    {lamR : Fin Nr → ℝ} {lamT : Fin Nt → ℝ}
    (hα : 0 ≤ α) (ht : 0 ≤ t) (hR : ∀ i, 0 ≤ lamR i) (hT : ∀ j, 0 ≤ lamT j)
    (X Y : Matrix (Fin Nr) (Fin Nr) ℂ) (b : Fin Nt → ℂ) :
    let μ := properComplexGaussianMeasure (0 : Fin Nr × Fin Nt → ℂ) 1
    let B := Matrix.diagonal b
    let D_R := Matrix.diagonal (fun i ↦ (lamR i : ℂ))
    let D_T := Matrix.diagonal (fun j ↦ (lamT j : ℂ))
    ∫ z, let H := kroneckerDiagChannel α lamR lamT z; let Q := kroneckerLeftRes H t
      (X * Q * Y * Q * H * B * Hᴴ).trace ∂μ =
    ∫ z, let H := kroneckerDiagChannel α lamR lamT z
      let Q := kroneckerLeftRes H t; let Qt := kroneckerRightRes H t
      (D_R * X * Q * Y * Q).trace * ((α : ℂ) * (B * D_T * Qt).trace) -
        ((α : ℂ) * (D_R * X * Q).trace) *
          ((t : ℂ) * (Y * Q * H * (B * D_T) * Hᴴ * Q).trace) ∂μ := by
  intro μ B D_R D_T
  have hlhs_exp : ∀ z, let H := kroneckerDiagChannel α lamR lamT z; let Q := kroneckerLeftRes H t
      (X * Q * Y * Q * H * B * Hᴴ).trace =
      ∑ i : Fin Nr, ∑ j : Fin Nt, b j * ((X * Q * Y * Q * H) i j * star (H i j)) := fun z ↦ by
    dsimp only; set H := kroneckerDiagChannel α lamR lamT z; set Q := kroneckerLeftRes H t
    rw [Matrix.trace]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.diag_apply, show X * Q * Y * Q * H * B * Hᴴ = (X * Q * Y * Q * H) * (B * Hᴴ) by
      simp only [Matrix.mul_assoc], Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [B, Matrix.diagonal_mul, Matrix.conjTranspose_apply]; ring
  have hrhs_exp : ∀ z, let H := kroneckerDiagChannel α lamR lamT z
      let Q := kroneckerLeftRes H t; let Qt := kroneckerRightRes H t
      (D_R * X * Q * Y * Q).trace * ((α : ℂ) * (B * D_T * Qt).trace) -
        ((α : ℂ) * (D_R * X * Q).trace) *
          ((t : ℂ) * (Y * Q * H * (B * D_T) * Hᴴ * Q).trace) =
      ∑ i : Fin Nr, ∑ j : Fin Nt, b j * (((α * lamR i * lamT j : ℝ) : ℂ) *
        ((X * Q * Y * Q) i i * Qt j j - (t : ℂ) * (X * Q) i i * (Hᴴ * Q * Y * Q * H) j j)) := by
    intro z; dsimp only
    set H := kroneckerDiagChannel α lamR lamT z
    set Q := kroneckerLeftRes H t; set Qt := kroneckerRightRes H t
    have h1 : (D_R * X * Q * Y * Q).trace = ∑ i : Fin Nr, (lamR i : ℂ) * (X * Q * Y * Q) i i := by
      rw [show D_R * X * Q * Y * Q = D_R * (X * Q * Y * Q) by simp only [Matrix.mul_assoc]]
      simp [D_R, Matrix.trace, Matrix.diag, Matrix.diagonal_mul]
    have h2 : (B * D_T * Qt).trace = ∑ j : Fin Nt, b j * (lamT j : ℂ) * Qt j j := by
      rw [show B * D_T * Qt = Matrix.diagonal (fun j ↦ b j * (lamT j : ℂ)) * Qt by
        simp only [B, D_T, Matrix.diagonal_mul_diagonal]]
      simp [Matrix.trace, Matrix.diag, Matrix.diagonal_mul]
    have h3 : (D_R * X * Q).trace = ∑ i : Fin Nr, (lamR i : ℂ) * (X * Q) i i := by
      rw [Matrix.mul_assoc D_R X Q]; simp [D_R, Matrix.trace, Matrix.diag, Matrix.diagonal_mul]
    have h4 : (Y * Q * H * (B * D_T) * Hᴴ * Q).trace =
        ∑ j : Fin Nt, b j * (lamT j : ℂ) * (Hᴴ * Q * Y * Q * H) j j := by
      rw [show (Y * Q * H * (B * D_T) * Hᴴ * Q).trace = ((B * D_T) * (Hᴴ * Q * Y * Q * H)).trace by
          rw [show Y * Q * H * (B * D_T) * Hᴴ * Q = (Y * Q * H) * (B * D_T * Hᴴ * Q) by
            simp only [Matrix.mul_assoc], Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc],
        show B * D_T = Matrix.diagonal (fun j ↦ b j * (lamT j : ℂ)) by
          simp only [B, D_T, Matrix.diagonal_mul_diagonal]]
      simp [Matrix.trace, Matrix.diag, Matrix.diagonal_mul]
    rw [h1, h2, h3, h4]
    simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by push_cast; ring
  have hterm_int : ∀ (i : Fin Nr) (j : Fin Nt), Integrable (fun z ↦
      let H := kroneckerDiagChannel α lamR lamT z
      let Q := kroneckerLeftRes H t; let Qt := kroneckerRightRes H t
      (X * Q * Y * Q) i i * Qt j j - (t : ℂ) * (X * Q) i i * (Hᴴ * Q * Y * Q * H) j j) μ := by
    intro i j
    have h1 : ContDiff ℝ 1 (fun z ↦
        (X * kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t * Y *
          kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t) i i) := by
      rw [show (fun z ↦ (X * kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t * Y *
          kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t) i i) =
          fun z ↦ ∑ k : Fin Nr, (∑ r : Fin Nr, X i r *
            kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t r k) *
            (∑ s : Fin Nr, Y k s *
              kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t s i) from
        funext fun z ↦ by
          rw [show X * kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t * Y *
              kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t =
              (X * kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t) *
              (Y * kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t) by
            simp only [Matrix.mul_assoc], Matrix.mul_apply]
          exact Finset.sum_congr rfl fun k _ ↦ by rw [Matrix.mul_apply, Matrix.mul_apply]]
      exact ContDiff.sum fun k _ ↦
        (ContDiff.sum fun r _ ↦
          contDiff_const.mul (contDiff_kroneckerLeftRes_apply α lamR lamT ht r k)).mul
        (ContDiff.sum fun s _ ↦
          contDiff_const.mul (contDiff_kroneckerLeftRes_apply α lamR lamT ht s i))
    have h2 : ContDiff ℝ 1 (fun z ↦
        (X * kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t) i i) := by
      simp_rw [Matrix.mul_apply]
      exact ContDiff.sum fun r _ ↦
        contDiff_const.mul (contDiff_kroneckerLeftRes_apply α lamR lamT ht r i)
    have h3 : Continuous (fun z ↦ let H := kroneckerDiagChannel α lamR lamT z
        let Q := kroneckerLeftRes H t; (Hᴴ * Q * Y * Q * H) j j) := by
      rw [show (fun z ↦ let H := kroneckerDiagChannel α lamR lamT z
          let Q := kroneckerLeftRes H t; (Hᴴ * Q * Y * Q * H) j j) =
          fun z ↦ ∑ r : Fin Nr, star ((kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t *
            kroneckerDiagChannel α lamR lamT z) r j) *
            (Y * kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t *
              kroneckerDiagChannel α lamR lamT z) r j from funext fun z ↦ by
        dsimp only; set H := kroneckerDiagChannel α lamR lamT z; set Q := kroneckerLeftRes H t
        rw [show Hᴴ * Q * Y * Q * H = (Q * H)ᴴ * (Y * Q * H) by
          rw [Matrix.conjTranspose_mul, conjTranspose_kroneckerLeftRes H ht]
          simp only [Matrix.mul_assoc]; rfl, Matrix.mul_apply]
        exact Finset.sum_congr rfl fun r _ ↦ by simp [Matrix.conjTranspose_apply]]
      have hterm : ∀ r : Fin Nr, Continuous (fun z ↦
          star ((kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t *
            kroneckerDiagChannel α lamR lamT z) r j) *
            (Y * kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t *
              kroneckerDiagChannel α lamR lamT z) r j) := fun r ↦
        (continuous_star.comp
          (contDiff_kroneckerLeftRes_mul_apply α lamR lamT ht r j).continuous).mul
        (contDiff_mul_kroneckerLeftRes_mul_apply α lamR lamT ht Y r j).continuous
      induction (Finset.univ : Finset (Fin Nr)) using Finset.cons_induction with
      | empty => simpa only [Finset.sum_empty] using continuous_const
      | cons r s _ ih =>
        simp_rw [Finset.sum_cons]
        exact (hterm r).add ih
    have hcont : Continuous (fun z ↦ let H := kroneckerDiagChannel α lamR lamT z
        let Q := kroneckerLeftRes H t; let Qt := kroneckerRightRes H t
        (X * Q * Y * Q) i i * Qt j j - (t : ℂ) * (X * Q) i i * (Hᴴ * Q * Y * Q * H) j j) :=
      (h1.continuous.mul (contDiff_kroneckerRightRes_apply α lamR lamT ht j j).continuous).sub
        ((continuous_const.mul h2.continuous).mul h3)
    exact (MemLp.of_bound hcont.aestronglyMeasurable
      (‖X‖ * ‖Y‖ + (1 / 4) * ‖X‖ * ‖Y‖)
      (Eventually.of_forall fun z ↦ norm_ibp_rhs_entry_le _ ht X Y i i j)).integrable one_le_two
  simp_rw [hlhs_exp, hrhs_exp]
  rw [integral_sum' _ fun i _ ↦ integrable_sum' _ fun j _ ↦
        (integrable_XQYQH_mul_star_H ht lamR lamT X Y i i j).const_mul _,
      integral_sum' _ fun i _ ↦ integrable_sum' _ fun j _ ↦
        ((hterm_int i j).const_mul _).const_mul _]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_sum' _ fun j _ ↦ (integrable_XQYQH_mul_star_H ht lamR lamT X Y i i j).const_mul _,
      integral_sum' _ fun j _ ↦ ((hterm_int i j).const_mul _).const_mul _]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_const_mul, integral_const_mul, integral_const_mul,
    integral_XQYQH_mul_star_H hα ht hR hT X Y i i j]

/-- **Exact complex Gaussian IBP identity for channel-quadratic resolvent traces**:
for any `A : Matrix (Fin Nr) (Fin Nr) ℂ` and diagonal `B = Matrix.diagonal b`,
`𝔼[t α tr(A Q H B (1 + t betaBar D_T) Hᴴ Q)] = t 𝔼[(α tr(D_R Q A Q)) (α tr(B D_T Q̃))] -
t 𝔼[(β - betaBar) (t α tr(A Q H (B D_T) Hᴴ Q))]`. -/
theorem integral_trace_kroneckerLeftRes_channel_quad_eq
    {Nr Nt : ℕ} {α t : ℝ} {lamR : Fin Nr → ℝ} {lamT : Fin Nt → ℝ}
    (hα : 0 ≤ α) (ht : 0 ≤ t) (hR : ∀ i, 0 ≤ lamR i) (hT : ∀ j, 0 ≤ lamT j)
    (A : Matrix (Fin Nr) (Fin Nr) ℂ) (b : Fin Nt → ℂ) :
    let μ := properComplexGaussianMeasure (0 : Fin Nr × Fin Nt → ℂ) 1
    let B := Matrix.diagonal b
    let D_R := Matrix.diagonal (fun i ↦ (lamR i : ℂ))
    let D_T := Matrix.diagonal (fun j ↦ (lamT j : ℂ))
    let beta := fun z ↦
      (α : ℂ) * (D_R * kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t).trace
    let betaBar := ∫ y, beta y ∂μ
    ∫ z, let H := kroneckerDiagChannel α lamR lamT z; let Q := kroneckerLeftRes H t
      (t : ℂ) * (α : ℂ) *
        (A * Q * H * (B * (1 + ((t * betaBar.re : ℝ) : ℂ) • D_T)) * Hᴴ * Q).trace ∂μ =
      (t : ℂ) * ∫ z, let H := kroneckerDiagChannel α lamR lamT z
        let Q := kroneckerLeftRes H t; let Qt := kroneckerRightRes H t
        ((α : ℂ) * (D_R * Q * A * Q).trace) * ((α : ℂ) * (B * D_T * Qt).trace) ∂μ -
      (t : ℂ) * ∫ z, let H := kroneckerDiagChannel α lamR lamT z; let Q := kroneckerLeftRes H t
        (beta z - betaBar) *
          ((t : ℂ) * (α : ℂ) * (A * Q * H * (B * D_T) * Hᴴ * Q).trace) ∂μ := by
  intro μ B D_R D_T beta betaBar
  obtain ⟨hbeta_real, _, _⟩ := integral_beta_props (lamT := lamT) hα ht hR
    (fun i ↦ Finset.single_le_sum (fun k _ ↦ hR k) (Finset.mem_univ i))
  set f1 : (Fin Nr × Fin Nt → ℂ) → ℂ := fun z ↦
    let Q := kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t
    (α : ℂ) * (D_R * Q * A * Q).trace
  set f2 : (Fin Nr × Fin Nt → ℂ) → ℂ := fun z ↦
    (α : ℂ) * (B * D_T * kroneckerRightRes (kroneckerDiagChannel α lamR lamT z) t).trace
  set f4 : (Fin Nr × Fin Nt → ℂ) → ℂ := fun z ↦
    let H := kroneckerDiagChannel α lamR lamT z; let Q := kroneckerLeftRes H t
    (t : ℂ) * (α : ℂ) * (A * Q * H * (B * D_T) * Hᴴ * Q).trace
  set f4' : (Fin Nr × Fin Nt → ℂ) → ℂ := fun z ↦
    let H := kroneckerDiagChannel α lamR lamT z; let Q := kroneckerLeftRes H t
    (t : ℂ) * (α : ℂ) * (A * Q * H * B * Hᴴ * Q).trace
  have h1_mem : MemLp f1 2 μ := memLp_const_mul_trace_leftRes_mul_leftRes hα ht lamR lamT D_R A
  have h2_mem : MemLp f2 2 μ := memLp_const_mul_trace_rightRes hα ht lamR lamT (B * D_T)
  have h3_mem : MemLp beta 2 μ := memLp_const_mul_trace_leftRes hα ht lamR lamT D_R
  have h4_mem : MemLp f4 2 μ := memLp_const_mul_trace_channel_quad hα ht lamR lamT A (B * D_T)
  have h4'_mem : MemLp f4' 2 μ := memLp_const_mul_trace_channel_quad hα ht lamR lamT A B
  have hscaled := congrArg (((t : ℂ) * (α : ℂ)) * ·)
    (integral_trace_XQYQHBH_eq hα ht hR hT (1 : Matrix (Fin Nr) (Fin Nr) ℂ) A b)
  dsimp only at hscaled
  rw [← integral_const_mul, ← integral_const_mul] at hscaled
  have hL : ∫ z, f4' z ∂μ = (t : ℂ) * ∫ z, f1 z * f2 z ∂μ - (t : ℂ) * ∫ z, beta z * f4 z ∂μ := by
    have hL1 : ∫ z, f4' z ∂μ = ∫ a, ((t : ℂ) * (α : ℂ)) *
        (1 * kroneckerLeftRes (kroneckerDiagChannel α lamR lamT a) t * A *
          kroneckerLeftRes (kroneckerDiagChannel α lamR lamT a) t *
          kroneckerDiagChannel α lamR lamT a * B *
          (kroneckerDiagChannel α lamR lamT a)ᴴ).trace ∂μ :=
      integral_congr_ae (Eventually.of_forall fun z ↦ by
        dsimp only [f4']; congr 1
        set H := kroneckerDiagChannel α lamR lamT z; set Q := kroneckerLeftRes H t
        rw [Matrix.one_mul, show Q * A * Q * H * B * Hᴴ = Q * (A * Q * H * B * Hᴴ) by
          simp only [Matrix.mul_assoc], Matrix.trace_mul_comm])
    have hR1 : ∫ a, ((t : ℂ) * (α : ℂ)) *
          ((D_R * 1 * kroneckerLeftRes (kroneckerDiagChannel α lamR lamT a) t * A *
              kroneckerLeftRes (kroneckerDiagChannel α lamR lamT a) t).trace *
            ((α : ℂ) * (B * D_T * kroneckerRightRes (kroneckerDiagChannel α lamR lamT a) t).trace) -
          ((α : ℂ) * (D_R * 1 * kroneckerLeftRes (kroneckerDiagChannel α lamR lamT a) t).trace) *
            ((t : ℂ) * (A * kroneckerLeftRes (kroneckerDiagChannel α lamR lamT a) t *
              kroneckerDiagChannel α lamR lamT a * (B * D_T) *
              (kroneckerDiagChannel α lamR lamT a)ᴴ *
              kroneckerLeftRes (kroneckerDiagChannel α lamR lamT a) t).trace)) ∂μ =
        ∫ z, ((t : ℂ) * (f1 z * f2 z) - (t : ℂ) * (beta z * f4 z)) ∂μ :=
      integral_congr_ae (Eventually.of_forall fun z ↦ by
        simp only [f1, f2, f4, beta, Matrix.mul_one]; ring)
    rw [hL1, hscaled, hR1, integral_sub ((integrable_mul' h1_mem h2_mem).const_mul _)
      ((integrable_mul' h3_mem h4_mem).const_mul _), integral_const_mul, integral_const_mul]
  have hsplit_lhs : ∫ z, let H := kroneckerDiagChannel α lamR lamT z; let Q := kroneckerLeftRes H t
      (t : ℂ) * (α : ℂ) *
        (A * Q * H * (B * (1 + ((t * betaBar.re : ℝ) : ℂ) • D_T)) * Hᴴ * Q).trace ∂μ =
      (∫ z, f4' z ∂μ) + (t : ℂ) * betaBar * ∫ z, f4 z ∂μ := by
    have hpt : ∀ z, let H := kroneckerDiagChannel α lamR lamT z; let Q := kroneckerLeftRes H t
        (t : ℂ) * (α : ℂ) *
          (A * Q * H * (B * (1 + ((t * betaBar.re : ℝ) : ℂ) • D_T)) * Hᴴ * Q).trace =
        f4' z + ((t : ℂ) * betaBar) * f4 z := fun z ↦ by
      dsimp only [f4', f4]
      rw [show ((t * betaBar.re : ℝ) : ℂ) = (t : ℂ) * betaBar by push_cast; rw [← hbeta_real],
        Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, Matrix.mul_add, Matrix.add_mul,
        Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul,
        Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]; ring
    simp_rw [hpt]
    rw [integral_add (h4'_mem.integrable one_le_two) ((h4_mem.integrable one_le_two).const_mul _),
      integral_const_mul ((t : ℂ) * betaBar)]
  have hcov : ∫ z, (beta z - betaBar) * f4 z ∂μ =
      (∫ z, beta z * f4 z ∂μ) - betaBar * ∫ z, f4 z ∂μ := by
    rw [show (fun z ↦ (beta z - betaBar) * f4 z) = fun z ↦ beta z * f4 z - betaBar * f4 z from
        funext fun z ↦ sub_mul _ _ _,
      integral_sub (integrable_mul' h3_mem h4_mem) ((h4_mem.integrable one_le_two).const_mul _),
      integral_const_mul]
  change _ = (t : ℂ) * ∫ z, f1 z * f2 z ∂μ - (t : ℂ) * ∫ z, (beta z - betaBar) * f4 z ∂μ
  rw [hsplit_lhs, hcov, hL]; ring

/-- **Exact complex Gaussian IBP identity for bilinear resolvent traces**:
for any `M A : Matrix (Fin Nr) (Fin Nr) ℂ` and `R₁ = kroneckerResolventR D_R (t * betaTBar.re)`,
`𝔼[α tr(M Q A Q)] = 𝔼[α tr(M R₁ A Q)] + t 𝔼[(α tr(D_R R₁ A Q)) (t α tr(M Q H D_T Hᴴ Q))] -
t 𝔼[(β̃ - betaTBar) (α tr(M Q D_R R₁ A Q))]`. -/
theorem integral_trace_mul_kroneckerLeftRes_mul_kroneckerLeftRes_eq
    {Nr Nt : ℕ} {α t : ℝ} {lamR : Fin Nr → ℝ} {lamT : Fin Nt → ℝ}
    (hα : 0 ≤ α) (ht : 0 ≤ t) (hR : ∀ i, 0 ≤ lamR i) (hT : ∀ j, 0 ≤ lamT j)
    (M A : Matrix (Fin Nr) (Fin Nr) ℂ) :
    let μ := properComplexGaussianMeasure (0 : Fin Nr × Fin Nt → ℂ) 1
    let D_R := Matrix.diagonal (fun i ↦ (lamR i : ℂ))
    let D_T := Matrix.diagonal (fun j ↦ (lamT j : ℂ))
    let betaT := fun z ↦
      (α : ℂ) * (D_T * kroneckerRightRes (kroneckerDiagChannel α lamR lamT z) t).trace
    let betaTBar := ∫ y, betaT y ∂μ
    let R₁ := kroneckerResolventR D_R (t * betaTBar.re)
    ∫ z, let Q := kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t
      (α : ℂ) * (M * Q * A * Q).trace ∂μ =
      ∫ z, let Q := kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t
        (α : ℂ) * (M * R₁ * A * Q).trace ∂μ +
      (t : ℂ) * ∫ z, let H := kroneckerDiagChannel α lamR lamT z; let Q := kroneckerLeftRes H t
        ((α : ℂ) * (D_R * R₁ * A * Q).trace) *
          ((t : ℂ) * (α : ℂ) * (M * Q * H * D_T * Hᴴ * Q).trace) ∂μ -
      (t : ℂ) * ∫ z, let Q := kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t
        (betaT z - betaTBar) * ((α : ℂ) * (M * Q * D_R * R₁ * A * Q).trace) ∂μ := by
  intro μ D_R D_T betaT betaTBar R₁
  obtain ⟨hbetaT_real, hbetaT_nn, _⟩ := integral_betaT_props (lamR := lamR) hα ht hT
    (fun j ↦ Finset.single_le_sum (fun k _ ↦ hT k) (Finset.mem_univ j))
  have hR₁_inv : (1 + ((t : ℂ) * betaTBar) • D_R) * R₁ = 1 := by
    have hinv : (1 + ((t * betaTBar.re : ℝ) : ℂ) • D_R) * R₁ = 1 := by
      dsimp only [R₁]; rw [kroneckerResolventR_def]
      exact Matrix.mul_nonsing_inv _
        (isUnit_det_one_add_smul_of_posSemidef (posSemidef_diagonal_ofReal hR)
          (mul_nonneg ht hbetaT_nn))
    rwa [show ((t * betaTBar.re : ℝ) : ℂ) = (t : ℂ) * betaTBar by
      push_cast; rw [← hbetaT_real]] at hinv
  set f1 : (Fin Nr × Fin Nt → ℂ) → ℂ := fun z ↦
    (α : ℂ) * (M * R₁ * A * kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t).trace
  set f2 : (Fin Nr × Fin Nt → ℂ) → ℂ := fun z ↦
    let Q := kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t
    (α : ℂ) * (M * Q * A * Q).trace
  set f3 : (Fin Nr × Fin Nt → ℂ) → ℂ := fun z ↦
    let Q := kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t
    (α : ℂ) * (M * Q * D_R * R₁ * A * Q).trace
  set f5 : (Fin Nr × Fin Nt → ℂ) → ℂ := fun z ↦
    (α : ℂ) * (D_R * R₁ * A * kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t).trace
  set f6 : (Fin Nr × Fin Nt → ℂ) → ℂ := fun z ↦
    let H := kroneckerDiagChannel α lamR lamT z; let Q := kroneckerLeftRes H t
    (t : ℂ) * (α : ℂ) * (M * Q * H * D_T * Hᴴ * Q).trace
  set fHH : (Fin Nr × Fin Nt → ℂ) → ℂ := fun z ↦
    let H := kroneckerDiagChannel α lamR lamT z; let Q := kroneckerLeftRes H t
    (R₁ * A * Q * M * Q * H * Matrix.diagonal (fun _ : Fin Nt ↦ (1 : ℂ)) * Hᴴ).trace
  have h1_mem : MemLp f1 2 μ := memLp_const_mul_trace_leftRes hα ht lamR lamT (M * R₁ * A)
  have h2_mem : MemLp f2 2 μ := memLp_const_mul_trace_leftRes_mul_leftRes hα ht lamR lamT M A
  have h3_mem : MemLp f3 2 μ := by
    have h := memLp_const_mul_trace_leftRes_mul_leftRes hα ht lamR lamT M (D_R * R₁ * A)
    simpa only [f3, Matrix.mul_assoc] using h
  have h4_mem : MemLp betaT 2 μ := memLp_const_mul_trace_rightRes hα ht lamR lamT D_T
  have h5_mem : MemLp f5 2 μ := memLp_const_mul_trace_leftRes hα ht lamR lamT (D_R * R₁ * A)
  have h6_mem : MemLp f6 2 μ := memLp_const_mul_trace_channel_quad hα ht lamR lamT M D_T
  have hint_HH : Integrable fHH μ := by
    rw [show fHH = fun z ↦ ∑ i : Fin Nr, ∑ j : Fin Nt,
          (R₁ * A * kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t * M *
            kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t *
            kroneckerDiagChannel α lamR lamT z) i j *
            star (kroneckerDiagChannel α lamR lamT z i j) from funext fun z ↦ by
      dsimp only [fHH]; rw [Matrix.diagonal_one, Matrix.mul_one, Matrix.trace]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Matrix.diag_apply, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [Matrix.conjTranspose_apply]]
    exact integrable_sum' _ fun i _ ↦ integrable_sum' _ fun j _ ↦
      integrable_XQYQH_mul_star_H ht lamR lamT (R₁ * A) M i i j
  have hpt : ∀ z, f1 z - f2 z =
      ((t : ℂ) * (α : ℂ)) * fHH z - ((t : ℂ) * betaTBar) * f3 z := fun z ↦ by
    dsimp only [f1, f2, f3, fHH]
    set H := kroneckerDiagChannel α lamR lamT z; set Q := kroneckerLeftRes H t
    have h1 : M * R₁ * A * Q = M * Q * R₁ * A * Q + (t : ℂ) • (M * Q * H * Hᴴ * R₁ * A * Q) := by
      calc M * R₁ * A * Q = M * (Q * (1 + (t : ℂ) • (H * Hᴴ))) * R₁ * A * Q := by
            rw [kroneckerLeftRes_mul_one_add_smul H ht, Matrix.mul_one]
        _ = _ := by
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.mul_smul,
              Matrix.smul_mul, Matrix.mul_assoc]
    have h2 : M * Q * A * Q =
        M * Q * R₁ * A * Q + ((t : ℂ) * betaTBar) • (M * Q * D_R * R₁ * A * Q) := by
      calc M * Q * A * Q = M * Q * ((1 + ((t : ℂ) * betaTBar) • D_R) * R₁) * A * Q := by
            rw [hR₁_inv, Matrix.mul_one]
        _ = _ := by
            simp only [Matrix.add_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_smul,
              Matrix.smul_mul, Matrix.mul_assoc]
    have htr := congrArg Matrix.trace (show M * R₁ * A * Q - M * Q * A * Q =
      (t : ℂ) • (M * Q * H * Hᴴ * R₁ * A * Q) -
        ((t : ℂ) * betaTBar) • (M * Q * D_R * R₁ * A * Q) by
        conv_lhs => arg 1; rw [h1]
        conv_lhs => arg 2; rw [h2]
        abel)
    simp only [Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul] at htr
    rw [← mul_sub, htr, Matrix.diagonal_one, Matrix.mul_one,
      show (M * Q * H * Hᴴ * R₁ * A * Q).trace = (R₁ * A * Q * M * Q * H * Hᴴ).trace by
        rw [show M * Q * H * Hᴴ * R₁ * A * Q = (M * Q * H * Hᴴ) * (R₁ * A * Q) by
          simp only [Matrix.mul_assoc], Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]]
    ring
  have hm := congrArg ((α : ℂ) * ·)
    (integral_trace_XQYQHBH_eq hα ht hR hT (R₁ * A) M (fun _ : Fin Nt ↦ (1 : ℂ)))
  dsimp only at hm
  have hm_eq : (α : ℂ) * ∫ z, fHH z ∂μ =
      (∫ z, betaT z * f3 z ∂μ) - ∫ z, f5 z * f6 z ∂μ := by
    have hR : ∫ a, (α : ℂ) * ((D_R * (R₁ * A) *
          kroneckerLeftRes (kroneckerDiagChannel α lamR lamT a) t * M *
          kroneckerLeftRes (kroneckerDiagChannel α lamR lamT a) t).trace *
        ((α : ℂ) * (Matrix.diagonal (fun _ : Fin Nt ↦ (1 : ℂ)) * D_T *
          kroneckerRightRes (kroneckerDiagChannel α lamR lamT a) t).trace) -
      ((α : ℂ) * (D_R * (R₁ * A) *
          kroneckerLeftRes (kroneckerDiagChannel α lamR lamT a) t).trace) *
        ((t : ℂ) * (M * kroneckerLeftRes (kroneckerDiagChannel α lamR lamT a) t *
          kroneckerDiagChannel α lamR lamT a *
          (Matrix.diagonal (fun _ : Fin Nt ↦ (1 : ℂ)) * D_T) *
          (kroneckerDiagChannel α lamR lamT a)ᴴ *
          kroneckerLeftRes (kroneckerDiagChannel α lamR lamT a) t).trace)) ∂μ =
        ∫ z, (betaT z * f3 z - f5 z * f6 z) ∂μ :=
      integral_congr_ae (Eventually.of_forall fun z ↦ by
        dsimp only [betaT, f3, f5, f6]
        set Q := kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t
        rw [show (D_R * (R₁ * A) * Q * M * Q).trace = (M * Q * D_R * R₁ * A * Q).trace by
            rw [show D_R * (R₁ * A) * Q * M * Q = (D_R * R₁ * A * Q) * (M * Q) by
              simp only [Matrix.mul_assoc], Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc],
          Matrix.diagonal_one, Matrix.one_mul]; simp only [Matrix.mul_assoc]; ring)
    rw [show (α : ℂ) * ∫ z, fHH z ∂μ = (α : ℂ) * ∫ z,
        ((R₁ * A * kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t * M *
          kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t *
          kroneckerDiagChannel α lamR lamT z * Matrix.diagonal (fun _ : Fin Nt ↦ (1 : ℂ))) *
          (kroneckerDiagChannel α lamR lamT z)ᴴ).trace ∂μ from rfl,
      hm, ← integral_const_mul, hR,
      integral_sub (integrable_mul' h4_mem h3_mem) (integrable_mul' h5_mem h6_mem)]
  have hint_eq := integral_congr_ae (μ := μ) (Eventually.of_forall hpt)
  rw [integral_sub (h1_mem.integrable one_le_two) (h2_mem.integrable one_le_two),
    integral_sub (hint_HH.const_mul _) ((h3_mem.integrable one_le_two).const_mul _),
    integral_const_mul ((t : ℂ) * (α : ℂ)), integral_const_mul ((t : ℂ) * betaTBar),
    mul_assoc (t : ℂ), hm_eq] at hint_eq
  have hcov : ∫ z, (betaT z - betaTBar) * f3 z ∂μ =
      (∫ z, betaT z * f3 z ∂μ) - betaTBar * ∫ z, f3 z ∂μ := by
    rw [show (fun z ↦ (betaT z - betaTBar) * f3 z) = fun z ↦ betaT z * f3 z - betaTBar * f3 z from
        funext fun z ↦ sub_mul _ _ _,
      integral_sub (integrable_mul' h4_mem h3_mem) ((h3_mem.integrable one_le_two).const_mul _),
      integral_const_mul]
  change ∫ z, f2 z ∂μ =
    (∫ z, f1 z ∂μ) + (t : ℂ) * ∫ z, f5 z * f6 z ∂μ - (t : ℂ) * ∫ z, (betaT z - betaTBar) * f3 z ∂μ
  rw [hcov]; linear_combination -hint_eq

end QuadraticIBP

end PaperLib.ProbabilityTheory
