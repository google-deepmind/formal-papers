module

public import PaperLib.Probability.Gaussian.ComplexCalculus
public import PaperLib.Probability.RandomMatrix.KroneckerCalculus
public import PaperLib.Probability.RandomMatrix.KroneckerExpectationBias
public import PaperLib.Probability.RandomMatrix.KroneckerGaussianIBP
public import PaperLib.Probability.RandomMatrix.KroneckerResolvent
public import TauCeti.Analysis.Matrix.L2OpNorm

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

/-!
# Characteristic-Function IBP Identities for Kronecker Channels

Transpose-conjugation symmetry of the diagonal Kronecker log-determinant mutual information,
dominated time differentiability and continuity of its expectation and centered characteristic
function, and exact complex Gaussian integration-by-parts (IBP) identities weighted by the
characteristic exponential. All results are proved under standard Lean axioms.

## Main results (in `PaperLib.ProbabilityTheory`)

*
:
  * `kroneckerDiagLogDetMI_swapConj`,
    `trace_channel_mul_conjTranspose_mul_kroneckerLeftRes_eq_ofReal`.
  * `hasDerivAt_integral_kroneckerDiagLogDetMI`,
    `continuousOn_integral_kroneckerDiagLogDetMI`,
    `hasDerivAt_integral_exp_kroneckerDiagLogDetMI`,
    `continuousOn_integral_exp_kroneckerDiagLogDetMI`.
  *
    `integral_exp_mul_trace_mul_kroneckerLeftRes_mul_channel_conjTranspose`,
    `integral_exp_mul_trace_channel_quad_eq`,
    `integral_exp_mul_trace_leftRes_eq`,
    `integral_exp_mul_trace_rightRes_eq`.

## References

* Anastasios Papazafeiropoulos, Pandelis Kourtessis, Dimitra I. Kaklamani, Iakovos S. Venieris,
  *Ergodic Mutual Information and Outage Probability for SIM-Assisted Holographic MIMO
  Communications*, arXiv:2510.20307 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.ProbabilityTheory

open scoped Matrix ComplexOrder ComplexConjugate Matrix.Norms.L2Operator Topology
open Filter MeasureTheory _root_.ProbabilityTheory TauCeti TauCeti.Probability

/-! ### Section 1: Transpose-conjugation symmetry and trace reality -/

section SymmetryAndReality

/-- Transpose-conjugation symmetry of `kroneckerDiagLogDetMI`: swapping `(lamR, lamT)` and
applying `z ↦ (p ↦ star (z (p.2, p.1)))` preserves the log-determinant mutual information. -/
theorem kroneckerDiagLogDetMI_swapConj {Nr Nt : ℕ} (t α : ℝ)
    (lamR : Fin Nr → ℝ) (lamT : Fin Nt → ℝ) (z : Fin Nr × Fin Nt → ℂ) :
    kroneckerDiagLogDetMI t α lamT lamR (fun p ↦ star (z (p.2, p.1))) =
      kroneckerDiagLogDetMI t α lamR lamT z := by
  rw [kroneckerDiagLogDetMI_def, kroneckerDiagLogDetMI_def, kroneckerDiagChannel_swapConj,
    Matrix.conjTranspose_conjTranspose]
  set H := kroneckerDiagChannel α lamR lamT z
  have hdet : (1 + (t : ℂ) • (Hᴴ * H)).det = (1 + (t : ℂ) • (H * Hᴴ)).det := by
    rw [show (t : ℂ) • (Hᴴ * H) = ((t : ℂ) • Hᴴ) * H by rw [Matrix.smul_mul],
      Matrix.det_one_add_mul_comm, Matrix.mul_smul]
  rw [hdet]

/-- The trace `tr(H * Hᴴ * Q)` is real for `0 ≤ t`, so its complex coercion equals itself. -/
theorem trace_channel_mul_conjTranspose_mul_kroneckerLeftRes_eq_ofReal {Nr Nt : ℕ}
    (H : Matrix (Fin Nr) (Fin Nt) ℂ) {t : ℝ} (ht : 0 ≤ t) :
    (((H * Hᴴ * kroneckerLeftRes H t).trace.re : ℝ) : ℂ) =
      (H * Hᴴ * kroneckerLeftRes H t).trace := by
  have hconj : star (H * Hᴴ * kroneckerLeftRes H t).trace =
      (H * Hᴴ * kroneckerLeftRes H t).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
      conjTranspose_kroneckerLeftRes H ht, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.trace_mul_comm]
  rw [Complex.star_def] at hconj
  exact Complex.conj_eq_iff_re.1 hconj

end SymmetryAndReality

/-! ### Section 2: Time differentiability and continuity -/

section TimeDifferentiability

private lemma integrable_finsetSum {Ω ι E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {μ : Measure Ω} (s : Finset ι) {f : ι → Ω → E} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  induction s using Finset.cons_induction with
  | empty => simp only [Finset.sum_empty]; exact integrable_zero Ω E μ
  | cons a s _ ih =>
    simp_rw [Finset.sum_cons]
    exact (hf a (Finset.mem_cons_self a s)).add (ih fun b hb ↦ hf b (Finset.mem_cons_of_mem hb))

private lemma integral_finsetSum {Ω ι E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : Measure Ω} (s : Finset ι) {f : ι → Ω → E}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih =>
    simp_rw [Finset.sum_cons]
    rw [integral_add (hf a (Finset.mem_cons_self a s))
      (integrable_finsetSum s fun b hb ↦ hf b (Finset.mem_cons_of_mem hb)),
      ih fun b hb ↦ hf b (Finset.mem_cons_of_mem hb)]

private lemma integrable_trace_channel_quad_re {Nr Nt : ℕ} (α : ℝ)
    (lamR : Fin Nr → ℝ) (lamT : Fin Nt → ℝ) :
    Integrable (fun z ↦ (kroneckerDiagChannel α lamR lamT z *
      (kroneckerDiagChannel α lamR lamT z)ᴴ).trace.re)
      (properComplexGaussianMeasure (0 : Fin Nr × Fin Nt → ℂ) 1) := by
  rw [show (fun z ↦ (kroneckerDiagChannel α lamR lamT z *
      (kroneckerDiagChannel α lamR lamT z)ᴴ).trace.re) =
      fun z ↦ ∑ i : Fin Nr, ∑ j : Fin Nt,
        (Real.sqrt (α * lamR i * lamT j)) ^ 2 * ‖z (i, j)‖ ^ 2 from funext fun z ↦ by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.re_sum, kroneckerDiagChannel_apply, star_mul', Complex.star_def,
      Complex.conj_ofReal]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hz : z (i, j) * (starRingEnd ℂ) (z (i, j)) = ((‖z (i, j)‖ : ℂ) ^ 2) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    have hmul : ((Real.sqrt (α * lamR i * lamT j) : ℝ) : ℂ) * z (i, j) *
        (((Real.sqrt (α * lamR i * lamT j) : ℝ) : ℂ) * (starRingEnd ℂ) (z (i, j))) =
        (((Real.sqrt (α * lamR i * lamT j)) ^ 2 * ‖z (i, j)‖ ^ 2 : ℝ) : ℂ) := by
      push_cast; linear_combination ((Real.sqrt (α * lamR i * lamT j) : ℝ) : ℂ) ^ 2 * hz
    rw [hmul, Complex.ofReal_re]]
  refine integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ Integrable.const_mul ?_ _
  simpa only [Pi.zero_apply, sub_zero] using
    integrable_norm_sq_sub_eval_properComplexGaussianMeasure
      (0 : Fin Nr × Fin Nt → ℂ) (1 : Matrix (Fin Nr × Fin Nt) (Fin Nr × Fin Nt) ℂ) (i, j)

private lemma norm_trace_channel_quad_leftRes_re_le {Nr Nt : ℕ}
    (H : Matrix (Fin Nr) (Fin Nt) ℂ) {s : ℝ} (hs : 0 ≤ s) :
    ‖(H * Hᴴ * kroneckerLeftRes H s).trace.re‖ ≤ (H * Hᴴ).trace.re := by
  have hPSD := Matrix.posSemidef_self_mul_conjTranspose H
  have hval : (H * Hᴴ * kroneckerLeftRes H s).trace.re =
      ∑ i : Fin Nr, hPSD.isHermitian.eigenvalues i / (1 + s * hPSD.isHermitian.eigenvalues i) := by
    rw [kroneckerLeftRes_eq_kroneckerResolventR]; exact trace_mul_kroneckerResolventR_re hPSD hs
  rw [hval, Real.norm_of_nonneg (Finset.sum_nonneg fun i _ ↦
    div_nonneg (hPSD.eigenvalues_nonneg i) (by nlinarith [hPSD.eigenvalues_nonneg i]))]
  calc ∑ i : Fin Nr, hPSD.isHermitian.eigenvalues i / (1 + s * hPSD.isHermitian.eigenvalues i)
      ≤ ∑ i : Fin Nr, hPSD.isHermitian.eigenvalues i := Finset.sum_le_sum fun i _ ↦
        div_le_self (hPSD.eigenvalues_nonneg i) (by nlinarith [hPSD.eigenvalues_nonneg i])
    _ = (H * Hᴴ).trace.re := (trace_re_eq_sum_eigenvalues hPSD).symm

private lemma kroneckerDiagLogDetMI_le_mul_trace {Nr Nt : ℕ} {s : ℝ} (hs : 0 ≤ s)
    (α : ℝ) (lamR : Fin Nr → ℝ) (lamT : Fin Nt → ℝ) (z : Fin Nr × Fin Nt → ℂ) :
    kroneckerDiagLogDetMI s α lamR lamT z ≤
      s * (kroneckerDiagChannel α lamR lamT z *
        (kroneckerDiagChannel α lamR lamT z)ᴴ).trace.re := by
  set H := kroneckerDiagChannel α lamR lamT z
  have hPSD := Matrix.posSemidef_self_mul_conjTranspose H
  calc kroneckerDiagLogDetMI s α lamR lamT z
      = ∑ i : Fin Nr, Real.log (1 + s * hPSD.isHermitian.eigenvalues i) := by
        rw [kroneckerDiagLogDetMI_def, log_det_one_add_smul_re hPSD hs]
    _ ≤ ∑ i : Fin Nr, s * hPSD.isHermitian.eigenvalues i := Finset.sum_le_sum fun i _ ↦ by
        have := hPSD.eigenvalues_nonneg i
        linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + s * hPSD.isHermitian.eigenvalues i by
          nlinarith)]
    _ = s * (H * Hᴴ).trace.re := by rw [← Finset.mul_sum, ← trace_re_eq_sum_eigenvalues hPSD]

private lemma norm_exp_I_mul_real (u x : ℝ) :
    ‖Complex.exp (Complex.I * (u : ℂ) * (x : ℂ))‖ = 1 := by
  rw [show Complex.I * (u : ℂ) * (x : ℂ) = ((u * x : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I (u * x)

private lemma integrable_trace_channel_quad_leftRes_re {Nr Nt : ℕ} {s : ℝ} (hs : 0 ≤ s)
    (α : ℝ) (lamR : Fin Nr → ℝ) (lamT : Fin Nt → ℝ) :
    Integrable (fun z ↦ (kroneckerDiagChannel α lamR lamT z *
      (kroneckerDiagChannel α lamR lamT z)ᴴ *
      kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) s).trace.re)
      (properComplexGaussianMeasure (0 : Fin Nr × Fin Nt → ℂ) 1) := by
  have hint : Integrable (fun z ↦ ((1 : Matrix (Fin Nr) (Fin Nr) ℂ) *
      kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) s *
      kroneckerDiagChannel α lamR lamT z * (kroneckerDiagChannel α lamR lamT z)ᴴ).trace)
      (properComplexGaussianMeasure (0 : Fin Nr × Fin Nt → ℂ) 1) :=
    integrable_trace_mul_leftRes_channel_quad hs 1
  have heq : (fun z ↦ (kroneckerDiagChannel α lamR lamT z *
      (kroneckerDiagChannel α lamR lamT z)ᴴ *
      kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) s).trace.re) =
      fun z ↦ (((1 : Matrix (Fin Nr) (Fin Nr) ℂ) *
        kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) s *
        kroneckerDiagChannel α lamR lamT z *
        (kroneckerDiagChannel α lamR lamT z)ᴴ).trace).re := funext fun z ↦ by
    congr 1; rw [Matrix.one_mul, Matrix.mul_assoc _ (kroneckerDiagChannel _ _ _ z),
      Matrix.trace_mul_comm (kroneckerLeftRes _ s)]
  rw [heq]; exact Complex.reCLM.integrable_comp hint

/-- **Time differentiability of expected mutual information**: for `t > 0`,
`d/dt 𝔼[kroneckerDiagLogDetMI t α lamR lamT] = 𝔼[Re tr(H Hᴴ Q(t))]`. -/
theorem hasDerivAt_integral_kroneckerDiagLogDetMI {Nr Nt : ℕ} {t α : ℝ}
    (ht : 0 < t) (lamR : Fin Nr → ℝ) (lamT : Fin Nt → ℝ) :
    let μ := properComplexGaussianMeasure (0 : Fin Nr × Fin Nt → ℂ) 1
    HasDerivAt (fun s ↦ ∫ z, kroneckerDiagLogDetMI s α lamR lamT z ∂μ)
      (∫ z, (kroneckerDiagChannel α lamR lamT z * (kroneckerDiagChannel α lamR lamT z)ᴴ *
        kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t).trace.re ∂μ) t := by
  intro μ
  let F : ℝ → (Fin Nr × Fin Nt → ℂ) → ℝ := fun s z ↦ kroneckerDiagLogDetMI s α lamR lamT z
  let F' : ℝ → (Fin Nr × Fin Nt → ℂ) → ℝ := fun s z ↦
    (kroneckerDiagChannel α lamR lamT z * (kroneckerDiagChannel α lamR lamT z)ᴴ *
      kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) s).trace.re
  let bound : (Fin Nr × Fin Nt → ℂ) → ℝ := fun z ↦
    (kroneckerDiagChannel α lamR lamT z * (kroneckerDiagChannel α lamR lamT z)ᴴ).trace.re
  have hmem : Set.Ioi (0 : ℝ) ∈ 𝓝 t := Ioi_mem_nhds ht
  have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    (F := F) (F' := F') (bound := bound) hmem
    (Filter.eventually_of_mem hmem fun s hs ↦
      (contDiff_kroneckerDiagLogDetMI α lamR lamT hs.le).continuous.aestronglyMeasurable)
    (integrable_kroneckerDiagLogDetMI ht.le α lamR lamT)
    (integrable_trace_channel_quad_leftRes_re ht.le α lamR lamT).aestronglyMeasurable
    (Eventually.of_forall fun z s hs ↦ norm_trace_channel_quad_leftRes_re_le _ hs.le)
    (integrable_trace_channel_quad_re α lamR lamT)
    (Eventually.of_forall fun z s hs ↦ by
      simpa only [F, kroneckerDiagLogDetMI_def] using
        hasDerivAt_log_det_one_add_smul_re (kroneckerDiagChannel α lamR lamT z) hs.le)
  exact hres.2

/-- **Time continuity of expected mutual information** on `[0, ρ]`. -/
theorem continuousOn_integral_kroneckerDiagLogDetMI {Nr Nt : ℕ} {ρ α : ℝ}
    (lamR : Fin Nr → ℝ) (lamT : Fin Nt → ℝ) :
    let μ := properComplexGaussianMeasure (0 : Fin Nr × Fin Nt → ℂ) 1
    ContinuousOn (fun s ↦ ∫ z, kroneckerDiagLogDetMI s α lamR lamT z ∂μ) (Set.Icc 0 ρ) := by
  intro μ
  let bound : (Fin Nr × Fin Nt → ℂ) → ℝ := fun z ↦
    ρ * (kroneckerDiagChannel α lamR lamT z * (kroneckerDiagChannel α lamR lamT z)ᴴ).trace.re
  refine continuousOn_of_dominated (bound := bound)
    (fun s hs ↦ (contDiff_kroneckerDiagLogDetMI α lamR lamT hs.1).continuous.aestronglyMeasurable)
    (fun s hs ↦ Eventually.of_forall fun z ↦ ?_)
    ((integrable_trace_channel_quad_re α lamR lamT).const_mul ρ)
    (Eventually.of_forall fun z s hs ↦ ?_)
  · rw [Real.norm_of_nonneg (kroneckerDiagLogDetMI_nonneg hs.1 α lamR lamT z)]
    have htr_nn : 0 ≤ (kroneckerDiagChannel α lamR lamT z *
        (kroneckerDiagChannel α lamR lamT z)ᴴ).trace.re := by
      have hPSD := Matrix.posSemidef_self_mul_conjTranspose (kroneckerDiagChannel α lamR lamT z)
      rw [trace_re_eq_sum_eigenvalues hPSD]
      exact Finset.sum_nonneg fun i _ ↦ hPSD.eigenvalues_nonneg i
    exact (kroneckerDiagLogDetMI_le_mul_trace hs.1 α lamR lamT z).trans
      (mul_le_mul_of_nonneg_right hs.2 htr_nn)
  · have hd := hasDerivAt_log_det_one_add_smul_re (kroneckerDiagChannel α lamR lamT z) hs.1
    exact (show ContinuousAt (fun r ↦ kroneckerDiagLogDetMI r α lamR lamT z) s by
      simpa only [kroneckerDiagLogDetMI_def] using hd.continuousAt).continuousWithinAt

/-- **Time differentiability of the centered characteristic function**: for `t > 0` and `u : ℝ`,
`Ψ'(t) = i u (𝔼[e_t(z) Re tr(H Hᴴ Q(t))] - Ψ(t) 𝔼[Re tr(H Hᴴ Q(t))])`. -/
theorem hasDerivAt_integral_exp_kroneckerDiagLogDetMI {Nr Nt : ℕ} {t α : ℝ}
    (ht : 0 < t) (lamR : Fin Nr → ℝ) (lamT : Fin Nt → ℝ) (u : ℝ) :
    let μ := properComplexGaussianMeasure (0 : Fin Nr × Fin Nt → ℂ) 1
    let m := fun s ↦ ∫ y, kroneckerDiagLogDetMI s α lamR lamT y ∂μ
    let e := fun s z ↦ Complex.exp
      (Complex.I * (u : ℂ) * ((kroneckerDiagLogDetMI s α lamR lamT z - m s : ℝ) : ℂ))
    let Ψ := fun s ↦ ∫ z, e s z ∂μ
    HasDerivAt Ψ
      (Complex.I * (u : ℂ) *
        ((∫ z, e t z *
          (((kroneckerDiagChannel α lamR lamT z * (kroneckerDiagChannel α lamR lamT z)ᴴ *
            kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t).trace.re : ℝ) : ℂ) ∂μ) -
        Ψ t * ((∫ z, (kroneckerDiagChannel α lamR lamT z * (kroneckerDiagChannel α lamR lamT z)ᴴ *
          kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t).trace.re ∂μ : ℝ) : ℂ))) t := by
  intro μ m e Ψ
  let g : ℝ → (Fin Nr × Fin Nt → ℂ) → ℝ := fun s z ↦
    (kroneckerDiagChannel α lamR lamT z * (kroneckerDiagChannel α lamR lamT z)ᴴ *
      kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) s).trace.re
  let m' : ℝ → ℝ := fun s ↦ ∫ y, g s y ∂μ
  let F' : ℝ → (Fin Nr × Fin Nt → ℂ) → ℂ := fun s z ↦
    e s z * (Complex.I * (u : ℂ) * ((g s z - m' s : ℝ) : ℂ))
  let trQuad : (Fin Nr × Fin Nt → ℂ) → ℝ := fun z ↦
    (kroneckerDiagChannel α lamR lamT z * (kroneckerDiagChannel α lamR lamT z)ᴴ).trace.re
  let bound : (Fin Nr × Fin Nt → ℂ) → ℝ := fun z ↦ |u| * (trQuad z + ∫ y, trQuad y ∂μ)
  have htrQuad_int : Integrable trQuad μ := integrable_trace_channel_quad_re α lamR lamT
  have hmem : Set.Ioi (0 : ℝ) ∈ 𝓝 t := Ioi_mem_nhds ht
  have he_int : ∀ s : ℝ, 0 ≤ s → Integrable (e s) μ := fun s hs ↦
    (MemLp.of_bound
      (contDiff_exp_kroneckerDiagLogDetMI α lamR lamT hs u (m s)).continuous.aestronglyMeasurable
      1 (Eventually.of_forall fun z ↦ (norm_exp_I_mul_real u _).le)).integrable one_le_two
  have heg_int : Integrable (fun z ↦ e t z * ((g t z : ℝ) : ℂ)) μ := by
    have hg_int := integrable_trace_channel_quad_leftRes_re ht.le α lamR lamT
    refine hg_int.norm.mono'
      ((contDiff_exp_kroneckerDiagLogDetMI α lamR lamT ht.le u
          (m t)).continuous.aestronglyMeasurable.mul
        (Complex.ofRealCLM.continuous.comp_aestronglyMeasurable hg_int.aestronglyMeasurable))
      (Eventually.of_forall fun z ↦ ?_)
    rw [norm_mul, norm_exp_I_mul_real, one_mul, Complex.norm_real]
  have hF'_meas : AEStronglyMeasurable (F' t) μ := by
    have h1 : Integrable (fun z ↦ e t z * (Complex.I * (u : ℂ) * ((g t z : ℝ) : ℂ))) μ := by
      have : (fun z ↦ e t z * (Complex.I * (u : ℂ) * ((g t z : ℝ) : ℂ))) =
          fun z ↦ (Complex.I * (u : ℂ)) * (e t z * ((g t z : ℝ) : ℂ)) := funext fun _ ↦ by ring
      rw [this]; exact heg_int.const_mul _
    have h2 : Integrable (fun z ↦ e t z * (Complex.I * (u : ℂ) * ((m' t : ℝ) : ℂ))) μ :=
      (he_int t ht.le).mul_const _
    have hrew : F' t = fun z ↦ e t z * (Complex.I * (u : ℂ) * ((g t z : ℝ) : ℂ)) -
        e t z * (Complex.I * (u : ℂ) * ((m' t : ℝ) : ℂ)) := funext fun z ↦ by
      simp only [F', Complex.ofReal_sub]; ring
    rw [hrew]; exact (h1.sub h2).aestronglyMeasurable
  have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    (F := e) (F' := F') (bound := bound) hmem
    (Filter.eventually_of_mem hmem fun s hs ↦ (he_int s hs.le).aestronglyMeasurable)
    (he_int t ht.le) hF'_meas
    (Eventually.of_forall fun z s hs ↦ by
      simp only [F', bound, norm_mul, one_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs]
      rw [norm_exp_I_mul_real, one_mul]
      have h1 : |g s z| ≤ trQuad z := by
        simpa only [Real.norm_eq_abs] using norm_trace_channel_quad_leftRes_re_le _ hs.le
      have h2 : |m' s| ≤ ∫ y, trQuad y ∂μ := by
        have hle := norm_integral_le_integral_norm (μ := μ) (g s)
        rw [Real.norm_eq_abs] at hle
        exact hle.trans (integral_mono
          (integrable_trace_channel_quad_leftRes_re hs.le α lamR lamT).norm
          htrQuad_int fun y ↦ norm_trace_channel_quad_leftRes_re_le _ hs.le)
      have htri : |g s z - m' s| ≤ trQuad z + ∫ y, trQuad y ∂μ :=
        (abs_sub _ _).trans (add_le_add h1 h2)
      exact mul_le_mul_of_nonneg_left htri (abs_nonneg u))
    ((htrQuad_int.add (integrable_const _)).const_mul |u|)
    (Eventually.of_forall fun z s hs ↦ by
      have hI : HasDerivAt (fun r ↦ kroneckerDiagLogDetMI r α lamR lamT z) (g s z) s := by
        simpa only [kroneckerDiagLogDetMI_def] using
          hasDerivAt_log_det_one_add_smul_re (kroneckerDiagChannel α lamR lamT z) hs.le
      have hm : HasDerivAt m (m' s) s := hasDerivAt_integral_kroneckerDiagLogDetMI hs lamR lamT
      have hsub : HasDerivAt (fun r ↦ ((kroneckerDiagLogDetMI r α lamR lamT z - m r : ℝ) : ℂ))
          ((g s z - m' s : ℝ) : ℂ) s := (hI.sub hm).ofReal_comp
      have hmul : HasDerivAt (fun r ↦ Complex.I * (u : ℂ) *
            ((kroneckerDiagLogDetMI r α lamR lamT z - m r : ℝ) : ℂ))
          (Complex.I * (u : ℂ) * ((g s z - m' s : ℝ) : ℂ)) s := hsub.const_mul _
      simpa only [F', e] using hmul.cexp)
  have hint_eq : ∫ z, F' t z ∂μ = Complex.I * (u : ℂ) *
      ((∫ z, e t z * ((g t z : ℝ) : ℂ) ∂μ) - Ψ t * ((m' t : ℝ) : ℂ)) := by
    rw [show F' t = fun z ↦ (Complex.I * (u : ℂ)) * (e t z * ((g t z : ℝ) : ℂ) -
          e t z * ((m' t : ℝ) : ℂ)) from funext fun z ↦ by
        simp only [F', Complex.ofReal_sub]; ring,
      integral_const_mul, integral_sub heg_int ((he_int t ht.le).mul_const _), integral_mul_const]
  exact hint_eq ▸ hres.2

/-- **Time continuity of the centered characteristic function** on `[0, ρ]`. -/
theorem continuousOn_integral_exp_kroneckerDiagLogDetMI {Nr Nt : ℕ} {ρ α : ℝ}
    (lamR : Fin Nr → ℝ) (lamT : Fin Nt → ℝ) (u : ℝ) :
    let μ := properComplexGaussianMeasure (0 : Fin Nr × Fin Nt → ℂ) 1
    let m := fun s ↦ ∫ y, kroneckerDiagLogDetMI s α lamR lamT y ∂μ
    ContinuousOn (fun s ↦ ∫ z, Complex.exp
      (Complex.I * (u : ℂ) * ((kroneckerDiagLogDetMI s α lamR lamT z - m s : ℝ) : ℂ)) ∂μ)
      (Set.Icc 0 ρ) := by
  intro μ m
  have hm_cont : ContinuousOn m (Set.Icc 0 ρ) :=
    continuousOn_integral_kroneckerDiagLogDetMI lamR lamT
  refine continuousOn_of_dominated (bound := fun _ ↦ (1 : ℝ))
    (fun s hs ↦
      (contDiff_exp_kroneckerDiagLogDetMI α lamR lamT hs.1 u (m s)).continuous.aestronglyMeasurable)
    (fun _ _ ↦ Eventually.of_forall fun z ↦ (norm_exp_I_mul_real u _).le)
    (integrable_const (1 : ℝ))
    (Eventually.of_forall fun z s hs ↦ ?_)
  have hI_cont : ContinuousWithinAt (fun r ↦ kroneckerDiagLogDetMI r α lamR lamT z)
      (Set.Icc 0 ρ) s := by
    have hd := hasDerivAt_log_det_one_add_smul_re (kroneckerDiagChannel α lamR lamT z) hs.1
    exact (show ContinuousAt (fun r ↦ kroneckerDiagLogDetMI r α lamR lamT z) s by
      simpa only [kroneckerDiagLogDetMI_def] using hd.continuousAt).continuousWithinAt
  exact ((continuousWithinAt_const.mul
    (Complex.continuous_ofReal.continuousAt.comp_continuousWithinAt
      (hI_cont.sub (hm_cont s hs))))).cexp

end TimeDifferentiability

/-! ### Section 3: Exact characteristic-function complex Gaussian IBP identities -/

section CharFunIBP

open Matrix (diagonal)

private lemma properComplexGaussian_one_smul {ι : Type*} [Fintype ι] [DecidableEq ι] :
    properComplexGaussianMeasure (0 : ι → ℂ) ((((1 : NNReal) : ℝ) : ℂ) • 1) =
      properComplexGaussianMeasure (0 : ι → ℂ) 1 := by simp

private lemma wirtingerDeriv_mul_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f g : E → ℂ} {z : E} (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) (v : E) :
    wirtingerDeriv (fun w ↦ f w * g w) z v =
      wirtingerDeriv f z v * g z + f z * wirtingerDeriv g z v := by
  have hfg : fderiv ℝ (fun w ↦ f w * g w) z =
      f z • fderiv ℝ g z + g z • fderiv ℝ f z := by
    have h := (hf.hasFDerivAt.mul hg.hasFDerivAt).fderiv
    exact h
  simp only [wirtingerDeriv_apply, hfg, add_apply, smul_apply, smul_eq_mul]
  ring

private lemma conjWirtingerDeriv_mul_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f g : E → ℂ} {z : E} (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) (v : E) :
    conjWirtingerDeriv (fun w ↦ f w * g w) z v =
      conjWirtingerDeriv f z v * g z + f z * conjWirtingerDeriv g z v := by
  have hfg : fderiv ℝ (fun w ↦ f w * g w) z =
      f z • fderiv ℝ g z + g z • fderiv ℝ f z := (hf.hasFDerivAt.mul hg.hasFDerivAt).fderiv
  simp only [conjWirtingerDeriv_apply, hfg, add_apply, smul_apply, smul_eq_mul]
  ring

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

private lemma memLp_kroneckerLeftRes_mul_channel_apply {Nr Nt : ℕ} {α t : ℝ}
    {lamR : Fin Nr → ℝ} {lamT : Fin Nt → ℝ} (ht : 0 ≤ t) (a : Fin Nr) (k : Fin Nt) :
    MemLp (fun z : Fin Nr × Fin Nt → ℂ ↦
        (kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t *
          kroneckerDiagChannel α lamR lamT z) a k) 2
      (properComplexGaussianMeasure (0 : Fin Nr × Fin Nt → ℂ) 1) := by
  let μ := properComplexGaussianMeasure (0 : Fin Nr × Fin Nt → ℂ) 1
  have hcont := (contDiff_kroneckerLeftRes_mul_apply α lamR lamT ht a k).continuous
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp only [kroneckerLeftRes_zero, Matrix.one_mul, kroneckerDiagChannel_apply]
    exact (memLp_apply_properComplexGaussianMeasure 0 1 (a, k) 2 (by simp)).const_mul _
  · refine MemLp.of_bound hcont.aestronglyMeasurable (1 / (2 * Real.sqrt t))
      (Eventually.of_forall fun z ↦ ?_)
    have h1 := (Matrix.norm_apply_le_l2_opNorm
      ((Real.sqrt t : ℂ) • (kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t *
        kroneckerDiagChannel α lamR lamT z)) a k).trans
      (norm_sqrt_smul_kroneckerLeftRes_mul_le _ ht)
    rw [Matrix.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg t)] at h1
    rw [le_div_iff₀ (mul_pos two_pos (Real.sqrt_pos.mpr ht_pos))]
    linarith

private lemma integrable_exp_mul_leftRes_channel_star {Nr Nt : ℕ} {α t : ℝ}
    {lamR : Fin Nr → ℝ} {lamT : Fin Nt → ℝ} (ht : 0 ≤ t) (u m : ℝ)
    (a b : Fin Nr) (j : Fin Nt) :
    let μ := properComplexGaussianMeasure (0 : Fin Nr × Fin Nt → ℂ) 1
    let e := fun z ↦ Complex.exp
      (Complex.I * (u : ℂ) * ((kroneckerDiagLogDetMI t α lamR lamT z - m : ℝ) : ℂ))
    Integrable (fun z ↦ e z *
      ((kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t *
        kroneckerDiagChannel α lamR lamT z) a j *
      star (kroneckerDiagChannel α lamR lamT z b j))) μ := by
  intro μ e
  have h1 : MemLp (fun z ↦ e z * (kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t *
      kroneckerDiagChannel α lamR lamT z) a j) 2 μ :=
    (memLp_kroneckerLeftRes_mul_channel_apply (α := α) (lamR := lamR) (lamT := lamT) ht a j).mono
      ((contDiff_exp_kroneckerDiagLogDetMI α lamR lamT ht u m).continuous.mul
        (contDiff_kroneckerLeftRes_mul_apply α lamR lamT ht a j).continuous).aestronglyMeasurable
      (Eventually.of_forall fun z ↦ by
        simp only [e, norm_mul, norm_exp_I_mul_real, one_mul, le_refl])
  have h2 : MemLp (fun z : Fin Nr × Fin Nt → ℂ ↦
      star (kroneckerDiagChannel α lamR lamT z b j)) 2 μ := by
    rw [show (fun z : Fin Nr × Fin Nt → ℂ ↦ star (kroneckerDiagChannel α lamR lamT z b j)) =
        fun z ↦ ((Real.sqrt (α * lamR b * lamT j) : ℝ) : ℂ) * star (z (b, j)) from
      funext fun z ↦ by
        simp only [kroneckerDiagChannel_apply, star_mul', Complex.star_def, Complex.conj_ofReal,
          mul_comm]]
    exact ((Complex.conjCLE.toContinuousLinearMap).comp_memLp'
      (memLp_apply_properComplexGaussianMeasure 0 1 (b, j) 2 (by simp))).const_mul _
  exact (h1.integrable_mul h2).congr
    (Eventually.of_forall fun z ↦ by simp only [Pi.mul_apply, mul_assoc])

private lemma conjTranspose_mul_leftRes_apply_eq_star {Nr Nt : ℕ}
    (H : Matrix (Fin Nr) (Fin Nt) ℂ) {t : ℝ} (ht : 0 ≤ t) (b : Fin Nr) (j : Fin Nt) :
    (Hᴴ * kroneckerLeftRes H t) j b = star ((kroneckerLeftRes H t * H) b j) := by
  have h : Hᴴ * kroneckerLeftRes H t = (kroneckerLeftRes H t * H)ᴴ := by
    rw [Matrix.conjTranspose_mul, conjTranspose_kroneckerLeftRes H ht]
  rw [h, Matrix.conjTranspose_apply]

private lemma integrable_exp_mul_leftRes_rightRes_entry {Nr Nt : ℕ} {α t : ℝ}
    {lamR : Fin Nr → ℝ} {lamT : Fin Nt → ℝ} (ht : 0 ≤ t) (u m : ℝ)
    (a b : Fin Nr) (j : Fin Nt) :
    let μ := properComplexGaussianMeasure (0 : Fin Nr × Fin Nt → ℂ) 1
    let e := fun z ↦ Complex.exp
      (Complex.I * (u : ℂ) * ((kroneckerDiagLogDetMI t α lamR lamT z - m : ℝ) : ℂ))
    Integrable (fun z ↦ e z * (kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t a b *
      kroneckerRightRes (kroneckerDiagChannel α lamR lamT z) t j j)) μ := by
  intro μ e
  refine (MemLp.of_bound
    ((contDiff_exp_kroneckerDiagLogDetMI α lamR lamT ht u m).continuous.mul
      ((contDiff_kroneckerLeftRes_apply α lamR lamT ht a b).continuous.mul
        (contDiff_kroneckerRightRes_apply α lamR lamT ht j j).continuous)).aestronglyMeasurable
    1 (Eventually.of_forall fun z ↦ ?_)).integrable one_le_two
  simp only [Pi.mul_apply, norm_mul, norm_exp_I_mul_real, one_mul]
  calc ‖kroneckerLeftRes _ t a b‖ * ‖kroneckerRightRes _ t j j‖ ≤ 1 * 1 := by
        gcongr
        · exact (Matrix.norm_apply_le_l2_opNorm _ a b).trans (norm_kroneckerLeftRes_le_one _ ht)
        · exact (Matrix.norm_apply_le_l2_opNorm _ j j).trans (norm_kroneckerRightRes_le_one _ ht)
    _ = 1 := one_mul 1

private lemma integrable_exp_mul_t_HQ_QH_entry {Nr Nt : ℕ} {α t : ℝ}
    {lamR : Fin Nr → ℝ} {lamT : Fin Nt → ℝ} (ht : 0 ≤ t) (u m : ℝ)
    (a b : Fin Nr) (j : Fin Nt) :
    let μ := properComplexGaussianMeasure (0 : Fin Nr × Fin Nt → ℂ) 1
    let e := fun z ↦ Complex.exp
      (Complex.I * (u : ℂ) * ((kroneckerDiagLogDetMI t α lamR lamT z - m : ℝ) : ℂ))
    Integrable (fun z ↦ e z * ((t : ℂ) *
      (((kroneckerDiagChannel α lamR lamT z)ᴴ *
        kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t) j b *
        (kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t *
          kroneckerDiagChannel α lamR lamT z) a j))) μ := by
  intro μ e
  have hsq : ((Real.sqrt t : ℂ) * (Real.sqrt t : ℂ)) = (t : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt ht
  have hHQ_cont : Continuous (fun z ↦ ((kroneckerDiagChannel α lamR lamT z)ᴴ *
      kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t) j b) := by
    have heq : (fun z ↦ ((kroneckerDiagChannel α lamR lamT z)ᴴ *
        kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t) j b) =
        fun z ↦ star ((kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t *
          kroneckerDiagChannel α lamR lamT z) b j) :=
      funext fun z ↦ conjTranspose_mul_leftRes_apply_eq_star _ ht b j
    rw [heq]
    exact continuous_star.comp (contDiff_kroneckerLeftRes_mul_apply α lamR lamT ht b j).continuous
  refine (MemLp.of_bound
    ((contDiff_exp_kroneckerDiagLogDetMI α lamR lamT ht u m).continuous.mul
      (continuous_const.mul (hHQ_cont.mul
        (contDiff_kroneckerLeftRes_mul_apply α lamR lamT ht a j).continuous))).aestronglyMeasurable
    (1 / 4) (Eventually.of_forall fun z ↦ ?_)).integrable one_le_two
  simp only [Pi.mul_apply]
  set H := kroneckerDiagChannel α lamR lamT z; set Q := kroneckerLeftRes H t
  have hrew : e z * ((t : ℂ) * ((Hᴴ * Q) j b * (Q * H) a j)) =
      e z * (((Real.sqrt t : ℂ) • (Hᴴ * Q)) j b * ((Real.sqrt t : ℂ) • (Q * H)) a j) := by
    simp only [Matrix.smul_apply, smul_eq_mul]; rw [← hsq]; ring
  rw [hrew, norm_mul, norm_exp_I_mul_real, one_mul, norm_mul]
  calc ‖((Real.sqrt t : ℂ) • (Hᴴ * Q)) j b‖ * ‖((Real.sqrt t : ℂ) • (Q * H)) a j‖
      ≤ (1 / 2) * (1 / 2) := by
        gcongr
        · exact (Matrix.norm_apply_le_l2_opNorm _ j b).trans
            (norm_sqrt_smul_conjTranspose_mul_kroneckerLeftRes_le H ht)
        · exact (Matrix.norm_apply_le_l2_opNorm _ a j).trans
            (norm_sqrt_smul_kroneckerLeftRes_mul_le H ht)
    _ = 1 / 4 := by norm_num

private lemma memLp_exp_mul_trace_leftRes {Nr Nt : ℕ} {α t : ℝ}
    {lamR : Fin Nr → ℝ} {lamT : Fin Nt → ℝ} (ht : 0 ≤ t) (u m : ℝ)
    (A : Matrix (Fin Nr) (Fin Nr) ℂ) :
    let μ := properComplexGaussianMeasure (0 : Fin Nr × Fin Nt → ℂ) 1
    let e := fun z ↦ Complex.exp
      (Complex.I * (u : ℂ) * ((kroneckerDiagLogDetMI t α lamR lamT z - m : ℝ) : ℂ))
    MemLp (fun z ↦ e z *
      (A * kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t).trace) 2 μ := by
  intro μ e
  refine MemLp.of_bound
    ((contDiff_exp_kroneckerDiagLogDetMI α lamR lamT ht u m).continuous.mul
      (contDiff_trace_mul_kroneckerLeftRes α lamR lamT ht A).continuous).aestronglyMeasurable
    ((Nr : ℝ) * ‖A‖) (Eventually.of_forall fun z ↦ ?_)
  simp only [e, norm_mul, norm_exp_I_mul_real, one_mul]
  exact (Matrix.norm_trace_le_card_mul_l2_opNorm _).trans <| by
    simpa [Fintype.card_fin] using mul_le_mul_of_nonneg_left
      ((Matrix.l2_opNorm_mul A _).trans <| by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left
          (norm_kroneckerLeftRes_le_one (kroneckerDiagChannel α lamR lamT z) ht) (norm_nonneg A))
      (Nat.cast_nonneg Nr)

private lemma integral_exp_mul_leftRes_channel_star {Nr Nt : ℕ} {α t : ℝ}
    {lamR : Fin Nr → ℝ} {lamT : Fin Nt → ℝ}
    (hα : 0 ≤ α) (ht : 0 ≤ t) (hR : ∀ i, 0 ≤ lamR i) (hT : ∀ j, 0 ≤ lamT j)
    (u m : ℝ) (a b : Fin Nr) (j : Fin Nt) :
    let μ := properComplexGaussianMeasure (0 : Fin Nr × Fin Nt → ℂ) 1
    let e := fun z ↦ Complex.exp
      (Complex.I * (u : ℂ) * ((kroneckerDiagLogDetMI t α lamR lamT z - m : ℝ) : ℂ))
    ∫ z, e z * ((kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t *
        kroneckerDiagChannel α lamR lamT z) a j *
      star (kroneckerDiagChannel α lamR lamT z b j)) ∂μ =
    ((α * lamR b * lamT j : ℝ) : ℂ) *
      (∫ z, e z * (kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t a b *
        kroneckerRightRes (kroneckerDiagChannel α lamR lamT z) t j j) ∂μ) +
    Complex.I * (u : ℂ) * ((α * lamR b * lamT j : ℝ) : ℂ) *
      (∫ z, e z * ((t : ℂ) * (((kroneckerDiagChannel α lamR lamT z)ᴴ *
        kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t) j b *
        (kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t *
          kroneckerDiagChannel α lamR lamT z) a j)) ∂μ) := by
  intro μ e
  let g : (Fin Nr × Fin Nt → ℂ) → ℂ := fun z ↦
    (kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t *
      kroneckerDiagChannel α lamR lamT z) a j
  let f : (Fin Nr × Fin Nt → ℂ) → ℂ := fun z ↦ e z * g z
  set c : ℝ := Real.sqrt (α * lamR b * lamT j)
  have he_cd : ContDiff ℝ 1 e := contDiff_exp_kroneckerDiagLogDetMI α lamR lamT ht u m
  have hg_cd : ContDiff ℝ 1 g := contDiff_kroneckerLeftRes_mul_apply α lamR lamT ht a j
  have hf_cd : ContDiff ℝ 1 f := he_cd.mul hg_cd
  have hzf : Integrable (fun z ↦ z (b, j) * f z) μ := by
    have hf_mem : MemLp f 2 μ :=
      (memLp_kroneckerLeftRes_mul_channel_apply (α := α) (lamR := lamR) (lamT := lamT) ht a j).mono
        hf_cd.continuous.aestronglyMeasurable
        (Eventually.of_forall fun z ↦ by
          simp only [f, e, g, norm_mul, norm_exp_I_mul_real, one_mul, le_refl])
    exact (memLp_apply_properComplexGaussianMeasure 0 1 (b, j) 2 (by simp)).integrable_mul hf_mem
  have hsq : ((Real.sqrt t : ℂ) * (Real.sqrt t : ℂ)) = (t : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt ht
  have hTerm1_int := integrable_exp_mul_leftRes_rightRes_entry (α := α) (lamR := lamR)
    (lamT := lamT) ht u m a b j
  have hTerm2_int := integrable_exp_mul_t_HQ_QH_entry (α := α) (lamR := lamR)
    (lamT := lamT) ht u m a b j
  have hw_eq : ∀ z, wirtingerDeriv f z (Pi.single (b, j) 1) =
      (c : ℂ) * (e z * (kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t a b *
        kroneckerRightRes (kroneckerDiagChannel α lamR lamT z) t j j)) +
      (Complex.I * (u : ℂ) * (c : ℂ)) * (e z * ((t : ℂ) *
        (((kroneckerDiagChannel α lamR lamT z)ᴴ *
          kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t) j b * g z))) := fun z ↦ by
    rw [wirtingerDeriv_mul_apply (he_cd.differentiable one_ne_zero z)
        (hg_cd.differentiable one_ne_zero z),
      wirtingerDeriv_exp_kroneckerDiagLogDetMI α lamR lamT ht u m z b j,
      wirtingerDeriv_kroneckerLeftRes_mul_apply α lamR lamT ht z a b j j]
    dsimp only [e, g, c]; ring
  have hw_int : Integrable (fun z ↦ wirtingerDeriv f z (Pi.single (b, j) 1)) μ := by
    simp_rw [hw_eq]; exact (hTerm1_int.const_mul _).add (hTerm2_int.const_mul _)
  have hc_int : Integrable (fun z ↦ conjWirtingerDeriv f z (Pi.single (b, j) 1)) μ := by
    have hc_eq : (fun z ↦ conjWirtingerDeriv f z (Pi.single (b, j) 1)) =
        fun z ↦ ((Complex.I * (u : ℂ) - 1) * (c : ℂ)) * (e z * ((t : ℂ) *
          ((kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t *
            kroneckerDiagChannel α lamR lamT z) b j * g z))) := funext fun z ↦ by
      rw [conjWirtingerDeriv_mul_apply (he_cd.differentiable one_ne_zero z)
          (hg_cd.differentiable one_ne_zero z),
        conjWirtingerDeriv_exp_kroneckerDiagLogDetMI α lamR lamT ht u m z b j,
        conjWirtingerDeriv_kroneckerLeftRes_mul_apply α lamR lamT ht z a b j j]
      dsimp only [e, g, c]; ring
    rw [hc_eq]
    refine Integrable.const_mul ((MemLp.of_bound
      (he_cd.continuous.mul (continuous_const.mul
        ((contDiff_kroneckerLeftRes_mul_apply α lamR lamT ht b j).continuous.mul
          hg_cd.continuous))).aestronglyMeasurable
      (1 / 4) (Eventually.of_forall fun z ↦ ?_)).integrable one_le_two) _
    simp only [Pi.mul_apply]
    set H := kroneckerDiagChannel α lamR lamT z; set Q := kroneckerLeftRes H t
    have hrew : e z * ((t : ℂ) * ((Q * H) b j * (Q * H) a j)) =
        e z * (((Real.sqrt t : ℂ) • (Q * H)) b j * ((Real.sqrt t : ℂ) • (Q * H)) a j) := by
      simp only [Matrix.smul_apply, smul_eq_mul]; rw [← hsq]; ring
    rw [hrew, norm_mul, norm_exp_I_mul_real, one_mul, norm_mul]
    calc ‖((Real.sqrt t : ℂ) • (Q * H)) b j‖ * ‖((Real.sqrt t : ℂ) • (Q * H)) a j‖
        ≤ (1 / 2) * (1 / 2) := by
          gcongr
          · exact (Matrix.norm_apply_le_l2_opNorm _ b j).trans
              (norm_sqrt_smul_kroneckerLeftRes_mul_le H ht)
          · exact (Matrix.norm_apply_le_l2_opNorm _ a j).trans
              (norm_sqrt_smul_kroneckerLeftRes_mul_le H ht)
      _ = 1 / 4 := by norm_num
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
  have hcc : (c : ℂ) * (c : ℂ) = ((α * lamR b * lamT j : ℝ) : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (mul_nonneg (mul_nonneg hα (hR b)) (hT j))
  rw [show (fun z ↦ e z * (g z * star (kroneckerDiagChannel α lamR lamT z b j))) =
      fun z ↦ (c : ℂ) * (star (z (b, j)) * f z) from funext fun z ↦ by
        simp only [kroneckerDiagChannel_apply, star_mul', Complex.star_def, Complex.conj_ofReal,
          f, c]; ring,
    integral_const_mul, hibp]
  simp_rw [hw_eq]
  rw [integral_add (hTerm1_int.const_mul _) (hTerm2_int.const_mul _),
    integral_const_mul, integral_const_mul, mul_add]
  have h1 : (c : ℂ) * ((c : ℂ) * ∫ z, e z *
      (kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t a b *
        kroneckerRightRes (kroneckerDiagChannel α lamR lamT z) t j j) ∂μ) =
      ((α * lamR b * lamT j : ℝ) : ℂ) * ∫ z, e z *
      (kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t a b *
        kroneckerRightRes (kroneckerDiagChannel α lamR lamT z) t j j) ∂μ := by
    rw [← mul_assoc, hcc]
  have h2 : (c : ℂ) * (Complex.I * (u : ℂ) * (c : ℂ) * ∫ z, e z * ((t : ℂ) *
      (((kroneckerDiagChannel α lamR lamT z)ᴴ *
        kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t) j b * g z)) ∂μ) =
      Complex.I * (u : ℂ) * ((α * lamR b * lamT j : ℝ) : ℂ) * ∫ z, e z * ((t : ℂ) *
      (((kroneckerDiagChannel α lamR lamT z)ᴴ *
        kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t) j b * g z)) ∂μ := by
    rw [← hcc]; ring
  rw [h1, h2]

private lemma integrable_exp_mul_trace_channel_quad {Nr Nt : ℕ} {α t : ℝ}
    {lamR : Fin Nr → ℝ} {lamT : Fin Nt → ℝ} (ht : 0 ≤ t) (u m : ℝ)
    (M : Matrix (Fin Nr) (Fin Nr) ℂ) :
    let μ := properComplexGaussianMeasure (0 : Fin Nr × Fin Nt → ℂ) 1
    let e := fun z ↦ Complex.exp
      (Complex.I * (u : ℂ) * ((kroneckerDiagLogDetMI t α lamR lamT z - m : ℝ) : ℂ))
    Integrable (fun z ↦ e z * (M * kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t *
      kroneckerDiagChannel α lamR lamT z * (kroneckerDiagChannel α lamR lamT z)ᴴ).trace) μ := by
  intro μ e
  have hexp : (fun z ↦ e z * (M * kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t *
      kroneckerDiagChannel α lamR lamT z * (kroneckerDiagChannel α lamR lamT z)ᴴ).trace) =
      fun z ↦ ∑ b : Fin Nr, ∑ a : Fin Nr, ∑ j : Fin Nt, M b a * (e z *
        ((kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t *
          kroneckerDiagChannel α lamR lamT z) a j *
        star (kroneckerDiagChannel α lamR lamT z b j))) := funext fun z ↦ by
    rw [trace_mul_leftRes_channel_expand, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hexp]
  exact integrable_finsetSum _ fun b _ ↦ integrable_finsetSum _ fun a _ ↦
    integrable_finsetSum _ fun j _ ↦
      (integrable_exp_mul_leftRes_channel_star ht u m a b j).const_mul _

/-- **Characteristic-function matrix-trace Gaussian IBP identity**:
`𝔼[e * tr(M Q H Hᴴ)] = 𝔼[e * β̃ * tr(M Q D_R)] + i u 𝔼[e * t α tr(D_R M Q H D_T Hᴴ Q)]`. -/
theorem integral_exp_mul_trace_mul_kroneckerLeftRes_mul_channel_conjTranspose
    {Nr Nt : ℕ} {α t : ℝ} {lamR : Fin Nr → ℝ} {lamT : Fin Nt → ℝ}
    (hα : 0 ≤ α) (ht : 0 ≤ t) (hR : ∀ i, 0 ≤ lamR i) (hT : ∀ j, 0 ≤ lamT j)
    (u m : ℝ) (M : Matrix (Fin Nr) (Fin Nr) ℂ) :
    let μ := properComplexGaussianMeasure (0 : Fin Nr × Fin Nt → ℂ) 1
    let D_R := diagonal (fun i ↦ (lamR i : ℂ)); let D_T := diagonal (fun j ↦ (lamT j : ℂ))
    let e := fun z ↦ Complex.exp
      (Complex.I * (u : ℂ) * ((kroneckerDiagLogDetMI t α lamR lamT z - m : ℝ) : ℂ))
    ∫ z, e z * (M * kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t *
        kroneckerDiagChannel α lamR lamT z * (kroneckerDiagChannel α lamR lamT z)ᴴ).trace ∂μ =
      ∫ z, e z * ((α : ℂ) *
        (D_T * kroneckerRightRes (kroneckerDiagChannel α lamR lamT z) t).trace) *
        (M * kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t * D_R).trace ∂μ +
      Complex.I * (u : ℂ) * ∫ z, e z * ((t : ℂ) * (α : ℂ) *
        (D_R * M * kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t *
          kroneckerDiagChannel α lamR lamT z * D_T * (kroneckerDiagChannel α lamR lamT z)ᴴ *
          kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t).trace) ∂μ := by
  intro μ D_R D_T e
  have hQQt_int := fun a b j ↦
    integrable_exp_mul_leftRes_rightRes_entry (α := α) (lamR := lamR) (lamT := lamT) ht u m a b j
  have hHQH_int := fun a b j ↦
    integrable_exp_mul_t_HQ_QH_entry (α := α) (lamR := lamR) (lamT := lamT) ht u m a b j
  have hLHS_exp : ∀ z, e z * (M * kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t *
      kroneckerDiagChannel α lamR lamT z * (kroneckerDiagChannel α lamR lamT z)ᴴ).trace =
      ∑ b : Fin Nr, ∑ a : Fin Nr, ∑ j : Fin Nt, M b a * (e z *
        ((kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t *
          kroneckerDiagChannel α lamR lamT z) a j *
        star (kroneckerDiagChannel α lamR lamT z b j))) := fun z ↦ by
    rw [trace_mul_leftRes_channel_expand, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hRHS1_exp : ∀ z, e z * ((α : ℂ) *
      (D_T * kroneckerRightRes (kroneckerDiagChannel α lamR lamT z) t).trace) *
      (M * kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t * D_R).trace =
      ∑ b : Fin Nr, ∑ a : Fin Nr, ∑ j : Fin Nt,
        (M b a * ((α * lamR b * lamT j : ℝ) : ℂ)) * (e z *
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
    rw [hDT, hDR, mul_assoc, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by push_cast; ring
  have hRHS2_exp : ∀ z, e z * ((t : ℂ) * (α : ℂ) *
      (D_R * M * kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t *
        kroneckerDiagChannel α lamR lamT z * D_T * (kroneckerDiagChannel α lamR lamT z)ᴴ *
        kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t).trace) =
      ∑ b : Fin Nr, ∑ a : Fin Nr, ∑ j : Fin Nt,
        (M b a * ((α * lamR b * lamT j : ℝ) : ℂ)) * (e z * ((t : ℂ) *
          (((kroneckerDiagChannel α lamR lamT z)ᴴ *
            kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t) j b *
            (kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t *
              kroneckerDiagChannel α lamR lamT z) a j))) := fun z ↦ by
    set H := kroneckerDiagChannel α lamR lamT z; set Q := kroneckerLeftRes H t
    have htr : (D_R * M * Q * H * D_T * Hᴴ * Q).trace =
        ∑ b : Fin Nr, ∑ a : Fin Nr, ∑ j : Fin Nt,
          (lamR b : ℂ) * M b a * (Q * H) a j * (lamT j : ℂ) * (Hᴴ * Q) j b := by
      rw [Matrix.trace]; refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Matrix.diag_apply,
        show (D_R * M * Q * H * D_T * Hᴴ * Q) b b =
          (D_R * (M * (((Q * H) * D_T) * (Hᴴ * Q)))) b b by simp only [Matrix.mul_assoc],
        Matrix.diagonal_mul, Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Matrix.mul_apply, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Matrix.mul_diagonal]; ring
    rw [htr, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by push_cast; ring
  simp_rw [hLHS_exp, hRHS1_exp, hRHS2_exp]
  rw [integral_finsetSum _ fun b _ ↦ integrable_finsetSum _ fun a _ ↦
        integrable_finsetSum _ fun j _ ↦
        (integrable_exp_mul_leftRes_channel_star ht u m a b j).const_mul _,
      integral_finsetSum _ fun b _ ↦ integrable_finsetSum _ fun a _ ↦
        integrable_finsetSum _ fun j _ ↦ (hQQt_int a b j).const_mul _,
      integral_finsetSum _ fun b _ ↦ integrable_finsetSum _ fun a _ ↦
        integrable_finsetSum _ fun j _ ↦ (hHQH_int a b j).const_mul _,
      Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [integral_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun j _ ↦
        (integrable_exp_mul_leftRes_channel_star ht u m a b j).const_mul _,
      integral_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun j _ ↦ (hQQt_int a b j).const_mul _,
      integral_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun j _ ↦ (hHQH_int a b j).const_mul _,
      Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [integral_finsetSum _ fun j _ ↦
        (integrable_exp_mul_leftRes_channel_star ht u m a b j).const_mul _,
      integral_finsetSum _ fun j _ ↦ (hQQt_int a b j).const_mul _,
      integral_finsetSum _ fun j _ ↦ (hHQH_int a b j).const_mul _,
      Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_const_mul, integral_const_mul, integral_const_mul,
    integral_exp_mul_leftRes_channel_star hα ht hR hT u m a b j]
  ring

/-- **Centered characteristic-function Gaussian IBP identity for `tr(H Hᴴ Q)`**:
`Cov(e, tr(H Hᴴ Q)) = (1 / α) Cov(e, β β̃) + i u 𝔼[e * t α tr(D_R Q H D_T Hᴴ Q)]`. -/
theorem integral_exp_mul_trace_channel_quad_eq {Nr Nt : ℕ} {α t : ℝ}
    {lamR : Fin Nr → ℝ} {lamT : Fin Nt → ℝ}
    (hα : 0 < α) (ht : 0 ≤ t) (hR : ∀ i, 0 ≤ lamR i) (hT : ∀ j, 0 ≤ lamT j) (u m : ℝ) :
    let μ := properComplexGaussianMeasure (0 : Fin Nr × Fin Nt → ℂ) 1
    let D_R := diagonal (fun i ↦ (lamR i : ℂ)); let D_T := diagonal (fun j ↦ (lamT j : ℂ))
    let e := fun z ↦ Complex.exp
      (Complex.I * (u : ℂ) * ((kroneckerDiagLogDetMI t α lamR lamT z - m : ℝ) : ℂ))
    let beta := fun z ↦
      (α : ℂ) * (D_R * kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t).trace
    let betaT := fun z ↦
      (α : ℂ) * (D_T * kroneckerRightRes (kroneckerDiagChannel α lamR lamT z) t).trace
    (∫ z, e z * (kroneckerDiagChannel α lamR lamT z * (kroneckerDiagChannel α lamR lamT z)ᴴ *
        kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t).trace ∂μ) -
      (∫ z, e z ∂μ) * (∫ z, (kroneckerDiagChannel α lamR lamT z *
        (kroneckerDiagChannel α lamR lamT z)ᴴ *
        kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t).trace ∂μ) =
    ((1 / α : ℝ) : ℂ) *
        ((∫ z, e z * (beta z * betaT z) ∂μ) - (∫ z, e z ∂μ) * (∫ z, beta z * betaT z ∂μ)) +
      Complex.I * (u : ℂ) * ∫ z, e z * ((t : ℂ) * (α : ℂ) *
        (D_R * kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t *
          kroneckerDiagChannel α lamR lamT z * D_T * (kroneckerDiagChannel α lamR lamT z)ᴴ *
          kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t).trace) ∂μ := by
  intro μ D_R D_T e beta betaT
  have h1 := integral_exp_mul_trace_mul_kroneckerLeftRes_mul_channel_conjTranspose hα.le ht hR hT
    u m (1 : Matrix (Fin Nr) (Fin Nr) ℂ)
  dsimp only at h1
  have h2 := integral_trace_channel_mul_conjTranspose_mul_kroneckerLeftRes hα ht hR hT
  dsimp only at h2
  have hLHS_eq : (∫ z, e z * (kroneckerDiagChannel α lamR lamT z *
      (kroneckerDiagChannel α lamR lamT z)ᴴ *
      kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t).trace ∂μ) =
      ∫ z, e z * ((1 : Matrix (Fin Nr) (Fin Nr) ℂ) *
        kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t *
        kroneckerDiagChannel α lamR lamT z * (kroneckerDiagChannel α lamR lamT z)ᴴ).trace ∂μ :=
    integral_congr_ae (Eventually.of_forall fun z ↦ by
      dsimp only
      congr 1; rw [Matrix.one_mul, Matrix.mul_assoc _ (kroneckerDiagChannel _ _ _ z),
        Matrix.trace_mul_comm (kroneckerLeftRes _ t)])
  have hα_ne : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
  have hterm1 : ∫ z, e z * ((α : ℂ) *
        (D_T * kroneckerRightRes (kroneckerDiagChannel α lamR lamT z) t).trace) *
        ((1 : Matrix (Fin Nr) (Fin Nr) ℂ) *
          kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t * D_R).trace ∂μ =
      ((1 / α : ℝ) : ℂ) * ∫ z, e z * (beta z * betaT z) ∂μ := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    dsimp only [beta, betaT]
    rw [Matrix.one_mul, Matrix.trace_mul_comm (kroneckerLeftRes _ t) D_R]
    push_cast; field_simp [hα_ne]
  have hterm2 : ∫ z, e z * ((t : ℂ) * (α : ℂ) *
        (D_R * (1 : Matrix (Fin Nr) (Fin Nr) ℂ) *
          kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t *
          kroneckerDiagChannel α lamR lamT z * D_T * (kroneckerDiagChannel α lamR lamT z)ᴴ *
          kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t).trace) ∂μ =
      ∫ z, e z * ((t : ℂ) * (α : ℂ) *
        (D_R * kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t *
          kroneckerDiagChannel α lamR lamT z * D_T * (kroneckerDiagChannel α lamR lamT z)ᴴ *
          kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t).trace) ∂μ := by
    simp only [Matrix.mul_one]
  rw [hLHS_eq, h1, hterm1, hterm2, h2]
  dsimp only [beta, betaT]
  ring

/-- **Exact characteristic-function left-resolvent IBP identity**:
`Cov(e, tr(A Q)) = -t Cov(e, (β̃ - β̃̄) tr(A Q D_R R₁)) -`
`i u t 𝔼[e * t α tr(D_R R₁ A Q H D_T Hᴴ Q)]`,
where `R₁ = kroneckerResolventR D_R (t * betaTBar.re)`. -/
theorem integral_exp_mul_trace_leftRes_eq {Nr Nt : ℕ} {α t : ℝ}
    {lamR : Fin Nr → ℝ} {lamT : Fin Nt → ℝ}
    (hα : 0 ≤ α) (ht : 0 ≤ t) (hR : ∀ i, 0 ≤ lamR i) (hT : ∀ j, 0 ≤ lamT j)
    (u m : ℝ) (A : Matrix (Fin Nr) (Fin Nr) ℂ) :
    let μ := properComplexGaussianMeasure (0 : Fin Nr × Fin Nt → ℂ) 1
    let D_R := diagonal (fun i ↦ (lamR i : ℂ)); let D_T := diagonal (fun j ↦ (lamT j : ℂ))
    let e := fun z ↦ Complex.exp
      (Complex.I * (u : ℂ) * ((kroneckerDiagLogDetMI t α lamR lamT z - m : ℝ) : ℂ))
    let betaT := fun z ↦
      (α : ℂ) * (D_T * kroneckerRightRes (kroneckerDiagChannel α lamR lamT z) t).trace
    let betaTBar := ∫ y, betaT y ∂μ
    let R₁ := kroneckerResolventR D_R (t * betaTBar.re)
    (∫ z, e z * (A * kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t).trace ∂μ) -
      (∫ z, e z ∂μ) *
        (∫ z, (A * kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t).trace ∂μ) =
    -(t : ℂ) *
        ((∫ z, e z * ((betaT z - betaTBar) *
          (A * kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t * D_R * R₁).trace) ∂μ) -
        (∫ z, e z ∂μ) *
          (∫ z, (betaT z - betaTBar) *
            (A * kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t * D_R * R₁).trace ∂μ)) -
      Complex.I * (u : ℂ) * (t : ℂ) *
        ∫ z, e z * ((t : ℂ) * (α : ℂ) *
          (D_R * R₁ * A * kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t *
            kroneckerDiagChannel α lamR lamT z * D_T * (kroneckerDiagChannel α lamR lamT z)ᴴ *
            kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t).trace) ∂μ := by
  intro μ D_R D_T e betaT betaTBar R₁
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
  have hpt : ∀ z, e z * (A * R₁).trace -
      e z * (A * kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t).trace =
      (t : ℂ) * (e z * ((R₁ * A) * kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t *
        kroneckerDiagChannel α lamR lamT z * (kroneckerDiagChannel α lamR lamT z)ᴴ).trace) -
      (t : ℂ) * betaTBar * (e z *
        (A * kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t * D_R * R₁).trace) := by
    intro z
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
    have hcyc : (A * Q * H * Hᴴ * R₁).trace = ((R₁ * A) * Q * H * Hᴴ).trace := by
      rw [Matrix.trace_mul_comm (A * Q * H * Hᴴ) R₁]; simp only [Matrix.mul_assoc]
    rw [hcyc] at htr
    linear_combination e z * htr
  have he_int : Integrable e μ :=
    (MemLp.of_bound
      (contDiff_exp_kroneckerDiagLogDetMI α lamR lamT ht u m).continuous.aestronglyMeasurable 1
      (Eventually.of_forall fun z ↦ (norm_exp_I_mul_real u _).le)).integrable one_le_two
  have hAQ_int := (memLp_exp_mul_trace_leftRes (α := α) (lamR := lamR) (lamT := lamT)
    ht u m A).integrable one_le_two
  have heAQDR_mem : MemLp (fun z ↦ e z *
      (A * kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t * D_R * R₁).trace) 2 μ := by
    have heq : (fun z ↦ e z *
        (A * kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t * D_R * R₁).trace) =
        fun z ↦ e z * ((D_R * R₁ * A) *
          kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t).trace := funext fun z ↦ by
      congr 1; rw [Matrix.mul_assoc A, Matrix.mul_assoc A, Matrix.trace_mul_comm A,
        Matrix.mul_assoc (kroneckerLeftRes _ t), Matrix.mul_assoc (kroneckerLeftRes _ t),
        Matrix.trace_mul_comm (kroneckerLeftRes _ t)]
    rw [heq]; exact memLp_exp_mul_trace_leftRes ht u m (D_R * R₁ * A)
  have hint_eAQDR := heAQDR_mem.integrable one_le_two
  have hint_eHH := integrable_exp_mul_trace_channel_quad (α := α) (lamR := lamR) (lamT := lamT)
    ht u m (R₁ * A)
  have hint_prod : Integrable (fun z ↦ betaT z * (e z *
      (A * kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t * D_R * R₁).trace)) μ :=
    (memLp_const_mul_trace_rightRes hα ht lamR lamT D_T).integrable_mul heAQDR_mem
  have hint_eq := integral_congr_ae (μ := μ) (Eventually.of_forall hpt)
  rw [integral_sub (he_int.mul_const _) hAQ_int, integral_mul_const,
    integral_sub (hint_eHH.const_mul _) (hint_eAQDR.const_mul _),
    integral_const_mul, integral_const_mul,
    integral_exp_mul_trace_mul_kroneckerLeftRes_mul_channel_conjTranspose hα ht hR hT u m (R₁ * A)]
    at hint_eq
  have hcyc : ∀ z, ((R₁ * A) * kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t *
      Matrix.diagonal (fun i ↦ (lamR i : ℂ))).trace =
      (A * kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t * D_R * R₁).trace := fun z ↦ by
    dsimp only [D_R]; rw [Matrix.mul_assoc R₁, Matrix.mul_assoc R₁, Matrix.trace_mul_comm R₁]
  simp_rw [hcyc] at hint_eq
  have hcov : ∫ z, e z * ((betaT z - betaTBar) *
        (A * kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t * D_R * R₁).trace) ∂μ =
      ∫ z, e z * betaT z *
          (A * kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t * D_R * R₁).trace ∂μ -
        betaTBar * ∫ z, e z *
          (A * kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t * D_R * R₁).trace ∂μ := by
    have hprod' : Integrable (fun z ↦ e z * betaT z *
        (A * kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t * D_R * R₁).trace) μ :=
      hint_prod.congr (Eventually.of_forall fun z ↦ by ring)
    rw [show (fun z ↦ e z * ((betaT z - betaTBar) *
          (A * kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t * D_R * R₁).trace)) =
        fun z ↦ e z * betaT z *
            (A * kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t * D_R * R₁).trace -
          betaTBar * (e z *
            (A * kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t * D_R * R₁).trace) from
      funext fun z ↦ by ring,
      integral_sub hprod' (hint_eAQDR.const_mul _), integral_const_mul]
  have hbase := integral_trace_mul_kroneckerLeftRes_eq_sub_cov (lamR := lamR) (lamT := lamT)
    hα ht hR hT A
  dsimp only at hbase
  have hassoc : (fun z ↦ e z * ((t : ℂ) * (α : ℂ) *
        (D_R * (R₁ * A) * kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t *
          kroneckerDiagChannel α lamR lamT z * D_T * (kroneckerDiagChannel α lamR lamT z)ᴴ *
          kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t).trace)) =
      fun z ↦ e z * ((t : ℂ) * (α : ℂ) *
        (D_R * R₁ * A * kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t *
          kroneckerDiagChannel α lamR lamT z * D_T * (kroneckerDiagChannel α lamR lamT z)ᴴ *
          kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t).trace) := funext fun z ↦ by
    simp only [Matrix.mul_assoc]
  rw [hassoc] at hint_eq
  rw [hbase, hcov]
  dsimp only [betaT, betaTBar, D_R, D_T, R₁] at hint_eq ⊢
  linear_combination -hint_eq

/-- **Symmetric characteristic-function right-resolvent IBP identity** (by transpose-conjugation
symmetry):
`Cov(e, tr(B Q̃)) = -t Cov(e, (β - β̄) tr(B Q̃ D_T R₂)) -`
`i u t 𝔼[e * t α tr(D_T R₂ B Q̃ Hᴴ D_R H Q̃)]`,
where `R₂ = kroneckerResolventR D_T (t * betaBar.re)`. -/
theorem integral_exp_mul_trace_rightRes_eq {Nr Nt : ℕ} {α t : ℝ}
    {lamR : Fin Nr → ℝ} {lamT : Fin Nt → ℝ}
    (hα : 0 ≤ α) (ht : 0 ≤ t) (hR : ∀ i, 0 ≤ lamR i) (hT : ∀ j, 0 ≤ lamT j)
    (u m : ℝ) (B : Matrix (Fin Nt) (Fin Nt) ℂ) :
    let μ := properComplexGaussianMeasure (0 : Fin Nr × Fin Nt → ℂ) 1
    let D_R := diagonal (fun i ↦ (lamR i : ℂ)); let D_T := diagonal (fun j ↦ (lamT j : ℂ))
    let e := fun z ↦ Complex.exp
      (Complex.I * (u : ℂ) * ((kroneckerDiagLogDetMI t α lamR lamT z - m : ℝ) : ℂ))
    let beta := fun z ↦
      (α : ℂ) * (D_R * kroneckerLeftRes (kroneckerDiagChannel α lamR lamT z) t).trace
    let betaBar := ∫ y, beta y ∂μ
    let R₂ := kroneckerResolventR D_T (t * betaBar.re)
    (∫ z, e z * (B * kroneckerRightRes (kroneckerDiagChannel α lamR lamT z) t).trace ∂μ) -
      (∫ z, e z ∂μ) *
        (∫ z, (B * kroneckerRightRes (kroneckerDiagChannel α lamR lamT z) t).trace ∂μ) =
    -(t : ℂ) *
        ((∫ z, e z * ((beta z - betaBar) *
          (B * kroneckerRightRes (kroneckerDiagChannel α lamR lamT z) t * D_T * R₂).trace) ∂μ) -
        (∫ z, e z ∂μ) *
          (∫ z, (beta z - betaBar) *
            (B * kroneckerRightRes (kroneckerDiagChannel α lamR lamT z) t * D_T * R₂).trace ∂μ)) -
      Complex.I * (u : ℂ) * (t : ℂ) *
        ∫ z, e z * ((t : ℂ) * (α : ℂ) *
          (D_T * R₂ * B * kroneckerRightRes (kroneckerDiagChannel α lamR lamT z) t *
            (kroneckerDiagChannel α lamR lamT z)ᴴ * D_R * kroneckerDiagChannel α lamR lamT z *
            kroneckerRightRes (kroneckerDiagChannel α lamR lamT z) t).trace) ∂μ := by
  intro μ D_R D_T e beta betaBar R₂
  let μ' := properComplexGaussianMeasure (0 : Fin Nt × Fin Nr → ℂ) 1
  let e' : (Fin Nt × Fin Nr → ℂ) → ℂ := fun w ↦ Complex.exp
    (Complex.I * (u : ℂ) * ((kroneckerDiagLogDetMI t α lamT lamR w - m : ℝ) : ℂ))
  let beta' : (Fin Nt × Fin Nr → ℂ) → ℂ := fun w ↦
    (α : ℂ) * (D_R * kroneckerRightRes (kroneckerDiagChannel α lamT lamR w) t).trace
  have he_swap : ∀ z, e' (fun p ↦ star (z (p.2, p.1))) = e z := fun z ↦ by
    simp only [e', e, kroneckerDiagLogDetMI_swapConj]
  have hbetaBar : betaBar = ∫ w, beta' w ∂μ' := by
    rw [← integral_swapConj beta']
    exact integral_congr_ae (Eventually.of_forall fun z ↦ by
      simp only [beta, beta', kroneckerRightRes_swapConj])
  have hΨ : ∫ z, e z ∂μ = ∫ w, e' w ∂μ' := by
    rw [← integral_swapConj e']
    exact integral_congr_ae (Eventually.of_forall fun z ↦ (he_swap z).symm)
  have hL1 : ∫ z, e z * (B * kroneckerRightRes (kroneckerDiagChannel α lamR lamT z) t).trace ∂μ =
      ∫ w, e' w * (B * kroneckerLeftRes (kroneckerDiagChannel α lamT lamR w) t).trace ∂μ' := by
    rw [← integral_swapConj (fun w ↦
      e' w * (B * kroneckerLeftRes (kroneckerDiagChannel α lamT lamR w) t).trace)]
    exact integral_congr_ae (Eventually.of_forall fun z ↦ by
      dsimp only; rw [he_swap z, kroneckerLeftRes_swapConj])
  have hL2 : ∫ z, (B * kroneckerRightRes (kroneckerDiagChannel α lamR lamT z) t).trace ∂μ =
      ∫ w, (B * kroneckerLeftRes (kroneckerDiagChannel α lamT lamR w) t).trace ∂μ' := by
    rw [← integral_swapConj (fun w ↦
      (B * kroneckerLeftRes (kroneckerDiagChannel α lamT lamR w) t).trace)]
    exact integral_congr_ae (Eventually.of_forall fun z ↦ by
      dsimp only; rw [kroneckerLeftRes_swapConj])
  have hC1 : ∫ z, e z * ((beta z - betaBar) *
        (B * kroneckerRightRes (kroneckerDiagChannel α lamR lamT z) t * D_T * R₂).trace) ∂μ =
      ∫ w, e' w * ((beta' w - ∫ y, beta' y ∂μ') *
        (B * kroneckerLeftRes (kroneckerDiagChannel α lamT lamR w) t * D_T *
          kroneckerResolventR D_T (t * (∫ y, beta' y ∂μ').re)).trace) ∂μ' := by
    rw [← integral_swapConj (fun w ↦ e' w * ((beta' w - ∫ y, beta' y ∂μ') *
      (B * kroneckerLeftRes (kroneckerDiagChannel α lamT lamR w) t * D_T *
        kroneckerResolventR D_T (t * (∫ y, beta' y ∂μ').re)).trace))]
    exact integral_congr_ae (Eventually.of_forall fun z ↦ by
      dsimp only; rw [he_swap z, ← hbetaBar, kroneckerLeftRes_swapConj]
      simp only [beta, beta', R₂, kroneckerRightRes_swapConj])
  have hC2 : ∫ z, (beta z - betaBar) *
        (B * kroneckerRightRes (kroneckerDiagChannel α lamR lamT z) t * D_T * R₂).trace ∂μ =
      ∫ w, (beta' w - ∫ y, beta' y ∂μ') *
        (B * kroneckerLeftRes (kroneckerDiagChannel α lamT lamR w) t * D_T *
          kroneckerResolventR D_T (t * (∫ y, beta' y ∂μ').re)).trace ∂μ' := by
    rw [← integral_swapConj (fun w ↦ (beta' w - ∫ y, beta' y ∂μ') *
      (B * kroneckerLeftRes (kroneckerDiagChannel α lamT lamR w) t * D_T *
        kroneckerResolventR D_T (t * (∫ y, beta' y ∂μ').re)).trace)]
    exact integral_congr_ae (Eventually.of_forall fun z ↦ by
      dsimp only; rw [← hbetaBar, kroneckerLeftRes_swapConj]
      simp only [beta, beta', R₂, kroneckerRightRes_swapConj])
  have hZ : ∫ z, e z * ((t : ℂ) * (α : ℂ) *
        (D_T * R₂ * B * kroneckerRightRes (kroneckerDiagChannel α lamR lamT z) t *
          (kroneckerDiagChannel α lamR lamT z)ᴴ * D_R * kroneckerDiagChannel α lamR lamT z *
          kroneckerRightRes (kroneckerDiagChannel α lamR lamT z) t).trace) ∂μ =
      ∫ w, e' w * ((t : ℂ) * (α : ℂ) *
        (D_T * kroneckerResolventR D_T (t * (∫ y, beta' y ∂μ').re) * B *
          kroneckerLeftRes (kroneckerDiagChannel α lamT lamR w) t *
          kroneckerDiagChannel α lamT lamR w * D_R * (kroneckerDiagChannel α lamT lamR w)ᴴ *
          kroneckerLeftRes (kroneckerDiagChannel α lamT lamR w) t).trace) ∂μ' := by
    rw [← integral_swapConj (fun w ↦ e' w * ((t : ℂ) * (α : ℂ) *
      (D_T * kroneckerResolventR D_T (t * (∫ y, beta' y ∂μ').re) * B *
        kroneckerLeftRes (kroneckerDiagChannel α lamT lamR w) t *
        kroneckerDiagChannel α lamT lamR w * D_R * (kroneckerDiagChannel α lamT lamR w)ᴴ *
        kroneckerLeftRes (kroneckerDiagChannel α lamT lamR w) t).trace))]
    exact integral_congr_ae (Eventually.of_forall fun z ↦ by
      dsimp only
      rw [he_swap z, ← hbetaBar, kroneckerLeftRes_swapConj, kroneckerDiagChannel_swapConj,
        Matrix.conjTranspose_conjTranspose])
  rw [hL1, hΨ, hL2, hC1, hC2, hZ]
  exact integral_exp_mul_trace_leftRes_eq hα ht hT hR u m B

end CharFunIBP

end PaperLib.ProbabilityTheory
