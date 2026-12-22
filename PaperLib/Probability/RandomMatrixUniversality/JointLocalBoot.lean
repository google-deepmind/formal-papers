module

public import PaperLib.Probability.RandomMatrixUniversality.JointFluctAvg
public import PaperLib.Probability.RandomMatrixUniversality.EdgeWeakLaw

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Analysis.Matrix.SpectralMeasure.Basic

/-!
# Deterministic Sharp Residual Bounds and Exterior Semicircle Estimates

This module develops the deterministic sharp self-consistent residual bound and exterior semicircle
estimates needed for the finite-step strong local semicircle law bootstrap:

## Main declarations

* `ProbabilityTheory.bootstrapExp`, `ProbabilityTheory.one_sub_bootstrapExp`,
  `ProbabilityTheory.bootstrapExp_bounds`: bootstrap exponent sequence `α_0 = 1/4`,
  `α_{M+1} = (1 + α_M) / 2`.
* `ProbabilityTheory.sharpResidualBound`: deterministic sharp quadratic residual envelope
  `A * ((Im m_sc(z) + Λ) / (N η) + N⁻¹) + A² / (N η)²`.
* `ProbabilityTheory.je_im_resTrans_div_im_anti`,
  `ProbabilityTheory.exterior_semicircle_bounds`: monotonicity of `Im m_sc(E + i η) / η` and
  exterior square-root bounds for `E > 2`.
* `ProbabilityTheory.im_normalized_trace_ge_of_eigenvalue`,
  `ProbabilityTheory.abs_eigenvalues₀_le_of_entry_le_one`,
  `ProbabilityTheory.measureReal_exists_entry_gt_le`: eigenvalue resolvent lower bound and
  polynomial entry tail bound.
* `ProbabilityTheory.norm_semicircleResidual_le_sharp`,
  `ProbabilityTheory.norm_sub_le_of_sharpResidualBound`: deterministic sharp residual and
  algebraic contraction step eliminating the `ΛΨ` error term.
-/

public section

noncomputable section

open Complex MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped BigOperators ComplexConjugate ENNReal Matrix NNReal

namespace ProbabilityTheory

/-! ### Section 1: Semicircle Exterior & Monotonicity Helpers and Entry Tail Bound -/

section SemicircleAndEntryHelpers

/-- Bootstrap exponent sequence: `α_0 = 1/4`, `α_{M+1} = (1 + α_M) / 2`. -/
def bootstrapExp : ℕ → ℝ
  | 0 => 1 / 4
  | M + 1 => (1 + bootstrapExp M) / 2

/-- Base value `bootstrapExp 0 = 1 / 4`. -/
@[simp]
theorem bootstrapExp_zero : bootstrapExp 0 = 1 / 4 := by rfl

/-- Step recurrence `bootstrapExp (M + 1) = (1 + bootstrapExp M) / 2`. -/
@[simp]
theorem bootstrapExp_succ (M : ℕ) : bootstrapExp (M + 1) = (1 + bootstrapExp M) / 2 := by rfl

/-- Closed form `1 - bootstrapExp M = (3 / 4) / 2 ^ M`. -/
theorem one_sub_bootstrapExp (M : ℕ) :
    1 - bootstrapExp M = (3 / 4 : ℝ) / (2 : ℝ) ^ M := by
  induction M with
  | zero => norm_num
  | succ M ih =>
    rw [bootstrapExp_succ, pow_succ]
    linarith [show (3 / 4 : ℝ) / ((2 : ℝ) ^ M * 2) = ((3 / 4 : ℝ) / (2 : ℝ) ^ M) / 2 by ring]

/-- Range bounds `1 / 4 ≤ bootstrapExp M ≤ 1`. -/
theorem bootstrapExp_bounds (M : ℕ) : 1 / 4 ≤ bootstrapExp M ∧ bootstrapExp M ≤ 1 := by
  have h1 := one_sub_bootstrapExp M
  have hpos : (0 : ℝ) < (2 : ℝ) ^ M := by positivity
  have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ M := one_le_pow₀ (by norm_num)
  have hle : (3 / 4 : ℝ) / (2 : ℝ) ^ M ≤ 3 / 4 :=
    div_le_self (by norm_num) hge1
  constructor <;> linarith [div_pos (by norm_num : (0 : ℝ) < 3 / 4) hpos]

/-- Monotonicity of `Im m_sc(E + i η) / η` in `η > 0`: as `η` decreases, `Im m_sc(E + i η) / η`
increases. -/
theorem je_im_resTrans_div_im_anti {E η₁ η₂ : ℝ} (hη₁ : 0 < η₁) (hle : η₁ ≤ η₂) :
    (resolventTransform (semicircleReal 0 1) ((E : ℂ) + (η₂ : ℂ) * I)).im / η₂ ≤
      (resolventTransform (semicircleReal 0 1) ((E : ℂ) + (η₁ : ℂ) * I)).im / η₁ := by
  have hη₂ : 0 < η₂ := hη₁.trans_le hle
  have hrew : ∀ (η : ℝ), 0 < η →
      (resolventTransform (semicircleReal 0 1) ((E : ℂ) + (η : ℂ) * I)).im / η =
        ∫ x, ((x - E) ^ 2 + η ^ 2)⁻¹ ∂(semicircleReal 0 1) := fun η hη ↦ by
    rw [im_resolventTransform, div_eq_inv_mul, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    have hz_re : ((E : ℂ) + (η : ℂ) * I).re = E := by simp
    have hz_im : ((E : ℂ) + (η : ℂ) * I).im = η := by simp
    rw [hz_re, hz_im]
    dsimp only
    rw [div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ hη.ne', one_mul]
  rw [hrew η₂ hη₂, hrew η₁ hη₁]
  have hint : ∀ (η : ℝ), 0 < η →
      Integrable (fun x : ℝ ↦ ((x - E) ^ 2 + η ^ 2)⁻¹) (semicircleReal 0 1) := fun η hη ↦ by
    refine (integrable_const (η ^ 2)⁻¹).mono'
      (Continuous.aestronglyMeasurable
        (((continuous_id.sub continuous_const).pow 2).add continuous_const |>.inv₀ fun x ↦
          (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hη)).ne'))
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact inv_anti₀ (by positivity) (by nlinarith [sq_nonneg (x - E)])
  refine integral_mono (hint η₂ hη₂) (hint η₁ hη₁) fun x ↦ ?_
  exact inv_anti₀ (by positivity) (by nlinarith)

/-- For every `z` with `0 < z.im`, both `2 * m_sc(z).im` and `z.im` are bounded above by
`‖semicircleStabilityDenom 0 1 z‖`. -/
theorem im_le_norm_semicircleStabilityDenom {z : ℂ} (hz : 0 < z.im) :
    2 * (resolventTransform (semicircleReal 0 1) z).im ≤ ‖semicircleStabilityDenom 0 1 z‖ ∧
      z.im ≤ ‖semicircleStabilityDenom 0 1 z‖ := by
  set m := resolventTransform (semicircleReal 0 1) z
  have hm_pos : 0 < m.im := im_resolventTransform_pos (IsProbabilityMeasure.ne_zero _) hz
  have hDim : (semicircleStabilityDenom 0 1 z).im = 2 * m.im + z.im := by
    rw [semicircleStabilityDenom_def]
    simp [m]
  have hle : (semicircleStabilityDenom 0 1 z).im ≤ ‖semicircleStabilityDenom 0 1 z‖ :=
    (le_abs_self _).trans (Complex.abs_im_le_norm _)
  constructor <;> linarith

/-- Exterior square-root lower bound on `‖D(z)‖` and upper bound on `Im m_sc(z)` for `z.re > 2`
and `0 < z.im ≤ z.re - 2`. -/
theorem exterior_semicircle_bounds {z : ℂ} (hE : 2 < z.re) (hη_pos : 0 < z.im)
    (hη_le : z.im ≤ z.re - 2) :
    2 * Real.sqrt (z.re - 2) ≤ ‖semicircleStabilityDenom 0 1 z‖ ∧
      (resolventTransform (semicircleReal 0 1) z).im ≤ z.im / (2 * Real.sqrt (z.re - 2)) := by
  set m := resolventTransform (semicircleReal 0 1) z
  set D := semicircleStabilityDenom 0 1 z
  have hm_pos : 0 < m.im := im_resolventTransform_pos (IsProbabilityMeasure.ne_zero _) hη_pos
  have hDim : D.im = 2 * m.im + z.im := by
    dsimp only [D, m]; rw [semicircleStabilityDenom_def]; simp
  have hDim_gt : z.im < D.im := by linarith
  have hDim_pos : 0 < D.im := hη_pos.trans hDim_gt
  have hsq : D ^ 2 = z ^ 2 - 4 := by
    have h := semicircleStabilityDenom_sq (a := 0) (v := 1) hη_pos
    simpa [D] using h
  have hre_eq : D.re ^ 2 - D.im ^ 2 = z.re ^ 2 - z.im ^ 2 - 4 := by
    have h := congrArg Complex.re hsq
    simp only [sq, mul_re, sub_re, re_ofNat] at h
    linarith
  have him_eq : D.re * D.im = z.re * z.im := by
    have h := congrArg Complex.im hsq
    simp only [sq, mul_im, sub_im, im_ofNat, sub_zero] at h
    linarith
  have hDre_pos : 0 < D.re := by
    have hprod : 0 < D.re * D.im := by rw [him_eq]; positivity
    exact pos_of_mul_pos_left hprod hDim_pos.le
  have hDre_sq : 4 * (z.re - 2) ≤ D.re ^ 2 := by
    have hη_sq : z.im ^ 2 ≤ (z.re - 2) ^ 2 := by nlinarith
    nlinarith [sq_nonneg D.im]
  have hDre_ge : 2 * Real.sqrt (z.re - 2) ≤ D.re := by
    have h1 : (2 * Real.sqrt (z.re - 2)) ^ 2 ≤ D.re ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by linarith)]
      linarith
    nlinarith [Real.sqrt_nonneg (z.re - 2)]
  have hnorm_ge : 2 * Real.sqrt (z.re - 2) ≤ ‖D‖ :=
    hDre_ge.trans ((le_abs_self D.re).trans (Complex.abs_re_le_norm D))
  have hdiff_lt : z.re ^ 2 - D.re ^ 2 ≤ 4 := by
    have : z.im ^ 2 ≤ D.im ^ 2 := by nlinarith
    linarith
  have hsub_le : z.re - D.re ≤ 4 / (z.re + D.re) := by
    rw [le_div_iff₀ (by linarith)]
    linarith [show (z.re - D.re) * (z.re + D.re) = z.re ^ 2 - D.re ^ 2 by ring]
  have h2mim : 2 * m.im = z.im * (z.re - D.re) / D.re := by
    have h1 : D.im = z.re * z.im / D.re := eq_div_of_mul_eq hDre_pos.ne' (by linarith)
    rw [show 2 * m.im = D.im - z.im by linarith, h1]
    field_simp [hDre_pos.ne']
  have hm_im_le : m.im ≤ z.im / (2 * Real.sqrt (z.re - 2)) := by
    have hsq_pos : 0 < Real.sqrt (z.re - 2) := Real.sqrt_pos.mpr (by linarith)
    have h1 : 2 * m.im ≤ z.im * (4 / (z.re + D.re)) / D.re := by
      rw [h2mim]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsub_le hη_pos.le) hDre_pos.le
    have h2 : z.im * (4 / (z.re + D.re)) / D.re ≤ z.im / Real.sqrt (z.re - 2) := by
      rw [div_le_div_iff₀ hDre_pos hsq_pos]
      have h3 : 4 * Real.sqrt (z.re - 2) ≤ (z.re + D.re) * D.re := by nlinarith [hDre_ge]
      have h4 : 4 / (z.re + D.re) * Real.sqrt (z.re - 2) ≤ D.re := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
        linarith
      nlinarith
    linarith [show z.im / (2 * Real.sqrt (z.re - 2)) = (z.im / Real.sqrt (z.re - 2)) / 2 by ring]
  exact ⟨hnorm_ge, hm_im_le⟩

/-- Lower bound on `Im (N⁻¹ tr (A - (E + i η) • 1)⁻¹)` when `A` has an eigenvalue within `η`
of `E`: `(2 * N * η)⁻¹ ≤ Im m_A(E + i η)`. -/
theorem im_normalized_trace_ge_of_eigenvalue {N : ℕ} (hN : 1 ≤ N)
    {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    {E η : ℝ} (hη : 0 < η) (r : Fin (Fintype.card (Fin N)))
    (hnear : |hA.eigenvalues₀ r - E| ≤ η) :
    (2 * (N : ℝ) * η)⁻¹ ≤
      (((N : ℂ)⁻¹) * (A - ((E : ℂ) + (η : ℂ) * I) • 1)⁻¹.trace).im := by
  have _ : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  set z : ℂ := (E : ℂ) + (η : ℂ) * I
  have hz_im : z.im = η := by simp [z]
  have hz_re : z.re = E := by simp [z]
  have hz_not : z ∉ spectrum ℂ A :=
    hA.notMem_spectrum_of_im_ne_zero (by simpa [hz_im] using hη.ne')
  have htr : ((N : ℂ)⁻¹) * (A - z • 1)⁻¹.trace =
      resolventTransform (A.spectralMeasure hA : Measure ℝ) z := by
    simpa [Matrix.normalizedResolventTrace_def, Fintype.card_fin] using
      (Matrix.resolventTransform_spectralMeasure A hA hz_not).symm
  have hsm : StronglyMeasurable (fun x : ℝ ↦ z.im / ((x - z.re) ^ 2 + z.im ^ 2)) := by
    refine Continuous.stronglyMeasurable ?_
    exact continuous_const.div
      (((continuous_id.sub continuous_const).pow 2).add continuous_const)
      fun x ↦ (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (hz_im.symm ▸ hη))).ne'
  rw [htr, im_resolventTransform, Matrix.spectralMeasure_eq_empiricalMeasureOfFintype_eigenvalues₀,
    TauCeti.Probability.integral_empiricalMeasureOfFintype hsm]
  simp only [Fintype.card_fin, smul_eq_mul, hz_re, hz_im]
  have hterm : η / ((hA.eigenvalues₀ r - E) ^ 2 + η ^ 2) ≤
      ∑ i : Fin (Fintype.card (Fin N)), η / ((hA.eigenvalues₀ i - E) ^ 2 + η ^ 2) :=
    Finset.single_le_sum (f := fun i ↦ η / ((hA.eigenvalues₀ i - E) ^ 2 + η ^ 2))
      (fun i _ ↦ by positivity) (Finset.mem_univ r)
  have hsq : (hA.eigenvalues₀ r - E) ^ 2 ≤ η ^ 2 := by
    rw [← sq_abs (hA.eigenvalues₀ r - E)]
    exact pow_le_pow_left₀ (abs_nonneg _) hnear 2
  have hsingle : (2 * η)⁻¹ ≤ η / ((hA.eigenvalues₀ r - E) ^ 2 + η ^ 2) := by
    rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  calc (2 * (N : ℝ) * η)⁻¹
      = (N : ℝ)⁻¹ * (2 * η)⁻¹ := by rw [← mul_inv]; congr 1; ring
    _ ≤ (N : ℝ)⁻¹ * (η / ((hA.eigenvalues₀ r - E) ^ 2 + η ^ 2)) :=
        mul_le_mul_of_nonneg_left hsingle (by positivity)
    _ ≤ (N : ℝ)⁻¹ * ∑ i : Fin (Fintype.card (Fin N)),
          η / ((hA.eigenvalues₀ i - E) ^ 2 + η ^ 2) :=
        mul_le_mul_of_nonneg_left hterm (by positivity)

/-- If every upper-triangular coordinate of `x` satisfies `|x e| ≤ 1`, then every eigenvalue of
`symmMatrixOfUpper N x` has absolute value at most `N`. -/
theorem abs_eigenvalues₀_le_of_entry_le_one {N : ℕ} (hN : 1 ≤ N) {x : UpperTri N → ℝ}
    (hx : ∀ e : UpperTri N, |x e| ≤ 1) (r : Fin (Fintype.card (Fin N))) :
    |(isHermitian_symmMatrixOfUpper N x).eigenvalues₀ r| ≤ (N : ℝ) := by
  have _ : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  set A := symmMatrixOfUpper N x
  have hA := isHermitian_symmMatrixOfUpper N x
  have hsq_sum : (hA.eigenvalues₀ r) ^ 2 ≤ ∑ i : Fin N, (hA.eigenvalues i) ^ 2 := by
    have heq : hA.eigenvalues₀ r = hA.eigenvalues ((Fintype.equivOfCardEq (by simp)) r) := by
      simp [Matrix.IsHermitian.eigenvalues]
    rw [heq]
    exact Finset.single_le_sum (f := fun i : Fin N ↦ (hA.eigenvalues i) ^ 2)
      (fun i _ ↦ sq_nonneg _) (Finset.mem_univ _)
  have htr : ∑ i : Fin N, (hA.eigenvalues i) ^ 2 = (A ^ 2).trace.re := by
    have h := hA.trace_pow_eq_sum_eigenvalues_pow 2
    have hre := congrArg Complex.re h
    simpa [Complex.re_sum, ← Complex.ofReal_pow] using hre.symm
  have hfrob : (A ^ 2).trace.re ≤ (N : ℝ) ^ 2 := by
    have hA2 : (A ^ 2).trace = ∑ i : Fin N, ∑ j : Fin N, A i j * A j i := by
      simp [sq, Matrix.trace, Matrix.diag, Matrix.mul_apply]
    rw [hA2, Complex.re_sum]
    have hrow : ∀ i : Fin N, (∑ j : Fin N, A i j * A j i).re ≤ (N : ℝ) := fun i ↦ by
      rw [Complex.re_sum]
      calc ∑ j : Fin N, (A i j * A j i).re
          ≤ ∑ _j : Fin N, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ by
            have hij : A i j = (x (upperTriIdx i j) : ℂ) := by
              dsimp only [A]; rw [symmMatrixOfUpper_def]
            have hji : A j i = (x (upperTriIdx i j) : ℂ) := by
              dsimp only [A]; rw [symmMatrixOfUpper_def, upperTriIdx_comm]
            rw [hij, hji, ← Complex.ofReal_mul, Complex.ofReal_re, ← sq, ← sq_abs]
            have h1 := hx (upperTriIdx i j)
            nlinarith [abs_nonneg (x (upperTriIdx i j))]
        _ = (N : ℝ) := by simp
    calc ∑ i : Fin N, (∑ j : Fin N, A i j * A j i).re
        ≤ ∑ _i : Fin N, (N : ℝ) := Finset.sum_le_sum fun i _ ↦ hrow i
      _ = (N : ℝ) ^ 2 := by simp [sq]
  have hsq_le : (hA.eigenvalues₀ r) ^ 2 ≤ (N : ℝ) ^ 2 := by linarith
  have habs_sq : |hA.eigenvalues₀ r| ^ 2 ≤ (N : ℝ) ^ 2 := by rwa [sq_abs]
  nlinarith [abs_nonneg (hA.eigenvalues₀ r), show (0 : ℝ) ≤ (N : ℝ) by positivity]

/-- Polynomial tail bound on the maximum entry of a standard real Wigner family:
`P(∃ e, r < |x e|) ≤ N² * μ(2q) / (N^q * r^(2q))`. -/
theorem measureReal_exists_entry_gt_le {N : ℕ} (hN : 1 ≤ N)
    {ν : UpperTri N → Measure ℝ} {c₂ : ℝ} {μ : ℕ → ℝ}
    (hW : IsStandardRealWignerFamily N ν c₂ μ)
    {q : ℕ} (hq : 1 ≤ q) {r : ℝ} (hr : 0 < r) :
    (Measure.pi ν).real {x : UpperTri N → ℝ | ∃ e : UpperTri N, r < |x e|} ≤
      (N : ℝ) ^ 2 * (μ (2 * q) / ((N : ℝ) ^ q * r ^ (2 * q))) := by
  have hprob : ∀ e, IsProbabilityMeasure (ν e) := by
    rw [isStandardRealWignerFamily_def] at hW; exact hW.1
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hmom : ∀ e : UpperTri N,
      Integrable (fun t : ℝ ↦ |t| ^ (2 * q)) (ν e) ∧
      ∫ t : ℝ, |t| ^ (2 * q) ∂(ν e) ≤ μ (2 * q) / (N : ℝ) ^ q := fun e ↦ by
    rw [isStandardRealWignerFamily_def] at hW
    have h2q : 1 ≤ 2 * q := by omega
    have h0 := (hW.2.2.2.2 (2 * q) h2q).2 e
    have hint : Integrable (fun t : ℝ ↦ |t| ^ (2 * q)) (ν e) := by
      simpa [Real.norm_eq_abs] using h0.1.integrable_norm_pow (by omega)
    have hpow : (Real.sqrt (N : ℝ)) ^ (2 * q) = (N : ℝ) ^ q := by
      rw [pow_mul, Real.sq_sqrt hNpos.le]
    have hscaled : ∫ t : ℝ, |Real.sqrt (N : ℝ) * t| ^ (2 * q) ∂(ν e) =
        (N : ℝ) ^ q * ∫ t : ℝ, |t| ^ (2 * q) ∂(ν e) := by
      have hfn : (fun t : ℝ ↦ |Real.sqrt (N : ℝ) * t| ^ (2 * q)) =
          fun t : ℝ ↦ (N : ℝ) ^ q * |t| ^ (2 * q) := by
        funext t
        rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, hpow]
      rw [hfn, integral_const_mul]
    refine ⟨hint, ?_⟩
    rw [le_div_iff₀ (by positivity)]
    linarith [h0.2]
  have hμ_nn : 0 ≤ μ (2 * q) := by
    rw [isStandardRealWignerFamily_def] at hW
    exact (hW.2.2.2.2 (2 * q) (by omega)).1.le
  have hsub : {x : UpperTri N → ℝ | ∃ e : UpperTri N, r < |x e|} ⊆
      ⋃ e ∈ (Finset.univ : Finset (UpperTri N)), {x : UpperTri N → ℝ | r < |x e|} := by
    intro x ⟨e, he⟩
    exact Set.mem_biUnion (Finset.mem_univ e) he
  have hsingle : ∀ e : UpperTri N,
      (Measure.pi ν).real {x : UpperTri N → ℝ | r < |x e|} ≤
        μ (2 * q) / ((N : ℝ) ^ q * r ^ (2 * q)) := fun e ↦ by
    have hmp : MeasurePreserving (Function.eval e) (Measure.pi ν) (ν e) :=
      MeasureTheory.measurePreserving_eval ν e
    have hpre : {x : UpperTri N → ℝ | r < |x e|} = Function.eval e ⁻¹' {t : ℝ | r < |t|} := rfl
    have hmeas : MeasurableSet {t : ℝ | r < |t|} :=
      measurableSet_lt measurable_const continuous_abs.measurable
    have hEq : (Measure.pi ν).real {x : UpperTri N → ℝ | r < |x e|} =
        (ν e).real {t : ℝ | r < |t|} := by
      rw [hpre, Measure.real, Measure.real, hmp.measure_preimage hmeas.nullMeasurableSet]
    rw [hEq]
    have hle_set : {t : ℝ | r < |t|} ⊆ {t : ℝ | r ^ (2 * q) ≤ |t| ^ (2 * q)} := fun t ht ↦
      pow_le_pow_left₀ hr.le (le_of_lt ht) (2 * q)
    have hmarkov := MeasureTheory.mul_meas_ge_le_integral_of_nonneg (μ := ν e)
      (ae_of_all _ fun t : ℝ ↦ pow_nonneg (abs_nonneg t) (2 * q)) (hmom e).1 (r ^ (2 * q))
    have hreal : r ^ (2 * q) * (ν e).real {t : ℝ | r ^ (2 * q) ≤ |t| ^ (2 * q)} ≤
        ∫ t : ℝ, |t| ^ (2 * q) ∂(ν e) := by
      simpa [Measure.real, mul_comm] using hmarkov
    have hmono : (ν e).real {t : ℝ | r < |t|} ≤
        (ν e).real {t : ℝ | r ^ (2 * q) ≤ |t| ^ (2 * q)} :=
      measureReal_mono hle_set (measure_ne_top _ _)
    have hr_pos : 0 < r ^ (2 * q) := by positivity
    rw [le_div_iff₀ (by positivity)]
    have hNpow_pos : (0 : ℝ) < (N : ℝ) ^ q := by positivity
    have h1 : r ^ (2 * q) * (ν e).real {t : ℝ | r < |t|} ≤ μ (2 * q) / (N : ℝ) ^ q :=
      (mul_le_mul_of_nonneg_left hmono hr_pos.le).trans (hreal.trans (hmom e).2)
    have h2 := (le_div_iff₀ hNpow_pos).mp h1
    linarith
  have hcard : (Fintype.card (UpperTri N) : ℝ) ≤ (N : ℝ) ^ 2 := by
    have h1 : Fintype.card (UpperTri N) ≤ Fintype.card (Fin N × Fin N) :=
      Fintype.card_le_of_injective (fun e ↦ e.val) Subtype.val_injective
    have h2 : Fintype.card (Fin N × Fin N) = N ^ 2 := by simp [sq]
    exact_mod_cast (h1.trans_eq h2)
  calc (Measure.pi ν).real {x : UpperTri N → ℝ | ∃ e : UpperTri N, r < |x e|}
      ≤ (Measure.pi ν).real (⋃ e ∈ (Finset.univ : Finset (UpperTri N)),
          {x : UpperTri N → ℝ | r < |x e|}) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ e ∈ (Finset.univ : Finset (UpperTri N)),
          (Measure.pi ν).real {x : UpperTri N → ℝ | r < |x e|} :=
        measureReal_biUnion_le_sum _ _ _
    _ ≤ ∑ _e : UpperTri N, (μ (2 * q) / ((N : ℝ) ^ q * r ^ (2 * q))) :=
        Finset.sum_le_sum fun e _ ↦ hsingle e
    _ = (Fintype.card (UpperTri N) : ℝ) * (μ (2 * q) / ((N : ℝ) ^ q * r ^ (2 * q))) := by simp
    _ ≤ (N : ℝ) ^ 2 * (μ (2 * q) / ((N : ℝ) ^ q * r ^ (2 * q))) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)

end SemicircleAndEntryHelpers

/-! ### Section 2: Deterministic Sharp Self-Consistent Residual and Vertical Step -/

section DeterministicSharpStep

/-- Sharp quadratic residual envelope `A * ((Im m_sc(z) + Λ) / (N η) + N⁻¹) + A² / (N η)²`. -/
def sharpResidualBound (N : ℕ) (z : ℂ) (A Λ : ℝ) : ℝ :=
  A * (((resolventTransform (semicircleReal 0 1) z).im + Λ) / ((N : ℝ) * z.im) + (N : ℝ)⁻¹) +
    A ^ 2 / ((N : ℝ) * z.im) ^ 2

/-- Definitional expansion of `sharpResidualBound`. -/
theorem sharpResidualBound_def (N : ℕ) (z : ℂ) (A Λ : ℝ) :
    sharpResidualBound N z A Λ =
      A * (((resolventTransform (semicircleReal 0 1) z).im + Λ) / ((N : ℝ) * z.im) + (N : ℝ)⁻¹) +
        A ^ 2 / ((N : ℝ) * z.im) ^ 2 := by rfl

/-- Positivity of `sharpResidualBound`. -/
theorem sharpResidualBound_pos {N : ℕ} (hN : 1 ≤ N) {z : ℂ} (hz : 0 < z.im)
    {A Λ : ℝ} (hA : 0 < A) (hΛ : 0 ≤ Λ) :
    0 < sharpResidualBound N z A Λ := by
  rw [sharpResidualBound_def]
  have hm_pos : 0 < (resolventTransform (semicircleReal 0 1) z).im :=
    im_resolventTransform_pos (IsProbabilityMeasure.ne_zero _) hz
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  positivity

/-- Monotonicity of `sharpResidualBound` as `η` decreases and `Λ` increases. -/
theorem sharpResidualBound_mono_im {N : ℕ} (hN : 1 ≤ N) {E η₁ η₂ A Λ₁ Λ₂ : ℝ}
    (hη₁ : 0 < η₁) (hη_le : η₁ ≤ η₂) (hA : 0 < A) (hΛ₂ : 0 ≤ Λ₂) (hΛ_le : Λ₂ ≤ Λ₁) :
    sharpResidualBound N ((E : ℂ) + (η₂ : ℂ) * I) A Λ₂ ≤
      sharpResidualBound N ((E : ℂ) + (η₁ : ℂ) * I) A Λ₁ := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hη₂ : 0 < η₂ := hη₁.trans_le hη_le
  rw [sharpResidualBound_def, sharpResidualBound_def]
  have him1 : ((E : ℂ) + (η₁ : ℂ) * I).im = η₁ := by simp
  have him2 : ((E : ℂ) + (η₂ : ℂ) * I).im = η₂ := by simp
  rw [him1, him2]
  have h1 : (resolventTransform (semicircleReal 0 1) ((E : ℂ) + (η₂ : ℂ) * I)).im / ((N : ℝ) * η₂) ≤
      (resolventTransform (semicircleReal 0 1) ((E : ℂ) + (η₁ : ℂ) * I)).im / ((N : ℝ) * η₁) := by
    have h := je_im_resTrans_div_im_anti (E := E) hη₁ hη_le
    rw [div_mul_eq_div_div_swap, div_mul_eq_div_div_swap]
    exact div_le_div_of_nonneg_right h hNpos.le
  have h2 : Λ₂ / ((N : ℝ) * η₂) ≤ Λ₁ / ((N : ℝ) * η₁) :=
    div_le_div₀ (hΛ₂.trans hΛ_le) hΛ_le (by positivity)
      (mul_le_mul_of_nonneg_left hη_le hNpos.le)
  have h3 : A ^ 2 / ((N : ℝ) * η₂) ^ 2 ≤ A ^ 2 / ((N : ℝ) * η₁) ^ 2 :=
    div_le_div_of_nonneg_left (sq_nonneg A) (by positivity)
      (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hη_le hNpos.le) 2)
  have h12 : ((resolventTransform (semicircleReal 0 1) ((E : ℂ) + (η₂ : ℂ) * I)).im + Λ₂) /
        ((N : ℝ) * η₂) ≤
      ((resolventTransform (semicircleReal 0 1) ((E : ℂ) + (η₁ : ℂ) * I)).im + Λ₁) /
        ((N : ℝ) * η₁) := by
    rw [add_div, add_div]; linarith
  exact add_le_add (mul_le_mul_of_nonneg_left (by linarith) hA.le) h3

/-- Helper: `x² ≤ c * x + d → x ≤ c + √d` for nonnegative reals. -/
private lemma le_add_sqrt_of_sq_le {x c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h : x ^ 2 ≤ c * x + d) : x ≤ c + Real.sqrt d := by
  by_contra hgt
  push Not at hgt
  have h1 : Real.sqrt d < x - c := by linarith
  have h2 : Real.sqrt d * Real.sqrt d < x * (x - c) := by
    have hsd : 0 ≤ Real.sqrt d := Real.sqrt_nonneg d
    have hlt1 : Real.sqrt d ≤ x := by linarith
    have hpos : 0 < x - c := hsd.trans_lt h1
    nlinarith
  rw [Real.mul_self_sqrt hd] at h2
  nlinarith

/-- Helper: `(a + b + c)² ≤ 3 (a² + b² + c²)`. -/
private lemma add_add_sq_le_three (a b c : ℝ) :
    (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]

/-- Helper: sharp trace-bias bound `‖m_sc‖ * ‖m_A - m^{(i)}‖ ≤ Ψ²`. -/
private lemma norm_mul_trace_bias_le_sharp {N : ℕ} (hN : 1 ≤ N)
    {x : UpperTri N → ℝ} {z : ℂ} (hz : 0 < z.im) (hη : z.im ≤ 10)
    {p : ℕ} {t Λ : ℝ} (ht : 1 ≤ t) (hΛ_nn : 0 ≤ Λ)
    (hldi : IsLdiGood N x z 1 t)
    (hm_close : ‖((N : ℂ)⁻¹) * ((symmMatrixOfUpper N x - z • 1)⁻¹).trace -
        resolventTransform (semicircleReal 0 1) z‖ ≤ Λ)
    {i : Fin N}
    (hG_le : ‖(symmMatrixOfUpper N x - z • 1)⁻¹ i i‖ ≤
      2 * ‖resolventTransform (semicircleReal 0 1) z‖) :
    let m := resolventTransform (semicircleReal 0 1) z
    let mA : ℂ := ((N : ℂ)⁻¹) * ((symmMatrixOfUpper N x - z • 1)⁻¹).trace
    let Ψ : ℝ :=
      46 * t * Real.sqrt ((m.im + Λ) / ((N : ℝ) * z.im)) +
      46 * t * (t + (2 * p + 2 : ℝ)) / ((N : ℝ) * z.im) + t / Real.sqrt (N : ℝ)
    ‖m‖ * ‖mA - ((N : ℂ)⁻¹) * ∑ a : Fin N,
        Matrix.jMinRes (symmMatrixOfUpper N x) {i} z a a‖ ≤ Ψ ^ 2 := by
  intro m mA Ψ
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hden_pos : 0 < (N : ℝ) * z.im := by positivity
  have hA := isHermitian_symmMatrixOfUpper N x
  have hm_im_pos : 0 < m.im := im_resolventTransform_pos (IsProbabilityMeasure.ne_zero _) hz
  have hm_le1 : ‖m‖ ≤ 1 := norm_resolventTransform_semicircleReal_zero_one_le_one hz
  have hldi_un := (isLdiGood_def N x z 1 t).mp hldi
  have hsharp := hA.norm_minorRes_trace_sub_insert_le_sharp (T := ∅) hz (Finset.notMem_empty i)
  have hins : insert i (∅ : Finset (Fin N)) = {i} := rfl
  simp only [Matrix.jMinRes_empty, hins] at hsharp
  set m_i : ℂ := ((N : ℂ)⁻¹) * ∑ a : Fin N, Matrix.jMinRes (symmMatrixOfUpper N x) {i} z a a
  have htr_eq : ((symmMatrixOfUpper N x - z • 1)⁻¹).trace =
      ∑ j : Fin N, (symmMatrixOfUpper N x - z • 1)⁻¹ j j := rfl
  have hdiff_eq : mA - m_i = ((N : ℂ)⁻¹) *
      ((∑ j : Fin N, (symmMatrixOfUpper N x - z • 1)⁻¹ j j) -
        ∑ a : Fin N, Matrix.jMinRes (symmMatrixOfUpper N x) {i} z a a) := by
    dsimp only [mA, m_i]; rw [htr_eq]; ring
  have him_split : (∑ a : Fin N, ∑ b : Fin N,
      symmMatrixOfUpper N x i a * Matrix.jMinRes (symmMatrixOfUpper N x) {i} z a b *
        symmMatrixOfUpper N x b i).im = m_i.im + (schurQuadFluct N x ∅ z i).im := by
    have hq := schurQuadFluct_def N x ∅ z i
    rw [hins] at hq
    have h1 : (∑ a : Fin N, ∑ b : Fin N,
        symmMatrixOfUpper N x i a * Matrix.jMinRes (symmMatrixOfUpper N x) {i} z a b *
          symmMatrixOfUpper N x b i) = m_i + schurQuadFluct N x ∅ z i := by
      dsimp only [m_i]; rw [hq]; ring
    rw [h1, Complex.add_im]
  have hm_i_im_eq : m_i.im = (N : ℝ)⁻¹ *
      ∑ a : Fin N, (Matrix.jMinRes (symmMatrixOfUpper N x) {i} z a a).im := by
    dsimp only [m_i]
    have hcast : ((N : ℂ)⁻¹) = (((N : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, Complex.im_ofReal_mul, Complex.im_sum]
  have htr_crude : ‖mA - m_i‖ ≤ 1 / ((N : ℝ) * z.im) := by
    have h0 := norm_minorRes_trace_sub_empty_le hA hz {i}
    simp only [Finset.card_singleton, Nat.cast_one] at h0
    rw [hdiff_eq, norm_mul, norm_inv, Complex.norm_natCast, ← htr_eq]
    calc (N : ℝ)⁻¹ * ‖((symmMatrixOfUpper N x - z • 1)⁻¹).trace -
            ∑ a : Fin N, Matrix.jMinRes (symmMatrixOfUpper N x) {i} z a a‖
        ≤ (N : ℝ)⁻¹ * (1 / z.im) := mul_le_mul_of_nonneg_left h0 (by positivity)
      _ = 1 / ((N : ℝ) * z.im) := by field_simp [hNpos.ne', hz.ne']
  have hm_i_im_le : m_i.im ≤ m.im + Λ + 1 / ((N : ℝ) * z.im) := by
    have h1 : m_i.im - m.im ≤ ‖m_i - m‖ :=
      (le_abs_self _).trans (by simpa [Complex.sub_im] using Complex.abs_im_le_norm (m_i - m))
    have h2 : ‖m_i - m‖ ≤ ‖mA - m‖ + ‖mA - m_i‖ := by
      have : m_i - m = (mA - m) - (mA - m_i) := by ring
      rw [this]; exact norm_sub_le _ _
    linarith
  have hW_im_le : (schurQuadFluct N x ∅ z i).im ≤
      (m.im + Λ) + (1 + t ^ 2) / ((N : ℝ) * z.im) := by
    set X : ℝ := m.im + Λ + 1 / ((N : ℝ) * z.im)
    have hX_nn : 0 ≤ X := by dsimp only [X]; positivity
    have hW0 := (le_abs_self _).trans (Complex.abs_im_le_norm (schurQuadFluct N x ∅ z i))
    have hW1 := hldi_un.2.2 ∅ (by simp) i (Finset.notMem_empty i)
    rw [hins, ← hm_i_im_eq] at hW1
    have hW2 : t * Real.sqrt (m_i.im / ((N : ℝ) * z.im)) ≤
        t * Real.sqrt (X / ((N : ℝ) * z.im)) :=
      mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hm_i_im_le hden_pos.le)) (by linarith)
    have hamgm : t * Real.sqrt (X / ((N : ℝ) * z.im)) ≤
        X / 2 + t ^ 2 / (2 * ((N : ℝ) * z.im)) := by
      rw [Real.sqrt_div hX_nn]
      have hsq : 0 ≤ (Real.sqrt X - t / Real.sqrt ((N : ℝ) * z.im)) ^ 2 := sq_nonneg _
      have hexp : (Real.sqrt X - t / Real.sqrt ((N : ℝ) * z.im)) ^ 2 =
          X - 2 * (t * (Real.sqrt X / Real.sqrt ((N : ℝ) * z.im))) +
            t ^ 2 / ((N : ℝ) * z.im) := by
        rw [sub_sq, Real.sq_sqrt hX_nn, div_pow, Real.sq_sqrt hden_pos.le]; ring
      linarith [show t ^ 2 / (2 * ((N : ℝ) * z.im)) = (t ^ 2 / ((N : ℝ) * z.im)) / 2 by ring]
    have hX_half : X / 2 + t ^ 2 / (2 * ((N : ℝ) * z.im)) ≤
        (m.im + Λ) + (1 + t ^ 2) / ((N : ℝ) * z.im) := by
      dsimp only [X]
      have hnon1 : 0 ≤ (m.im + Λ) / 2 := by positivity
      have hnon2 : 0 ≤ 1 / (2 * ((N : ℝ) * z.im)) := by positivity
      have hnon3 : 0 ≤ t ^ 2 / (2 * ((N : ℝ) * z.im)) := by positivity
      have halg : (m.im + Λ + 1 / ((N : ℝ) * z.im)) / 2 + t ^ 2 / (2 * ((N : ℝ) * z.im)) =
          (m.im + Λ) / 2 + 1 / (2 * ((N : ℝ) * z.im)) + t ^ 2 / (2 * ((N : ℝ) * z.im)) := by ring
      have halg2 : (1 + t ^ 2) / ((N : ℝ) * z.im) =
          2 * (1 / (2 * ((N : ℝ) * z.im))) + 2 * (t ^ 2 / (2 * ((N : ℝ) * z.im))) := by ring
      linarith
    linarith
  have hpos_im : 0 ≤ (∑ a : Fin N, ∑ b : Fin N,
      symmMatrixOfUpper N x i a * Matrix.jMinRes (symmMatrixOfUpper N x) {i} z a b *
        symmMatrixOfUpper N x b i).im := by
    have hinv := hA.inv_minorRes_diag_eq (T := ∅) hz.ne' (Finset.notMem_empty i)
    simp only [Matrix.jMinRes_empty, hins] at hinv
    have hAii : (symmMatrixOfUpper N x i i).im = 0 := by
      rw [symmMatrixOfUpper_def]; exact Complex.ofReal_im _
    have hinv_im : (-(((symmMatrixOfUpper N x - z • 1)⁻¹ i i)⁻¹)).im =
        z.im + (∑ a : Fin N, ∑ b : Fin N,
          symmMatrixOfUpper N x i a * Matrix.jMinRes (symmMatrixOfUpper N x) {i} z a b *
            symmMatrixOfUpper N x b i).im := by
      rw [hinv]; simp [hAii]; ring
    have h2 := hA.im_neg_inv_inv_sub_smul_one_apply_self hz.ne' i
    have hsum_nn : 0 ≤ z.im * ∑ j : {a : Fin N // a ≠ i},
        ‖((((symmMatrixOfUpper N x).submatrix (↑) (↑) - z • 1)⁻¹) *ᵥ
          fun a : {a : Fin N // a ≠ i} ↦ symmMatrixOfUpper N x a.val i) j‖ ^ 2 := by
      positivity
    linarith [show z.im * (1 + ∑ j : {a : Fin N // a ≠ i},
        ‖((((symmMatrixOfUpper N x).submatrix (↑) (↑) - z • 1)⁻¹) *ᵥ
          fun a : {a : Fin N // a ≠ i} ↦ symmMatrixOfUpper N x a.val i) j‖ ^ 2) =
      z.im + z.im * ∑ j : {a : Fin N // a ≠ i},
        ‖((((symmMatrixOfUpper N x).submatrix (↑) (↑) - z • 1)⁻¹) *ᵥ
          fun a : {a : Fin N // a ≠ i} ↦ symmMatrixOfUpper N x a.val i) j‖ ^ 2 by ring]
  have him_tot : m_i.im + (schurQuadFluct N x ∅ z i).im ≤
      2 * (m.im + Λ) + (2 + t ^ 2) / ((N : ℝ) * z.im) := by
    linarith [show 1 / ((N : ℝ) * z.im) + (1 + t ^ 2) / ((N : ℝ) * z.im) =
      (2 + t ^ 2) / ((N : ℝ) * z.im) by ring]
  have hstep1 : ‖m‖ * ‖mA - m_i‖ ≤
      2 * ‖m‖ ^ 2 / (N : ℝ) +
        2 * ‖m‖ ^ 2 * (2 * (m.im + Λ) + (2 + t ^ 2) / ((N : ℝ) * z.im)) / ((N : ℝ) * z.im) := by
    rw [hdiff_eq, norm_mul, norm_inv, Complex.norm_natCast]
    have hbr_nn : 0 ≤ 1 + (∑ a : Fin N, ∑ b : Fin N,
        symmMatrixOfUpper N x i a * Matrix.jMinRes (symmMatrixOfUpper N x) {i} z a b *
          symmMatrixOfUpper N x b i).im / z.im := by positivity
    have hbr_le : 1 + (∑ a : Fin N, ∑ b : Fin N,
        symmMatrixOfUpper N x i a * Matrix.jMinRes (symmMatrixOfUpper N x) {i} z a b *
          symmMatrixOfUpper N x b i).im / z.im ≤
        1 + (2 * (m.im + Λ) + (2 + t ^ 2) / ((N : ℝ) * z.im)) / z.im := by
      rw [him_split]
      exact add_le_add_right (div_le_div_of_nonneg_right him_tot hz.le) 1
    have h1 : (N : ℝ)⁻¹ * ‖(∑ j : Fin N, (symmMatrixOfUpper N x - z • 1)⁻¹ j j) -
          ∑ a : Fin N, Matrix.jMinRes (symmMatrixOfUpper N x) {i} z a a‖ ≤
        (N : ℝ)⁻¹ * (2 * ‖m‖ *
          (1 + (2 * (m.im + Λ) + (2 + t ^ 2) / ((N : ℝ) * z.im)) / z.im)) :=
      mul_le_mul_of_nonneg_left
        (hsharp.trans (mul_le_mul hG_le hbr_le hbr_nn (by positivity))) (by positivity)
    calc ‖m‖ * ((N : ℝ)⁻¹ * ‖(∑ j : Fin N, (symmMatrixOfUpper N x - z • 1)⁻¹ j j) -
            ∑ a : Fin N, Matrix.jMinRes (symmMatrixOfUpper N x) {i} z a a‖)
        ≤ ‖m‖ * ((N : ℝ)⁻¹ * (2 * ‖m‖ *
            (1 + (2 * (m.im + Λ) + (2 + t ^ 2) / ((N : ℝ) * z.im)) / z.im))) :=
          mul_le_mul_of_nonneg_left h1 (norm_nonneg m)
      _ = 2 * ‖m‖ ^ 2 / (N : ℝ) +
            2 * ‖m‖ ^ 2 * (2 * (m.im + Λ) + (2 + t ^ 2) / ((N : ℝ) * z.im)) /
              ((N : ℝ) * z.im) := by
          field_simp [hNpos.ne', hz.ne']
  have hmsq_im := norm_resolventTransform_semicircleReal_sq_mul_im_le hz hη
  have hmsq_le1 : ‖m‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg m]
  have hp1 : 2 * ‖m‖ ^ 2 / (N : ℝ) ≤ 250 * (m.im + Λ) / ((N : ℝ) * z.im) := by
    have h1 : 2 * ‖m‖ ^ 2 / (N : ℝ) = 2 * (‖m‖ ^ 2 * z.im) / ((N : ℝ) * z.im) := by
      field_simp [hNpos.ne', hz.ne']
    rw [h1]
    exact div_le_div_of_nonneg_right (by linarith) hden_pos.le
  have hp2 : 2 * ‖m‖ ^ 2 * (2 * (m.im + Λ) + (2 + t ^ 2) / ((N : ℝ) * z.im)) /
        ((N : ℝ) * z.im) ≤
      4 * (m.im + Λ) / ((N : ℝ) * z.im) + (4 + 2 * t ^ 2) / ((N : ℝ) * z.im) ^ 2 := by
    have hnn : 0 ≤ 2 * (m.im + Λ) + (2 + t ^ 2) / ((N : ℝ) * z.im) := by positivity
    have h1 : 2 * ‖m‖ ^ 2 * (2 * (m.im + Λ) + (2 + t ^ 2) / ((N : ℝ) * z.im)) ≤
        2 * (2 * (m.im + Λ) + (2 + t ^ 2) / ((N : ℝ) * z.im)) := by nlinarith
    calc 2 * ‖m‖ ^ 2 * (2 * (m.im + Λ) + (2 + t ^ 2) / ((N : ℝ) * z.im)) / ((N : ℝ) * z.im)
        ≤ 2 * (2 * (m.im + Λ) + (2 + t ^ 2) / ((N : ℝ) * z.im)) / ((N : ℝ) * z.im) :=
          div_le_div_of_nonneg_right h1 hden_pos.le
      _ = 4 * (m.im + Λ) / ((N : ℝ) * z.im) + (4 + 2 * t ^ 2) / ((N : ℝ) * z.im) ^ 2 := by
          field_simp [hden_pos.ne']; ring
  set u : ℝ := 46 * t * Real.sqrt ((m.im + Λ) / ((N : ℝ) * z.im))
  set v : ℝ := 46 * t * (t + (2 * p + 2 : ℝ)) / ((N : ℝ) * z.im)
  set w : ℝ := t / Real.sqrt (N : ℝ)
  have hu_sq : 254 * (m.im + Λ) / ((N : ℝ) * z.im) ≤ u ^ 2 := by
    dsimp only [u]
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have h0 : 254 * ((m.im + Λ) / ((N : ℝ) * z.im)) ≤
        (46 * t) ^ 2 * ((m.im + Λ) / ((N : ℝ) * z.im)) :=
      mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
    linarith [show 254 * (m.im + Λ) / ((N : ℝ) * z.im) =
      254 * ((m.im + Λ) / ((N : ℝ) * z.im)) by ring]
  have hv_sq : (4 + 2 * t ^ 2) / ((N : ℝ) * z.im) ^ 2 ≤ v ^ 2 := by
    dsimp only [v]
    rw [div_pow]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have hp_nn : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
    have hbase : 3 * t ≤ 46 * t * (t + (2 * p + 2 : ℝ)) := by nlinarith
    have hsq := pow_le_pow_left₀ (by linarith) hbase 2
    nlinarith
  have huv_sq : u ^ 2 + v ^ 2 ≤ (u + v + w) ^ 2 := by
    have hu_nn : 0 ≤ u := by dsimp only [u]; positivity
    have hv_nn : 0 ≤ v := by dsimp only [v]; positivity
    have hw_nn : 0 ≤ w := by dsimp only [w]; positivity
    have hexp : (u + v + w) ^ 2 =
        u ^ 2 + v ^ 2 + w ^ 2 + 2 * (u * v) + 2 * (u * w) + 2 * (v * w) := by ring
    linarith [sq_nonneg w, mul_nonneg hu_nn hv_nn, mul_nonneg hu_nn hw_nn, mul_nonneg hv_nn hw_nn]
  have hcomb : 250 * (m.im + Λ) / ((N : ℝ) * z.im) + 4 * (m.im + Λ) / ((N : ℝ) * z.im) =
      254 * (m.im + Λ) / ((N : ℝ) * z.im) := by ring
  change ‖m‖ * ‖mA - m_i‖ ≤ (u + v + w) ^ 2
  linarith

/-- Helper: pointwise bound `‖m_sc * rowFluct_i‖ ≤ Ψ` on `IsLdiGood N x z 1 t`. -/
private lemma norm_mul_rowFluct_le_sharp {N : ℕ} (hN : 1 ≤ N)
    {x : UpperTri N → ℝ} {z : ℂ} (hz : 0 < z.im)
    {p : ℕ} {t Λ : ℝ} (ht : 1 ≤ t) (hΛ_nn : 0 ≤ Λ)
    (hldi : IsLdiGood N x z 1 t)
    (hm_close : ‖((N : ℂ)⁻¹) * ((symmMatrixOfUpper N x - z • 1)⁻¹).trace -
        resolventTransform (semicircleReal 0 1) z‖ ≤ Λ) (i : Fin N) :
    let m := resolventTransform (semicircleReal 0 1) z
    ‖m * jeRowFluct N x z i‖ ≤
      46 * t * Real.sqrt ((m.im + Λ) / ((N : ℝ) * z.im)) +
      46 * t * (t + (2 * p + 2 : ℝ)) / ((N : ℝ) * z.im) + t / Real.sqrt (N : ℝ) := by
  intro m
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hden_pos : 0 < (N : ℝ) * z.im := by positivity
  have hA := isHermitian_symmMatrixOfUpper N x
  have hm_im_pos : 0 < m.im := im_resolventTransform_pos (IsProbabilityMeasure.ne_zero _) hz
  have hm_le1 : ‖m‖ ≤ 1 := norm_resolventTransform_semicircleReal_zero_one_le_one hz
  have hldi_un := (isLdiGood_def N x z 1 t).mp hldi
  set mA : ℂ := ((N : ℂ)⁻¹) * ((symmMatrixOfUpper N x - z • 1)⁻¹).trace
  set u : ℝ := 46 * t * Real.sqrt ((m.im + Λ) / ((N : ℝ) * z.im))
  set v : ℝ := 46 * t * (t + (2 * p + 2 : ℝ)) / ((N : ℝ) * z.im)
  set w : ℝ := t / Real.sqrt (N : ℝ)
  rw [jeRowFluct_def, mul_sub]
  refine (norm_sub_le _ _).trans ?_
  have hdiag : ‖m * symmMatrixOfUpper N x i i‖ ≤ w := by
    rw [norm_mul, symmMatrixOfUpper_def, Complex.norm_real, Real.norm_eq_abs]
    calc ‖m‖ * |x (upperTriIdx i i)| ≤ 1 * (t / Real.sqrt (N : ℝ)) :=
          mul_le_mul hm_le1 (hldi_un.1 i) (abs_nonneg _) zero_le_one
      _ = w := by simp [w]
  have hquad : ‖m * schurQuadFluct N x ∅ z i‖ ≤ u + v := by
    rw [norm_mul]
    have hins : insert i (∅ : Finset (Fin N)) = {i} := rfl
    have hq := hldi_un.2.2 ∅ (by simp) i (Finset.notMem_empty i)
    rw [hins] at hq
    set m_i : ℂ := ((N : ℂ)⁻¹) * ∑ a : Fin N, Matrix.jMinRes (symmMatrixOfUpper N x) {i} z a a
    have hm_i_im_eq : m_i.im = (N : ℝ)⁻¹ *
        ∑ a : Fin N, (Matrix.jMinRes (symmMatrixOfUpper N x) {i} z a a).im := by
      dsimp only [m_i]
      have hcast : ((N : ℂ)⁻¹) = (((N : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast, Complex.im_ofReal_mul, Complex.im_sum]
    have htr_crude : ‖mA - m_i‖ ≤ 1 / ((N : ℝ) * z.im) := by
      have h0 := norm_minorRes_trace_sub_empty_le hA hz {i}
      simp only [Finset.card_singleton, Nat.cast_one] at h0
      have heq : mA - m_i = ((N : ℂ)⁻¹) * (((symmMatrixOfUpper N x - z • 1)⁻¹).trace -
          ∑ a : Fin N, Matrix.jMinRes (symmMatrixOfUpper N x) {i} z a a) := by
        dsimp only [mA, m_i]; ring
      rw [heq, norm_mul, norm_inv, Complex.norm_natCast]
      calc (N : ℝ)⁻¹ * ‖((symmMatrixOfUpper N x - z • 1)⁻¹).trace -
              ∑ a : Fin N, Matrix.jMinRes (symmMatrixOfUpper N x) {i} z a a‖
          ≤ (N : ℝ)⁻¹ * (1 / z.im) := mul_le_mul_of_nonneg_left h0 (by positivity)
        _ = 1 / ((N : ℝ) * z.im) := by field_simp [hNpos.ne', hz.ne']
    have hm_i_im_le : m_i.im ≤ m.im + Λ + 1 / ((N : ℝ) * z.im) := by
      have h1 : m_i.im - m.im ≤ ‖m_i - m‖ :=
        (le_abs_self _).trans (by simpa [Complex.sub_im] using Complex.abs_im_le_norm (m_i - m))
      have h2 : ‖m_i - m‖ ≤ ‖mA - m‖ + ‖mA - m_i‖ := by
        have : m_i - m = (mA - m) - (mA - m_i) := by ring
        rw [this]; exact norm_sub_le _ _
      linarith
    rw [← hm_i_im_eq] at hq
    have hsq_le : Real.sqrt (m_i.im / ((N : ℝ) * z.im)) ≤
        Real.sqrt ((m.im + Λ) / ((N : ℝ) * z.im)) + 1 / ((N : ℝ) * z.im) := by
      have h1 : m_i.im / ((N : ℝ) * z.im) ≤
          (m.im + Λ) / ((N : ℝ) * z.im) + (1 / ((N : ℝ) * z.im)) ^ 2 := by
        have := div_le_div_of_nonneg_right hm_i_im_le hden_pos.le
        linarith [show (m.im + Λ + 1 / ((N : ℝ) * z.im)) / ((N : ℝ) * z.im) =
          (m.im + Λ) / ((N : ℝ) * z.im) + (1 / ((N : ℝ) * z.im)) ^ 2 by
            field_simp [hden_pos.ne']]
      have h2 := Real.sqrt_le_sqrt h1
      have h3 : Real.sqrt ((m.im + Λ) / ((N : ℝ) * z.im) + (1 / ((N : ℝ) * z.im)) ^ 2) ≤
          Real.sqrt ((m.im + Λ) / ((N : ℝ) * z.im)) + Real.sqrt ((1 / ((N : ℝ) * z.im)) ^ 2) := by
        rw [Real.sqrt_le_left (by positivity), add_sq, Real.sq_sqrt (by positivity),
          Real.sq_sqrt (by positivity)]
        nlinarith [Real.sqrt_nonneg ((m.im + Λ) / ((N : ℝ) * z.im)),
          Real.sqrt_nonneg ((1 / ((N : ℝ) * z.im)) ^ 2)]
      rw [Real.sqrt_sq (by positivity)] at h3
      exact h2.trans h3
    have htq : t * Real.sqrt (m_i.im / ((N : ℝ) * z.im)) ≤ u + v := by
      have h1 : t * Real.sqrt ((m.im + Λ) / ((N : ℝ) * z.im)) ≤ u := by
        dsimp only [u]; nlinarith [Real.sqrt_nonneg ((m.im + Λ) / ((N : ℝ) * z.im))]
      have h2 : t * (1 / ((N : ℝ) * z.im)) ≤ v := by
        dsimp only [v]
        rw [mul_one_div]
        refine div_le_div_of_nonneg_right ?_ hden_pos.le
        have hp_nn : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
        nlinarith
      nlinarith [mul_le_mul_of_nonneg_left hsq_le (by linarith : 0 ≤ t)]
    calc ‖m‖ * ‖schurQuadFluct N x ∅ z i‖
        ≤ 1 * (u + v) := mul_le_mul hm_le1 (hq.trans htq) (norm_nonneg _) zero_le_one
      _ = u + v := one_mul _
  linarith

/-- Helper: pure algebraic bound `14 * t * Ψ ^ 2 ≤ sharpResidualBound N z A Λ` for
`A = 90000 * t ^ 3 * (t + 2p + 2)`. -/
private lemma fourteen_mul_psi_sq_le_sharpResidualBound {N : ℕ} (hN : 1 ≤ N)
    {z : ℂ} (hz : 0 < z.im) {p : ℕ} {t Λ : ℝ} (ht : 1 ≤ t) (hΛ_nn : 0 ≤ Λ) :
    let m := resolventTransform (semicircleReal 0 1) z
    let Ψ := 46 * t * Real.sqrt ((m.im + Λ) / ((N : ℝ) * z.im)) +
      46 * t * (t + (2 * p + 2 : ℝ)) / ((N : ℝ) * z.im) + t / Real.sqrt (N : ℝ)
    14 * t * Ψ ^ 2 ≤ sharpResidualBound N z (90000 * t ^ 3 * (t + (2 * p + 2 : ℝ))) Λ := by
  intro m Ψ
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hden_pos : 0 < (N : ℝ) * z.im := by positivity
  have hm_im_pos : 0 < m.im := im_resolventTransform_pos (IsProbabilityMeasure.ne_zero _) hz
  set u : ℝ := 46 * t * Real.sqrt ((m.im + Λ) / ((N : ℝ) * z.im))
  set v : ℝ := 46 * t * (t + (2 * p + 2 : ℝ)) / ((N : ℝ) * z.im)
  set w : ℝ := t / Real.sqrt (N : ℝ)
  set A : ℝ := 90000 * t ^ 3 * (t + (2 * p + 2 : ℝ))
  have htp : 1 ≤ t + (2 * p + 2 : ℝ) := by
    have : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p; linarith
  have ht3_ge1 : 1 ≤ t ^ 3 := one_le_pow₀ ht
  have hΨ_sq : Ψ ^ 2 ≤ 3 * (u ^ 2 + v ^ 2 + w ^ 2) := add_add_sq_le_three u v w
  rw [sharpResidualBound_def]
  have hu2 : 42 * t * u ^ 2 ≤ A * ((m.im + Λ) / ((N : ℝ) * z.im)) := by
    dsimp only [u, A]
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have hcoeff : 42 * t * (46 * t) ^ 2 ≤ 90000 * t ^ 3 * (t + (2 * p + 2 : ℝ)) := by
      have : 42 * t * (46 * t) ^ 2 = 88872 * t ^ 3 := by ring
      rw [this]
      nlinarith [pow_nonneg (by linarith : 0 ≤ t) 3]
    have hmul := mul_le_mul_of_nonneg_right hcoeff
      (by positivity : 0 ≤ (m.im + Λ) / ((N : ℝ) * z.im))
    linarith [show 42 * t * ((46 * t) ^ 2 * ((m.im + Λ) / ((N : ℝ) * z.im))) =
      42 * t * (46 * t) ^ 2 * ((m.im + Λ) / ((N : ℝ) * z.im)) by ring]
  have hw2 : 42 * t * w ^ 2 ≤ A * (N : ℝ)⁻¹ := by
    dsimp only [w, A]
    rw [div_pow, Real.sq_sqrt hNpos.le, div_eq_mul_inv]
    have hcoeff : 42 * t * t ^ 2 ≤ 90000 * t ^ 3 * (t + (2 * p + 2 : ℝ)) := by
      have : 42 * t * t ^ 2 = 42 * t ^ 3 := by ring
      rw [this]
      nlinarith [pow_nonneg (by linarith : 0 ≤ t) 3]
    have hmul := mul_le_mul_of_nonneg_right hcoeff (inv_pos.mpr hNpos).le
    linarith [show 42 * t * (t ^ 2 * (N : ℝ)⁻¹) = 42 * t * t ^ 2 * (N : ℝ)⁻¹ by ring]
  have hv2 : 42 * t * v ^ 2 ≤ A ^ 2 / ((N : ℝ) * z.im) ^ 2 := by
    dsimp only [v, A]
    rw [div_pow, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    set s : ℝ := t + (2 * p + 2 : ℝ)
    have hts : t ^ 3 ≤ t ^ 6 := by
      calc t ^ 3 = t ^ 3 * 1 := (mul_one _).symm
        _ ≤ t ^ 3 * t ^ 3 := mul_le_mul_of_nonneg_left ht3_ge1 (by positivity)
        _ = t ^ 6 := by ring
    calc 42 * t * (46 * t * s) ^ 2
        = 88872 * t ^ 3 * s ^ 2 := by ring
      _ ≤ 8100000000 * t ^ 6 * s ^ 2 := by
          have hs2 : 0 ≤ s ^ 2 := sq_nonneg s
          have h1 : 88872 * t ^ 3 ≤ 8100000000 * t ^ 6 := by linarith
          exact mul_le_mul_of_nonneg_right h1 hs2
      _ = (90000 * t ^ 3 * s) ^ 2 := by ring
  have hstep : 14 * t * Ψ ^ 2 ≤ 42 * t * u ^ 2 + 42 * t * v ^ 2 + 42 * t * w ^ 2 := by
    have h := mul_le_mul_of_nonneg_left hΨ_sq (by linarith : 0 ≤ 14 * t)
    linarith
  have hdist : A * ((m.im + Λ) / ((N : ℝ) * z.im) + (N : ℝ)⁻¹) =
      A * ((m.im + Λ) / ((N : ℝ) * z.im)) + A * (N : ℝ)⁻¹ := by ring
  linarith

/-- **Deterministic sharp self-consistent residual bound** (zero `ΛΨ` term):
on `IsLdiGood N x z 1 t` with `‖m_A - m_sc‖ ≤ Λ ≤ 1/4`, `Ψ ≤ 1/4`, and averaged fluctuation
`‖m_sc * N⁻¹ ∑_i rowFluct_i‖ ≤ t * Ψ²`, we have
`‖semicircleResidual 0 1 z m_A‖ ≤ sharpResidualBound N z A Λ` where
`A = 90000 * t³ * (t + 2p + 2)`. -/
theorem norm_semicircleResidual_le_sharp {N : ℕ} (hN : 1 ≤ N)
    {x : UpperTri N → ℝ} {z : ℂ} (hz : 0 < z.im) (hη : z.im ≤ 10)
    {p : ℕ} {t Λ : ℝ} (ht : 1 ≤ t) (hΛ_nn : 0 ≤ Λ) (hΛ_hi : Λ ≤ 1 / 4)
    (hldi : IsLdiGood N x z 1 t)
    (hm_close : ‖((N : ℂ)⁻¹) * ((symmMatrixOfUpper N x - z • 1)⁻¹).trace -
        resolventTransform (semicircleReal 0 1) z‖ ≤ Λ)
    (hΨ_small : 46 * t * Real.sqrt (((resolventTransform (semicircleReal 0 1) z).im + Λ) /
        ((N : ℝ) * z.im)) +
      46 * t * (t + (2 * p + 2 : ℝ)) / ((N : ℝ) * z.im) + t / Real.sqrt (N : ℝ) ≤ 1 / 4)
    (hfluct_avg : ‖resolventTransform (semicircleReal 0 1) z *
        ((N : ℂ)⁻¹ * ∑ i : Fin N, jeRowFluct N x z i)‖ ≤
      t * (46 * t * Real.sqrt (((resolventTransform (semicircleReal 0 1) z).im + Λ) /
          ((N : ℝ) * z.im)) +
        46 * t * (t + (2 * p + 2 : ℝ)) / ((N : ℝ) * z.im) + t / Real.sqrt (N : ℝ)) ^ 2) :
    ‖semicircleResidual 0 1 z (((N : ℂ)⁻¹) * ((symmMatrixOfUpper N x - z • 1)⁻¹).trace)‖ ≤
      sharpResidualBound N z (90000 * t ^ 3 * (t + (2 * p + 2 : ℝ))) Λ := by
  have _ : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hden_pos : 0 < (N : ℝ) * z.im := by positivity
  have hA := isHermitian_symmMatrixOfUpper N x
  set m := resolventTransform (semicircleReal 0 1) z
  set mA : ℂ := ((N : ℂ)⁻¹) * ((symmMatrixOfUpper N x - z • 1)⁻¹).trace
  set u : ℝ := 46 * t * Real.sqrt ((m.im + Λ) / ((N : ℝ) * z.im))
  set v : ℝ := 46 * t * (t + (2 * p + 2 : ℝ)) / ((N : ℝ) * z.im)
  set w : ℝ := t / Real.sqrt (N : ℝ)
  set Ψ : ℝ := u + v + w
  have hu_nn : 0 ≤ u := by dsimp only [u]; positivity
  have hv_nn : 0 ≤ v := by dsimp only [v]; positivity
  have hw_nn : 0 ≤ w := by dsimp only [w]; positivity
  have hΨ_nn : 0 ≤ Ψ := by dsimp only [Ψ]; linarith
  have hm_im_pos : 0 < m.im := im_resolventTransform_pos (IsProbabilityMeasure.ne_zero _) hz
  have hm_ne : m ≠ 0 := resolventTransform_semicircleReal_ne_zero hz
  have hm_inv_gt : 1 < ‖m⁻¹‖ := by
    rw [inv_resolventTransform_semicircleReal_zero_one hz, norm_neg]
    exact one_lt_norm_add_resolventTransform_semicircleReal hz
  have hsmall_mb : Λ + t / Real.sqrt (N : ℝ) +
      t * Real.sqrt ((m.im + Λ) / ((N : ℝ) * z.im)) +
      2 * t * ((0 : ℕ) + 2 : ℝ) / ((N : ℝ) * z.im) ≤ 1 / 2 := by
    have h1 : t * Real.sqrt ((m.im + Λ) / ((N : ℝ) * z.im)) ≤ u := by
      dsimp only [u]; nlinarith [Real.sqrt_nonneg ((m.im + Λ) / ((N : ℝ) * z.im))]
    have h2 : 2 * t * ((0 : ℕ) + 2 : ℝ) / ((N : ℝ) * z.im) ≤ v := by
      dsimp only [v]
      refine div_le_div_of_nonneg_right ?_ hden_pos.le
      have hp_nn : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
      push_cast; nlinarith
    have h3 : t / Real.sqrt (N : ℝ) = w := rfl
    linarith [hΨ_small]
  have hmb := minorRes_bounds_of_isLdiGood hN hz hη ht hΛ_nn hldi hm_close hsmall_mb
    (T := (∅ : Finset (Fin N))) (by simp)
  have hG_le : ∀ i : Fin N, ‖(symmMatrixOfUpper N x - z • 1)⁻¹ i i‖ ≤ 2 * ‖m‖ := fun i ↦ by
    have h := (hmb.1 i (Finset.notMem_empty i)).2.1
    simpa [Matrix.jMinRes_empty] using h
  have htr_bias : ∀ i : Fin N,
      ‖m‖ * ‖mA - ((N : ℂ)⁻¹) * ∑ a : Fin N,
          Matrix.jMinRes (symmMatrixOfUpper N x) {i} z a a‖ ≤ Ψ ^ 2 := fun i ↦
    norm_mul_trace_bias_le_sharp hN hz hη ht hΛ_nn hldi hm_close (hG_le i)
  have hrow_bd : ∀ i : Fin N, ‖m * jeRowFluct N x z i‖ ≤ Ψ := fun i ↦
    norm_mul_rowFluct_le_sharp hN hz ht hΛ_nn hldi hm_close i
  have hschur_sq : ∀ i : Fin N,
      ‖m * ((symmMatrixOfUpper N x).schurFluctuation 1 z i ^ 2 *
        (symmMatrixOfUpper N x - z • 1)⁻¹ i i)‖ ≤ 8 * Ψ ^ 2 := fun i ↦ by
    have hsf_eq := schurFluctuation_eq_rowFluct x hz.ne' i
    have hsf_bd : ‖m * (symmMatrixOfUpper N x).schurFluctuation 1 z i‖ ≤ 2 * Ψ := by
      rw [hsf_eq, mul_add]
      have h1 := hrow_bd i
      have h2 : ‖m * (mA - ((N : ℂ)⁻¹) * ∑ a : Fin N,
          Matrix.jMinRes (symmMatrixOfUpper N x) {i} z a a)‖ ≤ Ψ ^ 2 := by
        rw [norm_mul]; exact htr_bias i
      have hΨ2 : Ψ ^ 2 ≤ Ψ := by nlinarith [hΨ_small]
      exact (norm_add_le _ _).trans (by dsimp only [mA] at h2; linarith)
    have hG := hG_le i
    have heq : ‖m * ((symmMatrixOfUpper N x).schurFluctuation 1 z i ^ 2 *
        (symmMatrixOfUpper N x - z • 1)⁻¹ i i)‖ =
        ‖m‖ * ‖(symmMatrixOfUpper N x).schurFluctuation 1 z i‖ ^ 2 *
          ‖(symmMatrixOfUpper N x - z • 1)⁻¹ i i‖ := by
      rw [norm_mul, norm_mul, norm_pow]; ring
    rw [heq]
    calc ‖m‖ * ‖(symmMatrixOfUpper N x).schurFluctuation 1 z i‖ ^ 2 *
            ‖(symmMatrixOfUpper N x - z • 1)⁻¹ i i‖
        ≤ ‖m‖ * ‖(symmMatrixOfUpper N x).schurFluctuation 1 z i‖ ^ 2 * (2 * ‖m‖) :=
          mul_le_mul_of_nonneg_left hG (by positivity)
      _ = 2 * ‖m * (symmMatrixOfUpper N x).schurFluctuation 1 z i‖ ^ 2 := by
          rw [norm_mul, mul_pow]; ring
      _ ≤ 2 * (2 * Ψ) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hsf_bd 2) (by norm_num)
      _ = 8 * Ψ ^ 2 := by ring
  have hden_ge : (3 / 4 : ℝ) * ‖m‖⁻¹ ≤ ‖-z - mA‖ := by
    have h1 : -z - m = m⁻¹ := by
      rw [inv_resolventTransform_semicircleReal_zero_one hz]; ring
    have h2 : (-z - m) - (-z - mA) = mA - m := by ring
    have h3 : ‖m⁻¹‖ - ‖mA - m‖ ≤ ‖-z - mA‖ := by
      have h0 := norm_sub_norm_le (-z - m) (-z - mA)
      rw [h2, h1] at h0
      linarith
    have h4 : ‖mA - m‖ ≤ (1 / 4 : ℝ) * ‖m⁻¹‖ := by
      have : ‖mA - m‖ ≤ 1 / 4 := hm_close.trans hΛ_hi
      nlinarith
    rw [norm_inv] at h3 h4
    linarith
  have hid := hA.neg_add_mul_semicircleResidual_eq hz.ne'
  simp only [Fintype.card_fin] at hid
  have hsplit : (-z - mA) * semicircleResidual 0 1 z mA =
      ((N : ℂ)⁻¹ * ∑ i : Fin N, jeRowFluct N x z i) +
      ((N : ℂ)⁻¹ * ∑ i : Fin N,
        (mA - ((N : ℂ)⁻¹) * ∑ a : Fin N, Matrix.jMinRes (symmMatrixOfUpper N x) {i} z a a)) -
      ((N : ℂ)⁻¹ * ∑ i : Fin N,
        (symmMatrixOfUpper N x).schurFluctuation 1 z i ^ 2 *
          (symmMatrixOfUpper N x - z • 1)⁻¹ i i) := by
    dsimp only [mA] at hid ⊢
    rw [hid]
    have hsum : ∑ i : Fin N, (symmMatrixOfUpper N x).schurFluctuation 1 z i =
        (∑ i : Fin N, jeRowFluct N x z i) +
        ∑ i : Fin N, (mA - ((N : ℂ)⁻¹) * ∑ a : Fin N,
          Matrix.jMinRes (symmMatrixOfUpper N x) {i} z a a) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ schurFluctuation_eq_rowFluct x hz.ne' i
    rw [hsum, mul_add]
  have hmul_m : ‖m * ((-z - mA) * semicircleResidual 0 1 z mA)‖ ≤ 10 * t * Ψ ^ 2 := by
    rw [hsplit, mul_sub, mul_add]
    have h1 : ‖m * ((N : ℂ)⁻¹ * ∑ i : Fin N, jeRowFluct N x z i)‖ ≤ t * Ψ ^ 2 := hfluct_avg
    have h2 : ‖m * ((N : ℂ)⁻¹ * ∑ i : Fin N,
        (mA - ((N : ℂ)⁻¹) * ∑ a : Fin N,
          Matrix.jMinRes (symmMatrixOfUpper N x) {i} z a a))‖ ≤ Ψ ^ 2 := by
      rw [norm_mul, norm_mul, norm_inv, Complex.norm_natCast]
      calc ‖m‖ * ((N : ℝ)⁻¹ * ‖∑ i : Fin N, (mA - ((N : ℂ)⁻¹) * ∑ a : Fin N,
              Matrix.jMinRes (symmMatrixOfUpper N x) {i} z a a)‖)
          ≤ ‖m‖ * ((N : ℝ)⁻¹ * ∑ i : Fin N, ‖mA - ((N : ℂ)⁻¹) * ∑ a : Fin N,
              Matrix.jMinRes (symmMatrixOfUpper N x) {i} z a a‖) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)) (norm_nonneg _)
        _ = (N : ℝ)⁻¹ * ∑ i : Fin N, (‖m‖ * ‖mA - ((N : ℂ)⁻¹) * ∑ a : Fin N,
              Matrix.jMinRes (symmMatrixOfUpper N x) {i} z a a‖) := by
            rw [← mul_assoc, mul_comm ‖m‖, mul_assoc, Finset.mul_sum]
        _ ≤ (N : ℝ)⁻¹ * ∑ _i : Fin N, Ψ ^ 2 :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ htr_bias i) (by positivity)
        _ = Ψ ^ 2 := by simp [hNpos.ne']
    have h3 : ‖m * ((N : ℂ)⁻¹ * ∑ i : Fin N,
        (symmMatrixOfUpper N x).schurFluctuation 1 z i ^ 2 *
          (symmMatrixOfUpper N x - z • 1)⁻¹ i i)‖ ≤ 8 * Ψ ^ 2 := by
      have heq : m * ((N : ℂ)⁻¹ * ∑ i : Fin N,
          (symmMatrixOfUpper N x).schurFluctuation 1 z i ^ 2 *
            (symmMatrixOfUpper N x - z • 1)⁻¹ i i) =
          (N : ℂ)⁻¹ * ∑ i : Fin N,
            m * ((symmMatrixOfUpper N x).schurFluctuation 1 z i ^ 2 *
              (symmMatrixOfUpper N x - z • 1)⁻¹ i i) := by
        rw [← mul_assoc, mul_comm m, mul_assoc, Finset.mul_sum]
      rw [heq, norm_mul, norm_inv, Complex.norm_natCast]
      calc (N : ℝ)⁻¹ * ‖∑ i : Fin N, m * ((symmMatrixOfUpper N x).schurFluctuation 1 z i ^ 2 *
              (symmMatrixOfUpper N x - z • 1)⁻¹ i i)‖
          ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, ‖m * ((symmMatrixOfUpper N x).schurFluctuation 1 z i ^ 2 *
              (symmMatrixOfUpper N x - z • 1)⁻¹ i i)‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
        _ ≤ (N : ℝ)⁻¹ * ∑ _i : Fin N, (8 * Ψ ^ 2) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hschur_sq i) (by positivity)
        _ = 8 * Ψ ^ 2 := by simp [hNpos.ne']
    refine (norm_sub_le _ _).trans ((add_le_add_left (norm_add_le _ _) _).trans ?_)
    nlinarith [sq_nonneg Ψ]
  have hres_le_14 : ‖semicircleResidual 0 1 z mA‖ ≤ 14 * t * Ψ ^ 2 := by
    have hm_pos : 0 < ‖m‖ := norm_pos_iff.mpr hm_ne
    have hlhs : (3 / 4 : ℝ) * ‖semicircleResidual 0 1 z mA‖ ≤
        ‖m * ((-z - mA) * semicircleResidual 0 1 z mA)‖ := by
      rw [norm_mul, norm_mul, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      calc (3 / 4 : ℝ) = ‖m‖ * ((3 / 4 : ℝ) * ‖m‖⁻¹) := by field_simp [hm_pos.ne']
        _ ≤ ‖m‖ * ‖-z - mA‖ := mul_le_mul_of_nonneg_left hden_ge hm_pos.le
    nlinarith [sq_nonneg Ψ]
  exact hres_le_14.trans (fourteen_mul_psi_sq_le_sharpResidualBound hN hz ht hΛ_nn)

/-- Pointwise algebraic contraction from `semicircle_vertical_bootstrap` applied to
`sharpResidualBound`: regardless of whether `6 √B < ‖D‖` or `‖D‖ ≤ 6 √B`,
`‖w - m_sc(z)‖ ≤ 70 * A / (N η) + 7 * √(A * Λ / (N η))`. -/
theorem norm_sub_le_of_sharpResidualBound {N : ℕ} (hN : 1 ≤ N) {z w : ℂ} (hz : 0 < z.im)
    {A Λ : ℝ} (hA : 0 < A) (hΛ : 0 ≤ Λ)
    (hlarge : 6 * Real.sqrt (sharpResidualBound N z A Λ) < ‖semicircleStabilityDenom 0 1 z‖ →
      ‖w - resolventTransform (semicircleReal 0 1) z‖ ≤
        2 * sharpResidualBound N z A Λ / ‖semicircleStabilityDenom 0 1 z‖)
    (hsmall : ‖w - resolventTransform (semicircleReal 0 1) z‖ ≤
      7 * Real.sqrt (sharpResidualBound N z A Λ)) :
    ‖w - resolventTransform (semicircleReal 0 1) z‖ ≤
      70 * A / ((N : ℝ) * z.im) + 7 * Real.sqrt (A * Λ / ((N : ℝ) * z.im)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hden_pos : 0 < (N : ℝ) * z.im := by positivity
  set m := resolventTransform (semicircleReal 0 1) z
  set D := ‖semicircleStabilityDenom 0 1 z‖
  set B := sharpResidualBound N z A Λ
  have hB_pos : 0 < B := sharpResidualBound_pos hN hz hA hΛ
  have hD_pos : 0 < D := norm_semicircleStabilityDenom_pos hz
  have ⟨h2m_le_D, hη_le_D⟩ := im_le_norm_semicircleStabilityDenom hz
  have hm_pos : 0 < m.im := im_resolventTransform_pos (IsProbabilityMeasure.ne_zero _) hz
  by_cases hD : 6 * Real.sqrt B < D
  · have hbd := hlarge hD
    have hB_exp : 2 * B / D =
        2 * (A * (m.im / ((N : ℝ) * z.im))) / D +
        2 * (A * (Λ / ((N : ℝ) * z.im))) / D +
        2 * (A * (N : ℝ)⁻¹) / D +
        2 * (A ^ 2 / ((N : ℝ) * z.im) ^ 2) / D := by
      dsimp only [B]; rw [sharpResidualBound_def, add_div]; ring
    have ht1 : 2 * (A * (m.im / ((N : ℝ) * z.im))) / D ≤ A / ((N : ℝ) * z.im) := by
      rw [div_le_iff₀ hD_pos]
      have : A * (2 * m.im) / ((N : ℝ) * z.im) ≤ A * D / ((N : ℝ) * z.im) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h2m_le_D hA.le) hden_pos.le
      linarith [show 2 * (A * (m.im / ((N : ℝ) * z.im))) = A * (2 * m.im) / ((N : ℝ) * z.im) by
        ring, show A / ((N : ℝ) * z.im) * D = A * D / ((N : ℝ) * z.im) by ring]
    have ht3 : 2 * (A * (N : ℝ)⁻¹) / D ≤ 2 * A / ((N : ℝ) * z.im) := by
      rw [div_le_iff₀ hD_pos]
      have h1 : 2 * A * z.im / ((N : ℝ) * z.im) ≤ 2 * A * D / ((N : ℝ) * z.im) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hη_le_D (by linarith)) hden_pos.le
      have h2 : 2 * (A * (N : ℝ)⁻¹) = 2 * A * z.im / ((N : ℝ) * z.im) := by
        field_simp [hNpos.ne', hz.ne']
      linarith [show 2 * A / ((N : ℝ) * z.im) * D = 2 * A * D / ((N : ℝ) * z.im) by ring]
    have ht2 : 2 * (A * (Λ / ((N : ℝ) * z.im))) / D ≤
        Real.sqrt (A * Λ / ((N : ℝ) * z.im)) := by
      have hleB : A * Λ / ((N : ℝ) * z.im) ≤ B := by
        dsimp only [B]; rw [sharpResidualBound_def, add_div]
        have : 0 ≤ A * (m.im / ((N : ℝ) * z.im) + (N : ℝ)⁻¹) + A ^ 2 / ((N : ℝ) * z.im) ^ 2 := by
          positivity
        linarith [show A * (m.im / ((N : ℝ) * z.im) + Λ / ((N : ℝ) * z.im) + (N : ℝ)⁻¹) =
          A * (m.im / ((N : ℝ) * z.im) + (N : ℝ)⁻¹) + A * Λ / ((N : ℝ) * z.im) by ring]
      have hsq_le : Real.sqrt (A * Λ / ((N : ℝ) * z.im)) ≤ Real.sqrt B := Real.sqrt_le_sqrt hleB
      rw [div_le_iff₀ hD_pos]
      have hmul : A * Λ / ((N : ℝ) * z.im) =
          Real.sqrt (A * Λ / ((N : ℝ) * z.im)) * Real.sqrt (A * Λ / ((N : ℝ) * z.im)) :=
        (Real.mul_self_sqrt (by positivity)).symm
      have hD_ge : 2 * Real.sqrt (A * Λ / ((N : ℝ) * z.im)) ≤ D := by linarith
      nlinarith [Real.sqrt_nonneg (A * Λ / ((N : ℝ) * z.im)),
        show 2 * (A * (Λ / ((N : ℝ) * z.im))) = 2 * (A * Λ / ((N : ℝ) * z.im)) by ring]
    have ht4 : 2 * (A ^ 2 / ((N : ℝ) * z.im) ^ 2) / D ≤ A / ((N : ℝ) * z.im) := by
      have hleB : (A / ((N : ℝ) * z.im)) ^ 2 ≤ B := by
        dsimp only [B]; rw [sharpResidualBound_def, div_pow]
        have : 0 ≤ A * ((m.im + Λ) / ((N : ℝ) * z.im) + (N : ℝ)⁻¹) := by positivity
        linarith
      have hsq_le : A / ((N : ℝ) * z.im) ≤ Real.sqrt B := by
        rw [← Real.sqrt_sq (by positivity : 0 ≤ A / ((N : ℝ) * z.im))]
        exact Real.sqrt_le_sqrt hleB
      rw [div_le_iff₀ hD_pos]
      have hD_ge : 2 * (A / ((N : ℝ) * z.im)) ≤ D := by linarith
      calc 2 * (A ^ 2 / ((N : ℝ) * z.im) ^ 2)
          = (A / ((N : ℝ) * z.im)) * (2 * (A / ((N : ℝ) * z.im))) := by ring
        _ ≤ (A / ((N : ℝ) * z.im)) * D := mul_le_mul_of_nonneg_left hD_ge (by positivity)
    have hA_nn : 0 ≤ A / ((N : ℝ) * z.im) := by positivity
    have hsq_nn : 0 ≤ Real.sqrt (A * Λ / ((N : ℝ) * z.im)) := Real.sqrt_nonneg _
    linarith [show 70 * A / ((N : ℝ) * z.im) = 70 * (A / ((N : ℝ) * z.im)) by ring,
      show 2 * A / ((N : ℝ) * z.im) = 2 * (A / ((N : ℝ) * z.im)) by ring]
  · push Not at hD
    have hm_le : m.im ≤ 3 * Real.sqrt B := by linarith
    have hinvN_le : (N : ℝ)⁻¹ ≤ 6 * Real.sqrt B / ((N : ℝ) * z.im) := by
      have h1 : (N : ℝ)⁻¹ = z.im / ((N : ℝ) * z.im) := by field_simp [hNpos.ne', hz.ne']
      rw [h1]
      exact div_le_div_of_nonneg_right (hη_le_D.trans hD) hden_pos.le
    have hB_quad : Real.sqrt B ^ 2 ≤
        (9 * A / ((N : ℝ) * z.im)) * Real.sqrt B +
          (A * Λ / ((N : ℝ) * z.im) + A ^ 2 / ((N : ℝ) * z.im) ^ 2) := by
      have h1 : (m.im + Λ) / ((N : ℝ) * z.im) + (N : ℝ)⁻¹ ≤
          (9 * Real.sqrt B) / ((N : ℝ) * z.im) + Λ / ((N : ℝ) * z.im) := by
        rw [add_div]
        have : m.im / ((N : ℝ) * z.im) ≤ (3 * Real.sqrt B) / ((N : ℝ) * z.im) :=
          div_le_div_of_nonneg_right hm_le hden_pos.le
        linarith [show (3 * Real.sqrt B) / ((N : ℝ) * z.im) +
            6 * Real.sqrt B / ((N : ℝ) * z.im) = (9 * Real.sqrt B) / ((N : ℝ) * z.im) by ring]
      have h2 := mul_le_mul_of_nonneg_left h1 hA.le
      calc Real.sqrt B ^ 2 = B := Real.sq_sqrt hB_pos.le
        _ = A * ((m.im + Λ) / ((N : ℝ) * z.im) + (N : ℝ)⁻¹) + A ^ 2 / ((N : ℝ) * z.im) ^ 2 :=
            sharpResidualBound_def N z A Λ
        _ ≤ A * ((9 * Real.sqrt B) / ((N : ℝ) * z.im) + Λ / ((N : ℝ) * z.im)) +
              A ^ 2 / ((N : ℝ) * z.im) ^ 2 := by linarith
        _ = (9 * A / ((N : ℝ) * z.im)) * Real.sqrt B +
              (A * Λ / ((N : ℝ) * z.im) + A ^ 2 / ((N : ℝ) * z.im) ^ 2) := by ring
    have hsqrt_le := le_add_sqrt_of_sq_le (by positivity) (by positivity) hB_quad
    have hsubadd : Real.sqrt (A * Λ / ((N : ℝ) * z.im) + A ^ 2 / ((N : ℝ) * z.im) ^ 2) ≤
        Real.sqrt (A * Λ / ((N : ℝ) * z.im)) + A / ((N : ℝ) * z.im) := by
      have h1 : A ^ 2 / ((N : ℝ) * z.im) ^ 2 = (A / ((N : ℝ) * z.im)) ^ 2 := by rw [div_pow]
      rw [h1, Real.sqrt_le_left (by positivity), add_sq, Real.sq_sqrt (by positivity)]
      nlinarith [Real.sqrt_nonneg (A * Λ / ((N : ℝ) * z.im)),
        show 0 ≤ A / ((N : ℝ) * z.im) by positivity]
    linarith [show 70 * A / ((N : ℝ) * z.im) =
      7 * (9 * A / ((N : ℝ) * z.im) + A / ((N : ℝ) * z.im)) by ring]

end DeterministicSharpStep

end ProbabilityTheory

end
