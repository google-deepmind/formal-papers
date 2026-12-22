module

public import PaperLib.Analysis.HarmonicAnalysis.CarlesonHunt

/-!
# Carleson–Hunt and M. Riesz Periodic Fourier Corollaries on `AddCircle T`

This module develops the periodic Riesz projection, periodic Hilbert transform (conjugate function
operator), and the suite of M. Riesz and Carleson–Hunt $L^p$ and almost-everywhere Fourier
convergence corollaries on `AddCircle T` (`[Fact (0 < T)]`, Haar measure `haarAddCircle`).

## Main declarations

* Under standard Lean axioms, partial-sum & `Lp` API: `circleRieszProjSum`,
  `circleConjPartialSum`,
  `circleRieszProjSum_two_mul_eq_fourier_mul_circlePartialSum`,
  `circlePartialSum_eq_fourier_mul_circleRieszProjSum`, `circleConjPartialSum_eq_neg_I_mul`,
  `circlePartialSumLp`, `circleRieszProjSumLp`, `circleConjPartialSumLp`,
  `circlePartialSum_ofReal_im`, `iSup_circlePartialSum_comp_le_carlesonMaximalOperator`.
* standard Lean axioms $L^2$ operators, witness & $L^1$ sharpness: `circleRieszProjL2`,
  `circleHilbertTransformL2`, `fourierCoeff_circleRieszProjL2`, `norm_circleRieszProjL2_le`,
  `circleRieszProjL2_idempotent`, `circleRieszProjL2_fourierLp`,
  `fourierCoeff_circleHilbertTransformL2`, `norm_circleHilbertTransformL2_le`,
  `circleHilbertTransformL2_fourierLp`, `circleHilbertTransformL2_comp_self`,
  `circleRieszProjSum_fourier_witness`, `not_exists_eLpNorm_one_circleRieszProjSum_le`.
* standard Lean axioms M. Riesz & Carleson–Hunt corollaries (`1 < p < ∞`):
  `carleson_hunt_eLpNorm_circleRieszProjSum_le`, `carleson_hunt_eLpNorm_circleConjPartialSum_le`,
  `carleson_hunt_tendsto_eLpNorm_circlePartialSum`, `carleson_hunt_tendsto_Lp_circlePartialSum`,
  `carleson_hunt_exists_circleRieszProj_Lp`, `carleson_hunt_exists_circleHilbertTransform_Lp`,
  `carleson_hunt_ae_tendsto_circleRieszProjSum`,
  `carleson_hunt_eLpNorm_iSup_circleRieszProjSum_le`,
  `carleson_hunt_ae_tendsto_circleConjPartialSum`,
  `carleson_hunt_eLpNorm_iSup_circleConjPartialSum_le`,
  `carleson_hunt_eLpNorm_iSup_circlePartialSum_comp_le`,
  `carleson_hunt_ae_tendsto_circlePartialSum_comp`,
  `carleson_hunt_ae_tendsto_circlePartialSum_dyadic`,
  `carleson_hunt_tendstoInMeasure_circlePartialSum`,
  `carleson_hunt_memLp_carlesonMaximalOperator_toReal`,
  `carleson_hunt_ae_tendsto_circlePartialSum_ofReal`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ComplexConjugate ENNReal Finset NNReal Real Topology

namespace AddCircle

/-! ### 1. standard Lean axioms Riesz Projection and Conjugate Partial Sums -/

section RieszAndConjPartialSums

variable {T : ℝ} [hT : Fact (0 < T)]

private lemma integrable_of_continuous {E : Type*} [NormedAddCommGroup E]
    {f : AddCircle T → E} (hf : Continuous f) : Integrable f haarAddCircle :=
  hf.integrable_of_hasCompactSupport (.of_compactSpace _)

private lemma fourierCoeff_fourier_mul (m : ℤ) (f : AddCircle T → ℂ) (k : ℤ) :
    fourierCoeff (fun y ↦ fourier m y * f y) k = fourierCoeff f (k - m) := by
  simp only [fourierCoeff, smul_eq_mul]
  exact integral_congr_ae (Eventually.of_forall fun y ↦ by
    dsimp only; rw [← mul_assoc, ← fourier_add, show -k + m = -(k - m) by ring])

private lemma eLpNorm_fourier_mul (m : ℤ) (p : ℝ≥0∞) {f : AddCircle T → ℂ}
    (hf : AEStronglyMeasurable f haarAddCircle) :
    eLpNorm (fun y ↦ fourier m y * f y) p haarAddCircle = eLpNorm f p haarAddCircle :=
  eLpNorm_congr_norm_ae ((fourier m).continuous.aestronglyMeasurable.mul hf) hf
    (Eventually.of_forall fun _ ↦ by simp [fourier_apply])

private lemma memLp_fourier_mul (m : ℤ) {p : ℝ≥0∞} {f : AddCircle T → ℂ}
    (hf : MemLp f p haarAddCircle) : MemLp (fun y ↦ fourier m y * f y) p haarAddCircle :=
  memLp_iff_eLpNorm_of_isFiniteMeasure.mpr <| by
    rw [eLpNorm_fourier_mul m p hf.aestronglyMeasurable]; exact hf.eLpNorm_lt_top

private lemma enorm_fourierCoeff_le_eLpNorm {p : ℝ≥0∞} (hp : 1 ≤ p) {f : AddCircle T → ℂ}
    (hf : MemLp f p haarAddCircle) (k : ℤ) : ‖fourierCoeff f k‖ₑ ≤ eLpNorm f p haarAddCircle :=
  ((by rw [fourierCoeff, eLpNorm_one_eq_lintegral_eNorm hf.aestronglyMeasurable]
       exact (eNorm_integral_le_lintegral_eNorm _).trans_eq
         (lintegral_congr fun _ ↦ by simp [fourier_apply, eNorm_eq_nnNorm]) :
    ‖fourierCoeff f k‖ₑ ≤ eLpNorm f 1 haarAddCircle)).trans (eLpNorm_le_eLpNorm_of_exponent_le hp)

private lemma norm_fourierCoeff_le_norm_lp {p : ℝ≥0∞} [hp : Fact (1 ≤ p)]
    (f : Lp ℂ p (haarAddCircle (T := T))) (k : ℤ) : ‖fourierCoeff f k‖ ≤ ‖f‖ := by
  rw [Lp.norm_def, ← ENNReal.toReal_ofReal (norm_nonneg _), ofReal_norm]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f)
    (enorm_fourierCoeff_le_eLpNorm hp.out (Lp.memLp f) k)

private lemma fourierCoeff_lp_sub {p : ℝ≥0∞} [hp : Fact (1 ≤ p)]
    (f g : Lp ℂ p (haarAddCircle (T := T))) (k : ℤ) :
    fourierCoeff (f - g) k = fourierCoeff f k - fourierCoeff g k := by
  rw [fourierCoeff_congr_ae (Lp.coeFn_sub f g),
    show ⇑f - ⇑g = ⇑f + (-1 : ℂ) • ⇑g by ext; simp [sub_eq_add_neg],
    fourierCoeff_add ((Lp.memLp f).integrable hp.out)
      (((Lp.memLp g).integrable hp.out).smul (-1 : ℂ)),
    Pi.add_apply, fourierCoeff_const_smul, smul_eq_mul]; ring

private lemma fourierCoeff_lp_smul {p : ℝ≥0∞}
    (c : ℂ) (f : Lp ℂ p (haarAddCircle (T := T))) (k : ℤ) :
    fourierCoeff (c • f) k = c * fourierCoeff f k := by
  rw [fourierCoeff_congr_ae (Lp.coeFn_smul c f), fourierCoeff_const_smul, smul_eq_mul]

private lemma fourierCoeff_fourierLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (k j : ℤ) :
    fourierCoeff (fourierLp (T := T) p k) j = Pi.single (M := fun _ : ℤ ↦ ℂ) k 1 j := by
  rw [fourierCoeff_congr_ae (coeFn_fourierLp p k), fourierCoeff_fourier]

private lemma fourierCoeff_finset_sum {ι : Type*} (s : Finset ι) (c : ι → ℂ) (g : ι → ℤ) (k : ℤ) :
    fourierCoeff (fun y : AddCircle T ↦ ∑ i ∈ s, c i • fourier (g i) y) k =
      ∑ i ∈ s, if k = g i then c i else 0 := by
  rw [show (fun y : AddCircle T ↦ ∑ i ∈ s, c i • fourier (g i) y) =
      ∑ i ∈ s, fun y : AddCircle T ↦ c i • fourier (g i) y by ext; simp,
    fourierCoeff_sum s _ (fun _ _ ↦ integrable_of_continuous (by fun_prop)), Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show (fun y : AddCircle T ↦ c i • fourier (g i) y) = c i • (fourier (g i) : AddCircle T → ℂ)
      from rfl, fourierCoeff_const_smul, fourierCoeff_fourier, smul_eq_mul]
  by_cases h : k = g i
  · subst h; simp
  · simp [h]

private lemma eLpNorm_clm_toLp_le {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (L : Lp ℂ p (haarAddCircle (T := T)) →L[ℂ] Lp ℂ p (haarAddCircle (T := T)))
    {f : AddCircle T → ℂ} (hf : MemLp f p haarAddCircle) :
    eLpNorm (L (hf.toLp f)) p haarAddCircle ≤ ‖L‖₊ * eLpNorm f p haarAddCircle := by
  have h1 := L.le_opNorm (hf.toLp f)
  rw [Lp.norm_def, Lp.norm_def, show ‖L‖ = (‖L‖₊ : ℝ≥0∞).toReal by simp, ← ENNReal.toReal_mul] at h1
  simpa only [eLpNorm_congr_ae hf.coeFn_toLp] using (ENNReal.toReal_le_toReal (Lp.eLpNorm_ne_top _)
    (ENNReal.mul_ne_top ENNReal.coe_ne_top (Lp.eLpNorm_ne_top _))).mp h1

/-- The `N`-th truncated **Riesz projection** (analytic Fourier partial sum)
`(P_{+,N} f)(x) = ∑_{k = 0}^N f̂(k) • e_k(x)` on `AddCircle T`. -/
def circleRieszProjSum (N : ℕ) (f : AddCircle T → ℂ) (x : AddCircle T) : ℂ :=
  ∑ k ∈ Finset.Icc (0 : ℤ) N, fourierCoeff f k • fourier k x

theorem circleRieszProjSum_def (N : ℕ) (f : AddCircle T → ℂ) :
    circleRieszProjSum N f =
      fun x ↦ ∑ k ∈ Finset.Icc (0 : ℤ) N, fourierCoeff f k • fourier k x := by rfl

@[grind =] theorem circleRieszProjSum_apply (N : ℕ) (f : AddCircle T → ℂ) (x : AddCircle T) :
    circleRieszProjSum N f x =
      ∑ k ∈ Finset.Icc (0 : ℤ) N, fourierCoeff f k • fourier k x := by rfl

@[simp, grind =] theorem circleRieszProjSum_zero_left (f : AddCircle T → ℂ) (x : AddCircle T) :
    circleRieszProjSum 0 f x = fourierCoeff f 0 := by simp [circleRieszProjSum]

@[simp, grind =] theorem circleRieszProjSum_zero_fun (N : ℕ) (x : AddCircle T) :
    circleRieszProjSum N (0 : AddCircle T → ℂ) x = 0 := by simp [circleRieszProjSum, fourierCoeff]

/-- Continuity of the `N`-th truncated Riesz projection `circleRieszProjSum N f`. -/
@[fun_prop] theorem continuous_circleRieszProjSum (N : ℕ) (f : AddCircle T → ℂ) :
    Continuous (circleRieszProjSum N f) := by rw [circleRieszProjSum_def]; fun_prop

@[simp] theorem circleRieszProjSum_const_smul (N : ℕ) (c : ℂ) (f : AddCircle T → ℂ)
    (x : AddCircle T) :
    circleRieszProjSum N (fun y ↦ c * f y) x = c * circleRieszProjSum N f x := by
  simp only [circleRieszProjSum_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [show (fun y ↦ c * f y) = c • f from rfl, fourierCoeff_const_smul, smul_eq_mul]; ring

/-- Additivity of `circleRieszProjSum N` for Haar-integrable functions. -/
theorem circleRieszProjSum_add (N : ℕ) {f g : AddCircle T → ℂ}
    (hf : Integrable f haarAddCircle) (hg : Integrable g haarAddCircle) (x : AddCircle T) :
    circleRieszProjSum N (f + g) x = circleRieszProjSum N f x + circleRieszProjSum N g x := by
  simp only [circleRieszProjSum_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [congr_fun (fourierCoeff_add hf hg) k, Pi.add_apply, add_smul]

/-- Subtractivity of `circleRieszProjSum N` for Haar-integrable functions. -/
theorem circleRieszProjSum_sub (N : ℕ) {f g : AddCircle T → ℂ}
    (hf : Integrable f haarAddCircle) (hg : Integrable g haarAddCircle) (x : AddCircle T) :
    circleRieszProjSum N (f - g) x = circleRieszProjSum N f x - circleRieszProjSum N g x := by
  rw [show f - g = f + (fun y ↦ (-1 : ℂ) * g y) by ext; simp [sub_eq_add_neg],
    circleRieszProjSum_add N hf (hg.const_mul (-1)), circleRieszProjSum_const_smul]; ring

/-- Almost-everywhere congruence for `circleRieszProjSum N`. -/
theorem circleRieszProjSum_congr_ae (N : ℕ) {f g : AddCircle T → ℂ}
    (hfg : f =ᵐ[haarAddCircle] g) (x : AddCircle T) :
    circleRieszProjSum N f x = circleRieszProjSum N g x :=
  Finset.sum_congr rfl fun k _ ↦
    congrArg (· • fourier k x) (congr_fun (fourierCoeff_congr_ae hfg) k)

/-- Exact evaluation of `circleRieszProjSum N` on a Fourier monomial `fourier k`. -/
theorem circleRieszProjSum_fourier (N : ℕ) (k : ℤ) (x : AddCircle T) :
    circleRieszProjSum N (fourier k) x = if 0 ≤ k ∧ k ≤ N then fourier k x else 0 := by
  simp [circleRieszProjSum_apply, fourierCoeff_fourier, Pi.single_apply]

/-- Step recurrence for `circleRieszProjSum (N + 1)`. -/
theorem circleRieszProjSum_succ (N : ℕ) (f : AddCircle T → ℂ) (x : AddCircle T) :
    circleRieszProjSum (N + 1) f x =
      circleRieszProjSum N f x +
        fourierCoeff f ((N + 1 : ℕ) : ℤ) * fourier ((N + 1 : ℕ) : ℤ) x := by
  simp only [circleRieszProjSum_apply, smul_eq_mul]
  rw [show Finset.Icc (0 : ℤ) ((N + 1 : ℕ) : ℤ) =
      insert ((N + 1 : ℕ) : ℤ) (Finset.Icc (0 : ℤ) N) by ext k; simp; omega,
    Finset.sum_insert (by simp), add_comm]

/-- Fourier coefficients of the truncated Riesz projection `circleRieszProjSum N f`. -/
theorem fourierCoeff_circleRieszProjSum (N : ℕ) (f : AddCircle T → ℂ) (k : ℤ) :
    fourierCoeff (circleRieszProjSum N f) k = if 0 ≤ k ∧ k ≤ N then fourierCoeff f k else 0 := by
  rw [circleRieszProjSum_def, fourierCoeff_finset_sum]; simp

/-- **Modulation identity for even truncated Riesz projections**:
`P_{+, 2M} f(x) = e_M(x) * S_M(e_{-M} f)(x)`. -/
theorem circleRieszProjSum_two_mul_eq_fourier_mul_circlePartialSum (M : ℕ)
    (f : AddCircle T → ℂ) (x : AddCircle T) :
    circleRieszProjSum (2 * M) f x =
      fourier (M : ℤ) x * circlePartialSum M (fun y ↦ fourier (-(M : ℤ)) y * f y) x := by
  rw [circleRieszProjSum_apply, circlePartialSum_apply, Finset.mul_sum]
  refine Finset.sum_nbij (fun k ↦ k - (M : ℤ))
    (fun k hk ↦ by rw [Finset.mem_Icc] at hk ⊢; omega)
    (fun _ _ _ _ hab ↦ by dsimp only at hab; omega)
    (fun j hj ↦ ⟨j + (M : ℤ), Finset.mem_coe.mpr (Finset.mem_Icc.mpr (by
      rw [Finset.mem_coe, Finset.mem_Icc] at hj; omega)), by dsimp only; omega⟩)
    (fun k _ ↦ by
      rw [fourierCoeff_fourier_mul, show k - (M : ℤ) - -(M : ℤ) = k by ring,
        smul_eq_mul, smul_eq_mul, ← mul_assoc, ← fourier_add,
        show (M : ℤ) + (k - (M : ℤ)) = k by ring, mul_comm])

/-- **Inverse modulation identity**: `S_N f(x) = e_{-N}(x) * P_{+, 2N}(e_N f)(x)`. -/
theorem circlePartialSum_eq_fourier_mul_circleRieszProjSum (N : ℕ)
    (f : AddCircle T → ℂ) (x : AddCircle T) :
    circlePartialSum N f x =
      fourier (-(N : ℤ)) x * circleRieszProjSum (2 * N) (fun y ↦ fourier (N : ℤ) y * f y) x := by
  rw [circleRieszProjSum_two_mul_eq_fourier_mul_circlePartialSum, ← mul_assoc, ← fourier_add,
    neg_add_cancel, fourier_zero, one_mul]
  congr 1; ext y; rw [← mul_assoc, ← fourier_add, neg_add_cancel, fourier_zero, one_mul]

/-- The `N`-th symmetric partial sum of the **periodic conjugate function** (periodic Hilbert
transform) `(\tilde{S}_N f)(x) = ∑_{k = -N}^N (-i sgn(k)) f̂(k) e_k(x)` on `AddCircle T`. -/
def circleConjPartialSum (N : ℕ) (f : AddCircle T → ℂ) (x : AddCircle T) : ℂ :=
  ∑ k ∈ Finset.Icc (-(N : ℤ)) N, (-Complex.I * (k.sign : ℂ)) * fourierCoeff f k • fourier k x

theorem circleConjPartialSum_def (N : ℕ) (f : AddCircle T → ℂ) :
    circleConjPartialSum N f = fun x ↦
      ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
        (-Complex.I * (k.sign : ℂ)) * fourierCoeff f k • fourier k x := by rfl

@[grind =] theorem circleConjPartialSum_apply (N : ℕ) (f : AddCircle T → ℂ) (x : AddCircle T) :
    circleConjPartialSum N f x =
      ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
        (-Complex.I * (k.sign : ℂ)) * fourierCoeff f k • fourier k x := by rfl

@[simp, grind =] theorem circleConjPartialSum_zero_left (f : AddCircle T → ℂ) (x : AddCircle T) :
    circleConjPartialSum 0 f x = 0 := by simp [circleConjPartialSum]

@[simp, grind =] theorem circleConjPartialSum_zero_fun (N : ℕ) (x : AddCircle T) :
    circleConjPartialSum N (0 : AddCircle T → ℂ) x = 0 := by
  simp [circleConjPartialSum, fourierCoeff]

/-- Continuity of the `N`-th conjugate Fourier partial sum `circleConjPartialSum N f`. -/
@[fun_prop] theorem continuous_circleConjPartialSum (N : ℕ) (f : AddCircle T → ℂ) :
    Continuous (circleConjPartialSum N f) := by rw [circleConjPartialSum_def]; fun_prop

@[simp] theorem circleConjPartialSum_const_smul (N : ℕ) (c : ℂ) (f : AddCircle T → ℂ)
    (x : AddCircle T) :
    circleConjPartialSum N (fun y ↦ c * f y) x = c * circleConjPartialSum N f x := by
  simp only [circleConjPartialSum_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [show (fun y ↦ c * f y) = c • f from rfl, fourierCoeff_const_smul, smul_eq_mul]; ring

/-- Additivity of `circleConjPartialSum N` for Haar-integrable functions. -/
theorem circleConjPartialSum_add (N : ℕ) {f g : AddCircle T → ℂ}
    (hf : Integrable f haarAddCircle) (hg : Integrable g haarAddCircle) (x : AddCircle T) :
    circleConjPartialSum N (f + g) x =
      circleConjPartialSum N f x + circleConjPartialSum N g x := by
  simp only [circleConjPartialSum_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [congr_fun (fourierCoeff_add hf hg) k, Pi.add_apply, add_smul, mul_add]

/-- Subtractivity of `circleConjPartialSum N` for Haar-integrable functions. -/
theorem circleConjPartialSum_sub (N : ℕ) {f g : AddCircle T → ℂ}
    (hf : Integrable f haarAddCircle) (hg : Integrable g haarAddCircle) (x : AddCircle T) :
    circleConjPartialSum N (f - g) x =
      circleConjPartialSum N f x - circleConjPartialSum N g x := by
  rw [show f - g = f + (fun y ↦ (-1 : ℂ) * g y) by ext; simp [sub_eq_add_neg],
    circleConjPartialSum_add N hf (hg.const_mul (-1)), circleConjPartialSum_const_smul]; ring

/-- Almost-everywhere congruence for `circleConjPartialSum N`. -/
theorem circleConjPartialSum_congr_ae (N : ℕ) {f g : AddCircle T → ℂ}
    (hfg : f =ᵐ[haarAddCircle] g) (x : AddCircle T) :
    circleConjPartialSum N f x = circleConjPartialSum N g x :=
  Finset.sum_congr rfl fun k _ ↦ by rw [congr_fun (fourierCoeff_congr_ae hfg) k]

/-- Exact evaluation of `circleConjPartialSum N` on a Fourier monomial `fourier k`. -/
theorem circleConjPartialSum_fourier (N : ℕ) (k : ℤ) (x : AddCircle T) :
    circleConjPartialSum N (fourier k) x =
      if k.natAbs ≤ N then (-Complex.I * (k.sign : ℂ)) * fourier k x else 0 := by
  simp [circleConjPartialSum_apply, fourierCoeff_fourier, Pi.single_apply,
    show (-(N : ℤ) ≤ k ∧ k ≤ N) ↔ k.natAbs ≤ N by omega]

/-- **Exact algebraic identity** `\tilde{S}_N f(x) = -i (2 P_{+,N} f(x) - S_N f(x) - f̂(0))`. -/
theorem circleConjPartialSum_eq_neg_I_mul (N : ℕ) (f : AddCircle T → ℂ) (x : AddCircle T) :
    circleConjPartialSum N f x =
      (-Complex.I) *
        (2 * circleRieszProjSum N f x - circlePartialSum N f x - fourierCoeff f 0) := by
  have hR : circleRieszProjSum N f x = ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
      if 0 ≤ k then fourierCoeff f k * fourier k x else 0 := by
    rw [circleRieszProjSum_apply, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ by simp [smul_eq_mul]
    ext k; simp only [Finset.mem_Icc, Finset.mem_filter]; omega
  have h0 : fourierCoeff f 0 = ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
      if k = 0 then fourierCoeff f k * fourier k x else 0 := by
    rw [Finset.sum_ite_eq']; simp [Finset.mem_Icc]
  rw [circleConjPartialSum_apply, hR, circlePartialSum_apply, h0, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · simp only [not_le.mpr hk, hk.ne, ↓reduceIte, Int.sign_eq_neg_one_of_neg hk, Int.cast_neg,
      Int.cast_one, smul_eq_mul]; ring
  · simp only [le_refl, ↓reduceIte, Int.sign_zero, Int.cast_zero, mul_zero, zero_mul, fourier_zero,
      mul_one, smul_eq_mul]; ring
  · simp only [hk.le, hk.ne', ↓reduceIte, Int.sign_eq_one_of_pos hk, Int.cast_one, smul_eq_mul]
    ring

/-- The symmetric Fourier partial sum of a real-valued function has zero imaginary part. -/
theorem circlePartialSum_ofReal_im (N : ℕ) (f : AddCircle T → ℝ) (x : AddCircle T) :
    (circlePartialSum N (fun y ↦ (f y : ℂ)) x).im = 0 := by
  have hfc (k : ℤ) : conj (fourierCoeff (fun y ↦ (f y : ℂ)) k) =
      fourierCoeff (fun y ↦ (f y : ℂ)) (-k) := by
    simp only [fourierCoeff, smul_eq_mul, ← integral_conj]
    exact integral_congr_ae (Eventually.of_forall fun y ↦ by
      dsimp only; rw [map_mul, ← fourier_neg, neg_neg, Complex.conj_ofReal])
  have hconj : conj (circlePartialSum N (fun y ↦ (f y : ℂ)) x) =
      circlePartialSum N (fun y ↦ (f y : ℂ)) x := by
    rw [circlePartialSum_apply, map_sum]
    refine Finset.sum_nbij (fun k ↦ -k)
      (fun k hk ↦ by rw [Finset.mem_Icc] at hk ⊢; omega)
      (fun _ _ _ _ hab ↦ by dsimp only at hab; omega)
      (fun k hk ↦ ⟨-k, Finset.mem_coe.mpr (Finset.mem_Icc.mpr (by
        rw [Finset.mem_coe, Finset.mem_Icc] at hk; omega)), neg_neg k⟩)
      (fun k _ ↦ by rw [smul_eq_mul, smul_eq_mul, map_mul, ← fourier_neg, hfc])
  exact Complex.conj_eq_iff_im.mp hconj

/-- Pointwise domination of any subsequence maximal partial sum by `carlesonMaximalOperator`. -/
theorem iSup_circlePartialSum_comp_le_carlesonMaximalOperator (n : ℕ → ℕ)
    (f : AddCircle T → ℂ) (x : AddCircle T) :
    (⨆ k : ℕ, ‖circlePartialSum (n k) f x‖ₑ) ≤ carlesonMaximalOperator f x :=
  iSup_le fun k ↦ le_carlesonMaximalOperator (n k) f x

private lemma circleRieszProjSum_eq_circlePartialSum_of_fc {f g : AddCircle T → ℂ}
    (hfc : ∀ k : ℤ, fourierCoeff g k = if 0 ≤ k then fourierCoeff f k else 0) (N : ℕ)
    (x : AddCircle T) : circleRieszProjSum N f x = circlePartialSum N g x := by
  rw [circlePartialSum_apply, circleRieszProjSum_apply]
  simp_rw [hfc, smul_ite, smul_zero, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ by simp [smul_eq_mul, mul_comm]
  ext k; simp only [Finset.mem_Icc, Finset.mem_filter]; omega

private lemma circleConjPartialSum_eq_circlePartialSum_of_fc {f h : AddCircle T → ℂ}
    (hfc : ∀ k : ℤ, fourierCoeff h k = (-Complex.I * (k.sign : ℂ)) * fourierCoeff f k) (N : ℕ)
    (x : AddCircle T) : circleConjPartialSum N f x = circlePartialSum N h x := by
  rw [circleConjPartialSum_apply, circlePartialSum_apply]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [hfc k, smul_eq_mul, smul_eq_mul]; ring

/-! #### Bundled Partial-Sum Operators on `Lp ℂ p haarAddCircle` (under standard Lean axioms) -/

/-- Bundled `N`-th symmetric Fourier partial sum on `Lp ℂ p (haarAddCircle (T := T))`. -/
def circlePartialSumLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (N : ℕ)
    (f : Lp ℂ p (haarAddCircle (T := T))) : Lp ℂ p (haarAddCircle (T := T)) :=
  ContinuousMap.toLp p haarAddCircle ℂ ⟨circlePartialSum N f, continuous_circlePartialSum N f⟩

/-- Almost-everywhere evaluation of the bundled `Lp` partial sum `circlePartialSumLp p N f`. -/
theorem coeFn_circlePartialSumLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (N : ℕ)
    (f : Lp ℂ p (haarAddCircle (T := T))) :
    ⇑(circlePartialSumLp p N f) =ᵐ[haarAddCircle] circlePartialSum N f :=
  ContinuousMap.coeFn_toLp haarAddCircle ⟨circlePartialSum N f, continuous_circlePartialSum N f⟩

/-- Bundled `N`-th truncated Riesz projection on `Lp ℂ p (haarAddCircle (T := T))`. -/
def circleRieszProjSumLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (N : ℕ)
    (f : Lp ℂ p (haarAddCircle (T := T))) : Lp ℂ p (haarAddCircle (T := T)) :=
  ContinuousMap.toLp p haarAddCircle ℂ ⟨circleRieszProjSum N f, continuous_circleRieszProjSum N f⟩

/-- Almost-everywhere evaluation of the bundled `Lp` Riesz projection `circleRieszProjSumLp`. -/
theorem coeFn_circleRieszProjSumLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (N : ℕ)
    (f : Lp ℂ p (haarAddCircle (T := T))) :
    ⇑(circleRieszProjSumLp p N f) =ᵐ[haarAddCircle] circleRieszProjSum N f :=
  ContinuousMap.coeFn_toLp haarAddCircle ⟨circleRieszProjSum N f, continuous_circleRieszProjSum N f⟩

/-- Bundled `N`-th conjugate Fourier partial sum on `Lp ℂ p (haarAddCircle (T := T))`. -/
def circleConjPartialSumLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (N : ℕ)
    (f : Lp ℂ p (haarAddCircle (T := T))) : Lp ℂ p (haarAddCircle (T := T)) :=
  ContinuousMap.toLp p haarAddCircle ℂ
    ⟨circleConjPartialSum N f, continuous_circleConjPartialSum N f⟩

/-- Almost-everywhere evaluation of the bundled `Lp` conjugate sum `circleConjPartialSumLp`. -/
theorem coeFn_circleConjPartialSumLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (N : ℕ)
    (f : Lp ℂ p (haarAddCircle (T := T))) :
    ⇑(circleConjPartialSumLp p N f) =ᵐ[haarAddCircle] circleConjPartialSum N f :=
  ContinuousMap.coeFn_toLp haarAddCircle
    ⟨circleConjPartialSum N f, continuous_circleConjPartialSum N f⟩

private lemma circleRieszProjSumLp_add (p : ℝ≥0∞) [hp : Fact (1 ≤ p)] (N : ℕ)
    (f g : Lp ℂ p (haarAddCircle (T := T))) :
    circleRieszProjSumLp p N (f + g) = circleRieszProjSumLp p N f + circleRieszProjSumLp p N g := by
  apply Lp.ext
  filter_upwards [coeFn_circleRieszProjSumLp p N (f + g),
    Lp.coeFn_add (circleRieszProjSumLp p N f) (circleRieszProjSumLp p N g),
    coeFn_circleRieszProjSumLp p N f, coeFn_circleRieszProjSumLp p N g] with x hfg hadd hf hg
  rw [hfg, hadd, Pi.add_apply, hf, hg, circleRieszProjSum_congr_ae N (Lp.coeFn_add f g) x,
    circleRieszProjSum_add N ((Lp.memLp f).integrable hp.out) ((Lp.memLp g).integrable hp.out) x]

private lemma circleRieszProjSumLp_smul (p : ℝ≥0∞) [Fact (1 ≤ p)] (N : ℕ) (c : ℂ)
    (f : Lp ℂ p (haarAddCircle (T := T))) :
    circleRieszProjSumLp p N (c • f) = c • circleRieszProjSumLp p N f := by
  apply Lp.ext
  filter_upwards [coeFn_circleRieszProjSumLp p N (c • f),
    Lp.coeFn_smul c (circleRieszProjSumLp p N f),
    coeFn_circleRieszProjSumLp p N f] with x hcf hsm hf
  rw [hcf, hsm, Pi.smul_apply, hf, circleRieszProjSum_congr_ae N (Lp.coeFn_smul c f) x, smul_eq_mul]
  exact circleRieszProjSum_const_smul N c f x

private lemma circleRieszProjSumLp_sub (p : ℝ≥0∞) [Fact (1 ≤ p)] (N : ℕ)
    (f g : Lp ℂ p (haarAddCircle (T := T))) :
    circleRieszProjSumLp p N (f - g) = circleRieszProjSumLp p N f - circleRieszProjSumLp p N g := by
  rw [show f - g = f + (-1 : ℂ) • g by module, circleRieszProjSumLp_add,
    circleRieszProjSumLp_smul]; module

private lemma circleRieszProjSumLp_fourierLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (N : ℕ) (k : ℤ) :
    circleRieszProjSumLp p N (fourierLp (T := T) p k) =
      if 0 ≤ k ∧ k ≤ N then fourierLp p k else 0 := by
  apply Lp.ext; split_ifs with hk
  · filter_upwards [coeFn_circleRieszProjSumLp p N (fourierLp p k),
      coeFn_fourierLp (T := T) p k] with x hx hfk
    rw [hx, hfk, circleRieszProjSum_congr_ae N (coeFn_fourierLp p k) x,
      circleRieszProjSum_fourier]; simp [hk]
  · filter_upwards [coeFn_circleRieszProjSumLp p N (fourierLp p k),
      Lp.coeFn_zero ℂ p (haarAddCircle (T := T))] with x hx h0
    rw [hx, h0, Pi.zero_apply, circleRieszProjSum_congr_ae N (coeFn_fourierLp p k) x,
      circleRieszProjSum_fourier]; simp [hk]

private lemma circleConjPartialSumLp_eq (p : ℝ≥0∞) [Fact (1 ≤ p)] (N : ℕ)
    (f : Lp ℂ p (haarAddCircle (T := T))) :
    circleConjPartialSumLp p N f =
      (-Complex.I) • ((2 : ℂ) • circleRieszProjSumLp p N f - circlePartialSumLp p N f -
        fourierCoeff f 0 • fourierLp p 0) := by
  apply Lp.ext
  filter_upwards [coeFn_circleConjPartialSumLp p N f,
    Lp.coeFn_smul (-Complex.I) ((2 : ℂ) • circleRieszProjSumLp p N f - circlePartialSumLp p N f -
      fourierCoeff f 0 • fourierLp p 0),
    Lp.coeFn_sub ((2 : ℂ) • circleRieszProjSumLp p N f - circlePartialSumLp p N f)
      (fourierCoeff f 0 • fourierLp p 0),
    Lp.coeFn_sub ((2 : ℂ) • circleRieszProjSumLp p N f) (circlePartialSumLp p N f),
    Lp.coeFn_smul (2 : ℂ) (circleRieszProjSumLp p N f),
    Lp.coeFn_smul (fourierCoeff f 0) (fourierLp (T := T) p 0),
    coeFn_circleRieszProjSumLp p N f, coeFn_circlePartialSumLp p N f,
    coeFn_fourierLp (T := T) p 0] with x hc h1 h2 h3 h4 h5 hR hS h0
  rw [hc, h1, Pi.smul_apply, h2, Pi.sub_apply, h3, Pi.sub_apply, h4, Pi.smul_apply, h5,
    Pi.smul_apply, hR, hS, h0, fourier_zero, circleConjPartialSum_eq_neg_I_mul]; simp [smul_eq_mul]

private lemma circleCesaroMean_eq_finset_sum (M : ℕ) (f : AddCircle T → ℂ) :
    circleCesaroMean M f = fun y ↦ ∑ k ∈ Finset.Ioo (-(M : ℤ)) M,
      (((1 - |(k : ℝ)| / (M : ℝ) : ℝ) : ℂ) * fourierCoeff f k) • fourier k y := by
  ext y; rw [circleCesaroMean_eq_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by simp [smul_eq_mul]; ring

private lemma circlePartialSum_circleCesaroMean_eq (M : ℕ) {N : ℕ} (hMN : M ≤ N)
    (f : AddCircle T → ℂ) (x : AddCircle T) :
    circlePartialSum N (circleCesaroMean M f) x = circleCesaroMean M f x := by
  rw [circleCesaroMean_eq_finset_sum]
  exact circlePartialSum_eq_self_of_finset_sum _ _
    (Finset.sup_le fun k hk ↦ by rw [Finset.mem_Ioo] at hk; omega) x

private lemma circleRieszProjSum_circleCesaroMean_eq (M : ℕ) {N : ℕ} (hMN : M ≤ N)
    (f : AddCircle T → ℂ) (x : AddCircle T) :
    circleRieszProjSum N (circleCesaroMean M f) x =
      circleRieszProjSum M (circleCesaroMean M f) x := by
  rw [circleRieszProjSum_apply, circleRieszProjSum_apply]
  refine (Finset.sum_subset (Finset.Icc_subset_Icc_right (by exact_mod_cast hMN))
    fun k hk hnot ↦ ?_).symm
  rw [Finset.mem_Icc] at hk hnot
  rw [circleCesaroMean_eq_finset_sum, fourierCoeff_finset_sum,
    Finset.sum_eq_zero fun j hj ↦ by simp [show k ≠ j from by rw [Finset.mem_Ioo] at hj; omega],
    zero_smul]

end RieszAndConjPartialSums

/-! ### 2. standard Lean axioms $L^2$ Operators, Base-Case Witness, and $L^1$ Sharpness -/

section StandardAxiomsL2AndSharpness

variable {T : ℝ} [hT : Fact (0 < T)]

private lemma memℓp_mul_of_norm_le_one (m : ℤ → ℂ) (hm : ∀ k, ‖m k‖ ≤ 1)
    (x : lp (fun _ : ℤ ↦ ℂ) 2) : Memℓp (fun k ↦ m k * x k) 2 := by
  have h2pos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  exact memℓp_gen <| (x.memℓp.summable h2pos).of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦
    Real.rpow_le_rpow (norm_nonneg _)
      (by rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hm k)) h2pos.le

private def lpDiagonalCLM (m : ℤ → ℂ) (hm : ∀ k, ‖m k‖ ≤ 1) :
    lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨fun k ↦ m k * x k, memℓp_mul_of_norm_le_one m hm x⟩
      map_add' := fun x y ↦ by ext k; exact mul_add (m k) (x k) (y k)
      map_smul' := fun c x ↦ by ext k; exact mul_left_comm (m k) c (x k) }
    1 fun x ↦ by
      rw [one_mul]; have h2pos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
      refine lp.norm_le_of_tsum_le h2pos (norm_nonneg x) ?_
      rw [lp.norm_rpow_eq_tsum h2pos x]
      refine Summable.tsum_le_tsum (fun k ↦ ?_)
        ((memℓp_mul_of_norm_le_one m hm x).summable h2pos) (x.memℓp.summable h2pos)
      change ‖m k * x k‖ ^ (2 : ℝ≥0∞).toReal ≤ ‖x k‖ ^ (2 : ℝ≥0∞).toReal
      exact Real.rpow_le_rpow (norm_nonneg _)
        (by rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hm k)) h2pos.le

private def fourierMultiplierL2 (m : ℤ → ℂ) (hm : ∀ k, ‖m k‖ ≤ 1) :
    Lp ℂ 2 (haarAddCircle (T := T)) →L[ℂ] Lp ℂ 2 (haarAddCircle (T := T)) :=
  ((@fourierBasis T hT).repr.symm.toLinearIsometry.toContinuousLinearMap.comp
    (lpDiagonalCLM m hm)).comp (@fourierBasis T hT).repr.toLinearIsometry.toContinuousLinearMap

private lemma fourierCoeff_fourierMultiplierL2 (m : ℤ → ℂ) (hm : ∀ k, ‖m k‖ ≤ 1)
    (f : Lp ℂ 2 (haarAddCircle (T := T))) (k : ℤ) :
    fourierCoeff (fourierMultiplierL2 m hm f) k = m k * fourierCoeff f k := by
  rw [← fourierBasis_repr, ← fourierBasis_repr, fourierMultiplierL2,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  change ((@fourierBasis T hT).repr ((@fourierBasis T hT).repr.symm
      (lpDiagonalCLM m hm ((@fourierBasis T hT).repr f)))) k =
    m k * (@fourierBasis T hT).repr f k
  rw [LinearIsometryEquiv.apply_symm_apply]; rfl

private lemma norm_fourierMultiplierL2_le (m : ℤ → ℂ) (hm : ∀ k, ‖m k‖ ≤ 1)
    (f : Lp ℂ 2 (haarAddCircle (T := T))) : ‖fourierMultiplierL2 m hm f‖ ≤ ‖f‖ := by
  rw [fourierMultiplierL2, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  change ‖(@fourierBasis T hT).repr.symm (lpDiagonalCLM m hm ((@fourierBasis T hT).repr f))‖ ≤ ‖f‖
  rw [LinearIsometryEquiv.norm_map]
  exact ((lpDiagonalCLM m hm).le_opNorm _).trans <|
    (mul_le_mul_of_nonneg_right (LinearMap.mkContinuous_norm_le _ zero_le_one _)
      (norm_nonneg _)).trans_eq (by rw [one_mul, LinearIsometryEquiv.norm_map])

private lemma eq_of_fourierCoeff_eq_L2 {f g : Lp ℂ 2 (haarAddCircle (T := T))}
    (h : ∀ k : ℤ, fourierCoeff f k = fourierCoeff g k) : f = g :=
  (@fourierBasis T hT).repr.injective <| by ext k; rw [fourierBasis_repr, fourierBasis_repr, h k]

/-- The (under standard Lean axioms) $L^2(\mathrm{AddCircle}\ T)$ **Riesz projection** `P_+`, acting
as the Fourier
multiplier `k ↦ 1_{k ≥ 0}` via Parseval's isomorphism `fourierBasis`. -/
def circleRieszProjL2 :
    Lp ℂ 2 (haarAddCircle (T := T)) →L[ℂ] Lp ℂ 2 (haarAddCircle (T := T)) :=
  fourierMultiplierL2 (fun k ↦ if 0 ≤ k then 1 else 0) (fun k ↦ by split_ifs <;> simp)

/-- Fourier coefficients of the $L^2$ Riesz projection `circleRieszProjL2 f`. -/
theorem fourierCoeff_circleRieszProjL2 (f : Lp ℂ 2 (haarAddCircle (T := T))) (k : ℤ) :
    fourierCoeff (circleRieszProjL2 f) k = if 0 ≤ k then fourierCoeff f k else 0 := by
  rw [circleRieszProjL2, fourierCoeff_fourierMultiplierL2]; split_ifs <;> simp

/-- Contraction bound for the $L^2$ Riesz projection: `‖circleRieszProjL2 f‖ ≤ ‖f‖`. -/
theorem norm_circleRieszProjL2_le (f : Lp ℂ 2 (haarAddCircle (T := T))) :
    ‖circleRieszProjL2 f‖ ≤ ‖f‖ := norm_fourierMultiplierL2_le _ _ f

/-- Idempotence of the $L^2$ Riesz projection: `P_+ (P_+ f) = P_+ f`. -/
@[simp] theorem circleRieszProjL2_idempotent (f : Lp ℂ 2 (haarAddCircle (T := T))) :
    circleRieszProjL2 (circleRieszProjL2 f) = circleRieszProjL2 f :=
  eq_of_fourierCoeff_eq_L2 fun k ↦ by
    rw [fourierCoeff_circleRieszProjL2, fourierCoeff_circleRieszProjL2]; split_ifs <;> rfl

/-- Action of the $L^2$ Riesz projection on Fourier monomials `fourierLp 2 k`. -/
theorem circleRieszProjL2_fourierLp (k : ℤ) :
    circleRieszProjL2 (fourierLp (T := T) 2 k) = if 0 ≤ k then fourierLp 2 k else 0 :=
  eq_of_fourierCoeff_eq_L2 fun j ↦ by
    rw [fourierCoeff_circleRieszProjL2, fourierCoeff_fourierLp]
    split_ifs with hj hk hk
    · rw [fourierCoeff_fourierLp]
    · rw [fourierCoeff_congr_ae (Lp.coeFn_zero ℂ 2 haarAddCircle)]
      simp [fourierCoeff, Pi.single_eq_of_ne (show j ≠ k by omega)]
    · rw [fourierCoeff_fourierLp, Pi.single_eq_of_ne (show j ≠ k by omega)]
    · rw [fourierCoeff_congr_ae (Lp.coeFn_zero ℂ 2 haarAddCircle)]; simp [fourierCoeff]

/-- The (under standard Lean axioms) $L^2(\mathrm{AddCircle}\ T)$ **periodic Hilbert transform**
(conjugate function
operator), acting as the Fourier multiplier `k ↦ -i sgn(k)` via Parseval's isomorphism. -/
def circleHilbertTransformL2 :
    Lp ℂ 2 (haarAddCircle (T := T)) →L[ℂ] Lp ℂ 2 (haarAddCircle (T := T)) :=
  fourierMultiplierL2 (fun k ↦ -Complex.I * (k.sign : ℂ)) fun k ↦ by
    rcases lt_trichotomy k 0 with hk | rfl | hk
    · simp [Int.sign_eq_neg_one_of_neg hk]
    · simp
    · simp [Int.sign_eq_one_of_pos hk]

/-- Fourier coefficients of the $L^2$ periodic Hilbert transform `circleHilbertTransformL2 f`. -/
theorem fourierCoeff_circleHilbertTransformL2 (f : Lp ℂ 2 (haarAddCircle (T := T))) (k : ℤ) :
    fourierCoeff (circleHilbertTransformL2 f) k = (-Complex.I * (k.sign : ℂ)) * fourierCoeff f k :=
  fourierCoeff_fourierMultiplierL2 _ _ f k

/-- Contraction bound for the $L^2$ periodic Hilbert transform. -/
theorem norm_circleHilbertTransformL2_le (f : Lp ℂ 2 (haarAddCircle (T := T))) :
    ‖circleHilbertTransformL2 f‖ ≤ ‖f‖ := norm_fourierMultiplierL2_le _ _ f

/-- Action of the $L^2$ periodic Hilbert transform on Fourier monomials `fourierLp 2 k`. -/
theorem circleHilbertTransformL2_fourierLp (k : ℤ) :
    circleHilbertTransformL2 (fourierLp (T := T) 2 k) =
      (-Complex.I * (k.sign : ℂ)) • fourierLp 2 k :=
  eq_of_fourierCoeff_eq_L2 fun j ↦ by
    rw [fourierCoeff_circleHilbertTransformL2, fourierCoeff_lp_smul, fourierCoeff_fourierLp]
    by_cases hjk : j = k <;> simp [hjk, Pi.single_eq_of_ne]

/-- Involution identity for the $L^2$ periodic Hilbert transform:
`H̃ (H̃ f) = -(f - f̂(0) • e_0)`. -/
theorem circleHilbertTransformL2_comp_self (f : Lp ℂ 2 (haarAddCircle (T := T))) :
    circleHilbertTransformL2 (circleHilbertTransformL2 f) =
      -(f - fourierCoeff f 0 • fourierLp 2 0) :=
  eq_of_fourierCoeff_eq_L2 fun k ↦ by
    rw [fourierCoeff_circleHilbertTransformL2, fourierCoeff_circleHilbertTransformL2,
      show -(f - fourierCoeff f 0 • fourierLp (T := T) 2 0) =
        (-1 : ℂ) • (f - fourierCoeff f 0 • fourierLp 2 0) by simp,
      fourierCoeff_lp_smul, fourierCoeff_lp_sub, fourierCoeff_lp_smul, fourierCoeff_fourierLp]
    rcases lt_trichotomy k 0 with hk | rfl | hk
    · simp [Int.sign_eq_neg_one_of_neg hk, hk.ne]; ring_nf; simp [Complex.I_sq]
    · simp
    · simp [Int.sign_eq_one_of_pos hk, hk.ne']; ring_nf; simp [Complex.I_sq]

/-- Concrete witness under standard Lean axioms: for `N ≥ 1`, `P_{+,N}(e_1 + 2 e_{-2}) = e_1`. -/
theorem circleRieszProjSum_fourier_witness {N : ℕ} (hN : 1 ≤ N) (x : AddCircle T) :
    circleRieszProjSum N (fun y : AddCircle T ↦ fourier 1 y + (2 : ℂ) * fourier (-2) y) x =
      fourier 1 x := by
  rw [show (fun y : AddCircle T ↦ fourier 1 y + (2 : ℂ) * fourier (-2) y) =
      (fun y ↦ fourier 1 y) + (fun y ↦ (2 : ℂ) * fourier (-2) y) from rfl,
    circleRieszProjSum_add N (integrable_of_continuous (fourier 1).continuous)
      (integrable_of_continuous (by fun_prop)),
    circleRieszProjSum_const_smul, circleRieszProjSum_fourier, circleRieszProjSum_fourier]
  simp [show (1 : ℤ) ≤ (N : ℤ) by exact_mod_cast hN]

/-- **$p = 1$ sharpness for `circleRieszProjSum`**: no uniform $L^1$ bound exists on
`AddCircle T`, deduced unconditionally from `not_exists_eLpNorm_one_circlePartialSum_le`. -/
theorem not_exists_eLpNorm_one_circleRieszProjSum_le :
    ¬ ∃ C : ℝ≥0, ∀ f : AddCircle T → ℂ, MemLp f 1 haarAddCircle →
      ∀ N : ℕ, eLpNorm (circleRieszProjSum N f) 1 haarAddCircle ≤
        C * eLpNorm f 1 haarAddCircle := by
  rintro ⟨C, hC⟩
  refine not_exists_eLpNorm_one_circlePartialSum_le (T := T) ⟨C, fun f hf N ↦ ?_⟩
  rw [funext (circlePartialSum_eq_fourier_mul_circleRieszProjSum N f),
    eLpNorm_fourier_mul _ _ (continuous_circleRieszProjSum _ _).aestronglyMeasurable]
  exact (hC _ (memLp_fourier_mul (N : ℤ) hf) (2 * N)).trans_eq
    (by rw [eLpNorm_fourier_mul _ _ hf.aestronglyMeasurable])

end StandardAxiomsL2AndSharpness

/-! ### 3. M. Riesz Theorem for Partial Sums, Riesz Projection, and Hilbert Transform -/

section MRieszCorollaries

variable {T : ℝ} [hT : Fact (0 < T)]

/-- **Uniform $L^p$ boundedness of truncated Riesz projections** (`1 < p < ∞`). -/
theorem carleson_hunt_eLpNorm_circleRieszProjSum_le {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ∞) :
    ∃ C : ℝ≥0, ∀ (N : ℕ) (f : AddCircle T → ℂ), MemLp f p haarAddCircle →
      eLpNorm (circleRieszProjSum N f) p haarAddCircle ≤ C * eLpNorm f p haarAddCircle := by
  obtain ⟨C, hC⟩ := carleson_hunt_eLpNorm_circlePartialSum_le (T := T) hp hp_top
  refine ⟨C + 1, fun N f hf ↦ ?_⟩
  have heven (M : ℕ) :
      eLpNorm (circleRieszProjSum (2 * M) f) p haarAddCircle ≤ C * eLpNorm f p haarAddCircle := by
    rw [funext (circleRieszProjSum_two_mul_eq_fourier_mul_circlePartialSum M f),
      eLpNorm_fourier_mul _ _ (continuous_circlePartialSum _ _).aestronglyMeasurable]
    exact (hC _ (memLp_fourier_mul (-(M : ℤ)) hf) M).trans_eq
      (by rw [eLpNorm_fourier_mul _ _ hf.aestronglyMeasurable])
  rcases Nat.even_or_odd' N with ⟨M, rfl | rfl⟩
  · exact (heven M).trans (mul_le_mul_left (ENNReal.coe_le_coe.mpr (le_add_right le_rfl)) _)
  · have htail : eLpNorm (fun x : AddCircle T ↦ fourierCoeff f ((2 * M + 1 : ℕ) : ℤ) *
        fourier ((2 * M + 1 : ℕ) : ℤ) x) p haarAddCircle ≤ eLpNorm f p haarAddCircle := by
      rw [eLpNorm_congr_norm_ae (by fun_prop)
          (aestronglyMeasurable_const (b := fourierCoeff f ((2 * M + 1 : ℕ) : ℤ)))
          (Eventually.of_forall fun _ ↦ by simp [fourier_apply]),
        eLpNorm_const _ (zero_lt_one.trans hp).ne' (IsProbabilityMeasure.ne_zero _),
        measure_univ, ENNReal.one_rpow, mul_one]
      exact enorm_fourierCoeff_le_eLpNorm hp.le hf _
    rw [show circleRieszProjSum (2 * M + 1) f = circleRieszProjSum (2 * M) f +
        fun x : AddCircle T ↦ fourierCoeff f ((2 * M + 1 : ℕ) : ℤ) *
          fourier ((2 * M + 1 : ℕ) : ℤ) x from funext (circleRieszProjSum_succ (2 * M) f)]
    refine (eLpNorm_add_le hp.le).trans <| (add_le_add (heven M) htail).trans_eq ?_
    rw [ENNReal.coe_add, ENNReal.coe_one, add_mul, one_mul]

/-- **Uniform $L^p$ boundedness of periodic conjugate Fourier partial sums** (`1 < p < ∞`). -/
theorem carleson_hunt_eLpNorm_circleConjPartialSum_le {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ∞) :
    ∃ C : ℝ≥0, ∀ (N : ℕ) (f : AddCircle T → ℂ), MemLp f p haarAddCircle →
      eLpNorm (circleConjPartialSum N f) p haarAddCircle ≤ C * eLpNorm f p haarAddCircle := by
  obtain ⟨C_R, hC_R⟩ := carleson_hunt_eLpNorm_circleRieszProjSum_le (T := T) hp hp_top
  obtain ⟨C_S, hC_S⟩ := carleson_hunt_eLpNorm_circlePartialSum_le (T := T) hp hp_top
  refine ⟨2 * C_R + C_S + 1, fun N f hf ↦ ?_⟩
  have h1 : eLpNorm (circleConjPartialSum N f) p haarAddCircle =
      eLpNorm ((fun x ↦ (2 : ℂ) * circleRieszProjSum N f x - circlePartialSum N f x) -
        fun _ ↦ fourierCoeff f 0) p haarAddCircle :=
    eLpNorm_congr_norm_ae (continuous_circleConjPartialSum N f).aestronglyMeasurable (by fun_prop)
      (Eventually.of_forall fun x ↦ by
        rw [Pi.sub_apply, circleConjPartialSum_eq_neg_I_mul, norm_mul, norm_neg, Complex.norm_I,
          one_mul])
  have h2R : eLpNorm (fun x ↦ (2 : ℂ) * circleRieszProjSum N f x) p haarAddCircle ≤
      (2 : ℝ≥0∞) * (C_R * eLpNorm f p haarAddCircle) := by
    change eLpNorm ((2 : ℂ) • circleRieszProjSum N f) p haarAddCircle ≤ _
    rw [eLpNorm_const_smul, ← ofReal_norm, Complex.norm_ofNat, ENNReal.ofReal_ofNat]
    gcongr; exact hC_R N f hf
  have h0 : eLpNorm (fun _ : AddCircle T ↦ fourierCoeff f 0) p haarAddCircle ≤
      eLpNorm f p haarAddCircle := by
    rw [eLpNorm_const _ (zero_lt_one.trans hp).ne' (IsProbabilityMeasure.ne_zero _), measure_univ,
      ENNReal.one_rpow, mul_one]
    exact enorm_fourierCoeff_le_eLpNorm hp.le hf 0
  rw [h1]
  refine (eLpNorm_sub_le hp.le).trans <| (add_le_add ((eLpNorm_sub_le hp.le).trans
    (add_le_add h2R (hC_S f hf N))) h0).trans_eq ?_
  push_cast; ring

/-- **M. Riesz $L^p(\mathrm{AddCircle}\ T)$ norm convergence of Fourier partial sums**
(`1 < p < ∞`): `eLpNorm (circlePartialSum N f - f) p haarAddCircle → 0` as `N → ∞`. -/
theorem carleson_hunt_tendsto_eLpNorm_circlePartialSum {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ∞)
    {f : AddCircle T → ℂ} (hf : MemLp f p haarAddCircle) :
    Tendsto (fun N ↦ eLpNorm (fun x ↦ circlePartialSum N f x - f x) p haarAddCircle)
      atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := carleson_hunt_eLpNorm_circlePartialSum_le (T := T) hp hp_top
  rw [ENNReal.tendsto_atTop_zero]; intro ε hε
  obtain ⟨M, hM⟩ := ENNReal.tendsto_atTop_zero.mp (show Tendsto (fun M ↦ ((C : ℝ≥0∞) + 1) *
      eLpNorm (circleCesaroMean M f - f) p haarAddCircle) atTop (𝓝 0) by
    simpa using ENNReal.Tendsto.const_mul (tendsto_eLpNorm_circleCesaroMean_sub hp.le hp_top hf)
      (Or.inr (ENNReal.add_ne_top.mpr ⟨ENNReal.coe_ne_top, ENNReal.one_ne_top⟩))) ε hε
  refine ⟨M, fun N hMN ↦ ?_⟩
  let P : AddCircle T → ℂ := circleCesaroMean M f
  have hP_mem : MemLp P p haarAddCircle :=
    (continuous_circleCesaroMean M f).memLp_of_hasCompactSupport (.of_compactSpace _)
  rw [show (fun x ↦ circlePartialSum N f x - f x) = circlePartialSum N (f - P) + (P - f) by
    ext x; rw [Pi.add_apply, Pi.sub_apply,
      circlePartialSum_sub N (hf.integrable hp.le) (hP_mem.integrable hp.le),
      circlePartialSum_circleCesaroMean_eq M hMN f x]; ring]
  refine (eLpNorm_add_le hp.le).trans <| (add_le_add
    ((hC (f - P) (hf.sub hP_mem) N).trans_eq (by rw [← eLpNorm_neg (f - P), neg_sub])) le_rfl).trans
    (by simpa [add_mul, one_mul, P] using hM M le_rfl)

/-- **M. Riesz $L^p$ norm convergence of Fourier partial sums in `Lp ℂ p haarAddCircle`**
(`1 < p < ∞`). -/
theorem carleson_hunt_tendsto_Lp_circlePartialSum {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ∞) (f : Lp ℂ p (haarAddCircle (T := T))) :
    Tendsto (fun N ↦ circlePartialSumLp p N f) atTop (𝓝 f) := by
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
  refine (carleson_hunt_tendsto_eLpNorm_circlePartialSum hp hp_top (Lp.memLp f)).congr fun N ↦
    eLpNorm_congr_ae ?_
  filter_upwards [coeFn_circlePartialSumLp p N f] with x hx; simp [hx]

/-- **M. Riesz Boundedness of the Riesz Projection on $L^p(\mathrm{AddCircle}\ T)$** (`1 < p < ∞`):
there exists a bounded linear projection `P : Lp ℂ p haarAddCircle →L[ℂ] Lp ℂ p haarAddCircle`
with `circleRieszProjSumLp p N f → P f`, `P (e_k) = 1_{k ≥ 0} e_k`, `P (P f) = P f`, and
`fourierCoeff (P f) k = 1_{k ≥ 0} f̂(k)`. -/
theorem carleson_hunt_exists_circleRieszProj_Lp {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ∞) :
    ∃ P : Lp ℂ p (haarAddCircle (T := T)) →L[ℂ] Lp ℂ p (haarAddCircle (T := T)),
      (∀ f, Tendsto (fun N ↦ circleRieszProjSumLp p N f) atTop (𝓝 (P f))) ∧
      (∀ k : ℤ, P (fourierLp p k) = if 0 ≤ k then fourierLp p k else 0) ∧
      (∀ f, P (P f) = P f) ∧
      (∀ f (k : ℤ), fourierCoeff (P f) k = if 0 ≤ k then fourierCoeff f k else 0) := by
  obtain ⟨C, hC⟩ := carleson_hunt_eLpNorm_circleRieszProjSum_le (T := T) hp hp_top
  have hnorm_le (N : ℕ) (f : Lp ℂ p (haarAddCircle (T := T))) :
      ‖circleRieszProjSumLp p N f‖ ≤ (C : ℝ) * ‖f‖ := by
    rw [Lp.norm_def, Lp.norm_def, ← ENNReal.coe_toReal, ← ENNReal.toReal_mul]
    refine ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top (Lp.eLpNorm_ne_top f)) ?_
    rw [eLpNorm_congr_ae (coeFn_circleRieszProjSumLp p N f)]; exact hC N f (Lp.memLp f)
  have hcauchy (f : Lp ℂ p (haarAddCircle (T := T))) :
      CauchySeq fun N ↦ circleRieszProjSumLp p N f := by
    rw [Metric.cauchySeq_iff]; intro ε hε
    obtain ⟨M, hM⟩ := (((tendsto_norm_circleCesaroMeanLp_sub p hp_top f).const_mul
      (2 * (C : ℝ) + 1)).eventually (by simpa using gt_mem_nhds hε)).exists
    refine ⟨M, fun N₁ hN₁ N₂ hN₂ ↦ ?_⟩
    set g := circleCesaroMeanLp p M f
    have hstab : circleRieszProjSumLp p N₁ g = circleRieszProjSumLp p N₂ g := by
      apply Lp.ext
      filter_upwards [coeFn_circleRieszProjSumLp p N₁ g,
        coeFn_circleRieszProjSumLp p N₂ g] with x hx₁ hx₂
      rw [hx₁, hx₂, circleRieszProjSum_congr_ae N₁ (coeFn_circleCesaroMeanLp p M f) x,
        circleRieszProjSum_congr_ae N₂ (coeFn_circleCesaroMeanLp p M f) x,
        circleRieszProjSum_circleCesaroMean_eq M hN₁ f x,
        circleRieszProjSum_circleCesaroMean_eq M hN₂ f x]
    rw [dist_eq_norm, show circleRieszProjSumLp p N₁ f - circleRieszProjSumLp p N₂ f =
        circleRieszProjSumLp p N₁ (f - g) - circleRieszProjSumLp p N₂ (f - g) by
      rw [circleRieszProjSumLp_sub, circleRieszProjSumLp_sub, hstab]; abel]
    have htri := (norm_sub_le _ _).trans (add_le_add (hnorm_le N₁ (f - g)) (hnorm_le N₂ (f - g)))
    rw [norm_sub_rev f g] at htri; nlinarith [norm_nonneg (g - f)]
  choose Pfun hPfun using fun f ↦ cauchySeq_tendsto_of_complete (hcauchy f)
  let P : Lp ℂ p (haarAddCircle (T := T)) →L[ℂ] Lp ℂ p (haarAddCircle (T := T)) :=
    LinearMap.mkContinuous
      { toFun := Pfun
        map_add' := fun f g ↦ tendsto_nhds_unique (hPfun (f + g)) <|
          ((hPfun f).add (hPfun g)).congr fun N ↦ (circleRieszProjSumLp_add p N f g).symm
        map_smul' := fun c f ↦ tendsto_nhds_unique (hPfun (c • f)) <|
          ((hPfun f).const_smul c).congr fun N ↦ (circleRieszProjSumLp_smul p N c f).symm }
      C fun f ↦ le_of_tendsto (hPfun f).norm (Eventually.of_forall fun N ↦ hnorm_le N f)
  have hPtend (f : Lp ℂ p (haarAddCircle (T := T))) :
      Tendsto (fun N ↦ circleRieszProjSumLp p N f) atTop (𝓝 (P f)) := hPfun f
  have hPfc (f : Lp ℂ p (haarAddCircle (T := T))) (k : ℤ) :
      fourierCoeff (P f) k = if 0 ≤ k then fourierCoeff f k else 0 := by
    refine tendsto_nhds_unique (tendsto_iff_norm_sub_tendsto_zero.mpr <|
      squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun N ↦ by rw [← fourierCoeff_lp_sub]; exact norm_fourierCoeff_le_norm_lp _ k)
        (tendsto_iff_norm_sub_tendsto_zero.mp (hPtend f)))
      (tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨k.natAbs, fun N hN ↦ ?_⟩))
    rw [fourierCoeff_congr_ae (coeFn_circleRieszProjSumLp p N f), fourierCoeff_circleRieszProjSum]
    by_cases hk : 0 ≤ k <;> simp [hk, show k ≤ (N : ℤ) by omega]
  have hPfour (k : ℤ) : P (fourierLp p k) = if 0 ≤ k then fourierLp p k else 0 := by
    refine tendsto_nhds_unique (hPtend (fourierLp p k))
      (tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨k.natAbs, fun N hN ↦ ?_⟩))
    dsimp only; rw [circleRieszProjSumLp_fourierLp]
    by_cases hk : 0 ≤ k <;> simp [hk, show k ≤ (N : ℤ) by omega]
  have hPidem (f : Lp ℂ p (haarAddCircle (T := T))) : P (P f) = P f := by
    refine tendsto_nhds_unique (hPtend (P f)) ((hPtend f).congr fun N ↦ ?_)
    apply Lp.ext
    filter_upwards [coeFn_circleRieszProjSumLp p N f,
      coeFn_circleRieszProjSumLp p N (P f)] with x h1 h2
    rw [h1, h2, circleRieszProjSum_apply, circleRieszProjSum_apply]
    exact Finset.sum_congr rfl fun k hk ↦ by simp [hPfc f k, (Finset.mem_Icc.mp hk).1]
  exact ⟨P, hPtend, hPfour, hPidem, hPfc⟩

/-- **M. Riesz Boundedness of the Periodic Hilbert Transform on $L^p(\mathrm{AddCircle}\ T)$**
(`1 < p < ∞`): there exists `H : Lp ℂ p haarAddCircle →L[ℂ] Lp ℂ p haarAddCircle` with
`circleConjPartialSumLp p N f → H f`, `fourierCoeff (H f) k = (-i sgn(k)) f̂(k)`, and
`H (H f) = -(f - f̂(0) • e_0)`. -/
theorem carleson_hunt_exists_circleHilbertTransform_Lp {p : ℝ≥0∞} [hp1 : Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ∞) :
    ∃ H : Lp ℂ p (haarAddCircle (T := T)) →L[ℂ] Lp ℂ p (haarAddCircle (T := T)),
      (∀ f, Tendsto (fun N ↦ circleConjPartialSumLp p N f) atTop (𝓝 (H f))) ∧
      (∀ f (k : ℤ), fourierCoeff (H f) k = (-Complex.I * (k.sign : ℂ)) * fourierCoeff f k) ∧
      (∀ f, H (H f) = -(f - fourierCoeff f 0 • fourierLp p 0)) := by
  obtain ⟨P, hPtend, hPfour, hPidem, hPfc⟩ :=
    carleson_hunt_exists_circleRieszProj_Lp (T := T) hp hp_top
  let meanOp : Lp ℂ p (haarAddCircle (T := T)) →L[ℂ] Lp ℂ p (haarAddCircle (T := T)) :=
    LinearMap.mkContinuous
      { toFun := fun f ↦ fourierCoeff f 0 • fourierLp p 0
        map_add' := fun f g ↦ by
          rw [fourierCoeff_congr_ae (Lp.coeFn_add f g),
            fourierCoeff_add ((Lp.memLp f).integrable hp1.out) ((Lp.memLp g).integrable hp1.out),
            Pi.add_apply, add_smul]
        map_smul' := fun c f ↦ by rw [fourierCoeff_lp_smul, mul_smul]; rfl }
      1 fun f ↦ by
        have hnorm0 : ‖fourierLp (T := T) p 0‖ = 1 := by
          rw [Lp.norm_def, eLpNorm_congr_ae (coeFn_fourierLp p 0),
            show (fourier (T := T) 0 : AddCircle T → ℂ) = fun _ ↦ (1 : ℂ) by ext; simp,
            eLpNorm_const _ (zero_lt_one.trans hp).ne' (IsProbabilityMeasure.ne_zero _),
            measure_univ, ENNReal.one_rpow, mul_one, eNorm_one, ENNReal.toReal_one]
        rw [one_mul]; change ‖fourierCoeff f 0 • fourierLp (T := T) p 0‖ ≤ ‖f‖
        rw [norm_smul, hnorm0, mul_one]; exact norm_fourierCoeff_le_norm_lp f 0
  let H : Lp ℂ p (haarAddCircle (T := T)) →L[ℂ] Lp ℂ p (haarAddCircle (T := T)) :=
    (-Complex.I) • ((2 : ℂ) • P - ContinuousLinearMap.id ℂ _ - meanOp)
  have hH_apply (f : Lp ℂ p (haarAddCircle (T := T))) :
      H f = (-Complex.I) • ((2 : ℂ) • P f - f - fourierCoeff f 0 • fourierLp p 0) := rfl
  have hHfc (f : Lp ℂ p (haarAddCircle (T := T))) (k : ℤ) :
      fourierCoeff (H f) k = (-Complex.I * (k.sign : ℂ)) * fourierCoeff f k := by
    rw [hH_apply, fourierCoeff_lp_smul, fourierCoeff_lp_sub, fourierCoeff_lp_sub,
      fourierCoeff_lp_smul, fourierCoeff_lp_smul, fourierCoeff_fourierLp, hPfc f k]
    rcases lt_trichotomy k 0 with hk | rfl | hk
    · simp only [not_le.mpr hk, ↓reduceIte, Pi.single_eq_of_ne hk.ne,
        Int.sign_eq_neg_one_of_neg hk, Int.cast_neg, Int.cast_one]; ring
    · simp only [le_refl, ↓reduceIte, Pi.single_eq_same, Int.sign_zero, Int.cast_zero]; ring
    · simp only [hk.le, ↓reduceIte, Pi.single_eq_of_ne hk.ne',
        Int.sign_eq_one_of_pos hk, Int.cast_one]; ring
  refine ⟨H, fun f ↦ ?_, hHfc, fun f ↦ ?_⟩
  · simp_rw [circleConjPartialSumLp_eq, hH_apply]
    exact ((((hPtend f).const_smul (2 : ℂ)).sub
      (carleson_hunt_tendsto_Lp_circlePartialSum hp hp_top f)).sub
      tendsto_const_nhds).const_smul (-Complex.I)
  · have hP0 : P (fourierLp p 0) = fourierLp p 0 := by simpa using hPfour 0
    have hPH : P (H f) = (-Complex.I) • (P f - fourierCoeff f 0 • fourierLp p 0) := by
      rw [hH_apply, map_smul, map_sub, map_sub, map_smul, map_smul, hPidem f, hP0]; congr 1; module
    rw [hH_apply (H f), hPH, show fourierCoeff (H f) 0 = 0 by rw [hHfc f 0]; simp,
      zero_smul, sub_zero, hH_apply f, smul_comm (2 : ℂ) (-Complex.I), ← smul_sub, smul_smul,
      show (-Complex.I) * (-Complex.I) = (-1 : ℂ) by rw [neg_mul_neg, Complex.I_mul_I],
      neg_one_smul]
    congr 1; module

/-- **Almost-everywhere pointwise convergence of the truncated Riesz projection** (`1 < p < ∞`). -/
theorem carleson_hunt_ae_tendsto_circleRieszProjSum {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ∞)
    {f : AddCircle T → ℂ} (hf : MemLp f p haarAddCircle) :
    ∃ g : AddCircle T → ℂ, MemLp g p haarAddCircle ∧
      (∀ k : ℤ, fourierCoeff g k = if 0 ≤ k then fourierCoeff f k else 0) ∧
      ∀ᵐ x ∂haarAddCircle, Tendsto (fun N ↦ circleRieszProjSum N f x) atTop (𝓝 (g x)) := by
  have : Fact (1 ≤ p) := ⟨hp.le⟩
  obtain ⟨P, _, _, _, hPfc⟩ := carleson_hunt_exists_circleRieszProj_Lp (T := T) hp hp_top
  have hg_fc (k : ℤ) : fourierCoeff (P (hf.toLp f)) k = if 0 ≤ k then fourierCoeff f k else 0 := by
    rw [hPfc (hf.toLp f) k, fourierCoeff_congr_ae hf.coeFn_toLp]
  refine ⟨⇑(P (hf.toLp f)), Lp.memLp (P (hf.toLp f)), hg_fc, ?_⟩
  simpa only [circleRieszProjSum_eq_circlePartialSum_of_fc hg_fc] using
    carleson_hunt_ae_tendsto_circlePartialSum hp hp_top (Lp.memLp (P (hf.toLp f)))

/-- **$L^p$ maximal bound for the truncated Riesz projection** (`1 < p < ∞`). -/
theorem carleson_hunt_eLpNorm_iSup_circleRieszProjSum_le {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ∞) :
    ∃ C : ℝ≥0, ∀ f : AddCircle T → ℂ, MemLp f p haarAddCircle →
      eLpNorm (fun x ↦ ⨆ N : ℕ, ‖circleRieszProjSum N f x‖ₑ) p haarAddCircle ≤
        C * eLpNorm f p haarAddCircle := by
  have : Fact (1 ≤ p) := ⟨hp.le⟩
  obtain ⟨C_CH, hC_CH⟩ := carleson_hunt_eLpNorm_carlesonMaximalOperator_le (T := T) hp hp_top
  obtain ⟨P, _, _, _, hPfc⟩ := carleson_hunt_exists_circleRieszProj_Lp (T := T) hp hp_top
  refine ⟨C_CH * ‖P‖₊, fun f hf ↦ ?_⟩
  have hg_fc (k : ℤ) : fourierCoeff (P (hf.toLp f)) k = if 0 ≤ k then fourierCoeff f k else 0 := by
    rw [hPfc (hf.toLp f) k, fourierCoeff_congr_ae hf.coeFn_toLp]
  have hsup : (fun x ↦ ⨆ N : ℕ, ‖circleRieszProjSum N f x‖ₑ) =
      carlesonMaximalOperator (P (hf.toLp f)) := by
    ext x; rw [carlesonMaximalOperator_apply]
    exact iSup_congr fun N ↦ congrArg eNorm (circleRieszProjSum_eq_circlePartialSum_of_fc hg_fc N x)
  rw [hsup, ENNReal.coe_mul, mul_assoc]
  exact (hC_CH _ (Lp.memLp (P (hf.toLp f)))).trans (mul_le_mul_right (eLpNorm_clm_toLp_le P hf) _)

/-- **Almost-everywhere pointwise convergence of periodic conjugate partial sums** (`1 < p < ∞`). -/
theorem carleson_hunt_ae_tendsto_circleConjPartialSum {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ∞)
    {f : AddCircle T → ℂ} (hf : MemLp f p haarAddCircle) :
    ∃ h : AddCircle T → ℂ, MemLp h p haarAddCircle ∧
      (∀ k : ℤ, fourierCoeff h k = (-Complex.I * (k.sign : ℂ)) * fourierCoeff f k) ∧
      ∀ᵐ x ∂haarAddCircle, Tendsto (fun N ↦ circleConjPartialSum N f x) atTop (𝓝 (h x)) := by
  have : Fact (1 ≤ p) := ⟨hp.le⟩
  obtain ⟨H, _, hHfc, _⟩ := carleson_hunt_exists_circleHilbertTransform_Lp (T := T) hp hp_top
  have hh_fc (k : ℤ) : fourierCoeff (H (hf.toLp f)) k =
      (-Complex.I * (k.sign : ℂ)) * fourierCoeff f k := by
    rw [hHfc (hf.toLp f) k, fourierCoeff_congr_ae hf.coeFn_toLp]
  refine ⟨⇑(H (hf.toLp f)), Lp.memLp (H (hf.toLp f)), hh_fc, ?_⟩
  simpa only [circleConjPartialSum_eq_circlePartialSum_of_fc hh_fc] using
    carleson_hunt_ae_tendsto_circlePartialSum hp hp_top (Lp.memLp (H (hf.toLp f)))

/-- **$L^p$ maximal bound for periodic conjugate Fourier partial sums** (`1 < p < ∞`). -/
theorem carleson_hunt_eLpNorm_iSup_circleConjPartialSum_le {p : ℝ≥0∞} (hp : 1 < p)
    (hp_top : p ≠ ∞) :
    ∃ C : ℝ≥0, ∀ f : AddCircle T → ℂ, MemLp f p haarAddCircle →
      eLpNorm (fun x ↦ ⨆ N : ℕ, ‖circleConjPartialSum N f x‖ₑ) p haarAddCircle ≤
        C * eLpNorm f p haarAddCircle := by
  have : Fact (1 ≤ p) := ⟨hp.le⟩
  obtain ⟨C_CH, hC_CH⟩ := carleson_hunt_eLpNorm_carlesonMaximalOperator_le (T := T) hp hp_top
  obtain ⟨H, _, hHfc, _⟩ := carleson_hunt_exists_circleHilbertTransform_Lp (T := T) hp hp_top
  refine ⟨C_CH * ‖H‖₊, fun f hf ↦ ?_⟩
  have hh_fc (k : ℤ) : fourierCoeff (H (hf.toLp f)) k =
      (-Complex.I * (k.sign : ℂ)) * fourierCoeff f k := by
    rw [hHfc (hf.toLp f) k, fourierCoeff_congr_ae hf.coeFn_toLp]
  have hsup : (fun x ↦ ⨆ N : ℕ, ‖circleConjPartialSum N f x‖ₑ) =
      carlesonMaximalOperator (H (hf.toLp f)) := by
    ext x; rw [carlesonMaximalOperator_apply]
    exact iSup_congr fun N ↦
      congrArg eNorm (circleConjPartialSum_eq_circlePartialSum_of_fc hh_fc N x)
  rw [hsup, ENNReal.coe_mul, mul_assoc]
  exact (hC_CH _ (Lp.memLp (H (hf.toLp f)))).trans (mul_le_mul_right (eLpNorm_clm_toLp_le H hf) _)

end MRieszCorollaries

/-! ### 4. Subsequences, Convergence in Measure, Domination, and Real-Valued Specialization -/

section FurtherCorollaries

variable {T : ℝ} [hT : Fact (0 < T)]

/-- **Uniform $L^p$ maximal bound along arbitrary subsequences** `n : ℕ → ℕ` (`1 < p < ∞`). -/
theorem carleson_hunt_eLpNorm_iSup_circlePartialSum_comp_le {p : ℝ≥0∞} (hp : 1 < p)
    (hp_top : p ≠ ∞) :
    ∃ C : ℝ≥0, ∀ (n : ℕ → ℕ) (f : AddCircle T → ℂ), MemLp f p haarAddCircle →
      eLpNorm (fun x ↦ ⨆ k : ℕ, ‖circlePartialSum (n k) f x‖ₑ) p haarAddCircle ≤
        C * eLpNorm f p haarAddCircle := by
  obtain ⟨C, hC⟩ := carleson_hunt_eLpNorm_carlesonMaximalOperator_le (T := T) hp hp_top
  refine ⟨C, fun n f hf ↦ (eLpNorm_mono_eNorm
    ((Measurable.iSup fun k ↦ (continuous_circlePartialSum (n k) f).measurable.eNorm)
      |>.aestronglyMeasurable) fun x ↦ by
    simpa only [eNorm_eq_self] using
      iSup_circlePartialSum_comp_le_carlesonMaximalOperator n f x).trans (hC f hf)⟩

/-- **Almost-everywhere convergence along any diverging sequence** `n : ℕ → ℕ` (`1 < p < ∞`). -/
theorem carleson_hunt_ae_tendsto_circlePartialSum_comp {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ∞)
    {n : ℕ → ℕ} (hn : Tendsto n atTop atTop) {f : AddCircle T → ℂ} (hf : MemLp f p haarAddCircle) :
    ∀ᵐ x ∂haarAddCircle, Tendsto (fun k ↦ circlePartialSum (n k) f x) atTop (𝓝 (f x)) :=
  (carleson_hunt_ae_tendsto_circlePartialSum hp hp_top hf).mono fun _ hx ↦ hx.comp hn

/-- **Almost-everywhere convergence of dyadic Fourier partial sums** `S_{2^k} f` (`1 < p < ∞`). -/
theorem carleson_hunt_ae_tendsto_circlePartialSum_dyadic {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ∞)
    {f : AddCircle T → ℂ} (hf : MemLp f p haarAddCircle) :
    ∀ᵐ x ∂haarAddCircle, Tendsto (fun k : ℕ ↦ circlePartialSum (2 ^ k) f x) atTop (𝓝 (f x)) :=
  carleson_hunt_ae_tendsto_circlePartialSum_comp hp hp_top
    (tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun _ hk ↦ hk.trans Nat.lt_two_pow_self.le⟩) hf

/-- **Convergence in Haar measure of symmetric Fourier partial sums** (`1 < p < ∞`). -/
theorem carleson_hunt_tendstoInMeasure_circlePartialSum {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ∞)
    {f : AddCircle T → ℂ} (hf : MemLp f p haarAddCircle) :
    TendstoInMeasure haarAddCircle (fun N ↦ circlePartialSum N f) atTop f :=
  tendstoInMeasure_of_tendsto_ae (fun N ↦ (continuous_circlePartialSum N f).aestronglyMeasurable)
    (carleson_hunt_ae_tendsto_circlePartialSum hp hp_top hf)

/-- **$L^p$ real-valued dominating function for Fourier partial sums** (`1 < p < ∞`):
`(carlesonMaximalOperator f ·).toReal ∈ L^p` and dominates `‖circlePartialSum N f x‖` a.e. -/
theorem carleson_hunt_memLp_carlesonMaximalOperator_toReal {p : ℝ≥0∞} (hp : 1 < p)
    (hp_top : p ≠ ∞) {f : AddCircle T → ℂ} (hf : MemLp f p haarAddCircle) :
    MemLp (fun x ↦ (carlesonMaximalOperator f x).toReal) p haarAddCircle ∧
      ∀ N : ℕ, ∀ᵐ x ∂haarAddCircle,
        ‖circlePartialSum N f x‖ ≤ (carlesonMaximalOperator f x).toReal := by
  obtain ⟨C, hC⟩ := carleson_hunt_eLpNorm_carlesonMaximalOperator_le (T := T) hp hp_top
  have hmeas : AEStronglyMeasurable (fun x ↦ (carlesonMaximalOperator f x).toReal) haarAddCircle :=
    (measurable_carlesonMaximalOperator f).ennreal_toReal.aestronglyMeasurable
  have hmem : MemLp (fun x ↦ (carlesonMaximalOperator f x).toReal) p haarAddCircle :=
    memLp_iff_eLpNorm_of_isFiniteMeasure.mpr <| (eLpNorm_mono_eNorm hmeas fun x ↦ by
      rw [eNorm_eq_self, ← ofReal_norm, Real.norm_of_nonneg ENNReal.toReal_nonneg]
      exact ENNReal.ofReal_toReal_le).trans_lt ((hC f hf).trans_lt
        (ENNReal.mul_lt_top ENNReal.coe_lt_top hf.eLpNorm_lt_top))
  refine ⟨hmem, fun N ↦ (carleson_hunt_ae_carlesonMaximalOperator_lt_top hp hp_top hf).mono
    fun x hx ↦ ?_⟩
  rw [← ENNReal.toReal_ofReal (norm_nonneg _), ofReal_norm]
  exact ENNReal.toReal_mono hx.ne (le_carlesonMaximalOperator N f x)

/-- **Real-valued Carleson–Hunt a.e. convergence**: for real-valued `f ∈ L^p(haarAddCircle)`
(`1 < p < ∞`), `(circlePartialSum N (ofReal ∘ f) x).re → f x` almost everywhere. -/
theorem carleson_hunt_ae_tendsto_circlePartialSum_ofReal {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ∞)
    {f : AddCircle T → ℝ} (hf : MemLp f p haarAddCircle) :
    ∀ᵐ x ∂haarAddCircle,
      Tendsto (fun N ↦ (circlePartialSum N (fun y ↦ (f y : ℂ)) x).re) atTop (𝓝 (f x)) := by
  have hfC : MemLp (fun y ↦ (f y : ℂ)) p haarAddCircle :=
    memLp_iff_eLpNorm_of_isFiniteMeasure.mpr <| (eLpNorm_congr_norm_ae
      (Complex.continuous_ofReal.comp_aestronglyMeasurable hf.aestronglyMeasurable)
      hf.aestronglyMeasurable (Eventually.of_forall fun x ↦ Complex.norm_real (f x))).trans_lt
      hf.eLpNorm_lt_top
  exact (carleson_hunt_ae_tendsto_circlePartialSum hp hp_top hfC).mono fun x hx ↦ by
    simpa only [Function.comp_def, Complex.ofReal_re] using
      (Complex.continuous_re.tendsto (f x : ℂ)).comp hx

end FurtherCorollaries

end AddCircle
