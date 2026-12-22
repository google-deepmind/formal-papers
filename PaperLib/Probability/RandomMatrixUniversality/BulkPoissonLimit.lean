module

public import PaperLib.Probability.RandomMatrixUniversality.BulkCorrelation
public import PaperLib.Probability.RandomMatrixUniversality.BulkTensorApprox
public import TauCeti.Analysis.Matrix.SpectralMeasure.Basic
public import TauCeti.MeasureTheory.Measure.ResolventTransform.Basic

import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Analysis.Matrix.Eigenvalues.Continuous

/-!
# Bulk Resolvent Identities and Comparison-to-Universality Reduction

Under standard Lean axioms, bridge from multi-point bulk resolvent comparison to Dyson sine-kernel
determinantal
correlation universality for arbitrary continuous compactly supported `k`-point observables:

1. **Microscopic bulk spectral parameter**: `bulkScaledZ`, `bulkScaledZ_def`, `bulkScaledZ_re`,
   `bulkScaledZ_im`.
2. **Exact spectral-measure resolvent identities**:
   `im_resolventTransform_spectralMeasure_eq_sum`,
   `inv_mul_im_resolventTransform_spectralMeasure_one`,
   `integral_mul_im_resolventTransform_spectralMeasure`.
3. **Comparison-to-universality theorem**: `bulk_sine_kernel_universality_of_comparison`,
   combining `BulkTensorApprox` (Poisson approximation, algebraic correlation-sum expansion, and
   Stone--Weierstrass bump approximation) with Fubini's theorem and uniform `η = 1` resolvent
   moment bounds.
-/

public section
noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped Matrix NNReal Topology

namespace ProbabilityTheory

/-! ### Microscopic bulk spectral parameter -/

/-- Microscopic bulk spectral parameter `z = E + (x + i η) / (N * ρ_sc(E))`. -/
def bulkScaledZ (E : ℝ) (N : ℕ) (x η : ℝ) : ℂ :=
  ⟨E + x / ((N : ℝ) * stdSemicircleDensity E), η / ((N : ℝ) * stdSemicircleDensity E)⟩

/-- Definitional expansion of `ProbabilityTheory.bulkScaledZ`. -/
theorem bulkScaledZ_def (E : ℝ) (N : ℕ) (x η : ℝ) :
    bulkScaledZ E N x η =
      ⟨E + x / ((N : ℝ) * stdSemicircleDensity E), η / ((N : ℝ) * stdSemicircleDensity E)⟩ :=
  (rfl)

/-- Real part of `bulkScaledZ E N x η`. -/
@[simp] theorem bulkScaledZ_re (E : ℝ) (N : ℕ) (x η : ℝ) :
    (bulkScaledZ E N x η).re = E + x / ((N : ℝ) * stdSemicircleDensity E) :=
  (rfl)

/-- Imaginary part of `bulkScaledZ E N x η`. -/
@[simp] theorem bulkScaledZ_im (E : ℝ) (N : ℕ) (x η : ℝ) :
    (bulkScaledZ E N x η).im = η / ((N : ℝ) * stdSemicircleDensity E) :=
  (rfl)

/-! ### Spectral-measure resolvent identities -/

/-- Exact finite-`N` sum representation of `Im m_{L_A}(E + (x + i η) / (N ρ))`. -/
theorem im_resolventTransform_spectralMeasure_eq_sum {N : ℕ} [NeZero N]
    (A : Matrix (Fin N) (Fin N) ℂ) (hA : A.IsHermitian)
    (E : ℝ) {ρ : ℝ} (hρ : 0 < ρ) (x : ℝ) {η : ℝ} (hη : 0 < η) :
    (resolventTransform (A.spectralMeasure hA : Measure ℝ)
        (⟨E + x / ((N : ℝ) * ρ), η / ((N : ℝ) * ρ)⟩ : ℂ)).im =
      ρ * ∑ j : Fin N,
        η / ((x - (N : ℝ) * ρ * (hA.eigenvalues₀ (j.cast (Fintype.card_fin N).symm) - E)) ^ 2 +
          η ^ 2) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
  have hρ_ne : ρ ≠ 0 := hρ.ne'
  have hNρ_ne : (N : ℝ) * ρ ≠ 0 := mul_ne_zero hN_ne hρ_ne
  rw [MeasureTheory.im_resolventTransform, Matrix.integral_spectralMeasure_eq_sum_eigenvalues₀,
    smul_eq_mul, Finset.mul_sum, Finset.mul_sum]
  refine Fintype.sum_equiv (finCongr (Fintype.card_fin N)) _ _ fun i ↦ ?_
  have hi : (finCongr (Fintype.card_fin N) i).cast (Fintype.card_fin N).symm = i := by
    ext; simp
  rw [hi, Fintype.card_fin]
  have hden1 : (hA.eigenvalues₀ i - (E + x / ((N : ℝ) * ρ))) ^ 2 +
      (η / ((N : ℝ) * ρ)) ^ 2 ≠ 0 := by positivity
  have hden2 : (x - (N : ℝ) * ρ * (hA.eigenvalues₀ i - E)) ^ 2 + η ^ 2 ≠ 0 := by positivity
  field_simp [hN_ne, hρ_ne, hNρ_ne, hden1, hden2]
  ring

/-- At `x = 0, η = 1`, `ρ⁻¹ Im m_{L_A}(E + i / (N ρ))` equals `∑ j, 1 / (1 + u_j²)`. -/
theorem inv_mul_im_resolventTransform_spectralMeasure_one {N : ℕ} [NeZero N]
    (A : Matrix (Fin N) (Fin N) ℂ) (hA : A.IsHermitian) (E : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    ρ⁻¹ * (resolventTransform (A.spectralMeasure hA : Measure ℝ)
        (⟨E, 1 / ((N : ℝ) * ρ)⟩ : ℂ)).im =
      ∑ j : Fin N,
        1 / (1 + ((N : ℝ) * ρ * (hA.eigenvalues₀ (j.cast (Fintype.card_fin N).symm) - E)) ^ 2) := by
  have h := im_resolventTransform_spectralMeasure_eq_sum A hA E hρ 0 zero_lt_one
  rw [zero_div, add_zero] at h
  rw [h, ← mul_assoc, inv_mul_cancel₀ hρ.ne', one_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1; ring

/-- Pairing `φ ∈ C_c(ℝ)` against `(π ρ)⁻¹ Im m_{L_A}(E + (x + i η) / (N ρ))` yields the sum of
Poisson-smoothed eigenvalue evaluations. -/
theorem integral_mul_im_resolventTransform_spectralMeasure {N : ℕ} [NeZero N]
    (A : Matrix (Fin N) (Fin N) ℂ) (hA : A.IsHermitian)
    (E : ℝ) {ρ : ℝ} (hρ : 0 < ρ) {η : ℝ} (hη : 0 < η)
    {φ : ℝ → ℝ} (hφ_cont : Continuous φ) (hφ_supp : HasCompactSupport φ) :
    ∫ x : ℝ, φ x * ((Real.pi * ρ)⁻¹ *
        (resolventTransform (A.spectralMeasure hA : Measure ℝ)
          (⟨E + x / ((N : ℝ) * ρ), η / ((N : ℝ) * ρ)⟩ : ℂ)).im) =
      ∑ j : Fin N, ∫ x : ℝ,
        φ x * poissonKernel η
          (x - (N : ℝ) * ρ * (hA.eigenvalues₀ (j.cast (Fintype.card_fin N).symm) - E)) := by
  have hpt : ∀ x : ℝ, φ x * ((Real.pi * ρ)⁻¹ *
      (resolventTransform (A.spectralMeasure hA : Measure ℝ)
        (⟨E + x / ((N : ℝ) * ρ), η / ((N : ℝ) * ρ)⟩ : ℂ)).im) =
      ∑ j : Fin N, φ x * poissonKernel η
        (x - (N : ℝ) * ρ * (hA.eigenvalues₀ (j.cast (Fintype.card_fin N).symm) - E)) := by
    intro x
    rw [im_resolventTransform_spectralMeasure_eq_sum A hA E hρ x hη, Finset.mul_sum, Finset.mul_sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [poissonKernel_def]
    have hρ0 : ρ ≠ 0 := hρ.ne'
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hρ0, hpi]
  simp_rw [hpt]
  refine MeasureTheory.integral_finsetSum Finset.univ fun j _ ↦ ?_
  exact (hφ_cont.mul ((continuous_poissonKernel hη).comp
    (continuous_id.sub continuous_const))).integrable_of_hasCompactSupport hφ_supp.mul_right

/-! ### Helper lemmas for the comparison-to-universality theorem -/

private lemma abs_prod_sub_prod_le {ι : Type*} (s : Finset ι) (f g : ι → ℝ) {B d : ℝ}
    (hB : 0 ≤ B) (hd : 0 ≤ d) (hf : ∀ i ∈ s, |f i| ≤ B) (hg : ∀ i ∈ s, |g i| ≤ B)
    (hfg : ∀ i ∈ s, |f i - g i| ≤ d) :
    |∏ i ∈ s, f i - ∏ i ∈ s, g i| ≤ (s.card : ℝ) * B ^ (s.card - 1) * d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
    rw [Finset.prod_insert hat, Finset.prod_insert hat, Finset.card_insert_of_notMem hat]
    have hfa : |f a| ≤ B := hf a (Finset.mem_insert_self a t)
    have hga : |g a| ≤ B := hg a (Finset.mem_insert_self a t)
    have hfga : |f a - g a| ≤ d := hfg a (Finset.mem_insert_self a t)
    have hft : ∀ i ∈ t, |f i| ≤ B := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hgt : ∀ i ∈ t, |g i| ≤ B := fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    have hfgt : ∀ i ∈ t, |f i - g i| ≤ d := fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)
    have hprod_f : |∏ i ∈ t, f i| ≤ B ^ t.card := by
      rw [Finset.abs_prod]
      exact (Finset.prod_le_prod₀ (fun i _ ↦ abs_nonneg _) hft).trans (by simp)
    have hdecomp : f a * ∏ i ∈ t, f i - g a * ∏ i ∈ t, g i =
        (f a - g a) * ∏ i ∈ t, f i + g a * (∏ i ∈ t, f i - ∏ i ∈ t, g i) := by ring
    rw [hdecomp]
    calc |(f a - g a) * ∏ i ∈ t, f i + g a * (∏ i ∈ t, f i - ∏ i ∈ t, g i)|
        ≤ |(f a - g a) * ∏ i ∈ t, f i| + |g a * (∏ i ∈ t, f i - ∏ i ∈ t, g i)| :=
          abs_add_le _ _
      _ = |f a - g a| * |∏ i ∈ t, f i| + |g a| * |∏ i ∈ t, f i - ∏ i ∈ t, g i| := by
          rw [abs_mul, abs_mul]
      _ ≤ d * B ^ t.card + B * ((t.card : ℝ) * B ^ (t.card - 1) * d) := by
          gcongr
          exact ih hft hgt hfgt
      _ ≤ ((t.card + 1 : ℕ) : ℝ) * B ^ (t.card + 1 - 1) * d := by
          rw [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
          rcases Nat.eq_zero_or_pos t.card with h0 | hpos
          · rw [h0]; simp
          · have hpow : B * B ^ (t.card - 1) = B ^ t.card := by
              rw [← pow_succ', Nat.sub_add_cancel hpos]
            have heq : d * B ^ t.card + B * ((t.card : ℝ) * B ^ (t.card - 1) * d) =
                ((t.card : ℝ) + 1) * B ^ t.card * d := by
              calc d * B ^ t.card + B * ((t.card : ℝ) * B ^ (t.card - 1) * d)
                  = d * B ^ t.card + (t.card : ℝ) * (B * B ^ (t.card - 1)) * d := by ring
                _ = ((t.card : ℝ) + 1) * B ^ t.card * d := by rw [hpow]; ring
            exact heq.le

private lemma measurable_im_resolventTransform_spectralMeasure
    {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} [NeZero N]
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} (hH : ∀ ω, (H ω).IsHermitian)
    (hH_meas : ∀ i j : Fin N, Measurable fun ω ↦ H ω i j)
    {E : ℝ} (hE : E ∈ Set.Ioo (-2 : ℝ) 2) {η : ℝ} (hη : 0 < η) :
    Measurable (fun p : Ω × ℝ ↦
      (resolventTransform ((H p.1).spectralMeasure (hH p.1) : Measure ℝ)
        (bulkScaledZ E N p.2 η)).im) := by
  have hρ : 0 < stdSemicircleDensity E := stdSemicircleDensity_pos_iff.mpr hE
  have hsub : Measurable
      (fun ω ↦ (⟨H ω, hH ω⟩ : {A : Matrix (Fin N) (Fin N) ℂ // A.IsHermitian})) :=
    (Matrix.measurable_iff.mpr hH_meas).subtype_mk
  have hcont : Continuous
      (fun q : {A : Matrix (Fin N) (Fin N) ℂ // A.IsHermitian} × ℝ ↦
        stdSemicircleDensity E * ∑ j : Fin N,
          η / ((q.2 - (N : ℝ) * stdSemicircleDensity E *
            (q.1.property.eigenvalues₀ (j.cast (Fintype.card_fin N).symm) - E)) ^ 2 + η ^ 2)) := by
    refine continuous_const.mul (continuous_finsetSum Finset.univ fun j _ ↦ ?_)
    refine continuous_const.div ?_ fun q ↦ by positivity
    refine ((continuous_snd.sub (continuous_const.mul ?_)).pow 2).add continuous_const
    exact ((continuous_apply _).comp (Matrix.continuous_eigenvalues₀.comp continuous_fst)).sub
      continuous_const
  have heq : (fun p : Ω × ℝ ↦
      (resolventTransform ((H p.1).spectralMeasure (hH p.1) : Measure ℝ)
        (bulkScaledZ E N p.2 η)).im) =
      (fun q : {A : Matrix (Fin N) (Fin N) ℂ // A.IsHermitian} × ℝ ↦
        stdSemicircleDensity E * ∑ j : Fin N,
          η / ((q.2 - (N : ℝ) * stdSemicircleDensity E *
            (q.1.property.eigenvalues₀ (j.cast (Fintype.card_fin N).symm) - E)) ^ 2 + η ^ 2)) ∘
        fun p : Ω × ℝ ↦ (⟨H p.1, hH p.1⟩, p.2) := by
    ext ⟨ω, x⟩
    exact im_resolventTransform_spectralMeasure_eq_sum (H ω) (hH ω) E hρ x hη
  rw [heq]
  exact hcont.measurable.comp ((hsub.comp measurable_fst).prodMk measurable_snd)

private lemma im_resolventTransform_spectralMeasure_bounds {N : ℕ} [NeZero N]
    (A : Matrix (Fin N) (Fin N) ℂ) (hA : A.IsHermitian)
    {E : ℝ} (hE : E ∈ Set.Ioo (-2 : ℝ) 2) (x : ℝ) {η : ℝ} (hη : 0 < η) :
    0 ≤ (resolventTransform (A.spectralMeasure hA : Measure ℝ) (bulkScaledZ E N x η)).im ∧
    (resolventTransform (A.spectralMeasure hA : Measure ℝ) (bulkScaledZ E N x η)).im ≤
      stdSemicircleDensity E * (N : ℝ) * η⁻¹ := by
  have hρ : 0 < stdSemicircleDensity E := stdSemicircleDensity_pos_iff.mpr hE
  rw [bulkScaledZ_def, im_resolventTransform_spectralMeasure_eq_sum A hA E hρ x hη]
  constructor
  · exact mul_nonneg hρ.le (Finset.sum_nonneg fun _ _ ↦ by positivity)
  · calc stdSemicircleDensity E * ∑ j : Fin N,
            η / ((x - (N : ℝ) * stdSemicircleDensity E *
              (hA.eigenvalues₀ (j.cast (Fintype.card_fin N).symm) - E)) ^ 2 + η ^ 2)
        ≤ stdSemicircleDensity E * ∑ _j : Fin N, η⁻¹ := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) hρ.le
          calc η / ((x - (N : ℝ) * stdSemicircleDensity E *
                  (hA.eigenvalues₀ (j.cast (Fintype.card_fin N).symm) - E)) ^ 2 + η ^ 2)
              ≤ η / η ^ 2 := div_le_div_of_nonneg_left hη.le (by positivity) (by nlinarith)
            _ = η⁻¹ := by field_simp [hη.ne']
      _ = stdSemicircleDensity E * (N : ℝ) * η⁻¹ := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_assoc]

private lemma integrable_prod_abs_of_hasCompactSupport {m : ℕ} {ψ : Fin m → ℝ → ℝ}
    (hψ_cont : ∀ a, Continuous (ψ a)) (hψ_supp : ∀ a, HasCompactSupport (ψ a)) :
    Integrable (fun x : Fin m → ℝ ↦ ∏ a : Fin m, |ψ a (x a)|) volume := by
  have hcont : Continuous (fun x : Fin m → ℝ ↦ ∏ a : Fin m, |ψ a (x a)|) :=
    continuous_finsetProd Finset.univ fun a _ ↦ (hψ_cont a).abs.comp (continuous_apply a)
  have hsupp : HasCompactSupport (fun x : Fin m → ℝ ↦ ∏ a : Fin m, |ψ a (x a)|) := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_univ_pi fun a ↦ (hψ_supp a).isCompact) fun x hx a _ ↦ ?_
    have hne : |ψ a (x a)| ≠ 0 := fun h0 ↦ hx (Finset.prod_eq_zero (Finset.mem_univ a) h0)
    exact subset_tsupport (ψ a) (abs_ne_zero.mp hne)
  exact hcont.integrable_of_hasCompactSupport hsupp

private lemma integrable_prod_bulkLinearStat
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : ℕ} {H : Ω → Matrix (Fin N) (Fin N) ℂ}
    (hH : ∀ ω, (H ω).IsHermitian) (hH_meas : ∀ i j : Fin N, Measurable fun ω ↦ H ω i j)
    (E ρ : ℝ) {m : ℕ} {ψ : Fin m → ℝ → ℝ}
    (hψ_cont : ∀ a, Continuous (ψ a)) (hψ_supp : ∀ a, HasCompactSupport (ψ a)) :
    Integrable (fun ω ↦ ∏ a : Fin m, bulkLinearStat (H ω) (hH ω) E ρ (ψ a)) P := by
  have hsub : Measurable
      (fun ω ↦ (⟨H ω, hH ω⟩ : {A : Matrix (Fin N) (Fin N) ℂ // A.IsHermitian})) :=
    (Matrix.measurable_iff.mpr hH_meas).subtype_mk
  have hcont : Continuous (fun A : {A : Matrix (Fin N) (Fin N) ℂ // A.IsHermitian} ↦
      ∏ a : Fin m, bulkLinearStat A.val A.property E ρ (ψ a)) := by
    refine continuous_finsetProd Finset.univ fun a _ ↦ ?_
    simp_rw [bulkLinearStat_def]
    refine continuous_finsetSum Finset.univ fun j _ ↦ (hψ_cont a).comp ?_
    exact continuous_const.mul
      (((continuous_apply _).comp Matrix.continuous_eigenvalues₀).sub continuous_const)
  choose Ba hBa using fun a : Fin m ↦
    (hψ_cont a).bounded_above_of_compact_support (hψ_supp a)
  refine Integrable.of_bound (hcont.measurable.comp hsub).aestronglyMeasurable
    (∏ a : Fin m, (N : ℝ) * max 0 (Ba a)) (.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, Finset.abs_prod]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun a _ ↦ ?_
  rw [bulkLinearStat_def]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hsum : ∑ j : Fin N,
      |ψ a ((N : ℝ) * ρ * ((hH ω).eigenvalues₀ (j.cast (Fintype.card_fin N).symm) - E))| ≤
      ∑ _j : Fin N, max 0 (Ba a) :=
    Finset.sum_le_sum fun j _ ↦
      (by simpa [Real.norm_eq_abs] using hBa a _ : |ψ a _| ≤ Ba a).trans (le_max_right 0 _)
  exact hsum.trans (by simp)

private lemma integrable_prod_poissonLinearStatistic
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : ℕ} [NeZero N] {H : Ω → Matrix (Fin N) (Fin N) ℂ}
    (hH : ∀ ω, (H ω).IsHermitian) (hH_meas : ∀ i j : Fin N, Measurable fun ω ↦ H ω i j)
    {E : ℝ} (hE : E ∈ Set.Ioo (-2 : ℝ) 2) {η : ℝ} (hη : 0 < η)
    {m : ℕ} {ψ : Fin m → ℝ → ℝ}
    (hψ_cont : ∀ a, Continuous (ψ a)) (hψ_supp : ∀ a, HasCompactSupport (ψ a)) :
    Integrable (fun ω ↦ ∏ a : Fin m, (∫ t : ℝ, ψ a t * ((Real.pi * stdSemicircleDensity E)⁻¹ *
        (resolventTransform ((H ω).spectralMeasure (hH ω) : Measure ℝ)
          (bulkScaledZ E N t η)).im))) P := by
  have hρ : 0 < stdSemicircleDensity E := stdSemicircleDensity_pos_iff.mpr hE
  have hGm := measurable_im_resolventTransform_spectralMeasure hH hH_meas hE hη
  have hmeas : Measurable (fun ω ↦ ∏ a : Fin m, (∫ t : ℝ, ψ a t *
      ((Real.pi * stdSemicircleDensity E)⁻¹ *
        (resolventTransform ((H ω).spectralMeasure (hH ω) : Measure ℝ)
          (bulkScaledZ E N t η)).im))) := by
    refine Finset.measurable_prod Finset.univ fun a _ ↦ ?_
    have hjoint : StronglyMeasurable (fun p : Ω × ℝ ↦ ψ a p.2 *
        ((Real.pi * stdSemicircleDensity E)⁻¹ *
          (resolventTransform ((H p.1).spectralMeasure (hH p.1) : Measure ℝ)
            (bulkScaledZ E N p.2 η)).im)) :=
      (((hψ_cont a).measurable.comp measurable_snd).mul
        (measurable_const.mul hGm)).stronglyMeasurable
    exact hjoint.integral_prod_right'.measurable
  refine Integrable.of_bound hmeas.aestronglyMeasurable
    (∏ a : Fin m, (∫ t : ℝ, |ψ a t|) *
      ((Real.pi * stdSemicircleDensity E)⁻¹ * (stdSemicircleDensity E * (N : ℝ) * η⁻¹)))
    (.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, Finset.abs_prod]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun a _ ↦ ?_
  have hinta : Integrable (fun t : ℝ ↦ |ψ a t|) volume :=
    (hψ_cont a).abs.integrable_of_hasCompactSupport (hψ_supp a).abs
  have hint_f : Integrable (fun t : ℝ ↦ ψ a t * ((Real.pi * stdSemicircleDensity E)⁻¹ *
      (resolventTransform ((H ω).spectralMeasure (hH ω) : Measure ℝ)
        (bulkScaledZ E N t η)).im)) volume := by
    have hm_t : Measurable (fun t : ℝ ↦ ψ a t * ((Real.pi * stdSemicircleDensity E)⁻¹ *
        (resolventTransform ((H ω).spectralMeasure (hH ω) : Measure ℝ)
          (bulkScaledZ E N t η)).im)) :=
      (hψ_cont a).measurable.mul
        (measurable_const.mul (hGm.comp (measurable_const.prodMk measurable_id)))
    refine (hinta.mul_const ((Real.pi * stdSemicircleDensity E)⁻¹ *
      (stdSemicircleDensity E * (N : ℝ) * η⁻¹))).mono' hm_t.aestronglyMeasurable
      (.of_forall fun t ↦ ?_)
    obtain ⟨h0, hle⟩ := im_resolventTransform_spectralMeasure_bounds (H ω) (hH ω) hE t hη
    rw [Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_pos (by positivity : 0 < (Real.pi * stdSemicircleDensity E)⁻¹), abs_of_nonneg h0]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle (by positivity)) (abs_nonneg _)
  calc |∫ t : ℝ, ψ a t * ((Real.pi * stdSemicircleDensity E)⁻¹ *
          (resolventTransform ((H ω).spectralMeasure (hH ω) : Measure ℝ)
            (bulkScaledZ E N t η)).im)|
      ≤ ∫ t : ℝ, |ψ a t * ((Real.pi * stdSemicircleDensity E)⁻¹ *
          (resolventTransform ((H ω).spectralMeasure (hH ω) : Measure ℝ)
            (bulkScaledZ E N t η)).im)| := abs_integral_le_integral_abs
    _ ≤ ∫ t : ℝ, |ψ a t| * ((Real.pi * stdSemicircleDensity E)⁻¹ *
          (stdSemicircleDensity E * (N : ℝ) * η⁻¹)) :=
        integral_mono hint_f.abs (hinta.mul_const _) fun t ↦ by
          obtain ⟨h0, hle⟩ := im_resolventTransform_spectralMeasure_bounds (H ω) (hH ω) hE t hη
          rw [abs_mul, abs_mul,
            abs_of_pos (by positivity : 0 < (Real.pi * stdSemicircleDensity E)⁻¹),
            abs_of_nonneg h0]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle (by positivity))
            (abs_nonneg _)
    _ = (∫ t : ℝ, |ψ a t|) * ((Real.pi * stdSemicircleDensity E)⁻¹ *
          (stdSemicircleDensity E * (N : ℝ) * η⁻¹)) := integral_mul_const _ _

private lemma integrable_inv_mul_im_resolvent_pow
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : ℕ} [NeZero N] {H : Ω → Matrix (Fin N) (Fin N) ℂ}
    (hH : ∀ ω, (H ω).IsHermitian) (hH_meas : ∀ i j : Fin N, Measurable fun ω ↦ H ω i j)
    {E : ℝ} (hE : E ∈ Set.Ioo (-2 : ℝ) 2) (m : ℕ) :
    Integrable (fun ω ↦ ((stdSemicircleDensity E)⁻¹ *
        (resolventTransform ((H ω).spectralMeasure (hH ω) : Measure ℝ)
          (bulkScaledZ E N 0 1)).im) ^ m) P := by
  have hρ : 0 < stdSemicircleDensity E := stdSemicircleDensity_pos_iff.mpr hE
  have hGm1 := measurable_im_resolventTransform_spectralMeasure hH hH_meas hE zero_lt_one
  have hmeas : Measurable (fun ω ↦ ((stdSemicircleDensity E)⁻¹ *
      (resolventTransform ((H ω).spectralMeasure (hH ω) : Measure ℝ)
        (bulkScaledZ E N 0 1)).im) ^ m) :=
    (measurable_const.mul (hGm1.comp (measurable_id.prodMk measurable_const))).pow_const m
  refine Integrable.of_bound hmeas.aestronglyMeasurable ((N : ℝ) ^ m) (.of_forall fun ω ↦ ?_)
  obtain ⟨h0, hle⟩ := im_resolventTransform_spectralMeasure_bounds (H ω) (hH ω) hE 0 zero_lt_one
  have hY_le : |(stdSemicircleDensity E)⁻¹ *
      (resolventTransform ((H ω).spectralMeasure (hH ω) : Measure ℝ)
        (bulkScaledZ E N 0 1)).im| ≤ (N : ℝ) := by
    rw [abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hρ.le) h0)]
    calc (stdSemicircleDensity E)⁻¹ *
            (resolventTransform ((H ω).spectralMeasure (hH ω) : Measure ℝ)
              (bulkScaledZ E N 0 1)).im
        ≤ (stdSemicircleDensity E)⁻¹ * (stdSemicircleDensity E * (N : ℝ) * (1 : ℝ)⁻¹) :=
          mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hρ.le)
      _ = (N : ℝ) := by
          rw [inv_one, mul_one, ← mul_assoc, inv_mul_cancel₀ hρ.ne', one_mul]
  rw [Real.norm_eq_abs, abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) hY_le m

private lemma integrable_mul_integral_prod_im_resolvent
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : ℕ} [NeZero N] {H : Ω → Matrix (Fin N) (Fin N) ℂ}
    (hH : ∀ ω, (H ω).IsHermitian) (hH_meas : ∀ i j : Fin N, Measurable fun ω ↦ H ω i j)
    {E : ℝ} (hE : E ∈ Set.Ioo (-2 : ℝ) 2) {η : ℝ} (hη : 0 < η)
    {m : ℕ} {ψ : Fin m → ℝ → ℝ}
    (hψ_cont : ∀ a, Continuous (ψ a)) (hψ_supp : ∀ a, HasCompactSupport (ψ a)) :
    Integrable (fun x : Fin m → ℝ ↦ (∏ a : Fin m, ψ a (x a)) *
        ∫ ω, (∏ a : Fin m,
          (resolventTransform ((H ω).spectralMeasure (hH ω) : Measure ℝ)
            (bulkScaledZ E N (x a) η)).im) ∂P) volume := by
  let B : ℝ := (stdSemicircleDensity E * (N : ℝ) * η⁻¹) ^ m
  have hGm := measurable_im_resolventTransform_spectralMeasure hH hH_meas hE hη
  have hFmeas : Measurable (fun x : Fin m → ℝ ↦
      ∫ ω, (∏ a : Fin m,
        (resolventTransform ((H ω).spectralMeasure (hH ω) : Measure ℝ)
          (bulkScaledZ E N (x a) η)).im) ∂P) := by
    have hjoint_m : Measurable (fun p : Ω × (Fin m → ℝ) ↦ ∏ a : Fin m,
        (resolventTransform ((H p.1).spectralMeasure (hH p.1) : Measure ℝ)
          (bulkScaledZ E N (p.2 a) η)).im) :=
      Finset.measurable_prod Finset.univ fun a _ ↦
        hGm.comp (measurable_fst.prodMk ((measurable_pi_apply a).comp measurable_snd))
    exact hjoint_m.stronglyMeasurable.integral_prod_left'.measurable
  have hψm : Measurable (fun x : Fin m → ℝ ↦ ∏ a : Fin m, ψ a (x a)) :=
    Finset.measurable_prod Finset.univ fun a _ ↦ (hψ_cont a).measurable.comp (measurable_pi_apply a)
  refine ((integrable_prod_abs_of_hasCompactSupport hψ_cont hψ_supp).const_mul B).mono'
    (hψm.mul hFmeas).aestronglyMeasurable (.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, Finset.abs_prod, mul_comm B]
  refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)
  calc |∫ ω, (∏ a : Fin m,
          (resolventTransform ((H ω).spectralMeasure (hH ω) : Measure ℝ)
            (bulkScaledZ E N (x a) η)).im) ∂P|
      ≤ ∫ ω, |∏ a : Fin m,
          (resolventTransform ((H ω).spectralMeasure (hH ω) : Measure ℝ)
            (bulkScaledZ E N (x a) η)).im| ∂P := abs_integral_le_integral_abs
    _ ≤ ∫ _ω, B ∂P := by
        refine integral_mono_of_nonneg (.of_forall fun _ ↦ abs_nonneg _) (integrable_const B)
          (.of_forall fun ω ↦ ?_)
        dsimp only
        rw [Finset.abs_prod]
        have hle_prod : ∏ a : Fin m,
            |(resolventTransform ((H ω).spectralMeasure (hH ω) : Measure ℝ)
              (bulkScaledZ E N (x a) η)).im| ≤
            ∏ _a : Fin m, (stdSemicircleDensity E * (N : ℝ) * η⁻¹) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun a _ ↦ by
            obtain ⟨h0, hle⟩ :=
              im_resolventTransform_spectralMeasure_bounds (H ω) (hH ω) hE (x a) hη
            rwa [abs_of_nonneg h0]
        exact hle_prod.trans_eq (by simp [B])
    _ = B := by simp

private lemma fubini_prod_poissonLinearStatistic
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : ℕ} [NeZero N] {H : Ω → Matrix (Fin N) (Fin N) ℂ}
    (hH : ∀ ω, (H ω).IsHermitian) (hH_meas : ∀ i j : Fin N, Measurable fun ω ↦ H ω i j)
    {E : ℝ} (hE : E ∈ Set.Ioo (-2 : ℝ) 2) {η : ℝ} (hη : 0 < η)
    {m : ℕ} {ψ : Fin m → ℝ → ℝ}
    (hψ_cont : ∀ a, Continuous (ψ a)) (hψ_supp : ∀ a, HasCompactSupport (ψ a)) :
    (∫ ω, ∏ a : Fin m, (∫ t : ℝ, ψ a t * ((Real.pi * stdSemicircleDensity E)⁻¹ *
        (resolventTransform ((H ω).spectralMeasure (hH ω) : Measure ℝ)
          (bulkScaledZ E N t η)).im)) ∂P) =
      ((Real.pi * stdSemicircleDensity E)⁻¹) ^ m *
        ∫ x : Fin m → ℝ, (∏ a : Fin m, ψ a (x a)) *
          ∫ ω, (∏ a : Fin m,
            (resolventTransform ((H ω).spectralMeasure (hH ω) : Measure ℝ)
              (bulkScaledZ E N (x a) η)).im) ∂P := by
  let ρ : ℝ := stdSemicircleDensity E
  let G : Ω → ℝ → ℝ := fun ω t ↦
    (resolventTransform ((H ω).spectralMeasure (hH ω) : Measure ℝ) (bulkScaledZ E N t η)).im
  have hG_meas : Measurable (fun p : Ω × ℝ ↦ G p.1 p.2) :=
    measurable_im_resolventTransform_spectralMeasure hH hH_meas hE hη
  have hG_bound : ∀ ω t, |G ω t| ≤ ρ * (N : ℝ) * η⁻¹ := fun ω t ↦ by
    obtain ⟨h0, hle⟩ := im_resolventTransform_spectralMeasure_bounds (H ω) (hH ω) hE t hη
    rwa [abs_of_nonneg h0]
  have hψ_prod_int := integrable_prod_abs_of_hasCompactSupport hψ_cont hψ_supp
  have hjoint : Integrable
      (fun p : Ω × (Fin m → ℝ) ↦
        (∏ a : Fin m, ψ a (p.2 a)) * (∏ a : Fin m, G p.1 (p.2 a))) (P.prod volume) := by
    let B : ℝ := (ρ * (N : ℝ) * η⁻¹) ^ m
    have hdom : Integrable (fun p : Ω × (Fin m → ℝ) ↦ B * ∏ a : Fin m, |ψ a (p.2 a)|)
        (P.prod volume) :=
      (((integrable_const (1 : ℝ) (μ := P)).mul_prod hψ_prod_int).const_mul B).congr
        (.of_forall fun p ↦ by simp)
    refine hdom.mono' ?_ (.of_forall fun p ↦ ?_)
    · have hm1 : Measurable (fun p : Ω × (Fin m → ℝ) ↦ ∏ a : Fin m, ψ a (p.2 a)) :=
        Finset.measurable_prod Finset.univ fun a _ ↦
          (hψ_cont a).measurable.comp ((measurable_pi_apply a).comp measurable_snd)
      have hm2 : Measurable (fun p : Ω × (Fin m → ℝ) ↦ ∏ a : Fin m, G p.1 (p.2 a)) :=
        Finset.measurable_prod Finset.univ fun a _ ↦
          hG_meas.comp (measurable_fst.prodMk ((measurable_pi_apply a).comp measurable_snd))
      exact (hm1.mul hm2).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul, Finset.abs_prod, Finset.abs_prod, mul_comm B]
      refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)
      have hle_prod : ∏ a : Fin m, |G p.1 (p.2 a)| ≤ ∏ _a : Fin m, (ρ * (N : ℝ) * η⁻¹) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun a _ ↦ hG_bound p.1 (p.2 a)
      exact hle_prod.trans_eq (by simp [B])
  have hstep1 : ∀ ω : Ω,
      ∏ a : Fin m, (∫ t : ℝ, ψ a t * ((Real.pi * ρ)⁻¹ * G ω t)) =
        ((Real.pi * ρ)⁻¹) ^ m *
          ∫ x : Fin m → ℝ, (∏ a : Fin m, ψ a (x a)) * (∏ a : Fin m, G ω (x a)) := by
    intro ω
    have hpull : ∀ a : Fin m,
        ∫ t : ℝ, ψ a t * ((Real.pi * ρ)⁻¹ * G ω t) =
          (Real.pi * ρ)⁻¹ * ∫ t : ℝ, ψ a t * G ω t := fun a ↦ by
      rw [← integral_const_mul]
      exact integral_congr_ae (.of_forall fun t ↦ by ring)
    simp_rw [hpull, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
    congr 1
    rw [← MeasureTheory.integral_fintype_prod_volume_eq_prod (f := fun a t ↦ ψ a t * G ω t)]
    exact integral_congr_ae (.of_forall fun x ↦ Finset.prod_mul_distrib)
  change (∫ ω, ∏ a : Fin m, (∫ t : ℝ, ψ a t * ((Real.pi * ρ)⁻¹ * G ω t)) ∂P) =
    ((Real.pi * ρ)⁻¹) ^ m * ∫ x : Fin m → ℝ, (∏ a : Fin m, ψ a (x a)) *
      ∫ ω, (∏ a : Fin m, G ω (x a)) ∂P
  simp_rw [hstep1]
  rw [integral_const_mul, MeasureTheory.integral_integral_swap hjoint]
  congr 1
  exact integral_congr_ae (.of_forall fun x ↦ by dsimp only; exact integral_const_mul _ _)

private lemma abs_integral_poissonLinearStatistic_sub_dyson_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : ℕ} [NeZero N] {H : Ω → Matrix (Fin N) (Fin N) ℂ}
    (hH : ∀ ω, (H ω).IsHermitian) (hH_meas : ∀ i j : Fin N, Measurable fun ω ↦ H ω i j)
    {E : ℝ} (hE : E ∈ Set.Ioo (-2 : ℝ) 2) {η : ℝ} (hη : 0 < η)
    {m : ℕ} {ψ : Fin m → ℝ → ℝ}
    (hψ_cont : ∀ a, Continuous (ψ a)) (hψ_supp : ∀ a, HasCompactSupport (ψ a))
    {K M : ℝ} (hK : 0 ≤ K)
    (hdet : ∀ ω, |(∏ a : Fin m, (∫ t : ℝ, ψ a t * ((Real.pi * stdSemicircleDensity E)⁻¹ *
        (resolventTransform ((H ω).spectralMeasure (hH ω) : Measure ℝ)
          (bulkScaledZ E N t η)).im))) -
        (∏ a : Fin m, bulkLinearStat (H ω) (hH ω) E (stdSemicircleDensity E) (ψ a))| ≤
        K * ((stdSemicircleDensity E)⁻¹ *
          (resolventTransform ((H ω).spectralMeasure (hH ω) : Measure ℝ)
            (bulkScaledZ E N 0 1)).im) ^ m)
    (hmom : ∫ ω, ((stdSemicircleDensity E)⁻¹ *
        (resolventTransform ((H ω).spectralMeasure (hH ω) : Measure ℝ)
          (bulkScaledZ E N 0 1)).im) ^ m ∂P ≤ M) :
    |(∫ ω, ∏ a : Fin m, (∫ t : ℝ, ψ a t * ((Real.pi * stdSemicircleDensity E)⁻¹ *
        (resolventTransform ((H ω).spectralMeasure (hH ω) : Measure ℝ)
          (bulkScaledZ E N t η)).im)) ∂P) -
     (∫ ω, ∏ a : Fin m, bulkLinearStat (H ω) (hH ω)
        E (stdSemicircleDensity E) (ψ a) ∂P)| ≤ K * M := by
  have hintP := integrable_prod_poissonLinearStatistic (P := P) hH hH_meas hE hη hψ_cont hψ_supp
  have hint0 := integrable_prod_bulkLinearStat (P := P) hH hH_meas
    E (stdSemicircleDensity E) hψ_cont hψ_supp
  have hintY := integrable_inv_mul_im_resolvent_pow (P := P) hH hH_meas hE m
  rw [← integral_sub hintP hint0]
  calc |∫ ω, ((∏ a : Fin m, (∫ t : ℝ, ψ a t * ((Real.pi * stdSemicircleDensity E)⁻¹ *
            (resolventTransform ((H ω).spectralMeasure (hH ω) : Measure ℝ)
              (bulkScaledZ E N t η)).im))) -
          (∏ a : Fin m, bulkLinearStat (H ω) (hH ω)
            E (stdSemicircleDensity E) (ψ a))) ∂P|
      ≤ ∫ ω, |(∏ a : Fin m, (∫ t : ℝ, ψ a t * ((Real.pi * stdSemicircleDensity E)⁻¹ *
            (resolventTransform ((H ω).spectralMeasure (hH ω) : Measure ℝ)
              (bulkScaledZ E N t η)).im))) -
          (∏ a : Fin m, bulkLinearStat (H ω) (hH ω)
            E (stdSemicircleDensity E) (ψ a))| ∂P := abs_integral_le_integral_abs
    _ ≤ ∫ ω, K * ((stdSemicircleDensity E)⁻¹ *
          (resolventTransform ((H ω).spectralMeasure (hH ω) : Measure ℝ)
            (bulkScaledZ E N 0 1)).im) ^ m ∂P :=
        integral_mono (hintP.sub hint0).abs (hintY.const_mul K) hdet
    _ = K * ∫ ω, ((stdSemicircleDensity E)⁻¹ *
          (resolventTransform ((H ω).spectralMeasure (hH ω) : Measure ℝ)
            (bulkScaledZ E N 0 1)).im) ^ m ∂P := integral_const_mul _ _
    _ ≤ K * M := mul_le_mul_of_nonneg_left hmom hK

private lemma tendsto_sub_prod_poissonLinearStatistic
    {Ω Ω' : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] [∀ N, MeasurableSpace (Ω' N)]
    {P : ∀ N, Measure (Ω N)} {P' : ∀ N, Measure (Ω' N)}
    [∀ N, IsProbabilityMeasure (P N)] [∀ N, IsProbabilityMeasure (P' N)]
    {H : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℂ}
    {H' : ∀ N, Ω' N → Matrix (Fin N) (Fin N) ℂ}
    (hH : ∀ N, 0 < N → ∀ ω, (H N ω).IsHermitian)
    (hH_meas : ∀ N, 0 < N → ∀ i j : Fin N, Measurable fun ω ↦ H N ω i j)
    (hH' : ∀ N, 0 < N → ∀ ω', (H' N ω').IsHermitian)
    (hH'_meas : ∀ N, 0 < N → ∀ i j : Fin N, Measurable fun ω' ↦ H' N ω' i j)
    {E : ℝ} (hE : E ∈ Set.Ioo (-2 : ℝ) 2)
    (hGreen : ∀ (k : ℕ), 1 ≤ k → ∀ {R η : ℝ}, 0 < R → 0 < η → ∀ ε > 0,
      ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ x : Fin k → ℝ, (∀ r, |x r| ≤ R) →
        |(∫ ω, ∏ r : Fin k, (resolventTransform ((H (n + 1) ω).spectralMeasure
            (hH (n + 1) (Nat.succ_pos n) ω) : Measure ℝ)
            (bulkScaledZ E (n + 1) (x r) η)).im ∂(P (n + 1))) -
         (∫ ω', ∏ r : Fin k, (resolventTransform ((H' (n + 1) ω').spectralMeasure
            (hH' (n + 1) (Nat.succ_pos n) ω') : Measure ℝ)
            (bulkScaledZ E (n + 1) (x r) η)).im ∂(P' (n + 1)))| ≤ ε)
    {m : ℕ} (hm : 1 ≤ m) {η : ℝ} (hη : 0 < η) {ψ : Fin m → ℝ → ℝ}
    (hψ_cont : ∀ a, Continuous (ψ a)) (hψ_supp : ∀ a, HasCompactSupport (ψ a)) :
    Tendsto (fun n : ℕ ↦
      (∫ ω, ∏ a : Fin m, (∫ t : ℝ, ψ a t * ((Real.pi * stdSemicircleDensity E)⁻¹ *
          (resolventTransform ((H (n + 1) ω).spectralMeasure
            (hH (n + 1) (Nat.succ_pos n) ω) : Measure ℝ)
            (bulkScaledZ E (n + 1) t η)).im)) ∂(P (n + 1))) -
      (∫ ω', ∏ a : Fin m, (∫ t : ℝ, ψ a t * ((Real.pi * stdSemicircleDensity E)⁻¹ *
          (resolventTransform ((H' (n + 1) ω').spectralMeasure
            (hH' (n + 1) (Nat.succ_pos n) ω') : Measure ℝ)
            (bulkScaledZ E (n + 1) t η)).im)) ∂(P' (n + 1))))
      atTop (nhds 0) := by
  let ρ : ℝ := stdSemicircleDensity E
  have hρ : 0 < ρ := stdSemicircleDensity_pos_iff.mpr hE
  choose Ra hRa using fun a : Fin m ↦ (hψ_supp a).isBounded.subset_closedBall (0 : ℝ)
  let R : ℝ := 1 + ∑ a : Fin m, max 0 (Ra a)
  have hR_pos : 0 < R := by
    have : 0 ≤ ∑ a : Fin m, max 0 (Ra a) := Finset.sum_nonneg fun _ _ ↦ le_max_left 0 _
    linarith
  have hψ_zero_outside : ∀ a : Fin m, ∀ t : ℝ, R < |t| → ψ a t = 0 := by
    intro a t ht
    by_contra hne
    have hmem := hRa a (subset_tsupport (ψ a) hne)
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hmem
    have hle : max 0 (Ra a) ≤ ∑ b : Fin m, max 0 (Ra b) :=
      Finset.single_le_sum (fun _ _ ↦ le_max_left 0 _) (Finset.mem_univ a)
    linarith [le_max_right 0 (Ra a)]
  have hψ_prod_int := integrable_prod_abs_of_hasCompactSupport hψ_cont hψ_supp
  let Iψ : ℝ := ∫ x : Fin m → ℝ, ∏ a : Fin m, |ψ a (x a)|
  have hIψ_nonneg : 0 ≤ Iψ := integral_nonneg fun _ ↦ Finset.prod_nonneg fun _ _ ↦ abs_nonneg _
  let Kconst : ℝ := ((Real.pi * ρ)⁻¹) ^ m * (Iψ + 1)
  have hKconst_pos : 0 < Kconst := by positivity
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := hGreen m hm hR_pos hη (ε / (2 * Kconst)) (by positivity)
  refine ⟨N₀, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero,
    fubini_prod_poissonLinearStatistic (hH (n + 1) (Nat.succ_pos n))
      (hH_meas (n + 1) (Nat.succ_pos n)) hE hη hψ_cont hψ_supp,
    fubini_prod_poissonLinearStatistic (hH' (n + 1) (Nat.succ_pos n))
      (hH'_meas (n + 1) (Nat.succ_pos n)) hE hη hψ_cont hψ_supp,
    ← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < ((Real.pi * ρ)⁻¹) ^ m)]
  let F₁ : (Fin m → ℝ) → ℝ := fun x ↦
    ∫ ω, (∏ a : Fin m,
      (resolventTransform ((H (n + 1) ω).spectralMeasure
        (hH (n + 1) (Nat.succ_pos n) ω) : Measure ℝ)
        (bulkScaledZ E (n + 1) (x a) η)).im) ∂(P (n + 1))
  let F₂ : (Fin m → ℝ) → ℝ := fun x ↦
    ∫ ω', (∏ a : Fin m,
      (resolventTransform ((H' (n + 1) ω').spectralMeasure
        (hH' (n + 1) (Nat.succ_pos n) ω') : Measure ℝ)
        (bulkScaledZ E (n + 1) (x a) η)).im) ∂(P' (n + 1))
  have hint1 := integrable_mul_integral_prod_im_resolvent (P := P (n + 1))
    (hH (n + 1) (Nat.succ_pos n)) (hH_meas (n + 1) (Nat.succ_pos n)) hE hη hψ_cont hψ_supp
  have hint2 := integrable_mul_integral_prod_im_resolvent (P := P' (n + 1))
    (hH' (n + 1) (Nat.succ_pos n)) (hH'_meas (n + 1) (Nat.succ_pos n)) hE hη hψ_cont hψ_supp
  have hdiff_int :
      |(∫ x : Fin m → ℝ, (∏ a : Fin m, ψ a (x a)) * F₁ x) -
       (∫ x : Fin m → ℝ, (∏ a : Fin m, ψ a (x a)) * F₂ x)| ≤
      (ε / (2 * Kconst)) * Iψ := by
    rw [← integral_sub hint1 hint2]
    have heq : (fun x : Fin m → ℝ ↦
        (∏ a : Fin m, ψ a (x a)) * F₁ x - (∏ a : Fin m, ψ a (x a)) * F₂ x) =
        fun x ↦ (∏ a : Fin m, ψ a (x a)) * (F₁ x - F₂ x) := funext fun _ ↦ by ring
    rw [heq]
    calc |∫ x : Fin m → ℝ, (∏ a : Fin m, ψ a (x a)) * (F₁ x - F₂ x)|
        ≤ ∫ x : Fin m → ℝ, |(∏ a : Fin m, ψ a (x a)) * (F₁ x - F₂ x)| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ x : Fin m → ℝ, (ε / (2 * Kconst)) * ∏ a : Fin m, |ψ a (x a)| := by
          have hint_diff : Integrable
              (fun x : Fin m → ℝ ↦ (∏ a : Fin m, ψ a (x a)) * (F₁ x - F₂ x)) volume :=
            (hint1.sub hint2).congr (.of_forall fun x ↦ by dsimp only [Pi.sub_apply, F₁, F₂]; ring)
          refine integral_mono hint_diff.abs (hψ_prod_int.const_mul (ε / (2 * Kconst))) fun x ↦ ?_
          rw [abs_mul, Finset.abs_prod]
          by_cases hx : ∀ a : Fin m, |x a| ≤ R
          · rw [mul_comm (ε / (2 * Kconst))]
            exact mul_le_mul_of_nonneg_left (hN₀ n hn x hx)
              (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)
          · push Not at hx
            obtain ⟨a, ha⟩ := hx
            have h0 : ∏ b : Fin m, |ψ b (x b)| = 0 :=
              Finset.prod_eq_zero (Finset.mem_univ a)
                (by rw [hψ_zero_outside a (x a) ha, abs_zero])
            rw [h0, zero_mul, mul_zero]
      _ = (ε / (2 * Kconst)) * Iψ := integral_const_mul _ _
  calc ((Real.pi * ρ)⁻¹) ^ m *
        |(∫ x : Fin m → ℝ, (∏ a : Fin m, ψ a (x a)) * F₁ x) -
         (∫ x : Fin m → ℝ, (∏ a : Fin m, ψ a (x a)) * F₂ x)|
      ≤ ((Real.pi * ρ)⁻¹) ^ m * ((ε / (2 * Kconst)) * Iψ) :=
        mul_le_mul_of_nonneg_left hdiff_int (by positivity)
    _ ≤ ((Real.pi * ρ)⁻¹) ^ m * ((ε / (2 * Kconst)) * (Iψ + 1)) := by gcongr; linarith
    _ = ε / 2 := by
        dsimp only [Kconst]
        have h1 : ((Real.pi * ρ)⁻¹) ^ m ≠ 0 := by positivity
        have h2 : Iψ + 1 ≠ 0 := by positivity
        field_simp [h1, h2]
    _ < ε := by linarith

private lemma tendsto_sub_prod_bulkLinearStat
    {Ω Ω' : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] [∀ N, MeasurableSpace (Ω' N)]
    {P : ∀ N, Measure (Ω N)} {P' : ∀ N, Measure (Ω' N)}
    [∀ N, IsProbabilityMeasure (P N)] [∀ N, IsProbabilityMeasure (P' N)]
    {H : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℂ}
    {H' : ∀ N, Ω' N → Matrix (Fin N) (Fin N) ℂ}
    (hH : ∀ N, 0 < N → ∀ ω, (H N ω).IsHermitian)
    (hH_meas : ∀ N, 0 < N → ∀ i j : Fin N, Measurable fun ω ↦ H N ω i j)
    (hH' : ∀ N, 0 < N → ∀ ω', (H' N ω').IsHermitian)
    (hH'_meas : ∀ N, 0 < N → ∀ i j : Fin N, Measurable fun ω' ↦ H' N ω' i j)
    {E : ℝ} (hE : E ∈ Set.Ioo (-2 : ℝ) 2)
    (hGreen : ∀ (k : ℕ), 1 ≤ k → ∀ {R η : ℝ}, 0 < R → 0 < η → ∀ ε > 0,
      ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ x : Fin k → ℝ, (∀ r, |x r| ≤ R) →
        |(∫ ω, ∏ r : Fin k, (resolventTransform ((H (n + 1) ω).spectralMeasure
            (hH (n + 1) (Nat.succ_pos n) ω) : Measure ℝ)
            (bulkScaledZ E (n + 1) (x r) η)).im ∂(P (n + 1))) -
         (∫ ω', ∏ r : Fin k, (resolventTransform ((H' (n + 1) ω').spectralMeasure
            (hH' (n + 1) (Nat.succ_pos n) ω') : Measure ℝ)
            (bulkScaledZ E (n + 1) (x r) η)).im ∂(P' (n + 1)))| ≤ ε)
    (hMoment : ∀ (k : ℕ), 1 ≤ k → ∃ C > (0 : ℝ), ∀ᶠ n in Filter.atTop,
      ∫ ω', ((resolventTransform ((H' (n + 1) ω').spectralMeasure
          (hH' (n + 1) (Nat.succ_pos n) ω') : Measure ℝ)
          (bulkScaledZ E (n + 1) 0 1)).im) ^ k ∂(P' (n + 1)) ≤ C)
    {m : ℕ} (hm : 1 ≤ m) {ψ : Fin m → ℝ → ℝ}
    (hψ_cont : ∀ a, Continuous (ψ a)) (hψ_supp : ∀ a, HasCompactSupport (ψ a)) :
    Tendsto (fun n : ℕ ↦
      (∫ ω, ∏ a : Fin m, bulkLinearStat (H (n + 1) ω)
          (hH (n + 1) (Nat.succ_pos n) ω) E (stdSemicircleDensity E) (ψ a) ∂(P (n + 1))) -
      (∫ ω', ∏ a : Fin m, bulkLinearStat (H' (n + 1) ω')
          (hH' (n + 1) (Nat.succ_pos n) ω') E (stdSemicircleDensity E) (ψ a) ∂(P' (n + 1))))
      atTop (nhds 0) := by
  let ρ : ℝ := stdSemicircleDensity E
  have hρ : 0 < ρ := stdSemicircleDensity_pos_iff.mpr hE
  obtain ⟨Cm, hCm_pos, hCm_ev⟩ := hMoment m hm
  obtain ⟨N_mom, hN_mom⟩ := hGreen m hm zero_lt_one zero_lt_one 1 zero_lt_one
  let M : ℝ := (ρ⁻¹) ^ m * (Cm + 1)
  have hM_pos : 0 < M := by positivity
  have hY_mom_both : ∀ᶠ n in atTop,
      (∫ ω, (ρ⁻¹ * (resolventTransform ((H (n + 1) ω).spectralMeasure
          (hH (n + 1) (Nat.succ_pos n) ω) : Measure ℝ)
          (bulkScaledZ E (n + 1) 0 1)).im) ^ m ∂(P (n + 1)) ≤ M) ∧
      (∫ ω', (ρ⁻¹ * (resolventTransform ((H' (n + 1) ω').spectralMeasure
          (hH' (n + 1) (Nat.succ_pos n) ω') : Measure ℝ)
          (bulkScaledZ E (n + 1) 0 1)).im) ^ m ∂(P' (n + 1)) ≤ M) := by
    filter_upwards [hCm_ev, eventually_ge_atTop N_mom] with n hn_cm hn_ge
    have hcomp := hN_mom n hn_ge (fun _ ↦ 0) (fun _ ↦ by simp)
    simp only [Finset.prod_const, Finset.card_fin] at hcomp
    have hH_le : ∫ ω, ((resolventTransform ((H (n + 1) ω).spectralMeasure
        (hH (n + 1) (Nat.succ_pos n) ω) : Measure ℝ)
        (bulkScaledZ E (n + 1) 0 1)).im) ^ m ∂(P (n + 1)) ≤ Cm + 1 := by
      linarith [(abs_le.mp hcomp).2]
    constructor
    · simp_rw [mul_pow, integral_const_mul]
      exact mul_le_mul_of_nonneg_left hH_le (by positivity)
    · simp_rw [mul_pow, integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hn_cm.trans (by linarith)) (by positivity)
  choose Ca hCa_pos hCa_P hCa_0 hCa_err using
    fun a : Fin m ↦ exists_poisson_approx_of_hasCompactSupport (hψ_cont a) (hψ_supp a)
  let C : ℝ := 1 + ∑ a : Fin m, Ca a
  have hC_pos : 0 < C := by
    have : 0 ≤ ∑ a : Fin m, Ca a := Finset.sum_nonneg fun a _ ↦ (hCa_pos a).le
    linarith
  have hCa_le_C : ∀ a : Fin m, Ca a ≤ C := fun a ↦ by
    have := Finset.single_le_sum (fun b _ ↦ (hCa_pos b).le) (Finset.mem_univ a)
    linarith
  have hdet_diff : ∀ {δ : ℝ}, 0 < δ → ∃ η ∈ Set.Ioc (0 : ℝ) 1,
      ∀ {N : ℕ} [NeZero N] (A : Matrix (Fin N) (Fin N) ℂ) (hA : A.IsHermitian),
        |(∏ a : Fin m, (∫ t : ℝ, ψ a t * ((Real.pi * ρ)⁻¹ *
            (resolventTransform (A.spectralMeasure hA : Measure ℝ)
              (bulkScaledZ E N t η)).im))) -
         (∏ a : Fin m, bulkLinearStat A hA E ρ (ψ a))| ≤
          ((m : ℝ) * C ^ (m - 1) * δ) *
            (ρ⁻¹ * (resolventTransform (A.spectralMeasure hA : Measure ℝ)
              (bulkScaledZ E N 0 1)).im) ^ m := by
    intro δ hδ
    choose ηa hηa_mem hηa_err using fun a : Fin m ↦ hCa_err a δ hδ
    have hne : (Finset.univ : Finset (Fin m)).Nonempty :=
      Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hm)
    let η : ℝ := Finset.univ.inf' hne ηa
    have hη_pos : 0 < η := (Finset.lt_inf'_iff hne).mpr fun a _ ↦ (hηa_mem a).1
    have hη_le_a : ∀ a : Fin m, η ≤ ηa a := fun a ↦ Finset.inf'_le ηa (Finset.mem_univ a)
    have hη_le1 : η ≤ 1 := by
      obtain ⟨a, _⟩ := hne
      exact (hη_le_a a).trans (hηa_mem a).2
    refine ⟨η, ⟨hη_pos, hη_le1⟩, fun {N} _ A hA ↦ ?_⟩
    let Y : ℝ := ρ⁻¹ * (resolventTransform (A.spectralMeasure hA : Measure ℝ)
      (bulkScaledZ E N 0 1)).im
    have hY_eq : Y = ∑ j : Fin N,
        1 / (1 + ((N : ℝ) * ρ * (hA.eigenvalues₀ (j.cast (Fintype.card_fin N).symm) - E)) ^ 2) := by
      dsimp only [Y, bulkScaledZ]
      rw [zero_div, add_zero]
      exact inv_mul_im_resolventTransform_spectralMeasure_one A hA E hρ
    have hY_nonneg : 0 ≤ Y := hY_eq ▸ Finset.sum_nonneg fun _ _ ↦ by positivity
    let f : Fin m → ℝ := fun a ↦ ∫ t : ℝ, ψ a t * ((Real.pi * ρ)⁻¹ *
      (resolventTransform (A.spectralMeasure hA : Measure ℝ) (bulkScaledZ E N t η)).im)
    let g : Fin m → ℝ := fun a ↦ bulkLinearStat A hA E ρ (ψ a)
    have hf_eq : ∀ a : Fin m, f a = ∑ j : Fin N, ∫ t : ℝ, ψ a t * poissonKernel η
        (t - (N : ℝ) * ρ * (hA.eigenvalues₀ (j.cast (Fintype.card_fin N).symm) - E)) :=
      fun a ↦ integral_mul_im_resolventTransform_spectralMeasure A hA E hρ hη_pos
        (hψ_cont a) (hψ_supp a)
    have hf_bound : ∀ a : Fin m, |f a| ≤ C * Y := fun a ↦ by
      rw [hf_eq a, hY_eq, Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      refine (hCa_P a η ⟨hη_pos, hη_le1⟩ _).trans ?_
      rw [mul_one_div]
      exact div_le_div_of_nonneg_right (hCa_le_C a) (by positivity)
    have hg_bound : ∀ a : Fin m, |g a| ≤ C * Y := fun a ↦ by
      dsimp only [g]
      rw [bulkLinearStat_def, hY_eq, Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      refine (hCa_0 a _).trans ?_
      rw [mul_one_div]
      exact div_le_div_of_nonneg_right (hCa_le_C a) (by positivity)
    have hfg_bound : ∀ a : Fin m, |f a - g a| ≤ δ * Y := fun a ↦ by
      dsimp only [g]
      rw [hf_eq a, bulkLinearStat_def, ← Finset.sum_sub_distrib, hY_eq, Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      rw [mul_one_div]
      exact hηa_err a η ⟨hη_pos, hη_le_a a⟩ _
    have hprod := abs_prod_sub_prod_le Finset.univ f g (mul_nonneg hC_pos.le hY_nonneg)
      (mul_nonneg hδ.le hY_nonneg) (fun a _ ↦ hf_bound a) (fun a _ ↦ hg_bound a)
      (fun a _ ↦ hfg_bound a)
    rw [Finset.card_fin] at hprod
    refine hprod.trans_eq ?_
    rw [mul_pow]
    have hYpow : Y ^ (m - 1) * Y = Y ^ m := by rw [← pow_succ, Nat.sub_add_cancel hm]
    calc (m : ℝ) * (C ^ (m - 1) * Y ^ (m - 1)) * (δ * Y)
        = (m : ℝ) * C ^ (m - 1) * δ * (Y ^ (m - 1) * Y) := by ring
      _ = (m : ℝ) * C ^ (m - 1) * δ * Y ^ m := by rw [hYpow]
  rw [Metric.tendsto_atTop]
  intro ε hε
  set δ : ℝ := ε / (3 * ((m : ℝ) * C ^ (m - 1) * M))
  have hδ : 0 < δ := by
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    positivity
  obtain ⟨η, hη_mem, hη_det⟩ := hdet_diff hδ
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp
    (tendsto_sub_prod_poissonLinearStatistic hH hH_meas hH' hH'_meas hE hGreen hm hη_mem.1
      hψ_cont hψ_supp)) (ε / 3) (by positivity)
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp hY_mom_both
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  obtain ⟨hYm_H, hYm_H'⟩ := hN₂ n ((le_max_right N₁ N₂).trans hn)
  have hmid : |(∫ ω, ∏ a : Fin m, (∫ t : ℝ, ψ a t * ((Real.pi * ρ)⁻¹ *
      (resolventTransform ((H (n + 1) ω).spectralMeasure
        (hH (n + 1) (Nat.succ_pos n) ω) : Measure ℝ)
        (bulkScaledZ E (n + 1) t η)).im)) ∂(P (n + 1))) -
      (∫ ω', ∏ a : Fin m, (∫ t : ℝ, ψ a t * ((Real.pi * ρ)⁻¹ *
      (resolventTransform ((H' (n + 1) ω').spectralMeasure
        (hH' (n + 1) (Nat.succ_pos n) ω') : Measure ℝ)
        (bulkScaledZ E (n + 1) t η)).im)) ∂(P' (n + 1)))| < ε / 3 := by
    simpa [Real.dist_eq] using hN₁ n ((le_max_left N₁ N₂).trans hn)
  have hcoef_eq : (m : ℝ) * C ^ (m - 1) * δ * M = ε / 3 := by
    dsimp only [δ]
    have hden : (m : ℝ) * C ^ (m - 1) * M ≠ 0 := by
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
      positivity
    field_simp [hden]
  have hH_err := (abs_integral_poissonLinearStatistic_sub_dyson_le (P := P (n + 1))
    (hH (n + 1) (Nat.succ_pos n)) (hH_meas (n + 1) (Nat.succ_pos n)) hE hη_mem.1
    hψ_cont hψ_supp (by positivity)
    (fun ω ↦ hη_det (H (n + 1) ω) (hH (n + 1) (Nat.succ_pos n) ω)) hYm_H).trans_eq hcoef_eq
  have hH'_err := (abs_integral_poissonLinearStatistic_sub_dyson_le (P := P' (n + 1))
    (hH' (n + 1) (Nat.succ_pos n)) (hH'_meas (n + 1) (Nat.succ_pos n)) hE hη_mem.1
    hψ_cont hψ_supp (by positivity)
    (fun ω' ↦ hη_det (H' (n + 1) ω') (hH' (n + 1) (Nat.succ_pos n) ω')) hYm_H').trans_eq hcoef_eq
  dsimp only [ρ] at hmid
  rw [Real.dist_eq, sub_zero, abs_lt]
  constructor <;> linarith [abs_le.mp hH_err, abs_le.mp hH'_err, abs_lt.mp hmid]

private lemma tendsto_list_sum {α : Type*} (L : List α) (f : α → ℕ → ℝ) (l : α → ℝ)
    (h : ∀ a ∈ L, Tendsto (f a) atTop (nhds (l a))) :
    Tendsto (fun n ↦ (L.map fun a ↦ f a n).sum) atTop (nhds (L.map l).sum) := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (h a List.mem_cons_self).add
      (ih fun b hb ↦ h b (List.mem_cons_of_mem a hb))

private lemma integral_list_sum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {α : Type*} (L : List α) (f : α → Ω → ℝ) (hf : ∀ a ∈ L, Integrable (f a) P) :
    ∫ ω, (L.map fun a ↦ f a ω).sum ∂P = (L.map fun a ↦ ∫ ω, f a ω ∂P).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons]
    have hL : Integrable (fun ω ↦ (L.map fun b ↦ f b ω).sum) P := by
      clear ih
      induction L with
      | nil => simp
      | cons b L' ih' =>
        simp only [List.map_cons, List.sum_cons]
        exact (hf b (List.mem_cons_of_mem a List.mem_cons_self)).add
          (ih' fun c hc ↦ hf c (by
            rcases List.mem_cons.mp hc with rfl | hc'
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem a (List.mem_cons_of_mem b hc')))
    rw [integral_add (hf a List.mem_cons_self) hL,
      ih fun b hb ↦ hf b (List.mem_cons_of_mem a hb)]

/-! ### Main comparison-to-universality theorem -/

/-- **Comparison-to-universality theorem.** If two Hermitian random matrix ensembles `H` and `H'`
have matching microscopic multi-point bulk resolvent expectations at `E ∈ (-2, 2)`, the reference
ensemble `H'` satisfies uniform `η = 1` resolvent moment bounds at `E`, and `H'` obeys Dyson
sine-kernel bulk universality on compactly supported tensor products, then `H` obeys Dyson
sine-kernel bulk universality for every `k ≥ 1` and every continuous compactly supported observable
`O ∈ C_c(ℝ^k)`. -/
theorem bulk_sine_kernel_universality_of_comparison
    {Ω Ω' : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] [∀ N, MeasurableSpace (Ω' N)]
    {P : ∀ N, Measure (Ω N)} {P' : ∀ N, Measure (Ω' N)}
    [∀ N, IsProbabilityMeasure (P N)] [∀ N, IsProbabilityMeasure (P' N)]
    {H : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℂ}
    {H' : ∀ N, Ω' N → Matrix (Fin N) (Fin N) ℂ}
    (hH : ∀ N, 0 < N → ∀ ω, (H N ω).IsHermitian)
    (hH_meas : ∀ N, 0 < N → ∀ i j : Fin N, Measurable fun ω ↦ H N ω i j)
    (hH' : ∀ N, 0 < N → ∀ ω', (H' N ω').IsHermitian)
    (hH'_meas : ∀ N, 0 < N → ∀ i j : Fin N, Measurable fun ω' ↦ H' N ω' i j)
    {E : ℝ} (hE : E ∈ Set.Ioo (-2 : ℝ) 2)
    (hGreen : ∀ (k : ℕ), 1 ≤ k → ∀ {R η : ℝ}, 0 < R → 0 < η → ∀ ε > 0,
      ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ x : Fin k → ℝ, (∀ r, |x r| ≤ R) →
        |(∫ ω, ∏ r : Fin k, (resolventTransform ((H (n + 1) ω).spectralMeasure
            (hH (n + 1) (Nat.succ_pos n) ω) : Measure ℝ)
            (bulkScaledZ E (n + 1) (x r) η)).im ∂(P (n + 1))) -
         (∫ ω', ∏ r : Fin k, (resolventTransform ((H' (n + 1) ω').spectralMeasure
            (hH' (n + 1) (Nat.succ_pos n) ω') : Measure ℝ)
            (bulkScaledZ E (n + 1) (x r) η)).im ∂(P' (n + 1)))| ≤ ε)
    (hMoment : ∀ (k : ℕ), 1 ≤ k → ∃ C > (0 : ℝ), ∀ᶠ n in Filter.atTop,
      ∫ ω', ((resolventTransform ((H' (n + 1) ω').spectralMeasure
          (hH' (n + 1) (Nat.succ_pos n) ω') : Measure ℝ)
          (bulkScaledZ E (n + 1) 0 1)).im) ^ k ∂(P' (n + 1)) ≤ C)
    (hUniv : ∀ (k : ℕ), 1 ≤ k → ∀ (φ : Fin k → ℝ → ℝ),
      (∀ r, Continuous (φ r)) → (∀ r, HasCompactSupport (φ r)) →
      Filter.Tendsto
        (fun n : ℕ ↦ ∫ ω', empiricalCorrelationSum (H' (n + 1) ω')
          (hH' (n + 1) (Nat.succ_pos n) ω')
          k E (stdSemicircleDensity E) (fun x ↦ ∏ r, φ r (x r)) ∂(P' (n + 1)))
        Filter.atTop (nhds (∫ x : Fin k → ℝ, (∏ r, φ r (x r)) * sineKernelCorrelation k x)))
    {k : ℕ} (hk : 1 ≤ k) {O : (Fin k → ℝ) → ℝ}
    (hO_cont : Continuous O) (hO_supp : HasCompactSupport O) :
    Filter.Tendsto
      (fun n : ℕ ↦ ∫ ω, empiricalCorrelationSum (H (n + 1) ω)
        (hH (n + 1) (Nat.succ_pos n) ω)
        k E (stdSemicircleDensity E) O ∂(P (n + 1)))
      Filter.atTop (nhds (∫ x : Fin k → ℝ, O x * sineKernelCorrelation k x)) := by
  -- Step 1: Universality for `H` on every compactly supported tensor product.
  have hH_tensor : ∀ (φ : Fin k → ℝ → ℝ),
      (∀ r, Continuous (φ r)) → (∀ r, HasCompactSupport (φ r)) →
      Tendsto
        (fun n : ℕ ↦ ∫ ω, empiricalCorrelationSum (H (n + 1) ω)
          (hH (n + 1) (Nat.succ_pos n) ω) k E (stdSemicircleDensity E)
          (fun x ↦ ∏ r, φ r (x r)) ∂(P (n + 1)))
        atTop (nhds (∫ x : Fin k → ℝ, (∏ r, φ r (x r)) * sineKernelCorrelation k x)) := by
    intro φ hφ_cont hφ_supp
    obtain ⟨T, hT_prop, hT_eq⟩ :=
      exists_linearComb_bulkLinearStat_eq_empiricalCorrelationSum k hk φ hφ_cont hφ_supp
    have hdiff_tendsto : Tendsto (fun n : ℕ ↦
        (∫ ω, empiricalCorrelationSum (H (n + 1) ω) (hH (n + 1) (Nat.succ_pos n) ω)
          k E (stdSemicircleDensity E) (fun x ↦ ∏ r, φ r (x r)) ∂(P (n + 1))) -
        (∫ ω', empiricalCorrelationSum (H' (n + 1) ω') (hH' (n + 1) (Nat.succ_pos n) ω')
          k E (stdSemicircleDensity E) (fun x ↦ ∏ r, φ r (x r)) ∂(P' (n + 1))))
        atTop (nhds 0) := by
      have hrewrite : ∀ n : ℕ,
          (∫ ω, empiricalCorrelationSum (H (n + 1) ω) (hH (n + 1) (Nat.succ_pos n) ω)
            k E (stdSemicircleDensity E) (fun x ↦ ∏ r, φ r (x r)) ∂(P (n + 1))) -
          (∫ ω', empiricalCorrelationSum (H' (n + 1) ω') (hH' (n + 1) (Nat.succ_pos n) ω')
            k E (stdSemicircleDensity E) (fun x ↦ ∏ r, φ r (x r)) ∂(P' (n + 1))) =
          (T.map fun t ↦ (t.1 : ℝ) *
            ((∫ ω, ∏ a : Fin t.2.1, bulkLinearStat (H (n + 1) ω)
                (hH (n + 1) (Nat.succ_pos n) ω) E (stdSemicircleDensity E) (t.2.2 a)
                ∂(P (n + 1))) -
             (∫ ω', ∏ a : Fin t.2.1, bulkLinearStat (H' (n + 1) ω')
                (hH' (n + 1) (Nat.succ_pos n) ω') E (stdSemicircleDensity E) (t.2.2 a)
                ∂(P' (n + 1))))).sum := by
        intro n
        simp_rw [hT_eq]
        rw [integral_list_sum T _ fun t ht ↦
              (integrable_prod_bulkLinearStat (P := P (n + 1))
                (hH (n + 1) (Nat.succ_pos n)) (hH_meas (n + 1) (Nat.succ_pos n))
                E (stdSemicircleDensity E) (hT_prop t ht).2.1 (hT_prop t ht).2.2).const_mul _,
            integral_list_sum T _ fun t ht ↦
              (integrable_prod_bulkLinearStat (P := P' (n + 1))
                (hH' (n + 1) (Nat.succ_pos n)) (hH'_meas (n + 1) (Nat.succ_pos n))
                E (stdSemicircleDensity E) (hT_prop t ht).2.1 (hT_prop t ht).2.2).const_mul _]
        simp_rw [integral_const_mul]
        clear hT_prop hT_eq
        induction T with
        | nil => simp
        | cons t T' ih =>
          simp only [List.map_cons, List.sum_cons]
          linarith [ih]
      simp_rw [hrewrite]
      have h0 : (T.map fun _ ↦ (0 : ℝ)).sum = 0 := by
        clear hT_prop hT_eq
        induction T with
        | nil => simp
        | cons _ _ ih => simp
      rw [← h0]
      refine tendsto_list_sum T _ _ fun t ht ↦ ?_
      obtain ⟨hm_ge, hc, hsp⟩ := hT_prop t ht
      simpa only [mul_zero] using
        (tendsto_sub_prod_bulkLinearStat hH hH_meas hH' hH'_meas hE hGreen hMoment
          hm_ge hc hsp).const_mul (t.1 : ℝ)
    have hadd := hdiff_tendsto.add (hUniv k hk φ hφ_cont hφ_supp)
    simpa only [sub_add_cancel, zero_add] using hadd
  -- Step 2: Upgrade from tensor products to arbitrary `O ∈ C_c(ℝ^k)` via Stone--Weierstrass bump.
  obtain ⟨χ, hχ_cont, hχ_supp, hχ_nonneg, hSW⟩ := exists_bump_and_tensorSum_approx hO_cont hO_supp
  let χProd : (Fin k → ℝ) → ℝ := fun x ↦ ∏ r : Fin k, χ (x r)
  have hχProd_cont : Continuous χProd :=
    continuous_finsetProd Finset.univ fun r _ ↦ hχ_cont.comp (continuous_apply r)
  have hχProd_supp : HasCompactSupport χProd := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_univ_pi fun _ : Fin k ↦ hχ_supp.isCompact) fun x hx r _ ↦ ?_
    exact subset_tsupport χ fun h0 ↦ hx (Finset.prod_eq_zero (Finset.mem_univ r) h0)
  let Iχ : ℝ := ∫ x : Fin k → ℝ, χProd x * sineKernelCorrelation k x
  have hIχ_nonneg : 0 ≤ Iχ := integral_nonneg fun x ↦
    mul_nonneg (Finset.prod_nonneg fun r _ ↦ hχ_nonneg (x r)) (sineKernelCorrelation_nonneg k x)
  have hχ_tendsto : Tendsto
      (fun n : ℕ ↦ ∫ ω, empiricalCorrelationSum (H (n + 1) ω)
        (hH (n + 1) (Nat.succ_pos n) ω) k E (stdSemicircleDensity E) χProd ∂(P (n + 1)))
      atTop (nhds Iχ) :=
    hH_tensor (fun _ ↦ χ) (fun _ ↦ hχ_cont) (fun _ ↦ hχ_supp)
  obtain ⟨Nχ, hNχ⟩ := (Metric.tendsto_atTop.mp hχ_tendsto) 1 zero_lt_one
  rw [Metric.tendsto_atTop]
  intro ε hε
  set δ : ℝ := ε / (3 * (Iχ + 1))
  have hδ : 0 < δ := by positivity
  obtain ⟨L, hL_prop, hL_bound⟩ := hSW hδ
  let PL : (Fin k → ℝ) → ℝ := fun x ↦ (L.map fun t ↦ t.1 * ∏ r : Fin k, t.2 r (x r)).sum
  have hPL_cont : Continuous PL := by
    clear hL_bound hSW
    induction L with
    | nil => exact continuous_const
    | cons t L' ih =>
      simp only [PL, List.map_cons, List.sum_cons]
      have ht := hL_prop t List.mem_cons_self
      exact (continuous_const.mul
        (continuous_finsetProd Finset.univ fun r _ ↦ (ht r).1.comp (continuous_apply r))).add
        (ih fun s hs ↦ hL_prop s (List.mem_cons_of_mem t hs))
  have hPL_supp : HasCompactSupport PL := by
    clear hL_bound hSW hPL_cont
    induction L with
    | nil =>
      exact HasCompactSupport.of_support_subset_isCompact isCompact_empty (by simp [PL])
    | cons t L' ih =>
      simp only [PL, List.map_cons, List.sum_cons]
      have ht := hL_prop t List.mem_cons_self
      have hterm : HasCompactSupport (fun x : Fin k → ℝ ↦ t.1 * ∏ r : Fin k, t.2 r (x r)) := by
        refine (HasCompactSupport.of_support_subset_isCompact
          (isCompact_univ_pi fun r ↦ (ht r).2.isCompact) fun x hx r _ ↦ ?_).mul_left
        exact subset_tsupport (t.2 r) fun h0 ↦ hx (Finset.prod_eq_zero (Finset.mem_univ r) h0)
      exact hterm.add (ih fun s hs ↦ hL_prop s (List.mem_cons_of_mem t hs))
  have hPL_tendsto : Tendsto
      (fun n : ℕ ↦ ∫ ω, empiricalCorrelationSum (H (n + 1) ω)
        (hH (n + 1) (Nat.succ_pos n) ω) k E (stdSemicircleDensity E) PL ∂(P (n + 1)))
      atTop (nhds (∫ x : Fin k → ℝ, PL x * sineKernelCorrelation k x)) := by
    have hterm_supp : ∀ t ∈ L,
        HasCompactSupport (fun x : Fin k → ℝ ↦ ∏ r : Fin k, t.2 r (x r)) := by
      intro t ht
      refine HasCompactSupport.of_support_subset_isCompact
        (isCompact_univ_pi fun r ↦ (hL_prop t ht r).2.isCompact) fun x hx r _ ↦ ?_
      exact subset_tsupport (t.2 r) fun h0 ↦ hx (Finset.prod_eq_zero (Finset.mem_univ r) h0)
    have hterm_cont : ∀ t ∈ L,
        Continuous (fun x : Fin k → ℝ ↦ ∏ r : Fin k, t.2 r (x r)) :=
      fun t ht ↦ continuous_finsetProd Finset.univ fun r _ ↦
        (hL_prop t ht r).1.comp (continuous_apply r)
    have hS_lin : ∀ n : ℕ,
        ∫ ω, empiricalCorrelationSum (H (n + 1) ω)
            (hH (n + 1) (Nat.succ_pos n) ω) k E (stdSemicircleDensity E) PL ∂(P (n + 1)) =
          (L.map fun t ↦ t.1 * ∫ ω, empiricalCorrelationSum (H (n + 1) ω)
            (hH (n + 1) (Nat.succ_pos n) ω) k E (stdSemicircleDensity E)
            (fun x ↦ ∏ r, t.2 r (x r)) ∂(P (n + 1))).sum := by
      intro n
      have hdet : ∀ ω, empiricalCorrelationSum (H (n + 1) ω)
          (hH (n + 1) (Nat.succ_pos n) ω) k E (stdSemicircleDensity E) PL =
          (L.map fun t ↦ t.1 * empiricalCorrelationSum (H (n + 1) ω)
            (hH (n + 1) (Nat.succ_pos n) ω) k E (stdSemicircleDensity E)
            (fun x ↦ ∏ r, t.2 r (x r))).sum := by
        intro ω
        simp_rw [empiricalCorrelationSum_def, PL]
        clear hL_prop hL_bound hPL_cont hPL_supp hterm_supp hterm_cont
        induction L with
        | nil => simp
        | cons t L' ih =>
          simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ← Finset.mul_sum, ih]
      simp_rw [hdet]
      rw [integral_list_sum L _ fun t ht ↦
        (integrable_empiricalCorrelationSum (P := P (n + 1)) (hH (n + 1) (Nat.succ_pos n))
          (hH_meas (n + 1) (Nat.succ_pos n)) k E (stdSemicircleDensity E)
          (hterm_cont t ht) (hterm_supp t ht)).const_mul t.1]
      congr 1
      exact List.map_congr_left fun t _ ↦ integral_const_mul _ _
    have hI_lin :
        ∫ x : Fin k → ℝ, PL x * sineKernelCorrelation k x =
          (L.map fun t ↦ t.1 *
            ∫ x : Fin k → ℝ, (∏ r : Fin k, t.2 r (x r)) * sineKernelCorrelation k x).sum := by
      have hpt : ∀ x : Fin k → ℝ,
          PL x * sineKernelCorrelation k x =
            (L.map fun t ↦ t.1 * ((∏ r : Fin k, t.2 r (x r)) * sineKernelCorrelation k x)).sum := by
        intro x
        dsimp only [PL]
        clear hL_prop hL_bound hPL_cont hPL_supp hterm_supp hterm_cont hS_lin
        induction L with
        | nil => simp
        | cons t L' ih =>
          simp only [List.map_cons, List.sum_cons, add_mul, mul_assoc, ih]
      simp_rw [hpt]
      rw [integral_list_sum L _ fun t ht ↦
        (integrable_mul_sineKernelCorrelation (hterm_cont t ht) (hterm_supp t ht)).const_mul t.1]
      congr 1
      exact List.map_congr_left fun t _ ↦ integral_const_mul _ _
    simp_rw [hS_lin, hI_lin]
    refine tendsto_list_sum L _ _ fun t ht ↦ ?_
    exact (hH_tensor t.2 (fun r ↦ (hL_prop t ht r).1) (fun r ↦ (hL_prop t ht r).2)).const_mul t.1
  have hlim_err :
      |(∫ x : Fin k → ℝ, O x * sineKernelCorrelation k x) -
       (∫ x : Fin k → ℝ, PL x * sineKernelCorrelation k x)| ≤ ε / 3 := by
    have h1 := integrable_mul_sineKernelCorrelation hO_cont hO_supp
    have h2 := integrable_mul_sineKernelCorrelation hPL_cont hPL_supp
    have h3 := integrable_mul_sineKernelCorrelation hχProd_cont hχProd_supp
    rw [← integral_sub h1 h2]
    have hsub_eq : (fun x : Fin k → ℝ ↦
        O x * sineKernelCorrelation k x - PL x * sineKernelCorrelation k x) =
        fun x ↦ (O x - PL x) * sineKernelCorrelation k x := funext fun _ ↦ by ring
    rw [hsub_eq]
    calc |∫ x : Fin k → ℝ, (O x - PL x) * sineKernelCorrelation k x|
        ≤ ∫ x : Fin k → ℝ, |(O x - PL x) * sineKernelCorrelation k x| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ x : Fin k → ℝ, δ * (χProd x * sineKernelCorrelation k x) := by
          have hsub_int : Integrable (fun x : Fin k → ℝ ↦
              (O x - PL x) * sineKernelCorrelation k x) volume :=
            (h1.sub h2).congr (.of_forall fun x ↦ by dsimp only [Pi.sub_apply]; ring)
          refine integral_mono hsub_int.abs (h3.const_mul δ) fun x ↦ ?_
          rw [abs_mul, abs_of_nonneg (sineKernelCorrelation_nonneg k x), ← mul_assoc]
          exact mul_le_mul_of_nonneg_right (hL_bound x) (sineKernelCorrelation_nonneg k x)
      _ = δ * Iχ := integral_const_mul _ _
      _ ≤ δ * (Iχ + 1) := by gcongr; linarith
      _ = ε / 3 := by
          dsimp only [δ]
          have hden : Iχ + 1 ≠ 0 := by positivity
          field_simp [hden]
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hPL_tendsto) (ε / 3) (by positivity)
  refine ⟨max N₁ Nχ, fun n hn ↦ ?_⟩
  have hPL_close :
      |(∫ ω, empiricalCorrelationSum (H (n + 1) ω)
          (hH (n + 1) (Nat.succ_pos n) ω) k E (stdSemicircleDensity E) PL ∂(P (n + 1))) -
       (∫ x : Fin k → ℝ, PL x * sineKernelCorrelation k x)| < ε / 3 := by
    simpa [Real.dist_eq] using hN₁ n ((le_max_left N₁ Nχ).trans hn)
  have hχ_le : ∫ ω, empiricalCorrelationSum (H (n + 1) ω)
      (hH (n + 1) (Nat.succ_pos n) ω) k E (stdSemicircleDensity E) χProd ∂(P (n + 1)) ≤ Iχ + 1 := by
    have hdist := hNχ n ((le_max_right N₁ Nχ).trans hn)
    rw [Real.dist_eq] at hdist
    linarith [(abs_lt.mp hdist).2]
  have hemp_err :
      |(∫ ω, empiricalCorrelationSum (H (n + 1) ω)
          (hH (n + 1) (Nat.succ_pos n) ω) k E (stdSemicircleDensity E) O ∂(P (n + 1))) -
       (∫ ω, empiricalCorrelationSum (H (n + 1) ω)
          (hH (n + 1) (Nat.succ_pos n) ω) k E (stdSemicircleDensity E) PL ∂(P (n + 1)))| ≤
        ε / 3 := by
    have hO_int := integrable_empiricalCorrelationSum (P := P (n + 1))
      (hH (n + 1) (Nat.succ_pos n)) (hH_meas (n + 1) (Nat.succ_pos n))
      k E (stdSemicircleDensity E) hO_cont hO_supp
    have hPL_int := integrable_empiricalCorrelationSum (P := P (n + 1))
      (hH (n + 1) (Nat.succ_pos n)) (hH_meas (n + 1) (Nat.succ_pos n))
      k E (stdSemicircleDensity E) hPL_cont hPL_supp
    have hχ_int := integrable_empiricalCorrelationSum (P := P (n + 1))
      (hH (n + 1) (Nat.succ_pos n)) (hH_meas (n + 1) (Nat.succ_pos n))
      k E (stdSemicircleDensity E) hχProd_cont hχProd_supp
    rw [← integral_sub hO_int hPL_int]
    calc |∫ ω, (empiricalCorrelationSum (H (n + 1) ω) (hH (n + 1) (Nat.succ_pos n) ω)
            k E (stdSemicircleDensity E) O -
            empiricalCorrelationSum (H (n + 1) ω) (hH (n + 1) (Nat.succ_pos n) ω)
            k E (stdSemicircleDensity E) PL) ∂(P (n + 1))|
        ≤ ∫ ω, |empiricalCorrelationSum (H (n + 1) ω) (hH (n + 1) (Nat.succ_pos n) ω)
            k E (stdSemicircleDensity E) O -
            empiricalCorrelationSum (H (n + 1) ω) (hH (n + 1) (Nat.succ_pos n) ω)
            k E (stdSemicircleDensity E) PL| ∂(P (n + 1)) := abs_integral_le_integral_abs
      _ ≤ ∫ ω, δ * empiricalCorrelationSum (H (n + 1) ω)
            (hH (n + 1) (Nat.succ_pos n) ω) k E (stdSemicircleDensity E) χProd ∂(P (n + 1)) := by
          refine integral_mono (hO_int.sub hPL_int).abs (hχ_int.const_mul δ) fun ω ↦ ?_
          simp_rw [empiricalCorrelationSum_def, ← Finset.sum_sub_distrib, Finset.mul_sum]
          exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun f _ ↦ hL_bound _)
      _ = δ * ∫ ω, empiricalCorrelationSum (H (n + 1) ω)
            (hH (n + 1) (Nat.succ_pos n) ω) k E (stdSemicircleDensity E) χProd ∂(P (n + 1)) :=
          integral_const_mul _ _
      _ ≤ δ * (Iχ + 1) := mul_le_mul_of_nonneg_left hχ_le hδ.le
      _ = ε / 3 := by
          dsimp only [δ]
          have hden : Iχ + 1 ≠ 0 := by positivity
          field_simp [hden]
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [abs_le.mp hemp_err, abs_lt.mp hPL_close, abs_le.mp hlim_err]

/-- Tensor-product empirical-correlation difference tends to `0` under resolvent comparison
`hGreen` and reference `η = 1` moment bounds `hMoment`. -/
theorem tendsto_sub_empiricalCorrelationSum_tensor_of_comparison
    {Ω Ω' : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] [∀ N, MeasurableSpace (Ω' N)]
    {P : ∀ N, Measure (Ω N)} {P' : ∀ N, Measure (Ω' N)}
    [∀ N, IsProbabilityMeasure (P N)] [∀ N, IsProbabilityMeasure (P' N)]
    {H : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℂ}
    {H' : ∀ N, Ω' N → Matrix (Fin N) (Fin N) ℂ}
    (hH : ∀ N, 0 < N → ∀ ω, (H N ω).IsHermitian)
    (hH_meas : ∀ N, 0 < N → ∀ i j : Fin N, Measurable fun ω ↦ H N ω i j)
    (hH' : ∀ N, 0 < N → ∀ ω', (H' N ω').IsHermitian)
    (hH'_meas : ∀ N, 0 < N → ∀ i j : Fin N, Measurable fun ω' ↦ H' N ω' i j)
    {E : ℝ} (hE : E ∈ Set.Ioo (-2 : ℝ) 2)
    (hGreen : ∀ (k : ℕ), 1 ≤ k → ∀ {R η : ℝ}, 0 < R → 0 < η → ∀ ε > 0,
      ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ x : Fin k → ℝ, (∀ r, |x r| ≤ R) →
        |(∫ ω, ∏ r : Fin k, (resolventTransform ((H (n + 1) ω).spectralMeasure
            (hH (n + 1) (Nat.succ_pos n) ω) : Measure ℝ)
            (bulkScaledZ E (n + 1) (x r) η)).im ∂(P (n + 1))) -
         (∫ ω', ∏ r : Fin k, (resolventTransform ((H' (n + 1) ω').spectralMeasure
            (hH' (n + 1) (Nat.succ_pos n) ω') : Measure ℝ)
            (bulkScaledZ E (n + 1) (x r) η)).im ∂(P' (n + 1)))| ≤ ε)
    (hMoment : ∀ (k : ℕ), 1 ≤ k → ∃ C > (0 : ℝ), ∀ᶠ n in Filter.atTop,
      ∫ ω', ((resolventTransform ((H' (n + 1) ω').spectralMeasure
          (hH' (n + 1) (Nat.succ_pos n) ω') : Measure ℝ)
          (bulkScaledZ E (n + 1) 0 1)).im) ^ k ∂(P' (n + 1)) ≤ C)
    {k : ℕ} (hk : 1 ≤ k) (φ : Fin k → ℝ → ℝ)
    (hφ_cont : ∀ r, Continuous (φ r)) (hφ_supp : ∀ r, HasCompactSupport (φ r)) :
    Filter.Tendsto
      (fun n : ℕ ↦
        (∫ ω, empiricalCorrelationSum (H (n + 1) ω) (hH (n + 1) (Nat.succ_pos n) ω)
          k E (stdSemicircleDensity E) (fun x ↦ ∏ r, φ r (x r)) ∂(P (n + 1))) -
        (∫ ω', empiricalCorrelationSum (H' (n + 1) ω') (hH' (n + 1) (Nat.succ_pos n) ω')
          k E (stdSemicircleDensity E) (fun x ↦ ∏ r, φ r (x r)) ∂(P' (n + 1))))
      Filter.atTop (nhds 0) := by
  obtain ⟨T, hT_prop, hT_eq⟩ :=
    exists_linearComb_bulkLinearStat_eq_empiricalCorrelationSum k hk φ hφ_cont hφ_supp
  have hrewrite : ∀ n : ℕ,
      (∫ ω, empiricalCorrelationSum (H (n + 1) ω) (hH (n + 1) (Nat.succ_pos n) ω)
        k E (stdSemicircleDensity E) (fun x ↦ ∏ r, φ r (x r)) ∂(P (n + 1))) -
      (∫ ω', empiricalCorrelationSum (H' (n + 1) ω') (hH' (n + 1) (Nat.succ_pos n) ω')
        k E (stdSemicircleDensity E) (fun x ↦ ∏ r, φ r (x r)) ∂(P' (n + 1))) =
      (T.map fun t ↦ (t.1 : ℝ) *
        ((∫ ω, ∏ a : Fin t.2.1, bulkLinearStat (H (n + 1) ω)
            (hH (n + 1) (Nat.succ_pos n) ω) E (stdSemicircleDensity E) (t.2.2 a)
            ∂(P (n + 1))) -
         (∫ ω', ∏ a : Fin t.2.1, bulkLinearStat (H' (n + 1) ω')
            (hH' (n + 1) (Nat.succ_pos n) ω') E (stdSemicircleDensity E) (t.2.2 a)
            ∂(P' (n + 1))))).sum := by
    intro n
    simp_rw [hT_eq]
    rw [integral_list_sum T _ fun t ht ↦
          (integrable_prod_bulkLinearStat (P := P (n + 1))
            (hH (n + 1) (Nat.succ_pos n)) (hH_meas (n + 1) (Nat.succ_pos n))
            E (stdSemicircleDensity E) (hT_prop t ht).2.1 (hT_prop t ht).2.2).const_mul _,
        integral_list_sum T _ fun t ht ↦
          (integrable_prod_bulkLinearStat (P := P' (n + 1))
            (hH' (n + 1) (Nat.succ_pos n)) (hH'_meas (n + 1) (Nat.succ_pos n))
            E (stdSemicircleDensity E) (hT_prop t ht).2.1 (hT_prop t ht).2.2).const_mul _]
    simp_rw [integral_const_mul]
    clear hT_prop hT_eq
    induction T with
    | nil => simp
    | cons t T' ih =>
      simp only [List.map_cons, List.sum_cons]
      linarith [ih]
  simp_rw [hrewrite]
  have h0 : (T.map fun _ ↦ (0 : ℝ)).sum = 0 := by
    clear hT_prop hT_eq
    induction T with
    | nil => simp
    | cons _ _ ih => simp
  rw [← h0]
  refine tendsto_list_sum T _ _ fun t ht ↦ ?_
  obtain ⟨hm_ge, hc, hsp⟩ := hT_prop t ht
  simpa only [mul_zero] using
    (tendsto_sub_prod_bulkLinearStat hH hH_meas hH' hH'_meas hE hGreen hMoment
      hm_ge hc hsp).const_mul (t.1 : ℝ)

/-- Difference of `k`-point empirical correlations for any `O ∈ C_c(ℝ^k)` tends to `0` under
resolvent comparison `hGreen`, `η = 1` reference moments `hMoment`, and existence of limits on
compactly supported tensor products for the reference ensemble `H'`. -/
theorem tendsto_sub_empiricalCorrelationSum_of_comparison
    {Ω Ω' : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] [∀ N, MeasurableSpace (Ω' N)]
    {P : ∀ N, Measure (Ω N)} {P' : ∀ N, Measure (Ω' N)}
    [∀ N, IsProbabilityMeasure (P N)] [∀ N, IsProbabilityMeasure (P' N)]
    {H : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℂ}
    {H' : ∀ N, Ω' N → Matrix (Fin N) (Fin N) ℂ}
    (hH : ∀ N, 0 < N → ∀ ω, (H N ω).IsHermitian)
    (hH_meas : ∀ N, 0 < N → ∀ i j : Fin N, Measurable fun ω ↦ H N ω i j)
    (hH' : ∀ N, 0 < N → ∀ ω', (H' N ω').IsHermitian)
    (hH'_meas : ∀ N, 0 < N → ∀ i j : Fin N, Measurable fun ω' ↦ H' N ω' i j)
    {E : ℝ} (hE : E ∈ Set.Ioo (-2 : ℝ) 2)
    (hGreen : ∀ (k : ℕ), 1 ≤ k → ∀ {R η : ℝ}, 0 < R → 0 < η → ∀ ε > 0,
      ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ x : Fin k → ℝ, (∀ r, |x r| ≤ R) →
        |(∫ ω, ∏ r : Fin k, (resolventTransform ((H (n + 1) ω).spectralMeasure
            (hH (n + 1) (Nat.succ_pos n) ω) : Measure ℝ)
            (bulkScaledZ E (n + 1) (x r) η)).im ∂(P (n + 1))) -
         (∫ ω', ∏ r : Fin k, (resolventTransform ((H' (n + 1) ω').spectralMeasure
            (hH' (n + 1) (Nat.succ_pos n) ω') : Measure ℝ)
            (bulkScaledZ E (n + 1) (x r) η)).im ∂(P' (n + 1)))| ≤ ε)
    (hMoment : ∀ (k : ℕ), 1 ≤ k → ∃ C > (0 : ℝ), ∀ᶠ n in Filter.atTop,
      ∫ ω', ((resolventTransform ((H' (n + 1) ω').spectralMeasure
          (hH' (n + 1) (Nat.succ_pos n) ω') : Measure ℝ)
          (bulkScaledZ E (n + 1) 0 1)).im) ^ k ∂(P' (n + 1)) ≤ C)
    {k : ℕ} (hk : 1 ≤ k)
    (hUniv' : ∀ (φ : Fin k → ℝ → ℝ),
      (∀ r, Continuous (φ r)) → (∀ r, HasCompactSupport (φ r)) →
      ∃ I : ℝ, Filter.Tendsto
        (fun n : ℕ ↦ ∫ ω', empiricalCorrelationSum (H' (n + 1) ω')
          (hH' (n + 1) (Nat.succ_pos n) ω')
          k E (stdSemicircleDensity E) (fun x ↦ ∏ r, φ r (x r)) ∂(P' (n + 1)))
        Filter.atTop (nhds I))
    {O : (Fin k → ℝ) → ℝ} (hO_cont : Continuous O) (hO_supp : HasCompactSupport O) :
    Filter.Tendsto
      (fun n : ℕ ↦
        (∫ ω, empiricalCorrelationSum (H (n + 1) ω)
          (hH (n + 1) (Nat.succ_pos n) ω)
          k E (stdSemicircleDensity E) O ∂(P (n + 1))) -
        (∫ ω', empiricalCorrelationSum (H' (n + 1) ω')
          (hH' (n + 1) (Nat.succ_pos n) ω')
          k E (stdSemicircleDensity E) O ∂(P' (n + 1))))
      Filter.atTop (nhds 0) := by
  obtain ⟨χ, hχ_cont, hχ_supp, _, hSW⟩ := exists_bump_and_tensorSum_approx hO_cont hO_supp
  let χProd : (Fin k → ℝ) → ℝ := fun x ↦ ∏ r : Fin k, χ (x r)
  have hχProd_cont : Continuous χProd :=
    continuous_finsetProd Finset.univ fun r _ ↦ hχ_cont.comp (continuous_apply r)
  have hχProd_supp : HasCompactSupport χProd := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_univ_pi fun _ : Fin k ↦ hχ_supp.isCompact) fun x hx r _ ↦ ?_
    exact subset_tsupport χ fun h0 ↦ hx (Finset.prod_eq_zero (Finset.mem_univ r) h0)
  obtain ⟨Iχ, hχ_tendsto'⟩ := hUniv' (fun _ ↦ χ) (fun _ ↦ hχ_cont) (fun _ ↦ hχ_supp)
  have hχ_diff : Tendsto (fun n : ℕ ↦
      (∫ ω, empiricalCorrelationSum (H (n + 1) ω)
        (hH (n + 1) (Nat.succ_pos n) ω) k E (stdSemicircleDensity E) χProd ∂(P (n + 1))) -
      (∫ ω', empiricalCorrelationSum (H' (n + 1) ω')
        (hH' (n + 1) (Nat.succ_pos n) ω') k E (stdSemicircleDensity E) χProd ∂(P' (n + 1))))
      atTop (nhds 0) :=
    tendsto_sub_empiricalCorrelationSum_tensor_of_comparison
      hH hH_meas hH' hH'_meas hE hGreen hMoment hk (fun _ ↦ χ) (fun _ ↦ hχ_cont) (fun _ ↦ hχ_supp)
  have hχ_tendsto : Tendsto (fun n : ℕ ↦
      ∫ ω, empiricalCorrelationSum (H (n + 1) ω)
        (hH (n + 1) (Nat.succ_pos n) ω) k E (stdSemicircleDensity E) χProd ∂(P (n + 1)))
      atTop (nhds Iχ) := by
    simpa only [χProd, sub_add_cancel, zero_add] using hχ_diff.add hχ_tendsto'
  obtain ⟨Nχ, hNχ⟩ := (Metric.tendsto_atTop.mp hχ_tendsto) 1 zero_lt_one
  obtain ⟨Nχ', hNχ'⟩ := (Metric.tendsto_atTop.mp hχ_tendsto') 1 zero_lt_one
  rw [Metric.tendsto_atTop]
  intro ε hε
  set δ : ℝ := ε / (3 * (|Iχ| + 1))
  have hδ : 0 < δ := by positivity
  obtain ⟨L, hL_prop, hL_bound⟩ := hSW hδ
  let PL : (Fin k → ℝ) → ℝ := fun x ↦ (L.map fun t ↦ t.1 * ∏ r : Fin k, t.2 r (x r)).sum
  have hPL_cont : Continuous PL := by
    clear hL_bound hSW
    induction L with
    | nil => exact continuous_const
    | cons t L' ih =>
      simp only [PL, List.map_cons, List.sum_cons]
      have ht := hL_prop t List.mem_cons_self
      exact (continuous_const.mul
        (continuous_finsetProd Finset.univ fun r _ ↦ (ht r).1.comp (continuous_apply r))).add
        (ih fun s hs ↦ hL_prop s (List.mem_cons_of_mem t hs))
  have hPL_supp : HasCompactSupport PL := by
    clear hL_bound hSW hPL_cont
    induction L with
    | nil =>
      exact HasCompactSupport.of_support_subset_isCompact isCompact_empty (by simp [PL])
    | cons t L' ih =>
      simp only [PL, List.map_cons, List.sum_cons]
      have ht := hL_prop t List.mem_cons_self
      have hterm : HasCompactSupport (fun x : Fin k → ℝ ↦ t.1 * ∏ r : Fin k, t.2 r (x r)) := by
        refine (HasCompactSupport.of_support_subset_isCompact
          (isCompact_univ_pi fun r ↦ (ht r).2.isCompact) fun x hx r _ ↦ ?_).mul_left
        exact subset_tsupport (t.2 r) fun h0 ↦ hx (Finset.prod_eq_zero (Finset.mem_univ r) h0)
      exact hterm.add (ih fun s hs ↦ hL_prop s (List.mem_cons_of_mem t hs))
  have hPL_sub_tendsto : Tendsto (fun n : ℕ ↦
      (∫ ω, empiricalCorrelationSum (H (n + 1) ω)
        (hH (n + 1) (Nat.succ_pos n) ω) k E (stdSemicircleDensity E) PL ∂(P (n + 1))) -
      (∫ ω', empiricalCorrelationSum (H' (n + 1) ω')
        (hH' (n + 1) (Nat.succ_pos n) ω') k E (stdSemicircleDensity E) PL ∂(P' (n + 1))))
      atTop (nhds 0) := by
    have hterm_supp : ∀ t ∈ L,
        HasCompactSupport (fun x : Fin k → ℝ ↦ ∏ r : Fin k, t.2 r (x r)) := by
      intro t ht
      refine HasCompactSupport.of_support_subset_isCompact
        (isCompact_univ_pi fun r ↦ (hL_prop t ht r).2.isCompact) fun x hx r _ ↦ ?_
      exact subset_tsupport (t.2 r) fun h0 ↦ hx (Finset.prod_eq_zero (Finset.mem_univ r) h0)
    have hterm_cont : ∀ t ∈ L,
        Continuous (fun x : Fin k → ℝ ↦ ∏ r : Fin k, t.2 r (x r)) :=
      fun t ht ↦ continuous_finsetProd Finset.univ fun r _ ↦
        (hL_prop t ht r).1.comp (continuous_apply r)
    have hlin : ∀ n : ℕ,
        (∫ ω, empiricalCorrelationSum (H (n + 1) ω)
            (hH (n + 1) (Nat.succ_pos n) ω) k E (stdSemicircleDensity E) PL ∂(P (n + 1))) -
        (∫ ω', empiricalCorrelationSum (H' (n + 1) ω')
            (hH' (n + 1) (Nat.succ_pos n) ω') k E (stdSemicircleDensity E) PL ∂(P' (n + 1))) =
          (L.map fun t ↦ t.1 *
            ((∫ ω, empiricalCorrelationSum (H (n + 1) ω)
                (hH (n + 1) (Nat.succ_pos n) ω) k E (stdSemicircleDensity E)
                (fun x ↦ ∏ r, t.2 r (x r)) ∂(P (n + 1))) -
             (∫ ω', empiricalCorrelationSum (H' (n + 1) ω')
                (hH' (n + 1) (Nat.succ_pos n) ω') k E (stdSemicircleDensity E)
                (fun x ↦ ∏ r, t.2 r (x r)) ∂(P' (n + 1))))).sum := by
      intro n
      have hdet : ∀ {m₀ : ℕ} [NeZero m₀] (A : Matrix (Fin m₀) (Fin m₀) ℂ) (hA : A.IsHermitian),
          empiricalCorrelationSum A hA k E (stdSemicircleDensity E) PL =
            (L.map fun t ↦ t.1 * empiricalCorrelationSum A hA k E (stdSemicircleDensity E)
              (fun x ↦ ∏ r, t.2 r (x r))).sum := by
        intro m₀ _ A hA
        simp_rw [empiricalCorrelationSum_def, PL]
        clear hL_prop hL_bound hPL_cont hPL_supp hterm_supp hterm_cont
        induction L with
        | nil => simp
        | cons t L' ih =>
          simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ← Finset.mul_sum, ih]
      simp_rw [hdet]
      rw [integral_list_sum L _ fun t ht ↦
            (integrable_empiricalCorrelationSum (P := P (n + 1)) (hH (n + 1) (Nat.succ_pos n))
              (hH_meas (n + 1) (Nat.succ_pos n)) k E (stdSemicircleDensity E)
              (hterm_cont t ht) (hterm_supp t ht)).const_mul t.1,
          integral_list_sum L _ fun t ht ↦
            (integrable_empiricalCorrelationSum (P := P' (n + 1)) (hH' (n + 1) (Nat.succ_pos n))
              (hH'_meas (n + 1) (Nat.succ_pos n)) k E (stdSemicircleDensity E)
              (hterm_cont t ht) (hterm_supp t ht)).const_mul t.1]
      simp_rw [integral_const_mul]
      clear hL_prop hL_bound hPL_cont hPL_supp hterm_supp hterm_cont hdet
      induction L with
      | nil => simp
      | cons t L' ih =>
        simp only [List.map_cons, List.sum_cons]
        linarith [ih]
    simp_rw [hlin]
    have h0 : (L.map fun _ ↦ (0 : ℝ)).sum = 0 := by
      clear hL_prop hL_bound hPL_cont hPL_supp hterm_supp hterm_cont
      induction L with
      | nil => simp
      | cons _ _ ih => simp
    rw [← h0]
    refine tendsto_list_sum L _ _ fun t ht ↦ ?_
    simpa only [mul_zero] using
      (tendsto_sub_empiricalCorrelationSum_tensor_of_comparison hH hH_meas hH' hH'_meas
        hE hGreen hMoment hk t.2 (fun r ↦ (hL_prop t ht r).1)
        (fun r ↦ (hL_prop t ht r).2)).const_mul t.1
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hPL_sub_tendsto) (ε / 3) (by positivity)
  refine ⟨max N₁ (max Nχ Nχ'), fun n hn ↦ ?_⟩
  have hPL_close :
      |(∫ ω, empiricalCorrelationSum (H (n + 1) ω)
          (hH (n + 1) (Nat.succ_pos n) ω) k E (stdSemicircleDensity E) PL ∂(P (n + 1))) -
       (∫ ω', empiricalCorrelationSum (H' (n + 1) ω')
          (hH' (n + 1) (Nat.succ_pos n) ω') k E (stdSemicircleDensity E) PL ∂(P' (n + 1)))| <
        ε / 3 := by
    simpa [Real.dist_eq] using hN₁ n ((le_max_left N₁ _).trans hn)
  have hχ_le : ∫ ω, empiricalCorrelationSum (H (n + 1) ω)
      (hH (n + 1) (Nat.succ_pos n) ω) k E (stdSemicircleDensity E) χProd ∂(P (n + 1)) ≤
      |Iχ| + 1 := by
    have hdist := hNχ n ((le_max_left Nχ Nχ').trans ((le_max_right N₁ _).trans hn))
    rw [Real.dist_eq] at hdist
    linarith [(abs_lt.mp hdist).2, le_abs_self Iχ]
  have hχ'_le : ∫ ω', empiricalCorrelationSum (H' (n + 1) ω')
      (hH' (n + 1) (Nat.succ_pos n) ω') k E (stdSemicircleDensity E) χProd ∂(P' (n + 1)) ≤
      |Iχ| + 1 := by
    have hdist := hNχ' n ((le_max_right Nχ Nχ').trans ((le_max_right N₁ _).trans hn))
    rw [Real.dist_eq] at hdist
    linarith [(abs_lt.mp hdist).2, le_abs_self Iχ]
  have hden : |Iχ| + 1 ≠ 0 := by positivity
  have hemp_err :
      |(∫ ω, empiricalCorrelationSum (H (n + 1) ω)
          (hH (n + 1) (Nat.succ_pos n) ω) k E (stdSemicircleDensity E) O ∂(P (n + 1))) -
       (∫ ω, empiricalCorrelationSum (H (n + 1) ω)
          (hH (n + 1) (Nat.succ_pos n) ω) k E (stdSemicircleDensity E) PL ∂(P (n + 1)))| ≤
        ε / 3 := by
    have hO_int := integrable_empiricalCorrelationSum (P := P (n + 1))
      (hH (n + 1) (Nat.succ_pos n)) (hH_meas (n + 1) (Nat.succ_pos n))
      k E (stdSemicircleDensity E) hO_cont hO_supp
    have hPL_int := integrable_empiricalCorrelationSum (P := P (n + 1))
      (hH (n + 1) (Nat.succ_pos n)) (hH_meas (n + 1) (Nat.succ_pos n))
      k E (stdSemicircleDensity E) hPL_cont hPL_supp
    have hχ_int := integrable_empiricalCorrelationSum (P := P (n + 1))
      (hH (n + 1) (Nat.succ_pos n)) (hH_meas (n + 1) (Nat.succ_pos n))
      k E (stdSemicircleDensity E) hχProd_cont hχProd_supp
    rw [← integral_sub hO_int hPL_int]
    calc |∫ ω, (empiricalCorrelationSum (H (n + 1) ω) (hH (n + 1) (Nat.succ_pos n) ω)
            k E (stdSemicircleDensity E) O -
            empiricalCorrelationSum (H (n + 1) ω) (hH (n + 1) (Nat.succ_pos n) ω)
            k E (stdSemicircleDensity E) PL) ∂(P (n + 1))|
        ≤ ∫ ω, |empiricalCorrelationSum (H (n + 1) ω) (hH (n + 1) (Nat.succ_pos n) ω)
            k E (stdSemicircleDensity E) O -
            empiricalCorrelationSum (H (n + 1) ω) (hH (n + 1) (Nat.succ_pos n) ω)
            k E (stdSemicircleDensity E) PL| ∂(P (n + 1)) := abs_integral_le_integral_abs
      _ ≤ ∫ ω, δ * empiricalCorrelationSum (H (n + 1) ω)
            (hH (n + 1) (Nat.succ_pos n) ω) k E (stdSemicircleDensity E) χProd ∂(P (n + 1)) := by
          refine integral_mono (hO_int.sub hPL_int).abs (hχ_int.const_mul δ) fun ω ↦ ?_
          simp_rw [empiricalCorrelationSum_def, ← Finset.sum_sub_distrib, Finset.mul_sum]
          exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun f _ ↦ hL_bound _)
      _ = δ * ∫ ω, empiricalCorrelationSum (H (n + 1) ω)
            (hH (n + 1) (Nat.succ_pos n) ω) k E (stdSemicircleDensity E) χProd ∂(P (n + 1)) :=
          integral_const_mul _ _
      _ ≤ δ * (|Iχ| + 1) := mul_le_mul_of_nonneg_left hχ_le hδ.le
      _ = ε / 3 := by dsimp only [δ]; field_simp [hden]
  have hemp_err' :
      |(∫ ω', empiricalCorrelationSum (H' (n + 1) ω')
          (hH' (n + 1) (Nat.succ_pos n) ω') k E (stdSemicircleDensity E) O ∂(P' (n + 1))) -
       (∫ ω', empiricalCorrelationSum (H' (n + 1) ω')
          (hH' (n + 1) (Nat.succ_pos n) ω') k E (stdSemicircleDensity E) PL ∂(P' (n + 1)))| ≤
        ε / 3 := by
    have hO_int := integrable_empiricalCorrelationSum (P := P' (n + 1))
      (hH' (n + 1) (Nat.succ_pos n)) (hH'_meas (n + 1) (Nat.succ_pos n))
      k E (stdSemicircleDensity E) hO_cont hO_supp
    have hPL_int := integrable_empiricalCorrelationSum (P := P' (n + 1))
      (hH' (n + 1) (Nat.succ_pos n)) (hH'_meas (n + 1) (Nat.succ_pos n))
      k E (stdSemicircleDensity E) hPL_cont hPL_supp
    have hχ_int := integrable_empiricalCorrelationSum (P := P' (n + 1))
      (hH' (n + 1) (Nat.succ_pos n)) (hH'_meas (n + 1) (Nat.succ_pos n))
      k E (stdSemicircleDensity E) hχProd_cont hχProd_supp
    rw [← integral_sub hO_int hPL_int]
    calc |∫ ω', (empiricalCorrelationSum (H' (n + 1) ω') (hH' (n + 1) (Nat.succ_pos n) ω')
            k E (stdSemicircleDensity E) O -
            empiricalCorrelationSum (H' (n + 1) ω') (hH' (n + 1) (Nat.succ_pos n) ω')
            k E (stdSemicircleDensity E) PL) ∂(P' (n + 1))|
        ≤ ∫ ω', |empiricalCorrelationSum (H' (n + 1) ω') (hH' (n + 1) (Nat.succ_pos n) ω')
            k E (stdSemicircleDensity E) O -
            empiricalCorrelationSum (H' (n + 1) ω') (hH' (n + 1) (Nat.succ_pos n) ω')
            k E (stdSemicircleDensity E) PL| ∂(P' (n + 1)) := abs_integral_le_integral_abs
      _ ≤ ∫ ω', δ * empiricalCorrelationSum (H' (n + 1) ω')
            (hH' (n + 1) (Nat.succ_pos n) ω') k E (stdSemicircleDensity E) χProd ∂(P' (n + 1)) := by
          refine integral_mono (hO_int.sub hPL_int).abs (hχ_int.const_mul δ) fun ω' ↦ ?_
          simp_rw [empiricalCorrelationSum_def, ← Finset.sum_sub_distrib, Finset.mul_sum]
          exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun f _ ↦ hL_bound _)
      _ = δ * ∫ ω', empiricalCorrelationSum (H' (n + 1) ω')
            (hH' (n + 1) (Nat.succ_pos n) ω') k E (stdSemicircleDensity E) χProd ∂(P' (n + 1)) :=
          integral_const_mul _ _
      _ ≤ δ * (|Iχ| + 1) := mul_le_mul_of_nonneg_left hχ'_le hδ.le
      _ = ε / 3 := by dsimp only [δ]; field_simp [hden]
  rw [Real.dist_eq, sub_zero, abs_lt]
  constructor <;> linarith [abs_le.mp hemp_err, abs_le.mp hemp_err', abs_lt.mp hPL_close]

end ProbabilityTheory
