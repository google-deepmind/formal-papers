module

public import PaperLib.Probability.RandomMeasure.CompletelyRandom
public import TauCeti.Probability.Distributions.BetaNegativeBinomial.Basic
public import TauCeti.Probability.PointProcess.Poisson.Construction

import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Probability.Distributions.Beta.Reflection
import TauCeti.Probability.PointProcess.Poisson.Laplace
import TauCeti.Probability.PointProcess.Poisson.LaplaceCharacterization
import TauCeti.Probability.RandomMeasure.Determination

/-!
# Hjort's Beta Process and the Negative Binomial Process

Hjort's (1990) **beta process** $\mathrm{BP}(c, B_0)$ and the **negative binomial process**
$\mathrm{NBP}(r, B_0)$ on arbitrary measurable spaces `(X, 𝒜)`: univariate Beta--NB Laplace
transforms and conjugacy, fixed-atom laws, Hjort's beta Lévy intensity, Laplace functionals,
law uniqueness, complete randomness, constructive existence, expected measures, and `[Nontrivial]`
witnesses on `ℝ`.

## Main declarations

- Univariate Beta--NB: `negativeBinomialWeightReal_one_sub_eq_ascPochhammer`,
  `lintegral_expNeg_negativeBinomialMeasure_one_sub`,
  `lintegral_expNeg_betaNegativeBinomialMeasure`,
  `lintegral_mul_prod_negativeBinomialWeight_betaMeasure`,
  `lintegral_prod_negativeBinomialWeight_betaMeasure`.
- Fixed atoms & Lévy intensity: `fixedAtomMeasure`, `fixedAtomLaw`,
  `laplaceFunctional_fixedAtomLaw`, `isCompletelyRandomMeasure_fixedAtomLaw`, `join_fixedAtomLaw`,
  `unitIntervalNNReal`, `betaLevyDensity`, `betaLevyIntensity`, `sigmaFinite_betaLevyIntensity`,
  `lintegral_betaLevyIntensity`.
- Beta & NB processes: `betaProcessLaplace`, `IsBetaProcess`, `betaProcessLaw`,
  `isBetaProcess_betaProcessLaw`, `join_betaProcessLaw`, `negBinProcessLaplace`,
  `IsNegativeBinomialProcess`, `negBinProcessLaw`, `isNegativeBinomialProcess_negBinProcessLaw`,
  and `[Nontrivial]` `ℝ` witnesses `exists_isBetaProcess_real`,
  `exists_isNegativeBinomialProcess_real`, `not_isBetaProcess_const_real`,
  `not_isNegativeBinomialProcess_const_real`.
-/

public section
noncomputable section
open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology
namespace ProbabilityTheory

/-! ### Section 1: Univariate Negative Binomial Laplace Transform and Beta--NB Conjugacy -/
section UnivariateBetaNB

/-- Failure-parameterized negative-binomial weight in Pochhammer form. -/
theorem negativeBinomialWeightReal_one_sub_eq_ascPochhammer {r p : ℝ} (hr : 0 < r) (z : ℕ) :
    TauCeti.Probability.negativeBinomialWeightReal r (1 - p) z =
      (ascPochhammer ℝ z).eval r / (z.factorial : ℝ) * p ^ z * (1 - p) ^ r := by
  rw [TauCeti.Probability.negativeBinomialWeightReal_eq_coeff hr.le z]
  have hpoch : (Ring.multichoose r z : ℝ) = (ascPochhammer ℝ z).eval r / (z.factorial : ℝ) := by
    have h := Ring.factorial_nsmul_multichoose_eq_ascPochhammer r z
    rw [nsmul_eq_mul, Polynomial.ascPochhammer_smeval_eq_eval] at h
    field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero z)]; linarith
  rw [hpoch, sub_sub_cancel]; change _ * (1 - p) ^ r * p ^ z = _; ring

private lemma real_expNeg_le_one (t : ℝ≥0∞) : (ENNReal.expNeg t : ℝ) ≤ 1 := by
  exact_mod_cast ENNReal.expNeg_le_one t

/-- Exact `ℝ≥0∞` Laplace transform of `negativeBinomialMeasure r (1 - p)` at any `t : ℝ≥0∞`. -/
theorem lintegral_expNeg_negativeBinomialMeasure_one_sub
    {r p : ℝ} (hr : 0 < r) (hp0 : 0 ≤ p) (hp1 : p < 1) (t : ℝ≥0∞) :
    ∫⁻ z : ℕ, (ENNReal.expNeg ((z : ℝ≥0∞) * t) : ℝ≥0∞)
        ∂TauCeti.Probability.negativeBinomialMeasure r (1 - p) =
      ENNReal.ofReal (((1 - p) / (1 - p * (ENNReal.expNeg t : ℝ))) ^ r) := by
  have h1p := sub_pos.mpr hp1; have h1p1 := sub_le_self 1 hp0
  let s : ℝ := (ENNReal.expNeg t : ℝ); have hs0 : 0 ≤ s := NNReal.coe_nonneg _
  have hdom : |(1 - (1 - p)) * s| < 1 := by
    rw [sub_sub_cancel, abs_of_nonneg (mul_nonneg hp0 hs0)]
    exact (mul_le_of_le_one_right hp0 (real_expNeg_le_one t)).trans_lt hp1
  let := TauCeti.Probability.isProbabilityMeasure_negativeBinomialMeasure hr.le h1p h1p1
  have hpt (z : ℕ) : (ENNReal.expNeg ((z : ℝ≥0∞) * t) : ℝ≥0∞) = ENNReal.ofReal (s ^ z) := by
    rw [mul_comm, ENNReal.expNeg_mul_natCast, ENNReal.coe_pow, ENNReal.ofReal_pow hs0,
      ENNReal.ofReal_coe_nnreal]
  simp_rw [hpt]
  rw [← ofReal_integral_eq_lintegral_ofReal
    ((TauCeti.Probability.integrable_pow_negativeBinomialMeasure_iff hr h1p h1p1 s).mpr hdom)
    (ae_of_all _ fun z ↦ pow_nonneg hs0 z)]
  have hpgf := TauCeti.Probability.pgf_negativeBinomialMeasure hr h1p h1p1 hdom
  rw [TauCeti.Probability.pgf_def] at hpgf; simp only [id_eq, sub_sub_cancel] at hpgf
  rw [hpgf]; rfl

/-- Exact `ℝ≥0∞` Laplace transform of `betaNegativeBinomialMeasure r β α`. -/
theorem lintegral_expNeg_betaNegativeBinomialMeasure
    {r α β : ℝ} (hr : 0 < r) (hα : 0 < α) (hβ : 0 < β) (t : ℝ≥0∞) :
    ∫⁻ z : ℕ, (ENNReal.expNeg ((z : ℝ≥0∞) * t) : ℝ≥0∞)
        ∂TauCeti.Probability.betaNegativeBinomialMeasure r β α =
      ∫⁻ p, ENNReal.ofReal (((1 - p) / (1 - p * (ENNReal.expNeg t : ℝ))) ^ r)
        ∂betaMeasure α β := by
  have hm_nb : Measurable fun q : ℝ ↦ TauCeti.Probability.negativeBinomialMeasure r q := by fun_prop
  have hm_f : Measurable fun z : ℕ ↦ (ENNReal.expNeg ((z : ℝ≥0∞) * t) : ℝ≥0∞) := .of_discrete
  have hm_int : Measurable fun q : ℝ ↦ ∫⁻ z : ℕ, (ENNReal.expNeg ((z : ℝ≥0∞) * t) : ℝ≥0∞)
      ∂TauCeti.Probability.negativeBinomialMeasure r q :=
    (Measure.measurable_lintegral hm_f).comp hm_nb
  rw [TauCeti.Probability.betaNegativeBinomialMeasure_eq_bind hβ hα,
    Measure.lintegral_bind hm_nb.aemeasurable hm_f.aemeasurable,
    ← TauCeti.Probability.betaMeasure_map_one_sub α β,
    lintegral_map hm_int (g := fun x : ℝ ↦ 1 - x) (measurable_const.sub measurable_id)]
  exact lintegral_congr_ae ((TauCeti.Probability.ae_mem_Ioo_betaMeasure α β).mono fun p hp ↦
    lintegral_expNeg_negativeBinomialMeasure_one_sub hr hp.1.le hp.2 t)

private lemma betaPDF_mul_prod_negBinWeight_eq {r α β : ℝ}
    (hr : 0 < r) (hα : 0 < α) (hβ : 0 < β) {n : ℕ} (z : Fin n → ℕ) (p : ℝ) :
    betaPDF α β p * (∏ j : Fin n, TauCeti.Probability.negativeBinomialWeight r (1 - p) (z j)) =
      ENNReal.ofReal ((∏ j : Fin n, (ascPochhammer ℝ (z j)).eval r / ((z j).factorial : ℝ)) *
          beta (α + ∑ j : Fin n, (z j : ℝ)) (β + (n : ℝ) * r) / beta α β) *
        betaPDF (α + ∑ j : Fin n, (z j : ℝ)) (β + (n : ℝ) * r) p := by
  let α' : ℝ := α + ∑ j : Fin n, (z j : ℝ); let β' : ℝ := β + (n : ℝ) * r
  let C : ℝ := ∏ j : Fin n, (ascPochhammer ℝ (z j)).eval r / ((z j).factorial : ℝ)
  have hα' : 0 < α' := add_pos_of_pos_of_nonneg hα (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
  have hβ' : 0 < β' := add_pos_of_pos_of_nonneg hβ (mul_nonneg (Nat.cast_nonneg _) hr.le)
  have hC : 0 < C := Finset.prod_pos fun j _ ↦
    div_pos (ascPochhammer_pos (z j) r hr) (Nat.cast_pos.mpr (Nat.factorial_pos _))
  by_cases hp : 0 < p ∧ p < 1
  · have h1p := sub_pos.mpr hp.2
    let := TauCeti.Probability.isProbabilityMeasure_negativeBinomialMeasure hr.le h1p
      (sub_le_self 1 hp.1.le)
    have hprod : (∏ j : Fin n, TauCeti.Probability.negativeBinomialWeight r (1 - p) (z j)) =
        ENNReal.ofReal (C * p ^ (∑ j : Fin n, (z j : ℝ)) * (1 - p) ^ ((n : ℝ) * r)) := by
      have hterm (j : Fin n) : TauCeti.Probability.negativeBinomialWeight r (1 - p) (z j) =
          ENNReal.ofReal ((ascPochhammer ℝ (z j)).eval r / ((z j).factorial : ℝ) *
            p ^ (z j) * (1 - p) ^ r) := by
        have hlt : TauCeti.Probability.negativeBinomialWeight r (1 - p) (z j) ≠ ∞ := by
          rw [← TauCeti.Probability.negativeBinomialMeasure_singleton hr.le h1p
            (sub_le_self 1 hp.1.le)]; exact measure_ne_top _ _
        rw [← ENNReal.ofReal_toReal hlt,
          TauCeti.Probability.negativeBinomialWeight_toReal hr.le h1p.le (sub_le_self 1 hp.1.le),
          negativeBinomialWeightReal_one_sub_eq_ascPochhammer hr]
      simp_rw [hterm]
      rw [← ENNReal.ofReal_prod_of_nonneg fun j _ ↦ mul_nonneg (mul_nonneg (div_nonneg
        (ascPochhammer_pos (z j) r hr).le (Nat.cast_nonneg _)) (pow_nonneg hp.1.le _))
        (Real.rpow_nonneg h1p.le _)]
      congr 1; rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin, Finset.prod_pow_eq_pow_sum, ← Real.rpow_natCast,
        Nat.cast_sum, ← Real.rpow_natCast, ← Real.rpow_mul h1p.le, mul_comm r]
    rw [hprod, betaPDF_of_pos_lt_one hp.1 hp.2, betaPDF_of_pos_lt_one hp.1 hp.2,
      ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (one_div_nonneg.mpr (beta_pos hα hβ).le)
        (Real.rpow_nonneg hp.1.le _)) (Real.rpow_nonneg h1p.le _)),
      ← ENNReal.ofReal_mul (div_nonneg (mul_nonneg hC.le (beta_pos hα' hβ').le)
        (beta_pos hα hβ).le)]
    congr 1
    have hp1 : p ^ (α - 1) * p ^ (∑ j : Fin n, (z j : ℝ)) = p ^ (α' - 1) := by
      rw [← Real.rpow_add hp.1]; congr 1; simp only [α']; ring
    have hp2 : (1 - p) ^ (β - 1) * (1 - p) ^ ((n : ℝ) * r) = (1 - p) ^ (β' - 1) := by
      rw [← Real.rpow_add h1p]; congr 1; simp only [β']; ring
    have hb0 := (beta_pos hα hβ).ne'; have hb1 := (beta_pos hα' hβ').ne'
    calc (1 / beta α β) * p ^ (α - 1) * (1 - p) ^ (β - 1) *
            (C * p ^ (∑ j : Fin n, (z j : ℝ)) * (1 - p) ^ ((n : ℝ) * r))
        = (1 / beta α β) * C * (p ^ (α - 1) * p ^ (∑ j : Fin n, (z j : ℝ))) *
            ((1 - p) ^ (β - 1) * (1 - p) ^ ((n : ℝ) * r)) := by ring
      _ = (C * beta α' β' / beta α β) *
            ((1 / beta α' β') * p ^ (α' - 1) * (1 - p) ^ (β' - 1)) := by
          rw [hp1, hp2]; field_simp [hb0, hb1]
  · have hzero (a b : ℝ) : betaPDF a b p = 0 :=
      (le_or_gt p 0).elim betaPDF_eq_zero_of_nonpos fun h0 ↦
        betaPDF_eq_zero_of_one_le (le_of_not_gt fun h1 ↦ hp ⟨h0, h1⟩)
    rw [hzero α β, hzero α' β', zero_mul, mul_zero]

/-- **Exact finite-sample Beta--Negative Binomial conjugacy.** -/
theorem lintegral_mul_prod_negativeBinomialWeight_betaMeasure
    {r α β : ℝ} (hr : 0 < r) (hα : 0 < α) (hβ : 0 < β) {n : ℕ} (z : Fin n → ℕ)
    {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ p, g p * (∏ j : Fin n, TauCeti.Probability.negativeBinomialWeight r (1 - p) (z j))
        ∂betaMeasure α β =
      ENNReal.ofReal ((∏ j : Fin n, (ascPochhammer ℝ (z j)).eval r / ((z j).factorial : ℝ)) *
          beta (α + ∑ j : Fin n, (z j : ℝ)) (β + (n : ℝ) * r) / beta α β) *
        ∫⁻ p, g p ∂betaMeasure (α + ∑ j : Fin n, (z j : ℝ)) (β + (n : ℝ) * r) := by
  have hpdf_m (a b : ℝ) : Measurable (betaPDF a b) := (measurable_betaPDFReal a b).ennreal_ofReal
  have hbm (a b : ℝ) : betaMeasure a b = volume.withDensity (betaPDF a b) := rfl
  rw [hbm α β, hbm _ _, lintegral_withDensity_eq_lintegral_mul_non_measurable volume (hpdf_m α β)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
    lintegral_withDensity_eq_lintegral_mul volume (hpdf_m _ _) hg,
    ← lintegral_const_mul _ ((hpdf_m _ _).mul hg)]
  exact lintegral_congr fun p ↦ by
    simp only [Pi.mul_apply]
    rw [mul_left_comm (betaPDF α β p) (g p), betaPDF_mul_prod_negBinWeight_eq hr hα hβ z p]; ring

/-- Marginal likelihood of a finite sample `z : Fin n → ℕ` under the Beta--NB conjugate model. -/
theorem lintegral_prod_negativeBinomialWeight_betaMeasure
    {r α β : ℝ} (hr : 0 < r) (hα : 0 < α) (hβ : 0 < β) {n : ℕ} (z : Fin n → ℕ) :
    ∫⁻ p, (∏ j : Fin n, TauCeti.Probability.negativeBinomialWeight r (1 - p) (z j))
        ∂betaMeasure α β =
      ENNReal.ofReal ((∏ j : Fin n, (ascPochhammer ℝ (z j)).eval r / ((z j).factorial : ℝ)) *
        beta (α + ∑ j : Fin n, (z j : ℝ)) (β + (n : ℝ) * r) / beta α β) := by
  have h := lintegral_mul_prod_negativeBinomialWeight_betaMeasure hr hα hβ z
    (g := fun _ ↦ 1) measurable_const
  let : IsProbabilityMeasure (betaMeasure (α + ∑ j : Fin n, (z j : ℝ)) (β + (n : ℝ) * r)) :=
    isProbabilityMeasureBeta
      (add_pos_of_pos_of_nonneg hα (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _))
      (add_pos_of_pos_of_nonneg hβ (mul_nonneg (Nat.cast_nonneg _) hr.le))
  simpa using h

end UnivariateBetaNB

/-! ### Section 2: Fixed-Atom Random Measure Laws and Hjort's Beta Lévy Intensity -/
section FixedAtomAndLevyIntensity
variable {X ι : Type*}

/-- Uniform probability measure on `(0, 1) ⊆ ℝ≥0`. -/
def unitIntervalNNReal : Measure ℝ≥0 :=
  ((volume : Measure ℝ).restrict (Ioo (0 : ℝ) 1)).map Real.toNNReal

/-- Defining equation for `ProbabilityTheory.unitIntervalNNReal`. -/
theorem unitIntervalNNReal_def :
    unitIntervalNNReal = ((volume : Measure ℝ).restrict (Ioo (0 : ℝ) 1)).map Real.toNNReal := (rfl)

/-- `unitIntervalNNReal` is a probability measure on `ℝ≥0`. -/
instance isProbabilityMeasure_unitIntervalNNReal : IsProbabilityMeasure unitIntervalNNReal := by
  have : IsProbabilityMeasure ((volume : Measure ℝ).restrict (Ioo (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; norm_num⟩
  exact (Measure.isProbabilityMeasure_map_iff measurable_real_toNNReal.aemeasurable).mpr
    inferInstance

/-- Lebesgue integration against `unitIntervalNNReal` reduces to `(0, 1) ⊆ ℝ`. -/
theorem lintegral_unitIntervalNNReal {g : ℝ≥0 → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ u, g u ∂unitIntervalNNReal = ∫⁻ p in Ioo (0 : ℝ) 1, g p.toNNReal ∂volume :=
  lintegral_map hg measurable_real_toNNReal

/-- Hjort's beta Lévy density `c(s) * u⁻¹ * (1 - u) ^ (c(s) - 1)` on `X × (0, 1)`. -/
def betaLevyDensity (c : X → ℝ) (p : X × ℝ≥0) : ℝ≥0∞ :=
  if 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1 ∧ 0 < c p.1 then
    ENNReal.ofReal (c p.1 * (p.2 : ℝ)⁻¹ * (1 - (p.2 : ℝ)) ^ (c p.1 - 1)) else 0

/-- Defining equation for `ProbabilityTheory.betaLevyDensity`. -/
theorem betaLevyDensity_def (c : X → ℝ) (p : X × ℝ≥0) : betaLevyDensity c p =
    if 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1 ∧ 0 < c p.1 then
      ENNReal.ofReal (c p.1 * (p.2 : ℝ)⁻¹ * (1 - (p.2 : ℝ)) ^ (c p.1 - 1)) else 0 := (rfl)

variable [MeasurableSpace X]

/-- Purely atomic measure placing weights `w : ι → ℝ≥0` at fixed locations `loc : ι → X`. -/
def fixedAtomMeasure (loc : ι → X) (w : ι → ℝ≥0) : Measure X :=
  Measure.sum fun i ↦ (w i : ℝ≥0∞) • Measure.dirac (loc i)

/-- Defining equation for `ProbabilityTheory.fixedAtomMeasure`. -/
theorem fixedAtomMeasure_def (loc : ι → X) (w : ι → ℝ≥0) :
    fixedAtomMeasure loc w = Measure.sum fun i ↦ (w i : ℝ≥0∞) • Measure.dirac (loc i) := (rfl)

/-- Set evaluation formula for `fixedAtomMeasure`. -/
@[simp, grind =]
theorem fixedAtomMeasure_apply (loc : ι → X) (w : ι → ℝ≥0) {A : Set X} (hA : MeasurableSet A) :
    fixedAtomMeasure loc w A = ∑' i, (w i : ℝ≥0∞) * A.indicator 1 (loc i) := by
  rw [fixedAtomMeasure_def, Measure.sum_apply _ hA]
  exact tsum_congr fun i ↦ by rw [smul_apply, smul_eq_mul, Measure.dirac_apply' (loc i) hA]

/-- Lebesgue integration against `fixedAtomMeasure`. -/
theorem lintegral_fixedAtomMeasure (loc : ι → X) (w : ι → ℝ≥0)
    {f : X → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂fixedAtomMeasure loc w = ∑' i, (w i : ℝ≥0∞) * f (loc i) := by
  rw [fixedAtomMeasure_def, lintegral_sum_measure]
  exact tsum_congr fun i ↦ by rw [lintegral_smul_measure, lintegral_dirac' (loc i) hf, smul_eq_mul]

/-- `fixedAtomMeasure loc` is Giry-measurable in `w : ι → ℝ≥0` when `ι` is countable. -/
@[fun_prop]
theorem measurable_fixedAtomMeasure [Countable ι] (loc : ι → X) :
    Measurable (fixedAtomMeasure loc) :=
  TauCeti.MeasureTheory.measurable_sum_smul_dirac fun i ↦
    measurable_coe_nnreal_ennreal.comp (measurable_pi_apply i)

/-- Law on `Measure X` of the fixed-atom random measure with independent weights `ν i`. -/
def fixedAtomLaw (loc : ι → X) (ν : ι → Measure ℝ≥0) : Measure (Measure X) :=
  (Measure.infinitePi ν).map (fixedAtomMeasure loc)

/-- Defining equation for `ProbabilityTheory.fixedAtomLaw`. -/
theorem fixedAtomLaw_def (loc : ι → X) (ν : ι → Measure ℝ≥0) :
    fixedAtomLaw loc ν = (Measure.infinitePi ν).map (fixedAtomMeasure loc) := (rfl)

/-- `fixedAtomLaw loc ν` is a probability measure whenever each `ν i` is. -/
instance isProbabilityMeasure_fixedAtomLaw [Countable ι] (loc : ι → X)
    (ν : ι → Measure ℝ≥0) [∀ i, IsProbabilityMeasure (ν i)] :
    IsProbabilityMeasure (fixedAtomLaw loc ν) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_fixedAtomMeasure loc).aemeasurable).mpr
    inferInstance

private lemma measurable_expNeg_mul_const (t : ℝ≥0∞) :
    Measurable fun x : ℝ≥0 ↦ (ENNReal.expNeg ((x : ℝ≥0∞) * t) : ℝ≥0∞) :=
  measurable_coe_nnreal_ennreal.comp
    (ENNReal.measurable_expNeg.comp (measurable_coe_nnreal_ennreal.mul_const t))

section FixedAtomLawAPI
variable (loc : ι → X) (ν : ι → Measure ℝ≥0) [∀ i, IsProbabilityMeasure (ν i)]

private lemma iIndepFun_fixedAtom_dirac :
    iIndepFun (fun i (w : ι → ℝ≥0) ↦ (w i : ℝ≥0∞) • Measure.dirac (loc i))
      (Measure.infinitePi ν) :=
  iIndepFun_infinitePi (P := ν) (X := fun i (x : ℝ≥0) ↦ (x : ℝ≥0∞) • Measure.dirac (loc i))
    fun i ↦ measurable_coe_nnreal_ennreal.smul_measure (Measure.dirac (loc i))

/-- Laplace functional of a fixed-atom random measure law over a finite index type `ι`. -/
theorem laplaceFunctional_fixedAtomLaw_fintype [Fintype ι] {f : X → ℝ≥0∞} (hf : Measurable f) :
    (fixedAtomLaw loc ν).laplaceFunctional id f =
      ∏ i, ∫⁻ x, (ENNReal.expNeg ((x : ℝ≥0∞) * f (loc i)) : ℝ≥0∞) ∂ν i := by
  rw [fixedAtomLaw_def, Measure.laplaceFunctional_map _ (measurable_fixedAtomMeasure loc)
    measurable_id hf, Measure.laplaceFunctional_def]
  simp only [Function.comp_apply, id_eq]
  simp_rw [lintegral_fixedAtomMeasure loc _ hf, tsum_fintype, ENNReal.expNeg_sum,
    ENNReal.ofNNReal_finsetProd]
  have hm (i : ι) := measurable_expNeg_mul_const (f (loc i))
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ _ (iIndepFun_infinitePi (P := ν) hm)
    fun i ↦ (hm i).comp (measurable_pi_apply i)]
  exact Finset.prod_congr rfl fun i _ ↦
    (measurePreserving_eval_infinitePi ν i).lintegral_comp (hm i)

/-- Laplace functional of a countable fixed-atom random measure law. -/
theorem laplaceFunctional_fixedAtomLaw [Countable ι] {f : X → ℝ≥0∞} (hf : Measurable f) :
    (fixedAtomLaw loc ν).laplaceFunctional id f =
      ∏' i, ∫⁻ x, (ENNReal.expNeg ((x : ℝ≥0∞) * f (loc i)) : ℝ≥0∞) ∂ν i := by
  rw [fixedAtomLaw_def, Measure.laplaceFunctional_map _ (measurable_fixedAtomMeasure loc)
    measurable_id hf]
  have hcomp : id ∘ fixedAtomMeasure loc = fun w ↦ Measure.sum fun i ↦
      (w i : ℝ≥0∞) • Measure.dirac (loc i) := rfl
  rw [hcomp, (iIndepFun_fixedAtom_dirac loc ν).laplaceFunctional_sum
    (fun i ↦ (measurable_coe_nnreal_ennreal.comp (measurable_pi_apply i)).smul_measure _) hf]
  refine tprod_congr fun i ↦ ?_; rw [Measure.laplaceFunctional_def]
  simp_rw [lintegral_smul_measure, lintegral_dirac' (loc i) hf, smul_eq_mul]
  exact (measurePreserving_eval_infinitePi ν i).lintegral_comp
    (measurable_expNeg_mul_const (f (loc i)))

/-- Every countable fixed-atom random measure law is a completely random measure. -/
theorem isCompletelyRandomMeasure_fixedAtomLaw [Countable ι] :
    IsCompletelyRandomMeasure (fixedAtomLaw loc ν) id :=
  ((iIndepFun_fixedAtom_dirac loc ν).isCompletelyRandomMeasure_sum fun i ↦
      isCompletelyRandomMeasure_smul_dirac
        (measurable_coe_nnreal_ennreal.comp (measurable_pi_apply i)) (loc i)).of_identDistrib
    measurable_id ⟨(measurable_fixedAtomMeasure loc).aemeasurable, measurable_id.aemeasurable,
      by rw [fixedAtomLaw_def, Measure.map_id]; rfl⟩

/-- Expected (intensity) measure of `fixedAtomLaw loc ν`. -/
@[simp]
theorem join_fixedAtomLaw [Countable ι] :
    (fixedAtomLaw loc ν).join =
      Measure.sum fun i ↦ (∫⁻ x, (x : ℝ≥0∞) ∂ν i) • Measure.dirac (loc i) := by
  ext A hA
  rw [Measure.join_apply hA, fixedAtomLaw_def,
    lintegral_map (Measure.measurable_coe hA) (measurable_fixedAtomMeasure loc),
    Measure.sum_apply _ hA]
  simp_rw [fixedAtomMeasure_apply loc _ hA]
  rw [lintegral_tsum (f := fun i (w : ι → ℝ≥0) ↦ (w i : ℝ≥0∞) * A.indicator 1 (loc i))
    fun i ↦ ((measurable_coe_nnreal_ennreal.comp (measurable_pi_apply i)).mul_const _).aemeasurable]
  exact tsum_congr fun i ↦ by
    rw [lintegral_mul_const _ (f := fun w : ι → ℝ≥0 ↦ (w i : ℝ≥0∞))
        (measurable_coe_nnreal_ennreal.comp (measurable_pi_apply i)),
      (measurePreserving_eval_infinitePi ν i).lintegral_comp measurable_coe_nnreal_ennreal,
      smul_apply, smul_eq_mul, Measure.dirac_apply' (loc i) hA]

end FixedAtomLawAPI

/-- `betaLevyDensity c` is measurable on `X × ℝ≥0` whenever `c : X → ℝ` is measurable. -/
@[fun_prop]
theorem measurable_betaLevyDensity {c : X → ℝ} (hc : Measurable c) :
    Measurable (betaLevyDensity c) := by
  have hm1 : Measurable fun p : X × ℝ≥0 ↦ (p.2 : ℝ) :=
    NNReal.continuous_coe.measurable.comp measurable_snd
  have hm2 : Measurable fun p : X × ℝ≥0 ↦ c p.1 := hc.comp measurable_fst
  have hS : MeasurableSet {p : X × ℝ≥0 | 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1 ∧ 0 < c p.1} :=
    (measurableSet_lt measurable_const hm1).inter
      ((measurableSet_lt hm1 measurable_const).inter (measurableSet_lt measurable_const hm2))
  exact Measurable.ite hS (ENNReal.measurable_ofReal.comp
    ((hm2.mul hm1.inv).mul ((measurable_const.sub hm1).pow (hm2.sub measurable_const))))
    measurable_const

/-- Hjort's beta Lévy intensity measure on `X × ℝ≥0`. -/
def betaLevyIntensity (c : X → ℝ) (Btilde : Measure X) : Measure (X × ℝ≥0) :=
  (Btilde.prod unitIntervalNNReal).withDensity (betaLevyDensity c)

/-- Defining equation for `ProbabilityTheory.betaLevyIntensity`. -/
theorem betaLevyIntensity_def (c : X → ℝ) (Btilde : Measure X) :
    betaLevyIntensity c Btilde =
      (Btilde.prod unitIntervalNNReal).withDensity (betaLevyDensity c) := (rfl)

/-- Hjort's beta Lévy intensity is `σ`-finite whenever `Btilde` is `σ`-finite. -/
instance sigmaFinite_betaLevyIntensity {c : X → ℝ} {Btilde : Measure X} [SigmaFinite Btilde] :
    SigmaFinite (betaLevyIntensity c Btilde) :=
  SigmaFinite.withDensity_of_ne_top' fun p ↦ by
    rw [betaLevyDensity_def]; split_ifs <;> [exact ENNReal.ofReal_ne_top; exact ENNReal.zero_ne_top]

/-- Tonelli integration formula for Hjort's beta Lévy intensity `betaLevyIntensity c Btilde`. -/
theorem lintegral_betaLevyIntensity {c : X → ℝ} {Btilde : Measure X}
    (hc : Measurable c) (hc_pos : ∀ s, 0 < c s) {F : X × ℝ≥0 → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ p, F p ∂betaLevyIntensity c Btilde =
      ∫⁻ s, ∫⁻ p in Ioo (0 : ℝ) 1,
        F (s, p.toNNReal) * ENNReal.ofReal (c s * p⁻¹ * (1 - p) ^ (c s - 1)) ∂volume ∂Btilde := by
  rw [betaLevyIntensity_def, lintegral_withDensity_eq_lintegral_mul (Btilde.prod unitIntervalNNReal)
      (measurable_betaLevyDensity hc) hF,
    lintegral_prod _ ((measurable_betaLevyDensity hc).mul hF).aemeasurable]
  refine lintegral_congr fun s ↦ ?_
  have hms : Measurable fun u : ℝ≥0 ↦ betaLevyDensity c (s, u) * F (s, u) :=
    ((measurable_betaLevyDensity hc).comp measurable_prodMk_left).mul
      (hF.comp measurable_prodMk_left)
  simp only [Pi.mul_apply]; rw [lintegral_unitIntervalNNReal hms]
  exact setLIntegral_congr_fun measurableSet_Ioo fun p hp ↦ by
    rw [betaLevyDensity_def, Real.coe_toNNReal p hp.1.le, ite_eq_left ⟨hp.1, hp.2, hc_pos s⟩,
      mul_comm]

end FixedAtomAndLevyIntensity

/-! ### Shared Laplace-Factorization and Superposition Helpers -/
section ProcessHelpers
variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]

omit [MeasurableSpace X] in
private lemma disjoint_indicator_apply_sum {n : ℕ} {A : Fin n → Set X}
    (hd : Pairwise (Disjoint on A)) (g : ℝ≥0∞ → ℝ≥0∞) (hg0 : g 0 = 0)
    (f : Fin n → X → ℝ≥0∞) (x : X) :
    g (∑ k, (A k).indicator (f k) x) = ∑ k, g ((A k).indicator (f k) x) := by
  by_cases hmem : ∃ k : Fin n, x ∈ A k
  · obtain ⟨k₀, hk₀⟩ := hmem
    have hnot (k : Fin n) (hk : k ≠ k₀) : x ∉ A k := fun h ↦ (hd hk).le_bot ⟨h, hk₀⟩
    have h1 : (∑ k, (A k).indicator (f k) x) = f k₀ x := by
      rw [Finset.sum_eq_single k₀] <;> simp_all
    rw [h1, Finset.sum_eq_single k₀] <;> simp_all
  · push Not at hmem; simp [hmem, hg0]

omit [MeasurableSpace X] in
private lemma tprod_disjoint_indicator_factor {ι : Type*} {n : ℕ} {A : Fin n → Set X}
    (hd : Pairwise (Disjoint on A)) (loc : ι → X) (F : ι → ℝ≥0∞ → ℝ≥0∞)
    (hF0 : ∀ i, F i 0 = 1) (hF1 : ∀ i t, F i t ≤ 1) (f : Fin n → X → ℝ≥0∞) :
    (∏' i, F i (∑ k, (A k).indicator (f k) (loc i))) =
      ∏ k, ∏' i, F i ((A k).indicator (f k) (loc i)) := by
  classical
  have hpt (i : ι) :
      F i (∑ k, (A k).indicator (f k) (loc i)) = ∏ k, F i ((A k).indicator (f k) (loc i)) := by
    by_cases hmem : ∃ k : Fin n, loc i ∈ A k
    · obtain ⟨k₀, hk₀⟩ := hmem
      have hnot (k : Fin n) (hk : k ≠ k₀) : loc i ∉ A k := fun h ↦ (hd hk).le_bot ⟨h, hk₀⟩
      have hsum : (∑ k, (A k).indicator (f k) (loc i)) = f k₀ (loc i) := by
        rw [Finset.sum_eq_single k₀] <;> simp_all
      rw [hsum, Finset.prod_eq_single k₀] <;> simp_all
    · push Not at hmem; simp [hmem, hF0 i]
  have htend : Tendsto (fun s : Finset ι ↦ ∏ k, ∏ i ∈ s, F i ((A k).indicator (f k) (loc i)))
      atTop (𝓝 (∏ k, ∏' i, F i ((A k).indicator (f k) (loc i)))) :=
    ENNReal.tendsto_finsetProd_of_ne_top Finset.univ
      (fun k _ ↦ (ENNReal.multipliable_of_le_one fun i ↦ hF1 i _).hasProd)
      fun k _ ↦ ne_top_of_le_ne_top ENNReal.one_ne_top
        (by rw [ENNReal.tprod_eq_iInf_prod fun i ↦ hF1 i _]; exact iInf_le_of_le ∅ (by simp))
  exact HasProd.tprod_eq <| htend.congr fun s ↦ by
    rw [← Finset.prod_comm]; exact Finset.prod_congr rfl fun i _ ↦ (hpt i).symm

private lemma laplaceFunctional_map_add_prod {μ₁ μ₂ : Measure (Measure X)}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] {f : X → ℝ≥0∞} (hf : Measurable f) :
    ((μ₁.prod μ₂).map fun p ↦ p.1 + p.2).laplaceFunctional id f =
      μ₁.laplaceFunctional id f * μ₂.laplaceFunctional id f := by
  rw [Measure.laplaceFunctional_map _ (Z := fun p : Measure X × Measure X ↦ p.1 + p.2)
    (measurable_fst.add measurable_snd) measurable_id hf]
  have hind : IndepFun (Prod.fst : Measure X × Measure X → Measure X) Prod.snd (μ₁.prod μ₂) :=
    indepFun_prod measurable_id measurable_id
  have hcomp : (id ∘ fun p : Measure X × Measure X ↦ p.1 + p.2) = fun p ↦ p.1 + p.2 := rfl
  rw [hcomp, hind.laplaceFunctional_add measurable_fst measurable_snd hf]
  congr 1 <;> [simpa [Measure.laplaceFunctional_def] using
      (MeasureTheory.measurePreserving_fst (μ := μ₁) (ν := μ₂)).lintegral_comp
        (Measure.measurable_expNeg_lintegral measurable_id hf);
    simpa [Measure.laplaceFunctional_def] using
      (MeasureTheory.measurePreserving_snd (μ := μ₁) (ν := μ₂)).lintegral_comp
        (Measure.measurable_expNeg_lintegral measurable_id hf)]

private lemma join_map_add_prod {μ₁ μ₂ : Measure (Measure X)}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] :
    ((μ₁.prod μ₂).map fun p ↦ p.1 + p.2).join = μ₁.join + μ₂.join := by
  ext A hA
  rw [Measure.join_apply hA, lintegral_map (Measure.measurable_coe hA)
    (g := fun p : Measure X × Measure X ↦ p.1 + p.2) (measurable_fst.add measurable_snd)]
  simp only [add_apply]
  rw [lintegral_add_left (f := fun p : Measure X × Measure X ↦ p.1 A)
      ((Measure.measurable_coe hA).comp measurable_fst),
    (MeasureTheory.measurePreserving_fst (μ := μ₁) (ν := μ₂)).lintegral_comp
      (Measure.measurable_coe hA),
    (MeasureTheory.measurePreserving_snd (μ := μ₁) (ν := μ₂)).lintegral_comp
      (Measure.measurable_coe hA), ← Measure.join_apply hA, ← Measure.join_apply hA]

private lemma isCRM_of_laplace_levy_fixed {P : Measure Ω} [IsProbabilityMeasure P]
    {M : Ω → Measure X} (hM : Measurable M) {Y : Type*} [MeasurableSpace Y]
    (μ : Measure Y) (proj : Y → X) (φ : Y → ℝ≥0∞ → ℝ≥0∞) (hφ0 : ∀ y, φ y 0 = 0)
    (hφm : ∀ f : X → ℝ≥0∞, Measurable f → Measurable fun y ↦ φ y (f (proj y)))
    {ι : Type*} (loc : ι → X) (F : ι → ℝ≥0∞ → ℝ≥0∞)
    (hF0 : ∀ i, F i 0 = 1) (hF1 : ∀ i t, F i t ≤ 1)
    (hlap : ∀ f : X → ℝ≥0∞, Measurable f → P.laplaceFunctional M f =
      (ENNReal.expNeg (∫⁻ y, φ y (f (proj y)) ∂μ) : ℝ≥0∞) * ∏' i, F i (f (loc i))) :
    IsCompletelyRandomMeasure P M := by
  refine isCompletelyRandomMeasure_of_laplaceFunctional_sum_indicator hM fun n A hA hd f hf ↦ ?_
  rw [hlap _ (Finset.measurable_fun_sum _ fun k _ ↦ (hf k).indicator (hA k))]
  simp_rw [hlap _ ((hf _).indicator (hA _)), Finset.prod_mul_distrib]
  congr 1
  · simp_rw [fun y : Y ↦ disjoint_indicator_apply_sum hd (φ y) (hφ0 y) f (proj y)]
    rw [lintegral_finsetSum Finset.univ (f := fun k (y : Y) ↦ φ y ((A k).indicator (f k) (proj y)))
      fun k _ ↦ hφm _ ((hf k).indicator (hA k)), ENNReal.expNeg_sum, ENNReal.ofNNReal_finsetProd]
  · exact tprod_disjoint_indicator_factor hd loc F hF0 hF1 f

end ProcessHelpers

/-! ### Section 3: Hjort's Beta Process (`betaProcessLaw`, `IsBetaProcess`) -/
section BetaProcess
variable {Ω Ω' X ι : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace X]

/-- Theoretical Laplace functional of Hjort's beta process $\mathrm{BP}(c, B_0)$. -/
def betaProcessLaplace (c : X → ℝ) (Btilde : Measure X) (loc : ι → X) (b : ι → ℝ)
    (f : X → ℝ≥0∞) : ℝ≥0∞ :=
  (ENNReal.expNeg (∫⁻ p, 1 - (ENNReal.expNeg ((p.2 : ℝ≥0∞) * f p.1) : ℝ≥0∞)
      ∂betaLevyIntensity c Btilde) : ℝ≥0∞) *
    ∏' i, ∫⁻ x, (ENNReal.expNeg (ENNReal.ofReal x * f (loc i)) : ℝ≥0∞)
      ∂betaMeasure (c (loc i) * b i) (c (loc i) * (1 - b i))

/-- Defining equation for `ProbabilityTheory.betaProcessLaplace`. -/
theorem betaProcessLaplace_def (c : X → ℝ) (Btilde : Measure X) (loc : ι → X) (b : ι → ℝ)
    (f : X → ℝ≥0∞) : betaProcessLaplace c Btilde loc b f =
      (ENNReal.expNeg (∫⁻ p, 1 - (ENNReal.expNeg ((p.2 : ℝ≥0∞) * f p.1) : ℝ≥0∞)
          ∂betaLevyIntensity c Btilde) : ℝ≥0∞) *
        ∏' i, ∫⁻ x, (ENNReal.expNeg (ENNReal.ofReal x * f (loc i)) : ℝ≥0∞)
          ∂betaMeasure (c (loc i) * b i) (c (loc i) * (1 - b i)) := (rfl)

/-- Predicate characterizing Hjort's **beta process** $\mathrm{BP}(c, B_0)$ via its Laplace
functional. -/
def IsBetaProcess (P : Measure Ω) (B : Ω → Measure X) (c : X → ℝ) (Btilde : Measure X)
    (loc : ι → X) (b : ι → ℝ) : Prop :=
  IsProbabilityMeasure P ∧ Measurable B ∧
    ∀ f : X → ℝ≥0∞, Measurable f → P.laplaceFunctional B f = betaProcessLaplace c Btilde loc b f

/-- Defining characterization of `ProbabilityTheory.IsBetaProcess`. -/
theorem isBetaProcess_def (P : Measure Ω) (B : Ω → Measure X) (c : X → ℝ) (Btilde : Measure X)
    (loc : ι → X) (b : ι → ℝ) : IsBetaProcess P B c Btilde loc b ↔
      IsProbabilityMeasure P ∧ Measurable B ∧ ∀ f : X → ℝ≥0∞, Measurable f →
        P.laplaceFunctional B f = betaProcessLaplace c Btilde loc b f := (Iff.rfl)

/-- Logical characterization of `ProbabilityTheory.IsBetaProcess`. -/
@[simp, grind =]
theorem isBetaProcess_iff {P : Measure Ω} {B : Ω → Measure X} {c : X → ℝ} {Btilde : Measure X}
    {loc : ι → X} {b : ι → ℝ} : IsBetaProcess P B c Btilde loc b ↔
      IsProbabilityMeasure P ∧ Measurable B ∧ ∀ f : X → ℝ≥0∞, Measurable f →
        P.laplaceFunctional B f = betaProcessLaplace c Btilde loc b f := (Iff.rfl)

section BetaProcessAPI
variable {P : Measure Ω} {Q : Measure Ω'} {B : Ω → Measure X} {B' : Ω' → Measure X}
  {c : X → ℝ} {Btilde : Measure X} {loc : ι → X} {b : ι → ℝ}

/-- The sample measure of a beta process is a probability measure. -/
theorem IsBetaProcess.isProbabilityMeasure (h : IsBetaProcess P B c Btilde loc b) :
    IsProbabilityMeasure P := (isBetaProcess_iff.mp h).1

/-- A beta process is Giry-measurable. -/
@[fun_prop]
theorem IsBetaProcess.measurable (h : IsBetaProcess P B c Btilde loc b) :
    Measurable B := (isBetaProcess_iff.mp h).2.1

/-- Laplace functional identity for a beta process. -/
theorem IsBetaProcess.laplaceFunctional_eq (h : IsBetaProcess P B c Btilde loc b)
    {f : X → ℝ≥0∞} (hf : Measurable f) :
    P.laplaceFunctional B f = betaProcessLaplace c Btilde loc b f :=
  (isBetaProcess_iff.mp h).2.2 f hf

/-- **Law uniqueness of Hjort's beta process.** -/
theorem IsBetaProcess.map_eq (hB : IsBetaProcess P B c Btilde loc b)
    (hB' : IsBetaProcess Q B' c Btilde loc b) : P.map B = Q.map B' := by
  let := hB.isProbabilityMeasure
  exact Measure.map_eq_of_laplaceFunctional_eq hB.measurable.aemeasurable
    hB'.measurable.aemeasurable fun f hf ↦
      (hB.laplaceFunctional_eq hf).trans (hB'.laplaceFunctional_eq hf).symm

/-- Being a beta process is invariant under equality in distribution. -/
theorem IsBetaProcess.of_identDistrib (hB : IsBetaProcess P B c Btilde loc b) (hB' : Measurable B')
    (hlaw : IdentDistrib B B' P Q) : IsBetaProcess Q B' c Btilde loc b := by
  let := hB.isProbabilityMeasure
  let := (hlaw.hasLaw (hasLaw_map hB.measurable.aemeasurable)).isProbabilityMeasure
  exact isBetaProcess_iff.mpr ⟨inferInstance, hB', fun f hf ↦
    (hlaw.laplaceFunctional_eq hf).symm.trans (hB.laplaceFunctional_eq hf)⟩

/-- **Complete randomness of Hjort's beta process.** -/
theorem IsBetaProcess.isCompletelyRandomMeasure (hB : IsBetaProcess P B c Btilde loc b)
    (hc_pos : ∀ i, 0 < c (loc i)) (hb : ∀ i, 0 < b i ∧ b i < 1) :
    IsCompletelyRandomMeasure P B := by
  let := hB.isProbabilityMeasure
  let : ∀ i, IsProbabilityMeasure (betaMeasure (c (loc i) * b i) (c (loc i) * (1 - b i))) :=
    fun i ↦ isProbabilityMeasureBeta (mul_pos (hc_pos i) (hb i).1)
      (mul_pos (hc_pos i) (sub_pos.mpr (hb i).2))
  refine isCRM_of_laplace_levy_fixed hB.measurable (betaLevyIntensity c Btilde) Prod.fst
    (fun p t ↦ 1 - (ENNReal.expNeg ((p.2 : ℝ≥0∞) * t) : ℝ≥0∞)) (fun _ ↦ by simp)
    (fun f hf ↦ measurable_const.sub (measurable_coe_nnreal_ennreal.comp
      (ENNReal.measurable_expNeg.comp
        ((measurable_coe_nnreal_ennreal.comp measurable_snd).mul (hf.comp measurable_fst)))))
    loc (fun i t ↦ ∫⁻ x, (ENNReal.expNeg (ENNReal.ofReal x * t) : ℝ≥0∞)
      ∂betaMeasure (c (loc i) * b i) (c (loc i) * (1 - b i)))
    (fun i ↦ by simp)
    (fun i t ↦ (lintegral_mono fun _ ↦
      ENNReal.coe_le_one_iff.mpr (ENNReal.expNeg_le_one _)).trans_eq (by simp))
    (fun f hf ↦ hB.laplaceFunctional_eq hf)

end BetaProcessAPI

/-- Canonical constructive law of Hjort's beta process $\mathrm{BP}(c, B_0)$ on `Measure X`. -/
def betaProcessLaw (c : X → ℝ) (Btilde : Measure X) [SigmaFinite Btilde]
    (loc : ι → X) (b : ι → ℝ) : Measure (Measure X) :=
  (((betaLevyIntensity c Btilde).poissonLaw.map (Measure.levyItoJumpMeasure 0)).prod
    (fixedAtomLaw loc fun i ↦
      (betaMeasure (c (loc i) * b i) (c (loc i) * (1 - b i))).map Real.toNNReal)).map
    fun p ↦ p.1 + p.2

/-- Defining equation for `ProbabilityTheory.betaProcessLaw`. -/
theorem betaProcessLaw_def (c : X → ℝ) (Btilde : Measure X) [SigmaFinite Btilde]
    (loc : ι → X) (b : ι → ℝ) : betaProcessLaw c Btilde loc b =
      (((betaLevyIntensity c Btilde).poissonLaw.map (Measure.levyItoJumpMeasure 0)).prod
        (fixedAtomLaw loc fun i ↦
          (betaMeasure (c (loc i) * b i) (c (loc i) * (1 - b i))).map Real.toNNReal)).map
        fun p ↦ p.1 + p.2 := (rfl)

private lemma isProbabilityMeasure_betaMeasure_map_toNNReal {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    IsProbabilityMeasure ((betaMeasure α β).map Real.toNNReal) := by
  let := isProbabilityMeasureBeta hα hβ
  exact (Measure.isProbabilityMeasure_map_iff measurable_real_toNNReal.aemeasurable).mpr
    inferInstance

private lemma isProbabilityMeasure_levyIto_poisson (μ : Measure (X × ℝ≥0)) [SigmaFinite μ] :
    IsProbabilityMeasure (μ.poissonLaw.map (Measure.levyItoJumpMeasure 0)) :=
  (Measure.isProbabilityMeasure_map_iff (Measure.measurable_levyItoJumpMeasure 0).aemeasurable).mpr
    inferInstance

/-- `betaProcessLaw` is a probability measure on `Measure X`. -/
theorem isProbabilityMeasure_betaProcessLaw {c : X → ℝ} {Btilde : Measure X} [SigmaFinite Btilde]
    [Countable ι] {loc : ι → X} {b : ι → ℝ}
    (hc_pos : ∀ i, 0 < c (loc i)) (hb : ∀ i, 0 < b i ∧ b i < 1) :
    IsProbabilityMeasure (betaProcessLaw c Btilde loc b) := by
  let : ∀ i, IsProbabilityMeasure
      ((betaMeasure (c (loc i) * b i) (c (loc i) * (1 - b i))).map Real.toNNReal) := fun i ↦
    isProbabilityMeasure_betaMeasure_map_toNNReal
      (mul_pos (hc_pos i) (hb i).1) (mul_pos (hc_pos i) (sub_pos.mpr (hb i).2))
  let := isProbabilityMeasure_levyIto_poisson (betaLevyIntensity c Btilde)
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_fst.add measurable_snd).aemeasurable).mpr inferInstance

/-- **Constructive existence of Hjort's beta process.** -/
theorem isBetaProcess_betaProcessLaw {c : X → ℝ} {Btilde : Measure X} [SigmaFinite Btilde]
    [Countable ι] {loc : ι → X} {b : ι → ℝ}
    (hc_pos : ∀ i, 0 < c (loc i)) (hb : ∀ i, 0 < b i ∧ b i < 1) :
    IsBetaProcess (betaProcessLaw c Btilde loc b) id c Btilde loc b := by
  let ν : ι → Measure ℝ≥0 := fun i ↦
    (betaMeasure (c (loc i) * b i) (c (loc i) * (1 - b i))).map Real.toNNReal
  let : ∀ i, IsProbabilityMeasure (ν i) := fun i ↦ isProbabilityMeasure_betaMeasure_map_toNNReal
    (mul_pos (hc_pos i) (hb i).1) (mul_pos (hc_pos i) (sub_pos.mpr (hb i).2))
  let := isProbabilityMeasure_levyIto_poisson (betaLevyIntensity c Btilde)
  let := isProbabilityMeasure_betaProcessLaw (Btilde := Btilde) hc_pos hb
  refine isBetaProcess_iff.mpr ⟨inferInstance, measurable_id, fun f hf ↦ ?_⟩
  rw [betaProcessLaw_def, laplaceFunctional_map_add_prod hf, betaProcessLaplace_def]; congr 1
  · have hpois := TauCeti.Probability.isPoissonRandomMeasure_of_laplaceFunctional measurable_id
      fun g hg ↦ Measure.laplaceFunctional_poissonLaw (betaLevyIntensity c Btilde) hg
    rw [Measure.laplaceFunctional_map _ (Measure.measurable_levyItoJumpMeasure 0) measurable_id hf]
    simpa only [Function.comp_def, id_eq, lintegral_zero_measure, zero_add] using
      hpois.laplaceFunctional_levyItoJumpMeasure 0 hf
  · rw [laplaceFunctional_fixedAtomLaw loc ν hf]
    refine tprod_congr fun i ↦ ?_
    rw [lintegral_map (measurable_expNeg_mul_const (f (loc i))) measurable_real_toNNReal]
    exact lintegral_congr_ae ((TauCeti.Probability.ae_mem_Ioo_betaMeasure _ _).mono fun x hx ↦ by
      dsimp only; rw [ENNReal.ofReal_eq_coe_nnreal hx.1.le, Real.toNNReal_of_nonneg hx.1.le])

/-- **Mean measure of Hjort's beta process.** -/
theorem join_betaProcessLaw {c : X → ℝ} {Btilde : Measure X} [SigmaFinite Btilde]
    (hc : Measurable c) [Countable ι] {loc : ι → X} {b : ι → ℝ}
    (hc_pos : ∀ s, 0 < c s) (hb : ∀ i, 0 < b i ∧ b i < 1) :
    (betaProcessLaw c Btilde loc b).join =
      Btilde + Measure.sum fun i ↦ ENNReal.ofReal (b i) • Measure.dirac (loc i) := by
  let ν : ι → Measure ℝ≥0 := fun i ↦
    (betaMeasure (c (loc i) * b i) (c (loc i) * (1 - b i))).map Real.toNNReal
  let : ∀ i, IsProbabilityMeasure (ν i) := fun i ↦ isProbabilityMeasure_betaMeasure_map_toNNReal
    (mul_pos (hc_pos (loc i)) (hb i).1) (mul_pos (hc_pos (loc i)) (sub_pos.mpr (hb i).2))
  let := isProbabilityMeasure_levyIto_poisson (betaLevyIntensity c Btilde)
  rw [betaProcessLaw_def, join_map_add_prod]; congr 1
  · have hpois := TauCeti.Probability.isPoissonRandomMeasure_of_laplaceFunctional measurable_id
      fun g hg ↦ Measure.laplaceFunctional_poissonLaw (betaLevyIntensity c Btilde) hg
    have hbind : ((betaLevyIntensity c Btilde).poissonLaw.map (Measure.levyItoJumpMeasure 0)).join
        = Measure.levyItoJumpMeasure 0 (betaLevyIntensity c Btilde) := by
      rw [Measure.join_eq_bind, Measure.bind_map
        (Measure.measurable_levyItoJumpMeasure 0).aemeasurable measurable_id.aemeasurable]
      simpa using hpois.bind_levyItoJumpMeasure 0
    ext A hA
    have hF_m : Measurable (fun p : X × ℝ≥0 ↦ (A ×ˢ (univ : Set ℝ≥0)).indicator
        (fun q : X × ℝ≥0 ↦ (q.2 : ℝ≥0∞)) p) :=
      (measurable_coe_nnreal_ennreal.comp measurable_snd).indicator (hA.prod MeasurableSet.univ)
    rw [hbind, Measure.levyItoJumpMeasure_apply 0 _ hA, FunLike.coe_zero, Pi.zero_apply, zero_add,
      ← lintegral_indicator (hA.prod MeasurableSet.univ),
      lintegral_betaLevyIntensity hc hc_pos hF_m]
    have hinner (s : X) : (∫⁻ p in Ioo (0 : ℝ) 1,
        (A ×ˢ (univ : Set ℝ≥0)).indicator (fun q : X × ℝ≥0 ↦ (q.2 : ℝ≥0∞)) (s, p.toNNReal) *
          ENNReal.ofReal (c s * p⁻¹ * (1 - p) ^ (c s - 1)) ∂volume) =
        A.indicator (fun _ ↦ (1 : ℝ≥0∞)) s := by
      by_cases hs : s ∈ A
      · rw [indicator_of_mem hs, ← lintegral_betaPDF_eq_one zero_lt_one (hc_pos s),
          lintegral_betaPDF]
        refine setLIntegral_congr_fun measurableSet_Ioo fun p hp ↦ ?_
        rw [indicator_of_mem (⟨hs, mem_univ _⟩ : (s, p.toNNReal) ∈ A ×ˢ univ),
          Real.toNNReal_of_nonneg hp.1.le, ← ENNReal.ofReal_eq_coe_nnreal hp.1.le,
          ← ENNReal.ofReal_mul hp.1.le, beta_one_left (hc_pos s).le, one_div_one_div, sub_self,
          Real.rpow_zero, mul_one]
        congr 1; field_simp [hp.1.ne']
      · rw [indicator_of_notMem hs, setLIntegral_congr_fun measurableSet_Ioo (g := fun _ ↦ 0)
          fun p _ ↦ by
            rw [indicator_of_notMem (fun h : (s, p.toNNReal) ∈ A ×ˢ univ ↦ hs h.1), zero_mul],
          lintegral_zero]
    simp_rw [hinner]; rw [lintegral_indicator_const hA, one_mul]
  · rw [join_fixedAtomLaw loc ν]; congr 1; ext i; congr 1
    have hαi := mul_pos (hc_pos (loc i)) (hb i).1
    have hβi := mul_pos (hc_pos (loc i)) (sub_pos.mpr (hb i).2)
    rw [lintegral_map measurable_coe_nnreal_ennreal measurable_real_toNNReal,
      lintegral_congr_ae (g := fun x : ℝ ↦ ENNReal.ofReal x)
        ((TauCeti.Probability.ae_mem_Ioo_betaMeasure _ _).mono fun x hx ↦ by
          dsimp only; rw [ENNReal.ofReal_eq_coe_nnreal hx.1.le, Real.toNNReal_of_nonneg hx.1.le]),
      ← ofReal_integral_eq_lintegral_ofReal
        (by simpa using TauCeti.Probability.integrable_pow_betaMeasure hαi hβi 1)
        ((TauCeti.Probability.ae_mem_Ioo_betaMeasure _ _).mono fun _ hx ↦ hx.1.le),
      TauCeti.Probability.integral_id_betaMeasure hαi hβi]
    have hrat : c (loc i) * b i / (c (loc i) * b i + c (loc i) * (1 - b i)) = b i := by
      field_simp [(hc_pos (loc i)).ne']; ring
    rw [hrat]
end BetaProcess

/-! ### Section 4: Negative Binomial Process (`negBinProcessLaw`, `IsNegativeBinomialProcess`) -/
section NegBinProcess
variable {Ω Ω' X ι : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace X]

/-- Theoretical Laplace functional of the negative binomial process $\mathrm{NBP}(r, B_0)$. -/
def negBinProcessLaplace (r : ℝ) (Btilde : Measure X) (loc : ι → X) (b : ι → ℝ)
    (f : X → ℝ≥0∞) : ℝ≥0∞ :=
  (ENNReal.expNeg (∫⁻ s, (1 - (ENNReal.expNeg (f s) : ℝ≥0∞)) * ENNReal.ofReal r ∂Btilde)
      : ℝ≥0∞) *
    ∏' i, ENNReal.ofReal (((1 - b i) / (1 - b i * (ENNReal.expNeg (f (loc i)) : ℝ))) ^ r)

/-- Defining equation for `ProbabilityTheory.negBinProcessLaplace`. -/
theorem negBinProcessLaplace_def (r : ℝ) (Btilde : Measure X) (loc : ι → X) (b : ι → ℝ)
    (f : X → ℝ≥0∞) : negBinProcessLaplace r Btilde loc b f =
      (ENNReal.expNeg (∫⁻ s, (1 - (ENNReal.expNeg (f s) : ℝ≥0∞)) * ENNReal.ofReal r ∂Btilde)
          : ℝ≥0∞) *
        ∏' i, ENNReal.ofReal (((1 - b i) / (1 - b i * (ENNReal.expNeg (f (loc i)) : ℝ))) ^ r) :=
  (rfl)

/-- Predicate characterizing the **negative binomial process** $\mathrm{NBP}(r, B_0)$ via its
Laplace functional. -/
def IsNegativeBinomialProcess (P : Measure Ω) (N : Ω → Measure X) (r : ℝ) (Btilde : Measure X)
    (loc : ι → X) (b : ι → ℝ) : Prop :=
  IsProbabilityMeasure P ∧ Measurable N ∧
    ∀ f : X → ℝ≥0∞, Measurable f →
      P.laplaceFunctional N f = negBinProcessLaplace r Btilde loc b f

/-- Defining characterization of `ProbabilityTheory.IsNegativeBinomialProcess`. -/
theorem isNegativeBinomialProcess_def (P : Measure Ω) (N : Ω → Measure X) (r : ℝ)
    (Btilde : Measure X) (loc : ι → X) (b : ι → ℝ) :
    IsNegativeBinomialProcess P N r Btilde loc b ↔ IsProbabilityMeasure P ∧ Measurable N ∧
      ∀ f : X → ℝ≥0∞, Measurable f →
        P.laplaceFunctional N f = negBinProcessLaplace r Btilde loc b f := (Iff.rfl)

/-- Logical characterization of `ProbabilityTheory.IsNegativeBinomialProcess`. -/
@[simp, grind =]
theorem isNegativeBinomialProcess_iff {P : Measure Ω} {N : Ω → Measure X} {r : ℝ}
    {Btilde : Measure X} {loc : ι → X} {b : ι → ℝ} :
    IsNegativeBinomialProcess P N r Btilde loc b ↔ IsProbabilityMeasure P ∧ Measurable N ∧
      ∀ f : X → ℝ≥0∞, Measurable f →
        P.laplaceFunctional N f = negBinProcessLaplace r Btilde loc b f := (Iff.rfl)

section NegBinProcessAPI
variable {P : Measure Ω} {Q : Measure Ω'} {N : Ω → Measure X} {N' : Ω' → Measure X}
  {r : ℝ} {Btilde : Measure X} {loc : ι → X} {b : ι → ℝ}
/-- The sample measure of a negative binomial process is a probability measure. -/
theorem IsNegativeBinomialProcess.isProbabilityMeasure
    (h : IsNegativeBinomialProcess P N r Btilde loc b) : IsProbabilityMeasure P :=
  (isNegativeBinomialProcess_iff.mp h).1

/-- A negative binomial process is Giry-measurable. -/
@[fun_prop]
theorem IsNegativeBinomialProcess.measurable
    (h : IsNegativeBinomialProcess P N r Btilde loc b) : Measurable N :=
  (isNegativeBinomialProcess_iff.mp h).2.1

/-- Laplace functional identity for a negative binomial process. -/
theorem IsNegativeBinomialProcess.laplaceFunctional_eq
    (h : IsNegativeBinomialProcess P N r Btilde loc b) {f : X → ℝ≥0∞} (hf : Measurable f) :
    P.laplaceFunctional N f = negBinProcessLaplace r Btilde loc b f :=
  (isNegativeBinomialProcess_iff.mp h).2.2 f hf

/-- **Law uniqueness of the negative binomial process.** -/
theorem IsNegativeBinomialProcess.map_eq (hN : IsNegativeBinomialProcess P N r Btilde loc b)
    (hN' : IsNegativeBinomialProcess Q N' r Btilde loc b) : P.map N = Q.map N' := by
  let := hN.isProbabilityMeasure
  exact Measure.map_eq_of_laplaceFunctional_eq hN.measurable.aemeasurable
    hN'.measurable.aemeasurable fun f hf ↦
      (hN.laplaceFunctional_eq hf).trans (hN'.laplaceFunctional_eq hf).symm

/-- Being a negative binomial process is invariant under equality in distribution. -/
theorem IsNegativeBinomialProcess.of_identDistrib
    (hN : IsNegativeBinomialProcess P N r Btilde loc b) (hN' : Measurable N')
    (hlaw : IdentDistrib N N' P Q) : IsNegativeBinomialProcess Q N' r Btilde loc b := by
  let := hN.isProbabilityMeasure
  let := (hlaw.hasLaw (hasLaw_map hN.measurable.aemeasurable)).isProbabilityMeasure
  exact isNegativeBinomialProcess_iff.mpr ⟨inferInstance, hN', fun f hf ↦
    (hlaw.laplaceFunctional_eq hf).symm.trans (hN.laplaceFunctional_eq hf)⟩

/-- **Complete randomness of the negative binomial process.** -/
theorem IsNegativeBinomialProcess.isCompletelyRandomMeasure
    (hN : IsNegativeBinomialProcess P N r Btilde loc b)
    (hr : 0 < r) (hb : ∀ i, 0 ≤ b i ∧ b i < 1) : IsCompletelyRandomMeasure P N := by
  let := hN.isProbabilityMeasure
  refine isCRM_of_laplace_levy_fixed hN.measurable Btilde id
    (fun _ t ↦ (1 - (ENNReal.expNeg t : ℝ≥0∞)) * ENNReal.ofReal r) (fun _ ↦ by simp)
    (fun f hf ↦ (measurable_const.sub (measurable_coe_nnreal_ennreal.comp
      (ENNReal.measurable_expNeg.comp hf))).mul_const _)
    loc (fun i t ↦ ENNReal.ofReal (((1 - b i) / (1 - b i * (ENNReal.expNeg t : ℝ))) ^ r))
    (fun i ↦ by simp [div_self (sub_pos.mpr (hb i).2).ne'])
    (fun i t ↦ by
      have h1b := sub_pos.mpr (hb i).2
      have hden : 1 - b i ≤ 1 - b i * (ENNReal.expNeg t : ℝ) :=
        sub_le_sub_left (mul_le_of_le_one_right (hb i).1 (real_expNeg_le_one t)) 1
      exact ENNReal.ofReal_le_one.mpr (Real.rpow_le_one
        (div_nonneg h1b.le (h1b.trans_le hden).le)
        ((div_le_one (h1b.trans_le hden)).mpr hden) hr.le))
    (fun f hf ↦ hN.laplaceFunctional_eq hf)
end NegBinProcessAPI

/-- Canonical constructive law of the negative binomial process $\mathrm{NBP}(r, B_0)$. -/
def negBinProcessLaw (r : ℝ) (Btilde : Measure X) [SigmaFinite Btilde]
    (loc : ι → X) (b : ι → ℝ) : Measure (Measure X) :=
  ((r.toNNReal • Btilde).poissonLaw.prod
    (fixedAtomLaw loc fun i ↦
      (TauCeti.Probability.negativeBinomialMeasure r (1 - b i)).map (Nat.cast : ℕ → ℝ≥0))).map
    fun p ↦ p.1 + p.2

/-- Defining equation for `ProbabilityTheory.negBinProcessLaw`. -/
theorem negBinProcessLaw_def (r : ℝ) (Btilde : Measure X) [SigmaFinite Btilde]
    (loc : ι → X) (b : ι → ℝ) : negBinProcessLaw r Btilde loc b =
      ((r.toNNReal • Btilde).poissonLaw.prod
        (fixedAtomLaw loc fun i ↦
          (TauCeti.Probability.negativeBinomialMeasure r (1 - b i)).map
            (Nat.cast : ℕ → ℝ≥0))).map fun p ↦ p.1 + p.2 := (rfl)

private lemma isProbabilityMeasure_negBin_map_natCast {r p : ℝ}
    (hr : 0 < r) (hp0 : 0 ≤ p) (hp1 : p < 1) :
    IsProbabilityMeasure
      ((TauCeti.Probability.negativeBinomialMeasure r (1 - p)).map (Nat.cast : ℕ → ℝ≥0)) := by
  let := TauCeti.Probability.isProbabilityMeasure_negativeBinomialMeasure hr.le
    (sub_pos.mpr hp1) (sub_le_self 1 hp0)
  exact (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).mpr inferInstance

/-- `negBinProcessLaw` is a probability measure on `Measure X`. -/
theorem isProbabilityMeasure_negBinProcessLaw {r : ℝ} {Btilde : Measure X} [SigmaFinite Btilde]
    [Countable ι] {loc : ι → X} {b : ι → ℝ} (hr : 0 < r) (hb : ∀ i, 0 ≤ b i ∧ b i < 1) :
    IsProbabilityMeasure (negBinProcessLaw r Btilde loc b) := by
  let : ∀ i, IsProbabilityMeasure
      ((TauCeti.Probability.negativeBinomialMeasure r (1 - b i)).map (Nat.cast : ℕ → ℝ≥0)) :=
    fun i ↦ isProbabilityMeasure_negBin_map_natCast hr (hb i).1 (hb i).2
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_fst.add measurable_snd).aemeasurable).mpr inferInstance

/-- **Constructive existence of the negative binomial process.** -/
theorem isNegativeBinomialProcess_negBinProcessLaw {r : ℝ} {Btilde : Measure X} [SigmaFinite Btilde]
    [Countable ι] {loc : ι → X} {b : ι → ℝ} (hr : 0 < r) (hb : ∀ i, 0 ≤ b i ∧ b i < 1) :
    IsNegativeBinomialProcess (negBinProcessLaw r Btilde loc b) id r Btilde loc b := by
  let ν : ι → Measure ℝ≥0 := fun i ↦
    (TauCeti.Probability.negativeBinomialMeasure r (1 - b i)).map (Nat.cast : ℕ → ℝ≥0)
  let : ∀ i, IsProbabilityMeasure (ν i) := fun i ↦
    isProbabilityMeasure_negBin_map_natCast hr (hb i).1 (hb i).2
  let := isProbabilityMeasure_negBinProcessLaw (Btilde := Btilde) (loc := loc) hr hb
  refine isNegativeBinomialProcess_iff.mpr ⟨inferInstance, measurable_id, fun f hf ↦ ?_⟩
  rw [negBinProcessLaw_def, laplaceFunctional_map_add_prod hf, negBinProcessLaplace_def]; congr 1
  · have hfm : Measurable fun s : X ↦ 1 - (ENNReal.expNeg (f s) : ℝ≥0∞) :=
      measurable_const.sub (measurable_coe_nnreal_ennreal.comp (ENNReal.measurable_expNeg.comp hf))
    rw [Measure.laplaceFunctional_poissonLaw _ hf, lintegral_smul_measure,
      ENNReal.smul_def, smul_eq_mul, ENNReal.ofReal_eq_coe_nnreal hr.le,
      Real.toNNReal_of_nonneg hr.le, mul_comm, ← lintegral_mul_const _ hfm]
  · rw [laplaceFunctional_fixedAtomLaw loc ν hf]
    refine tprod_congr fun i ↦ ?_
    rw [lintegral_map (measurable_expNeg_mul_const (f (loc i))) Measurable.of_discrete]
    simpa only [Function.comp_apply, ENNReal.coe_natCast] using
      lintegral_expNeg_negativeBinomialMeasure_one_sub hr (hb i).1 (hb i).2 (f (loc i))
end NegBinProcess

/-! ### Section 5: Domain-Authentic `[Nontrivial]` Witnesses on `ℝ` -/
section RealWitnesses
/-- Positive `[Nontrivial]` existence witness on `ℝ` for Hjort's beta process. -/
theorem exists_isBetaProcess_real :
    ∃ P : Measure (Measure ℝ),
      IsBetaProcess P id (fun _ ↦ (1 : ℝ)) ((volume : Measure ℝ).restrict (Icc (0 : ℝ) 1))
        (Empty.elim : Empty → ℝ) (Empty.elim : Empty → ℝ) :=
  ⟨betaProcessLaw (fun _ ↦ (1 : ℝ)) ((volume : Measure ℝ).restrict (Icc (0 : ℝ) 1))
      Empty.elim Empty.elim,
    isBetaProcess_betaProcessLaw (fun i ↦ i.elim) (fun i ↦ i.elim)⟩

/-- Positive `[Nontrivial]` existence witness on `ℝ` for the negative binomial process. -/
theorem exists_isNegativeBinomialProcess_real :
    ∃ P : Measure (Measure ℝ),
      IsNegativeBinomialProcess P id (1 : ℝ) ((volume : Measure ℝ).restrict (Icc (0 : ℝ) 1))
        (Empty.elim : Empty → ℝ) (Empty.elim : Empty → ℝ) :=
  ⟨negBinProcessLaw (1 : ℝ) ((volume : Measure ℝ).restrict (Icc (0 : ℝ) 1))
      Empty.elim Empty.elim,
    isNegativeBinomialProcess_negBinProcessLaw zero_lt_one (fun i ↦ i.elim)⟩

private lemma expNeg_lt_expNeg_of_lt {a b : ℝ≥0∞} (hab : a < b) :
    (ENNReal.expNeg b : ℝ≥0∞) < (ENNReal.expNeg a : ℝ≥0∞) := by
  rw [ENNReal.coe_expNeg, ENNReal.coe_expNeg]
  exact EReal.exp_strictMono
    (EReal.neg_lt_neg_iff.mpr (EReal.coe_ennreal_lt_coe_ennreal_iff.mpr hab))

private lemma volume_Icc_zero_one :
    ((volume : Measure ℝ).restrict (Icc (0 : ℝ) 1)) univ = 1 := by
  rw [Measure.restrict_apply_univ, Real.volume_Icc]; norm_num

private lemma laplaceFunctional_dirac_volume_Icc_one :
    (Measure.dirac ((volume : Measure ℝ).restrict (Icc (0 : ℝ) 1))).laplaceFunctional id
      (fun _ ↦ (1 : ℝ≥0∞)) = (ENNReal.expNeg 1 : ℝ≥0∞) := by
  rw [Measure.laplaceFunctional_def, lintegral_dirac' _ (Measure.measurable_expNeg_lintegral
    measurable_id measurable_const), id_eq, lintegral_const, volume_Icc_zero_one, one_mul]

/-- Negative separation witness on `ℝ`: a point-mass law at `volume.restrict [0, 1]` is not a beta
process with `c = 1` and `Btilde = volume.restrict [0, 1]`. -/
theorem not_isBetaProcess_const_real :
    ¬ IsBetaProcess (Measure.dirac ((volume : Measure ℝ).restrict (Icc (0 : ℝ) 1))) id
        (fun _ ↦ (1 : ℝ)) ((volume : Measure ℝ).restrict (Icc (0 : ℝ) 1))
        (Empty.elim : Empty → ℝ) (Empty.elim : Empty → ℝ) := by
  intro h
  have h1 := h.laplaceFunctional_eq (f := fun _ ↦ (1 : ℝ≥0∞)) measurable_const
  have hF_m : Measurable fun p : ℝ × ℝ≥0 ↦ 1 - (ENNReal.expNeg ((p.2 : ℝ≥0∞) * 1) : ℝ≥0∞) :=
    measurable_const.sub ((measurable_expNeg_mul_const 1).comp measurable_snd)
  rw [laplaceFunctional_dirac_volume_Icc_one, betaProcessLaplace_def, tprod_empty, mul_one,
    lintegral_betaLevyIntensity measurable_const (fun _ ↦ zero_lt_one) hF_m] at h1
  have hlt : ∫⁻ p in Ioo (0 : ℝ) 1,
      (1 - (ENNReal.expNeg ((p.toNNReal : ℝ≥0∞) * 1) : ℝ≥0∞)) *
        ENNReal.ofReal (1 * p⁻¹ * (1 - p) ^ ((1 : ℝ) - 1)) ∂volume < 1 := by
    have hpt (p : ℝ) (hp : p ∈ Ioo (0 : ℝ) 1) :
        (1 - (ENNReal.expNeg ((p.toNNReal : ℝ≥0∞) * 1) : ℝ≥0∞)) *
          ENNReal.ofReal (1 * p⁻¹ * (1 - p) ^ ((1 : ℝ) - 1)) =
          ENNReal.ofReal ((1 - Real.exp (-p)) / p) := by
      have h1e : 0 ≤ 1 - Real.exp (-p) :=
        sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith [hp.1]))
      rw [mul_one, ENNReal.expNeg_coe, Real.coe_toNNReal p hp.1.le,
        ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ (Real.exp_nonneg _),
        ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (Real.exp_nonneg _), sub_self, Real.rpow_zero,
        one_mul, mul_one, ← ENNReal.ofReal_mul h1e, div_eq_mul_inv]
    rw [setLIntegral_congr_fun measurableSet_Ioo hpt]
    let g1 : ℝ → ℝ≥0∞ := (Ioo (0 : ℝ) (3 / 4)).indicator (fun _ ↦ 1)
    let g2 : ℝ → ℝ≥0∞ := (Ico (3 / 4 : ℝ) 1).indicator (fun _ ↦ ENNReal.ofReal (8 / 9))
    refine (setLIntegral_mono' measurableSet_Ioo (g := fun p ↦ g1 p + g2 p) fun p hp ↦ ?_).trans_lt
      ?_
    · by_cases hsplit : p < 3 / 4
      · dsimp only [g1, g2]
        rw [indicator_of_mem (⟨hp.1, hsplit⟩ : p ∈ Ioo (0 : ℝ) (3 / 4)),
          indicator_of_notMem (fun h : p ∈ Ico (3 / 4 : ℝ) 1 ↦ by linarith [h.1]), add_zero]
        exact ENNReal.ofReal_le_one.mpr
          ((div_le_one hp.1).mpr (by linarith [Real.add_one_le_exp (-p)]))
      · push Not at hsplit
        have hexp3 : (1 : ℝ) / 3 ≤ Real.exp (-p) := by
          rw [Real.exp_neg, one_div]
          exact (inv_le_inv₀ (by norm_num) (Real.exp_pos p)).mpr
            ((Real.exp_le_exp.mpr hp.2.le).trans (Real.exp_one_lt_d9.le.trans (by norm_num)))
        dsimp only [g1, g2]
        rw [indicator_of_notMem (fun h : p ∈ Ioo (0 : ℝ) (3 / 4) ↦ by linarith [h.2]),
          indicator_of_mem (⟨hsplit, hp.2⟩ : p ∈ Ico (3 / 4 : ℝ) 1), zero_add]
        exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ hp.1).mpr (by linarith))
    · rw [lintegral_add_left (measurable_const.indicator measurableSet_Ioo)]
      dsimp only [g1, g2]
      rw [lintegral_indicator_const measurableSet_Ioo, lintegral_indicator_const measurableSet_Ico,
        Measure.restrict_apply measurableSet_Ioo, Measure.restrict_apply measurableSet_Ico,
        inter_eq_left.mpr (Ioo_subset_Ioo_right (by norm_num)),
        inter_eq_left.mpr (Ico_subset_Ioo_left (by norm_num)),
        Real.volume_Ioo, Real.volume_Ico, one_mul, sub_zero, ← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_add (by norm_num) (by norm_num), ← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by norm_num)
  dsimp only at h1; rw [lintegral_const, volume_Icc_zero_one, mul_one] at h1
  exact (expNeg_lt_expNeg_of_lt hlt).ne h1

/-- Negative separation witness on `ℝ`: a point-mass law at `volume.restrict [0, 1]` is not a
negative binomial process with `r = 1` and `Btilde = volume.restrict [0, 1]`. -/
theorem not_isNegativeBinomialProcess_const_real :
    ¬ IsNegativeBinomialProcess (Measure.dirac ((volume : Measure ℝ).restrict (Icc (0 : ℝ) 1))) id
        (1 : ℝ) ((volume : Measure ℝ).restrict (Icc (0 : ℝ) 1))
        (Empty.elim : Empty → ℝ) (Empty.elim : Empty → ℝ) := by
  intro h
  have h1 := h.laplaceFunctional_eq (f := fun _ ↦ (1 : ℝ≥0∞)) measurable_const
  rw [laplaceFunctional_dirac_volume_Icc_one, negBinProcessLaplace_def, tprod_empty, mul_one,
    ENNReal.ofReal_one, mul_one, lintegral_const, volume_Icc_zero_one, mul_one] at h1
  exact (expNeg_lt_expNeg_of_lt (ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero
    (pos_iff_ne_zero.mpr (ENNReal.coe_ne_zero.mpr (by simp))).ne')).ne h1
end RealWitnesses
end ProbabilityTheory
