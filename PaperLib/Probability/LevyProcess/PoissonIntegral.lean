module

public import Mathlib.Analysis.Complex.Exponential
public import TauCeti.Probability.PointProcess.Poisson.Basic
public import TauCeti.Probability.PointProcess.Poisson.Construction

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.MeasureTheory.Function.Lp.Complete
import TauCeti.Probability.PointProcess.Poisson.LaplaceCharacterization
import TauCeti.Probability.PointProcess.Poisson.Law
import TauCeti.Probability.PointProcess.Poisson.Superposition.Basic

/-!
# Poisson Stochastic Integrals and Poisson Suspension Pushforwards

This module develops the Poisson suspension pushforward `MeasureTheory.poissonSuspensionShift` and
the compensated Poisson stochastic integral `ProbabilityTheory.poissonIntegral` directly on
`TauCeti.Probability.PointProcess.Poisson` (`Measure.poissonLaw`, `IsPoissonRandomMeasure`,
`laplaceFunctional_poissonLaw`) for any `[MeasurableSpace L]` and `[SigmaFinite ℓ]`.

## Main declarations

* `MeasureTheory.poissonSuspensionShift`, `MeasureTheory.MeasurePreserving.poissonSuspension`:
  pushforward shift `θ ↦ θ.map T` on `Measure L`, Giry measurability, and preservation of
  `ℓ.poissonLaw` by `ℓ`-preserving maps.
* `MeasureTheory.poissonLaw_empty_prob`, `MeasureTheory.poissonLaw_add_eq_map_add`:
  empty-configuration probability $\exp(-\ell(L))$ and independent superposition law.
* `ProbabilityTheory.IsPoissonIntegrable`: measurability with
  $\int \min(|f|^2, 1) \, d\ell < \infty$, closed under `MeasurePreserving` composition,
  restriction, scaling, and addition.
* `ProbabilityTheory.poissonIntegral`, `ProbabilityTheory.measurable_poissonIntegral`:
  compensated Poisson integral $I_\ell(f)$ via $L^2(\ell^*)$ convergence of small jumps
  $\int_{\{2^{-n} < |f| \le 1\}} f \, d(\theta - \ell)$ plus $\int_{\{|f| > 1\}} f \, d\theta$.
* `ProbabilityTheory.integral_exp_I_sum_mul_poissonIntegral`,
  `ProbabilityTheory.poissonIntegral_comp_measurePreserving`,
  `ProbabilityTheory.poissonIntegral_ae_eq_of_isFiniteMeasure`,
  `ProbabilityTheory.poissonIntegral_ae_eq_neg_of_univ_eq_zero`,
  `ProbabilityTheory.poissonIntegral_indicator_one`,
  `ProbabilityTheory.poissonIntegral_add_ae_eq_restrict`:
  multivariate Lévy–Khintchine formula, suspension equivariance, finite-intensity and empty
  evaluations, indicator formula, and independent splitting under restriction.
* `ProbabilityTheory.exists_isPoissonIntegrable_dirac_real`,
  `ProbabilityTheory.exists_isPoissonIntegrable_not_integrable_real`,
  `ProbabilityTheory.not_isPoissonIntegrable_const_one_volume_real`: Borel `ℝ` witnesses.

## References

* Evgeny Spodarev, *A Fubini-type limit theorem for the integrated hyperuniform infinitely
  divisible moving averages*, arXiv:2407.06806 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Real Set
open TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory Topology

private lemma isPoissonRandomMeasure_poissonLaw {L : Type*} [MeasurableSpace L]
    (ℓ : Measure L) [SigmaFinite ℓ] : IsPoissonRandomMeasure ℓ.poissonLaw id ℓ :=
  isPoissonRandomMeasure_of_laplaceFunctional measurable_id fun _ hf ↦
    Measure.laplaceFunctional_poissonLaw ℓ hf

private lemma map_eq_poissonLaw {Ω L : Type*} [MeasurableSpace Ω] [MeasurableSpace L]
    {P : Measure Ω} {N : Ω → Measure L} {ℓ : Measure L} [SigmaFinite ℓ]
    (h : IsPoissonRandomMeasure P N ℓ) : P.map N = ℓ.poissonLaw := by
  simpa only [Measure.map_id] using (h.identDistrib (isPoissonRandomMeasure_poissonLaw ℓ)).map_eq

/-! ### Poisson suspension pushforward and `poissonLaw` identities -/

namespace MeasureTheory

section PoissonSuspension

variable {L : Type*} [MeasurableSpace L]

/-- The **Poisson suspension shift** `θ ↦ θ.map T` induced on configuration space `Measure L`
by a map `T : L → L`. -/
def poissonSuspensionShift (T : L → L) (θ : Measure L) : Measure L := θ.map T

/-- Definitional expansion of `poissonSuspensionShift`. -/
lemma poissonSuspensionShift_def (T : L → L) (θ : Measure L) :
    poissonSuspensionShift T θ = θ.map T := (rfl)

/-- Set evaluation of `poissonSuspensionShift T θ` on a measurable set `A` for measurable `T`. -/
@[simp, grind =]
theorem poissonSuspensionShift_apply {T : L → L} (hT : Measurable T) (θ : Measure L)
    {A : Set L} (hA : MeasurableSet A) :
    poissonSuspensionShift T θ A = θ (T ⁻¹' A) :=
  Measure.map_apply hT hA

/-- Giry measurability of `poissonSuspensionShift T` for measurable `T`. -/
@[fun_prop]
theorem measurable_poissonSuspensionShift {T : L → L} (hT : Measurable T) :
    Measurable (poissonSuspensionShift T) :=
  Measure.measurable_map T hT

/-- The identity map induces the identity Poisson suspension shift. -/
@[simp]
theorem poissonSuspensionShift_id : poissonSuspensionShift (id : L → L) = id := by
  ext θ A hA; simp [poissonSuspensionShift_def]

/-- Composition of measurable maps composes covariantly on Poisson suspension pushforwards. -/
theorem poissonSuspensionShift_comp {S T : L → L} (hS : Measurable S) (hT : Measurable T)
    (θ : Measure L) :
    poissonSuspensionShift S (poissonSuspensionShift T θ) = poissonSuspensionShift (S ∘ T) θ :=
  Measure.map_map hS hT

/-- A measure-preserving map `T` on `(L, ℓ)` induces a probability-preserving Poisson suspension
shift `poissonSuspensionShift T` on `(Measure L, ℓ.poissonLaw)`. -/
theorem MeasurePreserving.poissonSuspension {ℓ : Measure L} [SigmaFinite ℓ] {T : L → L}
    (hT : MeasurePreserving T ℓ ℓ) :
    MeasurePreserving (poissonSuspensionShift T) ℓ.poissonLaw ℓ.poissonLaw := by
  have hm := measurable_poissonSuspensionShift hT.measurable
  refine ⟨hm, ?_⟩
  have hprm : IsPoissonRandomMeasure (ℓ.poissonLaw.map (poissonSuspensionShift T)) id ℓ :=
    isPoissonRandomMeasure_of_laplaceFunctional measurable_id fun f hf ↦ by
      rw [Measure.laplaceFunctional_map _ hm measurable_id hf,
        show (id ∘ poissonSuspensionShift T) = fun θ ↦ θ.map T from rfl,
        Measure.laplaceFunctional_map_measure _ _ hT.measurable hf,
        show (fun θ : Measure L ↦ θ) = id from rfl,
        Measure.laplaceFunctional_poissonLaw ℓ (hf.comp hT.measurable)]
      congr 2; exact hT.lintegral_comp (measurable_one.sub (measurable_coe_nnreal_ennreal.comp
        (ENNReal.measurable_expNeg.comp hf)))
  simpa only [Measure.map_id] using (hprm.identDistrib (isPoissonRandomMeasure_poissonLaw ℓ)).map_eq

/-- For a finite intensity measure `ℓ`, the empty-configuration probability under `ℓ.poissonLaw`
is `exp (-(ℓ Set.univ).toReal)`. -/
theorem poissonLaw_empty_prob (ℓ : Measure L) [IsFiniteMeasure ℓ] :
    ℓ.poissonLaw {θ | θ Set.univ = 0} = ENNReal.ofReal (Real.exp (-(ℓ Set.univ).toReal)) := by
  have hlaw := (isPoissonRandomMeasure_poissonLaw ℓ).hasLaw MeasurableSet.univ
    (measure_lt_top ℓ Set.univ)
  simp only [id_eq] at hlaw
  rw [show ℓ.poissonLaw {θ | θ Set.univ = 0} =
      (ℓ.poissonLaw.map (fun θ : Measure L ↦ θ Set.univ)) {0} by
        rw [Measure.map_apply (Measure.measurable_coe MeasurableSet.univ)
          (measurableSet_singleton 0)]; rfl,
    hlaw.map_eq, Measure.map_apply Measurable.of_discrete (measurableSet_singleton 0),
    show ((Nat.cast : ℕ → ℝ≥0∞) ⁻¹' {0}) = {0} by ext n; simp, poissonMeasure_singleton]
  simp [ENNReal.toReal]

/-- For a finite intensity measure `ℓ`, the empty configuration has strictly positive probability
under `ℓ.poissonLaw`. -/
theorem poissonLaw_empty_prob_pos (ℓ : Measure L) [IsFiniteMeasure ℓ] :
    0 < ℓ.poissonLaw {θ | θ Set.univ = 0} := by
  rw [poissonLaw_empty_prob]; exact ENNReal.ofReal_pos.mpr (Real.exp_pos _)

/-- For a nonzero finite intensity measure `ℓ`, the empty configuration has probability strictly
less than `1` under `ℓ.poissonLaw`. -/
theorem poissonLaw_empty_prob_lt_one {ℓ : Measure L} [IsFiniteMeasure ℓ] (hℓ : 0 < ℓ Set.univ) :
    ℓ.poissonLaw {θ | θ Set.univ = 0} < 1 := by
  rw [poissonLaw_empty_prob, ENNReal.ofReal_lt_one]
  exact Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (ENNReal.toReal_pos hℓ.ne' (measure_ne_top _ _)))

/-- For a finite intensity measure `ℓ`, `ℓ.poissonLaw` agrees with `ℓ.finitePoissonLawOf`. -/
theorem Measure.poissonLaw_eq_finitePoissonLawOf (ℓ : Measure L) [IsFiniteMeasure ℓ] :
    ℓ.poissonLaw = ℓ.finitePoissonLawOf := by
  simpa only [Measure.map_id] using (map_eq_poissonLaw (isPoissonRandomMeasure_of_laplaceFunctional
    measurable_id fun _ hf ↦ Measure.laplaceFunctional_finitePoissonLawOf ℓ hf)).symm

/-- Restricting configurations under `ℓ.poissonLaw` to a measurable set `A` pushes `ℓ.poissonLaw`
forward to `(ℓ.restrict A).poissonLaw`. -/
theorem Measure.poissonLaw_map_restrict (ℓ : Measure L) [SigmaFinite ℓ] {A : Set L}
    (hA : MeasurableSet A) :
    ℓ.poissonLaw.map (fun θ ↦ θ.restrict A) = (ℓ.restrict A).poissonLaw :=
  map_eq_poissonLaw ((isPoissonRandomMeasure_poissonLaw ℓ).restrict hA)

/-- Independent superposition of `ℓ₁.poissonLaw` and `ℓ₂.poissonLaw` via measure addition equals
`(ℓ₁ + ℓ₂).poissonLaw`. -/
theorem poissonLaw_add_eq_map_add (ℓ₁ ℓ₂ : Measure L) [SigmaFinite ℓ₁] [SigmaFinite ℓ₂] :
    (ℓ₁.poissonLaw.prod ℓ₂.poissonLaw).map (fun p ↦ p.1 + p.2) = (ℓ₁ + ℓ₂).poissonLaw := by
  have h1 : IsPoissonRandomMeasure (ℓ₁.poissonLaw.prod ℓ₂.poissonLaw) Prod.fst ℓ₁ :=
    (isPoissonRandomMeasure_poissonLaw ℓ₁).of_identDistrib measurable_fst
      ⟨measurable_id.aemeasurable, measurable_fst.aemeasurable, by simp [Measure.map_fst_prod]⟩
  have h2 : IsPoissonRandomMeasure (ℓ₁.poissonLaw.prod ℓ₂.poissonLaw) Prod.snd ℓ₂ :=
    (isPoissonRandomMeasure_poissonLaw ℓ₂).of_identDistrib measurable_snd
      ⟨measurable_id.aemeasurable, measurable_snd.aemeasurable, by simp [Measure.map_snd_prod]⟩
  have hind : IndepFun (Prod.fst : Measure L × Measure L → Measure L) Prod.snd
      (ℓ₁.poissonLaw.prod ℓ₂.poissonLaw) := indepFun_prod measurable_id measurable_id
  exact map_eq_poissonLaw <|
    isPoissonRandomMeasure_of_laplaceFunctional measurable_add fun f hf ↦ by
    rw [hind.laplaceFunctional_add measurable_fst measurable_snd hf,
      (h1.identDistrib (isPoissonRandomMeasure_poissonLaw ℓ₁)).laplaceFunctional_eq hf,
      (h2.identDistrib (isPoissonRandomMeasure_poissonLaw ℓ₂)).laplaceFunctional_eq hf,
      Measure.laplaceFunctional_poissonLaw ℓ₁ hf, Measure.laplaceFunctional_poissonLaw ℓ₂ hf,
      ← ENNReal.coe_mul, ← ENNReal.expNeg_add, lintegral_add_measure]

end PoissonSuspension

end MeasureTheory

/-! ### Poisson integrability -/

namespace ProbabilityTheory

section IsPoissonIntegrable

variable {L L' : Type*} [MeasurableSpace L] [MeasurableSpace L'] {ℓ : Measure L} {f g : L → ℝ}

/-- A function `f : L → ℝ` is **Poisson integrable** with respect to `ℓ` if it is measurable
and $\int \min(|f(x)|^2, 1) \, d\ell(x) < \infty$. -/
def IsPoissonIntegrable (f : L → ℝ) (ℓ : Measure L) : Prop :=
  Measurable f ∧ ∫⁻ x, ENNReal.ofReal (min (|f x| ^ 2) 1) ∂ℓ < ⊤

/-- Definitional expansion of `IsPoissonIntegrable`. -/
lemma isPoissonIntegrable_def (f : L → ℝ) (ℓ : Measure L) :
    IsPoissonIntegrable f ℓ =
      (Measurable f ∧ ∫⁻ x, ENNReal.ofReal (min (|f x| ^ 2) 1) ∂ℓ < ⊤) := (rfl)

/-- Characterization of `IsPoissonIntegrable`. -/
@[simp, grind =]
theorem isPoissonIntegrable_iff {f : L → ℝ} {ℓ : Measure L} :
    IsPoissonIntegrable f ℓ ↔
      Measurable f ∧ ∫⁻ x, ENNReal.ofReal (min (|f x| ^ 2) 1) ∂ℓ < ⊤ := Iff.rfl

@[fun_prop]
theorem IsPoissonIntegrable.measurable (hf : IsPoissonIntegrable f ℓ) : Measurable f := hf.1

theorem IsPoissonIntegrable.lintegral_lt_top (hf : IsPoissonIntegrable f ℓ) :
    ∫⁻ x, ENNReal.ofReal (min (|f x| ^ 2) 1) ∂ℓ < ⊤ := hf.2

private lemma measurable_abs_fun {α : Type*} [MeasurableSpace α] {h : α → ℝ} (hh : Measurable h) :
    Measurable (fun x ↦ |h x|) := continuous_abs.measurable.comp hh

/-- A Poisson integrable function satisfies `Integrable (fun x ↦ min (|f x| ^ 2) 1) ℓ`. -/
theorem IsPoissonIntegrable.integrable_min_sq_one (hf : IsPoissonIntegrable f ℓ) :
    Integrable (fun x ↦ min (|f x| ^ 2) 1) ℓ := by
  refine ⟨(((measurable_abs_fun hf.measurable).pow_const 2).min
    measurable_const).aestronglyMeasurable, ?_⟩
  simpa only [HasFiniteIntegral, ← ofReal_norm, Real.norm_of_nonneg
    (le_min (sq_nonneg _) zero_le_one)] using hf.lintegral_lt_top

/-- Equivalence between `IsPoissonIntegrable` and measurability + `Integrable (min (|f|^2) 1)`. -/
theorem isPoissonIntegrable_iff_integrable :
    IsPoissonIntegrable f ℓ ↔ Measurable f ∧ Integrable (fun x ↦ min (|f x| ^ 2) 1) ℓ := by
  refine ⟨fun h ↦ ⟨h.measurable, h.integrable_min_sq_one⟩, fun ⟨hm, hint⟩ ↦ ⟨hm, ?_⟩⟩
  simpa only [HasFiniteIntegral, ← ofReal_norm,
    Real.norm_of_nonneg (le_min (sq_nonneg _) zero_le_one)] using hint.2

/-- The zero function is Poisson integrable for every intensity measure. -/
theorem isPoissonIntegrable_zero (ℓ : Measure L) : IsPoissonIntegrable (0 : L → ℝ) ℓ :=
  ⟨measurable_zero, by simp⟩

/-- Negation preserves Poisson integrability. -/
theorem IsPoissonIntegrable.neg (hf : IsPoissonIntegrable f ℓ) : IsPoissonIntegrable (-f) ℓ := by
  simpa [isPoissonIntegrable_iff, hf.measurable.neg] using hf.lintegral_lt_top

/-- Scalar multiplication preserves Poisson integrability. -/
theorem IsPoissonIntegrable.const_mul (hf : IsPoissonIntegrable f ℓ) (c : ℝ) :
    IsPoissonIntegrable (fun x ↦ c * f x) ℓ := by
  refine ⟨measurable_const.mul hf.measurable, ?_⟩
  have hle (x : L) : ENNReal.ofReal (min (|c * f x| ^ 2) 1) ≤
      ENNReal.ofReal (max (c ^ 2) 1) * ENNReal.ofReal (min (|f x| ^ 2) 1) := by
    rw [← ENNReal.ofReal_mul (le_max_of_le_right zero_le_one)]; refine ENNReal.ofReal_le_ofReal ?_
    rcases le_total |f x| 1 with hfx | hfx
    · have hmin : min (|f x| ^ 2) 1 = |f x| ^ 2 := min_eq_left (by nlinarith [abs_nonneg (f x)])
      rw [hmin, abs_mul, mul_pow, ← sq_abs c]
      exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
    · have hmin : min (|f x| ^ 2) 1 = 1 := min_eq_right (by nlinarith)
      rw [hmin, mul_one]; exact (min_le_right _ _).trans (le_max_right _ _)
  refine (lintegral_mono hle).trans_lt ?_
  rw [lintegral_const_mul _
    (((measurable_abs_fun hf.measurable).pow_const 2).min measurable_const).ennreal_ofReal]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.lintegral_lt_top

/-- Scalar action preserves Poisson integrability. -/
theorem IsPoissonIntegrable.smul (hf : IsPoissonIntegrable f ℓ) (c : ℝ) :
    IsPoissonIntegrable (c • f) ℓ := hf.const_mul c

/-- Addition preserves Poisson integrability. -/
theorem IsPoissonIntegrable.add (hf : IsPoissonIntegrable f ℓ) (hg : IsPoissonIntegrable g ℓ) :
    IsPoissonIntegrable (f + g) ℓ := by
  refine ⟨hf.measurable.add hg.measurable, ?_⟩
  have hle (x : L) : ENNReal.ofReal (min (|f x + g x| ^ 2) 1) ≤
      2 * ENNReal.ofReal (min (|f x| ^ 2) 1) + 2 * ENNReal.ofReal (min (|g x| ^ 2) 1) := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul zero_le_two,
      ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rcases lt_or_ge 1 |f x| with hfx | hfx
    · rw [min_eq_right (by nlinarith : (1 : ℝ) ≤ |f x| ^ 2)]
      exact (min_le_right _ _).trans (by linarith [le_min (sq_nonneg |g x|) zero_le_one])
    · rcases lt_or_ge 1 |g x| with hgx | hgx
      · rw [min_eq_right (by nlinarith : (1 : ℝ) ≤ |g x| ^ 2)]
        exact (min_le_right _ _).trans (by linarith [le_min (sq_nonneg |f x|) zero_le_one])
      · rw [min_eq_left (by nlinarith [abs_nonneg (f x)] : |f x| ^ 2 ≤ 1),
          min_eq_left (by nlinarith [abs_nonneg (g x)] : |g x| ^ 2 ≤ 1)]
        exact (min_le_left _ _).trans (by
          nlinarith [abs_add_le (f x) (g x), sq_nonneg (|f x| - |g x|),
            abs_nonneg (f x + g x), abs_nonneg (f x), abs_nonneg (g x)])
  have hm {h : L → ℝ} (hh : Measurable h) :
      Measurable fun x ↦ ENNReal.ofReal (min (|h x| ^ 2) 1) :=
    (((measurable_abs_fun hh).pow_const 2).min measurable_const).ennreal_ofReal
  refine (lintegral_mono hle).trans_lt ?_
  rw [lintegral_add_left ((hm hf.measurable).const_mul 2),
    lintegral_const_mul _ (hm hf.measurable), lintegral_const_mul _ (hm hg.measurable)]
  exact ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top (by simp) hf.lintegral_lt_top,
    ENNReal.mul_lt_top (by simp) hg.lintegral_lt_top⟩

/-- Subtraction preserves Poisson integrability. -/
theorem IsPoissonIntegrable.sub (hf : IsPoissonIntegrable f ℓ) (hg : IsPoissonIntegrable g ℓ) :
    IsPoissonIntegrable (f - g) ℓ := by simpa [sub_eq_add_neg] using hf.add hg.neg

/-- Composition with a measure-preserving map preserves Poisson integrability. -/
theorem IsPoissonIntegrable.comp_measurePreserving {ℓ' : Measure L'} {g' : L' → ℝ} {T : L → L'}
    (hf : IsPoissonIntegrable g' ℓ') (hT : MeasurePreserving T ℓ ℓ') :
    IsPoissonIntegrable (g' ∘ T) ℓ := by
  refine ⟨hf.measurable.comp hT.measurable, ?_⟩
  simpa only [Function.comp_apply] using (hT.lintegral_comp
    ((((measurable_abs_fun hf.measurable).pow_const 2).min
      measurable_const).ennreal_ofReal)).trans_lt hf.lintegral_lt_top

/-- Restricting the intensity measure preserves Poisson integrability. -/
theorem IsPoissonIntegrable.restrict (hf : IsPoissonIntegrable f ℓ) (A : Set L) :
    IsPoissonIntegrable f (ℓ.restrict A) :=
  ⟨hf.measurable, (lintegral_mono' Measure.restrict_le_self le_rfl).trans_lt hf.lintegral_lt_top⟩

/-- Every measurable function is Poisson integrable with respect to a finite measure. -/
theorem isPoissonIntegrable_of_isFiniteMeasure [IsFiniteMeasure ℓ] {f : L → ℝ}
    (hf : Measurable f) : IsPoissonIntegrable f ℓ := by
  refine ⟨hf, (lintegral_mono fun _ ↦ ENNReal.ofReal_le_one.mpr (min_le_right _ _)).trans_lt ?_⟩
  simp [measure_lt_top]

/-- Indicator of a measurable set of finite intensity is Poisson integrable. -/
theorem isPoissonIntegrable_indicator_one {A : Set L} (hA : MeasurableSet A) (hℓA : ℓ A < ⊤) :
    IsPoissonIntegrable (A.indicator 1) ℓ := by
  refine ⟨measurable_const.indicator hA, ?_⟩
  rw [show (fun x ↦ ENNReal.ofReal (min (|A.indicator (1 : L → ℝ) x| ^ 2) 1)) = A.indicator 1 by
      ext x; by_cases hx : x ∈ A <;> simp [hx], lintegral_indicator_one hA]; exact hℓA

/-- For any `ε > 0`, a Poisson integrable function exceeds `ε` in absolute value only on a set
of finite `ℓ`-measure. -/
theorem IsPoissonIntegrable.measure_abs_gt_lt_top (hf : IsPoissonIntegrable f ℓ) {ε : ℝ}
    (hε : 0 < ε) : ℓ {x | ε < |f x|} < ⊤ := by
  let c : ℝ≥0∞ := ENNReal.ofReal (min (ε ^ 2) 1)
  have hc0 : c ≠ 0 := (ENNReal.ofReal_pos.mpr (lt_min (sq_pos_of_pos hε) zero_lt_one)).ne'
  have hA : MeasurableSet {x | ε < |f x|} :=
    measurableSet_lt measurable_const (measurable_abs_fun hf.measurable)
  have hle : c * ℓ {x | ε < |f x|} ≤ ∫⁻ x, ENNReal.ofReal (min (|f x| ^ 2) 1) ∂ℓ := by
    rw [← lintegral_indicator_const hA]; refine lintegral_mono fun x ↦ ?_
    by_cases hx : ε < |f x|
    · simp only [Set.mem_ofPred_eq, hx, indicator_of_mem, c]
      exact ENNReal.ofReal_le_ofReal (min_le_min_right 1 (by nlinarith))
    · simp [hx]
  refine lt_top_iff_ne_top.mpr fun htop ↦ ?_
  rw [htop, ENNReal.mul_top hc0] at hle; exact hf.lintegral_lt_top.not_ge hle

/-- The truncated small-jump part `{y | |f y| ≤ 1}.indicator f` is square-integrable under `ℓ`. -/
theorem IsPoissonIntegrable.integrable_sq_indicator_abs_le_one (hf : IsPoissonIntegrable f ℓ) :
    Integrable (fun x ↦ ({y | |f y| ≤ 1}.indicator f x) ^ 2) ℓ := by
  have hS : MeasurableSet {y | |f y| ≤ 1} :=
    measurableSet_le (measurable_abs_fun hf.measurable) measurable_const
  refine hf.integrable_min_sq_one.mono'
    ((hf.measurable.indicator hS).pow_const 2).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  by_cases hx : |f x| ≤ 1
  · rw [indicator_of_mem hx, min_eq_left (by nlinarith [abs_nonneg (f x)]), sq_abs]
  · simp [hx, le_min (sq_nonneg _) zero_le_one]

/-- For `ε > 0`, `{y | ε < |f y| ∧ |f y| ≤ 1}.indicator f` is `ℓ`-integrable. -/
theorem IsPoissonIntegrable.integrable_indicator_abs_gt_le_one (hf : IsPoissonIntegrable f ℓ)
    {ε : ℝ} (hε : 0 < ε) :
    Integrable ({y | ε < |f y| ∧ |f y| ≤ 1}.indicator f) ℓ := by
  have hS : MeasurableSet {y | ε < |f y| ∧ |f y| ≤ 1} :=
    (measurableSet_lt measurable_const (measurable_abs_fun hf.measurable)).inter
      (measurableSet_le (measurable_abs_fun hf.measurable) measurable_const)
  have hfin : ℓ {y | ε < |f y| ∧ |f y| ≤ 1} < ⊤ :=
    (measure_mono (Set.ofPred_subset_ofPred.mpr fun _ h ↦ h.1)).trans_lt
      (hf.measure_abs_gt_lt_top hε)
  refine IntegrableOn.integrable_indicator ?_ hS
  have : IsFiniteMeasure (ℓ.restrict {y | ε < |f y| ∧ |f y| ≤ 1}) :=
    isFiniteMeasure_restrict.mpr hfin.ne
  exact Integrable.of_mem_Icc (-1) 1 hf.measurable.aemeasurable
    ((ae_restrict_iff' hS).mpr (ae_of_all _ fun _ hx ↦ abs_le.mp hx.2))

end IsPoissonIntegrable

/-! ### Construction of the Poisson stochastic integral `poissonIntegral` -/

section Construction

variable {L : Type*} [MeasurableSpace L]

/-- Strictly Giry-measurable real set integral on `{μ | μ B < ⊤}`, vanishing outside it. -/
private def truncSetIntegral (B : Set L) (f : L → ℝ) (θ : Measure L) : ℝ :=
  ({μ : Measure L | μ B < ⊤}.indicator
    (fun μ ↦ ∫⁻ x in B, ENNReal.ofReal (max (f x) 0) ∂μ) θ).toReal -
  ({μ : Measure L | μ B < ⊤}.indicator
    (fun μ ↦ ∫⁻ x in B, ENNReal.ofReal (max (-f x) 0) ∂μ) θ).toReal

private lemma measurable_truncSetIntegral {B : Set L} (hB : MeasurableSet B) {f : L → ℝ}
    (hf : Measurable f) : Measurable (truncSetIntegral B f) := by
  have hm {g : L → ℝ≥0∞} (hg : Measurable g) : Measurable fun θ : Measure L ↦
      ({μ : Measure L | μ B < ⊤}.indicator (fun μ ↦ ∫⁻ x in B, g x ∂μ) θ).toReal := by
    simp_rw [← lintegral_indicator hB]
    exact ((Measure.measurable_lintegral (hg.indicator hB)).indicator
      (measurableSet_lt (Measure.measurable_coe hB) measurable_const)).ennreal_toReal
  exact (hm (hf.max measurable_const).ennreal_ofReal).sub
    (hm (hf.neg.max measurable_const).ennreal_ofReal)

private lemma truncSetIntegral_eq_setIntegral {B : Set L} {f : L → ℝ} (hf : Measurable f)
    {θ : Measure L} (hθ : θ B < ⊤) (hint : IntegrableOn f B θ) :
    truncSetIntegral B f θ = ∫ x in B, f x ∂θ := by
  have h1 : (∫⁻ x in B, ENNReal.ofReal (max (f x) 0) ∂θ).toReal = ∫ x in B, max (f x) 0 ∂θ :=
    (integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ le_max_right _ _)
      (hf.max measurable_const).aestronglyMeasurable).symm
  have h2 : (∫⁻ x in B, ENNReal.ofReal (max (-f x) 0) ∂θ).toReal = ∫ x in B, max (-f x) 0 ∂θ :=
    (integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ le_max_right _ _)
      (hf.neg.max measurable_const).aestronglyMeasurable).symm
  simp only [truncSetIntegral, Set.mem_ofPred_eq, hθ, Set.indicator_of_mem, h1, h2]
  rw [← integral_sub hint.pos_part hint.neg_part]
  exact integral_congr_ae (ae_of_all _ fun x ↦ max_zero_sub_max_neg_zero_eq_self (f x))

private lemma truncSetIntegral_eq_zero_of_measure_eq_zero {B : Set L} {f : L → ℝ} {θ : Measure L}
    (hθ : θ B = 0) : truncSetIntegral B f θ = 0 := by
  simp [truncSetIntegral, show θ B < ⊤ by simp [hθ], Measure.restrict_eq_zero.mpr hθ]

private lemma truncSetIntegral_univ_sum_dirac {g : L → ℝ} (hg : Measurable g) (n : ℕ) (x : ℕ → L) :
    truncSetIntegral Set.univ g (∑ i ∈ Finset.range n, Measure.dirac (x i)) =
      ∑ i ∈ Finset.range n, g (x i) := by
  have hd (y : L) : Integrable g (Measure.dirac y) := ⟨hg.aestronglyMeasurable, by
    rw [HasFiniteIntegral, lintegral_dirac' y hg.eNorm]; exact eNorm_lt_top⟩
  rw [truncSetIntegral_eq_setIntegral hg (by simp)
      (integrableOn_univ.mpr (integrable_finsetSum_measure.mpr fun i _ ↦ hd (x i))),
    setIntegral_univ, integral_finsetSum_measure fun i _ ↦ hd (x i)]
  simp [integral_dirac' _ _ hg.stronglyMeasurable]

private lemma measurable_sum_dirac :
    Measurable fun p : ℕ × (ℕ → L) ↦ ∑ i ∈ Finset.range p.1, Measure.dirac (p.2 i) :=
  measurable_from_prod_countable_right fun n ↦ Finset.measurable_sum (Finset.range n)
    fun i _ ↦ Measure.measurable_dirac.comp (measurable_pi_apply i)

private lemma finitePoissonLaw_map_sum_dirac (μ : Measure L) [IsFiniteMeasure μ] [NeZero μ] :
    μ.poissonLaw = ((poissonMeasure (μ Set.univ).toNNReal).prod
        (Measure.infinitePi fun _ : ℕ ↦ (μ Set.univ)⁻¹ • μ)).map
      (fun p : ℕ × (ℕ → L) ↦ ∑ i ∈ Finset.range p.1, Measure.dirac (p.2 i)) := by
  rw [Measure.poissonLaw_eq_finitePoissonLawOf, Measure.finitePoissonLawOf_def]
  exact finitePoissonLaw_eq_map_prod_infinitePi _ _

private lemma smul_toNNReal_inv_univ (μ : Measure L) [IsFiniteMeasure μ] [NeZero μ] :
    (((μ Set.univ).toNNReal : ℝ≥0∞)) • ((μ Set.univ)⁻¹ • μ) = μ := by
  simp [ENNReal.coe_toNNReal (measure_ne_top μ Set.univ), smul_smul,
    ENNReal.mul_inv_cancel (NeZero.ne (μ Set.univ)) (measure_ne_top μ Set.univ)]

private lemma measurable_restrict_set {s : Set L} (hs : MeasurableSet s) :
    Measurable fun θ : Measure L ↦ θ.restrict s :=
  Measure.measurable_measure.mpr fun A hA ↦ by
    simpa only [Measure.restrict_apply hA] using Measure.measurable_coe (hA.inter hs)

private lemma ae_integrableOn_of_measure_lt_top (ℓ : Measure L) [SigmaFinite ℓ]
    {B : Set L} (hB : MeasurableSet B) (hℓB : ℓ B < ⊤) {f : L → ℝ} (hf : Measurable f) :
    ∀ᵐ θ ∂ℓ.poissonLaw, θ B < ⊤ ∧ IntegrableOn f B θ := by
  let E : ℕ → Set L := fun k ↦ B ∩ {x | (k : ℝ) ≤ |f x|}
  have hEm (k : ℕ) : MeasurableSet (E k) :=
    hB.inter (measurableSet_le measurable_const (measurable_abs_fun hf))
  have hE_anti : Antitone E := fun _ _ hij _ hx ↦
    ⟨hx.1, (Nat.cast_le.mpr hij).trans (show (_ : ℝ) ≤ |f _| from hx.2)⟩
  have hE_empty : (⋂ k : ℕ, E k) = ∅ := Set.eq_empty_of_forall_notMem fun x hx ↦
    let ⟨k, hk⟩ := exists_nat_gt |f x|; hk.not_ge (Set.mem_iInter.mp hx k).2
  have hprm := isPoissonRandomMeasure_poissonLaw ℓ
  filter_upwards [hprm.ae_lt_top hB hℓB, ae_all_iff.mpr fun k ↦
      hprm.ae_exists_eq_natCast (hEm k) ((measure_mono Set.inter_subset_left).trans_lt hℓB)]
    with θ hθB hθE
  dsimp only [id_eq] at hθB hθE
  have htend : Tendsto (fun k ↦ θ (E k)) atTop (𝓝 0) := by
    simpa [hE_empty, Function.comp_def] using tendsto_measure_iInter_atTop
      (fun k ↦ (hEm k).nullMeasurableSet) hE_anti
      ⟨0, ((measure_mono Set.inter_subset_left).trans_lt hθB).ne⟩
  obtain ⟨K, hK⟩ := eventually_atTop.mp (htend.eventually (Iio_mem_nhds zero_lt_one))
  obtain ⟨n, hn⟩ := hθE K
  have hEK0 : θ (E K) = 0 := by
    have hn0 : n = 0 := Nat.lt_one_iff.mp (by exact_mod_cast (hn ▸ hK K le_rfl : (n : ℝ≥0∞) < 1))
    simp [hn, hn0]
  let B' : Set L := B ∩ {x | |f x| < (K : ℝ)}
  have : IsFiniteMeasure (θ.restrict B') :=
    isFiniteMeasure_restrict.mpr ((measure_mono Set.inter_subset_left).trans_lt hθB).ne
  have hiB' : IntegrableOn f B' θ := Integrable.of_mem_Icc (-(K : ℝ)) K hf.aemeasurable
    ((ae_restrict_iff' (hB.inter (measurableSet_lt (measurable_abs_fun hf) measurable_const))).mpr
      (ae_of_all _ fun _ hx ↦ abs_le.mp hx.2.le))
  have hiEK : IntegrableOn f (E K) θ := by
    rw [IntegrableOn, Measure.restrict_eq_zero.mpr hEK0]; exact integrable_zero_measure
  exact ⟨hθB, (hiB'.union hiEK).mono_set fun x hx ↦
    (lt_or_ge |f x| K).imp (fun h ↦ ⟨hx, h⟩) (fun h ↦ ⟨hx, h⟩)⟩

private def compTruncInt (ℓ : Measure L) (B : Set L) (f : L → ℝ) (θ : Measure L) : ℝ :=
  truncSetIntegral B f θ - ∫ x in B, f x ∂ℓ

private lemma measurable_compTruncInt (ℓ : Measure L) {B : Set L} (hB : MeasurableSet B)
    {f : L → ℝ} (hf : Measurable f) : Measurable (compTruncInt ℓ B f) :=
  (measurable_truncSetIntegral hB hf).sub measurable_const

private lemma integrable_sq_truncSetIntegral_univ_sub (μ : Measure L) [IsFiniteMeasure μ]
    {g : L → ℝ} (hg : Measurable g) {C : ℝ} (hgb : ∀ x, |g x| ≤ C) :
    Integrable (fun ν ↦ (truncSetIntegral Set.univ g ν - ∫ x, g x ∂μ) ^ 2) μ.poissonLaw ∧
      ∫ ν, (truncSetIntegral Set.univ g ν - ∫ x, g x ∂μ) ^ 2 ∂μ.poissonLaw =
        ∫ x, g x ^ 2 ∂μ := by
  let H : Measure L → ℝ := fun ν ↦ (truncSetIntegral Set.univ g ν - ∫ x, g x ∂μ) ^ 2
  have hHm : Measurable H :=
    ((measurable_truncSetIntegral MeasurableSet.univ hg).sub measurable_const).pow_const 2
  by_cases hμ : μ = 0
  · subst μ; simp only [Measure.poissonLaw_zero]
    refine ⟨⟨hHm.aestronglyMeasurable, by
      rw [HasFiniteIntegral, lintegral_dirac' 0 hHm.eNorm]; exact eNorm_lt_top⟩, ?_⟩
    rw [integral_dirac' _ 0 hHm.stronglyMeasurable]
    simp [H, truncSetIntegral_eq_zero_of_measure_eq_zero (θ := 0) rfl]
  · let : NeZero μ := ⟨hμ⟩; let r : ℝ≥0 := (μ Set.univ).toNNReal
    let Q : Measure L := (μ Set.univ)⁻¹ • μ; let PQ := Measure.infinitePi fun _ : ℕ ↦ Q
    let Φ : ℕ × (ℕ → L) → Measure L := fun p ↦ ∑ i ∈ Finset.range p.1, Measure.dirac (p.2 i)
    have hlaw : μ.poissonLaw = ((poissonMeasure r).prod PQ).map Φ :=
      finitePoissonLaw_map_sum_dirac μ
    let m : ℝ := ∫ y, g y ∂Q
    have hm_μ : ∫ x, g x ∂μ = (r : ℝ) * m := by
      rw [← smul_toNNReal_inv_univ μ, integral_smul_measure]; simp [r, Q, m, ENNReal.toReal]
    have hsq_μ : ∫ x, g x ^ 2 ∂μ = (r : ℝ) * ∫ y, g y ^ 2 ∂Q := by
      rw [← smul_toNNReal_inv_univ μ, integral_smul_measure]; simp [r, Q, ENNReal.toReal]
    have hH_eval (n : ℕ) (x : ℕ → L) :
        H (Φ (n, x)) = (∑ i ∈ Finset.range n, g (x i) - (r : ℝ) * m) ^ 2 := by
      simp [H, Φ, truncSetIntegral_univ_sum_dirac hg n x, hm_μ]
    have h1_int : Integrable (fun n : ℕ ↦ (n : ℝ)) (poissonMeasure r) := by
      simpa using integrable_natCast_rpow_poissonMeasure r 1
    have h2_int : Integrable (fun n : ℕ ↦ (n : ℝ) ^ 2) (poissonMeasure r) := by
      simpa [Real.rpow_two] using integrable_natCast_rpow_poissonMeasure r 2
    have hHP_int : Integrable (fun p ↦ H (Φ p)) ((poissonMeasure r).prod PQ) := by
      refine (((h2_int.const_mul (2 * C ^ 2)).add (integrable_const
          (2 * ((r : ℝ) * m) ^ 2))).comp_fst PQ).mono'
        (hHm.comp measurable_sum_dirac).aestronglyMeasurable (ae_of_all _ fun ⟨n, x⟩ ↦ ?_)
      rw [hH_eval, Real.norm_of_nonneg (sq_nonneg _)]; simp only [Pi.add_apply]
      have hs : |∑ i ∈ Finset.range n, g (x i)| ≤ (n : ℝ) * C :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          ((Finset.sum_le_sum fun i _ ↦ hgb (x i)).trans (by simp))
      have hsq : (∑ i ∈ Finset.range n, g (x i)) ^ 2 ≤ C ^ 2 * (n : ℝ) ^ 2 := by
        simpa [sq_abs, mul_pow, mul_comm] using pow_le_pow_left₀ (abs_nonneg _) hs 2
      nlinarith [sq_nonneg (∑ i ∈ Finset.range n, g (x i) + (r : ℝ) * m)]
    refine ⟨hlaw ▸ (integrable_map_measure hHm.aestronglyMeasurable
      measurable_sum_dirac.aemeasurable).mpr hHP_int, ?_⟩
    rw [hlaw, integral_map measurable_sum_dirac.aemeasurable hHm.aestronglyMeasurable,
      integral_prod _ hHP_int]
    have hgm : MemLp g 2 Q := MemLp.of_bound hg.aestronglyMeasurable C
      (ae_of_all _ fun y ↦ by simpa [Real.norm_eq_abs] using hgb y)
    have hXm (i : ℕ) : MemLp (fun x : ℕ → L ↦ g (x i)) 2 PQ := MemLp.of_bound
      (hg.comp (measurable_pi_apply i)).aestronglyMeasurable C
      (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using hgb (x i))
    have hinner (n : ℕ) : ∫ x : ℕ → L, H (Φ (n, x)) ∂PQ =
        (n : ℝ) * Var[g; Q] + ((n : ℝ) - (r : ℝ)) ^ 2 * m ^ 2 := by
      let S : (ℕ → L) → ℝ := ∑ i ∈ Finset.range n, fun x : ℕ → L ↦ g (x i)
      have hSm : MemLp S 2 PQ := memLp_finsetSum' _ fun i _ ↦ hXm i
      have hSe (x : ℕ → L) : S x = ∑ i ∈ Finset.range n, g (x i) := Finset.sum_apply x _ _
      have hS_mean : ∫ x, S x ∂PQ = (n : ℝ) * m := by
        simp_rw [hSe]; rw [integral_finsetSum _ fun i _ ↦ (hXm i).integrable one_le_two]
        simp [show ∀ i : ℕ, ∫ x : ℕ → L, g (x i) ∂PQ = m from fun i ↦ by
          rw [show m = ∫ y, g y ∂Q from rfl,
            ← (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ Q) i).map_eq,
            integral_map (measurable_pi_apply i).aemeasurable hg.aestronglyMeasurable]]
      have hS_var : Var[S; PQ] = (n : ℝ) * Var[g; Q] := by
        rw [IndepFun.variance_sum (fun i _ ↦ hXm i)
          (fun i _ j _ hij ↦ (iIndepFun_infinitePi (fun _ : ℕ ↦ hg)).indepFun hij)]
        simp [show ∀ i : ℕ, Var[fun x : ℕ → L ↦ g (x i); PQ] = Var[g; Q] from fun i ↦ by
          rw [← (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ Q) i).map_eq,
            variance_map hg.aemeasurable (measurable_pi_apply i).aemeasurable]; rfl]
      have hv := variance_eq_sub (hSm.sub (memLp_const ((r : ℝ) * m)))
      rw [show (S - fun _ ↦ (r : ℝ) * m) = fun x ↦ S x - (r : ℝ) * m from rfl,
        variance_sub_const hSm.aestronglyMeasurable, integral_sub (hSm.integrable one_le_two)
          (integrable_const _), integral_const, probReal_univ, one_smul, hS_mean, hS_var] at hv
      simp_rw [hH_eval, ← hSe]; linear_combination -hv
    have hvar : ∫ n : ℕ, ((n : ℝ) - (r : ℝ)) ^ 2 ∂poissonMeasure r = (r : ℝ) := by
      have hv := variance_eq_integral (X := fun n : ℕ ↦ (n : ℝ)) (μ := poissonMeasure r)
        (by fun_prop)
      rw [variance_natCast_poissonMeasure, integral_natCast_poissonMeasure] at hv; exact hv.symm
    simp_rw [hinner]
    rw [integral_add (h1_int.mul_const _) ((((h2_int.sub (h1_int.const_mul (2 * (r : ℝ)))).add
        (integrable_const ((r : ℝ) ^ 2))).congr (ae_of_all _ fun n ↦ by
          dsimp only [Pi.add_apply, Pi.sub_apply]; ring)).mul_const _),
      integral_mul_const, integral_mul_const, integral_natCast_poissonMeasure, hvar,
      variance_eq_sub hgm, hsq_μ]
    simp only [Pi.pow_apply, m]; ring

private lemma integrable_sq_compTruncInt_sub (ℓ : Measure L) [SigmaFinite ℓ]
    {B₁ B₂ : Set L} (hB₁ : MeasurableSet B₁) (hB₂ : MeasurableSet B₂)
    (hℓ₁ : ℓ B₁ < ⊤) (hℓ₂ : ℓ B₂ < ⊤) {f : L → ℝ} (hf : Measurable f)
    (hbd₁ : ∀ x ∈ B₁, |f x| ≤ 1) (hbd₂ : ∀ x ∈ B₂, |f x| ≤ 1) :
    Integrable (fun θ ↦ (compTruncInt ℓ B₂ f θ - compTruncInt ℓ B₁ f θ) ^ 2) ℓ.poissonLaw ∧
      ∫ θ, (compTruncInt ℓ B₂ f θ - compTruncInt ℓ B₁ f θ) ^ 2 ∂ℓ.poissonLaw =
        ∫ x, (B₂.indicator f x - B₁.indicator f x) ^ 2 ∂ℓ := by
  let U : Set L := B₁ ∪ B₂; have hU : MeasurableSet U := hB₁.union hB₂
  have hℓU : ℓ U < ⊤ := (measure_union_le B₁ B₂).trans_lt (ENNReal.add_lt_top.mpr ⟨hℓ₁, hℓ₂⟩)
  let μ : Measure L := ℓ.restrict U; have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hℓU.ne
  let g : L → ℝ := fun x ↦ B₂.indicator f x - B₁.indicator f x
  have hg_m : Measurable g := (hf.indicator hB₂).sub (hf.indicator hB₁)
  have hbi_le {B : Set L} (hbd : ∀ y ∈ B, |f y| ≤ 1) (x : L) : |B.indicator f x| ≤ 1 := by
    by_cases hx : x ∈ B <;> [simpa [hx] using hbd x hx; simp [hx]]
  have hgb (x : L) : |g x| ≤ 2 := (abs_sub _ _).trans (by linarith [hbi_le hbd₂ x, hbi_le hbd₁ x])
  have hint_res {ν : Measure L} (hνU : ν U < ⊤) :
      (∫ x in B₂, f x ∂ν) - (∫ x in B₁, f x ∂ν) = ∫ x, g x ∂(ν.restrict U) := by
    have : IsFiniteMeasure (ν.restrict U) := isFiniteMeasure_restrict.mpr hνU.ne
    have hbi {B : Set L} (hB : MeasurableSet B) (hsub : B ⊆ U) (hbd : ∀ x ∈ B, |f x| ≤ 1) :
        Integrable (B.indicator f) (ν.restrict U) ∧
          ∫ x in B, f x ∂ν = ∫ x, B.indicator f x ∂(ν.restrict U) :=
      ⟨Integrable.of_bound (hf.indicator hB).aestronglyMeasurable 1 (ae_of_all _ fun x ↦ by
        simpa [Real.norm_eq_abs] using hbi_le hbd x),
        by rw [integral_indicator hB, Measure.restrict_restrict hB, Set.inter_eq_left.mpr hsub]⟩
    have h1 := hbi hB₁ Set.subset_union_left hbd₁; have h2 := hbi hB₂ Set.subset_union_right hbd₂
    rw [h1.2, h2.2, ← integral_sub h2.1 h1.1]
  have hae : (fun θ ↦ (compTruncInt ℓ B₂ f θ - compTruncInt ℓ B₁ f θ) ^ 2) =ᵐ[ℓ.poissonLaw]
      fun θ ↦ (truncSetIntegral Set.univ g (θ.restrict U) - ∫ x, g x ∂μ) ^ 2 := by
    filter_upwards [(isPoissonRandomMeasure_poissonLaw ℓ).ae_lt_top hU hℓU] with θ hθU
    dsimp only [id_eq] at hθU
    have : IsFiniteMeasure (θ.restrict U) := isFiniteMeasure_restrict.mpr hθU.ne
    have htr_i {B : Set L} (hB : MeasurableSet B) (hsub : B ⊆ U) (hbd : ∀ x ∈ B, |f x| ≤ 1) :
        truncSetIntegral B f θ = ∫ x in B, f x ∂θ := by
      have hθB : θ B < ⊤ := (measure_mono hsub).trans_lt hθU
      have : IsFiniteMeasure (θ.restrict B) := isFiniteMeasure_restrict.mpr hθB.ne
      exact truncSetIntegral_eq_setIntegral hf hθB (Integrable.of_mem_Icc (-1) 1 hf.aemeasurable
        ((ae_restrict_iff' hB).mpr (ae_of_all _ fun x hx ↦ abs_le.mp (hbd x hx))))
    dsimp only [compTruncInt]
    rw [htr_i hB₁ Set.subset_union_left hbd₁, htr_i hB₂ Set.subset_union_right hbd₂,
      sub_sub_sub_comm, hint_res hθU, hint_res hℓU,
      truncSetIntegral_eq_setIntegral hg_m (by simpa [Measure.restrict_apply_univ] using hθU)
        (integrableOn_univ.mpr (Integrable.of_bound hg_m.aestronglyMeasurable 2
          (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using hgb x))), setIntegral_univ]
  let H : Measure L → ℝ := fun ν ↦ (truncSetIntegral Set.univ g ν - ∫ x, g x ∂μ) ^ 2
  have hHm : Measurable H :=
    ((measurable_truncSetIntegral MeasurableSet.univ hg_m).sub measurable_const).pow_const 2
  have hrm := measurable_restrict_set hU; have hmap := Measure.poissonLaw_map_restrict ℓ hU
  have hmain := integrable_sq_truncSetIntegral_univ_sub μ hg_m hgb
  have hsq_eq : ∫ x, g x ^ 2 ∂μ = ∫ x, g x ^ 2 ∂ℓ := by
    rw [← integral_indicator hU]; refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    by_cases hx : x ∈ U <;> simp [hx, g, show x ∉ U → x ∉ B₁ from fun h h1 ↦ h (Or.inl h1),
      show x ∉ U → x ∉ B₂ from fun h h2 ↦ h (Or.inr h2)]
  refine ⟨((integrable_map_measure hHm.aestronglyMeasurable hrm.aemeasurable).mp
      (hmap.symm ▸ hmain.1)).congr hae.symm, ?_⟩
  rw [integral_congr_ae hae,
    ← integral_map hrm.aemeasurable hHm.aestronglyMeasurable, hmap, hmain.2, hsq_eq]

private lemma eLpNorm_sq_compTruncInt_sub (ℓ : Measure L) [SigmaFinite ℓ]
    {B₁ B₂ : Set L} (hB₁ : MeasurableSet B₁) (hB₂ : MeasurableSet B₂)
    (hℓ₁ : ℓ B₁ < ⊤) (hℓ₂ : ℓ B₂ < ⊤) {f : L → ℝ} (hf : Measurable f)
    (hbd₁ : ∀ x ∈ B₁, |f x| ≤ 1) (hbd₂ : ∀ x ∈ B₂, |f x| ≤ 1) :
    eLpNorm (compTruncInt ℓ B₂ f - compTruncInt ℓ B₁ f) 2 ℓ.poissonLaw ^ 2 =
      ENNReal.ofReal (∫ x, (B₂.indicator f x - B₁.indicator f x) ^ 2 ∂ℓ) := by
  have hint := integrable_sq_compTruncInt_sub ℓ hB₁ hB₂ hℓ₁ hℓ₂ hf hbd₁ hbd₂
  have hm : AEStronglyMeasurable (compTruncInt ℓ B₂ f - compTruncInt ℓ B₁ f) ℓ.poissonLaw :=
    ((measurable_compTruncInt ℓ hB₂ hf).sub (measurable_compTruncInt ℓ hB₁ hf)).aestronglyMeasurable
  rw [show (eLpNorm (compTruncInt ℓ B₂ f - compTruncInt ℓ B₁ f) 2 ℓ.poissonLaw) ^ 2 =
      eLpNorm (compTruncInt ℓ B₂ f - compTruncInt ℓ B₁ f) 2 ℓ.poissonLaw ^ (2 : ℝ) by norm_cast,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hm,
    ENNReal.toReal_ofNat, ← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num), ENNReal.rpow_one]
  have heq (θ : Measure L) : ‖(compTruncInt ℓ B₂ f - compTruncInt ℓ B₁ f) θ‖ₑ ^ (2 : ℝ) =
      ENNReal.ofReal ((compTruncInt ℓ B₂ f θ - compTruncInt ℓ B₁ f θ) ^ 2) := by
    rw [Real.eNorm_eq_ofReal_abs, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
      ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]; rfl
  simp_rw [heq]
  rw [← ofReal_integral_eq_lintegral_ofReal hint.1 (ae_of_all _ fun _ ↦ sq_nonneg _), hint.2]

private def smallSet (f : L → ℝ) (n : ℕ) : Set L :=
  {x : L | (2 : ℝ)⁻¹ ^ n < |f x| ∧ |f x| ≤ 1}

private lemma measurableSet_smallSet {f : L → ℝ} (hf : Measurable f) (n : ℕ) :
    MeasurableSet (smallSet f n) :=
  (measurableSet_lt measurable_const (measurable_abs_fun hf)).inter
    (measurableSet_le (measurable_abs_fun hf) measurable_const)

private lemma smallSet_lt_top {ℓ : Measure L} {f : L → ℝ} (hf : IsPoissonIntegrable f ℓ)
    (n : ℕ) : ℓ (smallSet f n) < ⊤ :=
  (measure_mono (Set.ofPred_subset_ofPred.mpr fun _ h ↦ h.1)).trans_lt
    (hf.measure_abs_gt_lt_top (pow_pos (by norm_num) n))

private lemma pow_half_tendsto_zero : Tendsto (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ n) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)

private lemma smallJump_cauchy (ℓ : Measure L) [SigmaFinite ℓ] {f : L → ℝ}
    (hf : IsPoissonIntegrable f ℓ) :
    ∃ B : ℕ → ℝ≥0∞, Tendsto B atTop (𝓝 0) ∧ ∀ N n m, N ≤ n → N ≤ m →
      eLpNorm (compTruncInt ℓ (smallSet f n) f - compTruncInt ℓ (smallSet f m) f) 2
        ℓ.poissonLaw ≤ B N := by
  let g : L → ℝ := fun x ↦ ({y | |f y| ≤ 1}.indicator f x) ^ 2
  have hg_int : Integrable g ℓ := hf.integrable_sq_indicator_abs_le_one
  let h : ℕ → L → ℝ := fun N x ↦ {y | |f y| ≤ (2 : ℝ)⁻¹ ^ N}.indicator g x
  have hSm : MeasurableSet {y | |f y| ≤ 1} :=
    measurableSet_le (measurable_abs_fun hf.measurable) measurable_const
  have hh_tend : Tendsto (fun N ↦ ∫ x, h N x ∂ℓ) atTop (𝓝 0) := by
    simpa using tendsto_integral_of_dominated_convergence (f := 0) g
      (fun N ↦ (((hf.measurable.indicator hSm).pow_const 2).indicator
        (measurableSet_le (measurable_abs_fun hf.measurable)
          measurable_const)).aestronglyMeasurable)
      hg_int (fun N ↦ ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (indicator_nonneg (fun _ _ ↦ sq_nonneg _) _)]
        exact indicator_le_self' (fun _ _ ↦ sq_nonneg _) _)
      (ae_of_all _ fun x ↦ by
        by_cases hfx : f x = 0
        · simp [hfx]
        · exact tendsto_const_nhds.congr' ((pow_half_tendsto_zero.eventually
            (Iio_mem_nhds (abs_pos.mpr hfx))).mono fun N hN ↦ by
              dsimp only [Pi.zero_apply, h]; rw [Set.indicator_of_notMem (not_le.mpr hN)]))
  let B : ℕ → ℝ≥0∞ := fun N ↦ ENNReal.ofReal (Real.sqrt (∫ x, h N x ∂ℓ))
  refine ⟨B, ?_, fun N n m hn hm ↦ ?_⟩
  · simpa [Function.comp_def, B] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (continuous_sqrt.continuousAt.tendsto.comp hh_tend)
  have hpt (x : L) : ((smallSet f n).indicator f x - (smallSet f m).indicator f x) ^ 2 ≤ h N x := by
    have hNn := pow_le_pow_of_le_one (by positivity : (0 : ℝ) ≤ 2⁻¹) (by norm_num) hn
    have hNm := pow_le_pow_of_le_one (by positivity : (0 : ℝ) ≤ 2⁻¹) (by norm_num) hm
    dsimp only [h, g]
    by_cases hxn : x ∈ smallSet f n <;> by_cases hxm : x ∈ smallSet f m
    · simp [hxn, hxm, indicator_nonneg (fun _ _ ↦ sq_nonneg _)]
    · rw [Set.indicator_of_mem hxn, Set.indicator_of_notMem hxm, sub_zero,
        Set.indicator_of_mem (show x ∈ {y | |f y| ≤ (2 : ℝ)⁻¹ ^ N} from
          not_lt.mp fun hgt ↦ hxm ⟨hNm.trans_lt hgt, hxn.2⟩),
        Set.indicator_of_mem (show x ∈ {y | |f y| ≤ 1} from hxn.2)]
    · rw [Set.indicator_of_notMem hxn, Set.indicator_of_mem hxm, zero_sub, neg_sq,
        Set.indicator_of_mem (show x ∈ {y | |f y| ≤ (2 : ℝ)⁻¹ ^ N} from
          not_lt.mp fun hgt ↦ hxn ⟨hNn.trans_lt hgt, hxm.2⟩),
        Set.indicator_of_mem (show x ∈ {y | |f y| ≤ 1} from hxm.2)]
    · simp [hxn, hxm, indicator_nonneg (fun _ _ ↦ sq_nonneg _)]
  have hh_int : Integrable (h N) ℓ :=
    hg_int.indicator (measurableSet_le (measurable_abs_fun hf.measurable) measurable_const)
  have hsq_le : eLpNorm (compTruncInt ℓ (smallSet f n) f - compTruncInt ℓ (smallSet f m) f) 2
      ℓ.poissonLaw ^ 2 ≤ B N ^ 2 := by
    rw [eLpNorm_sq_compTruncInt_sub ℓ (measurableSet_smallSet hf.measurable m)
      (measurableSet_smallSet hf.measurable n) (smallSet_lt_top hf m) (smallSet_lt_top hf n)
      hf.measurable (fun _ hx ↦ hx.2) (fun _ hx ↦ hx.2), ← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
      Real.sq_sqrt (integral_nonneg fun _ ↦ indicator_nonneg (fun _ _ ↦ sq_nonneg _) _)]
    exact ENNReal.ofReal_le_ofReal (integral_mono (hh_int.mono'
      (((hf.measurable.indicator (measurableSet_smallSet hf.measurable n)).sub
        (hf.measurable.indicator (measurableSet_smallSet hf.measurable m))).pow_const
          2).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt x)) hh_int hpt)
  have hrp := ENNReal.rpow_le_rpow hsq_le (by norm_num : (0 : ℝ) ≤ 2⁻¹)
  rwa [← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    show ((2 : ℕ) : ℝ) * 2⁻¹ = 1 by norm_num, ENNReal.rpow_one, ENNReal.rpow_one] at hrp

private lemma exists_smallJumpIntegral (ℓ : Measure L) [SigmaFinite ℓ] {f : L → ℝ}
    (hf : IsPoissonIntegrable f ℓ) : ∃ g : Measure L → ℝ, Measurable g ∧
      Tendsto (fun n ↦ eLpNorm (compTruncInt ℓ (smallSet f n) f - g) 2 ℓ.poissonLaw)
        atTop (𝓝 0) := by
  obtain ⟨B, hB, hcau⟩ := smallJump_cauchy ℓ hf
  obtain ⟨g, hg_sm, _, hlim⟩ := TauCeti.exists_tendsto_eLpNorm_of_tendsto_eLpNorm_bound
    (p := 2) (Filter.Eventually.frequently (.of_forall fun n ↦ (measurable_compTruncInt ℓ
      (measurableSet_smallSet hf.measurable n) hf.measurable).aestronglyMeasurable)) hB hcau
  exact ⟨g, hg_sm.measurable, hlim⟩

private def smallJumpIntegral (ℓ : Measure L) [SigmaFinite ℓ] (f : L → ℝ) : Measure L → ℝ :=
  @dite _ (IsPoissonIntegrable f ℓ) (Classical.propDecidable _)
    (fun hf ↦ Classical.choose (exists_smallJumpIntegral ℓ hf)) (fun _ ↦ 0)

private lemma measurable_smallJumpIntegral (ℓ : Measure L) [SigmaFinite ℓ] (f : L → ℝ) :
    Measurable (smallJumpIntegral ℓ f) := by
  by_cases hf : IsPoissonIntegrable f ℓ <;> dsimp only [smallJumpIntegral] <;> split_ifs
  · exact (Classical.choose_spec (exists_smallJumpIntegral ℓ hf)).1
  · exact measurable_zero

private lemma tendsto_smallJumpIntegral (ℓ : Measure L) [SigmaFinite ℓ] {f : L → ℝ}
    (hf : IsPoissonIntegrable f ℓ) :
    Tendsto (fun n ↦ eLpNorm (compTruncInt ℓ (smallSet f n) f - smallJumpIntegral ℓ f) 2
      ℓ.poissonLaw) atTop (𝓝 0) := by
  dsimp only [smallJumpIntegral]; split_ifs
  exact (Classical.choose_spec (exists_smallJumpIntegral ℓ hf)).2

private lemma ae_eq_of_tendsto_eLpNorm_sub {α : Type*} [MeasurableSpace α] (P : Measure α)
    {u : ℕ → α → ℝ} {g₁ g₂ : α → ℝ}
    (h₁ : Tendsto (fun n ↦ eLpNorm (u n - g₁) 2 P) atTop (𝓝 0))
    (h₂ : Tendsto (fun n ↦ eLpNorm (u n - g₂) 2 P) atTop (𝓝 0)) : g₁ =ᵐ[P] g₂ := by
  refine ((eLpNorm_eq_zero_iff (by norm_num : (2 : ℝ≥0∞) ≠ 0)).mp ?_).mono
    fun _ h ↦ sub_eq_zero.mp h
  have hle (n : ℕ) : eLpNorm (g₁ - g₂) 2 P ≤ eLpNorm (u n - g₂) 2 P + eLpNorm (u n - g₁) 2 P := by
    rw [show g₁ - g₂ = (u n - g₂) - (u n - g₁) by ext θ; simp]; exact eLpNorm_sub_le (by norm_num)
  exact le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds
    (by simpa using h₂.add h₁) (Eventually.of_forall hle)) bot_le

private lemma tendsto_compTruncInt_of_exhaustion (ℓ : Measure L) [SigmaFinite ℓ] {f : L → ℝ}
    (hf : IsPoissonIntegrable f ℓ) {U : ℕ → Set L} (hUm : ∀ n, MeasurableSet (U n))
    (hUℓ : ∀ n, ℓ (U n) < ⊤) (hU_sub : ∀ n, U n ⊆ {x | |f x| ≤ 1})
    (hU_cov : ∀ x, |f x| ≤ 1 → f x ≠ 0 → ∀ᶠ n in atTop, x ∈ U n) :
    Tendsto (fun n ↦ eLpNorm (compTruncInt ℓ (U n) f - smallJumpIntegral ℓ f) 2 ℓ.poissonLaw)
      atTop (𝓝 0) := by
  have hint_tend : Tendsto (fun n ↦ ∫ x, ((U n).indicator f x -
      (smallSet f n).indicator f x) ^ 2 ∂ℓ) atTop (𝓝 0) := by
    simpa using tendsto_integral_of_dominated_convergence (f := 0)
      (fun x ↦ ({y | |f y| ≤ 1}.indicator f x) ^ 2)
      (fun n ↦ (((hf.measurable.indicator (hUm n)).sub
        (hf.measurable.indicator (measurableSet_smallSet hf.measurable n))).pow_const
          2).aestronglyMeasurable) hf.integrable_sq_indicator_abs_le_one
      (fun n ↦ ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; dsimp only [Pi.sub_apply]
        by_cases hxU : x ∈ U n <;> by_cases hxs : x ∈ smallSet f n
        · simp [hxU, hxs, sq_nonneg]
        · rw [Set.indicator_of_mem hxU, Set.indicator_of_notMem hxs, sub_zero,
            Set.indicator_of_mem (show x ∈ {y | |f y| ≤ 1} from hU_sub n hxU)]
        · rw [Set.indicator_of_notMem hxU, Set.indicator_of_mem hxs, zero_sub, neg_sq,
            Set.indicator_of_mem (show x ∈ {y | |f y| ≤ 1} from hxs.2)]
        · simp [hxU, hxs, sq_nonneg])
      (ae_of_all _ fun x ↦ by
        by_cases hfx1 : |f x| ≤ 1
        · by_cases hfx0 : f x = 0
          · simp [show ∀ s : Set L, s.indicator f x = 0 from fun s ↦ by
              by_cases hx : x ∈ s <;> simp [hx, hfx0]]
          · exact tendsto_const_nhds.congr' (((hU_cov x hfx1 hfx0).and
              ((pow_half_tendsto_zero.eventually (Iio_mem_nhds (abs_pos.mpr hfx0))).mono
                fun n hn ↦ (⟨hn, hfx1⟩ : x ∈ smallSet f n))).mono fun n ⟨h1, h2⟩ ↦ by
              dsimp only [Pi.zero_apply, Pi.sub_apply]
              rw [Set.indicator_of_mem h1, Set.indicator_of_mem (h2 : x ∈ smallSet f n),
                sub_self, zero_pow (by norm_num)])
        · simp [show ∀ n, x ∉ U n from fun n h ↦ hfx1 (hU_sub n h),
            show ∀ n, x ∉ smallSet f n from fun n h ↦ hfx1 h.2])
  have hdiff_tend : Tendsto (fun n ↦ eLpNorm (compTruncInt ℓ (U n) f -
      compTruncInt ℓ (smallSet f n) f) 2 ℓ.poissonLaw) atTop (𝓝 0) := by
    have hsqrt : Tendsto (fun n ↦ ENNReal.ofReal (Real.sqrt (∫ x, ((U n).indicator f x -
        (smallSet f n).indicator f x) ^ 2 ∂ℓ))) atTop (𝓝 0) := by
      simpa [Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (continuous_sqrt.continuousAt.tendsto.comp hint_tend)
    refine hsqrt.congr fun n ↦ ?_
    rw [Real.sqrt_eq_rpow, ← ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)
      (by norm_num), ← eLpNorm_sq_compTruncInt_sub ℓ (measurableSet_smallSet hf.measurable n)
        (hUm n) (smallSet_lt_top hf n) (hUℓ n) hf.measurable (fun _ hx ↦ hx.2)
        (fun x hx ↦ hU_sub n hx), ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using hdiff_tend.add (tendsto_smallJumpIntegral ℓ hf)) (fun _ ↦ bot_le) fun n ↦ ?_
  rw [show compTruncInt ℓ (U n) f - smallJumpIntegral ℓ f = (compTruncInt ℓ (U n) f -
      compTruncInt ℓ (smallSet f n) f) + (compTruncInt ℓ (smallSet f n) f -
        smallJumpIntegral ℓ f) by ext θ; simp]
  exact eLpNorm_add_le (by norm_num)

private lemma smallJumpIntegral_ae_eq_compTruncInt (ℓ : Measure L) [SigmaFinite ℓ] {f : L → ℝ}
    (hf : IsPoissonIntegrable f ℓ) {S : Set L} (hSm : MeasurableSet S) (hSℓ : ℓ S < ⊤)
    (hsub : S ⊆ {x | |f x| ≤ 1}) (hcov : ∀ x, |f x| ≤ 1 → f x ≠ 0 → x ∈ S) :
    smallJumpIntegral ℓ f =ᵐ[ℓ.poissonLaw] compTruncInt ℓ S f := by
  have hconst : Tendsto (fun _ : ℕ ↦ eLpNorm (compTruncInt ℓ S f -
      compTruncInt ℓ S f) 2 ℓ.poissonLaw) atTop (𝓝 0) := by simp
  have hexh := tendsto_compTruncInt_of_exhaustion ℓ hf (fun _ ↦ hSm) (fun _ ↦ hSℓ)
    (fun _ ↦ hsub) (fun x hx1 hx0 ↦ Eventually.of_forall fun _ ↦ hcov x hx1 hx0)
  exact (ae_eq_of_tendsto_eLpNorm_sub ℓ.poissonLaw hconst hexh).symm

/-- The **Poisson stochastic integral** $I_\ell(f)$ of `f : L → ℝ` with respect to a
$\sigma$-finite intensity measure `ℓ : Measure L`, defined on `(Measure L, ℓ.poissonLaw)` as the
$L^2(\ell^*)$ compensated small-jump limit on $\{|f| \le 1\}$ plus the almost surely finite
large-jump sum on $\{|f| > 1\}$. Defaults to `0` if `f` is not `IsPoissonIntegrable f ℓ`. -/
def poissonIntegral (ℓ : Measure L) [SigmaFinite ℓ] (f : L → ℝ) : Measure L → ℝ :=
  @dite _ (IsPoissonIntegrable f ℓ) (Classical.propDecidable _)
    (fun _ ↦ fun θ ↦ smallJumpIntegral ℓ f θ + truncSetIntegral {x | 1 < |f x|} f θ)
    (fun _ ↦ 0)

private lemma poissonIntegral_def (ℓ : Measure L) [SigmaFinite ℓ] {f : L → ℝ}
    (hf : IsPoissonIntegrable f ℓ) : poissonIntegral ℓ f =
      fun θ ↦ smallJumpIntegral ℓ f θ + truncSetIntegral {x | 1 < |f x|} f θ := by
  rw [poissonIntegral]; split_ifs; rfl

/-- Giry measurability of `poissonIntegral ℓ f` for every `f : L → ℝ`. -/
@[fun_prop]
theorem measurable_poissonIntegral (ℓ : Measure L) [SigmaFinite ℓ] (f : L → ℝ) :
    Measurable (poissonIntegral ℓ f) := by
  by_cases hf : IsPoissonIntegrable f ℓ
  · rw [poissonIntegral_def ℓ hf]
    exact (measurable_smallJumpIntegral ℓ f).add (measurable_truncSetIntegral
      (measurableSet_lt measurable_const (measurable_abs_fun hf.measurable)) hf.measurable)
  · rw [poissonIntegral]; split_ifs; exact measurable_zero

end Construction

/-! ### Multivariate Lévy–Khintchine characteristic function -/

section LevyKhintchine

variable {L : Type*} [MeasurableSpace L]

private lemma integral_finset_prod_infinitePi {Q : Measure L} [IsProbabilityMeasure Q]
    {φ : L → ℂ} (hφm : Measurable φ) (n : ℕ) :
    ∫ x : ℕ → L, ∏ i ∈ Finset.range n, φ (x i) ∂Measure.infinitePi (fun _ : ℕ ↦ Q) =
      (∫ y, φ y ∂Q) ^ n := by
  let P := Measure.infinitePi (fun _ : ℕ ↦ Q)
  rw [show (fun x : ℕ → L ↦ ∏ i ∈ Finset.range n, φ (x i)) = fun x ↦ ∏ i : Fin n, φ (x i) by
    ext x; exact (Fin.prod_univ_eq_prod_range (fun i ↦ φ (x i)) n).symm]
  have hind : iIndepFun (fun (i : Fin n) (x : ℕ → L) ↦ φ (x i)) P :=
    (iIndepFun_infinitePi (fun _ : ℕ ↦ hφm)).precomp Fin.val_injective
  rw [hind.integral_fun_prod_eq_prod_integral
    fun i ↦ (hφm.comp (measurable_pi_apply (i : ℕ))).aestronglyMeasurable]
  have heach (i : Fin n) : ∫ x : ℕ → L, φ (x (i : ℕ)) ∂P = ∫ y, φ y ∂Q := by
    rw [← (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ Q) i).map_eq,
      integral_map (measurable_pi_apply (i : ℕ)).aemeasurable hφm.aestronglyMeasurable]
  simp [heach]

private lemma integral_exp_I_truncSetIntegral_univ (μ : Measure L) [IsFiniteMeasure μ]
    {g : L → ℝ} (hg : Measurable g) :
    ∫ θ, Complex.exp (Complex.I * (truncSetIntegral Set.univ g θ : ℂ)) ∂μ.poissonLaw =
      Complex.exp (∫ x, (Complex.exp (Complex.I * (g x : ℂ)) - 1) ∂μ) := by
  by_cases hμ : μ = 0
  · subst μ; simp only [Measure.poissonLaw_zero]
    rw [integral_dirac' _ _ ((measurable_truncSetIntegral MeasurableSet.univ
        hg).complex_ofReal.const_mul Complex.I).cexp.stronglyMeasurable,
      truncSetIntegral_eq_zero_of_measure_eq_zero rfl]; simp
  · let : NeZero μ := ⟨hμ⟩; let r : ℝ≥0 := (μ Set.univ).toNNReal
    let Q : Measure L := (μ Set.univ)⁻¹ • μ
    let F : Measure L → ℂ := fun θ ↦ Complex.exp (Complex.I * (truncSetIntegral Set.univ g θ : ℂ))
    have hFm : Measurable F :=
      ((measurable_truncSetIntegral MeasurableSet.univ hg).complex_ofReal.const_mul Complex.I).cexp
    let Φ : ℕ × (ℕ → L) → Measure L := fun p ↦ ∑ i ∈ Finset.range p.1, Measure.dirac (p.2 i)
    rw [finitePoissonLaw_map_sum_dirac μ,
      integral_map measurable_sum_dirac.aemeasurable hFm.aestronglyMeasurable]
    let φ : L → ℂ := fun x ↦ Complex.exp (Complex.I * (g x : ℂ))
    have hφm : Measurable φ := (hg.complex_ofReal.const_mul Complex.I).cexp
    have hF_eval (n : ℕ) (x : ℕ → L) : F (Φ (n, x)) = ∏ i ∈ Finset.range n, φ (x i) := by
      dsimp only [F, φ, Φ]
      rw [truncSetIntegral_univ_sum_dirac hg n x, Complex.ofReal_sum, Finset.mul_sum,
        Complex.exp_sum]
    have hF_int : Integrable (fun p : ℕ × (ℕ → L) ↦ F (Φ p))
        ((poissonMeasure r).prod (Measure.infinitePi fun _ : ℕ ↦ Q)) :=
      Integrable.of_bound (hFm.comp measurable_sum_dirac).aestronglyMeasurable 1
        (ae_of_all _ fun p ↦ by simp [F, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I])
    rw [integral_prod _ hF_int]; simp_rw [hF_eval, integral_finset_prod_infinitePi hφm]
    rw [integral_poissonMeasure r]; let z : ℂ := ∫ y, φ y ∂Q
    rw [show (∑' n : ℕ, (Real.exp (-r) * (r : ℝ) ^ n / (Nat.factorial n : ℝ)) • (z ^ n)) =
        Complex.exp ((r : ℂ) * (z - 1)) by
      calc (∑' n : ℕ, (Real.exp (-r) * (r : ℝ) ^ n / (Nat.factorial n : ℝ)) • (z ^ n))
          = Complex.exp (-(r : ℂ)) * ∑' n : ℕ, ((r : ℂ) * z) ^ n / (Nat.factorial n : ℂ) := by
            rw [← tsum_mul_left]; refine tsum_congr fun n ↦ ?_
            rw [Complex.real_smul]; push_cast; rw [mul_pow]; ring
        _ = Complex.exp (-(r : ℂ)) * Complex.exp ((r : ℂ) * z) := by
            rw [(NormedSpace.expSeries_div_hasSum_exp ((r : ℂ) * z)).tsum_eq, Complex.exp_eq_exp_ℂ]
        _ = Complex.exp ((r : ℂ) * (z - 1)) := by rw [← Complex.exp_add]; ring_nf]
    congr 1
    have hφ_intQ : Integrable φ Q := Integrable.of_bound hφm.aestronglyMeasurable 1
      (ae_of_all _ fun x ↦ by simp [φ, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I])
    calc (r : ℂ) * (z - 1) = (r : ℂ) * ∫ x, (φ x - 1) ∂Q := by
          rw [integral_sub hφ_intQ (integrable_const 1), integral_const, probReal_univ, one_smul]
      _ = ∫ x, (φ x - 1) ∂μ := by
          rw [← smul_toNNReal_inv_univ μ, integral_smul_measure]
          simp [r, Complex.real_smul, ENNReal.toReal]

private lemma norm_exp_I_mul_sub_one_le (u : ℝ) :
    ‖Complex.exp (Complex.I * (u : ℂ)) - 1‖ ≤ |u| := by
  have h1 : ‖Complex.exp (Complex.I * (u : ℂ)) - 1‖ ^ 2 ≤ u ^ 2 := by
    have hcos : 1 - Real.cos u = 2 * Real.sin (u / 2) ^ 2 := by
      have := Real.cos_two_mul (u / 2); rw [show 2 * (u / 2) = u by ring] at this
      linarith [Real.sin_sq_add_cos_sq (u / 2)]
    have hsq : Real.sin (u / 2) ^ 2 ≤ (u / 2) ^ 2 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_abs (x := u / 2)) 2
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.one_re,
      Complex.sub_im, Complex.one_im, mul_comm Complex.I, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, sub_zero]
    nlinarith [Real.sin_sq_add_cos_sq u, hcos, hsq]
  simpa [abs_of_nonneg (norm_nonneg _), abs_abs] using
    sq_le_sq.mp (by simpa [sq_abs] using h1 : ‖Complex.exp (Complex.I * (u : ℂ)) - 1‖ ^ 2 ≤ |u| ^ 2)

private lemma norm_exp_I_mul_sub_exp_I_mul_le (u v : ℝ) :
    ‖Complex.exp (Complex.I * (u : ℂ)) - Complex.exp (Complex.I * (v : ℂ))‖ ≤ |u - v| := by
  rw [show Complex.exp (Complex.I * (u : ℂ)) - Complex.exp (Complex.I * (v : ℂ)) =
        Complex.exp (Complex.I * (v : ℂ)) * (Complex.exp (Complex.I * ((u - v : ℝ) : ℂ)) - 1) by
      rw [mul_sub, ← Complex.exp_add, mul_one]; push_cast; ring_nf,
    norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul]
  exact norm_exp_I_mul_sub_one_le (u - v)

private lemma norm_exp_I_mul_sub_one_sub_I_mul_le (u : ℝ) :
    ‖Complex.exp (Complex.I * (u : ℂ)) - 1 - Complex.I * (u : ℂ)‖ ≤ 3 * u ^ 2 := by
  by_cases hu : |u| ≤ 1
  · have h1 := Complex.norm_exp_sub_one_sub_id_le (x := Complex.I * (u : ℂ))
      (by simpa [Complex.norm_real, Real.norm_eq_abs] using hu)
    rw [show ‖Complex.I * (u : ℂ)‖ ^ 2 = u ^ 2 by simp [Complex.norm_real, Real.norm_eq_abs]] at h1
    nlinarith [sq_nonneg u]
  · have hgt : 1 < |u| := not_le.mp hu
    have hle : ‖Complex.exp (Complex.I * (u : ℂ)) - 1 - Complex.I * (u : ℂ)‖ ≤ 2 + |u| :=
      (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (by
        rw [mul_comm, Complex.norm_exp_ofReal_mul_I, norm_one]; norm_num))
        (by simp [Complex.norm_real, Real.norm_eq_abs]))
    exact hle.trans (by nlinarith [sq_abs u])

/-- Integrability of the multivariate compensated Lévy–Khintchine integrand under `ℓ`. -/
theorem integrable_levyKhintchineIntegrand (ℓ : Measure L) {d : ℕ} {f : Fin d → L → ℝ}
    (hf : ∀ i, IsPoissonIntegrable (f i) ℓ) (t : Fin d → ℝ) :
    Integrable (fun x ↦ Complex.exp (Complex.I * ∑ i, (t i : ℂ) * (f i x : ℂ)) - 1 -
      Complex.I * ∑ i, (t i : ℂ) * (({y | |f i y| ≤ 1}.indicator (f i) x : ℝ) : ℂ)) ℓ := by
  let U : Set L := ⋃ i : Fin d, {x | 1 < |f i x|}
  have hUm : MeasurableSet U := MeasurableSet.iUnion fun i ↦
    measurableSet_lt measurable_const (measurable_abs_fun (hf i).measurable)
  have hU_lt : ℓ U < ⊤ := (measure_iUnion_le _).trans_lt (by
    rw [tsum_fintype]
    exact ENNReal.sum_lt_top.mpr fun i _ ↦ (hf i).measure_abs_gt_lt_top zero_lt_one)
  let dom : L → ℝ := U.indicator (fun _ ↦ 2 + ∑ i, |t i|) +
    Uᶜ.indicator (fun x ↦ 3 * (d : ℝ) * ∑ i, t i ^ 2 * min (|f i x| ^ 2) 1)
  have hdom_int : Integrable dom ℓ :=
    ((integrableOn_const hU_lt.ne).integrable_indicator hUm).add (Integrable.indicator
      ((integrable_finsetSum _ fun i _ ↦
        (hf i).integrable_min_sq_one.const_mul (t i ^ 2)).const_mul (3 * (d : ℝ))) hUm.compl)
  have hm : Measurable (fun x ↦ Complex.exp (Complex.I * ∑ i, (t i : ℂ) * (f i x : ℂ)) - 1 -
      Complex.I * ∑ i, (t i : ℂ) * (({y | |f i y| ≤ 1}.indicator (f i) x : ℝ) : ℂ)) :=
    (((Finset.measurable_sum _ fun i _ ↦
      measurable_const.mul (hf i).measurable.complex_ofReal).const_mul Complex.I).cexp.sub
      measurable_const).sub ((Finset.measurable_sum _ fun i _ ↦ measurable_const.mul
        ((hf i).measurable.indicator (measurableSet_le (measurable_abs_fun (hf i).measurable)
          measurable_const)).complex_ofReal).const_mul Complex.I)
  refine hdom_int.mono' hm.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  by_cases hxU : x ∈ U
  · have hexp : ‖Complex.exp (Complex.I * ∑ i, (t i : ℂ) * (f i x : ℂ))‖ = 1 := by
      rw [show (∑ i, (t i : ℂ) * (f i x : ℂ)) = ((∑ i, t i * f i x : ℝ) : ℂ) by push_cast; rfl,
        mul_comm, Complex.norm_exp_ofReal_mul_I]
    have hsum_le : ‖Complex.I * ∑ i, (t i : ℂ) *
        (({y | |f i y| ≤ 1}.indicator (f i) x : ℝ) : ℂ)‖ ≤ ∑ i, |t i| := by
      rw [norm_mul, Complex.norm_I, one_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg _) (by by_cases hxi : |f i x| ≤ 1 <;> simp [hxi])
    rw [show dom x = 2 + ∑ i, |t i| by simp [dom, hxU]]
    exact (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
      (by rw [hexp, norm_one]; norm_num)) hsum_le)
  · have hle1 (i : Fin d) : |f i x| ≤ 1 := not_lt.mp fun hgt ↦ hxU (Set.mem_iUnion.mpr ⟨i, hgt⟩)
    rw [show dom x = 3 * (d : ℝ) * ∑ i, t i ^ 2 * min (|f i x| ^ 2) 1 by simp [dom, hxU]]
    simp_rw [show ∀ i, {y | |f i y| ≤ 1}.indicator (f i) x = f i x from fun i ↦ by simp [hle1 i]]
    rw [show (∑ i, (t i : ℂ) * (f i x : ℂ)) = ((∑ i, t i * f i x : ℝ) : ℂ) by push_cast; rfl]
    refine (norm_exp_I_mul_sub_one_sub_I_mul_le (∑ i, t i * f i x)).trans ?_
    have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i : Fin d ↦ t i * f i x)
    have hmin (i : Fin d) : (t i * f i x) ^ 2 = t i ^ 2 * min (|f i x| ^ 2) 1 := by
      rw [min_eq_left (by nlinarith [abs_nonneg (f i x), sq_abs (f i x), hle1 i]), mul_pow, sq_abs]
    simp_rw [Finset.card_univ, Fintype.card_fin, hmin] at hcs; linarith

private lemma memLp_two_compTruncInt (ℓ : Measure L) [SigmaFinite ℓ] {B : Set L}
    (hB : MeasurableSet B) (hℓB : ℓ B < ⊤) {f : L → ℝ} (hf : Measurable f)
    (hbd : ∀ x ∈ B, |f x| ≤ 1) : MemLp (compTruncInt ℓ B f) 2 ℓ.poissonLaw := by
  have hint := integrable_sq_compTruncInt_sub ℓ MeasurableSet.empty hB (by simp) hℓB hf
    (fun _ h ↦ False.elim h) hbd
  rw [memLp_two_iff_integrable_sq (measurable_compTruncInt ℓ hB hf).aestronglyMeasurable]
  simpa [compTruncInt, truncSetIntegral] using hint.1

private lemma memLp_two_smallJumpIntegral (ℓ : Measure L) [SigmaFinite ℓ] {f : L → ℝ}
    (hf : IsPoissonIntegrable f ℓ) : MemLp (smallJumpIntegral ℓ f) 2 ℓ.poissonLaw := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((tendsto_smallJumpIntegral ℓ hf).eventually (Iio_mem_nhds (zero_lt_one : (0 : ℝ≥0∞) < 1)))
  have hsn := memLp_two_compTruncInt ℓ (measurableSet_smallSet hf.measurable N)
    (smallSet_lt_top hf N) hf.measurable (fun _ hx ↦ hx.2)
  have hdiff : MemLp (compTruncInt ℓ (smallSet f N) f - smallJumpIntegral ℓ f) 2 ℓ.poissonLaw :=
    (memLp_iff_eLpNorm_of_ne_zero (by norm_num)).mpr ((hN N le_rfl).trans ENNReal.one_lt_top)
  simpa using hsn.sub hdiff

/-- **Multivariate Lévy–Khintchine formula** for the Poisson stochastic integral $I_\ell(f)$:
for any finite family `f : Fin d → L → ℝ` of Poisson integrable functions and `t : Fin d → ℝ`,
$\mathbb{E}_{\ell^*}[\exp(i \sum_j t_j I_\ell(f_j))] =
\exp\bigl(\int_L (e^{i \sum_j t_j f_j} - 1 - i \sum_j t_j f_j \mathbf{1}_{\{|f_j| \le 1\}}) \,
d\ell\bigr)$. -/
theorem integral_exp_I_sum_mul_poissonIntegral (ℓ : Measure L) [SigmaFinite ℓ]
    {d : ℕ} {f : Fin d → L → ℝ} (hf : ∀ i, IsPoissonIntegrable (f i) ℓ) (t : Fin d → ℝ) :
    ∫ θ, Complex.exp (Complex.I * ∑ i, (t i : ℂ) * (poissonIntegral ℓ (f i) θ : ℂ))
        ∂ℓ.poissonLaw =
      Complex.exp (∫ x, (Complex.exp (Complex.I * ∑ i, (t i : ℂ) * (f i x : ℂ)) - 1 -
        Complex.I * ∑ i, (t i : ℂ) *
          (({y | |f i y| ≤ 1}.indicator (f i) x : ℝ) : ℂ)) ∂ℓ) := by
  let K : ℕ → Set L := fun n ↦ ⋃ i : Fin d, {x | (2 : ℝ)⁻¹ ^ n < |f i x|}
  have hKm (n : ℕ) : MeasurableSet (K n) := MeasurableSet.iUnion fun i ↦
    measurableSet_lt measurable_const (measurable_abs_fun (hf i).measurable)
  have hK_lt (n : ℕ) : ℓ (K n) < ⊤ := (measure_iUnion_le _).trans_lt (by
    rw [tsum_fintype]
    exact ENNReal.sum_lt_top.mpr fun i _ ↦ (hf i).measure_abs_gt_lt_top (pow_pos (by norm_num) n))
  let S_i (i : Fin d) (n : ℕ) : Set L := K n ∩ {x | |f i x| ≤ 1}
  have hSm (i : Fin d) (n : ℕ) : MeasurableSet (S_i i n) :=
    (hKm n).inter (measurableSet_le (measurable_abs_fun (hf i).measurable) measurable_const)
  have hS_lt (i : Fin d) (n : ℕ) : ℓ (S_i i n) < ⊤ :=
    (measure_mono Set.inter_subset_left).trans_lt (hK_lt n)
  let B_i (i : Fin d) : Set L := {x | 1 < |f i x|}
  have hBm (i : Fin d) : MeasurableSet (B_i i) :=
    measurableSet_lt measurable_const (measurable_abs_fun (hf i).measurable)
  let Y (i : Fin d) (n : ℕ) (θ : Measure L) : ℝ :=
    compTruncInt ℓ (S_i i n) (f i) θ + truncSetIntegral (B_i i) (f i) θ
  have hYm (i : Fin d) (n : ℕ) : Measurable (Y i n) :=
    (measurable_compTruncInt ℓ (hSm i n) (hf i).measurable).add
      (measurable_truncSetIntegral (hBm i) (hf i).measurable)
  have hY_sub (i : Fin d) (n : ℕ) : Y i n - poissonIntegral ℓ (f i) =
      compTruncInt ℓ (S_i i n) (f i) - smallJumpIntegral ℓ (f i) := by
    ext θ; dsimp only [Pi.sub_apply, Y, B_i]; rw [poissonIntegral_def ℓ (hf i)]; ring
  have hY_tend (i : Fin d) :
      Tendsto (fun n ↦ eLpNorm (Y i n - poissonIntegral ℓ (f i)) 2 ℓ.poissonLaw) atTop (𝓝 0) := by
    simp_rw [hY_sub]
    exact tendsto_compTruncInt_of_exhaustion ℓ (hf i) (hSm i) (hS_lt i) (fun _ _ hx ↦ hx.2)
      fun x hx1 hx0 ↦ (pow_half_tendsto_zero.eventually (Iio_mem_nhds (abs_pos.mpr hx0))).mono
        fun n hn ↦ ⟨Set.mem_iUnion.mpr ⟨i, (hn : x ∈ {y | (2 : ℝ)⁻¹ ^ n < |f i y|})⟩, hx1⟩
  have hdiff_mem (i : Fin d) (n : ℕ) : MemLp (Y i n - poissonIntegral ℓ (f i)) 2 ℓ.poissonLaw := by
    rw [hY_sub]; exact (memLp_two_compTruncInt ℓ (hSm i n) (hS_lt i n) (hf i).measurable
      (fun _ hx ↦ hx.2)).sub (memLp_two_smallJumpIntegral ℓ (hf i))
  have hdiff_int (i : Fin d) (n : ℕ) :
      Integrable (fun θ ↦ |Y i n θ - poissonIntegral ℓ (f i) θ|) ℓ.poissonLaw :=
    ((hdiff_mem i n).mono_exponent (by norm_num)).integrable le_rfl |>.abs
  have hpt_sum (n : ℕ) (θ : Measure L) : |(∑ i, t i * Y i n θ) -
      (∑ i, t i * poissonIntegral ℓ (f i) θ)| ≤
      ∑ i : Fin d, |t i| * |Y i n θ - poissonIntegral ℓ (f i) θ| := by
    rw [← Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _ ↦ by rw [← mul_sub, abs_mul])
  have hL1_tend : Tendsto (fun n ↦ ∫ θ, |(∑ i, t i * Y i n θ) -
      (∑ i, t i * poissonIntegral ℓ (f i) θ)| ∂ℓ.poissonLaw) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using tendsto_finsetSum Finset.univ fun i _ ↦
        ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hY_tend i)).const_mul |t i|)
      (fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) fun n ↦ ?_
    refine (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
      (integrable_finsetSum Finset.univ fun i _ ↦ (hdiff_int i n).const_mul |t i|)
      (ae_of_all _ (hpt_sum n))).trans ?_
    rw [integral_finsetSum Finset.univ fun i _ ↦ (hdiff_int i n).const_mul |t i|]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [integral_const_mul]; refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have hle12 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := 2)
      (μ := ℓ.poissonLaw) (by norm_num) (hdiff_mem i n).aestronglyMeasurable
    simp only [measure_univ, ENNReal.one_rpow, mul_one] at hle12
    rw [show (∫ θ, |Y i n θ - poissonIntegral ℓ (f i) θ| ∂ℓ.poissonLaw) =
        ∫ θ, |(Y i n - poissonIntegral ℓ (f i)) θ| ∂ℓ.poissonLaw from rfl,
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ abs_nonneg _)
        (measurable_abs_fun ((hYm i n).sub
          (measurable_poissonIntegral ℓ (f i)))).aestronglyMeasurable,
      show (∫⁻ θ, ENNReal.ofReal |(Y i n - poissonIntegral ℓ (f i)) θ| ∂ℓ.poissonLaw) =
        eLpNorm (Y i n - poissonIntegral ℓ (f i)) 1 ℓ.poissonLaw by
        rw [eLpNorm_one_eq_lintegral_eNorm (hdiff_mem i n).aestronglyMeasurable]
        exact lintegral_congr fun θ ↦ (Real.eNorm_eq_ofReal_abs _).symm]
    exact ENNReal.toReal_mono (hdiff_mem i n).eLpNorm_lt_top.ne hle12
  have hlhs_tend : Tendsto (fun n ↦ ∫ θ, Complex.exp (Complex.I * ∑ i, (t i : ℂ) * (Y i n θ : ℂ))
      ∂ℓ.poissonLaw) atTop
      (𝓝 (∫ θ, Complex.exp (Complex.I * ∑ i, (t i : ℂ) * (poissonIntegral ℓ (f i) θ : ℂ))
        ∂ℓ.poissonLaw)) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds hL1_tend (fun _ ↦ norm_nonneg _) fun n ↦ ?_)
    have hi_of {g : Fin d → Measure L → ℝ} (hg : ∀ i, Measurable (g i)) :
        Integrable (fun θ ↦ Complex.exp (Complex.I * ∑ i, (t i : ℂ) * (g i θ : ℂ)))
          ℓ.poissonLaw :=
      Integrable.of_bound (((Finset.measurable_sum _ fun i _ ↦
        measurable_const.mul (hg i).complex_ofReal).const_mul Complex.I).cexp).aestronglyMeasurable
        1 (ae_of_all _ fun θ ↦ by
          rw [show (∑ i, (t i : ℂ) * (g i θ : ℂ)) = ((∑ i, t i * g i θ : ℝ) : ℂ) by push_cast; rfl,
            mul_comm, Complex.norm_exp_ofReal_mul_I])
    have hint_abs : Integrable (fun θ ↦ |(∑ i, t i * Y i n θ) -
        (∑ i, t i * poissonIntegral ℓ (f i) θ)|) ℓ.poissonLaw :=
      (integrable_finsetSum Finset.univ fun i _ ↦ (hdiff_int i n).const_mul |t i|).mono'
        (measurable_abs_fun ((Finset.measurable_sum _ fun i _ ↦
          measurable_const.mul (hYm i n)).sub (Finset.measurable_sum _ fun i _ ↦
            measurable_const.mul (measurable_poissonIntegral ℓ (f i))))).aestronglyMeasurable
        (ae_of_all _ fun θ ↦ by rw [Real.norm_of_nonneg (abs_nonneg _)]; exact hpt_sum n θ)
    rw [← integral_sub (hi_of fun i ↦ hYm i n) (hi_of fun i ↦ measurable_poissonIntegral ℓ (f i))]
    refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
      (ae_of_all _ fun _ ↦ norm_nonneg _) hint_abs (ae_of_all _ fun θ ↦ ?_))
    dsimp only
    rw [show (∑ i, (t i : ℂ) * (Y i n θ : ℂ)) = ((∑ i, t i * Y i n θ : ℝ) : ℂ) by push_cast; rfl,
      show (∑ i, (t i : ℂ) * (poissonIntegral ℓ (f i) θ : ℂ)) =
        ((∑ i, t i * poissonIntegral ℓ (f i) θ : ℝ) : ℂ) by push_cast; rfl]
    exact norm_exp_I_mul_sub_exp_I_mul_le _ _
  let F : L → ℝ := fun x ↦ ∑ i, t i * f i x
  have hFm : Measurable F :=
    Finset.measurable_sum _ fun i _ ↦ measurable_const.mul (hf i).measurable
  let H : L → ℂ := fun x ↦ Complex.exp (Complex.I * ∑ i, (t i : ℂ) * (f i x : ℂ)) - 1 -
    Complex.I * ∑ i, (t i : ℂ) * (({y | |f i y| ≤ 1}.indicator (f i) x : ℝ) : ℂ)
  have hH_int : Integrable H ℓ := integrable_levyKhintchineIntegrand ℓ hf t
  have h_eval (n : ℕ) : ∫ θ, Complex.exp (Complex.I * ∑ i, (t i : ℂ) * (Y i n θ : ℂ))
      ∂ℓ.poissonLaw = Complex.exp (∫ x in K n, H x ∂ℓ) := by
    let c_n : ℝ := ∑ i, t i * ∫ x in S_i i n, f i x ∂ℓ
    have h_ae : (fun θ ↦ ∑ i, t i * Y i n θ) =ᵐ[ℓ.poissonLaw]
        fun θ ↦ truncSetIntegral Set.univ F (θ.restrict (K n)) - c_n := by
      filter_upwards [(isPoissonRandomMeasure_poissonLaw ℓ).ae_lt_top (hKm n) (hK_lt n),
        ae_all_iff.mpr fun i ↦ (ae_integrableOn_of_measure_lt_top ℓ (hSm i n) (hS_lt i n)
          (hf i).measurable).and (ae_integrableOn_of_measure_lt_top ℓ (hBm i)
          ((hf i).measure_abs_gt_lt_top zero_lt_one) (hf i).measurable)] with θ hθK hθi
      have hun (i : Fin d) : S_i i n ∪ B_i i = K n := by
        ext x; simp only [Set.mem_union, S_i, Set.mem_inter_iff, B_i, Set.mem_ofPred_eq]
        exact ⟨fun h ↦ h.elim (fun h1 ↦ h1.1) fun h2 ↦ Set.mem_iUnion.mpr ⟨i, lt_of_le_of_lt
          (pow_le_one₀ (by positivity) (by norm_num : (2 : ℝ)⁻¹ ≤ 1)) h2⟩,
          fun hxK ↦ (le_or_gt |f i x| 1).imp (fun hle ↦ ⟨hxK, hle⟩) id⟩
      have hint_Kn (i : Fin d) : IntegrableOn (f i) (K n) θ :=
        hun i ▸ (hθi i).1.2.union (hθi i).2.2
      rw [truncSetIntegral_eq_setIntegral hFm (by simpa [Measure.restrict_apply_univ] using hθK)
          (integrableOn_univ.mpr (integrable_finsetSum _ fun i _ ↦ (hint_Kn i).const_mul (t i))),
        setIntegral_univ, integral_finsetSum _ fun i _ ↦ (hint_Kn i).const_mul (t i)]
      have h_sum_split : (∑ i, ∫ x in K n, t i * f i x ∂θ) = ∑ i, t i *
          (truncSetIntegral (S_i i n) (f i) θ + truncSetIntegral (B_i i) (f i) θ) :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [integral_const_mul,
            truncSetIntegral_eq_setIntegral (hf i).measurable (hθi i).1.1 (hθi i).1.2,
            truncSetIntegral_eq_setIntegral (hf i).measurable (hθi i).2.1 (hθi i).2.2,
            ← hun i, setIntegral_union (show Disjoint (S_i i n) (B_i i) from
              Set.disjoint_left.mpr fun x h1 h2 ↦ not_lt.mpr (show |f i x| ≤ 1 from h1.2) h2)
              (hBm i) (hθi i).1.2 (hθi i).2.2]
      simp only [Y, compTruncInt] at *; rw [h_sum_split]; dsimp only [c_n]
      simp_rw [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]; ring
    have h_ae_exp : (fun θ ↦ Complex.exp (Complex.I * ∑ i, (t i : ℂ) * (Y i n θ : ℂ))) =ᵐ[
        ℓ.poissonLaw] fun θ ↦ Complex.exp (-Complex.I * (c_n : ℂ)) *
          Complex.exp (Complex.I * (truncSetIntegral Set.univ F (θ.restrict (K n)) : ℂ)) :=
      h_ae.mono fun θ hθ ↦ by
        dsimp only at hθ ⊢
        rw [show (∑ i, (t i : ℂ) * (Y i n θ : ℂ)) = ((∑ i, t i * Y i n θ : ℝ) : ℂ) by
          push_cast; rfl, hθ, ← Complex.exp_add]; congr 1; push_cast; ring
    have : IsFiniteMeasure (ℓ.restrict (K n)) := isFiniteMeasure_restrict.mpr (hK_lt n).ne
    rw [integral_congr_ae h_ae_exp, integral_const_mul,
      show (∫ θ, Complex.exp (Complex.I * (truncSetIntegral Set.univ F (θ.restrict (K n)) : ℂ))
        ∂ℓ.poissonLaw) = ∫ μ, Complex.exp (Complex.I * (truncSetIntegral Set.univ F μ : ℂ))
          ∂(ℓ.restrict (K n)).poissonLaw by
        rw [← Measure.poissonLaw_map_restrict ℓ (hKm n), integral_map
          (measurable_restrict_set (hKm n)).aemeasurable
          (((measurable_truncSetIntegral MeasurableSet.univ hFm).complex_ofReal.const_mul
            Complex.I).cexp).aestronglyMeasurable],
      integral_exp_I_truncSetIntegral_univ (ℓ.restrict (K n)) hFm, ← Complex.exp_add]
    congr 1
    have h1 : IntegrableOn (fun x ↦ Complex.exp (Complex.I * (F x : ℂ)) - 1) (K n) ℓ :=
      Integrable.of_bound (((hFm.complex_ofReal.const_mul Complex.I).cexp).sub
        measurable_const).aestronglyMeasurable 2 (ae_of_all _ fun x ↦ by
          rw [mul_comm Complex.I]
          exact (norm_sub_le _ _).trans (by rw [Complex.norm_exp_ofReal_mul_I, norm_one]; norm_num))
    have h2_term (i : Fin d) : IntegrableOn (fun x ↦ (t i : ℂ) *
        (({y | |f i y| ≤ 1}.indicator (f i) x : ℝ) : ℂ)) (K n) ℓ :=
      (Integrable.of_bound ((hf i).measurable.indicator (measurableSet_le
        (measurable_abs_fun (hf i).measurable) measurable_const)).aestronglyMeasurable 1
        (ae_of_all _ fun x ↦ by
          rw [Real.norm_eq_abs]; by_cases hxi : |f i x| ≤ 1 <;> simp [hxi])).ofReal.const_mul _
    have h_int_Kn : ∫ x in K n, H x ∂ℓ =
        (∫ x in K n, (Complex.exp (Complex.I * (F x : ℂ)) - 1) ∂ℓ) - Complex.I * (c_n : ℂ) := by
      rw [show H = fun x ↦ (Complex.exp (Complex.I * (F x : ℂ)) - 1) - Complex.I * ∑ i,
            (t i : ℂ) * (({y | |f i y| ≤ 1}.indicator (f i) x : ℝ) : ℂ) from
          funext fun x ↦ by dsimp only [H, F]; push_cast; rfl,
        integral_sub h1 (Integrable.const_mul (integrable_finsetSum Finset.univ fun i _ ↦
          h2_term i) Complex.I),
        integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ h2_term i]
      congr 2; dsimp only [c_n]; rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_const_mul, Complex.ofReal_mul, integral_complex_ofReal]; congr 1
      rw [← integral_indicator (hKm n), ← integral_indicator (hSm i n),
        show (fun x ↦ (K n).indicator ({y | |f i y| ≤ 1}.indicator (f i)) x) =
          (S_i i n).indicator (f i) from funext fun x ↦ by
            by_cases hx : x ∈ K n <;> by_cases hxi : |f i x| ≤ 1 <;> simp [S_i, hx, hxi]]
    rw [h_int_Kn]; ring
  have hrhs_tend : Tendsto (fun n ↦ Complex.exp (∫ x in K n, H x ∂ℓ)) atTop
      (𝓝 (Complex.exp (∫ x, H x ∂ℓ))) := by
    refine Complex.continuous_exp.continuousAt.tendsto.comp ?_
    simp_rw [← integral_indicator (hKm _)]
    refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖H x‖)
      (fun n ↦ hH_int.aestronglyMeasurable.indicator (hKm n)) hH_int.norm
      (fun n ↦ ae_of_all _ fun x ↦ by by_cases hx : x ∈ K n <;> simp [hx]) (ae_of_all _ fun x ↦ ?_)
    by_cases hx0 : ∀ i : Fin d, f i x = 0
    · simp [show ∀ n : ℕ, x ∉ K n from fun n ↦ by simp [K, hx0], H, hx0]
    · push Not at hx0; obtain ⟨i, hi⟩ := hx0
      exact tendsto_const_nhds.congr' (((pow_half_tendsto_zero.eventually
        (Iio_mem_nhds (abs_pos.mpr hi))).mono fun n hn ↦
          Set.mem_iUnion.mpr ⟨i, Set.mem_ofPred_eq.mpr hn⟩).mono fun n hn ↦ by
            dsimp only; rw [Set.indicator_of_mem hn])
  exact tendsto_nhds_unique hlhs_tend (hrhs_tend.congr fun n ↦ (h_eval n).symm)

/-- Univariate Lévy–Khintchine characteristic function of `poissonIntegral ℓ f`. -/
theorem integral_exp_I_mul_poissonIntegral (ℓ : Measure L) [SigmaFinite ℓ] {f : L → ℝ}
    (hf : IsPoissonIntegrable f ℓ) (t : ℝ) :
    ∫ θ, Complex.exp (Complex.I * (t : ℂ) * (poissonIntegral ℓ f θ : ℂ)) ∂ℓ.poissonLaw =
      Complex.exp (∫ x, (Complex.exp (Complex.I * (t : ℂ) * (f x : ℂ)) - 1 -
        Complex.I * (t : ℂ) * (({y | |f y| ≤ 1}.indicator f x : ℝ) : ℂ)) ∂ℓ) := by
  simpa [mul_assoc] using integral_exp_I_sum_mul_poissonIntegral ℓ (fun _ : Fin 1 ↦ hf) (fun _ ↦ t)

end LevyKhintchine

/-! ### Equivariance, finite-intensity evaluation, independent splitting, and witnesses -/

section PropertiesAndWitnesses

variable {L : Type*} [MeasurableSpace L]

private lemma truncSetIntegral_map_eq_ae (ℓ : Measure L) [SigmaFinite ℓ] {T : L → L}
    (hT : MeasurePreserving T ℓ ℓ) {B : Set L} (hBm : MeasurableSet B) (hBℓ : ℓ B < ⊤)
    {f : L → ℝ} (hf : Measurable f) :
    truncSetIntegral (T ⁻¹' B) (f ∘ T) =ᵐ[ℓ.poissonLaw]
      truncSetIntegral B f ∘ poissonSuspensionShift T := by
  have hBmT : MeasurableSet (T ⁻¹' B) := hBm.preimage hT.measurable
  filter_upwards [ae_integrableOn_of_measure_lt_top ℓ hBmT
      (by rwa [hT.measure_preimage hBm.nullMeasurableSet]) (hf.comp hT.measurable),
    hT.poissonSuspension.quasiMeasurePreserving.ae (ae_integrableOn_of_measure_lt_top ℓ hBm hBℓ hf)]
    with θ ⟨h1θ, hi1⟩ ⟨h2θ, hi2⟩
  dsimp only [Function.comp_apply]
  rw [truncSetIntegral_eq_setIntegral (hf.comp hT.measurable) h1θ hi1,
    truncSetIntegral_eq_setIntegral hf h2θ hi2, poissonSuspensionShift_def,
    ← integral_indicator hBm, ← integral_indicator hBmT,
    show (T ⁻¹' B).indicator (f ∘ T) = fun x ↦ B.indicator f (T x) from
      funext fun x ↦ by by_cases hx : T x ∈ B <;> simp [hx],
    integral_map hT.measurable.aemeasurable (hf.indicator hBm).aestronglyMeasurable]

/-- **Suspension equivariance** (`eq:equivar`): for any `ℓ`-preserving map `T` and Poisson
integrable `f`, $I_\ell(f \circ T) = I_\ell(f) \circ T^*$ $\ell^*$-almost surely. -/
theorem poissonIntegral_comp_measurePreserving (ℓ : Measure L) [SigmaFinite ℓ] {T : L → L}
    (hT : MeasurePreserving T ℓ ℓ) {f : L → ℝ} (hf : IsPoissonIntegrable f ℓ) :
    poissonIntegral ℓ (f ∘ T) =ᵐ[ℓ.poissonLaw]
      poissonIntegral ℓ f ∘ poissonSuspensionShift T := by
  have hfT := hf.comp_measurePreserving hT; have hS := hT.poissonSuspension
  have hsmall : smallJumpIntegral ℓ (f ∘ T) =ᵐ[ℓ.poissonLaw]
      smallJumpIntegral ℓ f ∘ poissonSuspensionShift T := by
    have h2 : Tendsto (fun n ↦ eLpNorm ((compTruncInt ℓ (smallSet f n) f -
        smallJumpIntegral ℓ f) ∘ poissonSuspensionShift T) 2 ℓ.poissonLaw) atTop (𝓝 0) :=
      (tendsto_smallJumpIntegral ℓ hf).congr fun n ↦ (eLpNorm_comp_measurePreserving
        ((measurable_compTruncInt ℓ (measurableSet_smallSet hf.measurable n) hf.measurable).sub
          (measurable_smallJumpIntegral ℓ f)).aestronglyMeasurable hS).symm
    have heq_n (n : ℕ) : compTruncInt ℓ (smallSet (f ∘ T) n) (f ∘ T) =ᵐ[ℓ.poissonLaw]
        compTruncInt ℓ (smallSet f n) f ∘ poissonSuspensionShift T := by
      have hmean : ∫ x in T ⁻¹' smallSet f n, f (T x) ∂ℓ = ∫ x in smallSet f n, f x ∂ℓ := by
        rw [← integral_indicator ((measurableSet_smallSet hf.measurable n).preimage hT.measurable),
          ← integral_indicator (measurableSet_smallSet hf.measurable n),
          show (T ⁻¹' smallSet f n).indicator (fun x ↦ f (T x)) =
            fun x ↦ (smallSet f n).indicator f (T x) from
            funext fun x ↦ by by_cases hx : T x ∈ smallSet f n <;> simp [hx],
          ← integral_map hT.measurable.aemeasurable (by rw [hT.map_eq]; exact
            (hf.integrable_indicator_abs_gt_le_one (ε := (2 : ℝ)⁻¹ ^ n)
              (by positivity)).aestronglyMeasurable), hT.map_eq]
      filter_upwards [truncSetIntegral_map_eq_ae ℓ hT (measurableSet_smallSet hf.measurable n)
        (smallSet_lt_top hf n) hf.measurable] with θ hθ
      dsimp only [Function.comp_apply, compTruncInt] at hθ ⊢
      rw [show smallSet (f ∘ T) n = T ⁻¹' smallSet f n from rfl, hθ, hmean]
    exact ae_eq_of_tendsto_eLpNorm_sub ℓ.poissonLaw (tendsto_smallJumpIntegral ℓ hfT)
      (h2.congr fun n ↦ eLpNorm_congr_ae ((heq_n n).mono fun θ hθ ↦ by simp [hθ]))
  filter_upwards [hsmall, truncSetIntegral_map_eq_ae ℓ hT
    (measurableSet_lt measurable_const (measurable_abs_fun hf.measurable))
    (hf.measure_abs_gt_lt_top zero_lt_one) hf.measurable] with θ h1 h2
  rw [poissonIntegral_def ℓ hfT, poissonIntegral_def ℓ hf]
  simp only [Function.comp_apply] at h1 h2 ⊢
  rw [h1, show {x | 1 < |f (T x)|} = T ⁻¹' {a | 1 < |f a|} from rfl, h2]

/-- **Finite-intensity evaluation**: when `[IsFiniteMeasure ℓ]`, $I_\ell(f)$ agrees $\ell^*$-a.s.
with $\theta \mapsto \int f \, d\theta - \int_{\{|f| \le 1\}} f \, d\ell$. -/
theorem poissonIntegral_ae_eq_of_isFiniteMeasure (ℓ : Measure L) [IsFiniteMeasure ℓ]
    {f : L → ℝ} (hf : IsPoissonIntegrable f ℓ) :
    poissonIntegral ℓ f =ᵐ[ℓ.poissonLaw]
      fun θ ↦ ∫ x, f x ∂θ - ∫ x, ({y | |f y| ≤ 1}.indicator f) x ∂ℓ := by
  let S : Set L := {y | |f y| ≤ 1}; let B : Set L := {y | 1 < |f y|}
  have hSm : MeasurableSet S := measurableSet_le (measurable_abs_fun hf.measurable) measurable_const
  have hBm : MeasurableSet B := measurableSet_lt measurable_const (measurable_abs_fun hf.measurable)
  filter_upwards [smallJumpIntegral_ae_eq_compTruncInt ℓ hf hSm (measure_lt_top _ _)
      (fun _ hx ↦ hx) (fun _ hx _ ↦ hx),
    ae_integrableOn_of_measure_lt_top ℓ MeasurableSet.univ (measure_lt_top ℓ Set.univ)
      hf.measurable] with θ hs ⟨hθU, hiU⟩
  have hun : S ∪ B = Set.univ := by ext x; exact ⟨fun _ ↦ trivial, fun _ ↦ le_or_gt |f x| 1⟩
  have hdisj : Disjoint S B := Set.disjoint_left.mpr fun x h1 h2 ↦
    not_lt.mpr (show |f x| ≤ 1 from h1) h2
  have hiS := hiU.mono_set (Set.subset_univ S); have hiB := hiU.mono_set (Set.subset_univ B)
  have hsplit : ∫ x, f x ∂θ = (∫ x in S, f x ∂θ) + ∫ x in B, f x ∂θ := by
    rw [← setIntegral_univ, ← hun, setIntegral_union hdisj hBm hiS hiB]
  rw [poissonIntegral_def ℓ hf]; dsimp only
  rw [hs, compTruncInt, truncSetIntegral_eq_setIntegral hf.measurable
      ((measure_mono (Set.subset_univ _)).trans_lt hθU) hiS,
    truncSetIntegral_eq_setIntegral hf.measurable
      ((measure_mono (Set.subset_univ _)).trans_lt hθU) hiB,
    hsplit, integral_indicator hSm]; ring

/-- **Empty-configuration evaluation**: for a finite intensity measure `ℓ`, on
`{θ | θ Set.univ = 0}` the stochastic integral $I_\ell(f)$ equals
$-\int_{\{|f| \le 1\}} f \, d\ell$ almost surely. -/
theorem poissonIntegral_ae_eq_neg_of_univ_eq_zero (ℓ : Measure L) [IsFiniteMeasure ℓ]
    {f : L → ℝ} (hf : IsPoissonIntegrable f ℓ) :
    ∀ᵐ θ ∂ℓ.poissonLaw, θ Set.univ = 0 →
      poissonIntegral ℓ f θ = -(∫ x, ({y | |f y| ≤ 1}.indicator f) x ∂ℓ) := by
  filter_upwards [poissonIntegral_ae_eq_of_isFiniteMeasure ℓ hf] with θ hθ huniv
  rw [hθ, Measure.measure_univ_eq_zero.mp huniv, integral_zero_measure, zero_sub]

/-- **Indicator evaluation**: for any measurable set `A` with `ℓ A < ⊤`,
$I_\ell(\mathbf{1}_A)(\theta) = \theta(A) - \ell(A)$ almost surely. -/
theorem poissonIntegral_indicator_one (ℓ : Measure L) [SigmaFinite ℓ] {A : Set L}
    (hA : MeasurableSet A) (hℓA : ℓ A < ⊤) :
    poissonIntegral ℓ (A.indicator 1) =ᵐ[ℓ.poissonLaw]
      fun θ ↦ (θ A).toReal - (ℓ A).toReal := by
  have hf := isPoissonIntegrable_indicator_one hA hℓA
  filter_upwards [smallJumpIntegral_ae_eq_compTruncInt ℓ hf hA hℓA
      (fun x _ ↦ by by_cases hx : x ∈ A <;> simp [hx])
      (fun x _ hx0 ↦ by by_contra hnot; exact hx0 (Set.indicator_of_notMem hnot _)),
    (isPoissonRandomMeasure_poissonLaw ℓ).ae_lt_top hA hℓA] with θ hs hθA
  dsimp only [id_eq] at hθA; rw [poissonIntegral_def ℓ hf]; dsimp only
  rw [show {x | 1 < |A.indicator (1 : L → ℝ) x|} = ∅ from
      Set.eq_empty_of_forall_notMem fun x ↦ by by_cases hx : x ∈ A <;> simp [hx],
    truncSetIntegral_eq_zero_of_measure_eq_zero (by simp), add_zero, hs, compTruncInt]
  have : IsFiniteMeasure (θ.restrict A) := isFiniteMeasure_restrict.mpr hθA.ne
  rw [truncSetIntegral_eq_setIntegral hf.measurable hθA (Integrable.of_mem_Icc 0 1
      hf.measurable.aemeasurable (ae_of_all _ fun x ↦ by by_cases hx : x ∈ A <;> simp [hx])),
    ← integral_indicator hA, ← integral_indicator hA]
  simp [Set.indicator_indicator, hA, measureReal_def]

private lemma truncSetIntegral_add_ae_eq (ℓ : Measure L) [SigmaFinite ℓ] (A : Set L)
    {B : Set L} (hBm : MeasurableSet B) (hBℓ : ℓ B < ⊤) {f : L → ℝ} (hf : Measurable f) :
    (fun p : Measure L × Measure L ↦ truncSetIntegral B f (p.1 + p.2)) =ᵐ[
        (ℓ.restrict A).poissonLaw.prod (ℓ.restrict Aᶜ).poissonLaw]
      fun p ↦ truncSetIntegral B f p.1 + truncSetIntegral B f p.2 := by
  let ℓ' := ℓ.restrict A; let ℓ'' := ℓ.restrict Aᶜ
  filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae (ae_integrableOn_of_measure_lt_top
      ℓ' hBm (hBℓ.trans_le' (Measure.restrict_le_self _)) hf),
    measurePreserving_snd.quasiMeasurePreserving.ae (ae_integrableOn_of_measure_lt_top
      ℓ'' hBm (hBℓ.trans_le' (Measure.restrict_le_self _)) hf)]
    with ⟨θ₁, θ₂⟩ ⟨h1θ, hi1⟩ ⟨h2θ, hi2⟩
  rw [truncSetIntegral_eq_setIntegral hf
      (by rw [add_apply]; exact ENNReal.add_lt_top.mpr ⟨h1θ, h2θ⟩) (hi1.add_measure hi2),
    truncSetIntegral_eq_setIntegral hf h1θ hi1, truncSetIntegral_eq_setIntegral hf h2θ hi2,
    Measure.restrict_add, integral_add_measure hi1 hi2]

/-- **Independent splitting under restriction**: for a measurable set `A : Set L` and
`IsPoissonIntegrable f ℓ`, $I_\ell(f)(\theta_1 + \theta_2) = I_{\ell|_A}(f)(\theta_1) +
I_{\ell|_{A^c}}(f)(\theta_2)$ almost surely under `(ℓ.restrict A).poissonLaw.prod
(ℓ.restrict Aᶜ).poissonLaw`. -/
theorem poissonIntegral_add_ae_eq_restrict (ℓ : Measure L) [SigmaFinite ℓ] {A : Set L}
    (hA : MeasurableSet A) {f : L → ℝ} (hf : IsPoissonIntegrable f ℓ) :
    poissonIntegral ℓ f ∘ (fun p : Measure L × Measure L ↦ p.1 + p.2) =ᵐ[
        (ℓ.restrict A).poissonLaw.prod (ℓ.restrict Aᶜ).poissonLaw]
      fun p ↦ poissonIntegral (ℓ.restrict A) f p.1 + poissonIntegral (ℓ.restrict Aᶜ) f p.2 := by
  let ℓ' := ℓ.restrict A; let ℓ'' := ℓ.restrict Aᶜ; let P := ℓ'.poissonLaw.prod ℓ''.poissonLaw
  have hadd_ℓ : ℓ' + ℓ'' = ℓ := Measure.restrict_add_restrict_compl hA
  have heq_law : (ℓ' + ℓ'').poissonLaw = ℓ.poissonLaw := by
    simpa only [Measure.map_id] using map_eq_poissonLaw
      (isPoissonRandomMeasure_of_laplaceFunctional measurable_id fun g hg ↦ by
        rw [Measure.laplaceFunctional_poissonLaw (ℓ' + ℓ'') hg, hadd_ℓ])
  have hmp_sum : MeasurePreserving (fun p : Measure L × Measure L ↦ p.1 + p.2) P ℓ.poissonLaw :=
    ⟨measurable_add, by rw [MeasureTheory.poissonLaw_add_eq_map_add ℓ' ℓ'', heq_law]⟩
  have hf' := hf.restrict A; have hf'' := hf.restrict Aᶜ
  let u (n : ℕ) (p : Measure L × Measure L) : ℝ := compTruncInt ℓ (smallSet f n) f (p.1 + p.2)
  let d₁ (n : ℕ) (p : Measure L × Measure L) : ℝ :=
    compTruncInt ℓ' (smallSet f n) f p.1 - smallJumpIntegral ℓ' f p.1
  let d₂ (n : ℕ) (p : Measure L × Measure L) : ℝ :=
    compTruncInt ℓ'' (smallSet f n) f p.2 - smallJumpIntegral ℓ'' f p.2
  have heq_n (n : ℕ) : u n =ᵐ[P] fun p ↦
      compTruncInt ℓ' (smallSet f n) f p.1 + compTruncInt ℓ'' (smallSet f n) f p.2 := by
    have hSn := measurableSet_smallSet hf.measurable n
    have hmean : ∫ x in smallSet f n, f x ∂ℓ =
        (∫ x in smallSet f n, f x ∂ℓ') + ∫ x in smallSet f n, f x ∂ℓ'' := by
      rw [← hadd_ℓ, Measure.restrict_add, integral_add_measure
        ((integrable_indicator_iff hSn).mp (hf'.integrable_indicator_abs_gt_le_one
          (ε := (2 : ℝ)⁻¹ ^ n) (by positivity)))
        ((integrable_indicator_iff hSn).mp (hf''.integrable_indicator_abs_gt_le_one
          (ε := (2 : ℝ)⁻¹ ^ n) (by positivity)))]
    filter_upwards [truncSetIntegral_add_ae_eq ℓ A hSn (smallSet_lt_top hf n) hf.measurable]
      with p hp
    dsimp only [u, compTruncInt] at hp ⊢; rw [hp, hmean]; ring
  have hsmall : (fun p : Measure L × Measure L ↦ smallJumpIntegral ℓ f (p.1 + p.2)) =ᵐ[P]
      fun p ↦ smallJumpIntegral ℓ' f p.1 + smallJumpIntegral ℓ'' f p.2 := by
    have ht_of {μ : Measure L} [SigmaFinite μ] {proj : Measure L × Measure L → Measure L}
        (hproj : MeasurePreserving proj P μ.poissonLaw) (hμf : IsPoissonIntegrable f μ) :
        Tendsto (fun n ↦ eLpNorm ((fun p ↦ compTruncInt μ (smallSet f n) f (proj p)) -
          fun p ↦ smallJumpIntegral μ f (proj p)) 2 P) atTop (𝓝 0) :=
      (tendsto_smallJumpIntegral μ hμf).congr fun n ↦ (eLpNorm_comp_measurePreserving
        ((measurable_compTruncInt μ (measurableSet_smallSet hf.measurable n) hf.measurable).sub
          (measurable_smallJumpIntegral μ f)).aestronglyMeasurable hproj).symm
    refine ae_eq_of_tendsto_eLpNorm_sub P (ht_of hmp_sum hf)
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using (ht_of measurePreserving_fst hf').add (ht_of measurePreserving_snd hf''))
        (fun _ ↦ bot_le) fun n ↦ ?_)
    rw [eLpNorm_congr_ae (g := d₁ n + d₂ n) ((heq_n n).mono fun p hp ↦ by
      dsimp only [Pi.sub_apply, Pi.add_apply, u, d₁, d₂] at hp ⊢; rw [hp]; ring)]
    exact eLpNorm_add_le (f := d₁ n) (g := d₂ n) (by norm_num)
  have hlarge := truncSetIntegral_add_ae_eq ℓ A
    (measurableSet_lt measurable_const (measurable_abs_fun hf.measurable))
    (hf.measure_abs_gt_lt_top zero_lt_one) hf.measurable
  filter_upwards [hsmall, hlarge] with p hs hl
  rw [Function.comp_apply, poissonIntegral_def ℓ hf, poissonIntegral_def ℓ' hf',
    poissonIntegral_def ℓ'' hf'']; dsimp only; rw [hs, hl]; ring

/-- Positive witness on Borel `ℝ`: `id` is Poisson integrable under `Measure.dirac 1`. -/
theorem exists_isPoissonIntegrable_dirac_real :
    IsPoissonIntegrable (id : ℝ → ℝ) (Measure.dirac (1 : ℝ)) :=
  isPoissonIntegrable_of_isFiniteMeasure measurable_id

/-- Infinite-intensity non-$L^1$ positive witness on Borel `ℝ`: `(Ioi 1).indicator (fun x ↦ x⁻¹)`
is Poisson integrable under `volume`, even though it is not `volume`-integrable. -/
theorem exists_isPoissonIntegrable_not_integrable_real :
    IsPoissonIntegrable ((Ioi (1 : ℝ)).indicator (fun x ↦ x⁻¹)) (volume : Measure ℝ) ∧
      ¬ Integrable ((Ioi (1 : ℝ)).indicator (fun x ↦ x⁻¹)) (volume : Measure ℝ) := by
  let f : ℝ → ℝ := (Ioi (1 : ℝ)).indicator (fun x ↦ x⁻¹)
  have hm : Measurable f := measurable_inv.indicator measurableSet_Ioi
  refine ⟨isPoissonIntegrable_iff_integrable.mpr ⟨hm, ?_⟩, fun hint ↦
    not_integrableOn_Ioi_rpow_of_neg_one_le (a := 1) (s := -1) le_rfl (hint.integrableOn.congr_fun
      (fun _ hx ↦ by simp [Real.rpow_neg_one, Set.mem_Ioi.mp hx]) measurableSet_Ioi)⟩
  refine ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1)
    zero_lt_one).integrable_indicator measurableSet_Ioi).mono'
    (((measurable_abs_fun hm).pow_const 2).min measurable_const).aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (le_min (sq_nonneg _) zero_le_one)]
  by_cases hx : 1 < x
  · simp only [Set.mem_Ioi, hx, Set.indicator_of_mem]
    refine (min_le_left _ _).trans_eq ?_
    rw [sq_abs, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg (zero_lt_one.trans hx).le]; norm_num
  · simp [hx]

/-- Negative witness on Borel `ℝ`: the constant function `1` is not Poisson integrable under
infinite Lebesgue measure `volume`. -/
theorem not_isPoissonIntegrable_const_one_volume_real :
    ¬ IsPoissonIntegrable (fun _ : ℝ ↦ (1 : ℝ)) (volume : Measure ℝ) := by
  intro h; have hlt := h.lintegral_lt_top; simp at hlt

end PropertiesAndWitnesses

end ProbabilityTheory
