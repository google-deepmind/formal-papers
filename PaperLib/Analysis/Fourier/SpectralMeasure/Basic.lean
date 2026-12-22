module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs

import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
import Mathlib.MeasureTheory.Measure.TotalVariation.Basic

/-!
# Fourier Transforms of Measures and Spectral Pairs

Foundational harmonic analysis of finite Borel measures on `EuclideanSpace ℝ (Fin d)`:

1. Exponential characters $e_\xi(x) = e^{-2\pi i \langle \xi, x \rangle}$ (`MeasureTheory.expChar`)
   and measure Fourier transform $\widehat{\mu}(\xi) = \int e_\xi(x)\,\mathrm{d}\mu(x)$
   (`MeasureTheory.fourierMeasure`), bridged to `MeasureTheory.charFun` with algebraic,
   convolution, pushforward, continuity, weak-convergence, uniqueness, and total-variation
   perturbation bounds.
2. $L^2(\mu)$ exponential classes (`MeasureTheory.expCharLp`), automatic countability of orthogonal
   exponential families (`MeasureTheory.countable_of_orthonormal_expCharLp`), spectral pairs and
   measures (`MeasureTheory.IsSpectralPair`, `MeasureTheory.IsSpectralMeasure`), `HilbertBasis`
   equivalence, and translation invariance.
3. Parseval sum $Q_{\mu,\Lambda}(\xi) = \sum_{\lambda \in \Lambda} |\widehat{\mu}(\xi+\lambda)|^2$
   (`MeasureTheory.spectralSum`), Bessel's inequality, and the Jorgensen–Pedersen criterion
   (`MeasureTheory.isSpectralPair_iff_spectralSum_eq_one`).
4. Discrete examples and non-vacuity witnesses: Dirac spectral pairs, a uniform two-point spectral
   measure on `EuclideanSpace ℝ (Fin d)` (`[NeZero d]`), a non-spectrum singleton witness, and a
   non-spectral unbalanced two-point probability measure.

## Main declarations

* `expChar`, `fourierMeasure`, `fourierMeasure_eq_charFun`, `fourierMeasure_uniformOn_finset`,
  `fourierMeasure_conv`, `fourierMeasure_map_continuousLinearMap`, `continuous_fourierMeasure`,
  `tendsto_fourierMeasure_of_tendsto_probabilityMeasure`, `Measure.ext_of_fourierMeasure`,
  `norm_fourierMeasure_sub_le_tvDist`
* `expCharLp`, `inner_expCharLp`, `norm_expCharLp`, `countable_of_orthonormal_expCharLp`,
  `IsSpectralPair`, `IsSpectralMeasure`, `isSpectralPair_iff_exists_hilbertBasis`
* `spectralSum`, `spectralSum_le_one_of_orthonormal`, `summable_of_spectralSum_eq_one`,
  `isSpectralPair_iff_spectralSum_eq_one`,
  `isSpectralPair_iff_isProbabilityMeasure_and_spectralSum_eq_one`,
  `IsSpectralPair.image_add_right`, `IsSpectralPair.image_add_left`, `IsSpectralPair.map_add_const`
* `isSpectralPair_dirac_singleton`, `isSpectralMeasure_dirac`, `isSpectralPair_uniformOn_pair`,
  `isSpectralMeasure_uniformOn_pair`, `not_isSpectralPair_uniformOn_pair_singleton`,
  `not_isSpectralMeasure_unbalanced_pair`, `exists_isProbabilityMeasure_not_isSpectralMeasure`
-/

public section
noncomputable section

open Filter Set Topology
open scoped ENNReal InnerProductSpace RealInnerProductSpace ComplexConjugate

namespace MeasureTheory

/-! ### Exponential characters -/

section ExpChar

variable {d : ℕ}

/-- The exponential character `x ↦ exp (-2πi ⟪ξ, x⟫)` on `EuclideanSpace ℝ (Fin d)`. -/
@[expose] def expChar (ξ x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  Complex.exp (-(2 * Real.pi * Complex.I) * (⟪ξ, x⟫_ℝ : ℂ))

section Pair

variable (ξ x : EuclideanSpace ℝ (Fin d))

lemma expChar_def :
    expChar ξ x = Complex.exp (-(2 * Real.pi * Complex.I) * (⟪ξ, x⟫_ℝ : ℂ)) := rfl

@[simp] lemma norm_expChar : ‖expChar ξ x‖ = 1 := by
  rw [expChar_def, show -(2 * (Real.pi : ℂ) * Complex.I) * (⟪ξ, x⟫_ℝ : ℂ) =
    ((-(2 * Real.pi * ⟪ξ, x⟫_ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

@[simp] lemma expChar_ne_zero : expChar ξ x ≠ 0 := Complex.exp_ne_zero _

@[simp] lemma expChar_zero_left : expChar 0 x = 1 := by simp [expChar_def]

@[simp] lemma expChar_zero_right : expChar ξ 0 = 1 := by simp [expChar_def]

lemma expChar_comm : expChar ξ x = expChar x ξ := by simp [expChar_def, real_inner_comm]

@[simp] lemma star_expChar : star (expChar ξ x) = expChar (-ξ) x := by
  rw [expChar_def, expChar_def, Complex.star_def, ← Complex.exp_conj]; congr 1
  simp only [inner_neg_left, Complex.ofReal_neg, map_mul, map_neg, map_ofNat, Complex.conj_ofReal,
    Complex.conj_I]; ring

lemma expChar_neg_left : expChar (-ξ) x = star (expChar ξ x) := (star_expChar ξ x).symm

lemma expChar_neg_right : expChar ξ (-x) = star (expChar ξ x) := by
  rw [expChar_comm, expChar_neg_left, expChar_comm]
end Pair

lemma expChar_add_left (ξ₁ ξ₂ x : EuclideanSpace ℝ (Fin d)) :
    expChar (ξ₁ + ξ₂) x = expChar ξ₁ x * expChar ξ₂ x := by
  simp only [expChar_def, inner_add_left, Complex.ofReal_add, mul_add, Complex.exp_add]

lemma expChar_add_right (ξ x₁ x₂ : EuclideanSpace ℝ (Fin d)) :
    expChar ξ (x₁ + x₂) = expChar ξ x₁ * expChar ξ x₂ := by
  simp only [expChar_def, inner_add_right, Complex.ofReal_add, mul_add, Complex.exp_add]

lemma star_mul_expChar (ξ₁ ξ₂ x : EuclideanSpace ℝ (Fin d)) :
    star (expChar ξ₁ x) * expChar ξ₂ x = expChar (ξ₂ - ξ₁) x := by
  rw [star_expChar, ← expChar_add_left, neg_add_eq_sub]

lemma expChar_sub_left (ξ₁ ξ₂ x : EuclideanSpace ℝ (Fin d)) :
    expChar (ξ₁ - ξ₂) x = expChar ξ₁ x * star (expChar ξ₂ x) := by
  rw [star_expChar, ← expChar_add_left, sub_eq_add_neg]

@[fun_prop] lemma continuous_expChar (ξ : EuclideanSpace ℝ (Fin d)) : Continuous (expChar ξ) := by
  unfold expChar; fun_prop

@[fun_prop] lemma measurable_expChar (ξ : EuclideanSpace ℝ (Fin d)) : Measurable (expChar ξ) :=
  (continuous_expChar ξ).measurable

/-- Exponential characters are integrable with respect to any finite Borel measure. -/
lemma integrable_expChar {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ]
    (ξ : EuclideanSpace ℝ (Fin d)) : Integrable (expChar ξ) μ :=
  (integrable_const (1 : ℝ)).mono' (measurable_expChar ξ).aestronglyMeasurable
    (ae_of_all μ fun _ ↦ by simp)

end ExpChar

/-! ### Measure Fourier transform -/

section FourierMeasure

variable {d : ℕ}

/-- The Fourier transform of a Borel measure `μ` on `EuclideanSpace ℝ (Fin d)`:
`fourierMeasure μ ξ = ∫ x, exp (-2πi ⟪ξ, x⟫) ∂μ`. -/
@[expose] def fourierMeasure (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (ξ : EuclideanSpace ℝ (Fin d)) : ℂ := ∫ x, expChar ξ x ∂μ

section BasicAPI
variable (μ : Measure (EuclideanSpace ℝ (Fin d)))
lemma fourierMeasure_def (ξ : EuclideanSpace ℝ (Fin d)) :
    fourierMeasure μ ξ = ∫ x, expChar ξ x ∂μ := rfl

/-- Bridge between `fourierMeasure` and Mathlib's `charFun`. -/
@[simp] lemma fourierMeasure_eq_charFun (ξ : EuclideanSpace ℝ (Fin d)) :
    fourierMeasure μ ξ = charFun μ (-(2 * Real.pi) • ξ) := by
  rw [fourierMeasure_def, charFun_apply]; congr 1; ext x
  rw [expChar_def, neg_smul, inner_neg_right, inner_smul_right, real_inner_comm]
  congr 1; push_cast; ring

lemma fourierMeasure_zero : fourierMeasure μ 0 = (μ.real Set.univ : ℂ) := by simp

lemma fourierMeasure_zero_eq_one [IsProbabilityMeasure μ] : fourierMeasure μ 0 = 1 := by simp

lemma norm_fourierMeasure_le (ξ : EuclideanSpace ℝ (Fin d)) :
    ‖fourierMeasure μ ξ‖ ≤ μ.real Set.univ := by
  rw [fourierMeasure_eq_charFun]; exact norm_charFun_le _

lemma norm_fourierMeasure_le_one [IsProbabilityMeasure μ] (ξ : EuclideanSpace ℝ (Fin d)) :
    ‖fourierMeasure μ ξ‖ ≤ 1 := by rw [fourierMeasure_eq_charFun]; exact norm_charFun_le_one _

lemma fourierMeasure_neg (ξ : EuclideanSpace ℝ (Fin d)) :
    fourierMeasure μ (-ξ) = star (fourierMeasure μ ξ) := by simp

/-- Translating a measure by `a` multiplies its Fourier transform by `expChar ξ a`. -/
lemma fourierMeasure_map_add_const (a ξ : EuclideanSpace ℝ (Fin d)) :
    fourierMeasure (μ.map (· + a)) ξ = expChar ξ a * fourierMeasure μ ξ := by
  rw [fourierMeasure_def, fourierMeasure_def,
    integral_map (measurable_add_const a).aemeasurable (measurable_expChar ξ).aestronglyMeasurable,
    ← integral_const_mul]
  congr 1; ext x; rw [expChar_add_right, mul_comm]

/-- The Fourier transform of a finite Borel measure is continuous. -/
@[fun_prop] lemma continuous_fourierMeasure [IsFiniteMeasure μ] :
    Continuous (fourierMeasure μ) := by
  refine continuous_of_dominated (bound := fun _ ↦ (1 : ℝ))
    (fun ξ ↦ (measurable_expChar ξ).aestronglyMeasurable)
    (fun _ ↦ ae_of_all μ fun _ ↦ by simp) (integrable_const 1) (ae_of_all μ fun x ↦ ?_)
  have : (fun ξ ↦ expChar ξ x) = expChar x := funext fun ξ ↦ expChar_comm ξ x
  rw [this]; exact continuous_expChar x
end BasicAPI

lemma fourierMeasure_zero_measure (ξ : EuclideanSpace ℝ (Fin d)) :
    fourierMeasure (0 : Measure (EuclideanSpace ℝ (Fin d))) ξ = 0 := by simp

lemma fourierMeasure_dirac (x ξ : EuclideanSpace ℝ (Fin d)) :
    fourierMeasure (Measure.dirac x) ξ = expChar ξ x := by rw [fourierMeasure_def, integral_dirac]

lemma fourierMeasure_add {μ ν : Measure (EuclideanSpace ℝ (Fin d))}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (ξ : EuclideanSpace ℝ (Fin d)) :
    fourierMeasure (μ + ν) ξ = fourierMeasure μ ξ + fourierMeasure ν ξ :=
  integral_add_measure (integrable_expChar ξ) (integrable_expChar ξ)

lemma fourierMeasure_smul (c : ℝ≥0∞) (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (ξ : EuclideanSpace ℝ (Fin d)) :
    fourierMeasure (c • μ) ξ = (c.toReal : ℂ) * fourierMeasure μ ξ := by
  simp only [fourierMeasure_def, integral_smul_measure, Complex.real_smul]

private lemma finset_sum_measure_apply {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (t : Set α) : (∑ i ∈ s, μ i) t = ∑ i ∈ s, μ i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- The Fourier transform of a finite weighted sum of Dirac measures. -/
lemma fourierMeasure_finset_sum_dirac {ι : Type*} (s : Finset ι) (w : ι → ℝ≥0∞)
    (hw : ∀ i ∈ s, w i ≠ ⊤) (x : ι → EuclideanSpace ℝ (Fin d)) (ξ : EuclideanSpace ℝ (Fin d)) :
    fourierMeasure (∑ i ∈ s, w i • Measure.dirac (x i)) ξ =
      ∑ i ∈ s, (w i).toReal * expChar ξ (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hws : ∀ i ∈ s, w i ≠ ⊤ := fun i hi ↦ hw i (Finset.mem_insert_of_mem hi)
    have : IsFiniteMeasure (w a • Measure.dirac (x a)) :=
      ⟨by simp [lt_top_iff_ne_top, hw a (Finset.mem_insert_self a s)]⟩
    have : IsFiniteMeasure (∑ i ∈ s, w i • Measure.dirac (x i)) := by
      refine ⟨?_⟩; rw [finset_sum_measure_apply]
      exact ENNReal.sum_lt_top.mpr fun i hi ↦ by simp [lt_top_iff_ne_top, hws i hi]
    rw [Finset.sum_insert ha, Finset.sum_insert ha, fourierMeasure_add, fourierMeasure_smul,
      fourierMeasure_dirac, ih hws]

private lemma uniformOn_finset_eq_smul_sum_dirac {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (A : Finset α) :
    ProbabilityTheory.uniformOn (A : Set α) = (A.card : ℝ≥0∞)⁻¹ • ∑ a ∈ A, Measure.dirac a := by
  classical
  ext s hs
  rw [ProbabilityTheory.uniformOn, ProbabilityTheory.cond_apply A.measurableSet,
    Measure.count_apply_finset, smul_apply, finset_sum_measure_apply, smul_eq_mul]
  congr 1
  have hf : ((A.filter (· ∈ s) : Finset α) : Set α) = (A : Set α) ∩ s := by ext x; simp
  rw [← hf, Measure.count_apply_finset, Finset.card_filter, Nat.cast_sum]
  exact Finset.sum_congr rfl fun a _ ↦ by
    by_cases ha : a ∈ s <;> simp [Measure.dirac_apply' _ hs, ha]

/-- The Fourier transform of the uniform probability measure on a nonempty finite set `A`. -/
lemma fourierMeasure_uniformOn_finset (A : Finset (EuclideanSpace ℝ (Fin d))) (hA : A.Nonempty)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    fourierMeasure (ProbabilityTheory.uniformOn (A : Set (EuclideanSpace ℝ (Fin d)))) ξ =
      (A.card : ℂ)⁻¹ * ∑ a ∈ A, expChar ξ a := by
  rw [uniformOn_finset_eq_smul_sum_dirac, fourierMeasure_smul]
  have hsum : fourierMeasure (∑ a ∈ A, Measure.dirac a) ξ = ∑ a ∈ A, expChar ξ a := by
    simpa using fourierMeasure_finset_sum_dirac A (fun _ ↦ 1) (fun _ _ ↦ ENNReal.one_ne_top) id ξ
  have hpos : (0 : ℝ) < A.card := Nat.cast_pos.mpr hA.card_pos
  rw [hsum, show ((A.card : ℝ≥0∞)⁻¹).toReal = (A.card : ℝ)⁻¹ by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_inv_of_pos hpos,
      ENNReal.toReal_ofReal (inv_nonneg.mpr hpos.le)], Complex.ofReal_inv, Complex.ofReal_natCast]

/-- The Fourier transform turns convolution of finite Borel measures into pointwise
multiplication. -/
lemma fourierMeasure_conv {μ ν : Measure (EuclideanSpace ℝ (Fin d))}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (ξ : EuclideanSpace ℝ (Fin d)) :
    fourierMeasure (μ ∗ ν) ξ = fourierMeasure μ ξ * fourierMeasure ν ξ := by
  simp only [fourierMeasure_eq_charFun, charFun_conv]

/-- Pushforward of a measure under a continuous linear map pulls the Fourier variable back by
the Hilbert-space adjoint. -/
lemma fourierMeasure_map_continuousLinearMap {m : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin m)))
    (T : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin d)) (ξ : EuclideanSpace ℝ (Fin d)) :
    fourierMeasure (μ.map T) ξ = fourierMeasure μ (T.adjoint ξ) := by
  rw [fourierMeasure_def, fourierMeasure_def,
    integral_map T.measurable.aemeasurable (measurable_expChar ξ).aestronglyMeasurable]
  congr 1; ext x; simp only [expChar_def, ContinuousLinearMap.adjoint_inner_left]

/-- Weak convergence of probability measures implies pointwise convergence of Fourier
transforms. -/
lemma tendsto_fourierMeasure_of_tendsto_probabilityMeasure {ι : Type*} {l : Filter ι}
    {μ : ι → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}
    {μ₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}
    (h : Tendsto μ l (𝓝 μ₀)) (ξ : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun i ↦ fourierMeasure (μ i : Measure (EuclideanSpace ℝ (Fin d))) ξ) l
      (𝓝 (fourierMeasure (μ₀ : Measure (EuclideanSpace ℝ (Fin d))) ξ)) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ] at h
  simpa only [fourierMeasure_eq_charFun, charFun_eq_integral_innerProbChar] using
    h (BoundedContinuousFunction.innerProbChar (-(2 * Real.pi) • ξ))

/-- Two finite Borel measures on `EuclideanSpace ℝ (Fin d)` with the same Fourier transform are
equal. -/
theorem Measure.ext_of_fourierMeasure {μ ν : Measure (EuclideanSpace ℝ (Fin d))}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (h : fourierMeasure μ = fourierMeasure ν) : μ = ν := by
  refine Measure.ext_of_charFun (funext fun t ↦ ?_)
  have hpi : -(2 * Real.pi) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero two_ne_zero Real.pi_ne_zero)
  have ht : -(2 * Real.pi) • ((-(2 * Real.pi))⁻¹ • t) = t := by
    rw [smul_smul, mul_inv_cancel₀ hpi, one_smul]
  rw [← ht, ← fourierMeasure_eq_charFun, ← fourierMeasure_eq_charFun, h]

/-- Total variation perturbation bound: the pointwise difference of Fourier transforms of two
finite Borel measures is bounded by `tvDist μ ν` (`|μ - ν|(univ)` in `[0, 2]` for probability
measures). -/
theorem norm_fourierMeasure_sub_le_tvDist {μ ν : Measure (EuclideanSpace ℝ (Fin d))}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (ξ : EuclideanSpace ℝ (Fin d)) :
    ‖fourierMeasure μ ξ - fourierMeasure ν ξ‖ ≤ tvDist μ ν := by
  have : μ.HaveLebesgueDecomposition ν := Measure.haveLebesgueDecomposition_of_sigmaFinite μ ν
  have hdecomp : μ = ν.withDensity (μ.rnDeriv ν) + μ.singularPart ν :=
    (Measure.rnDeriv_add_singularPart μ ν).symm
  have : IsFiniteMeasure (ν.withDensity (μ.rnDeriv ν)) :=
    ⟨((Measure.le_add_right le_rfl).trans_eq hdecomp.symm Set.univ).trans_lt (measure_lt_top μ _)⟩
  have : IsFiniteMeasure (μ.singularPart ν) :=
    ⟨((Measure.le_add_left le_rfl).trans_eq hdecomp.symm Set.univ).trans_lt (measure_lt_top μ _)⟩
  have hsplit : fourierMeasure μ ξ =
      fourierMeasure (ν.withDensity (μ.rnDeriv ν)) ξ + fourierMeasure (μ.singularPart ν) ξ := by
    conv_lhs => rw [hdecomp]
    exact fourierMeasure_add ξ
  have hint_rn : Integrable (fun x ↦ (μ.rnDeriv ν x).toReal • expChar ξ x) ν :=
    (Measure.integrable_toReal_rnDeriv (μ := μ) (ν := ν)).mono'
      ((Measure.measurable_rnDeriv μ ν).ennreal_toReal.smul
        (measurable_expChar ξ)).aestronglyMeasurable
      (ae_of_all ν fun x ↦ by simp [abs_of_nonneg ENNReal.toReal_nonneg])
  have hsub : fourierMeasure (ν.withDensity (μ.rnDeriv ν)) ξ - fourierMeasure ν ξ =
      ∫ x, ((μ.rnDeriv ν x).toReal - 1) • expChar ξ x ∂ν := by
    rw [fourierMeasure_def, integral_withDensity_eq_integral_toReal_smul
        (Measure.measurable_rnDeriv μ ν) (Measure.rnDeriv_lt_top μ ν) (expChar ξ),
      fourierMeasure_def, ← integral_sub hint_rn (integrable_expChar ξ)]
    congr 1; ext x; rw [sub_smul, one_smul]
  rw [tvDist_eq_integral_abs_rnDeriv_add_singularPart, hsplit, add_sub_right_comm]
  calc ‖(fourierMeasure (ν.withDensity (μ.rnDeriv ν)) ξ - fourierMeasure ν ξ) +
        fourierMeasure (μ.singularPart ν) ξ‖
      ≤ ‖fourierMeasure (ν.withDensity (μ.rnDeriv ν)) ξ - fourierMeasure ν ξ‖ +
          ‖fourierMeasure (μ.singularPart ν) ξ‖ := norm_add_le _ _
    _ ≤ (∫ x, ‖((μ.rnDeriv ν x).toReal - 1) • expChar ξ x‖ ∂ν) +
          (μ.singularPart ν).real Set.univ :=
        add_le_add (hsub ▸ norm_integral_le_integral_norm _) (norm_fourierMeasure_le _ _)
    _ = ∫ x, |1 - (μ.rnDeriv ν x).toReal| ∂ν + (μ.singularPart ν).real Set.univ := by
        congr 1; exact integral_congr_ae (ae_of_all ν fun x ↦ by
          dsimp only; rw [norm_smul, Real.norm_eq_abs, norm_expChar, mul_one, abs_sub_comm])

end FourierMeasure

/-! ### $L^2(\mu)$ exponential elements, spectral pairs, and spectral measures -/

section SpectralPair

variable {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))

/-- Every exponential character belongs to `L^p(μ)` for any finite Borel measure `μ` and any
exponent `p : ℝ≥0∞`. -/
lemma memLp_expChar [IsFiniteMeasure μ] (p : ℝ≥0∞) (ξ : EuclideanSpace ℝ (Fin d)) :
    MemLp (expChar ξ) p μ :=
  MemLp.of_bound (measurable_expChar ξ).aestronglyMeasurable 1 (ae_of_all μ fun _ ↦ by simp)

/-- The `L^2(μ)` equivalence class of the exponential character `expChar ξ`. -/
def expCharLp [IsFiniteMeasure μ] (ξ : EuclideanSpace ℝ (Fin d)) : Lp ℂ 2 μ :=
  (memLp_expChar μ 2 ξ).toLp (expChar ξ)

lemma expCharLp_ae_eq [IsFiniteMeasure μ] (ξ : EuclideanSpace ℝ (Fin d)) :
    (expCharLp μ ξ : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[μ] expChar ξ := MemLp.coeFn_toLp _

/-- The `L^2(μ)` inner product of two exponential classes equals the Fourier transform at their
difference `ξ₂ - ξ₁` (since Lean's inner product is conjugate-linear in the first argument). -/
lemma inner_expCharLp [IsFiniteMeasure μ] (ξ₁ ξ₂ : EuclideanSpace ℝ (Fin d)) :
    ⟪expCharLp μ ξ₁, expCharLp μ ξ₂⟫_ℂ = fourierMeasure μ (ξ₂ - ξ₁) := by
  rw [L2.inner_def, fourierMeasure_def]; refine integral_congr_ae ?_
  filter_upwards [expCharLp_ae_eq μ ξ₁, expCharLp_ae_eq μ ξ₂] with x h₁ h₂
  rw [h₁, h₂, RCLike.inner_apply, mul_comm, ← Complex.star_def, star_mul_expChar]

lemma norm_expCharLp_sq [IsFiniteMeasure μ] (ξ : EuclideanSpace ℝ (Fin d)) :
    ‖expCharLp μ ξ‖ ^ 2 = μ.real Set.univ := by
  have h : ⟪expCharLp μ ξ, expCharLp μ ξ⟫_ℂ = (μ.real Set.univ : ℂ) := by
    rw [inner_expCharLp, sub_self, fourierMeasure_zero]
  have hre := congrArg (RCLike.re (K := ℂ)) h
  rw [← InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ)] at hre; simpa using hre

lemma norm_expCharLp [IsFiniteMeasure μ] (ξ : EuclideanSpace ℝ (Fin d)) :
    ‖expCharLp μ ξ‖ = (μ.real Set.univ).sqrt := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_expCharLp_sq]

@[simp] lemma norm_expCharLp_eq_one [IsProbabilityMeasure μ] (ξ : EuclideanSpace ℝ (Fin d)) :
    ‖expCharLp μ ξ‖ = 1 := by simp [norm_expCharLp]

/-- An exponential family indexed by `Λ` is orthonormal in `L^2(μ)` (for a probability measure `μ`)
if and only if `fourierMeasure μ (l₂ - l₁) = 0` for all distinct `l₁, l₂ ∈ Λ`. -/
lemma orthonormal_expCharLp_iff [IsProbabilityMeasure μ] (Λ : Set (EuclideanSpace ℝ (Fin d))) :
    Orthonormal ℂ (fun l : Λ ↦ expCharLp μ l.val) ↔
      ∀ l₁ ∈ Λ, ∀ l₂ ∈ Λ, l₁ ≠ l₂ → fourierMeasure μ (l₂ - l₁) = 0 := by
  rw [orthonormal_iff_ite]
  refine ⟨fun h l₁ hl₁ l₂ hl₂ hne ↦ ?_, fun h l₁ l₂ ↦ ?_⟩
  · have hsub : (⟨l₁, hl₁⟩ : Λ) ≠ ⟨l₂, hl₂⟩ := fun heq ↦ hne (congrArg Subtype.val heq)
    simpa [hsub, inner_expCharLp] using h ⟨l₁, hl₁⟩ ⟨l₂, hl₂⟩
  · by_cases heq : l₁ = l₂
    · subst heq; simp
    · simp only [heq, ↓reduceIte, inner_expCharLp]
      exact h l₁.val l₁.property l₂.val l₂.property (fun hv ↦ heq (Subtype.ext hv))

/-- Any orthonormal family of exponential characters in `L^2(μ)` for a Borel probability measure
`μ` on `EuclideanSpace ℝ (Fin d)` is uniformly discrete and therefore countable. -/
theorem countable_of_orthonormal_expCharLp [IsProbabilityMeasure μ]
    {Λ : Set (EuclideanSpace ℝ (Fin d))}
    (h : Orthonormal ℂ (fun l : Λ ↦ expCharLp μ l.val)) : Λ.Countable := by
  obtain ⟨δ, hδ, hball⟩ :=
    Metric.continuousAt_iff.mp (continuous_fourierMeasure μ).continuousAt (1 / 2) (by norm_num)
  have hsep : ∀ l₁ ∈ Λ, ∀ l₂ ∈ Λ, l₁ ≠ l₂ → δ ≤ dist l₁ l₂ := fun l₁ hl₁ l₂ hl₂ hne ↦ by
    by_contra hlt; push Not at hlt
    have hclose := hball (by simpa [dist_eq_norm, norm_sub_rev] using hlt : dist (l₂ - l₁) 0 < δ)
    rw [(orthonormal_expCharLp_iff μ Λ).mp h l₁ hl₁ l₂ hl₂ hne,
      fourierMeasure_zero_eq_one, dist_zero_left, norm_one] at hclose
    linarith
  have : DiscreteTopology Λ := by
    rw [discreteTopology_iff_isOpen_singleton]; intro l
    have heq : ({l} : Set Λ) = Metric.ball l δ := by
      ext x; refine ⟨by rintro rfl; simpa using hδ, fun hx ↦ ?_⟩
      by_contra hne
      exact not_lt_of_ge (hsep x.val x.property l.val l.property (fun hv ↦ hne (Subtype.ext hv))) hx
    rw [heq]; exact Metric.isOpen_ball
  exact (TopologicalSpace.separableSpace_iff_countable (α := Λ)).mp inferInstance

/-- `(μ, Λ)` is a spectral pair if `μ` is a Borel probability measure on `EuclideanSpace ℝ (Fin d)`,
`Λ` is countable, and `{expCharLp μ l : l ∈ Λ}` forms an orthonormal basis in `L^2(μ)`. -/
@[expose] def IsSpectralPair (Λ : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∃ hμ : IsProbabilityMeasure μ,
    have : IsFiniteMeasure μ := ⟨by rw [hμ.measure_univ]; exact ENNReal.one_lt_top⟩
    Λ.Countable ∧ Orthonormal ℂ (fun l : Λ ↦ expCharLp μ l.val) ∧
      (Submodule.span ℂ (Set.range fun l : Λ ↦ expCharLp μ l.val)).topologicalClosure = ⊤

lemma isSpectralPair_iff_exists (Λ : Set (EuclideanSpace ℝ (Fin d))) :
    IsSpectralPair μ Λ ↔
      ∃ hμ : IsProbabilityMeasure μ,
        have : IsFiniteMeasure μ := ⟨by rw [hμ.measure_univ]; exact ENNReal.one_lt_top⟩
        Λ.Countable ∧ Orthonormal ℂ (fun l : Λ ↦ expCharLp μ l.val) ∧
          (Submodule.span ℂ (Set.range fun l : Λ ↦ expCharLp μ l.val)).topologicalClosure = ⊤ :=
  Iff.rfl

lemma isSpectralPair_iff [hμ : IsProbabilityMeasure μ] (Λ : Set (EuclideanSpace ℝ (Fin d))) :
    IsSpectralPair μ Λ ↔
      Λ.Countable ∧ Orthonormal ℂ (fun l : Λ ↦ expCharLp μ l.val) ∧
        (Submodule.span ℂ (Set.range fun l : Λ ↦ expCharLp μ l.val)).topologicalClosure = ⊤ :=
  ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hμ, h⟩⟩

/-- A probability measure `μ` and subset `Λ` form a spectral pair if and only if the exponential
characters `{expCharLp μ l : l ∈ Λ}` are the basis vectors of a `HilbertBasis` of `Lp ℂ 2 μ`. -/
theorem isSpectralPair_iff_exists_hilbertBasis [IsProbabilityMeasure μ]
    (Λ : Set (EuclideanSpace ℝ (Fin d))) :
    IsSpectralPair μ Λ ↔ ∃ b : HilbertBasis Λ ℂ (Lp ℂ 2 μ), ∀ l : Λ, b l = expCharLp μ l.val := by
  rw [isSpectralPair_iff]
  refine ⟨fun ⟨_, horth, hdense⟩ ↦
    ⟨HilbertBasis.mk horth hdense.ge, fun l ↦ congrFun (HilbertBasis.coe_mk horth hdense.ge) l⟩,
    fun ⟨b, hb⟩ ↦ ?_⟩
  have hfun : (fun l : Λ ↦ expCharLp μ l.val) = (b : Λ → Lp ℂ 2 μ) := funext fun l ↦ (hb l).symm
  have horth : Orthonormal ℂ (fun l : Λ ↦ expCharLp μ l.val) := hfun ▸ b.orthonormal
  exact ⟨countable_of_orthonormal_expCharLp μ horth, horth, hfun ▸ b.dense_span⟩

/-- A Borel measure `μ` on `EuclideanSpace ℝ (Fin d)` is a spectral measure if it admits at least
one spectrum `Λ` making `(μ, Λ)` a spectral pair. -/
@[expose] def IsSpectralMeasure : Prop := ∃ Λ, IsSpectralPair μ Λ

lemma isSpectralMeasure_iff : IsSpectralMeasure μ ↔ ∃ Λ, IsSpectralPair μ Λ := Iff.rfl

section Projections
variable {μ} {Λ : Set (EuclideanSpace ℝ (Fin d))}
lemma IsSpectralPair.isProbabilityMeasure (h : IsSpectralPair μ Λ) : IsProbabilityMeasure μ := h.1

lemma IsSpectralPair.countable (h : IsSpectralPair μ Λ) : Λ.Countable := h.2.1

lemma IsSpectralPair.orthonormal [IsProbabilityMeasure μ] (h : IsSpectralPair μ Λ) :
    Orthonormal ℂ (fun l : Λ ↦ expCharLp μ l.val) := ((isSpectralPair_iff μ Λ).mp h).2.1

lemma IsSpectralPair.dense_span [IsProbabilityMeasure μ] (h : IsSpectralPair μ Λ) :
    (Submodule.span ℂ (Set.range fun l : Λ ↦ expCharLp μ l.val)).topologicalClosure = ⊤ :=
  ((isSpectralPair_iff μ Λ).mp h).2.2

lemma IsSpectralMeasure.isProbabilityMeasure (h : IsSpectralMeasure μ) :
    IsProbabilityMeasure μ := let ⟨_, hΛ⟩ := h; hΛ.isProbabilityMeasure
end Projections

end SpectralPair

/-! ### Parseval sum and the Jorgensen–Pedersen theorem -/

section SpectralSum

variable {d : ℕ}

section SumAPI
variable (μ : Measure (EuclideanSpace ℝ (Fin d)))
/-- The spectral (Parseval) sum `Q_{μ,Λ}(ξ) = ∑' l : Λ, ‖fourierMeasure μ (ξ + l)‖ ^ 2`. -/
@[expose] def spectralSum (Λ : Set (EuclideanSpace ℝ (Fin d)))
    (ξ : EuclideanSpace ℝ (Fin d)) : ℝ := ∑' l : Λ, ‖fourierMeasure μ (ξ + l.val)‖ ^ 2

lemma spectralSum_def (Λ : Set (EuclideanSpace ℝ (Fin d))) (ξ : EuclideanSpace ℝ (Fin d)) :
    spectralSum μ Λ ξ = ∑' l : Λ, ‖fourierMeasure μ (ξ + l.val)‖ ^ 2 := rfl

@[simp] lemma spectralSum_empty (ξ : EuclideanSpace ℝ (Fin d)) :
    spectralSum μ ∅ ξ = 0 := by simp [spectralSum_def]

lemma spectralSum_nonneg (Λ : Set (EuclideanSpace ℝ (Fin d))) (ξ : EuclideanSpace ℝ (Fin d)) :
    0 ≤ spectralSum μ Λ ξ := tsum_nonneg fun _ ↦ sq_nonneg _

lemma spectralSum_singleton (l ξ : EuclideanSpace ℝ (Fin d)) :
    spectralSum μ {l} ξ = ‖fourierMeasure μ (ξ + l)‖ ^ 2 := by
  rw [spectralSum_def, tsum_fintype, Fintype.sum_unique]; rfl

lemma spectralSum_eq_sum_of_finset (A : Finset (EuclideanSpace ℝ (Fin d)))
    (ξ : EuclideanSpace ℝ (Fin d)) :
    spectralSum μ (A : Set (EuclideanSpace ℝ (Fin d))) ξ =
      ∑ a ∈ A, ‖fourierMeasure μ (ξ + a)‖ ^ 2 := by
  rw [spectralSum_def, tsum_fintype]
  exact Finset.sum_coe_sort A (fun a ↦ ‖fourierMeasure μ (ξ + a)‖ ^ 2)

lemma spectralSum_eq_sum_of_finite {Λ : Set (EuclideanSpace ℝ (Fin d))} (hΛ : Λ.Finite)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    spectralSum μ Λ ξ = ∑ a ∈ hΛ.toFinset, ‖fourierMeasure μ (ξ + a)‖ ^ 2 := by
  conv_lhs => rw [← hΛ.coe_toFinset]
  exact spectralSum_eq_sum_of_finset μ hΛ.toFinset ξ

lemma spectralSum_image_add_right (Λ : Set (EuclideanSpace ℝ (Fin d)))
    (l₀ ξ : EuclideanSpace ℝ (Fin d)) :
    spectralSum μ ((· + l₀) '' Λ) ξ = spectralSum μ Λ (ξ + l₀) := by
  rw [spectralSum_def, spectralSum_def]
  let e : Λ ≃ (· + l₀) '' Λ := Equiv.Set.image (· + l₀) Λ (add_left_injective l₀)
  rw [← e.tsum_eq]; congr 1; ext l
  change ‖fourierMeasure μ (ξ + (l.val + l₀))‖ ^ 2 = ‖fourierMeasure μ (ξ + l₀ + l.val)‖ ^ 2
  rw [show ξ + (l.val + l₀) = ξ + l₀ + l.val by abel]

lemma spectralSum_image_add_left (Λ : Set (EuclideanSpace ℝ (Fin d)))
    (l₀ ξ : EuclideanSpace ℝ (Fin d)) :
    spectralSum μ ((l₀ + ·) '' Λ) ξ = spectralSum μ Λ (ξ + l₀) := by
  have himg : (l₀ + ·) '' Λ = (· + l₀) '' Λ := by ext x; simp [add_comm]
  rw [himg, spectralSum_image_add_right]
end SumAPI

private lemma norm_inner_expCharLp_neg (μ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsFiniteMeasure μ] (l ξ : EuclideanSpace ℝ (Fin d)) :
    ‖⟪expCharLp μ l, expCharLp μ (-ξ)⟫_ℂ‖ = ‖fourierMeasure μ (ξ + l)‖ := by
  rw [inner_expCharLp, show -ξ - l = -(ξ + l) by abel, fourierMeasure_neg, norm_star]

/-- Bessel summability for an orthonormal exponential family in `L^2(μ)`. -/
lemma summable_norm_fourierMeasure_sq_of_orthonormal
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ]
    {Λ : Set (EuclideanSpace ℝ (Fin d))}
    (h : Orthonormal ℂ (fun l : Λ ↦ expCharLp μ l.val)) (ξ : EuclideanSpace ℝ (Fin d)) :
    Summable fun l : Λ ↦ ‖fourierMeasure μ (ξ + l.val)‖ ^ 2 := by
  simpa only [norm_inner_expCharLp_neg] using h.inner_products_summable (expCharLp μ (-ξ))

/-- Bessel's inequality for an orthonormal exponential family in `L^2(μ)` for a finite measure. -/
lemma spectralSum_le_measureReal_of_orthonormal
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ]
    {Λ : Set (EuclideanSpace ℝ (Fin d))}
    (h : Orthonormal ℂ (fun l : Λ ↦ expCharLp μ l.val)) (ξ : EuclideanSpace ℝ (Fin d)) :
    spectralSum μ Λ ξ ≤ μ.real Set.univ := by
  rw [spectralSum_def]
  simpa only [norm_inner_expCharLp_neg, norm_expCharLp_sq] using
    h.tsum_inner_products_le (expCharLp μ (-ξ))

/-- Bessel's inequality for an orthonormal exponential family in `L^2(μ)` for a probability
measure. -/
lemma spectralSum_le_one_of_orthonormal
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    {Λ : Set (EuclideanSpace ℝ (Fin d))}
    (h : Orthonormal ℂ (fun l : Λ ↦ expCharLp μ l.val)) (ξ : EuclideanSpace ℝ (Fin d)) :
    spectralSum μ Λ ξ ≤ 1 := by simpa using spectralSum_le_measureReal_of_orthonormal h ξ

/-- Whenever `spectralSum μ Λ ξ = 1`, the underlying series is necessarily summable (preventing
totalized `tsum` vanishing). -/
lemma summable_of_spectralSum_eq_one {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {Λ : Set (EuclideanSpace ℝ (Fin d))} {ξ : EuclideanSpace ℝ (Fin d)}
    (h : spectralSum μ Λ ξ = 1) : Summable fun l : Λ ↦ ‖fourierMeasure μ (ξ + l.val)‖ ^ 2 := by
  by_contra hns; rw [spectralSum_def, tsum_eq_zero_of_not_summable hns] at h; norm_num at h

/-- If `spectralSum μ Λ ξ = 1` for every `ξ`, then `{expCharLp μ l : l ∈ Λ}` is orthonormal in
`L^2(μ)`. -/
lemma orthonormal_of_spectralSum_eq_one {μ : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure μ] {Λ : Set (EuclideanSpace ℝ (Fin d))}
    (h : ∀ ξ, spectralSum μ Λ ξ = 1) : Orthonormal ℂ (fun l : Λ ↦ expCharLp μ l.val) := by
  classical
  rw [orthonormal_expCharLp_iff]; intro l₁ hl₁ l₂ hl₂ hne
  let a : Λ := ⟨l₁, hl₁⟩; let b : Λ := ⟨l₂, hl₂⟩
  have hab : a ≠ b := fun heq ↦ hne (congrArg Subtype.val heq)
  have hle : ∑ l ∈ ({a, b} : Finset Λ), ‖fourierMeasure μ (-l₁ + l.val)‖ ^ 2 ≤
      spectralSum μ Λ (-l₁) :=
    (summable_of_spectralSum_eq_one (h (-l₁))).sum_le_tsum {a, b} fun _ _ ↦ sq_nonneg _
  rw [Finset.sum_pair hab, h (-l₁)] at hle
  have ha1 : ‖fourierMeasure μ (-l₁ + a.val)‖ ^ 2 = 1 := by simp [a]
  have hsq : ‖fourierMeasure μ (-l₁ + l₂)‖ ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
  rw [neg_add_eq_sub] at hsq; exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)

private lemma pythagorean_finset_sum_sub {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {ι : Type*} {v : ι → E} (hv : Orthonormal ℂ v)
    (s : Finset ι) (x : E) :
    ‖x - ∑ i ∈ s, ⟪v i, x⟫_ℂ • v i‖ ^ 2 = ‖x‖ ^ 2 - ∑ i ∈ s, ‖⟪v i, x⟫_ℂ‖ ^ 2 := by
  have h₂ : (∑ i ∈ s, ∑ j ∈ s, ⟪v i, x⟫_ℂ * ⟪x, v j⟫_ℂ * ⟪v j, v i⟫_ℂ) =
      ∑ k ∈ s, ⟪v k, x⟫_ℂ * ⟪x, v k⟫_ℂ := hv.inner_left_right_finset
  have h₃ : ∀ z : ℂ, RCLike.re (z * conj z) = ‖z‖ ^ 2 := fun z ↦ by
    simp only [RCLike.mul_conj]; norm_cast
  rw [@norm_sub_sq ℂ, sub_add]
  simp only [@InnerProductSpace.norm_sq_eq_re_inner ℂ E, inner_sum, sum_inner]
  simp only [inner_smul_right, two_mul, inner_smul_left, inner_conj_symm, ← mul_assoc, h₂,
    add_sub_cancel_right, sub_right_inj]
  simp only [map_sum, ← inner_conj_symm x, ← h₃]

private lemma ae_eq_zero_of_forall_integral_real_mul_expChar_eq_zero
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ]
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : Integrable u μ)
    (hzero : ∀ ξ, ∫ x, (u x : ℂ) * expChar ξ x ∂μ = 0) : u =ᵐ[μ] 0 := by
  let fPos := fun x ↦ ENNReal.ofReal (u x)
  let fNeg := fun x ↦ ENNReal.ofReal (-u x)
  have hfP : AEMeasurable fPos μ := hu.aemeasurable.ennreal_ofReal
  have hfN : AEMeasurable fNeg μ := hu.neg.aemeasurable.ennreal_ofReal
  have hfin : ∀ v : EuclideanSpace ℝ (Fin d) → ℝ, Integrable v μ →
      ∫⁻ x, ENNReal.ofReal (v x) ∂μ ≠ ⊤ := fun v hv ↦ ne_of_lt <| (lintegral_mono fun x ↦
    (ENNReal.ofReal_le_ofReal (le_abs_self _)).trans_eq
      (by rw [← Real.norm_eq_abs, ofReal_norm])).trans_lt hv.2
  have hfinP := hfin u hu; have hfinN := hfin (-u) hu.neg
  have : IsFiniteMeasure (μ.withDensity fPos) := isFiniteMeasure_withDensity hfinP
  have : IsFiniteMeasure (μ.withDensity fNeg) := isFiniteMeasure_withDensity hfinN
  have hint : ∀ (f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞), AEMeasurable f μ → ∫⁻ x, f x ∂μ ≠ ⊤ →
      ∀ ξ, Integrable (fun x ↦ (f x).toReal • expChar ξ x) μ := fun f hfm hff ξ ↦
    (integrable_toReal_of_lintegral_ne_top hfm hff).mono'
      (hfm.ennreal_toReal.aestronglyMeasurable.smul (measurable_expChar ξ).aestronglyMeasurable)
      (ae_of_all μ fun _ ↦ by simp [abs_of_nonneg ENNReal.toReal_nonneg])
  have hF : fourierMeasure (μ.withDensity fPos) = fourierMeasure (μ.withDensity fNeg) := by
    ext ξ
    rw [fourierMeasure_def, fourierMeasure_def,
      integral_withDensity_eq_integral_toReal_smul₀ hfP (ae_of_all μ fun _ ↦ ENNReal.ofReal_lt_top),
      integral_withDensity_eq_integral_toReal_smul₀ hfN (ae_of_all μ fun _ ↦ ENNReal.ofReal_lt_top),
      ← sub_eq_zero, ← integral_sub (hint fPos hfP hfinP ξ) (hint fNeg hfN hfinN ξ),
      show (fun x ↦ (fPos x).toReal • expChar ξ x - (fNeg x).toReal • expChar ξ x) =
        fun x ↦ (u x : ℂ) * expChar ξ x by
          ext x; rw [← sub_smul, Complex.real_smul]; congr 1; norm_cast
          simp only [fPos, fNeg, ENNReal.toReal_ofReal']
          rcases le_total 0 (u x) with hx | hx <;> simp [hx],
      hzero ξ]
  filter_upwards [(withDensity_eq_iff_of_sigmaFinite hfP hfN).mp
    (Measure.ext_of_fourierMeasure hF)] with x hx
  have htr : max (u x) 0 = max (-u x) 0 := by
    simpa only [fPos, fNeg, ENNReal.toReal_ofReal'] using congrArg ENNReal.toReal hx
  change u x = 0
  rcases le_total 0 (u x) with hux | hux <;> simp [hux] at htr <;> linarith

private lemma ae_eq_zero_of_forall_integral_mul_expChar_eq_zero
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ]
    {g : EuclideanSpace ℝ (Fin d) → ℂ} (hg : Integrable g μ)
    (hzero : ∀ ξ, ∫ x, g x * expChar ξ x ∂μ = 0) : g =ᵐ[μ] 0 := by
  have hgc : Integrable (fun x ↦ star (g x)) μ :=
    Complex.conjCLE.toContinuousLinearMap.integrable_comp hg
  have hint : ∀ h : EuclideanSpace ℝ (Fin d) → ℂ, Integrable h μ →
      ∀ ξ, Integrable (fun x ↦ h x * expChar ξ x) μ := fun h hh ξ ↦
    hh.norm.mono' (hh.aestronglyMeasurable.mul (measurable_expChar ξ).aestronglyMeasurable)
      (ae_of_all μ fun _ ↦ by simp)
  have hconj : ∀ ξ, ∫ x, star (g x) * expChar ξ x ∂μ = 0 := fun ξ ↦ by
    have h := congrArg star (hzero (-ξ))
    simp only [star_zero, Complex.star_def, ← integral_conj, map_mul] at h
    simpa only [← Complex.star_def, star_expChar, neg_neg] using h
  have hre : (fun x ↦ (g x).re) =ᵐ[μ] 0 := by
    refine ae_eq_zero_of_forall_integral_real_mul_expChar_eq_zero hg.re fun ξ ↦ ?_
    have hsum : ∫ x, (g x * expChar ξ x + star (g x) * expChar ξ x) ∂μ = 0 := by
      rw [integral_add (hint g hg ξ) (hint _ hgc ξ), hzero ξ, hconj ξ, add_zero]
    rw [show (fun x ↦ g x * expChar ξ x + star (g x) * expChar ξ x) =
      fun x ↦ (2 : ℂ) * (((g x).re : ℂ) * expChar ξ x) by
        ext x; rw [Complex.star_def, ← add_mul, Complex.add_conj]; push_cast; ring,
      integral_const_mul] at hsum
    exact (mul_eq_zero.mp hsum).resolve_left two_ne_zero
  have him : (fun x ↦ (g x).im) =ᵐ[μ] 0 := by
    refine ae_eq_zero_of_forall_integral_real_mul_expChar_eq_zero hg.im fun ξ ↦ ?_
    have hdiff : ∫ x, (g x * expChar ξ x - star (g x) * expChar ξ x) ∂μ = 0 := by
      rw [integral_sub (hint g hg ξ) (hint _ hgc ξ), hzero ξ, hconj ξ, sub_zero]
    rw [show (fun x ↦ g x * expChar ξ x - star (g x) * expChar ξ x) =
      fun x ↦ (2 * Complex.I) * (((g x).im : ℂ) * expChar ξ x) by
        ext x; rw [Complex.star_def, ← sub_mul, Complex.sub_conj]; push_cast; ring,
      integral_const_mul] at hdiff
    exact (mul_eq_zero.mp hdiff).resolve_left (mul_ne_zero two_ne_zero Complex.I_ne_zero)
  filter_upwards [hre, him] with x hrx hix using Complex.ext hrx hix

/-- **Jorgensen–Pedersen Theorem.** A Borel probability measure `μ` on `EuclideanSpace ℝ (Fin d)`
and a subset `Λ` form a spectral pair if and only if the Parseval sum satisfies
`spectralSum μ Λ ξ = 1` for every `ξ : EuclideanSpace ℝ (Fin d)`. -/
theorem isSpectralPair_iff_spectralSum_eq_one (μ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure μ] (Λ : Set (EuclideanSpace ℝ (Fin d))) :
    IsSpectralPair μ Λ ↔ ∀ ξ, spectralSum μ Λ ξ = 1 := by
  constructor
  · intro h ξ
    obtain ⟨b, hb⟩ := (isSpectralPair_iff_exists_hilbertBasis μ Λ).mp h
    have hre := Complex.reCLM.hasSum
      (b.hasSum_inner_mul_inner (expCharLp μ (-ξ)) (expCharLp μ (-ξ)))
    have hterm : ∀ l : Λ, (⟪expCharLp μ (-ξ), b l⟫_ℂ * ⟪b l, expCharLp μ (-ξ)⟫_ℂ).re =
        ‖fourierMeasure μ (ξ + l.val)‖ ^ 2 := fun l ↦ by
      rw [hb l, ← inner_conj_symm (expCharLp μ (-ξ)) (expCharLp μ l.val), mul_comm,
        Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq, norm_inner_expCharLp_neg]
    have h1 : (⟪expCharLp μ (-ξ), expCharLp μ (-ξ)⟫_ℂ).re = 1 := by
      rw [inner_expCharLp, sub_self, fourierMeasure_zero_eq_one]; simp
    simp only [Complex.reCLM_apply, hterm, h1] at hre
    exact hre.tsum_eq
  · intro hQ
    have horth := orthonormal_of_spectralSum_eq_one hQ
    rw [isSpectralPair_iff]
    refine ⟨countable_of_orthonormal_expCharLp μ horth, horth, ?_⟩
    set S := Submodule.span ℂ (Set.range fun l : Λ ↦ expCharLp μ l.val)
    have hmem : ∀ ξ, expCharLp μ ξ ∈ S.topologicalClosure := fun ξ ↦ by
      have hhas : HasSum (fun l : Λ ↦ ‖⟪expCharLp μ l.val, expCharLp μ ξ⟫_ℂ‖ ^ 2) 1 := by
        have h' : HasSum (fun l : Λ ↦ ‖fourierMeasure μ (-ξ + l.val)‖ ^ 2) 1 := by
          rw [← hQ (-ξ), spectralSum_def]
          exact (summable_of_spectralSum_eq_one (hQ (-ξ))).hasSum
        exact h'.congr_fun fun l ↦ by
          have hn := norm_inner_expCharLp_neg μ l.val (-ξ); rw [neg_neg] at hn; rw [hn]
      change expCharLp μ ξ ∈ closure (S : Set (Lp ℂ 2 μ))
      rw [Metric.mem_closure_iff]; intro ε hε
      obtain ⟨s, hs⟩ := Metric.tendsto_atTop.mp hhas (ε ^ 2) (sq_pos_of_pos hε)
      refine ⟨∑ l ∈ s, ⟪expCharLp μ l.val, expCharLp μ ξ⟫_ℂ • expCharLp μ l.val,
        Submodule.sum_mem S fun l _ ↦ Submodule.smul_mem S _ (Submodule.subset_span ⟨l, rfl⟩), ?_⟩
      have hpyth := pythagorean_finset_sum_sub horth s (expCharLp μ ξ)
      rw [norm_expCharLp_eq_one, one_pow] at hpyth
      have hs' := hs s le_rfl; rw [Real.dist_eq, abs_sub_comm] at hs'
      have hdist : dist (expCharLp μ ξ)
          (∑ l ∈ s, ⟪expCharLp μ l.val, expCharLp μ ξ⟫_ℂ • expCharLp μ l.val) ^ 2 < ε ^ 2 := by
        rw [dist_eq_norm, hpyth]; exact lt_of_le_of_lt (le_abs_self _) hs'
      nlinarith [dist_nonneg (x := expCharLp μ ξ)
        (y := ∑ l ∈ s, ⟪expCharLp μ l.val, expCharLp μ ξ⟫_ℂ • expCharLp μ l.val)]
    rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]; intro f hf
    have hf' : f ∈ S.topologicalClosureᗮ := by rwa [Submodule.orthogonal_closure]
    have hzero : ∀ ξ, ∫ x, star ((f : EuclideanSpace ℝ (Fin d) → ℂ) x) * expChar ξ x ∂μ = 0 :=
      fun ξ ↦ by
        have h0 : ⟪f, expCharLp μ ξ⟫_ℂ = 0 := by
          rw [← inner_conj_symm, (Submodule.mem_orthogonal _ _).mp hf' (expCharLp μ ξ) (hmem ξ),
            map_zero]
        rw [L2.inner_def] at h0
        refine (integral_congr_ae ?_).symm.trans h0
        filter_upwards [expCharLp_ae_eq μ ξ] with x hx
        rw [hx, RCLike.inner_apply, mul_comm, ← Complex.star_def]
    have hae := ae_eq_zero_of_forall_integral_mul_expChar_eq_zero
      (Complex.conjCLE.toContinuousLinearMap.integrable_comp ((Lp.memLp f).integrable one_le_two))
      hzero
    exact Lp.ext_iff.mpr <| by
      filter_upwards [hae, Lp.coeFn_zero ℂ 2 μ] with x hx h0; rw [h0]; exact star_eq_zero.mp hx

/-- Unbundled Jorgensen–Pedersen characterization without assuming `IsProbabilityMeasure μ` as a
typeclass. -/
theorem isSpectralPair_iff_isProbabilityMeasure_and_spectralSum_eq_one
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (Λ : Set (EuclideanSpace ℝ (Fin d))) :
    IsSpectralPair μ Λ ↔ IsProbabilityMeasure μ ∧ ∀ ξ, spectralSum μ Λ ξ = 1 :=
  ⟨fun h ↦ by
    have := h.isProbabilityMeasure
    exact ⟨‹_›, (isSpectralPair_iff_spectralSum_eq_one μ Λ).mp h⟩,
   fun ⟨_, hQ⟩ ↦ (isSpectralPair_iff_spectralSum_eq_one μ Λ).mpr hQ⟩

section Translations
variable {μ : Measure (EuclideanSpace ℝ (Fin d))} {Λ : Set (EuclideanSpace ℝ (Fin d))}

/-- Right translation of a spectrum preserves spectral pairs. -/
theorem IsSpectralPair.image_add_right (h : IsSpectralPair μ Λ) (l₀ : EuclideanSpace ℝ (Fin d)) :
    IsSpectralPair μ ((· + l₀) '' Λ) := by
  have := h.isProbabilityMeasure
  rw [isSpectralPair_iff_spectralSum_eq_one] at h ⊢
  intro ξ; rw [spectralSum_image_add_right]; exact h (ξ + l₀)

/-- Left translation of a spectrum preserves spectral pairs. -/
theorem IsSpectralPair.image_add_left (h : IsSpectralPair μ Λ) (l₀ : EuclideanSpace ℝ (Fin d)) :
    IsSpectralPair μ ((l₀ + ·) '' Λ) := by
  have := h.isProbabilityMeasure
  rw [isSpectralPair_iff_spectralSum_eq_one] at h ⊢
  intro ξ; rw [spectralSum_image_add_left]; exact h (ξ + l₀)

/-- Translating a measure preserves its spectra. -/
theorem IsSpectralPair.map_add_const (h : IsSpectralPair μ Λ) (a : EuclideanSpace ℝ (Fin d)) :
    IsSpectralPair (μ.map (· + a)) Λ := by
  have hμ := h.isProbabilityMeasure
  have : IsProbabilityMeasure (μ.map (· + a)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_add_const a).aemeasurable).mpr hμ
  rw [isSpectralPair_iff_spectralSum_eq_one] at h ⊢
  intro ξ; rw [spectralSum_def]
  have heq : (fun l : Λ ↦ ‖fourierMeasure (μ.map (· + a)) (ξ + l.val)‖ ^ 2) =
      fun l : Λ ↦ ‖fourierMeasure μ (ξ + l.val)‖ ^ 2 := by
    ext l; rw [fourierMeasure_map_add_const, norm_mul, norm_expChar, one_mul]
  rw [heq]; exact h ξ

end Translations

end SpectralSum

/-! ### Discrete examples and non-vacuity witnesses -/

section Examples

variable {d : ℕ}

/-- Every Dirac measure forms a spectral pair with any singleton spectrum `{l}`. -/
theorem isSpectralPair_dirac_singleton (x l : EuclideanSpace ℝ (Fin d)) :
    IsSpectralPair (Measure.dirac x) {l} := by
  rw [isSpectralPair_iff_spectralSum_eq_one]
  intro ξ; rw [spectralSum_singleton, fourierMeasure_dirac, norm_expChar, one_pow]

/-- Every Dirac measure is a spectral measure. -/
theorem isSpectralMeasure_dirac (x : EuclideanSpace ℝ (Fin d)) :
    IsSpectralMeasure (Measure.dirac x) := ⟨{0}, isSpectralPair_dirac_singleton x 0⟩

section NontrivialDimension

variable [NeZero d]

private lemma single_zero_ne_zero : (EuclideanSpace.single (0 : Fin d) (1 : ℝ)) ≠ 0 := by
  intro h; have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v 0) h; simp at h0

private lemma expChar_half_single_zero :
    expChar ((1 / 2 : ℝ) • EuclideanSpace.single (0 : Fin d) (1 : ℝ))
      (EuclideanSpace.single (0 : Fin d) (1 : ℝ)) = -1 := by
  have hinner : ⟪(1 / 2 : ℝ) • EuclideanSpace.single (0 : Fin d) (1 : ℝ),
      EuclideanSpace.single (0 : Fin d) (1 : ℝ)⟫_ℝ = 1 / 2 := by
    rw [inner_smul_left, EuclideanSpace.inner_single_left]; simp
  rw [expChar_def, hinner, show -(2 * (Real.pi : ℂ) * Complex.I) * ((1 / 2 : ℝ) : ℂ) =
    -(Real.pi * Complex.I) by push_cast; ring, Complex.exp_neg, Complex.exp_pi_mul_I]
  norm_num

private lemma fourierMeasure_uniformOn_pair (ξ : EuclideanSpace ℝ (Fin d)) :
    fourierMeasure
      (ProbabilityTheory.uniformOn
        ({0, EuclideanSpace.single (0 : Fin d) (1 : ℝ)} : Set (EuclideanSpace ℝ (Fin d)))) ξ =
      (1 + expChar ξ (EuclideanSpace.single (0 : Fin d) (1 : ℝ))) / 2 := by
  classical
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single (0 : Fin d) (1 : ℝ)
  have hne : (0 : EuclideanSpace ℝ (Fin d)) ≠ e₀ := single_zero_ne_zero.symm
  let A : Finset (EuclideanSpace ℝ (Fin d)) := {0, e₀}
  have hcoe : (A : Set (EuclideanSpace ℝ (Fin d))) = {0, e₀} := by simp [A]
  rw [← hcoe, fourierMeasure_uniformOn_finset A ⟨0, by simp [A]⟩ ξ]
  simp only [A, Finset.card_pair hne, Finset.sum_pair hne, expChar_zero_right, Nat.cast_ofNat,
    div_eq_inv_mul]
  rfl

/-- Positive nontrivial witness: the uniform probability measure on `{0, e₀}` in
`EuclideanSpace ℝ (Fin d)` (`d ≥ 1`) has spectrum `{0, (1/2) • e₀}`. -/
theorem isSpectralPair_uniformOn_pair :
    IsSpectralPair
      (ProbabilityTheory.uniformOn
        ({0, EuclideanSpace.single (0 : Fin d) (1 : ℝ)} : Set (EuclideanSpace ℝ (Fin d))))
      {0, (1 / 2 : ℝ) • EuclideanSpace.single (0 : Fin d) (1 : ℝ)} := by
  classical
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single (0 : Fin d) (1 : ℝ)
  let μ := ProbabilityTheory.uniformOn ({0, e₀} : Set (EuclideanSpace ℝ (Fin d)))
  have : IsProbabilityMeasure μ :=
    ProbabilityTheory.isProbabilityMeasure_uniformOn (Set.toFinite _) ⟨0, by simp⟩
  rw [isSpectralPair_iff_spectralSum_eq_one]; intro ξ
  have hne : (0 : EuclideanSpace ℝ (Fin d)) ≠ (1 / 2 : ℝ) • e₀ := fun h ↦
    single_zero_ne_zero ((smul_eq_zero.mp h.symm).resolve_left (by norm_num))
  let L : Finset (EuclideanSpace ℝ (Fin d)) := {0, (1 / 2 : ℝ) • e₀}
  have hL : (L : Set (EuclideanSpace ℝ (Fin d))) = {0, (1 / 2 : ℝ) • e₀} := by simp [L]
  rw [← hL, spectralSum_eq_sum_of_finset, Finset.sum_pair hne,
    show fourierMeasure μ (ξ + 0) = (1 + expChar ξ e₀) / 2 by
      simpa [μ] using fourierMeasure_uniformOn_pair (d := d) ξ,
    show fourierMeasure μ (ξ + (1 / 2 : ℝ) • e₀) = (1 - expChar ξ e₀) / 2 by
      rw [fourierMeasure_uniformOn_pair (d := d), expChar_add_left, expChar_half_single_zero]; ring,
    norm_div, norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]
  have hp := parallelogram_law_with_norm (𝕜 := ℝ) (1 : ℂ) (expChar ξ e₀)
  rw [norm_one, norm_expChar] at hp
  linarith [div_pow ‖(1 : ℂ) + expChar ξ e₀‖ 2 2, div_pow ‖(1 : ℂ) - expChar ξ e₀‖ 2 2]

/-- The uniform probability measure on `{0, e₀}` in `EuclideanSpace ℝ (Fin d)` (`d ≥ 1`) is a
spectral measure. -/
theorem isSpectralMeasure_uniformOn_pair :
    IsSpectralMeasure
      (ProbabilityTheory.uniformOn
        ({0, EuclideanSpace.single (0 : Fin d) (1 : ℝ)} : Set (EuclideanSpace ℝ (Fin d)))) :=
  ⟨{0, (1 / 2 : ℝ) • EuclideanSpace.single (0 : Fin d) (1 : ℝ)}, isSpectralPair_uniformOn_pair⟩

/-- Negative witness: `{0}` is not a spectrum of the uniform two-point measure on `{0, e₀}`. -/
theorem not_isSpectralPair_uniformOn_pair_singleton :
    ¬ IsSpectralPair
      (ProbabilityTheory.uniformOn
        ({0, EuclideanSpace.single (0 : Fin d) (1 : ℝ)} : Set (EuclideanSpace ℝ (Fin d))))
      {0} := by
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single (0 : Fin d) (1 : ℝ)
  let μ := ProbabilityTheory.uniformOn ({0, e₀} : Set (EuclideanSpace ℝ (Fin d)))
  have : IsProbabilityMeasure μ :=
    ProbabilityTheory.isProbabilityMeasure_uniformOn (Set.toFinite _) ⟨0, by simp⟩
  intro h
  have hQ := ((isSpectralPair_iff_spectralSum_eq_one μ {0}).mp h) ((1 / 2 : ℝ) • e₀)
  rw [spectralSum_singleton, add_zero, fourierMeasure_uniformOn_pair (d := d),
    expChar_half_single_zero] at hQ
  norm_num at hQ

private lemma isProbabilityMeasure_unbalanced_pair :
    IsProbabilityMeasure
      ((1 / 3 : ℝ≥0∞) • Measure.dirac (0 : EuclideanSpace ℝ (Fin d)) +
        (2 / 3 : ℝ≥0∞) • Measure.dirac (EuclideanSpace.single (0 : Fin d) (1 : ℝ))) :=
  ⟨by simp only [add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
      rw [← ENNReal.add_div, show (1 : ℝ≥0∞) + 2 = 3 by norm_num,
        ENNReal.div_self (by norm_num) (by norm_num)]⟩

/-- Negative witness: the unbalanced two-point probability measure `(1/3) δ_0 + (2/3) δ_{e₀}` in
`EuclideanSpace ℝ (Fin d)` (`d ≥ 1`) is not a spectral measure. -/
theorem not_isSpectralMeasure_unbalanced_pair :
    ¬ IsSpectralMeasure
      ((1 / 3 : ℝ≥0∞) • Measure.dirac (0 : EuclideanSpace ℝ (Fin d)) +
        (2 / 3 : ℝ≥0∞) • Measure.dirac (EuclideanSpace.single (0 : Fin d) (1 : ℝ))) := by
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single (0 : Fin d) (1 : ℝ)
  let ν : Measure (EuclideanSpace ℝ (Fin d)) :=
    (1 / 3 : ℝ≥0∞) • Measure.dirac 0 + (2 / 3 : ℝ≥0∞) • Measure.dirac e₀
  have : IsProbabilityMeasure ν := isProbabilityMeasure_unbalanced_pair (d := d)
  have : IsFiniteMeasure ((1 / 3 : ℝ≥0∞) • Measure.dirac (0 : EuclideanSpace ℝ (Fin d))) :=
    ⟨by simp⟩
  have h23 : (2 / 3 : ℝ≥0∞) < ⊤ := ENNReal.div_lt_top (by norm_num) (by norm_num)
  have : IsFiniteMeasure ((2 / 3 : ℝ≥0∞) • Measure.dirac e₀) := ⟨by simpa using h23⟩
  have hF : ∀ ξ, fourierMeasure ν ξ = (1 / 3 : ℂ) + (2 / 3 : ℂ) * expChar ξ e₀ := fun ξ ↦ by
    simp only [ν, fourierMeasure_add, fourierMeasure_smul, fourierMeasure_dirac,
      expChar_zero_right, mul_one]
    rw [show ((1 / 3 : ℝ≥0∞).toReal : ℂ) = 1 / 3 by rw [ENNReal.toReal_div]; norm_num,
      show ((2 / 3 : ℝ≥0∞).toReal : ℂ) = 2 / 3 by rw [ENNReal.toReal_div]; norm_num]
  have hne0 : ∀ ξ, fourierMeasure ν ξ ≠ 0 := fun ξ h0 ↦ by
    have hnorm : ‖(2 / 3 : ℂ) * expChar ξ e₀‖ - ‖(1 / 3 : ℂ)‖ ≤
        ‖(2 / 3 : ℂ) * expChar ξ e₀ + (1 / 3 : ℂ)‖ := by
      simpa [sub_neg_eq_add, norm_neg] using
        norm_sub_norm_le ((2 / 3 : ℂ) * expChar ξ e₀) (-(1 / 3 : ℂ))
    rw [add_comm, ← hF ξ, h0, norm_zero, norm_mul, norm_expChar, mul_one] at hnorm
    linarith [show ‖(2 / 3 : ℂ)‖ = 2 / 3 by norm_num, show ‖(1 / 3 : ℂ)‖ = 1 / 3 by norm_num]
  rintro ⟨Λ, hΛ⟩
  have hQ := (isSpectralPair_iff_spectralSum_eq_one ν Λ).mp hΛ
  have hsub : Λ.Subsingleton := fun l₁ hl₁ l₂ hl₂ ↦ by
    by_contra hne
    exact hne0 (l₂ - l₁) ((orthonormal_expCharLp_iff ν Λ).mp hΛ.orthonormal l₁ hl₁ l₂ hl₂ hne)
  rcases hsub.eq_empty_or_singleton with rfl | ⟨l, rfl⟩
  · have h0 := hQ 0; simp at h0
  · have hval := hQ (-l + (1 / 2 : ℝ) • e₀)
    rw [spectralSum_singleton, show -l + (1 / 2 : ℝ) • e₀ + l = (1 / 2 : ℝ) • e₀ by abel,
      hF, expChar_half_single_zero, show (1 / 3 : ℂ) + (2 / 3 : ℂ) * (-1) = (-1 / 3 : ℂ) by ring,
      show ‖(-1 / 3 : ℂ)‖ = 1 / 3 by norm_num] at hval
    norm_num at hval

/-- Non-vacuity witness: for every positive dimension `d`, there exists a Borel probability
measure on `EuclideanSpace ℝ (Fin d)` that is not a spectral measure. -/
theorem exists_isProbabilityMeasure_not_isSpectralMeasure :
    ∃ μ : Measure (EuclideanSpace ℝ (Fin d)), IsProbabilityMeasure μ ∧ ¬ IsSpectralMeasure μ :=
  ⟨_, isProbabilityMeasure_unbalanced_pair, not_isSpectralMeasure_unbalanced_pair⟩

end NontrivialDimension
end Examples
end MeasureTheory
