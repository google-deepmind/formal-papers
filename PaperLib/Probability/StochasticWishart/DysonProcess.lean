module

public import PaperLib.Probability.StochasticWishart.WishartEnsemble
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.ProductMeasure

import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Independence.DisjointBlocks

/-!
# Concrete Gaussian and Ornstein–Uhlenbeck Dyson Arrays

This module constructs genuine concrete realizations of `DysonDivisionAlgebra`-valued random
matrix arrays over `ℝ`, `ℂ`, and `ℍ`:

- `ProbabilityTheory.dysonGaussianArray`, `ProbabilityTheory.dysonGaussianMeasure`: i.i.d.
  standard `𝔽`-Gaussian arrays with `N(0, 1/β)` real orthonormal coordinates;
- `ProbabilityTheory.dysonOUArray`, `ProbabilityTheory.dysonOUMeasure`,
  `ProbabilityTheory.ouStep`: stationary multi-time Ornstein–Uhlenbeck Dyson arrays with
  componentwise damping rates `θ : Fin (dysonDim 𝔽) → ℝ` along any monotone time tuple
  `s : Fin k → ℝ`.

We verify that both models satisfy `IsCoordIndependentDysonArray` /
`IsJointCoordIndepDysonArray`, `HasDysonEntryMoments`, `HasDysonFourthMoments`, and
`HasDysonCrossCovariances` (with `ρ i j u = exp (-θ u * |s i - s j|)` and
`c₂ i j = 1 + (2 / β²) * ∑ u, ρ i j u ^ 2`), including explicit specializations for `ℝ`, `ℂ`, and
`ℍ` as well as the negative witness `not_hasDysonEntryMoments_zero`.

## Main declarations

- `ProbabilityTheory.dysonCoordVar`: canonical coordinate variance `1 / β`.
- `ProbabilityTheory.DysonArraySpace`, `ProbabilityTheory.dysonGaussianMeasure`,
  `ProbabilityTheory.dysonGaussianArray`: i.i.d. standard `𝔽`-Gaussian Dyson arrays and their
  verification (`IsCoordIndependentDysonArray`, `IsIndependentDysonArray`,
  `HasDysonEntryMoments`, `HasDysonFourthMoments`), plus `not_hasDysonEntryMoments_zero`.
- `ProbabilityTheory.DysonOUArraySpace`, `ProbabilityTheory.dysonOUMeasure`,
  `ProbabilityTheory.ouStep`, `ProbabilityTheory.dysonOUArray`: stationary multi-time
  Ornstein–Uhlenbeck Dyson arrays over `ℝ`, `ℂ`, and `ℍ`, satisfying
  `IsJointCoordIndepDysonArray`, `IsJointDysonEntryArray`, `HasDysonEntryMoments`,
  `HasDysonFourthMoments`, `HasDysonCrossCovariances`, and
  `dysonOUArray_real_complex_quaternion_nonvacuity`.

## References

* Jeffrey Kuan, Zhengye Zhou, *Three-dimensional Gaussian fluctuations of spectra of overlapping
  stochastic Wishart matrices*, arXiv:2112.13728 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory Set
open scoped BigOperators ENNReal InnerProductSpace Matrix NNReal Quaternion RealInnerProductSpace

namespace ProbabilityTheory

/-! ### Coordinate variance and Gaussian moment helpers -/

section Helpers

/-- Canonical coordinate variance `1 / β` (`(dysonDim 𝔽)⁻¹`) for a Dyson division algebra. -/
noncomputable def dysonCoordVar (𝔽 : Type*) [DysonDivisionAlgebra 𝔽] : ℝ≥0 :=
  ((dysonDim 𝔽 : ℝ≥0))⁻¹

theorem dysonCoordVar_def (𝔽 : Type*) [DysonDivisionAlgebra 𝔽] :
    dysonCoordVar 𝔽 = ((dysonDim 𝔽 : ℝ≥0))⁻¹ := rfl

@[simp]
theorem coe_dysonCoordVar (𝔽 : Type*) [DysonDivisionAlgebra 𝔽] :
    (dysonCoordVar 𝔽 : ℝ) = 1 / (dysonDim 𝔽 : ℝ) := by
  simp [dysonCoordVar_def, one_div]

private lemma gaussianReal_even_moment {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {v : ℝ≥0}
    {X : Ω → ℝ} (hX : HasLaw X (gaussianReal 0 v) P) (n : ℕ) :
    Integrable (fun ω ↦ X ω ^ (2 * n)) P ∧
      ∫ ω, X ω ^ (2 * n) ∂P = (v : ℝ) ^ n * (Nat.doubleFactorial (2 * n - 1) : ℝ) := by
  have hint : Integrable (fun x : ℝ ↦ x ^ (2 * n)) (gaussianReal 0 v) := by
    have hmem := (memLp_id_gaussianReal' (μ := 0) (v := v) ((2 * n : ℕ) : ℝ≥0∞)
      (ENNReal.natCast_ne_top (2 * n))).integrable_norm_pow'
    dsimp only [id_eq] at hmem
    have heq : (fun x : ℝ ↦ ‖x‖ ^ (2 * n)) = fun x : ℝ ↦ x ^ (2 * n) := by
      ext1 x; rw [Real.norm_eq_abs, (even_two_mul n).pow_abs]
    rwa [heq] at hmem
  refine ⟨(integrable_map_measure (continuous_pow (2 * n)).aestronglyMeasurable
    hX.aemeasurable).mp (hX.map_eq.symm ▸ hint), ?_⟩
  have hcomp := integral_map (f := fun x : ℝ ↦ x ^ (2 * n)) hX.aemeasurable
    (continuous_pow (2 * n)).aestronglyMeasurable
  rw [hX.map_eq] at hcomp
  simpa using hcomp.symm.trans (by
    simpa using TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal 0 v n)

private lemma gaussianReal_odd_moment {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {v : ℝ≥0}
    {X : Ω → ℝ} (hX : HasLaw X (gaussianReal 0 v) P) (n : ℕ) :
    Integrable (fun ω ↦ X ω ^ (2 * n + 1)) P ∧ ∫ ω, X ω ^ (2 * n + 1) ∂P = 0 := by
  have hint : Integrable (fun x : ℝ ↦ x ^ (2 * n + 1)) (gaussianReal 0 v) := by
    have hmem := (memLp_id_gaussianReal' (μ := 0) (v := v) ((2 * n + 1 : ℕ) : ℝ≥0∞)
      (ENNReal.natCast_ne_top (2 * n + 1))).integrable_norm_pow'
    dsimp only [id_eq] at hmem
    rw [← integrable_norm_iff (continuous_pow (2 * n + 1)).aestronglyMeasurable]
    simpa only [norm_pow, Real.norm_eq_abs] using hmem
  refine ⟨(integrable_map_measure (continuous_pow (2 * n + 1)).aestronglyMeasurable
    hX.aemeasurable).mp (hX.map_eq.symm ▸ hint), ?_⟩
  have hcomp := integral_map (f := fun x : ℝ ↦ x ^ (2 * n + 1)) hX.aemeasurable
    (continuous_pow (2 * n + 1)).aestronglyMeasurable
  rw [hX.map_eq] at hcomp
  simpa using hcomp.symm.trans (by
    simpa [centralMoment] using
      TauCeti.Probability.centralMoment_id_two_mul_add_one_gaussianReal 0 v n)

private lemma hasDysonEntryMoments_of_gaussian_coords {Ω 𝔽 : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [DysonDivisionAlgebra 𝔽] [MeasurableSpace 𝔽]
    [BorelSpace 𝔽] {Z : ℕ → ℕ → Ω → 𝔽} (hmeas : ∀ a b, Measurable (Z a b))
    (hlaw : ∀ a b u, HasLaw (fun ω ↦ dysonBasis.repr (Z a b ω) u)
      (gaussianReal 0 (dysonCoordVar 𝔽)) P) :
    HasDysonEntryMoments Z P 2 (15 * (dysonDim 𝔽 : ℝ)) := by
  refine ⟨by norm_num, by positivity, hmeas, ?_, ?_, ?_⟩
  · intro a b u; simpa using gaussianReal_odd_moment (hlaw a b u) 0
  · intro a b u
    simpa [coe_dysonCoordVar, Nat.doubleFactorial] using gaussianReal_even_moment (hlaw a b u) 1
  · intro a b
    have h6_eq : (fun ω ↦ ‖Z a b ω‖ ^ (4 + (2 : ℝ))) =
        fun ω ↦ (∑ u : Fin (dysonDim 𝔽), dysonBasis.repr (Z a b ω) u ^ 2) ^ 3 := by
      ext1 ω
      rw [show (4 + (2 : ℝ)) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
        show (6 : ℕ) = 2 * 3 from rfl, pow_mul, norm_sq_eq_sum_sq_repr]
    have hint6 (u : Fin (dysonDim 𝔽)) :
        Integrable (fun ω ↦ dysonBasis.repr (Z a b ω) u ^ 6) P ∧
        ∫ ω, dysonBasis.repr (Z a b ω) u ^ 6 ∂P = 15 / (dysonDim 𝔽 : ℝ) ^ 3 := by
      have hm := gaussianReal_even_moment (hlaw a b u) 3
      have h5 : (Nat.doubleFactorial (2 * 3 - 1) : ℝ) = 15 := by norm_num [Nat.doubleFactorial]
      simpa [coe_dysonCoordVar, h5, div_eq_mul_inv, mul_comm] using hm
    have hle (ω : Ω) :
        (∑ u : Fin (dysonDim 𝔽), dysonBasis.repr (Z a b ω) u ^ 2) ^ 3 ≤
          (dysonDim 𝔽 : ℝ) ^ 3 * ∑ u : Fin (dysonDim 𝔽), dysonBasis.repr (Z a b ω) u ^ 6 := by
      have hne : (Finset.univ : Finset (Fin (dysonDim 𝔽))).Nonempty :=
        ⟨⟨0, dysonDim_pos 𝔽⟩, Finset.mem_univ _⟩
      obtain ⟨u₀, _, hu₀⟩ := Finset.exists_max_image Finset.univ
        (fun u : Fin (dysonDim 𝔽) ↦ dysonBasis.repr (Z a b ω) u ^ 2) hne
      have hsum_le : ∑ u : Fin (dysonDim 𝔽), dysonBasis.repr (Z a b ω) u ^ 2 ≤
          (dysonDim 𝔽 : ℝ) * dysonBasis.repr (Z a b ω) u₀ ^ 2 :=
        (Finset.sum_le_sum fun u _ ↦ hu₀ u (Finset.mem_univ u)).trans_eq (by simp)
      calc
        (∑ u : Fin (dysonDim 𝔽), dysonBasis.repr (Z a b ω) u ^ 2) ^ 3
            ≤ ((dysonDim 𝔽 : ℝ) * dysonBasis.repr (Z a b ω) u₀ ^ 2) ^ 3 :=
              pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hsum_le 3
        _ = (dysonDim 𝔽 : ℝ) ^ 3 * dysonBasis.repr (Z a b ω) u₀ ^ 6 := by ring
        _ ≤ (dysonDim 𝔽 : ℝ) ^ 3 * ∑ u : Fin (dysonDim 𝔽), dysonBasis.repr (Z a b ω) u ^ 6 := by
            gcongr
            exact Finset.single_le_sum
              (f := fun u : Fin (dysonDim 𝔽) ↦ dysonBasis.repr (Z a b ω) u ^ 6)
              (fun _ _ ↦ by positivity) (Finset.mem_univ u₀)
    have hdom : Integrable (fun ω ↦
        (dysonDim 𝔽 : ℝ) ^ 3 * ∑ u : Fin (dysonDim 𝔽), dysonBasis.repr (Z a b ω) u ^ 6) P :=
      (integrable_finsetSum _ fun u _ ↦ (hint6 u).1).const_mul _
    have hmeas_sum : Measurable (fun ω ↦
        (∑ u : Fin (dysonDim 𝔽), dysonBasis.repr (Z a b ω) u ^ 2) ^ 3) := by
      refine (Finset.measurable_sum Finset.univ fun u _ ↦ ?_).pow_const 3
      exact (((PiLp.continuous_apply 2 _ u).comp dysonBasis.repr.continuous).measurable.comp
        (hmeas a b)).pow_const 2
    have hint : Integrable (fun ω ↦ ‖Z a b ω‖ ^ (4 + (2 : ℝ))) P := by
      rw [h6_eq]
      refine hdom.mono' hmeas_sum.aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (pow_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) 3)]
      exact hle ω
    refine ⟨hint, ?_⟩
    rw [h6_eq]
    calc
      ∫ ω, (∑ u : Fin (dysonDim 𝔽), dysonBasis.repr (Z a b ω) u ^ 2) ^ 3 ∂P
          ≤ ∫ ω, (dysonDim 𝔽 : ℝ) ^ 3 *
              ∑ u : Fin (dysonDim 𝔽), dysonBasis.repr (Z a b ω) u ^ 6 ∂P :=
            integral_mono (h6_eq ▸ hint) hdom hle
      _ = 15 * (dysonDim 𝔽 : ℝ) := by
          rw [integral_const_mul, integral_finsetSum _ fun u _ ↦ (hint6 u).1]
          simp_rw [fun u ↦ (hint6 u).2, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
          have hdim_ne : (dysonDim 𝔽 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (dysonDim_pos 𝔽).ne'
          field_simp [hdim_ne]

end Helpers

/-! ### Standard Dyson Gaussian arrays -/

section DysonGaussian

/-- Canonical infinite-product coordinate space for a single-time `𝔽`-valued Dyson array. -/
abbrev DysonArraySpace (𝔽 : Type*) [DysonDivisionAlgebra 𝔽] : Type :=
  (ℕ × ℕ × Fin (dysonDim 𝔽)) → ℝ

/-- Standard i.i.d. `N(0, 1/β)` coordinate product measure on `DysonArraySpace 𝔽`. -/
noncomputable def dysonGaussianMeasure (𝔽 : Type*) [DysonDivisionAlgebra 𝔽] :
    Measure (DysonArraySpace 𝔽) :=
  Measure.infinitePi fun _ ↦ gaussianReal 0 (dysonCoordVar 𝔽)

theorem dysonGaussianMeasure_def (𝔽 : Type*) [DysonDivisionAlgebra 𝔽] :
    dysonGaussianMeasure 𝔽 = Measure.infinitePi fun _ ↦ gaussianReal 0 (dysonCoordVar 𝔽) := rfl

instance instIsProbabilityMeasureDysonGaussianMeasure (𝔽 : Type*) [DysonDivisionAlgebra 𝔽] :
    IsProbabilityMeasure (dysonGaussianMeasure 𝔽) := by
  have hprob : ∀ _ : ℕ × ℕ × Fin (dysonDim 𝔽),
      IsProbabilityMeasure (gaussianReal 0 (dysonCoordVar 𝔽)) := fun _ ↦ inferInstance
  rw [dysonGaussianMeasure_def]; infer_instance

/-- Canonical standard `𝔽`-Gaussian array with independent `N(0, 1/β)` basis coordinates. -/
noncomputable def dysonGaussianArray (𝔽 : Type*) [DysonDivisionAlgebra 𝔽]
    (a b : ℕ) (ω : DysonArraySpace 𝔽) : 𝔽 :=
  ∑ u : Fin (dysonDim 𝔽), ω (a, b, u) • dysonBasis u

theorem dysonGaussianArray_def (𝔽 : Type*) [DysonDivisionAlgebra 𝔽]
    (a b : ℕ) (ω : DysonArraySpace 𝔽) :
    dysonGaussianArray 𝔽 a b ω = ∑ u : Fin (dysonDim 𝔽), ω (a, b, u) • dysonBasis u := rfl

@[simp]
theorem repr_dysonGaussianArray (𝔽 : Type*) [DysonDivisionAlgebra 𝔽]
    (a b : ℕ) (ω : DysonArraySpace 𝔽) (u : Fin (dysonDim 𝔽)) :
    dysonBasis.repr (dysonGaussianArray 𝔽 a b ω) u = ω (a, b, u) := by
  simp [dysonGaussianArray_def, Pi.single_apply]

theorem measurable_dysonGaussianArray (𝔽 : Type*) [DysonDivisionAlgebra 𝔽]
    [MeasurableSpace 𝔽] [BorelSpace 𝔽] (a b : ℕ) :
    Measurable (dysonGaussianArray 𝔽 a b) :=
  measurable_sum_dyson Finset.univ fun u _ ↦
    measurable_smul_const_dyson (measurable_pi_apply (a, b, u)) (dysonBasis u)

theorem isCoordIndependentDysonArray_dysonGaussianArray (𝔽 : Type*) [DysonDivisionAlgebra 𝔽]
    [MeasurableSpace 𝔽] [BorelSpace 𝔽] :
    IsCoordIndependentDysonArray (dysonGaussianArray 𝔽) (dysonGaussianMeasure 𝔽) := by
  refine ⟨inferInstance, measurable_dysonGaussianArray 𝔽, ?_⟩
  have heq : (fun (p : (ℕ × ℕ) × Fin (dysonDim 𝔽)) (ω : DysonArraySpace 𝔽) ↦
      dysonBasis.repr (dysonGaussianArray 𝔽 p.1.1 p.1.2 ω) p.2) =
      fun p ω ↦ ω (p.1.1, p.1.2, p.2) := by ext p ω; simp
  rw [heq]
  have hprob : ∀ _ : ℕ × ℕ × Fin (dysonDim 𝔽),
      IsProbabilityMeasure (gaussianReal 0 (dysonCoordVar 𝔽)) := fun _ ↦ inferInstance
  have hindAll : iIndepFun (fun idx (ω : DysonArraySpace 𝔽) ↦ ω idx)
      (dysonGaussianMeasure 𝔽) := by
    rw [dysonGaussianMeasure_def]
    exact iIndepFun_infinitePi (X := fun _ (x : ℝ) ↦ x) (fun _ ↦ measurable_id)
  let emb : (ℕ × ℕ) × Fin (dysonDim 𝔽) → ℕ × ℕ × Fin (dysonDim 𝔽) := fun p ↦ (p.1.1, p.1.2, p.2)
  have hemb : Function.Injective emb := fun a b h ↦ by
    simp only [emb, Prod.mk.injEq] at h
    exact Prod.ext (Prod.ext h.1 h.2.1) h.2.2
  exact hindAll.precomp hemb

theorem isIndependentDysonArray_dysonGaussianArray (𝔽 : Type*) [DysonDivisionAlgebra 𝔽]
    [MeasurableSpace 𝔽] [BorelSpace 𝔽] :
    IsIndependentDysonArray (dysonGaussianArray 𝔽) (dysonGaussianMeasure 𝔽) :=
  (isCoordIndependentDysonArray_dysonGaussianArray 𝔽).isIndependentDysonArray

theorem hasDysonEntryMoments_dysonGaussianArray (𝔽 : Type*) [DysonDivisionAlgebra 𝔽]
    [MeasurableSpace 𝔽] [BorelSpace 𝔽] :
    HasDysonEntryMoments (dysonGaussianArray 𝔽) (dysonGaussianMeasure 𝔽) 2
      (15 * (dysonDim 𝔽 : ℝ)) :=
  hasDysonEntryMoments_of_gaussian_coords (measurable_dysonGaussianArray 𝔽) fun a b u ↦ by
    have hprob : ∀ _ : ℕ × ℕ × Fin (dysonDim 𝔽),
        IsProbabilityMeasure (gaussianReal 0 (dysonCoordVar 𝔽)) := fun _ ↦ inferInstance
    simpa [repr_dysonGaussianArray] using
      (⟨(measurable_pi_apply (a, b, u)).aemeasurable, by
        rw [dysonGaussianMeasure_def]; exact Measure.infinitePi_map_eval _ (a, b, u)⟩ :
        HasLaw (fun ω : DysonArraySpace 𝔽 ↦ ω (a, b, u))
          (gaussianReal 0 (dysonCoordVar 𝔽)) (dysonGaussianMeasure 𝔽))

theorem hasDysonFourthMoments_dysonGaussianArray (𝔽 : Type*) [DysonDivisionAlgebra 𝔽]
    [MeasurableSpace 𝔽] [BorelSpace 𝔽] :
    HasDysonFourthMoments (dysonGaussianArray 𝔽) (dysonGaussianMeasure 𝔽) := by
  have hind := isCoordIndependentDysonArray_dysonGaussianArray 𝔽
  have hm := hasDysonEntryMoments_dysonGaussianArray 𝔽
  refine hind.hasDysonFourthMoments_of_coord hm.2.2.2.2.1 fun a b u ↦ ?_
  have hprob : ∀ _ : ℕ × ℕ × Fin (dysonDim 𝔽),
      IsProbabilityMeasure (gaussianReal 0 (dysonCoordVar 𝔽)) := fun _ ↦ inferInstance
  have hlaw : HasLaw (fun ω : DysonArraySpace 𝔽 ↦ ω (a, b, u))
      (gaussianReal 0 (dysonCoordVar 𝔽)) (dysonGaussianMeasure 𝔽) :=
    ⟨(measurable_pi_apply (a, b, u)).aemeasurable, by
      rw [dysonGaussianMeasure_def]; exact Measure.infinitePi_map_eval _ (a, b, u)⟩
  have h4 := gaussianReal_even_moment hlaw 2
  have h3 : (Nat.doubleFactorial (2 * 2 - 1) : ℝ) = 3 := by norm_num [Nat.doubleFactorial]
  simpa [coe_dysonCoordVar, h3, div_eq_mul_inv, mul_comm] using h4

/-- Negative witness: the constant zero array never satisfies `HasDysonEntryMoments`. -/
theorem not_hasDysonEntryMoments_zero {Ω 𝔽 : Type*} [MeasurableSpace Ω]
    [DysonDivisionAlgebra 𝔽] [MeasurableSpace 𝔽] (P : Measure Ω) (ε M : ℝ) :
    ¬ HasDysonEntryMoments (fun (_ _ : ℕ) (_ : Ω) ↦ (0 : 𝔽)) P ε M := by
  intro h
  have hvar := (h.2.2.2.2.1 0 0 0).2
  simp only [map_zero, PiLp.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    integral_zero] at hvar
  have hdim_pos : (0 : ℝ) < (dysonDim 𝔽 : ℝ) := Nat.cast_pos.mpr (dysonDim_pos 𝔽)
  linarith [one_div_pos.mpr hdim_pos]

end DysonGaussian

/-! ### Stationary multi-time Ornstein–Uhlenbeck Dyson arrays -/

section DysonOU

/-- Canonical innovation space for `k`-time stationary Ornstein–Uhlenbeck Dyson arrays. -/
abbrev DysonOUArraySpace (𝔽 : Type*) [DysonDivisionAlgebra 𝔽] (k : ℕ) : Type :=
  (ℕ × ℕ × Fin (dysonDim 𝔽) × Fin k) → ℝ

/-- Innovation product measure `⨂ N(0, 1/β)` on `DysonOUArraySpace 𝔽 k`. -/
noncomputable def dysonOUMeasure (𝔽 : Type*) [DysonDivisionAlgebra 𝔽] (k : ℕ) :
    Measure (DysonOUArraySpace 𝔽 k) :=
  Measure.infinitePi fun _ ↦ gaussianReal 0 (dysonCoordVar 𝔽)

theorem dysonOUMeasure_def (𝔽 : Type*) [DysonDivisionAlgebra 𝔽] (k : ℕ) :
    dysonOUMeasure 𝔽 k = Measure.infinitePi fun _ ↦ gaussianReal 0 (dysonCoordVar 𝔽) := rfl

instance instIsProbabilityMeasureDysonOUMeasure (𝔽 : Type*) [DysonDivisionAlgebra 𝔽] (k : ℕ) :
    IsProbabilityMeasure (dysonOUMeasure 𝔽 k) := by
  have hprob : ∀ _ : ℕ × ℕ × Fin (dysonDim 𝔽) × Fin k,
      IsProbabilityMeasure (gaussianReal 0 (dysonCoordVar 𝔽)) := fun _ ↦ inferInstance
  rw [dysonOUMeasure_def]; infer_instance

/-- Exact Markov recursion generating a stationary Ornstein–Uhlenbeck sequence along `s`. -/
noncomputable def ouStep {k : ℕ} (θ : ℝ) (s : Fin k → ℝ) (ξ : Fin k → ℝ) :
    (j : ℕ) → j < k → ℝ
  | 0, hj => ξ ⟨0, hj⟩
  | j + 1, hj =>
    let dt := s ⟨j + 1, hj⟩ - s ⟨j, Nat.lt_of_succ_lt hj⟩
    Real.exp (-θ * dt) * ouStep θ s ξ j (Nat.lt_of_succ_lt hj) +
      Real.sqrt (1 - Real.exp (-2 * θ * dt)) * ξ ⟨j + 1, hj⟩

@[simp]
theorem ouStep_zero {k : ℕ} (θ : ℝ) (s : Fin k → ℝ) (ξ : Fin k → ℝ) (h0 : 0 < k) :
    ouStep θ s ξ 0 h0 = ξ ⟨0, h0⟩ := rfl

theorem ouStep_succ {k : ℕ} (θ : ℝ) (s : Fin k → ℝ) (ξ : Fin k → ℝ) {j : ℕ} (hj : j + 1 < k) :
    ouStep θ s ξ (j + 1) hj =
      Real.exp (-θ * (s ⟨j + 1, hj⟩ - s ⟨j, Nat.lt_of_succ_lt hj⟩)) *
          ouStep θ s ξ j (Nat.lt_of_succ_lt hj) +
        Real.sqrt (1 - Real.exp (-2 * θ * (s ⟨j + 1, hj⟩ - s ⟨j, Nat.lt_of_succ_lt hj⟩))) *
          ξ ⟨j + 1, hj⟩ := rfl

/-- Stationary `k`-time Ornstein–Uhlenbeck Dyson array with componentwise damping rates `θ`. -/
noncomputable def dysonOUArray (𝔽 : Type*) [DysonDivisionAlgebra 𝔽] {k : ℕ}
    (θ : Fin (dysonDim 𝔽) → ℝ) (s : Fin k → ℝ) (i : Fin k) (a b : ℕ)
    (ω : DysonOUArraySpace 𝔽 k) : 𝔽 :=
  ∑ u : Fin (dysonDim 𝔽), ouStep (θ u) s (fun j ↦ ω (a, b, u, j)) i.val i.isLt • dysonBasis u

theorem dysonOUArray_def (𝔽 : Type*) [DysonDivisionAlgebra 𝔽] {k : ℕ}
    (θ : Fin (dysonDim 𝔽) → ℝ) (s : Fin k → ℝ) (i : Fin k) (a b : ℕ)
    (ω : DysonOUArraySpace 𝔽 k) :
    dysonOUArray 𝔽 θ s i a b ω =
      ∑ u : Fin (dysonDim 𝔽),
        ouStep (θ u) s (fun j ↦ ω (a, b, u, j)) i.val i.isLt • dysonBasis u := rfl

@[simp]
theorem repr_dysonOUArray (𝔽 : Type*) [DysonDivisionAlgebra 𝔽] {k : ℕ}
    (θ : Fin (dysonDim 𝔽) → ℝ) (s : Fin k → ℝ) (i : Fin k) (a b : ℕ)
    (ω : DysonOUArraySpace 𝔽 k) (u : Fin (dysonDim 𝔽)) :
    dysonBasis.repr (dysonOUArray 𝔽 θ s i a b ω) u =
      ouStep (θ u) s (fun j ↦ ω (a, b, u, j)) i.val i.isLt := by
  simp [dysonOUArray_def, Pi.single_apply]

private lemma measurable_ouStep {Ω : Type*} [MeasurableSpace Ω] {k : ℕ}
    (θ : ℝ) (s : Fin k → ℝ) (ξ : Fin k → Ω → ℝ) (hξ : ∀ j, Measurable (ξ j))
    (j : ℕ) (hj : j < k) : Measurable (fun ω ↦ ouStep θ s (fun m ↦ ξ m ω) j hj) := by
  induction j with
  | zero => simpa only [ouStep_zero] using hξ ⟨0, hj⟩
  | succ j ih =>
    simp only [ouStep_succ]
    exact ((ih (Nat.lt_of_succ_lt hj)).const_mul _).add ((hξ ⟨j + 1, hj⟩).const_mul _)

private lemma measurable_ouStep_block {Ω : Type*} {k : ℕ}
    (θ : ℝ) (s : Fin k → ℝ) (ξ : Fin k → Ω → ℝ) (j : ℕ) (hj : j < k) :
    Measurable[TauCeti.Probability.blockSigma ξ (Set.Iic ⟨j, hj⟩)]
      (fun ω ↦ ouStep θ s (fun m ↦ ξ m ω) j hj) := by
  induction j with
  | zero =>
    simpa only [ouStep_zero] using
      TauCeti.Probability.measurable_blockSigma_of_mem (Z := ξ) (S := Set.Iic ⟨0, hj⟩)
        (Set.mem_Iic.mpr le_rfl)
  | succ j ih =>
    simp only [ouStep_succ]
    have hle : TauCeti.Probability.blockSigma ξ (Set.Iic ⟨j, Nat.lt_of_succ_lt hj⟩) ≤
        TauCeti.Probability.blockSigma ξ (Set.Iic ⟨j + 1, hj⟩) :=
      TauCeti.Probability.blockSigma_mono
        (Set.Iic_subset_Iic.mpr (Fin.mk_le_mk.mpr (Nat.le_succ j)))
    have hm1 := (ih (Nat.lt_of_succ_lt hj)).mono hle le_rfl
    have hm2 := TauCeti.Probability.measurable_blockSigma_of_mem (Z := ξ)
      (S := Set.Iic ⟨j + 1, hj⟩) (Set.mem_Iic.mpr le_rfl)
    exact (hm1.const_mul _).add (hm2.const_mul _)

private lemma hasLaw_ouStep {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {k : ℕ}
    {θ : ℝ} (hθ : 0 ≤ θ) {s : Fin k → ℝ} (hs : Monotone s) {v : ℝ≥0}
    {ξ : Fin k → Ω → ℝ} (hind : iIndepFun ξ P) (hmeas : ∀ j, Measurable (ξ j))
    (hlaw : ∀ j, HasLaw (ξ j) (gaussianReal 0 v) P) (j : ℕ) (hj : j < k) :
    HasLaw (fun ω ↦ ouStep θ s (fun m ↦ ξ m ω) j hj) (gaussianReal 0 v) P := by
  have hP := hind.isProbabilityMeasure
  induction j with
  | zero => simpa only [ouStep_zero] using hlaw ⟨0, hj⟩
  | succ j ih =>
    have hj' := Nat.lt_of_succ_lt hj
    set dt := s ⟨j + 1, hj⟩ - s ⟨j, hj'⟩
    have hdt : 0 ≤ dt := sub_nonneg.mpr (hs (Fin.mk_le_mk.mpr (Nat.le_succ j)))
    have h2 : Real.exp (-2 * θ * dt) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hab : (Real.exp (-θ * dt)) ^ 2 + (Real.sqrt (1 - Real.exp (-2 * θ * dt))) ^ 2 = 1 := by
      rw [Real.sq_sqrt (sub_nonneg.mpr h2), ← Real.exp_natCast_mul]
      have harg : (2 : ℕ) * (-θ * dt) = -2 * θ * dt := by push_cast; ring
      rw [harg]; ring
    have hind_step : IndepFun (fun ω ↦ ouStep θ s (fun m ↦ ξ m ω) j hj') (ξ ⟨j + 1, hj⟩) P :=
      TauCeti.Probability.indepFun_of_measurable_blockSigma
        (Z := ξ) (S := Set.Iic ⟨j, hj'⟩) (T := {⟨j + 1, hj⟩})
        (hind.precomp Subtype.val_injective) (fun m _ ↦ hmeas m)
        (Set.disjoint_singleton_right.mpr fun hm ↦ by simp [Fin.le_def] at hm)
        (measurable_ouStep_block θ s ξ j hj')
        (TauCeti.Probability.measurable_blockSigma_of_mem (Z := ξ) (S := {⟨j + 1, hj⟩}) rfl)
    have hmap := gaussianReal_add_gaussianReal_of_indepFun
      (hind_step.comp (measurable_const_mul _) (measurable_const_mul _))
      (gaussianReal_const_mul (ih hj') (Real.exp (-θ * dt)))
      (gaussianReal_const_mul (hlaw ⟨j + 1, hj⟩) (Real.sqrt (1 - Real.exp (-2 * θ * dt))))
    refine ⟨(measurable_ouStep θ s ξ hmeas (j + 1) hj).aemeasurable, ?_⟩
    change Measure.map (((fun x ↦ Real.exp (-θ * dt) * x) ∘
        fun ω ↦ ouStep θ s (fun m ↦ ξ m ω) j hj') +
      (fun x ↦ Real.sqrt (1 - Real.exp (-2 * θ * dt)) * x) ∘ ξ ⟨j + 1, hj⟩) P =
      gaussianReal 0 v
    rw [hmap]
    congr 1
    · simp
    · apply NNReal.coe_injective
      simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_mk]
      rw [← add_mul, hab, one_mul]

private lemma measurable_ouStep_sub_block {Ω : Type*} {k : ℕ}
    (θ : ℝ) (s : Fin k → ℝ) (ξ : Fin k → Ω → ℝ) (j l : ℕ) (hjl : j ≤ l) (hl : l < k) :
    Measurable[TauCeti.Probability.blockSigma ξ (Set.Ioc ⟨j, lt_of_le_of_lt hjl hl⟩ ⟨l, hl⟩)]
      (fun ω ↦ ouStep θ s (fun m ↦ ξ m ω) l hl -
        Real.exp (-θ * (s ⟨l, hl⟩ - s ⟨j, lt_of_le_of_lt hjl hl⟩)) *
          ouStep θ s (fun m ↦ ξ m ω) j (lt_of_le_of_lt hjl hl)) := by
  induction l, hjl using Nat.le_induction with
  | base =>
    have hz : (fun ω ↦ ouStep θ s (fun m ↦ ξ m ω) j hl -
        Real.exp (-θ * (s ⟨j, hl⟩ - s ⟨j, hl⟩)) * ouStep θ s (fun m ↦ ξ m ω) j hl) =
        fun _ ↦ (0 : ℝ) := by ext1 ω; simp
    rw [hz]; exact measurable_const
  | succ l hjl ih =>
    have hl' : l < k := Nat.lt_of_succ_lt hl
    have hj : j < k := lt_of_le_of_lt hjl hl'
    set dt := s ⟨l + 1, hl⟩ - s ⟨l, hl'⟩
    have ha : Real.exp (-θ * (s ⟨l + 1, hl⟩ - s ⟨j, hj⟩)) =
        Real.exp (-θ * dt) * Real.exp (-θ * (s ⟨l, hl'⟩ - s ⟨j, hj⟩)) := by
      dsimp [dt]; rw [← Real.exp_add]; congr 1; ring
    have heq : (fun ω ↦ ouStep θ s (fun m ↦ ξ m ω) (l + 1) hl -
          Real.exp (-θ * (s ⟨l + 1, hl⟩ - s ⟨j, hj⟩)) * ouStep θ s (fun m ↦ ξ m ω) j hj) =
        fun ω ↦ Real.exp (-θ * dt) * (ouStep θ s (fun m ↦ ξ m ω) l hl' -
            Real.exp (-θ * (s ⟨l, hl'⟩ - s ⟨j, hj⟩)) * ouStep θ s (fun m ↦ ξ m ω) j hj) +
          Real.sqrt (1 - Real.exp (-2 * θ * dt)) * ξ ⟨l + 1, hl⟩ ω := by
      ext1 ω; rw [ouStep_succ, ha]; dsimp [dt]; ring
    rw [heq]
    have hle : TauCeti.Probability.blockSigma ξ (Set.Ioc ⟨j, hj⟩ ⟨l, hl'⟩) ≤
        TauCeti.Probability.blockSigma ξ (Set.Ioc ⟨j, hj⟩ ⟨l + 1, hl⟩) :=
      TauCeti.Probability.blockSigma_mono
        (Set.Ioc_subset_Ioc_right (Fin.mk_le_mk.mpr (Nat.le_succ l)))
    have hm1 := (ih hl').mono hle le_rfl
    have hm2 := TauCeti.Probability.measurable_blockSigma_of_mem (Z := ξ)
      (S := Set.Ioc ⟨j, hj⟩ ⟨l + 1, hl⟩) ⟨Fin.mk_lt_mk.mpr (by omega), le_rfl⟩
    exact (hm1.const_mul _).add (hm2.const_mul _)

theorem measurable_dysonOUArray (𝔽 : Type*) [DysonDivisionAlgebra 𝔽]
    [MeasurableSpace 𝔽] [BorelSpace 𝔽] {k : ℕ} (θ : Fin (dysonDim 𝔽) → ℝ) (s : Fin k → ℝ)
    (i : Fin k) (a b : ℕ) : Measurable (dysonOUArray 𝔽 θ s i a b) :=
  measurable_sum_dyson Finset.univ fun u _ ↦
    measurable_smul_const_dyson
      (measurable_ouStep (θ u) s (fun j (ω : DysonOUArraySpace 𝔽 k) ↦ ω (a, b, u, j))
        (fun j ↦ measurable_pi_apply (a, b, u, j)) i.val i.isLt)
      (dysonBasis u)

theorem isJointCoordIndepDysonArray_dysonOUArray (𝔽 : Type*) [DysonDivisionAlgebra 𝔽]
    [MeasurableSpace 𝔽] [BorelSpace 𝔽] {k : ℕ} (θ : Fin (dysonDim 𝔽) → ℝ) (s : Fin k → ℝ) :
    IsJointCoordIndepDysonArray (dysonOUArray 𝔽 θ s) (dysonOUMeasure 𝔽 k) := by
  refine ⟨inferInstance, measurable_dysonOUArray 𝔽 θ s, ?_⟩
  let g : ((ℕ × ℕ) × Fin (dysonDim 𝔽)) × Fin k → DysonOUArraySpace 𝔽 k → ℝ :=
    fun q ω ↦ ω (q.1.1.1, q.1.1.2, q.1.2, q.2)
  have hprob : ∀ _ : ℕ × ℕ × Fin (dysonDim 𝔽) × Fin k,
      IsProbabilityMeasure (gaussianReal 0 (dysonCoordVar 𝔽)) := fun _ ↦ inferInstance
  have hindAll : iIndepFun g (dysonOUMeasure 𝔽 k) := by
    have hind0 : iIndepFun (fun idx (ω : DysonOUArraySpace 𝔽 k) ↦ ω idx)
        (dysonOUMeasure 𝔽 k) := by
      rw [dysonOUMeasure_def]
      exact iIndepFun_infinitePi (X := fun _ (x : ℝ) ↦ x) (fun _ ↦ measurable_id)
    let emb : ((ℕ × ℕ) × Fin (dysonDim 𝔽)) × Fin k → ℕ × ℕ × Fin (dysonDim 𝔽) × Fin k :=
      fun q ↦ (q.1.1.1, q.1.1.2, q.1.2, q.2)
    have hemb : Function.Injective emb := fun a b h ↦ by
      simp only [emb, Prod.mk.injEq] at h
      exact Prod.ext (Prod.ext (Prod.ext h.1 h.2.1) h.2.2.1) h.2.2.2
    exact hind0.precomp hemb
  refine iIndepFun_block_of_iIndepFun_prod hindAll (fun _ ↦ measurable_pi_apply _) fun p ↦ ?_
  refine measurable_pi_dyson fun i ↦ ?_
  have hstep : ∀ (n : ℕ) (hn : n < k),
      Measurable[TauCeti.Probability.blockSigma g ({p} ×ˢ Set.univ)]
        (fun ω ↦ ouStep (θ p.2) s (fun j ↦ g (p, j) ω) n hn) := fun n hn ↦ by
    induction n with
    | zero =>
      simpa only [ouStep_zero] using
        TauCeti.Probability.measurable_blockSigma_of_mem (Z := g) (S := {p} ×ˢ Set.univ)
          (i := (p, ⟨0, hn⟩)) (by simp)
    | succ n ih =>
      simp only [ouStep_succ]
      have hm1 := ih (Nat.lt_of_succ_lt hn)
      have hm2 := TauCeti.Probability.measurable_blockSigma_of_mem (Z := g)
        (S := {p} ×ˢ Set.univ) (i := (p, ⟨n + 1, hn⟩)) (by simp)
      exact (hm1.const_mul _).add (hm2.const_mul _)
  have heq : (fun ω ↦ dysonBasis.repr (dysonOUArray 𝔽 θ s i p.1.1 p.1.2 ω) p.2) =
      fun ω ↦ ouStep (θ p.2) s (fun j ↦ g (p, j) ω) i.val i.isLt := by ext1 ω; simp [g]
  rw [heq]; exact hstep i.val i.isLt

theorem isJointDysonEntryArray_dysonOUArray (𝔽 : Type*) [DysonDivisionAlgebra 𝔽]
    [MeasurableSpace 𝔽] [BorelSpace 𝔽] {k : ℕ} (θ : Fin (dysonDim 𝔽) → ℝ) (s : Fin k → ℝ) :
    IsJointDysonEntryArray (dysonOUArray 𝔽 θ s) (dysonOUMeasure 𝔽 k) :=
  (isJointCoordIndepDysonArray_dysonOUArray 𝔽 θ s).isJointDysonEntryArray

private lemma hasLaw_dysonOUArray_coord (𝔽 : Type*) [DysonDivisionAlgebra 𝔽] {k : ℕ}
    {θ : Fin (dysonDim 𝔽) → ℝ} (hθ : ∀ u, 0 ≤ θ u) {s : Fin k → ℝ} (hs : Monotone s)
    (i : Fin k) (a b : ℕ) (u : Fin (dysonDim 𝔽)) :
    HasLaw (fun ω : DysonOUArraySpace 𝔽 k ↦ dysonBasis.repr (dysonOUArray 𝔽 θ s i a b ω) u)
      (gaussianReal 0 (dysonCoordVar 𝔽)) (dysonOUMeasure 𝔽 k) := by
  have hprob : ∀ _ : ℕ × ℕ × Fin (dysonDim 𝔽) × Fin k,
      IsProbabilityMeasure (gaussianReal 0 (dysonCoordVar 𝔽)) := fun _ ↦ inferInstance
  have hindAll : iIndepFun (fun idx (ω : DysonOUArraySpace 𝔽 k) ↦ ω idx)
      (dysonOUMeasure 𝔽 k) := by
    rw [dysonOUMeasure_def]
    exact iIndepFun_infinitePi (X := fun _ (x : ℝ) ↦ x) (fun _ ↦ measurable_id)
  have hinj : Function.Injective (fun j : Fin k ↦ (a, b, u, j)) := fun _ _ h ↦ by simpa using h
  have hlaw_ξ (j : Fin k) : HasLaw (fun ω : DysonOUArraySpace 𝔽 k ↦ ω (a, b, u, j))
      (gaussianReal 0 (dysonCoordVar 𝔽)) (dysonOUMeasure 𝔽 k) :=
    ⟨(measurable_pi_apply _).aemeasurable, by
      rw [dysonOUMeasure_def]; exact Measure.infinitePi_map_eval _ _⟩
  simpa [repr_dysonOUArray] using
    hasLaw_ouStep (hθ u) hs (hindAll.precomp hinj)
        (fun _ ↦ measurable_pi_apply _) hlaw_ξ i.val i.isLt

theorem hasDysonEntryMoments_dysonOUArray (𝔽 : Type*) [DysonDivisionAlgebra 𝔽]
    [MeasurableSpace 𝔽] [BorelSpace 𝔽] {k : ℕ} {θ : Fin (dysonDim 𝔽) → ℝ}
    (hθ : ∀ u, 0 ≤ θ u) {s : Fin k → ℝ} (hs : Monotone s) (i : Fin k) :
    HasDysonEntryMoments (dysonOUArray 𝔽 θ s i) (dysonOUMeasure 𝔽 k) 2
      (15 * (dysonDim 𝔽 : ℝ)) :=
  hasDysonEntryMoments_of_gaussian_coords (measurable_dysonOUArray 𝔽 θ s i)
    (hasLaw_dysonOUArray_coord 𝔽 hθ hs i)

theorem hasDysonFourthMoments_dysonOUArray (𝔽 : Type*) [DysonDivisionAlgebra 𝔽]
    [MeasurableSpace 𝔽] [BorelSpace 𝔽] {k : ℕ} {θ : Fin (dysonDim 𝔽) → ℝ}
    (hθ : ∀ u, 0 ≤ θ u) {s : Fin k → ℝ} (hs : Monotone s) (i : Fin k) :
    HasDysonFourthMoments (dysonOUArray 𝔽 θ s i) (dysonOUMeasure 𝔽 k) := by
  have hcoord : IsCoordIndependentDysonArray (dysonOUArray 𝔽 θ s i) (dysonOUMeasure 𝔽 k) :=
    ⟨inferInstance, measurable_dysonOUArray 𝔽 θ s i,
      (isJointCoordIndepDysonArray_dysonOUArray 𝔽 θ s).2.2.comp (fun _ f ↦ f i)
        fun _ ↦ measurable_pi_apply i⟩
  have hm := hasDysonEntryMoments_dysonOUArray 𝔽 hθ hs i
  refine hcoord.hasDysonFourthMoments_of_coord hm.2.2.2.2.1 fun a b u ↦ ?_
  have h4 := gaussianReal_even_moment (hasLaw_dysonOUArray_coord 𝔽 hθ hs i a b u) 2
  have h3 : (Nat.doubleFactorial (2 * 2 - 1) : ℝ) = 3 := by norm_num [Nat.doubleFactorial]
  simpa [coe_dysonCoordVar, h3, div_eq_mul_inv, mul_comm] using h4

private lemma ouStep_cross_moments {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {k : ℕ}
    {θ : ℝ} (hθ : 0 ≤ θ) {s : Fin k → ℝ} (hs : Monotone s) {v : ℝ≥0}
    {ξ : Fin k → Ω → ℝ} (hind : iIndepFun ξ P) (hmeas : ∀ j, Measurable (ξ j))
    (hlaw : ∀ j, HasLaw (ξ j) (gaussianReal 0 v) P) (i j : Fin k) :
    let U := fun ω ↦ ouStep θ s (fun m ↦ ξ m ω) i.val i.isLt
    let V := fun ω ↦ ouStep θ s (fun m ↦ ξ m ω) j.val j.isLt
    let a := Real.exp (-θ * |s i - s j|)
    Integrable (fun ω ↦ U ω * V ω) P ∧ ∫ ω, U ω * V ω ∂P = a * (v : ℝ) ∧
    Integrable (fun ω ↦ U ω ^ 2 * V ω ^ 2) P ∧
      ∫ ω, U ω ^ 2 * V ω ^ 2 ∂P = (1 + 2 * a ^ 2) * (v : ℝ) ^ 2 := by
  have hP := hind.isProbabilityMeasure
  suffices hle : ∀ {i₁ j₁ : Fin k}, i₁.val ≤ j₁.val →
      let U := fun ω ↦ ouStep θ s (fun m ↦ ξ m ω) i₁.val i₁.isLt
      let V := fun ω ↦ ouStep θ s (fun m ↦ ξ m ω) j₁.val j₁.isLt
      let a := Real.exp (-θ * (s j₁ - s i₁))
      Integrable (fun ω ↦ U ω * V ω) P ∧ ∫ ω, U ω * V ω ∂P = a * (v : ℝ) ∧
      Integrable (fun ω ↦ U ω ^ 2 * V ω ^ 2) P ∧
        ∫ ω, U ω ^ 2 * V ω ^ 2 ∂P = (1 + 2 * a ^ 2) * (v : ℝ) ^ 2 by
    rcases le_total i.val j.val with hij | hji
    · have hsij : |s i - s j| = s j - s i := by
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hs hij))]
      simpa only [hsij] using hle hij
    · have hsij : |s i - s j| = s i - s j := abs_of_nonneg (sub_nonneg.mpr (hs hji))
      have h := hle hji
      simp only [hsij]
      exact ⟨by simpa only [mul_comm] using h.1, by simpa only [mul_comm] using h.2.1,
        by simpa only [mul_comm] using h.2.2.1, by simpa only [mul_comm] using h.2.2.2⟩
  intro i₁ j₁ hij U V a
  have hmT := measurable_ouStep_sub_block θ s ξ i₁.val j₁.val hij j₁.isLt
  set T : Ω → ℝ := fun ω ↦ V ω - a * U ω
  have hU_law := hasLaw_ouStep hθ hs hind hmeas hlaw i₁.val i₁.isLt
  have hV_law := hasLaw_ouStep hθ hs hind hmeas hlaw j₁.val j₁.isLt
  have hU1_int : Integrable U P := by simpa using (gaussianReal_odd_moment hU_law 0).1
  have hU1_val : ∫ ω, U ω ∂P = 0 := by simpa using (gaussianReal_odd_moment hU_law 0).2
  have hU2_int : Integrable (fun ω ↦ U ω ^ 2) P := by
    simpa using (gaussianReal_even_moment hU_law 1).1
  have hU2_val : ∫ ω, U ω ^ 2 ∂P = (v : ℝ) := by
    simpa [Nat.doubleFactorial] using (gaussianReal_even_moment hU_law 1).2
  have hU3_int : Integrable (fun ω ↦ U ω ^ 3) P := by
    simpa using (gaussianReal_odd_moment hU_law 1).1
  have hU3_val : ∫ ω, U ω ^ 3 ∂P = 0 := by simpa using (gaussianReal_odd_moment hU_law 1).2
  have hU4_int : Integrable (fun ω ↦ U ω ^ 4) P := by
    simpa using (gaussianReal_even_moment hU_law 2).1
  have hU4_val : ∫ ω, U ω ^ 4 ∂P = 3 * (v : ℝ) ^ 2 := by
    have h3 : (Nat.doubleFactorial (2 * 2 - 1) : ℝ) = 3 := by norm_num [Nat.doubleFactorial]
    simpa [h3, mul_comm] using (gaussianReal_even_moment hU_law 2).2
  have hV1_int : Integrable V P := by simpa using (gaussianReal_odd_moment hV_law 0).1
  have hV2_int : Integrable (fun ω ↦ V ω ^ 2) P := by
    simpa using (gaussianReal_even_moment hV_law 1).1
  have hV2_val : ∫ ω, V ω ^ 2 ∂P = (v : ℝ) := by
    simpa [Nat.doubleFactorial] using (gaussianReal_even_moment hV_law 1).2
  have hU_m : Measurable U := measurable_ouStep θ s ξ hmeas i₁.val i₁.isLt
  have hT_m : Measurable T :=
    hmT.mono (TauCeti.Probability.blockSigma_le _ fun m _ ↦ hmeas m) le_rfl
  have hT1 : Integrable T P := hV1_int.sub (hU1_int.const_mul a)
  have hint2T : Integrable (fun ω ↦ T ω ^ 2) P := by
    refine ((hV2_int.const_mul 2).add (hU2_int.const_mul (2 * a ^ 2))).mono'
      (hT_m.pow_const 2).aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h0 : 0 ≤ (V ω + a * U ω) ^ 2 := sq_nonneg _
    dsimp [T]; nlinarith
  have hind_UT : IndepFun U T P :=
    TauCeti.Probability.indepFun_of_measurable_blockSigma
      (Z := ξ) (S := Set.Iic i₁) (T := Set.Ioc i₁ j₁)
      (hind.precomp Subtype.val_injective) (fun m _ ↦ hmeas m)
      (Set.disjoint_left.mpr fun m hm1 hm2 ↦ not_le_of_gt hm2.1 hm1)
      (measurable_ouStep_block θ s ξ i₁.val i₁.isLt) hmT
  have hUT_int : Integrable (fun ω ↦ U ω * T ω) P := hind_UT.integrable_mul hU1_int hT1
  have hUT_val : ∫ ω, U ω * T ω ∂P = 0 := by
    rw [hind_UT.integral_fun_mul_eq_mul_integral hU_m.aestronglyMeasurable
      hT_m.aestronglyMeasurable, hU1_val, zero_mul]
  have hT2_val : ∫ ω, T ω ^ 2 ∂P = (1 - a ^ 2) * (v : ℝ) := by
    have hV_eq : (fun ω ↦ V ω ^ 2) =
        fun ω ↦ a ^ 2 * U ω ^ 2 + (2 * a * (U ω * T ω) + T ω ^ 2) := by
      ext1 ω; dsimp [T]; ring
    have hsum : ∫ ω, V ω ^ 2 ∂P =
        a ^ 2 * ∫ ω, U ω ^ 2 ∂P + (2 * a * ∫ ω, U ω * T ω ∂P + ∫ ω, T ω ^ 2 ∂P) := by
      rw [hV_eq, integral_add (f := fun ω ↦ a ^ 2 * U ω ^ 2)
          (g := fun ω ↦ 2 * a * (U ω * T ω) + T ω ^ 2) (hU2_int.const_mul _)
          ((hUT_int.const_mul _).add hint2T),
        integral_add (f := fun ω ↦ 2 * a * (U ω * T ω)) (g := fun ω ↦ T ω ^ 2)
          (hUT_int.const_mul _) hint2T,
        integral_const_mul, integral_const_mul]
    rw [hV2_val, hU2_val, hUT_val] at hsum; linarith
  have hUV_eq : (fun ω ↦ U ω * V ω) = fun ω ↦ a * U ω ^ 2 + U ω * T ω := by
    ext1 ω; dsimp [T]; ring
  have hUV_int : Integrable (fun ω ↦ U ω * V ω) P := by
    rw [hUV_eq]; exact (hU2_int.const_mul a).add hUT_int
  have hUV_val : ∫ ω, U ω * V ω ∂P = a * (v : ℝ) := by
    rw [hUV_eq, integral_add (f := fun ω ↦ a * U ω ^ 2) (g := fun ω ↦ U ω * T ω)
        (hU2_int.const_mul a) hUT_int,
      integral_const_mul, hUT_val, add_zero, hU2_val]
  have hU3T_int : Integrable (fun ω ↦ U ω ^ 3 * T ω) P :=
    (hind_UT.comp (continuous_pow 3).measurable measurable_id).integrable_mul hU3_int hT1
  have hU3T_val : ∫ ω, U ω ^ 3 * T ω ∂P = 0 := by
    have hcomp := (hind_UT.comp (continuous_pow 3).measurable measurable_id)
      |>.integral_fun_mul_eq_mul_integral (hU_m.pow_const 3).aestronglyMeasurable
        hT_m.aestronglyMeasurable
    change ∫ ω, U ω ^ 3 * T ω ∂P = (∫ ω, U ω ^ 3 ∂P) * ∫ ω, T ω ∂P at hcomp
    rw [hcomp, hU3_val, zero_mul]
  have hU2T2_int : Integrable (fun ω ↦ U ω ^ 2 * T ω ^ 2) P :=
    (hind_UT.comp (continuous_pow 2).measurable (continuous_pow 2).measurable).integrable_mul
      hU2_int hint2T
  have hU2T2_val : ∫ ω, U ω ^ 2 * T ω ^ 2 ∂P = (1 - a ^ 2) * (v : ℝ) ^ 2 := by
    have hcomp := (hind_UT.comp (continuous_pow 2).measurable (continuous_pow 2).measurable)
      |>.integral_fun_mul_eq_mul_integral (hU_m.pow_const 2).aestronglyMeasurable
        (hT_m.pow_const 2).aestronglyMeasurable
    change ∫ ω, U ω ^ 2 * T ω ^ 2 ∂P = (∫ ω, U ω ^ 2 ∂P) * ∫ ω, T ω ^ 2 ∂P at hcomp
    rw [hcomp, hU2_val, hT2_val]; ring
  have hU2V2_eq : (fun ω ↦ U ω ^ 2 * V ω ^ 2) =
      fun ω ↦ a ^ 2 * U ω ^ 4 + (2 * a * (U ω ^ 3 * T ω) + U ω ^ 2 * T ω ^ 2) := by
    ext1 ω; dsimp [T]; ring
  have hU2V2_int : Integrable (fun ω ↦ U ω ^ 2 * V ω ^ 2) P := by
    rw [hU2V2_eq]; exact (hU4_int.const_mul _).add ((hU3T_int.const_mul _).add hU2T2_int)
  have hU2V2_val : ∫ ω, U ω ^ 2 * V ω ^ 2 ∂P = (1 + 2 * a ^ 2) * (v : ℝ) ^ 2 := by
    rw [hU2V2_eq, integral_add (f := fun ω ↦ a ^ 2 * U ω ^ 4)
        (g := fun ω ↦ 2 * a * (U ω ^ 3 * T ω) + U ω ^ 2 * T ω ^ 2)
        (hU4_int.const_mul _) ((hU3T_int.const_mul _).add hU2T2_int),
      integral_add (f := fun ω ↦ 2 * a * (U ω ^ 3 * T ω)) (g := fun ω ↦ U ω ^ 2 * T ω ^ 2)
        (hU3T_int.const_mul _) hU2T2_int,
      integral_const_mul, integral_const_mul, hU4_val, hU3T_val, hU2T2_val]
    ring
  exact ⟨hUV_int, hUV_val, hU2V2_int, hU2V2_val⟩

theorem hasDysonCrossCovariances_dysonOUArray (𝔽 : Type*) [DysonDivisionAlgebra 𝔽]
    [MeasurableSpace 𝔽] [BorelSpace 𝔽] {k : ℕ} {θ : Fin (dysonDim 𝔽) → ℝ}
    (hθ : ∀ u, 0 ≤ θ u) {s : Fin k → ℝ} (hs : Monotone s) :
    let ρ : Fin k → Fin k → Fin (dysonDim 𝔽) → ℝ :=
      fun i j u ↦ Real.exp (-θ u * |s i - s j|)
    let c₂ : Fin k → Fin k → ℝ :=
      fun i j ↦ 1 + (2 / (dysonDim 𝔽 : ℝ) ^ 2) * ∑ u : Fin (dysonDim 𝔽), ρ i j u ^ 2
    HasDysonCrossCovariances (dysonOUArray 𝔽 θ s) (dysonOUMeasure 𝔽 k) c₂ ρ := by
  intro ρ c₂
  have hprob : ∀ _ : ℕ × ℕ × Fin (dysonDim 𝔽) × Fin k,
      IsProbabilityMeasure (gaussianReal 0 (dysonCoordVar 𝔽)) := fun _ ↦ inferInstance
  have hindAll : iIndepFun (fun idx (ω : DysonOUArraySpace 𝔽 k) ↦ ω idx)
      (dysonOUMeasure 𝔽 k) := by
    rw [dysonOUMeasure_def]
    exact iIndepFun_infinitePi (X := fun _ (x : ℝ) ↦ x) (fun _ ↦ measurable_id)
  have hcoord := isJointCoordIndepDysonArray_dysonOUArray 𝔽 θ s
  have hmom (i : Fin k) := hasDysonEntryMoments_dysonOUArray 𝔽 hθ hs i
  have hsame (i j : Fin k) (a b : ℕ) (u : Fin (dysonDim 𝔽)) :=
    ouStep_cross_moments (hθ u) hs (hindAll.precomp (g := fun m : Fin k ↦ (a, b, u, m))
      (fun _ _ h ↦ by simpa using h)) (fun _ ↦ measurable_pi_apply _)
      (fun m ↦ ⟨(measurable_pi_apply _).aemeasurable, by
        rw [dysonOUMeasure_def]; exact Measure.infinitePi_map_eval _ _⟩) i j
  refine ⟨fun i j a b ↦ ?_, fun i j a b u v' ↦ ?_⟩
  · have hsq_prod (u v' : Fin (dysonDim 𝔽)) :
        Integrable (fun ω ↦ (dysonBasis.repr (dysonOUArray 𝔽 θ s i a b ω) u) ^ 2 *
          (dysonBasis.repr (dysonOUArray 𝔽 θ s j a b ω) v') ^ 2) (dysonOUMeasure 𝔽 k) ∧
        ∫ ω, (dysonBasis.repr (dysonOUArray 𝔽 θ s i a b ω) u) ^ 2 *
          (dysonBasis.repr (dysonOUArray 𝔽 θ s j a b ω) v') ^ 2 ∂dysonOUMeasure 𝔽 k =
          if u = v' then (1 + 2 * ρ i j u ^ 2) / (dysonDim 𝔽 : ℝ) ^ 2
          else 1 / (dysonDim 𝔽 : ℝ) ^ 2 := by
      by_cases huv : u = v'
      · subst huv; have h := hsame i j a b u; simp only [repr_dysonOUArray, ite_true]
        exact ⟨h.2.2.1, h.2.2.2.trans (by simp [ρ, coe_dysonCoordVar, div_eq_mul_inv])⟩
      · simp only [huv, ite_false]
        have hpair : IndepFun
            (fun ω ↦ (dysonBasis.repr (dysonOUArray 𝔽 θ s i a b ω) u) ^ 2)
            (fun ω ↦ (dysonBasis.repr (dysonOUArray 𝔽 θ s j a b ω) v') ^ 2)
            (dysonOUMeasure 𝔽 k) :=
          ((hcoord.2.2.indepFun (i := ((a, b), u)) (j := ((a, b), v')) (by simp [huv])).comp
            (measurable_pi_apply i) (measurable_pi_apply j)).comp
            (continuous_pow 2).measurable (continuous_pow 2).measurable
        have hu := (hmom i).2.2.2.2.1 a b u; have hv := (hmom j).2.2.2.2.1 a b v'
        refine ⟨hpair.integrable_mul hu.1 hv.1, ?_⟩
        rw [hpair.integral_fun_mul_eq_mul_integral hu.1.aestronglyMeasurable
          hv.1.aestronglyMeasurable, hu.2, hv.2]; ring
    have hnorm_eq : (fun ω ↦ ‖dysonOUArray 𝔽 θ s i a b ω‖ ^ 2 *
        ‖dysonOUArray 𝔽 θ s j a b ω‖ ^ 2) = fun ω ↦ ∑ u, ∑ v',
          (dysonBasis.repr (dysonOUArray 𝔽 θ s i a b ω) u) ^ 2 *
            (dysonBasis.repr (dysonOUArray 𝔽 θ s j a b ω) v') ^ 2 := by
      ext1 ω; rw [norm_sq_eq_sum_sq_repr, norm_sq_eq_sum_sq_repr, Finset.sum_mul_sum]
    have hint : Integrable (fun ω ↦ ‖dysonOUArray 𝔽 θ s i a b ω‖ ^ 2 *
        ‖dysonOUArray 𝔽 θ s j a b ω‖ ^ 2) (dysonOUMeasure 𝔽 k) := by
      rw [hnorm_eq]; exact integrable_finsetSum _ fun u _ ↦ integrable_finsetSum _ fun v' _ ↦
        (hsq_prod u v').1
    refine ⟨hint, ?_⟩
    rw [hnorm_eq, integral_finsetSum _ fun u _ ↦ integrable_finsetSum _ fun v' _ ↦
      (hsq_prod u v').1]
    trans ∑ u : Fin (dysonDim 𝔽), ∑ v' : Fin (dysonDim 𝔽),
        ∫ ω, (dysonBasis.repr (dysonOUArray 𝔽 θ s i a b ω) u) ^ 2 *
          (dysonBasis.repr (dysonOUArray 𝔽 θ s j a b ω) v') ^ 2 ∂dysonOUMeasure 𝔽 k
    · exact Finset.sum_congr rfl fun u _ ↦ integral_finsetSum _ fun v' _ ↦ (hsq_prod u v').1
    simp_rw [fun u v' ↦ (hsq_prod u v').2]
    have hsplit (u v' : Fin (dysonDim 𝔽)) :
        (if u = v' then (1 + 2 * ρ i j u ^ 2) / (dysonDim 𝔽 : ℝ) ^ 2
          else 1 / (dysonDim 𝔽 : ℝ) ^ 2) =
        1 / (dysonDim 𝔽 : ℝ) ^ 2 +
          if v' = u then 2 * ρ i j u ^ 2 / (dysonDim 𝔽 : ℝ) ^ 2 else 0 := by
      by_cases hvu : v' = u
      · subst hvu; simp; ring
      · simp [hvu, Ne.symm hvu]
    have hrow (u : Fin (dysonDim 𝔽)) :
        ∑ v' : Fin (dysonDim 𝔽),
          (if u = v' then (1 + 2 * ρ i j u ^ 2) / (dysonDim 𝔽 : ℝ) ^ 2
            else 1 / (dysonDim 𝔽 : ℝ) ^ 2) =
        (dysonDim 𝔽 : ℝ) / (dysonDim 𝔽 : ℝ) ^ 2 + 2 * ρ i j u ^ 2 / (dysonDim 𝔽 : ℝ) ^ 2 := by
      simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, mul_one_div]
    simp_rw [hrow, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.sum_div, mul_div_assoc']
    have hdim_ne : (dysonDim 𝔽 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (dysonDim_pos 𝔽).ne'
    dsimp [c₂]; field_simp [hdim_ne]; rw [← Finset.mul_sum]
  · by_cases huv : u = v'
    · subst huv; have h := hsame i j a b u; simp only [repr_dysonOUArray, ite_true]
      exact ⟨h.1, h.2.1.trans (by simp [ρ, coe_dysonCoordVar, div_eq_mul_inv])⟩
    · simp only [huv, ite_false]
      have hpair : IndepFun
          (fun ω ↦ dysonBasis.repr (dysonOUArray 𝔽 θ s i a b ω) u)
          (fun ω ↦ dysonBasis.repr (dysonOUArray 𝔽 θ s j a b ω) v') (dysonOUMeasure 𝔽 k) :=
        (hcoord.2.2.indepFun (i := ((a, b), u)) (j := ((a, b), v')) (by simp [huv])).comp
          (measurable_pi_apply i) (measurable_pi_apply j)
      have hu := (hmom i).2.2.2.1 a b u; have hv := (hmom j).2.2.2.1 a b v'
      refine ⟨hpair.integrable_mul hu.1 hv.1, ?_⟩
      rw [hpair.integral_fun_mul_eq_mul_integral hu.1.aestronglyMeasurable
        hv.1.aestronglyMeasurable, hu.2, hv.2, zero_mul]

/-- Joint non-vacuity check for real (`β = 1`), complex (`β = 2`), and quaternionic (`β = 4`)
stationary Ornstein–Uhlenbeck arrays: all CLT hypotheses hold simultaneously. -/
theorem dysonOUArray_satisfies_clt_hypotheses (𝔽 : Type*) [DysonDivisionAlgebra 𝔽]
    [MeasurableSpace 𝔽] [BorelSpace 𝔽] {k : ℕ} {θ : Fin (dysonDim 𝔽) → ℝ}
    (hθ : ∀ u, 0 ≤ θ u) {s : Fin k → ℝ} (hs : Monotone s) :
    IsJointCoordIndepDysonArray (dysonOUArray 𝔽 θ s) (dysonOUMeasure 𝔽 k) ∧
    IsJointDysonEntryArray (dysonOUArray 𝔽 θ s) (dysonOUMeasure 𝔽 k) ∧
    (∀ i, HasDysonEntryMoments (dysonOUArray 𝔽 θ s i) (dysonOUMeasure 𝔽 k) 2
      (15 * (dysonDim 𝔽 : ℝ))) ∧
    (∀ i, HasDysonFourthMoments (dysonOUArray 𝔽 θ s i) (dysonOUMeasure 𝔽 k)) ∧
    HasDysonCrossCovariances (dysonOUArray 𝔽 θ s) (dysonOUMeasure 𝔽 k)
      (fun i j ↦ 1 + (2 / (dysonDim 𝔽 : ℝ) ^ 2) *
        ∑ u : Fin (dysonDim 𝔽), Real.exp (-θ u * |s i - s j|) ^ 2)
      (fun i j u ↦ Real.exp (-θ u * |s i - s j|)) :=
  ⟨isJointCoordIndepDysonArray_dysonOUArray 𝔽 θ s,
   isJointDysonEntryArray_dysonOUArray 𝔽 θ s,
   fun i ↦ hasDysonEntryMoments_dysonOUArray 𝔽 hθ hs i,
   fun i ↦ hasDysonFourthMoments_dysonOUArray 𝔽 hθ hs i,
   hasDysonCrossCovariances_dysonOUArray 𝔽 hθ hs⟩

/-- Explicit specialization of `dysonOUArray_satisfies_clt_hypotheses` to `ℝ`, `ℂ`, and `ℍ`. -/
theorem dysonOUArray_real_complex_quaternion_nonvacuity {k : ℕ}
    (θR : Fin (dysonDim ℝ) → ℝ) (hθR : ∀ u, 0 ≤ θR u)
    (θC : Fin (dysonDim ℂ) → ℝ) (hθC : ∀ u, 0 ≤ θC u)
    (θH : Fin (dysonDim ℍ) → ℝ) (hθH : ∀ u, 0 ≤ θH u)
    {s : Fin k → ℝ} (hs : Monotone s) :
    (IsJointDysonEntryArray (dysonOUArray ℝ θR s) (dysonOUMeasure ℝ k) ∧
      ∀ i, HasDysonFourthMoments (dysonOUArray ℝ θR s i) (dysonOUMeasure ℝ k)) ∧
    (IsJointDysonEntryArray (dysonOUArray ℂ θC s) (dysonOUMeasure ℂ k) ∧
      ∀ i, HasDysonFourthMoments (dysonOUArray ℂ θC s i) (dysonOUMeasure ℂ k)) ∧
    (IsJointDysonEntryArray (dysonOUArray ℍ θH s) (dysonOUMeasure ℍ k) ∧
      ∀ i, HasDysonFourthMoments (dysonOUArray ℍ θH s i) (dysonOUMeasure ℍ k)) :=
  ⟨⟨isJointDysonEntryArray_dysonOUArray ℝ θR s,
    fun i ↦ hasDysonFourthMoments_dysonOUArray ℝ hθR hs i⟩,
   ⟨isJointDysonEntryArray_dysonOUArray ℂ θC s,
    fun i ↦ hasDysonFourthMoments_dysonOUArray ℂ hθC hs i⟩,
   ⟨isJointDysonEntryArray_dysonOUArray ℍ θH s,
    fun i ↦ hasDysonFourthMoments_dysonOUArray ℍ hθH hs i⟩⟩

end DysonOU

end ProbabilityTheory
