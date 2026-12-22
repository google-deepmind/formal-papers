module

public import PaperLib.Probability.Cdf.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.MeasureTheory.Measure.Decomposition.Atomic
public import TauCeti.Probability.Distributions.CompoundPoisson.Intensity

import PaperLib.Probability.Combinatorics.LittlewoodOfford
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import TauCeti.Probability.Independence.ConvolutionPower

/-!
# Infinitely Divisible Probability Measures, Khintchine Zero-Freeness, and Blum–Rosenblatt

This module develops foundational theory for infinitely divisible probability measures on
measurable additive monoids, groups, and real inner product spaces:

1. **Symmetrization and infinitely divisible laws**: the symmetrized measure
   `PaperLib.MeasureTheory.Measure.symmetrize μ = μ ∗ μ.map Neg.neg` with
   `charFun (symmetrize μ) t = ↑(‖charFun μ t‖ ^ 2)`, the infinitely divisible predicate
   `PaperLib.ProbabilityTheory.IsInfinitelyDivisible` and CDF counterpart
   `PaperLib.ProbabilityTheory.IsInfinitelyDivisibleCdf`, and closure under Dirac measures (at `0`
   on any measurable additive monoid, and at any point on a real vector space), convolution,
   convolution powers, measurable `AddMonoidHom` pushforwards, and symmetrization.
2. **Atomic–diffuse convolution decomposition**: preservation of `NullSingletonClass` under left
   and right additive convolution, `(μ ∗ ν).atomicPart = μ.atomicPart ∗ ν.atomicPart`,
   `(μ.convolutionPower n).atomicPart = μ.atomicPart.convolutionPower n`, and inheritance of
   discreteness (`diffusePart = 0`) by positive convolution roots.
3. **Khintchine's zero-freeness theorem**: every infinitely divisible probability measure on a
   second-countable Borel real inner product space has a nowhere-vanishing characteristic function
   (`PaperLib.ProbabilityTheory.IsInfinitelyDivisible.charFun_ne_zero`).
4. **Blum–Rosenblatt separation from zero**: via Rademacher sign-flip averaging, the
   Littlewood–Offord inequality on the Boolean hypercube, and a binomial second-moment calculation,
   the characteristic function of any discrete infinitely divisible probability measure on `ℝ`
   (`μ.diffusePart = 0`) is uniformly bounded away from zero
   (`∃ c > 0, ∀ t : ℝ, c ≤ ‖charFun μ t‖`).
5. **Compound Poisson, Gaussian, and counterexample witnesses**: infinite divisibility of
   `TauCeti.Probability.compoundPoissonMeasure` and `ProbabilityTheory.gaussianReal`, concrete
   non-degenerate positive witnesses, the two-point Bernoulli counterexample showing
   `IsInfinitelyDivisible` fails when `charFun` vanishes, and sharpness witnesses for
   `diffusePart = 0` and `0 < n`.

## Main declarations

* `PaperLib.MeasureTheory.Measure.symmetrize`, `PaperLib.MeasureTheory.Measure.symmetrize_def`,
  `PaperLib.MeasureTheory.Measure.map_neg_symmetrize`,
  `PaperLib.MeasureTheory.Measure.symmetrize_conv`,
  `PaperLib.MeasureTheory.Measure.symmetrize_convolutionPower`,
  `PaperLib.MeasureTheory.Measure.charFun_symmetrize`.
* `PaperLib.ProbabilityTheory.IsInfinitelyDivisible`,
  `PaperLib.ProbabilityTheory.isInfinitelyDivisible_iff`,
  `PaperLib.ProbabilityTheory.IsInfinitelyDivisibleCdf`,
  `PaperLib.ProbabilityTheory.isInfinitelyDivisibleCdf_iff`,
  `PaperLib.ProbabilityTheory.isInfinitelyDivisibleCdf_cdf`,
  `PaperLib.ProbabilityTheory.isInfinitelyDivisibleCdf_iff_exists_root`,
  `PaperLib.ProbabilityTheory.isInfinitelyDivisible_dirac_zero`,
  `PaperLib.ProbabilityTheory.isInfinitelyDivisible_dirac`,
  `PaperLib.ProbabilityTheory.IsInfinitelyDivisible.conv`,
  `PaperLib.ProbabilityTheory.IsInfinitelyDivisible.convolutionPower`,
  `PaperLib.ProbabilityTheory.IsInfinitelyDivisible.map`,
  `PaperLib.ProbabilityTheory.IsInfinitelyDivisible.symmetrize`.
* `PaperLib.MeasureTheory.Measure.nullSingletonClass_conv_of_right`,
  `PaperLib.MeasureTheory.Measure.nullSingletonClass_conv_of_left`,
  `PaperLib.MeasureTheory.Measure.atomicPart_conv`,
  `PaperLib.MeasureTheory.Measure.atomicPart_convolutionPower`,
  `PaperLib.MeasureTheory.Measure.diffusePart_eq_zero_of_convolutionPower_diffusePart_eq_zero`.
* `PaperLib.ProbabilityTheory.IsInfinitelyDivisible.charFun_ne_zero`,
  `PaperLib.ProbabilityTheory.IsInfinitelyDivisibleCdf.charFun_ne_zero`.
* `PaperLib.ProbabilityTheory.IsInfinitelyDivisible`
  (`.exists_pos_le_norm_charFun_of_diffusePart_eq_zero`) and
  `PaperLib.ProbabilityTheory.IsInfinitelyDivisibleCdf`
  (`.exists_pos_le_norm_charFun_of_diffusePart_eq_zero`).
* `PaperLib.ProbabilityTheory.isInfinitelyDivisible_compoundPoissonMeasure`,
  `PaperLib.ProbabilityTheory.isInfinitelyDivisible_compoundPoissonMeasure_cond`,
  `PaperLib.ProbabilityTheory.isInfinitelyDivisible_dirac_conv_compoundPoissonMeasure_cond`,
  `PaperLib.ProbabilityTheory.gaussianReal_isInfinitelyDivisible`,
  `PaperLib.ProbabilityTheory.exists_isInfinitelyDivisible`,
  `PaperLib.ProbabilityTheory.exists_not_isInfinitelyDivisible`,
  `PaperLib.ProbabilityTheory.exists_isInfinitelyDivisibleCdf`,
  `PaperLib.ProbabilityTheory.exists_not_isInfinitelyDivisibleCdf`,
  `PaperLib.ProbabilityTheory.isInfinitelyDivisible_compoundPoisson_dirac_one`,
  `PaperLib.ProbabilityTheory.exists_isInfinitelyDivisible_not_separated`,
  `PaperLib.ProbabilityTheory.exists_diffusePart_eq_zero_convolutionPower_zero`.

## References

* I. A. Alexeev, A. A. Khartov, *Spectral representations of characteristic functions of
  discrete probability laws*, arXiv:2101.06038 (2021) (source licensed under CC0 1.0).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ComplexConjugate ENNReal NNReal RealInnerProductSpace Topology

/-! ### Convolution-power identities and symmetrization -/

namespace PaperLib.MeasureTheory.Measure

open _root_.MeasureTheory.Measure

section ConvolutionPowers

variable {α : Type*} [MeasurableSpace α]

/-- Iterated convolution powers multiply exponents on any measurable additive monoid. -/
theorem convolutionPower_mul [AddMonoid α] [MeasurableAdd₂ α] (μ : Measure α) [SFinite μ]
    (m n : ℕ) : (μ.convolutionPower m).convolutionPower n = μ.convolutionPower (m * n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [convolutionPower_succ, ih, ← convolutionPower_add, Nat.mul_succ]

/-- Convolution distributes over taking `n`-th convolution powers on a measurable commutative
additive monoid. -/
theorem conv_convolutionPower [AddCommMonoid α] [MeasurableAdd₂ α] (μ ν : Measure α)
    [SFinite μ] [SFinite ν] (n : ℕ) :
    (μ ∗ ν).convolutionPower n = μ.convolutionPower n ∗ ν.convolutionPower n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [convolutionPower_succ, ih, convolutionPower_succ, convolutionPower_succ,
      conv_assoc, ← conv_assoc (ν.convolutionPower n) μ ν, conv_comm (ν.convolutionPower n) μ,
      conv_assoc μ (ν.convolutionPower n) ν, ← conv_assoc]

end ConvolutionPowers

section Symmetrize

variable {G : Type*} [MeasurableSpace G]

/-- Symmetrization of a measure on a measurable additive monoid with negation, defined as
`μ ∗ μ.map Neg.neg`. -/
@[expose] noncomputable def symmetrize [AddMonoid G] [Neg G] (μ : Measure G) : Measure G :=
  μ ∗ μ.map Neg.neg

/-- Structural unfolding of `PaperLib.MeasureTheory.Measure.symmetrize`. -/
theorem symmetrize_def [AddMonoid G] [Neg G] (μ : Measure G) :
    symmetrize μ = μ ∗ μ.map Neg.neg := (rfl)

/-- Symmetrization preserves `SFinite`. -/
instance sfinite_symmetrize [AddMonoid G] [Neg G] (μ : Measure G) [SFinite μ] :
    SFinite (symmetrize μ) := by
  rw [symmetrize_def]
  infer_instance

/-- Symmetrization preserves finiteness of a measure. -/
instance isFiniteMeasure_symmetrize [AddMonoid G] [Neg G] (μ : Measure G) [IsFiniteMeasure μ] :
    IsFiniteMeasure (symmetrize μ) := by
  rw [symmetrize_def]
  infer_instance

/-- Symmetrization of a probability measure is a probability measure whenever negation is
measurable. -/
instance isProbabilityMeasure_symmetrize [AddMonoid G] [Neg G] [MeasurableNeg G]
    (μ : Measure G) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (symmetrize μ) := by
  rw [symmetrize_def]
  have : IsProbabilityMeasure (μ.map Neg.neg) :=
    (isProbabilityMeasure_map_iff measurable_neg.aemeasurable).mpr inferInstance
  infer_instance

/-- Symmetrization is invariant under pushing forward by negation on a measurable commutative
additive group. -/
@[simp]
theorem map_neg_symmetrize [AddCommGroup G] [MeasurableAdd₂ G] [MeasurableNeg G]
    (μ : Measure G) [SFinite μ] : (symmetrize μ).map Neg.neg = symmetrize μ := by
  rw [symmetrize_def, ← coe_negAddMonoidHom,
    map_conv_addMonoidHom (negAddMonoidHom : G →+ G) measurable_neg, coe_negAddMonoidHom,
    Measure.map_map measurable_neg measurable_neg]
  have hinv : (Neg.neg ∘ Neg.neg : G → G) = id := funext neg_neg
  rw [hinv, Measure.map_id, conv_comm]

/-- Negation is measure-preserving with respect to any symmetrized s-finite measure on a
measurable commutative additive group. -/
theorem measurePreserving_neg_symmetrize [AddCommGroup G] [MeasurableAdd₂ G] [MeasurableNeg G]
    (μ : Measure G) [SFinite μ] : MeasurePreserving Neg.neg (symmetrize μ) (symmetrize μ) :=
  ⟨measurable_neg, map_neg_symmetrize μ⟩

/-- Symmetrization commutes with convolution on a measurable commutative additive group. -/
theorem symmetrize_conv [AddCommGroup G] [MeasurableAdd₂ G] [MeasurableNeg G]
    (μ ν : Measure G) [SFinite μ] [SFinite ν] :
    symmetrize (μ ∗ ν) = symmetrize μ ∗ symmetrize ν := by
  rw [symmetrize_def, symmetrize_def, symmetrize_def, ← coe_negAddMonoidHom,
    map_conv_addMonoidHom (negAddMonoidHom : G →+ G) measurable_neg, coe_negAddMonoidHom,
    conv_assoc, ← conv_assoc ν (μ.map Neg.neg) (ν.map Neg.neg),
    conv_comm ν (μ.map Neg.neg), conv_assoc (μ.map Neg.neg) ν (ν.map Neg.neg), ← conv_assoc]

/-- Symmetrization commutes with convolution powers on a measurable commutative additive group. -/
theorem symmetrize_convolutionPower [AddCommGroup G] [MeasurableAdd₂ G] [MeasurableNeg G]
    (μ : Measure G) [SFinite μ] (n : ℕ) :
    symmetrize (μ.convolutionPower n) = (symmetrize μ).convolutionPower n := by
  induction n with
  | zero =>
    simp only [convolutionPower_zero, symmetrize_def, Measure.map_dirac' measurable_neg,
      neg_zero, dirac_conv_dirac, zero_add]
  | succ n ih =>
    rw [convolutionPower_succ, symmetrize_conv, ih, convolutionPower_succ]

/-- Symmetrizing a Dirac measure yields the point mass at zero. -/
@[simp]
theorem symmetrize_dirac [AddGroup G] [MeasurableAdd₂ G] [MeasurableNeg G] (x : G) :
    symmetrize (Measure.dirac x) = Measure.dirac 0 := by
  rw [symmetrize_def, Measure.map_dirac' measurable_neg, dirac_conv_dirac, add_neg_cancel]

/-- The characteristic function of a symmetrized finite measure equals the squared modulus of the
original characteristic function. -/
@[simp]
theorem charFun_symmetrize {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] (μ : Measure E)
    [IsFiniteMeasure μ] (t : E) :
    charFun (symmetrize μ) t = ((‖charFun μ t‖ ^ 2 : ℝ) : ℂ) := by
  rw [symmetrize_def, charFun_conv]
  have hneg : charFun (μ.map Neg.neg) t = conj (charFun μ t) := by
    have hsmul : (Neg.neg : E → E) = ((-1 : ℝ) • ·) := funext fun x ↦ by simp
    rw [hsmul, charFun_map_smul, neg_one_smul, charFun_neg]
  rw [hneg, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- For a probability measure on a real inner product space, `1 - ‖charFun μ t‖ ^ 2` equals the
integral of `1 - Real.cos ⟪x, t⟫` against `symmetrize μ`. -/
theorem one_sub_norm_sq_charFun_eq_integral {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (μ : Measure E) [IsProbabilityMeasure μ] (t : E) :
    1 - ‖charFun μ t‖ ^ 2 = ∫ x, (1 - Real.cos ⟪x, t⟫) ∂(symmetrize μ) := by
  have hint_exp : Integrable (fun x : E ↦ Complex.exp (⟪x, t⟫ * Complex.I)) (symmetrize μ) :=
    integrable_exp_inner_mul_I t
  have hre : (charFun (symmetrize μ) t).re = ∫ x, Real.cos ⟪x, t⟫ ∂(symmetrize μ) := by
    rw [charFun_apply, ← RCLike.re_to_complex, ← integral_re hint_exp]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [RCLike.re_to_complex, ← Complex.exp_ofReal_mul_I_re]
  have hsymm_re : (charFun (symmetrize μ) t).re = ‖charFun μ t‖ ^ 2 := by
    rw [charFun_symmetrize, Complex.ofReal_re]
  have hint_cos : Integrable (fun x : E ↦ Real.cos ⟪x, t⟫) (symmetrize μ) := by
    simpa only [RCLike.re_to_complex, ← Complex.exp_ofReal_mul_I_re] using hint_exp.re
  rw [← hsymm_re, hre, integral_sub (integrable_const _) hint_cos, integral_const,
    measureReal_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, mul_one]

end Symmetrize

end PaperLib.MeasureTheory.Measure

/-! ### Infinitely divisible measures and cumulative distribution functions -/

namespace PaperLib.ProbabilityTheory

open PaperLib.MeasureTheory.Measure

section IsInfinitelyDivisible

variable {α : Type*} [MeasurableSpace α]

/-- A measure `μ` on a measurable additive monoid is **infinitely divisible** if it is a
probability measure admitting an `n`-th convolution-power probability root for every positive
integer `n > 0`. -/
@[expose] def IsInfinitelyDivisible [AddMonoid α] (μ : Measure α) : Prop :=
  IsProbabilityMeasure μ ∧
    ∀ n : ℕ, 0 < n → ∃ ν : Measure α, IsProbabilityMeasure ν ∧ ν.convolutionPower n = μ

/-- Structural unfolding of `PaperLib.ProbabilityTheory.IsInfinitelyDivisible`. -/
theorem isInfinitelyDivisible_def [AddMonoid α] (μ : Measure α) :
    IsInfinitelyDivisible μ ↔
      IsProbabilityMeasure μ ∧
        ∀ n : ℕ, 0 < n → ∃ ν : Measure α, IsProbabilityMeasure ν ∧ ν.convolutionPower n = μ :=
  Iff.rfl

/-- Characterization of `PaperLib.ProbabilityTheory.IsInfinitelyDivisible`. -/
@[grind =]
theorem isInfinitelyDivisible_iff [AddMonoid α] (μ : Measure α) :
    IsInfinitelyDivisible μ ↔
      IsProbabilityMeasure μ ∧
        ∀ n : ℕ, 0 < n → ∃ ν : Measure α, IsProbabilityMeasure ν ∧ ν.convolutionPower n = μ :=
  Iff.rfl

/-- Every infinitely divisible measure is a probability measure. -/
theorem IsInfinitelyDivisible.isProbabilityMeasure [AddMonoid α] {μ : Measure α}
    (hμ : IsInfinitelyDivisible μ) : IsProbabilityMeasure μ := hμ.1

/-- Extract a probability `n`-th convolution root from an infinitely divisible measure for
`n > 0`. -/
theorem IsInfinitelyDivisible.exists_convolutionPower [AddMonoid α] {μ : Measure α}
    (hμ : IsInfinitelyDivisible μ) {n : ℕ} (hn : 0 < n) :
    ∃ ν : Measure α, IsProbabilityMeasure ν ∧ ν.convolutionPower n = μ :=
  hμ.2 n hn

/-- The Dirac measure at zero is infinitely divisible on any measurable additive monoid. -/
theorem isInfinitelyDivisible_dirac_zero [AddMonoid α] [MeasurableAdd₂ α] :
    IsInfinitelyDivisible (Measure.dirac (0 : α)) :=
  ⟨inferInstance, fun _ _ ↦ ⟨Measure.dirac 0, inferInstance, Measure.convolutionPower_dirac_zero _⟩⟩

/-- Every Dirac measure on a measurable real vector space is infinitely divisible. -/
theorem isInfinitelyDivisible_dirac {E : Type*} [MeasurableSpace E] [AddCommMonoid E]
    [Module ℝ E] [MeasurableAdd₂ E] (x : E) :
    IsInfinitelyDivisible (Measure.dirac x) := by
  refine ⟨inferInstance, fun n hn ↦ ⟨Measure.dirac ((n : ℝ)⁻¹ • x), inferInstance, ?_⟩⟩
  rw [Measure.convolutionPower_dirac, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'), one_smul]

/-- Convolution preserves infinite divisibility on a measurable commutative additive monoid. -/
theorem IsInfinitelyDivisible.conv [AddCommMonoid α] [MeasurableAdd₂ α] {μ ν : Measure α}
    (hμ : IsInfinitelyDivisible μ) (hν : IsInfinitelyDivisible ν) :
    IsInfinitelyDivisible (μ ∗ ν) := by
  have _ : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have _ : IsProbabilityMeasure ν := hν.isProbabilityMeasure
  refine ⟨inferInstance, fun n hn ↦ ?_⟩
  obtain ⟨μ₁, hμ₁, rfl⟩ := hμ.exists_convolutionPower hn
  obtain ⟨ν₁, hν₁, rfl⟩ := hν.exists_convolutionPower hn
  exact ⟨μ₁ ∗ ν₁, inferInstance, conv_convolutionPower μ₁ ν₁ n⟩

/-- Every convolution power of an infinitely divisible measure is infinitely divisible. -/
theorem IsInfinitelyDivisible.convolutionPower [AddMonoid α] [MeasurableAdd₂ α] {μ : Measure α}
    (hμ : IsInfinitelyDivisible μ) (k : ℕ) :
    IsInfinitelyDivisible (μ.convolutionPower k) := by
  have _ : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  refine ⟨inferInstance, fun n hn ↦ ?_⟩
  obtain ⟨ν, hν, hνn⟩ := hμ.exists_convolutionPower hn
  refine ⟨ν.convolutionPower k, inferInstance, ?_⟩
  rw [convolutionPower_mul, Nat.mul_comm, ← convolutionPower_mul, hνn]

/-- Pushing an infinitely divisible measure forward along a measurable additive monoid homomorphism
produces an infinitely divisible measure. -/
theorem IsInfinitelyDivisible.map {β : Type*} [MeasurableSpace β] [AddMonoid α] [MeasurableAdd₂ α]
    [AddMonoid β] [MeasurableAdd₂ β] {μ : Measure α} (hμ : IsInfinitelyDivisible μ)
    (f : α →+ β) (hf : Measurable f) : IsInfinitelyDivisible (μ.map f) := by
  have _ : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  refine ⟨(Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance, fun n hn ↦ ?_⟩
  obtain ⟨ν, hν, rfl⟩ := hμ.exists_convolutionPower hn
  exact ⟨ν.map f, (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance,
    (Measure.map_convolutionPower ν f hf n).symm⟩

/-- Symmetrizing an infinitely divisible measure preserves infinite divisibility. -/
theorem IsInfinitelyDivisible.symmetrize [AddCommGroup α] [MeasurableAdd₂ α] [MeasurableNeg α]
    {μ : Measure α} (hμ : IsInfinitelyDivisible μ) :
    IsInfinitelyDivisible (PaperLib.MeasureTheory.Measure.symmetrize μ) := by
  have _ : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  refine ⟨inferInstance, fun n hn ↦ ?_⟩
  obtain ⟨ν, hν, rfl⟩ := hμ.exists_convolutionPower hn
  exact ⟨PaperLib.MeasureTheory.Measure.symmetrize ν, inferInstance,
    (symmetrize_convolutionPower ν n).symm⟩

end IsInfinitelyDivisible

section IsInfinitelyDivisibleCdf

/-- A function `F : ℝ → ℝ` is an **infinitely divisible cumulative distribution function** if it
satisfies `ProbabilityTheory.IsCdf` and its associated Lebesgue–Stieltjes probability measure is
infinitely divisible. -/
@[expose] def IsInfinitelyDivisibleCdf (F : ℝ → ℝ) : Prop :=
  ∃ hF : IsCdf F, IsInfinitelyDivisible hF.toStieltjesFunction.measure

/-- Structural unfolding of `PaperLib.ProbabilityTheory.IsInfinitelyDivisibleCdf`. -/
theorem isInfinitelyDivisibleCdf_def (F : ℝ → ℝ) :
    IsInfinitelyDivisibleCdf F ↔
      ∃ hF : IsCdf F, IsInfinitelyDivisible hF.toStieltjesFunction.measure :=
  Iff.rfl

/-- Characterization of `PaperLib.ProbabilityTheory.IsInfinitelyDivisibleCdf`. -/
@[grind =]
theorem isInfinitelyDivisibleCdf_iff (F : ℝ → ℝ) :
    IsInfinitelyDivisibleCdf F ↔
      ∃ hF : IsCdf F, IsInfinitelyDivisible hF.toStieltjesFunction.measure :=
  Iff.rfl

/-- Every infinitely divisible cumulative distribution function satisfies
`ProbabilityTheory.IsCdf`. -/
theorem IsInfinitelyDivisibleCdf.isCdf {F : ℝ → ℝ} (hF : IsInfinitelyDivisibleCdf F) : IsCdf F :=
  hF.1

/-- The Lebesgue–Stieltjes measure of an infinitely divisible CDF is infinitely divisible. -/
theorem IsInfinitelyDivisibleCdf.isInfinitelyDivisible {F : ℝ → ℝ}
    (hF : IsInfinitelyDivisibleCdf F) :
    IsInfinitelyDivisible hF.isCdf.toStieltjesFunction.measure :=
  hF.2

/-- A probability measure `μ` on `ℝ` is infinitely divisible if and only if `cdf μ` is an
infinitely divisible cumulative distribution function. -/
theorem isInfinitelyDivisibleCdf_cdf {μ : Measure ℝ} [IsProbabilityMeasure μ] :
    IsInfinitelyDivisibleCdf (cdf μ) ↔ IsInfinitelyDivisible μ := by
  constructor
  · rintro ⟨hF, hid⟩
    have _ : IsProbabilityMeasure hF.toStieltjesFunction.measure := hF.isProbabilityMeasure_measure
    have hmeq : hF.toStieltjesFunction.measure = μ :=
      Measure.eq_of_cdf _ _ (StieltjesFunction.ext fun x ↦ congrFun hF.cdf_measure x)
    rwa [hmeq] at hid
  · intro hid
    refine ⟨isCdf_cdf μ, ?_⟩
    have _ : IsProbabilityMeasure (isCdf_cdf μ).toStieltjesFunction.measure :=
      (isCdf_cdf μ).isProbabilityMeasure_measure
    have hmeq : (isCdf_cdf μ).toStieltjesFunction.measure = μ :=
      Measure.eq_of_cdf _ _ (StieltjesFunction.ext fun x ↦ congrFun (isCdf_cdf μ).cdf_measure x)
    rwa [hmeq]

/-- Characterization of `ProbabilityTheory.IsInfinitelyDivisibleCdf` directly in terms of `n`-th
convolution-power CDF roots for every `n > 0`. -/
theorem isInfinitelyDivisibleCdf_iff_exists_root (F : ℝ → ℝ) :
    IsInfinitelyDivisibleCdf F ↔
      IsCdf F ∧ ∀ n : ℕ, 0 < n →
        ∃ G : ℝ → ℝ, ∃ hG : IsCdf G,
          (cdf (hG.toStieltjesFunction.measure.convolutionPower n) : ℝ → ℝ) = F := by
  constructor
  · rintro ⟨hF, hid⟩
    refine ⟨hF, fun n hn ↦ ?_⟩
    obtain ⟨ν, _, hνn⟩ := hid.exists_convolutionPower hn
    refine ⟨cdf ν, isCdf_cdf ν, ?_⟩
    have _ : IsProbabilityMeasure (isCdf_cdf ν).toStieltjesFunction.measure :=
      (isCdf_cdf ν).isProbabilityMeasure_measure
    have hmeq : (isCdf_cdf ν).toStieltjesFunction.measure = ν :=
      Measure.eq_of_cdf _ _ (StieltjesFunction.ext fun x ↦ congrFun (isCdf_cdf ν).cdf_measure x)
    rw [hmeq, hνn, hF.cdf_measure]
  · rintro ⟨hF, hroots⟩
    refine ⟨hF, hF.isProbabilityMeasure_measure, fun n hn ↦ ?_⟩
    obtain ⟨G, hG, hGF⟩ := hroots n hn
    have _ := hG.isProbabilityMeasure_measure
    have _ := hF.isProbabilityMeasure_measure
    refine ⟨hG.toStieltjesFunction.measure, hG.isProbabilityMeasure_measure, ?_⟩
    exact Measure.eq_of_cdf _ _
      (StieltjesFunction.ext fun x ↦ congrFun (by rw [hGF, hF.cdf_measure]) x)

end IsInfinitelyDivisibleCdf

end PaperLib.ProbabilityTheory

/-! ### Atomic–diffuse decomposition under convolution and convolution roots -/

namespace PaperLib.MeasureTheory.Measure

open _root_.MeasureTheory.Measure

section AtomicDiffuseConv

private instance sfinite_atomicPart {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [SFinite μ] : SFinite μ.atomicPart := by
  rw [atomicPart_def]
  infer_instance

private instance sfinite_diffusePart {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [SFinite μ] : SFinite μ.diffusePart := by
  rw [diffusePart_def]
  infer_instance

variable {G : Type*} [AddGroup G] [MeasurableSpace G] [MeasurableAdd₂ G]
  [MeasurableSingletonClass G]

/-- Singleton mass of an additive convolution on any measurable group with measurable
singletons. -/
theorem conv_singleton (μ ν : Measure G) [SFinite ν] (x : G) :
    (μ ∗ ν) {x} = ∫⁻ y, ν {-y + x} ∂μ := by
  rw [← lintegral_indicator_one (measurableSet_singleton x),
    Measure.lintegral_conv (measurable_one.indicator (measurableSet_singleton x))]
  refine lintegral_congr fun y ↦ ?_
  have hind : (fun z : G ↦ ({x} : Set G).indicator (1 : G → ℝ≥0∞) (y + z)) =
      ({-y + x} : Set G).indicator (1 : G → ℝ≥0∞) := by
    ext z
    by_cases hz : z = -y + x
    · subst hz
      simp
    · have hne : y + z ≠ x := fun hyz ↦ hz (eq_neg_add_iff_add_eq.mpr hyz)
      simp [hz, hne]
  rw [hind, lintegral_indicator_one (measurableSet_singleton (-y + x))]

/-- Symmetric singleton-mass formula for an additive convolution on any measurable group with
measurable singletons. -/
theorem conv_singleton_symm (μ ν : Measure G) [SFinite μ] [SFinite ν] (x : G) :
    (μ ∗ ν) {x} = ∫⁻ y, μ {x - y} ∂ν := by
  rw [Measure.conv, Measure.map_apply measurable_add (measurableSet_singleton x),
    Measure.prod_apply_symm (measurable_add (measurableSet_singleton x))]
  refine lintegral_congr fun y ↦ ?_
  have hpre : (fun z : G ↦ (z, y)) ⁻¹' ((fun p : G × G ↦ p.1 + p.2) ⁻¹' {x}) = {x - y} := by
    ext z
    simp [eq_sub_iff_add_eq]
  rw [hpre]

/-- Additive convolution on the right with an s-finite `NullSingletonClass` measure has
`NullSingletonClass`. -/
theorem nullSingletonClass_conv_of_right (μ ν : Measure G) [SFinite ν] [NullSingletonClass ν] :
    NullSingletonClass (μ ∗ ν) :=
  ⟨fun x ↦ by simp [conv_singleton]⟩

/-- Additive convolution on the left with an s-finite `NullSingletonClass` measure has
`NullSingletonClass`. -/
theorem nullSingletonClass_conv_of_left (μ ν : Measure G) [SFinite μ] [SFinite ν]
    [NullSingletonClass μ] : NullSingletonClass (μ ∗ ν) :=
  ⟨fun x ↦ by simp [conv_singleton_symm]⟩

private lemma diffusePart_conv_atomicPart_eq_zero (μ ν : Measure G) [SFinite μ] [SFinite ν] :
    (μ.atomicPart ∗ ν.atomicPart).diffusePart = 0 := by
  let S : Set G := ((μ.atomicPart ∗ ν.atomicPart).positiveSingletons)ᶜ
  have hS : MeasurableSet S := (measurableSet_positiveSingletons _).compl
  have hηS : (μ.atomicPart ∗ ν.atomicPart) S = 0 := by
    rw [Measure.conv, Measure.map_apply measurable_add hS,
      Measure.prod_apply (measurable_add hS)]
    refine (lintegral_eq_zero_iff (measurable_measure_prodMk_left (measurable_add hS))).mpr ?_
    have hae : ∀ᵐ x ∂μ.atomicPart, x ∈ μ.positiveSingletons := by
      rw [ae_iff]
      exact atomicPart_apply_compl μ
    filter_upwards [hae] with x hx
    refine measure_mono_null (fun y hy ↦ ?_) (atomicPart_apply_compl ν)
    have hηxy : (μ.atomicPart ∗ ν.atomicPart) {x + y} = 0 := by simpa [S] using hy
    have hle : μ.atomicPart {x} * ν.atomicPart {y} ≤ (μ.atomicPart ∗ ν.atomicPart) {x + y} := by
      calc μ.atomicPart {x} * ν.atomicPart {y}
        _ = (μ.atomicPart.prod ν.atomicPart) ({x} ×ˢ {y}) := (Measure.prod_prod _ _).symm
        _ ≤ (μ.atomicPart.prod ν.atomicPart) ((fun p : G × G ↦ p.1 + p.2) ⁻¹' {x + y}) :=
          measure_mono (fun p hp ↦ by
            simp only [Set.mem_prod, Set.mem_singleton_iff] at hp
            simp [hp.1, hp.2])
        _ = (μ.atomicPart ∗ ν.atomicPart) {x + y} :=
          (Measure.map_apply measurable_add (measurableSet_singleton (x + y))).symm
    rw [hηxy] at hle
    rcases mul_eq_zero.mp (le_antisymm hle bot_le) with hx0 | hy0
    · exfalso
      rw [atomicPart_apply_singleton] at hx0
      exact (Measure.mem_positiveSingletons_iff μ x).mp hx hx0
    · rw [atomicPart_apply_singleton] at hy0
      simpa using hy0
  rw [diffusePart_def, Measure.restrict_eq_zero.mpr hηS]

/-- The atomic part of a convolution of s-finite measures equals the convolution of their atomic
parts. -/
theorem atomicPart_conv (μ ν : Measure G) [SFinite μ] [SFinite ν] :
    (μ ∗ ν).atomicPart = μ.atomicPart ∗ ν.atomicPart := by
  let η : Measure G := μ.atomicPart ∗ ν.atomicPart
  let ρ : Measure G :=
    μ.atomicPart ∗ ν.diffusePart + μ.diffusePart ∗ ν.atomicPart + μ.diffusePart ∗ ν.diffusePart
  have hsplit : μ ∗ ν = η + ρ := by
    calc μ ∗ ν
      _ = (μ.atomicPart + μ.diffusePart) ∗ (ν.atomicPart + ν.diffusePart) := by
        rw [atomicPart_add_diffusePart, atomicPart_add_diffusePart]
      _ = μ.atomicPart ∗ (ν.atomicPart + ν.diffusePart) +
            μ.diffusePart ∗ (ν.atomicPart + ν.diffusePart) := Measure.add_conv _ _ _
      _ = (η + μ.atomicPart ∗ ν.diffusePart) +
            (μ.diffusePart ∗ ν.atomicPart + μ.diffusePart ∗ ν.diffusePart) := by
        rw [Measure.conv_add, Measure.conv_add]
      _ = η + ρ := by simp only [ρ, add_assoc]
  have _ : NullSingletonClass (μ.atomicPart ∗ ν.diffusePart) :=
    nullSingletonClass_conv_of_right μ.atomicPart ν.diffusePart
  have _ : NullSingletonClass (μ.diffusePart ∗ ν.atomicPart) :=
    nullSingletonClass_conv_of_left μ.diffusePart ν.atomicPart
  have _ : NullSingletonClass (μ.diffusePart ∗ ν.diffusePart) :=
    nullSingletonClass_conv_of_right μ.diffusePart ν.diffusePart
  have hρ_sing : ∀ z : G, ρ {z} = 0 := fun z ↦ by simp [ρ]
  have hpos_eq : (μ ∗ ν).positiveSingletons = η.positiveSingletons := by
    ext z
    simp [hsplit, hρ_sing z]
  have hη_eq : η.atomicPart = η := by
    have hsum := atomicPart_add_diffusePart η
    rwa [diffusePart_conv_atomicPart_eq_zero μ ν, add_zero] at hsum
  calc (μ ∗ ν).atomicPart
    _ = η.atomicPart := by
      refine Measure.ext fun s hs ↦ ?_
      rw [atomicPart_apply _ _ hs, atomicPart_apply _ _ hs, hpos_eq, hsplit, _root_.add_apply]
      have hcount : (s ∩ η.positiveSingletons).Countable :=
        (countable_positiveSingletons η).mono Set.inter_subset_right
      have hρ_zero : ρ (s ∩ η.positiveSingletons) = 0 := by
        let _ : NullSingletonClass ρ := ⟨hρ_sing⟩
        exact hcount.measure_zero ρ
      rw [hρ_zero, add_zero]
    _ = η := hη_eq

/-- The atomic part commutes with convolution powers for any s-finite measure on a measurable
group with measurable singletons. -/
theorem atomicPart_convolutionPower (μ : Measure G) [SFinite μ] (n : ℕ) :
    (μ.convolutionPower n).atomicPart = (μ.atomicPart).convolutionPower n := by
  induction n with
  | zero =>
    rw [convolutionPower_zero, convolutionPower_zero]
    have hdiff : (Measure.dirac (0 : G)).diffusePart = 0 := by
      rw [diffusePart_def, Measure.restrict_eq_zero]
      have h0 : (0 : G) ∈ (Measure.dirac (0 : G)).positiveSingletons := by simp
      rw [Measure.dirac_apply' _ (measurableSet_positiveSingletons _).compl,
        Set.indicator_of_notMem (by simp)]
    have hsum := atomicPart_add_diffusePart (Measure.dirac (0 : G))
    rwa [hdiff, add_zero] at hsum
  | succ n ih =>
    rw [convolutionPower_succ, atomicPart_conv, ih, convolutionPower_succ]

omit [MeasurableSingletonClass G] in
private lemma convolutionPower_univ (μ : Measure G) [SFinite μ] (n : ℕ) :
    (μ.convolutionPower n) Set.univ = (μ Set.univ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [convolutionPower_succ, Measure.conv, Measure.map_apply measurable_add MeasurableSet.univ,
      Set.preimage_univ, ← Set.univ_prod_univ, Measure.prod_prod, ih, pow_succ]

/-- **Discrete inheritance by convolution roots**: if a positive convolution power
`μ.convolutionPower n` (`n > 0`) of a finite measure `μ` is purely discrete (`diffusePart = 0`),
then `μ` itself is purely discrete (`μ.diffusePart = 0`). -/
theorem diffusePart_eq_zero_of_convolutionPower_diffusePart_eq_zero (μ : Measure G)
    [IsFiniteMeasure μ] {n : ℕ} (hn : 0 < n)
    (hdisc : (μ.convolutionPower n).diffusePart = 0) :
    μ.diffusePart = 0 := by
  have hpow : (μ.atomicPart Set.univ) ^ n = (μ Set.univ) ^ n := by
    rw [← convolutionPower_univ, ← atomicPart_convolutionPower, ← convolutionPower_univ]
    have hsum := atomicPart_add_diffusePart (μ.convolutionPower n)
    rw [hdisc, add_zero] at hsum
    rw [hsum]
  have hpow_real : (μ.atomicPart.real Set.univ) ^ n = (μ.real Set.univ) ^ n := by
    simp only [measureReal_def, ← ENNReal.toReal_pow]
    exact congrArg ENNReal.toReal hpow
  have hreal_eq : μ.atomicPart.real Set.univ = μ.real Set.univ :=
    (pow_left_inj₀ measureReal_nonneg measureReal_nonneg hn.ne').mp hpow_real
  have hsum_real : μ.atomicPart.real Set.univ + μ.diffusePart.real Set.univ = μ.real Set.univ := by
    have hsum := congrArg (fun η : Measure G ↦ η Set.univ) (atomicPart_add_diffusePart μ)
    rw [_root_.add_apply] at hsum
    have hto := congrArg ENNReal.toReal hsum
    rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at hto
    exact hto
  have hdiff_real : μ.diffusePart.real Set.univ = 0 := by linarith
  have hdiff_univ : μ.diffusePart Set.univ = 0 := by
    rw [← MeasureTheory.ofReal_measureReal (measure_ne_top _ _), hdiff_real, ENNReal.ofReal_zero]
  exact Measure.measure_univ_eq_zero.mp hdiff_univ

end AtomicDiffuseConv

end PaperLib.MeasureTheory.Measure

namespace PaperLib.ProbabilityTheory

open PaperLib.MeasureTheory.Measure

/-- Every positive probability convolution root of a discrete infinitely divisible measure on a
measurable group with measurable singletons is again discrete. -/
theorem IsInfinitelyDivisible.diffusePart_eq_zero_of_root {G : Type*} [AddGroup G]
    [MeasurableSpace G] [MeasurableAdd₂ G] [MeasurableSingletonClass G] {μ ν : Measure G}
    (hμ : IsInfinitelyDivisible μ) (hdisc : μ.diffusePart = 0) [IsProbabilityMeasure ν]
    {n : ℕ} (hn : 0 < n) (hroot : ν.convolutionPower n = μ) :
    ν.diffusePart = 0 := by
  have _ := hμ.isProbabilityMeasure
  exact diffusePart_eq_zero_of_convolutionPower_diffusePart_eq_zero ν hn (by rwa [hroot])

/-! ### Khintchine's zero-freeness theorem -/

section KhintchineZeroFree

private lemma one_sub_cos_two_mul_le (θ : ℝ) :
    1 - Real.cos (2 * θ) ≤ 4 * (1 - Real.cos θ) := by
  rw [Real.cos_two_mul]
  linarith [sq_nonneg (1 - Real.cos θ)]

/-- **Khintchine's zero-freeness theorem**: the characteristic function of any infinitely divisible
probability measure on a second-countable Borel real inner product space has no zeros. -/
theorem IsInfinitelyDivisible.charFun_ne_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {μ : Measure E} (hμ : IsInfinitelyDivisible μ) (t : E) : charFun μ t ≠ 0 := by
  have _ : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  let φ : E → ℝ := fun u ↦ ‖charFun μ u‖ ^ 2
  have hφ_cont : Continuous φ := (continuous_charFun.norm).pow 2
  have hφ0 : φ 0 = 1 := by simp [φ]
  have hopen : IsOpen {u : E | 0 < φ u} := isOpen_lt continuous_const hφ_cont
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp hopen 0 (by simp [hφ0])
  have hdouble : ∀ u : E, 0 < φ u → 0 < φ ((2 : ℝ) • u) := by
    intro u hφu
    by_contra hnot
    have hφ2u : φ ((2 : ℝ) • u) = 0 := le_antisymm (not_lt.mp hnot) (sq_nonneg _)
    have hbound : ∀ n : ℕ, 0 < n →
        1 - (φ ((2 : ℝ) • u)) ^ (1 / (n : ℝ)) ≤ 4 * (1 - (φ u) ^ (1 / (n : ℝ))) := by
      intro n hn
      obtain ⟨ν, hν, hνn⟩ := hμ.exists_convolutionPower hn
      have hpow (w : E) : (‖charFun ν w‖ ^ 2) ^ n = φ w := by
        dsimp only [φ]
        rw [← hνn, Measure.charFun_convolutionPower, norm_pow, ← pow_mul, mul_comm, pow_mul]
      have hrpow (w : E) : ‖charFun ν w‖ ^ 2 = (φ w) ^ (1 / (n : ℝ)) := by
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
        calc ‖charFun ν w‖ ^ 2
          _ = ((‖charFun ν w‖ ^ 2) ^ (n : ℝ)) ^ (1 / (n : ℝ)) := by
            rw [← Real.rpow_mul (sq_nonneg _), mul_one_div_cancel hn_pos.ne', Real.rpow_one]
          _ = (φ w) ^ (1 / (n : ℝ)) := by rw [Real.rpow_natCast, hpow w]
      rw [← hrpow ((2 : ℝ) • u), ← hrpow u,
        one_sub_norm_sq_charFun_eq_integral ν ((2 : ℝ) • u),
        one_sub_norm_sq_charFun_eq_integral ν u]
      have hint_cos (w : E) :
          Integrable (fun x : E ↦ 1 - Real.cos ⟪x, w⟫)
            (PaperLib.MeasureTheory.Measure.symmetrize ν) :=
        Integrable.of_bound
          ((continuous_const.sub (Real.continuous_cos.comp
            (continuous_id.inner continuous_const))).aestronglyMeasurable) 2
          (ae_of_all _ fun x ↦ by
            rw [Real.norm_eq_abs, abs_le]
            exact ⟨by linarith [Real.cos_le_one ⟪x, w⟫],
              by linarith [Real.neg_one_le_cos ⟪x, w⟫]⟩)
      rw [← integral_const_mul]
      refine integral_mono (hint_cos ((2 : ℝ) • u)) ((hint_cos u).const_mul 4) fun x ↦ ?_
      rw [inner_smul_right]
      exact one_sub_cos_two_mul_le ⟪x, u⟫
    have htend_inv : Tendsto (fun n : ℕ ↦ 1 / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have htend_rpow : Tendsto (fun n : ℕ ↦ (φ u) ^ (1 / (n : ℝ))) atTop (𝓝 1) := by
      have hcomp := (Real.continuousAt_const_rpow hφu.ne').tendsto.comp htend_inv
      simpa only [Function.comp_def, Real.rpow_zero] using hcomp
    have htend_rhs : Tendsto (fun n : ℕ ↦ 4 * (1 - (φ u) ^ (1 / (n : ℝ)))) atTop (𝓝 0) := by
      have hsub := (tendsto_const_nhds (x := (1 : ℝ)).sub htend_rpow).const_mul 4
      simpa only [sub_self, mul_zero] using hsub
    obtain ⟨N, hN⟩ := eventually_atTop.mp (htend_rhs.eventually (gt_mem_nhds one_pos))
    let n : ℕ := max N 1
    have hn_pos : 0 < n := Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right N 1)
    have hn_lt : 4 * (1 - (φ u) ^ (1 / (n : ℝ))) < 1 := hN n (le_max_left N 1)
    have hlhs : 1 - (φ ((2 : ℝ) • u)) ^ (1 / (n : ℝ)) = 1 := by
      have hne : (1 / (n : ℝ)) ≠ 0 := one_div_ne_zero (Nat.cast_ne_zero.mpr hn_pos.ne')
      rw [hφ2u, Real.zero_rpow hne, sub_zero]
    linarith [hbound n hn_pos]
  have hpow2 : ∀ (k : ℕ) (u : E), 0 < φ u → 0 < φ (((2 : ℝ) ^ k) • u) := by
    intro k u hφu
    induction k with
    | zero => simpa using hφu
    | succ k ih =>
      rw [pow_succ', mul_smul]
      exact hdouble _ ih
  obtain ⟨k, hk⟩ := ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).eventually
    (eventually_gt_atTop (‖t‖ / r))).exists
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  let u : E := ((2 : ℝ) ^ k)⁻¹ • t
  have hu_ball : u ∈ Metric.ball (0 : E) r := by
    rw [Metric.mem_ball, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr h2k_pos.le), div_lt_iff₀ hr_pos] at *
    calc ((2 : ℝ) ^ k)⁻¹ * ‖t‖
      _ = ‖t‖ / (2 : ℝ) ^ k := by rw [inv_mul_eq_div]
      _ < r := (div_lt_iff₀ h2k_pos).mpr (by linarith)
  have hφu : 0 < φ u := hr_ball hu_ball
  have hφt : 0 < φ t := by
    have ht_eq : ((2 : ℝ) ^ k) • u = t := by
      dsimp only [u]
      rw [smul_smul, mul_inv_cancel₀ h2k_pos.ne', one_smul]
    simpa only [ht_eq] using hpow2 k u hφu
  intro hzero
  simp [φ, hzero] at hφt

/-- Every infinitely divisible cumulative distribution function has a nowhere-vanishing
characteristic function on `ℝ`. -/
theorem IsInfinitelyDivisibleCdf.charFun_ne_zero {F : ℝ → ℝ}
    (hF : IsInfinitelyDivisibleCdf F) (t : ℝ) :
    charFun hF.isCdf.toStieltjesFunction.measure t ≠ 0 :=
  hF.isInfinitelyDivisible.charFun_ne_zero t

end KhintchineZeroFree

/-! ### Blum–Rosenblatt separation from zero for discrete infinitely divisible laws -/

section BlumRosenblatt

private lemma binomial_inv_add_one_sum (n : ℕ) (q : ℝ) :
    (n + 1 : ℝ) * q *
      (∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * q ^ k * (1 - q) ^ (n - k) / (k + 1 : ℝ)) =
      1 - (1 - q) ^ (n + 1) := by
  rw [Finset.mul_sum]
  have hterm : ∀ k ∈ Finset.range (n + 1),
      ((n + 1 : ℝ) * q) * ((n.choose k : ℝ) * q ^ k * (1 - q) ^ (n - k) / (k + 1 : ℝ)) =
        ((n + 1).choose (k + 1) : ℝ) * q ^ (k + 1) * (1 - q) ^ (n + 1 - (k + 1)) := by
    intro k _
    have hk_ne : (k + 1 : ℝ) ≠ 0 := by positivity
    have hchoose : ((n + 1 : ℝ) * (n.choose k : ℝ)) / (k + 1 : ℝ) =
        ((n + 1).choose (k + 1) : ℝ) := by
      rw [div_eq_iff hk_ne]
      exact_mod_cast Nat.add_one_mul_choose_eq n k
    rw [← hchoose, Nat.succ_sub_succ_eq_sub, pow_succ']
    ring
  rw [Finset.sum_congr rfl hterm]
  have hfull : (∑ j ∈ Finset.range (n + 2),
      ((n + 1).choose j : ℝ) * q ^ j * (1 - q) ^ (n + 1 - j)) = 1 := by
    have hadd := add_pow q (1 - q) (n + 1)
    have hlhs : (q + (1 - q)) ^ (n + 1) = 1 := by ring_nf
    rw [hlhs] at hadd
    trans ∑ j ∈ Finset.range (n + 1 + 1),
        q ^ j * (1 - q) ^ (n + 1 - j) * ↑((n + 1).choose j)
    · refine Finset.sum_congr rfl fun j _ ↦ by ring
    · exact hadd.symm
  rw [Finset.sum_range_succ' (fun j ↦ ((n + 1).choose j : ℝ) * q ^ j * (1 - q) ^ (n + 1 - j))
    (n + 1)] at hfull
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, pow_zero, Nat.sub_zero] at hfull
  linarith

private lemma measurable_ncard_support (n : ℕ) :
    Measurable fun z : Fin n → ℝ ↦ ((Function.support z).ncard : ℝ) := by
  have hcard : (fun z : Fin n → ℝ ↦ ((Function.support z).ncard : ℝ)) =
      fun z ↦ ∑ i : Fin n, if z i = 0 then (0 : ℝ) else 1 := by
    ext z
    have hEq : (Function.support z).ncard = (Finset.univ.filter fun i ↦ z i ≠ 0).card := by
      rw [← Set.ncard_coe_finset]
      congr 1
      ext i
      simp [Function.mem_support]
    rw [hEq, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hzi : z i = 0 <;> simp [hzi]
  rw [hcard]
  exact Finset.measurable_sum Finset.univ fun i _ ↦
    Measurable.ite ((measurableSet_singleton 0).preimage (measurable_pi_apply i))
      measurable_const measurable_const

private lemma integral_inv_support_add_one_pi (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (n : ℕ) :
    (n + 1 : ℝ) * ρ.real ({0}ᶜ) *
      (∫ z : Fin n → ℝ, 1 / ((Function.support z).ncard + 1 : ℝ) ∂Measure.pi fun _ ↦ ρ) =
      1 - (1 - ρ.real ({0}ᶜ)) ^ (n + 1) := by
  classical
  let P : Measure (Fin n → ℝ) := Measure.pi fun _ ↦ ρ
  let q : ℝ := ρ.real ({0}ᶜ)
  let A : Finset (Fin n) → Set (Fin n → ℝ) := fun S ↦
    Set.pi Set.univ fun i ↦ if i ∈ S then ({0}ᶜ : Set ℝ) else ({0} : Set ℝ)
  have hAm : ∀ S, MeasurableSet (A S) := fun S ↦
    MeasurableSet.univ_pi fun i ↦ by
      split_ifs
      · exact (measurableSet_singleton 0).compl
      · exact measurableSet_singleton 0
  have hAdisj : Pairwise (Function.onFun Disjoint A) := by
    intro S₁ S₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro z hz₁ hz₂
    apply hne
    ext i
    have h1 := hz₁ i (Set.mem_univ i)
    have h2 := hz₂ i (Set.mem_univ i)
    by_cases hi₁ : i ∈ S₁ <;> by_cases hi₂ : i ∈ S₂ <;> simp_all
  have hAunion : (⋃ S : Finset (Fin n), A S) = Set.univ := by
    ext z
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    refine ⟨Finset.univ.filter fun i ↦ z i ≠ 0, fun i _ ↦ ?_⟩
    by_cases hzi : z i = 0 <;> simp [hzi]
  have hsupp : ∀ (S : Finset (Fin n)) (z : Fin n → ℝ),
      z ∈ A S → (Function.support z).ncard = S.card := by
    intro S z hz
    have hEq : Function.support z = (S : Set (Fin n)) := by
      ext i
      have hi := hz i (Set.mem_univ i)
      by_cases h : i ∈ S <;> simp_all [Function.mem_support]
    rw [hEq, Set.ncard_coe_finset]
  have hPA : ∀ S : Finset (Fin n),
      P.real (A S) = q ^ S.card * (1 - q) ^ (n - S.card) := by
    intro S
    have hcompl : ρ.real ({0} : Set ℝ) = 1 - q := by
      have hadd := measureReal_add_measureReal_compl (μ := ρ) (measurableSet_singleton (0 : ℝ))
      simp only [measureReal_def, measure_univ, ENNReal.toReal_one] at hadd
      dsimp only [q]
      simp only [measureReal_def]
      linarith
    have hmeas : P (A S) = ∏ i : Fin n, ρ (if i ∈ S then ({0}ᶜ : Set ℝ) else {0}) := by
      dsimp only [P, A]
      rw [Measure.pi_pi]
    rw [measureReal_def, hmeas, ENNReal.toReal_prod]
    have hterm : ∀ i : Fin n,
        (ρ (if i ∈ S then ({0}ᶜ : Set ℝ) else {0})).toReal = if i ∈ S then q else 1 - q := by
      intro i
      split_ifs
      · rfl
      · simpa only [measureReal_def] using hcompl
    simp_rw [hterm, Finset.prod_ite, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.prod_const]
    have hnot : (Finset.univ.filter fun x ↦ x ∉ S).card = n - S.card := by
      rw [← Finset.sdiff_eq_filter, Finset.card_sdiff]
      simp
    rw [hnot]
  have hint_fn : Integrable (fun z : Fin n → ℝ ↦ 1 / ((Function.support z).ncard + 1 : ℝ)) P := by
    refine Integrable.of_bound ?_ 1 (ae_of_all _ fun z ↦ ?_)
    · exact (measurable_const.div
        ((measurable_ncard_support n).add measurable_const)).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), div_le_one (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) (Function.support z).ncard]
  have hint_sum :
      (∫ z : Fin n → ℝ, 1 / ((Function.support z).ncard + 1 : ℝ) ∂P) =
        ∑ S : Finset (Fin n), q ^ S.card * (1 - q) ^ (n - S.card) / (S.card + 1 : ℝ) := by
    rw [← setIntegral_univ, ← hAunion,
      integral_iUnion_fintype hAm hAdisj (fun S ↦ hint_fn.integrableOn)]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    have hcongr : Set.EqOn (fun z : Fin n → ℝ ↦ 1 / ((Function.support z).ncard + 1 : ℝ))
        (fun _ ↦ 1 / (S.card + 1 : ℝ)) (A S) := fun z hz ↦ by
      dsimp only
      rw [hsupp S z hz]
    rw [setIntegral_congr_fun (hAm S) hcongr, setIntegral_const, smul_eq_mul, hPA S]
    ring
  have hgroup :
      (∑ S : Finset (Fin n), q ^ S.card * (1 - q) ^ (n - S.card) / (S.card + 1 : ℝ)) =
        ∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℝ) * q ^ k * (1 - q) ^ (n - k) / (k + 1 : ℝ) := by
    rw [← Finset.powerset_univ, Finset.powerset_card_biUnion,
      Finset.sum_biUnion (fun i _ j _ hij ↦ Finset.disjoint_powersetCard_of_ne hij _ _)]
    simp only [Finset.card_univ, Fintype.card_fin]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hconst : ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        q ^ S.card * (1 - q) ^ (n - S.card) / (S.card + 1 : ℝ) =
          q ^ k * (1 - q) ^ (n - k) / (k + 1 : ℝ) := fun S hS ↦ by
      rw [(Finset.mem_powersetCard.mp hS).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [hint_sum, hgroup]
  exact binomial_inv_add_one_sum n q

private lemma real_symmetrize_singleton_zero_pos {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hdisc : μ.diffusePart = 0) :
    0 < (symmetrize μ).real {0} := by
  have hatom : μ.atomicPart = μ := by
    have hsum := Measure.atomicPart_add_diffusePart μ
    rwa [hdisc, add_zero] at hsum
  have hpos_ne : μ.positiveSingletons.Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have hzero : μ.atomicPart Set.univ = 0 := by
      rw [Measure.atomicPart_apply _ _ MeasurableSet.univ, hempty, Set.univ_inter, measure_empty]
    rw [hatom, measure_univ] at hzero
    exact one_ne_zero hzero
  obtain ⟨x₀, hx₀⟩ := hpos_ne
  have hμx₀ : 0 < μ.real {x₀} := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos (by simpa using hx₀) (measure_ne_top μ {x₀})
  have hle : (μ {x₀}) * (μ {x₀}) ≤ symmetrize μ {0} := by
    have hneg : (μ.map Neg.neg) {-x₀} = μ {x₀} := by
      rw [Measure.map_apply measurable_neg (measurableSet_singleton (-x₀))]
      congr 1
      ext y
      simp
    calc μ {x₀} * μ {x₀}
      _ = (μ.prod (μ.map Neg.neg)) ({x₀} ×ˢ {-x₀}) := by rw [Measure.prod_prod, hneg]
      _ ≤ (μ.prod (μ.map Neg.neg)) ((fun p : ℝ × ℝ ↦ p.1 + p.2) ⁻¹' {0}) :=
        measure_mono fun p hp ↦ by
          simp only [Set.mem_prod, Set.mem_singleton_iff] at hp
          simp [hp.1, hp.2]
      _ = symmetrize μ {0} := by
        rw [symmetrize_def, Measure.conv,
          Measure.map_apply measurable_add (measurableSet_singleton 0)]
  have hle_real : (μ.real {x₀}) ^ 2 ≤ (symmetrize μ).real {0} := by
    rw [sq, measureReal_def, measureReal_def, ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (measure_ne_top _ _) hle
  exact lt_of_lt_of_le (sq_pos_of_pos hμx₀) hle_real

private lemma signFlip_measurePreserving (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    (hsymm : ρ.map Neg.neg = ρ) (n : ℕ) (b : Fin n → Bool) :
    MeasurePreserving (fun (z : Fin n → ℝ) i ↦ if b i then z i else -z i)
      (Measure.pi fun _ ↦ ρ) (Measure.pi fun _ ↦ ρ) := by
  let g : Fin n → ℝ → ℝ := fun i x ↦ if b i then x else -x
  have hg : ∀ i, MeasurePreserving (g i) ρ ρ := fun i ↦ by
    cases hbi : b i
    · simpa [g, hbi] using (⟨measurable_neg, hsymm⟩ : MeasurePreserving Neg.neg ρ ρ)
    · simpa [g, hbi] using (⟨measurable_id, Measure.map_id⟩ : MeasurePreserving (fun x ↦ x) ρ ρ)
  simpa [g] using measurePreserving_pi (fun _ : Fin n ↦ ρ) (fun _ : Fin n ↦ ρ) hg

private lemma blum_rosenblatt_root_compl_le_quarter {n : ℕ} {ρ : Measure ℝ}
    [IsProbabilityMeasure ρ] (hsymm : ρ.map Neg.neg = ρ)
    (hbound : 4 ≤ (n + 1 : ℝ) * ((ρ.convolutionPower n).real {0}) ^ 2) :
    ρ.real ({0}ᶜ) ≤ 1 / 4 := by
  let P : Measure (Fin n → ℝ) := Measure.pi fun _ ↦ ρ
  let U : Measure (Fin n → Bool) := uniformBoolCubeMeasure (Fin n)
  let c₀ : ℝ := (ρ.convolutionPower n).real {0}
  let q : ℝ := ρ.real ({0}ᶜ)
  have hP0 : P.real {z : Fin n → ℝ | ∑ i, z i = 0} = c₀ := by
    have hsum_meas : Measurable fun z : Fin n → ℝ ↦ ∑ i, z i :=
      Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i
    have hmap : P.map (fun z : Fin n → ℝ ↦ ∑ i, z i) = ρ.convolutionPower n := by
      simpa only [Fintype.card_fin] using Measure.map_sum_pi_eq_convolutionPower (ι := Fin n) ρ
    change (P ((fun z : Fin n → ℝ ↦ ∑ i, z i) ⁻¹' {0})).toReal = (ρ.convolutionPower n).real {0}
    rw [← Measure.map_apply hsum_meas (measurableSet_singleton 0), hmap, measureReal_def]
  let F : (Fin n → Bool) → (Fin n → ℝ) → ℝ := fun b z ↦
    if (∑ i, if b i then z i else -z i) = 0 then 1 else 0
  have hF_meas : Measurable (Function.uncurry F) := by
    refine Measurable.ite ?_ measurable_const measurable_const
    have hsum_meas : Measurable fun p : (Fin n → Bool) × (Fin n → ℝ) ↦
        ∑ i, if p.1 i then p.2 i else -p.2 i :=
      measurable_from_prod_countable_right fun b ↦
        Finset.measurable_sum Finset.univ fun i _ ↦ by
          dsimp only
          by_cases hbi : b i
          · simp only [hbi, ↓reduceIte]; exact measurable_pi_apply i
          · simp only [hbi, Bool.false_eq_true, ↓reduceIte]; exact (measurable_pi_apply i).neg
    exact hsum_meas (measurableSet_singleton 0)
  have hF_int : Integrable (Function.uncurry F) (U.prod P) :=
    Integrable.of_bound hF_meas.aestronglyMeasurable 1 (ae_of_all _ fun p ↦ by
      dsimp only [Function.uncurry, F]
      split_ifs <;> norm_num)
  have hFb : ∀ b : Fin n → Bool, ∫ z, F b z ∂P = c₀ := by
    intro b
    have hmp := signFlip_measurePreserving ρ hsymm n b
    have hmeas_b : MeasurableSet {z : Fin n → ℝ | ∑ i, z i = 0} :=
      (Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i)
        (measurableSet_singleton 0)
    have hpre : (fun z : Fin n → ℝ ↦ fun i ↦ if b i then z i else -z i) ⁻¹'
        {z : Fin n → ℝ | ∑ i, z i = 0} =
        {z : Fin n → ℝ | (∑ i, if b i then z i else -z i) = 0} := rfl
    have hmeas_pre : MeasurableSet {z : Fin n → ℝ | (∑ i, if b i then z i else -z i) = 0} := by
      rw [← hpre]
      exact hmeas_b.preimage hmp.measurable
    have hPb : P.real {z : Fin n → ℝ | (∑ i, if b i then z i else -z i) = 0} = c₀ := by
      rw [← hpre]
      change (P ((fun z i ↦ if b i then z i else -z i) ⁻¹' {z | ∑ i, z i = 0})).toReal = c₀
      rw [hmp.measure_preimage hmeas_b.nullMeasurableSet, ← measureReal_def, hP0]
    have hF_ind : (fun z ↦ F b z) =
        {z : Fin n → ℝ | (∑ i, if b i then z i else -z i) = 0}.indicator (fun _ ↦ (1 : ℝ)) := by
      ext z
      simp [F, Set.indicator]
    rw [hF_ind, integral_indicator hmeas_pre, setIntegral_const, smul_eq_mul, mul_one, hPb]
  have hswap : c₀ = ∫ z, U.real {b : Fin n → Bool | (∑ i, if b i then z i else -z i) = 0} ∂P := by
    calc c₀
      _ = ∫ b, c₀ ∂U := by simp
      _ = ∫ b, ∫ z, F b z ∂P ∂U := integral_congr_ae (ae_of_all _ fun b ↦ (hFb b).symm)
      _ = ∫ z, ∫ b, F b z ∂U ∂P := integral_integral_swap hF_int
      _ = ∫ z, U.real {b : Fin n → Bool | (∑ i, if b i then z i else -z i) = 0} ∂P := by
        refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
        change ∫ b, F b z ∂U = _
        have hF_ind : (fun b ↦ F b z) =
            {b : Fin n → Bool | (∑ i, if b i then z i else -z i) = 0}.indicator
              (fun _ ↦ (1 : ℝ)) := by
          ext b
          simp [F, Set.indicator]
        rw [hF_ind, integral_indicator .of_discrete, setIntegral_const, smul_eq_mul, mul_one]
  let g : (Fin n → ℝ) → ℝ := fun z ↦ 1 / Real.sqrt ((Function.support z).ncard + 1)
  have hg_le : ∀ z : Fin n → ℝ,
      U.real {b : Fin n → Bool | (∑ i, if b i then z i else -z i) = 0} ≤ g z := by
    intro z
    have hset : {b : Fin n → Bool | (∑ i, if b i then z i else -z i) = 0} =
        {b : Fin n → Bool | (∑ i, if b i then 2 * z i else 0) = ∑ i, z i} := by
      ext b
      have hterm (i : Fin n) :
          (if b i then z i else -z i) = (if b i then 2 * z i else 0) - z i := by
        by_cases hbi : b i
        · simp [hbi]; ring
        · simp [hbi]
      rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, Finset.sum_congr rfl fun i _ ↦ hterm i,
        Finset.sum_sub_distrib, sub_eq_zero]
    have hsupp : Function.support (fun i ↦ 2 * z i) = Function.support z := by
      ext i
      simp [Function.mem_support]
    rw [hset]
    simpa only [g, hsupp] using
      littlewood_offord_real_le_inv_sqrt_add_one (fun i ↦ 2 * z i) (∑ i, z i)
  have hg_meas : Measurable g :=
    measurable_const.div ((measurable_ncard_support n).add measurable_const).sqrt
  have hg_int : Integrable g P :=
    Integrable.of_bound hg_meas.aestronglyMeasurable 1 (ae_of_all _ fun z ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), div_le_one (by positivity)]
      have hge : (1 : ℝ) ≤ (Function.support z).ncard + 1 := by
        linarith [Nat.cast_nonneg (α := ℝ) (Function.support z).ncard]
      exact Real.one_le_sqrt.mpr hge)
  have hU_int : Integrable
      (fun z ↦ U.real {b : Fin n → Bool | (∑ i, if b i then z i else -z i) = 0}) P := by
    have hmeas : Measurable
        (fun z : Fin n → ℝ ↦ U.real {b : Fin n → Bool | (∑ i, if b i then z i else -z i) = 0}) := by
      have hsum_b : ∀ b : Fin n → Bool,
          Measurable fun z : Fin n → ℝ ↦ if (∑ i, if b i then z i else -z i) = 0 then
            (U.real {b} : ℝ) else 0 := fun b ↦
        Measurable.ite ((measurableSet_singleton 0).preimage
          (Finset.measurable_sum Finset.univ fun i _ ↦ by
            by_cases hbi : b i
            · simp only [hbi, ↓reduceIte]; exact measurable_pi_apply i
            · simp only [hbi, Bool.false_eq_true, ↓reduceIte]; exact (measurable_pi_apply i).neg))
          measurable_const measurable_const
      have hEq : (fun z : Fin n → ℝ ↦
          U.real {b : Fin n → Bool | (∑ i, if b i then z i else -z i) = 0}) =
          fun z ↦ ∑ b : Fin n → Bool,
            if (∑ i, if b i then z i else -z i) = 0 then U.real {b} else 0 := by
        ext z
        let S : Finset (Fin n → Bool) :=
          Finset.univ.filter fun b ↦ (∑ i, if b i then z i else -z i) = 0
        have hS : ({b : Fin n → Bool | (∑ i, if b i then z i else -z i) = 0} :
            Set (Fin n → Bool)) = (S : Set (Fin n → Bool)) := by
          ext b; simp [S]
        rw [hS, measureReal_def,
          show (S : Set (Fin n → Bool)) = ⋃ b ∈ S, ({b} : Set (Fin n → Bool)) by
            ext b
            exact ⟨fun hb ↦ Set.mem_biUnion hb rfl,
              fun hb ↦ by rcases Set.mem_iUnion₂.mp hb with ⟨i, hi, rfl⟩; exact hi⟩,
          measure_biUnion_finset (fun x _ y _ hxy ↦ by simp [hxy]) (fun _ _ ↦ .of_discrete),
          ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]
        simp_rw [← measureReal_def, S, Finset.sum_filter]
      rw [hEq]
      exact Finset.measurable_sum Finset.univ fun b _ ↦ hsum_b b
    exact Integrable.of_bound hmeas.aestronglyMeasurable 1 (ae_of_all _ fun _ ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
      exact measureReal_le_one)
  have hc₀_le_m : c₀ ≤ ∫ z, g z ∂P := by
    rw [hswap]
    exact integral_mono hU_int hg_int hg_le
  have hg2_int : Integrable (fun z ↦ g z ^ 2) P :=
    Integrable.of_bound (hg_meas.pow_const 2).aestronglyMeasurable 1 (ae_of_all _ fun z ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), sq_le_one_iff_abs_le_one,
        abs_of_nonneg (by positivity)]
      dsimp only [g]
      rw [div_le_one (by positivity)]
      have hge : (1 : ℝ) ≤ (Function.support z).ncard + 1 := by
        linarith [Nat.cast_nonneg (α := ℝ) (Function.support z).ncard]
      exact Real.one_le_sqrt.mpr hge)
  have hm_sq_le : (∫ z, g z ∂P) ^ 2 ≤ ∫ z, g z ^ 2 ∂P := by
    let m : ℝ := ∫ z, g z ∂P
    have hvar : 0 ≤ ∫ z, (g z - m) ^ 2 ∂P := integral_nonneg fun z ↦ sq_nonneg _
    have hexp : (fun z ↦ (g z - m) ^ 2) =
        fun z ↦ g z ^ 2 - 2 * m * g z + m ^ 2 := funext fun z ↦ by ring
    have hint1 : Integrable (fun z ↦ g z ^ 2 - 2 * m * g z) P :=
      hg2_int.sub (hg_int.const_mul (2 * m))
    rw [hexp, integral_add hint1 (integrable_const _), integral_sub hg2_int (hg_int.const_mul _),
      integral_const_mul, integral_const, measureReal_def, measure_univ, ENNReal.toReal_one,
      smul_eq_mul, one_mul] at hvar
    linarith
  have hc₀_sq_le : c₀ ^ 2 ≤ ∫ z, g z ^ 2 ∂P :=
    (by simpa only [sq] using mul_self_le_mul_self measureReal_nonneg hc₀_le_m : c₀ ^ 2 ≤ _).trans
      hm_sq_le
  have hg2_eq : (fun z : Fin n → ℝ ↦ g z ^ 2) =
      fun z ↦ 1 / ((Function.support z).ncard + 1 : ℝ) := by
    ext z
    dsimp only [g]
    rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
  rw [hg2_eq] at hc₀_sq_le
  have hmain := mul_le_mul_of_nonneg_left hc₀_sq_le
    (mul_nonneg (Nat.cast_add_one_pos n).le (measureReal_nonneg (μ := ρ) (s := {0}ᶜ)))
  have hid_sum := integral_inv_support_add_one_pi ρ n
  change (n + 1 : ℝ) * q * c₀ ^ 2 ≤
      (n + 1 : ℝ) * ρ.real {0}ᶜ * ∫ z, 1 / ((Function.support z).ncard + 1 : ℝ) ∂P at hmain
  rw [hid_sum] at hmain
  have h1mq : 0 ≤ 1 - q := by
    have : q ≤ 1 := measureReal_le_one
    linarith
  have hrhs : 1 - (1 - q) ^ (n + 1) ≤ 1 := by linarith [pow_nonneg h1mq (n + 1)]
  have hlhs : 4 * q ≤ (n + 1 : ℝ) * q * c₀ ^ 2 := by
    have hq0 : 0 ≤ q := measureReal_nonneg
    calc 4 * q
      _ ≤ ((n + 1 : ℝ) * c₀ ^ 2) * q := mul_le_mul_of_nonneg_right hbound hq0
      _ = (n + 1 : ℝ) * q * c₀ ^ 2 := by ring
  linarith

/-- **Blum–Rosenblatt separation theorem**: the characteristic function of any discrete
infinitely divisible probability measure on `ℝ` (`μ.diffusePart = 0`) is uniformly bounded away
from zero on `ℝ`. -/
theorem IsInfinitelyDivisible.exists_pos_le_norm_charFun_of_diffusePart_eq_zero
    {μ : Measure ℝ} (hμ : IsInfinitelyDivisible μ) (hdisc : μ.diffusePart = 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, c ≤ ‖charFun μ t‖ := by
  have _ : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  let c₀ : ℝ := (PaperLib.MeasureTheory.Measure.symmetrize μ).real {0}
  have hc₀_pos : 0 < c₀ := real_symmetrize_singleton_zero_pos hdisc
  obtain ⟨N, hN⟩ := exists_nat_gt (4 / c₀ ^ 2)
  let n : ℕ := N + 1
  have hn_pos : 0 < n := Nat.succ_pos N
  have hbound : 4 ≤ (n + 1 : ℝ) * c₀ ^ 2 := by
    have hlt : 4 < (N : ℝ) * c₀ ^ 2 := (div_lt_iff₀ (sq_pos_of_pos hc₀_pos)).mp hN
    have hN_le : (N : ℝ) ≤ n + 1 := by exact_mod_cast Nat.le_add_right N 2
    exact hlt.le.trans (mul_le_mul_of_nonneg_right hN_le (sq_nonneg c₀))
  obtain ⟨ν, hν, hνn⟩ := hμ.exists_convolutionPower hn_pos
  let ρ : Measure ℝ := PaperLib.MeasureTheory.Measure.symmetrize ν
  have hρ_pow : ρ.convolutionPower n = PaperLib.MeasureTheory.Measure.symmetrize μ := by
    rw [← symmetrize_convolutionPower, hνn]
  have hbound' : 4 ≤ (n + 1 : ℝ) * ((ρ.convolutionPower n).real {0}) ^ 2 := by
    simpa only [hρ_pow] using hbound
  have hq : ρ.real ({0}ᶜ) ≤ 1 / 4 :=
    blum_rosenblatt_root_compl_le_quarter (map_neg_symmetrize ν) hbound'
  have hρ0 : 3 / 4 ≤ ρ.real {0} := by
    have hadd := measureReal_add_measureReal_compl (μ := ρ) (measurableSet_singleton (0 : ℝ))
    simp only [measureReal_def, measure_univ, ENNReal.toReal_one] at hadd
    rw [measureReal_def] at hq ⊢
    linarith
  have hν_lb : ∀ t : ℝ, 1 / 2 ≤ ‖charFun ν t‖ ^ 2 := by
    intro t
    have hint_exp : Integrable (fun x : ℝ ↦ Complex.exp (⟪x, t⟫ * Complex.I)) ρ :=
      integrable_exp_inner_mul_I t
    have hre : ‖charFun ν t‖ ^ 2 = ∫ x : ℝ, Real.cos (x * t) ∂ρ := by
      have hsymm : (charFun ρ t).re = ‖charFun ν t‖ ^ 2 := by
        rw [charFun_symmetrize, Complex.ofReal_re]
      rw [← hsymm, charFun_apply, ← RCLike.re_to_complex, ← integral_re hint_exp]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only
      rw [RCLike.re_to_complex]
      simp only [RCLike.inner_apply, conj_trivial]
      rw [mul_comm t x, ← Complex.exp_ofReal_mul_I_re]
    have hint_cos : Integrable (fun x : ℝ ↦ Real.cos (x * t)) ρ := by
      have hre' := hint_exp.re
      simpa only [RCLike.re_to_complex, RCLike.inner_apply, conj_trivial, mul_comm t,
        ← Complex.exp_ofReal_mul_I_re] using hre'
    let lb : ℝ → ℝ := fun x ↦ 2 * ({0} : Set ℝ).indicator (fun _ ↦ (1 : ℝ)) x - 1
    have hlb_int : Integrable lb ρ :=
      ((integrable_const (1 : ℝ)).indicator (measurableSet_singleton 0) |>.const_mul 2).sub
        (integrable_const _)
    have hlb_val : ∫ x, lb x ∂ρ = 2 * ρ.real {0} - 1 := by
      dsimp only [lb]
      rw [integral_sub
          ((integrable_const (1 : ℝ)).indicator (measurableSet_singleton 0) |>.const_mul 2)
          (integrable_const _),
        integral_const_mul, integral_indicator (measurableSet_singleton 0),
        setIntegral_const, smul_eq_mul, mul_one, integral_const, smul_eq_mul, mul_one]
      simp only [measureReal_def, measure_univ, ENNReal.toReal_one]
    have hlb_le : ∀ x : ℝ, lb x ≤ Real.cos (x * t) := by
      intro x
      by_cases hx : x = 0
      · subst hx
        simp [lb]
        norm_num
      · simp [lb, hx, Real.neg_one_le_cos]
    rw [hre]
    linarith [integral_mono hlb_int hint_cos hlb_le]
  let c : ℝ := Real.sqrt ((1 / 2 : ℝ) ^ n)
  refine ⟨c, Real.sqrt_pos.mpr (by positivity), fun t ↦ ?_⟩
  have hsq : c ^ 2 ≤ ‖charFun μ t‖ ^ 2 := by
    rw [Real.sq_sqrt (by positivity), ← hνn, Measure.charFun_convolutionPower, norm_pow,
      ← pow_mul, mul_comm, pow_mul]
    exact pow_le_pow_left₀ (by positivity) (hν_lb t) n
  exact le_of_sq_le_sq hsq (norm_nonneg _)

/-- Every discrete infinitely divisible cumulative distribution function has its characteristic
function uniformly bounded away from zero on `ℝ`. -/
theorem IsInfinitelyDivisibleCdf.exists_pos_le_norm_charFun_of_diffusePart_eq_zero
    {F : ℝ → ℝ} (hF : IsInfinitelyDivisibleCdf F)
    (hdisc : hF.isCdf.toStieltjesFunction.measure.diffusePart = 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, c ≤ ‖charFun hF.isCdf.toStieltjesFunction.measure t‖ :=
  hF.isInfinitelyDivisible.exists_pos_le_norm_charFun_of_diffusePart_eq_zero hdisc

end BlumRosenblatt

/-! ### Compound Poisson, Gaussian, and non-vacuity / sharpness witnesses -/

section CompoundPoissonAndWitnesses

/-- Positive convolution powers of a compound Poisson measure multiply its rate. -/
theorem compoundPoissonMeasure_convolutionPower {α : Type*} [MeasurableSpace α] [AddMonoid α]
    [MeasurableAdd₂ α] (r : ℝ≥0) (μ : Measure α) [SFinite μ] (n : ℕ) :
    (compoundPoissonMeasure r μ).convolutionPower n = compoundPoissonMeasure (n • r) μ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Measure.convolutionPower_succ, ih, compoundPoissonMeasure_conv_compoundPoissonMeasure,
      succ_nsmul]

/-- Every compound Poisson measure with a probability jump law is infinitely divisible. -/
theorem isInfinitelyDivisible_compoundPoissonMeasure {α : Type*} [MeasurableSpace α] [AddMonoid α]
    [MeasurableAdd₂ α] (r : ℝ≥0) (μ : Measure α) [IsProbabilityMeasure μ] :
    IsInfinitelyDivisible (compoundPoissonMeasure r μ) := by
  refine ⟨inferInstance, fun n hn ↦ ⟨compoundPoissonMeasure (r / (n : ℝ≥0)) μ, inferInstance, ?_⟩⟩
  rw [compoundPoissonMeasure_convolutionPower, nsmul_eq_mul,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne')]

/-- Every compound Poisson measure generated by a finite intensity `ν` (via its total mass
`(ν Set.univ).toNNReal` and conditioned jump law `cond ν Set.univ`) is infinitely divisible. -/
theorem isInfinitelyDivisible_compoundPoissonMeasure_cond {α : Type*} [MeasurableSpace α]
    [AddMonoid α] [MeasurableAdd₂ α] (ν : Measure α) [IsFiniteMeasure ν] :
    IsInfinitelyDivisible
      (compoundPoissonMeasure (ν Set.univ).toNNReal (ProbabilityTheory.cond ν Set.univ)) := by
  by_cases hν : ν Set.univ = 0
  · simp only [hν, ENNReal.toNNReal_zero, compoundPoissonMeasure_zero]
    exact isInfinitelyDivisible_dirac_zero
  · have _ := cond_isProbabilityMeasure hν
    exact isInfinitelyDivisible_compoundPoissonMeasure _ _

/-- Any shifted compound Poisson law `dirac γ ∗ compoundPoissonMeasure (ν Set.univ).toNNReal
(cond ν Set.univ)` on a measurable real vector space is infinitely divisible. -/
theorem isInfinitelyDivisible_dirac_conv_compoundPoissonMeasure_cond {E : Type*} [MeasurableSpace E]
    [AddCommMonoid E] [Module ℝ E] [MeasurableAdd₂ E] (γ : E) (ν : Measure E)
    [IsFiniteMeasure ν] :
    IsInfinitelyDivisible
      (Measure.dirac γ ∗
        compoundPoissonMeasure (ν Set.univ).toNNReal (ProbabilityTheory.cond ν Set.univ)) :=
  (isInfinitelyDivisible_dirac γ).conv (isInfinitelyDivisible_compoundPoissonMeasure_cond ν)

/-- Convolution powers of a real Gaussian measure add its mean and variance `n`-fold. -/
theorem gaussianReal_convolutionPower (m : ℝ) (v : ℝ≥0) (n : ℕ) :
    (gaussianReal m v).convolutionPower n = gaussianReal (n * m) (n * v) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Measure.convolutionPower_succ, ih, gaussianReal_conv_gaussianReal]
    push_cast
    ring_nf

/-- Every real Gaussian measure `gaussianReal m v` is infinitely divisible. -/
theorem gaussianReal_isInfinitelyDivisible (m : ℝ) (v : ℝ≥0) :
    IsInfinitelyDivisible (gaussianReal m v) := by
  refine ⟨inferInstance, fun n hn ↦ ⟨gaussianReal (m / n) (v / n), inferInstance, ?_⟩⟩
  have hn_real : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hn_nnreal : (n : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [gaussianReal_convolutionPower, mul_div_cancel₀ _ hn_real, mul_div_cancel₀ _ hn_nnreal]

/-- Non-degenerate `[Nontrivial]` positive witness: the unit-rate Poisson law on `ℝ` is
infinitely divisible, purely discrete (`diffusePart = 0`), and not concentrated at a point. -/
theorem isInfinitelyDivisible_compoundPoisson_dirac_one :
    let μ : Measure ℝ := compoundPoissonMeasure 1 (Measure.dirac 1)
    IsInfinitelyDivisible μ ∧ μ.diffusePart = 0 ∧ μ {0} ≠ 1 := by
  intro μ
  have hid : IsInfinitelyDivisible μ :=
    isInfinitelyDivisible_compoundPoissonMeasure 1 (Measure.dirac 1)
  have hmap : μ = (poissonMeasure 1).map ((↑) : ℕ → ℝ) := by
    simpa only [μ, nsmul_eq_mul, mul_one] using compoundPoissonMeasure_dirac (1 : ℝ≥0) (1 : ℝ)
  have hm_cast : Measurable ((↑) : ℕ → ℝ) := measurable_from_top
  have hdiff : μ.diffusePart = 0 := by
    rw [Measure.diffusePart_def, Measure.restrict_eq_zero]
    have hsub : μ.positiveSingletons ⊇ Set.range ((↑) : ℕ → ℝ) := by
      rintro _ ⟨k, rfl⟩
      rw [Measure.mem_positiveSingletons_iff, hmap,
        Measure.map_apply hm_cast (measurableSet_singleton (k : ℝ))]
      have hpre : ((↑) : ℕ → ℝ) ⁻¹' {(k : ℝ)} = {k} := by
        ext j; simp
      rw [hpre, poissonMeasure_singleton_ne_zero_iff]
      exact Or.inl one_ne_zero
    refine measure_mono_null (Set.compl_subset_compl.mpr hsub) ?_
    rw [hmap, Measure.map_apply hm_cast (Set.countable_range _).measurableSet.compl]
    have hpre : ((↑) : ℕ → ℝ) ⁻¹' (Set.range ((↑) : ℕ → ℝ))ᶜ = ∅ := by
      ext k; simp
    rw [hpre, measure_empty]
  have h0 : μ {0} ≠ 1 := by
    rw [hmap, Measure.map_apply hm_cast (measurableSet_singleton (0 : ℝ))]
    have hpre : ((↑) : ℕ → ℝ) ⁻¹' {(0 : ℝ)} = {0} := by
      ext k; simp
    rw [hpre]
    exact mt (poissonMeasure_singleton_zero_eq_one_iff (r := 1)).mp one_ne_zero
  exact ⟨hid, hdiff, h0⟩

/-- Positive non-vacuity witness for `ProbabilityTheory.IsInfinitelyDivisible` on `ℝ`. -/
theorem exists_isInfinitelyDivisible : ∃ μ : Measure ℝ, IsInfinitelyDivisible μ :=
  ⟨_, isInfinitelyDivisible_compoundPoisson_dirac_one.1⟩

/-- Negative non-tautology witness for `ProbabilityTheory.IsInfinitelyDivisible`: the symmetric
two-point Bernoulli law `(1/2) • δ₀ + (1/2) • δ₁` is a probability measure on `ℝ` that is not
infinitely divisible because `charFun μ π = 0`. -/
theorem exists_not_isInfinitelyDivisible :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ ¬ IsInfinitelyDivisible μ := by
  let μ : Measure ℝ := (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 1
  have hprob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    simp only [μ, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, measure_univ,
      smul_eq_mul, mul_one]
    exact ENNReal.add_halves 1
  have hchar : charFun μ Real.pi = 0 := by
    have h0 : Integrable (fun x : ℝ ↦ Complex.exp (⟪x, Real.pi⟫ * Complex.I))
        ((1 / 2 : ℝ≥0∞) • Measure.dirac 0) :=
      (integrable_dirac (by simp)).smul_measure (by simp)
    have h1 : Integrable (fun x : ℝ ↦ Complex.exp (⟪x, Real.pi⟫ * Complex.I))
        ((1 / 2 : ℝ≥0∞) • Measure.dirac 1) :=
      (integrable_dirac (by simp)).smul_measure (by simp)
    rw [charFun_apply, integral_add_measure h0 h1, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac]
    simp only [RCLike.inner_apply, conj_trivial, mul_zero, Complex.ofReal_zero, mul_one,
      Complex.exp_pi_mul_I, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
    norm_num
  exact ⟨μ, hprob, fun hμ ↦ hμ.charFun_ne_zero Real.pi hchar⟩

/-- Positive non-vacuity witness for `ProbabilityTheory.IsInfinitelyDivisibleCdf`. -/
theorem exists_isInfinitelyDivisibleCdf : ∃ F : ℝ → ℝ, IsInfinitelyDivisibleCdf F := by
  obtain ⟨μ, hμ⟩ := exists_isInfinitelyDivisible
  have _ := hμ.isProbabilityMeasure
  exact ⟨cdf μ, isInfinitelyDivisibleCdf_cdf.mpr hμ⟩

/-- Negative non-tautology witness for `ProbabilityTheory.IsInfinitelyDivisibleCdf`. -/
theorem exists_not_isInfinitelyDivisibleCdf :
    ∃ F : ℝ → ℝ, IsCdf F ∧ ¬ IsInfinitelyDivisibleCdf F := by
  obtain ⟨μ, hprob, hnot⟩ := exists_not_isInfinitelyDivisible
  exact ⟨cdf μ, isCdf_cdf μ, fun hF ↦ hnot (isInfinitelyDivisibleCdf_cdf.mp hF)⟩

/-- Sharpness witness for the discreteness hypothesis `μ.diffusePart = 0` in
`IsInfinitelyDivisible.exists_pos_le_norm_charFun_of_diffusePart_eq_zero`: `gaussianReal 0 1` is
infinitely divisible, yet its characteristic function decays to zero as `t → ∞`. -/
theorem exists_isInfinitelyDivisible_not_separated :
    ∃ μ : Measure ℝ, IsInfinitelyDivisible μ ∧ ∀ c : ℝ, 0 < c → ∃ t : ℝ, ‖charFun μ t‖ < c := by
  refine ⟨gaussianReal 0 1, gaussianReal_isInfinitelyDivisible 0 1, fun c hc ↦ ?_⟩
  obtain ⟨R, hR⟩ := exists_nat_gt (-2 * Real.log c)
  let t : ℝ := Real.sqrt (max R 1)
  have ht_pos : 0 ≤ (max (R : ℝ) 1) := by positivity
  have ht_sq : t ^ 2 = max (R : ℝ) 1 := Real.sq_sqrt ht_pos
  have hnorm : ‖charFun (gaussianReal 0 1) t‖ = Real.exp (-(t ^ 2 / 2)) := by
    rw [charFun_gaussianReal]
    simp only [Complex.ofReal_zero, NNReal.coe_one, Complex.ofReal_one, one_mul, Complex.norm_exp]
    have hre : ((t : ℂ) * 0 * Complex.I - (t : ℂ) ^ 2 / 2).re = -(t ^ 2 / 2) := by
      have hz : ((t : ℂ) * 0 * Complex.I - (t : ℂ) ^ 2 / 2) = ((-(t ^ 2 / 2) : ℝ) : ℂ) := by
        push_cast
        ring
      rw [hz, Complex.ofReal_re]
    rw [hre]
  refine ⟨t, ?_⟩
  rw [hnorm, ht_sq]
  have hlt : -(max (R : ℝ) 1 / 2) < Real.log c := by
    have : -2 * Real.log c < max (R : ℝ) 1 := lt_of_lt_of_le hR (le_max_left _ _)
    linarith
  have hexp := Real.exp_lt_exp.mpr hlt
  rwa [Real.exp_log hc] at hexp

/-- Sharpness witness for `0 < n` in
`PaperLib.MeasureTheory.Measure.diffusePart_eq_zero_of_convolutionPower_diffusePart_eq_zero`: the
standard Gaussian `gaussianReal 0 1` has `(gaussianReal 0 1).convolutionPower 0 = dirac 0` (so its
`0`-th convolution power has zero diffuse part), yet `(gaussianReal 0 1).diffusePart ≠ 0`. -/
theorem exists_diffusePart_eq_zero_convolutionPower_zero :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧
      (μ.convolutionPower 0).diffusePart = 0 ∧ μ.diffusePart ≠ 0 := by
  let μ : Measure ℝ := gaussianReal 0 1
  have h0 : (μ.convolutionPower 0).diffusePart = 0 := by
    rw [Measure.convolutionPower_zero, Measure.diffusePart_def, Measure.restrict_eq_zero]
    have hmem : (0 : ℝ) ∈ (Measure.dirac (0 : ℝ)).positiveSingletons := by simp
    rw [Measure.dirac_apply' _ (Measure.measurableSet_positiveSingletons _).compl,
      Set.indicator_of_notMem (by simp)]
  have hne : μ.diffusePart ≠ 0 := by
    intro hzero
    have hatom : μ.atomicPart = μ := by
      have hsum := Measure.atomicPart_add_diffusePart μ
      rwa [hzero, add_zero] at hsum
    have hpos_empty : μ.positiveSingletons = ∅ := by
      ext x
      have : NullSingletonClass μ := nullSingletonClass_gaussianReal one_ne_zero
      simp
    have h1 : μ Set.univ = 0 := by
      rw [← hatom, Measure.atomicPart_apply _ _ MeasurableSet.univ, hpos_empty, Set.univ_inter,
        measure_empty]
    rw [measure_univ] at h1
    exact one_ne_zero h1
  exact ⟨μ, inferInstance, h0, hne⟩

end CompoundPoissonAndWitnesses

end PaperLib.ProbabilityTheory
