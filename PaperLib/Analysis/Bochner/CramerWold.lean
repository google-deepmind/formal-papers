module

public import PaperLib.Analysis.Bochner.PolyaCriterion
public import Mathlib.MeasureTheory.Measure.LevyConvergence
public import TauCeti.Analysis.Bochner.BochnerTheorem

import PaperLib.Analysis.Bochner.WienerAtom
import TauCeti.Analysis.Bochner.CharFun.Bochner
import TauCeti.Analysis.Bochner.Operations

/-!
# Reflection Symmetry, Cramér–Wold Projections, and the Slice-Wise Bochner Counterexample

On a real inner-product space `E`, pushing a Borel measure `μ` forward along the orthogonal
projection functional `x ↦ ⟪x, v⟫` restricts its characteristic function to the ray `ℝ • v`:
`charFun (μ.directionalMarginal v) s = charFun μ (s • v)`. This module develops:

1. **Reflection symmetry (`MeasureTheory.Measure.IsNegInvariant`) and directional marginals
   (`Measure.directionalMarginal`, `ProbabilityMeasure.directionalMarginal`)**:
   iff characterizations of Mathlib's `Measure.IsNegInvariant`, `[Nontrivial]` positive and
   negative Dirac witnesses (`Measure.dirac 0` versus `Measure.dirac x` for `x ≠ 0`), and the
   one-dimensional inner-product marginal pushforward API.
2. **Real-valuedness characterization of symmetric measures**: cosine and sine integral formulas for
   `(charFun μ t).re` and `(charFun μ t).im`, equivalence between `μ.IsNegInvariant`, evenness of
   `charFun μ`, and vanishing imaginary part `(charFun μ t).im = 0` (or cosine representation
   `charFun μ t = ∫ x, Real.cos ⟪x, t⟫ ∂μ`), together with `TauCeti.bochnerMeasure` equivalences
   on finite-dimensional spaces.
3. **Cramér–Wold uniqueness and weak-convergence projection theorems**: ray evaluation
   `charFun (μ.directionalMarginal v) s = charFun μ (s • v)`, determination of finite Borel measures
   on complete second-countable real inner-product spaces by all one-dimensional marginals, and
   equivalence of weak convergence of Borel probability measures on finite-dimensional real
   inner-product spaces with weak convergence of all directional marginals.
4. **Three-dimensional $\ell^1$-tent counterexample to slice-wise Bochner sufficiency
   (`TauCeti.euclideanL1Tent`)**: continuity, compact support, and slice-wise positive definiteness
   of `x ↦ max 0 (1 - ∑ i, |x i|)` on `EuclideanSpace ℝ (Fin d)` via `TauCeti.tentKernel`, paired
   with an explicit 7-point quadratic form equal to `-2 < 0` on `EuclideanSpace ℝ (Fin 3)` refuting
   joint positive definiteness and Bochner representability in dimension `3`.

Note that reflection symmetry of measures (`(-·)_* μ = μ`) is already provided in Mathlib by
`MeasureTheory.Measure.IsNegInvariant` (`Mathlib.MeasureTheory.Group.Measure`); we reuse
`Measure.IsNegInvariant` directly rather than introducing a duplicate symmetry class.

## Main declarations

* `MeasureTheory.Measure.isNegInvariant_iff_neg_eq_self`,
  `MeasureTheory.Measure.isNegInvariant_iff_map_neg_eq_self`,
  `MeasureTheory.Measure.isNegInvariant_zero`,
  `MeasureTheory.Measure.isNegInvariant_dirac_zero`,
  `MeasureTheory.Measure.not_isNegInvariant_dirac_of_neg_ne_self`,
  `MeasureTheory.Measure.not_isNegInvariant_dirac`,
  `MeasureTheory.Measure.exists_probabilityMeasure_isNegInvariant_and_not`.
* `MeasureTheory.Measure.directionalMarginal`, `MeasureTheory.Measure.directionalMarginal_def`,
  `MeasureTheory.Measure.isFiniteMeasure_directionalMarginal`,
  `MeasureTheory.Measure.isProbabilityMeasure_directionalMarginal`,
  `MeasureTheory.Measure.directionalMarginal_zero_measure`,
  `MeasureTheory.Measure.directionalMarginal_zero_right`,
  `MeasureTheory.Measure.directionalMarginal_dirac`,
  `MeasureTheory.Measure.directionalMarginal_neg`,
  `MeasureTheory.Measure.directionalMarginal_smul`,
  `MeasureTheory.Measure.isNegInvariant_directionalMarginal`,
  `MeasureTheory.ProbabilityMeasure.directionalMarginal`,
  `MeasureTheory.ProbabilityMeasure.directionalMarginal_def`,
  `MeasureTheory.ProbabilityMeasure.toMeasure_directionalMarginal`,
  `MeasureTheory.ProbabilityMeasure.directionalMarginal_neg`,
  `MeasureTheory.ProbabilityMeasure.directionalMarginal_smul`.
* `MeasureTheory.charFun_re`, `MeasureTheory.charFun_im`,
  `MeasureTheory.even_charFun_of_isNegInvariant`,
  `MeasureTheory.charFun_im_eq_zero_of_isNegInvariant`,
  `MeasureTheory.charFun_eq_integral_cos_of_isNegInvariant`,
  `MeasureTheory.isNegInvariant_iff_even_charFun`,
  `MeasureTheory.isNegInvariant_iff_forall_charFun_im_eq_zero`,
  `MeasureTheory.isNegInvariant_iff_forall_charFun_eq_integral_cos`,
  `MeasureTheory.isNegInvariant_tfae`,
  `TauCeti.isNegInvariant_bochnerMeasure_iff_even`,
  `TauCeti.isNegInvariant_bochnerMeasure_iff_forall_im_eq_zero`,
  `TauCeti.isNegInvariant_bochnerMeasure_tfae`.
* `MeasureTheory.charFun_directionalMarginal`,
  `MeasureTheory.Measure.ext_of_forall_directionalMarginal_eq`,
  `MeasureTheory.Measure.ext_iff_forall_directionalMarginal_eq`,
  `MeasureTheory.ProbabilityMeasure.ext_of_forall_directionalMarginal_eq`,
  `MeasureTheory.ProbabilityMeasure.ext_iff_forall_directionalMarginal_eq`,
  `MeasureTheory.ProbabilityMeasure.tendsto_iff_forall_directionalMarginal_tendsto`.
* `TauCeti.euclideanL1Tent`, `TauCeti.euclideanL1Tent_def`, `TauCeti.euclideanL1Tent_apply`,
  `TauCeti.euclideanL1Tent_zero`, `TauCeti.euclideanL1Tent_neg`, `TauCeti.even_euclideanL1Tent`,
  `TauCeti.euclideanL1Tent_nonneg`, `TauCeti.euclideanL1Tent_le_one`,
  `TauCeti.continuous_euclideanL1Tent`, `TauCeti.hasCompactSupport_euclideanL1Tent`,
  `TauCeti.euclideanL1Tent_smul_of_eq_zero`, `TauCeti.euclideanL1Tent_smul_of_ne_zero`,
  `TauCeti.continuous_euclideanL1Tent_smul`, `TauCeti.isPositiveDefiniteSub_euclideanL1Tent_smul`,
  `TauCeti.existsUnique_probabilityMeasure_charFun_euclideanL1Tent_smul`,
  `TauCeti.sliceCounterexamplePoint`, `TauCeti.sliceCounterexamplePoint_def`,
  `TauCeti.sliceCounterexamplePoint_zero`, `TauCeti.sliceCounterexamplePoint_one`,
  `TauCeti.sliceCounterexamplePoint_two`, `TauCeti.sliceCounterexamplePoint_three`,
  `TauCeti.sliceCounterexamplePoint_four`, `TauCeti.sliceCounterexamplePoint_five`,
  `TauCeti.sliceCounterexamplePoint_six`, `TauCeti.sliceCounterexampleWeight`,
  `TauCeti.sliceCounterexampleWeight_def`, `TauCeti.sliceCounterexampleWeight_zero`,
  `TauCeti.sliceCounterexampleWeight_of_ne_zero`,
  `TauCeti.sliceCounterexample_quadraticForm_eq_neg_two`,
  `TauCeti.not_isPositiveDefiniteSub_euclideanL1Tent_three`,
  `TauCeti.not_exists_isFiniteMeasure_charFun_euclideanL1Tent_three`,
  `TauCeti.exists_slicePositiveDefinite_not_isPositiveDefiniteSub_three`.

## References

* Stephan Clémençon, Nathan Huet, Anne Sabourin, *Regular Variation in Hilbert Spaces and
  Principal Component Analysis for Functional Extremes*, arXiv:2308.01023 (2023) (source
  licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped ComplexConjugate ComplexOrder ENNReal RealInnerProductSpace Topology

namespace MeasureTheory

namespace Measure

/-! ### 1. Reflection-symmetric measures and one-dimensional inner-product marginals -/

section ReflectionSymmetry

variable {G : Type*} [MeasurableSpace G]

/-- Characterization of `Measure.IsNegInvariant` via equality with the reflected measure `μ.neg`. -/
theorem isNegInvariant_iff_neg_eq_self [Neg G] (μ : Measure G) :
    μ.IsNegInvariant ↔ μ.neg = μ :=
  ⟨fun h ↦ h.neg_eq_self, fun h ↦ ⟨h⟩⟩

/-- Characterization of `Measure.IsNegInvariant` via equality with the negation pushforward
`μ.map Neg.neg = μ`. -/
theorem isNegInvariant_iff_map_neg_eq_self [Neg G] (μ : Measure G) :
    μ.IsNegInvariant ↔ μ.map Neg.neg = μ :=
  ⟨fun h ↦ h.neg_eq_self, fun h ↦ ⟨h⟩⟩

/-- The zero measure is invariant under negation. -/
instance isNegInvariant_zero [Neg G] : (0 : Measure G).IsNegInvariant :=
  ⟨Measure.map_zero Neg.neg⟩

/-- The Dirac point mass at `0` is invariant under negation whenever negation is measurable. -/
instance isNegInvariant_dirac_zero [SubtractionMonoid G] [MeasurableNeg G] :
    (Measure.dirac (0 : G)).IsNegInvariant := by
  refine ⟨?_⟩
  rw [Measure.neg_def, Measure.map_dirac' measurable_neg, neg_zero]

/-- If `-x ≠ x`, the Dirac point mass `Measure.dirac x` is not invariant under negation. -/
theorem not_isNegInvariant_dirac_of_neg_ne_self [Neg G] [MeasurableNeg G]
    [MeasurableSingletonClass G] {x : G} (hx : -x ≠ x) :
    ¬ (Measure.dirac x).IsNegInvariant := by
  intro h
  have h1 : (Measure.dirac x).map Neg.neg {x} = (Measure.dirac x) {x} :=
    congrArg (fun ν : Measure G ↦ ν {x}) h.neg_eq_self
  rw [Measure.map_dirac' measurable_neg, Measure.dirac_apply_of_mem (Set.mem_singleton x)] at h1
  simp [hx] at h1

/-- On a Borel real normed vector space, the Dirac point mass `Measure.dirac x` at any nonzero
vector `x ≠ 0` is not reflection-symmetric. -/
theorem not_isNegInvariant_dirac {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] {x : E} (hx : x ≠ 0) :
    ¬ (Measure.dirac x).IsNegInvariant := by
  refine not_isNegInvariant_dirac_of_neg_ne_self fun hneg ↦ hx ?_
  have h2 : (2 : ℝ) • x = 0 := by
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.mp hneg.symm
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

/-- On any nontrivial Borel real normed vector space, there exist both a reflection-symmetric Borel
probability measure (`Measure.dirac 0`) and a Borel probability measure that is not
reflection-symmetric (`Measure.dirac x` for `x ≠ 0`). -/
theorem exists_probabilityMeasure_isNegInvariant_and_not {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E] :
    (∃ μ : Measure E, IsProbabilityMeasure μ ∧ μ.IsNegInvariant) ∧
      (∃ ν : Measure E, IsProbabilityMeasure ν ∧ ¬ ν.IsNegInvariant) := by
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  exact ⟨⟨Measure.dirac 0, inferInstance, inferInstance⟩,
    ⟨Measure.dirac x, inferInstance, not_isNegInvariant_dirac hx⟩⟩

end ReflectionSymmetry

section DirectionalMarginal

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]

/-- The **directional marginal** $\pi_v(\mu) = (x \mapsto \langle x, v \rangle)_* \mu$ of a
measure `μ` on a real inner-product space `E` along a direction vector `v : E`. -/
noncomputable def directionalMarginal (μ : Measure E) (v : E) : Measure ℝ :=
  μ.map (fun x : E ↦ ⟪x, v⟫)

/-- Explicit pushforward unfolding of `Measure.directionalMarginal`. -/
theorem directionalMarginal_def (μ : Measure E) (v : E) :
    μ.directionalMarginal v = μ.map (fun x : E ↦ ⟪x, v⟫) := by
  rfl

/-- Every directional marginal of a finite measure is finite. -/
instance isFiniteMeasure_directionalMarginal (μ : Measure E) [IsFiniteMeasure μ] (v : E) :
    IsFiniteMeasure (μ.directionalMarginal v) := by
  rw [directionalMarginal_def]
  infer_instance

/-- Every directional marginal of a probability measure is a probability measure. -/
instance isProbabilityMeasure_directionalMarginal (μ : Measure E) [IsProbabilityMeasure μ]
    (v : E) :
    IsProbabilityMeasure (μ.directionalMarginal v) := by
  rw [directionalMarginal_def]
  infer_instance

/-- Every directional marginal of the zero measure is the zero measure. -/
@[simp, grind =]
theorem directionalMarginal_zero_measure (v : E) :
    (0 : Measure E).directionalMarginal v = 0 := by
  rw [directionalMarginal_def, Measure.map_zero]

/-- The directional marginal of `μ` along `0` is the point mass `(μ Set.univ) • Measure.dirac 0`. -/
@[simp, grind =]
theorem directionalMarginal_zero_right (μ : Measure E) :
    μ.directionalMarginal 0 = (μ Set.univ) • Measure.dirac 0 := by
  simp [directionalMarginal_def]

private lemma measurable_inner_const [OpensMeasurableSpace E] (v : E) :
    Measurable (fun x : E ↦ ⟪x, v⟫) :=
  (continuous_id.inner continuous_const).measurable

/-- The directional marginal of `Measure.dirac x` along `v` is `Measure.dirac ⟪x, v⟫`. -/
@[simp, grind =]
theorem directionalMarginal_dirac [OpensMeasurableSpace E] (x v : E) :
    (Measure.dirac x).directionalMarginal v = Measure.dirac ⟪x, v⟫ := by
  rw [directionalMarginal_def, Measure.map_dirac' (measurable_inner_const v)]

/-- Negating the direction vector `v` reflects the directional marginal by `Neg.neg`. -/
@[simp, grind =]
theorem directionalMarginal_neg (μ : Measure E) [OpensMeasurableSpace E] (v : E) :
    μ.directionalMarginal (-v) = (μ.directionalMarginal v).map Neg.neg := by
  rw [directionalMarginal_def, directionalMarginal_def,
    Measure.map_map measurable_neg (measurable_inner_const v)]
  congr 1 with x
  simp

/-- Scaling the direction vector `v` by `c : ℝ` scales the directional marginal by `(c * ·)`. -/
@[simp, grind =]
theorem directionalMarginal_smul (μ : Measure E) [OpensMeasurableSpace E] (c : ℝ) (v : E) :
    μ.directionalMarginal (c • v) = (μ.directionalMarginal v).map (c * ·) := by
  rw [directionalMarginal_def, directionalMarginal_def,
    Measure.map_map (measurable_const_mul c) (measurable_inner_const v)]
  congr 1 with x
  simp [real_inner_smul_right]

/-- Every directional marginal of a reflection-symmetric Borel measure is reflection-symmetric on
`ℝ`. -/
instance isNegInvariant_directionalMarginal (μ : Measure E) [BorelSpace E] [μ.IsNegInvariant]
    (v : E) :
    (μ.directionalMarginal v).IsNegInvariant := by
  refine ⟨?_⟩
  rw [Measure.neg_def, ← directionalMarginal_neg]
  conv_rhs => rw [← Measure.map_neg_eq_self μ]
  rw [directionalMarginal_def, directionalMarginal_def,
    Measure.map_map (measurable_inner_const v) measurable_neg]
  congr 1 with x
  simp

end DirectionalMarginal

end Measure

namespace ProbabilityMeasure

section DirectionalMarginal

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]

/-- The **directional marginal** $\pi_v(\mu)$ of a `ProbabilityMeasure E` along `v : E`, bundled
as a `ProbabilityMeasure ℝ`. -/
noncomputable def directionalMarginal (μ : ProbabilityMeasure E) (v : E) :
    ProbabilityMeasure ℝ :=
  μ.map (fun x : E ↦ ⟪x, v⟫)

/-- Explicit pushforward unfolding of `ProbabilityMeasure.directionalMarginal`. -/
theorem directionalMarginal_def (μ : ProbabilityMeasure E) (v : E) :
    μ.directionalMarginal v = μ.map (fun x : E ↦ ⟪x, v⟫) := by
  rfl

/-- Underlying-measure coercion of `ProbabilityMeasure.directionalMarginal`. -/
@[simp, grind =]
theorem toMeasure_directionalMarginal (μ : ProbabilityMeasure E) (v : E) :
    (μ.directionalMarginal v : Measure ℝ) = (μ : Measure E).directionalMarginal v := by
  rw [directionalMarginal_def, Measure.directionalMarginal_def, toMeasure_map]

/-- Negating the direction vector `v` reflects the probability directional marginal by `Neg.neg`. -/
@[simp, grind =]
theorem directionalMarginal_neg [OpensMeasurableSpace E] (μ : ProbabilityMeasure E) (v : E) :
    μ.directionalMarginal (-v) = (μ.directionalMarginal v).map Neg.neg :=
  toMeasure_injective (Measure.directionalMarginal_neg (μ : Measure E) v)

/-- Scaling the direction vector `v` by `c : ℝ` scales the probability directional marginal by
`(c * ·)`. -/
@[simp, grind =]
theorem directionalMarginal_smul [OpensMeasurableSpace E] (μ : ProbabilityMeasure E) (c : ℝ)
    (v : E) :
    μ.directionalMarginal (c • v) = (μ.directionalMarginal v).map (c * ·) :=
  toMeasure_injective (Measure.directionalMarginal_smul (μ : Measure E) c v)

end DirectionalMarginal

end ProbabilityMeasure

/-! ### 2. Real-valuedness characterization of symmetric measures -/

section SymmetricCharFun

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]

private lemma integrable_cexp_inner_mul_I [OpensMeasurableSpace E] (μ : Measure E)
    [IsFiniteMeasure μ] (t : E) :
    Integrable (fun x : E ↦ Complex.exp ((⟪x, t⟫ : ℂ) * Complex.I)) μ := by
  refine Integrable.mono' (integrable_const (1 : ℝ)) ?_
    (ae_of_all _ fun x ↦ (Complex.norm_exp_ofReal_mul_I ⟪x, t⟫).le)
  exact (Complex.continuous_exp.comp
    ((Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)).mul
      continuous_const)).aestronglyMeasurable

/-- On a real inner-product space with open sets measurable, the real part of the characteristic
function of a finite measure `μ` is `∫ x, Real.cos ⟪x, t⟫ ∂μ`. -/
theorem charFun_re [OpensMeasurableSpace E] (μ : Measure E) [IsFiniteMeasure μ] (t : E) :
    (charFun μ t).re = ∫ x : E, Real.cos ⟪x, t⟫ ∂μ := by
  rw [charFun_apply, ← RCLike.re_eq_complex_re, ← integral_re (integrable_cexp_inner_mul_I μ t)]
  exact integral_congr_ae (ae_of_all _ fun x ↦ Complex.exp_ofReal_mul_I_re ⟪x, t⟫)

/-- On a real inner-product space with open sets measurable, the imaginary part of the
characteristic function of a finite measure `μ` is `∫ x, Real.sin ⟪x, t⟫ ∂μ`. -/
theorem charFun_im [OpensMeasurableSpace E] (μ : Measure E) [IsFiniteMeasure μ] (t : E) :
    (charFun μ t).im = ∫ x : E, Real.sin ⟪x, t⟫ ∂μ := by
  rw [charFun_apply, ← RCLike.im_eq_complex_im, ← integral_im (integrable_cexp_inner_mul_I μ t)]
  exact integral_congr_ae (ae_of_all _ fun x ↦ Complex.exp_ofReal_mul_I_im ⟪x, t⟫)

/-- The characteristic function of any reflection-symmetric Borel measure on a real inner-product
space is even (`charFun μ (-t) = charFun μ t`). -/
theorem even_charFun_of_isNegInvariant [BorelSpace E] (μ : Measure E) [μ.IsNegInvariant] :
    Function.Even (charFun μ) := by
  intro t
  rw [charFun_neg, ← charFun_map_neg, Measure.map_neg_eq_self]

/-- The characteristic function of any reflection-symmetric Borel measure on a real inner-product
space has zero imaginary part everywhere. -/
theorem charFun_im_eq_zero_of_isNegInvariant [BorelSpace E] (μ : Measure E) [μ.IsNegInvariant]
    (t : E) :
    (charFun μ t).im = 0 :=
  Complex.conj_eq_iff_im.mp (by rw [← charFun_neg, even_charFun_of_isNegInvariant μ t])

/-- For any finite reflection-symmetric Borel measure `μ` on a real inner-product space,
`charFun μ t = ∫ x, Real.cos ⟪x, t⟫ ∂μ`. -/
theorem charFun_eq_integral_cos_of_isNegInvariant [BorelSpace E] (μ : Measure E)
    [IsFiniteMeasure μ] [μ.IsNegInvariant] (t : E) :
    charFun μ t = ((∫ x : E, Real.cos ⟪x, t⟫ ∂μ : ℝ) : ℂ) := by
  apply Complex.ext
  · rw [Complex.ofReal_re, charFun_re]
  · rw [Complex.ofReal_im, charFun_im_eq_zero_of_isNegInvariant]

end SymmetricCharFun

section CompleteSecondCountableSymmetry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]

/-- On a complete second-countable Borel real inner-product space, a finite Borel measure `μ` is
reflection-symmetric if and only if `charFun μ` is even. -/
theorem isNegInvariant_iff_even_charFun (μ : Measure E) [IsFiniteMeasure μ] :
    μ.IsNegInvariant ↔ Function.Even (charFun μ) := by
  refine ⟨fun _ ↦ even_charFun_of_isNegInvariant μ, fun heven ↦ ⟨?_⟩⟩
  rw [Measure.neg_def]
  refine Measure.ext_of_charFun (funext fun t ↦ ?_)
  rw [charFun_map_neg, ← charFun_neg, heven t]

/-- On a complete second-countable Borel real inner-product space, a finite Borel measure `μ` is
reflection-symmetric if and only if `(charFun μ t).im = 0` for every `t : E`. -/
theorem isNegInvariant_iff_forall_charFun_im_eq_zero (μ : Measure E) [IsFiniteMeasure μ] :
    μ.IsNegInvariant ↔ ∀ t : E, (charFun μ t).im = 0 := by
  rw [isNegInvariant_iff_even_charFun]
  refine forall_congr' fun t ↦ ?_
  rw [charFun_neg, Complex.conj_eq_iff_im]

/-- On a complete second-countable Borel real inner-product space, a finite Borel measure `μ` is
reflection-symmetric if and only if `charFun μ t = ∫ x, Real.cos ⟪x, t⟫ ∂μ` for every `t : E`. -/
theorem isNegInvariant_iff_forall_charFun_eq_integral_cos (μ : Measure E) [IsFiniteMeasure μ] :
    μ.IsNegInvariant ↔ ∀ t : E, charFun μ t = ((∫ x : E, Real.cos ⟪x, t⟫ ∂μ : ℝ) : ℂ) := by
  refine ⟨fun _ t ↦ charFun_eq_integral_cos_of_isNegInvariant μ t, fun h ↦ ?_⟩
  rw [isNegInvariant_iff_forall_charFun_im_eq_zero]
  intro t
  rw [h t, Complex.ofReal_im]

/-- **Real-valuedness characterization of symmetric measures (`List.TFAE`)**: for a finite Borel
measure `μ` on a complete second-countable real inner-product space `E`, reflection symmetry
`μ.IsNegInvariant`, evenness of `charFun μ`, and real-valuedness `∀ t, (charFun μ t).im = 0` are
equivalent. -/
theorem isNegInvariant_tfae (μ : Measure E) [IsFiniteMeasure μ] :
    List.TFAE [μ.IsNegInvariant,
      Function.Even (charFun μ),
      ∀ t : E, (charFun μ t).im = 0] := by
  tfae_have 1 ↔ 2 := isNegInvariant_iff_even_charFun μ
  tfae_have 1 ↔ 3 := isNegInvariant_iff_forall_charFun_im_eq_zero μ
  tfae_finish

end CompleteSecondCountableSymmetry

/-! ### 3. Cramér–Wold uniqueness and weak-convergence projection theorems -/

section CramerWoldIdentity

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [OpensMeasurableSpace E]

/-- **Directional characteristic-function identity**: evaluating the characteristic function of the
one-dimensional directional marginal `μ.directionalMarginal v` at `s : ℝ` recovers `charFun μ` on
the ray `s • v`. -/
@[simp, grind =]
theorem charFun_directionalMarginal (μ : Measure E) (v : E) (s : ℝ) :
    charFun (μ.directionalMarginal v) s = charFun μ (s • v) := by
  have hm : AEMeasurable (fun x : E ↦ ⟪x, v⟫) μ :=
    (continuous_id.inner continuous_const).aemeasurable
  rw [Measure.directionalMarginal_def, charFun_apply_real, charFun_apply,
    integral_map hm (by fun_prop)]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [real_inner_smul_right, Complex.ofReal_mul]

end CramerWoldIdentity

namespace Measure

section CramerWoldUniqueness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]

/-- **Cramér–Wold uniqueness theorem (implication form)**: two finite Borel measures on a complete
second-countable real inner-product space coincide whenever all of their one-dimensional
directional marginals agree. -/
theorem ext_of_forall_directionalMarginal_eq {μ ν : Measure E} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (h : ∀ v : E, μ.directionalMarginal v = ν.directionalMarginal v) :
    μ = ν := by
  refine Measure.ext_of_charFun (funext fun v ↦ ?_)
  have hv := congrArg (fun ρ : Measure ℝ ↦ charFun ρ 1) (h v)
  simpa only [charFun_directionalMarginal, one_smul] using hv

/-- **Cramér–Wold uniqueness theorem**: two finite Borel measures `μ` and `ν` on a complete
second-countable real inner-product space `E` are equal if and only if
`μ.directionalMarginal v = ν.directionalMarginal v` for every direction `v : E`. -/
theorem ext_iff_forall_directionalMarginal_eq {μ ν : Measure E} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] :
    μ = ν ↔ ∀ v : E, μ.directionalMarginal v = ν.directionalMarginal v :=
  ⟨fun h ↦ by subst h; exact fun _ ↦ rfl, ext_of_forall_directionalMarginal_eq⟩

end CramerWoldUniqueness

end Measure

namespace ProbabilityMeasure

section CramerWold

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E]

/-- Two Borel probability measures on a complete second-countable real inner-product space coincide
whenever all of their one-dimensional directional marginals agree. -/
theorem ext_of_forall_directionalMarginal_eq [CompleteSpace E] [SecondCountableTopology E]
    {μ ν : ProbabilityMeasure E}
    (h : ∀ v : E, μ.directionalMarginal v = ν.directionalMarginal v) :
    μ = ν := by
  have hμ : IsProbabilityMeasure (μ : Measure E) := μ.prop
  have hν : IsProbabilityMeasure (ν : Measure E) := ν.prop
  refine toMeasure_injective (Measure.ext_of_forall_directionalMarginal_eq fun v ↦ ?_)
  simpa only [toMeasure_directionalMarginal] using congrArg toMeasure (h v)

/-- **Cramér–Wold uniqueness theorem for `ProbabilityMeasure`**: two Borel probability measures on a
complete second-countable real inner-product space `E` coincide if and only if all of their
directional marginals agree. -/
theorem ext_iff_forall_directionalMarginal_eq [CompleteSpace E] [SecondCountableTopology E]
    {μ ν : ProbabilityMeasure E} :
    μ = ν ↔ ∀ v : E, μ.directionalMarginal v = ν.directionalMarginal v :=
  ⟨fun h ↦ by subst h; exact fun _ ↦ rfl, ext_of_forall_directionalMarginal_eq⟩

/-- **Cramér–Wold weak-convergence device**: on a finite-dimensional Borel real inner-product space
`E`, a sequence of Borel probability measures `μ : ℕ → ProbabilityMeasure E` converges weakly to
`μ₀` as `n → ∞` if and only if the one-dimensional directional marginals
`(μ n).directionalMarginal v` converge weakly on `ℝ` to `μ₀.directionalMarginal v` for every
`v : E`. -/
theorem tendsto_iff_forall_directionalMarginal_tendsto [FiniteDimensional ℝ E]
    {μ : ℕ → ProbabilityMeasure E} {μ₀ : ProbabilityMeasure E} :
    Tendsto μ atTop (𝓝 μ₀) ↔
      ∀ v : E, Tendsto (fun n ↦ (μ n).directionalMarginal v) atTop
        (𝓝 (μ₀.directionalMarginal v)) := by
  refine ⟨fun h v ↦ tendsto_map_of_tendsto_of_continuous μ μ₀ h
    (continuous_id.inner continuous_const), fun h ↦ ?_⟩
  rw [tendsto_iff_tendsto_charFun]
  intro v
  have hv := (tendsto_iff_tendsto_charFun.mp (h v)) 1
  simpa only [toMeasure_directionalMarginal, charFun_directionalMarginal, one_smul] using hv

end CramerWold

end ProbabilityMeasure

end MeasureTheory

namespace TauCeti

section BochnerSymmetry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- For a continuous positive-definite function `F : E → ℂ` on a finite-dimensional Borel real
inner-product space `E`, its Bochner representing measure `bochnerMeasure F` is reflection-symmetric
if and only if `F` is even (`∀ v, F (-v) = F v`). -/
theorem isNegInvariant_bochnerMeasure_iff_even {F : E → ℂ} (hcont : Continuous F)
    (hpd : IsPositiveDefiniteSub F) :
    (bochnerMeasure F).IsNegInvariant ↔ Function.Even F := by
  constructor
  · intro hsymm v
    have : (bochnerMeasure F).IsNegInvariant := hsymm
    rw [← integral_fourierAtom_bochnerMeasure hcont hpd (-v),
      ← integral_fourierAtom_bochnerMeasure hcont hpd v]
    conv_rhs => rw [← Measure.map_neg_eq_self (bochnerMeasure F)]
    rw [integral_map measurable_neg.aemeasurable (continuous_fourierAtom v).aestronglyMeasurable]
    refine integral_congr_ae (ae_of_all _ fun q ↦ ?_)
    simp [fourierAtom_apply]
  · intro heven
    refine ⟨?_⟩
    rw [Measure.neg_def, ← bochnerMeasure_comp_neg]
    congr 1 with v
    exact heven v

/-- For a continuous positive-definite function `F : E → ℂ` on a finite-dimensional Borel real
inner-product space `E`, its Bochner representing measure `bochnerMeasure F` is reflection-symmetric
if and only if `F` has zero imaginary part everywhere (`∀ v, (F v).im = 0`). -/
theorem isNegInvariant_bochnerMeasure_iff_forall_im_eq_zero {F : E → ℂ} (hcont : Continuous F)
    (hpd : IsPositiveDefiniteSub F) :
    (bochnerMeasure F).IsNegInvariant ↔ ∀ v : E, (F v).im = 0 := by
  rw [isNegInvariant_bochnerMeasure_iff_even hcont hpd]
  refine forall_congr' fun v ↦ ?_
  rw [hpd.map_neg v, Complex.conj_eq_iff_im]

/-- Three-way `List.TFAE` equivalence for reflection symmetry of `bochnerMeasure F` on a
finite-dimensional Borel real inner-product space `E`. -/
theorem isNegInvariant_bochnerMeasure_tfae {F : E → ℂ} (hcont : Continuous F)
    (hpd : IsPositiveDefiniteSub F) :
    List.TFAE [(bochnerMeasure F).IsNegInvariant,
      Function.Even F,
      ∀ v : E, (F v).im = 0] := by
  tfae_have 1 ↔ 2 := isNegInvariant_bochnerMeasure_iff_even hcont hpd
  tfae_have 1 ↔ 3 := isNegInvariant_bochnerMeasure_iff_forall_im_eq_zero hcont hpd
  tfae_finish

end BochnerSymmetry

/-! ### 4. Three-dimensional $\ell^1$-tent counterexample to slice-wise Bochner sufficiency -/

section EuclideanL1Tent

/-- The multivariate $\ell^1$-tent function $\Psi(x) = \max(0, 1 - \sum_{i} |x_i|)$ on
`EuclideanSpace ℝ (Fin d)`. -/
def euclideanL1Tent {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  max 0 (1 - ∑ i : Fin d, |x i|)

/-- Function-level unfolding of `TauCeti.euclideanL1Tent`. -/
theorem euclideanL1Tent_def (d : ℕ) :
    euclideanL1Tent (d := d) = fun x ↦ max 0 (1 - ∑ i : Fin d, |x i|) := by
  rfl

/-- Pointwise formula for `TauCeti.euclideanL1Tent`. -/
@[grind =]
theorem euclideanL1Tent_apply {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    euclideanL1Tent x = max 0 (1 - ∑ i : Fin d, |x i|) := by
  rfl

/-- Normalization of `euclideanL1Tent` at the origin `0`. -/
@[simp, grind =]
theorem euclideanL1Tent_zero (d : ℕ) :
    euclideanL1Tent (0 : EuclideanSpace ℝ (Fin d)) = 1 := by
  simp [euclideanL1Tent_apply]

/-- `euclideanL1Tent` is invariant under negation `x ↦ -x`. -/
@[simp, grind =]
theorem euclideanL1Tent_neg {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    euclideanL1Tent (-x) = euclideanL1Tent x := by
  simp [euclideanL1Tent_apply]

/-- `euclideanL1Tent` is reflection-symmetric (`Function.Even`) on `EuclideanSpace ℝ (Fin d)`. -/
theorem even_euclideanL1Tent (d : ℕ) :
    Function.Even (euclideanL1Tent (d := d)) :=
  euclideanL1Tent_neg

/-- `euclideanL1Tent x` is nonnegative for every `x : EuclideanSpace ℝ (Fin d)`. -/
theorem euclideanL1Tent_nonneg {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ euclideanL1Tent x :=
  le_max_left 0 _

/-- `euclideanL1Tent x ≤ 1` for every `x : EuclideanSpace ℝ (Fin d)`. -/
theorem euclideanL1Tent_le_one {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    euclideanL1Tent x ≤ 1 := by
  rw [euclideanL1Tent_apply]
  exact max_le zero_le_one
    (sub_le_self 1 (Finset.sum_nonneg fun i _ ↦ abs_nonneg (x i)))

/-- `euclideanL1Tent` is continuous on `EuclideanSpace ℝ (Fin d)`. -/
@[fun_prop]
theorem continuous_euclideanL1Tent (d : ℕ) :
    Continuous (euclideanL1Tent (d := d)) := by
  rw [euclideanL1Tent_def]
  refine continuous_const.max (continuous_const.sub ?_)
  exact continuous_finsetSum Finset.univ fun i _ ↦ (PiLp.continuous_apply 2 _ i).abs

/-- `euclideanL1Tent` is compactly supported on `EuclideanSpace ℝ (Fin d)`. -/
theorem hasCompactSupport_euclideanL1Tent (d : ℕ) :
    HasCompactSupport (euclideanL1Tent (d := d)) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) (Real.sqrt d)) ?_
  intro x hx
  rw [Function.mem_support] at hx
  rw [Metric.mem_closedBall, dist_zero_right]
  have hlt : ∑ i : Fin d, |x i| < 1 := by
    by_contra! hge
    apply hx
    rw [euclideanL1Tent_apply, max_eq_left_iff]
    linarith
  have hcoord : ∀ i : Fin d, |x i| ≤ 1 := fun i ↦
    (Finset.single_le_sum (fun j _ ↦ abs_nonneg (x j)) (Finset.mem_univ i)).trans hlt.le
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ?_
  refine (Finset.sum_le_card_nsmul Finset.univ (fun i : Fin d ↦ ‖x i‖ ^ 2) 1 fun i _ ↦ ?_).trans_eq
    (by simp)
  rw [Real.norm_eq_abs]
  nlinarith [hcoord i, abs_nonneg (x i)]

private lemma sum_abs_eq_zero_iff {d : ℕ} {v : EuclideanSpace ℝ (Fin d)} :
    ∑ i : Fin d, |v i| = 0 ↔ v = 0 := by
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ abs_nonneg (v i))]
  refine ⟨fun h ↦ ?_, fun h i _ ↦ by simp [h]⟩
  ext i
  exact abs_eq_zero.mp (h i (Finset.mem_univ i))

/-- Along `v = 0`, the slice `t ↦ euclideanL1Tent (t • v)` is identically `1`. -/
theorem euclideanL1Tent_smul_of_eq_zero {d : ℕ} {v : EuclideanSpace ℝ (Fin d)} (hv : v = 0)
    (t : ℝ) :
    euclideanL1Tent (t • v) = 1 := by
  rw [hv, smul_zero, euclideanL1Tent_zero]

/-- Along any nonzero direction `v ≠ 0` in `EuclideanSpace ℝ (Fin d)`, the one-dimensional slice
`t ↦ euclideanL1Tent (t • v)` equals the triangular tent kernel
`tentKernel (∑ i, |v i|)⁻¹ t`. -/
theorem euclideanL1Tent_smul_of_ne_zero {d : ℕ} {v : EuclideanSpace ℝ (Fin d)} (hv : v ≠ 0)
    (t : ℝ) :
    euclideanL1Tent (t • v) = tentKernel (∑ i : Fin d, |v i|)⁻¹ t := by
  have hS : 0 < ∑ i : Fin d, |v i| :=
    lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ abs_nonneg (v i))
      (Ne.symm (mt sum_abs_eq_zero_iff.mp hv))
  have hSinv : 0 < (∑ i : Fin d, |v i|)⁻¹ := inv_pos.mpr hS
  rw [euclideanL1Tent_apply, tentKernel_of_pos hSinv, div_inv_eq_mul]
  congr 2
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [PiLp.smul_apply, smul_eq_mul, abs_mul]

/-- Every one-dimensional ray slice `t ↦ (euclideanL1Tent (t • v) : ℂ)` is continuous on `ℝ`. -/
@[fun_prop]
theorem continuous_euclideanL1Tent_smul {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    Continuous (fun t : ℝ ↦ (euclideanL1Tent (t • v) : ℂ)) :=
  Complex.continuous_ofReal.comp
    ((continuous_euclideanL1Tent d).comp (continuous_id.smul continuous_const))

/-- **Slice-wise positive definiteness of `euclideanL1Tent`**: for every dimension `d : ℕ` and
every direction `v : EuclideanSpace ℝ (Fin d)`, the one-dimensional slice
`t ↦ (euclideanL1Tent (t • v) : ℂ)` is positive definite on `ℝ`. -/
theorem isPositiveDefiniteSub_euclideanL1Tent_smul {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    IsPositiveDefiniteSub (fun t : ℝ ↦ (euclideanL1Tent (t • v) : ℂ)) := by
  by_cases hv : v = 0
  · rw [show (fun t : ℝ ↦ (euclideanL1Tent (t • v) : ℂ)) = fun _ : ℝ ↦ (1 : ℂ) from
      funext fun t ↦ by rw [euclideanL1Tent_smul_of_eq_zero hv t, Complex.ofReal_one]]
    exact isPositiveDefiniteSub_const zero_le_one
  · rw [show (fun t : ℝ ↦ (euclideanL1Tent (t • v) : ℂ)) =
      fun t : ℝ ↦ (tentKernel (∑ i : Fin d, |v i|)⁻¹ t : ℂ) from
      funext fun t ↦ congrArg Complex.ofReal (euclideanL1Tent_smul_of_ne_zero hv t)]
    exact isPositiveDefiniteSub_tentKernel _

/-- For every dimension `d : ℕ` and every direction `v : EuclideanSpace ℝ (Fin d)`, the slice
`t ↦ (euclideanL1Tent (t • v) : ℂ)` is the characteristic function of a unique
reflection-symmetric Borel probability measure on `ℝ`. -/
theorem existsUnique_probabilityMeasure_charFun_euclideanL1Tent_smul {d : ℕ}
    (v : EuclideanSpace ℝ (Fin d)) :
    ∃! μ : Measure ℝ, IsProbabilityMeasure μ ∧ μ.IsNegInvariant ∧
      ∀ t : ℝ, charFun μ t = (euclideanL1Tent (t • v) : ℂ) := by
  have h0 : (euclideanL1Tent ((0 : ℝ) • v) : ℂ) = 1 := by
    rw [zero_smul, euclideanL1Tent_zero, Complex.ofReal_one]
  obtain ⟨μ, ⟨hprob, hchar⟩, huniq⟩ :=
    (bochner_charFun_probabilityMeasure (fun t : ℝ ↦ (euclideanL1Tent (t • v) : ℂ))).mp
      ⟨continuous_euclideanL1Tent_smul v, isPositiveDefiniteSub_euclideanL1Tent_smul v, h0⟩
  have hsymm : μ.IsNegInvariant := by
    have : IsProbabilityMeasure μ := hprob
    refine (MeasureTheory.isNegInvariant_iff_even_charFun μ).mpr fun t ↦ ?_
    have ht1 := congrFun hchar (-t)
    have ht2 := congrFun hchar t
    rw [ht1, ht2, neg_smul, euclideanL1Tent_neg]
  refine ⟨μ, ⟨hprob, hsymm, fun t ↦ congrFun hchar t⟩, ?_⟩
  rintro ν ⟨hνprob, -, hνchar⟩
  exact huniq ν ⟨hνprob, funext hνchar⟩

/-- The explicit 7-point configuration in `EuclideanSpace ℝ (Fin 3)` witnessing failure of joint
positive definiteness of `euclideanL1Tent`: the origin `0` together with the six signed standard
basis half-vectors `(±1/2, 0, 0)`, `(0, ±1/2, 0)`, `(0, 0, ±1/2)`. -/
noncomputable def sliceCounterexamplePoint : Fin 7 → EuclideanSpace ℝ (Fin 3)
  | 0 => 0
  | 1 => EuclideanSpace.single 0 (2⁻¹ : ℝ)
  | 2 => EuclideanSpace.single 0 (-2⁻¹ : ℝ)
  | 3 => EuclideanSpace.single 1 (2⁻¹ : ℝ)
  | 4 => EuclideanSpace.single 1 (-2⁻¹ : ℝ)
  | 5 => EuclideanSpace.single 2 (2⁻¹ : ℝ)
  | 6 => EuclideanSpace.single 2 (-2⁻¹ : ℝ)

/-- Explicit unfolding of `TauCeti.sliceCounterexamplePoint`. -/
theorem sliceCounterexamplePoint_def :
    sliceCounterexamplePoint = fun j : Fin 7 ↦
      match j with
      | 0 => 0
      | 1 => EuclideanSpace.single 0 (2⁻¹ : ℝ)
      | 2 => EuclideanSpace.single 0 (-2⁻¹ : ℝ)
      | 3 => EuclideanSpace.single 1 (2⁻¹ : ℝ)
      | 4 => EuclideanSpace.single 1 (-2⁻¹ : ℝ)
      | 5 => EuclideanSpace.single 2 (2⁻¹ : ℝ)
      | 6 => EuclideanSpace.single 2 (-2⁻¹ : ℝ) := by
  ext j i
  fin_cases j <;> rfl

/-- Point `0` of `sliceCounterexamplePoint` is the origin `0`. -/
@[simp, grind =]
theorem sliceCounterexamplePoint_zero : sliceCounterexamplePoint 0 = 0 := by rfl

/-- Point `1` of `sliceCounterexamplePoint` is `(1/2, 0, 0)`. -/
@[simp, grind =]
theorem sliceCounterexamplePoint_one :
    sliceCounterexamplePoint 1 = EuclideanSpace.single 0 (2⁻¹ : ℝ) := by rfl

/-- Point `2` of `sliceCounterexamplePoint` is `(-1/2, 0, 0)`. -/
@[simp, grind =]
theorem sliceCounterexamplePoint_two :
    sliceCounterexamplePoint 2 = EuclideanSpace.single 0 (-2⁻¹ : ℝ) := by rfl

/-- Point `3` of `sliceCounterexamplePoint` is `(0, 1/2, 0)`. -/
@[simp, grind =]
theorem sliceCounterexamplePoint_three :
    sliceCounterexamplePoint 3 = EuclideanSpace.single 1 (2⁻¹ : ℝ) := by rfl

/-- Point `4` of `sliceCounterexamplePoint` is `(0, -1/2, 0)`. -/
@[simp, grind =]
theorem sliceCounterexamplePoint_four :
    sliceCounterexamplePoint 4 = EuclideanSpace.single 1 (-2⁻¹ : ℝ) := by rfl

/-- Point `5` of `sliceCounterexamplePoint` is `(0, 0, 1/2)`. -/
@[simp, grind =]
theorem sliceCounterexamplePoint_five :
    sliceCounterexamplePoint 5 = EuclideanSpace.single 2 (2⁻¹ : ℝ) := by rfl

/-- Point `6` of `sliceCounterexamplePoint` is `(0, 0, -1/2)`. -/
@[simp, grind =]
theorem sliceCounterexamplePoint_six :
    sliceCounterexamplePoint 6 = EuclideanSpace.single 2 (-2⁻¹ : ℝ) := by rfl

/-- The real weights `c_0 = -2` and `c_1 = ⋯ = c_6 = 1` paired with
`TauCeti.sliceCounterexamplePoint`. -/
def sliceCounterexampleWeight : Fin 7 → ℝ
  | 0 => -2
  | _ => 1

/-- Explicit unfolding of `TauCeti.sliceCounterexampleWeight`. -/
theorem sliceCounterexampleWeight_def :
    sliceCounterexampleWeight = fun j : Fin 7 ↦
      match j with
      | 0 => -2
      | _ => 1 := by
  ext j
  fin_cases j <;> rfl

/-- Weight at index `0` of `sliceCounterexampleWeight` equals `-2`. -/
@[simp, grind =]
theorem sliceCounterexampleWeight_zero : sliceCounterexampleWeight 0 = -2 := by rfl

/-- Weight at every nonzero index `j ≠ 0` of `sliceCounterexampleWeight` equals `1`. -/
@[simp, grind =]
theorem sliceCounterexampleWeight_of_ne_zero {j : Fin 7} (hj : j ≠ 0) :
    sliceCounterexampleWeight j = 1 := by
  fin_cases j <;> simp_all [sliceCounterexampleWeight]

/-- Exact evaluation of the 49-term quadratic form of `euclideanL1Tent` on
`sliceCounterexamplePoint` with `sliceCounterexampleWeight`: `10 - 12 + 0 + 0 = -2`. -/
theorem sliceCounterexample_quadraticForm_eq_neg_two :
    ∑ j : Fin 7, ∑ k : Fin 7,
      sliceCounterexampleWeight j * sliceCounterexampleWeight k *
        euclideanL1Tent (sliceCounterexamplePoint j - sliceCounterexamplePoint k) = -2 := by
  simp only [Fin.sum_univ_seven, Fin.sum_univ_three, euclideanL1Tent_apply,
    sliceCounterexamplePoint, sliceCounterexampleWeight, PiLp.sub_apply, PiLp.zero_apply,
    PiLp.single_apply]
  norm_num

/-- On `EuclideanSpace ℝ (Fin 3)`, the $\ell^1$-tent function `euclideanL1Tent` is **not** jointly
positive definite. -/
theorem not_isPositiveDefiniteSub_euclideanL1Tent_three :
    ¬ IsPositiveDefiniteSub (fun x : EuclideanSpace ℝ (Fin 3) ↦ (euclideanL1Tent x : ℂ)) := by
  intro hpd
  have hnonneg := isPositiveDefiniteSub_iff_forall_sum_nonneg.mp hpd 7
    (fun j ↦ (sliceCounterexampleWeight j : ℂ)) sliceCounterexamplePoint
  have hsum : (∑ j : Fin 7, ∑ k : Fin 7,
      (sliceCounterexampleWeight j : ℂ) * conj (sliceCounterexampleWeight k : ℂ) *
        (euclideanL1Tent (sliceCounterexamplePoint j - sliceCounterexamplePoint k) : ℂ)) =
      ((-2 : ℝ) : ℂ) := by
    rw [← sliceCounterexample_quadraticForm_eq_neg_two]
    push_cast
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Complex.conj_ofReal]
  rw [hsum] at hnonneg
  have hre : (0 : ℝ) ≤ -2 := (Complex.nonneg_iff.mp hnonneg).1
  linarith

/-- On `EuclideanSpace ℝ (Fin 3)`, `euclideanL1Tent` is not the characteristic function of any
finite Borel measure. -/
theorem not_exists_isFiniteMeasure_charFun_euclideanL1Tent_three :
    ¬ ∃ μ : Measure (EuclideanSpace ℝ (Fin 3)), IsFiniteMeasure μ ∧
      charFun μ = fun x ↦ (euclideanL1Tent x : ℂ) := by
  rintro ⟨μ, hfin, hchar⟩
  have : IsFiniteMeasure μ := hfin
  have hpd : IsPositiveDefiniteSub (charFun μ) := isPositiveDefiniteSub_charFun
  rw [hchar] at hpd
  exact not_isPositiveDefiniteSub_euclideanL1Tent_three hpd

/-- **Three-dimensional counterexample to slice-wise Bochner sufficiency**: there exists a
continuous, reflection-symmetric, compactly supported function `Ψ : EuclideanSpace ℝ (Fin 3) → ℝ`
normalized by `Ψ 0 = 1` whose every one-dimensional ray slice `t ↦ Ψ (t • v)` is continuous and
positive definite on `ℝ` (hence the characteristic function of a unique symmetric Borel probability
measure on `ℝ`), yet `Ψ` is neither positive definite on `EuclideanSpace ℝ (Fin 3)` nor the
characteristic function of any finite Borel measure on `EuclideanSpace ℝ (Fin 3)`. -/
theorem exists_slicePositiveDefinite_not_isPositiveDefiniteSub_three :
    ∃ Ψ : EuclideanSpace ℝ (Fin 3) → ℝ,
      Continuous Ψ ∧ Function.Even Ψ ∧ Ψ 0 = 1 ∧ HasCompactSupport Ψ ∧
      (∀ v : EuclideanSpace ℝ (Fin 3),
        Continuous (fun t : ℝ ↦ (Ψ (t • v) : ℂ)) ∧
        IsPositiveDefiniteSub (fun t : ℝ ↦ (Ψ (t • v) : ℂ)) ∧
        ∃! μ : Measure ℝ, IsProbabilityMeasure μ ∧ μ.IsNegInvariant ∧
          ∀ t : ℝ, charFun μ t = (Ψ (t • v) : ℂ)) ∧
      ¬ IsPositiveDefiniteSub (fun x : EuclideanSpace ℝ (Fin 3) ↦ (Ψ x : ℂ)) ∧
      ¬ ∃ μ : Measure (EuclideanSpace ℝ (Fin 3)), IsFiniteMeasure μ ∧
        charFun μ = fun x ↦ (Ψ x : ℂ) :=
  ⟨euclideanL1Tent, continuous_euclideanL1Tent 3, even_euclideanL1Tent 3,
    euclideanL1Tent_zero 3, hasCompactSupport_euclideanL1Tent 3,
    fun v ↦ ⟨continuous_euclideanL1Tent_smul v, isPositiveDefiniteSub_euclideanL1Tent_smul v,
      existsUnique_probabilityMeasure_charFun_euclideanL1Tent_smul v⟩,
    not_isPositiveDefiniteSub_euclideanL1Tent_three,
    not_exists_isFiniteMeasure_charFun_euclideanL1Tent_three⟩

end EuclideanL1Tent

end TauCeti
