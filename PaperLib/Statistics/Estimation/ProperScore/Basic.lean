module

public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import PaperLib.Statistics.GoodnessOfFit.BrierScore

import TauCeti.MeasureTheory.Constructions.Polish.GDelta

/-!
# Finite-Outcome Proper Scoring Rules, Binary Parameterization, and Canonical Losses

Foundational theory of finite-outcome proper scoring rules (losses) on the real probability simplex
`{p : 𝒴 → ℝ // ProbabilityTheory.IsProbDist p}`, one-hot label encoding, homeomorphic binary
simplex parameterization, and canonical proper and improper scoring rule instantiations:

1. **Simplex topology, convexity, standard Borel structure, and one-hot encoding**
   (`PaperLib.ProbabilityTheory`): closedness, compactness, and convexity of
   `{p : 𝒴 → ℝ | IsProbDist p}`, `CompactSpace` and `StandardBorelSpace` instances on
   `{p : 𝒴 → ℝ // IsProbDist p}`, the one-hot embedding `PaperLib.ProbabilityTheory.onehot` /
   `PaperLib.ProbabilityTheory.onehotProb`, the binary parameterization
   `PaperLib.ProbabilityTheory.unitBinaryDist`, and the canonical homeomorphism
   `PaperLib.ProbabilityTheory.probDistFinTwoEquivIcc :`
   `{p : Fin 2 → ℝ // IsProbDist p} ≃ₜ Set.Icc 0 1`.
2. **Real-valued and extended `[0, ∞]` proper scoring rules** (`PaperLib.Statistics`): expected
   score `PaperLib.Statistics.expectedScore`, generalized entropy
   `PaperLib.Statistics.generalizedEntropy`, score / Bregman divergence
   `PaperLib.Statistics.scoreDivergence`, propriety `PaperLib.Statistics.IsProperLoss` and strict
   propriety `PaperLib.Statistics.IsStrictlyProperLoss`, together with extended `[0, ∞]`-valued
   counterparts `PaperLib.Statistics.extExpectedScore`,
   `PaperLib.Statistics.extGeneralizedEntropy`, `PaperLib.Statistics.IsProperExtLoss`,
   `PaperLib.Statistics.IsStrictlyProperExtLoss`, and
   `PaperLib.Statistics.IsRegularStrictlyProperExtLoss`.
3. **Canonical instantiations and non-vacuity / boundary witnesses** (`PaperLib.Statistics`):
   multiclass Brier loss `PaperLib.Statistics.multiclassBrierLoss` (bounds, continuity,
   measurability, Euclidean divergence identity, strict propriety, and reduction to
   `PaperLib.Statistics.binaryBrierLoss` / `Statistics.expectedBinaryBrier`), extended log-loss
   `PaperLib.Statistics.extLogLoss` (bridged to `InformationTheory.pmfCrossEntropy`,
   `InformationTheory.pmfShannonEntropy`, and `InformationTheory.klDiv`, with strict propriety),
   real-valued log-loss `PaperLib.Statistics.realLogLoss` (strict propriety on the positive open
   simplex and boundary counterexample `PaperLib.Statistics.not_isProperLoss_realLogLoss_fin_two`
   showing totalized `Real.log 0 = 0` breaks propriety), and an interior separation witness on
   `Fin 2`.

## Main declarations

- `PaperLib.ProbabilityTheory.isClosed_setOf_isProbDist`,
  `PaperLib.ProbabilityTheory.isCompact_setOf_isProbDist`,
  `PaperLib.ProbabilityTheory.convex_setOf_isProbDist`,
  `PaperLib.ProbabilityTheory.instCompactSpaceProbDist`,
  `PaperLib.ProbabilityTheory.instStandardBorelSpaceProbDist`.
- `PaperLib.ProbabilityTheory.onehot`, `PaperLib.ProbabilityTheory.onehot_apply`,
  `PaperLib.ProbabilityTheory.onehot_self`, `PaperLib.ProbabilityTheory.onehot_apply_ne`,
  `PaperLib.ProbabilityTheory.isProbDist_onehot`, `PaperLib.ProbabilityTheory.measurable_onehot`,
  `PaperLib.ProbabilityTheory.onehotProb`.
- `PaperLib.ProbabilityTheory.unitBinaryDist`, `PaperLib.ProbabilityTheory.unitBinaryDist_zero`,
  `PaperLib.ProbabilityTheory.unitBinaryDist_one`,
  `PaperLib.ProbabilityTheory.isProbDist_unitBinaryDist_iff`,
  `PaperLib.ProbabilityTheory.unitBinaryDist_eq_binaryPrior`,
  `PaperLib.ProbabilityTheory.probDistFinTwoEquivIcc`.
- `PaperLib.Statistics.expectedScore`, `PaperLib.Statistics.generalizedEntropy`,
  `PaperLib.Statistics.scoreDivergence`, `PaperLib.Statistics.IsProperLoss`,
  `PaperLib.Statistics.IsStrictlyProperLoss`.
- `PaperLib.Statistics.extExpectedScore`, `PaperLib.Statistics.extGeneralizedEntropy`,
  `PaperLib.Statistics.IsProperExtLoss`, `PaperLib.Statistics.IsStrictlyProperExtLoss`,
  `PaperLib.Statistics.IsRegularStrictlyProperExtLoss`.
- `PaperLib.Statistics.multiclassBrierLoss`,
  `PaperLib.Statistics.expectedScore_multiclassBrierLoss`,
  `PaperLib.Statistics.scoreDivergence_multiclassBrierLoss`,
  `PaperLib.Statistics.isStrictlyProperLoss_multiclassBrierLoss`,
  `PaperLib.Statistics.binaryBrierLoss`,
  `PaperLib.Statistics.expectedScore_multiclassBrierLoss_unitBinaryDist`.
- `PaperLib.Statistics.extLogLoss`,
  `PaperLib.Statistics.extExpectedScore_extLogLoss_eq_pmfCrossEntropy`,
  `PaperLib.Statistics.extGeneralizedEntropy_extLogLoss_eq_pmfShannonEntropy`,
  `PaperLib.Statistics.extExpectedScore_extLogLoss_eq_add_klDiv`,
  `PaperLib.Statistics.isRegularStrictlyProperExtLoss_extLogLoss`,
  `PaperLib.Statistics.isStrictlyProperExtLoss_extLogLoss`.
- `PaperLib.Statistics.realLogLoss`,
  `PaperLib.Statistics.expectedScore_realLogLoss_eq_add_toReal_klDiv`,
  `PaperLib.Statistics.generalizedEntropy_realLogLoss_eq_pmfShannonEntropyReal`,
  `PaperLib.Statistics.scoreDivergence_realLogLoss_eq_toReal_klDiv`,
  `PaperLib.Statistics.isStrictlyProperLoss_realLogLoss_pos`,
  `PaperLib.Statistics.not_isProperLoss_realLogLoss_fin_two`,
  `PaperLib.Statistics.exists_nontrivial_strictlyProperLoss_separation`.

## References

- T. Gneiting and A. E. Raftery, *Strictly Proper Scoring Rules, Prediction, and Estimation*,
  J. Amer. Statist. Assoc. 102 (2007), no. 477, 359–378, doi:10.1198/016214506000001437.
- I. J. Good, *Rational Decisions*, J. R. Stat. Soc. Ser. B 14 (1952), no. 1, 107–114,
  doi:10.1111/j.2517-6161.1952.tb00104.x.
- L. J. Savage, *Elicitation of Personal Probabilities and Expectations*,
  J. Amer. Statist. Assoc. 66 (1971), no. 336, 783–801, doi:10.1080/01621459.1971.10482346.
- M. J. Schervish, *Theory of Statistics*, Springer, 1995, doi:10.1007/978-1-4612-4250-5.
* Arthur Charpentier, Agathe Fernandes Machado, *Decomposing Probabilistic Scores: Reliability,
  Information Loss and Uncertainty*, arXiv:2603.15232 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators ENNReal
open ProbabilityTheory InformationTheory Statistics

namespace PaperLib.ProbabilityTheory

/-! ### Simplex Topology, Standard Borel Structure, One-Hot Encoding, and Binary Parameterization -/

section SimplexAndOnehot

variable {𝒴 : Type*}

/-- On any finite type `𝒴`, the set of probability distributions `{p : 𝒴 → ℝ | IsProbDist p}` is
closed in the product topology on `𝒴 → ℝ`. -/
theorem isClosed_setOf_isProbDist [Fintype 𝒴] :
    IsClosed {p : 𝒴 → ℝ | IsProbDist p} := by
  have hmem :
      {p : 𝒴 → ℝ | IsProbDist p} =
        (⋂ y : 𝒴, (fun p : 𝒴 → ℝ ↦ p y) ⁻¹' Set.Ici (0 : ℝ)) ∩
          {p : 𝒴 → ℝ | ∑ y : 𝒴, p y = 1} := by
    ext p
    simp [isProbDist_iff]
  rw [hmem]
  refine IsClosed.inter (isClosed_iInter fun y ↦ isClosed_Ici.preimage (continuous_apply y)) ?_
  exact isClosed_eq (continuous_finsetSum _ fun y _ ↦ continuous_apply y) continuous_const

/-- On any finite type `𝒴`, the set of probability distributions `{p : 𝒴 → ℝ | IsProbDist p}` is
compact in the product topology on `𝒴 → ℝ`. -/
theorem isCompact_setOf_isProbDist [Fintype 𝒴] :
    IsCompact {p : 𝒴 → ℝ | IsProbDist p} := by
  refine IsCompact.of_isClosed_subset
    (isCompact_univ_pi fun _ ↦ isCompact_Icc (a := (0 : ℝ)) (b := 1))
    isClosed_setOf_isProbDist ?_
  intro p hp y _
  exact hp.mem_Icc y

/-- On any finite type `𝒴`, the set of probability distributions `{p : 𝒴 → ℝ | IsProbDist p}` is
convex in `𝒴 → ℝ`. -/
theorem convex_setOf_isProbDist [Fintype 𝒴] :
    Convex ℝ {p : 𝒴 → ℝ | IsProbDist p} := by
  intro p hp q hq a b ha hb hab
  change IsProbDist p at hp
  change IsProbDist q at hq
  change IsProbDist (a • p + b • q)
  rw [isProbDist_iff]
  refine ⟨fun y ↦ ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hp.nonneg y)) (mul_nonneg hb (hq.nonneg y))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hp.sum_eq_one, hq.sum_eq_one, mul_one, hab]

/-- The probability simplex `{p : 𝒴 → ℝ // IsProbDist p}` on a finite type `𝒴` is a compact
topological space. -/
instance instCompactSpaceProbDist [Fintype 𝒴] :
    CompactSpace {p : 𝒴 → ℝ // IsProbDist p} :=
  isCompact_iff_compactSpace.mp isCompact_setOf_isProbDist

/-- The probability simplex `{p : 𝒴 → ℝ // IsProbDist p}` on a finite type `𝒴` is a standard Borel
space under the subspace Borel σ-algebra. -/
instance instStandardBorelSpaceProbDist [Fintype 𝒴] :
    StandardBorelSpace {p : 𝒴 → ℝ // IsProbDist p} :=
  isClosed_setOf_isProbDist.isGδ.standardBorelSpace

/-- One-hot indicator vector in `𝒴 → ℝ` placing mass `1` at `y : 𝒴` and `0` elsewhere. -/
noncomputable def onehot (y : 𝒴) (j : 𝒴) : ℝ := by
  classical exact if j = y then 1 else 0

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.onehot`. -/
lemma onehot_def (y : 𝒴) :
    onehot y = fun j ↦ by classical exact if j = y then (1 : ℝ) else 0 := by
  rfl

/-- Coordinatewise evaluation of `PaperLib.ProbabilityTheory.onehot` using any `[DecidableEq 𝒴]`
instance. -/
@[simp, grind =]
lemma onehot_apply [DecidableEq 𝒴] (y j : 𝒴) :
    onehot y j = if j = y then (1 : ℝ) else 0 := by
  classical
  simp only [onehot_def]
  split_ifs <;> rfl

/-- Evaluating `PaperLib.ProbabilityTheory.onehot y` at `y` returns `1`. -/
@[simp, grind =]
lemma onehot_self (y : 𝒴) : onehot y y = 1 := by
  classical
  simp [onehot_apply]

/-- Evaluating `PaperLib.ProbabilityTheory.onehot y` at any `j ≠ y` returns `0`. -/
lemma onehot_apply_ne {y j : 𝒴} (h : j ≠ y) : onehot y j = 0 := by
  classical
  simp [onehot_apply, h]

/-- Every one-hot vector `PaperLib.ProbabilityTheory.onehot y` on a finite type `𝒴` is a
probability distribution. -/
lemma isProbDist_onehot [Fintype 𝒴] (y : 𝒴) : IsProbDist (onehot y) := by
  classical
  simpa only [onehot_def] using isProbDist_ite_eq y

/-- On any measurable singleton space `𝒴`, the one-hot embedding `onehot : 𝒴 → 𝒴 → ℝ` is
measurable. -/
lemma measurable_onehot [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒴] :
    Measurable (onehot : 𝒴 → 𝒴 → ℝ) := by
  rw [measurable_pi_iff]
  intro j
  have h_eq : (fun y : 𝒴 ↦ onehot y j) = Set.indicator {j} (fun _ ↦ (1 : ℝ)) := by
    ext y
    by_cases hy : y = j
    · subst hy
      simp
    · simp [onehot_apply_ne (Ne.symm hy), hy]
  rw [h_eq]
  exact measurable_const.indicator (measurableSet_singleton j)

/-- The one-hot point-mass distribution `onehot y` bundled as an element of the probability simplex
`{p : 𝒴 → ℝ // IsProbDist p}`. -/
noncomputable def onehotProb [Fintype 𝒴] (y : 𝒴) : {p : 𝒴 → ℝ // IsProbDist p} :=
  ⟨onehot y, isProbDist_onehot y⟩

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.onehotProb`. -/
lemma onehotProb_def [Fintype 𝒴] (y : 𝒴) :
    onehotProb y = ⟨onehot y, isProbDist_onehot y⟩ := by
  rfl

/-- Coercion of `PaperLib.ProbabilityTheory.onehotProb y` to `𝒴 → ℝ` equals
`PaperLib.ProbabilityTheory.onehot y`. -/
@[simp, grind =]
lemma coe_onehotProb [Fintype 𝒴] (y : 𝒴) :
    (onehotProb y : 𝒴 → ℝ) = onehot y := by
  rfl

/-- Measurability of `PaperLib.ProbabilityTheory.onehotProb : 𝒴 → {p : 𝒴 → ℝ // IsProbDist p}`
on a finite measurable singleton space. -/
lemma measurable_onehotProb [Fintype 𝒴] [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒴] :
    Measurable (onehotProb : 𝒴 → {p : 𝒴 → ℝ // IsProbDist p}) :=
  measurable_onehot.subtype_mk

end SimplexAndOnehot

section BinarySimplex

/-- Binary distribution on `Fin 2` parameterized by the success probability `p = unitBinaryDist p 1`
at outcome `1`, assigning `1 - p` to outcome `0`. -/
def unitBinaryDist (p : ℝ) (y : Fin 2) : ℝ :=
  if y = 1 then p else 1 - p

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.unitBinaryDist`. -/
lemma unitBinaryDist_def (p : ℝ) :
    unitBinaryDist p = fun y ↦ if y = 1 then p else 1 - p := by
  rfl

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.unitBinaryDist`. -/
lemma unitBinaryDist_apply (p : ℝ) (y : Fin 2) :
    unitBinaryDist p y = if y = 1 then p else 1 - p := by
  rfl

/-- At `0 : Fin 2`, `PaperLib.ProbabilityTheory.unitBinaryDist p` evaluates to `1 - p`. -/
@[simp, grind =]
lemma unitBinaryDist_zero (p : ℝ) : unitBinaryDist p 0 = 1 - p := by
  rfl

/-- At `1 : Fin 2`, `PaperLib.ProbabilityTheory.unitBinaryDist p` evaluates to `p`. -/
@[simp, grind =]
lemma unitBinaryDist_one (p : ℝ) : unitBinaryDist p 1 = p := by
  rfl

/-- Relation to `ProbabilityTheory.binaryPrior`: `unitBinaryDist p = binaryPrior (1 - p)`. -/
lemma unitBinaryDist_eq_binaryPrior (p : ℝ) :
    unitBinaryDist p = binaryPrior (1 - p) := by
  ext y
  fin_cases y <;> simp

/-- `PaperLib.ProbabilityTheory.unitBinaryDist p` is a probability distribution on `Fin 2` if and
only if `0 ≤ p ≤ 1`. -/
lemma isProbDist_unitBinaryDist_iff {p : ℝ} :
    IsProbDist (unitBinaryDist p) ↔ 0 ≤ p ∧ p ≤ 1 := by
  rw [unitBinaryDist_eq_binaryPrior, isProbDist_binaryPrior_iff]
  constructor <;> intro h <;> constructor <;> linarith

/-- For `0 ≤ p ≤ 1`, `PaperLib.ProbabilityTheory.unitBinaryDist p` is a probability distribution on
`Fin 2`. -/
lemma isProbDist_unitBinaryDist {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbDist (unitBinaryDist p) :=
  isProbDist_unitBinaryDist_iff.mpr ⟨hp0, hp1⟩

/-- Canonical homeomorphism between the binary probability simplex
`{p : Fin 2 → ℝ // IsProbDist p}` and the unit interval `Set.Icc (0 : ℝ) 1`, sending `p` to its
coordinate `p 1` at `1` and `t` to `unitBinaryDist t`. -/
noncomputable def probDistFinTwoEquivIcc :
    {p : Fin 2 → ℝ // IsProbDist p} ≃ₜ Set.Icc (0 : ℝ) 1 where
  toFun p := ⟨p.val 1, p.property.mem_Icc 1⟩
  invFun t := ⟨unitBinaryDist t.val, isProbDist_unitBinaryDist t.property.1 t.property.2⟩
  left_inv p := by
    ext i
    fin_cases i
    · have hsum : p.val 0 + p.val 1 = 1 := by
        simpa [Fin.sum_univ_two] using p.property.sum_eq_one
      change unitBinaryDist (p.val 1) 0 = p.val 0
      rw [unitBinaryDist_zero]
      linarith
    · change unitBinaryDist (p.val 1) 1 = p.val 1
      rw [unitBinaryDist_one]
  right_inv t := Subtype.ext (unitBinaryDist_one t.val)
  continuous_toFun := ((continuous_apply (1 : Fin 2)).comp continuous_subtypeVal).subtype_mk _
  continuous_invFun := by
    refine Continuous.subtype_mk (continuous_pi fun i ↦ ?_) _
    fin_cases i
    · change Continuous fun t : Set.Icc (0 : ℝ) 1 ↦ unitBinaryDist t.val 0
      simp only [unitBinaryDist_zero]
      exact Continuous.sub continuous_const continuous_subtypeVal
    · change Continuous fun t : Set.Icc (0 : ℝ) 1 ↦ unitBinaryDist t.val 1
      simp only [unitBinaryDist_one]
      exact continuous_subtypeVal

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.probDistFinTwoEquivIcc`. -/
lemma probDistFinTwoEquivIcc_def :
    (probDistFinTwoEquivIcc : {p : Fin 2 → ℝ // IsProbDist p} → Set.Icc (0 : ℝ) 1) =
      fun p ↦ ⟨p.val 1, p.property.mem_Icc 1⟩ := by
  rfl

/-- Forward evaluation of `PaperLib.ProbabilityTheory.probDistFinTwoEquivIcc` on the underlying
real value. -/
@[simp, grind =]
lemma probDistFinTwoEquivIcc_apply (p : {p : Fin 2 → ℝ // IsProbDist p}) :
    (probDistFinTwoEquivIcc p : ℝ) = p.val 1 := by
  rfl

/-- Inverse evaluation of `PaperLib.ProbabilityTheory.probDistFinTwoEquivIcc` on the underlying
probability vector. -/
@[simp, grind =]
lemma probDistFinTwoEquivIcc_symm_apply (t : Set.Icc (0 : ℝ) 1) :
    (probDistFinTwoEquivIcc.symm t : Fin 2 → ℝ) = unitBinaryDist t.val := by
  rfl

end BinarySimplex

end PaperLib.ProbabilityTheory

namespace PaperLib.Statistics

/-! ### Real-Valued Proper Scoring Rules and Bregman Divergence -/

section RealProperScoring

variable {𝒴 : Type*}

/-- Expected score (loss) $\sum_{y \in \mathcal{Y}} q(y)\,\ell(p, y)$ of a probabilistic forecast
`p : 𝒴 → ℝ` evaluated against a reference distribution `q : 𝒴 → ℝ`. -/
noncomputable def expectedScore [Fintype 𝒴] (ℓ : (𝒴 → ℝ) → 𝒴 → ℝ) (p q : 𝒴 → ℝ) : ℝ :=
  ∑ y : 𝒴, q y * ℓ p y

/-- Definitional unfolding of `PaperLib.Statistics.expectedScore`. -/
lemma expectedScore_def [Fintype 𝒴] (ℓ : (𝒴 → ℝ) → 𝒴 → ℝ) (p q : 𝒴 → ℝ) :
    expectedScore ℓ p q = ∑ y : 𝒴, q y * ℓ p y := by
  rfl

/-- Evaluating `PaperLib.Statistics.expectedScore` against a one-hot point mass `onehot y` recovers
`ℓ p y`. -/
@[simp, grind =]
lemma expectedScore_onehot_right [Fintype 𝒴] (ℓ : (𝒴 → ℝ) → 𝒴 → ℝ) (p : 𝒴 → ℝ) (y : 𝒴) :
    expectedScore ℓ p (PaperLib.ProbabilityTheory.onehot y) = ℓ p y := by
  rw [expectedScore_def, Finset.sum_eq_single y]
  · simp
  · intro z _ hz
    rw [PaperLib.ProbabilityTheory.onehot_apply_ne hz, zero_mul]
  · intro hy
    exact absurd (Finset.mem_univ y) hy

/-- Additivity of `PaperLib.Statistics.expectedScore` in the reference distribution `q`. -/
lemma expectedScore_add_right [Fintype 𝒴] (ℓ : (𝒴 → ℝ) → 𝒴 → ℝ) (p q₁ q₂ : 𝒴 → ℝ) :
    expectedScore ℓ p (q₁ + q₂) = expectedScore ℓ p q₁ + expectedScore ℓ p q₂ := by
  simp only [expectedScore_def, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- Scalar homogeneity of `PaperLib.Statistics.expectedScore` in the reference distribution `q`.
-/
lemma expectedScore_smul_right [Fintype 𝒴] (ℓ : (𝒴 → ℝ) → 𝒴 → ℝ) (p : 𝒴 → ℝ) (c : ℝ)
    (q : 𝒴 → ℝ) :
    expectedScore ℓ p (c • q) = c * expectedScore ℓ p q := by
  simp only [expectedScore_def, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

/-- Continuity of `p ↦ expectedScore ℓ p q` whenever each outcome coordinate `p ↦ ℓ p y` is
continuous. -/
lemma continuous_expectedScore [Fintype 𝒴] {ℓ : (𝒴 → ℝ) → 𝒴 → ℝ}
    (hℓ : ∀ y, Continuous (fun p ↦ ℓ p y)) (q : 𝒴 → ℝ) :
    Continuous (fun p ↦ expectedScore ℓ p q) := by
  simp only [expectedScore_def]
  exact continuous_finsetSum _ fun y _ ↦ continuous_const.mul (hℓ y)

/-- Generalized entropy (Bayes risk) $G(\ell; q) = S(\ell; q, q)$ of a scoring rule `ℓ` at
distribution `q : 𝒴 → ℝ`. -/
noncomputable def generalizedEntropy [Fintype 𝒴] (ℓ : (𝒴 → ℝ) → 𝒴 → ℝ) (q : 𝒴 → ℝ) : ℝ :=
  expectedScore ℓ q q

/-- Definitional unfolding of `PaperLib.Statistics.generalizedEntropy`. -/
lemma generalizedEntropy_def [Fintype 𝒴] (ℓ : (𝒴 → ℝ) → 𝒴 → ℝ) (q : 𝒴 → ℝ) :
    generalizedEntropy ℓ q = expectedScore ℓ q q := by
  rfl

/-- Generalized entropy at a one-hot point mass `onehot y` equals `ℓ (onehot y) y`. -/
lemma generalizedEntropy_onehot [Fintype 𝒴] (ℓ : (𝒴 → ℝ) → 𝒴 → ℝ) (y : 𝒴) :
    generalizedEntropy ℓ (PaperLib.ProbabilityTheory.onehot y) =
      ℓ (PaperLib.ProbabilityTheory.onehot y) y :=
  expectedScore_onehot_right ℓ (PaperLib.ProbabilityTheory.onehot y) y

/-- Score (Bregman) divergence $D_\ell(p \Vert q) = S(\ell; p, q) - G(\ell; q)$ measuring excess
expected loss of forecast `p` relative to truth `q`. -/
noncomputable def scoreDivergence [Fintype 𝒴] (ℓ : (𝒴 → ℝ) → 𝒴 → ℝ) (p q : 𝒴 → ℝ) : ℝ :=
  expectedScore ℓ p q - generalizedEntropy ℓ q

/-- Definitional unfolding of `PaperLib.Statistics.scoreDivergence`. -/
lemma scoreDivergence_def [Fintype 𝒴] (ℓ : (𝒴 → ℝ) → 𝒴 → ℝ) (p q : 𝒴 → ℝ) :
    scoreDivergence ℓ p q = expectedScore ℓ p q - generalizedEntropy ℓ q := by
  rfl

/-- Score divergence vanishes on the diagonal `p = q`. -/
@[simp, grind =]
lemma scoreDivergence_self [Fintype 𝒴] (ℓ : (𝒴 → ℝ) → 𝒴 → ℝ) (q : 𝒴 → ℝ) :
    scoreDivergence ℓ q q = 0 := by
  rw [scoreDivergence_def, generalizedEntropy_def, sub_self]

/-- Additive decomposition `expectedScore ℓ p q = scoreDivergence ℓ p q + generalizedEntropy ℓ q`.
-/
lemma expectedScore_eq_scoreDivergence_add_generalizedEntropy [Fintype 𝒴]
    (ℓ : (𝒴 → ℝ) → 𝒴 → ℝ) (p q : 𝒴 → ℝ) :
    expectedScore ℓ p q = scoreDivergence ℓ p q + generalizedEntropy ℓ q := by
  rw [scoreDivergence_def, sub_add_cancel]

/-- A real-valued loss function `ℓ : (𝒴 → ℝ) → 𝒴 → ℝ` is **proper** on the probability simplex if
truth-telling minimizes expected score: `generalizedEntropy ℓ q ≤ expectedScore ℓ p q` for all
`IsProbDist p` and `IsProbDist q`. -/
def IsProperLoss [Fintype 𝒴] (ℓ : (𝒴 → ℝ) → 𝒴 → ℝ) : Prop :=
  ∀ p q, ProbabilityTheory.IsProbDist p → ProbabilityTheory.IsProbDist q →
    generalizedEntropy ℓ q ≤ expectedScore ℓ p q

/-- Definitional unfolding of `PaperLib.Statistics.IsProperLoss`. -/
lemma isProperLoss_def [Fintype 𝒴] (ℓ : (𝒴 → ℝ) → 𝒴 → ℝ) :
    IsProperLoss ℓ =
      (∀ p q, ProbabilityTheory.IsProbDist p → ProbabilityTheory.IsProbDist q →
        generalizedEntropy ℓ q ≤ expectedScore ℓ p q) := by
  rfl

/-- Characterization of `PaperLib.Statistics.IsProperLoss`. -/
lemma isProperLoss_iff [Fintype 𝒴] (ℓ : (𝒴 → ℝ) → 𝒴 → ℝ) :
    IsProperLoss ℓ ↔
      ∀ p q, ProbabilityTheory.IsProbDist p → ProbabilityTheory.IsProbDist q →
        generalizedEntropy ℓ q ≤ expectedScore ℓ p q :=
  Iff.rfl

/-- A loss function is proper if and only if its score divergence is nonnegative on the probability
simplex. -/
lemma isProperLoss_iff_scoreDivergence_nonneg [Fintype 𝒴] (ℓ : (𝒴 → ℝ) → 𝒴 → ℝ) :
    IsProperLoss ℓ ↔
      ∀ p q, ProbabilityTheory.IsProbDist p → ProbabilityTheory.IsProbDist q →
        0 ≤ scoreDivergence ℓ p q := by
  simp [isProperLoss_iff, scoreDivergence_def, sub_nonneg]

/-- Nonnegativity of `PaperLib.Statistics.scoreDivergence` on the probability simplex for any
proper loss. -/
lemma IsProperLoss.scoreDivergence_nonneg [Fintype 𝒴] {ℓ : (𝒴 → ℝ) → 𝒴 → ℝ}
    (hℓ : IsProperLoss ℓ) {p q : 𝒴 → ℝ}
    (hp : ProbabilityTheory.IsProbDist p) (hq : ProbabilityTheory.IsProbDist q) :
    0 ≤ scoreDivergence ℓ p q :=
  (isProperLoss_iff_scoreDivergence_nonneg ℓ).mp hℓ p q hp hq

/-- Lower bound `generalizedEntropy ℓ q ≤ expectedScore ℓ p q` for any proper loss on the
probability simplex. -/
lemma IsProperLoss.le_expectedScore [Fintype 𝒴] {ℓ : (𝒴 → ℝ) → 𝒴 → ℝ}
    (hℓ : IsProperLoss ℓ) {p q : 𝒴 → ℝ}
    (hp : ProbabilityTheory.IsProbDist p) (hq : ProbabilityTheory.IsProbDist q) :
    generalizedEntropy ℓ q ≤ expectedScore ℓ p q :=
  hℓ p q hp hq

/-- A real-valued loss function `ℓ : (𝒴 → ℝ) → 𝒴 → ℝ` is **strictly proper** on the probability
simplex if it is proper and truth-telling is the unique minimizer of expected score on
`IsProbDist`. -/
def IsStrictlyProperLoss [Fintype 𝒴] (ℓ : (𝒴 → ℝ) → 𝒴 → ℝ) : Prop :=
  IsProperLoss ℓ ∧
    ∀ p q, ProbabilityTheory.IsProbDist p → ProbabilityTheory.IsProbDist q →
      expectedScore ℓ p q = generalizedEntropy ℓ q → p = q

/-- Definitional unfolding of `PaperLib.Statistics.IsStrictlyProperLoss`. -/
lemma isStrictlyProperLoss_def [Fintype 𝒴] (ℓ : (𝒴 → ℝ) → 𝒴 → ℝ) :
    IsStrictlyProperLoss ℓ =
      (IsProperLoss ℓ ∧
        ∀ p q, ProbabilityTheory.IsProbDist p → ProbabilityTheory.IsProbDist q →
          expectedScore ℓ p q = generalizedEntropy ℓ q → p = q) := by
  rfl

/-- Characterization of `PaperLib.Statistics.IsStrictlyProperLoss`. -/
lemma isStrictlyProperLoss_iff [Fintype 𝒴] (ℓ : (𝒴 → ℝ) → 𝒴 → ℝ) :
    IsStrictlyProperLoss ℓ ↔
      IsProperLoss ℓ ∧
        ∀ p q, ProbabilityTheory.IsProbDist p → ProbabilityTheory.IsProbDist q →
          expectedScore ℓ p q = generalizedEntropy ℓ q → p = q :=
  Iff.rfl

/-- Every strictly proper loss is proper. -/
lemma IsStrictlyProperLoss.isProperLoss [Fintype 𝒴] {ℓ : (𝒴 → ℝ) → 𝒴 → ℝ}
    (hℓ : IsStrictlyProperLoss ℓ) : IsProperLoss ℓ :=
  hℓ.1

/-- For a strictly proper loss, the score divergence on the probability simplex vanishes if and only
if `p = q`. -/
lemma IsStrictlyProperLoss.scoreDivergence_eq_zero_iff [Fintype 𝒴] {ℓ : (𝒴 → ℝ) → 𝒴 → ℝ}
    (hℓ : IsStrictlyProperLoss ℓ) {p q : 𝒴 → ℝ}
    (hp : ProbabilityTheory.IsProbDist p) (hq : ProbabilityTheory.IsProbDist q) :
    scoreDivergence ℓ p q = 0 ↔ p = q := by
  refine ⟨fun h ↦ hℓ.2 p q hp hq (sub_eq_zero.mp h), fun h ↦ ?_⟩
  subst h
  exact scoreDivergence_self ℓ p

/-- Strict properness inequality: for any `p ≠ q` in the probability simplex,
`generalizedEntropy ℓ q < expectedScore ℓ p q`. -/
lemma IsStrictlyProperLoss.lt_expectedScore_of_ne [Fintype 𝒴] {ℓ : (𝒴 → ℝ) → 𝒴 → ℝ}
    (hℓ : IsStrictlyProperLoss ℓ) {p q : 𝒴 → ℝ}
    (hp : ProbabilityTheory.IsProbDist p) (hq : ProbabilityTheory.IsProbDist q)
    (hne : p ≠ q) :
    generalizedEntropy ℓ q < expectedScore ℓ p q :=
  lt_of_le_of_ne (hℓ.isProperLoss.le_expectedScore hp hq) fun heq ↦
    hne (hℓ.2 p q hp hq heq.symm)

/-- Strict positivity of score divergence for distinct distributions `p ≠ q` in the probability
simplex under any strictly proper loss. -/
lemma IsStrictlyProperLoss.scoreDivergence_pos_of_ne [Fintype 𝒴] {ℓ : (𝒴 → ℝ) → 𝒴 → ℝ}
    (hℓ : IsStrictlyProperLoss ℓ) {p q : 𝒴 → ℝ}
    (hp : ProbabilityTheory.IsProbDist p) (hq : ProbabilityTheory.IsProbDist q)
    (hne : p ≠ q) :
    0 < scoreDivergence ℓ p q :=
  sub_pos.mpr (hℓ.lt_expectedScore_of_ne hp hq hne)

end RealProperScoring

/-! ### Extended `[0, ∞]`-Valued Proper Scoring Rules -/

section ExtendedProperScoring

variable {𝒴 : Type*}

/-- Extended `[0, ∞]`-valued expected score $\sum_{y \in \mathcal{Y}} \mathrm{ofReal}(q(y))\,\ell(p,
y)$ of a probabilistic forecast `p : 𝒴 → ℝ` against `q : 𝒴 → ℝ`. -/
noncomputable def extExpectedScore [Fintype 𝒴] (ℓ : (𝒴 → ℝ) → 𝒴 → ℝ≥0∞) (p q : 𝒴 → ℝ) :
    ℝ≥0∞ :=
  ∑ y : 𝒴, ENNReal.ofReal (q y) * ℓ p y

/-- Definitional unfolding of `PaperLib.Statistics.extExpectedScore`. -/
lemma extExpectedScore_def [Fintype 𝒴] (ℓ : (𝒴 → ℝ) → 𝒴 → ℝ≥0∞) (p q : 𝒴 → ℝ) :
    extExpectedScore ℓ p q = ∑ y : 𝒴, ENNReal.ofReal (q y) * ℓ p y := by
  rfl

/-- Evaluating `PaperLib.Statistics.extExpectedScore` against a one-hot point mass `onehot y`
recovers `ℓ p y`. -/
@[simp, grind =]
lemma extExpectedScore_onehot_right [Fintype 𝒴] (ℓ : (𝒴 → ℝ) → 𝒴 → ℝ≥0∞) (p : 𝒴 → ℝ) (y : 𝒴) :
    extExpectedScore ℓ p (PaperLib.ProbabilityTheory.onehot y) = ℓ p y := by
  rw [extExpectedScore_def, Finset.sum_eq_single y]
  · simp
  · intro z _ hz
    rw [PaperLib.ProbabilityTheory.onehot_apply_ne hz, ENNReal.ofReal_zero, zero_mul]
  · intro hy
    exact absurd (Finset.mem_univ y) hy

/-- Extended `[0, ∞]`-valued generalized entropy `extExpectedScore ℓ q q`. -/
noncomputable def extGeneralizedEntropy [Fintype 𝒴] (ℓ : (𝒴 → ℝ) → 𝒴 → ℝ≥0∞) (q : 𝒴 → ℝ) :
    ℝ≥0∞ :=
  extExpectedScore ℓ q q

/-- Definitional unfolding of `PaperLib.Statistics.extGeneralizedEntropy`. -/
lemma extGeneralizedEntropy_def [Fintype 𝒴] (ℓ : (𝒴 → ℝ) → 𝒴 → ℝ≥0∞) (q : 𝒴 → ℝ) :
    extGeneralizedEntropy ℓ q = extExpectedScore ℓ q q := by
  rfl

/-- Extended generalized entropy at a one-hot point mass `onehot y` equals `ℓ (onehot y) y`. -/
lemma extGeneralizedEntropy_onehot [Fintype 𝒴] (ℓ : (𝒴 → ℝ) → 𝒴 → ℝ≥0∞) (y : 𝒴) :
    extGeneralizedEntropy ℓ (PaperLib.ProbabilityTheory.onehot y) =
      ℓ (PaperLib.ProbabilityTheory.onehot y) y :=
  extExpectedScore_onehot_right ℓ (PaperLib.ProbabilityTheory.onehot y) y

/-- An extended `[0, ∞]`-valued loss `ℓ : (𝒴 → ℝ) → 𝒴 → ℝ≥0∞` is **proper** on the probability
simplex if `extGeneralizedEntropy ℓ q ≤ extExpectedScore ℓ p q` for all `IsProbDist p`, `q`. -/
def IsProperExtLoss [Fintype 𝒴] (ℓ : (𝒴 → ℝ) → 𝒴 → ℝ≥0∞) : Prop :=
  ∀ p q, ProbabilityTheory.IsProbDist p → ProbabilityTheory.IsProbDist q →
    extGeneralizedEntropy ℓ q ≤ extExpectedScore ℓ p q

/-- Definitional unfolding of `PaperLib.Statistics.IsProperExtLoss`. -/
lemma isProperExtLoss_def [Fintype 𝒴] (ℓ : (𝒴 → ℝ) → 𝒴 → ℝ≥0∞) :
    IsProperExtLoss ℓ =
      (∀ p q, ProbabilityTheory.IsProbDist p → ProbabilityTheory.IsProbDist q →
        extGeneralizedEntropy ℓ q ≤ extExpectedScore ℓ p q) := by
  rfl

/-- Characterization of `PaperLib.Statistics.IsProperExtLoss`. -/
lemma isProperExtLoss_iff [Fintype 𝒴] (ℓ : (𝒴 → ℝ) → 𝒴 → ℝ≥0∞) :
    IsProperExtLoss ℓ ↔
      ∀ p q, ProbabilityTheory.IsProbDist p → ProbabilityTheory.IsProbDist q →
        extGeneralizedEntropy ℓ q ≤ extExpectedScore ℓ p q :=
  Iff.rfl

/-- Lower bound `extGeneralizedEntropy ℓ q ≤ extExpectedScore ℓ p q` for any extended proper loss.
-/
lemma IsProperExtLoss.le_extExpectedScore [Fintype 𝒴] {ℓ : (𝒴 → ℝ) → 𝒴 → ℝ≥0∞}
    (hℓ : IsProperExtLoss ℓ) {p q : 𝒴 → ℝ}
    (hp : ProbabilityTheory.IsProbDist p) (hq : ProbabilityTheory.IsProbDist q) :
    extGeneralizedEntropy ℓ q ≤ extExpectedScore ℓ p q :=
  hℓ p q hp hq

/-- An extended `[0, ∞]`-valued loss `ℓ : (𝒴 → ℝ) → 𝒴 → ℝ≥0∞` is **guarded strictly proper** on
the probability simplex if it is proper and whenever `extGeneralizedEntropy ℓ q ≠ ⊤`, equality
`extExpectedScore ℓ p q = extGeneralizedEntropy ℓ q` forces `p = q`.

Because `extGeneralizedEntropy ℓ q ≠ ⊤` appears as an implication antecedent rather than a
regularity requirement, degenerate losses with `extGeneralizedEntropy ℓ q = ⊤` (such as the
constant-`⊤` loss) satisfy this predicate vacuously. For the canonical Gneiting–Raftery notion
that excludes such degeneracies, use `PaperLib.Statistics.IsRegularStrictlyProperExtLoss`. -/
def IsStrictlyProperExtLoss [Fintype 𝒴] (ℓ : (𝒴 → ℝ) → 𝒴 → ℝ≥0∞) : Prop :=
  IsProperExtLoss ℓ ∧
    ∀ p q, ProbabilityTheory.IsProbDist p → ProbabilityTheory.IsProbDist q →
      extGeneralizedEntropy ℓ q ≠ ⊤ →
      extExpectedScore ℓ p q = extGeneralizedEntropy ℓ q → p = q

/-- Definitional unfolding of `PaperLib.Statistics.IsStrictlyProperExtLoss`. -/
lemma isStrictlyProperExtLoss_def [Fintype 𝒴] (ℓ : (𝒴 → ℝ) → 𝒴 → ℝ≥0∞) :
    IsStrictlyProperExtLoss ℓ =
      (IsProperExtLoss ℓ ∧
        ∀ p q, ProbabilityTheory.IsProbDist p → ProbabilityTheory.IsProbDist q →
          extGeneralizedEntropy ℓ q ≠ ⊤ →
          extExpectedScore ℓ p q = extGeneralizedEntropy ℓ q → p = q) := by
  rfl

/-- Characterization of `PaperLib.Statistics.IsStrictlyProperExtLoss`. -/
lemma isStrictlyProperExtLoss_iff [Fintype 𝒴] (ℓ : (𝒴 → ℝ) → 𝒴 → ℝ≥0∞) :
    IsStrictlyProperExtLoss ℓ ↔
      IsProperExtLoss ℓ ∧
        ∀ p q, ProbabilityTheory.IsProbDist p → ProbabilityTheory.IsProbDist q →
          extGeneralizedEntropy ℓ q ≠ ⊤ →
          extExpectedScore ℓ p q = extGeneralizedEntropy ℓ q → p = q :=
  Iff.rfl

/-- Every guarded strictly proper extended loss is proper. -/
lemma IsStrictlyProperExtLoss.isProperExtLoss [Fintype 𝒴] {ℓ : (𝒴 → ℝ) → 𝒴 → ℝ≥0∞}
    (hℓ : IsStrictlyProperExtLoss ℓ) : IsProperExtLoss ℓ :=
  hℓ.1

/-- Strict properness inequality for guarded extended losses: whenever
`extGeneralizedEntropy ℓ q ≠ ⊤` and `p ≠ q` in the probability simplex,
`extGeneralizedEntropy ℓ q < extExpectedScore ℓ p q`. -/
lemma IsStrictlyProperExtLoss.lt_extExpectedScore_of_ne [Fintype 𝒴] {ℓ : (𝒴 → ℝ) → 𝒴 → ℝ≥0∞}
    (hℓ : IsStrictlyProperExtLoss ℓ) {p q : 𝒴 → ℝ}
    (hp : ProbabilityTheory.IsProbDist p) (hq : ProbabilityTheory.IsProbDist q)
    (hfin : extGeneralizedEntropy ℓ q ≠ ⊤) (hne : p ≠ q) :
    extGeneralizedEntropy ℓ q < extExpectedScore ℓ p q :=
  lt_of_le_of_ne (hℓ.isProperExtLoss.le_extExpectedScore hp hq) fun heq ↦
    hne (hℓ.2 p q hp hq hfin heq.symm)

/-- An extended `[0, ∞]`-valued loss `ℓ : (𝒴 → ℝ) → 𝒴 → ℝ≥0∞` is **regular strictly proper** on
the probability simplex if it is proper, has finite extended generalized entropy
`extGeneralizedEntropy ℓ q ≠ ⊤` at every `IsProbDist q` (ruling out degenerate losses such as
the constant-`⊤` loss), and has truth-telling `p = q` as the unique minimizer of
`extExpectedScore ℓ · q`. -/
def IsRegularStrictlyProperExtLoss [Fintype 𝒴] (ℓ : (𝒴 → ℝ) → 𝒴 → ℝ≥0∞) : Prop :=
  IsProperExtLoss ℓ ∧
    (∀ q, ProbabilityTheory.IsProbDist q → extGeneralizedEntropy ℓ q ≠ ⊤) ∧
    ∀ p q, ProbabilityTheory.IsProbDist p → ProbabilityTheory.IsProbDist q →
      extExpectedScore ℓ p q = extGeneralizedEntropy ℓ q → p = q

/-- Every regular strictly proper extended loss is proper. -/
lemma IsRegularStrictlyProperExtLoss.isProperExtLoss [Fintype 𝒴] {ℓ : (𝒴 → ℝ) → 𝒴 → ℝ≥0∞}
    (hℓ : IsRegularStrictlyProperExtLoss ℓ) : IsProperExtLoss ℓ :=
  hℓ.1

/-- Every regular strictly proper extended loss has finite extended generalized entropy on the
probability simplex. -/
lemma IsRegularStrictlyProperExtLoss.extGeneralizedEntropy_ne_top [Fintype 𝒴]
    {ℓ : (𝒴 → ℝ) → 𝒴 → ℝ≥0∞} (hℓ : IsRegularStrictlyProperExtLoss ℓ) {q : 𝒴 → ℝ}
    (hq : ProbabilityTheory.IsProbDist q) :
    extGeneralizedEntropy ℓ q ≠ ⊤ :=
  hℓ.2.1 q hq

/-- Every regular strictly proper extended loss satisfies the guarded
`PaperLib.Statistics.IsStrictlyProperExtLoss` predicate. -/
lemma IsRegularStrictlyProperExtLoss.isStrictlyProperExtLoss [Fintype 𝒴]
    {ℓ : (𝒴 → ℝ) → 𝒴 → ℝ≥0∞} (hℓ : IsRegularStrictlyProperExtLoss ℓ) :
    IsStrictlyProperExtLoss ℓ :=
  ⟨hℓ.1, fun p q hp hq _ heq ↦ hℓ.2.2 p q hp hq heq⟩

/-- Strict properness inequality for regular extended losses: for any distinct `p ≠ q` in the
probability simplex, `extGeneralizedEntropy ℓ q < extExpectedScore ℓ p q`. -/
lemma IsRegularStrictlyProperExtLoss.lt_extExpectedScore_of_ne [Fintype 𝒴]
    {ℓ : (𝒴 → ℝ) → 𝒴 → ℝ≥0∞} (hℓ : IsRegularStrictlyProperExtLoss ℓ) {p q : 𝒴 → ℝ}
    (hp : ProbabilityTheory.IsProbDist p) (hq : ProbabilityTheory.IsProbDist q)
    (hne : p ≠ q) :
    extGeneralizedEntropy ℓ q < extExpectedScore ℓ p q :=
  lt_of_le_of_ne (hℓ.isProperExtLoss.le_extExpectedScore hp hq) fun heq ↦
    hne (hℓ.2.2 p q hp hq heq.symm)

/-- On any nonempty finite outcome space, the constant-`⊤` extended loss fails
`PaperLib.Statistics.IsRegularStrictlyProperExtLoss` (whereas it satisfies the antecedent-guarded
`PaperLib.Statistics.IsStrictlyProperExtLoss` vacuously). -/
lemma not_isRegularStrictlyProperExtLoss_const_top [Fintype 𝒴] [Nonempty 𝒴] :
    ¬ IsRegularStrictlyProperExtLoss (fun (_ : 𝒴 → ℝ) (_ : 𝒴) ↦ (⊤ : ℝ≥0∞)) := by
  intro hreg
  obtain ⟨y⟩ := ‹Nonempty 𝒴›
  have hfin := hreg.extGeneralizedEntropy_ne_top (PaperLib.ProbabilityTheory.isProbDist_onehot y)
  rw [extGeneralizedEntropy_onehot] at hfin
  exact hfin rfl

end ExtendedProperScoring

/-! ### Canonical Instantiations: Multiclass Brier, Binary Brier, and Log-Loss -/

section MulticlassBrier

variable {𝒴 : Type*}

/-- Multiclass Brier (quadratic) loss $\frac{1}{2}\sum_{j \in \mathcal{Y}} (p(j) -
\mathrm{onehot}(y)(j))^2$ on a finite outcome space `𝒴`. -/
noncomputable def multiclassBrierLoss [Fintype 𝒴] (p : 𝒴 → ℝ) (y : 𝒴) : ℝ :=
  (1 / 2 : ℝ) * ∑ j : 𝒴, (p j - PaperLib.ProbabilityTheory.onehot y j) ^ 2

/-- Definitional unfolding of `PaperLib.Statistics.multiclassBrierLoss`. -/
lemma multiclassBrierLoss_def [Fintype 𝒴] (p : 𝒴 → ℝ) (y : 𝒴) :
    multiclassBrierLoss p y =
      (1 / 2 : ℝ) * ∑ j : 𝒴, (p j - PaperLib.ProbabilityTheory.onehot y j) ^ 2 := by
  rfl

/-- Nonnegativity of `PaperLib.Statistics.multiclassBrierLoss`. -/
lemma multiclassBrierLoss_nonneg [Fintype 𝒴] (p : 𝒴 → ℝ) (y : 𝒴) :
    0 ≤ multiclassBrierLoss p y := by
  rw [multiclassBrierLoss_def]
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Unit upper bound `multiclassBrierLoss p y ≤ 1` for every probability distribution
`p : 𝒴 → ℝ`. -/
lemma multiclassBrierLoss_le_one [Fintype 𝒴] {p : 𝒴 → ℝ}
    (hp : ProbabilityTheory.IsProbDist p) (y : 𝒴) :
    multiclassBrierLoss p y ≤ 1 := by
  classical
  have hsq_le : ∀ j : 𝒴, p j ^ 2 ≤ p j := fun j ↦ by
    nlinarith [hp.nonneg j, hp.le_one j]
  have hsum_sq_le : ∑ j : 𝒴, p j ^ 2 ≤ 1 :=
    (Finset.sum_le_sum fun j _ ↦ hsq_le j).trans_eq hp.sum_eq_one
  have h_expand :
      ∑ j : 𝒴, (p j - PaperLib.ProbabilityTheory.onehot y j) ^ 2 =
        (∑ j : 𝒴, p j ^ 2) - 2 * p y + 1 := by
    have hpt :
        ∀ j : 𝒴,
          (p j - PaperLib.ProbabilityTheory.onehot y j) ^ 2 =
            p j ^ 2 - 2 * p j * PaperLib.ProbabilityTheory.onehot y j +
              PaperLib.ProbabilityTheory.onehot y j ^ 2 := fun j ↦ by ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hcross : ∑ j : 𝒴, 2 * p j * PaperLib.ProbabilityTheory.onehot y j = 2 * p y := by
      rw [Finset.sum_eq_single y]
      · simp
      · intro j _ hj
        rw [PaperLib.ProbabilityTheory.onehot_apply_ne hj, mul_zero]
      · intro hy
        exact absurd (Finset.mem_univ y) hy
    have honesq : ∑ j : 𝒴, PaperLib.ProbabilityTheory.onehot y j ^ 2 = 1 := by
      rw [Finset.sum_eq_single y]
      · simp
      · intro j _ hj
        rw [PaperLib.ProbabilityTheory.onehot_apply_ne hj, zero_pow two_ne_zero]
      · intro hy
        exact absurd (Finset.mem_univ y) hy
    rw [hcross, honesq]
  rw [multiclassBrierLoss_def, h_expand]
  linarith [hp.nonneg y]

/-- Continuity of `p ↦ multiclassBrierLoss p y` on `𝒴 → ℝ`. -/
lemma continuous_multiclassBrierLoss [Fintype 𝒴] (y : 𝒴) :
    Continuous (fun p : 𝒴 → ℝ ↦ multiclassBrierLoss p y) := by
  simp only [multiclassBrierLoss_def]
  exact continuous_const.mul
    (continuous_finsetSum _ fun j _ ↦ ((continuous_apply j).sub continuous_const).pow 2)

/-- Measurability of `p ↦ multiclassBrierLoss p y` with respect to the Borel σ-algebra on
`𝒴 → ℝ`. -/
lemma measurable_multiclassBrierLoss [Fintype 𝒴] (y : 𝒴) :
    Measurable (fun p : 𝒴 → ℝ ↦ multiclassBrierLoss p y) :=
  (continuous_multiclassBrierLoss y).measurable

/-- Closed-form expected multiclass Brier score whenever `∑ y, q y = 1`:
`expectedScore multiclassBrierLoss p q =`
`(1 / 2) * ∑ j, (p j - q j)^2 + (1 / 2) * (1 - ∑ j, q j^2)`. -/
theorem expectedScore_multiclassBrierLoss [Fintype 𝒴] {q : 𝒴 → ℝ}
    (hq : ∑ y : 𝒴, q y = 1) (p : 𝒴 → ℝ) :
    expectedScore multiclassBrierLoss p q =
      (1 / 2 : ℝ) * ∑ j : 𝒴, (p j - q j) ^ 2 + (1 / 2 : ℝ) * (1 - ∑ j : 𝒴, q j ^ 2) := by
  classical
  have hexp :
      ∑ y : 𝒴, q y * ∑ j : 𝒴, (p j - PaperLib.ProbabilityTheory.onehot y j) ^ 2 =
        ∑ j : 𝒴, (p j ^ 2 - 2 * p j * q j + q j) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hpt :
        ∀ y : 𝒴,
          q y * (p j - PaperLib.ProbabilityTheory.onehot y j) ^ 2 =
            q y * p j ^ 2 - 2 * p j * (q y * PaperLib.ProbabilityTheory.onehot y j) +
              q y * PaperLib.ProbabilityTheory.onehot y j ^ 2 := fun y ↦ by ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, hq, one_mul,
      ← Finset.mul_sum]
    have hcross : ∑ y : 𝒴, q y * PaperLib.ProbabilityTheory.onehot y j = q j := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro y _ hy
        rw [PaperLib.ProbabilityTheory.onehot_apply_ne (Ne.symm hy), mul_zero]
      · intro hj
        exact absurd (Finset.mem_univ j) hj
    have honesq : ∑ y : 𝒴, q y * PaperLib.ProbabilityTheory.onehot y j ^ 2 = q j := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro y _ hy
        rw [PaperLib.ProbabilityTheory.onehot_apply_ne (Ne.symm hy),
          zero_pow two_ne_zero, mul_zero]
      · intro hj
        exact absurd (Finset.mem_univ j) hj
    rw [hcross, honesq]
  have hrhs :
      ∑ j : 𝒴, (p j ^ 2 - 2 * p j * q j + q j) =
        ∑ j : 𝒴, (p j - q j) ^ 2 + (1 - ∑ j : 𝒴, q j ^ 2) := by
    have hpt :
        ∀ j : 𝒴,
          p j ^ 2 - 2 * p j * q j + q j = (p j - q j) ^ 2 + q j - q j ^ 2 := fun j ↦ by ring
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, hq]
    ring
  rw [expectedScore_def]
  simp_rw [multiclassBrierLoss_def, ← mul_assoc, mul_comm (q _) (1 / 2 : ℝ), mul_assoc,
    ← Finset.mul_sum]
  rw [hexp, hrhs, mul_add]

/-- Closed-form generalized entropy of `PaperLib.Statistics.multiclassBrierLoss`:
`(1 / 2) * (1 - ∑ j, q j ^ 2)` whenever `∑ y, q y = 1`. -/
theorem generalizedEntropy_multiclassBrierLoss [Fintype 𝒴] {q : 𝒴 → ℝ}
    (hq : ∑ y : 𝒴, q y = 1) :
    generalizedEntropy multiclassBrierLoss q = (1 / 2 : ℝ) * (1 - ∑ j : 𝒴, q j ^ 2) := by
  rw [generalizedEntropy_def, expectedScore_multiclassBrierLoss hq q]
  simp

/-- Closed-form Bregman score divergence of `PaperLib.Statistics.multiclassBrierLoss`:
`(1 / 2) * ∑ j, (p j - q j) ^ 2` whenever `∑ y, q y = 1`. -/
theorem scoreDivergence_multiclassBrierLoss [Fintype 𝒴] {q : 𝒴 → ℝ}
    (hq : ∑ y : 𝒴, q y = 1) (p : 𝒴 → ℝ) :
    scoreDivergence multiclassBrierLoss p q = (1 / 2 : ℝ) * ∑ j : 𝒴, (p j - q j) ^ 2 := by
  rw [scoreDivergence_def, expectedScore_multiclassBrierLoss hq p,
    generalizedEntropy_multiclassBrierLoss hq, add_sub_cancel_right]

/-- `PaperLib.Statistics.multiclassBrierLoss` is strictly proper on the probability simplex of any
finite outcome type `𝒴`. -/
theorem isStrictlyProperLoss_multiclassBrierLoss [Fintype 𝒴] :
    IsStrictlyProperLoss (multiclassBrierLoss (𝒴 := 𝒴)) := by
  rw [isStrictlyProperLoss_iff, isProperLoss_iff_scoreDivergence_nonneg]
  refine ⟨fun p q _ hq ↦ ?_, fun p q _ hq heq ↦ ?_⟩
  · rw [scoreDivergence_multiclassBrierLoss hq.sum_eq_one p]
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  · have hdiv0 : scoreDivergence multiclassBrierLoss p q = 0 := sub_eq_zero.mpr heq
    rw [scoreDivergence_multiclassBrierLoss hq.sum_eq_one p, mul_eq_zero] at hdiv0
    have hsum0 : ∑ j : 𝒴, (p j - q j) ^ 2 = 0 := hdiv0.resolve_left (by norm_num)
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)] at hsum0
    ext j
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (hsum0 j (Finset.mem_univ j)))

/-- Binary Brier loss $(p - \mathbf{1}\{y = 1\})^2$ for a predicted success probability `p : ℝ`
and binary outcome `y : Fin 2`. -/
def binaryBrierLoss (p : ℝ) (y : Fin 2) : ℝ :=
  (p - if y = 1 then 1 else 0) ^ 2

/-- Definitional unfolding of `PaperLib.Statistics.binaryBrierLoss`. -/
lemma binaryBrierLoss_def (p : ℝ) (y : Fin 2) :
    binaryBrierLoss p y = (p - if y = 1 then 1 else 0) ^ 2 := by
  rfl

/-- At outcome `0 : Fin 2`, `PaperLib.Statistics.binaryBrierLoss p 0 = p ^ 2`. -/
@[simp, grind =]
lemma binaryBrierLoss_zero (p : ℝ) : binaryBrierLoss p 0 = p ^ 2 := by
  simp [binaryBrierLoss_def]

/-- At outcome `1 : Fin 2`, `PaperLib.Statistics.binaryBrierLoss p 1 = (p - 1) ^ 2`. -/
@[simp, grind =]
lemma binaryBrierLoss_one (p : ℝ) : binaryBrierLoss p 1 = (p - 1) ^ 2 := by
  simp [binaryBrierLoss_def]

/-- Exact identification of `multiclassBrierLoss (unitBinaryDist p) y` with `binaryBrierLoss p y`.
-/
lemma multiclassBrierLoss_unitBinaryDist_eq_binaryBrierLoss (p : ℝ) (y : Fin 2) :
    multiclassBrierLoss (PaperLib.ProbabilityTheory.unitBinaryDist p) y = binaryBrierLoss p y := by
  rw [multiclassBrierLoss_def, Fin.sum_univ_two]
  fin_cases y <;> simp <;> ring

/-- Exact bridge from expected multiclass Brier loss on `unitBinaryDist` to
`Statistics.expectedBinaryBrier`. -/
theorem expectedScore_multiclassBrierLoss_unitBinaryDist (p q : ℝ) :
    expectedScore multiclassBrierLoss
      (PaperLib.ProbabilityTheory.unitBinaryDist p)
      (PaperLib.ProbabilityTheory.unitBinaryDist q) =
      expectedBinaryBrier q p := by
  rw [expectedScore_def, Fin.sum_univ_two,
    multiclassBrierLoss_unitBinaryDist_eq_binaryBrierLoss,
    multiclassBrierLoss_unitBinaryDist_eq_binaryBrierLoss, expectedBinaryBrier_def]
  simp only [PaperLib.ProbabilityTheory.unitBinaryDist_zero,
    PaperLib.ProbabilityTheory.unitBinaryDist_one,
    binaryBrierLoss_zero, binaryBrierLoss_one]
  ring

/-- Binary score divergence of `multiclassBrierLoss` under `unitBinaryDist` equals `(p - q) ^ 2`.
-/
theorem scoreDivergence_multiclassBrierLoss_unitBinaryDist (p q : ℝ) :
    scoreDivergence multiclassBrierLoss
      (PaperLib.ProbabilityTheory.unitBinaryDist p)
      (PaperLib.ProbabilityTheory.unitBinaryDist q) =
      (p - q) ^ 2 := by
  rw [scoreDivergence_def, generalizedEntropy_def,
    expectedScore_multiclassBrierLoss_unitBinaryDist,
    expectedScore_multiclassBrierLoss_unitBinaryDist,
    expectedBinaryBrier_eq_add_sq, expectedBinaryBrier_self]
  ring

/-- Binary generalized entropy of `multiclassBrierLoss` under `unitBinaryDist q` equals the
Bernoulli variance `q * (1 - q)`. -/
theorem generalizedEntropy_multiclassBrierLoss_unitBinaryDist (q : ℝ) :
    generalizedEntropy multiclassBrierLoss (PaperLib.ProbabilityTheory.unitBinaryDist q) =
      q * (1 - q) := by
  rw [generalizedEntropy_def, expectedScore_multiclassBrierLoss_unitBinaryDist,
    expectedBinaryBrier_self]

end MulticlassBrier

section LogLoss

variable {𝒴 : Type*}

/-- Extended `[0, ∞]`-valued logarithmic loss `(-ENNReal.log (ENNReal.ofReal (p y))).toENNReal`,
returning `⊤` when `p y ≤ 0` and `ENNReal.ofReal (-Real.log (p y))` when `0 < p y`. -/
noncomputable def extLogLoss (p : 𝒴 → ℝ) (y : 𝒴) : ℝ≥0∞ :=
  (-ENNReal.log (ENNReal.ofReal (p y))).toENNReal

/-- Definitional unfolding of `PaperLib.Statistics.extLogLoss`. -/
lemma extLogLoss_def (p : 𝒴 → ℝ) (y : 𝒴) :
    extLogLoss p y = (-ENNReal.log (ENNReal.ofReal (p y))).toENNReal := by
  rfl

/-- Extended expected log-loss equals `InformationTheory.pmfCrossEntropy` of the associated PMFs.
-/
theorem extExpectedScore_extLogLoss_eq_pmfCrossEntropy [Fintype 𝒴] {p q : 𝒴 → ℝ}
    (hp : ProbabilityTheory.IsProbDist p) (hq : ProbabilityTheory.IsProbDist q) :
    extExpectedScore extLogLoss p q =
      InformationTheory.pmfCrossEntropy hq.toPMF hp.toPMF := by
  rw [extExpectedScore_def, InformationTheory.pmfCrossEntropy_def, tsum_fintype]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [hq.toPMF_apply, hp.toPMF_apply, extLogLoss_def]

/-- Extended generalized entropy of `extLogLoss` equals `InformationTheory.pmfShannonEntropy`. -/
theorem extGeneralizedEntropy_extLogLoss_eq_pmfShannonEntropy [Fintype 𝒴] {q : 𝒴 → ℝ}
    (hq : ProbabilityTheory.IsProbDist q) :
    extGeneralizedEntropy extLogLoss q =
      InformationTheory.pmfShannonEntropy hq.toPMF := by
  rw [extGeneralizedEntropy_def, extExpectedScore_extLogLoss_eq_pmfCrossEntropy hq hq,
    InformationTheory.pmfCrossEntropy_self]

/-- Extended generalized entropy of `extLogLoss` equals
`ENNReal.ofReal (pmfShannonEntropyReal hq.toPMF)`. -/
theorem extGeneralizedEntropy_extLogLoss_eq_ofReal_pmfShannonEntropyReal [Fintype 𝒴]
    {q : 𝒴 → ℝ} (hq : ProbabilityTheory.IsProbDist q) :
    extGeneralizedEntropy extLogLoss q =
      ENNReal.ofReal (InformationTheory.pmfShannonEntropyReal hq.toPMF) := by
  rw [extGeneralizedEntropy_extLogLoss_eq_pmfShannonEntropy hq,
    InformationTheory.pmfShannonEntropy_eq_ofReal_pmfShannonEntropyReal]

/-- On any finite type `𝒴`, the extended generalized entropy of `extLogLoss` at any probability
distribution is finite (`≠ ⊤`). -/
theorem extGeneralizedEntropy_extLogLoss_ne_top [Fintype 𝒴] {q : 𝒴 → ℝ}
    (hq : ProbabilityTheory.IsProbDist q) :
    extGeneralizedEntropy extLogLoss q ≠ ⊤ := by
  rw [extGeneralizedEntropy_extLogLoss_eq_ofReal_pmfShannonEntropyReal hq]
  exact ENNReal.ofReal_ne_top

/-- Kullback–Leibler decomposition of extended expected log-loss on a finite measurable singleton
space: `extExpectedScore extLogLoss p q = extGeneralizedEntropy extLogLoss q + klDiv`. -/
theorem extExpectedScore_extLogLoss_eq_add_klDiv [Fintype 𝒴] [MeasurableSpace 𝒴]
    [MeasurableSingletonClass 𝒴] {p q : 𝒴 → ℝ}
    (hp : ProbabilityTheory.IsProbDist p) (hq : ProbabilityTheory.IsProbDist q) :
    extExpectedScore extLogLoss p q =
      extGeneralizedEntropy extLogLoss q +
        InformationTheory.klDiv hq.toPMF.toMeasure hp.toPMF.toMeasure := by
  rw [extExpectedScore_extLogLoss_eq_pmfCrossEntropy hp hq,
    extGeneralizedEntropy_extLogLoss_eq_pmfShannonEntropy hq,
    InformationTheory.pmfCrossEntropy_eq_pmfShannonEntropy_add_klDiv]

/-- Extended logarithmic loss `PaperLib.Statistics.extLogLoss` is regular strictly proper on the
probability simplex of any finite outcome type `𝒴`. -/
theorem isRegularStrictlyProperExtLoss_extLogLoss [Fintype 𝒴] :
    IsRegularStrictlyProperExtLoss (extLogLoss (𝒴 := 𝒴)) := by
  refine ⟨fun p q hp hq ↦ ?_, fun q hq ↦ extGeneralizedEntropy_extLogLoss_ne_top hq,
    fun p q hp hq heq ↦ ?_⟩
  · rw [extGeneralizedEntropy_extLogLoss_eq_pmfShannonEntropy hq,
      extExpectedScore_extLogLoss_eq_pmfCrossEntropy hp hq]
    exact InformationTheory.pmfShannonEntropy_le_pmfCrossEntropy hq.toPMF hp.toPMF
  · rw [extExpectedScore_extLogLoss_eq_pmfCrossEntropy hp hq,
      extGeneralizedEntropy_extLogLoss_eq_pmfShannonEntropy hq] at heq
    have hfin : InformationTheory.pmfShannonEntropy hq.toPMF ≠ ⊤ := by
      rw [← extGeneralizedEntropy_extLogLoss_eq_pmfShannonEntropy hq]
      exact extGeneralizedEntropy_extLogLoss_ne_top hq
    have hpmf := (InformationTheory.pmfCrossEntropy_eq_pmfShannonEntropy_iff hfin).mp heq
    have hprob := congrArg PMF.toProbDist hpmf
    simpa only [hq.toProbDist_toPMF, hp.toProbDist_toPMF] using hprob.symm

/-- Extended logarithmic loss `PaperLib.Statistics.extLogLoss` satisfies the guarded
`PaperLib.Statistics.IsStrictlyProperExtLoss` predicate on any finite outcome type `𝒴`. -/
theorem isStrictlyProperExtLoss_extLogLoss [Fintype 𝒴] :
    IsStrictlyProperExtLoss (extLogLoss (𝒴 := 𝒴)) :=
  isRegularStrictlyProperExtLoss_extLogLoss.isStrictlyProperExtLoss

/-- Real-valued logarithmic loss `-Real.log (p y)` (returning `0` at `p y = 0` via Mathlib's
totalized `Real.log`). -/
noncomputable def realLogLoss (p : 𝒴 → ℝ) (y : 𝒴) : ℝ :=
  -Real.log (p y)

/-- Definitional unfolding of `PaperLib.Statistics.realLogLoss`. -/
lemma realLogLoss_def (p : 𝒴 → ℝ) (y : 𝒴) :
    realLogLoss p y = -Real.log (p y) := by
  rfl

/-- Generalized entropy of `realLogLoss` at a probability distribution `q` equals
`InformationTheory.pmfShannonEntropyReal hq.toPMF`. -/
theorem generalizedEntropy_realLogLoss_eq_pmfShannonEntropyReal [Fintype 𝒴] {q : 𝒴 → ℝ}
    (hq : ProbabilityTheory.IsProbDist q) :
    generalizedEntropy realLogLoss q =
      InformationTheory.pmfShannonEntropyReal hq.toPMF := by
  rw [generalizedEntropy_def, expectedScore_def, InformationTheory.pmfShannonEntropyReal_def]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [hq.toReal_toPMF_apply y, realLogLoss_def, Real.negMulLog]
  ring

private lemma expectedScore_realLogLoss_nonneg [Fintype 𝒴] {p q : 𝒴 → ℝ}
    (hp : ProbabilityTheory.IsProbDist p) (hq : ProbabilityTheory.IsProbDist q) :
    0 ≤ expectedScore realLogLoss p q := by
  rw [expectedScore_def]
  refine Finset.sum_nonneg fun y _ ↦ ?_
  rw [realLogLoss_def]
  have hlog : Real.log (p y) ≤ 0 := Real.log_nonpos (hp.nonneg y) (hp.le_one y)
  nlinarith [hq.nonneg y]

private lemma ofReal_expectedScore_realLogLoss_eq_pmfCrossEntropy [Fintype 𝒴] {p q : 𝒴 → ℝ}
    (hp : ProbabilityTheory.IsProbDist p) (hq : ProbabilityTheory.IsProbDist q)
    (hsupp : ∀ y, q y ≠ 0 → p y ≠ 0) :
    ENNReal.ofReal (expectedScore realLogLoss p q) =
      InformationTheory.pmfCrossEntropy hq.toPMF hp.toPMF := by
  have hsub : hq.toPMF.support ⊆ hp.toPMF.support := by
    intro y hy
    rw [PMF.mem_support_iff] at hy ⊢
    rw [hq.toPMF_apply] at hy
    rw [hp.toPMF_apply]
    have hqy : q y ≠ 0 := fun h0 ↦ hy (by simp [h0])
    have hpy_pos : 0 < p y := lt_of_le_of_ne (hp.nonneg y) (Ne.symm (hsupp y hqy))
    exact ne_of_gt (ENNReal.ofReal_pos.mpr hpy_pos)
  rw [InformationTheory.pmfCrossEntropy_fintype hsub, expectedScore_def]
  congr 1
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [hq.toReal_toPMF_apply y, hp.toReal_toPMF_apply y, realLogLoss_def]
  ring

/-- On a finite measurable singleton space, whenever `q` is supported within the support of `p`,
the real expected log-loss decomposes as `generalizedEntropy realLogLoss q + (klDiv ...).toReal`.
-/
theorem expectedScore_realLogLoss_eq_add_toReal_klDiv [Fintype 𝒴] [MeasurableSpace 𝒴]
    [MeasurableSingletonClass 𝒴] {p q : 𝒴 → ℝ}
    (hp : ProbabilityTheory.IsProbDist p) (hq : ProbabilityTheory.IsProbDist q)
    (hsupp : ∀ y, q y ≠ 0 → p y ≠ 0) :
    expectedScore realLogLoss p q =
      generalizedEntropy realLogLoss q +
        (InformationTheory.klDiv hq.toPMF.toMeasure hp.toPMF.toMeasure).toReal := by
  have hcross := ofReal_expectedScore_realLogLoss_eq_pmfCrossEntropy hp hq hsupp
  have hdecomp :=
    InformationTheory.pmfCrossEntropy_eq_pmfShannonEntropy_add_klDiv hq.toPMF hp.toPMF
  rw [← hcross] at hdecomp
  have hcross_ne_top :
      InformationTheory.pmfShannonEntropy hq.toPMF +
          InformationTheory.klDiv hq.toPMF.toMeasure hp.toPMF.toMeasure ≠ ⊤ := by
    rw [← hdecomp]
    exact ENNReal.ofReal_ne_top
  have hsh_ne_top : InformationTheory.pmfShannonEntropy hq.toPMF ≠ ⊤ :=
    (ENNReal.add_ne_top.mp hcross_ne_top).1
  have hkl_ne_top : InformationTheory.klDiv hq.toPMF.toMeasure hp.toPMF.toMeasure ≠ ⊤ :=
    (ENNReal.add_ne_top.mp hcross_ne_top).2
  have htoReal := congrArg ENNReal.toReal hdecomp
  rw [ENNReal.toReal_ofReal (expectedScore_realLogLoss_nonneg hp hq),
    ENNReal.toReal_add hsh_ne_top hkl_ne_top,
    InformationTheory.toReal_pmfShannonEntropy,
    ← generalizedEntropy_realLogLoss_eq_pmfShannonEntropyReal hq] at htoReal
  exact htoReal

/-- On a finite measurable singleton space, whenever `q` is supported within the support of `p`,
the score divergence of `realLogLoss` equals
`(klDiv hq.toPMF.toMeasure hp.toPMF.toMeasure).toReal`. -/
theorem scoreDivergence_realLogLoss_eq_toReal_klDiv [Fintype 𝒴] [MeasurableSpace 𝒴]
    [MeasurableSingletonClass 𝒴] {p q : 𝒴 → ℝ}
    (hp : ProbabilityTheory.IsProbDist p) (hq : ProbabilityTheory.IsProbDist q)
    (hsupp : ∀ y, q y ≠ 0 → p y ≠ 0) :
    scoreDivergence realLogLoss p q =
      (InformationTheory.klDiv hq.toPMF.toMeasure hp.toPMF.toMeasure).toReal := by
  rw [scoreDivergence_def, expectedScore_realLogLoss_eq_add_toReal_klDiv hp hq hsupp,
    add_sub_cancel_left]

/-- Strict propriety of `PaperLib.Statistics.realLogLoss` restricted to the positive open
probability simplex `{p : 𝒴 → ℝ | ProbabilityTheory.IsProbDist p ∧ ∀ y, 0 < p y}`. -/
theorem isStrictlyProperLoss_realLogLoss_pos [Fintype 𝒴] :
    (∀ p ∈ {p : 𝒴 → ℝ | ProbabilityTheory.IsProbDist p ∧ ∀ y, 0 < p y},
      ∀ q ∈ {p : 𝒴 → ℝ | ProbabilityTheory.IsProbDist p ∧ ∀ y, 0 < p y},
        generalizedEntropy realLogLoss q ≤ expectedScore realLogLoss p q) ∧
    (∀ p ∈ {p : 𝒴 → ℝ | ProbabilityTheory.IsProbDist p ∧ ∀ y, 0 < p y},
      ∀ q ∈ {p : 𝒴 → ℝ | ProbabilityTheory.IsProbDist p ∧ ∀ y, 0 < p y},
        expectedScore realLogLoss p q = generalizedEntropy realLogLoss q → p = q) := by
  have hle :
      ∀ p q : 𝒴 → ℝ,
        ProbabilityTheory.IsProbDist p → (∀ y, 0 < p y) →
        ProbabilityTheory.IsProbDist q →
        generalizedEntropy realLogLoss q ≤ expectedScore realLogLoss p q := by
    intro p q hp hp_pos hq
    have hsupp : ∀ y, q y ≠ 0 → p y ≠ 0 := fun y _ ↦ (hp_pos y).ne'
    have hcross := ofReal_expectedScore_realLogLoss_eq_pmfCrossEntropy hp hq hsupp
    have hsh :
        ENNReal.ofReal (generalizedEntropy realLogLoss q) =
          InformationTheory.pmfShannonEntropy hq.toPMF := by
      rw [generalizedEntropy_realLogLoss_eq_pmfShannonEntropyReal hq,
        ← InformationTheory.pmfShannonEntropy_eq_ofReal_pmfShannonEntropyReal]
    rw [← ENNReal.ofReal_le_ofReal_iff (expectedScore_realLogLoss_nonneg hp hq), hsh, hcross]
    exact InformationTheory.pmfShannonEntropy_le_pmfCrossEntropy hq.toPMF hp.toPMF
  refine ⟨fun p ⟨hp, hp_pos⟩ q ⟨hq, _⟩ ↦ hle p q hp hp_pos hq,
    fun p ⟨hp, hp_pos⟩ q ⟨hq, _⟩ heq ↦ ?_⟩
  have hsupp : ∀ y, q y ≠ 0 → p y ≠ 0 := fun y _ ↦ (hp_pos y).ne'
  have hcross := ofReal_expectedScore_realLogLoss_eq_pmfCrossEntropy hp hq hsupp
  have hsh :
      ENNReal.ofReal (generalizedEntropy realLogLoss q) =
        InformationTheory.pmfShannonEntropy hq.toPMF := by
    rw [generalizedEntropy_realLogLoss_eq_pmfShannonEntropyReal hq,
      ← InformationTheory.pmfShannonEntropy_eq_ofReal_pmfShannonEntropyReal]
  have heq_enn :
      InformationTheory.pmfCrossEntropy hq.toPMF hp.toPMF =
        InformationTheory.pmfShannonEntropy hq.toPMF := by
    rw [← hcross, ← hsh, heq]
  have hfin : InformationTheory.pmfShannonEntropy hq.toPMF ≠ ⊤ := by
    rw [InformationTheory.pmfShannonEntropy_eq_ofReal_pmfShannonEntropyReal]
    exact ENNReal.ofReal_ne_top
  have hpmf := (InformationTheory.pmfCrossEntropy_eq_pmfShannonEntropy_iff hfin).mp heq_enn
  have hprob := congrArg PMF.toProbDist hpmf
  simpa only [hq.toProbDist_toPMF, hp.toProbDist_toPMF] using hprob.symm

end LogLoss

section Witnesses

/-- Counterexample showing that totalized `Real.log 0 = 0` prevents
`PaperLib.Statistics.realLogLoss` from being proper on the full probability simplex of `Fin 2`: at
`p = onehot 0` and `q = binaryPrior (1 / 2)`,
`expectedScore realLogLoss p q = 0 < Real.log 2 = generalizedEntropy`. -/
theorem not_isProperLoss_realLogLoss_fin_two :
    ¬ IsProperLoss (realLogLoss (𝒴 := Fin 2)) := by
  intro hproper
  let p : Fin 2 → ℝ := PaperLib.ProbabilityTheory.onehot 0
  let q : Fin 2 → ℝ := ProbabilityTheory.binaryPrior (1 / 2)
  have hp : ProbabilityTheory.IsProbDist p := PaperLib.ProbabilityTheory.isProbDist_onehot 0
  have hq : ProbabilityTheory.IsProbDist q :=
    ProbabilityTheory.isProbDist_binaryPrior (by norm_num) (by norm_num)
  have hle := hproper p q hp hq
  have hexp : expectedScore realLogLoss p q = 0 := by
    rw [expectedScore_def, Fin.sum_univ_two]
    simp [p, q, realLogLoss_def]
  have hgen : generalizedEntropy realLogLoss q = Real.log 2 := by
    rw [generalizedEntropy_def, expectedScore_def, Fin.sum_univ_two]
    simp only [q, ProbabilityTheory.binaryPrior_zero, ProbabilityTheory.binaryPrior_one,
      realLogLoss_def]
    have hhalf : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rw [hhalf, Real.log_div one_ne_zero two_ne_zero, Real.log_one]
    ring
  rw [hexp, hgen] at hle
  linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]

/-- Nontrivial interior witness on `Fin 2` separating two distinct strictly positive probability
distributions `p = unitBinaryDist (1 / 4)` and `q = unitBinaryDist (1 / 2)` simultaneously under
`multiclassBrierLoss`, `extLogLoss`, and `InformationTheory.klDiv`. -/
theorem exists_nontrivial_strictlyProperLoss_separation :
    ∃ (p q : Fin 2 → ℝ) (hp : ProbabilityTheory.IsProbDist p)
      (hq : ProbabilityTheory.IsProbDist q),
      (∀ y, 0 < p y) ∧ (∀ y, 0 < q y) ∧ p ≠ q ∧
      0 < scoreDivergence multiclassBrierLoss p q ∧
      generalizedEntropy multiclassBrierLoss q < expectedScore multiclassBrierLoss p q ∧
      extGeneralizedEntropy extLogLoss q < extExpectedScore extLogLoss p q ∧
      0 < InformationTheory.klDiv hq.toPMF.toMeasure hp.toPMF.toMeasure := by
  let p : Fin 2 → ℝ := PaperLib.ProbabilityTheory.unitBinaryDist (1 / 4)
  let q : Fin 2 → ℝ := PaperLib.ProbabilityTheory.unitBinaryDist (1 / 2)
  have hp : ProbabilityTheory.IsProbDist p :=
    PaperLib.ProbabilityTheory.isProbDist_unitBinaryDist (by norm_num) (by norm_num)
  have hq : ProbabilityTheory.IsProbDist q :=
    PaperLib.ProbabilityTheory.isProbDist_unitBinaryDist (by norm_num) (by norm_num)
  have hp_pos : ∀ y, 0 < p y := fun y ↦ by fin_cases y <;> norm_num [p]
  have hq_pos : ∀ y, 0 < q y := fun y ↦ by fin_cases y <;> norm_num [q]
  have hne : p ≠ q := fun h ↦ by
    have h1 := congrFun h 1
    norm_num [p, q] at h1
  have hbrier_div : 0 < scoreDivergence multiclassBrierLoss p q := by
    rw [scoreDivergence_multiclassBrierLoss_unitBinaryDist]
    norm_num
  have hbrier_lt :
      generalizedEntropy multiclassBrierLoss q < expectedScore multiclassBrierLoss p q :=
    isStrictlyProperLoss_multiclassBrierLoss.lt_expectedScore_of_ne hp hq hne
  have hlog_lt : extGeneralizedEntropy extLogLoss q < extExpectedScore extLogLoss p q :=
    isStrictlyProperExtLoss_extLogLoss.lt_extExpectedScore_of_ne hp hq
      (extGeneralizedEntropy_extLogLoss_ne_top hq) hne
  have hkl_pos : 0 < InformationTheory.klDiv hq.toPMF.toMeasure hp.toPMF.toMeasure := by
    rw [pos_iff_ne_zero]
    intro hkl0
    rw [extExpectedScore_extLogLoss_eq_add_klDiv hp hq, hkl0, add_zero] at hlog_lt
    exact (lt_irrefl _) hlog_lt
  exact ⟨p, q, hp, hq, hp_pos, hq_pos, hne, hbrier_div, hbrier_lt, hlog_lt, hkl_pos⟩

end Witnesses

end PaperLib.Statistics
