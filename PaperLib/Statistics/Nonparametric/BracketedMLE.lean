module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.ProbabilityMassFunction.Monad

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Conditional $L^1$-Bracketing Numbers and Bracketed Conditional MLE Bounds

Conditional $L^1$-brackets, finite bracketing covers, conditional bracketing numbers
`condBracketingNumber`, binary `Bool` $L^\infty$-to-$L^1$ cover reduction, conditional sample
kernels `condPMFKernel` and measures `condSampleMeasure` on `X × Y`, and deviation inequalities
for empirical log-likelihood ratios, squared Hellinger distance, and squared total-variation risk.

## Main declarations

- `ProbabilityTheory.IsL1CondBracket`, `ProbabilityTheory.IsCondBracketingCover`,
  `ProbabilityTheory.condBracketingNumber`,
  `ProbabilityTheory.condBracketingNumber_bool_le_of_linfCover`.
- `ProbabilityTheory.condPMFKernel`, `ProbabilityTheory.condSampleMeasure`,
  `ProbabilityTheory.lintegral_condSampleMeasure`,
  `ProbabilityTheory.condSampleMeasure_eq_pmf_bind`.
- `ProbabilityTheory.bracketedMLE_logLik_le_of_cover`,
  `ProbabilityTheory.bracketedMLE_hellinger_tv_le_of_cover`,
  `ProbabilityTheory.bracketedMLE_logLik_le`, `ProbabilityTheory.bracketedMLE_hellinger_tv_le`.
- `ProbabilityTheory.condBracketingNumber_unit_bool_univ_one`,
  `ProbabilityTheory.condBracketingNumber_unit_bool_univ_two`,
  `ProbabilityTheory.exists_condBracketingCover_witness`,
  `ProbabilityTheory.exists_bracketedMLE_nonvacuous_witness`.

## References

* Wenhao Zhan, Masatoshi Uehara, Nathan Kallus, Jason D. Lee, Wen Sun, *Provable Offline
  Preference-Based Reinforcement Learning*, arXiv:2305.14816 (2023) (source licensed under CC0
  1.0).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal

namespace ProbabilityTheory

universe u v w

/-! ### Conditional $L^1$-brackets and bracketing numbers -/

section ConditionalBracketing

variable {X : Type u} {Y : Type v}

/-- Any conditional PMF `p` bracketed by `(g₁, g₂)` forces `0 ≤ g₂ x y` pointwise. -/
theorem IsL1CondBracket.nonneg_upper_of_mem {g₁ g₂ : X → Y → ℝ} {p : X → PMF Y}
    (hmem : ∀ x y, g₁ x y ≤ (p x y).toReal ∧ (p x y).toReal ≤ g₂ x y) (x : X) (y : Y) :
    0 ≤ g₂ x y := ENNReal.toReal_nonneg.trans (hmem x y).2

variable [Fintype Y]

/-- A pair `(g₁, g₂)` on `X × Y` is a conditional $L^1$-`ε`-bracket if `g₁ x y ≤ g₂ x y`
pointwise and `∑ y : Y, (g₂ x y - g₁ x y) ≤ ε` for every covariate `x`. -/
def IsL1CondBracket (ε : ℝ) (g₁ g₂ : X → Y → ℝ) : Prop :=
  (∀ x y, g₁ x y ≤ g₂ x y) ∧ ∀ x, ∑ y : Y, (g₂ x y - g₁ x y) ≤ ε

/-- Definitional expansion of `ProbabilityTheory.IsL1CondBracket`. -/
theorem isL1CondBracket_def (ε : ℝ) (g₁ g₂ : X → Y → ℝ) :
    IsL1CondBracket ε g₁ g₂ =
      ((∀ x y, g₁ x y ≤ g₂ x y) ∧ ∀ x, ∑ y : Y, (g₂ x y - g₁ x y) ≤ ε) := by rfl

/-- Characterization of `ProbabilityTheory.IsL1CondBracket`. -/
@[simp]
theorem isL1CondBracket_iff (ε : ℝ) (g₁ g₂ : X → Y → ℝ) :
    IsL1CondBracket ε g₁ g₂ ↔
      (∀ x y, g₁ x y ≤ g₂ x y) ∧ ∀ x, ∑ y : Y, (g₂ x y - g₁ x y) ≤ ε := by exact Iff.rfl

/-- Absolute-value characterization of `ProbabilityTheory.IsL1CondBracket`. -/
theorem isL1CondBracket_iff_abs (ε : ℝ) (g₁ g₂ : X → Y → ℝ) :
    IsL1CondBracket ε g₁ g₂ ↔
      (∀ x y, g₁ x y ≤ g₂ x y) ∧ ∀ x, ∑ y : Y, |g₂ x y - g₁ x y| ≤ ε := by
  constructor <;> rintro ⟨hle, hsum⟩ <;> refine ⟨hle, fun x ↦ ?_⟩
  · simpa [Finset.sum_congr rfl fun y _ ↦ abs_of_nonneg (sub_nonneg.mpr (hle x y))] using hsum x
  · simpa [Finset.sum_congr rfl fun y _ ↦ abs_of_nonneg (sub_nonneg.mpr (hle x y))] using hsum x

/-- Monotonicity of `ProbabilityTheory.IsL1CondBracket` in the width parameter `ε`. -/
theorem IsL1CondBracket.mono {ε₁ ε₂ : ℝ} {g₁ g₂ : X → Y → ℝ}
    (h : IsL1CondBracket ε₁ g₁ g₂) (hε : ε₁ ≤ ε₂) : IsL1CondBracket ε₂ g₁ g₂ :=
  ⟨h.1, fun x ↦ (h.2 x).trans hε⟩

/-- Every conditional $L^1$-bracket has nonnegative width at every covariate `x`. -/
theorem IsL1CondBracket.nonneg_width {ε : ℝ} {g₁ g₂ : X → Y → ℝ}
    (h : IsL1CondBracket ε g₁ g₂) (x : X) : 0 ≤ ∑ y : Y, (g₂ x y - g₁ x y) :=
  Finset.sum_nonneg fun y _ ↦ sub_nonneg.mpr (h.1 x y)

/-- On a nonempty covariate space `X`, every conditional $L^1$-`ε`-bracket forces `0 ≤ ε`. -/
theorem IsL1CondBracket.nonneg_eps [Nonempty X] {ε : ℝ} {g₁ g₂ : X → Y → ℝ}
    (h : IsL1CondBracket ε g₁ g₂) : 0 ≤ ε :=
  let ⟨x⟩ := ‹Nonempty X›; (h.nonneg_width x).trans (h.2 x)

private lemma sum_pmf_toReal_eq_one {Y' : Type*} [Fintype Y'] (q : PMF Y') :
    ∑ y : Y', (q y).toReal = 1 := by
  have hsum : ∑ y : Y', q y = 1 := by simpa [tsum_fintype] using q.tsum_coe
  rw [← ENNReal.toReal_sum fun y _ ↦ q.apply_ne_top y, hsum, ENNReal.toReal_one]

/-- Any conditional $L^1$-`ε`-bracket `(g₁, g₂)` containing at least one conditional PMF `p`
satisfies `∑ y : Y, g₂ x y ≤ 1 + ε` for every `x : X`. -/
theorem IsL1CondBracket.sum_upper_le_one_add {ε : ℝ} {g₁ g₂ : X → Y → ℝ} {p : X → PMF Y}
    (h : IsL1CondBracket ε g₁ g₂)
    (hmem : ∀ x y, g₁ x y ≤ (p x y).toReal ∧ (p x y).toReal ≤ g₂ x y) (x : X) :
    ∑ y : Y, g₂ x y ≤ 1 + ε := by
  have hdiff := h.2 x; rw [Finset.sum_sub_distrib] at hdiff
  have hlow : ∑ y : Y, g₁ x y ≤ ∑ y : Y, (p x y).toReal :=
    Finset.sum_le_sum fun y _ ↦ (hmem x y).1
  linarith [sum_pmf_toReal_eq_one (p x)]

/-- A finite collection `F` of pairs `(g₁, g₂)` is a conditional $L^1$-`ε`-bracketing cover of
`𝒢 : Set (X → PMF Y)` if every `b ∈ F` is an `IsL1CondBracket ε b.1 b.2` and every `p ∈ 𝒢` lies
between `b.1` and `b.2` for some `b ∈ F`. -/
def IsCondBracketingCover (𝒢 : Set (X → PMF Y)) (ε : ℝ)
    (F : Finset ((X → Y → ℝ) × (X → Y → ℝ))) : Prop :=
  (∀ b ∈ F, IsL1CondBracket ε b.1 b.2) ∧
    ∀ p ∈ 𝒢, ∃ b ∈ F, ∀ x y, b.1 x y ≤ (p x y).toReal ∧ (p x y).toReal ≤ b.2 x y

/-- Definitional expansion of `ProbabilityTheory.IsCondBracketingCover`. -/
theorem isCondBracketingCover_def (𝒢 : Set (X → PMF Y)) (ε : ℝ)
    (F : Finset ((X → Y → ℝ) × (X → Y → ℝ))) :
    IsCondBracketingCover 𝒢 ε F =
      ((∀ b ∈ F, IsL1CondBracket ε b.1 b.2) ∧
        ∀ p ∈ 𝒢, ∃ b ∈ F, ∀ x y, b.1 x y ≤ (p x y).toReal ∧ (p x y).toReal ≤ b.2 x y) := by rfl

/-- Characterization of `ProbabilityTheory.IsCondBracketingCover`. -/
@[simp]
theorem isCondBracketingCover_iff (𝒢 : Set (X → PMF Y)) (ε : ℝ)
    (F : Finset ((X → Y → ℝ) × (X → Y → ℝ))) :
    IsCondBracketingCover 𝒢 ε F ↔
      (∀ b ∈ F, IsL1CondBracket ε b.1 b.2) ∧
        ∀ p ∈ 𝒢, ∃ b ∈ F, ∀ x y, b.1 x y ≤ (p x y).toReal ∧ (p x y).toReal ≤ b.2 x y := by
  exact Iff.rfl

/-- Monotonicity of `ProbabilityTheory.IsCondBracketingCover` under shrinking `𝒢` and
enlarging `ε`. -/
theorem IsCondBracketingCover.mono {𝒢₁ 𝒢₂ : Set (X → PMF Y)} {ε₁ ε₂ : ℝ}
    {F : Finset ((X → Y → ℝ) × (X → Y → ℝ))} (h : IsCondBracketingCover 𝒢₂ ε₁ F)
    (h𝒢 : 𝒢₁ ⊆ 𝒢₂) (hε : ε₁ ≤ ε₂) : IsCondBracketingCover 𝒢₁ ε₂ F :=
  ⟨fun b hb ↦ (h.1 b hb).mono hε, fun p hp ↦ h.2 p (h𝒢 hp)⟩

/-- Pruning a finite conditional bracketing cover to those brackets that contain at least one
member `p ∈ 𝒢` preserves coverage without increasing cardinality. -/
theorem IsCondBracketingCover.exists_pruned {𝒢 : Set (X → PMF Y)} {ε : ℝ}
    {F : Finset ((X → Y → ℝ) × (X → Y → ℝ))} (h : IsCondBracketingCover 𝒢 ε F) :
    ∃ F' ⊆ F, F'.card ≤ F.card ∧ IsCondBracketingCover 𝒢 ε F' ∧
      ∀ b ∈ F', ∃ p ∈ 𝒢, ∀ x y, b.1 x y ≤ (p x y).toReal ∧ (p x y).toReal ≤ b.2 x y := by
  classical
  let F' := F.filter (fun b ↦
    ∃ p ∈ 𝒢, ∀ x y, b.1 x y ≤ (p x y).toReal ∧ (p x y).toReal ≤ b.2 x y)
  refine ⟨F', Finset.filter_subset _ F, Finset.card_filter_le _ _, ⟨?_, ?_⟩, ?_⟩
  · exact fun b hb ↦ h.1 b (Finset.mem_of_mem_filter b hb)
  · intro p hp; obtain ⟨b, hbF, hbp⟩ := h.2 p hp
    exact ⟨b, Finset.mem_filter.mpr ⟨hbF, p, hp, hbp⟩, hbp⟩
  · exact fun b hb ↦ (Finset.mem_filter.mp hb).2

/-- The conditional $L^1$-`ε`-bracketing number of `𝒢 : Set (X → PMF Y)` in `ℕ∞`. -/
def condBracketingNumber (𝒢 : Set (X → PMF Y)) (ε : ℝ) : ℕ∞ :=
  ⨅ (F : Finset ((X → Y → ℝ) × (X → Y → ℝ))) (_ : IsCondBracketingCover 𝒢 ε F), (F.card : ℕ∞)

/-- Definitional expansion of `ProbabilityTheory.condBracketingNumber`. -/
theorem condBracketingNumber_def (𝒢 : Set (X → PMF Y)) (ε : ℝ) :
    condBracketingNumber 𝒢 ε =
      ⨅ (F : Finset ((X → Y → ℝ) × (X → Y → ℝ))) (_ : IsCondBracketingCover 𝒢 ε F),
        (F.card : ℕ∞) := by rfl

/-- Every finite conditional bracketing cover bounds `condBracketingNumber` by its cardinality. -/
theorem condBracketingNumber_le_card {𝒢 : Set (X → PMF Y)} {ε : ℝ}
    {F : Finset ((X → Y → ℝ) × (X → Y → ℝ))} (h : IsCondBracketingCover 𝒢 ε F) :
    condBracketingNumber 𝒢 ε ≤ F.card := iInf₂_le F h

/-- Whenever `condBracketingNumber 𝒢 ε ≠ ⊤`, there exists a finite conditional bracketing cover
achieving the exact bracketing number as its cardinality. -/
theorem exists_isCondBracketingCover_of_ne_top {𝒢 : Set (X → PMF Y)} {ε : ℝ}
    (hfin : condBracketingNumber 𝒢 ε ≠ ⊤) :
    ∃ F : Finset ((X → Y → ℝ) × (X → Y → ℝ)),
      IsCondBracketingCover 𝒢 ε F ∧ (F.card : ℕ∞) = condBracketingNumber 𝒢 ε := by
  classical
  have hex : ∃ n : ℕ, ∃ F : Finset ((X → Y → ℝ) × (X → Y → ℝ)),
      IsCondBracketingCover 𝒢 ε F ∧ F.card = n := by
    by_contra hnone; apply hfin; rw [condBracketingNumber_def]
    exact iInf_eq_top.mpr fun F ↦ iInf_eq_top.mpr fun hcov ↦
      absurd ⟨F.card, F, hcov, rfl⟩ hnone
  obtain ⟨F, hcov, hcard⟩ := Nat.find_spec hex
  refine ⟨F, hcov, le_antisymm ?_ (condBracketingNumber_le_card hcov)⟩
  rw [hcard, condBracketingNumber_def]
  exact le_iInf fun F' ↦ le_iInf fun hcov' ↦ Nat.cast_le.mpr (Nat.find_min' hex ⟨F', hcov', rfl⟩)

/-- Any nonempty class has conditional bracketing number at least `1`. -/
theorem one_le_condBracketingNumber_of_nonempty {𝒢 : Set (X → PMF Y)} {ε : ℝ}
    (h𝒢 : 𝒢.Nonempty) : 1 ≤ condBracketingNumber 𝒢 ε := by
  rw [condBracketingNumber_def]; refine le_iInf fun F ↦ le_iInf fun hcov ↦ ?_
  obtain ⟨p, hp⟩ := h𝒢; obtain ⟨b, hb, _⟩ := hcov.2 p hp
  exact Nat.cast_le.mpr (Finset.card_pos.mpr ⟨b, hb⟩)

/-- Conditional bracketing numbers are antitone in the width parameter `ε`. -/
theorem condBracketingNumber_anti {𝒢 : Set (X → PMF Y)} {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) :
    condBracketingNumber 𝒢 ε₂ ≤ condBracketingNumber 𝒢 ε₁ := by
  rw [condBracketingNumber_def, condBracketingNumber_def]
  exact le_iInf fun F ↦ le_iInf fun hcov ↦ iInf₂_le F (hcov.mono subset_rfl hε)

/-- Conditional bracketing numbers are monotone in the model class `𝒢`. -/
theorem condBracketingNumber_mono {𝒢₁ 𝒢₂ : Set (X → PMF Y)} {ε : ℝ} (h𝒢 : 𝒢₁ ⊆ 𝒢₂) :
    condBracketingNumber 𝒢₁ ε ≤ condBracketingNumber 𝒢₂ ε := by
  rw [condBracketingNumber_def, condBracketingNumber_def]
  exact le_iInf fun F ↦ le_iInf fun hcov ↦ iInf₂_le F (hcov.mono h𝒢 le_rfl)

private def boolBracketPair {X' : Type*} (ε : ℝ) (f : X' → ℝ) :
    (X' → Bool → ℝ) × (X' → Bool → ℝ) :=
  (fun x b ↦ (if b then f x else 1 - f x) - ε / 4,
   fun x b ↦ (if b then f x else 1 - f x) + ε / 4)

private lemma exists_condBracketingCover_bool_linf {X' : Type*} (𝒢 : Set (X' → PMF Bool))
    {ε : ℝ} (hε : 0 ≤ ε) (F₀ : Finset (X' → ℝ))
    (hcov : ∀ p ∈ 𝒢, ∃ f ∈ F₀, ∀ x, |(p x true).toReal - f x| ≤ ε / 4) :
    ∃ F : Finset ((X' → Bool → ℝ) × (X' → Bool → ℝ)),
      F.card ≤ F₀.card ∧ IsCondBracketingCover 𝒢 ε F := by
  classical
  refine ⟨F₀.image (boolBracketPair ε), Finset.card_image_le, ?_, ?_⟩
  · intro b hb; rcases Finset.mem_image.mp hb with ⟨f, _, rfl⟩
    refine ⟨fun x _ ↦ by dsimp [boolBracketPair]; linarith, fun x ↦ ?_⟩
    simp only [boolBracketPair, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]; linarith
  · intro p hp; obtain ⟨f, hf, hdist⟩ := hcov p hp
    refine ⟨boolBracketPair ε f, Finset.mem_image_of_mem _ hf, fun x y ↦ ?_⟩
    have htrue : |(p x true).toReal - f x| ≤ ε / 4 := hdist x
    have hsum : (p x true).toReal + (p x false).toReal = 1 := by
      simpa [Fintype.sum_bool] using sum_pmf_toReal_eq_one (p x)
    cases y
    · have hfalse : |(p x false).toReal - (1 - f x)| ≤ ε / 4 := by
        rw [show (p x false).toReal - (1 - f x) = -((p x true).toReal - f x) by linarith,
          abs_neg]; exact htrue
      rcases abs_le.mp hfalse with ⟨_, _⟩
      dsimp [boolBracketPair]; exact ⟨by linarith, by linarith⟩
    · rcases abs_le.mp htrue with ⟨_, _⟩
      dsimp [boolBracketPair]; exact ⟨by linarith, by linarith⟩

/-- For binary response `Y = Bool`, a finite `L^∞` cover of `{x ↦ (p x true).toReal | p ∈ 𝒢}`
at accuracy `ε / 4` induces an explicit conditional `L^1`-bracketing cover at width `ε`. -/
theorem condBracketingNumber_bool_le_of_linfCover {X : Type u} (𝒢 : Set (X → PMF Bool))
    {ε : ℝ} (hε : 0 ≤ ε) (F₀ : Finset (X → ℝ))
    (hcov : ∀ p ∈ 𝒢, ∃ f ∈ F₀, ∀ x, |(p x true).toReal - f x| ≤ ε / 4) :
    condBracketingNumber 𝒢 ε ≤ F₀.card := by
  obtain ⟨F, hcard, hF⟩ := exists_condBracketingCover_bool_linf 𝒢 hε F₀ hcov
  exact (condBracketingNumber_le_card hF).trans (Nat.cast_le.mpr hcard)

end ConditionalBracketing

/-! ### Conditional sample kernels and sample measures on `X × Y` -/

section ConditionalSampleMeasure

variable {X : Type u} {Y : Type v}
  [MeasurableSpace X] [MeasurableSpace Y] [Fintype Y] [MeasurableSingletonClass Y]

private lemma pmf_toReal_measurable_of_eq {X' : Type*} {Y' : Type*}
    [MeasurableSpace X'] [MeasurableSpace Y'] [Finite Y'] [MeasurableSingletonClass Y']
    (p : X' → PMF Y') (hp : ∀ y : Y', Measurable (fun x ↦ (p x y).toReal)) :
    Measurable (fun x ↦ (p x).toMeasure) := by
  refine Measure.measurable_measure.mpr fun s _ ↦ ?_
  have hmeas_y : ∀ y : Y', Measurable (fun x ↦ p x y) := fun y ↦ by
    rw [show (fun x ↦ p x y) = fun x ↦ ENNReal.ofReal (p x y).toReal from
      funext fun x ↦ (ENNReal.ofReal_toReal ((p x).apply_ne_top y)).symm]
    exact (hp y).ennreal_ofReal
  have hsum : (fun x ↦ (p x).toMeasure s) =
      fun x ↦ ∑ y ∈ (Set.toFinite s).toFinset, p x y := by
    ext x; conv_lhs => rw [← (Set.toFinite s).coe_toFinset]
    exact PMF.toMeasure_apply_finset (p x) (Set.toFinite s).toFinset
  rw [hsum]; exact Finset.measurable_sum _ fun y _ ↦ hmeas_y y

/-- Markov kernel from `X` to a finite measurable response space `Y` induced by a conditional
PMF family `p : X → PMF Y` whose coordinate real-valued mass functions are measurable. -/
def condPMFKernel (p : X → PMF Y) (hp : ∀ y : Y, Measurable (fun x ↦ (p x y).toReal)) :
    Kernel X Y :=
  Kernel.mk (fun x ↦ (p x).toMeasure) (pmf_toReal_measurable_of_eq p hp)

/-- Definitional expansion of `ProbabilityTheory.condPMFKernel` as an `X → Measure Y` map. -/
theorem condPMFKernel_def (p : X → PMF Y)
    (hp : ∀ y : Y, Measurable (fun x ↦ (p x y).toReal)) :
    ⇑(condPMFKernel p hp) = fun x ↦ (p x).toMeasure := by rfl

/-- Evaluation of `ProbabilityTheory.condPMFKernel` at a covariate `x : X`. -/
@[simp]
theorem condPMFKernel_apply (p : X → PMF Y)
    (hp : ∀ y : Y, Measurable (fun x ↦ (p x y).toReal)) (x : X) :
    condPMFKernel p hp x = (p x).toMeasure := by rfl

/-- `ProbabilityTheory.condPMFKernel` is a Markov kernel. -/
instance instIsMarkovKernelCondPMFKernel (p : X → PMF Y)
    (hp : ∀ y : Y, Measurable (fun x ↦ (p x y).toReal)) :
    IsMarkovKernel (condPMFKernel p hp) :=
  ⟨fun x ↦ by rw [condPMFKernel_apply]; infer_instance⟩

/-- Joint sample distribution on `X × Y` obtained by drawing covariate `x ~ ν` and conditional
response `y | x ~ p x`. -/
def condSampleMeasure (ν : Measure X) (p : X → PMF Y)
    (hp : ∀ y : Y, Measurable (fun x ↦ (p x y).toReal)) : Measure (X × Y) :=
  ν ⊗ₘ condPMFKernel p hp

/-- Definitional expansion of `ProbabilityTheory.condSampleMeasure`. -/
theorem condSampleMeasure_def (ν : Measure X) (p : X → PMF Y)
    (hp : ∀ y : Y, Measurable (fun x ↦ (p x y).toReal)) :
    condSampleMeasure ν p hp = ν ⊗ₘ condPMFKernel p hp := by rfl

/-- `ProbabilityTheory.condSampleMeasure` is a probability measure. -/
instance instIsProbabilityMeasureCondSampleMeasure (ν : Measure X) [IsProbabilityMeasure ν]
    (p : X → PMF Y) (hp : ∀ y : Y, Measurable (fun x ↦ (p x y).toReal)) :
    IsProbabilityMeasure (condSampleMeasure ν p hp) := by
  rw [condSampleMeasure_def]; infer_instance

/-- Lebesgue integral against `ProbabilityTheory.condSampleMeasure` via the marginal `ν` and
the conditional sum over `Y`. -/
theorem lintegral_condSampleMeasure (ν : Measure X) [SFinite ν] (p : X → PMF Y)
    (hp : ∀ y : Y, Measurable (fun x ↦ (p x y).toReal))
    {f : X × Y → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z, f z ∂condSampleMeasure ν p hp = ∫⁻ x, ∑ y : Y, p x y * f (x, y) ∂ν := by
  rw [condSampleMeasure_def, Measure.lintegral_compProd hf]
  refine lintegral_congr fun x ↦ ?_; rw [condPMFKernel_apply, lintegral_fintype]
  exact Finset.sum_congr rfl fun y _ ↦ by
    rw [PMF.toMeasure_apply_singleton (p x) y (measurableSet_singleton y), mul_comm]

/-- On a countable discrete-measurable covariate space `X`, `condSampleMeasure` with marginal
`μ.toMeasure` agrees with `μ.bind (fun x ↦ PMF.map (Prod.mk x) (p x))`. -/
theorem condSampleMeasure_eq_pmf_bind [Countable X] [MeasurableSingletonClass X]
    (μ : PMF X) (p : X → PMF Y) :
    condSampleMeasure μ.toMeasure p (fun _ ↦ measurable_of_countable _) =
      (μ.bind fun x ↦ PMF.map (Prod.mk x) (p x)).toMeasure := by
  ext s hs
  rw [condSampleMeasure_def, Measure.compProd_apply hs, lintegral_countable',
    PMF.toMeasure_bind_apply μ (fun x ↦ PMF.map (Prod.mk x) (p x)) s hs]
  refine tsum_congr fun x ↦ ?_
  rw [condPMFKernel_apply, PMF.toMeasure_map_apply (Prod.mk x) (p x) s measurable_prodMk_left hs,
    μ.toMeasure_apply_singleton x (measurableSet_singleton x), mul_comm]

end ConditionalSampleMeasure

/-! ### Bracketed conditional MLE bounds -/

section BracketedMLEBounds

private lemma measurable_prod_of_coord {X : Type*} {Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [Finite Y] [MeasurableSingletonClass Y]
    {g : X → Y → ℝ} (hg : ∀ y : Y, Measurable (fun x ↦ g x y)) :
    Measurable (fun z : X × Y ↦ g z.1 z.2) := by
  let _ := Fintype.ofFinite Y; classical
  rw [show (fun z : X × Y ↦ g z.1 z.2) = fun z ↦ ∑ y : Y, if z.2 = y then g z.1 y else 0
    from funext fun z ↦ by simp]
  exact Finset.measurable_sum _ fun y _ ↦ Measurable.ite
    (measurable_snd (measurableSet_singleton y)) ((hg y).comp measurable_fst) measurable_const

private lemma pmf_eq_ofReal_toReal {Y : Type*} (q : PMF Y) (y : Y) :
    q y = ENNReal.ofReal (q y).toReal := (ENNReal.ofReal_toReal (q.apply_ne_top y)).symm

private lemma prob_pStar_eq_zero_null {ι : Type*} [Fintype ι] {X : Type*} {Y : Type*}
    {Ω : Type*} [MeasurableSpace X] [MeasurableSpace Y] [Fintype Y] [MeasurableSingletonClass Y]
    [MeasurableSpace Ω] {P : Measure Ω}
    (ν : ι → Measure X) [∀ i, IsProbabilityMeasure (ν i)]
    (pStar : X → PMF Y) (hpStar : ∀ y, Measurable (fun x ↦ (pStar x y).toReal))
    {data : Ω → ι → X × Y} (hdata : Measurable data)
    (hlaw : P.map data = Measure.pi (fun i ↦ condSampleMeasure (ν i) pStar hpStar)) :
    MeasurableSet {ω : Ω | ¬ ∀ i : ι, 0 < (pStar (data ω i).1 (data ω i).2).toReal} ∧
      P {ω : Ω | ¬ ∀ i : ι, 0 < (pStar (data ω i).1 (data ω i).2).toReal} = 0 := by
  have hS : MeasurableSet {xy : X × Y | ¬ 0 < (pStar xy.1 xy.2).toReal} :=
    (measurableSet_lt measurable_const (measurable_prod_of_coord hpStar)).compl
  have hNi : ∀ i : ι, MeasurableSet {ω : Ω | ¬ 0 < (pStar (data ω i).1 (data ω i).2).toReal} ∧
      P {ω : Ω | ¬ 0 < (pStar (data ω i).1 (data ω i).2).toReal} = 0 := fun i ↦ by
    refine ⟨hS.preimage ((measurable_pi_apply i).comp hdata), ?_⟩
    rw [show {ω : Ω | ¬ 0 < (pStar (data ω i).1 (data ω i).2).toReal} =
          data ⁻¹' ((Function.eval i) ⁻¹' {xy : X × Y | ¬ 0 < (pStar xy.1 xy.2).toReal})
        from rfl, ← Measure.map_apply hdata (measurable_pi_apply i hS), hlaw,
      ← Measure.map_apply (measurable_pi_apply i) hS,
      (measurePreserving_eval (fun j ↦ condSampleMeasure (ν j) pStar hpStar) i).map_eq,
      ← lintegral_indicator_one hS,
      lintegral_condSampleMeasure (ν i) pStar hpStar (measurable_one.indicator hS)]
    refine (lintegral_eq_zero_iff ?_).mpr (Filter.Eventually.of_forall fun x ↦ ?_)
    · refine Finset.measurable_sum _ fun y _ ↦ ?_
      have hpy : Measurable (fun x ↦ pStar x y) := by
        rw [show (fun x ↦ pStar x y) = fun x ↦ ENNReal.ofReal (pStar x y).toReal from
          funext fun x ↦ pmf_eq_ofReal_toReal (pStar x) y]
        exact (hpStar y).ennreal_ofReal
      exact hpy.mul ((measurable_one.indicator hS).comp (measurable_id.prodMk measurable_const))
    · refine Finset.sum_eq_zero fun y _ ↦ ?_
      by_cases hpos : 0 < (pStar x y).toReal
      · simp [hpos]
      · have h0 : pStar x y = 0 := by
          rw [pmf_eq_ofReal_toReal, le_antisymm (not_lt.mp hpos) ENNReal.toReal_nonneg,
            ENNReal.ofReal_zero]
        simp [h0]
  rw [show {ω : Ω | ¬ ∀ i : ι, 0 < (pStar (data ω i).1 (data ω i).2).toReal} =
      ⋃ i : ι, {ω : Ω | ¬ 0 < (pStar (data ω i).1 (data ω i).2).toReal} by ext ω; simp]
  exact ⟨MeasurableSet.iUnion fun i ↦ (hNi i).1, measure_iUnion_null fun i ↦ (hNi i).2⟩

private lemma one_sub_le_prob_real_of_compl_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {E : Set Ω} (hE : MeasurableSet E)
    {δ : ℝ} (hδ : 0 < δ) (hcompl : P Eᶜ ≤ ENNReal.ofReal δ) :
    1 - δ ≤ P.real E ∧ 1 - ENNReal.ofReal δ ≤ P E := by
  have hPE : 1 - ENNReal.ofReal δ ≤ P E := by
    rw [measure_compl hE (measure_ne_top P E), measure_univ] at hcompl
    exact tsub_le_iff_left.mpr (tsub_le_iff_right.mp hcompl)
  have hrc : (P Eᶜ).toReal ≤ δ :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hcompl).trans_eq (ENNReal.toReal_ofReal hδ.le)
  have hrs : P.real E + (P Eᶜ).toReal = 1 := by
    have h1 : P E + P Eᶜ = 1 := by rw [measure_add_measure_compl hE, measure_univ]
    rw [Measure.real, ← ENNReal.toReal_add (measure_ne_top P E) (measure_ne_top P Eᶜ),
      h1, ENNReal.toReal_one]
  exact ⟨by linarith, hPE⟩

private lemma pruned_markov_cover_bound {ι : Type w} [Fintype ι] {X : Type u} {Y : Type v}
    {Ω : Type*} [MeasurableSpace X] [MeasurableSpace Y] [Fintype Y] [MeasurableSingletonClass Y]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (ν : ι → Measure X) [∀ i, IsProbabilityMeasure (ν i)]
    (pStar : X → PMF Y) (hpStar : ∀ y, Measurable (fun x ↦ (pStar x y).toReal))
    {data : Ω → ι → X × Y} (hdata : Measurable data)
    (hlaw : P.map data = Measure.pi (fun i ↦ condSampleMeasure (ν i) pStar hpStar))
    {𝒢 : Set (X → PMF Y)} {ε : ℝ} {F : Finset ((X → Y → ℝ) × (X → Y → ℝ))}
    (hcov : IsCondBracketingCover 𝒢 ε F)
    (r : ((X → Y → ℝ) × (X → Y → ℝ)) → X × Y → ℝ≥0∞) (m : ((X → Y → ℝ) × (X → Y → ℝ)) → ι → ℝ)
    (hr_meas : ∀ b ∈ F,
      (∃ p ∈ 𝒢, ∀ x y, b.1 x y ≤ (p x y).toReal ∧ (p x y).toReal ≤ b.2 x y) → Measurable (r b))
    (hr_int : ∀ b ∈ F, IsL1CondBracket ε b.1 b.2 →
      (∃ p ∈ 𝒢, ∀ x y, b.1 x y ≤ (p x y).toReal ∧ (p x y).toReal ≤ b.2 x y) →
      ∀ i : ι,
        ∫⁻ xy, r b xy ∂condSampleMeasure (ν i) pStar hpStar ≤ ENNReal.ofReal (Real.exp (m b i)))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ E : Set Ω, MeasurableSet E ∧ 1 - δ ≤ P.real E ∧ 1 - ENNReal.ofReal δ ≤ P E ∧
      ∀ ω ∈ E, (∀ i : ι, 0 < (pStar (data ω i).1 (data ω i).2).toReal) ∧
        ∀ p ∈ 𝒢, ∃ b ∈ F, IsL1CondBracket ε b.1 b.2 ∧
          (∀ x y, b.1 x y ≤ (p x y).toReal ∧ (p x y).toReal ≤ b.2 x y) ∧
          ∃ k : ℕ, 0 < k ∧ k ≤ F.card ∧ ∏ i : ι, r b (data ω i) <
            ENNReal.ofReal (Real.exp (∑ i : ι, m b i) * ((k : ℝ) / δ)) := by
  classical
  obtain ⟨F', hF'sub, hF'card, hcov', hmem'⟩ := hcov.exists_pruned
  obtain ⟨hN₀_meas, hN₀_zero⟩ := prob_pStar_eq_zero_null ν pStar hpStar hdata hlaw
  let N₀ : Set Ω := {ω | ¬ ∀ i : ι, 0 < (pStar (data ω i).1 (data ω i).2).toReal}
  by_cases hF'ne : F'.Nonempty
  · have hF'pos : (0 : ℝ) < (F'.card : ℝ) := Nat.cast_pos.mpr hF'ne.card_pos
    let tReal := fun b ↦ Real.exp (∑ i : ι, m b i) * ((F'.card : ℝ) / δ)
    have ht_pos : ∀ b, 0 < tReal b := fun b ↦ mul_pos (Real.exp_pos _) (div_pos hF'pos hδ)
    let Z := fun b ω ↦ ∏ i : ι, r b (data ω i)
    have hZ_meas : ∀ b ∈ F', Measurable (Z b) := fun b hb ↦ Finset.measurable_prod _ fun i _ ↦
      (hr_meas b (hF'sub hb) (hmem' b hb)).comp ((measurable_pi_apply i).comp hdata)
    let bad : _ → Set Ω := fun b ↦ {ω | ENNReal.ofReal (tReal b) ≤ Z b ω}
    have hbad_le : ∀ b ∈ F', P (bad b) ≤ ENNReal.ofReal (δ / (F'.card : ℝ)) := fun b hb ↦ by
      have hZ_int : ∫⁻ ω, Z b ω ∂P ≤ ENNReal.ofReal (Real.exp (∑ i : ι, m b i)) := by
        have hrm := hr_meas b (hF'sub hb) (hmem' b hb)
        have hmap : ∫⁻ ω, Z b ω ∂P =
            ∫⁻ z : ι → X × Y, (∏ i : ι, r b (z i)) ∂(P.map data) :=
          (lintegral_map (Finset.measurable_prod _ fun i _ ↦
            hrm.comp (measurable_pi_apply i)) hdata).symm
        rw [hmap, hlaw, TauCeti.lintegral_fintype_prod_eq_prod _ (fun _ ↦ hrm)]
        calc ∏ i : ι, ∫⁻ xy, r b xy ∂condSampleMeasure (ν i) pStar hpStar
            ≤ ∏ i : ι, ENNReal.ofReal (Real.exp (m b i)) := Finset.prod_le_prod fun i _ ↦
              hr_int b (hF'sub hb) (hcov'.1 b hb) (hmem' b hb) i
          _ = ENNReal.ofReal (Real.exp (∑ i : ι, m b i)) := by
              rw [← ENNReal.ofReal_prod_of_nonneg fun i _ ↦ (Real.exp_pos _).le, Real.exp_sum]
      have ht0 : ENNReal.ofReal (tReal b) ≠ 0 := (ENNReal.ofReal_pos.mpr (ht_pos b)).ne'
      calc P (bad b) ≤ (∫⁻ ω, Z b ω ∂P) / ENNReal.ofReal (tReal b) :=
            meas_ge_le_lintegral_div (hZ_meas b hb).aemeasurable ht0 ENNReal.ofReal_ne_top
        _ ≤ ENNReal.ofReal (Real.exp (∑ i : ι, m b i)) / ENNReal.ofReal (tReal b) :=
            ENNReal.div_le_div_right hZ_int _
        _ = ENNReal.ofReal (tReal b * (δ / (F'.card : ℝ))) / ENNReal.ofReal (tReal b) := by
            congr 2; dsimp [tReal]; field_simp [hF'pos.ne', hδ.ne']
        _ = ENNReal.ofReal (δ / (F'.card : ℝ)) := by
            rw [ENNReal.ofReal_mul (ht_pos b).le, mul_comm (ENNReal.ofReal (tReal b)),
              ENNReal.mul_div_cancel_right ht0 ENNReal.ofReal_ne_top]
    let B : Set Ω := ⋃ b ∈ F', bad b
    have hB_meas : MeasurableSet B := MeasurableSet.biUnion F'.countable_toSet
      fun b hb ↦ measurableSet_le measurable_const (hZ_meas b hb)
    have hB_le : P B ≤ ENNReal.ofReal δ := calc
      P B ≤ ∑ b ∈ F', P (bad b) := measure_biUnion_finset_le F' bad
      _ ≤ ∑ _ ∈ F', ENNReal.ofReal (δ / (F'.card : ℝ)) := Finset.sum_le_sum hbad_le
      _ = ENNReal.ofReal ((F'.card : ℝ) * (δ / (F'.card : ℝ))) := by
          simp [← ENNReal.ofReal_natCast, ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      _ = ENNReal.ofReal δ := by congr 1; field_simp [hF'pos.ne']
    let E : Set Ω := (N₀ ∪ B)ᶜ
    have hE_meas : MeasurableSet E := (hN₀_meas.union hB_meas).compl
    have hE_compl : P Eᶜ ≤ ENNReal.ofReal δ := by
      rw [compl_compl]
      exact (measure_union_le N₀ B).trans (by rw [hN₀_zero, zero_add]; exact hB_le)
    obtain ⟨hPreal, hPE⟩ := one_sub_le_prob_real_of_compl_le hE_meas hδ hE_compl
    refine ⟨E, hE_meas, hPreal, hPE, fun ω hω ↦ ⟨?_, fun p hp ↦ ?_⟩⟩
    · simpa [N₀] using fun h ↦ hω (Or.inl h)
    · obtain ⟨b, hbF', hbp⟩ := hcov'.2 p hp
      refine ⟨b, hF'sub hbF', hcov'.1 b hbF', hbp, F'.card, hF'ne.card_pos, hF'card, ?_⟩
      by_contra hge; exact hω (Or.inr (Set.mem_biUnion hbF' (not_lt.mp hge)))
  · have hcompl : P N₀ᶜᶜ ≤ ENNReal.ofReal δ := by rw [compl_compl, hN₀_zero]; positivity
    obtain ⟨hPreal, hPE⟩ := one_sub_le_prob_real_of_compl_le hN₀_meas.compl hδ hcompl
    refine ⟨N₀ᶜ, hN₀_meas.compl, hPreal, hPE, fun ω hω ↦ ⟨by simpa [N₀] using hω, fun p hp ↦ ?_⟩⟩
    obtain ⟨b, hb, _⟩ := hcov'.2 p hp; exact absurd ⟨b, hb⟩ hF'ne

private lemma sum_log_le_of_prod_lt {ι : Type*} [Fintype ι] {a : ι → ℝ}
    (ha_pos : ∀ i, 0 < a i) {r : ι → ℝ≥0∞} (har : ∀ i, ENNReal.ofReal (a i) ≤ r i)
    {C : ℝ} {F_card k : ℕ} (hk_pos : 0 < k) (hcard : k ≤ F_card) {δ : ℝ} (hδ : 0 < δ)
    (hlt : ∏ i : ι, r i < ENNReal.ofReal (Real.exp C * ((k : ℝ) / δ))) :
    ∑ i : ι, Real.log (a i) ≤ C + Real.log ((F_card : ℝ) / δ) := by
  have hk_real : (0 : ℝ) < k := Nat.cast_pos.mpr hk_pos
  let tReal : ℝ := Real.exp C * ((k : ℝ) / δ)
  have hprod_lt : ∏ i : ι, a i < tReal :=
    (ENNReal.ofReal_lt_ofReal_iff (mul_pos (Real.exp_pos _) (div_pos hk_real hδ))).mp <|
      calc ENNReal.ofReal (∏ i : ι, a i)
          = ∏ i : ι, ENNReal.ofReal (a i) := ENNReal.ofReal_prod_of_nonneg fun i _ ↦ (ha_pos i).le
        _ ≤ ∏ i : ι, r i := Finset.prod_le_prod fun i _ ↦ har i
        _ < ENNReal.ofReal tReal := hlt
  have hlog_le : ∑ i : ι, Real.log (a i) ≤ C + Real.log ((k : ℝ) / δ) := by
    rw [← Real.log_prod fun i _ ↦ (ha_pos i).ne']
    calc Real.log (∏ i : ι, a i) ≤ Real.log tReal :=
          Real.log_le_log (Finset.prod_pos fun i _ ↦ ha_pos i) hprod_lt.le
      _ = C + Real.log ((k : ℝ) / δ) := by
          dsimp [tReal]
          rw [Real.log_mul (Real.exp_pos _).ne' (div_pos hk_real hδ).ne', Real.log_exp]
  have hcard_le : Real.log ((k : ℝ) / δ) ≤ Real.log ((F_card : ℝ) / δ) :=
    Real.log_le_log (div_pos hk_real hδ)
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr hcard) hδ.le)
  linarith

/-- **Bracketed conditional MLE log-likelihood deviation bound (explicit cover):**
For any finite conditional $L^1$-`ε`-bracketing cover `F` of `𝒢` with measurable upper endpoints
and any confidence parameter `δ > 0`, with `P`-probability at least `1 - δ`, `pStar` is strictly
positive on every sample pair and every `p ∈ 𝒢` positive on the sample satisfies
`∑ i, log ((p (data ω i).1 (data ω i).2).toReal / (pStar (data ω i).1 (data ω i).2).toReal) ≤
(card ι) * ε + log (F.card / δ)`. -/
theorem bracketedMLE_logLik_le_of_cover
    {ι : Type w} [Fintype ι] {X : Type u} {Y : Type v} {Ω : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [Fintype Y] [MeasurableSingletonClass Y]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (ν : ι → Measure X) [∀ i, IsProbabilityMeasure (ν i)]
    (pStar : X → PMF Y) (hpStar : ∀ y, Measurable (fun x ↦ (pStar x y).toReal))
    {data : Ω → ι → X × Y} (hdata : Measurable data)
    (hlaw : P.map data = Measure.pi (fun i ↦ condSampleMeasure (ν i) pStar hpStar))
    {𝒢 : Set (X → PMF Y)} {ε : ℝ} (hε : 0 ≤ ε)
    {F : Finset ((X → Y → ℝ) × (X → Y → ℝ))} (hcov : IsCondBracketingCover 𝒢 ε F)
    (hmeas : ∀ b ∈ F, ∀ y, Measurable (fun x ↦ b.2 x y)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ E : Set Ω, MeasurableSet E ∧ 1 - δ ≤ P.real E ∧ 1 - ENNReal.ofReal δ ≤ P E ∧
      ∀ ω ∈ E, (∀ i : ι, 0 < (pStar (data ω i).1 (data ω i).2).toReal) ∧
        ∀ p ∈ 𝒢, (∀ i : ι, 0 < (p (data ω i).1 (data ω i).2).toReal) →
          ∑ i : ι, Real.log ((p (data ω i).1 (data ω i).2).toReal /
              (pStar (data ω i).1 (data ω i).2).toReal) ≤
            (Fintype.card ι : ℝ) * ε + Real.log ((F.card : ℝ) / δ) := by
  let r : ((X → Y → ℝ) × (X → Y → ℝ)) → X × Y → ℝ≥0∞ := fun b z ↦
    ENNReal.ofReal (b.2 z.1 z.2 / (pStar z.1 z.2).toReal)
  have hr_meas : ∀ b ∈ F,
      (∃ p ∈ 𝒢, ∀ x y, b.1 x y ≤ (p x y).toReal ∧ (p x y).toReal ≤ b.2 x y) →
      Measurable (r b) := fun b hb _ ↦
    ((measurable_prod_of_coord (hmeas b hb)).div (measurable_prod_of_coord hpStar)).ennreal_ofReal
  have hr_int : ∀ b ∈ F, IsL1CondBracket ε b.1 b.2 →
      (∃ p ∈ 𝒢, ∀ x y, b.1 x y ≤ (p x y).toReal ∧ (p x y).toReal ≤ b.2 x y) →
      ∀ i : ι, ∫⁻ xy, r b xy ∂condSampleMeasure (ν i) pStar hpStar ≤
        ENNReal.ofReal (Real.exp ε) := by
    intro b hb hbr ⟨_, _, hp_b⟩ i
    rw [lintegral_condSampleMeasure (ν i) pStar hpStar (hr_meas b hb ⟨_, ‹_›, hp_b⟩)]
    calc ∫⁻ x, ∑ y : Y, pStar x y * r b (x, y) ∂(ν i)
        ≤ ∫⁻ _, ENNReal.ofReal (1 + ε) ∂(ν i) := lintegral_mono fun x ↦ by
          have hterm : ∀ y : Y, pStar x y * r b (x, y) ≤ ENNReal.ofReal (b.2 x y) := fun y ↦ by
            by_cases hpos : 0 < (pStar x y).toReal
            · dsimp [r]; conv_lhs => arg 1; rw [pmf_eq_ofReal_toReal (pStar x) y]
              rw [← ENNReal.ofReal_mul ENNReal.toReal_nonneg, mul_div_cancel₀ _ hpos.ne']
            · have h0 : pStar x y = 0 := by
                rw [pmf_eq_ofReal_toReal, le_antisymm (not_lt.mp hpos) ENNReal.toReal_nonneg,
                  ENNReal.ofReal_zero]
              simp [h0]
          calc ∑ y : Y, pStar x y * r b (x, y)
              ≤ ∑ y : Y, ENNReal.ofReal (b.2 x y) := Finset.sum_le_sum fun y _ ↦ hterm y
            _ = ENNReal.ofReal (∑ y : Y, b.2 x y) :=
                (ENNReal.ofReal_sum_of_nonneg fun y _ ↦
                  IsL1CondBracket.nonneg_upper_of_mem hp_b x y).symm
            _ ≤ ENNReal.ofReal (1 + ε) :=
                ENNReal.ofReal_le_ofReal (hbr.sum_upper_le_one_add hp_b x)
      _ = ENNReal.ofReal (1 + ε) := by simp
      _ ≤ ENNReal.ofReal (Real.exp ε) :=
          ENNReal.ofReal_le_ofReal (by linarith [Real.add_one_le_exp ε])
  obtain ⟨E, hE, hPreal, hPE, hωE⟩ := pruned_markov_cover_bound ν pStar hpStar hdata hlaw
    hcov r (fun _ _ ↦ ε) hr_meas hr_int hδ
  refine ⟨E, hE, hPreal, hPE, fun ω hω ↦ ?_⟩
  obtain ⟨hpStar_pos, hcov_ω⟩ := hωE ω hω
  refine ⟨hpStar_pos, fun p hp hp_pos ↦ ?_⟩
  obtain ⟨b, _, _, hbp, k, hk_pos, hcard, hlt⟩ := hcov_ω p hp
  have _ := hε
  simpa [Finset.sum_const, nsmul_eq_mul] using sum_log_le_of_prod_lt
    (fun i ↦ div_pos (hp_pos i) (hpStar_pos i))
    (fun i ↦ ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (hbp _ _).2 (hpStar_pos i).le))
    hk_pos hcard hδ hlt

private lemma sqrt_sub_sq_eq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (√a - √b) ^ 2 = a + b - 2 * (√a * √b) := by ring_nf; rw [Real.sq_sqrt ha, Real.sq_sqrt hb]

private lemma sq_sqrt_sub_sqrt_le_two_mul_sq_add {a b c : ℝ} :
    (√a - √c) ^ 2 ≤ 2 * (√a - √b) ^ 2 + 2 * (√b - √c) ^ 2 := by
  rw [show (√a - √c) ^ 2 = ((√a - √b) + (√b - √c)) ^ 2 by ring]
  nlinarith [sq_nonneg ((√a - √b) - (√b - √c))]

private lemma sq_sqrt_sub_sqrt_le_abs_sub {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (√a - √b) ^ 2 ≤ |a - b| := by
  have hle : |√a - √b| ≤ √(|a - b|) := by
    wlog hab : b ≤ a generalizing a b
    · rw [abs_sub_comm, abs_sub_comm a b]; exact this hb ha (le_of_not_ge hab)
    have hdiff : 0 ≤ √a - √b := sub_nonneg.mpr (Real.sqrt_le_sqrt hab)
    rw [abs_of_nonneg hdiff, abs_of_nonneg (sub_nonneg.mpr hab)]
    refine Real.le_sqrt_of_sq_le ?_
    calc (√a - √b) ^ 2 ≤ (√a - √b) * (√a + √b) := by
          rw [sq]; exact mul_le_mul_of_nonneg_left (by linarith [Real.sqrt_nonneg b]) hdiff
      _ = a - b := by ring_nf; rw [Real.sq_sqrt ha, Real.sq_sqrt hb]
  calc (√a - √b) ^ 2 = |√a - √b| ^ 2 := (sq_abs _).symm
    _ ≤ (√(|a - b|)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hle 2
    _ = |a - b| := Real.sq_sqrt (abs_nonneg _)

private lemma integrable_sum_sq_sqrt_sub {X Y : Type*} [MeasurableSpace X] [Fintype Y]
    (ν : Measure X) [IsProbabilityMeasure ν] {f g : X → Y → ℝ}
    (hf_meas : ∀ y, Measurable (fun x ↦ f x y)) (hg_meas : ∀ y, Measurable (fun x ↦ g x y))
    (hf_nn : ∀ x y, 0 ≤ f x y) (hg_nn : ∀ x y, 0 ≤ g x y)
    (C : ℝ) (hbound : ∀ x, ∑ y : Y, (f x y + g x y) ≤ C) :
    Integrable (fun x ↦ ∑ y : Y, (√(f x y) - √(g x y)) ^ 2) ν := by
  have hm : Measurable (fun x ↦ ∑ y : Y, (√(f x y) - √(g x y)) ^ 2) :=
    Finset.measurable_sum _ fun y _ ↦ ((hf_meas y).sqrt.sub (hg_meas y).sqrt).pow_const 2
  refine Integrable.of_bound hm.aestronglyMeasurable C (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (Finset.sum_nonneg fun y _ ↦ sq_nonneg _)]
  calc ∑ y : Y, (√(f x y) - √(g x y)) ^ 2
      ≤ ∑ y : Y, (f x y + g x y) := Finset.sum_le_sum fun y _ ↦ by
        rw [sqrt_sub_sq_eq (hf_nn x y) (hg_nn x y)]
        linarith [show 0 ≤ 2 * (√(f x y) * √(g x y)) by positivity]
    _ ≤ C := hbound x

private lemma sq_sum_abs_sub_le_four_mul_hellinger {Y : Type*} [Fintype Y]
    {p q : Y → ℝ} (hp : ∀ y, 0 ≤ p y) (hq : ∀ y, 0 ≤ q y)
    (hpsum : ∑ y : Y, p y = 1) (hqsum : ∑ y : Y, q y = 1) :
    (∑ y : Y, |p y - q y|) ^ 2 ≤ 4 * ∑ y : Y, (√(q y) - √(p y)) ^ 2 := by
  have hfactor : ∀ y : Y, |p y - q y| = |√(q y) - √(p y)| * (√(p y) + √(q y)) := fun y ↦ by
    have hdiff : p y - q y = (√(p y) - √(q y)) * (√(p y) + √(q y)) := by
      have hsq : √(p y) ^ 2 - √(q y) ^ 2 = (√(p y) - √(q y)) * (√(p y) + √(q y)) := by ring
      rwa [Real.sq_sqrt (hp y), Real.sq_sqrt (hq y)] at hsq
    rw [hdiff, abs_mul, abs_sub_comm (√(p y)) (√(q y)),
      abs_of_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  have hsum_add : ∑ y : Y, (√(p y) + √(q y)) ^ 2 ≤ 4 := calc
    ∑ y : Y, (√(p y) + √(q y)) ^ 2 ≤ ∑ y : Y, (2 * p y + 2 * q y) :=
      Finset.sum_le_sum fun y _ ↦ by
        have h1 : (√(p y) + √(q y)) ^ 2 ≤ 2 * √(p y) ^ 2 + 2 * √(q y) ^ 2 := by
          nlinarith [sq_nonneg (√(p y) - √(q y))]
        rwa [Real.sq_sqrt (hp y), Real.sq_sqrt (hq y)] at h1
    _ = 2 * (∑ y : Y, p y) + 2 * (∑ y : Y, q y) := by
        simp [Finset.sum_add_distrib, Finset.mul_sum]
    _ = 4 := by rw [hpsum, hqsum]; norm_num
  calc (∑ y : Y, |p y - q y|) ^ 2
      = (∑ y : Y, |√(q y) - √(p y)| * (√(p y) + √(q y))) ^ 2 := by
        congr 1; exact Finset.sum_congr rfl fun y _ ↦ hfactor y
    _ ≤ (∑ y : Y, |√(q y) - √(p y)| ^ 2) * (∑ y : Y, (√(p y) + √(q y)) ^ 2) :=
        Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ = (∑ y : Y, (√(q y) - √(p y)) ^ 2) * (∑ y : Y, (√(p y) + √(q y)) ^ 2) := by simp_rw [sq_abs]
    _ ≤ (∑ y : Y, (√(q y) - √(p y)) ^ 2) * 4 :=
        mul_le_mul_of_nonneg_left hsum_add (Finset.sum_nonneg fun y _ ↦ sq_nonneg _)
    _ = 4 * ∑ y : Y, (√(q y) - √(p y)) ^ 2 := mul_comm _ _

private lemma lintegral_sqrt_bracket_le {X : Type*} {Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [Fintype Y] [MeasurableSingletonClass Y]
    (ν : Measure X) [IsProbabilityMeasure ν] (pStar : X → PMF Y)
    (hpStar : ∀ y, Measurable (fun x ↦ (pStar x y).toReal)) {g₁ g₂ : X → Y → ℝ} {ε : ℝ}
    (hbr : IsL1CondBracket ε g₁ g₂) (hg₂_meas : ∀ y, Measurable (fun x ↦ g₂ x y))
    {p_b : X → PMF Y} (hp_b : ∀ x y, g₁ x y ≤ (p_b x y).toReal ∧ (p_b x y).toReal ≤ g₂ x y) :
    let r : X × Y → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (√(g₂ z.1 z.2 / (pStar z.1 z.2).toReal))
    let h_b : X → ℝ := fun x ↦ ∑ y : Y, (√((pStar x y).toReal) - √(g₂ x y)) ^ 2
    ∫⁻ xy, r xy ∂condSampleMeasure ν pStar hpStar ≤
      ENNReal.ofReal (Real.exp (ε / 2 - (1 / 2) * ∫ x, h_b x ∂ν)) := by
  intro r h_b
  have hg₂_nn := IsL1CondBracket.nonneg_upper_of_mem hp_b
  have hg₂_sum := hbr.sum_upper_le_one_add hp_b
  have hr_meas : Measurable r :=
    ((measurable_prod_of_coord hg₂_meas).div
      (measurable_prod_of_coord hpStar)).sqrt.ennreal_ofReal
  let s_b : X → ℝ := fun x ↦ ∑ y : Y, √((pStar x y).toReal) * √(g₂ x y)
  have hh_int : Integrable h_b ν := integrable_sum_sq_sqrt_sub ν hpStar hg₂_meas
    (fun _ _ ↦ ENNReal.toReal_nonneg) hg₂_nn (2 + ε) fun x ↦ by
      rw [Finset.sum_add_distrib, sum_pmf_toReal_eq_one (pStar x)]; linarith [hg₂_sum x]
  have hs_int : Integrable s_b ν := by
    have hm : Measurable s_b :=
      Finset.measurable_sum _ fun y _ ↦ (hpStar y).sqrt.mul (hg₂_meas y).sqrt
    refine Integrable.of_bound hm.aestronglyMeasurable (1 + ε / 2)
      (Filter.Eventually.of_forall ?_)
    intro x; rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity)]
    have h2 : 2 * s_b x ≤ 2 + ε := calc
      2 * s_b x = ∑ y : Y, 2 * (√((pStar x y).toReal) * √(g₂ x y)) := Finset.mul_sum ..
      _ ≤ ∑ y : Y, ((pStar x y).toReal + g₂ x y) := Finset.sum_le_sum fun y _ ↦ by
          linarith [sq_nonneg (√((pStar x y).toReal) - √(g₂ x y)),
            sqrt_sub_sq_eq (ENNReal.toReal_nonneg : 0 ≤ (pStar x y).toReal) (hg₂_nn x y)]
      _ = (∑ y : Y, (pStar x y).toReal) + (∑ y : Y, g₂ x y) := Finset.sum_add_distrib
      _ ≤ 1 + (1 + ε) := add_le_add (sum_pmf_toReal_eq_one (pStar x)).le (hg₂_sum x)
      _ = 2 + ε := by ring
    linarith
  rw [lintegral_condSampleMeasure ν pStar hpStar hr_meas]
  have hpt : ∀ x, ∑ y : Y, pStar x y * r (x, y) = ENNReal.ofReal (s_b x) := fun x ↦ by
    have hterm : ∀ y : Y,
        pStar x y * r (x, y) = ENNReal.ofReal (√((pStar x y).toReal) * √(g₂ x y)) := fun y ↦ by
      by_cases hpos : 0 < (pStar x y).toReal
      · dsimp [r]; conv_lhs => arg 1; rw [pmf_eq_ofReal_toReal (pStar x) y]
        rw [← ENNReal.ofReal_mul ENNReal.toReal_nonneg]; congr 1
        rw [Real.sqrt_div (hg₂_nn x y)]
        conv_lhs => arg 1; rw [(Real.mul_self_sqrt ENNReal.toReal_nonneg).symm]
        field_simp [(Real.sqrt_pos.mpr hpos).ne']
      · have hpmf0 : pStar x y = 0 := by
          rw [pmf_eq_ofReal_toReal, le_antisymm (not_lt.mp hpos) ENNReal.toReal_nonneg,
            ENNReal.ofReal_zero]
        simp [hpmf0]
    rw [Finset.sum_congr rfl fun y _ ↦ hterm y,
      ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]
  rw [lintegral_congr hpt, ← ofReal_integral_eq_lintegral_ofReal hs_int
    (Filter.Eventually.of_forall fun _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h_id : ∀ x, s_b x ≤ 1 + ε / 2 - (1 / 2) * h_b x := fun x ↦ by
    have hid : h_b x = (∑ y : Y, (pStar x y).toReal) + (∑ y : Y, g₂ x y) - 2 * s_b x := by
      calc h_b x = ∑ y : Y,
              ((pStar x y).toReal + g₂ x y - 2 * (√((pStar x y).toReal) * √(g₂ x y))) :=
            Finset.sum_congr rfl fun y _ ↦ sqrt_sub_sq_eq ENNReal.toReal_nonneg (hg₂_nn x y)
        _ = (∑ y : Y, (pStar x y).toReal) + (∑ y : Y, g₂ x y) - 2 * s_b x := by
            simp [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum, s_b]
    rw [sum_pmf_toReal_eq_one (pStar x)] at hid; linarith [hg₂_sum x]
  calc ∫ x, s_b x ∂ν ≤ ∫ x, (1 + ε / 2 - (1 / 2) * h_b x) ∂ν :=
        integral_mono hs_int ((integrable_const _).sub (hh_int.const_mul _)) h_id
    _ = (ε / 2 - (1 / 2) * ∫ x, h_b x ∂ν) + 1 := by
        rw [integral_sub (integrable_const _) (hh_int.const_mul _),
          integral_const_mul, integral_const]; simp; ring
    _ ≤ Real.exp (ε / 2 - (1 / 2) * ∫ x, h_b x ∂ν) := Real.add_one_le_exp _

private lemma bracket_hellinger_and_tv_single {X : Type*} {Y : Type*}
    [MeasurableSpace X] [Fintype Y] (ν : Measure X) [IsProbabilityMeasure ν]
    (pStar p : X → PMF Y) (hpStar : ∀ y, Measurable (fun x ↦ (pStar x y).toReal))
    (hp_meas : ∀ y, Measurable (fun x ↦ (p x y).toReal))
    {ε : ℝ} {b : (X → Y → ℝ) × (X → Y → ℝ)} (hbr : IsL1CondBracket ε b.1 b.2)
    (hb_meas : ∀ y, Measurable (fun x ↦ b.2 x y))
    (hbp : ∀ x y, b.1 x y ≤ (p x y).toReal ∧ (p x y).toReal ≤ b.2 x y) :
    (∫ x, ∑ y : Y, (√((pStar x y).toReal) - √((p x y).toReal)) ^ 2 ∂ν ≤
      2 * ∫ x, ∑ y : Y, (√((pStar x y).toReal) - √(b.2 x y)) ^ 2 ∂ν + 2 * ε) ∧
    (∫ x, (∑ y : Y, |(p x y).toReal - (pStar x y).toReal|) ^ 2 ∂ν ≤
      4 * ∫ x, ∑ y : Y, (√((pStar x y).toReal) - √((p x y).toReal)) ^ 2 ∂ν) := by
  have hp_int := integrable_sum_sq_sqrt_sub ν hpStar hp_meas
    (fun _ _ ↦ ENNReal.toReal_nonneg) (fun _ _ ↦ ENNReal.toReal_nonneg) 2 fun x ↦ by
      rw [Finset.sum_add_distrib, sum_pmf_toReal_eq_one (pStar x), sum_pmf_toReal_eq_one (p x)]
      norm_num
  have h_b_int := integrable_sum_sq_sqrt_sub ν hpStar hb_meas
    (fun _ _ ↦ ENNReal.toReal_nonneg) (IsL1CondBracket.nonneg_upper_of_mem hbp) (2 + ε) fun x ↦ by
      rw [Finset.sum_add_distrib, sum_pmf_toReal_eq_one (pStar x)]
      linarith [hbr.sum_upper_le_one_add hbp x]
  have hbp_int := integrable_sum_sq_sqrt_sub ν hb_meas hp_meas
    (IsL1CondBracket.nonneg_upper_of_mem hbp) (fun _ _ ↦ ENNReal.toReal_nonneg) (2 + ε) fun x ↦ by
      rw [Finset.sum_add_distrib, sum_pmf_toReal_eq_one (p x)]
      linarith [hbr.sum_upper_le_one_add hbp x]
  have hbp_le_eps : ∫ x, ∑ y : Y, (√(b.2 x y) - √((p x y).toReal)) ^ 2 ∂ν ≤ ε := by
    have hpt : ∀ x, ∑ y : Y, (√(b.2 x y) - √((p x y).toReal)) ^ 2 ≤ ε := fun x ↦ by
      calc ∑ y : Y, (√(b.2 x y) - √((p x y).toReal)) ^ 2
          ≤ ∑ y : Y, |b.2 x y - (p x y).toReal| := Finset.sum_le_sum fun y _ ↦
            sq_sqrt_sub_sqrt_le_abs_sub (IsL1CondBracket.nonneg_upper_of_mem hbp x y)
              ENNReal.toReal_nonneg
        _ = ∑ y : Y, (b.2 x y - (p x y).toReal) := Finset.sum_congr rfl fun y _ ↦
            abs_of_nonneg (sub_nonneg.mpr (hbp x y).2)
        _ ≤ ∑ y : Y, (b.2 x y - b.1 x y) :=
            Finset.sum_le_sum fun y _ ↦ sub_le_sub_left (hbp x y).1 _
        _ ≤ ε := hbr.2 x
    exact (integral_mono hbp_int (integrable_const ε) hpt).trans_eq (by simp)
  have hhell : ∫ x, ∑ y : Y, (√((pStar x y).toReal) - √((p x y).toReal)) ^ 2 ∂ν ≤
      2 * ∫ x, ∑ y : Y, (√((pStar x y).toReal) - √(b.2 x y)) ^ 2 ∂ν + 2 * ε := by
    calc
      ∫ x, ∑ y : Y, (√((pStar x y).toReal) - √((p x y).toReal)) ^ 2 ∂ν
          ≤ ∫ x, (2 * ∑ y : Y, (√((pStar x y).toReal) - √(b.2 x y)) ^ 2 +
              2 * ∑ y : Y, (√(b.2 x y) - √((p x y).toReal)) ^ 2) ∂ν := by
            refine integral_mono hp_int
              ((h_b_int.const_mul 2).add (hbp_int.const_mul 2)) fun x ↦ ?_
            dsimp only
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            exact Finset.sum_le_sum fun y _ ↦ sq_sqrt_sub_sqrt_le_two_mul_sq_add
      _ = 2 * ∫ x, ∑ y : Y, (√((pStar x y).toReal) - √(b.2 x y)) ^ 2 ∂ν +
            2 * ∫ x, ∑ y : Y, (√(b.2 x y) - √((p x y).toReal)) ^ 2 ∂ν := by
          rw [integral_add (h_b_int.const_mul 2) (hbp_int.const_mul 2),
            integral_const_mul, integral_const_mul]
      _ ≤ 2 * ∫ x, ∑ y : Y, (√((pStar x y).toReal) - √(b.2 x y)) ^ 2 ∂ν + 2 * ε := by linarith
  have htv_int : Integrable (fun x ↦ (∑ y : Y, |(p x y).toReal - (pStar x y).toReal|) ^ 2) ν := by
    have hm : Measurable (fun x ↦ (∑ y : Y, |(p x y).toReal - (pStar x y).toReal|) ^ 2) :=
      (Finset.measurable_sum _ fun y _ ↦
        continuous_abs.measurable.comp ((hp_meas y).sub (hpStar y))).pow_const 2
    refine Integrable.of_bound hm.aestronglyMeasurable 4 (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    calc (∑ y : Y, |(p x y).toReal - (pStar x y).toReal|) ^ 2
        ≤ (∑ y : Y, ((p x y).toReal + (pStar x y).toReal)) ^ 2 :=
          pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
            (Finset.sum_le_sum fun y _ ↦ (abs_sub _ _).trans_eq (by
              rw [abs_of_nonneg ENNReal.toReal_nonneg, abs_of_nonneg ENNReal.toReal_nonneg])) 2
      _ = 4 := by
          rw [Finset.sum_add_distrib, sum_pmf_toReal_eq_one (p x),
            sum_pmf_toReal_eq_one (pStar x)]; norm_num
  have htv : ∫ x, (∑ y : Y, |(p x y).toReal - (pStar x y).toReal|) ^ 2 ∂ν ≤
      4 * ∫ x, ∑ y : Y, (√((pStar x y).toReal) - √((p x y).toReal)) ^ 2 ∂ν := by
    calc
      ∫ x, (∑ y : Y, |(p x y).toReal - (pStar x y).toReal|) ^ 2 ∂ν
          ≤ ∫ x, 4 * ∑ y : Y, (√((pStar x y).toReal) - √((p x y).toReal)) ^ 2 ∂ν := by
            refine integral_mono htv_int (hp_int.const_mul 4) fun x ↦ ?_
            exact sq_sum_abs_sub_le_four_mul_hellinger (fun _ ↦ ENNReal.toReal_nonneg)
              (fun _ ↦ ENNReal.toReal_nonneg) (sum_pmf_toReal_eq_one (p x))
              (sum_pmf_toReal_eq_one (pStar x))
      _ = 4 * ∫ x, ∑ y : Y, (√((pStar x y).toReal) - √((p x y).toReal)) ^ 2 ∂ν :=
          integral_const_mul 4 _
  exact ⟨hhell, htv⟩

/-- **Bracketed conditional MLE Hellinger and squared $L^1$ TV risk bounds (explicit cover):**
Under the same hypotheses as `ProbabilityTheory.bracketedMLE_logLik_le_of_cover`, with
`P`-probability at least `1 - δ`, the true conditional law `pStar` is positive on all observed
pairs and every measurable `p ∈ 𝒢` positive on the sample satisfies both the integrated squared
Hellinger and integrated squared total-variation bounds in terms of the empirical log-likelihood
ratio. -/
theorem bracketedMLE_hellinger_tv_le_of_cover
    {ι : Type w} [Fintype ι] {X : Type u} {Y : Type v} {Ω : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [Fintype Y] [MeasurableSingletonClass Y]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (ν : ι → Measure X) [∀ i, IsProbabilityMeasure (ν i)]
    (pStar : X → PMF Y) (hpStar : ∀ y, Measurable (fun x ↦ (pStar x y).toReal))
    {data : Ω → ι → X × Y} (hdata : Measurable data)
    (hlaw : P.map data = Measure.pi (fun i ↦ condSampleMeasure (ν i) pStar hpStar))
    {𝒢 : Set (X → PMF Y)} {ε : ℝ} (hε : 0 ≤ ε)
    {F : Finset ((X → Y → ℝ) × (X → Y → ℝ))} (hcov : IsCondBracketingCover 𝒢 ε F)
    (hmeas : ∀ b ∈ F, ∀ y, Measurable (fun x ↦ b.2 x y)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ E : Set Ω, MeasurableSet E ∧ 1 - δ ≤ P.real E ∧ 1 - ENNReal.ofReal δ ≤ P E ∧
      ∀ ω ∈ E, (∀ i : ι, 0 < (pStar (data ω i).1 (data ω i).2).toReal) ∧
        ∀ p ∈ 𝒢, (∀ y, Measurable (fun x ↦ (p x y).toReal)) →
          (∀ i : ι, 0 < (p (data ω i).1 (data ω i).2).toReal) →
          (∑ i : ι, ∫ x, ∑ y : Y,
              (√((pStar x y).toReal) - √((p x y).toReal)) ^ 2 ∂(ν i) ≤
            2 * ∑ i : ι, Real.log ((pStar (data ω i).1 (data ω i).2).toReal /
                (p (data ω i).1 (data ω i).2).toReal) +
              4 * (Fintype.card ι : ℝ) * ε + 4 * Real.log ((F.card : ℝ) / δ)) ∧
          (∑ i : ι, ∫ x, (∑ y : Y, |(p x y).toReal - (pStar x y).toReal|) ^ 2 ∂(ν i) ≤
            8 * ∑ i : ι, Real.log ((pStar (data ω i).1 (data ω i).2).toReal /
                (p (data ω i).1 (data ω i).2).toReal) +
              16 * (Fintype.card ι : ℝ) * ε + 16 * Real.log ((F.card : ℝ) / δ)) := by
  let h_b : ((X → Y → ℝ) × (X → Y → ℝ)) → X → ℝ := fun b x ↦
    ∑ y : Y, (√((pStar x y).toReal) - √(b.2 x y)) ^ 2
  let M : ((X → Y → ℝ) × (X → Y → ℝ)) → ℝ := fun b ↦ ∑ i : ι, ∫ x, h_b b x ∂(ν i)
  let r : ((X → Y → ℝ) × (X → Y → ℝ)) → X × Y → ℝ≥0∞ := fun b z ↦
    ENNReal.ofReal (√(b.2 z.1 z.2 / (pStar z.1 z.2).toReal))
  let m : ((X → Y → ℝ) × (X → Y → ℝ)) → ι → ℝ := fun b i ↦
    ε / 2 - (1 / 2) * ∫ x, h_b b x ∂(ν i)
  obtain ⟨E, hE, hPreal, hPE, hωE⟩ := pruned_markov_cover_bound ν pStar hpStar hdata hlaw hcov r m
    (fun b hb _ ↦ ((measurable_prod_of_coord (hmeas b hb)).div
      (measurable_prod_of_coord hpStar)).sqrt.ennreal_ofReal)
    (fun b hb hbr ⟨_, _, hp_b⟩ i ↦
      lintegral_sqrt_bracket_le (ν i) pStar hpStar hbr (hmeas b hb) hp_b)
    hδ
  refine ⟨E, hE, hPreal, hPE, fun ω hω ↦ ?_⟩
  obtain ⟨hpStar_pos, hcov_ω⟩ := hωE ω hω
  refine ⟨hpStar_pos, fun p hp hp_meas hp_pos ↦ ?_⟩
  obtain ⟨b, hbF, hbr, hbp, k, hk_pos, hcard, hlt⟩ := hcov_ω p hp
  let ratio : ι → ℝ := fun i ↦
    (p (data ω i).1 (data ω i).2).toReal / (pStar (data ω i).1 (data ω i).2).toReal
  have hratio_pos : ∀ i : ι, 0 < ratio i := fun i ↦ div_pos (hp_pos i) (hpStar_pos i)
  have hsqrt_le := sum_log_le_of_prod_lt (fun i ↦ Real.sqrt_pos.mpr (hratio_pos i))
    (fun i ↦ ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt
      (div_le_div_of_nonneg_right (hbp _ _).2 (hpStar_pos i).le)))
    hk_pos hcard hδ hlt
  have hlog_sqrt : ∑ i : ι, Real.log (√(ratio i)) =
      -(1 / 2 : ℝ) * ∑ i : ι, Real.log ((pStar (data ω i).1 (data ω i).2).toReal /
        (p (data ω i).1 (data ω i).2).toReal) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.log_sqrt (hratio_pos i).le]; dsimp [ratio]
    rw [Real.log_div (hp_pos i).ne' (hpStar_pos i).ne',
      Real.log_div (hpStar_pos i).ne' (hp_pos i).ne']; ring
  have hm_sum : ∑ i : ι, m b i = (Fintype.card ι : ℝ) * (ε / 2) - (1 / 2) * M b := by
    simp [m, M, Finset.sum_sub_distrib, Finset.mul_sum]
  have hM_le : M b ≤ ∑ i : ι, Real.log ((pStar (data ω i).1 (data ω i).2).toReal /
          (p (data ω i).1 (data ω i).2).toReal) +
        (Fintype.card ι : ℝ) * ε + 2 * Real.log ((F.card : ℝ) / δ) := by
    rw [hlog_sqrt, hm_sum] at hsqrt_le; linarith
  have hsingle := fun i ↦ bracket_hellinger_and_tv_single (ν i) pStar p hpStar hp_meas
    hbr (hmeas b hbF) hbp
  have _ := hε
  have hhell_sum :
      ∑ i : ι, ∫ x, ∑ y : Y, (√((pStar x y).toReal) - √((p x y).toReal)) ^ 2 ∂(ν i) ≤
        2 * ∑ i : ι, Real.log ((pStar (data ω i).1 (data ω i).2).toReal /
            (p (data ω i).1 (data ω i).2).toReal) +
          4 * (Fintype.card ι : ℝ) * ε + 4 * Real.log ((F.card : ℝ) / δ) := calc
    ∑ i : ι, ∫ x, ∑ y : Y, (√((pStar x y).toReal) - √((p x y).toReal)) ^ 2 ∂(ν i)
        ≤ ∑ i : ι, (2 * ∫ x, h_b b x ∂(ν i) + 2 * ε) := Finset.sum_le_sum fun i _ ↦ (hsingle i).1
    _ = 2 * M b + 2 * (Fintype.card ι : ℝ) * ε := by
        simp [M, Finset.sum_add_distrib, Finset.mul_sum]; ring
    _ ≤ _ := by linarith [hM_le]
  have htv_sum :
      ∑ i : ι, ∫ x, (∑ y : Y, |(p x y).toReal - (pStar x y).toReal|) ^ 2 ∂(ν i) ≤
        4 * ∑ i : ι, ∫ x, ∑ y : Y, (√((pStar x y).toReal) - √((p x y).toReal)) ^ 2 ∂(ν i) := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ ↦ (hsingle i).2
  exact ⟨hhell_sum, htv_sum.trans (by linarith [hhell_sum])⟩

/-- **Bracketed conditional MLE log-likelihood deviation bound (countable domain):**
Under a countable discrete-measurable covariate space `X` and finite bracketing number
`condBracketingNumber 𝒢 ε ≠ ⊤`, no explicit measurability hypotheses are needed and the cover
cardinality is given by `(condBracketingNumber 𝒢 ε).toNat`. -/
theorem bracketedMLE_logLik_le
    {ι : Type w} [Fintype ι] {X : Type u} {Y : Type v} {Ω : Type*}
    [MeasurableSpace X] [Countable X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [Fintype Y] [MeasurableSingletonClass Y]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (ν : ι → Measure X) [∀ i, IsProbabilityMeasure (ν i)] (pStar : X → PMF Y)
    {data : Ω → ι → X × Y} (hdata : Measurable data)
    (hlaw : P.map data = Measure.pi (fun i ↦
      condSampleMeasure (ν i) pStar (fun _ ↦ measurable_of_countable _)))
    {𝒢 : Set (X → PMF Y)} {ε : ℝ} (hε : 0 ≤ ε)
    (hfin : condBracketingNumber 𝒢 ε ≠ ⊤) {δ : ℝ} (hδ : 0 < δ) :
    ∃ E : Set Ω, MeasurableSet E ∧ 1 - δ ≤ P.real E ∧ 1 - ENNReal.ofReal δ ≤ P E ∧
      ∀ ω ∈ E, (∀ i : ι, 0 < (pStar (data ω i).1 (data ω i).2).toReal) ∧
        ∀ p ∈ 𝒢, (∀ i : ι, 0 < (p (data ω i).1 (data ω i).2).toReal) →
          ∑ i : ι, Real.log ((p (data ω i).1 (data ω i).2).toReal /
              (pStar (data ω i).1 (data ω i).2).toReal) ≤
            (Fintype.card ι : ℝ) * ε +
              Real.log (((condBracketingNumber 𝒢 ε).toNat : ℝ) / δ) := by
  obtain ⟨F, hcov, hcard⟩ := exists_isCondBracketingCover_of_ne_top hfin
  have htoNat : F.card = (condBracketingNumber 𝒢 ε).toNat := by rw [← hcard, ENat.toNat_natCast]
  obtain ⟨E, hE, hPreal, hPE, hω⟩ := bracketedMLE_logLik_le_of_cover ν pStar
    (fun _ ↦ measurable_of_countable _) hdata hlaw hε hcov
    (fun _ _ _ ↦ measurable_of_countable _) hδ
  exact ⟨E, hE, hPreal, hPE, by simpa only [htoNat] using hω⟩

/-- **Bracketed conditional MLE Hellinger and squared $L^1$ TV risk bounds (countable domain):**
Countable-domain version of `ProbabilityTheory.bracketedMLE_hellinger_tv_le_of_cover` using
`(condBracketingNumber 𝒢 ε).toNat` without measurability hypotheses on `pStar`, `p`, or the
bracketing endpoints. -/
theorem bracketedMLE_hellinger_tv_le
    {ι : Type w} [Fintype ι] {X : Type u} {Y : Type v} {Ω : Type*}
    [MeasurableSpace X] [Countable X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [Fintype Y] [MeasurableSingletonClass Y]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (ν : ι → Measure X) [∀ i, IsProbabilityMeasure (ν i)] (pStar : X → PMF Y)
    {data : Ω → ι → X × Y} (hdata : Measurable data)
    (hlaw : P.map data = Measure.pi (fun i ↦
      condSampleMeasure (ν i) pStar (fun _ ↦ measurable_of_countable _)))
    {𝒢 : Set (X → PMF Y)} {ε : ℝ} (hε : 0 ≤ ε)
    (hfin : condBracketingNumber 𝒢 ε ≠ ⊤) {δ : ℝ} (hδ : 0 < δ) :
    ∃ E : Set Ω, MeasurableSet E ∧ 1 - δ ≤ P.real E ∧ 1 - ENNReal.ofReal δ ≤ P E ∧
      ∀ ω ∈ E, (∀ i : ι, 0 < (pStar (data ω i).1 (data ω i).2).toReal) ∧
        ∀ p ∈ 𝒢, (∀ i : ι, 0 < (p (data ω i).1 (data ω i).2).toReal) →
          (∑ i : ι, ∫ x, ∑ y : Y,
              (√((pStar x y).toReal) - √((p x y).toReal)) ^ 2 ∂(ν i) ≤
            2 * ∑ i : ι, Real.log ((pStar (data ω i).1 (data ω i).2).toReal /
                (p (data ω i).1 (data ω i).2).toReal) +
              4 * (Fintype.card ι : ℝ) * ε +
              4 * Real.log (((condBracketingNumber 𝒢 ε).toNat : ℝ) / δ)) ∧
          (∑ i : ι, ∫ x, (∑ y : Y, |(p x y).toReal - (pStar x y).toReal|) ^ 2 ∂(ν i) ≤
            8 * ∑ i : ι, Real.log ((pStar (data ω i).1 (data ω i).2).toReal /
                (p (data ω i).1 (data ω i).2).toReal) +
              16 * (Fintype.card ι : ℝ) * ε +
              16 * Real.log (((condBracketingNumber 𝒢 ε).toNat : ℝ) / δ)) := by
  obtain ⟨F, hcov, hcard⟩ := exists_isCondBracketingCover_of_ne_top hfin
  have htoNat : F.card = (condBracketingNumber 𝒢 ε).toNat := by rw [← hcard, ENat.toNat_natCast]
  obtain ⟨E, hE, hPreal, hPE, hω⟩ := bracketedMLE_hellinger_tv_le_of_cover ν pStar
    (fun _ ↦ measurable_of_countable _) hdata hlaw hε hcov
    (fun _ _ _ ↦ measurable_of_countable _) hδ
  refine ⟨E, hE, hPreal, hPE, fun ω hωE ↦ ?_⟩
  obtain ⟨hpStar, hbound⟩ := hω ω hωE
  exact ⟨hpStar, fun p hp hp_pos ↦ by
    simpa only [htoNat] using hbound p hp (fun _ ↦ measurable_of_countable _) hp_pos⟩

end BracketedMLEBounds

/-! ### Exact `Bool` witnesses, threshold sharpness, and non-vacuity -/

section Witnesses

private lemma bool_quarter_approx (q : PMF Bool) :
    |(q true).toReal - (if (q true).toReal ≤ 1 / 2 then (1 / 4 : ℝ) else 3 / 4)| ≤ 1 / 4 := by
  have h0 : 0 ≤ (q true).toReal := ENNReal.toReal_nonneg
  have h1 : (q true).toReal ≤ 1 := by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top (q.coe_le_one true)
  split_ifs <;> exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma not_cover_both_pure_bool {X : Type*} {ε : ℝ} (hε : ε < 2) (x₀ : X)
    {b : (X → Bool → ℝ) × (X → Bool → ℝ)} (hb : IsL1CondBracket ε b.1 b.2)
    (hfalse : ∀ y, b.1 x₀ y ≤ (PMF.pure false y).toReal ∧ (PMF.pure false y).toReal ≤ b.2 x₀ y)
    (htrue : ∀ y, b.1 x₀ y ≤ (PMF.pure true y).toReal ∧ (PMF.pure true y).toReal ≤ b.2 x₀ y) :
    False := by
  have hf1 : 1 ≤ b.2 x₀ false := by simpa using (hfalse false).2
  have hf0 : b.1 x₀ false ≤ 0 := by simpa using (htrue false).1
  have ht1 : 1 ≤ b.2 x₀ true := by simpa using (htrue true).2
  have ht0 : b.1 x₀ true ≤ 0 := by simpa using (hfalse true).1
  have hwidth := hb.2 x₀; simp only [Fintype.sum_bool] at hwidth; linarith

private lemma two_le_card_of_cover_pure_bool {X : Type*} (𝒢 : Set (X → PMF Bool))
    {ε : ℝ} (hε : ε < 2) (x₀ : X) (p₀ p₁ : X → PMF Bool) (hp₀ : p₀ ∈ 𝒢) (hp₁ : p₁ ∈ 𝒢)
    (hp₀_val : p₀ x₀ = PMF.pure false) (hp₁_val : p₁ x₀ = PMF.pure true)
    {F : Finset ((X → Bool → ℝ) × (X → Bool → ℝ))} (hcov : IsCondBracketingCover 𝒢 ε F) :
    2 ≤ F.card := by
  obtain ⟨b₀, hb₀, h0⟩ := hcov.2 p₀ hp₀; obtain ⟨b₁, hb₁, h1⟩ := hcov.2 p₁ hp₁
  have hne : b₀ ≠ b₁ := by
    intro heq; subst heq
    exact not_cover_both_pure_bool hε x₀ (hcov.1 b₀ hb₀)
      (fun y ↦ by simpa [hp₀_val] using h0 x₀ y) (fun y ↦ by simpa [hp₁_val] using h1 x₀ y)
  exact Finset.one_lt_card.mpr ⟨b₀, hb₀, b₁, hb₁, hne⟩

/-- Exact conditional bracketing number of the full Bernoulli class on `Unit` at width `ε = 1`:
`condBracketingNumber (Set.univ : Set (Unit → PMF Bool)) 1 = 2`. -/
theorem condBracketingNumber_unit_bool_univ_one :
    condBracketingNumber (Set.univ : Set (Unit → PMF Bool)) 1 = 2 := by
  classical
  have hle : condBracketingNumber (Set.univ : Set (Unit → PMF Bool)) 1 ≤ 2 := by
    let F₀ : Finset (Unit → ℝ) := {fun _ ↦ 1 / 4, fun _ ↦ 3 / 4}
    have hcov : ∀ p ∈ (Set.univ : Set (Unit → PMF Bool)),
        ∃ f ∈ F₀, ∀ x, |(p x true).toReal - f x| ≤ 1 / 4 := fun p _ ↦ by
      by_cases hmid : (p () true).toReal ≤ 1 / 2
      · refine ⟨fun _ ↦ 1 / 4, Finset.mem_insert_self _ _, fun () ↦ ?_⟩
        have hb := bool_quarter_approx (p ()); split_ifs at hb; exact hb
      · refine ⟨fun _ ↦ 3 / 4, Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
          fun () ↦ ?_⟩
        have hb := bool_quarter_approx (p ()); split_ifs at hb; exact hb
    exact (condBracketingNumber_bool_le_of_linfCover Set.univ zero_le_one F₀ hcov).trans
      (Nat.cast_le.mpr (Finset.card_insert_le _ _))
  have hge : 2 ≤ condBracketingNumber (Set.univ : Set (Unit → PMF Bool)) 1 := by
    rw [condBracketingNumber_def]
    exact le_iInf fun F ↦ le_iInf fun hcov ↦ Nat.cast_le.mpr
      (two_le_card_of_cover_pure_bool Set.univ (by norm_num) ()
        (fun _ ↦ PMF.pure false) (fun _ ↦ PMF.pure true) (Set.mem_univ _) (Set.mem_univ _)
        rfl rfl hcov)
  exact le_antisymm hle hge

/-- Threshold sharpness for the full Bernoulli class on `Unit`: at width `ε = 2`, a single
constant bracket `[0, 1]` covers the entire class, so
`condBracketingNumber (Set.univ : Set (Unit → PMF Bool)) 2 = 1`. -/
theorem condBracketingNumber_unit_bool_univ_two :
    condBracketingNumber (Set.univ : Set (Unit → PMF Bool)) 2 = 1 := by
  have hle : condBracketingNumber (Set.univ : Set (Unit → PMF Bool)) 2 ≤ 1 := by
    let b : (Unit → Bool → ℝ) × (Unit → Bool → ℝ) := (fun _ _ ↦ 0, fun _ _ ↦ 1)
    have hcov : IsCondBracketingCover (Set.univ : Set (Unit → PMF Bool)) 2 {b} := by
      refine ⟨fun b' hb' ↦ ?_, fun p _ ↦ ⟨b, Finset.mem_singleton_self b, fun x y ↦ ?_⟩⟩
      · rw [Finset.mem_singleton.mp hb']; exact ⟨fun _ _ ↦ by norm_num, fun _ ↦ by simp [b]⟩
      · exact ⟨ENNReal.toReal_nonneg,
          by simpa using ENNReal.toReal_mono ENNReal.one_ne_top ((p x).coe_le_one y)⟩
    simpa using condBracketingNumber_le_card hcov
  have hge : 1 ≤ condBracketingNumber (Set.univ : Set (Unit → PMF Bool)) 2 :=
    one_le_condBracketingNumber_of_nonempty ⟨fun _ ↦ PMF.pure true, Set.mem_univ _⟩
  exact le_antisymm hle hge

/-- Explicit witness of a 4-element conditional $L^1$-bracketing cover for the full Bernoulli
class on `Fin 2` at width `ε = 1`, matching its exact bracketing number `4`. -/
theorem exists_condBracketingCover_witness :
    ∃ F : Finset ((Fin 2 → Bool → ℝ) × (Fin 2 → Bool → ℝ)),
      IsCondBracketingCover (Set.univ : Set (Fin 2 → PMF Bool)) 1 F ∧
        F.card = 4 ∧ condBracketingNumber (Set.univ : Set (Fin 2 → PMF Bool)) 1 = 4 := by
  classical
  let mkF : Bool × Bool → Fin 2 → ℝ := fun c x ↦
    if (if x = 0 then c.1 else c.2) then 1 / 4 else 3 / 4
  let F₀ : Finset (Fin 2 → ℝ) := Finset.univ.image mkF
  have hF₀_card : F₀.card ≤ 4 := Finset.card_image_le.trans (by simp)
  have hF_cov_linf : ∀ p ∈ (Set.univ : Set (Fin 2 → PMF Bool)),
      ∃ f ∈ F₀, ∀ x, |(p x true).toReal - f x| ≤ 1 / 4 := fun p _ ↦ by
    let c : Bool × Bool :=
      (decide ((p 0 true).toReal ≤ 1 / 2), decide ((p 1 true).toReal ≤ 1 / 2))
    refine ⟨mkF c, Finset.mem_image_of_mem _ (Finset.mem_univ c), fun x ↦ ?_⟩
    fin_cases x
    · simpa [mkF, c] using bool_quarter_approx (p 0)
    · simpa [mkF, c] using bool_quarter_approx (p 1)
  obtain ⟨F, hF_le, hF_cov⟩ := exists_condBracketingCover_bool_linf Set.univ zero_le_one F₀
    hF_cov_linf
  have h4_le_any : ∀ F' : Finset ((Fin 2 → Bool → ℝ) × (Fin 2 → Bool → ℝ)),
      IsCondBracketingCover (Set.univ : Set (Fin 2 → PMF Bool)) 1 F' → 4 ≤ F'.card := by
    intro F' hcov'
    let corners : Bool × Bool → (Fin 2 → PMF Bool) := fun c x ↦
      PMF.pure (if x = 0 then c.1 else c.2)
    choose f hf_mem hf_cov using fun c : Bool × Bool ↦ hcov'.2 (corners c) (Set.mem_univ _)
    have hinj : Function.Injective f := by
      intro c₁ c₂ heq; by_contra hne
      have hsep : ∃ x₀ : Fin 2, (if x₀ = 0 then c₁.1 else c₁.2) ≠
          (if x₀ = 0 then c₂.1 else c₂.2) := by
        by_contra hall; push Not at hall
        exact hne (Prod.ext (by simpa using hall 0) (by simpa using hall 1))
      obtain ⟨x₀, hx₀⟩ := hsep; have hc2 := heq ▸ hf_cov c₂
      cases hb1 : (if x₀ = 0 then c₁.1 else c₁.2) <;>
        cases hb2 : (if x₀ = 0 then c₂.1 else c₂.2) <;> simp [hb1, hb2] at hx₀
      · exact absurd (not_cover_both_pure_bool (by norm_num) x₀ (hcov'.1 (f c₁) (hf_mem c₁))
          (fun y ↦ by simpa [corners, hb1] using hf_cov c₁ x₀ y)
          (fun y ↦ by simpa [corners, hb2] using hc2 x₀ y)) id
      · exact absurd (not_cover_both_pure_bool (by norm_num) x₀ (hcov'.1 (f c₁) (hf_mem c₁))
          (fun y ↦ by simpa [corners, hb2] using hc2 x₀ y)
          (fun y ↦ by simpa [corners, hb1] using hf_cov c₁ x₀ y)) id
    simpa using Fintype.card_le_of_injective (fun c : Bool × Bool ↦ (⟨f c, hf_mem c⟩ : F'))
      (fun c₁ c₂ h ↦ hinj (congrArg Subtype.val h))
  have hF_card_eq : F.card = 4 := le_antisymm (hF_le.trans hF₀_card) (h4_le_any F hF_cov)
  have hnum_eq : condBracketingNumber (Set.univ : Set (Fin 2 → PMF Bool)) 1 = 4 := by
    refine le_antisymm (by simpa [hF_card_eq] using condBracketingNumber_le_card hF_cov) ?_
    rw [condBracketingNumber_def]
    exact le_iInf fun F' ↦ le_iInf fun hcov' ↦ Nat.cast_le.mpr (h4_le_any F' hcov')
  exact ⟨F, hF_cov, hF_card_eq, hnum_eq⟩

/-- Joint non-vacuity witness for `ProbabilityTheory.bracketedMLE_logLik_le` and
`ProbabilityTheory.bracketedMLE_hellinger_tv_le` on a 2-sample, 2-covariate binary model
with distinct positive conditional laws `p ≠ pStar`. -/
theorem exists_bracketedMLE_nonvacuous_witness :
    ∃ (μ : PMF (Fin 2)) (pStar p : Fin 2 → PMF Bool) (E : Set (Fin 2 → Fin 2 × Bool)),
      let P : Measure (Fin 2 → Fin 2 × Bool) := Measure.pi (fun _ ↦
        condSampleMeasure μ.toMeasure pStar (fun _ ↦ measurable_of_countable _))
      let N : ℝ := (condBracketingNumber (Set.univ : Set (Fin 2 → PMF Bool)) 1).toNat
      IsProbabilityMeasure P ∧ MeasurableSet E ∧ (1 / 2 : ℝ) ≤ P.real E ∧ E.Nonempty ∧
        p ≠ pStar ∧ (∀ x y, 0 < (p x y).toReal) ∧
        ∀ ω ∈ E, (∀ i : Fin 2, 0 < (pStar (ω i).1 (ω i).2).toReal) ∧
          (∑ i : Fin 2, Real.log ((p (ω i).1 (ω i).2).toReal /
              (pStar (ω i).1 (ω i).2).toReal) ≤
            (Fintype.card (Fin 2) : ℝ) * 1 + Real.log (N / (1 / 4))) ∧
          (∑ _i : Fin 2, ∫ x, ∑ y : Bool,
              (√((pStar x y).toReal) - √((p x y).toReal)) ^ 2 ∂μ.toMeasure ≤
            2 * ∑ i : Fin 2, Real.log ((pStar (ω i).1 (ω i).2).toReal /
                (p (ω i).1 (ω i).2).toReal) +
              4 * (Fintype.card (Fin 2) : ℝ) * 1 + 4 * Real.log (N / (1 / 4))) ∧
          (∑ _i : Fin 2, ∫ x,
              (∑ y : Bool, |(p x y).toReal - (pStar x y).toReal|) ^ 2 ∂μ.toMeasure ≤
            8 * ∑ i : Fin 2, Real.log ((pStar (ω i).1 (ω i).2).toReal /
                (p (ω i).1 (ω i).2).toReal) +
              16 * (Fintype.card (Fin 2) : ℝ) * 1 + 16 * Real.log (N / (1 / 4))) := by
  let μ : PMF (Fin 2) := PMF.ofFintype (fun _ : Fin 2 ↦ ENNReal.ofReal (1 / 2))
    (by rw [Fin.sum_univ_two, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num)
  let unifY : PMF Bool := PMF.ofFintype (fun _ : Bool ↦ ENNReal.ofReal (1 / 2))
    (by rw [Fintype.sum_bool, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num)
  let skewY : PMF Bool := PMF.ofFintype
    (fun b : Bool ↦ ENNReal.ofReal (if b then 1 / 4 else 3 / 4))
    (by rw [Fintype.sum_bool, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num)
  let pStar : Fin 2 → PMF Bool := fun _ ↦ unifY
  let p : Fin 2 → PMF Bool := fun _ ↦ skewY
  let P : Measure (Fin 2 → Fin 2 × Bool) := Measure.pi (fun _ ↦
    condSampleMeasure μ.toMeasure pStar (fun _ ↦ measurable_of_countable _))
  have hP : IsProbabilityMeasure P := inferInstance
  obtain ⟨_, _, _, hnum⟩ := exists_condBracketingCover_witness
  have hfin : condBracketingNumber (Set.univ : Set (Fin 2 → PMF Bool)) 1 ≠ ⊤ := by
    rw [hnum]; simp
  have hlaw : P.map id = Measure.pi (fun _ ↦
      condSampleMeasure μ.toMeasure pStar (fun _ ↦ measurable_of_countable _)) := Measure.map_id
  obtain ⟨E₁, hE₁, _, hPE₁, hω₁⟩ := bracketedMLE_logLik_le (fun _ ↦ μ.toMeasure) pStar
    measurable_id hlaw zero_le_one hfin (by norm_num : (0 : ℝ) < 1 / 4)
  obtain ⟨E₂, hE₂, _, hPE₂, hω₂⟩ := bracketedMLE_hellinger_tv_le (fun _ ↦ μ.toMeasure) pStar
    measurable_id hlaw zero_le_one hfin (by norm_num : (0 : ℝ) < 1 / 4)
  simp only [id_eq] at hω₁ hω₂
  let E : Set (Fin 2 → Fin 2 × Bool) := E₁ ∩ E₂
  have hE_meas : MeasurableSet E := hE₁.inter hE₂
  have hcompl1 : ∀ {s}, MeasurableSet s → 1 - ENNReal.ofReal (1 / 4) ≤ P s →
      P sᶜ ≤ ENNReal.ofReal (1 / 4) := fun {s} hs hPs ↦ by
    rw [measure_compl hs (measure_ne_top P s), measure_univ]
    exact tsub_le_iff_right.mpr (tsub_le_iff_left.mp hPs)
  have hE_compl : P Eᶜ ≤ ENNReal.ofReal (1 / 2) := by
    rw [Set.compl_inter]
    calc P (E₁ᶜ ∪ E₂ᶜ) ≤ P E₁ᶜ + P E₂ᶜ := measure_union_le _ _
      _ ≤ ENNReal.ofReal (1 / 4) + ENNReal.ofReal (1 / 4) :=
          add_le_add (hcompl1 hE₁ hPE₁) (hcompl1 hE₂ hPE₂)
      _ = ENNReal.ofReal (1 / 2) := by
          rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  have hE_real : (1 / 2 : ℝ) ≤ P.real E := by
    have h := (one_sub_le_prob_real_of_compl_le hE_meas (by norm_num) hE_compl).1
    linarith
  have hE_ne : E.Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty.mp hempty, measureReal_empty] at hE_real; linarith
  have hp_ne : p ≠ pStar := by
    intro heq
    have hval := congrArg (fun q ↦ (q 0 true).toReal) heq
    change (ENNReal.ofReal (if true = true then 1 / 4 else 3 / 4)).toReal =
      (ENNReal.ofReal (1 / 2)).toReal at hval
    simp only [↓reduceIte, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 4),
      ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hval
    norm_num at hval
  have hp_pos : ∀ x y, 0 < (p x y).toReal := fun _ y ↦ by
    cases y
    · change 0 < (ENNReal.ofReal (if false = true then 1 / 4 else 3 / 4)).toReal
      simp only [Bool.false_eq_true, ↓reduceIte,
        ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 3 / 4)]; norm_num
    · change 0 < (ENNReal.ofReal (if true = true then 1 / 4 else 3 / 4)).toReal
      simp only [↓reduceIte, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 4)]; norm_num
  refine ⟨μ, pStar, p, E, hP, hE_meas, hE_real, hE_ne, hp_ne, hp_pos, fun ω hω ↦ ?_⟩
  have h1 := hω₁ ω hω.1
  have h2 := hω₂ ω hω.2
  have h2p := h2.2 p (Set.mem_univ _) fun i ↦ hp_pos (ω i).1 (ω i).2
  exact ⟨h1.1, h1.2 p (Set.mem_univ _) fun i ↦ hp_pos (ω i).1 (ω i).2, h2p.1, h2p.2⟩

end Witnesses

end ProbabilityTheory
