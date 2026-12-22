module

public import PaperLib.MeasureTheory.Function.FamilyEssInf

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Essential Supremum of Arbitrary Families of Measurable Functions

Given a measure space $(\Omega, \mathcal{F}, \mu)$ and an arbitrary (possibly uncountable) family
$\mathcal{U}$ of measurable functions, the pointwise supremum $\sup_{U \in \mathcal{U}} U(\omega)$
need not be measurable and need not agree almost everywhere with the measure-theoretic essential
supremum. Following Neveu (Proposition VI.1.1) and Föllmer–Schied (Appendix A.5), this module
develops the extended-real and real-valued essential supremum of arbitrary and indexed families on
$s$-finite (and $\sigma$-finite) measure spaces by negation duality against
`MeasureTheory.familyEssInfEReal` and `MeasureTheory.familyEssInf`, together with
absolute-continuity transport, extended-real convex calculus, sub-$\sigma$-algebra restrictions via
`μ.trim`, and measurable upper envelopes:

1. **Extended-real essential supremum** (`MeasureTheory.IsFamilyEssSupEReal`,
   `MeasureTheory.familyEssSupEReal`): universal specification (including competitor minimality
   without measurability via `MeasureTheory.familyEssSupEReal_ae_le_of_le_ae`), equivalence with
   `IsFamilyEssInfEReal` on the negated family, unconditional measurability, singleton,
   monotonicity, a.e.-congruence, and absolute-continuity transport laws, countable supremum and
   running-maximum sequence attainment (`MeasureTheory.exists_seq_iSup_ae_eq_familyEssSupEReal`),
   indexed-family convenience wrappers for `X : ι → Ω → EReal` (`Set.range X`), and extended-real
   convex calculus (subadditivity, positive/nonnegative homogeneity, and translation equivariance).
2. **Real-valued essential supremum** (`MeasureTheory.IsFamilyEssSup`,
   `MeasureTheory.familyEssSup`): defined canonically via `-familyEssInf μ (Neg.neg '' 𝒰)`,
   proving unconditional measurability, existence and universal property under an a.e. measurable
   upper bound, uniqueness a.e., singleton/monotonicity/a.e.-congruence laws, countable
   running-maximum sequence attainment
   (`MeasureTheory.exists_seq_runningMax_tendsto_ae_familyEssSup`),
   and upward-directed monotone sequence attainment
   (`MeasureTheory.exists_monotone_seq_tendsto_ae_familyEssSup`).
3. **Sub-$\sigma$-algebra essential supremum and measurable upper envelopes**
   (`MeasureTheory.isFamilyEssSupEReal_trim`, `MeasureTheory.ae_le_familyEssSup_trim`,
   `MeasureTheory.familyEssSup_trim_ae_le`, `MeasureTheory.isFamilyEssSup_trim`,
   `MeasureTheory.exists_monotone_seq_tendsto_ae_familyEssSup_trim`,
   `MeasureTheory.exists_measurable_family_upperEnvelope`,
   `MeasureTheory.exists_measurable_upperEnvelope`): restriction along `μ.trim hm` for $m \le m_0$
   with `[SFinite (μ.trim hm)]` and the smallest $m$-measurable upper envelope above an arbitrary
   family or function bounded above by an $m$-measurable function.
4. **Separation and sharpness witnesses on Lebesgue measure**: an uncountable point-spike family
   on $([0, 1], dx)$ with essential supremum $0$ a.e. but pointwise supremum $1$ everywhere, the
   complementary half-interval pair $\{U_1, U_2\}$ witnessing sharpness of pairwise-max closure
   for sequence attainment, and a trivial-$\sigma$-algebra upper envelope separation on
   $([-1, 1], dx)$.

## Main declarations

* `MeasureTheory.IsFamilyEssSupEReal`, `MeasureTheory.isFamilyEssSupEReal_iff`,
  `MeasureTheory.IsFamilyEssSupEReal.aemeasurable`, `MeasureTheory.IsFamilyEssSupEReal.le_ae`,
  `MeasureTheory.IsFamilyEssSupEReal.ae_le`, `MeasureTheory.IsFamilyEssSupEReal.ae_eq`,
  `MeasureTheory.IsFamilyEssSupEReal.congr_ae`, `MeasureTheory.isFamilyEssSupEReal_empty_iff`,
  `MeasureTheory.isFamilyEssSupEReal_iff_isFamilyEssInfEReal_neg`.
* `MeasureTheory.familyEssSupEReal`, `MeasureTheory.familyEssSupEReal_def`,
  `MeasureTheory.familyEssSupEReal_empty`, `MeasureTheory.measurable_familyEssSupEReal`,
  `MeasureTheory.isFamilyEssSupEReal_familyEssSupEReal`,
  `MeasureTheory.ae_le_familyEssSupEReal`, `MeasureTheory.familyEssSupEReal_ae_le`,
  `MeasureTheory.familyEssSupEReal_ae_le_of_le_ae`,
  `MeasureTheory.familyEssSupEReal_singleton`, `MeasureTheory.familyEssSupEReal_mono`,
  `MeasureTheory.familyEssSupEReal_congr_ae`,
  `MeasureTheory.exists_seq_iSup_ae_eq_familyEssSupEReal`,
  `MeasureTheory.ae_le_familyEssSupEReal_of_ac`,
  `MeasureTheory.familyEssSupEReal_le_familyEssSupEReal_of_ac`,
  `MeasureTheory.familyEssSupEReal_ae_eq_of_ac`,
  `MeasureTheory.familyEssSupEReal_range_of_isEmpty`,
  `MeasureTheory.isFamilyEssSupEReal_range`, `MeasureTheory.ae_le_familyEssSupEReal_range`,
  `MeasureTheory.familyEssSupEReal_range_ae_le`,
  `MeasureTheory.exists_countable_eq_familyEssSupEReal_range`,
  `MeasureTheory.familyEssSupEReal_range_ae_eq_iSup`,
  `MeasureTheory.familyEssSupEReal_range_mono`,
  `MeasureTheory.familyEssSupEReal_range_congr_ae`, `MeasureTheory.familyEssSupEReal_const`,
  `MeasureTheory.familyEssSupEReal_range_coe_add_le`,
  `MeasureTheory.familyEssSupEReal_range_coe_const_mul_of_pos`,
  `MeasureTheory.familyEssSupEReal_range_coe_const_mul_of_nonneg`,
  `MeasureTheory.familyEssSupEReal_range_coe_add_right`.
* `MeasureTheory.IsFamilyEssSup`, `MeasureTheory.isFamilyEssSup_iff`,
  `MeasureTheory.IsFamilyEssSup.aemeasurable`, `MeasureTheory.IsFamilyEssSup.le_ae`,
  `MeasureTheory.IsFamilyEssSup.ae_le`, `MeasureTheory.IsFamilyEssSup.ae_eq`,
  `MeasureTheory.IsFamilyEssSup.congr_ae`,
  `MeasureTheory.isFamilyEssSup_iff_isFamilyEssInf_neg`.
* `MeasureTheory.familyEssSup`, `MeasureTheory.familyEssSup_def`,
  `MeasureTheory.familyEssSup_apply`, `MeasureTheory.familyEssSup_empty`,
  `MeasureTheory.measurable_familyEssSup`,
  `MeasureTheory.familyEssSup_coe_ae_eq_familyEssSupEReal`,
  `MeasureTheory.isFamilyEssSup_familyEssSup`, `MeasureTheory.ae_le_familyEssSup`,
  `MeasureTheory.familyEssSup_ae_le`, `MeasureTheory.familyEssSup_singleton`,
  `MeasureTheory.familyEssSup_mono`, `MeasureTheory.familyEssSup_congr_ae`,
  `MeasureTheory.exists_seq_runningMax_tendsto_ae_familyEssSup`,
  `MeasureTheory.exists_monotone_seq_tendsto_ae_familyEssSup`.
* `MeasureTheory.ae_le_familyEssSupEReal_trim`, `MeasureTheory.familyEssSupEReal_trim_ae_le`,
  `MeasureTheory.isFamilyEssSupEReal_trim`,
  `MeasureTheory.familyEssSupEReal_trim_range_ae_eq_iSup`,
  `MeasureTheory.familyEssSupEReal_trim_range_coe_add_le`,
  `MeasureTheory.familyEssSupEReal_trim_range_coe_const_mul_of_pos`,
  `MeasureTheory.familyEssSupEReal_trim_range_coe_const_mul_of_nonneg`,
  `MeasureTheory.familyEssSupEReal_trim_range_coe_add_right`,
  `MeasureTheory.ae_le_familyEssSup_trim`, `MeasureTheory.familyEssSup_trim_ae_le`,
  `MeasureTheory.isFamilyEssSup_trim`,
  `MeasureTheory.exists_monotone_seq_tendsto_ae_familyEssSup_trim`,
  `MeasureTheory.exists_measurable_family_upperEnvelope`,
  `MeasureTheory.exists_measurable_upperEnvelope`.
* `MeasureTheory.pointSpikeFn`, `MeasureTheory.pointSpikeFn_apply`,
  `MeasureTheory.pointSpikeFamily`, `MeasureTheory.pointSpikeFamily_def`,
  `MeasureTheory.familyEssSup_pointSpikeFamily_ae_eq_zero`,
  `MeasureTheory.sSup_pointSpikeFamily_eq_one`,
  `MeasureTheory.not_familyEssSup_pointSpikeFamily_ae_eq_one`,
  `MeasureTheory.familyEssSup_pair_halfStep_ae_eq_one`,
  `MeasureTheory.not_exists_seq_halfStep_tendsto_ae_one`,
  `MeasureTheory.measurable_bot_upperEnvelope_step_ae_eq_one`.

## References

* Lóránt Nagy, Miklós Rásonyi, *On the utility problem in a market where price impact is
  transient*, arXiv:2511.12093 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Set
open scoped Topology

namespace MeasureTheory

/-! ### 1. Extended-Real Essential Supremum of a Family -/

section FamilyEssSupEReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- Predicate stating that `Y : Ω → EReal` is a `μ`-essential supremum of a family
`𝒰 : Set (Ω → EReal)`: `Y` is `μ`-a.e. measurable, `U ≤ᵐ[μ] Y` for every `U ∈ 𝒰`, and every
`μ`-a.e. measurable function `Z` satisfying `U ≤ᵐ[μ] Z` for all `U ∈ 𝒰` also satisfies
`Y ≤ᵐ[μ] Z`. -/
@[expose]
def IsFamilyEssSupEReal (μ : Measure Ω) (𝒰 : Set (Ω → EReal)) (Y : Ω → EReal) : Prop :=
  AEMeasurable Y μ ∧ (∀ U ∈ 𝒰, U ≤ᵐ[μ] Y) ∧
    ∀ Z : Ω → EReal, AEMeasurable Z μ → (∀ U ∈ 𝒰, U ≤ᵐ[μ] Z) → Y ≤ᵐ[μ] Z

/-- Unfolding equivalence for `MeasureTheory.IsFamilyEssSupEReal`. -/
theorem isFamilyEssSupEReal_iff (μ : Measure Ω) (𝒰 : Set (Ω → EReal)) (Y : Ω → EReal) :
    IsFamilyEssSupEReal μ 𝒰 Y ↔
      AEMeasurable Y μ ∧ (∀ U ∈ 𝒰, U ≤ᵐ[μ] Y) ∧
        ∀ Z : Ω → EReal, AEMeasurable Z μ → (∀ U ∈ 𝒰, U ≤ᵐ[μ] Z) → Y ≤ᵐ[μ] Z :=
  Iff.rfl

/-- An essential supremum `Y` of `𝒰` is `μ`-a.e. measurable. -/
theorem IsFamilyEssSupEReal.aemeasurable {𝒰 : Set (Ω → EReal)} {Y : Ω → EReal}
    (hY : IsFamilyEssSupEReal μ 𝒰 Y) : AEMeasurable Y μ :=
  hY.1

/-- An essential supremum `Y` of `𝒰` satisfies `U ≤ᵐ[μ] Y` for every `U ∈ 𝒰`. -/
theorem IsFamilyEssSupEReal.le_ae {𝒰 : Set (Ω → EReal)} {Y : Ω → EReal}
    (hY : IsFamilyEssSupEReal μ 𝒰 Y) {U : Ω → EReal} (hU : U ∈ 𝒰) : U ≤ᵐ[μ] Y :=
  hY.2.1 U hU

/-- Any `μ`-a.e. measurable function `Z` lying `μ`-a.e. above every `U ∈ 𝒰` lies `μ`-a.e.
above `Y`. -/
theorem IsFamilyEssSupEReal.ae_le {𝒰 : Set (Ω → EReal)} {Y : Ω → EReal}
    (hY : IsFamilyEssSupEReal μ 𝒰 Y) {Z : Ω → EReal} (hZ : AEMeasurable Z μ)
    (hUZ : ∀ U ∈ 𝒰, U ≤ᵐ[μ] Z) : Y ≤ᵐ[μ] Z :=
  hY.2.2 Z hZ hUZ

/-- Any two `μ`-essential suprema of the same extended-real family agree `μ`-almost
everywhere. -/
theorem IsFamilyEssSupEReal.ae_eq {𝒰 : Set (Ω → EReal)} {Y₁ Y₂ : Ω → EReal}
    (h₁ : IsFamilyEssSupEReal μ 𝒰 Y₁) (h₂ : IsFamilyEssSupEReal μ 𝒰 Y₂) : Y₁ =ᵐ[μ] Y₂ :=
  (h₁.ae_le h₂.aemeasurable h₂.2.1).antisymm (h₂.ae_le h₁.aemeasurable h₁.2.1)

/-- `IsFamilyEssSupEReal` is invariant under `μ`-a.e. equality. -/
theorem IsFamilyEssSupEReal.congr_ae {𝒰 : Set (Ω → EReal)} {Y₁ Y₂ : Ω → EReal}
    (h₁ : IsFamilyEssSupEReal μ 𝒰 Y₁) (h₁₂ : Y₁ =ᵐ[μ] Y₂) :
    IsFamilyEssSupEReal μ 𝒰 Y₂ :=
  ⟨h₁.aemeasurable.congr h₁₂, fun _ hU ↦ (h₁.le_ae hU).trans h₁₂.le,
    fun _ hZ hUZ ↦ h₁₂.symm.le.trans (h₁.ae_le hZ hUZ)⟩

private lemma measurable_erealNeg : Measurable (Neg.neg : EReal → EReal) :=
  continuous_neg.measurable

private lemma aemeasurable_erealNeg_iff {f : Ω → EReal} :
    AEMeasurable (-f) μ ↔ AEMeasurable f μ := by
  refine ⟨fun h ↦ ?_, fun h ↦ measurable_erealNeg.comp_aemeasurable h⟩
  have h_eq : f = (Neg.neg : EReal → EReal) ∘ (-f) := by
    ext ω
    simp
  rw [h_eq]
  exact measurable_erealNeg.comp_aemeasurable h

private lemma ae_le_erealNeg_iff {f g : Ω → EReal} :
    -f ≤ᵐ[μ] -g ↔ g ≤ᵐ[μ] f := by
  constructor <;> intro h <;> filter_upwards [h] with ω hω
  · exact EReal.neg_le_neg_iff.mp hω
  · exact EReal.neg_le_neg_iff.mpr hω

/-- Negation duality between `MeasureTheory.IsFamilyEssSupEReal` and
`MeasureTheory.IsFamilyEssInfEReal`. -/
theorem isFamilyEssSupEReal_iff_isFamilyEssInfEReal_neg (μ : Measure Ω)
    (𝒰 : Set (Ω → EReal)) (Y : Ω → EReal) :
    IsFamilyEssSupEReal μ 𝒰 Y ↔ IsFamilyEssInfEReal μ (Neg.neg '' 𝒰) (-Y) := by
  rw [isFamilyEssSupEReal_iff, isFamilyEssInfEReal_iff, aemeasurable_erealNeg_iff]
  refine and_congr_right fun _ ↦ and_congr ?_ ?_
  · constructor
    · rintro h _ ⟨U, hU, rfl⟩
      exact ae_le_erealNeg_iff.mpr (h U hU)
    · intro h U hU
      exact ae_le_erealNeg_iff.mp (h (-U) ⟨U, hU, rfl⟩)
  · constructor
    · intro h Z hZ hZU
      have hUZ : ∀ U ∈ 𝒰, U ≤ᵐ[μ] -Z := by
        intro U hU
        have hle := hZU (-U) ⟨U, hU, rfl⟩
        filter_upwards [hle] with ω hω
        exact EReal.le_neg_of_le_neg hω
      have hY_le := h (-Z) (aemeasurable_erealNeg_iff.mpr hZ) hUZ
      filter_upwards [hY_le] with ω hω
      exact EReal.le_neg_of_le_neg hω
    · intro h Z hZ hUZ
      have hZU : ∀ V ∈ Neg.neg '' 𝒰, -Z ≤ᵐ[μ] V := by
        rintro _ ⟨U, hU, rfl⟩
        exact ae_le_erealNeg_iff.mpr (hUZ U hU)
      have hle := h (-Z) (aemeasurable_erealNeg_iff.mpr hZ) hZU
      exact ae_le_erealNeg_iff.mp hle

/-- Characterization of `IsFamilyEssSupEReal` on the empty family: `Y` is the essential supremum
of `∅` if and only if `Y =ᵐ[μ] ⊥`. -/
@[simp]
theorem isFamilyEssSupEReal_empty_iff (μ : Measure Ω) (Y : Ω → EReal) :
    IsFamilyEssSupEReal μ ∅ Y ↔ Y =ᵐ[μ] fun _ ↦ ⊥ := by
  rw [isFamilyEssSupEReal_iff_isFamilyEssInfEReal_neg, Set.image_empty,
    isFamilyEssInfEReal_empty_iff]
  constructor <;> intro h <;> filter_upwards [h] with ω hω
  · simpa only [Pi.neg_apply, neg_eq_iff_eq_neg, EReal.neg_top] using hω
  · simp only [Pi.neg_apply, hω, EReal.neg_bot]

/-- Canonical extended-real essential supremum `familyEssSupEReal μ 𝒰` of a family
`𝒰 : Set (Ω → EReal)` on `(Ω, μ)`, defined by negation duality from
`MeasureTheory.familyEssInfEReal`. -/
@[expose]
noncomputable def familyEssSupEReal (μ : Measure Ω) (𝒰 : Set (Ω → EReal)) : Ω → EReal :=
  -familyEssInfEReal μ (Neg.neg '' 𝒰)

/-- Definitional unfolding of `MeasureTheory.familyEssSupEReal`. -/
theorem familyEssSupEReal_def (μ : Measure Ω) (𝒰 : Set (Ω → EReal)) :
    familyEssSupEReal μ 𝒰 = -familyEssInfEReal μ (Neg.neg '' 𝒰) := by
  rfl

/-- The canonical extended-real essential supremum of the empty family is identically `⊥`. -/
@[simp]
theorem familyEssSupEReal_empty (μ : Measure Ω) :
    familyEssSupEReal μ ∅ = fun _ ↦ ⊥ := by
  ext ω
  simp [familyEssSupEReal_def]

/-- `MeasureTheory.familyEssSupEReal μ 𝒰` is always genuinely `Measurable`. -/
@[fun_prop]
theorem measurable_familyEssSupEReal (μ : Measure Ω) (𝒰 : Set (Ω → EReal)) :
    Measurable (familyEssSupEReal μ 𝒰) := by
  rw [familyEssSupEReal_def]
  exact measurable_erealNeg.comp (measurable_familyEssInfEReal μ _)

private lemma aemeasurable_neg_image_ereal {𝒰 : Set (Ω → EReal)}
    (h𝒰_meas : ∀ U ∈ 𝒰, AEMeasurable U μ) :
    ∀ V ∈ Neg.neg '' 𝒰, AEMeasurable V μ := by
  rintro _ ⟨U, hU, rfl⟩
  exact aemeasurable_erealNeg_iff.mpr (h𝒰_meas U hU)

/-- On any $s$-finite measure space, `MeasureTheory.familyEssSupEReal μ 𝒰` satisfies
`IsFamilyEssSupEReal μ 𝒰` for every nonempty family of `μ`-a.e. measurable extended-real
functions. -/
theorem isFamilyEssSupEReal_familyEssSupEReal [SFinite μ] {𝒰 : Set (Ω → EReal)}
    (h𝒰_ne : 𝒰.Nonempty) (h𝒰_meas : ∀ U ∈ 𝒰, AEMeasurable U μ) :
    IsFamilyEssSupEReal μ 𝒰 (familyEssSupEReal μ 𝒰) := by
  rw [isFamilyEssSupEReal_iff_isFamilyEssInfEReal_neg, familyEssSupEReal_def, neg_neg]
  exact isFamilyEssInfEReal_familyEssInfEReal (h𝒰_ne.image _)
    (aemeasurable_neg_image_ereal h𝒰_meas)

/-- Upper-bound property: `U ≤ᵐ[μ] familyEssSupEReal μ 𝒰` for every `U ∈ 𝒰`. -/
theorem ae_le_familyEssSupEReal [SFinite μ] {𝒰 : Set (Ω → EReal)}
    (h𝒰_meas : ∀ U ∈ 𝒰, AEMeasurable U μ) {U : Ω → EReal} (hU : U ∈ 𝒰) :
    U ≤ᵐ[μ] familyEssSupEReal μ 𝒰 :=
  (isFamilyEssSupEReal_familyEssSupEReal ⟨U, hU⟩ h𝒰_meas).le_ae hU

/-- Least-upper-bound property: any `μ`-a.e. measurable `Z` lying `μ`-a.e. above every
`U ∈ 𝒰` satisfies `familyEssSupEReal μ 𝒰 ≤ᵐ[μ] Z`. -/
theorem familyEssSupEReal_ae_le [SFinite μ] {𝒰 : Set (Ω → EReal)} (h𝒰_ne : 𝒰.Nonempty)
    (h𝒰_meas : ∀ U ∈ 𝒰, AEMeasurable U μ) {Z : Ω → EReal} (hZ : AEMeasurable Z μ)
    (hUZ : ∀ U ∈ 𝒰, U ≤ᵐ[μ] Z) :
    familyEssSupEReal μ 𝒰 ≤ᵐ[μ] Z :=
  (isFamilyEssSupEReal_familyEssSupEReal h𝒰_ne h𝒰_meas).ae_le hZ hUZ

/-- Competitor minimality without assuming measurability of `Z`: any function `Z : Ω → EReal`
lying `μ`-a.e. above every `U ∈ 𝒰` satisfies `familyEssSupEReal μ 𝒰 ≤ᵐ[μ] Z` (including
`𝒰 = ∅`). -/
theorem familyEssSupEReal_ae_le_of_le_ae [SFinite μ] {𝒰 : Set (Ω → EReal)}
    (h𝒰_meas : ∀ U ∈ 𝒰, AEMeasurable U μ) {Z : Ω → EReal} (hUZ : ∀ U ∈ 𝒰, U ≤ᵐ[μ] Z) :
    familyEssSupEReal μ 𝒰 ≤ᵐ[μ] Z := by
  have hZU_neg : ∀ V ∈ Neg.neg '' 𝒰, -Z ≤ᵐ[μ] V := by
    rintro _ ⟨U, hU, rfl⟩
    exact ae_le_erealNeg_iff.mpr (hUZ U hU)
  have h_inf := ae_le_familyEssInfEReal_of_ae_le (aemeasurable_neg_image_ereal h𝒰_meas) hZU_neg
  filter_upwards [h_inf] with ω hω
  exact EReal.neg_le_of_neg_le hω

/-- Singleton law for `MeasureTheory.familyEssSupEReal`:
`familyEssSupEReal μ {U} =ᵐ[μ] U`. -/
theorem familyEssSupEReal_singleton [SFinite μ] {U : Ω → EReal} (hU : AEMeasurable U μ) :
    familyEssSupEReal μ {U} =ᵐ[μ] U :=
  (isFamilyEssSupEReal_familyEssSupEReal (singleton_nonempty U)
    (fun _ hV ↦ hV ▸ hU)).ae_eq ⟨hU, fun _ hV ↦ hV ▸ ae_of_all _ fun _ ↦ le_rfl,
      fun _ _ hUZ ↦ hUZ U (mem_singleton U)⟩

/-- Monotonicity of `MeasureTheory.familyEssSupEReal` with respect to family inclusion: if
`𝒰₁ ⊆ 𝒰₂`, then `familyEssSupEReal μ 𝒰₁ ≤ᵐ[μ] familyEssSupEReal μ 𝒰₂`. -/
theorem familyEssSupEReal_mono [SFinite μ] {𝒰₁ 𝒰₂ : Set (Ω → EReal)}
    (h𝒰₁_ne : 𝒰₁.Nonempty) (h𝒰₂_meas : ∀ U ∈ 𝒰₂, AEMeasurable U μ) (hsub : 𝒰₁ ⊆ 𝒰₂) :
    familyEssSupEReal μ 𝒰₁ ≤ᵐ[μ] familyEssSupEReal μ 𝒰₂ := by
  have h𝒰₁_meas : ∀ U ∈ 𝒰₁, AEMeasurable U μ := fun U hU ↦ h𝒰₂_meas U (hsub hU)
  exact familyEssSupEReal_ae_le h𝒰₁_ne h𝒰₁_meas
    (measurable_familyEssSupEReal μ 𝒰₂).aemeasurable
    fun U hU ↦ ae_le_familyEssSupEReal h𝒰₂_meas (hsub hU)

/-- Almost-everywhere congruence of `MeasureTheory.familyEssSupEReal` for two families whose
members match up to `μ`-a.e. equality. -/
theorem familyEssSupEReal_congr_ae [SFinite μ] {𝒰₁ 𝒰₂ : Set (Ω → EReal)}
    (h𝒰₁_ne : 𝒰₁.Nonempty) (h𝒰₂_ne : 𝒰₂.Nonempty)
    (h𝒰₁_meas : ∀ U ∈ 𝒰₁, AEMeasurable U μ) (h𝒰₂_meas : ∀ V ∈ 𝒰₂, AEMeasurable V μ)
    (h₁₂ : ∀ U ∈ 𝒰₁, ∃ V ∈ 𝒰₂, U =ᵐ[μ] V) (h₂₁ : ∀ V ∈ 𝒰₂, ∃ U ∈ 𝒰₁, V =ᵐ[μ] U) :
    familyEssSupEReal μ 𝒰₁ =ᵐ[μ] familyEssSupEReal μ 𝒰₂ := by
  refine EventuallyLE.antisymm ?_ ?_
  · refine familyEssSupEReal_ae_le h𝒰₁_ne h𝒰₁_meas
      (measurable_familyEssSupEReal μ 𝒰₂).aemeasurable fun U hU ↦ ?_
    obtain ⟨V, hV, hUV⟩ := h₁₂ U hU
    exact hUV.le.trans (ae_le_familyEssSupEReal h𝒰₂_meas hV)
  · refine familyEssSupEReal_ae_le h𝒰₂_ne h𝒰₂_meas
      (measurable_familyEssSupEReal μ 𝒰₁).aemeasurable fun V hV ↦ ?_
    obtain ⟨U, hU, hVU⟩ := h₂₁ V hV
    exact hVU.le.trans (ae_le_familyEssSupEReal h𝒰₁_meas hU)

private lemma ereal_neg_iInf (f : ℕ → EReal) : -(⨅ n, f n) = ⨆ n, -f n := by
  refine le_antisymm ?_ ?_
  · exact EReal.neg_le.mpr (le_iInf fun n ↦ EReal.neg_le.mpr (le_iSup (fun j ↦ -f j) n))
  · exact iSup_le fun n ↦ EReal.neg_le_neg_iff.mpr (iInf_le f n)

private lemma ereal_neg_finset_inf' {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (f : ι → EReal) :
    -(s.inf' hs f) = s.sup' hs (fun j ↦ -f j) := by
  refine le_antisymm ?_ ?_
  · exact EReal.neg_le.mpr (Finset.le_inf' hs f fun j hj ↦
      EReal.neg_le.mpr (Finset.le_sup' (fun k ↦ -f k) hj))
  · exact Finset.sup'_le hs _ fun j hj ↦ EReal.neg_le_neg_iff.mpr (Finset.inf'_le f hj)

/-- Countable-supremum and running-maximum attainment for `MeasureTheory.familyEssSupEReal`:
there exists a sequence `u : ℕ → Ω → EReal` in `𝒰` such that
`familyEssSupEReal μ 𝒰 =ᵐ[μ] ⨆ n, u n` and the pointwise running maxima converge `μ`-almost
everywhere to `familyEssSupEReal μ 𝒰`. -/
theorem exists_seq_iSup_ae_eq_familyEssSupEReal [SFinite μ] {𝒰 : Set (Ω → EReal)}
    (h𝒰_ne : 𝒰.Nonempty) (h𝒰_meas : ∀ U ∈ 𝒰, AEMeasurable U μ) :
    ∃ u : ℕ → Ω → EReal, (∀ n, u n ∈ 𝒰) ∧
      (familyEssSupEReal μ 𝒰 =ᵐ[μ] fun ω ↦ ⨆ n, u n ω) ∧
      ∀ᵐ ω ∂μ, Tendsto (fun n ↦ (Finset.range (n + 1)).sup'
        Finset.nonempty_range_add_one (fun j ↦ u j ω)) atTop
        (𝓝 (familyEssSupEReal μ 𝒰 ω)) := by
  classical
  obtain ⟨v, hv, hv_eq, hv_tend⟩ := exists_seq_iInf_ae_eq_familyEssInfEReal (μ := μ)
    (h𝒰_ne.image _) (aemeasurable_neg_image_ereal h𝒰_meas)
  let u : ℕ → Ω → EReal := fun n ↦ (hv n).choose
  have hu : ∀ n, u n ∈ 𝒰 := fun n ↦ (hv n).choose_spec.1
  have huv : ∀ n, u n = -v n := fun n ↦ by
    rw [← (hv n).choose_spec.2, neg_neg]
  refine ⟨u, hu, ?_, ?_⟩
  · filter_upwards [hv_eq] with ω hω
    have hneg : familyEssSupEReal μ 𝒰 ω = -familyEssInfEReal μ (Neg.neg '' 𝒰) ω := rfl
    rw [hneg, hω, ereal_neg_iInf]
    refine iSup_congr fun n ↦ ?_
    simp only [huv n, Pi.neg_apply]
  · filter_upwards [hv_tend] with ω hω
    have h_sup : (fun n ↦ (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
        (fun j ↦ u j ω)) =
        fun n ↦ -((Finset.range (n + 1)).inf' Finset.nonempty_range_add_one
          (fun j ↦ v j ω)) := by
      ext n
      calc (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one (fun j ↦ u j ω)
          = (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
              (fun j ↦ -v j ω) :=
            Finset.sup'_congr Finset.nonempty_range_add_one rfl fun j _ ↦ congrFun (huv j) ω
        _ = -((Finset.range (n + 1)).inf' Finset.nonempty_range_add_one (fun j ↦ v j ω)) :=
            (ereal_neg_finset_inf' _ _ _).symm
    rw [h_sup]
    exact hω.neg

/-- Absolute-continuity transport: if `ν ≪ μ`, then `U ≤ᵐ[ν] familyEssSupEReal μ 𝒰` for every
`U ∈ 𝒰`. -/
theorem ae_le_familyEssSupEReal_of_ac [SFinite μ] {ν : Measure Ω} (hν : ν ≪ μ)
    {𝒰 : Set (Ω → EReal)} (h𝒰_meas : ∀ U ∈ 𝒰, AEMeasurable U μ)
    {U : Ω → EReal} (hU : U ∈ 𝒰) :
    U ≤ᵐ[ν] familyEssSupEReal μ 𝒰 :=
  hν.ae_le (ae_le_familyEssSupEReal h𝒰_meas hU)

/-- Passing to an absolutely continuous measure `ν ≪ μ` can only decrease `familyEssSupEReal`
`ν`-almost everywhere. -/
theorem familyEssSupEReal_le_familyEssSupEReal_of_ac [SFinite μ] {ν : Measure Ω} [SFinite ν]
    (hν : ν ≪ μ) {𝒰 : Set (Ω → EReal)} (h𝒰_meas : ∀ U ∈ 𝒰, AEMeasurable U μ) :
    familyEssSupEReal ν 𝒰 ≤ᵐ[ν] familyEssSupEReal μ 𝒰 :=
  familyEssSupEReal_ae_le_of_le_ae (fun U hU ↦ (h𝒰_meas U hU).mono_ac hν)
    fun _ hU ↦ ae_le_familyEssSupEReal_of_ac hν h𝒰_meas hU

/-- Mutually absolutely continuous $s$-finite measures yield `μ`-almost-everywhere equal
extended-real essential suprema. -/
theorem familyEssSupEReal_ae_eq_of_ac [SFinite μ] {ν : Measure Ω} [SFinite ν]
    (hμν : μ ≪ ν) (hνμ : ν ≪ μ) {𝒰 : Set (Ω → EReal)} (h𝒰_meas : ∀ U ∈ 𝒰, AEMeasurable U μ) :
    familyEssSupEReal μ 𝒰 =ᵐ[μ] familyEssSupEReal ν 𝒰 :=
  EventuallyLE.antisymm
    (familyEssSupEReal_le_familyEssSupEReal_of_ac hμν
      fun U hU ↦ (h𝒰_meas U hU).mono_ac hνμ)
    (hμν.ae_le (familyEssSupEReal_le_familyEssSupEReal_of_ac hνμ h𝒰_meas))

/-! #### Indexed-family convenience wrappers (`ι → Ω → EReal`) and convex calculus -/

/-- On an empty index sort, `familyEssSupEReal μ (range X)` is identically `⊥`. -/
@[simp]
theorem familyEssSupEReal_range_of_isEmpty (μ : Measure Ω) {ι : Sort*} [IsEmpty ι]
    (X : ι → Ω → EReal) :
    familyEssSupEReal μ (range X) = fun _ ↦ ⊥ := by
  rw [range_eq_empty, familyEssSupEReal_empty]

/-- On an $s$-finite measure space, `familyEssSupEReal μ (range X)` satisfies
`IsFamilyEssSupEReal μ (range X)` for any indexed family `X : ι → Ω → EReal` of `μ`-a.e.
measurable functions (including empty `ι`). -/
theorem isFamilyEssSupEReal_range [SFinite μ] {ι : Sort*} {X : ι → Ω → EReal}
    (hX : ∀ i, AEMeasurable (X i) μ) :
    IsFamilyEssSupEReal μ (range X) (familyEssSupEReal μ (range X)) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · rw [range_eq_empty, isFamilyEssSupEReal_empty_iff, familyEssSupEReal_empty]
  · refine isFamilyEssSupEReal_familyEssSupEReal (range_nonempty X) ?_
    rintro _ ⟨i, rfl⟩
    exact hX i

/-- Upper-bound property for an indexed family: `X i ≤ᵐ[μ] familyEssSupEReal μ (range X)`. -/
theorem ae_le_familyEssSupEReal_range [SFinite μ] {ι : Sort*} {X : ι → Ω → EReal}
    (hX : ∀ i, AEMeasurable (X i) μ) (i : ι) :
    X i ≤ᵐ[μ] familyEssSupEReal μ (range X) :=
  ae_le_familyEssSupEReal (by rintro _ ⟨j, rfl⟩; exact hX j) (mem_range_self i)

/-- Least-upper-bound property for an indexed family without requiring measurability of `Z`:
if `X i ≤ᵐ[μ] Z` for all `i`, then `familyEssSupEReal μ (range X) ≤ᵐ[μ] Z`. -/
theorem familyEssSupEReal_range_ae_le [SFinite μ] {ι : Sort*} {X : ι → Ω → EReal}
    (hX : ∀ i, AEMeasurable (X i) μ) {Z : Ω → EReal} (hXZ : ∀ i, X i ≤ᵐ[μ] Z) :
    familyEssSupEReal μ (range X) ≤ᵐ[μ] Z :=
  familyEssSupEReal_ae_le_of_le_ae (by rintro _ ⟨j, rfl⟩; exact hX j)
    (by rintro _ ⟨i, rfl⟩; exact hXZ i)

/-- Countable subfamily extraction for an indexed family `X : ι → Ω → EReal`: there exists a
countable `J : Set ι` (nonempty whenever `ι` is nonempty) with
`familyEssSupEReal μ (range X) =ᵐ[μ] fun ω ↦ ⨆ i ∈ J, X i ω`. -/
theorem exists_countable_eq_familyEssSupEReal_range [SFinite μ] {ι : Type*}
    {X : ι → Ω → EReal} (hX : ∀ i, AEMeasurable (X i) μ) :
    ∃ J : Set ι, J.Countable ∧ (Nonempty ι → J.Nonempty) ∧
      familyEssSupEReal μ (range X) =ᵐ[μ] fun ω ↦ ⨆ i ∈ J, X i ω := by
  classical
  rcases isEmpty_or_nonempty ι with hι | hι
  · refine ⟨∅, countable_empty, fun h ↦ absurd h (not_nonempty_iff.mpr hι), ?_⟩
    rw [familyEssSupEReal_range_of_isEmpty]
    exact ae_of_all _ fun ω ↦ by simp
  · obtain ⟨u, hu, h_eq, _⟩ := exists_seq_iSup_ae_eq_familyEssSupEReal (μ := μ)
      (range_nonempty X) (by rintro _ ⟨i, rfl⟩; exact hX i)
    choose idx hidx using hu
    refine ⟨range idx, countable_range idx, fun _ ↦ range_nonempty idx, ?_⟩
    filter_upwards [h_eq] with ω hω
    rw [hω]
    refine le_antisymm ?_ ?_
    · refine iSup_le fun n ↦ ?_
      rw [← hidx n]
      exact le_biSup (fun i ↦ X i ω) (mem_range_self n)
    · refine iSup₂_le fun i hi ↦ ?_
      obtain ⟨n, rfl⟩ := hi
      exact (congrFun (hidx n) ω).le.trans (le_iSup (fun k ↦ u k ω) n)

/-- Over a countable index sort, `familyEssSupEReal μ (range X)` agrees `μ`-almost everywhere
with the pointwise supremum `fun ω ↦ ⨆ i, X i ω`. -/
theorem familyEssSupEReal_range_ae_eq_iSup [SFinite μ] {ι : Sort*} [Countable ι]
    {X : ι → Ω → EReal} (hX : ∀ i, AEMeasurable (X i) μ) :
    familyEssSupEReal μ (range X) =ᵐ[μ] fun ω ↦ ⨆ i, X i ω := by
  have hge : (fun ω ↦ ⨆ i, X i ω) ≤ᵐ[μ] familyEssSupEReal μ (range X) := by
    filter_upwards [ae_all_iff.mpr fun i ↦ ae_le_familyEssSupEReal_range hX i] with ω hω
    exact iSup_le hω
  exact (familyEssSupEReal_range_ae_le hX fun i ↦
    ae_of_all μ fun ω ↦ le_iSup (fun j ↦ X j ω) i).antisymm hge

/-- Monotonicity of `familyEssSupEReal μ (range ·)` under indexwise `μ`-a.e. dominance. -/
theorem familyEssSupEReal_range_mono [SFinite μ] {ι : Sort*} {X Y : ι → Ω → EReal}
    (hX : ∀ i, AEMeasurable (X i) μ) (hY : ∀ i, AEMeasurable (Y i) μ)
    (hXY : ∀ i, X i ≤ᵐ[μ] Y i) :
    familyEssSupEReal μ (range X) ≤ᵐ[μ] familyEssSupEReal μ (range Y) :=
  familyEssSupEReal_range_ae_le hX fun i ↦ (hXY i).trans (ae_le_familyEssSupEReal_range hY i)

/-- Congruence of `familyEssSupEReal μ (range ·)` under indexwise `μ`-a.e. equality. -/
theorem familyEssSupEReal_range_congr_ae [SFinite μ] {ι : Sort*} {X Y : ι → Ω → EReal}
    (hX : ∀ i, AEMeasurable (X i) μ) (hY : ∀ i, AEMeasurable (Y i) μ)
    (hXY : ∀ i, X i =ᵐ[μ] Y i) :
    familyEssSupEReal μ (range X) =ᵐ[μ] familyEssSupEReal μ (range Y) :=
  (familyEssSupEReal_range_mono hX hY fun i ↦ (hXY i).le).antisymm
    (familyEssSupEReal_range_mono hY hX fun i ↦ (hXY i).symm.le)

/-- Over a nonempty index sort, `familyEssSupEReal` of a constant `μ`-a.e. measurable family `f`
agrees with `f` `μ`-almost everywhere. -/
theorem familyEssSupEReal_const [SFinite μ] {ι : Sort*} [Nonempty ι] {f : Ω → EReal}
    (hf : AEMeasurable f μ) :
    familyEssSupEReal μ (range fun _ : ι ↦ f) =ᵐ[μ] f :=
  let ⟨i₀⟩ := ‹Nonempty ι›
  (familyEssSupEReal_range_ae_le (fun _ ↦ hf) fun _ ↦ EventuallyLE.rfl).antisymm
    (ae_le_familyEssSupEReal_range (fun _ ↦ hf) i₀)

/-- Subadditivity of `familyEssSupEReal μ (range ·)` for real-valued `μ`-a.e. measurable
families viewed in `EReal`. -/
theorem familyEssSupEReal_range_coe_add_le [SFinite μ] {ι : Sort*} {f g : ι → Ω → ℝ}
    (hf : ∀ i, AEMeasurable (f i) μ) (hg : ∀ i, AEMeasurable (g i) μ) :
    familyEssSupEReal μ (range fun i ω ↦ ((f i ω + g i ω : ℝ) : EReal)) ≤ᵐ[μ]
      familyEssSupEReal μ (range fun i ω ↦ (f i ω : EReal)) +
        familyEssSupEReal μ (range fun i ω ↦ (g i ω : EReal)) := by
  refine familyEssSupEReal_range_ae_le (fun i ↦ ((hf i).add (hg i)).coe_real_ereal) fun i ↦ ?_
  filter_upwards [ae_le_familyEssSupEReal_range (fun j ↦ (hf j).coe_real_ereal) i,
    ae_le_familyEssSupEReal_range (fun j ↦ (hg j).coe_real_ereal) i] with ω hωf hωg
  dsimp only [Pi.add_apply]
  rw [EReal.coe_add]
  exact add_le_add hωf hωg

/-- Positive scalar homogeneity of `familyEssSupEReal μ (range ·)` for real-valued `μ`-a.e.
measurable families (`0 < c`). -/
theorem familyEssSupEReal_range_coe_const_mul_of_pos [SFinite μ] {ι : Sort*}
    {f : ι → Ω → ℝ} {c : ℝ} (hc : 0 < c) (hf : ∀ i, AEMeasurable (f i) μ) :
    familyEssSupEReal μ (range fun i ω ↦ ((c * f i ω : ℝ) : EReal)) =ᵐ[μ]
      fun ω ↦ (c : EReal) * familyEssSupEReal μ (range fun i ω ↦ (f i ω : EReal)) ω := by
  have hcE : (0 : EReal) ≤ (c : EReal) := EReal.coe_nonneg.2 hc.le
  have hle : familyEssSupEReal μ (range fun i ω ↦ ((c * f i ω : ℝ) : EReal)) ≤ᵐ[μ]
      fun ω ↦ (c : EReal) * familyEssSupEReal μ (range fun i ω ↦ (f i ω : EReal)) ω :=
    familyEssSupEReal_range_ae_le (fun i ↦ ((hf i).const_mul c).coe_real_ereal) fun i ↦
      (ae_le_familyEssSupEReal_range (fun j ↦ (hf j).coe_real_ereal) i).mono fun ω hω ↦ by
        dsimp only at hω ⊢
        rw [EReal.coe_mul]
        exact mul_le_mul_of_nonneg_left hω hcE
  have hge_inv : familyEssSupEReal μ (range fun i ω ↦ ((c⁻¹ * (c * f i ω) : ℝ) : EReal)) ≤ᵐ[μ]
      fun ω ↦ ((c⁻¹ : ℝ) : EReal) *
        familyEssSupEReal μ (range fun i ω ↦ ((c * f i ω : ℝ) : EReal)) ω :=
    familyEssSupEReal_range_ae_le
      (fun i ↦ (((hf i).const_mul c).const_mul c⁻¹).coe_real_ereal) fun i ↦
      (ae_le_familyEssSupEReal_range
        (fun j ↦ ((hf j).const_mul c).coe_real_ereal) i).mono fun ω hω ↦ by
        dsimp only at hω ⊢
        rw [EReal.coe_mul]
        exact mul_le_mul_of_nonneg_left hω (EReal.coe_nonneg.2 (inv_pos.2 hc).le)
  have hrew : (fun i ω ↦ ((c⁻¹ * (c * f i ω) : ℝ) : EReal)) = fun i ω ↦ (f i ω : EReal) := by
    ext i ω
    rw [inv_mul_cancel_left₀ hc.ne']
  rw [hrew] at hge_inv
  refine hle.antisymm (hge_inv.mono fun ω hω ↦ ?_)
  calc (c : EReal) * familyEssSupEReal μ (range fun i ω ↦ (f i ω : EReal)) ω
      ≤ (c : EReal) * (((c⁻¹ : ℝ) : EReal) *
          familyEssSupEReal μ (range fun i ω ↦ ((c * f i ω : ℝ) : EReal)) ω) :=
        mul_le_mul_of_nonneg_left hω hcE
    _ = familyEssSupEReal μ (range fun i ω ↦ ((c * f i ω : ℝ) : EReal)) ω := by
        rw [← mul_assoc, ← EReal.coe_mul, mul_inv_cancel₀ hc.ne', EReal.coe_one, one_mul]

/-- Nonnegative scalar homogeneity of `familyEssSupEReal μ (range ·)` over a nonempty index sort
(`0 ≤ c`). -/
theorem familyEssSupEReal_range_coe_const_mul_of_nonneg [SFinite μ] {ι : Sort*} [Nonempty ι]
    {f : ι → Ω → ℝ} {c : ℝ} (hc : 0 ≤ c) (hf : ∀ i, AEMeasurable (f i) μ) :
    familyEssSupEReal μ (range fun i ω ↦ ((c * f i ω : ℝ) : EReal)) =ᵐ[μ]
      fun ω ↦ (c : EReal) * familyEssSupEReal μ (range fun i ω ↦ (f i ω : EReal)) ω := by
  rcases hc.eq_or_lt with rfl | hpos
  · simp only [zero_mul, EReal.coe_zero]
    exact familyEssSupEReal_const (μ := μ) (ι := ι) (f := fun _ ↦ 0) aemeasurable_const
  · exact familyEssSupEReal_range_coe_const_mul_of_pos hpos hf

/-- Translation equivariance of `familyEssSupEReal μ (range ·)` under adding a `μ`-a.e.
measurable real shift `h : Ω → ℝ`. -/
theorem familyEssSupEReal_range_coe_add_right [SFinite μ] {ι : Sort*} {f : ι → Ω → ℝ}
    {h : Ω → ℝ} (hf : ∀ i, AEMeasurable (f i) μ) (hh : AEMeasurable h μ) :
    familyEssSupEReal μ (range fun i ω ↦ ((f i ω + h ω : ℝ) : EReal)) =ᵐ[μ]
      fun ω ↦ familyEssSupEReal μ (range fun i ω ↦ (f i ω : EReal)) ω + (h ω : EReal) := by
  have hle : familyEssSupEReal μ (range fun i ω ↦ ((f i ω + h ω : ℝ) : EReal)) ≤ᵐ[μ]
      fun ω ↦ familyEssSupEReal μ (range fun i ω ↦ (f i ω : EReal)) ω + (h ω : EReal) :=
    familyEssSupEReal_range_ae_le (fun i ↦ ((hf i).add hh).coe_real_ereal) fun i ↦
      (ae_le_familyEssSupEReal_range (fun j ↦ (hf j).coe_real_ereal) i).mono fun ω hω ↦ by
        dsimp only [Pi.add_apply] at hω ⊢
        rw [EReal.coe_add]
        exact add_le_add_left hω _
  have hge_sub :
      familyEssSupEReal μ (range fun i ω ↦ (((f i ω + h ω) + -h ω : ℝ) : EReal)) ≤ᵐ[μ]
        fun ω ↦
          familyEssSupEReal μ (range fun i ω ↦ ((f i ω + h ω : ℝ) : EReal)) ω + (-h ω : ℝ) :=
    familyEssSupEReal_range_ae_le (fun i ↦ (((hf i).add hh).add hh.neg).coe_real_ereal) fun i ↦
      (ae_le_familyEssSupEReal_range
        (fun j ↦ ((hf j).add hh).coe_real_ereal) i).mono fun ω hω ↦ by
        dsimp only [Pi.add_apply, Pi.neg_apply] at hω ⊢
        rw [EReal.coe_add]
        exact add_le_add_left hω _
  have hrew :
      (fun i ω ↦ (((f i ω + h ω) + -h ω : ℝ) : EReal)) = fun i ω ↦ (f i ω : EReal) := by
    ext i ω
    rw [add_neg_cancel_right]
  rw [hrew] at hge_sub
  refine hle.antisymm (hge_sub.mono fun ω hω ↦ ?_)
  calc familyEssSupEReal μ (range fun i ω ↦ (f i ω : EReal)) ω + (h ω : EReal)
      ≤ (familyEssSupEReal μ (range fun i ω ↦ ((f i ω + h ω : ℝ) : EReal)) ω - (h ω : EReal)) +
          (h ω : EReal) := by
        simpa only [EReal.coe_neg, sub_eq_add_neg] using add_le_add_left hω (h ω : EReal)
    _ = familyEssSupEReal μ (range fun i ω ↦ ((f i ω + h ω : ℝ) : EReal)) ω := EReal.sub_add_cancel

end FamilyEssSupEReal

/-! ### 2. Real-Valued Essential Supremum of a Family -/

section FamilyEssSup

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- Predicate stating that `Y : Ω → ℝ` is a `μ`-essential supremum of a family
`𝒰 : Set (Ω → ℝ)`: `Y` is `μ`-a.e. measurable, `U ≤ᵐ[μ] Y` for every `U ∈ 𝒰`, and every
`μ`-a.e. measurable function `Z : Ω → ℝ` satisfying `U ≤ᵐ[μ] Z` for all `U ∈ 𝒰` also satisfies
`Y ≤ᵐ[μ] Z`. -/
@[expose]
def IsFamilyEssSup (μ : Measure Ω) (𝒰 : Set (Ω → ℝ)) (Y : Ω → ℝ) : Prop :=
  AEMeasurable Y μ ∧ (∀ U ∈ 𝒰, U ≤ᵐ[μ] Y) ∧
    ∀ Z : Ω → ℝ, AEMeasurable Z μ → (∀ U ∈ 𝒰, U ≤ᵐ[μ] Z) → Y ≤ᵐ[μ] Z

/-- Unfolding equivalence for `MeasureTheory.IsFamilyEssSup`. -/
theorem isFamilyEssSup_iff (μ : Measure Ω) (𝒰 : Set (Ω → ℝ)) (Y : Ω → ℝ) :
    IsFamilyEssSup μ 𝒰 Y ↔
      AEMeasurable Y μ ∧ (∀ U ∈ 𝒰, U ≤ᵐ[μ] Y) ∧
        ∀ Z : Ω → ℝ, AEMeasurable Z μ → (∀ U ∈ 𝒰, U ≤ᵐ[μ] Z) → Y ≤ᵐ[μ] Z :=
  Iff.rfl

/-- An essential supremum `Y` of `𝒰` is `μ`-a.e. measurable. -/
theorem IsFamilyEssSup.aemeasurable {𝒰 : Set (Ω → ℝ)} {Y : Ω → ℝ}
    (hY : IsFamilyEssSup μ 𝒰 Y) : AEMeasurable Y μ :=
  hY.1

/-- An essential supremum `Y` of `𝒰` satisfies `U ≤ᵐ[μ] Y` for every `U ∈ 𝒰`. -/
theorem IsFamilyEssSup.le_ae {𝒰 : Set (Ω → ℝ)} {Y : Ω → ℝ}
    (hY : IsFamilyEssSup μ 𝒰 Y) {U : Ω → ℝ} (hU : U ∈ 𝒰) : U ≤ᵐ[μ] Y :=
  hY.2.1 U hU

/-- Any `μ`-a.e. measurable function `Z : Ω → ℝ` lying `μ`-a.e. above every `U ∈ 𝒰` lies
`μ`-a.e. above `Y`. -/
theorem IsFamilyEssSup.ae_le {𝒰 : Set (Ω → ℝ)} {Y : Ω → ℝ}
    (hY : IsFamilyEssSup μ 𝒰 Y) {Z : Ω → ℝ} (hZ : AEMeasurable Z μ)
    (hUZ : ∀ U ∈ 𝒰, U ≤ᵐ[μ] Z) : Y ≤ᵐ[μ] Z :=
  hY.2.2 Z hZ hUZ

/-- Any two `μ`-essential suprema of the same real-valued family agree `μ`-almost everywhere. -/
theorem IsFamilyEssSup.ae_eq {𝒰 : Set (Ω → ℝ)} {Y₁ Y₂ : Ω → ℝ}
    (h₁ : IsFamilyEssSup μ 𝒰 Y₁) (h₂ : IsFamilyEssSup μ 𝒰 Y₂) : Y₁ =ᵐ[μ] Y₂ :=
  (h₁.ae_le h₂.aemeasurable h₂.2.1).antisymm (h₂.ae_le h₁.aemeasurable h₁.2.1)

/-- `IsFamilyEssSup` is invariant under `μ`-a.e. equality. -/
theorem IsFamilyEssSup.congr_ae {𝒰 : Set (Ω → ℝ)} {Y₁ Y₂ : Ω → ℝ}
    (h₁ : IsFamilyEssSup μ 𝒰 Y₁) (h₁₂ : Y₁ =ᵐ[μ] Y₂) :
    IsFamilyEssSup μ 𝒰 Y₂ :=
  ⟨h₁.aemeasurable.congr h₁₂, fun _ hU ↦ (h₁.le_ae hU).trans h₁₂.le,
    fun _ hZ hUZ ↦ h₁₂.symm.le.trans (h₁.ae_le hZ hUZ)⟩

private lemma aemeasurable_realNeg_iff {f : Ω → ℝ} :
    AEMeasurable (-f) μ ↔ AEMeasurable f μ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.neg⟩
  simpa only [neg_neg] using h.neg

private lemma ae_le_realNeg_iff {f g : Ω → ℝ} :
    -f ≤ᵐ[μ] -g ↔ g ≤ᵐ[μ] f := by
  constructor <;> intro h <;> filter_upwards [h] with ω hω
  · exact neg_le_neg_iff.mp hω
  · exact neg_le_neg_iff.mpr hω

/-- Negation duality between `MeasureTheory.IsFamilyEssSup` and
`MeasureTheory.IsFamilyEssInf`. -/
theorem isFamilyEssSup_iff_isFamilyEssInf_neg (μ : Measure Ω) (𝒰 : Set (Ω → ℝ))
    (Y : Ω → ℝ) :
    IsFamilyEssSup μ 𝒰 Y ↔ IsFamilyEssInf μ (Neg.neg '' 𝒰) (-Y) := by
  rw [isFamilyEssSup_iff, isFamilyEssInf_iff, aemeasurable_realNeg_iff]
  refine and_congr_right fun _ ↦ and_congr ?_ ?_
  · constructor
    · rintro h _ ⟨U, hU, rfl⟩
      exact ae_le_realNeg_iff.mpr (h U hU)
    · intro h U hU
      exact ae_le_realNeg_iff.mp (h (-U) ⟨U, hU, rfl⟩)
  · constructor
    · intro h Z hZ hZU
      have hUZ : ∀ U ∈ 𝒰, U ≤ᵐ[μ] -Z := by
        intro U hU
        filter_upwards [hZU (-U) ⟨U, hU, rfl⟩] with ω hω
        exact le_neg.mp hω
      filter_upwards [h (-Z) (aemeasurable_realNeg_iff.mpr hZ) hUZ] with ω hω
      exact le_neg.mp hω
    · intro h Z hZ hUZ
      have hZU : ∀ V ∈ Neg.neg '' 𝒰, -Z ≤ᵐ[μ] V := by
        rintro _ ⟨U, hU, rfl⟩
        exact ae_le_realNeg_iff.mpr (hUZ U hU)
      exact ae_le_realNeg_iff.mp (h (-Z) (aemeasurable_realNeg_iff.mpr hZ) hZU)

/-- Canonical real-valued essential supremum of `𝒰 : Set (Ω → ℝ)` on `(Ω, μ)`, defined by
negation duality from `MeasureTheory.familyEssInf`. -/
@[expose]
noncomputable def familyEssSup (μ : Measure Ω) (𝒰 : Set (Ω → ℝ)) (ω : Ω) : ℝ :=
  -familyEssInf μ (Neg.neg '' 𝒰) ω

/-- Definitional unfolding of `MeasureTheory.familyEssSup`. -/
theorem familyEssSup_def (μ : Measure Ω) (𝒰 : Set (Ω → ℝ)) :
    familyEssSup μ 𝒰 = -familyEssInf μ (Neg.neg '' 𝒰) := by
  rfl

/-- Pointwise evaluation of `MeasureTheory.familyEssSup`. -/
theorem familyEssSup_apply (μ : Measure Ω) (𝒰 : Set (Ω → ℝ)) (ω : Ω) :
    familyEssSup μ 𝒰 ω = -familyEssInf μ (Neg.neg '' 𝒰) ω := by
  rfl

/-- The canonical real-valued essential supremum of the empty family is identically `0`. -/
@[simp]
theorem familyEssSup_empty (μ : Measure Ω) : familyEssSup μ ∅ = 0 := by
  ext ω
  simp [familyEssSup_apply]

/-- `MeasureTheory.familyEssSup μ 𝒰` is always genuinely `Measurable`. -/
@[fun_prop]
theorem measurable_familyEssSup (μ : Measure Ω) (𝒰 : Set (Ω → ℝ)) :
    Measurable (familyEssSup μ 𝒰) := by
  rw [familyEssSup_def]
  exact (measurable_familyEssInf μ _).neg

private lemma aemeasurable_neg_image_real {𝒰 : Set (Ω → ℝ)}
    (h𝒰_meas : ∀ U ∈ 𝒰, AEMeasurable U μ) :
    ∀ V ∈ Neg.neg '' 𝒰, AEMeasurable V μ := by
  rintro _ ⟨U, hU, rfl⟩
  exact (h𝒰_meas U hU).neg

private lemma exists_lower_neg_image {𝒰 : Set (Ω → ℝ)}
    (hB : ∃ B : Ω → ℝ, AEMeasurable B μ ∧ ∀ U ∈ 𝒰, U ≤ᵐ[μ] B) :
    ∃ L : Ω → ℝ, AEMeasurable L μ ∧ ∀ V ∈ Neg.neg '' 𝒰, L ≤ᵐ[μ] V := by
  obtain ⟨B, hB_meas, hB_ge⟩ := hB
  refine ⟨-B, hB_meas.neg, ?_⟩
  rintro _ ⟨U, hU, rfl⟩
  exact ae_le_realNeg_iff.mpr (hB_ge U hU)

/-- When `𝒰` is nonempty, consists of `μ`-a.e. measurable functions, and is bounded above
`μ`-almost everywhere by a `μ`-a.e. measurable function, `familyEssSup μ 𝒰` coincides
`μ`-almost everywhere (as an `EReal`-valued function) with `familyEssSupEReal`. -/
theorem familyEssSup_coe_ae_eq_familyEssSupEReal [SFinite μ] {𝒰 : Set (Ω → ℝ)}
    (h𝒰_ne : 𝒰.Nonempty) (h𝒰_meas : ∀ U ∈ 𝒰, AEMeasurable U μ)
    (hB : ∃ B : Ω → ℝ, AEMeasurable B μ ∧ ∀ U ∈ 𝒰, U ≤ᵐ[μ] B) :
    (fun ω ↦ (familyEssSup μ 𝒰 ω : EReal)) =ᵐ[μ]
      familyEssSupEReal μ ((fun U ω ↦ (U ω : EReal)) '' 𝒰) := by
  have h_coe := familyEssInf_coe_ae_eq_familyEssInfEReal (μ := μ)
    (h𝒰_ne.image _) (aemeasurable_neg_image_real h𝒰_meas) (exists_lower_neg_image hB)
  have h_img : (fun U ω ↦ (U ω : EReal)) '' (Neg.neg '' 𝒰) =
      Neg.neg '' ((fun U ω ↦ (U ω : EReal)) '' 𝒰) := by
    ext V
    constructor
    · rintro ⟨_, ⟨U, hU, rfl⟩, rfl⟩
      refine ⟨fun ω ↦ (U ω : EReal), ⟨U, hU, rfl⟩, ?_⟩
      ext ω
      simp [EReal.coe_neg]
    · rintro ⟨_, ⟨U, hU, rfl⟩, rfl⟩
      refine ⟨-U, ⟨U, hU, rfl⟩, ?_⟩
      ext ω
      simp [EReal.coe_neg]
  filter_upwards [h_coe] with ω hω
  have h_lhs : (familyEssSup μ 𝒰 ω : EReal) = -(familyEssInf μ (Neg.neg '' 𝒰) ω : EReal) := by
    rw [familyEssSup_apply, EReal.coe_neg]
  have h_rhs : familyEssSupEReal μ ((fun U ω ↦ (U ω : EReal)) '' 𝒰) ω =
      -familyEssInfEReal μ (Neg.neg '' ((fun U ω ↦ (U ω : EReal)) '' 𝒰)) ω := rfl
  rw [h_lhs, h_rhs, ← h_img, hω]

/-- On any $s$-finite measure space, `MeasureTheory.familyEssSup μ 𝒰` satisfies
`IsFamilyEssSup μ 𝒰` for every nonempty family of `μ`-a.e. measurable functions bounded above
`μ`-a.e. by a `μ`-a.e. measurable function. -/
theorem isFamilyEssSup_familyEssSup [SFinite μ] {𝒰 : Set (Ω → ℝ)}
    (h𝒰_ne : 𝒰.Nonempty) (h𝒰_meas : ∀ U ∈ 𝒰, AEMeasurable U μ)
    (hB : ∃ B : Ω → ℝ, AEMeasurable B μ ∧ ∀ U ∈ 𝒰, U ≤ᵐ[μ] B) :
    IsFamilyEssSup μ 𝒰 (familyEssSup μ 𝒰) := by
  rw [isFamilyEssSup_iff_isFamilyEssInf_neg, familyEssSup_def, neg_neg]
  exact isFamilyEssInf_familyEssInf (h𝒰_ne.image _)
    (aemeasurable_neg_image_real h𝒰_meas) (exists_lower_neg_image hB)

/-- Upper-bound property: `U ≤ᵐ[μ] familyEssSup μ 𝒰` for every `U ∈ 𝒰`. -/
theorem ae_le_familyEssSup [SFinite μ] {𝒰 : Set (Ω → ℝ)}
    (h𝒰_meas : ∀ U ∈ 𝒰, AEMeasurable U μ)
    (hB : ∃ B : Ω → ℝ, AEMeasurable B μ ∧ ∀ U ∈ 𝒰, U ≤ᵐ[μ] B)
    {U : Ω → ℝ} (hU : U ∈ 𝒰) :
    U ≤ᵐ[μ] familyEssSup μ 𝒰 :=
  (isFamilyEssSup_familyEssSup ⟨U, hU⟩ h𝒰_meas hB).le_ae hU

/-- Least-upper-bound property: any `μ`-a.e. measurable `Z : Ω → ℝ` lying `μ`-a.e. above every
`U ∈ 𝒰` satisfies `familyEssSup μ 𝒰 ≤ᵐ[μ] Z`. -/
theorem familyEssSup_ae_le [SFinite μ] {𝒰 : Set (Ω → ℝ)} (h𝒰_ne : 𝒰.Nonempty)
    (h𝒰_meas : ∀ U ∈ 𝒰, AEMeasurable U μ)
    (hB : ∃ B : Ω → ℝ, AEMeasurable B μ ∧ ∀ U ∈ 𝒰, U ≤ᵐ[μ] B)
    {Z : Ω → ℝ} (hZ : AEMeasurable Z μ) (hUZ : ∀ U ∈ 𝒰, U ≤ᵐ[μ] Z) :
    familyEssSup μ 𝒰 ≤ᵐ[μ] Z :=
  (isFamilyEssSup_familyEssSup h𝒰_ne h𝒰_meas hB).ae_le hZ hUZ

/-- Singleton law for `MeasureTheory.familyEssSup`: `familyEssSup μ {U} =ᵐ[μ] U`. -/
theorem familyEssSup_singleton [SFinite μ] {U : Ω → ℝ} (hU : AEMeasurable U μ) :
    familyEssSup μ {U} =ᵐ[μ] U := by
  have hB : ∃ B : Ω → ℝ, AEMeasurable B μ ∧ ∀ V ∈ ({U} : Set (Ω → ℝ)), V ≤ᵐ[μ] B :=
    ⟨U, hU, fun _ hV ↦ hV ▸ ae_of_all _ fun _ ↦ le_rfl⟩
  have h_ess := isFamilyEssSup_familyEssSup (singleton_nonempty U) (fun _ hV ↦ hV ▸ hU) hB
  exact h_ess.ae_eq ⟨hU, fun _ hV ↦ hV ▸ ae_of_all _ fun _ ↦ le_rfl,
    fun _ _ hUZ ↦ hUZ U (mem_singleton U)⟩

/-- Monotonicity of `MeasureTheory.familyEssSup` with respect to family inclusion: if
`𝒰₁ ⊆ 𝒰₂`, then `familyEssSup μ 𝒰₁ ≤ᵐ[μ] familyEssSup μ 𝒰₂`. -/
theorem familyEssSup_mono [SFinite μ] {𝒰₁ 𝒰₂ : Set (Ω → ℝ)} (h𝒰₁_ne : 𝒰₁.Nonempty)
    (h𝒰₂_meas : ∀ U ∈ 𝒰₂, AEMeasurable U μ)
    (hB : ∃ B : Ω → ℝ, AEMeasurable B μ ∧ ∀ U ∈ 𝒰₂, U ≤ᵐ[μ] B) (hsub : 𝒰₁ ⊆ 𝒰₂) :
    familyEssSup μ 𝒰₁ ≤ᵐ[μ] familyEssSup μ 𝒰₂ := by
  obtain ⟨B, hB_meas, hB_ge⟩ := hB
  have h𝒰₁_meas : ∀ U ∈ 𝒰₁, AEMeasurable U μ := fun U hU ↦ h𝒰₂_meas U (hsub hU)
  exact familyEssSup_ae_le h𝒰₁_ne h𝒰₁_meas ⟨B, hB_meas, fun U hU ↦ hB_ge U (hsub hU)⟩
    (measurable_familyEssSup μ 𝒰₂).aemeasurable
    fun U hU ↦ ae_le_familyEssSup h𝒰₂_meas ⟨B, hB_meas, hB_ge⟩ (hsub hU)

/-- Almost-everywhere congruence of `MeasureTheory.familyEssSup` for two families whose members
match up to `μ`-a.e. equality. -/
theorem familyEssSup_congr_ae [SFinite μ] {𝒰₁ 𝒰₂ : Set (Ω → ℝ)}
    (h𝒰₁_ne : 𝒰₁.Nonempty) (h𝒰₂_ne : 𝒰₂.Nonempty)
    (h𝒰₁_meas : ∀ U ∈ 𝒰₁, AEMeasurable U μ) (h𝒰₂_meas : ∀ V ∈ 𝒰₂, AEMeasurable V μ)
    (hB : ∃ B : Ω → ℝ, AEMeasurable B μ ∧ ∀ U ∈ 𝒰₁, U ≤ᵐ[μ] B)
    (h₁₂ : ∀ U ∈ 𝒰₁, ∃ V ∈ 𝒰₂, U =ᵐ[μ] V) (h₂₁ : ∀ V ∈ 𝒰₂, ∃ U ∈ 𝒰₁, V =ᵐ[μ] U) :
    familyEssSup μ 𝒰₁ =ᵐ[μ] familyEssSup μ 𝒰₂ := by
  obtain ⟨B, hB_meas, hB_ge⟩ := hB
  have hB₂ : ∃ B : Ω → ℝ, AEMeasurable B μ ∧ ∀ V ∈ 𝒰₂, V ≤ᵐ[μ] B := by
    refine ⟨B, hB_meas, fun V hV ↦ ?_⟩
    obtain ⟨U, hU, hVU⟩ := h₂₁ V hV
    exact hVU.le.trans (hB_ge U hU)
  refine EventuallyLE.antisymm ?_ ?_
  · refine familyEssSup_ae_le h𝒰₁_ne h𝒰₁_meas ⟨B, hB_meas, hB_ge⟩
      (measurable_familyEssSup μ 𝒰₂).aemeasurable fun U hU ↦ ?_
    obtain ⟨V, hV, hUV⟩ := h₁₂ U hU
    exact hUV.le.trans (ae_le_familyEssSup h𝒰₂_meas hB₂ hV)
  · refine familyEssSup_ae_le h𝒰₂_ne h𝒰₂_meas hB₂
      (measurable_familyEssSup μ 𝒰₁).aemeasurable fun V hV ↦ ?_
    obtain ⟨U, hU, hVU⟩ := h₂₁ V hV
    exact hVU.le.trans (ae_le_familyEssSup h𝒰₁_meas ⟨B, hB_meas, hB_ge⟩ hU)

private lemma real_neg_finset_inf' {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (f : ι → ℝ) :
    -(s.inf' hs f) = s.sup' hs (fun j ↦ -f j) := by
  refine le_antisymm ?_ ?_
  · exact neg_le.mpr (Finset.le_inf' hs f fun j hj ↦
      neg_le.mpr (Finset.le_sup' (fun k ↦ -f k) hj))
  · exact Finset.sup'_le hs _ fun j hj ↦ neg_le_neg_iff.mpr (Finset.inf'_le f hj)

/-- **Countable running-maximum sequence attainment** (Föllmer–Schied, Appendix A.5): there
exists a sequence `u : ℕ → Ω → ℝ` in `𝒰` whose pointwise running maxima
`r n ω = (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one (fun j ↦ u j ω)` are
nondecreasing in `n` everywhere and converge `μ`-almost everywhere to `familyEssSup μ 𝒰`. -/
theorem exists_seq_runningMax_tendsto_ae_familyEssSup [SFinite μ] {𝒰 : Set (Ω → ℝ)}
    (h𝒰_ne : 𝒰.Nonempty) (h𝒰_meas : ∀ U ∈ 𝒰, AEMeasurable U μ)
    (hB : ∃ B : Ω → ℝ, AEMeasurable B μ ∧ ∀ U ∈ 𝒰, U ≤ᵐ[μ] B) :
    ∃ u : ℕ → Ω → ℝ, (∀ n, u n ∈ 𝒰) ∧
      (∀ n ω, (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one (fun j ↦ u j ω) ≤
        (Finset.range (n + 2)).sup' Finset.nonempty_range_add_one (fun j ↦ u j ω)) ∧
      ∀ᵐ ω ∂μ, Tendsto (fun n ↦ (Finset.range (n + 1)).sup'
        Finset.nonempty_range_add_one (fun j ↦ u j ω)) atTop (𝓝 (familyEssSup μ 𝒰 ω)) := by
  classical
  obtain ⟨v, hv, hv_anti, hv_tend⟩ := exists_seq_runningMin_tendsto_ae_familyEssInf (μ := μ)
    (h𝒰_ne.image _) (aemeasurable_neg_image_real h𝒰_meas) (exists_lower_neg_image hB)
  let u : ℕ → Ω → ℝ := fun n ↦ (hv n).choose
  have hu : ∀ n, u n ∈ 𝒰 := fun n ↦ (hv n).choose_spec.1
  have huv : ∀ n, u n = -v n := fun n ↦ by
    rw [← (hv n).choose_spec.2, neg_neg]
  have h_eq : ∀ n ω, (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one (fun j ↦ u j ω) =
      -((Finset.range (n + 1)).inf' Finset.nonempty_range_add_one (fun j ↦ v j ω)) := by
    intro n ω
    calc (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one (fun j ↦ u j ω)
        = (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one (fun j ↦ -v j ω) :=
          Finset.sup'_congr Finset.nonempty_range_add_one rfl fun j _ ↦ congrFun (huv j) ω
      _ = -((Finset.range (n + 1)).inf' Finset.nonempty_range_add_one (fun j ↦ v j ω)) :=
          (real_neg_finset_inf' _ _ _).symm
  refine ⟨u, hu, fun n ω ↦ ?_, ?_⟩
  · rw [h_eq n ω, h_eq (n + 1) ω]
    exact neg_le_neg (hv_anti n ω)
  · filter_upwards [hv_tend] with ω hω
    simpa only [h_eq, familyEssSup_apply] using hω.neg

/-- **Upward-directed monotone sequence attainment** (Neveu, Proposition VI.1.1;
Föllmer–Schied, Appendix A.5): if `𝒰` is closed under pairwise pointwise maxima, then there
exists a nondecreasing sequence `u : ℕ → Ω → ℝ` in `𝒰` converging `μ`-almost everywhere to
`familyEssSup μ 𝒰`. -/
theorem exists_monotone_seq_tendsto_ae_familyEssSup [SFinite μ] {𝒰 : Set (Ω → ℝ)}
    (h𝒰_ne : 𝒰.Nonempty) (h𝒰_meas : ∀ U ∈ 𝒰, AEMeasurable U μ)
    (hB : ∃ B : Ω → ℝ, AEMeasurable B μ ∧ ∀ U ∈ 𝒰, U ≤ᵐ[μ] B)
    (hmax : ∀ U ∈ 𝒰, ∀ V ∈ 𝒰, (fun ω ↦ max (U ω) (V ω)) ∈ 𝒰) :
    ∃ u : ℕ → Ω → ℝ, (∀ n, u n ∈ 𝒰) ∧ (∀ n ω, u n ω ≤ u (n + 1) ω) ∧
      ∀ᵐ ω ∂μ, Tendsto (fun n ↦ u n ω) atTop (𝓝 (familyEssSup μ 𝒰 ω)) := by
  classical
  have hmin : ∀ U' ∈ Neg.neg '' 𝒰, ∀ V' ∈ Neg.neg '' 𝒰,
      (fun ω ↦ min (U' ω) (V' ω)) ∈ Neg.neg '' 𝒰 := by
    rintro _ ⟨U, hU, rfl⟩ _ ⟨V, hV, rfl⟩
    refine ⟨fun ω ↦ max (U ω) (V ω), hmax U hU V hV, ?_⟩
    ext ω
    simp [min_neg_neg]
  obtain ⟨v, hv, hv_anti, hv_tend⟩ := exists_antitone_seq_tendsto_ae_familyEssInf (μ := μ)
    (h𝒰_ne.image _) (aemeasurable_neg_image_real h𝒰_meas) (exists_lower_neg_image hB) hmin
  let u : ℕ → Ω → ℝ := fun n ↦ (hv n).choose
  have hu : ∀ n, u n ∈ 𝒰 := fun n ↦ (hv n).choose_spec.1
  have huv : ∀ n, u n = -v n := fun n ↦ by
    rw [← (hv n).choose_spec.2, neg_neg]
  refine ⟨u, hu, fun n ω ↦ ?_, ?_⟩
  · have h1 : u n ω = -v n ω := congrFun (huv n) ω
    have h2 : u (n + 1) ω = -v (n + 1) ω := congrFun (huv (n + 1)) ω
    rw [h1, h2]
    exact neg_le_neg (hv_anti n ω)
  · filter_upwards [hv_tend] with ω hω
    have h_fn : (fun n ↦ u n ω) = fun n ↦ -v n ω := by
      ext n
      exact congrFun (huv n) ω
    rw [h_fn, familyEssSup_apply]
    exact hω.neg

end FamilyEssSup

/-! ### 3. Sub-σ-Algebra Essential Supremum and Measurable Upper Envelopes -/

section SubSigmaAlgebra

variable {Ω : Type*} {m m₀ : MeasurableSpace Ω}

/-- Upper-bound property for the extended-real sub-$\sigma$-algebra essential supremum
`familyEssSupEReal (μ.trim hm) 𝒰` against `μ`. -/
theorem ae_le_familyEssSupEReal_trim {μ : Measure[m₀] Ω} (hm : m ≤ m₀) [SFinite (μ.trim hm)]
    {𝒰 : Set (Ω → EReal)} (h𝒰_meas : ∀ U ∈ 𝒰, AEMeasurable[m] U (μ.trim hm))
    {U : Ω → EReal} (hU : U ∈ 𝒰) :
    U ≤ᵐ[μ] familyEssSupEReal (μ.trim hm) 𝒰 :=
  ae_le_of_ae_le_trim (ae_le_familyEssSupEReal (μ := μ.trim hm) h𝒰_meas hU)

/-- Least-upper-bound property for the extended-real sub-$\sigma$-algebra essential supremum
`familyEssSupEReal (μ.trim hm) 𝒰` with respect to `μ`: any `m`-a.e. measurable `Z` satisfying
`U ≤ᵐ[μ] Z` for all `U ∈ 𝒰` satisfies `familyEssSupEReal (μ.trim hm) 𝒰 ≤ᵐ[μ] Z`. -/
theorem familyEssSupEReal_trim_ae_le {μ : Measure[m₀] Ω} (hm : m ≤ m₀) [SFinite (μ.trim hm)]
    {𝒰 : Set (Ω → EReal)} (h𝒰_meas : ∀ U ∈ 𝒰, AEMeasurable[m] U (μ.trim hm))
    {Z : Ω → EReal} (hZ : AEMeasurable[m] Z (μ.trim hm)) (hUZ : ∀ U ∈ 𝒰, U ≤ᵐ[μ] Z) :
    familyEssSupEReal (μ.trim hm) 𝒰 ≤ᵐ[μ] Z := by
  have hUZ_trim : ∀ U ∈ 𝒰, U ≤ᵐ[μ.trim hm] Z := fun U hU ↦
    ae_le_trim_of_aemeasurable_ereal hm (h𝒰_meas U hU) hZ (hUZ U hU)
  exact ae_le_of_ae_le_trim
    (familyEssSupEReal_ae_le_of_le_ae (μ := μ.trim hm) h𝒰_meas hUZ_trim)

/-- Complete conditional sub-$\sigma$-algebra characterization of
`familyEssSupEReal (μ.trim hm) 𝒰`: it is `Measurable[m]`, lies `μ`-a.e. above every `U ∈ 𝒰`, and
is dominated `μ`-a.e. by every `m`-a.e. measurable upper bound `Z`. -/
theorem isFamilyEssSupEReal_trim {μ : Measure[m₀] Ω} (hm : m ≤ m₀) [SFinite (μ.trim hm)]
    {𝒰 : Set (Ω → EReal)} (h𝒰_meas : ∀ U ∈ 𝒰, AEMeasurable[m] U (μ.trim hm)) :
    Measurable[m] (familyEssSupEReal (μ.trim hm) 𝒰) ∧
      (∀ U ∈ 𝒰, U ≤ᵐ[μ] familyEssSupEReal (μ.trim hm) 𝒰) ∧
      ∀ Z : Ω → EReal, AEMeasurable[m] Z (μ.trim hm) → (∀ U ∈ 𝒰, U ≤ᵐ[μ] Z) →
        familyEssSupEReal (μ.trim hm) 𝒰 ≤ᵐ[μ] Z :=
  ⟨measurable_familyEssSupEReal (μ.trim hm) 𝒰,
    fun _ hU ↦ ae_le_familyEssSupEReal_trim hm h𝒰_meas hU,
    fun _ hZ hUZ ↦ familyEssSupEReal_trim_ae_le hm h𝒰_meas hZ hUZ⟩

/-- Over a countable index sort, `familyEssSupEReal (μ.trim hm) (range X)` agrees `μ`-almost
everywhere with the pointwise supremum `fun ω ↦ ⨆ i, X i ω`. -/
theorem familyEssSupEReal_trim_range_ae_eq_iSup {μ : Measure[m₀] Ω} (hm : m ≤ m₀)
    [SFinite (μ.trim hm)] {ι : Sort*} [Countable ι] {X : ι → Ω → EReal}
    (hX : ∀ i, AEMeasurable[m] (X i) (μ.trim hm)) :
    familyEssSupEReal (μ.trim hm) (range X) =ᵐ[μ] fun ω ↦ ⨆ i, X i ω :=
  ae_eq_of_ae_eq_trim (familyEssSupEReal_range_ae_eq_iSup (μ := μ.trim hm) hX)

/-- Subadditivity of `familyEssSupEReal (μ.trim hm) (range ·)` for `m`-a.e. measurable
real-valued families. -/
theorem familyEssSupEReal_trim_range_coe_add_le {μ : Measure[m₀] Ω} (hm : m ≤ m₀)
    [SFinite (μ.trim hm)] {ι : Sort*} {f g : ι → Ω → ℝ}
    (hf : ∀ i, AEMeasurable[m] (f i) (μ.trim hm))
    (hg : ∀ i, AEMeasurable[m] (g i) (μ.trim hm)) :
    familyEssSupEReal (μ.trim hm) (range fun i ω ↦ ((f i ω + g i ω : ℝ) : EReal)) ≤ᵐ[μ]
      familyEssSupEReal (μ.trim hm) (range fun i ω ↦ (f i ω : EReal)) +
        familyEssSupEReal (μ.trim hm) (range fun i ω ↦ (g i ω : EReal)) :=
  ae_le_of_ae_le_trim
    (familyEssSupEReal_range_coe_add_le (μ := μ.trim hm) hf hg)

/-- Positive scalar homogeneity of `familyEssSupEReal (μ.trim hm) (range ·)` for `m`-a.e.
measurable real-valued families (`0 < c`). -/
theorem familyEssSupEReal_trim_range_coe_const_mul_of_pos {μ : Measure[m₀] Ω} (hm : m ≤ m₀)
    [SFinite (μ.trim hm)] {ι : Sort*} {f : ι → Ω → ℝ} {c : ℝ} (hc : 0 < c)
    (hf : ∀ i, AEMeasurable[m] (f i) (μ.trim hm)) :
    familyEssSupEReal (μ.trim hm) (range fun i ω ↦ ((c * f i ω : ℝ) : EReal)) =ᵐ[μ]
      fun ω ↦ (c : EReal) *
        familyEssSupEReal (μ.trim hm) (range fun i ω ↦ (f i ω : EReal)) ω :=
  ae_eq_of_ae_eq_trim
    (familyEssSupEReal_range_coe_const_mul_of_pos (μ := μ.trim hm) hc hf)

/-- Nonnegative scalar homogeneity of `familyEssSupEReal (μ.trim hm) (range ·)` over a nonempty
index sort (`0 ≤ c`). -/
theorem familyEssSupEReal_trim_range_coe_const_mul_of_nonneg {μ : Measure[m₀] Ω} (hm : m ≤ m₀)
    [SFinite (μ.trim hm)] {ι : Sort*} [Nonempty ι] {f : ι → Ω → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hf : ∀ i, AEMeasurable[m] (f i) (μ.trim hm)) :
    familyEssSupEReal (μ.trim hm) (range fun i ω ↦ ((c * f i ω : ℝ) : EReal)) =ᵐ[μ]
      fun ω ↦ (c : EReal) *
        familyEssSupEReal (μ.trim hm) (range fun i ω ↦ (f i ω : EReal)) ω :=
  ae_eq_of_ae_eq_trim
    (familyEssSupEReal_range_coe_const_mul_of_nonneg (μ := μ.trim hm) hc hf)

/-- Translation equivariance of `familyEssSupEReal (μ.trim hm) (range ·)` under adding an
`m`-a.e. measurable real shift `h : Ω → ℝ`. -/
theorem familyEssSupEReal_trim_range_coe_add_right {μ : Measure[m₀] Ω} (hm : m ≤ m₀)
    [SFinite (μ.trim hm)] {ι : Sort*} {f : ι → Ω → ℝ} {h : Ω → ℝ}
    (hf : ∀ i, AEMeasurable[m] (f i) (μ.trim hm)) (hh : AEMeasurable[m] h (μ.trim hm)) :
    familyEssSupEReal (μ.trim hm) (range fun i ω ↦ ((f i ω + h ω : ℝ) : EReal)) =ᵐ[μ]
      fun ω ↦ familyEssSupEReal (μ.trim hm) (range fun i ω ↦ (f i ω : EReal)) ω +
        (h ω : EReal) :=
  ae_eq_of_ae_eq_trim
    (familyEssSupEReal_range_coe_add_right (μ := μ.trim hm) hf hh)

/-- Upper-bound property for the sub-$\sigma$-algebra essential supremum
`familyEssSup (μ.trim hm) 𝒰` against `μ`. -/
theorem ae_le_familyEssSup_trim {μ : Measure[m₀] Ω} (hm : m ≤ m₀) [SFinite (μ.trim hm)]
    {𝒰 : Set (Ω → ℝ)} (h𝒰_meas : ∀ U ∈ 𝒰, AEMeasurable[m] U (μ.trim hm))
    (hB : ∃ B : Ω → ℝ, AEMeasurable[m] B (μ.trim hm) ∧ ∀ U ∈ 𝒰, U ≤ᵐ[μ] B)
    {U : Ω → ℝ} (hU : U ∈ 𝒰) :
    U ≤ᵐ[μ] familyEssSup (μ.trim hm) 𝒰 := by
  obtain ⟨B, hB_meas, hB_ge⟩ := hB
  have hB_trim : ∃ B : Ω → ℝ, AEMeasurable[m] B (μ.trim hm) ∧
      ∀ U ∈ 𝒰, U ≤ᵐ[μ.trim hm] B :=
    ⟨B, hB_meas, fun V hV ↦ ae_le_trim_of_aemeasurable hm (h𝒰_meas V hV) hB_meas (hB_ge V hV)⟩
  exact ae_le_of_ae_le_trim (ae_le_familyEssSup (μ := μ.trim hm) h𝒰_meas hB_trim hU)

/-- Least-upper-bound property for the sub-$\sigma$-algebra essential supremum
`familyEssSup (μ.trim hm) 𝒰` with respect to `μ`: any `m`-a.e. measurable `Z` satisfying
`U ≤ᵐ[μ] Z` for all `U ∈ 𝒰` satisfies `familyEssSup (μ.trim hm) 𝒰 ≤ᵐ[μ] Z`. -/
theorem familyEssSup_trim_ae_le {μ : Measure[m₀] Ω} (hm : m ≤ m₀) [SFinite (μ.trim hm)]
    {𝒰 : Set (Ω → ℝ)} (h𝒰_ne : 𝒰.Nonempty)
    (h𝒰_meas : ∀ U ∈ 𝒰, AEMeasurable[m] U (μ.trim hm))
    (hB : ∃ B : Ω → ℝ, AEMeasurable[m] B (μ.trim hm) ∧ ∀ U ∈ 𝒰, U ≤ᵐ[μ] B)
    {Z : Ω → ℝ} (hZ : AEMeasurable[m] Z (μ.trim hm)) (hUZ : ∀ U ∈ 𝒰, U ≤ᵐ[μ] Z) :
    familyEssSup (μ.trim hm) 𝒰 ≤ᵐ[μ] Z := by
  obtain ⟨B, hB_meas, hB_ge⟩ := hB
  have hB_trim : ∃ B : Ω → ℝ, AEMeasurable[m] B (μ.trim hm) ∧
      ∀ U ∈ 𝒰, U ≤ᵐ[μ.trim hm] B :=
    ⟨B, hB_meas, fun V hV ↦ ae_le_trim_of_aemeasurable hm (h𝒰_meas V hV) hB_meas (hB_ge V hV)⟩
  have hUZ_trim : ∀ U ∈ 𝒰, U ≤ᵐ[μ.trim hm] Z := fun U hU ↦
    ae_le_trim_of_aemeasurable hm (h𝒰_meas U hU) hZ (hUZ U hU)
  exact ae_le_of_ae_le_trim
    (familyEssSup_ae_le (μ := μ.trim hm) h𝒰_ne h𝒰_meas hB_trim hZ hUZ_trim)

/-- Complete conditional sub-$\sigma$-algebra characterization of
`familyEssSup (μ.trim hm) 𝒰`: it is `Measurable[m]`, lies `μ`-a.e. above every `U ∈ 𝒰`, and
is dominated `μ`-a.e. by every `m`-a.e. measurable upper bound `Z`. -/
theorem isFamilyEssSup_trim {μ : Measure[m₀] Ω} (hm : m ≤ m₀) [SFinite (μ.trim hm)]
    {𝒰 : Set (Ω → ℝ)} (h𝒰_ne : 𝒰.Nonempty)
    (h𝒰_meas : ∀ U ∈ 𝒰, AEMeasurable[m] U (μ.trim hm))
    (hB : ∃ B : Ω → ℝ, AEMeasurable[m] B (μ.trim hm) ∧ ∀ U ∈ 𝒰, U ≤ᵐ[μ] B) :
    Measurable[m] (familyEssSup (μ.trim hm) 𝒰) ∧
      (∀ U ∈ 𝒰, U ≤ᵐ[μ] familyEssSup (μ.trim hm) 𝒰) ∧
      ∀ Z : Ω → ℝ, AEMeasurable[m] Z (μ.trim hm) → (∀ U ∈ 𝒰, U ≤ᵐ[μ] Z) →
        familyEssSup (μ.trim hm) 𝒰 ≤ᵐ[μ] Z :=
  ⟨measurable_familyEssSup (μ.trim hm) 𝒰,
    fun _ hU ↦ ae_le_familyEssSup_trim hm h𝒰_meas hB hU,
    fun _ hZ hUZ ↦ familyEssSup_trim_ae_le hm h𝒰_ne h𝒰_meas hB hZ hUZ⟩

/-- Upward-directed monotone sequence attainment for `familyEssSup (μ.trim hm) 𝒰` with
convergence `μ`-almost everywhere. -/
theorem exists_monotone_seq_tendsto_ae_familyEssSup_trim {μ : Measure[m₀] Ω} (hm : m ≤ m₀)
    [SFinite (μ.trim hm)] {𝒰 : Set (Ω → ℝ)} (h𝒰_ne : 𝒰.Nonempty)
    (h𝒰_meas : ∀ U ∈ 𝒰, AEMeasurable[m] U (μ.trim hm))
    (hB : ∃ B : Ω → ℝ, AEMeasurable[m] B (μ.trim hm) ∧ ∀ U ∈ 𝒰, U ≤ᵐ[μ] B)
    (hmax : ∀ U ∈ 𝒰, ∀ V ∈ 𝒰, (fun ω ↦ max (U ω) (V ω)) ∈ 𝒰) :
    ∃ u : ℕ → Ω → ℝ, (∀ n, u n ∈ 𝒰) ∧ (∀ n ω, u n ω ≤ u (n + 1) ω) ∧
      ∀ᵐ ω ∂μ, Tendsto (fun n ↦ u n ω) atTop (𝓝 (familyEssSup (μ.trim hm) 𝒰 ω)) := by
  obtain ⟨B, hB_meas, hB_ge⟩ := hB
  have hB_trim : ∃ B : Ω → ℝ, AEMeasurable[m] B (μ.trim hm) ∧
      ∀ U ∈ 𝒰, U ≤ᵐ[μ.trim hm] B :=
    ⟨B, hB_meas, fun V hV ↦ ae_le_trim_of_aemeasurable hm (h𝒰_meas V hV) hB_meas (hB_ge V hV)⟩
  obtain ⟨u, hu, hmono, htend⟩ :=
    exists_monotone_seq_tendsto_ae_familyEssSup (μ := μ.trim hm) h𝒰_ne h𝒰_meas hB_trim hmax
  exact ⟨u, hu, hmono, ae_of_ae_trim hm htend⟩

/-- **`m`-measurable upper envelope of an arbitrary family**: for any sub-$\sigma$-algebra
`m ≤ m₀` with `[SFinite (μ.trim hm)]` and any nonempty family `𝒰 : Set (Ω → ℝ)` (without
requiring `𝒰` to be `m`-measurable) admitting an `m`-measurable upper bound `U ≤ᵐ[μ] B` for all
`U ∈ 𝒰`, there exists an `m`-measurable function `Y` satisfying `U ≤ᵐ[μ] Y` for all `U ∈ 𝒰` and
`Y ≤ᵐ[μ] Z` for every `m`-a.e. measurable `Z` with `∀ U ∈ 𝒰, U ≤ᵐ[μ] Z`. -/
theorem exists_measurable_family_upperEnvelope {μ : Measure[m₀] Ω} (hm : m ≤ m₀)
    [SFinite (μ.trim hm)] {𝒰 : Set (Ω → ℝ)} (h𝒰_ne : 𝒰.Nonempty)
    (hB : ∃ B : Ω → ℝ, Measurable[m] B ∧ ∀ U ∈ 𝒰, U ≤ᵐ[μ] B) :
    ∃ Y : Ω → ℝ, Measurable[m] Y ∧ (∀ U ∈ 𝒰, U ≤ᵐ[μ] Y) ∧
      ∀ Z : Ω → ℝ, AEMeasurable[m] Z (μ.trim hm) → (∀ U ∈ 𝒰, U ≤ᵐ[μ] Z) → Y ≤ᵐ[μ] Z := by
  obtain ⟨B, hB_meas, hB_ge⟩ := hB
  have hL : ∃ L : Ω → ℝ, Measurable[m] L ∧ ∀ V ∈ Neg.neg '' 𝒰, L ≤ᵐ[μ] V := by
    refine ⟨-B, measurable_neg.comp hB_meas, ?_⟩
    rintro _ ⟨U, hU, rfl⟩
    filter_upwards [hB_ge U hU] with ω hω
    exact neg_le_neg hω
  obtain ⟨W, hW_meas, hW_le, hW_max⟩ :=
    exists_measurable_family_lowerEnvelope hm (h𝒰_ne.image _) hL
  refine ⟨-W, measurable_neg.comp hW_meas, fun U hU ↦ ?_, fun Z hZ hUZ ↦ ?_⟩
  · filter_upwards [hW_le (-U) ⟨U, hU, rfl⟩] with ω hω
    exact le_neg.mp hω
  · have hZ_le : -Z ≤ᵐ[μ] W := by
      refine hW_max (-Z) hZ.neg ?_
      rintro _ ⟨U, hU, rfl⟩
      filter_upwards [hUZ U hU] with ω hω
      exact neg_le_neg hω
    filter_upwards [hZ_le] with ω hω
    exact neg_le.mp hω

/-- **Singleton `m`-measurable upper envelope**: for any sub-$\sigma$-algebra `m ≤ m₀` with
`[SFinite (μ.trim hm)]` and any function `U : Ω → ℝ` bounded above `μ`-almost everywhere by
an `m`-measurable function `B`, there exists an `m`-measurable function `Y : Ω → ℝ` satisfying
`U ≤ᵐ[μ] Y` and `Y ≤ᵐ[μ] Z` for every `m`-measurable `Z` with `U ≤ᵐ[μ] Z`. -/
theorem exists_measurable_upperEnvelope {μ : Measure[m₀] Ω} (hm : m ≤ m₀)
    [SFinite (μ.trim hm)] (U : Ω → ℝ)
    (hB : ∃ B : Ω → ℝ, Measurable[m] B ∧ U ≤ᵐ[μ] B) :
    ∃ Y : Ω → ℝ, Measurable[m] Y ∧ U ≤ᵐ[μ] Y ∧
      ∀ Z : Ω → ℝ, Measurable[m] Z → U ≤ᵐ[μ] Z → Y ≤ᵐ[μ] Z := by
  obtain ⟨B, hB_meas, hB_ge⟩ := hB
  obtain ⟨Y, hY_meas, hUY, h_min⟩ := exists_measurable_family_upperEnvelope hm
    (𝒰 := {U}) (singleton_nonempty U) ⟨B, hB_meas, fun _ hV ↦ hV ▸ hB_ge⟩
  exact ⟨Y, hY_meas, hUY U (mem_singleton U),
    fun Z hZ hUZ ↦ h_min Z hZ.aemeasurable fun _ hV ↦ hV ▸ hUZ⟩

end SubSigmaAlgebra

/-! ### 4. Separation and Sharpness Witnesses on Lebesgue Measure -/

section Witnesses

/-- Point-spike indicator modification equal to `0` away from `t` and `1` at `t`. -/
@[expose]
noncomputable def pointSpikeFn (t x : ℝ) : ℝ := if x = t then 1 else 0

/-- Evaluation lemma for `MeasureTheory.pointSpikeFn`. -/
@[simp, grind =]
theorem pointSpikeFn_apply (t x : ℝ) : pointSpikeFn t x = if x = t then 1 else 0 := by
  rfl

/-- The uncountable family of all single-point spikes `{pointSpikeFn t | t : ℝ}`. -/
@[expose]
noncomputable def pointSpikeFamily : Set (ℝ → ℝ) := range pointSpikeFn

/-- Definitional unfolding of `MeasureTheory.pointSpikeFamily`. -/
theorem pointSpikeFamily_def : pointSpikeFamily = range pointSpikeFn := by
  rfl

private lemma measurable_pointSpikeFn (t : ℝ) : Measurable (pointSpikeFn t) :=
  Measurable.ite (measurableSet_singleton t) measurable_const measurable_const

private lemma pointSpikeFn_ae_eq_zero (t : ℝ) :
    pointSpikeFn t =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] 0 := by
  rw [Filter.EventuallyEq, ae_iff]
  have hsub : {x : ℝ | pointSpikeFn t x ≠ (0 : ℝ → ℝ) x} ⊆ {t} := fun x hx ↦ by
    by_contra hxt
    exact hx (ite_eq_right hxt)
  refine measure_mono_null hsub ?_
  exact le_antisymm ((Measure.restrict_apply_le _ _).trans (by simp)) zero_le

/-- **Uncountable family separation witness**: on `([0, 1], volume)`, the uncountable family
`pointSpikeFamily` has essential supremum `0` almost everywhere, even though every point `x`
lies in the spike locus of `pointSpikeFn x`. -/
theorem familyEssSup_pointSpikeFamily_ae_eq_zero :
    familyEssSup (volume.restrict (Icc (0 : ℝ) 1)) pointSpikeFamily =ᵐ[
      volume.restrict (Icc (0 : ℝ) 1)] 0 := by
  let μ := volume.restrict (Icc (0 : ℝ) 1)
  have h_ne : pointSpikeFamily.Nonempty := ⟨pointSpikeFn 0, 0, rfl⟩
  have h_meas : ∀ U ∈ pointSpikeFamily, AEMeasurable U μ := by
    rintro _ ⟨t, rfl⟩
    exact (measurable_pointSpikeFn t).aemeasurable
  have h_B : ∃ B : ℝ → ℝ, AEMeasurable B μ ∧ ∀ U ∈ pointSpikeFamily, U ≤ᵐ[μ] B := by
    refine ⟨fun _ ↦ 1, aemeasurable_const, ?_⟩
    rintro _ ⟨t, rfl⟩
    exact ae_of_all _ fun x ↦ by dsimp [pointSpikeFn]; split_ifs <;> norm_num
  refine EventuallyLE.antisymm ?_ ?_
  · refine familyEssSup_ae_le h_ne h_meas h_B aemeasurable_const ?_
    rintro _ ⟨t, rfl⟩
    exact (pointSpikeFn_ae_eq_zero t).le
  · exact (pointSpikeFn_ae_eq_zero 0).symm.le.trans
      (ae_le_familyEssSup h_meas h_B ⟨0, rfl⟩)

/-- Everywhere on `ℝ`, the naive pointwise supremum `sSup {y | ∃ U ∈ pointSpikeFamily, U x = y}`
equals `1` (strictly above the essential supremum `0`). -/
theorem sSup_pointSpikeFamily_eq_one (x : ℝ) :
    sSup {y : ℝ | ∃ U ∈ pointSpikeFamily, U x = y} = 1 := by
  refine le_antisymm (csSup_le ?_ ?_) (le_csSup ⟨1, ?_⟩ ⟨pointSpikeFn x, ⟨x, rfl⟩, by simp⟩)
  · exact ⟨1, pointSpikeFn x, ⟨x, rfl⟩, by simp⟩
  · rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
    dsimp [pointSpikeFn]
    split_ifs <;> norm_num
  · rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
    dsimp [pointSpikeFn]
    split_ifs <;> norm_num

/-- On `([0, 1], volume)`, `familyEssSup` of `pointSpikeFamily` is not almost everywhere equal to
its pointwise supremum `1`. -/
theorem not_familyEssSup_pointSpikeFamily_ae_eq_one :
    ¬ familyEssSup (volume.restrict (Icc (0 : ℝ) 1)) pointSpikeFamily =ᵐ[
      volume.restrict (Icc (0 : ℝ) 1)] fun _ ↦ 1 := by
  intro h1
  have h01 : (0 : ℝ → ℝ) =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] fun _ ↦ 1 :=
    familyEssSup_pointSpikeFamily_ae_eq_zero.symm.trans h1
  have hnull : volume.restrict (Icc (0 : ℝ) 1) univ = 0 := by
    rw [← measure_mono_null (fun x _ ↦ show (0 : ℝ) ≠ (1 : ℝ) from zero_ne_one)
      (ae_iff.mp h01)]
  rw [Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Icc] at hnull
  norm_num at hnull

private lemma measurable_leftHalfStep_aux : Measurable leftHalfStep := by
  have h : leftHalfStep = fun x : ℝ ↦ if x < 1 / 2 then (0 : ℝ) else 1 := by
    ext x
    exact leftHalfStep_apply x
  rw [h]
  exact Measurable.ite (measurableSet_lt measurable_id measurable_const)
    measurable_const measurable_const

private lemma measurable_rightHalfStep_aux : Measurable rightHalfStep := by
  have h : rightHalfStep = fun x : ℝ ↦ if x < 1 / 2 then (1 : ℝ) else 0 := by
    ext x
    exact rightHalfStep_apply x
  rw [h]
  exact Measurable.ite (measurableSet_lt measurable_id measurable_const)
    measurable_const measurable_const

/-- On `([0, 1], volume)`, the two-function pair `{leftHalfStep, rightHalfStep}` has essential
supremum `1` almost everywhere. -/
theorem familyEssSup_pair_halfStep_ae_eq_one :
    familyEssSup (volume.restrict (Icc (0 : ℝ) 1)) {leftHalfStep, rightHalfStep} =ᵐ[
      volume.restrict (Icc (0 : ℝ) 1)] fun _ ↦ 1 := by
  let μ := volume.restrict (Icc (0 : ℝ) 1)
  have h_ne : ({leftHalfStep, rightHalfStep} : Set (ℝ → ℝ)).Nonempty :=
    ⟨leftHalfStep, mem_insert _ _⟩
  have h_meas : ∀ U ∈ ({leftHalfStep, rightHalfStep} : Set (ℝ → ℝ)), AEMeasurable U μ := by
    intro U hU
    rcases mem_insert_iff.mp hU with rfl | hU'
    · exact measurable_leftHalfStep_aux.aemeasurable
    · rw [mem_singleton_iff.mp hU']
      exact measurable_rightHalfStep_aux.aemeasurable
  have h_le1 : ∀ U ∈ ({leftHalfStep, rightHalfStep} : Set (ℝ → ℝ)),
      U ≤ᵐ[μ] fun _ ↦ (1 : ℝ) := by
    intro U hU
    refine ae_of_all _ fun x ↦ ?_
    rcases mem_insert_iff.mp hU with rfl | hU'
    · rw [leftHalfStep_apply]; split_ifs <;> norm_num
    · rw [mem_singleton_iff.mp hU', rightHalfStep_apply]; split_ifs <;> norm_num
  have h_B : ∃ B : ℝ → ℝ, AEMeasurable B μ ∧
      ∀ U ∈ ({leftHalfStep, rightHalfStep} : Set (ℝ → ℝ)), U ≤ᵐ[μ] B :=
    ⟨fun _ ↦ 1, aemeasurable_const, h_le1⟩
  refine EventuallyLE.antisymm
    (familyEssSup_ae_le h_ne h_meas h_B aemeasurable_const h_le1) ?_
  have h1 := ae_le_familyEssSup h_meas h_B (mem_insert leftHalfStep {rightHalfStep})
  have h2 := ae_le_familyEssSup h_meas h_B
    (mem_insert_of_mem leftHalfStep (mem_singleton rightHalfStep))
  filter_upwards [h1, h2] with x hx1 hx2
  by_cases hx : x < 1 / 2
  · rw [rightHalfStep_apply, ite_eq_left hx] at hx2
    exact hx2
  · rw [leftHalfStep_apply, ite_eq_right hx] at hx1
    exact hx1

/-- **Sharpness of upward-directedness**: although `{leftHalfStep, rightHalfStep}` has
essential supremum `1` almost everywhere on `[0, 1]`, no sequence `u : ℕ → ℝ → ℝ` with values
in `{leftHalfStep, rightHalfStep}` converges almost everywhere to `1`. -/
theorem not_exists_seq_halfStep_tendsto_ae_one :
    ¬ ∃ u : ℕ → ℝ → ℝ, (∀ n, u n ∈ ({leftHalfStep, rightHalfStep} : Set (ℝ → ℝ))) ∧
      ∀ᵐ x ∂volume.restrict (Icc (0 : ℝ) 1), Tendsto (fun n ↦ u n x) atTop (𝓝 1) := by
  rintro ⟨u, hu, htend⟩
  let μ := volume.restrict (Icc (0 : ℝ) 1)
  have h_exists_mem : ∀ s : Set ℝ, μ s ≠ 0 →
      ∃ x ∈ s, Tendsto (fun n ↦ u n x) atTop (𝓝 1) := by
    intro s hs
    by_contra h_none
    push Not at h_none
    have hsub : s ⊆ {x | ¬ Tendsto (fun n ↦ u n x) atTop (𝓝 1)} := fun x hx ↦ h_none x hx
    exact hs (measure_mono_null hsub (ae_iff.mp htend))
  have hA1_ne : μ (Ico (0 : ℝ) (1 / 2)) ≠ 0 := by
    have hsub : Ico (0 : ℝ) (1 / 2) ⊆ Icc (0 : ℝ) 1 :=
      Ico_subset_Icc_self.trans (Icc_subset_Icc_right (by norm_num))
    dsimp only [μ]
    rw [Measure.restrict_apply measurableSet_Ico, inter_eq_self_of_subset_left hsub,
      Real.volume_Ico]
    norm_num
  have hA2_ne : μ (Icc (1 / 2 : ℝ) 1) ≠ 0 := by
    have hsub : Icc (1 / 2 : ℝ) 1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_left (by norm_num)
    dsimp only [μ]
    rw [Measure.restrict_apply measurableSet_Icc, inter_eq_self_of_subset_left hsub,
      Real.volume_Icc]
    norm_num
  obtain ⟨x₁, hx₁_mem, hx₁_tend⟩ := h_exists_mem (Ico (0 : ℝ) (1 / 2)) hA1_ne
  obtain ⟨x₂, hx₂_mem, hx₂_tend⟩ := h_exists_mem (Icc (1 / 2 : ℝ) 1) hA2_ne
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
    (hx₁_tend.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)))
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp
    (hx₂_tend.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)))
  set N := max N₁ N₂
  have hN_right : u N = rightHalfStep := by
    rcases mem_insert_iff.mp (hu N) with h | h
    · exfalso
      have hgt := hN₁ N (le_max_left N₁ N₂)
      rw [h, leftHalfStep_apply, ite_eq_left hx₁_mem.2] at hgt
      norm_num at hgt
    · exact mem_singleton_iff.mp h
  have hN_left : u N = leftHalfStep := by
    rcases mem_insert_iff.mp (hu N) with h | h
    · exact h
    · exfalso
      have hgt := hN₂ N (le_max_right N₁ N₂)
      rw [mem_singleton_iff.mp h, rightHalfStep_apply, ite_eq_right (not_lt_of_ge hx₂_mem.1)]
        at hgt
      norm_num at hgt
  have h01 : leftHalfStep 0 = rightHalfStep 0 := by
    rw [← hN_left, ← hN_right]
  simp only [leftHalfStep_apply, rightHalfStep_apply, show (0 : ℝ) < 1 / 2 by norm_num,
    ↓reduceIte] at h01
  norm_num at h01

/-- **Sub-$\sigma$-algebra upper-envelope separation witness**: on `([-1, 1], volume)` with the
trivial sub-$\sigma$-algebra `⊥`, the `⊥`-measurable upper envelope `Y` of
`U x = if x < 0 then 0 else 1` exists by `exists_measurable_upperEnvelope` and necessarily
satisfies `Y =ᵐ[μ] fun _ ↦ 1`, strictly above `U` on `[-1, 0)`. -/
theorem measurable_bot_upperEnvelope_step_ae_eq_one :
    let μ := volume.restrict (Icc (-1 : ℝ) 1)
    let U : ℝ → ℝ := fun x ↦ if x < 0 then 0 else 1
    (∃ Y : ℝ → ℝ, @Measurable ℝ ℝ ⊥ _ Y ∧ U ≤ᵐ[μ] Y ∧
      ∀ Z : ℝ → ℝ, @Measurable ℝ ℝ ⊥ _ Z → U ≤ᵐ[μ] Z → Y ≤ᵐ[μ] Z) ∧
    ∀ Y : ℝ → ℝ, @Measurable ℝ ℝ ⊥ _ Y → U ≤ᵐ[μ] Y →
      (∀ Z : ℝ → ℝ, @Measurable ℝ ℝ ⊥ _ Z → U ≤ᵐ[μ] Z → Y ≤ᵐ[μ] Z) →
      Y =ᵐ[μ] (fun _ ↦ 1) ∧ ¬ Y ≤ᵐ[μ] U := by
  intro μ U
  have h_exists : ∃ Y : ℝ → ℝ, @Measurable ℝ ℝ ⊥ _ Y ∧ U ≤ᵐ[μ] Y ∧
      ∀ Z : ℝ → ℝ, @Measurable ℝ ℝ ⊥ _ Z → U ≤ᵐ[μ] Z → Y ≤ᵐ[μ] Z := by
    refine exists_measurable_upperEnvelope (m := ⊥) (m₀ := inferInstance) bot_le U ?_
    refine ⟨fun _ ↦ 1, measurable_const, ae_of_all _ fun x ↦ ?_⟩
    dsimp [U]
    split_ifs <;> norm_num
  refine ⟨h_exists, fun Y hY_meas hUY hY_min ↦ ?_⟩
  have h_const_of_bot : ∀ f : ℝ → ℝ, @Measurable ℝ ℝ ⊥ _ f → ∀ x, f x = f 0 := by
    intro f hf x
    have hpre : @MeasurableSet ℝ ⊥ (f ⁻¹' {f 0}) := hf (measurableSet_singleton (f 0))
    rcases MeasurableSpace.measurableSet_bot_iff.mp hpre with h_empty | h_univ
    · exfalso
      have : (0 : ℝ) ∈ (∅ : Set ℝ) := h_empty ▸ mem_singleton (f 0)
      exact this
    · have : x ∈ (univ : Set ℝ) := mem_univ x
      rw [← h_univ] at this
      exact mem_singleton_iff.mp this
  have hY_const : ∀ x, Y x = Y 0 := h_const_of_bot Y hY_meas
  have hA2_ne : μ (Icc (0 : ℝ) 1) ≠ 0 := by
    have hsub : Icc (0 : ℝ) 1 ⊆ Icc (-1 : ℝ) 1 := Icc_subset_Icc_left (by norm_num)
    dsimp only [μ]
    rw [Measure.restrict_apply measurableSet_Icc, inter_eq_self_of_subset_left hsub,
      Real.volume_Icc]
    norm_num
  have h_one_le_Y : 1 ≤ Y 0 := by
    by_contra h_lt
    push Not at h_lt
    have hsub : Icc (0 : ℝ) 1 ⊆ {x | ¬ U x ≤ Y x} := by
      intro x hx hle
      rw [hY_const x] at hle
      dsimp [U] at hle
      rw [ite_eq_right (not_lt_of_ge hx.1)] at hle
      linarith
    exact hA2_ne (measure_mono_null hsub (ae_iff.mp hUY))
  have hY_le_one_ae : Y ≤ᵐ[μ] fun _ ↦ (1 : ℝ) := by
    refine hY_min (fun _ ↦ 1) measurable_const (ae_of_all _ fun x ↦ ?_)
    dsimp [U]
    split_ifs <;> norm_num
  have hμ_univ : μ univ ≠ 0 := by
    dsimp only [μ]
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Icc]
    norm_num
  have hY_le_one : Y 0 ≤ 1 := by
    by_contra h_gt
    push Not at h_gt
    have hsub : univ ⊆ {x | ¬ Y x ≤ (1 : ℝ)} := fun x _ hle ↦ by
      rw [hY_const x] at hle
      linarith
    exact hμ_univ (measure_mono_null hsub (ae_iff.mp hY_le_one_ae))
  have hY_one : Y 0 = 1 := le_antisymm hY_le_one h_one_le_Y
  have hY_ae : Y =ᵐ[μ] fun _ ↦ 1 := ae_of_all _ fun x ↦ by rw [hY_const x, hY_one]
  refine ⟨hY_ae, fun hYU ↦ ?_⟩
  have hA1_ne : μ (Ico (-1 : ℝ) 0) ≠ 0 := by
    have hsub : Ico (-1 : ℝ) 0 ⊆ Icc (-1 : ℝ) 1 :=
      Ico_subset_Icc_self.trans (Icc_subset_Icc_right (by norm_num))
    dsimp only [μ]
    rw [Measure.restrict_apply measurableSet_Ico, inter_eq_self_of_subset_left hsub,
      Real.volume_Ico]
    norm_num
  have hsub : Ico (-1 : ℝ) 0 ⊆ {x | ¬ Y x ≤ U x} := by
    intro x hx hle
    rw [hY_const x, hY_one] at hle
    dsimp [U] at hle
    rw [ite_eq_left hx.2] at hle
    norm_num at hle
  exact hA1_ne (measure_mono_null hsub (ae_iff.mp hYU))

end Witnesses

end MeasureTheory
