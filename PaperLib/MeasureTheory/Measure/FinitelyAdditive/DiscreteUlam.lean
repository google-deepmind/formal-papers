module

public import PaperLib.MeasureTheory.Measure.FinitelyAdditive.Integral
public import PaperLib.MeasureTheory.Measure.SetUltrafilter
public import PaperLib.SetTheory.BanachBiorthogonalConsistency.MartinsAxiom
public import PaperLib.SetTheory.Cardinal.UlamMatrix
public import PaperLib.SetTheory.Cardinal.WeakPower

import PaperLib.MeasureTheory.Measure.AtomlessTransport
import Mathlib.Analysis.Real.Cardinality
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Real-Valued Measurable Cardinals, Ulam's Theorem, and Discrete Atomic Measures

This module develops real-valued measurable cardinals (`PaperLib.Cardinal.IsRealValuedMeasurable`),
Ulam-nonmeasurable carrier types (`PaperLib.MeasureTheory.IsUlamNonmeasurable`), Ulam's full 1930
theorem in ZFC (successor and singular preservation, weak inaccessibility of the least real-valued
measurable cardinal, and Ulam's dichotomy between two-valued measurable cardinals and real-valued
measurability of the continuum), and the atomicity, countable Dirac support, and singleton-vanishing
purely finitely additive characterizations for finite measures and bounded charges on
Ulam-nonmeasurable discrete spaces, together with Borel sharpness on `[0, 1]` and `ℝ`.

## Main definitions

- `PaperLib.Cardinal.IsRealValuedMeasurable`: cardinals carrying a probability measure on the
  discrete `σ`-algebra vanishing on all singletons.
- `PaperLib.MeasureTheory.IsUlamNonmeasurable`: types on which every finite discrete measure
  vanishing on singletons is zero.

## Main results

- `PaperLib.Cardinal.isRealValuedMeasurable_iff`,
  `PaperLib.Cardinal.IsTwoValuedMeasurable.isRealValuedMeasurable`,
  `PaperLib.Cardinal.IsRealValuedMeasurable.mono`,
  `PaperLib.Cardinal.isRealValuedMeasurable_lift_iff`,
  `PaperLib.Cardinal.not_isRealValuedMeasurable_of_le_aleph_one`,
  `PaperLib.Cardinal.ContinuumHypothesis.not_isRealValuedMeasurable_continuum`: real-valued
  measurable cardinals and Banach–Kuratowski–Ulam vanishing up to `ℵ₁`.
- `PaperLib.MeasureTheory.isUlamNonmeasurable_iff_not_isRealValuedMeasurable`,
  `PaperLib.MeasureTheory.IsUlamNonmeasurable.of_card_le`,
  `PaperLib.MeasureTheory.IsUlamNonmeasurable.equiv_iff`,
  `PaperLib.MeasureTheory.isUlamNonmeasurable_of_countable`,
  `PaperLib.MeasureTheory.isUlamNonmeasurable_of_card_le_aleph_one`,
  `PaperLib.MeasureTheory.isUlamNonmeasurable_of_card_le_continuum_of_CH`,
  `PaperLib.MeasureTheory.isUlamNonmeasurable_real_of_CH`: Ulam-nonmeasurable types, permanence,
  and concrete examples.
- `PaperLib.Cardinal.not_isRealValuedMeasurable_succ`,
  `PaperLib.Cardinal.not_isRealValuedMeasurable_aleph_nat`,
  `PaperLib.Cardinal.not_isRealValuedMeasurable_of_not_isRegular`,
  `PaperLib.Cardinal.IsSingular.not_isRealValuedMeasurable`,
  `PaperLib.Cardinal.least_isRealValuedMeasurable_isWeaklyInaccessible`,
  `PaperLib.Cardinal.not_isRealValuedMeasurable_aleph_omega0`: Ulam's full theorem (1930) in ZFC,
  weak inaccessibility of the least real-valued measurable cardinal, and nonmeasurability of
  `ℵ_n` and `ℵ_ω`.
- `PaperLib.Cardinal.IsRealValuedMeasurable.isTwoValuedMeasurable_or_continuum`,
  `PaperLib.Cardinal.isRealValuedMeasurable_iff_exists_le_isMeasurable_of_CH`,
  `PaperLib.MeasureTheory.isUlamNonmeasurable_iff_forall_le_not_isMeasurable_of_CH`: Ulam's
  dichotomy theorem and its CH characterization via `Cardinal.IsMeasurable`.
- `PaperLib.MeasureTheory.Measure.eq_zero_of_isUlamNonmeasurable`,
  `PaperLib.MeasureTheory.Measure.diffusePart_eq_zero_of_isUlamNonmeasurable`,
  `PaperLib.MeasureTheory.Measure.eq_atomicPart_of_isUlamNonmeasurable`,
  `PaperLib.MeasureTheory.Measure.eq_sum_dirac_of_isUlamNonmeasurable`,
  `PaperLib.MeasureTheory.Measure.tsum_singleton_eq_of_isUlamNonmeasurable`,
  `PaperLib.MeasureTheory.Measure.hasSum_measureReal_of_isUlamNonmeasurable`,
  `PaperLib.MeasureTheory.Measure.exists_countable_atomic_support_of_isUlamNonmeasurable`,
  `PaperLib.MeasureTheory.Measure.exists_isCountableDiracProbRep_of_isUlamNonmeasurable`:
  atomicity and countable atomic support of finite measures on Ulam-nonmeasurable discrete spaces.
- `PaperLib.MeasureTheory.BoundedCharge.eq_zero_of_isUlamNonmeasurable`,
  `PaperLib.MeasureTheory.BoundedCharge.isPurelyFinitelyAdditive_iff_forall_singleton_eq_zero`,
  `PaperLib.MeasureTheory.BoundedCharge.exists_countable_atomic_support_of_isUlamNonmeasurable`:
  singleton-vanishing pure-finite-additivity equivalence and atomic support for bounded charges.
- `PaperLib.MeasureTheory.Measure.borel_sharpness_Icc_zero_one`,
  `PaperLib.MeasureTheory.Measure.borel_sharpness_real_of_CH`,
  `PaperLib.MeasureTheory.Measure.not_eq_zero_of_not_isFiniteMeasure_top_aleph_one`: Borel and
  infinite-measure sharpness witnesses.

## References

- S. Ulam, *Zur Masstheorie in der allgemeinen Mengenlehre*, Fund. Math. 16 (1930), 140–150.
- S. Banach and K. Kuratowski, *Sur une généralisation du problème de la mesure*, Fund. Math. 14
  (1929), 127–131.
- D. H. Fremlin, *Measure Theory, Vol. 5: Set-Theoretic Measure Theory*, Torres Fremlin, 2008.
- T. Jech, *Set Theory*, 3rd Millennium ed., Springer, 2003, `doi:10.1007/3-540-44761-X`.
- K. P. S. Bhaskara Rao and M. Bhaskara Rao, *Theory of Charges: A Study of Finitely Additive
  Measures*, Pure and Applied Mathematics 109, Academic Press, 1983,
  `doi:10.1016/s0079-8169(09)x6004-6`.
* Alexander Zhdanok, Anna Khuruma, *Decompositions of finitely additive Markov chains and
  invariant measures in discrete space*, arXiv:2105.10418 (2021) (source licensed under CC BY
  4.0).
-/

public section

open scoped Cardinal ENNReal NNReal
open MeasureTheory

universe u v

private lemma map_top_prob_null_of_injective {α : Type u} {β : Type v} {f : α → β}
    (hf : Function.Injective f) (μ : @Measure α ⊤) [@IsProbabilityMeasure α ⊤ μ]
    [@NullSingletonClass α ⊤ μ] :
    @IsProbabilityMeasure β ⊤ (@Measure.map α β ⊤ ⊤ f μ) ∧
      @NullSingletonClass β ⊤ (@Measure.map α β ⊤ ⊤ f μ) := by
  let : MeasurableSpace α := ⊤
  let : MeasurableSpace β := ⊤
  have hfm : Measurable f := fun _ _ ↦ MeasurableSet.of_discrete
  refine ⟨⟨by
    rw [Measure.map_apply hfm (MeasurableSet.of_discrete : MeasurableSet Set.univ),
      Set.preimage_univ, measure_univ]⟩, ⟨fun y ↦ ?_⟩⟩
  rw [Measure.map_apply hfm (MeasurableSet.of_discrete : MeasurableSet {y})]
  have hsub : (f ⁻¹' {y}).Subsingleton := fun a ha b hb ↦
    hf ((Set.mem_singleton_iff.mp ha).trans (Set.mem_singleton_iff.mp hb).symm)
  exact hsub.measure_zero μ

/-! ### Part 1: Real-valued measurable cardinals and Ulam-nonmeasurable types -/

namespace PaperLib.Cardinal

open _root_.Cardinal

/-- A cardinal $\kappa$ is *real-valued measurable* if the discrete measurable space
$(\kappa, \mathcal{P}(\kappa))$ carries a probability measure vanishing on all singletons. -/
def IsRealValuedMeasurable (κ : Cardinal.{u}) : Prop :=
  ∃ μ : @MeasureTheory.Measure κ.ord.ToType ⊤,
    @MeasureTheory.IsProbabilityMeasure κ.ord.ToType ⊤ μ ∧
      @MeasureTheory.NullSingletonClass κ.ord.ToType ⊤ μ

/-- Definitional unfolding of `PaperLib.Cardinal.IsRealValuedMeasurable`. -/
theorem isRealValuedMeasurable_def (κ : Cardinal.{u}) :
    IsRealValuedMeasurable κ =
      (∃ μ : @MeasureTheory.Measure κ.ord.ToType ⊤,
        @MeasureTheory.IsProbabilityMeasure κ.ord.ToType ⊤ μ ∧
          @MeasureTheory.NullSingletonClass κ.ord.ToType ⊤ μ) := by rfl

@[grind =]
theorem isRealValuedMeasurable_iff {κ : Cardinal.{u}} :
    IsRealValuedMeasurable κ ↔
      ∃ μ : @MeasureTheory.Measure κ.ord.ToType ⊤,
        @MeasureTheory.IsProbabilityMeasure κ.ord.ToType ⊤ μ ∧
          @MeasureTheory.NullSingletonClass κ.ord.ToType ⊤ μ := by rfl

/-- Every two-valued measurable cardinal is real-valued measurable. -/
theorem IsTwoValuedMeasurable.isRealValuedMeasurable {κ : Cardinal.{u}}
    (hκ : κ.IsTwoValuedMeasurable) : IsRealValuedMeasurable κ := by
  obtain ⟨μ, _, hprob, hnull⟩ := isTwoValuedMeasurable_iff.mp hκ
  exact isRealValuedMeasurable_iff.mpr ⟨μ, hprob, hnull⟩

/-- Every measurable cardinal (`Cardinal.IsMeasurable`) is real-valued measurable. -/
theorem IsMeasurable.isRealValuedMeasurable {κ : Cardinal.{u}} (hκ : κ.IsMeasurable) :
    IsRealValuedMeasurable κ :=
  IsTwoValuedMeasurable.isRealValuedMeasurable
    ((isTwoValuedMeasurable_iff_exists_le_isMeasurable κ).mpr ⟨κ, le_rfl, hκ⟩)

/-- Upward monotonicity of real-valued measurability: if $\kappa \le \nu$ and $\kappa$ is
real-valued measurable, then $\nu$ is real-valued measurable. -/
theorem IsRealValuedMeasurable.mono {κ ν : Cardinal.{u}} (h : κ ≤ ν)
    (hκ : IsRealValuedMeasurable κ) : IsRealValuedMeasurable ν := by
  obtain ⟨μ, hprob, hnull⟩ := isRealValuedMeasurable_iff.mp hκ
  obtain ⟨f⟩ := (_root_.Cardinal.le_def _ _).mp (by simpa [mk_ord_toType] using h :
    #κ.ord.ToType ≤ #ν.ord.ToType)
  exact isRealValuedMeasurable_iff.mpr
    ⟨@Measure.map _ _ ⊤ ⊤ f μ, map_top_prob_null_of_injective f.injective μ⟩

/-- Universe-lift invariance of `PaperLib.Cardinal.IsRealValuedMeasurable`. -/
theorem isRealValuedMeasurable_lift_iff {κ : Cardinal.{u}} :
    IsRealValuedMeasurable (_root_.Cardinal.lift.{v, u} κ) ↔ IsRealValuedMeasurable κ := by
  obtain ⟨e⟩ := _root_.Cardinal.eq.mp (by
    rw [mk_uLift, mk_ord_toType, mk_ord_toType] :
    #(ULift.{v} κ.ord.ToType) = #((_root_.Cardinal.lift.{v, u} κ).ord.ToType))
  let e' : κ.ord.ToType ≃ (_root_.Cardinal.lift.{v, u} κ).ord.ToType := Equiv.ulift.symm.trans e
  rw [isRealValuedMeasurable_iff, isRealValuedMeasurable_iff]
  constructor
  · rintro ⟨μ, hprob, hnull⟩
    exact ⟨@Measure.map _ _ ⊤ ⊤ e'.symm μ, map_top_prob_null_of_injective e'.symm.injective μ⟩
  · rintro ⟨μ, hprob, hnull⟩
    exact ⟨@Measure.map _ _ ⊤ ⊤ e' μ, map_top_prob_null_of_injective e'.injective μ⟩

/-- **Banach–Kuratowski–Ulam theorem on cardinals**: no cardinal $\kappa \le \aleph_1$ is
real-valued measurable. -/
theorem not_isRealValuedMeasurable_of_le_aleph_one {κ : Cardinal.{u}} (h : κ ≤ ℵ₁) :
    ¬ IsRealValuedMeasurable κ := by
  rw [isRealValuedMeasurable_iff]
  rintro ⟨μ, hprob, hnull⟩
  have hcard : #κ.ord.ToType ≤ ℵ₁ := by rwa [mk_ord_toType]
  exact Measure.not_exists_isProbabilityMeasure_top_of_card_le_aleph_one hcard
    ⟨μ, hprob, @MeasureTheory.measure_singleton _ ⊤ μ hnull⟩

/-- Zero is not real-valued measurable. -/
theorem not_isRealValuedMeasurable_zero : ¬ IsRealValuedMeasurable (0 : Cardinal.{u}) :=
  not_isRealValuedMeasurable_of_le_aleph_one zero_le

/-- $\aleph_0$ is not real-valued measurable. -/
theorem not_isRealValuedMeasurable_aleph0 : ¬ IsRealValuedMeasurable (ℵ₀ : Cardinal.{u}) :=
  not_isRealValuedMeasurable_of_le_aleph_one aleph0_lt_aleph_one.le

/-- $\aleph_1$ is not real-valued measurable. -/
theorem not_isRealValuedMeasurable_aleph_one : ¬ IsRealValuedMeasurable (ℵ₁ : Cardinal.{u}) :=
  not_isRealValuedMeasurable_of_le_aleph_one le_rfl

/-- Under the Continuum Hypothesis, the continuum $\mathfrak{c}$ is not real-valued measurable. -/
theorem ContinuumHypothesis.not_isRealValuedMeasurable_continuum (hch : ContinuumHypothesis) :
    ¬ IsRealValuedMeasurable (_root_.Cardinal.continuum : Cardinal.{u}) := by
  rw [(continuumHypothesis_iff_continuum_eq_aleph_one.{u}).mp hch]
  exact not_isRealValuedMeasurable_aleph_one

end PaperLib.Cardinal

namespace PaperLib.MeasureTheory

open _root_.MeasureTheory

/-- A type `X` is *Ulam-nonmeasurable* if every finite countably additive measure on `(X, ⊤)`
vanishing on all singletons is identically zero. -/
def IsUlamNonmeasurable (X : Type u) : Prop :=
  ∀ (μ : @Measure X ⊤), @IsFiniteMeasure X ⊤ μ → (∀ x : X, μ {x} = 0) → μ = 0

/-- Definitional unfolding of `PaperLib.MeasureTheory.IsUlamNonmeasurable`. -/
theorem isUlamNonmeasurable_def (X : Type u) :
    IsUlamNonmeasurable X =
      (∀ (μ : @Measure X ⊤), @IsFiniteMeasure X ⊤ μ → (∀ x : X, μ {x} = 0) → μ = 0) := by rfl

@[grind =]
theorem isUlamNonmeasurable_iff {X : Type u} :
    IsUlamNonmeasurable X ↔
      ∀ (μ : @Measure X ⊤), @IsFiniteMeasure X ⊤ μ → (∀ x : X, μ {x} = 0) → μ = 0 := by rfl

/-- Equivalence between Ulam nonmeasurability of a carrier `X` and non-real-valued measurability
of its cardinality `#X`. -/
theorem isUlamNonmeasurable_iff_not_isRealValuedMeasurable (X : Type u) :
    IsUlamNonmeasurable X ↔ ¬ Cardinal.IsRealValuedMeasurable (#X) := by
  obtain ⟨e⟩ := _root_.Cardinal.eq.mp (_root_.Cardinal.mk_ord_toType #X)
  rw [isUlamNonmeasurable_iff, Cardinal.isRealValuedMeasurable_iff]
  constructor
  · rintro hX ⟨μ, hprob, hnull⟩
    let ν : @Measure X ⊤ := @Measure.map (#X).ord.ToType X ⊤ ⊤ e μ
    obtain ⟨hν_prob, hν_null⟩ := map_top_prob_null_of_injective e.injective μ
    let : MeasurableSpace X := ⊤
    have hν0 : ν = 0 := hX ν inferInstance (@measure_singleton _ ⊤ ν hν_null)
    have h1 : ν Set.univ = 1 := @measure_univ _ ⊤ ν hν_prob
    rw [hν0] at h1
    exact zero_ne_one h1
  · intro hnot μ hfin hsingle
    let : MeasurableSpace X := ⊤
    by_contra hμ
    have hpos : μ Set.univ ≠ 0 := Measure.measure_univ_ne_zero.mpr hμ
    have htop : μ Set.univ ≠ ⊤ := measure_ne_top μ Set.univ
    let ρ : Measure X := (μ Set.univ)⁻¹ • μ
    have hρ_prob : IsProbabilityMeasure ρ :=
      ⟨by simp [ρ, smul_apply, ENNReal.inv_mul_cancel hpos htop]⟩
    have hρ_null : NullSingletonClass ρ := ⟨fun x ↦ by simp [ρ, hsingle x]⟩
    exact hnot ⟨@Measure.map X (#X).ord.ToType ⊤ ⊤ e.symm ρ,
      map_top_prob_null_of_injective e.symm.injective ρ⟩

/-- Downward cardinality permanence of `PaperLib.MeasureTheory.IsUlamNonmeasurable`. -/
theorem IsUlamNonmeasurable.of_card_le {X Y : Type u} (h : #X ≤ #Y)
    (hY : IsUlamNonmeasurable Y) : IsUlamNonmeasurable X := by
  rw [isUlamNonmeasurable_iff_not_isRealValuedMeasurable] at hY ⊢
  exact fun hX ↦ hY (hX.mono h)

/-- Pulling back along an injection preserves `PaperLib.MeasureTheory.IsUlamNonmeasurable`. -/
theorem IsUlamNonmeasurable.of_injective {X Y : Type u} {f : X → Y}
    (hf : Function.Injective f) (hY : IsUlamNonmeasurable Y) : IsUlamNonmeasurable X :=
  hY.of_card_le (_root_.Cardinal.mk_le_of_injective hf)

/-- Bijective invariance of `PaperLib.MeasureTheory.IsUlamNonmeasurable`. -/
theorem IsUlamNonmeasurable.equiv_iff {X Y : Type u} (e : X ≃ Y) :
    IsUlamNonmeasurable X ↔ IsUlamNonmeasurable Y :=
  ⟨fun hX ↦ hX.of_injective e.symm.injective, fun hY ↦ hY.of_injective e.injective⟩

/-- Any subtype `S : Set X` of an Ulam-nonmeasurable type is Ulam-nonmeasurable. -/
theorem IsUlamNonmeasurable.subtype {X : Type u} (hX : IsUlamNonmeasurable X) (S : Set X) :
    IsUlamNonmeasurable S :=
  hX.of_injective Subtype.coe_injective

/-- Universe-lift invariance of `PaperLib.MeasureTheory.IsUlamNonmeasurable`. -/
theorem isUlamNonmeasurable_ulift_iff (X : Type u) :
    IsUlamNonmeasurable (ULift.{v} X) ↔ IsUlamNonmeasurable X := by
  rw [isUlamNonmeasurable_iff_not_isRealValuedMeasurable,
    isUlamNonmeasurable_iff_not_isRealValuedMeasurable, _root_.Cardinal.mk_uLift,
    Cardinal.isRealValuedMeasurable_lift_iff]

/-- Every carrier of cardinality at most `ℵ₁` is Ulam-nonmeasurable. -/
theorem isUlamNonmeasurable_of_card_le_aleph_one {X : Type u} (h : #X ≤ ℵ₁) :
    IsUlamNonmeasurable X :=
  (isUlamNonmeasurable_iff_not_isRealValuedMeasurable X).mpr
    (Cardinal.not_isRealValuedMeasurable_of_le_aleph_one h)

/-- Every countable carrier is Ulam-nonmeasurable. -/
theorem isUlamNonmeasurable_of_countable (X : Type u) [Countable X] :
    IsUlamNonmeasurable X :=
  isUlamNonmeasurable_of_card_le_aleph_one
    (_root_.Cardinal.mk_le_aleph0.trans _root_.Cardinal.aleph0_lt_aleph_one.le)

/-- Under the Continuum Hypothesis, every carrier of cardinality at most `𝔠` is
Ulam-nonmeasurable. -/
theorem isUlamNonmeasurable_of_card_le_continuum_of_CH {X : Type u}
    (hch : _root_.Cardinal.ContinuumHypothesis) (h : #X ≤ _root_.Cardinal.continuum) :
    IsUlamNonmeasurable X :=
  isUlamNonmeasurable_of_card_le_aleph_one
    (h.trans_eq ((_root_.Cardinal.continuumHypothesis_iff_continuum_eq_aleph_one.{u}).mp hch))

/-- `ℕ` is Ulam-nonmeasurable. -/
theorem isUlamNonmeasurable_nat : IsUlamNonmeasurable ℕ :=
  isUlamNonmeasurable_of_countable ℕ

/-- `ℤ` is Ulam-nonmeasurable. -/
theorem isUlamNonmeasurable_int : IsUlamNonmeasurable ℤ :=
  isUlamNonmeasurable_of_countable ℤ

/-- `ℚ` is Ulam-nonmeasurable. -/
theorem isUlamNonmeasurable_rat : IsUlamNonmeasurable ℚ :=
  isUlamNonmeasurable_of_countable ℚ

/-- Under the Continuum Hypothesis, `ℝ` is Ulam-nonmeasurable. -/
theorem isUlamNonmeasurable_real_of_CH (hch : _root_.Cardinal.ContinuumHypothesis) :
    IsUlamNonmeasurable ℝ :=
  isUlamNonmeasurable_of_card_le_continuum_of_CH hch _root_.Cardinal.mk_real.le

/-- Under the Continuum Hypothesis, `Set.Icc (0 : ℝ) 1` is Ulam-nonmeasurable. -/
theorem isUlamNonmeasurable_Icc_zero_one_of_CH (hch : _root_.Cardinal.ContinuumHypothesis) :
    IsUlamNonmeasurable (Set.Icc (0 : ℝ) 1) :=
  (isUlamNonmeasurable_real_of_CH hch).subtype (Set.Icc (0 : ℝ) 1)

end PaperLib.MeasureTheory

private lemma measure_subset_eq_zero_of_not_isRealValuedMeasurable {α : Type u}
    (μ : @Measure α ⊤) [@IsFiniteMeasure α ⊤ μ] (hnull : @NullSingletonClass α ⊤ μ)
    {S : Set α} (hS : ¬ PaperLib.Cardinal.IsRealValuedMeasurable (#S)) : μ S = 0 := by
  classical
  let : MeasurableSpace α := ⊤
  let : MeasurableSpace S := ⊤
  rcases S.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact measure_empty
  · let g : α → S := fun x ↦ if hx : x ∈ S then ⟨x, hx⟩ else ⟨x₀, hx₀⟩
    have hg : Measurable g := fun _ _ ↦ MeasurableSet.of_discrete
    let ν : Measure S := Measure.map g (μ.restrict S)
    have hν_fin : IsFiniteMeasure ν := ⟨by
      rw [Measure.map_apply hg (MeasurableSet.of_discrete : MeasurableSet Set.univ),
        Set.preimage_univ]
      exact measure_lt_top _ _⟩
    have hν_single : ∀ y : S, ν {y} = 0 := fun y ↦ by
      rw [Measure.map_apply hg (MeasurableSet.of_discrete : MeasurableSet {y}),
        Measure.restrict_apply' (MeasurableSet.of_discrete : MeasurableSet S)]
      have hsub : g ⁻¹' {y} ∩ S ⊆ {y.val} := by
        intro x ⟨hxg, hxS⟩
        have hgx : g x = ⟨x, hxS⟩ := dite_eq_left hxS
        have hxy : (⟨x, hxS⟩ : S) = y := hgx.symm.trans hxg
        exact Set.mem_singleton_iff.mpr (congrArg Subtype.val hxy)
      exact measure_mono_null hsub (@measure_singleton _ ⊤ μ hnull y.val)
    have hν0 : ν = 0 :=
      ((PaperLib.MeasureTheory.isUlamNonmeasurable_iff_not_isRealValuedMeasurable S).mpr hS)
        ν hν_fin hν_single
    have huniv : ν Set.univ = 0 := by simp [hν0]
    rwa [Measure.map_apply hg (MeasurableSet.of_discrete : MeasurableSet Set.univ),
      Set.preimage_univ, Measure.restrict_apply_univ] at huniv

/-! ### Part 2: Ulam's full theorem (1930) in ZFC and Ulam's dichotomy -/

namespace PaperLib.Cardinal

open _root_.Cardinal

/-- **Ulam's successor-cardinal theorem**: if $\kappa$ is not real-valued measurable, then
$\kappa^+ = \mathrm{Order.succ}\ \kappa$ is not real-valued measurable either. -/
theorem not_isRealValuedMeasurable_succ {κ : Cardinal.{u}}
    (hκ : ¬ IsRealValuedMeasurable κ) :
    ¬ IsRealValuedMeasurable (Order.succ κ) := by
  classical
  by_cases hκ_lt : κ < ℵ₀
  · exact not_isRealValuedMeasurable_of_le_aleph_one
      (Order.succ_le_of_lt (hκ_lt.trans aleph0_lt_aleph_one))
  · have hκ_inf : ℵ₀ ≤ κ := not_lt.mp hκ_lt
    rintro hsucc
    obtain ⟨μ, hprob, hnull⟩ := isRealValuedMeasurable_iff.mp hsucc
    let α := (Order.succ κ).ord.ToType
    let β := κ.ord.ToType
    let : MeasurableSpace α := ⊤
    let : MeasurableSpace β := ⊤
    have hIio_le : ∀ γ : α, #(Set.Iio γ) ≤ κ := fun γ ↦ by
      have hlt : #(Set.Iio γ) < Order.succ κ := by
        have h := _root_.Cardinal.mk_Iio_lt γ (by rw [mk_ord_toType, Ordinal.type_toType])
        rwa [mk_ord_toType] at h
      exact Order.lt_succ_iff.mp hlt
    have hex_f : ∀ γ : α, Nonempty (↥(Set.Iio γ) ↪ β) := fun γ ↦
      (_root_.Cardinal.le_def _ _).mp (by simpa [β, mk_ord_toType] using hIio_le γ)
    let f : ∀ γ : α, ↥(Set.Iio γ) → β := fun γ x ↦ (hex_f γ).some x
    have hf_inj : ∀ γ : α, Function.Injective (f γ) := fun γ ↦ (hex_f γ).some.injective
    let A : β → α → Set α := fun ξ η ↦ {γ : α | ∃ h : η < γ, f γ ⟨η, h⟩ = ξ}
    have hrow : ∀ ξ : β, Pairwise fun η₁ η₂ ↦ Disjoint (A ξ η₁) (A ξ η₂) := by
      intro ξ η₁ η₂ hne
      rw [Set.disjoint_left]
      rintro γ ⟨h₁, heq₁⟩ ⟨h₂, heq₂⟩
      exact hne (congrArg Subtype.val (hf_inj γ (heq₁.trans heq₂.symm)))
    have hcnt : ∀ ξ : β, {η : α | 0 < μ (A ξ η)}.Countable := fun ξ ↦
      Measure.countable_meas_pos_of_disjoint_iUnion (fun _ ↦ MeasurableSet.of_discrete) (hrow ξ)
    let S : Set α := ⋃ ξ : β, {η : α | 0 < μ (A ξ η)}
    have hS_le : #S ≤ κ := by
      have h1 : #S ≤ _root_.Cardinal.sum fun ξ : β ↦ #{η : α | 0 < μ (A ξ η)} :=
        _root_.Cardinal.mk_iUnion_le_sum_mk
      have h2 : (_root_.Cardinal.sum fun ξ : β ↦ #{η : α | 0 < μ (A ξ η)}) ≤
          _root_.Cardinal.sum fun _ : β ↦ κ :=
        _root_.Cardinal.sum_le_sum _ _ fun ξ ↦
          (_root_.Cardinal.le_aleph0_iff_set_countable.mpr (hcnt ξ)).trans hκ_inf
      have h3 : (_root_.Cardinal.sum fun _ : β ↦ κ) = κ := by
        rw [_root_.Cardinal.sum_const', mk_ord_toType, _root_.Cardinal.mul_eq_self hκ_inf]
      exact h1.trans (h2.trans_eq h3)
    have hS_ne_univ : S ≠ Set.univ := fun heq ↦ by
      have hle : Order.succ κ ≤ κ := by
        calc
          Order.succ κ = #α := (mk_ord_toType (Order.succ κ)).symm
          _ = #(Set.univ : Set α) := _root_.Cardinal.mk_univ.symm
          _ = #S := by rw [heq]
          _ ≤ κ := hS_le
      exact (Order.lt_succ κ).not_ge hle
    obtain ⟨η₀, hη₀⟩ := (Set.ne_univ_iff_exists_notMem S).mp hS_ne_univ
    have hμA0 : ∀ ξ : β, μ (A ξ η₀) = 0 := fun ξ ↦ by
      by_contra hne
      exact hη₀ (Set.mem_iUnion.mpr ⟨ξ, pos_iff_ne_zero.mpr hne⟩)
    have hβ_ne : Nonempty β := by
      rw [← _root_.Cardinal.mk_ne_zero_iff, mk_ord_toType]
      exact (aleph0_pos.trans_le hκ_inf).ne'
    let g : α → β := fun γ ↦ if h : η₀ < γ then f γ ⟨η₀, h⟩ else Classical.arbitrary β
    have hg : Measurable g := fun _ _ ↦ MeasurableSet.of_discrete
    let U : Set α := {γ : α | η₀ < γ}
    let ν : Measure β := Measure.map g (μ.restrict U)
    have hν_fin : IsFiniteMeasure ν := ⟨by
      rw [Measure.map_apply hg (MeasurableSet.of_discrete : MeasurableSet Set.univ),
        Set.preimage_univ]
      exact measure_lt_top _ _⟩
    have hν_single : ∀ ξ : β, ν {ξ} = 0 := fun ξ ↦ by
      rw [Measure.map_apply hg (MeasurableSet.of_discrete : MeasurableSet {ξ}),
        Measure.restrict_apply' (MeasurableSet.of_discrete : MeasurableSet U)]
      have heq : g ⁻¹' {ξ} ∩ U = A ξ η₀ := by
        ext γ
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, U, A,
          Set.mem_ofPred_eq, g]
        constructor
        · rintro ⟨hξ, hlt⟩
          rw [dite_eq_left hlt] at hξ
          exact ⟨hlt, hξ⟩
        · rintro ⟨hlt, hξ⟩
          exact ⟨by rw [dite_eq_left hlt]; exact hξ, hlt⟩
      rw [heq, hμA0 ξ]
    have hν0 : ν = 0 :=
      ((PaperLib.MeasureTheory.isUlamNonmeasurable_iff_not_isRealValuedMeasurable β).mpr
        (by rwa [mk_ord_toType])) ν hν_fin hν_single
    have hμU0 : μ U = 0 := by
      have hu : ν Set.univ = 0 := by simp [hν0]
      rwa [Measure.map_apply hg (MeasurableSet.of_discrete : MeasurableSet Set.univ),
        Set.preimage_univ, Measure.restrict_apply_univ] at hu
    have hIic_le : #(Set.Iic η₀) ≤ κ := by
      have heq : Set.Iic η₀ = insert η₀ (Set.Iio η₀) := by
        ext γ; simp [le_iff_eq_or_lt, eq_comm]
      rw [heq]
      refine _root_.Cardinal.mk_insert_le.trans ?_
      have h1 : (1 : Cardinal.{u}) ≤ κ := one_lt_aleph0.le.trans hκ_inf
      calc
        #(Set.Iio η₀) + 1 ≤ κ + κ := add_le_add (hIio_le η₀) h1
        _ = κ := _root_.Cardinal.add_eq_self hκ_inf
    have hIic_not : ¬ IsRealValuedMeasurable (#↥(Set.Iic η₀)) := fun hm ↦ hκ (hm.mono hIic_le)
    have hμIic0 : μ (Set.Iic η₀) = 0 :=
      measure_subset_eq_zero_of_not_isRealValuedMeasurable μ hnull hIic_not
    have hcov : U ∪ Set.Iic η₀ = Set.univ := by
      ext γ
      simp only [Set.mem_union, U, Set.mem_ofPred_eq, Set.mem_Iic, Set.mem_univ, iff_true]
      exact lt_or_ge η₀ γ
    have h1 : μ Set.univ = 1 := measure_univ
    rw [← hcov] at h1
    have h0 : μ (U ∪ Set.Iic η₀) = 0 := measure_union_null hμU0 hμIic0
    exact one_ne_zero (h1.symm.trans h0)

/-- For every natural number `n : ℕ`, `ℵ_n` is not real-valued measurable in ZFC. -/
theorem not_isRealValuedMeasurable_aleph_nat (n : ℕ) :
    ¬ IsRealValuedMeasurable (_root_.Cardinal.aleph n : Cardinal.{u}) := by
  induction n with
  | zero =>
    simpa [_root_.Cardinal.aleph_zero] using not_isRealValuedMeasurable_aleph0
  | succ n ih =>
    rw [Nat.cast_add_one, ← _root_.Cardinal.succ_aleph]
    exact not_isRealValuedMeasurable_succ ih

/-- **Ulam's singular-cardinal preservation theorem**: if $\aleph_0 < \kappa$, $\kappa$ is
singular (`¬ κ.IsRegular`), and no cardinal strictly below $\kappa$ is real-valued measurable,
then $\kappa$ is not real-valued measurable. -/
theorem not_isRealValuedMeasurable_of_not_isRegular {κ : Cardinal.{u}}
    (hω : ℵ₀ < κ) (hreg : ¬ κ.IsRegular)
    (hlt : ∀ μ < κ, ¬ IsRealValuedMeasurable μ) :
    ¬ IsRealValuedMeasurable κ := by
  rintro hκ
  have hsing : κ.IsSingular := IsSingular.of_not_isRegular hω.le hreg
  have hcof : κ.ord.cof < κ := hsing.cof_ord_lt
  obtain ⟨μ, hprob, hnull⟩ := isRealValuedMeasurable_iff.mp hκ
  let α := κ.ord.ToType
  let : MeasurableSpace α := ⊤
  obtain ⟨C, hC_cof, hC_card⟩ := Order.exists_cof_eq α
  have hC_lt : #C < κ := by rwa [hC_card, ← Ordinal.cof_type, Ordinal.type_toType]
  let φ : α → C := fun x ↦
    WellFounded.min wellFounded_lt {c : C | x ≤ c.val}
      (let ⟨c, hcC, hxc⟩ := hC_cof x; ⟨⟨c, hcC⟩, hxc⟩)
  have hφ_le : ∀ x : α, x ≤ (φ x).val := fun x ↦
    WellFounded.min_mem wellFounded_lt {c : C | x ≤ c.val} _
  have hIic_lt : ∀ a : α, #(Set.Iic a) < κ := fun a ↦ by
    rw [show Set.Iic a = insert a (Set.Iio a) by ext x; simp [le_iff_eq_or_lt, eq_comm]]
    exact mk_insert_le.trans_lt (add_lt_of_lt hω.le
      ((mk_Iio_lt a (by rw [mk_ord_toType, Ordinal.type_toType])).trans_eq (mk_ord_toType κ))
      (one_lt_aleph0.trans hω))
  have hfib_zero : ∀ c : C, μ (φ ⁻¹' {c}) = 0 := fun c ↦ by
    have hsub : φ ⁻¹' {c} ⊆ Set.Iic c.val := fun x hx ↦ by
      have hxc : φ x = c := hx
      exact hxc ▸ hφ_le x
    have hcard_lt : #↥(φ ⁻¹' {c}) < κ :=
      (_root_.Cardinal.mk_le_mk_of_subset hsub).trans_lt (hIic_lt c.val)
    exact measure_subset_eq_zero_of_not_isRealValuedMeasurable μ hnull (hlt _ hcard_lt)
  let : MeasurableSpace C := ⊤
  have hφm : Measurable φ := fun _ _ ↦ MeasurableSet.of_discrete
  let ν : Measure C := Measure.map φ μ
  have hν_fin : IsFiniteMeasure ν := ⟨by
    rw [Measure.map_apply hφm (MeasurableSet.of_discrete : MeasurableSet Set.univ),
      Set.preimage_univ]
    exact measure_lt_top _ _⟩
  have hν_single : ∀ c : C, ν {c} = 0 := fun c ↦ by
    rw [Measure.map_apply hφm (MeasurableSet.of_discrete : MeasurableSet {c})]
    exact hfib_zero c
  have hν0 : ν = 0 :=
    ((PaperLib.MeasureTheory.isUlamNonmeasurable_iff_not_isRealValuedMeasurable C).mpr
      (hlt (#C) hC_lt)) ν hν_fin hν_single
  have h1 : ν Set.univ = 1 := by
    rw [Measure.map_apply hφm (MeasurableSet.of_discrete : MeasurableSet Set.univ),
      Set.preimage_univ, measure_univ]
  rw [hν0] at h1
  exact zero_ne_one h1

/-- Singular-cardinal form of `PaperLib.Cardinal.not_isRealValuedMeasurable_of_not_isRegular`. -/
theorem IsSingular.not_isRealValuedMeasurable {κ : Cardinal.{u}} (hκ : κ.IsSingular)
    (hlt : ∀ μ < κ, ¬ IsRealValuedMeasurable μ) :
    ¬ IsRealValuedMeasurable κ :=
  not_isRealValuedMeasurable_of_not_isRegular
    ((aleph_zero ▸ aleph_lt_aleph.mpr Ordinal.omega0_pos).trans_le hκ.aleph_omega0_le)
    hκ.not_isRegular hlt

/-- **Weak inaccessibility of the least real-valued measurable cardinal**: if any real-valued
measurable cardinal exists in `Cardinal.{u}`, then the least one
`κ₀ = sInf {κ | IsRealValuedMeasurable κ}` is itself real-valued measurable, satisfies `ℵ₀ < κ₀`,
is regular, is a limit cardinal (`Order.IsSuccLimit κ₀`), and hence is weakly inaccessible. -/
theorem least_isRealValuedMeasurable_isWeaklyInaccessible
    (h : ∃ κ : Cardinal.{u}, IsRealValuedMeasurable κ) :
    let κ₀ : Cardinal.{u} := sInf {κ : Cardinal.{u} | IsRealValuedMeasurable κ}
    IsRealValuedMeasurable κ₀ ∧ ℵ₀ < κ₀ ∧ κ₀.IsRegular ∧ Order.IsSuccLimit κ₀ ∧
      κ₀.IsWeaklyInaccessible := by
  intro κ₀
  have hκ₀ : IsRealValuedMeasurable κ₀ :=
    csInf_mem (show {κ : Cardinal.{u} | IsRealValuedMeasurable κ}.Nonempty from h)
  have hmin : ∀ μ < κ₀, ¬ IsRealValuedMeasurable μ := fun μ hμ hmem ↦
    (csInf_le (OrderBot.bddBelow _) hmem).not_gt hμ
  have hω : ℵ₀ < κ₀ := by
    by_contra! hle
    exact not_isRealValuedMeasurable_of_le_aleph_one (hle.trans aleph0_lt_aleph_one.le) hκ₀
  have hreg : κ₀.IsRegular := by
    by_contra hnot
    exact not_isRealValuedMeasurable_of_not_isRegular hω hnot hmin hκ₀
  have hlim : Order.IsSuccLimit κ₀ := by
    rw [_root_.Cardinal.isSuccLimit_iff, Order.isSuccPrelimit_iff_succ_ne]
    refine ⟨(aleph0_pos.trans hω).ne', fun μ hμ ↦ ?_⟩
    exact not_isRealValuedMeasurable_succ (hmin μ (hμ ▸ Order.lt_succ μ)) (hμ.symm ▸ hκ₀)
  exact ⟨hκ₀, hω, hreg, hlim, hω, hreg, hlim⟩

/-- `ℵ_ω` is not real-valued measurable in ZFC. -/
theorem not_isRealValuedMeasurable_aleph_omega0 :
    ¬ IsRealValuedMeasurable (_root_.Cardinal.aleph Ordinal.omega0 : Cardinal.{u}) := by
  refine not_isRealValuedMeasurable_of_not_isRegular
    (aleph_zero ▸ aleph_lt_aleph.mpr Ordinal.omega0_pos)
    isSingular_aleph_omega0.not_isRegular fun μ hμ ↦ ?_
  by_cases hμ_lt : μ < ℵ₀
  · exact not_isRealValuedMeasurable_of_le_aleph_one (hμ_lt.le.trans aleph0_lt_aleph_one.le)
  · obtain ⟨o, rfl⟩ := mem_range_aleph_iff.mpr (not_lt.mp hμ_lt)
    rw [aleph_lt_aleph] at hμ
    obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hμ
    exact not_isRealValuedMeasurable_aleph_nat n

/-- **Ulam's dichotomy theorem**: every real-valued measurable cardinal $\kappa$ is either
two-valued measurable or dominates a real-valued measurable continuum
(`IsRealValuedMeasurable 𝔠`). -/
theorem IsRealValuedMeasurable.isTwoValuedMeasurable_or_continuum {κ : Cardinal.{u}}
    (hκ : IsRealValuedMeasurable κ) :
    κ.IsTwoValuedMeasurable ∨
      IsRealValuedMeasurable (_root_.Cardinal.continuum : Cardinal.{u}) := by
  obtain ⟨μ, hprob, hnull⟩ := isRealValuedMeasurable_iff.mp hκ
  let : MeasurableSpace κ.ord.ToType := ⊤
  by_cases hatom : ∃ E : Set κ.ord.ToType, μ.IsAtom E
  · obtain ⟨E, hEatom⟩ := hatom
    have hEne0 : μ E ≠ 0 := hEatom.pos.ne'
    have hEneTop : μ E ≠ ⊤ := measure_ne_top μ E
    let ν : Measure κ.ord.ToType := (μ E)⁻¹ • μ.restrict E
    have hν_zo : IsZeroOneMeasure ν := ⟨fun B _ ↦ by
      rw [smul_apply, smul_eq_mul,
        Measure.restrict_apply (MeasurableSet.of_discrete : MeasurableSet B)]
      rcases hEatom.measure_eq_zero_or_eq Set.inter_subset_right with h0 | hfull
      · rw [h0, mul_zero]
        exact Or.inl rfl
      · rw [hfull, ENNReal.inv_mul_cancel hEne0 hEneTop]
        exact Or.inr rfl⟩
    have hν_prob : IsProbabilityMeasure ν :=
      ⟨by simp [ν, smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hEne0 hEneTop]⟩
    have hν_null : NullSingletonClass ν := ⟨fun x ↦ by
      simp only [ν, smul_apply, smul_eq_mul]
      have h0 : (μ.restrict E) {x} = 0 :=
        le_antisymm ((Measure.restrict_apply_le E {x}).trans_eq (measure_singleton x)) zero_le
      simp [h0]⟩
    exact Or.inl (isTwoValuedMeasurable_iff.mpr ⟨ν, hν_zo, hν_prob, hν_null⟩)
  · push Not at hatom
    have : IsAtomless μ := isAtomless_iff_forall_not_isAtom.mpr hatom
    obtain ⟨φ, hφ⟩ := IsAtomless.exists_measurePreserving_fairCoin μ
    let ν₀ : @Measure (ℕ → Bool) ⊤ := @Measure.map κ.ord.ToType (ℕ → Bool) ⊤ ⊤ φ μ
    have hφ_top : @Measurable κ.ord.ToType (ℕ → Bool) ⊤ ⊤ φ :=
      fun _ _ ↦ MeasurableSpace.measurableSet_top
    have hν₀_prob : @IsProbabilityMeasure (ℕ → Bool) ⊤ ν₀ := ⟨by
      change (@Measure.map κ.ord.ToType (ℕ → Bool) ⊤ ⊤ φ μ) Set.univ = 1
      rw [Measure.map_apply (mα := ⊤) (mβ := ⊤) hφ_top MeasurableSpace.measurableSet_top,
        Set.preimage_univ, measure_univ]⟩
    have hν₀_null : @NullSingletonClass (ℕ → Bool) ⊤ ν₀ := ⟨fun y ↦ by
      change (@Measure.map κ.ord.ToType (ℕ → Bool) ⊤ ⊤ φ μ) {y} = 0
      rw [Measure.map_apply (mα := ⊤) (mβ := ⊤) hφ_top MeasurableSpace.measurableSet_top,
        ← Measure.map_apply (mα := ⊤) (mβ := inferInstance) hφ.measurable
          (measurableSet_singleton y),
        hφ.map_eq, measure_singleton]⟩
    have hcard0 : #(ℕ → Bool) = _root_.Cardinal.continuum.{0} := by
      simp [two_power_aleph0]
    have hcard :
        #(ULift.{u} (ℕ → Bool)) = #((_root_.Cardinal.continuum : Cardinal.{u}).ord.ToType) := by
      rw [mk_uLift, hcard0, lift_continuum, mk_ord_toType]
    obtain ⟨e⟩ := _root_.Cardinal.eq.mp hcard
    let e' : (ℕ → Bool) ≃ (_root_.Cardinal.continuum : Cardinal.{u}).ord.ToType :=
      Equiv.ulift.symm.trans e
    exact Or.inr (isRealValuedMeasurable_iff.mpr
      ⟨@Measure.map _ _ ⊤ ⊤ e' ν₀, map_top_prob_null_of_injective e'.injective ν₀⟩)

/-- Under the Continuum Hypothesis, a cardinal $\kappa$ is real-valued measurable if and only if
some measurable cardinal $\nu \le \kappa$ exists (`Cardinal.IsMeasurable`). -/
theorem isRealValuedMeasurable_iff_exists_le_isMeasurable_of_CH
    (hch : ContinuumHypothesis) (κ : Cardinal.{u}) :
    IsRealValuedMeasurable κ ↔ ∃ ν ≤ κ, ν.IsMeasurable := by
  refine ⟨fun hκ ↦ ?_, fun ⟨ν, hνκ, hν⟩ ↦ (IsMeasurable.isRealValuedMeasurable hν).mono hνκ⟩
  rcases hκ.isTwoValuedMeasurable_or_continuum with h2 | hc
  · exact (isTwoValuedMeasurable_iff_exists_le_isMeasurable κ).mp h2
  · exact False.elim (ContinuumHypothesis.not_isRealValuedMeasurable_continuum hch hc)

end PaperLib.Cardinal

namespace PaperLib.MeasureTheory

open _root_.MeasureTheory

/-- Every carrier of cardinality at most `ℵ_n` (`n : ℕ`) is Ulam-nonmeasurable in ZFC. -/
theorem isUlamNonmeasurable_of_card_le_aleph_nat (n : ℕ) {X : Type u}
    (h : #X ≤ _root_.Cardinal.aleph n) : IsUlamNonmeasurable X := by
  rw [isUlamNonmeasurable_iff_not_isRealValuedMeasurable]
  exact fun hX ↦ Cardinal.not_isRealValuedMeasurable_aleph_nat n (hX.mono h)

/-- Every carrier of cardinality at most `ℵ_ω` is Ulam-nonmeasurable in ZFC. -/
theorem isUlamNonmeasurable_of_card_le_aleph_omega0 {X : Type u}
    (h : #X ≤ _root_.Cardinal.aleph Ordinal.omega0) : IsUlamNonmeasurable X := by
  rw [isUlamNonmeasurable_iff_not_isRealValuedMeasurable]
  exact fun hX ↦ Cardinal.not_isRealValuedMeasurable_aleph_omega0 (hX.mono h)

/-- Under the Continuum Hypothesis, a type `X` is Ulam-nonmeasurable if and only if no cardinal
$\nu \le |X|$ is measurable (`Cardinal.IsMeasurable`). -/
theorem isUlamNonmeasurable_iff_forall_le_not_isMeasurable_of_CH
    (hch : _root_.Cardinal.ContinuumHypothesis) (X : Type u) :
    IsUlamNonmeasurable X ↔ ∀ ν ≤ #X, ¬ ν.IsMeasurable := by
  rw [isUlamNonmeasurable_iff_not_isRealValuedMeasurable,
    Cardinal.isRealValuedMeasurable_iff_exists_le_isMeasurable_of_CH hch]
  push Not
  rfl

end PaperLib.MeasureTheory

/-! ### Part 3: Atomicity of finite measures on Ulam-nonmeasurable discrete spaces -/

namespace PaperLib.MeasureTheory.Measure

open _root_.MeasureTheory
open _root_.MeasureTheory.Measure

section DiscreteAtomicity

variable {X : Type u} [m : MeasurableSpace X] [DiscreteMeasurableSpace X]

/-- If `X` is Ulam-nonmeasurable and carries the discrete `σ`-algebra, every finite measure `μ`
on `X` vanishing on singletons is identically zero. -/
theorem eq_zero_of_isUlamNonmeasurable (hX : IsUlamNonmeasurable X) (μ : Measure X)
    [IsFiniteMeasure μ] (hsingle : ∀ x : X, μ {x} = 0) : μ = 0 := by
  have hid : @Measurable X X m ⊤ id := fun _ _ ↦ MeasurableSet.of_discrete
  let ν : @Measure X ⊤ := @Measure.map X X m ⊤ id μ
  have hν_eq : ∀ s : Set X, ν s = μ s := fun s ↦ by
    rw [Measure.map_apply (mα := m) (mβ := ⊤) hid MeasurableSpace.measurableSet_top]
    rfl
  have hν_fin : @IsFiniteMeasure X ⊤ ν :=
    ⟨by rw [hν_eq Set.univ]; exact measure_lt_top μ Set.univ⟩
  have hν0 : ν = 0 := hX ν hν_fin (fun x ↦ by rw [hν_eq {x}, hsingle x])
  ext s _
  rw [← hν_eq s, hν0]
  rfl

/-- On an Ulam-nonmeasurable discrete space, the diffuse part `μ.diffusePart` of every finite
measure `μ` vanishes. -/
theorem diffusePart_eq_zero_of_isUlamNonmeasurable (hX : IsUlamNonmeasurable X) (μ : Measure X)
    [IsFiniteMeasure μ] : μ.diffusePart = 0 :=
  eq_zero_of_isUlamNonmeasurable hX μ.diffusePart μ.diffusePart_apply_singleton

/-- On an Ulam-nonmeasurable discrete space, every finite measure `μ` coincides with its atomic
part `μ.atomicPart`. -/
theorem eq_atomicPart_of_isUlamNonmeasurable (hX : IsUlamNonmeasurable X) (μ : Measure X)
    [IsFiniteMeasure μ] : μ = μ.atomicPart := by
  calc
    μ = μ.atomicPart + μ.diffusePart := (μ.atomicPart_add_diffusePart).symm
    _ = μ.atomicPart := by rw [diffusePart_eq_zero_of_isUlamNonmeasurable hX μ, add_zero]

/-- On an Ulam-nonmeasurable discrete space, every finite measure `μ` equals the weighted sum of
Dirac measures over its positive-mass singletons `μ.positiveSingletons`. -/
theorem eq_sum_dirac_of_isUlamNonmeasurable (hX : IsUlamNonmeasurable X) (μ : Measure X)
    [IsFiniteMeasure μ] :
    μ = Measure.sum fun x : μ.positiveSingletons ↦ μ {x.val} • Measure.dirac x.val :=
  (eq_atomicPart_of_isUlamNonmeasurable hX μ).trans μ.atomicPart_eq_sum_dirac

/-- On an Ulam-nonmeasurable discrete space, the `ℝ≥0∞`-valued measure `μ s` of any subset `s`
equals the `tsum` of its positive singleton masses `μ {x.1}` over `x ∈ μ.positiveSingletons` with
`x.1 ∈ s`. -/
theorem tsum_singleton_eq_of_isUlamNonmeasurable (hX : IsUlamNonmeasurable X) (μ : Measure X)
    [IsFiniteMeasure μ] (s : Set X) :
    (∑' x : μ.positiveSingletons,
      @ite ℝ≥0∞ (x.val ∈ s) (Classical.propDecidable _) (μ {x.val}) 0) = μ s := by
  classical
  conv_rhs => rw [eq_sum_dirac_of_isUlamNonmeasurable hX μ]
  rw [Measure.sum_apply _ MeasurableSet.of_discrete]
  refine tsum_congr fun x ↦ ?_
  rw [smul_apply, smul_eq_mul, Measure.dirac_apply' x.val MeasurableSet.of_discrete]
  by_cases hx : x.val ∈ s <;> simp [hx]

/-- On an Ulam-nonmeasurable discrete space, the real-valued measure `μ.real s` is the unconditional
real sum `HasSum` of `μ.real {x.1}` over `x ∈ μ.positiveSingletons` with `x.1 ∈ s`. -/
theorem hasSum_measureReal_of_isUlamNonmeasurable (hX : IsUlamNonmeasurable X) (μ : Measure X)
    [IsFiniteMeasure μ] (s : Set X) :
    HasSum
      (fun x : μ.positiveSingletons ↦
        @ite ℝ (x.val ∈ s) (Classical.propDecidable _) (μ.real {x.val}) 0)
      (μ.real s) := by
  classical
  have htsum :
      (∑' x : μ.positiveSingletons,
        @ite ℝ≥0∞ (x.val ∈ s) (Classical.propDecidable _) (μ {x.val}) 0) = μ s :=
    tsum_singleton_eq_of_isUlamNonmeasurable hX μ s
  have hne :
      (∑' x : μ.positiveSingletons,
        @ite ℝ≥0∞ (x.val ∈ s) (Classical.propDecidable _) (μ {x.val}) 0) ≠ ⊤ := by
    rw [htsum]
    exact measure_ne_top μ s
  have hsum := ENNReal.hasSum_toReal hne
  rw [← ENNReal.tsum_toReal_eq (ne_top_of_tsum_ne_top hne), htsum] at hsum
  refine hsum.congr_fun fun x ↦ ?_
  by_cases hx : x.val ∈ s <;> simp [hx, Measure.real]

/-- **Discrete atomic measure theorem**: on an Ulam-nonmeasurable discrete space, every nonzero
finite measure `μ` is purely atomic on its nonempty countable support `D := μ.positiveSingletons`,
with `μ D = μ Set.univ`, `μ Dᶜ = 0`, `(∑' x : D, μ {x.1}) = μ Set.univ`, and unconditional real
sums `HasSum` for `μ.real Set.univ` and every `μ.real s`. -/
theorem exists_countable_atomic_support_of_isUlamNonmeasurable (hX : IsUlamNonmeasurable X)
    (μ : Measure X) [IsFiniteMeasure μ] (hμ : μ ≠ 0) :
    let D : Set X := μ.positiveSingletons
    D.Nonempty ∧ D.Countable ∧ (∀ x ∈ D, 0 < μ {x}) ∧
      μ D = μ Set.univ ∧ μ Dᶜ = 0 ∧ (∑' x : D, μ {x.val}) = μ Set.univ ∧
      HasSum (fun x : D ↦ μ.real {x.val}) (μ.real Set.univ) ∧
      ∀ s : Set X,
        HasSum
          (fun x : D ↦ @ite ℝ (x.val ∈ s) (Classical.propDecidable _) (μ.real {x.val}) 0)
          (μ.real s) := by
  intro D
  have hD_ne : D.Nonempty := by
    by_contra hnot
    rw [Set.not_nonempty_iff_eq_empty] at hnot
    have hsingle : ∀ x : X, μ {x} = 0 := fun x ↦ by
      by_contra hne
      have hxD : x ∈ D := (μ.mem_positiveSingletons_iff x).mpr hne
      rw [hnot] at hxD
      exact Set.notMem_empty x hxD
    exact hμ (eq_zero_of_isUlamNonmeasurable hX μ hsingle)
  have hD_cnt : D.Countable := μ.countable_positiveSingletons
  have hD_pos : ∀ x ∈ D, 0 < μ {x} := fun x hx ↦
    pos_iff_ne_zero.mpr ((μ.mem_positiveSingletons_iff x).mp hx)
  have hD_univ : μ D = μ Set.univ := by
    conv_rhs =>
      rw [eq_atomicPart_of_isUlamNonmeasurable hX μ, μ.atomicPart_def, Measure.restrict_apply_univ]
  have hDc0 : μ Dᶜ = 0 := by
    rw [eq_atomicPart_of_isUlamNonmeasurable hX μ]
    exact μ.atomicPart_apply_compl
  have htsum_univ : (∑' x : D, μ {x.val}) = μ Set.univ := by
    simpa using tsum_singleton_eq_of_isUlamNonmeasurable hX μ Set.univ
  have hreal_univ : HasSum (fun x : D ↦ μ.real {x.val}) (μ.real Set.univ) := by
    simpa using hasSum_measureReal_of_isUlamNonmeasurable hX μ Set.univ
  exact ⟨hD_ne, hD_cnt, hD_pos, hD_univ, hDc0, htsum_univ, hreal_univ,
    hasSum_measureReal_of_isUlamNonmeasurable hX μ⟩

/-- Every probability measure on an Ulam-nonmeasurable discrete space admits a countable Dirac
probability representation `_root_.MeasureTheory.Measure.IsCountableDiracProbRep`. -/
theorem exists_isCountableDiracProbRep_of_isUlamNonmeasurable (hX : IsUlamNonmeasurable X)
    (μ : Measure X) [IsProbabilityMeasure μ] :
    ∃ (ω : ℕ → X) (w : ℕ → ℝ≥0), μ.IsCountableDiracProbRep ω w :=
  exists_isCountableDiracProbRep_of_diffusePart_eq_zero
    (diffusePart_eq_zero_of_isUlamNonmeasurable hX μ)

end DiscreteAtomicity

section SharpnessAndWitnesses

/-- **Borel sharpness on `[0, 1]`**: on `Set.Icc (0 : ℝ) 1` equipped with its Borel `σ`-algebra,
Lebesgue measure `Measure.comap Subtype.val volume` is a nonzero probability measure vanishing on
all singletons, so its atomic part vanishes and `[DiscreteMeasurableSpace]` cannot be weakened to
`BorelSpace`. -/
theorem borel_sharpness_Icc_zero_one :
    let ν : Measure (Set.Icc (0 : ℝ) 1) := Measure.comap Subtype.val volume
    IsProbabilityMeasure ν ∧ ν ≠ 0 ∧ (∀ x : Set.Icc (0 : ℝ) 1, ν {x} = 0) ∧
      ν.atomicPart = 0 ∧ ν.diffusePart = ν := by
  intro ν
  have hm : MeasurableEmbedding (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) :=
    MeasurableEmbedding.subtypeVal measurableSet_Icc
  have hprob : IsProbabilityMeasure ν :=
    ⟨by rw [hm.comap_apply, Subtype.coe_image_univ, Real.volume_Icc]; norm_num⟩
  have hne : ν ≠ 0 := IsProbabilityMeasure.ne_zero ν
  have hsingle : ∀ x : Set.Icc (0 : ℝ) 1, ν {x} = 0 := fun x ↦ by
    rw [hm.comap_apply, Set.image_singleton, measure_singleton]
  have hpos : ν.positiveSingletons = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦
    (ν.mem_positiveSingletons_iff x).mp hx (hsingle x)
  have hatom : ν.atomicPart = 0 := by
    rw [ν.atomicPart_def, hpos, Measure.restrict_empty]
  have hdiff : ν.diffusePart = ν := by
    rw [ν.diffusePart_def, hpos, Set.compl_empty, Measure.restrict_univ]
  exact ⟨hprob, hne, hsingle, hatom, hdiff⟩

/-- **Borel sharpness on `ℝ` under CH**: under `ContinuumHypothesis`, `ℝ` is Ulam-nonmeasurable
(`PaperLib.MeasureTheory.isUlamNonmeasurable_real_of_CH`), while
`(volume : Measure ℝ).restrict [0, 1]` on the Borel `σ`-algebra is a probability measure vanishing
on singletons with no countable Dirac representation
(bridging `Measure.borel_sharpness_volume_restrict_Icc_zero_one`). -/
theorem borel_sharpness_real_of_CH (hch : _root_.Cardinal.ContinuumHypothesis) :
    IsUlamNonmeasurable ℝ ∧
      IsProbabilityMeasure ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)) ∧
      (∀ x : ℝ, (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1) {x} = 0) ∧
      ¬ ∃ (ω : ℕ → ℝ) (w : ℕ → ℝ≥0),
        ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)).IsCountableDiracProbRep ω w :=
  ⟨isUlamNonmeasurable_real_of_CH hch, borel_sharpness_volume_restrict_Icc_zero_one⟩

/-- **Finiteness sharpness**: on the Ulam-nonmeasurable discrete space `(ℵ₁.ord.ToType, ⊤)`, the
countable/uncountable `{0, ∞}`-valued measure is countably additive and vanishes on singletons,
yet is nonzero; hence `[IsFiniteMeasure μ]` cannot be omitted from
`PaperLib.MeasureTheory.Measure.eq_zero_of_isUlamNonmeasurable`. -/
theorem not_eq_zero_of_not_isFiniteMeasure_top_aleph_one :
    let α := (ℵ₁ : _root_.Cardinal.{0}).ord.ToType
    let : MeasurableSpace α := ⊤
    IsUlamNonmeasurable α ∧
      ∃ μ : Measure α, ¬ IsFiniteMeasure μ ∧ (∀ x : α, μ {x} = 0) ∧ μ ≠ 0 := by
  classical
  let α := (ℵ₁ : _root_.Cardinal.{0}).ord.ToType
  let : MeasurableSpace α := ⊤
  have hα_ulam : IsUlamNonmeasurable α :=
    isUlamNonmeasurable_of_card_le_aleph_one (_root_.Cardinal.mk_ord_toType ℵ₁).le
  have hα_unc : Uncountable α := by
    rw [← _root_.Cardinal.aleph0_lt_mk_iff, _root_.Cardinal.mk_ord_toType]
    exact _root_.Cardinal.aleph0_lt_aleph_one
  let μ : Measure α := Measure.ofMeasurable
    (fun s _ ↦ if s.Countable then 0 else (∞ : ℝ≥0∞))
    (by simp [Set.countable_empty])
    (fun f _ _ ↦ by
      by_cases hf : ∀ n, (f n).Countable
      · simp [Set.countable_iUnion hf, hf]
      · push Not at hf
        obtain ⟨n₀, hn₀⟩ := hf
        have hU : ¬ (⋃ n, f n).Countable := fun hc ↦
          hn₀ (hc.mono (Set.subset_iUnion f n₀))
        rw [ite_eq_right_iff.mpr fun hc ↦ (hU hc).elim]
        exact (tsum_eq_top_of_eq_top ⟨n₀, by simp [hn₀]⟩).symm)
  have hμ_single : ∀ x : α, μ {x} = 0 := fun x ↦ by
    rw [Measure.ofMeasurable_apply {x} MeasurableSpace.measurableSet_top]
    simp [Set.countable_singleton]
  have hμ_univ : μ Set.univ = ∞ := by
    rw [Measure.ofMeasurable_apply Set.univ MeasurableSpace.measurableSet_top]
    simp [Set.not_countable_univ]
  have hμ_ne : μ ≠ 0 := fun h0 ↦ ENNReal.top_ne_zero (by simpa [h0] using hμ_univ.symm)
  have hμ_nfin : ¬ IsFiniteMeasure μ := fun _ ↦ measure_ne_top μ Set.univ hμ_univ
  exact ⟨hα_ulam, μ, hμ_nfin, hμ_single, hμ_ne⟩

private theorem dirac_zero_nat_atomic_witness :
    IsUlamNonmeasurable ℕ ∧
      (Measure.dirac (0 : ℕ)).positiveSingletons = {0} ∧
      (Measure.dirac (0 : ℕ)) ≠ 0 ∧
      (Measure.dirac (0 : ℕ)) {0} = 1 := by
  refine ⟨isUlamNonmeasurable_nat, Set.ext fun n ↦ ?_, IsProbabilityMeasure.ne_zero _,
    Measure.dirac_apply_of_mem rfl⟩
  rw [Measure.mem_positiveSingletons_iff, Set.mem_singleton_iff]
  by_cases hn : n = 0 <;> simp [hn]

end SharpnessAndWitnesses

end PaperLib.MeasureTheory.Measure

/-! ### Part 4: Bounded charges on Ulam-nonmeasurable discrete spaces -/

namespace PaperLib.MeasureTheory.BoundedCharge

open _root_.MeasureTheory

section DiscreteChargeAtomicity

variable {X : Type u} [MeasurableSpace X] [DiscreteMeasurableSpace X]

private lemma posPart_singleton_eq_zero_of_eq_zero {μ : BoundedCharge X} {x : X}
    (hx : μ {x} = 0) : μ.posPart {x} = 0 := by
  refine le_antisymm (posPart_apply_le_of_forall MeasurableSet.of_discrete fun t ht _ ↦ ?_)
    (nonneg_apply (posPart_nonneg μ) {x})
  rcases Set.subset_singleton_iff_eq.mp ht with rfl | rfl <;> simp [hx]

private lemma eq_zero_of_isUlamNonmeasurable_of_nonneg (hX : IsUlamNonmeasurable X)
    {μ : BoundedCharge X} (hμ0 : 0 ≤ μ) (hca : μ.IsCountablyAdditive)
    (hsingle : ∀ x : X, μ {x} = 0) : μ = 0 := by
  let ν : Measure X := μ.toMeasure hμ0 hca
  have hν_zero : ν = 0 := Measure.eq_zero_of_isUlamNonmeasurable hX ν fun x ↦ by
    rw [toMeasure_apply μ hμ0 hca MeasurableSet.of_discrete, hsingle x, ENNReal.ofReal_zero]
  rw [← ofMeasure_toMeasure μ hμ0 hca]
  change ofMeasure ν = 0
  ext s hs
  rw [ofMeasure_apply ν hs, hν_zero, zero_apply]
  simp [Measure.real]

/-- On an Ulam-nonmeasurable discrete space, every countably additive bounded charge vanishing on
all singletons is identically zero. -/
theorem eq_zero_of_isUlamNonmeasurable (hX : IsUlamNonmeasurable X) {μ : BoundedCharge X}
    (hca : μ.IsCountablyAdditive) (hsingle : ∀ x : X, μ {x} = 0) : μ = 0 := by
  have hpos : μ.posPart = 0 := eq_zero_of_isUlamNonmeasurable_of_nonneg hX (posPart_nonneg μ)
    hca.posPart fun x ↦ posPart_singleton_eq_zero_of_eq_zero (hsingle x)
  have hneg : μ.negPart = 0 := eq_zero_of_isUlamNonmeasurable_of_nonneg hX (negPart_nonneg μ)
    hca.negPart fun x ↦ by
      rw [negPart_def]
      exact posPart_singleton_eq_zero_of_eq_zero (by rw [neg_apply, hsingle x, neg_zero])
  rw [← posPart_sub_negPart μ, hpos, hneg, sub_zero]

/-- On an Ulam-nonmeasurable discrete space, a bounded charge `μ` is purely finitely additive if
and only if `μ {x} = 0` for every `x : X`. -/
theorem isPurelyFinitelyAdditive_iff_forall_singleton_eq_zero (hX : IsUlamNonmeasurable X)
    (μ : BoundedCharge X) : μ.IsPurelyFinitelyAdditive ↔ ∀ x : X, μ {x} = 0 := by
  refine ⟨fun hpfa _ ↦ hpfa.apply_singleton_eq_zero MeasurableSet.of_discrete, fun hsingle ↦ ?_⟩
  have hca_single : ∀ x : X, μ.caPart {x} = 0 := fun x ↦ by
    have hsum := congrArg (fun τ : BoundedCharge X ↦ τ {x}) (caPart_add_pfaPart μ)
    have hpfa0 := (isPurelyFinitelyAdditive_pfaPart μ).apply_singleton_eq_zero
      (x := x) MeasurableSet.of_discrete
    rw [add_apply, hpfa0, add_zero, hsingle x] at hsum
    exact hsum
  have hca0 : μ.caPart = 0 :=
    eq_zero_of_isUlamNonmeasurable hX (isCountablyAdditive_caPart μ) hca_single
  rw [← caPart_add_pfaPart μ, hca0, zero_add]
  exact isPurelyFinitelyAdditive_pfaPart μ

/-- On an Ulam-nonmeasurable discrete space, every nonzero nonnegative countably additive bounded
charge `μ` is purely atomic on its nonempty countable support `D = {x | 0 < μ {x}}`. -/
theorem exists_countable_atomic_support_of_isUlamNonmeasurable (hX : IsUlamNonmeasurable X)
    {μ : BoundedCharge X} (hμ0 : 0 ≤ μ) (hca : μ.IsCountablyAdditive) (hμ : μ ≠ 0) :
    let D : Set X := {x : X | 0 < μ {x}}
    D.Nonempty ∧ D.Countable ∧ (∀ x ∈ D, 0 < μ {x}) ∧
      μ D = μ Set.univ ∧ μ Dᶜ = 0 ∧
      HasSum (fun x : D ↦ μ {x.val}) (μ Set.univ) ∧
      ∀ s : Set X, HasSum (fun x : D ↦ s.indicator (fun y ↦ μ {y}) x.val) (μ s) := by
  let ν : Measure X := μ.toMeasure hμ0 hca
  have hν_ne : ν ≠ 0 := fun h0 ↦ hμ <| by
    rw [← ofMeasure_toMeasure μ hμ0 hca]
    change ofMeasure ν = 0
    ext s hs
    rw [ofMeasure_apply ν hs, h0, zero_apply]
    simp [Measure.real]
  have hsup := Measure.exists_countable_atomic_support_of_isUlamNonmeasurable hX ν hν_ne
  have hD_eq : ν.positiveSingletons = {x : X | 0 < μ {x}} := Set.ext fun x ↦ by
    rw [_root_.MeasureTheory.Measure.mem_positiveSingletons_iff, Set.mem_ofPred_eq,
      toMeasure_apply μ hμ0 hca MeasurableSet.of_discrete]
    exact ⟨fun hne ↦ by
      by_contra hle
      exact hne (ENNReal.ofReal_of_nonpos (not_lt.mp hle)),
      fun hpos ↦ (ENNReal.ofReal_pos.mpr hpos).ne'⟩
  have hreal_eq : ∀ x : X, ν.real {x} = μ {x} :=
    fun x ↦ toMeasure_real_apply μ hμ0 hca MeasurableSet.of_discrete
  rw [hD_eq] at hsup
  obtain ⟨hD_ne, hD_cnt, _, hD_univ, hDc0, _, hsum_univ, hsum_s⟩ := hsup
  refine ⟨hD_ne, hD_cnt, fun x hx ↦ hx, ?_, ?_, ?_, fun s ↦ ?_⟩
  · have h := congrArg ENNReal.toReal hD_univ
    simp only [← _root_.MeasureTheory.Measure.real_def] at h
    simpa [ν, toMeasure_real_apply μ hμ0 hca MeasurableSet.of_discrete] using h
  · have h := congrArg ENNReal.toReal hDc0
    simp only [← _root_.MeasureTheory.Measure.real_def] at h
    simpa [ν, toMeasure_real_apply μ hμ0 hca MeasurableSet.of_discrete] using h
  · simpa [ν, hreal_eq, toMeasure_real_apply μ hμ0 hca MeasurableSet.univ] using hsum_univ
  · have hs : HasSum (fun x : {x : X | 0 < μ {x}} ↦ s.indicator (fun y ↦ μ {y}) x.val) (ν.real s) :=
      (hsum_s s).congr_fun fun x ↦ by
        by_cases hx : x.val ∈ s <;> simp [hx, hreal_eq]
    simpa [ν, toMeasure_real_apply μ hμ0 hca MeasurableSet.of_discrete] using hs

end DiscreteChargeAtomicity

end PaperLib.MeasureTheory.BoundedCharge

end
