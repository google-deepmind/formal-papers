module

public import PaperLib.MeasureTheory.Constructions.BinaryExpansion
public import PaperLib.Topology.SelectionPrinciples.BaireCardinals
public import Mathlib.Order.Cofinal
public import Mathlib.Order.Ideal
public import Mathlib.SetTheory.Cardinal.Regular

import Mathlib.Analysis.Real.Cardinality
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Null-Ideal Additivity, Pseudo-Union Additivity, and Continuum Hypothesis Consequences

This module develops null-ideal additivity (`MeasureTheory.addNull`, `Cardinal.addLebesgueNull`),
pseudo-union additivity (`Order.Ideal.addStar`), regularity of `Cardinal.boundingNumber` and
`Cardinal.addLebesgueNull` under standard Lean axioms, and Continuum Hypothesis consequences:

1. **Regularity of `Cardinal.boundingNumber`**: cofinality diagonalization proving
   `boundingNumber.IsRegular` under standard Lean axioms.
2. **Measure null-ideal additivity `MeasureTheory.addNull` and `Cardinal.addLebesgueNull`
   (`add(𝒩)`)**: universe-polymorphic `WithTop Cardinal.{u}` additivity of the `μ`-null ideal for
   an arbitrary measure `μ`, uncountability `ℵ₁ ≤ addNull μ`, exact `Cardinal.{0}` specialization
   `addLebesgueNull` on `(ℝ, volume)` satisfying `ℵ₁ ≤ addLebesgueNull ≤ 𝔠` and
   `addLebesgueNull.IsRegular`, and measure-isomorphism invariance
   `addNull cantorUniformMeasure = addLebesgueNull` between Cantor space `ℕ → Bool` and `ℝ`.
3. **Pseudo-union additivity `Order.Ideal.addStar` (`add*(ℐ)`)**: smallest cardinality of a
   subfamily `𝒜 ⊆ ℐ` of an order ideal `ℐ` on `Set α` admitting no pseudo-union `B ∈ ℐ` with
   `A \ B` finite for all `A ∈ 𝒜`, Galois characterization `lt_addStar_iff`, infinite lower bound
   `ℵ₀ ≤ addStar I`, bijection invariance `addStar_congr_equiv`, and finite-set ideal evaluation
   `addStar_eq_top_of_forall_finite`.
4. **Continuum Hypothesis evaluations and separation inequalities**: monotonic transfer
   `aleph_one_lt_of_addLebesgueNull_lt`, `ContinuumHypothesis.addLebesgueNull_eq_aleph_one`, and
   refutations of `ℵ₁ < 𝔟` and `add(𝒩) < 𝔟` under `ContinuumHypothesis`.

## Main declarations

- **Bounding number regularity**: `Cardinal.isRegular_boundingNumber`.
- **Null-ideal additivity `add(𝒩)`**: `MeasureTheory.addNull`, `MeasureTheory.addNull_def`,
  `MeasureTheory.addNull_le_of_null_sUnion_ne_zero`, `MeasureTheory.lt_addNull_iff`,
  `MeasureTheory.aleph_one_le_addNull`, `MeasureTheory.addNull_zero`,
  `Cardinal.addLebesgueNull`, `Cardinal.addLebesgueNull_def`,
  `Cardinal.addLebesgueNull_le_of_null_sUnion_ne_zero`,
  `Cardinal.exists_null_sUnion_ne_zero_card_eq_addLebesgueNull`,
  `Cardinal.lt_addLebesgueNull_iff`, `Cardinal.coe_addLebesgueNull_eq_addNull`,
  `Cardinal.aleph_one_le_addLebesgueNull`, `Cardinal.addLebesgueNull_le_continuum`,
  `Cardinal.isRegular_addLebesgueNull`, `Cardinal.addNull_cantorUniformMeasure_eq_addLebesgueNull`.
- **Pseudo-union additivity `add*(ℐ)`**: `Order.Ideal.addStar`, `Order.Ideal.addStar_def`,
  `Order.Ideal.addStar_le_of_forall_exists_diff_infinite`, `Order.Ideal.lt_addStar_iff`,
  `Order.Ideal.aleph0_le_addStar`, `Order.Ideal.addStar_congr_equiv`,
  `Order.Ideal.addStar_eq_top_of_forall_finite`.
- **Continuum Hypothesis evaluations and separation inequalities**:
  `Cardinal.aleph_one_lt_of_addLebesgueNull_lt`,
  `Cardinal.ContinuumHypothesis.addLebesgueNull_eq_aleph_one`,
  `Cardinal.ContinuumHypothesis.not_aleph_one_lt_boundingNumber`,
  `Cardinal.ContinuumHypothesis.not_addLebesgueNull_lt_boundingNumber`,
  `Cardinal.not_continuumHypothesis_of_aleph_one_lt_boundingNumber`,
  `Cardinal.not_continuumHypothesis_of_addLebesgueNull_lt_boundingNumber`.

## References

* Rafał Filipów, Adam Kwela, *Spaces not distinguishing ideal pointwise and $\sigma$-uniform
  convergence*, arXiv:2308.09557 (2023) (source licensed under CC BY 4.0).
-/

public section

universe u

open Filter MeasureTheory Order Set Topology
open scoped Cardinal

/-! ### Internal cardinal, cofinality, and `WithTop` helpers -/

private lemma coe_sInf_eq_sInf_image {S₀ : Set Cardinal.{u}} (hne : S₀.Nonempty) :
    ((sInf S₀ : Cardinal.{u}) : WithTop Cardinal.{u}) =
      sInf ((fun c : Cardinal.{u} ↦ (c : WithTop Cardinal.{u})) '' S₀) :=
  le_antisymm (le_sInf (by
      rintro _ ⟨c, hc, rfl⟩
      exact WithTop.coe_le_coe.mpr (csInf_le (OrderBot.bddBelow S₀) hc)))
    (sInf_le ⟨sInf S₀, csInf_mem hne, rfl⟩)

private lemma coe_lt_sInf_card_iff {Y : Type u} {Q : Set Y → Prop} {κ : Cardinal.{u}} :
    (κ : WithTop Cardinal.{u}) <
        sInf {(#𝒜 : WithTop Cardinal.{u}) | (𝒜 : Set Y) (_ : Q 𝒜)} ↔
      ∀ 𝒜 : Set Y, #𝒜 ≤ κ → ¬ Q 𝒜 := by
  let S₀ : Set Cardinal.{u} := {#𝒜 | (𝒜 : Set Y) (_ : Q 𝒜)}
  have himg : {(#𝒜 : WithTop Cardinal.{u}) | (𝒜 : Set Y) (_ : Q 𝒜)} =
      (fun c : Cardinal.{u} ↦ (c : WithTop Cardinal.{u})) '' S₀ := by ext x; simp [S₀]
  rw [himg]
  refine ⟨fun hlt 𝒜 hle hQ ↦ ?_, fun H ↦ ?_⟩
  · have hmem : (#𝒜 : WithTop Cardinal.{u}) ∈
        (fun c : Cardinal.{u} ↦ (c : WithTop Cardinal.{u})) '' S₀ := ⟨#𝒜, ⟨𝒜, hQ, rfl⟩, rfl⟩
    exact not_le_of_gt hlt ((sInf_le hmem).trans (WithTop.coe_le_coe.mpr hle))
  · rcases S₀.eq_empty_or_nonempty with hemp | hne
    · rw [hemp, Set.image_empty, sInf_empty]; exact WithTop.coe_lt_top κ
    · rw [← coe_sInf_eq_sInf_image hne, WithTop.coe_lt_coe]
      obtain ⟨𝒜, hQ, hcard⟩ := csInf_mem hne
      by_contra! hle; exact H 𝒜 (hcard.trans_le hle) hQ

private lemma withTop_card_eq_of_forall_coe_lt_iff {x y : WithTop Cardinal.{u}}
    (h : ∀ κ : Cardinal.{u}, (κ : WithTop Cardinal.{u}) < x ↔ (κ : WithTop Cardinal.{u}) < y) :
    x = y := by
  cases x with
  | top =>
    cases y with
    | top => rfl
    | coe b => exact absurd ((h b).mp (WithTop.coe_lt_top b)) (lt_irrefl _)
  | coe a =>
    cases y with
    | top => exact absurd ((h a).mpr (WithTop.coe_lt_top a)) (lt_irrefl _)
    | coe b =>
      congr 1; refine le_antisymm ?_ ?_ <;> by_contra! hlt
      · exact lt_irrefl (b : WithTop Cardinal.{u}) ((h b).mp (WithTop.coe_lt_coe.mpr hlt))
      · exact lt_irrefl (a : WithTop Cardinal.{u}) ((h a).mpr (WithTop.coe_lt_coe.mpr hlt))

private lemma exists_iUnion_lt_card_of_eq_card {α : Type u} {S : Set α} {c : Cardinal.{u}}
    (hc : Cardinal.aleph0 ≤ c) (hS : #S = c) :
    ∃ (ι : Type u) (T : ι → Set α),
      #ι = c.ord.cof ∧ (∀ i, T i ⊆ S) ∧ (∀ i, #(T i) < c) ∧ (⋃ i, T i) = S := by
  obtain ⟨_, _, hord⟩ := Cardinal.exists_ord_eq_type_lt ↥S
  have : NoMaxOrder ↥S := by
    rw [← Ordinal.isSuccPrelimit_type_lt_iff, ← hord, hS]
    exact (Cardinal.isSuccLimit_ord hc).isSuccPrelimit
  obtain ⟨s, hs_cof, hs_card⟩ := Order.exists_cof_eq ↥S
  have hs_cof_eq : #s = c.ord.cof := by rw [hs_card, ← Ordinal.cof_type, ← hord, hS]
  refine ⟨s, fun i ↦ Subtype.val '' Set.Iio i.val, hs_cof_eq,
    fun _ ↦ by rintro _ ⟨x, -, rfl⟩; exact x.property,
    fun i ↦ Cardinal.mk_image_le.trans_lt ((Cardinal.mk_Iio_lt i.val hord).trans_eq hS), ?_⟩
  have huniv : (⋃ i : s, Set.Iio i.val) = (Set.univ : Set ↥S) := by
    ext x; simp only [Set.mem_iUnion, Set.mem_Iio, Set.mem_univ, iff_true]
    obtain ⟨y, hxy⟩ := exists_gt x; obtain ⟨z, hzs, hyz⟩ := hs_cof y
    exact ⟨⟨z, hzs⟩, hxy.trans_le hyz⟩
  rw [← Set.image_iUnion, huniv, Subtype.coe_image_univ]

/-! ### 1. Regularity of `Cardinal.boundingNumber` -/

namespace Cardinal

/-- **Regularity of `𝔟`**: `Cardinal.boundingNumber` is a regular cardinal under standard Lean
axioms. -/
theorem isRegular_boundingNumber : boundingNumber.IsRegular := by
  have hc₀ : Cardinal.aleph0 ≤ boundingNumber :=
    (Cardinal.aleph0_le_aleph 1).trans aleph_one_le_boundingNumber
  refine ⟨hc₀, ?_⟩
  by_contra! hcof
  obtain ⟨ℱ, hnb, hcard⟩ := exists_not_isEventuallyBoundedSeq_card_eq
  obtain ⟨ι, T, hι, -, hTlt, hTunion⟩ := exists_iUnion_lt_card_of_eq_card hc₀ hcard
  choose g hg using fun i : ι ↦ Topology.isEventuallyBoundedSeq_iff.mp
    (isEventuallyBoundedSeq_of_card_lt_boundingNumber (hTlt i))
  have hrange_lt : #(Set.range g) < boundingNumber :=
    Cardinal.mk_range_le.trans_lt (hι.trans_lt hcof)
  obtain ⟨G, hG⟩ := Topology.isEventuallyBoundedSeq_iff.mp
    (isEventuallyBoundedSeq_of_card_lt_boundingNumber hrange_lt)
  refine hnb (Topology.isEventuallyBoundedSeq_iff.mpr ⟨G, fun f hf ↦ ?_⟩)
  rw [← hTunion, Set.mem_iUnion] at hf; obtain ⟨i, hfi⟩ := hf
  exact ((hg i f hfi).and (hG (g i) (Set.mem_range_self i))).mono fun _ ⟨h₁, h₂⟩ ↦ h₁.trans h₂

end Cardinal

/-! ### 2. Additivity of Measure Null Ideals and `add(𝒩)` -/

namespace MeasureTheory

/-- **Additivity of the `μ`-null ideal (`MeasureTheory.addNull`)**: the infimum in
`WithTop Cardinal.{u}` of `#𝒜` over all families `𝒜 : Set (Set X)` of `μ`-null subsets whose union
`⋃₀ 𝒜` is not `μ`-null (equal to `⊤` when every union of `μ`-null sets is `μ`-null). -/
noncomputable def addNull {X : Type u} [MeasurableSpace X] (μ : Measure X) :
    WithTop Cardinal.{u} :=
  sInf {(#𝒜 : WithTop Cardinal.{u}) |
    (𝒜 : Set (Set X)) (_ : (∀ A ∈ 𝒜, μ A = 0) ∧ μ (⋃₀ 𝒜) ≠ 0)}

/-- Unapplied definitional equality for `MeasureTheory.addNull`. -/
theorem addNull_def {X : Type u} [MeasurableSpace X] (μ : Measure X) :
    addNull μ = sInf {(#𝒜 : WithTop Cardinal.{u}) |
      (𝒜 : Set (Set X)) (_ : (∀ A ∈ 𝒜, μ A = 0) ∧ μ (⋃₀ 𝒜) ≠ 0)} := by rfl

/-- Any family `𝒜` of `μ`-null subsets with `μ (⋃₀ 𝒜) ≠ 0` bounds `addNull μ` from above. -/
theorem addNull_le_of_null_sUnion_ne_zero {X : Type u} [MeasurableSpace X] {μ : Measure X}
    {𝒜 : Set (Set X)} (hnull : ∀ A ∈ 𝒜, μ A = 0) (hne : μ (⋃₀ 𝒜) ≠ 0) :
    addNull μ ≤ (#𝒜 : WithTop Cardinal.{u}) :=
  sInf_le ⟨𝒜, ⟨hnull, hne⟩, rfl⟩

/-- Galois characterization of cardinals strictly below `MeasureTheory.addNull μ`:
`(κ : WithTop Cardinal.{u}) < addNull μ` holds if and only if every family `𝒜` of at most `κ`
`μ`-null sets has `μ`-null union `μ (⋃₀ 𝒜) = 0`. -/
theorem lt_addNull_iff {X : Type u} [MeasurableSpace X] {μ : Measure X} {κ : Cardinal.{u}} :
    (κ : WithTop Cardinal.{u}) < addNull μ ↔
      ∀ 𝒜 : Set (Set X), (∀ A ∈ 𝒜, μ A = 0) → #𝒜 ≤ κ → μ (⋃₀ 𝒜) = 0 := by
  rw [addNull_def, coe_lt_sInf_card_iff]
  refine ⟨fun H 𝒜 hnull hle ↦ by_contra fun hne ↦ H 𝒜 hle ⟨hnull, hne⟩,
    fun H 𝒜 hle ⟨hnull, hne⟩ ↦ hne (H 𝒜 hnull hle)⟩

/-- Unconditional countable-additivity lower bound `ℵ₁ ≤ addNull μ` for every measure `μ`: every
countable union of `μ`-null sets is `μ`-null. -/
theorem aleph_one_le_addNull {X : Type u} [MeasurableSpace X] (μ : Measure X) :
    (Cardinal.aleph 1 : WithTop Cardinal.{u}) ≤ addNull μ := by
  refine le_sInf ?_; rintro _ ⟨𝒜, ⟨hnull, hne⟩, rfl⟩
  rw [WithTop.coe_le_coe, Cardinal.aleph_one_le_iff]
  by_contra! hle
  exact hne ((measure_sUnion_null_iff (Cardinal.le_aleph0_iff_set_countable.mp hle)).mpr hnull)

/-- On the zero measure, `addNull 0 = ⊤`. -/
@[simp]
theorem addNull_zero (X : Type u) [MeasurableSpace X] : addNull (0 : Measure X) = ⊤ := by
  rw [addNull_def, sInf_eq_top]; rintro _ ⟨_, ⟨-, hne⟩, rfl⟩; exact (hne rfl).elim

end MeasureTheory

namespace Cardinal

/-- **Additivity of the Lebesgue null ideal `add(𝒩)` (`Cardinal.addLebesgueNull`)**: the smallest
cardinality of a family `𝒜 : Set (Set ℝ)` of Lebesgue-null subsets of `ℝ` whose union `⋃₀ 𝒜` has
nonzero Lebesgue outer measure. -/
noncomputable def addLebesgueNull : Cardinal.{0} :=
  sInf {#𝒜 | (𝒜 : Set (Set ℝ))
    (_ : (∀ A ∈ 𝒜, MeasureTheory.volume A = 0) ∧ MeasureTheory.volume (⋃₀ 𝒜) ≠ 0)}

/-- Unapplied definitional equality for `Cardinal.addLebesgueNull`. -/
theorem addLebesgueNull_def :
    addLebesgueNull = sInf {#𝒜 | (𝒜 : Set (Set ℝ))
      (_ : (∀ A ∈ 𝒜, MeasureTheory.volume A = 0) ∧ MeasureTheory.volume (⋃₀ 𝒜) ≠ 0)} := by rfl

private lemma lebesgue_singletons_null_and_sUnion_ne_zero :
    (∀ A ∈ Set.range (fun x : ℝ ↦ ({x} : Set ℝ)), MeasureTheory.volume A = 0) ∧
      MeasureTheory.volume (⋃₀ Set.range (fun x : ℝ ↦ ({x} : Set ℝ))) ≠ 0 := by
  refine ⟨by rintro _ ⟨x, rfl⟩; exact Real.volume_singleton, ?_⟩
  have hunion : ⋃₀ Set.range (fun x : ℝ ↦ ({x} : Set ℝ)) = (Set.univ : Set ℝ) := by ext x; simp
  rw [hunion]; intro h0
  have hIcc := measure_mono_null (Set.subset_univ (Set.Icc (0 : ℝ) 1)) h0
  rw [Real.volume_Icc] at hIcc; norm_num at hIcc

private lemma nonempty_lebesgue_null_witness_cards :
    {#𝒜 | (𝒜 : Set (Set ℝ))
      (_ : (∀ A ∈ 𝒜, MeasureTheory.volume A = 0) ∧ MeasureTheory.volume (⋃₀ 𝒜) ≠ 0)}.Nonempty :=
  ⟨_, Set.range (fun x : ℝ ↦ ({x} : Set ℝ)), lebesgue_singletons_null_and_sUnion_ne_zero, rfl⟩

/-- Any family `𝒜` of Lebesgue-null subsets of `ℝ` whose union has nonzero Lebesgue outer measure
has cardinality at least `addLebesgueNull`. -/
theorem addLebesgueNull_le_of_null_sUnion_ne_zero {𝒜 : Set (Set ℝ)}
    (hnull : ∀ A ∈ 𝒜, MeasureTheory.volume A = 0) (hne : MeasureTheory.volume (⋃₀ 𝒜) ≠ 0) :
    addLebesgueNull ≤ #𝒜 :=
  csInf_le (OrderBot.bddBelow _) ⟨𝒜, ⟨hnull, hne⟩, rfl⟩

/-- Attainment of `addLebesgueNull`: there exists a family `𝒜` of `#𝒜 = addLebesgueNull`
Lebesgue-null subsets of `ℝ` whose union has nonzero Lebesgue outer measure. -/
theorem exists_null_sUnion_ne_zero_card_eq_addLebesgueNull :
    ∃ 𝒜 : Set (Set ℝ), #𝒜 = addLebesgueNull ∧
      (∀ A ∈ 𝒜, MeasureTheory.volume A = 0) ∧ MeasureTheory.volume (⋃₀ 𝒜) ≠ 0 :=
  let ⟨𝒜, ⟨hnull, hne⟩, hcard⟩ := csInf_mem nonempty_lebesgue_null_witness_cards
  ⟨𝒜, hcard, hnull, hne⟩

/-- Coercion compatibility identifying `(addLebesgueNull : WithTop Cardinal.{0})` with
`MeasureTheory.addNull (MeasureTheory.volume : MeasureTheory.Measure ℝ)`. -/
theorem coe_addLebesgueNull_eq_addNull :
    (addLebesgueNull : WithTop Cardinal.{0}) =
      MeasureTheory.addNull (MeasureTheory.volume : MeasureTheory.Measure ℝ) := by
  rw [addLebesgueNull_def, MeasureTheory.addNull_def,
    coe_sInf_eq_sInf_image nonempty_lebesgue_null_witness_cards]
  congr 1; ext x; simp

/-- Galois characterization of cardinals strictly below `addLebesgueNull`: `κ < addLebesgueNull`
holds if and only if every family of at most `κ` Lebesgue-null sets has Lebesgue-null union. -/
theorem lt_addLebesgueNull_iff {κ : Cardinal.{0}} :
    κ < addLebesgueNull ↔
      ∀ 𝒜 : Set (Set ℝ), (∀ A ∈ 𝒜, MeasureTheory.volume A = 0) →
        #𝒜 ≤ κ → MeasureTheory.volume (⋃₀ 𝒜) = 0 := by
  rw [← WithTop.coe_lt_coe, coe_addLebesgueNull_eq_addNull, MeasureTheory.lt_addNull_iff]

/-- Lower bound `ℵ₁ ≤ add(𝒩)` under standard Lean axioms: the additivity of the Lebesgue null
ideal is uncountable. -/
theorem aleph_one_le_addLebesgueNull : Cardinal.aleph 1 ≤ addLebesgueNull := by
  rw [← WithTop.coe_le_coe, coe_addLebesgueNull_eq_addNull]
  exact MeasureTheory.aleph_one_le_addNull MeasureTheory.volume

/-- Upper bound `add(𝒩) ≤ 𝔠` under standard Lean axioms: witnessed by `{{x} | x : ℝ}`. -/
theorem addLebesgueNull_le_continuum : addLebesgueNull ≤ Cardinal.continuum :=
  let ⟨hnull, hne⟩ := lebesgue_singletons_null_and_sUnion_ne_zero
  (addLebesgueNull_le_of_null_sUnion_ne_zero hnull hne).trans
    (Cardinal.mk_range_le.trans_eq Cardinal.mk_real)

/-- **Regularity of `add(𝒩)`**: `Cardinal.addLebesgueNull` is a regular cardinal under standard
Lean axioms. -/
theorem isRegular_addLebesgueNull : addLebesgueNull.IsRegular := by
  have hc₀ : Cardinal.aleph0 ≤ addLebesgueNull :=
    (Cardinal.aleph0_le_aleph 1).trans aleph_one_le_addLebesgueNull
  refine ⟨hc₀, ?_⟩
  by_contra! hcof
  obtain ⟨𝒜, hcard, hnull, hne⟩ := exists_null_sUnion_ne_zero_card_eq_addLebesgueNull
  obtain ⟨ι, T, hι, hTsub, hTlt, hTunion⟩ := exists_iUnion_lt_card_of_eq_card hc₀ hcard
  have hTnull : ∀ i : ι, MeasureTheory.volume (⋃₀ T i) = 0 := fun i ↦
    lt_addLebesgueNull_iff.mp (hTlt i) (T i) (fun A hA ↦ hnull A (hTsub i hA)) le_rfl
  let ℬ : Set (Set ℝ) := Set.range fun i : ι ↦ ⋃₀ T i
  have hℬ_lt : #ℬ < addLebesgueNull := Cardinal.mk_range_le.trans_lt (hι.trans_lt hcof)
  have hU_zero : MeasureTheory.volume (⋃₀ ℬ) = 0 :=
    lt_addLebesgueNull_iff.mp hℬ_lt ℬ (by rintro _ ⟨i, rfl⟩; exact hTnull i) le_rfl
  have hU_eq : ⋃₀ ℬ = ⋃₀ 𝒜 := by
    ext x
    simp only [ℬ, Set.mem_sUnion, Set.mem_range, exists_exists_eq_and, ← hTunion, Set.mem_iUnion]
    tauto
  exact hne (hU_eq ▸ hU_zero)

private lemma measure_preimage_null_of_map_eq {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y} {f : X → Y}
    (hf : Measurable f) (hmap : μ.map f = ν) {B : Set Y} (hB : ν B = 0) :
    μ (f ⁻¹' B) = 0 := by
  obtain ⟨E, hBE, hEm, hE0⟩ := exists_measurable_superset_of_null hB
  rw [← hmap, Measure.map_apply hf hEm] at hE0
  exact measure_mono_null (Set.preimage_mono hBE) hE0

private lemma addNull_volume_restrict_Icc_eq :
    MeasureTheory.addNull (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)) =
      MeasureTheory.addNull (MeasureTheory.volume : Measure ℝ) := by
  let μ₀ : Measure ℝ := MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)
  refine withTop_card_eq_of_forall_coe_lt_iff fun κ ↦ ?_
  rw [MeasureTheory.lt_addNull_iff, MeasureTheory.lt_addNull_iff]
  refine ⟨fun H 𝒜 hnull hle ↦ ?_, fun H 𝒜 hnull hle ↦ ?_⟩
  · have hshift : ∀ z : ℤ,
        MeasureTheory.volume ((⋃₀ 𝒜) ∩ Set.Icc (z : ℝ) ((z : ℝ) + 1)) = 0 := fun z ↦ by
      let 𝒜_z : Set (Set ℝ) := (fun A : Set ℝ ↦ (fun y : ℝ ↦ y + (z : ℝ)) ⁻¹' A) '' 𝒜
      have hnull_z : ∀ B ∈ 𝒜_z, μ₀ B = 0 := by
        rintro _ ⟨A, hA, rfl⟩; rw [Measure.restrict_apply' measurableSet_Icc]
        exact measure_mono_null Set.inter_subset_left
          ((measure_preimage_add_right MeasureTheory.volume (z : ℝ) A).trans (hnull A hA))
      have hU_z : μ₀ (⋃₀ 𝒜_z) = 0 := H 𝒜_z hnull_z (Cardinal.mk_image_le.trans hle)
      rw [Measure.restrict_apply' measurableSet_Icc] at hU_z
      have hU_eq : ⋃₀ 𝒜_z = (fun y : ℝ ↦ y + (z : ℝ)) ⁻¹' (⋃₀ 𝒜) := by ext y; simp [𝒜_z]
      rw [hU_eq] at hU_z
      have hsub : (⋃₀ 𝒜) ∩ Set.Icc (z : ℝ) ((z : ℝ) + 1) ⊆
          (fun x : ℝ ↦ x + -(z : ℝ)) ⁻¹'
            (((fun y : ℝ ↦ y + (z : ℝ)) ⁻¹' (⋃₀ 𝒜)) ∩ Set.Icc (0 : ℝ) 1) := by
        rintro x ⟨hxU, hzx, hx1⟩; exact ⟨by simpa using hxU, by linarith, by linarith⟩
      exact measure_mono_null hsub
        ((measure_preimage_add_right MeasureTheory.volume (-(z : ℝ)) _).trans hU_z)
    have hcov : ⋃₀ 𝒜 ⊆ ⋃ z : ℤ, (⋃₀ 𝒜) ∩ Set.Icc (z : ℝ) ((z : ℝ) + 1) := fun x hx ↦
      Set.mem_iUnion.mpr ⟨⌊x⌋, hx, Int.floor_le x, (Int.lt_floor_add_one x).le⟩
    exact measure_mono_null hcov (measure_iUnion_null hshift)
  · let 𝒜' : Set (Set ℝ) := (fun A : Set ℝ ↦ A ∩ Set.Icc (0 : ℝ) 1) '' 𝒜
    have hnull' : ∀ B ∈ 𝒜', MeasureTheory.volume B = 0 := by
      rintro _ ⟨A, hA, rfl⟩; rw [← Measure.restrict_apply' measurableSet_Icc]; exact hnull A hA
    have hU' : MeasureTheory.volume (⋃₀ 𝒜') = 0 := H 𝒜' hnull' (Cardinal.mk_image_le.trans hle)
    have hU_eq : ⋃₀ 𝒜' = (⋃₀ 𝒜) ∩ Set.Icc (0 : ℝ) 1 := by
      ext x; simp only [𝒜', Set.mem_sUnion, Set.mem_image, Set.mem_inter_iff]
      exact ⟨fun ⟨_, ⟨A, hA, rfl⟩, hxA, hxI⟩ ↦ ⟨⟨A, hA, hxA⟩, hxI⟩,
        fun ⟨⟨A, hA, hxA⟩, hxI⟩ ↦ ⟨A ∩ Set.Icc 0 1, ⟨A, hA, rfl⟩, hxA, hxI⟩⟩
    rwa [Measure.restrict_apply' measurableSet_Icc, ← hU_eq]

/-- **Cantor--Lebesgue Null Additivity Equivalence**: the additivity of the null ideal of the
uniform coin-flip measure on Cantor space `ℕ → Bool` coincides with `addLebesgueNull` on `ℝ`. -/
theorem addNull_cantorUniformMeasure_eq_addLebesgueNull :
    MeasureTheory.addNull MeasureTheory.cantorUniformMeasure =
      (addLebesgueNull : WithTop Cardinal.{0}) := by
  rw [coe_addLebesgueNull_eq_addNull, ← addNull_volume_restrict_Icc_eq]
  let ν : Measure (ℕ → Bool) := MeasureTheory.cantorUniformMeasure
  let μ₀ : Measure ℝ := MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)
  have hnoatoms : ∀ α : ℕ → Bool, ν {α} = 0 := fun α ↦ by
    have hsingle : μ₀ {MeasureTheory.binaryCantorToReal α} = 0 := by
      rw [Measure.restrict_apply' measurableSet_Icc]
      exact measure_mono_null Set.inter_subset_left Real.volume_singleton
    exact measure_mono_null (Set.singleton_subset_iff.mpr rfl) (measure_preimage_null_of_map_eq
      MeasureTheory.measurable_binaryCantorToReal
      MeasureTheory.map_binaryCantorToReal_cantorUniformMeasure hsingle)
  have hcompl_null : ν ((MeasureTheory.realToCantor '' Set.Icc (0 : ℝ) 1)ᶜ) = 0 := by
    let S : Set (ℕ → Bool) := (MeasureTheory.realToCantor '' Set.Icc (0 : ℝ) 1)ᶜ
    have hcnt : ((fun α : ℕ → Bool ↦ ({α} : Set (ℕ → Bool))) '' S).Countable :=
      MeasureTheory.countable_compl_image_realToCantor_Icc.image _
    have hsU : ⋃₀ ((fun α : ℕ → Bool ↦ ({α} : Set (ℕ → Bool))) '' S) = S := by ext α; simp
    change ν S = 0; rw [← hsU, measure_sUnion_null_iff hcnt]
    rintro _ ⟨α, -, rfl⟩; exact hnoatoms α
  refine withTop_card_eq_of_forall_coe_lt_iff fun κ ↦ ?_
  rw [MeasureTheory.lt_addNull_iff, MeasureTheory.lt_addNull_iff]
  refine ⟨fun H 𝒜 hnull hle ↦ ?_, fun H ℬ hnull hle ↦ ?_⟩
  · let ℬ : Set (Set (ℕ → Bool)) :=
      (fun A : Set ℝ ↦ MeasureTheory.binaryCantorToReal ⁻¹' A) '' 𝒜
    have hℬ_null : ∀ B ∈ ℬ, ν B = 0 := by
      rintro _ ⟨A, hA, rfl⟩
      exact measure_preimage_null_of_map_eq MeasureTheory.measurable_binaryCantorToReal
        MeasureTheory.map_binaryCantorToReal_cantorUniformMeasure (hnull A hA)
    have hU : ν (⋃₀ ℬ) = 0 := H ℬ hℬ_null (Cardinal.mk_image_le.trans hle)
    have hU_eq : ⋃₀ ℬ = MeasureTheory.binaryCantorToReal ⁻¹' (⋃₀ 𝒜) := by ext α; simp [ℬ]
    rw [hU_eq] at hU
    have hpre₂ := measure_preimage_null_of_map_eq MeasureTheory.measurable_realToCantor
      MeasureTheory.map_realToCantor_volume_restrict_Icc hU
    have hsub : (⋃₀ 𝒜) ∩ Set.Icc (0 : ℝ) 1 ⊆
        (MeasureTheory.realToCantor ⁻¹' (MeasureTheory.binaryCantorToReal ⁻¹' (⋃₀ 𝒜))) ∩
          Set.Icc (0 : ℝ) 1 := by
      rintro x ⟨hxU, hxI⟩
      exact ⟨by simpa [MeasureTheory.binaryCantorToReal_realToCantor hxI] using hxU, hxI⟩
    rw [Measure.restrict_apply' measurableSet_Icc] at hpre₂ ⊢
    exact measure_mono_null hsub hpre₂
  · let 𝒜 : Set (Set ℝ) := (fun B : Set (ℕ → Bool) ↦ MeasureTheory.realToCantor ⁻¹' B) '' ℬ
    have h𝒜_null : ∀ A ∈ 𝒜, μ₀ A = 0 := by
      rintro _ ⟨B, hB, rfl⟩
      exact measure_preimage_null_of_map_eq MeasureTheory.measurable_realToCantor
        MeasureTheory.map_realToCantor_volume_restrict_Icc (hnull B hB)
    have hU : μ₀ (⋃₀ 𝒜) = 0 := H 𝒜 h𝒜_null (Cardinal.mk_image_le.trans hle)
    have hU_eq : ⋃₀ 𝒜 = MeasureTheory.realToCantor ⁻¹' (⋃₀ ℬ) := by ext x; simp [𝒜]
    rw [hU_eq] at hU
    have hpre₂ := measure_preimage_null_of_map_eq MeasureTheory.measurable_binaryCantorToReal
      MeasureTheory.map_binaryCantorToReal_cantorUniformMeasure hU
    classical
    have hsub : ⋃₀ ℬ ⊆
        MeasureTheory.binaryCantorToReal ⁻¹' (MeasureTheory.realToCantor ⁻¹' (⋃₀ ℬ)) ∪
          (MeasureTheory.realToCantor '' Set.Icc (0 : ℝ) 1)ᶜ := fun α hα ↦
      if hmem : α ∈ MeasureTheory.realToCantor '' Set.Icc (0 : ℝ) 1 then
        let ⟨x, hxI, hx⟩ := hmem
        Or.inl (by simpa [← hx, MeasureTheory.binaryCantorToReal_realToCantor hxI] using hα)
      else Or.inr hmem
    exact measure_mono_null hsub (measure_union_null hpre₂ hcompl_null)

end Cardinal

/-! ### 3. Pseudo-Union Additivity `add*(ℐ)` of a Set Ideal (`Order.Ideal.addStar`) -/

namespace Order.Ideal

/-- **Pseudo-union additivity `add*(ℐ)` (`Order.Ideal.addStar`)**: for an order ideal `I` of
subsets of `α`, the infimum in `WithTop Cardinal.{u}` of `#𝒜` over all subfamilies `𝒜 ⊆ I` that
admit no pseudo-union in `I` (i.e. for every `B ∈ I`, some `A ∈ 𝒜` has `(A \ B).Infinite`). -/
noncomputable def addStar {α : Type u} (I : Order.Ideal (Set α)) : WithTop Cardinal.{u} :=
  sInf {(#𝒜 : WithTop Cardinal.{u}) |
    (𝒜 : Set (Set α)) (_ : 𝒜 ⊆ (I : Set (Set α)) ∧ ∀ B ∈ I, ∃ A ∈ 𝒜, (A \ B).Infinite)}

/-- Unapplied definitional equality for `Order.Ideal.addStar`. -/
theorem addStar_def {α : Type u} (I : Order.Ideal (Set α)) :
    addStar I = sInf {(#𝒜 : WithTop Cardinal.{u}) |
      (𝒜 : Set (Set α)) (_ : 𝒜 ⊆ (I : Set (Set α)) ∧ ∀ B ∈ I, ∃ A ∈ 𝒜, (A \ B).Infinite)} := by rfl

/-- Any subfamily `𝒜 ⊆ I` defeating all pseudo-unions `B ∈ I` bounds `addStar I` from above. -/
theorem addStar_le_of_forall_exists_diff_infinite {α : Type u} {I : Order.Ideal (Set α)}
    {𝒜 : Set (Set α)} (h𝒜 : 𝒜 ⊆ (I : Set (Set α))) (h : ∀ B ∈ I, ∃ A ∈ 𝒜, (A \ B).Infinite) :
    addStar I ≤ (#𝒜 : WithTop Cardinal.{u}) :=
  sInf_le ⟨𝒜, ⟨h𝒜, h⟩, rfl⟩

/-- Galois characterization of cardinals strictly below `Order.Ideal.addStar I`:
`(κ : WithTop Cardinal.{u}) < addStar I` holds if and only if every subfamily `𝒜 ⊆ I` of
cardinality `#𝒜 ≤ κ` admits a pseudo-union `B ∈ I` such that `(A \ B).Finite` for all `A ∈ 𝒜`. -/
theorem lt_addStar_iff {α : Type u} {I : Order.Ideal (Set α)} {κ : Cardinal.{u}} :
    (κ : WithTop Cardinal.{u}) < addStar I ↔
      ∀ 𝒜 : Set (Set α), 𝒜 ⊆ (I : Set (Set α)) → #𝒜 ≤ κ →
        ∃ B ∈ I, ∀ A ∈ 𝒜, (A \ B).Finite := by
  rw [addStar_def, coe_lt_sInf_card_iff]
  refine ⟨fun H 𝒜 hsub hle ↦ ?_, fun H 𝒜 hle ⟨hsub, hex⟩ ↦ ?_⟩
  · have hnot := H 𝒜 hle
    push Not at hnot
    exact hnot hsub
  · obtain ⟨B, hBI, hfin⟩ := H 𝒜 hsub hle
    obtain ⟨A, hA, hinf⟩ := hex B hBI
    exact hinf (hfin A hA)

/-- Infinite lower bound `ℵ₀ ≤ add*(I)` under standard Lean axioms: every finite subfamily `𝒜 ⊆ I`
has exact union `⋃₀ 𝒜 ∈ I`, leaving empty (hence finite) differences `A \ ⋃₀ 𝒜 = ∅`. -/
theorem aleph0_le_addStar {α : Type u} (I : Order.Ideal (Set α)) :
    (Cardinal.aleph0 : WithTop Cardinal.{u}) ≤ addStar I := by
  refine le_sInf ?_
  rintro _ ⟨𝒜, ⟨hsub, hex⟩, rfl⟩
  rw [WithTop.coe_le_coe]
  by_contra! hlt
  have hfin : 𝒜.Finite := Cardinal.mk_set_lt_aleph0_iff.mp hlt
  let B : Set α := hfin.toFinset.sup id
  have hBI : B ∈ I := (Order.Ideal.finsetSup_mem_iff I).mpr fun A hAF ↦
    hsub (hfin.mem_toFinset.mp hAF)
  obtain ⟨A, hA, hinf⟩ := hex B hBI
  have hAB : A ⊆ B := Finset.le_sup (f := id) (hfin.mem_toFinset.mpr hA)
  exact hinf (by simp [Set.sdiff_eq_empty.mpr hAB])

private lemma addStar_le_of_equiv {α β : Type u} {I : Order.Ideal (Set α)}
    {J : Order.Ideal (Set β)} (e : α ≃ β) (hIJ : ∀ B : Set β, B ∈ J ↔ e ⁻¹' B ∈ I) :
    addStar I ≤ addStar J := by
  refine le_sInf ?_
  rintro _ ⟨ℬ, ⟨hℬJ, hex⟩, rfl⟩
  let 𝒜 : Set (Set α) := (fun D : Set β ↦ e ⁻¹' D) '' ℬ
  have h𝒜I : 𝒜 ⊆ (I : Set (Set α)) := by rintro _ ⟨D, hD, rfl⟩; exact (hIJ D).mp (hℬJ hD)
  have hex' : ∀ B ∈ I, ∃ A ∈ 𝒜, (A \ B).Infinite := by
    intro B hBI
    let C : Set β := e.symm ⁻¹' B
    have hpre : e ⁻¹' C = B := by ext x; simp [C]
    obtain ⟨D, hDℬ, hinf⟩ := hex C ((hIJ C).mpr (hpre ▸ hBI))
    refine ⟨e ⁻¹' D, ⟨D, hDℬ, rfl⟩, ?_⟩
    have hdiff : e ⁻¹' D \ B = e.symm '' (D \ C) := by
      ext x
      simp only [Set.mem_sdiff, Set.mem_preimage, Set.mem_image, C]
      refine ⟨fun ⟨hxD, hxB⟩ ↦ ⟨e x, ⟨hxD, by simpa using hxB⟩, e.symm_apply_apply x⟩, ?_⟩
      rintro ⟨y, ⟨hyD, hyC⟩, rfl⟩
      exact ⟨by simpa using hyD, hyC⟩
    rw [hdiff]
    exact hinf.image e.symm.injective.injOn
  exact (addStar_le_of_forall_exists_diff_infinite h𝒜I hex').trans
    (WithTop.coe_le_coe.mpr Cardinal.mk_image_le)

/-- **Bijection Invariance of `add*(ℐ)`**: if `e : α ≃ β` transports an ideal `J` on `Set β` to
`I` on `Set α` via `B ∈ J ↔ e ⁻¹' B ∈ I`, then `addStar J = addStar I`. -/
theorem addStar_congr_equiv {α β : Type u} {I : Order.Ideal (Set α)} {J : Order.Ideal (Set β)}
    (e : α ≃ β) (hIJ : ∀ B : Set β, B ∈ J ↔ e ⁻¹' B ∈ I) :
    addStar J = addStar I := by
  refine le_antisymm (addStar_le_of_equiv e.symm fun A ↦ ?_) (addStar_le_of_equiv e hIJ)
  rw [hIJ (e.symm ⁻¹' A)]
  have hpre : e ⁻¹' (e.symm ⁻¹' A) = A := by ext x; simp
  rw [hpre]

/-- Base-case evaluation on ideals of finite sets: if every `A ∈ I` is finite, then
`addStar I = ⊤`. -/
theorem addStar_eq_top_of_forall_finite {α : Type u} {I : Order.Ideal (Set α)}
    (hfin : ∀ A ∈ I, A.Finite) : addStar I = ⊤ := by
  rw [addStar_def, sInf_eq_top]
  rintro _ ⟨𝒜, ⟨hsub, hex⟩, rfl⟩
  obtain ⟨B, hBI⟩ := I.nonempty
  obtain ⟨A, hA, hinf⟩ := hex B hBI
  exact (hinf (hfin A (hsub hA)).sdiff).elim

end Order.Ideal

/-! ### 4. Continuum Hypothesis Evaluations and Separation Inequalities -/

namespace Cardinal

/-- Because `ℵ₁ ≤ add(𝒩)` holds under standard Lean axioms, any strict upper bound
`add(𝒩) < κ` implies `ℵ₁ < κ`. -/
theorem aleph_one_lt_of_addLebesgueNull_lt {κ : Cardinal.{0}} (h : addLebesgueNull < κ) :
    Cardinal.aleph 1 < κ :=
  aleph_one_le_addLebesgueNull.trans_lt h

/-- Under the Continuum Hypothesis (`𝔠 = ℵ₁`), `addLebesgueNull = ℵ₁`. -/
theorem ContinuumHypothesis.addLebesgueNull_eq_aleph_one (hch : ContinuumHypothesis) :
    addLebesgueNull = Cardinal.aleph 1 :=
  le_antisymm (addLebesgueNull_le_continuum.trans_eq (continuumHypothesis_iff.mp hch))
    aleph_one_le_addLebesgueNull

/-- Under the Continuum Hypothesis (`CH`), the strict inequality `ℵ₁ < 𝔟` fails. -/
theorem ContinuumHypothesis.not_aleph_one_lt_boundingNumber (hch : ContinuumHypothesis) :
    ¬ Cardinal.aleph 1 < boundingNumber := by
  rw [hch.boundingNumber_eq_aleph_one]
  exact lt_irrefl _

/-- Under the Continuum Hypothesis (`CH`), the strict inequality `add(𝒩) < 𝔟` fails. -/
theorem ContinuumHypothesis.not_addLebesgueNull_lt_boundingNumber (hch : ContinuumHypothesis) :
    ¬ addLebesgueNull < boundingNumber :=
  fun h ↦ hch.not_aleph_one_lt_boundingNumber (aleph_one_lt_of_addLebesgueNull_lt h)

/-- The strict inequality `ℵ₁ < 𝔟` refutes the Continuum Hypothesis (`¬ CH`). -/
theorem not_continuumHypothesis_of_aleph_one_lt_boundingNumber
    (h : Cardinal.aleph 1 < boundingNumber) : ¬ ContinuumHypothesis :=
  fun hch ↦ hch.not_aleph_one_lt_boundingNumber h

/-- The strict inequality `add(𝒩) < 𝔟` refutes the Continuum Hypothesis (`¬ CH`). -/
theorem not_continuumHypothesis_of_addLebesgueNull_lt_boundingNumber
    (h : addLebesgueNull < boundingNumber) : ¬ ContinuumHypothesis :=
  fun hch ↦ hch.not_addLebesgueNull_lt_boundingNumber h

end Cardinal
