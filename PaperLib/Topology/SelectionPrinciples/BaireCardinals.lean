module

public import PaperLib.SetTheory.BanachBiorthogonalConsistency.MartinsAxiom
public import PaperLib.SetTheory.Cardinal.ContinuumInvariants
public import PaperLib.Topology.Compactness.Metacompact

/-!
# Dominating Numbers, Baire-Space Thresholds, and Forcing Consequences

Building on `Cardinal.boundingNumber` ($\mathfrak{b}$) from
`PaperLib.SetTheory.Cardinal.ContinuumInvariants`, this module develops the dominating number
$\mathfrak{d}$ (`Cardinal.dominatingNumber`) on $\mathbb{N}^{\mathbb{N}}$ in Lean with standard
axioms, proves sharp `@[simp]` threshold characterizations and universe-polymorphic indexed-family
consequences for both $\mathfrak{b}$ and $\mathfrak{d}$, establishes the unconditional inequalities
$\aleph_0 < \mathfrak{b} \le \mathfrak{d} \le \mathfrak{c}$ together with collapses under the
Continuum Hypothesis ($\mathrm{CH}$) and full Martin's Axiom ($\mathrm{MA}$) and global
everywhere-dominating $\aleph_1$-families when $\mathfrak{d} = \aleph_1$, and proves Hechler's
bounding theorem ($\aleph_1 < \mathfrak{b} \le \mathfrak{d}$) and Martin--Solovay almost-disjoint
coding ($2^{\aleph_0} = 2^{\aleph_1}$) under $\mathrm{MA}(\aleph_1)$.

## Main declarations

- `Topology.IsEventuallyBoundedSeq.of_countable`: dot-notation eventual boundedness of countable
  subsets of $\mathbb{N}^{\mathbb{N}}$.
- `Cardinal.unboundedSeqCards`, `Cardinal.dominatingSeqCards`,
  `Cardinal.boundingNumber_eq_sInf_unboundedSeqCards`, `Cardinal.dominatingNumber`:
  the dominating number $\mathfrak{d}$ on $\mathbb{N}^{\mathbb{N}}$, with `_def`, boundedness,
  nonemptiness, attainment, and upper-bound lemmas.
- `Cardinal.lt_boundingNumber_iff`, `Cardinal.boundingNumber_le_iff`,
  `Cardinal.lt_dominatingNumber_iff`, `Cardinal.dominatingNumber_le_iff`,
  `Cardinal.not_isDominatingSeq_of_card_lt_dominatingNumber`: sharp threshold characterizations.
- `Cardinal.exists_eventually_le_of_mk_lt_boundingNumber`,
  `Cardinal.exists_frequently_lt_of_mk_lt_dominatingNumber`,
  `Cardinal.exists_eventually_le_of_mk_lt_boundingNumber₀`,
  `Cardinal.exists_frequently_lt_of_mk_lt_dominatingNumber₀`: universe-polymorphic and `Type 0`
  indexed-family bounding and non-dominance lemmas.
- `Cardinal.aleph0_lt_boundingNumber`, `Cardinal.boundingNumber_le_dominatingNumber`,
  `Cardinal.dominatingNumber_le_continuum`,
  `Cardinal.ContinuumHypothesis.boundingNumber_eq_aleph_one`,
  `Cardinal.ContinuumHypothesis.dominatingNumber_eq_aleph_one`,
  `Cardinal.exists_forall_le_seq_of_dominatingNumber_eq_aleph_one`: unconditional cardinal bounds,
  $\mathrm{CH}$ collapses, and global everywhere-dominating $\aleph_1$-families.
- `Cardinal.MartinsAxiom.lt_boundingNumber`, `Cardinal.MartinsAxiom.lt_dominatingNumber`,
  `Cardinal.MartinsAxiom.aleph_one_lt_boundingNumber`,
  `Cardinal.MartinsAxiom.aleph_one_lt_dominatingNumber`,
  `Cardinal.MartinsAxiomFull.boundingNumber_eq_continuum`,
  `Cardinal.MartinsAxiomFull.dominatingNumber_eq_continuum`,
  `Cardinal.MartinsAxiom.two_power_aleph0_eq_two_power_aleph_one`: Hechler's bounding theorem and
  Martin--Solovay almost-disjoint coding under Martin's Axiom.

## References

* Javier Casas-de la Rosa, William Chen-Mertens, Sergio Garcia-Balan, *Iterations and unions of
  star selection properties on topological spaces*, arXiv:2210.16638 (2022) (source licensed
  under CC BY 4.0).
-/

public section

universe u

open Filter Set
open scoped Cardinal

/-! ### Dot-notation countable boundedness in Baire space -/

namespace Topology

/-- Every countable subset `B ⊆ (ℕ → ℕ)` of Baire space is eventually bounded. -/
theorem IsEventuallyBoundedSeq.of_countable {B : Set (ℕ → ℕ)} (hB : B.Countable) :
    IsEventuallyBoundedSeq B :=
  Cardinal.isEventuallyBoundedSeq_of_countable hB

end Topology

/-! ### Dominating number $\mathfrak{d}$ and sharp thresholds for $\mathfrak{b}, \mathfrak{d}$ -/

namespace Cardinal

section DefinitionsAndThresholds

/-- The set of cardinalities `#B` of subsets `B ⊆ (ℕ → ℕ)` that are not eventually bounded. -/
def unboundedSeqCards : Set Cardinal.{0} :=
  {κ : Cardinal.{0} | ∃ B : Set (ℕ → ℕ), ¬ Topology.IsEventuallyBoundedSeq B ∧ #B = κ}

/-- Definitional equality unfolding `Cardinal.unboundedSeqCards`. -/
theorem unboundedSeqCards_def :
    unboundedSeqCards =
      {κ : Cardinal.{0} | ∃ B : Set (ℕ → ℕ), ¬ Topology.IsEventuallyBoundedSeq B ∧ #B = κ} := by
  rfl

/-- Membership characterization for `Cardinal.unboundedSeqCards`. -/
@[simp, grind =]
theorem mem_unboundedSeqCards_iff {κ : Cardinal.{0}} :
    κ ∈ unboundedSeqCards ↔ ∃ B : Set (ℕ → ℕ), ¬ Topology.IsEventuallyBoundedSeq B ∧ #B = κ :=
  Iff.rfl

/-- `Cardinal.boundingNumber` equals `sInf Cardinal.unboundedSeqCards`. -/
theorem boundingNumber_eq_sInf_unboundedSeqCards : boundingNumber = sInf unboundedSeqCards :=
  boundingNumber_def

/-- The set of cardinalities `#D` of dominating subsets `D ⊆ (ℕ → ℕ)`. -/
def dominatingSeqCards : Set Cardinal.{0} :=
  {#D | (D : Set (ℕ → ℕ)) (_ : Topology.IsDominatingSeq D)}

/-- Definitional equality unfolding `Cardinal.dominatingSeqCards`. -/
theorem dominatingSeqCards_def :
    dominatingSeqCards = {#D | (D : Set (ℕ → ℕ)) (_ : Topology.IsDominatingSeq D)} := by rfl

/-- Membership characterization for `Cardinal.dominatingSeqCards`. -/
@[simp, grind =]
theorem mem_dominatingSeqCards_iff {κ : Cardinal.{0}} :
    κ ∈ dominatingSeqCards ↔ ∃ D : Set (ℕ → ℕ), Topology.IsDominatingSeq D ∧ #D = κ := by
  simp only [dominatingSeqCards_def, mem_ofPred_eq, exists_prop]

/-- The *dominating number* $\mathfrak{d}$: the minimum cardinality of a dominating subset of
$\mathbb{N}^{\mathbb{N}}$. -/
noncomputable def dominatingNumber : Cardinal.{0} :=
  sInf dominatingSeqCards

/-- Definitional equality unfolding `Cardinal.dominatingNumber`. -/
theorem dominatingNumber_def : dominatingNumber = sInf dominatingSeqCards := by rfl

/-- `Cardinal.unboundedSeqCards` is bounded below in `Cardinal.{0}`. -/
theorem bddBelow_unboundedSeqCards : BddBelow unboundedSeqCards :=
  OrderBot.bddBelow _

/-- `Cardinal.unboundedSeqCards` is nonempty, witnessed by `Set.univ : Set (ℕ → ℕ)`. -/
theorem nonempty_unboundedSeqCards : unboundedSeqCards.Nonempty :=
  ⟨#(Set.univ : Set (ℕ → ℕ)), mem_unboundedSeqCards_iff.mpr
    ⟨Set.univ, Topology.not_isEventuallyBoundedSeq_univ_nat, rfl⟩⟩

/-- `Cardinal.dominatingSeqCards` is bounded below in `Cardinal.{0}`. -/
theorem bddBelow_dominatingSeqCards : BddBelow dominatingSeqCards :=
  OrderBot.bddBelow _

/-- `Cardinal.dominatingSeqCards` is nonempty, witnessed by `Set.univ : Set (ℕ → ℕ)`. -/
theorem nonempty_dominatingSeqCards : dominatingSeqCards.Nonempty :=
  ⟨#(Set.univ : Set (ℕ → ℕ)), mem_dominatingSeqCards_iff.mpr
    ⟨Set.univ, Topology.isDominatingSeq_univ_nat, rfl⟩⟩

/-- `Cardinal.boundingNumber` belongs to `Cardinal.unboundedSeqCards`. -/
theorem boundingNumber_mem_unboundedSeqCards : boundingNumber ∈ unboundedSeqCards :=
  mem_unboundedSeqCards_iff.mpr exists_not_isEventuallyBoundedSeq_card_eq

/-- There exists an unbounded family `B ⊆ (ℕ → ℕ)` of cardinality `#B = boundingNumber`. -/
theorem exists_not_isEventuallyBoundedSeq_card_eq_boundingNumber :
    ∃ B : Set (ℕ → ℕ), ¬ Topology.IsEventuallyBoundedSeq B ∧ #B = boundingNumber :=
  exists_not_isEventuallyBoundedSeq_card_eq

/-- `Cardinal.dominatingNumber` belongs to `Cardinal.dominatingSeqCards`. -/
theorem dominatingNumber_mem_dominatingSeqCards : dominatingNumber ∈ dominatingSeqCards := by
  rw [dominatingNumber_def]
  exact csInf_mem nonempty_dominatingSeqCards

/-- There exists a dominating family `D ⊆ (ℕ → ℕ)` of cardinality `#D = dominatingNumber`. -/
theorem exists_isDominatingSeq_card_eq_dominatingNumber :
    ∃ D : Set (ℕ → ℕ), Topology.IsDominatingSeq D ∧ #D = dominatingNumber :=
  mem_dominatingSeqCards_iff.mp dominatingNumber_mem_dominatingSeqCards

/-- Every dominating subset `D ⊆ (ℕ → ℕ)` satisfies `dominatingNumber ≤ #D`. -/
theorem dominatingNumber_le_of_isDominatingSeq {D : Set (ℕ → ℕ)}
    (hD : Topology.IsDominatingSeq D) : dominatingNumber ≤ #D := by
  rw [dominatingNumber_def]
  exact csInf_le bddBelow_dominatingSeqCards (mem_dominatingSeqCards_iff.mpr ⟨D, hD, rfl⟩)

/-- Sharp strict-lower-bound characterization of `Cardinal.boundingNumber`: `κ < boundingNumber` if
and only if every subset `B ⊆ (ℕ → ℕ)` of cardinality `#B ≤ κ` is eventually bounded. -/
@[simp, grind =]
theorem lt_boundingNumber_iff {κ : Cardinal.{0}} :
    κ < boundingNumber ↔ ∀ B : Set (ℕ → ℕ), #B ≤ κ → Topology.IsEventuallyBoundedSeq B := by
  constructor
  · intro hκ B hB
    by_contra hnot
    exact not_le_of_gt hκ ((boundingNumber_le_of_not_isEventuallyBoundedSeq hnot).trans hB)
  · intro hall
    obtain ⟨B, hnot, hcard⟩ := exists_not_isEventuallyBoundedSeq_card_eq
    by_contra! hle
    exact hnot (hall B (hcard.trans_le hle))

/-- Sharp upper-bound characterization of `Cardinal.boundingNumber`: `boundingNumber ≤ κ` if and
only if there exists `B ⊆ (ℕ → ℕ)` with `#B ≤ κ` that is not eventually bounded. -/
@[simp, grind =]
theorem boundingNumber_le_iff {κ : Cardinal.{0}} :
    boundingNumber ≤ κ ↔ ∃ B : Set (ℕ → ℕ), #B ≤ κ ∧ ¬ Topology.IsEventuallyBoundedSeq B := by
  refine ⟨fun hle ↦ ?_, fun ⟨B, hB, hnot⟩ ↦
    (boundingNumber_le_of_not_isEventuallyBoundedSeq hnot).trans hB⟩
  obtain ⟨B, hnot, hcard⟩ := exists_not_isEventuallyBoundedSeq_card_eq
  exact ⟨B, hcard.le.trans hle, hnot⟩

/-- Sharp strict-lower-bound characterization of `Cardinal.dominatingNumber`: `κ < dominatingNumber`
if and only if no subset `D ⊆ (ℕ → ℕ)` of cardinality `#D ≤ κ` is dominating. -/
@[simp, grind =]
theorem lt_dominatingNumber_iff {κ : Cardinal.{0}} :
    κ < dominatingNumber ↔ ∀ D : Set (ℕ → ℕ), #D ≤ κ → ¬ Topology.IsDominatingSeq D := by
  constructor
  · intro hκ D hD hdom
    exact not_le_of_gt hκ ((dominatingNumber_le_of_isDominatingSeq hdom).trans hD)
  · intro hall
    obtain ⟨D, hdom, hcard⟩ := exists_isDominatingSeq_card_eq_dominatingNumber
    by_contra! hle
    exact hall D (hcard.trans_le hle) hdom

/-- Sharp upper-bound characterization of `Cardinal.dominatingNumber`: `dominatingNumber ≤ κ` if and
only if there exists a dominating subset `D ⊆ (ℕ → ℕ)` with `#D ≤ κ`. -/
@[simp, grind =]
theorem dominatingNumber_le_iff {κ : Cardinal.{0}} :
    dominatingNumber ≤ κ ↔ ∃ D : Set (ℕ → ℕ), #D ≤ κ ∧ Topology.IsDominatingSeq D := by
  refine ⟨fun hle ↦ ?_, fun ⟨D, hD, hdom⟩ ↦
    (dominatingNumber_le_of_isDominatingSeq hdom).trans hD⟩
  obtain ⟨D, hdom, hcard⟩ := exists_isDominatingSeq_card_eq_dominatingNumber
  exact ⟨D, hcard.le.trans hle, hdom⟩

/-- No subset `D ⊆ (ℕ → ℕ)` of cardinality `#D < dominatingNumber` is dominating. -/
theorem not_isDominatingSeq_of_card_lt_dominatingNumber {D : Set (ℕ → ℕ)}
    (hD : #D < dominatingNumber) : ¬ Topology.IsDominatingSeq D :=
  (lt_dominatingNumber_iff.mp hD) D le_rfl

private lemma card_range_lt_of_mk_lt_lift {ι : Type u} {κ : Cardinal.{0}} (f : ι → (ℕ → ℕ))
    (hι : #ι < Cardinal.lift.{u} κ) : #(Set.range f) < κ := by
  have hsurj : Function.Surjective (Set.rangeFactorization f) :=
    fun ⟨_, i, hi⟩ ↦ ⟨i, Subtype.ext hi⟩
  have hle : Cardinal.lift.{u, 0} #(Set.range f) ≤ Cardinal.lift.{0, u} #ι :=
    Cardinal.lift_mk_le_lift_mk_of_surjective hsurj
  rw [Cardinal.lift_uzero] at hle
  exact Cardinal.lift_lt.mp (hle.trans_lt hι)

/-- **Universe-polymorphic bounding lemma**: any indexed family `f : ι → (ℕ → ℕ)` with
`#ι < Cardinal.lift.{u} boundingNumber` admits a common eventual upper bound `g : ℕ → ℕ`. -/
theorem exists_eventually_le_of_mk_lt_boundingNumber {ι : Type u} (f : ι → (ℕ → ℕ))
    (hι : #ι < Cardinal.lift.{u} boundingNumber) :
    ∃ g : ℕ → ℕ, ∀ i : ι, ∀ᶠ n in Filter.atTop, f i n ≤ g n := by
  obtain ⟨g, hg⟩ := Topology.isEventuallyBoundedSeq_iff.mp
    (isEventuallyBoundedSeq_of_card_lt_boundingNumber (card_range_lt_of_mk_lt_lift f hι))
  exact ⟨g, fun i ↦ hg (f i) ⟨i, rfl⟩⟩

/-- **Universe-polymorphic non-dominance lemma**: for any indexed family `f : ι → (ℕ → ℕ)` with
`#ι < Cardinal.lift.{u} dominatingNumber`, there exists `g : ℕ → ℕ` strictly exceeding every `f i`
infinitely often. -/
theorem exists_frequently_lt_of_mk_lt_dominatingNumber {ι : Type u} (f : ι → (ℕ → ℕ))
    (hι : #ι < Cardinal.lift.{u} dominatingNumber) :
    ∃ g : ℕ → ℕ, ∀ i : ι, ∃ᶠ n in Filter.atTop, f i n < g n := by
  obtain ⟨g₀, hg₀⟩ := Topology.not_isDominatingSeq_iff.mp
    (not_isDominatingSeq_of_card_lt_dominatingNumber (card_range_lt_of_mk_lt_lift f hι))
  exact ⟨fun n ↦ g₀ n + 1, fun i ↦ (hg₀ (f i) ⟨i, rfl⟩).mono fun _ hn ↦ Nat.lt_succ_of_le hn⟩

/-- `Type 0` specialization of `Cardinal.exists_eventually_le_of_mk_lt_boundingNumber`. -/
theorem exists_eventually_le_of_mk_lt_boundingNumber₀ {ι : Type} (f : ι → (ℕ → ℕ))
    (hι : #ι < boundingNumber) :
    ∃ g : ℕ → ℕ, ∀ i : ι, ∀ᶠ n in Filter.atTop, f i n ≤ g n :=
  exists_eventually_le_of_mk_lt_boundingNumber f (by simpa using hι)

/-- `Type 0` specialization of `Cardinal.exists_frequently_lt_of_mk_lt_dominatingNumber`. -/
theorem exists_frequently_lt_of_mk_lt_dominatingNumber₀ {ι : Type} (f : ι → (ℕ → ℕ))
    (hι : #ι < dominatingNumber) :
    ∃ g : ℕ → ℕ, ∀ i : ι, ∃ᶠ n in Filter.atTop, f i n < g n :=
  exists_frequently_lt_of_mk_lt_dominatingNumber f (by simpa using hι)

end DefinitionsAndThresholds

/-! ### Unconditional bounds, CH collapses, and everywhere-dominating $\aleph_1$-families -/

section BoundsAndCH

/-- Countable families in $\mathbb{N}^{\mathbb{N}}$ are eventually bounded, so
$\aleph_0 < \mathfrak{b}$. -/
theorem aleph0_lt_boundingNumber : ℵ₀ < boundingNumber :=
  Cardinal.aleph_one_le_iff.mp aleph_one_le_boundingNumber

/-- Unconditional inequality $\mathfrak{b} \le \mathfrak{d}$: every dominating family in
$\mathbb{N}^{\mathbb{N}}$ is unbounded. -/
theorem boundingNumber_le_dominatingNumber : boundingNumber ≤ dominatingNumber := by
  obtain ⟨D, hD, hcard⟩ := exists_isDominatingSeq_card_eq_dominatingNumber
  exact hcard ▸ boundingNumber_le_of_not_isEventuallyBoundedSeq fun hB ↦ hB.not_isDominatingSeq hD

/-- Unconditional upper bound $\mathfrak{d} \le \mathfrak{c}$. -/
theorem dominatingNumber_le_continuum : dominatingNumber ≤ Cardinal.continuum := by
  calc
    dominatingNumber ≤ #(Set.univ : Set (ℕ → ℕ)) :=
      dominatingNumber_le_of_isDominatingSeq Topology.isDominatingSeq_univ_nat
    _ = #(ℕ → ℕ) := Cardinal.mk_univ
    _ = Cardinal.continuum := by simp

/-- Under the Continuum Hypothesis ($\mathfrak{c} = \aleph_1$), $\mathfrak{d} = \aleph_1$. -/
theorem ContinuumHypothesis.dominatingNumber_eq_aleph_one (hCH : ContinuumHypothesis) :
    dominatingNumber = Cardinal.aleph 1 :=
  le_antisymm (dominatingNumber_le_continuum.trans (continuumHypothesis_iff.mp hCH).le)
    (aleph_one_le_boundingNumber.trans boundingNumber_le_dominatingNumber)

/-- Under the Continuum Hypothesis ($\mathfrak{c} = \aleph_1$), $\mathfrak{b} = \aleph_1$. -/
theorem ContinuumHypothesis.boundingNumber_eq_aleph_one (hCH : ContinuumHypothesis) :
    boundingNumber = Cardinal.aleph 1 :=
  le_antisymm (boundingNumber_le_dominatingNumber.trans hCH.dominatingNumber_eq_aleph_one.le)
    aleph_one_le_boundingNumber

/-- Whenever $\mathfrak{d} = \aleph_1$, there exists a family
`d : TopologicalSpace.FirstUncountableOrdinal → (ℕ → ℕ)` indexed by $\omega_1$ that dominates every
sequence `g : ℕ → ℕ` at *all* coordinates (`∀ n, g n ≤ d ξ n`). -/
theorem exists_forall_le_seq_of_dominatingNumber_eq_aleph_one
    (hd : dominatingNumber = Cardinal.aleph 1) :
    ∃ d : TopologicalSpace.FirstUncountableOrdinal → (ℕ → ℕ),
      ∀ g : ℕ → ℕ, ∃ ξ, ∀ n : ℕ, g n ≤ d ξ n := by
  obtain ⟨D, hD, hcard⟩ := exists_isDominatingSeq_card_eq_dominatingNumber
  have hmk_ord : #TopologicalSpace.FirstUncountableOrdinal = (Cardinal.aleph 1 : Cardinal.{1}) := by
    rw [Ordinal.cardinalMk_Iio, Cardinal.card_ord, Cardinal.lift_aleph, Ordinal.lift_one]
  have hmk_prod : #(ULift.{1} ↥D × ULift.{1} ℕ) = (Cardinal.aleph 1 : Cardinal.{1}) := by
    simp only [Cardinal.mk_prod, Cardinal.mk_uLift, hcard, hd, Cardinal.lift_aleph,
      Ordinal.lift_one, Cardinal.mk_nat, Cardinal.lift_aleph0]
    exact Cardinal.mul_eq_left (Cardinal.aleph0_le_aleph 1) (Cardinal.aleph0_le_aleph 1) (by simp)
  obtain ⟨e⟩ := Cardinal.eq.mp (hmk_ord.trans hmk_prod.symm)
  refine ⟨fun ξ n ↦ ((e ξ).1.down : ℕ → ℕ) n + (e ξ).2.down, fun g ↦ ?_⟩
  obtain ⟨f, hfD, hfg⟩ := Topology.isDominatingSeq_iff.mp hD g
  obtain ⟨N, hN⟩ := eventually_atTop.mp hfg
  let C : ℕ := (Finset.range N).sup g
  refine ⟨e.symm (ULift.up ⟨f, hfD⟩, ULift.up C), fun n ↦ ?_⟩
  simp only [Equiv.apply_symm_apply]
  by_cases hn : n < N
  · exact (Finset.le_sup (f := g) (Finset.mem_range.mpr hn)).trans (Nat.le_add_left C (f n))
  · exact (hN n (not_lt.mp hn)).le.trans (Nat.le_add_right (f n) C)

end BoundsAndCH

/-! ### Hechler's poset and Martin--Solovay almost-disjoint coding under Martin's Axiom -/

section MartinsAxiomConsequences

/-- Downward universe transfer for `Cardinal.MartinsAxiom`: if `MA(lift.{u} κ)` holds in `Type u`
for `κ : Cardinal.{0}`, then `MA(κ)` holds in `Type 0`. -/
private lemma martinsAxiom_zero_of_lift {κ : Cardinal.{0}}
    (hMA : MartinsAxiom (Cardinal.lift.{u} κ)) : MartinsAxiom κ := by
  rw [martinsAxiom_iff] at hMA ⊢
  intro P _ hne hccc 𝒟₀ hdense₀ hmk₀
  let instPre : Preorder (ULift.{u} P) := Preorder.lift ULift.down
  obtain ⟨p₀⟩ := hne
  have instNe : Nonempty (ULift.{u} P) := ⟨ULift.up p₀⟩
  have hccc' : Order.HasCountableChainCondition (ULift.{u} P) := ⟨fun A hA ↦ by
    have hA_down : Order.IsForcingAntichain (ULift.down '' A) := by
      rw [Order.isForcingAntichain_iff]
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne_xy
      rw [Order.incompatible_iff]
      intro hcompat
      obtain ⟨r, hr₁, hr₂⟩ := Order.compatible_iff.mp hcompat
      exact Order.incompatible_iff.mp
        (Order.isForcingAntichain_iff.mp hA hx hy
          (fun hxy ↦ hne_xy (congrArg ULift.down hxy)))
        (Order.compatible_iff.mpr ⟨ULift.up r, hr₁, hr₂⟩)
    have hpre := (hccc.countable_of_isForcingAntichain hA_down).preimage ULift.down_injective
    rwa [Set.preimage_image_eq A ULift.down_injective] at hpre⟩
  let φ : ULift.{u} ↥𝒟₀ → Set (ULift.{u} P) := fun d ↦ ULift.down ⁻¹' d.down.val
  let 𝒟 : Set (Set (ULift.{u} P)) := Set.range φ
  have hdense : ∀ D ∈ 𝒟, Order.IsDenseSet D := by
    rintro _ ⟨⟨⟨D, hD⟩⟩, rfl⟩
    rw [Order.isDenseSet_iff]
    rintro ⟨p⟩
    obtain ⟨q, hqD, hqp⟩ := Order.isDenseSet_iff.mp (hdense₀ D hD) p
    exact ⟨ULift.up q, hqD, hqp⟩
  have hmk : #𝒟 ≤ Cardinal.lift.{u} κ := by
    calc
      #𝒟 ≤ #(ULift.{u} ↥𝒟₀) := Cardinal.mk_range_le
      _ = Cardinal.lift.{u} #𝒟₀ := Cardinal.mk_uLift _
      _ ≤ Cardinal.lift.{u} κ := Cardinal.lift_le.mpr hmk₀
  obtain ⟨G', hG'⟩ := hMA (ULift.{u} P) hccc' 𝒟 hdense hmk
  have hF : Order.IsPFilter (ULift.down '' (G' : Set (ULift.{u} P))) :=
    Order.IsPFilter.of_def
      (by obtain ⟨⟨p⟩, hp⟩ := G'.nonempty; exact ⟨p, ⟨p⟩, hp, rfl⟩)
      (by
        rintro _ ⟨⟨p⟩, hpG', rfl⟩ _ ⟨⟨q⟩, hqG', rfl⟩
        obtain ⟨⟨r⟩, hrG', hrp, hrq⟩ := G'.directed (ULift.up p) hpG' (ULift.up q) hqG'
        exact ⟨r, ⟨⟨r⟩, hrG', rfl⟩, hrp, hrq⟩)
      (fun {_ y} hxy ⟨⟨_⟩, hpG', rfl⟩ ↦
        ⟨ULift.up y, Order.PFilter.mem_of_le hxy hpG', rfl⟩)
  let G : Order.PFilter P := hF.toPFilter
  have hmemG : ∀ {p : P}, ULift.up p ∈ G' → p ∈ G := fun {p} hpG' ↦
    show p ∈ ULift.down '' (G' : Set (ULift.{u} P)) from ⟨ULift.up p, hpG', rfl⟩
  refine ⟨G, Order.PFilter.isGeneric_iff.mpr fun D hD ↦ ?_⟩
  obtain ⟨⟨p⟩, hpD, hpG'⟩ :=
    Order.PFilter.isGeneric_iff.mp hG' (ULift.down ⁻¹' D) ⟨ULift.up ⟨D, hD⟩, rfl⟩
  exact ⟨p, hpD, hmemG hpG'⟩

/-- Condition in Hechler's dominating/bounding poset: a finite sequence `stem : List ℕ` together
with a finite side-restraint `side : Finset (ℕ → ℕ)` of sequences to bound from now on. -/
private structure HechlerCond : Type where
  stem : List ℕ
  side : Finset (ℕ → ℕ)

private instance : Preorder HechlerCond where
  le q p := p.stem <+: q.stem ∧ p.side ⊆ q.side ∧
    ∀ (n : ℕ) (hn : n < q.stem.length), p.stem.length ≤ n → ∀ f ∈ p.side, f n ≤ q.stem[n]'hn
  le_refl p :=
    ⟨List.prefix_refl p.stem, Finset.Subset.rfl, fun _ hn hle ↦ absurd hn (not_lt.mpr hle)⟩
  le_trans r q p hrq hqp :=
    ⟨hqp.1.trans hrq.1, hqp.2.1.trans hrq.2.1, fun n hnr hle f hf ↦ by
      by_cases hnq : n < q.stem.length
      · rw [← hrq.1.getElem hnq]
        exact hqp.2.2 n hnq hle f hf
      · exact hrq.2.2 n hnr (not_lt.mp hnq) f (hqp.2.1 hf)⟩

private instance : Nonempty HechlerCond :=
  ⟨⟨[], ∅⟩⟩

private lemma hasKnasterCondition_hechlerCond : Order.HasKnasterCondition HechlerCond :=
  ⟨fun U hU ↦ by
    obtain ⟨s, hV_unc⟩ := Set.exists_uncountable_fiber_of_countable hU HechlerCond.stem
    refine ⟨{p ∈ U | p.stem = s}, sep_subset _ _, hV_unc, fun p hp q hq _ ↦ ?_⟩
    classical
    refine Order.compatible_iff.mpr ⟨⟨s, p.side ∪ q.side⟩,
      ⟨hp.2 ▸ List.prefix_refl s, Finset.subset_union_left,
        fun _ hn hle ↦ absurd hn (not_lt.mpr (hp.2 ▸ hle))⟩,
      ⟨hq.2 ▸ List.prefix_refl s, Finset.subset_union_right,
        fun _ hn hle ↦ absurd hn (not_lt.mpr (hq.2 ▸ hle))⟩⟩⟩

private lemma isEventuallyBoundedSeq_of_martinsAxiom {κ : Cardinal.{0}} (hMA : MartinsAxiom κ)
    {B : Set (ℕ → ℕ)} (hB : #B ≤ κ) : Topology.IsEventuallyBoundedSeq B := by
  rcases le_or_gt κ ℵ₀ with hκ0 | hκ_gt
  · exact Topology.IsEventuallyBoundedSeq.of_countable
      (Cardinal.le_aleph0_iff_set_countable.mp (hB.trans hκ0))
  · rw [Topology.isEventuallyBoundedSeq_iff]
    let D_fun : ↥B → Set HechlerCond := fun f ↦ {p | f.val ∈ p.side}
    let D_len : ℕ → Set HechlerCond := fun m ↦ {p | m < p.stem.length}
    let 𝒟 : Set (Set HechlerCond) := Set.range D_fun ∪ Set.range D_len
    have hdense : ∀ D ∈ 𝒟, Order.IsDenseSet D := by
      rintro D (⟨f, rfl⟩ | ⟨m, rfl⟩)
      · rw [Order.isDenseSet_iff]
        intro p
        classical
        exact ⟨⟨p.stem, insert f.val p.side⟩, Finset.mem_insert_self f.val p.side,
          List.prefix_refl p.stem, Finset.subset_insert f.val p.side,
          fun _ hn hle ↦ absurd hn (not_lt.mpr hle)⟩
      · rw [Order.isDenseSet_iff]
        intro p
        let ext : List ℕ :=
          List.ofFn (fun i : Fin (m + 1) ↦ p.side.sup (fun h ↦ h (p.stem.length + i.val)))
        have hlen : m < (p.stem ++ ext).length := by
          rw [List.length_append, List.length_ofFn]
          omega
        refine ⟨⟨p.stem ++ ext, p.side⟩, hlen,
          List.prefix_append p.stem ext, Finset.Subset.rfl, fun n hn hle f hf ↦ ?_⟩
        rw [List.getElem_append_right hle]
        simp only [ext, List.getElem_ofFn, Nat.add_sub_of_le hle]
        exact Finset.le_sup (f := fun h : ℕ → ℕ ↦ h n) hf
    have hmk : #𝒟 ≤ κ := by
      calc
        #𝒟 ≤ #(Set.range D_fun) + #(Set.range D_len) := Cardinal.mk_union_le _ _
        _ ≤ #B + #ℕ := add_le_add Cardinal.mk_range_le Cardinal.mk_range_le
        _ ≤ κ + ℵ₀ := add_le_add hB (by simp)
        _ = κ := Cardinal.add_eq_left hκ_gt.le hκ_gt.le
    obtain ⟨G, hG⟩ := (martinsAxiom_iff.mp hMA) HechlerCond
      hasKnasterCondition_hechlerCond.hasCountableChainCondition 𝒟 hdense hmk
    have hex : ∀ n : ℕ, ∃ p ∈ G, n < p.stem.length := fun n ↦ by
      obtain ⟨p, hpn, hpG⟩ := Order.PFilter.isGeneric_iff.mp hG (D_len n) (Or.inr ⟨n, rfl⟩)
      exact ⟨p, hpG, hpn⟩
    let g : ℕ → ℕ := fun n ↦ (hex n).choose.stem[n]'((hex n).choose_spec.2)
    have hg_eq : ∀ p ∈ G, ∀ (n : ℕ) (hn : n < p.stem.length), g n = p.stem[n]'hn := by
      intro p hpG n hn
      let p₀ := (hex n).choose
      have hp₀G : p₀ ∈ G := (hex n).choose_spec.1
      have hnp₀ : n < p₀.stem.length := (hex n).choose_spec.2
      obtain ⟨r, -, hrp₀, hrp⟩ := G.directed p₀ hp₀G p hpG
      have h₁ : p₀.stem[n]'hnp₀ = r.stem[n]'(lt_of_lt_of_le hnp₀ hrp₀.1.length_le) :=
        hrp₀.1.getElem hnp₀
      have h₂ : p.stem[n]'hn = r.stem[n]'(lt_of_lt_of_le hn hrp.1.length_le) :=
        hrp.1.getElem hn
      exact h₁.trans h₂.symm
    refine ⟨g, fun f hfB ↦ ?_⟩
    obtain ⟨p, hfp, hpG⟩ :=
      Order.PFilter.isGeneric_iff.mp hG (D_fun ⟨f, hfB⟩) (Or.inl ⟨⟨f, hfB⟩, rfl⟩)
    refine eventually_atTop.mpr ⟨p.stem.length, fun n hn ↦ ?_⟩
    obtain ⟨q, hqG, hnq⟩ := hex n
    obtain ⟨r, hrG, hrp, hrq⟩ := G.directed p hpG q hqG
    have hnr : n < r.stem.length := lt_of_lt_of_le hnq hrq.1.length_le
    rw [hg_eq r hrG n hnr]
    exact hrp.2.2 n hnr hn f hfp

/-- **Hechler's Bounding Theorem**: if `MA(lift.{u} κ)` holds for `κ : Cardinal.{0}`, then
`κ < boundingNumber`. -/
theorem MartinsAxiom.lt_boundingNumber {κ : Cardinal.{0}}
    (hMA : MartinsAxiom (Cardinal.lift.{u} κ)) : κ < boundingNumber :=
  lt_boundingNumber_iff.mpr fun _ hB ↦
    isEventuallyBoundedSeq_of_martinsAxiom (martinsAxiom_zero_of_lift hMA) hB

/-- **Hechler's Dominating Bound**: if `MA(lift.{u} κ)` holds for `κ : Cardinal.{0}`, then
`κ < dominatingNumber`. -/
theorem MartinsAxiom.lt_dominatingNumber {κ : Cardinal.{0}}
    (hMA : MartinsAxiom (Cardinal.lift.{u} κ)) : κ < dominatingNumber :=
  (hMA.lt_boundingNumber).trans_le boundingNumber_le_dominatingNumber

/-- **Hechler's Theorem at $\aleph_1$ ($\mathfrak{b} > \aleph_1$)**: under `MA(ℵ₁)`, the bounding
number strictly exceeds $\aleph_1$. -/
theorem MartinsAxiom.aleph_one_lt_boundingNumber
    (hMA : MartinsAxiom (Cardinal.aleph 1 : Cardinal.{u})) :
    Cardinal.aleph 1 < boundingNumber := by
  have hMA' : MartinsAxiom (Cardinal.lift.{u} (Cardinal.aleph 1 : Cardinal.{0})) := by
    simpa only [Cardinal.lift_aleph, Ordinal.lift_one] using hMA
  exact hMA'.lt_boundingNumber

/-- **Hechler's Theorem at $\aleph_1$ ($\mathfrak{d} > \aleph_1$)**: under `MA(ℵ₁)`, the dominating
number strictly exceeds $\aleph_1$. -/
theorem MartinsAxiom.aleph_one_lt_dominatingNumber
    (hMA : MartinsAxiom (Cardinal.aleph 1 : Cardinal.{u})) :
    Cardinal.aleph 1 < dominatingNumber :=
  hMA.aleph_one_lt_boundingNumber.trans_le boundingNumber_le_dominatingNumber

/-- Under full Martin's Axiom (`MA`), $\mathfrak{b} = \mathfrak{c}$. -/
theorem MartinsAxiomFull.boundingNumber_eq_continuum (hMA : MartinsAxiomFull.{u}) :
    boundingNumber = Cardinal.continuum := by
  refine le_antisymm (boundingNumber_le_dominatingNumber.trans dominatingNumber_le_continuum) ?_
  by_contra! hlt
  have hlt_u : Cardinal.lift.{u} boundingNumber < Cardinal.continuum.{u} := by
    simpa only [Cardinal.lift_continuum] using Cardinal.lift_lt.mpr hlt
  exact lt_irrefl boundingNumber
    ((martinsAxiomFull_iff.mp hMA) (Cardinal.lift.{u} boundingNumber) hlt_u).lt_boundingNumber

/-- Under full Martin's Axiom (`MA`), $\mathfrak{d} = \mathfrak{c}$. -/
theorem MartinsAxiomFull.dominatingNumber_eq_continuum (hMA : MartinsAxiomFull.{u}) :
    dominatingNumber = Cardinal.continuum :=
  le_antisymm dominatingNumber_le_continuum
    (hMA.boundingNumber_eq_continuum.symm.le.trans boundingNumber_le_dominatingNumber)

/-- Condition in the Martin--Solovay almost-disjoint coding poset associated to `X : Set I`: a
finite commitment `stem : Finset ℕ` together with a finite restraint `restraint : Finset ↥X`. -/
private structure ADCodeCond {I : Type} (X : Set I) : Type where
  stem : Finset ℕ
  restraint : Finset ↥X

@[instance_reducible]
private def adCodePreorder {I : Type} (A : I → Set ℕ) (X : Set I) : Preorder (ADCodeCond X) where
  le q p := p.stem ⊆ q.stem ∧ p.restraint ⊆ q.restraint ∧
    ∀ n ∈ q.stem, n ∉ p.stem → ∀ x ∈ p.restraint, n ∉ A x.val
  le_refl _ := ⟨Finset.Subset.rfl, Finset.Subset.rfl, fun _ h1 h2 ↦ absurd h1 h2⟩
  le_trans r q p hrq hqp :=
    ⟨hqp.1.trans hrq.1, hqp.2.1.trans hrq.2.1, fun n hnr hnp x hxp ↦
      if hnq : n ∈ q.stem then hqp.2.2 n hnq hnp x hxp
      else hrq.2.2 n hnr hnq x (hqp.2.1 hxp)⟩

private lemma exists_ad_code_of_martinsAxiom_aleph_one
    (hMA : MartinsAxiom (Cardinal.aleph 1 : Cardinal.{0}))
    {I : Type} (hI : #I = Cardinal.aleph 1) {A : I → Set ℕ}
    (hA_inf : ∀ i, (A i).Infinite) (hA_ad : ∀ ⦃i j⦄, i ≠ j → (A i ∩ A j).Finite)
    (X : Set I) : ∃ S : Set ℕ, ∀ i : I, i ∈ X ↔ (S ∩ A i).Finite := by
  let _instPre : Preorder (ADCodeCond X) := adCodePreorder A X
  let _instNe : Nonempty (ADCodeCond X) := ⟨⟨∅, ∅⟩⟩
  have hK : Order.HasKnasterCondition (ADCodeCond X) := ⟨fun U hU ↦ by
    obtain ⟨s, hV_unc⟩ := Set.exists_uncountable_fiber_of_countable hU ADCodeCond.stem
    refine ⟨{p ∈ U | p.stem = s}, sep_subset _ _, hV_unc, fun p hp q hq _ ↦ ?_⟩
    classical
    exact Order.compatible_iff.mpr ⟨⟨s, p.restraint ∪ q.restraint⟩,
      ⟨hp.2 ▸ Finset.Subset.rfl, Finset.subset_union_left, fun _ h1 h2 ↦ absurd (hp.2 ▸ h1) h2⟩,
      ⟨hq.2 ▸ Finset.Subset.rfl, Finset.subset_union_right, fun _ h1 h2 ↦ absurd (hq.2 ▸ h1) h2⟩⟩⟩
  let D_res : ↥X → Set (ADCodeCond X) := fun x ↦ {p | x ∈ p.restraint}
  let D_hit : ↥(Xᶜ) × ℕ → Set (ADCodeCond X) :=
    fun ⟨y, m⟩ ↦ {p | ∃ n ∈ p.stem, m ≤ n ∧ n ∈ A y.val}
  let 𝒟 : Set (Set (ADCodeCond X)) := Set.range D_res ∪ Set.range D_hit
  have hdense : ∀ D ∈ 𝒟, Order.IsDenseSet D := by
    rintro D (⟨x, rfl⟩ | ⟨⟨y, m⟩, rfl⟩)
    · rw [Order.isDenseSet_iff]
      intro p
      classical
      exact ⟨⟨p.stem, insert x p.restraint⟩, Finset.mem_insert_self x p.restraint,
        Finset.Subset.rfl, Finset.subset_insert x p.restraint, fun _ h1 h2 ↦ absurd h1 h2⟩
    · rw [Order.isDenseSet_iff]
      intro p
      have hbad_fin : (Set.Iio m ∪ ⋃ x ∈ p.restraint, (A y.val ∩ A x.val)).Finite :=
        (Set.finite_Iio m).union (p.restraint.finite_toSet.biUnion fun x _ ↦
          hA_ad fun hyx ↦ y.property (hyx ▸ x.property))
      obtain ⟨n, hnAy, hn_not⟩ := ((hA_inf y.val).sdiff hbad_fin).nonempty
      simp only [mem_union, mem_Iio, mem_iUnion, mem_inter_iff, exists_prop, not_or, not_lt,
        not_exists, not_and] at hn_not
      classical
      refine ⟨⟨insert n p.stem, p.restraint⟩,
        ⟨n, Finset.mem_insert_self n p.stem, hn_not.1, hnAy⟩,
        Finset.subset_insert n p.stem, Finset.Subset.rfl, fun k hk_ins hk_not x hxp ↦ ?_⟩
      obtain rfl : k = n := (Finset.mem_insert.mp hk_ins).resolve_right hk_not
      exact hn_not.2 x hxp hnAy
  have hX_le : #↥X ≤ Cardinal.aleph 1 :=
    (Cardinal.mk_subtype_le (· ∈ X)).trans_eq hI
  have hXc_le : #(↥(Xᶜ) × ℕ) ≤ Cardinal.aleph 1 := by
    simp only [Cardinal.mk_prod, Cardinal.mk_nat, Cardinal.lift_id]
    calc
      #↥(Xᶜ) * ℵ₀ ≤ #I * ℵ₀ := mul_le_mul' (Cardinal.mk_subtype_le (· ∈ Xᶜ)) le_rfl
      _ = Cardinal.aleph 1 * ℵ₀ := by rw [hI]
      _ = Cardinal.aleph 1 := Cardinal.mul_eq_left (Cardinal.aleph0_le_aleph 1)
        (Cardinal.aleph0_le_aleph 1) (by simp)
  have hmk : #𝒟 ≤ Cardinal.aleph 1 := by
    calc
      #𝒟 ≤ #(Set.range D_res) + #(Set.range D_hit) := Cardinal.mk_union_le _ _
      _ ≤ #↥X + #(↥(Xᶜ) × ℕ) := add_le_add Cardinal.mk_range_le Cardinal.mk_range_le
      _ ≤ Cardinal.aleph 1 + Cardinal.aleph 1 := add_le_add hX_le hXc_le
      _ = Cardinal.aleph 1 := Cardinal.add_eq_self (Cardinal.aleph0_le_aleph 1)
  obtain ⟨G, hG⟩ :=
    (martinsAxiom_iff.mp hMA) (ADCodeCond X) hK.hasCountableChainCondition 𝒟 hdense hmk
  let S : Set ℕ := ⋃ p ∈ (G : Set (ADCodeCond X)), (p.stem : Set ℕ)
  refine ⟨S, fun i ↦ ⟨fun hiX ↦ ?_, fun hfin ↦ by_contra fun hiX ↦ ?_⟩⟩
  · obtain ⟨p, hpi, hpG⟩ :=
      Order.PFilter.isGeneric_iff.mp hG (D_res ⟨i, hiX⟩) (Or.inl ⟨⟨i, hiX⟩, rfl⟩)
    refine p.stem.finite_toSet.subset fun n ⟨hnS, hnAi⟩ ↦ ?_
    obtain ⟨q, hqG, hnq⟩ := mem_iUnion₂.mp hnS
    obtain ⟨r, -, hrp, hrq⟩ := G.directed p hpG q hqG
    exact by_contra fun hnp ↦ hrp.2.2 n (hrq.1 hnq) hnp ⟨i, hiX⟩ hpi hnAi
  · refine (Set.infinite_of_forall_exists_gt fun m ↦ ?_) hfin
    obtain ⟨p, ⟨n, hn_stem, hmn, hnAi⟩, hpG⟩ := Order.PFilter.isGeneric_iff.mp hG
      (D_hit (⟨i, hiX⟩, m + 1)) (Or.inr ⟨(⟨i, hiX⟩, m + 1), rfl⟩)
    exact ⟨n, ⟨mem_biUnion hpG hn_stem, hnAi⟩, Nat.lt_of_succ_le hmn⟩

/-- **Martin--Solovay Almost-Disjoint Coding Theorem**: under `MA(ℵ₁)`,
$2^{\aleph_0} = 2^{\aleph_1}$. -/
theorem MartinsAxiom.two_power_aleph0_eq_two_power_aleph_one
    (hMA : MartinsAxiom (Cardinal.aleph 1 : Cardinal.{u})) :
    (2 : Cardinal.{0}) ^ ℵ₀ = (2 : Cardinal.{0}) ^ Cardinal.aleph 1 := by
  have hMA₀ : MartinsAxiom (Cardinal.aleph 1 : Cardinal.{0}) := by
    refine martinsAxiom_zero_of_lift.{u} ?_
    simpa only [Cardinal.lift_aleph, Ordinal.lift_one] using hMA
  refine le_antisymm (Cardinal.power_le_power_left (by norm_num) (Cardinal.aleph0_le_aleph 1)) ?_
  let I : Type := (Cardinal.aleph 1 : Cardinal.{0}).out
  have hI : #I = Cardinal.aleph 1 := Cardinal.mk_out _
  have hle_cont : #I ≤ #(ℕ → Bool) := by
    rw [hI, show #(ℕ → Bool) = Cardinal.continuum.{0} by simp]
    exact Cardinal.aleph_one_le_continuum
  obtain ⟨emb⟩ := (Cardinal.le_def I (ℕ → Bool)).mp hle_cont
  let A : I → Set ℕ := fun i ↦ Topology.treeBranchSet (emb i)
  have hA_inf : ∀ i, (A i).Infinite := fun i ↦ Topology.treeBranchSet_infinite (emb i)
  have hA_ad : ∀ ⦃i j⦄, i ≠ j → (A i ∩ A j).Finite :=
    fun _ _ hij ↦ Topology.treeBranchSet_inter_finite (emb.injective.ne hij)
  choose code hcode using exists_ad_code_of_martinsAxiom_aleph_one hMA₀ hI hA_inf hA_ad
  have hinj : Function.Injective code := fun X Y hXY ↦
    Set.ext fun i ↦ by rw [hcode X i, hXY, ← hcode Y i]
  calc
    (2 : Cardinal.{0}) ^ Cardinal.aleph 1 = (2 : Cardinal.{0}) ^ #I := by rw [hI]
    _ = #(Set I) := (Cardinal.mk_set).symm
    _ ≤ #(Set ℕ) := Cardinal.mk_le_of_injective hinj
    _ = (2 : Cardinal.{0}) ^ ℵ₀ := by rw [Cardinal.mk_set, Cardinal.mk_nat]

end MartinsAxiomConsequences

end Cardinal

end
