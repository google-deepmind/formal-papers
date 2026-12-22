module

public import PaperLib.Order.BooleanAlgebra.CardinalInvariants
public import PaperLib.Order.BooleanAlgebra.Homogeneous
public import PaperLib.Topology.SelectionPrinciples.MrowkaIsbell
public import PaperLib.Topology.SelectionPrinciples.QuasiNormal

/-!
# Combinatorial Continuum Invariants and Rothberger Gaps on $\mathcal{P}(\omega)/\mathrm{fin}$

This module formalizes the classical combinatorial continuum invariants between $\aleph_1$ and the
continuum $\mathfrak{c} = 2^{\aleph_0}$, their standard Lean axioms diagonalization bounds, their
intrinsic
identifications on the quotient Boolean algebra $\mathcal{P}(\omega)/\mathrm{fin}$, and
Rothberger's Gap Theorem (1941):

1. **Splitting families on $\mathbb{N}$**: `Set.IsNatSplittingFamily` characterizes families
   $\mathcal{S} \subseteq \mathcal{P}(\mathbb{N})$ splitting every infinite subset $X \subseteq
   \mathbb{N}$ into infinite pieces $X \cap Y$ and $X \setminus Y$, with `_def`/`_iff` API,
   monotonicity, and positive/negative witnesses (`Set.isNatSplittingFamily_univ`,
   `Set.not_isNatSplittingFamily_empty`, `Set.not_isNatSplittingFamily_even_odd`).
2. **Classical continuum invariants $\mathfrak{b}, \mathfrak{a}, \mathfrak{s}$**:
   `Cardinal.boundingNumber` ($\mathfrak{b}$), `Cardinal.almostDisjointnessNumber` ($\mathfrak{a}$),
   and `Cardinal.splittingNumber` ($\mathfrak{s}$) in `Cardinal.{0}`, together with witness bounds,
   attainment (`exists_*_card_eq`), and lower-bound characterizations (`le_*_iff`).
3. **Countable diagonalization and continuum bounds (under standard Lean axioms)**:
   $\aleph_1 \le \mathfrak{b}, \mathfrak{a}, \mathfrak{s} \le \mathfrak{c}$, reusing
   `Topology.IsEventuallyBoundedSeq` (`PaperLib.Topology.SelectionPrinciples.QuasiNormal`) and
   `Topology.continuumMadFamily` / `Topology.baireToContinuumMadFamily`
   (`PaperLib.Topology.SelectionPrinciples.MrowkaIsbell`).
4. **Identifications on $\mathcal{P}(\omega)/\mathrm{fin}$**:
   quotient characterizations for `(Order.Ideal.finiteIdeal α).BooleanQuotient`, followed by
   $\mathfrak{a}(\mathcal{P}(\omega)/\mathrm{fin}) = \mathfrak{a}$
   (`BooleanAlgebra.partitionNumber_pomegaFin_eq`),
   $\mathfrak{s}(\mathcal{P}(\omega)/\mathrm{fin}) = \mathfrak{s}$
   (`BooleanAlgebra.splittingNumber_pomegaFin_eq`), and
   $\aleph_1 \le \mathfrak{p}(\mathcal{P}(\omega)/\mathrm{fin}) \le \mathfrak{a}$
   (`BooleanAlgebra.aleph_one_le_pseudointersectionNumber_pomegaFin`,
   `BooleanAlgebra.pseudointersectionNumber_pomegaFin_le_almostDisjointnessNumber`).
5. **Rothberger's Gap Theorem (1941)**: existence of a Rothberger gap in
   $\mathcal{P}(\omega)/\mathrm{fin}$ (`BooleanAlgebra.hasRothbergerGap_pomegaFin`), the identity
   $\mathfrak{b}(\mathcal{P}(\omega)/\mathrm{fin}) = \mathfrak{b}$
   (`BooleanAlgebra.rothbergerGapNumber_pomegaFin_eq`), lower-bound sharpness for arbitrary
   Rothberger gaps (`BooleanAlgebra.boundingNumber_le_of_isRothbergerGap_pomegaFin`), and exact
   cardinal attainment (`BooleanAlgebra.exists_isRothbergerGap_pomegaFin_card_eq_boundingNumber`).

## Main declarations

- `Set.IsNatSplittingFamily`, `Set.isNatSplittingFamily_def`, `Set.isNatSplittingFamily_iff`,
  `Set.IsNatSplittingFamily.mono`, `Set.isNatSplittingFamily_univ`,
  `Set.not_isNatSplittingFamily_empty`, `Set.isNatSplittingFamily_coinfinite_iff`
- `Cardinal.boundingNumber`, `Cardinal.boundingNumber_def`,
  `Cardinal.boundingNumber_le_of_not_isEventuallyBoundedSeq`,
  `Cardinal.isEventuallyBoundedSeq_of_card_lt_boundingNumber`,
  `Cardinal.exists_not_isEventuallyBoundedSeq_card_eq`, `Cardinal.le_boundingNumber_iff`
- `Cardinal.almostDisjointnessNumber`, `Cardinal.almostDisjointnessNumber_def`,
  `Cardinal.almostDisjointnessNumber_le_of_isMaximalAlmostDisjointFamily`,
  `Cardinal.exists_isMaximalAlmostDisjointFamily_card_eq`,
  `Cardinal.le_almostDisjointnessNumber_iff`
- `Cardinal.splittingNumber`, `Cardinal.splittingNumber_def`,
  `Cardinal.splittingNumber_le_of_isNatSplittingFamily`,
  `Cardinal.exists_isNatSplittingFamily_card_eq`, `Cardinal.le_splittingNumber_iff`
- `Cardinal.isEventuallyBoundedSeq_of_countable`, `Cardinal.aleph_one_le_boundingNumber`,
  `Cardinal.boundingNumber_le_continuum`, `Cardinal.not_isMaximalAlmostDisjointFamily_of_countable`,
  `Cardinal.aleph_one_le_almostDisjointnessNumber`, `Cardinal.mk_continuumMadFamily`,
  `Cardinal.almostDisjointnessNumber_le_continuum`,
  `Cardinal.not_isNatSplittingFamily_of_countable`, `Cardinal.aleph_one_le_splittingNumber`,
  `Cardinal.splittingNumber_le_continuum`
- `Order.Ideal.mkBooleanQuotient_finiteIdeal_ne_bot_iff`,
  `Order.Ideal.mkBooleanQuotient_finiteIdeal_le_iff`,
  `Order.Ideal.disjoint_mkBooleanQuotient_finiteIdeal_iff`
- `BooleanAlgebra.partitionNumber_pomegaFin_eq`, `BooleanAlgebra.splittingNumber_pomegaFin_eq`,
  `BooleanAlgebra.aleph_one_le_pseudointersectionNumber_pomegaFin`,
  `BooleanAlgebra.pseudointersectionNumber_pomegaFin_le_almostDisjointnessNumber`
- `BooleanAlgebra.boundingNumber_le_of_isRothbergerGap_pomegaFin`,
  `BooleanAlgebra.hasRothbergerGap_pomegaFin`, `BooleanAlgebra.rothbergerGapNumber_pomegaFin_eq`,
  `BooleanAlgebra.exists_isRothbergerGap_pomegaFin_card_eq_boundingNumber`
- Positive & negative witnesses: `Topology.not_isEventuallyBoundedSeq_univ_nat`,
  `Topology.isEventuallyBoundedSeq_range_add_nat`,
  `Topology.not_isMaximalAlmostDisjointFamily_singleton_univ`,
  `Set.isNatSplittingFamily_setOf_infinite`, `Set.not_isNatSplittingFamily_even_odd`

## References

* Mario Jardón Santos, *A note on infinite partitions of free products of Boolean algebras*,
  arXiv:2202.13451 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function Set
open scoped Cardinal

/-! ### Splitting families on `ℕ` -/

namespace Set

section SplittingFamilies

/-- A family `S : Set (Set ℕ)` is **splitting** on `ℕ` if for every infinite subset `X : Set ℕ`
there exists `Y ∈ S` such that both `X ∩ Y` and `X \ Y` are infinite. -/
def IsNatSplittingFamily (S : Set (Set ℕ)) : Prop :=
  ∀ X : Set ℕ, X.Infinite → ∃ Y ∈ S, (X ∩ Y).Infinite ∧ (X \ Y).Infinite

/-- Definitional formula for `Set.IsNatSplittingFamily`. -/
theorem isNatSplittingFamily_def (S : Set (Set ℕ)) :
    IsNatSplittingFamily S =
      (∀ X : Set ℕ, X.Infinite → ∃ Y ∈ S, (X ∩ Y).Infinite ∧ (X \ Y).Infinite) :=
  rfl

/-- Characterization of `Set.IsNatSplittingFamily`. -/
@[simp, grind =]
theorem isNatSplittingFamily_iff (S : Set (Set ℕ)) :
    IsNatSplittingFamily S ↔
      ∀ X : Set ℕ, X.Infinite → ∃ Y ∈ S, (X ∩ Y).Infinite ∧ (X \ Y).Infinite :=
  Iff.rfl

/-- Every superset of a splitting family on `ℕ` is a splitting family on `ℕ`. -/
theorem IsNatSplittingFamily.mono {S T : Set (Set ℕ)} (hS : IsNatSplittingFamily S)
    (hST : S ⊆ T) : IsNatSplittingFamily T :=
  fun X hX ↦ let ⟨Y, hYS, hXY⟩ := hS X hX; ⟨Y, hST hYS, hXY⟩

/-- Restricting a family `S : Set (Set ℕ)` to its infinite and coinfinite members preserves the
splitting property. -/
theorem isNatSplittingFamily_coinfinite_iff (S : Set (Set ℕ)) :
    IsNatSplittingFamily S ↔
      IsNatSplittingFamily {Y ∈ S | Y.Infinite ∧ Yᶜ.Infinite} := by
  refine ⟨fun hS X hX ↦ ?_, fun hS ↦ hS.mono (sep_subset S _)⟩
  obtain ⟨Y, hYS, hXY, hXsY⟩ := hS X hX
  exact ⟨Y, ⟨hYS, hXY.mono inter_subset_right, hXsY.mono (by rintro _ ⟨_, h⟩; exact h)⟩,
    hXY, hXsY⟩

private lemma exists_infinite_split_of_infinite {X : Set ℕ} (hX : X.Infinite) :
    ∃ Y : Set ℕ, (X ∩ Y).Infinite ∧ (X \ Y).Infinite := by
  let e : ℕ ↪ X := hX.natEmbedding
  let Y : Set ℕ := range fun k : ℕ ↦ (e (2 * k) : ℕ)
  have he_inj : ∀ {a b : ℕ}, (e a : ℕ) = (e b : ℕ) → a = b :=
    fun h ↦ e.injective (Subtype.ext h)
  refine ⟨Y, ?_, ?_⟩
  · refine (infinite_range_of_injective (f := fun k : ℕ ↦ (e (2 * k) : ℕ)) fun m n h ↦ by
      have hmn := he_inj h
      omega).mono ?_
    rintro _ ⟨k, rfl⟩
    exact ⟨(e (2 * k)).property, ⟨k, rfl⟩⟩
  · refine (infinite_range_of_injective (f := fun k : ℕ ↦ (e (2 * k + 1) : ℕ)) fun m n h ↦ by
      have hmn := he_inj h
      omega).mono ?_
    rintro _ ⟨k, rfl⟩
    refine ⟨(e (2 * k + 1)).property, ?_⟩
    rintro ⟨m, hm⟩
    have hmn := he_inj hm
    omega

/-- The full power set `Set.univ : Set (Set ℕ)` is a splitting family on `ℕ`. -/
theorem isNatSplittingFamily_univ : IsNatSplittingFamily (Set.univ : Set (Set ℕ)) := by
  intro X hX
  obtain ⟨Y, hXY, hXsY⟩ := exists_infinite_split_of_infinite hX
  exact ⟨Y, mem_univ Y, hXY, hXsY⟩

/-- The empty family `∅ : Set (Set ℕ)` is not a splitting family on `ℕ`. -/
theorem not_isNatSplittingFamily_empty : ¬ IsNatSplittingFamily (∅ : Set (Set ℕ)) := by
  intro h
  obtain ⟨Y, hY, -⟩ := h Set.univ infinite_univ
  exact hY

end SplittingFamilies

end Set

/-! ### Classical continuum invariants `b`, `a`, `s` and bounds (under standard Lean axioms) -/

namespace Cardinal

section InvariantDefinitions

/-- The **bounding number** $\mathfrak{b}$ on Baire space $\mathbb{N}^{\mathbb{N}}$: the minimum
cardinality of an eventually unbounded subset of `ℕ → ℕ`. -/
noncomputable def boundingNumber : Cardinal.{0} :=
  sInf {κ : Cardinal.{0} | ∃ ℱ : Set (ℕ → ℕ), ¬ Topology.IsEventuallyBoundedSeq ℱ ∧ #ℱ = κ}

/-- Definitional formula for `Cardinal.boundingNumber`. -/
theorem boundingNumber_def :
    boundingNumber =
      sInf {κ : Cardinal.{0} | ∃ ℱ : Set (ℕ → ℕ), ¬ Topology.IsEventuallyBoundedSeq ℱ ∧ #ℱ = κ} :=
  rfl

/-- The **almost disjointness number** $\mathfrak{a}$ on `ℕ`: the minimum cardinality of an
infinite maximal almost disjoint (MAD) family on `ℕ`. -/
noncomputable def almostDisjointnessNumber : Cardinal.{0} :=
  sInf {κ : Cardinal.{0} | ∃ 𝒜 : Set (Set ℕ), Topology.IsMaximalAlmostDisjointFamily 𝒜 ∧ #𝒜 = κ}

/-- Definitional formula for `Cardinal.almostDisjointnessNumber`. -/
theorem almostDisjointnessNumber_def :
    almostDisjointnessNumber =
      sInf {κ : Cardinal.{0} |
        ∃ 𝒜 : Set (Set ℕ), Topology.IsMaximalAlmostDisjointFamily 𝒜 ∧ #𝒜 = κ} :=
  rfl

/-- The **splitting number** $\mathfrak{s}$ on `ℕ`: the minimum cardinality of a splitting family
on `ℕ`. -/
noncomputable def splittingNumber : Cardinal.{0} :=
  sInf {κ : Cardinal.{0} | ∃ S : Set (Set ℕ), Set.IsNatSplittingFamily S ∧ #S = κ}

/-- Definitional formula for `Cardinal.splittingNumber`. -/
theorem splittingNumber_def :
    splittingNumber =
      sInf {κ : Cardinal.{0} | ∃ S : Set (Set ℕ), Set.IsNatSplittingFamily S ∧ #S = κ} :=
  rfl

end InvariantDefinitions

section InvariantAPI

private lemma not_isEventuallyBoundedSeq_univ_nat_aux :
    ¬ Topology.IsEventuallyBoundedSeq (Set.univ : Set (ℕ → ℕ)) :=
  fun h ↦ h.not_isDominatingSeq Topology.isDominatingSeq_univ_nat

/-- Any eventually unbounded family `ℱ : Set (ℕ → ℕ)` bounds `boundingNumber ≤ #ℱ`. -/
theorem boundingNumber_le_of_not_isEventuallyBoundedSeq {ℱ : Set (ℕ → ℕ)}
    (hℱ : ¬ Topology.IsEventuallyBoundedSeq ℱ) : boundingNumber ≤ #ℱ := by
  rw [boundingNumber_def]
  exact csInf_le' ⟨ℱ, hℱ, rfl⟩

/-- Any family `ℱ : Set (ℕ → ℕ)` of cardinality strictly less than `boundingNumber` is eventually
bounded. -/
theorem isEventuallyBoundedSeq_of_card_lt_boundingNumber {ℱ : Set (ℕ → ℕ)}
    (hcard : #ℱ < boundingNumber) : Topology.IsEventuallyBoundedSeq ℱ := by
  by_contra hℱ
  exact hcard.not_ge (boundingNumber_le_of_not_isEventuallyBoundedSeq hℱ)

/-- There exists an eventually unbounded family `ℱ : Set (ℕ → ℕ)` of cardinality
`boundingNumber`. -/
theorem exists_not_isEventuallyBoundedSeq_card_eq :
    ∃ ℱ : Set (ℕ → ℕ), ¬ Topology.IsEventuallyBoundedSeq ℱ ∧ #ℱ = boundingNumber := by
  have hne : {κ : Cardinal.{0} |
      ∃ ℱ : Set (ℕ → ℕ), ¬ Topology.IsEventuallyBoundedSeq ℱ ∧ #ℱ = κ}.Nonempty :=
    ⟨#(Set.univ : Set (ℕ → ℕ)), Set.univ, not_isEventuallyBoundedSeq_univ_nat_aux, rfl⟩
  rw [boundingNumber_def]
  exact csInf_mem hne

/-- Characterization of lower bounds on `boundingNumber`. -/
theorem le_boundingNumber_iff {κ : Cardinal.{0}} :
    κ ≤ boundingNumber ↔
      ∀ ℱ : Set (ℕ → ℕ), ¬ Topology.IsEventuallyBoundedSeq ℱ → κ ≤ #ℱ := by
  refine ⟨fun h ℱ hℱ ↦ h.trans (boundingNumber_le_of_not_isEventuallyBoundedSeq hℱ), fun h ↦ ?_⟩
  obtain ⟨ℱ, hℱ, hcard⟩ := exists_not_isEventuallyBoundedSeq_card_eq
  exact hcard ▸ h ℱ hℱ

/-- Any infinite MAD family `𝒜 : Set (Set ℕ)` bounds `almostDisjointnessNumber ≤ #𝒜`. -/
theorem almostDisjointnessNumber_le_of_isMaximalAlmostDisjointFamily {𝒜 : Set (Set ℕ)}
    (h𝒜 : Topology.IsMaximalAlmostDisjointFamily 𝒜) : almostDisjointnessNumber ≤ #𝒜 := by
  rw [almostDisjointnessNumber_def]
  exact csInf_le' ⟨𝒜, h𝒜, rfl⟩

/-- There exists an infinite MAD family `𝒜 : Set (Set ℕ)` of cardinality
`almostDisjointnessNumber`. -/
theorem exists_isMaximalAlmostDisjointFamily_card_eq :
    ∃ 𝒜 : Set (Set ℕ), Topology.IsMaximalAlmostDisjointFamily 𝒜 ∧
      #𝒜 = almostDisjointnessNumber := by
  have hne : {κ : Cardinal.{0} |
      ∃ 𝒜 : Set (Set ℕ), Topology.IsMaximalAlmostDisjointFamily 𝒜 ∧ #𝒜 = κ}.Nonempty :=
    ⟨#Topology.continuumMadFamily, Topology.continuumMadFamily,
      Topology.isMaximalAlmostDisjointFamily_continuumMadFamily, rfl⟩
  rw [almostDisjointnessNumber_def]
  exact csInf_mem hne

/-- Characterization of lower bounds on `almostDisjointnessNumber`. -/
theorem le_almostDisjointnessNumber_iff {κ : Cardinal.{0}} :
    κ ≤ almostDisjointnessNumber ↔
      ∀ 𝒜 : Set (Set ℕ), Topology.IsMaximalAlmostDisjointFamily 𝒜 → κ ≤ #𝒜 := by
  refine ⟨fun h 𝒜 h𝒜 ↦
    h.trans (almostDisjointnessNumber_le_of_isMaximalAlmostDisjointFamily h𝒜), fun h ↦ ?_⟩
  obtain ⟨𝒜, h𝒜, hcard⟩ := exists_isMaximalAlmostDisjointFamily_card_eq
  exact hcard ▸ h 𝒜 h𝒜

/-- Any splitting family `S : Set (Set ℕ)` bounds `splittingNumber ≤ #S`. -/
theorem splittingNumber_le_of_isNatSplittingFamily {S : Set (Set ℕ)}
    (hS : Set.IsNatSplittingFamily S) : splittingNumber ≤ #S := by
  rw [splittingNumber_def]
  exact csInf_le' ⟨S, hS, rfl⟩

/-- There exists a splitting family `S : Set (Set ℕ)` of cardinality `splittingNumber`. -/
theorem exists_isNatSplittingFamily_card_eq :
    ∃ S : Set (Set ℕ), Set.IsNatSplittingFamily S ∧ #S = splittingNumber := by
  have hne : {κ : Cardinal.{0} |
      ∃ S : Set (Set ℕ), Set.IsNatSplittingFamily S ∧ #S = κ}.Nonempty :=
    ⟨#(Set.univ : Set (Set ℕ)), Set.univ, Set.isNatSplittingFamily_univ, rfl⟩
  rw [splittingNumber_def]
  exact csInf_mem hne

/-- Characterization of lower bounds on `splittingNumber`. -/
theorem le_splittingNumber_iff {κ : Cardinal.{0}} :
    κ ≤ splittingNumber ↔ ∀ S : Set (Set ℕ), Set.IsNatSplittingFamily S → κ ≤ #S := by
  refine ⟨fun h S hS ↦ h.trans (splittingNumber_le_of_isNatSplittingFamily hS), fun h ↦ ?_⟩
  obtain ⟨S, hS, hcard⟩ := exists_isNatSplittingFamily_card_eq
  exact hcard ▸ h S hS

end InvariantAPI

section StandardLeanAxiomsBounds

private lemma exists_strictMono_mem_of_forall_infinite {D : ℕ → Set ℕ}
    (hD : ∀ n : ℕ, (D n).Infinite) :
    ∃ x : ℕ → ℕ, StrictMono x ∧ ∀ n : ℕ, x n ∈ D n := by
  classical
  have hex : ∀ n M : ℕ, ∃ m ∈ D n, M < m := fun n M ↦ (hD n).exists_gt M
  let x : ℕ → ℕ := Nat.rec (Classical.choose (hex 0 0)) fun n prev ↦
    Classical.choose (hex (n + 1) prev)
  have hx_mem : ∀ n : ℕ, x n ∈ D n := by
    intro n
    cases n with
    | zero => exact (Classical.choose_spec (hex 0 0)).1
    | succ k => exact (Classical.choose_spec (hex (k + 1) (x k))).1
  have hx_step : ∀ n : ℕ, x n < x (n + 1) :=
    fun n ↦ (Classical.choose_spec (hex (n + 1) (x n))).2
  exact ⟨x, strictMono_nat_of_lt_succ hx_step, hx_mem⟩

private lemma mk_nat_arrow_eq_continuum : #(ℕ → ℕ) = 𝔠 := by
  rw [mk_arrow, lift_id, mk_denumerable ℕ, power_self_eq le_rfl, two_power_aleph0]

private lemma mk_set_nat_eq_continuum : #(Set ℕ) = 𝔠 := by
  rw [mk_set, mk_denumerable ℕ, two_power_aleph0]

/-- Every countable family of sequences `ℱ : Set (ℕ → ℕ)` is eventually bounded by the diagonal
sequence $g(n) = \max_{k \le n} f_k(n)$. -/
theorem isEventuallyBoundedSeq_of_countable {ℱ : Set (ℕ → ℕ)} (hℱ : ℱ.Countable) :
    Topology.IsEventuallyBoundedSeq ℱ := by
  rw [Topology.isEventuallyBoundedSeq_iff]
  rcases ℱ.eq_empty_or_nonempty with rfl | hne
  · exact ⟨fun _ ↦ 0, fun _ h ↦ False.elim h⟩
  · obtain ⟨e, he⟩ := hℱ.exists_surjective hne
    refine ⟨fun n ↦ (Finset.range (n + 1)).sup (fun k ↦ (e k).val n), fun f hf ↦ ?_⟩
    obtain ⟨k, hk⟩ := he ⟨f, hf⟩
    refine eventually_atTop.mpr ⟨k, fun n hn ↦ ?_⟩
    have hfk : f = (e k).val := (congrArg Subtype.val hk).symm
    rw [hfk]
    exact Finset.le_sup (f := fun j ↦ (e j).val n) (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))

/-- Standard Lean axioms lower bound $\aleph_1 \le \mathfrak{b}$. -/
theorem aleph_one_le_boundingNumber : ℵ₁ ≤ boundingNumber := by
  rw [le_boundingNumber_iff]
  intro ℱ hℱ
  by_contra hlt
  rw [not_le, lt_aleph_one_iff, le_aleph0_iff_set_countable] at hlt
  exact hℱ (isEventuallyBoundedSeq_of_countable hlt)

/-- Standard Lean axioms upper bound $\mathfrak{b} \le \mathfrak{c}$. -/
theorem boundingNumber_le_continuum : boundingNumber ≤ 𝔠 := by
  have hle :=
    boundingNumber_le_of_not_isEventuallyBoundedSeq not_isEventuallyBoundedSeq_univ_nat_aux
  simpa only [mk_univ, mk_nat_arrow_eq_continuum] using hle

/-- No countable family of subsets of `ℕ` is a maximal almost disjoint (MAD) family. -/
theorem not_isMaximalAlmostDisjointFamily_of_countable {𝒜 : Set (Set ℕ)} (h𝒜 : 𝒜.Countable) :
    ¬ Topology.IsMaximalAlmostDisjointFamily 𝒜 := by
  intro hmad
  have h𝒜_card : #𝒜 = ℵ₀ :=
    le_antisymm (le_aleph0_iff_set_countable.mpr h𝒜) (aleph0_le_mk_set.mpr hmad.infinite)
  obtain ⟨e⟩ := Cardinal.eq.mp ((mk_denumerable ℕ).trans h𝒜_card.symm)
  let A : ℕ → Set ℕ := fun n ↦ (e n).val
  let D : ℕ → Set ℕ := fun n ↦ A n \ ⋃ k < n, A k
  have hD_inf : ∀ n : ℕ, (D n).Infinite := by
    intro n
    have hAn_inf : (A n).Infinite := hmad.isAlmostDisjointFamily.infinite_of_mem (e n).property
    have hfin : (⋃ k < n, (A n ∩ A k)).Finite :=
      (finite_lt_nat n).biUnion fun k hk ↦
        hmad.isAlmostDisjointFamily.finite_inter (e n).property (e k).property
          fun h ↦ (mem_ofPred_eq.mp hk).ne' (e.injective (Subtype.ext h))
    have heq : D n = A n \ ⋃ k < n, (A n ∩ A k) := by
      ext m
      simp only [D, Set.mem_sdiff, mem_iUnion, mem_inter_iff, exists_prop]
      exact ⟨fun ⟨hm, h⟩ ↦ ⟨hm, fun ⟨i, hi, _, hmi⟩ ↦ h ⟨i, hi, hmi⟩⟩,
        fun ⟨hm, h⟩ ↦ ⟨hm, fun ⟨i, hi, hmi⟩ ↦ h ⟨i, hi, hm, hmi⟩⟩⟩
    rw [heq]
    exact hAn_inf.sdiff hfin
  obtain ⟨x, hx_strict, hx_mem⟩ := exists_strictMono_mem_of_forall_infinite hD_inf
  have hX_inf : (range x).Infinite := infinite_range_of_injective hx_strict.injective
  obtain ⟨B, hB𝒜, hXB_inf⟩ := hmad.exists_infinite_inter hX_inf
  let k : ℕ := e.symm ⟨B, hB𝒜⟩
  have hBk : A k = B := congrArg Subtype.val (e.apply_symm_apply ⟨B, hB𝒜⟩)
  have hsub : range x ∩ B ⊆ x '' Iic k := by
    rintro _ ⟨⟨n, rfl⟩, hnB⟩
    refine ⟨n, ?_, rfl⟩
    by_contra hlt
    rw [mem_Iic, not_le] at hlt
    exact (hx_mem n).2 (mem_iUnion₂.mpr ⟨k, hlt, hBk.symm ▸ hnB⟩)
  exact hXB_inf (((finite_Iic k).image x).subset hsub)

/-- Standard Lean axioms lower bound $\aleph_1 \le \mathfrak{a}$. -/
theorem aleph_one_le_almostDisjointnessNumber : ℵ₁ ≤ almostDisjointnessNumber := by
  rw [le_almostDisjointnessNumber_iff]
  intro 𝒜 h𝒜
  by_contra hlt
  rw [not_le, lt_aleph_one_iff, le_aleph0_iff_set_countable] at hlt
  exact not_isMaximalAlmostDisjointFamily_of_countable hlt h𝒜

/-- The canonical MAD family `Topology.continuumMadFamily` has cardinality $\mathfrak{c}$. -/
theorem mk_continuumMadFamily : #Topology.continuumMadFamily = 𝔠 := by
  refine le_antisymm ?_ ?_
  · exact (mk_set_le Topology.continuumMadFamily).trans_eq mk_set_nat_eq_continuum
  · exact mk_nat_arrow_eq_continuum ▸
      mk_le_of_injective Topology.baireToContinuumMadFamily.injective

/-- Standard Lean axioms upper bound $\mathfrak{a} \le \mathfrak{c}$. -/
theorem almostDisjointnessNumber_le_continuum : almostDisjointnessNumber ≤ 𝔠 :=
  (almostDisjointnessNumber_le_of_isMaximalAlmostDisjointFamily
    Topology.isMaximalAlmostDisjointFamily_continuumMadFamily).trans_eq mk_continuumMadFamily

/-- No countable family of subsets of `ℕ` is a splitting family on `ℕ`. -/
theorem not_isNatSplittingFamily_of_countable {S : Set (Set ℕ)} (hS : S.Countable) :
    ¬ Set.IsNatSplittingFamily S := by
  intro hsplit
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact Set.not_isNatSplittingFamily_empty hsplit
  · obtain ⟨e, he⟩ := hS.exists_surjective hne
    let Y : ℕ → Set ℕ := fun n ↦ (e n).val
    classical
    let step : {T : Set ℕ // T.Infinite} → ℕ → {T : Set ℕ // T.Infinite} := fun T n ↦
      if h : (T.val ∩ Y n).Infinite then ⟨T.val ∩ Y n, h⟩
      else ⟨T.val \ Y n, by
        have heq : T.val \ Y n = T.val \ (T.val ∩ Y n) := by
          ext m
          simp only [Set.mem_sdiff, mem_inter_iff, not_and]
          exact ⟨fun ⟨hm, hn⟩ ↦ ⟨hm, fun _ ↦ hn⟩, fun ⟨hm, hn⟩ ↦ ⟨hm, hn hm⟩⟩
        rw [heq]
        exact T.property.sdiff (Set.not_infinite.mp h)⟩
    let Xseq : ℕ → {T : Set ℕ // T.Infinite} :=
      Nat.rec ⟨Set.univ, infinite_univ⟩ fun n T ↦ step T n
    have hXseq_succ : ∀ n : ℕ, (Xseq (n + 1)).val ⊆ (Xseq n).val := fun n ↦ by
      change (step (Xseq n) n).val ⊆ (Xseq n).val
      dsimp only [step]
      split_ifs
      · exact inter_subset_left
      · exact sdiff_subset
    have hXseq_anti : Antitone (fun n ↦ (Xseq n).val) :=
      antitone_nat_of_succ_le hXseq_succ
    obtain ⟨x, hx_strict, hx_mem⟩ :=
      exists_strictMono_mem_of_forall_infinite fun n ↦ (Xseq (n + 1)).property
    have hX_inf : (range x).Infinite := infinite_range_of_injective hx_strict.injective
    obtain ⟨Z, hZS, hXZ_inter, hXZ_diff⟩ := hsplit (range x) hX_inf
    obtain ⟨k, hk⟩ := he ⟨Z, hZS⟩
    have hYk : Y k = Z := congrArg Subtype.val hk
    have htail_sub : range x \ (Xseq (k + 1)).val ⊆ x '' Iio k := by
      rintro _ ⟨⟨n, rfl⟩, hn_not⟩
      refine ⟨n, ?_, rfl⟩
      by_contra hle
      rw [mem_Iio, not_lt] at hle
      exact hn_not (hXseq_anti (Nat.succ_le_succ hle) (hx_mem n))
    have htail_fin : (range x \ (Xseq (k + 1)).val).Finite :=
      ((finite_Iio k).image x).subset htail_sub
    by_cases hcase : ((Xseq k).val ∩ Y k).Infinite
    · have hsub_Y : (Xseq (k + 1)).val ⊆ Y k := by
        change (step (Xseq k) k).val ⊆ Y k
        dsimp only [step]
        split_ifs
        exact inter_subset_right
      have hdiff_sub : range x \ Z ⊆ range x \ (Xseq (k + 1)).val :=
        fun m hm ↦ ⟨hm.1, fun hmk ↦ hm.2 (hYk ▸ hsub_Y hmk)⟩
      exact hXZ_diff (htail_fin.subset hdiff_sub)
    · have hdisj_Y : Disjoint (Xseq (k + 1)).val (Y k) := by
        change Disjoint (step (Xseq k) k).val (Y k)
        dsimp only [step]
        split_ifs
        exact disjoint_sdiff_self_left
      have hinter_sub : range x ∩ Z ⊆ range x \ (Xseq (k + 1)).val :=
        fun m hm ↦ ⟨hm.1, fun hmk ↦ hdisj_Y.notMem_of_mem_left hmk (hYk ▸ hm.2)⟩
      exact hXZ_inter (htail_fin.subset hinter_sub)

/-- Standard Lean axioms lower bound $\aleph_1 \le \mathfrak{s}$. -/
theorem aleph_one_le_splittingNumber : ℵ₁ ≤ splittingNumber := by
  rw [le_splittingNumber_iff]
  intro S hS
  by_contra hlt
  rw [not_le, lt_aleph_one_iff, le_aleph0_iff_set_countable] at hlt
  exact not_isNatSplittingFamily_of_countable hlt hS

/-- Standard Lean axioms upper bound $\mathfrak{s} \le \mathfrak{c}$. -/
theorem splittingNumber_le_continuum : splittingNumber ≤ 𝔠 := by
  have hle := splittingNumber_le_of_isNatSplittingFamily Set.isNatSplittingFamily_univ
  simpa only [mk_univ, mk_set_nat_eq_continuum] using hle

end StandardLeanAxiomsBounds

end Cardinal

/-! ### Quotient characterizations and identifications on $\mathcal{P}(\omega)/\mathrm{fin}$ -/

namespace Order.Ideal

section FiniteIdealQuotient

variable {α : Type*}

/-- In `(Order.Ideal.finiteIdeal α).BooleanQuotient`, `[S] ≠ ⊥` if and only if `S` is infinite. -/
@[grind =]
theorem mkBooleanQuotient_finiteIdeal_ne_bot_iff {S : Set α} :
    (finiteIdeal α).mkBooleanQuotient S ≠ ⊥ ↔ S.Infinite := by
  rw [ne_eq, mkBooleanQuotient_eq_bot_iff, mem_finiteIdeal_iff, Set.not_finite]

/-- In `(Order.Ideal.finiteIdeal α).BooleanQuotient`, `[S] ≤ [T]` if and only if `S \ T` is
finite. -/
@[grind =]
theorem mkBooleanQuotient_finiteIdeal_le_iff {S T : Set α} :
    (finiteIdeal α).mkBooleanQuotient S ≤ (finiteIdeal α).mkBooleanQuotient T ↔ (S \ T).Finite := by
  rw [mkBooleanQuotient_le_iff, mem_finiteIdeal_iff]

/-- In `(Order.Ideal.finiteIdeal α).BooleanQuotient`, `[S]` and `[T]` are disjoint if and only if
`S ∩ T` is finite. -/
@[simp, grind =]
theorem disjoint_mkBooleanQuotient_finiteIdeal_iff {S T : Set α} :
    Disjoint ((finiteIdeal α).mkBooleanQuotient S) ((finiteIdeal α).mkBooleanQuotient T) ↔
      (S ∩ T).Finite := by
  rw [disjoint_iff, ← map_inf (finiteIdeal α).mkBooleanQuotient S T,
    mkBooleanQuotient_eq_bot_iff, mem_finiteIdeal_iff]

/-- In `(Order.Ideal.finiteIdeal α).BooleanQuotient`, `[S] ⊓ [T] ≠ ⊥` if and only if `S ∩ T` is
infinite. -/
@[grind =]
theorem mkBooleanQuotient_finiteIdeal_inf_ne_bot_iff {S T : Set α} :
    (finiteIdeal α).mkBooleanQuotient S ⊓ (finiteIdeal α).mkBooleanQuotient T ≠ ⊥ ↔
      (S ∩ T).Infinite := by
  rw [← map_inf (finiteIdeal α).mkBooleanQuotient S T, mkBooleanQuotient_finiteIdeal_ne_bot_iff]

/-- In `(Order.Ideal.finiteIdeal α).BooleanQuotient`, `[S] ⊓ [T]ᶜ ≠ ⊥` if and only if `S \ T` is
infinite. -/
@[grind =]
theorem mkBooleanQuotient_finiteIdeal_inf_compl_ne_bot_iff {S T : Set α} :
    (finiteIdeal α).mkBooleanQuotient S ⊓ ((finiteIdeal α).mkBooleanQuotient T)ᶜ ≠ ⊥ ↔
      (S \ T).Infinite := by
  rw [← map_compl' (finiteIdeal α).mkBooleanQuotient T,
    ← map_inf (finiteIdeal α).mkBooleanQuotient S Tᶜ, mkBooleanQuotient_finiteIdeal_ne_bot_iff,
    ← sdiff_eq]

end FiniteIdealQuotient

end Order.Ideal

namespace BooleanAlgebra

section PomegaFinIdentifications

/-- The partition number of $\mathcal{P}(\omega)/\mathrm{fin}$ equals the classical almost
disjointness number $\mathfrak{a}$. -/
theorem partitionNumber_pomegaFin_eq :
    partitionNumber (Order.Ideal.finiteIdeal ℕ).BooleanQuotient =
      Cardinal.almostDisjointnessNumber := by
  let I := Order.Ideal.finiteIdeal ℕ
  have hInf : Infinite I.BooleanQuotient := infinite_pomegaFin
  refine le_antisymm ?_ ?_
  · obtain ⟨𝒜, h𝒜, hcard⟩ := Cardinal.exists_isMaximalAlmostDisjointFamily_card_eq
    let P : Set I.BooleanQuotient := I.mkBooleanQuotient '' 𝒜
    have hinjOn : Set.InjOn I.mkBooleanQuotient 𝒜 := by
      intro A hA B hB hAB
      by_contra hne
      have hdisj : Disjoint (I.mkBooleanQuotient A) (I.mkBooleanQuotient B) :=
        Order.Ideal.disjoint_mkBooleanQuotient_finiteIdeal_iff.mpr
          (h𝒜.isAlmostDisjointFamily.finite_inter hA hB hne)
      rw [hAB, disjoint_self] at hdisj
      exact (Order.Ideal.mkBooleanQuotient_finiteIdeal_ne_bot_iff.mpr
        (h𝒜.isAlmostDisjointFamily.infinite_of_mem hB)) hdisj
    have hP_part : IsPartition P := by
      rw [isPartition_iff, isDisjointFamily_iff]
      refine ⟨⟨?_, ?_⟩, fun x hx ↦ ?_⟩
      · rintro ⟨A, hA, hbot⟩
        exact (Order.Ideal.mkBooleanQuotient_finiteIdeal_ne_bot_iff.mpr
          (h𝒜.isAlmostDisjointFamily.infinite_of_mem hA)) hbot
      · rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩ hne
        exact Order.Ideal.disjoint_mkBooleanQuotient_finiteIdeal_iff.mpr
          (h𝒜.isAlmostDisjointFamily.finite_inter hA hB
            fun h ↦ hne (congrArg I.mkBooleanQuotient h))
      · obtain ⟨X, rfl⟩ := I.mkBooleanQuotient_surjective x
        have hX_inf : X.Infinite := Order.Ideal.mkBooleanQuotient_finiteIdeal_ne_bot_iff.mp hx
        obtain ⟨A, hA, hXA⟩ := h𝒜.exists_infinite_inter hX_inf
        refine ⟨I.mkBooleanQuotient A, ⟨A, hA, rfl⟩, fun hdisj ↦ ?_⟩
        rw [Order.Ideal.disjoint_mkBooleanQuotient_finiteIdeal_iff, Set.inter_comm] at hdisj
        exact hXA hdisj
    have hP_inf : P.Infinite := h𝒜.infinite.image hinjOn
    have hP_card : #P = Cardinal.almostDisjointnessNumber :=
      (Cardinal.mk_image_eq_of_injOn I.mkBooleanQuotient 𝒜 hinjOn).trans hcard
    exact hP_card ▸ partitionNumber_le_of_isPartition hP_part hP_inf
  · obtain ⟨P, hP, hPinf, hPcard⟩ := exists_isPartition_card_eq (B := I.BooleanQuotient)
    rw [isPartition_iff, isDisjointFamily_iff] at hP
    let rep : P → Set ℕ := fun p ↦ Classical.choose (I.mkBooleanQuotient_surjective p.val)
    have hrep : ∀ p : P, I.mkBooleanQuotient (rep p) = p.val :=
      fun p ↦ Classical.choose_spec (I.mkBooleanQuotient_surjective p.val)
    have hrep_inj : Function.Injective rep := fun p q hpq ↦ Subtype.ext <| by
      rw [← hrep p, ← hrep q, hpq]
    let 𝒜 : Set (Set ℕ) := Set.range rep
    have h𝒜_mad : Topology.IsMaximalAlmostDisjointFamily 𝒜 := by
      rw [Topology.isMaximalAlmostDisjointFamily_iff]
      refine ⟨⟨?_, ?_⟩, ?_, fun X hX ↦ ?_⟩
      · rintro _ ⟨p, rfl⟩
        refine Order.Ideal.mkBooleanQuotient_finiteIdeal_ne_bot_iff.mp ?_
        rw [hrep p]
        exact fun hbot ↦ hP.1.1 (hbot ▸ p.property)
      · rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩ hne
        refine Order.Ideal.disjoint_mkBooleanQuotient_finiteIdeal_iff.mp ?_
        rw [hrep p, hrep q]
        exact hP.1.2 p.property q.property fun h ↦ hne (congrArg rep (Subtype.ext h))
      · have : Infinite P := hPinf.to_subtype
        exact Set.infinite_range_of_injective hrep_inj
      · obtain ⟨a, haP, hdisj⟩ :=
          hP.2 (I.mkBooleanQuotient X) (Order.Ideal.mkBooleanQuotient_finiteIdeal_ne_bot_iff.mpr hX)
        refine ⟨rep ⟨a, haP⟩, ⟨⟨a, haP⟩, rfl⟩, ?_⟩
        intro hfin
        apply hdisj
        change Disjoint (⟨a, haP⟩ : P).val (I.mkBooleanQuotient X)
        rw [← hrep ⟨a, haP⟩, Order.Ideal.disjoint_mkBooleanQuotient_finiteIdeal_iff,
          Set.inter_comm]
        exact hfin
    have h𝒜_card : #𝒜 = #P := by
      simpa only [Cardinal.lift_id] using Cardinal.mk_range_eq_of_injective hrep_inj
    exact hPcard ▸ h𝒜_card ▸
      Cardinal.almostDisjointnessNumber_le_of_isMaximalAlmostDisjointFamily h𝒜_mad

/-- The splitting number of $\mathcal{P}(\omega)/\mathrm{fin}$ equals the classical splitting
number $\mathfrak{s}$. -/
theorem splittingNumber_pomegaFin_eq :
    splittingNumber (Order.Ideal.finiteIdeal ℕ).BooleanQuotient = Cardinal.splittingNumber := by
  let I := Order.Ideal.finiteIdeal ℕ
  have hAtom : IsAtomless I.BooleanQuotient := isAtomless_pomegaFin
  refine le_antisymm ?_ ?_
  · obtain ⟨S, hS, hScard⟩ := Cardinal.exists_isNatSplittingFamily_card_eq
    let S' : Set (Set ℕ) := {Y ∈ S | Y.Infinite ∧ Yᶜ.Infinite}
    let P : Set I.BooleanQuotient := I.mkBooleanQuotient '' S'
    have hP_split : IsSplittingFamily P := by
      rw [isSplittingFamily_iff]
      refine ⟨?_, fun x hx ↦ ?_⟩
      · rintro ⟨Y, hYS', hbot⟩
        exact (Order.Ideal.mkBooleanQuotient_finiteIdeal_ne_bot_iff.mpr hYS'.2.1) hbot
      · obtain ⟨X, rfl⟩ := I.mkBooleanQuotient_surjective x
        have hX : X.Infinite := Order.Ideal.mkBooleanQuotient_finiteIdeal_ne_bot_iff.mp hx
        obtain ⟨Y, hYS, hXY, hXsY⟩ := hS X hX
        have hYS' : Y ∈ S' :=
          ⟨hYS, hXY.mono Set.inter_subset_right, hXsY.mono (by rintro _ ⟨_, h⟩; exact h)⟩
        exact ⟨I.mkBooleanQuotient Y, ⟨Y, hYS', rfl⟩,
          Order.Ideal.mkBooleanQuotient_finiteIdeal_inf_ne_bot_iff.mpr hXY,
          Order.Ideal.mkBooleanQuotient_finiteIdeal_inf_compl_ne_bot_iff.mpr hXsY⟩
    calc
      splittingNumber I.BooleanQuotient ≤ #P := splittingNumber_le_of_isSplittingFamily hP_split
      _ ≤ #S' := Cardinal.mk_image_le
      _ ≤ #S := Cardinal.mk_le_mk_of_subset (Set.sep_subset S _)
      _ = Cardinal.splittingNumber := hScard
  · obtain ⟨P, hP, hPcard⟩ := exists_isSplittingFamily_card_eq (B := I.BooleanQuotient)
    rw [isSplittingFamily_iff] at hP
    let rep : P → Set ℕ := fun p ↦ Classical.choose (I.mkBooleanQuotient_surjective p.val)
    have hrep : ∀ p : P, I.mkBooleanQuotient (rep p) = p.val :=
      fun p ↦ Classical.choose_spec (I.mkBooleanQuotient_surjective p.val)
    let S : Set (Set ℕ) := Set.range rep
    have hS_split : Set.IsNatSplittingFamily S := by
      intro X hX
      obtain ⟨y, hyP, hxy, hxyc⟩ :=
        hP.2 (I.mkBooleanQuotient X) (Order.Ideal.mkBooleanQuotient_finiteIdeal_ne_bot_iff.mpr hX)
      refine ⟨rep ⟨y, hyP⟩, ⟨⟨y, hyP⟩, rfl⟩, ?_, ?_⟩
      · rw [← Order.Ideal.mkBooleanQuotient_finiteIdeal_inf_ne_bot_iff, hrep ⟨y, hyP⟩]
        exact hxy
      · rw [← Order.Ideal.mkBooleanQuotient_finiteIdeal_inf_compl_ne_bot_iff, hrep ⟨y, hyP⟩]
        exact hxyc
    exact (Cardinal.splittingNumber_le_of_isNatSplittingFamily hS_split).trans
      (Cardinal.mk_range_le.trans_eq hPcard)

/-- Standard Lean axioms lower bound $\aleph_1 \le \mathfrak{p}(\mathcal{P}(\omega)/\mathrm{fin})$.
-/
theorem aleph_one_le_pseudointersectionNumber_pomegaFin :
    ℵ₁ ≤ pseudointersectionNumber (Order.Ideal.finiteIdeal ℕ).BooleanQuotient := by
  have hInf : Infinite (Order.Ideal.finiteIdeal ℕ).BooleanQuotient := infinite_pomegaFin
  refine Cardinal.aleph_one_le_iff.mpr (lt_of_le_of_ne aleph0_le_pseudointersectionNumber ?_)
  intro heq
  have hpart := partitionNumber_eq_aleph0_iff_pseudointersectionNumber_eq_aleph0.mpr heq.symm
  rw [partitionNumber_pomegaFin_eq] at hpart
  exact (Cardinal.aleph0_lt_aleph_one.trans_le
    Cardinal.aleph_one_le_almostDisjointnessNumber).ne' hpart

/-- Standard Lean axioms upper bound $\mathfrak{p}(\mathcal{P}(\omega)/\mathrm{fin}) \le
  \mathfrak{a}$. -/
theorem pseudointersectionNumber_pomegaFin_le_almostDisjointnessNumber :
    pseudointersectionNumber (Order.Ideal.finiteIdeal ℕ).BooleanQuotient ≤
      Cardinal.almostDisjointnessNumber := by
  have hInf : Infinite (Order.Ideal.finiteIdeal ℕ).BooleanQuotient := infinite_pomegaFin
  exact pseudointersectionNumber_le_partitionNumber.trans_eq partitionNumber_pomegaFin_eq

end PomegaFinIdentifications

/-! ### Rothberger's Gap Theorem (1941) -/

section RothbergerGapTheorem

private lemma exists_isRothbergerGap_pomegaFin_card_le_boundingNumber :
    ∃ 𝒜 ℬ : Set (Order.Ideal.finiteIdeal ℕ).BooleanQuotient,
      IsRothbergerGap 𝒜 ℬ ∧ #ℬ ≤ Cardinal.boundingNumber := by
  let I := Order.Ideal.finiteIdeal ℕ
  obtain ⟨ℱ, hℱ_unb, hℱ_card⟩ := Cardinal.exists_not_isEventuallyBoundedSeq_card_eq
  have hℱ_ne : ℱ.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    subst hemp
    exact hℱ_unb (Cardinal.isEventuallyBoundedSeq_of_countable Set.countable_empty)
  let φ : ℕ × ℕ ≃ ℕ := Nat.pairEquiv
  let A : ℕ → Set ℕ := fun n ↦ {m : ℕ | (φ.symm m).1 = n}
  let B : (ℕ → ℕ) → Set ℕ := fun f ↦ {m : ℕ | (φ.symm m).2 ≤ f (φ.symm m).1}
  have hA_inf : ∀ n : ℕ, (A n).Infinite := fun n ↦ by
    refine (Set.infinite_range_of_injective (f := fun k : ℕ ↦ φ (n, k)) fun k₁ k₂ hk ↦ ?_).mono ?_
    · simpa using congrArg Prod.snd (φ.injective hk)
    · rintro _ ⟨k, rfl⟩
      simp [A]
  have hB_inf : ∀ f : ℕ → ℕ, (B f).Infinite := fun f ↦ by
    refine (Set.infinite_range_of_injective (f := fun m : ℕ ↦ φ (m, 0)) fun m₁ m₂ hm ↦ ?_).mono ?_
    · simpa using congrArg Prod.fst (φ.injective hm)
    · rintro _ ⟨m, rfl⟩
      simp [B]
  let 𝒜 : Set I.BooleanQuotient := Set.range fun n : ℕ ↦ I.mkBooleanQuotient (A n)
  let ℬ : Set I.BooleanQuotient := (fun f : ℕ → ℕ ↦ I.mkBooleanQuotient (B f)) '' ℱ
  have hA_inj : Function.Injective fun n : ℕ ↦ I.mkBooleanQuotient (A n) := fun n₁ n₂ heq ↦ by
    by_contra hne
    have hdisj : Disjoint (I.mkBooleanQuotient (A n₁)) (I.mkBooleanQuotient (A n₂)) := by
      refine Order.Ideal.disjoint_mkBooleanQuotient_finiteIdeal_iff.mpr ?_
      have hemp : A n₁ ∩ A n₂ = ∅ := by
        ext m
        simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and, A]
        intro h1 h2
        exact hne (h1.symm.trans h2)
      rw [hemp]
      exact Set.finite_empty
    dsimp only at heq
    rw [heq, disjoint_self] at hdisj
    exact Order.Ideal.mkBooleanQuotient_finiteIdeal_ne_bot_iff.mpr (hA_inf n₂) hdisj
  have h𝒜_card : #𝒜 = ℵ₀ := by
    have h := Cardinal.mk_range_eq_of_injective hA_inj
    simpa only [Cardinal.mk_denumerable ℕ, Cardinal.lift_id] using h
  have hℬ_ne : ℬ.Nonempty := by
    obtain ⟨f₀, hf₀⟩ := hℱ_ne
    exact ⟨I.mkBooleanQuotient (B f₀), f₀, hf₀, rfl⟩
  have hℬ_card : #ℬ ≤ Cardinal.boundingNumber :=
    Cardinal.mk_image_le.trans_eq hℱ_card
  refine ⟨𝒜, ℬ, ?_, hℬ_card⟩
  rw [isRothbergerGap_iff]
  refine ⟨?_, ?_, h𝒜_card, hℬ_ne, ?_, ?_⟩
  · rintro ⟨n, hbot⟩
    exact Order.Ideal.mkBooleanQuotient_finiteIdeal_ne_bot_iff.mpr (hA_inf n) hbot
  · rintro ⟨f, -, hbot⟩
    exact Order.Ideal.mkBooleanQuotient_finiteIdeal_ne_bot_iff.mpr (hB_inf f) hbot
  · rintro _ ⟨n, rfl⟩ _ ⟨f, -, rfl⟩
    refine Order.Ideal.disjoint_mkBooleanQuotient_finiteIdeal_iff.mpr ?_
    refine ((Finset.range (f n + 1)).image (fun k ↦ φ (n, k))).finite_toSet.subset ?_
    rintro m ⟨hmA, hmB⟩
    simp only [Set.mem_ofPred_eq, A, B] at hmA hmB
    rw [hmA] at hmB
    refine Finset.mem_coe.mpr (Finset.mem_image.mpr
      ⟨(φ.symm m).2, Finset.mem_range.mpr (Nat.lt_succ_of_le hmB), ?_⟩)
    rw [← hmA, Prod.mk.eta, φ.apply_symm_apply]
  · rintro ⟨c, -, hca, hcb⟩
    obtain ⟨C, rfl⟩ := I.mkBooleanQuotient_surjective c
    let S : ℕ → Set ℕ := fun n ↦ {k : ℕ | φ (n, k) ∈ C}
    have hS_fin : ∀ n : ℕ, (S n).Finite := fun n ↦ by
      have hAC : (A n ∩ C).Finite := Order.Ideal.disjoint_mkBooleanQuotient_finiteIdeal_iff.mp
        (hca (I.mkBooleanQuotient (A n)) ⟨n, rfl⟩)
      refine (hAC.preimage (f := fun k : ℕ ↦ φ (n, k)) fun k₁ _ k₂ _ hk ↦ ?_).subset
        fun k hkC ↦ ?_
      · simpa using congrArg Prod.snd (φ.injective hk)
      · exact ⟨by simp [A], hkC⟩
    let g : ℕ → ℕ := fun n ↦ (hS_fin n).toFinset.sup id
    apply hℱ_unb
    rw [Topology.isEventuallyBoundedSeq_iff]
    refine ⟨g, fun f hf ↦ ?_⟩
    have hBC : (B f \ C).Finite := Order.Ideal.mkBooleanQuotient_finiteIdeal_le_iff.mp
      (hcb (I.mkBooleanQuotient (B f)) ⟨f, hf, rfl⟩)
    have hgt_fin : {m : ℕ | g m < f m}.Finite := by
      let ψ : ℕ → ℕ := fun m ↦ φ (m, f m)
      have hψ_inj : Function.Injective ψ := fun m₁ m₂ hm ↦ by
        simpa using congrArg Prod.fst (φ.injective hm)
      refine (hBC.preimage hψ_inj.injOn).subset fun m hm ↦ ?_
      refine ⟨?_, ?_⟩
      · simp only [Set.mem_ofPred_eq, B, ψ, φ.symm_apply_apply]
        exact le_rfl
      · intro hmC
        have hmS : f m ∈ (hS_fin m).toFinset := (hS_fin m).mem_toFinset.mpr hmC
        exact (hm : g m < f m).not_ge (Finset.le_sup (f := id) hmS)
    obtain ⟨N, hN⟩ := hgt_fin.bddAbove
    exact eventually_atTop.mpr ⟨N + 1, fun m hm ↦
      not_lt.mp fun hlt ↦ (hN hlt).not_gt (Nat.lt_of_succ_le hm)⟩

/-- Every Rothberger gap `(𝒜, ℬ)` in $\mathcal{P}(\omega)/\mathrm{fin}$ satisfies
$\mathfrak{b} \le \#\mathcal{B}$. -/
theorem boundingNumber_le_of_isRothbergerGap_pomegaFin
    {𝒜 ℬ : Set (Order.Ideal.finiteIdeal ℕ).BooleanQuotient} (hgap : IsRothbergerGap 𝒜 ℬ) :
    Cardinal.boundingNumber ≤ #ℬ := by
  let I := Order.Ideal.finiteIdeal ℕ
  rw [isRothbergerGap_iff] at hgap
  obtain ⟨h𝒜_bot, hℬ_bot, h𝒜_card, hℬ_ne, hdisj, hnosep⟩ := hgap
  have h𝒜_ne : 𝒜.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    rw [hemp] at h𝒜_card
    exact Cardinal.aleph0_ne_zero (h𝒜_card.symm.trans (by simp))
  have h𝒜_count : 𝒜.Countable := Cardinal.le_aleph0_iff_set_countable.mp h𝒜_card.le
  obtain ⟨e, he⟩ := h𝒜_count.exists_surjective h𝒜_ne
  let A : ℕ → Set ℕ := fun n ↦ Classical.choose (I.mkBooleanQuotient_surjective (e n).val)
  have hA_mk : ∀ n : ℕ, I.mkBooleanQuotient (A n) = (e n).val :=
    fun n ↦ Classical.choose_spec (I.mkBooleanQuotient_surjective (e n).val)
  let B : ℬ → Set ℕ := fun b ↦ Classical.choose (I.mkBooleanQuotient_surjective b.val)
  have hB_mk : ∀ b : ℬ, I.mkBooleanQuotient (B b) = b.val :=
    fun b ↦ Classical.choose_spec (I.mkBooleanQuotient_surjective b.val)
  have hfin : ∀ b : ℬ, ∀ n : ℕ, (A n ∩ B b).Finite := fun b n ↦ by
    refine Order.Ideal.disjoint_mkBooleanQuotient_finiteIdeal_iff.mp ?_
    rw [hA_mk n, hB_mk b]
    exact hdisj (e n).val (e n).property b.val b.property
  let f : ℬ → (ℕ → ℕ) := fun b n ↦ ((hfin b n).toFinset.sup id) + 1
  have hf_lt : ∀ b : ℬ, ∀ n : ℕ, ∀ m ∈ A n ∩ B b, m < f b n := fun b n m hm ↦
    Nat.lt_succ_of_le (Finset.le_sup (f := id) ((hfin b n).mem_toFinset.mpr hm))
  let ℱ : Set (ℕ → ℕ) := Set.range f
  have hℱ_unb : ¬ Topology.IsEventuallyBoundedSeq ℱ := by
    intro hbound
    rw [Topology.isEventuallyBoundedSeq_iff] at hbound
    obtain ⟨g, hg⟩ := hbound
    let C : Set ℕ := {m : ℕ | ∀ n : ℕ, m ∈ A n → m < g n}
    have hBC_fin : ∀ b : ℬ, (B b \ C).Finite := fun b ↦ by
      obtain ⟨N, hN⟩ := eventually_atTop.mp (hg (f b) ⟨b, rfl⟩)
      refine ((Finset.range N).finite_toSet.biUnion fun n _ ↦ hfin b n).subset ?_
      rintro m ⟨hmB, hmC⟩
      simp only [Set.mem_ofPred_eq, C, not_forall, not_lt] at hmC
      obtain ⟨n, hnA, hgn⟩ := hmC
      have hnN : n < N := by
        by_contra hn_ge
        rw [not_lt] at hn_ge
        exact (hgn.trans_lt (hf_lt b n m ⟨hnA, hmB⟩)).not_ge (hN n hn_ge)
      exact Set.mem_biUnion (Finset.mem_range.mpr hnN) ⟨hnA, hmB⟩
    apply hnosep
    refine ⟨I.mkBooleanQuotient C, ?_, fun a ha ↦ ?_, fun b hb ↦ ?_⟩
    · obtain ⟨b₀, hb₀⟩ := hℬ_ne
      have hle : b₀ ≤ I.mkBooleanQuotient C := by
        change (⟨b₀, hb₀⟩ : ℬ).val ≤ I.mkBooleanQuotient C
        rw [← hB_mk ⟨b₀, hb₀⟩, Order.Ideal.mkBooleanQuotient_finiteIdeal_le_iff]
        exact hBC_fin ⟨b₀, hb₀⟩
      intro hc
      rw [hc, le_bot_iff] at hle
      exact hℬ_bot (hle ▸ hb₀)
    · obtain ⟨n, hn⟩ := he ⟨a, ha⟩
      change Disjoint (⟨a, ha⟩ : 𝒜).val (I.mkBooleanQuotient C)
      rw [← hn, ← hA_mk n, Order.Ideal.disjoint_mkBooleanQuotient_finiteIdeal_iff]
      refine (Finset.range (g n)).finite_toSet.subset ?_
      rintro m ⟨hmA, hmC⟩
      exact Finset.mem_coe.mpr (Finset.mem_range.mpr (hmC n hmA))
    · change (⟨b, hb⟩ : ℬ).val ≤ I.mkBooleanQuotient C
      rw [← hB_mk ⟨b, hb⟩, Order.Ideal.mkBooleanQuotient_finiteIdeal_le_iff]
      exact hBC_fin ⟨b, hb⟩
  exact (Cardinal.boundingNumber_le_of_not_isEventuallyBoundedSeq hℱ_unb).trans
    Cardinal.mk_range_le

/-- **Rothberger's Gap Theorem (1941), existence**: $\mathcal{P}(\omega)/\mathrm{fin}$ admits a
Rothberger gap. -/
theorem hasRothbergerGap_pomegaFin :
    HasRothbergerGap (Order.Ideal.finiteIdeal ℕ).BooleanQuotient := by
  obtain ⟨𝒜, ℬ, hgap, -⟩ := exists_isRothbergerGap_pomegaFin_card_le_boundingNumber
  exact ⟨𝒜, ℬ, hgap⟩

/-- **Rothberger's Gap Theorem (1941), identity**:
$\mathfrak{b}(\mathcal{P}(\omega)/\mathrm{fin}) = \mathfrak{b}$. -/
theorem rothbergerGapNumber_pomegaFin_eq :
    rothbergerGapNumber (Order.Ideal.finiteIdeal ℕ).BooleanQuotient = Cardinal.boundingNumber := by
  refine le_antisymm ?_ ?_
  · obtain ⟨𝒜, ℬ, hgap, hle⟩ := exists_isRothbergerGap_pomegaFin_card_le_boundingNumber
    exact (rothbergerGapNumber_le_of_isRothbergerGap hgap).trans hle
  · rw [le_rothbergerGapNumber_iff hasRothbergerGap_pomegaFin]
    intro 𝒜 ℬ hgap
    exact boundingNumber_le_of_isRothbergerGap_pomegaFin hgap

/-- Exact attainment for Rothberger's Gap Theorem: $\mathcal{P}(\omega)/\mathrm{fin}$ admits a
Rothberger gap $(\mathcal{A}, \mathcal{B})$ with $\#\mathcal{B} = \mathfrak{b}$. -/
theorem exists_isRothbergerGap_pomegaFin_card_eq_boundingNumber :
    ∃ 𝒜 ℬ : Set (Order.Ideal.finiteIdeal ℕ).BooleanQuotient,
      IsRothbergerGap 𝒜 ℬ ∧ #ℬ = Cardinal.boundingNumber := by
  simpa only [rothbergerGapNumber_pomegaFin_eq] using
    exists_isRothbergerGap_card_eq hasRothbergerGap_pomegaFin

end RothbergerGapTheorem

end BooleanAlgebra

/-! ### Positive and negative witnesses -/

section Witnesses

namespace Topology

/-- Positive witness of an eventually unbounded family on `ℕ → ℕ`: `Set.univ` is not eventually
bounded. -/
theorem not_isEventuallyBoundedSeq_univ_nat :
    ¬ IsEventuallyBoundedSeq (Set.univ : Set (ℕ → ℕ)) :=
  fun h ↦ h.not_isDominatingSeq isDominatingSeq_univ_nat

/-- Negative witness of a countable infinite family failing unboundedness:
`{fun n ↦ k + n | k : ℕ}` is eventually bounded. -/
theorem isEventuallyBoundedSeq_range_add_nat :
    IsEventuallyBoundedSeq (Set.range fun k n : ℕ ↦ k + n) :=
  Cardinal.isEventuallyBoundedSeq_of_countable (Set.countable_range _)

/-- Negative witness for MAD maximality: the finite singleton `{Set.univ}` is not a maximal
almost disjoint family on `ℕ`. -/
theorem not_isMaximalAlmostDisjointFamily_singleton_univ :
    ¬ IsMaximalAlmostDisjointFamily ({Set.univ} : Set (Set ℕ)) := fun h ↦
  h.infinite (Set.finite_singleton Set.univ)

end Topology

namespace Set

/-- Positive witness for splitting families: the set `{Y : Set ℕ | Y.Infinite}` of all infinite
subsets of `ℕ` is splitting. -/
theorem isNatSplittingFamily_setOf_infinite : IsNatSplittingFamily {Y : Set ℕ | Y.Infinite} := by
  intro X hX
  obtain ⟨Y, hXY, hXsY⟩ := exists_infinite_split_of_infinite hX
  exact ⟨Y, hXY.mono inter_subset_right, hXY, hXsY⟩

/-- Negative witness for splitting families: the two-element partition into even and odd numbers is
not a splitting family on `ℕ`. -/
theorem not_isNatSplittingFamily_even_odd :
    ¬ IsNatSplittingFamily ({{n : ℕ | Even n}, {n : ℕ | Odd n}} : Set (Set ℕ)) := by
  intro h
  have heven_inf : ({n : ℕ | Even n} : Set ℕ).Infinite :=
    (infinite_range_of_injective (f := fun k : ℕ ↦ 2 * k)
      fun _ _ hab ↦ Nat.mul_left_cancel two_pos hab).mono
      (by rintro _ ⟨k, rfl⟩; exact ⟨k, two_mul k⟩)
  obtain ⟨Y, hY, hXY, hXsY⟩ := h {n : ℕ | Even n} heven_inf
  simp only [mem_insert_iff, mem_singleton_iff] at hY
  rcases hY with rfl | rfl
  · rw [sdiff_self] at hXsY
    exact hXsY finite_empty
  · have hemp : {n : ℕ | Even n} ∩ {n : ℕ | Odd n} = ∅ := by
      ext n
      simp only [mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
      exact fun he ho ↦ (Nat.not_odd_iff_even.mpr he) ho
    rw [hemp] at hXY
    exact hXY finite_empty

end Set

end Witnesses
