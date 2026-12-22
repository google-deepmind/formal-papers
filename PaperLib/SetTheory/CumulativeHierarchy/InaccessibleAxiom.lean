/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.SetTheory.CumulativeHierarchy.VonNeumannModels

/-!
# Tarski's Inaccessible Cardinal Axiom and Grothendieck's Universe Axiom

This module formalizes Tarski's Inaccessible Cardinal Axiom
(`PaperLib.Cardinal.InaccessibleCardinalAxiom`) and Grothendieck's Universe Axiom
(`PaperLib.ZFSet.GrothendieckUniverseAxiom`, together with the uncountable variant
`PaperLib.ZFSet.UncountableGrothendieckUniverseAxiom`) as canonical `Prop` hypotheses under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), proves their three-way
equivalence, derives conditional model-existence corollaries producing arbitrarily large transitive
stages `V_ κ.ord` satisfying `ZFSet.SatisfiesZFC`, and proves unconditional universe-lifted
realizations in `Cardinal.{u + 1}` / `ZFSet.{u + 1}` alongside countable sharpness refutations.

## Main definitions

- `PaperLib.Cardinal.InaccessibleCardinalAxiom`: Tarski's Inaccessible Cardinal Axiom asserting
  that every cardinal `μ : Cardinal.{u}` is strictly bounded above by a strongly inaccessible
  cardinal `κ`.
- `PaperLib.ZFSet.GrothendieckUniverseAxiom`: Grothendieck's Universe Axiom asserting that every
  set `x : ZFSet.{u}` belongs to some Grothendieck universe `U`.
- `PaperLib.ZFSet.UncountableGrothendieckUniverseAxiom`: the uncountable variant requiring every
  set `x : ZFSet.{u}` to belong to a Grothendieck universe `U` that also contains `ZFSet.omega`.

## Main results

- `PaperLib.Cardinal.inaccessibleCardinalAxiom_iff_not_bddAbove`,
  `PaperLib.Cardinal.InaccessibleCardinalAxiom.exists_gt`,
  `PaperLib.Cardinal.InaccessibleCardinalAxiom.exists_ge`,
  `PaperLib.Cardinal.InaccessibleCardinalAxiom.exists_isInaccessible`,
  `PaperLib.Cardinal.InaccessibleCardinalAxiom.not_bddAbove_isInaccessible`,
  `PaperLib.Cardinal.InaccessibleCardinalAxiom.exists_gt_mk`,
  `PaperLib.Cardinal.InaccessibleCardinalAxiom.exists_ord_gt`,
  `PaperLib.Cardinal.InaccessibleCardinalAxiom.exists_vonNeumann_satisfiesZFC_gt`,
  `PaperLib.Cardinal.InaccessibleCardinalAxiom.exists_vonNeumann_satisfiesZFC_gt_mk`: unboundedness
  characterization and conditional extraction of arbitrarily large strongly inaccessible cardinals
  and transitive stages modeling full first-order $\mathrm{ZFC}$.
- `PaperLib.Cardinal.exists_isInaccessible_gt_lift`,
  `PaperLib.Cardinal.exists_isInaccessible_gt_mk_ulift`,
  `PaperLib.Cardinal.exists_vonNeumann_satisfiesZFC_gt_lift`,
  `PaperLib.Cardinal.exists_vonNeumann_satisfiesZFC_gt_mk_ulift`,
  `PaperLib.Cardinal.not_isInaccessible_of_le_aleph0`,
  `PaperLib.Cardinal.not_isInaccessible_aleph0`,
  `PaperLib.Cardinal.not_isInaccessible_natCast`,
  `PaperLib.Cardinal.not_isInaccessible_zero`: unconditional two-universe realizations under
  standard Lean axioms and sharpness refutations at `≤ ℵ₀`.
- `PaperLib.ZFSet.IsGrothendieckUniverse.card_transitiveClosure_lt_card`,
  `PaperLib.ZFSet.IsGrothendieckUniverse.card_lt_card`,
  `PaperLib.ZFSet.grothendieckUniverseAxiom_iff_uncountableGrothendieckUniverseAxiom`,
  `PaperLib.Cardinal.inaccessibleCardinalAxiom_iff_uncountableGrothendieckUniverseAxiom`,
  `PaperLib.Cardinal.inaccessibleCardinalAxiom_iff_grothendieckUniverseAxiom`,
  `PaperLib.ZFSet.tarski_grothendieck_tfae`: hereditary cardinality bounds inside Grothendieck
  universes and the three-way Tarski–Grothendieck equivalence (`List.TFAE`).
- `PaperLib.ZFSet.GrothendieckUniverseAxiom.exists_satisfiesZFC_mem`,
  `PaperLib.ZFSet.card_ulift`,
  `PaperLib.ZFSet.exists_isGrothendieckUniverse_satisfiesZFC_ulift_mem`,
  `PaperLib.ZFSet.not_satisfiesZFCAxiom_empty_infinity`,
  `PaperLib.ZFSet.not_satisfiesZFC_empty`,
  `PaperLib.ZFSet.not_satisfiesZFC_of_isGrothendieckUniverse_of_card_le_aleph0`: conditional and
  universe-lifted Grothendieck universes modeling $\mathrm{ZFC}$, together with countable sharpness.

## References

- Alfred Tarski, *Über unerreichbare Kardinalzahlen*, Fundamenta Mathematicae **30** (1938),
  68–89, `doi:10.4064/fm-30-1-68-89`.
- Michael Artin, Alexander Grothendieck, and Jean-Louis Verdier, *Théorie des Topos et Cohomologie
  Étale des Schémas* (SGA 4), Tome 1, Exposé I, Appendice, Lecture Notes in Mathematics **269**,
  Springer-Verlag, Berlin, 1972, `doi:10.1007/bfb0061319`.
- Akihiro Kanamori, *The Higher Infinite*, Springer-Verlag, Berlin, 1997, §1,
  `doi:10.1007/978-3-662-13167-1`.
* Samuele Maschio, *Implicative models of intuitionistic set theory*, arXiv:2301.11740 (2023)
  (source licensed under CC BY 4.0).
-/

public section

universe u

namespace PaperLib

namespace Cardinal

open scoped _root_.Cardinal

/-! ### Tarski's Inaccessible Cardinal Axiom and conditional consequences -/

/-- **Tarski's Inaccessible Cardinal Axiom** (Tarski, *Fundamenta Mathematicae* 30 (1938), 68–89;
Kanamori, *The Higher Infinite*, §1): for every cardinal `μ`, there exists a strongly inaccessible
cardinal `κ` strictly greater than `μ`. -/
@[expose, pp_with_univ]
def InaccessibleCardinalAxiom : Prop :=
  ∀ μ : _root_.Cardinal.{u}, ∃ κ : _root_.Cardinal.{u}, μ < κ ∧ κ.IsInaccessible

/-- Unfolding equation for `PaperLib.Cardinal.InaccessibleCardinalAxiom`. -/
theorem inaccessibleCardinalAxiom_def :
    InaccessibleCardinalAxiom.{u} =
      ∀ μ : _root_.Cardinal.{u}, ∃ κ : _root_.Cardinal.{u}, μ < κ ∧ κ.IsInaccessible :=
  rfl

/-- Logical characterization of `PaperLib.Cardinal.InaccessibleCardinalAxiom`. -/
theorem inaccessibleCardinalAxiom_iff :
    InaccessibleCardinalAxiom.{u} ↔
      ∀ μ : _root_.Cardinal.{u}, ∃ κ : _root_.Cardinal.{u}, μ < κ ∧ κ.IsInaccessible :=
  Iff.rfl

/-- `PaperLib.Cardinal.InaccessibleCardinalAxiom` holds if and only if the set of strongly
inaccessible cardinals in `Cardinal.{u}` has no upper bound. -/
theorem inaccessibleCardinalAxiom_iff_not_bddAbove :
    InaccessibleCardinalAxiom.{u} ↔
      ¬ BddAbove {κ : _root_.Cardinal.{u} | κ.IsInaccessible} := by
  rw [inaccessibleCardinalAxiom_iff, BddAbove, Set.Nonempty]
  simp only [mem_upperBounds, Set.mem_ofPred_eq]
  push Not
  exact forall_congr' fun _ ↦ exists_congr fun _ ↦ and_comm

/-- Under `PaperLib.Cardinal.InaccessibleCardinalAxiom`, every cardinal `μ` is strictly bounded
above by a strongly inaccessible cardinal `κ`. -/
theorem InaccessibleCardinalAxiom.exists_gt (h : InaccessibleCardinalAxiom.{u})
    (μ : _root_.Cardinal.{u}) : ∃ κ : _root_.Cardinal.{u}, μ < κ ∧ κ.IsInaccessible :=
  h μ

/-- Under `PaperLib.Cardinal.InaccessibleCardinalAxiom`, every cardinal `μ` is bounded above
(`μ ≤ κ`) by a strongly inaccessible cardinal `κ`. -/
theorem InaccessibleCardinalAxiom.exists_ge (h : InaccessibleCardinalAxiom.{u})
    (μ : _root_.Cardinal.{u}) : ∃ κ : _root_.Cardinal.{u}, μ ≤ κ ∧ κ.IsInaccessible :=
  let ⟨κ, hlt, hκ⟩ := h μ
  ⟨κ, hlt.le, hκ⟩

/-- Under `PaperLib.Cardinal.InaccessibleCardinalAxiom`, there exists at least one strongly
inaccessible cardinal. -/
theorem InaccessibleCardinalAxiom.exists_isInaccessible (h : InaccessibleCardinalAxiom.{u}) :
    ∃ κ : _root_.Cardinal.{u}, κ.IsInaccessible :=
  let ⟨κ, _, hκ⟩ := h 0
  ⟨κ, hκ⟩

/-- Under `PaperLib.Cardinal.InaccessibleCardinalAxiom`, the set of strongly inaccessible cardinals
is not bounded above. -/
theorem InaccessibleCardinalAxiom.not_bddAbove_isInaccessible
    (h : InaccessibleCardinalAxiom.{u}) :
    ¬ BddAbove {κ : _root_.Cardinal.{u} | κ.IsInaccessible} :=
  inaccessibleCardinalAxiom_iff_not_bddAbove.mp h

/-- Under `PaperLib.Cardinal.InaccessibleCardinalAxiom`, for every carrier `X : Type u` there
exists a strongly inaccessible cardinal strictly exceeding `#X`. -/
theorem InaccessibleCardinalAxiom.exists_gt_mk (h : InaccessibleCardinalAxiom.{u})
    (X : Type u) : ∃ κ : _root_.Cardinal.{u}, #X < κ ∧ κ.IsInaccessible :=
  h #X

/-- Under `PaperLib.Cardinal.InaccessibleCardinalAxiom`, for every ordinal `α : Ordinal.{u}` there
exists a strongly inaccessible cardinal `κ` with `α < κ.ord`. -/
theorem InaccessibleCardinalAxiom.exists_ord_gt (h : InaccessibleCardinalAxiom.{u})
    (α : Ordinal.{u}) : ∃ κ : _root_.Cardinal.{u}, α < κ.ord ∧ κ.IsInaccessible := by
  obtain ⟨κ, hlt, hκ⟩ := h α.card
  exact ⟨κ, _root_.Cardinal.lt_ord.mpr hlt, hκ⟩

/-- Under `PaperLib.Cardinal.InaccessibleCardinalAxiom`, for every cardinal `μ` there exists a
strongly inaccessible cardinal `κ > μ` whose cumulative stage `ZFSet.vonNeumann κ.ord` satisfies
all nine first-order $\mathrm{ZFC}$ axioms. -/
theorem InaccessibleCardinalAxiom.exists_vonNeumann_satisfiesZFC_gt
    (h : InaccessibleCardinalAxiom.{u}) (μ : _root_.Cardinal.{u}) :
    ∃ κ : _root_.Cardinal.{u},
      μ < κ ∧ κ.IsInaccessible ∧ _root_.ZFSet.SatisfiesZFC (_root_.ZFSet.vonNeumann κ.ord) := by
  obtain ⟨κ, hlt, hκ⟩ := h μ
  exact ⟨κ, hlt, hκ, _root_.ZFSet.satisfiesZFC_vonNeumann_ord_of_isInaccessible hκ⟩

/-- Under `PaperLib.Cardinal.InaccessibleCardinalAxiom`, for every carrier `X : Type u` there
exists a strongly inaccessible cardinal `κ > #X` whose cumulative stage `ZFSet.vonNeumann κ.ord`
has cardinality `κ` and satisfies all nine first-order $\mathrm{ZFC}$ axioms. -/
theorem InaccessibleCardinalAxiom.exists_vonNeumann_satisfiesZFC_gt_mk
    (h : InaccessibleCardinalAxiom.{u}) (X : Type u) :
    ∃ κ : _root_.Cardinal.{u},
      #X < κ ∧ κ.IsInaccessible ∧ (_root_.ZFSet.vonNeumann κ.ord).card = κ ∧
        _root_.ZFSet.SatisfiesZFC (_root_.ZFSet.vonNeumann κ.ord) := by
  obtain ⟨κ, hlt, hκ, hZFC⟩ := h.exists_vonNeumann_satisfiesZFC_gt #X
  exact ⟨κ, hlt, hκ, (_root_.ZFSet.card_vonNeumann κ.ord).trans hκ.preBeth_ord, hZFC⟩

/-! ### Unconditional universe-lifted realizations and countable sharpness -/

/-- Unconditionally under standard Lean axioms, for every cardinal `μ : Cardinal.{u}` there exists
a strongly inaccessible cardinal `κ : Cardinal.{u + 1}` strictly greater than
`Cardinal.lift.{u + 1, u} μ` (witnessed by `Cardinal.univ.{u, u + 1}`). -/
theorem exists_isInaccessible_gt_lift (μ : _root_.Cardinal.{u}) :
    ∃ κ : _root_.Cardinal.{u + 1},
      _root_.Cardinal.lift.{u + 1, u} μ < κ ∧ κ.IsInaccessible :=
  ⟨_root_.Cardinal.univ.{u, u + 1}, _root_.Cardinal.lift_lt_univ μ,
    _root_.Cardinal.IsInaccessible.univ⟩

/-- Unconditionally under standard Lean axioms, for every carrier `X : Type u` there exists a
strongly inaccessible cardinal `κ : Cardinal.{u + 1}` strictly greater than `#(ULift.{u + 1} X)`. -/
theorem exists_isInaccessible_gt_mk_ulift (X : Type u) :
    ∃ κ : _root_.Cardinal.{u + 1}, #(ULift.{u + 1} X) < κ ∧ κ.IsInaccessible := by
  rw [_root_.Cardinal.mk_uLift]
  exact exists_isInaccessible_gt_lift #X

/-- Unconditionally under standard Lean axioms, for every cardinal `μ : Cardinal.{u}` there exists
a strongly inaccessible cardinal `κ : Cardinal.{u + 1}` strictly exceeding
`Cardinal.lift.{u + 1, u} μ` whose stage `ZFSet.vonNeumann κ.ord` has cardinality `κ` and satisfies
full first-order $\mathrm{ZFC}$. -/
theorem exists_vonNeumann_satisfiesZFC_gt_lift (μ : _root_.Cardinal.{u}) :
    ∃ κ : _root_.Cardinal.{u + 1},
      _root_.Cardinal.lift.{u + 1, u} μ < κ ∧ κ.IsInaccessible ∧
        (_root_.ZFSet.vonNeumann κ.ord).card = κ ∧
        _root_.ZFSet.SatisfiesZFC (_root_.ZFSet.vonNeumann κ.ord) :=
  ⟨_root_.Cardinal.univ.{u, u + 1}, _root_.Cardinal.lift_lt_univ μ,
    _root_.Cardinal.IsInaccessible.univ,
    (_root_.ZFSet.card_vonNeumann _).trans _root_.Cardinal.IsInaccessible.univ.preBeth_ord,
    _root_.ZFSet.satisfiesZFC_vonNeumann_ord_of_isInaccessible _root_.Cardinal.IsInaccessible.univ⟩

/-- Unconditionally under standard Lean axioms, for every carrier `X : Type u` there exists a
strongly inaccessible cardinal `κ : Cardinal.{u + 1}` strictly exceeding `#(ULift.{u + 1} X)` whose
stage `ZFSet.vonNeumann κ.ord` has cardinality `κ` and satisfies full first-order $\mathrm{ZFC}$. -/
theorem exists_vonNeumann_satisfiesZFC_gt_mk_ulift (X : Type u) :
    ∃ κ : _root_.Cardinal.{u + 1},
      #(ULift.{u + 1} X) < κ ∧ κ.IsInaccessible ∧
        (_root_.ZFSet.vonNeumann κ.ord).card = κ ∧
        _root_.ZFSet.SatisfiesZFC (_root_.ZFSet.vonNeumann κ.ord) := by
  rw [_root_.Cardinal.mk_uLift]
  exact exists_vonNeumann_satisfiesZFC_gt_lift #X

/-- Sharpness at countable and finite cardinals: no cardinal `κ ≤ ℵ₀` is strongly inaccessible. -/
theorem not_isInaccessible_of_le_aleph0 {κ : _root_.Cardinal.{u}}
    (h : κ ≤ _root_.Cardinal.aleph0) : ¬ κ.IsInaccessible :=
  fun hκ ↦ hκ.aleph0_lt.not_ge h

/-- `ℵ₀` is not strongly inaccessible. -/
theorem not_isInaccessible_aleph0 :
    ¬ (_root_.Cardinal.aleph0 : _root_.Cardinal.{u}).IsInaccessible :=
  not_isInaccessible_of_le_aleph0 le_rfl

/-- No finite cardinal `(n : Cardinal.{u})` is strongly inaccessible. -/
theorem not_isInaccessible_natCast (n : ℕ) : ¬ (n : _root_.Cardinal.{u}).IsInaccessible :=
  not_isInaccessible_of_le_aleph0 (_root_.Cardinal.natCast_lt_aleph0 (n := n)).le

/-- `0` is not strongly inaccessible. -/
theorem not_isInaccessible_zero : ¬ (0 : _root_.Cardinal.{u}).IsInaccessible :=
  not_isInaccessible_of_le_aleph0 bot_le

end Cardinal

namespace ZFSet

open _root_.ZFSet

/-! ### Grothendieck's Universe Axiom and uncountable strengthening -/

/-- **Grothendieck's Universe Axiom** (Artin, Grothendieck, and Verdier, *Théorie des Topos et
Cohomologie Étale des Schémas* (SGA 4), Tome 1, Exposé I, Appendice, Lecture Notes in Mathematics
269 (1972)): every set `x` belongs to some Grothendieck universe `U`. -/
@[expose, pp_with_univ]
def GrothendieckUniverseAxiom : Prop :=
  ∀ x : _root_.ZFSet.{u}, ∃ U : _root_.ZFSet.{u}, x ∈ U ∧ IsGrothendieckUniverse U

/-- Unfolding equation for `PaperLib.ZFSet.GrothendieckUniverseAxiom`. -/
theorem grothendieckUniverseAxiom_def :
    GrothendieckUniverseAxiom.{u} =
      ∀ x : _root_.ZFSet.{u}, ∃ U : _root_.ZFSet.{u}, x ∈ U ∧ IsGrothendieckUniverse U :=
  rfl

/-- Logical characterization of `PaperLib.ZFSet.GrothendieckUniverseAxiom`. -/
theorem grothendieckUniverseAxiom_iff :
    GrothendieckUniverseAxiom.{u} ↔
      ∀ x : _root_.ZFSet.{u}, ∃ U : _root_.ZFSet.{u}, x ∈ U ∧ IsGrothendieckUniverse U :=
  Iff.rfl

/-- Under `PaperLib.ZFSet.GrothendieckUniverseAxiom`, every set `x` belongs to a Grothendieck
universe `U`. -/
theorem GrothendieckUniverseAxiom.exists_mem (h : GrothendieckUniverseAxiom.{u})
    (x : _root_.ZFSet.{u}) :
    ∃ U : _root_.ZFSet.{u}, x ∈ U ∧ IsGrothendieckUniverse U :=
  h x

/-- **Uncountable Grothendieck Universe Axiom**: every set `x` belongs to some Grothendieck universe
`U` that also contains `ZFSet.omega`. -/
@[expose, pp_with_univ]
def UncountableGrothendieckUniverseAxiom : Prop :=
  ∀ x : _root_.ZFSet.{u},
    ∃ U : _root_.ZFSet.{u}, x ∈ U ∧ _root_.ZFSet.omega ∈ U ∧ IsGrothendieckUniverse U

/-- Unfolding equation for `PaperLib.ZFSet.UncountableGrothendieckUniverseAxiom`. -/
theorem uncountableGrothendieckUniverseAxiom_def :
    UncountableGrothendieckUniverseAxiom.{u} =
      ∀ x : _root_.ZFSet.{u},
        ∃ U : _root_.ZFSet.{u}, x ∈ U ∧ _root_.ZFSet.omega ∈ U ∧ IsGrothendieckUniverse U :=
  rfl

/-- Logical characterization of `PaperLib.ZFSet.UncountableGrothendieckUniverseAxiom`. -/
theorem uncountableGrothendieckUniverseAxiom_iff :
    UncountableGrothendieckUniverseAxiom.{u} ↔
      ∀ x : _root_.ZFSet.{u},
        ∃ U : _root_.ZFSet.{u}, x ∈ U ∧ _root_.ZFSet.omega ∈ U ∧ IsGrothendieckUniverse U :=
  Iff.rfl

/-- Under `PaperLib.ZFSet.UncountableGrothendieckUniverseAxiom`, every set `x` belongs to a
Grothendieck universe `U` containing `ZFSet.omega`. -/
theorem UncountableGrothendieckUniverseAxiom.exists_mem
    (h : UncountableGrothendieckUniverseAxiom.{u}) (x : _root_.ZFSet.{u}) :
    ∃ U : _root_.ZFSet.{u}, x ∈ U ∧ _root_.ZFSet.omega ∈ U ∧ IsGrothendieckUniverse U :=
  h x

/-- Every element `x` of a Grothendieck universe `U` has transitive closure of cardinality strictly
below `U.card`. -/
theorem IsGrothendieckUniverse.card_transitiveClosure_lt_card {U x : _root_.ZFSet.{u}}
    [IsGrothendieckUniverse U] (hx : x ∈ U) :
    x.transitiveClosure.card < U.card := by
  have hU_eq : U = H_ U.card :=
    _root_.ZFSet.IsGrothendieckUniverse.eq_hereditarilyLt_card_of_nonempty ⟨x, hx⟩
  exact mem_hereditarilyLt_iff.mp (hU_eq ▸ hx)

/-- Every element `x` of a Grothendieck universe `U` has cardinality strictly below `U.card`. -/
theorem IsGrothendieckUniverse.card_lt_card {U x : _root_.ZFSet.{u}} [IsGrothendieckUniverse U]
    (hx : x ∈ U) : x.card < U.card := by
  have hU_eq : U = H_ U.card :=
    _root_.ZFSet.IsGrothendieckUniverse.eq_hereditarilyLt_card_of_nonempty ⟨x, hx⟩
  exact card_lt_of_mem_hereditarilyLt (hU_eq ▸ hx)

/-! ### Tarski–Grothendieck equivalence -/

/-- `PaperLib.ZFSet.UncountableGrothendieckUniverseAxiom` implies
`PaperLib.ZFSet.GrothendieckUniverseAxiom`. -/
theorem UncountableGrothendieckUniverseAxiom.grothendieckUniverseAxiom
    (h : UncountableGrothendieckUniverseAxiom.{u}) : GrothendieckUniverseAxiom.{u} :=
  fun x ↦ let ⟨U, hx, _, hU⟩ := h x; ⟨U, hx, hU⟩

/-- `PaperLib.ZFSet.GrothendieckUniverseAxiom` implies
`PaperLib.ZFSet.UncountableGrothendieckUniverseAxiom` by enclosing `{x, ZFSet.omega}` in a
Grothendieck universe and applying transitivity. -/
theorem GrothendieckUniverseAxiom.uncountableGrothendieckUniverseAxiom
    (h : GrothendieckUniverseAxiom.{u}) : UncountableGrothendieckUniverseAxiom.{u} := by
  intro x
  obtain ⟨U, hpU, hU⟩ := h {x, _root_.ZFSet.omega.{u}}
  exact ⟨U, hU.isTransitive.mem_trans (mem_pair.mpr (Or.inl rfl)) hpU,
    hU.isTransitive.mem_trans (mem_pair.mpr (Or.inr rfl)) hpU, hU⟩

/-- Grothendieck's Universe Axiom is equivalent to the Uncountable Grothendieck Universe Axiom. -/
theorem grothendieckUniverseAxiom_iff_uncountableGrothendieckUniverseAxiom :
    GrothendieckUniverseAxiom.{u} ↔ UncountableGrothendieckUniverseAxiom.{u} :=
  ⟨GrothendieckUniverseAxiom.uncountableGrothendieckUniverseAxiom,
    UncountableGrothendieckUniverseAxiom.grothendieckUniverseAxiom⟩

end ZFSet

namespace Cardinal

/-- `PaperLib.Cardinal.InaccessibleCardinalAxiom` implies
`PaperLib.ZFSet.UncountableGrothendieckUniverseAxiom`. -/
theorem InaccessibleCardinalAxiom.uncountableGrothendieckUniverseAxiom
    (h : InaccessibleCardinalAxiom.{u}) :
    PaperLib.ZFSet.UncountableGrothendieckUniverseAxiom.{u} := by
  intro x
  obtain ⟨κ, hlt, hκ⟩ := h.exists_ord_gt x.rank
  exact ⟨_root_.ZFSet.vonNeumann κ.ord, _root_.ZFSet.mem_vonNeumann.mpr hlt,
    hκ.omega_mem_vonNeumann_ord, hκ.isGrothendieckUniverse_vonNeumann_ord⟩

end Cardinal

namespace ZFSet

open _root_.ZFSet

/-- `PaperLib.ZFSet.UncountableGrothendieckUniverseAxiom` implies
`PaperLib.Cardinal.InaccessibleCardinalAxiom`. -/
theorem UncountableGrothendieckUniverseAxiom.inaccessibleCardinalAxiom
    (h : UncountableGrothendieckUniverseAxiom.{u}) :
    PaperLib.Cardinal.InaccessibleCardinalAxiom.{u} := by
  intro μ
  obtain ⟨U, hvU, hωU, hU⟩ := h (V_ μ.ord)
  let _ : IsGrothendieckUniverse U := hU
  have hκ : U.card.IsInaccessible :=
    _root_.ZFSet.IsGrothendieckUniverse.isInaccessible_card_of_omega_mem hωU
  have hU_eq : U = V_ U.card.ord :=
    _root_.ZFSet.IsGrothendieckUniverse.eq_vonNeumann_ord_card_of_omega_mem hωU
  have hrank : (V_ μ.ord).rank < U.card.ord := mem_vonNeumann.mp (hU_eq ▸ hvU)
  have hord_lt : μ.ord < U.card.ord := by rwa [rank_vonNeumann] at hrank
  exact ⟨U.card, _root_.Cardinal.ord_lt_ord.mp hord_lt, hκ⟩

end ZFSet

namespace Cardinal

/-- **Tarski–Grothendieck Equivalence (Uncountable Form)**: Tarski's Inaccessible Cardinal Axiom is
equivalent to the Uncountable Grothendieck Universe Axiom. -/
theorem inaccessibleCardinalAxiom_iff_uncountableGrothendieckUniverseAxiom :
    InaccessibleCardinalAxiom.{u} ↔ PaperLib.ZFSet.UncountableGrothendieckUniverseAxiom.{u} :=
  ⟨InaccessibleCardinalAxiom.uncountableGrothendieckUniverseAxiom,
    PaperLib.ZFSet.UncountableGrothendieckUniverseAxiom.inaccessibleCardinalAxiom⟩

/-- **Tarski–Grothendieck Equivalence**: Tarski's Inaccessible Cardinal Axiom is equivalent to
Grothendieck's Universe Axiom. -/
theorem inaccessibleCardinalAxiom_iff_grothendieckUniverseAxiom :
    InaccessibleCardinalAxiom.{u} ↔ PaperLib.ZFSet.GrothendieckUniverseAxiom.{u} :=
  inaccessibleCardinalAxiom_iff_uncountableGrothendieckUniverseAxiom.trans
    PaperLib.ZFSet.grothendieckUniverseAxiom_iff_uncountableGrothendieckUniverseAxiom.symm

/-- `PaperLib.Cardinal.InaccessibleCardinalAxiom` implies
`PaperLib.ZFSet.GrothendieckUniverseAxiom`. -/
theorem InaccessibleCardinalAxiom.grothendieckUniverseAxiom
    (h : InaccessibleCardinalAxiom.{u}) : PaperLib.ZFSet.GrothendieckUniverseAxiom.{u} :=
  inaccessibleCardinalAxiom_iff_grothendieckUniverseAxiom.mp h

end Cardinal

namespace ZFSet

open _root_.ZFSet

/-- `PaperLib.ZFSet.GrothendieckUniverseAxiom` implies
`PaperLib.Cardinal.InaccessibleCardinalAxiom`. -/
theorem GrothendieckUniverseAxiom.inaccessibleCardinalAxiom
    (h : GrothendieckUniverseAxiom.{u}) : PaperLib.Cardinal.InaccessibleCardinalAxiom.{u} :=
  PaperLib.Cardinal.inaccessibleCardinalAxiom_iff_grothendieckUniverseAxiom.mpr h

/-- **Three-Way Tarski–Grothendieck Equivalence (`List.TFAE`)**: Tarski's Inaccessible Cardinal
Axiom, Grothendieck's Universe Axiom, and the Uncountable Grothendieck Universe Axiom are pairwise
equivalent. -/
theorem tarski_grothendieck_tfae :
    [PaperLib.Cardinal.InaccessibleCardinalAxiom.{u},
     GrothendieckUniverseAxiom.{u},
     UncountableGrothendieckUniverseAxiom.{u}].TFAE := by
  intro a ha b hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
  · exact Iff.rfl
  · exact PaperLib.Cardinal.inaccessibleCardinalAxiom_iff_grothendieckUniverseAxiom
  · exact PaperLib.Cardinal.inaccessibleCardinalAxiom_iff_uncountableGrothendieckUniverseAxiom
  · exact PaperLib.Cardinal.inaccessibleCardinalAxiom_iff_grothendieckUniverseAxiom.symm
  · exact Iff.rfl
  · exact grothendieckUniverseAxiom_iff_uncountableGrothendieckUniverseAxiom
  · exact PaperLib.Cardinal.inaccessibleCardinalAxiom_iff_uncountableGrothendieckUniverseAxiom.symm
  · exact grothendieckUniverseAxiom_iff_uncountableGrothendieckUniverseAxiom.symm
  · exact Iff.rfl

/-! ### ZFC models from Grothendieck universes, universe lifting, and sharpness -/

/-- Under `PaperLib.ZFSet.GrothendieckUniverseAxiom`, every set `x` belongs to an uncountable
Grothendieck universe `U` of strongly inaccessible cardinality `U.card > x.card` that satisfies all
nine first-order $\mathrm{ZFC}$ axioms. -/
theorem GrothendieckUniverseAxiom.exists_satisfiesZFC_mem (h : GrothendieckUniverseAxiom.{u})
    (x : _root_.ZFSet.{u}) :
    ∃ U : _root_.ZFSet.{u},
      x ∈ U ∧ _root_.ZFSet.omega ∈ U ∧ IsGrothendieckUniverse U ∧
        U.card.IsInaccessible ∧ x.card < U.card ∧ SatisfiesZFC U := by
  obtain ⟨U, hxU, hωU, hU⟩ := h.uncountableGrothendieckUniverseAxiom x
  let _ : IsGrothendieckUniverse U := hU
  exact ⟨U, hxU, hωU, hU,
    _root_.ZFSet.IsGrothendieckUniverse.isInaccessible_card_of_omega_mem hωU,
    IsGrothendieckUniverse.card_lt_card hxU,
    satisfiesZFC_of_isGrothendieckUniverse_of_omega_mem hωU⟩

/-- `ZFSet.ulift` preserves set cardinality up to `Cardinal.lift.{u + 1, u}`. -/
@[simp]
theorem card_ulift (x : _root_.ZFSet.{u}) :
    (ulift.{u} x).card = _root_.Cardinal.lift.{u + 1, u} x.card := by
  let e : x ≃ ulift.{u} x :=
    { toFun := fun y ↦ ⟨ulift.{u} y.val, ulift_mem_ulift_iff.mpr y.property⟩
      invFun := fun z ↦ ⟨(mem_ulift_iff.mp z.property).choose,
          (mem_ulift_iff.mp z.property).choose_spec.1⟩
      left_inv := fun y ↦ Subtype.ext <| ulift_injective <|
        (mem_ulift_iff.mp (ulift_mem_ulift_iff.mpr y.property)).choose_spec.2
      right_inv := fun z ↦ Subtype.ext (mem_ulift_iff.mp z.property).choose_spec.2 }
  have hmk : _root_.Cardinal.lift.{u + 1, u + 2} (_root_.Cardinal.mk ↥(ulift.{u} x)) =
      _root_.Cardinal.lift.{u + 2, u + 1} (_root_.Cardinal.mk ↥x) :=
    _root_.Cardinal.lift_mk_eq'.mpr ⟨e.symm⟩
  rw [_root_.Cardinal.lift_id'.{u + 1, u + 2}, cardinalMk_coe_sort, cardinalMk_coe_sort] at hmk
  exact _root_.Cardinal.lift_injective.{u + 2, u + 1} hmk

/-- Unconditionally under standard Lean axioms, for every set `x : ZFSet.{u}`, its universe lift
`ulift.{u} x` belongs to an uncountable Grothendieck universe `U : ZFSet.{u + 1}` of strongly
inaccessible cardinality `U.card > Cardinal.lift.{u + 1, u} x.card` satisfying full first-order
$\mathrm{ZFC}$ (witnessed by `V_ Ordinal.univ.{u, u + 1}`). -/
theorem exists_isGrothendieckUniverse_satisfiesZFC_ulift_mem (x : _root_.ZFSet.{u}) :
    ∃ U : _root_.ZFSet.{u + 1},
      ulift.{u} x ∈ U ∧ _root_.ZFSet.omega.{u + 1} ∈ U ∧ IsGrothendieckUniverse U ∧
        U.card.IsInaccessible ∧ _root_.Cardinal.lift.{u + 1, u} x.card < U.card ∧
        SatisfiesZFC U := by
  refine ⟨V_ Ordinal.univ.{u, u + 1}, ulift_mem_vonNeumann_univ x, omega_mem_vonNeumann_univ,
    inferInstance, ?_, ?_, satisfiesZFC_vonNeumann_univ⟩
  · rw [card_vonNeumann_univ]
    exact _root_.Cardinal.IsInaccessible.univ
  · rw [← card_ulift]
    exact IsGrothendieckUniverse.card_lt_card (ulift_mem_vonNeumann_univ x)

/-- The empty Grothendieck universe `∅` fails the Axiom of Infinity. -/
theorem not_satisfiesZFCAxiom_empty_infinity :
    ¬ SatisfiesZFCAxiom (∅ : _root_.ZFSet.{u}) .infinity :=
  fun ⟨_, hI, _⟩ ↦ notMem_empty _ hI

/-- The empty Grothendieck universe `∅` does not satisfy full first-order $\mathrm{ZFC}$. -/
theorem not_satisfiesZFC_empty : ¬ SatisfiesZFC (∅ : _root_.ZFSet.{u}) :=
  fun h ↦ not_satisfiesZFCAxiom_empty_infinity (h .infinity)

/-- Countable sharpness for Grothendieck universes: no Grothendieck universe `U` with
`U.card ≤ ℵ₀` satisfies full first-order $\mathrm{ZFC}$. -/
theorem not_satisfiesZFC_of_isGrothendieckUniverse_of_card_le_aleph0 {U : _root_.ZFSet.{u}}
    [IsGrothendieckUniverse U] (hU : U.card ≤ _root_.Cardinal.aleph0) :
    ¬ SatisfiesZFC U := by
  rcases isGrothendieckUniverse_iff_trichotomy.mp (inferInstance : IsGrothendieckUniverse U) with
    rfl | rfl | ⟨κ, hκ, rfl⟩
  · exact not_satisfiesZFC_empty
  · exact fun h ↦ not_satisfiesZ_vonNeumann_omega0 h.satisfiesZ
  · rw [card_vonNeumann, hκ.preBeth_ord] at hU
    exact (PaperLib.Cardinal.not_isInaccessible_of_le_aleph0 hU hκ).elim

end ZFSet

end PaperLib
