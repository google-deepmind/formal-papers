module

public import PaperLib.Computability.Halting.Completeness
public import PaperLib.Computability.Primrec.NormalForm
public import TauCeti.Computability.Inseparable

import TauCeti.Computability.Hierarchy.Closure

/-!
# Shoenfield's Splitting Theorem for Computably Enumerable Sets

This module formalizes Shoenfield's splitting construction for computably enumerable subsets of
`ℕ` via Kleene's computation predicate `Nat.KleeneT`, parameterized code currying
`Nat.Partrec.Code.curry`, and the `Δ⁰₁`–Turing-reducibility equivalence.

For any Gödel index `a : ℕ` with c.e. domain `shoenfieldA a = W_a`, comparing computation
witnesses of `shoenfieldA a` against the universal diagonal race set
`shoenfieldZ = {x | ∃ z, Nat.KleeneT x.unpair.2 x z}` partitions successful diagonal races
into two disjoint c.e. sets `shoenfieldB a` and `shoenfieldC a`, both Turing reducible to
`shoenfieldA a`, such that every c.e. set `D` separating `shoenfieldB a` from `shoenfieldC a`
computes `shoenfieldA a`. In particular, whenever `shoenfieldA a` is noncomputable,
`shoenfieldB a` and `shoenfieldC a` are computably inseparable noncomputable c.e. sets below
`shoenfieldA a`.

## Main declarations

- `Nat.Partrec.Code.shoenfieldA`, `Nat.Partrec.Code.shoenfieldA_eq_domSet`,
  `Nat.Partrec.Code.rePred_mem_shoenfieldA`: Kleene-witness presentation of the `a`-th c.e. set
  `W_a` on `ℕ`.
- `Nat.Partrec.Code.shoenfieldZ`, `Nat.Partrec.Code.shoenfieldZ_eq_domSet`,
  `Nat.Partrec.Code.rePred_mem_shoenfieldZ`: universal diagonal c.e. set indexed by the second
  Cantor coordinate.
- `Nat.Partrec.Code.shoenfieldB`, `Nat.Partrec.Code.shoenfieldBBot`,
  `Nat.Partrec.Code.shoenfieldC`, `Nat.Partrec.Code.mem_shoenfieldC_iff_exists_le`,
  `Nat.Partrec.Code.disjoint_shoenfieldB_shoenfieldC`,
  `Nat.Partrec.Code.not_mem_shoenfieldB_iff`, `Nat.Partrec.Code.not_mem_shoenfieldC_iff`:
  stage-race splitting sets and their uniqueness-based partition laws.
- `Nat.Partrec.Code.shoenfieldBCode`, `Nat.Partrec.Code.primrec_shoenfieldBCode`,
  `Nat.Partrec.Code.computable_shoenfieldBCode`, `Nat.Partrec.Code.shoenfieldBCode_injective`,
  `Nat.Partrec.Code.domSet_shoenfieldBCode`, `Nat.Partrec.Code.dom_eval_shoenfieldBCode_iff`,
  `Nat.Partrec.Code.rePred_mem_shoenfieldB`,
  `Nat.Partrec.Code.shoenfieldCCode`, `Nat.Partrec.Code.primrec_shoenfieldCCode`,
  `Nat.Partrec.Code.computable_shoenfieldCCode`, `Nat.Partrec.Code.shoenfieldCCode_injective`,
  `Nat.Partrec.Code.domSet_shoenfieldCCode`, `Nat.Partrec.Code.dom_eval_shoenfieldCCode_iff`,
  `Nat.Partrec.Code.rePred_mem_shoenfieldC`:
  uniform primitive recursive and injective code compilers for `shoenfieldB` and `shoenfieldC`.
- `Nat.Partrec.Code.turingReducible_shoenfieldB`,
  `Nat.Partrec.Code.turingReducible_shoenfieldC`,
  `Nat.Partrec.Code.mem_shoenfieldA_iff_pair_mem_shoenfieldB`,
  `Nat.Partrec.Code.turingReducible_shoenfieldA_of_separates`,
  `Nat.Partrec.Code.shoenfield_splitting`,
  `Nat.Partrec.Code.exists_rePred_splitting_of_rePred`,
  `Nat.Partrec.Code.computablyInseparable_shoenfield_of_not_computablePred`,
  `Nat.Partrec.Code.exists_computablyInseparable_rePred_turingReducible`: Shoenfield's splitting
  theorem and computable inseparability below any noncomputable c.e. set.
- `Nat.Partrec.Code.exists_noncomputable_shoenfield_splitting`,
  `Nat.Partrec.Code.shoenfieldA_encode_divergent`,
  `Nat.Partrec.Code.shoenfieldB_encode_divergent`,
  `Nat.Partrec.Code.shoenfieldC_encode_divergent`,
  `Nat.Partrec.Code.not_computablyInseparable_shoenfield_divergent`: non-vacuity witness on
  `Nat.Partrec.diagonalHaltingSet` and degenerate sharpness witness on an empty c.e. set.
-/

public section

open Encodable Denumerable TauCeti.ArithmeticalHierarchy
open scoped Computability

namespace Nat.Partrec.Code

/-! ### Target c.e. set `shoenfieldA` and diagonal race set `shoenfieldZ` -/

/-- The `a`-th computably enumerable set of natural numbers expressed via Kleene's computation
predicate: `{w | ∃ y, Nat.KleeneT a w y}`. -/
def shoenfieldA (a : ℕ) : Set ℕ :=
  {w | ∃ y, Nat.KleeneT a w y}

/-- Definitional unfolding of `Nat.Partrec.Code.shoenfieldA`. -/
theorem shoenfieldA_def (a : ℕ) : shoenfieldA a = {w | ∃ y, Nat.KleeneT a w y} :=
  (rfl)

/-- Membership in `shoenfieldA a` holds if and only if there is a Kleene computation witness
`Nat.KleeneT a w y`. -/
@[simp, grind =]
theorem mem_shoenfieldA {a w : ℕ} : w ∈ shoenfieldA a ↔ ∃ y, Nat.KleeneT a w y :=
  Iff.rfl

/-- `shoenfieldA a` coincides with the coded c.e. domain `(Denumerable.ofNat Code a).domSet`. -/
theorem shoenfieldA_eq_domSet (a : ℕ) :
    shoenfieldA a = (Denumerable.ofNat Code a).domSet := by
  ext w
  simp [Nat.dom_eval_ofNat_iff_exists_kleeneT]

/-- For every index `a : ℕ`, membership in `shoenfieldA a` is computably enumerable. -/
theorem rePred_mem_shoenfieldA (a : ℕ) : REPred (· ∈ shoenfieldA a) := by
  rw [shoenfieldA_eq_domSet]
  exact (Denumerable.ofNat Code a).rePred_mem_domSet

/-- The universal diagonal c.e. race set `{x | ∃ z, Nat.KleeneT x.unpair.2 x z}` testing whether
the code indexed by the second Cantor projection `x.unpair.2` halts on `x`. -/
def shoenfieldZ : Set ℕ :=
  {x | ∃ z, Nat.KleeneT x.unpair.2 x z}

/-- Definitional unfolding of `Nat.Partrec.Code.shoenfieldZ`. -/
theorem shoenfieldZ_def : shoenfieldZ = {x | ∃ z, Nat.KleeneT x.unpair.2 x z} :=
  (rfl)

/-- Membership in `shoenfieldZ` holds if and only if there is a Kleene witness
`Nat.KleeneT x.unpair.2 x z`. -/
@[simp, grind =]
theorem mem_shoenfieldZ {x : ℕ} : x ∈ shoenfieldZ ↔ ∃ z, Nat.KleeneT x.unpair.2 x z :=
  Iff.rfl

/-- Explicit Cantor-pair characterization of `shoenfieldZ`. -/
theorem mem_shoenfieldZ_pair {w d : ℕ} :
    Nat.pair w d ∈ shoenfieldZ ↔ ∃ z, Nat.KleeneT d (Nat.pair w d) z := by
  simp

/-- Membership in `shoenfieldZ` is equivalent to halting of `Denumerable.ofNat Code x.unpair.2`
on `x`. -/
theorem shoenfieldZ_eq_domSet :
    shoenfieldZ = {x | x ∈ (Denumerable.ofNat Code x.unpair.2).domSet} := by
  ext x
  simp [Nat.dom_eval_ofNat_iff_exists_kleeneT]

/-- Membership in `shoenfieldZ` is computably enumerable. -/
theorem rePred_mem_shoenfieldZ : REPred (· ∈ shoenfieldZ) := by
  refine rePred_iff_exists_primrecRel.2
    ⟨fun x z ↦ Nat.KleeneT x.unpair.2 x z, ?_, fun _ ↦ Iff.rfl⟩
  exact _root_.Primrec.nat_kleeneT.comp
    ((_root_.Primrec.snd.comp (_root_.Primrec.unpair.comp _root_.Primrec.fst)).pair
      (_root_.Primrec.fst.pair _root_.Primrec.snd))

/-! ### The Shoenfield splitting sets and witness-uniqueness partition laws -/

/-- The first Shoenfield splitting set for `a`: pairs `x = ⟨w, d⟩` where `w` enters
`shoenfieldA a` strictly before `x` enters `shoenfieldZ`. -/
def shoenfieldB (a : ℕ) : Set ℕ :=
  {x | ∃ y, Nat.KleeneT a x.unpair.1 y ∧ ∀ z ≤ y, ¬ Nat.KleeneT x.unpair.2 x z}

/-- Definitional unfolding of `Nat.Partrec.Code.shoenfieldB`. -/
theorem shoenfieldB_def (a : ℕ) :
    shoenfieldB a =
      {x | ∃ y, Nat.KleeneT a x.unpair.1 y ∧ ∀ z ≤ y, ¬ Nat.KleeneT x.unpair.2 x z} :=
  (rfl)

/-- Membership characterization of `shoenfieldB a`. -/
@[simp, grind =]
theorem mem_shoenfieldB {a x : ℕ} :
    x ∈ shoenfieldB a ↔
      ∃ y, Nat.KleeneT a x.unpair.1 y ∧ ∀ z ≤ y, ¬ Nat.KleeneT x.unpair.2 x z :=
  Iff.rfl

/-- Explicit Cantor-pair membership characterization of `shoenfieldB a`. -/
theorem mem_shoenfieldB_pair {a w d : ℕ} :
    Nat.pair w d ∈ shoenfieldB a ↔
      ∃ y, Nat.KleeneT a w y ∧ ∀ z ≤ y, ¬ Nat.KleeneT d (Nat.pair w d) z := by
  simp

/-- Auxiliary race set where `x` enters `shoenfieldZ` at a witness `z` strictly before or no
later than any witness `y` of `x.unpair.1 ∈ shoenfieldA a`. -/
def shoenfieldBBot (a : ℕ) : Set ℕ :=
  {x | ∃ z, Nat.KleeneT x.unpair.2 x z ∧ ∀ y < z, ¬ Nat.KleeneT a x.unpair.1 y}

/-- Definitional unfolding of `Nat.Partrec.Code.shoenfieldBBot`. -/
theorem shoenfieldBBot_def (a : ℕ) :
    shoenfieldBBot a =
      {x | ∃ z, Nat.KleeneT x.unpair.2 x z ∧ ∀ y < z, ¬ Nat.KleeneT a x.unpair.1 y} :=
  (rfl)

/-- Membership characterization of `shoenfieldBBot a`. -/
@[simp, grind =]
theorem mem_shoenfieldBBot {a x : ℕ} :
    x ∈ shoenfieldBBot a ↔
      ∃ z, Nat.KleeneT x.unpair.2 x z ∧ ∀ y < z, ¬ Nat.KleeneT a x.unpair.1 y :=
  Iff.rfl

/-- Explicit Cantor-pair membership characterization of `shoenfieldBBot a`. -/
theorem mem_shoenfieldBBot_pair {a w d : ℕ} :
    Nat.pair w d ∈ shoenfieldBBot a ↔
      ∃ z, Nat.KleeneT d (Nat.pair w d) z ∧ ∀ y < z, ¬ Nat.KleeneT a w y := by
  simp

/-- The second Shoenfield splitting set for `a`: pairs `x = ⟨w, d⟩` such that
`w ∈ shoenfieldA a` and `x ∈ shoenfieldBBot a`. -/
def shoenfieldC (a : ℕ) : Set ℕ :=
  {x | x.unpair.1 ∈ shoenfieldA a ∧ x ∈ shoenfieldBBot a}

/-- Definitional unfolding of `Nat.Partrec.Code.shoenfieldC`. -/
theorem shoenfieldC_def (a : ℕ) :
    shoenfieldC a = {x | x.unpair.1 ∈ shoenfieldA a ∧ x ∈ shoenfieldBBot a} :=
  (rfl)

/-- Membership characterization of `shoenfieldC a`. -/
@[simp, grind =]
theorem mem_shoenfieldC {a x : ℕ} :
    x ∈ shoenfieldC a ↔ x.unpair.1 ∈ shoenfieldA a ∧ x ∈ shoenfieldBBot a :=
  Iff.rfl

/-- By uniqueness of Kleene computation witnesses, `x ∈ shoenfieldC a` holds if and only if the
witness `y` for `x.unpair.1 ∈ shoenfieldA a` dominates a witness `z ≤ y` for `x ∈ shoenfieldZ`. -/
theorem mem_shoenfieldC_iff_exists_le {a x : ℕ} :
    x ∈ shoenfieldC a ↔
      ∃ y, Nat.KleeneT a x.unpair.1 y ∧ ∃ z ≤ y, Nat.KleeneT x.unpair.2 x z := by
  constructor
  · rintro ⟨⟨y, hy⟩, ⟨z, hz, hlt⟩⟩
    refine ⟨y, hy, z, ?_, hz⟩
    by_contra! hzy
    exact hlt y hzy hy
  · rintro ⟨y, hy, z, hzy, hz⟩
    refine ⟨⟨y, hy⟩, ⟨z, hz, fun y' hy' hy'T ↦ ?_⟩⟩
    obtain rfl : y' = y := hy'T.unique hy
    exact Nat.not_lt_of_ge hzy hy'

/-- Explicit Cantor-pair characterization of `shoenfieldC a` via witness domination. -/
theorem mem_shoenfieldC_pair_iff_exists_le {a w d : ℕ} :
    Nat.pair w d ∈ shoenfieldC a ↔
      ∃ y, Nat.KleeneT a w y ∧ ∃ z ≤ y, Nat.KleeneT d (Nat.pair w d) z := by
  simpa using mem_shoenfieldC_iff_exists_le (a := a) (x := Nat.pair w d)

/-- `shoenfieldB a` and `shoenfieldC a` are disjoint for every `a : ℕ`. -/
theorem disjoint_shoenfieldB_shoenfieldC (a : ℕ) :
    Disjoint (shoenfieldB a) (shoenfieldC a) := by
  refine Set.disjoint_left.2 fun x hxB hxC ↦ ?_
  obtain ⟨y, hy, hno⟩ := mem_shoenfieldB.1 hxB
  obtain ⟨y', hy', z, hzy', hz⟩ := mem_shoenfieldC_iff_exists_le.1 hxC
  obtain rfl : y' = y := hy'.unique hy
  exact hno z hzy' hz

/-- `shoenfieldB a` and `shoenfieldBBot a` are disjoint for every `a : ℕ`. -/
theorem disjoint_shoenfieldB_shoenfieldBBot (a : ℕ) :
    Disjoint (shoenfieldB a) (shoenfieldBBot a) := by
  refine Set.disjoint_left.2 fun x hxB hxBot ↦ ?_
  obtain ⟨y, hy, hno⟩ := mem_shoenfieldB.1 hxB
  obtain ⟨z, hz, hlt⟩ := mem_shoenfieldBBot.1 hxBot
  rcases le_or_gt z y with hzy | hyz
  · exact hno z hzy hz
  · exact hlt y hyz hy

/-- Non-membership in `shoenfieldB a` holds if and only if either `x.unpair.1 ∉ shoenfieldA a`
or `x ∈ shoenfieldC a`. -/
theorem not_mem_shoenfieldB_iff {a x : ℕ} :
    x ∉ shoenfieldB a ↔ x.unpair.1 ∉ shoenfieldA a ∨ x ∈ shoenfieldC a := by
  constructor
  · intro hxB
    by_cases hxA : x.unpair.1 ∈ shoenfieldA a
    · right
      obtain ⟨y, hy⟩ := mem_shoenfieldA.1 hxA
      have hex : ∃ z ≤ y, Nat.KleeneT x.unpair.2 x z := by
        by_contra! hno
        exact hxB (mem_shoenfieldB.2 ⟨y, hy, hno⟩)
      exact mem_shoenfieldC_iff_exists_le.2 ⟨y, hy, hex⟩
    · exact Or.inl hxA
  · rintro (hxA | hxC) hxB
    · obtain ⟨y, hy, -⟩ := mem_shoenfieldB.1 hxB
      exact hxA (mem_shoenfieldA.2 ⟨y, hy⟩)
    · exact Set.disjoint_left.1 (disjoint_shoenfieldB_shoenfieldC a) hxB hxC

/-- Non-membership in `shoenfieldC a` holds if and only if either `x.unpair.1 ∉ shoenfieldA a`
or `x ∈ shoenfieldB a`. -/
theorem not_mem_shoenfieldC_iff {a x : ℕ} :
    x ∉ shoenfieldC a ↔ x.unpair.1 ∉ shoenfieldA a ∨ x ∈ shoenfieldB a := by
  constructor
  · intro hxC
    by_cases hxA : x.unpair.1 ∈ shoenfieldA a
    · right
      obtain ⟨y, hy⟩ := mem_shoenfieldA.1 hxA
      refine mem_shoenfieldB.2 ⟨y, hy, fun z hzy hz ↦ ?_⟩
      exact hxC (mem_shoenfieldC_iff_exists_le.2 ⟨y, hy, z, hzy, hz⟩)
    · exact Or.inl hxA
  · rintro (hxA | hxB) hxC
    · exact hxA (mem_shoenfieldC.1 hxC).1
    · exact Set.disjoint_left.1 (disjoint_shoenfieldB_shoenfieldC a) hxB hxC

/-! ### Constructive compilers and computable enumerability -/

private theorem primrecRel_kleeneT_fst :
    _root_.PrimrecRel (fun (p : ℕ × ℕ) (y : ℕ) ↦ Nat.KleeneT p.1 p.2.unpair.1 y) :=
  _root_.Primrec.nat_kleeneT.comp
    ((_root_.Primrec.fst.comp _root_.Primrec.fst).pair
      ((_root_.Primrec.fst.comp (_root_.Primrec.unpair.comp
        (_root_.Primrec.snd.comp _root_.Primrec.fst))).pair _root_.Primrec.snd))

private theorem primrecRel_not_kleeneT_bounded :
    _root_.PrimrecRel
      (fun (x : ℕ) (y : ℕ) ↦ ∀ z ≤ y, ¬ Nat.KleeneT x.unpair.2 x z) := by
  have hnotRel :
      _root_.PrimrecRel (fun (z : ℕ) (x : ℕ) ↦ ¬ Nat.KleeneT x.unpair.2 x z) :=
    (_root_.Primrec.nat_kleeneT.comp
      ((_root_.Primrec.snd.comp (_root_.Primrec.unpair.comp _root_.Primrec.snd)).pair
        (_root_.Primrec.snd.pair _root_.Primrec.fst))).not
  have hmem :
      _root_.PrimrecRel
        (fun (x : ℕ) (y : ℕ) ↦ ∀ z ∈ List.range (y + 1), ¬ Nat.KleeneT x.unpair.2 x z) :=
    hnotRel.forall_mem_list.comp
      (_root_.Primrec.list_range.comp (_root_.Primrec.succ.comp _root_.Primrec.snd))
      _root_.Primrec.fst
  exact hmem.of_eq fun q ↦ by simp [Nat.lt_succ_iff]

private theorem primrecRel_shoenfieldB :
    _root_.PrimrecRel
      (fun (p : ℕ × ℕ) (y : ℕ) ↦
        Nat.KleeneT p.1 p.2.unpair.1 y ∧ ∀ z ≤ y, ¬ Nat.KleeneT p.2.unpair.2 p.2 z) :=
  primrecRel_kleeneT_fst.and
    (primrecRel_not_kleeneT_bounded.comp (_root_.Primrec.snd.comp _root_.Primrec.fst)
      _root_.Primrec.snd)

private theorem primrecRel_shoenfieldC :
    _root_.PrimrecRel
      (fun (p : ℕ × ℕ) (y : ℕ) ↦
        Nat.KleeneT p.1 p.2.unpair.1 y ∧ ∃ z ≤ y, Nat.KleeneT p.2.unpair.2 p.2 z) := by
  have hneg :
      _root_.PrimrecRel
        (fun (p : ℕ × ℕ) (y : ℕ) ↦ ∀ z ≤ y, ¬ Nat.KleeneT p.2.unpair.2 p.2 z) :=
    primrecRel_not_kleeneT_bounded.comp
      (_root_.Primrec.snd.comp _root_.Primrec.fst) _root_.Primrec.snd
  have hex :
      _root_.PrimrecRel
        (fun (p : ℕ × ℕ) (y : ℕ) ↦ ∃ z ≤ y, Nat.KleeneT p.2.unpair.2 p.2 z) :=
    hneg.not.of_eq fun q ↦ by simp
  exact primrecRel_kleeneT_fst.and hex

private theorem primrecRel_shoenfieldBBot (a : ℕ) :
    _root_.PrimrecRel
      (fun (x : ℕ) (z : ℕ) ↦
        Nat.KleeneT x.unpair.2 x z ∧ ∀ y < z, ¬ Nat.KleeneT a x.unpair.1 y) := by
  have hfst : _root_.PrimrecRel (fun x z : ℕ ↦ Nat.KleeneT x.unpair.2 x z) :=
    _root_.Primrec.nat_kleeneT.comp
      ((_root_.Primrec.snd.comp (_root_.Primrec.unpair.comp _root_.Primrec.fst)).pair
        (_root_.Primrec.fst.pair _root_.Primrec.snd))
  have hnotRel : _root_.PrimrecRel (fun (y : ℕ) (x : ℕ) ↦ ¬ Nat.KleeneT a x.unpair.1 y) :=
    (_root_.Primrec.nat_kleeneT.comp
      ((_root_.Primrec.const a).pair
        ((_root_.Primrec.fst.comp (_root_.Primrec.unpair.comp _root_.Primrec.snd)).pair
          _root_.Primrec.fst))).not
  have hlt : _root_.PrimrecRel (fun x z : ℕ ↦ ∀ y < z, ¬ Nat.KleeneT a x.unpair.1 y) :=
    (hnotRel.forall_mem_list.comp (_root_.Primrec.list_range.comp _root_.Primrec.snd)
      _root_.Primrec.fst).of_eq fun q ↦ by simp
  exact hfst.and hlt

/-- For every `a : ℕ`, the auxiliary race set `shoenfieldBBot a` is computably enumerable. -/
theorem rePred_mem_shoenfieldBBot (a : ℕ) : REPred (· ∈ shoenfieldBBot a) :=
  rePred_iff_exists_primrecRel.2
    ⟨fun x z ↦ Nat.KleeneT x.unpair.2 x z ∧ ∀ y < z, ¬ Nat.KleeneT a x.unpair.1 y,
      primrecRel_shoenfieldBBot a, fun _ ↦ Iff.rfl⟩

private def shoenfieldBSet : Set (ℕ × ℕ) :=
  {p | p.2 ∈ shoenfieldB p.1}

private theorem rePred_shoenfieldBSet : REPred (· ∈ shoenfieldBSet) :=
  rePred_iff_exists_primrecRel.2
    ⟨fun p y ↦ Nat.KleeneT p.1 p.2.unpair.1 y ∧ ∀ z ≤ y, ¬ Nat.KleeneT p.2.unpair.2 p.2 z,
      primrecRel_shoenfieldB, fun _ ↦ Iff.rfl⟩

private def shoenfieldCSet : Set (ℕ × ℕ) :=
  {p | p.2 ∈ shoenfieldC p.1}

private theorem rePred_shoenfieldCSet : REPred (· ∈ shoenfieldCSet) :=
  rePred_iff_exists_primrecRel.2
    ⟨fun p y ↦ Nat.KleeneT p.1 p.2.unpair.1 y ∧ ∃ z ≤ y, Nat.KleeneT p.2.unpair.2 p.2 z,
      primrecRel_shoenfieldC, fun _ ↦ mem_shoenfieldC_iff_exists_le⟩

private noncomputable def shoenfieldBBody : Code :=
  (rePred_iff_exists_domSet.1 rePred_shoenfieldBSet).choose

private theorem domSet_shoenfieldBBody :
    shoenfieldBBody.domSet (α := ℕ × ℕ) = shoenfieldBSet :=
  (rePred_iff_exists_domSet.1 rePred_shoenfieldBSet).choose_spec

private noncomputable def shoenfieldCBody : Code :=
  (rePred_iff_exists_domSet.1 rePred_shoenfieldCSet).choose

private theorem domSet_shoenfieldCBody :
    shoenfieldCBody.domSet (α := ℕ × ℕ) = shoenfieldCSet :=
  (rePred_iff_exists_domSet.1 rePred_shoenfieldCSet).choose_spec

/-- Uniform code compiler for `shoenfieldB`: sends each index `a : ℕ` via `Nat.Partrec.Code.curry`
to a partial recursive code whose domain on `ℕ` is `shoenfieldB a`. -/
noncomputable def shoenfieldBCode (a : ℕ) : Code :=
  curry shoenfieldBBody a

/-- The compiler `shoenfieldBCode : ℕ → Code` is primitive recursive. -/
theorem primrec_shoenfieldBCode : _root_.Primrec shoenfieldBCode :=
  primrec₂_curry.comp (_root_.Primrec.const shoenfieldBBody) _root_.Primrec.id

/-- The compiler `shoenfieldBCode : ℕ → Code` is computable. -/
theorem computable_shoenfieldBCode : Computable shoenfieldBCode :=
  primrec_shoenfieldBCode.to_comp

/-- The compiler `shoenfieldBCode : ℕ → Code` is injective in the index `a`. -/
theorem shoenfieldBCode_injective : Function.Injective shoenfieldBCode :=
  curry_injective shoenfieldBBody

/-- The coded domain of `shoenfieldBCode a` on `ℕ` is `shoenfieldB a`. -/
@[grind =]
theorem domSet_shoenfieldBCode (a : ℕ) :
    (shoenfieldBCode a).domSet (α := ℕ) = shoenfieldB a := by
  ext x
  have hmem : (a, x) ∈ shoenfieldBBody.domSet (α := ℕ × ℕ) ↔ x ∈ shoenfieldB a := by
    rw [domSet_shoenfieldBBody]
    rfl
  simpa [shoenfieldBCode, mem_domSet, eval_curry] using hmem

/-- The code `shoenfieldBCode a` halts on `x` if and only if `x ∈ shoenfieldB a`. -/
@[simp, grind =]
theorem dom_eval_shoenfieldBCode_iff (a x : ℕ) :
    ((shoenfieldBCode a).eval x).Dom ↔ x ∈ shoenfieldB a := by
  have h := Set.ext_iff.1 (domSet_shoenfieldBCode a) x
  simpa [mem_domSet] using h

/-- For every `a : ℕ`, membership in `shoenfieldB a` is computably enumerable. -/
theorem rePred_mem_shoenfieldB (a : ℕ) : REPred (· ∈ shoenfieldB a) := by
  rw [← domSet_shoenfieldBCode a]
  exact (shoenfieldBCode a).rePred_mem_domSet

/-- Uniform code compiler for `shoenfieldC`: sends each index `a : ℕ` via `Nat.Partrec.Code.curry`
to a partial recursive code whose domain on `ℕ` is `shoenfieldC a`. -/
noncomputable def shoenfieldCCode (a : ℕ) : Code :=
  curry shoenfieldCBody a

/-- The compiler `shoenfieldCCode : ℕ → Code` is primitive recursive. -/
theorem primrec_shoenfieldCCode : _root_.Primrec shoenfieldCCode :=
  primrec₂_curry.comp (_root_.Primrec.const shoenfieldCBody) _root_.Primrec.id

/-- The compiler `shoenfieldCCode : ℕ → Code` is computable. -/
theorem computable_shoenfieldCCode : Computable shoenfieldCCode :=
  primrec_shoenfieldCCode.to_comp

/-- The compiler `shoenfieldCCode : ℕ → Code` is injective in the index `a`. -/
theorem shoenfieldCCode_injective : Function.Injective shoenfieldCCode :=
  curry_injective shoenfieldCBody

/-- The coded domain of `shoenfieldCCode a` on `ℕ` is `shoenfieldC a`. -/
@[grind =]
theorem domSet_shoenfieldCCode (a : ℕ) :
    (shoenfieldCCode a).domSet (α := ℕ) = shoenfieldC a := by
  ext x
  have hmem : (a, x) ∈ shoenfieldCBody.domSet (α := ℕ × ℕ) ↔ x ∈ shoenfieldC a := by
    rw [domSet_shoenfieldCBody]
    rfl
  simpa [shoenfieldCCode, mem_domSet, eval_curry] using hmem

/-- The code `shoenfieldCCode a` halts on `x` if and only if `x ∈ shoenfieldC a`. -/
@[simp, grind =]
theorem dom_eval_shoenfieldCCode_iff (a x : ℕ) :
    ((shoenfieldCCode a).eval x).Dom ↔ x ∈ shoenfieldC a := by
  have h := Set.ext_iff.1 (domSet_shoenfieldCCode a) x
  simpa [mem_domSet] using h

/-- For every `a : ℕ`, membership in `shoenfieldC a` is computably enumerable. -/
theorem rePred_mem_shoenfieldC (a : ℕ) : REPred (· ∈ shoenfieldC a) := by
  rw [← domSet_shoenfieldCCode a]
  exact (shoenfieldCCode a).rePred_mem_domSet

/-! ### Upper and lower Turing bounds (Shoenfield's splitting theorem) -/

private theorem isSigma_one_of_rePred {Z : Set ℕ} {α : Type*} [Primcodable α] {p : α → Prop}
    (hp : REPred p) : IsSigma Z 1 p := by
  obtain ⟨r, hr, heq⟩ := rePred_iff_exists_primrec₂_bool.1 hp
  exact isSigma_one_iff.2 ⟨fun a ↦ r a.1 a.2, hr.to_comp.computableIn, heq⟩

private theorem isSigma_one_not_mem_shoenfieldA_fst (a : ℕ) :
    IsSigma (shoenfieldA a) 1 (fun x : ℕ ↦ x.unpair.1 ∉ shoenfieldA a) := by
  have h0 : IsSigma (shoenfieldA a) 0 (· ∈ shoenfieldA a) :=
    isSigma_zero_mem_iff_turingReducible.2 (TuringReducible.refl _)
  have h1 : IsSigma (shoenfieldA a) 1 (· ∉ shoenfieldA a) :=
    (isSigma_not_iff.2 (isPi_zero_iff.2 h0)).one_of_zero
  exact h1.preimage (_root_.Primrec.fst.comp _root_.Primrec.unpair).computableIn

/-- The first splitting half `shoenfieldB a` is Turing reducible to `shoenfieldA a`. -/
theorem turingReducible_shoenfieldB (a : ℕ) :
    (shoenfieldB a).oracle ≤ᵀ (shoenfieldA a).oracle := by
  have hS : IsSigma (shoenfieldA a) 1 (· ∈ shoenfieldB a) :=
    isSigma_one_of_rePred (rePred_mem_shoenfieldB a)
  have hP : IsPi (shoenfieldA a) 1 (· ∈ shoenfieldB a) :=
    isSigma_not_iff.1 <|
      ((isSigma_one_not_mem_shoenfieldA_fst a).or
        (isSigma_one_of_rePred (rePred_mem_shoenfieldC a))).of_eq
        fun _ ↦ not_mem_shoenfieldB_iff.symm
  exact isDelta_one_mem_iff_turingReducible.1 (isDelta_iff.2 ⟨hS, hP⟩)

/-- The second splitting half `shoenfieldC a` is Turing reducible to `shoenfieldA a`. -/
theorem turingReducible_shoenfieldC (a : ℕ) :
    (shoenfieldC a).oracle ≤ᵀ (shoenfieldA a).oracle := by
  have hS : IsSigma (shoenfieldA a) 1 (· ∈ shoenfieldC a) :=
    isSigma_one_of_rePred (rePred_mem_shoenfieldC a)
  have hP : IsPi (shoenfieldA a) 1 (· ∈ shoenfieldC a) :=
    isSigma_not_iff.1 <|
      ((isSigma_one_not_mem_shoenfieldA_fst a).or
        (isSigma_one_of_rePred (rePred_mem_shoenfieldB a))).of_eq
        fun _ ↦ not_mem_shoenfieldC_iff.symm
  exact isDelta_one_mem_iff_turingReducible.1 (isDelta_iff.2 ⟨hS, hP⟩)

/-- If `D` is coded by Gödel index `d` and is disjoint from `shoenfieldC a`, then `w` belongs to
`shoenfieldA a` if and only if `Nat.pair w d` belongs to `shoenfieldB a`. -/
theorem mem_shoenfieldA_iff_pair_mem_shoenfieldB {a d w : ℕ} {D : Set ℕ}
    (hD : D = (Denumerable.ofNat Code d).domSet) (hCD : Disjoint (shoenfieldC a) D) :
    w ∈ shoenfieldA a ↔ Nat.pair w d ∈ shoenfieldB a := by
  constructor
  · intro hwA
    by_contra hxB
    have hxC : Nat.pair w d ∈ shoenfieldC a := by
      have hnot := not_mem_shoenfieldB_iff.1 hxB
      simpa using hnot.resolve_left (by simpa using hwA)
    obtain ⟨-, z, hz, -⟩ := mem_shoenfieldC.1 hxC
    have hxD : Nat.pair w d ∈ D := by
      rw [hD, mem_domSet, encode_nat, Nat.dom_eval_ofNat_iff_exists_kleeneT]
      exact ⟨z, by simpa using hz⟩
    exact Set.disjoint_left.1 hCD hxC hxD
  · intro hxB
    obtain ⟨y, hy, -⟩ := mem_shoenfieldB_pair.1 hxB
    exact mem_shoenfieldA.2 ⟨y, hy⟩

/-- If `D` is coded by `d` and separates `shoenfieldB a` from `shoenfieldC a`, then every
`w ∈ shoenfieldA a` maps via `w ↦ Nat.pair w d` into `D`. -/
theorem pair_mem_of_mem_shoenfieldA_of_separates {a d w : ℕ} {D : Set ℕ}
    (hD : D = (Denumerable.ofNat Code d).domSet)
    (hBD : shoenfieldB a ⊆ D) (hCD : Disjoint (shoenfieldC a) D) (hw : w ∈ shoenfieldA a) :
    Nat.pair w d ∈ D :=
  hBD ((mem_shoenfieldA_iff_pair_mem_shoenfieldB hD hCD).1 hw)

/-- Characterization of the complement of `shoenfieldA a` relative to any coded c.e. separator `D`
with `shoenfieldB a ⊆ D` and `Disjoint (shoenfieldC a) D`. -/
theorem not_mem_shoenfieldA_iff_not_mem_or_mem_shoenfieldBBot {a d w : ℕ} {D : Set ℕ}
    (hD : D = (Denumerable.ofNat Code d).domSet)
    (hBD : shoenfieldB a ⊆ D) (hCD : Disjoint (shoenfieldC a) D) :
    w ∉ shoenfieldA a ↔ Nat.pair w d ∉ D ∨ Nat.pair w d ∈ shoenfieldBBot a := by
  constructor
  · intro hwA
    by_cases hxD : Nat.pair w d ∈ D
    · right
      have hdom : ((Denumerable.ofNat Code d).eval (Nat.pair w d)).Dom := by
        simpa [hD, mem_domSet] using hxD
      obtain ⟨z, hz⟩ := Nat.dom_eval_ofNat_iff_exists_kleeneT.1 hdom
      refine mem_shoenfieldBBot_pair.2 ⟨z, hz, fun y _ hy ↦ ?_⟩
      exact hwA (mem_shoenfieldA.2 ⟨y, hy⟩)
    · exact Or.inl hxD
  · rintro (hxD | hxBot) hwA
    · exact hxD (pair_mem_of_mem_shoenfieldA_of_separates hD hBD hCD hwA)
    · have hxC : Nat.pair w d ∈ shoenfieldC a := mem_shoenfieldC.2 ⟨by simpa using hwA, hxBot⟩
      have hxD : Nat.pair w d ∈ D := pair_mem_of_mem_shoenfieldA_of_separates hD hBD hCD hwA
      exact Set.disjoint_left.1 hCD hxC hxD

/-- Every computably enumerable set `D` separating `shoenfieldB a` from `shoenfieldC a` computes
`shoenfieldA a`. -/
theorem turingReducible_shoenfieldA_of_separates {a : ℕ} {D : Set ℕ}
    (hD : REPred (· ∈ D)) (hBD : shoenfieldB a ⊆ D) (hCD : Disjoint (shoenfieldC a) D) :
    (shoenfieldA a).oracle ≤ᵀ D.oracle := by
  obtain ⟨c, hc⟩ := rePred_iff_exists_domSet.1 hD
  let d := encode c
  have hDd : D = (Denumerable.ofNat Code d).domSet := by
    rw [Denumerable.ofNat_encode, hc]
  have hpair : ComputableIn {D.oracle} (fun w : ℕ ↦ Nat.pair w d) :=
    (_root_.Primrec₂.natPair.comp _root_.Primrec.id (_root_.Primrec.const d)).computableIn
  have hnotD : IsSigma D 1 (fun w : ℕ ↦ Nat.pair w d ∉ D) := by
    have h0 : IsSigma D 0 (· ∈ D) :=
      isSigma_zero_mem_iff_turingReducible.2 (TuringReducible.refl _)
    exact (isSigma_not_iff.2 (isPi_zero_iff.2 h0)).one_of_zero.preimage hpair
  have hBot : IsSigma D 1 (fun w : ℕ ↦ Nat.pair w d ∈ shoenfieldBBot a) :=
    (isSigma_one_of_rePred (rePred_mem_shoenfieldBBot a)).preimage hpair
  have hS : IsSigma D 1 (· ∈ shoenfieldA a) :=
    isSigma_one_of_rePred (rePred_mem_shoenfieldA a)
  have hP : IsPi D 1 (· ∈ shoenfieldA a) :=
    isSigma_not_iff.1 <| (hnotD.or hBot).of_eq fun _ ↦
      (not_mem_shoenfieldA_iff_not_mem_or_mem_shoenfieldBBot hDd hBD hCD).symm
  exact isDelta_one_mem_iff_turingReducible.1 (isDelta_iff.2 ⟨hS, hP⟩)

/-- **Shoenfield's Splitting Theorem** (indexed form): for every index `a : ℕ`,
`shoenfieldB a` and `shoenfieldC a` are disjoint computably enumerable sets Turing reducible to
`shoenfieldA a`, and every c.e. set `D` separating `shoenfieldB a` from `shoenfieldC a` computes
`shoenfieldA a`. -/
theorem shoenfield_splitting (a : ℕ) :
    REPred (· ∈ shoenfieldB a) ∧ REPred (· ∈ shoenfieldC a) ∧
      Disjoint (shoenfieldB a) (shoenfieldC a) ∧
      (shoenfieldB a).oracle ≤ᵀ (shoenfieldA a).oracle ∧
      (shoenfieldC a).oracle ≤ᵀ (shoenfieldA a).oracle ∧
      ∀ D : Set ℕ, REPred (· ∈ D) → shoenfieldB a ⊆ D → Disjoint (shoenfieldC a) D →
        (shoenfieldA a).oracle ≤ᵀ D.oracle :=
  ⟨rePred_mem_shoenfieldB a, rePred_mem_shoenfieldC a, disjoint_shoenfieldB_shoenfieldC a,
    turingReducible_shoenfieldB a, turingReducible_shoenfieldC a,
    fun _ hD hBD hCD ↦ turingReducible_shoenfieldA_of_separates hD hBD hCD⟩

/-- **Shoenfield's Splitting Theorem** (existential form for any c.e. set `A : Set ℕ`): any
computably enumerable set `A` admits two disjoint c.e. sets `B, C` Turing reducible to `A` such
that every c.e. set `D` separating `B` from `C` computes `A`. -/
theorem exists_rePred_splitting_of_rePred {A : Set ℕ} (hA : REPred (· ∈ A)) :
    ∃ B C : Set ℕ,
      REPred (· ∈ B) ∧ REPred (· ∈ C) ∧ Disjoint B C ∧
      B.oracle ≤ᵀ A.oracle ∧ C.oracle ≤ᵀ A.oracle ∧
      ∀ D : Set ℕ, REPred (· ∈ D) → B ⊆ D → Disjoint C D → A.oracle ≤ᵀ D.oracle := by
  obtain ⟨c, hc⟩ := rePred_iff_exists_domSet.1 hA
  have hAe : shoenfieldA (encode c) = A := by
    rw [shoenfieldA_eq_domSet, Denumerable.ofNat_encode, hc]
  obtain ⟨hB, hC, hdisj, hBA, hCA, hsep⟩ := shoenfield_splitting (encode c)
  exact ⟨shoenfieldB (encode c), shoenfieldC (encode c),
    hB, hC, hdisj, hAe ▸ hBA, hAe ▸ hCA, fun D hD hBD hCD ↦ hAe ▸ hsep D hD hBD hCD⟩

/-- Whenever `shoenfieldA a` is noncomputable, the Shoenfield splitting sets `shoenfieldB a` and
`shoenfieldC a` are computably inseparable. -/
theorem computablyInseparable_shoenfield_of_not_computablePred {a : ℕ}
    (hA : ¬ ComputablePred (· ∈ shoenfieldA a)) :
    (shoenfieldB a).ComputablyInseparable (shoenfieldC a) := by
  refine ⟨disjoint_shoenfieldB_shoenfieldC a, fun D hD hBD ↦ ?_⟩
  by_contra hne
  have hCD : Disjoint (shoenfieldC a) D :=
    Set.disjoint_iff_inter_eq_empty.2 <| by
      rw [Set.inter_comm]
      exact Set.not_nonempty_iff_eq_empty.1 hne
  have hAD : (shoenfieldA a).oracle ≤ᵀ D.oracle :=
    turingReducible_shoenfieldA_of_separates hD.to_re hBD hCD
  have hD0 : D.oracle ≤ᵀ (∅ : Set ℕ).oracle :=
    (Set.turingReducible_empty_iff D).2 hD
  exact hA ((Set.turingReducible_empty_iff (shoenfieldA a)).1 (hAD.trans hD0))

/-- Every noncomputable c.e. set `A : Set ℕ` bounds a pair of computably inseparable c.e. sets
`B` and `C`. -/
theorem exists_computablyInseparable_rePred_turingReducible {A : Set ℕ}
    (hA : REPred (· ∈ A)) (hnc : ¬ ComputablePred (· ∈ A)) :
    ∃ B C : Set ℕ, REPred (· ∈ B) ∧ REPred (· ∈ C) ∧
      B.oracle ≤ᵀ A.oracle ∧ C.oracle ≤ᵀ A.oracle ∧ B.ComputablyInseparable C := by
  obtain ⟨c, hc⟩ := rePred_iff_exists_domSet.1 hA
  have hAe : shoenfieldA (encode c) = A := by
    rw [shoenfieldA_eq_domSet, Denumerable.ofNat_encode, hc]
  have hnc' : ¬ ComputablePred (· ∈ shoenfieldA (encode c)) := hAe ▸ hnc
  refine ⟨shoenfieldB (encode c), shoenfieldC (encode c),
    rePred_mem_shoenfieldB (encode c), rePred_mem_shoenfieldC (encode c),
    hAe ▸ turingReducible_shoenfieldB (encode c),
    hAe ▸ turingReducible_shoenfieldC (encode c),
    computablyInseparable_shoenfield_of_not_computablePred hnc'⟩

/-! ### Non-vacuity and degenerate sharpness witnesses -/

/-- Positive non-vacuity witness: instantiating Shoenfield's construction at an index `a` of
`Nat.Partrec.diagonalHaltingSet` yields a noncomputable c.e. set whose splitting sets
`shoenfieldB a` and `shoenfieldC a` are computably inseparable (and hence neither is computable)
while remaining Turing reducible to `shoenfieldA a`. -/
theorem exists_noncomputable_shoenfield_splitting :
    ∃ a : ℕ, ¬ ComputablePred (· ∈ shoenfieldA a) ∧
      REPred (· ∈ shoenfieldB a) ∧ REPred (· ∈ shoenfieldC a) ∧
      (shoenfieldB a).ComputablyInseparable (shoenfieldC a) ∧
      ¬ ComputablePred (· ∈ shoenfieldB a) ∧ ¬ ComputablePred (· ∈ shoenfieldC a) ∧
      (shoenfieldB a).oracle ≤ᵀ (shoenfieldA a).oracle ∧
      (shoenfieldC a).oracle ≤ᵀ (shoenfieldA a).oracle := by
  have hK := Nat.Partrec.isOneOneComplete_diagonalHaltingSet
  obtain ⟨c, hc⟩ := rePred_iff_exists_domSet.1 hK.rePred
  let a := encode c
  have hAe : shoenfieldA a = Nat.Partrec.diagonalHaltingSet := by
    rw [shoenfieldA_eq_domSet, Denumerable.ofNat_encode, hc]
  have hnc : ¬ ComputablePred (· ∈ shoenfieldA a) := by
    rw [hAe]
    exact hK.isManyOneComplete.not_computablePred
  have hci : (shoenfieldB a).ComputablyInseparable (shoenfieldC a) :=
    computablyInseparable_shoenfield_of_not_computablePred hnc
  exact ⟨a, hnc, rePred_mem_shoenfieldB a, rePred_mem_shoenfieldC a, hci,
    hci.not_computablePred_left, hci.not_computablePred_right,
    turingReducible_shoenfieldB a, turingReducible_shoenfieldC a⟩

/-- For the everywhere-divergent code `rfind' (comp succ zero)`, `shoenfieldA` is empty. -/
theorem shoenfieldA_encode_divergent :
    shoenfieldA (encode (rfind' (comp succ zero))) = ∅ := by
  ext w
  rw [shoenfieldA_eq_domSet, mem_domSet, encode_nat, Denumerable.ofNat_encode]
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hdom
  obtain ⟨y, hy⟩ := Part.dom_iff_mem.1 hdom
  rw [eval, Nat.unpaired, Part.mem_map_iff] at hy
  obtain ⟨n, hn, -⟩ := hy
  obtain ⟨hntrue, -⟩ := Nat.mem_rfind.1 hn
  have hcomp :
      (comp succ zero).eval (Nat.pair w.unpair.1 (n + w.unpair.2)) = Part.some 1 := by
    simp only [eval, pure, PFun.pure]
    exact Part.bind_some 0 _
  rw [hcomp] at hntrue
  simp at hntrue

/-- For the everywhere-divergent code `rfind' (comp succ zero)`, `shoenfieldB` is empty. -/
theorem shoenfieldB_encode_divergent :
    shoenfieldB (encode (rfind' (comp succ zero))) = ∅ := by
  ext x
  simp only [mem_shoenfieldB, Set.mem_empty_iff_false, iff_false]
  rintro ⟨y, hy, -⟩
  have hxA : x.unpair.1 ∈ shoenfieldA (encode (rfind' (comp succ zero))) :=
    mem_shoenfieldA.2 ⟨y, hy⟩
  rw [shoenfieldA_encode_divergent] at hxA
  exact hxA

/-- For the everywhere-divergent code `rfind' (comp succ zero)`, `shoenfieldC` is empty. -/
theorem shoenfieldC_encode_divergent :
    shoenfieldC (encode (rfind' (comp succ zero))) = ∅ := by
  ext x
  simp only [mem_shoenfieldC, Set.mem_empty_iff_false, iff_false]
  rintro ⟨hxA, -⟩
  rw [shoenfieldA_encode_divergent] at hxA
  exact hxA

/-- Degenerate sharpness witness: at `a = encode (rfind' (comp succ zero))` where `shoenfieldA a`
is empty (hence computable), `shoenfieldB a` and `shoenfieldC a` are both empty, separated by the
computable set `D = ∅`, and fail to be computably inseparable. -/
theorem not_computablyInseparable_shoenfield_divergent :
    let a := encode (rfind' (comp succ zero))
    ComputablePred (· ∈ shoenfieldA a) ∧
      ComputablePred (· ∈ (∅ : Set ℕ)) ∧
      shoenfieldB a ⊆ (∅ : Set ℕ) ∧ Disjoint (shoenfieldC a) (∅ : Set ℕ) ∧
      ¬ (shoenfieldB a).ComputablyInseparable (shoenfieldC a) := by
  intro a
  have hA0 : shoenfieldA a = ∅ := shoenfieldA_encode_divergent
  have hB0 : shoenfieldB a = ∅ := shoenfieldB_encode_divergent
  have hcompEmpty : ComputablePred (· ∈ (∅ : Set ℕ)) :=
    ComputablePred.computable_iff.2 ⟨fun _ ↦ false, Computable.const false, by funext x; simp⟩
  refine ⟨hA0 ▸ hcompEmpty, hcompEmpty, hB0 ▸ Set.Subset.rfl, Set.disjoint_empty _,
    fun hci ↦ ?_⟩
  obtain ⟨x, hx⟩ := hci.inter_nonempty ∅ hcompEmpty (hB0 ▸ Set.Subset.rfl)
  exact hx.1

end Nat.Partrec.Code
