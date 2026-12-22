module

public import Mathlib.Data.Fintype.Order
public import Mathlib.SetTheory.Ordinal.Basic
public import Mathlib.SetTheory.ZFC.Basic

import Mathlib.SetTheory.Ordinal.Family

/-!
# Boolean-Valued Set Universes, Check Names, Mixing, and the Maximum Principle

Given a complete Boolean algebra $B$, this module constructs the Scott–Solovay Boolean-valued
universe $V^{(B)}$ (`Forcing.BVSet B`) of $B$-names together with syntactic ordinal ranks,
hereditarily countably indexed names and hereditary syntactic subterm sets, the mutually recursive
Boolean truth values $\llbracket x = y \rrbracket$ (`Forcing.BVSet.bvEq`) and
$\llbracket x \in y \rrbracket$ (`Forcing.BVSet.bvMem`), $B$-extensional predicates
(`Forcing.BVSet.IsExtensional`), Boolean extensionality, the Boolean ZFC constructions of empty set,
unordered pair, singleton, union, and separation, two-valued check-name faithfulness for `PSet` and
`ZFSet`, disjoint Boolean mixing, and the Maximum Principle (existential fullness of $V^{(B)}$).

## Main declarations

- `Forcing.BVSet`: Inductive universe $V^{(B)}$ of $B$-names $\langle I, f, w \rangle$
- `Forcing.BVSet.rank`: Syntactic ordinal rank $\sup_{i \in I} (\mathrm{rank}(f(i)) + 1)$
- `Forcing.BVSet.IsHereditarilyCountable`: Names with hereditarily countable index domains
- `Forcing.BVSet.subterms`: Hereditary set of syntactic constituent subterms of a $B$-name
- `Forcing.BVSet.bvEq`: Boolean equality truth value $\llbracket x = y \rrbracket \in B$
- `Forcing.BVSet.bvMem`: Boolean membership truth value $\llbracket x \in y \rrbracket \in B$
- `Forcing.BVSet.IsExtensional`: $B$-extensional predicates $\Phi : V^{(B)} \to B$
- `Forcing.BVSet.empty`, `Forcing.BVSet.pair`, `Forcing.BVSet.singleton`,
  `Forcing.BVSet.bvUnion`, `Forcing.BVSet.bvSep`: Boolean ZFC set operations in $V^{(B)}$
- `Forcing.BVSet.check`, `Forcing.BVSet.checkZF`: Canonical check-name embeddings of `PSet` and
  `ZFSet` into $V^{(B)}$
- `Forcing.BVSet.mix`, `Forcing.BVSet.le_bvEq_mix`: Disjoint Boolean mixing and the Mixing Lemma
- `Forcing.BVSet.exists_bvSet_eq_iSup`: The Maximum Principle attaining $\bigvee_x \Phi(x)$
-/

@[expose] public section

open Function Set
open scoped symmDiff

namespace Forcing

/-- Inductive universe $V^{(B)}$ of Boolean-valued set names with index domains in `Type u` and
truth weights in `B : Type v`. -/
inductive BVSet.{u, v} (B : Type v) : Type (max (u + 1) v)
  | mk (dom : Type u) (elem : dom → BVSet B) (val : dom → B) : BVSet B

universe u v

namespace BVSet

section Basic

variable {B : Type v}

/-- The index domain of a Boolean-valued set name. -/
def dom : BVSet.{u, v} B → Type u
  | ⟨α, _, _⟩ => α

/-- The family of immediate constituent names of a Boolean-valued set name. -/
def elem : (x : BVSet.{u, v} B) → x.dom → BVSet.{u, v} B
  | ⟨_, f, _⟩ => f

/-- The Boolean membership-weight map of a Boolean-valued set name. -/
def val : (x : BVSet.{u, v} B) → x.dom → B
  | ⟨_, _, w⟩ => w

@[simp, grind =]
theorem dom_mk (α : Type u) (f : α → BVSet.{u, v} B) (w : α → B) : (mk α f w).dom = α := rfl

@[simp, grind =]
theorem elem_mk (α : Type u) (f : α → BVSet.{u, v} B) (w : α → B) : (mk α f w).elem = f := rfl

@[simp, grind =]
theorem val_mk (α : Type u) (f : α → BVSet.{u, v} B) (w : α → B) : (mk α f w).val = w := rfl

@[simp, grind =]
theorem eta (x : BVSet.{u, v} B) : mk x.dom x.elem x.val = x := by
  cases x; rfl

/-- Whenever the weight carrier `B` is nonempty, `BVSet B` has at least two distinct names (for
instance, names with empty versus singleton index domains). -/
instance instNontrivial [Nonempty B] : Nontrivial (BVSet.{u, v} B) := by
  obtain ⟨b⟩ := ‹Nonempty B›
  refine ⟨⟨⟨PEmpty.{u + 1}, PEmpty.elim, PEmpty.elim⟩,
    ⟨PUnit.{u + 1}, fun _ ↦ ⟨PEmpty.{u + 1}, PEmpty.elim, PEmpty.elim⟩, fun _ ↦ b⟩, fun h ↦ ?_⟩⟩
  have hdom : PEmpty.{u + 1} = PUnit.{u + 1} := congrArg dom h
  exact (cast hdom.symm PUnit.unit).elim

/-! ### Syntactic ordinal rank -/

/-- Syntactic ordinal rank $\mathrm{rank}(x) = \sup_{i \in I} (\mathrm{rank}(f(i)) + 1)$ of a
Boolean-valued set name. -/
noncomputable def rank : BVSet.{u, v} B → Ordinal.{u}
  | ⟨α, f, _⟩ => ⨆ i : α, Order.succ (rank (f i))

theorem rank_def (x : BVSet.{u, v} B) : rank x = ⨆ i : x.dom, Order.succ (rank (x.elem i)) := by
  cases x; rfl

@[simp, grind =]
theorem rank_mk (α : Type u) (f : α → BVSet.{u, v} B) (w : α → B) :
    rank (mk α f w) = ⨆ i : α, Order.succ (rank (f i)) := rfl

/-- Every immediate constituent `x.elem i` has strictly smaller syntactic ordinal rank than `x`. -/
theorem rank_elem_lt (x : BVSet.{u, v} B) (i : x.dom) : rank (x.elem i) < rank x := by
  cases x with
  | mk α f w =>
    simp only [elem_mk, rank_mk, ← Order.succ_le_iff]
    exact Ordinal.le_iSup (fun j ↦ Order.succ (rank (f j))) i

/-! ### Hereditary countable indexing and syntactic subterms -/

/-- A Boolean-valued set name is hereditarily countably indexed if its index domain is countable
and each of its immediate constituents is hereditarily countably indexed. -/
inductive IsHereditarilyCountable : BVSet.{u, v} B → Prop
  | mk {α : Type u} [Countable α] (f : α → BVSet.{u, v} B) (w : α → B) :
      (∀ i, IsHereditarilyCountable (f i)) → IsHereditarilyCountable (mk α f w)

@[simp, grind =]
theorem isHereditarilyCountable_mk_iff {α : Type u} {f : α → BVSet.{u, v} B} {w : α → B} :
    IsHereditarilyCountable (mk α f w) ↔
      Countable α ∧ ∀ i, IsHereditarilyCountable (f i) := by
  refine ⟨?_, fun ⟨hα, hf⟩ ↦ @IsHereditarilyCountable.mk B α hα f w hf⟩
  rintro ⟨_, _, hf⟩
  exact ⟨‹_›, hf⟩

theorem isHereditarilyCountable_iff {x : BVSet.{u, v} B} :
    IsHereditarilyCountable x ↔
      Countable x.dom ∧ ∀ i : x.dom, IsHereditarilyCountable (x.elem i) := by
  cases x; exact isHereditarilyCountable_mk_iff

/-- A hereditarily countably indexed name has a countable top-level index domain. -/
theorem IsHereditarilyCountable.countable_dom {x : BVSet.{u, v} B}
    (hx : IsHereditarilyCountable x) : Countable x.dom :=
  (isHereditarilyCountable_iff.1 hx).1

/-- Every immediate constituent of a hereditarily countably indexed name is hereditarily countably
indexed. -/
theorem IsHereditarilyCountable.elem {x : BVSet.{u, v} B}
    (hx : IsHereditarilyCountable x) (i : x.dom) : IsHereditarilyCountable (x.elem i) :=
  (isHereditarilyCountable_iff.1 hx).2 i

/-- Hereditary set of syntactic constituent subterms of a Boolean-valued set name, containing `z`
together with all subterms of its immediate constituents. -/
def subterms : BVSet.{u, v} B → Set (BVSet.{u, v} B)
  | ⟨α, f, w⟩ => insert (mk α f w) (⋃ i : α, subterms (f i))

theorem subterms_def (z : BVSet.{u, v} B) :
    subterms z = insert z (⋃ i : z.dom, subterms (z.elem i)) := by
  cases z; rfl

@[simp, grind =]
theorem subterms_mk (α : Type u) (f : α → BVSet.{u, v} B) (w : α → B) :
    subterms (mk α f w) = insert (mk α f w) (⋃ i : α, subterms (f i)) := rfl

theorem mem_subterms_iff {u z : BVSet.{u, v} B} :
    u ∈ subterms z ↔ u = z ∨ ∃ i : z.dom, u ∈ subterms (z.elem i) := by
  rw [subterms_def, mem_insert_iff, mem_iUnion]

@[simp]
theorem self_mem_subterms (z : BVSet.{u, v} B) : z ∈ subterms z := by
  rw [subterms_def]; exact mem_insert z _

/-- Every immediate constituent `z.elem i` belongs to `subterms z`. -/
theorem elem_mem_subterms (z : BVSet.{u, v} B) (i : z.dom) : z.elem i ∈ subterms z :=
  mem_subterms_iff.2 (Or.inr ⟨i, self_mem_subterms _⟩)

/-- Transitivity of syntactic subterm containment. -/
theorem mem_subterms_trans {u v z : BVSet.{u, v} B}
    (huv : u ∈ subterms v) (hvz : v ∈ subterms z) : u ∈ subterms z := by
  induction z with
  | mk α f w ih =>
    rcases mem_subterms_iff.1 hvz with rfl | ⟨i, hvi⟩
    · exact huv
    · exact mem_subterms_iff.2 (Or.inr ⟨i, ih i hvi⟩)

/-- Every immediate constituent of a syntactic subterm of `z` is again a syntactic subterm of
`z`. -/
theorem elem_mem_of_mem_subterms {u z : BVSet.{u, v} B}
    (hu : u ∈ subterms z) (i : u.dom) : u.elem i ∈ subterms z :=
  mem_subterms_trans (elem_mem_subterms u i) hu

/-- Every syntactic subterm of a hereditarily countably indexed name is hereditarily countably
indexed. -/
theorem IsHereditarilyCountable.of_mem_subterms {u z : BVSet.{u, v} B}
    (hz : IsHereditarilyCountable z) (hu : u ∈ subterms z) : IsHereditarilyCountable u := by
  induction hz with
  | mk f w _ ih =>
    rcases mem_subterms_iff.1 hu with rfl | ⟨i, hui⟩
    · exact isHereditarilyCountable_mk_iff.2 ⟨‹_›, ‹_›⟩
    · exact ih i hui

/-- The set of syntactic subterms of a hereditarily countably indexed name is countable. -/
theorem IsHereditarilyCountable.countable_subterms {z : BVSet.{u, v} B}
    (hz : IsHereditarilyCountable z) : (subterms z).Countable := by
  induction hz with
  | mk f w _ ih =>
    rw [subterms_mk]
    exact (countable_iUnion ih).insert _

end Basic

/-! ### Boolean empty set, pairing, union, separation, check, and mixing constructors -/

section Constructors

/-- The Boolean empty set $\emptyset_B \in V^{(B)}$ with empty index domain. -/
def empty {B : Type v} : BVSet.{u, v} B :=
  ⟨PEmpty.{u + 1}, PEmpty.elim, PEmpty.elim⟩

theorem empty_def {B : Type v} :
    (empty : BVSet.{u, v} B) = ⟨PEmpty.{u + 1}, PEmpty.elim, PEmpty.elim⟩ := rfl

@[simp, grind =]
theorem dom_empty {B : Type v} : (empty : BVSet.{u, v} B).dom = PEmpty.{u + 1} := rfl

@[simp, grind =]
theorem rank_empty {B : Type v} : rank (empty : BVSet.{u, v} B) = 0 := by simp [empty_def]

/-- The Boolean empty set is hereditarily countably indexed. -/
theorem isHereditarilyCountable_empty {B : Type v} :
    IsHereditarilyCountable (empty : BVSet.{u, v} B) :=
  .mk PEmpty.elim PEmpty.elim fun i ↦ i.elim

/-- Non-tautology witness: on `BVSet Bool`, indexing over `ULift (Set ℕ)` produces a name that is
not hereditarily countably indexed. -/
theorem exists_not_isHereditarilyCountable_bool :
    ∃ x : BVSet.{u, 0} Bool, ¬ IsHereditarilyCountable x := by
  refine ⟨⟨ULift.{u} (Set ℕ), fun _ ↦ empty, fun _ ↦ false⟩, fun h ↦ ?_⟩
  have : Countable (Set ℕ) := Equiv.ulift.countable_iff.1 h.countable_dom
  obtain ⟨g, hg⟩ := exists_surjective_nat (Set ℕ)
  exact cantor_surjective g hg

/-- Positive witness: `BVSet Bool` admits hereditarily countably indexed names. -/
theorem exists_isHereditarilyCountable_bool :
    ∃ x : BVSet.{u, 0} Bool, IsHereditarilyCountable x :=
  ⟨empty, isHereditarilyCountable_empty⟩

/-- The Boolean unordered pair $\{x, y\}_B \in V^{(B)}$ indexed by `ULift.{u} Bool` with unit
weights $\top$. -/
def pair {B : Type v} [Top B] (x y : BVSet.{u, v} B) : BVSet.{u, v} B :=
  ⟨ULift.{u} Bool, fun b ↦ cond b.down x y, fun _ ↦ ⊤⟩

theorem pair_def {B : Type v} [Top B] (x y : BVSet.{u, v} B) :
    pair x y = ⟨ULift.{u} Bool, fun b ↦ cond b.down x y, fun _ ↦ ⊤⟩ := rfl

@[simp, grind =]
theorem dom_pair {B : Type v} [Top B] (x y : BVSet.{u, v} B) :
    (pair x y).dom = ULift.{u} Bool := rfl

@[simp, grind =]
theorem elem_pair {B : Type v} [Top B] (x y : BVSet.{u, v} B) (b : ULift.{u} Bool) :
    (pair x y).elem b = cond b.down x y := rfl

@[simp, grind =]
theorem val_pair {B : Type v} [Top B] (x y : BVSet.{u, v} B) (b : ULift.{u} Bool) :
    (pair x y).val b = ⊤ := rfl

/-- Hereditary countable indexing is preserved under Boolean unordered pairing. -/
theorem IsHereditarilyCountable.pair {B : Type v} [Top B] {x y : BVSet.{u, v} B}
    (hx : IsHereditarilyCountable x) (hy : IsHereditarilyCountable y) :
    IsHereditarilyCountable (pair x y) :=
  .mk _ _ fun | ⟨false⟩ => hy | ⟨true⟩ => hx

/-- The Boolean singleton $\{x\}_B = \{x, x\}_B \in V^{(B)}$. -/
def singleton {B : Type v} [Top B] (x : BVSet.{u, v} B) : BVSet.{u, v} B := pair x x

theorem singleton_def {B : Type v} [Top B] (x : BVSet.{u, v} B) : singleton x = pair x x := rfl

/-- Hereditary countable indexing is preserved under Boolean singleton formation. -/
theorem IsHereditarilyCountable.singleton {B : Type v} [Top B] {x : BVSet.{u, v} B}
    (hx : IsHereditarilyCountable x) : IsHereditarilyCountable (singleton x) :=
  hx.pair hx

/-- The Boolean union $\bigcup_B x \in V^{(B)}$ indexed over $\sum_{i : x.\mathrm{dom}}
(x.\mathrm{elem}\, i).\mathrm{dom}$ with conjoined weights. -/
def bvUnion {B : Type v} [Min B] (x : BVSet.{u, v} B) : BVSet.{u, v} B :=
  ⟨Σ i : x.dom, (x.elem i).dom, fun p ↦ (x.elem p.1).elem p.2,
    fun p ↦ x.val p.1 ⊓ (x.elem p.1).val p.2⟩

theorem bvUnion_def {B : Type v} [Min B] (x : BVSet.{u, v} B) :
    bvUnion x = ⟨Σ i : x.dom, (x.elem i).dom, fun p ↦ (x.elem p.1).elem p.2,
      fun p ↦ x.val p.1 ⊓ (x.elem p.1).val p.2⟩ := rfl

@[simp, grind =]
theorem dom_bvUnion {B : Type v} [Min B] (x : BVSet.{u, v} B) :
    (bvUnion x).dom = Σ i : x.dom, (x.elem i).dom := rfl

@[simp, grind =]
theorem elem_bvUnion {B : Type v} [Min B] (x : BVSet.{u, v} B) (p : Σ i : x.dom, (x.elem i).dom) :
    (bvUnion x).elem p = (x.elem p.1).elem p.2 := rfl

@[simp, grind =]
theorem val_bvUnion {B : Type v} [Min B] (x : BVSet.{u, v} B) (p : Σ i : x.dom, (x.elem i).dom) :
    (bvUnion x).val p = x.val p.1 ⊓ (x.elem p.1).val p.2 := rfl

/-- Hereditary countable indexing is preserved under Boolean union. -/
theorem IsHereditarilyCountable.bvUnion {B : Type v} [Min B] {x : BVSet.{u, v} B}
    (hx : IsHereditarilyCountable x) : IsHereditarilyCountable (bvUnion x) := by
  have : Countable x.dom := hx.countable_dom
  have (i : x.dom) : Countable (x.elem i).dom := (hx.elem i).countable_dom
  exact .mk _ _ fun p ↦ (hx.elem p.1).elem p.2

/-- The Boolean separation $\{z \in x \mid \Phi(z)\}_B \in V^{(B)}$ weighting each constituent
`x.elem i` by `x.val i ⊓ Φ (x.elem i)`. -/
def bvSep {B : Type v} [Min B] (Φ : BVSet.{u, v} B → B) (x : BVSet.{u, v} B) : BVSet.{u, v} B :=
  ⟨x.dom, x.elem, fun i ↦ x.val i ⊓ Φ (x.elem i)⟩

theorem bvSep_def {B : Type v} [Min B] (Φ : BVSet.{u, v} B → B) (x : BVSet.{u, v} B) :
    bvSep Φ x = ⟨x.dom, x.elem, fun i ↦ x.val i ⊓ Φ (x.elem i)⟩ := rfl

@[simp, grind =]
theorem dom_bvSep {B : Type v} [Min B] (Φ : BVSet.{u, v} B → B) (x : BVSet.{u, v} B) :
    (bvSep Φ x).dom = x.dom := rfl

@[simp, grind =]
theorem elem_bvSep {B : Type v} [Min B] (Φ : BVSet.{u, v} B → B) (x : BVSet.{u, v} B)
    (i : x.dom) : (bvSep Φ x).elem i = x.elem i := rfl

@[simp, grind =]
theorem val_bvSep {B : Type v} [Min B] (Φ : BVSet.{u, v} B → B) (x : BVSet.{u, v} B)
    (i : x.dom) : (bvSep Φ x).val i = x.val i ⊓ Φ (x.elem i) := rfl

/-- Hereditary countable indexing is preserved under Boolean separation. -/
theorem IsHereditarilyCountable.bvSep {B : Type v} [Min B] (Φ : BVSet.{u, v} B → B)
    {x : BVSet.{u, v} B} (hx : IsHereditarilyCountable x) :
    IsHereditarilyCountable (bvSep Φ x) := by
  have : Countable x.dom := hx.countable_dom
  exact .mk _ _ fun i ↦ hx.elem i

/-- Canonical check-name embedding $\check{x} \in V^{(B)}$ of a ground pre-set $x$, assigning unit
weight $\top$ to every hereditary constituent. -/
def check {B : Type v} [Top B] : PSet.{u} → BVSet.{u, v} B
  | ⟨α, A⟩ => ⟨α, fun i ↦ check (A i), fun _ ↦ ⊤⟩

/-- Unfolding equation of `Forcing.BVSet.check` on an explicit `PSet` constructor. -/
theorem check_mk {B : Type v} [Top B] (α : Type u) (A : α → PSet.{u}) :
    check (B := B) ⟨α, A⟩ = ⟨α, fun i ↦ check (A i), fun _ ↦ ⊤⟩ := rfl

@[simp, grind =]
theorem dom_check {B : Type v} [Top B] (x : PSet.{u}) : (check (B := B) x).dom = x.Type := by
  cases x; rfl

@[simp, grind =]
theorem elem_check {B : Type v} [Top B] (α : Type u) (A : α → PSet.{u}) :
    (check (B := B) ⟨α, A⟩).elem = fun i ↦ check (A i) := rfl

@[simp, grind =]
theorem val_check {B : Type v} [Top B] (α : Type u) (A : α → PSet.{u}) :
    (check (B := B) ⟨α, A⟩).val = fun _ ↦ (⊤ : B) := rfl

theorem val_check_apply {B : Type v} [Top B] (x : PSet.{u}) (i : (check (B := B) x).dom) :
    (check (B := B) x).val i = ⊤ := by
  cases x; rfl

/-- Canonical check-name embedding $\check{x} \in V^{(B)}$ of an extensional ZFC set $x$ via its
chosen pre-set representative `x.out`. -/
noncomputable def checkZF {B : Type v} [Top B] (x : ZFSet.{u}) : BVSet.{u, v} B := check x.out

theorem checkZF_def {B : Type v} [Top B] (x : ZFSet.{u}) : checkZF (B := B) x = check x.out := rfl

/-- Boolean mixing $\mathrm{mix}(a, x) \in V^{(B)}$ of an indexed family of names `x : K → BVSet B`
weighted by `a : K → B`. -/
def mix {B : Type v} [Min B] {K : Type u} (a : K → B) (x : K → BVSet.{u, v} B) :
    BVSet.{u, v} B :=
  ⟨Σ k : K, (x k).dom, fun p ↦ (x p.1).elem p.2, fun p ↦ a p.1 ⊓ (x p.1).val p.2⟩

theorem mix_def {B : Type v} [Min B] {K : Type u} (a : K → B) (x : K → BVSet.{u, v} B) :
    mix a x = ⟨Σ k : K, (x k).dom, fun p ↦ (x p.1).elem p.2,
      fun p ↦ a p.1 ⊓ (x p.1).val p.2⟩ := rfl

@[simp, grind =]
theorem dom_mix {B : Type v} [Min B] {K : Type u} (a : K → B) (x : K → BVSet.{u, v} B) :
    (mix a x).dom = Σ k : K, (x k).dom := rfl

@[simp, grind =]
theorem elem_mix {B : Type v} [Min B] {K : Type u} (a : K → B) (x : K → BVSet.{u, v} B)
    (p : Σ k : K, (x k).dom) : (mix a x).elem p = (x p.1).elem p.2 := rfl

@[simp, grind =]
theorem val_mix {B : Type v} [Min B] {K : Type u} (a : K → B) (x : K → BVSet.{u, v} B)
    (p : Σ k : K, (x k).dom) : (mix a x).val p = a p.1 ⊓ (x p.1).val p.2 := rfl

/-- Countable Boolean mixing preserves hereditary countable indexing. -/
theorem IsHereditarilyCountable.mix {B : Type v} [Min B] {K : Type u} [Countable K]
    (a : K → B) {x : K → BVSet.{u, v} B} (hx : ∀ k, IsHereditarilyCountable (x k)) :
    IsHereditarilyCountable (mix a x) := by
  have (k : K) : Countable (x k).dom := (hx k).countable_dom
  exact .mk _ _ fun p ↦ (hx p.1).elem p.2

end Constructors

/-! ### Recursive Boolean truth values, equality laws, extensionality, and ZFC operations -/

section TruthValues

variable {B : Type v} [CompleteBooleanAlgebra B]

/-- Recursive Boolean equality truth value $\llbracket x = y \rrbracket \in B$ of two $B$-names. -/
def bvEq : BVSet.{u, v} B → BVSet.{u, v} B → B
  | ⟨α, f, w⟩, ⟨β, g, r⟩ =>
    (⨅ i : α, w i ⇨ ⨆ j : β, r j ⊓ bvEq (f i) (g j)) ⊓
      (⨅ j : β, r j ⇨ ⨆ i : α, w i ⊓ bvEq (f i) (g j))

/-- Boolean membership truth value $\llbracket x \in y \rrbracket \in B$ of two $B$-names. -/
def bvMem (x : BVSet.{u, v} B) : BVSet.{u, v} B → B
  | ⟨β, g, r⟩ => ⨆ j : β, r j ⊓ bvEq x (g j)

@[simp, grind =]
theorem bvMem_mk (x : BVSet.{u, v} B) (β : Type u) (g : β → BVSet.{u, v} B) (r : β → B) :
    bvMem x (mk β g r) = ⨆ j : β, r j ⊓ bvEq x (g j) := rfl

/-- Boolean membership $\llbracket x \in y \rrbracket$ expands as the supremum of weighted
equalities against the constituents of `y`. -/
theorem bvMem_eq_iSup (x y : BVSet.{u, v} B) :
    bvMem x y = ⨆ j : y.dom, y.val j ⊓ bvEq x (y.elem j) := by
  cases y; rfl

/-- Unfolding equation of `Forcing.BVSet.bvEq` on explicit constructors. -/
theorem bvEq_mk (α : Type u) (f : α → BVSet.{u, v} B) (w : α → B)
    (β : Type u) (g : β → BVSet.{u, v} B) (r : β → B) :
    bvEq (mk α f w) (mk β g r) =
      (⨅ i : α, w i ⇨ ⨆ j : β, r j ⊓ bvEq (f i) (g j)) ⊓
        (⨅ j : β, r j ⇨ ⨆ i : α, w i ⊓ bvEq (f i) (g j)) := rfl

/-- Symmetry of Boolean equality: $\llbracket x = y \rrbracket = \llbracket y = x \rrbracket$. -/
theorem bvEq_symm (x y : BVSet.{u, v} B) : bvEq x y = bvEq y x := by
  induction x generalizing y with
  | mk α f w ih =>
    cases y with
    | mk β g r =>
      simp only [bvEq_mk, ih]
      exact inf_comm _ _

/-- Boolean equality $\llbracket x = y \rrbracket$ expands as the meet of mutual Boolean inclusion
clauses expressed via `bvMem`. -/
theorem bvEq_eq_inf (x y : BVSet.{u, v} B) :
    bvEq x y =
      (⨅ i : x.dom, x.val i ⇨ bvMem (x.elem i) y) ⊓
        (⨅ j : y.dom, y.val j ⇨ bvMem (y.elem j) x) := by
  cases x with
  | mk α f w =>
    cases y with
    | mk β g r =>
      simp only [dom_mk, elem_mk, val_mk, bvEq_mk, bvMem_mk]
      refine congrArg₂ (· ⊓ ·) rfl (iInf_congr fun j ↦ congrArg (r j ⇨ ·) (iSup_congr fun i ↦ ?_))
      rw [bvEq_symm (f i) (g j)]

/-- Reflexivity of Boolean equality: $\llbracket x = x \rrbracket = \top$. -/
@[simp, grind =]
theorem bvEq_refl (x : BVSet.{u, v} B) : bvEq x x = ⊤ := by
  induction x with
  | mk α f w ih =>
    rw [bvEq_mk, eq_top_iff, le_inf_iff]
    refine ⟨le_iInf fun i ↦ le_himp_iff.2 ?_, le_iInf fun j ↦ le_himp_iff.2 ?_⟩
    · rw [top_inf_eq]; exact le_iSup_of_le i (by rw [ih i, inf_top_eq])
    · rw [top_inf_eq]; exact le_iSup_of_le j (by rw [ih j, inf_top_eq])

/-- Each constituent weight `x.val i` bounds the Boolean membership truth value
$\llbracket x.\mathrm{elem}(i) \in x \rrbracket$ from below. -/
theorem val_le_bvMem_elem (x : BVSet.{u, v} B) (i : x.dom) : x.val i ≤ bvMem (x.elem i) x := by
  rw [bvMem_eq_iSup]
  exact le_iSup_of_le i (by rw [bvEq_refl, inf_top_eq])

private lemma chain_iSup_inf {β γ : Type u} {p q w : B} {r : β → B} {u : γ → B}
    {e₁ : β → B} {e₂ : β → γ → B} {e₃ : γ → B}
    (h₁ : p ⊓ w ≤ ⨆ j : β, r j ⊓ e₁ j) (h₂ : ∀ j : β, q ⊓ r j ≤ ⨆ k : γ, u k ⊓ e₂ j k)
    (h₃ : ∀ j k, e₁ j ⊓ e₂ j k ≤ e₃ k) : (p ⊓ q) ⊓ w ≤ ⨆ k : γ, u k ⊓ e₃ k := by
  calc
    (p ⊓ q) ⊓ w = (p ⊓ w) ⊓ q := by ac_rfl
    _ ≤ (⨆ j : β, r j ⊓ e₁ j) ⊓ q := inf_le_inf_right _ h₁
    _ = ⨆ j : β, (q ⊓ r j) ⊓ e₁ j := by rw [iSup_inf_eq]; exact iSup_congr fun _ ↦ by ac_rfl
    _ ≤ ⨆ k : γ, u k ⊓ e₃ k := iSup_le fun j ↦ calc
      (q ⊓ r j) ⊓ e₁ j ≤ (⨆ k : γ, u k ⊓ e₂ j k) ⊓ e₁ j := inf_le_inf_right _ (h₂ j)
      _ = ⨆ k : γ, u k ⊓ (e₁ j ⊓ e₂ j k) := by rw [iSup_inf_eq]; exact iSup_congr fun _ ↦ by ac_rfl
      _ ≤ ⨆ k : γ, u k ⊓ e₃ k := iSup_mono fun k ↦ inf_le_inf_left _ (h₃ j k)

/-- Transitivity of Boolean equality:
$\llbracket x = y \rrbracket \wedge \llbracket y = z \rrbracket \le \llbracket x = z \rrbracket$. -/
theorem bvEq_trans (x y z : BVSet.{u, v} B) : bvEq x y ⊓ bvEq y z ≤ bvEq x z := by
  induction x generalizing y z with
  | mk α f w ih =>
    cases y with
    | mk β g r =>
      cases z with
      | mk γ h u =>
        have hxy₁ (i : α) : bvEq (mk α f w) (mk β g r) ⊓ w i ≤ ⨆ j, r j ⊓ bvEq (f i) (g j) := by
          rw [bvEq_mk]; exact le_himp_iff.1 (inf_le_left.trans (iInf_le _ i))
        have hxy₂ (j : β) : bvEq (mk α f w) (mk β g r) ⊓ r j ≤ ⨆ i, w i ⊓ bvEq (f i) (g j) := by
          rw [bvEq_mk]; exact le_himp_iff.1 (inf_le_right.trans (iInf_le _ j))
        have hyz₁ (j : β) : bvEq (mk β g r) (mk γ h u) ⊓ r j ≤ ⨆ k, u k ⊓ bvEq (g j) (h k) := by
          rw [bvEq_mk]; exact le_himp_iff.1 (inf_le_left.trans (iInf_le _ j))
        have hyz₂ (k : γ) : bvEq (mk β g r) (mk γ h u) ⊓ u k ≤ ⨆ j, r j ⊓ bvEq (g j) (h k) := by
          rw [bvEq_mk]; exact le_himp_iff.1 (inf_le_right.trans (iInf_le _ k))
        rw [bvEq_mk α f w γ h u]
        refine le_inf (le_iInf fun i ↦ le_himp_iff.2 ?_) (le_iInf fun k ↦ le_himp_iff.2 ?_)
        · exact chain_iSup_inf (hxy₁ i) hyz₁ fun j k ↦ ih i (g j) (h k)
        · rw [inf_comm (bvEq (mk α f w) (mk β g r))]
          refine chain_iSup_inf (hyz₂ k) hxy₂ fun j i ↦ ?_
          rw [inf_comm]
          exact ih i (g j) (h k)

/-- Left congruence of Boolean membership with respect to Boolean equality:
$\llbracket x = x' \rrbracket \wedge \llbracket x \in y \rrbracket \le
\llbracket x' \in y \rrbracket$. -/
theorem bvMem_congr_left (x x' y : BVSet.{u, v} B) : bvEq x x' ⊓ bvMem x y ≤ bvMem x' y := by
  rw [bvMem_eq_iSup, bvMem_eq_iSup, inf_iSup_eq]
  refine iSup_mono fun j ↦ ?_
  calc
    bvEq x x' ⊓ (y.val j ⊓ bvEq x (y.elem j))
        = y.val j ⊓ (bvEq x' x ⊓ bvEq x (y.elem j)) := by rw [bvEq_symm x x']; ac_rfl
    _ ≤ y.val j ⊓ bvEq x' (y.elem j) := inf_le_inf_left _ (bvEq_trans x' x (y.elem j))

/-- Right congruence of Boolean membership with respect to Boolean equality:
$\llbracket y = y' \rrbracket \wedge \llbracket x \in y \rrbracket \le
\llbracket x \in y' \rrbracket$. -/
theorem bvMem_congr_right (x y y' : BVSet.{u, v} B) : bvEq y y' ⊓ bvMem x y ≤ bvMem x y' := by
  rw [bvMem_eq_iSup x y, inf_iSup_eq]
  refine iSup_le fun j ↦ ?_
  have hj : bvEq y y' ⊓ y.val j ≤ bvMem (y.elem j) y' := by
    rw [bvEq_eq_inf y y']; exact le_himp_iff.1 (inf_le_left.trans (iInf_le _ j))
  calc
    bvEq y y' ⊓ (y.val j ⊓ bvEq x (y.elem j))
        = bvEq (y.elem j) x ⊓ (bvEq y y' ⊓ y.val j) := by rw [bvEq_symm x (y.elem j)]; ac_rfl
    _ ≤ bvEq (y.elem j) x ⊓ bvMem (y.elem j) y' := inf_le_inf_left _ hj
    _ ≤ bvMem x y' := bvMem_congr_left (y.elem j) x y'

/-! ### Boolean-extensional predicates -/

/-- A $B$-valued predicate $\Phi : V^{(B)} \to B$ is $B$-extensional if
$\llbracket x = y \rrbracket \wedge \Phi(x) \le \Phi(y)$ for all $x, y \in V^{(B)}$. -/
def IsExtensional (Φ : BVSet.{u, v} B → B) : Prop :=
  ∀ x y, bvEq x y ⊓ Φ x ≤ Φ y

theorem isExtensional_def (Φ : BVSet.{u, v} B → B) :
    IsExtensional Φ = ∀ x y, bvEq x y ⊓ Φ x ≤ Φ y := rfl

@[grind =]
theorem isExtensional_iff {Φ : BVSet.{u, v} B → B} :
    IsExtensional Φ ↔ ∀ x y, bvEq x y ⊓ Φ x ≤ Φ y := Iff.rfl

/-- A $B$-extensional predicate identifies names whose Boolean equality value is $\top$. -/
theorem IsExtensional.congr_eq {Φ : BVSet.{u, v} B → B} (hΦ : IsExtensional Φ)
    {x y : BVSet.{u, v} B} (hxy : bvEq x y = ⊤) : Φ x = Φ y := by
  refine le_antisymm ?_ ?_
  · calc Φ x = bvEq x y ⊓ Φ x := by rw [hxy, top_inf_eq]
      _ ≤ Φ y := hΦ x y
  · calc Φ y = bvEq y x ⊓ Φ y := by rw [bvEq_symm, hxy, top_inf_eq]
      _ ≤ Φ x := hΦ y x

/-- Symmetric meet identity `bvEq x y ⊓ Φ x = bvEq x y ⊓ Φ y` for a $B$-extensional `Φ`. -/
theorem IsExtensional.inf_eq {Φ : BVSet.{u, v} B → B} (hΦ : IsExtensional Φ)
    (x y : BVSet.{u, v} B) : bvEq x y ⊓ Φ x = bvEq x y ⊓ Φ y :=
  le_antisymm (le_inf inf_le_left (hΦ x y)) (le_inf inf_le_left (by rw [bvEq_symm]; exact hΦ y x))

/-- Left-section Boolean membership `x ↦ bvMem x y` is $B$-extensional. -/
theorem isExtensional_bvMem_left (y : BVSet.{u, v} B) : IsExtensional (fun x ↦ bvMem x y) :=
  fun x x' ↦ bvMem_congr_left x x' y

/-- Right-section Boolean membership `y ↦ bvMem x y` is $B$-extensional. -/
theorem isExtensional_bvMem_right (x : BVSet.{u, v} B) : IsExtensional (fun y ↦ bvMem x y) :=
  fun y y' ↦ bvMem_congr_right x y y'

/-- Left-section Boolean equality `x ↦ bvEq x y` is $B$-extensional. -/
theorem isExtensional_bvEq_left (y : BVSet.{u, v} B) : IsExtensional (fun x ↦ bvEq x y) :=
  fun x x' ↦ by rw [bvEq_symm x x']; exact bvEq_trans x' x y

/-- Right-section Boolean equality `y ↦ bvEq x y` is $B$-extensional. -/
theorem isExtensional_bvEq_right (x : BVSet.{u, v} B) : IsExtensional (fun y ↦ bvEq x y) :=
  fun y y' ↦ by rw [inf_comm]; exact bvEq_trans x y y'

/-! ### Boolean extensionality and ZFC set operations -/

/-- **Boolean Extensionality** (explicit Heyting implication form): Boolean equality equals the
infimum over all $z \in V^{(B)}$ of mutual membership implications. -/
theorem bvEq_eq_iInf_himp (x y : BVSet.{u, v} B) :
    bvEq x y = ⨅ z : BVSet.{u, v} B, (bvMem z x ⇨ bvMem z y) ⊓ (bvMem z y ⇨ bvMem z x) := by
  refine le_antisymm (le_iInf fun z ↦ le_inf (le_himp_iff.2 (bvMem_congr_right z x y)) ?_) ?_
  · rw [bvEq_symm x y]; exact le_himp_iff.2 (bvMem_congr_right z y x)
  · rw [bvEq_eq_inf x y]
    refine le_inf (le_iInf fun i ↦ le_himp_iff.2 ?_) (le_iInf fun j ↦ le_himp_iff.2 ?_)
    · exact (inf_le_inf ((iInf_le _ (x.elem i)).trans inf_le_left)
        (val_le_bvMem_elem x i)).trans (by simp)
    · exact (inf_le_inf ((iInf_le _ (y.elem j)).trans inf_le_right)
        (val_le_bvMem_elem y j)).trans (by simp)

/-- **Boolean Extensionality** (bi-implication form):
$\llbracket x = y \rrbracket = \bigwedge_{z \in V^{(B)}}
(\llbracket z \in x \rrbracket \Leftrightarrow \llbracket z \in y \rrbracket)$. -/
theorem bvEq_eq_iInf_bihimp (x y : BVSet.{u, v} B) :
    bvEq x y = ⨅ z : BVSet.{u, v} B, bvMem z x ⇔ bvMem z y := by
  rw [bvEq_eq_iInf_himp]
  exact iInf_congr fun _ ↦ inf_comm _ _

/-- Boolean membership in the Boolean empty set vanishes:
$\llbracket z \in \emptyset_B \rrbracket = \bot$. -/
@[simp, grind =]
theorem bvMem_empty (z : BVSet.{u, v} B) : bvMem z (empty : BVSet.{u, v} B) = ⊥ := by
  simp [empty_def]

/-- Boolean membership in the unordered pair:
$\llbracket z \in \{x, y\}_B \rrbracket = \llbracket z = x \rrbracket \vee
\llbracket z = y \rrbracket$. -/
@[simp, grind =]
theorem bvMem_pair (x y z : BVSet.{u, v} B) : bvMem z (pair x y) = bvEq z x ⊔ bvEq z y := by
  rw [pair_def, bvMem_mk]
  simp only [top_inf_eq]
  rw [← Equiv.ulift.symm.iSup_comp, iSup_bool_eq]
  rfl

/-- Boolean membership in the singleton:
$\llbracket z \in \{x\}_B \rrbracket = \llbracket z = x \rrbracket$. -/
@[simp, grind =]
theorem bvMem_singleton (x z : BVSet.{u, v} B) : bvMem z (singleton x) = bvEq z x := by
  rw [singleton_def, bvMem_pair, sup_idem]

/-- Index-wise evaluation of Boolean membership in `bvUnion x`. -/
theorem bvMem_bvUnion (x z : BVSet.{u, v} B) :
    bvMem z (bvUnion x) = ⨆ i : x.dom, x.val i ⊓ bvMem z (x.elem i) := by
  rw [bvUnion_def, bvMem_mk, iSup_sigma]
  refine iSup_congr fun i ↦ ?_
  rw [bvMem_eq_iSup z (x.elem i), inf_iSup_eq]
  exact iSup_congr fun _ ↦ inf_assoc _ _ _

/-- **Boolean Union Axiom**:
$\llbracket z \in \bigcup_B x \rrbracket = \bigvee_{y \in V^{(B)}}
(\llbracket y \in x \rrbracket \wedge \llbracket z \in y \rrbracket)$. -/
theorem bvMem_bvUnion_eq_iSup (x z : BVSet.{u, v} B) :
    bvMem z (bvUnion x) = ⨆ y : BVSet.{u, v} B, bvMem y x ⊓ bvMem z y := by
  rw [bvMem_bvUnion]
  refine le_antisymm (iSup_le fun i ↦ ?_) (iSup_le fun y ↦ ?_)
  · exact le_iSup_of_le (x.elem i) (inf_le_inf_right _ (val_le_bvMem_elem x i))
  · rw [bvMem_eq_iSup y x, iSup_inf_eq]
    refine iSup_mono fun i ↦ ?_
    calc
      (x.val i ⊓ bvEq y (x.elem i)) ⊓ bvMem z y
          = x.val i ⊓ (bvEq y (x.elem i) ⊓ bvMem z y) := by ac_rfl
      _ ≤ x.val i ⊓ bvMem z (x.elem i) := inf_le_inf_left _ (bvMem_congr_right z y (x.elem i))

/-- **Boolean Separation Axiom**: for every $B$-extensional predicate $\Phi$,
$\llbracket z \in \{u \in x \mid \Phi(u)\}_B \rrbracket =
\llbracket z \in x \rrbracket \wedge \Phi(z)$. -/
theorem bvMem_bvSep_of_isExtensional {Φ : BVSet.{u, v} B → B} (hΦ : IsExtensional Φ)
    (x z : BVSet.{u, v} B) : bvMem z (bvSep Φ x) = bvMem z x ⊓ Φ z := by
  rw [bvSep_def, bvMem_mk, bvMem_eq_iSup z x, iSup_inf_eq]
  refine iSup_congr fun i ↦ ?_
  calc
    (x.val i ⊓ Φ (x.elem i)) ⊓ bvEq z (x.elem i)
        = x.val i ⊓ (bvEq (x.elem i) z ⊓ Φ (x.elem i)) := by rw [bvEq_symm z (x.elem i)]; ac_rfl
    _ = x.val i ⊓ (bvEq (x.elem i) z ⊓ Φ z) := by rw [hΦ.inf_eq (x.elem i) z]
    _ = (x.val i ⊓ bvEq z (x.elem i)) ⊓ Φ z := by rw [bvEq_symm (x.elem i) z]; ac_rfl

/-- Positive non-triviality witness on `BVSet Bool`: Boolean membership of `empty` is a
non-constant `Bool`-extensional predicate taking both `false` and `true`. -/
theorem exists_isExtensional_nontrivial_bool :
    ∃ Φ : BVSet.{u, 0} Bool → Bool,
      IsExtensional Φ ∧ Φ empty = false ∧ Φ (singleton empty) = true := by
  refine ⟨fun z ↦ bvMem empty z, isExtensional_bvMem_right empty, bvMem_empty empty, ?_⟩
  dsimp only
  rw [bvMem_singleton, bvEq_refl]
  rfl

/-- Negative non-tautology witness on `BVSet Bool`: inspecting syntactic domain nonemptiness fails
`IsExtensional` because a phantom `⊥`-weighted element is Boolean-equal to `empty`. -/
theorem exists_not_isExtensional_bool :
    ∃ Φ : BVSet.{u, 0} Bool → Bool, ¬ IsExtensional Φ := by
  classical
  refine ⟨fun z ↦ decide (Nonempty z.dom), fun hΦ ↦ ?_⟩
  let y : BVSet.{u, 0} Bool := ⟨PUnit.{u + 1}, fun _ ↦ empty, fun _ ↦ false⟩
  have hyx : bvEq y empty = ⊤ := by rw [empty_def, bvEq_mk]; simp
  have hle := hΦ y empty
  rw [hyx, top_inf_eq] at hle
  dsimp only at hle
  rw [decide_eq_true ⟨PUnit.unit⟩, decide_eq_false fun ⟨e⟩ ↦ e.elim] at hle
  exact absurd hle (by decide)

end TruthValues

/-! ### Check-name faithfulness, the Mixing Lemma, and the Maximum Principle -/

section CheckAndMixing

variable {B : Type v} [CompleteBooleanAlgebra B]

private lemma bvEq_check_dichotomy (x y : PSet.{u}) :
    (PSet.Equiv x y → bvEq (check (B := B) x) (check y) = ⊤) ∧
      (¬ PSet.Equiv x y → bvEq (check (B := B) x) (check y) = ⊥) := by
  induction x generalizing y with
  | mk α A ih =>
    cases y with
    | mk β C =>
      rw [check_mk, check_mk, bvEq_mk]
      simp only [top_himp, top_inf_eq]
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · obtain ⟨h₁, h₂⟩ := PSet.equiv_iff.1 h
        rw [eq_top_iff, le_inf_iff]
        refine ⟨le_iInf fun i ↦ ?_, le_iInf fun j ↦ ?_⟩
        · obtain ⟨j, hij⟩ := h₁ i
          exact le_iSup_of_le j (le_of_eq ((ih i (C j)).1 hij).symm)
        · obtain ⟨i, hij⟩ := h₂ j
          exact le_iSup_of_le i (le_of_eq ((ih i (C j)).1 hij).symm)
      · rw [PSet.equiv_iff] at h
        push Not at h
        rw [← le_bot_iff]
        by_cases h₁ : ∀ i : α, ∃ j : β, PSet.Equiv (A i) (C j)
        · obtain ⟨j, hj⟩ := h h₁
          exact inf_le_right.trans
            (iInf_le_of_le j (iSup_le fun i ↦ le_of_eq ((ih i (C j)).2 (hj i))))
        · push Not at h₁
          obtain ⟨i, hi⟩ := h₁
          exact inf_le_left.trans
            (iInf_le_of_le i (iSup_le fun j ↦ le_of_eq ((ih i (C j)).2 (hi j))))

/-- Extensionally equivalent ground pre-sets have check names with Boolean equality $\top$. -/
theorem bvEq_check_of_equiv {x y : PSet.{u}} (h : PSet.Equiv x y) :
    bvEq (check (B := B) x) (check y) = ⊤ :=
  (bvEq_check_dichotomy x y).1 h

/-- Extensionally inequivalent ground pre-sets have check names with Boolean equality $\bot$. -/
theorem bvEq_check_of_not_equiv {x y : PSet.{u}} (h : ¬ PSet.Equiv x y) :
    bvEq (check (B := B) x) (check y) = ⊥ :=
  (bvEq_check_dichotomy x y).2 h

/-- Ground pre-set membership `x ∈ y` maps to Boolean membership value $\top$ on check names. -/
theorem bvMem_check_of_mem {x y : PSet.{u}} (h : x ∈ y) :
    bvMem (check (B := B) x) (check y) = ⊤ := by
  cases y with
  | mk β C =>
    obtain ⟨j, hj⟩ := PSet.mem_def.1 h
    rw [check_mk, bvMem_mk, eq_top_iff]
    exact le_iSup_of_le j (by rw [top_inf_eq, bvEq_check_of_equiv hj])

/-- Ground pre-set non-membership `x ∉ y` maps to Boolean membership value $\bot$ on check names. -/
theorem bvMem_check_of_not_mem {x y : PSet.{u}} (h : x ∉ y) :
    bvMem (check (B := B) x) (check y) = ⊥ := by
  cases y with
  | mk β C =>
    rw [check_mk, bvMem_mk, ← le_bot_iff]
    exact iSup_le fun j ↦ by rw [top_inf_eq, bvEq_check_of_not_equiv fun hxj ↦ h ⟨j, hxj⟩]

/-- In a nontrivial complete Boolean algebra, check equality equals $\top$ if and only if the
underlying pre-sets are extensionally equivalent. -/
@[simp, grind =]
theorem bvEq_check_eq_top_iff [Nontrivial B] {x y : PSet.{u}} :
    bvEq (check (B := B) x) (check y) = ⊤ ↔ PSet.Equiv x y := by
  refine ⟨fun h ↦ ?_, bvEq_check_of_equiv⟩
  by_contra hne
  rw [bvEq_check_of_not_equiv hne] at h; exact bot_ne_top h

/-- In a nontrivial complete Boolean algebra, check membership equals $\top$ if and only if
`x ∈ y` as pre-sets. -/
@[simp, grind =]
theorem bvMem_check_eq_top_iff [Nontrivial B] {x y : PSet.{u}} :
    bvMem (check (B := B) x) (check y) = ⊤ ↔ x ∈ y := by
  refine ⟨fun h ↦ ?_, bvMem_check_of_mem⟩
  by_contra hnm
  rw [bvMem_check_of_not_mem hnm] at h; exact bot_ne_top h

/-- Equal ZFC sets have check names with Boolean equality value $\top$. -/
theorem bvEq_checkZF_of_eq {x y : ZFSet.{u}} (h : x = y) :
    bvEq (checkZF (B := B) x) (checkZF y) = ⊤ := by
  subst h; exact bvEq_refl _

/-- Distinct ZFC sets have check names with Boolean equality value $\bot$. -/
theorem bvEq_checkZF_of_ne {x y : ZFSet.{u}} (h : x ≠ y) :
    bvEq (checkZF (B := B) x) (checkZF y) = ⊥ :=
  bvEq_check_of_not_equiv fun heq ↦
    h (by rw [← ZFSet.mk_out x, ← ZFSet.mk_out y, ZFSet.eq]; exact heq)

/-- ZFC membership `x ∈ y` maps to Boolean membership value $\top$ on `checkZF`. -/
theorem bvMem_checkZF_of_mem {x y : ZFSet.{u}} (h : x ∈ y) :
    bvMem (checkZF (B := B) x) (checkZF y) = ⊤ :=
  bvMem_check_of_mem (by rwa [← ZFSet.mk_mem_iff, ZFSet.mk_out, ZFSet.mk_out])

/-- ZFC non-membership `x ∉ y` maps to Boolean membership value $\bot$ on `checkZF`. -/
theorem bvMem_checkZF_of_not_mem {x y : ZFSet.{u}} (h : x ∉ y) :
    bvMem (checkZF (B := B) x) (checkZF y) = ⊥ :=
  bvMem_check_of_not_mem (by rwa [← ZFSet.mk_mem_iff, ZFSet.mk_out, ZFSet.mk_out])

/-- In a nontrivial complete Boolean algebra, `checkZF` reflects and preserves ZFC set equality. -/
@[simp, grind =]
theorem bvEq_checkZF_eq_top_iff [Nontrivial B] {x y : ZFSet.{u}} :
    bvEq (checkZF (B := B) x) (checkZF y) = ⊤ ↔ x = y := by
  rw [checkZF_def, checkZF_def, bvEq_check_eq_top_iff, ← ZFSet.eq, ZFSet.mk_out, ZFSet.mk_out]

/-- In a nontrivial complete Boolean algebra, `checkZF` reflects and preserves ZFC set
membership. -/
@[simp, grind =]
theorem bvMem_checkZF_eq_top_iff [Nontrivial B] {x y : ZFSet.{u}} :
    bvMem (checkZF (B := B) x) (checkZF y) = ⊤ ↔ x ∈ y := by
  rw [checkZF_def, checkZF_def, bvMem_check_eq_top_iff, ← ZFSet.mk_mem_iff, ZFSet.mk_out,
    ZFSet.mk_out]

/-- **Mixing Lemma**: for any pairwise disjoint family `a : K → B` and family of names
`x : K → BVSet B`, each weight `a k` bounds the Boolean equality of `mix a x` with `x k` from
below. -/
theorem le_bvEq_mix {K : Type u} {a : K → B} (ha : Pairwise (Disjoint on a))
    (x : K → BVSet.{u, v} B) (k : K) : a k ≤ bvEq (mix a x) (x k) := by
  classical
  rw [bvEq_eq_inf]
  refine le_inf (le_iInf fun ⟨m, i⟩ ↦ le_himp_iff.2 ?_) (le_iInf fun j ↦ le_himp_iff.2 ?_)
  · simp only [elem_mix, val_mix]
    by_cases hkm : k = m
    · subst hkm
      exact inf_le_right.trans (inf_le_right.trans (val_le_bvMem_elem (x k) i))
    · rw [← inf_assoc, (ha hkm).eq_bot, bot_inf_eq]
      exact bot_le
  · rw [bvMem_eq_iSup]
    exact le_iSup_of_le ⟨k, j⟩ (by simp only [val_mix, elem_mix, bvEq_refl, inf_top_eq, le_rfl])

end CheckAndMixing

/-! ### The Maximum Principle -/

section MaximumPrinciple

/-- **Maximum Principle** (existential fullness of $V^{(B)}$): when the complete Boolean algebra
`B` lies in the index universe `Type u`, every $B$-extensional predicate $\Phi : V^{(B)} \to B$
attains its supremum $\bigvee_{x \in V^{(B)}} \Phi(x)$ at some witnessing name $x_0 \in V^{(B)}$. -/
theorem exists_bvSet_eq_iSup {B : Type u} [CompleteBooleanAlgebra B]
    {Φ : BVSet.{u, u} B → B} (hΦ : IsExtensional Φ) :
    ∃ x₀ : BVSet.{u, u} B, Φ x₀ = ⨆ x : BVSet.{u, u} B, Φ x := by
  classical
  let b : B := ⨆ x : BVSet.{u, u} B, Φ x
  let M : Set B := {c : B | c ≠ ⊥ ∧ ∃ x : BVSet.{u, u} B, c ≤ Φ x}
  let S : Set (Set B) := {A : Set B | A ⊆ M ∧ A.Pairwise Disjoint}
  have hZorn : ∃ A, Maximal (· ∈ S) A := by
    refine zorn_subset S fun C hCS hC ↦ ⟨⋃₀ C, ⟨?_, ?_⟩, fun _ ↦ subset_sUnion_of_mem⟩
    · rintro c ⟨A, hAC, hcA⟩; exact (hCS hAC).1 hcA
    · rintro c₁ ⟨A₁, hA₁, hc₁⟩ c₂ ⟨A₂, hA₂, hc₂⟩ hne
      rcases hC.total hA₁ hA₂ with hsub | hsub
      · exact (hCS hA₂).2 (hsub hc₁) hc₂ hne
      · exact (hCS hA₁).2 hc₁ (hsub hc₂) hne
  obtain ⟨A, hA⟩ := hZorn
  have hAM : A ⊆ M := hA.prop.1
  have hAdisj : A.Pairwise Disjoint := hA.prop.2
  let s : B := ⨆ p : A, (p : B)
  have hbs : b ≤ s := by
    by_contra hnot
    let d : B := b ⊓ sᶜ
    have hd_ne : d ≠ ⊥ := fun hd ↦ hnot (disjoint_compl_right_iff.1 (disjoint_iff.2 hd))
    have hd_sup : (⨆ x : BVSet.{u, u} B, d ⊓ Φ x) ≠ ⊥ := by
      rwa [← inf_iSup_eq, inf_eq_left.2 inf_le_left]
    have hex : ∃ x : BVSet.{u, u} B, d ⊓ Φ x ≠ ⊥ := by
      by_contra hall; push Not at hall; exact hd_sup (iSup_eq_bot.2 hall)
    obtain ⟨x_d, hc₀_ne⟩ := hex
    let c₀ : B := d ⊓ Φ x_d
    have hc₀_disj : ∀ a ∈ A, Disjoint c₀ a := fun a ha ↦ disjoint_iff.2 <| le_antisymm
      ((inf_le_inf (inf_le_left.trans inf_le_right)
        (le_iSup (fun p : A ↦ (p : B)) ⟨a, ha⟩)).trans compl_inf_eq_bot.le) bot_le
    have hc₀_notMem : c₀ ∉ A := fun hc₀A ↦ hc₀_ne (disjoint_self.1 (hc₀_disj c₀ hc₀A))
    have hins : insert c₀ A ∈ S :=
      ⟨insert_subset ⟨hc₀_ne, x_d, inf_le_right⟩ hAM,
        hAdisj.insert fun a ha _ ↦ ⟨hc₀_disj a ha, (hc₀_disj a ha).symm⟩⟩
    exact hc₀_notMem ((hA.eq_of_subset hins (subset_insert c₀ A)).symm ▸ mem_insert c₀ A)
  choose f hf using fun p : A ↦ (hAM p.property).2
  have hdisj_val : Pairwise (Disjoint on (Subtype.val : A → B)) :=
    fun p q hpq ↦ hAdisj p.property q.property (Subtype.coe_ne_coe.2 hpq)
  let x₀ : BVSet.{u, u} B := mix (Subtype.val : A → B) f
  refine ⟨x₀, le_antisymm (le_iSup Φ x₀) (hbs.trans (iSup_le fun p ↦ ?_))⟩
  refine (le_inf ?_ (hf p)).trans (hΦ (f p) x₀)
  rw [bvEq_symm]
  exact le_bvEq_mix hdisj_val f p

end MaximumPrinciple

end BVSet

end Forcing
