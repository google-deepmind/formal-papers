module

public import PaperLib.SetTheory.Forcing.ChainCondition
public import Mathlib.Data.PFun

/-!
# Generalized Cohen Posets, Cohen Reals, and the Countable Lévy Collapse

This module formalizes partial-function forcing posets `Add(κ, I, Y)` (`Forcing.AddPoset`) on
`PFun I Y` (`I →. Y`), specializing to Cohen forcing `Cohen(I) = Add(ℵ₀, I × ℕ, Bool)`
(`Forcing.CohenPoset`) and the countable Lévy collapse `Col(ω, X) = Add(ℵ₀, ℕ, X)`
(`Forcing.LevyCollapse`):

1. **Generalized Cohen poset `Add(κ, I, Y)`**:
   partial functions `p : I →. Y` with `#(p.Dom) < κ` ordered by reverse extension (`q ≤ p` iff
   `p.Dom ⊆ q.Dom` and `q` agrees with `p` on `p.Dom`), greatest element `∅` when `0 < κ`,
   single-point conditions `AddPoset.single` when `1 < κ`, agreeing binary unions `AddPoset.union`
   forming greatest lower bounds when `ℵ₀ ≤ κ`, and single-point domain extensions
   `AddPoset.extend`.
2. **Compatibility, separativity, splitting, and regular closure**:
   characterization of `Forcing.Compat` as agreement on overlapping domains when `ℵ₀ ≤ κ`
   (`Forcing.compat_iff_agreeOn_inter`), separativity when `2 ≤ #Y` (`[Nontrivial Y]`,
   `Forcing.isSeparative_addPoset`), splitting when `κ ≤ #I` and `[Nontrivial Y]`
   (`Forcing.isSplitting_addPoset`), and `κ`-directed closure, `κ`-closure, and
   `< κ`-distributivity for regular `κ` (`Forcing.isDirectedClosedBelow_addPoset`,
   `Forcing.isClosedBelow_addPoset`, `Forcing.isDistributiveBelow_addPoset`).
3. **Bounded-support product isomorphism, Knaster property, and countable antichains**:
   canonical order isomorphism `AddPoset κ I Y ≃o BoundedSupportProd κ (fun _ : I ↦ (Part Y)ᵒᵈ)`
   (`Forcing.addPosetOrderIsoBoundedSupportProd`, specialized at `ℵ₀` to
   `Forcing.addPosetAleph0OrderIsoFinSupportProd`), Shanin root-agreement extraction of uncountable
   pairwise-compatible subsets in `AddPoset ℵ₀ I Y` for countable `Y` and arbitrary `I`
   (`Forcing.exists_uncountable_pairwise_compat_addPoset_aleph0`), and countability of all forcing
   antichains in `AddPoset ℵ₀ I Y` (`Forcing.countable_of_isAntichain_compat_addPoset_aleph0`).
4. **Adjoining `I`-many distinct Cohen reals and collapsing `X` to `ℕ`**:
   open density of the totality sets `Forcing.cohenTotalitySet` and separation sets
   `Forcing.cohenSepSet` in `Forcing.CohenPoset I`, extraction of an injective `I`-indexed family
   `Forcing.cohenReal : I → ℕ → Bool` from any generic filter meeting them, open density of the
   domain sets `Forcing.levyDomSet` and range sets `Forcing.levyRangeSet` in
   `Forcing.LevyCollapse X`, extraction of a generic surjection `Forcing.levyCollapseFun : ℕ → X`,
   and existence of uncountable forcing antichains in `Forcing.LevyCollapse X` whenever `X` is
   uncountable (`Forcing.exists_uncountable_isAntichain_compat_levyCollapse`).

## Main declarations

- `Forcing.AddPoset`, `Forcing.CohenPoset`, `Forcing.LevyCollapse`: generalized Cohen poset
  `Add(κ, I, Y)`, Cohen poset `Cohen(I)`, and countable Lévy collapse `Col(ω, X)`.
- `Forcing.AddPoset.le_iff_dom_subset_and_fn_eq`, `Forcing.AddPoset.le_iff_forall_mem`,
  `Forcing.AddPoset.empty`, `Forcing.AddPoset.single`, `Forcing.AddPoset.union`,
  `Forcing.AddPoset.isGLB_pair_union`: reverse-extension order characterizations, empty/top,
  singleton, and binary-union greatest lower bounds.
- `Forcing.compat_iff_agreeOn_inter`, `Forcing.isSeparative_addPoset`,
  `Forcing.isSplitting_addPoset`: domain-overlap compatibility, separativity, and splitting.
- `Forcing.isDirectedClosedBelow_addPoset`, `Forcing.isClosedBelow_addPoset`,
  `Forcing.isDistributiveBelow_addPoset`: regular-cardinal directed closure, chain closure, and
  distributivity of `Add(κ, I, Y)`.
- `Forcing.addPosetOrderIsoBoundedSupportProd`, `Forcing.addPosetAleph0OrderIsoFinSupportProd`,
  `Forcing.instIsKnasterAddPosetAleph0`, `Forcing.instHasCCCAddPosetAleph0`,
  `Forcing.exists_uncountable_pairwise_compat_addPoset_aleph0`,
  `Forcing.countable_of_isAntichain_compat_addPoset_aleph0`: finite-support product order
  isomorphism, Knaster property, and countable chain condition of `Add(ℵ₀, I, Y)`.
- `Forcing.cohenTotalitySet`, `Forcing.cohenSepSet`, `Forcing.cohenReal`,
  `Forcing.cohenReal_eq_fn`, `Forcing.cohenReal_injective`: dense open totality/separation sets and
  injective generic Cohen reals.
- `Forcing.levyDomSet`, `Forcing.levyRangeSet`, `Forcing.levyCollapseFun`,
  `Forcing.levyCollapseFun_eq_fn`, `Forcing.levyCollapseFun_surjective`,
  `Forcing.not_hasCCC_levyCollapse`,
  `Forcing.exists_uncountable_isAntichain_compat_levyCollapse`: generic Lévy collapse surjection and
  failure of the countable chain condition for uncountable `X`.

## References

* Juan M. Santiago, Matteo Viale, *Boolean valued semantics for infinitary logics*,
  arXiv:2112.09416 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Cardinal

universe u v

namespace Forcing

/-! ### Generalized Cohen poset `Add(κ, I, Y)` and basic operations -/

/-- The generalized Cohen forcing poset `Add(κ, I, Y)` of partial functions `toPFun : I →. Y`
whose domain `toPFun.Dom` has cardinality strictly less than `κ`, ordered by reverse extension. -/
structure AddPoset (κ : Cardinal.{u}) (I : Type u) (Y : Type v) where
  /-- Underlying partial function `I →. Y`. -/
  toPFun : I →. Y
  /-- Strict `< κ` cardinality bound on the domain of `toPFun`. -/
  card_dom_lt : #(toPFun.Dom) < κ

/-- Cohen forcing `Cohen(I) = Add(ℵ₀, I × ℕ, Bool)` adjoining `I`-many generic reals. -/
abbrev CohenPoset (I : Type u) : Type u :=
  AddPoset ℵ₀ (I × ℕ) Bool

/-- Countable Lévy collapse `Col(ω, X) = Add(ℵ₀, ℕ, X)` adjoining a generic surjection `ℕ → X`. -/
abbrev LevyCollapse (X : Type u) : Type u :=
  AddPoset ℵ₀ ℕ X

namespace AddPoset

section Basic

variable {κ : Cardinal.{u}} {I : Type u} {Y : Type v}

/-- Two conditions in `AddPoset κ I Y` are equal iff their underlying partial functions agree. -/
@[ext, grind ext]
theorem ext {p q : AddPoset κ I Y} (h : p.toPFun = q.toPFun) : p = q := by
  cases p
  cases q
  cases h
  rfl

/-- Two conditions in `AddPoset κ I Y` are equal iff they have the same domain and agree at every
point of that domain. -/
theorem ext_dom_fn {p q : AddPoset κ I Y} (hdom : p.toPFun.Dom = q.toPFun.Dom)
    (hfn : ∀ x (hp : x ∈ p.toPFun.Dom) (hq : x ∈ q.toPFun.Dom),
      p.toPFun.fn x hp = q.toPFun.fn x hq) : p = q :=
  ext (PFun.ext' (fun x ↦ by rw [hdom]) hfn)

/-- Reverse-extension partial order on `AddPoset κ I Y`: `q ≤ p` iff `p.toPFun x ≤ q.toPFun x` for
every `x : I` (i.e. `q` extends `p`). -/
instance instPartialOrder : PartialOrder (AddPoset κ I Y) where
  le q p := ∀ x : I, p.toPFun x ≤ q.toPFun x
  le_refl _ _ := le_rfl
  le_trans _ _ _ hrq hqp x := (hqp x).trans (hrq x)
  le_antisymm _ _ hqp hpq := ext (funext fun x ↦ (hpq x).antisymm (hqp x))

theorem le_def {p q : AddPoset κ I Y} :
    (q ≤ p) = ∀ x : I, p.toPFun x ≤ q.toPFun x :=
  rfl

/-- Graph-membership characterization of reverse extension: `q ≤ p` iff every pair `(x, y)` in `p`
also belongs to `q`. -/
theorem le_iff_forall_mem {p q : AddPoset κ I Y} :
    q ≤ p ↔ ∀ (x : I) (y : Y), y ∈ p.toPFun x → y ∈ q.toPFun x :=
  Iff.rfl

/-- Domain-inclusion and evaluation characterization of reverse extension in `AddPoset κ I Y`:
`q ≤ p` iff `p.toPFun.Dom ⊆ q.toPFun.Dom` and `q` agrees with `p` on `p.toPFun.Dom`. -/
@[simp, grind =]
theorem le_iff_dom_subset_and_fn_eq {p q : AddPoset κ I Y} :
    q ≤ p ↔ p.toPFun.Dom ⊆ q.toPFun.Dom ∧
      ∀ x (hp : x ∈ p.toPFun.Dom) (hq : x ∈ q.toPFun.Dom),
        q.toPFun.fn x hq = p.toPFun.fn x hp := by
  rw [le_iff_forall_mem]
  refine ⟨fun h ↦ ⟨fun x hx ↦ ?_, fun x hp hq ↦ ?_⟩, fun ⟨hsub, hfn⟩ x y hy ↦ ?_⟩
  · obtain ⟨y, hy⟩ := (PFun.mem_dom _ _).mp hx
    exact (PFun.mem_dom _ _).mpr ⟨y, h x y hy⟩
  · exact Part.get_eq_of_mem (h x _ (Part.get_mem hp)) hq
  · have hp : x ∈ p.toPFun.Dom := (PFun.mem_dom _ _).mpr ⟨y, hy⟩
    have hq : x ∈ q.toPFun.Dom := hsub hp
    exact (Part.get_eq_iff_mem hq).mp ((hfn x hp hq).trans (Part.get_eq_of_mem hy hp))

/-- Dependent domain-inclusion characterization of reverse extension in `AddPoset κ I Y`. -/
theorem le_iff_exists_dom_subset {p q : AddPoset κ I Y} :
    q ≤ p ↔ ∃ hsub : p.toPFun.Dom ⊆ q.toPFun.Dom,
      ∀ x (hx : x ∈ p.toPFun.Dom), q.toPFun.fn x (hsub hx) = p.toPFun.fn x hx :=
  le_iff_dom_subset_and_fn_eq.trans
    ⟨fun ⟨hsub, hfn⟩ ↦ ⟨hsub, fun x hx ↦ hfn x hx (hsub hx)⟩,
      fun ⟨hsub, hfn⟩ ↦ ⟨hsub, fun x hp _ ↦ hfn x hp⟩⟩

/-- If `q ≤ p`, then `p.toPFun.Dom ⊆ q.toPFun.Dom`. -/
theorem dom_subset_of_le {p q : AddPoset κ I Y} (h : q ≤ p) :
    p.toPFun.Dom ⊆ q.toPFun.Dom :=
  (le_iff_dom_subset_and_fn_eq.mp h).1

/-- If `q ≤ p`, then `q` evaluates to the same value as `p` at every `x ∈ p.toPFun.Dom`. -/
theorem fn_eq_of_le {p q : AddPoset κ I Y} (h : q ≤ p) {x : I}
    (hp : x ∈ p.toPFun.Dom) (hq : x ∈ q.toPFun.Dom) :
    q.toPFun.fn x hq = p.toPFun.fn x hp :=
  (le_iff_dom_subset_and_fn_eq.mp h).2 x hp hq

/-- If `q ≤ p` and `y ∈ p.toPFun x`, then `y ∈ q.toPFun x`. -/
theorem mem_of_le {p q : AddPoset κ I Y} (h : q ≤ p) {x : I} {y : Y}
    (hy : y ∈ p.toPFun x) : y ∈ q.toPFun x :=
  le_iff_forall_mem.mp h x y hy

/-- The empty partial function as a condition in `AddPoset κ I Y` whenever `0 < κ`. -/
def empty (hκ : 0 < κ) : AddPoset κ I Y where
  toPFun _ := Part.none
  card_dom_lt := by
    have hdom : (PFun.Dom fun _ : I ↦ (Part.none : Part Y)) = ∅ := by
      ext x
      simp
    simpa [hdom] using hκ

theorem empty_def (hκ : 0 < κ) :
    (empty hκ : AddPoset κ I Y).toPFun = fun _ ↦ Part.none :=
  rfl

@[simp, grind =]
theorem empty_toPFun_apply (hκ : 0 < κ) (x : I) :
    (empty hκ : AddPoset κ I Y).toPFun x = Part.none :=
  rfl

@[simp, grind =]
theorem dom_empty (hκ : 0 < κ) : (empty hκ : AddPoset κ I Y).toPFun.Dom = ∅ := by
  ext x
  simp [empty_def]

/-- Every condition in `AddPoset κ I Y` extends the empty condition `empty hκ`. -/
theorem le_empty (hκ : 0 < κ) (p : AddPoset κ I Y) : p ≤ empty hκ :=
  le_iff_forall_mem.mpr fun _ _ hy ↦ False.elim (Part.notMem_none _ hy)

/-- `OrderTop` structure on `AddPoset κ I Y` when `0 < κ`, with greatest element `empty hκ`. -/
@[instance_reducible]
def orderTopOfPos (hκ : 0 < κ) : OrderTop (AddPoset κ I Y) where
  top := empty hκ
  le_top := le_empty hκ

/-- `OrderTop` instance on `AddPoset κ I Y` from `[Fact (0 < κ)]`. -/
instance instOrderTopOfFactPos [hκ : Fact (0 < κ)] : OrderTop (AddPoset κ I Y) :=
  orderTopOfPos hκ.out

/-- Unconditional `OrderTop` instance on `AddPoset ℵ₀ I Y`. -/
instance instOrderTopAleph0 : OrderTop (AddPoset ℵ₀ I Y) :=
  orderTopOfPos Cardinal.aleph0_pos

/-- Unconditional `OrderTop` instance on `AddPoset (Cardinal.aleph o) I Y`. -/
noncomputable instance instOrderTopAleph (o : Ordinal.{u}) :
    OrderTop (AddPoset (Cardinal.aleph o) I Y) :=
  orderTopOfPos (Cardinal.aleph_pos o)

@[simp, grind =]
theorem top_toPFun_apply [hκ : Fact (0 < κ)] (x : I) :
    (⊤ : AddPoset κ I Y).toPFun x = Part.none :=
  rfl

@[simp, grind =]
theorem dom_top [hκ : Fact (0 < κ)] : (⊤ : AddPoset κ I Y).toPFun.Dom = ∅ :=
  dom_empty hκ.out

@[simp, grind =]
theorem top_toPFun_aleph0_apply (x : I) :
    (⊤ : AddPoset ℵ₀ I Y).toPFun x = Part.none :=
  rfl

@[simp, grind =]
theorem dom_top_aleph0 : (⊤ : AddPoset ℵ₀ I Y).toPFun.Dom = ∅ :=
  dom_empty Cardinal.aleph0_pos

@[simp, grind =]
theorem dom_top_aleph (o : Ordinal.{u}) :
    (⊤ : AddPoset (Cardinal.aleph o) I Y).toPFun.Dom = ∅ :=
  dom_empty (Cardinal.aleph_pos o)

/-- Single-point partial function `{(i, y)}` in `AddPoset κ I Y` when `1 < κ` (defined without
`[DecidableEq I]`). -/
def single (hκ : 1 < κ) (i : I) (y : Y) : AddPoset κ I Y where
  toPFun x := ⟨x = i, fun _ ↦ y⟩
  card_dom_lt := by
    have hdom : (PFun.Dom fun x : I ↦ (⟨x = i, fun _ ↦ y⟩ : Part Y)) = {i} := by
      ext x
      simp
    rw [hdom, Cardinal.mk_singleton]
    exact hκ

theorem single_def (hκ : 1 < κ) (i : I) (y : Y) :
    (single hκ i y).toPFun = fun x ↦ ⟨x = i, fun _ ↦ y⟩ :=
  rfl

@[simp, grind =]
theorem mem_single_toPFun_iff (hκ : 1 < κ) (i : I) (y : Y) (x : I) (z : Y) :
    z ∈ (single hκ i y).toPFun x ↔ x = i ∧ y = z := by
  rw [single_def, Part.mem_mk_iff, exists_prop]

@[simp, grind =]
theorem dom_single (hκ : 1 < κ) (i : I) (y : Y) :
    (single hκ i y).toPFun.Dom = {i} := by
  ext x
  simp [single_def]

/-- The point `i` belongs to the domain of `single hκ i y`. -/
theorem mem_dom_single_self (hκ : 1 < κ) (i : I) (y : Y) :
    i ∈ (single hκ i y).toPFun.Dom := by
  simp

/-- Evaluating `single hκ i y` at any point of its domain yields `y`. -/
theorem fn_single_of_mem (hκ : 1 < κ) (i : I) (y : Y) {x : I}
    (hx : x ∈ (single hκ i y).toPFun.Dom) :
    (single hκ i y).toPFun.fn x hx = y :=
  rfl

@[simp, grind =]
theorem fn_single_self (hκ : 1 < κ) (i : I) (y : Y) :
    (single hκ i y).toPFun.fn i (mem_dom_single_self hκ i y) = y :=
  rfl

/-- A condition `p` extends `single hκ i y` iff `y ∈ p.toPFun i`. -/
theorem le_single_iff (hκ : 1 < κ) {p : AddPoset κ I Y} {i : I} {y : Y} :
    p ≤ single hκ i y ↔ y ∈ p.toPFun i := by
  rw [le_iff_forall_mem]
  refine ⟨fun h ↦ h i y ⟨rfl, rfl⟩, fun hy x z hz ↦ ?_⟩
  obtain ⟨rfl, rfl⟩ := (mem_single_toPFun_iff hκ i y x z).mp hz
  exact hy

/-- Left-biased domain union `p ∪ q` of two conditions `p, q : AddPoset κ I Y` (`ℵ₀ ≤ κ`); when
`p` and `q` agree on `p.Dom ∩ q.Dom`, `p.union q hκ` is their set-theoretic union and greatest
lower bound in `AddPoset κ I Y`. -/
noncomputable def union (p q : AddPoset κ I Y) (hκ : ℵ₀ ≤ κ) : AddPoset κ I Y where
  toPFun x :=
    ⟨x ∈ p.toPFun.Dom ∨ x ∈ q.toPFun.Dom, fun hmem ↦ by
      classical
      exact if hp : x ∈ p.toPFun.Dom then p.toPFun.fn x hp
        else q.toPFun.fn x (hmem.resolve_left hp)⟩
  card_dom_lt := by
    have hdom : (PFun.Dom fun x : I ↦
        (⟨x ∈ p.toPFun.Dom ∨ x ∈ q.toPFun.Dom, fun hmem ↦ by
          classical
          exact if hp : x ∈ p.toPFun.Dom then p.toPFun.fn x hp
            else q.toPFun.fn x (hmem.resolve_left hp)⟩ : Part Y)) =
          p.toPFun.Dom ∪ q.toPFun.Dom := by
      ext x
      rfl
    rw [hdom]
    exact (Cardinal.mk_union_le _ _).trans_lt
      (Cardinal.add_lt_of_lt hκ p.card_dom_lt q.card_dom_lt)

@[simp, grind =]
theorem dom_union (p q : AddPoset κ I Y) (hκ : ℵ₀ ≤ κ) :
    (p.union q hκ).toPFun.Dom = p.toPFun.Dom ∪ q.toPFun.Dom :=
  rfl

/-- Evaluation of `p.union q hκ` on `x ∈ p.toPFun.Dom` agrees with `p`. -/
theorem fn_union_of_mem_left (p q : AddPoset κ I Y) (hκ : ℵ₀ ≤ κ)
    {x : I} (hp : x ∈ p.toPFun.Dom) (hu : x ∈ (p.union q hκ).toPFun.Dom) :
    (p.union q hκ).toPFun.fn x hu = p.toPFun.fn x hp := by
  dsimp only [union, PFun.fn]
  exact dite_eq_left_of_eq_true (eq_true hp)

/-- When `p` and `q` agree on `p.Dom ∩ q.Dom`, evaluation of `p.union q hκ` on `x ∈ q.toPFun.Dom`
agrees with `q`. -/
theorem fn_union_of_mem_right (p q : AddPoset κ I Y) (hκ : ℵ₀ ≤ κ)
    (h : ∀ x (hp : x ∈ p.toPFun.Dom) (hq : x ∈ q.toPFun.Dom),
      p.toPFun.fn x hp = q.toPFun.fn x hq)
    {x : I} (hq : x ∈ q.toPFun.Dom) (hu : x ∈ (p.union q hκ).toPFun.Dom) :
    (p.union q hκ).toPFun.fn x hu = q.toPFun.fn x hq := by
  dsimp only [union, PFun.fn]
  by_cases hp : x ∈ p.toPFun.Dom
  · exact (dite_eq_left_of_eq_true (eq_true hp)).trans (h x hp hq)
  · exact dite_eq_right_of_eq_false (eq_false hp)

/-- When `p` and `q` agree on `p.Dom ∩ q.Dom`, membership in `(p.union q hκ).toPFun x` is
the disjunction of membership in `p.toPFun x` and `q.toPFun x`. -/
theorem mem_union_toPFun_iff (p q : AddPoset κ I Y) (hκ : ℵ₀ ≤ κ)
    (h : ∀ x (hp : x ∈ p.toPFun.Dom) (hq : x ∈ q.toPFun.Dom),
      p.toPFun.fn x hp = q.toPFun.fn x hq) (x : I) (y : Y) :
    y ∈ (p.union q hκ).toPFun x ↔ y ∈ p.toPFun x ∨ y ∈ q.toPFun x := by
  refine ⟨fun hy ↦ ?_, fun hy ↦ ?_⟩
  · have hu : x ∈ (p.union q hκ).toPFun.Dom := (PFun.mem_dom _ _).mpr ⟨y, hy⟩
    have hval : (p.union q hκ).toPFun.fn x hu = y := Part.get_eq_of_mem hy hu
    rcases hu with hp | hq
    · exact Or.inl ((Part.get_eq_iff_mem hp).mp
        ((fn_union_of_mem_left p q hκ hp (Or.inl hp)).symm.trans hval))
    · exact Or.inr ((Part.get_eq_iff_mem hq).mp
        ((fn_union_of_mem_right p q hκ h hq (Or.inr hq)).symm.trans hval))
  · rcases hy with hp | hq
    · have hxp : x ∈ p.toPFun.Dom := (PFun.mem_dom _ _).mpr ⟨y, hp⟩
      have hu : x ∈ (p.union q hκ).toPFun.Dom := Or.inl hxp
      exact (Part.get_eq_iff_mem hu).mp
        ((fn_union_of_mem_left p q hκ hxp hu).trans (Part.get_eq_of_mem hp hxp))
    · have hxq : x ∈ q.toPFun.Dom := (PFun.mem_dom _ _).mpr ⟨y, hq⟩
      have hu : x ∈ (p.union q hκ).toPFun.Dom := Or.inr hxq
      exact (Part.get_eq_iff_mem hu).mp
        ((fn_union_of_mem_right p q hκ h hxq hu).trans (Part.get_eq_of_mem hq hxq))

/-- `p.union q hκ` always extends `p`. -/
theorem union_le_left (p q : AddPoset κ I Y) (hκ : ℵ₀ ≤ κ) :
    p.union q hκ ≤ p :=
  le_iff_dom_subset_and_fn_eq.mpr
    ⟨Set.subset_union_left, fun _ hp hu ↦ fn_union_of_mem_left p q hκ hp hu⟩

/-- When `p` and `q` agree on `p.Dom ∩ q.Dom`, `p.union q hκ` extends `q`. -/
theorem union_le_right (p q : AddPoset κ I Y) (hκ : ℵ₀ ≤ κ)
    (h : ∀ x (hp : x ∈ p.toPFun.Dom) (hq : x ∈ q.toPFun.Dom),
      p.toPFun.fn x hp = q.toPFun.fn x hq) :
    p.union q hκ ≤ q :=
  le_iff_forall_mem.mpr fun x y hy ↦ (mem_union_toPFun_iff p q hκ h x y).mpr (Or.inr hy)

/-- Any common extension `r ≤ p` and `r ≤ q` also extends `p.union q hκ`. -/
theorem le_union {p q r : AddPoset κ I Y} (hκ : ℵ₀ ≤ κ)
    (hrp : r ≤ p) (hrq : r ≤ q) : r ≤ p.union q hκ := by
  have h : ∀ x (hp : x ∈ p.toPFun.Dom) (hq : x ∈ q.toPFun.Dom),
      p.toPFun.fn x hp = q.toPFun.fn x hq := by
    intro x hp hq
    have hr : x ∈ r.toPFun.Dom := dom_subset_of_le hrp hp
    exact (fn_eq_of_le hrp hp hr).symm.trans (fn_eq_of_le hrq hq hr)
  exact le_iff_forall_mem.mpr fun x y hy ↦
    ((mem_union_toPFun_iff p q hκ h x y).mp hy).elim
      (le_iff_forall_mem.mp hrp x y) (le_iff_forall_mem.mp hrq x y)

/-- For agreeing conditions `p, q : AddPoset κ I Y` (`ℵ₀ ≤ κ`), `p.union q hκ` is the greatest
lower bound of `{p, q}`. -/
theorem isGLB_pair_union (p q : AddPoset κ I Y) (hκ : ℵ₀ ≤ κ)
    (h : ∀ x (hp : x ∈ p.toPFun.Dom) (hq : x ∈ q.toPFun.Dom),
      p.toPFun.fn x hp = q.toPFun.fn x hq) :
    IsGLB {p, q} (p.union q hκ) := by
  refine ⟨fun z hz ↦ ?_, fun r hr ↦ le_union hκ (hr (Or.inl rfl)) (hr (Or.inr rfl))⟩
  rcases hz with hzp | hzq
  · rw [Set.mem_singleton_iff.mp hzp]; exact union_le_left p q hκ
  · rw [Set.mem_singleton_iff.mp hzq]; exact union_le_right p q hκ h

/-- Single-point extension `p ∪ {(x, y)}` of `p : AddPoset κ I Y` (`ℵ₀ ≤ κ`) at a point `x : I`. -/
noncomputable def extend (p : AddPoset κ I Y) (hκ : ℵ₀ ≤ κ) (x : I) (y : Y) : AddPoset κ I Y :=
  p.union (single (Cardinal.one_lt_aleph0.trans_le hκ) x y) hκ

/-- `p.extend hκ x y` is a strengthening of `p`. -/
theorem extend_le (p : AddPoset κ I Y) (hκ : ℵ₀ ≤ κ) (x : I) (y : Y) :
    p.extend hκ x y ≤ p :=
  union_le_left _ _ hκ

@[simp, grind =]
theorem dom_extend (p : AddPoset κ I Y) (hκ : ℵ₀ ≤ κ) (x : I) (y : Y) :
    (p.extend hκ x y).toPFun.Dom = insert x p.toPFun.Dom := by
  change p.toPFun.Dom ∪ (single _ x y).toPFun.Dom = insert x p.toPFun.Dom
  rw [dom_single, Set.union_singleton]

/-- The newly adjoined point `x` belongs to `(p.extend hκ x y).toPFun.Dom`. -/
theorem mem_dom_extend_self (p : AddPoset κ I Y) (hκ : ℵ₀ ≤ κ) (x : I) (y : Y) :
    x ∈ (p.extend hκ x y).toPFun.Dom := by
  rw [dom_extend]
  exact Set.mem_insert x _

/-- Evaluating `p.extend hκ x y` at a fresh point `x ∉ p.toPFun.Dom` returns `y`. -/
theorem fn_extend_self (p : AddPoset κ I Y) (hκ : ℵ₀ ≤ κ) {x : I}
    (hx : x ∉ p.toPFun.Dom) (y : Y) (hdom : x ∈ (p.extend hκ x y).toPFun.Dom) :
    (p.extend hκ x y).toPFun.fn x hdom = y := by
  have hs := mem_dom_single_self (Cardinal.one_lt_aleph0.trans_le hκ) x y
  refine fn_union_of_mem_right p _ hκ (fun z hp hq ↦ ?_) hs hdom
  have hzx : z = x := Set.mem_singleton_iff.mp ((dom_single _ x y) ▸ hq)
  exact False.elim (hx (hzx ▸ hp))

/-- Evaluating `p.extend hκ x y` at any `z ∈ p.toPFun.Dom` preserves `p`'s value. -/
theorem fn_extend_of_mem (p : AddPoset κ I Y) (hκ : ℵ₀ ≤ κ) (x : I) (y : Y)
    {z : I} (hz : z ∈ p.toPFun.Dom) (hdom : z ∈ (p.extend hκ x y).toPFun.Dom) :
    (p.extend hκ x y).toPFun.fn z hdom = p.toPFun.fn z hz :=
  fn_union_of_mem_left p _ hκ hz hdom

end Basic

end AddPoset

/-! ### Compatibility, separativity, and splitting on `Add(κ, I, Y)` -/

section CompatAndSplitting

variable {κ : Cardinal.{u}} {I : Type u} {Y : Type v}

/-- Compatible conditions in `AddPoset κ I Y` agree at every point of `p.Dom ∩ q.Dom`. -/
theorem fn_eq_of_compat {p q : AddPoset κ I Y} (h : Compat p q) (x : I)
    (hp : x ∈ p.toPFun.Dom) (hq : x ∈ q.toPFun.Dom) :
    p.toPFun.fn x hp = q.toPFun.fn x hq := by
  obtain ⟨r, hrp, hrq⟩ := compat_iff.mp h
  have hr : x ∈ r.toPFun.Dom := AddPoset.dom_subset_of_le hrp hp
  exact (AddPoset.fn_eq_of_le hrp hp hr).symm.trans (AddPoset.fn_eq_of_le hrq hq hr)

/-- When `ℵ₀ ≤ κ`, two conditions `p, q : AddPoset κ I Y` are compatible if and only if they agree
on `p.toPFun.Dom ∩ q.toPFun.Dom`. -/
theorem compat_iff_agreeOn_inter (hκ : ℵ₀ ≤ κ) {p q : AddPoset κ I Y} :
    Compat p q ↔ ∀ x (hp : x ∈ p.toPFun.Dom) (hq : x ∈ q.toPFun.Dom),
      p.toPFun.fn x hp = q.toPFun.fn x hq :=
  ⟨fn_eq_of_compat, fun h ↦
    compat_iff.mpr ⟨p.union q hκ, p.union_le_left q hκ, p.union_le_right q hκ h⟩⟩

@[simp, grind =]
theorem compat_addPoset_aleph0_iff {p q : AddPoset ℵ₀ I Y} :
    Compat p q ↔ ∀ x (hp : x ∈ p.toPFun.Dom) (hq : x ∈ q.toPFun.Dom),
      p.toPFun.fn x hp = q.toPFun.fn x hq :=
  compat_iff_agreeOn_inter le_rfl

/-- When `ℵ₀ ≤ κ` and `Y` is nontrivial, `AddPoset κ I Y` is separative. -/
theorem isSeparative_addPoset (hκ : ℵ₀ ≤ κ) [Nontrivial Y] :
    IsSeparative (AddPoset κ I Y) := by
  rw [isSeparative_iff]
  intro p q hnot
  classical
  by_cases hsub : p.toPFun.Dom ⊆ q.toPFun.Dom
  · rw [AddPoset.le_iff_dom_subset_and_fn_eq] at hnot
    push Not at hnot
    obtain ⟨x, hp, hq, hne⟩ := hnot hsub
    exact ⟨q, le_rfl, fun hc ↦ hne (fn_eq_of_compat hc x hq hp)⟩
  · obtain ⟨x, hxp, hxq⟩ := Set.not_subset.mp hsub
    obtain ⟨y, hy⟩ := exists_ne (p.toPFun.fn x hxp)
    let r := q.extend hκ x y
    have hxr : x ∈ r.toPFun.Dom := q.mem_dom_extend_self hκ x y
    refine ⟨r, q.extend_le hκ x y, fun hc ↦ hy ?_⟩
    exact (q.fn_extend_self hκ hxq y hxr).symm.trans (fn_eq_of_compat hc x hxr hxp)

/-- Cardinal formulation of separativity: if `ℵ₀ ≤ κ` and `2 ≤ #Y`, then `AddPoset κ I Y` is
separative. -/
theorem isSeparative_addPoset_of_two_le_card (hκ : ℵ₀ ≤ κ) (hY : 2 ≤ #Y) :
    IsSeparative (AddPoset κ I Y) := by
  have : Nontrivial Y := nontrivial_iff.mpr (Cardinal.two_le_iff.mp hY)
  exact isSeparative_addPoset hκ

/-- `AddPoset ℵ₀ I Y` is separative whenever `[Nontrivial Y]`. -/
instance instIsSeparativeAddPosetAleph0 [Nontrivial Y] : IsSeparative (AddPoset ℵ₀ I Y) :=
  isSeparative_addPoset le_rfl

/-- When `ℵ₀ ≤ κ ≤ #I` and `Y` is nontrivial, `AddPoset κ I Y` is splitting (atomless). -/
theorem isSplitting_addPoset (hκ : ℵ₀ ≤ κ) (hI : κ ≤ #I) [Nontrivial Y] :
    IsSplitting (AddPoset κ I Y) := by
  rw [isSplitting_iff]
  intro p
  obtain ⟨x, hx⟩ := Cardinal.compl_nonempty_of_mk_lt_mk (p.card_dom_lt.trans_le hI)
  obtain ⟨y₀, y₁, hy⟩ := exists_pair_ne Y
  let q₀ := p.extend hκ x y₀
  let q₁ := p.extend hκ x y₁
  have hx₀ : x ∈ q₀.toPFun.Dom := p.mem_dom_extend_self hκ x y₀
  have hx₁ : x ∈ q₁.toPFun.Dom := p.mem_dom_extend_self hκ x y₁
  refine ⟨q₀, q₁, p.extend_le hκ x y₀, p.extend_le hκ x y₁, fun hc ↦ hy ?_⟩
  exact (p.fn_extend_self hκ hx y₀ hx₀).symm.trans
    ((fn_eq_of_compat hc x hx₀ hx₁).trans (p.fn_extend_self hκ hx y₁ hx₁))

/-- Cardinal formulation of splitting: if `ℵ₀ ≤ κ`, `κ ≤ #I`, and `2 ≤ #Y`, then `AddPoset κ I Y`
is splitting. -/
theorem isSplitting_addPoset_of_two_le_card (hκ : ℵ₀ ≤ κ) (hI : κ ≤ #I) (hY : 2 ≤ #Y) :
    IsSplitting (AddPoset κ I Y) := by
  have : Nontrivial Y := nontrivial_iff.mpr (Cardinal.two_le_iff.mp hY)
  exact isSplitting_addPoset hκ hI

/-- `AddPoset ℵ₀ I Y` is splitting whenever `I` is infinite and `Y` is nontrivial. -/
instance instIsSplittingAddPosetAleph0 [Infinite I] [Nontrivial Y] :
    IsSplitting (AddPoset ℵ₀ I Y) :=
  isSplitting_addPoset le_rfl (Cardinal.aleph0_le_mk I)

/-- `CohenPoset I` is splitting whenever `I` is nonempty. -/
instance instIsSplittingCohenPoset [Nonempty I] : IsSplitting (CohenPoset I) := by
  have : Infinite (I × ℕ) :=
    Infinite.of_surjective Prod.snd fun n ↦ ⟨(Classical.arbitrary I, n), rfl⟩
  infer_instance

end CompatAndSplitting

/-! ### Regular-cardinal directed closure, chain closure, and distributivity -/

section RegularClosure

variable {I Y : Type u} {κ : Cardinal.{u}}

/-- For every regular cardinal `κ`, `AddPoset κ I Y` is `κ`-directed closed. -/
theorem isDirectedClosedBelow_addPoset (hκ : κ.IsRegular) :
    IsDirectedClosedBelow (AddPoset κ I Y) κ := by
  rw [isDirectedClosedBelow_iff]
  intro D _ hdir hcard
  let U : Set I := ⋃ d : D, d.val.toPFun.Dom
  have hU : #U < κ :=
    (Cardinal.card_iUnion_lt_iff_forall_of_isRegular hκ hcard).mpr fun d ↦ d.val.card_dom_lt
  let u : AddPoset κ I Y :=
    { toPFun := fun x ↦ ⟨x ∈ U, fun hx ↦
        let d := Classical.choose (Set.mem_iUnion.mp hx)
        d.val.toPFun.fn x (Classical.choose_spec (Set.mem_iUnion.mp hx))⟩
      card_dom_lt := hU }
  refine ⟨u, fun d hd ↦ AddPoset.le_iff_dom_subset_and_fn_eq.mpr ⟨?_, fun x hxd hxu ↦ ?_⟩⟩
  · intro x hxd
    exact Set.mem_iUnion.mpr ⟨⟨d, hd⟩, hxd⟩
  · let d₀ := Classical.choose (Set.mem_iUnion.mp hxu)
    have hxd₀ : x ∈ d₀.val.toPFun.Dom := Classical.choose_spec (Set.mem_iUnion.mp hxu)
    obtain ⟨r, _, hrd₀, hrd⟩ := hdir d₀.val d₀.property d hd
    exact fn_eq_of_compat (compat_iff.mpr ⟨r, hrd₀, hrd⟩) x hxd₀ hxd

/-- For every regular cardinal `κ`, `AddPoset κ I Y` is `κ`-closed. -/
theorem isClosedBelow_addPoset (hκ : κ.IsRegular) :
    IsClosedBelow (AddPoset κ I Y) κ :=
  (isDirectedClosedBelow_addPoset hκ).isClosedBelow

/-- For every regular cardinal `κ`, `AddPoset κ I Y` is `< κ`-distributive. -/
theorem isDistributiveBelow_addPoset (hκ : κ.IsRegular) :
    IsDistributiveBelow (AddPoset κ I Y) κ :=
  (isClosedBelow_addPoset hκ).isDistributiveBelow

/-- `AddPoset ℵ₁ I Y` is `ω`-closed. -/
instance instIsOmegaClosedAddPosetAlephOne :
    IsOmegaClosed (AddPoset (Cardinal.aleph 1) I Y) :=
  isClosedBelow_aleph_one_iff_isOmegaClosed.mp
    (isClosedBelow_addPoset Cardinal.isRegular_aleph_one)

/-- `AddPoset ℵ₁ I Y` is `ω`-distributive. -/
instance instIsOmegaDistributiveAddPosetAlephOne :
    IsOmegaDistributive (AddPoset (Cardinal.aleph 1) I Y) :=
  inferInstance

end RegularClosure

/-! ### Bounded-support product isomorphism, Knaster property, and countable antichains -/

section ChainCondition

variable {κ : Cardinal.{u}} {I : Type u} {Y : Type v}

private lemma support_toDual_eq_dom (f : I →. Y) :
    support (fun i : I ↦ OrderDual.toDual (f i)) = f.Dom := by
  ext i
  rw [mem_support_iff, PFun.mem_dom]
  change OrderDual.toDual (f i) ≠ OrderDual.toDual Part.none ↔ _
  rw [OrderDual.toDual.injective.ne_iff, Part.ne_none_iff]
  exact exists_congr fun _ ↦ Part.eq_some_iff

/-- Canonical order isomorphism identifying `AddPoset κ I Y` with the `< κ`-support product
`BoundedSupportProd κ (fun _ : I ↦ (Part Y)ᵒᵈ)` over the flat dual domain `(Part Y)ᵒᵈ`. -/
def addPosetOrderIsoBoundedSupportProd :
    AddPoset κ I Y ≃o BoundedSupportProd κ (fun _ : I ↦ (Part Y)ᵒᵈ) where
  toFun p :=
    { toFun := fun i ↦ OrderDual.toDual (p.toPFun i)
      card_support_lt := by
        rw [support_toDual_eq_dom]
        exact p.card_dom_lt }
  invFun g :=
    { toPFun := (fun i ↦ OrderDual.ofDual (g i) : I →. Y)
      card_dom_lt := by
        rw [← support_toDual_eq_dom (fun i ↦ OrderDual.ofDual (g i) : I →. Y)]
        exact g.card_support_lt }
  left_inv _ := AddPoset.ext rfl
  right_inv _ := BoundedSupportProd.ext fun _ ↦ rfl
  map_rel_iff' := BoundedSupportProd.le_iff

@[simp]
theorem addPosetOrderIsoBoundedSupportProd_apply (p : AddPoset κ I Y) (i : I) :
    addPosetOrderIsoBoundedSupportProd p i = OrderDual.toDual (p.toPFun i) :=
  rfl

@[simp]
theorem addPosetOrderIsoBoundedSupportProd_symm_toPFun
    (g : BoundedSupportProd κ (fun _ : I ↦ (Part Y)ᵒᵈ)) (i : I) :
    (addPosetOrderIsoBoundedSupportProd.symm g).toPFun i = OrderDual.ofDual (g i) :=
  rfl

/-- Canonical order isomorphism identifying `AddPoset ℵ₀ I Y` with the finite-support product
`FinSupportProd (fun _ : I ↦ (Part Y)ᵒᵈ)`. -/
def addPosetAleph0OrderIsoFinSupportProd :
    AddPoset ℵ₀ I Y ≃o FinSupportProd (fun _ : I ↦ (Part Y)ᵒᵈ) :=
  addPosetOrderIsoBoundedSupportProd

@[simp]
theorem addPosetAleph0OrderIsoFinSupportProd_apply (p : AddPoset ℵ₀ I Y) (i : I) :
    addPosetAleph0OrderIsoFinSupportProd p i = OrderDual.toDual (p.toPFun i) :=
  rfl

@[simp]
theorem addPosetAleph0OrderIsoFinSupportProd_symm_toPFun
    (g : FinSupportProd (fun _ : I ↦ (Part Y)ᵒᵈ)) (i : I) :
    (addPosetAleph0OrderIsoFinSupportProd.symm g).toPFun i = OrderDual.ofDual (g i) :=
  rfl

/-- **Cohen Knaster Theorem**: for any index type `I` (of arbitrary cardinality) and any countable
type `Y`, `AddPoset ℵ₀ I Y` satisfies the Knaster property (`Forcing.IsKnaster`), inherited across
`addPosetAleph0OrderIsoFinSupportProd` from `instIsKnasterFinSupportProd`. -/
instance instIsKnasterAddPosetAleph0 [Countable Y] : IsKnaster (AddPoset ℵ₀ I Y) := by
  have : Countable (Part Y)ᵒᵈ :=
    (OrderDual.ofDual.trans Part.equivOption).injective.countable
  exact (isKnaster_iff_of_compat_iff_of_dense addPosetAleph0OrderIsoFinSupportProd
    (fun {p₁ p₂} ↦ ⟨fun ⟨r, hr₁, hr₂⟩ ↦ ⟨addPosetAleph0OrderIsoFinSupportProd.symm r,
        addPosetAleph0OrderIsoFinSupportProd.symm_apply_le.mpr hr₁,
        addPosetAleph0OrderIsoFinSupportProd.symm_apply_le.mpr hr₂⟩,
      fun ⟨r, hr₁, hr₂⟩ ↦ ⟨addPosetAleph0OrderIsoFinSupportProd r,
        addPosetAleph0OrderIsoFinSupportProd.monotone hr₁,
        addPosetAleph0OrderIsoFinSupportProd.monotone hr₂⟩⟩)
    fun g ↦ ⟨addPosetAleph0OrderIsoFinSupportProd.symm g,
      (addPosetAleph0OrderIsoFinSupportProd.apply_symm_apply g).le⟩).mp inferInstance

/-- **Cohen Countable Chain Condition**: for any index type `I` (of arbitrary cardinality) and any
countable type `Y`, `AddPoset ℵ₀ I Y` satisfies the countable chain condition (`Forcing.HasCCC`). -/
instance instHasCCCAddPosetAleph0 [Countable Y] : HasCCC (AddPoset ℵ₀ I Y) :=
  inferInstance

/-- Uncountable pairwise-compatible subset extraction in `AddPoset ℵ₀ I Y` for countable `Y`. -/
theorem exists_uncountable_pairwise_compat_addPoset_aleph0 [Countable Y]
    {S : Set (AddPoset ℵ₀ I Y)} (hS : ¬ S.Countable) :
    ∃ T ⊆ S, ¬ T.Countable ∧ T.Pairwise Compat :=
  IsKnaster.exists_uncountable_pairwise_compat hS

/-- Every forcing antichain in `AddPoset ℵ₀ I Y` (`[Countable Y]`) is countable. -/
theorem countable_of_isAntichain_compat_addPoset_aleph0 [Countable Y]
    {A : Set (AddPoset ℵ₀ I Y)} (hA : IsAntichain Compat A) : A.Countable :=
  HasCCC.countable hA

end ChainCondition

/-! ### Adjoining `I`-many distinct Cohen reals in `CohenPoset I` -/

section CohenReals

variable {I : Type u}

/-- Totality dense open subset `D_{i, n} = {p : CohenPoset I | (i, n) ∈ p.Dom}` ensuring that the
`i`-th generic Cohen real is defined at `n : ℕ`. -/
def cohenTotalitySet (i : I) (n : ℕ) : Set (CohenPoset I) :=
  {p | (i, n) ∈ p.toPFun.Dom}

theorem cohenTotalitySet_def (i : I) (n : ℕ) :
    cohenTotalitySet i n = {p : CohenPoset I | (i, n) ∈ p.toPFun.Dom} :=
  rfl

@[simp, grind =]
theorem mem_cohenTotalitySet_iff {i : I} {n : ℕ} {p : CohenPoset I} :
    p ∈ cohenTotalitySet i n ↔ (i, n) ∈ p.toPFun.Dom :=
  Iff.rfl

/-- For every `(i, n) : I × ℕ`, `cohenTotalitySet i n` is a lower (open) set in `CohenPoset I`. -/
theorem isLowerSet_cohenTotalitySet (i : I) (n : ℕ) :
    IsLowerSet (cohenTotalitySet i n) :=
  fun _ _ hqp hp ↦ AddPoset.dom_subset_of_le hqp hp

/-- For every `(i, n) : I × ℕ`, `cohenTotalitySet i n` is dense in `CohenPoset I`. -/
theorem isDense_cohenTotalitySet (i : I) (n : ℕ) :
    IsDense (cohenTotalitySet i n) := by
  rw [isDense_iff]
  intro p
  by_cases h : (i, n) ∈ p.toPFun.Dom
  · exact ⟨p, le_rfl, h⟩
  · exact ⟨p.extend le_rfl (i, n) false, p.extend_le le_rfl (i, n) false,
      p.mem_dom_extend_self le_rfl (i, n) false⟩

/-- Separation subset `S_{i, j} ⊆ CohenPoset I` forcing the `i`-th and `j`-th Cohen reals to
disagree at some `n : ℕ`. -/
def cohenSepSet (i j : I) : Set (CohenPoset I) :=
  {p | ∃ n : ℕ, ∃ hi : (i, n) ∈ p.toPFun.Dom, ∃ hj : (j, n) ∈ p.toPFun.Dom,
    p.toPFun.fn (i, n) hi ≠ p.toPFun.fn (j, n) hj}

theorem cohenSepSet_def (i j : I) :
    cohenSepSet i j =
      {p : CohenPoset I | ∃ n : ℕ, ∃ hi : (i, n) ∈ p.toPFun.Dom, ∃ hj : (j, n) ∈ p.toPFun.Dom,
        p.toPFun.fn (i, n) hi ≠ p.toPFun.fn (j, n) hj} :=
  rfl

@[simp, grind =]
theorem mem_cohenSepSet_iff {i j : I} {p : CohenPoset I} :
    p ∈ cohenSepSet i j ↔
      ∃ n : ℕ, ∃ hi : (i, n) ∈ p.toPFun.Dom, ∃ hj : (j, n) ∈ p.toPFun.Dom,
        p.toPFun.fn (i, n) hi ≠ p.toPFun.fn (j, n) hj :=
  Iff.rfl

/-- For any `i, j : I`, `cohenSepSet i j` is a lower (open) set in `CohenPoset I`. -/
theorem isLowerSet_cohenSepSet (i j : I) :
    IsLowerSet (cohenSepSet i j) := by
  rintro p q hqp ⟨n, hi, hj, hne⟩
  have hi' : (i, n) ∈ q.toPFun.Dom := AddPoset.dom_subset_of_le hqp hi
  have hj' : (j, n) ∈ q.toPFun.Dom := AddPoset.dom_subset_of_le hqp hj
  refine ⟨n, hi', hj', ?_⟩
  rw [AddPoset.fn_eq_of_le hqp hi hi', AddPoset.fn_eq_of_le hqp hj hj']
  exact hne

/-- Whenever `i ≠ j` in `I`, the separation set `cohenSepSet i j` is dense in `CohenPoset I`. -/
theorem isDense_cohenSepSet {i j : I} (hij : i ≠ j) :
    IsDense (cohenSepSet i j) := by
  rw [isDense_iff]
  intro p
  have hfin : p.toPFun.Dom.Finite := Cardinal.mk_set_lt_aleph0_iff.mp p.card_dom_lt
  have hB_lt : #(Prod.snd '' p.toPFun.Dom) < #(ℕ) :=
    (Cardinal.mk_set_lt_aleph0_iff.mpr (hfin.image Prod.snd)).trans_eq
      (Cardinal.mk_denumerable ℕ).symm
  obtain ⟨n, hn⟩ := Cardinal.compl_nonempty_of_mk_lt_mk hB_lt
  have hi_not : (i, n) ∉ p.toPFun.Dom := fun h ↦ hn ⟨(i, n), h, rfl⟩
  let p₁ : CohenPoset I := p.extend le_rfl (i, n) false
  have hj_not : (j, n) ∉ p₁.toPFun.Dom := by
    rw [AddPoset.dom_extend]
    rintro (heq | hmem)
    · exact hij (Prod.mk.inj heq).1.symm
    · exact hn ⟨(j, n), hmem, rfl⟩
  let q : CohenPoset I := p₁.extend le_rfl (j, n) true
  have hi_p₁ : (i, n) ∈ p₁.toPFun.Dom := p.mem_dom_extend_self le_rfl (i, n) false
  have hi_q : (i, n) ∈ q.toPFun.Dom :=
    AddPoset.dom_subset_of_le (p₁.extend_le le_rfl (j, n) true) hi_p₁
  have hj_q : (j, n) ∈ q.toPFun.Dom := p₁.mem_dom_extend_self le_rfl (j, n) true
  refine ⟨q, (p₁.extend_le le_rfl (j, n) true).trans (p.extend_le le_rfl (i, n) false),
    n, hi_q, hj_q, ?_⟩
  have hqi : q.toPFun.fn (i, n) hi_q = false :=
    (p₁.fn_extend_of_mem le_rfl (j, n) true hi_p₁ hi_q).trans
      (p.fn_extend_self le_rfl hi_not false hi_p₁)
  have hqj : q.toPFun.fn (j, n) hj_q = true :=
    p₁.fn_extend_self le_rfl hj_not true hj_q
  rw [hqi, hqj]
  exact Bool.false_ne_true

/-- Canonical `I`-indexed family of generic Cohen reals `I → ℕ → Bool` induced by an order filter
`G : Order.PFilter (CohenPoset I)` meeting every totality set `cohenTotalitySet i n`. -/
noncomputable def cohenReal (G : Order.PFilter (CohenPoset I))
    (htot : ∀ (i : I) (n : ℕ), (cohenTotalitySet i n ∩ (G : Set (CohenPoset I))).Nonempty)
    (i : I) (n : ℕ) : Bool :=
  let p := Classical.choose (htot i n)
  p.toPFun.fn (i, n) (Classical.choose_spec (htot i n)).1

theorem cohenReal_def (G : Order.PFilter (CohenPoset I))
    (htot : ∀ (i : I) (n : ℕ), (cohenTotalitySet i n ∩ (G : Set (CohenPoset I))).Nonempty)
    (i : I) (n : ℕ) :
    cohenReal G htot i n =
      (Classical.choose (htot i n)).toPFun.fn (i, n) (Classical.choose_spec (htot i n)).1 :=
  rfl

/-- `cohenReal G htot i n` agrees with `p.toPFun.fn (i, n) hp` for every condition `p ∈ G` having
`(i, n)` in its domain. -/
theorem cohenReal_eq_fn (G : Order.PFilter (CohenPoset I))
    (htot : ∀ (i : I) (n : ℕ), (cohenTotalitySet i n ∩ (G : Set (CohenPoset I))).Nonempty)
    {p : CohenPoset I} (hpG : p ∈ G) {i : I} {n : ℕ} (hp : (i, n) ∈ p.toPFun.Dom) :
    cohenReal G htot i n = p.toPFun.fn (i, n) hp := by
  let p₀ := Classical.choose (htot i n)
  have hp₀ : p₀ ∈ cohenTotalitySet i n ∧ p₀ ∈ (G : Set (CohenPoset I)) :=
    Classical.choose_spec (htot i n)
  exact fn_eq_of_compat (G.compat hp₀.2 hpG) (i, n) hp₀.1 hp

/-- When `G : Order.PFilter (CohenPoset I)` meets every `cohenTotalitySet i n` and every
`cohenSepSet i j` (`i ≠ j`), the induced map `cohenReal G htot : I → (ℕ → Bool)` is injective. -/
theorem cohenReal_injective (G : Order.PFilter (CohenPoset I))
    (htot : ∀ (i : I) (n : ℕ), (cohenTotalitySet i n ∩ (G : Set (CohenPoset I))).Nonempty)
    (hsep : ∀ ⦃i j : I⦄, i ≠ j → (cohenSepSet i j ∩ (G : Set (CohenPoset I))).Nonempty) :
    Function.Injective (cohenReal G htot) := by
  intro i j heq
  by_contra hij
  obtain ⟨p, ⟨n, hi, hj, hne⟩, hpG⟩ := hsep hij
  have hci := cohenReal_eq_fn G htot hpG hi
  have hcj := cohenReal_eq_fn G htot hpG hj
  exact hne (hci.symm.trans ((congrFun heq n).trans hcj))

end CohenReals

/-! ### Countable Lévy collapse `LevyCollapse X = Add(ℵ₀, ℕ, X)` -/

section LevyCollapse

variable {X : Type u}

/-- Domain totality subset `D_n = {p : LevyCollapse X | n ∈ p.Dom}` ensuring that the generic
collapse map is defined at `n : ℕ`. -/
def levyDomSet (n : ℕ) : Set (LevyCollapse X) :=
  {p | n ∈ p.toPFun.Dom}

theorem levyDomSet_def (n : ℕ) :
    levyDomSet (X := X) n = {p : LevyCollapse X | n ∈ p.toPFun.Dom} :=
  rfl

@[simp, grind =]
theorem mem_levyDomSet_iff {n : ℕ} {p : LevyCollapse X} :
    p ∈ levyDomSet n ↔ n ∈ p.toPFun.Dom :=
  Iff.rfl

/-- For every `n : ℕ`, `levyDomSet n` is a lower (open) set in `LevyCollapse X`. -/
theorem isLowerSet_levyDomSet (n : ℕ) :
    IsLowerSet (levyDomSet (X := X) n) :=
  fun _ _ hqp hp ↦ AddPoset.dom_subset_of_le hqp hp

/-- When `X` is nonempty, `levyDomSet n` is dense in `LevyCollapse X` for every `n : ℕ`. -/
theorem isDense_levyDomSet [Nonempty X] (n : ℕ) :
    IsDense (levyDomSet (X := X) n) := by
  rw [isDense_iff]
  obtain ⟨x₀⟩ := ‹Nonempty X›
  intro p
  by_cases hn : n ∈ p.toPFun.Dom
  · exact ⟨p, le_rfl, hn⟩
  · exact ⟨p.extend le_rfl n x₀, p.extend_le le_rfl n x₀,
      p.mem_dom_extend_self le_rfl n x₀⟩

/-- Surjectivity subset `E_x = {p : LevyCollapse X | ∃ n ∈ p.Dom, p(n) = x}` ensuring that `x : X`
lies in the range of the generic collapse map. -/
def levyRangeSet (x : X) : Set (LevyCollapse X) :=
  {p | ∃ n : ℕ, ∃ hn : n ∈ p.toPFun.Dom, p.toPFun.fn n hn = x}

theorem levyRangeSet_def (x : X) :
    levyRangeSet x =
      {p : LevyCollapse X | ∃ n : ℕ, ∃ hn : n ∈ p.toPFun.Dom, p.toPFun.fn n hn = x} :=
  rfl

@[simp, grind =]
theorem mem_levyRangeSet_iff {x : X} {p : LevyCollapse X} :
    p ∈ levyRangeSet x ↔ ∃ n : ℕ, ∃ hn : n ∈ p.toPFun.Dom, p.toPFun.fn n hn = x :=
  Iff.rfl

/-- For every `x : X`, `levyRangeSet x` is a lower (open) set in `LevyCollapse X`. -/
theorem isLowerSet_levyRangeSet (x : X) :
    IsLowerSet (levyRangeSet x) := by
  rintro p q hqp ⟨n, hn, hfn⟩
  have hn' : n ∈ q.toPFun.Dom := AddPoset.dom_subset_of_le hqp hn
  exact ⟨n, hn', (AddPoset.fn_eq_of_le hqp hn hn').trans hfn⟩

/-- For every `x : X`, `levyRangeSet x` is dense in `LevyCollapse X`. -/
theorem isDense_levyRangeSet (x : X) :
    IsDense (levyRangeSet x) := by
  rw [isDense_iff]
  intro p
  have hlt : #(p.toPFun.Dom) < #(ℕ) :=
    p.card_dom_lt.trans_eq (Cardinal.mk_denumerable ℕ).symm
  obtain ⟨m, hm⟩ := Cardinal.compl_nonempty_of_mk_lt_mk hlt
  let q := p.extend le_rfl m x
  have hmq : m ∈ q.toPFun.Dom := p.mem_dom_extend_self le_rfl m x
  exact ⟨q, p.extend_le le_rfl m x, m, hmq, p.fn_extend_self le_rfl hm x hmq⟩

/-- Generic collapse map `ℕ → X` induced by an order filter `G : Order.PFilter (LevyCollapse X)`
meeting every `levyDomSet n`. -/
noncomputable def levyCollapseFun (G : Order.PFilter (LevyCollapse X))
    (hdom : ∀ n : ℕ, (levyDomSet n ∩ (G : Set (LevyCollapse X))).Nonempty) (n : ℕ) : X :=
  let p := Classical.choose (hdom n)
  p.toPFun.fn n (Classical.choose_spec (hdom n)).1

theorem levyCollapseFun_def (G : Order.PFilter (LevyCollapse X))
    (hdom : ∀ n : ℕ, (levyDomSet n ∩ (G : Set (LevyCollapse X))).Nonempty) (n : ℕ) :
    levyCollapseFun G hdom n =
      (Classical.choose (hdom n)).toPFun.fn n (Classical.choose_spec (hdom n)).1 :=
  rfl

/-- `levyCollapseFun G hdom n` agrees with `p.toPFun.fn n hn` whenever `p ∈ G` and
`n ∈ p.toPFun.Dom`. -/
theorem levyCollapseFun_eq_fn (G : Order.PFilter (LevyCollapse X))
    (hdom : ∀ n : ℕ, (levyDomSet n ∩ (G : Set (LevyCollapse X))).Nonempty)
    {p : LevyCollapse X} (hpG : p ∈ G) {n : ℕ} (hn : n ∈ p.toPFun.Dom) :
    levyCollapseFun G hdom n = p.toPFun.fn n hn := by
  let p₀ := Classical.choose (hdom n)
  have hp₀ : p₀ ∈ levyDomSet n ∧ p₀ ∈ (G : Set (LevyCollapse X)) :=
    Classical.choose_spec (hdom n)
  exact fn_eq_of_compat (G.compat hp₀.2 hpG) n hp₀.1 hn

/-- When `G : Order.PFilter (LevyCollapse X)` meets every `levyDomSet n` and every `levyRangeSet x`,
the induced function `levyCollapseFun G hdom : ℕ → X` is surjective. -/
theorem levyCollapseFun_surjective (G : Order.PFilter (LevyCollapse X))
    (hdom : ∀ n : ℕ, (levyDomSet n ∩ (G : Set (LevyCollapse X))).Nonempty)
    (hrange : ∀ x : X, (levyRangeSet x ∩ (G : Set (LevyCollapse X))).Nonempty) :
    Function.Surjective (levyCollapseFun G hdom) := by
  intro x
  obtain ⟨p, ⟨n, hn, hfn⟩, hpG⟩ := hrange x
  exact ⟨n, (levyCollapseFun_eq_fn G hdom hpG hn).trans hfn⟩

/-- Whenever `(Set.univ : Set X)` is uncountable, `LevyCollapse X` admits an uncountable forcing
antichain `A = {single 0 x | x : X}`, failing the countable chain condition. -/
theorem exists_uncountable_isAntichain_compat_levyCollapse_of_not_countable_univ
    (hX : ¬ (Set.univ : Set X).Countable) :
    ∃ A : Set (LevyCollapse X), IsAntichain Compat A ∧ ¬ A.Countable := by
  let f : X → LevyCollapse X := fun x ↦ AddPoset.single Cardinal.one_lt_aleph0 0 x
  have hfinj : Function.Injective f := by
    intro x₁ x₂ heq
    have hmem : x₁ ∈ (f x₂).toPFun 0 := by
      rw [← heq]
      exact (AddPoset.mem_single_toPFun_iff Cardinal.one_lt_aleph0 0 x₁ 0 x₁).mpr ⟨rfl, rfl⟩
    exact ((AddPoset.mem_single_toPFun_iff Cardinal.one_lt_aleph0 0 x₂ 0 x₁).mp hmem).2.symm
  refine ⟨Set.range f, ?_, fun hcnt ↦ hX ?_⟩
  · rintro _ ⟨x₁, rfl⟩ _ ⟨x₂, rfl⟩ hne hc
    have h0₁ := AddPoset.mem_dom_single_self Cardinal.one_lt_aleph0 0 x₁
    have h0₂ := AddPoset.mem_dom_single_self Cardinal.one_lt_aleph0 0 x₂
    exact hne (congrArg f (fn_eq_of_compat hc 0 h0₁ h0₂))
  · exact Set.countable_of_injective_of_countable_image hfinj.injOn (Set.image_univ.symm ▸ hcnt)

/-- Typeclass-negation form: whenever `¬ Countable X`, `LevyCollapse X` admits an uncountable
forcing antichain. -/
theorem exists_uncountable_isAntichain_compat_levyCollapse (hX : ¬ Countable X) :
    ∃ A : Set (LevyCollapse X), IsAntichain Compat A ∧ ¬ A.Countable :=
  exists_uncountable_isAntichain_compat_levyCollapse_of_not_countable_univ
    (mt Set.countable_univ_iff.mp hX)

/-- Whenever `X` is uncountable (`¬ Countable X`), the countable Lévy collapse `LevyCollapse X`
fails the countable chain condition (`¬ HasCCC (LevyCollapse X)`). -/
theorem not_hasCCC_levyCollapse (hX : ¬ Countable X) :
    ¬ HasCCC (LevyCollapse X) := by
  intro hccc
  obtain ⟨A, hA, hnc⟩ := exists_uncountable_isAntichain_compat_levyCollapse hX
  exact hnc (@HasCCC.countable (LevyCollapse X) _ hccc A hA)

/-- Whenever `X` is uncountable, `LevyCollapse X` fails the `ℵ₁`-chain condition. -/
theorem not_hasChainCondition_aleph_one_levyCollapse (hX : ¬ Countable X) :
    ¬ HasChainCondition (LevyCollapse X) (Cardinal.aleph 1) :=
  mt hasChainCondition_aleph_one_iff_hasCCC.mp (not_hasCCC_levyCollapse hX)

end LevyCollapse

/-! ### Concrete `[Nontrivial]` positive and negative witnesses -/

section Witnesses

/-- `AddPoset κ I Y` is nontrivial whenever `1 < κ` and both `I` and `Y` are nonempty. -/
theorem AddPoset.nontrivial_of_one_lt {κ : Cardinal.{u}} (hκ : 1 < κ)
    {I : Type u} {Y : Type v} [Nonempty I] [Nonempty Y] :
    Nontrivial (AddPoset κ I Y) := by
  obtain ⟨i₀⟩ := ‹Nonempty I›
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  refine ⟨AddPoset.empty (zero_lt_one.trans hκ), AddPoset.single hκ i₀ y₀, fun heq ↦ ?_⟩
  have hmem : i₀ ∈ (AddPoset.empty (zero_lt_one.trans hκ) : AddPoset κ I Y).toPFun.Dom := by
    rw [heq]
    exact AddPoset.mem_dom_single_self hκ i₀ y₀
  rw [AddPoset.dom_empty] at hmem
  exact hmem

/-- `AddPoset ℵ₀ I Y` is `[Nontrivial]` whenever `[Nonempty I]` and `[Nonempty Y]`. -/
instance AddPoset.instNontrivialAleph0 {I : Type u} {Y : Type v} [Nonempty I] [Nonempty Y] :
    Nontrivial (AddPoset ℵ₀ I Y) :=
  AddPoset.nontrivial_of_one_lt Cardinal.one_lt_aleph0

/-- Positive `[Nontrivial]` witness on `CohenPoset ℕ`: `CohenPoset ℕ` is nontrivial, separative,
splitting, Knaster, and `ccc`. -/
theorem nontrivial_cohenPoset_nat_witness :
    Nontrivial (CohenPoset ℕ) ∧ IsSeparative (CohenPoset ℕ) ∧ IsSplitting (CohenPoset ℕ) ∧
      IsKnaster (CohenPoset ℕ) ∧ HasCCC (CohenPoset ℕ) :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩

/-- Negative `[Nontrivial]` closure witness: `CohenPoset ℕ` is *not* `ω`-closed, witnessed by the
descending chain of conditions defined on `{0} ×ˢ Set.Iio m`. -/
theorem not_isOmegaClosed_cohenPoset_nat : ¬ IsOmegaClosed (CohenPoset ℕ) := by
  intro h
  let f : ℕ → CohenPoset ℕ := fun m ↦
    { toPFun := fun p ↦ ⟨p.1 = 0 ∧ p.2 < m, fun _ ↦ false⟩
      card_dom_lt := by
        have hdom : (PFun.Dom fun p : ℕ × ℕ ↦ (⟨p.1 = 0 ∧ p.2 < m, fun _ ↦ false⟩ : Part Bool)) =
            ({0} : Set ℕ) ×ˢ Set.Iio m := by
          ext ⟨i, k⟩
          simp
        rw [hdom]
        exact Cardinal.mk_set_lt_aleph0_iff.mpr
          ((Set.finite_singleton 0).prod (Set.finite_lt_nat m)) }
  have hanti : Antitone f := fun m₁ m₂ hm ↦
    AddPoset.le_iff_forall_mem.mpr fun p b hb ↦ by
      obtain ⟨⟨hp₁, hp₂⟩, rfl⟩ := Part.mem_mk_iff.mp hb
      exact ⟨⟨hp₁, lt_of_lt_of_le hp₂ hm⟩, rfl⟩
  obtain ⟨q, hq⟩ := h.exists_lowerBound_nat f hanti
  have huniv : Prod.snd '' q.toPFun.Dom = Set.univ := by
    ext k
    refine ⟨fun _ ↦ trivial, fun _ ↦ ⟨(0, k), ?_, rfl⟩⟩
    exact AddPoset.dom_subset_of_le (hq (k + 1)) ⟨rfl, Nat.lt_succ_self k⟩
  have hfin : (Prod.snd '' q.toPFun.Dom).Finite :=
    (Cardinal.mk_set_lt_aleph0_iff.mp q.card_dom_lt).image Prod.snd
  rw [huniv] at hfin
  exact Set.infinite_univ hfin

/-- Positive `[Nontrivial]` regular-closure witness: `AddPoset ℵ₁ ℕ Bool` is nontrivial,
`ℵ₁`-directed closed, and `ω`-closed. -/
theorem nontrivial_isOmegaClosed_addPoset_aleph_one :
    Nontrivial (AddPoset (Cardinal.aleph 1) ℕ Bool) ∧
      IsDirectedClosedBelow (AddPoset (Cardinal.aleph 1) ℕ Bool) (Cardinal.aleph 1) ∧
      IsOmegaClosed (AddPoset (Cardinal.aleph 1) ℕ Bool) :=
  ⟨AddPoset.nontrivial_of_one_lt
      (Cardinal.one_lt_aleph0.trans Cardinal.aleph0_lt_aleph_one),
    isDirectedClosedBelow_addPoset Cardinal.isRegular_aleph_one,
    inferInstance⟩

/-- Negative `[Nontrivial]` chain-condition witness: `LevyCollapse (Set ℕ)` is nontrivial and
fails `HasCCC` (admitting an uncountable forcing antichain). -/
theorem exists_uncountable_antichain_levyCollapse_set_nat :
    Nontrivial (LevyCollapse (Set ℕ)) ∧ ¬ HasCCC (LevyCollapse (Set ℕ)) ∧
      ∃ A : Set (LevyCollapse (Set ℕ)), IsAntichain Compat A ∧ ¬ A.Countable := by
  have hnc : ¬ Countable (Set ℕ) := fun hcnt ↦ by
    obtain ⟨e, he⟩ := exists_injective_nat (Set ℕ)
    exact Function.cantor_injective e he
  exact ⟨inferInstance, not_hasCCC_levyCollapse hnc,
    exists_uncountable_isAntichain_compat_levyCollapse hnc⟩

end Witnesses

end Forcing
