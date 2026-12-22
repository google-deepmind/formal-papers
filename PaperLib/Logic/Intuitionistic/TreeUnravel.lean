module

public import PaperLib.Logic.Intuitionistic.Kripke
public import PaperLib.Order.Extension.ForestPoset

/-!
# Tree Unraveling of Kripke Frames and Finite Forest-Poset Completeness

Tree unraveling `Order.TreeUnravel W r₀` of a preordered Kripke frame `(W, ≤)` rooted at a world
`r₀ : W` as nonempty strictly increasing finite paths starting at `r₀` ordered by list prefix
(`<+:`), together with its `PartialOrder`, `OrderBot` (`root := [r₀]`), forest-poset structure
(`Order.IsForestPoset`), finiteness whenever `W` is finite, the last-world projection
`Order.TreeUnravel.last` forming a surjective `PseudoEpimorphism` onto `Set.Ici r₀` when `W` is
a partial order, pullback forcing invariance, and the resulting Finite Forest-Poset Model Property
of intuitionistic propositional logic (`IntProvable.iff_forall_finite_forest_poset_kripkeValidOn`).

## Main declarations

- `Order.TreeUnravel`, `Order.TreeUnravel.root`, `Order.TreeUnravel.instPartialOrder`,
  `Order.TreeUnravel.instOrderBot`, `Order.TreeUnravel.isForestPoset`,
  `Order.TreeUnravel.instFinite`: rooted strict-chain tree unraveling, prefix partial order, least
  root, forest-poset property, and finiteness on finite preorders.
- `Order.TreeUnravel.last`, `Order.TreeUnravel.snoc`, `Order.TreeUnravel.lastIci`,
  `Order.TreeUnravel.lastPseudoEpimorphism`,
  `Order.TreeUnravel.lastPseudoEpimorphism_surjective`: last-element map, single-step strict
  extension, and surjective pseudo-epimorphism onto `Set.Ici r₀` for partial orders.
- `IntFormula.unravelValuation`, `IntFormula.forces_unravelValuation_iff`,
  `IntFormula.forces_unravelValuation_root_iff`, `IntFormula.KripkeValidOn.of_treeUnravel`:
  forcing transfer along tree unraveling.
- `IntProvable.exists_finite_forest_poset_kripke_countermodel_of_not_intProvable`,
  `IntProvable.iff_forall_finite_forest_poset_kripkeValidOn_univ`,
  `IntProvable.iff_forall_finite_forest_poset_kripkeValidOn`: finite forest-poset countermodels
  and finite forest-poset completeness for intuitionistic propositional logic.

## References

* Chagrov, A. & Zakharyaschev, M. (1997), Modal Logic, Oxford University Press — standard
  textbook reference for Here-and-There logic (HT/G3), Hosoi-Jankov maximality, and tree
  unraveling / finite tree-poset completeness of IPC.
* Hosoi, T. (1967), On intermediate logics I, J. Fac. Sci. Univ. Tokyo 14:293-312 & Jankov, V.
  A. (1968), The calculus of the weak law of excluded middle, Izv. Akad. Nauk SSSR — classical
  sources for maximality of HT below CPC.
* Smetanich, Ya. S. (1960), On completeness of a propositional calculus with an additional
  operation of one argument, Trudy Moskov. Mat. Obshch. 9 (note: HereThere.lean spells the name
  'Smetanov' while annotations spell 'Smetanich')
* Kripke, S. A. (1965), Semantical analysis of intuitionistic logic I, in Formal Systems and
  Recursive Functions — classical source for Kripke frame semantics and tree models of IPC.
* Takahiro Yamada, *Wright's Strict Finitistic Logic in the Classical Metatheory: The
  Propositional Case*, arXiv:2301.12070 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

universe u v

/-! ### Tree Unraveling of a Preorder as Prefix-Ordered Strict Chains -/

namespace Order

/-- Tree unraveling of a preorder `(W, ≤)` rooted at `r₀ : W`: nonempty strictly increasing lists
`l : List W` beginning with `r₀`. -/
def TreeUnravel (W : Type v) [Preorder W] (r₀ : W) : Type v :=
  {l : List W // l ≠ [] ∧ l.head? = some r₀ ∧ l.IsChain (· < ·)}

namespace TreeUnravel

section PreorderBase
variable {W : Type v} [Preorder W] {r₀ : W}

/-- Every path in `TreeUnravel W r₀` is nonempty. -/
lemma ne_nil (p : TreeUnravel W r₀) : p.val ≠ [] := p.property.1

/-- Every path in `TreeUnravel W r₀` has `r₀` as `head?`. -/
lemma head?_eq (p : TreeUnravel W r₀) : p.val.head? = some r₀ := p.property.2.1

/-- Every path in `TreeUnravel W r₀` is a strict chain under `· < ·`. -/
lemma isChain (p : TreeUnravel W r₀) : p.val.IsChain (· < ·) := p.property.2.2

/-- Extensionality for `Order.TreeUnravel W r₀`. -/
@[ext] theorem ext {p q : TreeUnravel W r₀} (h : p.val = q.val) : p = q := Subtype.ext h

/-- The root singleton path `[r₀]` in `Order.TreeUnravel W r₀`. -/
def root : TreeUnravel W r₀ :=
  ⟨[r₀], List.cons_ne_nil _ _, rfl, List.isChain_singleton _⟩

/-- Definitional unfolding of `Order.TreeUnravel.root`. -/
lemma root_def : (root : TreeUnravel W r₀) =
    ⟨[r₀], List.cons_ne_nil _ _, rfl, List.isChain_singleton _⟩ := rfl

/-- Underlying list of `Order.TreeUnravel.root` is `[r₀]`. -/
@[simp, grind =] lemma val_root : (root : TreeUnravel W r₀).val = [r₀] := rfl

/-- Prefix partial order `p ≤ q ↔ p.1 <+: q.1` on `Order.TreeUnravel W r₀`. -/
instance instPartialOrder : PartialOrder (TreeUnravel W r₀) where
  le p q := p.val <+: q.val
  le_refl p := List.prefix_rfl
  le_trans _ _ _ h₁ h₂ := h₁.trans h₂
  le_antisymm _ _ h₁ h₂ := ext (h₁.eq_of_length (h₁.length_le.antisymm h₂.length_le))

/-- Order comparison on `Order.TreeUnravel W r₀` coincides with list prefix `<+:`. -/
@[simp, grind =] lemma le_iff {p q : TreeUnravel W r₀} : p ≤ q ↔ p.val <+: q.val := Iff.rfl

/-- `Order.TreeUnravel.root` is the least element of `Order.TreeUnravel W r₀`. -/
instance instOrderBot : OrderBot (TreeUnravel W r₀) where
  bot := root
  bot_le p := by
    rcases List.exists_cons_of_ne_nil p.ne_nil with ⟨a, t, ht⟩
    have hhead := p.head?_eq
    rw [ht, List.head?_cons] at hhead
    cases hhead
    exact ⟨t, by simp [val_root, ht]⟩

/-- The bottom element `⊥` of `Order.TreeUnravel W r₀` equals `root`. -/
@[simp] lemma bot_eq_root : (⊥ : TreeUnravel W r₀) = root := rfl

/-- Every path in `Order.TreeUnravel W r₀` has `root ≤ p`. -/
theorem root_le (p : TreeUnravel W r₀) : root ≤ p := bot_le

/-- `Order.TreeUnravel W r₀` is a forest poset: two prefixes of a common path are comparable. -/
theorem isForestPoset : IsForestPoset (TreeUnravel W r₀) := by
  intro x x' y ⟨tx, htx⟩ ⟨tx', htx'⟩
  rcases List.append_eq_append_iff.mp (htx.trans htx'.symm) with ⟨c, h, _⟩ | ⟨c, h, _⟩
  · exact Or.inl ⟨c, h.symm⟩
  · exact Or.inr ⟨c, h.symm⟩

/-- Every path `p : Order.TreeUnravel W r₀` is duplicate-free (`p.1.Nodup`). -/
theorem nodup (p : TreeUnravel W r₀) : p.val.Nodup :=
  (List.isChain_iff_pairwise.mp p.isChain).imp (fun {_ _} ↦ ne_of_lt)

/-- Whenever `W` is finite, `Order.TreeUnravel W r₀` is finite. -/
instance instFinite [Finite W] : Finite (TreeUnravel W r₀) := by
  classical
  have := Fintype.ofFinite W
  let f : TreeUnravel W r₀ → Fin (Fintype.card W + 1) × (Fin (Fintype.card W + 1) → W) :=
    fun p ↦ (⟨p.val.length, Nat.lt_succ_of_le p.nodup.length_le_card⟩,
      fun i ↦ if h : i.val < p.val.length then p.val[i.val] else r₀)
  refine Finite.of_injective f fun p q hpq ↦ ext ?_
  have hlen : p.val.length = q.val.length := congrArg (fun x ↦ x.1.val) hpq
  refine List.ext_getElem hlen fun i hi₁ hi₂ ↦ ?_
  have hfn := congrFun (congrArg Prod.snd hpq) ⟨i, hi₁.trans_le (p.nodup.length_le_card.trans
    (Nat.le_succ _))⟩
  simpa [f, hi₁, hi₂] using hfn

/-- Last world visited by a path `p : Order.TreeUnravel W r₀`. -/
def last (p : TreeUnravel W r₀) : W := p.val.getLast p.ne_nil

/-- Definitional unfolding of `Order.TreeUnravel.last`. -/
lemma last_def (p : TreeUnravel W r₀) : p.last = p.val.getLast p.ne_nil := rfl

/-- The last world of `Order.TreeUnravel.root` is `r₀`. -/
@[simp, grind =] lemma last_root : (root : TreeUnravel W r₀).last = r₀ := rfl

/-- Append a strictly greater world `u` (`p.last < u`) to a path `p : Order.TreeUnravel W r₀`. -/
def snoc (p : TreeUnravel W r₀) {u : W} (hpu : p.last < u) : TreeUnravel W r₀ :=
  ⟨p.val ++ [u], List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _),
    by simp [p.head?_eq],
    p.isChain.append (List.isChain_singleton u) fun x hx y hy ↦ by
      rw [List.getLast?_eq_some_getLast p.ne_nil, Option.mem_some_iff] at hx
      rw [List.head?_cons, Option.mem_some_iff] at hy
      subst hx; subst hy
      exact hpu⟩

/-- Underlying list of `p.snoc hpu` is `p.1 ++ [u]`. -/
@[simp, grind =] lemma val_snoc (p : TreeUnravel W r₀) {u : W} (hpu : p.last < u) :
    (p.snoc hpu).val = p.val ++ [u] := rfl

/-- Extending `p` by `snoc` yields a path `p ≤ p.snoc hpu`. -/
theorem le_snoc (p : TreeUnravel W r₀) {u : W} (hpu : p.last < u) : p ≤ p.snoc hpu :=
  List.prefix_append p.val [u]

/-- The last world of `p.snoc hpu` is `u`. -/
@[simp, grind =] theorem last_snoc (p : TreeUnravel W r₀) {u : W} (hpu : p.last < u) :
    (p.snoc hpu).last = u := by
  simp [last_def, val_snoc]

private lemma head_le_getLast_of_isChain {a : W} {t : List W}
    (hc : (a :: t).IsChain (· < ·)) : a ≤ (a :: t).getLast (List.cons_ne_nil _ _) := by
  induction t generalizing a with
  | nil => exact le_rfl
  | cons b t' ih =>
    rw [List.isChain_cons_cons] at hc
    rw [List.getLast_cons_cons]
    exact hc.1.le.trans (ih hc.2)

/-- `Order.TreeUnravel.last` is monotone with respect to prefix order. -/
theorem last_mono : Monotone (last (W := W) (r₀ := r₀)) := by
  intro p q ⟨t, ht⟩
  cases t with
  | nil =>
    have hpq : p = q := ext (by simpa using ht)
    subst hpq
    exact le_rfl
  | cons b t' =>
    have hch : (p.val ++ b :: t').IsChain (· < ·) := ht ▸ q.isChain
    have hlast_b : p.last < b :=
      hch.rel_getLast_head_of_append p.ne_nil (List.cons_ne_nil _ _)
    have hbt : (b :: t').IsChain (· < ·) := hch.right_of_append
    have hb_last : b ≤ (b :: t').getLast (List.cons_ne_nil _ _) :=
      head_le_getLast_of_isChain hbt
    have hq_last : q.last = (b :: t').getLast (List.cons_ne_nil _ _) := by
      simp [last_def, ← ht, List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)]
    exact hlast_b.le.trans (hq_last ▸ hb_last)

/-- Every path in `Order.TreeUnravel W r₀` ends at a world `r₀ ≤ p.last`. -/
theorem root_le_last (p : TreeUnravel W r₀) : r₀ ≤ p.last :=
  calc r₀ = (root : TreeUnravel W r₀).last := last_root.symm
    _ ≤ p.last := last_mono (root_le p)

/-- Last-world projection valued in the principal upset `Set.Ici r₀`. -/
def lastIci (p : TreeUnravel W r₀) : Set.Ici r₀ := ⟨p.last, p.root_le_last⟩

/-- Underlying element of `p.lastIci` is `p.last`. -/
@[simp, grind =] lemma coe_lastIci (p : TreeUnravel W r₀) :
    (p.lastIci : W) = p.last := rfl

end PreorderBase

section PartialOrderBase
variable {W : Type v} [PartialOrder W]

/-- For a partial order `W`, `Order.TreeUnravel.lastIci` is a `PseudoEpimorphism` ($p$-morphism)
from `Order.TreeUnravel W r₀` onto `Set.Ici r₀`. -/
def lastPseudoEpimorphism (r₀ : W) : PseudoEpimorphism (TreeUnravel W r₀) (Set.Ici r₀) where
  toOrderHom := ⟨lastIci, fun _ _ h ↦ last_mono h⟩
  exists_map_eq_of_map_le' p u hle := by
    rcases eq_or_lt_of_le hle with heq | hlt
    · exact ⟨p, le_rfl, heq⟩
    · exact ⟨p.snoc hlt, p.le_snoc hlt, Subtype.ext (last_snoc p hlt)⟩

/-- Pointwise evaluation of `Order.TreeUnravel.lastPseudoEpimorphism r₀`. -/
@[simp, grind =] lemma lastPseudoEpimorphism_apply (r₀ : W) (p : TreeUnravel W r₀) :
    lastPseudoEpimorphism r₀ p = p.lastIci := rfl

/-- `Order.TreeUnravel.lastPseudoEpimorphism r₀ : TreeUnravel W r₀ → Set.Ici r₀` is
surjective. -/
theorem lastPseudoEpimorphism_surjective (r₀ : W) :
    Function.Surjective (lastPseudoEpimorphism r₀) := fun u ↦ by
  obtain ⟨q, _, hq⟩ := exists_map_eq_of_map_le (lastPseudoEpimorphism r₀)
    (show lastPseudoEpimorphism r₀ root ≤ u from u.property)
  exact ⟨q, hq⟩

end PartialOrderBase

end TreeUnravel

end Order

/-! ### Forcing Transfer and Finite Forest-Poset Completeness of $\mathrm{IPC}$ -/

namespace IntFormula

section TreeUnravelForcing
variable {P : Type u} {W : Type v} [Preorder W]

/-- Pullback of a persistent valuation `V : P → UpperSet W` along `Order.TreeUnravel.last`. -/
def unravelValuation (V : P → UpperSet W) (r₀ : W) (p : P) :
    UpperSet (Order.TreeUnravel W r₀) :=
  UpperSet.comap ⟨Order.TreeUnravel.last, fun _ _ h ↦ Order.TreeUnravel.last_mono h⟩ (V p)

/-- Membership in `IntFormula.unravelValuation V r₀ p` is `q.last ∈ V p`. -/
@[simp, grind =] lemma mem_unravelValuation_iff (V : P → UpperSet W) (r₀ : W) (p : P)
    (q : Order.TreeUnravel W r₀) :
    q ∈ unravelValuation V r₀ p ↔ q.last ∈ V p := Iff.rfl

end TreeUnravelForcing

section TreeUnravelPartialOrder
variable {P : Type u} {W : Type v} [PartialOrder W]

/-- Kripke forcing transfer along tree unraveling: for any partial order `W`, world `r₀ : W`,
path `q : Order.TreeUnravel W r₀`, and formula `φ`, `q` forces `φ` under `unravelValuation V r₀`
if and only if `q.last` forces `φ` under `V`. -/
@[simp, grind =] theorem forces_unravelValuation_iff (V : P → UpperSet W) (r₀ : W)
    (q : Order.TreeUnravel W r₀) (φ : IntFormula P) :
    Forces (unravelValuation V r₀) q φ ↔ Forces V q.last φ := by
  rw [← Order.TreeUnravel.coe_lastIci q, ← forces_subtype_Ici_iff V r₀ q.lastIci φ,
    ← Order.TreeUnravel.lastPseudoEpimorphism_apply r₀ q,
    ← forces_comap_iff (Order.TreeUnravel.lastPseudoEpimorphism r₀)
      (fun p ↦ UpperSet.comap ⟨Subtype.val, Subtype.val_monotone _⟩ (V p)) q φ]
  rfl

/-- At the root `[r₀]` of `Order.TreeUnravel W r₀`, forcing under `unravelValuation V r₀`
coincides with forcing at `r₀` in `W`. -/
theorem forces_unravelValuation_root_iff (V : P → UpperSet W) (r₀ : W) (φ : IntFormula P) :
    Forces (unravelValuation V r₀) Order.TreeUnravel.root φ ↔ Forces V r₀ φ := by
  rw [forces_unravelValuation_iff, Order.TreeUnravel.last_root]

/-- If `φ` is Kripke-valid on `Order.TreeUnravel W r₀` for every `r₀ : W`, then `φ` is Kripke-valid
on `W` (proved via `PseudoEpimorphism.subtypeIci` and `Order.TreeUnravel.lastPseudoEpimorphism`). -/
theorem KripkeValidOn.of_treeUnravel {φ : IntFormula P}
    (h : ∀ r₀ : W, KripkeValidOn (Order.TreeUnravel W r₀) φ) : KripkeValidOn W φ := by
  intro V r₀
  have hici : KripkeValidOn (Set.Ici r₀) φ :=
    KripkeValidOn.of_surjective_pseudoEpimorphism
      (Order.TreeUnravel.lastPseudoEpimorphism r₀)
      (Order.TreeUnravel.lastPseudoEpimorphism_surjective r₀) (h r₀)
  exact (forces_subtype_Ici_iff V r₀ ⟨r₀, le_rfl⟩ φ).mp
    (hici (fun p ↦ UpperSet.comap ⟨Subtype.val, Subtype.val_monotone _⟩ (V p)) ⟨r₀, le_rfl⟩)

end TreeUnravelPartialOrder

end IntFormula

namespace IntProvable

section ForestFMP
variable {P : Type u} {φ : IntFormula P}

/-- Finite forest-poset countermodel existence: every intuitionistically unprovable formula `φ`
(`∅ ⊬_IPC φ`) is refuted at the root of a finite rooted forest poset `W : Type`. -/
theorem exists_finite_forest_poset_kripke_countermodel_of_not_intProvable
    (hnot : ¬ IntProvable (∅ : Set (IntFormula P)) φ) :
    ∃ (W : Type) (_ : PartialOrder W) (_ : OrderBot W) (_ : Finite W),
      Order.IsForestPoset W ∧ ∃ V : P → UpperSet W, ¬ IntFormula.Forces V (⊥ : W) φ := by
  obtain ⟨W, _, _, V, r₀, hnw⟩ := exists_finite_kripke_countermodel_of_not_intProvable hnot
  refine ⟨Order.TreeUnravel W r₀, inferInstance, inferInstance, inferInstance,
    Order.TreeUnravel.isForestPoset, IntFormula.unravelValuation V r₀, ?_⟩
  simpa [IntFormula.forces_unravelValuation_root_iff] using hnw

/-- Universe-polymorphic finite forest-poset completeness across `Type v`: `∅ ⊢_IPC φ` holds if
and only if `φ` is Kripke-valid on every finite forest partial order `W : Type v`. -/
theorem iff_forall_finite_forest_poset_kripkeValidOn_univ :
    IntProvable (∅ : Set (IntFormula P)) φ ↔
      ∀ (W : Type v) [PartialOrder W] [Finite W],
        Order.IsForestPoset W → IntFormula.KripkeValidOn W φ := by
  refine ⟨fun h _ _ _ _ ↦ h.kripkeValidOn, fun hall ↦ ?_⟩
  by_contra hnot
  obtain ⟨T, _, _, _, hfor, V, hnw⟩ :=
    exists_finite_forest_poset_kripke_countermodel_of_not_intProvable hnot
  let e : ULift.{v, 0} T ≃o T := { toEquiv := Equiv.ulift, map_rel_iff' := Iff.rfl }
  have hfor' : Order.IsForestPoset (ULift.{v, 0} T) := e.isForestPoset_iff.mpr hfor
  exact hnw (IntFormula.KripkeValidOn.of_surjective_pseudoEpimorphism e e.surjective
    (@hall (ULift.{v, 0} T) _ _ hfor') V (⊥ : T))

/-- Finite forest-poset completeness (`Type 0` formulation): `∅ ⊢_IPC φ` holds if and only if
`φ` is Kripke-valid on every finite forest partial order `W : Type`. -/
theorem iff_forall_finite_forest_poset_kripkeValidOn :
    IntProvable (∅ : Set (IntFormula P)) φ ↔
      ∀ (W : Type) [PartialOrder W] [Finite W],
        Order.IsForestPoset W → IntFormula.KripkeValidOn W φ :=
  iff_forall_finite_forest_poset_kripkeValidOn_univ.{u, 0}

end ForestFMP

end IntProvable
