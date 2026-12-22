module

public import Mathlib.Data.Fintype.Defs
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Order.RelClasses
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.List.Nodup
import Mathlib.Order.Basic
import Mathlib.Order.Fin.Basic

/-!
# Prefix Orders on Vertex Sets

This module develops prefix orders (`PaperLib.SimpleGraph.IsPrefixOrder`) for binary strict
relations `lt : V → V → Prop` on arbitrary vertex types `V` under standard Lean axioms, modeling
partial vertex orderings in which an initial segment of vertices is linearly ordered and strictly
precedes all remaining unordered vertices.

Such prefix orders underpin incremental greedy elimination algorithms for graph degeneracy,
generalized coloring numbers, and $r$-admissibility.

## Main definitions

- `PaperLib.SimpleGraph.IsOrderedRel`: predicate asserting that a vertex precedes at least one
  vertex under `lt`.
- `PaperLib.SimpleGraph.IsUnorderedRel`: predicate asserting that a vertex has no strict successor
  under `lt`.
- `PaperLib.SimpleGraph.IsPrefixOrder`: typeclass asserting that `lt` is irreflexive and
  transitive, linearly orders its ordered vertices, and places every ordered vertex before every
  unordered vertex.
- `PaperLib.SimpleGraph.prefixListRel`: prefix order induced by a list `p : List V`.
- `PaperLib.SimpleGraph.appendUnorderedRel`: one-step extension placing an unordered vertex `u`
  immediately after all currently ordered vertices and before all remaining unordered vertices.
- `PaperLib.SimpleGraph.prefixListLinearOrder`: linear order induced by a duplicate-free list
  covering `V`.

## Main results

- `PaperLib.SimpleGraph.IsPrefixOrder.asym`, `PaperLib.SimpleGraph.IsPrefixOrder.downward_total`:
  every prefix order is asymmetric and downward total.
- `PaperLib.SimpleGraph.IsPrefixOrder.exists_isUnorderedRel_of_finite`: every finite nonempty type
  equipped with a prefix order contains at least one unordered vertex.
- `PaperLib.SimpleGraph.IsPrefixOrder.lt_of_lt_of_not_lt_of_ne`: if `lt p u`, `¬ lt v u`, and
  `u ≠ v`, then `lt p v`.
- `PaperLib.SimpleGraph.isPrefixOrder_prefixListRel`,
  `PaperLib.SimpleGraph.isPrefixOrder_appendUnorderedRel`,
  `PaperLib.SimpleGraph.prefixListRel_append_singleton`: list prefix orders and incremental
  one-vertex extensions preserve `IsPrefixOrder`.
- `PaperLib.SimpleGraph.prefixListRel_append_lt_left_iff`: extending a duplicate-free prefix `p`
  by a disjoint suffix `q` preserves the strict predecessor set of every vertex already in `p`.

## References

- H. A. Kierstead and D. Yang, *Orderings on graphs and game coloring number*, Order 20 (2003),
  255–264, `doi:10.1023/B:ORDE.0000026489.93166.cb`.
- J. Nešetřil and P. Ossona de Mendez, *Sparsity: Graphs, Structures, and Algorithms*, Algorithms
  and Combinatorics 28, Springer, 2012, `doi:10.1007/978-3-642-27875-4`, ISBN 978-3-642-27874-7.
- Z. Dvořák, *Constant-factor approximation of the domination number in sparse graphs*, European
  Journal of Combinatorics 34 (2013), 833–840, `doi:10.1016/j.ejc.2012.12.004`.
* Michael Breen-McKay, Brian Lavallee, Blair D. Sullivan, *Hardness of the Generalized Coloring
  Numbers*, arXiv:2112.10562 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.SimpleGraph

/-! ### Ordered and unordered vertices -/

section OrderedPredicates

variable {V : Type*}

/-- A vertex `a : V` is ordered with respect to `lt : V → V → Prop` if it strictly precedes at
least one vertex `b : V`. -/
def IsOrderedRel (lt : V → V → Prop) (a : V) : Prop :=
  ∃ b, lt a b

/-- Characterization of `IsOrderedRel`. -/
theorem isOrderedRel_iff {lt : V → V → Prop} {a : V} :
    IsOrderedRel lt a ↔ ∃ b, lt a b :=
  Iff.rfl

instance instDecidablePredIsOrderedRel (lt : V → V → Prop) [Fintype V] [DecidableRel lt] :
    DecidablePred (IsOrderedRel lt) :=
  fun a ↦ decidable_of_iff (∃ b : V, lt a b) isOrderedRel_iff.symm

/-- A vertex `a : V` is unordered with respect to `lt : V → V → Prop` if it is not ordered with
respect to `lt`. -/
def IsUnorderedRel (lt : V → V → Prop) (a : V) : Prop :=
  ¬ IsOrderedRel lt a

/-- A vertex is unordered under `lt` if and only if it strictly precedes no vertex. -/
theorem isUnorderedRel_iff {lt : V → V → Prop} {a : V} :
    IsUnorderedRel lt a ↔ ∀ b, ¬ lt a b := by
  simp [IsUnorderedRel, IsOrderedRel]

/-- Equivalence between `IsUnorderedRel lt a` and `¬ IsOrderedRel lt a`. -/
theorem isUnorderedRel_iff_not_isOrderedRel {lt : V → V → Prop} {a : V} :
    IsUnorderedRel lt a ↔ ¬ IsOrderedRel lt a :=
  Iff.rfl

instance instDecidablePredIsUnorderedRel (lt : V → V → Prop) [DecidablePred (IsOrderedRel lt)] :
    DecidablePred (IsUnorderedRel lt) :=
  fun a ↦ decidable_of_iff (¬ IsOrderedRel lt a) isUnorderedRel_iff_not_isOrderedRel.symm

/-- Pulling back a relation along an equivalence `e : W ≃ V` preserves `IsOrderedRel`. -/
theorem isOrderedRel_comap_iff {W : Type*} (e : W ≃ V) (lt : V → V → Prop) (a : W) :
    IsOrderedRel (fun x y ↦ lt (e x) (e y)) a ↔ IsOrderedRel lt (e a) := by
  simp [IsOrderedRel, e.exists_congr_left]

/-- Pulling back a relation along an equivalence `e : W ≃ V` preserves `IsUnorderedRel`. -/
theorem isUnorderedRel_comap_iff {W : Type*} (e : W ≃ V) (lt : V → V → Prop) (a : W) :
    IsUnorderedRel (fun x y ↦ lt (e x) (e y)) a ↔ IsUnorderedRel lt (e a) := by
  simp [isUnorderedRel_iff, e.forall_congr_left]

end OrderedPredicates

/-! ### Prefix orders -/

section PrefixOrder

/-- A binary relation `lt : V → V → Prop` is a prefix order if it is irreflexive and transitive,
linearly orders its ordered vertices, and places every ordered vertex strictly before every
unordered vertex. -/
class IsPrefixOrder {V : Type*} (lt : V → V → Prop) : Prop where
  /-- Irreflexivity: no vertex precedes itself. -/
  irrefl : ∀ a, ¬ lt a a
  /-- Transitivity of `lt`. -/
  trans : ∀ {a b c}, lt a b → lt b c → lt a c
  /-- Distinct ordered vertices are comparable. -/
  ordered_total : ∀ {a b}, IsOrderedRel lt a → IsOrderedRel lt b → a ≠ b → lt a b ∨ lt b a
  /-- Every ordered vertex strictly precedes every unordered vertex. -/
  ordered_lt_unordered : ∀ {a b}, IsOrderedRel lt a → IsUnorderedRel lt b → lt a b

/-- Characterization of `IsPrefixOrder`. -/
theorem isPrefixOrder_iff {V : Type*} {lt : V → V → Prop} :
    IsPrefixOrder lt ↔
      (∀ a, ¬ lt a a) ∧ (∀ {a b c}, lt a b → lt b c → lt a c) ∧
        (∀ {a b}, IsOrderedRel lt a → IsOrderedRel lt b → a ≠ b → lt a b ∨ lt b a) ∧
        (∀ {a b}, IsOrderedRel lt a → IsUnorderedRel lt b → lt a b) :=
  ⟨fun h ↦ ⟨h.irrefl, h.trans, h.ordered_total, h.ordered_lt_unordered⟩,
    fun ⟨hi, ht, ho, hu⟩ ↦ ⟨hi, ht, ho, hu⟩⟩

/-- Asymmetry of a prefix order: `lt a b` implies `¬ lt b a`. -/
theorem IsPrefixOrder.asym {V : Type*} {lt : V → V → Prop} [IsPrefixOrder lt] {a b : V}
    (hab : lt a b) : ¬ lt b a :=
  fun hba ↦ IsPrefixOrder.irrefl a (IsPrefixOrder.trans hab hba)

/-- Downward totality of a prefix order: distinct strict predecessors of a common vertex are
comparable. -/
theorem IsPrefixOrder.downward_total {V : Type*} {lt : V → V → Prop} [IsPrefixOrder lt]
    {a b c : V} (hac : lt a c) (hbc : lt b c) (hab : a ≠ b) : lt a b ∨ lt b a :=
  IsPrefixOrder.ordered_total ⟨c, hac⟩ ⟨c, hbc⟩ hab

/-- The strict predecessors of any unordered vertex are precisely the ordered vertices. -/
theorem IsPrefixOrder.lt_iff_isOrderedRel_of_isUnorderedRel {V : Type*} {lt : V → V → Prop}
    [IsPrefixOrder lt] {a u : V} (hu : IsUnorderedRel lt u) :
    lt a u ↔ IsOrderedRel lt a :=
  ⟨fun h ↦ ⟨u, h⟩, fun ha ↦ IsPrefixOrder.ordered_lt_unordered ha hu⟩

instance instIsPrefixOrderLT {V : Type*} [LinearOrder V] : IsPrefixOrder (V := V) (· < ·) where
  irrefl := lt_irrefl
  trans := lt_trans
  ordered_total _ _ hne := lt_or_gt_of_ne hne
  ordered_lt_unordered {a b} ha hb := by
    rcases lt_trichotomy a b with hab | rfl | hba
    · exact hab
    · exact (hb ha).elim
    · exact (hb ⟨a, hba⟩).elim

instance instIsPrefixOrderFalse {V : Type*} : IsPrefixOrder (fun _ _ : V ↦ False) where
  irrefl _ := id
  trans h _ := h.elim
  ordered_total ha := by rcases ha with ⟨_, h⟩; exact h.elim
  ordered_lt_unordered ha := by rcases ha with ⟨_, h⟩; exact h.elim

/-- Pulling back a prefix order along an equivalence `e : W ≃ V` yields a prefix order. -/
theorem IsPrefixOrder.comap {V W : Type*} {lt : V → V → Prop} [IsPrefixOrder lt] (e : W ≃ V) :
    IsPrefixOrder (fun a b ↦ lt (e a) (e b)) where
  irrefl a := IsPrefixOrder.irrefl (e a)
  trans := IsPrefixOrder.trans
  ordered_total ha hb hne :=
    IsPrefixOrder.ordered_total
      ((isOrderedRel_comap_iff e lt _).mp ha)
      ((isOrderedRel_comap_iff e lt _).mp hb)
      (e.injective.ne hne)
  ordered_lt_unordered ha hb :=
    IsPrefixOrder.ordered_lt_unordered
      ((isOrderedRel_comap_iff e lt _).mp ha)
      ((isUnorderedRel_comap_iff e lt _).mp hb)

/-- Equivalence transfer for `IsPrefixOrder`. -/
theorem isPrefixOrder_comap_iff {V W : Type*} (e : W ≃ V) (lt : V → V → Prop) :
    IsPrefixOrder (fun a b ↦ lt (e a) (e b)) ↔ IsPrefixOrder lt := by
  refine ⟨fun h ↦ ?_, fun h ↦ @IsPrefixOrder.comap V W lt h e⟩
  have hsymm := @IsPrefixOrder.comap W V (fun a b ↦ lt (e a) (e b)) h e.symm
  simpa only [Equiv.apply_symm_apply] using hsymm

/-- Every finite nonempty type equipped with a prefix order admits an unordered vertex. -/
theorem IsPrefixOrder.exists_isUnorderedRel_of_finite {V : Type*} {lt : V → V → Prop}
    [Finite V] [Nonempty V] [IsPrefixOrder lt] : ∃ u : V, IsUnorderedRel lt u := by
  classical
  cases nonempty_fintype V
  have aux : ∀ s : Finset V, s.Nonempty → ∃ u ∈ s, ∀ b ∈ s, ¬ lt u b := by
    intro s hs
    induction hs using Finset.Nonempty.cons_induction with
    | singleton a =>
      refine ⟨a, Finset.mem_singleton_self a, fun b hb ↦ ?_⟩
      rw [Finset.mem_singleton] at hb
      subst hb
      exact IsPrefixOrder.irrefl b
    | @cons a t _ _ ih =>
      obtain ⟨u, hut, humax⟩ := ih
      by_cases hua : lt u a
      · refine ⟨a, Finset.mem_cons_self a t, fun b hb ↦ ?_⟩
        rcases Finset.mem_cons.mp hb with rfl | hbt
        · exact IsPrefixOrder.irrefl b
        · exact fun hab ↦ humax b hbt (IsPrefixOrder.trans hua hab)
      · refine ⟨u, Finset.mem_cons_of_mem hut, fun b hb ↦ ?_⟩
        rcases Finset.mem_cons.mp hb with rfl | hbt
        · exact hua
        · exact humax b hbt
  obtain ⟨u, _, humax⟩ := aux Finset.univ Finset.univ_nonempty
  exact ⟨u, isUnorderedRel_iff.mpr fun b ↦ humax b (Finset.mem_univ b)⟩

/-- In a prefix order, if `lt p u`, `¬ lt v u`, and `u ≠ v`, then `lt p v`. -/
theorem IsPrefixOrder.lt_of_lt_of_not_lt_of_ne {V : Type*} {lt : V → V → Prop}
    [IsPrefixOrder lt] {p u v : V} (hpu : lt p u) (hvu : ¬ lt v u) (huv : u ≠ v) : lt p v := by
  by_cases hv : IsOrderedRel lt v
  · have hu : IsOrderedRel lt u := by
      by_contra hnu
      exact hvu (IsPrefixOrder.ordered_lt_unordered hv hnu)
    exact (IsPrefixOrder.ordered_total hu hv huv).elim
      (IsPrefixOrder.trans hpu) fun hvu_lt ↦ (hvu hvu_lt).elim
  · exact IsPrefixOrder.ordered_lt_unordered ⟨u, hpu⟩ hv

end PrefixOrder

/-! ### List-based prefix orders and incremental extension -/

section ListPrefixOrder

variable {V : Type*}

/-- Prefix order induced by a list `p : List V`: `u` precedes `v` when either `u ∈ p` and `v ∉ p`,
or both appear in `p` with an occurrence of `u` strictly before an occurrence of `v`. -/
def prefixListRel (p : List V) (u v : V) : Prop :=
  (u ∈ p ∧ v ∉ p) ∨ ∃ (iu iv : Fin p.length), iu < iv ∧ p[iu] = u ∧ p[iv] = v

/-- Logical characterization of `prefixListRel`. -/
theorem prefixListRel_iff {p : List V} {u v : V} :
    prefixListRel p u v ↔
      (u ∈ p ∧ v ∉ p) ∨ ∃ (iu iv : Fin p.length), iu < iv ∧ p[iu] = u ∧ p[iv] = v :=
  Iff.rfl

instance instDecidableRelPrefixListRel [DecidableEq V] (p : List V) :
    DecidableRel (prefixListRel p) :=
  fun _ _ ↦ decidable_of_iff _ prefixListRel_iff.symm

/-- The empty list induces the empty strict relation `fun _ _ ↦ False`. -/
@[simp]
theorem prefixListRel_nil : prefixListRel ([] : List V) = fun _ _ ↦ False := by
  ext u v
  simp [prefixListRel]

private lemma mem_left_of_prefixListRel {p : List V} {u v : V} (h : prefixListRel p u v) :
    u ∈ p := by
  rcases h with ⟨hu, _⟩ | ⟨iu, _, _, rfl, _⟩
  · exact hu
  · exact List.getElem_mem iu.isLt

/-- For any vertex `u ∉ p`, its strict predecessors under `prefixListRel p` are exactly the
elements of `p`. -/
theorem prefixListRel_lt_iff_mem_of_notMem {p : List V} {u : V} (hu : u ∉ p) (a : V) :
    prefixListRel p a u ↔ a ∈ p := by
  refine ⟨mem_left_of_prefixListRel, fun ha ↦ Or.inl ⟨ha, hu⟩⟩

/-- For any duplicate-free list `p : List V`, `prefixListRel p` is a prefix order on `V`. -/
theorem isPrefixOrder_prefixListRel {p : List V} (hp : p.Nodup) :
    IsPrefixOrder (prefixListRel p) where
  irrefl a ha := by
    rcases ha with ⟨hm, hnm⟩ | ⟨ia, ib, hlt, ha1, ha2⟩
    · exact hnm hm
    · exact (Nat.ne_of_lt hlt) (hp.getElem_inj_iff.mp (ha1.trans ha2.symm))
  trans {a b c} hab hbc := by
    rcases hab with ⟨_, hb⟩ | ⟨ia, ib, hiab, rfl, hib⟩
    · exact (hb (mem_left_of_prefixListRel hbc)).elim
    · rcases hbc with ⟨_, hc⟩ | ⟨ib', ic, hibc, hib', rfl⟩
      · exact Or.inl ⟨List.getElem_mem ia.isLt, hc⟩
      · obtain rfl : ib = ib' := Fin.ext (hp.getElem_inj_iff.mp (hib.trans hib'.symm))
        exact Or.inr ⟨ia, ic, Fin.lt_def.mpr (Nat.lt_trans hiab hibc), rfl, rfl⟩
  ordered_total {a b} ha hb hne := by
    obtain ⟨xa, hxa⟩ := ha
    obtain ⟨xb, hxb⟩ := hb
    obtain ⟨ia, hia, rfl⟩ := List.mem_iff_getElem.mp (mem_left_of_prefixListRel hxa)
    obtain ⟨ib, hib, rfl⟩ := List.mem_iff_getElem.mp (mem_left_of_prefixListRel hxb)
    have hine : (⟨ia, hia⟩ : Fin p.length) ≠ ⟨ib, hib⟩ := fun heq ↦ by
      have hv : ia = ib := congrArg Fin.val heq
      subst hv
      exact hne rfl
    exact (lt_or_gt_of_ne hine).imp
      (fun hlt ↦ Or.inr ⟨⟨ia, hia⟩, ⟨ib, hib⟩, hlt, rfl, rfl⟩)
      (fun hgt ↦ Or.inr ⟨⟨ib, hib⟩, ⟨ia, hia⟩, hgt, rfl, rfl⟩)
  ordered_lt_unordered {a b} ha hb := by
    obtain ⟨c, hac⟩ := ha
    have ha_mem : a ∈ p := mem_left_of_prefixListRel hac
    by_cases hb_mem : b ∈ p
    · obtain ⟨ib, hib, rfl⟩ := List.mem_iff_getElem.mp hb_mem
      rcases hac with ⟨_, hcnm⟩ | ⟨ia, ic, hiac, rfl, rfl⟩
      · exact ((isUnorderedRel_iff.mp hb) c (Or.inl ⟨List.getElem_mem hib, hcnm⟩)).elim
      · have hnot : ¬ (⟨ib, hib⟩ : Fin p.length) < ic := fun hlt ↦
          (isUnorderedRel_iff.mp hb) p[ic] (Or.inr ⟨⟨ib, hib⟩, ic, hlt, rfl, rfl⟩)
        exact Or.inr ⟨ia, ⟨ib, hib⟩, Fin.lt_def.mpr (lt_of_lt_of_le hiac (not_lt.mp hnot)),
          rfl, rfl⟩
    · exact Or.inl ⟨ha_mem, hb_mem⟩

/-- Whenever some vertex `w : V` lies outside `p`, a vertex `a` is unordered under
`prefixListRel p` if and only if `a ∉ p`. -/
theorem isUnorderedRel_prefixListRel_iff {p : List V} (hw : ∃ w : V, w ∉ p) (a : V) :
    IsUnorderedRel (prefixListRel p) a ↔ a ∉ p := by
  rw [isUnorderedRel_iff]
  refine ⟨fun h ha ↦ ?_, fun ha _ hrel ↦ ha (mem_left_of_prefixListRel hrel)⟩
  obtain ⟨w, hwn⟩ := hw
  exact h w (Or.inl ⟨ha, hwn⟩)

/-- Incremental extension placing `u : V` strictly before all remaining unordered vertices
distinct from `u`. -/
def appendUnorderedRel (lt : V → V → Prop) (u a b : V) : Prop :=
  lt a b ∨ (a = u ∧ IsUnorderedRel lt b ∧ b ≠ u)

/-- Characterization of `appendUnorderedRel`. -/
theorem appendUnorderedRel_iff {lt : V → V → Prop} {u a b : V} :
    appendUnorderedRel lt u a b ↔ lt a b ∨ (a = u ∧ IsUnorderedRel lt b ∧ b ≠ u) :=
  Iff.rfl

/-- Extending a prefix order via `appendUnorderedRel lt u` leaves the strict predecessor set of
`u` itself unchanged. -/
theorem appendUnorderedRel_lt_self_iff {lt : V → V → Prop} (u a : V) :
    appendUnorderedRel lt u a u ↔ lt a u := by
  simp [appendUnorderedRel]

/-- For an unordered vertex `v ≠ u`, the strict predecessors of `v` under
`appendUnorderedRel lt u` are the strict predecessors of `v` under `lt` together with `u`. -/
theorem appendUnorderedRel_lt_of_isUnorderedRel_iff {lt : V → V → Prop} {u v : V}
    (hv : IsUnorderedRel lt v) (hvu : v ≠ u) (a : V) :
    appendUnorderedRel lt u a v ↔ lt a v ∨ a = u := by
  simp [appendUnorderedRel, hv, hvu]

/-- Extending a prefix order by any vertex `u` via `appendUnorderedRel` yields a prefix order. -/
theorem isPrefixOrder_appendUnorderedRel {lt : V → V → Prop} [IsPrefixOrder lt] (u : V) :
    IsPrefixOrder (appendUnorderedRel lt u) where
  irrefl a ha := ha.elim (IsPrefixOrder.irrefl a) fun ⟨hau, _, hne⟩ ↦ hne hau
  trans {a b c} hab hbc := by
    rcases hab with hab_lt | ⟨_, hb_unord, hbu⟩
    · exact hbc.elim (fun hbc_lt ↦ Or.inl (IsPrefixOrder.trans hab_lt hbc_lt))
        fun ⟨_, hc_unord, _⟩ ↦ Or.inl (IsPrefixOrder.ordered_lt_unordered ⟨b, hab_lt⟩ hc_unord)
    · exact hbc.elim (fun hbc_lt ↦ (hb_unord ⟨c, hbc_lt⟩).elim)
        fun ⟨hbu', _, _⟩ ↦ absurd hbu' hbu
  ordered_total {a b} ha hb hne := by
    have extract (x : V) (hx : IsOrderedRel (appendUnorderedRel lt u) x) :
        IsOrderedRel lt x ∨ x = u := by
      obtain ⟨y, hxy⟩ := hx
      exact hxy.elim (fun h ↦ Or.inl ⟨y, h⟩) fun h ↦ Or.inr h.1
    rcases extract a ha with ha_ord | rfl
    · rcases extract b hb with hb_ord | rfl
      · exact (IsPrefixOrder.ordered_total ha_ord hb_ord hne).imp Or.inl Or.inl
      · by_cases hb_ord : IsOrderedRel lt b
        · exact (IsPrefixOrder.ordered_total ha_ord hb_ord hne).imp Or.inl Or.inl
        · exact Or.inl (Or.inl (IsPrefixOrder.ordered_lt_unordered ha_ord hb_ord))
    · rcases extract b hb with hb_ord | hbu
      · by_cases ha_ord : IsOrderedRel lt a
        · exact (IsPrefixOrder.ordered_total ha_ord hb_ord hne).imp Or.inl Or.inl
        · exact Or.inr (Or.inl (IsPrefixOrder.ordered_lt_unordered hb_ord ha_ord))
      · exact (hne hbu.symm).elim
  ordered_lt_unordered {a b} ha hb := by
    have hb_unord : IsUnorderedRel lt b :=
      isUnorderedRel_iff.mpr fun x hbx ↦ (isUnorderedRel_iff.mp hb) x (Or.inl hbx)
    obtain ⟨c, hac⟩ := ha
    rcases hac with hac_lt | ⟨hau, hc_unord, hc_ne⟩
    · exact Or.inl (IsPrefixOrder.ordered_lt_unordered ⟨c, hac_lt⟩ hb_unord)
    · have hbu : b ≠ u := fun hbu ↦ by
        subst hbu
        exact (isUnorderedRel_iff.mp hb) c (Or.inr ⟨rfl, hc_unord, hc_ne⟩)
      exact Or.inr ⟨hau, hb_unord, hbu⟩

/-- Appending a fresh element `u ∉ p` to `p` equals extending `prefixListRel p` via
`appendUnorderedRel`. -/
theorem prefixListRel_append_singleton {p : List V} {u : V} (hu : u ∉ p) :
    prefixListRel (p ++ [u]) = appendUnorderedRel (prefixListRel p) u := by
  ext a b
  simp only [prefixListRel_iff, appendUnorderedRel_iff, List.mem_append, List.mem_singleton,
    not_or, isUnorderedRel_prefixListRel_iff ⟨u, hu⟩]
  constructor
  · rintro (⟨ha | rfl, hb, hbu⟩ | ⟨iu, iv, hiuv, ha, hb⟩)
    · exact Or.inl (Or.inl ⟨ha, hb⟩)
    · exact Or.inr ⟨rfl, hb, hbu⟩
    · have hiv_le : iv.val ≤ p.length := by
        have hlt : iv.val < p.length + 1 := by simpa using iv.isLt
        omega
      simp only [Fin.getElem_fin] at ha hb
      rcases lt_or_eq_of_le hiv_le with hiv | hiv
      · have hiu : iu.val < p.length := lt_trans hiuv hiv
        exact Or.inl (Or.inr ⟨⟨iu.val, hiu⟩, ⟨iv.val, hiv⟩, hiuv,
          by simpa [List.getElem_append_left hiu] using ha,
          by simpa [List.getElem_append_left hiv] using hb⟩)
      · have hiu : iu.val < p.length := hiv ▸ hiuv
        have ha' : p[iu.val] = a := by simpa [List.getElem_append_left hiu] using ha
        have hb' : b = u := by
          rw [List.getElem_append_right (by omega)] at hb
          simpa [hiv] using hb.symm
        subst hb'
        exact Or.inl (Or.inl ⟨ha' ▸ List.getElem_mem hiu, hu⟩)
  · rintro ((⟨ha, hb⟩ | ⟨iu, iv, hiuv, rfl, rfl⟩) | ⟨rfl, hb, hbu⟩)
    · by_cases hbu : b = u
      · subst hbu
        obtain ⟨iu, hiu, rfl⟩ := List.mem_iff_getElem.mp ha
        refine Or.inr ⟨⟨iu, by simp; omega⟩, ⟨p.length, by simp⟩, hiu, ?_, by simp⟩
        simp [List.getElem_append_left hiu]
      · exact Or.inl ⟨Or.inl ha, hb, hbu⟩
    · refine Or.inr ⟨⟨iu.val, by simp; omega⟩, ⟨iv.val, by simp; omega⟩, hiuv, ?_, ?_⟩
      · simp [List.getElem_append_left iu.isLt]
      · simp [List.getElem_append_left iv.isLt]
    · exact Or.inl ⟨Or.inr rfl, hb, hbu⟩

/-- Extending a duplicate-free prefix `p` to `p ++ q` (with `(p ++ q).Nodup`) does not alter the
strict predecessor set `{a | lt a u}` of any vertex `u ∈ p`. -/
theorem prefixListRel_append_lt_left_iff {p q : List V} (hnd : (p ++ q).Nodup) {u : V}
    (hu : u ∈ p) (a : V) :
    prefixListRel (p ++ q) a u ↔ prefixListRel p a u := by
  induction q using List.reverseRecOn with
  | nil => simp
  | append_singleton q w ih =>
    rw [← List.append_assoc] at hnd ⊢
    have hnd_pq : (p ++ q).Nodup := (List.nodup_append.mp hnd).1
    have hwn : w ∉ p ++ q := fun hw ↦
      (List.nodup_append.mp hnd).2.2 w hw w (List.mem_singleton.mpr rfl) rfl
    have huw : u ≠ w := fun h ↦ hwn (List.mem_append_left q (h ▸ hu))
    rw [prefixListRel_append_singleton hwn, appendUnorderedRel_iff, ih hnd_pq]
    refine ⟨fun h ↦ h.elim id fun ⟨_, hu_unord, _⟩ ↦ ?_, Or.inl⟩
    exact ((isUnorderedRel_prefixListRel_iff ⟨w, hwn⟩ u).mp hu_unord
      (List.mem_append_left q hu)).elim

/-- Linear order on `V` whose strict relation `<` coincides with `prefixListRel p` for any
duplicate-free list `p` covering all of `V`. -/
@[instance_reducible]
noncomputable def prefixListLinearOrder (p : List V) (hp : p.Nodup) (hcov : ∀ v : V, v ∈ p) :
    LinearOrder V :=
  let hpo := isPrefixOrder_prefixListRel hp
  let hsto : IsStrictTotalOrder V (prefixListRel p) :=
    { irrefl := hpo.irrefl
      trans := fun _ _ _ ↦ hpo.trans
      trichotomous := fun a b h1 h2 ↦ by
        by_contra hne
        obtain ⟨ia, hia, ha⟩ := List.mem_iff_getElem.mp (hcov a)
        obtain ⟨ib, hib, hb⟩ := List.mem_iff_getElem.mp (hcov b)
        have hine : (⟨ia, hia⟩ : Fin p.length) ≠ ⟨ib, hib⟩ := fun heq ↦ by
          have hv : ia = ib := congrArg Fin.val heq
          subst hv
          exact hne (ha.symm.trans hb)
        rcases lt_or_gt_of_ne hine with hlt | hgt
        · exact h1 (Or.inr ⟨⟨ia, hia⟩, ⟨ib, hib⟩, hlt, ha, hb⟩)
        · exact h2 (Or.inr ⟨⟨ib, hib⟩, ⟨ia, hia⟩, hgt, hb, ha⟩) }
  let hdec : DecidableRel (prefixListRel p) := Classical.decRel _
  @linearOrderOfSTO V (prefixListRel p) hsto hdec

/-- The strict order `<` of `prefixListLinearOrder p hp hcov` equals `prefixListRel p`. -/
theorem prefixListLinearOrder_lt_iff {p : List V} (hp : p.Nodup) (hcov : ∀ v : V, v ∈ p)
    (a b : V) :
    @LT.lt V (prefixListLinearOrder p hp hcov).toLT a b ↔ prefixListRel p a b :=
  Iff.rfl

end ListPrefixOrder

/-! ### Internal sanity checks -/

private theorem finFour_prefixListRel_check :
    IsPrefixOrder (prefixListRel ([0, 1] : List (Fin 4))) ∧
      IsOrderedRel (prefixListRel ([0, 1] : List (Fin 4))) 0 ∧
      IsUnorderedRel (prefixListRel ([0, 1] : List (Fin 4))) 2 ∧
      ¬ IsPrefixOrder (fun a b : Fin 3 ↦ a = 1 ∧ b = 0) :=
  ⟨isPrefixOrder_prefixListRel (by decide),
    ⟨2, Or.inl ⟨by decide, by decide⟩⟩,
    (isUnorderedRel_prefixListRel_iff ⟨2, by decide⟩ 2).mpr (by decide),
    fun h ↦
      (by decide : ¬ ((1 : Fin 3) = 1 ∧ (2 : Fin 3) = 0))
        (h.ordered_lt_unordered ⟨0, rfl, rfl⟩ fun ⟨b, hb, _⟩ ↦ absurd hb (by decide))⟩

end PaperLib.SimpleGraph
