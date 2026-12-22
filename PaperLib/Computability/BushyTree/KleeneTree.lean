/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.GraphMinor.InfiniteEnds.Rays
public import PaperLib.Computability.BushyTree.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Computability.Halting
public import Mathlib.Computability.PartrecCode

import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp
import Mathlib.Computability.Primrec.List

/-!
# The Kleene Binary Tree, Prefix-Tree Graphs, and Non-Computable Rays

This module constructs the stagewise-pruned Kleene binary tree `Computability.kleeneTree` over
`{0, 1}` together with the rooted prefix-tree graph `Computability.prefixTreeGraph` and its
computable realization `Computability.kleeneTreeNatGraph : SimpleGraph ℕ`, establishing the
effective failure of König's infinity lemma for highly computable locally finite trees under
standard Lean axioms:

1. **Stagewise-pruned Kleene binary tree (`kleeneTree`)**: strings `σ ∈ {0, 1}^*` avoiding every
   diagonal halting value `y ∈ evaln |σ| c_e e` for `e < |σ|`, with primitive recursive
   decidability, prefix closure, characterization of infinite paths as `{0, 1}`-valued DNC
   functions, non-computability of all infinite paths, and classical path existence/infinitude.
2. **Rooted prefix-tree graphs (`prefixTreeGraph`)**: acyclicity, tree structure when
   `IsPrefixTree T` and `[] ∈ T`, local finiteness and the exact vertex-degree formula on bounded
   trees, and computable ray-to-path extraction (`exists_computable_isTreePath_of_computable_ray`).
3. **Kleene tree graph and computable tree on `ℕ`**: transporting `kleeneTreeGraph` along a
   computable bijection `kleeneTreeEnum : ℕ ≃ kleeneTree` yields `kleeneTreeNatGraph` on `ℕ`
   with computable adjacency, computable vertex degrees, an infinite ray, and zero computable rays.

## Main declarations

- `Computability.kleeneTree`, `Computability.kleeneTreeBool`,
  `Computability.primrecPred_mem_kleeneTree`, `Computability.computablePred_mem_kleeneTree`,
  `Computability.isPrefixTree_kleeneTree`, `Computability.isTreePath_kleeneTree_iff`,
  `Computability.not_computable_of_isTreePath_kleeneTree`,
  `Computability.exists_isTreePath_kleeneTree`, `Computability.infinite_kleeneTree`.
- `Computability.prefixTreeGraph`, `Computability.isAcyclic_prefixTreeGraph`,
  `Computability.isTree_prefixTreeGraph`, `Computability.locallyFinitePrefixTreeGraph`,
  `Computability.degree_prefixTreeGraph`, `Computability.rayOfTreePath`,
  `Computability.exists_computable_isTreePath_of_computable_ray`,
  `Computability.exists_isTreePath_of_ray`.
- `Computability.kleeneTreeGraph`, `Computability.isTree_kleeneTreeGraph`,
  `Computability.degree_kleeneTreeGraph`, `Computability.nonempty_ray_kleeneTreeGraph`,
  `Computability.not_computable_ray_kleeneTreeGraph`.
- `Computability.kleeneTreeEnum`, `Computability.kleeneTreeNatGraph`,
  `Computability.kleeneTreeNatGraphIso`, `Computability.isTree_kleeneTreeNatGraph`,
  `Computability.computablePred_kleeneTreeNatGraph_adj`,
  `Computability.computable_degree_kleeneTreeNatGraph`,
  `Computability.nonempty_ray_kleeneTreeNatGraph`,
  `Computability.not_computable_ray_kleeneTreeNatGraph`.

## References

* Nicanor Carrasco-Vargas, Valentino Delle Rose, Cristóbal Rojas, *Paths, Ends and The
  Separation Problem for Infinite Graphs*, arXiv:2409.03113 (2024) (source licensed under CC BY
  4.0).
-/

public section

namespace Computability

open Encodable Denumerable Nat.Partrec

private theorem foldl_and_eq_true {α : Type*} (l : List α) (p : α → Bool) (init : Bool) :
    l.foldl (fun acc x ↦ acc && p x) init = true ↔ init = true ∧ ∀ x ∈ l, p x = true := by
  induction l generalizing init with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldl_cons, ih, Bool.and_eq_true, List.mem_cons, forall_eq_or_imp, and_assoc]

private theorem exists_append_singleton_iff_take_length {σ τ : List ℕ} :
    (∃ a : ℕ, τ = σ ++ [a]) ↔ τ.take σ.length = σ ∧ τ.length = σ.length + 1 := by
  refine ⟨fun ⟨a, h⟩ ↦ by subst h; simp, fun ⟨htake, hlen⟩ ↦ ?_⟩
  have hlt : σ.length < τ.length := by omega
  have hfull : τ.take (σ.length + 1) = τ := by rw [← hlen]; exact List.take_length
  refine ⟨τ[σ.length], ?_⟩; conv_lhs => rw [← hfull]
  rw [List.take_add_one, List.getElem?_eq_getElem hlt, Option.toList_some, htake]

private def prefixStepBool (p : List ℕ × List ℕ) : Bool :=
  (decide (p.2.take p.1.length = p.1) && decide (p.2.length = p.1.length + 1)) ||
    (decide (p.1.take p.2.length = p.2) && decide (p.1.length = p.2.length + 1))

private theorem prefixStepBool_eq_true_iff {σ τ : List ℕ} :
    prefixStepBool (σ, τ) = true ↔ (∃ a : ℕ, τ = σ ++ [a]) ∨ (∃ a : ℕ, σ = τ ++ [a]) := by
  simp [prefixStepBool, exists_append_singleton_iff_take_length]

private theorem primrec_list_take_nat : _root_.Primrec (fun p : List ℕ × ℕ ↦ p.1.take p.2) := by
  have hcat : _root_.Primrec₂ (fun (q : (List ℕ × ℕ) × (List ℕ × ℕ)) (a : ℕ) ↦ q.2.1 ++ [a]) :=
    (_root_.Primrec.list_append.comp
      (_root_.Primrec.fst.comp (_root_.Primrec.snd.comp _root_.Primrec.fst))
      (_root_.Primrec.list_cons.comp _root_.Primrec.snd
        (_root_.Primrec.const ([] : List ℕ)))).to₂
  have hstep := (_root_.Primrec.option_casesOn
    (_root_.Primrec.list_getElem?.comp (_root_.Primrec.fst.comp _root_.Primrec.fst)
      (_root_.Primrec.snd.comp _root_.Primrec.snd))
    (_root_.Primrec.fst.comp _root_.Primrec.snd) hcat).to₂
  refine (_root_.Primrec.list_foldl (_root_.Primrec.list_range.comp _root_.Primrec.snd)
    (_root_.Primrec.const ([] : List ℕ)) hstep).of_eq fun ⟨σ, n⟩ ↦ ?_
  dsimp only
  have haux : ∀ k : ℕ,
      (List.range k).foldl
        (fun acc i ↦ Option.casesOn (motive := fun _ ↦ List ℕ) σ[i]? acc (fun a ↦ acc ++ [a]))
        ([] : List ℕ) = σ.take k := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih,
        List.take_add_one]
      cases σ[k]? <;> simp
  exact haux n

private theorem primrec_prefixStepBool : _root_.Primrec prefixStepBool := by
  have hdir : _root_.Primrec (fun p : List ℕ × List ℕ ↦
      decide (p.2.take p.1.length = p.1) && decide (p.2.length = p.1.length + 1)) := by
    have htake : _root_.Primrec (fun p : List ℕ × List ℕ ↦ p.2.take p.1.length) :=
      primrec_list_take_nat.comp
        (_root_.Primrec.snd.pair (_root_.Primrec.list_length.comp _root_.Primrec.fst))
    exact _root_.Primrec.and.comp (_root_.Primrec.eq.decide.comp htake _root_.Primrec.fst)
      (_root_.Primrec.eq.decide.comp (_root_.Primrec.list_length.comp _root_.Primrec.snd)
        (_root_.Primrec.succ.comp (_root_.Primrec.list_length.comp _root_.Primrec.fst)))
  exact _root_.Primrec.or.comp hdir (hdir.comp (_root_.Primrec.snd.pair _root_.Primrec.fst))

private theorem computable_nat_find {α : Type*} [Primcodable α] {c : α × ℕ → Bool}
    (hc : Computable c) (hex : ∀ x, ∃ y, c (x, y) = true) :
    Computable (fun x ↦ Nat.find (hex x)) := by
  classical
  refine (_root_.Partrec.rfind hc.partrec.to₂).of_eq fun x ↦ Part.eq_some_iff.2
    (Nat.mem_rfind.2 ⟨by simp [Nat.find_spec (hex x)],
      fun {y} hy ↦ by simp [Bool.eq_false_iff.2 (Nat.find_min (hex x) hy)]⟩)

private theorem card_filter_range_two (P : ℕ → Prop) [DecidablePred P] :
    ((Finset.range 2).filter P).card = (if P 0 then 1 else 0) + (if P 1 then 1 else 0) := by
  rw [show Finset.range 2 = ({0, 1} : Finset ℕ) by decide,
    Finset.filter_insert, Finset.filter_singleton]
  by_cases h0 : P 0 <;> by_cases h1 : P 1 <;> simp [h0, h1]

/-! ### The stagewise-pruned Kleene binary tree -/


/-- The stagewise-pruned Kleene binary tree of strings `σ ∈ {0, 1}^*` avoiding every diagonal
halting output `y ∈ Code.evaln σ.length (ofNat Code e) e` for indices `e < σ.length`. -/
def kleeneTree : Set (List ℕ) :=
  {σ ∈ boundedStrings (fun _ ↦ 2) |
    ∀ e (he : e < σ.length), ∀ y ∈ Code.evaln σ.length (ofNat Code e) e, σ[e] ≠ y}

theorem kleeneTree_def :
    kleeneTree = {σ ∈ boundedStrings (fun _ ↦ 2) |
      ∀ e (he : e < σ.length), ∀ y ∈ Code.evaln σ.length (ofNat Code e) e, σ[e] ≠ y} := by rfl

@[simp, grind =]
theorem mem_kleeneTree_iff {σ : List ℕ} :
    σ ∈ kleeneTree ↔ σ ∈ boundedStrings (fun _ ↦ 2) ∧
      ∀ e (he : e < σ.length), ∀ y ∈ Code.evaln σ.length (ofNat Code e) e, σ[e] ≠ y := Iff.rfl

/-- The empty string `[]` belongs to `kleeneTree`. -/
theorem nil_mem_kleeneTree : ([] : List ℕ) ∈ kleeneTree :=
  ⟨nil_mem_boundedStrings _, fun _ he ↦ by simp at he⟩

/-- Every string in `kleeneTree` is binary (`σ[i] < 2` at each position). -/
theorem kleeneTree_subset_boundedStrings : kleeneTree ⊆ boundedStrings (fun _ ↦ 2) := fun _ h ↦ h.1

/-- Primitive recursive Boolean indicator deciding membership in `Computability.kleeneTree`. -/
def kleeneTreeBool (σ : List ℕ) : Bool :=
  (σ.foldl (fun acc a ↦ acc && decide (a < 2)) true) &&
    ((List.range σ.length).foldl
      (fun acc e ↦ acc && decide (σ[e]? ≠ Code.evaln σ.length (ofNat Code e) e)) true)

theorem kleeneTreeBool_def (σ : List ℕ) :
    kleeneTreeBool σ = ((σ.foldl (fun acc a ↦ acc && decide (a < 2)) true) &&
      ((List.range σ.length).foldl
        (fun acc e ↦ acc && decide (σ[e]? ≠ Code.evaln σ.length (ofNat Code e) e)) true)) := by rfl

@[simp, grind =]
theorem kleeneTreeBool_eq_true_iff {σ : List ℕ} : kleeneTreeBool σ = true ↔ σ ∈ kleeneTree := by
  simp only [kleeneTreeBool, Bool.and_eq_true, foldl_and_eq_true, true_and, List.mem_range,
    decide_eq_true_eq, mem_kleeneTree_iff, mem_boundedStrings_iff]
  refine and_congr ⟨fun h i hi ↦ h σ[i] (List.getElem_mem hi),
    fun h a ha ↦ let ⟨i, hi, heq⟩ := List.getElem_of_mem ha; heq ▸ h i hi⟩ (forall_congr' fun e ↦
    ⟨fun h he y hy ↦ ?_, fun h he ↦ ?_⟩)
  · have hne := h he; rw [List.getElem?_eq_getElem he] at hne
    exact fun heq ↦ hne (Option.mem_def.1 hy ▸ congrArg some heq)
  · rw [List.getElem?_eq_getElem he]
    cases hev : Code.evaln σ.length (ofNat Code e) e with
    | none => simp
    | some y => simpa using h he y (Option.mem_def.2 hev)

/-- `Computability.kleeneTreeBool` is primitive recursive. -/
theorem primrec_kleeneTreeBool : _root_.Primrec kleeneTreeBool := by
  have hbnd : _root_.Primrec (fun σ : List ℕ ↦ σ.foldl (fun acc a ↦ acc && decide (a < 2)) true) :=
    _root_.Primrec.list_foldl _root_.Primrec.id (_root_.Primrec.const true)
      (_root_.Primrec.and.comp (_root_.Primrec.fst.comp _root_.Primrec.snd)
        (_root_.Primrec.nat_lt.decide.comp (_root_.Primrec.snd.comp _root_.Primrec.snd)
          (_root_.Primrec.const 2))).to₂
  have hstep : _root_.Primrec₂ (fun (σ : List ℕ) (q : Bool × ℕ) ↦
      q.1 && decide (σ[q.2]? ≠ Code.evaln σ.length (ofNat Code q.2) q.2)) := by
    have hlhs : _root_.Primrec (fun q : List ℕ × Bool × ℕ ↦ q.1[q.2.2]?) :=
      _root_.Primrec.list_getElem?.comp _root_.Primrec.fst
        (_root_.Primrec.snd.comp _root_.Primrec.snd)
    have hrhs : _root_.Primrec (fun q : List ℕ × Bool × ℕ ↦
        Code.evaln q.1.length (ofNat Code q.2.2) q.2.2) :=
      Code.primrec_evaln.comp (((_root_.Primrec.list_length.comp _root_.Primrec.fst).pair
        ((_root_.Primrec.ofNat Code).comp (_root_.Primrec.snd.comp _root_.Primrec.snd))).pair
        (_root_.Primrec.snd.comp _root_.Primrec.snd))
    exact (_root_.Primrec.and.comp (_root_.Primrec.fst.comp _root_.Primrec.snd)
      (_root_.Primrec.not.comp (_root_.Primrec.eq.decide.comp hlhs hrhs))).to₂
  exact _root_.Primrec.and.comp hbnd (_root_.Primrec.list_foldl
    (_root_.Primrec.list_range.comp (_root_.Primrec.list_length (α := ℕ)))
    (_root_.Primrec.const true) hstep)

/-- Decidable membership in `Computability.kleeneTree` via bounded step evaluation. -/
instance instDecidablePredMemKleeneTree : DecidablePred (· ∈ kleeneTree) := fun σ ↦
  decidable_of_iff (kleeneTreeBool σ = true) kleeneTreeBool_eq_true_iff

/-- Membership in `Computability.kleeneTree` is primitive recursive. -/
theorem primrecPred_mem_kleeneTree : PrimrecPred (· ∈ kleeneTree) :=
  ⟨inferInstance, primrec_kleeneTreeBool.of_eq fun _ ↦
    Bool.eq_iff_iff.2 (kleeneTreeBool_eq_true_iff.trans decide_eq_true_iff.symm)⟩

/-- Membership in `Computability.kleeneTree` is computable. -/
theorem computablePred_mem_kleeneTree : ComputablePred (· ∈ kleeneTree) :=
  ⟨inferInstance, primrec_kleeneTreeBool.to_comp.of_eq fun _ ↦
    Bool.eq_iff_iff.2 (kleeneTreeBool_eq_true_iff.trans decide_eq_true_iff.symm)⟩

/-- `Computability.kleeneTree` is downward closed under prefixes. -/
theorem isPrefixTree_kleeneTree : IsPrefixTree kleeneTree := by
  rintro σ τ ⟨hτb, hτp⟩ hpre
  refine ⟨mem_boundedStrings_of_isPrefix hτb hpre, fun e he y hy ↦ ?_⟩
  have hget : σ[e] = τ[e]'(lt_of_lt_of_le he hpre.length_le) := by
    rcases hpre with ⟨s, rfl⟩; exact (List.getElem_append_left he).symm
  rw [hget]; exact hτp e (lt_of_lt_of_le he hpre.length_le) y (Code.evaln_mono hpre.length_le hy)

/-- An infinite sequence `f : ℕ → ℕ` is a path through `kleeneTree` if and only if `f` is
`{0, 1}`-valued and diagonally non-computable against `Nat.Partrec.Code`
(`f e ∉ (ofNat Code e).eval e`). -/
theorem isTreePath_kleeneTree_iff {f : ℕ → ℕ} :
    IsTreePath kleeneTree f ↔
      f ∈ boundedSeqs (fun _ ↦ 2) ∧ ∀ e : ℕ, f e ∉ (ofNat Code e).eval e := by
  refine ⟨fun hf ↦ ⟨fun i ↦ by simpa using (hf (i + 1)).1 i (by simp), fun e heval ↦ ?_⟩,
    fun ⟨hb, hdnc⟩ n ↦ ⟨fun i _ ↦ by simpa using hb i, fun e he y hy hfeq ↦ ?_⟩⟩
  · obtain ⟨k, hk⟩ := Code.evaln_complete.1 heval
    let n : ℕ := max (e + 1) k
    have hen : e < (seqPrefix f n).length := by
      simp only [length_seqPrefix]; exact lt_of_lt_of_le (Nat.lt_succ_self e) (le_max_left _ _)
    have hkn : k ≤ (seqPrefix f n).length := by simp only [length_seqPrefix]; exact le_max_right _ _
    exact (hf n).2 e hen (f e) (Code.evaln_mono hkn hk) (getElem_seqPrefix f n e hen)
  · rw [getElem_seqPrefix f n e he] at hfeq; exact hdnc e (hfeq ▸ Code.evaln_sound hy)

/-- No infinite path through `Computability.kleeneTree` is computable. -/
theorem not_computable_of_isTreePath_kleeneTree {f : ℕ → ℕ} (hf : IsTreePath kleeneTree f) :
    ¬ Computable f := fun hcomp ↦ by
  obtain ⟨c, hc⟩ := Code.exists_code.1 (_root_.Partrec.nat_iff.1 hcomp)
  exact (isTreePath_kleeneTree_iff.1 hf).2 (encode c)
    (by rw [ofNat_encode, hc]; exact Part.mem_some _)

/-- Classical existence of an infinite path through `Computability.kleeneTree`. -/
theorem exists_isTreePath_kleeneTree : ∃ f : ℕ → ℕ, IsTreePath kleeneTree f := by
  classical
  let f : ℕ → ℕ := fun e ↦ if (0 : ℕ) ∈ (ofNat Code e).eval e then 1 else 0
  refine ⟨f, isTreePath_kleeneTree_iff.2 ⟨fun e ↦ by dsimp only [f]; split_ifs <;> decide,
    fun e hmem ↦ ?_⟩⟩
  dsimp only [f] at hmem; split_ifs at hmem with h0
  · exact absurd (Part.mem_unique h0 hmem) (by decide)
  · exact h0 hmem

/-- `Computability.kleeneTree` is infinite. -/
theorem infinite_kleeneTree : kleeneTree.Infinite := by
  obtain ⟨f, hf⟩ := exists_isTreePath_kleeneTree
  exact Set.infinite_of_injective_forall_mem (f := seqPrefix f)
    (fun m n h ↦ by simpa using congrArg List.length h) hf

/-- Subtype `Infinite` instance for `Computability.kleeneTree`. -/
instance instInfiniteKleeneTree : Infinite kleeneTree := infinite_kleeneTree.to_subtype


/-! ### Rooted prefix-tree graphs, local finiteness, and ray-to-path extraction -/


/-- The canonical simple graph on a set of strings `T : Set (List ℕ)` joining `u` and `v` when one
is obtained from the other by appending a single natural number. -/
def prefixTreeGraph (T : Set (List ℕ)) : SimpleGraph T where
  Adj u v := (∃ a : ℕ, v.val = u.val ++ [a]) ∨ (∃ a : ℕ, u.val = v.val ++ [a])
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun u h ↦ by
    rcases h with ⟨a, ha⟩ | ⟨a, ha⟩ <;> { have hlen := congrArg List.length ha; simp at hlen }⟩

@[simp, grind =]
theorem prefixTreeGraph_adj {T : Set (List ℕ)} {u v : T} :
    (prefixTreeGraph T).Adj u v ↔
      (∃ a : ℕ, v.val = u.val ++ [a]) ∨ (∃ a : ℕ, u.val = v.val ++ [a]) := Iff.rfl

private theorem parent_eq_of_adj_of_length_le {T : Set (List ℕ)} {m z : T}
    (hadj : (prefixTreeGraph T).Adj m z) (hle : z.val.length ≤ m.val.length) :
    z.val = m.val.dropLast := by
  rcases hadj with ⟨a, ha⟩ | ⟨a, ha⟩
  · have hlen := congrArg List.length ha
    simp only [List.length_append, List.length_singleton] at hlen; omega
  · rw [ha, List.dropLast_append_of_ne_nil (List.cons_ne_nil a []), List.dropLast_singleton,
      List.append_nil]

/-- For every `T : Set (List ℕ)`, `prefixTreeGraph T` is acyclic. -/
theorem isAcyclic_prefixTreeGraph (T : Set (List ℕ)) : (prefixTreeGraph T).IsAcyclic := by
  classical
  intro v₀ c hc
  obtain ⟨m, hmF, hmax⟩ := Finset.exists_max_image c.support.toFinset (fun u : T ↦ u.val.length)
    ⟨v₀, List.mem_toFinset.2 (SimpleGraph.Walk.start_mem_support c)⟩
  have hm : m ∈ c.support := List.mem_toFinset.1 hmF
  obtain ⟨nrot, hnrot⟩ := SimpleGraph.Walk.support_rotate c m hm
  have hcons : ∀ {u v : T} (w : (prefixTreeGraph T).Walk u v), w.support = u :: w.support.tail :=
    fun w ↦ by cases w <;> rfl
  have hrot_sub : ∀ z ∈ (c.rotate m hm).support, z ∈ c.support := fun z hz ↦ by
    rw [hcons] at hz
    exact (List.mem_cons.1 hz).elim (fun h ↦ h ▸ hm)
      (fun htail ↦ List.mem_of_mem_tail (hnrot ▸ (List.mem_rotate.2 htail)))
  obtain ⟨c₁, hc₁, hsupp₁⟩ : ∃ c₁ : (prefixTreeGraph T).Walk m m,
      c₁.IsCycle ∧ ∀ z ∈ c₁.support, z.val.length ≤ m.val.length :=
    ⟨c.rotate m hm, hc.rotate hm, fun z hz ↦ hmax z (List.mem_toFinset.2 (hrot_sub z hz))⟩
  rcases c₁ with _ | @⟨_, x, _, h₁, p₁⟩
  · exact hc₁.ne_nil rfl
  · have hx_len : x.val.length ≤ m.val.length :=
      hsupp₁ x (List.mem_cons_of_mem m (SimpleGraph.Walk.start_mem_support p₁))
    obtain ⟨q₀, hq₀⟩ : ∃ q₀ : (prefixTreeGraph T).Walk m x, p₁.reverse = q₀ := ⟨p₁.reverse, rfl⟩
    rcases q₀ with _ | @⟨_, y, _, h₂, q⟩
    · exact (prefixTreeGraph T).loopless.irrefl _ h₁
    · have hy_supp : y ∈ p₁.support := by
        have hy_rev : y ∈ p₁.reverse.support := by
          rw [hq₀]; exact List.mem_cons_of_mem m (SimpleGraph.Walk.start_mem_support q)
        simpa [SimpleGraph.Walk.support_reverse] using hy_rev
      have hxy : x = y := Subtype.ext ((parent_eq_of_adj_of_length_le h₁ hx_len).trans
        (parent_eq_of_adj_of_length_le h₂ (hsupp₁ y (List.mem_cons_of_mem m hy_supp))).symm)
      subst hxy
      have hedge_mem : s(m, x) ∈ p₁.edges := by
        have hmem_rev : s(m, x) ∈ p₁.reverse.edges := by simp [hq₀]
        simpa [SimpleGraph.Walk.edges_reverse] using hmem_rev
      exact (List.nodup_cons.1 hc₁.edges_nodup).1 hedge_mem

/-- If `T` is a prefix tree containing the empty string `[]`, then `prefixTreeGraph T` is a
connected acyclic graph (`IsTree`). -/
theorem isTree_prefixTreeGraph {T : Set (List ℕ)} (hT : IsPrefixTree T)
    (hnil : ([] : List ℕ) ∈ T) : (prefixTreeGraph T).IsTree := by
  refine ⟨?_, isAcyclic_prefixTreeGraph T⟩
  have hreach : ∀ σ : List ℕ, ∀ hσ : σ ∈ T,
      (prefixTreeGraph T).Reachable ⟨[], hnil⟩ ⟨σ, hσ⟩ := fun σ ↦ by
    induction σ using List.reverseRecOn with
    | nil => exact fun _ ↦ SimpleGraph.Reachable.refl _
    | append_singleton τ a ih =>
      exact fun hτα ↦ (ih (hT hτα (List.prefix_append τ [a]))).trans
        (SimpleGraph.Adj.reachable (Or.inl ⟨a, rfl⟩))
  exact (SimpleGraph.connected_iff _).2
    ⟨fun u v ↦ (hreach u.val u.property).symm.trans (hreach v.val v.property), ⟨⟨[], hnil⟩⟩⟩

private noncomputable def neighborParentFinset {T : Set (List ℕ)} (u : T) : Finset T := by
  classical exact if hmem : u.val ≠ [] ∧ u.val.dropLast ∈ T then {⟨u.val.dropLast, hmem.2⟩} else ∅

private noncomputable def neighborChildFinset {T : Set (List ℕ)} (k : ℕ) (u : T) : Finset T := by
  classical exact (Finset.range k).attach.biUnion fun a ↦
    if ha : u.val ++ [a.val] ∈ T then {⟨u.val ++ [a.val], ha⟩} else ∅

private noncomputable def neighborFinsetOfBounded {T : Set (List ℕ)} (k : ℕ) (u : T) :
    Finset T := by classical exact neighborParentFinset u ∪ neighborChildFinset k u

private theorem mem_neighborFinsetOfBounded_iff {T : Set (List ℕ)} {k : ℕ}
    (hsub : T ⊆ boundedStrings (fun _ ↦ k)) (u v : T) :
    v ∈ neighborFinsetOfBounded k u ↔ (prefixTreeGraph T).Adj u v := by
  classical
  simp only [neighborFinsetOfBounded, neighborParentFinset, neighborChildFinset, Finset.mem_union,
    Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists, Finset.mem_range,
    prefixTreeGraph_adj]
  refine ⟨?_, ?_⟩
  · rintro (hp | ⟨a, _, hchild⟩)
    · split_ifs at hp with hmem <;> [skip; simp at hp]
      simp only [Finset.mem_singleton] at hp; subst hp
      exact Or.inr ⟨u.val.getLast hmem.1, (List.dropLast_append_getLast hmem.1).symm⟩
    · split_ifs at hchild with ha <;> [skip; simp at hchild]
      simp only [Finset.mem_singleton] at hchild; subst hchild; exact Or.inl ⟨a, rfl⟩
  · rintro (⟨a, ha⟩ | ⟨a, ha⟩)
    · have hak : a < k := (append_singleton_mem_boundedStrings_iff.1 (ha ▸ hsub v.property)).2
      have hmem : u.val ++ [a] ∈ T := ha ▸ v.property
      exact Or.inr ⟨a, hak, by split_ifs; exact Finset.mem_singleton.2 (Subtype.ext ha)⟩
    · have hne : u.val ≠ [] := by simp [ha]
      have hdrop : u.val.dropLast = v.val := by
        rw [ha, List.dropLast_append_of_ne_nil (List.cons_ne_nil a []), List.dropLast_singleton,
          List.append_nil]
      have hmem : u.val ≠ [] ∧ u.val.dropLast ∈ T := ⟨hne, hdrop.symm ▸ v.property⟩
      exact Or.inl (by split_ifs; exact Finset.mem_singleton.2 (Subtype.ext hdrop.symm))

/-- Every subset `T ⊆ boundedStrings (fun _ ↦ k)` induces a locally finite `prefixTreeGraph T`. -/
@[instance_reducible]
noncomputable def locallyFinitePrefixTreeGraph {T : Set (List ℕ)} {k : ℕ}
    (hsub : T ⊆ boundedStrings (fun _ ↦ k)) : (prefixTreeGraph T).LocallyFinite :=
  fun u ↦ Fintype.ofFinset (neighborFinsetOfBounded k u) fun v ↦
    mem_neighborFinsetOfBounded_iff hsub u v

/-- Exact vertex-degree formula in `prefixTreeGraph T` for any prefix tree `T` bounded by `k`:
the root `[]` has degree equal to its child count in `{0, …, k - 1}`, while every non-root vertex
has degree `1` plus its child count. -/
theorem degree_prefixTreeGraph {T : Set (List ℕ)} {k : ℕ} (hT : IsPrefixTree T)
    (hsub : T ⊆ boundedStrings (fun _ ↦ k)) [DecidablePred (· ∈ T)]
    [(prefixTreeGraph T).LocallyFinite] (σ : T) :
    (prefixTreeGraph T).degree σ =
      (if σ.val = [] then 0 else 1) + ((Finset.range k).filter fun a ↦ σ.val ++ [a] ∈ T).card := by
  classical
  have hdeg : (prefixTreeGraph T).degree σ = (neighborFinsetOfBounded k σ).card := by
    rw [SimpleGraph.degree]
    exact Finset.card_bij (fun v _ ↦ v)
      (fun v hv ↦ (mem_neighborFinsetOfBounded_iff hsub σ v).2
        ((SimpleGraph.mem_neighborFinset _ _ _).1 hv))
      (fun _ _ _ _ h ↦ h) fun v hv ↦ ⟨v, (SimpleGraph.mem_neighborFinset _ _ _).2
        ((mem_neighborFinsetOfBounded_iff hsub σ v).1 hv), rfl⟩
  have hdisj : Disjoint (neighborParentFinset σ) (neighborChildFinset k σ) := by
    rw [Finset.disjoint_left]; intro v hp hc
    simp only [neighborParentFinset] at hp; split_ifs at hp with hmem <;> [skip; simp at hp]
    simp only [Finset.mem_singleton] at hp; subst hp
    simp only [neighborChildFinset, Finset.mem_biUnion, Finset.mem_attach, true_and,
      Subtype.exists] at hc
    obtain ⟨a, _, hca⟩ := hc; split_ifs at hca with ha <;> [skip; simp at hca]
    simp only [Finset.mem_singleton, Subtype.mk.injEq] at hca
    have hlen := congrArg List.length hca
    have hpos : 0 < σ.val.length := List.length_pos_iff_ne_nil.2 hmem.1
    simp only [List.length_dropLast, List.length_append, List.length_singleton] at hlen; omega
  have hunion : (neighborFinsetOfBounded k σ).card =
      (neighborParentFinset σ).card + (neighborChildFinset k σ).card := by
    simpa [neighborFinsetOfBounded] using Finset.card_union_of_disjoint hdisj
  rw [hdeg, hunion]; congr 1
  · simp only [neighborParentFinset]
    by_cases hnil : σ.val = []
    · simp [hnil]
    · have hdrop_pre : σ.val.dropLast <+: σ.val :=
        ⟨[σ.val.getLast hnil], List.dropLast_append_getLast hnil⟩
      simp [hnil, hT σ.property hdrop_pre]
  · simp only [neighborChildFinset]
    refine Finset.card_bij (fun v hv ↦ v.val.getLast (by
        simp only [Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists] at hv
        obtain ⟨a, _, hca⟩ := hv; split_ifs at hca with ha <;> [skip; simp at hca]
        simp only [Finset.mem_singleton] at hca; subst hca; simp))
      (fun v hv ↦ ?_) (fun v₁ hv₁ v₂ hv₂ heq ↦ ?_) (fun a ha ↦ ?_)
    · simp only [Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists,
        Finset.mem_range] at hv
      obtain ⟨a, hak, hca⟩ := hv; split_ifs at hca with ha <;> [skip; simp at hca]
      simp only [Finset.mem_singleton] at hca; subst hca; simp [hak, ha]
    · simp only [Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists] at hv₁ hv₂
      obtain ⟨a₁, _, hc₁⟩ := hv₁; obtain ⟨a₂, _, hc₂⟩ := hv₂
      split_ifs at hc₁ with ha₁ <;> [skip; simp at hc₁]
      split_ifs at hc₂ with ha₂ <;> [skip; simp at hc₂]
      simp only [Finset.mem_singleton] at hc₁ hc₂; subst hc₁ hc₂
      simp only [List.getLast_append_singleton] at heq; subst heq; rfl
    · obtain ⟨hak, hmem⟩ := Finset.mem_filter.1 ha
      refine ⟨⟨σ.val ++ [a], hmem⟩, ?_, by simp⟩
      simp only [Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists, Finset.mem_range]
      exact ⟨a, Finset.mem_range.1 hak, by simp [hmem]⟩

/-- Every infinite path `f` through `T` canonically defines a ray in `prefixTreeGraph T` via its
initial segments `seqPrefix f n`. -/
def rayOfTreePath {T : Set (List ℕ)} {f : ℕ → ℕ} (hf : IsTreePath T f) : (prefixTreeGraph T).Ray :=
  ⟨fun n ↦ ⟨seqPrefix f n, hf n⟩, fun m n h ↦ by simpa using congrArg (fun u : T ↦ u.val.length) h,
    fun n ↦ Or.inl ⟨f n, seqPrefix_succ f n⟩⟩

private theorem ray_upward_succ {T : Set (List ℕ)} (r : (prefixTreeGraph T).Ray) {k : ℕ}
    (hk : ∃ a : ℕ, (r.val (k + 1)).val = (r.val k).val ++ [a]) :
    ∃ b : ℕ, (r.val (k + 2)).val = (r.val (k + 1)).val ++ [b] := by
  rcases r.adj (k + 1) with hb | ⟨b, hb⟩
  · exact hb
  · obtain ⟨a, ha⟩ := hk
    have hdrop : (r.val k).val = (r.val (k + 2)).val := by
      simpa [List.dropLast_append_of_ne_nil] using congrArg List.dropLast (ha.symm.trans hb)
    exact absurd (r.injective (Subtype.ext hdrop)) (by omega)

private theorem ray_upward_of_le {T : Set (List ℕ)} (r : (prefixTreeGraph T).Ray) {k m : ℕ}
    (hk : ∃ a : ℕ, (r.val (k + 1)).val = (r.val k).val ++ [a]) (hkm : k ≤ m) :
    ∃ a : ℕ, (r.val (m + 1)).val = (r.val m).val ++ [a] := by
  induction m, hkm using Nat.le_induction with
  | base => exact hk
  | succ _ _ ih => exact ray_upward_succ r ih

private theorem ray_exists_upward_le_length {T : Set (List ℕ)} (r : (prefixTreeGraph T).Ray) :
    ∃ k ≤ (r.val 0).val.length, ∃ a : ℕ, (r.val (k + 1)).val = (r.val k).val ++ [a] := by
  by_contra hnot; push Not at hnot
  have hdown : ∀ j ≤ (r.val 0).val.length, (r.val (j + 1)).val.length + 1 = (r.val j).val.length :=
    fun j hj ↦ (r.adj j).elim (fun ⟨a, ha⟩ ↦ False.elim (hnot j hj a ha))
      (fun ⟨a, ha⟩ ↦ by simpa using (congrArg List.length ha).symm)
  have hsum : ∀ j ≤ (r.val 0).val.length + 1, (r.val j).val.length + j = (r.val 0).val.length :=
      fun j hj ↦ by
    induction j with
    | zero => simp
    | succ j ih => have hstep := hdown j (by omega); have ih' := ih (by omega); omega
  have hzero := hsum (r.val 0).val.length (Nat.le_succ _)
  have hstepN := hdown (r.val 0).val.length le_rfl; omega

private def pathOfRay {T : Set (List ℕ)} (r : (prefixTreeGraph T).Ray) (i : ℕ) : ℕ :=
  ((r.val ((r.val 0).val.length + i + 1)).val[i]?).getD 0

private theorem isTreePath_pathOfRay {T : Set (List ℕ)} (hT : IsPrefixTree T)
    (r : (prefixTreeGraph T).Ray) : IsTreePath T (pathOfRay r) := by
  let N : ℕ := (r.val 0).val.length
  obtain ⟨k₀, hk₀N, hk₀⟩ := ray_exists_upward_le_length r
  have hup : ∀ d : ℕ, ∃ a : ℕ, (r.val (N + d + 1)).val = (r.val (N + d)).val ++ [a] := fun d ↦
    ray_upward_of_le r hk₀ (hk₀N.trans (Nat.le_add_right N d))
  have hlen : ∀ d : ℕ, (r.val (N + d)).val.length = (r.val N).val.length + d := fun d ↦ by
    induction d with
    | zero => simp
    | succ d ih =>
      obtain ⟨a, ha⟩ := hup d
      have h₁ : (r.val (N + (d + 1))).val = (r.val (N + d)).val ++ [a] := by
          simpa [Nat.add_assoc] using ha
      rw [h₁, List.length_append, List.length_singleton, ih, Nat.add_assoc]
  have hpref : ∀ {d₁ d₂ : ℕ}, d₁ ≤ d₂ → (r.val (N + d₁)).val <+: (r.val (N + d₂)).val := by
    intro d₁ d₂ hd
    induction d₂, hd using Nat.le_induction with
    | base => exact List.prefix_refl _
    | succ d _ ih =>
      obtain ⟨a, ha⟩ := hup d
      have h₁ : (r.val (N + (d + 1))).val = (r.val (N + d)).val ++ [a] := by
          simpa [Nat.add_assoc] using ha
      rw [h₁]; exact ih.trans (List.prefix_append _ _)
  intro n
  have hseq_eq : seqPrefix (pathOfRay r) n = (r.val (N + n)).val.take n := by
    have hn_le : n ≤ (r.val (N + n)).val.length := by rw [hlen n]; omega
    apply List.ext_getElem (by simp [List.length_take_of_le hn_le]); intro i hi₁ hi₂
    rw [getElem_seqPrefix, List.getElem_take]; simp only [length_seqPrefix] at hi₁
    have hpre_in : (r.val (N + (i + 1))).val <+: (r.val (N + n)).val := hpref (by omega)
    have hi_lt' : i < (r.val (N + i + 1)).val.length := by
      have h₁ := hlen (i + 1); simp only [← Nat.add_assoc] at h₁; omega
    change ((r.val (N + i + 1)).val[i]?).getD 0 = (r.val (N + n)).val[i]
    rw [List.getElem?_eq_getElem hi_lt', Option.getD_some]
    rcases hpre_in with ⟨s, hs⟩
    have hs' : (r.val (N + i + 1)).val ++ s = (r.val (N + n)).val := by
        simpa [Nat.add_assoc] using hs
    have hget : ((r.val (N + i + 1)).val ++ s)[i]'(by simp; omega) = (r.val (N + i + 1)).val[i] :=
      List.getElem_append_left hi_lt'
    simp only [hs'] at hget; exact hget.symm
  rw [hseq_eq]; exact hT (r.val (N + n)).property (List.take_prefix n _)

/-- **Computable Ray-to-Path Extraction.** In any prefix tree `T`, every ray `r` of
`prefixTreeGraph T` whose vertex sequence `n ↦ (r.1 n).1` is computable induces a computable
infinite path `f : ℕ → ℕ` through `T`. -/
theorem exists_computable_isTreePath_of_computable_ray {T : Set (List ℕ)} (hT : IsPrefixTree T)
    (r : (prefixTreeGraph T).Ray) (hr : Computable (fun n : ℕ ↦ (r.val n).val)) :
    ∃ f : ℕ → ℕ, Computable f ∧ IsTreePath T f := by
  have hidx : Computable (fun i : ℕ ↦ (r.val 0).val.length + i + 1) :=
    (_root_.Primrec.succ.comp (_root_.Primrec.nat_add.comp (_root_.Primrec.const
        (r.val 0).val.length)
      _root_.Primrec.id)).to_comp
  have hget : Computable (fun i : ℕ ↦ (r.val ((r.val 0).val.length + i + 1)).val[i]?) :=
    _root_.Primrec.list_getElem?.to_comp.comp (hr.comp hidx) Computable.id
  exact ⟨pathOfRay r, Computable.option_getD hget (Computable.const 0), isTreePath_pathOfRay hT r⟩

/-- Every ray in `prefixTreeGraph T` (for a prefix tree `T`) induces an infinite path through
`T`. -/
theorem exists_isTreePath_of_ray {T : Set (List ℕ)} (hT : IsPrefixTree T)
    (r : (prefixTreeGraph T).Ray) : ∃ f : ℕ → ℕ, IsTreePath T f :=
  ⟨pathOfRay r, isTreePath_pathOfRay hT r⟩


/-! ### The Kleene tree graph and its highly computable realization on `ℕ` -/


/-- The rooted prefix-tree graph on `Computability.kleeneTree`. -/
def kleeneTreeGraph : SimpleGraph kleeneTree := prefixTreeGraph kleeneTree

theorem kleeneTreeGraph_def : kleeneTreeGraph = prefixTreeGraph kleeneTree := by rfl

@[simp, grind =]
theorem kleeneTreeGraph_adj {u v : kleeneTree} :
    kleeneTreeGraph.Adj u v ↔
        (∃ a : ℕ, v.val = u.val ++ [a]) ∨ (∃ a : ℕ, u.val = v.val ++ [a]) := Iff.rfl

/-- `Computability.kleeneTreeGraph` is a tree. -/
theorem isTree_kleeneTreeGraph : kleeneTreeGraph.IsTree :=
  isTree_prefixTreeGraph isPrefixTree_kleeneTree nil_mem_kleeneTree

/-- `Computability.kleeneTreeGraph` is locally finite (with maximum degree at most `3`). -/
noncomputable instance instLocallyFiniteKleeneTreeGraph : kleeneTreeGraph.LocallyFinite := by
  rw [kleeneTreeGraph_def]; exact locallyFinitePrefixTreeGraph kleeneTree_subset_boundedStrings

/-- Exact vertex-degree formula in `Computability.kleeneTreeGraph`. -/
theorem degree_kleeneTreeGraph (σ : kleeneTree) :
    kleeneTreeGraph.degree σ = (if σ.val = [] then 0 else 1) +
      ((Finset.range 2).filter fun a ↦ σ.val ++ [a] ∈ kleeneTree).card := by
  let instLF : (prefixTreeGraph kleeneTree).LocallyFinite :=
    locallyFinitePrefixTreeGraph kleeneTree_subset_boundedStrings
  have hdeg : kleeneTreeGraph.degree σ = (prefixTreeGraph kleeneTree).degree σ := by
    rw [← SimpleGraph.card_neighborSet_eq_degree, ← SimpleGraph.card_neighborSet_eq_degree]
    exact Fintype.card_congr (Equiv.refl _)
  rw [hdeg]; exact degree_prefixTreeGraph isPrefixTree_kleeneTree kleeneTree_subset_boundedStrings σ

/-- `Computability.kleeneTreeGraph` admits at least one infinite ray. -/
theorem nonempty_ray_kleeneTreeGraph : Nonempty kleeneTreeGraph.Ray :=
  let ⟨_, hf⟩ := exists_isTreePath_kleeneTree; ⟨rayOfTreePath hf⟩

/-- **Zero Computable Rays in `kleeneTreeGraph`.** No ray in `kleeneTreeGraph` has a computable
vertex sequence `n ↦ (r.1 n).1`. -/
theorem not_computable_ray_kleeneTreeGraph (r : kleeneTreeGraph.Ray) :
    ¬ Computable (fun n : ℕ ↦ (r.val n).val) := fun hr ↦
  let ⟨_, hf_comp, hf_path⟩ :=
    exists_computable_isTreePath_of_computable_ray isPrefixTree_kleeneTree r hr
  not_computable_of_isTreePath_kleeneTree hf_path hf_comp

private def kleeneCodeBool (m : ℕ) : Bool := kleeneTreeBool (ofNat (List ℕ) m)

private theorem primrec_kleeneCodeBool : _root_.Primrec kleeneCodeBool :=
  primrec_kleeneTreeBool.comp (_root_.Primrec.ofNat (List ℕ))

private theorem kleeneCodeBool_eq_true_iff {m : ℕ} :
    kleeneCodeBool m = true ↔ ofNat (List ℕ) m ∈ kleeneTree := kleeneTreeBool_eq_true_iff

private theorem infinite_kleeneCodeSet : {m : ℕ | kleeneCodeBool m = true}.Infinite :=
  Set.infinite_of_injective_forall_mem (f := fun u : kleeneTree ↦ encode u.val)
    (fun _ _ h ↦ Subtype.ext (encode_injective h))
    (fun u ↦ by rw [Set.mem_ofPred_eq, kleeneCodeBool_eq_true_iff, ofNat_encode]; exact u.property)

private theorem kleeneCodeBool_zero_exists : ∃ m : ℕ, kleeneCodeBool m = true :=
  ⟨encode ([] : List ℕ), by rw [kleeneCodeBool_eq_true_iff, ofNat_encode]; exact nil_mem_kleeneTree⟩

private theorem kleeneCodeBool_next_exists (x : ℕ) :
    ∃ d : ℕ, kleeneCodeBool (x + 1 + d) = true := by
  have hex : ∃ y ∈ {m : ℕ | kleeneCodeBool m = true}, x + 1 ≤ y := by
    by_contra hnot; push Not at hnot
    exact infinite_kleeneCodeSet ((Set.finite_Iio (x + 1)).subset fun y hy ↦ hnot y hy)
  obtain ⟨y, hy, hxy⟩ := hex; exact ⟨y - (x + 1), by rwa [Nat.add_sub_cancel' hxy]⟩

private noncomputable def kleeneCodeEnumVal : ℕ → ℕ
  | 0 => Nat.find kleeneCodeBool_zero_exists
  | n + 1 => let x := kleeneCodeEnumVal n; x + 1 + Nat.find (kleeneCodeBool_next_exists x)

private theorem computable_kleeneCodeEnumVal : Computable kleeneCodeEnumVal := by
  have hc : Computable (fun p : ℕ × ℕ ↦ kleeneCodeBool (p.1 + 1 + p.2)) :=
    primrec_kleeneCodeBool.to_comp.comp (_root_.Primrec.nat_add.to_comp.comp
      (_root_.Primrec.succ.to_comp.comp Computable.fst) Computable.snd)
  have hnext : Computable (fun x : ℕ ↦ x + 1 + Nat.find (kleeneCodeBool_next_exists x)) :=
    _root_.Primrec.nat_add.to_comp.comp (_root_.Primrec.succ.to_comp.comp Computable.id)
      (computable_nat_find hc kleeneCodeBool_next_exists)
  have hstep : Computable₂ (fun (_ : ℕ) (q : ℕ × ℕ) ↦
      q.2 + 1 + Nat.find (kleeneCodeBool_next_exists q.2)) :=
    hnext.comp (Computable.snd.comp Computable.snd)
  refine (Computable.nat_rec Computable.id
    (Computable.const (Nat.find kleeneCodeBool_zero_exists)) hstep).of_eq fun n ↦ ?_
  simp only [id_eq]; induction n with
  | zero => rfl
  | succ _ ih => exact congrArg (fun x ↦ x + 1 + Nat.find (kleeneCodeBool_next_exists x)) ih

private theorem kleeneCodeEnumVal_mem (n : ℕ) :
    ofNat (List ℕ) (kleeneCodeEnumVal n) ∈ kleeneTree := by
  rw [← kleeneCodeBool_eq_true_iff]; cases n with
  | zero => exact Nat.find_spec kleeneCodeBool_zero_exists
  | succ n => exact Nat.find_spec (kleeneCodeBool_next_exists (kleeneCodeEnumVal n))

private theorem strictMono_kleeneCodeEnumVal : StrictMono kleeneCodeEnumVal :=
  strictMono_nat_of_lt_succ fun n ↦ by simp [kleeneCodeEnumVal]; omega

private theorem mem_range_kleeneCodeEnumVal_of_mem {m : ℕ} (hm : kleeneCodeBool m = true) :
    ∃ n : ℕ, kleeneCodeEnumVal n = m := by
  classical
  have h0_le : kleeneCodeEnumVal 0 ≤ m := Nat.find_min' kleeneCodeBool_zero_exists hm
  let S : Finset ℕ := (Finset.range (m + 1)).filter fun n ↦ kleeneCodeEnumVal n ≤ m
  obtain ⟨n, hnS, hmax⟩ := Finset.exists_max_image S (fun k ↦ k)
    ⟨0, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), h0_le⟩⟩
  rcases eq_or_lt_of_le (Finset.mem_filter.1 hnS).2 with rfl | hlt
  · exact ⟨n, rfl⟩
  · exfalso
    have hd : kleeneCodeBool (kleeneCodeEnumVal n + 1 + (m - (kleeneCodeEnumVal n + 1))) = true :=
      by rwa [Nat.add_sub_cancel' hlt]
    have hfind_le := Nat.find_min' (kleeneCodeBool_next_exists (kleeneCodeEnumVal n)) hd
    have hsucc_le : kleeneCodeEnumVal (n + 1) ≤ m := by simp only [kleeneCodeEnumVal]; omega
    have hid_le : n + 1 ≤ kleeneCodeEnumVal (n + 1) := strictMono_kleeneCodeEnumVal.id_le (n + 1)
    have hle_n := hmax (n + 1) (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hsucc_le⟩)
    omega

/-- Canonical computable bijection `ℕ ≃ kleeneTree` enumerating the Kleene binary tree in
increasing Gödel code order on `List ℕ`. -/
noncomputable def kleeneTreeEnum : ℕ ≃ kleeneTree :=
  Equiv.ofBijective (fun n ↦ ⟨ofNat (List ℕ) (kleeneCodeEnumVal n), kleeneCodeEnumVal_mem n⟩)
    ⟨fun _ _ h ↦ strictMono_kleeneCodeEnumVal.injective
      ((Denumerable.eqv (List ℕ)).symm.injective (congrArg Subtype.val h)),
     fun u ↦ by
       obtain ⟨n, hn⟩ := mem_range_kleeneCodeEnumVal_of_mem (m := encode u.val)
         (by rw [kleeneCodeBool_eq_true_iff, ofNat_encode]; exact u.property)
       exact ⟨n, Subtype.ext (by dsimp only; rw [hn, ofNat_encode])⟩⟩

/-- Evaluating `kleeneTreeEnum` to `List ℕ` is total computable. -/
theorem computable_val_kleeneTreeEnum : Computable (fun n : ℕ ↦ (kleeneTreeEnum n).val) :=
  (Computable.ofNat (List ℕ)).comp computable_kleeneCodeEnumVal

/-- The inverse of `kleeneTreeEnum` extended by `0` outside `kleeneTree` is total computable. -/
theorem computable_symm_kleeneTreeEnum :
    Computable (fun σ : List ℕ ↦ if h : σ ∈ kleeneTree then kleeneTreeEnum.symm ⟨σ, h⟩ else 0) := by
  let c : List ℕ × ℕ → Bool := fun p ↦
    (!kleeneTreeBool p.1) || decide ((kleeneTreeEnum p.2).val = p.1)
  have hex : ∀ σ : List ℕ, ∃ n : ℕ, c (σ, n) = true := fun σ ↦ by
    by_cases hσ : σ ∈ kleeneTree
    · refine ⟨kleeneTreeEnum.symm ⟨σ, hσ⟩, Bool.or_eq_true_iff.2 (Or.inr (decide_eq_true ?_))⟩
      exact congrArg Subtype.val (kleeneTreeEnum.apply_symm_apply ⟨σ, hσ⟩)
    · have hbf : kleeneTreeBool σ = false :=
        Bool.eq_false_iff.2 (mt kleeneTreeBool_eq_true_iff.1 hσ)
      exact ⟨0, by simp [c, hbf]⟩
  have hc : Computable c :=
    _root_.Primrec.or.to_comp.comp
      ((_root_.Primrec.not.comp (primrec_kleeneTreeBool.comp _root_.Primrec.fst)).to_comp)
      (_root_.Primrec.eq.decide.to_comp.comp
        (computable_val_kleeneTreeEnum.comp Computable.snd) Computable.fst)
  refine (computable_nat_find hc hex).of_eq fun σ ↦ ?_
  let k : ℕ := Nat.find (hex σ)
  change k = if h : σ ∈ kleeneTree then kleeneTreeEnum.symm ⟨σ, h⟩ else 0
  by_cases hσ : σ ∈ kleeneTree
  · have hbt : kleeneTreeBool σ = true := kleeneTreeBool_eq_true_iff.2 hσ
    have hspec : c (σ, k) = true := Nat.find_spec (hex σ)
    simp only [c, hbt, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hspec
    have hrhs : (if h : σ ∈ kleeneTree then kleeneTreeEnum.symm ⟨σ, h⟩ else 0) =
        kleeneTreeEnum.symm ⟨σ, hσ⟩ := by simp [hσ]
    rw [hrhs]
    have hsymm : (kleeneTreeEnum (kleeneTreeEnum.symm ⟨σ, hσ⟩)).val = σ :=
      congrArg Subtype.val (kleeneTreeEnum.apply_symm_apply ⟨σ, hσ⟩)
    exact kleeneTreeEnum.injective (Subtype.ext (hspec.trans hsymm.symm))
  · have hbf : kleeneTreeBool σ = false := Bool.eq_false_iff.2 (mt kleeneTreeBool_eq_true_iff.1 hσ)
    have hrhs : (if h : σ ∈ kleeneTree then kleeneTreeEnum.symm ⟨σ, h⟩ else 0) = 0 := by simp [hσ]
    rw [hrhs]; exact Nat.eq_zero_of_le_zero (Nat.find_min' (hex σ) (by simp [c, hbf]))

/-- Isomorphic realization of `Computability.kleeneTreeGraph` on vertex set `ℕ` via pullback along
`Computability.kleeneTreeEnum`. -/
noncomputable def kleeneTreeNatGraph : SimpleGraph ℕ := kleeneTreeGraph.comap kleeneTreeEnum

theorem kleeneTreeNatGraph_def : kleeneTreeNatGraph = kleeneTreeGraph.comap kleeneTreeEnum := by rfl

@[simp, grind =]
theorem kleeneTreeNatGraph_adj {m n : ℕ} :
    kleeneTreeNatGraph.Adj m n ↔ kleeneTreeGraph.Adj (kleeneTreeEnum m) (kleeneTreeEnum n) :=
  Iff.rfl

/-- Graph isomorphism between `kleeneTreeNatGraph` on `ℕ` and `kleeneTreeGraph` on `kleeneTree`. -/
noncomputable def kleeneTreeNatGraphIso : kleeneTreeNatGraph ≃g kleeneTreeGraph :=
  SimpleGraph.Iso.comap kleeneTreeEnum kleeneTreeGraph

/-- `Computability.kleeneTreeNatGraph` is a tree on `ℕ`. -/
theorem isTree_kleeneTreeNatGraph : kleeneTreeNatGraph.IsTree := by
  refine ⟨(SimpleGraph.connected_iff _).2 ⟨fun m n ↦ ?_, ⟨0⟩⟩, fun _ c hc ↦
    isTree_kleeneTreeGraph.isAcyclic (c.map kleeneTreeNatGraphIso.toHom)
      (hc.map kleeneTreeNatGraphIso.injective)⟩
  obtain ⟨p⟩ := isTree_kleeneTreeGraph.connected.preconnected (kleeneTreeEnum m) (kleeneTreeEnum n)
  exact ⟨(p.map kleeneTreeNatGraphIso.symm.toHom).copy
    (kleeneTreeNatGraphIso.symm_apply_apply m) (kleeneTreeNatGraphIso.symm_apply_apply n)⟩

/-- `Computability.kleeneTreeNatGraph` is locally finite. -/
noncomputable instance instLocallyFiniteKleeneTreeNatGraph : kleeneTreeNatGraph.LocallyFinite :=
  fun n ↦ Fintype.ofEquiv _ (kleeneTreeNatGraphIso.mapNeighborSet n).symm

/-- Adjacency in `Computability.kleeneTreeNatGraph` is a computable binary relation on `ℕ`. -/
theorem computablePred_kleeneTreeNatGraph_adj :
    ComputablePred (fun p : ℕ × ℕ ↦ kleeneTreeNatGraph.Adj p.1 p.2) := by
  have hb : Computable (fun p : ℕ × ℕ ↦
      prefixStepBool ((kleeneTreeEnum p.1).val, (kleeneTreeEnum p.2).val)) :=
    primrec_prefixStepBool.to_comp.comp
      ((computable_val_kleeneTreeEnum.comp Computable.fst).pair
        (computable_val_kleeneTreeEnum.comp Computable.snd))
  exact ComputablePred.computable_iff.2 ⟨_, hb, funext fun _ ↦ propext
    (prefixStepBool_eq_true_iff.trans
      (kleeneTreeGraph_adj.symm.trans kleeneTreeNatGraph_adj.symm)).symm⟩

/-- The vertex-degree function `n ↦ kleeneTreeNatGraph.degree n` is total computable. -/
theorem computable_degree_kleeneTreeNatGraph :
    Computable (fun n : ℕ ↦ kleeneTreeNatGraph.degree n) := by
  let degList : List ℕ → ℕ := fun σ ↦ cond (decide (σ = [])) 0 1 +
    cond (kleeneTreeBool (σ ++ [0])) 1 0 + cond (kleeneTreeBool (σ ++ [1])) 1 0
  have hdegList : _root_.Primrec degList := by
    have hroot : _root_.Primrec (fun σ : List ℕ ↦ cond (decide (σ = [])) (0 : ℕ) 1) :=
      _root_.Primrec.cond
        (_root_.Primrec.eq.decide.comp _root_.Primrec.id (_root_.Primrec.const ([] : List ℕ)))
        (_root_.Primrec.const 0) (_root_.Primrec.const 1)
    have hchild : ∀ a : ℕ,
        _root_.Primrec (fun σ : List ℕ ↦ cond (kleeneTreeBool (σ ++ [a])) (1 : ℕ) 0) := fun a ↦
      _root_.Primrec.cond (primrec_kleeneTreeBool.comp (_root_.Primrec.list_append.comp
        _root_.Primrec.id (_root_.Primrec.const [a]))) (_root_.Primrec.const 1)
        (_root_.Primrec.const 0)
    exact _root_.Primrec.nat_add.comp (_root_.Primrec.nat_add.comp hroot (hchild 0)) (hchild 1)
  refine (hdegList.to_comp.comp computable_val_kleeneTreeEnum).of_eq fun n ↦ ?_
  have hiso_deg : kleeneTreeNatGraph.degree n = kleeneTreeGraph.degree (kleeneTreeEnum n) := by
    rw [← SimpleGraph.card_neighborSet_eq_degree, ← SimpleGraph.card_neighborSet_eq_degree]
    exact Fintype.card_congr (kleeneTreeNatGraphIso.mapNeighborSet n)
  rw [hiso_deg, degree_kleeneTreeGraph, card_filter_range_two]
  let σ : List ℕ := (kleeneTreeEnum n).val
  change degList σ = (if σ = [] then 0 else 1) +
    ((if σ ++ [0] ∈ kleeneTree then 1 else 0) + (if σ ++ [1] ∈ kleeneTree then 1 else 0))
  dsimp only [degList]
  have hr : cond (decide (σ = [])) 0 1 = if σ = [] then 0 else 1 := by
    by_cases h : σ = [] <;> simp [h]
  have hc : ∀ a : ℕ,
      cond (kleeneTreeBool (σ ++ [a])) 1 0 = if σ ++ [a] ∈ kleeneTree then 1 else 0 := fun a ↦ by
    cases h : kleeneTreeBool (σ ++ [a])
    · have hnot : σ ++ [a] ∉ kleeneTree := fun hm ↦
        Bool.false_ne_true (h.symm.trans (kleeneTreeBool_eq_true_iff.2 hm))
      simp only [hnot, ↓reduceIte]; rfl
    · simp only [kleeneTreeBool_eq_true_iff.1 h, ↓reduceIte]; rfl
  rw [hr, hc 0, hc 1, Nat.add_assoc]

/-- `Computability.kleeneTreeNatGraph` admits at least one infinite ray. -/
theorem nonempty_ray_kleeneTreeNatGraph : Nonempty kleeneTreeNatGraph.Ray :=
  let ⟨r⟩ := nonempty_ray_kleeneTreeGraph; ⟨kleeneTreeNatGraphIso.symm.mapRay r⟩

/-- **Effective Failure of König's Infinity Lemma on Highly Computable Trees.** Although
`kleeneTreeNatGraph` is an infinite locally finite tree on `ℕ` with computable adjacency,
computable vertex degrees, and at least one infinite ray, no ray `r : kleeneTreeNatGraph.Ray`
is computable. -/
theorem not_computable_ray_kleeneTreeNatGraph (r : kleeneTreeNatGraph.Ray) : ¬ Computable r.val :=
  fun hr ↦ not_computable_ray_kleeneTreeGraph (kleeneTreeNatGraphIso.mapRay r)
    (computable_val_kleeneTreeEnum.comp hr)


end Computability

end
