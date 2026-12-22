/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.Semigroup.InversePresentation
public import Mathlib.Combinatorics.SimpleGraph.Subgraph

import TauCeti.GroupTheory.FreeGroup.GeodesicEdges

/-!
# Munn Trees and the Scheiblich–Munn Theorem for Free Inverse Monoids

Munn trees of signed words and of `FreeInverseMonoid α`, Cayley word walks, the faithful embedding
into `InverseSemigroup.ExelMonoid (FreeGroup α)` via Scheiblich's normal form, the Scheiblich–Munn
word-problem theorem, $F$-inverse/idempotent structure, and geodesic visit decompositions.

## Main declarations

- **Cayley graph**: `PaperLib.FreeGroup.cayleyGraph`, `PaperLib.FreeGroup.letterEdge`,
  `PaperLib.FreeGroup.cayleySym2OfEdge`, `PaperLib.FreeGroup.cayleySym2OfEdge_injective`,
  `PaperLib.FreeGroup.mem_edgeSet_cayleyGraph_iff`.
- **Word walks & Munn trees**: `PaperLib.FreeInverseMonoid.munnVertsWord`,
  `PaperLib.FreeInverseMonoid.munnEdgesWord`, `PaperLib.FreeInverseMonoid.munnSubgraphWord`,
  `PaperLib.FreeInverseMonoid.mem_munnEdgesWord_iff_verts`,
  `PaperLib.FreeInverseMonoid.letterEdge_one_mem_munnEdgesWord_iff`,
  `PaperLib.FreeInverseMonoid.mk_singleton_mem_munnVertsWord_iff_exists_isReduced`,
  `PaperLib.FreeInverseMonoid.munnEdgesWord_subset_of_isReduced`,
  `PaperLib.FreeInverseMonoid.munnVertsWord_subset_of_isReduced`,
  `PaperLib.FreeInverseMonoid.isInduced_munnSubgraphWord`,
  `PaperLib.FreeInverseMonoid.munnSubgraphWord_eq_iff_munnEdgesWord_eq`,
  `PaperLib.FreeInverseMonoid.munnEdgesWord_eq_iff_munnVertsWord_eq`.
- **Scheiblich–Munn & Exel**: `PaperLib.ExelMonoid.instInverseMonoid`,
  `PaperLib.FreeInverseMonoid.toExelMonoid`,
  `PaperLib.FreeInverseMonoid.toExelMonoid_injective`,
  `PaperLib.FreeInverseMonoid.mk_ofList_eq_iff_munnVerts`,
  `PaperLib.FreeInverseMonoid.mk_ofList_eq_iff_munnEdges`,
  `PaperLib.FreeInverseMonoid.mk_ofList_eq_iff_munnSubgraph`,
  `PaperLib.FreeInverseMonoid.munnVerts`, `PaperLib.FreeInverseMonoid.munnEdges`,
  `PaperLib.FreeInverseMonoid.munnSubgraph`, `PaperLib.FreeInverseMonoid.ext_munnEdges`,
  `PaperLib.FreeInverseMonoid.naturalLE_iff`, `PaperLib.FreeInverseMonoid.minGroupCon_iff`,
  `PaperLib.FreeInverseMonoid.isFInverse`.
- **Idempotents & visits**: `PaperLib.FreeInverseMonoid.isIdempotentElem_iff_toFreeGroup_eq_one`,
  `PaperLib.FreeInverseMonoid.even_length_of_isIdempotentElem`,
  `PaperLib.FreeInverseMonoid.exists_firstVisit_singleton`,
  `PaperLib.FreeInverseMonoid.exists_firstVisit_isReduced`,
  `PaperLib.FreeInverseMonoid.exists_lastVisit_isReduced`.

## References

- W. D. Munn, *Free inverse semigroups*, Proc. London Math. Soc. (3) **29** (1974), 385–404,
  `doi:10.1112/plms/s3-29.3.385`.
- H. E. Scheiblich, *Free inverse semigroups*, Proc. Amer. Math. Soc. **38** (1973), 1–7,
  `doi:10.1090/s0002-9939-1973-0310093-1`.
- R. Exel, *Partial actions of groups and actions of inverse semigroups*, Proc. Amer. Math.
  Soc. **126** (1998), 3481–3494, `doi:10.1090/s0002-9939-98-04575-4`.
- M. V. Lawson, *Inverse Semigroups: The Theory of Partial Symmetries*, World Scientific, 1998,
  ISBN `981-02-3316-7`, `doi:10.1142/3645`.
- J. M. Howie, *Fundamentals of Semigroup Theory*, Oxford University Press, 1995,
  ISBN `0-19-851194-9`, `doi:10.1093/oso/9780198511946.001.0001`.
* Tara Macalister Brough, Marianne Johnson, Mark Kambites, Carl-Fredrik Nyberg-Brodda, *Free
  inverse monoids are co-context-free*, arXiv:2511.00566 (2025) (source licensed under CC BY
  4.0).
-/

public section

namespace PaperLib

/-! ### 1. Right Cayley Graph of `FreeGroup α` and Positive-Oriented Edges -/
namespace FreeGroup
section CayleyGraph

private lemma mk_singleton_false {α : Type*} (a : α) :
    FreeGroup.mk [(a, false)] = (FreeGroup.of a)⁻¹ := by
  simp only [FreeGroup.of, FreeGroup.inv_mk, FreeGroup.invRev, List.map_cons, Bool.not_true,
    List.map_nil, List.reverse_cons, List.reverse_nil, List.nil_append]

/-- The undirected right Cayley graph of `FreeGroup α` with respect to the free generating set. -/
@[expose] def cayleyGraph (α : Type*) : SimpleGraph (FreeGroup α) where
  Adj g h := ∃ s : α × Bool, h = g * FreeGroup.mk [s]
  symm := ⟨fun g h ⟨s, hs⟩ ↦ hs ▸ ⟨(s.1, !s.2), by
    rw [← FreeGroup.inv_mk_singleton, mul_inv_cancel_right]⟩⟩
  loopless := ⟨fun g ⟨s, hs⟩ ↦ by
    have h1 : FreeGroup.mk [s] = 1 := mul_left_cancel (hs.symm.trans (mul_one g).symm)
    rcases s with ⟨a, _ | _⟩
    · exact FreeGroup.of_ne_one a (inv_eq_one.mp (by simpa only [FreeGroup.of, FreeGroup.inv_mk,
        FreeGroup.invRev, List.map_cons, Bool.not_true, List.map_nil, List.reverse_cons,
        List.reverse_nil, List.nil_append] using h1))
    · exact FreeGroup.of_ne_one a h1⟩

lemma cayleyGraph_def (α : Type*) : cayleyGraph α =
    { Adj := fun g h ↦ ∃ s, h = g * FreeGroup.mk [s], symm := (cayleyGraph α).symm
      loopless := (cayleyGraph α).loopless } := rfl

variable {α : Type*}

theorem cayleyGraph_adj {g h : FreeGroup α} :
    (cayleyGraph α).Adj g h ↔ ∃ s : α × Bool, h = g * FreeGroup.mk [s] := Iff.rfl

/-- Every vertex `g` is adjacent in `cayleyGraph α` to `g * FreeGroup.mk [s]`. -/
theorem cayleyGraph_adj_mul_mk_singleton (g : FreeGroup α) (s : α × Bool) :
    (cayleyGraph α).Adj g (g * FreeGroup.mk [s]) := ⟨s, rfl⟩

/-- Left multiplication in `FreeGroup α` preserves adjacency in `cayleyGraph α`. -/
theorem cayleyGraph_adj_mul_left {k g h : FreeGroup α} :
    (cayleyGraph α).Adj (k * g) (k * h) ↔ (cayleyGraph α).Adj g h := by
  simp only [cayleyGraph_adj, mul_assoc, mul_right_inj]

/-- The positive-oriented Cayley edge `(y', a) : FreeGroup α × α` traversed when reading `x` at `y`,
joining `y'` and `y' * FreeGroup.of a`. -/
@[expose] def letterEdge (y : FreeGroup α) (x : α × Bool) : FreeGroup α × α :=
  (if x.2 then y else y * FreeGroup.mk [x], x.1)

lemma letterEdge_def (y : FreeGroup α) (x : α × Bool) :
    letterEdge y x = (if x.2 then y else y * FreeGroup.mk [x], x.1) := rfl

@[simp, grind =] lemma letterEdge_true (y : FreeGroup α) (a : α) :
    letterEdge y (a, true) = (y, a) := rfl

@[simp, grind =] lemma letterEdge_false (y : FreeGroup α) (a : α) :
    letterEdge y (a, false) = (y * (FreeGroup.of a)⁻¹, a) := by
  simp only [letterEdge_def, Bool.false_eq_true, ↓reduceIte, mk_singleton_false]

@[simp, grind =] lemma letterEdge_snd (y : FreeGroup α) (x : α × Bool) :
    (letterEdge y x).2 = x.1 := rfl

@[simp, grind =] lemma letterEdge_mul_left (g y : FreeGroup α) (x : α × Bool) :
    letterEdge (g * y) x = (g * (letterEdge y x).1, (letterEdge y x).2) := by
  rcases x with ⟨a, _ | _⟩ <;> simp only [letterEdge_false, letterEdge_true, mul_assoc]

/-- Stepping across `x` and reading the formal inverse `(x.1, !x.2)` traverses the same edge. -/
lemma letterEdge_mul_mk_singleton_not (y : FreeGroup α) (x : α × Bool) :
    letterEdge (y * FreeGroup.mk [x]) (x.1, !x.2) = letterEdge y x := by
  rcases x with ⟨a, _ | _⟩
  · simp only [Bool.not_false, letterEdge_true, letterEdge_false, mk_singleton_false]
  · simp only [Bool.not_true, show FreeGroup.mk [(a, true)] = FreeGroup.of a from rfl,
      letterEdge_false, letterEdge_true, mul_inv_cancel_right]

/-- The unordered pair of endpoints `s(e.1, e.1 * FreeGroup.of e.2)` of `e : FreeGroup α × α`. -/
@[expose] def cayleySym2OfEdge (e : FreeGroup α × α) : Sym2 (FreeGroup α) :=
  s(e.1, e.1 * FreeGroup.of e.2)

lemma cayleySym2OfEdge_def (e : FreeGroup α × α) :
    cayleySym2OfEdge e = s(e.1, e.1 * FreeGroup.of e.2) := rfl

@[simp, grind =] lemma cayleySym2OfEdge_mk (y : FreeGroup α) (a : α) :
    cayleySym2OfEdge (y, a) = s(y, y * FreeGroup.of a) := rfl

/-- The unordered endpoints of `letterEdge y x` are `y` and `y * FreeGroup.mk [x]`. -/
@[simp, grind =] theorem cayleySym2OfEdge_letterEdge (y : FreeGroup α) (x : α × Bool) :
    cayleySym2OfEdge (letterEdge y x) = s(y, y * FreeGroup.mk [x]) := by
  rcases x with ⟨a, _ | _⟩
  · rw [letterEdge_false, cayleySym2OfEdge_mk, inv_mul_cancel_right, mk_singleton_false,
      Sym2.eq_swap]
  · rfl

/-- Positive-oriented Cayley edges inject into unordered vertex pairs `Sym2 (FreeGroup α)`. -/
theorem cayleySym2OfEdge_injective : Function.Injective (cayleySym2OfEdge (α := α)) := by
  rintro ⟨y₁, a₁⟩ ⟨y₂, a₂⟩ h
  simp only [cayleySym2OfEdge_mk, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
  rcases h with ⟨rfl, ha⟩ | ⟨rfl, ha⟩
  · exact Prod.ext rfl (FreeGroup.of_injective (mul_left_cancel ha))
  · have hmul : FreeGroup.mk [(a₂, true), (a₁, true)] = FreeGroup.mk [] :=
      (mul_left_cancel (by simpa only [mul_assoc, mul_one] using ha) :
        FreeGroup.of a₂ * FreeGroup.of a₁ = 1).trans FreeGroup.one_eq_mk
    have hred : FreeGroup.IsReduced [(a₂, true), (a₁, true)] :=
      FreeGroup.isReduced_cons_cons.mpr ⟨fun _ ↦ rfl, FreeGroup.IsReduced.singleton⟩
    nomatch hred.eq_of_mk_eq FreeGroup.IsReduced.nil hmul

/-- Adjacency in `cayleyGraph α` holds iff `s(g, h)` comes from a positive-oriented edge. -/
theorem adj_cayleyGraph_iff_exists_cayleySym2OfEdge {g h : FreeGroup α} :
    (cayleyGraph α).Adj g h ↔ ∃ e : FreeGroup α × α, s(g, h) = cayleySym2OfEdge e := by
  refine ⟨fun ⟨s, hs⟩ ↦ hs ▸ ⟨letterEdge g s, (cayleySym2OfEdge_letterEdge g s).symm⟩, ?_⟩
  rintro ⟨⟨y, a⟩, hs⟩
  simp only [cayleySym2OfEdge_mk, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hs
  rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨(a, true), rfl⟩
  · exact ⟨(a, false), by rw [mk_singleton_false, mul_inv_cancel_right]⟩

/-- Membership in `(cayleyGraph α).edgeSet` is parameterized by `cayleySym2OfEdge`. -/
theorem mem_edgeSet_cayleyGraph_iff {z : Sym2 (FreeGroup α)} :
    z ∈ (cayleyGraph α).edgeSet ↔ ∃ e : FreeGroup α × α, cayleySym2OfEdge e = z :=
  Sym2.ind (fun _ _ ↦ (SimpleGraph.mem_edgeSet _).trans
    (adj_cayleyGraph_iff_exists_cayleySym2OfEdge.trans (exists_congr fun _ ↦ eq_comm))) z

end CayleyGraph
end FreeGroup

/-! ### 2. Word Walks and Munn Trees of Signed Words -/

namespace FreeInverseMonoid
section WordWalks
open _root_.FreeInverseMonoid
variable {α : Type*}

/-- Vertices in `FreeGroup α` visited in order starting at `g` and reading `w`. -/
@[expose] def wordWalkVertsFrom (g : FreeGroup α) : List (α × Bool) → List (FreeGroup α)
  | [] => [g]
  | s :: w => g :: wordWalkVertsFrom (g * FreeGroup.mk [s]) w

@[simp, grind =] lemma wordWalkVertsFrom_nil (g : FreeGroup α) : wordWalkVertsFrom g [] = [g] := rfl

@[simp, grind =] lemma wordWalkVertsFrom_cons (g : FreeGroup α) (s : α × Bool)
    (w : List (α × Bool)) :
    wordWalkVertsFrom g (s :: w) = g :: wordWalkVertsFrom (g * FreeGroup.mk [s]) w := rfl

lemma self_mem_wordWalkVertsFrom (g : FreeGroup α) (w : List (α × Bool)) :
    g ∈ wordWalkVertsFrom g w := by
  cases w <;> simp only [wordWalkVertsFrom_nil, wordWalkVertsFrom_cons, List.mem_cons, true_or]

/-- Left multiplication translates the vertex walk of `w` from `g`. -/
theorem wordWalkVertsFrom_mul_left (k g : FreeGroup α) (w : List (α × Bool)) :
    wordWalkVertsFrom (k * g) w = (wordWalkVertsFrom g w).map (k * ·) := by
  induction w generalizing g with
  | nil => rfl
  | cons s w ih => simp only [wordWalkVertsFrom_cons, List.map_cons, mul_assoc, ih]

/-- Prefix characterization of vertices visited along `wordWalkVertsFrom g w`. -/
theorem mem_wordWalkVertsFrom_iff_prefix {g x : FreeGroup α} {w : List (α × Bool)} :
    x ∈ wordWalkVertsFrom g w ↔ ∃ p, p <+: w ∧ g * FreeGroup.mk p = x := by
  induction w generalizing g with
  | nil => simp only [wordWalkVertsFrom_nil, List.mem_singleton, List.prefix_nil, exists_eq_left,
      ← FreeGroup.one_eq_mk, mul_one, eq_comm]
  | cons s w ih =>
    rw [wordWalkVertsFrom_cons, List.mem_cons, ih]; refine ⟨?_, ?_⟩
    · rintro (rfl | ⟨q, hq, rfl⟩)
      · exact ⟨[], List.nil_prefix, by rw [← FreeGroup.one_eq_mk, mul_one]⟩
      · exact ⟨s :: q, List.cons_prefix_cons.mpr ⟨rfl, hq⟩, by
          rw [show FreeGroup.mk (s :: q) = FreeGroup.mk [s] * FreeGroup.mk q from rfl, mul_assoc]⟩
    · rintro ⟨_ | ⟨t, q⟩, hp, rfl⟩
      · exact Or.inl (by rw [← FreeGroup.one_eq_mk, mul_one])
      · obtain ⟨rfl, hq⟩ := List.cons_prefix_cons.mp hp
        exact Or.inr ⟨q, hq, by
          rw [show FreeGroup.mk (t :: q) = FreeGroup.mk [t] * FreeGroup.mk q from rfl, mul_assoc]⟩

/-- Positive-oriented Cayley edges traversed in order starting at `g` and reading `w`. -/
@[expose] def wordWalkEdgesFrom (g : FreeGroup α) : List (α × Bool) → List (FreeGroup α × α)
  | [] => []
  | s :: w => FreeGroup.letterEdge g s :: wordWalkEdgesFrom (g * FreeGroup.mk [s]) w

@[simp, grind =] lemma wordWalkEdgesFrom_nil (g : FreeGroup α) : wordWalkEdgesFrom g [] = [] := rfl

@[simp, grind =] lemma wordWalkEdgesFrom_cons (g : FreeGroup α) (s : α × Bool)
    (w : List (α × Bool)) : wordWalkEdgesFrom g (s :: w) =
      FreeGroup.letterEdge g s :: wordWalkEdgesFrom (g * FreeGroup.mk [s]) w := rfl

/-- Left multiplication translates the edge walk of `w` from `g`. -/
theorem wordWalkEdgesFrom_mul_left (k g : FreeGroup α) (w : List (α × Bool)) :
    wordWalkEdgesFrom (k * g) w = (wordWalkEdgesFrom g w).map (Prod.map (k * ·) id) := by
  induction w generalizing g with
  | nil => rfl
  | cons s w ih =>
    rw [wordWalkEdgesFrom_cons, wordWalkEdgesFrom_cons, List.map_cons,
      FreeGroup.letterEdge_mul_left, mul_assoc, ih]; rfl

private lemma wordWalkEdgesFrom_eq_map_one (k : FreeGroup α) (w : List (α × Bool)) :
    wordWalkEdgesFrom k w = (wordWalkEdgesFrom 1 w).map (Prod.map (k * ·) id) := by
  simpa only [mul_one] using wordWalkEdgesFrom_mul_left k 1 w

/-- Concatenation formula for `wordWalkEdgesFrom`. -/
@[simp, grind =] theorem wordWalkEdgesFrom_append (g : FreeGroup α) (u v : List (α × Bool)) :
    wordWalkEdgesFrom g (u ++ v) =
      wordWalkEdgesFrom g u ++ wordWalkEdgesFrom (g * FreeGroup.mk u) v := by
  induction u generalizing g with
  | nil => simp only [List.nil_append, wordWalkEdgesFrom_nil, ← FreeGroup.one_eq_mk, mul_one]
  | cons s u ih =>
    rw [List.cons_append, wordWalkEdgesFrom_cons, wordWalkEdgesFrom_cons, ih, List.cons_append,
      show FreeGroup.mk (s :: u) = FreeGroup.mk [s] * FreeGroup.mk u from rfl, mul_assoc]

/-- Reading `FreeGroup.invRev w` from `g * FreeGroup.mk w` reverses `wordWalkEdgesFrom g w`. -/
theorem wordWalkEdgesFrom_invRev (g : FreeGroup α) (w : List (α × Bool)) :
    wordWalkEdgesFrom (g * FreeGroup.mk w) (FreeGroup.invRev w) =
      (wordWalkEdgesFrom g w).reverse := by
  induction w generalizing g with
  | nil => rfl
  | cons s u ih =>
    have hmk : g * FreeGroup.mk (s :: u) = (g * FreeGroup.mk [s]) * FreeGroup.mk u := by
      rw [show FreeGroup.mk (s :: u) = FreeGroup.mk [s] * FreeGroup.mk u from rfl, mul_assoc]
    have hcancel : g * FreeGroup.mk [s] * FreeGroup.mk u * FreeGroup.mk (FreeGroup.invRev u) =
        g * FreeGroup.mk [s] := by rw [← FreeGroup.inv_mk, mul_inv_cancel_right]
    have hcons : FreeGroup.invRev (s :: u) = FreeGroup.invRev u ++ [(s.1, !s.2)] :=
      FreeGroup.invRev_cons
    rw [hcons, hmk, wordWalkEdgesFrom_append, ih (g * FreeGroup.mk [s]), hcancel,
      wordWalkEdgesFrom_cons (g * FreeGroup.mk [s]), wordWalkEdgesFrom_nil,
      FreeGroup.letterEdge_mul_mk_singleton_not, wordWalkEdgesFrom_cons g s u, List.reverse_cons]

private lemma endpoints_mem_wordWalkVertsFrom {g : FreeGroup α} {w : List (α × Bool)}
    {e : FreeGroup α × α} (he : e ∈ wordWalkEdgesFrom g w) :
    e.1 ∈ wordWalkVertsFrom g w ∧ e.1 * FreeGroup.of e.2 ∈ wordWalkVertsFrom g w := by
  induction w generalizing g with
  | nil => cases he
  | cons s u ih =>
    rw [wordWalkEdgesFrom_cons, List.mem_cons] at he; rw [wordWalkVertsFrom_cons]
    rcases he with rfl | he
    · rcases s with ⟨a, _ | _⟩
      · simp only [FreeGroup.letterEdge_false, FreeGroup.mk_singleton_false, inv_mul_cancel_right]
        exact ⟨List.mem_cons_of_mem _ (self_mem_wordWalkVertsFrom _ _), List.mem_cons_self⟩
      · rw [FreeGroup.letterEdge_true, show FreeGroup.mk [(a, true)] = FreeGroup.of a from rfl]
        exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ (self_mem_wordWalkVertsFrom _ _)⟩
    · exact (ih he).imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)

/-- The Munn vertex set $V_w \subseteq \mathrm{FG}(\alpha)$ of a signed word `w`. -/
@[expose] noncomputable def munnVertsWord (w : List (α × Bool)) : Finset (FreeGroup α) :=
  let _ := Classical.decEq (FreeGroup α); (wordWalkVertsFrom 1 w).toFinset

lemma munnVertsWord_def (w : List (α × Bool)) : munnVertsWord w =
    (let _ := Classical.decEq (FreeGroup α); (wordWalkVertsFrom 1 w).toFinset) := rfl

theorem mem_munnVertsWord_iff_mem_wordWalkVertsFrom {w : List (α × Bool)} {g : FreeGroup α} :
    g ∈ munnVertsWord w ↔ g ∈ wordWalkVertsFrom 1 w := @List.mem_toFinset _ (Classical.decEq _) _ _

/-- The Munn edge set $E_w \subseteq \mathrm{FG}(\alpha) \times \alpha$ of a signed word `w`. -/
@[expose] noncomputable def munnEdgesWord (w : List (α × Bool)) : Finset (FreeGroup α × α) :=
  let _ := Classical.decEq (FreeGroup α × α); (wordWalkEdgesFrom 1 w).toFinset

lemma munnEdgesWord_def (w : List (α × Bool)) : munnEdgesWord w =
    (let _ := Classical.decEq (FreeGroup α × α); (wordWalkEdgesFrom 1 w).toFinset) := rfl

theorem mem_munnEdgesWord_iff_mem_wordWalkEdgesFrom {w : List (α × Bool)} {e : FreeGroup α × α} :
    e ∈ munnEdgesWord w ↔ e ∈ wordWalkEdgesFrom 1 w := @List.mem_toFinset _ (Classical.decEq _) _ _

private lemma endpoints_mem_munnVertsWord {w : List (α × Bool)} {e : FreeGroup α × α}
    (he : e ∈ munnEdgesWord w) :
    e.1 ∈ munnVertsWord w ∧ e.1 * FreeGroup.of e.2 ∈ munnVertsWord w := by
  rw [mem_munnVertsWord_iff_mem_wordWalkVertsFrom, mem_munnVertsWord_iff_mem_wordWalkVertsFrom]
  exact endpoints_mem_wordWalkVertsFrom (mem_munnEdgesWord_iff_mem_wordWalkEdgesFrom.mp he)

/-- The Munn subgraph $T_w$ of `FreeGroup.cayleyGraph α` associated to a signed word `w`. -/
@[expose] noncomputable def munnSubgraphWord (w : List (α × Bool)) :
    (FreeGroup.cayleyGraph α).Subgraph where
  verts := (munnVertsWord w : Set (FreeGroup α))
  Adj g h := ∃ e ∈ munnEdgesWord w, s(g, h) = FreeGroup.cayleySym2OfEdge e
  adj_sub := fun ⟨e, _, hs⟩ ↦ FreeGroup.adj_cayleyGraph_iff_exists_cayleySym2OfEdge.mpr ⟨e, hs⟩
  edge_vert := by
    rintro g h ⟨e, he, hs⟩; obtain ⟨h₁, h₂⟩ := endpoints_mem_munnVertsWord he
    rw [FreeGroup.cayleySym2OfEdge_def] at hs
    rcases Sym2.mem_iff.mp (hs ▸ Sym2.mem_mk_left g h) with rfl | rfl; exacts [h₁, h₂]
  symm := ⟨fun _ _ ⟨e, he, hs⟩ ↦ ⟨e, he, Sym2.eq_swap.trans hs⟩⟩

lemma munnSubgraphWord_def (w : List (α × Bool)) : munnSubgraphWord w =
    { verts := (munnVertsWord w : Set (FreeGroup α)), symm := (munnSubgraphWord w).symm
      Adj := fun g h ↦ ∃ e ∈ munnEdgesWord w, s(g, h) = FreeGroup.cayleySym2OfEdge e
      adj_sub := (munnSubgraphWord w).adj_sub, edge_vert := (munnSubgraphWord w).edge_vert } := rfl

@[simp, grind =] lemma munnSubgraphWord_verts (w : List (α × Bool)) :
    (munnSubgraphWord w).verts = (munnVertsWord w : Set (FreeGroup α)) := rfl

lemma munnSubgraphWord_adj (w : List (α × Bool)) (g h : FreeGroup α) :
    (munnSubgraphWord w).Adj g h ↔ ∃ e ∈ munnEdgesWord w, s(g, h) = FreeGroup.cayleySym2OfEdge e :=
  Iff.rfl

@[simp, grind =] theorem munnVertsWord_nil : munnVertsWord ([] : List (α × Bool)) = {1} :=
  Finset.ext fun _ ↦ by rw [mem_munnVertsWord_iff_mem_wordWalkVertsFrom, wordWalkVertsFrom_nil,
    List.mem_singleton, Finset.mem_singleton]

@[simp, grind =] theorem munnEdgesWord_nil : munnEdgesWord ([] : List (α × Bool)) = ∅ :=
  Finset.ext fun _ ↦ by simp only [mem_munnEdgesWord_iff_mem_wordWalkEdgesFrom,
    wordWalkEdgesFrom_nil, List.not_mem_nil, Finset.notMem_empty]

/-- Prefix characterization of `munnVertsWord w`. -/
theorem mem_munnVertsWord_iff_prefix {w : List (α × Bool)} {g : FreeGroup α} :
    g ∈ munnVertsWord w ↔ ∃ p, p <+: w ∧ FreeGroup.mk p = g := by
  rw [mem_munnVertsWord_iff_mem_wordWalkVertsFrom, mem_wordWalkVertsFrom_iff_prefix,
    exists_congr fun _ ↦ and_congr_right fun _ ↦ by rw [one_mul]]

@[simp] theorem one_mem_munnVertsWord (w : List (α × Bool)) : (1 : FreeGroup α) ∈ munnVertsWord w :=
  mem_munnVertsWord_iff_prefix.mpr ⟨[], List.nil_prefix, FreeGroup.one_eq_mk.symm⟩

@[simp] theorem mk_mem_munnVertsWord (w : List (α × Bool)) : FreeGroup.mk w ∈ munnVertsWord w :=
  mem_munnVertsWord_iff_prefix.mpr ⟨w, List.prefix_rfl, rfl⟩

@[simp, grind =] theorem mem_munnVertsWord_singleton {x : α × Bool} {g : FreeGroup α} :
    g ∈ munnVertsWord [x] ↔ g = 1 ∨ g = FreeGroup.mk [x] := by
  rw [mem_munnVertsWord_iff_mem_wordWalkVertsFrom, wordWalkVertsFrom_cons, wordWalkVertsFrom_nil,
    one_mul, List.mem_cons, List.mem_singleton]

@[simp, grind =] theorem munnEdgesWord_singleton (x : α × Bool) :
    munnEdgesWord [x] = {FreeGroup.letterEdge 1 x} :=
  Finset.ext fun _ ↦ by rw [mem_munnEdgesWord_iff_mem_wordWalkEdgesFrom, wordWalkEdgesFrom_cons,
    wordWalkEdgesFrom_nil, List.mem_singleton, Finset.mem_singleton]

/-- Concatenation law for Munn vertex sets: $V_{u v} = V_u \cup \overline{u} V_v$. -/
@[simp, grind =] theorem mem_munnVertsWord_append {u v : List (α × Bool)} {g : FreeGroup α} :
    g ∈ munnVertsWord (u ++ v) ↔
      g ∈ munnVertsWord u ∨ (FreeGroup.mk u)⁻¹ * g ∈ munnVertsWord v := by
  simp only [mem_munnVertsWord_iff_prefix]; refine ⟨?_, ?_⟩
  · rintro ⟨p, ⟨t, ht⟩, rfl⟩
    rcases List.append_eq_append_iff.mp ht with ⟨u', rfl, rfl⟩ | ⟨v', rfl, rfl⟩
    · exact Or.inl ⟨p, ⟨u', rfl⟩, rfl⟩
    · exact Or.inr ⟨v', ⟨t, rfl⟩, by rw [← FreeGroup.mul_mk, inv_mul_cancel_left]⟩
  · rintro (⟨p, ⟨u', rfl⟩, rfl⟩ | ⟨q, ⟨v', rfl⟩, hqg⟩)
    · exact ⟨p, ⟨u' ++ v, (List.append_assoc _ _ _).symm⟩, rfl⟩
    · exact ⟨u ++ q, ⟨v', List.append_assoc _ _ _⟩,
        by rw [← FreeGroup.mul_mk, hqg, mul_inv_cancel_left]⟩

/-- Concatenation law for Munn edge sets: $E_{u v} = E_u \cup \overline{u} \cdot E_v$. -/
@[simp, grind =] theorem mem_munnEdgesWord_append {u v : List (α × Bool)} {e : FreeGroup α × α} :
    e ∈ munnEdgesWord (u ++ v) ↔
      e ∈ munnEdgesWord u ∨ ((FreeGroup.mk u)⁻¹ * e.1, e.2) ∈ munnEdgesWord v := by
  rcases e with ⟨x₁, x₂⟩
  simp only [mem_munnEdgesWord_iff_mem_wordWalkEdgesFrom, wordWalkEdgesFrom_append, one_mul,
    List.mem_append, wordWalkEdgesFrom_eq_map_one (FreeGroup.mk u), List.mem_map]
  refine or_congr_right ⟨fun ⟨⟨y, a⟩, he', hmap⟩ ↦ ?_, fun h ↦
    ⟨((FreeGroup.mk u)⁻¹ * x₁, x₂), h, Prod.ext (mul_inv_cancel_left _ _) rfl⟩⟩
  rcases Prod.mk.inj hmap with ⟨hy, ha⟩; dsimp only [id_eq] at hy ha; subst hy ha
  simpa only [inv_mul_cancel_left] using he'

/-- Formal-inversion law for Munn vertex sets: $V_{w^{-1}} = \overline{w}^{-1} V_w$. -/
@[simp, grind =] theorem mem_munnVertsWord_invRev {w : List (α × Bool)} {g : FreeGroup α} :
    g ∈ munnVertsWord (FreeGroup.invRev w) ↔ FreeGroup.mk w * g ∈ munnVertsWord w := by
  simp only [mem_munnVertsWord_iff_prefix]; refine ⟨?_, ?_⟩
  · rintro ⟨p, ⟨q, hq⟩, rfl⟩
    have hw : w = FreeGroup.invRev q ++ FreeGroup.invRev p := by
      rw [← FreeGroup.invRev_append, hq, FreeGroup.invRev_invRev]
    refine ⟨FreeGroup.invRev q, ⟨FreeGroup.invRev p, hw.symm⟩, ?_⟩
    rw [hw, ← FreeGroup.mul_mk, ← FreeGroup.inv_mk, ← FreeGroup.inv_mk, inv_mul_cancel_right]
  · rintro ⟨p, ⟨q, rfl⟩, hp⟩
    refine ⟨FreeGroup.invRev q, ⟨FreeGroup.invRev p, by rw [← FreeGroup.invRev_append]⟩, ?_⟩
    rw [← FreeGroup.inv_mk]; apply mul_left_cancel (a := FreeGroup.mk (p ++ q))
    rw [← hp, ← FreeGroup.mul_mk, mul_assoc, mul_inv_cancel, mul_one]

/-- Formal-inversion law for Munn edge sets: $E_{w^{-1}} = \overline{w}^{-1} \cdot E_w$. -/
@[simp, grind =] theorem mem_munnEdgesWord_invRev {w : List (α × Bool)} {e : FreeGroup α × α} :
    e ∈ munnEdgesWord (FreeGroup.invRev w) ↔ (FreeGroup.mk w * e.1, e.2) ∈ munnEdgesWord w := by
  rcases e with ⟨x₁, x₂⟩; simp only [mem_munnEdgesWord_iff_mem_wordWalkEdgesFrom]
  have hrev := wordWalkEdgesFrom_invRev (FreeGroup.mk w)⁻¹ w; rw [inv_mul_cancel] at hrev
  rw [hrev, List.mem_reverse, wordWalkEdgesFrom_eq_map_one (FreeGroup.mk w)⁻¹, List.mem_map]
  refine ⟨fun ⟨⟨y, a⟩, he', hmap⟩ ↦ ?_, fun h ↦
    ⟨(FreeGroup.mk w * x₁, x₂), h, Prod.ext (inv_mul_cancel_left _ _) rfl⟩⟩
  rcases Prod.mk.inj hmap with ⟨hy, ha⟩; dsimp only [id_eq] at hy ha; subst hy ha
  simpa only [mul_inv_cancel_left] using he'

private lemma geodesicEdges_mk_subset_munnEdgesWord [DecidableEq α] (p : List (α × Bool)) :
    FreeGroup.geodesicEdges (FreeGroup.mk p) ⊆ munnEdgesWord p := by
  induction p using List.reverseRecOn with
  | nil => rw [← FreeGroup.one_eq_mk, FreeGroup.geodesicEdges_one]; exact Finset.empty_subset _
  | append_singleton u s ih =>
    intro e he; rw [mem_munnEdgesWord_append]
    have hstep : e ∈ FreeGroup.geodesicEdges (FreeGroup.mk u) ∨
        e = FreeGroup.letterEdge (FreeGroup.mk u) s := by
      rw [← FreeGroup.mul_mk] at he; rcases s with ⟨a, _ | _⟩
      · rw [FreeGroup.mk_singleton_false, FreeGroup.geodesicEdges_mul_inv_of] at he
        exact (Finset.mem_symmDiff.mp he).imp And.left fun ⟨h, _⟩ ↦
          (Finset.mem_singleton.mp h).trans (FreeGroup.letterEdge_false (FreeGroup.mk u) a).symm
      · rw [show FreeGroup.mk [(a, true)] = FreeGroup.of a from rfl,
          FreeGroup.geodesicEdges_mul_of] at he
        exact (Finset.mem_symmDiff.mp he).imp And.left (Finset.mem_singleton.mp ∘ And.left)
    rcases hstep with hu | rfl
    · exact Or.inl (ih hu)
    · right; rw [munnEdgesWord_singleton, Finset.mem_singleton]
      rcases s with ⟨a, _ | _⟩ <;> simp only [FreeGroup.letterEdge_false, FreeGroup.letterEdge_true,
        inv_mul_cancel_left, inv_mul_cancel, one_mul]

private lemma geodesicEdges_subset_munnEdgesWord [DecidableEq α] {w : List (α × Bool)}
    {h : FreeGroup α} (hh : h ∈ munnVertsWord w) : FreeGroup.geodesicEdges h ⊆ munnEdgesWord w := by
  obtain ⟨p, ⟨q, rfl⟩, rfl⟩ := mem_munnVertsWord_iff_prefix.mp hh
  exact fun e he ↦ mem_munnEdgesWord_append.mpr
    (Or.inl (geodesicEdges_mk_subset_munnEdgesWord p he))

private lemma munnEdgesWord_subset_geodesicEdges_mk_of_isReduced [DecidableEq α]
    {r : List (α × Bool)} (hr : FreeGroup.IsReduced r) :
    munnEdgesWord r ⊆ FreeGroup.geodesicEdges (FreeGroup.mk r) := by
  have hnorm : ∀ y ∈ munnVertsWord r, FreeGroup.norm y +
      FreeGroup.norm (y⁻¹ * FreeGroup.mk r) = FreeGroup.norm (FreeGroup.mk r) := fun y hy ↦ by
    obtain ⟨p, ⟨q, rfl⟩, rfl⟩ := mem_munnVertsWord_iff_prefix.mp hy
    have hp := hr.infix (List.prefix_append p q).isInfix
    have hq := hr.infix (List.suffix_append p q).isInfix
    have hmul : (FreeGroup.mk p)⁻¹ * FreeGroup.mk (p ++ q) = FreeGroup.mk q := by
      nth_rw 1 [← FreeGroup.mul_mk]; rw [inv_mul_cancel_left]
    rw [hmul, FreeGroup.norm, FreeGroup.norm, FreeGroup.norm, FreeGroup.toWord_mk,
      FreeGroup.toWord_mk, FreeGroup.toWord_mk, hp.reduce_eq, hq.reduce_eq, hr.reduce_eq,
      List.length_append]
  intro ⟨y, a⟩ he; obtain ⟨h₁, h₂⟩ := endpoints_mem_munnVertsWord he
  exact FreeGroup.mem_geodesicEdges_iff.mpr ⟨hnorm y h₁, hnorm (y * FreeGroup.of a) h₂⟩

/-- **Tree edge–vertex equivalence**: `e = (y, a)` lies in `munnEdgesWord w` iff both `y` and
`y * FreeGroup.of a` lie in `munnVertsWord w`. -/
theorem mem_munnEdgesWord_iff_verts {w : List (α × Bool)} {e : FreeGroup α × α} :
    e ∈ munnEdgesWord w ↔ e.1 ∈ munnVertsWord w ∧ e.1 * FreeGroup.of e.2 ∈ munnVertsWord w := by
  classical
  refine ⟨endpoints_mem_munnVertsWord, fun ⟨h₁, h₂⟩ ↦ ?_⟩; rcases e with ⟨y, a⟩
  have hya := geodesicEdges_subset_munnEdgesWord h₂; rw [FreeGroup.geodesicEdges_mul_of] at hya
  exact if h : (y, a) ∈ FreeGroup.geodesicEdges y then geodesicEdges_subset_munnEdgesWord h₁ h
    else hya (Finset.mem_symmDiff.mpr (Or.inr ⟨Finset.mem_singleton_self _, h⟩))

/-- `FreeGroup.letterEdge g x ∈ munnEdgesWord w` iff `g` and `g * FreeGroup.mk [x]` lie in
`munnVertsWord w`. -/
theorem letterEdge_mem_munnEdgesWord_iff {w : List (α × Bool)} {g : FreeGroup α} {x : α × Bool} :
    FreeGroup.letterEdge g x ∈ munnEdgesWord w ↔
      g ∈ munnVertsWord w ∧ g * FreeGroup.mk [x] ∈ munnVertsWord w := by
  rw [mem_munnEdgesWord_iff_verts]; rcases x with ⟨a, _ | _⟩
  · simp only [FreeGroup.letterEdge_false, FreeGroup.mk_singleton_false, inv_mul_cancel_right,
      and_comm]
  · rfl

/-- Inclusion of Munn edge sets is equivalent to inclusion of Munn vertex sets. -/
theorem munnEdgesWord_subset_iff_munnVertsWord_subset {u v : List (α × Bool)} :
    munnEdgesWord u ⊆ munnEdgesWord v ↔ munnVertsWord u ⊆ munnVertsWord v := by
  refine ⟨fun hsub g hg ↦ ?_, fun hsub _ he ↦ mem_munnEdgesWord_iff_verts.mpr
    ((mem_munnEdgesWord_iff_verts.mp he).imp (hsub ·) (hsub ·))⟩
  obtain ⟨p, hp, rfl⟩ := mem_munnVertsWord_iff_prefix.mp hg
  induction p using List.reverseRecOn with
  | nil => rw [← FreeGroup.one_eq_mk]; exact one_mem_munnVertsWord v
  | append_singleton p₀ s _ =>
    obtain ⟨q, rfl⟩ := hp
    have hedge : FreeGroup.letterEdge (FreeGroup.mk p₀) s ∈ munnEdgesWord (p₀ ++ [s] ++ q) := by
      rw [mem_munnEdgesWord_append]; left; rw [mem_munnEdgesWord_append]; right
      rw [munnEdgesWord_singleton, Finset.mem_singleton]
      rcases s with ⟨a, _ | _⟩ <;> simp only [FreeGroup.letterEdge_false,
        FreeGroup.letterEdge_true, inv_mul_cancel_left, inv_mul_cancel, one_mul]
    rw [← FreeGroup.mul_mk]; exact (letterEdge_mem_munnEdgesWord_iff.mp (hsub hedge)).2

/-- **Geodesic-prefix edge closure**: `munnEdgesWord r ⊆ munnEdgesWord w` for reduced `r` with
`FreeGroup.mk r ∈ munnVertsWord w`. -/
theorem munnEdgesWord_subset_of_isReduced {r w : List (α × Bool)} (hr : FreeGroup.IsReduced r)
    (hmem : FreeGroup.mk r ∈ munnVertsWord w) : munnEdgesWord r ⊆ munnEdgesWord w := by
  classical
  exact (munnEdgesWord_subset_geodesicEdges_mk_of_isReduced hr).trans
    (geodesicEdges_subset_munnEdgesWord hmem)

/-- **Geodesic-prefix vertex closure**: `munnVertsWord r ⊆ munnVertsWord w` for reduced `r` with
`FreeGroup.mk r ∈ munnVertsWord w`. -/
theorem munnVertsWord_subset_of_isReduced {r w : List (α × Bool)} (hr : FreeGroup.IsReduced r)
    (hmem : FreeGroup.mk r ∈ munnVertsWord w) : munnVertsWord r ⊆ munnVertsWord w :=
  munnEdgesWord_subset_iff_munnVertsWord_subset.mp (munnEdgesWord_subset_of_isReduced hr hmem)

/-- **Rooted-branch criterion**: `FreeGroup.letterEdge 1 x ∈ munnEdgesWord w` iff
`FreeGroup.mk [x] ∈ munnVertsWord w`. -/
theorem letterEdge_one_mem_munnEdgesWord_iff {w : List (α × Bool)} {x : α × Bool} :
    FreeGroup.letterEdge 1 x ∈ munnEdgesWord w ↔ FreeGroup.mk [x] ∈ munnVertsWord w := by
  rw [letterEdge_mem_munnEdgesWord_iff, one_mul, and_iff_right (one_mem_munnVertsWord w)]

/-- **Rooted-branch criterion via reduced words**. -/
theorem mk_singleton_mem_munnVertsWord_iff_exists_isReduced {w : List (α × Bool)} {x : α × Bool} :
    FreeGroup.mk [x] ∈ munnVertsWord w ↔ ∃ h ∈ munnVertsWord w, ∃ r : List (α × Bool),
      FreeGroup.IsReduced (x :: r) ∧ h = FreeGroup.mk (x :: r) :=
  ⟨fun hx ↦ ⟨FreeGroup.mk [x], hx, [], FreeGroup.IsReduced.singleton, rfl⟩, fun ⟨_, hh, r, hr, h⟩ ↦
    munnVertsWord_subset_of_isReduced hr (h ▸ hh)
      (mem_munnVertsWord_iff_prefix.mpr ⟨[x], ⟨r, rfl⟩, rfl⟩)⟩

/-- **Rooted-branch edge criterion via reduced words**. -/
theorem letterEdge_one_mem_munnEdgesWord_iff_exists_isReduced {w : List (α × Bool)}
    {x : α × Bool} : FreeGroup.letterEdge 1 x ∈ munnEdgesWord w ↔
      ∃ h ∈ munnVertsWord w, ∃ r : List (α × Bool),
        FreeGroup.IsReduced (x :: r) ∧ h = FreeGroup.mk (x :: r) :=
  letterEdge_one_mem_munnEdgesWord_iff.trans mk_singleton_mem_munnVertsWord_iff_exists_isReduced

/-- Every Munn subgraph `munnSubgraphWord w` is an induced subgraph of `FreeGroup.cayleyGraph α`. -/
theorem isInduced_munnSubgraphWord (w : List (α × Bool)) : (munnSubgraphWord w).IsInduced := by
  intro g hg h hh hadj
  obtain ⟨e, he⟩ := FreeGroup.adj_cayleyGraph_iff_exists_cayleySym2OfEdge.mp hadj
  refine ⟨e, mem_munnEdgesWord_iff_verts.mpr ?_, he⟩
  rw [FreeGroup.cayleySym2OfEdge_def, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq,
    Prod.swap_prod_mk] at he
  rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [⟨hg, hh⟩, ⟨hh, hg⟩]

/-- Two signed words have equal Munn edge sets iff they have equal Munn vertex sets. -/
theorem munnEdgesWord_eq_iff_munnVertsWord_eq {u v : List (α × Bool)} :
    munnEdgesWord u = munnEdgesWord v ↔ munnVertsWord u = munnVertsWord v :=
  le_antisymm_iff.trans ((and_congr munnEdgesWord_subset_iff_munnVertsWord_subset
    munnEdgesWord_subset_iff_munnVertsWord_subset).trans le_antisymm_iff.symm)

/-- Two signed words have equal Munn subgraphs iff they have equal Munn edge sets. -/
theorem munnSubgraphWord_eq_iff_munnEdgesWord_eq {u v : List (α × Bool)} :
    munnSubgraphWord u = munnSubgraphWord v ↔ munnEdgesWord u = munnEdgesWord v := by
  refine ⟨fun hsub ↦ Finset.ext fun e ↦ ?_, fun he ↦ ?_⟩
  · have hadj (w : List (α × Bool)) :
        (munnSubgraphWord w).Adj e.1 (e.1 * FreeGroup.of e.2) ↔ e ∈ munnEdgesWord w :=
      ⟨fun ⟨_, he', hs⟩ ↦ FreeGroup.cayleySym2OfEdge_injective hs.symm ▸ he',
        fun he' ↦ ⟨e, he', rfl⟩⟩
    rw [← hadj u, hsub, hadj v]
  · have hv := munnEdgesWord_eq_iff_munnVertsWord_eq.mp he
    ext g h <;> simp only [munnSubgraphWord_verts, munnSubgraphWord_adj, hv, he]

end WordWalks
end FreeInverseMonoid

/-! ### 3. Faithful Exel Embedding and the Scheiblich–Munn Theorem -/

namespace ExelMonoid
/-- Canonical `InverseMonoid` structure on `InverseSemigroup.ExelMonoid G` over any group `G`. -/
noncomputable instance instInverseMonoid (G : Type*) [Group G] :
    InverseMonoid (InverseSemigroup.ExelMonoid G) := {}
end ExelMonoid

namespace FreeInverseMonoid
open _root_.FreeInverseMonoid
section ScheiblichMunn
variable {α : Type*}

/-- Canonical inverse-monoid homomorphism `FreeInverseMonoid α →* ExelMonoid (FreeGroup α)` sending
`of a` to `ExelMonoid.of (FreeGroup.of a)`. -/
@[expose] noncomputable def toExelMonoid :
    FreeInverseMonoid α →* InverseSemigroup.ExelMonoid (FreeGroup α) :=
  lift (fun a ↦ InverseSemigroup.ExelMonoid.of (FreeGroup.of a))

lemma toExelMonoid_def :
    (toExelMonoid (α := α)) = lift (fun a ↦ InverseSemigroup.ExelMonoid.of (FreeGroup.of a)) := rfl

@[simp, grind =] lemma toExelMonoid_of (a : α) :
    toExelMonoid (of a) = InverseSemigroup.ExelMonoid.of (FreeGroup.of a) := rfl

@[simp, grind =] lemma toExelMonoid_star (m : FreeInverseMonoid α) :
    toExelMonoid (star m) = star (toExelMonoid m) := lift_star _ m

/-- The group component of `toExelMonoid m` is `toFreeGroup m`. -/
@[simp, grind =] theorem toExelMonoid_val (m : FreeInverseMonoid α) :
    (toExelMonoid m).val = toFreeGroup m := by
  induction m with | h w =>
    suffices ∀ xs : List (α × Bool), (toExelMonoid (mk (.ofList xs))).val =
        toFreeGroup (mk (.ofList xs)) from this w.toList
    intro xs; induction xs with
    | nil => rfl
    | cons p xs ih =>
      rcases p with ⟨a, _ | _⟩ <;> simp only [FreeMonoid.ofList_cons, map_mul,
        InverseSemigroup.ExelMonoid.mul_val, ih, mk_of_false, mk_of_true, toExelMonoid_star,
        toExelMonoid_of, InverseSemigroup.ExelMonoid.star_val, InverseSemigroup.ExelMonoid.val_of,
        toFreeGroup_star, toFreeGroup_of]

/-- The subset component of `toExelMonoid (mk (.ofList w))` is `munnVertsWord w`. -/
@[simp, grind =] theorem toExelMonoid_mk_ofList_subset (w : List (α × Bool)) :
    (toExelMonoid (mk (.ofList w))).subset = munnVertsWord w := by
  induction w with
  | nil => simp only [FreeMonoid.ofList_nil, map_one, InverseSemigroup.ExelMonoid.one_subset,
      munnVertsWord_nil]
  | cons p xs ih =>
    rcases p with ⟨a, b⟩
    change (toExelMonoid (mk (FreeMonoid.of (a, b)) * mk (.ofList xs))).subset =
      munnVertsWord ([(a, b)] ++ xs); ext g
    rw [map_mul, InverseSemigroup.ExelMonoid.mem_mul_subset_iff, ih, mem_munnVertsWord_append,
      mem_munnVertsWord_singleton, toExelMonoid_val, toFreeGroup_mk,
      FreeMonoid.signedToFreeGroup_def, FreeMonoid.toList_of]
    cases b with
    | true => rw [mk_of_true, toExelMonoid_of, InverseSemigroup.ExelMonoid.mem_subset_of_iff]; rfl
    | false =>
      rw [mk_of_false, toExelMonoid_star, toExelMonoid_of, InverseSemigroup.ExelMonoid.star_of,
        InverseSemigroup.ExelMonoid.mem_subset_of_iff, FreeGroup.mk_singleton_false]

private abbrev IdempSub (α : Type*) :=
  {e : FreeInverseMonoid α // e ∈ InverseSemigroup.idempotents (FreeInverseMonoid α)}

private instance instCommMonoidIdempSub : CommMonoid (IdempSub α) where
  one := ⟨1, InverseSemigroup.mem_idempotents_iff.mpr (mul_one 1)⟩
  mul e f := ⟨e.val * f.val, InverseSemigroup.mul_mem_idempotents e.property f.property⟩
  mul_assoc a b c := Subtype.ext (mul_assoc a.val b.val c.val)
  one_mul a := Subtype.ext (one_mul a.val); mul_one a := Subtype.ext (mul_one a.val)
  mul_comm a b := Subtype.ext (InverseSemigroup.comm_of_idempotent a.property b.property)

private lemma idempSub_mul_self (e : IdempSub α) : e * e = e := Subtype.ext e.property

private lemma prod_union_idempSub {β : Type*} [DecidableEq β] (φ : β → IdempSub α)
    (A B : Finset β) : (∏ x ∈ A ∪ B, φ x) = (∏ x ∈ A, φ x) * (∏ x ∈ B, φ x) := by
  induction A using Finset.induction_on with
  | empty => simp only [Finset.empty_union, Finset.prod_empty, one_mul]
  | insert a s ha ih =>
    by_cases haB : a ∈ B
    · have habsorb : φ a * (∏ x ∈ B, φ x) = ∏ x ∈ B, φ x := by
        rw [← Finset.insert_erase haB, Finset.prod_insert (Finset.notMem_erase a B), ← mul_assoc,
          idempSub_mul_self]
      rw [Finset.insert_union, Finset.insert_eq_of_mem (Finset.mem_union_right _ haB), ih,
        Finset.prod_insert ha, mul_assoc, mul_left_comm (φ a), habsorb]
    · rw [Finset.insert_union, Finset.prod_insert (by simp [ha, haB]), Finset.prod_insert ha, ih,
        mul_assoc]

private def idempSubValHom : IdempSub α →* FreeInverseMonoid α :=
  ⟨⟨Subtype.val, rfl⟩, fun _ _ ↦ rfl⟩

private def wordLift [DecidableEq α] (g : FreeGroup α) : FreeInverseMonoid α :=
  mk (.ofList g.toWord)

private def prefixIdemp [DecidableEq α] (g : FreeGroup α) : IdempSub α :=
  ⟨wordLift g * star (wordLift g), InverseSemigroup.mul_star_self_mem_idempotents _⟩

private def scheiblichIdemp [DecidableEq α] (A : Finset (FreeGroup α)) : FreeInverseMonoid α :=
  idempSubValHom (∏ h ∈ A, prefixIdemp h)

private lemma scheiblichIdemp_singleton_one [DecidableEq α] :
    scheiblichIdemp ({1} : Finset (FreeGroup α)) = 1 := by
  simp only [scheiblichIdemp, Finset.prod_singleton]
  change mk (.ofList (1 : FreeGroup α).toWord) * star (mk (.ofList (1 : FreeGroup α).toWord)) = 1
  rw [FreeGroup.toWord_one, FreeMonoid.ofList_nil, map_one, star_one, mul_one]

private lemma scheiblichIdemp_union [DecidableEq α] (A B : Finset (FreeGroup α)) :
    scheiblichIdemp (A ∪ B) = scheiblichIdemp A * scheiblichIdemp B := by
  simp only [scheiblichIdemp, prod_union_idempSub, map_mul]

private lemma scheiblich_step [DecidableEq α] (g : FreeGroup α) (x : α × Bool) :
    (prefixIdemp g).val * (wordLift g * mk (.of x)) =
      (prefixIdemp g).val * (prefixIdemp (g * FreeGroup.mk [x])).val *
        wordLift (g * FreeGroup.mk [x]) := by
  rcases x with ⟨a, b⟩
  let h := g * FreeGroup.mk [(a, b)]; let s : FreeInverseMonoid α := mk (.of (a, b))
  have he_h : (prefixIdemp h).val * wordLift h = wordLift h :=
    InverseSemigroup.mul_star_mul_self (wordLift h)
  change (prefixIdemp g).val * (wordLift g * s) =
      (prefixIdemp g).val * (prefixIdemp h).val * wordLift h
  by_cases hlast : g.toWord.getLast? = some (a, !b)
  · have hg_word : g.toWord = h.toWord ++ [(a, !b)] := by
      have hh : h.toWord = g.toWord.dropLast := by
        simp only [h, FreeGroup.toWord_mul_mk_eq, hlast, ↓reduceIte]
      exact hh ▸ (List.dropLast_append_getLast? (a, !b) (Option.mem_def.mpr hlast)).symm
    have hwl_g : wordLift g = wordLift h * star s := by
      change mk (.ofList g.toWord) = mk (.ofList h.toWord) * star (mk (.of (a, b)))
      rw [hg_word, FreeMonoid.ofList_append, map_mul, FreeMonoid.ofList_singleton, star_mk,
        FreeMonoid.signedStar_of]
    have hcalc : (prefixIdemp g).val * wordLift h = wordLift g * s := by
      change (wordLift g * star (wordLift g)) * wordLift h = wordLift g * s
      rw [hwl_g, star_mul, star_star]
      calc (wordLift h * star s * (s * star (wordLift h))) * wordLift h
          = wordLift h * ((star s * s) * (star (wordLift h) * wordLift h)) := by
            simp only [mul_assoc]
        _ = wordLift h * ((star (wordLift h) * wordLift h) * (star s * s)) := by
            rw [InverseSemigroup.comm_of_idempotent
              (InverseSemigroup.star_mul_self_mem_idempotents s)
              (InverseSemigroup.star_mul_self_mem_idempotents (wordLift h))]
        _ = wordLift h * star s * s := by
            simp only [← mul_assoc, InverseSemigroup.mul_star_mul_self (wordLift h)]
    calc (prefixIdemp g).val * (wordLift g * s)
        = ((prefixIdemp g).val * (prefixIdemp g).val) * wordLift h := by rw [← hcalc, mul_assoc]
      _ = (prefixIdemp g).val * (prefixIdemp h).val * wordLift h := by
          rw [(prefixIdemp g).property]; nth_rw 1 [← he_h]; rw [← mul_assoc]
  · have hwl_h : wordLift h = wordLift g * s := by
      change mk (.ofList h.toWord) = mk (.ofList g.toWord) * mk (.of (a, b))
      simp only [h, FreeGroup.toWord_mul_mk_eq, hlast, ↓reduceIte, List.concat_eq_append,
        FreeMonoid.ofList_append, map_mul, FreeMonoid.ofList_singleton]
    rw [← hwl_h]; nth_rw 1 [← he_h]; rw [mul_assoc]

private theorem mk_ofList_eq_scheiblich [DecidableEq α] (w : List (α × Bool)) :
    mk (.ofList w) = scheiblichIdemp (munnVertsWord w) * wordLift (FreeGroup.mk w) := by
  induction w using List.reverseRecOn with
  | nil =>
    rw [munnVertsWord_nil, scheiblichIdemp_singleton_one, ← FreeGroup.one_eq_mk, one_mul]
    change mk 1 = mk (.ofList (1 : FreeGroup α).toWord)
    rw [FreeGroup.toWord_one, FreeMonoid.ofList_nil]
  | append_singleton u x ih =>
    let g := FreeGroup.mk u; let h := g * FreeGroup.mk [x]
    have heg : scheiblichIdemp (munnVertsWord u) * (prefixIdemp g).val =
        scheiblichIdemp (munnVertsWord u) := by
      have h1 := scheiblichIdemp_union (munnVertsWord u) {g}
      rw [Finset.union_eq_left.mpr (Finset.singleton_subset_iff.mpr (mk_mem_munnVertsWord u))] at h1
      simp only [scheiblichIdemp, Finset.prod_singleton] at h1; exact h1.symm
    have hverts_ux : munnVertsWord (u ++ [x]) = munnVertsWord u ∪ {h} := by
      ext y; rw [mem_munnVertsWord_append, mem_munnVertsWord_singleton, Finset.mem_union,
        Finset.mem_singleton, inv_mul_eq_one, inv_mul_eq_iff_eq_mul]
      refine ⟨?_, fun hy ↦ hy.elim Or.inl (Or.inr ∘ Or.inr)⟩
      rintro (hy | rfl | rfl); exacts [Or.inl hy, Or.inl (mk_mem_munnVertsWord u), Or.inr rfl]
    rw [FreeMonoid.ofList_append, map_mul, FreeMonoid.ofList_singleton, ih, ← FreeGroup.mul_mk,
      hverts_ux, scheiblichIdemp_union, show scheiblichIdemp {h} = (prefixIdemp h).val by
        simp only [scheiblichIdemp, Finset.prod_singleton]; rfl]
    calc (scheiblichIdemp (munnVertsWord u) * wordLift g) * mk (.of x)
        = scheiblichIdemp (munnVertsWord u) * ((prefixIdemp g).val * (wordLift g * mk
            (.of x))) := by
          nth_rw 1 [← heg]; simp only [mul_assoc]
      _ = scheiblichIdemp (munnVertsWord u) *
            ((prefixIdemp g).val * (prefixIdemp h).val * wordLift h) := by rw [scheiblich_step]
      _ = scheiblichIdemp (munnVertsWord u) * (prefixIdemp h).val * wordLift h := by
          simp only [← mul_assoc, heg]

/-- **Injectivity of `toExelMonoid`**: the canonical homomorphism from `FreeInverseMonoid α` into
`ExelMonoid (FreeGroup α)` is injective. -/
theorem toExelMonoid_injective : Function.Injective (toExelMonoid (α := α)) := by
  classical
  intro m₁ m₂ hEq; induction m₁ with | h w₁ => induction m₂ with | h w₂ =>
  rw [← FreeMonoid.ofList_toList w₁, ← FreeMonoid.ofList_toList w₂] at hEq ⊢
  have hsub : munnVertsWord w₁.toList = munnVertsWord w₂.toList := by
    simpa only [toExelMonoid_mk_ofList_subset] using congrArg InverseSemigroup.ExelMonoid.subset hEq
  have hval : FreeGroup.mk w₁.toList = FreeGroup.mk w₂.toList := by
    simpa only [toExelMonoid_val, toFreeGroup_mk, FreeMonoid.signedToFreeGroup_def,
      FreeMonoid.toList_ofList] using congrArg InverseSemigroup.ExelMonoid.val hEq
  rw [mk_ofList_eq_scheiblich w₁.toList, mk_ofList_eq_scheiblich w₂.toList, hsub, hval]

/-- **Scheiblich–Munn theorem (vertex form)**. -/
theorem mk_ofList_eq_iff_munnVerts {u v : List (α × Bool)} : mk (.ofList u) = mk (.ofList v) ↔
    munnVertsWord u = munnVertsWord v ∧ FreeGroup.mk u = FreeGroup.mk v := by
  rw [← toExelMonoid_injective.eq_iff, InverseSemigroup.ExelMonoid.ext_iff,
    toExelMonoid_mk_ofList_subset, toExelMonoid_mk_ofList_subset, toExelMonoid_val,
    toExelMonoid_val, toFreeGroup_mk, toFreeGroup_mk, FreeMonoid.signedToFreeGroup_def,
    FreeMonoid.signedToFreeGroup_def, FreeMonoid.toList_ofList, FreeMonoid.toList_ofList]

/-- **Scheiblich–Munn theorem (edge form)**. -/
theorem mk_ofList_eq_iff_munnEdges {u v : List (α × Bool)} : mk (.ofList u) = mk (.ofList v) ↔
    munnEdgesWord u = munnEdgesWord v ∧ FreeGroup.mk u = FreeGroup.mk v :=
  mk_ofList_eq_iff_munnVerts.trans (and_congr_left' munnEdgesWord_eq_iff_munnVertsWord_eq.symm)

/-- **Scheiblich–Munn theorem (subgraph form)**. -/
theorem mk_ofList_eq_iff_munnSubgraph {u v : List (α × Bool)} : mk (.ofList u) = mk (.ofList v) ↔
    munnSubgraphWord u = munnSubgraphWord v ∧ FreeGroup.mk u = FreeGroup.mk v :=
  mk_ofList_eq_iff_munnEdges.trans (and_congr_left' munnSubgraphWord_eq_iff_munnEdgesWord_eq.symm)

/-- The Munn vertex set $V_m \subseteq \mathrm{FG}(\alpha)$ of `m : FreeInverseMonoid α`. -/
@[expose] noncomputable def munnVerts (m : FreeInverseMonoid α) : Finset (FreeGroup α) :=
  (toExelMonoid m).subset

lemma munnVerts_def (m : FreeInverseMonoid α) : munnVerts m = (toExelMonoid m).subset := rfl

/-- The Munn edge set $E_m \subseteq \mathrm{FG}(\alpha) \times \alpha$ of `m`. -/
@[expose] noncomputable def munnEdges (m : FreeInverseMonoid α) : Finset (FreeGroup α × α) :=
  Quotient.lift (fun w : FreeMonoid (α × Bool) ↦ munnEdgesWord w.toList) (fun u v h ↦
    (mk_ofList_eq_iff_munnEdges.mp <| by
      rw [FreeMonoid.ofList_toList, FreeMonoid.ofList_toList]; exact mk_eq_mk_iff.mpr h).1) m

lemma munnEdges_def (w : FreeMonoid (α × Bool)) : munnEdges (mk w) = munnEdgesWord w.toList := rfl

/-- The Munn subgraph $T_m$ of `FreeGroup.cayleyGraph α` associated to `m : FreeInverseMonoid α`. -/
@[expose] noncomputable def munnSubgraph (m : FreeInverseMonoid α) :
    (FreeGroup.cayleyGraph α).Subgraph :=
  Quotient.lift (fun w : FreeMonoid (α × Bool) ↦ munnSubgraphWord w.toList) (fun u v h ↦
    (mk_ofList_eq_iff_munnSubgraph.mp <| by
      rw [FreeMonoid.ofList_toList, FreeMonoid.ofList_toList]; exact mk_eq_mk_iff.mpr h).1) m

lemma munnSubgraph_def (w : FreeMonoid (α × Bool)) :
    munnSubgraph (mk w) = munnSubgraphWord w.toList := rfl

@[simp, grind =] theorem munnVerts_mk_ofList (w : List (α × Bool)) :
    munnVerts (mk (.ofList w)) = munnVertsWord w := toExelMonoid_mk_ofList_subset w

@[simp, grind =] theorem munnEdges_mk_ofList (w : List (α × Bool)) :
    munnEdges (mk (.ofList w)) = munnEdgesWord w := by rw [munnEdges_def, FreeMonoid.toList_ofList]

@[simp, grind =] theorem munnSubgraph_mk_ofList (w : List (α × Bool)) :
    munnSubgraph (mk (.ofList w)) = munnSubgraphWord w := by
  rw [munnSubgraph_def, FreeMonoid.toList_ofList]

@[simp, grind =] theorem munnVerts_one : munnVerts (1 : FreeInverseMonoid α) = {1} := by
  rw [munnVerts_def, map_one, InverseSemigroup.ExelMonoid.one_subset]

@[simp, grind =] theorem munnEdges_one : munnEdges (1 : FreeInverseMonoid α) = ∅ := by
  change munnEdges (mk (.ofList [])) = ∅; rw [munnEdges_mk_ofList, munnEdgesWord_nil]

@[simp] theorem one_mem_munnVerts (m : FreeInverseMonoid α) : (1 : FreeGroup α) ∈ munnVerts m :=
  (toExelMonoid m).one_mem

@[simp] theorem toFreeGroup_mem_munnVerts (m : FreeInverseMonoid α) :
    toFreeGroup m ∈ munnVerts m := toExelMonoid_val m ▸ (toExelMonoid m).val_mem

@[simp, grind =] theorem mem_munnVerts_mul {m₁ m₂ : FreeInverseMonoid α} {g : FreeGroup α} :
    g ∈ munnVerts (m₁ * m₂) ↔ g ∈ munnVerts m₁ ∨ (toFreeGroup m₁)⁻¹ * g ∈ munnVerts m₂ := by
  rw [munnVerts_def, map_mul, InverseSemigroup.ExelMonoid.mem_mul_subset_iff, toExelMonoid_val,
    ← munnVerts_def, ← munnVerts_def]

@[simp, grind =] theorem mem_munnEdges_mul {m₁ m₂ : FreeInverseMonoid α} {e : FreeGroup α × α} :
    e ∈ munnEdges (m₁ * m₂) ↔
      e ∈ munnEdges m₁ ∨ ((toFreeGroup m₁)⁻¹ * e.1, e.2) ∈ munnEdges m₂ := by
  induction m₁ with | h w₁ => induction m₂ with | h w₂ =>
  rw [← FreeMonoid.ofList_toList w₁, ← FreeMonoid.ofList_toList w₂, ← map_mul,
    ← FreeMonoid.ofList_append, munnEdges_mk_ofList, munnEdges_mk_ofList, munnEdges_mk_ofList,
    mem_munnEdgesWord_append, toFreeGroup_mk, FreeMonoid.signedToFreeGroup_def,
    FreeMonoid.toList_ofList]

@[simp, grind =] theorem mem_munnVerts_star {m : FreeInverseMonoid α} {g : FreeGroup α} :
    g ∈ munnVerts (star m) ↔ toFreeGroup m * g ∈ munnVerts m := by
  rw [munnVerts_def, toExelMonoid_star, InverseSemigroup.ExelMonoid.mem_star_subset_iff,
    toExelMonoid_val, ← munnVerts_def]

@[simp, grind =] theorem mem_munnEdges_star {m : FreeInverseMonoid α} {e : FreeGroup α × α} :
    e ∈ munnEdges (star m) ↔ (toFreeGroup m * e.1, e.2) ∈ munnEdges m := by
  induction m with | h w => rw [star_mk, munnEdges_def, munnEdges_def, FreeMonoid.toList_signedStar,
    mem_munnEdgesWord_invRev, toFreeGroup_mk, FreeMonoid.signedToFreeGroup_def]

/-- Element-level edge–vertex characterization for Munn trees. -/
theorem mem_munnEdges_iff_verts {m : FreeInverseMonoid α} {e : FreeGroup α × α} :
    e ∈ munnEdges m ↔ e.1 ∈ munnVerts m ∧ e.1 * FreeGroup.of e.2 ∈ munnVerts m := by
  induction m with | h w => rw [← FreeMonoid.ofList_toList w, munnEdges_mk_ofList,
    munnVerts_mk_ofList, mem_munnEdgesWord_iff_verts]

/-- Equality of Munn edge sets is equivalent to equality of Munn vertex sets. -/
theorem munnEdges_eq_iff_munnVerts_eq {m₁ m₂ : FreeInverseMonoid α} :
    munnEdges m₁ = munnEdges m₂ ↔ munnVerts m₁ = munnVerts m₂ := by
  induction m₁ with | h w₁ => induction m₂ with | h w₂ => rw [← FreeMonoid.ofList_toList w₁,
    ← FreeMonoid.ofList_toList w₂, munnEdges_mk_ofList, munnEdges_mk_ofList, munnVerts_mk_ofList,
    munnVerts_mk_ofList, munnEdgesWord_eq_iff_munnVertsWord_eq]

/-- Equality of Munn subgraphs is equivalent to equality of Munn edge sets. -/
theorem munnSubgraph_eq_iff_munnEdges_eq {m₁ m₂ : FreeInverseMonoid α} :
    munnSubgraph m₁ = munnSubgraph m₂ ↔ munnEdges m₁ = munnEdges m₂ := by
  induction m₁ with | h w₁ => induction m₂ with | h w₂ => rw [← FreeMonoid.ofList_toList w₁,
    ← FreeMonoid.ofList_toList w₂, munnSubgraph_mk_ofList, munnSubgraph_mk_ofList,
    munnEdges_mk_ofList, munnEdges_mk_ofList, munnSubgraphWord_eq_iff_munnEdgesWord_eq]

/-- Extensionality on `FreeInverseMonoid α` via Munn vertex sets and `toFreeGroup`. -/
theorem ext_munnVerts {m₁ m₂ : FreeInverseMonoid α} :
    m₁ = m₂ ↔ munnVerts m₁ = munnVerts m₂ ∧ toFreeGroup m₁ = toFreeGroup m₂ := by
  rw [← toExelMonoid_injective.eq_iff, InverseSemigroup.ExelMonoid.ext_iff, ← munnVerts_def,
    ← munnVerts_def, toExelMonoid_val, toExelMonoid_val]

/-- Extensionality on `FreeInverseMonoid α` via Munn edge sets and `toFreeGroup`. -/
theorem ext_munnEdges {m₁ m₂ : FreeInverseMonoid α} :
    m₁ = m₂ ↔ munnEdges m₁ = munnEdges m₂ ∧ toFreeGroup m₁ = toFreeGroup m₂ :=
  ext_munnVerts.trans (and_congr_left' munnEdges_eq_iff_munnVerts_eq.symm)

/-- Extensionality on `FreeInverseMonoid α` via Munn subgraphs and `toFreeGroup`. -/
theorem ext_munnSubgraph {m₁ m₂ : FreeInverseMonoid α} :
    m₁ = m₂ ↔ munnSubgraph m₁ = munnSubgraph m₂ ∧ toFreeGroup m₁ = toFreeGroup m₂ :=
  ext_munnEdges.trans (and_congr_left' munnSubgraph_eq_iff_munnEdges_eq.symm)

/-- Characterization of the natural partial order on `FreeInverseMonoid α`. -/
theorem naturalLE_iff {m₁ m₂ : FreeInverseMonoid α} : InverseSemigroup.NaturalLE m₁ m₂ ↔
    toFreeGroup m₁ = toFreeGroup m₂ ∧ munnVerts m₂ ⊆ munnVerts m₁ := by
  rw [InverseSemigroup.naturalLE_iff, ← toExelMonoid_injective.eq_iff, map_mul, map_mul,
    toExelMonoid_star, ← InverseSemigroup.naturalLE_iff, InverseSemigroup.ExelMonoid.naturalLE_iff,
    toExelMonoid_val, toExelMonoid_val, ← munnVerts_def, ← munnVerts_def]

/-- Characterization of the minimum group congruence $\sigma$ on `FreeInverseMonoid α`. -/
theorem minGroupCon_iff {m₁ m₂ : FreeInverseMonoid α} :
    InverseSemigroup.minGroupCon (FreeInverseMonoid α) m₁ m₂ ↔
      toFreeGroup m₁ = toFreeGroup m₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ InverseSemigroup.minGroupCon_iff.mpr
    ⟨(star m₁ * m₁) * (star m₂ * m₂), InverseSemigroup.mul_mem_idempotents
      (InverseSemigroup.star_mul_self_mem_idempotents m₁)
      (InverseSemigroup.star_mul_self_mem_idempotents m₂), ext_munnVerts.mpr ?_⟩⟩
  · obtain ⟨_, hu₁, hu₂⟩ := InverseSemigroup.minGroupCon_iff_exists_naturalLE.mp h
    exact (naturalLE_iff.mp hu₁).1.symm.trans (naturalLE_iff.mp hu₂).1
  · refine ⟨Finset.ext fun g ↦ ?_, by
      simp only [map_mul, toFreeGroup_star, h, inv_mul_cancel, mul_one]⟩
    simp only [mem_munnVerts_mul, mem_munnVerts_star, map_mul, toFreeGroup_star, h,
      inv_mul_cancel, inv_one, one_mul, mul_inv_cancel_left]; tauto

/-- Every free inverse monoid `FreeInverseMonoid α` is an $F$-inverse monoid. -/
theorem isFInverse : InverseSemigroup.IsFInverse (FreeInverseMonoid α) := fun s ↦ by
  classical
  have hmw : toFreeGroup (mk (.ofList (toFreeGroup s).toWord)) = toFreeGroup s := by
    rw [toFreeGroup_mk, FreeMonoid.signedToFreeGroup_def, FreeMonoid.toList_ofList,
      FreeGroup.mk_toWord]
  refine ⟨mk (.ofList (toFreeGroup s).toWord), minGroupCon_iff.mpr hmw, fun t ht ↦ ?_⟩
  have htg : toFreeGroup t = toFreeGroup s := minGroupCon_iff.mp ht
  refine naturalLE_iff.mpr ⟨htg.trans hmw.symm, ?_⟩; rw [munnVerts_mk_ofList]
  induction t with | h w =>
  rw [← FreeMonoid.ofList_toList w, munnVerts_mk_ofList]
  refine munnVertsWord_subset_of_isReduced FreeGroup.isReduced_toWord ?_
  rw [FreeGroup.mk_toWord, ← htg, toFreeGroup_mk, FreeMonoid.signedToFreeGroup_def]
  exact mk_mem_munnVertsWord w.toList

end ScheiblichMunn

/-! ### 4. Idempotents, Even Word Length, Geodesic Visit Factorizations, and Nontriviality -/

section IdempotentsAndVisits
variable {α : Type*}

/-- An element `m : FreeInverseMonoid α` is idempotent if and only if `toFreeGroup m = 1`. -/
theorem isIdempotentElem_iff_toFreeGroup_eq_one {m : FreeInverseMonoid α} :
    IsIdempotentElem m ↔ toFreeGroup m = 1 :=
  ⟨fun hm ↦ mul_left_cancel ((map_mul toFreeGroup m m).symm.trans
      ((congrArg toFreeGroup hm.eq).trans (mul_one _).symm)),
   fun h1 ↦ ext_munnVerts.mpr ⟨Finset.ext fun g ↦ by
      rw [mem_munnVerts_mul, h1, inv_one, one_mul, or_self], by rw [map_mul, h1, mul_one]⟩⟩

/-- Every signed word `w` representing `1` in `FreeGroup α` has even length. -/
theorem even_length_of_mk_eq_one {w : List (α × Bool)} (h : FreeGroup.mk w = 1) :
    Even w.length := by
  obtain ⟨L, hwL, hnil⟩ := FreeGroup.Red.exact.mp (h.trans FreeGroup.one_eq_mk)
  rw [FreeGroup.Red.nil_iff.mp hnil] at hwL
  obtain ⟨n, hn⟩ := hwL.length; simp only [List.length_nil, zero_add] at hn; exact ⟨n, by omega⟩

/-- Every signed word `w` representing an idempotent in `FreeInverseMonoid α` has even length. -/
theorem even_length_of_isIdempotentElem {w : List (α × Bool)}
    (h : IsIdempotentElem (mk (.ofList w))) : Even w.length :=
  even_length_of_mk_eq_one (by simpa only [toFreeGroup_mk, FreeMonoid.signedToFreeGroup_def,
    FreeMonoid.toList_ofList] using isIdempotentElem_iff_toFreeGroup_eq_one.mp h)

/-- **Single-letter first-visit decomposition**: if `FreeGroup.mk [x] ∈ munnVertsWord z`, then `z`
factors at the first visit to `FreeGroup.mk [x]` as `z = e ++ [x] ++ z'` with `FreeGroup.mk e = 1`
and `FreeGroup.mk [x] ∉ munnVertsWord e`, and every reduced extension `x :: r` visited by `z` has
`FreeGroup.mk r ∈ munnVertsWord z'`. -/
theorem exists_firstVisit_singleton {x : α × Bool} {z : List (α × Bool)}
    (hx : FreeGroup.mk [x] ∈ munnVertsWord z) :
    ∃ e z' : List (α × Bool), z = e ++ [x] ++ z' ∧ FreeGroup.mk e = 1 ∧
      FreeGroup.mk [x] ∉ munnVertsWord e ∧
      ∀ r : List (α × Bool), FreeGroup.IsReduced (x :: r) →
        FreeGroup.mk (x :: r) ∈ munnVertsWord z → FreeGroup.mk r ∈ munnVertsWord z' := by
  classical
  have hex : ∃ n ≤ z.length, FreeGroup.mk (z.take n) = FreeGroup.mk [x] := by
    obtain ⟨p, ⟨t, rfl⟩, hmk⟩ := mem_munnVertsWord_iff_prefix.mp hx
    exact ⟨p.length, by rw [List.length_append]; exact Nat.le_add_right _ _,
      by rwa [List.take_left]⟩
  let k : ℕ := Nat.find hex; have hk_le : k ≤ z.length := (Nat.find_spec hex).1
  have hk_mk : FreeGroup.mk (z.take k) = FreeGroup.mk [x] := (Nat.find_spec hex).2
  have hk_pos : 0 < k := Nat.pos_of_ne_zero fun hk0 ↦ by
    rw [hk0, List.take_zero, ← FreeGroup.one_eq_mk] at hk_mk; rcases x with ⟨a, _ | _⟩
    · exact inv_ne_one.mpr (FreeGroup.of_ne_one a) (FreeGroup.mk_singleton_false a ▸ hk_mk.symm)
    · exact FreeGroup.of_ne_one a hk_mk.symm
  let m := k - 1; have hkm : k = m + 1 := (Nat.succ_pred_eq_of_pos hk_pos).symm
  have hm_lt : m < z.length := by omega
  let e := z.take m; let y := z[m]; let z' := z.drop (m + 1)
  have htake_succ : z.take (m + 1) = e ++ [y] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hm_lt]; rfl
  have hz_eq : z = e ++ [y] ++ z' := by rw [← htake_succ, List.take_append_drop]
  have hx_not_e : FreeGroup.mk [x] ∉ munnVertsWord e := fun hmem ↦ by
    obtain ⟨q, ⟨t, hqt⟩, hq_mk⟩ := mem_munnVertsWord_iff_prefix.mp hmem
    have hq_len : q.length ≤ m := by
      have h1 := congrArg List.length hqt
      rw [List.length_append, List.length_take_of_le (Nat.le_of_lt hm_lt)] at h1; omega
    have hq_take : q = z.take q.length :=
      (by rw [← hqt, List.take_left] : e.take q.length = q).symm.trans
        (by rw [show e = z.take m from rfl, List.take_take, Nat.min_eq_left hq_len])
    exact Nat.find_min hex (by omega : q.length < k) ⟨by omega, hq_take ▸ hq_mk⟩
  have he_mul_y : FreeGroup.mk e * FreeGroup.mk [y] = FreeGroup.mk [x] := by
    rw [FreeGroup.mul_mk, ← htake_succ, ← hkm, hk_mk]
  have hy_eq_x : y = x := by
    by_contra hne; let y' : α × Bool := (y.1, !y.2)
    have hred : FreeGroup.IsReduced [x, y'] := by
      refine FreeGroup.isReduced_cons_cons.mpr ⟨fun h1 ↦ ?_, FreeGroup.IsReduced.singleton⟩
      by_contra h2; apply hne; rcases x with ⟨a₁, b₁⟩; rcases y with ⟨a₂, b₂⟩
      dsimp only [y'] at h1 h2; subst h1; cases b₁ <;> cases b₂ <;> simp_all
    exact hx_not_e (mk_singleton_mem_munnVertsWord_iff_exists_isReduced.mpr
      ⟨FreeGroup.mk e, mk_mem_munnVertsWord e, [y'], hred, by
        rw [eq_mul_inv_of_mul_eq he_mul_y, FreeGroup.inv_mk_singleton]; rfl⟩)
  rw [hy_eq_x] at hz_eq he_mul_y
  have he_one : FreeGroup.mk e = 1 := mul_right_cancel (he_mul_y.trans (one_mul _).symm)
  refine ⟨e, z', hz_eq, he_one, hx_not_e, fun r hr hxr ↦ ?_⟩
  rw [hz_eq, mem_munnVertsWord_append] at hxr; rcases hxr with hex_mem | hz'_mem
  · rw [mem_munnVertsWord_append, he_one, inv_one, one_mul, mem_munnVertsWord_singleton] at hex_mem
    rcases hex_mem with he_mem | h1_eq | hx_eq
    · exfalso; exact hx_not_e (mk_singleton_mem_munnVertsWord_iff_exists_isReduced.mpr
        ⟨FreeGroup.mk (x :: r), he_mem, r, hr, rfl⟩)
    · nomatch hr.eq_of_mk_eq FreeGroup.IsReduced.nil (h1_eq.trans FreeGroup.one_eq_mk)
    · injection hr.eq_of_mk_eq FreeGroup.IsReduced.singleton hx_eq with _ hr_nil
      subst hr_nil; exact one_mem_munnVertsWord z'
  · rw [← FreeGroup.mul_mk, he_one, one_mul] at hz'_mem
    rwa [show FreeGroup.mk (x :: r) = FreeGroup.mk [x] * FreeGroup.mk r from rfl,
      inv_mul_cancel_left] at hz'_mem

/-- **First-visit decomposition along a freely reduced word**. -/
theorem exists_firstVisit_isReduced {r z : List (α × Bool)} (hr : FreeGroup.IsReduced r)
    (hmem : FreeGroup.mk r ∈ munnVertsWord z) :
    ∃ (es : Fin r.length → List (α × Bool)) (rest : List (α × Bool)),
      z = (List.ofFn fun i : Fin r.length ↦ es i ++ [r[i]]).flatten ++ rest ∧
      ∀ i : Fin r.length, FreeGroup.mk (es i) = 1 ∧ FreeGroup.mk [r[i]] ∉ munnVertsWord (es i) := by
  induction r generalizing z with
  | nil => exact ⟨Fin.elim0, z, rfl, fun i ↦ Fin.elim0 i⟩
  | cons x r' ih =>
    obtain ⟨e₀, z', hz_eq, he₀_one, he₀_not, htail⟩ := exists_firstVisit_singleton
      (mk_singleton_mem_munnVertsWord_iff_exists_isReduced.mpr
        ⟨FreeGroup.mk (x :: r'), hmem, r', hr, rfl⟩)
    obtain ⟨es', rest, hz'_eq, hes'⟩ :=
      ih (hr.infix (List.suffix_cons x r').isInfix) (htail r' hr hmem)
    refine ⟨Fin.cons e₀ es', rest, ?_, Fin.cases ⟨he₀_one, he₀_not⟩ fun j ↦ by
      simpa only [Fin.cons_succ, Fin.getElem_fin, Fin.val_succ, List.getElem_cons_succ]
        using hes' j⟩
    rw [List.ofFn_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, List.flatten_cons, List.append_assoc] at hz_eq hz'_eq ⊢
    rw [hz'_eq] at hz_eq; exact hz_eq

private lemma invRev_ofFn_flatten {n : ℕ} (g : Fin n → List (α × Bool)) :
    FreeGroup.invRev (List.ofFn g).flatten =
      (List.ofFn fun i : Fin n ↦ FreeGroup.invRev (g i.rev)).flatten := by
  induction n with
  | zero => simp only [List.ofFn_zero, List.flatten_nil, FreeGroup.invRev_empty]
  | succ m ih =>
    rw [List.ofFn_succ', List.concat_eq_append, List.flatten_append, List.flatten_singleton,
      FreeGroup.invRev_append, ih, List.ofFn_succ, List.flatten_cons]
    simp only [Fin.rev_zero, Fin.rev_succ]

private lemma mk_flatten_ofFn_append {n : ℕ} (e : Fin n → List (α × Bool)) (a : Fin n → α × Bool)
    (he : ∀ i, FreeGroup.mk (e i) = 1) :
    FreeGroup.mk (List.ofFn fun i : Fin n ↦ e i ++ [a i]).flatten = FreeGroup.mk (List.ofFn a) := by
  induction n with
  | zero => simp only [List.ofFn_zero, List.flatten_nil]
  | succ m ih =>
    rw [List.ofFn_succ, List.flatten_cons, ← FreeGroup.mul_mk, ← FreeGroup.mul_mk, he 0, one_mul,
      ih (fun j ↦ e j.succ) (fun j ↦ a j.succ) (fun j ↦ he j.succ), List.ofFn_succ]; rfl

private lemma invRev_getElem {r : List (α × Bool)} {j : ℕ} (hj : j < r.length) :
    (FreeGroup.invRev r)[r.length - 1 - j]'(by rw [FreeGroup.invRev_length]; omega) =
      (r[j].1, !r[j].2) := by
  have hi : r.length - 1 - (r.length - 1 - j) = j := by omega
  simp only [FreeGroup.invRev, List.getElem_reverse, List.length_map, List.getElem_map, hi]

/-- **Last-visit decomposition along a freely reduced word**. -/
theorem exists_lastVisit_isReduced {r z : List (α × Bool)} (hr : FreeGroup.IsReduced r)
    (hz : FreeGroup.mk z = FreeGroup.mk r) :
    ∃ (lead : List (α × Bool)) (fs : Fin r.length → List (α × Bool)),
      z = lead ++ (List.ofFn fun i : Fin r.length ↦ [r[i]] ++ fs i).flatten ∧
      FreeGroup.mk lead = 1 ∧
      ∀ i : Fin r.length, FreeGroup.mk (fs i) = 1 ∧
        FreeGroup.mk [(r[i].1, !r[i].2)] ∉ munnVertsWord (FreeGroup.invRev (fs i)) := by
  have hmem : FreeGroup.mk (FreeGroup.invRev r) ∈ munnVertsWord (FreeGroup.invRev z) := by
    rw [← FreeGroup.inv_mk, ← hz, FreeGroup.inv_mk]; exact mk_mem_munnVertsWord _
  obtain ⟨es, rest, hinv_eq, hes⟩ := exists_firstVisit_isReduced hr.invRev hmem
  have hlen : (FreeGroup.invRev r).length = r.length := FreeGroup.invRev_length
  let idx (i : Fin r.length) : Fin (FreeGroup.invRev r).length :=
    ⟨r.length - 1 - i.val, by rw [hlen]; omega⟩
  let fs (i : Fin r.length) : List (α × Bool) := FreeGroup.invRev (es (idx i))
  refine ⟨FreeGroup.invRev rest, fs, ?_, ?_, fun i ↦ ?_⟩
  · have hz_eq := congrArg FreeGroup.invRev hinv_eq
    rw [FreeGroup.invRev_invRev, FreeGroup.invRev_append, invRev_ofFn_flatten] at hz_eq
    refine hz_eq.trans (congrArg (FreeGroup.invRev rest ++ ·) (congrArg List.flatten ?_))
    refine List.ext_getElem (by simp only [List.length_ofFn, hlen]) fun k _ hk ↦ ?_
    simp only [List.length_ofFn] at hk; let i₀ : Fin r.length := ⟨k, hk⟩
    have hrev_idx : (⟨k, by rw [hlen]; exact hk⟩ : Fin (FreeGroup.invRev r).length).rev =
        idx i₀ := Fin.ext (by simp only [Fin.val_rev, idx, i₀, hlen]; omega)
    have hget : (FreeGroup.invRev r)[idx i₀] = (r[k].1, !r[k].2) := invRev_getElem hk
    rw [List.getElem_ofFn, List.getElem_ofFn, hrev_idx, FreeGroup.invRev_append, hget]
    simp only [FreeGroup.invRev, List.map_cons, List.map_nil, Bool.not_not, List.reverse_cons,
      List.reverse_nil, List.nil_append, List.singleton_append, fs]; rfl
  · have hmk := congrArg FreeGroup.mk hinv_eq
    have hof : (List.ofFn fun j : Fin (FreeGroup.invRev r).length ↦ (FreeGroup.invRev r)[j]) =
        FreeGroup.invRev r := List.ofFn_getElem
    rw [← FreeGroup.mul_mk, mk_flatten_ofFn_append _ _ (fun j ↦ (hes j).1), hof,
      ← FreeGroup.inv_mk, hz] at hmk
    rw [← FreeGroup.inv_mk, mul_left_cancel (hmk.symm.trans (mul_one _).symm), inv_one]
  · have hget : (FreeGroup.invRev r)[idx i] = (r[i].1, !r[i].2) := invRev_getElem i.isLt
    exact ⟨by rw [show fs i = FreeGroup.invRev (es (idx i)) from rfl, ← FreeGroup.inv_mk,
      (hes (idx i)).1, inv_one],
      by simpa only [fs, FreeGroup.invRev_invRev, hget] using (hes (idx i)).2⟩

/-- Whenever `α` is nonempty, `FreeInverseMonoid α` is nontrivial. -/
instance instNontrivial [Nonempty α] : Nontrivial (FreeInverseMonoid α) :=
  let ⟨a⟩ := ‹Nonempty α›; ⟨⟨1, of a, fun h ↦ FreeGroup.one_ne_of a
    (by simpa only [map_one, toFreeGroup_of] using congrArg toFreeGroup h)⟩⟩

/-- For any `a : α`, the idempotent `of a * star (of a)` is distinct from `1`. -/
theorem of_mul_star_of_ne_one (a : α) : of a * star (of a) ≠ 1 := fun h ↦ by
  have hmem : FreeGroup.of a ∈ munnVerts (of a * star (of a)) :=
    mem_munnVerts_mul.mpr (Or.inl (toFreeGroup_of a ▸ toFreeGroup_mem_munnVerts (of a)))
  rw [h, munnVerts_one, Finset.mem_singleton] at hmem; exact FreeGroup.of_ne_one a hmem

/-- Concrete non-vacuity witness on `FreeInverseMonoid Bool`: `of true * star (of true) ≠ 1`. -/
theorem of_true_mul_star_ne_one : of true * star (of true) ≠ (1 : FreeInverseMonoid Bool) :=
  of_mul_star_of_ne_one true

/-- Concrete non-vacuity witness: `of true * star (of true)` projects to `1` in `FreeGroup Bool`. -/
theorem toFreeGroup_of_true_mul_star :
    toFreeGroup (of true * star (of true) : FreeInverseMonoid Bool) = 1 := by
  rw [map_mul, toFreeGroup_of, toFreeGroup_star, toFreeGroup_of, mul_inv_cancel]

/-- Concrete witness: `of true * star (of true)` and `star (of true) * of true` are distinct. -/
theorem of_true_mul_star_ne_star_mul_of_true :
    (of true * star (of true) : FreeInverseMonoid Bool) ≠ star (of true) * of true := fun h ↦ by
  have hmem : FreeGroup.of true ∈ munnVerts (of true * star (of true) : FreeInverseMonoid Bool) :=
    mem_munnVerts_mul.mpr (Or.inl (toFreeGroup_of true ▸ toFreeGroup_mem_munnVerts (of true)))
  rw [h, mem_munnVerts_mul, mem_munnVerts_star, toFreeGroup_star, toFreeGroup_of, inv_inv,
    or_self, show (of true : FreeInverseMonoid Bool) = mk (.ofList [(true, true)]) from rfl,
    munnVerts_mk_ofList, mem_munnVertsWord_singleton] at hmem
  rcases hmem with h1 | h2
  · have hred : FreeGroup.IsReduced [(true, true), (true, true)] :=
      FreeGroup.isReduced_cons_cons.mpr ⟨fun _ ↦ rfl, FreeGroup.IsReduced.singleton⟩
    nomatch hred.eq_of_mk_eq FreeGroup.IsReduced.nil (h1.trans FreeGroup.one_eq_mk)
  · exact FreeGroup.of_ne_one true (mul_left_cancel (h2.trans (mul_one _).symm))
end IdempotentsAndVisits
end FreeInverseMonoid

end PaperLib
