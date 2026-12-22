/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Words.DeBruijn
public import PaperLib.Combinatorics.WordRepresentable.Uniformization
public import Mathlib.Combinatorics.Digraph.Orientation

/-!
# Simplified de Bruijn Graphs and Petyuk's Conjecture

This module formalizes the simplified de Bruijn graph `SimpleGraph.simplifiedDeBruijnGraph α n`
over an arbitrary alphabet `α` and word length `n : ℕ`, introduced by A. V. Petyuk (2022), together
with its functoriality under alphabet embeddings and equivalences, its word-reversal automorphism,
small-dimension characterizations, and Petyuk's Conjecture on non-word-representability for `n ≥ 4`
and alphabet size `k ≥ 3`. All results in this module are proved under standard Lean axioms.

Given the `n`-dimensional de Bruijn digraph `deBruijnDigraph α n` on exact-length-`n` words
`DeBruijnVertex α n`, the simplified de Bruijn graph `simplifiedDeBruijnGraph α n` is its
orientation-forgetting loopless underlying simple graph
`(deBruijnDigraph α n).toSimpleGraphInclusive`: two distinct length-`n` words `u ≠ v` are adjacent
if and only if either `DeBruijnAdj u v` or `DeBruijnAdj v u` holds (for `n ≥ 1`, deleting the first
letter of one yields the length-`(n - 1)` prefix of the other).

## Main declarations

- `SimpleGraph.simplifiedDeBruijnGraph`, `SimpleGraph.simplifiedDeBruijnGraph_def`,
  `SimpleGraph.simplifiedDeBruijnGraph_adj`,
  `SimpleGraph.simplifiedDeBruijnGraph_adj_iff_drop_take`,
  `SimpleGraph.instDecidableRelSimplifiedDeBruijnGraphAdj`:
  the simplified de Bruijn simple graph carrier, adjacency characterizations, and decidability.
- `SimpleGraph.simplifiedDeBruijnGraphEmbMap`, `SimpleGraph.simplifiedDeBruijnGraphIsoEquiv`,
  `SimpleGraph.simplifiedDeBruijnGraphRevIso`:
  induced graph embeddings `simplifiedDeBruijnGraph α n ↪g simplifiedDeBruijnGraph β n` from
  alphabet injections `α ↪ β`, graph isomorphisms from alphabet equivalences `α ≃ β`, and the
  involutive word-reversal graph automorphism.
- `SimpleGraph.simplifiedDeBruijnGraph_zero_eq_bot`,
  `SimpleGraph.simplifiedDeBruijnGraph_eq_bot_of_subsingleton`,
  `SimpleGraph.simplifiedDeBruijnGraphOneIsoTop`,
  `SimpleGraph.isWordRepresentable_simplifiedDeBruijnGraph_zero`,
  `SimpleGraph.isWordRepresentable_simplifiedDeBruijnGraph_one`:
  base-case characterizations at `n = 0`, subsingleton alphabets, and `n = 1` (isomorphic to the
  complete graph `⊤ : SimpleGraph α`), together with unconditional word-representability over
  finite alphabets `Fin k` at `n = 0` and `n = 1`.
- `SimpleGraph.PetyukConjecture`, `SimpleGraph.petyukConjecture_def`,
  `SimpleGraph.petyukConjecture_iff`, `SimpleGraph.petyukConjecture_iff_three`,
  `SimpleGraph.PetyukConjecture.not_isWordRepresentable_of_embedding`:
  Petyuk's Conjecture (2022) that `simplifiedDeBruijnGraph (Fin k) n` is not word-representable
  for all `n ≥ 4` and `k ≥ 3`, its exact equivalence with the ternary specialization `k = 3`, and
  conditional non-word-representability over any alphabet admitting an injection from `Fin 3`.

## References

* Sumin Huang, Sergey Kitaev, Artem Pyatkin, *An embedding technique in the study of
  word-representabiliy of graphs*, arXiv:2312.10377 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

section SimplifiedDeBruijn

/-- The *simplified de Bruijn graph* `S(n, α)` over an alphabet `α` and word length `n : ℕ`,
defined as the inclusive loopless underlying simple graph of `deBruijnDigraph α n` (removing arc
orientations and self-loops and identifying antiparallel arcs). Introduced for finite alphabets by
A. V. Petyuk (2022). -/
@[expose]
def simplifiedDeBruijnGraph (α : Type*) (n : ℕ) : SimpleGraph (DeBruijnVertex α n) :=
  (deBruijnDigraph α n).toSimpleGraphInclusive

/-- Definitional unfolding of `SimpleGraph.simplifiedDeBruijnGraph`. -/
lemma simplifiedDeBruijnGraph_def (α : Type*) (n : ℕ) :
    simplifiedDeBruijnGraph α n = (deBruijnDigraph α n).toSimpleGraphInclusive :=
  rfl

/-- Two vertices `u` and `v` are adjacent in `simplifiedDeBruijnGraph α n` if and only if they are
distinct and joined by a directed de Bruijn shift arc in at least one direction. -/
@[simp, grind =]
theorem simplifiedDeBruijnGraph_adj {α : Type*} {n : ℕ} {u v : DeBruijnVertex α n} :
    (simplifiedDeBruijnGraph α n).Adj u v ↔ u ≠ v ∧ (DeBruijnAdj u v ∨ DeBruijnAdj v u) :=
  fromRel_adj (deBruijnDigraph α n).Adj u v

/-- Shift-overlap characterization of adjacency in `simplifiedDeBruijnGraph α n` for `1 ≤ n`:
two vertices `u` and `v` are adjacent if and only if `u ≠ v` and deleting the first letter of one
yields the length-`(n - 1)` prefix of the other. -/
theorem simplifiedDeBruijnGraph_adj_iff_drop_take {α : Type*} {n : ℕ} (hn : 1 ≤ n)
    {u v : DeBruijnVertex α n} :
    (simplifiedDeBruijnGraph α n).Adj u v ↔
      u ≠ v ∧ (u.val.drop 1 = v.val.take (n - 1) ∨ v.val.drop 1 = u.val.take (n - 1)) := by
  rw [simplifiedDeBruijnGraph_adj, deBruijnAdj_iff_drop_eq_take hn,
    deBruijnAdj_iff_drop_eq_take hn]

/-- Decidability of adjacency in `simplifiedDeBruijnGraph α n` when `α` has decidable equality. -/
instance instDecidableRelSimplifiedDeBruijnGraphAdj {α : Type*} [DecidableEq α] (n : ℕ) :
    DecidableRel (simplifiedDeBruijnGraph α n).Adj :=
  fun _ _ ↦ decidable_of_iff _ simplifiedDeBruijnGraph_adj.symm

private lemma deBruijnAdj_map_iff {α β : Type*} (f : α ↪ β) {n : ℕ}
    {u v : DeBruijnVertex α n} :
    DeBruijnAdj (DeBruijnVertex.mk (u.val.map f) ((List.length_map f).trans u.length_val))
        (DeBruijnVertex.mk (v.val.map f) ((List.length_map f).trans v.length_val)) ↔
      DeBruijnAdj u v := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · constructor <;> rintro ⟨x, a, _, hu, _⟩
    · have hlen : (u.val.map f).length = 0 := (List.length_map f).trans u.length_val
      rw [DeBruijnVertex.val_mk] at hu
      rw [hu, List.length_cons] at hlen
      omega
    · have hlen : u.val.length = 0 := u.length_val
      rw [hu, List.length_cons] at hlen
      omega
  · rw [deBruijnAdj_iff_drop_eq_take hn, deBruijnAdj_iff_drop_eq_take hn]
    simp only [DeBruijnVertex.val_mk, ← List.map_drop, ← List.map_take]
    exact (List.map_injective_iff.mpr f.injective).eq_iff

/-- An alphabet injection `f : α ↪ β` induces an induced-subgraph embedding
`simplifiedDeBruijnGraph α n ↪g simplifiedDeBruijnGraph β n` by letterwise mapping. -/
@[expose]
def simplifiedDeBruijnGraphEmbMap {α β : Type*} (f : α ↪ β) (n : ℕ) :
    simplifiedDeBruijnGraph α n ↪g simplifiedDeBruijnGraph β n where
  toFun u := DeBruijnVertex.mk (u.val.map f) ((List.length_map f).trans u.length_val)
  inj' u v h := DeBruijnVertex.ext <|
    (List.map_injective_iff.mpr f.injective) (congrArg DeBruijnVertex.val h)
  map_rel_iff' {u v} := by
    let uf : DeBruijnVertex β n :=
      DeBruijnVertex.mk (u.val.map f) ((List.length_map f).trans u.length_val)
    let vf : DeBruijnVertex β n :=
      DeBruijnVertex.mk (v.val.map f) ((List.length_map f).trans v.length_val)
    change (simplifiedDeBruijnGraph β n).Adj uf vf ↔ (simplifiedDeBruijnGraph α n).Adj u v
    have hinj : uf = vf ↔ u = v :=
      ⟨fun h ↦ DeBruijnVertex.ext <|
        (List.map_injective_iff.mpr f.injective) (congrArg DeBruijnVertex.val h),
        fun h ↦ by subst h; rfl⟩
    simp only [simplifiedDeBruijnGraph_adj, ne_eq, hinj, uf, vf, deBruijnAdj_map_iff]

/-- Underlying word of `simplifiedDeBruijnGraphEmbMap f n u`. -/
@[simp, grind =]
lemma simplifiedDeBruijnGraphEmbMap_apply_val {α β : Type*} (f : α ↪ β) (n : ℕ)
    (u : DeBruijnVertex α n) :
    (simplifiedDeBruijnGraphEmbMap f n u).val = u.val.map f :=
  rfl

/-- An alphabet equivalence `e : α ≃ β` induces a graph isomorphism
`simplifiedDeBruijnGraph α n ≃g simplifiedDeBruijnGraph β n` by letterwise relabeling. -/
@[expose]
def simplifiedDeBruijnGraphIsoEquiv {α β : Type*} (e : α ≃ β) (n : ℕ) :
    simplifiedDeBruijnGraph α n ≃g simplifiedDeBruijnGraph β n where
  toFun u := DeBruijnVertex.mk (u.val.map e) ((List.length_map e).trans u.length_val)
  invFun v := DeBruijnVertex.mk (v.val.map e.symm) ((List.length_map e.symm).trans v.length_val)
  left_inv u := DeBruijnVertex.ext (by simp [List.map_map])
  right_inv v := DeBruijnVertex.ext (by simp [List.map_map])
  map_rel_iff' {u v} := (simplifiedDeBruijnGraphEmbMap e.toEmbedding n).map_rel_iff'

/-- Underlying word of `simplifiedDeBruijnGraphIsoEquiv e n u`. -/
@[simp, grind =]
lemma simplifiedDeBruijnGraphIsoEquiv_apply_val {α β : Type*} (e : α ≃ β) (n : ℕ)
    (u : DeBruijnVertex α n) :
    (simplifiedDeBruijnGraphIsoEquiv e n u).val = u.val.map e :=
  rfl

/-- Underlying word of `(simplifiedDeBruijnGraphIsoEquiv e n).symm v`. -/
@[simp, grind =]
lemma simplifiedDeBruijnGraphIsoEquiv_symm_apply_val {α β : Type*} (e : α ≃ β) (n : ℕ)
    (v : DeBruijnVertex β n) :
    ((simplifiedDeBruijnGraphIsoEquiv e n).symm v).val = v.val.map e.symm :=
  rfl

private lemma deBruijnAdj_reverse_iff {α : Type*} {n : ℕ} {u v : DeBruijnVertex α n} :
    DeBruijnAdj (DeBruijnVertex.mk u.val.reverse (u.val.length_reverse.trans u.length_val))
        (DeBruijnVertex.mk v.val.reverse (v.val.length_reverse.trans v.length_val)) ↔
      DeBruijnAdj v u := by
  constructor
  · rintro ⟨x, a, b, hu, hv⟩
    rw [DeBruijnVertex.val_mk] at hu hv
    refine ⟨x.reverse, b, a, ?_, ?_⟩
    · have hv' := congrArg List.reverse hv
      simpa using hv'
    · have hu' := congrArg List.reverse hu
      simpa using hu'
  · rintro ⟨x, a, b, hv, hu⟩
    refine ⟨x.reverse, b, a, ?_, ?_⟩
    · simp [hu]
    · simp [hv]

/-- Word reversal induces an involutive graph automorphism of `simplifiedDeBruijnGraph α n`. -/
@[expose]
def simplifiedDeBruijnGraphRevIso (α : Type*) (n : ℕ) :
    simplifiedDeBruijnGraph α n ≃g simplifiedDeBruijnGraph α n where
  toFun u := DeBruijnVertex.mk u.val.reverse (u.val.length_reverse.trans u.length_val)
  invFun u := DeBruijnVertex.mk u.val.reverse (u.val.length_reverse.trans u.length_val)
  left_inv u := DeBruijnVertex.ext u.val.reverse_reverse
  right_inv u := DeBruijnVertex.ext u.val.reverse_reverse
  map_rel_iff' {u v} := by
    let ur : DeBruijnVertex α n :=
      DeBruijnVertex.mk u.val.reverse (u.val.length_reverse.trans u.length_val)
    let vr : DeBruijnVertex α n :=
      DeBruijnVertex.mk v.val.reverse (v.val.length_reverse.trans v.length_val)
    change (simplifiedDeBruijnGraph α n).Adj ur vr ↔ (simplifiedDeBruijnGraph α n).Adj u v
    have hrev_eq : ur = vr ↔ u = v :=
      ⟨fun h ↦ DeBruijnVertex.ext <|
        List.reverse_injective (congrArg DeBruijnVertex.val h),
        fun h ↦ by subst h; rfl⟩
    simp only [simplifiedDeBruijnGraph_adj, ne_eq, hrev_eq, ur, vr, deBruijnAdj_reverse_iff,
      or_comm]

/-- Underlying word of `simplifiedDeBruijnGraphRevIso α n u`. -/
@[simp, grind =]
lemma simplifiedDeBruijnGraphRevIso_apply_val {α : Type*} (n : ℕ) (u : DeBruijnVertex α n) :
    (simplifiedDeBruijnGraphRevIso α n u).val = u.val.reverse :=
  rfl

/-- Underlying word of `(simplifiedDeBruijnGraphRevIso α n).symm u`. -/
@[simp, grind =]
lemma simplifiedDeBruijnGraphRevIso_symm_apply_val {α : Type*} (n : ℕ)
    (u : DeBruijnVertex α n) :
    ((simplifiedDeBruijnGraphRevIso α n).symm u).val = u.val.reverse :=
  rfl

/-- At word length `0`, `simplifiedDeBruijnGraph α 0` has a single vertex `[]` and no edges. -/
@[simp]
theorem simplifiedDeBruijnGraph_zero_eq_bot (α : Type*) :
    simplifiedDeBruijnGraph α 0 = ⊥ := by
  ext u v
  simp only [simplifiedDeBruijnGraph_adj, bot_adj, iff_false, not_and]
  intro hne _
  apply hne
  apply DeBruijnVertex.ext
  rw [List.eq_nil_iff_length_eq_zero.mpr u.length_val,
    List.eq_nil_iff_length_eq_zero.mpr v.length_val]

/-- Over any subsingleton alphabet `α`, `simplifiedDeBruijnGraph α n` has at most one vertex and
hence equals `⊥`. -/
theorem simplifiedDeBruijnGraph_eq_bot_of_subsingleton (α : Type*) [Subsingleton α] (n : ℕ) :
    simplifiedDeBruijnGraph α n = ⊥ := by
  ext u v
  simp only [simplifiedDeBruijnGraph_adj, bot_adj, iff_false, not_and]
  intro hne _
  exact hne ((DeBruijnVertex.equivTuple α n).injective (Subsingleton.elim _ _))

/-- At word length `1`, `simplifiedDeBruijnGraph α 1` is canonically isomorphic to the complete
simple graph `⊤ : SimpleGraph α` via `u ↦ u.val[0]`. -/
@[expose]
def simplifiedDeBruijnGraphOneIsoTop (α : Type*) :
    simplifiedDeBruijnGraph α 1 ≃g (⊤ : SimpleGraph α) where
  toFun u := u.val[0]'(by simp)
  invFun a := DeBruijnVertex.mk [a] rfl
  left_inv u := by
    apply DeBruijnVertex.ext
    obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp u.length_val
    simp [ha]
  right_inv a := rfl
  map_rel_iff' {u v} := by
    change (⊤ : SimpleGraph α).Adj (u.val[0]'(by simp)) (v.val[0]'(by simp)) ↔
      (simplifiedDeBruijnGraph α 1).Adj u v
    obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp u.length_val
    obtain ⟨b, hb⟩ := List.length_eq_one_iff.mp v.length_val
    have hu0 : u.val[0]'(by simp) = a := by simp [ha]
    have hv0 : v.val[0]'(by simp) = b := by simp [hb]
    rw [hu0, hv0, top_adj, simplifiedDeBruijnGraph_adj]
    simp only [ne_eq, DeBruijnVertex.ext_iff, ha, hb, List.cons.injEq, and_true]
    exact ⟨fun h ↦ ⟨h, .inl ⟨[], a, b, ha, hb⟩⟩, fun h ↦ h.1⟩

/-- Forward evaluation of `simplifiedDeBruijnGraphOneIsoTop α` on a length-`1` vertex `u`. -/
@[simp, grind =]
lemma simplifiedDeBruijnGraphOneIsoTop_apply {α : Type*} (u : DeBruijnVertex α 1) :
    simplifiedDeBruijnGraphOneIsoTop α u = u.val[0]'(by simp) :=
  rfl

/-- Underlying word of `(simplifiedDeBruijnGraphOneIsoTop α).symm a`. -/
@[simp, grind =]
lemma simplifiedDeBruijnGraphOneIsoTop_symm_apply_val {α : Type*} (a : α) :
    ((simplifiedDeBruijnGraphOneIsoTop α).symm a).val = [a] :=
  rfl

/-- The words `[0, 1]` and `[1, 0]` are adjacent in `simplifiedDeBruijnGraph (Fin 2) 2`. -/
theorem adj_simplifiedDeBruijnGraph_zero_one_one_zero :
    (simplifiedDeBruijnGraph (Fin 2) 2).Adj
      (DeBruijnVertex.mk [0, 1] rfl) (DeBruijnVertex.mk [1, 0] rfl) := by
  rw [simplifiedDeBruijnGraph_adj]
  exact ⟨by decide, .inl isDeBruijnAdj_zero_one_one_zero⟩

/-- The words `[0, 0]` and `[1, 1]` are not adjacent in `simplifiedDeBruijnGraph (Fin 2) 2`. -/
theorem not_adj_simplifiedDeBruijnGraph_zero_zero_one_one :
    ¬ (simplifiedDeBruijnGraph (Fin 2) 2).Adj
      (DeBruijnVertex.mk [0, 0] rfl) (DeBruijnVertex.mk [1, 1] rfl) := by
  rw [simplifiedDeBruijnGraph_adj_iff_drop_take (by decide)]
  decide

/-- At word length `0`, `simplifiedDeBruijnGraph (Fin k) 0` is word-representable for every
alphabet size `k : ℕ`. -/
theorem isWordRepresentable_simplifiedDeBruijnGraph_zero (k : ℕ) :
    (simplifiedDeBruijnGraph (Fin k) 0).IsWordRepresentable := by
  refine ⟨1, le_rfl, [DeBruijnVertex.mk [] rfl], ?_, fun v ↦ ?_, fun x y hne ↦ ?_⟩
  · rw [List.isKUniform_iff_count]
    intro v
    have hv : v = DeBruijnVertex.mk [] rfl :=
      DeBruijnVertex.ext (List.eq_nil_iff_length_eq_zero.mpr v.length_val)
    simp [hv]
  · have hv : v = DeBruijnVertex.mk [] rfl :=
      DeBruijnVertex.ext (List.eq_nil_iff_length_eq_zero.mpr v.length_val)
    simp [hv]
  · exfalso
    apply hne
    apply DeBruijnVertex.ext
    rw [List.eq_nil_iff_length_eq_zero.mpr x.length_val,
      List.eq_nil_iff_length_eq_zero.mpr y.length_val]

/-- At word length `1`, `simplifiedDeBruijnGraph (Fin k) 1` is word-representable for every
alphabet size `k : ℕ` (since it is isomorphic to the complete graph `⊤ : SimpleGraph (Fin k)`). -/
theorem isWordRepresentable_simplifiedDeBruijnGraph_one (k : ℕ) :
    (simplifiedDeBruijnGraph (Fin k) 1).IsWordRepresentable :=
  (simplifiedDeBruijnGraphOneIsoTop (Fin k)).isWordRepresentable_iff.mpr
    ⟨1, isPermKRepresentable_top_one.isKWordRepresentable⟩

end SimplifiedDeBruijn

section PetyukConjecture

/-- **Petyuk's Conjecture** (A. V. Petyuk, *"On word-representability of simplified de Bruijn
graphs"*, 2022): for every word length `n ≥ 4` and alphabet size `k ≥ 3`, the simplified de Bruijn
graph `simplifiedDeBruijnGraph (Fin k) n` is not word-representable. -/
@[expose]
def PetyukConjecture : Prop :=
  ∀ n k : ℕ, 4 ≤ n → 3 ≤ k → ¬ (simplifiedDeBruijnGraph (Fin k) n).IsWordRepresentable

/-- Definitional unfolding of `SimpleGraph.PetyukConjecture`. -/
lemma petyukConjecture_def :
    PetyukConjecture =
      (∀ n k : ℕ, 4 ≤ n → 3 ≤ k →
        ¬ (simplifiedDeBruijnGraph (Fin k) n).IsWordRepresentable) :=
  rfl

/-- Logical equivalence unfolding `SimpleGraph.PetyukConjecture`. -/
theorem petyukConjecture_iff :
    PetyukConjecture ↔
      ∀ n k : ℕ, 4 ≤ n → 3 ≤ k →
        ¬ (simplifiedDeBruijnGraph (Fin k) n).IsWordRepresentable :=
  Iff.rfl

/-- Word-representability of `simplifiedDeBruijnGraph` pulls back along any alphabet injection
`f : α ↪ β`. -/
theorem IsWordRepresentable.simplifiedDeBruijnGraph_of_embedding {α β : Type*} (f : α ↪ β)
    {n : ℕ} (h : (simplifiedDeBruijnGraph β n).IsWordRepresentable) :
    (simplifiedDeBruijnGraph α n).IsWordRepresentable :=
  SimpleGraph.IsWordRepresentable.of_embedding (simplifiedDeBruijnGraphEmbMap f n) h

/-- Word-representability of `simplifiedDeBruijnGraph (Fin k) n` is downward monotone in the
alphabet size `k`. -/
theorem IsWordRepresentable.simplifiedDeBruijnGraph_fin_of_le {k₁ k₂ n : ℕ} (hk : k₁ ≤ k₂)
    (h : (simplifiedDeBruijnGraph (Fin k₂) n).IsWordRepresentable) :
    (simplifiedDeBruijnGraph (Fin k₁) n).IsWordRepresentable :=
  h.simplifiedDeBruijnGraph_of_embedding (Fin.castLEEmb hk)

/-- **Ternary reduction of Petyuk's Conjecture**: `PetyukConjecture` holds for all `n ≥ 4` and
`k ≥ 3` if and only if `simplifiedDeBruijnGraph (Fin 3) n` is not word-representable for all
`n ≥ 4`. -/
theorem petyukConjecture_iff_three :
    PetyukConjecture ↔
      ∀ n : ℕ, 4 ≤ n → ¬ (simplifiedDeBruijnGraph (Fin 3) n).IsWordRepresentable := by
  constructor
  · exact fun h n hn ↦ h n 3 hn (le_refl 3)
  · exact fun h n k hn hk hrep ↦ h n hn (hrep.simplifiedDeBruijnGraph_fin_of_le hk)

/-- Under `PetyukConjecture`, for any `n ≥ 4` and any alphabet `α` containing at least three
distinct letters (`Fin 3 ↪ α`), `simplifiedDeBruijnGraph α n` is not word-representable. -/
theorem PetyukConjecture.not_isWordRepresentable_of_embedding (h : PetyukConjecture)
    {α : Type*} {n : ℕ} (hn : 4 ≤ n) (f : Fin 3 ↪ α) :
    ¬ (simplifiedDeBruijnGraph α n).IsWordRepresentable :=
  fun hrep ↦ petyukConjecture_iff_three.mp h n hn
    (hrep.simplifiedDeBruijnGraph_of_embedding f)

end PetyukConjecture

end SimpleGraph
