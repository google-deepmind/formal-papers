module

public import PaperLib.Combinatorics.SimpleGraph.MetricBall
public import PaperLib.Combinatorics.Words.DeBruijn
public import Mathlib.Combinatorics.Digraph.Orientation
public import Mathlib.Combinatorics.SimpleGraph.Diam

/-!
# Undirected De Bruijn Graphs, Symmetries, Diameter, and Metric Balls

This module defines the `n`-dimensional undirected de Bruijn graph `deBruijnGraph α n` on
exact-length-`n` words `DeBruijnVertex α n` over an arbitrary alphabet `α`, develops its
reversal and alphabet-equivariant symmetries, establishes connectedness and the tight diameter
upper bound `ediam ≤ n`, and proves the exact Bermond--Liu--Syska closed-metric-ball
characterization using weak inequalities so all boundary shift paths (`B^g F^g`, `F^c B^c`, etc.)
are included.

## Main declarations

- `deBruijnGraph`, `deBruijnGraph_def`, `deBruijnGraph_adj`, `instDecidableRelDeBruijnGraphAdj`,
  `deBruijnAdj_prepend_take`, `deBruijnAdj_drop_append`, `adj_deBruijnGraph_of_deBruijnAdj`,
  `adj_deBruijnGraph_of_deBruijnAdj_symm`:
  undirected de Bruijn simple graph `(deBruijnDigraph α n).toSimpleGraphInclusive`, decidability,
  and one-step shift lemmas.
- `DeBruijnVertex.rev`, `DeBruijnVertex.val_rev`, `DeBruijnVertex.rev_rev`,
  `DeBruijnVertex.rev_involutive`, `DeBruijnVertex.rev_injective`,
  `DeBruijnVertex.deBruijnAdj_rev_iff`, `DeBruijnVertex.revEquiv`, `DeBruijnVertex.revIso`,
  `DeBruijnVertex.revIso_apply`, `DeBruijnVertex.revIso_symm_apply`,
  `DeBruijnVertex.revIso_metricBall`, `DeBruijnVertex.mem_metricBall_rev_iff`:
  canonical word-reversal involution and graph automorphism of `deBruijnGraph α n`.
- `DeBruijnVertex.map`, `DeBruijnVertex.val_map`, `DeBruijnVertex.map_id`,
  `DeBruijnVertex.map_map`, `Equiv.deBruijnVertexEquiv`, `Equiv.deBruijnVertexEquiv_apply`,
  `Equiv.deBruijnVertexEquiv_symm_apply`, `Equiv.deBruijnGraphIso`,
  `Equiv.deBruijnGraphIso_apply`, `Equiv.deBruijnGraphIso_symm_apply`:
  alphabet functoriality and graph isomorphism induced by an alphabet equivalence.
- `edist_deBruijnGraph_le`, `reachable_deBruijnGraph`, `connected_deBruijnGraph`,
  `ediam_deBruijnGraph_le`, `diam_deBruijnGraph_le`:
  global distance bound `edist u v ≤ n`, reachability, connectedness for `[Nonempty α]`, and
  diameter bounds `ediam ≤ n` and `diam ≤ n`.
- `DeBruijnVertex.IsFBFRel`, `DeBruijnVertex.isFBFRel_def`, `DeBruijnVertex.isFBFRel_iff`,
  `DeBruijnVertex.IsBFBRel`, `DeBruijnVertex.isBFBRel_def`, `DeBruijnVertex.isBFBRel_iff`,
  `DeBruijnVertex.isBFBRel_iff_isFBFRel_rev`, `DeBruijnVertex.IsFBFRel.mem_metricBall`,
  `DeBruijnVertex.IsBFBRel.mem_metricBall`, `mem_metricBall_deBruijnGraph_iff`,
  `mem_metricBall_one_deBruijnGraph_iff`, `mem_metricBall_two_deBruijnGraph_iff`:
  Bermond--Liu--Syska metric-ball characterization and radius-`1` / radius-`2` specializations.
- `mem_metricBall_two_zeroOneTwoZero_zeroOneTwoOne`,
  `not_mem_metricBall_one_zeroOneTwoZero_zeroOneTwoOne`,
  `edist_deBruijnGraph_zeroOneTwoZero_zeroOneTwoOne`, `edist_deBruijnGraph_zero_one_eq_four`:
  non-vacuity and sharpness witnesses in `deBruijnGraph (Fin 3) 4`.

## References

* Victoria Horan, *On the Existence of $t$-Identifying Codes in Undirected De Bruijn Graphs*,
  arXiv:1508.00403 (2015) (source licensed under CC0 1.0).
-/

@[expose] public section

section UndirectedDeBruijn

variable {α : Type*}

/-- The `n`-dimensional undirected de Bruijn graph over alphabet `α`, obtained by forgetting
arc orientations (and removing self-loops) in `deBruijnDigraph α n`. -/
def deBruijnGraph (α : Type*) (n : ℕ) : SimpleGraph (DeBruijnVertex α n) :=
  (deBruijnDigraph α n).toSimpleGraphInclusive

/-- Definitional expansion of `deBruijnGraph`. -/
lemma deBruijnGraph_def (α : Type*) (n : ℕ) :
    deBruijnGraph α n = (deBruijnDigraph α n).toSimpleGraphInclusive := rfl

/-- Undirected adjacency characterization in `deBruijnGraph α n`: `u` and `v` are adjacent if
and only if `u ≠ v` and either `DeBruijnAdj u v` or `DeBruijnAdj v u`. -/
@[simp, grind =]
lemma deBruijnGraph_adj {n : ℕ} (u v : DeBruijnVertex α n) :
    (deBruijnGraph α n).Adj u v ↔ u ≠ v ∧ (DeBruijnAdj u v ∨ DeBruijnAdj v u) := by
  rw [deBruijnGraph_def, Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj,
    deBruijnDigraph_adj, deBruijnDigraph_adj]

/-- Decidability of adjacency in `deBruijnGraph α n` when `α` has decidable equality. -/
instance instDecidableRelDeBruijnGraphAdj [DecidableEq α] {n : ℕ} :
    DecidableRel (deBruijnGraph α n).Adj :=
  fun u v ↦ decidable_of_iff (u ≠ v ∧ (DeBruijnAdj u v ∨ DeBruijnAdj v u))
    (deBruijnGraph_adj u v).symm

/-- Prepending a letter `a` to the length-`(n - 1)` prefix of `u` gives a vertex with a directed
de Bruijn arc into `u` (`n ≥ 1`). -/
lemma deBruijnAdj_prepend_take {n : ℕ} (hn : 1 ≤ n) (u : DeBruijnVertex α n) (a : α) :
    DeBruijnAdj (DeBruijnVertex.mk (a :: u.val.take (n - 1)) (by simp; omega)) u := by
  rw [deBruijnAdj_iff_drop_eq_take hn]
  simp

/-- Dropping the first letter of `u` and appending a letter `b` gives a vertex receiving a directed
de Bruijn arc from `u` (`n ≥ 1`). -/
lemma deBruijnAdj_drop_append {n : ℕ} (hn : 1 ≤ n) (u : DeBruijnVertex α n) (b : α) :
    DeBruijnAdj u (DeBruijnVertex.mk (u.val.drop 1 ++ [b]) (by simp; omega)) := by
  rw [deBruijnAdj_iff_drop_eq_take hn]
  simp only [DeBruijnVertex.val_mk]
  rw [List.take_append_of_le_length (by simp)]
  exact (List.take_of_length_le (by simp)).symm

/-- A directed de Bruijn arc `DeBruijnAdj u v` between distinct vertices induces an edge of
`deBruijnGraph α n`. -/
lemma adj_deBruijnGraph_of_deBruijnAdj {n : ℕ} {u v : DeBruijnVertex α n}
    (hne : u ≠ v) (h : DeBruijnAdj u v) : (deBruijnGraph α n).Adj u v :=
  (deBruijnGraph_adj u v).mpr ⟨hne, Or.inl h⟩

/-- A reverse directed de Bruijn arc `DeBruijnAdj v u` between distinct vertices induces an edge
of `deBruijnGraph α n`. -/
lemma adj_deBruijnGraph_of_deBruijnAdj_symm {n : ℕ} {u v : DeBruijnVertex α n}
    (hne : u ≠ v) (h : DeBruijnAdj v u) : (deBruijnGraph α n).Adj u v :=
  (deBruijnGraph_adj u v).mpr ⟨hne, Or.inr h⟩

private lemma edist_deBruijnGraph_le_one_of_deBruijnAdj {n : ℕ} {u v : DeBruijnVertex α n}
    (h : DeBruijnAdj u v) : (deBruijnGraph α n).edist u v ≤ 1 := by
  by_cases huv : u = v
  · subst huv; simp
  · exact le_of_eq (SimpleGraph.edist_eq_one_iff_adj.mpr (adj_deBruijnGraph_of_deBruijnAdj huv h))

private lemma edist_deBruijnGraph_le_one_of_deBruijnAdj_symm {n : ℕ} {u v : DeBruijnVertex α n}
    (h : DeBruijnAdj v u) : (deBruijnGraph α n).edist u v ≤ 1 := by
  by_cases huv : u = v
  · subst huv; simp
  · exact le_of_eq
      (SimpleGraph.edist_eq_one_iff_adj.mpr (adj_deBruijnGraph_of_deBruijnAdj_symm huv h))

end UndirectedDeBruijn

namespace DeBruijnVertex

section ReversalAndMap

variable {α β γ : Type*}

/-- Word reversal on `DeBruijnVertex α n`, sending `u` to the vertex with underlying list
`u.val.reverse`. -/
def rev {n : ℕ} (u : DeBruijnVertex α n) : DeBruijnVertex α n :=
  mk u.val.reverse (by simp)

@[simp, grind =]
lemma val_rev {n : ℕ} (u : DeBruijnVertex α n) : u.rev.val = u.val.reverse := rfl

@[simp]
lemma rev_rev {n : ℕ} (u : DeBruijnVertex α n) : u.rev.rev = u :=
  ext (by simp)

/-- Word reversal on `DeBruijnVertex α n` is an involution. -/
lemma rev_involutive (α : Type*) (n : ℕ) :
    Function.Involutive (rev : DeBruijnVertex α n → DeBruijnVertex α n) :=
  rev_rev

/-- Word reversal on `DeBruijnVertex α n` is injective. -/
lemma rev_injective (α : Type*) (n : ℕ) :
    Function.Injective (rev : DeBruijnVertex α n → DeBruijnVertex α n) :=
  (rev_involutive α n).injective

/-- Directed de Bruijn adjacency under word reversal flips orientation. -/
lemma deBruijnAdj_rev_iff {n : ℕ} {u v : DeBruijnVertex α n} :
    DeBruijnAdj u.rev v.rev ↔ DeBruijnAdj v u := by
  constructor
  · rintro ⟨x, a, b, hu, hv⟩
    refine ⟨x.reverse, b, a, ?_, ?_⟩
    · have hv' : v.val = (b :: x.reverse) := by
        simpa [val_rev, List.reverse_append] using congrArg List.reverse hv
      exact hv'
    · have hu' : u.val = x.reverse ++ [a] := by
        simpa [val_rev] using congrArg List.reverse hu
      exact hu'
  · rintro ⟨x, a, b, hv, hu⟩
    refine ⟨x.reverse, b, a, ?_, ?_⟩
    · simp [val_rev, hu]
    · simp [val_rev, hv]

/-- Word reversal as a canonical vertex equivalence `DeBruijnVertex α n ≃ DeBruijnVertex α n`. -/
def revEquiv (α : Type*) (n : ℕ) : DeBruijnVertex α n ≃ DeBruijnVertex α n where
  toFun := rev
  invFun := rev
  left_inv := rev_rev
  right_inv := rev_rev

@[simp, grind =]
lemma revEquiv_apply {n : ℕ} (u : DeBruijnVertex α n) : revEquiv α n u = u.rev := rfl

@[simp, grind =]
lemma revEquiv_symm_apply {n : ℕ} (u : DeBruijnVertex α n) : (revEquiv α n).symm u = u.rev := rfl

/-- Word reversal as a graph automorphism of the undirected de Bruijn graph `deBruijnGraph α n`. -/
def revIso (α : Type*) (n : ℕ) : deBruijnGraph α n ≃g deBruijnGraph α n where
  toEquiv := revEquiv α n
  map_rel_iff' := by
    intro u v
    simp only [revEquiv_apply, deBruijnGraph_adj, deBruijnAdj_rev_iff,
      (rev_injective α n).ne_iff, or_comm]

@[simp, grind =]
lemma revIso_apply {n : ℕ} (u : DeBruijnVertex α n) : revIso α n u = u.rev := rfl

@[simp, grind =]
lemma revIso_symm_apply {n : ℕ} (u : DeBruijnVertex α n) : (revIso α n).symm u = u.rev := rfl

/-- The reversal automorphism maps the closed metric ball around `x` onto the closed metric ball
around `x.rev`. -/
lemma revIso_metricBall {n : ℕ} (x : DeBruijnVertex α n) (r : ℕ) :
    revIso α n '' (deBruijnGraph α n).metricBall x r = (deBruijnGraph α n).metricBall x.rev r := by
  simpa using (revIso α n).image_metricBall x r

/-- Membership in the closed metric ball around `x.rev` is equivalent to membership of the
reversed vertex in the closed metric ball around `x`. -/
lemma mem_metricBall_rev_iff {n r : ℕ} {x y : DeBruijnVertex α n} :
    y ∈ (deBruijnGraph α n).metricBall x.rev r ↔ y.rev ∈ (deBruijnGraph α n).metricBall x r := by
  have h := (revIso α n).edist_eq x y.rev
  simp only [revIso_apply, rev_rev] at h
  simp only [SimpleGraph.mem_metricBall_iff, h]

/-- Letterwise map on `DeBruijnVertex α n` induced by a function `f : α → β`. -/
def map {n : ℕ} (f : α → β) (u : DeBruijnVertex α n) : DeBruijnVertex β n :=
  mk (u.val.map f) (by simp)

@[simp, grind =]
lemma val_map {n : ℕ} (f : α → β) (u : DeBruijnVertex α n) :
    (u.map f).val = u.val.map f := rfl

@[simp]
lemma map_id {n : ℕ} (u : DeBruijnVertex α n) : u.map id = u :=
  ext (by simp)

/-- Composition law for letterwise maps on `DeBruijnVertex`. -/
lemma map_map {n : ℕ} (g : β → γ) (f : α → β) (u : DeBruijnVertex α n) :
    (u.map f).map g = u.map (g ∘ f) :=
  ext (by simp)

private lemma deBruijnAdj_map {n : ℕ} (f : α → β) {u v : DeBruijnVertex α n}
    (h : DeBruijnAdj u v) : DeBruijnAdj (u.map f) (v.map f) := by
  rcases h with ⟨x, a, b, hu, hv⟩
  exact ⟨x.map f, f a, f b, by simp [val_map, hu], by simp [val_map, hv]⟩

end ReversalAndMap

end DeBruijnVertex

namespace Equiv

section Functoriality

variable {α β : Type*}

/-- Canonical equivalence on length-`n` de Bruijn vertices induced by an alphabet equivalence
`e : α ≃ β`. -/
def deBruijnVertexEquiv (e : α ≃ β) (n : ℕ) : DeBruijnVertex α n ≃ DeBruijnVertex β n where
  toFun := DeBruijnVertex.map e
  invFun := DeBruijnVertex.map e.symm
  left_inv u := by ext1; simp
  right_inv v := by ext1; simp

@[simp, grind =]
lemma deBruijnVertexEquiv_apply (e : α ≃ β) (n : ℕ) (u : DeBruijnVertex α n) :
    e.deBruijnVertexEquiv n u = u.map e := rfl

@[simp, grind =]
lemma deBruijnVertexEquiv_symm_apply (e : α ≃ β) (n : ℕ) (v : DeBruijnVertex β n) :
    (e.deBruijnVertexEquiv n).symm v = v.map e.symm := rfl

/-- Canonical graph isomorphism `deBruijnGraph α n ≃g deBruijnGraph β n` induced by an alphabet
equivalence `e : α ≃ β`. -/
def deBruijnGraphIso (e : α ≃ β) (n : ℕ) : deBruijnGraph α n ≃g deBruijnGraph β n where
  toEquiv := e.deBruijnVertexEquiv n
  map_rel_iff' := by
    intro u v
    simp only [deBruijnVertexEquiv_apply, deBruijnGraph_adj]
    constructor
    · rintro ⟨hne, h⟩
      refine ⟨fun heq ↦ hne (heq ▸ rfl), ?_⟩
      rcases h with h1 | h2
      · left
        have h1' := DeBruijnVertex.deBruijnAdj_map e.symm h1
        simpa [DeBruijnVertex.map_map] using h1'
      · right
        have h2' := DeBruijnVertex.deBruijnAdj_map e.symm h2
        simpa [DeBruijnVertex.map_map] using h2'
    · rintro ⟨hne, h⟩
      refine ⟨fun heq ↦ hne ((e.deBruijnVertexEquiv n).injective heq), ?_⟩
      rcases h with h1 | h2
      · exact Or.inl (DeBruijnVertex.deBruijnAdj_map e h1)
      · exact Or.inr (DeBruijnVertex.deBruijnAdj_map e h2)

@[simp, grind =]
lemma deBruijnGraphIso_apply (e : α ≃ β) (n : ℕ) (u : DeBruijnVertex α n) :
    e.deBruijnGraphIso n u = u.map e := rfl

@[simp, grind =]
lemma deBruijnGraphIso_symm_apply (e : α ≃ β) (n : ℕ) (v : DeBruijnVertex β n) :
    (e.deBruijnGraphIso n).symm v = v.map e.symm := rfl

end Functoriality

end Equiv

section ConnectednessAndDiameter

variable {α : Type*}

private lemma list_reverse_drop_take {l : List α} {p m : ℕ} (hpm : p + m ≤ l.length) :
    (l.reverse.drop p).take m = ((l.drop (l.length - p - m)).take m).reverse := by
  apply List.ext_getElem
  · rw [List.length_take, List.length_drop, List.length_reverse,
      List.length_reverse, List.length_take, List.length_drop]
    omega
  · intro i hi1 hi2
    rw [List.length_take, List.length_drop, List.length_reverse] at hi1
    have him : i < m := by omega
    rw [List.getElem_take, List.getElem_drop, List.getElem_reverse]
    rw [List.getElem_reverse, List.getElem_take, List.getElem_drop]
    congr 1
    rw [List.length_take, List.length_drop]
    omega

private lemma edist_deBruijnGraph_le_of_eq_append_take {n k : ℕ} (hk : k ≤ n)
    {u v : DeBruijnVertex α n} (P : List α) (hP : P.length = k)
    (hv : v.val = P ++ u.val.take (n - k)) :
    (deBruijnGraph α n).edist u v ≤ k := by
  induction k generalizing u v P with
  | zero =>
    have hPnil : P = [] := List.length_eq_zero_iff.mp hP
    have huv : v = u := by
      ext1
      rw [hv, hPnil, List.nil_append, Nat.sub_zero]
      exact List.take_of_length_le (by simp)
    subst huv
    simp
  | succ k ih =>
    have hlt : k < P.length := by rw [hP]; omega
    let a : α := P[k]
    let P' : List α := P.take k
    have hP'len : P'.length = k := by simp [P', hP]
    have hPsplit : P = P' ++ [a] := by
      apply List.ext_getElem
      · simp [P', hP]
      · intro i hi1 hi2
        by_cases hik : i < k
        · rw [List.getElem_append_left (by simp [P', hP]; omega), List.getElem_take]
        · have hik_eq : i = k := by omega
          subst hik_eq
          simp [a, P']
    let w : DeBruijnVertex α n :=
      DeBruijnVertex.mk (a :: u.val.take (n - 1)) (by simp; omega)
    have hadj : DeBruijnAdj w u := deBruijnAdj_prepend_take (by omega) u a
    have hstep : (deBruijnGraph α n).edist u w ≤ 1 :=
      edist_deBruijnGraph_le_one_of_deBruijnAdj_symm hadj
    have hv' : v.val = P' ++ w.val.take (n - k) := by
      have hwtake : w.val.take (n - k) = a :: u.val.take (n - (k + 1)) := by
        have hnk : n - k = (n - (k + 1)) + 1 := by omega
        simp only [w, DeBruijnVertex.val_mk]
        rw [hnk, List.take_succ_cons, List.take_take, Nat.min_eq_left (by omega)]
      rw [hv, hPsplit, List.append_assoc, List.singleton_append, hwtake]
    have hrest : (deBruijnGraph α n).edist w v ≤ k := ih (by omega) P' hP'len hv'
    calc (deBruijnGraph α n).edist u v
        ≤ (deBruijnGraph α n).edist u w + (deBruijnGraph α n).edist w v :=
          SimpleGraph.edist_triangle
      _ ≤ 1 + (k : ℕ∞) := add_le_add hstep hrest
      _ = ((k + 1 : ℕ) : ℕ∞) := by push_cast; rw [add_comm]

private lemma edist_deBruijnGraph_le_of_eq_drop_append {n k : ℕ} (hk : k ≤ n)
    {u v : DeBruijnVertex α n} (Q : List α) (hQ : Q.length = k)
    (hv : v.val = u.val.drop k ++ Q) :
    (deBruijnGraph α n).edist u v ≤ k := by
  have hrev_take : (u.val.drop k).reverse = u.rev.val.take (n - k) := by
    have h1 := list_reverse_drop_take (l := u.val) (p := 0) (m := n - k)
      (by rw [u.length_val]; omega)
    have htake : (u.val.drop k).take (n - k) = u.val.drop k :=
      List.take_of_length_le (by simp)
    rw [u.length_val, Nat.sub_zero, Nat.sub_sub_self hk, List.drop_zero, htake] at h1
    simpa [DeBruijnVertex.val_rev] using h1.symm
  have hv_rev : v.rev.val = Q.reverse ++ u.rev.val.take (n - k) := by
    rw [DeBruijnVertex.val_rev, hv, List.reverse_append, hrev_take]
  have h := edist_deBruijnGraph_le_of_eq_append_take hk Q.reverse (by simp [hQ]) hv_rev
  have heq := (DeBruijnVertex.revIso α n).edist_eq u v
  simp only [DeBruijnVertex.revIso_apply] at heq
  rwa [← heq]

/-- Every pair of vertices in `deBruijnGraph α n` lies at extended distance at most `n`. -/
theorem edist_deBruijnGraph_le {n : ℕ} (u v : DeBruijnVertex α n) :
    (deBruijnGraph α n).edist u v ≤ n := by
  apply edist_deBruijnGraph_le_of_eq_drop_append le_rfl v.val v.length_val
  rw [List.drop_of_length_le (by simp), List.nil_append]

/-- Every pair of vertices in `deBruijnGraph α n` is reachable from one another. -/
theorem reachable_deBruijnGraph {n : ℕ} (u v : DeBruijnVertex α n) :
    (deBruijnGraph α n).Reachable u v :=
  SimpleGraph.reachable_of_edist_ne_top
    (ne_top_of_le_ne_top (ENat.natCast_ne_top n) (edist_deBruijnGraph_le u v))

/-- Whenever the alphabet `α` is nonempty, `deBruijnGraph α n` is connected. -/
theorem connected_deBruijnGraph (α : Type*) (n : ℕ) [Nonempty α] :
    (deBruijnGraph α n).Connected :=
  let a := Classical.arbitrary α
  { preconnected := reachable_deBruijnGraph
    nonempty := ⟨DeBruijnVertex.mk (List.replicate n a) (by simp)⟩ }

/-- The extended diameter of `deBruijnGraph α n` is at most `n`. -/
theorem ediam_deBruijnGraph_le (α : Type*) (n : ℕ) :
    (deBruijnGraph α n).ediam ≤ n :=
  SimpleGraph.ediam_le_of_edist_le fun u v ↦ edist_deBruijnGraph_le u v

/-- The natural-number diameter of `deBruijnGraph α n` is at most `n`. -/
theorem diam_deBruijnGraph_le (α : Type*) (n : ℕ) :
    (deBruijnGraph α n).diam ≤ n :=
  ENat.toNat_le_of_le_natCast (ediam_deBruijnGraph_le α n)

end ConnectednessAndDiameter

namespace DeBruijnVertex

section MetricBallRelations

variable {α : Type*}

/-- Bermond--Liu--Syska FBF-type overlap relation between `x` and `y` in dimension `n` with weak
inequalities `f ≤ b`, `g ≤ b`, `b ≤ n`:
`(y.val.drop g).take (n - b) = (x.val.drop (b - f)).take (n - b)`. -/
def IsFBFRel {n : ℕ} (x : DeBruijnVertex α n) (f b g : ℕ) (y : DeBruijnVertex α n) : Prop :=
  f ≤ b ∧ g ≤ b ∧ b ≤ n ∧ (y.val.drop g).take (n - b) = (x.val.drop (b - f)).take (n - b)

/-- Definitional expansion of `DeBruijnVertex.IsFBFRel`. -/
lemma isFBFRel_def {n : ℕ} (x : DeBruijnVertex α n) (f b g : ℕ) (y : DeBruijnVertex α n) :
    IsFBFRel x f b g y =
      (f ≤ b ∧ g ≤ b ∧ b ≤ n ∧
        (y.val.drop g).take (n - b) = (x.val.drop (b - f)).take (n - b)) := rfl

/-- Logical characterization of `DeBruijnVertex.IsFBFRel`. -/
@[simp, grind =]
lemma isFBFRel_iff {n : ℕ} {x y : DeBruijnVertex α n} {f b g : ℕ} :
    IsFBFRel x f b g y ↔
      f ≤ b ∧ g ≤ b ∧ b ≤ n ∧
        (y.val.drop g).take (n - b) = (x.val.drop (b - f)).take (n - b) := Iff.rfl

/-- Bermond--Liu--Syska BFB-type overlap relation between `x` and `y` in dimension `n` with weak
inequalities `b ≤ f`, `c ≤ f`, `f ≤ n`:
`(y.val.drop (f - c)).take (n - f) = (x.val.drop b).take (n - f)`. -/
def IsBFBRel {n : ℕ} (x : DeBruijnVertex α n) (b f c : ℕ) (y : DeBruijnVertex α n) : Prop :=
  b ≤ f ∧ c ≤ f ∧ f ≤ n ∧ (y.val.drop (f - c)).take (n - f) = (x.val.drop b).take (n - f)

/-- Definitional expansion of `DeBruijnVertex.IsBFBRel`. -/
lemma isBFBRel_def {n : ℕ} (x : DeBruijnVertex α n) (b f c : ℕ) (y : DeBruijnVertex α n) :
    IsBFBRel x b f c y =
      (b ≤ f ∧ c ≤ f ∧ f ≤ n ∧
        (y.val.drop (f - c)).take (n - f) = (x.val.drop b).take (n - f)) := rfl

/-- Logical characterization of `DeBruijnVertex.IsBFBRel`. -/
@[simp, grind =]
lemma isBFBRel_iff {n : ℕ} {x y : DeBruijnVertex α n} {b f c : ℕ} :
    IsBFBRel x b f c y ↔
      b ≤ f ∧ c ≤ f ∧ f ≤ n ∧
        (y.val.drop (f - c)).take (n - f) = (x.val.drop b).take (n - f) := Iff.rfl

/-- Symmetry bridge between BFB and FBF overlap relations under word reversal
`DeBruijnVertex.rev`. -/
lemma isBFBRel_iff_isFBFRel_rev {n : ℕ} {x y : DeBruijnVertex α n} {b f c : ℕ} :
    IsBFBRel x b f c y ↔ IsFBFRel x.rev b f c y.rev := by
  simp only [isBFBRel_iff, isFBFRel_iff, val_rev]
  refine and_congr_right fun hbf ↦ and_congr_right fun hcf ↦ and_congr_right fun hfn ↦ ?_
  have hy := list_reverse_drop_take (l := y.val) (p := c) (m := n - f)
    (by rw [y.length_val]; omega)
  have hx := list_reverse_drop_take (l := x.val) (p := f - b) (m := n - f)
    (by rw [x.length_val]; omega)
  have hy_idx : y.val.length - c - (n - f) = f - c := by rw [y.length_val]; omega
  have hx_idx : x.val.length - (f - b) - (n - f) = b := by rw [x.length_val]; omega
  rw [hy_idx] at hy
  rw [hx_idx] at hx
  rw [hy, hx, List.reverse_inj]

/-- Sufficiency of `IsFBFRel`: if `IsFBFRel x f b g y` and `f + b + g ≤ t`, then `y` lies in
the closed metric ball of radius `t` around `x`. -/
lemma IsFBFRel.mem_metricBall {n t : ℕ} {x y : DeBruijnVertex α n} {f b g : ℕ}
    (h : IsFBFRel x f b g y) (ht : f + b + g ≤ t) :
    y ∈ (deBruijnGraph α n).metricBall x t := by
  rcases isFBFRel_iff.mp h with ⟨hfb, hgb, hbn, hov⟩
  let u₁ : DeBruijnVertex α n :=
    mk (x.val.take f ++ x.val.take (n - f)) (by simp; omega)
  let u₂ : DeBruijnVertex α n :=
    mk (y.val.drop g ++ y.val.take g) (by simp; omega)
  have hd1 : (deBruijnGraph α n).edist x u₁ ≤ f := by
    apply edist_deBruijnGraph_le_of_eq_append_take (by omega) (x.val.take f) (by simp; omega)
    rfl
  have hu₁_drop : u₁.val.drop b = (y.val.drop g).take (n - b) := by
    have htf : (x.val.take f).length = f := by simp; omega
    simp only [u₁, val_mk]
    rw [List.drop_append, htf, List.drop_of_length_le (by omega), List.nil_append, List.drop_take]
    have hnb : n - f - (b - f) = n - b := by omega
    rw [hnb, hov]
  have hd2 : (deBruijnGraph α n).edist u₁ u₂ ≤ b := by
    let Q := (y.val.drop g).drop (n - b) ++ y.val.take g
    have hQlen : Q.length = b := by simp [Q]; omega
    apply edist_deBruijnGraph_le_of_eq_drop_append hbn Q hQlen
    simp only [u₂, val_mk, Q, ← List.append_assoc, hu₁_drop, List.take_append_drop]
  have hd3 : (deBruijnGraph α n).edist u₂ y ≤ g := by
    apply edist_deBruijnGraph_le_of_eq_append_take (by omega) (y.val.take g) (by simp; omega)
    have htake : u₂.val.take (n - g) = y.val.drop g := by
      simp only [u₂, val_mk]
      rw [List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
    rw [htake, List.take_append_drop]
  have htot : (deBruijnGraph α n).edist x y ≤ t := by
    calc (deBruijnGraph α n).edist x y
        ≤ (deBruijnGraph α n).edist x u₁ + (deBruijnGraph α n).edist u₁ y :=
          SimpleGraph.edist_triangle
      _ ≤ (deBruijnGraph α n).edist x u₁ +
            ((deBruijnGraph α n).edist u₁ u₂ + (deBruijnGraph α n).edist u₂ y) :=
          add_le_add le_rfl SimpleGraph.edist_triangle
      _ ≤ (f : ℕ∞) + ((b : ℕ∞) + (g : ℕ∞)) :=
          add_le_add hd1 (add_le_add hd2 hd3)
      _ = ((f + b + g : ℕ) : ℕ∞) := by
          rw [← Nat.cast_add, ← Nat.cast_add, add_assoc]
      _ ≤ (t : ℕ∞) := Nat.cast_le.mpr ht
  exact SimpleGraph.mem_metricBall_iff.mpr htot

/-- Sufficiency of `IsBFBRel`: if `IsBFBRel x b f c y` and `b + f + c ≤ t`, then `y` lies in
the closed metric ball of radius `t` around `x`. -/
lemma IsBFBRel.mem_metricBall {n t : ℕ} {x y : DeBruijnVertex α n} {b f c : ℕ}
    (h : IsBFBRel x b f c y) (ht : b + f + c ≤ t) :
    y ∈ (deBruijnGraph α n).metricBall x t := by
  have hrev : IsFBFRel x.rev b f c y.rev := isBFBRel_iff_isFBFRel_rev.mp h
  have hm := hrev.mem_metricBall ht
  rwa [← mem_metricBall_rev_iff, rev_rev] at hm

end MetricBallRelations

end DeBruijnVertex

section MetricBallCharacterization

variable {α : Type*}

private lemma list_drop_take_of_add_le {l : List α} {k len A : ℕ} (hle : k + len ≤ A) :
    ((l.take A).drop k).take len = (l.drop k).take len := by
  rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]

private lemma walk_signed_displacement_invariant {n : ℕ} (x : DeBruijnVertex α n) (L : ℕ) :
    ∀ {z : DeBruijnVertex α n} (w : (deBruijnGraph α n).Walk x z), w.length = L →
      ∃ p m M : ℤ,
        m ≤ 0 ∧ 0 ≤ M ∧ m ≤ p ∧ p ≤ M ∧
        ((-m) + (M - m) + (M - p) ≤ (L : ℤ) ∨ M + (M - m) + (p - m) ≤ (L : ℤ)) ∧
        (1 ≤ L → 1 ≤ M - m) ∧
        (z.val.drop (M - p).toNat).take (n - (M - m).toNat) =
          (x.val.drop M.toNat).take (n - (M - m).toNat) := by
  induction L with
  | zero =>
    intro z w hw
    cases w with
    | nil =>
      refine ⟨0, 0, 0, le_rfl, le_rfl, le_rfl, le_rfl, Or.inl (by omega), by omega, rfl⟩
    | cons _ _ =>
      simp at hw
  | succ L ih =>
    intro z' w hw
    cases w with
    | nil => simp at hw
    | @cons _ u _ h₀ q₀ =>
      obtain ⟨z, q, hadj, heq⟩ := SimpleGraph.Walk.exists_cons_eq_concat h₀ q₀
      have hqlen : q.length = L := by
        have h1 : (q.concat hadj).length = q.length + 1 := SimpleGraph.Walk.length_concat q hadj
        rw [← heq] at h1
        omega
      obtain ⟨p, m, M, hm0, hM0, hmp, hpM, hlen, hpos, hov⟩ := ih q hqlen
      have hzero_inv : L = 0 → p = 0 ∧ m = 0 ∧ M = 0 := by
        intro hL0
        subst hL0
        rcases hlen with hA | hB <;> omega
      obtain ⟨_, hdir⟩ := (deBruijnGraph_adj z z').mp hadj
      have hn : 1 ≤ n := by
        rcases hdir with ⟨_, _, _, hz, _⟩ | ⟨_, _, _, hz', _⟩
        · have hzl := z.length_val; rw [hz] at hzl; simp only [List.length_cons] at hzl; omega
        · have hzl := z'.length_val; rw [hz'] at hzl; simp only [List.length_cons] at hzl; omega
      rcases hdir with hF | hB
      · have hshift : z.val.drop 1 = z'.val.take (n - 1) :=
          (deBruijnAdj_iff_drop_eq_take hn).mp hF
        refine ⟨p + 1, m, max M (p + 1), hm0, le_max_of_le_left hM0, by omega,
          le_max_right _ _, ?_, ?_, ?_⟩
        · by_cases hpMlt : p < M
          · have hmax : max M (p + 1) = M := max_eq_left (by omega)
            rw [hmax]
            rcases hlen with hA | hB'
            · exact Or.inl (by omega)
            · exact Or.inr (by omega)
          · have hmax : max M (p + 1) = p + 1 := max_eq_right (by omega)
            rw [hmax]
            rcases hlen with hA | hB'
            · exact Or.inl (by omega)
            · exact Or.inl (by omega)
        · intro _
          rcases Nat.eq_zero_or_pos L with rfl | hLpos
          · obtain ⟨rfl, rfl, rfl⟩ := hzero_inv rfl
            omega
          · have h1 := hpos hLpos
            omega
        · by_cases hpMlt : p < M
          · have hmax : max M (p + 1) = M := max_eq_left (by omega)
            rw [hmax]
            let len := n - (M - m).toNat
            by_cases hlen0 : len = 0
            · simp only [len] at hlen0
              simp [hlen0]
            · let k := (M - p).toNat - 1
              have hMp : (M - (p + 1)).toNat = k := by omega
              have hklen : k + len ≤ n - 1 := by
                have : (M - p).toNat ≤ (M - m).toNat := by omega
                have : 1 ≤ (M - p).toNat := by omega
                have : (M - m).toNat < n := by omega
                omega
              rw [hMp, ← list_drop_take_of_add_le hklen, ← hshift, List.drop_drop]
              have hk1 : 1 + k = (M - p).toNat := by omega
              rw [hk1]
              exact hov
          · have hp_eq : p = M := by omega
            have hmax : max M (p + 1) = M + 1 := by rw [hp_eq, max_eq_right (by omega)]
            rw [hmax]
            let len := n - (M + 1 - m).toNat
            by_cases hlen0 : len = 0
            · simp only [len] at hlen0
              simp [hlen0]
            · have hsub1 : (M + 1 - (p + 1)).toNat = 0 := by omega
              have hM1 : (M + 1).toNat = M.toNat + 1 := by omega
              have hlen_le : len ≤ n - 1 := by omega
              have hlen_succ : len + 1 = n - (M - m).toNat := by omega
              have hov' : z.val.take (len + 1) = (x.val.drop M.toNat).take (len + 1) := by
                have hMp0 : (M - p).toNat = 0 := by omega
                simpa [hMp0, hlen_succ] using hov
              have hov_drop := congrArg (List.drop 1) hov'
              rw [List.drop_take, List.drop_take, Nat.add_sub_cancel, List.drop_drop] at hov_drop
              rw [hsub1, List.drop_zero]
              have h1 : z'.val.take len = (z'.val.take (n - 1)).take len := by
                rw [List.take_take, Nat.min_eq_left hlen_le]
              have h2 : (z.val.drop 1).take len = (x.val.drop (M + 1).toNat).take len := by
                rw [hM1]
                exact hov_drop
              rw [h1, ← hshift, h2]
      · have hshift : z'.val.drop 1 = z.val.take (n - 1) :=
          (deBruijnAdj_iff_drop_eq_take hn).mp hB
        refine ⟨p - 1, min m (p - 1), M, min_le_of_left_le hm0, hM0, min_le_right _ _,
          by omega, ?_, ?_, ?_⟩
        · by_cases hmplt : m < p
          · have hmin : min m (p - 1) = m := min_eq_left (by omega)
            rw [hmin]
            rcases hlen with hA | hB'
            · exact Or.inl (by omega)
            · exact Or.inr (by omega)
          · have hmin : min m (p - 1) = p - 1 := min_eq_right (by omega)
            rw [hmin]
            rcases hlen with hA | hB'
            · exact Or.inr (by omega)
            · exact Or.inr (by omega)
        · intro _
          rcases Nat.eq_zero_or_pos L with rfl | hLpos
          · obtain ⟨rfl, rfl, rfl⟩ := hzero_inv rfl
            omega
          · have h1 := hpos hLpos
            omega
        · by_cases hmplt : m < p
          · have hmin : min m (p - 1) = m := min_eq_left (by omega)
            rw [hmin]
            let len := n - (M - m).toNat
            by_cases hlen0 : len = 0
            · simp only [len] at hlen0
              simp [hlen0]
            · let k := (M - p).toNat
              have hMp1 : (M - (p - 1)).toNat = k + 1 := by omega
              have hklen : k + len ≤ n - 1 := by
                have : (M - p).toNat ≤ (M - m).toNat - 1 := by omega
                have : (M - m).toNat < n := by omega
                omega
              rw [hMp1, Nat.add_comm k 1, ← List.drop_drop, hshift,
                list_drop_take_of_add_le hklen]
              exact hov
          · have hpm_eq : p = m := by omega
            have hmin : min m (p - 1) = m - 1 := by rw [hpm_eq, min_eq_right (by omega)]
            rw [hmin]
            let len := n - (M - (m - 1)).toNat
            by_cases hlen0 : len = 0
            · simp only [len] at hlen0
              simp [hlen0]
            · let k := (M - m).toNat
              have hMp1 : (M - (p - 1)).toNat = k + 1 := by omega
              have hklen : k + len ≤ n - 1 := by omega
              have hlen_le : len ≤ n - (M - m).toNat := by omega
              have hov' : ((z.val.drop k).take (n - (M - m).toNat)).take len =
                  ((x.val.drop M.toNat).take (n - (M - m).toNat)).take len := by
                have hMpk : (M - p).toNat = k := by omega
                rw [hMpk] at hov
                rw [hov]
              rw [List.take_take, List.take_take, Nat.min_eq_left hlen_le] at hov'
              rw [hMp1, Nat.add_comm k 1, ← List.drop_drop, hshift,
                list_drop_take_of_add_le hklen]
              exact hov'

/-- Exact Bermond--Liu--Syska characterization of the closed metric ball
`(deBruijnGraph α n).metricBall x t`: a vertex `y` lies within distance `t` of `x` if and only
if `y = x` or `y` satisfies `IsFBFRel x f b g y` (with `0 < b`, `f + b + g ≤ t`) or
`IsBFBRel x b f c y` (with `0 < f`, `b + f + c ≤ t`). -/
theorem mem_metricBall_deBruijnGraph_iff {n t : ℕ} {x y : DeBruijnVertex α n} :
    y ∈ (deBruijnGraph α n).metricBall x t ↔
      y = x ∨
        (∃ f b g, 0 < b ∧ f + b + g ≤ t ∧ DeBruijnVertex.IsFBFRel x f b g y) ∨
        (∃ b f c, 0 < f ∧ b + f + c ≤ t ∧ DeBruijnVertex.IsBFBRel x b f c y) := by
  constructor
  · intro hy
    obtain ⟨w, hw⟩ := SimpleGraph.mem_metricBall_iff_exists_walk.mp hy
    by_cases hw0 : w.length = 0
    · left
      cases w with
      | nil => rfl
      | cons _ _ => simp at hw0
    · obtain ⟨p, m, M, hm0, hM0, hmp, hpM, hlen, hpos, hov⟩ :=
        walk_signed_displacement_invariant x w.length w rfl
      have hw1 : 1 ≤ w.length := Nat.pos_of_ne_zero hw0
      have hMm_pos : 1 ≤ M - m := hpos hw1
      have hMm_le_len : M - m ≤ w.length := by
        rcases hlen with hA | hB <;> omega
      by_cases hMmn : n ≤ (M - m).toNat
      · rcases Nat.eq_zero_or_pos n with rfl | hn_pos
        · left
          ext1
          have hx0 : x.val = [] := List.length_eq_zero_iff.mp x.length_val
          have hy0 : y.val = [] := List.length_eq_zero_iff.mp y.length_val
          rw [hy0, hx0]
        · right; left
          refine ⟨0, n, 0, hn_pos, by omega, Nat.zero_le n, Nat.zero_le n, le_rfl, ?_⟩
          simp
      · have hMm_lt_n : (M - m).toNat < n := lt_of_not_ge hMmn
        rcases hlen with hA | hB
        · right; left
          refine ⟨(-m).toNat, (M - m).toNat, (M - p).toNat, by omega, by omega,
            by omega, by omega, by omega, ?_⟩
          have hbf : (M - m).toNat - (-m).toNat = M.toNat := by omega
          rw [hbf]
          exact hov
        · right; right
          refine ⟨M.toNat, (M - m).toNat, (p - m).toNat, by omega, by omega,
            by omega, by omega, by omega, ?_⟩
          have hfc : (M - m).toNat - (p - m).toNat = (M - p).toNat := by omega
          rw [hfc]
          exact hov
  · intro hmem
    rcases hmem with rfl | ⟨f, b, g, _, ht, hrel⟩ | ⟨b, f, c, _, ht, hrel⟩
    · exact (deBruijnGraph α n).self_mem_metricBall _ t
    · exact hrel.mem_metricBall ht
    · exact hrel.mem_metricBall ht

/-- Exact characterization of the closed unit ball `(deBruijnGraph α n).metricBall x 1`:
`y = x` or `DeBruijnAdj x y` or `DeBruijnAdj y x`. -/
theorem mem_metricBall_one_deBruijnGraph_iff {n : ℕ} {x y : DeBruijnVertex α n} :
    y ∈ (deBruijnGraph α n).metricBall x 1 ↔
      y = x ∨ DeBruijnAdj x y ∨ DeBruijnAdj y x := by
  rw [SimpleGraph.mem_metricBall_iff, Nat.cast_one, SimpleGraph.edist_le_one_iff_adj_or_eq,
    deBruijnGraph_adj]
  constructor
  · rintro (⟨_, h⟩ | rfl)
    · exact Or.inr h
    · exact Or.inl rfl
  · rintro (rfl | h)
    · exact Or.inr rfl
    · by_cases hxy : x = y
      · exact Or.inr hxy
      · exact Or.inl ⟨hxy, h⟩

private lemma isFBFRel_zero_one_zero_iff {n : ℕ} {x y : DeBruijnVertex α n} :
    DeBruijnVertex.IsFBFRel x 0 1 0 y ↔ DeBruijnAdj x y := by
  rw [DeBruijnVertex.isFBFRel_iff]
  constructor
  · rintro ⟨_, _, hn, h⟩
    rw [deBruijnAdj_iff_drop_eq_take hn]
    simp only [Nat.sub_zero, List.drop_zero] at h
    rw [List.take_of_length_le (l := x.val.drop 1) (by simp)] at h
    exact h.symm
  · intro hadj
    have hn : 1 ≤ n := by
      rcases hadj with ⟨_, _, _, hx, _⟩
      have hxl := x.length_val; rw [hx] at hxl; simp only [List.length_cons] at hxl; omega
    refine ⟨Nat.zero_le 1, Nat.zero_le 1, hn, ?_⟩
    rw [deBruijnAdj_iff_drop_eq_take hn] at hadj
    simp only [Nat.sub_zero, List.drop_zero]
    rw [List.take_of_length_le (l := x.val.drop 1) (by simp), hadj]

private lemma isBFBRel_zero_one_zero_iff {n : ℕ} {x y : DeBruijnVertex α n} :
    DeBruijnVertex.IsBFBRel x 0 1 0 y ↔ DeBruijnAdj y x := by
  rw [DeBruijnVertex.isBFBRel_iff]
  constructor
  · rintro ⟨_, _, hn, h⟩
    rw [deBruijnAdj_iff_drop_eq_take hn]
    simp only [Nat.sub_zero, List.drop_zero] at h
    rw [List.take_of_length_le (l := y.val.drop 1) (by simp)] at h
    exact h
  · intro hadj
    have hn : 1 ≤ n := by
      rcases hadj with ⟨_, _, _, hy, _⟩
      have hyl := y.length_val; rw [hy] at hyl; simp only [List.length_cons] at hyl; omega
    refine ⟨Nat.zero_le 1, Nat.zero_le 1, hn, ?_⟩
    rw [deBruijnAdj_iff_drop_eq_take hn] at hadj
    simp only [Nat.sub_zero, List.drop_zero]
    rw [List.take_of_length_le (l := y.val.drop 1) (by simp), hadj]

/-- Exact finite-disjunction characterization of the closed metric ball of radius `2` in
`deBruijnGraph α n`: `y = x`, a 1-step forward/backward shift (`F`, `B`), a 2-step shared-prefix
or shared-suffix boundary move (`BF`, `FB`), or a 2-step forward/backward shift (`F²`, `B²`). -/
theorem mem_metricBall_two_deBruijnGraph_iff {n : ℕ} {x y : DeBruijnVertex α n} :
    y ∈ (deBruijnGraph α n).metricBall x 2 ↔
      y = x ∨ DeBruijnAdj x y ∨ DeBruijnAdj y x ∨
        (1 ≤ n ∧ y.val.take (n - 1) = x.val.take (n - 1)) ∨
        (1 ≤ n ∧ y.val.drop 1 = x.val.drop 1) ∨
        (2 ≤ n ∧ y.val.take (n - 2) = x.val.drop 2) ∨
        (2 ≤ n ∧ y.val.drop 2 = x.val.take (n - 2)) := by
  rw [mem_metricBall_deBruijnGraph_iff]
  constructor
  · rintro (rfl | ⟨f, b, g, hb0, ht, hrel⟩ | ⟨b, f, c, hf0, ht, hrel⟩)
    · exact Or.inl rfl
    · have hb_le : b = 1 ∨ b = 2 := by omega
      rcases hb_le with rfl | rfl
      · rcases DeBruijnVertex.isFBFRel_iff.mp hrel with ⟨hfb, hgb, hbn, hov⟩
        have hfg : (f = 0 ∧ g = 0) ∨ (f = 1 ∧ g = 0) ∨ (f = 0 ∧ g = 1) := by omega
        rcases hfg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inr (Or.inl (isFBFRel_zero_one_zero_iff.mp hrel))
        · simp only [Nat.sub_self, List.drop_zero] at hov
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hbn, hov⟩)))
        · simp only [Nat.sub_zero] at hov
          rw [List.take_of_length_le (l := y.val.drop 1) (by simp),
            List.take_of_length_le (l := x.val.drop 1) (by simp)] at hov
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hbn, hov⟩))))
      · rcases DeBruijnVertex.isFBFRel_iff.mp hrel with ⟨_, _, hbn, hov⟩
        have hf0' : f = 0 := by omega
        have hg0' : g = 0 := by omega
        subst hf0'; subst hg0'
        simp only [List.drop_zero, Nat.sub_zero] at hov
        rw [List.take_of_length_le (l := x.val.drop 2) (by simp)] at hov
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hbn, hov⟩)))))
    · have hf_le : f = 1 ∨ f = 2 := by omega
      rcases hf_le with rfl | rfl
      · rcases DeBruijnVertex.isBFBRel_iff.mp hrel with ⟨hbf, hcf, hfn, hov⟩
        have hbc : (b = 0 ∧ c = 0) ∨ (b = 1 ∧ c = 0) ∨ (b = 0 ∧ c = 1) := by omega
        rcases hbc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inr (Or.inr (Or.inl (isBFBRel_zero_one_zero_iff.mp hrel)))
        · simp only [Nat.sub_zero] at hov
          rw [List.take_of_length_le (l := y.val.drop 1) (by simp),
            List.take_of_length_le (l := x.val.drop 1) (by simp)] at hov
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hfn, hov⟩))))
        · simp only [Nat.sub_self, List.drop_zero] at hov
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hfn, hov⟩)))
      · rcases DeBruijnVertex.isBFBRel_iff.mp hrel with ⟨_, _, hfn, hov⟩
        have hb0' : b = 0 := by omega
        have hc0' : c = 0 := by omega
        subst hb0'; subst hc0'
        simp only [Nat.sub_zero, List.drop_zero] at hov
        rw [List.take_of_length_le (l := y.val.drop 2) (by simp)] at hov
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hfn, hov⟩)))))
  · rintro (rfl | hF | hB | ⟨hn, hpref⟩ | ⟨hn, hsuf⟩ | ⟨hn, hF2⟩ | ⟨hn, hB2⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨0, 1, 0, Nat.zero_lt_one, by omega, isFBFRel_zero_one_zero_iff.mpr hF⟩)
    · exact Or.inr (Or.inr ⟨0, 1, 0, Nat.zero_lt_one, by omega, isBFBRel_zero_one_zero_iff.mpr hB⟩)
    · refine Or.inr (Or.inl ⟨1, 1, 0, Nat.zero_lt_one, by omega,
        ⟨le_rfl, Nat.zero_le 1, hn, by simpa using hpref⟩⟩)
    · refine Or.inr (Or.inl ⟨0, 1, 1, Nat.zero_lt_one, by omega,
        ⟨Nat.zero_le 1, le_rfl, hn, ?_⟩⟩)
      rw [List.take_of_length_le (l := y.val.drop 1) (by simp),
        List.take_of_length_le (l := x.val.drop 1) (by simp)]
      exact hsuf
    · refine Or.inr (Or.inl ⟨0, 2, 0, by omega, by omega,
        ⟨Nat.zero_le 2, Nat.zero_le 2, hn, ?_⟩⟩)
      simp only [List.drop_zero, Nat.sub_zero]
      rw [List.take_of_length_le (l := x.val.drop 2) (by simp)]
      exact hF2
    · refine Or.inr (Or.inr ⟨0, 2, 0, by omega, by omega,
        ⟨Nat.zero_le 2, Nat.zero_le 2, hn, ?_⟩⟩)
      simp only [List.drop_zero, Nat.sub_zero]
      rw [List.take_of_length_le (l := y.val.drop 2) (by simp)]
      exact hB2

end MetricBallCharacterization

section Witnesses

private lemma list_getElem?_drop_take_const {α : Type*} (l : List α) {k len : ℕ} (a : α)
    (hconst : ∀ i, i < l.length → l[i]? = some a) (hkl : k + len ≤ l.length) (hlen : 0 < len) :
    ((l.drop k).take len)[0]? = some a := by
  have hk : k < l.length := by omega
  simp only [List.getElem?_take, hlen, ↓reduceIte, List.getElem?_drop, Nat.add_zero]
  exact hconst k hk

/-- Non-vacuity witness: `[0, 1, 2, 1]` lies in the closed metric ball of radius `2` around
`[0, 1, 2, 0]` in `deBruijnGraph (Fin 3) 4` via the `B¹F¹` boundary move (`f = 1, b = 1, g = 0`). -/
theorem mem_metricBall_two_zeroOneTwoZero_zeroOneTwoOne :
    DeBruijnVertex.mk ([0, 1, 2, 1] : List (Fin 3)) rfl ∈
      (deBruijnGraph (Fin 3) 4).metricBall
        (DeBruijnVertex.mk ([0, 1, 2, 0] : List (Fin 3)) rfl) 2 := by
  rw [mem_metricBall_two_deBruijnGraph_iff]
  right; right; right; left
  exact ⟨by decide, rfl⟩

/-- Non-tautology witness: `[0, 1, 2, 1]` does not lie in the closed metric ball of radius `1`
around `[0, 1, 2, 0]` in `deBruijnGraph (Fin 3) 4`. -/
theorem not_mem_metricBall_one_zeroOneTwoZero_zeroOneTwoOne :
    DeBruijnVertex.mk ([0, 1, 2, 1] : List (Fin 3)) rfl ∉
      (deBruijnGraph (Fin 3) 4).metricBall
        (DeBruijnVertex.mk ([0, 1, 2, 0] : List (Fin 3)) rfl) 1 := by
  rw [mem_metricBall_one_deBruijnGraph_iff]
  decide

/-- Exact distance witness: `(deBruijnGraph (Fin 3) 4).edist [0, 1, 2, 0] [0, 1, 2, 1] = 2`. -/
theorem edist_deBruijnGraph_zeroOneTwoZero_zeroOneTwoOne :
    (deBruijnGraph (Fin 3) 4).edist
      (DeBruijnVertex.mk ([0, 1, 2, 0] : List (Fin 3)) rfl)
      (DeBruijnVertex.mk ([0, 1, 2, 1] : List (Fin 3)) rfl) = 2 := by
  have hle : (deBruijnGraph (Fin 3) 4).edist
      (DeBruijnVertex.mk ([0, 1, 2, 0] : List (Fin 3)) rfl)
      (DeBruijnVertex.mk ([0, 1, 2, 1] : List (Fin 3)) rfl) ≤ 2 :=
    SimpleGraph.mem_metricBall_iff.mp mem_metricBall_two_zeroOneTwoZero_zeroOneTwoOne
  have hgt : ¬ (deBruijnGraph (Fin 3) 4).edist
      (DeBruijnVertex.mk ([0, 1, 2, 0] : List (Fin 3)) rfl)
      (DeBruijnVertex.mk ([0, 1, 2, 1] : List (Fin 3)) rfl) ≤ 1 :=
    not_mem_metricBall_one_zeroOneTwoZero_zeroOneTwoOne
  have hge : (2 : ℕ∞) ≤ (deBruijnGraph (Fin 3) 4).edist
      (DeBruijnVertex.mk ([0, 1, 2, 0] : List (Fin 3)) rfl)
      (DeBruijnVertex.mk ([0, 1, 2, 1] : List (Fin 3)) rfl) := by
    have hlt : (1 : ℕ∞) < (deBruijnGraph (Fin 3) 4).edist
        (DeBruijnVertex.mk ([0, 1, 2, 0] : List (Fin 3)) rfl)
        (DeBruijnVertex.mk ([0, 1, 2, 1] : List (Fin 3)) rfl) := lt_of_not_ge hgt
    exact Order.add_one_le_of_lt hlt
  exact le_antisymm hle hge

/-- Sharpness witness for the diameter bound: `(deBruijnGraph (Fin 3) 4).edist [0, 0, 0, 0]
[1, 1, 1, 1] = 4`. -/
theorem edist_deBruijnGraph_zero_one_eq_four :
    (deBruijnGraph (Fin 3) 4).edist
      (DeBruijnVertex.mk ([0, 0, 0, 0] : List (Fin 3)) rfl)
      (DeBruijnVertex.mk ([1, 1, 1, 1] : List (Fin 3)) rfl) = 4 := by
  let x : DeBruijnVertex (Fin 3) 4 := DeBruijnVertex.mk [0, 0, 0, 0] rfl
  let y : DeBruijnVertex (Fin 3) 4 := DeBruijnVertex.mk [1, 1, 1, 1] rfl
  have hle : (deBruijnGraph (Fin 3) 4).edist x y ≤ 4 := edist_deBruijnGraph_le x y
  have hnot : y ∉ (deBruijnGraph (Fin 3) 4).metricBall x 3 := by
    rw [mem_metricBall_deBruijnGraph_iff]
    have hx_const : ∀ i, i < x.val.length → x.val[i]? = some (0 : Fin 3) := by decide
    have hy_const : ∀ i, i < y.val.length → y.val[i]? = some (1 : Fin 3) := by decide
    rintro (heq | ⟨f, b, g, _, ht, hrel⟩ | ⟨b, f, c, _, ht, hrel⟩)
    · revert heq; decide
    · rcases DeBruijnVertex.isFBFRel_iff.mp hrel with ⟨hfb, hgb, _, hov⟩
      have hlen : 0 < 4 - b := by omega
      have h0 := list_getElem?_drop_take_const y.val (k := g) (len := 4 - b) (1 : Fin 3) hy_const
        (by rw [y.length_val]; omega) hlen
      have h1 := list_getElem?_drop_take_const x.val (k := b - f) (len := 4 - b) (0 : Fin 3)
        hx_const (by rw [x.length_val]; omega) hlen
      rw [hov, h1] at h0
      cases h0
    · rcases DeBruijnVertex.isBFBRel_iff.mp hrel with ⟨hbf, hcf, _, hov⟩
      have hlen : 0 < 4 - f := by omega
      have h0 := list_getElem?_drop_take_const y.val (k := f - c) (len := 4 - f) (1 : Fin 3)
        hy_const (by rw [y.length_val]; omega) hlen
      have h1 := list_getElem?_drop_take_const x.val (k := b) (len := 4 - f) (0 : Fin 3) hx_const
        (by rw [x.length_val]; omega) hlen
      rw [hov, h1] at h0
      cases h0
  have hge : (4 : ℕ∞) ≤ (deBruijnGraph (Fin 3) 4).edist x y :=
    Order.add_one_le_of_lt (lt_of_not_ge (by simpa [SimpleGraph.mem_metricBall_iff] using hnot))
  exact le_antisymm hle hge

end Witnesses

