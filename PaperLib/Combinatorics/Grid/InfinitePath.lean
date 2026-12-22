module

public import Mathlib.Combinatorics.SimpleGraph.Hasse

/-!
# Induced Paths, Isolated Path Components, Bi-Infinite Paths, and Finite-Window Separation

This module develops induced (chordless) paths, isolated induced-path components of vertex subsets,
and bi-infinite simple paths on arbitrary simple graphs `SimpleGraph V`, culminating in the
finite-window connectivity separation theorem for pairs of simple graphs agreeing on all edges not
incident to a finite vertex set $B \subseteq V$.

## Main declarations

- `SimpleGraph.Walk.IsInducedPath`: predicate for an induced (chordless) path in a simple graph.
- `SimpleGraph.Walk.ofChain`: finite walk constructed from a consecutive-step sequence `ℕ → V`.
- `SimpleGraph.IsIsolatedPathComponent`: predicate for an induced path forming a connected
  component of $G[S]$.
- `SimpleGraph.IsBiInfinitePath`, `SimpleGraph.HasBiInfinitePath`: bi-infinite simple paths
  $\mathbb{Z} \to V$ and existence of a bi-infinite simple path in $G$.
- `SimpleGraph.exists_not_reachable_of_hasBiInfinitePath`: general finite-window ray-separation
  theorem when $H$ and $H'$ agree on all edges avoiding a finite vertex set $B$, $H'$ has a
  bi-infinite path, and $H$ does not.
- `SimpleGraph.exists_mem_not_reachable_induce_of_hasBiInfinitePath_union`: vertex-modification
  specialization to induced subgraphs $G[S]$ and $G[S \cup A]$ when $A \subseteq B$.
- `SimpleGraph.exists_not_reachable_of_hasBiInfinitePath_of_le`: subgraph specialization when
  $H' \le G$ and $H$ agree outside $B$.

## References

* Oscar Defrain, Jean-Florent Raymond, *Sparse graphs without long induced paths*,
  arXiv:2304.09679 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

section InducedPaths

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- A walk $p$ in a simple graph $G$ is an *induced path* (or chordless path) if it is a simple
path (`p.IsPath`) and every edge of $G$ between two vertices of `p.support` belongs to
`p.edges`. -/
def Walk.IsInducedPath {u v : V} (p : G.Walk u v) : Prop :=
  p.IsPath ∧ ∀ x ∈ p.support, ∀ y ∈ p.support, G.Adj x y → s(x, y) ∈ p.edges

/-- Definitional equality for `SimpleGraph.Walk.IsInducedPath`. -/
lemma Walk.isInducedPath_def {u v : V} (p : G.Walk u v) :
    p.IsInducedPath =
      (p.IsPath ∧ ∀ x ∈ p.support, ∀ y ∈ p.support, G.Adj x y → s(x, y) ∈ p.edges) := rfl

/- `@[simp]` omitted to preserve `simpNF` on derived and equivariance `@[simp]` lemmas. -/
/-- Logical characterization of `SimpleGraph.Walk.IsInducedPath`. -/
@[grind =]
lemma Walk.isInducedPath_iff {u v : V} {p : G.Walk u v} :
    p.IsInducedPath ↔
      p.IsPath ∧ ∀ x ∈ p.support, ∀ y ∈ p.support, G.Adj x y → s(x, y) ∈ p.edges := Iff.rfl

/-- Every induced path is in particular a simple path. -/
lemma Walk.IsInducedPath.isPath {u v : V} {p : G.Walk u v} (hp : p.IsInducedPath) : p.IsPath :=
  hp.1

/-- Along an induced path $p$, any edge of $G$ between two vertices of `p.support` belongs to
`p.edges`. -/
lemma Walk.IsInducedPath.mem_edges_of_adj {u v : V} {p : G.Walk u v} (hp : p.IsInducedPath)
    {x y : V} (hx : x ∈ p.support) (hy : y ∈ p.support) (hadj : G.Adj x y) :
    s(x, y) ∈ p.edges :=
  hp.2 x hx y hy hadj

/-- Every trivial walk `SimpleGraph.Walk.nil` at a vertex $u$ is an induced path. -/
lemma Walk.isInducedPath_nil (u : V) : (Walk.nil : G.Walk u u).IsInducedPath :=
  ⟨Walk.IsPath.nil, fun x hx y hy hadj ↦ by
    rw [Walk.mem_support_nil_iff.mp hx, Walk.mem_support_nil_iff.mp hy] at hadj
    exact False.elim (G.loopless.irrefl _ hadj)⟩

/-- Every single-edge walk `SimpleGraph.Adj.toWalk` is an induced path. -/
lemma Adj.isInducedPath_toWalk {u v : V} (h : G.Adj u v) : h.toWalk.IsInducedPath := by
  refine ⟨h.isPath_toWalk, fun x hx y hy hadj ↦ ?_⟩
  simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
    or_false] at hx hy
  simp only [Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false]
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact False.elim (G.loopless.irrefl _ hadj)
  · rfl
  · exact Sym2.eq_swap
  · exact False.elim (G.loopless.irrefl _ hadj)

/-- The reverse of an induced path is an induced path. -/
lemma Walk.IsInducedPath.reverse {u v : V} {p : G.Walk u v} (hp : p.IsInducedPath) :
    p.reverse.IsInducedPath := by
  refine ⟨hp.1.reverse, fun x hx y hy hadj ↦ ?_⟩
  rw [Walk.support_reverse, List.mem_reverse] at hx hy
  rw [Walk.edges_reverse, List.mem_reverse]
  exact hp.2 x hx y hy hadj

/-- Reversing a walk preserves and reflects `SimpleGraph.Walk.IsInducedPath`. -/
@[simp, grind =]
lemma Walk.isInducedPath_reverse_iff {u v : V} (p : G.Walk u v) :
    p.reverse.IsInducedPath ↔ p.IsInducedPath :=
  ⟨fun h ↦ by rw [← Walk.reverse_reverse p]; exact h.reverse, Walk.IsInducedPath.reverse⟩

/-- Endpoint transport `SimpleGraph.Walk.copy` preserves and reflects
`SimpleGraph.Walk.IsInducedPath`. -/
@[simp, grind =]
lemma Walk.isInducedPath_copy {u v u' v' : V} (p : G.Walk u v) (hu : u = u') (hv : v = v') :
    (p.copy hu hv).IsInducedPath ↔ p.IsInducedPath := by
  subst hu hv; rfl

/-- The left prefix of a concatenated induced path `p.append q` is an induced path. -/
lemma Walk.IsInducedPath.of_append_left {u v w : V} {p : G.Walk u v} {q : G.Walk v w}
    (h : (p.append q).IsInducedPath) : p.IsInducedPath := by
  refine ⟨h.1.of_append_left, fun x hx y hy hadj ↦ ?_⟩
  have he := h.2 x ((p.mem_support_append_iff q).mpr (Or.inl hx))
    y ((p.mem_support_append_iff q).mpr (Or.inl hy)) hadj
  rw [Walk.edges_append, List.mem_append] at he
  rcases he with hp | hq
  · exact hp
  · have hxv : x = v := by
      by_contra hne
      exact Walk.IsPath.ne_of_mem_support_of_append h.1 hne hx
        (Walk.fst_mem_support_of_mem_edges q hq) rfl
    have hyv : y = v := by
      by_contra hne
      exact Walk.IsPath.ne_of_mem_support_of_append h.1 hne hy
        (Walk.snd_mem_support_of_mem_edges q hq) rfl
    subst hxv hyv; exact False.elim (G.loopless.irrefl _ hadj)

/-- The right suffix of a concatenated induced path `p.append q` is an induced path. -/
lemma Walk.IsInducedPath.of_append_right {u v w : V} {p : G.Walk u v} {q : G.Walk v w}
    (h : (p.append q).IsInducedPath) : q.IsInducedPath := by
  have hrev := h.reverse
  rw [Walk.reverse_append] at hrev
  simpa using hrev.of_append_left.reverse

/-- Every subwalk of an induced path is an induced path. -/
lemma Walk.isInducedPath_of_isSubwalk {u v u' v' : V} {p : G.Walk u v} {q : G.Walk u' v'}
    (hsub : p.IsSubwalk q) (hq : q.IsInducedPath) : p.IsInducedPath := by
  obtain ⟨r₁, r₂, rfl⟩ := hsub
  exact hq.of_append_left.of_append_right

/-- Concatenating two induced paths $p : u \leadsto v$ and $q : v \leadsto w$ whose supports meet
only at $v$ and have no cross-edges away from $v$ yields an induced path. -/
lemma Walk.IsInducedPath.append {u v w : V} {p : G.Walk u v} {q : G.Walk v w}
    (hp : p.IsInducedPath) (hq : q.IsInducedPath)
    (hdisj : ∀ x ∈ p.support, ∀ y ∈ q.support, x = y → x = v)
    (hno_chord : ∀ x ∈ p.support, x ≠ v → ∀ y ∈ q.support, y ≠ v → ¬ G.Adj x y) :
    (p.append q).IsInducedPath := by
  refine ⟨Walk.IsPath.mk' ?_, fun x hx y hy hadj ↦ ?_⟩
  · rw [Walk.support_append]
    refine hp.1.support_nodup.append hq.1.support_nodup.tail fun x hxp hxq ↦ ?_
    have hxq' : x ∈ q.support := List.mem_of_mem_tail hxq
    have hxv : x = v := hdisj x hxp x hxq' rfl
    subst hxv
    have hnd := hq.1.support_nodup
    cases q with
    | nil => simp at hxq
    | cons ha q' =>
      simp only [Walk.support_cons, List.tail_cons, List.nodup_cons] at hxq hnd
      exact hnd.1 hxq
  · rw [p.mem_support_append_iff q] at hx hy
    rw [Walk.edges_append, List.mem_append]
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact Or.inl (hp.2 x hx y hy hadj)
    · by_cases hxv : x = v
      · subst hxv; exact Or.inr (hq.2 x q.start_mem_support y hy hadj)
      · by_cases hyv : y = v
        · subst hyv; exact Or.inl (hp.2 x hx y p.end_mem_support hadj)
        · exact False.elim (hno_chord x hx hxv y hy hyv hadj)
    · by_cases hyv : y = v
      · subst hyv; exact Or.inr (hq.2 x hx y q.start_mem_support hadj)
      · by_cases hxv : x = v
        · subst hxv; exact Or.inl (hp.2 x p.end_mem_support y hy hadj)
        · exact False.elim (hno_chord y hy hyv x hx hxv hadj.symm)
    · exact Or.inr (hq.2 x hx y hy hadj)

/-- Mapping an induced path along a graph isomorphism produces an induced path. -/
lemma Walk.IsInducedPath.map {V' : Type*} {G' : SimpleGraph V'} (φ : G ≃g G')
    {u v : V} {p : G.Walk u v} (hp : p.IsInducedPath) :
    (p.map φ.toHom).IsInducedPath := by
  refine ⟨Walk.IsPath.mk' ?_, fun x hx y hy hadj ↦ ?_⟩
  · rw [Walk.support_map]
    exact hp.1.support_nodup.map φ.injective
  · rw [Walk.support_map, List.mem_map] at hx hy
    obtain ⟨x₀, hx₀, rfl⟩ := hx
    obtain ⟨y₀, hy₀, rfl⟩ := hy
    have hadj₀ : G.Adj x₀ y₀ := (φ.map_rel_iff).mp hadj
    have he₀ := hp.2 x₀ hx₀ y₀ hy₀ hadj₀
    rw [Walk.edges_map, List.mem_map]
    exact ⟨s(x₀, y₀), he₀, rfl⟩

/-- Graph isomorphisms preserve and reflect `SimpleGraph.Walk.IsInducedPath`. -/
@[simp, grind =]
lemma Walk.isInducedPath_map_iso_iff {V' : Type*} {G' : SimpleGraph V'} (φ : G ≃g G')
    {u v : V} {p : G.Walk u v} :
    (p.map φ.toHom).IsInducedPath ↔ p.IsInducedPath := by
  refine ⟨fun h ↦ ?_, Walk.IsInducedPath.map φ⟩
  have h' := h.map φ.symm
  have heq : ((p.map φ.toHom).map φ.symm.toHom).copy
      (φ.symm_apply_apply u) (φ.symm_apply_apply v) = p := by
    apply Walk.ext_support
    rw [Walk.support_copy, Walk.support_map, Walk.support_map, List.map_map]
    simp [Function.comp_def]
  rwa [← Walk.isInducedPath_copy _ (φ.symm_apply_apply u) (φ.symm_apply_apply v), heq] at h'

private lemma mem_edges_getVert_one {u v w : V} {q : G.Walk u v}
    (hq : q.IsPath) (hne : u ≠ w) (he : s(u, w) ∈ q.edges) :
    q.getVert 1 = w := by
  cases q with
  | nil => simp at he
  | @cons _ z _ ha q' =>
    have hnot : u ∉ q'.support := (Walk.cons_isPath_iff ha q').mp hq |>.2
    simp only [Walk.edges_cons, List.mem_cons] at he
    rcases he with heq | hmem
    · rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨_, h2⟩
      · simp
      · exact False.elim (hne (h2 ▸ rfl))
    · exact False.elim (hnot (Walk.fst_mem_support_of_mem_edges q' hmem))

/-- Any neighbor $w \in p.\mathrm{support}$ of a vertex $x \in p.\mathrm{support}$ along an
induced path $p$ is either the immediate predecessor or immediate successor of $x$ on $p$. -/
lemma Walk.IsInducedPath.adj_of_mem_support_eq_prev_or_next {u v x w : V} {p : G.Walk u v}
    [DecidableEq V] (hp : p.IsInducedPath) (hx : x ∈ p.support) (hw : w ∈ p.support)
    (hadj : G.Adj x w) :
    w = (p.takeUntil x hx).reverse.getVert 1 ∨ w = (p.dropUntil x hx).getVert 1 := by
  have hp_eq := (p.take_spec hx).symm
  have he := hp.2 x hx w hw hadj
  rw [hp_eq, Walk.edges_append, List.mem_append] at he
  rcases he with he₁ | he₂
  · left
    have hrev : s(x, w) ∈ (p.takeUntil x hx).reverse.edges := by
      rw [Walk.edges_reverse, List.mem_reverse]; exact he₁
    exact (mem_edges_getVert_one ((hp_eq ▸ hp.1).of_append_left.reverse) hadj.ne hrev).symm
  · right
    exact (mem_edges_getVert_one ((hp_eq ▸ hp.1).of_append_right) hadj.ne he₂).symm

/-- Non-vacuity witness: in `SimpleGraph.pathGraph` $3$, the $2$-edge walk $0 - 1 - 2$ is an
induced path between distinct endpoints. -/
lemma isInducedPath_pathGraph_three :
    ((pathGraph_adj.mpr (Or.inl rfl) : (pathGraph 3).Adj 0 1).toWalk.append
      (pathGraph_adj.mpr (Or.inl rfl) : (pathGraph 3).Adj 1 2).toWalk).IsInducedPath := by
  refine Walk.IsInducedPath.append
    (Adj.isInducedPath_toWalk (pathGraph_adj.mpr (Or.inl rfl)))
    (Adj.isInducedPath_toWalk (pathGraph_adj.mpr (Or.inl rfl))) ?_ ?_
  · intro x hx y hy hxy
    subst hxy
    simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with h | h
    · exact h
    · exfalso; revert h; decide
    · rfl
    · rfl
  · intro x hx hx1 y hy hy1 hadj
    simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hx hy
    rcases hx with rfl | rfl
    · rcases hy with rfl | rfl
      · exact hy1 rfl
      · revert hadj; rw [pathGraph_adj]; decide
    · exact hx1 rfl

/-- Non-tautology witness: in the complete graph $\top$ on `Fin` $3$, the $2$-edge simple path
$0 - 1 - 2$ is not an induced path because of the chord $0 - 2$. -/
lemma not_isInducedPath_top_fin_three :
    ¬ (((by decide : (⊤ : SimpleGraph (Fin 3)).Adj 0 1).toWalk.append
      (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 1 2).toWalk)).IsInducedPath := by
  rw [Walk.isInducedPath_iff]
  rintro ⟨_, hchord⟩
  have he := hchord 0 (by simp) 2 (by simp) (by decide)
  simp only [Walk.edges_append, Walk.edges_cons, Walk.edges_nil, List.mem_append,
    List.mem_cons, List.not_mem_nil, or_false, Sym2.eq_iff] at he
  revert he; decide

end SimpleGraph

end InducedPaths

section ChainWalksAndIsolatedPathComponents

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- The walk of length $n$ from $f(a)$ to $f(a + n)$ formed by concatenating consecutive steps of a
chain $f : \mathbb{N} \to V$ satisfying $G.\mathrm{Adj}\;(f(k))\;(f(k + 1))$ for all $k$. -/
def Walk.ofChain (f : ℕ → V) (hadj : ∀ k, G.Adj (f k) (f (k + 1))) :
    (a n : ℕ) → G.Walk (f a) (f (a + n))
  | _, 0 => Walk.nil
  | a, n + 1 => (Walk.ofChain f hadj a n).concat (hadj (a + n))

/-- A zero-length chain walk `SimpleGraph.Walk.ofChain` $f\;hadj\;a\;0$ is
`SimpleGraph.Walk.nil`. -/
@[simp, grind =]
lemma Walk.ofChain_zero (f : ℕ → V) (hadj : ∀ k, G.Adj (f k) (f (k + 1))) (a : ℕ) :
    Walk.ofChain f hadj a 0 = Walk.nil := rfl

/-- Step-recursion equation for `SimpleGraph.Walk.ofChain` at length $n + 1$. -/
@[simp, grind =]
lemma Walk.ofChain_succ (f : ℕ → V) (hadj : ∀ k, G.Adj (f k) (f (k + 1))) (a n : ℕ) :
    Walk.ofChain f hadj a (n + 1) = (Walk.ofChain f hadj a n).concat (hadj (a + n)) := rfl

/-- Definitional pattern-matching unfolding of `SimpleGraph.Walk.ofChain`. -/
lemma Walk.ofChain_def (f : ℕ → V) (hadj : ∀ k, G.Adj (f k) (f (k + 1))) (a n : ℕ) :
    Walk.ofChain f hadj a n =
      match n with
      | 0 => Walk.nil
      | m + 1 => (Walk.ofChain f hadj a m).concat (hadj (a + m)) := by
  cases n <;> rfl

/-- Head-splitting identity for `SimpleGraph.Walk.ofChain`: the $(n + 1)$-step chain walk
starting at $a$ equals the initial edge $f(a) \to f(a + 1)$ prepended via `SimpleGraph.Walk.cons`
to the $n$-step chain walk starting at $a + 1$. -/
lemma Walk.ofChain_succ_cons (f : ℕ → V) (hadj : ∀ k, G.Adj (f k) (f (k + 1))) (a n : ℕ) :
    Walk.ofChain f hadj a (n + 1) =
      Walk.cons (hadj a)
        ((Walk.ofChain f hadj (a + 1) n).copy rfl (congrArg f (Nat.add_right_comm a 1 n))) := by
  apply Walk.ext_support
  induction n with
  | zero => simp [Walk.ofChain]
  | succ n ih =>
    rw [Walk.ofChain_succ, Walk.support_concat, ih, Walk.support_cons, Walk.support_copy,
      List.cons_append, Walk.support_cons, Walk.support_copy, Walk.ofChain_succ,
      Walk.support_concat, show a + (n + 1 + 1) = a + 1 + (n + 1) by omega]

/-- The chain walk `SimpleGraph.Walk.ofChain` $f\;hadj\;a\;n$ has length $n$. -/
@[simp, grind =]
lemma Walk.length_ofChain (f : ℕ → V) (hadj : ∀ k, G.Adj (f k) (f (k + 1))) (a n : ℕ) :
    (Walk.ofChain f hadj a n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [ih]

/-- Membership in the vertex support of `SimpleGraph.Walk.ofChain` $f\;hadj\;a\;n$: a vertex $x$
occurs along the walk if and only if $x = f(a + k)$ for some $k \le n$. -/
lemma Walk.mem_support_ofChain_iff (f : ℕ → V) (hadj : ∀ k, G.Adj (f k) (f (k + 1)))
    (a n : ℕ) (x : V) :
    x ∈ (Walk.ofChain f hadj a n).support ↔ ∃ k ≤ n, x = f (a + k) := by
  induction n with
  | zero => simp [Walk.ofChain]
  | succ n ih =>
    simp only [Walk.ofChain, Walk.support_concat, List.mem_append, List.mem_singleton, ih]
    constructor
    · rintro (⟨k, hk, rfl⟩ | rfl)
      · exact ⟨k, Nat.le_succ_of_le hk, rfl⟩
      · exact ⟨n + 1, le_rfl, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      rcases Nat.of_le_succ hk with hle | rfl
      · exact Or.inl ⟨k, hle, rfl⟩
      · exact Or.inr rfl

/-- For every $k < n$, the step edge $s(f(a + k), f(a + k + 1))$ belongs to the edge list of
`SimpleGraph.Walk.ofChain` $f\;hadj\;a\;n$. -/
lemma Walk.mem_edges_ofChain (f : ℕ → V) (hadj : ∀ k, G.Adj (f k) (f (k + 1)))
    (a n k : ℕ) (hk : k < n) :
    s(f (a + k), f (a + k + 1)) ∈ (Walk.ofChain f hadj a n).edges := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [Walk.ofChain, Walk.edges_concat, List.concat_eq_append, List.mem_append,
      List.mem_singleton]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
    · exact Or.inl (ih hlt)
    · exact Or.inr rfl

/-- If $k \mapsto f(a + k)$ is injective on $\{0, \dots, n\}$, then `SimpleGraph.Walk.ofChain`
$f\;hadj\;a\;n$ is a simple path. -/
lemma Walk.isPath_ofChain (f : ℕ → V) (hadj : ∀ k, G.Adj (f k) (f (k + 1)))
    (a n : ℕ) (hinj : ∀ i ≤ n, ∀ j ≤ n, f (a + i) = f (a + j) → i = j) :
    (Walk.ofChain f hadj a n).IsPath := by
  refine Walk.IsPath.mk' ?_
  induction n with
  | zero => simp [Walk.ofChain]
  | succ n ih =>
    rw [Walk.ofChain, Walk.support_concat, ← List.concat_eq_append, List.nodup_concat]
    refine ⟨?_, ih (fun i hi j hj h ↦ hinj i (by omega) j (by omega) h)⟩
    rw [Walk.mem_support_ofChain_iff]
    rintro ⟨k, hk, heq⟩
    have := hinj (n + 1) le_rfl k (by omega) heq
    omega

/-- If $k \mapsto f(a + k)$ is injective on $\{0, \dots, n\}$ and no non-consecutive vertices
among $f(a), \dots, f(a + n)$ are adjacent in $G$, then `SimpleGraph.Walk.ofChain` $f\;hadj\;a\;n$
is an induced path. -/
lemma Walk.isInducedPath_ofChain (f : ℕ → V) (hadj : ∀ k, G.Adj (f k) (f (k + 1)))
    (a n : ℕ) (hinj : ∀ i ≤ n, ∀ j ≤ n, f (a + i) = f (a + j) → i = j)
    (hchord : ∀ i ≤ n, ∀ j ≤ n, G.Adj (f (a + i)) (f (a + j)) → i + 1 = j ∨ j + 1 = i) :
    (Walk.ofChain f hadj a n).IsInducedPath := by
  refine ⟨Walk.isPath_ofChain f hadj a n hinj, fun x hx y hy hxy ↦ ?_⟩
  rw [Walk.mem_support_ofChain_iff] at hx hy
  obtain ⟨i, hi, rfl⟩ := hx
  obtain ⟨j, hj, rfl⟩ := hy
  rcases hchord i hi j hj hxy with hij | hji
  · subst hij
    rw [show a + (i + 1) = a + i + 1 by omega]
    exact Walk.mem_edges_ofChain f hadj a n i (by omega)
  · subst hji
    rw [show a + (j + 1) = a + j + 1 by omega, Sym2.eq_swap]
    exact Walk.mem_edges_ofChain f hadj a n j (by omega)

/-- A walk $p$ is an *isolated path component* of a vertex set $S \subseteq V$ in $G$ if $p$ is an
induced path in $G$, every vertex of `p.support` lies in $S$, and no vertex of `p.support` is
adjacent in $G$ to any vertex of $S$ outside `p.support`. -/
def IsIsolatedPathComponent (G : SimpleGraph V) (S : Set V) {u v : V} (p : G.Walk u v) : Prop :=
  p.IsInducedPath ∧ (∀ x ∈ p.support, x ∈ S) ∧
    ∀ x ∈ p.support, ∀ y ∈ S, G.Adj x y → y ∈ p.support

/-- Definitional equality for `SimpleGraph.IsIsolatedPathComponent`. -/
lemma isIsolatedPathComponent_def (G : SimpleGraph V) (S : Set V) {u v : V} (p : G.Walk u v) :
    G.IsIsolatedPathComponent S p =
      (p.IsInducedPath ∧ (∀ x ∈ p.support, x ∈ S) ∧
        ∀ x ∈ p.support, ∀ y ∈ S, G.Adj x y → y ∈ p.support) := rfl

/-- Simp characterization of `SimpleGraph.IsIsolatedPathComponent`. -/
@[simp, grind =]
lemma isIsolatedPathComponent_iff {S : Set V} {u v : V} {p : G.Walk u v} :
    G.IsIsolatedPathComponent S p ↔
      p.IsInducedPath ∧ (∀ x ∈ p.support, x ∈ S) ∧
        ∀ x ∈ p.support, ∀ y ∈ S, G.Adj x y → y ∈ p.support := Iff.rfl

/-- Every isolated path component of $S$ in $G$ is an induced path. -/
lemma IsIsolatedPathComponent.isInducedPath {S : Set V} {u v : V} {p : G.Walk u v}
    (h : G.IsIsolatedPathComponent S p) : p.IsInducedPath :=
  h.1

/-- Every vertex in the support of an isolated path component of $S$ belongs to $S$. -/
lemma IsIsolatedPathComponent.mem_of_mem_support {S : Set V} {u v : V} {p : G.Walk u v}
    (h : G.IsIsolatedPathComponent S p) {x : V} (hx : x ∈ p.support) : x ∈ S :=
  h.2.1 x hx

/-- Any neighbor in $S$ of a vertex on an isolated path component $p$ of $S$ lies in
`p.support`. -/
lemma IsIsolatedPathComponent.mem_support_of_adj {S : Set V} {u v : V} {p : G.Walk u v}
    (h : G.IsIsolatedPathComponent S p) {x y : V} (hx : x ∈ p.support) (hy : y ∈ S)
    (hadj : G.Adj x y) : y ∈ p.support :=
  h.2.2 x hx y hy hadj

/-- Reversing an isolated path component of $S$ yields an isolated path component of $S$. -/
lemma IsIsolatedPathComponent.reverse {S : Set V} {u v : V} {p : G.Walk u v}
    (h : G.IsIsolatedPathComponent S p) : G.IsIsolatedPathComponent S p.reverse := by
  refine ⟨h.1.reverse, fun x hx ↦ h.2.1 x (by simpa using hx), fun x hx y hy hadj ↦ ?_⟩
  simpa using h.2.2 x (by simpa using hx) y hy hadj

/-- Endpoint transport `SimpleGraph.Walk.copy` preserves and reflects
`SimpleGraph.IsIsolatedPathComponent`. -/
lemma isIsolatedPathComponent_copy {S : Set V} {u v u' v' : V} (p : G.Walk u v)
    (hu : u = u') (hv : v = v') :
    G.IsIsolatedPathComponent S (p.copy hu hv) ↔ G.IsIsolatedPathComponent S p := by
  subst hu hv; rfl

/-- Non-vacuity witness: in `SimpleGraph.pathGraph` $4$, the single-edge walk $0 - 1$ is an
isolated path component of $\{0, 1, 3\}$ because $3$ is non-adjacent to $0$ and $1$. -/
lemma isIsolatedPathComponent_pathGraph_four :
    (pathGraph 4).IsIsolatedPathComponent ({0, 1, 3} : Set (Fin 4))
      (pathGraph_adj.mpr (Or.inl rfl) : (pathGraph 4).Adj 0 1).toWalk := by
  refine ⟨Adj.isInducedPath_toWalk _, fun x hx ↦ ?_, fun x hx y hy hadj ↦ ?_⟩
  · simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hx
    rcases hx with rfl | rfl <;> simp
  · simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hx ⊢
    rcases hy with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · rcases hx with rfl | rfl <;> { revert hadj; rw [pathGraph_adj]; decide }

/-- Non-tautology witness: in `SimpleGraph.pathGraph` $4$, the single-edge walk $0 - 1$ is not an
isolated path component of $\{0, 1, 2\}$ because $1$ is adjacent to $2 \notin \{0, 1\}$. -/
lemma not_isIsolatedPathComponent_pathGraph_four :
    ¬ (pathGraph 4).IsIsolatedPathComponent ({0, 1, 2} : Set (Fin 4))
      (pathGraph_adj.mpr (Or.inl rfl) : (pathGraph 4).Adj 0 1).toWalk := by
  rw [isIsolatedPathComponent_iff]
  rintro ⟨_, _, hiso⟩
  have hmem := hiso 1 (by simp) 2 (by simp) (pathGraph_adj.mpr (Or.inl rfl))
  simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
    or_false] at hmem
  revert hmem; decide

end SimpleGraph

end ChainWalksAndIsolatedPathComponents

section BiInfinitePaths

namespace SimpleGraph

variable {V : Type*} {G H : SimpleGraph V}

/-- A map $f : \mathbb{Z} \to V$ is a *bi-infinite simple path* (or two-way infinite path) in a
simple graph $G$ if $f$ is injective and $G.\mathrm{Adj}\;(f(k))\;(f(k + 1))$ holds for every
$k \in \mathbb{Z}$. -/
def IsBiInfinitePath (G : SimpleGraph V) (f : ℤ → V) : Prop :=
  Function.Injective f ∧ ∀ k : ℤ, G.Adj (f k) (f (k + 1))

/-- Definitional equality for `SimpleGraph.IsBiInfinitePath`. -/
lemma isBiInfinitePath_def (G : SimpleGraph V) (f : ℤ → V) :
    G.IsBiInfinitePath f =
      (Function.Injective f ∧ ∀ k : ℤ, G.Adj (f k) (f (k + 1))) := rfl

/- `@[simp]` omitted to preserve `simpNF` on derived and equivariance `@[simp]` lemmas. -/
/-- Logical characterization of `SimpleGraph.IsBiInfinitePath`. -/
@[grind =]
lemma isBiInfinitePath_iff {f : ℤ → V} :
    G.IsBiInfinitePath f ↔ Function.Injective f ∧ ∀ k : ℤ, G.Adj (f k) (f (k + 1)) := Iff.rfl

/-- Every bi-infinite simple path $f : \mathbb{Z} \to V$ is injective. -/
lemma IsBiInfinitePath.injective {f : ℤ → V} (hf : G.IsBiInfinitePath f) :
    Function.Injective f :=
  hf.1

/-- Along a bi-infinite simple path $f$, consecutive vertices $f(k)$ and $f(k + 1)$ are adjacent
in $G$ for every $k \in \mathbb{Z}$. -/
lemma IsBiInfinitePath.adj_succ {f : ℤ → V} (hf : G.IsBiInfinitePath f) (k : ℤ) :
    G.Adj (f k) (f (k + 1)) :=
  hf.2 k

/-- Monotonicity of `SimpleGraph.IsBiInfinitePath` with respect to the subgraph order $G \le H$. -/
lemma IsBiInfinitePath.mono (hGH : G ≤ H) {f : ℤ → V} (hf : G.IsBiInfinitePath f) :
    H.IsBiInfinitePath f :=
  ⟨hf.1, fun k ↦ hGH (hf.2 k)⟩

/-- Composing a bi-infinite simple path with an injective graph homomorphism yields a bi-infinite
simple path. -/
lemma IsBiInfinitePath.map {W : Type*} {G' : SimpleGraph W} (φ : G →g G')
    (hφ : Function.Injective φ) {f : ℤ → V} (hf : G.IsBiInfinitePath f) :
    G'.IsBiInfinitePath (φ ∘ f) :=
  ⟨hφ.comp hf.1, fun k ↦ φ.map_adj (hf.2 k)⟩

/-- Postcomposing a sequence $f : \mathbb{Z} \to V$ with a graph isomorphism $e : G \simeq_g G'$
preserves and reflects `SimpleGraph.IsBiInfinitePath`. -/
@[simp, grind =]
lemma Iso.isBiInfinitePath_comp_iff {W : Type*} {G' : SimpleGraph W} (e : G ≃g G')
    {f : ℤ → V} :
    G'.IsBiInfinitePath (e ∘ f) ↔ G.IsBiInfinitePath f := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map e.toHom e.injective⟩
  simpa [Function.comp_def] using h.map e.symm.toHom e.symm.injective

/-- A simple graph $G$ *has a bi-infinite path* if there exists a map $f : \mathbb{Z} \to V$
satisfying `SimpleGraph.IsBiInfinitePath`. -/
def HasBiInfinitePath (G : SimpleGraph V) : Prop :=
  ∃ f : ℤ → V, G.IsBiInfinitePath f

/-- Definitional equality for `SimpleGraph.HasBiInfinitePath`. -/
lemma hasBiInfinitePath_def (G : SimpleGraph V) :
    G.HasBiInfinitePath = (∃ f : ℤ → V, G.IsBiInfinitePath f) := rfl

/-- Simp characterization of `SimpleGraph.HasBiInfinitePath`. -/
@[simp, grind =]
lemma hasBiInfinitePath_iff :
    G.HasBiInfinitePath ↔ ∃ f : ℤ → V, G.IsBiInfinitePath f := Iff.rfl

/-- Monotonicity of `SimpleGraph.HasBiInfinitePath` with respect to the subgraph order $G \le H$. -/
lemma HasBiInfinitePath.mono (hGH : G ≤ H) (h : G.HasBiInfinitePath) :
    H.HasBiInfinitePath :=
  let ⟨f, hf⟩ := h; ⟨f, hf.mono hGH⟩

/-- Graph isomorphisms preserve and reflect `SimpleGraph.HasBiInfinitePath`. -/
lemma Iso.hasBiInfinitePath_iff {W : Type*} {G' : SimpleGraph W} (e : G ≃g G') :
    G.HasBiInfinitePath ↔ G'.HasBiInfinitePath :=
  ⟨fun ⟨f, hf⟩ ↦ ⟨e ∘ f, (e.isBiInfinitePath_comp_iff).mpr hf⟩,
   fun ⟨f, hf⟩ ↦ ⟨e.symm ∘ f, (e.symm.isBiInfinitePath_comp_iff).mpr hf⟩⟩

/-- Non-vacuity witness: on the nontrivial vertex type $\mathbb{Z}$, the complete graph $\top$
admits the identity map as a bi-infinite simple path. -/
lemma isBiInfinitePath_top_int :
    (⊤ : SimpleGraph ℤ).IsBiInfinitePath id :=
  ⟨Function.injective_id, fun k ↦ by simp [top_adj]⟩

/-- Non-vacuity witness: on $\mathbb{Z}$, the complete graph $\top$ has a bi-infinite path. -/
lemma hasBiInfinitePath_top_int :
    (⊤ : SimpleGraph ℤ).HasBiInfinitePath :=
  ⟨id, isBiInfinitePath_top_int⟩

/-- Non-tautology witness: on the nontrivial vertex type $\mathbb{Z}$, no map
$f : \mathbb{Z} \to \mathbb{Z}$ is a bi-infinite simple path in the empty graph $\bot$. -/
lemma not_isBiInfinitePath_bot_int (f : ℤ → ℤ) :
    ¬ (⊥ : SimpleGraph ℤ).IsBiInfinitePath f := by
  rw [isBiInfinitePath_iff]
  rintro ⟨_, hadj⟩
  exact hadj 0

/-- No simple graph on a finite vertex type admits a bi-infinite simple path. -/
lemma not_hasBiInfinitePath_of_finite [Finite V] (G : SimpleGraph V) :
    ¬ G.HasBiInfinitePath := by
  rintro ⟨f, hf, _⟩
  have : Finite ℤ := Finite.of_injective f hf
  exact not_finite ℤ

/-- Non-tautology witness: on the nontrivial vertex type $\mathbb{Z}$, the empty graph $\bot$ has
no bi-infinite simple path. -/
lemma not_hasBiInfinitePath_bot_int :
    ¬ (⊥ : SimpleGraph ℤ).HasBiInfinitePath :=
  fun ⟨f, hf⟩ ↦ not_isBiInfinitePath_bot_int f hf

end SimpleGraph

end BiInfinitePaths

section BiInfiniteRaySplicing

namespace SimpleGraph

variable {V : Type*} {H : SimpleGraph V}

private lemma exists_simple_path_between_sets_aux {S T : Set V} :
    ∀ (n : ℕ) {u v : V}, u ∈ S → v ∈ T → ∀ (p : H.Walk u v), p.IsPath → p.length ≤ n →
      ∃ s ∈ S, ∃ t ∈ T, ∃ q : H.Walk s t, q.IsPath ∧
        (∀ x ∈ q.support, x ≠ s → x ≠ t → x ∉ S) ∧
        (∀ x ∈ q.support, x ≠ s → x ≠ t → x ∉ T)
  | 0, u, v, hu, hv, p, _, hlen => by
    cases p with
    | nil =>
      refine ⟨u, hu, u, hv, Walk.nil, Walk.IsPath.nil, ?_, ?_⟩ <;>
        exact fun x hx hne _ ↦ False.elim (hne (Walk.mem_support_nil_iff.mp hx))
    | cons _ _ => simp at hlen
  | n + 1, u, v, hu, hv, p, hp, hlen => by
    classical
    by_cases hS : ∃ x ∈ p.support, x ≠ u ∧ x ≠ v ∧ x ∈ S
    · obtain ⟨x, hx_mem, hxu, _, hxS⟩ := hS
      let q := p.dropUntil x hx_mem
      have hspec := (p.take_spec hx_mem).symm
      have hq_path : q.IsPath := (hspec ▸ hp).of_append_right
      have htake_pos : 0 < (p.takeUntil x hx_mem).length := by
        cases htake : p.takeUntil x hx_mem with
        | nil => exact False.elim (hxu rfl)
        | cons _ _ => simp
      have hlen_eq : p.length = (p.takeUntil x hx_mem).length + q.length := by
        conv_lhs => rw [hspec]
        exact Walk.length_append _ _
      exact exists_simple_path_between_sets_aux n hxS hv q hq_path (by omega)
    · by_cases hT : ∃ y ∈ p.support, y ≠ u ∧ y ≠ v ∧ y ∈ T
      · obtain ⟨y, hy_mem, _, hyv, hyT⟩ := hT
        let q := p.takeUntil y hy_mem
        have hspec := (p.take_spec hy_mem).symm
        have hq_path : q.IsPath := (hspec ▸ hp).of_append_left
        have hdrop_pos : 0 < (p.dropUntil y hy_mem).length := by
          cases hdrop : p.dropUntil y hy_mem with
          | nil => exact False.elim (hyv rfl)
          | cons _ _ => simp
        have hlen_eq : p.length = q.length + (p.dropUntil y hy_mem).length := by
          conv_lhs => rw [hspec]
          exact Walk.length_append _ _
        exact exists_simple_path_between_sets_aux n hu hyT q hq_path (by omega)
      · exact ⟨u, hu, v, hv, p, hp,
          fun x hx hxu hxv hxS ↦ hS ⟨x, hx, hxu, hxv, hxS⟩,
          fun y hy hyu hyv hyT ↦ hT ⟨y, hy, hyu, hyv, hyT⟩⟩

private lemma exists_simple_path_between_sets {S T : Set V} {u v : V}
    (hu : u ∈ S) (hv : v ∈ T) (w : H.Walk u v) :
    ∃ s ∈ S, ∃ t ∈ T, ∃ p : H.Walk s t, p.IsPath ∧
      (∀ x ∈ p.support, x ≠ s → x ≠ t → x ∉ S) ∧
      (∀ x ∈ p.support, x ≠ s → x ≠ t → x ∉ T) := by
  classical
  exact exists_simple_path_between_sets_aux w.bypass.length hu hv w.bypass w.bypass_isPath le_rfl

/-- Splicing a finite simple path $p$ in $H$ between two ray endpoints $f(a)$ and $f(b)$ whose
internal vertices avoid both rays $\{f(k) \mid k \le a\}$ and $\{f(k) \mid k \ge b\}$ produces a
bi-infinite simple path in $H$. -/
private lemma hasBiInfinitePath_of_rays_and_bridge (f : ℤ → V) (hinj : Function.Injective f)
    {a b : ℤ} (hab : a < b)
    (hleft : ∀ k : ℤ, k < a → H.Adj (f k) (f (k + 1)))
    (hright : ∀ k : ℤ, b ≤ k → H.Adj (f k) (f (k + 1)))
    (p : H.Walk (f a) (f b)) (hp : p.IsPath)
    (hleft_disj : ∀ x ∈ p.support, x ≠ f a → x ≠ f b → ∀ k ≤ a, x ≠ f k)
    (hright_disj : ∀ x ∈ p.support, x ≠ f a → x ≠ f b → ∀ k ≥ b, x ≠ f k) :
    H.HasBiInfinitePath := by
  let L : ℕ := p.length
  let g : ℤ → V := fun n ↦
    if n < 0 then f (a + n)
    else if n ≤ (L : ℤ) then p.getVert n.toNat
    else f (b + (n - (L : ℤ)))
  have hpL : p.getVert L = f b := Walk.getVert_length p
  have hg_zero : g 0 = f a := by simp [g]
  have hg_L : g (L : ℤ) = f b := by simp [g, show ¬ (L : ℤ) < 0 by omega, hpL]
  have hnot_left : ∀ {n : ℤ}, 0 < n → n ≤ (L : ℤ) → ∀ k ≤ a, p.getVert n.toNat ≠ f k := by
    intro n hn0 hnL k hk hEq
    by_cases hn_eq : n = (L : ℤ)
    · subst hn_eq; rw [Int.toNat_natCast, hpL] at hEq; have := hinj hEq; omega
    · have hne_start : p.getVert n.toNat ≠ f a := fun h0 ↦ by
        have := (Walk.IsPath.getVert_injOn hp) (by simp; omega) (by simp)
          (h0.trans p.getVert_zero.symm)
        omega
      have hne_end : p.getVert n.toNat ≠ f b := fun hL ↦ by
        have := (Walk.IsPath.getVert_injOn hp) (by simp; omega) (by simp)
          (hL.trans (Walk.getVert_length p).symm)
        omega
      exact hleft_disj (p.getVert n.toNat) (Walk.getVert_mem_support p n.toNat)
        hne_start hne_end k hk hEq
  have hnot_right : ∀ {n : ℤ}, 0 ≤ n → n < (L : ℤ) → ∀ k ≥ b, p.getVert n.toNat ≠ f k := by
    intro n hn0 hnL k hk hEq
    by_cases hn_eq : n = 0
    · subst hn_eq; simp only [Int.toNat_zero, Walk.getVert_zero] at hEq; have := hinj hEq; omega
    · have hne_start : p.getVert n.toNat ≠ f a := fun h0 ↦ by
        have := (Walk.IsPath.getVert_injOn hp) (by simp; omega) (by simp)
          (h0.trans p.getVert_zero.symm)
        omega
      have hne_end : p.getVert n.toNat ≠ f b := fun hL ↦ by
        have := (Walk.IsPath.getVert_injOn hp) (by simp; omega) (by simp)
          (hL.trans (Walk.getVert_length p).symm)
        omega
      exact hright_disj (p.getVert n.toNat) (Walk.getVert_mem_support p n.toNat)
        hne_start hne_end k hk hEq
  refine ⟨g, fun m n hmn ↦ ?_, fun k ↦ ?_⟩
  · by_cases hm0 : m < 0
    · have hgm : g m = f (a + m) := by simp [g, hm0]
      by_cases hn0 : n < 0
      · have hgn : g n = f (a + n) := by simp [g, hn0]
        rw [hgm, hgn] at hmn; have := hinj hmn; omega
      · by_cases hnL : n ≤ (L : ℤ)
        · have hgn : g n = p.getVert n.toNat := by simp [g, hn0, hnL]
          rw [hgm, hgn] at hmn
          by_cases hn_z : n = 0
          · subst hn_z; rw [Int.toNat_zero, Walk.getVert_zero] at hmn; have := hinj hmn; omega
          · exact False.elim (hnot_left (by omega) hnL (a + m) (by omega) hmn.symm)
        · have hgn : g n = f (b + (n - (L : ℤ))) := by simp [g, hn0, hnL]
          rw [hgm, hgn] at hmn; have := hinj hmn; omega
    · by_cases hmL : m ≤ (L : ℤ)
      · have hgm : g m = p.getVert m.toNat := by simp [g, hm0, hmL]
        by_cases hn0 : n < 0
        · have hgn : g n = f (a + n) := by simp [g, hn0]
          rw [hgm, hgn] at hmn
          by_cases hm_z : m = 0
          · subst hm_z; rw [Int.toNat_zero, Walk.getVert_zero] at hmn; have := hinj hmn; omega
          · exact False.elim (hnot_left (by omega) hmL (a + n) (by omega) hmn)
        · by_cases hnL : n ≤ (L : ℤ)
          · have hgn : g n = p.getVert n.toNat := by simp [g, hn0, hnL]
            rw [hgm, hgn] at hmn
            have := (Walk.IsPath.getVert_injOn hp) (by simp; omega) (by simp; omega) hmn
            omega
          · have hgn : g n = f (b + (n - (L : ℤ))) := by simp [g, hn0, hnL]
            rw [hgm, hgn] at hmn
            by_cases hm_eq : m = (L : ℤ)
            · subst hm_eq; rw [Int.toNat_natCast, hpL] at hmn; have := hinj hmn; omega
            · exact False.elim (hnot_right (by omega) (by omega)
                (b + (n - (L : ℤ))) (by omega) hmn)
      · have hgm : g m = f (b + (m - (L : ℤ))) := by simp [g, hm0, hmL]
        by_cases hn0 : n < 0
        · have hgn : g n = f (a + n) := by simp [g, hn0]
          rw [hgm, hgn] at hmn; have := hinj hmn; omega
        · by_cases hnL : n ≤ (L : ℤ)
          · have hgn : g n = p.getVert n.toNat := by simp [g, hn0, hnL]
            rw [hgm, hgn] at hmn
            by_cases hn_eq : n = (L : ℤ)
            · subst hn_eq; rw [Int.toNat_natCast, hpL] at hmn; have := hinj hmn; omega
            · exact False.elim (hnot_right (by omega) (by omega)
                (b + (m - (L : ℤ))) (by omega) hmn.symm)
          · have hgn : g n = f (b + (n - (L : ℤ))) := by simp [g, hn0, hnL]
            rw [hgm, hgn] at hmn; have := hinj hmn; omega
  · by_cases hk_neg : k + 1 < 0
    · have h1 : g k = f (a + k) := by simp [g, show k < 0 by omega]
      have h2 : g (k + 1) = f (a + k + 1) := by
        simp [g, hk_neg, show a + (k + 1) = a + k + 1 by omega]
      rw [h1, h2]
      exact hleft (a + k) (by omega)
    · by_cases hk_m1 : k = -1
      · subst hk_m1
        have h1 : g (-1) = f (a - 1) := by simp [g, show a + -1 = a - 1 by omega]
        rw [h1, show (-1 : ℤ) + 1 = 0 by omega, hg_zero]
        simpa [sub_add_cancel] using hleft (a - 1) (by omega)
      · by_cases hk_mid : k < (L : ℤ)
        · have hk0 : 0 ≤ k := by omega
          have h1 : g k = p.getVert k.toNat := by
            simp [g, show ¬ k < 0 by omega, show k ≤ (L : ℤ) by omega]
          have h2 : g (k + 1) = p.getVert (k.toNat + 1) := by
            have htn : (k + 1).toNat = k.toNat + 1 := Int.toNat_add_nat hk0 1
            simp [g, show ¬ k + 1 < 0 by omega, show k + 1 ≤ (L : ℤ) by omega, htn]
          rw [h1, h2]
          exact Walk.adj_getVert_succ p (by omega)
        · by_cases hk_L : k = (L : ℤ)
          · subst hk_L
            have h2 : g ((L : ℤ) + 1) = f (b + 1) := by
              simp [g, show ¬ (L : ℤ) + 1 < 0 by omega, show ¬ (L : ℤ) + 1 ≤ (L : ℤ) by omega]
            rw [hg_L, h2]
            exact hright b le_rfl
          · have h1 : g k = f (b + (k - (L : ℤ))) := by
              simp [g, show ¬ k < 0 by omega, show ¬ k ≤ (L : ℤ) by omega]
            have h2 : g (k + 1) = f (b + (k - (L : ℤ)) + 1) := by
              simp [g, show ¬ k + 1 < 0 by omega, show ¬ k + 1 ≤ (L : ℤ) by omega,
                show b + (k + 1 - (L : ℤ)) = b + (k - (L : ℤ)) + 1 by omega]
            rw [h1, h2]
            exact hright (b + (k - (L : ℤ))) (by omega)

end SimpleGraph

end BiInfiniteRaySplicing

section FiniteWindowBiInfiniteSeparation

namespace SimpleGraph

variable {V : Type*} {G H H' : SimpleGraph V}

/-- **Finite-Window Separation for Bi-Infinite Paths**: suppose two simple graphs $H, H'$ on $V$
agree on all edges whose endpoints both lie outside a finite set $B \subseteq V$, that $f$ is a
bi-infinite simple path in $H'$, and that $H$ contains no bi-infinite simple path. Then there exist
indices $k_- < k_+$ in $\mathbb{Z}$ such that $f(k) \notin B$ for all $k \le k_-$, $f(k) \notin B$
for all $k \ge k_+$, and $f(k_-)$ is not reachable from $f(k_+)$ in $H$. -/
theorem exists_not_reachable_of_biInfinitePath {B : Set V} (hB : B.Finite)
    (hagree : ∀ ⦃x y : V⦄, x ∉ B → y ∉ B → (H.Adj x y ↔ H'.Adj x y))
    {f : ℤ → V} (hf : H'.IsBiInfinitePath f) (hno : ¬ H.HasBiInfinitePath) :
    ∃ kMinus kPlus : ℤ, kMinus < kPlus ∧
      (∀ k ≤ kMinus, f k ∉ B) ∧ (∀ k ≥ kPlus, f k ∉ B) ∧
      ¬ H.Reachable (f kMinus) (f kPlus) := by
  have hpre : (f ⁻¹' B).Finite := hB.preimage hf.injective.injOn
  obtain ⟨M, hM⟩ : ∃ M : ℕ, ∀ k : ℤ, f k ∈ B → k.natAbs ≤ M := by
    classical
    refine ⟨hpre.toFinset.sup Int.natAbs, fun k hk ↦ ?_⟩
    exact Finset.le_sup (f := Int.natAbs) ((hpre.mem_toFinset).mpr hk)
  let kMinus : ℤ := -((M : ℤ) + 1)
  let kPlus : ℤ := (M : ℤ) + 1
  have hlt : kMinus < kPlus := by omega
  have hout_left : ∀ k ≤ kMinus, f k ∉ B := fun k hk hmem ↦ by have := hM k hmem; omega
  have hout_right : ∀ k ≥ kPlus, f k ∉ B := fun k hk hmem ↦ by have := hM k hmem; omega
  refine ⟨kMinus, kPlus, hlt, hout_left, hout_right, fun ⟨w⟩ ↦ hno ?_⟩
  let SLeft : Set V := {x : V | ∃ k ≤ kMinus, f k = x}
  let SRight : Set V := {x : V | ∃ k ≥ kPlus, f k = x}
  obtain ⟨s, ⟨a, ha_le, rfl⟩, t, ⟨b, hb_ge, rfl⟩, p, hp, hS, hT⟩ :=
    exists_simple_path_between_sets (S := SLeft) (T := SRight)
      ⟨kMinus, le_rfl, rfl⟩ ⟨kPlus, le_rfl, rfl⟩ w
  refine hasBiInfinitePath_of_rays_and_bridge f hf.injective (by omega)
    (fun k hk ↦ (hagree (hout_left k (by omega)) (hout_left (k + 1) (by omega))).mpr
      (hf.adj_succ k))
    (fun k hk ↦ (hagree (hout_right k (by omega)) (hout_right (k + 1) (by omega))).mpr
      (hf.adj_succ k))
    p hp
    (fun x hx hxa hxb k hk hEq ↦ hS x hx hxa hxb ⟨k, hk.trans ha_le, hEq.symm⟩)
    (fun x hx hxa hxb k hk hEq ↦ hT x hx hxa hxb ⟨k, hb_ge.trans hk, hEq.symm⟩)

/-- Existential form of `SimpleGraph.exists_not_reachable_of_biInfinitePath` assuming only
`H'.HasBiInfinitePath` and `¬ H.HasBiInfinitePath`. -/
theorem exists_not_reachable_of_hasBiInfinitePath {B : Set V} (hB : B.Finite)
    (hagree : ∀ ⦃x y : V⦄, x ∉ B → y ∉ B → (H.Adj x y ↔ H'.Adj x y))
    (hH' : H'.HasBiInfinitePath) (hno : ¬ H.HasBiInfinitePath) :
    ∃ (f : ℤ → V) (kMinus kPlus : ℤ), H'.IsBiInfinitePath f ∧ kMinus < kPlus ∧
      (∀ k ≤ kMinus, f k ∉ B) ∧ (∀ k ≥ kPlus, f k ∉ B) ∧
      ¬ H.Reachable (f kMinus) (f kPlus) := by
  obtain ⟨f, hf⟩ := hH'
  obtain ⟨kMinus, kPlus, hlt, hl, hr, hnr⟩ :=
    exists_not_reachable_of_biInfinitePath hB hagree hf hno
  exact ⟨f, kMinus, kPlus, hf, hlt, hl, hr, hnr⟩

/-- Subgraph specialization of finite-window separation: if $H' \le G$ and $H$ agree on all edges
with both endpoints outside a finite set $B \subseteq V$, $H'$ has a bi-infinite path, and $H$ does
not, then there exist vertices $u, v \notin B$ that are reachable in $H'$ and in $G$, yet not
reachable in $H$. -/
theorem exists_not_reachable_of_hasBiInfinitePath_of_le (hH' : H' ≤ G)
    {B : Set V} (hB : B.Finite)
    (hagree : ∀ ⦃x y : V⦄, x ∉ B → y ∉ B → (H.Adj x y ↔ H'.Adj x y))
    (hbi : H'.HasBiInfinitePath) (hno : ¬ H.HasBiInfinitePath) :
    ∃ u v : V, u ∉ B ∧ v ∉ B ∧ H'.Reachable u v ∧ ¬ H.Reachable u v ∧ G.Reachable u v := by
  obtain ⟨f, kMinus, kPlus, hf, hlt, hl, hr, hnr⟩ :=
    exists_not_reachable_of_hasBiInfinitePath hB hagree hbi hno
  have hreach' : H'.Reachable (f kMinus) (f kPlus) := by
    let n : ℕ := (kPlus - kMinus).toNat
    have heq : kMinus + (n : ℤ) = kPlus := by omega
    let g : ℕ → V := fun m ↦ f (kMinus + (m : ℤ))
    have hg : ∀ m : ℕ, H'.Adj (g m) (g (m + 1)) := fun m ↦ by
      simpa [g, add_assoc] using hf.adj_succ (kMinus + (m : ℤ))
    have hw : H'.Walk (f kMinus) (f kPlus) :=
      (Walk.ofChain g hg 0 n).copy (by simp [g]) (by simp [g, heq])
    exact ⟨hw⟩
  exact ⟨f kMinus, f kPlus, hl kMinus le_rfl, hr kPlus le_rfl, hreach', hnr,
    hreach'.mono hH'⟩

/-- Induced-subgraph specialization of finite-window separation: if $B \subseteq V$
is finite, $A \subseteq B$, $(G.\mathrm{induce}\;(S \cup A)).\mathrm{HasBiInfinitePath}$, and
$\neg (G.\mathrm{induce}\;S).\mathrm{HasBiInfinitePath}$, then there exist vertices
$u, v \in S \setminus B$ that lie in the same connected component of $G[S \cup A]$ but in distinct
connected components of $G[S]$. -/
theorem exists_mem_not_reachable_induce_of_hasBiInfinitePath_union
    {S A B : Set V} (hB : B.Finite) (hAB : A ⊆ B)
    (hbi : (G.induce (S ∪ A)).HasBiInfinitePath)
    (hno : ¬ (G.induce S).HasBiInfinitePath) :
    ∃ (u v : V) (huS : u ∈ S) (hvS : v ∈ S),
      u ∉ B ∧ v ∉ B ∧
      (G.induce (S ∪ A)).Reachable ⟨u, Or.inl huS⟩ ⟨v, Or.inl hvS⟩ ∧
      ¬ (G.induce S).Reachable ⟨u, huS⟩ ⟨v, hvS⟩ := by
  let H : SimpleGraph V :=
    { Adj := fun x y ↦ x ∈ S ∧ y ∈ S ∧ G.Adj x y
      symm.symm := fun _ _ ⟨hx, hy, hadj⟩ ↦ ⟨hy, hx, hadj.symm⟩
      loopless.irrefl := fun _ ⟨_, _, hadj⟩ ↦ G.loopless.irrefl _ hadj }
  let H' : SimpleGraph V :=
    { Adj := fun x y ↦ x ∈ S ∪ A ∧ y ∈ S ∪ A ∧ G.Adj x y
      symm.symm := fun _ _ ⟨hx, hy, hadj⟩ ↦ ⟨hy, hx, hadj.symm⟩
      loopless.irrefl := fun _ ⟨_, _, hadj⟩ ↦ G.loopless.irrefl _ hadj }
  have hH_adj : ∀ x y : V, H.Adj x y ↔ x ∈ S ∧ y ∈ S ∧ G.Adj x y := fun _ _ ↦ Iff.rfl
  have hH'_adj : ∀ x y : V, H'.Adj x y ↔ x ∈ S ∪ A ∧ y ∈ S ∪ A ∧ G.Adj x y := fun _ _ ↦ Iff.rfl
  have hagree : ∀ ⦃x y : V⦄, x ∉ B → y ∉ B → (H.Adj x y ↔ H'.Adj x y) := by
    intro x y hxB hyB
    have hxA : x ∉ A := fun hxA ↦ hxB (hAB hxA)
    have hyA : y ∉ A := fun hyA ↦ hyB (hAB hyA)
    simp [hH_adj, hH'_adj, hxA, hyA]
  obtain ⟨f₀, hf₀⟩ := hbi
  let f : ℤ → V := fun k ↦ (f₀ k).val
  have hf : H'.IsBiInfinitePath f :=
    ⟨fun i j hij ↦ hf₀.1 (Subtype.ext hij),
     fun k ↦ (hH'_adj _ _).mpr ⟨(f₀ k).property, (f₀ (k + 1)).property, hf₀.2 k⟩⟩
  have hnoH : ¬ H.HasBiInfinitePath := by
    rintro ⟨g, hg⟩
    refine hno ⟨fun k ↦ ⟨g k, ((hH_adj _ _).mp (hg.2 k)).1⟩,
      fun i j h ↦ hg.1 (congrArg Subtype.val h), fun k ↦ ((hH_adj _ _).mp (hg.2 k)).2.2⟩
  obtain ⟨kMinus, kPlus, hlt, hl, hr, hnr⟩ :=
    exists_not_reachable_of_biInfinitePath hB hagree hf hnoH
  have huB : f kMinus ∉ B := hl kMinus le_rfl
  have hvB : f kPlus ∉ B := hr kPlus le_rfl
  have huS : f kMinus ∈ S := (f₀ kMinus).property.resolve_right fun hA ↦ huB (hAB hA)
  have hvS : f kPlus ∈ S := (f₀ kPlus).property.resolve_right fun hA ↦ hvB (hAB hA)
  have hreach_ind : (G.induce (S ∪ A)).Reachable ⟨f kMinus, Or.inl huS⟩ ⟨f kPlus, Or.inl hvS⟩ := by
    let n : ℕ := (kPlus - kMinus).toNat
    have heq : kMinus + (n : ℤ) = kPlus := by omega
    have hg : ∀ m : ℕ, (G.induce (S ∪ A)).Adj (f₀ (kMinus + (m : ℤ)))
        (f₀ (kMinus + ((m + 1 : ℕ) : ℤ))) := fun m ↦ by
      simpa [add_assoc] using hf₀.2 (kMinus + (m : ℤ))
    refine ⟨(Walk.ofChain (fun m ↦ f₀ (kMinus + (m : ℤ))) hg 0 n).copy ?_ ?_⟩
    · ext; simp [f]
    · ext; simp [f, heq]
  have hnot_reach_ind : ¬ (G.induce S).Reachable ⟨f kMinus, huS⟩ ⟨f kPlus, hvS⟩ := by
    rintro ⟨w⟩
    let φ : G.induce S →g H :=
      { toFun := Subtype.val
        map_rel' := fun {a b} hab ↦ (hH_adj a.val b.val).mpr ⟨a.property, b.property, hab⟩ }
    exact hnr ⟨w.map φ⟩
  exact ⟨f kMinus, f kPlus, huS, hvS, huB, hvB, hreach_ind, hnot_reach_ind⟩

end SimpleGraph

end FiniteWindowBiInfiniteSeparation
