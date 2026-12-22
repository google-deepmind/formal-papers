module

public import PaperLib.Combinatorics.SimpleGraph.LoopGraph.Basic
public import PaperLib.Combinatorics.SimpleGraph.LewisHomotopy

import Mathlib.Tactic.FinCases

/-!
# Fundamental Groupoid, Backtrack Reduction, Core Decomposition, and Fundamental Cycles

Develops the combinatorial homotopy theory and fundamental groupoid of undirected graphs with loops
allowed (`PaperLib.LoopGraph V`):

1. **Backtrack extensions and homotopy (`PaperLib.LoopGraph.Walk.Extends`,
   `PaperLib.LoopGraph.Walk.Homotopic`)**:
   single-backtrack insertion $x \to y \to x$ (including repeated self-loops $x \to x \to x$),
   backtrack homotopy, concatenation/reversal compatibility, functoriality, and parity invariance.
2. **Canonical reduction and confluence (`PaperLib.LoopGraph.Walk.IsReduced`,
   `PaperLib.LoopGraph.Walk.reduce`)**:
   the linear-time stack-cons reduction algorithm, idempotence, confluence
   (`PaperLib.LoopGraph.Walk.homotopic_iff_reduce_eq`), and strict length drop on non-reduced
   walks.
3. **Fundamental groupoid and vertex groups (`PaperLib.LoopGraph.ReducedWalk`,
   `PaperLib.LoopGraph.Pi1`)**:
   the fundamental groupoid $\pi(H)$ of reduced walks under reduced concatenation and reversal, the
   vertex fundamental group $\pi_1(H, u)$, and order-$2$ torsion of single self-loops.
4. **Cyclically reduced walks and loop-tolerant core decomposition
   (`PaperLib.LoopGraph.Walk.IsCyclicallyReduced`, `PaperLib.LoopGraph.Walk.IsReducedCore`,
   `PaperLib.LoopGraph.Walk.existsUnique_reducedCore_decomp`)**: unique conjugacy-stem
   factorization $p = s \Vert c \Vert s^{-1}$ into a reduced core (`|c| ≤ 1` torsion vs `|c| ≥ 2`
   cyclically reduced), together with reduced integer powers.
5. **Simple-graph bridge and fundamental cycle generation
   (`PaperLib.SimpleGraph.relFundamentalGroupMulEquivPi1`,
   `PaperLib.SimpleGraph.rootedFundamentalCycle`,
   `PaperLib.SimpleGraph.toLoopGraph_reduce_eq_prod_fundamentalCycles`)**: multiplicative
   isomorphism $\pi_1(G, \emptyset, q) \cong \pi_1(G^{\circ}, q)$, step-loop telescoping for
   arbitrary path families, and generation of $\pi_1(G^{\circ}, q)$ by co-tree fundamental cycles.

## Main definitions

- `PaperLib.LoopGraph.Walk.Extends`, `PaperLib.LoopGraph.Walk.Homotopic`,
  `PaperLib.LoopGraph.Walk.homotopicSetoid`, `PaperLib.LoopGraph.Walk.IsReduced`,
  `PaperLib.LoopGraph.Walk.reduce`: backtrack extensions, homotopy, and canonical stack reduction.
- `PaperLib.LoopGraph.ReducedWalk`, `PaperLib.LoopGraph.ReducedWalk.ofWalk`,
  `PaperLib.LoopGraph.ReducedWalk.id`, `PaperLib.LoopGraph.ReducedWalk.mul`,
  `PaperLib.LoopGraph.ReducedWalk.inv`, `PaperLib.LoopGraph.Pi1`,
  `PaperLib.LoopGraph.ReducedWalk.singleLoop`: fundamental groupoid and vertex fundamental group.
- `PaperLib.LoopGraph.Walk.IsCyclicallyReduced`, `PaperLib.LoopGraph.Walk.IsReducedCore`,
  `PaperLib.LoopGraph.Walk.pow`, `PaperLib.LoopGraph.Walk.zPow`,
  `PaperLib.LoopGraph.Walk.reducedCoreVertex`, `PaperLib.LoopGraph.Walk.reducedCoreStem`,
  `PaperLib.LoopGraph.Walk.reducedCore`: cyclically reduced walks, powers, and reduced cores.
- `PaperLib.SimpleGraph.relFundamentalGroupMulEquivPi1`,
  `PaperLib.SimpleGraph.rootedFundamentalCycle`: simple-graph fundamental-group isomorphism and
  rooted fundamental cycles.

## Main results

- `PaperLib.LoopGraph.Walk.homotopic_iff_reduce_eq`,
  `PaperLib.LoopGraph.Walk.length_mod_two_eq_of_homotopic`,
  `PaperLib.LoopGraph.Walk.isReduced_append_iff`,
  `PaperLib.LoopGraph.Walk.length_reduce_mod_two`: confluence, seam characterization, and parity
  invariance of backtrack reduction.
- `PaperLib.LoopGraph.Walk.existsUnique_reducedCore_decomp`,
  `PaperLib.LoopGraph.Walk.loop_core_mul_self_eq_one`,
  `PaperLib.LoopGraph.Walk.isReduced_conj_pow_of_two_le`: unique loop-tolerant core decomposition,
  order-$2$ torsion of length-$1$ cores, and reducedness of positive powers for length-$\ge 2$
  cores.
- `PaperLib.SimpleGraph.Walk.toLoopGraph_homotopic_stepLoops`,
  `PaperLib.SimpleGraph.toLoopGraph_reduce_eq_prod_fundamentalCycles`,
  `PaperLib.SimpleGraph.mem_closure_fundamentalCycles`: step-loop telescoping and fundamental-cycle
  generation of $\pi_1(G^{\circ}, q)$.

## References

- J. R. Stallings, *Topology of finite graphs*, Inventiones mathematicae **71** (1983), 551–565,
  doi:10.1007/bf02095993.
- J. W. Duskin, *Free groupoids, trees, and free groups*, Journal of Pure and Applied Algebra
  (1990), doi:10.1016/0022-4049(90)90136-6.
- I. Kapovich and A. Myasnikov, *Stallings Foldings and Subgroups of Free Groups*, Journal of
  Algebra **248** (2002), 608–668, doi:10.1006/jabr.2001.9033.
- J.-P. Serre, *Trees*, Springer, 1980, doi:10.1007/978-3-642-61856-7.
- J. Stillwell, *Classical Topology and Combinatorial Group Theory*, Springer, 1993,
  doi:10.1007/978-1-4612-4372-4.
* Marcin Wrochna, *Homomorphism Reconfiguration via Homotopy*, arXiv:1408.2812 (2017) (source
  licensed under CC BY 4.0).
-/

public section

namespace PaperLib

namespace LoopGraph

section WalkHomotopy

variable {V : Type*} {H : LoopGraph V}

/-- `q` is a single-backtrack extension of `p` if `q` inserts a $2$-step backtrack `x → y → x`
(including a repeated self-loop `x → x → x`) inside `p`. -/
@[expose] def Walk.Extends {u v : V} (q p : H.Walk u v) : Prop :=
  ∃ (x y : V) (p₁ : H.Walk u x) (h : H.Adj x y) (p₂ : H.Walk x v),
    p = p₁.append p₂ ∧ q = p₁.append (.cons h (.cons (H.adj_symm h) p₂))

theorem Walk.extends_def {u v : V} (q p : H.Walk u v) :
    q.Extends p ↔ ∃ (x y : V) (p₁ : H.Walk u x) (h : H.Adj x y) (p₂ : H.Walk x v),
      p = p₁.append p₂ ∧ q = p₁.append (.cons h (.cons (H.adj_symm h) p₂)) := Iff.rfl

/-- A single-backtrack extension increases walk length by `2`. -/
theorem Walk.Extends.length_eq {u v : V} {q p : H.Walk u v} (h : q.Extends p) :
    q.length = p.length + 2 := by
  obtain ⟨_, _, p₁, _, p₂, rfl, rfl⟩ := h; simp [Walk.length_append]; omega

/-- Prepending a walk preserves `Walk.Extends`. -/
theorem Walk.Extends.append_left {s u v : V} (r : H.Walk s u) {q p : H.Walk u v}
    (h : q.Extends p) : (r.append q).Extends (r.append p) := by
  obtain ⟨x, y, p₁, hadj, p₂, rfl, rfl⟩ := h
  exact ⟨x, y, r.append p₁, hadj, p₂, (Walk.append_assoc r p₁ p₂).symm,
    (Walk.append_assoc r p₁ (.cons hadj (.cons (H.adj_symm hadj) p₂))).symm⟩

/-- Appending a walk on the right preserves `Walk.Extends`. -/
theorem Walk.Extends.append_right {u v t : V} {q p : H.Walk u v} (h : q.Extends p)
    (r : H.Walk v t) : (q.append r).Extends (p.append r) := by
  obtain ⟨x, y, p₁, hadj, p₂, rfl, rfl⟩ := h
  refine ⟨x, y, p₁, hadj, p₂.append r, Walk.append_assoc p₁ p₂ r, ?_⟩
  rw [Walk.append_assoc p₁ _ r, Walk.cons_append, Walk.cons_append]

/-- Walk reversal preserves `Walk.Extends`. -/
theorem Walk.Extends.reverse {u v : V} {q p : H.Walk u v} (h : q.Extends p) :
    q.reverse.Extends p.reverse := by
  obtain ⟨x, y, p₁, hadj, p₂, rfl, rfl⟩ := h
  exact ⟨x, y, p₂.reverse, hadj, p₁.reverse, Walk.reverse_append p₁ p₂,
    by simp [Walk.concat_eq_append, Walk.append_assoc]⟩

/-- Homomorphisms preserve `Walk.Extends`. -/
theorem Walk.Extends.map {W : Type*} {K : LoopGraph W} (f : H →ₗg K) {u v : V}
    {q p : H.Walk u v} (h : q.Extends p) : (q.map f).Extends (p.map f) := by
  obtain ⟨x, y, p₁, hadj, p₂, rfl, rfl⟩ := h
  exact ⟨f x, f y, p₁.map f, f.map_adj hadj, p₂.map f, Walk.map_append f p₁ p₂, by simp⟩

/-- Combinatorial $1$-skeleton homotopy between walks in a loops-allowed graph `H`, generated by
reflexivity, symmetry, transitivity, and cancellation of $2$-step backtracks `x → y → x`. -/
inductive Walk.Homotopic {u v : V} : H.Walk u v → H.Walk u v → Prop
  | refl (w : H.Walk u v) : Walk.Homotopic w w
  | symm {w₁ w₂ : H.Walk u v} : Walk.Homotopic w₁ w₂ → Walk.Homotopic w₂ w₁
  | trans {w₁ w₂ w₃ : H.Walk u v} :
      Walk.Homotopic w₁ w₂ → Walk.Homotopic w₂ w₃ → Walk.Homotopic w₁ w₃
  | cancel_backtrack {x y : V} (p : H.Walk u x) (h : H.Adj x y) (q : H.Walk x v) :
      Walk.Homotopic (p.append (.cons h (.cons (H.adj_symm h) q))) (p.append q)

namespace Walk

theorem Homotopic.append_left {s u v : V} (r : H.Walk s u) {w₁ w₂ : H.Walk u v}
    (h : w₁.Homotopic w₂) : (r.append w₁).Homotopic (r.append w₂) := by
  induction h with
  | refl _ => exact .refl _ | symm _ ih => exact ih.symm | trans _ _ h₁ h₂ => exact h₁.trans h₂
  | cancel_backtrack p hadj q =>
    rw [← Walk.append_assoc r p, ← Walk.append_assoc r p]
    exact .cancel_backtrack (r.append p) hadj q

theorem Homotopic.append_right {u v t : V} {w₁ w₂ : H.Walk u v}
    (h : w₁.Homotopic w₂) (r : H.Walk v t) : (w₁.append r).Homotopic (w₂.append r) := by
  induction h with
  | refl _ => exact .refl _ | symm _ ih => exact ih.symm | trans _ _ h₁ h₂ => exact h₁.trans h₂
  | cancel_backtrack p hadj q =>
    rw [Walk.append_assoc, Walk.cons_append, Walk.cons_append, Walk.append_assoc]
    exact .cancel_backtrack p hadj (q.append r)

theorem Homotopic.append {u v t : V} {w₁ w₁' : H.Walk u v} {w₂ w₂' : H.Walk v t}
    (h₁ : w₁.Homotopic w₁') (h₂ : w₂.Homotopic w₂') :
    (w₁.append w₂).Homotopic (w₁'.append w₂') :=
  (h₁.append_right w₂).trans (h₂.append_left w₁')

theorem Homotopic.self_append_reverse {u v : V} (w : H.Walk u v) :
    (w.append w.reverse).Homotopic .nil := by
  induction w with
  | nil => exact .refl .nil
  | @cons u x v hadj p ih =>
    rw [Walk.reverse_cons, Walk.concat_eq_append, ← Walk.append_assoc, Walk.cons_append]
    have hwrap :
        (Walk.cons hadj (p.append p.reverse)).append (.cons (H.adj_symm hadj) .nil) =
          (Walk.cons hadj .nil).append
            ((p.append p.reverse).append (.cons (H.adj_symm hadj) .nil)) := by
      simp [Walk.cons_append]
    rw [hwrap]
    refine ((ih.append_right (.cons (H.adj_symm hadj) .nil)).append_left
      (.cons hadj .nil)).trans ?_
    simpa [Walk.cons_append] using Homotopic.cancel_backtrack (p := .nil) hadj .nil

theorem Homotopic.reverse_append_self {u v : V} (w : H.Walk u v) :
    (w.reverse.append w).Homotopic .nil := by
  simpa [Walk.reverse_reverse] using Homotopic.self_append_reverse w.reverse

theorem Homotopic.reverse {u v : V} {w₁ w₂ : H.Walk u v} (h : w₁.Homotopic w₂) :
    w₁.reverse.Homotopic w₂.reverse := by
  have h₁ : w₁.reverse.Homotopic (w₁.reverse.append (w₂.append w₂.reverse)) := by
    simpa using (Homotopic.self_append_reverse w₂).symm.append_left w₁.reverse
  have h₃ : (w₁.reverse.append (w₁.append w₂.reverse)).Homotopic w₂.reverse := by
    rw [← Walk.append_assoc]; simpa using (Homotopic.reverse_append_self w₁).append_right w₂.reverse
  exact h₁.trans (((h.symm.append_right w₂.reverse).append_left w₁.reverse).trans h₃)

theorem Homotopic.map {W : Type*} {K : LoopGraph W} (f : H →ₗg K) {u v : V}
    {w₁ w₂ : H.Walk u v} (h : w₁.Homotopic w₂) : (w₁.map f).Homotopic (w₂.map f) := by
  induction h with
  | refl _ => exact .refl _ | symm _ ih => exact ih.symm | trans _ _ h₁ h₂ => exact h₁.trans h₂
  | cancel_backtrack p hadj q =>
    simpa [Walk.map_append] using Homotopic.cancel_backtrack (p.map f) (f.map_adj hadj) (q.map f)

theorem homotopic_of_extends {u v : V} {q p : H.Walk u v} (h : q.Extends p) : q.Homotopic p := by
  obtain ⟨_, _, p₁, hadj, p₂, rfl, rfl⟩ := h; exact .cancel_backtrack p₁ hadj p₂

/-- Setoid of walks under `Walk.Homotopic`. -/
@[expose] def homotopicSetoid (H : LoopGraph V) (u v : V) : Setoid (H.Walk u v) :=
  ⟨Walk.Homotopic, .refl, .symm, .trans⟩

/-- Homotopic walks in a loops-allowed graph have equal length modulo `2`. -/
theorem length_mod_two_eq_of_homotopic {u v : V} {w₁ w₂ : H.Walk u v}
    (h : w₁.Homotopic w₂) : w₁.length % 2 = w₂.length % 2 := by
  induction h with
  | refl _ => rfl | symm _ ih => exact ih.symm | trans _ _ h₁ h₂ => exact h₁.trans h₂
  | cancel_backtrack p _ q => simp only [Walk.length_append, Walk.length_cons]; omega

theorem even_length_iff_of_homotopic {u v : V} {w₁ w₂ : H.Walk u v} (h : w₁.Homotopic w₂) :
    Even w₁.length ↔ Even w₂.length := by
  rw [Nat.even_iff, Nat.even_iff, Walk.length_mod_two_eq_of_homotopic h]

end Walk

end WalkHomotopy

section WalkReduction

variable {V : Type*} {H : LoopGraph V}

@[simp, grind =] theorem Walk.penultimate_cons_nil {u v : V} (h : H.Adj u v) :
    (Walk.cons h .nil).penultimate = u := by
  rw [← Walk.snd_reverse, Walk.reverse_cons, Walk.reverse_nil, Walk.concat_nil, Walk.snd_cons]

@[simp, grind =] theorem Walk.penultimate_cons_cons {u x y v : V} (h₁ : H.Adj u x)
    (h₂ : H.Adj x y) (p : H.Walk y v) :
    (Walk.cons h₁ (.cons h₂ p)).penultimate = (Walk.cons h₂ p).penultimate := by
  obtain ⟨z, m, hl, hm⟩ := Walk.exists_cons_eq_concat h₂ p
  rw [hm, ← Walk.concat_cons, Walk.penultimate_concat, Walk.penultimate_concat]

theorem Walk.snd_append_of_not_nil {u v w : V} {p : H.Walk u v} (hp : ¬p.Nil)
    (q : H.Walk v w) : (p.append q).snd = p.snd := by
  cases p with | nil => exact (hp trivial).elim | cons _ _ => rfl

/-- A walk in `H` is *reduced* if it admits no single-backtrack extension. -/
@[expose] def Walk.IsReduced {u v : V} (p : H.Walk u v) : Prop := ¬∃ q, p.Extends q

theorem Walk.isReduced_iff_not_extends {u v : V} (p : H.Walk u v) :
    p.IsReduced ↔ ¬∃ q, p.Extends q := Iff.rfl

@[simp] theorem Walk.isReduced_nil (u : V) : (Walk.nil : H.Walk u u).IsReduced := by
  rintro ⟨q, h⟩; have := h.length_eq; simp at this

@[simp] theorem Walk.isReduced_cons_nil {u v : V} (h : H.Adj u v) :
    (Walk.cons h .nil).IsReduced := by
  rintro ⟨q, hq⟩; have := hq.length_eq; simp at this

private def walkThd {u v : V} : H.Walk u v → V
  | .nil => u
  | .cons _ q => q.snd

private lemma walk_cons_inj {u v w : V} {h₁ h₂ : H.Adj u v} {p₁ p₂ : H.Walk v w}
    (heq : Walk.cons h₁ p₁ = Walk.cons h₂ p₂) : p₁ = p₂ := by cases heq; rfl

/-- Characterization of `Walk.IsReduced` on a two-step prefix `u → v → w`. -/
theorem Walk.isReduced_cons_cons_iff {u v w z : V} (h₁ : H.Adj u v) (h₂ : H.Adj v w)
    (p : H.Walk w z) :
    (Walk.cons h₁ (.cons h₂ p)).IsReduced ↔ u ≠ w ∧ (Walk.cons h₂ p).IsReduced := by
  constructor
  · intro hr
    refine ⟨fun heq ↦ by subst heq; exact hr ⟨p, u, v, .nil, h₁, p, rfl, rfl⟩, ?_⟩
    rintro ⟨_, x, y, p₁, hadj, p₂, rfl, hq⟩
    exact hr ⟨(Walk.cons h₁ p₁).append p₂, x, y, .cons h₁ p₁, hadj, p₂, rfl,
      by rw [Walk.cons_append, hq]⟩
  · rintro ⟨hne, hr⟩ ⟨_, x, y, p₁, hadj, p₂, rfl, hq⟩
    cases p₁ with
    | nil => exact hne (congrArg walkThd hq).symm
    | @cons _ v' _ _ p₁' =>
      have hv' : v = v' := by simpa using congrArg Walk.snd hq
      subst hv'; exact hr ⟨p₁'.append p₂, x, y, p₁', hadj, p₂, rfl, walk_cons_inj hq⟩

theorem Walk.IsReduced.of_append_left {u v w : V} {p : H.Walk u v} {q : H.Walk v w}
    (h : (p.append q).IsReduced) : p.IsReduced :=
  fun ⟨p', hp'⟩ ↦ h ⟨p'.append q, hp'.append_right q⟩

theorem Walk.IsReduced.of_append_right {u v w : V} {p : H.Walk u v} {q : H.Walk v w}
    (h : (p.append q).IsReduced) : q.IsReduced :=
  fun ⟨q', hq'⟩ ↦ h ⟨p.append q', hq'.append_left p⟩

@[simp, grind =] theorem Walk.isReduced_reverse_iff {u v : V} (p : H.Walk u v) :
    p.reverse.IsReduced ↔ p.IsReduced :=
  ⟨fun h ⟨q, hq⟩ ↦ h ⟨q.reverse, hq.reverse⟩,
    fun h ⟨q, hq⟩ ↦ h ⟨q.reverse, by simpa using hq.reverse⟩⟩

/-- Every reduced closed walk has length different from `2`. -/
theorem Walk.IsReduced.length_ne_two_closed {v : V} {p : H.Walk v v} (hp : p.IsReduced) :
    p.length ≠ 2 := by
  match p with
  | .nil => simp | .cons _ .nil => simp
  | .cons h₁ (.cons h₂ .nil) => exact (((Walk.isReduced_cons_cons_iff h₁ h₂ .nil).mp hp).1 rfl).elim
  | .cons _ (.cons _ (.cons _ _)) => simp

/-- Concatenation of two reduced walks is reduced iff their seam does not backtrack. -/
theorem Walk.isReduced_append_of_isReduced {u v w : V} :
    ∀ {p₁ : H.Walk u v} {p₂ : H.Walk v w}, p₁.IsReduced → p₂.IsReduced →
      (¬p₁.Nil → ¬p₂.Nil → p₁.penultimate ≠ p₂.snd) → (p₁.append p₂).IsReduced
  | .nil, _, _, hp₂, _ => hp₂
  | .cons h₁ .nil, .nil, _, _, _ => Walk.isReduced_cons_nil h₁
  | .cons h₁ .nil, .cons h₂ p₂', _, hp₂, hjunc => by
    rw [Walk.cons_append, Walk.nil_append]
    exact (Walk.isReduced_cons_cons_iff h₁ h₂ p₂').mpr
      ⟨by simpa using hjunc (by simp) (by simp), hp₂⟩
  | .cons h₁ (.cons h₁' p₁'), p₂, hp₁, hp₂, hjunc => by
    obtain ⟨hne, htail⟩ := (Walk.isReduced_cons_cons_iff h₁ h₁' p₁').mp hp₁
    rw [Walk.cons_append, Walk.cons_append]
    exact (Walk.isReduced_cons_cons_iff h₁ h₁' (p₁'.append p₂)).mpr
      ⟨hne, Walk.isReduced_append_of_isReduced htail hp₂
        fun _ h₂ ↦ by simpa using hjunc (by simp) h₂⟩

private lemma penultimate_ne_snd_of_append_isReduced {u v w : V} :
    ∀ {p₁ : H.Walk u v} {p₂ : H.Walk v w},
      (p₁.append p₂).IsReduced → ¬p₁.Nil → ¬p₂.Nil → p₁.penultimate ≠ p₂.snd
  | .nil, _, _, h1, _ => (h1 trivial).elim
  | _, .nil, _, _, h2 => (h2 trivial).elim
  | .cons h₁ .nil, .cons h₂ p₂', hr, _, _ => by
    simpa using ((Walk.isReduced_cons_cons_iff h₁ h₂ p₂').mp hr).1
  | .cons h₁ (.cons h₁' p₁'), .cons h₂ p₂', hr, _, _ => by
    have hr' : ((Walk.cons h₁' p₁').append (.cons h₂ p₂')).IsReduced :=
      hr.of_append_right (p := .cons h₁ .nil)
    simpa using penultimate_ne_snd_of_append_isReduced hr' (by simp) (by simp)

/-- Full seam characterization of reducedness of a walk concatenation. -/
theorem Walk.isReduced_append_iff {u v w : V} (p₁ : H.Walk u v) (p₂ : H.Walk v w) :
    (p₁.append p₂).IsReduced ↔
      p₁.IsReduced ∧ p₂.IsReduced ∧ (¬p₁.Nil → ¬p₂.Nil → p₁.penultimate ≠ p₂.snd) :=
  ⟨fun h ↦ ⟨h.of_append_left, h.of_append_right, penultimate_ne_snd_of_append_isReduced h⟩,
    fun ⟨h1, h2, hj⟩ ↦ Walk.isReduced_append_of_isReduced h1 h2 hj⟩

private noncomputable def reduceCons {u v w : V} (h : H.Adj u v) : H.Walk v w → H.Walk u w
  | .nil => .cons h .nil
  | .cons (v := u') h' r => by
    classical exact if hu : u = u' then hu ▸ r else .cons h (.cons h' r)

private lemma reduceCons_cons_eq {u v w : V} (h : H.Adj u v) (h' : H.Adj v u) (r : H.Walk u w) :
    reduceCons h (.cons h' r) = r := by classical simp [reduceCons]

private lemma reduceCons_cons_ne {u v u' w : V} (h : H.Adj u v) (h' : H.Adj v u')
    (r : H.Walk u' w) (hne : u ≠ u') : reduceCons h (.cons h' r) = .cons h (.cons h' r) := by
  classical simp [reduceCons, hne]

private lemma reduceCons_homotopic {u v w : V} (h : H.Adj u v) :
    ∀ (r : H.Walk v w), (reduceCons h r).Homotopic (.cons h r)
  | .nil => .refl _
  | .cons (v := u') _ r' => by
    by_cases hu : u = u'
    · subst hu; rw [reduceCons_cons_eq]; exact (Walk.Homotopic.cancel_backtrack .nil h r').symm
    · rw [reduceCons_cons_ne _ _ _ hu]; exact .refl _

private lemma isReduced_reduceCons {u v w : V} (h : H.Adj u v) :
    ∀ {r : H.Walk v w}, r.IsReduced → (reduceCons h r).IsReduced
  | .nil, _ => Walk.isReduced_cons_nil h
  | .cons (v := u') h' r', hr => by
    by_cases hu : u = u'
    · subst hu; rw [reduceCons_cons_eq]; exact hr.of_append_right (p := .cons h' .nil)
    · rw [reduceCons_cons_ne _ _ _ hu]; exact (Walk.isReduced_cons_cons_iff h h' r').mpr ⟨hu, hr⟩

private lemma length_reduceCons_le {u v w : V} (h : H.Adj u v) :
    ∀ (r : H.Walk v w), (reduceCons h r).length ≤ r.length + 1
  | .nil => by simp [reduceCons]
  | .cons (v := u') _ _ => by
    by_cases hu : u = u'
    · subst hu; rw [reduceCons_cons_eq]; simp; omega
    · rw [reduceCons_cons_ne _ _ _ hu]; simp

private lemma reduceCons_cancel {u y v : V} (h : H.Adj u y) :
    ∀ {r : H.Walk u v}, r.IsReduced → reduceCons h (reduceCons (H.adj_symm h) r) = r
  | .nil, _ => by rw [reduceCons, reduceCons_cons_eq]
  | .cons (v := w) h' r', hr => by
    by_cases hyw : y = w
    · subst hyw; rw [reduceCons_cons_eq]
      match r' with
      | .nil => rfl
      | .cons h'' r'' =>
        exact reduceCons_cons_ne h h'' r'' ((Walk.isReduced_cons_cons_iff h' h'' r'').mp hr).1
    · rw [reduceCons_cons_ne (H.adj_symm h) h' r' hyw, reduceCons_cons_eq]

/-- Canonical backtrack-reduced normal form of a walk `p : H.Walk u v`. -/
noncomputable def Walk.reduce {u v : V} : H.Walk u v → H.Walk u v
  | .nil => .nil
  | .cons h p => reduceCons h p.reduce

@[simp, grind =] theorem Walk.reduce_nil (u : V) : (Walk.nil : H.Walk u u).reduce = .nil := by rfl

@[simp, grind =] theorem Walk.reduce_cons_nil {u v : V} (h : H.Adj u v) :
    (Walk.cons h .nil).reduce = .cons h .nil := by rfl

theorem Walk.reduce_homotopic {u v : V} : ∀ p : H.Walk u v, p.reduce.Homotopic p
  | .nil => .refl .nil
  | .cons h p =>
    (reduceCons_homotopic h p.reduce).trans (p.reduce_homotopic.append_left (.cons h .nil))

@[simp] theorem Walk.isReduced_reduce {u v : V} : ∀ p : H.Walk u v, p.reduce.IsReduced
  | .nil => Walk.isReduced_nil _
  | .cons h p => isReduced_reduceCons h p.isReduced_reduce

theorem Walk.length_reduce_le {u v : V} : ∀ p : H.Walk u v, p.reduce.length ≤ p.length
  | .nil => le_rfl
  | .cons h p => (length_reduceCons_le h p.reduce).trans (Nat.succ_le_succ p.length_reduce_le)

theorem Walk.reduce_eq_self_of_isReduced {u v : V} :
    ∀ {p : H.Walk u v}, p.IsReduced → p.reduce = p
  | .nil, _ => rfl
  | .cons _ .nil, _ => rfl
  | .cons h (.cons h' p'), hp => by
    obtain ⟨hne, htail⟩ := (Walk.isReduced_cons_cons_iff h h' p').mp hp
    change reduceCons h (Walk.cons h' p').reduce = .cons h (.cons h' p')
    rw [Walk.reduce_eq_self_of_isReduced htail, reduceCons_cons_ne h h' p' hne]

@[simp, grind =] theorem Walk.reduce_idem {u v : V} (p : H.Walk u v) :
    p.reduce.reduce = p.reduce :=
  Walk.reduce_eq_self_of_isReduced p.isReduced_reduce

private lemma reduce_cancel_backtrack {u v x y : V} :
    ∀ (p : H.Walk u x) (h : H.Adj x y) (q : H.Walk x v),
      (p.append (.cons h (.cons (H.adj_symm h) q))).reduce = (p.append q).reduce
  | .nil, h, q => reduceCons_cancel h q.isReduced_reduce
  | .cons h' p', h, q => by
    change reduceCons h' (p'.append (.cons h (.cons (H.adj_symm h) q))).reduce =
      reduceCons h' (p'.append q).reduce
    rw [reduce_cancel_backtrack p' h q]

theorem Walk.reduce_eq_of_homotopic {u v : V} {p q : H.Walk u v} (h : p.Homotopic q) :
    p.reduce = q.reduce := by
  induction h with
  | refl _ => rfl | symm _ ih => exact ih.symm | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | cancel_backtrack p hadj q => exact reduce_cancel_backtrack p hadj q

/-- **Confluence and Normal Form Uniqueness**: two walks are homotopic iff their canonical
reductions are identical. -/
theorem Walk.homotopic_iff_reduce_eq {u v : V} {p q : H.Walk u v} :
    p.Homotopic q ↔ p.reduce = q.reduce :=
  ⟨Walk.reduce_eq_of_homotopic, fun h ↦ p.reduce_homotopic.symm.trans (h ▸ q.reduce_homotopic)⟩

theorem Walk.eq_reduce_of_isReduced_of_homotopic {u v : V} {p q : H.Walk u v}
    (hp : p.IsReduced) (h : p.Homotopic q) : p = q.reduce :=
  (Walk.reduce_eq_self_of_isReduced hp).symm.trans (Walk.reduce_eq_of_homotopic h)

theorem Walk.length_reduce_lt_of_not_isReduced {u v : V} {p : H.Walk u v} (hp : ¬p.IsReduced) :
    p.reduce.length < p.length := by
  rw [Walk.isReduced_iff_not_extends, not_not] at hp; obtain ⟨q, hq⟩ := hp
  have := congrArg Walk.length (Walk.reduce_eq_of_homotopic (Walk.homotopic_of_extends hq))
  have := hq.length_eq; have := q.length_reduce_le; omega

theorem Walk.length_reduce_mod_two {u v : V} (p : H.Walk u v) :
    p.reduce.length % 2 = p.length % 2 := Walk.length_mod_two_eq_of_homotopic p.reduce_homotopic

theorem Walk.even_length_reduce_iff {u v : V} (p : H.Walk u v) :
    Even p.reduce.length ↔ Even p.length := Walk.even_length_iff_of_homotopic p.reduce_homotopic

theorem Walk.reduce_reverse {u v : V} (p : H.Walk u v) : p.reverse.reduce = p.reduce.reverse :=
  (Walk.eq_reduce_of_isReduced_of_homotopic
    ((Walk.isReduced_reverse_iff _).mpr p.isReduced_reduce) p.reduce_homotopic.reverse).symm

theorem Walk.reduce_append_reduce {u v w : V} (p : H.Walk u v) (q : H.Walk v w) :
    (p.reduce.append q.reduce).reduce = (p.append q).reduce :=
  Walk.reduce_eq_of_homotopic (p.reduce_homotopic.append q.reduce_homotopic)

theorem Walk.reduce_append_left {u v w : V} (p : H.Walk u v) (q : H.Walk v w) :
    (p.reduce.append q).reduce = (p.append q).reduce :=
  Walk.reduce_eq_of_homotopic (p.reduce_homotopic.append_right q)

theorem Walk.reduce_append_right {u v w : V} (p : H.Walk u v) (q : H.Walk v w) :
    (p.append q.reduce).reduce = (p.append q).reduce :=
  Walk.reduce_eq_of_homotopic (q.reduce_homotopic.append_left p)

theorem Walk.reduce_map_reduce {W : Type*} {K : LoopGraph W} (f : H →ₗg K) {u v : V}
    (p : H.Walk u v) : (p.map f).reduce = (p.reduce.map f).reduce :=
  Walk.reduce_eq_of_homotopic (p.reduce_homotopic.symm.map f)

theorem Walk.reduce_cons_of_ne {u x w v : V} (h₁ : H.Adj u x) (h₂ : H.Adj x w)
    {p : H.Walk w v} (hp : (Walk.cons h₂ p).IsReduced) (hne : u ≠ w) :
    (Walk.cons h₁ (.cons h₂ p)).reduce = .cons h₁ (.cons h₂ p) :=
  Walk.reduce_eq_self_of_isReduced ((Walk.isReduced_cons_cons_iff h₁ h₂ p).mpr ⟨hne, hp⟩)

theorem Walk.reduce_cons_cancel {u y v : V} (h : H.Adj u y) (r : H.Walk u v) :
    (Walk.cons h (.cons (H.adj_symm h) r)).reduce = r.reduce :=
  reduce_cancel_backtrack .nil h r

end WalkReduction

section Groupoid

variable {V : Type*}

/-- Elements of the fundamental groupoid $\pi(H)(u, v)$: reduced walks from `u` to `v` in `H`. -/
@[expose] def ReducedWalk (H : LoopGraph V) (u v : V) : Type _ :=
  { p : H.Walk u v // p.IsReduced }

namespace ReducedWalk

/-- Construct a `ReducedWalk` from a walk together with its reducedness proof. -/
@[expose] def mk {H : LoopGraph V} {u v : V} {p : H.Walk u v} (hp : p.IsReduced) :
    ReducedWalk H u v := ⟨p, hp⟩

/-- Underlying walk of a `ReducedWalk`. -/
@[expose] def walk {H : LoopGraph V} {u v : V} (a : ReducedWalk H u v) : H.Walk u v := a.val

/-- Reducedness proof carried by a `ReducedWalk`. -/
theorem isReduced {H : LoopGraph V} {u v : V} (a : ReducedWalk H u v) : a.walk.IsReduced :=
    a.property

@[simp, grind =] theorem walk_mk {H : LoopGraph V} {u v : V} {p : H.Walk u v}
    (hp : p.IsReduced) : (mk hp).walk = p := by rfl

@[ext] theorem ext {H : LoopGraph V} {u v : V} {a b : ReducedWalk H u v}
    (h : a.walk = b.walk) : a = b := Subtype.ext h

/-- Canonical projection from arbitrary walks to $\pi(H)$ via `Walk.reduce`. -/
noncomputable def ofWalk {H : LoopGraph V} {u v : V} (p : H.Walk u v) : ReducedWalk H u v :=
  mk p.isReduced_reduce

@[simp, grind =] theorem walk_ofWalk {H : LoopGraph V} {u v : V} (p : H.Walk u v) :
    (ofWalk p).walk = p.reduce := by rfl

theorem ofWalk_eq_ofWalk_iff {H : LoopGraph V} {u v : V} {p q : H.Walk u v} :
    ofWalk p = ofWalk q ↔ p.Homotopic q := by
  rw [ReducedWalk.ext_iff, walk_ofWalk, walk_ofWalk, Walk.homotopic_iff_reduce_eq]

@[simp, grind =] theorem ofWalk_walk {H : LoopGraph V} {u v : V} (a : ReducedWalk H u v) :
    ofWalk a.walk = a := ReducedWalk.ext (Walk.reduce_eq_self_of_isReduced a.isReduced)

/-- Identity morphism in $\pi(H)(u, u)$. -/
@[expose] def id (H : LoopGraph V) (u : V) : ReducedWalk H u u := mk (Walk.isReduced_nil u)

@[simp, grind =] theorem walk_id (H : LoopGraph V) (u : V) : (id H u).walk = .nil := by rfl

/-- Reduced concatenation in the fundamental groupoid $\pi(H)$. -/
noncomputable def mul {H : LoopGraph V} {u v w : V} (a : ReducedWalk H u v)
    (b : ReducedWalk H v w) : ReducedWalk H u w := ofWalk (a.walk.append b.walk)

@[simp, grind =] theorem walk_mul {H : LoopGraph V} {u v w : V} (a : ReducedWalk H u v)
    (b : ReducedWalk H v w) : (a.mul b).walk = (a.walk.append b.walk).reduce := by rfl

/-- Morphism inversion in $\pi(H)$ via walk reversal. -/
@[expose] def inv {H : LoopGraph V} {u v : V} (a : ReducedWalk H u v) : ReducedWalk H v u :=
  mk ((Walk.isReduced_reverse_iff _).mpr a.isReduced)

@[simp, grind =] theorem walk_inv {H : LoopGraph V} {u v : V} (a : ReducedWalk H u v) :
    a.inv.walk = a.walk.reverse := by rfl

theorem ofWalk_append {H : LoopGraph V} {u v w : V} (p : H.Walk u v) (q : H.Walk v w) :
    ofWalk (p.append q) = (ofWalk p).mul (ofWalk q) :=
  ReducedWalk.ext (Walk.reduce_append_reduce p q).symm

theorem ofWalk_reverse {H : LoopGraph V} {u v : V} (p : H.Walk u v) :
    ofWalk p.reverse = (ofWalk p).inv := ReducedWalk.ext (Walk.reduce_reverse p)

theorem mul_assoc {H : LoopGraph V} {u v w z : V} (a : ReducedWalk H u v)
    (b : ReducedWalk H v w) (c : ReducedWalk H w z) : (a.mul b).mul c = a.mul (b.mul c) :=
  ReducedWalk.ext <| by
    simp only [walk_mul]; rw [Walk.reduce_append_left, Walk.reduce_append_right, Walk.append_assoc]

@[simp] theorem id_mul {H : LoopGraph V} {u v : V} (a : ReducedWalk H u v) :
    (id H u).mul a = a := ReducedWalk.ext <| by simp [Walk.reduce_eq_self_of_isReduced a.isReduced]

@[simp] theorem mul_id {H : LoopGraph V} {u v : V} (a : ReducedWalk H u v) :
    a.mul (id H v) = a := ReducedWalk.ext <| by simp [Walk.reduce_eq_self_of_isReduced a.isReduced]

@[simp] theorem inv_mul {H : LoopGraph V} {u v : V} (a : ReducedWalk H u v) :
    a.inv.mul a = id H v :=
  ReducedWalk.ext <| (Walk.eq_reduce_of_isReduced_of_homotopic (Walk.isReduced_nil v)
    (Walk.Homotopic.reverse_append_self a.walk).symm).symm

@[simp] theorem mul_inv {H : LoopGraph V} {u v : V} (a : ReducedWalk H u v) :
    a.mul a.inv = id H u :=
  ReducedWalk.ext <| (Walk.eq_reduce_of_isReduced_of_homotopic (Walk.isReduced_nil u)
    (Walk.Homotopic.self_append_reverse a.walk).symm).symm

@[simp] theorem inv_inv {H : LoopGraph V} {u v : V} (a : ReducedWalk H u v) :
    a.inv.inv = a := ReducedWalk.ext (Walk.reverse_reverse a.walk)

theorem inv_mul_rev {H : LoopGraph V} {u v w : V} (a : ReducedWalk H u v)
    (b : ReducedWalk H v w) : (a.mul b).inv = b.inv.mul a.inv :=
  ReducedWalk.ext <| by simp only [walk_inv, walk_mul, ← Walk.reduce_reverse, Walk.reverse_append]

theorem length_mul_mod_two {H : LoopGraph V} {u v w : V} (a : ReducedWalk H u v)
    (b : ReducedWalk H v w) :
    (a.mul b).walk.length % 2 = (a.walk.length + b.walk.length) % 2 := by
  simp [walk_mul, Walk.length_reduce_mod_two, Walk.length_append]

theorem even_length_mul_iff {H : LoopGraph V} {u v w : V} (a : ReducedWalk H u v)
    (b : ReducedWalk H v w) :
    Even (a.mul b).walk.length ↔ (Even a.walk.length ↔ Even b.walk.length) := by
  simp only [Nat.even_iff, length_mul_mod_two]; omega

/-- Left cancellation in $\pi(H)$: `a * x = a * y → x = y`. -/
theorem mul_left_cancel {H : LoopGraph V} {u v w : V} (a : ReducedWalk H u v)
    {x y : ReducedWalk H v w} (h : a.mul x = a.mul y) : x = y := by
  simpa [← mul_assoc] using congrArg (mul a.inv) h

/-- Right cancellation in $\pi(H)$: `x * a = y * a → x = y`. -/
theorem mul_right_cancel {H : LoopGraph V} {u v w : V} (a : ReducedWalk H v w)
    {x y : ReducedWalk H u v} (h : x.mul a = y.mul a) : x = y := by
  simpa [mul_assoc] using congrArg (fun z ↦ mul z a.inv) h

end ReducedWalk

/-- The combinatorial fundamental group $\pi_1(H, u)$ at base vertex `u` in `H : LoopGraph V`. -/
abbrev Pi1 (H : LoopGraph V) (u : V) : Type _ := ReducedWalk H u u

/-- Group instance on $\pi_1(H, u)$. -/
noncomputable instance instGroupPi1 (H : LoopGraph V) (u : V) : Group (Pi1 H u) where
  one := ReducedWalk.id H u; mul := ReducedWalk.mul; inv := ReducedWalk.inv
  mul_assoc := ReducedWalk.mul_assoc; one_mul := ReducedWalk.id_mul
  mul_one := ReducedWalk.mul_id; inv_mul_cancel := ReducedWalk.inv_mul

theorem Pi1.one_eq (H : LoopGraph V) (u : V) : (1 : Pi1 H u) = ReducedWalk.id H u := by rfl

theorem Pi1.mul_eq {H : LoopGraph V} {u : V} (a b : Pi1 H u) : a * b = a.mul b := by rfl

theorem Pi1.inv_eq {H : LoopGraph V} {u : V} (a : Pi1 H u) : a⁻¹ = a.inv := by rfl

@[simp, grind =] theorem Pi1.walk_one (H : LoopGraph V) (u : V) :
    ((1 : Pi1 H u).walk) = .nil := by rfl

@[simp, grind =] theorem Pi1.walk_mul {H : LoopGraph V} {u : V} (a b : Pi1 H u) :
    (a * b).walk = (a.walk.append b.walk).reduce := by rfl

@[simp, grind =] theorem Pi1.walk_inv {H : LoopGraph V} {u : V} (a : Pi1 H u) :
    (a⁻¹).walk = a.walk.reverse := by rfl

/-- Single-loop element `ℓ = (u → u)` in $\pi_1(H, u)$ associated to a self-loop `h : H.Adj u u`. -/
@[expose] def ReducedWalk.singleLoop {H : LoopGraph V} {u : V} (h : H.Adj u u) : Pi1 H u :=
  ReducedWalk.mk (Walk.isReduced_cons_nil h)

@[simp, grind =] theorem ReducedWalk.walk_singleLoop {H : LoopGraph V} {u : V} (h : H.Adj u u) :
    (ReducedWalk.singleLoop h).walk = .cons h .nil := by rfl

theorem ReducedWalk.singleLoop_ne_one {H : LoopGraph V} {u : V} (h : H.Adj u u) :
    ReducedWalk.singleLoop h ≠ (1 : Pi1 H u) := by
  intro heq; have := congrArg (fun x : Pi1 H u ↦ x.walk.length) heq; simp at this

@[simp] theorem ReducedWalk.singleLoop_inv {H : LoopGraph V} {u : V} (h : H.Adj u u) :
    (ReducedWalk.singleLoop h)⁻¹ = ReducedWalk.singleLoop h := ReducedWalk.ext rfl

@[simp] theorem ReducedWalk.singleLoop_mul_self {H : LoopGraph V} {u : V} (h : H.Adj u u) :
    ReducedWalk.singleLoop h * ReducedWalk.singleLoop h = (1 : Pi1 H u) := by
  simpa using mul_inv_cancel (ReducedWalk.singleLoop h)

theorem ReducedWalk.singleLoop_zpow {H : LoopGraph V} {u : V} (h : H.Adj u u) (n : ℤ) :
    (ReducedWalk.singleLoop h) ^ n = if n % 2 = 0 then 1 else ReducedWalk.singleLoop h := by
  have h2 : (ReducedWalk.singleLoop h) ^ (2 : ℤ) = 1 := by rw [zpow_two, singleLoop_mul_self]
  have hdiv : n = 2 * (n / 2) + n % 2 := by omega
  conv_lhs => rw [hdiv, zpow_add, zpow_mul, h2, one_zpow, one_mul]
  rcases Int.emod_two_eq_zero_or_one n with hm | hm <;> simp [hm]

end Groupoid

section CyclicallyReducedCore

variable {V : Type*} {H : LoopGraph V}

/-- A closed walk `p : H.Walk v v` is *cyclically reduced* if `p.append p` is reduced. -/
@[expose] def Walk.IsCyclicallyReduced {v : V} (p : H.Walk v v) : Prop :=
  p.IsReduced ∧ (p.append p).IsReduced

theorem Walk.isCyclicallyReduced_iff {v : V} (p : H.Walk v v) :
    p.IsCyclicallyReduced ↔ p.IsReduced ∧ (p.append p).IsReduced := Iff.rfl

@[simp] theorem Walk.isCyclicallyReduced_nil (v : V) :
    (Walk.nil : H.Walk v v).IsCyclicallyReduced := ⟨Walk.isReduced_nil v, Walk.isReduced_nil v⟩

/-- Cyclically reduced characterization: trivial or reduced of length `≥ 2` with
`snd ≠ penultimate`. Notice length-1 self-loops are reduced cores, not cyclically reduced. -/
theorem Walk.isCyclicallyReduced_iff_nil_or_two_le {v : V} (p : H.Walk v v) :
    p.IsCyclicallyReduced ↔
      p.IsReduced ∧ (p = .nil ∨ (2 ≤ p.length ∧ p.snd ≠ p.penultimate)) := by
  constructor
  · rintro ⟨hp, hpp⟩; refine ⟨hp, ?_⟩
    match p with
    | .nil => exact Or.inl rfl
    | .cons h .nil =>
      exfalso; exact (((Walk.isReduced_cons_cons_iff h h .nil).mp hpp).1 rfl).elim
    | .cons h₁ (.cons h₂ p') =>
      refine Or.inr ⟨by simp, ?_⟩
      exact ((Walk.isReduced_append_iff _ _).mp hpp).2.2 (by simp) (by simp) |>.symm
  · rintro ⟨hp, rfl | ⟨hlen, hne⟩⟩
    · exact Walk.isCyclicallyReduced_nil v
    · refine ⟨hp, (Walk.isReduced_append_iff p p).mpr ⟨hp, hp, fun _ _ ↦ ?_⟩⟩
      cases p with | nil => simp at hlen | cons _ _ => exact hne.symm

@[simp] theorem Walk.isCyclicallyReduced_reverse_iff {v : V} (p : H.Walk v v) :
    p.reverse.IsCyclicallyReduced ↔ p.IsCyclicallyReduced := by
  rw [Walk.isCyclicallyReduced_iff, Walk.isCyclicallyReduced_iff, Walk.isReduced_reverse_iff,
    ← Walk.reverse_append, Walk.isReduced_reverse_iff]

/-- Repeat a closed walk `p : H.Walk v v` `n` times. -/
@[expose] def Walk.pow {v : V} (p : H.Walk v v) : ℕ → H.Walk v v
  | 0 => .nil
  | n + 1 => p.append (p.pow n)

@[simp, grind =] theorem Walk.pow_zero {v : V} (p : H.Walk v v) : p.pow 0 = .nil := rfl

@[simp, grind =] theorem Walk.pow_succ {v : V} (p : H.Walk v v) (n : ℕ) :
    p.pow (n + 1) = p.append (p.pow n) := rfl

@[simp, grind =] theorem Walk.length_pow {v : V} (p : H.Walk v v) (n : ℕ) :
    (p.pow n).length = n * p.length := by
  induction n with | zero => simp | succ n ih => simp [ih, Nat.add_one_mul, Nat.add_comm]

theorem Walk.pow_add {v : V} (p : H.Walk v v) (m n : ℕ) :
    p.pow (m + n) = (p.pow m).append (p.pow n) := by
  induction m with | zero => simp | succ m ih => simp [Nat.succ_add, ih, Walk.append_assoc]

theorem Walk.reverse_pow {v : V} (p : H.Walk v v) (n : ℕ) :
    (p.pow n).reverse = p.reverse.pow n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    calc (p.pow (n + 1)).reverse = (p.pow n).reverse.append p.reverse := Walk.reverse_append _ _
      _ = (p.reverse.pow n).append (p.reverse.pow 1) := by rw [ih]; simp
      _ = p.reverse.pow (n + 1) := (Walk.pow_add p.reverse n 1).symm

theorem Walk.pow_snd_of_ne_nil {v : V} {p : H.Walk v v} (hp : p ≠ .nil) :
    ∀ {n : ℕ}, 0 < n → (p.pow n).snd = p.snd
  | 0, hn => by cases hn
  | n + 1, _ => by cases p with | nil => exact (hp rfl).elim | cons _ _ => rfl

theorem Walk.pow_penultimate_of_ne_nil {v : V} {p : H.Walk v v} (hp : p ≠ .nil) {n : ℕ}
    (hn : 0 < n) : (p.pow n).penultimate = p.penultimate := by
  rw [← Walk.snd_reverse, Walk.reverse_pow, Walk.pow_snd_of_ne_nil _ hn, Walk.snd_reverse]
  intro hrev; apply hp; simpa using congrArg Walk.reverse hrev

theorem Walk.IsCyclicallyReduced.isReduced_pow {v : V} {p : H.Walk v v}
    (hp : p.IsCyclicallyReduced) : ∀ n : ℕ, (p.pow n).IsReduced
  | 0 => Walk.isReduced_nil v
  | n + 1 => by
    have hcr := (Walk.isCyclicallyReduced_iff_nil_or_two_le p).mp hp
    rcases hcr.2 with rfl | ⟨hlen, hne⟩
    · simpa using hp.isReduced_pow n
    · refine Walk.isReduced_append_of_isReduced hcr.1 (hp.isReduced_pow n) fun _ hpow ↦ ?_
      match n with
      | 0 => simp at hpow
      | k + 1 =>
        have hnil : p ≠ .nil := by rintro rfl; simp at hlen
        rw [Walk.pow_snd_of_ne_nil hnil (Nat.succ_pos k)]; exact hne.symm

/-- Integer power of a closed walk `p : H.Walk v v`. -/
@[expose] def Walk.zPow {v : V} (p : H.Walk v v) (z : ℤ) : H.Walk v v :=
  if 0 ≤ z then p.pow z.natAbs else p.reverse.pow z.natAbs

@[simp, grind =] theorem Walk.zPow_zero {v : V} (p : H.Walk v v) : p.zPow 0 = .nil := by
  simp [Walk.zPow]

@[simp, grind =] theorem Walk.zPow_natCast {v : V} (p : H.Walk v v) (n : ℕ) :
    p.zPow n = p.pow n := by simp [Walk.zPow]

@[simp, grind =] theorem Walk.zPow_negSucc {v : V} (p : H.Walk v v) (n : ℕ) :
    p.zPow (Int.negSucc n) = p.reverse.pow (n + 1) := by simp [Walk.zPow]

@[simp, grind =] theorem Walk.length_zPow {v : V} (p : H.Walk v v) (z : ℤ) :
    (p.zPow z).length = z.natAbs * p.length := by unfold Walk.zPow; split_ifs <;> simp

theorem Walk.IsCyclicallyReduced.isReduced_zPow {v : V} {p : H.Walk v v}
    (hp : p.IsCyclicallyReduced) (z : ℤ) : (p.zPow z).IsReduced := by
  unfold Walk.zPow; split_ifs
  · exact hp.isReduced_pow _
  · exact ((Walk.isCyclicallyReduced_reverse_iff p).mpr hp).isReduced_pow _

theorem Walk.ReducedWalk.ofWalk_pow_eq_pow {v : V} {p : H.Walk v v} (hp : p.IsCyclicallyReduced)
    (n : ℕ) : (ReducedWalk.ofWalk p ^ n : Pi1 H v).walk = p.pow n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', Pi1.walk_mul, ih, ReducedWalk.walk_ofWalk,
      Walk.reduce_eq_self_of_isReduced hp.1, ← Walk.pow_succ]
    exact Walk.reduce_eq_self_of_isReduced (hp.isReduced_pow (n + 1))

theorem Walk.ReducedWalk.ofWalk_zPow_eq_zPow {v : V} {p : H.Walk v v} (hp : p.IsCyclicallyReduced)
    (z : ℤ) : (ReducedWalk.ofWalk p ^ z : Pi1 H v).walk = p.zPow z := by
  cases z with
  | ofNat n => simp [Int.ofNat_eq_natCast, Walk.ReducedWalk.ofWalk_pow_eq_pow hp n]
  | negSucc n =>
    have hinv : (ReducedWalk.ofWalk p : Pi1 H v)⁻¹ = ReducedWalk.ofWalk p.reverse :=
      (ReducedWalk.ofWalk_reverse p).symm
    rw [zpow_negSucc, ← inv_pow, hinv]
    simpa [Walk.zPow_negSucc] using
      Walk.ReducedWalk.ofWalk_pow_eq_pow ((Walk.isCyclicallyReduced_reverse_iff p).mpr hp) (n + 1)

/-- A closed walk `p : H.Walk v v` is a *reduced core* if it is reduced and either `|p| ≤ 1`
(trivial or single-loop torsion) or `p.snd ≠ p.penultimate` (cyclically reduced). -/
@[expose] def Walk.IsReducedCore {v : V} (p : H.Walk v v) : Prop :=
  p.IsReduced ∧ (p.length ≤ 1 ∨ p.snd ≠ p.penultimate)

theorem Walk.isReducedCore_iff {v : V} (p : H.Walk v v) :
    p.IsReducedCore ↔ p.IsReduced ∧ (p.length ≤ 1 ∨ p.snd ≠ p.penultimate) := Iff.rfl

@[simp] theorem Walk.isReducedCore_nil (v : V) : (Walk.nil : H.Walk v v).IsReducedCore :=
  ⟨Walk.isReduced_nil v, Or.inl (by simp)⟩

theorem Walk.IsCyclicallyReduced.isReducedCore {v : V} {p : H.Walk v v}
    (hp : p.IsCyclicallyReduced) : p.IsReducedCore := by
  rcases (Walk.isCyclicallyReduced_iff_nil_or_two_le p).mp hp with ⟨hr, rfl | ⟨_, hne⟩⟩
  · exact Walk.isReducedCore_nil v
  · exact ⟨hr, Or.inr hne⟩

theorem Walk.IsReducedCore.isCyclicallyReduced_of_two_le {v : V} {p : H.Walk v v}
    (hp : p.IsReducedCore) (hlen : 2 ≤ p.length) : p.IsCyclicallyReduced :=
  (Walk.isCyclicallyReduced_iff_nil_or_two_le p).mpr
    ⟨hp.1, Or.inr ⟨hlen, hp.2.resolve_left (by omega)⟩⟩

private lemma walk_concat_inj_right {u v w : V} {p₁ p₂ : H.Walk u v} {h₁ h₂ : H.Adj v w}
    (heq : p₁.concat h₁ = p₂.concat h₂) : p₁ = p₂ := by
  have hrev := congrArg Walk.reverse heq; rw [Walk.reverse_concat, Walk.reverse_concat] at hrev
  exact Walk.reverse_injective (walk_cons_inj hrev)

private lemma walk_cons_concat_append_eq {v y z : V} (h : H.Adj v y) (r : H.Walk y z)
    (q : H.Walk z z) :
    (Walk.cons h r).append (q.append (Walk.cons h r).reverse) =
      Walk.cons h ((r.append (q.append r.reverse)).concat (H.adj_symm h)) := by
  simp only [Walk.cons_append, Walk.reverse_cons, Walk.concat_eq_append, Walk.append_assoc]

private lemma exists_reducedCore_decomp_aux :
    ∀ n : ℕ, ∀ {x : V} (p : H.Walk x x), p.length ≤ n → p.IsReduced →
      ∃ (y : V) (s : H.Walk x y) (c : H.Walk y y),
        c.IsReducedCore ∧ p = s.append (c.append s.reverse)
  | 0, x, p, hlen, _ => match p with
    | .nil => ⟨x, .nil, .nil, Walk.isReducedCore_nil x, rfl⟩
    | .cons _ _ => by simp at hlen
  | n + 1, x, p, hlen, hp => by
    by_cases hcr : p.length ≤ 1 ∨ p.snd ≠ p.penultimate
    · exact ⟨x, .nil, p, ⟨hp, hcr⟩, by simp⟩
    · rw [not_or, not_le, not_not] at hcr
      match p with
      | .nil | .cons _ .nil => simp at hcr
      | .cons (v := u) h₁ (.cons h₁' p₁') =>
        obtain ⟨w, m, h₂, hm⟩ := Walk.exists_cons_eq_concat h₁' p₁'
        have hp_eq : Walk.cons h₁ (.cons h₁' p₁') = Walk.cons h₁ (m.concat h₂) := by rw [hm]
        have hpen : (Walk.cons h₁ (.cons h₁' p₁')).penultimate = w := by
          rw [hp_eq, ← Walk.concat_cons, Walk.penultimate_concat]
        obtain rfl : u = w := by simpa [hpen] using hcr.2
        have hm_red : m.IsReduced := by
          rw [hp_eq, Walk.concat_eq_append] at hp
          exact (hp.of_append_right (p := .cons h₁ .nil)).of_append_left
        have hm_len : m.length ≤ n := by
          have : (Walk.cons h₁ (.cons h₁' p₁')).length = m.length + 2 := by
            rw [hp_eq, Walk.length_cons, Walk.length_concat]
          omega
        obtain ⟨y, s, c, hc, hm_d⟩ := exists_reducedCore_decomp_aux n m hm_len hm_red
        exact ⟨y, .cons h₁ s, c, hc,
          by rw [walk_cons_concat_append_eq h₁ s c, ← hm_d, hp_eq]⟩

private lemma not_decomp_nil_cons {x y z : V} {c₁ : H.Walk x x} {h₂ : H.Adj x y} {s₂ : H.Walk y z}
    {c₂ : H.Walk z z} (hc₁ : c₁.IsReducedCore)
    (heq : c₁ = (Walk.cons h₂ s₂).append (c₂.append (Walk.cons h₂ s₂).reverse)) : False := by
  have hlen : 2 ≤ c₁.length := by rw [heq]; simp [Walk.length_append]; omega
  have hcr := hc₁.2.resolve_left (by omega)
  rw [heq, walk_cons_concat_append_eq, Walk.snd_cons, ← Walk.concat_cons,
    Walk.penultimate_concat] at hcr
  exact hcr rfl

private lemma reducedCore_decomp_unique_aux :
    ∀ {x y₁ y₂ : V} (s₁ : H.Walk x y₁) (s₂ : H.Walk x y₂) (c₁ : H.Walk y₁ y₁) (c₂ : H.Walk y₂ y₂),
      (s₁.append (c₁.append s₁.reverse)).IsReduced → c₁.IsReducedCore → c₂.IsReducedCore →
      s₁.append (c₁.append s₁.reverse) = s₂.append (c₂.append s₂.reverse) →
      (⟨y₁, s₁, c₁⟩ : Σ y : V, H.Walk x y × H.Walk y y) = ⟨y₂, s₂, c₂⟩
  | _, _, _, .nil, .nil, _, _, _, _, _, heq => by
    simp only [Walk.nil_append, Walk.reverse_nil, Walk.append_nil] at heq; subst heq; rfl
  | _, _, _, .nil, .cons _ _, _, _, _, hc₁, _, heq => by
    simp only [Walk.nil_append, Walk.reverse_nil, Walk.append_nil] at heq
    exact (not_decomp_nil_cons hc₁ heq).elim
  | _, _, _, .cons _ _, .nil, _, _, _, _, hc₂, heq => by
    simp only [Walk.nil_append, Walk.reverse_nil, Walk.append_nil] at heq
    exact (not_decomp_nil_cons hc₂ heq.symm).elim
  | _, _, _, .cons h₁ s₁', .cons h₂ s₂', c₁, c₂, hp, hc₁, hc₂, heq => by
    have hv := congrArg Walk.snd heq
    rw [walk_cons_concat_append_eq h₁ s₁' c₁, walk_cons_concat_append_eq h₂ s₂' c₂] at heq
    rw [Walk.cons_append, Walk.cons_append, Walk.snd_cons, Walk.snd_cons] at hv; subst hv
    have hp' : (s₁'.append (c₁.append s₁'.reverse)).IsReduced := by
      rw [walk_cons_concat_append_eq, Walk.concat_eq_append] at hp
      exact (hp.of_append_right (p := .cons h₁ .nil)).of_append_left
    cases reducedCore_decomp_unique_aux s₁' s₂' c₁ c₂ hp' hc₁ hc₂
      (walk_concat_inj_right (walk_cons_inj heq))
    rfl

/-- **Unique Core Decomposition with Loops**: every reduced closed walk `p : H.Walk x x`
factorizes uniquely as `p = s.append (c.append s.reverse)` with `c` a reduced core and `s`, `c`
both reduced. -/
theorem Walk.existsUnique_reducedCore_decomp {x : V} {p : H.Walk x x} (hp : p.IsReduced) :
    ∃! d : Σ y : V, H.Walk x y × H.Walk y y,
      d.2.2.IsReducedCore ∧ p = d.2.1.append (d.2.2.append d.2.1.reverse) := by
  obtain ⟨y, s, c, hc, hdecomp⟩ := exists_reducedCore_decomp_aux p.length p le_rfl hp
  exact ⟨⟨y, s, c⟩, ⟨hc, hdecomp⟩, fun ⟨_, s', c'⟩ ⟨hc', hdecomp'⟩ ↦
    reducedCore_decomp_unique_aux s' s c' c (hdecomp' ▸ hp) hc' hc (hdecomp'.symm.trans hdecomp)⟩

/-- Base vertex of the unique reduced core decomposition of `p`. -/
@[expose] noncomputable def Walk.reducedCoreVertex {x : V} {p : H.Walk x x} (hp : p.IsReduced) :
    V :=
  (Classical.choose (Walk.existsUnique_reducedCore_decomp hp)).1

theorem Walk.reducedCoreVertex_def {x : V} {p : H.Walk x x} (hp : p.IsReduced) :
    p.reducedCoreVertex hp = (Classical.choose (Walk.existsUnique_reducedCore_decomp hp)).1 := by
  rfl

/-- Conjugating stem `s` of the unique reduced core decomposition of `p`. -/
noncomputable def Walk.reducedCoreStem {x : V} {p : H.Walk x x} (hp : p.IsReduced) :
    H.Walk x (p.reducedCoreVertex hp) :=
  (Classical.choose (Walk.existsUnique_reducedCore_decomp hp)).2.1

theorem Walk.reducedCoreStem_def {x : V} {p : H.Walk x x} (hp : p.IsReduced) :
    p.reducedCoreStem hp = (Classical.choose (Walk.existsUnique_reducedCore_decomp hp)).2.1 := by
  rfl

/-- Core `c` of the unique reduced core decomposition of `p`. -/
noncomputable def Walk.reducedCore {x : V} {p : H.Walk x x} (hp : p.IsReduced) :
    H.Walk (p.reducedCoreVertex hp) (p.reducedCoreVertex hp) :=
  (Classical.choose (Walk.existsUnique_reducedCore_decomp hp)).2.2

theorem Walk.reducedCore_def {x : V} {p : H.Walk x x} (hp : p.IsReduced) :
    p.reducedCore hp = (Classical.choose (Walk.existsUnique_reducedCore_decomp hp)).2.2 := by
  rfl

theorem Walk.reducedCore_isReducedCore {x : V} {p : H.Walk x x} (hp : p.IsReduced) :
    (p.reducedCore hp).IsReducedCore :=
  (Classical.choose_spec (Walk.existsUnique_reducedCore_decomp hp)).1.1

theorem Walk.eq_reducedCore_decomp {x : V} {p : H.Walk x x} (hp : p.IsReduced) :
    p = (p.reducedCoreStem hp).append
      ((p.reducedCore hp).append (p.reducedCoreStem hp).reverse) :=
  (Classical.choose_spec (Walk.existsUnique_reducedCore_decomp hp)).1.2

theorem Walk.reducedCoreStem_isReduced {x : V} {p : H.Walk x x} (hp : p.IsReduced) :
    (p.reducedCoreStem hp).IsReduced := by
  have h := Walk.eq_reducedCore_decomp hp ▸ hp; exact h.of_append_left

theorem Walk.reducedCore_decomp_unique {x y : V} {p : H.Walk x x} (hp : p.IsReduced)
    {s : H.Walk x y} {c : H.Walk y y} (hc : c.IsReducedCore)
    (heq : p = s.append (c.append s.reverse)) :
    (⟨y, s, c⟩ : Σ y : V, H.Walk x y × H.Walk y y) =
      ⟨p.reducedCoreVertex hp, p.reducedCoreStem hp, p.reducedCore hp⟩ :=
  (Classical.choose_spec (Walk.existsUnique_reducedCore_decomp hp)).2 ⟨y, s, c⟩ ⟨hc, heq⟩

private lemma reduced_closed_length_one_sq {v : V} {c : H.Walk v v} (hc : c.IsReduced)
    (hlen : c.length = 1) : ReducedWalk.mk hc * ReducedWalk.mk hc = (1 : Pi1 H v) := by
  cases c with
  | nil => simp at hlen
  | @cons _ w _ h₁ c' =>
    cases c' with | nil => exact ReducedWalk.singleLoop_mul_self h₁ | cons _ _ => simp at hlen

/-- Order-2 torsion in `Pi1`: any closed reduced walk whose core has length `1` squares to `1`. -/
theorem Walk.loop_core_mul_self_eq_one {x : V} {p : H.Walk x x} (hp : p.IsReduced)
    (hlen : (p.reducedCore hp).length = 1) :
    ReducedWalk.mk hp * ReducedWalk.mk hp = (1 : Pi1 H x) := by
  let s := ReducedWalk.mk (Walk.reducedCoreStem_isReduced hp)
  let c : Pi1 H (p.reducedCoreVertex hp) := ReducedWalk.mk (Walk.reducedCore_isReducedCore hp).1
  have hde : ReducedWalk.mk hp = s.mul (c.mul s.inv) := by
    rw [← ReducedWalk.ofWalk_walk (ReducedWalk.mk hp), ReducedWalk.walk_mk]
    nth_rw 1 [Walk.eq_reducedCore_decomp hp]
    rw [ReducedWalk.ofWalk_append, ReducedWalk.ofWalk_append, ReducedWalk.ofWalk_reverse]
    have hs_eq : ReducedWalk.ofWalk (Walk.reducedCoreStem hp) = s := ReducedWalk.ofWalk_walk s
    have hc_eq : ReducedWalk.ofWalk (Walk.reducedCore hp) = c := ReducedWalk.ofWalk_walk c
    rw [hs_eq, hc_eq]
  have hcore_sq : c.mul c = ReducedWalk.id H (p.reducedCoreVertex hp) :=
    reduced_closed_length_one_sq (Walk.reducedCore_isReducedCore hp).1 hlen
  have hs' : s.inv.mul s = ReducedWalk.id H _ := ReducedWalk.inv_mul s
  calc ReducedWalk.mk hp * ReducedWalk.mk hp
    _ = (s.mul (c.mul s.inv)).mul (s.mul (c.mul s.inv)) := by rw [hde]; rfl
    _ = s.mul ((c.mul ((s.inv.mul s).mul c)).mul s.inv) := by simp only [ReducedWalk.mul_assoc]
    _ = s.mul ((c.mul c).mul s.inv) := by rw [hs', ReducedWalk.id_mul]
    _ = s.mul ((ReducedWalk.id H _).mul s.inv) := by rw [hcore_sq]
    _ = 1 := by simp; rfl

/-- When `c` has length `≥ 2` in a reduced core decomposition `s ‖ c ‖ s⁻¹`, every positive power
`s ‖ c^k ‖ s⁻¹` (`k ≥ 1`) is already reduced. -/
theorem Walk.isReduced_conj_pow_of_two_le {x y : V} {s : H.Walk x y} {c : H.Walk y y}
    (hp : (s.append (c.append s.reverse)).IsReduced) (hc : c.IsReducedCore) (hlen : 2 ≤ c.length)
    {k : ℕ} (hk : 1 ≤ k) : (s.append ((c.pow k).append s.reverse)).IsReduced := by
  have hcr := hc.isCyclicallyReduced_of_two_le hlen
  have hcne : c ≠ .nil := fun h ↦ by simp [h] at hlen
  have hcnil : ¬c.Nil := by cases c with | nil => exact (hcne rfl).elim | cons _ _ => simp
  have hcknil : ¬(c.pow k).Nil := by
    cases k with
    | zero => simp at hk
    | succ k' => cases c with | nil => exact (hcne rfl).elim | cons _ _ => simp
  have hright : ((c.pow k).append s.reverse).IsReduced := by
    refine Walk.isReduced_append_of_isReduced (hcr.isReduced_pow k)
      hp.of_append_right.of_append_right fun _ hs ↦ ?_
    rw [Walk.pow_penultimate_of_ne_nil hcne hk]
    exact ((Walk.isReduced_append_iff c s.reverse).mp hp.of_append_right).2.2 hcnil hs
  refine Walk.isReduced_append_of_isReduced hp.of_append_left hright fun hs _ ↦ ?_
  rw [Walk.snd_append_of_not_nil hcknil, Walk.pow_snd_of_ne_nil hcne hk,
    ← Walk.snd_append_of_not_nil hcnil s.reverse]
  exact ((Walk.isReduced_append_iff s (c.append s.reverse)).mp hp).2.2 hs
    (by cases c with | nil => exact (hcne rfl).elim | cons _ _ => simp)

end CyclicallyReducedCore

end LoopGraph

namespace SimpleGraph

section FundamentalCycles

variable {V : Type*}

@[simp, grind =] theorem Walk.toLoopGraph_nil_iff {G : _root_.SimpleGraph V} {u : V}
    (p : G.Walk u u) : Walk.toLoopGraph p = .nil ↔ p = .nil := by cases p <;> simp

theorem Walk.ofLoopGraph_cons {G : _root_.SimpleGraph V} {u x v : V}
    (h : (SimpleGraph.toLoopGraph G).Adj u x) (p : (SimpleGraph.toLoopGraph G).Walk x v) :
    Walk.ofLoopGraph (.cons h p) =
      .cons ((SimpleGraph.toLoopGraph_adj G _ _).mp h) (Walk.ofLoopGraph p) := by
  rw [← Walk.ofLoopGraph_toLoopGraph
      (.cons ((SimpleGraph.toLoopGraph_adj G _ _).mp h) (Walk.ofLoopGraph p)),
    Walk.toLoopGraph_cons, Walk.toLoopGraph_ofLoopGraph]

@[simp, grind =] theorem Walk.ofLoopGraph_append {G : _root_.SimpleGraph V} {u v w : V}
    (p : (SimpleGraph.toLoopGraph G).Walk u v) (q : (SimpleGraph.toLoopGraph G).Walk v w) :
    Walk.ofLoopGraph (p.append q) = (Walk.ofLoopGraph p).append (Walk.ofLoopGraph q) := by
  rw [← Walk.ofLoopGraph_toLoopGraph ((Walk.ofLoopGraph p).append (Walk.ofLoopGraph q)),
    Walk.toLoopGraph_append, Walk.toLoopGraph_ofLoopGraph, Walk.toLoopGraph_ofLoopGraph]

theorem Walk.toLoopGraph_extends_iff {G : _root_.SimpleGraph V} {u v : V} (q p : G.Walk u v) :
    (Walk.toLoopGraph q).Extends (Walk.toLoopGraph p) ↔ q.Extends p := by
  constructor
  · rintro ⟨x, y, p₁, hadj, p₂, hp, hq⟩
    refine ⟨x, y, Walk.ofLoopGraph p₁, (SimpleGraph.toLoopGraph_adj G _ _).mp hadj,
      Walk.ofLoopGraph p₂, ?_, ?_⟩
    · simpa using congrArg Walk.ofLoopGraph hp
    · simpa [Walk.ofLoopGraph_cons] using congrArg Walk.ofLoopGraph hq
  · rintro ⟨x, y, p₁, hadj, p₂, rfl, rfl⟩
    exact ⟨x, y, Walk.toLoopGraph p₁, (SimpleGraph.toLoopGraph_adj G _ _).mpr hadj,
      Walk.toLoopGraph p₂, Walk.toLoopGraph_append p₁ p₂, by simp [Walk.toLoopGraph_append]⟩

theorem Walk.toLoopGraph_isReduced_iff {G : _root_.SimpleGraph V} {u v : V} (p : G.Walk u v) :
    (Walk.toLoopGraph p).IsReduced ↔ p.IsReduced := by
  refine ⟨fun h ⟨q, hq⟩ ↦ h ⟨Walk.toLoopGraph q, (Walk.toLoopGraph_extends_iff p q).mpr hq⟩,
    fun h ⟨q, hq⟩ ↦ ?_⟩
  rw [← Walk.toLoopGraph_ofLoopGraph q, Walk.toLoopGraph_extends_iff] at hq
  exact h ⟨Walk.ofLoopGraph q, hq⟩

theorem Walk.toLoopGraph_homotopic_iff {G : _root_.SimpleGraph V} {u v : V} {p q : G.Walk u v} :
    (Walk.toLoopGraph p).Homotopic (Walk.toLoopGraph q) ↔ p.RelHomotopic (fun _ ↦ False) q := by
  constructor
  · intro h
    suffices hs : ∀ {a b : V} {x y : (SimpleGraph.toLoopGraph G).Walk a b},
        x.Homotopic y → (Walk.ofLoopGraph x).RelHomotopic (fun _ ↦ False) (Walk.ofLoopGraph y) by
      simpa using hs h
    intro a b x y hxy
    induction hxy with
    | refl _ => exact .refl _ | symm _ ih => exact ih.symm
    | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    | cancel_backtrack p hadj q =>
      rw [Walk.ofLoopGraph_append, Walk.ofLoopGraph_append, Walk.ofLoopGraph_cons,
        Walk.ofLoopGraph_cons]
      exact .cancel_backtrack _ _ _
  · intro h
    induction h with
    | refl _ => exact .refl _ | symm _ ih => exact ih.symm
    | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    | cancel_backtrack p hadj q =>
      simpa [Walk.toLoopGraph_append] using LoopGraph.Walk.Homotopic.cancel_backtrack
        (Walk.toLoopGraph p) ((SimpleGraph.toLoopGraph_adj G _ _).mpr hadj) (Walk.toLoopGraph q)
    | cell _ hc _ => exact hc.elim

theorem Walk.toLoopGraph_reduce {G : _root_.SimpleGraph V} {u v : V} (p : G.Walk u v) :
    (Walk.toLoopGraph p).reduce = Walk.toLoopGraph p.reduce :=
  (LoopGraph.Walk.eq_reduce_of_isReduced_of_homotopic
    ((Walk.toLoopGraph_isReduced_iff _).mpr p.isReduced_reduce)
    (Walk.toLoopGraph_homotopic_iff.mpr p.reduce_relHomotopic)).symm

private noncomputable def relToPi1 {G : _root_.SimpleGraph V} {q : V}
    (u : _root_.SimpleGraph.RelFundamentalGroup G (fun _ ↦ False) q) :
    LoopGraph.Pi1 (SimpleGraph.toLoopGraph G) q :=
  Quotient.liftOn u (fun w ↦ LoopGraph.ReducedWalk.ofWalk (Walk.toLoopGraph w)) fun _ _ h ↦
    LoopGraph.ReducedWalk.ofWalk_eq_ofWalk_iff.mpr (Walk.toLoopGraph_homotopic_iff.mpr h)

private lemma relToPi1_mk {G : _root_.SimpleGraph V} {q : V} (w : G.Walk q q) :
    relToPi1 (_root_.SimpleGraph.RelHomotopyClass.mk (C := fun _ ↦ False) w) =
      LoopGraph.ReducedWalk.ofWalk (Walk.toLoopGraph w) := by
  rw [relToPi1, _root_.SimpleGraph.RelHomotopyClass.mk_def]; rfl

/-- Canonical multiplicative isomorphism $\pi_1(G, \emptyset, q) \cong \pi_1(G^{\circ}, q)$. -/
noncomputable def relFundamentalGroupMulEquivPi1 (G : _root_.SimpleGraph V) (q : V) :
    _root_.SimpleGraph.RelFundamentalGroup G (fun _ ↦ False) q ≃*
      LoopGraph.Pi1 (SimpleGraph.toLoopGraph G) q where
  toFun := relToPi1
  invFun x := _root_.SimpleGraph.RelHomotopyClass.mk (Walk.ofLoopGraph x.walk)
  left_inv u := by
    induction u using Quotient.inductionOn with
    | h w =>
      rw [← _root_.SimpleGraph.RelHomotopyClass.mk_def (C := fun _ ↦ False) w, relToPi1_mk,
        _root_.SimpleGraph.RelHomotopyClass.mk_eq_mk_iff, LoopGraph.ReducedWalk.walk_ofWalk,
        Walk.toLoopGraph_reduce, Walk.ofLoopGraph_toLoopGraph]
      exact w.reduce_relHomotopic
  right_inv x := by
    dsimp only; rw [relToPi1_mk]
    apply LoopGraph.ReducedWalk.ext
    rw [LoopGraph.ReducedWalk.walk_ofWalk, Walk.toLoopGraph_ofLoopGraph]
    exact LoopGraph.Walk.reduce_eq_self_of_isReduced x.isReduced
  map_mul' a b := by
    induction a using Quotient.inductionOn with | h w₁ =>
    induction b using Quotient.inductionOn with | h w₂ =>
    dsimp only
    rw [← _root_.SimpleGraph.RelHomotopyClass.mk_def (C := fun _ ↦ False) w₁,
      ← _root_.SimpleGraph.RelHomotopyClass.mk_def w₂,
      _root_.SimpleGraph.relFundamentalGroup_mul_mk, relToPi1_mk, relToPi1_mk, relToPi1_mk,
      Walk.toLoopGraph_append, LoopGraph.ReducedWalk.ofWalk_append]; rfl

@[simp] theorem relFundamentalGroupMulEquivPi1_apply {G : _root_.SimpleGraph V} {q : V}
    (w : G.Walk q q) :
    relFundamentalGroupMulEquivPi1 G q
      (_root_.SimpleGraph.RelHomotopyClass.mk (C := fun _ ↦ False) w) =
      LoopGraph.ReducedWalk.ofWalk (Walk.toLoopGraph w) :=
  relToPi1_mk w

@[simp] theorem relFundamentalGroupMulEquivPi1_symm_apply {G : _root_.SimpleGraph V} {q : V}
    (x : LoopGraph.Pi1 (SimpleGraph.toLoopGraph G) q) :
    (relFundamentalGroupMulEquivPi1 G q).symm x =
      _root_.SimpleGraph.RelHomotopyClass.mk (Walk.ofLoopGraph x.walk) := by
  rfl

/-- Step-loop telescoping: for any vertex-to-path family `p : ∀ v, G.Walk q v` with `p q = .nil`,
every closed walk `C : G.Walk q q` is homotopic to the product of step-loops
`(p u) ‖ (u → v) ‖ (p v)⁻¹`. -/
theorem Walk.toLoopGraph_homotopic_stepLoops {G : _root_.SimpleGraph V} {q : V}
    (p : ∀ v : V, G.Walk q v) (hpq : p q = .nil) (C : G.Walk q q) :
    ∃ L : List (LoopGraph.Pi1 (SimpleGraph.toLoopGraph G) q),
      (∀ g ∈ L, ∃ (u v : V) (h : G.Adj u v),
        g = LoopGraph.ReducedWalk.ofWalk
          (Walk.toLoopGraph ((p u).append (.cons h (p v).reverse)))) ∧
      LoopGraph.ReducedWalk.ofWalk (Walk.toLoopGraph C) = L.prod := by
  suffices hwalk : ∀ {a b : V} (w : G.Walk a b),
      ∃ L : List (LoopGraph.Pi1 (SimpleGraph.toLoopGraph G) q),
        (∀ g ∈ L, ∃ (u v : V) (h : G.Adj u v),
          g = LoopGraph.ReducedWalk.ofWalk
            (Walk.toLoopGraph ((p u).append (.cons h (p v).reverse)))) ∧
        LoopGraph.ReducedWalk.ofWalk
          (Walk.toLoopGraph ((p a).append (w.append (p b).reverse))) = L.prod by
    simpa [hpq] using hwalk C
  intro a b w
  induction w with
  | nil =>
    refine ⟨[], fun _ h ↦ (List.not_mem_nil h).elim, ?_⟩
    rw [_root_.SimpleGraph.Walk.nil_append, List.prod_nil, LoopGraph.Pi1.one_eq,
      ← LoopGraph.ReducedWalk.ofWalk_walk
        (LoopGraph.ReducedWalk.id (SimpleGraph.toLoopGraph G) q),
      LoopGraph.ReducedWalk.walk_id, LoopGraph.ReducedWalk.ofWalk_eq_ofWalk_iff,
      Walk.toLoopGraph_append, Walk.toLoopGraph_reverse]
    exact LoopGraph.Walk.Homotopic.self_append_reverse _
  | @cons a x b hadj w' ih =>
    obtain ⟨L, hL, hprod⟩ := ih
    let g₀ : LoopGraph.Pi1 (SimpleGraph.toLoopGraph G) q :=
      LoopGraph.ReducedWalk.ofWalk (Walk.toLoopGraph ((p a).append (.cons hadj (p x).reverse)))
    refine ⟨g₀ :: L, fun g hg ↦ ?_, ?_⟩
    · rcases List.mem_cons.mp hg with rfl | hg'
      · exact ⟨a, x, hadj, rfl⟩
      · exact hL g hg'
    · rw [List.prod_cons, ← hprod, LoopGraph.Pi1.mul_eq, ← LoopGraph.ReducedWalk.ofWalk_append,
        LoopGraph.ReducedWalk.ofWalk_eq_ofWalk_iff]
      simp only [← Walk.toLoopGraph_append]; rw [Walk.toLoopGraph_homotopic_iff]
      have hmid :
          (((p a).append (.cons hadj (p x).reverse)).append
            ((p x).append (w'.append (p b).reverse))).RelHomotopic (fun _ ↦ False)
            ((p a).append ((_root_.SimpleGraph.Walk.cons hadj w').append (p b).reverse)) := by
        rw [← _root_.SimpleGraph.Walk.append_assoc (p a) (.cons hadj (p x).reverse),
          _root_.SimpleGraph.Walk.cons_append,
          _root_.SimpleGraph.Walk.append_assoc (p x).reverse (p x),
          ← _root_.SimpleGraph.Walk.cons_append]
        have hcan := (_root_.SimpleGraph.Walk.RelHomotopic.reverse_append_self
          (C := fun _ ↦ False) (p x)).append_right (w'.append (p b).reverse)
        have hcan' :
            (_root_.SimpleGraph.Walk.cons hadj (((p x).reverse.append (p x)).append
              (w'.append (p b).reverse))).RelHomotopic (fun _ ↦ False)
              (_root_.SimpleGraph.Walk.cons hadj (w'.append (p b).reverse)) :=
          hcan.append_left (.cons hadj .nil)
        simpa [_root_.SimpleGraph.Walk.cons_append] using hcan'.append_left (p a)
      exact hmid.symm

/-- Rooted fundamental cycle `C_e` of a co-tree edge `e ∈ (_root_.SimpleGraph.coTree G T).edgeSet`
based at `q`. -/
@[expose] noncomputable def rootedFundamentalCycle {G T : _root_.SimpleGraph V} (hTG : T ≤ G)
    (hT : T.IsTree) (q : V) (e : (_root_.SimpleGraph.coTree G T).edgeSet) : G.Walk q q :=
  have he : G.Adj e.val.out.1 e.val.out.2 := by
    apply _root_.SimpleGraph.coTree_le G T
    rw [← _root_.SimpleGraph.mem_edgeSet, Sym2.mk_fst_out_snd_out]; exact e.property
  ((hT.uniquePath q e.val.out.1).mapLe hTG).append
    (.cons he ((hT.uniquePath q e.val.out.2).mapLe hTG).reverse)

private lemma stepLoop_eq_rootedFundamentalCycle {G T : _root_.SimpleGraph V} (hTG : T ≤ G)
    (hT : T.IsTree) (q : V) (e : (_root_.SimpleGraph.coTree G T).edgeSet) :
    ∀ {a b : V} (hab : G.Adj a b), e.val.out.1 = a → e.val.out.2 = b →
      ((hT.uniquePath q a).mapLe hTG).append (.cons hab ((hT.uniquePath q b).mapLe hTG).reverse) =
        rootedFundamentalCycle hTG hT q e := by
  rintro _ _ _ rfl rfl; rfl

private lemma stepLoop_eq_rootedFundamentalCycle_rev {G T : _root_.SimpleGraph V} (hTG : T ≤ G)
    (hT : T.IsTree) (q : V) (e : (_root_.SimpleGraph.coTree G T).edgeSet) :
    ∀ {a b : V} (hab : G.Adj a b), e.val.out.1 = b → e.val.out.2 = a →
      ((hT.uniquePath q a).mapLe hTG).append (.cons hab ((hT.uniquePath q b).mapLe hTG).reverse) =
        (rootedFundamentalCycle hTG hT q e).reverse := by
  rintro _ _ _ rfl rfl
  rw [rootedFundamentalCycle, _root_.SimpleGraph.Walk.reverse_append,
    _root_.SimpleGraph.Walk.reverse_cons, _root_.SimpleGraph.Walk.reverse_reverse,
    ← _root_.SimpleGraph.Walk.append_assoc]; rfl

/-- **Fundamental Cycle Generation**: for any spanning tree `T ≤ G` of a connected simple graph
`G` and base vertex `q`, every closed walk `C : G.Walk q q` reduces to a product of fundamental
cycles `C_e` and their inverses. -/
theorem toLoopGraph_reduce_eq_prod_fundamentalCycles {G T : _root_.SimpleGraph V} (hTG : T ≤ G)
    (hT : T.IsTree) (q : V) (C : G.Walk q q) :
    ∃ L : List ((_root_.SimpleGraph.coTree G T).edgeSet × Bool),
      LoopGraph.ReducedWalk.ofWalk (Walk.toLoopGraph C) =
        (L.map fun eb ↦
          let g := LoopGraph.ReducedWalk.ofWalk
            (Walk.toLoopGraph (rootedFundamentalCycle hTG hT q eb.1))
          if eb.2 then g else g⁻¹).prod := by
  classical
  let p : ∀ v : V, G.Walk q v := fun v ↦ (hT.uniquePath q v).mapLe hTG
  have hpq : p q = .nil := by simp [p, _root_.SimpleGraph.Walk.mapLe]
  obtain ⟨L, hL, hprod⟩ := Walk.toLoopGraph_homotopic_stepLoops p hpq C
  have hgen : ∀ g ∈ L, ∃ L_g : List ((_root_.SimpleGraph.coTree G T).edgeSet × Bool),
      g = (L_g.map fun eb ↦
        let c := LoopGraph.ReducedWalk.ofWalk
          (Walk.toLoopGraph (rootedFundamentalCycle hTG hT q eb.1))
        if eb.2 then c else c⁻¹).prod := by
    intro g hg; obtain ⟨u, v, hadj, rfl⟩ := hL g hg
    by_cases hTadj : T.Adj u v
    · refine ⟨[], ?_⟩
      rw [List.map_nil, List.prod_nil, LoopGraph.Pi1.one_eq,
        ← LoopGraph.ReducedWalk.ofWalk_walk
          (LoopGraph.ReducedWalk.id (SimpleGraph.toLoopGraph G) q),
        LoopGraph.ReducedWalk.walk_id, LoopGraph.ReducedWalk.ofWalk_eq_ofWalk_iff,
        ← Walk.toLoopGraph_nil q, Walk.toLoopGraph_homotopic_iff]
      have hnil := (hT.isRelSimplyConnected_false.relHomotopic_nil
        ((hT.uniquePath q u).append (.cons hTadj (hT.uniquePath q v).reverse))).map
        (D := fun _ ↦ False) (_root_.SimpleGraph.Hom.ofLE hTG) fun _ hc ↦ hc.elim
      simpa [p, _root_.SimpleGraph.Walk.map_append, _root_.SimpleGraph.Walk.mapLe,
        _root_.SimpleGraph.Walk.reverse_mapLe] using hnil
    · let e : (_root_.SimpleGraph.coTree G T).edgeSet :=
        ⟨s(u, v), (_root_.SimpleGraph.coTree_adj G T u v).mpr ⟨hadj, hTadj⟩⟩
      rcases Sym2.eq_iff.mp (Sym2.mk_fst_out_snd_out e.val) with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · refine ⟨[(e, true)], ?_⟩
        simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, ↓reduceIte]
        exact congrArg (fun w ↦ LoopGraph.ReducedWalk.ofWalk (Walk.toLoopGraph w))
          (stepLoop_eq_rootedFundamentalCycle hTG hT q e hadj hu hv)
      · refine ⟨[(e, false)], ?_⟩
        simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
          Bool.false_eq_true, ↓reduceIte, LoopGraph.Pi1.inv_eq,
          ← LoopGraph.ReducedWalk.ofWalk_reverse, ← Walk.toLoopGraph_reverse]
        exact congrArg (fun w ↦ LoopGraph.ReducedWalk.ofWalk (Walk.toLoopGraph w))
          (stepLoop_eq_rootedFundamentalCycle_rev hTG hT q e hadj hu hv)
  suffices hM : ∃ M : List ((_root_.SimpleGraph.coTree G T).edgeSet × Bool),
      L.prod = (M.map fun eb ↦
        let c := LoopGraph.ReducedWalk.ofWalk
          (Walk.toLoopGraph (rootedFundamentalCycle hTG hT q eb.1))
        if eb.2 then c else c⁻¹).prod by
    obtain ⟨M, hM⟩ := hM; exact ⟨M, hprod.trans hM⟩
  clear hL hprod C
  induction L with
  | nil => exact ⟨[], rfl⟩
  | cons a t ih =>
    obtain ⟨La, ha⟩ := hgen a (by simp)
    obtain ⟨Lt, ht⟩ := ih (fun g hg ↦ hgen g (by simp [hg]))
    exact ⟨La ++ Lt, by rw [List.prod_cons, ha, ht, List.map_append, List.prod_append]⟩

theorem mem_closure_fundamentalCycles {G T : _root_.SimpleGraph V} (hTG : T ≤ G) (hT : T.IsTree)
    (q : V) (C : G.Walk q q) :
    LoopGraph.ReducedWalk.ofWalk (Walk.toLoopGraph C) ∈ Subgroup.closure
      (Set.range fun e : (_root_.SimpleGraph.coTree G T).edgeSet ↦
        LoopGraph.ReducedWalk.ofWalk
          (Walk.toLoopGraph (rootedFundamentalCycle hTG hT q e))) := by
  obtain ⟨L, hC⟩ := toLoopGraph_reduce_eq_prod_fundamentalCycles hTG hT q C
  rw [hC]; refine Subgroup.list_prod_mem _ fun x hx ↦ ?_
  rw [List.mem_map] at hx; obtain ⟨⟨e, b⟩, _, rfl⟩ := hx
  cases b
  · exact Subgroup.inv_mem _ (Subgroup.subset_closure ⟨e, rfl⟩)
  · exact Subgroup.subset_closure ⟨e, rfl⟩

end FundamentalCycles

end SimpleGraph

namespace LoopGraph

section Witnesses

-- Order-2 torsion and backtrack witness on `k2OneLoop`.
example :
    let h00 : k2OneLoop.Adj 0 0 := Or.inl rfl
    let h10 : k2OneLoop.Adj 1 0 := Or.inr rfl
    let ℓ : Pi1 k2OneLoop 0 := ReducedWalk.singleLoop h00
    let p : k2OneLoop.Walk 1 1 := .cons h10 (.cons h00 (.cons (k2OneLoop.adj_symm h10) .nil))
    ℓ ≠ 1 ∧ ℓ * ℓ = 1 ∧ ℓ ^ (3 : ℤ) = ℓ ∧ p.IsReduced ∧
      ∃ hp : p.IsReduced, (p.reducedCore hp).length = 1 ∧
        ReducedWalk.mk hp * ReducedWalk.mk hp = 1 := by
  intro h00 h10 ℓ p
  have hp_red : p.IsReduced :=
    (Walk.isReduced_cons_cons_iff _ _ _).mpr ⟨by decide,
      (Walk.isReduced_cons_cons_iff _ _ _).mpr ⟨by decide, Walk.isReduced_cons_nil _⟩⟩
  have hc : (Walk.cons h00 .nil).IsReducedCore := ⟨Walk.isReduced_cons_nil _, Or.inl (by simp)⟩
  have huniq := Walk.reducedCore_decomp_unique hp_red (s := .cons h10 .nil) hc rfl
  have hlen : (p.reducedCore hp_red).length = 1 :=
    (congrArg (fun d : Σ y : Fin 2, k2OneLoop.Walk 1 y × k2OneLoop.Walk y y ↦ d.2.2.length)
      huniq).symm
  refine ⟨ReducedWalk.singleLoop_ne_one _, ReducedWalk.singleLoop_mul_self _, ?_, hp_red,
    hp_red, hlen, Walk.loop_core_mul_self_eq_one hp_red hlen⟩
  dsimp only [ℓ]; rw [ReducedWalk.singleLoop_zpow]; simp

-- Nontrivial cyclically reduced core and co-tree fundamental-cycle witness on `K₃`.
example :
    let h01 : completeThree.Adj 0 1 := (SimpleGraph.toLoopGraph_adj _ _ _).mpr (by decide)
    let h12 : completeThree.Adj 1 2 := (SimpleGraph.toLoopGraph_adj _ _ _).mpr (by decide)
    let h20 : completeThree.Adj 2 0 := (SimpleGraph.toLoopGraph_adj _ _ _).mpr (by decide)
    let c : completeThree.Walk 0 0 := .cons h01 (.cons h12 (.cons h20 .nil))
    c.IsCyclicallyReduced ∧ (c.pow 3).IsReduced ∧
      _root_.SimpleGraph.pathGraph 3 ≤ (⊤ : _root_.SimpleGraph (Fin 3)) ∧
      (_root_.SimpleGraph.pathGraph 3).IsTree ∧
      ∀ C : (⊤ : _root_.SimpleGraph (Fin 3)).Walk 0 0,
        ReducedWalk.ofWalk (SimpleGraph.Walk.toLoopGraph C) ∈ Subgroup.closure
          (Set.range fun e :
              (_root_.SimpleGraph.coTree (⊤ : _root_.SimpleGraph (Fin 3))
                (_root_.SimpleGraph.pathGraph 3)).edgeSet ↦
            ReducedWalk.ofWalk (SimpleGraph.Walk.toLoopGraph (SimpleGraph.rootedFundamentalCycle
              (T := _root_.SimpleGraph.pathGraph 3) le_top
              (_root_.SimpleGraph.isTree_pathGraph_add_one 2) 0 e))) := by
  intro h01 h12 h20 c
  have hcr : c.IsCyclicallyReduced := by
    rw [Walk.isCyclicallyReduced_iff_nil_or_two_le]
    refine ⟨?_, Or.inr ⟨by simp [c], by simp [c]⟩⟩
    exact (Walk.isReduced_cons_cons_iff _ _ _).mpr ⟨by decide,
      (Walk.isReduced_cons_cons_iff _ _ _).mpr ⟨by decide, Walk.isReduced_cons_nil _⟩⟩
  exact ⟨hcr, hcr.isReduced_pow 3, le_top, _root_.SimpleGraph.isTree_pathGraph_add_one 2,
    fun C ↦ SimpleGraph.mem_closure_fundamentalCycles le_top
      (_root_.SimpleGraph.isTree_pathGraph_add_one 2) 0 C⟩

end Witnesses

end LoopGraph

end PaperLib

end
