module

public import PaperLib.Statistics.Causal.DirectedMixedGraph

/-!
# Polarized Mixed Walks, Colliders, Ancestral Unblocking, and $m$-Separation

This module develops polarized mixed steps (`Statistics.DirectedMixedGraph.Step`), mixed walks
(`Statistics.DirectedMixedGraph.Walk`), interior colliders and non-colliders, textbook walk and
path classes, Richardson's ancestral unblocking and $m$-separation (`MConnected`, `IsMSeparated`),
the ADMG walk-to-path reduction theorem, equivalence of $m$-separation on purely directed graphs
with Pearl's $d$-separation (`Digraph.IsDSeparated`), Pearl's surgical and pathwise back-door
criteria (`IsBackDoorSet`, `IsPairBackDoorSet`), and Berkson's mixed collider activation witness
on arbitrary universe-polymorphic vertex types `V : Type*`.

## Main declarations

- `Statistics.DirectedMixedGraph.Step`, `Statistics.DirectedMixedGraph.Step.hasInitHead`,
  `Statistics.DirectedMixedGraph.Step.hasTermHead`, `Statistics.DirectedMixedGraph.Step.reverse`,
  `Statistics.DirectedMixedGraph.Step.reverseEquiv`, `Statistics.DirectedMixedGraph.IsADMG.step_ne`
- `Statistics.DirectedMixedGraph.Walk`, `Statistics.DirectedMixedGraph.Walk.length`,
  `Statistics.DirectedMixedGraph.Walk.support`,
  `Statistics.DirectedMixedGraph.Walk.interiorSupport`,
  `Statistics.DirectedMixedGraph.Walk.append`, `Statistics.DirectedMixedGraph.Walk.reverse`,
  `Statistics.DirectedMixedGraph.Walk.IsSubwalk`
- `Statistics.DirectedMixedGraph.Walk.hasInitHead`,
  `Statistics.DirectedMixedGraph.Walk.hasTermHead`,
  `Statistics.DirectedMixedGraph.Walk.colliders`, `Statistics.DirectedMixedGraph.Walk.nonColliders`
- `Statistics.DirectedMixedGraph.Walk.IsPath`, `Statistics.DirectedMixedGraph.Walk.IsDirected`,
  `Statistics.DirectedMixedGraph.Walk.IsReverseDirected`,
  `Statistics.DirectedMixedGraph.Walk.IsBidirected`,
  `Statistics.DirectedMixedGraph.Walk.IsColliderFree`, `Statistics.DirectedMixedGraph.Walk.IsArc`
- `Statistics.DirectedMixedGraph.Walk.IsAncestrallyUnblocked`,
  `Statistics.DirectedMixedGraph.Walk.IsActive`, `Statistics.DirectedMixedGraph.MConnected`,
  `Statistics.DirectedMixedGraph.IsMSeparated`,
  `Statistics.DirectedMixedGraph.IsADMG.exists_isPath_isAncestrallyUnblocked`,
  `Statistics.DirectedMixedGraph.IsADMG.isMSeparated_iff_not_mConnected`,
  `Statistics.DirectedMixedGraph.isMSeparated_pureDirected_iff`
- `Statistics.DirectedMixedGraph.IsBackDoorSet`,
  `Statistics.DirectedMixedGraph.IsPairBackDoorSet`,
  `Statistics.DirectedMixedGraph.IsADMG.isPairBackDoorSet_iff_isBackDoorSet`,
  `Statistics.DirectedMixedGraph.berksonColliderADMGFinThree`

## References

* F. Richard Guo, Qingyuan Zhao, *Confounder selection via iterative graph expansion*,
  arXiv:2309.06053 (2023) (source licensed under CC BY 4.0).
-/

public section

open Function Relation

namespace Statistics
namespace DirectedMixedGraph

section Step
variable {V : Type*}

/-- A polarized mixed step between `u` and `v` in a directed mixed graph `G`: either a forward
directed step $u \to_G v$ (`fwd`), a backward directed step $u \leftarrow_G v$ (`bwd`), or a
bidirected confounding step $u \leftrightarrow_G v$ (`bidir`). -/
inductive Step (G : DirectedMixedGraph V) : V → V → Type _
  | /-- A forward directed step $u \to_G v$ (`G.directed.Adj u v`). -/
    fwd {u v : V} (h : G.directed.Adj u v) : Step G u v
  | /-- A backward directed step $u \leftarrow_G v$ (`G.directed.Adj v u`). -/
    bwd {u v : V} (h : G.directed.Adj v u) : Step G u v
  | /-- A bidirected confounding step $u \leftrightarrow_G v$ (`G.bidirected.Adj u v`). -/
    bidir {u v : V} (h : G.bidirected.Adj u v) : Step G u v

namespace Step
variable {G : DirectedMixedGraph V}

/-- Whether `s : G.Step u v` carries an arrowhead into its initial vertex `u` (`bwd` or `bidir`). -/
def hasInitHead {u v : V} : G.Step u v → Bool | fwd _ => false | bwd _ => true | bidir _ => true
@[simp, grind =] theorem hasInitHead_fwd {u v : V} (h : G.directed.Adj u v) :
    (fwd h : G.Step u v).hasInitHead = false := by rfl
@[simp, grind =] theorem hasInitHead_bwd {u v : V} (h : G.directed.Adj v u) :
    (bwd h : G.Step u v).hasInitHead = true := by rfl
@[simp, grind =] theorem hasInitHead_bidir {u v : V} (h : G.bidirected.Adj u v) :
    (bidir h : G.Step u v).hasInitHead = true := by rfl

/-- Whether `s : G.Step u v` carries an arrowhead into its terminal vertex `v` (`fwd` or `bidir`).
-/
def hasTermHead {u v : V} : G.Step u v → Bool | fwd _ => true | bwd _ => false | bidir _ => true
@[simp, grind =] theorem hasTermHead_fwd {u v : V} (h : G.directed.Adj u v) :
    (fwd h : G.Step u v).hasTermHead = true := by rfl
@[simp, grind =] theorem hasTermHead_bwd {u v : V} (h : G.directed.Adj v u) :
    (bwd h : G.Step u v).hasTermHead = false := by rfl
@[simp, grind =] theorem hasTermHead_bidir {u v : V} (h : G.bidirected.Adj u v) :
    (bidir h : G.Step u v).hasTermHead = true := by rfl

/-- Every mixed step carries an arrowhead at least at one of its two endpoints. -/
theorem hasInitHead_or_hasTermHead {u v : V} (s : G.Step u v) :
    s.hasInitHead = true ∨ s.hasTermHead = true := by cases s <;> simp
@[simp] theorem hasInitHead_or_hasTermHead_bool {u v : V} (s : G.Step u v) :
    (s.hasInitHead || s.hasTermHead) = true := by cases s <;> rfl

/-- Predicate asserting that `s : G.Step u v` is a forward directed step `fwd`. -/
def IsFwd {u v : V} : G.Step u v → Prop | fwd _ => True | bwd _ => False | bidir _ => False
@[simp] theorem isFwd_fwd {u v : V} (h : G.directed.Adj u v) :
    (fwd h : G.Step u v).IsFwd := by trivial
@[simp] theorem not_isFwd_bwd {u v : V} (h : G.directed.Adj v u) :
    ¬ (bwd h : G.Step u v).IsFwd := by rintro ⟨⟩
@[simp] theorem not_isFwd_bidir {u v : V} (h : G.bidirected.Adj u v) :
    ¬ (bidir h : G.Step u v).IsFwd := by rintro ⟨⟩

/-- Predicate asserting that `s : G.Step u v` is a backward directed step `bwd`. -/
def IsBwd {u v : V} : G.Step u v → Prop | fwd _ => False | bwd _ => True | bidir _ => False
@[simp] theorem not_isBwd_fwd {u v : V} (h : G.directed.Adj u v) :
    ¬ (fwd h : G.Step u v).IsBwd := by rintro ⟨⟩
@[simp] theorem isBwd_bwd {u v : V} (h : G.directed.Adj v u) :
    (bwd h : G.Step u v).IsBwd := by trivial
@[simp] theorem not_isBwd_bidir {u v : V} (h : G.bidirected.Adj u v) :
    ¬ (bidir h : G.Step u v).IsBwd := by rintro ⟨⟩

/-- Predicate asserting that `s : G.Step u v` is a bidirected step `bidir`. -/
def IsBidir {u v : V} : G.Step u v → Prop | fwd _ => False | bwd _ => False | bidir _ => True
@[simp] theorem not_isBidir_fwd {u v : V} (h : G.directed.Adj u v) :
    ¬ (fwd h : G.Step u v).IsBidir := by rintro ⟨⟩
@[simp] theorem not_isBidir_bwd {u v : V} (h : G.directed.Adj v u) :
    ¬ (bwd h : G.Step u v).IsBidir := by rintro ⟨⟩
@[simp] theorem isBidir_bidir {u v : V} (h : G.bidirected.Adj u v) :
    (bidir h : G.Step u v).IsBidir := by trivial

theorem hasInitHead_eq_false_iff {u v : V} {s : G.Step u v} : s.hasInitHead = false ↔ s.IsFwd := by
  cases s <;> simp
theorem hasTermHead_eq_false_iff {u v : V} {s : G.Step u v} : s.hasTermHead = false ↔ s.IsBwd := by
  cases s <;> simp
theorem isBidir_iff_hasInitHead_and_hasTermHead {u v : V} {s : G.Step u v} :
    s.IsBidir ↔ s.hasInitHead = true ∧ s.hasTermHead = true := by cases s <;> simp

theorem IsFwd.adj {u v : V} {s : G.Step u v} (hs : s.IsFwd) : G.directed.Adj u v := by
  cases s <;> [assumption; exact hs.elim; exact hs.elim]
theorem IsFwd.hasInitHead {u v : V} {s : G.Step u v} (hs : s.IsFwd) : s.hasInitHead = false :=
  hasInitHead_eq_false_iff.mpr hs
theorem IsFwd.hasTermHead {u v : V} {s : G.Step u v} (hs : s.IsFwd) : s.hasTermHead = true := by
  cases s <;> [rfl; exact hs.elim; exact hs.elim]
theorem IsBwd.adj {u v : V} {s : G.Step u v} (hs : s.IsBwd) : G.directed.Adj v u := by
  cases s <;> [exact hs.elim; assumption; exact hs.elim]
theorem IsBwd.hasInitHead {u v : V} {s : G.Step u v} (hs : s.IsBwd) : s.hasInitHead = true := by
  cases s <;> [exact hs.elim; rfl; exact hs.elim]
theorem IsBwd.hasTermHead {u v : V} {s : G.Step u v} (hs : s.IsBwd) : s.hasTermHead = false :=
  hasTermHead_eq_false_iff.mpr hs
theorem IsBidir.adj {u v : V} {s : G.Step u v} (hs : s.IsBidir) : G.bidirected.Adj u v := by
  cases s <;> [exact hs.elim; exact hs.elim; assumption]
theorem IsBidir.ne {u v : V} {s : G.Step u v} (hs : s.IsBidir) : u ≠ v := hs.adj.ne

/-- Involutive step reversal between `G.Step u v` and `G.Step v u`. -/
def reverse {u v : V} : G.Step u v → G.Step v u
  | fwd h => bwd h | bwd h => fwd h | bidir h => bidir h.symm
@[simp, grind =] theorem reverse_fwd {u v : V} (h : G.directed.Adj u v) :
    (fwd h : G.Step u v).reverse = bwd h := by rfl
@[simp, grind =] theorem reverse_bwd {u v : V} (h : G.directed.Adj v u) :
    (bwd h : G.Step u v).reverse = fwd h := by rfl
@[simp, grind =] theorem reverse_bidir {u v : V} (h : G.bidirected.Adj u v) :
    (bidir h : G.Step u v).reverse = bidir h.symm := by rfl
@[simp, grind =] theorem reverse_reverse {u v : V} (s : G.Step u v) : s.reverse.reverse = s := by
  cases s <;> rfl
@[simp] theorem hasInitHead_reverse {u v : V} (s : G.Step u v) :
    s.reverse.hasInitHead = s.hasTermHead := by cases s <;> rfl
@[simp] theorem hasTermHead_reverse {u v : V} (s : G.Step u v) :
    s.reverse.hasTermHead = s.hasInitHead := by cases s <;> rfl
@[simp] theorem isFwd_reverse {u v : V} {s : G.Step u v} : s.reverse.IsFwd ↔ s.IsBwd := by
  cases s <;> simp
@[simp] theorem isBwd_reverse {u v : V} {s : G.Step u v} : s.reverse.IsBwd ↔ s.IsFwd := by
  cases s <;> simp
@[simp] theorem isBidir_reverse {u v : V} {s : G.Step u v} : s.reverse.IsBidir ↔ s.IsBidir := by
  cases s <;> simp

/-- Reversal gives a canonical bijection between `G.Step u v` and `G.Step v u`. -/
def reverseEquiv (G : DirectedMixedGraph V) (u v : V) : G.Step u v ≃ G.Step v u where
  toFun := reverse; invFun := reverse; left_inv := reverse_reverse; right_inv := reverse_reverse
@[simp] theorem reverseEquiv_apply (G : DirectedMixedGraph V) (u v : V) (s : G.Step u v) :
    reverseEquiv G u v s = s.reverse := by rfl
@[simp] theorem reverseEquiv_symm_apply (G : DirectedMixedGraph V) (u v : V) (s : G.Step v u) :
    (reverseEquiv G u v).symm s = s.reverse := by rfl

/-- Pushforward of a mixed step along spanning mixed subgraph inclusion `G₁ ≤ G₂`. -/
def mono {G₁ G₂ : DirectedMixedGraph V} (hle : G₁ ≤ G₂) {u v : V} : G₁.Step u v → G₂.Step u v
  | fwd h => fwd (directed_mono hle h) | bwd h => bwd (directed_mono hle h)
  | bidir h => bidir (bidirected_mono hle h)
@[simp] theorem hasInitHead_mono {G₁ G₂ : DirectedMixedGraph V} (hle : G₁ ≤ G₂) {u v : V}
    (s : G₁.Step u v) : (s.mono hle).hasInitHead = s.hasInitHead := by cases s <;> rfl
@[simp] theorem hasTermHead_mono {G₁ G₂ : DirectedMixedGraph V} (hle : G₁ ≤ G₂) {u v : V}
    (s : G₁.Step u v) : (s.mono hle).hasTermHead = s.hasTermHead := by cases s <;> rfl

/-- Embedding a mixed step in an induced mixed subgraph `G.induce S` into `G`. -/
def ofInduce {S : Set V} {u v : S} : (G.induce S).Step u v → G.Step u.val v.val
  | fwd h => fwd (Digraph.induce_adj.mp (G.induce_directed S ▸ h))
  | bwd h => bwd (Digraph.induce_adj.mp (G.induce_directed S ▸ h))
  | bidir h => bidir (SimpleGraph.induce_adj.mp (G.induce_bidirected S ▸ h))
@[simp] theorem hasInitHead_ofInduce {S : Set V} {u v : S} (s : (G.induce S).Step u v) :
    s.ofInduce.hasInitHead = s.hasInitHead := by cases s <;> rfl
@[simp] theorem hasTermHead_ofInduce {S : Set V} {u v : S} (s : (G.induce S).Step u v) :
    s.ofInduce.hasTermHead = s.hasTermHead := by cases s <;> rfl

/-- Restricting a mixed step in `G` whose endpoints lie in `S` to `G.induce S`. -/
def toInduce {S : Set V} {u v : V} (hu : u ∈ S) (hv : v ∈ S) :
    G.Step u v → (G.induce S).Step ⟨u, hu⟩ ⟨v, hv⟩
  | fwd h => fwd ((G.induce_directed S).symm ▸ Digraph.induce_adj.mpr h)
  | bwd h => bwd ((G.induce_directed S).symm ▸ Digraph.induce_adj.mpr h)
  | bidir h => bidir ((G.induce_bidirected S).symm ▸ SimpleGraph.induce_adj.mpr h)
@[simp] theorem hasInitHead_toInduce {S : Set V} {u v : V} (hu : u ∈ S) (hv : v ∈ S)
    (s : G.Step u v) : (s.toInduce hu hv).hasInitHead = s.hasInitHead := by cases s <;> rfl
@[simp] theorem hasTermHead_toInduce {S : Set V} {u v : V} (hu : u ∈ S) (hv : v ∈ S)
    (s : G.Step u v) : (s.toInduce hu hv).hasTermHead = s.hasTermHead := by cases s <;> rfl
@[simp] theorem ofInduce_toInduce {S : Set V} {u v : V} (hu : u ∈ S) (hv : v ∈ S)
    (s : G.Step u v) : (s.toInduce hu hv).ofInduce = s := by cases s <;> rfl

end Step

/-- Every mixed step in an ADMG connects distinct vertices. -/
theorem IsADMG.step_ne {G : DirectedMixedGraph V} (hG : G.IsADMG) {u v : V} (s : G.Step u v) :
    u ≠ v := by
  cases s with
  | fwd h => exact fun heq ↦ hG.notMem_children_self u (mem_children_iff.mpr (heq ▸ h))
  | bwd h => exact fun heq ↦ hG.notMem_parents_self u (mem_parents_iff.mpr (heq ▸ h))
  | bidir h => exact h.ne

end Step

section Walk
variable {V : Type*}

/-- A polarized mixed walk from `u` to `v` in `G`, recording both visited vertices and the chosen
step orientation (`fwd`, `bwd`, or `bidir`) of each transition. -/
inductive Walk (G : DirectedMixedGraph V) : V → V → Type _
  | /-- The zero-step walk at `u`. -/ nil {u : V} : Walk G u u
  | /-- Prepend a mixed step `s : G.Step u v` to a walk from `v` to `w`. -/
    cons {u v w : V} (s : G.Step u v) (p : Walk G v w) : Walk G u w

namespace Walk
variable {G : DirectedMixedGraph V}

/-- The length-`1` walk consisting of a single mixed step `s : G.Step u v`. -/
abbrev single {u v : V} (s : G.Step u v) : G.Walk u v := cons s nil

/-- The number of steps in a mixed walk. -/
def length : ∀ {u v : V}, G.Walk u v → ℕ | _, _, nil => 0 | _, _, cons _ p => p.length + 1
@[simp, grind =] theorem length_nil {u : V} : (nil : G.Walk u u).length = 0 := by rfl
@[simp, grind =] theorem length_cons {u v w : V} (s : G.Step u v) (p : G.Walk v w) :
    (cons s p).length = p.length + 1 := by rfl
theorem eq_of_length_eq_zero {u v : V} {p : G.Walk u v} (h : p.length = 0) : u = v := by
  cases p <;> [rfl; exact absurd h (Nat.succ_ne_zero _)]
theorem length_pos_of_ne {u v : V} (hne : u ≠ v) (p : G.Walk u v) : 0 < p.length :=
  Nat.pos_of_ne_zero fun h ↦ hne (eq_of_length_eq_zero h)

/-- The ordered list of all vertices visited along `p : G.Walk u v`. -/
def support : ∀ {u v : V}, G.Walk u v → List V
  | u, _, nil => [u] | u, _, cons _ p => u :: p.support
@[simp, grind =] theorem support_nil {u : V} : (nil : G.Walk u u).support = [u] := by rfl
@[simp, grind =] theorem support_cons {u v w : V} (s : G.Step u v) (p : G.Walk v w) :
    (cons s p).support = u :: p.support := by rfl
@[simp] theorem length_support {u v : V} (p : G.Walk u v) : p.support.length = p.length + 1 := by
  induction p <;> simp [*]
@[simp] theorem support_ne_nil {u v : V} (p : G.Walk u v) : p.support ≠ [] := by cases p <;> simp
@[simp] theorem start_mem_support {u v : V} (p : G.Walk u v) : u ∈ p.support := by
  cases p <;> simp
@[simp] theorem end_mem_support {u v : V} (p : G.Walk u v) : v ∈ p.support := by
  induction p <;> simp [*]

/-- The ordered list of strict interior vertices (`x₁, …, x_{ℓ-1}`) of `p`, empty when
`p.length ≤ 1`. -/
def interiorSupport : ∀ {u w : V}, G.Walk u w → List V
  | _, _, nil => []
  | _, w, cons (v := m) _ p => let rest := p.interiorSupport; match w, p with
    | _, nil => [] | _, cons _ _ => m :: rest
@[simp, grind =] theorem interiorSupport_nil {u : V} :
    (nil : G.Walk u u).interiorSupport = [] := by rfl
@[simp, grind =] theorem interiorSupport_cons_nil {u v : V} (s : G.Step u v) :
    (cons s nil).interiorSupport = [] := by rfl
@[simp, grind =] theorem interiorSupport_cons_cons {u v w t : V} (s₁ : G.Step u v)
    (s₂ : G.Step v w) (q : G.Walk w t) :
    (cons s₁ (cons s₂ q)).interiorSupport = v :: (cons s₂ q).interiorSupport := by rfl
theorem interiorSupport_cons_of_length_pos {u v w : V} (s : G.Step u v) {p : G.Walk v w}
    (hp : 0 < p.length) : (cons s p).interiorSupport = v :: p.interiorSupport := by
  cases p <;> [exact absurd hp (Nat.lt_irrefl 0); rfl]
theorem support_eq_cons_interiorSupport_concat {u v : V} {p : G.Walk u v} (hp : 0 < p.length) :
    p.support = u :: (p.interiorSupport ++ [v]) := by
  induction p with | nil => exact absurd hp (Nat.lt_irrefl 0) | cons s q ih =>
    cases q with | nil => rfl | cons s₂ r =>
      rw [interiorSupport_cons_cons, support_cons, ih (by simp), List.cons_append]
theorem interiorSupport_subset_support {u v : V} (p : G.Walk u v) :
    p.interiorSupport ⊆ p.support := by
  cases p with | nil => simp | cons s q =>
    rw [support_eq_cons_interiorSupport_concat (by simp)]
    exact fun _ hx ↦ List.mem_cons_of_mem _ (List.mem_append_left _ hx)
theorem mem_support_iff_of_length_pos {u v x : V} {p : G.Walk u v} (hp : 0 < p.length) :
    x ∈ p.support ↔ x = u ∨ x ∈ p.interiorSupport ∨ x = v := by
  rw [support_eq_cons_interiorSupport_concat hp, List.mem_cons, List.mem_append,
    List.mem_singleton]

/-- Concatenation of two mixed walks `p : G.Walk u v` and `q : G.Walk v w` at `v`. -/
def append : ∀ {u v w : V}, G.Walk u v → G.Walk v w → G.Walk u w
  | _, _, _, nil, q => q | _, _, _, cons s p, q => cons s (p.append q)
@[simp, grind =] theorem nil_append {u v : V} (q : G.Walk u v) : nil.append q = q := by rfl
@[simp, grind =] theorem cons_append {u v w t : V} (s : G.Step u v) (p : G.Walk v w)
    (q : G.Walk w t) : (cons s p).append q = cons s (p.append q) := by rfl
@[simp, grind =] theorem append_nil {u v : V} (p : G.Walk u v) : p.append nil = p := by
  induction p <;> simp [*]
theorem append_assoc {u v w t : V} (p : G.Walk u v) (q : G.Walk v w) (r : G.Walk w t) :
    (p.append q).append r = p.append (q.append r) := by induction p <;> simp [*]
@[simp] theorem length_append {u v w : V} (p : G.Walk u v) (q : G.Walk v w) :
    (p.append q).length = p.length + q.length := by induction p <;> simp [*, Nat.add_right_comm]
@[simp] theorem mem_support_append_iff {u v w x : V} (p : G.Walk u v) (q : G.Walk v w) :
    x ∈ (p.append q).support ↔ x ∈ p.support ∨ x ∈ q.support := by
  induction p with
  | nil => simp only [nil_append, support_nil, List.mem_singleton]
           exact ⟨Or.inr, fun h ↦ h.elim (fun hx ↦ hx ▸ q.start_mem_support) id⟩
  | cons _ _ ih => simp [ih, or_assoc]
theorem interiorSupport_append {u v w : V} {p : G.Walk u v} {q : G.Walk v w}
    (hp : 0 < p.length) (hq : 0 < q.length) :
    (p.append q).interiorSupport = p.interiorSupport ++ v :: q.interiorSupport := by
  induction p with | nil => exact absurd hp (Nat.lt_irrefl 0) | cons s₁ r ih =>
    cases r with
    | nil => rw [cons_append, nil_append, interiorSupport_cons_nil, List.nil_append]
             exact interiorSupport_cons_of_length_pos s₁ hq
    | cons s₂ r' => rw [cons_append, interiorSupport_cons_cons,
                      interiorSupport_cons_of_length_pos s₁ (by simp), ih (by simp) hq,
                      List.cons_append]
theorem interiorSupport_subset_append_left {u v w : V} (p : G.Walk u v) (q : G.Walk v w) :
    p.interiorSupport ⊆ (p.append q).interiorSupport := by
  cases p <;> [simp; (cases q <;> [simp;
    (rw [interiorSupport_append (by simp) (by simp)]; exact List.subset_append_left _ _)])]
theorem interiorSupport_subset_append_right {u v w : V} (p : G.Walk u v) (q : G.Walk v w) :
    q.interiorSupport ⊆ (p.append q).interiorSupport := by
  cases p <;> [simp; (cases q <;> [simp;
    (rw [interiorSupport_append (by simp) (by simp)]
     exact fun _ hx ↦ List.mem_append_right _ (List.mem_cons_of_mem _ hx))])]

/-- Reversal of `p : G.Walk u v` into `p.reverse : G.Walk v u`. -/
def reverse : ∀ {u v : V}, G.Walk u v → G.Walk v u
  | _, _, nil => nil | _, _, cons s p => p.reverse.append (single s.reverse)
@[simp, grind =] theorem reverse_nil {u : V} : (nil : G.Walk u u).reverse = nil := by rfl
@[simp, grind =] theorem reverse_cons {u v w : V} (s : G.Step u v) (p : G.Walk v w) :
    (cons s p).reverse = p.reverse.append (single s.reverse) := by rfl
theorem reverse_append {u v w : V} (p : G.Walk u v) (q : G.Walk v w) :
    (p.append q).reverse = q.reverse.append p.reverse := by induction p <;> simp [*, append_assoc]
@[simp, grind =] theorem reverse_reverse {u v : V} (p : G.Walk u v) : p.reverse.reverse = p := by
  induction p <;> simp [reverse_append, *]
@[simp] theorem length_reverse {u v : V} (p : G.Walk u v) : p.reverse.length = p.length := by
  induction p <;> simp [*]
@[simp] theorem interiorSupport_reverse {u v : V} (p : G.Walk u v) :
    p.reverse.interiorSupport = p.interiorSupport.reverse := by
  induction p with | nil => rfl | cons s q ih =>
    cases q with | nil => rfl | cons s₂ r =>
      rw [reverse_cons, interiorSupport_cons_cons,
        interiorSupport_append (by simp) (by simp), interiorSupport_cons_nil, ih, List.reverse_cons]
@[simp] theorem support_reverse {u v : V} (p : G.Walk u v) :
    p.reverse.support = p.support.reverse := by
  cases p with | nil => rfl | cons s q =>
    rw [support_eq_cons_interiorSupport_concat (by simp),
      support_eq_cons_interiorSupport_concat (by simp), interiorSupport_reverse]; simp

/-- `q : G.Walk x y` is a contiguous subwalk of `p : G.Walk u v` if `p = p₁.append (q.append p₂)`.
-/
def IsSubwalk {x y u v : V} (q : G.Walk x y) (p : G.Walk u v) : Prop :=
  ∃ (p₁ : G.Walk u x) (p₂ : G.Walk y v), p = p₁.append (q.append p₂)
lemma isSubwalk_def {x y u v : V} (q : G.Walk x y) (p : G.Walk u v) :
    q.IsSubwalk p = ∃ (p₁ : G.Walk u x) (p₂ : G.Walk y v), p = p₁.append (q.append p₂) := by rfl
@[grind =] theorem isSubwalk_iff {x y u v : V} {q : G.Walk x y} {p : G.Walk u v} :
    q.IsSubwalk p ↔ ∃ (p₁ : G.Walk u x) (p₂ : G.Walk y v), p = p₁.append (q.append p₂) := by rfl
@[simp] theorem IsSubwalk.refl {u v : V} (p : G.Walk u v) : p.IsSubwalk p := ⟨nil, nil, by simp⟩
theorem IsSubwalk.trans {a b x y u v : V} {r : G.Walk a b} {q : G.Walk x y} {p : G.Walk u v}
    (hrq : r.IsSubwalk q) (hqp : q.IsSubwalk p) : r.IsSubwalk p := by
  obtain ⟨q₁, q₂, rfl⟩ := hrq; obtain ⟨p₁, p₂, rfl⟩ := hqp
  exact ⟨p₁.append q₁, q₂.append p₂, by simp [append_assoc]⟩
theorem isSubwalk_append_left {u v w : V} (p : G.Walk u v) (q : G.Walk v w) :
    p.IsSubwalk (p.append q) := ⟨nil, q, by simp⟩
theorem isSubwalk_append_right {u v w : V} (p : G.Walk u v) (q : G.Walk v w) :
    q.IsSubwalk (p.append q) := ⟨p, nil, by simp⟩
theorem IsSubwalk.length_le {x y u v : V} {q : G.Walk x y} {p : G.Walk u v}
    (h : q.IsSubwalk p) : q.length ≤ p.length := by
  obtain ⟨p₁, p₂, rfl⟩ := h; simp only [length_append]; omega
theorem IsSubwalk.interiorSupport_subset {x y u v : V} {q : G.Walk x y} {p : G.Walk u v}
    (h : q.IsSubwalk p) : q.interiorSupport ⊆ p.interiorSupport := by
  obtain ⟨p₁, p₂, rfl⟩ := h
  exact fun _ hz ↦ interiorSupport_subset_append_right p₁ _
    (q.interiorSupport_subset_append_left p₂ hz)
theorem IsSubwalk.support_subset {x y u v : V} {q : G.Walk x y} {p : G.Walk u v}
    (h : q.IsSubwalk p) : q.support ⊆ p.support := by
  obtain ⟨p₁, p₂, rfl⟩ := h; exact fun _ hz ↦ by simp [hz]

/-- Every `v ∈ p.interiorSupport` splits `p` at the first interior visit to `v`. -/
theorem exists_first_interior_split {u w v : V} {p : G.Walk u w} (hv : v ∈ p.interiorSupport) :
    ∃ (p₁ : G.Walk u v) (p₂ : G.Walk v w),
      0 < p₁.length ∧ 0 < p₂.length ∧ p = p₁.append p₂ ∧ v ∉ p₁.interiorSupport := by
  classical
  induction p with | nil => simp at hv | @cons _ m _ s₁ q ih =>
    cases q with | nil => simp at hv | cons s₂ r =>
      rw [interiorSupport_cons_cons, List.mem_cons] at hv
      by_cases hvm : v = m
      · subst hvm; exact ⟨single s₁, cons s₂ r, by simp, by simp, rfl, by simp⟩
      · obtain ⟨p₁, p₂, hp₁, hp₂, hq, hnot⟩ := ih (hv.resolve_left hvm)
        refine ⟨cons s₁ p₁, p₂, by simp, hp₂, by simp [hq], ?_⟩
        rw [interiorSupport_cons_of_length_pos s₁ hp₁, List.mem_cons, not_or]; exact ⟨hvm, hnot⟩

/-- Every `v ∈ p.interiorSupport` splits `p` at the last interior visit to `v`. -/
theorem exists_last_interior_split {u w v : V} {p : G.Walk u w} (hv : v ∈ p.interiorSupport) :
    ∃ (p₁ : G.Walk u v) (p₂ : G.Walk v w),
      0 < p₁.length ∧ 0 < p₂.length ∧ p = p₁.append p₂ ∧ v ∉ p₂.interiorSupport := by
  have hv_rev : v ∈ p.reverse.interiorSupport := by simpa using hv
  obtain ⟨q₁, q₂, hq₁, hq₂, hrev, hnot⟩ := exists_first_interior_split hv_rev
  refine ⟨q₂.reverse, q₁.reverse, by simpa using hq₂, by simpa using hq₁, ?_, by simpa using hnot⟩
  simpa [reverse_append] using congrArg reverse hrev

/-- Pushforward of a mixed walk along `G₁ ≤ G₂`. -/
def mono {G₁ G₂ : DirectedMixedGraph V} (hle : G₁ ≤ G₂) : ∀ {u v : V}, G₁.Walk u v → G₂.Walk u v
  | _, _, nil => nil | _, _, cons s p => cons (s.mono hle) (p.mono hle)
@[simp] theorem mono_nil {G₁ G₂ : DirectedMixedGraph V} (hle : G₁ ≤ G₂) {u : V} :
    (nil : G₁.Walk u u).mono hle = nil := by rfl
@[simp] theorem mono_cons {G₁ G₂ : DirectedMixedGraph V} (hle : G₁ ≤ G₂) {u v w : V}
    (s : G₁.Step u v) (p : G₁.Walk v w) : (cons s p).mono hle = cons (s.mono hle) (p.mono hle) :=
  by rfl
@[simp] theorem length_mono {G₁ G₂ : DirectedMixedGraph V} (hle : G₁ ≤ G₂) {u v : V}
    (p : G₁.Walk u v) : (p.mono hle).length = p.length := by induction p <;> simp [*]
@[simp] theorem support_mono {G₁ G₂ : DirectedMixedGraph V} (hle : G₁ ≤ G₂) {u v : V}
    (p : G₁.Walk u v) : (p.mono hle).support = p.support := by induction p <;> simp [*]
@[simp] theorem interiorSupport_mono {G₁ G₂ : DirectedMixedGraph V} (hle : G₁ ≤ G₂) {u v : V}
    (p : G₁.Walk u v) : (p.mono hle).interiorSupport = p.interiorSupport := by
  induction p with | nil => rfl | cons s q ih =>
    cases q <;> [rfl; (rw [mono_cons, mono_cons, interiorSupport_cons_cons,
      interiorSupport_cons_cons, ← mono_cons, ih])]

/-- Embedding a mixed walk in `G.induce S` into `G`. -/
def ofInduce {S : Set V} : ∀ {u v : S}, (G.induce S).Walk u v → G.Walk u.val v.val
  | _, _, nil => nil | _, _, cons s p => cons s.ofInduce p.ofInduce
@[simp] theorem ofInduce_nil {S : Set V} {u : S} :
    (nil : (G.induce S).Walk u u).ofInduce = nil := by rfl
@[simp] theorem ofInduce_cons {S : Set V} {u v w : S} (s : (G.induce S).Step u v)
    (p : (G.induce S).Walk v w) : (cons s p).ofInduce = cons s.ofInduce p.ofInduce := by rfl
@[simp] theorem length_ofInduce {S : Set V} {u v : S} (p : (G.induce S).Walk u v) :
    p.ofInduce.length = p.length := by induction p <;> simp [*]
@[simp] theorem support_ofInduce {S : Set V} {u v : S} (p : (G.induce S).Walk u v) :
    p.ofInduce.support = p.support.map Subtype.val := by induction p <;> simp [*]
@[simp] theorem interiorSupport_ofInduce {S : Set V} {u v : S} (p : (G.induce S).Walk u v) :
    p.ofInduce.interiorSupport = p.interiorSupport.map Subtype.val := by
  induction p with | nil => rfl | cons s q ih =>
    cases q <;> [rfl; (rw [ofInduce_cons, ofInduce_cons, interiorSupport_cons_cons,
      interiorSupport_cons_cons, List.map_cons, ← ofInduce_cons, ih])]

/-- Restricting a mixed walk `p : G.Walk u v` whose support lies in `S` to `(G.induce S).Walk`. -/
def toInduce {S : Set V} : ∀ {u v : V} (p : G.Walk u v) (hp : ∀ x ∈ p.support, x ∈ S),
    (G.induce S).Walk ⟨u, hp u p.start_mem_support⟩ ⟨v, hp v p.end_mem_support⟩
  | _, _, nil, _ => nil
  | _, _, cons s q, hp =>
    cons (s.toInduce (hp _ (by simp)) (hp _ (List.mem_cons_of_mem _ q.start_mem_support)))
      (q.toInduce fun x hx ↦ hp x (List.mem_cons_of_mem _ hx))
@[simp] theorem ofInduce_toInduce {S : Set V} {u v : V} (p : G.Walk u v)
    (hp : ∀ x ∈ p.support, x ∈ S) : (p.toInduce hp).ofInduce = p := by
  induction p with | nil => rfl | cons s q ih => simp [toInduce, ih]

/-- Whether `p : G.Walk u v` carries an initial arrowhead into `u` (`false` on `nil`). -/
def hasInitHead : ∀ {u v : V}, G.Walk u v → Bool
  | _, _, nil => false | _, _, cons s _ => s.hasInitHead
@[simp, grind =] theorem hasInitHead_nil {u : V} : (nil : G.Walk u u).hasInitHead = false := by rfl
@[simp, grind =] theorem hasInitHead_cons {u v w : V} (s : G.Step u v) (p : G.Walk v w) :
    (cons s p).hasInitHead = s.hasInitHead := by rfl
theorem hasInitHead_append_of_length_pos {u v w : V} {p : G.Walk u v} (q : G.Walk v w)
    (hp : 0 < p.length) : (p.append q).hasInitHead = p.hasInitHead := by
  cases p <;> [exact absurd hp (Nat.lt_irrefl 0); rfl]
@[simp] theorem hasInitHead_mono {G₁ G₂ : DirectedMixedGraph V} (hle : G₁ ≤ G₂) {u v : V}
    (p : G₁.Walk u v) : (p.mono hle).hasInitHead = p.hasInitHead := by cases p <;> simp

/-- Whether `p : G.Walk u v` carries a terminal arrowhead into `v` (`false` on `nil`). -/
def hasTermHead : ∀ {u w : V}, G.Walk u w → Bool
  | _, _, nil => false
  | _, w, cons s p => let rest := p.hasTermHead; match w, p with
    | _, nil => s.hasTermHead | _, cons _ _ => rest
@[simp, grind =] theorem hasTermHead_nil {u : V} : (nil : G.Walk u u).hasTermHead = false := by rfl
@[simp, grind =] theorem hasTermHead_cons_nil {u v : V} (s : G.Step u v) :
    (cons s nil).hasTermHead = s.hasTermHead := by rfl
@[simp, grind =] theorem hasTermHead_cons_cons {u v w t : V} (s₁ : G.Step u v) (s₂ : G.Step v w)
    (q : G.Walk w t) : (cons s₁ (cons s₂ q)).hasTermHead = (cons s₂ q).hasTermHead := by rfl
theorem hasTermHead_cons_of_length_pos {u v w : V} (s : G.Step u v) {p : G.Walk v w}
    (hp : 0 < p.length) : (cons s p).hasTermHead = p.hasTermHead := by
  cases p <;> [exact absurd hp (Nat.lt_irrefl 0); rfl]
theorem hasTermHead_append_of_length_pos {u v w : V} (p : G.Walk u v) {q : G.Walk v w}
    (hq : 0 < q.length) : (p.append q).hasTermHead = q.hasTermHead := by
  induction p with | nil => rfl | cons s r ih =>
    rw [cons_append, hasTermHead_cons_of_length_pos s (by simp; omega), ih hq]
@[simp] theorem hasInitHead_reverse {u v : V} (p : G.Walk u v) :
    p.reverse.hasInitHead = p.hasTermHead := by
  induction p with | nil => rfl | cons s q ih =>
    cases q with
    | nil => exact Step.hasInitHead_reverse s
    | cons s₂ r =>
      rw [reverse_cons, hasInitHead_append_of_length_pos _ (by simp), ih, hasTermHead_cons_cons]
@[simp] theorem hasTermHead_reverse {u v : V} (p : G.Walk u v) :
    p.reverse.hasTermHead = p.hasInitHead := by simpa using (hasInitHead_reverse p.reverse).symm

/-- The ordered list of strict interior collider vertices along `p : G.Walk u v`. -/
def colliders : ∀ {u w : V}, G.Walk u w → List V
  | _, _, nil => []
  | _, w, cons (v := m) s₁ p => let rest := p.colliders; match w, p with
    | _, nil => [] | _, cons s₂ _ => if s₁.hasTermHead && s₂.hasInitHead then m :: rest else rest
@[simp, grind =] theorem colliders_nil {u : V} : (nil : G.Walk u u).colliders = [] := by rfl
@[simp, grind =] theorem colliders_cons_nil {u v : V} (s : G.Step u v) :
    (cons s nil).colliders = [] := by rfl
@[simp, grind =] theorem colliders_cons_cons {u v w t : V} (s₁ : G.Step u v) (s₂ : G.Step v w)
    (q : G.Walk w t) :
    (cons s₁ (cons s₂ q)).colliders =
      if s₁.hasTermHead && s₂.hasInitHead then v :: (cons s₂ q).colliders
      else (cons s₂ q).colliders := by rfl

/-- The ordered list of strict interior non-collider vertices along `p : G.Walk u v`. -/
def nonColliders : ∀ {u w : V}, G.Walk u w → List V
  | _, _, nil => []
  | _, w, cons (v := m) s₁ p => let rest := p.nonColliders; match w, p with
    | _, nil => [] | _, cons s₂ _ => if s₁.hasTermHead && s₂.hasInitHead then rest else m :: rest
@[simp, grind =] theorem nonColliders_nil {u : V} : (nil : G.Walk u u).nonColliders = [] := by rfl
@[simp, grind =] theorem nonColliders_cons_nil {u v : V} (s : G.Step u v) :
    (cons s nil).nonColliders = [] := by rfl
@[simp, grind =] theorem nonColliders_cons_cons {u v w t : V} (s₁ : G.Step u v) (s₂ : G.Step v w)
    (q : G.Walk w t) :
    (cons s₁ (cons s₂ q)).nonColliders =
      if s₁.hasTermHead && s₂.hasInitHead then (cons s₂ q).nonColliders
      else v :: (cons s₂ q).nonColliders := by rfl

/-- `p.colliders ++ p.nonColliders` is a permutation of `p.interiorSupport`. -/
theorem perm_colliders_append_nonColliders {u v : V} (p : G.Walk u v) :
    (p.colliders ++ p.nonColliders).Perm p.interiorSupport := by
  induction p with | nil => exact .nil | cons s₁ q ih =>
    cases q with | nil => exact .nil | cons s₂ r =>
      rw [colliders_cons_cons, nonColliders_cons_cons, interiorSupport_cons_cons]
      split_ifs; · rw [List.cons_append]; exact ih.cons _
      · exact List.perm_middle.trans (ih.cons _)

theorem mem_interiorSupport_iff {u v x : V} {p : G.Walk u v} :
    x ∈ p.interiorSupport ↔ x ∈ p.colliders ∨ x ∈ p.nonColliders := by
  rw [← p.perm_colliders_append_nonColliders.mem_iff, List.mem_append]

/-- Interior colliders of `p.append q` for positive-length walks `p` and `q`. -/
theorem colliders_append {u v w : V} {p : G.Walk u v} {q : G.Walk v w}
    (hp : 0 < p.length) (hq : 0 < q.length) :
    (p.append q).colliders =
      p.colliders ++ (if p.hasTermHead && q.hasInitHead then [v] else []) ++ q.colliders := by
  induction p with | nil => exact absurd hp (Nat.lt_irrefl 0) | cons s₁ r ih =>
    cases r with
    | nil => cases q with | nil => exact absurd hq (Nat.lt_irrefl 0) | cons s₂ q' =>
        rw [cons_append, nil_append, colliders_cons_cons, colliders_cons_nil, hasTermHead_cons_nil,
          hasInitHead_cons, List.nil_append]; cases s₁.hasTermHead && s₂.hasInitHead <;> rfl
    | cons s₂ r' =>
      have hr : 0 < (cons s₂ r').length := by simp
      cases happend : (cons s₂ r').append q with
      | nil => have hlen := congrArg length happend; simp at hlen
      | cons s₃ tail =>
        have hinit : s₃.hasInitHead = s₂.hasInitHead := by
          have h1 := congrArg hasInitHead happend
          rw [hasInitHead_append_of_length_pos q hr, hasInitHead_cons, hasInitHead_cons] at h1
          exact h1.symm
        have hcoll := ih hr hq; rw [happend] at hcoll
        rw [cons_append, happend, colliders_cons_cons, colliders_cons_cons, hinit, hcoll,
          hasTermHead_cons_cons]
        cases s₁.hasTermHead && s₂.hasInitHead <;> simp [List.cons_append]

/-- Interior non-colliders of `p.append q` for positive-length walks `p` and `q`. -/
theorem nonColliders_append {u v w : V} {p : G.Walk u v} {q : G.Walk v w}
    (hp : 0 < p.length) (hq : 0 < q.length) :
    (p.append q).nonColliders =
      p.nonColliders ++ (if p.hasTermHead && q.hasInitHead then [] else [v]) ++ q.nonColliders := by
  induction p with | nil => exact absurd hp (Nat.lt_irrefl 0) | cons s₁ r ih =>
    cases r with
    | nil => cases q with | nil => exact absurd hq (Nat.lt_irrefl 0) | cons s₂ q' =>
        rw [cons_append, nil_append, nonColliders_cons_cons, nonColliders_cons_nil,
          hasTermHead_cons_nil, hasInitHead_cons, List.nil_append]
        cases s₁.hasTermHead && s₂.hasInitHead <;> rfl
    | cons s₂ r' =>
      have hr : 0 < (cons s₂ r').length := by simp
      cases happend : (cons s₂ r').append q with
      | nil => have hlen := congrArg length happend; simp at hlen
      | cons s₃ tail =>
        have hinit : s₃.hasInitHead = s₂.hasInitHead := by
          have h1 := congrArg hasInitHead happend
          rw [hasInitHead_append_of_length_pos q hr, hasInitHead_cons, hasInitHead_cons] at h1
          exact h1.symm
        have hnc := ih hr hq; rw [happend] at hnc
        rw [cons_append, happend, nonColliders_cons_cons, nonColliders_cons_cons, hinit, hnc,
          hasTermHead_cons_cons]
        cases s₁.hasTermHead && s₂.hasInitHead <;> simp [List.cons_append]

theorem colliders_subset_append_left {u v w : V} (p : G.Walk u v) (q : G.Walk v w) :
    p.colliders ⊆ (p.append q).colliders := by
  cases p <;> [simp; (cases q <;> [simp;
    (rw [colliders_append (by simp) (by simp), List.append_assoc]
     exact List.subset_append_left _ _)])]
theorem colliders_subset_append_right {u v w : V} (p : G.Walk u v) (q : G.Walk v w) :
    q.colliders ⊆ (p.append q).colliders := by
  cases p <;> [simp; (cases q <;> [simp;
    (rw [colliders_append (by simp) (by simp)]; exact List.subset_append_right _ _)])]
theorem nonColliders_subset_append_left {u v w : V} (p : G.Walk u v) (q : G.Walk v w) :
    p.nonColliders ⊆ (p.append q).nonColliders := by
  cases p <;> [simp; (cases q <;> [simp;
    (rw [nonColliders_append (by simp) (by simp), List.append_assoc]
     exact List.subset_append_left _ _)])]
theorem nonColliders_subset_append_right {u v w : V} (p : G.Walk u v) (q : G.Walk v w) :
    q.nonColliders ⊆ (p.append q).nonColliders := by
  cases p <;> [simp; (cases q <;> [simp;
    (rw [nonColliders_append (by simp) (by simp)]; exact List.subset_append_right _ _)])]
theorem IsSubwalk.colliders_subset {x y u v : V} {q : G.Walk x y} {p : G.Walk u v}
    (h : q.IsSubwalk p) : q.colliders ⊆ p.colliders := by
  obtain ⟨p₁, p₂, rfl⟩ := h
  exact fun _ hz ↦ colliders_subset_append_right p₁ _ (q.colliders_subset_append_left p₂ hz)
theorem IsSubwalk.nonColliders_subset {x y u v : V} {q : G.Walk x y} {p : G.Walk u v}
    (h : q.IsSubwalk p) : q.nonColliders ⊆ p.nonColliders := by
  obtain ⟨p₁, p₂, rfl⟩ := h
  exact fun _ hz ↦ nonColliders_subset_append_right p₁ _ (q.nonColliders_subset_append_left p₂ hz)

@[simp] theorem colliders_reverse {u v : V} (p : G.Walk u v) :
    p.reverse.colliders = p.colliders.reverse := by
  induction p with | nil => rfl | cons s₁ q ih =>
    cases q with | nil => rfl | cons s₂ r =>
      rw [reverse_cons, colliders_cons_cons, colliders_append (by simp) (by simp),
        colliders_cons_nil, List.append_nil, hasTermHead_reverse, hasInitHead_cons,
        hasInitHead_cons, Step.hasInitHead_reverse, Bool.and_comm, ih]
      cases s₁.hasTermHead && s₂.hasInitHead <;> simp
@[simp] theorem nonColliders_reverse {u v : V} (p : G.Walk u v) :
    p.reverse.nonColliders = p.nonColliders.reverse := by
  induction p with | nil => rfl | cons s₁ q ih =>
    cases q with | nil => rfl | cons s₂ r =>
      rw [reverse_cons, nonColliders_cons_cons, nonColliders_append (by simp) (by simp),
        nonColliders_cons_nil, List.append_nil, hasTermHead_reverse, hasInitHead_cons,
        hasInitHead_cons, Step.hasInitHead_reverse, Bool.and_comm, ih]
      cases s₁.hasTermHead && s₂.hasInitHead <;> simp
@[simp] theorem colliders_mono {G₁ G₂ : DirectedMixedGraph V} (hle : G₁ ≤ G₂) {u v : V}
    (p : G₁.Walk u v) : (p.mono hle).colliders = p.colliders := by
  induction p with | nil => rfl | cons s₁ q ih =>
    cases q with | nil => rfl | cons s₂ r =>
      rw [mono_cons, mono_cons, colliders_cons_cons, colliders_cons_cons, Step.hasTermHead_mono,
        Step.hasInitHead_mono, ← mono_cons, ih]
@[simp] theorem nonColliders_mono {G₁ G₂ : DirectedMixedGraph V} (hle : G₁ ≤ G₂) {u v : V}
    (p : G₁.Walk u v) : (p.mono hle).nonColliders = p.nonColliders := by
  induction p with | nil => rfl | cons s₁ q ih =>
    cases q with | nil => rfl | cons s₂ r =>
      rw [mono_cons, mono_cons, nonColliders_cons_cons, nonColliders_cons_cons,
        Step.hasTermHead_mono, Step.hasInitHead_mono, ← mono_cons, ih]
@[simp] theorem colliders_ofInduce {S : Set V} {u v : S} (p : (G.induce S).Walk u v) :
    p.ofInduce.colliders = p.colliders.map Subtype.val := by
  induction p with | nil => rfl | cons s₁ q ih =>
    cases q with | nil => rfl | cons s₂ r =>
      rw [ofInduce_cons, ofInduce_cons, colliders_cons_cons, colliders_cons_cons,
        Step.hasTermHead_ofInduce, Step.hasInitHead_ofInduce, ← ofInduce_cons, ih]
      cases s₁.hasTermHead && s₂.hasInitHead <;> rfl
@[simp] theorem nonColliders_ofInduce {S : Set V} {u v : S} (p : (G.induce S).Walk u v) :
    p.ofInduce.nonColliders = p.nonColliders.map Subtype.val := by
  induction p with | nil => rfl | cons s₁ q ih =>
    cases q with | nil => rfl | cons s₂ r =>
      rw [ofInduce_cons, ofInduce_cons, nonColliders_cons_cons, nonColliders_cons_cons,
        Step.hasTermHead_ofInduce, Step.hasInitHead_ofInduce, ← ofInduce_cons, ih]
      cases s₁.hasTermHead && s₂.hasInitHead <;> rfl

/-- A mixed walk `p` is a *path* (vertex-simple mixed walk) if `p.support.Nodup`. -/
def IsPath {u v : V} (p : G.Walk u v) : Prop := p.support.Nodup
lemma isPath_def {u v : V} (p : G.Walk u v) : p.IsPath = p.support.Nodup := by rfl
@[grind =] theorem isPath_iff {u v : V} {p : G.Walk u v} : p.IsPath ↔ p.support.Nodup := by rfl
@[simp] theorem isPath_nil {u : V} : (nil : G.Walk u u).IsPath := by simp [isPath_iff]
@[simp] theorem isPath_cons_nil_iff {u v : V} {s : G.Step u v} : (cons s nil).IsPath ↔ u ≠ v := by
  simp [isPath_iff]
@[simp] theorem isPath_reverse_iff {u v : V} {p : G.Walk u v} : p.reverse.IsPath ↔ p.IsPath := by
  simp [isPath_iff]
theorem IsPath.reverse {u v : V} {p : G.Walk u v} (hp : p.IsPath) : p.reverse.IsPath :=
  isPath_reverse_iff.mpr hp
theorem IsPath.ne_of_length_pos {u v : V} {p : G.Walk u v} (hp : p.IsPath) (hl : 0 < p.length) :
    u ≠ v := by
  rintro rfl; rw [isPath_iff, support_eq_cons_interiorSupport_concat hl, List.nodup_cons] at hp
  exact hp.1 (List.mem_append_right _ (List.mem_singleton.mpr rfl))
theorem IsPath.mono {G₁ G₂ : DirectedMixedGraph V} (hle : G₁ ≤ G₂) {u v : V} {p : G₁.Walk u v}
    (hp : p.IsPath) : (p.mono hle).IsPath := by rwa [isPath_iff, support_mono]

/-- Every step of `p` is a forward directed step `Step.fwd`. -/
def IsDirected : ∀ {u v : V}, G.Walk u v → Prop
  | _, _, nil => True | _, _, cons s p => s.IsFwd ∧ p.IsDirected
@[simp] theorem isDirected_nil {u : V} : (nil : G.Walk u u).IsDirected := by trivial
@[simp, grind =] theorem isDirected_cons {u v w : V} {s : G.Step u v} {p : G.Walk v w} :
    (cons s p).IsDirected ↔ s.IsFwd ∧ p.IsDirected := by rfl
@[simp] theorem isDirected_append_iff {u v w : V} {p : G.Walk u v} {q : G.Walk v w} :
    (p.append q).IsDirected ↔ p.IsDirected ∧ q.IsDirected := by induction p <;> simp [*, and_assoc]

/-- Every step of `p` is a backward directed step `Step.bwd`. -/
def IsReverseDirected : ∀ {u v : V}, G.Walk u v → Prop
  | _, _, nil => True | _, _, cons s p => s.IsBwd ∧ p.IsReverseDirected
@[simp] theorem isReverseDirected_nil {u : V} : (nil : G.Walk u u).IsReverseDirected := by trivial
@[simp, grind =] theorem isReverseDirected_cons {u v w : V} {s : G.Step u v} {p : G.Walk v w} :
    (cons s p).IsReverseDirected ↔ s.IsBwd ∧ p.IsReverseDirected := by rfl
@[simp] theorem isDirected_reverse_iff {u v : V} {p : G.Walk u v} :
    p.reverse.IsDirected ↔ p.IsReverseDirected := by induction p <;> simp [*, and_comm]
@[simp] theorem isReverseDirected_reverse_iff {u v : V} {p : G.Walk u v} :
    p.reverse.IsReverseDirected ↔ p.IsDirected := by
  simpa using (isDirected_reverse_iff (p := p.reverse)).symm

theorem IsDirected.reflTransGen {u v : V} {p : G.Walk u v} (hp : p.IsDirected) :
    ReflTransGen G.directed.Adj u v := by
  induction p with | nil => exact .refl | cons _ _ ih => exact .head hp.1.adj (ih hp.2)
theorem IsDirected.transGen {u v : V} {p : G.Walk u v} (hp : p.IsDirected) (hl : 0 < p.length) :
    TransGen G.directed.Adj u v := by
  cases p <;> [exact absurd hl (Nat.lt_irrefl 0); exact TransGen.head' hp.1.adj hp.2.reflTransGen]
theorem IsDirected.reflTransGen_of_mem_support {u v x : V} {p : G.Walk u v} (hp : p.IsDirected)
    (hx : x ∈ p.support) : ReflTransGen G.directed.Adj u x := by
  induction p with
  | nil => simp only [support_nil, List.mem_singleton] at hx; exact hx ▸ .refl
  | cons _ _ ih =>
    rcases List.mem_cons.mp hx with rfl | hx'; exacts [.refl, .head hp.1.adj (ih hp.2 hx')]

/-- Every reflexive-transitive directed chain lifts to a directed mixed walk. -/
theorem exists_isDirected_of_reflTransGen {u v : V} (h : ReflTransGen G.directed.Adj u v) :
    ∃ p : G.Walk u v, p.IsDirected := by
  induction h using ReflTransGen.head_induction_on with
  | refl => exact ⟨nil, by trivial⟩
  | head hadj _ ih => obtain ⟨q, hq⟩ := ih; exact ⟨cons (.fwd hadj) q, by simp [hq]⟩

/-- Every positive-length directed chain lifts to a positive-length directed mixed walk. -/
theorem exists_isDirected_of_transGen {u v : V} (h : TransGen G.directed.Adj u v) :
    ∃ p : G.Walk u v, 0 < p.length ∧ p.IsDirected := by
  obtain ⟨w, hadj, hwv⟩ := TransGen.head'_iff.mp h
  obtain ⟨q, hq⟩ := exists_isDirected_of_reflTransGen hwv
  exact ⟨cons (.fwd hadj) q, by simp, by simp [hq]⟩

/-- Every `u ∈ G.ancestorSet C` reaches some `c ∈ C` via a directed walk whose strict interior
avoids `C`. -/
theorem exists_isDirected_avoiding_of_mem_ancestorSet {C : Set V} {u : V}
    (hu : u ∈ G.ancestorSet C) :
    ∃ c ∈ C, ∃ p : G.Walk u c,
      p.IsDirected ∧ (∀ x ∈ p.interiorSupport, x ∉ C) ∧ (u ∈ C ↔ p.length = 0) := by
  classical
  obtain ⟨c₀, hc₀, huc₀⟩ := mem_ancestorSet_iff_reflTransGen.mp hu; clear hu
  induction huc₀ using ReflTransGen.head_induction_on with
  | refl => exact ⟨c₀, hc₀, nil, by simp, by simp, by simp [hc₀]⟩
  | @head a b hab _ ih =>
    by_cases haC : a ∈ C
    · exact ⟨a, haC, nil, by simp, by simp, by simp [haC]⟩
    · obtain ⟨c, hc, q, hq_dir, hq_avoid, hq_zero⟩ := ih
      refine ⟨c, hc, cons (.fwd hab) q, by simp [hq_dir], ?_, by simp [haC]⟩
      cases q with | nil => simp | cons s₂ r =>
        intro x hx; rw [interiorSupport_cons_cons, List.mem_cons] at hx
        rcases hx with rfl | hx
        exacts [fun hbC ↦ absurd (hq_zero.mp hbC) (Nat.succ_ne_zero _), hq_avoid x hx]

/-- Every step of `p` is a bidirected confounding step `Step.bidir`. -/
def IsBidirected : ∀ {u v : V}, G.Walk u v → Prop
  | _, _, nil => True | _, _, cons s p => s.IsBidir ∧ p.IsBidirected
@[simp] theorem isBidirected_nil {u : V} : (nil : G.Walk u u).IsBidirected := by trivial
@[simp, grind =] theorem isBidirected_cons {u v w : V} {s : G.Step u v} {p : G.Walk v w} :
    (cons s p).IsBidirected ↔ s.IsBidir ∧ p.IsBidirected := by rfl
@[simp] theorem isBidirected_append_iff {u v w : V} {p : G.Walk u v} {q : G.Walk v w} :
    (p.append q).IsBidirected ↔ p.IsBidirected ∧ q.IsBidirected := by
  induction p <;> simp [*, and_assoc]
@[simp] theorem isBidirected_reverse_iff {u v : V} {p : G.Walk u v} :
    p.reverse.IsBidirected ↔ p.IsBidirected := by
  induction p <;> simp [*, and_comm]
theorem IsBidirected.sameDistrict {u v : V} {p : G.Walk u v} (hp : p.IsBidirected) :
    G.SameDistrict u v := by
  rw [sameDistrict_iff]
  induction p with | nil => exact .refl | cons _ _ ih => exact .head hp.1.adj (ih hp.2)

/-- Every same-district relation lifts to a bidirected path. -/
theorem exists_isBidirected_isPath_of_sameDistrict {u v : V} (h : G.SameDistrict u v) :
    ∃ p : G.Walk u v, p.IsPath ∧ p.IsBidirected := by
  classical
  obtain ⟨w⟩ := sameDistrict_iff_reachable.mp h; obtain ⟨p₀, hp₀⟩ := w.toPath
  have liftWalk : ∀ {a b : V} (r : G.bidirected.Walk a b),
      ∃ q : G.Walk a b, q.support = r.support ∧ q.IsBidirected := by
    intro a b r; induction r with
    | nil => exact ⟨nil, rfl, by simp⟩
    | cons hadj _ ih =>
      obtain ⟨q', hs, hbi⟩ := ih; exact ⟨cons (.bidir hadj) q', by simp [hs], by simp [hbi]⟩
  obtain ⟨q, hsupp, hbi⟩ := liftWalk p₀
  exact ⟨q, by rw [isPath_iff, hsupp]; exact hp₀.support_nodup, hbi⟩

/-- A mixed walk `p` is *collider-free* if `p.colliders = []`. -/
def IsColliderFree {u v : V} (p : G.Walk u v) : Prop := p.colliders = []
lemma isColliderFree_def {u v : V} (p : G.Walk u v) :
    p.IsColliderFree = (p.colliders = []) := by rfl
@[grind =] theorem isColliderFree_iff {u v : V} {p : G.Walk u v} :
    p.IsColliderFree ↔ p.colliders = [] := by rfl
@[simp] theorem isColliderFree_nil {u : V} : (nil : G.Walk u u).IsColliderFree := by
  simp [isColliderFree_iff]
@[simp] theorem isColliderFree_cons_nil {u v : V} (s : G.Step u v) :
    (cons s nil).IsColliderFree := by simp [isColliderFree_iff]
@[simp] theorem isColliderFree_reverse_iff {u v : V} {p : G.Walk u v} :
    p.reverse.IsColliderFree ↔ p.IsColliderFree := by simp [isColliderFree_iff]
theorem IsColliderFree.nonColliders_eq_interiorSupport {u v : V} {p : G.Walk u v}
    (hp : p.IsColliderFree) : p.nonColliders = p.interiorSupport := by
  induction p with | nil => rfl | cons s₁ q ih =>
    cases q with | nil => rfl | cons s₂ r =>
      rw [isColliderFree_iff, colliders_cons_cons] at hp
      rw [nonColliders_cons_cons, interiorSupport_cons_cons]
      split_ifs at hp ⊢; exact congrArg (List.cons _) (ih hp)
theorem IsDirected.isColliderFree {u v : V} {p : G.Walk u v} (hp : p.IsDirected) :
    p.IsColliderFree := by
  induction p with | nil => exact isColliderFree_nil | cons s₁ q ih =>
    cases q with | nil => exact isColliderFree_cons_nil s₁ | cons s₂ r =>
      rw [isColliderFree_iff, colliders_cons_cons, hp.2.1.hasInitHead, Bool.and_false]
      exact (isColliderFree_iff.mp (ih hp.2))

/-- A positive-length vertex-simple collider-free walk (collider-free path / *arc*). -/
def IsArc {u v : V} (p : G.Walk u v) : Prop := p.IsPath ∧ 0 < p.length ∧ p.IsColliderFree
lemma isArc_def {u v : V} (p : G.Walk u v) :
    p.IsArc = (p.IsPath ∧ 0 < p.length ∧ p.IsColliderFree) := by rfl
@[grind =] theorem isArc_iff {u v : V} {p : G.Walk u v} :
    p.IsArc ↔ p.IsPath ∧ 0 < p.length ∧ p.IsColliderFree := by rfl
@[simp] theorem isArc_reverse_iff {u v : V} {p : G.Walk u v} : p.reverse.IsArc ↔ p.IsArc := by
  simp [isArc_iff]

/-- Ancestral unblocking (Richardson 2003) of `p : G.Walk u v` given `C`: every interior
non-collider avoids `C` and every interior collider belongs to `G.ancestorSet C`. -/
def IsAncestrallyUnblocked (C : Set V) {u v : V} (p : G.Walk u v) : Prop :=
  (∀ x ∈ p.nonColliders, x ∉ C) ∧ (∀ x ∈ p.colliders, x ∈ G.ancestorSet C)
lemma isAncestrallyUnblocked_def (C : Set V) {u v : V} (p : G.Walk u v) :
    p.IsAncestrallyUnblocked C =
      ((∀ x ∈ p.nonColliders, x ∉ C) ∧ (∀ x ∈ p.colliders, x ∈ G.ancestorSet C)) := by rfl
@[grind =] theorem isAncestrallyUnblocked_iff {C : Set V} {u v : V} {p : G.Walk u v} :
    p.IsAncestrallyUnblocked C ↔
      (∀ x ∈ p.nonColliders, x ∉ C) ∧ (∀ x ∈ p.colliders, x ∈ G.ancestorSet C) := by rfl
@[simp] theorem isAncestrallyUnblocked_nil {C : Set V} {u : V} :
    (nil : G.Walk u u).IsAncestrallyUnblocked C := ⟨by simp, by simp⟩
@[simp] theorem isAncestrallyUnblocked_cons_nil {C : Set V} {u v : V} (s : G.Step u v) :
    (cons s nil).IsAncestrallyUnblocked C := ⟨by simp, by simp⟩
@[simp] theorem isAncestrallyUnblocked_reverse_iff {C : Set V} {u v : V} {p : G.Walk u v} :
    p.reverse.IsAncestrallyUnblocked C ↔ p.IsAncestrallyUnblocked C := by
  simp [isAncestrallyUnblocked_iff]
theorem IsAncestrallyUnblocked.reverse {C : Set V} {u v : V} {p : G.Walk u v}
    (hp : p.IsAncestrallyUnblocked C) : p.reverse.IsAncestrallyUnblocked C :=
  isAncestrallyUnblocked_reverse_iff.mpr hp
theorem IsSubwalk.isAncestrallyUnblocked {C : Set V} {x y u v : V} {q : G.Walk x y}
    {p : G.Walk u v} (hsub : q.IsSubwalk p) (hp : p.IsAncestrallyUnblocked C) :
    q.IsAncestrallyUnblocked C :=
  ⟨fun z hz ↦ hp.1 z (hsub.nonColliders_subset hz), fun z hz ↦ hp.2 z (hsub.colliders_subset hz)⟩

/-- A mixed walk `p : G.Walk u v` (of length `≥ 0`) is `Z`-active if both endpoints lie outside
`Z` and `p` is ancestrally unblocked given `Z`. -/
def IsActive (Z : Set V) {u v : V} (p : G.Walk u v) : Prop :=
  u ∉ Z ∧ v ∉ Z ∧ p.IsAncestrallyUnblocked Z
lemma isActive_def (Z : Set V) {u v : V} (p : G.Walk u v) :
    p.IsActive Z = (u ∉ Z ∧ v ∉ Z ∧ p.IsAncestrallyUnblocked Z) := by rfl
@[grind =] theorem isActive_iff {Z : Set V} {u v : V} {p : G.Walk u v} :
    p.IsActive Z ↔ u ∉ Z ∧ v ∉ Z ∧ p.IsAncestrallyUnblocked Z := by rfl
@[simp] theorem isActive_nil_iff {Z : Set V} {u : V} : (nil : G.Walk u u).IsActive Z ↔ u ∉ Z := by
  simp [isActive_iff]
@[simp] theorem isActive_reverse_iff {Z : Set V} {u v : V} {p : G.Walk u v} :
    p.reverse.IsActive Z ↔ p.IsActive Z := by
  simp only [isActive_iff, isAncestrallyUnblocked_reverse_iff]; tauto
theorem IsActive.reverse {Z : Set V} {u v : V} {p : G.Walk u v} (hp : p.IsActive Z) :
    p.reverse.IsActive Z := isActive_reverse_iff.mpr hp

end Walk

/-- In an ADMG, every directed walk has pairwise distinct vertices and is a path. -/
theorem IsADMG.isPath_of_isDirected {G : DirectedMixedGraph V} (hG : G.IsADMG) {u v : V}
    {p : G.Walk u v} (hp : p.IsDirected) : p.IsPath := by
  induction p with | nil => exact Walk.isPath_nil | cons s q ih =>
    rw [Walk.isPath_iff, Walk.support_cons, List.nodup_cons]
    exact ⟨fun hu ↦ isADMG_iff_forall_not_transGen.mp hG _
      (TransGen.head' hp.1.adj (hp.2.reflTransGen_of_mem_support hu)), ih hp.2⟩

/-- In an ADMG, every reverse-directed walk has pairwise distinct vertices and is a path. -/
theorem IsADMG.isPath_of_isReverseDirected {G : DirectedMixedGraph V} (hG : G.IsADMG) {u v : V}
    {p : G.Walk u v} (hp : p.IsReverseDirected) : p.IsPath :=
  Walk.isPath_reverse_iff.mp (hG.isPath_of_isDirected (Walk.isDirected_reverse_iff.mpr hp))

end Walk

section MSeparationAndBackDoor
variable {V : Type*}

/-- Pairwise $m$-connection between `a` and `b` given `C` in `G`: existence of a positive-length
ancestrally unblocked path between `a` and `b`. -/
def MConnected (G : DirectedMixedGraph V) (a b : V) (C : Set V) : Prop :=
  ∃ p : G.Walk a b, 0 < p.length ∧ p.IsPath ∧ p.IsAncestrallyUnblocked C
lemma mConnected_def (G : DirectedMixedGraph V) (a b : V) (C : Set V) :
    G.MConnected a b C =
      (∃ p : G.Walk a b, 0 < p.length ∧ p.IsPath ∧ p.IsAncestrallyUnblocked C) := by rfl
@[grind =] theorem mConnected_iff {G : DirectedMixedGraph V} {a b : V} {C : Set V} :
    G.MConnected a b C ↔
      ∃ p : G.Walk a b, 0 < p.length ∧ p.IsPath ∧ p.IsAncestrallyUnblocked C := by rfl
theorem MConnected.symm {G : DirectedMixedGraph V} {a b : V} {C : Set V}
    (h : G.MConnected a b C) : G.MConnected b a C :=
  let ⟨p, hl, hp, hu⟩ := h; ⟨p.reverse, by simpa using hl, hp.reverse, hu.reverse⟩
theorem mConnected_comm {G : DirectedMixedGraph V} {a b : V} {C : Set V} :
    G.MConnected a b C ↔ G.MConnected b a C := ⟨MConnected.symm, MConnected.symm⟩
theorem MConnected.ne {G : DirectedMixedGraph V} {a b : V} {C : Set V} (h : G.MConnected a b C) :
    a ≠ b := let ⟨_, hl, hp, _⟩ := h; hp.ne_of_length_pos hl

/-- Setwise $m$-separation $(X \perp_m Y \mid Z)_G$: there exists no `Z`-active mixed walk in `G`
from a vertex in `X` to a vertex in `Y`. -/
def IsMSeparated (G : DirectedMixedGraph V) (X Y Z : Set V) : Prop :=
  ¬ ∃ x ∈ X, ∃ y ∈ Y, ∃ p : G.Walk x y, p.IsActive Z
lemma isMSeparated_def (G : DirectedMixedGraph V) (X Y Z : Set V) :
    G.IsMSeparated X Y Z = ¬ ∃ x ∈ X, ∃ y ∈ Y, ∃ p : G.Walk x y, p.IsActive Z := by rfl
@[grind =] theorem isMSeparated_iff {G : DirectedMixedGraph V} {X Y Z : Set V} :
    G.IsMSeparated X Y Z ↔ ¬ ∃ x ∈ X, ∃ y ∈ Y, ∃ p : G.Walk x y, p.IsActive Z := by rfl
@[simp] theorem isMSeparated_empty_left (G : DirectedMixedGraph V) (Y Z : Set V) :
    G.IsMSeparated ∅ Y Z := by simp [isMSeparated_iff]
@[simp] theorem isMSeparated_empty_right (G : DirectedMixedGraph V) (X Z : Set V) :
    G.IsMSeparated X ∅ Z := by simp [isMSeparated_iff]
theorem IsMSeparated.symm {G : DirectedMixedGraph V} {X Y Z : Set V} (h : G.IsMSeparated X Y Z) :
    G.IsMSeparated Y X Z := fun ⟨y, hy, x, hx, p, hp⟩ ↦ h ⟨x, hx, y, hy, p.reverse, hp.reverse⟩
theorem isMSeparated_comm {G : DirectedMixedGraph V} {X Y Z : Set V} :
    G.IsMSeparated X Y Z ↔ G.IsMSeparated Y X Z := ⟨IsMSeparated.symm, IsMSeparated.symm⟩
@[simp] theorem isMSeparated_self_iff_subset {G : DirectedMixedGraph V} {X Z : Set V} :
    G.IsMSeparated X X Z ↔ X ⊆ Z :=
  ⟨fun h x hx ↦ by_contra fun hxZ ↦ h ⟨x, hx, x, hx, .nil, Walk.isActive_nil_iff.mpr hxZ⟩,
    fun hXZ ⟨_, hx, _, _, _, hp⟩ ↦ hp.1 (hXZ hx)⟩

private lemma split_of_mem_support {G : DirectedMixedGraph V} {u v x : V} (p : G.Walk u v)
    (hx : x ∈ p.support) : ∃ (p₁ : G.Walk u x) (p₂ : G.Walk x v), p = p₁.append p₂ := by
  induction p with
  | nil => simp only [Walk.support_nil, List.mem_singleton] at hx; subst hx; exact ⟨.nil, .nil, rfl⟩
  | cons s q ih =>
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact ⟨.nil, .cons s q, rfl⟩
    · obtain ⟨q₁, q₂, rfl⟩ := ih hx'; exact ⟨.cons s q₁, q₂, rfl⟩

private lemma exists_loop_of_not_isPath {G : DirectedMixedGraph V} {u v : V} {p : G.Walk u v}
    (hp : ¬ p.IsPath) :
    ∃ (x : V) (p₁ : G.Walk u x) (l : G.Walk x x) (p₂ : G.Walk x v),
      0 < l.length ∧ p = p₁.append (l.append p₂) := by
  classical
  induction p with
  | nil => exact (hp Walk.isPath_nil).elim
  | @cons a _ _ s q ih =>
    rw [Walk.isPath_iff, Walk.support_cons, List.nodup_cons] at hp
    by_cases ha : a ∈ q.support
    · obtain ⟨q₁, q₂, rfl⟩ := split_of_mem_support q ha
      exact ⟨a, .nil, .cons s q₁, q₂, by simp, by simp⟩
    · obtain ⟨x, q₁, l, q₂, hl, rfl⟩ := ih (fun hq ↦ hp ⟨ha, hq⟩)
      exact ⟨x, .cons s q₁, l, q₂, hl, rfl⟩

private lemma initHead_or_collider_of_not_isDirected {G : DirectedMixedGraph V} {u v : V}
    {p : G.Walk u v} (hp : ¬ p.IsDirected) :
    p.hasInitHead = true ∨ ∃ m ∈ p.colliders, ReflTransGen G.directed.Adj u m := by
  induction p with
  | nil => exact (hp trivial).elim
  | @cons _ m _ s₁ q ih =>
    by_cases hs₁ : s₁.IsFwd
    · have hnq : ¬ q.IsDirected := fun hq ↦ hp ⟨hs₁, hq⟩
      cases q with
      | nil => exact (hnq trivial).elim
      | cons s₂ r =>
        rcases ih hnq with hinit | ⟨c, hc, hmc⟩
        · rw [Walk.hasInitHead_cons] at hinit
          refine .inr ⟨m, ?_, .single hs₁.adj⟩
          rw [Walk.colliders_cons_cons, hs₁.hasTermHead, hinit]; simp
        · refine .inr ⟨c, ?_, .head hs₁.adj hmc⟩
          rw [Walk.colliders_cons_cons]; split_ifs <;> simp [hc]
    · left; rw [Walk.hasInitHead_cons]
      cases hinit : s₁.hasInitHead
      · exact (hs₁ (Step.hasInitHead_eq_false_iff.mp hinit)).elim
      · rfl

private lemma isAncestrallyUnblocked_erase_loop {G : DirectedMixedGraph V} (hG : G.IsADMG)
    {C : Set V} {u x v : V} (p₁ : G.Walk u x) {l : G.Walk x x} (hl : 0 < l.length)
    (p₂ : G.Walk x v) (hp : (p₁.append (l.append p₂)).IsAncestrallyUnblocked C) :
    (p₁.append p₂).IsAncestrallyUnblocked C := by
  cases p₁ with
  | nil => exact (Walk.isSubwalk_append_right l p₂).isAncestrallyUnblocked hp
  | cons sa ra =>
    cases p₂ with
    | nil =>
      simpa using (Walk.isSubwalk_append_left (.cons sa ra) (l.append .nil)).isAncestrallyUnblocked
        hp
    | cons sb rb =>
      let q₁ : G.Walk _ x := .cons sa ra
      let q₂ : G.Walk x _ := .cons sb rb
      have hq₁ : 0 < q₁.length := by simp [q₁]
      have hq₂ : 0 < q₂.length := by simp [q₂]
      have hu₁ : q₁.IsAncestrallyUnblocked C :=
        (Walk.isSubwalk_append_left q₁ (l.append q₂)).isAncestrallyUnblocked hp
      have hu₂ : q₂.IsAncestrallyUnblocked C :=
        Walk.IsSubwalk.isAncestrallyUnblocked
          ⟨q₁.append l, .nil, by simp [q₁, q₂, Walk.append_assoc]⟩ hp
      rw [Walk.isAncestrallyUnblocked_iff, Walk.nonColliders_append hq₁ hq₂,
        Walk.colliders_append hq₁ hq₂]
      cases hcol : q₁.hasTermHead && q₂.hasInitHead
      · refine ⟨fun z hz ↦ ?_, fun z hz ↦ ?_⟩
        · simp only [Bool.false_eq_true, ↓reduceIte, List.append_assoc, List.singleton_append,
            List.mem_append, List.mem_cons] at hz
          rcases hz with hz | rfl | hz
          · exact hu₁.1 z hz
          · rcases Bool.and_eq_false_iff.mp hcol with h1 | h2
            · have hmem : z ∈ (q₁.append (l.append q₂)).nonColliders := by
                rw [Walk.nonColliders_append hq₁ (by simp; omega), h1]; simp
              exact hp.1 z hmem
            · have hp' : ((q₁.append l).append q₂).IsAncestrallyUnblocked C := by
                rwa [Walk.append_assoc]
              have hmem : z ∈ ((q₁.append l).append q₂).nonColliders := by
                rw [Walk.nonColliders_append (by simp [q₁]) hq₂, h2]; simp
              exact hp'.1 z hmem
          · exact hu₂.1 z hz
        · simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil, List.mem_append] at hz
          exact hz.elim (hu₁.2 z) (hu₂.2 z)
      · obtain ⟨ht₁, _⟩ := Bool.and_eq_true_iff.mp hcol
        refine ⟨fun z hz ↦ ?_, fun z hz ↦ ?_⟩
        · simp only [↓reduceIte, List.append_nil, List.mem_append] at hz
          exact hz.elim (hu₁.1 z) (hu₂.1 z)
        · simp only [↓reduceIte, List.append_assoc, List.singleton_append, List.mem_append,
            List.mem_cons] at hz
          rcases hz with hz | rfl | hz
          · exact hu₁.2 z hz
          · have hnd : ¬ l.IsDirected := fun hd ↦
              isADMG_iff_forall_not_transGen.mp hG z (hd.transGen hl)
            rcases initHead_or_collider_of_not_isDirected hnd with hl_init | ⟨m, hm, hzm⟩
            · have hmem : z ∈ (q₁.append (l.append q₂)).colliders := by
                rw [Walk.colliders_append hq₁ (by simp; omega),
                  Walk.hasInitHead_append_of_length_pos q₂ hl, ht₁, hl_init]; simp
              exact hp.2 z hmem
            · have hmC : m ∈ G.ancestorSet C :=
                hp.2 m (Walk.IsSubwalk.colliders_subset ⟨q₁, q₂, rfl⟩ hm)
              rw [← G.ancestorSet_idem C]
              exact mem_ancestorSet_iff_reflTransGen.mpr ⟨m, hmC, hzm⟩
          · exact hu₂.2 z hz

/-- **Richardson's Walk–Path Reduction**: in an ADMG `G`, every ancestrally unblocked walk
`p : G.Walk u v` given `C` reduces to an ancestrally unblocked path `q : G.Walk u v`. -/
theorem IsADMG.exists_isPath_isAncestrallyUnblocked {G : DirectedMixedGraph V} (hG : G.IsADMG)
    {C : Set V} {u v : V} {p : G.Walk u v} (hp : p.IsAncestrallyUnblocked C) :
    ∃ q : G.Walk u v, q.IsPath ∧ q.IsAncestrallyUnblocked C := by
  suffices ∀ (n : ℕ) {a b : V} (w : G.Walk a b), w.length ≤ n → w.IsAncestrallyUnblocked C →
      ∃ q : G.Walk a b, q.IsPath ∧ q.IsAncestrallyUnblocked C from this p.length p le_rfl hp
  intro n; induction n with
  | zero =>
    intro a b w hw hu
    cases w <;> [exact ⟨.nil, Walk.isPath_nil, hu⟩; simp at hw]
  | succ n ih =>
    intro a b w hw hu
    classical
    by_cases hpath : w.IsPath
    · exact ⟨w, hpath, hu⟩
    · obtain ⟨x, p₁, l, p₂, hl, rfl⟩ := exists_loop_of_not_isPath hpath
      exact ih (p₁.append p₂) (by simp only [Walk.length_append] at hw ⊢; omega)
        (isAncestrallyUnblocked_erase_loop hG p₁ hl p₂ hu)

/-- In an ADMG, every `Z`-active walk yields a `Z`-active path between the same endpoints. -/
theorem IsADMG.exists_isPath_isActive {G : DirectedMixedGraph V} (hG : G.IsADMG) {Z : Set V}
    {u v : V} {p : G.Walk u v} (hp : p.IsActive Z) :
    ∃ q : G.Walk u v, q.IsPath ∧ q.IsActive Z := by
  obtain ⟨q, hpath, hunb⟩ := hG.exists_isPath_isAncestrallyUnblocked hp.2.2
  exact ⟨q, hpath, hp.1, hp.2.1, hunb⟩

/-- Bridge between setwise `IsMSeparated` and pairwise `MConnected` on ADMGs for pairwise disjoint
`X`, `Y`, `Z`. -/
theorem IsADMG.isMSeparated_iff_not_mConnected {G : DirectedMixedGraph V} (hG : G.IsADMG)
    {X Y Z : Set V} (hXY : Disjoint X Y) (hXZ : Disjoint X Z) (hYZ : Disjoint Y Z) :
    G.IsMSeparated X Y Z ↔ ∀ x ∈ X, ∀ y ∈ Y, ¬ G.MConnected x y Z := by
  refine ⟨fun hsep x hx y hy ⟨p, _, _, hu⟩ ↦
    hsep ⟨x, hx, y, hy, p, hXZ.notMem_of_mem_left hx, hYZ.notMem_of_mem_left hy, hu⟩,
    fun hno ⟨x, hx, y, hy, p, hp⟩ ↦ ?_⟩
  obtain ⟨q, hpath, hact⟩ := hG.exists_isPath_isActive hp
  have hne : x ≠ y := fun heq ↦ hXY.le_bot ⟨hx, heq ▸ hy⟩
  exact hno x hx y hy ⟨q, Walk.length_pos_of_ne hne q, hpath, hact.2.2⟩

namespace Walk

/-- Canonical translation from `(pureDirected D).Walk` to `Digraph.SignedWalk D`. -/
def toSignedWalk {D : Digraph V} : ∀ {u v : V}, (pureDirected D).Walk u v → D.SignedWalk u v
  | _, _, nil => .nil
  | _, _, cons (.fwd h) p => .consFwd (pureDirected_directed D ▸ h) p.toSignedWalk
  | _, _, cons (.bwd h) p => .consBwd (pureDirected_directed D ▸ h) p.toSignedWalk
  | _, _, cons (.bidir h) _ => False.elim (by rw [pureDirected_bidirected] at h; exact h)

/-- Canonical translation from `Digraph.SignedWalk D` to `(pureDirected D).Walk`. -/
def ofSignedWalk {D : Digraph V} : ∀ {u v : V}, D.SignedWalk u v → (pureDirected D).Walk u v
  | _, _, .nil => nil
  | _, _, .consFwd h w => cons (.fwd ((pureDirected_directed D).symm ▸ h)) (ofSignedWalk w)
  | _, _, .consBwd h w => cons (.bwd ((pureDirected_directed D).symm ▸ h)) (ofSignedWalk w)

@[simp] theorem ofSignedWalk_toSignedWalk {D : Digraph V} {u v : V}
    (p : (pureDirected D).Walk u v) : ofSignedWalk p.toSignedWalk = p := by
  induction p with
  | nil => rfl
  | cons s q ih =>
    cases s with
    | fwd _ => simp [toSignedWalk, ofSignedWalk, ih]
    | bwd _ => simp [toSignedWalk, ofSignedWalk, ih]
    | bidir h => rw [pureDirected_bidirected] at h; exact h.elim

private lemma isActive_cons_bwd_iff {G : DirectedMixedGraph V} {Z : Set V} {u v w : V}
    (h : G.directed.Adj v u) (q : G.Walk v w) :
    (cons (.bwd h) q).IsActive Z ↔ u ∉ Z ∧ q.IsActive Z := by
  cases q with
  | nil => simp [isActive_iff]
  | cons s₂ r =>
    simp only [isActive_iff, isAncestrallyUnblocked_iff, nonColliders_cons_cons,
      colliders_cons_cons, Step.hasTermHead_bwd, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
      List.mem_cons, forall_eq_or_imp]
    tauto

private lemma isActive_cons_fwd_cons_fwd_iff {G : DirectedMixedGraph V} {Z : Set V}
    {u m v w : V} (h₁ : G.directed.Adj u m) (h₂ : G.directed.Adj m v) (q : G.Walk v w) :
    (cons (.fwd h₁) (cons (.fwd h₂) q)).IsActive Z ↔ u ∉ Z ∧ (cons (.fwd h₂) q).IsActive Z := by
  simp only [isActive_iff, isAncestrallyUnblocked_iff, nonColliders_cons_cons, colliders_cons_cons,
    Step.hasInitHead_fwd, Bool.and_false, Bool.false_eq_true, ↓reduceIte, List.mem_cons,
    forall_eq_or_imp]
  tauto

private lemma isActive_cons_fwd_cons_bwd_iff {G : DirectedMixedGraph V} {Z : Set V}
    {u m v w : V} (h₁ : G.directed.Adj u m) (h₂ : G.directed.Adj v m) (q : G.Walk v w) :
    (cons (.fwd h₁) (cons (.bwd h₂) q)).IsActive Z ↔
      u ∉ Z ∧ m ∈ G.ancestorSet Z ∧ q.IsActive Z := by
  cases q with
  | nil => simp [isActive_iff, isAncestrallyUnblocked_iff, and_comm]
  | cons s₃ r =>
    simp only [isActive_iff, isAncestrallyUnblocked_iff, nonColliders_cons_cons,
      colliders_cons_cons, Step.hasTermHead_fwd, Step.hasInitHead_bwd, Step.hasTermHead_bwd,
      Bool.and_self, Bool.false_and, Bool.false_eq_true, ↓reduceIte, List.mem_cons,
      forall_eq_or_imp]
    tauto

@[simp] theorem isActive_ofSignedWalk_iff {D : Digraph V} {Z : Set V} {u v : V}
    (w : D.SignedWalk u v) : (ofSignedWalk w).IsActive Z ↔ w.IsActive Z := by
  induction w using Digraph.SignedWalk.IsActive.induct with
  | case1 => simp [ofSignedWalk]
  | case2 _ _ _ => simp [ofSignedWalk, isActive_iff]
  | case3 _ _ _ _ _ _ _ ih =>
    simp only [ofSignedWalk, isActive_cons_fwd_cons_fwd_iff] at ih ⊢
    rw [ih, Digraph.SignedWalk.isActive_consFwd_consFwd]
  | case4 _ _ _ _ _ _ _ ih =>
    simp only [ofSignedWalk, isActive_cons_fwd_cons_bwd_iff, ancestorSet_eq_digraph_ancestorSet,
      pureDirected_directed, ih, Digraph.SignedWalk.isActive_consFwd_consBwd]
  | case5 _ _ _ _ _ ih =>
    simp only [ofSignedWalk, isActive_cons_bwd_iff, ih, Digraph.SignedWalk.isActive_consBwd]

end Walk

/-- On a purely directed mixed graph `pureDirected D`, $m$-separation coincides unconditionally
with Pearl's $d$-separation `D.IsDSeparated`. -/
@[simp] theorem isMSeparated_pureDirected_iff (D : Digraph V) (X Y Z : Set V) :
    (pureDirected D).IsMSeparated X Y Z ↔ D.IsDSeparated X Y Z := by
  simp only [isMSeparated_iff, Digraph.isDSeparated_iff, not_iff_not]
  exact ⟨fun ⟨x, hx, y, hy, p, hp⟩ ↦ ⟨x, hx, y, hy, p.toSignedWalk,
      by rwa [← Walk.isActive_ofSignedWalk_iff, Walk.ofSignedWalk_toSignedWalk]⟩,
    fun ⟨x, hx, y, hy, w, hw⟩ ↦ ⟨x, hx, y, hy, Walk.ofSignedWalk w,
      (Walk.isActive_ofSignedWalk_iff w).mpr hw⟩⟩

/-- In any DAG `G`, $m$-separation coincides with $d$-separation in `G.directed`. -/
theorem IsDAG.isMSeparated_iff_isDSeparated {G : DirectedMixedGraph V} (hG : G.IsDAG)
    {X Y Z : Set V} : G.IsMSeparated X Y Z ↔ G.directed.IsDSeparated X Y Z := by
  have hEq : pureDirected G.directed = G := by ext <;> simp [hG.bidirected_eq_bot]
  conv_lhs => rw [← hEq]
  exact isMSeparated_pureDirected_iff G.directed X Y Z

/-- Setwise surgical back-door criterion on `DirectedMixedGraph`: `Z` contains no descendants of
`X` and $m$-separates `X` from `Y` in `G.deleteOutEdges X`. -/
def IsBackDoorSet (G : DirectedMixedGraph V) (X Y Z : Set V) : Prop :=
  Disjoint Z (G.descendantSet X) ∧ (G.deleteOutEdges X).IsMSeparated X Y Z
lemma isBackDoorSet_def (G : DirectedMixedGraph V) (X Y Z : Set V) :
    G.IsBackDoorSet X Y Z =
      (Disjoint Z (G.descendantSet X) ∧ (G.deleteOutEdges X).IsMSeparated X Y Z) := by rfl
@[grind =] theorem isBackDoorSet_iff {G : DirectedMixedGraph V} {X Y Z : Set V} :
    G.IsBackDoorSet X Y Z ↔
      Disjoint Z (G.descendantSet X) ∧ (G.deleteOutEdges X).IsMSeparated X Y Z := by rfl
@[simp] theorem isBackDoorSet_pureDirected_iff (D : Digraph V) (X Y Z : Set V) :
    (pureDirected D).IsBackDoorSet X Y Z ↔ D.IsBackDoorSet X Y Z := by
  rw [isBackDoorSet_iff, Digraph.isBackDoorSet_iff, descendantSet_eq_digraph_descendantSet,
    pureDirected_directed, deleteOutEdges_pureDirected, isMSeparated_pureDirected_iff]

/-- Pairwise path-based back-door adjustment set `S` relative to `(x, y)` in `G`: `S` avoids
`{x, y}` and `G.strictDescendants x`, and blocks all back-door paths (`hasInitHead = true`)
from `x` to `y`. -/
def IsPairBackDoorSet (G : DirectedMixedGraph V) (x y : V) (S : Set V) : Prop :=
  S ⊆ ({x, y} : Set V)ᶜ ∧ Disjoint S (G.strictDescendants x) ∧
    ¬ ∃ p : G.Walk x y, 0 < p.length ∧ p.IsPath ∧ p.hasInitHead = true ∧
      p.IsAncestrallyUnblocked S
lemma isPairBackDoorSet_def (G : DirectedMixedGraph V) (x y : V) (S : Set V) :
    G.IsPairBackDoorSet x y S =
      (S ⊆ ({x, y} : Set V)ᶜ ∧ Disjoint S (G.strictDescendants x) ∧
        ¬ ∃ p : G.Walk x y, 0 < p.length ∧ p.IsPath ∧ p.hasInitHead = true ∧
          p.IsAncestrallyUnblocked S) := by rfl
@[simp, grind =] theorem isPairBackDoorSet_iff {G : DirectedMixedGraph V} {x y : V} {S : Set V} :
    G.IsPairBackDoorSet x y S ↔
      S ⊆ ({x, y} : Set V)ᶜ ∧ Disjoint S (G.strictDescendants x) ∧
        ¬ ∃ p : G.Walk x y, 0 < p.length ∧ p.IsPath ∧ p.hasInitHead = true ∧
          p.IsAncestrallyUnblocked S := by rfl

private def liftWalkAvoidTail {G : DirectedMixedGraph V} {x : V} :
    ∀ {u v : V} (q : G.Walk u v), x ∉ q.support → (G.deleteOutEdges {x}).Walk u v
  | _, _, .nil, _ => .nil
  | u, _, .cons (v := m) s r, hx =>
    have hxu : u ≠ x := fun h ↦ hx (h ▸ List.mem_cons_self)
    have hxr : x ∉ r.support := fun h ↦ hx (List.mem_cons_of_mem _ h)
    have hxm : m ≠ x := fun h ↦ hxr (h ▸ r.start_mem_support)
    let s' : (G.deleteOutEdges {x}).Step u m := match s with
      | .fwd h => .fwd ((G.deleteOutEdges_directed {x}).symm ▸
          (Digraph.deleteOutEdges_adj G.directed {x} u m).mpr ⟨by simpa using hxu, h⟩)
      | .bwd h => .bwd ((G.deleteOutEdges_directed {x}).symm ▸
          (Digraph.deleteOutEdges_adj G.directed {x} m u).mpr ⟨by simpa using hxm, h⟩)
      | .bidir h => .bidir ((G.deleteOutEdges_bidirected {x}).symm ▸ h)
    .cons s' (liftWalkAvoidTail r hxr)

private lemma mono_liftWalkAvoidTail {G : DirectedMixedGraph V} {x u v : V} (q : G.Walk u v)
    (hx : x ∉ q.support) : (liftWalkAvoidTail q hx).mono (G.deleteOutEdges_le {x}) = q := by
  induction q with
  | nil => rfl
  | cons s r ih =>
    simp only [liftWalkAvoidTail, Walk.mono_cons, ih]; congr 1; cases s <;> rfl

/-- **Equivalence of Pathwise and Surgical Back-Door Criteria on ADMGs**: for distinct vertices
`x ≠ y` in an ADMG `G`, `G.IsPairBackDoorSet x y S` holds iff `y ∉ S` and `G.IsBackDoorSet {x}
{y} S` holds. -/
theorem IsADMG.isPairBackDoorSet_iff_isBackDoorSet {G : DirectedMixedGraph V} (hG : G.IsADMG)
    {x y : V} (hne : x ≠ y) {S : Set V} :
    G.IsPairBackDoorSet x y S ↔ y ∉ S ∧ G.IsBackDoorSet {x} {y} S := by
  have hsub_iff : S ⊆ ({x, y} : Set V)ᶜ ↔ x ∉ S ∧ y ∉ S := by
    simp only [Set.subset_compl_iff_disjoint_right, Set.disjoint_insert_right,
      Set.disjoint_singleton_right]
  have hdesc_iff : Disjoint S (G.descendantSet {x}) ↔
      x ∉ S ∧ Disjoint S (G.strictDescendants x) := by
    rw [descendantSet_singleton, descendants_def, Set.disjoint_union_right,
      Set.disjoint_singleton_right, and_comm]
  rw [isPairBackDoorSet_iff, isBackDoorSet_iff, hsub_iff, hdesc_iff]
  refine ⟨fun ⟨⟨hxS, hyS⟩, hdisj, hnobd⟩ ↦ ⟨hyS, ⟨hxS, hdisj⟩, ?_⟩,
    fun ⟨hyS, ⟨hxS, hdisj⟩, hsep⟩ ↦ ⟨⟨hxS, hyS⟩, hdisj, ?_⟩⟩
  · rintro ⟨x', hx', y', hy', w, hw⟩
    rw [Set.mem_singleton_iff] at hx' hy'
    rcases hx'.symm with rfl; rcases hy'.symm with rfl
    have hG_del : (G.deleteOutEdges ({x} : Set V)).IsADMG := hG.deleteOutEdges {x}
    obtain ⟨q, hq_path, hq_act⟩ := hG_del.exists_isPath_isActive hw
    have hq_pos : 0 < q.length := Walk.length_pos_of_ne hne q
    have hanc : (G.deleteOutEdges {x}).ancestorSet S = G.ancestorSet S :=
      ancestorSet_deleteOutEdges_eq (hdesc_iff.mpr ⟨hxS, hdisj⟩)
    have hq_init : q.hasInitHead = true := by
      cases q with
      | nil => exact absurd hq_pos (Nat.lt_irrefl 0)
      | cons s₀ r =>
        cases s₀ with
        | fwd h =>
          have h' := (Digraph.deleteOutEdges_adj G.directed {x} x _).mp
            (G.deleteOutEdges_directed {x} ▸ h)
          exact (h'.1 (Set.mem_singleton x)).elim
        | bwd _ => rfl
        | bidir _ => rfl
    let p := q.mono (G.deleteOutEdges_le {x})
    exact hnobd ⟨p, by simpa [p] using hq_pos, hq_path.mono _, by simpa [p] using hq_init,
      ⟨by simpa [p] using hq_act.2.2.1, fun z hz ↦ hanc ▸ hq_act.2.2.2 z (by simpa [p] using hz)⟩⟩
  · rintro ⟨p, hp_pos, hp_path, hp_init, hp_unb⟩
    have hanc : (G.deleteOutEdges {x}).ancestorSet S = G.ancestorSet S :=
      ancestorSet_deleteOutEdges_eq (hdesc_iff.mpr ⟨hxS, hdisj⟩)
    cases p with
    | nil => exact absurd hp_pos (Nat.lt_irrefl 0)
    | @cons _ m _ s₀ r =>
      rw [Walk.isPath_iff, Walk.support_cons, List.nodup_cons] at hp_path
      have hxm : m ≠ x := fun h ↦ hp_path.1 (h ▸ r.start_mem_support)
      let s₀' : (G.deleteOutEdges {x}).Step x m := match s₀, hp_init with
        | .fwd _, h => Bool.noConfusion h
        | .bwd h, _ => .bwd ((G.deleteOutEdges_directed {x}).symm ▸
            (Digraph.deleteOutEdges_adj G.directed {x} m x).mpr ⟨by simpa using hxm, h⟩)
        | .bidir h, _ => .bidir ((G.deleteOutEdges_bidirected {x}).symm ▸ h)
      let p' : (G.deleteOutEdges {x}).Walk x y := .cons s₀' (liftWalkAvoidTail r hp_path.1)
      have hmono : p'.mono (G.deleteOutEdges_le {x}) = .cons s₀ r := by
        simp only [p', Walk.mono_cons, mono_liftWalkAvoidTail]; congr 1
        cases s₀ <;> [exact Bool.noConfusion hp_init; rfl; rfl]
      refine hsep ⟨x, rfl, y, rfl, p', hxS, hyS, ?_, ?_⟩
      · intro z hz; exact hp_unb.1 z (by rw [← hmono, Walk.nonColliders_mono]; exact hz)
      · intro z hz; rw [hanc]; exact hp_unb.2 z (by rw [← hmono, Walk.colliders_mono]; exact hz)

/-- The canonical three-vertex mixed Berkson collider ADMG $0 \to 2 \leftrightarrow 1$ on `Fin 3`,
an ADMG (and not a DAG) in which `{0}` and `{1}` are $m$-separated given `∅` and $m$-connected
given `{2}`. -/
def berksonColliderADMGFinThree : DirectedMixedGraph (Fin 3) where
  directed := ⟨fun u v ↦ u = 0 ∧ v = 2⟩
  bidirected :=
    { Adj := fun u v ↦ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1)
      symm := ⟨fun _ _ h ↦ h.symm.imp And.symm And.symm⟩
      loopless := ⟨fun v h ↦ by
        rcases h with ⟨rfl, h'⟩ | ⟨h', rfl⟩ <;> exact absurd h' (by decide)⟩ }

@[simp, grind =] theorem berksonColliderADMGFinThree_directed_adj (u v : Fin 3) :
    berksonColliderADMGFinThree.directed.Adj u v ↔ u = 0 ∧ v = 2 := by rfl
@[simp, grind =] theorem berksonColliderADMGFinThree_bidirected_adj (u v : Fin 3) :
    berksonColliderADMGFinThree.bidirected.Adj u v ↔ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) := by rfl

/-- `berksonColliderADMGFinThree` is an ADMG and not a DAG. -/
theorem isADMG_berksonColliderADMGFinThree :
    berksonColliderADMGFinThree.IsADMG ∧ ¬ berksonColliderADMGFinThree.IsDAG := by
  rw [isADMG_iff_forall_not_transGen]
  refine ⟨fun v hv ↦ ?_, fun h ↦ ?_⟩
  · have hstep :
        ∀ {a b : Fin 3}, TransGen berksonColliderADMGFinThree.directed.Adj a b → a < b := by
      intro a b ht; induction ht with
      | single hadj => rcases hadj with ⟨rfl, rfl⟩; decide
      | tail _ hadj ih => rcases hadj with ⟨rfl, rfl⟩; exact ih.trans (by decide)
    exact lt_irrefl v (hstep hv)
  · have hadj : berksonColliderADMGFinThree.bidirected.Adj 1 2 := .inl ⟨rfl, rfl⟩
    rw [h.bidirected_eq_bot] at hadj; exact hadj

/-- On `berksonColliderADMGFinThree` ($0 \to 2 \leftrightarrow 1$), `{0}` and `{1}` are
$m$-separated given `∅`. -/
theorem isMSeparated_berksonColliderADMGFinThree_empty :
    berksonColliderADMGFinThree.IsMSeparated {0} {1} ∅ := by
  rintro ⟨x, hx, y, hy, w, hw⟩
  rw [Set.mem_singleton_iff] at hx hy; subst hx hy
  obtain ⟨p, hp_path, hp⟩ := isADMG_berksonColliderADMGFinThree.1.exists_isPath_isActive hw
  cases p with
  | cons s₁ q =>
    cases s₁ with
    | fwd h₁ =>
      rcases (berksonColliderADMGFinThree_directed_adj 0 _).mp h₁ with ⟨_, rfl⟩
      cases q with
      | cons s₂ r =>
        have hcol : (2 : Fin 3) ∈ berksonColliderADMGFinThree.ancestorSet ∅ := by
          cases s₂ with
          | fwd h₂ => rcases (berksonColliderADMGFinThree_directed_adj 2 _).mp h₂ with ⟨h, _⟩
                      exact absurd h (by decide)
          | bwd _ => exact hp.2.2.2 2 (by simp)
          | bidir _ => exact hp.2.2.2 2 (by simp)
        simp at hcol
    | bwd h₁ => rcases (berksonColliderADMGFinThree_directed_adj _ 0).mp h₁ with ⟨_, h⟩
                exact absurd h (by decide)
    | bidir h₁ =>
      rcases (berksonColliderADMGFinThree_bidirected_adj 0 _).mp h₁ with ⟨h, _⟩ | ⟨h, _⟩ <;>
        exact absurd h (by decide)

/-- **Berkson's mixed collider activation**: on `berksonColliderADMGFinThree`
($0 \to 2 \leftrightarrow 1$), conditioning on `{2}` activates the mixed collider path from `0` to
`1`, so `MConnected 0 1 {2}` holds and `{0}` and `{1}` are not $m$-separated given `{2}`. -/
theorem not_isMSeparated_berksonColliderADMGFinThree_singleton :
    berksonColliderADMGFinThree.MConnected 0 1 {2} ∧
      ¬ berksonColliderADMGFinThree.IsMSeparated {0} {1} {2} := by
  let s₁ : berksonColliderADMGFinThree.Step 0 2 :=
    .fwd ((berksonColliderADMGFinThree_directed_adj 0 2).mpr ⟨rfl, rfl⟩)
  let s₂ : berksonColliderADMGFinThree.Step 2 1 :=
    .bidir ((berksonColliderADMGFinThree_bidirected_adj 2 1).mpr (.inr ⟨rfl, rfl⟩))
  let p : berksonColliderADMGFinThree.Walk 0 1 := .cons s₁ (.single s₂)
  have hp_path : p.IsPath := by rw [Walk.isPath_iff]; decide
  have hp_unb : p.IsAncestrallyUnblocked {2} :=
    ⟨by simp [p, Walk.single, s₁, s₂], fun z hz ↦ by
      simp only [p, Walk.single, s₁, s₂, Walk.colliders_cons_cons, Walk.colliders_cons_nil,
        Step.hasTermHead_fwd, Step.hasInitHead_bidir, Bool.and_self, ↓reduceIte,
        List.mem_singleton] at hz
      subst hz; exact berksonColliderADMGFinThree.subset_ancestorSet {2} rfl⟩
  exact ⟨⟨p, by simp [p], hp_path, hp_unb⟩,
    fun hsep ↦ hsep ⟨0, rfl, 1, rfl, p, by decide, by decide, hp_unb⟩⟩

end MSeparationAndBackDoor

end DirectedMixedGraph
end Statistics
