module

public import PaperLib.Probability.RandomWalk.ElectricalNetwork.CommuteTime
public import PaperLib.Probability.RandomWalk.GamblerRuin.HitBefore

import PaperLib.Probability.CoveringHittingTimes.TailBounds

/-!
# Loop-Erased Random Walks, Killed Green Reversibility, and Boundary Edge Probabilities

Chronological (forward) loop erasure on finite vertex lists, graph walks, and discrete-time sample
trajectories, together with killed Green-function reversibility and explicit start-incident and
target-incident boundary edge-traversal probabilities for loop-erased random walks on finite
reversible conductance networks, accompanied by `[Nontrivial]` witnesses on `Fin 3`.

## Main declarations

* `List.loopEraseStep`, `List.loopErase`, `List.nodup_loopErase`, `List.head?_loopErase`,
  `List.getLast?_loopErase`, `List.Nodup.loopErase_eq`, `List.loopErase_loopErase`,
  `List.isChain_loopErase`: chronological list loop erasure and its `Nodup`/endpoint/chain API.
* `SimpleGraph.Walk.loopErase`, `SimpleGraph.Walk.support_loopErase`,
  `SimpleGraph.Walk.isPath_loopErase`, `SimpleGraph.Walk.IsPath.loopErase_eq`: chronological loop
  erasure of graph walks into simple paths.
* `ProbabilityTheory.listEdgeSet`, `ProbabilityTheory.loopErasedTrajectory`,
  `ProbabilityTheory.loopErasedEdges`, `ProbabilityTheory.measurableSet_loopErasedTrajectory_mem`,
  `ProbabilityTheory.measurableSet_mem_loopErasedEdges`,
  `ProbabilityTheory.exists_isPath_loopErasedEdges`,
  `ProbabilityTheory.start_edge_mem_loopErasedEdges_iff`,
  `ProbabilityTheory.target_edge_mem_loopErasedEdges_iff`: stopped loop-erased trajectories, edge
  sets, product-`σ`-algebra measurability, and boundary edge characterizations.
* `ProbabilityTheory.killed_green_reversibility`,
  `ProbabilityTheory.killed_green_reversibility_div`,
  `ProbabilityTheory.start_edge_loopErasedEdges_prob`,
  `ProbabilityTheory.target_edge_loopErasedEdges_prob_eq_div_escape`,
  `ProbabilityTheory.target_edge_loopErasedEdges_prob`: killed Green reversibility and boundary LERW
  edge-traversal probability identities on finite conductance networks.
* `List.loopErase_fin_three_witness`, `ProbabilityTheory.loopErasedEdges_fin_three_witness`,
  `SimpleGraph.start_edge_loopErasedEdges_prob_pathGraph_three`,
  `SimpleGraph.start_edge_loopErasedEdges_prob_top_fin_three`: `[Nontrivial]` positive and negative
  `Fin 3` witnesses.
-/

public section

open MeasureTheory ProbabilityTheory Set
open TauCeti.Probability
open scoped ENNReal NNReal

/-! ### 1. Chronological (Forward) Loop Erasure on Finite Lists and Trajectories -/

namespace List

section LoopEraseChainHelper

private lemma isChain_take {α : Type*} (R : α → α → Prop) :
    ∀ (l : List α) (n : ℕ), l.IsChain R → (l.take n).IsChain R
  | [], _, _ => by simp
  | [_], 0, _ | [_], _ + 1, _ | _ :: _ :: _, 0, _ | _ :: _ :: _, 1, _ => by simp
  | _ :: b :: t, n + 2, h => .cons_cons h.rel (isChain_take R (b :: t) (n + 1) h.of_cons)

end LoopEraseChainHelper

section LoopErase

variable {α : Type*} [DecidableEq α]

/-- One chronological (left-to-right) loop-erasure step: appending `x` to a duplicate-free prefix
`p` truncates `p` at the first occurrence of `x` (`p.take (p.idxOf x + 1)`) if `x ∈ p`, and appends
`[x]` otherwise. -/
def loopEraseStep (p : List α) (x : α) : List α :=
  if x ∈ p then p.take (p.idxOf x + 1) else p ++ [x]

/-- Definitional expansion of `List.loopEraseStep`. -/
theorem loopEraseStep_def (p : List α) (x : α) :
    loopEraseStep p x = if x ∈ p then p.take (p.idxOf x + 1) else p ++ [x] := by
  unfold loopEraseStep; rfl

/-- When `x ∈ p`, `loopEraseStep p x` truncates `p` right after the first occurrence of `x`. -/
@[simp, grind =]
theorem loopEraseStep_of_mem {p : List α} {x : α} (hx : x ∈ p) :
    loopEraseStep p x = p.take (p.idxOf x + 1) := by
  rw [loopEraseStep_def, ite_eq_left hx]

/-- When `x ∉ p`, `loopEraseStep p x` appends `x` at the end of `p`. -/
@[simp, grind =]
theorem loopEraseStep_of_notMem {p : List α} {x : α} (hx : x ∉ p) :
    loopEraseStep p x = p ++ [x] := by
  rw [loopEraseStep_def, ite_eq_right hx]

/-- **Chronological (forward) loop erasure** of a finite list `l : List α`: processes `l` from left
to right via `l.foldl loopEraseStep []`, erasing every cycle as soon as a vertex is revisited. -/
def loopErase (l : List α) : List α := l.foldl loopEraseStep []

/-- Definitional expansion of `List.loopErase`. -/
theorem loopErase_def (l : List α) : loopErase l = l.foldl loopEraseStep [] := by
  unfold loopErase; rfl

/-- Loop erasure of the empty list is empty. -/
@[simp, grind =]
theorem loopErase_nil : loopErase ([] : List α) = [] := by
  rw [loopErase_def]; rfl

/-- Loop erasure of a singleton list `[x]` is `[x]`. -/
@[simp, grind =]
theorem loopErase_singleton (x : α) : loopErase [x] = [x] := by
  rw [loopErase_def, foldl_cons, foldl_nil, loopEraseStep_def]; simp

/-- Loop-erasing `l ++ [x]` applies one chronological `loopEraseStep` to `loopErase l`. -/
theorem loopErase_append_singleton (l : List α) (x : α) :
    loopErase (l ++ [x]) = loopEraseStep (loopErase l) x := by
  rw [loopErase_def, foldl_append, foldl_cons, foldl_nil, ← loopErase_def]

/-- A single chronological loop-erasure step never produces the empty list. -/
theorem loopEraseStep_ne_nil (p : List α) (x : α) : loopEraseStep p x ≠ [] := by
  by_cases hx : x ∈ p
  · rw [loopEraseStep_of_mem hx, ne_eq, take_eq_nil_iff]
    exact not_or.mpr ⟨Nat.succ_ne_zero _, ne_nil_of_mem hx⟩
  · rw [loopEraseStep_of_notMem hx]; exact append_ne_nil_of_right_ne_nil p (cons_ne_nil x [])

/-- `loopErase l` is empty if and only if `l` is empty. -/
@[simp, grind =]
theorem loopErase_eq_nil_iff {l : List α} : loopErase l = [] ↔ l = [] := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l x _ =>
    rw [loopErase_append_singleton]
    exact iff_of_false (loopEraseStep_ne_nil _ _)
      (append_ne_nil_of_right_ne_nil l (cons_ne_nil x []))

/-- Nonempty lists remain nonempty after chronological loop erasure. -/
theorem loopErase_ne_nil_of_ne_nil {l : List α} (hl : l ≠ []) : loopErase l ≠ [] :=
  mt loopErase_eq_nil_iff.mp hl

/-- `loopEraseStep` preserves duplicate-freeness (`Nodup`). -/
theorem loopEraseStep_nodup {p : List α} (hp : p.Nodup) (x : α) :
    (loopEraseStep p x).Nodup := by
  by_cases hx : x ∈ p
  · rw [loopEraseStep_of_mem hx]; exact hp.take
  · rw [loopEraseStep_of_notMem hx, nodup_append]
    exact ⟨hp, nodup_singleton x, fun a ha b hb hab ↦ hx ((hab.trans (mem_singleton.mp hb)) ▸ ha)⟩

/-- Forward loop erasure always produces a duplicate-free (`Nodup`) list. -/
@[simp]
theorem nodup_loopErase (l : List α) : (loopErase l).Nodup := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l x ih => rw [loopErase_append_singleton]; exact loopEraseStep_nodup ih x

/-- Every element of `loopEraseStep p x` belongs to `p` or equals `x`. -/
theorem mem_loopEraseStep_subset (p : List α) (x : α) :
    ∀ y ∈ loopEraseStep p x, y ∈ p ∨ y = x := fun y hy ↦ by
  by_cases hx : x ∈ p
  · rw [loopEraseStep_of_mem hx] at hy; exact Or.inl (mem_of_mem_take hy)
  · rwa [loopEraseStep_of_notMem hx, mem_append, mem_singleton] at hy

/-- Every element of `loopErase l` already belonged to `l`. -/
theorem loopErase_subset (l : List α) : loopErase l ⊆ l := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l x ih =>
    intro y hy; rw [loopErase_append_singleton] at hy; rw [mem_append, mem_singleton]
    exact (mem_loopEraseStep_subset _ _ y hy).imp (fun h ↦ ih h) id

/-- If `p` is nonempty, `loopEraseStep p x` preserves `p.head?`. -/
theorem head?_loopEraseStep {p : List α} (hp : p ≠ []) (x : α) :
    (loopEraseStep p x).head? = p.head? := by
  cases p with
  | nil => exact absurd rfl hp
  | cons a q => by_cases hx : x ∈ a :: q <;> simp [hx]

/-- `loopEraseStep p x` always ends with `x` (`getLast? = some x`). -/
theorem getLast?_loopEraseStep (p : List α) (x : α) :
    (loopEraseStep p x).getLast? = some x := by
  by_cases hx : x ∈ p
  · rw [loopEraseStep_of_mem hx]
    have hlt : p.idxOf x < p.length := idxOf_lt_length_of_mem hx
    have hne : p.take (p.idxOf x + 1) ≠ [] := by
      rw [ne_eq, take_eq_nil_iff]; exact not_or.mpr ⟨Nat.succ_ne_zero _, ne_nil_of_mem hx⟩
    rw [getLast?_eq_some_getLast hne, getLast_eq_getElem]
    simp [length_take_of_le (Nat.succ_le_of_lt hlt), getElem_take, getElem_idxOf hlt]
  · rw [loopEraseStep_of_notMem hx, getLast?_concat]

/-- Nonempty lists have both their first (`head?`) and last (`getLast?`) vertices preserved by
`List.loopErase`. -/
theorem head?_and_getLast?_loopErase {l : List α} (hl : l ≠ []) :
    (loopErase l).head? = l.head? ∧ (loopErase l).getLast? = l.getLast? := by
  induction l using List.reverseRecOn with
  | nil => exact absurd rfl hl
  | append_singleton l x ih =>
    rw [loopErase_append_singleton, getLast?_loopEraseStep, getLast?_concat]
    refine ⟨?_, rfl⟩
    rcases eq_or_ne l [] with rfl | hne
    · simp [loopEraseStep]
    · rw [head?_loopEraseStep (loopErase_ne_nil_of_ne_nil hne), (ih hne).1,
        head?_append_of_ne_nil _ hne]

/-- Chronological loop erasure preserves `head?` for every list `l`. -/
@[simp, grind =]
theorem head?_loopErase (l : List α) : (loopErase l).head? = l.head? := by
  rcases eq_or_ne l [] with rfl | hl; · simp
  exact (head?_and_getLast?_loopErase hl).1

/-- Chronological loop erasure preserves `getLast?` for every list `l`. -/
@[simp, grind =]
theorem getLast?_loopErase (l : List α) : (loopErase l).getLast? = l.getLast? := by
  rcases eq_or_ne l [] with rfl | hl; · simp
  exact (head?_and_getLast?_loopErase hl).2

/-- A duplicate-free (`Nodup`) list is fixed by `List.loopErase`. -/
theorem Nodup.loopErase_eq {l : List α} (hl : l.Nodup) : loopErase l = l := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l x ih =>
    rw [nodup_append] at hl
    have hxl : x ∉ loopErase l := fun hx ↦
      hl.2.2 x (loopErase_subset l hx) x (mem_singleton_self x) rfl
    rw [loopErase_append_singleton, loopEraseStep_of_notMem hxl, ih hl.1]

/-- Loop erasure is idempotent. -/
@[simp, grind =]
theorem loopErase_loopErase (l : List α) : loopErase (loopErase l) = loopErase l :=
  (nodup_loopErase l).loopErase_eq

/-- Chronological loop erasure preserves any step relation `List.IsChain R`: whenever every
consecutive pair in `l` satisfies `R`, every consecutive pair in `l.loopErase` also satisfies `R`.
-/
theorem isChain_loopErase {R : α → α → Prop} {l : List α} (hl : l.IsChain R) :
    (loopErase l).IsChain R := by
  induction l using List.reverseRecOn with
  | nil => exact .nil
  | append_singleton l x ih =>
    rw [isChain_append] at hl; have ih' := ih hl.1; rw [loopErase_append_singleton]
    by_cases hx : x ∈ loopErase l
    · rw [loopEraseStep_of_mem hx]; exact isChain_take R _ _ ih'
    · rw [loopEraseStep_of_notMem hx, isChain_append]
      exact ⟨ih', .singleton x, fun y hy z hz ↦ hl.2.2 y (by rwa [← getLast?_loopErase]) z hz⟩

end LoopErase

end List

namespace SimpleGraph

namespace Walk

section LoopEraseWalk

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

/-- **Chronological loop erasure of a graph walk**: loop-erasing `w.support` produces a walk
between the same endpoints `u` and `v`. -/
def loopErase {u v : V} (w : G.Walk u v) : G.Walk u v :=
  let hne : w.support.loopErase ≠ [] := List.loopErase_ne_nil_of_ne_nil w.support_ne_nil
  (Walk.ofSupport w.support.loopErase hne (List.isChain_loopErase w.isChain_adj_support)).copy
    (by
      have h := List.head?_loopErase w.support
      rw [List.head?_eq_some_head hne, List.head?_eq_some_head w.support_ne_nil,
        Option.some.injEq, w.head_support] at h; exact h)
    (by
      have h := List.getLast?_loopErase w.support
      rw [List.getLast?_eq_some_getLast hne, List.getLast?_eq_some_getLast w.support_ne_nil,
        Option.some.injEq, w.getLast_support] at h; exact h)

/-- Definitional support identity for `SimpleGraph.Walk.loopErase`. -/
@[simp, grind =]
theorem support_loopErase {u v : V} (w : G.Walk u v) :
    w.loopErase.support = w.support.loopErase := by simp [loopErase]

/-- Chronological loop erasure of any walk `w : G.Walk u v` is a simple path (`IsPath`). -/
@[simp]
theorem isPath_loopErase {u v : V} (w : G.Walk u v) : w.loopErase.IsPath :=
  Walk.IsPath.mk' (by rw [support_loopErase]; exact List.nodup_loopErase _)

/-- If `w` is already a simple path, chronological loop erasure leaves `w` unchanged. -/
theorem IsPath.loopErase_eq {u v : V} {w : G.Walk u v} (hw : w.IsPath) : w.loopErase = w :=
  Walk.ext_support (by rw [support_loopErase, hw.support_nodup.loopErase_eq])

end LoopEraseWalk

end Walk

end SimpleGraph

namespace ProbabilityTheory

section ListEdgeSet

/-- The **unordered edge set** `listEdgeSet l : Set (Sym2 V)` traversed by consecutive vertices of
a vertex list `l : List V`. -/
def listEdgeSet {V : Type*} (l : List V) : Set (Sym2 V) :=
  {e | e ∈ List.zipWith (s(·, ·)) l l.tail}

/-- Definitional expansion of `ProbabilityTheory.listEdgeSet`. -/
theorem listEdgeSet_def {V : Type*} (l : List V) :
    listEdgeSet l = {e | e ∈ List.zipWith (s(·, ·)) l l.tail} := by unfold listEdgeSet; rfl

/-- Membership characterization for `listEdgeSet l`. -/
@[simp, grind =]
theorem mem_listEdgeSet_iff {V : Type*} {l : List V} {e : Sym2 V} :
    e ∈ listEdgeSet l ↔ e ∈ List.zipWith (s(·, ·)) l l.tail := by
  rw [listEdgeSet_def]; rfl

/-- The empty list has no traversed edges. -/
@[simp, grind =]
theorem listEdgeSet_nil {V : Type*} : listEdgeSet ([] : List V) = ∅ := by ext; simp [listEdgeSet]

/-- A singleton vertex list `[x]` has no traversed edges. -/
@[simp, grind =]
theorem listEdgeSet_singleton {V : Type*} (x : V) : listEdgeSet [x] = ∅ := by
  ext; simp [listEdgeSet]

/-- Prepending `x` before `y :: t` inserts `s(x, y)` into `listEdgeSet (y :: t)`. -/
@[simp, grind =]
theorem listEdgeSet_cons_cons {V : Type*} (x y : V) (t : List V) :
    listEdgeSet (x :: y :: t) = insert s(x, y) (listEdgeSet (y :: t)) := by ext; simp [listEdgeSet]

/-- Appending `x` to a nonempty list `p` inserts `s(p.getLast hp, x)` into `listEdgeSet p`. -/
theorem listEdgeSet_append_singleton {V : Type*} (p : List V) (hp : p ≠ []) (x : V) :
    listEdgeSet (p ++ [x]) = insert s(p.getLast hp, x) (listEdgeSet p) := by
  induction p with
  | nil => exact absurd rfl hp
  | cons a r ih =>
    cases r with
    | nil => simp
    | cons b t =>
      change listEdgeSet (a :: b :: (t ++ [x])) = _
      rw [listEdgeSet_cons_cons, listEdgeSet_cons_cons]
      have ih' := ih (List.cons_ne_nil b t); change listEdgeSet (b :: (t ++ [x])) = _ at ih'
      rw [ih', Set.insert_comm]; simp

private lemma mem_of_mem_listEdgeSet {V : Type*} :
    ∀ {l : List V} {u v : V}, s(u, v) ∈ listEdgeSet l → u ∈ l ∧ v ∈ l
  | [], _, _, h | [_], _, _, h => by simp at h
  | a :: b :: t, u, v, h => by
    rw [listEdgeSet_cons_cons, Set.mem_insert_iff] at h
    rcases h with heq | htail
    · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨by simp, by simp⟩
    · obtain ⟨hu, hv⟩ := mem_of_mem_listEdgeSet htail
      exact ⟨List.mem_cons_of_mem a hu, List.mem_cons_of_mem a hv⟩

private lemma range_succ_map_isChain {V : Type*} {G : SimpleGraph V} {ω : ℕ → V} {m : ℕ}
    (hstep : ∀ k < m, G.Adj (ω k) (ω (k + 1))) :
    ((List.range (m + 1)).map ω).IsChain G.Adj := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.isChain_append]
    refine ⟨ih fun j hj ↦ hstep j (Nat.lt_succ_of_lt hj), .singleton _, fun x hx y hy ↦ ?_⟩
    rw [List.getLast?_map, List.getLast?_range] at hx
    exact (show ω k = x by simpa using hx) ▸ (show ω (k + 1) = y by simpa using hy) ▸
      hstep k (Nat.lt_succ_self k)

private lemma listEdgeSet_support {V : Type*} {G : SimpleGraph V} {u v : V} (p : G.Walk u v) :
    listEdgeSet p.support = p.edgeSet := by
  ext; rw [mem_listEdgeSet_iff, SimpleGraph.Walk.mem_edgeSet,
    SimpleGraph.Walk.edges_eq_zipWith_support]

private lemma mem_listEdgeSet_of_nodup_head {V : Type*} {l : List V} (hl : l.Nodup)
    (hne : l ≠ []) {u : V} (hu : u ≠ l.head hne) :
    s(l.head hne, u) ∈ listEdgeSet l ↔ ∃ t, l = l.head hne :: u :: t := by
  cases l with
  | nil => exact absurd rfl hne
  | cons a r =>
    have hhead : (a :: r).head hne = a := rfl; rw [hhead] at hu ⊢
    refine ⟨fun hmem ↦ ?_, fun ⟨t, ht⟩ ↦ ?_⟩
    · cases r with
      | nil => simp at hmem
      | cons b t =>
        rw [listEdgeSet_cons_cons, Set.mem_insert_iff] at hmem
        rcases hmem with heq | htail
        · rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨_, h2⟩; · exact ⟨t, rfl⟩
          exact absurd h2 hu
        · exact ((List.nodup_cons.mp hl).1 (mem_of_mem_listEdgeSet htail).1).elim
    · cases r with
      | nil => simp at ht
      | cons b t' => injection ht with _ hbt; injection hbt with hbu _; subst hbu; simp

private lemma mem_listEdgeSet_of_nodup_getLast {V : Type*} {l : List V} (hl : l.Nodup)
    (hne : l ≠ []) {u : V} (hu : u ≠ l.getLast hne) :
    s(u, l.getLast hne) ∈ listEdgeSet l ↔
      ∃ init : List V, ∃ hinit : init ≠ [],
        l = init ++ [l.getLast hne] ∧ init.getLast hinit = u := by
  induction l using List.reverseRecOn with
  | nil => exact absurd rfl hne
  | append_singleton p z _ =>
    rcases eq_or_ne p [] with rfl | hp; · simp
    have hlast : (p ++ [z]).getLast hne = z := List.getLast_concat
    rw [hlast] at hu ⊢; rw [listEdgeSet_append_singleton p hp z, Set.mem_insert_iff]
    refine ⟨fun hmem ↦ ?_, fun ⟨init, hinit, heq, hlast_u⟩ ↦ ?_⟩
    · rcases hmem with heq | htail
      · rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩; · exact ⟨p, hp, rfl, h1.symm⟩
        exact absurd h1 hu
      · rw [List.nodup_append] at hl
        exact (hl.2.2 z (mem_of_mem_listEdgeSet htail).2 z (List.mem_singleton_self z) rfl).elim
    · have hp_eq : p = init := List.append_inj_left' heq rfl; subst hp_eq
      exact Or.inl (by rw [hlast_u])

end ListEdgeSet

section LoopErasedTrajectory

/-- **Chronological loop-erased trajectory** of a discrete-time path `ω : ℕ → V` stopped at the
first entrance time into `{F}`: returns `[]` if `ω` never hits `F`, and returns
`((List.range (m + 1)).map ω).loopErase` when
`Function.hittingAfter ω {F} 0 = (m : WithTop ℕ)`. -/
noncomputable def loopErasedTrajectory {V : Type*} [DecidableEq V] (F : V) (ω : ℕ → V) : List V :=
  WithTop.recTopCoe [] (fun m ↦ ((List.range (m + 1)).map ω).loopErase)
    (Function.hittingAfter ω {F} 0)

/-- Definitional expansion of `ProbabilityTheory.loopErasedTrajectory`. -/
theorem loopErasedTrajectory_def {V : Type*} [DecidableEq V] (F : V) (ω : ℕ → V) :
    loopErasedTrajectory F ω =
      WithTop.recTopCoe [] (fun m ↦ ((List.range (m + 1)).map ω).loopErase)
        (Function.hittingAfter ω {F} 0) := by
  unfold loopErasedTrajectory; rfl

/-- When `ω` never visits `F` (`Function.hittingAfter ω {F} 0 = ⊤`), `loopErasedTrajectory F ω`
is `[]`. -/
theorem loopErasedTrajectory_of_eq_top {V : Type*} [DecidableEq V] {F : V} {ω : ℕ → V}
    (h : Function.hittingAfter ω {F} 0 = ⊤) : loopErasedTrajectory F ω = [] := by
  rw [loopErasedTrajectory_def, h]; rfl

/-- When `ω` first visits `F` at finite time `m`, `loopErasedTrajectory F ω` equals
`((List.range (m + 1)).map ω).loopErase`. -/
theorem loopErasedTrajectory_of_eq_coe {V : Type*} [DecidableEq V] {F : V} {ω : ℕ → V} {m : ℕ}
    (h : Function.hittingAfter ω {F} 0 = (m : WithTop ℕ)) :
    loopErasedTrajectory F ω = ((List.range (m + 1)).map ω).loopErase := by
  rw [loopErasedTrajectory_def, h]; rfl

/-- Every stopped loop-erased trajectory is duplicate-free (`Nodup`). -/
@[simp]
theorem nodup_loopErasedTrajectory {V : Type*} [DecidableEq V] (F : V) (ω : ℕ → V) :
    (loopErasedTrajectory F ω).Nodup := by
  rw [loopErasedTrajectory_def]
  induction Function.hittingAfter ω {F} 0 using WithTop.recTopCoe with
  | top => simp
  | coe m => exact List.nodup_loopErase _

/-- **Chronological loop-erased edge set** of a trajectory `ω : ℕ → V` stopped at `{F}`: the set
of unordered edges `s(a, b)` appearing as consecutive steps of `loopErasedTrajectory F ω`. -/
noncomputable def loopErasedEdges {V : Type*} [DecidableEq V] (F : V) (ω : ℕ → V) : Set (Sym2 V) :=
  listEdgeSet (loopErasedTrajectory F ω)

/-- Definitional expansion of `ProbabilityTheory.loopErasedEdges`. -/
theorem loopErasedEdges_def {V : Type*} [DecidableEq V] (F : V) (ω : ℕ → V) :
    loopErasedEdges F ω = listEdgeSet (loopErasedTrajectory F ω) := by
  unfold loopErasedEdges; rfl

/-- Membership characterization for `loopErasedEdges F ω`. -/
@[simp, grind =]
theorem mem_loopErasedEdges_iff {V : Type*} [DecidableEq V] {F : V} {ω : ℕ → V} {e : Sym2 V} :
    e ∈ loopErasedEdges F ω ↔
      e ∈ List.zipWith (s(·, ·)) (loopErasedTrajectory F ω) (loopErasedTrajectory F ω).tail := by
  rw [loopErasedEdges_def, mem_listEdgeSet_iff]

/-- When `ω` never visits `F`, `loopErasedEdges F ω` is empty. -/
theorem loopErasedEdges_of_eq_top {V : Type*} [DecidableEq V] {F : V} {ω : ℕ → V}
    (h : Function.hittingAfter ω {F} 0 = ⊤) : loopErasedEdges F ω = ∅ := by
  rw [loopErasedEdges_def, loopErasedTrajectory_of_eq_top h, listEdgeSet_nil]

/-- When `ω` first visits `F` at finite time `m`, `loopErasedEdges F ω` is the unordered edge set of
`((List.range (m + 1)).map ω).loopErase`. -/
theorem loopErasedEdges_of_eq_coe {V : Type*} [DecidableEq V] {F : V} {ω : ℕ → V} {m : ℕ}
    (h : Function.hittingAfter ω {F} 0 = (m : WithTop ℕ)) :
    loopErasedEdges F ω = listEdgeSet (((List.range (m + 1)).map ω).loopErase) := by
  rw [loopErasedEdges_def, loopErasedTrajectory_of_eq_coe h]

/-- For every subset `S : Set (List V)` of finite vertex lists, `{ω | loopErasedTrajectory F ω ∈ S}`
is measurable in the product `σ`-algebra on `ℕ → V` when `V` is countable with measurable
singletons. -/
theorem measurableSet_loopErasedTrajectory_mem {V : Type*} [DecidableEq V] [MeasurableSpace V]
    [Countable V] [MeasurableSingletonClass V] (F : V) (S : Set (List V)) :
    MeasurableSet {ω : ℕ → V | loopErasedTrajectory F ω ∈ S} := by
  classical
  let τ : (ℕ → V) → WithTop ℕ := fun ω ↦ Function.hittingAfter ω {F} 0
  have hτ : Measurable τ := measurable_hittingAfter_coord (measurableSet_singleton F) 0
  have hpart : {ω : ℕ → V | loopErasedTrajectory F ω ∈ S} =
      ((if ([] : List V) ∈ S then {ω | τ ω = ⊤} else ∅) ∪
        ⋃ m : ℕ, {ω | τ ω = (m : WithTop ℕ)} ∩
          {ω | ((List.range (m + 1)).map ω).loopErase ∈ S}) := by
    ext ω; simp only [mem_union, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
    cases hω : τ ω with
    | top =>
      rw [loopErasedTrajectory_of_eq_top hω]; by_cases hnil : ([] : List V) ∈ S <;> simp [hnil, hω]
    | coe m =>
      rw [loopErasedTrajectory_of_eq_coe hω]
      refine ⟨fun hS ↦ Or.inr ⟨m, rfl, hS⟩, ?_⟩
      rintro (h1 | ⟨k, hk, hS⟩)
      · by_cases hnil : ([] : List V) ∈ S <;> simp [hnil, hω] at h1
      · exact WithTop.coe_inj.mp hk ▸ hS
  rw [hpart]
  refine MeasurableSet.union ?_ (MeasurableSet.iUnion fun m ↦ ?_)
  · by_cases hnil : ([] : List V) ∈ S
    · simp only [hnil, ↓reduceIte]; exact (measurableSet_singleton (⊤ : WithTop ℕ)).preimage hτ
    · simp only [hnil, ↓reduceIte, MeasurableSet.empty]
  · refine ((measurableSet_singleton (m : WithTop ℕ)).preimage hτ).inter ?_
    let proj : (ℕ → V) → (Fin (m + 1) → V) := fun ω i ↦ ω i.val
    let g : (Fin (m + 1) → V) → List V := fun u ↦ ((List.finRange (m + 1)).map u).loopErase
    have heq : (fun ω : ℕ → V ↦ ((List.range (m + 1)).map ω).loopErase) = g ∘ proj := by
      funext ω; simp only [Function.comp_apply, g, proj, ← List.map_coe_finRange_eq_range,
        List.map_map]; rfl
    change MeasurableSet ((fun ω : ℕ → V ↦ ((List.range (m + 1)).map ω).loopErase) ⁻¹' S)
    rw [heq]; exact (Set.to_countable (g ⁻¹' S)).measurableSet.preimage (by fun_prop)

/-- For every edge `e : Sym2 V`, `{ω | e ∈ loopErasedEdges F ω}` is measurable in the product
`σ`-algebra on `ℕ → V`. -/
theorem measurableSet_mem_loopErasedEdges {V : Type*} [DecidableEq V] [MeasurableSpace V]
    [Countable V] [MeasurableSingletonClass V] (F : V) (e : Sym2 V) :
    MeasurableSet {ω : ℕ → V | e ∈ loopErasedEdges F ω} :=
  measurableSet_loopErasedTrajectory_mem F {l | e ∈ listEdgeSet l}

private lemma hittingAfter_set_eq_coe_iff {V : Type*} {B : Set V} {ω : ℕ → V} {m : ℕ} :
    Function.hittingAfter ω B 0 = (m : WithTop ℕ) ↔ ω m ∈ B ∧ ∀ k < m, ω k ∉ B := by
  refine ⟨fun h ↦ ?_, fun ⟨hm, hlt⟩ ↦ ?_⟩
  · have hmem : ω (Function.hittingAfter ω B 0).untopA ∈ B :=
      Function.hittingAfter_mem_of_ne_top (by rw [h]; exact WithTop.coe_ne_top)
    have huntop : (Function.hittingAfter ω B 0).untopA = m := by rw [h]; rfl
    rw [huntop] at hmem
    refine ⟨hmem, fun k hk hkB ↦ ?_⟩
    have hle := Function.hittingAfter_le_of_mem (Nat.zero_le k) hkB
    rw [h] at hle; exact absurd (WithTop.coe_le_coe.mp hle) (not_le.mpr hk)
  · apply le_antisymm (Function.hittingAfter_le_of_mem (Nat.zero_le m) hm)
    by_contra! hsm
    induction hEq : Function.hittingAfter ω B 0 using WithTop.recTopCoe with
    | top => rw [hEq] at hsm; exact not_top_lt hsm
    | coe k =>
      rw [hEq] at hsm
      have hmem : ω (Function.hittingAfter ω B 0).untopA ∈ B :=
        Function.hittingAfter_mem_of_ne_top (by rw [hEq]; exact WithTop.coe_ne_top)
      have huntop : (Function.hittingAfter ω B 0).untopA = k := by rw [hEq]; rfl
      rw [huntop] at hmem; exact hlt k (WithTop.coe_lt_coe.mp hsm) hmem

private lemma hittingAfter_singleton_eq_coe_iff {V : Type*} {F : V} {ω : ℕ → V} {m : ℕ} :
    Function.hittingAfter ω {F} 0 = (m : WithTop ℕ) ↔ ω m = F ∧ ∀ k < m, ω k ≠ F := by
  simpa only [Set.mem_singleton_iff] using hittingAfter_set_eq_coe_iff (B := {F}) (ω := ω) (m := m)

/-- **Simple-path property of `loopErasedEdges`.** Whenever `ω : ℕ → V` starts at `N`, hits `F` at
finite time `m`, and takes `G`-adjacent steps up to time `m`, there is a simple `G`-path `p` from
`N` to `F` whose vertex support is `loopErasedTrajectory F ω` and whose edge set is
`loopErasedEdges F ω`. -/
theorem exists_isPath_loopErasedEdges {V : Type*} [DecidableEq V] {G : SimpleGraph V} {N F : V}
    {ω : ℕ → V} {m : ℕ} (h0 : ω 0 = N)
    (hhit : Function.hittingAfter ω {F} 0 = (m : WithTop ℕ))
    (hstep : ∀ k < m, G.Adj (ω k) (ω (k + 1))) :
    ∃ p : G.Walk N F, p.IsPath ∧ p.support = loopErasedTrajectory F ω ∧
      p.edgeSet = loopErasedEdges F ω := by
  have hmF : ω m = F := (hittingAfter_singleton_eq_coe_iff.mp hhit).1
  let l := (List.range (m + 1)).map ω
  have hl_ne : l ≠ [] := by simp [l]
  let w : G.Walk N F :=
    (SimpleGraph.Walk.ofSupport l hl_ne (range_succ_map_isChain hstep)).copy
      (by simp [l, h0]) (by
        have : l = (List.range m).map ω ++ [ω m] := by simp [l, List.range_succ]
        simp [this, hmF])
  refine ⟨w.loopErase, w.isPath_loopErase, ?_, ?_⟩
  · simp [w, l, loopErasedTrajectory_of_eq_coe hhit]
  · rw [← listEdgeSet_support, w.support_loopErase]; simp [w, l, loopErasedEdges_of_eq_coe hhit]

/-- **Start-incident edge characterization for chronological loop erasure.** Suppose `N ≠ F`,
`u ≠ N`, `ω 0 = N`, and `Function.hittingAfter ω {F} 0 = (m : WithTop ℕ)`. Then
`s(N, u) ∈ loopErasedEdges F ω` if and only if there is a last visit `L < m` to `N` before `m`
(`ω L = N` and `∀ j, L < j → j ≤ m → ω j ≠ N`) whose immediate next step is `ω (L + 1) = u`. -/
theorem start_edge_mem_loopErasedEdges_iff {V : Type*} [DecidableEq V] {N F u : V} {ω : ℕ → V}
    {m : ℕ} (hNF : N ≠ F) (huN : u ≠ N) (h0 : ω 0 = N)
    (hhit : Function.hittingAfter ω {F} 0 = (m : WithTop ℕ)) :
    s(N, u) ∈ loopErasedEdges F ω ↔
      ∃ L < m, ω L = N ∧ ω (L + 1) = u ∧ ∀ j, L < j → j ≤ m → ω j ≠ N := by
  obtain ⟨hmF, _⟩ := hittingAfter_singleton_eq_coe_iff.mp hhit
  have hprefix : ∀ k ≤ m,
      ∃ L ≤ k, ω L = N ∧ (∀ j, L < j → j ≤ k → ω j ≠ N) ∧
        (L = k ∧ ((List.range (k + 1)).map ω).loopErase = [N] ∨
          L < k ∧ ∃ t, ((List.range (k + 1)).map ω).loopErase = N :: ω (L + 1) :: t) := by
    intro k hk; induction k with
    | zero => exact ⟨0, le_rfl, h0, fun _ h1 h2 ↦ by omega, Or.inl ⟨rfl, by simp [h0]⟩⟩
    | succ k ih =>
      obtain ⟨L, hLk, hωL, hnoN, hshape⟩ := ih (Nat.le_of_succ_le hk)
      have hstep_eq : ((List.range (k + 2)).map ω).loopErase =
          List.loopEraseStep (((List.range (k + 1)).map ω).loopErase) (ω (k + 1)) := by
        rw [show k + 2 = (k + 1) + 1 from rfl, List.range_succ, List.map_append,
          List.map_singleton, List.loopErase_append_singleton]
      by_cases hNnext : ω (k + 1) = N
      · refine ⟨k + 1, le_rfl, hNnext, fun _ h1 h2 ↦ by omega, Or.inl ⟨rfl, ?_⟩⟩
        rw [hstep_eq, hNnext]; rcases hshape with ⟨_, hp⟩ | ⟨_, t, hp⟩ <;> simp [hp]
      · refine ⟨L, Nat.le_succ_of_le hLk, hωL, fun j hLj hjk ↦ ?_, Or.inr ⟨by omega, ?_⟩⟩
        · rcases eq_or_lt_of_le hjk with rfl | hjlt; · exact hNnext
          exact hnoN j hLj (Nat.lt_succ_iff.mp hjlt)
        · rw [hstep_eq]
          rcases hshape with ⟨rfl, hp⟩ | ⟨_, t, hp⟩
          · rw [hp, List.loopEraseStep_of_notMem (by simp [hNnext])]; exact ⟨[], rfl⟩
          · rw [hp]; by_cases hmem : ω (k + 1) ∈ N :: ω (L + 1) :: t
            · rw [List.loopEraseStep_of_mem hmem]
              have hpos : 0 < (N :: ω (L + 1) :: t).idxOf (ω (k + 1)) := by
                rw [List.idxOf_cons_ne _ (Ne.symm hNnext)]; exact Nat.succ_pos _
              obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
              rw [hr]; exact ⟨t.take r, rfl⟩
            · rw [List.loopEraseStep_of_notMem hmem]; exact ⟨t ++ [ω (k + 1)], rfl⟩
  obtain ⟨L, hLm, hωL, hnoN, hshape⟩ := hprefix m le_rfl
  have hLlt : L < m := lt_of_le_of_ne hLm fun hEq ↦ hNF (hωL ▸ hEq ▸ hmF)
  rcases hshape with ⟨hEq, _⟩ | ⟨_, t, hp⟩; · exact absurd hEq hLlt.ne
  rw [loopErasedEdges_of_eq_coe hhit]
  have hne : ((List.range (m + 1)).map ω).loopErase ≠ [] := by simp [hp]
  have hhead : (((List.range (m + 1)).map ω).loopErase).head hne = N := by simp [hp]
  have hiff := mem_listEdgeSet_of_nodup_head (List.nodup_loopErase _) hne (u := u) (hhead ▸ huN)
  rw [hhead] at hiff; rw [hiff]
  refine ⟨fun ⟨t', ht'⟩ ↦ ⟨L, hLlt, hωL, (List.cons.inj (List.cons.inj (hp ▸ ht')).2).1, hnoN⟩,
    fun ⟨L', hL'm, hωL', hnext', hnoN'⟩ ↦ ?_⟩
  have hLL' : L = L' := by
    rcases lt_trichotomy L L' with hlt | rfl | hgt
    · exact absurd hωL' (hnoN L' hlt hL'm.le)
    · rfl
    · exact absurd hωL (hnoN' L hgt hLlt.le)
  exact ⟨t, by rw [hp, hLL', hnext']⟩

/-- **Target-incident edge characterization for chronological loop erasure.** Suppose `N ≠ F`,
`u ≠ F`, `ω 0 = N`, and `Function.hittingAfter ω {F} 0 = (m : WithTop ℕ)`. Because `m` is
the first visit to `F`, `F` does not appear among `ω 0, ..., ω (m - 1)`, so chronological loop
erasure up to `m - 1` ends at `ω (m - 1)` and appends `F` without truncation; consequently
`s(u, F) ∈ loopErasedEdges F ω ↔ ω (m - 1) = u`. -/
theorem target_edge_mem_loopErasedEdges_iff {V : Type*} [DecidableEq V] {N F u : V} {ω : ℕ → V}
    {m : ℕ} (hNF : N ≠ F) (huF : u ≠ F) (h0 : ω 0 = N)
    (hhit : Function.hittingAfter ω {F} 0 = (m : WithTop ℕ)) :
    s(u, F) ∈ loopErasedEdges F ω ↔ ω (m - 1) = u := by
  obtain ⟨hmF, hbefore⟩ := hittingAfter_singleton_eq_coe_iff.mp hhit
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero fun hm0 ↦ hNF (h0 ▸ hm0 ▸ hmF)
  rw [Nat.succ_sub_one]
  let p := ((List.range (k + 1)).map ω).loopErase
  have hp_ne : p ≠ [] := List.loopErase_ne_nil_of_ne_nil (by simp)
  have hp_last : p.getLast hp_ne = ω k := by
    have h1 := List.getLast?_loopErase ((List.range (k + 1)).map ω)
    have h2 : ((List.range (k + 1)).map ω).getLast? = some (ω k) := by
      rw [List.range_succ, List.map_append, List.map_singleton, List.getLast?_concat]
    rw [List.getLast?_eq_some_getLast hp_ne, h2, Option.some.injEq] at h1; exact h1
  have hF_notMem : F ∉ p := fun hFp ↦ by
    obtain ⟨j, hj, hjF⟩ := List.mem_map.mp (List.loopErase_subset _ hFp)
    exact hbefore j (List.mem_range.mp hj) hjF
  have hfull : ((List.range (k + 2)).map ω).loopErase = p ++ [F] := by
    rw [show k + 2 = (k + 1) + 1 from rfl, List.range_succ, List.map_append, List.map_singleton,
      List.loopErase_append_singleton, hmF, List.loopEraseStep_of_notMem hF_notMem]
  rw [loopErasedEdges_of_eq_coe hhit, hfull]
  have hne : p ++ [F] ≠ [] := List.append_ne_nil_of_right_ne_nil p (List.cons_ne_nil F [])
  have hlast_F : (p ++ [F]).getLast hne = F := List.getLast_concat
  have hiff := mem_listEdgeSet_of_nodup_getLast (hfull ▸ List.nodup_loopErase _) hne
    (by rwa [hlast_F] : u ≠ (p ++ [F]).getLast hne)
  rw [hlast_F] at hiff; rw [hiff]
  refine ⟨fun ⟨init, _, heq, hlast_u⟩ ↦ ?_, fun hωk ↦ ⟨p, hp_ne, rfl, hp_last.trans hωk⟩⟩
  have hp_eq : p = init := List.append_inj_left' heq rfl; subst hp_eq
  exact hp_last.symm.trans hlast_u

end LoopErasedTrajectory

/-! ### 2. Killed Green Function Reversibility and Boundary LERW Edge Probabilities -/

section KilledGreenAndBoundaryLERW

variable {V : Type*} [MeasurableSpace V] [MeasurableSingletonClass V]

private lemma measureReal_iUnion_nat {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f : ℕ → Set α} (hdisj : Pairwise fun i j ↦ Disjoint (f i) (f j))
    (hm : ∀ i, MeasurableSet (f i)) {s : ℝ} (hs : HasSum (fun i ↦ μ.real (f i)) s) :
    μ.real (⋃ i, f i) = s := by
  have hreal : ∀ i, μ (f i) = ENNReal.ofReal (μ.real (f i)) := fun i ↦
    (ENNReal.ofReal_toReal (measure_ne_top μ (f i))).symm
  rw [Measure.real, measure_iUnion hdisj hm]; simp_rw [hreal]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ measureReal_nonneg) hs.summable, hs.tsum_eq,
    ENNReal.toReal_ofReal (hs.nonneg fun _ ↦ measureReal_nonneg)]

private lemma markovChainLaw_shift_one_real [Fintype V] (κ : Kernel V V) [IsMarkovKernel κ]
    {E : Set (ℕ → V)} (hEm : MeasurableSet E) (x : V) :
    (markovChainLaw (Measure.dirac x) κ).real ((shift V)^[1] ⁻¹' E) =
      ∑ y : V, (κ x).real {y} * (markovChainLaw (Measure.dirac y) κ).real E := by
  have hP : markovChainLaw (Measure.dirac x) κ ((shift V)^[1] ⁻¹' E) =
      ∑ y : V, κ.markovChainKernel y E * (κ x) {y} := by
    rw [← Measure.map_apply (measurable_shift_iterate 1) hEm,
      Measure.markovChainLaw_map_shift_iterate, pow_one, Measure.dirac_bind κ.measurable,
      Measure.markovChainLaw_eq_comp,
      Measure.bind_apply hEm κ.markovChainKernel.measurable.aemeasurable, lintegral_fintype]
  rw [Measure.real, hP,
    ENNReal.toReal_sum (fun y _ ↦ ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))]
  exact Finset.sum_congr rfl fun y _ ↦ by
    rw [ENNReal.toReal_mul, Kernel.markovChainKernel_apply, mul_comm, Measure.real, Measure.real]

private lemma hittingAfter_zero_eq_one_of_notMem {S : Type*} {A : Set S} {ω : ℕ → S}
    (hω : ω 0 ∉ A) :
    Function.hittingAfter ω A 0 = Function.hittingAfter ω A 1 := by
  apply WithTop.eq_of_forall_le_coe_iff; intro m
  rw [Function.hittingAfter_le_iff, Function.hittingAfter_le_iff]
  refine ⟨fun ⟨j, ⟨_, hjm⟩, hjA⟩ ↦ ?_, fun ⟨j, ⟨_, hjm⟩, hjA⟩ ↦ ⟨j, ⟨Nat.zero_le j, hjm⟩, hjA⟩⟩
  rcases eq_or_ne j 0 with rfl | hj0; · exact absurd hjA hω
  exact ⟨j, ⟨Nat.pos_of_ne_zero hj0, hjm⟩, hjA⟩

private lemma withTop_one_add_lt_one_add {a b : WithTop ℕ} : 1 + a < 1 + b ↔ a < b := by
  induction a using WithTop.recTopCoe with
  | top => induction b using WithTop.recTopCoe <;> simp
  | coe j =>
    induction b using WithTop.recTopCoe with
    | top => simp
    | coe m =>
      exact WithTop.coe_lt_coe.trans ((show 1 + j < 1 + m ↔ j < m by omega).trans
        WithTop.coe_lt_coe.symm)

private lemma one_sub_sum_hitBeforeProb_eq_escape [Fintype V] (κ : Kernel V V) [IsMarkovKernel κ]
    {a : V} {B : Set V} (haB : a ∉ B)
    (hhit : ∀ x : V, markovChainLaw (Measure.dirac x) κ
      {ω | Function.hittingAfter ω ({a} ∪ B) 0 ≠ ⊤} = 1) :
    1 - ∑ y : V, (κ a).real {y} * κ.hitBeforeProb {a} B y =
      (markovChainLaw (Measure.dirac a) κ).real
        {ω | Function.hittingAfter ω B 0 < Function.hittingAfter ω {a} 1} := by
  have hB : MeasurableSet B := B.to_countable.measurableSet
  have ha : MeasurableSet ({a} : Set V) := measurableSet_singleton a
  have hcomp : ∀ y : V, κ.hitBeforeProb B {a} y = 1 - κ.hitBeforeProb {a} B y := fun y ↦
    eq_sub_of_add_eq' (κ.hitBeforeProb_add_symm_eq_one ha hB
      (Set.disjoint_singleton_left.mpr haB) (hhit y))
  have hsum1 : ∑ y : V, (κ a).real {y} = 1 := by
    rw [(by simp : (1 : ℝ) = ∫ _ : V, (1 : ℝ) ∂(κ a)), integral_fintype Integrable.of_finite]
    simp [smul_eq_mul]
  have hone_sub : 1 - ∑ y : V, (κ a).real {y} * κ.hitBeforeProb {a} B y =
      ∑ y : V, (κ a).real {y} * κ.hitBeforeProb B {a} y := by
    simp_rw [hcomp, mul_sub, Finset.sum_sub_distrib, mul_one, hsum1]
  have hae : ({ω : ℕ → V | Function.hittingAfter ω B 0 <
        Function.hittingAfter ω {a} 1} : Set (ℕ → V)) =ᵐ[
      markovChainLaw (Measure.dirac a) κ] ((shift V)^[1] ⁻¹' hitBeforeEvent B {a}) := by
    filter_upwards [κ.ae_eval_zero_eq_self a] with ω hω0
    simp only [Set.mem_preimage, mem_hitBeforeEvent_iff, Function.iterate_one]
    rw [hittingAfter_zero_eq_one_of_notMem (hω0.symm ▸ haB),
      Kernel.hittingAfter_one_eq_one_add_shift, Kernel.hittingAfter_one_eq_one_add_shift,
      withTop_one_add_lt_one_add]
  rw [hone_sub, measureReal_congr hae,
    markovChainLaw_shift_one_real κ (measurableSet_hitBeforeEvent hB ha) a]
  simp_rw [Kernel.hitBeforeProb_def]

private def avoidVisitEvent (B : Set V) (a : V) (L : ℕ) : Set (ℕ → V) :=
  {ω | (∀ k ≤ L, ω k ∉ B) ∧ ω L = a}

private lemma measurableSet_avoidVisitEvent [Countable V] (B : Set V) (a : V) (L : ℕ) :
    MeasurableSet[Filtration.piLE L] (avoidVisitEvent B a L) := by
  rw [Filtration.piLE_eq_comap_prefix]
  refine ⟨{u : Fin (L + 1) → V | (∀ i : Fin (L + 1), u i ∉ B) ∧ u (Fin.last L) = a},
    (Set.to_countable _).measurableSet, ?_⟩
  ext ω; simp only [avoidVisitEvent, Set.mem_preimage, Set.mem_ofPred_eq, Fin.last]
  exact ⟨fun ⟨hB, ha⟩ ↦ ⟨fun k hk ↦ hB ⟨k, Nat.lt_succ_of_le hk⟩, ha⟩,
    fun ⟨hB, ha⟩ ↦ ⟨fun i ↦ hB i.val (Nat.lt_succ_iff.mp i.isLt), ha⟩⟩

private lemma avoidVisitEvent_measurableSet [Countable V] (B : Set V) (a : V) (L : ℕ) :
    MeasurableSet (avoidVisitEvent B a L) :=
  Filtration.le _ L _ (measurableSet_avoidVisitEvent B a L)

private lemma avoidVisitProb_zero_of_notMem [Countable V] (κ : Kernel V V) [IsMarkovKernel κ]
    {B : Set V} (a : V) {x : V} (hxB : x ∉ B) :
    (markovChainLaw (Measure.dirac x) κ).real (avoidVisitEvent B a 0) =
      @ite ℝ (x = a) (Classical.propDecidable _) 1 0 := by
  classical
  by_cases hxa : x = a
  · subst hxa
    have hae : ∀ᵐ ω ∂markovChainLaw (Measure.dirac x) κ, ω ∈ avoidVisitEvent B x 0 := by
      filter_upwards [κ.ae_eval_zero_eq_self x] with ω h0
      exact ⟨fun k hk ↦ by rw [Nat.le_zero.mp hk, h0]; exact hxB, h0⟩
    simp [Measure.real, (prob_compl_eq_zero_iff (avoidVisitEvent_measurableSet B x 0)).mp
      (ae_iff.mp hae)]
  · have hae : ∀ᵐ ω ∂markovChainLaw (Measure.dirac x) κ, ω ∉ avoidVisitEvent B a 0 := by
      filter_upwards [κ.ae_eval_zero_eq_self x] with ω h0 hmem; exact hxa (h0 ▸ hmem.2)
    have h0 : markovChainLaw (Measure.dirac x) κ (avoidVisitEvent B a 0) = 0 :=
      (Set.ext fun _ ↦ not_not : {ω : ℕ → V | ¬ ω ∉ avoidVisitEvent B a 0} =
        avoidVisitEvent B a 0) ▸ ae_iff.mp hae
    simp [hxa, Measure.real, h0]

private lemma avoidVisitProb_of_mem (κ : Kernel V V) [IsMarkovKernel κ]
    {B : Set V} (a : V) (L : ℕ) {x : V} (hxB : x ∈ B) :
    (markovChainLaw (Measure.dirac x) κ).real (avoidVisitEvent B a L) = 0 := by
  have hae : ∀ᵐ ω ∂markovChainLaw (Measure.dirac x) κ, ω ∉ avoidVisitEvent B a L := by
    filter_upwards [κ.ae_eval_zero_eq_self x] with ω h0 hmem
    exact hmem.1 0 (Nat.zero_le L) (h0 ▸ hxB)
  have h0 : markovChainLaw (Measure.dirac x) κ (avoidVisitEvent B a L) = 0 :=
    (Set.ext fun _ ↦ not_not : {ω : ℕ → V | ¬ ω ∉ avoidVisitEvent B a L} =
      avoidVisitEvent B a L) ▸ ae_iff.mp hae
  simp [Measure.real, h0]

private lemma avoidVisitProb_succ_of_notMem [Fintype V] (κ : Kernel V V) [IsMarkovKernel κ]
    {B : Set V} (a : V) (L : ℕ) {x : V} (hxB : x ∉ B) :
    (markovChainLaw (Measure.dirac x) κ).real (avoidVisitEvent B a (L + 1)) =
      ∑ y : V, (κ x).real {y} *
        (markovChainLaw (Measure.dirac y) κ).real (avoidVisitEvent B a L) := by
  have hae : avoidVisitEvent B a (L + 1) =ᵐ[markovChainLaw (Measure.dirac x) κ]
      ((shift V)^[1] ⁻¹' avoidVisitEvent B a L) := by
    filter_upwards [κ.ae_eval_zero_eq_self x] with ω h0
    change ((∀ k ≤ L + 1, ω k ∉ B) ∧ ω (L + 1) = a) ↔ ((∀ k ≤ L, ω (k + 1) ∉ B) ∧ ω (L + 1) = a)
    refine ⟨fun ⟨hB, ha⟩ ↦ ⟨fun k hk ↦ hB (k + 1) (Nat.add_le_add_right hk 1), ha⟩,
      fun ⟨hB, ha⟩ ↦ ⟨fun k hk ↦ ?_, ha⟩⟩
    cases k with
    | zero => exact h0.symm ▸ hxB
    | succ j => exact hB j (Nat.le_of_succ_le_succ hk)
  rw [measureReal_congr hae, markovChainLaw_shift_one_real κ (avoidVisitEvent_measurableSet B a L)]

private lemma ae_hittingAfter_ne_top_of_eq_one {S : Type*} [MeasurableSpace S]
    {κ : Kernel S S} [IsMarkovKernel κ] {B : Set S}
    {x : S} (hBm : MeasurableSet B)
    (hhit : markovChainLaw (Measure.dirac x) κ
      {ω | Function.hittingAfter ω B 0 ≠ ⊤} = 1) :
    ∀ᵐ ω ∂markovChainLaw (Measure.dirac x) κ, Function.hittingAfter ω B 0 ≠ ⊤ :=
  ae_iff.mpr ((prob_compl_eq_zero_iff (((measurableSet_singleton (⊤ : WithTop ℕ)).compl).preimage
    (measurable_hittingAfter_coord hBm 0))).mpr hhit)

private lemma hit_union_singleton_of_hit {S : Type*} [MeasurableSpace S]
    {κ : Kernel S S} [IsMarkovKernel κ] {a F x : S}
    (hhit : markovChainLaw (Measure.dirac x) κ
      {ω | Function.hittingAfter ω {F} 0 ≠ ⊤} = 1) :
    markovChainLaw (Measure.dirac x) κ
      {ω | Function.hittingAfter ω ({a} ∪ {F}) 0 ≠ ⊤} = 1 :=
  le_antisymm prob_le_one (hhit.symm.le.trans (measure_mono fun ω hω ↦
    ne_top_of_le_ne_top hω (Function.hittingAfter_set_antitone ω 0 Set.subset_union_right)))

private lemma hasSum_avoidVisitProb_of_poisson [Fintype V] (κ : Kernel V V) [IsMarkovKernel κ]
    {B : Set V} {a : V} {u : V → ℝ} (huB : ∀ z ∈ B, u z = 0)
    (hpoiss : ∀ z ∉ B,
      u z = @ite ℝ (z = a) (Classical.propDecidable _) 1 0 + ∑ y : V, (κ z).real {y} * u y)
    {x : V}
    (hhit : markovChainLaw (Measure.dirac x) κ
      {ω | Function.hittingAfter ω B 0 ≠ ⊤} = 1) :
    HasSum (fun L : ℕ ↦ (markovChainLaw (Measure.dirac x) κ).real (avoidVisitEvent B a L))
      (u x) := by
  classical
  have : Nonempty V := ⟨x⟩
  obtain ⟨zmax, hM⟩ := Finite.exists_max fun y : V ↦ |u y|
  set M : ℝ := |u zmax|
  let g : ℕ → V → ℝ := fun L z ↦ (markovChainLaw (Measure.dirac z) κ).real (avoidVisitEvent B a L)
  let A : ℕ → Set (ℕ → V) := fun n ↦ {ω | ∀ k < n, ω k ∉ B}
  have hAm : ∀ n : ℕ, MeasurableSet (A n) := fun n ↦ by
    rw [show A n = ⋂ k : Fin n, (fun ω : ℕ → V ↦ ω k.val) ⁻¹' Bᶜ from Set.ext fun ω ↦ by
      simp only [A, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, Set.mem_compl_iff]
      exact ⟨fun h i ↦ h i.val i.isLt, fun h k hk ↦ h ⟨k, hk⟩⟩]
    exact MeasurableSet.iInter fun _ ↦
      Bᶜ.to_countable.measurableSet.preimage (measurable_pi_apply _)
  let rem : ℕ → V → ℝ := fun n z ↦
    ∫ ω, (A n).indicator (fun w ↦ u (w n)) ω ∂markovChainLaw (Measure.dirac z) κ
  have htel : ∀ (n : ℕ) (z : V), u z = (∑ L ∈ Finset.range n, g L z) + rem n z := by
    intro n; induction n with
    | zero =>
      intro z
      have hae : ∀ᵐ ω ∂markovChainLaw (Measure.dirac z) κ,
          (A 0).indicator (fun w ↦ u (w 0)) ω = u z := by
        filter_upwards [κ.ae_eval_zero_eq_self z] with ω h0
        rw [Set.indicator_of_mem (fun _ hk ↦ absurd hk (Nat.not_lt_zero _)), h0]
      simp [rem, integral_congr_ae hae]
    | succ n ih =>
      intro z; by_cases hzB : z ∈ B
      · have hg0 : ∀ L : ℕ, g L z = 0 := fun L ↦ avoidVisitProb_of_mem κ a L hzB
        have hae : ∀ᵐ ω ∂markovChainLaw (Measure.dirac z) κ,
            (A (n + 1)).indicator (fun w ↦ u (w (n + 1))) ω = 0 := by
          filter_upwards [κ.ae_eval_zero_eq_self z] with ω h0
          exact Set.indicator_of_notMem
            (fun hA : ω ∈ A (n + 1) ↦ hA 0 (Nat.zero_lt_succ n) (h0 ▸ hzB)) _
        simp [huB z hzB, hg0, rem, integral_congr_ae hae]
      · have hrem_step : rem (n + 1) z = ∑ y : V, (κ z).real {y} * rem n y := by
          let fn : (ℕ → V) → ℝ := (A n).indicator (fun w ↦ u (w n))
          have hfn_meas : Measurable fn :=
            ((measurable_of_countable u).comp (measurable_pi_apply n)).indicator (hAm n)
          have hfn_bd : ∀ w : ℕ → V, ‖fn w‖ ≤ M := fun w ↦ by
            dsimp only [fn]; by_cases hw : w ∈ A n
            · rw [Set.indicator_of_mem hw, Real.norm_eq_abs]; exact hM (w n)
            · rw [Set.indicator_of_notMem hw, norm_zero]; exact abs_nonneg _
          have hae : (fun ω ↦ (A (n + 1)).indicator (fun w ↦ u (w (n + 1))) ω) =ᵐ[
              markovChainLaw (Measure.dirac z) κ] (fun ω ↦ fn ((shift V)^[1] ω)) := by
            filter_upwards [κ.ae_eval_zero_eq_self z] with ω h0
            have hiff : ω ∈ A (n + 1) ↔ shift V ω ∈ A n :=
              ⟨fun h k hk ↦ h (k + 1) (Nat.add_lt_add_right hk 1), fun h k hk ↦ by
                cases k with
                | zero => exact h0.symm ▸ hzB
                | succ j => exact h j (Nat.lt_of_succ_lt_succ hk)⟩
            dsimp only [fn]; rw [Function.iterate_one]; by_cases hw : shift V ω ∈ A n
            · rw [Set.indicator_of_mem (hiff.mpr hw), Set.indicator_of_mem hw, shift_apply,
                Nat.add_comm]
            · rw [Set.indicator_of_notMem (mt hiff.mp hw), Set.indicator_of_notMem hw]
          have hint : ∀ μ : Measure (ℕ → V), IsProbabilityMeasure μ → Integrable fn μ :=
            fun μ _ ↦ Integrable.of_bound hfn_meas.aestronglyMeasurable M
              (Filter.Eventually.of_forall hfn_bd)
          dsimp only [rem]
          rw [integral_congr_ae hae,
            ← integral_map (measurable_shift_iterate 1).aemeasurable
              (hint _ (by rw [Measure.markovChainLaw_map_shift_iterate]; infer_instance)).1,
            Measure.markovChainLaw_map_shift_iterate, pow_one, Measure.dirac_bind κ.measurable,
            Measure.markovChainLaw_eq_comp,
            Measure.integral_bind κ.markovChainKernel.measurable.aemeasurable
              (hint _ (by rw [← Measure.markovChainLaw_eq_comp]; infer_instance)),
            integral_fintype Integrable.of_finite]
          exact Finset.sum_congr rfl fun y _ ↦ by rw [smul_eq_mul, Kernel.markovChainKernel_apply]
        have hg0 : g 0 z = @ite ℝ (z = a) (Classical.propDecidable _) 1 0 :=
          avoidVisitProb_zero_of_notMem κ a hzB
        have hgs : ∀ L : ℕ, g (L + 1) z = ∑ y : V, (κ z).real {y} * g L y :=
          fun L ↦ avoidVisitProb_succ_of_notMem κ a L hzB
        rw [Finset.sum_range_succ', hg0, hrem_step]; simp_rw [hgs]
        rw [Finset.sum_comm, add_right_comm, ← Finset.sum_add_distrib]
        have hsum_y : (∑ y : V, ((∑ j ∈ Finset.range n, (κ z).real {y} * g j y) +
            (κ z).real {y} * rem n y)) = ∑ y : V, (κ z).real {y} * u y :=
          Finset.sum_congr rfl fun y _ ↦ by rw [← Finset.mul_sum, ← mul_add, ← ih y]
        rw [hsum_y, add_comm _ (@ite ℝ (z = a) (Classical.propDecidable _) 1 0)]; exact hpoiss z hzB
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun _ ↦ measureReal_nonneg),
    show (fun n : ℕ ↦ ∑ i ∈ Finset.range n, g i x) = fun n ↦ u x - rem n x from
      funext fun n ↦ by linarith [htel n x]]
  have hrem0 : Filter.Tendsto (fun n ↦ rem n x) Filter.atTop (nhds 0) := by
    have hanti : Antitone A := fun _ _ hmn _ hω k hk ↦ hω k (lt_of_lt_of_le hk hmn)
    have hnull : markovChainLaw (Measure.dirac x) κ (⋂ n : ℕ, A n) = 0 := by
      have hiInter : (⋂ n : ℕ, A n) = {ω | Function.hittingAfter ω B 0 ≠ ⊤}ᶜ := by
        ext ω; simp only [A, Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_compl_iff, not_not,
          Function.hittingAfter_eq_top_iff]
        exact ⟨fun h j _ ↦ h (j + 1) j (Nat.lt_succ_self j), fun h _ k _ ↦ h k (Nat.zero_le k)⟩
      rw [hiInter]; exact ae_iff.mp (ae_hittingAfter_ne_top_of_eq_one B.to_countable.measurableSet
        hhit)
    have htend_meas : Filter.Tendsto (fun n ↦ (markovChainLaw (Measure.dirac x) κ).real (A n))
        Filter.atTop (nhds 0) := by
      have ht := tendsto_measure_iInter_atTop (fun n ↦ (hAm n).nullMeasurableSet) hanti
        ⟨0, measure_ne_top (markovChainLaw (Measure.dirac x) κ) _⟩
      rw [hnull] at ht
      simpa [Measure.real, Function.comp_def] using
        (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht
    refine squeeze_zero_norm (fun n ↦ ?_) (by simpa [mul_zero] using htend_meas.const_mul M)
    calc ‖∫ ω, (A n).indicator (fun w ↦ u (w n)) ω ∂markovChainLaw (Measure.dirac x) κ‖
        ≤ ∫ ω, ‖(A n).indicator (fun w ↦ u (w n)) ω‖ ∂markovChainLaw (Measure.dirac x) κ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ ω, (A n).indicator (fun _ ↦ M) ω ∂markovChainLaw (Measure.dirac x) κ :=
          integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
            ((integrable_const M).indicator (hAm n)) (ae_of_all _ fun ω ↦ by
              dsimp only; by_cases hω : ω ∈ A n
              · rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω, Real.norm_eq_abs]; exact hM _
              · simp [hω])
      _ = M * (markovChainLaw (Measure.dirac x) κ).real (A n) := by
          rw [integral_indicator_const _ (hAm n), smul_eq_mul, mul_comm]
  simpa using tendsto_const_nhds.sub hrem0

private lemma avoidVisit_step_shift_prob_real [Countable V] (κ : Kernel V V) [IsMarkovKernel κ]
    {B : Set V} (a u : V) (L : ℕ) {E : Set (ℕ → V)} (hEm : MeasurableSet E) (x : V) :
    (markovChainLaw (Measure.dirac x) κ).real
        {ω | ω ∈ avoidVisitEvent B a L ∧ ω (L + 1) = u ∧ (shift V)^[L + 1] ω ∈ E} =
      (markovChainLaw (Measure.dirac x) κ).real (avoidVisitEvent B a L) *
        (κ a).real {u} * (markovChainLaw (Measure.dirac u) κ).real E := by
  classical
  let H_set : Set (Fin (L + 2) → V) :=
    {w | (∀ i : Fin (L + 1), w (Fin.castSucc i) ∉ B) ∧
      w (Fin.castSucc (Fin.last L)) = a ∧ w (Fin.last (L + 1)) = u}
  have hHm : MeasurableSet H_set := (Set.to_countable H_set).measurableSet
  let pre : (ℕ → V) → (Fin (L + 2) → V) := fun ω i ↦ ω i.val
  have hpre_eq : pre ⁻¹' H_set = avoidVisitEvent B a L ∩ (fun ω ↦ ω (L + 1)) ⁻¹' {u} := by
    ext ω; simp only [pre, H_set, avoidVisitEvent, Set.mem_preimage, Set.mem_inter_iff,
      Set.mem_ofPred_eq, Set.mem_singleton_iff, Fin.val_castSucc, Fin.val_last]
    exact ⟨fun ⟨hB, ha, hu⟩ ↦ ⟨⟨fun k hk ↦ hB ⟨k, Nat.lt_succ_of_le hk⟩, ha⟩, hu⟩,
      fun ⟨⟨hB, ha⟩, hu⟩ ↦ ⟨fun i ↦ hB i.val (Nat.lt_succ_iff.mp i.isLt), ha, hu⟩⟩
  have hevent_eq : {ω | ω ∈ avoidVisitEvent B a L ∧ ω (L + 1) = u ∧ (shift V)^[L + 1] ω ∈ E} =
      (shift V)^[L + 1] ⁻¹' E ∩ (pre ⁻¹' H_set) := by
    rw [hpre_eq]; ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]; tauto
  set P := markovChainLaw (Measure.dirac x) κ
  have hmap_u : ((P.restrict (pre ⁻¹' H_set)).map fun ω ↦ ω (L + 1)) =
      P (pre ⁻¹' H_set) • Measure.dirac u := by
    ext S hSm
    rw [Measure.map_apply (measurable_pi_apply (L + 1)) hSm, smul_apply, smul_eq_mul,
      Measure.dirac_apply' u hSm, Measure.restrict_apply ((measurable_pi_apply (L + 1)) hSm)]
    by_cases huS : u ∈ S
    · rw [Set.indicator_of_mem huS, Pi.one_apply, mul_one]
      refine congrArg P (Set.ext fun ω ↦ ?_)
      rw [hpre_eq]; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.2.symm ▸ huS, h⟩⟩
    · rw [Set.indicator_of_notMem huS, mul_zero]
      have hemp : (fun ω : ℕ → V ↦ ω (L + 1)) ⁻¹' S ∩ pre ⁻¹' H_set = ∅ := by
        rw [hpre_eq]; ext ω
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
          Set.mem_empty_iff_false, iff_false]; rintro ⟨hS, _, rfl⟩; exact huS hS
      rw [hemp, measure_empty]
  have hfull_enn : P {ω | ω ∈ avoidVisitEvent B a L ∧ ω (L + 1) = u ∧ (shift V)^[L + 1] ω ∈ E} =
      P (pre ⁻¹' H_set) * markovChainLaw (Measure.dirac u) κ E := by
    rw [hevent_eq, ← Measure.restrict_apply (hEm.preimage (measurable_shift_iterate (L + 1))),
      ← Measure.map_apply (measurable_shift_iterate (L + 1)) hEm,
      Measure.markovChainLaw_restrict_map_shift_iterate (Measure.dirac x) κ (L + 1) hHm,
      hmap_u, Measure.markovChainLaw_eq_comp, Measure.bind_apply hEm (Kernel.aemeasurable _),
      lintegral_smul_measure, lintegral_dirac' u (Kernel.measurable_coe _ hEm),
      Kernel.markovChainKernel_apply, smul_eq_mul]
  have hstep_enn : P (pre ⁻¹' H_set) = P (avoidVisitEvent B a L) * κ a {u} := by
    rw [hpre_eq,
      Measure.markovChainLaw_inter_preimage_eval_add (Measure.dirac x) κ L 1
        (measurableSet_avoidVisitEvent B a L) (measurableSet_singleton u),
      pow_one,
      setLIntegral_congr_fun (avoidVisitEvent_measurableSet B a L) (fun ω hω ↦ by rw [hω.2]),
      setLIntegral_const, mul_comm]
  rw [Measure.real, hfull_enn, hstep_enn, ENNReal.toReal_mul, ENNReal.toReal_mul]; rfl

/-- **Killed Green function reversibility identity** (product form; Lyons–Peres Exercise 2.1(c)):
for a finite conductance network `c` and vertices `u ≠ F`, `v ≠ F` under almost-sure hitting of
`{F}` from every vertex,
`π_c(u) * ℙ_u(τ_v < τ_F) * ℙ_u(τ_F < τ_u^+) = π_c(v) * ℙ_v(τ_u < τ_F) * ℙ_v(τ_F < τ_v^+)`. -/
theorem killed_green_reversibility [Fintype V] {c : V → V → ℝ≥0} (hc : IsConductanceNetwork c)
    {u v F : V} (huF : u ≠ F) (hvF : v ≠ F)
    (hhit : ∀ x : V, markovChainLaw (Measure.dirac x) (conductanceKernel c)
      {ω | Function.hittingAfter ω {F} 0 ≠ ⊤} = 1) :
    vertexConductance c u *
        (markovChainLaw (Measure.dirac u) (conductanceKernel c)).real
          {ω | Function.hittingAfter ω {v} 0 < Function.hittingAfter ω {F} 0} *
        (markovChainLaw (Measure.dirac u) (conductanceKernel c)).real
          {ω | Function.hittingAfter ω {F} 0 < Function.hittingAfter ω {u} 1} =
      vertexConductance c v *
        (markovChainLaw (Measure.dirac v) (conductanceKernel c)).real
          {ω | Function.hittingAfter ω {u} 0 < Function.hittingAfter ω {F} 0} *
        (markovChainLaw (Measure.dirac v) (conductanceKernel c)).real
          {ω | Function.hittingAfter ω {F} 0 < Function.hittingAfter ω {v} 1} := by
  classical
  rcases eq_or_ne u v with rfl | huv; · rfl
  let κ := conductanceKernel c
  have hdir : ∀ (a b : V), a ≠ F → b ≠ F → a ≠ b →
      networkDirichlet c (κ.hitBeforeProb {b} {F}) (κ.hitBeforeProb {a} {F}) =
        vertexConductance c a * κ.hitBeforeProb {b} {F} a *
          (markovChainLaw (Measure.dirac a) κ).real
            {ω | Function.hittingAfter ω {F} 0 < Function.hittingAfter ω {a} 1} := by
    intro a b haF hbF hab
    set ha_fn : V → ℝ := κ.hitBeforeProb {a} {F}
    set hb_fn : V → ℝ := κ.hitBeforeProb {b} {F}
    rw [networkDirichlet_eq_sum_vertexConductance_mul hc hb_fn ha_fn]
    have hsingle : ∀ x : V,
        vertexConductance c x * hb_fn x * (ha_fn x - networkTransitionOp c ha_fn x) =
          if x = a then vertexConductance c a * hb_fn a *
            (1 - networkTransitionOp c ha_fn a) else 0 := fun x ↦ by
      by_cases hxa : x = a
      · subst hxa
        have ha1 : ha_fn x = 1 := κ.hitBeforeProb_of_mem_left (measurableSet_singleton x)
          (measurableSet_singleton F) (Set.mem_singleton x) (Set.mem_singleton_iff.not.mpr haF)
        simp [ha1]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hxa]
        by_cases hxF : x = F; · subst hxF; simp [hb_fn]
        have hharm : ha_fn x = networkTransitionOp c ha_fn x := by
          rw [networkTransitionOp_eq_integral]
          exact κ.hitBeforeProb_eq_integral (measurableSet_singleton a)
            (measurableSet_singleton F) (by simp [hxa, hxF])
        rw [hharm, sub_self, mul_zero]
    rw [Finset.sum_congr rfl fun x _ ↦ hsingle x, Finset.sum_ite_eq',
      ite_eq_left (Finset.mem_univ a), networkTransitionOp_apply]
    congr 1; exact one_sub_sum_hitBeforeProb_eq_escape κ (Set.mem_singleton_iff.not.mpr haF)
      (fun x ↦ hit_union_singleton_of_hit (hhit x))
  simpa only [κ, Kernel.hitBeforeProb_def, hitBeforeEvent_def] using
    (hdir u v huF hvF huv).symm.trans
      ((networkDirichlet_symm c _ _).trans (hdir v u hvF huF huv.symm))

/-- **Killed Green function reversibility identity** (quotient form):
when the killed escape probabilities at `u` and `v` are positive,
`π_c(u) * ℙ_u(τ_v < τ_F) / ℙ_v(τ_F < τ_v^+) = π_c(v) * ℙ_v(τ_u < τ_F) / ℙ_u(τ_F < τ_u^+)`. -/
theorem killed_green_reversibility_div [Fintype V] {c : V → V → ℝ≥0} (hc : IsConductanceNetwork c)
    {u v F : V} (huF : u ≠ F) (hvF : v ≠ F)
    (hhit : ∀ x : V, markovChainLaw (Measure.dirac x) (conductanceKernel c)
      {ω | Function.hittingAfter ω {F} 0 ≠ ⊤} = 1)
    (hesc_u : 0 < (markovChainLaw (Measure.dirac u) (conductanceKernel c)).real
      {ω | Function.hittingAfter ω {F} 0 < Function.hittingAfter ω {u} 1})
    (hesc_v : 0 < (markovChainLaw (Measure.dirac v) (conductanceKernel c)).real
      {ω | Function.hittingAfter ω {F} 0 < Function.hittingAfter ω {v} 1}) :
    vertexConductance c u *
        (markovChainLaw (Measure.dirac u) (conductanceKernel c)).real
          {ω | Function.hittingAfter ω {v} 0 < Function.hittingAfter ω {F} 0} /
        (markovChainLaw (Measure.dirac v) (conductanceKernel c)).real
          {ω | Function.hittingAfter ω {F} 0 < Function.hittingAfter ω {v} 1} =
      vertexConductance c v *
        (markovChainLaw (Measure.dirac v) (conductanceKernel c)).real
          {ω | Function.hittingAfter ω {u} 0 < Function.hittingAfter ω {F} 0} /
        (markovChainLaw (Measure.dirac u) (conductanceKernel c)).real
          {ω | Function.hittingAfter ω {F} 0 < Function.hittingAfter ω {u} 1} := by
  rw [div_eq_div_iff hesc_v.ne' hesc_u.ne']; exact killed_green_reversibility hc huF hvF hhit

private lemma hasSum_avoidVisit_singleton_target [Fintype V] {c : V → V → ℝ≥0}
    {a F : V} (haF : a ≠ F)
    (hhit : ∀ z : V, markovChainLaw (Measure.dirac z) (conductanceKernel c)
      {ω | Function.hittingAfter ω {F} 0 ≠ ⊤} = 1)
    (hesc : 0 < (markovChainLaw (Measure.dirac a) (conductanceKernel c)).real
      {ω | Function.hittingAfter ω {F} 0 < Function.hittingAfter ω {a} 1})
    (x : V) :
    HasSum
      (fun L : ℕ ↦ (markovChainLaw (Measure.dirac x) (conductanceKernel c)).real
        (avoidVisitEvent {F} a L))
      ((conductanceKernel c).hitBeforeProb {a} {F} x /
        (markovChainLaw (Measure.dirac a) (conductanceKernel c)).real
          {ω | Function.hittingAfter ω {F} 0 < Function.hittingAfter ω {a} 1}) := by
  classical
  let κ := conductanceKernel c
  set esc := (markovChainLaw (Measure.dirac a) κ).real
    {ω | Function.hittingAfter ω {F} 0 < Function.hittingAfter ω {a} 1}
  let u : V → ℝ := fun z ↦ κ.hitBeforeProb {a} {F} z / esc
  refine hasSum_avoidVisitProb_of_poisson (u := u) κ (fun z hz ↦ ?_) (fun z hzF ↦ ?_) (hhit x)
  · rw [Set.mem_singleton_iff.mp hz]; simp [u]
  · have hzF' : z ≠ F := Set.mem_singleton_iff.not.mp hzF
    have hsum_u : ∑ y : V, (κ z).real {y} * u y =
        (∑ y : V, (κ z).real {y} * κ.hitBeforeProb {a} {F} y) / esc := by
      simp_rw [u, div_eq_mul_inv, ← mul_assoc, ← Finset.sum_mul]
    by_cases hza : z = a
    · subst hza
      have ha1 : κ.hitBeforeProb {z} {F} z = 1 :=
        κ.hitBeforeProb_of_mem_left (measurableSet_singleton z) (measurableSet_singleton F)
          (Set.mem_singleton z) (Set.mem_singleton_iff.not.mpr hzF')
      have hesc_eq := one_sub_sum_hitBeforeProb_eq_escape κ hzF
        (fun w ↦ hit_union_singleton_of_hit (hhit w))
      rw [ite_eq_left rfl, hsum_u]; dsimp only [u]; rw [ha1]; field_simp [hesc.ne']; linarith
    · rw [ite_eq_right hza, zero_add, hsum_u]; dsimp only [u]; congr 1
      have hh := κ.hitBeforeProb_eq_integral (x := z) (measurableSet_singleton a)
        (measurableSet_singleton F) (by simp [hza, hzF'])
      rw [hh, integral_fintype Integrable.of_finite]; simp [smul_eq_mul]

/-- **Start-incident LERW edge-traversal formula.** On a finite conductance network `c`, for
`N ≠ F`, `u ≠ N`, almost-sure hitting of `{F}` from every vertex, and
`0 < effectiveConductance c {N} {F}`, the probability under `ℙ_N` that the forward loop-erased walk
stopped at `{F}` traverses `s(N, u)` is `(c N u : ℝ) * ℙ_u(τ_F < τ_N) / C_eff(c; {N}, {F})`. -/
theorem start_edge_loopErasedEdges_prob [Fintype V] [DecidableEq V] {c : V → V → ℝ≥0}
    (hc : IsConductanceNetwork c) {N F u : V} (hNF : N ≠ F) (huN : u ≠ N)
    (hhit : ∀ x : V, markovChainLaw (Measure.dirac x) (conductanceKernel c)
      {ω | Function.hittingAfter ω {F} 0 ≠ ⊤} = 1)
    (hceff : 0 < effectiveConductance c {N} {F}) :
    (markovChainLaw (Measure.dirac N) (conductanceKernel c)).real
        {ω | s(N, u) ∈ loopErasedEdges F ω} =
      (c N u : ℝ) *
        (markovChainLaw (Measure.dirac u) (conductanceKernel c)).real
          {ω | Function.hittingAfter ω {F} 0 < Function.hittingAfter ω {N} 0} /
        effectiveConductance c {N} {F} := by
  let κ := conductanceKernel c
  have heff_eq := effectiveConductance_singleton_eq_mul_escape hc
    (Set.mem_singleton_iff.not.mpr hNF) (fun x ↦ hit_union_singleton_of_hit (hhit x))
  set esc := (markovChainLaw (Measure.dirac N) κ).real
    {ω | Function.hittingAfter ω {F} 0 < Function.hittingAfter ω {N} 1}
  have hvpos : 0 < vertexConductance c N := by
    by_contra! hvle
    have hv0 : vertexConductance c N = 0 := le_antisymm hvle (vertexConductance_nonneg c N)
    linarith [heff_eq ▸ (by rw [hv0, zero_mul] : vertexConductance c N * esc = 0)]
  have hesc_pos : 0 < esc := by
    by_contra! hele
    have he0 : esc = 0 := le_antisymm hele measureReal_nonneg
    linarith [heff_eq ▸ (by rw [he0, mul_zero] : vertexConductance c N * esc = 0)]
  let E : Set (ℕ → V) := hitBeforeEvent {F} {N}
  have hEm : MeasurableSet E :=
    measurableSet_hitBeforeEvent (measurableSet_singleton F) (measurableSet_singleton N)
  let A : ℕ → Set (ℕ → V) := fun L ↦
    {ω | ω ∈ avoidVisitEvent {F} N L ∧ ω (L + 1) = u ∧ (shift V)^[L + 1] ω ∈ E}
  have hAm : ∀ L : ℕ, MeasurableSet (A L) := fun L ↦
    (avoidVisitEvent_measurableSet {F} N L).inter
      (((measurableSet_singleton u).preimage (measurable_pi_apply (L + 1))).inter
        (hEm.preimage (measurable_shift_iterate (L + 1))))
  have hdisj_lt : ∀ {L₁ L₂ : ℕ}, L₁ < L₂ → Disjoint (A L₁) (A L₂) := fun {L₁ L₂} hlt ↦
    Set.disjoint_left.mpr fun ω h1 h2 ↦ by
      have hτF_lt := mem_hitBeforeEvent_iff.mp h1.2.2
      obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt hτF_lt)
      have hωF : ω (r + (L₁ + 1)) = F := by
        simpa [shift_iterate_apply] using (hittingAfter_singleton_eq_coe_iff.mp hr.symm).1
      by_cases hle : r + (L₁ + 1) ≤ L₂
      · exact h2.1.1 (r + (L₁ + 1)) hle (Set.mem_singleton_iff.mpr hωF)
      · have hω_shift_N : ((shift V)^[L₁ + 1] ω) (L₂ - (L₁ + 1)) = N := by
          rw [shift_iterate_apply, Nat.sub_add_cancel (Nat.succ_le_of_lt hlt)]; exact h2.1.2
        have hN_le := Function.hittingAfter_le_of_mem
          (Nat.zero_le (L₂ - (L₁ + 1))) (Set.mem_singleton_iff.mpr hω_shift_N)
        rw [← hr] at hτF_lt
        exact not_lt_of_ge (hN_le.trans (WithTop.coe_le_coe.mpr (by omega))) hτF_lt
  have hdisj : Pairwise fun L₁ L₂ ↦ Disjoint (A L₁) (A L₂) := fun _ _ hne ↦
    (lt_or_gt_of_ne hne).elim hdisj_lt fun h ↦ (hdisj_lt h).symm
  have hae_eq : ({ω : ℕ → V | s(N, u) ∈ loopErasedEdges F ω} : Set (ℕ → V)) =ᵐ[
      markovChainLaw (Measure.dirac N) κ] (⋃ L : ℕ, A L) := by
    filter_upwards [κ.ae_eval_zero_eq_self N,
      ae_hittingAfter_ne_top_of_eq_one (measurableSet_singleton F) (hhit N)] with ω h0 hfin
    obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hfin
    obtain ⟨hmF, hbeforeF⟩ := hittingAfter_singleton_eq_coe_iff.mp hm.symm
    rw [start_edge_mem_loopErasedEdges_iff hNF huN h0 hm.symm, Set.mem_iUnion]
    have hshift_F : ∀ L < m, Function.hittingAfter ((shift V)^[L + 1] ω) {F} 0 =
        ((m - (L + 1) : ℕ) : WithTop ℕ) := fun L hLm ↦
      hittingAfter_singleton_eq_coe_iff.mpr
        ⟨by simp [shift_iterate_apply, Nat.sub_add_cancel (Nat.succ_le_of_lt hLm), hmF],
          fun j hj hjF ↦
            hbeforeF (j + (L + 1)) (by omega) (by simpa [shift_iterate_apply] using hjF)⟩
    refine ⟨fun ⟨L, hLm, hωL, hnext, hnoN⟩ ↦ ⟨L, ?_⟩, fun ⟨L, hAL⟩ ↦ ?_⟩
    · refine ⟨⟨fun k hk hkF ↦ hbeforeF k (lt_of_le_of_lt hk hLm) (Set.mem_singleton_iff.mp hkF),
        hωL⟩, hnext, ?_⟩
      dsimp only [E]; rw [mem_hitBeforeEvent_iff, hshift_F L hLm]; by_contra! hle
      obtain ⟨j, hj⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_le_ne_top WithTop.coe_ne_top hle)
      have hjN := (hittingAfter_singleton_eq_coe_iff.mp hj.symm).1
      rw [← hj] at hle; have hjr : j ≤ m - (L + 1) := WithTop.coe_le_coe.mp hle
      exact hnoN (j + (L + 1)) (by omega) (by omega) (by simpa [shift_iterate_apply] using hjN)
    · have hLm : L < m := by by_contra! hge; exact hAL.1.1 m hge (Set.mem_singleton_iff.mpr hmF)
      refine ⟨L, hLm, hAL.1.2, hAL.2.1, fun j hLj hjm hjN ↦ ?_⟩
      have hltE := mem_hitBeforeEvent_iff.mp hAL.2.2; rw [hshift_F L hLm] at hltE
      have hshN : ((shift V)^[L + 1] ω) (j - (L + 1)) = N := by
        rw [shift_iterate_apply, Nat.sub_add_cancel (Nat.succ_le_of_lt hLj)]; exact hjN
      have hleN := Function.hittingAfter_le_of_mem
        (Nat.zero_le (j - (L + 1))) (Set.mem_singleton_iff.mpr hshN)
      exact not_lt_of_ge (hleN.trans (WithTop.coe_le_coe.mpr (Nat.sub_le_sub_right hjm _))) hltE
  have hsum_visit := hasSum_avoidVisit_singleton_target hNF hhit hesc_pos N
  rw [κ.hitBeforeProb_of_mem_left (measurableSet_singleton N) (measurableSet_singleton F)
    (Set.mem_singleton N) (Set.mem_singleton_iff.not.mpr hNF)] at hsum_visit
  have hsum_A : HasSum (fun L : ℕ ↦ (markovChainLaw (Measure.dirac N) κ).real (A L))
      ((1 / esc) * ((κ N).real {u} * (markovChainLaw (Measure.dirac u) κ).real E)) := by
    have hterm : (fun L : ℕ ↦ (markovChainLaw (Measure.dirac N) κ).real (A L)) =
        fun L : ℕ ↦ (markovChainLaw (Measure.dirac N) κ).real (avoidVisitEvent {F} N L) *
          ((κ N).real {u} * (markovChainLaw (Measure.dirac u) κ).real E) :=
      funext fun L ↦ by rw [avoidVisit_step_shift_prob_real κ N u L hEm N, mul_assoc]
    rw [hterm]; exact hsum_visit.mul_right _
  rw [measureReal_congr hae_eq, measureReal_iUnion_nat hdisj hAm hsum_A,
    conductanceKernel_real_singleton_of_pos hvpos, heff_eq]
  simp only [E, hitBeforeEvent_def, κ]; field_simp [hesc_pos.ne', hvpos.ne']

/-- **Target-incident LERW edge-traversal formula (Green-potential form).** On a finite conductance
network `c`, for `N ≠ F`, `u ≠ F`, almost-sure hitting of `{F}` from every vertex, and
`0 < vertexConductance c u * ℙ_u(τ_F < τ_u^+)`, the probability under `ℙ_N` that the forward
loop-erased walk stopped at `{F}` traverses `s(u, F)` equals
`(c u F : ℝ) * ℙ_N(τ_u < τ_F) / (π_c(u) * ℙ_u(τ_F < τ_u^+))`. -/
theorem target_edge_loopErasedEdges_prob_eq_div_escape [Fintype V] [DecidableEq V] {c : V → V → ℝ≥0}
    {N F u : V} (hNF : N ≠ F) (huF : u ≠ F)
    (hhit : ∀ x : V, markovChainLaw (Measure.dirac x) (conductanceKernel c)
      {ω | Function.hittingAfter ω {F} 0 ≠ ⊤} = 1)
    (hpos : 0 < vertexConductance c u *
      (markovChainLaw (Measure.dirac u) (conductanceKernel c)).real
        {ω | Function.hittingAfter ω {F} 0 < Function.hittingAfter ω {u} 1}) :
    (markovChainLaw (Measure.dirac N) (conductanceKernel c)).real
        {ω | s(u, F) ∈ loopErasedEdges F ω} =
      (c u F : ℝ) *
        (markovChainLaw (Measure.dirac N) (conductanceKernel c)).real
          {ω | Function.hittingAfter ω {u} 0 < Function.hittingAfter ω {F} 0} /
        (vertexConductance c u *
          (markovChainLaw (Measure.dirac u) (conductanceKernel c)).real
            {ω | Function.hittingAfter ω {F} 0 < Function.hittingAfter ω {u} 1}) := by
  let κ := conductanceKernel c
  set esc := (markovChainLaw (Measure.dirac u) κ).real
    {ω | Function.hittingAfter ω {F} 0 < Function.hittingAfter ω {u} 1}
  have hvpos : 0 < vertexConductance c u := by
    by_contra! hvle
    have hv0 : vertexConductance c u = 0 := le_antisymm hvle (vertexConductance_nonneg c u)
    linarith [show vertexConductance c u * esc = 0 by rw [hv0, zero_mul]]
  have hesc_pos : 0 < esc := by
    by_contra! hele
    have he0 : esc = 0 := le_antisymm hele measureReal_nonneg
    linarith [show vertexConductance c u * esc = 0 by rw [he0, mul_zero]]
  let A : ℕ → Set (ℕ → V) := fun L ↦
    {ω | ω ∈ avoidVisitEvent {F} u L ∧ ω (L + 1) = F ∧
      (shift V)^[L + 1] ω ∈ (Set.univ : Set (ℕ → V))}
  have hAm : ∀ L : ℕ, MeasurableSet (A L) := fun L ↦
    (avoidVisitEvent_measurableSet {F} u L).inter
      (((measurableSet_singleton F).preimage (measurable_pi_apply (L + 1))).inter
        MeasurableSet.univ)
  have hdisj_lt : ∀ {L₁ L₂ : ℕ}, L₁ < L₂ → Disjoint (A L₁) (A L₂) := fun hlt ↦
    Set.disjoint_left.mpr fun ω h1 h2 ↦
      h2.1.1 (_ + 1) (Nat.succ_le_of_lt hlt) (Set.mem_singleton_iff.mpr h1.2.1)
  have hdisj : Pairwise fun L₁ L₂ ↦ Disjoint (A L₁) (A L₂) := fun _ _ hne ↦
    (lt_or_gt_of_ne hne).elim hdisj_lt fun h ↦ (hdisj_lt h).symm
  have hae_eq : ({ω : ℕ → V | s(u, F) ∈ loopErasedEdges F ω} : Set (ℕ → V)) =ᵐ[
      markovChainLaw (Measure.dirac N) κ] (⋃ L : ℕ, A L) := by
    filter_upwards [κ.ae_eval_zero_eq_self N,
      ae_hittingAfter_ne_top_of_eq_one (measurableSet_singleton F) (hhit N)] with ω h0 hfin
    obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hfin
    obtain ⟨hmF, hbeforeF⟩ := hittingAfter_singleton_eq_coe_iff.mp hm.symm
    have hm_pos : 0 < m := Nat.pos_of_ne_zero fun hm0 ↦ hNF (h0 ▸ hm0 ▸ hmF)
    change s(u, F) ∈ loopErasedEdges F ω ↔ ω ∈ ⋃ L : ℕ, A L
    rw [target_edge_mem_loopErasedEdges_iff hNF huF h0 hm.symm, Set.mem_iUnion]
    refine ⟨fun hprev ↦ ⟨m - 1, ⟨fun k hk hkF ↦ hbeforeF k (by omega)
        (Set.mem_singleton_iff.mp hkF), hprev⟩,
        by rw [Nat.sub_add_cancel hm_pos]; exact hmF, trivial⟩, fun ⟨L, hAL⟩ ↦ ?_⟩
    have hm_eq : m = L + 1 := by
      have hle : m ≤ L + 1 := WithTop.coe_le_coe.mp (hm ▸ Function.hittingAfter_le_of_mem
        (Nat.zero_le _) (Set.mem_singleton_iff.mpr hAL.2.1))
      have hlt : L < m := by by_contra! hge; exact hAL.1.1 m hge (Set.mem_singleton_iff.mpr hmF)
      omega
    rw [hm_eq, Nat.add_sub_cancel]; exact hAL.1.2
  have hsum_A : HasSum (fun L : ℕ ↦ (markovChainLaw (Measure.dirac N) κ).real (A L))
      ((κ.hitBeforeProb {u} {F} N / esc) * (κ u).real {F}) := by
    have hterm : (fun L : ℕ ↦ (markovChainLaw (Measure.dirac N) κ).real (A L)) =
        fun L : ℕ ↦ (markovChainLaw (Measure.dirac N) κ).real (avoidVisitEvent {F} u L) *
          (κ u).real {F} := funext fun L ↦ by
      rw [avoidVisit_step_shift_prob_real κ u F L MeasurableSet.univ N, probReal_univ, mul_one]
    rw [hterm]; exact (hasSum_avoidVisit_singleton_target huF hhit hesc_pos N).mul_right _
  rw [measureReal_congr hae_eq, measureReal_iUnion_nat hdisj hAm hsum_A,
    conductanceKernel_real_singleton_of_pos hvpos, Kernel.hitBeforeProb_def, hitBeforeEvent_def]
  simp only [κ]; field_simp [hesc_pos.ne', hvpos.ne']

/-- **Target-incident LERW edge-traversal formula (effective-conductance form).** On a finite
conductance network `c`, for `N ≠ F`, `u ≠ F`, almost-sure hitting of `{F}` from every vertex,
`0 < effectiveConductance c {N} {F}`, and `0 < π_c(u) * ℙ_u(τ_F < τ_u^+)`, the probability under
`ℙ_N` that the forward loop-erased walk stopped at `{F}` traverses `s(u, F)` equals
`(c u F : ℝ) * ℙ_u(τ_N < τ_F) / C_eff(c; {N}, {F})`. -/
theorem target_edge_loopErasedEdges_prob [Fintype V] [DecidableEq V] {c : V → V → ℝ≥0}
    (hc : IsConductanceNetwork c) {N F u : V} (hNF : N ≠ F) (huF : u ≠ F)
    (hhit : ∀ x : V, markovChainLaw (Measure.dirac x) (conductanceKernel c)
      {ω | Function.hittingAfter ω {F} 0 ≠ ⊤} = 1)
    (hceff : 0 < effectiveConductance c {N} {F})
    (hpos : 0 < vertexConductance c u *
      (markovChainLaw (Measure.dirac u) (conductanceKernel c)).real
        {ω | Function.hittingAfter ω {F} 0 < Function.hittingAfter ω {u} 1}) :
    (markovChainLaw (Measure.dirac N) (conductanceKernel c)).real
        {ω | s(u, F) ∈ loopErasedEdges F ω} =
      (c u F : ℝ) *
        (markovChainLaw (Measure.dirac u) (conductanceKernel c)).real
          {ω | Function.hittingAfter ω {N} 0 < Function.hittingAfter ω {F} 0} /
        effectiveConductance c {N} {F} := by
  have heff_eq := effectiveConductance_singleton_eq_mul_escape hc
    (Set.mem_singleton_iff.not.mpr hNF) (fun x ↦ hit_union_singleton_of_hit (hhit x))
  have hrev := killed_green_reversibility hc hNF huF hhit
  rw [target_edge_loopErasedEdges_prob_eq_div_escape hNF huF hhit hpos, heff_eq,
    div_eq_div_iff hpos.ne' (heff_eq ▸ hceff).ne']
  linear_combination (c u F : ℝ) * hrev

end KilledGreenAndBoundaryLERW

end ProbabilityTheory

/-! ### 3. Concrete `Fin 3` Positive and Negative Witnesses -/

/-- **Concrete `Fin 3` witnesses for `List.loopErase`:** chronological loop erasure fixes
`[0, 1, 2]`, collapses `[0, 1, 2, 1, 2]` to `[0, 1, 2]`, and erases `[0, 1, 0, 2]` to `[0, 2]`. -/
theorem List.loopErase_fin_three_witness :
    ([(0 : Fin 3), 1, 2] : List (Fin 3)).loopErase = [0, 1, 2] ∧
    ([(0 : Fin 3), 1, 2, 1, 2] : List (Fin 3)).loopErase = [0, 1, 2] ∧
    ([(0 : Fin 3), 1, 0, 2] : List (Fin 3)).loopErase = [0, 2] ∧
    ([(0 : Fin 3), 1, 0, 2] : List (Fin 3)).loopErase ≠ [0, 1, 0, 2] := by decide

/-- **Concrete `Fin 3` positive and negative witnesses for `ProbabilityTheory.loopErasedEdges`:**
on `0 → 1 → 0 → 2` hitting `2` at time `3`, `s(0, 1)` is erased from `loopErasedEdges 2` while
`s(0, 2)` is retained; on the constant path at `0`, `loopErasedEdges 2` is empty. -/
theorem ProbabilityTheory.loopErasedEdges_fin_three_witness :
    let ω : ℕ → Fin 3 := fun k ↦ match k with | 0 => 0 | 1 => 1 | 2 => 0 | _ => 2
    s((0 : Fin 3), 2) ∈ loopErasedEdges 2 ω ∧
    s((0 : Fin 3), 1) ∉ loopErasedEdges 2 ω ∧
    loopErasedEdges (2 : Fin 3) (fun _ ↦ 0) = ∅ := by
  intro ω
  have hhit : Function.hittingAfter ω {(2 : Fin 3)} 0 = (3 : WithTop ℕ) :=
    hittingAfter_singleton_eq_coe_iff.mpr ⟨rfl, fun k hk ↦ by interval_cases k <;> decide⟩
  have htop : Function.hittingAfter (fun _ : ℕ ↦ (0 : Fin 3)) {(2 : Fin 3)} 0 = ⊤ := by
    rw [Function.hittingAfter_eq_top_iff]; simp
  rw [loopErasedEdges_of_eq_coe hhit, loopErasedEdges_of_eq_top htop]
  refine ⟨?_, ?_, rfl⟩
  · change s((0 : Fin 3), 2) ∈ List.zipWith (s(·, ·)) ([0, 1, 0, 2] : List (Fin 3)).loopErase
      ([0, 1, 0, 2] : List (Fin 3)).loopErase.tail; decide
  · change s((0 : Fin 3), 1) ∉ List.zipWith (s(·, ·)) ([0, 1, 0, 2] : List (Fin 3)).loopErase
      ([0, 1, 0, 2] : List (Fin 3)).loopErase.tail; decide

namespace SimpleGraph

private lemma hit_two_eq_one_of_connected {G : SimpleGraph (Fin 3)} (hG : G.Connected)
    (x : Fin 3) :
    markovChainLaw (Measure.dirac x) (conductanceKernel G.unitConductance)
      {ω | Function.hittingAfter ω {(2 : Fin 3)} 0 ≠ ⊤} = 1 := by
  let _ : Kernel.IsIrreducible Measure.count G.randomWalkKernel := isIrreducible_randomWalkKernel hG
  have hmean : (conductanceKernel G.unitConductance).meanSetHittingTime {(2 : Fin 3)} x ≠ ⊤ := by
    rw [← Kernel.meanHittingTime_def]
    simpa only [randomWalkKernel_def] using
      G.randomWalkKernel.meanHittingTime_ne_top_of_isIrreducible x 2
  exact (conductanceKernel G.unitConductance).hittingAfter_ne_top_of_meanSetHittingTime_ne_top
    (measurableSet_singleton 2) hmean

private lemma hitBeforeProb_two_zero_eq_half {G : SimpleGraph (Fin 3)} (hG : G.Connected)
    (h01 : G.Adj 0 1) (h12 : G.Adj 1 2) :
    (markovChainLaw (Measure.dirac (1 : Fin 3)) (conductanceKernel G.unitConductance)).real
      {ω | Function.hittingAfter ω {(2 : Fin 3)} 0 <
        Function.hittingAfter ω {(0 : Fin 3)} 0} = 1 / 2 := by
  let κ := conductanceKernel G.unitConductance
  let u : Fin 3 → ℝ := ![0, 1 / 2, 1]
  have hv1 : vertexConductance G.unitConductance 1 = 2 := by
    rw [vertexConductance_def, Fin.sum_univ_three, unitConductance_of_adj h01.symm,
      unitConductance_self, unitConductance_of_adj h12]; norm_num
  have hpos1 : 0 < vertexConductance G.unitConductance 1 := by linarith
  have hhit_pair : ∀ x : Fin 3, markovChainLaw (Measure.dirac x) κ
      {ω | Function.hittingAfter ω ({(2 : Fin 3)} ∪ {0}) 0 ≠ ⊤} = 1 := fun x ↦
    le_antisymm prob_le_one ((hit_two_eq_one_of_connected hG x).symm.le.trans (measure_mono
      fun ω hω ↦ ne_top_of_le_ne_top hω
        (Function.hittingAfter_set_antitone ω 0 Set.subset_union_left)))
  have hharm1 : u 1 = ∫ y, u y ∂(κ 1) := by
    rw [integral_fintype Integrable.of_finite, Fin.sum_univ_three]; dsimp only [κ, u]
    rw [conductanceKernel_real_singleton_of_pos hpos1,
      conductanceKernel_real_singleton_of_pos hpos1,
      conductanceKernel_real_singleton_of_pos hpos1, hv1,
      unitConductance_of_adj h01.symm, unitConductance_self, unitConductance_of_adj h12]; norm_num
  have huniq : u 1 = κ.hitBeforeProb {(2 : Fin 3)} {(0 : Fin 3)} 1 :=
    κ.eq_hitBeforeProb_of_bounded (B := {(2 : Fin 3)}) (C := {(0 : Fin 3)}) (u := u)
      (measurableSet_singleton 2) (measurableSet_singleton 0) (by simp) hhit_pair
      (measurable_of_countable _) ⟨1, fun z ↦ by fin_cases z <;> dsimp [u] <;> norm_num⟩
      (fun z hz ↦ by rw [Set.mem_singleton_iff.mp hz]; rfl)
      (fun z hz ↦ by rw [Set.mem_singleton_iff.mp hz]; rfl)
      (fun z hz ↦ by
        fin_cases z
        · exact absurd (Or.inr rfl) hz
        · exact hharm1
        · exact absurd (Or.inl rfl) hz) 1
  have hu1 : u 1 = 1 / 2 := rfl
  rw [← hitBeforeEvent_def, ← Kernel.hitBeforeProb_def]
  exact huniq.symm.trans hu1

/-- **Concrete LERW boundary witness on `pathGraph 3`:** started at `0` and stopped at `2`, the
loop-erased walk traverses `s(0, 1)` with probability `1` and non-edge `s(0, 2)` with probability
`0`. -/
theorem start_edge_loopErasedEdges_prob_pathGraph_three :
    (markovChainLaw (Measure.dirac (0 : Fin 3))
      (conductanceKernel (pathGraph 3).unitConductance)).real
        {ω | s((0 : Fin 3), 1) ∈ loopErasedEdges 2 ω} = 1 ∧
    (markovChainLaw (Measure.dirac (0 : Fin 3))
      (conductanceKernel (pathGraph 3).unitConductance)).real
        {ω | s((0 : Fin 3), 2) ∈ loopErasedEdges 2 ω} = 0 := by
  have hc := isConductanceNetwork_unitConductance (pathGraph 3)
  have hhit := hit_two_eq_one_of_connected (connected_pathGraph_add_one 2)
  have hceff : 0 < effectiveConductance (pathGraph 3).unitConductance {(0 : Fin 3)} {2} := by
    rw [effectiveConductance_pathGraph_three]; norm_num
  refine ⟨?_, ?_⟩
  · rw [start_edge_loopErasedEdges_prob hc (by decide) (by decide) hhit hceff,
      unitConductance_of_adj (by decide : (pathGraph 3).Adj 0 1),
      hitBeforeProb_two_zero_eq_half (connected_pathGraph_add_one 2) (by decide) (by decide),
      effectiveConductance_pathGraph_three]; norm_num
  · rw [start_edge_loopErasedEdges_prob hc (by decide) (by decide) hhit hceff,
      unitConductance_of_not_adj (by decide : ¬ (pathGraph 3).Adj 0 2)]; norm_num

/-- **Concrete LERW boundary witness on `⊤ : SimpleGraph (Fin 3)`:** started at `0` and stopped at
`2`, the loop-erased walk traverses `s(0, 1)` with probability `1 / 3` and `s(0, 2)` with
probability `2 / 3`. -/
theorem start_edge_loopErasedEdges_prob_top_fin_three :
    (markovChainLaw (Measure.dirac (0 : Fin 3))
      (conductanceKernel (⊤ : SimpleGraph (Fin 3)).unitConductance)).real
        {ω | s((0 : Fin 3), 1) ∈ loopErasedEdges 2 ω} = 1 / 3 ∧
    (markovChainLaw (Measure.dirac (0 : Fin 3))
      (conductanceKernel (⊤ : SimpleGraph (Fin 3)).unitConductance)).real
        {ω | s((0 : Fin 3), 2) ∈ loopErasedEdges 2 ω} = 2 / 3 := by
  have hc := isConductanceNetwork_unitConductance (⊤ : SimpleGraph (Fin 3))
  have hhit := hit_two_eq_one_of_connected (G := (⊤ : SimpleGraph (Fin 3))) connected_top
  have hceff : 0 < effectiveConductance (⊤ : SimpleGraph (Fin 3)).unitConductance
      {(0 : Fin 3)} {2} := by rw [effectiveConductance_top_fin_three]; norm_num
  refine ⟨?_, ?_⟩
  · rw [start_edge_loopErasedEdges_prob hc (by decide) (by decide) hhit hceff,
      unitConductance_of_adj (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 0 1),
      hitBeforeProb_two_zero_eq_half connected_top (by decide) (by decide),
      effectiveConductance_top_fin_three]; norm_num
  · have h1 :=
      (conductanceKernel (⊤ : SimpleGraph (Fin 3)).unitConductance).hitBeforeProb_of_mem_left
        (measurableSet_singleton (2 : Fin 3)) (measurableSet_singleton (0 : Fin 3))
        (Set.mem_singleton 2) (by simp)
    rw [Kernel.hitBeforeProb_def, hitBeforeEvent_def] at h1
    rw [start_edge_loopErasedEdges_prob hc (by decide) (by decide) hhit hceff,
      unitConductance_of_adj (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 0 2), h1,
      effectiveConductance_top_fin_three]; norm_num

end SimpleGraph

end
