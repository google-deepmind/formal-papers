module

public import PaperLib.Combinatorics.Digraph.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset

import Mathlib.Data.Fintype.Card

/-!
# Path-Complete Labeled Digraphs, Reachability Graphs, Observer Graphs, and De Bruijn Graphs

Combinatorial theory of path-complete edge-labeled directed graphs
(Angeli–Athanasopoulos–Jungers–Philippe 2017; Ahmadi–Jungers–Parrilo–Roozbehani 2014;
Ninite–Philippe–Jungers 2026) over mode alphabets `M` and state spaces `S`, modeled by
`G : M → Digraph S`:

1. **Walks, completeness, cocompleteness, and edge-reversal dualities**:
   `Digraph.unlabeled`, `Digraph.IsLabeledWalk`, `Digraph.IsPathComplete`,
   `Digraph.isPathComplete_iff_fin`, `Digraph.IsComplete`, `Digraph.IsCocomplete`, and
   edge-reversal dualities (`Digraph.isCocomplete_iff_isComplete_reverse`,
   `Digraph.isPathComplete_reverse_iff`).
2. **Reachability graphs**:
   `Digraph.IsRawReachabilityGraph`, `Digraph.IsReachabilityGraph`,
   `Digraph.lift_isLabeledWalk_of_backward`, `Digraph.IsReachabilityGraph.isPathComplete`, and
   canonical singleton and full-set reachability graphs.
3. **Observer graphs and the unique sink SCC $O^\star(\mathcal{G})$**:
   `Digraph.stepReachable`, `Digraph.wordReachable`, `(Digraph.observerNodes G,
   Digraph.observerGraph G)`, `Digraph.isPathComplete_iff_exists_isReachabilityGraph`, and
   `(Digraph.observerSinkNodes G, Digraph.observerSinkGraph G)`.
4. **Primal and dual labeled De Bruijn graphs**:
   `Digraph.primalDeBruijnAdj`, `Digraph.primalDeBruijnGraph`, and `Digraph.dualDeBruijnGraph`.
5. **Non-vacuity and sharpness witnesses**:
   `Fin 2` and `Fin 4` witnesses (`Digraph.witnessCocompleteGraph`,
   `Digraph.witnessMissingEdgeGraph`, `Digraph.witnessSinkSCCGraph`).

## Main declarations

- `Digraph.unlabeled`, `Digraph.IsLabeledWalk`, `Digraph.IsPathComplete`,
  `Digraph.isPathComplete_iff_fin`, `Digraph.IsComplete`, `Digraph.IsCocomplete`,
  `Digraph.isCocomplete_iff_isComplete_reverse`, `Digraph.isPathComplete_reverse_iff`,
  `Digraph.IsComplete.isPathComplete`, `Digraph.IsCocomplete.isPathComplete`
- `Digraph.IsRawReachabilityGraph`, `Digraph.IsReachabilityGraph`,
  `Digraph.lift_isLabeledWalk_of_backward`, `Digraph.IsReachabilityGraph.isPathComplete`,
  `Digraph.singletonNodes`, `Digraph.singletonReachabilityGraph`, `Digraph.univNodes`,
  `Digraph.univReachabilityGraph`, `Digraph.IsComplete.isReachabilityGraph_singleton`,
  `Digraph.IsCocomplete.isReachabilityGraph_univ`
- `Digraph.stepReachable`, `Digraph.wordReachable`, `Digraph.observerNodes`,
  `Digraph.observerGraph`, `Digraph.IsPathComplete.isReachabilityGraph_observer`,
  `Digraph.isPathComplete_iff_exists_isReachabilityGraph`, `Digraph.observerSinkNodes`,
  `Digraph.observerSinkGraph`, `Digraph.mem_observerSinkNodes_iff_of_isMinCard`,
  `Digraph.observerSinkGraph_isStronglyConnected`, `Digraph.eq_observerSinkNodes_of_isSinkSCC`,
  `Digraph.IsPathComplete.isReachabilityGraph_observerSink`
- `Digraph.primalDeBruijnAdj`, `Digraph.primalDeBruijnGraph`, `Digraph.dualDeBruijnGraph`,
  `Digraph.isComplete_primalDeBruijnGraph`, `Digraph.isCocomplete_dualDeBruijnGraph`,
  `Digraph.isPathComplete_primalDeBruijnGraph`, `Digraph.isPathComplete_dualDeBruijnGraph`
- `Digraph.witnessCocompleteGraph`, `Digraph.witnessMissingEdgeGraph`, `Digraph.witnessSinkSCCGraph`
-/

@[expose] public section

namespace Digraph

section UnlabeledProjection
variable {M S : Type*}

/-- The unlabeled projection of `G : M → Digraph S`. -/
def unlabeled (G : M → Digraph S) : Digraph S where Adj a b := ∃ i : M, (G i).Adj a b

lemma unlabeled_def (G : M → Digraph S) :
    unlabeled G = ⟨fun a b ↦ ∃ i : M, (G i).Adj a b⟩ := rfl

@[simp, grind =] theorem unlabeled_adj (G : M → Digraph S) (a b : S) :
    (unlabeled G).Adj a b ↔ ∃ i : M, (G i).Adj a b := .rfl

end UnlabeledProjection

section LabeledWalksAndCompleteness
variable {M S : Type*}

/-- A vertex list `v : List S` is a labeled walk along `w : List M` in `G` if `v.length =
w.length + 1` and consecutive states `v[k]`, `v[k + 1]` are joined by a `w[k]`-arc. -/
def IsLabeledWalk (G : M → Digraph S) (w : List M) (v : List S) : Prop :=
  v.length = w.length + 1 ∧ ∀ (k : ℕ) (hk : k < w.length) (hkv : k < v.length)
    (hk1 : k + 1 < v.length), (G w[k]).Adj v[k] v[k + 1]

lemma isLabeledWalk_def (G : M → Digraph S) (w : List M) (v : List S) :
    IsLabeledWalk G w v = (v.length = w.length + 1 ∧ ∀ (k : ℕ) (hk : k < w.length)
      (hkv : k < v.length) (hk1 : k + 1 < v.length), (G w[k]).Adj v[k] v[k + 1]) := rfl

@[grind =] theorem isLabeledWalk_iff (G : M → Digraph S) (w : List M) (v : List S) :
    IsLabeledWalk G w v ↔ (v.length = w.length + 1 ∧ ∀ (k : ℕ) (hk : k < w.length)
      (hkv : k < v.length) (hk1 : k + 1 < v.length), (G w[k]).Adj v[k] v[k + 1]) := .rfl

theorem IsLabeledWalk.length_eq {G : M → Digraph S} {w : List M} {v : List S}
    (h : IsLabeledWalk G w v) : v.length = w.length + 1 := h.1

theorem IsLabeledWalk.ne_nil {G : M → Digraph S} {w : List M} {v : List S}
    (h : IsLabeledWalk G w v) : v ≠ [] := fun hv ↦ by
  have hlen := h.1; rw [hv] at hlen; simp at hlen

@[simp, grind =] theorem isLabeledWalk_nil (G : M → Digraph S) (v : List S) :
    IsLabeledWalk G [] v ↔ v.length = 1 := by simp [IsLabeledWalk]

theorem isLabeledWalk_nil_iff_exists (G : M → Digraph S) (v : List S) :
    IsLabeledWalk G [] v ↔ ∃ a : S, v = [a] := by rw [isLabeledWalk_nil, List.length_eq_one_iff]

@[simp, grind =] theorem isLabeledWalk_cons (G : M → Digraph S) (i : M) (w : List M)
    (v : List S) : IsLabeledWalk G (i :: w) v ↔ ∃ a b : S, ∃ v' : List S,
      v = a :: b :: v' ∧ (G i).Adj a b ∧ IsLabeledWalk G w (b :: v') := by
  constructor
  · rintro ⟨hlen, hadj⟩; rcases v with _ | ⟨a, _ | ⟨b, v'⟩⟩
    · simp at hlen
    · simp at hlen
    · exact ⟨a, b, v', rfl, hadj 0 (by simp) (by simp) (by simp), by simpa using hlen,
        fun k hk hkv hk1 ↦ hadj (k + 1) (Nat.succ_lt_succ hk)
          (Nat.succ_lt_succ hkv) (Nat.succ_lt_succ hk1)⟩
  · rintro ⟨a, b, v', rfl, hab, hlen, hadj⟩
    refine ⟨by simpa using hlen, fun k hk hkv hk1 ↦ ?_⟩
    cases k with
    | zero => exact hab
    | succ k =>
      exact hadj k (Nat.lt_of_succ_lt_succ hk)
        (Nat.lt_of_succ_lt_succ hkv) (Nat.lt_of_succ_lt_succ hk1)

theorem isLabeledWalk_cons_cons (G : M → Digraph S) (i : M) (w : List M) (a b : S)
    (v' : List S) :
    IsLabeledWalk G (i :: w) (a :: b :: v') ↔ (G i).Adj a b ∧ IsLabeledWalk G w (b :: v') := by
  rw [isLabeledWalk_cons]
  exact ⟨fun ⟨_, _, _, hEq, hab, hw⟩ ↦ by cases hEq; exact ⟨hab, hw⟩,
    fun ⟨hab, hw⟩ ↦ ⟨a, b, v', rfl, hab, hw⟩⟩

theorem isLabeledWalk_append_singleton {G : M → Digraph S} {w : List M} {v : List S}
    {a b : S} {i : M} (hw : IsLabeledWalk G w (v ++ [a])) (hadj : (G i).Adj a b) :
    IsLabeledWalk G (w ++ [i]) (v ++ [a, b]) := by
  induction w generalizing v with
  | nil =>
    have hlen := hw.length_eq
    simp only [List.length_append, List.length_singleton, List.length_nil] at hlen
    have hv : v = [] := List.length_eq_zero_iff.mp (by omega); subst hv; simp [hadj]
  | cons j w ih =>
    rcases v with _ | ⟨x, _ | ⟨y, v''⟩⟩
    · have hlen := hw.length_eq; simp at hlen
    · rw [List.singleton_append, isLabeledWalk_cons_cons] at hw
      simpa using (isLabeledWalk_cons_cons _ _ _ _ _ _).mpr ⟨hw.1, ih (v := []) hw.2⟩
    · rw [List.cons_append, List.cons_append, isLabeledWalk_cons_cons] at hw
      simpa using (isLabeledWalk_cons_cons _ _ _ _ _ _).mpr ⟨hw.1, ih (v := y :: v'') hw.2⟩

/-- Reversing the label word and vertex list of a labeled walk in `G` yields a labeled walk in
`fun i ↦ (G i).reverse`. -/
theorem IsLabeledWalk.reverse {G : M → Digraph S} {w : List M} {v : List S}
    (h : IsLabeledWalk G w v) : IsLabeledWalk (fun i ↦ (G i).reverse) w.reverse v.reverse := by
  induction w generalizing v with
  | nil => obtain ⟨a, rfl⟩ := (isLabeledWalk_nil_iff_exists G v).mp h; simp
  | cons i w ih =>
    obtain ⟨a, b, v', rfl, hab, hw⟩ := (isLabeledWalk_cons G i w v).mp h
    have hrev := ih hw; simp only [List.reverse_cons] at hrev ⊢
    simpa [List.append_assoc] using isLabeledWalk_append_singleton hrev hab

theorem isLabeledWalk_reverse_iff {G : M → Digraph S} {w : List M} {v : List S} :
    IsLabeledWalk (fun i ↦ (G i).reverse) w.reverse v.reverse ↔ IsLabeledWalk G w v :=
  ⟨fun h ↦ by simpa using h.reverse, IsLabeledWalk.reverse⟩

/-- A labeled walk from `a` to `b` in `G` induces `Relation.ReflTransGen (unlabeled G).Adj a b`. -/
theorem IsLabeledWalk.reflTransGen_unlabeled {G : M → Digraph S} {w : List M} {v : List S}
    (h : IsLabeledWalk G w v) {a b : S} (ha : v.head? = some a) (hb : v.getLast? = some b) :
    Relation.ReflTransGen (unlabeled G).Adj a b := by
  induction w generalizing v a with
  | nil =>
    obtain ⟨x, rfl⟩ := (isLabeledWalk_nil_iff_exists G v).mp h
    simp only [List.head?_singleton, List.getLast?_singleton, Option.some.injEq] at ha hb
    subst ha hb; exact .refl
  | cons i w ih =>
    obtain ⟨x, y, v', rfl, hxy, hw⟩ := (isLabeledWalk_cons G i w v).mp h
    simp only [List.head?_cons, Option.some.injEq] at ha; subst ha
    exact .head ⟨i, hxy⟩ (ih hw rfl (by simpa using hb))

/-- `G : M → Digraph S` is **path-complete** if every nonempty word `w : List M` labels a walk. -/
def IsPathComplete (G : M → Digraph S) : Prop :=
  ∀ w : List M, w ≠ [] → ∃ v : List S, IsLabeledWalk G w v

lemma isPathComplete_def (G : M → Digraph S) :
    IsPathComplete G = ∀ w : List M, w ≠ [] → ∃ v : List S, IsLabeledWalk G w v := rfl

@[grind =] theorem isPathComplete_iff (G : M → Digraph S) :
    IsPathComplete G ↔ ∀ w : List M, w ≠ [] → ∃ v : List S, IsLabeledWalk G w v := .rfl

/-- `Fin`-indexed characterization of path-completeness. -/
theorem isPathComplete_iff_fin (G : M → Digraph S) :
    IsPathComplete G ↔ ∀ (l : ℕ), 0 < l → ∀ w : Fin l → M,
      ∃ v : Fin (l + 1) → S, ∀ k : Fin l, (G (w k)).Adj (v k.castSucc) (v k.succ) := by
  constructor
  · intro hG l hl w; obtain ⟨v, hlen, hadj⟩ := hG (List.ofFn w) (by simp [Nat.ne_of_gt hl])
    have hlen' : v.length = l + 1 := by simpa using hlen
    refine ⟨fun k ↦ v[k.val]'(by omega), fun k ↦ ?_⟩
    simpa [Fin.val_castSucc, Fin.val_succ] using hadj k.val (by simp) (by omega) (by omega)
  · intro hfin w hw
    obtain ⟨v, hv⟩ := hfin w.length (List.length_pos_of_ne_nil hw) (fun k ↦ w[k.val])
    refine ⟨List.ofFn v, by simp, fun k hk hkv hk1 ↦ ?_⟩
    have h0 : (⟨k, by omega⟩ : Fin (w.length + 1)) = (⟨k, hk⟩ : Fin w.length).castSucc := rfl
    have h1 : (⟨k + 1, by omega⟩ : Fin (w.length + 1)) = (⟨k, hk⟩ : Fin w.length).succ := rfl
    simpa only [List.getElem_ofFn, h0, h1] using hv ⟨k, hk⟩

/-- If `M` is nonempty, any path-complete `M`-labeled digraph has a nonempty state space. -/
theorem IsPathComplete.nonempty_state [Nonempty M] {G : M → Digraph S}
    (hG : IsPathComplete G) : Nonempty S := by
  obtain ⟨i⟩ := ‹Nonempty M›; obtain ⟨v, hv⟩ := hG [i] (by simp)
  rcases v with _ | ⟨a, _⟩; exacts [absurd rfl hv.ne_nil, ⟨a⟩]

/-- On a nonempty state space, path-completeness extends to all words including `[]`. -/
theorem IsPathComplete.exists_isLabeledWalk [Nonempty S] {G : M → Digraph S}
    (hG : IsPathComplete G) (w : List M) : ∃ v : List S, IsLabeledWalk G w v := by
  by_cases hw : w = []
  · subst hw; obtain ⟨a⟩ := ‹Nonempty S›; exact ⟨[a], by simp⟩
  · exact hG w hw

/-- `G : M → Digraph S` is **complete** if every vertex has an outgoing `i`-arc for every `i`. -/
def IsComplete (G : M → Digraph S) : Prop := ∀ α : S, ∀ i : M, ∃ β : S, (G i).Adj α β

lemma isComplete_def (G : M → Digraph S) :
    IsComplete G = ∀ α : S, ∀ i : M, ∃ β : S, (G i).Adj α β := rfl

@[grind =] theorem isComplete_iff (G : M → Digraph S) :
    IsComplete G ↔ ∀ α : S, ∀ i : M, ∃ β : S, (G i).Adj α β := .rfl

/-- `G : M → Digraph S` is **cocomplete** if every vertex has an incoming `i`-arc for every `i`. -/
def IsCocomplete (G : M → Digraph S) : Prop := ∀ β : S, ∀ i : M, ∃ α : S, (G i).Adj α β

lemma isCocomplete_def (G : M → Digraph S) :
    IsCocomplete G = ∀ β : S, ∀ i : M, ∃ α : S, (G i).Adj α β := rfl

@[grind =] theorem isCocomplete_iff (G : M → Digraph S) :
    IsCocomplete G ↔ ∀ β : S, ∀ i : M, ∃ α : S, (G i).Adj α β := .rfl

theorem isCocomplete_iff_isComplete_reverse (G : M → Digraph S) :
    IsCocomplete G ↔ IsComplete (fun i ↦ (G i).reverse) := .rfl

theorem isComplete_iff_isCocomplete_reverse (G : M → Digraph S) :
    IsComplete G ↔ IsCocomplete (fun i ↦ (G i).reverse) := .rfl

/-- Path-completeness is invariant under reversing all edges of every mode. -/
theorem isPathComplete_reverse_iff (G : M → Digraph S) :
    IsPathComplete (fun i ↦ (G i).reverse) ↔ IsPathComplete G := by
  have fwd : ∀ H : M → Digraph S, IsPathComplete H →
      IsPathComplete (fun i ↦ (H i).reverse) := fun H hH w hw ↦
    let ⟨v, hv⟩ := hH w.reverse (by simpa using hw); ⟨v.reverse, by simpa using hv.reverse⟩
  exact ⟨fun h ↦ by simpa using fwd _ h, fwd G⟩

/-- In a complete labeled digraph, every mode word labels a walk starting at any initial state. -/
theorem IsComplete.exists_isLabeledWalk_head {G : M → Digraph S} (h : IsComplete G)
    (w : List M) (α : S) : ∃ v : List S, v.head? = some α ∧ IsLabeledWalk G w v := by
  induction w generalizing α with
  | nil => exact ⟨[α], rfl, by simp⟩
  | cons i w ih =>
    obtain ⟨β, hαβ⟩ := h α i; obtain ⟨v', hv'head, hv'⟩ := ih β
    rcases v' with _ | ⟨b, v''⟩
    · simp at hv'head
    · simp only [List.head?_cons, Option.some.injEq] at hv'head; subst hv'head
      exact ⟨α :: b :: v'', rfl, (isLabeledWalk_cons_cons G i w α b v'').mpr ⟨hαβ, hv'⟩⟩

/-- Every complete labeled digraph on a nonempty state space is path-complete. -/
theorem IsComplete.isPathComplete [Nonempty S] {G : M → Digraph S} (h : IsComplete G) :
    IsPathComplete G := fun w _ ↦
  let ⟨α⟩ := ‹Nonempty S›; let ⟨v, _, hv⟩ := h.exists_isLabeledWalk_head w α; ⟨v, hv⟩

/-- Every cocomplete labeled digraph on a nonempty state space is path-complete. -/
theorem IsCocomplete.isPathComplete [Nonempty S] {G : M → Digraph S} (h : IsCocomplete G) :
    IsPathComplete G := by
  rw [← isPathComplete_reverse_iff]
  exact ((isCocomplete_iff_isComplete_reverse G).mp h).isPathComplete

end LabeledWalksAndCompleteness

section ReachabilityGraphs
variable {M S : Type*}

/-- Raw reachability-graph condition without nonemptiness requirements. -/
def IsRawReachabilityGraph (G : M → Digraph S) (nodes : Finset (Finset S))
    (H : M → Digraph ↥nodes) : Prop :=
  IsComplete H ∧ ∀ (A B : ↥nodes) (i : M), (H i).Adj A B → ∀ β ∈ B.val, ∃ α ∈ A.val, (G i).Adj α β

lemma isRawReachabilityGraph_def (G : M → Digraph S) (nodes : Finset (Finset S))
    (H : M → Digraph ↥nodes) : IsRawReachabilityGraph G nodes H = (IsComplete H ∧
      ∀ (A B : ↥nodes) (i : M), (H i).Adj A B → ∀ β ∈ B.val, ∃ α ∈ A.val, (G i).Adj α β) := rfl

@[grind =] theorem isRawReachabilityGraph_iff (G : M → Digraph S) (nodes : Finset (Finset S))
    (H : M → Digraph ↥nodes) : IsRawReachabilityGraph G nodes H ↔ (IsComplete H ∧
      ∀ (A B : ↥nodes) (i : M), (H i).Adj A B → ∀ β ∈ B.val, ∃ α ∈ A.val, (G i).Adj α β) := .rfl

/-- `(nodes, H)` is a **reachability graph** for `G` if `nodes` is nonempty, every `A ∈ nodes` is
nonempty, `H` is complete, and `(H i).Adj A B → ∀ β ∈ B.1, ∃ α ∈ A.1, (G i).Adj α β`. -/
def IsReachabilityGraph (G : M → Digraph S) (nodes : Finset (Finset S))
    (H : M → Digraph ↥nodes) : Prop :=
  nodes.Nonempty ∧ (∀ A ∈ nodes, A.Nonempty) ∧ IsComplete H ∧
    ∀ (A B : ↥nodes) (i : M), (H i).Adj A B → ∀ β ∈ B.val, ∃ α ∈ A.val, (G i).Adj α β

lemma isReachabilityGraph_def (G : M → Digraph S) (nodes : Finset (Finset S))
    (H : M → Digraph ↥nodes) : IsReachabilityGraph G nodes H =
      (nodes.Nonempty ∧ (∀ A ∈ nodes, A.Nonempty) ∧ IsComplete H ∧
        ∀ (A B : ↥nodes) (i : M), (H i).Adj A B → ∀ β ∈ B.val, ∃ α ∈ A.val, (G i).Adj α β) := rfl

@[grind =] theorem isReachabilityGraph_iff (G : M → Digraph S) (nodes : Finset (Finset S))
    (H : M → Digraph ↥nodes) : IsReachabilityGraph G nodes H ↔
      (nodes.Nonempty ∧ (∀ A ∈ nodes, A.Nonempty) ∧ IsComplete H ∧
        ∀ (A B : ↥nodes) (i : M), (H i).Adj A B → ∀ β ∈ B.val, ∃ α ∈ A.val, (G i).Adj α β) := .rfl

theorem isReachabilityGraph_iff_raw (G : M → Digraph S) (nodes : Finset (Finset S))
    (H : M → Digraph ↥nodes) : IsReachabilityGraph G nodes H ↔
      nodes.Nonempty ∧ (∀ A ∈ nodes, A.Nonempty) ∧ IsRawReachabilityGraph G nodes H := .rfl

/-- Backward walk lifting along any `carrier : V → Finset S` and `H : M → Digraph V`. -/
theorem lift_isLabeledWalk_of_backward {V : Type*} {G : M → Digraph S} {H : M → Digraph V}
    (carrier : V → Finset S) (hstep : ∀ (u v : V) (i : M), (H i).Adj u v →
      ∀ β ∈ carrier v, ∃ α ∈ carrier u, (G i).Adj α β)
    {w : List M} {A : List V} (hA : IsLabeledWalk H w A) {u₀ u₁ : V}
    (hu₀ : A.head? = some u₀) (hu₁ : A.getLast? = some u₁) {β : S} (hβ : β ∈ carrier u₁) :
    ∃ (α : S) (v : List S),
      α ∈ carrier u₀ ∧ IsLabeledWalk G w v ∧ v.head? = some α ∧ v.getLast? = some β := by
  induction w generalizing A u₀ with
  | nil =>
    obtain ⟨a, rfl⟩ := (isLabeledWalk_nil_iff_exists H A).mp hA
    simp only [List.head?_singleton, Option.some.injEq, List.getLast?_singleton] at hu₀ hu₁
    subst hu₀ hu₁; exact ⟨β, [β], hβ, by simp, rfl, rfl⟩
  | cons i w ih =>
    obtain ⟨a, b, As, rfl, hab, hAw⟩ := (isLabeledWalk_cons H i w A).mp hA
    simp only [List.head?_cons, Option.some.injEq] at hu₀; subst hu₀
    obtain ⟨γ, v', hγ, hv', hv'head, hv'last⟩ := ih hAw rfl (by simpa using hu₁)
    rcases v' with _ | ⟨γ', v''⟩
    · simp at hv'head
    · obtain rfl : γ' = γ := by simpa using hv'head
      obtain ⟨α, hα, hαγ⟩ := hstep a b i hab γ' hγ
      exact ⟨α, α :: γ' :: v'', hα, (isLabeledWalk_cons_cons G i w α γ' v'').mpr ⟨hαγ, hv'⟩,
        rfl, by simpa using hv'last⟩

/-- Path-completeness from any nonempty backward-step cover `(V, carrier, H)`. -/
theorem isPathComplete_of_backward_cover {V : Type*} [Nonempty V] {G : M → Digraph S}
    {H : M → Digraph V} (carrier : V → Finset S) (hne : ∀ u : V, (carrier u).Nonempty)
    (hcomp : IsComplete H) (hstep : ∀ (u v : V) (i : M), (H i).Adj u v →
      ∀ β ∈ carrier v, ∃ α ∈ carrier u, (G i).Adj α β) : IsPathComplete G := fun w _ ↦ by
  obtain ⟨A, hA⟩ := hcomp.isPathComplete.exists_isLabeledWalk w
  rcases A with _ | ⟨u₀, As⟩
  · exact absurd rfl hA.ne_nil
  · obtain ⟨u₁, hu₁⟩ := Option.isSome_iff_exists.mp (by simp : (u₀ :: As).getLast?.isSome)
    obtain ⟨β, hβ⟩ := hne u₁
    obtain ⟨_, v, -, hv, -, -⟩ := lift_isLabeledWalk_of_backward carrier hstep hA rfl hu₁ hβ
    exact ⟨v, hv⟩

/-- Any labeled digraph admitting a reachability graph `(nodes, H)` is path-complete. -/
theorem IsReachabilityGraph.isPathComplete {G : M → Digraph S} {nodes : Finset (Finset S)}
    {H : M → Digraph ↥nodes} (hH : IsReachabilityGraph G nodes H) : IsPathComplete G := by
  rcases hH with ⟨⟨A₀, hA₀⟩, hne, hcomp, hstep⟩
  have : Nonempty ↥nodes := ⟨⟨A₀, hA₀⟩⟩
  exact isPathComplete_of_backward_cover Subtype.val (fun A ↦ hne A.val A.property) hcomp hstep

/-- The finite collection of all singleton subsets `{{α} | α : S}`. -/
def singletonNodes (S : Type*) [Fintype S] [DecidableEq S] : Finset (Finset S) :=
  Finset.univ.image (fun α : S ↦ ({α} : Finset S))

lemma singletonNodes_def (S : Type*) [Fintype S] [DecidableEq S] :
    singletonNodes S = Finset.univ.image (fun α : S ↦ ({α} : Finset S)) := rfl

@[simp, grind =] theorem mem_singletonNodes_iff [Fintype S] [DecidableEq S] {A : Finset S} :
    A ∈ singletonNodes S ↔ ∃ α : S, {α} = A := by simp [singletonNodes]

theorem singletonNodes_nonempty [Fintype S] [DecidableEq S] [Nonempty S] :
    (singletonNodes S).Nonempty :=
  let ⟨α⟩ := ‹Nonempty S›; ⟨{α}, mem_singletonNodes_iff.mpr ⟨α, rfl⟩⟩

/-- Canonical reachability graph on `singletonNodes S` associated to `G`. -/
def singletonReachabilityGraph [Fintype S] [DecidableEq S] (G : M → Digraph S) (i : M) :
    Digraph ↥(singletonNodes S) where Adj A B := ∀ β ∈ B.val, ∃ α ∈ A.val, (G i).Adj α β

lemma singletonReachabilityGraph_def [Fintype S] [DecidableEq S] (G : M → Digraph S) (i : M) :
    singletonReachabilityGraph G i = ⟨fun A B ↦ ∀ β ∈ B.val, ∃ α ∈ A.val, (G i).Adj α β⟩ := rfl

@[simp, grind =] theorem singletonReachabilityGraph_adj [Fintype S] [DecidableEq S]
    (G : M → Digraph S) (i : M) (A B : ↥(singletonNodes S)) :
    (singletonReachabilityGraph G i).Adj A B ↔ ∀ β ∈ B.val, ∃ α ∈ A.val, (G i).Adj α β := .rfl

/-- Every complete labeled digraph on a finite nonempty state space admits the singleton
reachability graph `(singletonNodes S, singletonReachabilityGraph G)`. -/
theorem IsComplete.isReachabilityGraph_singleton [Fintype S] [DecidableEq S] [Nonempty S]
    {G : M → Digraph S} (hG : IsComplete G) :
    IsReachabilityGraph G (singletonNodes S) (singletonReachabilityGraph G) := by
  refine ⟨singletonNodes_nonempty, ?_, ?_, fun _ _ _ h ↦ h⟩
  · intro A hA; obtain ⟨α, rfl⟩ := mem_singletonNodes_iff.mp hA
    exact ⟨α, Finset.mem_singleton_self α⟩
  · intro A i; obtain ⟨α, hα⟩ := mem_singletonNodes_iff.mp A.property; obtain ⟨β, hαβ⟩ := hG α i
    refine ⟨⟨{β}, mem_singletonNodes_iff.mpr ⟨β, rfl⟩⟩, fun γ hγ ↦ ?_⟩
    rw [Finset.mem_singleton] at hγ; subst hγ
    exact ⟨α, by rw [← hα]; exact Finset.mem_singleton_self α, hαβ⟩

/-- The one-element collection `{Finset.univ}` on a finite state space `S`. -/
def univNodes (S : Type*) [Fintype S] : Finset (Finset S) := {Finset.univ}

lemma univNodes_def (S : Type*) [Fintype S] : univNodes S = {Finset.univ} := rfl

@[simp, grind =] theorem mem_univNodes_iff [Fintype S] {A : Finset S} :
    A ∈ univNodes S ↔ A = Finset.univ := Finset.mem_singleton

theorem univNodes_nonempty [Fintype S] : (univNodes S).Nonempty :=
  ⟨Finset.univ, Finset.mem_singleton_self _⟩

/-- Canonical one-node reachability graph on `{Finset.univ}` associated to `G`. -/
def univReachabilityGraph [Fintype S] (G : M → Digraph S) (i : M) : Digraph ↥(univNodes S) where
  Adj A B := ∀ β ∈ B.val, ∃ α ∈ A.val, (G i).Adj α β

lemma univReachabilityGraph_def [Fintype S] (G : M → Digraph S) (i : M) :
    univReachabilityGraph G i = ⟨fun A B ↦ ∀ β ∈ B.val, ∃ α ∈ A.val, (G i).Adj α β⟩ := rfl

@[simp, grind =] theorem univReachabilityGraph_adj [Fintype S] (G : M → Digraph S) (i : M)
    (A B : ↥(univNodes S)) :
    (univReachabilityGraph G i).Adj A B ↔ ∀ β ∈ B.val, ∃ α ∈ A.val, (G i).Adj α β := .rfl

/-- Every cocomplete labeled digraph on a finite nonempty state space admits the full-set
reachability graph `(univNodes S, univReachabilityGraph G)`. -/
theorem IsCocomplete.isReachabilityGraph_univ [Fintype S] [Nonempty S]
    {G : M → Digraph S} (hG : IsCocomplete G) :
    IsReachabilityGraph G (univNodes S) (univReachabilityGraph G) := by
  refine ⟨univNodes_nonempty, ?_, ?_, fun _ _ _ h ↦ h⟩
  · intro A hA; rw [mem_univNodes_iff.mp hA]; exact Finset.univ_nonempty
  · intro A i; refine ⟨A, fun β _ ↦ ?_⟩; obtain ⟨α, hαβ⟩ := hG β i
    exact ⟨α, by rw [mem_univNodes_iff.mp A.property]; exact Finset.mem_univ α, hαβ⟩

end ReachabilityGraphs

section ObserverGraphAndSinkSCC
variable {M S : Type*} [Fintype S]

/-- One-step observer post-image `stepReachable G A i` of states reachable from `A` along `i`. -/
noncomputable def stepReachable (G : M → Digraph S) (A : Finset S) (i : M) : Finset S := by
  classical exact Finset.univ.filter fun β ↦ ∃ α ∈ A, (G i).Adj α β

@[simp, grind =] theorem mem_stepReachable_iff (G : M → Digraph S) (A : Finset S) (i : M)
    (β : S) : β ∈ stepReachable G A i ↔ ∃ α ∈ A, (G i).Adj α β := by
  classical simp [stepReachable]

lemma stepReachable_def (G : M → Digraph S) (A : Finset S) (i : M) :
    (stepReachable G A i : Set S) = {β | ∃ α ∈ A, (G i).Adj α β} := by
  ext β; simp [mem_stepReachable_iff]

@[simp] theorem stepReachable_empty (G : M → Digraph S) (i : M) : stepReachable G ∅ i = ∅ := by
  ext β; simp

theorem stepReachable_mono {G : M → Digraph S} {A B : Finset S} (hAB : A ⊆ B) (i : M) :
    stepReachable G A i ⊆ stepReachable G B i := fun _ hβ ↦ by
  rw [mem_stepReachable_iff] at hβ ⊢; obtain ⟨α, hα, hαβ⟩ := hβ; exact ⟨α, hAB hα, hαβ⟩

/-- Word-level observer post-image `wordReachable G A w`, left-folding `stepReachable G`. -/
noncomputable def wordReachable (G : M → Digraph S) (A : Finset S) (w : List M) : Finset S :=
  w.foldl (stepReachable G) A

lemma wordReachable_def (G : M → Digraph S) (A : Finset S) (w : List M) :
    wordReachable G A w = w.foldl (stepReachable G) A := rfl

@[simp, grind =] theorem wordReachable_nil (G : M → Digraph S) (A : Finset S) :
    wordReachable G A [] = A := rfl

@[simp, grind =] theorem wordReachable_cons (G : M → Digraph S) (A : Finset S) (i : M)
    (w : List M) : wordReachable G A (i :: w) = wordReachable G (stepReachable G A i) w := rfl

theorem wordReachable_append (G : M → Digraph S) (A : Finset S) (u v : List M) :
    wordReachable G A (u ++ v) = wordReachable G (wordReachable G A u) v := List.foldl_append

theorem wordReachable_mono {G : M → Digraph S} {A B : Finset S} (hAB : A ⊆ B) (w : List M) :
    wordReachable G A w ⊆ wordReachable G B w := by
  induction w generalizing A B with
  | nil => simpa using hAB
  | cons i w ih => exact ih (stepReachable_mono hAB i)

/-- Membership in `wordReachable G A w` iff there is a `w`-labeled walk from `A` to `β`. -/
theorem mem_wordReachable_iff_exists_isLabeledWalk (G : M → Digraph S) (A : Finset S)
    (w : List M) (β : S) : β ∈ wordReachable G A w ↔
      ∃ v : List S, IsLabeledWalk G w v ∧ (∃ α ∈ A, v.head? = some α) ∧ v.getLast? = some β := by
  induction w generalizing A with
  | nil =>
    simp only [wordReachable_nil, List.head?_eq_some_iff]
    refine ⟨fun hβ ↦ ⟨[β], by simp, ⟨β, hβ, [], rfl⟩, rfl⟩, ?_⟩
    rintro ⟨v, hv, ⟨α, hα, t, rfl⟩, hlast⟩
    obtain ⟨x, hx⟩ := (isLabeledWalk_nil_iff_exists G _).mp hv; injection hx with _ ht; subst ht
    simp only [List.getLast?_singleton, Option.some.injEq] at hlast; subst hlast; exact hα
  | cons i w ih =>
    rw [wordReachable_cons, ih]; constructor
    · rintro ⟨v, hv, ⟨γ, hγ, hvhead⟩, hvlast⟩
      obtain ⟨α, hα, hαγ⟩ := (mem_stepReachable_iff G A i γ).mp hγ
      rcases v with _ | ⟨g, v'⟩
      · simp at hvhead
      · simp only [List.head?_cons, Option.some.injEq] at hvhead; subst hvhead
        exact ⟨α :: g :: v', (isLabeledWalk_cons_cons G i w α g v').mpr ⟨hαγ, hv⟩,
          ⟨α, hα, rfl⟩, by simpa using hvlast⟩
    · rintro ⟨v, hv, ⟨α, hα, hvhead⟩, hvlast⟩
      obtain ⟨a, b, v', rfl, hab, hv'⟩ := (isLabeledWalk_cons G i w v).mp hv
      have hba : a ∈ A := by
        simp only [List.head?_cons, Option.some.injEq] at hvhead; exact hvhead ▸ hα
      exact ⟨b :: v', hv', ⟨b, (mem_stepReachable_iff G A i b).mpr ⟨a, hba, hab⟩, rfl⟩,
        by simpa using hvlast⟩

/-- `wordReachable G Finset.univ w` is nonempty iff `G` admits a `w`-labeled walk. -/
theorem nonempty_wordReachable_iff_exists_isLabeledWalk (G : M → Digraph S) (w : List M) :
    (wordReachable G Finset.univ w).Nonempty ↔ ∃ v : List S, IsLabeledWalk G w v := by
  constructor
  · rintro ⟨β, hβ⟩
    obtain ⟨v, hv, -, -⟩ := (mem_wordReachable_iff_exists_isLabeledWalk G Finset.univ w β).mp hβ
    exact ⟨v, hv⟩
  · rintro ⟨v, hv⟩; rcases v with _ | ⟨α, v'⟩
    · exact absurd rfl hv.ne_nil
    · obtain ⟨β, hβ⟩ := Option.isSome_iff_exists.mp (by simp : (α :: v').getLast?.isSome)
      exact ⟨β, (mem_wordReachable_iff_exists_isLabeledWalk G Finset.univ w β).mpr
        ⟨α :: v', hv, ⟨α, Finset.mem_univ α, rfl⟩, hβ⟩⟩

/-- Path-completeness iff `wordReachable G Finset.univ w` is nonempty for every `w ≠ []`. -/
theorem isPathComplete_iff_forall_nonempty_wordReachable (G : M → Digraph S) :
    IsPathComplete G ↔ ∀ w : List M, w ≠ [] → (wordReachable G Finset.univ w).Nonempty :=
  forall₂_congr fun w _ ↦ (nonempty_wordReachable_iff_exists_isLabeledWalk G w).symm

/-- For every path-complete `G` on a nonempty finite state space, `wordReachable G Finset.univ w`
is nonempty for all `w : List M`. -/
theorem nonempty_wordReachable_of_isPathComplete [Nonempty S] {G : M → Digraph S}
    (hG : IsPathComplete G) (w : List M) : (wordReachable G Finset.univ w).Nonempty :=
  (nonempty_wordReachable_iff_exists_isLabeledWalk G w).mpr (hG.exists_isLabeledWalk w)

/-- Vertex set `observerNodes G` of all subsets reachable from `Finset.univ` under mode words. -/
noncomputable def observerNodes (G : M → Digraph S) : Finset (Finset S) := by
  classical
  exact Finset.univ.powerset.filter
    fun A : Finset S ↦ ∃ w : List M, wordReachable G Finset.univ w = A

@[simp, grind =] theorem mem_observerNodes_iff (G : M → Digraph S) (A : Finset S) :
    A ∈ observerNodes G ↔ ∃ w : List M, wordReachable G Finset.univ w = A := by
  classical simp [observerNodes]

lemma observerNodes_def (G : M → Digraph S) :
    (observerNodes G : Set (Finset S)) =
      {A | ∃ w : List M, wordReachable G Finset.univ w = A} := by
  ext A; simp [mem_observerNodes_iff]

theorem univ_mem_observerNodes (G : M → Digraph S) : Finset.univ ∈ observerNodes G :=
  (mem_observerNodes_iff G Finset.univ).mpr ⟨[], rfl⟩

theorem observerNodes_nonempty (G : M → Digraph S) : (observerNodes G).Nonempty :=
  ⟨Finset.univ, univ_mem_observerNodes G⟩

theorem stepReachable_mem_observerNodes {G : M → Digraph S} {A : Finset S}
    (hA : A ∈ observerNodes G) (i : M) : stepReachable G A i ∈ observerNodes G := by
  obtain ⟨w, hw⟩ := (mem_observerNodes_iff G A).mp hA
  exact (mem_observerNodes_iff G _).mpr
    ⟨w ++ [i], by rw [wordReachable_append, hw, wordReachable_cons, wordReachable_nil]⟩

theorem wordReachable_mem_observerNodes {G : M → Digraph S} {A : Finset S}
    (hA : A ∈ observerNodes G) (w : List M) : wordReachable G A w ∈ observerNodes G := by
  obtain ⟨u, hu⟩ := (mem_observerNodes_iff G A).mp hA
  exact (mem_observerNodes_iff G _).mpr ⟨u ++ w, by rw [wordReachable_append, hu]⟩

/-- The deterministic labeled observer graph `observerGraph G` on `↥(observerNodes G)`. -/
def observerGraph (G : M → Digraph S) (i : M) : Digraph ↥(observerNodes G) where
  Adj A B := B.val = stepReachable G A.val i

lemma observerGraph_def (G : M → Digraph S) (i : M) :
    observerGraph G i = ⟨fun A B ↦ B.val = stepReachable G A.val i⟩ := rfl

@[simp, grind =] theorem observerGraph_adj (G : M → Digraph S) (i : M)
    (A B : ↥(observerNodes G)) : (observerGraph G i).Adj A B ↔ B.val = stepReachable G A.val i :=
      .rfl

/-- The observer graph `observerGraph G` is unconditionally complete. -/
theorem observerGraph_isComplete (G : M → Digraph S) : IsComplete (observerGraph G) :=
  fun A i ↦ ⟨⟨stepReachable G A.val i, stepReachable_mem_observerNodes A.property i⟩, rfl⟩

/-- The observer graph `observerGraph G` is deterministic. -/
theorem observerGraph_deterministic (G : M → Digraph S) (A B₁ B₂ : ↥(observerNodes G)) (i : M)
    (h₁ : (observerGraph G i).Adj A B₁) (h₂ : (observerGraph G i).Adj A B₂) : B₁ = B₂ :=
  Subtype.ext (h₁.trans h₂.symm)

private lemma isReachabilityGraph_observer_subset [Nonempty M] {G : M → Digraph S}
    (hG : IsPathComplete G) {nodes : Finset (Finset S)} (hne : nodes.Nonempty)
    (hsub : nodes ⊆ observerNodes G) {H : M → Digraph ↥nodes} (hcomp : IsComplete H)
    (hadj : ∀ A B i, (H i).Adj A B ↔ B.val = stepReachable G A.val i) :
    IsReachabilityGraph G nodes H := by
  have : Nonempty S := hG.nonempty_state
  refine ⟨hne, fun A hA ↦ ?_, hcomp, fun A B i hAB β hβ ↦ ?_⟩
  · obtain ⟨w, rfl⟩ := (mem_observerNodes_iff G A).mp (hsub hA)
    exact nonempty_wordReachable_of_isPathComplete hG w
  · rw [hadj] at hAB; rw [hAB, mem_stepReachable_iff] at hβ; exact hβ

/-- If `G` is path-complete and `M` is nonempty, `(observerNodes G, observerGraph G)` is a
reachability graph for `G`. -/
theorem IsPathComplete.isReachabilityGraph_observer [Nonempty M] {G : M → Digraph S}
    (hG : IsPathComplete G) : IsReachabilityGraph G (observerNodes G) (observerGraph G) :=
  isReachabilityGraph_observer_subset hG (observerNodes_nonempty G) (Finset.Subset.refl _)
    (observerGraph_isComplete G) (fun _ _ _ ↦ .rfl)

/-- Canonical vertex set `observerSinkNodes G` of the unique sink SCC $O^\star(\mathcal{G})$. -/
noncomputable def observerSinkNodes (G : M → Digraph S) : Finset (Finset S) := by
  classical
  exact (observerNodes G).filter
    fun C ↦ ∀ A ∈ observerNodes G, ∃ w : List M, wordReachable G A w = C

@[simp, grind =] theorem mem_observerSinkNodes_iff (G : M → Digraph S) (C : Finset S) :
    C ∈ observerSinkNodes G ↔
      C ∈ observerNodes G ∧ ∀ A ∈ observerNodes G, ∃ w : List M, wordReachable G A w = C := by
  classical simp [observerSinkNodes]

lemma observerSinkNodes_def (G : M → Digraph S) :
    (observerSinkNodes G : Set (Finset S)) =
      {C | C ∈ observerNodes G ∧ ∀ A ∈ observerNodes G, ∃ w : List M, wordReachable G A w = C} :=
  by ext C; simp [mem_observerSinkNodes_iff]

theorem observerSinkNodes_subset (G : M → Digraph S) :
    observerSinkNodes G ⊆ observerNodes G := by classical exact Finset.filter_subset _ _

/-- The deterministic labeled digraph `observerSinkGraph G` on `↥(observerSinkNodes G)`. -/
def observerSinkGraph (G : M → Digraph S) (i : M) : Digraph ↥(observerSinkNodes G) where
  Adj A B := B.val = stepReachable G A.val i

lemma observerSinkGraph_def (G : M → Digraph S) (i : M) :
    observerSinkGraph G i = ⟨fun A B ↦ B.val = stepReachable G A.val i⟩ := rfl

@[simp, grind =] theorem observerSinkGraph_adj (G : M → Digraph S) (i : M)
    (A B : ↥(observerSinkNodes G)) :
    (observerSinkGraph G i).Adj A B ↔ B.val = stepReachable G A.val i := .rfl

/-- Every observer graph contains a minimum-cardinality vertex in `observerNodes G`. -/
theorem exists_minCard_observerNodes (G : M → Digraph S) :
    ∃ B ∈ observerNodes G, ∀ A ∈ observerNodes G, B.card ≤ A.card := by
  classical
  have hex : ∃ k : ℕ, ∃ A ∈ observerNodes G, A.card = k :=
    ⟨Finset.univ.card, Finset.univ, univ_mem_observerNodes G, rfl⟩
  obtain ⟨B, hB, hBcard⟩ := Nat.find_spec hex
  exact ⟨B, hB, fun A hA ↦ hBcard ▸ Nat.find_min' hex ⟨A, hA, rfl⟩⟩

/-- Minimality synchronization: if `B` has minimum cardinality in `observerNodes G` and
`wordReachable G Finset.univ v = B`, then `v` maps every `A ∈ observerNodes G` onto `B`. -/
theorem wordReachable_eq_of_isMinCard {G : M → Digraph S} {B : Finset S}
    (hmin : ∀ A ∈ observerNodes G, B.card ≤ A.card) {v : List M}
    (hv : wordReachable G Finset.univ v = B) {A : Finset S} (hA : A ∈ observerNodes G) :
    wordReachable G A v = B :=
  Finset.eq_of_subset_of_card_le (hv ▸ wordReachable_mono (Finset.subset_univ A) v)
    (hmin _ (wordReachable_mem_observerNodes hA v))

/-- Choice-independence: for any minimum-cardinality node `B ∈ observerNodes G`,
`observerSinkNodes G` coincides with the set of nodes reachable from `B`. -/
theorem mem_observerSinkNodes_iff_of_isMinCard {G : M → Digraph S} {B : Finset S}
    (hB : B ∈ observerNodes G) (hmin : ∀ A ∈ observerNodes G, B.card ≤ A.card) (C : Finset S) :
    C ∈ observerSinkNodes G ↔ ∃ w : List M, wordReachable G B w = C := by
  refine ⟨fun hC ↦ ((mem_observerSinkNodes_iff G C).mp hC).2 B hB, ?_⟩
  rintro ⟨w, rfl⟩
  refine (mem_observerSinkNodes_iff G _).mpr ⟨wordReachable_mem_observerNodes hB w, ?_⟩
  obtain ⟨v, hv⟩ := (mem_observerNodes_iff G B).mp hB
  exact fun A hA ↦ ⟨v ++ w, by rw [wordReachable_append, wordReachable_eq_of_isMinCard hmin hv hA]⟩

/-- The unique sink component `observerSinkNodes G` is nonempty. -/
theorem observerSinkNodes_nonempty (G : M → Digraph S) : (observerSinkNodes G).Nonempty := by
  obtain ⟨B, hB, hmin⟩ := exists_minCard_observerNodes G
  exact ⟨B, (mem_observerSinkNodes_iff_of_isMinCard hB hmin B).mpr ⟨[], rfl⟩⟩

theorem stepReachable_mem_observerSinkNodes {G : M → Digraph S} {A : Finset S}
    (hA : A ∈ observerSinkNodes G) (i : M) : stepReachable G A i ∈ observerSinkNodes G := by
  obtain ⟨hAnode, hreach⟩ := (mem_observerSinkNodes_iff G A).mp hA
  refine (mem_observerSinkNodes_iff G _).mpr ⟨stepReachable_mem_observerNodes hAnode i, ?_⟩
  intro X hX; obtain ⟨w, hw⟩ := hreach X hX
  exact ⟨w ++ [i], by rw [wordReachable_append, hw, wordReachable_cons, wordReachable_nil]⟩

theorem wordReachable_mem_observerSinkNodes {G : M → Digraph S} {A : Finset S}
    (hA : A ∈ observerSinkNodes G) (w : List M) : wordReachable G A w ∈ observerSinkNodes G := by
  induction w generalizing A with
  | nil => simpa using hA
  | cons i w ih => exact ih (stepReachable_mem_observerSinkNodes hA i)

/-- The unique sink component `observerSinkGraph G` is complete. -/
theorem observerSinkGraph_isComplete (G : M → Digraph S) : IsComplete (observerSinkGraph G) :=
  fun A i ↦ ⟨⟨stepReachable G A.val i, stepReachable_mem_observerSinkNodes A.property i⟩, rfl⟩

/-- The unique sink component `observerSinkGraph G` is deterministic. -/
theorem observerSinkGraph_deterministic (G : M → Digraph S)
    (A B₁ B₂ : ↥(observerSinkNodes G)) (i : M)
    (h₁ : (observerSinkGraph G i).Adj A B₁) (h₂ : (observerSinkGraph G i).Adj A B₂) : B₁ = B₂ :=
  Subtype.ext (h₁.trans h₂.symm)

private lemma reflTransGen_stepReachable_iff {G : M → Digraph S} {V : Type*}
    {carrier : V → Finset S} {H : M → Digraph V} (hinj : Function.Injective carrier)
    (hadj : ∀ u v i, (H i).Adj u v ↔ carrier v = stepReachable G (carrier u) i)
    (hstep : ∀ u : V, ∀ i : M, ∃ v : V, carrier v = stepReachable G (carrier u) i) (A B : V) :
    Relation.ReflTransGen (unlabeled H).Adj A B ↔
      ∃ w : List M, wordReachable G (carrier A) w = carrier B := by
  constructor
  · intro h; induction h with
    | refl => exact ⟨[], rfl⟩
    | @tail C D _ hCD ih =>
      obtain ⟨w, hw⟩ := ih; obtain ⟨i, hi⟩ := (unlabeled_adj H C D).mp hCD
      exact ⟨w ++ [i], by
        rw [wordReachable_append, hw, wordReachable_cons, wordReachable_nil, ← (hadj C D i).mp hi]⟩
  · rintro ⟨w, hw⟩; induction w generalizing A with
    | nil => exact (hinj hw).symm ▸ .refl
    | cons i w ih =>
      obtain ⟨C, hC⟩ := hstep A i
      exact .head ((unlabeled_adj H A C).mpr ⟨i, (hadj A C i).mpr hC⟩)
        (ih C (by rwa [wordReachable_cons, ← hC] at hw))

/-- Directed reachability in `observerGraph G` coincides with word reachability. -/
theorem reflTransGen_observerGraph_iff (G : M → Digraph S) (A B : ↥(observerNodes G)) :
    Relation.ReflTransGen (unlabeled (observerGraph G)).Adj A B ↔
      ∃ w : List M, wordReachable G A.val w = B.val :=
  reflTransGen_stepReachable_iff Subtype.val_injective (fun _ _ _ ↦ .rfl)
    (fun u i ↦ ⟨⟨stepReachable G u.val i, stepReachable_mem_observerNodes u.property i⟩, rfl⟩) A B

/-- Directed reachability in `observerSinkGraph G` coincides with word reachability. -/
theorem reflTransGen_observerSinkGraph_iff (G : M → Digraph S) (A B : ↥(observerSinkNodes G)) :
    Relation.ReflTransGen (unlabeled (observerSinkGraph G)).Adj A B ↔
      ∃ w : List M, wordReachable G A.val w = B.val :=
  reflTransGen_stepReachable_iff Subtype.val_injective (fun _ _ _ ↦ .rfl)
    (fun u i ↦ ⟨⟨stepReachable G u.val i, stepReachable_mem_observerSinkNodes u.property i⟩,
      rfl⟩) A B

/-- The unique sink component `observerSinkGraph G` is strongly connected. -/
theorem observerSinkGraph_isStronglyConnected (G : M → Digraph S)
    (A B : ↥(observerSinkNodes G)) :
    Relation.ReflTransGen (unlabeled (observerSinkGraph G)).Adj A B := by
  rw [reflTransGen_observerSinkGraph_iff]
  exact ((mem_observerSinkNodes_iff G B.val).mp B.property).2 A.val
      (observerSinkNodes_subset G A.property)

/-- Every observer node reaches every node of `observerSinkNodes G` in `observerGraph G`. -/
theorem reflTransGen_observerGraph_to_sink (G : M → Digraph S) (A : ↥(observerNodes G))
    (B : ↥(observerSinkNodes G)) :
    Relation.ReflTransGen (unlabeled (observerGraph G)).Adj A
      ⟨B.val, observerSinkNodes_subset G B.property⟩ := by
  rw [reflTransGen_observerGraph_iff]
  exact ((mem_observerSinkNodes_iff G B.val).mp B.property).2 A.val A.property

/-- Closure (sink) property: no arc of `observerGraph G` leaves `observerSinkNodes G`. -/
theorem observerSinkNodes_closed_observerGraph (G : M → Digraph S) (A B : ↥(observerNodes G))
    (i : M) (hA : A.val ∈ observerSinkNodes G) (hAB : (observerGraph G i).Adj A B) :
    B.val ∈ observerSinkNodes G := by
  rw [observerGraph_adj] at hAB; rw [hAB]; exact stepReachable_mem_observerSinkNodes hA i

/-- Every nonempty closed subset of `observerNodes G` contains `observerSinkNodes G`. -/
theorem observerSinkNodes_subset_of_closed {G : M → Digraph S} {K : Finset (Finset S)}
    (hne : K.Nonempty) (hsub : K ⊆ observerNodes G)
    (hclosed : ∀ C ∈ K, ∀ i : M, stepReachable G C i ∈ K) : observerSinkNodes G ⊆ K := by
  have hword : ∀ C ∈ K, ∀ w : List M, wordReachable G C w ∈ K := fun C hC w ↦ by
    induction w generalizing C with
    | nil => simpa using hC
    | cons i w ih => exact ih _ (hclosed C hC i)
  obtain ⟨A, hA⟩ := hne; intro B hB
  obtain ⟨w, hw⟩ := ((mem_observerSinkNodes_iff G B).mp hB).2 A (hsub hA)
  exact hw ▸ hword A hA w

/-- Uniqueness of the sink SCC: every nonempty closed strongly connected subset of `observerNodes G`
equals `observerSinkNodes G`. -/
theorem eq_observerSinkNodes_of_isSinkSCC {G : M → Digraph S} {K : Finset (Finset S)}
    (hne : K.Nonempty) (hsub : K ⊆ observerNodes G)
    (hclosed : ∀ C ∈ K, ∀ i : M, stepReachable G C i ∈ K)
    (hstrong : ∀ C₁ ∈ K, ∀ C₂ ∈ K, ∃ w : List M, wordReachable G C₁ w = C₂) :
    K = observerSinkNodes G := by
  refine Finset.Subset.antisymm ?_ (observerSinkNodes_subset_of_closed hne hsub hclosed)
  obtain ⟨B, hB⟩ := observerSinkNodes_nonempty G
  have hBK : B ∈ K := observerSinkNodes_subset_of_closed hne hsub hclosed hB
  intro C hC; obtain ⟨w, hw⟩ := hstrong B hBK C hC
  exact hw ▸ wordReachable_mem_observerSinkNodes hB w

/-- When `G` is path-complete and `M` is nonempty, `(observerSinkNodes G, observerSinkGraph G)` is
a reachability graph for `G`. -/
theorem IsPathComplete.isReachabilityGraph_observerSink [Nonempty M] {G : M → Digraph S}
    (hG : IsPathComplete G) :
    IsReachabilityGraph G (observerSinkNodes G) (observerSinkGraph G) :=
  isReachabilityGraph_observer_subset hG (observerSinkNodes_nonempty G)
    (observerSinkNodes_subset G) (observerSinkGraph_isComplete G) (fun _ _ _ ↦ .rfl)

end ObserverGraphAndSinkSCC

/-- Characterization of path-completeness on finite state spaces with nonempty mode alphabet: `G`
is path-complete iff it admits a reachability graph. -/
theorem isPathComplete_iff_exists_isReachabilityGraph {M S : Type*} [Nonempty M] [Finite S]
    (G : M → Digraph S) :
    IsPathComplete G ↔
      ∃ (nodes : Finset (Finset S)) (H : M → Digraph ↥nodes), IsReachabilityGraph G nodes H := by
  let _ : Fintype S := Fintype.ofFinite S
  exact ⟨fun hG ↦ ⟨observerNodes G, observerGraph G, hG.isReachabilityGraph_observer⟩,
    fun ⟨_, _, hH⟩ ↦ hH.isPathComplete⟩

section DeBruijnGraphs

/-- Adjacency predicate for the primal `M`-labeled De Bruijn graph of order `l`. -/
def primalDeBruijnAdj (M : Type*) (l : ℕ) (i : M) (α β : Fin l → M) : Prop :=
  ∀ r : Fin l, (r.val = 0 → β r = i) ∧ ∀ h : r.val + 1 < l, β ⟨r.val + 1, h⟩ = α r

lemma primalDeBruijnAdj_def (M : Type*) (l : ℕ) (i : M) (α β : Fin l → M) :
    primalDeBruijnAdj M l i α β =
      ∀ r : Fin l, (r.val = 0 → β r = i) ∧ ∀ h : r.val + 1 < l, β ⟨r.val + 1, h⟩ = α r := rfl

@[grind =] theorem primalDeBruijnAdj_iff (M : Type*) (l : ℕ) (i : M) (α β : Fin l → M) :
    primalDeBruijnAdj M l i α β ↔
      ∀ r : Fin l, (r.val = 0 → β r = i) ∧ ∀ h : r.val + 1 < l, β ⟨r.val + 1, h⟩ = α r := .rfl

/-- For `l = k + 1`, `primalDeBruijnAdj M (k + 1) i α β` iff `β = Fin.cons i (Fin.init α)`. -/
theorem primalDeBruijnAdj_succ_iff (M : Type*) (k : ℕ) (i : M) (α β : Fin (k + 1) → M) :
    primalDeBruijnAdj M (k + 1) i α β ↔ β = Fin.cons i (Fin.init α) := by
  constructor
  · intro h; ext r; refine Fin.cases ((h 0).1 rfl) (fun j ↦ ?_) r
    have hsucc : (⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ : Fin (k + 1)) = j.succ := Fin.ext rfl
    have hlt : (j.castSucc : ℕ) + 1 < k + 1 := by
      rw [Fin.val_castSucc]; exact Nat.succ_lt_succ j.isLt
    simpa [Fin.init, hsucc] using (h j.castSucc).2 hlt
  · rintro rfl r
    refine ⟨fun hr0 ↦ by have hr' : r = 0 := Fin.ext hr0; subst hr'; simp, fun hr ↦ ?_⟩
    let j : Fin k := ⟨r.val, Nat.lt_of_succ_lt_succ hr⟩
    have hsucc : (⟨r.val + 1, hr⟩ : Fin (k + 1)) = j.succ := Fin.ext rfl
    rw [hsucc, Fin.cons_succ]; rfl

/-- The primal `M`-labeled De Bruijn graph of order `l`. -/
def primalDeBruijnGraph (M : Type*) (l : ℕ) (i : M) : Digraph (Fin l → M) where
  Adj := primalDeBruijnAdj M l i

lemma primalDeBruijnGraph_def (M : Type*) (l : ℕ) (i : M) :
    primalDeBruijnGraph M l i = ⟨primalDeBruijnAdj M l i⟩ := rfl

@[simp, grind =] theorem primalDeBruijnGraph_adj (M : Type*) (l : ℕ) (i : M) (α β : Fin l → M) :
    (primalDeBruijnGraph M l i).Adj α β ↔ primalDeBruijnAdj M l i α β := .rfl

theorem primalDeBruijnGraph_succ_adj_iff (M : Type*) (k : ℕ) (i : M) (α β : Fin (k + 1) → M) :
    (primalDeBruijnGraph M (k + 1) i).Adj α β ↔ β = Fin.cons i (Fin.init α) :=
  primalDeBruijnAdj_succ_iff M k i α β

/-- The dual `M`-labeled De Bruijn graph of order `l`. -/
def dualDeBruijnGraph (M : Type*) (l : ℕ) : M → Digraph (Fin l → M) :=
  fun i ↦ (primalDeBruijnGraph M l i).reverse

lemma dualDeBruijnGraph_def (M : Type*) (l : ℕ) :
    dualDeBruijnGraph M l = fun i ↦ (primalDeBruijnGraph M l i).reverse := rfl

@[simp, grind =] theorem dualDeBruijnGraph_adj (M : Type*) (l : ℕ) (i : M) (α β : Fin l → M) :
    (dualDeBruijnGraph M l i).Adj α β ↔ (primalDeBruijnGraph M l i).Adj β α := .rfl

/-- Coordinate characterization of adjacency in `dualDeBruijnGraph`:
`α = (i, j₁, …, j_{l-1})` and `β = (j₁, …, j_l)`. -/
theorem dualDeBruijnGraph_adj_iff (M : Type*) (l : ℕ) (i : M) (α β : Fin l → M) :
    (dualDeBruijnGraph M l i).Adj α β ↔
      ∀ r : Fin l, (r.val = 0 → α r = i) ∧ ∀ h : r.val + 1 < l, α ⟨r.val + 1, h⟩ = β r := .rfl

theorem dualDeBruijnGraph_succ_adj_iff (M : Type*) (k : ℕ) (i : M) (α β : Fin (k + 1) → M) :
    (dualDeBruijnGraph M (k + 1) i).Adj α β ↔ α = Fin.cons i (Fin.init β) :=
  primalDeBruijnAdj_succ_iff M k i β α

/-- Shift-and-append (`Fin.snoc` / `Fin.tail`) characterization of `dualDeBruijnGraph`. -/
theorem dualDeBruijnGraph_succ_adj_iff_snoc (M : Type*) (k : ℕ) (i : M) (α β : Fin (k + 1) → M) :
    (dualDeBruijnGraph M (k + 1) i).Adj α β ↔ α 0 = i ∧ ∃ j : M, β = Fin.snoc (Fin.tail α) j := by
  rw [dualDeBruijnGraph_succ_adj_iff]; constructor
  · intro h; refine ⟨by rw [h]; simp, β (Fin.last k), ?_⟩
    ext r; refine Fin.lastCases (by simp) (fun j ↦ ?_) r
    simp only [Fin.snoc_castSucc, Fin.tail]; rw [h, Fin.cons_succ]; rfl
  · rintro ⟨h0, j, rfl⟩; ext r; refine Fin.cases (by simpa using h0) (fun s ↦ by simp [Fin.tail]) r

/-- Every primal labeled De Bruijn graph is complete. -/
theorem isComplete_primalDeBruijnGraph (M : Type*) (l : ℕ) :
    IsComplete (primalDeBruijnGraph M l) := by
  cases l with
  | zero => intro α _; exact ⟨α, fun r ↦ r.elim0⟩
  | succ k => intro α i; exact ⟨Fin.cons i (Fin.init α),
      (primalDeBruijnGraph_succ_adj_iff M k i α _).mpr rfl⟩

/-- Every dual labeled De Bruijn graph is cocomplete. -/
theorem isCocomplete_dualDeBruijnGraph (M : Type*) (l : ℕ) :
    IsCocomplete (dualDeBruijnGraph M l) := by
  rw [isCocomplete_iff_isComplete_reverse]
  simpa [dualDeBruijnGraph] using isComplete_primalDeBruijnGraph M l

/-- Every primal labeled De Bruijn graph over a nonempty alphabet is path-complete. -/
theorem isPathComplete_primalDeBruijnGraph (M : Type*) [Nonempty M] (l : ℕ) :
    IsPathComplete (primalDeBruijnGraph M l) := (isComplete_primalDeBruijnGraph M l).isPathComplete

/-- Every dual labeled De Bruijn graph over a nonempty alphabet is path-complete. -/
theorem isPathComplete_dualDeBruijnGraph (M : Type*) [Nonempty M] (l : ℕ) :
    IsPathComplete (dualDeBruijnGraph M l) := (isCocomplete_dualDeBruijnGraph M l).isPathComplete

end DeBruijnGraphs

section Witnesses

private lemma stepReachable_eq_of_iff {M S : Type*} [Fintype S] {G : M → Digraph S}
    {A B : Finset S} {i : M} (h : ∀ β, (∃ α ∈ A, (G i).Adj α β) ↔ β ∈ B) :
    stepReachable G A i = B := by ext β; rw [mem_stepReachable_iff]; exact h β

private lemma fin_two_eq_zero_or_one (i : Fin 2) : i = 0 ∨ i = 1 := by
  rcases i with ⟨_ | _ | _, _⟩
  exacts [.inl rfl, .inr rfl, by omega]

/-- A `2`-state, `2`-label digraph (`0 →_0 {0, 1}`, `1 →_1 {0, 1}`) that is cocomplete and
path-complete, yet not complete. -/
def witnessCocompleteGraph (i : Fin 2) : Digraph (Fin 2) where Adj a _ := a = i

lemma witnessCocompleteGraph_def (i : Fin 2) :
    witnessCocompleteGraph i = ⟨fun a _ ↦ a = i⟩ := rfl

@[simp, grind =] theorem witnessCocompleteGraph_adj (i a b : Fin 2) :
    (witnessCocompleteGraph i).Adj a b ↔ a = i := .rfl

/-- `witnessCocompleteGraph` is cocomplete, not complete, and path-complete. -/
theorem witnessCocompleteGraph_properties :
    IsCocomplete witnessCocompleteGraph ∧ ¬ IsComplete witnessCocompleteGraph ∧
      IsPathComplete witnessCocompleteGraph := by
  refine ⟨fun _ i ↦ ⟨i, rfl⟩, fun hcomp ↦ ?_,
    IsCocomplete.isPathComplete fun _ i ↦ ⟨i, rfl⟩⟩
  obtain ⟨_, h01⟩ := hcomp 0 1; exact Fin.zero_ne_one h01

/-- A `2`-state, `2`-label digraph obtained from `witnessCocompleteGraph` by deleting
`(1, 1, 1)`. -/
def witnessMissingEdgeGraph (i : Fin 2) : Digraph (Fin 2) where
  Adj a b := a = i ∧ ¬ (i = 1 ∧ a = 1 ∧ b = 1)

lemma witnessMissingEdgeGraph_def (i : Fin 2) :
    witnessMissingEdgeGraph i = ⟨fun a b ↦ a = i ∧ ¬ (i = 1 ∧ a = 1 ∧ b = 1)⟩ := rfl

@[simp, grind =] theorem witnessMissingEdgeGraph_adj (i a b : Fin 2) :
    (witnessMissingEdgeGraph i).Adj a b ↔ a = i ∧ ¬ (i = 1 ∧ a = 1 ∧ b = 1) := .rfl

/-- Decidable adjacency instance for `witnessMissingEdgeGraph`. -/
instance instDecidableRelWitnessMissingEdgeGraph (i : Fin 2) :
    DecidableRel (witnessMissingEdgeGraph i).Adj := fun a b ↦
  inferInstanceAs (Decidable (a = i ∧ ¬ (i = 1 ∧ a = 1 ∧ b = 1)))

/-- Observer node collection `{{0, 1}, {0}, ∅}` for `witnessMissingEdgeGraph`. -/
def witnessMissingEdgeNodes : Finset (Finset (Fin 2)) := {{0, 1}, {0}, ∅}

/-- Observer transitions on `witnessMissingEdgeNodes` induced by `witnessMissingEdgeGraph`. -/
def witnessMissingEdgeObs (i : Fin 2) : Digraph ↥witnessMissingEdgeNodes where
  Adj A B := B.val = stepReachable witnessMissingEdgeGraph A.val i

/-- Sharpness witness: deleting `(1, 1, 1)` destroys path-completeness (`[1, 1]` has no walk),
while `witnessMissingEdgeObs` satisfies `IsRawReachabilityGraph` with `∅ ∈ witnessMissingEdgeNodes`
and thus fails `IsReachabilityGraph`. -/
theorem witnessMissingEdgeGraph_sharpness :
    (¬ ∃ v : List (Fin 2), IsLabeledWalk witnessMissingEdgeGraph [1, 1] v) ∧
      ¬ IsPathComplete witnessMissingEdgeGraph ∧
      IsRawReachabilityGraph witnessMissingEdgeGraph
        witnessMissingEdgeNodes witnessMissingEdgeObs ∧
      ∅ ∈ witnessMissingEdgeNodes ∧
      ¬ IsReachabilityGraph witnessMissingEdgeGraph
        witnessMissingEdgeNodes witnessMissingEdgeObs := by
  have hnowalk : ¬ ∃ v : List (Fin 2), IsLabeledWalk witnessMissingEdgeGraph [1, 1] v := by
    rintro ⟨v, hv⟩
    obtain ⟨a, b, v', rfl, h1, hv'⟩ := (isLabeledWalk_cons _ _ _ _).mp hv
    obtain ⟨c, d, v'', hEq, h2, -⟩ := (isLabeledWalk_cons _ _ _ _).mp hv'
    injection hEq with hbc _; subst hbc
    rcases h1 with ⟨rfl, hne1⟩; rcases h2 with ⟨rfl, -⟩; exact hne1 ⟨rfl, rfl, rfl⟩
  have hnotpc : ¬ IsPathComplete witnessMissingEdgeGraph := fun hpc ↦ hnowalk (hpc [1, 1] (by simp))
  have hstep : ∀ (A : Finset (Fin 2)) (_ : A ∈ witnessMissingEdgeNodes) (i : Fin 2),
      stepReachable witnessMissingEdgeGraph A i ∈ witnessMissingEdgeNodes := by
    intro A hA i
    simp only [witnessMissingEdgeNodes, Finset.mem_insert, Finset.mem_singleton] at hA ⊢
    rcases fin_two_eq_zero_or_one i with rfl | rfl <;> rcases hA with rfl | rfl | rfl
    · exact .inl (stepReachable_eq_of_iff (by decide))
    · exact .inl (stepReachable_eq_of_iff (by decide))
    · simp
    · exact .inr (.inl (stepReachable_eq_of_iff (by decide)))
    · exact .inr (.inr (stepReachable_eq_of_iff (by decide)))
    · simp
  have hraw : IsRawReachabilityGraph witnessMissingEdgeGraph
      witnessMissingEdgeNodes witnessMissingEdgeObs :=
    ⟨fun A i ↦ ⟨⟨stepReachable witnessMissingEdgeGraph A.val i, hstep A.val A.property i⟩, rfl⟩,
      fun A B i hAB β hβ ↦ by
        change B.val = stepReachable witnessMissingEdgeGraph A.val i at hAB
        rw [hAB, mem_stepReachable_iff] at hβ; exact hβ⟩
  exact ⟨hnowalk, hnotpc, hraw, by simp [witnessMissingEdgeNodes], fun h ↦ hnotpc h.isPathComplete⟩

/-- A `4`-state, `2`-label digraph whose observer graph has `3` nodes `{{0, 1, 2, 3}, {0, 1},
{2, 3}}` and a strict `2`-node sink SCC `{{0, 1}, {2, 3}}`, while `2` has no outgoing arcs. -/
def witnessSinkSCCGraph (i : Fin 2) : Digraph (Fin 4) where
  Adj a b := a ≠ 2 ∧ (a = 3 ∨ a.val % 2 = b.val % 2) ∧ (if i = 0 then b.val < 2 else 2 ≤ b.val)

lemma witnessSinkSCCGraph_def (i : Fin 2) :
    witnessSinkSCCGraph i =
      ⟨fun a b ↦ a ≠ 2 ∧ (a = 3 ∨ a.val % 2 = b.val % 2) ∧
        (if i = 0 then b.val < 2 else 2 ≤ b.val)⟩ := rfl

@[simp, grind =] theorem witnessSinkSCCGraph_adj (i : Fin 2) (a b : Fin 4) :
    (witnessSinkSCCGraph i).Adj a b ↔
      a ≠ 2 ∧ (a = 3 ∨ a.val % 2 = b.val % 2) ∧ (if i = 0 then b.val < 2 else 2 ≤ b.val) := .rfl

/-- Decidable adjacency instance for `witnessSinkSCCGraph`. -/
instance instDecidableRelWitnessSinkSCCGraph (i : Fin 2) :
    DecidableRel (witnessSinkSCCGraph i).Adj := fun a b ↦
  inferInstanceAs (Decidable
    (a ≠ 2 ∧ (a = 3 ∨ a.val % 2 = b.val % 2) ∧ (if i = 0 then b.val < 2 else 2 ≤ b.val)))

private lemma witnessSinkSCCGraph_step (A : Finset (Fin 4))
    (hA : A = Finset.univ ∨ A = {0, 1} ∨ A = {2, 3}) (i : Fin 2) :
    stepReachable witnessSinkSCCGraph A i = if i = 0 then {0, 1} else {2, 3} := by
  rcases fin_two_eq_zero_or_one i with rfl | rfl <;> rcases hA with rfl | rfl | rfl <;>
    simpa using stepReachable_eq_of_iff (by decide)

/-- Separation witness on `Fin 4`: `witnessSinkSCCGraph` is path-complete yet neither complete
nor cocomplete, with `observerNodes` of size `3` and a strict `2`-node sink SCC
`observerSinkNodes = {{0, 1}, {2, 3}}`. -/
theorem witnessSinkSCCGraph_properties :
    IsPathComplete witnessSinkSCCGraph ∧
      ¬ IsComplete witnessSinkSCCGraph ∧ ¬ IsCocomplete witnessSinkSCCGraph ∧
      observerNodes witnessSinkSCCGraph = {Finset.univ, {0, 1}, {2, 3}} ∧
      observerSinkNodes witnessSinkSCCGraph = {{0, 1}, {2, 3}} ∧
      (observerSinkNodes witnessSinkSCCGraph).card <
        (observerNodes witnessSinkSCCGraph).card := by
  have hnotcomp : ¬ IsComplete witnessSinkSCCGraph := fun h ↦ by obtain ⟨_, hb⟩ := h 2 0; simp at hb
  have hnotcocomp : ¬ IsCocomplete witnessSinkSCCGraph := fun h ↦ by
    obtain ⟨_, ha⟩ := h 2 0; simp at ha
  have hword_sink : ∀ {A : Finset (Fin 4)}, A ∈ ({{0, 1}, {2, 3}} : Finset (Finset (Fin 4))) →
      ∀ w : List (Fin 2), wordReachable witnessSinkSCCGraph A w ∈
        ({{0, 1}, {2, 3}} : Finset (Finset (Fin 4))) := by
    intro A hA w; induction w generalizing A with
    | nil => simpa using hA
    | cons i w ih =>
      apply ih; simp only [Finset.mem_insert, Finset.mem_singleton] at hA ⊢
      rw [witnessSinkSCCGraph_step A (.inr hA) i]; split_ifs <;> simp
  have hstep_univ : ∀ i : Fin 2, stepReachable witnessSinkSCCGraph Finset.univ i ∈
      ({{0, 1}, {2, 3}} : Finset (Finset (Fin 4))) := fun i ↦ by
    rw [witnessSinkSCCGraph_step Finset.univ (.inl rfl) i]; split_ifs <;> simp
  have hobs : observerNodes witnessSinkSCCGraph = {Finset.univ, {0, 1}, {2, 3}} := by
    ext A; rw [mem_observerNodes_iff]; constructor
    · rintro ⟨w, rfl⟩; cases w with
      | nil => simp
      | cons i w =>
        have hmem := hword_sink (hstep_univ i) w
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem ⊢; exact .inr hmem
    · intro hA; simp only [Finset.mem_insert, Finset.mem_singleton] at hA
      rcases hA with rfl | rfl | rfl
      exacts [⟨[], rfl⟩,
        ⟨[0], by simp [witnessSinkSCCGraph_step Finset.univ (.inl rfl) 0]⟩,
        ⟨[1], by simp [witnessSinkSCCGraph_step Finset.univ (.inl rfl) 1]⟩]
  have hsink : observerSinkNodes witnessSinkSCCGraph = {{0, 1}, {2, 3}} := by
    ext C; rw [mem_observerSinkNodes_iff, hobs]; constructor
    · rintro ⟨_, hreach⟩; obtain ⟨w, hw⟩ := hreach {0, 1} (by simp)
      rw [← hw]; exact hword_sink (by simp) w
    · intro hC
      refine ⟨by simp only [Finset.mem_insert, Finset.mem_singleton] at hC ⊢; exact .inr hC, ?_⟩
      intro A hA; simp only [Finset.mem_insert, Finset.mem_singleton] at hA hC
      rcases hC with rfl | rfl
      · exact ⟨[0], by simp [witnessSinkSCCGraph_step A hA 0]⟩
      · exact ⟨[1], by simp [witnessSinkSCCGraph_step A hA 1]⟩
  have hpc : IsPathComplete witnessSinkSCCGraph := by
    rw [isPathComplete_iff_forall_nonempty_wordReachable]
    intro w hw; rcases w with _ | ⟨i, w⟩
    · exact (hw rfl).elim
    · have hmem := hword_sink (hstep_univ i) w; rw [wordReachable_cons]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with hmem | hmem <;> rw [hmem] <;> simp
  exact ⟨hpc, hnotcomp, hnotcocomp, hobs, hsink, by rw [hsink, hobs]; decide⟩

end Witnesses

end Digraph
