module

public import PaperLib.Combinatorics.Digraph.DirectedPathCycle
public import PaperLib.Optimization.BigM.IntervalIndicator

/-!
# Miller–Tucker–Zemlin Subtour Elimination and Rooted Directed Tours

Reusable combinatorial optimization infrastructure for Miller–Tucker–Zemlin (MTZ) subtour
elimination constraints and rooted directed tours on `Option N` (with depot `none` and customer set
`N`), over arbitrary finite types `N`:

1. **Complete loopless digraph and rooted tour sequences**
   (`PaperLib.Optimization.completeLooplessDigraph`, `PaperLib.Optimization.tourNodes`,
   `PaperLib.Optimization.isDirectedCycle_none_cons_map_some`):
   augmented closed tours `none :: L.map some ++ [none]` on `Option N`, length/membership/indexing
   APIs, and the directed-cycle bridge to `Digraph.IsDirectedCycle` in `completeLooplessDigraph`.
2. **Tour arcs, canonical flows, and order potentials** (`PaperLib.Optimization.IsTourArc`,
   `PaperLib.Optimization.tourArcFlow`, `PaperLib.Optimization.tourOrderPotential`):
   consecutive tour-arc indicator `tourArcFlow L`, uniqueness of outgoing/incoming arcs, canonical
   position potentials `tourOrderPotential L` in `[1, |N|]`, and `tourArcFlow` injectivity on
   nonempty duplicate-free customer lists.
3. **MTZ tour-flow equivalence** (`PaperLib.Optimization.IsMTZTourFlow`,
   `PaperLib.Optimization.isMTZTourFlow_tourArcFlow_tourOrderPotential`,
   `PaperLib.Optimization.IsMTZTourFlow.existsUnique_tourList`,
   `PaperLib.Optimization.exists_isMTZTourFlow_iff_exists_tourList`):
   exact bidirectional characterization showing `(x, u)` satisfies the MTZ tour-flow constraints iff
   `x = tourArcFlow L` for a unique nonempty duplicate-free list `L` ordered strictly by `u`, plus
   the `[DecidableEq N]` punctured-sum equivalence
   `PaperLib.Optimization.isMTZTourFlow_iff_erase`.
4. **Finiteness, customer selection, and arc-weight sum identities**
   (`PaperLib.Optimization.finite_isMTZTourFlow_x`,
   `PaperLib.Optimization.sum_tourArcFlow_out_some`,
   `PaperLib.Optimization.sum_tourArcFlow_weight`,
   `PaperLib.Optimization.sum_tourArcFlow_weight_split`):
   finiteness of feasible MTZ arc flows, customer visit indicator conservation, and exact objective
   sum decompositions along `L`.
5. **Non-vacuity and subtour-separation witnesses on `Fin 2` and `Fin 3`**
   (`PaperLib.Optimization.exists_isMTZTourFlow_fin2`,
   `PaperLib.Optimization.exists_degreeFlow_not_isMTZTourFlow_fin3`):
   a concrete 2-customer tour witness and a 3-customer degree-preserving flow (`none → 0 → none`
   with disconnected 2-cycle `1 ↔ 2`) demonstrating that MTZ constraints are strictly necessary to
   exclude disconnected subtours.

## Main declarations

- `PaperLib.Optimization.completeLooplessDigraph`,
  `PaperLib.Optimization.completeLooplessDigraph_adj`,
  `PaperLib.Optimization.tourNodes`,
  `PaperLib.Optimization.isDirectedCycle_none_cons_map_some`
- `PaperLib.Optimization.IsTourArc`, `PaperLib.Optimization.IsTourArc.ne`,
  `PaperLib.Optimization.IsTourArc.right_unique`,
  `PaperLib.Optimization.IsTourArc.left_unique`
- `PaperLib.Optimization.tourArcFlow`, `PaperLib.Optimization.isBinary_tourArcFlow`,
  `PaperLib.Optimization.tourArcFlow_eq_one_iff`,
  `PaperLib.Optimization.tourArcFlow_eq_zero_iff`,
  `PaperLib.Optimization.tourArcFlow_self`, `PaperLib.Optimization.tourArcFlow_eq_iff`
- `PaperLib.Optimization.tourOrderPotential`,
  `PaperLib.Optimization.tourOrderPotential_getElem`,
  `PaperLib.Optimization.one_le_tourOrderPotential`,
  `PaperLib.Optimization.tourOrderPotential_le_card`
- `PaperLib.Optimization.IsMTZTourFlow`, `PaperLib.Optimization.isMTZTourFlow_iff_erase`,
  `PaperLib.Optimization.isMTZTourFlow_tourArcFlow_tourOrderPotential`,
  `PaperLib.Optimization.IsMTZTourFlow.exists_tourList`,
  `PaperLib.Optimization.IsMTZTourFlow.existsUnique_tourList`,
  `PaperLib.Optimization.exists_isMTZTourFlow_iff_exists_tourList`
- `PaperLib.Optimization.finite_isMTZTourFlow_x`,
  `PaperLib.Optimization.sum_tourArcFlow_out_some`,
  `PaperLib.Optimization.sum_tourArcFlow_weight`,
  `PaperLib.Optimization.sum_tourArcFlow_weight_split`
- `PaperLib.Optimization.exists_isMTZTourFlow_fin2`,
  `PaperLib.Optimization.exists_degreeFlow_not_isMTZTourFlow_fin3`

## References

- G. L. Nemhauser and L. A. Wolsey, *Integer and Combinatorial Optimization*, Wiley, 1988,
  `doi:10.1002/9781118627372`.
- B. Korte and J. Vygen, *Combinatorial Optimization*, Springer, 2012,
  `doi:10.1007/978-3-642-24488-9`.
- C. E. Miller, A. W. Tucker, and R. A. Zemlin, *Integer Programming Formulation of Traveling
  Salesman Problems*, J. ACM, 1960, `doi:10.1145/321043.321046`.
- M. Padberg and G. Rinaldi, *A Branch-and-Cut Algorithm for the Resolution of Large-Scale
  Symmetric Traveling Salesman Problems*, SIAM Review, 1991, `doi:10.1137/1033004`.
- U. Pferschy and R. Staněk, *Generating subtour elimination constraints for the TSP from pure
  integer solutions*, Central European Journal of Operations Research, 2017,
  `doi:10.1007/s10100-016-0437-8`.
* Ke Shang, Felix T. S. Chan, Stephen Karungaru, Kenji Terada, Zuren Feng, et al., *Two-stage
  robust optimization for orienteering problem with stochastic weights*, arXiv:1701.00090 (2017)
  (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Optimization

open _root_.Optimization (IsBinary isBinary_iff isBinary_ite)

/-! ### Auxiliary binary-sum helpers -/

private lemma sum_binary_eq_card_filter {α : Type*} (s : Finset α) {f : α → ℝ}
    (hf : ∀ a ∈ s, IsBinary (f a)) :
    ∑ a ∈ s, f a = ((@Finset.filter α (fun a ↦ f a = 1) (Classical.decPred _) s).card : ℝ) := by
  classical
  have hrew : ∑ a ∈ s, f a = ∑ a ∈ s, (if f a = 1 then (1 : ℝ) else 0) :=
    Finset.sum_congr rfl fun a ha ↦ by
      rcases hf a ha with h0 | h1 <;> [rw [h0]; rw [h1]] <;> norm_num
  rw [hrew, Finset.sum_boole]

private lemma sum_binary_eq_one_iff {α : Type*} (s : Finset α) {f : α → ℝ}
    (hf : ∀ a ∈ s, IsBinary (f a)) :
    ∑ a ∈ s, f a = 1 ↔ ∃ a ∈ s, f a = 1 ∧ ∀ b ∈ s, b ≠ a → f b = 0 := by
  classical
  rw [sum_binary_eq_card_filter s hf]
  have hnat : ((@Finset.filter α (fun a ↦ f a = 1) (Classical.decPred _) s).card : ℝ) = 1 ↔
      (@Finset.filter α (fun a ↦ f a = 1) (Classical.decPred _) s).card = 1 := by
    exact_mod_cast Iff.rfl
  rw [hnat, Finset.card_eq_one]
  refine ⟨fun ⟨a, ha⟩ ↦ ?_, fun ⟨a, ha, ha1, hother⟩ ↦ ⟨a, Finset.ext fun b ↦ ?_⟩⟩
  · have haMem : a ∈ @Finset.filter α (fun a ↦ f a = 1) (Classical.decPred _) s :=
      ha ▸ Finset.mem_singleton_self a
    rw [Finset.mem_filter] at haMem
    refine ⟨a, haMem.1, haMem.2, fun b hb hba ↦ (hf b hb).eq_zero_of_ne_one fun hb1 ↦ ?_⟩
    have hbMem : b ∈ @Finset.filter α (fun a ↦ f a = 1) (Classical.decPred _) s :=
      Finset.mem_filter.mpr ⟨hb, hb1⟩
    rw [ha, Finset.mem_singleton] at hbMem
    exact hba hbMem
  · simp only [Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun ⟨hb, _⟩ ↦ by_contra fun hba ↦ by linarith [hother b hb hba],
      fun hEq ↦ hEq ▸ ⟨ha, ha1⟩⟩

private lemma existsUnique_of_sum_binary_eq_one {α : Type*} [Fintype α] {f : α → ℝ}
    (hf : ∀ a, IsBinary (f a)) (hsum : ∑ a : α, f a = 1) : ∃! a : α, f a = 1 := by
  obtain ⟨a, _, ha1, ha0⟩ := (sum_binary_eq_one_iff Finset.univ (fun a _ ↦ hf a)).mp hsum
  exact ⟨a, ha1, fun b hb ↦ by_contra fun hne ↦ by linarith [ha0 b (Finset.mem_univ b) hne]⟩

private lemma isBinary_sum_of_le_one {α : Type*} (s : Finset α) {f : α → ℝ}
    (hf : ∀ a ∈ s, IsBinary (f a)) (hle : ∑ a ∈ s, f a ≤ 1) : IsBinary (∑ a ∈ s, f a) := by
  rw [sum_binary_eq_card_filter s hf] at hle ⊢
  set c := (@Finset.filter α (fun a ↦ f a = 1) (Classical.decPred _) s).card
  have hc : c ≤ 1 := by exact_mod_cast hle
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc with h0 | h1 <;>
    [simp [h0, isBinary_iff]; simp [h1, isBinary_iff]]

/-! ### Complete loopless digraph and rooted tour sequences -/

section RootedTour

/-- The complete loopless directed graph on vertex type `V`, with an arc `(u, v)` iff `u ≠ v`. -/
@[expose] def completeLooplessDigraph (V : Type*) : Digraph V :=
  (⊤ : SimpleGraph V).toDigraph

lemma completeLooplessDigraph_def (V : Type*) :
    completeLooplessDigraph V = (⊤ : SimpleGraph V).toDigraph := rfl

@[simp, grind =]
lemma completeLooplessDigraph_adj (V : Type*) (u v : V) :
    (completeLooplessDigraph V).Adj u v ↔ u ≠ v := by
  simp [completeLooplessDigraph]

/-- `completeLooplessDigraph V` is loopless. -/
theorem isLoopless_completeLooplessDigraph (V : Type*) :
    (completeLooplessDigraph V).IsLoopless :=
  SimpleGraph.isLoopless_toDigraph ⊤

/-- `completeLooplessDigraph V` is symmetric. -/
theorem isSymmetric_completeLooplessDigraph (V : Type*) :
    (completeLooplessDigraph V).IsSymmetric :=
  SimpleGraph.isSymmetric_toDigraph ⊤

/-- Closed vertex sequence `none :: L.map some ++ [none]` on `Option N` obtained by anchoring a
customer list `L` at the depot `none`. -/
@[expose] def tourNodes {N : Type*} (L : List N) : List (Option N) :=
  none :: L.map some ++ [none]

lemma tourNodes_def {N : Type*} (L : List N) :
    tourNodes L = none :: L.map some ++ [none] := rfl

@[simp, grind =]
lemma tourNodes_nil {N : Type*} : tourNodes ([] : List N) = [none, none] := rfl

@[simp, grind =]
lemma length_tourNodes {N : Type*} (L : List N) : (tourNodes L).length = L.length + 2 := by
  simp [tourNodes_def]

@[simp, grind =]
lemma mem_tourNodes_some {N : Type*} {L : List N} {i : N} :
    some i ∈ tourNodes L ↔ i ∈ L := by
  simp [tourNodes_def]

@[simp]
lemma none_mem_tourNodes {N : Type*} (L : List N) : none ∈ tourNodes L := by
  simp [tourNodes_def]

@[simp]
lemma tourNodes_getElem_zero {N : Type*} (L : List N) :
    (tourNodes L)[0]'(by simp) = none := rfl

@[simp]
lemma tourNodes_getElem_last {N : Type*} (L : List N) :
    (tourNodes L)[L.length + 1]'(by simp) = none := by
  simp [tourNodes_def, List.getElem_append_right]

@[simp]
lemma tourNodes_getElem_customer {N : Type*} (L : List N) {k : ℕ} (hk : k < L.length) :
    (tourNodes L)[k + 1]'(by simp; omega) = some L[k] := by
  simp only [tourNodes_def, List.cons_append, List.getElem_cons_succ]
  rw [List.getElem_append_left (by simp [hk])]
  simp

private lemma nodup_none_cons_map_some {N : Type*} {L : List N} (hnd : L.Nodup) :
    (none :: L.map some).Nodup :=
  List.nodup_cons.mpr ⟨by simp, hnd.map (Option.some_injective N)⟩

private lemma nodup_map_some_append_none {N : Type*} {L : List N} (hnd : L.Nodup) :
    (L.map some ++ [none]).Nodup := by
  refine List.nodup_append.mpr ⟨hnd.map (Option.some_injective N), List.nodup_singleton none, ?_⟩
  intro a ha b hb heq
  rw [List.mem_singleton.mp hb] at heq
  rcases List.mem_map.mp ha with ⟨_, _, rfl⟩
  cases heq

/-- Any nonempty duplicate-free customer list `L` defines a directed cycle `none :: L.map some` in
`completeLooplessDigraph (Option N)`. -/
theorem isDirectedCycle_none_cons_map_some {N : Type*} {L : List N}
    (hne : L ≠ []) (hnd : L.Nodup) :
    (completeLooplessDigraph (Option N)).IsDirectedCycle (none :: L.map some) := by
  have hCnd : (none :: L.map some).Nodup := nodup_none_cons_map_some hnd
  have hchain : (none :: L.map some).IsChain (completeLooplessDigraph (Option N)).Adj := by
    rw [List.isChain_iff_getElem]
    intro i hi
    rw [completeLooplessDigraph_adj]
    exact (List.Nodup.getElem_inj_iff hCnd).ne.mpr (by omega)
  refine ⟨List.cons_ne_nil _ _, hCnd, hchain, ?_⟩
  rw [completeLooplessDigraph_adj]
  have hmap : L.map some ≠ [] := by simp [hne]
  have hlast : (none :: L.map some).getLast (List.cons_ne_nil _ _) =
      some (L.getLast hne) := by
    rw [List.getLast_cons hmap, List.getLast_map]
  rw [hlast, List.head_cons]
  exact Option.some_ne_none _

/-- Exact equivalence: `none :: L.map some` is a directed cycle in
`completeLooplessDigraph (Option N)` if and only if `L` is nonempty and duplicate-free. -/
theorem isDirectedCycle_none_cons_map_some_iff {N : Type*} {L : List N} :
    (completeLooplessDigraph (Option N)).IsDirectedCycle (none :: L.map some) ↔
      L ≠ [] ∧ L.Nodup := by
  refine ⟨fun hC ↦ ⟨?_, ?_⟩, fun ⟨hne, hnd⟩ ↦ isDirectedCycle_none_cons_map_some hne hnd⟩
  · intro hnil
    subst hnil
    have hloop := hC.adj_getLast_head
    simp only [List.map_nil, List.getLast_singleton, List.head_cons,
      completeLooplessDigraph_adj, ne_eq, not_true_eq_false] at hloop
  · exact (List.nodup_cons.mp hC.nodup).2.of_map some

/-- A duplicate-free list `L` covering all customers of a nonempty finite type `N` induces a
directed Hamilton cycle in `completeLooplessDigraph (Option N)`. -/
theorem hasDirectedHamiltonCycle_completeLooplessDigraph_of_length_eq_card {N : Type*} [Fintype N]
    {L : List N} (hnd : L.Nodup) (hlen : L.length = Fintype.card N) [Nonempty N] :
    (completeLooplessDigraph (Option N)).HasDirectedHamiltonCycle := by
  have hne : L ≠ [] := by
    intro hnil
    have hpos : 0 < Fintype.card N := Fintype.card_pos
    simp [hnil] at hlen
    omega
  refine (isDirectedCycle_none_cons_map_some hne hnd).hasDirectedHamiltonCycle_of_length_eq_card ?_
  simp [hlen, Fintype.card_option]

/-! ### Rooted tour arcs and canonical arc-flow indicator -/

/-- `IsTourArc L a b` holds when `(a, b)` occurs consecutively in `tourNodes L`. -/
@[expose] def IsTourArc {N : Type*} (L : List N) (a b : Option N) : Prop :=
  ∃ p q : List (Option N), tourNodes L = p ++ [a, b] ++ q

lemma isTourArc_def {N : Type*} (L : List N) (a b : Option N) :
    IsTourArc L a b = ∃ p q : List (Option N), tourNodes L = p ++ [a, b] ++ q := rfl

@[grind =]
lemma isTourArc_iff {N : Type*} {L : List N} {a b : Option N} :
    IsTourArc L a b ↔ ∃ p q : List (Option N), tourNodes L = p ++ [a, b] ++ q := Iff.rfl

/-- Characterization of `IsTourArc L a b` by consecutive list indexing in `tourNodes L`. -/
theorem isTourArc_iff_getElem {N : Type*} {L : List N} {a b : Option N} :
    IsTourArc L a b ↔
      ∃ (i : ℕ) (hi : i + 1 < (tourNodes L).length),
        (tourNodes L)[i] = a ∧ (tourNodes L)[i + 1] = b := by
  refine ⟨fun ⟨p, q, h⟩ ↦ ⟨p.length, by rw [h]; simp, by simp [h, List.append_assoc],
    by simp [h, List.append_assoc]⟩, fun ⟨i, hi, ha, hb⟩ ↦ ⟨(tourNodes L).take i,
    (tourNodes L).drop (i + 2), ?_⟩⟩
  have h1 := (List.take_succ_eq_append_getElem (l := tourNodes L) (i := i) (by omega)).symm
  have h2 := (List.take_succ_eq_append_getElem (l := tourNodes L) (i := i + 1) hi).symm
  rw [← ha, ← hb]
  calc tourNodes L = (tourNodes L).take (i + 2) ++ (tourNodes L).drop (i + 2) :=
        (List.take_append_drop _ _).symm
    _ = ((tourNodes L).take (i + 1) ++ [(tourNodes L)[i + 1]]) ++ _ := by rw [h2]
    _ = (((tourNodes L).take i ++ [(tourNodes L)[i]]) ++ [(tourNodes L)[i + 1]]) ++ _ := by
        rw [h1]
    _ = _ := by simp [List.append_assoc]

lemma isTourArc_nil_iff {N : Type*} {a b : Option N} :
    IsTourArc ([] : List N) a b ↔ a = none ∧ b = none := by
  rw [isTourArc_iff_getElem]
  constructor
  · rintro ⟨i, hi, ha, hb⟩
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0
    exact ⟨ha.symm, hb.symm⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨0, by simp, rfl, rfl⟩

lemma isTourArc_none_cons_iff {N : Type*} {i : N} {is : List N} {b : Option N} :
    IsTourArc (i :: is) none b ↔ b = some i := by
  rw [isTourArc_iff_getElem]
  refine ⟨fun ⟨k, hk, ha, hb⟩ ↦ ?_, fun h ↦ ⟨0, by simp, rfl, h.symm⟩⟩
  cases k with
  | zero => exact hb.symm
  | succ m =>
    exfalso
    rw [length_tourNodes] at hk
    have hlt : m < (i :: is).length := by simp at hk ⊢; omega
    have hmem := tourNodes_getElem_customer (i :: is) hlt
    rw [ha] at hmem
    cases hmem

lemma isTourArc_none_left_iff_of_ne_nil {N : Type*} {L : List N} (hne : L ≠ []) {b : Option N} :
    IsTourArc L none b ↔ b = some (L.head hne) := by
  cases L with
  | nil => exact (hne rfl).elim
  | cons i is => exact isTourArc_none_cons_iff

lemma isTourArc_none_right_iff_of_ne_nil {N : Type*} {L : List N} (hne : L ≠ []) {a : Option N} :
    IsTourArc L a none ↔ a = some (L.getLast hne) := by
  rw [isTourArc_iff_getElem]
  have hpos : 0 < L.length := List.length_pos_of_ne_nil hne
  refine ⟨fun ⟨k, hk, ha, hb⟩ ↦ ?_, fun h ↦
    ⟨L.length, by simp, ?_, tourNodes_getElem_last L⟩⟩
  · rw [length_tourNodes] at hk
    cases k with
    | zero =>
      have h0 := tourNodes_getElem_customer L hpos
      rw [hb] at h0
      cases h0
    | succ m =>
      by_cases hm : m + 1 < L.length
      · have hm' := tourNodes_getElem_customer L hm
        rw [hb] at hm'
        cases hm'
      · have hmEq : m = L.length - 1 := by omega
        subst hmEq
        have hcust : (tourNodes L)[L.length - 1 + 1]'(by rw [length_tourNodes]; omega) =
            some L[L.length - 1] :=
          tourNodes_getElem_customer L (by omega)
        rw [← ha, hcust, List.getLast_eq_getElem]
  · rw [h, List.getLast_eq_getElem]
    have hcust : (tourNodes L)[L.length - 1 + 1]'(by rw [length_tourNodes]; omega) =
        some L[L.length - 1] :=
      tourNodes_getElem_customer L (by omega)
    simpa [show L.length - 1 + 1 = L.length by omega] using hcust

/-- Consecutive customer arcs in `L` characterized by list indexing. -/
theorem isTourArc_some_some_iff_getElem {N : Type*} {L : List N} {i j : N} :
    IsTourArc L (some i) (some j) ↔
      ∃ (k : ℕ) (hk : k + 1 < L.length), L[k] = i ∧ L[k + 1] = j := by
  rw [isTourArc_iff_getElem]
  refine ⟨fun ⟨r, hr, ha, hb⟩ ↦ ?_, fun ⟨k, hk, hi, hj⟩ ↦
    ⟨k + 1, by simp; omega, by rw [tourNodes_getElem_customer L (by omega), hi],
      by rw [tourNodes_getElem_customer L hk, hj]⟩⟩
  rw [length_tourNodes] at hr
  cases r with
  | zero => simp at ha
  | succ k =>
    by_cases hk : k + 1 < L.length
    · refine ⟨k, hk, Option.some.inj ((tourNodes_getElem_customer L (by omega)).symm.trans ha),
        Option.some.inj ((tourNodes_getElem_customer L hk).symm.trans hb)⟩
    · have hkEq : k + 1 = L.length := by omega
      have hlast : (tourNodes L)[k + 1 + 1]'(by simp; omega) = none := by
        simp [hkEq]
      exact False.elim (Option.some_ne_none j (hb.symm.trans hlast))

/-- Two customers `i, j` form a consecutive tour arc in `L` iff `[i, j]` is an infix of `L`. -/
theorem isTourArc_some_some_iff {N : Type*} {L : List N} {i j : N} :
    IsTourArc L (some i) (some j) ↔ ∃ l₁ l₂ : List N, L = l₁ ++ [i, j] ++ l₂ := by
  rw [isTourArc_some_some_iff_getElem]
  refine ⟨fun ⟨k, hk, hi, hj⟩ ↦ ⟨L.take k, L.drop (k + 2), ?_⟩,
    fun ⟨l₁, l₂, h⟩ ↦ ⟨l₁.length, by rw [h]; simp, by simp [h, List.append_assoc],
      by simp [h, List.append_assoc]⟩⟩
  have h1 := (List.take_succ_eq_append_getElem (l := L) (i := k) (by omega)).symm
  have h2 := (List.take_succ_eq_append_getElem (l := L) (i := k + 1) hk).symm
  rw [← hi, ← hj]
  calc L = L.take (k + 2) ++ L.drop (k + 2) := (List.take_append_drop (k + 2) L).symm
    _ = (L.take (k + 1) ++ [L[k + 1]]) ++ L.drop (k + 2) := by rw [h2]
    _ = ((L.take k ++ [L[k]]) ++ [L[k + 1]]) ++ L.drop (k + 2) := by rw [h1]
    _ = L.take k ++ [L[k], L[k + 1]] ++ L.drop (k + 2) := by simp [List.append_assoc]

lemma IsTourArc.mem_left_some {N : Type*} {L : List N} {i : N} {b : Option N}
    (h : IsTourArc L (some i) b) : i ∈ L := by
  rcases h with ⟨p, q, heq⟩
  have hmem : some i ∈ tourNodes L := by rw [heq]; simp
  exact mem_tourNodes_some.mp hmem

lemma IsTourArc.mem_right_some {N : Type*} {L : List N} {a : Option N} {j : N}
    (h : IsTourArc L a (some j)) : j ∈ L := by
  rcases h with ⟨p, q, heq⟩
  have hmem : some j ∈ tourNodes L := by rw [heq]; simp
  exact mem_tourNodes_some.mp hmem

private lemma tourNodes_getElem_eq_dropLast {N : Type*} (L : List N) {k : ℕ}
    (hk : k < L.length + 1) :
    (tourNodes L)[k]'(by simp; omega) = (none :: L.map some)[k]'(by simp; omega) := by
  cases k with
  | zero => rfl
  | succ m =>
    rw [tourNodes_getElem_customer L (by omega)]
    simp

private lemma tourNodes_getElem_succ_eq_tail {N : Type*} (L : List N) {k : ℕ}
    (hk : k < L.length + 1) :
    (tourNodes L)[k + 1]'(by simp; omega) = (L.map some ++ [none])[k]'(by simp; omega) := by
  by_cases hlt : k < L.length
  · rw [tourNodes_getElem_customer L hlt, List.getElem_append_left (by simp [hlt])]
    simp
  · have hkEq : k = L.length := by omega
    subst hkEq
    rw [tourNodes_getElem_last L, List.getElem_append_right (by simp)]
    simp

/-- Every tour arc of a nonempty duplicate-free list `L` joins distinct vertices of `Option N`. -/
theorem IsTourArc.ne {N : Type*} {L : List N} (hne : L ≠ []) (hnd : L.Nodup)
    {a b : Option N} (h : IsTourArc L a b) : a ≠ b := by
  obtain ⟨k, hk, rfl, rfl⟩ := isTourArc_iff_getElem.mp h
  rw [length_tourNodes] at hk
  cases k with
  | zero =>
    have hpos : 0 < L.length := List.length_pos_of_ne_nil hne
    rw [tourNodes_getElem_zero, tourNodes_getElem_customer L hpos]
    exact Option.some_ne_none _ |>.symm
  | succ m =>
    rw [tourNodes_getElem_customer L (by omega)]
    by_cases hm : m + 1 < L.length
    · rw [tourNodes_getElem_customer L hm]
      exact fun heq ↦ (List.Nodup.getElem_inj_iff hnd).ne.mpr (by omega) (Option.some.inj heq)
    · have hmEq : m + 1 = L.length := by omega
      have hlast : (tourNodes L)[m + 1 + 1]'(by simp; omega) = none := by
        simp [hmEq]
      rw [hlast]
      exact Option.some_ne_none _

/-- Every tour arc of a nonempty duplicate-free list `L` is an arc of
`completeLooplessDigraph (Option N)`. -/
theorem IsTourArc.adj_completeLooplessDigraph {N : Type*} {L : List N} (hne : L ≠ [])
    (hnd : L.Nodup) {a b : Option N} (h : IsTourArc L a b) :
    (completeLooplessDigraph (Option N)).Adj a b :=
  (completeLooplessDigraph_adj (Option N) a b).mpr (h.ne hne hnd)

/-- Right uniqueness of tour arcs: in a duplicate-free list `L`, every vertex `a` has at most one
outgoing tour arc. -/
theorem IsTourArc.right_unique {N : Type*} {L : List N} (hnd : L.Nodup) {a b₁ b₂ : Option N}
    (h₁ : IsTourArc L a b₁) (h₂ : IsTourArc L a b₂) : b₁ = b₂ := by
  obtain ⟨k₁, hk₁, ha₁, hb₁⟩ := isTourArc_iff_getElem.mp h₁
  obtain ⟨k₂, hk₂, ha₂, hb₂⟩ := isTourArc_iff_getElem.mp h₂
  rw [length_tourNodes] at hk₁ hk₂
  have hdrop₁ := tourNodes_getElem_eq_dropLast L (k := k₁) (by omega)
  have hdrop₂ := tourNodes_getElem_eq_dropLast L (k := k₂) (by omega)
  have heq : (none :: L.map some)[k₁]'(by simp; omega) =
      (none :: L.map some)[k₂]'(by simp; omega) :=
    hdrop₁.symm.trans (ha₁.trans (ha₂.symm.trans hdrop₂))
  have hkEq : k₁ = k₂ :=
    (List.Nodup.getElem_inj_iff (nodup_none_cons_map_some hnd)).mp heq
  subst hkEq
  exact hb₁.symm.trans hb₂

/-- Left uniqueness of tour arcs: in a duplicate-free list `L`, every vertex `b` has at most one
incoming tour arc. -/
theorem IsTourArc.left_unique {N : Type*} {L : List N} (hnd : L.Nodup) {a₁ a₂ b : Option N}
    (h₁ : IsTourArc L a₁ b) (h₂ : IsTourArc L a₂ b) : a₁ = a₂ := by
  obtain ⟨k₁, hk₁, ha₁, hb₁⟩ := isTourArc_iff_getElem.mp h₁
  obtain ⟨k₂, hk₂, ha₂, hb₂⟩ := isTourArc_iff_getElem.mp h₂
  rw [length_tourNodes] at hk₁ hk₂
  have htail₁ := tourNodes_getElem_succ_eq_tail L (k := k₁) (by omega)
  have htail₂ := tourNodes_getElem_succ_eq_tail L (k := k₂) (by omega)
  have heq : (L.map some ++ [none])[k₁]'(by simp; omega) =
      (L.map some ++ [none])[k₂]'(by simp; omega) :=
    htail₁.symm.trans (hb₁.trans (hb₂.symm.trans htail₂))
  have hkEq : k₁ = k₂ :=
    (List.Nodup.getElem_inj_iff (nodup_map_some_append_none hnd)).mp heq
  subst hkEq
  exact ha₁.symm.trans ha₂

/-- Canonical binary arc-flow indicator `tourArcFlow L a b`, equal to `1` on tour arcs of `L` and
`0` elsewhere. -/
@[expose] noncomputable def tourArcFlow {N : Type*} (L : List N) (a b : Option N) : ℝ :=
  @ite ℝ (IsTourArc L a b) (Classical.propDecidable _) 1 0

lemma tourArcFlow_def {N : Type*} (L : List N) (a b : Option N) :
    tourArcFlow L a b = @ite ℝ (IsTourArc L a b) (Classical.propDecidable _) 1 0 := rfl

/-- Every entry of `tourArcFlow L` is binary (`0` or `1`). -/
theorem isBinary_tourArcFlow {N : Type*} (L : List N) (a b : Option N) :
    IsBinary (tourArcFlow L a b) :=
  @isBinary_ite (IsTourArc L a b) (Classical.propDecidable _)

@[simp, grind =]
lemma tourArcFlow_eq_one_iff {N : Type*} {L : List N} {a b : Option N} :
    tourArcFlow L a b = 1 ↔ IsTourArc L a b := by
  rw [tourArcFlow_def]
  split_ifs with h
  · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩
  · exact ⟨fun h01 ↦ by norm_num at h01, fun ha ↦ (h ha).elim⟩

@[simp, grind =]
lemma tourArcFlow_eq_zero_iff {N : Type*} {L : List N} {a b : Option N} :
    tourArcFlow L a b = 0 ↔ ¬ IsTourArc L a b := by
  rw [tourArcFlow_def]
  split_ifs with h
  · exact ⟨fun h10 ↦ by norm_num at h10, fun hna ↦ (hna h).elim⟩
  · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩

@[simp]
lemma tourArcFlow_self {N : Type*} {L : List N} (hne : L ≠ []) (hnd : L.Nodup) (a : Option N) :
    tourArcFlow L a a = 0 :=
  tourArcFlow_eq_zero_iff.mpr fun h ↦ h.ne hne hnd rfl

private lemma tourArcFlow_prefix_eq {N : Type*} {L₁ L₂ : List N}
    (hnd₂ : L₂.Nodup) (hne₂ : L₂ ≠ [])
    (harc : ∀ a b : Option N, IsTourArc L₁ a b → IsTourArc L₂ a b) :
    ∀ k : ℕ, (hk₁ : k < L₁.length) → ∃ hk₂ : k < L₂.length, L₁[k]'hk₁ = L₂[k]'hk₂ := by
  intro k
  induction k with
  | zero =>
    intro hk₁
    have hpos₂ : 0 < L₂.length := List.length_pos_of_ne_nil hne₂
    have ha₁ : IsTourArc L₁ none (some L₁[0]) :=
      isTourArc_iff_getElem.mpr ⟨0, by simp, rfl, tourNodes_getElem_customer L₁ hk₁⟩
    have ha₂ : IsTourArc L₂ none (some L₂[0]) :=
      isTourArc_iff_getElem.mpr ⟨0, by simp, rfl, tourNodes_getElem_customer L₂ hpos₂⟩
    exact ⟨hpos₂, Option.some.inj ((harc _ _ ha₁).right_unique hnd₂ ha₂)⟩
  | succ m ih =>
    intro hk₁
    obtain ⟨hm₂_prev, hprev⟩ := ih (by omega)
    have ha₁ : IsTourArc L₁ (some L₁[m]) (some L₁[m + 1]) :=
      isTourArc_some_some_iff_getElem.mpr ⟨m, hk₁, rfl, rfl⟩
    have ha₂' := harc _ _ ha₁
    rw [hprev] at ha₂'
    have hm₂ : m + 1 < L₂.length := by
      by_contra hge
      have hlast : IsTourArc L₂ (some L₂[m]) none := by
        rw [isTourArc_none_right_iff_of_ne_nil hne₂, List.getLast_eq_getElem]
        congr 2; omega
      exact Option.some_ne_none _ (ha₂'.right_unique hnd₂ hlast)
    have ha₂ : IsTourArc L₂ (some L₂[m]) (some L₂[m + 1]) :=
      isTourArc_some_some_iff_getElem.mpr ⟨m, hm₂, rfl, rfl⟩
    exact ⟨hm₂, Option.some.inj (ha₂'.right_unique hnd₂ ha₂)⟩

/-- Injectivity of `tourArcFlow` on nonempty duplicate-free customer lists. -/
theorem tourArcFlow_eq_iff {N : Type*} {L₁ L₂ : List N}
    (hne₁ : L₁ ≠ []) (hnd₁ : L₁.Nodup) (hne₂ : L₂ ≠ []) (hnd₂ : L₂.Nodup) :
    tourArcFlow L₁ = tourArcFlow L₂ ↔ L₁ = L₂ := by
  refine ⟨fun heq ↦ ?_, fun h ↦ h ▸ rfl⟩
  have harc₁₂ : ∀ a b : Option N, IsTourArc L₁ a b → IsTourArc L₂ a b := fun a b h ↦ by
    rw [← tourArcFlow_eq_one_iff, ← heq, tourArcFlow_eq_one_iff]; exact h
  have harc₂₁ : ∀ a b : Option N, IsTourArc L₂ a b → IsTourArc L₁ a b := fun a b h ↦ by
    rw [← tourArcFlow_eq_one_iff, heq, tourArcFlow_eq_one_iff]; exact h
  have hp₁₂ := tourArcFlow_prefix_eq hnd₂ hne₂ harc₁₂
  have hp₂₁ := tourArcFlow_prefix_eq hnd₁ hne₁ harc₂₁
  have h12 : L₁.length ≤ L₂.length := by
    have hpos₁ : 0 < L₁.length := List.length_pos_of_ne_nil hne₁
    obtain ⟨hk₂, _⟩ := hp₁₂ (L₁.length - 1) (Nat.sub_lt hpos₁ Nat.one_pos)
    omega
  have h21 : L₂.length ≤ L₁.length := by
    have hpos₂ : 0 < L₂.length := List.length_pos_of_ne_nil hne₂
    obtain ⟨hk₁, _⟩ := hp₂₁ (L₂.length - 1) (Nat.sub_lt hpos₂ Nat.one_pos)
    omega
  exact List.ext_getElem (le_antisymm h12 h21) fun i hi₁ _ ↦ (hp₁₂ i hi₁).2

/-! ### Order potential along a customer list -/

/-- Canonical order potential `tourOrderPotential L i`: equals the `1`-based position `k + 1` of
`i` in `L` if `i ∈ L`, and `1` if `i ∉ L`. -/
@[expose] noncomputable def tourOrderPotential {N : Type*} (L : List N) (i : N) : ℝ :=
  @ite ℝ (i ∈ L) (Classical.propDecidable _)
    ((@List.idxOf N (@instBEqOfDecidableEq N (Classical.typeDecidableEq N)) i L : ℝ) + 1) 1

lemma tourOrderPotential_def {N : Type*} (L : List N) (i : N) :
    tourOrderPotential L i =
      @ite ℝ (i ∈ L) (Classical.propDecidable _)
        ((@List.idxOf N (@instBEqOfDecidableEq N (Classical.typeDecidableEq N)) i L : ℝ) + 1)
        1 := rfl

/-- Under `[DecidableEq N]`, `tourOrderPotential L i` equals `if i ∈ L then L.idxOf i + 1
else 1`. -/
lemma tourOrderPotential_eq_ite_idxOf {N : Type*} [DecidableEq N] (L : List N) (i : N) :
    tourOrderPotential L i = if i ∈ L then (L.idxOf i : ℝ) + 1 else 1 := by
  rw [tourOrderPotential_def]
  have hpred : Classical.propDecidable (i ∈ L) =
      (inferInstance : Decidable (i ∈ L)) := Subsingleton.elim _ _
  have hdec : Classical.typeDecidableEq N = (inferInstance : DecidableEq N) :=
    Subsingleton.elim _ _
  rw [hpred, hdec]

/-- Unvisited customers have order potential `1`. -/
theorem tourOrderPotential_of_notMem {N : Type*} {L : List N} {i : N} (hi : i ∉ L) :
    tourOrderPotential L i = 1 := by
  classical
  rw [tourOrderPotential_eq_ite_idxOf, ite_eq_right_iff]
  exact fun hmem ↦ (hi hmem).elim

/-- Along a duplicate-free list `L`, the `k`-th customer has order potential `k + 1`. -/
theorem tourOrderPotential_getElem {N : Type*} {L : List N} (hnd : L.Nodup)
    {k : ℕ} (hk : k < L.length) :
    tourOrderPotential L L[k] = (k : ℝ) + 1 := by
  classical
  rw [tourOrderPotential_eq_ite_idxOf, ite_eq_left_iff.mpr fun hnot ↦
    (hnot (List.getElem_mem hk)).elim]
  rw [hnd.idxOf_getElem]

/-- Every customer's canonical order potential is at least `1`. -/
theorem one_le_tourOrderPotential {N : Type*} (L : List N) (i : N) :
    1 ≤ tourOrderPotential L i := by
  classical
  rw [tourOrderPotential_eq_ite_idxOf]
  split_ifs
  · linarith [Nat.cast_nonneg (α := ℝ) (L.idxOf i)]
  · exact le_rfl

/-- Along a duplicate-free list `L`, every customer's canonical order potential is at most
`Fintype.card N`. -/
theorem tourOrderPotential_le_card {N : Type*} [Fintype N] {L : List N} (hnd : L.Nodup) (i : N) :
    tourOrderPotential L i ≤ (Fintype.card N : ℝ) := by
  classical
  rw [tourOrderPotential_eq_ite_idxOf]
  split_ifs with hi
  · have hidx : L.idxOf i + 1 ≤ L.length := Nat.succ_le_of_lt (List.idxOf_lt_length_iff.mpr hi)
    have hcard : L.length ≤ Fintype.card N := hnd.length_le_card
    exact_mod_cast hidx.trans hcard
  · have hpos : 1 ≤ Fintype.card N := Fintype.card_pos_iff.mpr ⟨i⟩
    exact_mod_cast hpos

end RootedTour

/-! ### MTZ tour-flow formulation and exact tour characterization -/

section MTZFormulation

/-- Miller–Tucker–Zemlin (MTZ) tour-flow formulation on `Option N` (`none` depot, `N` finite
customer set): binary loopless arc flow `x`, depot out-degree and in-degree `1`, customer flow
conservation `≤ 1`, MTZ subtour-elimination inequalities `u i - u j + 1 ≤ (1 - x i j) * |N|`,
and potential bounds `1 ≤ u i ≤ |N|`. -/
@[expose]
def IsMTZTourFlow {N : Type*} [Fintype N] (x : Option N → Option N → ℝ) (u : N → ℝ) : Prop :=
  (∀ a b : Option N, IsBinary (x a b)) ∧
  (∀ a : Option N, x a a = 0) ∧
  (∑ b : Option N, x none b = 1) ∧
  (∑ a : Option N, x a none = 1) ∧
  (∀ i : N, (∑ b : Option N, x (some i) b = ∑ a : Option N, x a (some i)) ∧
    ∑ b : Option N, x (some i) b ≤ 1) ∧
  (∀ i j : N, u i - u j + 1 ≤ (1 - x (some i) (some j)) * (Fintype.card N : ℝ)) ∧
  (∀ i : N, 1 ≤ u i ∧ u i ≤ (Fintype.card N : ℝ))

lemma isMTZTourFlow_def {N : Type*} [Fintype N] (x : Option N → Option N → ℝ) (u : N → ℝ) :
    IsMTZTourFlow x u =
      ((∀ a b : Option N, IsBinary (x a b)) ∧
        (∀ a : Option N, x a a = 0) ∧
        (∑ b : Option N, x none b = 1) ∧
        (∑ a : Option N, x a none = 1) ∧
        (∀ i : N, (∑ b : Option N, x (some i) b = ∑ a : Option N, x a (some i)) ∧
          ∑ b : Option N, x (some i) b ≤ 1) ∧
        (∀ i j : N, u i - u j + 1 ≤ (1 - x (some i) (some j)) * (Fintype.card N : ℝ)) ∧
        (∀ i : N, 1 ≤ u i ∧ u i ≤ (Fintype.card N : ℝ))) := rfl

@[grind =]
lemma isMTZTourFlow_iff {N : Type*} [Fintype N] {x : Option N → Option N → ℝ} {u : N → ℝ} :
    IsMTZTourFlow x u ↔
      (∀ a b : Option N, IsBinary (x a b)) ∧
      (∀ a : Option N, x a a = 0) ∧
      (∑ b : Option N, x none b = 1) ∧
      (∑ a : Option N, x a none = 1) ∧
      (∀ i : N, (∑ b : Option N, x (some i) b = ∑ a : Option N, x a (some i)) ∧
        ∑ b : Option N, x (some i) b ≤ 1) ∧
      (∀ i j : N, u i - u j + 1 ≤ (1 - x (some i) (some j)) * (Fintype.card N : ℝ)) ∧
      (∀ i : N, 1 ≤ u i ∧ u i ≤ (Fintype.card N : ℝ)) := Iff.rfl

section Projections

variable {N : Type*} [Fintype N] {x : Option N → Option N → ℝ} {u : N → ℝ}

lemma IsMTZTourFlow.isBinary (h : IsMTZTourFlow x u) (a b : Option N) : IsBinary (x a b) :=
  h.1 a b

lemma IsMTZTourFlow.self_eq_zero (h : IsMTZTourFlow x u) (a : Option N) : x a a = 0 :=
  h.2.1 a

lemma IsMTZTourFlow.sum_out_none (h : IsMTZTourFlow x u) : ∑ b : Option N, x none b = 1 :=
  h.2.2.1

lemma IsMTZTourFlow.sum_in_none (h : IsMTZTourFlow x u) : ∑ a : Option N, x a none = 1 :=
  h.2.2.2.1

lemma IsMTZTourFlow.sum_out_eq_in_some (h : IsMTZTourFlow x u) (i : N) :
    ∑ b : Option N, x (some i) b = ∑ a : Option N, x a (some i) :=
  (h.2.2.2.2.1 i).1

lemma IsMTZTourFlow.sum_out_some_le_one (h : IsMTZTourFlow x u) (i : N) :
    ∑ b : Option N, x (some i) b ≤ 1 :=
  (h.2.2.2.2.1 i).2

lemma IsMTZTourFlow.sum_in_some_le_one (h : IsMTZTourFlow x u) (i : N) :
    ∑ a : Option N, x a (some i) ≤ 1 :=
  h.sum_out_eq_in_some i ▸ h.sum_out_some_le_one i

lemma IsMTZTourFlow.mtz (h : IsMTZTourFlow x u) (i j : N) :
    u i - u j + 1 ≤ (1 - x (some i) (some j)) * (Fintype.card N : ℝ) :=
  h.2.2.2.2.2.1 i j

lemma IsMTZTourFlow.one_le_u (h : IsMTZTourFlow x u) (i : N) : 1 ≤ u i :=
  (h.2.2.2.2.2.2 i).1

lemma IsMTZTourFlow.u_le_card (h : IsMTZTourFlow x u) (i : N) : u i ≤ (Fintype.card N : ℝ) :=
  (h.2.2.2.2.2.2 i).2

lemma IsMTZTourFlow.isBinary_sum_out_some (h : IsMTZTourFlow x u) (i : N) :
    IsBinary (∑ b : Option N, x (some i) b) :=
  isBinary_sum_of_le_one Finset.univ (fun b _ ↦ h.isBinary (some i) b) (h.sum_out_some_le_one i)

end Projections

/-- Equivalent punctured-sum formulation of `IsMTZTourFlow` using `Finset.univ.erase` under
`[DecidableEq N]`. -/
theorem isMTZTourFlow_iff_erase {N : Type*} [Fintype N] [DecidableEq N]
    {x : Option N → Option N → ℝ} {u : N → ℝ} :
    IsMTZTourFlow x u ↔
      (∀ a b : Option N, IsBinary (x a b)) ∧
      (∀ a : Option N, x a a = 0) ∧
      (∑ b ∈ Finset.univ.erase none, x none b = 1) ∧
      (∑ a ∈ Finset.univ.erase none, x a none = 1) ∧
      (∀ j : N,
        (∑ b ∈ Finset.univ.erase (some j), x (some j) b =
          ∑ a ∈ Finset.univ.erase (some j), x a (some j)) ∧
        ∑ b ∈ Finset.univ.erase (some j), x (some j) b ≤ 1) ∧
      (∀ i j : N, u i - u j + 1 ≤ (1 - x (some i) (some j)) * (Fintype.card N : ℝ)) ∧
      (∀ i : N, 1 ≤ u i ∧ u i ≤ (Fintype.card N : ℝ)) := by
  have hout : (∀ a, x a a = 0) → ∀ (a : Option N),
      ∑ b : Option N, x a b = ∑ b ∈ Finset.univ.erase a, x a b := fun hdiag a ↦ by
    rw [← Finset.add_sum_erase Finset.univ (fun b ↦ x a b) (Finset.mem_univ a), hdiag a, zero_add]
  have hin : (∀ a, x a a = 0) → ∀ (b : Option N),
      ∑ a : Option N, x a b = ∑ a ∈ Finset.univ.erase b, x a b := fun hdiag b ↦ by
    rw [← Finset.add_sum_erase Finset.univ (fun a ↦ x a b) (Finset.mem_univ b), hdiag b, zero_add]
  simp only [isMTZTourFlow_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun hdiag ↦ ?_
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    refine ⟨?_, ?_, fun j ↦ ?_, h4, h5⟩
    · rwa [← hout hdiag none]
    · rwa [← hin hdiag none]
    · rw [← hout hdiag (some j), ← hin hdiag (some j)]
      exact h3 j
  · rintro ⟨h1, h2, h3, h4, h5⟩
    refine ⟨?_, ?_, fun j ↦ ?_, h4, h5⟩
    · rwa [hout hdiag none]
    · rwa [hin hdiag none]
    · rw [hout hdiag (some j), hin hdiag (some j)]
      exact h3 j

/-- Equivalent off-diagonal formulation of `IsMTZTourFlow` restricting the MTZ inequalities to
`i ≠ j` (and with punctured `Finset.univ.erase` sums under `[DecidableEq N]`). -/
theorem isMTZTourFlow_iff_erase_ne {N : Type*} [Fintype N] [DecidableEq N]
    {x : Option N → Option N → ℝ} {u : N → ℝ} :
    IsMTZTourFlow x u ↔
      (∀ a b : Option N, IsBinary (x a b)) ∧
      (∀ a : Option N, x a a = 0) ∧
      (∑ b ∈ Finset.univ.erase none, x none b = 1) ∧
      (∑ a ∈ Finset.univ.erase none, x a none = 1) ∧
      (∀ j : N,
        (∑ b ∈ Finset.univ.erase (some j), x (some j) b =
          ∑ a ∈ Finset.univ.erase (some j), x a (some j)) ∧
        ∑ b ∈ Finset.univ.erase (some j), x (some j) b ≤ 1) ∧
      (∀ i j : N, i ≠ j → u i - u j + 1 ≤ (1 - x (some i) (some j)) * (Fintype.card N : ℝ)) ∧
      (∀ i : N, 1 ≤ u i ∧ u i ≤ (Fintype.card N : ℝ)) := by
  rw [isMTZTourFlow_iff_erase]
  refine and_congr_right fun _ ↦ and_congr_right fun hdiag ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  refine ⟨fun ⟨hmtz, hbd⟩ ↦ ⟨fun i j _ ↦ hmtz i j, hbd⟩, fun ⟨hmtz, hbd⟩ ↦ ⟨fun i j ↦ ?_, hbd⟩⟩
  by_cases hij : i = j
  · subst hij
    rw [hdiag (some i), sub_zero, one_mul]
    have hpos : (1 : ℝ) ≤ (Fintype.card N : ℝ) := by
      exact_mod_cast Fintype.card_pos_iff.mpr ⟨i⟩
    linarith
  · exact hmtz i j hij

/-! ### Degree conservation and soundness of `tourArcFlow` -/

private lemma sum_tourArcFlow_out_none {N : Type*} [Fintype N] {L : List N} (hne : L ≠ []) :
    ∑ b : Option N, tourArcFlow L none b = 1 := by
  classical
  have hrew : (fun b : Option N ↦ tourArcFlow L none b) =
      fun b ↦ if b = some (L.head hne) then (1 : ℝ) else 0 := by
    funext b
    by_cases hb : b = some (L.head hne)
    · simp only [hb, ↓reduceIte, tourArcFlow_eq_one_iff, isTourArc_none_left_iff_of_ne_nil hne]
    · simp only [hb, ↓reduceIte, tourArcFlow_eq_zero_iff, isTourArc_none_left_iff_of_ne_nil hne,
        not_false_eq_true]
  simp [hrew]

private lemma sum_tourArcFlow_in_none {N : Type*} [Fintype N] {L : List N} (hne : L ≠ []) :
    ∑ a : Option N, tourArcFlow L a none = 1 := by
  classical
  have hrew : (fun a : Option N ↦ tourArcFlow L a none) =
      fun a ↦ if a = some (L.getLast hne) then (1 : ℝ) else 0 := by
    funext a
    by_cases ha : a = some (L.getLast hne)
    · simp only [ha, ↓reduceIte, tourArcFlow_eq_one_iff, isTourArc_none_right_iff_of_ne_nil hne]
    · simp only [ha, ↓reduceIte, tourArcFlow_eq_zero_iff, isTourArc_none_right_iff_of_ne_nil hne,
        not_false_eq_true]
  simp [hrew]

/-- For a duplicate-free list `L`, the outgoing `tourArcFlow` sum at customer `i` equals `1` if
`i ∈ L` and `0` otherwise. -/
theorem sum_tourArcFlow_out_some {N : Type*} [Fintype N] {L : List N} (hnd : L.Nodup)
    (i : N) [Decidable (i ∈ L)] :
    ∑ b : Option N, tourArcFlow L (some i) b = if i ∈ L then 1 else 0 := by
  classical
  split_ifs with hi
  · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hi
    let b₀ : Option N := (tourNodes L)[k + 2]'(by simp; omega)
    have hb₀ : IsTourArc L (some L[k]) b₀ :=
      isTourArc_iff_getElem.mpr ⟨k + 1, by simp; omega, tourNodes_getElem_customer L hk, rfl⟩
    have hrew : (fun b : Option N ↦ tourArcFlow L (some L[k]) b) =
        fun b ↦ if b = b₀ then (1 : ℝ) else 0 := by
      funext b
      by_cases hb : b = b₀
      · simp only [hb, ↓reduceIte, tourArcFlow_eq_one_iff]; exact hb₀
      · simp only [hb, ↓reduceIte, tourArcFlow_eq_zero_iff]
        exact fun harc ↦ hb (harc.right_unique hnd hb₀)
    simp [hrew]
  · exact Finset.sum_eq_zero fun b _ ↦ tourArcFlow_eq_zero_iff.mpr fun h ↦ hi h.mem_left_some

/-- For a duplicate-free list `L`, the incoming `tourArcFlow` sum at customer `i` equals `1` if
`i ∈ L` and `0` otherwise. -/
theorem sum_tourArcFlow_in_some {N : Type*} [Fintype N] {L : List N} (hnd : L.Nodup)
    (i : N) [Decidable (i ∈ L)] :
    ∑ a : Option N, tourArcFlow L a (some i) = if i ∈ L then 1 else 0 := by
  classical
  split_ifs with hi
  · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hi
    let a₀ : Option N := (tourNodes L)[k]'(by simp; omega)
    have ha₀ : IsTourArc L a₀ (some L[k]) :=
      isTourArc_iff_getElem.mpr ⟨k, by simp; omega, rfl, tourNodes_getElem_customer L hk⟩
    have hrew : (fun a : Option N ↦ tourArcFlow L a (some L[k])) =
        fun a ↦ if a = a₀ then (1 : ℝ) else 0 := by
      funext a
      by_cases ha : a = a₀
      · simp only [ha, ↓reduceIte, tourArcFlow_eq_one_iff]; exact ha₀
      · simp only [ha, ↓reduceIte, tourArcFlow_eq_zero_iff]
        exact fun harc ↦ ha (harc.left_unique hnd ha₀)
    simp [hrew]
  · exact Finset.sum_eq_zero fun a _ ↦ tourArcFlow_eq_zero_iff.mpr fun h ↦ hi h.mem_right_some

/-- Soundness of the MTZ formulation: for any nonempty duplicate-free customer list `L`, the pair
`(tourArcFlow L, tourOrderPotential L)` satisfies `IsMTZTourFlow`. -/
theorem isMTZTourFlow_tourArcFlow_tourOrderPotential {N : Type*} [Fintype N] {L : List N}
    (hne : L ≠ []) (hnd : L.Nodup) :
    IsMTZTourFlow (tourArcFlow L) (tourOrderPotential L) := by
  classical
  refine ⟨isBinary_tourArcFlow L, tourArcFlow_self hne hnd, sum_tourArcFlow_out_none hne,
    sum_tourArcFlow_in_none hne, fun i ↦ ?_, fun i j ↦ ?_,
    fun i ↦ ⟨one_le_tourOrderPotential L i, tourOrderPotential_le_card hnd i⟩⟩
  · rw [sum_tourArcFlow_out_some hnd i, sum_tourArcFlow_in_some hnd i]
    refine ⟨rfl, ?_⟩
    split_ifs <;> norm_num
  · rcases isBinary_tourArcFlow L (some i) (some j) with h0 | h1
    · rw [h0, sub_zero, one_mul]
      linarith [tourOrderPotential_le_card hnd i, one_le_tourOrderPotential L j]
    · rw [h1, sub_self, zero_mul]
      obtain ⟨k, hk, hi, hj⟩ := isTourArc_some_some_iff_getElem.mp (tourArcFlow_eq_one_iff.mp h1)
      subst hi; subst hj
      rw [tourOrderPotential_getElem hnd (by omega), tourOrderPotential_getElem hnd hk]
      push_cast
      linarith

/-! ### Tour extraction and exact equivalence -/

private def mtzWalk {N : Type*} (succ : N → Option N) : ℕ → N → List N
  | 0, cur => [cur]
  | fuel + 1, cur =>
    match succ cur with
    | none => [cur]
    | some nxt => cur :: mtzWalk succ fuel nxt

private lemma mtzWalk_ne_nil {N : Type*} (succ : N → Option N) (fuel : ℕ) (cur : N) :
    mtzWalk succ fuel cur ≠ [] := by
  cases fuel with
  | zero => exact List.cons_ne_nil _ _
  | succ m =>
    dsimp [mtzWalk]
    cases succ cur <;> exact List.cons_ne_nil _ _

private lemma mtzWalk_head {N : Type*} (succ : N → Option N) (fuel : ℕ) (cur : N) :
    (mtzWalk succ fuel cur).head (mtzWalk_ne_nil succ fuel cur) = cur := by
  cases fuel with
  | zero => rfl
  | succ m =>
    dsimp [mtzWalk]
    have haux : ∀ (o : Option N)
        (h : (match o with | none => [cur] | some nxt => cur :: mtzWalk succ m nxt) ≠ []),
        (match o with | none => [cur] | some nxt => cur :: mtzWalk succ m nxt).head h = cur := by
      rintro (_ | nxt) h <;> rfl
    exact haux (succ cur) _

private lemma mtzWalk_spec {N : Type*} (succ : N → Option N) (u : N → ℝ) (P : N → Prop)
    (hstep : ∀ i j : N, P i → succ i = some j → P j ∧ u i + 1 ≤ u j)
    (fuel : ℕ) (cur : N) (hcur : P cur) :
    (∀ j ∈ mtzWalk succ fuel cur, P j) ∧
    (mtzWalk succ fuel cur).Pairwise (fun a b ↦ u a < u b) ∧
    (∀ (k : ℕ) (hk : k + 1 < (mtzWalk succ fuel cur).length),
      succ ((mtzWalk succ fuel cur)[k]'(by omega)) =
        some (mtzWalk succ fuel cur)[k + 1]) ∧
    ((mtzWalk succ fuel cur).length ≤ fuel →
      succ ((mtzWalk succ fuel cur).getLast (mtzWalk_ne_nil succ fuel cur)) = none) := by
  induction fuel generalizing cur with
  | zero =>
    refine ⟨fun j hj ↦ ?_, by simp [mtzWalk],
      fun k hk ↦ by simp [mtzWalk] at hk, fun hlen ↦ by simp [mtzWalk] at hlen⟩
    simp only [mtzWalk, List.mem_singleton] at hj
    exact hj ▸ hcur
  | succ m ih =>
    cases hsc : succ cur with
    | none =>
      refine ⟨fun j hj ↦ ?_, by simp [mtzWalk, hsc],
        fun k hk ↦ by simp [mtzWalk, hsc] at hk, fun _ ↦ by simp [mtzWalk, hsc]⟩
      simp only [mtzWalk, hsc, List.mem_singleton] at hj
      exact hj ▸ hcur
    | some nxt =>
      obtain ⟨hnxt, hu⟩ := hstep cur nxt hcur hsc
      obtain ⟨ihP, ihPair, ihStep, ihLast⟩ := ih nxt hnxt
      have hwalk : mtzWalk succ (m + 1) cur = cur :: mtzWalk succ m nxt := by
        simp [mtzWalk, hsc]
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro j hj
        rw [hwalk, List.mem_cons] at hj
        exact hj.elim (fun h ↦ h ▸ hcur) (ihP j)
      · rw [hwalk, List.pairwise_cons]
        refine ⟨fun b hb ↦ ?_, ihPair⟩
        obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hb
        have hlt_all : ∀ q : ℕ, ∀ (hq : q < (mtzWalk succ m nxt).length),
            u nxt ≤ u ((mtzWalk succ m nxt)[q]'hq) := by
          intro q
          induction q with
          | zero =>
            intro hq
            have hhd : (mtzWalk succ m nxt)[0]'hq =
                (mtzWalk succ m nxt).head (mtzWalk_ne_nil succ m nxt) :=
              (List.head_eq_getElem_zero _).symm
            rw [hhd, mtzWalk_head]
          | succ q' ihq =>
            intro hq
            have hq' : q' < (mtzWalk succ m nxt).length := by omega
            have hpair := List.pairwise_iff_getElem.mp ihPair q' (q' + 1) hq' hq (by omega)
            exact (ihq hq').trans hpair.le
        linarith [hlt_all r hr]
      · intro k hk
        simp only [mtzWalk, hsc] at hk ⊢
        cases k with
        | zero =>
          have hhd : (mtzWalk succ m nxt)[0]'(by simpa using hk) =
              (mtzWalk succ m nxt).head (mtzWalk_ne_nil succ m nxt) :=
            (List.head_eq_getElem_zero _).symm
          simp only [List.getElem_cons_zero, List.getElem_cons_succ, hhd, mtzWalk_head, hsc]
        | succ k' =>
          simp only [List.getElem_cons_succ]
          exact ihStep k' (by simpa using hk)
      · intro hlen
        simp only [mtzWalk, hsc] at hlen ⊢
        rw [List.getLast_cons (mtzWalk_ne_nil succ m nxt)]
        exact ihLast (by simp at hlen; omega)

private lemma mtz_no_off_tour_active {N : Type*} [Fintype N]
    {x : Option N → Option N → ℝ} {u : N → ℝ} (h : IsMTZTourFlow x u)
    {L : List N} (hLne : L ≠ []) (succ : N → Option N)
    (hsucc_eq : ∀ {i : N} {b : Option N}, ∑ b' : Option N, x (some i) b' = 1 →
      (succ i = b ↔ x (some i) b = 1))
    (hstep : ∀ i j : N, ∑ b : Option N, x (some i) b = 1 → succ i = some j →
      (∑ b : Option N, x (some j) b = 1) ∧ u i + 1 ≤ u j)
    (hx_of_arc : ∀ a b : Option N, IsTourArc L a b → x a b = 1)
    (hL_last_none : x (some (L.getLast hLne)) none = 1)
    {i : N} (hi_not : i ∉ L) (hi_sum : ∑ b : Option N, x (some i) b = 1) : False := by
  classical
  have hbin := h.isBinary
  let nextOff : N → N := fun cur ↦
    if hex : ∃ j : N, succ cur = some j then hex.choose else cur
  have hnext_spec : ∀ cur : N, cur ∉ L → (∑ b : Option N, x (some cur) b = 1) →
      nextOff cur ∉ L ∧ (∑ b : Option N, x (some (nextOff cur)) b = 1) ∧
        u cur + 1 ≤ u (nextOff cur) := by
    intro cur hcur_not hcur_sum
    have hex : ∃ j : N, succ cur = some j := by
      cases hsc : succ cur with
      | none =>
        exfalso
        have hxnone : x (some cur) none = 1 := (hsucc_eq hcur_sum).mp hsc
        obtain ⟨_, _, huniq⟩ :=
          existsUnique_of_sum_binary_eq_one (fun a ↦ hbin a none) h.sum_in_none
        have heq : some cur = some (L.getLast hLne) :=
          (huniq _ hxnone).trans (huniq _ hL_last_none).symm
        exact hcur_not (Option.some.inj heq ▸ List.getLast_mem hLne)
      | some j => exact ⟨j, rfl⟩
    have hnxt_eq : succ cur = some (nextOff cur) := by
      rw [show nextOff cur = hex.choose by simp only [nextOff, hex, ↓reduceDIte]]
      exact hex.choose_spec
    have hx_cur : x (some cur) (some (nextOff cur)) = 1 := (hsucc_eq hcur_sum).mp hnxt_eq
    have ⟨hnxt_sum, hu⟩ := hstep cur (nextOff cur) hcur_sum hnxt_eq
    have hnxt_not : nextOff cur ∉ L := by
      intro hmem
      obtain ⟨k, hk, hlk⟩ := List.getElem_of_mem hmem
      let a₀ : Option N := (tourNodes L)[k]'(by simp; omega)
      have ha₀ : IsTourArc L a₀ (some (nextOff cur)) :=
        isTourArc_iff_getElem.mpr ⟨k, by simp; omega, rfl,
          by rw [tourNodes_getElem_customer L hk, hlk]⟩
      have hxa₀ : x a₀ (some (nextOff cur)) = 1 := hx_of_arc a₀ _ ha₀
      have hin_sum : ∑ a' : Option N, x a' (some (nextOff cur)) = 1 := by
        rw [← h.sum_out_eq_in_some (nextOff cur)]; exact hnxt_sum
      obtain ⟨_, _, huniq⟩ :=
        existsUnique_of_sum_binary_eq_one (fun a' ↦ hbin a' (some (nextOff cur))) hin_sum
      have heq : some cur = a₀ := (huniq _ hx_cur).trans (huniq _ hxa₀).symm
      cases k with
      | zero =>
        rw [show a₀ = none from tourNodes_getElem_zero L] at heq
        exact Option.some_ne_none _ heq
      | succ m =>
        have ha₀' : a₀ = some L[m] := tourNodes_getElem_customer L (by omega)
        rw [ha₀'] at heq
        exact hcur_not (Option.some.inj heq ▸ List.getElem_mem (by omega))
    exact ⟨hnxt_not, hnxt_sum, hu⟩
  let seq : ℕ → N := fun n ↦ (nextOff^[n]) i
  have hseq_succ : ∀ n : ℕ, seq (n + 1) = nextOff (seq n) := fun n ↦
    Function.iterate_succ_apply' nextOff n i
  have hseq_prop : ∀ n : ℕ, seq n ∉ L ∧ (∑ b : Option N, x (some (seq n)) b = 1) ∧
      u (seq n) + 1 ≤ u (seq (n + 1)) := by
    intro n
    induction n with
    | zero =>
      obtain ⟨_, _, h3⟩ := hnext_spec i hi_not hi_sum
      exact ⟨hi_not, hi_sum, by simpa [hseq_succ 0, seq] using h3⟩
    | succ n ih =>
      have hstep_n := hnext_spec (seq n) ih.1 ih.2.1
      rw [← hseq_succ n] at hstep_n
      have hstep_n1 := hnext_spec (seq (n + 1)) hstep_n.1 hstep_n.2.1
      rw [← hseq_succ (n + 1)] at hstep_n1
      exact ⟨hstep_n.1, hstep_n.2.1, hstep_n1.2.2⟩
  have hseq_mono : ∀ p d : ℕ, u (seq p) + (d : ℝ) ≤ u (seq (p + d)) := by
    intro p d
    induction d with
    | zero => simp
    | succ d ih =>
      rw [show p + d.succ = p + d + 1 by omega, Nat.cast_succ]
      linarith [(hseq_prop (p + d)).2.2]
  have hcard : Fintype.card N < Fintype.card (Fin (Fintype.card N + 1)) := by simp
  obtain ⟨k₁, k₂, hkne, hkeq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun k : Fin (Fintype.card N + 1) ↦ seq k.val) hcard
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hkne) with hlt | hlt
  · have hm := hseq_mono k₁.val (k₂.val - k₁.val)
    rw [Nat.add_sub_cancel' hlt.le, hkeq] at hm
    have hpos : (1 : ℝ) ≤ ((k₂.val - k₁.val : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 1 ≤ k₂.val - k₁.val)
    linarith
  · have hm := hseq_mono k₂.val (k₁.val - k₂.val)
    rw [Nat.add_sub_cancel' hlt.le, ← hkeq] at hm
    have hpos : (1 : ℝ) ≤ ((k₁.val - k₂.val : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 1 ≤ k₁.val - k₂.val)
    linarith

/-- Tour extraction (explicit form): every MTZ tour flow `(x, u)` arises as `x = tourArcFlow L`
for a nonempty duplicate-free list `L` ordered strictly by `u`, whose entries are precisely the
customers with unit outflow. -/
theorem IsMTZTourFlow.exists_tourList {N : Type*} [Fintype N]
    {x : Option N → Option N → ℝ} {u : N → ℝ} (h : IsMTZTourFlow x u) :
    ∃ L : List N, L ≠ [] ∧ L.Nodup ∧ x = tourArcFlow L ∧
      L.Pairwise (fun a b ↦ u a < u b) ∧
      ∀ i : N, ∑ b : Option N, x (some i) b = 1 ↔ i ∈ L := by
  classical
  have hbin := h.isBinary
  have hsum_out_of_arc : ∀ {a : Option N} {i : N}, x a (some i) = 1 →
      ∑ b : Option N, x (some i) b = 1 := fun {a i} hai ↦ by
    have hle1 : 1 ≤ ∑ a' : Option N, x a' (some i) := by
      have := Finset.single_le_sum (fun a' _ ↦ (hbin a' (some i)).nonneg) (Finset.mem_univ a)
      linarith
    rw [← h.sum_out_eq_in_some i] at hle1
    exact le_antisymm (h.sum_out_some_le_one i) hle1
  obtain ⟨b₀, hb₀, _⟩ := existsUnique_of_sum_binary_eq_one (hbin none) h.sum_out_none
  have hb₀_ne : b₀ ≠ none := fun heq ↦ by
    have h1 := heq ▸ hb₀
    linarith [h.self_eq_zero none]
  obtain ⟨i₀, rfl⟩ := Option.ne_none_iff_exists'.mp hb₀_ne
  have hi₀_sum : ∑ b : Option N, x (some i₀) b = 1 := hsum_out_of_arc hb₀
  let succ : N → Option N := fun i ↦
    if hs : ∃ b : Option N, x (some i) b = 1 then hs.choose else none
  have hsucc_eq : ∀ {i : N} {b : Option N}, ∑ b' : Option N, x (some i) b' = 1 →
      (succ i = b ↔ x (some i) b = 1) := fun {i b} hsum ↦ by
    obtain ⟨b₁, hb₁, hb₁_uniq⟩ := existsUnique_of_sum_binary_eq_one (hbin (some i)) hsum
    have hex : ∃ b' : Option N, x (some i) b' = 1 := ⟨b₁, hb₁⟩
    have hch : succ i = hex.choose := by simp only [succ, hex, ↓reduceDIte]
    have hch1 : x (some i) (succ i) = 1 := hch ▸ hex.choose_spec
    exact ⟨fun heq ↦ heq ▸ hch1, fun hb1 ↦ (hb₁_uniq _ hch1).trans (hb₁_uniq _ hb1).symm⟩
  have hstep : ∀ i j : N, ∑ b : Option N, x (some i) b = 1 → succ i = some j →
      (∑ b : Option N, x (some j) b = 1) ∧ u i + 1 ≤ u j := by
    intro i j hi hsucc
    have hxij : x (some i) (some j) = 1 := (hsucc_eq hi).mp hsucc
    have hj := hsum_out_of_arc hxij
    have hmtz := h.mtz i j
    rw [hxij, sub_self, zero_mul] at hmtz
    exact ⟨hj, by linarith⟩
  let L : List N := mtzWalk succ (Fintype.card N) i₀
  have hLne : L ≠ [] := mtzWalk_ne_nil succ (Fintype.card N) i₀
  obtain ⟨hLsum, hLpair, hLstep, hLlast⟩ :=
    mtzWalk_spec succ u (fun i ↦ ∑ b : Option N, x (some i) b = 1) hstep
      (Fintype.card N) i₀ hi₀_sum
  have hLnd : L.Nodup :=
    List.nodup_iff_pairwise_ne.mpr
      (hLpair.imp fun {a b} (hab : u a < u b) (heq : a = b) ↦ hab.ne (congrArg u heq))
  have hL_last_none : x (some (L.getLast hLne)) none = 1 :=
    (hsucc_eq (hLsum _ (List.getLast_mem hLne))).mp (hLlast hLnd.length_le_card)
  have hL_first : x none (some (L.head hLne)) = 1 :=
    (mtzWalk_head succ (Fintype.card N) i₀).symm ▸ hb₀
  have hL_step_one : ∀ (k : ℕ) (hk : k + 1 < L.length),
      x (some L[k]) (some L[k + 1]) = 1 := fun k hk ↦
    (hsucc_eq (hLsum _ (List.getElem_mem (lt_trans (Nat.lt_succ_self k) hk)))).mp (hLstep k hk)
  have hx_of_arc : ∀ a b : Option N, IsTourArc L a b → x a b = 1 := by
    intro a b harc
    rcases a with _ | i
    · rw [isTourArc_none_left_iff_of_ne_nil hLne] at harc
      rw [harc]; exact hL_first
    · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem harc.mem_left_some
      by_cases hk1 : k + 1 < L.length
      · have harc₀ : IsTourArc L (some L[k]) (some L[k + 1]) :=
          isTourArc_some_some_iff_getElem.mpr ⟨k, hk1, rfl, rfl⟩
        rw [harc.right_unique hLnd harc₀]; exact hL_step_one k hk1
      · have hkEq : k = L.length - 1 := by omega
        have hlast : IsTourArc L (some L[k]) none := by
          rw [isTourArc_none_right_iff_of_ne_nil hLne, List.getLast_eq_getElem]
          congr 2
        rw [harc.right_unique hLnd hlast]
        simpa [List.getLast_eq_getElem, hkEq] using hL_last_none
  have hmem_iff : ∀ i : N, ∑ b : Option N, x (some i) b = 1 ↔ i ∈ L := fun i ↦
    ⟨fun hi_sum ↦ by_contra fun hi_not ↦
      mtz_no_off_tour_active h hLne succ hsucc_eq hstep hx_of_arc hL_last_none hi_not hi_sum,
      fun hi ↦ hLsum i hi⟩
  have hxEq : x = tourArcFlow L := by
    funext a b
    by_cases harc : IsTourArc L a b
    · rw [hx_of_arc a b harc, tourArcFlow_eq_one_iff.mpr harc]
    · rw [tourArcFlow_eq_zero_iff.mpr harc]
      rcases a with _ | i
      · have harc₀ : IsTourArc L none (some (L.head hLne)) :=
          (isTourArc_none_left_iff_of_ne_nil hLne).mpr rfl
        have hne : b ≠ some (L.head hLne) := fun hEq ↦ harc (hEq ▸ harc₀)
        obtain ⟨_, _, huniq⟩ := existsUnique_of_sum_binary_eq_one (hbin none) h.sum_out_none
        exact (hbin none b).eq_zero_of_ne_one fun hb1 ↦
          hne ((huniq _ hb1).trans (huniq _ hL_first).symm)
      · by_cases hi : i ∈ L
        · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hi
          let b₀ : Option N := (tourNodes L)[k + 2]'(by simp; omega)
          have harc₀ : IsTourArc L (some L[k]) b₀ :=
            isTourArc_iff_getElem.mpr ⟨k + 1, by simp; omega, tourNodes_getElem_customer L hk, rfl⟩
          have hxb₀ : x (some L[k]) b₀ = 1 := hx_of_arc _ _ harc₀
          have hne : b ≠ b₀ := fun hEq ↦ harc (hEq ▸ harc₀)
          obtain ⟨_, _, huniq⟩ :=
            existsUnique_of_sum_binary_eq_one (hbin (some L[k])) ((hmem_iff L[k]).mpr hi)
          exact (hbin (some L[k]) b).eq_zero_of_ne_one fun hb1 ↦
            hne ((huniq _ hb1).trans (huniq _ hxb₀).symm)
        · have hzero_sum : ∑ b' : Option N, x (some i) b' = 0 :=
            (h.isBinary_sum_out_some i).eq_zero_of_ne_one fun h1 ↦ hi ((hmem_iff i).mp h1)
          exact ((Finset.sum_eq_zero_iff_of_nonneg fun b' _ ↦ (hbin (some i) b').nonneg).mp
            hzero_sum) b (Finset.mem_univ b)
  exact ⟨L, hLne, hLnd, hxEq, hLpair, hmem_iff⟩

/-- Unique tour extraction: every MTZ tour flow `(x, u)` equals `tourArcFlow L` for a unique
nonempty duplicate-free customer list `L`. -/
theorem IsMTZTourFlow.existsUnique_tourList {N : Type*} [Fintype N]
    {x : Option N → Option N → ℝ} {u : N → ℝ} (h : IsMTZTourFlow x u) :
    ∃! L : List N, L ≠ [] ∧ L.Nodup ∧ x = tourArcFlow L := by
  obtain ⟨L, hne, hnd, hx, _, _⟩ := h.exists_tourList
  refine ⟨L, ⟨hne, hnd, hx⟩, fun L' ⟨hne', hnd', hx'⟩ ↦ ?_⟩
  exact (tourArcFlow_eq_iff hne' hnd' hne hnd).mp (hx'.symm.trans hx)

/-- Exact projection equivalence: an arc-flow matrix `x` admits an MTZ order potential `u`
satisfying `IsMTZTourFlow x u` if and only if `x = tourArcFlow L` for some nonempty duplicate-free
customer list `L`. -/
theorem exists_isMTZTourFlow_iff_exists_tourList {N : Type*} [Fintype N]
    {x : Option N → Option N → ℝ} :
    (∃ u : N → ℝ, IsMTZTourFlow x u) ↔
      ∃ L : List N, L ≠ [] ∧ L.Nodup ∧ x = tourArcFlow L :=
  ⟨fun ⟨_, h⟩ ↦ let ⟨L, hne, hnd, hx, _⟩ := h.exists_tourList; ⟨L, hne, hnd, hx⟩,
    fun ⟨L, hne, hnd, hx⟩ ↦ ⟨tourOrderPotential L, hx ▸
      isMTZTourFlow_tourArcFlow_tourOrderPotential hne hnd⟩⟩

end MTZFormulation

/-! ### Finiteness and objective arc-weight sum identities -/

section FinitenessAndSum

/-- The set of arc-flow matrices `x : Option N → Option N → ℝ` admitting an MTZ order potential is
finite whenever `N` is finite. -/
theorem finite_isMTZTourFlow_x {N : Type*} [Fintype N] :
    {x : Option N → Option N → ℝ | ∃ u : N → ℝ, IsMTZTourFlow x u}.Finite := by
  classical
  let decode : (Option N → Option N → Bool) → (Option N → Option N → ℝ) :=
    fun g a b ↦ if g a b then 1 else 0
  refine (Set.finite_range decode).subset fun x ⟨u, hu⟩ ↦ ?_
  refine ⟨fun a b ↦ decide (x a b = 1), funext fun a ↦ funext fun b ↦ ?_⟩
  rcases hu.isBinary a b with hbin | hbin <;> simp [decode, hbin]

/-- Exact arc-weight sum formula along a duplicate-free customer list `L` over
`Finset.range (L.length + 1)`. -/
theorem sum_tourArcFlow_weight {N : Type*} [Fintype N] {L : List N} (hnd : L.Nodup)
    (w : Option N → Option N → ℝ) :
    ∑ a : Option N, ∑ b : Option N, w a b * tourArcFlow L a b =
      ∑ k ∈ Finset.range (L.length + 1),
        if hk : k + 1 < (tourNodes L).length then
          w ((tourNodes L)[k]'(by omega)) ((tourNodes L)[k + 1]'hk)
        else 0 := by
  classical
  let f : Fin (L.length + 1) → Option N × Option N := fun k ↦
    ((tourNodes L)[k.val]'(by simp; omega), (tourNodes L)[k.val + 1]'(by simp; omega))
  have hf_inj : Function.Injective f := by
    intro k₁ k₂ heq
    have hfst := congrArg Prod.fst heq
    dsimp only [f] at hfst
    rw [tourNodes_getElem_eq_dropLast L k₁.isLt, tourNodes_getElem_eq_dropLast L k₂.isLt] at hfst
    exact Fin.ext ((List.Nodup.getElem_inj_iff (nodup_none_cons_map_some hnd)).mp hfst)
  have hmem : ∀ p : Option N × Option N, p ∈ Finset.univ.image f ↔ IsTourArc L p.1 p.2 := by
    intro p
    refine ⟨?_, fun hp ↦ ?_⟩
    · intro hp
      obtain ⟨k, _, hkp⟩ := Finset.mem_image.mp hp
      rw [← hkp]
      exact isTourArc_iff_getElem.mpr ⟨k.val, by simp; omega, rfl, rfl⟩
    · obtain ⟨i, hi, hp1, hp2⟩ := isTourArc_iff_getElem.mp hp
      rw [length_tourNodes] at hi
      refine Finset.mem_image.mpr ⟨⟨i, by omega⟩, Finset.mem_univ _, Prod.ext ?_ ?_⟩ <;>
        [exact hp1; exact hp2]
  calc ∑ a : Option N, ∑ b : Option N, w a b * tourArcFlow L a b
      = ∑ p : Option N × Option N, w p.1 p.2 * tourArcFlow L p.1 p.2 :=
        (Fintype.sum_prod_type (fun p : Option N × Option N ↦
          w p.1 p.2 * tourArcFlow L p.1 p.2)).symm
    _ = ∑ p : Option N × Option N, if IsTourArc L p.1 p.2 then w p.1 p.2 else 0 := by
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        by_cases hp : IsTourArc L p.1 p.2
        · simp only [hp, ↓reduceIte, tourArcFlow_eq_one_iff.mpr hp, mul_one]
        · simp only [hp, ↓reduceIte, tourArcFlow_eq_zero_iff.mpr hp, mul_zero]
    _ = ∑ p ∈ Finset.univ.filter (fun p : Option N × Option N ↦ IsTourArc L p.1 p.2),
          w p.1 p.2 := by
        rw [Finset.sum_filter]
    _ = ∑ p ∈ Finset.univ.image f, w p.1 p.2 := by
        congr 1; ext p; simp [hmem p]
    _ = ∑ k : Fin (L.length + 1), w (f k).1 (f k).2 :=
        Finset.sum_image fun k₁ _ k₂ _ heq ↦ hf_inj heq
    _ = ∑ k ∈ Finset.range (L.length + 1),
          if hk : k + 1 < (tourNodes L).length then
            w ((tourNodes L)[k]'(by omega)) ((tourNodes L)[k + 1]'hk)
          else 0 := by
        rw [Finset.sum_fin_eq_sum_range]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        by_cases hk : k < L.length + 1
        · have hlt : k + 1 < (tourNodes L).length := by rw [length_tourNodes]; omega
          simp only [hk, ↓reduceDIte, hlt]; rfl
        · have hnlt : ¬ (k + 1 < (tourNodes L).length) := by rw [length_tourNodes]; omega
          simp only [hk, ↓reduceDIte, hnlt]

/-- Explicit first-arc, customer-to-customer, and return-arc decomposition of the weighted
`tourArcFlow` sum along a nonempty duplicate-free customer list `L`. -/
theorem sum_tourArcFlow_weight_split {N : Type*} [Fintype N] {L : List N}
    (hne : L ≠ []) (hnd : L.Nodup) (w : Option N → Option N → ℝ) :
    ∑ a : Option N, ∑ b : Option N, w a b * tourArcFlow L a b =
      w none (some (L.head hne)) +
        (∑ k ∈ Finset.range (L.length - 1),
          if hk : k + 1 < L.length then w (some L[k]) (some L[k + 1]) else 0) +
        w (some (L.getLast hne)) none := by
  rw [sum_tourArcFlow_weight hnd w, Finset.sum_range_succ]
  have hpos : 0 < L.length := List.length_pos_of_ne_nil hne
  have hlast_lt : L.length + 1 < (tourNodes L).length := by simp
  have hlast_term :
      (if hk : L.length + 1 < (tourNodes L).length then
          w ((tourNodes L)[L.length]'(by omega)) ((tourNodes L)[L.length + 1]'hk)
        else 0) = w (some (L.getLast hne)) none := by
    simp only [hlast_lt, ↓reduceDIte]
    have hc : (tourNodes L)[L.length]'(by rw [length_tourNodes]; omega) =
        some (L.getLast hne) := by
      have hc' := tourNodes_getElem_customer L (k := L.length - 1) (by omega)
      rw [List.getLast_eq_getElem]
      simpa [show L.length - 1 + 1 = L.length by omega] using hc'
    rw [hc, tourNodes_getElem_last L]
  have hlen_eq : L.length = (L.length - 1) + 1 := (Nat.sub_add_cancel hpos).symm
  have hzero_lt : 0 + 1 < (tourNodes L).length := by simp
  have hzero_term :
      (if hk : 0 + 1 < (tourNodes L).length then
          w ((tourNodes L)[0]'(by simp)) ((tourNodes L)[0 + 1]'hk)
        else 0) = w none (some (L.head hne)) := by
    simp only [hzero_lt, ↓reduceDIte, tourNodes_getElem_zero, tourNodes_getElem_customer L hpos,
      List.head_eq_getElem_zero]
  have hmid :
      ∑ k ∈ Finset.range L.length,
          (if hk : k + 1 < (tourNodes L).length then
              w ((tourNodes L)[k]'(by omega)) ((tourNodes L)[k + 1]'hk)
            else 0) =
        w none (some (L.head hne)) +
          ∑ k ∈ Finset.range (L.length - 1),
            if hk : k + 1 < L.length then w (some L[k]) (some L[k + 1]) else 0 := by
    conv_lhs => rw [hlen_eq, Finset.sum_range_succ']
    rw [hzero_term, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_lt : k + 1 < L.length := by
      rw [Finset.mem_range] at hk; omega
    have hkt_lt : k + 1 + 1 < (tourNodes L).length := by simp; omega
    have h1 : (tourNodes L)[k + 1]'(by omega) = some L[k] :=
      tourNodes_getElem_customer L (by omega)
    have h2 : (tourNodes L)[k + 1 + 1]'hkt_lt = some L[k + 1] :=
      tourNodes_getElem_customer L hk_lt
    simp only [hkt_lt, ↓reduceDIte, hk_lt, h1, h2]
  rw [hlast_term, hmid]

end FinitenessAndSum

/-! ### Concrete non-vacuity and subtour separation witnesses -/

section Witnesses

/-- Concrete 2-customer non-vacuity witness on `Fin 2`: the tour `[0, 1]` with `tourArcFlow` and
`tourOrderPotential` satisfies `IsMTZTourFlow`. -/
theorem exists_isMTZTourFlow_fin2 :
    ∃ (x : Option (Fin 2) → Option (Fin 2) → ℝ) (u : Fin 2 → ℝ),
      IsMTZTourFlow x u ∧ x none (some 0) = 1 ∧
        x (some 0) (some 1) = 1 ∧ x (some 1) none = 1 := by
  let L : List (Fin 2) := [0, 1]
  have hne : L ≠ [] := List.cons_ne_nil _ _
  have hnd : L.Nodup := by decide
  refine ⟨tourArcFlow L, tourOrderPotential L,
    isMTZTourFlow_tourArcFlow_tourOrderPotential hne hnd, ?_, ?_, ?_⟩ <;>
  · rw [tourArcFlow_eq_one_iff]
    first
    | exact isTourArc_iff_getElem.mpr ⟨0, by decide, rfl, rfl⟩
    | exact isTourArc_iff_getElem.mpr ⟨1, by decide, rfl, rfl⟩
    | exact isTourArc_iff_getElem.mpr ⟨2, by decide, rfl, rfl⟩

/-- Concrete 3-customer subtour-separation witness on `Fin 3`: the flow with `none → 0 → none`
and a disconnected 2-cycle `1 ↔ 2` satisfies binary integrality, looplessness, depot degree `1`,
and customer flow conservation `≤ 1`, yet admits no potential `u` satisfying `IsMTZTourFlow` and
equals `tourArcFlow L` for no list `L`. -/
theorem exists_degreeFlow_not_isMTZTourFlow_fin3 :
    ∃ x : Option (Fin 3) → Option (Fin 3) → ℝ,
      (∀ a b : Option (Fin 3), IsBinary (x a b)) ∧
      (∀ a : Option (Fin 3), x a a = 0) ∧
      (∑ b : Option (Fin 3), x none b = 1) ∧
      (∑ a : Option (Fin 3), x a none = 1) ∧
      (∀ i : Fin 3, (∑ b : Option (Fin 3), x (some i) b = ∑ a : Option (Fin 3), x a (some i)) ∧
        ∑ b : Option (Fin 3), x (some i) b ≤ 1) ∧
      x none (some 0) = 1 ∧ x (some 0) none = 1 ∧
      x (some 1) (some 2) = 1 ∧ x (some 2) (some 1) = 1 ∧
      (¬ ∃ u : Fin 3 → ℝ, IsMTZTourFlow x u) ∧
      (∀ L : List (Fin 3), x ≠ tourArcFlow L) := by
  let x : Option (Fin 3) → Option (Fin 3) → ℝ := fun a b ↦
    if (a = none ∧ b = some 0) ∨ (a = some 0 ∧ b = none) ∨
        (a = some 1 ∧ b = some 2) ∨ (a = some 2 ∧ b = some 1) then 1 else 0
  have hx_diag : ∀ a : Option (Fin 3), x a a = 0 := fun a ↦ by
    rcases a with _ | i
    · simp [x]
    · fin_cases i <;> simp [x]
  have hx_out_none : ∑ b : Option (Fin 3), x none b = 1 := by
    rw [Fintype.sum_option, Fin.sum_univ_three]
    simp [x]
  have hx_in_none : ∑ a : Option (Fin 3), x a none = 1 := by
    rw [Fintype.sum_option, Fin.sum_univ_three]
    simp [x]
  have hx_cust : ∀ i : Fin 3,
      (∑ b : Option (Fin 3), x (some i) b = ∑ a : Option (Fin 3), x a (some i)) ∧
        ∑ b : Option (Fin 3), x (some i) b ≤ 1 := fun i ↦ by
    fin_cases i <;> constructor <;>
      (simp only [Fintype.sum_option, Fin.sum_univ_three]; simp [x])
  refine ⟨x, fun a b ↦ isBinary_ite _, hx_diag, hx_out_none, hx_in_none, hx_cust,
    by simp [x], by simp [x], by simp [x], by simp [x], ?_, ?_⟩
  · rintro ⟨u, hu⟩
    have h12 := hu.mtz 1 2
    have h21 := hu.mtz 2 1
    have hx12 : x (some 1) (some 2) = 1 := by simp [x]
    have hx21 : x (some 2) (some 1) = 1 := by simp [x]
    rw [hx12, sub_self, zero_mul] at h12
    rw [hx21, sub_self, zero_mul] at h21
    linarith
  · intro L hEq
    have h12 : IsTourArc L (some 1) (some 2) := by
      have hcon := congrFun (congrFun hEq (some 1)) (some 2)
      have hx12 : x (some 1) (some 2) = 1 := by simp [x]
      rw [hx12] at hcon
      exact tourArcFlow_eq_one_iff.mp hcon.symm
    have h1mem : (1 : Fin 3) ∈ L := h12.mem_left_some
    have hne : L ≠ [] := List.ne_nil_of_mem h1mem
    have h0head : IsTourArc L none (some (L.head hne)) :=
      (isTourArc_none_left_iff_of_ne_nil hne).mpr rfl
    have hxhead : x none (some (L.head hne)) = 1 := by
      have hcon := congrFun (congrFun hEq none) (some (L.head hne))
      rwa [tourArcFlow_eq_one_iff.mpr h0head] at hcon
    have hl0 : L[0]'(List.length_pos_of_ne_nil hne) = 0 := by
      rw [← List.head_eq_getElem_zero hne]
      by_contra hne0
      have hbad : x none (some (L.head hne)) = 0 := by
        simp [x, Option.some.injEq, hne0]
      linarith
    have hex_ne : ∃ k : ℕ, ∃ hk : k < L.length, L[k]'hk ≠ 0 := by
      obtain ⟨k, hk, hlk⟩ := List.getElem_of_mem h1mem
      exact ⟨k, hk, by rw [hlk]; decide⟩
    let m : ℕ := Nat.find hex_ne
    have hm_spec : ∃ hm : m < L.length, L[m]'hm ≠ 0 := Nat.find_spec hex_ne
    have hm_lt : m < L.length := hm_spec.1
    have hm_ne : L[m]'hm_lt ≠ 0 := hm_spec.2
    have hm_pos : 0 < m := by
      rcases Nat.eq_zero_or_pos m with hm0 | hpos
      · exfalso
        have hl0' : L[m]'hm_lt = 0 := by simpa [hm0] using hl0
        exact hm_ne hl0'
      · exact hpos
    have hm_prev : L[m - 1]'(by omega) = 0 := by
      by_contra hprev_ne
      have hle := Nat.find_min' hex_ne ⟨by omega, hprev_ne⟩
      omega
    have harc_step : IsTourArc L (some 0) (some (L[m]'hm_lt)) :=
      isTourArc_some_some_iff_getElem.mpr
        ⟨m - 1, by omega, hm_prev, by congr 1; omega⟩
    have hx_step : x (some 0) (some (L[m]'hm_lt)) = 1 := by
      have hcon := congrFun (congrFun hEq (some 0)) (some (L[m]'hm_lt))
      rwa [tourArcFlow_eq_one_iff.mpr harc_step] at hcon
    have hx_zero : x (some 0) (some (L[m]'hm_lt)) = 0 := by
      simp [x]
    linarith

end Witnesses

end PaperLib.Optimization
