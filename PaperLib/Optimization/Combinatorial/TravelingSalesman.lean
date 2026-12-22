module

public import PaperLib.Combinatorics.Digraph.DirectedPathCycle
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian

import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.List.Count
import Mathlib.Tactic.Abel

/-!
# Traveling Salesman Tour Weights, Path-to-Cycle Reduction, and Jonker–Volgenant Reduction

Reusable combinatorial optimization infrastructure for ATSP and STSP on `Digraph V` and
`SimpleGraph V` over an ordered commutative monoid `W`:

1. **Directed path and cycle weights** (`directedPathWeight`, `directedCycleWeight`):
   append/map laws, cyclic rotation invariance, order bounds, and `(⊤ : Digraph V)` vs
   `(⊤ : Digraph V).loopless` Hamiltonian cycle equivalence.
2. **Vertex-anchored path-to-circuit reduction** (`zeroIncomingWeight`):
   exact equivalence `exists_directedCycle_weight_eq_iff_directedPath`.
3. **Undirected walk weights and Jonker–Volgenant (1983/1986) reduction** (`simpleWalkWeight`,
   `jvWeight`, `jvCycle`):
   walk weights via `Walk.darts`, symmetric `V ⊕ V` weights, alternating cycles `jvCycle`,
   dart-count structure, and optimality equivalence for nonnegative and shifted signed costs.
4. **Non-vacuity witnesses on `Fin 3`** (`tspWitnessCost`, `jvCycle_tspWitnessCost_opt_isMin`).

## Main declarations

- `Optimization.directedPathWeight`, `Optimization.directedCycleWeight`,
  `Optimization.directedCycleWeight_rotate`, `Optimization.isDirectedCycle_top_loopless_iff`
- `Optimization.zeroIncomingWeight`, `Optimization.exists_directedCycle_weight_eq_iff_directedPath`
- `Optimization.simpleWalkWeight`, `Optimization.jvWeight`, `Optimization.jvCycle`,
  `Optimization.jvCycle_isHamiltonianCycle`, `Optimization.simpleWalkWeight_jvCycle`
- `Optimization.jvLLCount`, `Optimization.jvRRCount`, `Optimization.jvLRCount`,
  `Optimization.jvRLCount`, `Optimization.jvMatchCount`, `Optimization.jvCrossNonMatchCount`,
  `Optimization.jv_hamiltonianCycle_structure`,
  `Optimization.jv_matching_orientation_and_cycle_of_matchCount_eq`,
  `Optimization.jv_weight_ge_of_matchCount_lt`, `Optimization.jv_weight_ge_of_llCount_pos`
- `Optimization.jv_exists_walk_weight_eq_iff`,
  `Optimization.jv_directedCycle_min_of_hamiltonianCycle_min`,
  `Optimization.jvCycle_isMin_of_directedCycle_isMin`,
  `Optimization.jv_shifted_exists_walk_weight_eq_iff`,
  `Optimization.jv_shifted_directedCycle_min_of_hamiltonianCycle_min`,
  `Optimization.jvCycle_shifted_isMin_of_directedCycle_isMin`
- `Optimization.tspWitnessCost`, `Optimization.jvCycle_tspWitnessCost_opt_isMin`,
  `Optimization.directedCycleWeight_zeroIncomingWeight_tspWitnessCost`

## References

* Robin Houston, *Tackling the Minimal Superpermutation Problem*, arXiv:1408.5108 (2014) (source
  licensed under CC BY 3.0).
-/

public section

open scoped List

namespace Optimization

/-! ### Section 1: Directed Path and Cycle Tour Weights -/

section DirectedWeights
variable {V W : Type*} [AddCommMonoid W]

/-- Total directed weight of a vertex list `P` regarded as a directed path. -/
def directedPathWeight (w : V → V → W) : List V → W
  | [] | [_] => 0
  | u :: v :: t => w u v + directedPathWeight w (v :: t)

/-- Closed-form characterization of `directedPathWeight` via `List.zipWith`. -/
theorem directedPathWeight_def (w : V → V → W) (P : List V) :
    directedPathWeight w P = (List.zipWith w P P.tail).sum := by
  match P with
  | [] | [_] => rfl
  | u :: v :: t =>
    simp [directedPathWeight, List.zipWith_cons_cons, directedPathWeight_def w (v :: t)]

/-- Directed path weight of the empty list. -/
@[simp] theorem directedPathWeight_nil (w : V → V → W) : directedPathWeight w [] = 0 := by rfl

/-- Directed path weight of a singleton vertex list. -/
@[simp] theorem directedPathWeight_singleton (w : V → V → W) (u : V) :
    directedPathWeight w [u] = 0 := by rfl

/-- Directed path weight on a list with at least two vertices. -/
@[simp] theorem directedPathWeight_cons_cons (w : V → V → W) (u v : V) (t : List V) :
    directedPathWeight w (u :: v :: t) = w u v + directedPathWeight w (v :: t) := by rfl

/-- Directed path weight splits across concatenation of nonempty lists plus the bridging arc. -/
theorem directedPathWeight_append (w : V → V → W) {P Q : List V} (hP : P ≠ []) (hQ : Q ≠ []) :
    directedPathWeight w (P ++ Q) =
      directedPathWeight w P + w (P.getLast hP) (Q.head hQ) + directedPathWeight w Q := by
  match P, hP with
  | [u], _ => cases Q with | nil => exact absurd rfl hQ | cons _ _ => simp
  | _ :: v :: t, _ =>
    have ih := directedPathWeight_append w (P := v :: t) (List.cons_ne_nil v t) hQ
    rw [List.cons_append] at ih
    rw [List.cons_append, List.cons_append, directedPathWeight_cons_cons, ih,
      List.getLast_cons (List.cons_ne_nil v t), directedPathWeight_cons_cons]; abel

/-- Directed path weight of appending a single vertex to a nonempty list. -/
theorem directedPathWeight_append_singleton (w : V → V → W) {P : List V} (hP : P ≠ []) (v : V) :
    directedPathWeight w (P ++ [v]) = directedPathWeight w P + w (P.getLast hP) v := by
  simpa using directedPathWeight_append w hP (List.cons_ne_nil v [])

/-- Mapping vertices along `f` pulls back `directedPathWeight`. -/
theorem directedPathWeight_map {U : Type*} (f : U → V) (w : V → V → W) (P : List U) :
    directedPathWeight w (P.map f) = directedPathWeight (fun x y ↦ w (f x) (f y)) P := by
  match P with
  | [] | [_] => rfl
  | _ :: v :: t =>
    simp only [List.map_cons, directedPathWeight_cons_cons]
    congr 1; exact directedPathWeight_map f w (v :: t)

section DirectedPathOrder
variable [LinearOrder W] [IsOrderedAddMonoid W]
/-- Directed path weight is nonnegative when all arc weights are nonnegative. -/
theorem directedPathWeight_nonneg {w : V → V → W} (hw : ∀ u v, 0 ≤ w u v) :
    ∀ P : List V, 0 ≤ directedPathWeight w P
  | [] | [_] => le_rfl
  | u :: v :: t => add_nonneg (hw u v) (directedPathWeight_nonneg hw (v :: t))

/-- Directed path weight of a duplicate-free list is nonnegative under off-diagonal
nonnegativity. -/
theorem directedPathWeight_nonneg_of_nodup {w : V → V → W} (hw : ∀ u v, u ≠ v → 0 ≤ w u v) :
    ∀ {P : List V}, P.Nodup → 0 ≤ directedPathWeight w P
  | [], _ | [_], _ => le_rfl
  | u :: v :: _, hnd =>
    add_nonneg (hw u v (fun h ↦ (List.nodup_cons.mp hnd).1 (h ▸ List.mem_cons_self)))
      (directedPathWeight_nonneg_of_nodup hw hnd.of_cons)

/-- Upper bound on `directedPathWeight` when every arc weight is at most `U`. -/
theorem directedPathWeight_le {w : V → V → W} {U : W} (hw : ∀ u v, w u v ≤ U) :
    ∀ P : List V, directedPathWeight w P ≤ (P.length - 1) • U
  | [] | [_] => by simp
  | u :: v :: t => by
    simpa [List.length_cons, succ_nsmul'] using
      add_le_add (hw u v) (directedPathWeight_le hw (v :: t))

/-- Upper bound on `directedPathWeight` along a duplicate-free list under `U`. -/
theorem directedPathWeight_le_of_nodup {w : V → V → W} {U : W} (hw : ∀ u v, u ≠ v → w u v ≤ U) :
    ∀ {P : List V}, P.Nodup → directedPathWeight w P ≤ (P.length - 1) • U
  | [], _ | [_], _ => by simp
  | u :: v :: _, hnd => by
    have huv : u ≠ v := fun h ↦ (List.nodup_cons.mp hnd).1 (h ▸ List.mem_cons_self)
    simpa [List.length_cons, succ_nsmul'] using
      add_le_add (hw u v huv) (directedPathWeight_le_of_nodup hw hnd.of_cons)

/-- Lower bound on `directedPathWeight` along a duplicate-free list under `L`. -/
theorem le_directedPathWeight_of_nodup {w : V → V → W} {L : W} (hw : ∀ u v, u ≠ v → L ≤ w u v) :
    ∀ {P : List V}, P.Nodup → (P.length - 1) • L ≤ directedPathWeight w P
  | [], _ | [_], _ => by simp
  | u :: v :: _, hnd => by
    have huv : u ≠ v := fun h ↦ (List.nodup_cons.mp hnd).1 (h ▸ List.mem_cons_self)
    simpa [List.length_cons, succ_nsmul'] using
      add_le_add (hw u v huv) (le_directedPathWeight_of_nodup hw hnd.of_cons)
end DirectedPathOrder

/-- Total directed weight of a vertex list `C` regarded as a closed directed cycle. -/
def directedCycleWeight (w : V → V → W) : List V → W
  | [] => 0
  | u :: t => directedPathWeight w (u :: t) + w ((u :: t).getLast (List.cons_ne_nil u t)) u

/-- Definitional characterization of `directedCycleWeight`. -/
theorem directedCycleWeight_def (w : V → V → W) (C : List V) :
    directedCycleWeight w C = match C with
      | [] => 0
      | u :: t =>
        directedPathWeight w (u :: t) + w ((u :: t).getLast (List.cons_ne_nil u t)) u := by
  cases C <;> rfl

/-- Directed cycle weight of the empty list. -/
@[simp] theorem directedCycleWeight_nil (w : V → V → W) : directedCycleWeight w [] = 0 := by rfl

/-- Directed cycle weight of a singleton list equals the self-loop weight. -/
theorem directedCycleWeight_singleton (w : V → V → W) (u : V) :
    directedCycleWeight w [u] = w u u := by simp [directedCycleWeight_def]

/-- Directed cycle weight on a nonempty list `u :: t`. -/
@[simp] theorem directedCycleWeight_cons (w : V → V → W) (u : V) (t : List V) :
    directedCycleWeight w (u :: t) =
      directedPathWeight w (u :: t) + w ((u :: t).getLast (List.cons_ne_nil u t)) u := by rfl

private lemma directedCycleWeight_rotate_one (w : V → V → W) (C : List V) :
    directedCycleWeight w (C.rotate 1) = directedCycleWeight w C := by
  cases C with
  | nil => rfl
  | cons a t =>
    cases t with
    | nil => simp
    | cons b t' =>
      have hrot : (a :: b :: t').rotate 1 = b :: (t' ++ [a]) := by simp [List.rotate_cons_succ]
      have h1 : directedPathWeight w (b :: (t' ++ [a])) =
          directedPathWeight w (b :: t') + w ((b :: t').getLast (List.cons_ne_nil b t')) a :=
        directedPathWeight_append_singleton w (List.cons_ne_nil b t') a
      have h2 : (b :: (t' ++ [a])).getLast (List.cons_ne_nil b (t' ++ [a])) = a := by
        simp
      rw [hrot, directedCycleWeight_cons, h1, h2, directedCycleWeight_cons,
        directedPathWeight_cons_cons, List.getLast_cons (List.cons_ne_nil b t')]; abel

/-- Directed cycle weight is invariant under cyclic rotations. -/
theorem directedCycleWeight_rotate (w : V → V → W) (C : List V) (k : ℕ) :
    directedCycleWeight w (C.rotate k) = directedCycleWeight w C := by
  induction k with | zero => simp | succ k ih => rw [← List.rotate_rotate,
    directedCycleWeight_rotate_one, ih]

/-- Rotation-equivalent lists have equal directed cycle weight. -/
theorem directedCycleWeight_of_isRotated (w : V → V → W) {C C' : List V} (h : C ~r C') :
    directedCycleWeight w C' = directedCycleWeight w C := by
  obtain ⟨k, rfl⟩ := h; exact directedCycleWeight_rotate w C k

/-- Mapping vertices along `f` pulls back `directedCycleWeight`. -/
theorem directedCycleWeight_map {U : Type*} (f : U → V) (w : V → V → W) (C : List U) :
    directedCycleWeight w (C.map f) = directedCycleWeight (fun x y ↦ w (f x) (f y)) C := by
  cases C with
  | nil => rfl
  | cons u t =>
    have hlast : (f u :: t.map f).getLast (List.cons_ne_nil _ _) =
        f ((u :: t).getLast (List.cons_ne_nil u t)) := by
      simpa using List.getLast_map (f := f) (by simp : (u :: t).map f ≠ [])
    rw [List.map_cons, directedCycleWeight_cons, hlast, ← List.map_cons, directedPathWeight_map]
    rfl

section DirectedCycleOrder
variable [LinearOrder W] [IsOrderedAddMonoid W]
private lemma getLast_ne_head_of_nodup {C : List V} (hnd : C.Nodup) (hlen : 2 ≤ C.length) :
    C.getLast (List.ne_nil_of_length_pos (by omega)) ≠
      C.head (List.ne_nil_of_length_pos (by omega)) := by
  match C, hlen with
  | _ :: v :: s, _ =>
    intro hEq; rw [List.getLast_cons (List.cons_ne_nil v s), List.head_cons] at hEq
    exact (List.nodup_cons.mp hnd).1 (hEq ▸ List.getLast_mem _)

/-- Directed cycle weight is nonnegative when all arc weights are nonnegative. -/
theorem directedCycleWeight_nonneg {w : V → V → W} (hw : ∀ u v, 0 ≤ w u v) (C : List V) :
    0 ≤ directedCycleWeight w C := by
  cases C with
  | nil => exact le_rfl
  | cons _ _ => exact add_nonneg (directedPathWeight_nonneg hw _) (hw _ _)

/-- Upper bound on `directedCycleWeight` when every arc weight is at most `U`. -/
theorem directedCycleWeight_le {w : V → V → W} {U : W} (hw : ∀ u v, w u v ≤ U) (C : List V) :
    directedCycleWeight w C ≤ C.length • U := by
  cases C with
  | nil => simp
  | cons u t =>
    simpa [List.length_cons, succ_nsmul] using
      add_le_add (directedPathWeight_le hw (u :: t)) (hw _ u)

/-- Upper bound on `directedCycleWeight` for a duplicate-free list (`2 ≤ C.length`) under `U`. -/
theorem directedCycleWeight_le_of_nodup {w : V → V → W} {U : W}
    (hw : ∀ u v, u ≠ v → w u v ≤ U) {C : List V} (hnd : C.Nodup) (hlen : 2 ≤ C.length) :
    directedCycleWeight w C ≤ C.length • U := by
  rcases C with _ | ⟨u, _ | ⟨v, s⟩⟩ <;> try (simp at hlen; done)
  simpa [List.length_cons, succ_nsmul] using
    add_le_add (directedPathWeight_le_of_nodup hw hnd) (hw _ u (getLast_ne_head_of_nodup hnd hlen))

/-- Lower bound on `directedCycleWeight` for a duplicate-free list (`2 ≤ C.length`) under `L`. -/
theorem le_directedCycleWeight_of_nodup {w : V → V → W} {L : W}
    (hw : ∀ u v, u ≠ v → L ≤ w u v) {C : List V} (hnd : C.Nodup) (hlen : 2 ≤ C.length) :
    C.length • L ≤ directedCycleWeight w C := by
  rcases C with _ | ⟨u, _ | ⟨v, s⟩⟩ <;> try (simp at hlen; done)
  simpa [List.length_cons, succ_nsmul] using
    add_le_add (le_directedPathWeight_of_nodup hw hnd) (hw _ u (getLast_ne_head_of_nodup hnd hlen))
end DirectedCycleOrder

/-- Directed paths in `(⊤ : Digraph V)` and `(⊤ : Digraph V).loopless` coincide. -/
theorem isDirectedPath_top_loopless_iff {P : List V} :
    (⊤ : Digraph V).loopless.IsDirectedPath P ↔ (⊤ : Digraph V).IsDirectedPath P := by
  refine ⟨Digraph.IsDirectedPath.mono (Digraph.loopless_le _), fun hP ↦ ⟨hP.ne_nil, hP.nodup, ?_⟩⟩
  rw [List.isChain_iff_getElem]; intro i hi; refine ⟨trivial, fun hEq ↦ ?_⟩
  rw [Digraph.diagDigraph_adj] at hEq
  exact absurd (Fin.mk.inj ((List.nodup_iff_injective_getElem.mp hP.nodup) hEq :
    (⟨i, by omega⟩ : Fin P.length) = ⟨i + 1, hi⟩)) (by omega)

/-- Directed cycles of length `≥ 2` in `(⊤ : Digraph V).loopless` and `(⊤ : Digraph V)` match. -/
theorem isDirectedCycle_top_loopless_iff {C : List V} (hlen : 2 ≤ C.length) :
    (⊤ : Digraph V).loopless.IsDirectedCycle C ↔ (⊤ : Digraph V).IsDirectedCycle C := by
  refine ⟨Digraph.IsDirectedCycle.mono (Digraph.loopless_le _), fun hC ↦ ?_⟩
  have hP := isDirectedPath_top_loopless_iff.mpr hC.isDirectedPath
  refine ⟨hP.ne_nil, hP.nodup, hP.isChain, trivial, ?_⟩
  rw [Digraph.diagDigraph_adj]; exact getLast_ne_head_of_nodup hC.nodup hlen

/-- Weight upper bound for a Hamiltonian path on `[Fintype V]` under off-diagonal bound `U`. -/
theorem directedPathWeight_le_card_sub_one [Fintype V] [LinearOrder W] [IsOrderedAddMonoid W]
    {w : V → V → W} {U : W} (hw : ∀ u v, u ≠ v → w u v ≤ U) {P : List V}
    (hP : (⊤ : Digraph V).IsDirectedPath P) (hlen : P.length = Fintype.card V) :
    directedPathWeight w P ≤ (Fintype.card V - 1) • U := by
  simpa [hlen] using directedPathWeight_le_of_nodup hw hP.nodup

/-- Weight upper bound for a Hamiltonian cycle on `[Fintype V]` (`2 ≤ Fintype.card V`). -/
theorem directedCycleWeight_le_card [Fintype V] [LinearOrder W] [IsOrderedAddMonoid W]
    {w : V → V → W} {U : W} (hw : ∀ u v, u ≠ v → w u v ≤ U) {C : List V}
    (hC : (⊤ : Digraph V).IsDirectedCycle C) (hlen : C.length = Fintype.card V)
    (hcard : 2 ≤ Fintype.card V) : directedCycleWeight w C ≤ Fintype.card V • U := by
  simpa [hlen] using directedCycleWeight_le_of_nodup hw hC.nodup (hlen ▸ hcard)
end DirectedWeights

/-! ### Section 2: Vertex-Anchored Path-to-Circuit Weight Reduction -/

section ZeroIncoming
variable {V W : Type*} [AddCommMonoid W]
/-- Reweighted arc cost that zeros out every arc entering anchor vertex `o`. -/
noncomputable def zeroIncomingWeight (w : V → V → W) (o : V) (u v : V) : W := by
  classical exact if v = o then 0 else w u v

/-- Unapplied definitional equality for `zeroIncomingWeight`. -/
theorem zeroIncomingWeight_def (w : V → V → W) (o : V) :
    zeroIncomingWeight w o = fun u v ↦ by classical exact if v = o then 0 else w u v := by rfl

/-- Evaluation of `zeroIncomingWeight` on arcs entering `o`. -/
@[simp] theorem zeroIncomingWeight_apply_eq (w : V → V → W) (o u : V) :
    zeroIncomingWeight w o u o = 0 := by classical simp [zeroIncomingWeight]

/-- Evaluation of `zeroIncomingWeight` on arcs not entering `o`. -/
@[simp] theorem zeroIncomingWeight_apply_ne (w : V → V → W) {o v : V} (hvo : v ≠ o) (u : V) :
    zeroIncomingWeight w o u v = w u v := by classical simp [zeroIncomingWeight, hvo]

private lemma directedPathWeight_zeroIncoming_of_notMem_tail (w : V → V → W) (o : V) :
    ∀ P : List V, o ∉ P.tail →
      directedPathWeight (zeroIncomingWeight w o) P = directedPathWeight w P
  | [], _ | [_], _ => rfl
  | u :: v :: t, ho => by
    simp only [List.tail_cons, List.mem_cons, not_or] at ho
    rw [directedPathWeight_cons_cons, directedPathWeight_cons_cons,
      zeroIncomingWeight_apply_ne w (Ne.symm ho.1) u,
      directedPathWeight_zeroIncoming_of_notMem_tail w o (v :: t) ho.2]

/-- For a duplicate-free list starting at `o`, the cycle weight under `zeroIncomingWeight w o`
equals the path weight under `w`. -/
theorem directedCycleWeight_zeroIncomingWeight_of_head_eq (w : V → V → W) {o : V} {C : List V}
    (hnd : C.Nodup) (hhead : C.head? = some o) :
    directedCycleWeight (zeroIncomingWeight w o) C = directedPathWeight w C := by
  cases C with
  | nil => simp at hhead
  | cons u t =>
    obtain rfl : o = u := by simpa using hhead.symm
    rw [directedCycleWeight_cons, zeroIncomingWeight_apply_eq, add_zero,
      directedPathWeight_zeroIncoming_of_notMem_tail w o (o :: t) (List.nodup_cons.mp hnd).1]

/-- **Vertex-anchored path-to-cycle correspondence**: for `[Fintype V]`, `o : V`, and `c : W`, a
Hamiltonian cycle of `(⊤ : Digraph V)` of `zeroIncomingWeight w o`-weight `c` exists iff a
Hamiltonian path starting at `o` of `w`-weight `c` exists. -/
theorem exists_directedCycle_weight_eq_iff_directedPath [Fintype V]
    (w : V → V → W) (o : V) (c : W) :
    (∃ C : List V, (⊤ : Digraph V).IsDirectedCycle C ∧ C.length = Fintype.card V ∧
        directedCycleWeight (zeroIncomingWeight w o) C = c) ↔
      (∃ P : List V, (⊤ : Digraph V).IsDirectedPath P ∧ P.length = Fintype.card V ∧
        P.head? = some o ∧ directedPathWeight w P = c) := by
  constructor
  · rintro ⟨C, hC, hlen, hwt⟩; classical
    have hoC : o ∈ C := by
      rw [← List.mem_toFinset, Finset.eq_univ_of_card C.toFinset
        (by rw [List.toFinset_card_of_nodup hC.nodup, hlen])]
      exact Finset.mem_univ o
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hoC
    have hPcyc := hC.rotate k
    have hPhead : (C.rotate k).head? = some C[k] := by
      rw [List.rotate_eq_drop_append_take hk.le, List.head?_append_of_ne_nil _ (by simp [hk])]
      simp [List.getElem?_eq_getElem hk]
    refine ⟨C.rotate k, hPcyc.isDirectedPath, by simpa using hlen, hPhead, ?_⟩
    rw [← directedCycleWeight_zeroIncomingWeight_of_head_eq w hPcyc.nodup hPhead,
      directedCycleWeight_rotate, hwt]
  · rintro ⟨P, hP, hlen, hhead, hwt⟩
    exact ⟨P, ⟨hP.ne_nil, hP.nodup, hP.isChain, trivial⟩, hlen,
      by rw [directedCycleWeight_zeroIncomingWeight_of_head_eq w hP.nodup hhead, hwt]⟩
end ZeroIncoming

/-! ### Section 3a: Undirected Walk Weights and Jonker–Volgenant Construction -/

section SimpleWalkWeight
variable {V W : Type*} [AddCommMonoid W]

/-- Total weight of a walk in `(⊤ : SimpleGraph V)` along `d`. -/
def simpleWalkWeight (d : V → V → W) : ∀ {u v : V}, (⊤ : SimpleGraph V).Walk u v → W
  | _, _, .nil => 0
  | u, _, .cons (v := v) _ q => d u v + simpleWalkWeight d q

/-- Closed-form expression for `simpleWalkWeight` as the sum over `p.darts`. -/
theorem simpleWalkWeight_def (d : V → V → W) {u v : V} (p : (⊤ : SimpleGraph V).Walk u v) :
    simpleWalkWeight d p = (p.darts.map fun e ↦ d e.fst e.snd).sum := by
  induction p with | nil => rfl | cons _ _ ih => simp [simpleWalkWeight, ih]

/-- Walk weight of the empty walk. -/
@[simp] theorem simpleWalkWeight_nil (d : V → V → W) (u : V) :
    simpleWalkWeight d (SimpleGraph.Walk.nil : (⊤ : SimpleGraph V).Walk u u) = 0 := by rfl

/-- Walk weight of prepending an edge. -/
@[simp] theorem simpleWalkWeight_cons (d : V → V → W) {u v w : V}
    (h : (⊤ : SimpleGraph V).Adj u v) (q : (⊤ : SimpleGraph V).Walk v w) :
    simpleWalkWeight d (SimpleGraph.Walk.cons h q) = d u v + simpleWalkWeight d q := by rfl

/-- Walk weight equals the sum of dart weights along `p.darts`. -/
theorem simpleWalkWeight_eq_sum_darts (d : V → V → W) {u v : V}
    (p : (⊤ : SimpleGraph V).Walk u v) :
    simpleWalkWeight d p = (p.darts.map fun e ↦ d e.fst e.snd).sum := simpleWalkWeight_def d p

/-- Copying endpoints preserves `simpleWalkWeight`. -/
@[simp] theorem simpleWalkWeight_copy (d : V → V → W) {u v u' v' : V}
    (p : (⊤ : SimpleGraph V).Walk u v) (hu : u = u') (hv : v = v') :
    simpleWalkWeight d (p.copy hu hv) = simpleWalkWeight d p := by subst hu hv; rfl

/-- Walk weight is additive under walk concatenation. -/
theorem simpleWalkWeight_append (d : V → V → W) {u v w : V}
    (p : (⊤ : SimpleGraph V).Walk u v) (q : (⊤ : SimpleGraph V).Walk v w) :
    simpleWalkWeight d (p.append q) = simpleWalkWeight d p + simpleWalkWeight d q := by
  simp [simpleWalkWeight_def, SimpleGraph.Walk.darts_append]

/-- Walk weight is preserved under walk reversal when `d` is symmetric. -/
theorem simpleWalkWeight_reverse (d : V → V → W) (hsymm : ∀ x y, d x y = d y x)
    {u v : V} (p : (⊤ : SimpleGraph V).Walk u v) :
    simpleWalkWeight d p.reverse = simpleWalkWeight d p := by
  rw [simpleWalkWeight_def, simpleWalkWeight_def, SimpleGraph.Walk.darts_reverse,
    List.map_reverse, List.sum_reverse, List.map_map]
  congr 1; exact List.map_congr_left fun e _ ↦ hsymm e.snd e.fst

/-- Walk weight is invariant under rotating a closed walk in `[DecidableEq V]`. -/
theorem simpleWalkWeight_rotate [DecidableEq V] (d : V → V → W) {v u : V}
    (p : (⊤ : SimpleGraph V).Walk v v) (hu : u ∈ p.support) :
    simpleWalkWeight d (p.rotate u hu) = simpleWalkWeight d p := by
  rw [simpleWalkWeight_def, simpleWalkWeight_def]
  exact ((p.rotate_darts u hu).perm.map _).sum_eq

/-- Jonker–Volgenant symmetric weight matrix on `V ⊕ V`. -/
noncomputable def jvWeight (c : V → V → W) (M K : W) : (V ⊕ V) → (V ⊕ V) → W
  | .inl i, .inr j => by classical exact if i = j then 0 else M + c j i
  | .inr i, .inl j => by classical exact if i = j then 0 else M + c i j
  | .inl _, .inl _ => K
  | .inr _, .inr _ => K

/-- Unapplied definitional characterization of `jvWeight`. -/
theorem jvWeight_def (c : V → V → W) (M K : W) :
    jvWeight c M K = fun x y ↦ match x, y with
      | .inl i, .inr j => by classical exact if i = j then 0 else M + c j i
      | .inr i, .inl j => by classical exact if i = j then 0 else M + c i j
      | .inl _, .inl _ => K
      | .inr _, .inr _ => K := by rfl

/-- Evaluation of `jvWeight` on a left-to-right pair. -/
@[simp] theorem jvWeight_inl_inr (c : V → V → W) (M K : W) (i j : V) :
    jvWeight c M K (.inl i) (.inr j) = by
      classical exact if i = j then 0 else M + c j i := by rfl

/-- Evaluation of `jvWeight` on a right-to-left pair. -/
@[simp] theorem jvWeight_inr_inl (c : V → V → W) (M K : W) (i j : V) :
    jvWeight c M K (.inr i) (.inl j) = by
      classical exact if i = j then 0 else M + c i j := by rfl

/-- Evaluation of `jvWeight` on a left-to-left pair. -/
@[simp] theorem jvWeight_inl_inl (c : V → V → W) (M K : W) (i j : V) :
    jvWeight c M K (.inl i) (.inl j) = K := by rfl

/-- Evaluation of `jvWeight` on a right-to-right pair. -/
@[simp] theorem jvWeight_inr_inr (c : V → V → W) (M K : W) (i j : V) :
    jvWeight c M K (.inr i) (.inr j) = K := by rfl

/-- Symmetry of `jvWeight`. -/
theorem jvWeight_symm (c : V → V → W) (M K : W) (x y : V ⊕ V) :
    jvWeight c M K x y = jvWeight c M K y x := by
  classical cases x <;> cases y <;> simp [eq_comm]

/-- Nonnegativity of `jvWeight` when off-diagonal costs, `M`, and `K` are nonnegative. -/
theorem jvWeight_nonneg [LinearOrder W] [IsOrderedAddMonoid W] {c : V → V → W} {M K : W}
    (hc : ∀ i j, i ≠ j → 0 ≤ c i j) (hM : 0 ≤ M) (hK : 0 ≤ K) (x y : V ⊕ V) :
    0 ≤ jvWeight c M K x y := by
  classical cases x <;> cases y <;> simp only [jvWeight_inl_inr, jvWeight_inr_inl,
    jvWeight_inl_inl, jvWeight_inr_inr, hK]
  · split_ifs with h <;> [exact le_rfl; exact add_nonneg hM (hc _ _ (Ne.symm h))]
  · split_ifs with h <;> [exact le_rfl; exact add_nonneg hM (hc _ _ h)]

/-- Alternating walk on `(⊤ : SimpleGraph (V ⊕ V))` visiting `[inl v₀, inr v₀, ...]` along `P`. -/
def jvPath : (P : List V) → (hP : P ≠ []) →
    (⊤ : SimpleGraph (V ⊕ V)).Walk (.inl (P.head hP)) (.inr (P.getLast hP))
  | [u], _ =>
    SimpleGraph.Walk.cons (v := .inr u) ((SimpleGraph.top_adj _ _).mpr Sum.inl_ne_inr)
      SimpleGraph.Walk.nil
  | u :: v :: t, _ =>
    (SimpleGraph.Walk.cons (v := .inr u) ((SimpleGraph.top_adj _ _).mpr Sum.inl_ne_inr) <|
      SimpleGraph.Walk.cons (v := .inl v) ((SimpleGraph.top_adj _ _).mpr Sum.inr_ne_inl) <|
        (jvPath (v :: t) (List.cons_ne_nil v t)).copy
          (congrArg Sum.inl List.head_cons)
          (congrArg Sum.inr (List.getLast_cons (List.cons_ne_nil v t)).symm)).copy
      (congrArg Sum.inl List.head_cons.symm) rfl

/-- Length of `jvPath P hP`. -/
@[simp] theorem jvPath_length : ∀ (P : List V) (hP : P ≠ []),
    (jvPath P hP).length = 2 * P.length - 1
  | [_], _ => rfl
  | _ :: v :: t, _ => by
    have ih := jvPath_length (v :: t) (List.cons_ne_nil v t)
    simp only [jvPath, SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_cons, ih,
      List.length_cons]; omega

private lemma jvPath_support : ∀ (P : List V) (hP : P ≠ []),
    (jvPath P hP).support = P.flatMap (fun x : V ↦ [Sum.inl x, Sum.inr x])
  | [_], _ => rfl
  | _ :: v :: t, _ => by
    have ih := jvPath_support (v :: t) (List.cons_ne_nil v t)
    simp only [jvPath, SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_cons, ih]; rfl

private lemma jvPath_getVert_even : ∀ (P : List V) (hP : P ≠ []) {k : ℕ} (hk : k < P.length),
    (jvPath P hP).getVert (2 * k) = .inl P[k]
  | [_], _, k, hk => by
    simp at hk
    obtain rfl : k = 0 := by omega
    rfl
  | _ :: _ :: _, _, 0, _ => rfl
  | _ :: v :: t, _, k' + 1, hk => by
    simp only [jvPath, SimpleGraph.Walk.getVert_copy, Nat.mul_succ,
      SimpleGraph.Walk.getVert_cons_succ]
    exact jvPath_getVert_even (v :: t) (List.cons_ne_nil v t) (by simpa using hk)

private lemma jvPath_getVert_odd : ∀ (P : List V) (hP : P ≠ []) {k : ℕ} (hk : k < P.length),
    (jvPath P hP).getVert (2 * k + 1) = .inr P[k]
  | [_], _, k, hk => by
    simp at hk
    obtain rfl : k = 0 := by omega
    rfl
  | _ :: _ :: _, _, 0, _ => rfl
  | _ :: v :: t, _, k' + 1, hk => by
    simp only [jvPath, SimpleGraph.Walk.getVert_copy, Nat.mul_succ,
      SimpleGraph.Walk.getVert_cons_succ]
    exact jvPath_getVert_odd (v :: t) (List.cons_ne_nil v t) (by simpa using hk)

/-- Jonker–Volgenant alternating closed walk on `(⊤ : SimpleGraph (V ⊕ V))` induced by a directed
cycle `C`. -/
def jvCycle {C : List V} (hC : (⊤ : Digraph V).IsDirectedCycle C) :
    (⊤ : SimpleGraph (V ⊕ V)).Walk (.inl (C.head hC.ne_nil)) (.inl (C.head hC.ne_nil)) :=
  (jvPath C hC.ne_nil).concat ((SimpleGraph.top_adj _ _).mpr Sum.inr_ne_inl)

/-- Definitional characterization of `jvCycle`. -/
theorem jvCycle_def {C : List V} (hC : (⊤ : Digraph V).IsDirectedCycle C) :
    jvCycle hC = (jvPath C hC.ne_nil).concat ((SimpleGraph.top_adj _ _).mpr Sum.inr_ne_inl) := by
  rfl

/-- Length of `jvCycle hC`. -/
@[simp] theorem jvCycle_length {C : List V} (hC : (⊤ : Digraph V).IsDirectedCycle C) :
    (jvCycle hC).length = 2 * C.length := by
  have hpos := List.length_pos_of_ne_nil hC.ne_nil
  simp only [jvCycle, SimpleGraph.Walk.length_concat, jvPath_length]; omega

/-- Support of `jvCycle hC`. -/
theorem jvCycle_support {C : List V} (hC : (⊤ : Digraph V).IsDirectedCycle C) :
    (jvCycle hC).support =
      C.flatMap (fun x : V ↦ [Sum.inl x, Sum.inr x]) ++ [.inl (C.head hC.ne_nil)] := by
  simp [jvCycle, SimpleGraph.Walk.support_concat, jvPath_support]

private lemma nodup_flatMap_inl_inr {L : List V} (h : L.Nodup) :
    (L.flatMap (fun x : V ↦ [Sum.inl x, Sum.inr x])).Nodup :=
  List.nodup_flatMap.mpr ⟨fun _ _ ↦ by simp, h.imp fun hne z hz₁ hz₂ ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz₁ hz₂
    rcases hz₁ with rfl | rfl <;> rcases hz₂ with h' | h' <;> simp_all⟩

/-- `jvCycle hC` is a simple cycle in `(⊤ : SimpleGraph (V ⊕ V))` when `2 ≤ C.length`. -/
theorem jvCycle_isCycle {C : List V} (hC : (⊤ : Digraph V).IsDirectedCycle C)
    (hlen : 2 ≤ C.length) : (jvCycle hC).IsCycle := by
  rw [SimpleGraph.Walk.isCycle_iff_isPath_dropLast_and_le_length]
  refine ⟨?_, by rw [jvCycle_length]; omega⟩
  rw [SimpleGraph.Walk.isPath_def,
    SimpleGraph.Walk.support_dropLast (p := jvCycle hC)
      (SimpleGraph.Walk.not_nil_iff_lt_length.mpr (by rw [jvCycle_length]; omega)),
    jvCycle_support hC]
  simpa [List.dropLast_concat] using nodup_flatMap_inl_inr hC.nodup

/-- `jvCycle hC` is a Hamiltonian cycle when `2 ≤ C.length` and `C.length = Fintype.card V`. -/
theorem jvCycle_isHamiltonianCycle [Fintype V] [DecidableEq V] {C : List V}
    (hC : (⊤ : Digraph V).IsDirectedCycle C) (hlen : 2 ≤ C.length)
    (hcard : C.length = Fintype.card V) : (jvCycle hC).IsHamiltonianCycle := by
  rw [SimpleGraph.Walk.isHamiltonianCycle_iff_isCycle_and_length_eq]
  exact ⟨jvCycle_isCycle hC hlen, by rw [jvCycle_length, hcard, Fintype.card_sum, two_mul]⟩

private lemma simpleWalkWeight_jvPath (c : V → V → W) (M K : W) :
    ∀ (P : List V) (hP : P ≠ []), P.Nodup →
      simpleWalkWeight (jvWeight c M K) (jvPath P hP) =
        (P.length - 1) • M + directedPathWeight c P
  | [u], _, _ => by
    classical
    change jvWeight c M K (.inl u) (.inr u) + 0 = (1 - 1) • M + 0
    simp
  | u :: v :: t, _, hnd => by
    classical
    have huv : u ≠ v := fun h ↦ (List.nodup_cons.mp hnd).1 (h ▸ List.mem_cons_self)
    have ih := simpleWalkWeight_jvPath c M K (v :: t) (List.cons_ne_nil v t) hnd.of_cons
    simp only [jvPath, simpleWalkWeight_copy, simpleWalkWeight_cons, ih, jvWeight_inl_inr,
      jvWeight_inr_inl, ite_true, zero_add, directedPathWeight_cons_cons, List.length_cons,
      Nat.add_sub_cancel]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h huv, succ_nsmul']
    abel

/-- Exact weight of `jvCycle hC` (`2 ≤ C.length`) under `jvWeight c M K`. -/
theorem simpleWalkWeight_jvCycle (c : V → V → W) (M K : W) {C : List V}
    (hC : (⊤ : Digraph V).IsDirectedCycle C) (hlen : 2 ≤ C.length) :
    simpleWalkWeight (jvWeight c M K) (jvCycle hC) =
      C.length • M + directedCycleWeight c C := by
  match C, hC, hlen with
  | u :: v :: t, hC, hlen =>
    classical
    have hne := getLast_ne_head_of_nodup hC.nodup hlen
    simp only [jvCycle, SimpleGraph.Walk.concat_eq_append, simpleWalkWeight_append,
      simpleWalkWeight_cons, simpleWalkWeight_nil, add_zero]
    rw [simpleWalkWeight_jvPath c M K (u :: v :: t) hC.ne_nil hC.nodup]
    simp only [List.head_cons, jvWeight_inr_inl, directedCycleWeight_cons]
    split_ifs with h
    · exact absurd h hne
    · simp only [List.length_cons, Nat.add_sub_cancel, succ_nsmul]
      ac_rfl
end SimpleWalkWeight

/-! ### Section 3b: Jonker–Volgenant Dart Counting and Cycle Structure -/

section JonkerVolgenantStructure
variable {V : Type*}

/-- Number of left-to-left (`Sum.inl` to `Sum.inl`) darts in a walk on `V ⊕ V`. -/
def jvLLCount {a b : V ⊕ V} (p : (⊤ : SimpleGraph (V ⊕ V)).Walk a b) : ℕ :=
  p.darts.countP (fun d ↦ d.fst.isLeft && d.snd.isLeft)

/-- Number of right-to-right (`Sum.inr` to `Sum.inr`) darts in a walk on `V ⊕ V`. -/
def jvRRCount {a b : V ⊕ V} (p : (⊤ : SimpleGraph (V ⊕ V)).Walk a b) : ℕ :=
  p.darts.countP (fun d ↦ d.fst.isRight && d.snd.isRight)

/-- Number of left-to-right (`Sum.inl` to `Sum.inr`) darts in a walk on `V ⊕ V`. -/
def jvLRCount {a b : V ⊕ V} (p : (⊤ : SimpleGraph (V ⊕ V)).Walk a b) : ℕ :=
  p.darts.countP (fun d ↦ d.fst.isLeft && d.snd.isRight)

/-- Number of right-to-left (`Sum.inr` to `Sum.inl`) darts in a walk on `V ⊕ V`. -/
def jvRLCount {a b : V ⊕ V} (p : (⊤ : SimpleGraph (V ⊕ V)).Walk a b) : ℕ :=
  p.darts.countP (fun d ↦ d.fst.isRight && d.snd.isLeft)

/-- Number of matching darts (`{Sum.inl i, Sum.inr i}`) in a walk on `V ⊕ V`. -/
def jvMatchCount [DecidableEq V] {a b : V ⊕ V} (p : (⊤ : SimpleGraph (V ⊕ V)).Walk a b) : ℕ :=
  p.darts.countP (fun d ↦ decide (d.snd = Sum.swap d.fst))

/-- Number of non-matching cross darts (`Sum.inl i` to `Sum.inr j` or vice versa, `i ≠ j`). -/
def jvCrossNonMatchCount [DecidableEq V] {a b : V ⊕ V}
    (p : (⊤ : SimpleGraph (V ⊕ V)).Walk a b) : ℕ :=
  p.darts.countP (fun d ↦ (d.fst.isLeft != d.snd.isLeft) && decide (d.snd ≠ Sum.swap d.fst))

/-- Definitional unfolding of `jvLLCount`. -/
theorem jvLLCount_def {a b : V ⊕ V} (p : (⊤ : SimpleGraph (V ⊕ V)).Walk a b) :
    jvLLCount p = p.darts.countP (fun d ↦ d.fst.isLeft && d.snd.isLeft) := by rfl

/-- Definitional unfolding of `jvRRCount`. -/
theorem jvRRCount_def {a b : V ⊕ V} (p : (⊤ : SimpleGraph (V ⊕ V)).Walk a b) :
    jvRRCount p = p.darts.countP (fun d ↦ d.fst.isRight && d.snd.isRight) := by rfl

/-- Definitional unfolding of `jvLRCount`. -/
theorem jvLRCount_def {a b : V ⊕ V} (p : (⊤ : SimpleGraph (V ⊕ V)).Walk a b) :
    jvLRCount p = p.darts.countP (fun d ↦ d.fst.isLeft && d.snd.isRight) := by rfl

/-- Definitional unfolding of `jvRLCount`. -/
theorem jvRLCount_def {a b : V ⊕ V} (p : (⊤ : SimpleGraph (V ⊕ V)).Walk a b) :
    jvRLCount p = p.darts.countP (fun d ↦ d.fst.isRight && d.snd.isLeft) := by rfl

/-- Definitional unfolding of `jvMatchCount`. -/
theorem jvMatchCount_def [DecidableEq V] {a b : V ⊕ V}
    (p : (⊤ : SimpleGraph (V ⊕ V)).Walk a b) :
    jvMatchCount p = p.darts.countP (fun d ↦ decide (d.snd = Sum.swap d.fst)) := by rfl

/-- Definitional unfolding of `jvCrossNonMatchCount`. -/
theorem jvCrossNonMatchCount_def [DecidableEq V] {a b : V ⊕ V}
    (p : (⊤ : SimpleGraph (V ⊕ V)).Walk a b) :
    jvCrossNonMatchCount p =
      p.darts.countP (fun d ↦ (d.fst.isLeft != d.snd.isLeft) && decide (d.snd ≠ Sum.swap d.fst)) :=
  by rfl

private lemma countP_add_countP_eq {α : Type*} (l : List α) (p q r : α → Bool)
    (h : ∀ x, (if p x then 1 else 0) + (if q x then 1 else 0) = if r x then 1 else 0) :
    l.countP p + l.countP q = l.countP r := by
  induction l with | nil => rfl | cons x _ ih => simp only [List.countP_cons]; have := h x; omega

private lemma darts_map_fst {α : Type*} {G : SimpleGraph α} {u v : α} (p : G.Walk u v) :
    (p.darts.map fun d ↦ d.fst) = p.support.dropLast := by
  induction p with
  | nil => rfl
  | cons _ q ih =>
    simp only [SimpleGraph.Walk.darts_cons, List.map_cons, SimpleGraph.Walk.support_cons, ih]
    rw [List.dropLast_cons_of_ne_nil q.support_ne_nil]

private lemma darts_map_snd {α : Type*} {G : SimpleGraph α} {u v : α} (p : G.Walk u v) :
    (p.darts.map fun d ↦ d.snd) = p.support.tail := by
  induction p with
  | nil => rfl
  | cons _ q ih =>
    simp only [SimpleGraph.Walk.darts_cons, List.map_cons, SimpleGraph.Walk.support_cons, ih,
      List.tail_cons]; cases q <;> rfl

private lemma lr_rl_balance {a b : V ⊕ V} (p : (⊤ : SimpleGraph (V ⊕ V)).Walk a b) :
    (jvLRCount p : ℤ) - (jvRLCount p : ℤ) =
      (if a.isLeft then 1 else 0) - (if b.isLeft then 1 else 0) := by
  induction p with
  | nil => simp [jvLRCount, jvRLCount]
  | @cons u v w _ q ih =>
    simp only [jvLRCount, jvRLCount, SimpleGraph.Walk.darts_cons, List.countP_cons] at ih ⊢
    cases u <;> cases v <;> simp_all <;> omega

/-- Every closed walk on `V ⊕ V` has equally many left-to-right and right-to-left darts. -/
theorem jvLRCount_eq_jvRLCount {a : V ⊕ V} (p : (⊤ : SimpleGraph (V ⊕ V)).Walk a a) :
    jvLRCount p = jvRLCount p := by have := lr_rl_balance p; omega

private lemma countP_fst_isLeft_eq_card [Fintype V] [DecidableEq V] {a : V ⊕ V}
    {p : (⊤ : SimpleGraph (V ⊕ V)).Walk a a} (hp : p.IsHamiltonianCycle) :
    p.darts.countP (fun d ↦ d.fst.isLeft) = Fintype.card V := by
  have hnd : (p.darts.map fun d ↦ d.fst).Nodup :=
    darts_map_fst p ▸ hp.isCycle.nodup_dropLast_support
  have huniv : (p.darts.map fun d ↦ d.fst).toFinset = Finset.univ :=
    Finset.eq_univ_of_card _ (by
      rw [List.toFinset_card_of_nodup hnd, List.length_map, SimpleGraph.Walk.length_darts,
        hp.length_eq])
  have hfilt : ((p.darts.map fun d ↦ d.fst).filter Sum.isLeft).toFinset =
      Finset.univ.image Sum.inl := by
    ext x
    simp only [List.mem_toFinset, List.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    cases x with
    | inl i =>
      exact ⟨fun _ ↦ ⟨i, rfl⟩, fun _ ↦
        ⟨List.mem_toFinset.mp (huniv ▸ Finset.mem_univ (Sum.inl i : V ⊕ V)), rfl⟩⟩
    | inr _ => simp
  calc p.darts.countP (fun d ↦ d.fst.isLeft)
      = (p.darts.map fun d ↦ d.fst).countP Sum.isLeft := by rw [List.countP_map]; rfl
    _ = ((p.darts.map fun d ↦ d.fst).filter Sum.isLeft).toFinset.card := by
        rw [List.countP_eq_length_filter, List.toFinset_card_of_nodup (hnd.filter _)]
    _ = Fintype.card V := by
        rw [hfilt, Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ]

/-- Outgoing darts from `Sum.inl` partition into `LL` and `LR`, totaling `Fintype.card V`. -/
theorem jvLLCount_add_jvLRCount [Fintype V] [DecidableEq V] {a : V ⊕ V}
    {p : (⊤ : SimpleGraph (V ⊕ V)).Walk a a} (hp : p.IsHamiltonianCycle) :
    jvLLCount p + jvLRCount p = Fintype.card V := by
  rw [jvLLCount_def, jvLRCount_def, ← countP_fst_isLeft_eq_card hp]
  exact countP_add_countP_eq p.darts _ _ _ fun d ↦ by cases d.fst <;> cases d.snd <;> rfl

/-- Outgoing darts from `Sum.inr` partition into `RR` and `RL`, totaling `Fintype.card V`. -/
theorem jvRRCount_add_jvRLCount [Fintype V] [DecidableEq V] {a : V ⊕ V}
    {p : (⊤ : SimpleGraph (V ⊕ V)).Walk a a} (hp : p.IsHamiltonianCycle) :
    jvRRCount p + jvRLCount p = Fintype.card V := by
  have htot : p.darts.countP (fun d ↦ d.fst.isLeft) + p.darts.countP (fun d ↦ d.fst.isRight) =
      2 * Fintype.card V := by
    rw [countP_add_countP_eq p.darts _ _ (fun _ ↦ true) (fun d ↦ by cases d.fst <;> rfl),
      List.countP_true, SimpleGraph.Walk.length_darts, hp.length_eq, Fintype.card_sum, two_mul]
  rw [jvRRCount_def, jvRLCount_def, countP_add_countP_eq p.darts _ _ (fun d ↦ d.fst.isRight)
    (fun d ↦ by cases d.fst <;> cases d.snd <;> rfl)]
  have := countP_fst_isLeft_eq_card hp; omega

/-- Every Hamiltonian cycle on `V ⊕ V` has equally many `LL` and `RR` darts. -/
theorem jvLLCount_eq_jvRRCount [DecidableEq V] {a : V ⊕ V}
    {p : (⊤ : SimpleGraph (V ⊕ V)).Walk a a} (hp : p.IsHamiltonianCycle) :
    jvLLCount p = jvRRCount p := by
  have : Finite (V ⊕ V) := hp.finite
  have : Finite V := Finite.of_injective (Sum.inl : V → V ⊕ V) Sum.inl_injective
  cases nonempty_fintype V
  have h1 := jvLLCount_add_jvLRCount hp; have h2 := jvRRCount_add_jvRLCount hp
  have h3 := jvLRCount_eq_jvRLCount p; omega

/-- Cross darts partition into matching darts and non-matching cross darts. -/
theorem jvMatchCount_add_jvCrossNonMatchCount [DecidableEq V] {a b : V ⊕ V}
    (p : (⊤ : SimpleGraph (V ⊕ V)).Walk a b) :
    jvMatchCount p + jvCrossNonMatchCount p = jvLRCount p + jvRLCount p := by
  rw [jvMatchCount_def, jvCrossNonMatchCount_def, jvLRCount_def, jvRLCount_def,
    countP_add_countP_eq p.darts _ _ (fun d ↦ d.fst.isLeft != d.snd.isLeft) (fun d ↦ by
      rcases d with ⟨⟨x | x, y | y⟩, _⟩ <;> simp <;> by_cases h : y = x <;> simp [h]),
    countP_add_countP_eq p.darts _ _ (fun d ↦ d.fst.isLeft != d.snd.isLeft) (fun d ↦ by
      cases d.fst <;> cases d.snd <;> rfl)]

/-- Fundamental Jonker–Volgenant dart-counting identity `2 * a_LL + t + s = 2 * |V|`. -/
theorem two_mul_jvLLCount_add_jvMatchCount_add_jvCrossNonMatchCount [Fintype V] [DecidableEq V]
    {a : V ⊕ V} {p : (⊤ : SimpleGraph (V ⊕ V)).Walk a a} (hp : p.IsHamiltonianCycle) :
    2 * jvLLCount p + jvMatchCount p + jvCrossNonMatchCount p = 2 * Fintype.card V := by
  have h1 := jvLLCount_add_jvLRCount hp; have h2 := jvLRCount_eq_jvRLCount p
  have h3 := jvMatchCount_add_jvCrossNonMatchCount p; omega

private def projSum (x : V ⊕ V) : V := Sum.elim id id x

private lemma nodup_map_inj {α β : Type*} {l : List α} {f : α → β} (h : (l.map f).Nodup)
    {x y : α} (hx : x ∈ l) (hy : y ∈ l) (hxy : f x = f y) : x = y :=
  ((List.nodup_map_iff_inj_on (h.of_map f)).mp h) x hx y hy hxy

private lemma matchDarts_nodup_proj [DecidableEq V] {a : V ⊕ V}
    {p : (⊤ : SimpleGraph (V ⊕ V)).Walk a a} (hp : p.IsHamiltonianCycle) :
    ((p.darts.filter (fun d ↦ decide (d.snd = Sum.swap d.fst))).map
      (fun d ↦ projSum d.fst)).Nodup := by
  have hed : p.edges.Nodup := hp.isCycle.isTrail.edges_nodup
  have hed_filt : ((p.darts.filter (fun d ↦ decide (d.snd = Sum.swap d.fst))).map
      SimpleGraph.Dart.edge).Nodup := hed.sublist (List.filter_sublist.map _)
  refine (List.nodup_map_iff_inj_on (hed_filt.of_map _)).mpr fun d₁ hd₁ d₂ hd₂ hproj ↦ ?_
  rw [List.mem_filter, decide_eq_true_eq] at hd₁ hd₂
  refine nodup_map_inj hed hd₁.1 hd₂.1 ?_
  rcases hx₁ : d₁.fst with i₁ | i₁ <;> rcases hx₂ : d₂.fst with i₂ | i₂ <;>
    simp only [projSum, hx₁, hx₂, Sum.elim_inl, Sum.elim_inr, id_eq] at hproj <;> subst hproj <;>
    simp [SimpleGraph.Dart.edge, Sym2.eq_swap, hx₁, hx₂, hd₁.2, hd₂.2]

/-- At most `Fintype.card V` matching darts appear in any Hamiltonian cycle of `V ⊕ V`. -/
theorem jvMatchCount_le_card [Fintype V] [DecidableEq V] {a : V ⊕ V}
    {p : (⊤ : SimpleGraph (V ⊕ V)).Walk a a} (hp : p.IsHamiltonianCycle) :
    jvMatchCount p ≤ Fintype.card V := by
  have hnd := matchDarts_nodup_proj hp
  rw [jvMatchCount_def, List.countP_eq_length_filter,
    ← List.length_map (fun d ↦ projSum d.fst), ← List.toFinset_card_of_nodup hnd]
  exact Finset.card_le_univ _

/-- Bundled Jonker–Volgenant dart-count structure theorem for any Hamiltonian cycle on `V ⊕ V`. -/
theorem jv_hamiltonianCycle_structure [Fintype V] [DecidableEq V] {a : V ⊕ V}
    {p : (⊤ : SimpleGraph (V ⊕ V)).Walk a a} (hp : p.IsHamiltonianCycle) :
    jvMatchCount p ≤ Fintype.card V ∧ jvLLCount p = jvRRCount p ∧
      jvLRCount p = jvRLCount p ∧
      2 * jvLLCount p + jvMatchCount p + jvCrossNonMatchCount p = 2 * Fintype.card V :=
  ⟨jvMatchCount_le_card hp, jvLLCount_eq_jvRRCount hp, jvLRCount_eq_jvRLCount p,
    two_mul_jvLLCount_add_jvMatchCount_add_jvCrossNonMatchCount hp⟩

private lemma darts_getElem_endpoints {α : Type*} {G : SimpleGraph α} {u v : α}
    (p : G.Walk u v) {i : ℕ} (hi : i < p.length) :
    (p.darts[i]'(by simpa using hi)).fst = p.getVert i ∧
      (p.darts[i]'(by simpa using hi)).snd = p.getVert (i + 1) := by
  induction p generalizing i with
  | nil => simp at hi
  | cons _ q ih => cases i with | zero => simp | succ i' => simpa using ih (by simpa using hi)

private lemma jvPath_matching_dir :
    ∀ (P : List V) (hP : P ≠ []), P.Nodup →
      ∀ d ∈ (jvPath P hP).darts, d.snd = Sum.swap d.fst → d.fst.isLeft ∧ d.snd.isRight
  | [u], _, _, d, hd, _ => by
    obtain rfl : d = ⟨(.inl u, .inr u), (SimpleGraph.top_adj _ _).mpr Sum.inl_ne_inr⟩ :=
      List.mem_singleton.mp hd
    exact ⟨rfl, rfl⟩
  | u :: v :: t, _, hnd, d, hd, hswap => by
    have huv : u ≠ v := fun h ↦ (List.nodup_cons.mp hnd).1 (h ▸ List.mem_cons_self)
    simp only [jvPath, SimpleGraph.Walk.darts_copy, SimpleGraph.Walk.darts_cons,
      List.mem_cons] at hd
    rcases hd with rfl | rfl | hd'
    · simp
    · simp [huv.symm] at hswap
    · exact jvPath_matching_dir (v :: t) (List.cons_ne_nil v t) hnd.of_cons d hd' hswap

private lemma jv_aligned_extract [Fintype V] [DecidableEq V] {W : Type*} [AddCommMonoid W]
    (c : V → V → W) (M K : W) (hcard : 2 ≤ Fintype.card V) {v₀ : V}
    {p' : (⊤ : SimpleGraph (V ⊕ V)).Walk (.inl v₀) (.inl v₀)}
    (hp' : p'.IsHamiltonianCycle) (hLL' : jvLLCount p' = 0) (ht' : jvMatchCount p' = Fintype.card V)
    (d₁ : (⊤ : SimpleGraph (V ⊕ V)).Dart) (hd₁_mem : d₁ ∈ p'.darts)
    (hd₁_fst : d₁.fst = .inl v₀) (hd₁_snd : d₁.snd = .inr v₀) :
    (∀ d ∈ p'.darts, d.snd = Sum.swap d.fst → d.fst.isLeft ∧ d.snd.isRight) ∧
      ∃ C : List V, (⊤ : Digraph V).loopless.IsDirectedCycle C ∧ C.length = Fintype.card V ∧
        simpleWalkWeight (jvWeight c M K) p' = Fintype.card V • M + directedCycleWeight c C := by
  set N := Fintype.card V
  have hlen_p' : p'.length = 2 * N := by rw [hp'.length_eq, Fintype.card_sum, two_mul]
  have hp_drop : p'.dropLast.length = 2 * N - 1 := by rw [SimpleGraph.Walk.length_dropLast, hlen_p']
  have hnd_fst : (p'.darts.map fun d ↦ d.fst).Nodup :=
    darts_map_fst p' ▸ hp'.isCycle.nodup_dropLast_support
  have hnd_snd : (p'.darts.map fun d ↦ d.snd).Nodup :=
    darts_map_snd p' ▸ hp'.isCycle.support_nodup
  have hRR' : jvRRCount p' = 0 := (jvLLCount_eq_jvRRCount hp').symm.trans hLL'
  have hnoRR : ∀ d ∈ p'.darts, ¬ (d.fst.isRight && d.snd.isRight) := fun d hd hb ↦ by
    have : 0 < jvRRCount p' := by rw [jvRRCount_def, List.countP_pos_iff]; exact ⟨d, hd, hb⟩
    omega
  have hexists_match : ∀ y : V, ∃ d ∈ p'.darts, d.snd = Sum.swap d.fst ∧ projSum d.fst = y := by
    intro y
    set L := (p'.darts.filter (fun d ↦ decide (d.snd = Sum.swap d.fst))).map (fun d ↦ projSum d.fst)
    have hcard_L : L.toFinset.card = N := by
      rw [List.toFinset_card_of_nodup (matchDarts_nodup_proj hp'), List.length_map,
        ← List.countP_eq_length_filter, ← jvMatchCount_def]; exact ht'
    have hyL : y ∈ L := by
      rw [← List.mem_toFinset, Finset.eq_univ_of_card L.toFinset hcard_L]; exact Finset.mem_univ y
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hyL
    rw [List.mem_filter, decide_eq_true_eq] at hd; exact ⟨d, hd.1, hd.2, rfl⟩
  have hstep : ∀ k < N, ∃ x : V,
      p'.getVert (2 * k) = .inl x ∧ p'.getVert (2 * k + 1) = .inr x := by
    intro k; induction k with
    | zero =>
      intro hk0
      have hd0 : p'.darts[0]'(by rw [SimpleGraph.Walk.length_darts]; omega) = d₁ :=
        nodup_map_inj hnd_fst (List.getElem_mem _) hd₁_mem
          (by rw [(darts_getElem_endpoints p' (by omega)).1, SimpleGraph.Walk.getVert_zero,
            hd₁_fst])
      exact ⟨v₀, SimpleGraph.Walk.getVert_zero p',
        by rw [← (darts_getElem_endpoints p' (by omega)).2, hd0, hd₁_snd]⟩
    | succ k' ih =>
      intro hk'; have hkN : k' + 1 < N := hk'
      obtain ⟨x, hx0, hx1⟩ := ih (Nat.lt_of_succ_lt hkN)
      have h2k1 : 2 * k' + 1 < p'.length := by omega
      let d_odd := p'.darts[2 * k' + 1]'(by simpa using h2k1)
      have hd1_fst : d_odd.fst = .inr x := by rw [(darts_getElem_endpoints p' h2k1).1, hx1]
      have hd1_left : d_odd.snd.isLeft = true := by
        have hnr := hnoRR d_odd (List.getElem_mem _)
        cases hs : d_odd.snd with | inl _ => rfl | inr _ => simp [hd1_fst, hs] at hnr
      obtain ⟨y, hy⟩ := Sum.isLeft_iff.mp hd1_left
      have hyx : y ≠ x := by
        intro hEq; subst hEq
        have hv : p'.getVert (2 * k') = p'.getVert (2 * k' + 2) := by
          rw [hx0, ← (darts_getElem_endpoints p' h2k1).2, hy]
        rw [← SimpleGraph.Walk.getVert_dropLast (by omega : 2 * k' < p'.length),
          ← SimpleGraph.Walk.getVert_dropLast (by omega : 2 * k' + 2 < p'.length)] at hv
        have := hp'.isCycle.isPath_dropLast.getVert_injOn
          (by rw [Set.mem_Iic, hp_drop]; omega)
          (by rw [Set.mem_Iic, hp_drop]; omega) hv
        omega
      obtain ⟨dy, hdy_mem, hdy_swap, hdy_proj⟩ := hexists_match y
      have hdy_fst : dy.fst = .inl y := by
        cases hfst : dy.fst with
        | inl _ => simp only [projSum, hfst, Sum.elim_inl, id_eq] at hdy_proj; rw [hdy_proj]
        | inr y' =>
          have hy' : y' = y := by simpa [projSum, hfst] using hdy_proj
          have hdy_snd : dy.snd = .inl y := by rw [hdy_swap, hfst, hy']; rfl
          have hd_eq : dy = d_odd :=
            nodup_map_inj hnd_snd hdy_mem (List.getElem_mem _) (by rw [hdy_snd, hy])
          have : dy.fst = .inr x := hd_eq ▸ hd1_fst
          rw [hfst, hy'] at this; exact absurd (Sum.inr.inj this) hyx
      have h2k2 : 2 * (k' + 1) < p'.length := by omega
      have hd2_eq : p'.darts[2 * (k' + 1)]'(by simpa using h2k2) = dy :=
        nodup_map_inj hnd_fst (List.getElem_mem _) hdy_mem (by
          rw [(darts_getElem_endpoints p' h2k2).1, show 2 * (k' + 1) = 2 * k' + 2 by omega,
            ← (darts_getElem_endpoints p' h2k1).2, hy, hdy_fst])
      refine ⟨y, by rw [show 2 * (k' + 1) = 2 * k' + 2 by omega,
        ← (darts_getElem_endpoints p' h2k1).2, hy],
        by rw [← (darts_getElem_endpoints p' h2k2).2, hd2_eq, hdy_swap, hdy_fst]; rfl⟩
  let C : List V := (List.range N).map fun k ↦ projSum (p'.getVert (2 * k))
  have hClen : C.length = N := by simp [C]
  have hCget : ∀ (k : ℕ) (hk : k < N),
      p'.getVert (2 * k) = .inl (C[k]'(by simpa [C] using hk)) ∧
      p'.getVert (2 * k + 1) = .inr (C[k]'(by simpa [C] using hk)) := by
    intro k hk; obtain ⟨x, hx0, hx1⟩ := hstep k hk
    have hCx : C[k]'(by simpa [C] using hk) = x := by simp [C, hx0, projSum]
    rw [hCx]; exact ⟨hx0, hx1⟩
  have hCnd : C.Nodup := by
    refine (List.nodup_map_iff_inj_on List.nodup_range).mpr fun k₁ hk₁ k₂ hk₂ hEq ↦ ?_
    rw [List.mem_range] at hk₁ hk₂
    have hk₁N : k₁ < N := hk₁; have hk₂N : k₂ < N := hk₂
    have h12 : C[k₁]'(by simpa [C] using hk₁N) = C[k₂]'(by simpa [C] using hk₂N) := by
      simpa [C] using hEq
    have hv : p'.getVert (2 * k₁) = p'.getVert (2 * k₂) := by
      rw [(hCget k₁ hk₁N).1, (hCget k₂ hk₂N).1, h12]
    rw [← SimpleGraph.Walk.getVert_dropLast (by omega : 2 * k₁ < p'.length),
      ← SimpleGraph.Walk.getVert_dropLast (by omega : 2 * k₂ < p'.length)] at hv
    have := hp'.isCycle.isPath_dropLast.getVert_injOn
      (by rw [Set.mem_Iic, hp_drop]; omega)
      (by rw [Set.mem_Iic, hp_drop]; omega) hv
    omega
  have hCtop : (⊤ : Digraph V).IsDirectedCycle C :=
    ⟨List.ne_nil_of_length_pos (by omega), hCnd, List.isChain_iff_getElem.mpr fun _ _ ↦ trivial,
      trivial⟩
  have hhead : C.head hCtop.ne_nil = v₀ := by
    rw [List.head_eq_getElem_zero]
    exact Sum.inl.inj ((hCget 0 (by omega)).1.symm.trans (SimpleGraph.Walk.getVert_zero p'))
  let w₀ := jvCycle hCtop
  have hlen_w₀ : w₀.length = 2 * N := by rw [jvCycle_length, hClen]
  have hp'_eq : p' = w₀.copy (congrArg Sum.inl hhead) (congrArg Sum.inl hhead) := by
    refine SimpleGraph.Walk.ext_getVert_le_length (by simp [hlen_w₀, hlen_p']) fun i hi ↦ ?_
    rw [SimpleGraph.Walk.getVert_copy]
    by_cases hi_end : i = p'.length
    · subst hi_end
      rw [SimpleGraph.Walk.getVert_length, hlen_p', ← hlen_w₀, SimpleGraph.Walk.getVert_length,
        hhead]
    · have hw₀_concat : w₀.getVert i = (jvPath C hCtop.ne_nil).getVert i := by
        simp only [w₀, jvCycle, SimpleGraph.Walk.concat_eq_append, SimpleGraph.Walk.getVert_append']
        rw [ite_eq_left_iff.mpr fun h ↦ absurd (by rw [jvPath_length, hClen]; omega) h]
      rw [hw₀_concat]
      rcases Nat.even_or_odd i with ⟨k, hk⟩ | ⟨k, hk⟩
      · have hk2 : i = 2 * k := by omega
        subst hk2; rw [(hCget k (by omega)).1, jvPath_getVert_even C hCtop.ne_nil (by omega)]
      · subst hk; rw [(hCget k (by omega)).2, jvPath_getVert_odd C hCtop.ne_nil (by omega)]
  have hdir : ∀ d ∈ p'.darts, d.snd = Sum.swap d.fst → d.fst.isLeft ∧ d.snd.isRight := by
    intro d hd hswap; rw [hp'_eq, SimpleGraph.Walk.darts_copy] at hd
    simp only [w₀, jvCycle, SimpleGraph.Walk.concat_eq_append, SimpleGraph.Walk.darts_append,
      SimpleGraph.Walk.darts_cons, SimpleGraph.Walk.darts_nil, List.mem_append,
      List.mem_singleton] at hd
    rcases hd with hd | rfl
    · exact jvPath_matching_dir C hCtop.ne_nil hCtop.nodup d hd hswap
    · have hEq : C.head (List.ne_nil_of_length_pos (by omega)) =
          C.getLast (List.ne_nil_of_length_pos (by omega)) := by simpa using hswap
      exact absurd hEq.symm (getLast_ne_head_of_nodup hCtop.nodup (hClen ▸ hcard))
  refine ⟨hdir, C, (isDirectedCycle_top_loopless_iff (hClen ▸ hcard)).mpr hCtop, hClen, ?_⟩
  rw [hp'_eq, simpleWalkWeight_copy, simpleWalkWeight_jvCycle c M K hCtop (hClen ▸ hcard), hClen]

/-- When `jvLLCount p = 0` and `jvMatchCount p = Fintype.card V` (`2 ≤ Fintype.card V`), all
matching darts of `p` are oriented consistently (`inl → inr` or `inr → inl`), and `p` realizes a
directed Hamiltonian cycle `C` in `(⊤ : Digraph V).loopless` of exact weight
`Fintype.card V • M + directedCycleWeight c C`. -/
theorem jv_matching_orientation_and_cycle_of_matchCount_eq [Fintype V] [DecidableEq V]
    {W : Type*} [AddCommMonoid W] (c : V → V → W) (M K : W)
    (hcard : 2 ≤ Fintype.card V) {a : V ⊕ V} {p : (⊤ : SimpleGraph (V ⊕ V)).Walk a a}
    (hp : p.IsHamiltonianCycle) (hLL : jvLLCount p = 0) (ht : jvMatchCount p = Fintype.card V) :
    ((∀ d ∈ p.darts, d.snd = Sum.swap d.fst → d.fst.isLeft ∧ d.snd.isRight) ∨
      (∀ d ∈ p.darts, d.snd = Sum.swap d.fst → d.fst.isRight ∧ d.snd.isLeft)) ∧
    ∃ C : List V, (⊤ : Digraph V).loopless.IsDirectedCycle C ∧ C.length = Fintype.card V ∧
      simpleWalkWeight (jvWeight c M K) p = Fintype.card V • M + directedCycleWeight c C := by
  have hm : 0 < jvMatchCount p := by omega
  rw [jvMatchCount_def, List.countP_pos_iff] at hm
  obtain ⟨d₀, hd₀_mem, hd₀_swap⟩ := hm; rw [decide_eq_true_eq] at hd₀_swap
  cases hd₀_fst : d₀.fst with
  | inl v₀ =>
    have hv₀ := hp.mem_support (.inl v₀)
    have hperm := (p.rotate_darts (.inl v₀) hv₀).perm
    obtain ⟨hdir, C, hC, hlen, hwt⟩ := jv_aligned_extract c M K hcard (hp.rotate hv₀)
      (by rw [jvLLCount_def, hperm.countP_eq, ← jvLLCount_def, hLL])
      (by rw [jvMatchCount_def, hperm.countP_eq, ← jvMatchCount_def, ht])
      d₀ (hperm.mem_iff.mpr hd₀_mem) hd₀_fst (by rw [hd₀_swap, hd₀_fst]; rfl)
    exact ⟨Or.inl fun d hd ↦ hdir d (hperm.mem_iff.mpr hd), C, hC, hlen,
      by rwa [simpleWalkWeight_rotate] at hwt⟩
  | inr v₀ =>
    have hv₀ := hp.reverse.mem_support (.inl v₀)
    have hperm_rev := (p.reverse.rotate_darts (.inl v₀) hv₀).perm
    have hperm_map : p.reverse.darts ~ p.darts.map SimpleGraph.Dart.symm := by
      rw [SimpleGraph.Walk.darts_reverse]; exact List.reverse_perm _
    have hLL' : jvLLCount (p.reverse.rotate (.inl v₀) hv₀) = 0 := by
      rw [jvLLCount_def, hperm_rev.countP_eq, hperm_map.countP_eq, List.countP_map]
      have hfn : ((fun d : (⊤ : SimpleGraph (V ⊕ V)).Dart ↦ d.fst.isLeft && d.snd.isLeft) ∘
          SimpleGraph.Dart.symm) = fun d ↦ d.fst.isLeft && d.snd.isLeft := by
        ext d; simp [Bool.and_comm]
      rw [hfn, ← jvLLCount_def, hLL]
    have ht' : jvMatchCount (p.reverse.rotate (.inl v₀) hv₀) = Fintype.card V := by
      rw [jvMatchCount_def, hperm_rev.countP_eq, hperm_map.countP_eq, List.countP_map]
      have hfn : ((fun d : (⊤ : SimpleGraph (V ⊕ V)).Dart ↦ decide (d.snd = Sum.swap d.fst)) ∘
          SimpleGraph.Dart.symm) = fun d ↦ decide (d.snd = Sum.swap d.fst) := by
        ext ⟨⟨x | x, y | y⟩, _⟩ <;> simp [eq_comm]
      rw [hfn, ← jvMatchCount_def, ht]
    obtain ⟨hdir, C, hC, hlen, hwt⟩ := jv_aligned_extract c M K hcard (hp.reverse.rotate hv₀)
      hLL' ht' d₀.symm (hperm_rev.mem_iff.mpr ((SimpleGraph.Walk.mem_darts_reverse
        (d := d₀.symm)).mpr (by simpa [SimpleGraph.Dart.symm_symm] using hd₀_mem)))
      (by simp [hd₀_swap, hd₀_fst]) hd₀_fst
    refine ⟨Or.inr fun d hd hsw ↦ ?_, C, hC, hlen,
      by rwa [simpleWalkWeight_rotate, simpleWalkWeight_reverse _ (jvWeight_symm c M K)] at hwt⟩
    have hds := hperm_rev.mem_iff.mpr
      ((SimpleGraph.Walk.mem_darts_reverse (d := d.symm)).mpr (by simpa using hd))
    have hsw' : d.symm.snd = Sum.swap d.symm.fst := by
      cases hx : d.fst <;> cases hy : d.snd <;> simp_all
    have h := hdir d.symm hds hsw'
    exact ⟨by simpa using h.2, by simpa using h.1⟩

private lemma filter_darts_sum_le {W : Type*} [AddCommMonoid W] [LinearOrder W]
    [IsOrderedAddMonoid W] {α : Type*} {G : SimpleGraph α} {a : α} (p : G.Walk a a)
    (d : α → α → W) (cond : G.Dart → Bool) (k : ℕ) (B : W) (hB0 : 0 ≤ B)
    (hk : k ≤ p.darts.countP cond) (hnonneg : ∀ e ∈ p.darts, 0 ≤ d e.fst e.snd)
    (hle : ∀ e ∈ p.darts, cond e = true → B ≤ d e.fst e.snd) :
    k • B ≤ (p.darts.map fun e ↦ d e.fst e.snd).sum := by
  calc k • B ≤ (p.darts.countP cond) • B := nsmul_le_nsmul_left hB0 hk
    _ = ((p.darts.filter cond).map fun e ↦ d e.fst e.snd).length • B := by
        rw [List.length_map, List.countP_eq_length_filter]
    _ ≤ ((p.darts.filter cond).map fun e ↦ d e.fst e.snd).sum :=
        List.length_nsmul_le_sum _ B fun x hx ↦ by
          obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
          rw [List.mem_filter] at he; exact hle e he.1 he.2
    _ ≤ (p.darts.map fun e ↦ d e.fst e.snd).sum :=
        (List.filter_sublist.map _).sum_le_sum fun x hx ↦ by
          obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx; exact hnonneg e he

/-- Suboptimal lower bound `(Fintype.card V + 1) • M` when `jvLLCount p = 0` and
`jvMatchCount p < Fintype.card V`. -/
theorem jv_weight_ge_of_matchCount_lt [Fintype V] [DecidableEq V] {W : Type*} [AddCommMonoid W]
    [LinearOrder W] [IsOrderedAddMonoid W] {c : V → V → W} {M K : W}
    (hc : ∀ i j, i ≠ j → 0 ≤ c i j) (hM : 0 ≤ M) {a : V ⊕ V}
    {p : (⊤ : SimpleGraph (V ⊕ V)).Walk a a} (hp : p.IsHamiltonianCycle)
    (hLL : jvLLCount p = 0) (ht : jvMatchCount p < Fintype.card V) :
    (Fintype.card V + 1) • M ≤ simpleWalkWeight (jvWeight c M K) p := by
  classical
  have hstruct := two_mul_jvLLCount_add_jvMatchCount_add_jvCrossNonMatchCount hp
  have hRR : jvRRCount p = 0 := (jvLLCount_eq_jvRRCount hp).symm.trans hLL
  rw [simpleWalkWeight_def]
  refine filter_darts_sum_le p (jvWeight c M K)
    (fun d ↦ (d.fst.isLeft != d.snd.isLeft) && decide (d.snd ≠ Sum.swap d.fst))
    (Fintype.card V + 1) M hM (by rw [← jvCrossNonMatchCount_def]; omega) ?_ ?_
  · intro e he
    have hnoLL : ¬ (e.fst.isLeft && e.snd.isLeft) := fun hb ↦ by
      have : 0 < jvLLCount p := by rw [jvLLCount_def, List.countP_pos_iff]; exact ⟨e, he, hb⟩
      omega
    have hnoRR : ¬ (e.fst.isRight && e.snd.isRight) := fun hb ↦ by
      have : 0 < jvRRCount p := by rw [jvRRCount_def, List.countP_pos_iff]; exact ⟨e, he, hb⟩
      omega
    cases hx : e.fst <;> cases hy : e.snd <;>
      simp only [hx, hy, Sum.isLeft_inl, Sum.isLeft_inr, Sum.isRight_inl, Sum.isRight_inr,
        Bool.and_self, Bool.and_false, not_true_eq_false, jvWeight_inl_inr, jvWeight_inr_inl]
        at hnoLL hnoRR ⊢
    · split_ifs with h <;> [exact le_rfl; exact add_nonneg hM (hc _ _ (Ne.symm h))]
    · split_ifs with h <;> [exact le_rfl; exact add_nonneg hM (hc _ _ h)]
  · intro e _ hcond
    rw [Bool.and_eq_true, decide_eq_true_eq] at hcond
    rcases hx : e.fst with i | i <;> rcases hy : e.snd with j | j
    · simp [hx, hy] at hcond
    · have hij : j ≠ i := fun h ↦ hcond.2 (by simp [hx, hy, h])
      rw [jvWeight_inl_inr]
      split_ifs with h
      · exact absurd h.symm hij
      · exact le_add_of_nonneg_right (hc j i hij)
    · have hij : i ≠ j := fun h ↦ hcond.2 (by simp [hx, hy, h])
      rw [jvWeight_inr_inl]
      split_ifs with h
      · exact absurd h hij
      · exact le_add_of_nonneg_right (hc i j hij)
    · simp [hx, hy] at hcond

/-- Same-side penalty lower bound `2 • K` when `0 < jvLLCount p`. -/
theorem jv_weight_ge_of_llCount_pos [DecidableEq V] {W : Type*} [AddCommMonoid W]
    [LinearOrder W] [IsOrderedAddMonoid W] {c : V → V → W} {M K : W}
    (hc : ∀ i j, i ≠ j → 0 ≤ c i j) (hM : 0 ≤ M) (hK : 0 ≤ K) {a : V ⊕ V}
    {p : (⊤ : SimpleGraph (V ⊕ V)).Walk a a} (hp : p.IsHamiltonianCycle)
    (hLL : 0 < jvLLCount p) : 2 • K ≤ simpleWalkWeight (jvWeight c M K) p := by
  let cond := fun d : (⊤ : SimpleGraph (V ⊕ V)).Dart ↦
    (d.fst.isLeft && d.snd.isLeft) || (d.fst.isRight && d.snd.isRight)
  have hcnt : 2 ≤ p.darts.countP cond := by
    have hsplit : p.darts.countP cond = p.darts.countP (fun d ↦ d.fst.isLeft && d.snd.isLeft) +
        p.darts.countP (fun d ↦ d.fst.isRight && d.snd.isRight) :=
      (countP_add_countP_eq p.darts _ _ cond
        (fun d ↦ by rcases d with ⟨⟨x | x, y | y⟩, _⟩ <;> simp [cond])).symm
    rw [hsplit, ← jvLLCount_def, ← jvRRCount_def, ← jvLLCount_eq_jvRRCount hp]; omega
  rw [simpleWalkWeight_def]
  refine filter_darts_sum_le p (jvWeight c M K) cond 2 K hK hcnt
    (fun e _ ↦ jvWeight_nonneg hc hM hK e.fst e.snd) fun e _ hcond ↦ ?_
  cases hx : e.fst <;> cases hy : e.snd <;> simp [cond, hx, hy] at hcond ⊢

end JonkerVolgenantStructure

/-! ### Section 3c: Main Jonker–Volgenant Optimality Equivalence Theorems -/

section JonkerVolgenantOptimality

private lemma directedPathWeight_sub_const {V W : Type*} [AddCommGroup W] (c : V → V → W) (L : W) :
    ∀ {P : List V}, P ≠ [] →
      directedPathWeight (fun i j ↦ c i j - L) P = directedPathWeight c P - (P.length - 1) • L
  | [_], _ => by simp
  | _ :: y :: s, _ => by
    have ih := directedPathWeight_sub_const c L (P := y :: s) (List.cons_ne_nil y s)
    simp only [directedPathWeight_cons_cons, List.length_cons, Nat.add_sub_cancel] at ih ⊢
    rw [ih, succ_nsmul']; abel

private lemma directedCycleWeight_sub_const {V W : Type*} [AddCommGroup W] (c : V → V → W) (L : W) :
    ∀ {C : List V}, C ≠ [] →
      directedCycleWeight (fun i j ↦ c i j - L) C = directedCycleWeight c C - C.length • L
  | [], h => absurd rfl h
  | u :: t, _ => by
    simp only [directedCycleWeight_cons,
      directedPathWeight_sub_const c L (List.cons_ne_nil u t),
      List.length_cons, Nat.add_sub_cancel, succ_nsmul]; abel

private lemma directedCycleWeight_sub_le_iff {V W : Type*} [AddCommGroup W] [LinearOrder W]
    [IsOrderedAddMonoid W] (c : V → V → W) (L : W) {C C' : List V} (hC : C ≠ [])
    (hC' : C' ≠ []) (hEq : C.length = C'.length) :
    directedCycleWeight (fun i j ↦ c i j - L) C ≤
        directedCycleWeight (fun i j ↦ c i j - L) C' ↔
      directedCycleWeight c C ≤ directedCycleWeight c C' := by
  rw [directedCycleWeight_sub_const c L hC, directedCycleWeight_sub_const c L hC', hEq,
    sub_le_sub_iff_right]

private lemma jvWeight_shift_eq {V W : Type*} [AddCommGroup W] (c : V → V → W) (L M K : W) :
    jvWeight c M K = jvWeight (fun i j ↦ c i j - L) (M + L) K := by
  ext x y; classical
  cases x <;> cases y <;> simp only [jvWeight_inl_inr, jvWeight_inr_inl, jvWeight_inl_inl,
    jvWeight_inr_inr] <;> [split_ifs <;> [rfl; abel]; split_ifs <;> [rfl; abel]]

private lemma jv_params_nonneg {V W : Type*} [Fintype V] [AddCommMonoid W] [LinearOrder W]
    [IsOrderedAddMonoid W] (hcard : 2 ≤ Fintype.card V) {c : V → V → W} {U M K : W}
    (hc : ∀ i j, i ≠ j → 0 ≤ c i j ∧ c i j ≤ U) (hM : Fintype.card V • U < M)
    (hK : Fintype.card V • M + Fintype.card V • U < 2 • K) : 0 ≤ U ∧ 0 ≤ M ∧ 0 ≤ K := by
  obtain ⟨i₀, j₀, hij⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card V)
  have hU := (hc i₀ j₀ hij).1.trans (hc i₀ j₀ hij).2
  have hM0 := (nsmul_nonneg hU (Fintype.card V)).trans hM.le
  have h2K : 0 < 2 • K :=
    lt_of_le_of_lt (add_nonneg (nsmul_nonneg hM0 _) (nsmul_nonneg hU _)) hK
  have hK0 : 0 ≤ K := by
    by_contra hlt; have hneg := lt_of_not_ge hlt
    have hle : 2 • K < 0 :=
      (two_nsmul K).trans_le ((add_le_add_right hneg.le K).trans_eq (add_zero K)) |>.trans_lt hneg
    exact absurd h2K (not_lt_of_ge hle.le)
  exact ⟨hU, hM0, hK0⟩

private lemma jv_shifted_setup {V W : Type*} [Fintype V] [AddCommGroup W] [LinearOrder W]
    [IsOrderedAddMonoid W] {c : V → V → W} {L U M K : W}
    (hc : ∀ i j, i ≠ j → L ≤ c i j ∧ c i j ≤ U)
    (hK : Fintype.card V • M + Fintype.card V • U < 2 • K) :
    (∀ i j, i ≠ j → 0 ≤ c i j - L ∧ c i j - L ≤ U - L) ∧
      Fintype.card V • (M + L) + Fintype.card V • (U - L) < 2 • K :=
  ⟨fun i j h ↦ ⟨sub_nonneg.mpr (hc i j h).1, sub_le_sub_right (hc i j h).2 L⟩,
    by rwa [show Fintype.card V • (M + L) + Fintype.card V • (U - L) =
      Fintype.card V • M + Fintype.card V • U by rw [nsmul_add, nsmul_sub]; abel]⟩

variable {V W : Type*} [Fintype V] [DecidableEq V]

private lemma jv_cycle_of_le_threshold [AddCommMonoid W] [LinearOrder W]
    [IsOrderedCancelAddMonoid W] (hcard : 2 ≤ Fintype.card V) {c : V → V → W} {U M K : W}
    (hc : ∀ i j, i ≠ j → 0 ≤ c i j ∧ c i j ≤ U) (hM : Fintype.card V • U < M)
    (hK : Fintype.card V • M + Fintype.card V • U < 2 • K)
    {a : V ⊕ V} {p : (⊤ : SimpleGraph (V ⊕ V)).Walk a a} (hp : p.IsHamiltonianCycle)
    (hle : simpleWalkWeight (jvWeight c M K) p ≤ Fintype.card V • M + Fintype.card V • U) :
    ∃ C : List V, (⊤ : Digraph V).loopless.IsDirectedCycle C ∧ C.length = Fintype.card V ∧
      simpleWalkWeight (jvWeight c M K) p = Fintype.card V • M + directedCycleWeight c C := by
  obtain ⟨_, hM0, hK0⟩ := jv_params_nonneg hcard hc hM hK
  have hc0 : ∀ i j, i ≠ j → 0 ≤ c i j := fun i j h ↦ (hc i j h).1
  have hLL : jvLLCount p = 0 := by
    by_contra hpos
    exact absurd ((jv_weight_ge_of_llCount_pos hc0 hM0 hK0 hp (Nat.pos_of_ne_zero hpos)).trans hle)
      (not_le_of_gt hK)
  have ht : jvMatchCount p = Fintype.card V := by
    by_contra hne
    have hsub := jv_weight_ge_of_matchCount_lt hc0 hM0 hp hLL
      (K := K) (lt_of_le_of_ne (jvMatchCount_le_card hp) hne)
    have hlt : Fintype.card V • M + Fintype.card V • U < (Fintype.card V + 1) • M := by
      rw [succ_nsmul]; exact add_lt_add_right hM _
    exact absurd (hsub.trans hle) (not_le_of_gt hlt)
  exact (jv_matching_orientation_and_cycle_of_matchCount_eq c M K hcard hp hLL ht).2

/-- **Jonker–Volgenant tour weight equivalence** for nonnegative bounded off-diagonal costs
(`0 ≤ c i j ≤ U`), `Fintype.card V • U < M`, and
`Fintype.card V • M + Fintype.card V • U < 2 • K`. -/
theorem jv_exists_walk_weight_eq_iff [AddCommMonoid W] [LinearOrder W]
    [IsOrderedCancelAddMonoid W] (hcard : 2 ≤ Fintype.card V) {c : V → V → W} {U M K : W}
    (hc : ∀ i j, i ≠ j → 0 ≤ c i j ∧ c i j ≤ U) (hM : Fintype.card V • U < M)
    (hK : Fintype.card V • M + Fintype.card V • U < 2 • K)
    (a : V ⊕ V) {b : W} (hb : b ≤ Fintype.card V • U) :
    (∃ p : (⊤ : SimpleGraph (V ⊕ V)).Walk a a, p.IsHamiltonianCycle ∧
        simpleWalkWeight (jvWeight c M K) p = Fintype.card V • M + b) ↔
      (∃ C : List V, (⊤ : Digraph V).loopless.IsDirectedCycle C ∧
        C.length = Fintype.card V ∧ directedCycleWeight c C = b) := by
  constructor
  · rintro ⟨p, hp, hwt⟩
    obtain ⟨C, hC, hlen, hwtC⟩ := jv_cycle_of_le_threshold hcard hc hM hK hp
      (by rw [hwt]; exact add_le_add_right hb _)
    exact ⟨C, hC, hlen, add_left_cancel (hwtC.symm.trans hwt)⟩
  · rintro ⟨C, hC, hlen, hwtC⟩
    have hCtop := hC.mono (Digraph.loopless_le _)
    let p₀ := jvCycle hCtop
    have hp₀ := jvCycle_isHamiltonianCycle hCtop (hlen ▸ hcard) hlen
    refine ⟨p₀.rotate a (hp₀.mem_support a), hp₀.rotate _, ?_⟩
    rw [simpleWalkWeight_rotate, simpleWalkWeight_jvCycle c M K hCtop (hlen ▸ hcard), hlen, hwtC]

/-- **Jonker–Volgenant optimality (undirected to directed)**: every minimum-weight Hamiltonian
cycle `p` of `(⊤ : SimpleGraph (V ⊕ V))` under `jvWeight c M K` yields a minimum-weight directed
Hamiltonian cycle `C` of `(⊤ : Digraph V).loopless`. -/
theorem jv_directedCycle_min_of_hamiltonianCycle_min [AddCommMonoid W] [LinearOrder W]
    [IsOrderedCancelAddMonoid W] (hcard : 2 ≤ Fintype.card V) {c : V → V → W} {U M K : W}
    (hc : ∀ i j, i ≠ j → 0 ≤ c i j ∧ c i j ≤ U) (hM : Fintype.card V • U < M)
    (hK : Fintype.card V • M + Fintype.card V • U < 2 • K)
    {a : V ⊕ V} {p : (⊤ : SimpleGraph (V ⊕ V)).Walk a a} (hp : p.IsHamiltonianCycle)
    (hmin : ∀ q : (⊤ : SimpleGraph (V ⊕ V)).Walk a a, q.IsHamiltonianCycle →
      simpleWalkWeight (jvWeight c M K) p ≤ simpleWalkWeight (jvWeight c M K) q) :
    ∃ C : List V, (⊤ : Digraph V).loopless.IsDirectedCycle C ∧ C.length = Fintype.card V ∧
      simpleWalkWeight (jvWeight c M K) p = Fintype.card V • M + directedCycleWeight c C ∧
      ∀ C' : List V, (⊤ : Digraph V).loopless.IsDirectedCycle C' →
        C'.length = Fintype.card V → directedCycleWeight c C ≤ directedCycleWeight c C' := by
  obtain ⟨C₀, hC₀, hlen₀⟩ :=
    Digraph.exists_isDirectedCycle_length_card_iff_hasDirectedHamiltonCycle.mpr
      (Digraph.hasDirectedHamiltonCycle_top_loopless hcard)
  have hC₀top := hC₀.mono (Digraph.loopless_le _)
  let q₀ := jvCycle hC₀top
  have hq₀ := jvCycle_isHamiltonianCycle hC₀top (hlen₀ ▸ hcard) hlen₀
  have hle_p : simpleWalkWeight (jvWeight c M K) p ≤ Fintype.card V • M + Fintype.card V • U := by
    have h1 := hmin (q₀.rotate a (hq₀.mem_support a)) (hq₀.rotate _)
    rw [simpleWalkWeight_rotate, simpleWalkWeight_jvCycle c M K hC₀top (hlen₀ ▸ hcard), hlen₀] at h1
    exact h1.trans (add_le_add_right
      (directedCycleWeight_le_card (fun i j h ↦ (hc i j h).2) hC₀top hlen₀ hcard) _)
  obtain ⟨C, hC, hlen, hwt⟩ := jv_cycle_of_le_threshold hcard hc hM hK hp hle_p
  refine ⟨C, hC, hlen, hwt, fun C' hC' hlen' ↦ ?_⟩
  have hC'top := hC'.mono (Digraph.loopless_le _)
  let q' := jvCycle hC'top
  have hq' := jvCycle_isHamiltonianCycle hC'top (hlen' ▸ hcard) hlen'
  have hle' := hmin (q'.rotate a (hq'.mem_support a)) (hq'.rotate _)
  rw [simpleWalkWeight_rotate, simpleWalkWeight_jvCycle c M K hC'top (hlen' ▸ hcard),
    hlen', hwt] at hle'
  exact (add_le_add_iff_left _).mp hle'

/-- **Jonker–Volgenant optimality (directed to undirected)**: lifting a minimum-weight directed
Hamiltonian cycle `C` via `jvCycle` yields a minimum-weight undirected Hamiltonian cycle across all
base vertices. -/
theorem jvCycle_isMin_of_directedCycle_isMin [AddCommMonoid W] [LinearOrder W]
    [IsOrderedCancelAddMonoid W] (hcard : 2 ≤ Fintype.card V) {c : V → V → W} {U M K : W}
    (hc : ∀ i j, i ≠ j → 0 ≤ c i j ∧ c i j ≤ U) (hM : Fintype.card V • U < M)
    (hK : Fintype.card V • M + Fintype.card V • U < 2 • K)
    {C : List V} (hC : (⊤ : Digraph V).loopless.IsDirectedCycle C)
    (hlen : C.length = Fintype.card V)
    (hmin : ∀ C' : List V, (⊤ : Digraph V).loopless.IsDirectedCycle C' →
      C'.length = Fintype.card V → directedCycleWeight c C ≤ directedCycleWeight c C') :
    let hCtop := hC.mono (Digraph.loopless_le _)
    (jvCycle hCtop).IsHamiltonianCycle ∧
      simpleWalkWeight (jvWeight c M K) (jvCycle hCtop) =
        Fintype.card V • M + directedCycleWeight c C ∧
      ∀ ⦃b : V ⊕ V⦄ (q : (⊤ : SimpleGraph (V ⊕ V)).Walk b b), q.IsHamiltonianCycle →
        simpleWalkWeight (jvWeight c M K) (jvCycle hCtop) ≤
          simpleWalkWeight (jvWeight c M K) q := by
  intro hCtop
  refine ⟨jvCycle_isHamiltonianCycle hCtop (hlen ▸ hcard) hlen,
    by rw [simpleWalkWeight_jvCycle c M K hCtop (hlen ▸ hcard), hlen], fun b q hq ↦ ?_⟩
  rw [simpleWalkWeight_jvCycle c M K hCtop (hlen ▸ hcard), hlen]
  by_cases hle : simpleWalkWeight (jvWeight c M K) q ≤ Fintype.card V • M + Fintype.card V • U
  · obtain ⟨C', hC', hlen', hwt'⟩ := jv_cycle_of_le_threshold hcard hc hM hK hq hle
    rw [hwt']; exact add_le_add_right (hmin C' hC' hlen') _
  · exact (add_le_add_right
      (directedCycleWeight_le_card (fun i j h ↦ (hc i j h).2) hCtop hlen hcard) _).trans
      (lt_of_not_ge hle).le

/-- **Shifted Jonker–Volgenant tour weight equivalence** for signed bounded costs
`L ≤ c i j ≤ U`. -/
theorem jv_shifted_exists_walk_weight_eq_iff [AddCommGroup W] [LinearOrder W]
    [IsOrderedAddMonoid W] (hcard : 2 ≤ Fintype.card V) {c : V → V → W} {L U M K : W}
    (hc : ∀ i j, i ≠ j → L ≤ c i j ∧ c i j ≤ U) (hM : Fintype.card V • (U - L) < M + L)
    (hK : Fintype.card V • M + Fintype.card V • U < 2 • K) (a : V ⊕ V) {b : W}
    (hb : b ≤ Fintype.card V • U) :
    (∃ p : (⊤ : SimpleGraph (V ⊕ V)).Walk a a, p.IsHamiltonianCycle ∧
        simpleWalkWeight (jvWeight c M K) p = Fintype.card V • M + b) ↔
      (∃ C : List V, (⊤ : Digraph V).loopless.IsDirectedCycle C ∧
        C.length = Fintype.card V ∧ directedCycleWeight c C = b) := by
  obtain ⟨hc', hK'⟩ := jv_shifted_setup hc hK
  have hb' : b - Fintype.card V • L ≤ Fintype.card V • (U - L) := by
    rw [nsmul_sub]; exact sub_le_sub_right hb _
  have hiff := jv_exists_walk_weight_eq_iff hcard hc' hM hK' a (b := b - Fintype.card V • L) hb'
  rw [jvWeight_shift_eq c L M K]
  rw [show Fintype.card V • (M + L) + (b - Fintype.card V • L) = Fintype.card V • M + b by
    rw [nsmul_add]; abel] at hiff
  refine hiff.trans ⟨?_, ?_⟩
  · rintro ⟨C, hC, hlen, hwt⟩
    rw [directedCycleWeight_sub_const c L hC.ne_nil, hlen] at hwt
    exact ⟨C, hC, hlen, (sub_eq_iff_eq_add.mp hwt).symm ▸ by abel⟩
  · rintro ⟨C, hC, hlen, hwt⟩
    exact ⟨C, hC, hlen, by rw [directedCycleWeight_sub_const c L hC.ne_nil, hlen, hwt]⟩

/-- **Shifted Jonker–Volgenant optimality (undirected to directed)** for signed costs
`L ≤ c i j ≤ U`. -/
theorem jv_shifted_directedCycle_min_of_hamiltonianCycle_min [AddCommGroup W] [LinearOrder W]
    [IsOrderedAddMonoid W] (hcard : 2 ≤ Fintype.card V) {c : V → V → W} {L U M K : W}
    (hc : ∀ i j, i ≠ j → L ≤ c i j ∧ c i j ≤ U) (hM : Fintype.card V • (U - L) < M + L)
    (hK : Fintype.card V • M + Fintype.card V • U < 2 • K) {a : V ⊕ V}
    {p : (⊤ : SimpleGraph (V ⊕ V)).Walk a a} (hp : p.IsHamiltonianCycle)
    (hmin : ∀ q : (⊤ : SimpleGraph (V ⊕ V)).Walk a a, q.IsHamiltonianCycle →
      simpleWalkWeight (jvWeight c M K) p ≤ simpleWalkWeight (jvWeight c M K) q) :
    ∃ C : List V, (⊤ : Digraph V).loopless.IsDirectedCycle C ∧ C.length = Fintype.card V ∧
      simpleWalkWeight (jvWeight c M K) p = Fintype.card V • M + directedCycleWeight c C ∧
      ∀ C' : List V, (⊤ : Digraph V).loopless.IsDirectedCycle C' →
        C'.length = Fintype.card V → directedCycleWeight c C ≤ directedCycleWeight c C' := by
  obtain ⟨hc', hK'⟩ := jv_shifted_setup hc hK
  rw [jvWeight_shift_eq c L M K] at hmin ⊢
  obtain ⟨C, hC, hlen, hwt, hCmin⟩ :=
    jv_directedCycle_min_of_hamiltonianCycle_min hcard hc' hM hK' hp hmin
  refine ⟨C, hC, hlen, ?_, fun C' hC' hlen' ↦ ?_⟩
  · rw [hwt, directedCycleWeight_sub_const c L hC.ne_nil, hlen, nsmul_add]; abel
  · exact (directedCycleWeight_sub_le_iff c L hC.ne_nil hC'.ne_nil (hlen.trans hlen'.symm)).mp
      (hCmin C' hC' hlen')

/-- **Shifted Jonker–Volgenant optimality (directed to undirected)** for signed costs
`L ≤ c i j ≤ U`. -/
theorem jvCycle_shifted_isMin_of_directedCycle_isMin [AddCommGroup W] [LinearOrder W]
    [IsOrderedAddMonoid W] (hcard : 2 ≤ Fintype.card V) {c : V → V → W} {L U M K : W}
    (hc : ∀ i j, i ≠ j → L ≤ c i j ∧ c i j ≤ U) (hM : Fintype.card V • (U - L) < M + L)
    (hK : Fintype.card V • M + Fintype.card V • U < 2 • K) {C : List V}
    (hC : (⊤ : Digraph V).loopless.IsDirectedCycle C) (hlen : C.length = Fintype.card V)
    (hmin : ∀ C' : List V, (⊤ : Digraph V).loopless.IsDirectedCycle C' →
      C'.length = Fintype.card V → directedCycleWeight c C ≤ directedCycleWeight c C') :
    let hCtop := hC.mono (Digraph.loopless_le _)
    (jvCycle hCtop).IsHamiltonianCycle ∧
      simpleWalkWeight (jvWeight c M K) (jvCycle hCtop) =
        Fintype.card V • M + directedCycleWeight c C ∧
      ∀ ⦃b : V ⊕ V⦄ (q : (⊤ : SimpleGraph (V ⊕ V)).Walk b b), q.IsHamiltonianCycle →
        simpleWalkWeight (jvWeight c M K) (jvCycle hCtop) ≤
          simpleWalkWeight (jvWeight c M K) q := by
  intro hCtop; obtain ⟨hc', hK'⟩ := jv_shifted_setup hc hK
  have hmin' : ∀ C' : List V, (⊤ : Digraph V).loopless.IsDirectedCycle C' →
      C'.length = Fintype.card V →
      directedCycleWeight (fun i j ↦ c i j - L) C ≤
        directedCycleWeight (fun i j ↦ c i j - L) C' := fun C' hC' hlen' ↦
    (directedCycleWeight_sub_le_iff c L hC.ne_nil hC'.ne_nil (hlen.trans hlen'.symm)).mpr
      (hmin C' hC' hlen')
  rw [jvWeight_shift_eq c L M K]
  obtain ⟨hham, hwt, hqmin⟩ := jvCycle_isMin_of_directedCycle_isMin hcard hc' hM hK' hC hlen hmin'
  refine ⟨hham, ?_, hqmin⟩
  rw [hwt, directedCycleWeight_sub_const c L hC.ne_nil, hlen, nsmul_add]; abel

end JonkerVolgenantOptimality

/-! ### Section 4: Nontrivial `Fin 3` Witnesses -/

section Witnesses

/-- Asymmetric 3-vertex cost matrix (`0 → 1 → 2 → 0` weight `3`, `0 → 2 → 1 → 0` weight `6`). -/
def tspWitnessCost (i j : Fin 3) : ℕ :=
  if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then 1
  else if i = j then 0
  else 2

/-- Unapplied definitional characterization of `tspWitnessCost`. -/
theorem tspWitnessCost_def :
    tspWitnessCost = fun i j ↦
      if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then 1
      else if i = j then 0
      else 2 := by rfl

/-- Off-diagonal entries of `tspWitnessCost` lie in `[0, 2]`. -/
theorem tspWitnessCost_bounds (i j : Fin 3) (h : i ≠ j) :
    0 ≤ tspWitnessCost i j ∧ tspWitnessCost i j ≤ 2 := by
  fin_cases i <;> fin_cases j <;> simp [tspWitnessCost] at h ⊢

/-- The list `[0, 1, 2]` is a directed cycle in `(⊤ : Digraph (Fin 3)).loopless`. -/
theorem isDirectedCycle_tspWitness_012 :
    (⊤ : Digraph (Fin 3)).loopless.IsDirectedCycle ([0, 1, 2] : List (Fin 3)) :=
  (isDirectedCycle_top_loopless_iff (by decide)).mpr
    ⟨by decide, by decide, by simp [List.isChain_cons_cons], trivial⟩

/-- The list `[0, 2, 1]` is a directed cycle in `(⊤ : Digraph (Fin 3)).loopless`. -/
theorem isDirectedCycle_tspWitness_021 :
    (⊤ : Digraph (Fin 3)).loopless.IsDirectedCycle ([0, 2, 1] : List (Fin 3)) :=
  (isDirectedCycle_top_loopless_iff (by decide)).mpr
    ⟨by decide, by decide, by simp [List.isChain_cons_cons], trivial⟩

/-- Optimal directed cycle `[0, 1, 2]` has `tspWitnessCost`-weight `3`. -/
theorem directedCycleWeight_tspWitnessCost_opt :
    directedCycleWeight tspWitnessCost ([0, 1, 2] : List (Fin 3)) = 3 := by
  simp [directedCycleWeight, directedPathWeight, tspWitnessCost]

/-- Suboptimal directed cycle `[0, 2, 1]` has `tspWitnessCost`-weight `6`. -/
theorem directedCycleWeight_tspWitnessCost_subopt :
    directedCycleWeight tspWitnessCost ([0, 2, 1] : List (Fin 3)) = 6 := by
  simp [directedCycleWeight, directedPathWeight, tspWitnessCost]

/-- The Jonker–Volgenant lift of `[0, 1, 2]` is a Hamiltonian cycle of weight `3 * M + 3`. -/
theorem jvCycle_tspWitnessCost_opt (M K : ℕ) :
    let hC := isDirectedCycle_tspWitness_012.mono (Digraph.loopless_le _)
    (jvCycle hC).IsHamiltonianCycle ∧
      simpleWalkWeight (jvWeight tspWitnessCost M K) (jvCycle hC) = 3 * M + 3 := by
  intro hC; refine ⟨jvCycle_isHamiltonianCycle hC (by decide) rfl, ?_⟩
  rw [simpleWalkWeight_jvCycle tspWitnessCost M K hC (by decide),
    directedCycleWeight_tspWitnessCost_opt]; simp

/-- The Jonker–Volgenant lift of `[0, 2, 1]` is a Hamiltonian cycle of weight `3 * M + 6`. -/
theorem jvCycle_tspWitnessCost_subopt (M K : ℕ) :
    let hC := isDirectedCycle_tspWitness_021.mono (Digraph.loopless_le _)
    (jvCycle hC).IsHamiltonianCycle ∧
      simpleWalkWeight (jvWeight tspWitnessCost M K) (jvCycle hC) = 3 * M + 6 := by
  intro hC; refine ⟨jvCycle_isHamiltonianCycle hC (by decide) rfl, ?_⟩
  rw [simpleWalkWeight_jvCycle tspWitnessCost M K hC (by decide),
    directedCycleWeight_tspWitnessCost_subopt]; simp

/-- Global optimality witness: for `M = 7`, `K = 14`, `jvCycle` of `[0, 1, 2]` has weight `24`
and minimizes `simpleWalkWeight (jvWeight tspWitnessCost 7 14)` over all Hamiltonian cycles. -/
theorem jvCycle_tspWitnessCost_opt_isMin :
    let hC := isDirectedCycle_tspWitness_012.mono (Digraph.loopless_le _)
    (jvCycle hC).IsHamiltonianCycle ∧
      simpleWalkWeight (jvWeight tspWitnessCost 7 14) (jvCycle hC) = 24 ∧
      ∀ ⦃b : Fin 3 ⊕ Fin 3⦄ (q : (⊤ : SimpleGraph (Fin 3 ⊕ Fin 3)).Walk b b),
        q.IsHamiltonianCycle → 24 ≤ simpleWalkWeight (jvWeight tspWitnessCost 7 14) q := by
  have hmin : ∀ C' : List (Fin 3), (⊤ : Digraph (Fin 3)).loopless.IsDirectedCycle C' →
      C'.length = Fintype.card (Fin 3) →
      directedCycleWeight tspWitnessCost ([0, 1, 2] : List (Fin 3)) ≤
        directedCycleWeight tspWitnessCost C' := by
    intro C' hC' hlen'; rw [directedCycleWeight_tspWitnessCost_opt]
    have h1 : ∀ u v : Fin 3, u ≠ v → 1 ≤ tspWitnessCost u v := fun u v h ↦ by
      fin_cases u <;> fin_cases v <;> simp [tspWitnessCost] at h ⊢
    have hlen3 : C'.length = 3 := by simpa using hlen'
    simpa [hlen3] using le_directedCycleWeight_of_nodup h1 hC'.nodup (by omega)
  obtain ⟨hham, hwt, hq⟩ := jvCycle_isMin_of_directedCycle_isMin
    (by decide : 2 ≤ Fintype.card (Fin 3)) tspWitnessCost_bounds
    (by decide : Fintype.card (Fin 3) • 2 < 7)
    (by decide : Fintype.card (Fin 3) • 7 + Fintype.card (Fin 3) • 2 < 2 • 14)
    isDirectedCycle_tspWitness_012 rfl hmin
  have h24 : simpleWalkWeight (jvWeight tspWitnessCost 7 14)
      (jvCycle (isDirectedCycle_tspWitness_012.mono (Digraph.loopless_le _))) = 24 := by
    rw [hwt, directedCycleWeight_tspWitnessCost_opt]; simp
  refine ⟨hham, h24, fun b q hq' ↦ h24 ▸ hq q hq'⟩

/-- Vertex-anchored path-to-cycle witness on `Fin 3`: zeroing incoming weights at `0` recovers
exact path weights for `[0, 1, 2]` (`2`) and `[0, 2, 1]` (`4`). -/
theorem directedCycleWeight_zeroIncomingWeight_tspWitnessCost :
    directedCycleWeight (zeroIncomingWeight tspWitnessCost (0 : Fin 3)) [0, 1, 2] = 2 ∧
      directedPathWeight tspWitnessCost [0, 1, 2] = 2 ∧
      directedCycleWeight (zeroIncomingWeight tspWitnessCost (0 : Fin 3)) [0, 2, 1] = 4 ∧
      directedPathWeight tspWitnessCost [0, 2, 1] = 4 := by
  rw [directedCycleWeight_zeroIncomingWeight_of_head_eq tspWitnessCost (by decide) rfl,
    directedCycleWeight_zeroIncomingWeight_of_head_eq tspWitnessCost (by decide) rfl]
  simp [directedPathWeight, tspWitnessCost]

end Witnesses

end Optimization
