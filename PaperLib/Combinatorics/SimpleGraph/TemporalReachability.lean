/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Digraph.TransitivityModulator
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum

import Mathlib.Data.List.Chain
import Mathlib.Data.List.Nodup

/-!
# Temporal Graphs, Temporal Paths, Reachability Digraphs, and Temporal Connected Components

Under standard Lean axioms, this module formalizes discrete-time directed and undirected temporal
graphs, strict and non-strict temporal paths, reachability digraphs, proper and simple temporal
graphs, and open vs. closed temporal connected components:

1. **Directed and undirected temporal graphs**: `PaperLib.DirectedTemporalGraph` (finite sequence of
   `Digraph V` snapshots) and `PaperLib.TemporalGraph` (finite sequence of `SimpleGraph V`
   snapshots, canonically embedding into `DirectedTemporalGraph V` via
   `PaperLib.TemporalGraph.toDirected`), with underlying graphs, properness, and simplicity.
2. **Strict and non-strict temporal paths**: `PaperLib.DirectedTemporalGraph.TemporalPath` records a
   vertex sequence and non-decreasing (`strict = false`) or strictly increasing (`strict = true`)
   snapshot sequence, supporting reflexivity, single-step paths, concatenation, endpoint-timestamp
   monotonicity, and cycle-elimination (`exists_nodup`) preserving vertex-set containment.
3. **Proper temporal graphs unify strict and non-strict reachability**: on any proper directed
   temporal graph (`DirectedTemporalGraph.IsProper`) or proper undirected temporal graph
   (`TemporalGraph.IsProper`), strict and non-strict reachability (both open and restricted to any
   subset `C : Set V`) coincide.
4. **Open and closed temporal connected components**: `IsOpenTCC` and `IsClosedTCC`, together with
   Bhadra and Ferreira's characterization of open temporal connected components as bidirectional
   cliques in the reachability digraph (`isOpenTCC_iff_isBidirectionalClique`).

## Main definitions

* `PaperLib.DirectedTemporalGraph`, `PaperLib.TemporalGraph`: directed and undirected discrete-time
  temporal graphs over `V`.
* `PaperLib.DirectedTemporalGraph.TemporalPath`, `PaperLib.DirectedTemporalGraph.Reaches`,
  `PaperLib.DirectedTemporalGraph.ReachesIn`, `PaperLib.DirectedTemporalGraph.reachabilityDigraph`:
  temporal paths, open/internal reachability, and reachability digraphs.
* `PaperLib.DirectedTemporalGraph.IsProper`, `PaperLib.DirectedTemporalGraph.IsSimple`,
  `PaperLib.TemporalGraph.IsProper`, `PaperLib.TemporalGraph.IsSimple`: proper and simple temporal
  graphs.
* `PaperLib.DirectedTemporalGraph.IsOpenTCC`, `PaperLib.DirectedTemporalGraph.IsClosedTCC`,
  `PaperLib.TemporalGraph.IsOpenTCC`, `PaperLib.TemporalGraph.IsClosedTCC`: open and closed temporal
  connected components.

## Main results

* `PaperLib.DirectedTemporalGraph.TemporalPath.exists_nodup`: every temporal path inside `C` can be
  shortcut to a duplicate-free (`Nodup`) temporal path inside `C` with the same endpoints.
* `PaperLib.DirectedTemporalGraph.reachesIn_false_iff_true_of_isProper`,
  `PaperLib.TemporalGraph.reachesIn_false_iff_true_of_isProper`: equivalence of strict and
  non-strict reachability on proper temporal graphs.
* `PaperLib.DirectedTemporalGraph.isOpenTCC_iff_isBidirectionalClique`,
  `PaperLib.TemporalGraph.isOpenTCC_iff_isBidirectionalClique`: open temporal connected components
  are precisely bidirectional cliques of the reachability digraph.

## References

* D. Kempe, J. Kleinberg, and A. Kumar, *Connectivity and inference problems for temporal networks*,
  Journal of Computer and System Sciences **64** (2002), no. 4, 820–842,
  doi:10.1006/jcss.2002.1829.
* S. Bhadra and A. Ferreira, *Complexity of connected components in evolving graphs and the
  computation of multicast trees in dynamic networks*, Ad-Hoc, Mobile, and Wireless Networks
  (ADHOC-NOW 2003), Lecture Notes in Computer Science **2865**, Springer, 2003, 259–270,
  doi:10.1007/978-3-540-39611-6_23.
* A. Casteigts, P. Flocchini, W. Quattrociocchi, and N. Santoro, *Time-varying graphs and dynamic
  networks*, International Journal of Parallel, Emergent and Distributed Systems **27** (2012),
  no. 5, 387–408, doi:10.1080/17445760.2012.668546.
* Arnaud Casteigts, Nils Morawietz, Petra Wolf, *Distance to Transitivity: New Parameters for
  Taming Reachability in Temporal Graphs*, arXiv:2406.19514 (2024) (source licensed under CC BY
  4.0).

## Tags

temporal graph, temporal path, reachability graph, proper temporal graph, temporal connected
component
-/

public section

namespace PaperLib

/-- A discrete-time directed temporal graph of lifetime `L` over vertex type `V`, given by a
sequence of `L` snapshot digraphs on `V`. -/
@[ext]
structure DirectedTemporalGraph (V : Type*) where
  /-- Number of discrete time steps (snapshots). -/
  lifetime : ℕ
  /-- Snapshot digraph at time step `t : Fin lifetime`. -/
  snapshot : Fin lifetime → Digraph V

namespace DirectedTemporalGraph

section Paths

variable {V : Type*}

instance instInhabited : Inhabited (DirectedTemporalGraph V) :=
  ⟨⟨0, Fin.elim0⟩⟩

/-- The underlying static digraph `⋃_t G_t` of a directed temporal graph `𝒢`. -/
def underlyingDigraph (𝒢 : DirectedTemporalGraph V) : Digraph V where
  Adj u v := ∃ t : Fin 𝒢.lifetime, (𝒢.snapshot t).Adj u v

@[simp]
theorem underlyingDigraph_adj (𝒢 : DirectedTemporalGraph V) (u v : V) :
    𝒢.underlyingDigraph.Adj u v ↔ ∃ t : Fin 𝒢.lifetime, (𝒢.snapshot t).Adj u v := by
  rfl

/-- A directed temporal graph is proper if at each time step `t` and each vertex `v`, either `v` has
no outgoing arcs in `G_t` or `v` has no incoming arcs in `G_t`. -/
def IsProper (𝒢 : DirectedTemporalGraph V) : Prop :=
  ∀ t : Fin 𝒢.lifetime, ∀ v : V,
    (∀ w : V, ¬(𝒢.snapshot t).Adj v w) ∨ (∀ u : V, ¬(𝒢.snapshot t).Adj u v)

/-- Characterization of `DirectedTemporalGraph.IsProper`. -/
theorem isProper_iff (𝒢 : DirectedTemporalGraph V) :
    𝒢.IsProper ↔ ∀ t : Fin 𝒢.lifetime, ∀ v : V,
      (∀ w : V, ¬(𝒢.snapshot t).Adj v w) ∨ (∀ u : V, ¬(𝒢.snapshot t).Adj u v) :=
  Iff.rfl

/-- A directed temporal graph is simple if each arc exists in at most one snapshot (equivalently,
each arc of the underlying digraph exists in a unique snapshot). -/
def IsSimple (𝒢 : DirectedTemporalGraph V) : Prop :=
  ∀ ⦃t₁ t₂ : Fin 𝒢.lifetime⦄ ⦃u v : V⦄,
    (𝒢.snapshot t₁).Adj u v → (𝒢.snapshot t₂).Adj u v → t₁ = t₂

/-- Characterization of `DirectedTemporalGraph.IsSimple`. -/
theorem isSimple_iff (𝒢 : DirectedTemporalGraph V) :
    𝒢.IsSimple ↔ ∀ ⦃t₁ t₂ : Fin 𝒢.lifetime⦄ ⦃u v : V⦄,
      (𝒢.snapshot t₁).Adj u v → (𝒢.snapshot t₂).Adj u v → t₁ = t₂ :=
  Iff.rfl

/-- The timestamp ordering relation: strict (`<`) when `strict = true`, non-strict (`≤`) when
`strict = false`. -/
@[expose] def TimeRel {L : ℕ} (strict : Bool) (t₁ t₂ : Fin L) : Prop :=
  if strict then t₁ < t₂ else t₁ ≤ t₂

theorem TimeRel.le {L : ℕ} {strict : Bool} {t₁ t₂ : Fin L} (h : TimeRel strict t₁ t₂) :
    t₁ ≤ t₂ := by
  unfold TimeRel at h
  split_ifs at h with hs
  · exact h.le
  · exact h

theorem TimeRel.trans {L : ℕ} {strict : Bool} {t₁ t₂ t₃ : Fin L}
    (h₁₂ : TimeRel strict t₁ t₂) (h₂₃ : TimeRel strict t₂ t₃) : TimeRel strict t₁ t₃ := by
  unfold TimeRel at *
  split_ifs at * <;> omega

theorem TimeRel.of_strict {L : ℕ} {t₁ t₂ : Fin L} (h : TimeRel true t₁ t₂) (strict : Bool) :
    TimeRel strict t₁ t₂ := by
  cases strict
  · exact h.le
  · exact h

/-- A strict (`strict = true`) or non-strict (`strict = false`) temporal path from `u` to `v` in a
directed temporal graph `𝒢`. -/
structure TemporalPath (𝒢 : DirectedTemporalGraph V) (strict : Bool) (u v : V) where
  /-- Sequence of visited vertices `v_0, v_1, ..., v_r`. -/
  verts : List V
  /-- Nonemptiness of `verts`. -/
  verts_ne_nil : verts ≠ []
  /-- Starting vertex `v_0 = u`. -/
  head_eq : verts.head verts_ne_nil = u
  /-- Ending vertex `v_r = v`. -/
  getLast_eq : verts.getLast verts_ne_nil = v
  /-- Sequence of snapshot indices `t_1, ..., t_r`. -/
  times : List (Fin 𝒢.lifetime)
  /-- Vertex count is one more than transition count. -/
  length_verts : verts.length = times.length + 1
  /-- Each transition traverses an arc in the corresponding snapshot. -/
  adj_step : ∀ (i : ℕ) (hi : i < times.length),
    (𝒢.snapshot times[i]).Adj (verts[i]'(by omega)) (verts[i + 1]'(by omega))
  /-- Snapshot indices are increasing (`strict = true`) or non-decreasing (`strict = false`). -/
  time_chain : times.IsChain (TimeRel strict)

namespace TemporalPath

variable {𝒢 : DirectedTemporalGraph V} {strict : Bool} {u v w : V}

/-- The trivial zero-step temporal path at a single vertex `u`. -/
def refl (𝒢 : DirectedTemporalGraph V) (strict : Bool) (u : V) : TemporalPath 𝒢 strict u u where
  verts := [u]
  verts_ne_nil := List.cons_ne_nil _ _
  head_eq := rfl
  getLast_eq := rfl
  times := []
  length_verts := rfl
  adj_step _ hi := by simp at hi
  time_chain := List.isChain_nil

@[simp]
theorem refl_verts (𝒢 : DirectedTemporalGraph V) (strict : Bool) (u : V) :
    (refl 𝒢 strict u).verts = [u] := by
  rfl

@[simp]
theorem refl_times (𝒢 : DirectedTemporalGraph V) (strict : Bool) (u : V) :
    (refl 𝒢 strict u).times = [] := by
  rfl

/-- A single-arc temporal path traversing `(u, v)` at snapshot `t`. -/
def single {𝒢 : DirectedTemporalGraph V} (strict : Bool) {u v : V} (t : Fin 𝒢.lifetime)
    (hadj : (𝒢.snapshot t).Adj u v) : TemporalPath 𝒢 strict u v where
  verts := [u, v]
  verts_ne_nil := List.cons_ne_nil _ _
  head_eq := rfl
  getLast_eq := rfl
  times := [t]
  length_verts := rfl
  adj_step i hi := by
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0
    exact hadj
  time_chain := List.isChain_singleton _

@[simp]
theorem single_verts {𝒢 : DirectedTemporalGraph V} (strict : Bool) {u v : V}
    (t : Fin 𝒢.lifetime) (hadj : (𝒢.snapshot t).Adj u v) :
    (single strict t hadj).verts = [u, v] := by
  rfl

@[simp]
theorem single_times {𝒢 : DirectedTemporalGraph V} (strict : Bool) {u v : V}
    (t : Fin 𝒢.lifetime) (hadj : (𝒢.snapshot t).Adj u v) :
    (single strict t hadj).times = [t] := by
  rfl

/-- Starting vertex belongs to `verts`. -/
theorem start_mem (p : TemporalPath 𝒢 strict u v) : u ∈ p.verts := by
  have h : p.verts.head p.verts_ne_nil ∈ p.verts := List.head_mem p.verts_ne_nil
  rwa [p.head_eq] at h

/-- Ending vertex belongs to `verts`. -/
theorem end_mem (p : TemporalPath 𝒢 strict u v) : v ∈ p.verts := by
  have h : p.verts.getLast p.verts_ne_nil ∈ p.verts := List.getLast_mem p.verts_ne_nil
  rwa [p.getLast_eq] at h

/-- Every strict temporal path is also a temporal path for arbitrary `strict'`. -/
def weaken {u v : V} (p : TemporalPath 𝒢 true u v) (strict' : Bool) :
    TemporalPath 𝒢 strict' u v where
  verts := p.verts
  verts_ne_nil := p.verts_ne_nil
  head_eq := p.head_eq
  getLast_eq := p.getLast_eq
  times := p.times
  length_verts := p.length_verts
  adj_step := p.adj_step
  time_chain := p.time_chain.imp fun _ _ h ↦ h.of_strict strict'

/-- Pairwise monotonicity along `times`: for `i < j < p.times.length`, `TimeRel strict` holds
between `p.times[i]` and `p.times[j]`. -/
theorem timeRel_of_lt (p : TemporalPath 𝒢 strict u v) {i j : ℕ} (hij : i < j)
    (hj : j < p.times.length) : TimeRel strict p.times[i] p.times[j] := by
  induction j with
  | zero => omega
  | succ m ih =>
    have hstep : TimeRel strict p.times[m] p.times[m + 1] :=
      List.isChain_iff_getElem.mp p.time_chain m hj
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hij) with rfl | hlt
    · exact hstep
    · exact (ih hlt (Nat.lt_of_succ_lt hj)).trans hstep

/-- Non-decreasing timestamps for `i ≤ j < p.times.length`. -/
theorem time_le_of_le (p : TemporalPath 𝒢 strict u v) {i j : ℕ} (hij : i ≤ j)
    (hj : j < p.times.length) : p.times[i] ≤ p.times[j] := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact (p.timeRel_of_lt hlt hj).le

/-- Concatenation of two temporal paths when all boundary timestamps are compatible. -/
def append (p : TemporalPath 𝒢 strict u v) (q : TemporalPath 𝒢 strict v w)
    (hlink : ∀ (htp : p.times ≠ []) (htq : q.times ≠ []),
      TimeRel strict (p.times.getLast htp) (q.times.head htq)) :
    TemporalPath 𝒢 strict u w where
  verts := p.verts ++ q.verts.tail
  verts_ne_nil := List.append_ne_nil_of_left_ne_nil p.verts_ne_nil _
  head_eq := by
    rw [List.head_append_of_ne_nil p.verts_ne_nil]
    exact p.head_eq
  getLast_eq := by
    rcases q with ⟨qv, hqne, hqhead, hqlast, qt, hqlen, _, _⟩
    cases qv with
    | nil => exact absurd rfl hqne
    | cons q0 qrest =>
      simp only [List.head_cons] at hqhead
      cases qrest with
      | nil =>
        simp only [List.getLast_singleton] at hqlast
        simp only [List.tail_cons, List.append_nil]
        exact p.getLast_eq.trans (hqhead.symm.trans hqlast)
      | cons q1 qmore =>
        simp only [List.tail_cons]
        rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)]
        simpa using hqlast
  times := p.times ++ q.times
  length_verts := by
    have hpv := p.length_verts
    have hqv := q.length_verts
    simp only [List.length_append, List.length_tail]
    omega
  adj_step i hi := by
    have hpv := p.length_verts
    have hqv := q.length_verts
    rw [List.length_append] at hi
    by_cases hip : i < p.times.length
    · rw [List.getElem_append_left hip,
        List.getElem_append_left (by omega : i < p.verts.length),
        List.getElem_append_left (by omega : i + 1 < p.verts.length)]
      exact p.adj_step i hip
    · push Not at hip
      have hiq : i - p.times.length < q.times.length := by omega
      rw [List.getElem_append_right hip]
      by_cases hi_eq : i = p.times.length
      · subst hi_eq
        simp only [Nat.sub_self]
        have hpv_last : (p.verts ++ q.verts.tail)[p.times.length]'(by
            simp [List.length_tail]; omega) = v := by
          rw [List.getElem_append_left (by omega : p.times.length < p.verts.length)]
          have hlast := List.getLast_eq_getElem p.verts_ne_nil
          rw [p.getLast_eq] at hlast
          simpa [hpv] using hlast.symm
        have hqv1 : (p.verts ++ q.verts.tail)[p.times.length + 1]'(by
            simp [List.length_tail]; omega) =
            q.verts[1]'(by omega) := by
          rw [List.getElem_append_right (by omega : p.verts.length ≤ p.times.length + 1)]
          have hex : p.times.length + 1 - p.verts.length = 0 := by omega
          simp [hex, List.getElem_tail]
        have hqv0 : q.verts[0]'(by omega) = v := by
          simpa [List.head_eq_getElem_zero q.verts_ne_nil] using q.head_eq
        have hadj0 := q.adj_step 0 (by omega)
        rw [hqv0] at hadj0
        rw [hpv_last, hqv1]
        exact hadj0
      · have hgt : p.times.length < i := Nat.lt_of_le_of_ne hip (Ne.symm hi_eq)
        have h1 : (p.verts ++ q.verts.tail)[i]'(by
            simp [List.length_tail]; omega) =
            q.verts[i - p.times.length]'(by omega) := by
          rw [List.getElem_append_right (by omega : p.verts.length ≤ i), List.getElem_tail]
          congr 1; omega
        have h2 : (p.verts ++ q.verts.tail)[i + 1]'(by
            simp [List.length_tail]; omega) =
            q.verts[i - p.times.length + 1]'(by omega) := by
          rw [List.getElem_append_right (by omega : p.verts.length ≤ i + 1), List.getElem_tail]
          congr 1; omega
        rw [h1, h2]
        exact q.adj_step (i - p.times.length) hiq
  time_chain := by
    rw [List.isChain_iff_getElem]
    intro i hi
    rw [List.length_append] at hi
    by_cases hip : i + 1 < p.times.length
    · rw [List.getElem_append_left (by omega), List.getElem_append_left hip]
      exact List.isChain_iff_getElem.mp p.time_chain i hip
    · by_cases hi_eq : i + 1 = p.times.length
      · have htp : p.times ≠ [] := List.ne_nil_of_length_pos (by omega)
        have htq : q.times ≠ [] := List.ne_nil_of_length_pos (by omega)
        have h1 : (p.times ++ q.times)[i]'(by rw [List.length_append]; omega) =
            p.times.getLast htp := by
          rw [List.getElem_append_left (by omega), List.getLast_eq_getElem htp]
          congr 1; omega
        have h2 : (p.times ++ q.times)[i + 1]'(by rw [List.length_append]; omega) =
            q.times.head htq := by
          rw [List.getElem_append_right (by omega), List.head_eq_getElem_zero htq]
          congr 1; omega
        rw [h1, h2]
        exact hlink htp htq
      · have hgt : p.times.length ≤ i := by omega
        rw [List.getElem_append_right hgt, List.getElem_append_right (by omega)]
        have hidx : i + 1 - p.times.length = (i - p.times.length) + 1 := by omega
        simp only [hidx]
        exact List.isChain_iff_getElem.mp q.time_chain (i - p.times.length) (by omega)

@[simp]
theorem append_verts (p : TemporalPath 𝒢 strict u v) (q : TemporalPath 𝒢 strict v w)
    (hlink : ∀ (htp : p.times ≠ []) (htq : q.times ≠ []),
      TimeRel strict (p.times.getLast htp) (q.times.head htq)) :
    (p.append q hlink).verts = p.verts ++ q.verts.tail := by
  rfl

/-- Removing a repeated-vertex loop between indices `a < b` produces a strictly shorter temporal
path whose vertices are a subset of the original path's vertices. -/
private def cutLoop (p : TemporalPath 𝒢 strict u v) {a b : ℕ} (hab : a < b)
    (hb : b < p.verts.length) (heq : p.verts[a]'(by omega) = p.verts[b]'hb) :
    TemporalPath 𝒢 strict u v where
  verts := p.verts.take (a + 1) ++ p.verts.drop (b + 1)
  verts_ne_nil := by
    apply List.append_ne_nil_of_left_ne_nil
    simp [List.take_eq_nil_iff, p.verts_ne_nil]
  head_eq := by
    have hne : p.verts.take (a + 1) ≠ [] := by simp [List.take_eq_nil_iff, p.verts_ne_nil]
    rw [List.head_append_of_ne_nil hne, List.head_eq_getElem_zero hne]
    have h0 : (p.verts.take (a + 1))[0]'(by simp; omega) = p.verts[0]'(by omega) :=
      List.getElem_take
    rw [h0, ← List.head_eq_getElem_zero p.verts_ne_nil]
    exact p.head_eq
  getLast_eq := by
    by_cases hbend : b + 1 = p.verts.length
    · have hdrop : p.verts.drop (b + 1) = [] := by simp [hbend]
      have hne : p.verts.take (a + 1) ≠ [] := by simp [List.take_eq_nil_iff, p.verts_ne_nil]
      simp only [hdrop, List.append_nil]
      rw [List.getLast_eq_getElem hne]
      have hlen : (p.verts.take (a + 1)).length - 1 = a := by
        rw [List.length_take]; omega
      simp only [hlen, List.getElem_take]
      rw [heq]
      have hlast := List.getLast_eq_getElem p.verts_ne_nil
      rw [p.getLast_eq] at hlast
      have hbl : b = p.verts.length - 1 := by omega
      simpa [hbl] using hlast.symm
    · have hdrop_ne : p.verts.drop (b + 1) ≠ [] := by
        simp [List.drop_eq_nil_iff]; omega
      rw [List.getLast_append_of_ne_nil _ hdrop_ne, List.getLast_eq_getElem hdrop_ne]
      have hlast := List.getLast_eq_getElem p.verts_ne_nil
      rw [p.getLast_eq] at hlast
      simp only [List.length_drop, List.getElem_drop]
      have hidx : b + 1 + (p.verts.length - (b + 1) - 1) = p.verts.length - 1 := by omega
      simpa [hidx] using hlast.symm
  times := p.times.take a ++ p.times.drop b
  length_verts := by
    have hpv := p.length_verts
    simp only [List.length_append, List.length_take, List.length_drop]
    omega
  adj_step k hk := by
    have hpv := p.length_verts
    simp only [List.length_append, List.length_take, List.length_drop] at hk
    have hta : min a p.times.length = a := by omega
    have hva : min (a + 1) p.verts.length = a + 1 := by omega
    rw [hta] at hk
    by_cases hka : k < a
    · have h1 : (p.times.take a ++ p.times.drop b)[k]'(by simp [hta]; omega) =
          p.times[k]'(by omega) := by
        rw [List.getElem_append_left (by simp [hta, hka]), List.getElem_take]
      have h2 : (p.verts.take (a + 1) ++ p.verts.drop (b + 1))[k]'(by simp [hva]; omega) =
          p.verts[k]'(by omega) := by
        rw [List.getElem_append_left (by simp [hva]; omega), List.getElem_take]
      have h3 : (p.verts.take (a + 1) ++ p.verts.drop (b + 1))[k + 1]'(by simp [hva]; omega) =
          p.verts[k + 1]'(by omega) := by
        rw [List.getElem_append_left (by simp [hva]; omega), List.getElem_take]
      rw [h1, h2, h3]
      exact p.adj_step k (by omega)
    · push Not at hka
      let m := b + (k - a)
      have hm : m < p.times.length := by omega
      have h1 : (p.times.take a ++ p.times.drop b)[k]'(by simp [hta]; omega) = p.times[m]'hm := by
        rw [List.getElem_append_right (by simp [hta, hka]), List.getElem_drop]
        simp [hta, m]
      have h3 : (p.verts.take (a + 1) ++ p.verts.drop (b + 1))[k + 1]'(by simp [hva]; omega) =
          p.verts[m + 1]'(by omega) := by
        rw [List.getElem_append_right (by simp [hva]; omega), List.getElem_drop]
        congr 1; simp [hva, m]; omega
      by_cases hkeq : k = a
      · subst hkeq
        have hm_eq : m = b := by simp [m]
        have h2 : (p.verts.take (k + 1) ++ p.verts.drop (b + 1))[k]'(by simp [hva]; omega) =
            p.verts[b]'hb := by
          rw [List.getElem_append_left (by simp [hva]), List.getElem_take]
          exact heq
        rw [h1, h2, h3]
        simpa [hm_eq] using p.adj_step m hm
      · have hgt : a < k := Nat.lt_of_le_of_ne hka (Ne.symm hkeq)
        have h2 : (p.verts.take (a + 1) ++ p.verts.drop (b + 1))[k]'(by simp [hva]; omega) =
            p.verts[m]'(by omega) := by
          rw [List.getElem_append_right (by simp [hva]; omega), List.getElem_drop]
          congr 1; simp [hva, m]; omega
        rw [h1, h2, h3]
        exact p.adj_step m hm
  time_chain := by
    have hpv := p.length_verts
    have hta : min a p.times.length = a := by omega
    rw [List.isChain_iff_getElem]
    intro k hk
    simp only [List.length_append, List.length_take, List.length_drop, hta] at hk
    by_cases hka : k + 1 < a
    · rw [List.getElem_append_left (by simp [hta]; omega),
        List.getElem_append_left (by simp [hta]; omega),
        List.getElem_take, List.getElem_take]
      exact p.timeRel_of_lt (by omega) (by omega)
    · by_cases hkeq : k + 1 = a
      · rw [List.getElem_append_left (by simp [hta]; omega), List.getElem_take,
          List.getElem_append_right (by simp [hta]; omega), List.getElem_drop]
        exact p.timeRel_of_lt (by simp [hta]; omega) (by simp [hta]; omega)
      · rw [List.getElem_append_right (by simp [hta]; omega), List.getElem_drop,
          List.getElem_append_right (by simp [hta]; omega), List.getElem_drop]
        exact p.timeRel_of_lt (by simp [hta]; omega) (by simp [hta]; omega)

/-- **Shortcut theorem**: every temporal path from `u` to `v` can be shortened to a duplicate-free
(`Nodup`) temporal path from `u` to `v` visiting a subset of its vertices. -/
theorem exists_nodup (p : TemporalPath 𝒢 strict u v) :
    ∃ q : TemporalPath 𝒢 strict u v, q.verts.Nodup ∧ ∀ x ∈ q.verts, x ∈ p.verts := by
  suffices ∀ (n : ℕ) (p : TemporalPath 𝒢 strict u v), p.times.length = n →
      ∃ q : TemporalPath 𝒢 strict u v, q.verts.Nodup ∧ ∀ x ∈ q.verts, x ∈ p.verts from
    this p.times.length p rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro p hn
    have hpv := p.length_verts
    by_cases hnd : p.verts.Nodup
    · exact ⟨p, hnd, fun _ hx ↦ hx⟩
    · rw [List.nodup_iff_injective_get, Function.Injective] at hnd
      push Not at hnd
      obtain ⟨⟨i, hi⟩, ⟨j, hj⟩, hij_eq, hij_ne⟩ := hnd
      have hij_ne' : i ≠ j := fun h ↦ hij_ne (Fin.ext h)
      rcases lt_or_gt_of_ne hij_ne' with hlt | hgt
      · let p' := p.cutLoop hlt hj hij_eq
        have hlen : p'.times.length < n := by
          simp only [p', cutLoop, List.length_append, List.length_take, List.length_drop]
          omega
        obtain ⟨q, hqnd, hqsub⟩ := ih p'.times.length hlen p' rfl
        refine ⟨q, hqnd, fun x hx ↦ ?_⟩
        rcases List.mem_append.mp (hqsub x hx) with h1 | h2
        · exact List.mem_of_mem_take h1
        · exact List.mem_of_mem_drop h2
      · let p' := p.cutLoop hgt hi hij_eq.symm
        have hlen : p'.times.length < n := by
          simp only [p', cutLoop, List.length_append, List.length_take, List.length_drop]
          omega
        obtain ⟨q, hqnd, hqsub⟩ := ih p'.times.length hlen p' rfl
        refine ⟨q, hqnd, fun x hx ↦ ?_⟩
        rcases List.mem_append.mp (hqsub x hx) with h1 | h2
        · exact List.mem_of_mem_take h1
        · exact List.mem_of_mem_drop h2

/-- On a proper directed temporal graph, every non-strict temporal path is already a strict
temporal path. -/
def toStrictOfIsProper (hprop : 𝒢.IsProper) (p : TemporalPath 𝒢 false u v) :
    TemporalPath 𝒢 true u v where
  verts := p.verts
  verts_ne_nil := p.verts_ne_nil
  head_eq := p.head_eq
  getLast_eq := p.getLast_eq
  times := p.times
  length_verts := p.length_verts
  adj_step := p.adj_step
  time_chain := by
    have hpv := p.length_verts
    rw [List.isChain_iff_getElem]
    intro i hi
    have hle : p.times[i] ≤ p.times[i + 1] :=
      List.isChain_iff_getElem.mp p.time_chain i hi
    change p.times[i] < p.times[i + 1]
    refine lt_of_le_of_ne hle fun heq ↦ ?_
    have hadj₁ := p.adj_step i (by omega)
    have hadj₂ := p.adj_step (i + 1) (by omega)
    rw [← heq] at hadj₂
    rcases hprop p.times[i] (p.verts[i + 1]'(by omega)) with hout | hin
    · exact hout _ hadj₂
    · exact hin _ hadj₁

end TemporalPath

end Paths

/-! ### Reachability, Reachability Digraph, and Temporal Connected Components -/

section Reachability

variable {V : Type*}

/-- Vertex `u` reaches vertex `v` in `𝒢` if there exists a temporal path from `u` to `v`. -/
def Reaches (𝒢 : DirectedTemporalGraph V) (strict : Bool) (u v : V) : Prop :=
  Nonempty (TemporalPath 𝒢 strict u v)

/-- Characterization of `DirectedTemporalGraph.Reaches`. -/
theorem reaches_iff (𝒢 : DirectedTemporalGraph V) (strict : Bool) (u v : V) :
    𝒢.Reaches strict u v ↔ Nonempty (TemporalPath 𝒢 strict u v) :=
  Iff.rfl

/-- Vertex `u` reaches vertex `v` internally within `C : Set V` if some temporal path from `u` to
`v` visits only vertices in `C`. -/
def ReachesIn (𝒢 : DirectedTemporalGraph V) (strict : Bool) (C : Set V) (u v : V) : Prop :=
  ∃ p : TemporalPath 𝒢 strict u v, ∀ w ∈ p.verts, w ∈ C

/-- Characterization of `DirectedTemporalGraph.ReachesIn`. -/
theorem reachesIn_iff (𝒢 : DirectedTemporalGraph V) (strict : Bool) (C : Set V) (u v : V) :
    𝒢.ReachesIn strict C u v ↔ ∃ p : TemporalPath 𝒢 strict u v, ∀ w ∈ p.verts, w ∈ C :=
  Iff.rfl

@[simp]
theorem reaches_refl (𝒢 : DirectedTemporalGraph V) (strict : Bool) (u : V) :
    𝒢.Reaches strict u u :=
  ⟨TemporalPath.refl 𝒢 strict u⟩

theorem reachesIn_refl {𝒢 : DirectedTemporalGraph V} {strict : Bool} {C : Set V} {u : V}
    (hu : u ∈ C) : 𝒢.ReachesIn strict C u u :=
  ⟨TemporalPath.refl 𝒢 strict u, fun w hw ↦ by
    simp only [TemporalPath.refl, List.mem_singleton] at hw
    exact hw ▸ hu⟩

theorem ReachesIn.reaches {𝒢 : DirectedTemporalGraph V} {strict : Bool} {C : Set V} {u v : V}
    (h : 𝒢.ReachesIn strict C u v) : 𝒢.Reaches strict u v :=
  let ⟨p, _⟩ := h; ⟨p⟩

theorem reaches_iff_reachesIn_univ (𝒢 : DirectedTemporalGraph V) (strict : Bool) (u v : V) :
    𝒢.Reaches strict u v ↔ 𝒢.ReachesIn strict Set.univ u v :=
  ⟨fun ⟨p⟩ ↦ ⟨p, fun _ _ ↦ Set.mem_univ _⟩, ReachesIn.reaches⟩

theorem Reaches.of_strict {𝒢 : DirectedTemporalGraph V} {u v : V} (h : 𝒢.Reaches true u v)
    (strict : Bool) : 𝒢.Reaches strict u v :=
  let ⟨p⟩ := h; ⟨p.weaken strict⟩

theorem ReachesIn.of_strict {𝒢 : DirectedTemporalGraph V} {C : Set V} {u v : V}
    (h : 𝒢.ReachesIn true C u v) (strict : Bool) : 𝒢.ReachesIn strict C u v :=
  let ⟨p, hp⟩ := h; ⟨p.weaken strict, hp⟩

/-- **Timestamp obstruction lemma**: if every outgoing arc from `u` occurs strictly after `t_max`
and every incoming arc to `v` (`u ≠ v`) occurs at or before `t_max`, then `u` cannot reach `v`. -/
theorem not_reaches_of_out_gt_in {𝒢 : DirectedTemporalGraph V} {strict : Bool} {u v : V}
    (hne : u ≠ v) (t_bound : ℕ)
    (hout : ∀ (t : Fin 𝒢.lifetime) (w : V), (𝒢.snapshot t).Adj u w → t_bound < t.val)
    (hin : ∀ (t : Fin 𝒢.lifetime) (w : V), (𝒢.snapshot t).Adj w v → t.val ≤ t_bound) :
    ¬𝒢.Reaches strict u v := by
  rintro ⟨p⟩
  have hpv := p.length_verts
  have hlen : 0 < p.times.length := by
    by_contra h0
    have h1 : p.verts.length = 1 := by omega
    have hu := p.head_eq
    have hv := p.getLast_eq
    rw [List.head_eq_getElem_zero p.verts_ne_nil] at hu
    rw [List.getLast_eq_getElem p.verts_ne_nil] at hv
    simp only [h1, Nat.sub_self] at hv
    exact hne (hu.symm.trans hv)
  have hv0 : p.verts[0]'(by omega) = u := by
    simpa [List.head_eq_getElem_zero p.verts_ne_nil] using p.head_eq
  have hvr : p.verts[p.times.length]'(by omega) = v := by
    have hlast := List.getLast_eq_getElem p.verts_ne_nil
    rw [p.getLast_eq] at hlast
    simpa [hpv] using hlast.symm
  have hfirst := p.adj_step 0 hlen
  rw [hv0] at hfirst
  have hlast_step := p.adj_step (p.times.length - 1) (by omega)
  have hidx : p.times.length - 1 + 1 = p.times.length := by omega
  simp only [hidx, hvr] at hlast_step
  have ht1 := hout p.times[0] _ hfirst
  have ht2 := hin p.times[p.times.length - 1] _ hlast_step
  have hle : p.times[0].val ≤ p.times[p.times.length - 1].val :=
    p.time_le_of_le (Nat.zero_le _) (by omega)
  omega

/-- On a proper directed temporal graph, non-strict and strict `ReachesIn` coincide. -/
theorem reachesIn_false_iff_true_of_isProper {𝒢 : DirectedTemporalGraph V} (hprop : 𝒢.IsProper)
    (C : Set V) (u v : V) : 𝒢.ReachesIn false C u v ↔ 𝒢.ReachesIn true C u v :=
  ⟨fun ⟨p, hp⟩ ↦ ⟨p.toStrictOfIsProper hprop, hp⟩, fun h ↦ h.of_strict false⟩

/-- On a proper directed temporal graph, non-strict and strict `Reaches` coincide. -/
theorem reaches_false_iff_true_of_isProper {𝒢 : DirectedTemporalGraph V} (hprop : 𝒢.IsProper)
    (u v : V) : 𝒢.Reaches false u v ↔ 𝒢.Reaches true u v := by
  simp_rw [reaches_iff_reachesIn_univ, reachesIn_false_iff_true_of_isProper hprop]

/-- The strict (`strict = true`) or non-strict (`strict = false`) reachability digraph `G_R` of
`𝒢`. -/
def reachabilityDigraph (𝒢 : DirectedTemporalGraph V) (strict : Bool) : Digraph V where
  Adj u v := 𝒢.Reaches strict u v

@[simp]
theorem reachabilityDigraph_adj (𝒢 : DirectedTemporalGraph V) (strict : Bool) (u v : V) :
    (𝒢.reachabilityDigraph strict).Adj u v ↔ 𝒢.Reaches strict u v := by
  rfl

/-- A subset `C : Set V` is an open temporal connected component (open TCC) of `𝒢` if every vertex
of `C` reaches every vertex of `C` in `𝒢`. -/
def IsOpenTCC (𝒢 : DirectedTemporalGraph V) (strict : Bool) (C : Set V) : Prop :=
  ∀ ⦃u : V⦄, u ∈ C → ∀ ⦃v : V⦄, v ∈ C → 𝒢.Reaches strict u v

/-- Characterization of `DirectedTemporalGraph.IsOpenTCC`. -/
theorem isOpenTCC_iff (𝒢 : DirectedTemporalGraph V) (strict : Bool) (C : Set V) :
    𝒢.IsOpenTCC strict C ↔ ∀ ⦃u : V⦄, u ∈ C → ∀ ⦃v : V⦄, v ∈ C → 𝒢.Reaches strict u v :=
  Iff.rfl

/-- A subset `C : Set V` is a closed temporal connected component (closed TCC) of `𝒢` if every
vertex of `C` reaches every vertex of `C` via a temporal path wholly contained in `C`. -/
def IsClosedTCC (𝒢 : DirectedTemporalGraph V) (strict : Bool) (C : Set V) : Prop :=
  ∀ ⦃u : V⦄, u ∈ C → ∀ ⦃v : V⦄, v ∈ C → 𝒢.ReachesIn strict C u v

/-- Characterization of `DirectedTemporalGraph.IsClosedTCC`. -/
theorem isClosedTCC_iff (𝒢 : DirectedTemporalGraph V) (strict : Bool) (C : Set V) :
    𝒢.IsClosedTCC strict C ↔
      ∀ ⦃u : V⦄, u ∈ C → ∀ ⦃v : V⦄, v ∈ C → 𝒢.ReachesIn strict C u v :=
  Iff.rfl

theorem IsClosedTCC.isOpenTCC {𝒢 : DirectedTemporalGraph V} {strict : Bool} {C : Set V}
    (h : 𝒢.IsClosedTCC strict C) : 𝒢.IsOpenTCC strict C :=
  fun _ hu _ hv ↦ (h hu hv).reaches

/-- **Bhadra–Ferreira characterization**: a vertex set `C` is an open temporal connected component
of `𝒢` if and only if `C` is a bidirectional clique in `𝒢.reachabilityDigraph strict`. -/
theorem isOpenTCC_iff_isBidirectionalClique (𝒢 : DirectedTemporalGraph V) (strict : Bool)
    (C : Set V) :
    𝒢.IsOpenTCC strict C ↔ Digraph.IsBidirectionalClique (𝒢.reachabilityDigraph strict) C := by
  rw [Digraph.isBidirectionalClique_iff]
  constructor
  · intro h u hu v hv _
    exact ⟨h hu hv, h hv hu⟩
  · intro h u hu v hv
    by_cases huv : u = v
    · subst huv; exact reaches_refl 𝒢 strict u
    · exact (h hu hv huv).1

theorem isOpenTCC_false_iff_true_of_isProper {𝒢 : DirectedTemporalGraph V} (hprop : 𝒢.IsProper)
    (C : Set V) : 𝒢.IsOpenTCC false C ↔ 𝒢.IsOpenTCC true C := by
  simp only [IsOpenTCC, reaches_false_iff_true_of_isProper hprop]

theorem isClosedTCC_false_iff_true_of_isProper {𝒢 : DirectedTemporalGraph V} (hprop : 𝒢.IsProper)
    (C : Set V) : 𝒢.IsClosedTCC false C ↔ 𝒢.IsClosedTCC true C := by
  simp only [IsClosedTCC, reachesIn_false_iff_true_of_isProper hprop]

end Reachability

end DirectedTemporalGraph

/-! ### Undirected Temporal Graphs -/

/-- A discrete-time undirected temporal graph of lifetime `L` over vertex type `V`, given by a
sequence of `L` snapshot simple graphs on `V`. -/
@[ext]
structure TemporalGraph (V : Type*) where
  /-- Number of discrete time steps (snapshots). -/
  lifetime : ℕ
  /-- Snapshot simple graph at time step `t : Fin lifetime`. -/
  snapshot : Fin lifetime → SimpleGraph V

namespace TemporalGraph

section Basic

variable {V : Type*}

instance instInhabited : Inhabited (TemporalGraph V) :=
  ⟨⟨0, Fin.elim0⟩⟩

/-- Canonical symmetric directed temporal graph associated with an undirected temporal graph `𝒢`. -/
@[expose] def toDirected (𝒢 : TemporalGraph V) : DirectedTemporalGraph V where
  lifetime := 𝒢.lifetime
  snapshot t := ⟨(𝒢.snapshot t).Adj⟩

@[simp]
theorem toDirected_lifetime (𝒢 : TemporalGraph V) : 𝒢.toDirected.lifetime = 𝒢.lifetime := by
  rfl

@[simp]
theorem toDirected_snapshot_adj (𝒢 : TemporalGraph V) (t : Fin 𝒢.lifetime) (u v : V) :
    (𝒢.toDirected.snapshot t).Adj u v ↔ (𝒢.snapshot t).Adj u v := by
  rfl

/-- The underlying static simple graph `⨆ t, G_t` of an undirected temporal graph `𝒢`. -/
def underlyingGraph (𝒢 : TemporalGraph V) : SimpleGraph V :=
  ⨆ t : Fin 𝒢.lifetime, 𝒢.snapshot t

@[simp]
theorem underlyingGraph_adj (𝒢 : TemporalGraph V) (u v : V) :
    𝒢.underlyingGraph.Adj u v ↔ ∃ t : Fin 𝒢.lifetime, (𝒢.snapshot t).Adj u v := by
  simp [underlyingGraph]

/-- An undirected temporal graph is proper if no two distinct incident edges share a snapshot
(equivalently, every vertex has degree at most `1` in each snapshot). -/
def IsProper (𝒢 : TemporalGraph V) : Prop :=
  ∀ t : Fin 𝒢.lifetime, ∀ ⦃u v w : V⦄,
    (𝒢.snapshot t).Adj u v → (𝒢.snapshot t).Adj u w → v = w

/-- Characterization of `TemporalGraph.IsProper`. -/
theorem isProper_iff (𝒢 : TemporalGraph V) :
    𝒢.IsProper ↔ ∀ t : Fin 𝒢.lifetime, ∀ ⦃u v w : V⦄,
      (𝒢.snapshot t).Adj u v → (𝒢.snapshot t).Adj u w → v = w :=
  Iff.rfl

/-- On a finite vertex type, `𝒢.IsProper` holds iff every vertex has degree at most `1` in every
snapshot. -/
theorem isProper_iff_degree_le_one [Fintype V] (𝒢 : TemporalGraph V)
    [∀ t, DecidableRel (𝒢.snapshot t).Adj] :
    𝒢.IsProper ↔ ∀ t : Fin 𝒢.lifetime, ∀ v : V, (𝒢.snapshot t).degree v ≤ 1 := by
  constructor
  · intro h t v
    rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_le_one_iff]
    intro x y hx hy
    rw [SimpleGraph.mem_neighborFinset] at hx hy
    exact h t hx hy
  · intro h t u v w huv huw
    have hle := h t u
    rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_le_one_iff] at hle
    exact hle (((𝒢.snapshot t).mem_neighborFinset u v).mpr huv)
      (((𝒢.snapshot t).mem_neighborFinset u w).mpr huw)

/-- An undirected temporal graph is simple if each edge exists in at most one snapshot. -/
def IsSimple (𝒢 : TemporalGraph V) : Prop :=
  ∀ ⦃t₁ t₂ : Fin 𝒢.lifetime⦄ ⦃u v : V⦄,
    (𝒢.snapshot t₁).Adj u v → (𝒢.snapshot t₂).Adj u v → t₁ = t₂

/-- Characterization of `TemporalGraph.IsSimple`. -/
theorem isSimple_iff (𝒢 : TemporalGraph V) :
    𝒢.IsSimple ↔ ∀ ⦃t₁ t₂ : Fin 𝒢.lifetime⦄ ⦃u v : V⦄,
      (𝒢.snapshot t₁).Adj u v → (𝒢.snapshot t₂).Adj u v → t₁ = t₂ :=
  Iff.rfl

/-- Temporal paths in an undirected temporal graph `𝒢`. -/
abbrev TemporalPath (𝒢 : TemporalGraph V) (strict : Bool) (u v : V) : Type _ :=
  𝒢.toDirected.TemporalPath strict u v

/-- Open temporal reachability in an undirected temporal graph `𝒢`. -/
@[expose] def Reaches (𝒢 : TemporalGraph V) (strict : Bool) (u v : V) : Prop :=
  𝒢.toDirected.Reaches strict u v

/-- Closed (internal to `C`) temporal reachability in an undirected temporal graph `𝒢`. -/
@[expose] def ReachesIn (𝒢 : TemporalGraph V) (strict : Bool) (C : Set V) (u v : V) : Prop :=
  𝒢.toDirected.ReachesIn strict C u v

/-- The reachability digraph `G_R` of an undirected temporal graph `𝒢`. -/
@[expose] def reachabilityDigraph (𝒢 : TemporalGraph V) (strict : Bool) : Digraph V :=
  𝒢.toDirected.reachabilityDigraph strict

@[simp]
theorem reachabilityDigraph_adj (𝒢 : TemporalGraph V) (strict : Bool) (u v : V) :
    (𝒢.reachabilityDigraph strict).Adj u v ↔ 𝒢.Reaches strict u v := by
  rfl

/-- Open temporal connected component in an undirected temporal graph `𝒢`. -/
@[expose] def IsOpenTCC (𝒢 : TemporalGraph V) (strict : Bool) (C : Set V) : Prop :=
  𝒢.toDirected.IsOpenTCC strict C

/-- Closed temporal connected component in an undirected temporal graph `𝒢`. -/
@[expose] def IsClosedTCC (𝒢 : TemporalGraph V) (strict : Bool) (C : Set V) : Prop :=
  𝒢.toDirected.IsClosedTCC strict C

/-- **Bhadra–Ferreira characterization (undirected)**: `C` is an open TCC of `𝒢` iff `C` is a
bidirectional clique in `𝒢.reachabilityDigraph strict`. -/
theorem isOpenTCC_iff_isBidirectionalClique (𝒢 : TemporalGraph V) (strict : Bool) (C : Set V) :
    𝒢.IsOpenTCC strict C ↔ Digraph.IsBidirectionalClique (𝒢.reachabilityDigraph strict) C :=
  𝒢.toDirected.isOpenTCC_iff_isBidirectionalClique strict C

/-- On a proper undirected temporal graph, any duplicate-free (`Nodup`) non-strict temporal path is
already a strict temporal path. -/
def nodupToStrictOfIsProper {𝒢 : TemporalGraph V} (hprop : 𝒢.IsProper) {u v : V}
    (p : 𝒢.TemporalPath false u v) (hnd : p.verts.Nodup) : 𝒢.TemporalPath true u v where
  verts := p.verts
  verts_ne_nil := p.verts_ne_nil
  head_eq := p.head_eq
  getLast_eq := p.getLast_eq
  times := p.times
  length_verts := p.length_verts
  adj_step := p.adj_step
  time_chain := by
    have hpv := p.length_verts
    rw [List.isChain_iff_getElem]
    intro i hi
    have hle : p.times[i] ≤ p.times[i + 1] :=
      List.isChain_iff_getElem.mp p.time_chain i hi
    change p.times[i] < p.times[i + 1]
    refine lt_of_le_of_ne hle fun heq ↦ ?_
    have hadj₁ : (𝒢.snapshot p.times[i]).Adj (p.verts[i]'(by omega))
        (p.verts[i + 1]'(by omega)) := p.adj_step i (by omega)
    have hadj₂ : (𝒢.snapshot p.times[i + 1]).Adj (p.verts[i + 1]'(by omega))
        (p.verts[i + 2]'(by omega)) := p.adj_step (i + 1) (by omega)
    rw [← heq] at hadj₂
    have heq_v : p.verts[i]'(by omega) = p.verts[i + 2]'(by omega) :=
      hprop p.times[i] hadj₁.symm hadj₂
    have hinj := List.nodup_iff_injective_get.mp hnd
    have hfin : (⟨i, by omega⟩ : Fin p.verts.length) = ⟨i + 2, by omega⟩ := hinj heq_v
    simp at hfin

/-- On a proper undirected temporal graph, non-strict and strict `ReachesIn` coincide for every
vertex subset `C`. -/
theorem reachesIn_false_iff_true_of_isProper {𝒢 : TemporalGraph V} (hprop : 𝒢.IsProper)
    (C : Set V) (u v : V) : 𝒢.ReachesIn false C u v ↔ 𝒢.ReachesIn true C u v := by
  refine ⟨fun ⟨p, hp⟩ ↦ ?_, fun h ↦ h.of_strict false⟩
  obtain ⟨q, hqnd, hqsub⟩ := p.exists_nodup
  exact ⟨nodupToStrictOfIsProper hprop q hqnd, fun w hw ↦ hp w (hqsub w hw)⟩

/-- On a proper undirected temporal graph, non-strict and strict `Reaches` coincide. -/
theorem reaches_false_iff_true_of_isProper {𝒢 : TemporalGraph V} (hprop : 𝒢.IsProper)
    (u v : V) : 𝒢.Reaches false u v ↔ 𝒢.Reaches true u v := by
  simp_rw [Reaches, DirectedTemporalGraph.reaches_iff_reachesIn_univ]
  exact reachesIn_false_iff_true_of_isProper hprop Set.univ u v

/-- On a proper undirected temporal graph, non-strict and strict open TCCs coincide. -/
theorem isOpenTCC_false_iff_true_of_isProper {𝒢 : TemporalGraph V} (hprop : 𝒢.IsProper)
    (C : Set V) : 𝒢.IsOpenTCC false C ↔ 𝒢.IsOpenTCC true C := by
  have hr : ∀ u v, 𝒢.toDirected.Reaches false u v ↔ 𝒢.toDirected.Reaches true u v :=
    reaches_false_iff_true_of_isProper hprop
  simp only [IsOpenTCC, DirectedTemporalGraph.IsOpenTCC, hr]

/-- On a proper undirected temporal graph, non-strict and strict closed TCCs coincide. -/
theorem isClosedTCC_false_iff_true_of_isProper {𝒢 : TemporalGraph V} (hprop : 𝒢.IsProper)
    (C : Set V) : 𝒢.IsClosedTCC false C ↔ 𝒢.IsClosedTCC true C := by
  have hr : ∀ u v, 𝒢.toDirected.ReachesIn false C u v ↔ 𝒢.toDirected.ReachesIn true C u v :=
    reachesIn_false_iff_true_of_isProper hprop C
  simp only [IsClosedTCC, DirectedTemporalGraph.IsClosedTCC, hr]

end Basic

/-! ### Private Non-Vacuity Witnesses -/

private def twoStepLine : TemporalGraph (Fin 3) where
  lifetime := 2
  snapshot t :=
    if t.val = 0 then SimpleGraph.fromRel (fun a b ↦ a = 0 ∧ b = 1)
    else SimpleGraph.fromRel (fun a b ↦ a = 1 ∧ b = 2)

private example :
    twoStepLine.IsProper ∧ twoStepLine.Reaches true 0 2 ∧ ¬twoStepLine.Reaches false 2 0 := by
  refine ⟨?_, ?_, ?_⟩
  · intro t u v w huv huw
    dsimp only [twoStepLine] at huv huw
    split_ifs at huv huw <;> simp only [SimpleGraph.fromRel_adj] at huv huw <;> omega
  · have h01 : (twoStepLine.toDirected.snapshot ⟨0, by decide⟩).Adj 0 1 := by
      change (twoStepLine.snapshot ⟨0, by decide⟩).Adj 0 1
      simp [twoStepLine, SimpleGraph.fromRel_adj]
    have h12 : (twoStepLine.toDirected.snapshot ⟨1, by decide⟩).Adj 1 2 := by
      change (twoStepLine.snapshot ⟨1, by decide⟩).Adj 1 2
      simp [twoStepLine, SimpleGraph.fromRel_adj]
    exact ⟨(DirectedTemporalGraph.TemporalPath.single true ⟨0, by decide⟩ h01).append
      (DirectedTemporalGraph.TemporalPath.single true ⟨1, by decide⟩ h12)
      (fun _ _ ↦ by simp [DirectedTemporalGraph.TimeRel])⟩
  · apply DirectedTemporalGraph.not_reaches_of_out_gt_in (by decide) 0
    · intro t w hadj
      change (twoStepLine.snapshot ⟨t.val, t.isLt⟩).Adj 2 w at hadj
      dsimp only [twoStepLine] at hadj
      split_ifs at hadj with ht <;> simp only [SimpleGraph.fromRel_adj] at hadj <;> omega
    · intro t w hadj
      change (twoStepLine.snapshot ⟨t.val, t.isLt⟩).Adj w 0 at hadj
      dsimp only [twoStepLine] at hadj
      split_ifs at hadj with ht <;> simp only [SimpleGraph.fromRel_adj] at hadj <;> omega

end TemporalGraph

end PaperLib
