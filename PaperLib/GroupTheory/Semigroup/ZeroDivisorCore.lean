/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.Semigroup.ZeroDivisor

/-!
# Cycle Core and Degree-One Leaves in Semigroup Zero-Divisor Graphs

This module proves the DeMeyer–DeMeyer cycle-core decomposition and degree-one pendant-leaf
structure for the zero-divisor graph `Semigroup.zeroDivisorGraph S` of an arbitrary commutative
semigroup with zero `S` (`[SemigroupWithZero S] [IsMulCommutative S]`, without finiteness
assumptions):

1. **Every cycle edge and every core edge lies on a $3$- or $4$-cycle**: strong induction on cycle
   length shortens any simple cycle of length $\ge 5$ containing a fixed edge $s(u, v)$ into a
   simple $3$- or $4$-cycle containing $s(u, v)$, and every induced edge of
   `(Semigroup.zeroDivisorGraph S).core` likewise belongs to a simple $3$- or $4$-cycle.
   Consequently, `(Semigroup.zeroDivisorGraph S).core` is a union of triangles ($3$-cycles) and
   quadrilaterals ($4$-cycles) on both vertices and edges.
2. **Non-core vertices are pendant leaves**: if `G.coreSet.Nonempty`, then any vertex
   `a ∉ G.coreSet` has singleton neighborhood `G.neighborSet a = {b}` for a unique vertex
   `b ∈ G.coreSet`, so `Nat.card (G.neighborSet a) = 1` (and `G.degree a = 1` whenever
   `[Fintype (G.neighborSet a)]`).
3. **Concrete examples**:
   - In `Semigroup.zeroDivisorGraph (Semigroup.InfSemigroup (Set (Fin 3)))`, the atoms `{i}`
     form a triangle inside `coreSet`, while the coatom `{0, 1}` lies outside `coreSet` and has
     degree `1` with unique neighbor `{2}`.
   - In `Semigroup.zeroDivisorGraph (Semigroup.InfSemigroup (Set (Fin 2)))`, `coreSet = ∅`
     (demonstrating necessity of `coreSet.Nonempty`).
   - In the strictly non-unital semigroup `Semigroup.NonUnitalPowerset (Fin 3)`, `coreSet` is
     nonempty and non-core vertices have degree `1`.

## Main results

* `Semigroup.exists_triangle_or_fourCycle_of_mem_edges_isCycle`,
  `Semigroup.exists_triangle_or_fourCycle_of_mem_coreSet`,
  `Semigroup.mem_coreSet_iff_exists_triangle_or_fourCycle`,
  `Semigroup.mem_coreSet_iff_triangle_or_four_cycle_vertices`,
  `Semigroup.coreSet_eq_biUnion_triangle_or_fourCycle`: cycle-edge and vertex-level
  characterization of `coreSet` via $3$- and $4$-cycles.
* `Semigroup.exists_triangle_or_fourCycle_of_core_adj`,
  `Semigroup.core_adj_iff_exists_triangle_or_fourCycle`: characterization of induced edges of
  `core` via $3$- and $4$-cycles.
* `Semigroup.notMem_coreSet_of_neighborSet_subset_singleton`,
  `Semigroup.neighborSet_eq_singleton_of_adj_coreSet_of_notMem_coreSet`,
  `Semigroup.existsUnique_adj_coreSet_of_notMem_coreSet`,
  `Semigroup.existsUnique_adj_of_notMem_coreSet`,
  `Semigroup.natCard_neighborSet_eq_one_of_notMem_coreSet`,
  `Semigroup.degree_eq_one_of_notMem_coreSet`: pendant degree-one leaf structure outside
  `coreSet`.
* `Semigroup.InfSemigroup.finThree_coreSet_and_degree_one_witness`,
  `Semigroup.InfSemigroup.finTwo_coreSet_eq_empty`,
  `Semigroup.nonUnitalFinThree_coreSet_and_degree_one_witness`: finite and non-unital examples.

## References

* F. DeMeyer and L. DeMeyer, *Zero-divisor graphs of semigroups*, J. Algebra **283** (2005),
  190–198, doi:10.1016/j.jalgebra.2004.08.028.
* F. R. DeMeyer, T. McKenzie, and K. Schneider, *The zero-divisor graph of a commutative
  semigroup*, Semigroup Forum **65** (2002), 206–214, doi:10.1007/s002330010128.
* R. Diestel, *Graph Theory* (2025), 6th ed., Graduate Texts in Mathematics **173**, Springer,
  Ch. 1, doi:10.1007/978-3-662-70107-2.
* J. M. Howie, *Fundamentals of Semigroup Theory* (1995), London Mathematical Society Monographs,
  New Series **12**, Oxford University Press, Ch. 1, ISBN 0-19-851194-9.
* Anagha Khiste, Ganesh Tarte, Vinayak Joshi, *A Proof of the Conjecture on complemented
  zero-divisor graphs of semigroups*, arXiv:2604.15535 (2026) (source licensed under CC BY 4.0).

## Tags

semigroup, zero-divisor graph, cycle core, pendant leaf
-/

public section

namespace Semigroup

section CoreDecomposition

variable {S : Type*} [SemigroupWithZero S] [IsMulCommutative S]

private lemma isCycle_triangle {V : Type*} {G : SimpleGraph V} {u v w : V}
    (huv : G.Adj u v) (hvw : G.Adj v w) (hwu : G.Adj w u) :
    (SimpleGraph.Walk.cons huv (SimpleGraph.Walk.cons hvw
      (SimpleGraph.Walk.cons hwu .nil))).IsCycle := by
  rw [SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length]
  refine ⟨?_, by simp⟩
  rw [SimpleGraph.Walk.isPath_def]
  simp [hvw.ne, hwu.ne, huv.ne.symm]

private lemma isCycle_four {V : Type*} {G : SimpleGraph V} {u₁ u₂ u₃ u₄ : V}
    (h13 : u₁ ≠ u₃) (h24 : u₂ ≠ u₄)
    (h12 : G.Adj u₁ u₂) (h23 : G.Adj u₂ u₃) (h34 : G.Adj u₃ u₄) (h41 : G.Adj u₄ u₁) :
    (SimpleGraph.Walk.cons h12 (SimpleGraph.Walk.cons h23
      (SimpleGraph.Walk.cons h34 (SimpleGraph.Walk.cons h41 .nil)))).IsCycle := by
  rw [SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length]
  refine ⟨?_, by simp⟩
  rw [SimpleGraph.Walk.isPath_def]
  simp [h23.ne, h24, h12.ne.symm, h34.ne, h13.symm, h41.ne]

private lemma cycle_shorten_eq_start {n : ℕ}
    {u v y w₃ z z' : Semigroup.nonZeroZeroDivisors S}
    (huv : (Semigroup.zeroDivisorGraph S).Adj u v)
    (hvy : (Semigroup.zeroDivisorGraph S).Adj v y)
    (hyw₃ : (Semigroup.zeroDivisorGraph S).Adj y w₃)
    (hzz' : (Semigroup.zeroDivisorGraph S).Adj z z')
    {q : (Semigroup.zeroDivisorGraph S).Walk z' w₃}
    (hnod : (v :: y :: (q.support.reverse ++ [z, u])).Nodup)
    (hlen_q : q.length + 5 = n)
    (huz' : u ≠ z') (hc_val : y.val * z.val = u.val) :
    ∃ (p' : (Semigroup.zeroDivisorGraph S).Walk v u),
      (SimpleGraph.Walk.cons huv p').IsCycle ∧ (SimpleGraph.Walk.cons huv p').length = n - 1 := by
  have hu_z' : u.val * z'.val = 0 := by
    have hzz'0 : z.val * z'.val = 0 := (zeroDivisorGraph_adj.mp hzz').2
    rw [← hc_val, mul_assoc, hzz'0, mul_zero]
  have hz'u : (Semigroup.zeroDivisorGraph S).Adj z' u :=
    ⟨huz'.symm, mul_comm' u.val z'.val ▸ hu_z'⟩
  let q' : (Semigroup.zeroDivisorGraph S).Walk w₃ u :=
    (SimpleGraph.Walk.cons hz'u.symm q).reverse
  let p' : (Semigroup.zeroDivisorGraph S).Walk v u :=
    SimpleGraph.Walk.cons hvy (SimpleGraph.Walk.cons hyw₃ q')
  refine ⟨p', ?_, ?_⟩
  · rw [SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length]
    refine ⟨?_, ?_⟩
    · rw [SimpleGraph.Walk.isPath_def]
      have hsub :
          (SimpleGraph.Walk.cons huv p').tail.support.Sublist
            (v :: y :: (q.support.reverse ++ [z, u])) := by
        dsimp [p', q']
        rw [SimpleGraph.Walk.tail_cons, SimpleGraph.Walk.support_copy,
          SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_cons,
          SimpleGraph.Walk.support_reverse, SimpleGraph.Walk.support_cons, List.reverse_cons]
        exact List.Sublist.cons_cons v (List.Sublist.cons_cons y
          (List.Sublist.append (List.Sublist.refl _)
            (List.Sublist.cons z (List.Sublist.refl _))))
      exact hnod.sublist hsub
    · dsimp [p', q']
      rw [SimpleGraph.Walk.length_reverse, SimpleGraph.Walk.length_cons]
      omega
  · dsimp [p', q']
    rw [SimpleGraph.Walk.length_reverse, SimpleGraph.Walk.length_cons]
    omega

private lemma cycle_shorten_eq_snd {n : ℕ} (hn5 : 5 ≤ n)
    {u v y w₃ : Semigroup.nonZeroZeroDivisors S}
    (huv : (Semigroup.zeroDivisorGraph S).Adj u v)
    (hvy : (Semigroup.zeroDivisorGraph S).Adj v y)
    (hyw₃ : (Semigroup.zeroDivisorGraph S).Adj y w₃)
    {p₂ : (Semigroup.zeroDivisorGraph S).Walk w₃ u}
    (hw : (SimpleGraph.Walk.cons huv
      (SimpleGraph.Walk.cons hvy (SimpleGraph.Walk.cons hyw₃ p₂))).IsCycle)
    (hp₂_len : p₂.length + 3 = n) (hvw₃ : v ≠ w₃)
    (hvw₃_mul : v.val * w₃.val = 0) :
    ∃ (p' : (Semigroup.zeroDivisorGraph S).Walk v u),
      (SimpleGraph.Walk.cons huv p').IsCycle ∧ (SimpleGraph.Walk.cons huv p').length = n - 1 := by
  have hvw₃_adj : (Semigroup.zeroDivisorGraph S).Adj v w₃ := ⟨hvw₃, hvw₃_mul⟩
  let p' : (Semigroup.zeroDivisorGraph S).Walk v u := SimpleGraph.Walk.cons hvw₃_adj p₂
  refine ⟨p', ?_, by dsimp [p']; omega⟩
  rw [SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length]
  refine ⟨?_, by dsimp [p']; omega⟩
  rw [SimpleGraph.Walk.isPath_def]
  have hnod_p' : (v :: p₂.support).Nodup := by
    have hsub : (v :: p₂.support).Sublist (v :: y :: p₂.support) :=
      List.Sublist.cons_cons v (List.Sublist.cons y (List.Sublist.refl _))
    have hnod1 := hw.support_nodup
    rw [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_cons,
      SimpleGraph.Walk.support_cons, List.tail_cons] at hnod1
    exact hnod1.sublist hsub
  simpa [p', SimpleGraph.Walk.tail_cons, SimpleGraph.Walk.support_cons] using hnod_p'

private lemma triangle_or_fourCycle_of_cons_isCycle :
    ∀ (n : ℕ) {u v : Semigroup.nonZeroZeroDivisors S}
      (huv : (Semigroup.zeroDivisorGraph S).Adj u v)
      (p : (Semigroup.zeroDivisorGraph S).Walk v u),
      (SimpleGraph.Walk.cons huv p).IsCycle →
      (SimpleGraph.Walk.cons huv p).length = n →
      ∃ w' : (Semigroup.zeroDivisorGraph S).Walk u u,
        w'.IsCycle ∧ (w'.length = 3 ∨ w'.length = 4) ∧ s(u, v) ∈ w'.edges := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro u v huv p hw hlen
    -- Step 1: handle cycles already of length 3 or 4, and decompose length >= 5.
    have hn3 : 3 ≤ n := hlen ▸ hw.three_le_length
    by_cases hn34 : n = 3 ∨ n = 4
    · exact ⟨SimpleGraph.Walk.cons huv p, hw, hlen ▸ hn34, by simp⟩
    have hn5 : 5 ≤ n := by omega
    cases p with
    | nil =>
      simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at hlen
      omega
    | cons hvy p₁ =>
      rename_i y
      cases p₁ with
      | nil =>
        simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at hlen
        omega
      | cons hyw₃ p₂ =>
        rename_i w₃
        have hp₂_len : p₂.length + 3 = n := by simpa [SimpleGraph.Walk.length_cons] using hlen
        have hp₂_rev_len : 2 ≤ p₂.reverse.length := by
          rw [SimpleGraph.Walk.length_reverse]
          omega
        cases hrev : p₂.reverse with
        | nil => simp [hrev] at hp₂_rev_len
        | cons huz q₁ =>
          rename_i z
          cases q₁ with
          | nil => simp [hrev] at hp₂_rev_len
          | cons hzz' q =>
            rename_i z'
            have hp₂_eq :
                p₂ = (SimpleGraph.Walk.cons huz (SimpleGraph.Walk.cons hzz' q)).reverse := by
              rw [← hrev, SimpleGraph.Walk.reverse_reverse]
            -- Step 2: extract pairwise distinctness of `(u, v, y, w₃, ..., z', z)` from nodup.
            have hnod : (v :: y :: (q.support.reverse ++ [z, u])).Nodup := by
              have hnod0 := hw.support_nodup
              rw [SimpleGraph.Walk.support_cons, List.tail_cons, SimpleGraph.Walk.support_cons,
                SimpleGraph.Walk.support_cons, hp₂_eq, SimpleGraph.Walk.support_reverse,
                SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_cons,
                List.reverse_cons, List.reverse_cons, List.append_assoc] at hnod0
              simpa using hnod0
            have hnod_tail : (y :: (q.support.reverse ++ [z, u])).Nodup :=
              (List.nodup_cons.mp hnod).2
            have hv_not : v ∉ y :: (q.support.reverse ++ [z, u]) :=
              (List.nodup_cons.mp hnod).1
            have hy_not : y ∉ q.support.reverse ++ [z, u] :=
              (List.nodup_cons.mp hnod_tail).1
            have hnod_rest : (q.support.reverse ++ [z, u]).Nodup :=
              (List.nodup_cons.mp hnod_tail).2
            have hw₃_mem : w₃ ∈ q.support.reverse :=
              List.mem_reverse.mpr q.end_mem_support
            have hz'_mem : z' ∈ q.support.reverse :=
              List.mem_reverse.mpr q.start_mem_support
            have hyz : y ≠ z := fun h ↦ hy_not (h ▸ by simp)
            have hyu : y ≠ u := fun h ↦ hy_not (h ▸ by simp)
            have hvz : v ≠ z := fun h ↦ hv_not (h ▸ by simp)
            have hvw₃ : v ≠ w₃ := fun h ↦ hv_not <| by
              have hm : w₃ ∈ y :: (q.support.reverse ++ [z, u]) :=
                List.mem_cons_of_mem y (List.mem_append_left _ hw₃_mem)
              rwa [h]
            have huz' : u ≠ z' := fun h ↦
              List.disjoint_of_nodup_append hnod_rest hz'_mem (h ▸ by simp)
            -- Step 3: case split on `y * z = 0` vs `y * z ≠ 0`.
            rcases eq_or_ne (y.val * z.val) 0 with hyz0 | hyz_ne0
            · have hyz_adj : (Semigroup.zeroDivisorGraph S).Adj y z := ⟨hyz, hyz0⟩
              refine ⟨SimpleGraph.Walk.cons huv (SimpleGraph.Walk.cons hvy
                (SimpleGraph.Walk.cons hyz_adj (SimpleGraph.Walk.cons huz.symm .nil))),
                isCycle_four hyu.symm hvz huv hvy hyz_adj huz.symm, Or.inr rfl, by simp⟩
            · have hcz_u : (y.val * z.val) * u.val = 0 := by
                have hzu0 : z.val * u.val = 0 := (zeroDivisorGraph_adj.mp huz.symm).2
                rw [mul_assoc, hzu0, mul_zero]
              have hcz_v : (y.val * z.val) * v.val = 0 := by
                have hyv0 : y.val * v.val = 0 := (zeroDivisorGraph_adj.mp hvy.symm).2
                rw [mul_comm' (y.val * z.val) v.val, ← mul_assoc, mul_comm' v.val y.val, hyv0,
                    zero_mul]
              let c : Semigroup.nonZeroZeroDivisors S :=
                ⟨y.val * z.val, mem_nonZeroZeroDivisors_of_mul_eq_zero hyz_ne0 u.property.1 hcz_u⟩
              by_cases hcu : c = u
              · have hlen_q : q.length + 5 = n := by
                  have hp₂_len' : p₂.length = 2 + q.length := by
                    rw [hp₂_eq, SimpleGraph.Walk.length_reverse]
                    simp only [SimpleGraph.Walk.length_cons]
                    omega
                  omega
                obtain ⟨p', hw'_cyc, hw'_len⟩ := cycle_shorten_eq_start
                  huv hvy hyw₃ hzz' hnod hlen_q huz' (congrArg Subtype.val hcu)
                exact ih (n - 1) (by omega) huv p' hw'_cyc hw'_len
              · by_cases hcv : c = v
                · have hvw₃_mul : v.val * w₃.val = 0 := by
                    have hcv_val : c.val = v.val := congrArg Subtype.val hcv
                    have hyw₃0 : y.val * w₃.val = 0 := (zeroDivisorGraph_adj.mp hyw₃).2
                    rw [← hcv_val]
                    change (y.val * z.val) * w₃.val = 0
                    rw [mul_comm' y.val z.val, mul_assoc, hyw₃0, mul_zero]
                  obtain ⟨p', hw'_cyc, hw'_len⟩ := cycle_shorten_eq_snd
                    hn5 huv hvy hyw₃ hw hp₂_len hvw₃ hvw₃_mul
                  exact ih (n - 1) (by omega) huv p' hw'_cyc hw'_len
                · have hvc : (Semigroup.zeroDivisorGraph S).Adj v c :=
                    ⟨Ne.symm hcv, mul_comm' c.val v.val ▸ hcz_v⟩
                  have hcu_adj : (Semigroup.zeroDivisorGraph S).Adj c u := ⟨hcu, hcz_u⟩
                  refine ⟨SimpleGraph.Walk.cons huv (SimpleGraph.Walk.cons hvc
                    (SimpleGraph.Walk.cons hcu_adj .nil)),
                    isCycle_triangle huv hvc hcu_adj, Or.inl rfl, by simp⟩

variable (S) in
/-- **DeMeyer–DeMeyer Cycle-Edge Reduction**: in the zero-divisor graph of any commutative
semigroup with zero `S`, every edge of any simple cycle belongs to a simple $3$-cycle or
$4$-cycle. -/
theorem exists_triangle_or_fourCycle_of_mem_edges_isCycle
    {x u v : Semigroup.nonZeroZeroDivisors S}
    {w : (Semigroup.zeroDivisorGraph S).Walk x x} (hw : w.IsCycle)
    (hedge : s(u, v) ∈ w.edges) :
    ∃ w' : (Semigroup.zeroDivisorGraph S).Walk u u,
      w'.IsCycle ∧ (w'.length = 3 ∨ w'.length = 4) ∧ s(u, v) ∈ w'.edges := by
  classical
  have hu_mem : u ∈ w.support := SimpleGraph.Walk.fst_mem_support_of_mem_edges w hedge
  let w₁ : (Semigroup.zeroDivisorGraph S).Walk u u := w.rotate u hu_mem
  have hw₁ : w₁.IsCycle := hw.rotate hu_mem
  have hedge₁ : s(u, v) ∈ w₁.edges := (SimpleGraph.Walk.rotate_edges w u hu_mem).mem_iff.mpr hedge
  have hdrop : w₁.dropLast.IsPath :=
    (SimpleGraph.Walk.isCycle_iff_isPath_dropLast_and_le_length.mp hw₁).1
  rcases hdrop.eq_snd_or_eq_penultimate_of_start_mem_edges hedge₁ with hv | hv
  · cases hw_eq : w₁ with
    | nil => exact absurd hw_eq hw₁.ne_nil
    | cons hadj p =>
      rw [hw_eq, SimpleGraph.Walk.snd_cons] at hv
      rw [hw_eq] at hw₁
      subst hv
      exact triangle_or_fourCycle_of_cons_isCycle
        (SimpleGraph.Walk.cons hadj p).length hadj p hw₁ rfl
  · let w₂ : (Semigroup.zeroDivisorGraph S).Walk u u := w₁.reverse
    have hw₂ : w₂.IsCycle := hw₁.reverse
    have hv₂ : v = w₂.snd := by
      dsimp [w₂]
      rw [SimpleGraph.Walk.snd_reverse]
      exact hv
    cases hw_eq : w₂ with
    | nil => exact absurd hw_eq hw₂.ne_nil
    | cons hadj p =>
      rw [hw_eq, SimpleGraph.Walk.snd_cons] at hv₂
      rw [hw_eq] at hw₂
      subst hv₂
      exact triangle_or_fourCycle_of_cons_isCycle
        (SimpleGraph.Walk.cons hadj p).length hadj p hw₂ rfl

variable (S) in
/-- Every vertex in `coreSet (Semigroup.zeroDivisorGraph S)` lies on a $3$- or $4$-cycle. -/
theorem exists_triangle_or_fourCycle_of_mem_coreSet
    {u : Semigroup.nonZeroZeroDivisors S}
    (hu : u ∈ (Semigroup.zeroDivisorGraph S).coreSet) :
    ∃ w : (Semigroup.zeroDivisorGraph S).Walk u u,
      w.IsCycle ∧ (w.length = 3 ∨ w.length = 4) := by
  obtain ⟨w₀, hw₀⟩ := hu
  have hmem : s(u, w₀.snd) ∈ w₀.edges :=
    SimpleGraph.Walk.mk_start_snd_mem_edges hw₀.not_nil
  obtain ⟨w', hw', hlen, -⟩ := exists_triangle_or_fourCycle_of_mem_edges_isCycle S hw₀ hmem
  exact ⟨w', hw', hlen⟩

variable (S) in
/-- Characterization of `coreSet (Semigroup.zeroDivisorGraph S)` via $3$- and $4$-cycles. -/
theorem mem_coreSet_iff_exists_triangle_or_fourCycle
    {u : Semigroup.nonZeroZeroDivisors S} :
    u ∈ (Semigroup.zeroDivisorGraph S).coreSet ↔
      ∃ w : (Semigroup.zeroDivisorGraph S).Walk u u,
        w.IsCycle ∧ (w.length = 3 ∨ w.length = 4) :=
  ⟨exists_triangle_or_fourCycle_of_mem_coreSet S, fun ⟨w, hw, _⟩ ↦ ⟨w, hw⟩⟩

variable (S) in
/-- Vertex-level characterization of `coreSet (Semigroup.zeroDivisorGraph S)`: a vertex belongs to
the core iff it lies in a triangle or quadrilateral. -/
theorem mem_coreSet_iff_triangle_or_four_cycle_vertices
    {u : Semigroup.nonZeroZeroDivisors S} :
    u ∈ (Semigroup.zeroDivisorGraph S).coreSet ↔
      (∃ v z, (Semigroup.zeroDivisorGraph S).Adj u v ∧
        (Semigroup.zeroDivisorGraph S).Adj v z ∧
        (Semigroup.zeroDivisorGraph S).Adj z u) ∨
      (∃ u₁ u₂ u₃, u ≠ u₂ ∧ u₁ ≠ u₃ ∧
        (Semigroup.zeroDivisorGraph S).Adj u u₁ ∧
        (Semigroup.zeroDivisorGraph S).Adj u₁ u₂ ∧
        (Semigroup.zeroDivisorGraph S).Adj u₂ u₃ ∧
        (Semigroup.zeroDivisorGraph S).Adj u₃ u) := by
  refine ⟨fun hu ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨w, hw, h3 | h4⟩ := exists_triangle_or_fourCycle_of_mem_coreSet S hu
    · cases w with
      | nil => simp at h3
      | cons h₁ p₁ =>
        cases p₁ with
        | nil => simp at h3
        | cons h₂ p₂ =>
          cases p₂ with
          | nil => simp at h3
          | cons h₃ p₃ =>
            cases p₃ with
            | nil => exact Or.inl ⟨_, _, h₁, h₂, h₃⟩
            | cons _ _ => simp at h3
    · cases w with
      | nil => simp at h4
      | cons h₁ p₁ =>
        cases p₁ with
        | nil => simp at h4
        | cons h₂ p₂ =>
          cases p₂ with
          | nil => simp at h4
          | cons h₃ p₃ =>
            cases p₃ with
            | nil => simp at h4
            | cons h₄ p₄ =>
              cases p₄ with
              | cons _ _ => simp at h4
              | nil =>
                have hnod := hw.support_nodup
                simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
                  List.tail_cons, List.nodup_cons, List.mem_cons, List.not_mem_nil,
                  or_false, not_or] at hnod
                exact Or.inr ⟨_, _, _, Ne.symm hnod.2.1.2, hnod.1.2.1, h₁, h₂, h₃, h₄⟩
  · rcases h with ⟨v, z, huv, hvz, hzu⟩ | ⟨u₁, u₂, u₃, h02, h13, h01, h12, h23, h30⟩
    · exact SimpleGraph.mem_coreSet_of_triangle huv hvz hzu
    · exact SimpleGraph.mem_coreSet_of_four_cycle h02 h13 h01 h12 h23 h30

variable (S) in
/-- **DeMeyer–DeMeyer Cycle-Core Union Theorem**: `coreSet` of `Semigroup.zeroDivisorGraph S`
equals the union of the vertex supports of all $3$- and $4$-cycles. -/
theorem coreSet_eq_biUnion_triangle_or_fourCycle :
    (Semigroup.zeroDivisorGraph S).coreSet =
      ⋃ (u : Semigroup.nonZeroZeroDivisors S)
        (w : (Semigroup.zeroDivisorGraph S).Walk u u)
        (_ : w.IsCycle ∧ (w.length = 3 ∨ w.length = 4)),
        {v | v ∈ w.support} := by
  ext a
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
  refine ⟨fun ha ↦ ?_, fun ⟨u, w, ⟨hw, _⟩, ha⟩ ↦
    SimpleGraph.mem_coreSet_of_isCycle_of_mem_support hw ha⟩
  obtain ⟨w, hw, hlen⟩ := exists_triangle_or_fourCycle_of_mem_coreSet S ha
  exact ⟨a, w, ⟨hw, hlen⟩, SimpleGraph.Walk.start_mem_support w⟩

private lemma exists_cycle_two_step_from_coreSet
    {c₀ : Semigroup.nonZeroZeroDivisors S}
    (hc₀ : c₀ ∈ (Semigroup.zeroDivisorGraph S).coreSet) :
    ∃ (w : (Semigroup.zeroDivisorGraph S).Walk c₀ c₀)
      (c₁ c₂ : Semigroup.nonZeroZeroDivisors S),
      w.IsCycle ∧ (w.length = 3 ∨ w.length = 4) ∧
      c₁ ∈ (Semigroup.zeroDivisorGraph S).coreSet ∧
      c₂ ∈ (Semigroup.zeroDivisorGraph S).coreSet ∧
      c₀ ≠ c₂ ∧
      (Semigroup.zeroDivisorGraph S).Adj c₀ c₁ ∧
      (Semigroup.zeroDivisorGraph S).Adj c₁ c₂ ∧
      s(c₀, c₁) ∈ w.edges := by
  obtain ⟨w, hw, h34⟩ := exists_triangle_or_fourCycle_of_mem_coreSet S hc₀
  cases w with
  | nil => simp at h34
  | cons h₁ p₁ =>
    rename_i c₁
    cases p₁ with
    | nil => simp at h34
    | cons h₂ p₂ =>
      rename_i c₂
      have hc₁ : c₁ ∈ (Semigroup.zeroDivisorGraph S).coreSet :=
        SimpleGraph.mem_coreSet_of_isCycle_of_mem_support hw (by simp)
      have hc₂ : c₂ ∈ (Semigroup.zeroDivisorGraph S).coreSet :=
        SimpleGraph.mem_coreSet_of_isCycle_of_mem_support hw (by simp)
      have h02 : c₀ ≠ c₂ := by
        have hlen : 3 ≤ (SimpleGraph.Walk.cons h₁ (SimpleGraph.Walk.cons h₂ p₂)).length :=
          hw.three_le_length
        cases p₂ with
        | nil => simp at hlen
        | cons h₃ p₃ =>
          have hnod := hw.support_nodup
          rw [SimpleGraph.Walk.support_cons, List.tail_cons,
            SimpleGraph.Walk.support_cons] at hnod
          have hc₂_not : c₂ ∉ p₃.support :=
            (List.nodup_cons.mp (List.nodup_cons.mp hnod).2).1
          intro heq
          exact hc₂_not (heq ▸ SimpleGraph.Walk.end_mem_support p₃)
      exact ⟨SimpleGraph.Walk.cons h₁ (SimpleGraph.Walk.cons h₂ p₂), c₁, c₂,
        hw, h34, hc₁, hc₂, h02, h₁, h₂, by simp⟩

private lemma exists_two_step_from_coreSet
    {c₀ : Semigroup.nonZeroZeroDivisors S}
    (hc₀ : c₀ ∈ (Semigroup.zeroDivisorGraph S).coreSet) :
    ∃ c₁ c₂ : Semigroup.nonZeroZeroDivisors S,
      c₁ ∈ (Semigroup.zeroDivisorGraph S).coreSet ∧
      c₂ ∈ (Semigroup.zeroDivisorGraph S).coreSet ∧
      c₀ ≠ c₂ ∧
      (Semigroup.zeroDivisorGraph S).Adj c₀ c₁ ∧
      (Semigroup.zeroDivisorGraph S).Adj c₁ c₂ := by
  obtain ⟨_, c₁, c₂, _, _, hc₁, hc₂, h02, h₁, h₂, _⟩ := exists_cycle_two_step_from_coreSet hc₀
  exact ⟨c₁, c₂, hc₁, hc₂, h02, h₁, h₂⟩

variable (S) in
/-- Every induced edge of `(Semigroup.zeroDivisorGraph S).core` belongs to a simple $3$-cycle
or $4$-cycle in `Semigroup.zeroDivisorGraph S`. -/
theorem exists_triangle_or_fourCycle_of_core_adj
    {u v : (Semigroup.zeroDivisorGraph S).coreSet}
    (huv : (Semigroup.zeroDivisorGraph S).core.Adj u v) :
    ∃ w : (Semigroup.zeroDivisorGraph S).Walk u.val u.val,
      w.IsCycle ∧ (w.length = 3 ∨ w.length = 4) ∧ s(u.val, v.val) ∈ w.edges := by
  classical
  have huv' : (Semigroup.zeroDivisorGraph S).Adj u.val v.val := huv
  -- Step 1: Extract two-step cycle starts from `u` and `v`.
  obtain ⟨wu, u₁, u₂, hwu, hlu, _, _, hu02, hu01, hu12, huedge⟩ :=
    exists_cycle_two_step_from_coreSet u.property
  obtain ⟨wv, v₁, v₂, hwv, hlv, _, _, hv02, hv01, hv12, hvedge⟩ :=
    exists_cycle_two_step_from_coreSet v.property
  -- Step 2: Handle degenerate overlaps among `{u, v, u₁, v₁}` or `u₁ * v₁ = 0`.
  by_cases hu1v : u₁ = v.val
  · exact ⟨wu, hwu, hlu, hu1v ▸ huedge⟩
  by_cases hv1u : v₁ = u.val
  · have hmem : u.val ∈ wv.support := hv1u ▸ SimpleGraph.Walk.snd_mem_support_of_mem_edges _ hvedge
    refine ⟨wv.rotate u.val hmem, hwv.rotate hmem, ?_, ?_⟩
    · simpa only [SimpleGraph.Walk.length_rotate] using hlv
    · rw [(SimpleGraph.Walk.rotate_edges wv u.val hmem).mem_iff, Sym2.eq_swap]
      exact hv1u ▸ hvedge
  by_cases hu1v1 : u₁ = v₁
  · exact ⟨SimpleGraph.Walk.cons huv' (SimpleGraph.Walk.cons hv01
      (SimpleGraph.Walk.cons (hu1v1 ▸ hu01.symm) .nil)),
      isCycle_triangle huv' hv01 (hu1v1 ▸ hu01.symm), Or.inl rfl, by simp⟩
  by_cases hmul : u₁.val * v₁.val = 0
  · have hu1v1_adj : (Semigroup.zeroDivisorGraph S).Adj v₁ u₁ :=
      ⟨Ne.symm hu1v1, mul_comm' v₁.val u₁.val ▸ hmul⟩
    exact ⟨SimpleGraph.Walk.cons huv' (SimpleGraph.Walk.cons hv01
      (SimpleGraph.Walk.cons hu1v1_adj (SimpleGraph.Walk.cons hu01.symm .nil))),
      isCycle_four (Ne.symm hv1u) (Ne.symm hu1v) huv' hv01 hu1v1_adj hu01.symm, Or.inr rfl,
      by simp⟩
  -- Step 3: When `c = u₁ * v₁ ≠ 0`, build a 3-cycle unless `c = u` or `c = v` (giving a 3/4-cycle
  -- via `v₂` or `u₂`).
  have hcu0 : (u₁.val * v₁.val) * u.val.val = 0 := by
    have huu10 : u₁.val * u.val.val = 0 := (zeroDivisorGraph_adj.mp hu01.symm).2
    rw [mul_comm' u₁.val v₁.val, mul_assoc, huu10, mul_zero]
  have hcv0 : (u₁.val * v₁.val) * v.val.val = 0 := by
    have hvv10 : v₁.val * v.val.val = 0 := (zeroDivisorGraph_adj.mp hv01.symm).2
    rw [mul_assoc, hvv10, mul_zero]
  let c : Semigroup.nonZeroZeroDivisors S :=
    ⟨u₁.val * v₁.val, mem_nonZeroZeroDivisors_of_mul_eq_zero hmul u.val.property.1 hcu0⟩
  by_cases hcu : c = u.val
  · have hv2u0 : v₂.val * u.val.val = 0 := by
      have hcval : u.val.val = u₁.val * v₁.val := (congrArg Subtype.val hcu).symm
      have hv120 : v₁.val * v₂.val = 0 := (zeroDivisorGraph_adj.mp hv12).2
      rw [mul_comm' v₂.val u.val.val, hcval, mul_assoc, hv120, mul_zero]
    by_cases hv2u : v₂ = u.val
    · exact ⟨SimpleGraph.Walk.cons huv' (SimpleGraph.Walk.cons hv01
        (SimpleGraph.Walk.cons (hv2u ▸ hv12) .nil)),
        isCycle_triangle huv' hv01 (hv2u ▸ hv12), Or.inl rfl, by simp⟩
    · have hv2u_adj : (Semigroup.zeroDivisorGraph S).Adj v₂ u.val := ⟨hv2u, hv2u0⟩
      exact ⟨SimpleGraph.Walk.cons huv' (SimpleGraph.Walk.cons hv01
        (SimpleGraph.Walk.cons hv12 (SimpleGraph.Walk.cons hv2u_adj .nil))),
        isCycle_four (Ne.symm hv1u) hv02 huv' hv01 hv12 hv2u_adj, Or.inr rfl, by simp⟩
  by_cases hcv : c = v.val
  · have hu2v0 : v.val.val * u₂.val = 0 := by
      have hcval : v.val.val = u₁.val * v₁.val := (congrArg Subtype.val hcv).symm
      have hu120 : u₁.val * u₂.val = 0 := (zeroDivisorGraph_adj.mp hu12).2
      rw [hcval, mul_comm' u₁.val v₁.val, mul_assoc, hu120, mul_zero]
    by_cases hu2v : u₂ = v.val
    · exact ⟨SimpleGraph.Walk.cons huv' (SimpleGraph.Walk.cons (hu2v ▸ hu12.symm)
        (SimpleGraph.Walk.cons hu01.symm .nil)),
        isCycle_triangle huv' (hu2v ▸ hu12.symm) hu01.symm, Or.inl rfl, by simp⟩
    · have hvu2_adj : (Semigroup.zeroDivisorGraph S).Adj v.val u₂ := ⟨Ne.symm hu2v, hu2v0⟩
      exact ⟨SimpleGraph.Walk.cons huv' (SimpleGraph.Walk.cons hvu2_adj
        (SimpleGraph.Walk.cons hu12.symm (SimpleGraph.Walk.cons hu01.symm .nil))),
        isCycle_four hu02 (Ne.symm hu1v) huv' hvu2_adj hu12.symm hu01.symm, Or.inr rfl,
        by simp⟩
  have hvc : (Semigroup.zeroDivisorGraph S).Adj v.val c :=
      ⟨Ne.symm hcv, mul_comm' c.val v.val.val ▸ hcv0⟩
  have hcu_adj : (Semigroup.zeroDivisorGraph S).Adj c u.val := ⟨hcu, hcu0⟩
  exact ⟨SimpleGraph.Walk.cons huv'
      (SimpleGraph.Walk.cons hvc (SimpleGraph.Walk.cons hcu_adj .nil)),
    isCycle_triangle huv' hvc hcu_adj, Or.inl rfl, by simp⟩

variable (S) in
/-- Induced edges of `(Semigroup.zeroDivisorGraph S).core` are exactly the edges lying on
simple $3$-cycles or $4$-cycles in `Semigroup.zeroDivisorGraph S`. -/
theorem core_adj_iff_exists_triangle_or_fourCycle
    {u v : (Semigroup.zeroDivisorGraph S).coreSet} :
    (Semigroup.zeroDivisorGraph S).core.Adj u v ↔
      ∃ w : (Semigroup.zeroDivisorGraph S).Walk u.val u.val,
        w.IsCycle ∧ (w.length = 3 ∨ w.length = 4) ∧ s(u.val, v.val) ∈ w.edges :=
  ⟨exists_triangle_or_fourCycle_of_core_adj S,
    fun ⟨w, _, _, hedge⟩ ↦ w.adj_of_mem_edges hedge⟩

end CoreDecomposition

section PendantLeaves

variable {S : Type*} [SemigroupWithZero S] [IsMulCommutative S]

/-- Any vertex whose neighborhood is contained in a singleton `{b}` cannot belong to `coreSet` of
any simple graph `G`. -/
theorem notMem_coreSet_of_neighborSet_subset_singleton {V : Type*} {G : SimpleGraph V}
    {a b : V} (hsub : G.neighborSet a ⊆ {b}) : a ∉ G.coreSet := by
  rintro ⟨w, hw⟩
  have hsnd : w.snd = b := Set.mem_singleton_iff.mp (hsub (w.adj_snd hw.not_nil))
  have hpen : w.penultimate = b :=
    Set.mem_singleton_iff.mp (hsub ((w.adj_penultimate hw.not_nil).symm))
  exact hw.snd_ne_penultimate (hsnd.trans hpen.symm)

variable (S) in
/-- If a non-core vertex `x` is adjacent to a core vertex `c₀`, then `G.neighborSet x = {c₀}`. -/
theorem neighborSet_eq_singleton_of_adj_coreSet_of_notMem_coreSet
    {x c₀ : Semigroup.nonZeroZeroDivisors S}
    (hc₀ : c₀ ∈ (Semigroup.zeroDivisorGraph S).coreSet)
    (hx : x ∉ (Semigroup.zeroDivisorGraph S).coreSet)
    (hxc₀ : (Semigroup.zeroDivisorGraph S).Adj x c₀) :
    (Semigroup.zeroDivisorGraph S).neighborSet x = {c₀} := by
  ext y
  refine ⟨fun hxy ↦ ?_, fun hy ↦ Set.mem_singleton_iff.mp hy ▸ hxc₀⟩
  by_contra hyc₀
  -- Step 1: Rule out triangles on `x` and pick a 3/4-cycle start `c₀ - c₁ - c₂` from `c₀`.
  have hxy' : (Semigroup.zeroDivisorGraph S).Adj x y := hxy
  have hxy0 : x.val * y.val = 0 := (zeroDivisorGraph_adj.mp hxy').2
  have hc₀y_nadj : ¬ (Semigroup.zeroDivisorGraph S).Adj c₀ y := fun hc₀y ↦
    hx (SimpleGraph.mem_coreSet_of_triangle hxc₀ hc₀y hxy'.symm)
  obtain ⟨c₁, c₂, hc₁, hc₂, hc₀₂, hc₀₁, hc₁₂⟩ := exists_two_step_from_coreSet hc₀
  have hxc₁_nadj : ¬ (Semigroup.zeroDivisorGraph S).Adj x c₁ := fun hxc₁ ↦
    hx (SimpleGraph.mem_coreSet_of_triangle hxc₀ hc₀₁ hxc₁.symm)
  -- Step 2: Construct `u = x * c₁ ∈ Z*(S)` and check its annihilations with `c₀`, `c₂`, and `y`.
  have hu_ne0 : x.val * c₁.val ≠ 0 := fun hmul ↦
    hxc₁_nadj ⟨fun heq ↦ hx (heq ▸ hc₁), hmul⟩
  have huc₀0 : (x.val * c₁.val) * c₀.val = 0 := by
    have hc₁₀0 : c₁.val * c₀.val = 0 := (zeroDivisorGraph_adj.mp hc₀₁.symm).2
    rw [mul_assoc, hc₁₀0, mul_zero]
  have huc₂0 : (x.val * c₁.val) * c₂.val = 0 := by
    have hc₁₂0 : c₁.val * c₂.val = 0 := (zeroDivisorGraph_adj.mp hc₁₂).2
    rw [mul_assoc, hc₁₂0, mul_zero]
  have huy0 : (x.val * c₁.val) * y.val = 0 := by
    calc (x.val * c₁.val) * y.val = (x.val * y.val) * c₁.val := by
          rw [mul_assoc, mul_comm' c₁.val y.val, ← mul_assoc]
      _ = 0 := by rw [hxy0, zero_mul]
  let u : Semigroup.nonZeroZeroDivisors S :=
    ⟨x.val * c₁.val, mem_nonZeroZeroDivisors_of_mul_eq_zero hu_ne0 c₀.property.1 huc₀0⟩
  -- Step 3: Show `u ∉ {c₀, y, x}`, yielding the 4-cycle `x - c₀ - u - y - x` through `x`.
  have huc₀_ne : u ≠ c₀ := fun heq ↦
    hc₀y_nadj ⟨Ne.symm hyc₀, (congrArg Subtype.val heq) ▸ huy0⟩
  have huy_ne : u ≠ y := fun heq ↦
    hc₀y_nadj ⟨Ne.symm hyc₀, by rw [← congrArg Subtype.val heq, mul_comm']; exact huc₀0⟩
  have hux_ne : u ≠ x := fun heq ↦ by
    have hxc₂ : (Semigroup.zeroDivisorGraph S).Adj x c₂ :=
      ⟨fun h ↦ hx (h ▸ hc₂), (congrArg Subtype.val heq) ▸ huc₂0⟩
    exact hx (SimpleGraph.mem_coreSet_of_four_cycle (fun h ↦ hx (h ▸ hc₁)) hc₀₂
      hxc₀ hc₀₁ hc₁₂ hxc₂.symm)
  have hc₀u : (Semigroup.zeroDivisorGraph S).Adj c₀ u :=
    ⟨huc₀_ne.symm, mul_comm' u.val c₀.val ▸ huc₀0⟩
  have huy_adj : (Semigroup.zeroDivisorGraph S).Adj u y := ⟨huy_ne, huy0⟩
  exact hx (SimpleGraph.mem_coreSet_of_four_cycle hux_ne.symm (Ne.symm hyc₀)
    hxc₀ hc₀u huy_adj hxy'.symm)

variable (S) in
/-- **DeMeyer–DeMeyer Pendant Leaf Structure**: whenever `coreSet (Semigroup.zeroDivisorGraph S)`
is nonempty, every vertex `a ∉ coreSet` is adjacent to a unique vertex `b`, which lies in
`coreSet` and satisfies `neighborSet a = {b}`. -/
theorem existsUnique_adj_coreSet_of_notMem_coreSet
    (hcore : (Semigroup.zeroDivisorGraph S).coreSet.Nonempty)
    {a : Semigroup.nonZeroZeroDivisors S}
    (ha : a ∉ (Semigroup.zeroDivisorGraph S).coreSet) :
    ∃! b : Semigroup.nonZeroZeroDivisors S,
      b ∈ (Semigroup.zeroDivisorGraph S).coreSet ∧
        (Semigroup.zeroDivisorGraph S).neighborSet a = {b} := by
  classical
  -- Step 1: Minimize the path length from `a` to `coreSet`.
  let G := Semigroup.zeroDivisorGraph S
  let P : ℕ → Prop := fun k ↦
    ∃ (c : Semigroup.nonZeroZeroDivisors S) (p : G.Walk a c),
      c ∈ G.coreSet ∧ p.IsPath ∧ p.length = k
  have hex : ∃ k : ℕ, P k := by
    obtain ⟨c₀, hc₀⟩ := hcore
    obtain ⟨w⟩ := zeroDivisorGraph_preconnected S a c₀
    exact ⟨w.bypass.length, c₀, w.bypass, hc₀, w.bypass_isPath, rfl⟩
  let m := Nat.find hex
  obtain ⟨c, p, hc, hp, hlen⟩ := Nat.find_spec hex
  have hm0 : m ≠ 0 := by
    intro h0
    have hlen0 : p.length = 0 := hlen.trans h0
    cases p with
    | nil => exact ha hc
    | cons _ _ => simp at hlen0
  -- Step 2: Rule out `m ≥ 2` using `neighborSet_eq_singleton_of_adj_coreSet_of_notMem_coreSet`.
  have hm_lt2 : ¬ 2 ≤ m := by
    intro hm2
    have hrev_len : 2 ≤ p.reverse.length := by
      rw [SimpleGraph.Walk.length_reverse, hlen]
      exact hm2
    cases hrev : p.reverse with
    | nil => simp [hrev] at hrev_len
    | cons hcx q₁ =>
      rename_i x
      cases q₁ with
      | nil => simp [hrev] at hrev_len
      | cons hxw q =>
        rename_i w
        have hrev_path : (SimpleGraph.Walk.cons hcx (SimpleGraph.Walk.cons hxw q)).IsPath := by
          simpa [hrev] using hp.reverse
        have hxq_path : (SimpleGraph.Walk.cons hxw q).IsPath := hrev_path.of_cons
        have hc_not : c ∉ (SimpleGraph.Walk.cons hxw q).support :=
          (SimpleGraph.Walk.cons_isPath_iff hcx _).mp hrev_path |>.2
        have hx_nmem : x ∉ G.coreSet := by
          intro hx_mem
          let p' : G.Walk a x := (SimpleGraph.Walk.cons hxw q).reverse
          have hp'_len : p'.length = m - 1 := by
            have h1 : p.length = 1 + (SimpleGraph.Walk.cons hxw q).length := by
              have hr := congrArg SimpleGraph.Walk.length hrev
              simpa [SimpleGraph.Walk.length_reverse, SimpleGraph.Walk.length_cons,
                Nat.add_comm] using hr
            dsimp [p']
            rw [SimpleGraph.Walk.length_reverse]
            omega
          exact Nat.find_min hex (by omega : m - 1 < m)
            ⟨x, p', hx_mem, hxq_path.reverse, hp'_len⟩
        have hnx : G.neighborSet x = {c} :=
          neighborSet_eq_singleton_of_adj_coreSet_of_notMem_coreSet S hc hx_nmem hcx.symm
        have hwc : w = c := Set.mem_singleton_iff.mp (hnx ▸ hxw)
        have hm : w ∈ (SimpleGraph.Walk.cons hxw q).support :=
          List.mem_cons_of_mem x (SimpleGraph.Walk.start_mem_support q)
        exact hc_not (hwc ▸ hm)
  -- Step 3: Conclude `m = 1`, giving `a ~ c ∈ coreSet` and `neighborSet a = {c}`.
  have hm1 : m = 1 := by omega
  have hp1 : p.length = 1 := hlen.trans hm1
  cases p with
  | nil => simp at hp1
  | cons hac p' =>
    cases p' with
    | cons _ _ => simp at hp1
    | nil =>
      have hna : G.neighborSet a = {c} :=
        neighborSet_eq_singleton_of_adj_coreSet_of_notMem_coreSet S hc ha hac
      refine ⟨c, ⟨hc, hna⟩, fun b ⟨_, hnb⟩ ↦ ?_⟩
      exact (Set.singleton_injective (hna.symm.trans hnb)).symm

variable (S) in
/-- Every non-core vertex of `Semigroup.zeroDivisorGraph S` (when `coreSet.Nonempty`) has a
unique neighbor. -/
theorem existsUnique_adj_of_notMem_coreSet
    (hcore : (Semigroup.zeroDivisorGraph S).coreSet.Nonempty)
    {a : Semigroup.nonZeroZeroDivisors S}
    (ha : a ∉ (Semigroup.zeroDivisorGraph S).coreSet) :
    ∃! b : Semigroup.nonZeroZeroDivisors S, (Semigroup.zeroDivisorGraph S).Adj a b := by
  obtain ⟨b, ⟨_, hnb⟩, _⟩ := existsUnique_adj_coreSet_of_notMem_coreSet S hcore ha
  refine ⟨b, ?_, fun c hc ↦ ?_⟩
  · change b ∈ (Semigroup.zeroDivisorGraph S).neighborSet a
    rw [hnb]
    exact Set.mem_singleton b
  · have hmem : c ∈ (Semigroup.zeroDivisorGraph S).neighborSet a := hc
    rw [hnb] at hmem
    exact Set.mem_singleton_iff.mp hmem

variable (S) in
/-- **DeMeyer–DeMeyer Leaf Cardinality**: whenever `coreSet (Semigroup.zeroDivisorGraph S)` is
nonempty, every vertex `a ∉ coreSet` satisfies `Nat.card (neighborSet a) = 1`. -/
theorem natCard_neighborSet_eq_one_of_notMem_coreSet
    (hcore : (Semigroup.zeroDivisorGraph S).coreSet.Nonempty)
    {a : Semigroup.nonZeroZeroDivisors S}
    (ha : a ∉ (Semigroup.zeroDivisorGraph S).coreSet) :
    Nat.card ((Semigroup.zeroDivisorGraph S).neighborSet a) = 1 := by
  obtain ⟨b, ⟨_, hnb⟩, _⟩ := existsUnique_adj_coreSet_of_notMem_coreSet S hcore ha
  rw [hnb]
  simp

variable (S) in
/-- **DeMeyer–DeMeyer Leaf Degree**: whenever `coreSet` is nonempty and `a ∉ coreSet` has finite
neighborhood, `(Semigroup.zeroDivisorGraph S).degree a = 1`. -/
theorem degree_eq_one_of_notMem_coreSet
    (hcore : (Semigroup.zeroDivisorGraph S).coreSet.Nonempty)
    {a : Semigroup.nonZeroZeroDivisors S}
    (ha : a ∉ (Semigroup.zeroDivisorGraph S).coreSet)
    [Fintype ((Semigroup.zeroDivisorGraph S).neighborSet a)] :
    (Semigroup.zeroDivisorGraph S).degree a = 1 := by
  rw [← SimpleGraph.card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card]
  exact natCard_neighborSet_eq_one_of_notMem_coreSet S hcore ha

end PendantLeaves

/-! ### Concrete Examples -/

section Examples

/-- In `Semigroup.zeroDivisorGraph (Semigroup.InfSemigroup (Set (Fin 3)))`, the atoms form a
triangle inside `coreSet`, while every coatom lies outside `coreSet` and has degree `1`. -/
theorem InfSemigroup.finThree_coreSet_and_degree_one_witness :
    let G := Semigroup.zeroDivisorGraph (Semigroup.InfSemigroup (Set (Fin 3)))
    ∃ v0 ∈ G.coreSet, ∃ v01 : Semigroup.nonZeroZeroDivisors (Semigroup.InfSemigroup (Set (Fin 3))),
      v0.val.val = {0} ∧ v01.val.val = ({2}ᶜ : Set (Fin 3)) ∧
      v01 ∉ G.coreSet ∧ Nat.card (G.neighborSet v01) = 1 ∧
      ∀ [Fintype (G.neighborSet v01)], G.degree v01 = 1 := by
  have hsing : ∀ i : Fin 3, ({i} : Set (Fin 3)) ≠ Set.univ := fun i hu ↦ by
    obtain ⟨j, hji⟩ := exists_ne i
    exact hji (Set.mem_singleton_iff.mp ((Set.ext_iff.mp hu j).mpr (Set.mem_univ j)))
  have hcompl : ({2}ᶜ : Set (Fin 3)).Nonempty ∧ ({2}ᶜ : Set (Fin 3)) ≠ Set.univ :=
    ⟨Set.nonempty_compl.mpr (hsing 2), fun hu ↦
      ((Set.ext_iff.mp hu 2).mpr (Set.mem_univ 2)) (Set.mem_singleton 2)⟩
  let v0 : Semigroup.nonZeroZeroDivisors (Semigroup.InfSemigroup (Set (Fin 3))) :=
    ⟨⟨{0}⟩, InfSemigroup.mem_nonZeroZeroDivisors_set_iff.mpr
      ⟨Set.singleton_nonempty 0, hsing 0⟩⟩
  let v1 : Semigroup.nonZeroZeroDivisors (Semigroup.InfSemigroup (Set (Fin 3))) :=
    ⟨⟨{1}⟩, InfSemigroup.mem_nonZeroZeroDivisors_set_iff.mpr
      ⟨Set.singleton_nonempty 1, hsing 1⟩⟩
  let v2 : Semigroup.nonZeroZeroDivisors (Semigroup.InfSemigroup (Set (Fin 3))) :=
    ⟨⟨{2}⟩, InfSemigroup.mem_nonZeroZeroDivisors_set_iff.mpr
      ⟨Set.singleton_nonempty 2, hsing 2⟩⟩
  let v01 : Semigroup.nonZeroZeroDivisors (Semigroup.InfSemigroup (Set (Fin 3))) :=
    ⟨⟨{2}ᶜ⟩, InfSemigroup.mem_nonZeroZeroDivisors_set_iff.mpr hcompl⟩
  have h01 : (Semigroup.zeroDivisorGraph (Semigroup.InfSemigroup (Set (Fin 3)))).Adj v0 v1 := by
    rw [InfSemigroup.zeroDivisorGraph_set_adj]
    exact Set.disjoint_singleton.mpr (by decide)
  have h12 : (Semigroup.zeroDivisorGraph (Semigroup.InfSemigroup (Set (Fin 3)))).Adj v1 v2 := by
    rw [InfSemigroup.zeroDivisorGraph_set_adj]
    exact Set.disjoint_singleton.mpr (by decide)
  have h20 : (Semigroup.zeroDivisorGraph (Semigroup.InfSemigroup (Set (Fin 3)))).Adj v2 v0 := by
    rw [InfSemigroup.zeroDivisorGraph_set_adj]
    exact Set.disjoint_singleton.mpr (by decide)
  have hv0_core :
      v0 ∈ (Semigroup.zeroDivisorGraph (Semigroup.InfSemigroup (Set (Fin 3)))).coreSet :=
    SimpleGraph.mem_coreSet_of_triangle h01 h12 h20
  have hnb01 :
      (Semigroup.zeroDivisorGraph (Semigroup.InfSemigroup (Set (Fin 3)))).neighborSet v01 =
        {v2} := by
    ext u
    rw [SimpleGraph.mem_neighborSet, InfSemigroup.zeroDivisorGraph_set_adj, Set.mem_singleton_iff]
    refine ⟨fun hdj ↦ Subtype.ext (InfSemigroup.ext ?_), fun hu ↦ ?_⟩
    · ext x
      refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
      · change Disjoint ({2}ᶜ : Set (Fin 3)) u.val.val at hdj
        by_contra hx2
        exact Set.disjoint_left.mp hdj hx2 hx
      · obtain ⟨y, hy⟩ := (InfSemigroup.mem_nonZeroZeroDivisors_set_iff.mp u.property).1
        have hy2 : y = 2 := by
          by_contra hy2
          exact Set.disjoint_left.mp hdj hy2 hy
        rw [Set.mem_singleton_iff.mp hx, ← hy2]
        exact hy
    · rw [hu]
      exact disjoint_compl_left
  have hv01_nmem :
      v01 ∉ (Semigroup.zeroDivisorGraph (Semigroup.InfSemigroup (Set (Fin 3)))).coreSet :=
    notMem_coreSet_of_neighborSet_subset_singleton (by rw [hnb01])
  refine ⟨v0, hv0_core, v01, rfl, rfl, hv01_nmem, ?_, ?_⟩
  · exact natCard_neighborSet_eq_one_of_notMem_coreSet (Semigroup.InfSemigroup (Set (Fin 3)))
      ⟨v0, hv0_core⟩ hv01_nmem
  · intro _
    exact degree_eq_one_of_notMem_coreSet (Semigroup.InfSemigroup (Set (Fin 3)))
      ⟨v0, hv0_core⟩ hv01_nmem

/-- `Semigroup.zeroDivisorGraph (Semigroup.InfSemigroup (Set (Fin 2)))` is acyclic (`K₂`), so its
`coreSet` is empty. -/
theorem InfSemigroup.finTwo_coreSet_eq_empty :
    (Semigroup.zeroDivisorGraph (Semigroup.InfSemigroup (Set (Fin 2)))).coreSet = ∅ := by
  classical
  let _ : Fintype (Semigroup.nonZeroZeroDivisors (Semigroup.InfSemigroup (Set (Fin 2)))) :=
    Fintype.ofFinite _
  rw [SimpleGraph.coreSet_eq_empty_iff]
  intro u w hw
  have hle : w.support.tail.length ≤
      Fintype.card (Semigroup.nonZeroZeroDivisors (Semigroup.InfSemigroup (Set (Fin 2)))) :=
    hw.support_nodup.length_le_card
  have hcard_nat :
      Nat.card (Semigroup.nonZeroZeroDivisors (Semigroup.InfSemigroup (Set (Fin 2)))) = 2 := by
    rw [InfSemigroup.natCard_nonZeroZeroDivisors_set, Nat.card_fin]
    norm_num
  have hcard :
      Fintype.card (Semigroup.nonZeroZeroDivisors (Semigroup.InfSemigroup (Set (Fin 2)))) = 2 := by
    rwa [← Nat.card_eq_fintype_card]
  have htail : w.support.tail.length = w.length := by
    rw [List.length_tail, SimpleGraph.Walk.length_support, Nat.add_sub_cancel]
  have h3 : 3 ≤ w.length := hw.three_le_length
  omega

/-- In `Semigroup.zeroDivisorGraph (Semigroup.NonUnitalPowerset (Fin 3))`, `coreSet` is nonempty
and non-core vertices have degree `1`. -/
theorem nonUnitalFinThree_coreSet_and_degree_one_witness :
    let G := Semigroup.zeroDivisorGraph (Semigroup.NonUnitalPowerset (Fin 3))
    G.coreSet.Nonempty ∧
      ∃ v01 : Semigroup.nonZeroZeroDivisors (Semigroup.NonUnitalPowerset (Fin 3)),
        v01 ∉ G.coreSet ∧ Nat.card (G.neighborSet v01) = 1 ∧
        ∀ [Fintype (G.neighborSet v01)], G.degree v01 = 1 := by
  let e := nonUnitalPowersetZeroDivisorGraphIso (Fin 3)
  obtain ⟨v0, hv0_core, v01, _, _, hv01_nmem, _, _⟩ :=
    InfSemigroup.finThree_coreSet_and_degree_one_witness
  have hcore :
      (Semigroup.zeroDivisorGraph (Semigroup.NonUnitalPowerset (Fin 3))).coreSet.Nonempty :=
    ⟨e.symm v0, (e.symm.mem_coreSet_iff).mpr hv0_core⟩
  have hne : e.symm v01 ∉
      (Semigroup.zeroDivisorGraph (Semigroup.NonUnitalPowerset (Fin 3))).coreSet := by
    intro hm
    exact hv01_nmem (by simpa using (e.mem_coreSet_iff).mpr hm)
  refine ⟨hcore, e.symm v01, hne, ?_, ?_⟩
  · exact natCard_neighborSet_eq_one_of_notMem_coreSet (Semigroup.NonUnitalPowerset (Fin 3))
      hcore hne
  · intro _
    exact degree_eq_one_of_notMem_coreSet (Semigroup.NonUnitalPowerset (Fin 3)) hcore hne

end Examples

end Semigroup
