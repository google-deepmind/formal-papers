module

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Data.ZMod.Basic
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PaperLib.Combinatorics.ExtremalGraphTheory.BlockBranch
import PaperLib.Combinatorics.ExtremalGraphTheory.CycleGap
import PaperLib.Combinatorics.ExtremalGraphTheory.CycleGluing
import PaperLib.Combinatorics.ExtremalGraphTheory.DiracLongCycle
import TauCeti.Combinatorics.SimpleGraph.Connectivity.Menger

/-!
# `ZMod`-Indexed Cycle Bridges and Menger Separator Structure

This module provides the `ZMod`-indexed cycle bridge helpers (`dv`, crossing-cycle exclusions,
linear-arc bridges) and the Menger matching / empty reachable exterior (`Q = ∅`) theorem used by
`PaperLib.Combinatorics.ExtremalGraphTheory.CycleSuborder`.
-/

public section

open Finset SimpleGraph

namespace PaperLib.SimpleGraph

variable {V : Type*} {B : SimpleGraph V}

private lemma mem_support_map_induce {s : Set V} {u v : s} {p : (B.induce s).Walk u v}
    {z : V} (hz : z ∈ (p.map (Embedding.induce (G := B) s).toHom).support) :
    ∃ w : s, w ∈ p.support ∧ w.val = z := by
  have h : z ∈ p.support.map (Embedding.induce (G := B) s).toHom := by
    rw [← Walk.support_map (Embedding.induce (G := B) s).toHom p]
    exact hz
  rw [List.mem_map] at h
  rcases h with ⟨w, hw, rfl⟩
  exact ⟨w, hw, rfl⟩

private lemma mem_support_induce_val {s : Set V} {u v : V} {p : B.Walk u v}
    {hp : ∀ x ∈ p.support, x ∈ s} {z : s}
    (hz : z ∈ (p.induce s hp).support) : z.val ∈ p.support := by
  have hmap := Walk.map_induce p hp
  have hmem : ((Embedding.induce (G := B) s).toHom z) ∈
      ((p.induce s hp).map (Embedding.induce (G := B) s).toHom).support := by
    rw [Walk.support_map]
    exact List.mem_map.mpr ⟨z, hz, rfl⟩
  simpa [hmap] using hmem

/-! ### 1. `ZMod`-indexed cycle vertices, crossing-cycle exclusion, and linear-arc bridges -/

section ZModCycleHelpers

/-- The `p`-th vertex of a simple cycle `D`, indexed by `ZMod D.length`. -/
def dv {v₀ : V} (D : B.Walk v₀ v₀) (hD : D.IsCycle) (p : ZMod D.length) : V :=
  have : NeZero D.length := ⟨by have := hD.three_le_length; omega⟩
  cycleVert D ⟨p.val, ZMod.val_lt p⟩

theorem dv_injective {v₀ : V} {D : B.Walk v₀ v₀} (hD : D.IsCycle) :
    Function.Injective (dv D hD) := by
  have : NeZero D.length := ⟨by have := hD.three_le_length; omega⟩
  intro p q hpq
  have hfin := cycleVert_injective hD hpq
  exact ZMod.val_injective D.length (congrArg Fin.val hfin)

theorem dv_mem_support {v₀ : V} {D : B.Walk v₀ v₀} (hD : D.IsCycle) (p : ZMod D.length) :
    dv D hD p ∈ D.support :=
  cycleVert_mem_support D _

theorem exists_dv_eq {v₀ : V} {D : B.Walk v₀ v₀} (hD : D.IsCycle) {x : V}
    (hx : x ∈ D.support) : ∃ p : ZMod D.length, dv D hD p = x := by
  have : NeZero D.length := ⟨by have := hD.three_le_length; omega⟩
  obtain ⟨k, rfl⟩ := exists_cycleVert_eq hD hx
  refine ⟨(k.val : ZMod D.length), ?_⟩
  dsimp [dv]
  congr 1
  exact Fin.ext (ZMod.val_natCast_of_lt k.isLt)

theorem dv_arc_path {v₀ : V} {D : B.Walk v₀ v₀} (hD : D.IsCycle)
    (p : ZMod D.length) (len : ℕ) (hlen : len < D.length) :
    ∃ arc : B.Walk (dv D hD p) (dv D hD (p + (len : ZMod D.length))),
      arc.IsPath ∧ arc.length = len ∧
      ∀ z ∈ arc.support, ∃ s : ℕ, s ≤ len ∧ z = dv D hD (p + (s : ZMod D.length)) := by
  have : NeZero D.length := ⟨by have := hD.three_le_length; omega⟩
  obtain ⟨arc, hp, hl, hs⟩ := exists_cycle_arc_path hD ⟨p.val, ZMod.val_lt p⟩ len hlen
  have hval_add : ∀ n : ℕ, (p + (n : ZMod D.length)).val = (p.val + n) % D.length := fun n ↦ by
    rw [ZMod.val_add, ZMod.val_natCast, Nat.add_mod_mod]
  have hend : cycleVert D ⟨(p.val + len) % D.length, Nat.mod_lt _ (by omega)⟩ =
      dv D hD (p + (len : ZMod D.length)) := by
    dsimp [dv]; congr 1; exact Fin.ext (hval_add len).symm
  let arc' : B.Walk (dv D hD p) (dv D hD (p + (len : ZMod D.length))) := arc.copy rfl hend
  have hp' : arc'.IsPath := by
    rw [Walk.isPath_def]
    change (arc.copy rfl hend).support.Nodup
    rw [Walk.support_copy]
    exact hp.support_nodup
  have hl' : arc'.length = len := by
    change (arc.copy rfl hend).length = len
    rw [Walk.length_copy, hl]
  refine ⟨arc', hp', hl', fun z hz ↦ ?_⟩
  have hz' : z ∈ arc.support := by
    change z ∈ (arc.copy rfl hend).support at hz
    rwa [Walk.support_copy] at hz
  obtain ⟨s, hsl, rfl⟩ := hs z hz'
  refine ⟨s, hsl, ?_⟩
  dsimp [dv]; congr 1; exact Fin.ext (hval_add s).symm

theorem dv_forward_gap_ge {v₀ : V} {D : B.Walk v₀ v₀} (hD : D.IsCycle)
    (hmax : ∀ (w : V) (c : B.Walk w w), c.IsCycle → c.length ≤ D.length)
    {p q : ZMod D.length} (hpq : p ≠ q)
    {u v : V} (hu : B.Adj (dv D hD p) u) (hv : B.Adj v (dv D hD q))
    (P : B.Walk u v) (hP : P.IsPath) (hdisj : ∀ z ∈ P.support, z ∉ D.support) :
    2 + P.length ≤ (q - p).val := by
  have : NeZero D.length := ⟨by have := hD.three_le_length; omega⟩
  have hfin_ne : (⟨p.val, ZMod.val_lt p⟩ : Fin D.length) ≠ ⟨q.val, ZMod.val_lt q⟩ := fun h ↦
    hpq (ZMod.val_injective D.length (congrArg Fin.val h))
  have hgap := cycle_forward_gap_ge_of_external_path hD hmax hfin_ne hu hv P hP hdisj
  have hsub_val : (q - p).val = (q.val + D.length - p.val) % D.length := by
    have hp := ZMod.val_lt p
    have hq := ZMod.val_lt q
    have h1 : ((q - p : ZMod D.length) + p).val = q.val := by rw [sub_add_cancel]
    have h2 : ((q - p).val + p.val) % D.length = q.val := by rwa [ZMod.val_add] at h1
    have hd := ZMod.val_lt (q - p)
    by_cases hle : p.val ≤ q.val
    · have h3 : (q.val + D.length - p.val) % D.length = q.val - p.val := by
        have h' : q.val + D.length - p.val = (q.val - p.val) + D.length := by omega
        rw [h', Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [h3]
      by_cases hsum : (q - p).val + p.val < D.length
      · rw [Nat.mod_eq_of_lt hsum] at h2; omega
      · have h' : (q - p).val + p.val = ((q - p).val + p.val - D.length) + D.length := by omega
        rw [h', Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h2; omega
    · have h3 : (q.val + D.length - p.val) % D.length = q.val + D.length - p.val :=
        Nat.mod_eq_of_lt (by omega)
      rw [h3]
      by_cases hsum : (q - p).val + p.val < D.length
      · rw [Nat.mod_eq_of_lt hsum] at h2; omega
      · have h' : (q - p).val + p.val = ((q - p).val + p.val - D.length) + D.length := by omega
        rw [h', Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h2; omega
  rwa [← hsub_val] at hgap

/-- Helper: gluing two disjoint paths `P1 : u → v` and `P2 : v → u` (with `P1.length ≥ 2`,
`P2.length ≥ 1`, meeting only at `u, v`) produces a simple cycle of length
`P1.length + P2.length`. -/
theorem isCycle_append_of_disjoint_internal {u v : V}
    {P1 : B.Walk u v} {P2 : B.Walk v u}
    (hP1 : P1.IsPath) (hP2 : P2.IsPath) (h1 : 2 ≤ P1.length) (h2 : 1 ≤ P2.length)
    (hinter : ∀ z ∈ P1.support, z ∈ P2.support → z = u ∨ z = v) :
    (P1.append P2).IsCycle := by
  have htrail : (P1.append P2).IsTrail := by
    rw [Walk.isTrail_def, Walk.edges_append, List.nodup_append]
    refine ⟨hP1.isTrail.edges_nodup, hP2.isTrail.edges_nodup, fun e he1 e' he2 heq ↦ ?_⟩
    subst heq
    induction e using Sym2.ind with
    | _ x y =>
      have hx := hinter x (Walk.fst_mem_support_of_mem_edges P1 he1)
        (Walk.fst_mem_support_of_mem_edges P2 he2)
      have hy := hinter y (Walk.snd_mem_support_of_mem_edges P1 he1)
        (Walk.snd_mem_support_of_mem_edges P2 he2)
      have hxy : x ≠ y := (Walk.adj_of_mem_edges P1 he1).ne
      have hs : s(x, y) = s(u, v) := by
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact (hxy rfl).elim
        · rfl
        · exact Sym2.eq_swap
        · exact (hxy rfl).elim
      rw [hs] at he1
      have hlen1 : P1.length = 1 := by rw [hP1.eq_adj_toWalk_of_mem_edges he1]; rfl
      omega
  have hne : P1.append P2 ≠ Walk.nil := fun hnil ↦ by
    have : (P1.append P2).length = 0 := by rw [hnil]; rfl
    rw [Walk.length_append] at this; omega
  have hsupp : (P1.append P2).support.tail.Nodup := by
    have hP1_eq : P1.support = u :: P1.support.tail := by
      have h := (List.cons_head_tail (Walk.support_ne_nil P1)).symm
      rwa [Walk.head_support] at h
    have hP2_eq : P2.support = v :: P2.support.tail := by
      have h := (List.cons_head_tail (Walk.support_ne_nil P2)).symm
      rwa [Walk.head_support] at h
    have htail : (P1.append P2).support.tail = P1.support.tail ++ P2.support.tail := by
      conv_lhs => rw [Walk.support_append, hP1_eq, List.cons_append, List.tail_cons]
    rw [htail, List.nodup_append]
    refine ⟨hP1.support_nodup.tail, hP2.support_nodup.tail, fun z hz1 w hw2 hzw ↦ ?_⟩
    subst hzw
    rcases hinter z (List.mem_of_mem_tail hz1) (List.mem_of_mem_tail hw2) with rfl | rfl
    · have hnd := hP1.support_nodup; rw [hP1_eq, List.nodup_cons] at hnd; exact hnd.1 hz1
    · have hnd := hP2.support_nodup; rw [hP2_eq, List.nodup_cons] at hnd; exact hnd.1 hw2
  exact ⟨⟨htrail, hne⟩, hsupp⟩

/-- **Crossing-cycle exclusion (forward shift)**: if `r ∉ D.support` is adjacent to `dv p` and
`dv q`, then `dv (p + 1)` and `dv (q + 1)` cannot be adjacent (else a `(D.length + 1)`-cycle). -/
theorem not_adj_succ_of_external_two_path {v₀ : V} {D : B.Walk v₀ v₀} (hD : D.IsCycle)
    (hmax : ∀ (w : V) (c : B.Walk w w), c.IsCycle → c.length ≤ D.length)
    {p q : ZMod D.length} {r : V} (hr : r ∉ D.support)
    (hpr : B.Adj (dv D hD p) r) (hrq : B.Adj r (dv D hD q)) :
    ¬ B.Adj (dv D hD (p + 1)) (dv D hD (q + 1)) := by
  have : NeZero D.length := ⟨by have := hD.three_le_length; omega⟩
  intro hcross
  have hpq : p ≠ q := by
    rintro rfl; exact B.loopless.irrefl _ hcross
  have hd_ge2 : 2 ≤ (q - p).val :=
    dv_forward_gap_ge hD hmax hpq hpr hrq .nil Walk.IsPath.nil (by simp [hr])
  have hd'_ge2 : 2 ≤ (p - q).val :=
    dv_forward_gap_ge hD hmax hpq.symm hrq.symm hpr.symm .nil Walk.IsPath.nil (by simp [hr])
  set d := (q - p).val
  have hd_lt : d < D.length := ZMod.val_lt (q - p)
  have hsum_d : d + (p - q).val = D.length := by
    have h0 : ((q - p) + (p - q) : ZMod D.length) = 0 := by ring
    have hv := congrArg ZMod.val h0
    rw [ZMod.val_add, ZMod.val_zero] at hv
    have hlt2 := ZMod.val_lt (p - q)
    by_cases hlt : d + (p - q).val < D.length
    · rw [Nat.mod_eq_of_lt hlt] at hv; omega
    · have h' : d + (p - q).val = (d + (p - q).val - D.length) + D.length := by omega
      rw [h', Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hv; omega
  have hd_le : d ≤ D.length - 2 := by omega
  obtain ⟨arc1, ha1_p, ha1_l, ha1_s⟩ := dv_arc_path hD (p + 1) (d - 1) (by omega)
  obtain ⟨arc2, ha2_p, ha2_l, ha2_s⟩ := dv_arc_path hD (q + 1) (D.length - d - 1) (by omega)
  have h1_end : (p + 1) + ((d - 1 : ℕ) : ZMod D.length) = q := by
    have hcast : ((d - 1 : ℕ) : ZMod D.length) + 1 = (d : ZMod D.length) := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]; ring
    calc (p + 1) + ((d - 1 : ℕ) : ZMod D.length)
        = p + (((d - 1 : ℕ) : ZMod D.length) + 1) := by ring
      _ = p + (d : ZMod D.length) := by rw [hcast]
      _ = p + (q - p) := by rw [ZMod.natCast_zmod_val]
      _ = q := by ring
  have h2_end : (q + 1) + ((D.length - d - 1 : ℕ) : ZMod D.length) = p := by
    have hcast : ((D.length - d - 1 : ℕ) : ZMod D.length) + 1 =
        ((D.length - d : ℕ) : ZMod D.length) := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]; ring
    have hcast2 : ((D.length - d : ℕ) : ZMod D.length) + (d : ZMod D.length) = 0 := by
      rw [← Nat.cast_add, Nat.sub_add_cancel (by omega), ZMod.natCast_self]
    calc (q + 1) + ((D.length - d - 1 : ℕ) : ZMod D.length)
        = q + (((D.length - d - 1 : ℕ) : ZMod D.length) + 1) := by ring
      _ = q + ((D.length - d : ℕ) : ZMod D.length) := by rw [hcast]
      _ = p + (q - p) + ((D.length - d : ℕ) : ZMod D.length) := by ring
      _ = p + ((d : ZMod D.length) + ((D.length - d : ℕ) : ZMod D.length)) := by
          rw [← ZMod.natCast_zmod_val (q - p)]; ring
      _ = p + 0 := by rw [add_comm (d : ZMod D.length), hcast2]
      _ = p := add_zero p
  let A1 : B.Walk (dv D hD q) (dv D hD (p + 1)) :=
    (arc1.copy rfl (by rw [h1_end])).reverse
  let A2 : B.Walk (dv D hD (q + 1)) (dv D hD p) :=
    arc2.copy rfl (by rw [h2_end])
  have hA1_p : A1.IsPath := by simpa [A1] using ha1_p.reverse
  have hA2_p : A2.IsPath := by simpa [A2] using ha2_p
  have hA1_l : A1.length = d - 1 := by simpa [A1] using ha1_l
  have hA2_l : A2.length = D.length - d - 1 := by simpa [A2] using ha2_l
  have hA1_disj_A2 : ∀ z ∈ A1.support, z ∉ A2.support := by
    intro z hz1 hz2
    have hz1' : z ∈ arc1.support := by simpa [A1, Walk.support_reverse] using hz1
    have hz2' : z ∈ arc2.support := by simpa [A2] using hz2
    obtain ⟨s1, hs1, hze1⟩ := ha1_s z hz1'
    obtain ⟨s2, hs2, hze2⟩ := ha2_s z hz2'
    have hidx := dv_injective hD (hze1.symm.trans hze2)
    have hq_eq : q = p + (d : ZMod D.length) := by rw [ZMod.natCast_zmod_val]; ring
    rw [hq_eq] at hidx
    have hdiff : ((1 + s1 : ℕ) : ZMod D.length) = ((d + 1 + s2 : ℕ) : ZMod D.length) := by
      push_cast
      have : p + (1 + (s1 : ZMod D.length)) =
          p + ((d : ZMod D.length) + 1 + (s2 : ZMod D.length)) := by
        calc p + (1 + (s1 : ZMod D.length)) = p + 1 + (s1 : ZMod D.length) := by ring
          _ = p + (d : ZMod D.length) + 1 + (s2 : ZMod D.length) := hidx
          _ = p + ((d : ZMod D.length) + 1 + (s2 : ZMod D.length)) := by ring
      exact add_left_cancel this
    have hv1 := congrArg ZMod.val hdiff
    rw [ZMod.val_natCast_of_lt (by omega)] at hv1
    by_cases hwrap : d + 1 + s2 < D.length
    · rw [ZMod.val_natCast_of_lt hwrap] at hv1; omega
    · have heq_wrap : d + 1 + s2 = D.length := by omega
      rw [heq_wrap, ZMod.natCast_self, ZMod.val_zero] at hv1; omega
  let P1 : B.Walk (dv D hD p) (dv D hD (p + 1)) :=
    Walk.cons hpr (Walk.cons hrq A1)
  have hP1_p : P1.IsPath := by
    have h1 : (Walk.cons hrq A1).IsPath := Walk.IsPath.cons hA1_p fun hmem ↦ by
      have hz' : r ∈ arc1.support := by simpa [A1, Walk.support_reverse] using hmem
      obtain ⟨_, _, rfl⟩ := ha1_s r hz'
      exact hr (dv_mem_support hD _)
    refine Walk.IsPath.cons h1 fun hmem ↦ ?_
    rw [Walk.support_cons, List.mem_cons] at hmem
    rcases hmem with hpr_eq | hpA1
    · exact hr (hpr_eq ▸ dv_mem_support hD p)
    · exact hA1_disj_A2 (dv D hD p) hpA1 A2.end_mem_support
  let P2 : B.Walk (dv D hD (p + 1)) (dv D hD p) := Walk.cons hcross A2
  have hP2_p : P2.IsPath := Walk.IsPath.cons hA2_p fun hmem ↦
    hA1_disj_A2 (dv D hD (p + 1)) A1.end_mem_support hmem
  have hinter : ∀ z ∈ P1.support, z ∈ P2.support →
      z = dv D hD p ∨ z = dv D hD (p + 1) := by
    intro z hz1 hz2
    simp only [P1, Walk.support_cons, List.mem_cons] at hz1
    simp only [P2, Walk.support_cons, List.mem_cons] at hz2
    rcases hz1 with rfl | hzr | hzA1
    · exact Or.inl rfl
    · rw [hzr] at hz2
      rcases hz2 with hr_eq | hrA2
      · exact (hr (hr_eq ▸ dv_mem_support hD _)).elim
      · have hr' : r ∈ arc2.support := by simpa [A2] using hrA2
        obtain ⟨_, _, hreq⟩ := ha2_s r hr'
        exact (hr (hreq ▸ dv_mem_support hD _)).elim
    · rcases hz2 with rfl | hzA2
      · exact Or.inr rfl
      · exact (hA1_disj_A2 z hzA1 hzA2).elim
  have hcyc := isCycle_append_of_disjoint_internal hP1_p hP2_p
    (by simp [P1, hA1_l]) (by simp [P2, hA2_l]) hinter
  have hle := hmax _ (P1.append P2) hcyc
  simp only [Walk.length_append, P1, P2, Walk.length_cons, hA1_l, hA2_l] at hle
  omega

/-- **Crossing-cycle exclusion (backward shift)**: if `r ∉ D.support` is adjacent to `dv p` and
`dv q`, then `dv (p - 1)` and `dv (q - 1)` cannot be adjacent (else a `(D.length + 1)`-cycle). -/
theorem not_adj_pred_of_external_two_path {v₀ : V} {D : B.Walk v₀ v₀} (hD : D.IsCycle)
    (hmax : ∀ (w : V) (c : B.Walk w w), c.IsCycle → c.length ≤ D.length)
    {p q : ZMod D.length} {r : V} (hr : r ∉ D.support)
    (hpr : B.Adj (dv D hD p) r) (hrq : B.Adj r (dv D hD q)) :
    ¬ B.Adj (dv D hD (p - 1)) (dv D hD (q - 1)) := by
  have : NeZero D.length := ⟨by have := hD.three_le_length; omega⟩
  intro hcross
  have hpq : p ≠ q := by
    rintro rfl; exact B.loopless.irrefl _ hcross
  have hd_ge2 : 2 ≤ (q - p).val :=
    dv_forward_gap_ge hD hmax hpq hpr hrq .nil Walk.IsPath.nil (by simp [hr])
  have hd'_ge2 : 2 ≤ (p - q).val :=
    dv_forward_gap_ge hD hmax hpq.symm hrq.symm hpr.symm .nil Walk.IsPath.nil (by simp [hr])
  set d := (q - p).val
  have hd_lt : d < D.length := ZMod.val_lt (q - p)
  have hsum_d : d + (p - q).val = D.length := by
    have h0 : ((q - p) + (p - q) : ZMod D.length) = 0 := by ring
    have hv := congrArg ZMod.val h0
    rw [ZMod.val_add, ZMod.val_zero] at hv
    have hlt2 := ZMod.val_lt (p - q)
    by_cases hlt : d + (p - q).val < D.length
    · rw [Nat.mod_eq_of_lt hlt] at hv; omega
    · have h' : d + (p - q).val = (d + (p - q).val - D.length) + D.length := by omega
      rw [h', Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hv; omega
  have hd_le : d ≤ D.length - 2 := by omega
  obtain ⟨arc1, ha1_p, ha1_l, ha1_s⟩ := dv_arc_path hD p (d - 1) (by omega)
  obtain ⟨arc2, ha2_p, ha2_l, ha2_s⟩ := dv_arc_path hD q (D.length - d - 1) (by omega)
  have h1_end : p + ((d - 1 : ℕ) : ZMod D.length) = q - 1 := by
    have hcast : ((d - 1 : ℕ) : ZMod D.length) + 1 = (d : ZMod D.length) := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]; ring
    have h1 : p + ((d - 1 : ℕ) : ZMod D.length) + 1 = q := by
      calc p + ((d - 1 : ℕ) : ZMod D.length) + 1
          = p + (((d - 1 : ℕ) : ZMod D.length) + 1) := by ring
        _ = p + (d : ZMod D.length) := by rw [hcast]
        _ = p + (q - p) := by rw [ZMod.natCast_zmod_val]
        _ = q := by ring
    rw [← h1]; ring
  have h2_end : q + ((D.length - d - 1 : ℕ) : ZMod D.length) = p - 1 := by
    have hcast : ((D.length - d - 1 : ℕ) : ZMod D.length) + 1 =
        ((D.length - d : ℕ) : ZMod D.length) := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]; ring
    have hcast2 : ((D.length - d : ℕ) : ZMod D.length) + (d : ZMod D.length) = 0 := by
      rw [← Nat.cast_add, Nat.sub_add_cancel (by omega), ZMod.natCast_self]
    have h1 : q + ((D.length - d - 1 : ℕ) : ZMod D.length) + 1 = p := by
      calc q + ((D.length - d - 1 : ℕ) : ZMod D.length) + 1
          = q + (((D.length - d - 1 : ℕ) : ZMod D.length) + 1) := by ring
        _ = q + ((D.length - d : ℕ) : ZMod D.length) := by rw [hcast]
        _ = p + (q - p) + ((D.length - d : ℕ) : ZMod D.length) := by ring
        _ = p + ((d : ZMod D.length) + ((D.length - d : ℕ) : ZMod D.length)) := by
            rw [← ZMod.natCast_zmod_val (q - p)]; ring
        _ = p + 0 := by rw [add_comm (d : ZMod D.length), hcast2]
        _ = p := add_zero p
    rw [← h1]; ring
  let A1 : B.Walk (dv D hD (q - 1)) (dv D hD p) := (arc1.copy rfl (by rw [h1_end])).reverse
  let A2 : B.Walk (dv D hD q) (dv D hD (p - 1)) := arc2.copy rfl (by rw [h2_end])
  have hA1_p : A1.IsPath := by simpa [A1] using ha1_p.reverse
  have hA2_p : A2.IsPath := by simpa [A2] using ha2_p
  have hA1_l : A1.length = d - 1 := by simpa [A1] using ha1_l
  have hA2_l : A2.length = D.length - d - 1 := by simpa [A2] using ha2_l
  have hA1_disj_A2 : ∀ z ∈ A1.support, z ∉ A2.support := by
    intro z hz1 hz2
    have hz1' : z ∈ arc1.support := by simpa [A1, Walk.support_reverse] using hz1
    have hz2' : z ∈ arc2.support := by simpa [A2] using hz2
    obtain ⟨s1, hs1, hze1⟩ := ha1_s z hz1'
    obtain ⟨s2, hs2, hze2⟩ := ha2_s z hz2'
    have hidx := dv_injective hD (hze1.symm.trans hze2)
    have hq_eq : q = p + (d : ZMod D.length) := by rw [ZMod.natCast_zmod_val]; ring
    rw [hq_eq] at hidx
    have hdiff : ((s1 : ℕ) : ZMod D.length) = ((d + s2 : ℕ) : ZMod D.length) := by
      push_cast
      have : p + (s1 : ZMod D.length) = p + ((d : ZMod D.length) + (s2 : ZMod D.length)) := by
        calc p + (s1 : ZMod D.length) = p + (d : ZMod D.length) + (s2 : ZMod D.length) := hidx
          _ = p + ((d : ZMod D.length) + (s2 : ZMod D.length)) := by ring
      exact add_left_cancel this
    have hv1 := congrArg ZMod.val hdiff
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv1
    omega
  let P1 : B.Walk (dv D hD p) (dv D hD (p - 1)) := Walk.cons hpr (Walk.cons hrq A2)
  have hP1_p : P1.IsPath := by
    have h1 : (Walk.cons hrq A2).IsPath := Walk.IsPath.cons hA2_p fun hmem ↦ by
      have hz' : r ∈ arc2.support := by simpa [A2] using hmem
      obtain ⟨_, _, rfl⟩ := ha2_s r hz'
      exact hr (dv_mem_support hD _)
    refine Walk.IsPath.cons h1 fun hmem ↦ ?_
    rw [Walk.support_cons, List.mem_cons] at hmem
    rcases hmem with hpr_eq | hpA2
    · exact hr (hpr_eq ▸ dv_mem_support hD p)
    · exact hA1_disj_A2 (dv D hD p) A1.end_mem_support hpA2
  let P2 : B.Walk (dv D hD (p - 1)) (dv D hD p) := Walk.cons hcross A1
  have hP2_p : P2.IsPath := Walk.IsPath.cons hA1_p fun hmem ↦
    hA1_disj_A2 (dv D hD (p - 1)) hmem A2.end_mem_support
  have hinter : ∀ z ∈ P1.support, z ∈ P2.support →
      z = dv D hD p ∨ z = dv D hD (p - 1) := by
    intro z hz1 hz2
    simp only [P1, Walk.support_cons, List.mem_cons] at hz1
    simp only [P2, Walk.support_cons, List.mem_cons] at hz2
    rcases hz1 with rfl | hzr | hzA2
    · exact Or.inl rfl
    · rw [hzr] at hz2
      rcases hz2 with hr_eq | hrA1
      · exact (hr (hr_eq ▸ dv_mem_support hD _)).elim
      · have hr' : r ∈ arc1.support := by simpa [A1, Walk.support_reverse] using hrA1
        obtain ⟨_, _, hreq⟩ := ha1_s r hr'
        exact (hr (hreq ▸ dv_mem_support hD _)).elim
    · rcases hz2 with rfl | hzA1
      · exact Or.inr rfl
      · exact (hA1_disj_A2 z hzA1 hzA2).elim
  have hcyc := isCycle_append_of_disjoint_internal hP1_p hP2_p
    (by simp [P1, hA2_l]) (by simp [P2, hA1_l]) hinter
  have hle := hmax _ (P1.append P2) hcyc
  simp only [Walk.length_append, P1, P2, Walk.length_cons, hA1_l, hA2_l] at hle
  omega

/-- **Linear-arc bridge path**: along `D \ {dv w}` indexed by `k ∈ {0, ..., t - 2}` as
`b k = dv (w + 1 + k)`, replacing the sub-arc `[s, e]` (`s < e ≤ t - 2`) with an internal-disjoint
path `bridge : b s → b e` yields a simple path from `dv (w + 1)` to `dv (w - 1)` of length
`s + bridge.length + (t - 2 - e)`. -/
theorem exists_path_via_linear_bridge {v₀ : V} {D : B.Walk v₀ v₀} (hD : D.IsCycle)
    (w : ZMod D.length) {s e : ℕ} (hse : s < e) (he : e ≤ D.length - 2)
    (bridge : B.Walk (dv D hD (w + 1 + (s : ZMod D.length)))
        (dv D hD (w + 1 + (e : ZMod D.length))))
    (hbr : bridge.IsPath)
    (hbr_int : ∀ z ∈ bridge.support,
      z ≠ dv D hD (w + 1 + (s : ZMod D.length)) →
      z ≠ dv D hD (w + 1 + (e : ZMod D.length)) →
      ∀ k : ℕ, k ≤ D.length - 2 → z ≠ dv D hD (w + 1 + (k : ZMod D.length))) :
    ∃ P : B.Walk (dv D hD (w + 1)) (dv D hD (w - 1)),
      P.IsPath ∧ P.length = s + bridge.length + (D.length - 2 - e) := by
  have : NeZero D.length := ⟨by have := hD.three_le_length; omega⟩
  have h3 := hD.three_le_length
  obtain ⟨arc1, ha1_p, ha1_l, ha1_s⟩ := dv_arc_path hD (w + 1) s (by omega)
  obtain ⟨arc2, ha2_p, ha2_l, ha2_s⟩ :=
    dv_arc_path hD (w + 1 + (e : ZMod D.length)) (D.length - 2 - e) (by omega)
  have h2_end : (w + 1 + (e : ZMod D.length)) + ((D.length - 2 - e : ℕ) : ZMod D.length) =
      w - 1 := by
    have hcast : ((e : ℕ) : ZMod D.length) + ((D.length - 2 - e : ℕ) : ZMod D.length) + 2 = 0 := by
      have hsum : ((e + (D.length - 2 - e) + 2 : ℕ) : ZMod D.length) = 0 := by
        rw [show e + (D.length - 2 - e) + 2 = D.length by omega, ZMod.natCast_self]
      push_cast at hsum
      exact hsum
    have h1 : w + 1 + (e : ZMod D.length) + ((D.length - 2 - e : ℕ) : ZMod D.length) + 1 = w := by
      calc w + 1 + (e : ZMod D.length) + ((D.length - 2 - e : ℕ) : ZMod D.length) + 1
          = w + (((e : ℕ) : ZMod D.length) + ((D.length - 2 - e : ℕ) : ZMod D.length) + 2) := by
              ring
        _ = w + 0 := by rw [hcast]
        _ = w := add_zero w
    calc w + 1 + (e : ZMod D.length) + ((D.length - 2 - e : ℕ) : ZMod D.length)
        = (w + 1 + (e : ZMod D.length) + ((D.length - 2 - e : ℕ) : ZMod D.length) + 1) - 1 := by
            ring
      _ = w - 1 := by rw [h1]
  let A2 : B.Walk (dv D hD (w + 1 + (e : ZMod D.length))) (dv D hD (w - 1)) :=
    arc2.copy rfl (by rw [h2_end])
  have hA2_p : A2.IsPath := by simpa [A2] using ha2_p
  have hA2_l : A2.length = D.length - 2 - e := by simpa [A2] using ha2_l
  have hidx_inj : ∀ k1 k2 : ℕ, k1 ≤ D.length - 2 → k2 ≤ D.length - 2 →
      dv D hD (w + 1 + (k1 : ZMod D.length)) = dv D hD (w + 1 + (k2 : ZMod D.length)) →
      k1 = k2 := by
    intro k1 k2 hk1 hk2 heq
    have h1 := add_left_cancel (dv_injective hD heq)
    have h2 := congrArg ZMod.val h1
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at h2
    exact h2
  have hQ1_path : (arc1.append bridge).IsPath := by
    rw [Walk.isPath_def, Walk.support_append, List.nodup_append]
    refine ⟨ha1_p.support_nodup, hbr.support_nodup.tail, fun z hz1 u hu2 hzu ↦ ?_⟩
    subst hzu
    obtain ⟨k, hk, rfl⟩ := ha1_s z hz1
    have hmem_br := List.mem_of_mem_tail hu2
    by_cases hks : k = s
    · subst hks
      have hbr_eq : bridge.support =
          dv D hD (w + 1 + (k : ZMod D.length)) :: bridge.support.tail := by
        have h := (List.cons_head_tail (Walk.support_ne_nil bridge)).symm
        rwa [Walk.head_support] at h
      have hnd := hbr.support_nodup; rw [hbr_eq, List.nodup_cons] at hnd
      exact hnd.1 hu2
    · exact hbr_int _ hmem_br
        (fun h ↦ hks (hidx_inj k s (by omega) (by omega) h))
        (fun h ↦ by have := hidx_inj k e (by omega) he h; omega)
        k (by omega) rfl
  let P : B.Walk (dv D hD (w + 1)) (dv D hD (w - 1)) := (arc1.append bridge).append A2
  have hP_path : P.IsPath := by
    rw [Walk.isPath_def, Walk.support_append, List.nodup_append]
    refine ⟨hQ1_path.support_nodup, hA2_p.support_nodup.tail, fun z hz1 u hu2 hzu ↦ ?_⟩
    subst hzu
    have hzA2 : z ∈ arc2.support := by simpa [A2] using List.mem_of_mem_tail hu2
    obtain ⟨j, hj, rfl⟩ := ha2_s z hzA2
    have hA2_eq : A2.support = dv D hD (w + 1 + (e : ZMod D.length)) :: A2.support.tail := by
      have h := (List.cons_head_tail (Walk.support_ne_nil A2)).symm
      rwa [Walk.head_support] at h
    have hj_pos : 0 < j := by
      by_contra h0
      have hj0 : j = 0 := by omega
      subst hj0
      have hnd := hA2_p.support_nodup; rw [hA2_eq, List.nodup_cons] at hnd
      rw [Nat.cast_zero, add_zero] at hu2; exact hnd.1 hu2
    have hidx_eq : w + 1 + (e : ZMod D.length) + (j : ZMod D.length) =
        w + 1 + ((e + j : ℕ) : ZMod D.length) := by push_cast; ring
    rw [Walk.support_append, List.mem_append] at hz1
    rcases hz1 with hz_a1 | hz_br
    · obtain ⟨k, hk, hkeq⟩ := ha1_s _ hz_a1
      rw [hidx_eq] at hkeq
      have := hidx_inj (e + j) k (by omega) (by omega) hkeq
      omega
    · have hmem_br := List.mem_of_mem_tail hz_br
      rw [hidx_eq] at hmem_br
      exact hbr_int _ hmem_br
        (fun h ↦ by have := hidx_inj (e + j) s (by omega) (by omega) h; omega)
        (fun h ↦ by have := hidx_inj (e + j) e (by omega) he h; omega)
        (e + j) (by omega) rfl
  refine ⟨P, hP_path, ?_⟩
  simp [P, Walk.length_append, ha1_l, hA2_l]

end ZModCycleHelpers


/-! ### 2. Menger matching and empty reachable exterior (`Q = ∅`) -/

section MengerEmptyQ

/-- **Menger matching with empty reachable exterior**: in a finite `2`-vertex-connected simple graph
`B` with a longest simple cycle `D` of length `t ≥ 4`, applying Menger's theorem in `B - U_D`
between `W_D` (vertices on `D` of degree `≥ t`) and `U_out` (vertices outside `D` of degree
`≤ t - 1`) yields `k` pairwise disjoint simple paths `P i : a i → b i` and a `k`-vertex separator
`R = {r 0, ..., r (k-1)}` such that no vertex outside `D ∪ R` is adjacent to `W_D \ R` and every
external separator vertex `r i ∈ R \ W_D` is directly adjacent to `a i`. -/
theorem exists_menger_matching_and_empty_Q [Fintype V] [DecidableEq V] [DecidableRel B.Adj]
    (h2 : B.IsVertexConnected 2)
    {v₀ : V} {D : B.Walk v₀ v₀} (hD : D.IsCycle)
    (hDmax : ∀ (w : V) (c : B.Walk w w), c.IsCycle → c.length ≤ D.length)
    (h4 : 4 ≤ D.length) :
    let Dset : Finset V := D.support.toFinset
    let U : Finset V := Finset.univ.filter fun v : V ↦ B.degree v ≤ D.length - 1
    let UD : Finset V := U ∩ Dset
    let WD : Finset V := Dset \ UD
    let Uout : Finset V := U \ Dset
    ∃ (k : ℕ) (a b : Fin k → V) (P : ∀ i : Fin k, B.Walk (a i) (b i))
      (R : Finset V) (r : Fin k → V),
      R.card = k ∧
      (∀ x ∈ R, x ∉ UD) ∧
      (∀ i : Fin k, a i ∈ WD) ∧
      (∀ i : Fin k, b i ∈ Uout) ∧
      (∀ i : Fin k, (P i).IsPath) ∧
      (∀ i : Fin k, ∀ z ∈ (P i).support, z ∈ Dset → z = a i) ∧
      (Pairwise fun i j : Fin k ↦ (P i).support.Disjoint (P j).support) ∧
      (∀ i : Fin k, r i ∈ (P i).support) ∧
      (∀ i : Fin k, r i ∈ R) ∧
      Function.Injective r ∧
      R = Finset.univ.image r ∧
      (∀ i : Fin k, ∀ z ∈ (P i).support, z ∈ R → z = r i) ∧
      (∀ w ∈ WD \ R, ∀ y : V, B.Adj w y → y ∈ Dset ∨ y ∈ R \ WD) ∧
      (∀ i : Fin k, r i ∈ R \ WD → B.Adj (a i) (r i)) := by
  dsimp only
  classical
  have : NeZero D.length := ⟨by omega⟩
  let t := D.length
  let Dset : Finset V := D.support.toFinset
  have hDset_mem : ∀ x, x ∈ Dset ↔ x ∈ D.support := fun _ ↦ List.mem_toFinset
  have hDset_card : Dset.card = t := by
    have hbij : Dset.card = (Finset.univ : Finset (ZMod D.length)).card := by
      refine Finset.card_bij (fun x hx ↦ (exists_dv_eq hD ((hDset_mem x).mp hx)).choose)
        (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
      · intro x1 hx1 x2 hx2 heq
        have h1 := (exists_dv_eq hD ((hDset_mem x1).mp hx1)).choose_spec
        have h2' := (exists_dv_eq hD ((hDset_mem x2).mp hx2)).choose_spec
        rw [← h1, ← h2', heq]
      · intro p _
        refine ⟨dv D hD p, (hDset_mem _).mpr (dv_mem_support hD p), ?_⟩
        exact dv_injective hD (exists_dv_eq hD (dv_mem_support hD p)).choose_spec
    simpa [ZMod.card, t] using hbij
  let U : Finset V := Finset.univ.filter fun v : V ↦ B.degree v ≤ t - 1
  let UD : Finset V := U ∩ Dset
  let WD : Finset V := Dset \ UD
  let Uout : Finset V := U \ Dset
  -- Step 1: Apply Menger's set-to-set theorem in `B' := B.induce (UD : Set V)ᶜ`.
  let B' := B.induce (UD : Set V)ᶜ
  let A' : Finset ↥((UD : Set V)ᶜ) := Finset.univ.filter fun x ↦ x.val ∈ WD
  let C' : Finset ↥((UD : Set V)ᶜ) := Finset.univ.filter fun x ↦ x.val ∈ Uout
  obtain ⟨k, a', b', P', R', ha', hb', hP', hint', hdisj', hsep', hR'_card⟩ :=
    exists_paths_setSeparator_card_eq (G := B') A' C'
  let a : Fin k → V := fun i ↦ (a' i).val
  let b : Fin k → V := fun i ↦ (b' i).val
  let P : ∀ i : Fin k, B.Walk (a i) (b i) :=
    fun i ↦ (P' i).map (Embedding.induce (G := B) (UD : Set V)ᶜ).toHom
  let R : Finset V := R'.image Subtype.val
  have hR_card : R.card = k := by
    rw [Finset.card_image_of_injective _ Subtype.val_injective, hR'_card]
  have hR_not_UD : ∀ x ∈ R, x ∉ UD := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨y, _, rfl⟩
    exact y.property
  have ha_WD : ∀ i : Fin k, a i ∈ WD := fun i ↦ (Finset.mem_filter.mp (ha' i)).2
  have hb_Uout : ∀ i : Fin k, b i ∈ Uout := fun i ↦ (Finset.mem_filter.mp (hb' i)).2
  have hP_path : ∀ i : Fin k, (P i).IsPath := fun i ↦ (hP' i).map Subtype.val_injective
  have hP_not_UD : ∀ (i : Fin k) (z : V), z ∈ (P i).support → z ∉ UD := by
    intro i z hz
    obtain ⟨y, _, rfl⟩ := mem_support_map_induce hz
    exact y.property
  have hP_meet_D : ∀ (i : Fin k) (z : V), z ∈ (P i).support → z ∈ Dset → z = a i := by
    intro i z hz hzD
    obtain ⟨y, hy, rfl⟩ := mem_support_map_induce hz
    by_contra hne
    have hne_a' : y ≠ a' i := fun h ↦ hne (congrArg Subtype.val h)
    have hne_b' : y ≠ b' i := fun h ↦ by
      have h1 : y.val = b i := congrArg Subtype.val h
      exact (Finset.mem_sdiff.mp (hb_Uout i)).2 (h1 ▸ hzD)
    have hnotA := (hint' i y hy hne_a' hne_b').1
    have hyWD : y.val ∈ WD := Finset.mem_sdiff.mpr ⟨hzD, y.property⟩
    exact hnotA (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyWD⟩)
  have hP_disj : Pairwise fun i j : Fin k ↦ (P i).support.Disjoint (P j).support := by
    intro i j hij
    rw [List.disjoint_left]
    intro z hzi hzj
    obtain ⟨yi, hyi, rfl⟩ := mem_support_map_induce hzi
    obtain ⟨yj, hyj, hyeq⟩ := mem_support_map_induce hzj
    have hyij : yi = yj := Subtype.ext hyeq.symm
    exact List.disjoint_left.mp (hdisj' hij) hyi (hyij ▸ hyj)
  have hsep : ∀ x ∈ WD, ∀ y ∈ Uout, ∀ q : B.Walk x y, (∀ z ∈ q.support, z ∉ UD) →
      ∃ v ∈ q.support, v ∈ R := by
    intro x hx y hy q hq_out
    have hx' : x ∉ UD := (Finset.mem_sdiff.mp hx).2
    have hy' : y ∉ UD := fun h ↦ (Finset.mem_sdiff.mp hy).2 (Finset.mem_inter.mp h).2
    let q' : B'.Walk ⟨x, hx'⟩ ⟨y, hy'⟩ := q.induce (UD : Set V)ᶜ hq_out
    obtain ⟨v, hv_supp, hv_R'⟩ := hsep' ⟨x, hx'⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)
      ⟨y, hy'⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩) q'
    refine ⟨v.val, ?_, Finset.mem_image.mpr ⟨v, hv_R', rfl⟩⟩
    exact mem_support_induce_val hv_supp
  -- Each `P i` hits `R` at a unique vertex `r i`, and `r : Fin k ↪ R` is a bijection.
  have hPi_hits_R : ∀ i : Fin k, ∃ v ∈ (P i).support, v ∈ R := fun i ↦
    hsep (a i) (ha_WD i) (b i) (hb_Uout i) (P i) (hP_not_UD i)
  let r : Fin k → V := fun i ↦ (hPi_hits_R i).choose
  have hr_supp : ∀ i : Fin k, r i ∈ (P i).support := fun i ↦ (hPi_hits_R i).choose_spec.1
  have hr_mem_R : ∀ i : Fin k, r i ∈ R := fun i ↦ (hPi_hits_R i).choose_spec.2
  have hr_inj : Function.Injective r := by
    intro i j hij
    by_contra hne
    exact List.disjoint_left.mp (hP_disj hne) (hr_supp i) (hij ▸ hr_supp j)
  have hR_eq_img : R = Finset.univ.image r := by
    refine (Finset.eq_of_subset_of_card_le (s := Finset.univ.image r) (t := R) ?_ ?_).symm
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩; exact hr_mem_R i
    · rw [Finset.card_image_of_injective _ hr_inj, Finset.card_univ, Fintype.card_fin]
      omega
  have hr_unique_on_P : ∀ (i : Fin k) (z : V), z ∈ (P i).support → z ∈ R → z = r i := by
    intro i z hz hzR
    rw [hR_eq_img] at hzR
    rcases Finset.mem_image.mp hzR with ⟨j, _, rfl⟩
    by_cases hij : i = j
    · subst hij; rfl
    · exact (List.disjoint_left.mp (hP_disj hij) hz (hr_supp j)).elim
  let Rout : Finset V := R \ WD
  have hRout_not_D : ∀ x ∈ Rout, x ∉ Dset := by
    intro x hx hxD
    have hxR := (Finset.mem_sdiff.mp hx).1
    have hxnotWD := (Finset.mem_sdiff.mp hx).2
    exact hxnotWD (Finset.mem_sdiff.mpr ⟨hxD, hR_not_UD x hxR⟩)
  -- Step 2: Define `Q` (outside vertices reachable from `WD \ R` in `B - (Dset ∪ R)`)
  -- and prove `Q = ∅`.
  let Q : Finset V := Finset.univ.filter fun x : V ↦
    ∃ (hx : x ∉ (Dset ∪ R : Finset V)) (w : V) (_ : w ∈ WD \ R)
      (z : V) (hz : z ∉ (Dset ∪ R : Finset V)),
      B.Adj w z ∧ (B.induce ((Dset ∪ R : Finset V) : Set V)ᶜ).Reachable ⟨z, hz⟩ ⟨x, hx⟩
  have hQ_out : ∀ x ∈ Q, x ∉ Dset ∧ x ∉ R := fun x hx ↦ by
    obtain ⟨hxnot, _⟩ := (Finset.mem_filter.mp hx).2
    exact not_or.mp (by simpa [Finset.mem_union] using hxnot)
  have hQ_deg : ∀ x ∈ Q, t ≤ B.degree x := by
    intro x hx
    obtain ⟨hxnot, w, hw, z, hz, hwz, hreach⟩ := (Finset.mem_filter.mp hx).2
    by_contra hlt
    have hxU : x ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
    have hxUout : x ∈ Uout := Finset.mem_sdiff.mpr ⟨hxU, (hQ_out x hx).1⟩
    obtain ⟨q⟩ := hreach
    let qmap : B.Walk z x := q.map (Embedding.induce _).toHom
    let q0 : B.Walk w x := Walk.cons hwz qmap
    have hq0_out : ∀ v ∈ q0.support, v ∉ UD ∧ v ∉ R := by
      intro v hv
      have hv0 : v = w ∨ v ∈ qmap.support := by
        simpa [q0, Walk.support_cons] using hv
      rcases hv0 with rfl | hv'
      · exact ⟨(Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hw).1).2, (Finset.mem_sdiff.mp hw).2⟩
      · obtain ⟨y, _, rfl⟩ := mem_support_map_induce hv'
        have hyn := not_or.mp (by simpa [Finset.mem_union] using y.property)
        exact ⟨fun h ↦ hyn.1 (Finset.mem_inter.mp h).2, hyn.2⟩
    obtain ⟨v, hv_supp, hv_R⟩ := hsep w (Finset.mem_sdiff.mp hw).1 x hxUout q0
      (fun v hv ↦ (hq0_out v hv).1)
    exact (hq0_out v hv_supp).2 hv_R
  have hQ_nbr_sub : ∀ x ∈ Q, ∀ y : V, B.Adj x y → y ∈ Dset ∨ y ∈ Rout ∨ y ∈ Q := by
    intro x hx y hxy
    by_cases hyD : y ∈ Dset
    · exact Or.inl hyD
    · by_cases hyR : y ∈ R
      · exact Or.inr (Or.inl (Finset.mem_sdiff.mpr ⟨hyR, fun h ↦ hyD (Finset.mem_sdiff.mp h).1⟩))
      · right; right
        obtain ⟨hxnot, w, hw, z, hz, hwz, hreach⟩ := (Finset.mem_filter.mp hx).2
        have hynot : y ∉ (Dset ∪ R : Finset V) := by simp [hyD, hyR]
        have hxy' : (B.induce ((Dset ∪ R : Finset V) : Set V)ᶜ).Adj ⟨x, hxnot⟩ ⟨y, hynot⟩ := hxy
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hynot, w, hw, z, hz, hwz,
          hreach.trans ⟨Walk.cons hxy' .nil⟩⟩
  -- For every `x ∈ Q`, `deg_{B[Q]}(x) ≥ (t + 1) / 2 - 1`.
  have hQ_inner_deg : ∀ x ∈ Q, (t + 1) / 2 - 1 ≤ (B.neighborFinset x ∩ Q).card := by
    intro x hx
    have hx_notD := (hQ_out x hx).1
    have hx_notR := (hQ_out x hx).2
    let Nx : Finset (ZMod D.length) := Finset.univ.filter fun p ↦ B.Adj x (dv D hD p)
    have hNx_card : Nx.card = (B.neighborFinset x ∩ Dset).card := by
      refine Finset.card_bij (fun p _ ↦ dv D hD p) ?_ (fun _ _ _ _ h ↦ dv_injective hD h) ?_
      · intro p hp
        exact Finset.mem_inter.mpr ⟨(B.mem_neighborFinset x _).mpr (Finset.mem_filter.mp hp).2,
          (hDset_mem _).mpr (dv_mem_support hD p)⟩
      · intro y hy
        obtain ⟨hyN, hyD⟩ := Finset.mem_inter.mp hy
        obtain ⟨p, rfl⟩ := exists_dv_eq hD ((hDset_mem y).mp hyD)
        exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (B.mem_neighborFinset x _).mp hyN⟩, rfl⟩
    let Ix : Finset (Fin k) := Finset.univ.filter fun i : Fin k ↦
      r i ∈ Rout ∧ B.Adj x (r i) ∧ x ∉ (P i).support
    have hRout_card : (B.neighborFinset x ∩ Rout).card ≤ Ix.card + 1 := by
      let Sx : Finset (Fin k) := Finset.univ.filter fun i : Fin k ↦ r i ∈ Rout ∧ B.Adj x (r i)
      have hSx_eq : (B.neighborFinset x ∩ Rout).card = Sx.card := by
        refine (Finset.card_bij (fun i _ ↦ r i) ?_ (fun _ _ _ _ h ↦ hr_inj h) ?_).symm
        · intro i hi
          obtain ⟨hiR, hiA⟩ := (Finset.mem_filter.mp hi).2
          exact Finset.mem_inter.mpr ⟨(B.mem_neighborFinset x _).mpr hiA, hiR⟩
        · intro y hy
          obtain ⟨hyN, hyR⟩ := Finset.mem_inter.mp hy
          have hyR' : y ∈ R := (Finset.mem_sdiff.mp hyR).1
          rw [hR_eq_img] at hyR'
          rcases Finset.mem_image.mp hyR' with ⟨i, _, rfl⟩
          exact ⟨i, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, hyR, (B.mem_neighborFinset x _).mp hyN⟩, rfl⟩
      rw [hSx_eq]
      have hdiff_le1 : (Sx \ Ix).card ≤ 1 := by
        refine Finset.card_le_one.mpr fun i hi j hj ↦ ?_
        have hi_in : x ∈ (P i).support := by
          have hi1 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hi).1).2
          have hi2 := (Finset.mem_sdiff.mp hi).2
          by_contra hnot
          exact hi2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi1.1, hi1.2, hnot⟩)
        have hj_in : x ∈ (P j).support := by
          have hj1 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hj).1).2
          have hj2 := (Finset.mem_sdiff.mp hj).2
          by_contra hnot
          exact hj2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj1.1, hj1.2, hnot⟩)
        by_contra hij
        exact List.disjoint_left.mp (hP_disj hij) hi_in hj_in
      have hsub : Ix ⊆ Sx := fun i hi ↦ by
        obtain ⟨h1, h2, _⟩ := (Finset.mem_filter.mp hi).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩
      have hcard_sdiff := Finset.card_sdiff_add_card_eq_card hsub
      omega
    -- Map each `i ∈ Ix` to the `ZMod D.length` index of `a i ∈ WD ⊆ Dset`.
    let idxA : Fin k → ZMod D.length := fun i ↦
      (exists_dv_eq hD ((hDset_mem (a i)).mp (Finset.mem_sdiff.mp (ha_WD i)).1)).choose
    have hidxA_eq : ∀ i : Fin k, dv D hD (idxA i) = a i := fun i ↦
      (exists_dv_eq hD ((hDset_mem (a i)).mp (Finset.mem_sdiff.mp (ha_WD i)).1)).choose_spec
    have hidxA_inj : Function.Injective idxA := by
      intro i j hij
      have haeq : a i = a j := (hidxA_eq i).symm.trans ((congrArg (dv D hD) hij).trans (hidxA_eq j))
      by_contra hne
      have hj_st : a i ∈ (P j).support := by
        have h : ∀ u : V, u = a j → u ∈ (P j).support := by
          rintro _ rfl; exact (P j).start_mem_support
        exact h (a i) haeq
      exact List.disjoint_left.mp (hP_disj hne) (P i).start_mem_support hj_st
    let Zx : Finset (ZMod D.length) := Ix.image idxA
    have hZx_card : Zx.card = Ix.card := Finset.card_image_of_injective Ix hidxA_inj
    -- Helper: for `i ∈ Ix`, build a path in `B` from `x` to a neighbor `u` of `a i`,
    -- all outside `Dset`, lying in `{x} ∪ (P i).support \ {a i}`, of length ≥ 1.
    have hex_leg : ∀ i ∈ Ix, ∃ (u : V) (L : B.Walk x u),
        L.IsPath ∧ 1 ≤ L.length ∧ B.Adj u (a i) ∧
        (∀ z ∈ L.support, z ∉ D.support ∧ (z = x ∨ z ∈ (P i).support)) := by
      intro i hi
      obtain ⟨hr_out, hxr, hx_notP⟩ := (Finset.mem_filter.mp hi).2
      let pref := (P i).takeUntil (r i) (hr_supp i)
      have hpref_path : pref.IsPath := (hP_path i).takeUntil _
      have hpref_pos : 1 ≤ pref.length := by
        by_contra h0
        have heq : a i = r i := Walk.eq_of_length_eq_zero (p := pref) (by omega)
        exact hRout_not_D (r i) hr_out (heq ▸ (Finset.mem_sdiff.mp (ha_WD i)).1)
      have hcons : ∀ {s t : V} (w : B.Walk s t), 1 ≤ w.length →
          ∃ (u : V) (hau : B.Adj s u) (tail : B.Walk u t), w = Walk.cons hau tail := by
        rintro s t (_ | ⟨hau, tail⟩) h
        · simp at h
        · exact ⟨_, hau, tail, rfl⟩
      obtain ⟨u, hau, tail, hpref_def⟩ := hcons pref hpref_pos
      have htail_path : tail.IsPath := (hpref_def ▸ hpref_path).of_cons
      have htail_inP : ∀ z ∈ tail.support, z ∈ (P i).support ∧ z ≠ a i := by
        intro z hz
        have hz_pref : z ∈ pref.support := by
          rw [hpref_def, Walk.support_cons]; exact List.mem_cons_of_mem _ hz
        have hz_P : z ∈ (P i).support :=
          Walk.support_takeUntil_subset_support (P i) (hr_supp i) hz_pref
        refine ⟨hz_P, fun hza ↦ ?_⟩
        have hnd := (hpref_def ▸ hpref_path).support_nodup
        rw [Walk.support_cons, List.nodup_cons] at hnd
        exact hnd.1 (hza ▸ hz)
      let L : B.Walk x u := Walk.cons hxr tail.reverse
      have hL_path : L.IsPath := Walk.IsPath.cons htail_path.reverse fun hmem ↦ by
        rw [Walk.support_reverse, List.mem_reverse] at hmem
        exact hx_notP (htail_inP x hmem).1
      refine ⟨u, L, hL_path, by simp [L], hau.symm, fun z hz ↦ ?_⟩
      rw [Walk.support_cons, List.mem_cons] at hz
      rcases hz with hzx | hz'
      · rw [hzx]; exact ⟨fun h ↦ hx_notD ((hDset_mem x).mpr h), Or.inl rfl⟩
      · rw [Walk.support_reverse, List.mem_reverse] at hz'
        have h1 := htail_inP z hz'
        exact ⟨fun h ↦ h1.2 (hP_meet_D i z h1.1 ((hDset_mem z).mpr h)), Or.inr h1.1⟩
    -- Verify the 6 spacing conditions of `card_add_card_le_half_of_zmod_spacing` for `Nx, Zx`.
    have h1_val : (1 : ZMod D.length).val = 1 := by
      rw [← Nat.cast_one, ZMod.val_natCast_of_lt (by omega)]
    have h2_val : (2 : ZMod D.length).val = 2 := by
      rw [show (2 : ZMod D.length) = ((2 : ℕ) : ZMod D.length) from rfl,
        ZMod.val_natCast_of_lt (by omega)]
    have h3_val : (3 : ZMod D.length).val = 3 := by
      rw [show (3 : ZMod D.length) = ((3 : ℕ) : ZMod D.length) from rfl,
        ZMod.val_natCast_of_lt (by omega)]
    have h1_ne0 : (1 : ZMod D.length) ≠ 0 := fun h ↦ by
      have := congrArg ZMod.val h; rw [h1_val, ZMod.val_zero] at this; omega
    have h2_ne0 : (2 : ZMod D.length) ≠ 0 := fun h ↦ by
      have := congrArg ZMod.val h; rw [h2_val, ZMod.val_zero] at this; omega
    have h3_ne0 : (3 : ZMod D.length) ≠ 0 := fun h ↦ by
      have := congrArg ZMod.val h; rw [h3_val, ZMod.val_zero] at this; omega
    have hspace := card_add_card_le_half_of_zmod_spacing (t := D.length) h4 Nx Zx
      (fun p hp hp1 ↦ by
        have hpx : B.Adj (dv D hD p) x := (Finset.mem_filter.mp hp).2.symm
        have hxp1 : B.Adj x (dv D hD (p + 1)) := (Finset.mem_filter.mp hp1).2
        have hgap := dv_forward_gap_ge hD hDmax
          (fun h ↦ h1_ne0 (add_left_cancel (h.symm.trans (add_zero p).symm)))
          hpx hxp1 .nil Walk.IsPath.nil
          (by simp [show x ∉ D.support from fun h ↦ hx_notD ((hDset_mem x).mpr h)])
        have hsub : (p + 1) - p = (1 : ZMod D.length) := by ring
        rw [hsub, h1_val] at hgap; simp at hgap)
      (fun p hp hq ↦ by
        rcases Finset.mem_image.mp hq with ⟨i, hi, hiq⟩
        obtain ⟨u, L, hL_p, hL_l, hu_adj, hL_s⟩ := hex_leg i hi
        have hpx : B.Adj (dv D hD p) x := (Finset.mem_filter.mp hp).2.symm
        have huq : B.Adj u (dv D hD (p + 1)) := by rw [← hiq, hidxA_eq i]; exact hu_adj
        have hgap := dv_forward_gap_ge hD hDmax
          (fun h ↦ h1_ne0 (add_left_cancel (h.symm.trans (add_zero p).symm)))
          hpx huq L hL_p (fun z hz ↦ (hL_s z hz).1)
        have hsub : (p + 1) - p = (1 : ZMod D.length) := by ring
        rw [hsub, h1_val] at hgap; omega)
      (fun p hp hq ↦ by
        rcases Finset.mem_image.mp hq with ⟨i, hi, hiq⟩
        obtain ⟨u, L, hL_p, hL_l, hu_adj, hL_s⟩ := hex_leg i hi
        have hpx : B.Adj (dv D hD p) x := (Finset.mem_filter.mp hp).2.symm
        have huq : B.Adj u (dv D hD (p + 2)) := by rw [← hiq, hidxA_eq i]; exact hu_adj
        have hgap := dv_forward_gap_ge hD hDmax
          (fun h ↦ h2_ne0 (add_left_cancel (h.symm.trans (add_zero p).symm)))
          hpx huq L hL_p (fun z hz ↦ (hL_s z hz).1)
        have hsub : (p + 2) - p = (2 : ZMod D.length) := by ring
        rw [hsub, h2_val] at hgap; omega)
      (fun q hq hp ↦ by
        rcases Finset.mem_image.mp hq with ⟨i, hi, rfl⟩
        obtain ⟨u, L, hL_p, hL_l, hu_adj, hL_s⟩ := hex_leg i hi
        have hqu : B.Adj (dv D hD (idxA i)) u := by rw [hidxA_eq i]; exact hu_adj.symm
        have hxp : B.Adj x (dv D hD (idxA i + 1)) := (Finset.mem_filter.mp hp).2
        have hgap := dv_forward_gap_ge hD hDmax
          (fun h ↦ h1_ne0 (add_left_cancel (h.symm.trans (add_zero _).symm)))
          hqu hxp L.reverse hL_p.reverse
          (fun z hz ↦ (hL_s z (by rwa [Walk.support_reverse, List.mem_reverse] at hz)).1)
        have hsub : (idxA i + 1) - idxA i = (1 : ZMod D.length) := by ring
        rw [hsub, h1_val, Walk.length_reverse] at hgap; omega)
      (fun q hq hp ↦ by
        rcases Finset.mem_image.mp hq with ⟨i, hi, rfl⟩
        obtain ⟨u, L, hL_p, hL_l, hu_adj, hL_s⟩ := hex_leg i hi
        have hqu : B.Adj (dv D hD (idxA i)) u := by rw [hidxA_eq i]; exact hu_adj.symm
        have hxp : B.Adj x (dv D hD (idxA i + 2)) := (Finset.mem_filter.mp hp).2
        have hgap := dv_forward_gap_ge hD hDmax
          (fun h ↦ h2_ne0 (add_left_cancel (h.symm.trans (add_zero _).symm)))
          hqu hxp L.reverse hL_p.reverse
          (fun z hz ↦ (hL_s z (by rwa [Walk.support_reverse, List.mem_reverse] at hz)).1)
        have hsub : (idxA i + 2) - idxA i = (2 : ZMod D.length) := by ring
        rw [hsub, h2_val, Walk.length_reverse] at hgap; omega)
      (fun q hq hq3 ↦ by
        rcases Finset.mem_image.mp hq with ⟨i, hi, rfl⟩
        rcases Finset.mem_image.mp hq3 with ⟨j, hj, hjq⟩
        have hij : i ≠ j := fun h ↦ by
          subst h; exact h3_ne0 (add_left_cancel (hjq.symm.trans (add_zero _).symm))
        obtain ⟨ui, Li, hLi_p, hLi_l, hui, hLi_s⟩ := hex_leg i hi
        obtain ⟨uj, Lj, hLj_p, hLj_l, huj, hLj_s⟩ := hex_leg j hj
        let Lij : B.Walk ui uj := Li.reverse.append Lj
        have hLij_path : Lij.IsPath := by
          rw [Walk.isPath_def, Walk.support_append, List.nodup_append]
          refine ⟨hLi_p.reverse.support_nodup, hLj_p.support_nodup.tail, fun z hzi w hwj hzw ↦ ?_⟩
          subst hzw
          rw [Walk.support_reverse, List.mem_reverse] at hzi
          rcases (hLi_s z hzi).2 with hzx | hzPi
          · have hLj_eq : Lj.support = x :: Lj.support.tail := by
              have h := (List.cons_head_tail (Walk.support_ne_nil Lj)).symm
              rwa [Walk.head_support] at h
            have hnd := hLj_p.support_nodup; rw [hLj_eq, List.nodup_cons] at hnd
            exact hnd.1 (hzx ▸ hwj)
          · rcases (hLj_s z (List.mem_of_mem_tail hwj)).2 with hzx | hzPj
            · exact (Finset.mem_filter.mp hi).2.2.2 (hzx ▸ hzPi)
            · exact List.disjoint_left.mp (hP_disj hij) hzPi hzPj
        have hLij_out : ∀ z ∈ Lij.support, z ∉ D.support := by
          intro z hz
          rw [Walk.support_append, List.mem_append] at hz
          rcases hz with hzi | hzj
          · rw [Walk.support_reverse, List.mem_reverse] at hzi; exact (hLi_s z hzi).1
          · exact (hLj_s z (List.mem_of_mem_tail hzj)).1
        have hqu : B.Adj (dv D hD (idxA i)) ui := by rw [hidxA_eq i]; exact hui.symm
        have huj' : B.Adj uj (dv D hD (idxA i + 3)) := by rw [← hjq, hidxA_eq j]; exact huj
        have hgap := dv_forward_gap_ge hD hDmax
          (fun h ↦ h3_ne0 (add_left_cancel (h.symm.trans (add_zero _).symm)))
          hqu huj' Lij hLij_path hLij_out
        have hsub : (idxA i + 3) - idxA i = (3 : ZMod D.length) := by ring
        rw [hsub, h3_val, Walk.length_append, Walk.length_reverse] at hgap
        omega)
    have hsub_nbr : B.neighborFinset x ⊆
        (B.neighborFinset x ∩ Dset) ∪ ((B.neighborFinset x ∩ Rout) ∪ (B.neighborFinset x ∩ Q)) := by
      intro y hy
      rcases hQ_nbr_sub x hx y ((B.mem_neighborFinset x y).mp hy) with hyD | hyR | hyQ
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hy, hyD⟩)
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hy, hyR⟩))
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hy, hyQ⟩))
    have hcard_tot := Finset.card_le_card hsub_nbr
    have hu1 := Finset.card_union_le (B.neighborFinset x ∩ Dset)
      ((B.neighborFinset x ∩ Rout) ∪ (B.neighborFinset x ∩ Q))
    have hu2 := Finset.card_union_le (B.neighborFinset x ∩ Rout) (B.neighborFinset x ∩ Q)
    have hdx := hQ_deg x hx
    rw [← card_neighborFinset_eq_degree] at hdx
    omega
  -- Prove `Q = ∅` via end-block extraction + Dirac/Ore + 2-disjoint-paths gluing!
  have hQ_empty : Q = ∅ := by
    by_contra hQ_ne
    obtain ⟨x₀, hx₀⟩ := Finset.ne_empty_iff_nonempty.mp hQ_ne
    let BQ := B.induce (Q : Set V)
    let Q₀ : Finset V := Q.filter fun x ↦ ∃ hx : x ∈ Q, BQ.Reachable ⟨x₀, hx₀⟩ ⟨x, hx⟩
    have hQ₀_sub : Q₀ ⊆ Q := Finset.filter_subset _ Q
    have hQ₀_closed : ∀ x ∈ Q₀, ∀ y ∈ Q, B.Adj x y → y ∈ Q₀ := by
      intro x hx y hy hxy
      obtain ⟨hxQ, hreach⟩ := (Finset.mem_filter.mp hx).2
      have hxy' : BQ.Adj ⟨x, hxQ⟩ ⟨y, hy⟩ := hxy
      exact Finset.mem_filter.mpr ⟨hy, hy, hreach.trans ⟨Walk.cons hxy' .nil⟩⟩
    have hQ₀_conn : (B.induce (Q₀ : Set V)).Connected := by
      have : Nonempty (Q₀ : Set V) :=
        ⟨⟨x₀, Finset.mem_filter.mpr ⟨hx₀, hx₀, Reachable.refl _⟩⟩⟩
      refine ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ ?_⟩
      obtain ⟨hxQ, hrx⟩ := (Finset.mem_filter.mp hx).2
      obtain ⟨hyQ, hry⟩ := (Finset.mem_filter.mp hy).2
      obtain ⟨q⟩ := hrx.symm.trans hry
      refine ⟨(q.map (Embedding.induce _).toHom).induce (Q₀ : Set V) fun z hz ↦ ?_⟩
      obtain ⟨w, hw, rfl⟩ := mem_support_map_induce hz
      exact Finset.mem_filter.mpr ⟨w.property, w.property, hrx.trans ⟨q.takeUntil w hw⟩⟩
    set d := (t + 1) / 2 - 1
    have hd_pos : 1 ≤ d := by omega
    have hQ₀_deg : ∀ x : (Q₀ : Set V), d ≤ (B.induce (Q₀ : Set V)).degree x := by
      intro x
      have hsub : B.neighborFinset x.val ∩ Q ⊆
          ((B.induce (Q₀ : Set V)).neighborFinset x).map (Function.Embedding.subtype _) := by
        intro y hy
        obtain ⟨hyN, hyQ⟩ := Finset.mem_inter.mp hy
        have hyQ₀ := hQ₀_closed x.val x.property y hyQ ((B.mem_neighborFinset x.val y).mp hyN)
        rw [Finset.mem_map]
        exact ⟨⟨y, hyQ₀⟩,
          (mem_neighborFinset _ x ⟨y, hyQ₀⟩).mpr ((B.mem_neighborFinset x.val y).mp hyN), rfl⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_map, card_neighborFinset_eq_degree] at hle
      exact (hQ_inner_deg x.val (hQ₀_sub x.property)).trans hle
    have hQ₀_card2 : 2 ≤ Fintype.card (Q₀ : Set V) := by
      have h1 := hQ₀_deg ⟨x₀, Finset.mem_filter.mpr ⟨hx₀, hx₀, Reachable.refl _⟩⟩
      have h2' := (B.induce (Q₀ : Set V)).degree_lt_card_verts
        ⟨x₀, Finset.mem_filter.mpr ⟨hx₀, hx₀, Reachable.refl _⟩⟩
      omega
    obtain ⟨S', c₀', hc₀'_S', hS'_card2, hS'_closed, hS'_type⟩ :=
      exists_end_block_of_connected hQ₀_conn hQ₀_card2
    let S : Finset V := S'.image Subtype.val
    have hS_card : S.card = S'.card := Finset.card_image_of_injective _ Subtype.val_injective
    have hS_sub_Q₀ : S ⊆ Q₀ := fun x hx ↦ by
      rcases Finset.mem_image.mp hx with ⟨y, _, rfl⟩; exact y.property
    have hS_disj_D : ∀ x ∈ S, x ∉ D.support := fun x hx hxD ↦
      (hQ_out x (hQ₀_sub (hS_sub_Q₀ hx))).1 ((hDset_mem x).mpr hxD)
    have hS_deg : ∀ x : (S : Set V), x.val ≠ c₀'.val → d ≤ (B.induce (S : Set V)).degree x := by
      intro x hxne
      have hx_in_S' : (⟨x.val, hS_sub_Q₀ x.property⟩ : (Q₀ : Set V)) ∈ S' := by
        rcases Finset.mem_image.mp x.property with ⟨y, hy, hyeq⟩
        have : y = ⟨x.val, hS_sub_Q₀ x.property⟩ := Subtype.ext hyeq
        exact this ▸ hy
      have hsub : ((B.induce
          (Q₀ : Set V)).neighborFinset ⟨x.val, hS_sub_Q₀ x.property⟩).image Subtype.val ⊆
          ((B.induce (S : Set V)).neighborFinset x).image Subtype.val := by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨z, hz, rfl⟩
        have hadj : (B.induce (Q₀ : Set V)).Adj ⟨x.val, hS_sub_Q₀ x.property⟩ z :=
          (mem_neighborFinset _ _ _).mp hz
        have hzS' : z ∈ S' := hS'_closed _ hx_in_S' (fun h ↦ hxne (congrArg Subtype.val h)) z hadj
        have hzS : z.val ∈ S := Finset.mem_image.mpr ⟨z, hzS', rfl⟩
        exact Finset.mem_image.mpr ⟨⟨z.val, hzS⟩,
            (mem_neighborFinset _ x ⟨z.val, hzS⟩).mpr hadj, rfl⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ Subtype.val_injective,
        Finset.card_image_of_injective _ Subtype.val_injective,
        card_neighborFinset_eq_degree, card_neighborFinset_eq_degree] at hle
      exact (hQ₀_deg ⟨x.val, hS_sub_Q₀ x.property⟩).trans hle
    have hcardS : Fintype.card (S : Set V) = S.card := by simp
    -- Dispatch end-block cases: each gives a cycle in `B` of length ≥ `t + 1`,
    -- contradicting `hDmax`!
    have hS_long_cyc : ∃ (w : V) (C : B.Walk w w), C.IsCycle ∧ t + 1 ≤ C.length := by
      rcases hS'_type with ⟨hS'2, u', hu'S', hu'ne, hcu'⟩ | hS'_2conn
      · -- Case `S.card = 2`: forces `d = 1` (`t = 4`) and edge between the two vertices of `S`.
        have hd1 : d = 1 := by
          have huS : u'.val ∈ S := Finset.mem_image.mpr ⟨u', hu'S', rfl⟩
          have h1 := hS_deg ⟨u'.val, huS⟩ (fun h ↦ hu'ne (Subtype.ext h))
          have h2' := (B.induce (S : Set V)).degree_lt_card_verts ⟨u'.val, huS⟩
          rw [hcardS, hS_card, hS'2] at h2'
          omega
        obtain ⟨w, C, hC, hClen⟩ := exists_cycle_of_two_disjoint_paths_from_set_to_cycle h2 hD
          (by omega : 2 ≤ S.card) hS_disj_D (d := 1) fun u hu v hv huv ↦ by
            have hPair : S = {c₀'.val, u'.val} := by
              refine (Finset.eq_of_subset_of_card_le (s := {c₀'.val, u'.val}) (t := S) ?_ ?_).symm
              · intro z hz
                simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                rcases hz with rfl | rfl
                · exact Finset.mem_image.mpr ⟨c₀', hc₀'_S', rfl⟩
                · exact Finset.mem_image.mpr ⟨u', hu'S', rfl⟩
              · rw [Finset.card_pair (fun h ↦ hu'ne (Subtype.ext h.symm)), hS_card, hS'2]
            rw [hPair, Finset.mem_insert, Finset.mem_singleton] at hu hv
            have hcuB : B.Adj c₀'.val u'.val := hcu'
            rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
            · exact (huv rfl).elim
            · exact ⟨Walk.cons hcuB .nil,
                Walk.IsPath.cons Walk.IsPath.nil
                  (by simp only [Walk.support_nil, List.mem_singleton]; exact huv),
                by simp, by
                  intro z hz
                  simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
                    List.not_mem_nil, or_false] at hz
                  rw [hPair]; simp only [Finset.mem_insert, Finset.mem_singleton]; exact hz⟩
            · exact ⟨Walk.cons hcuB.symm .nil,
                Walk.IsPath.cons Walk.IsPath.nil
                  (by simp only [Walk.support_nil, List.mem_singleton]; exact huv),
                by simp, by
                  intro z hz
                  simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
                    List.not_mem_nil, or_false] at hz
                  rw [hPair]; simp only [Finset.mem_insert, Finset.mem_singleton]
                  exact hz.symm⟩
            · exact (huv rfl).elim
        exact ⟨w, C, hC, by omega⟩
      · -- Case `S'` is 2-vertex-connected, hence `B.induce (S : Set V)` is 2-vertex-connected!
        have hS_2conn : (B.induce (S : Set V)).IsVertexConnected 2 := by
          let e : ((B.induce (Q₀ : Set V)).induce (S' : Set (Q₀ : Set V))) ≃g
              (B.induce (S : Set V)) :=
            { toFun := fun x ↦ ⟨x.val.val, Finset.mem_image.mpr ⟨x.val, x.property, rfl⟩⟩
              invFun := fun y ↦ ⟨⟨y.val, hS_sub_Q₀ y.property⟩, by
                rcases Finset.mem_image.mp y.property with ⟨z, hz, hzeq⟩
                have : z = ⟨y.val, hS_sub_Q₀ y.property⟩ := Subtype.ext hzeq
                exact this ▸ hz⟩
              left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
              right_inv := fun ⟨_, _⟩ ↦ rfl
              map_rel_iff' := Iff.rfl }
          rw [isVertexConnected_iff] at hS'_2conn ⊢
          refine ⟨?_, fun s hs ⟨x, hx⟩ ⟨y, hy⟩ ↦ ?_⟩
          · rw [← ENat.card_congr e.toEquiv]; exact hS'_2conn.1
          · have hs' : (e.symm '' s).encard < 2 := by
              rwa [e.symm.injective.encard_image]
            have hx' : e.symm x ∉ e.symm '' s := fun ⟨z, hz, hzx⟩ ↦
              hx (e.symm.injective hzx ▸ hz)
            have hy' : e.symm y ∉ e.symm '' s := fun ⟨z, hz, hzy⟩ ↦
              hy (e.symm.injective hzy ▸ hz)
            obtain ⟨q⟩ := hS'_2conn.2 hs' ⟨e.symm x, hx'⟩ ⟨e.symm y, hy'⟩
            let f : ((B.induce (Q₀ : Set V)).induce (S' : Set (Q₀ : Set V))).induce
                (e.symm '' s)ᶜ →g (B.induce (S : Set V)).induce sᶜ :=
              { toFun := fun z ↦ ⟨e z.val, fun hzs ↦
                  z.property ⟨e z.val, hzs, e.symm_apply_apply z.val⟩⟩
                map_rel' := fun hadj ↦ e.map_rel_iff.mpr hadj }
            exact ⟨(q.map f).copy (Subtype.ext (e.apply_symm_apply x))
              (Subtype.ext (e.apply_symm_apply y))⟩
        by_cases hd1 : d = 1
        · -- `d = 1` (`t = 4`): `B[S]` is connected so every distinct pair has a path of length ≥ 1!
          obtain ⟨w, C, hC, hClen⟩ := exists_cycle_of_two_disjoint_paths_from_set_to_cycle h2 hD
            (by omega : 2 ≤ S.card) hS_disj_D (d := 1) fun u hu v hv huv ↦ by
              have hpre := (isVertexConnected_iff.mp hS_2conn).2 (s := ∅) (by simp)
              obtain ⟨q⟩ := hpre ⟨⟨u, hu⟩, by simp⟩ ⟨⟨v, hv⟩, by simp⟩
              let qP := q.toPath
              let q1 := qP.val.map (Embedding.induce (G := B.induce (S : Set V)) _).toHom
              let qS : B.Walk u v := q1.map (Embedding.induce (S : Set V)).toHom
              have hqS_path : qS.IsPath :=
                (qP.property.map Subtype.val_injective).map Subtype.val_injective
              have hqS_pos : 1 ≤ qS.length := by
                by_contra h0; exact huv (Walk.eq_of_length_eq_zero (p := qS) (by omega))
              refine ⟨qS, hqS_path, hqS_pos, fun z hz ↦ ?_⟩
              obtain ⟨y, _, rfl⟩ := mem_support_map_induce hz
              exact y.property
          exact ⟨w, C, hC, by omega⟩
        · have hd2 : 2 ≤ d := by omega
          have hc₀S : c₀'.val ∈ S := Finset.mem_image.mpr ⟨c₀', hc₀'_S', rfl⟩
          by_cases hbig : 2 * d - 1 ≤ S.card
          · -- Dirac with 1 exceptional vertex gives cycle `C_Q` in `B[S]` of length ≥ `2 * d - 1`!
            obtain ⟨w1, c1, hc1, hc1_len⟩ :=
              exists_isCycle_length_ge_min_of_isVertexConnected_two_except_one
                hS_2conn ⟨c₀'.val, hc₀S⟩ hd2 (fun v hv ↦ hS_deg v (fun h ↦ hv (Subtype.ext h)))
            let C1 : B.Walk w1.val w1.val := c1.map (Embedding.induce (S : Set V)).toHom
            have hC1 : C1.IsCycle := hc1.map Subtype.val_injective
            have hC1_len : 2 * d - 1 ≤ C1.length := by
              have hlen : C1.length = c1.length := Walk.length_map _ c1
              rw [hlen]
              rw [hcardS] at hc1_len
              omega
            have hC1_disj : ∀ z ∈ C1.support, z ∉ D.support := by
              intro z hz
              obtain ⟨y, _, rfl⟩ := mem_support_map_induce hz
              exact hS_disj_D y.val y.property
            obtain ⟨w, C, hC, hClen⟩ :=
              exists_cycle_of_two_disjoint_paths_between_cycles h2 hC1 hD hC1_disj
            exact ⟨w, C, hC, by omega⟩
          · -- Small block (`S.card ≤ 2 * d - 2`): Ore Hamiltonian-connectedness gives paths ≥ `d`!
            obtain ⟨w, C, hC, hClen⟩ := exists_cycle_of_two_disjoint_paths_from_set_to_cycle h2 hD
              (by omega : 2 ≤ S.card) hS_disj_D (d := d) fun u hu v hv huv ↦ by
                obtain ⟨q, hq, hqlen⟩ :=
                  exists_isPath_length_ge_of_isVertexConnected_two_except_one_small
                    hS_2conn ⟨c₀'.val, hc₀S⟩ hd2 (by rw [hcardS]; omega)
                    (fun x hx ↦ hS_deg x (fun h ↦ hx (Subtype.ext h)))
                    (u₁ := ⟨u, hu⟩) (u₂ := ⟨v, hv⟩) (fun h ↦ huv (congrArg Subtype.val h))
                let qB : B.Walk u v := q.map (Embedding.induce (S : Set V)).toHom
                have hqB_len : qB.length = q.length := Walk.length_map _ q
                refine ⟨qB, hq.map Subtype.val_injective, by rw [hqB_len]; exact hqlen,
                  fun z hz ↦ ?_⟩
                obtain ⟨y, _, rfl⟩ := mem_support_map_induce hz
                exact y.property
            exact ⟨w, C, hC, by omega⟩
    obtain ⟨w, C, hC, hClen⟩ := hS_long_cyc
    have hle := hDmax w C hC
    omega
  -- Step 3: Consequences of `Q = ∅`!
  -- (3a) Every `w ∈ WD \ R` has `N_B(w) ⊆ Dset ∪ Rout`.
  have hWD_nbr_sub : ∀ w ∈ WD \ R, ∀ y : V, B.Adj w y → y ∈ Dset ∨ y ∈ Rout := by
    intro w hw y hwy
    by_cases hyD : y ∈ Dset
    · exact Or.inl hyD
    · by_cases hyR : y ∈ R
      · exact Or.inr (Finset.mem_sdiff.mpr ⟨hyR, fun h ↦ hyD (Finset.mem_sdiff.mp h).1⟩)
      · exfalso
        have hynot : y ∉ (Dset ∪ R : Finset V) := by simp [hyD, hyR]
        have hyQ : y ∈ Q := Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hynot, w, hw, y, hynot, hwy, Reachable.refl _⟩
        rw [hQ_empty] at hyQ
        exact Finset.notMem_empty y hyQ
  -- (3b) Every `i : Fin k` with `r i ∈ Rout` satisfies `B.Adj (a i) (r i)`!
  have har_adj : ∀ i : Fin k, r i ∈ Rout → B.Adj (a i) (r i) := by
    intro i hiRout
    let pref := (P i).takeUntil (r i) (hr_supp i)
    have hpref_pos : 1 ≤ pref.length := by
      by_contra h0
      have heq : a i = r i := Walk.eq_of_length_eq_zero (p := pref) (by omega)
      exact hRout_not_D (r i) hiRout (heq ▸ (Finset.mem_sdiff.mp (ha_WD i)).1)
    have hai_notR : a i ∉ R := fun h ↦
      hRout_not_D (r i) hiRout
        ((hr_unique_on_P i (a i) (P i).start_mem_support h) ▸ (Finset.mem_sdiff.mp (ha_WD i)).1)
    let z := pref.getVert 1
    have haz : B.Adj (a i) z := by
      have h := pref.adj_getVert_succ (i := 0) (by omega)
      simpa [z, pref] using h
    have hz_inP : z ∈ (P i).support :=
      Walk.support_takeUntil_subset_support (P i) (hr_supp i) (Walk.getVert_mem_support pref 1)
    have hz_ne_a : z ≠ a i := haz.ne'
    have hz_notD : z ∉ Dset := fun hzD ↦ hz_ne_a (hP_meet_D i z hz_inP hzD)
    rcases hWD_nbr_sub (a i) (Finset.mem_sdiff.mpr ⟨ha_WD i, hai_notR⟩) z haz with hzD | hzRout
    · exact (hz_notD hzD).elim
    · have hzr : z = r i := hr_unique_on_P i z hz_inP (Finset.mem_sdiff.mp hzRout).1
      exact hzr ▸ haz
  exact ⟨k, a, b, P, R, r, hR_card, hR_not_UD, ha_WD, hb_Uout, hP_path, hP_meet_D, hP_disj,
    hr_supp, hr_mem_R, hr_inj, hR_eq_img, hr_unique_on_P, hWD_nbr_sub, har_adj⟩

end MengerEmptyQ

end PaperLib.SimpleGraph
