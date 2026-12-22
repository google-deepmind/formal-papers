module

public import PaperLib.Combinatorics.ExtremalGraphTheory.ExtendedCycle

import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import PaperLib.Combinatorics.ExtremalGraphTheory.CycleGap
import PaperLib.Combinatorics.ExtremalGraphTheory.CycleGluing
import PaperLib.Combinatorics.ExtremalGraphTheory.BlockBranch
import PaperLib.Combinatorics.ExtremalGraphTheory.CycleSuborder

/-!
# Component Circumference Lower Bound for Longest Extended Cycles

This module proves **Claim (II)** (`ExtCycle.IsLongest.component_circumference_bound`), the
unconditional minimum-degree lower bound on the order of a longest extended cycle in terms of the
extended circumference of its complement subgraph `G - C`:

> For any finite simple graph `G` and any longest extended cycle `C` in `G`, if
> `1 ≤ t ≤ G.minDegree` where `t = (G.induce C.vertsᶜ).extCircumference`, then
> `(t + 1) * (G.minDegree - t + 1) ≤ C.order`.

The proof splits by the value of `t`:
- `t = G.minDegree`: immediate from Dirac's bound `G.minDegree + 1 ≤ G.extCircumference`.
- `t = 1`: `G - C` is edgeless (`G - C = ⊥`), so any vertex outside `C` has at least `δ`
  non-consecutive neighbors on `C`, giving `2 * δ ≤ C.order`.
- `t ∈ {2, 3}`: the two endpoints of a longest simple path in `G - C` each have degree at most
  `t - 1` inside `G - C`, hence at least `δ - t + 1` neighbors on `C`, and are joined by a path
  of length at least `t - 1` in `G - C`; `cycle_order_ge_of_cycle_suborder` yields
  `(t + 1) * (δ - t + 1) ≤ C.order`.
- `4 ≤ t`: extracting a maximal `2`-vertex-connected block `B` containing a longest cycle `D` of
  length `t` in `G - C` together with disjoint external branch paths (`BlockBranch`),
  applying `exists_cycle_suborder_of_isVertexConnected_two` inside `B`, and gluing paths back into
  `G - C` yields the hypotheses of `cycle_order_ge_of_cycle_suborder`.

## Main declarations

* `PaperLib.SimpleGraph.ExtCycle.IsLongest.component_circumference_bound`:
  `(t + 1) * (G.minDegree - t + 1) ≤ C.order` whenever `1 ≤ t ≤ G.minDegree` for
  `t = (G.induce C.vertsᶜ).extCircumference`.
-/

public section

open Finset SimpleGraph

namespace PaperLib.SimpleGraph

private lemma mem_support_map_induce {V : Type*} {G : SimpleGraph V} {s : Set V}
    {u v : s} {p : (G.induce s).Walk u v} {z : V}
    (hz : z ∈ (p.map (Embedding.induce s).toHom).support) :
    ∃ w : s, w ∈ p.support ∧ w.val = z := by
  have h : (p.map (Embedding.induce s).toHom).support =
      p.support.map (Embedding.induce s).toHom := Walk.support_map _ p
  rw [h, List.mem_map] at hz
  exact hz

/-- **Claim (II) (component-circumference gap bound)**: in any finite simple graph `G`, if `C` is a
longest extended cycle and `t = (G.induce C.vertsᶜ).extCircumference` satisfies
`1 ≤ t ≤ G.minDegree`, then `(t + 1) * (G.minDegree - t + 1) ≤ C.order`. -/
theorem ExtCycle.IsLongest.component_circumference_bound
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {C : G.ExtCycle} (hC : C.IsLongest)
    (ht1 : 1 ≤ (G.induce C.vertsᶜ).extCircumference)
    (htδ : (G.induce C.vertsᶜ).extCircumference ≤ G.minDegree) :
    ((G.induce C.vertsᶜ).extCircumference + 1) *
      (G.minDegree - (G.induce C.vertsᶜ).extCircumference + 1) ≤ C.order := by
  classical
  let H := G.induce C.vertsᶜ
  set t := H.extCircumference
  set δ := G.minDegree
  have hC_eq : C.order = G.extCircumference := C.isLongest_iff.mp hC
  have hdirac : δ + 1 ≤ C.order := by
    rw [hC_eq]
    exact G.minDegree_add_one_le_extCircumference_of_one_le (by omega)
  -- Case 1: `t = δ` reduces immediately to Dirac's bound `δ + 1 ≤ C.order`.
  by_cases ht_eq : t = δ
  · rw [ht_eq, Nat.sub_self]
    simpa using hdirac
  -- Case 2: `t ≤ δ - 1`, so `d := δ - t + 1 ≥ 2`, `δ ≥ 2`, and `C.order ≥ 3`.
  set d := δ - t + 1
  have hd2 : 2 ≤ d := by omega
  have hC_ge3 : 3 ≤ C.order := by omega
  cases hC_def : C with
  | vertex v =>
    rw [hC_def, ExtCycle.order_vertex] at hC_ge3; omega
  | edge h =>
    rw [hC_def, ExtCycle.order_edge] at hC_ge3; omega
  | @cycle v₀ c hc =>
    subst hC_def
    have hC_order : (ExtCycle.cycle c hc).order = c.length := ExtCycle.order_cycle c hc
    have hC_verts : ∀ x : V, x ∈ (ExtCycle.cycle c hc).verts ↔ x ∈ c.support := fun x ↦ by
      rw [ExtCycle.verts_cycle]; exact c.mem_verts_toSubgraph
    have hc_max : ∀ (w : V) (c' : G.Walk w w), c'.IsCycle → c'.length ≤ c.length := by
      intro w c' hc'
      have hle := (ExtCycle.isLongest_iff_forall_le _).mp hC (ExtCycle.cycle c' hc')
      simpa using hle
    let S : Set V := (ExtCycle.cycle c hc).vertsᶜ
    have hH_ne : Nonempty ↥S := by
      by_contra hne
      have : IsEmpty ↥S := not_nonempty_iff.mp hne
      have h0 : H.extCircumference = 0 := (extCircumference_eq_zero_iff H).mpr this
      omega
    have : Nonempty ↥S := hH_ne
    -- Every `x : S` with `H.degree x ≤ t - 1` has at least `d = δ - t + 1` neighbors on `c`.
    have hdegC_of_Hdeg : ∀ x : ↥S, H.degree x ≤ t - 1 →
        d ≤ (Finset.univ.filter fun k : Fin c.length ↦ G.Adj x.val (cycleVert c k)).card := by
      intro x hxdeg
      let NC : Finset V := (G.neighborFinset x.val).filter fun y ↦ y ∈ c.support
      let NH : Finset V := (G.neighborFinset x.val).filter fun y ↦ y ∉ c.support
      have hpart : (G.neighborFinset x.val).card = NC.card + NH.card := by
        have h1 : G.neighborFinset x.val = NC ∪ NH := by
          ext y; by_cases hyc : y ∈ c.support <;> simp [NC, NH, hyc]
        have hdisj : Disjoint NC NH := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
        rw [h1, Finset.card_union_of_disjoint hdisj]
      have hNC_eq : NC.card =
          (Finset.univ.filter fun k : Fin c.length ↦ G.Adj x.val (cycleVert c k)).card := by
        refine (Finset.card_bij (fun k _ ↦ cycleVert c k) ?_
          (fun _ _ _ _ h ↦ cycleVert_injective hc h) ?_).symm
        · intro k hk
          exact Finset.mem_filter.mpr
            ⟨(G.mem_neighborFinset x.val _).mpr (Finset.mem_filter.mp hk).2,
              cycleVert_mem_support c k⟩
        · intro y hy
          obtain ⟨hyN, hyC⟩ := Finset.mem_filter.mp hy
          obtain ⟨k, rfl⟩ := exists_cycleVert_eq hc hyC
          exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (G.mem_neighborFinset _ _).mp hyN⟩,
            rfl⟩
      have hNH_le : NH.card ≤ H.degree x := by
        rw [← card_neighborFinset_eq_degree]
        refine Finset.card_le_card_of_injOn (fun y ↦
            if hy : y ∈ S then (⟨y, hy⟩ : ↥S) else x)
          ?_ ?_
        · intro y hy
          obtain ⟨hyN, hynot⟩ := Finset.mem_filter.mp hy
          have hyc : y ∈ S := fun h ↦ hynot ((hC_verts y).mp h)
          simp only [hyc, ↓reduceDIte]
          exact (H.mem_neighborFinset x ⟨y, hyc⟩).mpr ((G.mem_neighborFinset x.val y).mp hyN)
        · intro y1 hy1 y2 hy2 heq
          have hy1c : y1 ∈ S := fun h ↦ (Finset.mem_filter.mp hy1).2 ((hC_verts y1).mp h)
          have hy2c : y2 ∈ S := fun h ↦ (Finset.mem_filter.mp hy2).2 ((hC_verts y2).mp h)
          simp only [hy1c, hy2c, ↓reduceDIte] at heq
          exact congrArg Subtype.val heq
      have hgx : δ ≤ (G.neighborFinset x.val).card := by
        rw [card_neighborFinset_eq_degree]
        exact G.minDegree_le_degree x.val
      omega
    -- Dispatch on `t`: `t = 1`, `t ∈ {2, 3}`, or `t ≥ 4`.
    rw [hC_order]
    by_cases ht1_eq : t = 1
    · -- Subcase `t = 1`: `H = ⊥`, so any `x ∈ S` has `≥ d` non-consecutive neighbors on `c`.
      have hH_bot : H = ⊥ := (extCircumference_le_one_iff H).mp (by omega)
      obtain ⟨x⟩ := hH_ne
      have hx0 : H.degree x = 0 := by
        rw [← card_neighborFinset_eq_degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro y hy
        rw [mem_neighborFinset, hH_bot] at hy
        exact hy
      have hNx_ge :
          d ≤ (Finset.univ.filter fun k : Fin c.length ↦ G.Adj x.val (cycleVert c k)).card :=
        hdegC_of_Hdeg x (by omega)
      have : NeZero c.length := ⟨by omega⟩
      let Nx : Finset (ZMod c.length) :=
        Finset.univ.filter fun p ↦ G.Adj x.val (cycleVert c ⟨p.val, ZMod.val_lt p⟩)
      have hNx_card : Nx.card =
          (Finset.univ.filter fun k : Fin c.length ↦ G.Adj x.val (cycleVert c k)).card := by
        refine Finset.card_bij (fun p _ ↦ (⟨p.val, ZMod.val_lt p⟩ : Fin c.length))
          (fun p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩)
          (fun _ _ _ _ h ↦ ZMod.val_injective c.length (congrArg Fin.val h)) ?_
        intro k hk
        refine ⟨(k.val : ZMod c.length), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · have hval : ((k.val : ZMod c.length)).val = k.val := ZMod.val_natCast_of_lt k.isLt
          have hfin : (⟨((k.val : ZMod c.length)).val, ZMod.val_lt _⟩ : Fin c.length) = k :=
            Fin.ext hval
          rw [hfin]
          exact (Finset.mem_filter.mp hk).2
        · exact Fin.ext (ZMod.val_natCast_of_lt k.isLt)
      have hdisj : Disjoint Nx (Nx.image (· + 1)) := by
        rw [Finset.disjoint_left]
        intro q hq hq_img
        rcases Finset.mem_image.mp hq_img with ⟨p, hp, rfl⟩
        have hpx : G.Adj (cycleVert c ⟨p.val, ZMod.val_lt p⟩) x.val :=
          (Finset.mem_filter.mp hp).2.symm
        have hxp1 : G.Adj x.val (cycleVert c ⟨(p + 1).val, ZMod.val_lt (p + 1)⟩) :=
          (Finset.mem_filter.mp hq).2
        have h1val : (1 : ZMod c.length).val = 1 := by
          rw [← Nat.cast_one, ZMod.val_natCast_of_lt (by omega)]
        have hp_ne : (⟨p.val, ZMod.val_lt p⟩ : Fin c.length) ≠
            ⟨(p + 1).val, ZMod.val_lt (p + 1)⟩ := fun h ↦ by
          have h1 : p = p + 1 := ZMod.val_injective c.length (congrArg Fin.val h)
          have h2 : (1 : ZMod c.length) = 0 :=
            add_left_cancel (h1.symm.trans (add_zero p).symm)
          have hv := congrArg ZMod.val h2
          rw [h1val, ZMod.val_zero] at hv; omega
        have hxnot : x.val ∉ c.support := fun h ↦ x.property ((hC_verts x.val).mpr h)
        have hgap := cycle_forward_gap_ge_of_external_path hc hc_max hp_ne hpx hxp1
          .nil Walk.IsPath.nil (by simp [hxnot])
        have hval_p1 : (p + 1).val = (p.val + 1) % c.length := by
          rw [ZMod.val_add, h1val]
        have hp_lt := ZMod.val_lt p
        have hmod1 : ((p + 1).val + c.length - p.val) % c.length = 1 := by
          rw [hval_p1]
          by_cases hwrap : p.val + 1 < c.length
          · rw [Nat.mod_eq_of_lt hwrap]
            have h1 : p.val + 1 + c.length - p.val = 1 + c.length := by omega
            rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          · have hp_last : p.val + 1 = c.length := by omega
            rw [hp_last, Nat.mod_self, Nat.zero_add,
              show c.length - p.val = 1 by omega, Nat.mod_eq_of_lt (by omega)]
        rw [hmod1] at hgap
        simp at hgap
      have hcard_union : (Nx ∪ Nx.image (· + 1)).card ≤ c.length := by
        calc (Nx ∪ Nx.image (· + 1)).card
            ≤ (Finset.univ : Finset (ZMod c.length)).card := Finset.card_le_univ _
          _ = c.length := by simp [ZMod.card]
      rw [Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ (fun _ _ h ↦ add_right_cancel h)] at hcard_union
      rw [ht1_eq]
      omega
    · by_cases ht_le3 : t ≤ 3
      · -- Subcase `t ∈ {2, 3}`: endpoints of a longest simple path in `H` give `m = 2`.
        have ht2 : 2 ≤ t := by omega
        have hL_ge : t ≤ H.longestPathOrder := extCircumference_le_longestPathOrder H
        have hL_has : H.HasPathOfOrder H.longestPathOrder := by
          rw [longestPathOrder_def]
          have hne_set : {m : ℕ | H.HasPathOfOrder m}.Nonempty :=
            ⟨1, hasPathOfOrder_one_iff.mpr hH_ne⟩
          have hbdd : BddAbove {m : ℕ | H.HasPathOfOrder m} :=
            ⟨Nat.card ↥S, fun _ hm ↦ hm.le_natCard⟩
          exact Nat.sSup_mem hne_set hbdd
        obtain ⟨u, v, P, hP, hPlen_supp⟩ := (hasPathOfOrder_iff H _).mp hL_has
        have hPlen : P.length + 1 = H.longestPathOrder := by
          rw [← Walk.length_support]; exact hPlen_supp
        have hP_ge : t - 1 ≤ P.length := by omega
        have hP_pos : 1 ≤ P.length := by omega
        have huv : u ≠ v := by
          rintro rfl
          have hnd := hP.support_nodup
          cases P with
          | nil => simp at hP_pos
          | cons h p' =>
            rw [Walk.support_cons, List.nodup_cons] at hnd
            exact hnd.1 p'.end_mem_support
        have hu_max : ∀ w : ↥S, H.Adj u w → w ∈ P.support := by
          intro w huw
          by_contra hnot
          let P' : H.Walk w v := Walk.cons huw.symm P
          have hP' : P'.IsPath := Walk.IsPath.cons hP hnot
          have hord : H.HasPathOfOrder (H.longestPathOrder + 1) :=
            (hasPathOfOrder_iff H _).mpr ⟨w, v, P', hP', by simp [P', hPlen_supp]⟩
          have hle := hord.le_longestPathOrder
          omega
        have hv_max : ∀ w : ↥S, H.Adj v w → w ∈ P.reverse.support := by
          intro w hvw
          by_contra hnot
          let P' : H.Walk w u := Walk.cons hvw.symm P.reverse
          have hP' : P'.IsPath := Walk.IsPath.cons hP.reverse hnot
          have hord : H.HasPathOfOrder (H.longestPathOrder + 1) :=
            (hasPathOfOrder_iff H _).mpr ⟨w, u, P', hP', by simp [P', hPlen_supp]⟩
          have hle := hord.le_longestPathOrder
          omega
        have hdeg_u : H.degree u ≤ t - 1 := by
          have h1 := degree_le_extCircumference_sub_one_of_neighbors_on_path hP.reverse
            (fun w hw ↦ by rw [Walk.support_reverse, List.mem_reverse]; exact hu_max w hw) ht2
          exact h1
        have hdeg_v : H.degree v ≤ t - 1 :=
          degree_le_extCircumference_sub_one_of_neighbors_on_path hP
            (fun w hw ↦ by
              have := hv_max w hw; rwa [Walk.support_reverse, List.mem_reverse] at this) ht2
        let ψfun : Fin 2 → V := fun i ↦ if i.val = 0 then u.val else v.val
        have hψ_inj : Function.Injective ψfun := by
          intro i j hij
          fin_cases i <;> fin_cases j
          · rfl
          · exact (huv (Subtype.ext hij)).elim
          · exact (huv (Subtype.ext hij.symm)).elim
          · rfl
        let ψ : Fin 2 ↪ V := ⟨ψfun, hψ_inj⟩
        let p : Fin 2 → Fin 2 → ℕ := fun i j ↦ if i = j then 0 else t - 1
        refine cycle_order_ge_of_cycle_suborder hc hc_max (t := t) (m := 2) (d := d)
          (by omega) (by omega) hd2 ψ ?_ p ?_ ?_ ?_
        · intro i
          fin_cases i
          · simpa [ψ, ψfun] using hdegC_of_Hdeg u hdeg_u
          · simpa [ψ, ψfun] using hdegC_of_Hdeg v hdeg_v
        · intro i j
          fin_cases i <;> fin_cases j
          · refine ⟨.nil, Walk.IsPath.nil, by simp [p], fun z hz ↦ ?_⟩
            simp only [Walk.support_nil, List.mem_singleton] at hz
            rw [hz]; exact fun h ↦ u.property ((hC_verts u.val).mpr h)
          · let PG : G.Walk u.val v.val := P.map (Embedding.induce _).toHom
            have hPG_len : PG.length = P.length := Walk.length_map _ P
            refine ⟨PG, hP.map Subtype.val_injective, by simp [p, hPG_len, hP_ge], fun z hz ↦ ?_⟩
            obtain ⟨w, _, rfl⟩ := mem_support_map_induce hz
            exact fun h ↦ w.property ((hC_verts w.val).mpr h)
          · let PG : G.Walk v.val u.val := P.reverse.map (Embedding.induce _).toHom
            have hPG_len : PG.length = P.reverse.length := Walk.length_map _ P.reverse
            refine ⟨PG, hP.reverse.map Subtype.val_injective,
              by simp [p, hPG_len, Walk.length_reverse, hP_ge], fun z hz ↦ ?_⟩
            obtain ⟨w, _, rfl⟩ := mem_support_map_induce hz
            exact fun h ↦ w.property ((hC_verts w.val).mpr h)
          · refine ⟨.nil, Walk.IsPath.nil, by simp [p], fun z hz ↦ ?_⟩
            simp only [Walk.support_nil, List.mem_singleton] at hz
            rw [hz]; exact fun h ↦ v.property ((hC_verts v.val).mpr h)
        · intro i
          fin_cases i <;> simp [p]
        · intro i j hij
          simp only [p, hij, ↓reduceIte]; omega
      · -- Subcase `t ≥ 4`: maximal 2-connected block + branch map + 2-connected cycle-suborder.
        have ht4 : 4 ≤ t := by omega
        have hH_cyc : H.HasCycleOfLength t :=
          (hasExtCycleOfLength_iff_hasCycleOfLength (by omega)).mp
            (exists_extCycle_order_eq_extCircumference H)
        obtain ⟨w₀, D, hD, hDlen⟩ := hH_cyc
        obtain ⟨VB, τ, T, hD_sub, hVB_2conn, hτ_inj, hT_spec, hT_disj, hτ_deg⟩ :=
          exists_maximal_two_connected_block_and_branch_map hD hDlen (by omega)
        let VBset : Set ↥S := (VB : Set ↥S)
        let B : SimpleGraph ↥VBset := H.induce VBset
        let fB : B →g H := (Embedding.induce VBset).toHom
        let w₀B : ↥VBset := ⟨w₀, hD_sub w₀ D.start_mem_support⟩
        let DB : B.Walk w₀B w₀B := D.induce VBset hD_sub
        have hDB_cyc : DB.IsCycle := by
          have hmap : (DB.map fB).IsCycle := by
            simpa [DB, fB] using hD
          exact Walk.IsCycle.of_map hmap
        have hDB_len : DB.length = t := by
          have hmap : (DB.map fB).length = D.length := by
            simp [DB, fB]
          have hlen : (DB.map fB).length = DB.length := Walk.length_map fB DB
          omega
        have hDB_max : ∀ (w : ↥VBset) (c' : B.Walk w w),
            c'.IsCycle → c'.length ≤ DB.length := by
          intro w c' hc'
          let cH : H.Walk w.val w.val := c'.map fB
          have hcH : cH.IsCycle := hc'.map Subtype.val_injective
          have hle : cH.length ≤ H.extCircumference := by
            have h1 := (ExtCycle.cycle cH hcH).order_le_extCircumference
            rwa [ExtCycle.order_cycle] at h1
          have hlen : cH.length = c'.length := Walk.length_map fB c'
          omega
        obtain ⟨m, hm2, h2m, φ, p, hφ_deg, hadj, hall, hpathB⟩ :=
          exists_cycle_suborder_of_isVertexConnected_two hVB_2conn hDB_cyc hDB_max (by omega)
        rw [hDB_len] at h2m hφ_deg hadj hall
        let ψfun : Fin m → V := fun i ↦ (τ (φ i)).val
        have hψ_inj : Function.Injective ψfun := fun i j hij ↦
          φ.injective (hτ_inj (Subtype.ext hij))
        let ψ : Fin m ↪ V := ⟨ψfun, hψ_inj⟩
        refine cycle_order_ge_of_cycle_suborder hc hc_max (t := t) (m := m) (d := d)
          hm2 h2m hd2 ψ ?_ p ?_ hadj hall
        · intro i
          have hbi : (H.induce (VB : Set ↥S)).degree (φ i) ≤ D.length - 1 := by
            have h := hφ_deg i
            simpa [B, VBset, hDlen] using h
          have hdeg_H : H.degree (τ (φ i)) ≤ t - 1 := by
            have h1 := hτ_deg (φ i) hbi
            omega
          exact hdegC_of_Hdeg (τ (φ i)) hdeg_H
        · intro i j
          by_cases hij : i = j
          · subst hij
            obtain ⟨PB, hPB, hPBlen⟩ := hpathB i i
            have hPB0 : PB.length = 0 := by
              cases PB with
              | nil => rfl
              | cons h p' =>
                have hnd := hPB.support_nodup
                rw [Walk.support_cons, List.nodup_cons] at hnd
                exact (hnd.1 p'.end_mem_support).elim
            refine ⟨.nil, Walk.IsPath.nil, by omega, fun z hz ↦ ?_⟩
            simp only [Walk.support_nil, List.mem_singleton] at hz
            rw [hz]; exact fun h ↦ (τ (φ i)).property ((hC_verts _).mpr h)
          · obtain ⟨PB, hPB, hPBlen⟩ := hpathB i j
            let PH : H.Walk (φ i).val (φ j).val := PB.map fB
            have hPH_path : PH.IsPath := hPB.map Subtype.val_injective
            have hPH_len : PH.length = PB.length := Walk.length_map fB PB
            have hPH_in_VB : ∀ z ∈ PH.support, z ∈ VB := by
              intro z hz
              obtain ⟨y, _, rfl⟩ := mem_support_map_induce hz
              exact y.property
            have hφ_ne : φ i ≠ φ j := fun h ↦ hij (φ.injective h)
            let Q1 : H.Walk (τ (φ i)) (φ j).val := (T (φ i)).reverse.append PH
            have hQ1_path : Q1.IsPath := by
              rw [Walk.isPath_def, Walk.support_append, List.nodup_append]
              refine ⟨(hT_spec (φ i)).1.reverse.support_nodup, hPH_path.support_nodup.tail,
                fun z hzi w hwp hzw ↦ ?_⟩
              subst hzw
              rw [Walk.support_reverse, List.mem_reverse] at hzi
              have hzeq := (hT_spec (φ i)).2 z hzi (hPH_in_VB z (List.mem_of_mem_tail hwp))
              have hPH_eq : PH.support = (φ i).val :: PH.support.tail := by
                have h := (List.cons_head_tail (Walk.support_ne_nil PH)).symm
                rwa [Walk.head_support] at h
              have hnd := hPH_path.support_nodup; rw [hPH_eq, List.nodup_cons] at hnd
              exact hnd.1 (hzeq ▸ hwp)
            let QH : H.Walk (τ (φ i)) (τ (φ j)) := Q1.append (T (φ j))
            have hQH_path : QH.IsPath := by
              rw [Walk.isPath_def, Walk.support_append, List.nodup_append]
              refine ⟨hQ1_path.support_nodup, (hT_spec (φ j)).1.support_nodup.tail,
                fun z hz1 w hwj hzw ↦ ?_⟩
              subst hzw
              have hzj := List.mem_of_mem_tail hwj
              rw [Walk.support_append, List.mem_append] at hz1
              rcases hz1 with hzi | hzp
              · rw [Walk.support_reverse, List.mem_reverse] at hzi
                exact List.disjoint_left.mp (hT_disj (φ i) (φ j) hφ_ne) hzi hzj
              · have hzeq := (hT_spec (φ j)).2 z hzj (hPH_in_VB z (List.mem_of_mem_tail hzp))
                have hTj_eq : (T (φ j)).support = (φ j).val :: (T (φ j)).support.tail := by
                  have h := (List.cons_head_tail (Walk.support_ne_nil (T (φ j)))).symm
                  rwa [Walk.head_support] at h
                have hnd := (hT_spec (φ j)).1.support_nodup; rw [hTj_eq, List.nodup_cons] at hnd
                exact hnd.1 (hzeq ▸ hwj)
            let QG : G.Walk (ψ i) (ψ j) := QH.map (Embedding.induce _).toHom
            have hQG_len : QG.length = QH.length := Walk.length_map _ QH
            have hQH_len : PB.length ≤ QH.length := by
              simp only [QH, Q1, Walk.length_append, Walk.length_reverse, hPH_len]
              omega
            refine ⟨QG, hQH_path.map Subtype.val_injective, by omega, fun z hz ↦ ?_⟩
            obtain ⟨w, _, rfl⟩ := mem_support_map_induce hz
            exact fun h ↦ w.property ((hC_verts w.val).mpr h)

end PaperLib.SimpleGraph
