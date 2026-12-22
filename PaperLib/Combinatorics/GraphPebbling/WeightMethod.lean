/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.GraphPebbling.Rooted
public import PaperLib.Combinatorics.SimpleGraph.RootedTree
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Data.Rat.Floor

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.FinCases

/-!
# Hurlbert's Weight Function Lemma and Cycle Pebbling Numbers

This module develops Hurlbert's subtree weight function method (`SimpleGraph.IsTreeStrategy`,
`SimpleGraph.weightFunctionLemma`) for upper-bounding pebbling numbers, establishes the linear /
conic strategy-family upper bounds (`SimpleGraph.rootPebblingNumber_le_of_strategyFamily`,
`SimpleGraph.pebblingNumber_le_of_natStrategyFamilies`), and computes the exact pebbling numbers
of even and odd cycles (`SimpleGraph.pebblingNumber_cycleGraph_even`,
`SimpleGraph.pebblingNumber_cycleGraph_odd`).

## Main declarations

* `SimpleGraph.IsTreeStrategy`, `SimpleGraph.IsNatTreeStrategy`,
  `SimpleGraph.treeDepthStrategyWeight`: rooted subtree weight functions and canonical depth
  strategies.
* `SimpleGraph.weightFunctionLemma`, `SimpleGraph.weightFunctionLemma_erase`,
  `SimpleGraph.weightFunctionLemma_nat`: Hurlbert's Weight Function Lemma.
* `SimpleGraph.rootPebblingNumber_le_of_unsolvable_sum_le`,
  `SimpleGraph.rootPebblingNumber_le_of_strategyFamily`,
  `SimpleGraph.rootPebblingNumber_le_of_natStrategyFamily`,
  `SimpleGraph.pebblingNumber_le_of_natStrategyFamilies`: LP / conic strategy-family bounds.
* `SimpleGraph.pebblingNumber_cycleGraph_even`,
  `SimpleGraph.pebblingNumber_cycleGraph_odd`: exact pebbling numbers of `C_{2k}` and `C_{2k+1}`.

## References

* Lingwen Li, *Applying Hurlbert's Linear Optimization Technique to Establish Bounds on Pebbling
  Numbers*, arXiv:2509.11024 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

variable {V : Type*}

/-! ## Hurlbert's tree strategies and Weight Function Lemma -/

/-- A `ℚ`-valued tree strategy for `(G, r)` supported on a rooted subtree `T` of `G`: weights are
nonnegative, vanish at the root `r` and outside `T`, and satisfy `w(parent u) = 2 * w u` for
every non-root vertex `u ∈ T` whose parent in `T` is not `r`. -/
def IsTreeStrategy (G : SimpleGraph V) (T : G.Subgraph) (r : V) (w : V → ℚ) : Prop :=
  ∃ (hr : r ∈ T.verts) (hT : T.coe.IsTree),
    (∀ v, 0 ≤ w v) ∧ w r = 0 ∧ (∀ v, v ∉ T.verts → w v = 0) ∧
      ∀ u : T.verts, u.val ≠ r → (hT.treeParent ⟨r, hr⟩ u).val ≠ r →
        w (hT.treeParent ⟨r, hr⟩ u).val = 2 * w u.val

theorem isTreeStrategy_def (G : SimpleGraph V) (T : G.Subgraph) (r : V) (w : V → ℚ) :
    G.IsTreeStrategy T r w =
      (∃ (hr : r ∈ T.verts) (hT : T.coe.IsTree),
        (∀ v, 0 ≤ w v) ∧ w r = 0 ∧ (∀ v, v ∉ T.verts → w v = 0) ∧
          ∀ u : T.verts, u.val ≠ r → (hT.treeParent ⟨r, hr⟩ u).val ≠ r →
            w (hT.treeParent ⟨r, hr⟩ u).val = 2 * w u.val) := by
  rw [IsTreeStrategy]

@[simp, grind =]
theorem isTreeStrategy_iff {G : SimpleGraph V} {T : G.Subgraph} {r : V} {w : V → ℚ} :
    G.IsTreeStrategy T r w ↔
      ∃ (hr : r ∈ T.verts) (hT : T.coe.IsTree),
        (∀ v, 0 ≤ w v) ∧ w r = 0 ∧ (∀ v, v ∉ T.verts → w v = 0) ∧
          ∀ u : T.verts, u.val ≠ r → (hT.treeParent ⟨r, hr⟩ u).val ≠ r →
            w (hT.treeParent ⟨r, hr⟩ u).val = 2 * w u.val :=
  (isTreeStrategy_def G T r w).to_iff

/-- An `ℕ`-valued tree strategy for `(G, r)` supported on a rooted subtree `T` of `G`. -/
def IsNatTreeStrategy (G : SimpleGraph V) (T : G.Subgraph) (r : V) (w : V → ℕ) : Prop :=
  ∃ (hr : r ∈ T.verts) (hT : T.coe.IsTree),
    w r = 0 ∧ (∀ v, v ∉ T.verts → w v = 0) ∧
      ∀ u : T.verts, u.val ≠ r → (hT.treeParent ⟨r, hr⟩ u).val ≠ r →
        w (hT.treeParent ⟨r, hr⟩ u).val = 2 * w u.val

theorem isNatTreeStrategy_def (G : SimpleGraph V) (T : G.Subgraph) (r : V) (w : V → ℕ) :
    G.IsNatTreeStrategy T r w =
      (∃ (hr : r ∈ T.verts) (hT : T.coe.IsTree),
        w r = 0 ∧ (∀ v, v ∉ T.verts → w v = 0) ∧
          ∀ u : T.verts, u.val ≠ r → (hT.treeParent ⟨r, hr⟩ u).val ≠ r →
            w (hT.treeParent ⟨r, hr⟩ u).val = 2 * w u.val) := by
  rw [IsNatTreeStrategy]

@[simp, grind =]
theorem isNatTreeStrategy_iff {G : SimpleGraph V} {T : G.Subgraph} {r : V} {w : V → ℕ} :
    G.IsNatTreeStrategy T r w ↔
      ∃ (hr : r ∈ T.verts) (hT : T.coe.IsTree),
        w r = 0 ∧ (∀ v, v ∉ T.verts → w v = 0) ∧
          ∀ u : T.verts, u.val ≠ r → (hT.treeParent ⟨r, hr⟩ u).val ≠ r →
            w (hT.treeParent ⟨r, hr⟩ u).val = 2 * w u.val :=
  (isNatTreeStrategy_def G T r w).to_iff

/-- Every `ℕ`-valued tree strategy embeds into a `ℚ`-valued tree strategy via `Nat.cast`. -/
theorem IsNatTreeStrategy.isTreeStrategy {G : SimpleGraph V} {T : G.Subgraph} {r : V} {w : V → ℕ}
    (hw : G.IsNatTreeStrategy T r w) : G.IsTreeStrategy T r (fun v ↦ (w v : ℚ)) := by
  obtain ⟨hr, hT, hroot, hout, hpar⟩ := isNatTreeStrategy_iff.mp hw
  refine isTreeStrategy_iff.mpr ⟨hr, hT, fun v ↦ Nat.cast_nonneg (w v), by simp [hroot],
    fun v hv ↦ by simp [hout v hv], fun u hu hpu ↦ ?_⟩
  exact_mod_cast hpar u hu hpu

/-- Scaling a tree strategy by a nonnegative rational preserves the tree strategy property. -/
theorem IsTreeStrategy.smul {G : SimpleGraph V} {T : G.Subgraph} {r : V} {w : V → ℚ}
    {c : ℚ} (hc : 0 ≤ c) (hw : G.IsTreeStrategy T r w) :
    G.IsTreeStrategy T r (fun v ↦ c * w v) := by
  obtain ⟨hr, hT, hnonneg, hroot, hout, hpar⟩ := isTreeStrategy_iff.mp hw
  refine isTreeStrategy_iff.mpr ⟨hr, hT, fun v ↦ mul_nonneg hc (hnonneg v), by simp [hroot],
    fun v hv ↦ by simp [hout v hv], fun u hu hpu ↦ ?_⟩
  rw [hpar u hu hpu]
  ring

/-- Scaling an `ℕ`-valued tree strategy by a natural number preserves the strategy property. -/
theorem IsNatTreeStrategy.smul {G : SimpleGraph V} {T : G.Subgraph} {r : V} {w : V → ℕ}
    (c : ℕ) (hw : G.IsNatTreeStrategy T r w) :
    G.IsNatTreeStrategy T r (fun v ↦ c * w v) := by
  obtain ⟨hr, hT, hroot, hout, hpar⟩ := isNatTreeStrategy_iff.mp hw
  refine isNatTreeStrategy_iff.mpr ⟨hr, hT, by simp [hroot], fun v hv ↦ by simp [hout v hv],
    fun u hu hpu ↦ ?_⟩
  rw [hpar u hu hpu]
  ring

private lemma liftWalk_deleteVerts {G : SimpleGraph V} {T : G.Subgraph} {s : Set V}
    {a b : T.verts} (q : T.coe.Walk a b)
    (hq : ∀ x ∈ q.support, x.val ∈ (T.deleteVerts s).verts) :
    (T.deleteVerts s).coe.Reachable ⟨a.val, hq a q.start_mem_support⟩
      ⟨b.val, hq b q.end_mem_support⟩ := by
  induction q with
  | nil => exact Reachable.refl _
  | @cons x y z hadj tail ih =>
    have hx : x.val ∈ (T.deleteVerts s).verts := hq x (Walk.start_mem_support _)
    have hy : y.val ∈ (T.deleteVerts s).verts :=
      hq y (by simp [Walk.support_cons])
    have hadj' : (T.deleteVerts s).coe.Adj ⟨x.val, hx⟩ ⟨y.val, hy⟩ :=
      Subgraph.Adj.coe (Subgraph.deleteVerts_adj.mpr ⟨x.property, hx.2, y.property, hy.2, hadj⟩)
    exact hadj'.reachable.trans
      (ih fun u hu ↦ hq u (by simp [Walk.support_cons, hu]))

private lemma weightFunctionLemma_aux [Fintype V] {G : SimpleGraph V} {r : V} :
    ∀ (m : ℕ) (T : G.Subgraph) (w : V → ℚ) (C : V → ℕ),
      T.verts.ncard + pebblingSize C = m →
      G.IsTreeStrategy T r w →
      ¬ G.PebblingReachable C r →
      ∑ v : V, w v * (C v : ℚ) ≤ ∑ v : V, w v := by
  classical
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro T w C hm hw hunsol
    obtain ⟨hr, hT, hnonneg, hroot, hout, hpar⟩ := isTreeStrategy_iff.mp hw
    have hTfin : T.verts.Finite := Set.toFinite _
    by_cases hcard : T.verts.ncard ≤ 1
    · have hw0 : ∀ v : V, w v = 0 := by
        intro v
        by_cases hv : v ∈ T.verts
        · by_cases hvr : v = r
          · subst hvr; exact hroot
          · have hsub : ({r, v} : Set V) ⊆ T.verts := by
              intro x hx
              rcases hx with rfl | rfl <;> assumption
            have h2 : ({r, v} : Set V).ncard = 2 := Set.ncard_pair (Ne.symm hvr)
            have hle := Set.ncard_le_ncard hsub hTfin
            omega
        · exact hout v hv
      simp [hw0]
    · let _ : Fintype T.verts := hTfin.fintype
      have hpos_univ : (Finset.univ : Finset T.verts).Nonempty := ⟨⟨r, hr⟩, Finset.mem_univ _⟩
      obtain ⟨y, _, hy_max⟩ := Finset.exists_max_image (Finset.univ : Finset T.verts)
        (fun u ↦ T.coe.dist ⟨r, hr⟩ u) hpos_univ
      have hyr_ne : y ≠ ⟨r, hr⟩ := by
        have h1 : 1 < T.verts.ncard := by omega
        have hcardT : 1 < Fintype.card T.verts := by
          simpa [Set.ncard_coe_finset, ← Fintype.card_eq_nat_card] using h1
        obtain ⟨z, hz⟩ := Fintype.exists_ne_of_one_lt_card hcardT ⟨r, hr⟩
        have hpos : 0 < T.coe.dist ⟨r, hr⟩ z := hT.connected.pos_dist_of_ne hz.symm
        have hle := hy_max z (Finset.mem_univ z)
        intro heq; rw [heq, dist_self] at hle; omega
      have hyr : y.val ≠ r := fun h ↦ hyr_ne (Subtype.ext h)
      let p : T.verts := hT.treeParent ⟨r, hr⟩ y
      have hadj_py : T.coe.Adj p y := hT.adj_treeParent hyr_ne
      have hadj_yp : G.Adj y.val p.val := (T.adj_sub hadj_py).symm
      by_cases hCy : C y.val ≤ 1
      · let T' := T.deleteVerts {y.val}
        let w' : V → ℚ := fun v ↦ if v = y.val then 0 else w v
        have hr' : r ∈ T'.verts := ⟨hr, fun h ↦ hyr (Eq.symm h)⟩
        have havoid : ∀ z : T'.verts, y ∉
            (hT.uniquePath ⟨r, hr⟩ ⟨z.val, z.property.1⟩).support := by
          intro z hy_supp
          have hadd := hT.dist_add_dist_eq_of_mem_uniquePath_support hy_supp
          have hne : y ≠ ⟨z.val, z.property.1⟩ := fun h ↦ z.property.2 (congrArg Subtype.val h.symm)
          have hpos : 0 < T.coe.dist y ⟨z.val, z.property.1⟩ := hT.connected.pos_dist_of_ne hne
          have hle := hy_max ⟨z.val, z.property.1⟩ (Finset.mem_univ _)
          omega
        have hreach_r : ∀ z : T'.verts, T'.coe.Reachable ⟨r, hr'⟩ z := by
          intro z
          have hq :
              ∀ x ∈ (hT.uniquePath ⟨r, hr⟩ ⟨z.val, z.property.1⟩).support,
                x.val ∈ T'.verts := by
            intro x hx
            refine ⟨x.property, fun hxy ↦ havoid z ?_⟩
            have hxy' : x = y := Subtype.ext hxy
            exact hxy' ▸ hx
          exact liftWalk_deleteVerts (hT.uniquePath ⟨r, hr⟩ ⟨z.val, z.property.1⟩) hq
        have hconn' : T'.coe.Connected := by
          have _ : Nonempty T'.verts := ⟨⟨r, hr'⟩⟩
          exact ⟨fun u v ↦ (hreach_r u).symm.trans (hreach_r v)⟩
        let inc : T'.coe →g T.coe := Subgraph.inclusion Subgraph.deleteVerts_le
        have hinj : Function.Injective inc :=
          fun a b h ↦ Subtype.ext (congrArg (fun x : T.verts ↦ x.val) h)
        have hT' : T'.coe.IsTree := ⟨hconn', hT.isAcyclic.comap inc hinj⟩
        have hw' : G.IsTreeStrategy T' r w' := by
          refine isTreeStrategy_iff.mpr ⟨hr', hT',
            fun v ↦ by dsimp only [w']; split_ifs <;> [exact le_rfl; exact hnonneg v],
            by simp [w', hyr.symm, hroot], ?_, ?_⟩
          · intro v hv
            dsimp only [w']
            split_ifs with hvy
            · rfl
            · exact hout v fun hvT ↦ hv ⟨hvT, hvy⟩
          · intro u hu hpu
            have hu'_ne : (⟨u.val, u.property.1⟩ : T.verts) ≠ ⟨r, hr⟩ :=
              fun h ↦ hu (congrArg Subtype.val h)
            have hpu'_mem : hT.treeParent ⟨r, hr⟩ ⟨u.val, u.property.1⟩ ∈
                (hT.uniquePath ⟨r, hr⟩ ⟨u.val, u.property.1⟩).support :=
              hT.treeParent_isAncestor hu'_ne
            have hpu'_ne_y : hT.treeParent ⟨r, hr⟩ ⟨u.val, u.property.1⟩ ≠ y :=
              fun h ↦ havoid u (Eq.mp (congrArg (· ∈ _) h) hpu'_mem)
            have hpu' : (hT.treeParent ⟨r, hr⟩ ⟨u.val, u.property.1⟩).val ∈ T'.verts :=
              ⟨(hT.treeParent ⟨r, hr⟩ ⟨u.val, u.property.1⟩).property,
                fun h ↦ hpu'_ne_y (Subtype.ext h)⟩
            let pu : T'.verts := ⟨(hT.treeParent ⟨r, hr⟩ ⟨u.val, u.property.1⟩).val, hpu'⟩
            have hadj' : T'.coe.Adj pu u :=
              Subgraph.Adj.coe (Subgraph.deleteVerts_adj.mpr
                ⟨(hT.treeParent ⟨r, hr⟩ ⟨u.val, u.property.1⟩).property, hpu'.2, u.property.1,
                    u.property.2,
                  hT.adj_treeParent hu'_ne⟩)
            have hq_path : ((hT'.uniquePath ⟨r, hr'⟩ u).map inc).IsPath := by
              rw [Walk.isPath_def, Walk.support_map]
              exact (hT'.uniquePath_isPath ⟨r, hr'⟩ u).support_nodup.map hinj
            have hq_eq :
                (hT'.uniquePath ⟨r, hr'⟩ u).map inc = hT.uniquePath ⟨r, hr⟩ ⟨u.val, u.property.1⟩ :=
              hT.uniquePath_eq_of_isPath hq_path
            have hpu_supp : pu ∈ (hT'.uniquePath ⟨r, hr'⟩ u).support := by
              have hmem : hT.treeParent ⟨r, hr⟩ ⟨u.val, u.property.1⟩ ∈
                  ((hT'.uniquePath ⟨r, hr'⟩ u).map inc).support := by
                rw [hq_eq]; exact hpu'_mem
              rw [Walk.support_map, List.mem_map] at hmem
              obtain ⟨x, hx, hxeq⟩ := hmem
              have hx_eq : x = pu := Subtype.ext (congrArg (fun z : T.verts ↦ z.val) hxeq)
              rwa [← hx_eq]
            have hparent_eq : hT'.treeParent ⟨r, hr'⟩ u = pu :=
              hT'.isAncestor_treeParent_of_isChild ⟨hadj', hpu_supp⟩
            have hpu_val :
                (hT'.treeParent ⟨r, hr'⟩ u).val =
                    (hT.treeParent ⟨r, hr⟩ ⟨u.val, u.property.1⟩).val := by
              rw [hparent_eq]
            have hpu'_ne_r : (hT.treeParent ⟨r, hr⟩ ⟨u.val, u.property.1⟩).val ≠ r := by
                rwa [← hpu_val]
            have hyu : u.val ≠ y.val := u.property.2
            have hypu' : (hT.treeParent ⟨r, hr⟩ ⟨u.val, u.property.1⟩).val ≠ y.val := hpu'.2
            rw [hpu_val]
            simp only [w', hypu', hyu, ite_false]
            exact hpar ⟨u.val, u.property.1⟩ hu hpu'_ne_r
        have hncard_lt : T'.verts.ncard < T.verts.ncard := by
          have hsub : T'.verts ⊂ T.verts := Set.sdiff_singleton_ssubset.mpr y.property
          exact Set.ncard_lt_ncard hsub hTfin
        have hIH := ih (T'.verts.ncard + pebblingSize C) (by omega) T' w' C rfl hw' hunsol
        have hy_le : w y.val * (C y.val : ℚ) ≤ w y.val := by
          have hC_rat : (C y.val : ℚ) ≤ 1 := by exact_mod_cast hCy
          calc w y.val * (C y.val : ℚ) ≤ w y.val * 1 :=
              mul_le_mul_of_nonneg_left hC_rat (hnonneg y.val)
            _ = w y.val := mul_one _
        rw [← Finset.add_sum_erase Finset.univ (fun v ↦ w v * (C v : ℚ)) (Finset.mem_univ y.val),
          ← Finset.add_sum_erase Finset.univ w (Finset.mem_univ y.val)]
        have hsum1 : ∑ v ∈ Finset.univ.erase y.val, w v * (C v : ℚ) =
            ∑ v : V, w' v * (C v : ℚ) := by
          rw [← Finset.add_sum_erase Finset.univ (fun v ↦ w' v * (C v : ℚ)) (Finset.mem_univ y.val)]
          simp only [w', ite_true, zero_mul, zero_add]
          exact Finset.sum_congr rfl fun v hv ↦ by
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.ne_of_mem_erase hv)]
        have hsum2 : ∑ v ∈ Finset.univ.erase y.val, w v = ∑ v : V, w' v := by
          rw [← Finset.add_sum_erase Finset.univ w' (Finset.mem_univ y.val)]
          simp only [w', ite_true, zero_add]
          exact Finset.sum_congr rfl fun v hv ↦ by
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.ne_of_mem_erase hv)]
        linarith
      · have hCy2 : 2 ≤ C y.val := by omega
        by_cases hpr : p.val = r
        · exfalso
          have hadj_r : G.Adj y.val r := hpr ▸ hadj_yp
          exact hunsol (pebblingReachable_iff_exists.mpr ⟨pebblingMove C y.val r,
            PebblingSteps.single (pebblingStep_pebblingMove hadj_r hCy2), by simp⟩)
        · let C₁ := pebblingMove C y.val p.val
          have hstep : G.PebblingStep C C₁ := pebblingStep_pebblingMove hadj_yp hCy2
          have hunsol₁ : ¬ G.PebblingReachable C₁ r := fun h ↦
            hunsol ((PebblingSteps.single hstep).canReachTarget h)
          have hlt : pebblingSize C₁ < pebblingSize C := by
            have := hstep.pebblingSize_add_one
            omega
          have hIH := ih (T.verts.ncard + pebblingSize C₁) (by omega) T w C₁ rfl
            (isTreeStrategy_iff.mpr ⟨hr, hT, hnonneg, hroot, hout, hpar⟩) hunsol₁
          have hw_eq : w p.val = 2 * w y.val := hpar y hyr hpr
          have hne_yp : y.val ≠ p.val := G.ne_of_adj hadj_yp
          have hsum_eq : ∑ v : V, w v * (C v : ℚ) = ∑ v : V, w v * (C₁ v : ℚ) := by
            have hpt : ∀ v : V, w v * (C v : ℚ) + (if v = p.val then w p.val else 0) =
                w v * (C₁ v : ℚ) + (if v = y.val then 2 * w y.val else 0) := by
              intro v
              by_cases hvy : v = y.val
              · rw [hvy]
                have hC1 : C₁ y.val = C y.val - 2 := pebblingMove_apply_source C hne_yp
                rw [hC1, Nat.cast_sub hCy2]
                simp [hne_yp]; ring
              · by_cases hvp : v = p.val
                · rw [hvp]
                  have hC1 : C₁ p.val = C p.val + 1 := pebblingMove_apply_target C y.val p.val
                  rw [hC1, Nat.cast_add, Nat.cast_one]
                  simp [hne_yp.symm]; ring
                · have hC1 : C₁ v = C v := pebblingMove_apply_of_ne C hvy hvp
                  simp [hC1, hvy, hvp]
            have htot := Finset.sum_congr rfl fun v (_ : v ∈ Finset.univ) ↦ hpt v
            simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
              ite_true] at htot
            linarith
          linarith

/-- **Hurlbert's Weight Function Lemma** (`ℚ` version): for any `r`-unsolvable configuration `C`
and any tree strategy `w` for `(G, r)` on a subtree `T`, `∑ v, w v * C v ≤ ∑ v, w v`. -/
theorem weightFunctionLemma [Fintype V] {G : SimpleGraph V} {T : G.Subgraph} {r : V} {w : V → ℚ}
    (hw : G.IsTreeStrategy T r w) {C : V → ℕ} (hunsol : ¬ G.PebblingReachable C r) :
    ∑ v : V, w v * (C v : ℚ) ≤ ∑ v : V, w v :=
  weightFunctionLemma_aux (T.verts.ncard + pebblingSize C) T w C rfl hw hunsol

/-- **Hurlbert's Weight Function Lemma** (erased-root sum form): since `w r = 0`, the inequality
restricts to `Finset.univ.erase r`. -/
theorem weightFunctionLemma_erase [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {T : G.Subgraph} {r : V} {w : V → ℚ} (hw : G.IsTreeStrategy T r w) {C : V → ℕ}
    (hunsol : ¬ G.PebblingReachable C r) :
    ∑ v ∈ Finset.univ.erase r, w v * (C v : ℚ) ≤ ∑ v ∈ Finset.univ.erase r, w v := by
  have h := weightFunctionLemma hw hunsol
  obtain ⟨_, _, _, hroot, _⟩ := isTreeStrategy_iff.mp hw
  rw [← Finset.add_sum_erase Finset.univ (fun v ↦ w v * (C v : ℚ)) (Finset.mem_univ r),
    ← Finset.add_sum_erase Finset.univ w (Finset.mem_univ r)] at h
  simp only [hroot, zero_mul, zero_add] at h
  exact h

/-- **Hurlbert's Weight Function Lemma** (`ℕ` version). -/
theorem weightFunctionLemma_nat [Fintype V] {G : SimpleGraph V} {T : G.Subgraph} {r : V}
    {w : V → ℕ} (hw : G.IsNatTreeStrategy T r w) {C : V → ℕ}
    (hunsol : ¬ G.PebblingReachable C r) :
    ∑ v : V, w v * C v ≤ ∑ v : V, w v := by
  have h := weightFunctionLemma hw.isTreeStrategy hunsol
  exact_mod_cast h

/-! ## Canonical subtree depth strategies -/

/-- Canonical depth-based weight function on a rooted subtree `T` of `G` with root `r ∈ T.verts`
and depth parameter `L`: `2 ^ (L - T.coe.dist ⟨r, hr⟩ ⟨v, hv⟩)` for `v ∈ T.verts \ {r}`, and `0`
at `r` and outside `T.verts`. -/
noncomputable def treeDepthStrategyWeight {G : SimpleGraph V} (T : G.Subgraph) {r : V}
    (hr : r ∈ T.verts) (L : ℕ) (v : V) : ℕ :=
  @dite ℕ (v ∈ T.verts) (Classical.propDecidable _)
    (fun hv ↦ @ite ℕ (v = r) (Classical.propDecidable _) 0
      (2 ^ (L - T.coe.dist ⟨r, hr⟩ ⟨v, hv⟩)))
    (fun _ ↦ 0)

theorem treeDepthStrategyWeight_def {G : SimpleGraph V} (T : G.Subgraph) {r : V}
    (hr : r ∈ T.verts) (L : ℕ) (v : V) :
    treeDepthStrategyWeight T hr L v =
      @dite ℕ (v ∈ T.verts) (Classical.propDecidable _)
        (fun hv ↦ @ite ℕ (v = r) (Classical.propDecidable _) 0
          (2 ^ (L - T.coe.dist ⟨r, hr⟩ ⟨v, hv⟩)))
        (fun _ ↦ 0) := by
  rw [treeDepthStrategyWeight]

@[simp] theorem treeDepthStrategyWeight_root {G : SimpleGraph V} (T : G.Subgraph) {r : V}
    (hr : r ∈ T.verts) (L : ℕ) : treeDepthStrategyWeight T hr L r = 0 := by
  simp [treeDepthStrategyWeight_def, hr]

@[simp] theorem treeDepthStrategyWeight_of_notMem {G : SimpleGraph V} (T : G.Subgraph) {r : V}
    (hr : r ∈ T.verts) (L : ℕ) {v : V} (hv : v ∉ T.verts) :
    treeDepthStrategyWeight T hr L v = 0 := by
  simp [treeDepthStrategyWeight_def, hv]

theorem treeDepthStrategyWeight_apply_mem {G : SimpleGraph V} (T : G.Subgraph) {r : V}
    (hr : r ∈ T.verts) (L : ℕ) {v : V} (hv : v ∈ T.verts) (hvr : v ≠ r) :
    treeDepthStrategyWeight T hr L v = 2 ^ (L - T.coe.dist ⟨r, hr⟩ ⟨v, hv⟩) := by
  simp [treeDepthStrategyWeight_def, hv, hvr]

/-- Whenever `T.coe.IsTree` and `T.coe.dist ⟨r, hr⟩ u ≤ L` for all `u : T.verts`,
`treeDepthStrategyWeight T hr L` is an `ℕ`-valued tree strategy on `T`. -/
theorem isNatTreeStrategy_treeDepthStrategyWeight {G : SimpleGraph V} {T : G.Subgraph} {r : V}
    (hr : r ∈ T.verts) (hT : T.coe.IsTree) {L : ℕ}
    (hL : ∀ u : T.verts, T.coe.dist ⟨r, hr⟩ u ≤ L) :
    G.IsNatTreeStrategy T r (treeDepthStrategyWeight T hr L) := by
  refine isNatTreeStrategy_iff.mpr ⟨hr, hT, treeDepthStrategyWeight_root T hr L,
    fun v hv ↦ treeDepthStrategyWeight_of_notMem T hr L hv, fun u hu hpu ↦ ?_⟩
  rw [treeDepthStrategyWeight_apply_mem T hr L (hT.treeParent ⟨r, hr⟩ u).property hpu,
    treeDepthStrategyWeight_apply_mem T hr L u.property hu]
  have hu_ne : u ≠ ⟨r, hr⟩ := fun h ↦ hu (congrArg Subtype.val h)
  have hdist : T.coe.dist ⟨r, hr⟩ (hT.treeParent ⟨r, hr⟩ u) + 1 = T.coe.dist ⟨r, hr⟩ u := by
    simpa [vertexLength_def] using hT.vertexLength_treeParent_add_one hu_ne
  have hle : T.coe.dist ⟨r, hr⟩ u ≤ L := hL u
  have hpos : 0 < T.coe.dist ⟨r, hr⟩ u := hT.vertexLength_pos_of_ne hu_ne
  rw [show L - T.coe.dist ⟨r, hr⟩ (hT.treeParent ⟨r, hr⟩ u) =
    (L - T.coe.dist ⟨r, hr⟩ u) + 1 by omega, pow_succ']

/-! ## Linear optimization and conic strategy-family bounds -/

/-- If every `r`-unsolvable configuration places at most `B` pebbles off `r`, then
`G.rootPebblingNumber r ≤ B + 1`. -/
theorem rootPebblingNumber_le_of_unsolvable_sum_le [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {r : V} {B : ℕ}
    (hB : ∀ C : V → ℕ, ¬ G.PebblingReachable C r → ∑ v ∈ Finset.univ.erase r, C v ≤ B) :
    G.rootPebblingNumber r ≤ ((B + 1 : ℕ) : ℕ∞) := by
  refine rootPebblingNumber_le_coe_iff.mpr
    (isRootPebblingUniversal_iff_forall.mpr fun C hC ↦ ?_)
  by_cases hcr : 1 ≤ C r
  · exact canReachTarget_of_le hcr
  · have hcr0 : C r = 0 := by omega
    by_contra hunsol
    have hle := hB C hunsol
    have hsum : ∑ v ∈ Finset.univ.erase r, C v = pebblingSize C := by
      have h := Finset.add_sum_erase Finset.univ C (Finset.mem_univ r)
      rw [hcr0, zero_add] at h
      rw [h, pebblingSize_def]
    omega

/-- **Strategy-family LP upper bound** (`ℚ` weights): if a finite family of tree strategies `w i`
covers every non-root vertex with total weight at least `κ > 0` and has total weight sum at
most `χ`, then `G.rootPebblingNumber r ≤ ⌊χ / κ⌋₊ + 1`. -/
theorem rootPebblingNumber_le_of_strategyFamily [Fintype V] {ι : Type*} [Fintype ι]
    {G : SimpleGraph V} {r : V} (T : ι → G.Subgraph) (w : ι → V → ℚ)
    (hw : ∀ i, G.IsTreeStrategy (T i) r (w i)) {κ χ : ℚ} (hκ : 0 < κ)
    (hcov : ∀ v : V, v ≠ r → κ ≤ ∑ i : ι, w i v)
    (hχ : ∑ i : ι, ∑ v : V, w i v ≤ χ) :
    G.rootPebblingNumber r ≤ ((Int.toNat ⌊χ / κ⌋ + 1 : ℕ) : ℕ∞) := by
  classical
  refine rootPebblingNumber_le_of_unsolvable_sum_le fun C hunsol ↦ ?_
  have hwf : ∑ i : ι, ∑ v : V, w i v * (C v : ℚ) ≤ χ := by
    calc ∑ i : ι, ∑ v : V, w i v * (C v : ℚ)
        ≤ ∑ i : ι, ∑ v : V, w i v :=
          Finset.sum_le_sum fun i _ ↦ weightFunctionLemma (hw i) hunsol
      _ ≤ χ := hχ
  have hswap : ∑ v : V, (∑ i : ι, w i v) * (C v : ℚ) ≤ χ := by
    calc ∑ v : V, (∑ i : ι, w i v) * (C v : ℚ)
        = ∑ v : V, ∑ i : ι, w i v * (C v : ℚ) :=
          Finset.sum_congr rfl fun v _ ↦ Finset.sum_mul _ _ _
      _ = ∑ i : ι, ∑ v : V, w i v * (C v : ℚ) := Finset.sum_comm
      _ ≤ χ := hwf
  have hr0 : (∑ i : ι, w i r) * (C r : ℚ) = 0 := by
    have h0 : ∑ i : ι, w i r = 0 :=
      Finset.sum_eq_zero fun i _ ↦ (isTreeStrategy_iff.mp (hw i)).2.2.2.1
    rw [h0, zero_mul]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r), hr0, zero_add] at hswap
  have hκ_mul : κ * ((∑ v ∈ Finset.univ.erase r, C v : ℕ) : ℚ) ≤ χ := by
    calc κ * ((∑ v ∈ Finset.univ.erase r, C v : ℕ) : ℚ)
        = ∑ v ∈ Finset.univ.erase r, κ * (C v : ℚ) := by
          push_cast; rw [Finset.mul_sum]
      _ ≤ ∑ v ∈ Finset.univ.erase r, (∑ i : ι, w i v) * (C v : ℚ) :=
          Finset.sum_le_sum fun v hv ↦
            mul_le_mul_of_nonneg_right (hcov v (Finset.ne_of_mem_erase hv)) (Nat.cast_nonneg _)
      _ ≤ χ := hswap
  have hdiv : ((∑ v ∈ Finset.univ.erase r, C v : ℕ) : ℚ) ≤ χ / κ := by
    rwa [le_div_iff₀ hκ, mul_comm]
  have hfloor : ((∑ v ∈ Finset.univ.erase r, C v : ℕ) : ℤ) ≤ ⌊χ / κ⌋ :=
    Int.le_floor.mpr (by exact_mod_cast hdiv)
  omega

/-- **Strategy-family LP upper bound** (`ℕ` weights): if a finite family of `ℕ`-valued tree
strategies covers every non-root vertex with total weight at least `κ > 0` and has total weight
sum at most `χ`, then `G.rootPebblingNumber r ≤ χ / κ + 1`. -/
theorem rootPebblingNumber_le_of_natStrategyFamily [Fintype V] {ι : Type*} [Fintype ι]
    {G : SimpleGraph V} {r : V} (T : ι → G.Subgraph) (w : ι → V → ℕ)
    (hw : ∀ i, G.IsNatTreeStrategy (T i) r (w i)) {κ χ : ℕ} (hκ : 0 < κ)
    (hcov : ∀ v : V, v ≠ r → κ ≤ ∑ i : ι, w i v)
    (hχ : ∑ i : ι, ∑ v : V, w i v ≤ χ) :
    G.rootPebblingNumber r ≤ ((χ / κ + 1 : ℕ) : ℕ∞) := by
  classical
  refine rootPebblingNumber_le_of_unsolvable_sum_le fun C hunsol ↦ ?_
  have hwf : ∑ i : ι, ∑ v : V, w i v * C v ≤ χ := by
    calc ∑ i : ι, ∑ v : V, w i v * C v
        ≤ ∑ i : ι, ∑ v : V, w i v :=
          Finset.sum_le_sum fun i _ ↦ weightFunctionLemma_nat (hw i) hunsol
      _ ≤ χ := hχ
  have hswap : ∑ v : V, (∑ i : ι, w i v) * C v ≤ χ := by
    calc ∑ v : V, (∑ i : ι, w i v) * C v
        = ∑ v : V, ∑ i : ι, w i v * C v :=
          Finset.sum_congr rfl fun v _ ↦ Finset.sum_mul _ _ _
      _ = ∑ i : ι, ∑ v : V, w i v * C v := Finset.sum_comm
      _ ≤ χ := hwf
  have hr0 : (∑ i : ι, w i r) * C r = 0 := by
    have h0 : ∑ i : ι, w i r = 0 :=
      Finset.sum_eq_zero fun i _ ↦ (isNatTreeStrategy_iff.mp (hw i)).2.2.1
    rw [h0, zero_mul]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r), hr0, zero_add] at hswap
  have hκ_mul : (∑ v ∈ Finset.univ.erase r, C v) * κ ≤ χ := by
    calc (∑ v ∈ Finset.univ.erase r, C v) * κ
        = ∑ v ∈ Finset.univ.erase r, κ * C v := by
          rw [mul_comm, Finset.mul_sum]
      _ ≤ ∑ v ∈ Finset.univ.erase r, (∑ i : ι, w i v) * C v :=
          Finset.sum_le_sum fun v hv ↦
            Nat.mul_le_mul_right _ (hcov v (Finset.ne_of_mem_erase hv))
      _ ≤ χ := hswap
  exact (Nat.le_div_iff_mul_le hκ).mpr hκ_mul

/-- Global pebbling upper bound from a uniform `ℕ`-strategy-family bound across all roots. -/
theorem pebblingNumber_le_of_natStrategyFamilies [Fintype V] {G : SimpleGraph V} {B : ℕ}
    (h : ∀ r : V, ∃ (m : ℕ) (T : Fin m → G.Subgraph) (w : Fin m → V → ℕ) (κ χ : ℕ),
      (∀ i, G.IsNatTreeStrategy (T i) r (w i)) ∧
      0 < κ ∧ (∀ v : V, v ≠ r → κ ≤ ∑ i : Fin m, w i v) ∧
      (∑ i : Fin m, ∑ v : V, w i v ≤ χ) ∧ χ / κ ≤ B) :
    G.pebblingNumber ≤ ((B + 1 : ℕ) : ℕ∞) := by
  rw [pebblingNumber_eq_iSup_rootPebblingNumber]
  refine iSup_le fun r ↦ ?_
  obtain ⟨m, T, w, κ, χ, hw, hκ, hcov, hχ, hB⟩ := h r
  exact (rootPebblingNumber_le_of_natStrategyFamily T w hw hκ hcov hχ).trans
    (Nat.cast_le.mpr (Nat.add_le_add_right hB 1))

/-! ## Exact pebbling numbers of cycles -/

private lemma iso_treeParent_apply {W : Type*} {H : SimpleGraph V} {K : SimpleGraph W}
    (e : H ≃g K) (hH : H.IsTree) (hK : K.IsTree) (o v : V) :
    hK.treeParent (e o) (e v) = e (hH.treeParent o v) := by
  by_cases hv : v = o
  · subst hv; simp
  · have hev : e v ≠ e o := fun h ↦ hv (e.injective h)
    refine (hK.treeParent_eq_iff hev).mpr ?_
    have hch := hH.isChild_treeParent hv
    refine ⟨e.map_rel_iff.mpr hch.adj, ?_⟩
    have hmap : ((hH.uniquePath o v).map e.toHom).IsPath := by
      rw [Walk.isPath_def, Walk.support_map]
      exact (hH.uniquePath_isPath o v).support_nodup.map e.injective
    have hup : hK.uniquePath (e o) (e v) = (hH.uniquePath o v).map e.toHom :=
      (hK.uniquePath_eq_of_isPath hmap).symm
    rw [IsTree.isAncestor_def, hup, Walk.support_map, List.mem_map]
    exact ⟨hH.treeParent o v, hch.isAncestor, rfl⟩

private lemma isNatTreeStrategy_map_iso {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {T : G.Subgraph} {r : V} {w : V → ℕ} (hw : G.IsNatTreeStrategy T r w) :
    H.IsNatTreeStrategy (T.map e.toHom) (e r) (fun x ↦ w (e.symm x)) := by
  obtain ⟨hr, hT, hroot, hout, hpar⟩ := isNatTreeStrategy_iff.mp hw
  let eT : T.coe ≃g (T.map e.toHom).coe :=
    { toFun := fun v ↦ ⟨e v.val, v.val, v.property, rfl⟩
      invFun := fun v ↦ ⟨e.symm v.val, by
        rcases v.property with ⟨x, hx, hxe⟩; simpa [← hxe] using hx⟩
      left_inv := fun v ↦ Subtype.ext (e.symm_apply_apply v.val)
      right_inv := fun v ↦ Subtype.ext (e.apply_symm_apply v.val)
      map_rel_iff' := by
        intro a b
        simp only [Subgraph.coe_adj, Subgraph.map_adj, RelEmbedding.coe_toRelHom, Equiv.coe_fn_mk]
        constructor
        · rintro ⟨x, y, hxy, hax, hby⟩
          have ha : a.val = x := e.injective hax.symm
          have hb : b.val = y := e.injective hby.symm
          rwa [ha, hb]
        · intro hab
          exact ⟨a.val, b.val, hab, rfl, rfl⟩ }
  have hr' : e r ∈ (T.map e.toHom).verts := ⟨r, hr, rfl⟩
  have hT' : (T.map e.toHom).coe.IsTree := eT.isTree_iff.mp hT
  refine isNatTreeStrategy_iff.mpr ⟨hr', hT', by simp [hroot], fun v hv ↦ hout (e.symm v)
    fun hs ↦ hv ⟨e.symm v, hs, e.apply_symm_apply v⟩, fun u hu hpu ↦ ?_⟩
  let u₀ : T.verts := eT.symm u
  have hu₀ : u₀.val ≠ r := fun h ↦ hu (by
    have h1 : u = eT u₀ := (eT.apply_symm_apply u).symm
    have h2 : u.val = e u₀.val := congrArg Subtype.val h1
    rw [h2, h])
  have hpar_eq : hT'.treeParent ⟨e r, hr'⟩ u = eT (hT.treeParent ⟨r, hr⟩ u₀) := by
    have h0 : ⟨e r, hr'⟩ = eT ⟨r, hr⟩ := Subtype.ext rfl
    have hu1 : u = eT u₀ := (eT.apply_symm_apply u).symm
    rw [h0, hu1]
    exact iso_treeParent_apply eT hT hT' ⟨r, hr⟩ u₀
  have hpu_val : (hT'.treeParent ⟨e r, hr'⟩ u).val = e (hT.treeParent ⟨r, hr⟩ u₀).val := by
    rw [hpar_eq]; rfl
  have hpu₀ : (hT.treeParent ⟨r, hr⟩ u₀).val ≠ r := fun h ↦ hpu (by rw [hpu_val, h])
  rw [hpu_val]
  have hu_val : u.val = e u₀.val := congrArg Subtype.val (eT.apply_symm_apply u).symm
  rw [hu_val]
  rw [e.symm_apply_apply, e.symm_apply_apply]
  exact hpar u₀ hu₀ hpu₀

private lemma pathGraph_dist_eq {m : ℕ} (a b : Fin m) :
    (pathGraph m).dist a b = (a.val - b.val : ℤ).natAbs := by
  have hwalk_le : ∀ {x y : Fin m} (w : (pathGraph m).Walk x y),
      (x.val - y.val : ℤ).natAbs ≤ w.length := by
    intro x y w
    induction w with
    | nil => simp
    | @cons u v z huv tail ih =>
      have hadj := pathGraph_adj.mp huv
      rw [Walk.length_cons]
      omega
  have hlow : (a.val - b.val : ℤ).natAbs ≤ (pathGraph m).dist a b := by
    obtain ⟨w, hw⟩ := ((preconnected_pathGraph m) a b).exists_walk_length_eq_dist
    rw [← hw]
    exact hwalk_le w
  have hwalk_up : ∀ (d : ℕ) (x : Fin m) (hd : x.val + d < m),
      ∃ w : (pathGraph m).Walk x ⟨x.val + d, hd⟩, w.length = d := by
    intro d
    induction d with
    | zero =>
      intro x hd
      exact ⟨Walk.copy Walk.nil rfl (Fin.ext (by simp)), by simp⟩
    | succ d ih =>
      intro x hd
      have hx1 : x.val + 1 < m := by omega
      let x' : Fin m := ⟨x.val + 1, hx1⟩
      have hd' : x'.val + d < m := by dsimp [x']; omega
      obtain ⟨w, hw⟩ := ih x' hd'
      have hadj : (pathGraph m).Adj x x' := pathGraph_adj.mpr (Or.inl rfl)
      have heq : (⟨x'.val + d, hd'⟩ : Fin m) = ⟨x.val + (d + 1), hd⟩ :=
        Fin.ext (by dsimp [x']; omega)
      exact ⟨(Walk.cons hadj w).copy rfl heq, by simp [hw]⟩
  have hup : (pathGraph m).dist a b ≤ (a.val - b.val : ℤ).natAbs := by
    rcases le_total a.val b.val with hab | hba
    · obtain ⟨w, hw⟩ := hwalk_up (b.val - a.val) a (by omega)
      have hfin : (⟨a.val + (b.val - a.val), by omega⟩ : Fin m) = b :=
        Fin.ext (Nat.add_sub_cancel' hab)
      have hd := dist_le (w.copy rfl hfin)
      rw [Walk.length_copy, hw] at hd
      rw [show (a.val - b.val : ℤ).natAbs = b.val - a.val by omega]
      exact hd
    · obtain ⟨w, hw⟩ := hwalk_up (a.val - b.val) b (by omega)
      have hfin : (⟨b.val + (a.val - b.val), by omega⟩ : Fin m) = a :=
        Fin.ext (Nat.add_sub_cancel' hba)
      have hd := dist_le (w.copy rfl hfin)
      rw [Walk.length_copy, hw, dist_comm] at hd
      rw [show (a.val - b.val : ℤ).natAbs = a.val - b.val by omega]
      exact hd
  exact le_antisymm hup hlow

private def cycleGraphRotIso {n : ℕ} (hn : 1 ≤ n) (r : Fin n) :
    cycleGraph n ≃g cycleGraph n :=
  let _ : NeZero n := ⟨by omega⟩
  { toFun := fun x ↦ x + r
    invFun := fun x ↦ x - r
    left_inv := fun x ↦ add_sub_cancel_right x r
    right_inv := fun x ↦ sub_add_cancel x r
    map_rel_iff' := by
      intro a b
      simp only [cycleGraph_adj', Equiv.coe_fn_mk, add_sub_add_right_eq_sub] }

private def cycleGraphNegIso {n : ℕ} (hn : 1 ≤ n) : cycleGraph n ≃g cycleGraph n :=
  let _ : NeZero n := ⟨by omega⟩
  { toFun := fun x ↦ -x
    invFun := fun x ↦ -x
    left_inv := neg_neg
    right_inv := neg_neg
    map_rel_iff' := by
      intro a b
      simp only [cycleGraph_adj', Equiv.coe_fn_mk]
      simp_rw [neg_sub_neg]
      exact or_comm }

private lemma cycleGraph_dist_zero_ge {n : ℕ} (hn : 1 ≤ n) (v : Fin n) :
    min v.val (n - v.val) ≤ (cycleGraph n).dist ⟨0, hn⟩ v := by
  let _ : NeZero n := ⟨by omega⟩
  have hstep : ∀ x y : Fin n, (cycleGraph n).Adj x y →
      min x.val (n - x.val) ≤ min y.val (n - y.val) + 1 ∧
      min y.val (n - y.val) ≤ min x.val (n - x.val) + 1 := by
    have hsucc : ∀ a b : Fin n, (b - a).val = 1 →
        min a.val (n - a.val) ≤ min b.val (n - b.val) + 1 ∧
        min b.val (n - b.val) ≤ min a.val (n - a.val) + 1 := by
      intro a b hba
      have hn2 : 2 ≤ n := by
        by_contra hlt
        have hn1 : n ≤ 1 := by omega
        have hzero : b - a = 0 := Fin.ext (by omega)
        rw [hzero] at hba; simp at hba
      have hba' : b - a = ⟨1, by omega⟩ := Fin.ext hba
      have hb_eq : b = a + ⟨1, by omega⟩ := by rw [← hba']; exact (add_sub_cancel a b).symm
      have hb_val : b.val = (a.val + 1) % n := by rw [hb_eq]; rfl
      by_cases ha1 : a.val + 1 < n
      · rw [Nat.mod_eq_of_lt ha1] at hb_val; omega
      · have han : a.val + 1 = n := by omega
        rw [han, Nat.mod_self] at hb_val; omega
    intro x y hxy
    rcases cycleGraph_adj'.mp hxy with h | h
    · exact (hsucc y x h).symm
    · exact hsucc x y h
  have hwalk : ∀ {u v : Fin n} (w : (cycleGraph n).Walk u v),
      min v.val (n - v.val) ≤ min u.val (n - u.val) + w.length := by
    intro u v w
    induction w with
    | nil => simp
    | @cons x y z hxy tail ih =>
      have hs := (hstep x y hxy).2
      rw [Walk.length_cons]
      omega
  obtain ⟨w, hw⟩ := ((preconnected_cycleGraph (n := n)) ⟨0, hn⟩ v).exists_walk_length_eq_dist
  have h0 := hwalk w
  have hmin0 : min (⟨0, hn⟩ : Fin n).val (n - (⟨0, hn⟩ : Fin n).val) = 0 := by simp
  rw [hw, hmin0, zero_add] at h0
  exact h0

private def cycleFwdWalk (n : ℕ) : ∀ m : ℕ, (hm : m < n) →
    (cycleGraph n).Walk ⟨0, by omega⟩ ⟨m, hm⟩
  | 0, _ => Walk.nil
  | m + 1, hm =>
    have hm' : m < n := Nat.lt_of_succ_lt hm
    have hadj : (cycleGraph n).Adj ⟨m, hm'⟩ ⟨m + 1, hm⟩ := by
      rw [cycleGraph_adj']
      right
      have h1 : (⟨m + 1, hm⟩ - ⟨m, hm'⟩ : Fin n) = ⟨1, by omega⟩ := by
        ext; simp [Fin.coe_sub_iff_le.mpr (by simp : (⟨m, hm'⟩ : Fin n) ≤ ⟨m + 1, hm⟩)]
      simp [h1]
    (cycleFwdWalk n m hm').concat hadj

private lemma cycleFwdWalk_length (n m : ℕ) (hm : m < n) :
    (cycleFwdWalk n m hm).length = m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [cycleFwdWalk, ih]

private lemma cycleFwdWalk_mem_support (n m : ℕ) (hm : m < n) (x : Fin n) :
    x ∈ (cycleFwdWalk n m hm).support ↔ x.val ≤ m := by
  induction m with
  | zero =>
    constructor
    · intro hx
      have hnil : (cycleFwdWalk n 0 hm).support = [⟨0, by omega⟩] := rfl
      rw [hnil, List.mem_singleton] at hx
      have hx0 : x.val = 0 := congrArg Fin.val hx
      omega
    · intro hx
      have hxeq : x = ⟨0, by omega⟩ := Fin.ext (Nat.le_zero.mp hx)
      rw [hxeq]
      exact Walk.start_mem_support _
  | succ m ih =>
    have hsup : (cycleFwdWalk n (m + 1) hm).support =
        (cycleFwdWalk n m (Nat.lt_of_succ_lt hm)).support ++ [⟨m + 1, hm⟩] :=
      Walk.support_concat _ _
    rw [hsup, List.mem_append, List.mem_singleton, ih (Nat.lt_of_succ_lt hm)]
    constructor
    · rintro (h | rfl)
      · omega
      · exact le_rfl
    · intro hx
      rcases lt_or_eq_of_le hx with h | h
      · exact Or.inl (Nat.lt_succ_iff.mp h)
      · exact Or.inr (Fin.ext h)

private lemma cycleFwdWalk_isPath (n m : ℕ) (hm : m < n) :
    (cycleFwdWalk n m hm).IsPath := by
  induction m with
  | zero => exact Walk.IsPath.nil
  | succ m ih =>
    refine (ih (Nat.lt_of_succ_lt hm)).concat (fun hmem ↦ ?_) _
    have hle := (cycleFwdWalk_mem_support n m (Nat.lt_of_succ_lt hm) ⟨m + 1, hm⟩).mp hmem
    dsimp at hle
    omega

private lemma cycleFwdWalk_support_getElem (n m : ℕ) (hm : m < n) (i : ℕ)
    (hi : i < (cycleFwdWalk n m hm).support.length) :
    (cycleFwdWalk n m hm).support[i] = ⟨i, by
      rw [Walk.length_support, cycleFwdWalk_length] at hi; omega⟩ := by
  induction m generalizing i with
  | zero =>
    have hlen : (cycleFwdWalk n 0 hm).support.length = 1 := by
      rw [Walk.length_support, cycleFwdWalk_length]
    have hi0 : i = 0 := by omega
    subst hi0; rfl
  | succ m ih =>
    have hsup : (cycleFwdWalk n (m + 1) hm).support =
        (cycleFwdWalk n m (Nat.lt_of_succ_lt hm)).support ++ [⟨m + 1, hm⟩] :=
      Walk.support_concat _ _
    have hlen : (cycleFwdWalk n m (Nat.lt_of_succ_lt hm)).support.length = m + 1 := by
      rw [Walk.length_support, cycleFwdWalk_length]
    rw [Walk.length_support, cycleFwdWalk_length] at hi
    by_cases him : i < m + 1
    · simp only [hsup]
      rw [List.getElem_append_left (by omega)]
      exact ih (Nat.lt_of_succ_lt hm) i (by omega)
    · have him_eq : i = m + 1 := by omega
      subst him_eq
      simp only [hsup]
      rw [List.getElem_append_right (by omega)]
      simp [hlen]

private lemma cycleFwdWalk_strategy {n m : ℕ} (hm : m < n) :
    let p := cycleFwdWalk n m hm
    let T := p.toSubgraph
    let w := treeDepthStrategyWeight T p.start_mem_verts_toSubgraph m
    (cycleGraph n).IsNatTreeStrategy T ⟨0, by omega⟩ w ∧
      (∀ x : Fin n, w x = if x.val = 0 then 0 else if x.val ≤ m then 2 ^ (m - x.val) else 0) ∧
      ∑ x : Fin n, w x = 2 ^ m - 1 := by
  intro p T w
  have hp : p.IsPath := cycleFwdWalk_isPath n m hm
  let e : pathGraph (p.length + 1) ≃g T.coe := hp.pathGraphIsoToSubgraph
  have hT : T.coe.IsTree := by
    have hPT : (pathGraph (p.length + 1)).IsTree :=
      ⟨connected_pathGraph_add_one _, isAcyclic_hasse_of_linearOrder _⟩
    exact e.isTree_iff.mp hPT
  have hdist_eq : ∀ x (hx : x ∈ T.verts),
      T.coe.dist ⟨⟨0, by omega⟩, p.start_mem_verts_toSubgraph⟩ ⟨x, hx⟩ = x.val := by
    intro x hx
    have hx_supp : x ∈ p.support := p.mem_verts_toSubgraph.mp hx
    have hx_le : x.val ≤ m := (cycleFwdWalk_mem_support n m hm x).mp hx_supp
    have hlen : p.length = m := cycleFwdWalk_length n m hm
    have he0 : e 0 = ⟨⟨0, by omega⟩, p.start_mem_verts_toSubgraph⟩ := by
      apply Subtype.ext
      exact cycleFwdWalk_support_getElem n m hm 0 (by rw [Walk.length_support, hlen]; omega)
    have hex : e ⟨x.val, by omega⟩ = ⟨x, hx⟩ := by
      apply Subtype.ext
      exact cycleFwdWalk_support_getElem n m hm x.val (by rw [Walk.length_support, hlen]; omega)
    rw [← he0, ← hex, e.dist_eq, pathGraph_dist_eq]
    simp
  have hw_strat : (cycleGraph n).IsNatTreeStrategy T ⟨0, by omega⟩ w := by
    refine isNatTreeStrategy_treeDepthStrategyWeight p.start_mem_verts_toSubgraph hT fun u ↦ ?_
    rw [hdist_eq u.val u.property]
    exact (cycleFwdWalk_mem_support n m hm u.val).mp (p.mem_verts_toSubgraph.mp u.property)
  have hw_eval : ∀ x : Fin n,
      w x = if x.val = 0 then 0 else if x.val ≤ m then 2 ^ (m - x.val) else 0 := by
    intro x
    dsimp only [w]
    by_cases hx0 : x = ⟨0, by omega⟩
    · rw [hx0, treeDepthStrategyWeight_root]; simp
    · have hx0' : x.val ≠ 0 := fun h ↦ hx0 (Fin.ext h)
      by_cases hx_le : x.val ≤ m
      · have hxT : x ∈ T.verts := p.mem_verts_toSubgraph.mpr
          ((cycleFwdWalk_mem_support n m hm x).mpr hx_le)
        rw [treeDepthStrategyWeight_apply_mem T p.start_mem_verts_toSubgraph m hxT hx0,
          hdist_eq x hxT]
        simp [hx0', hx_le]
      · have hxT : x ∉ T.verts := fun h ↦
          hx_le ((cycleFwdWalk_mem_support n m hm x).mp (p.mem_verts_toSubgraph.mp h))
        rw [treeDepthStrategyWeight_of_notMem T p.start_mem_verts_toSubgraph m hxT]
        simp [hx0', hx_le]
  have hsum : ∑ x : Fin n, w x = 2 ^ m - 1 := by
    have hsum_pow : ∀ k : ℕ, ∑ i ∈ Finset.range k, 2 ^ i = 2 ^ k - 1 := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, ih, pow_succ']
        have := Nat.one_le_two_pow (n := k)
        omega
    let S : Finset (Fin n) := Finset.univ.filter (fun x : Fin n ↦ 1 ≤ x.val ∧ x.val ≤ m)
    have hsplit : ∑ x : Fin n, w x = ∑ x ∈ S, 2 ^ (m - x.val) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun x : Fin n ↦ 1 ≤ x.val ∧ x.val ≤ m) w]
      have h0 : ∑ x ∈ Finset.univ.filter (fun x : Fin n ↦ ¬(1 ≤ x.val ∧ x.val ≤ m)), w x = 0 := by
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        rw [Finset.mem_filter] at hx
        rw [hw_eval x]
        split_ifs <;> omega
      rw [h0, add_zero]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [Finset.mem_filter] at hx
      rw [hw_eval x]
      split_ifs <;> omega
    have hbij : ∑ x ∈ S, 2 ^ (m - x.val) = ∑ j ∈ Finset.range m, 2 ^ j := by
      refine Finset.sum_bij (fun x hx ↦ m - x.val) ?_ ?_ ?_ ?_
      · intro x hx
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        exact Finset.mem_range.mpr (by omega)
      · intro x₁ hx₁ x₂ hx₂ heq
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
        exact Fin.ext (by omega)
      · intro j hj
        rw [Finset.mem_range] at hj
        refine ⟨⟨m - j, by omega⟩, ?_, by simp; omega⟩
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      · intro _ _; rfl
    rw [hsplit, hbij, hsum_pow m]
  exact ⟨hw_strat, hw_eval, hsum⟩

private lemma cycleGraph_pebblingNumber_eq_zero {n : ℕ} (hn : 1 ≤ n) :
    (cycleGraph n).pebblingNumber = (cycleGraph n).rootPebblingNumber ⟨0, hn⟩ := by
  let _ : NeZero n := ⟨by omega⟩
  rw [pebblingNumber_eq_iSup_rootPebblingNumber]
  refine le_antisymm (iSup_le fun r ↦ ?_)
    (le_iSup (fun r ↦ (cycleGraph n).rootPebblingNumber r) _)
  have heq := (cycleGraphRotIso hn r).rootPebblingNumber_eq ⟨0, hn⟩
  have h0r : cycleGraphRotIso hn r ⟨0, hn⟩ = r := Fin.ext (by simp [cycleGraphRotIso])
  rw [h0r] at heq
  exact heq.le

private lemma cycleGraph_upper_of_fwd {n m κ : ℕ} (hm : m < n) (hκ : 0 < κ)
    (hcov : ∀ v : Fin n, v ≠ ⟨0, by omega⟩ →
      κ ≤ (if v.val = 0 then 0 else if v.val ≤ m then 2 ^ (m - v.val) else 0) +
        (if (n - v.val) = 0 then 0 else if n - v.val ≤ m then 2 ^ (m - (n - v.val)) else 0)) :
    (cycleGraph n).rootPebblingNumber ⟨0, by omega⟩ ≤
      (((2 * (2 ^ m - 1)) / κ + 1 : ℕ) : ℕ∞) := by
  let _ : NeZero n := ⟨by omega⟩
  obtain ⟨hw1, hw1_eval, hsum1⟩ := cycleFwdWalk_strategy hm
  let p1 := cycleFwdWalk n m hm
  let T1 := p1.toSubgraph
  let w1 := treeDepthStrategyWeight T1 p1.start_mem_verts_toSubgraph m
  let eNeg := cycleGraphNegIso (by omega : 1 ≤ n)
  let T2 := T1.map eNeg.toHom
  let w2 : Fin n → ℕ := fun x ↦ w1 (eNeg.symm x)
  have hw2 : (cycleGraph n).IsNatTreeStrategy T2 ⟨0, by omega⟩ w2 := by
    have h0 : eNeg ⟨0, by omega⟩ = ⟨0, by omega⟩ := Fin.ext (by simp [eNeg, cycleGraphNegIso])
    dsimp only [T2, w2]
    rw [← h0]
    exact isNatTreeStrategy_map_iso eNeg hw1
  have hsum2 : ∑ x : Fin n, w2 x = 2 ^ m - 1 := by
    calc ∑ x : Fin n, w1 (eNeg.symm x)
        = ∑ x : Fin n, w1 x := Fintype.sum_equiv eNeg.symm.toEquiv _ _ fun _ ↦ rfl
      _ = 2 ^ m - 1 := hsum1
  let Tfam : Fin 2 → (cycleGraph n).Subgraph := fun i ↦ if i = 0 then T1 else T2
  let wfam : Fin 2 → Fin n → ℕ := fun i ↦ if i = 0 then w1 else w2
  have hfam : ∀ i : Fin 2, (cycleGraph n).IsNatTreeStrategy (Tfam i) ⟨0, by omega⟩ (wfam i) := by
    intro i; fin_cases i
    · dsimp only [Tfam, wfam, T1, w1]; simpa using hw1
    · simpa [Tfam, wfam] using hw2
  have hcov' : ∀ v : Fin n, v ≠ ⟨0, by omega⟩ → κ ≤ ∑ i : Fin 2, wfam i v := by
    intro v hv0
    have hsum_two : ∑ i : Fin 2, wfam i v = w1 v + w2 v := by
      rw [show (Finset.univ : Finset (Fin 2)) = {0, 1} by decide, Finset.sum_pair (by decide)]
      simp [wfam]
    rw [hsum_two]
    have hv0_0 : v ≠ 0 := fun h ↦ hv0 (Fin.ext (congrArg Fin.val h))
    have hneg : (eNeg.symm v).val = n - v.val := by
      have hsymm : eNeg.symm v = -v := rfl
      rw [hsymm, Fin.val_neg v, ite_eq_right_iff.mpr fun h ↦ absurd h hv0_0]
    have hw2_eval : w2 v =
        if n - v.val = 0 then 0 else if n - v.val ≤ m then 2 ^ (m - (n - v.val)) else 0 := by
      dsimp only [w2]
      rw [show w1 (eNeg.symm v) = _ from hw1_eval (eNeg.symm v), hneg]
    dsimp only [w1]
    rw [hw1_eval v, hw2_eval]
    exact hcov v hv0
  have hχ : ∑ i : Fin 2, ∑ v : Fin n, wfam i v ≤ 2 * (2 ^ m - 1) := by
    have hsum_two : ∑ i : Fin 2, ∑ v : Fin n, wfam i v = ∑ v, w1 v + ∑ v, w2 v := by
      rw [show (Finset.univ : Finset (Fin 2)) = {0, 1} by decide, Finset.sum_pair (by decide)]
      simp [wfam]
    rw [hsum_two, hsum1, hsum2]; omega
  exact rootPebblingNumber_le_of_natStrategyFamily Tfam wfam hfam hκ hcov' hχ

/-- Exact pebbling number of an even cycle `C_{2k}` (`1 ≤ k`): `π(C_{2k}) = 2 ^ k`. -/
theorem pebblingNumber_cycleGraph_even {k : ℕ} (hk : 1 ≤ k) :
    (cycleGraph (2 * k)).pebblingNumber = ((2 ^ k : ℕ) : ℕ∞) := by
  have hn : 1 ≤ 2 * k := by omega
  rw [cycleGraph_pebblingNumber_eq_zero hn]
  refine le_antisymm ?_ ?_
  · have hm : k < 2 * k := by omega
    have hle := cycleGraph_upper_of_fwd hm (by omega : 0 < 2) fun v hv0 ↦ by
      have hv_ne0 : v.val ≠ 0 := fun h ↦ hv0 (Fin.ext h)
      by_cases hvk : v.val < k
      · have h1 : 2 ^ 1 ≤ 2 ^ (k - v.val) := Nat.pow_le_pow_right (by omega) (by omega)
        simp only [hv_ne0, ite_false, hvk.le, ite_true]; omega
      · by_cases heq : v.val = k
        · have hn_ne : 2 * k - v.val ≠ 0 := by omega
          simp only [hv_ne0, hn_ne, ite_false, show v.val ≤ k by omega,
            show 2 * k - v.val ≤ k by omega, ite_true, show k - v.val = 0 by omega,
            show k - (2 * k - v.val) = 0 by omega, pow_zero]
          omega
        · have hn_ne : 2 * k - v.val ≠ 0 := by omega
          have hn_le : 2 * k - v.val ≤ k := by omega
          have h1 : 2 ^ 1 ≤ 2 ^ (k - (2 * k - v.val)) := Nat.pow_le_pow_right (by omega) (by omega)
          simp only [hn_ne, ite_false, hn_le, ite_true]; omega
    have hdiv : (2 * (2 ^ k - 1)) / 2 + 1 = 2 ^ k := by
      have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      omega
    rwa [hdiv] at hle
  · have hm : k < 2 * k := by omega
    let u : Fin (2 * k) := ⟨k, hm⟩
    have hreach : (cycleGraph (2 * k)).Reachable u ⟨0, hn⟩ :=
      preconnected_cycleGraph u ⟨0, hn⟩
    have hdist : (cycleGraph (2 * k)).dist u ⟨0, hn⟩ = k := by
      rw [dist_comm]
      have hge := cycleGraph_dist_zero_ge hn u
      have hle : (cycleGraph (2 * k)).dist ⟨0, hn⟩ u ≤ k := by
        have hd := dist_le (cycleFwdWalk (2 * k) k hm)
        rwa [cycleFwdWalk_length] at hd
      have hmin : min u.val (2 * k - u.val) = k := by dsimp [u]; omega
      omega
    simpa [hdist] using (cycleGraph (2 * k)).two_pow_dist_le_rootPebblingNumber hreach

/-- Exact pebbling number of an odd cycle `C_{2k+1}` (`1 ≤ k`):
`π(C_{2k+1}) = 2 * (2 ^ (k + 1) / 3) + 1`. -/
theorem pebblingNumber_cycleGraph_odd {k : ℕ} (hk : 1 ≤ k) :
    (cycleGraph (2 * k + 1)).pebblingNumber = ((2 * (2 ^ (k + 1) / 3) + 1 : ℕ) : ℕ∞) := by
  have hn : 1 ≤ 2 * k + 1 := by omega
  rw [cycleGraph_pebblingNumber_eq_zero hn]
  have hndvd : ¬ 3 ∣ 2 ^ (k + 1) := fun h ↦ by
    have := Nat.prime_three.dvd_of_dvd_pow h
    omega
  have hmod : 2 ^ (k + 1) % 3 = 1 ∨ 2 ^ (k + 1) % 3 = 2 := by
    have h3 : 2 ^ (k + 1) % 3 < 3 := Nat.mod_lt _ (by omega)
    have h0 : 2 ^ (k + 1) % 3 ≠ 0 := fun h ↦ hndvd (Nat.dvd_of_mod_eq_zero h)
    omega
  refine le_antisymm ?_ ?_
  · have hm : k + 1 < 2 * k + 1 := by omega
    have hle := cycleGraph_upper_of_fwd hm (by omega : 0 < 3) fun v hv0 ↦ by
      have hv_ne0 : v.val ≠ 0 := fun h ↦ hv0 (Fin.ext h)
      by_cases hv_lt : v.val < k
      · have h2 : 2 ^ 2 ≤ 2 ^ (k + 1 - v.val) := Nat.pow_le_pow_right (by omega) (by omega)
        simp only [hv_ne0, ite_false, show v.val ≤ k + 1 by omega, ite_true]; omega
      · by_cases heq1 : v.val = k
        · have hn_ne : 2 * k + 1 - v.val ≠ 0 := by omega
          simp only [hv_ne0, hn_ne, ite_false, show v.val ≤ k + 1 by omega,
            show 2 * k + 1 - v.val ≤ k + 1 by omega, ite_true, show k + 1 - v.val = 1 by omega,
            show k + 1 - (2 * k + 1 - v.val) = 0 by omega, pow_one, pow_zero]; omega
        · by_cases heq2 : v.val = k + 1
          · have hn_ne : 2 * k + 1 - v.val ≠ 0 := by omega
            simp only [hv_ne0, hn_ne, ite_false, show v.val ≤ k + 1 by omega,
              show 2 * k + 1 - v.val ≤ k + 1 by omega, ite_true, show k + 1 - v.val = 0 by omega,
              show k + 1 - (2 * k + 1 - v.val) = 1 by omega, pow_one, pow_zero]; omega
          · have hn_ne : 2 * k + 1 - v.val ≠ 0 := by omega
            have hn_le : 2 * k + 1 - v.val ≤ k + 1 := by omega
            have h2 : 2 ^ 2 ≤ 2 ^ (k + 1 - (2 * k + 1 - v.val)) :=
              Nat.pow_le_pow_right (by omega) (by omega)
            simp only [hn_ne, ite_false, hn_le, ite_true]; omega
    have hdiv : (2 * (2 ^ (k + 1) - 1)) / 3 = 2 * (2 ^ (k + 1) / 3) := by
      have hdm := Nat.div_add_mod (2 ^ (k + 1)) 3
      have h1 : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
      rcases hmod with hm1 | hm2 <;> omega
    rwa [hdiv] at hle
  · let q : ℕ := 2 ^ (k + 1) / 3
    let uk : Fin (2 * k + 1) := ⟨k, by omega⟩
    let uk1 : Fin (2 * k + 1) := ⟨k + 1, by omega⟩
    let C : Fin (2 * k + 1) → ℕ := pebblingSingleStack uk q + pebblingSingleStack uk1 q
    have hcnt : pebblingSize C = 2 * q := by
      simp only [C, pebblingSize_add, pebblingSize_pebblingSingleStack]; omega
    let wLR : Fin (2 * k + 1) → ℕ := fun x ↦
      if x.val = 0 then 0 else if x.val ≤ k then 2 ^ (k + 1 - x.val) else 2 ^ (x.val - (k + 1))
    let wRL : Fin (2 * k + 1) → ℕ := fun x ↦
      if x.val = 0 then 0 else if x.val ≤ k then 2 ^ (k - x.val) else 2 ^ (x.val - k)
    let ΦLR : (Fin (2 * k + 1) → ℕ) → ℕ := fun D ↦ ∑ x, D x * wLR x
    let ΦRL : (Fin (2 * k + 1) → ℕ) → ℕ := fun D ↦ ∑ x, D x * wRL x
    let Inv : (Fin (2 * k + 1) → ℕ) → Prop :=
      fun D ↦ D ⟨0, hn⟩ = 0 ∧ ΦLR D < 2 ^ (k + 1) ∧ ΦRL D < 2 ^ (k + 1)
    have hInv_step : ∀ {D₁ D₂ : Fin (2 * k + 1) → ℕ},
        (cycleGraph (2 * k + 1)).PebblingStep D₁ D₂ → Inv D₁ → Inv D₂ := by
      intro D₁ D₂ hs ⟨h0, hLR, hRL⟩
      obtain ⟨u, v, hadj, hu, rfl⟩ := pebblingStep_iff_exists_pebblingMove.mp hs
      have hne : u ≠ v := (cycleGraph (2 * k + 1)).ne_of_adj hadj
      have hu0 : u ≠ ⟨0, hn⟩ := fun h ↦ by rw [h, h0] at hu; omega
      have hstep_adj : (u.val + 1 = v.val ∨ v.val + 1 = u.val) ∨
          (u.val = 0 ∧ v.val = 2 * k) ∨ (v.val = 0 ∧ u.val = 2 * k) := by
        rcases cycleGraph_adj'.mp hadj with h1 | h1
        · by_cases huv : v ≤ u
          · have := Fin.coe_sub_iff_le.mpr huv; omega
          · have := Fin.coe_sub_iff_lt.mpr (not_le.mp huv); omega
        · by_cases huv : u ≤ v
          · have := Fin.coe_sub_iff_le.mpr huv; omega
          · have := Fin.coe_sub_iff_lt.mpr (not_le.mp huv); omega
      have hv0 : v ≠ ⟨0, hn⟩ := by
        intro hvz
        have hvz' : v.val = 0 := congrArg Fin.val hvz
        have hu1 : u.val = 1 ∨ u.val = 2 * k := by omega
        rcases hu1 with hu1 | hu2k
        · have hw : wLR u = 2 ^ k := by dsimp only [wLR]; simp [hu1, show 1 ≤ k by omega]
          have hge : 2 ^ (k + 1) ≤ ΦLR D₁ := by
            calc 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ']
              _ ≤ D₁ u * wLR u := by rw [hw]; exact Nat.mul_le_mul_right _ hu
              _ ≤ ΦLR D₁ := Finset.single_le_sum (f := fun x ↦ D₁ x * wLR x)
                  (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ u)
          omega
        · have hw : wRL u = 2 ^ k := by
            dsimp only [wRL]
            have hne0 : 2 * k ≠ 0 := by omega
            have hnk : ¬ 2 * k ≤ k := by omega
            simp [hu2k, hne0, hnk, show 2 * k - k = k by omega]
          have hge : 2 ^ (k + 1) ≤ ΦRL D₁ := by
            calc 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ']
              _ ≤ D₁ u * wRL u := by rw [hw]; exact Nat.mul_le_mul_right _ hu
              _ ≤ ΦRL D₁ := Finset.single_le_sum (f := fun x ↦ D₁ x * wRL x)
                  (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ u)
          omega
      have hu0' : u.val ≠ 0 := fun h ↦ hu0 (Fin.ext h)
      have hv0' : v.val ≠ 0 := fun h ↦ hv0 (Fin.ext h)
      have hadj_nat : u.val + 1 = v.val ∨ v.val + 1 = u.val := by omega
      have hwLR_step : wLR v ≤ 2 * wLR u := by
        dsimp only [wLR]
        simp only [hu0', hv0', ite_false]
        split_ifs with hvk huk huk'
        · have hle : k + 1 - v.val ≤ (k + 1 - u.val) + 1 := by omega
          calc 2 ^ (k + 1 - v.val) ≤ 2 ^ ((k + 1 - u.val) + 1) :=
                Nat.pow_le_pow_right (by omega) hle
            _ = 2 * 2 ^ (k + 1 - u.val) := by rw [pow_succ']
        · have h_uv : u.val = k + 1 ∧ v.val = k := by omega
          simp [h_uv.1, h_uv.2]
        · have h_uv : u.val = k ∧ v.val = k + 1 := by omega
          simp [h_uv.1, h_uv.2]
        · have hle : v.val - (k + 1) ≤ (u.val - (k + 1)) + 1 := by omega
          calc 2 ^ (v.val - (k + 1)) ≤ 2 ^ ((u.val - (k + 1)) + 1) :=
                Nat.pow_le_pow_right (by omega) hle
            _ = 2 * 2 ^ (u.val - (k + 1)) := by rw [pow_succ']
      have hwRL_step : wRL v ≤ 2 * wRL u := by
        dsimp only [wRL]
        simp only [hu0', hv0', ite_false]
        split_ifs with hvk huk huk'
        · have hle : k - v.val ≤ (k - u.val) + 1 := by omega
          calc 2 ^ (k - v.val) ≤ 2 ^ ((k - u.val) + 1) :=
                Nat.pow_le_pow_right (by omega) hle
            _ = 2 * 2 ^ (k - u.val) := by rw [pow_succ']
        · have h_uv : u.val = k + 1 ∧ v.val = k := by omega
          simp [h_uv.1, h_uv.2]
        · have h_uv : u.val = k ∧ v.val = k + 1 := by omega
          simp [h_uv.1, h_uv.2]
        · have hle : v.val - k ≤ (u.val - k) + 1 := by omega
          calc 2 ^ (v.val - k) ≤ 2 ^ ((u.val - k) + 1) :=
                Nat.pow_le_pow_right (by omega) hle
            _ = 2 * 2 ^ (u.val - k) := by rw [pow_succ']
      have hphi_le : ∀ (w : Fin (2 * k + 1) → ℕ), w v ≤ 2 * w u →
          ∑ x, pebblingMove D₁ u v x * w x ≤ ∑ x, D₁ x * w x := by
        intro w hw
        have hpt : ∀ x, pebblingMove D₁ u v x * w x + (if x = u then 2 * w u else 0) ≤
            D₁ x * w x + (if x = v then w v else 0) := by
          intro x
          by_cases hxu : x = u
          · subst hxu
            rw [pebblingMove_apply_source D₁ hne, Nat.sub_mul]
            have h2 : 2 * w x ≤ D₁ x * w x := Nat.mul_le_mul_right _ hu
            simp [hne]; omega
          · by_cases hxv : x = v
            · subst hxv; simp [hxu, add_mul]
            · rw [pebblingMove_apply_of_ne D₁ hxu hxv]; simp [hxu, hxv]
        have hsum := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) ↦ hpt x
        simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hsum
        omega
      exact ⟨by rw [pebblingMove_apply_of_ne D₁ hu0.symm hv0.symm, h0],
        lt_of_le_of_lt (hphi_le wLR hwLR_step) hLR,
        lt_of_le_of_lt (hphi_le wRL hwRL_step) hRL⟩
    have hInvC : Inv C := by
      have h3q : 3 * q < 2 ^ (k + 1) := by
        have hdm := Nat.div_add_mod (2 ^ (k + 1)) 3
        rcases hmod with hm1 | hm2 <;> omega
      have hC0 : C ⟨0, hn⟩ = 0 := by
        have huk0 : (⟨0, hn⟩ : Fin (2 * k + 1)) ≠ uk := by simp [uk, Fin.ext_iff]; omega
        have huk10 : (⟨0, hn⟩ : Fin (2 * k + 1)) ≠ uk1 := by simp [uk1, Fin.ext_iff]
        simp only [C, Pi.add_apply, pebblingSingleStack_of_ne q huk0,
          pebblingSingleStack_of_ne q huk10, add_zero]
      have hLR_C : ΦLR C < 2 ^ (k + 1) := by
        have hs : ΦLR C = q * wLR uk + q * wLR uk1 := by
          simp only [ΦLR, C, Pi.add_apply, add_mul, Finset.sum_add_distrib]
          rw [Fintype.sum_eq_single uk (fun x hx ↦ by simp [pebblingSingleStack_of_ne q hx]),
            Fintype.sum_eq_single uk1 (fun x hx ↦ by simp [pebblingSingleStack_of_ne q hx])]
          simp
        have hwuk : wLR uk = 2 := by dsimp only [wLR, uk]; simp [show k ≠ 0 by omega]
        have hwuk1 : wLR uk1 = 1 := by
          dsimp only [wLR, uk1]; simp [show ¬ k + 1 ≤ k by omega]
        rw [hs, hwuk, hwuk1]; omega
      have hRL_C : ΦRL C < 2 ^ (k + 1) := by
        have hs : ΦRL C = q * wRL uk + q * wRL uk1 := by
          simp only [ΦRL, C, Pi.add_apply, add_mul, Finset.sum_add_distrib]
          rw [Fintype.sum_eq_single uk (fun x hx ↦ by simp [pebblingSingleStack_of_ne q hx]),
            Fintype.sum_eq_single uk1 (fun x hx ↦ by simp [pebblingSingleStack_of_ne q hx])]
          simp
        have hwuk : wRL uk = 1 := by dsimp only [wRL, uk]; simp [show k ≠ 0 by omega]
        have hwuk1 : wRL uk1 = 2 := by
          dsimp only [wRL, uk1]; simp [show ¬ k + 1 ≤ k by omega]
        rw [hs, hwuk, hwuk1]; omega
      exact ⟨hC0, hLR_C, hRL_C⟩
    have hunsol : ¬ (cycleGraph (2 * k + 1)).PebblingReachable C ⟨0, hn⟩ := by
      rw [pebblingReachable_iff_exists]
      rintro ⟨D', hreach, hr⟩
      rw [pebblingSteps_def] at hreach
      have hInvD' : Inv D' := by
        clear hr
        induction hreach with
        | refl => exact hInvC
        | tail _ hs ih => exact hInv_step hs ih
      omega
    exact add_one_le_rootPebblingNumber_of_blocking hcnt hunsol

end SimpleGraph
