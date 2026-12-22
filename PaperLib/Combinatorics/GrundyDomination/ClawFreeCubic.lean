module

public import PaperLib.Combinatorics.GrundyDomination.ClawFreeForcing
public import PaperLib.Combinatorics.GrundyDomination.ZeroForcing
public import PaperLib.Combinatorics.SimpleGraph.ClawFreeIndependence
public import PaperLib.Combinatorics.SimpleGraph.DiamondNecklace
public import PaperLib.Combinatorics.SimpleGraph.OddIndependence
public import Mathlib.Combinatorics.SimpleGraph.Prod

import Mathlib.Tactic.FinCases

/-!
# Zero Forcing in Claw-Free Cubic Graphs

Complete proofs under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the
Davila–Henning (2020) and He–Li–Song–Ji (2024) upper bounds for the zero forcing number $Z(G)$ and
independence number $\alpha(G)$ of finite connected claw-free cubic graphs, together with concrete
base-case and hypothesis-sharpness evaluations and the derived bound $Z(G) \le \alpha(G) + 1$.

## Main declarations

- **Concrete base-case and sharpness witnesses**:
  `SimpleGraph.zeroForcingNumber_completeGraph_fin_four`,
  `SimpleGraph.zeroForcingNumber_diamondNecklace_two`,
  `SimpleGraph.indepNum_diamondNecklace_two`,
  `SimpleGraph.zeroForcingNumber_boxProd_completeGraph_three_two`,
  `SimpleGraph.indepNum_boxProd_completeGraph_three_two`,
  `SimpleGraph.zeroForcingNumber_completeBipartiteGraph_three_three`.
- **Main zero forcing bounds**:
  `SimpleGraph.zeroForcingNumber_le_add_three_div_three_of_clawFree_cubic`,
  `SimpleGraph.zeroForcingNumber_le_indepNum_of_clawFree_cubic`,
  `SimpleGraph.zeroForcingNumber_le_indepNum_add_one_of_clawFree_cubic`.

## References

* Boštjan Brešar, Jaka Hedžet, Michael A. Henning, *Spreading in claw-free cubic graphs*,
  arXiv:2411.14889 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

/-! ### 1. Private Helpers -/

section Helpers

private def zfStepFin {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (B : Finset V) : Finset V :=
  B ∪ Finset.univ.filter fun v ↦
    ∃ u ∈ B, v ∉ B ∧ G.Adj u v ∧ ∀ w, G.Adj u w → w ∉ B → w = v

private lemma coe_zfStepFin {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (B : Finset V) :
    (zfStepFin G B : Set V) = G.zeroForcingStep (B : Set V) := by
  ext v
  simp only [zfStepFin, Finset.coe_union, Finset.coe_filter, Finset.mem_univ, true_and,
    Set.mem_union, Set.mem_ofPred_eq, Finset.mem_coe, mem_zeroForcingStep, zeroForces_iff]

private lemma coe_zfStepFin_iterate {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (B : Finset V) (n : ℕ) :
    ((zfStepFin G)^[n] B : Set V) = (G.zeroForcingStep)^[n] (B : Set V) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', coe_zfStepFin, ih]

private lemma isZeroForcingSet_of_zfStepFin_iterate {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {B : Finset V} {n : ℕ}
    (h : (zfStepFin G)^[n] B = Finset.univ) : G.IsZeroForcingSet (B : Set V) := by
  rw [isZeroForcingSet_iff]
  refine Set.eq_univ_of_univ_subset ?_
  have huniv : ((zfStepFin G)^[n] B : Set V) = Set.univ := by rw [h, Finset.coe_univ]
  rw [coe_zfStepFin_iterate] at huniv
  exact huniv ▸ Set.subset_iUnion (fun k ↦ (G.zeroForcingStep)^[k] (B : Set V)) n

private lemma zeroForcingClosure_eq_of_zeroForcingStep_eq {V : Type*} {G : SimpleGraph V}
    {S : Set V} (hS : G.zeroForcingStep S = S) : G.zeroForcingClosure S = S := by
  have hiter : ∀ n : ℕ, (G.zeroForcingStep)^[n] S = S := fun n ↦ by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih, hS]
  ext v
  simp [mem_zeroForcingClosure, hiter]

private lemma zeroForcingClosure_eq_of_step_two_eq {V : Type*} {G : SimpleGraph V}
    {B : Set V} (hstep : G.zeroForcingStep (G.zeroForcingStep B) = G.zeroForcingStep B) :
    G.zeroForcingClosure B = G.zeroForcingStep B := by
  refine Set.Subset.antisymm ?_ (G.zeroForcingStep_subset_zeroForcingClosure B)
  rw [zeroForcingClosure_def, Set.iUnion_subset_iff]
  intro n
  cases n with
  | zero => exact G.subset_zeroForcingStep B
  | succ m =>
    have hiter : ∀ k : ℕ,
        (G.zeroForcingStep)^[k] (G.zeroForcingStep B) = G.zeroForcingStep B := fun k ↦ by
      induction k with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply', ih, hstep]
    rw [Function.iterate_succ_apply, hiter m]

private lemma three_le_zeroForcingNumber_of_forall_degree_ge {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hcard : 3 ≤ Fintype.card V)
    (hdeg : ∀ v : V, 3 ≤ G.degree v) : 3 ≤ G.zeroForcingNumber := by
  classical
  refine le_zeroForcingNumber_iff.mpr fun B hB ↦ ?_
  by_contra hlt
  have hB_lt : B.ncard < 3 := by omega
  have hstep : G.zeroForcingStep B = B := by
    refine Set.Subset.antisymm (fun v hv ↦ ?_) (G.subset_zeroForcingStep B)
    rcases (G.mem_zeroForcingStep B v).mp hv with hvB | ⟨u, huB, hvB, huv, huniq⟩
    · exact hvB
    · exfalso
      have hsub : G.neighborFinset u ⊆ insert v (B.toFinset.erase u) := fun w hw ↦ by
        have huw : G.Adj u w := (G.mem_neighborFinset u w).mp hw
        by_cases hwB : w ∈ B
        · exact Finset.mem_insert_of_mem
            (Finset.mem_erase.mpr ⟨huw.ne', Set.mem_toFinset.mpr hwB⟩)
        · exact Finset.mem_insert.mpr (Or.inl (huniq w huw hwB))
      have hle_ins : G.degree u ≤ (insert v (B.toFinset.erase u)).card :=
        (G.card_neighborFinset_eq_degree u).symm ▸ Finset.card_le_card hsub
      have hu_mem : u ∈ B.toFinset := Set.mem_toFinset.mpr huB
      have h1 := Finset.card_insert_le v (B.toFinset.erase u)
      have h2 := Finset.card_erase_of_mem hu_mem
      have hpos : 1 ≤ B.toFinset.card := Finset.card_pos.mpr ⟨u, hu_mem⟩
      have hBfin : B.toFinset.card = B.ncard := by
        rw [← Set.ncard_coe_finset B.toFinset, Set.coe_toFinset]
      have hdu := hdeg u
      omega
  have hcl := zeroForcingClosure_eq_of_zeroForcingStep_eq hstep
  rw [isZeroForcingSet_iff, hcl] at hB
  have huniv : B.ncard = Fintype.card V := by
    rw [hB, Set.ncard_univ, Nat.card_eq_fintype_card]
  omega

private lemma isNIndepSet_map_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) {n : ℕ} {s : Finset V} (hs : G.IsNIndepSet n s) :
    H.IsNIndepSet n (s.map φ.toEquiv.toEmbedding) := by
  refine ⟨fun a ha b hb hab hadj ↦ ?_, by simpa using hs.card_eq⟩
  rcases Finset.mem_map.mp ha with ⟨a', ha', rfl⟩
  rcases Finset.mem_map.mp hb with ⟨b', hb', rfl⟩
  exact hs.isIndepSet ha' hb' (fun h ↦ hab (congrArg φ h)) (φ.map_adj_iff.mp hadj)

private lemma iso_indepNum_eq {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.indepNum = H.indepNum := by
  classical
  simp only [indepNum]
  congr 1
  ext n
  exact ⟨fun ⟨s, hs⟩ ↦ ⟨s.map e.toEquiv.toEmbedding, isNIndepSet_map_iso e hs⟩,
    fun ⟨t, ht⟩ ↦ ⟨t.map e.symm.toEquiv.toEmbedding, isNIndepSet_map_iso e.symm ht⟩⟩

private lemma card_units_eq_add_triangle_diamond {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hcf : G.IsClawFree)
    (hreg : G.IsRegularOfDegree 3) (hneK4 : IsEmpty (G ≃g completeGraph (Fin 4)))
    [Fintype G.triangleEdgeSubgraph.ConnectedComponent]
    [DecidablePred fun C : G.triangleEdgeSubgraph.ConnectedComponent ↦ G.IsTriangleUnit C.supp]
    [DecidablePred fun C : G.triangleEdgeSubgraph.ConnectedComponent ↦ G.IsDiamondUnit C.supp] :
    Fintype.card G.triangleEdgeSubgraph.ConnectedComponent =
      (Finset.univ.filter fun C : G.triangleEdgeSubgraph.ConnectedComponent ↦
        G.IsTriangleUnit C.supp).card +
      (Finset.univ.filter fun C : G.triangleEdgeSubgraph.ConnectedComponent ↦
        G.IsDiamondUnit C.supp).card := by
  classical
  have hpart : (Finset.univ : Finset G.triangleEdgeSubgraph.ConnectedComponent) =
      (Finset.univ.filter fun C ↦ G.IsTriangleUnit C.supp) ∪
        (Finset.univ.filter fun C ↦ G.IsDiamondUnit C.supp) := by
    ext C
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
    exact connectedComponent_triangleEdgeSubgraph_isTriangleUnit_or_isDiamondUnit
      hconn hcf hreg hneK4 C
  have hdisj : Disjoint
      (Finset.univ.filter fun C : G.triangleEdgeSubgraph.ConnectedComponent ↦
        G.IsTriangleUnit C.supp)
      (Finset.univ.filter fun C : G.triangleEdgeSubgraph.ConnectedComponent ↦
        G.IsDiamondUnit C.supp) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ not_isTriangleUnit_and_isDiamondUnit ⟨h1, h2⟩
  rw [← Finset.card_union_of_disjoint hdisj, ← hpart, Finset.card_univ]

end Helpers

/-! ### 2. Concrete Base-Case and Sharpness Witnesses (Standard Lean Axioms) -/

section Witnesses

/-- $K_4$ has zero forcing number `3`, showing the necessity of `G ≇ K₄` in both
`zeroForcingNumber_le_add_three_div_three_of_clawFree_cubic` ($3 \cdot 3 = 9 > 4 + 3$) and
`zeroForcingNumber_le_indepNum_add_one_of_clawFree_cubic` ($Z(K_4) = 3 > \alpha(K_4) + 1 = 2$). -/
theorem zeroForcingNumber_completeGraph_fin_four :
    (completeGraph (Fin 4)).zeroForcingNumber = 3 := by
  rw [completeGraph_eq_top, zeroForcingNumber_top, Nat.card_fin]

/-- The diamond-necklace $N_2$ (`diamondNecklace 2`) has zero forcing number `4`, showing
sharpness of `G ≇ N₂` in `zeroForcingNumber_le_add_three_div_three_of_clawFree_cubic`
($3 \cdot 4 = 12 > 8 + 3$) and sharpness of `14 ≤ Fintype.card V` in
`zeroForcingNumber_le_indepNum_of_clawFree_cubic`. -/
theorem zeroForcingNumber_diamondNecklace_two : (diamondNecklace 2).zeroForcingNumber = 4 := by
  refine le_antisymm ?_ ?_
  · let B : Finset (Fin 2 × Fin 4) := {(0, 0), (0, 2), (0, 3), (1, 2)}
    have hstep : (zfStepFin (diamondNecklace 2))^[3] B = Finset.univ := by
      dsimp only [B]; decide
    have hzf : (diamondNecklace 2).IsZeroForcingSet (B : Set (Fin 2 × Fin 4)) :=
      isZeroForcingSet_of_zfStepFin_iterate (diamondNecklace 2) hstep
    have hcard : B.card = 4 := by dsimp only [B]; decide
    simpa [Set.ncard_coe_finset, hcard] using
      (diamondNecklace 2).zeroForcingNumber_le_of_isZeroForcingSet hzf
  · refine le_zeroForcingNumber_iff.mpr fun B hB ↦ ?_
    by_contra hlt
    have hBlt : B.ncard < 4 := by omega
    let S₀F : Finset (Fin 2 × Fin 4) :=
      Finset.univ.filter fun u ↦ u.1 = 0 ∨ u.2 = 0 ∨ u.2 = 1
    let S₁F : Finset (Fin 2 × Fin 4) :=
      Finset.univ.filter fun u ↦ u.1 = 1 ∨ u.2 = 0 ∨ u.2 = 1
    let S₀ : Set (Fin 2 × Fin 4) := (S₀F : Set (Fin 2 × Fin 4))
    let S₁ : Set (Fin 2 × Fin 4) := (S₁F : Set (Fin 2 × Fin 4))
    have hS₀_step : (diamondNecklace 2).zeroForcingStep S₀ = S₀ := by
      dsimp only [S₀]; rw [← coe_zfStepFin]
      exact Finset.coe_inj.mpr (by dsimp only [S₀F]; decide)
    have hS₁_step : (diamondNecklace 2).zeroForcingStep S₁ = S₁ := by
      dsimp only [S₁]; rw [← coe_zfStepFin]
      exact Finset.coe_inj.mpr (by dsimp only [S₁F]; decide)
    by_cases hsub0 : B ⊆ S₀
    · have hcl : (diamondNecklace 2).zeroForcingClosure B ⊆ S₀ :=
        (zeroForcingClosure_mono hsub0).trans_eq
          (zeroForcingClosure_eq_of_zeroForcingStep_eq hS₀_step)
      have hmem : ((1, 2) : Fin 2 × Fin 4) ∈ S₀ := hcl (hB ▸ Set.mem_univ _)
      exact absurd hmem (by dsimp only [S₀, S₀F]; decide)
    · by_cases hsub1 : B ⊆ S₁
      · have hcl : (diamondNecklace 2).zeroForcingClosure B ⊆ S₁ :=
          (zeroForcingClosure_mono hsub1).trans_eq
            (zeroForcingClosure_eq_of_zeroForcingStep_eq hS₁_step)
        have hmem : ((0, 2) : Fin 2 × Fin 4) ∈ S₁ := hcl (hB ▸ Set.mem_univ _)
        exact absurd hmem (by dsimp only [S₁, S₁F]; decide)
      · obtain ⟨x₀, hx₀B, hx₀S⟩ := Set.not_subset.mp hsub0
        obtain ⟨x₁, hx₁B, hx₁S⟩ := Set.not_subset.mp hsub1
        have hdec0 : ∀ u : Fin 2 × Fin 4, ¬ (u.1 = 0 ∨ u.2 = 0 ∨ u.2 = 1) →
            u = (1, 2) ∨ u = (1, 3) := by decide
        have hdec1 : ∀ u : Fin 2 × Fin 4, ¬ (u.1 = 1 ∨ u.2 = 0 ∨ u.2 = 1) →
            u = (0, 2) ∨ u = (0, 3) := by decide
        have hx₀_val : x₀ = (1, 2) ∨ x₀ = (1, 3) :=
          hdec0 x₀ (by simpa [S₀, S₀F] using hx₀S)
        have hx₁_val : x₁ = (0, 2) ∨ x₁ = (0, 3) :=
          hdec1 x₁ (by simpa [S₁, S₁F] using hx₁S)
        have hx_ne : x₀ ≠ x₁ := by
          rcases hx₀_val with rfl | rfl <;> rcases hx₁_val with rfl | rfl <;> decide
        have h01 : ∀ p q : Fin 2 × Fin 4, (p = (1, 2) ∨ p = (1, 3)) →
            (q = (0, 2) ∨ q = (0, 3)) → ¬ (diamondNecklace 2).Adj p q := by decide
        have hcommon : ∀ p q y : Fin 2 × Fin 4, (p = (1, 2) ∨ p = (1, 3)) →
            (q = (0, 2) ∨ q = (0, 3)) →
            ¬ ((diamondNecklace 2).Adj y p ∧ (diamondNecklace 2).Adj y q) := by decide
        have hstepB : (diamondNecklace 2).zeroForcingStep B = B := by
          classical
          refine Set.Subset.antisymm (fun v hv ↦ ?_)
            ((diamondNecklace 2).subset_zeroForcingStep B)
          rcases ((diamondNecklace 2).mem_zeroForcingStep B v).mp hv with hvB |
              ⟨u, huB, hvB, huv, huniq⟩
          · exact hvB
          · exfalso
            let nbrB : Finset (Fin 2 × Fin 4) :=
              ((diamondNecklace 2).neighborFinset u).filter (· ∈ B)
            have hsub_n : (diamondNecklace 2).neighborFinset u ⊆ insert v nbrB := fun w hw ↦ by
              by_cases hwB : w ∈ B
              · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hw, hwB⟩)
              · exact Finset.mem_insert.mpr
                  (Or.inl (huniq w (((diamondNecklace 2).mem_neighborFinset u w).mp hw) hwB))
            have hdeg3 : ((diamondNecklace 2).neighborFinset u).card = 3 := by
              rw [(diamondNecklace 2).card_neighborFinset_eq_degree,
                isRegularOfDegree_diamondNecklace (by omega) u]
            have hle_ins := (Finset.card_insert_le v nbrB).trans' (Finset.card_le_card hsub_n)
            obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < nbrB.card)
            have haB : a ∈ B := (Finset.mem_filter.mp ha).2
            have hbB : b ∈ B := (Finset.mem_filter.mp hb).2
            have hua : (diamondNecklace 2).Adj u a :=
              ((diamondNecklace 2).mem_neighborFinset u a).mp (Finset.mem_filter.mp ha).1
            have hub : (diamondNecklace 2).Adj u b :=
              ((diamondNecklace 2).mem_neighborFinset u b).mp (Finset.mem_filter.mp hb).1
            have hBfin_le : B.toFinset.card ≤ 3 := by
              rw [← Set.ncard_coe_finset B.toFinset, Set.coe_toFinset]; omega
            have hsub3 : ({u, a, b} : Finset (Fin 2 × Fin 4)) ⊆ B.toFinset := by
              intro z hz
              rcases Finset.mem_insert.mp hz with rfl | hz1
              · exact Set.mem_toFinset.mpr huB
              · rcases Finset.mem_insert.mp hz1 with rfl | hz2
                · exact Set.mem_toFinset.mpr haB
                · rw [Finset.mem_singleton.mp hz2]; exact Set.mem_toFinset.mpr hbB
            have hcard3 : ({u, a, b} : Finset (Fin 2 × Fin 4)).card = 3 := by
              rw [Finset.card_insert_of_notMem, Finset.card_pair hab]
              simp [hua.ne, hub.ne]
            have hBeq : B.toFinset = {u, a, b} :=
              (Finset.eq_of_subset_of_card_le hsub3 (hcard3 ▸ hBfin_le)).symm
            have hx₀_in : x₀ ∈ ({u, a, b} : Finset (Fin 2 × Fin 4)) :=
              hBeq ▸ Set.mem_toFinset.mpr hx₀B
            have hx₁_in : x₁ ∈ ({u, a, b} : Finset (Fin 2 × Fin 4)) :=
              hBeq ▸ Set.mem_toFinset.mpr hx₁B
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx₀_in hx₁_in
            rcases hx₀_in with rfl | rfl | rfl <;> rcases hx₁_in with h1 | h1 | h1
            · exact hx_ne h1.symm
            · exact h01 _ _ hx₀_val hx₁_val (h1 ▸ hua)
            · exact h01 _ _ hx₀_val hx₁_val (h1 ▸ hub)
            · exact h01 _ _ hx₀_val hx₁_val (h1 ▸ hua.symm)
            · exact hx_ne h1.symm
            · exact hcommon _ _ u hx₀_val hx₁_val ⟨hua, h1 ▸ hub⟩
            · exact h01 _ _ hx₀_val hx₁_val (h1 ▸ hub.symm)
            · exact hcommon _ _ u hx₀_val hx₁_val ⟨hub, h1 ▸ hua⟩
            · exact hx_ne h1.symm
        have hcl := zeroForcingClosure_eq_of_zeroForcingStep_eq hstepB
        rw [isZeroForcingSet_iff, hcl] at hB
        have hcard8 : B.ncard = 8 := by
          rw [hB, Set.ncard_univ, Nat.card_eq_fintype_card]; decide
        omega

/-- The diamond-necklace $N_2$ (`diamondNecklace 2`) has independence number `3`, so
$Z(N_2) = 4 = \alpha(N_2) + 1$. -/
theorem indepNum_diamondNecklace_two : (diamondNecklace 2).indepNum = 3 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨S, hS⟩ := (diamondNecklace 2).exists_isNIndepSet_indepNum
    rw [← hS.card_eq]
    by_contra hgt
    have h4 : 4 ≤ S.card := by omega
    let S₀ : Finset (Fin 2 × Fin 4) := S.filter fun u ↦ u.1 = 0
    let S₁ : Finset (Fin 2 × Fin 4) := S.filter fun u ↦ u.1 = 1
    have hsplit : S₀.card + S₁.card = S.card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext ⟨a, b⟩; fin_cases a <;> simp [S₀, S₁]
      · exact Finset.disjoint_filter.mpr fun _ _ h0 h1 ↦ by omega
    have hunit : ∀ i : Fin 2,
        (S.filter fun u ↦ u.1 = i).card ≤ 2 ∧
          ((S.filter fun u ↦ u.1 = i).card = 2 → (i, 0) ∈ S ∧ (i, 1) ∈ S) := by
      intro i
      have h23 : ∀ k : Fin 4, k = 2 ∨ k = 3 → (i, k) ∈ S →
          (S.filter fun u ↦ u.1 = i).card ≤ 1 := fun k hk_val hk ↦ by
        have hsub : (S.filter fun u ↦ u.1 = i) ⊆ {(i, k)} := fun ⟨a, b⟩ hab ↦ by
          rcases Finset.mem_filter.mp hab with ⟨habS, rfl⟩
          by_cases hbk : b = k
          · simp [hbk]
          · exfalso; refine hS.isIndepSet habS hk (by simp [hbk]) ?_
            rcases hk_val with rfl | rfl <;> fin_cases b <;> simp_all [diamondNecklace_adj]
        exact (Finset.card_le_card hsub).trans_eq (Finset.card_singleton _)
      by_cases h2 : (i, 2) ∈ S
      · have hle1 := h23 2 (Or.inl rfl) h2
        exact ⟨by omega, fun heq ↦ by omega⟩
      · by_cases h3 : (i, 3) ∈ S
        · have hle1 := h23 3 (Or.inr rfl) h3
          exact ⟨by omega, fun heq ↦ by omega⟩
        · have hsub : (S.filter fun u ↦ u.1 = i) ⊆ {(i, 0), (i, 1)} := fun ⟨a, b⟩ hab ↦ by
            rcases Finset.mem_filter.mp hab with ⟨habS, rfl⟩
            fin_cases b
            · exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
            · exact absurd habS h2
            · exact absurd habS h3
          have hle2 : (S.filter fun u ↦ u.1 = i).card ≤ 2 :=
            (Finset.card_le_card hsub).trans Finset.card_le_two
          refine ⟨hle2, fun heq ↦ ?_⟩
          have heqF : (S.filter fun u ↦ u.1 = i) = {(i, 0), (i, 1)} :=
            Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair (by simp), heq])
          have h0 : (i, 0) ∈ S.filter fun u ↦ u.1 = i := by rw [heqF]; simp
          have h1 : (i, 1) ∈ S.filter fun u ↦ u.1 = i := by rw [heqF]; simp
          exact ⟨(Finset.mem_filter.mp h0).1, (Finset.mem_filter.mp h1).1⟩
    dsimp only [S₀, S₁] at hsplit
    obtain ⟨h0_le, h0_eq⟩ := hunit 0
    obtain ⟨h1_le, h1_eq⟩ := hunit 1
    have h0_two : (S.filter fun u ↦ u.1 = 0).card = 2 := by omega
    have h1_two : (S.filter fun u ↦ u.1 = 1).card = 2 := by omega
    have h00 : ((0, 0) : Fin 2 × Fin 4) ∈ S := (h0_eq h0_two).1
    have h11 : ((1, 1) : Fin 2 × Fin 4) ∈ S := (h1_eq h1_two).2
    exact hS.isIndepSet h00 h11 (by decide)
      (by simp [diamondNecklace_adj] : (diamondNecklace 2).Adj (0, 0) (1, 1))
  · let S : Finset (Fin 2 × Fin 4) := {(0, 0), (0, 1), (1, 2)}
    have hSind : (diamondNecklace 2).IsIndepSet (S : Set (Fin 2 × Fin 4)) := by
      intro u hu v hv huv hadj
      simp only [S, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hu hv
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
        simp [diamondNecklace_adj] at hadj
    have hcard : S.card = 3 := by dsimp only [S]; decide
    simpa [hcard] using hSind.card_le_indepNum

/-- The triangular prism $K_3 \square K_2$ has zero forcing number `3`, giving a base-case
witness on `6` vertices where $3 Z(G) = |V(G)| + 3$ and $Z(G) = \alpha(G) + 1$. -/
theorem zeroForcingNumber_boxProd_completeGraph_three_two :
    ((completeGraph (Fin 3)).boxProd (completeGraph (Fin 2))).zeroForcingNumber = 3 := by
  let G := (completeGraph (Fin 3)).boxProd (completeGraph (Fin 2))
  refine le_antisymm ?_ ?_
  · let B : Set (Fin 3 × Fin 2) := {(0, 0), (1, 0), (2, 0)}
    have hstep1 : ∀ i : Fin 3, (i, 1) ∈ G.zeroForcingStep B := fun i ↦ by
      refine (G.mem_zeroForcingStep B (i, 1)).mpr (Or.inr ⟨(i, 0), ?_⟩)
      refine ⟨by fin_cases i <;> simp [B], by simp [B], ?_, fun w hw hwB ↦ ?_⟩
      · exact Or.inr ⟨by simp, rfl⟩
      · rcases w with ⟨a, b⟩
        fin_cases b
        · exfalso; apply hwB; fin_cases a <;> simp [B]
        · rcases hw with ⟨_, h01⟩ | ⟨_, rfl⟩
          · simp at h01
          · rfl
    have hzf : G.IsZeroForcingSet B := by
      rw [isZeroForcingSet_iff]
      refine Set.eq_univ_iff_forall.mpr fun ⟨i, j⟩ ↦ ?_
      fin_cases j
      · exact G.subset_zeroForcingClosure B (by fin_cases i <;> simp [B])
      · exact G.zeroForcingStep_subset_zeroForcingClosure B (hstep1 i)
    have hBcard : B.ncard = 3 := by
      have hBeq : B = ↑({(0, 0), (1, 0), (2, 0)} : Finset (Fin 3 × Fin 2)) := by
        ext x; simp [B]
      rw [hBeq, Set.ncard_coe_finset]
      decide
    simpa [hBcard] using G.zeroForcingNumber_le_of_isZeroForcingSet hzf
  · classical
    refine three_le_zeroForcingNumber_of_forall_degree_ge (by simp) fun v ↦ ?_
    rw [degree_boxProd]
    have h1 : (completeGraph (Fin 3)).degree v.1 = 2 := by
      rw [← card_neighborFinset_eq_degree]
      have hnb : (completeGraph (Fin 3)).neighborFinset v.1 = Finset.univ.erase v.1 := by
        ext x; simp
      rw [hnb, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    have h2 : (completeGraph (Fin 2)).degree v.2 = 1 := by
      rw [← card_neighborFinset_eq_degree]
      have hnb : (completeGraph (Fin 2)).neighborFinset v.2 = Finset.univ.erase v.2 := by
        ext x; simp
      rw [hnb, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    omega

/-- The triangular prism $K_3 \square K_2$ has independence number `2`. -/
theorem indepNum_boxProd_completeGraph_three_two :
    ((completeGraph (Fin 3)).boxProd (completeGraph (Fin 2))).indepNum = 2 := by
  let G := (completeGraph (Fin 3)).boxProd (completeGraph (Fin 2))
  refine le_antisymm ?_ ?_
  · obtain ⟨S, hS⟩ := G.exists_isNIndepSet_indepNum
    rw [← hS.card_eq]
    have hinj : Set.InjOn Prod.snd (S : Set (Fin 3 × Fin 2)) := by
      intro u hu v hv heq
      by_contra hne
      have hfst : u.1 ≠ v.1 := fun hf ↦ hne (Prod.ext hf heq)
      exact hS.isIndepSet hu hv hne (Or.inl ⟨hfst, heq⟩)
    calc S.card ≤ (Finset.univ : Finset (Fin 2)).card :=
          Finset.card_le_card_of_injOn Prod.snd (fun _ _ ↦ Finset.mem_univ _) hinj
      _ = 2 := Fintype.card_fin 2
  · let S : Finset (Fin 3 × Fin 2) := {(0, 0), (1, 1)}
    have hSind : G.IsIndepSet (S : Set (Fin 3 × Fin 2)) := by
      intro u hu v hv huv hadj
      simp only [S, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
        simp [G, boxProd_adj] at huv hadj
    have hcard : S.card = 2 := by dsimp only [S]; decide
    simpa [hcard] using hSind.card_le_indepNum

/-- The complete bipartite graph $K_{3,3}$ has zero forcing number `4`, showing sharpness of the
claw-free hypothesis `G.IsClawFree` in
`zeroForcingNumber_le_add_three_div_three_of_clawFree_cubic`: $K_{3,3}$ is connected and
`3`-regular on `6` vertices and not isomorphic to $K_4$ or $N_2$, yet
$3 Z(K_{3,3}) = 12 > 6 + 3$. -/
theorem zeroForcingNumber_completeBipartiteGraph_three_three :
    (completeBipartiteGraph (Fin 3) (Fin 3)).zeroForcingNumber = 4 := by
  let G := completeBipartiteGraph (Fin 3) (Fin 3)
  refine le_antisymm ?_ ?_
  · let B : Set (Fin 3 ⊕ Fin 3) := {Sum.inl 0, Sum.inl 1, Sum.inr 0, Sum.inr 1}
    have hinr2 : Sum.inr 2 ∈ G.zeroForcingStep B := by
      refine (G.mem_zeroForcingStep B _).mpr (Or.inr ⟨Sum.inl 0, ?_⟩)
      refine ⟨by simp [B], by simp [B], by simp [G], fun w hw hwB ↦ ?_⟩
      rcases w with i | j
      · simp [G] at hw
      · fin_cases j <;> simp_all [B]
    have hinl2 : Sum.inl 2 ∈ G.zeroForcingStep B := by
      refine (G.mem_zeroForcingStep B _).mpr (Or.inr ⟨Sum.inr 0, ?_⟩)
      refine ⟨by simp [B], by simp [B], by simp [G], fun w hw hwB ↦ ?_⟩
      rcases w with i | j
      · fin_cases i <;> simp_all [B]
      · simp [G] at hw
    have hzf : G.IsZeroForcingSet B := by
      rw [isZeroForcingSet_iff]
      refine Set.eq_univ_iff_forall.mpr fun x ↦ ?_
      rcases x with i | j
      · fin_cases i
        · exact G.subset_zeroForcingClosure B (by simp [B])
        · exact G.subset_zeroForcingClosure B (by simp [B])
        · exact G.zeroForcingStep_subset_zeroForcingClosure B hinl2
      · fin_cases j
        · exact G.subset_zeroForcingClosure B (by simp [B])
        · exact G.subset_zeroForcingClosure B (by simp [B])
        · exact G.zeroForcingStep_subset_zeroForcingClosure B hinr2
    have hBcard : B.ncard = 4 := by
      have hBeq : B = ↑({Sum.inl 0, Sum.inl 1, Sum.inr 0, Sum.inr 1} :
          Finset (Fin 3 ⊕ Fin 3)) := by ext x; simp [B]
      rw [hBeq, Set.ncard_coe_finset]; decide
    simpa [hBcard] using G.zeroForcingNumber_le_of_isZeroForcingSet hzf
  · classical
    refine le_zeroForcingNumber_iff.mpr fun B hB ↦ ?_
    by_contra hlt
    have hBle : B.ncard ≤ 3 := by omega
    let L (S : Set (Fin 3 ⊕ Fin 3)) : Finset (Fin 3) :=
      Finset.univ.filter fun i ↦ Sum.inl i ∈ S
    let R (S : Set (Fin 3 ⊕ Fin 3)) : Finset (Fin 3) :=
      Finset.univ.filter fun j ↦ Sum.inr j ∈ S
    have hsplit : ∀ S : Set (Fin 3 ⊕ Fin 3), (L S).card + (R S).card = S.ncard := fun S ↦ by
      have heq : S.toFinset = (L S).map ⟨Sum.inl, Sum.inl_injective⟩ ∪
          (R S).map ⟨Sum.inr, Sum.inr_injective⟩ := by
        ext x; rcases x with i | j <;> simp [L, R]
      have hdisj : Disjoint ((L S).map ⟨Sum.inl, Sum.inl_injective⟩)
          ((R S).map ⟨Sum.inr, Sum.inr_injective⟩) :=
        Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
          obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp h1
          obtain ⟨_, _, h⟩ := Finset.mem_map.mp h2
          exact Sum.inl_ne_inr h.symm
      have hScard : S.ncard = S.toFinset.card := by
        rw [← Set.ncard_coe_finset S.toFinset, Set.coe_toFinset]
      rw [hScard, heq, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map]
    have hforce_inl : ∀ {S : Set (Fin 3 ⊕ Fin 3)} {u : Fin 3 ⊕ Fin 3} {i : Fin 3},
        G.ZeroForces S u (Sum.inl i) → 2 ≤ (L S).card := by
      intro S u i ⟨_, _, hui, huniq⟩
      rcases u with i' | j'
      · simp [G] at hui
      · have hsub : (Finset.univ.erase i : Finset (Fin 3)) ⊆ L S := fun k hk ↦
          Finset.mem_filter.mpr ⟨Finset.mem_univ k, by
            by_contra hkS
            exact (Finset.mem_erase.mp hk).1 (Sum.inl.inj (huniq (Sum.inl k) (by simp [G]) hkS))⟩
        have hle := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
          Fintype.card_fin] at hle
        exact hle
    have hforce_inr : ∀ {S : Set (Fin 3 ⊕ Fin 3)} {u : Fin 3 ⊕ Fin 3} {j : Fin 3},
        G.ZeroForces S u (Sum.inr j) → 2 ≤ (R S).card := by
      intro S u j ⟨_, _, huj, huniq⟩
      rcases u with i' | j'
      · have hsub : (Finset.univ.erase j : Finset (Fin 3)) ⊆ R S := fun k hk ↦
          Finset.mem_filter.mpr ⟨Finset.mem_univ k, by
            by_contra hkS
            exact (Finset.mem_erase.mp hk).1 (Sum.inr.inj (huniq (Sum.inr k) (by simp [G]) hkS))⟩
        have hle := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ,
          Fintype.card_fin] at hle
        exact hle
      · simp [G] at huj
    have hstep_le_one_left : ∀ {S : Set (Fin 3 ⊕ Fin 3)}, (L S).card ≤ 1 →
        L (G.zeroForcingStep S) = L S := fun hL1 ↦ by
      ext i
      simp only [L, Finset.mem_filter, Finset.mem_univ, true_and, mem_zeroForcingStep]
      exact ⟨fun h ↦ h.elim id fun ⟨_, hu⟩ ↦ by have := hforce_inl hu; omega, Or.inl⟩
    have hstep_le_one_right : ∀ {S : Set (Fin 3 ⊕ Fin 3)}, (R S).card ≤ 1 →
        R (G.zeroForcingStep S) = R S := fun hR1 ↦ by
      ext j
      simp only [R, Finset.mem_filter, Finset.mem_univ, true_and, mem_zeroForcingStep]
      exact ⟨fun h ↦ h.elim id fun ⟨_, hu⟩ ↦ by have := hforce_inr hu; omega, Or.inl⟩
    have hnot_zf_of_L1 : ∀ {S : Set (Fin 3 ⊕ Fin 3)}, (L S).card ≤ 1 →
        ¬ G.IsZeroForcingSet S := fun {S} hL1 hSzf ↦ by
      have hstep_fix : G.zeroForcingStep (G.zeroForcingStep S) = G.zeroForcingStep S := by
        let S₁ := G.zeroForcingStep S
        refine Set.Subset.antisymm (fun v hv ↦ ?_) (G.subset_zeroForcingStep S₁)
        rcases (G.mem_zeroForcingStep S₁ v).mp hv with hvS₁ | ⟨u, hzf⟩
        · exact hvS₁
        · rcases v with i | j
          · have := hforce_inl hzf; rw [hstep_le_one_left hL1] at this; omega
          · rcases u with i' | j'
            · exfalso
              have hi'S : Sum.inl i' ∈ S := by
                rcases (G.mem_zeroForcingStep S (Sum.inl i')).mp hzf.1 with h | ⟨w, hw⟩
                · exact h
                · exfalso; have := hforce_inl hw; omega
              have hle3 : (R S).card ≤ 3 :=
                (Finset.card_le_univ _).trans_eq (Fintype.card_fin 3)
              by_cases hR3 : (R S).card = 3
              · have hRuniv : R S = Finset.univ :=
                  Finset.eq_univ_of_card _ (by simpa using hR3)
                have hjR : j ∈ R S := hRuniv ▸ Finset.mem_univ j
                exact hzf.2.1 (G.subset_zeroForcingStep S (Finset.mem_filter.mp hjR).2)
              · by_cases hR2 : (R S).card = 2
                · have hjR : j ∉ R S := fun hjR ↦
                    hzf.2.1 (G.subset_zeroForcingStep S (Finset.mem_filter.mp hjR).2)
                  have hRuniv : insert j (R S) = Finset.univ := Finset.eq_univ_of_card _
                    (by rw [Finset.card_insert_of_notMem hjR, hR2, Fintype.card_fin])
                  have hj_step : Sum.inr j ∈ G.zeroForcingStep S := by
                    refine (G.mem_zeroForcingStep S _).mpr (Or.inr ⟨Sum.inl i', ?_⟩)
                    refine ⟨hi'S, fun h ↦ hjR (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩),
                      by simp [G], fun w hw hwS ↦ ?_⟩
                    rcases w with a | b
                    · simp [G] at hw
                    · have hb : b ∈ insert j (R S) := hRuniv ▸ Finset.mem_univ b
                      rcases Finset.mem_insert.mp hb with rfl | hbR
                      · rfl
                      · exact absurd (Finset.mem_filter.mp hbR).2 hwS
                  exact hzf.2.1 hj_step
                · have hR1 : (R S).card ≤ 1 := by omega
                  have hRS₁ : R S₁ = R S := hstep_le_one_right hR1
                  have h2 := hforce_inr hzf
                  rw [hRS₁] at h2; omega
            · exfalso; simp [G] at hzf
      have hcl : G.zeroForcingClosure S = G.zeroForcingStep S :=
        zeroForcingClosure_eq_of_step_two_eq hstep_fix
      rw [isZeroForcingSet_iff, hcl] at hSzf
      have hLuniv : L (G.zeroForcingStep S) = Finset.univ := by ext i; simp [L, hSzf]
      rw [hstep_le_one_left hL1] at hLuniv
      have h3 : (L S).card = 3 := by rw [hLuniv, Finset.card_univ, Fintype.card_fin]
      omega
    have hsum := hsplit B
    have hL_or_R : (L B).card ≤ 1 ∨ (R B).card ≤ 1 := by omega
    rcases hL_or_R with hL1 | hR1
    · exact hnot_zf_of_L1 hL1 hB
    · let φ : G ≃g G :=
        { toEquiv := Equiv.sumComm (Fin 3) (Fin 3)
          map_rel_iff' := fun {a b} ↦ by
            rcases a with i | j <;> rcases b with i' | j' <;> simp [G] }
      have hLφ : L (φ '' B) = R B := by
        ext i
        simp only [L, R, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_image]
        refine ⟨fun ⟨x, hxB, hxe⟩ ↦ ?_, fun hxB ↦ ⟨Sum.inr i, hxB, rfl⟩⟩
        rcases x with i' | j'
        · simp [φ] at hxe
        · have hji : (Sum.inl j' : Fin 3 ⊕ Fin 3) = Sum.inl i := by simpa [φ] using hxe
          exact Sum.inl.inj hji ▸ hxB
      have hBφ : G.IsZeroForcingSet (φ '' B) := by
        rw [isZeroForcingSet_iff, ← φ.image_zeroForcingClosure, (G.isZeroForcingSet_iff B).mp hB,
          Set.image_univ_of_surjective φ.surjective]
      exact hnot_zf_of_L1 (hLφ ▸ hR1) hBφ

end Witnesses

/-! ### 3. Main Zero Forcing Bounds -/

section MainBounds

/-- **Davila–Henning Theorem** (R. Davila and M. A. Henning, *Zero forcing in claw-free cubic
graphs*, *Bull. Malays. Math. Sci. Soc.* **43** (2020), 673–688, Theorem 1(b)): every finite
connected claw-free cubic graph `G` not isomorphic to $K_4$ or the diamond-necklace $N_2$
satisfies $3 Z(G) \le |V(G)| + 3$. -/
theorem zeroForcingNumber_le_add_three_div_three_of_clawFree_cubic {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) (hcf : G.IsClawFree)
    (hreg : G.IsRegularOfDegree 3) (hneK4 : IsEmpty (G ≃g completeGraph (Fin 4)))
    (hneN2 : IsEmpty (G ≃g diamondNecklace 2)) :
    3 * G.zeroForcingNumber ≤ Fintype.card V + 3 := by
  classical
  by_cases hT : ∃ T : G.triangleEdgeSubgraph.ConnectedComponent, G.IsTriangleUnit T.supp
  · have hZ := zeroForcingNumber_le_card_units_add_one_of_exists_triangleUnit
      hconn hcf hreg hneK4 hT
    have hcard := card_eq_three_mul_triangleUnits_add_four_mul_diamondUnits
      hconn hcf hreg hneK4
    have hsum := card_units_eq_add_triangle_diamond hconn hcf hreg hneK4
    omega
  · push Not at hT
    have hD : ∀ C : G.triangleEdgeSubgraph.ConnectedComponent, G.IsDiamondUnit C.supp := fun C ↦
      (connectedComponent_triangleEdgeSubgraph_isTriangleUnit_or_isDiamondUnit
        hconn hcf hreg hneK4 C).resolve_left (hT C)
    obtain ⟨hk2, ⟨e⟩⟩ := exists_iso_diamondNecklace_of_forall_isDiamondUnit hconn hcf hreg hD
    have hk3 : 3 ≤ Fintype.card G.triangleEdgeSubgraph.ConnectedComponent := by
      by_contra hlt
      have hk2' : Fintype.card G.triangleEdgeSubgraph.ConnectedComponent = 2 := by omega
      exact hneN2.false (hk2' ▸ e)
    rw [e.zeroForcingNumber_eq, Fintype.card_congr e.toEquiv]
    exact three_mul_zeroForcingNumber_diamondNecklace_le hk3

/-- **He–Li–Song–Ji Theorem** (M. He, H. Li, N. Song, and S. Ji, *The zero forcing number of
claw-free cubic graphs*, *Discrete Appl. Math.* **359** (2024), 321–330, Theorem 1.3): every
finite connected claw-free cubic graph `G` of order at least `14` satisfies
$Z(G) \le \alpha(G)$. -/
theorem zeroForcingNumber_le_indepNum_of_clawFree_cubic {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) (hcf : G.IsClawFree)
    (hreg : G.IsRegularOfDegree 3) (hcard : 14 ≤ Fintype.card V) :
    G.zeroForcingNumber ≤ G.indepNum := by
  classical
  have hneK4 : IsEmpty (G ≃g completeGraph (Fin 4)) := ⟨fun e ↦ by
    have h := Fintype.card_congr e.toEquiv
    rw [Fintype.card_fin] at h
    omega⟩
  by_cases hT : ∃ T : G.triangleEdgeSubgraph.ConnectedComponent, G.IsTriangleUnit T.supp
  · by_cases hD : ∃ D : G.triangleEdgeSubgraph.ConnectedComponent, G.IsDiamondUnit D.supp
    · have hZ := zeroForcingNumber_le_card_units_add_one_of_exists_triangleUnit
        hconn hcf hreg hneK4 hT
      have hcol := card_le_three_mul_indepNum_of_exists_isDiamondUnit hconn hcf hreg hneK4 hD
      have hcard_eq := card_eq_three_mul_triangleUnits_add_four_mul_diamondUnits
        hconn hcf hreg hneK4
      have hsum := card_units_eq_add_triangle_diamond hconn hcf hreg hneK4
      have hd_pos : 1 ≤ (Finset.univ.filter fun C : G.triangleEdgeSubgraph.ConnectedComponent ↦
          G.IsDiamondUnit C.supp).card := by
        obtain ⟨D, hDD⟩ := hD
        exact Finset.card_pos.mpr ⟨D, Finset.mem_filter.mpr ⟨Finset.mem_univ D, hDD⟩⟩
      omega
    · push Not at hD
      have hallT : ∀ C : G.triangleEdgeSubgraph.ConnectedComponent, G.IsTriangleUnit C.supp :=
        fun C ↦ (connectedComponent_triangleEdgeSubgraph_isTriangleUnit_or_isDiamondUnit
          hconn hcf hreg hneK4 C).resolve_right (hD C)
      have hcard_eq := card_eq_three_mul_triangleUnits_add_four_mul_diamondUnits
        hconn hcf hreg hneK4
      have hd0 : (Finset.univ.filter fun C : G.triangleEdgeSubgraph.ConnectedComponent ↦
          G.IsDiamondUnit C.supp).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro C _
        exact hD C
      have hsum := card_units_eq_add_triangle_diamond hconn hcf hreg hneK4
      have ht4 : 4 ≤ Fintype.card G.triangleEdgeSubgraph.ConnectedComponent := by omega
      exact (zeroForcingNumber_le_card_units_of_forall_isTriangleUnit
        hconn hcf hreg hneK4 hallT ht4).trans
        (card_units_le_indepNum_of_forall_isTriangleUnit hconn hcf hreg hneK4 hallT)
  · push Not at hT
    have hallD : ∀ C : G.triangleEdgeSubgraph.ConnectedComponent, G.IsDiamondUnit C.supp :=
      fun C ↦ (connectedComponent_triangleEdgeSubgraph_isTriangleUnit_or_isDiamondUnit
        hconn hcf hreg hneK4 C).resolve_left (hT C)
    obtain ⟨_, ⟨e⟩⟩ := exists_iso_diamondNecklace_of_forall_isDiamondUnit hconn hcf hreg hallD
    rw [e.zeroForcingNumber_eq, iso_indepNum_eq e]
    have hcard' := Fintype.card_congr e.toEquiv
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hcard'
    exact zeroForcingNumber_le_indepNum_diamondNecklace (by omega)

/-- Every finite connected claw-free cubic graph `G` not isomorphic to $K_4$ satisfies
$Z(G) \le \alpha(G) + 1$. -/
theorem zeroForcingNumber_le_indepNum_add_one_of_clawFree_cubic {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) (hcf : G.IsClawFree)
    (hreg : G.IsRegularOfDegree 3) (hneK4 : IsEmpty (G ≃g completeGraph (Fin 4))) :
    G.zeroForcingNumber ≤ G.indepNum + 1 := by
  classical
  by_cases hT : ∃ T : G.triangleEdgeSubgraph.ConnectedComponent, G.IsTriangleUnit T.supp
  · have hZ := zeroForcingNumber_le_card_units_add_one_of_exists_triangleUnit
      hconn hcf hreg hneK4 hT
    by_cases hD : ∃ D : G.triangleEdgeSubgraph.ConnectedComponent, G.IsDiamondUnit D.supp
    · have hcol := card_le_three_mul_indepNum_of_exists_isDiamondUnit hconn hcf hreg hneK4 hD
      have hcard_eq := card_eq_three_mul_triangleUnits_add_four_mul_diamondUnits
        hconn hcf hreg hneK4
      have hsum := card_units_eq_add_triangle_diamond hconn hcf hreg hneK4
      have hd_pos : 1 ≤ (Finset.univ.filter fun C : G.triangleEdgeSubgraph.ConnectedComponent ↦
          G.IsDiamondUnit C.supp).card := by
        obtain ⟨D, hDD⟩ := hD
        exact Finset.card_pos.mpr ⟨D, Finset.mem_filter.mpr ⟨Finset.mem_univ D, hDD⟩⟩
      omega
    · push Not at hD
      have hallT : ∀ C : G.triangleEdgeSubgraph.ConnectedComponent, G.IsTriangleUnit C.supp :=
        fun C ↦ (connectedComponent_triangleEdgeSubgraph_isTriangleUnit_or_isDiamondUnit
          hconn hcf hreg hneK4 C).resolve_right (hD C)
      have hα := card_units_le_indepNum_of_forall_isTriangleUnit hconn hcf hreg hneK4 hallT
      omega
  · push Not at hT
    have hallD : ∀ C : G.triangleEdgeSubgraph.ConnectedComponent, G.IsDiamondUnit C.supp :=
      fun C ↦ (connectedComponent_triangleEdgeSubgraph_isTriangleUnit_or_isDiamondUnit
        hconn hcf hreg hneK4 C).resolve_left (hT C)
    obtain ⟨hk2, ⟨e⟩⟩ := exists_iso_diamondNecklace_of_forall_isDiamondUnit hconn hcf hreg hallD
    rw [e.zeroForcingNumber_eq, iso_indepNum_eq e]
    have hZ := zeroForcingNumber_diamondNecklace_le hk2
    have hα := le_indepNum_diamondNecklace hk2
    omega

end MainBounds

end SimpleGraph
