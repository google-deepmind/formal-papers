module

public import PaperLib.Combinatorics.FrameworkGlobalRigidity.ThreeConnReduction
public import PaperLib.Combinatorics.FrameworkGlobalRigidity.StressRankPropagation
public import PaperLib.Combinatorics.FrameworkGlobalRigidity.PlanarConnelly
public import PaperLib.Combinatorics.FrameworkGlobalRigidity.HendricksonRedundant

/-!
# Jackson–Jordán Inductive Stress-Rank Construction and Planar Characterization

This module assembles the final pure-proof under standard Lean axioms of **Jackson–Jordán Theorem
6.2**
(Jackson–Jordán 2005, *J. Combin. Theory Ser. B* 94(1), 1–29):

1. `EuclideanGeometry.exists_stressMatrix_rank_of_threeConn_isMConnected`: by strong induction on
   `|V|^3 + |E(G)|` using Jackson–Jordán Theorem 6.1
   (`SimpleGraph.exists_edge_delete_or_oneReduce_threeConn_isMConnected`) and Henneberg
   1-extension stress-matrix rank propagation (`exists_stressMatrix_rank_hennebergOneExt`), every
   $3$-vertex-connected $M$-connected graph on `|V| ≥ 4` vertices admits a maximal-rank (`|V| - 3`)
   equilibrium stress at every generic planar configuration `p`.
2. `EuclideanGeometry.jacksonJordan_isGloballyRigid_iff_proof`: combines Connelly's planar
   sufficiency theorem (`isGloballyRigid_of_stressMatrix_rank_planar`) with Hendrickson's
   necessity theorems (`IsGloballyRigid.isVertexConnected` and
   `isRedundantlyRigidGraph_of_isGloballyRigid_planar`).
-/

@[expose] public section

namespace EuclideanGeometry

section JacksonJordanInductive

universe u

private lemma edgeFinset_card_le_sq {V : Type u} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] : G.edgeFinset.card ≤ Fintype.card V * Fintype.card V := by
  have h1 := G.card_edgeFinset_le_card_choose_two
  rw [Nat.choose_two_right] at h1
  have h2 : Fintype.card V * (Fintype.card V - 1) ≤ Fintype.card V * Fintype.card V :=
    Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  omega

private lemma measure_lt_of_card_lt {V W : Type u} [Fintype V] [Fintype W]
    {H : SimpleGraph W} [DecidableRel H.Adj] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hlt : Fintype.card W < Fintype.card V) :
    Fintype.card W ^ 3 + H.edgeFinset.card < Fintype.card V ^ 3 + G.edgeFinset.card := by
  have hsq : H.edgeFinset.card ≤ Fintype.card W * Fintype.card W := edgeFinset_card_le_sq
  have h1 : Fintype.card W + 1 ≤ Fintype.card V := hlt
  have hpow : (Fintype.card W + 1) ^ 3 ≤ Fintype.card V ^ 3 := Nat.pow_le_pow_left h1 3
  have hexp : (Fintype.card W + 1) ^ 3 =
      Fintype.card W ^ 3 + 3 * (Fintype.card W * Fintype.card W) + 3 * Fintype.card W + 1 := by
    ring
  omega

private lemma measure_deleteEdge_lt {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {e : Sym2 V} (he : e ∈ G.edgeSet) :
    Fintype.card V ^ 3 + (G.deleteEdges {e}).edgeFinset.card <
      Fintype.card V ^ 3 + G.edgeFinset.card := by
  have hlt : (G.deleteEdges {e}).edgeFinset.card < G.edgeFinset.card := by
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun f hf ↦ ?_, fun heq ↦ ?_⟩
    · rw [SimpleGraph.mem_edgeFinset] at hf ⊢
      exact SimpleGraph.edgeSet_mono (G.deleteEdges_le _) hf
    · have hmem : e ∈ (G.deleteEdges {e}).edgeFinset := heq ▸ SimpleGraph.mem_edgeFinset.mpr he
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_deleteEdges] at hmem
      exact hmem.2 (Set.mem_singleton _)
  omega

private def oneReduce_hennebergOneExt_iso {V : Type u} [DecidableEq V] {G : SimpleGraph V}
    {w x y z : V} (hwx : G.Adj w x) (hwy : G.Adj w y) (hwz : G.Adj w z) (hnxy : ¬ G.Adj x y)
    (hnbr : ∀ u : V, G.Adj w u → u = x ∨ u = y ∨ u = z) :
    ((G.oneReduce w x y).hennebergOneExt ⟨x, hwx.ne'⟩ ⟨y, hwy.ne'⟩ ⟨z, hwz.ne'⟩) ≃g G where
  toFun o := match o with
    | none => w
    | some u => u.val
  invFun u := if h : u = w then none else some ⟨u, h⟩
  left_inv o := by
    cases o with
    | none => simp
    | some u => simp [u.property]
  right_inv u := by
    by_cases h : u = w <;> simp [h]
  map_rel_iff' {a b} := by
    cases a with
    | none =>
      cases b with
      | none => simp
      | some v =>
        simp only [SimpleGraph.hennebergOneExt_adj_none_some]
        constructor
        · intro h
          rcases hnbr v.val h with h1 | h1 | h1
          · exact Or.inl (Subtype.ext h1)
          · exact Or.inr (Or.inl (Subtype.ext h1))
          · exact Or.inr (Or.inr (Subtype.ext h1))
        · rintro (rfl | rfl | rfl) <;> assumption
    | some u =>
      cases b with
      | none =>
        simp only [SimpleGraph.hennebergOneExt_adj_some_none]
        constructor
        · intro h
          rcases hnbr u.val h.symm with h1 | h1 | h1
          · exact Or.inl (Subtype.ext h1)
          · exact Or.inr (Or.inl (Subtype.ext h1))
          · exact Or.inr (Or.inr (Subtype.ext h1))
        · rintro (rfl | rfl | rfl)
          · exact hwx.symm
          · exact hwy.symm
          · exact hwz.symm
      | some v =>
        simp only [SimpleGraph.hennebergOneExt_adj_some_some, SimpleGraph.oneReduce_adj]
        constructor
        · intro huv
          refine ⟨Or.inl huv, fun h ↦ ?_⟩
          rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hnxy huv
          · exact hnxy huv.symm
        · rintro ⟨h1 | ⟨_, h2⟩, hne⟩
          · exact h1
          · exfalso
            exact hne (by
              rcases Sym2.eq_iff.mp h2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
              · exact Sym2.eq_iff.mpr (Or.inl ⟨Subtype.ext h3, Subtype.ext h4⟩)
              · exact Sym2.eq_iff.mpr (Or.inr ⟨Subtype.ext h3, Subtype.ext h4⟩))

private lemma exists_stressMatrix_rank_of_threeConn_isMConnected_aux (m : ℕ) :
    ∀ {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
      {p : V → EuclideanSpace ℝ (Fin 2)},
      Fintype.card V ^ 3 + G.edgeFinset.card = m →
      4 ≤ Fintype.card V → G.IsVertexConnected 3 → G.IsMConnected → IsGenericConfig p →
      ∃ ω : V → V → ℝ, IsEquilibriumStress G p ω ∧
        (stressMatrix ω).rank = Fintype.card V - 3 := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro V _ _ G _ p hm h4 h3 hM hp
    classical
    by_cases h5 : 5 ≤ Fintype.card V
    · rcases G.exists_edge_delete_or_oneReduce_threeConn_isMConnected h5 h3 hM with
        ⟨e, he, h3', hM'⟩ | ⟨w, x, y, ⟨hdeg, hwx, hwy, hxy, hnxy, hredM⟩, hred3⟩
      · have hω' := ih _ (hm ▸ measure_deleteEdge_lt he) rfl h4 h3' hM' hp
        exact exists_stressMatrix_rank_of_le (G.deleteEdges_le {e}) hω'
      · -- 1-reduction step: find the 3rd neighbor `z` of `w` and propagate stress rank via
        -- Henneberg 1-extension.
        rw [SimpleGraph.natCard_neighborSet_eq_degree] at hdeg
        have hsub_xy : ({x, y} : Finset V) ⊆ G.neighborFinset w := by
          intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
          rw [G.mem_neighborFinset]; rcases ht with rfl | rfl <;> assumption
        have hsdiff_card : (G.neighborFinset w \ {x, y}).card = 1 := by
          rw [Finset.card_sdiff_of_subset hsub_xy, G.card_neighborFinset_eq_degree,
            Finset.card_pair hxy, hdeg]
        obtain ⟨z, hz⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset w \ {x, y}).card)
        obtain ⟨hzN, hznxy⟩ := Finset.mem_sdiff.mp hz
        have hwz : G.Adj w z := (G.mem_neighborFinset w z).mp hzN
        have hzx : z ≠ x := fun h ↦ hznxy (by simp [h])
        have hzy : z ≠ y := fun h ↦ hznxy (by simp [h])
        have hnbr_eq : G.neighborFinset w = {x, y, z} := by
          symm
          apply Finset.eq_of_subset_of_card_le
          · intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
            rw [G.mem_neighborFinset]; rcases ht with rfl | rfl | rfl <;> assumption
          · rw [Finset.card_insert_of_notMem, Finset.card_pair hzy.symm,
              G.card_neighborFinset_eq_degree, hdeg]
            simp [hxy, hzx.symm]
        have hnbr : ∀ u : V, G.Adj w u → u = x ∨ u = y ∨ u = z := fun u hu ↦ by
          have hmem : u ∈ ({x, y, z} : Finset V) := hnbr_eq ▸ (G.mem_neighborFinset w u).mpr hu
          simpa only [Finset.mem_insert, Finset.mem_singleton] using hmem
        let V' := {u : V // u ≠ w}
        let H : SimpleGraph V' := G.oneReduce w x y
        have hcardV' : ∀ [Fintype {u : V // u ≠ w}],
            Fintype.card {u : V // u ≠ w} = Fintype.card V - 1 := fun {_} ↦ by
          have h1 : Fintype.card {u : V // u ≠ w} = (Finset.univ.erase w).card :=
            Fintype.card_of_subtype (Finset.univ.erase w) (fun u ↦ by simp)
          rw [h1, Finset.card_erase_of_mem (Finset.mem_univ w), Finset.card_univ]
        have hpV' : IsGenericConfig (p ∘ (Subtype.val : V' → V)) :=
          hp.comp_injective Subtype.val_injective
        have hωH := ih _ (hm ▸ measure_lt_of_card_lt (by rw [hcardV']; omega))
          rfl (by rw [hcardV']; omega) hred3 hredM hpV'
        have hrigH : IsInfinitesimallyRigid H (p ∘ (Subtype.val : V' → V)) := by
          rw [H.isInfinitesimallyRigid_iff_rigidityRank_of_isGenericConfig
            (by rw [hcardV']; omega) hpV']
          have hch : (2 + 1).choose 2 = 3 := by decide
          have hrk : H.rigidityRank 2 = 2 * Fintype.card V' - 3 := hredM.rigidityRank_eq
          dsimp only [V'] at hrk ⊢
          rw [hch, hrk, hcardV']
          omega
        let x' : V' := ⟨x, hwx.ne'⟩
        let y' : V' := ⟨y, hwy.ne'⟩
        let z' : V' := ⟨z, hwz.ne'⟩
        have hxyH : H.Adj x' y' := (G.oneReduce_adj w x y x' y').mpr (Or.inr ⟨hxy, rfl⟩)
        have hxz' : x' ≠ z' := fun h ↦ hzx (congrArg Subtype.val h).symm
        have hyz' : y' ≠ z' := fun h ↦ hzy (congrArg Subtype.val h).symm
        have hnbH : ¬ H.IsRigidityBridge 2 s(x', y') :=
          (SimpleGraph.isRedundantlyRigidGraph_iff_not_isRigidityBridge.mp
            hredM.isRedundantlyRigidGraph).2.2 s(x', y') (H.mem_edgeSet.mpr hxyH)
        let σ := oneReduce_hennebergOneExt_iso hwx hwy hwz hnxy hnbr
        have hpσ : IsGenericConfig (p ∘ σ) := (isGenericConfig_comp_iso_iff σ p).mpr hp
        obtain ⟨ω', hω'_eq, hω'_rk⟩ := exists_stressMatrix_rank_hennebergOneExt
          (by rw [hcardV']; omega) hpV' hrigH hxyH hxz' hyz' hnbH hωH hpσ
        refine ⟨fun i j ↦ ω' (σ.symm i) (σ.symm j), ?_, ?_⟩
        · have h1 := (isEquilibriumStress_comp_iso_iff σ.symm (p ∘ σ) ω').mpr hω'_eq
          have hcomp : (p ∘ σ) ∘ σ.symm = p := funext fun u ↦ congrArg p (σ.apply_symm_apply u)
          rwa [hcomp] at h1
        · rw [rank_stressMatrix_comp_iso σ.symm ω', hω'_rk, Fintype.card_congr σ.toEquiv]
    · -- Base case `|V| = 4`: any non-bridge edge gives a nonzero equilibrium stress of rank `1`.
      have hV4 : Fintype.card V = 4 := by omega
      obtain ⟨a⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
      obtain ⟨b, hab⟩ := hM.2 a
      have hnb : ¬ G.IsRigidityBridge 2 s(a, b) :=
        (SimpleGraph.isRedundantlyRigidGraph_iff_not_isRigidityBridge.mp
          hM.isRedundantlyRigidGraph).2.2 s(a, b) (G.mem_edgeSet.mpr hab)
      obtain ⟨ω, hω, hωab⟩ := exists_isEquilibriumStress_ne_zero_of_not_isRigidityBridge hp hab hnb
      have hpos : 0 < (stressMatrix ω).rank := by
        by_contra h0
        have hr0 : LinearMap.range (stressMatrix ω).mulVecLin = ⊥ :=
          Submodule.finrank_eq_zero.mp
            ((Matrix.finrank_range_mulVecLin _).trans (Nat.eq_zero_of_not_pos h0))
        have hmem : (stressMatrix ω).mulVecLin (Pi.single b 1) ∈ (⊥ : Submodule ℝ (V → ℝ)) :=
          hr0 ▸ LinearMap.mem_range_self _ _
        have hval := congr_fun ((Submodule.mem_bot ℝ).mp hmem) a
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec_single, op_smul_eq_smul, one_smul,
          Matrix.col_apply, Pi.zero_apply, stressMatrix_apply_of_ne ω hab.ne] at hval
        exact hωab (neg_eq_zero.mp hval)
      have hle := rank_stressMatrix_le_card_sub_succ (hp.affineSpan_eq_top (by omega)) hω
      exact ⟨ω, hω, by omega⟩

/-- Every $3$-vertex-connected, $M$-connected graph on `|V| ≥ 4` vertices admits a maximal-rank
(`|V| - 3`) equilibrium stress at every generic planar configuration `p`. -/
theorem exists_stressMatrix_rank_of_threeConn_isMConnected {V : Type u} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} {p : V → EuclideanSpace ℝ (Fin 2)}
    (hV : 4 ≤ Fintype.card V) (h3 : G.IsVertexConnected 3) (hM : G.IsMConnected)
    (hp : IsGenericConfig p) :
    ∃ ω : V → V → ℝ, IsEquilibriumStress G p ω ∧
      (stressMatrix ω).rank = Fintype.card V - 3 := by
  classical
  exact exists_stressMatrix_rank_of_threeConn_isMConnected_aux
    (Fintype.card V ^ 3 + G.edgeFinset.card) rfl hV h3 hM hp

/-- Pure-proof under standard Lean axioms of **Jackson–Jordán Theorem 6.2**: for `|V| ≥ 4` and a
generic planar
configuration `p : V → ℝ²`, `(G, p)` is globally rigid in `ℝ²` if and only if `G` is
$3$-vertex-connected and redundantly $2$-rigid. -/
theorem jacksonJordan_isGloballyRigid_iff_proof {V : Type u} [Fintype V]
    {G : SimpleGraph V} {p : V → EuclideanSpace ℝ (Fin 2)}
    (hV : 4 ≤ Fintype.card V) (hp : IsGenericConfig p) :
    IsGloballyRigid G p ↔ G.IsVertexConnected 3 ∧ G.IsRedundantlyRigidGraph 2 := by
  classical
  constructor
  · intro hglob
    exact ⟨hglob.isVertexConnected (by decide) (by omega) hp.inGeneralPosition,
      isRedundantlyRigidGraph_of_isGloballyRigid_planar hV hp hglob⟩
  · rintro ⟨h3, hred⟩
    have hM : G.IsMConnected :=
      SimpleGraph.isMConnected_of_isVertexConnected_three_of_isRedundantlyRigidGraph h3 hred
    obtain ⟨ω, hω, hrank⟩ := exists_stressMatrix_rank_of_threeConn_isMConnected hV h3 hM hp
    have hrig : IsInfinitesimallyRigid G p := by
      rw [G.isInfinitesimallyRigid_iff_rigidityRank_of_isGenericConfig (by omega) hp]
      have hch : (2 + 1).choose 2 = 3 := by decide
      have hrk := hM.rigidityRank_eq
      omega
    exact isGloballyRigid_of_stressMatrix_rank_planar hV hp hrig hω hrank

end JacksonJordanInductive

end EuclideanGeometry
