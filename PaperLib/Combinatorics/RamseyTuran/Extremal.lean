module

public import PaperLib.Combinatorics.RamseyTuran.Defs
public import PaperLib.Combinatorics.RamseyTuran.QuadraticBound

import PaperLib.Combinatorics.RamseyTuran.Symmetrization

/-!
# Extremal Structure of Triangle-Free Graphs and Andrásfai's Pentagon Theorem

Extremal structure of `(K_3, s)`-Ramsey–Turán graphs via generalised Zykov symmetrisation,
existence of two disjoint maximum independent `s`-sets in every extremal graph when `n ≥ 2s`,
double-symmetrised extremal representatives with opposite complete bipartite cores of width
`3s - n`, the pentagon core edge-count inequality via Mantel's bound on the `2(n - 2s)`-vertex
residual graph, and Andrásfai's 1962 theorem determining `ramseyTuranNumber 3 n s` on
`[(2 / 5) * n, (1 / 2) * n]` and `ramseyTuranDensity 3 α` on `[2 / 5, 1 / 2]`.

## Main declarations

- **Two disjoint independent `s`-sets in extremal graphs**:
  - `SimpleGraph.IsRamseyTuranExtremal.exists_disjoint_isIndepSet_card_eq`: for `2 * s ≤ card V`,
    every `G` satisfying `G.IsRamseyTuranExtremal 3 s` contains disjoint independent finsets
    `A, B` of cardinality `s`.
  - `SimpleGraph.IsRamseyTuranExtremal.indepNum_eq`: for `2 * s ≤ card V`, every extremal graph
    satisfies `G.indepNum = s`.
- **Symmetrised extremal representatives with complete bipartite cores**:
  - `SimpleGraph.exists_isRamseyTuranExtremal_three_of_lt_three_mul`: an extremal graph exists
    whenever `Fintype.card V < 3 * s` or `Fintype.card V = 0`.
  - `SimpleGraph.not_exists_isRamseyTuranExtremal_three_fin_three_one`: no extremal graph exists
    for `(n, s) = (3, 1)`.
  - `SimpleGraph.exists_isRamseyTuranExtremal_three_symmetrized` and
    `SimpleGraph.exists_isRamseyTuranExtremal_three_symmetrized_of_lt_three_mul`: double
    symmetrisation produces an extremal graph with disjoint independent `s`-sets `A, B` and cores
    `A' ⊆ B`, `B' ⊆ A` of size `3 * s - Fintype.card V` completely joined to `A` and `B`.
- **Pentagon core edge-count bound**:
  - `SimpleGraph.isIndepSet_of_disjoint_of_neighborFinset_subset`,
  - `SimpleGraph.card_edgeFinset_eq_sum_degree_add_induce`,
  - `SimpleGraph.card_edgeFinset_le_andrasfaiQuad_two`,
  - `SimpleGraph.card_edgeFinset_le_pentagon_of_neighborFinset_eq`.
- **Andrásfai's 1962 Pentagon Ramsey–Turán Theorem and witnesses**:
  - `SimpleGraph.ramseyTuranNumber_three_eq_andrasfaiQuad_two`,
  - `SimpleGraph.ramseyTuranNumber_three_eq_of_mem_pentagon`,
  - `SimpleGraph.ramseyTuranNumber_three_eq_andrasfaiExtremalBound_of_two_fifths_le`,
  - `SimpleGraph.ramseyTuranDensity_three_eq_of_mem_pentagon`,
  - `SimpleGraph.ramseyTuranDensity_three_eq_andrasfaiDensity_of_two_fifths_le`,
  - `SimpleGraph.ramseyTuranNumber_three_seven_three` (`ex_3(7, 3) = 10`).

## References

* Tomasz Łuczak, Joanna Polcyn, Christian Reiher, *On the Ramsey-Turán density of triangles*,
  arXiv:2001.11474 (2020) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Finset
open scoped BigOperators Topology

namespace SimpleGraph

/-! ### 1. Two Disjoint Independent `s`-Sets in Extremal Graphs -/

section TwoDisjointIndep

private lemma isIndepSet_neighborFinset_of_cliqueFree_three {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hcf : G.CliqueFree 3) (v : V) :
    G.IsIndepSet ((G.neighborFinset v : Finset V) : Set V) := by
  classical
  intro x hx y hy _ hadj
  rw [Finset.mem_coe, mem_neighborFinset] at hx hy
  exact hcf {v, x, y} (is3Clique_triple_iff.mpr ⟨hx, hy, hadj⟩)

private lemma disjoint_neighborFinset_of_adj_of_cliqueFree_three {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hcf : G.CliqueFree 3) {u v : V}
    (huv : G.Adj u v) : Disjoint (G.neighborFinset u) (G.neighborFinset v) := by
  classical
  rw [Finset.disjoint_left]
  intro w hwu hwv
  rw [mem_neighborFinset] at hwu hwv
  exact hcf {u, v, w} (is3Clique_triple_iff.mpr ⟨huv, hwu, hwv⟩)

private lemma symm_single_exists_disjoint_indep {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {s : ℕ}
    (hcf : G.CliqueFree 3) (hind_le : G.indepNum ≤ s)
    (hedges : #G.edgeFinset = ramseyTuranNumber 3 (Fintype.card V) s)
    {X : Finset V} (hX : G.IsIndepSet (X : Set V)) (hX_card : #X = G.indepNum)
    {c : V} (hcX : c ∉ X) (hdeg : G.degree c < G.indepNum) :
    ∃ Z : Finset V, Disjoint X Z ∧ G.IsIndepSet (Z : Set V) ∧ #Z = G.indepNum := by
  classical
  have hedges' : #G.edgeFinset = ramseyTuranNumber 3 (Fintype.card V) s := by convert hedges
  have hXc_disj : Disjoint X ({c} : Finset V) := Finset.disjoint_singleton_right.mpr hcX
  have hXc_coe : Disjoint (X : Set V) (({c} : Finset V) : Set V) :=
    Finset.disjoint_coe.mpr hXc_disj
  let G' : SimpleGraph V := G.genZykovSymm (X : Set V) (({c} : Finset V) : Set V)
  have hcf' : G'.CliqueFree 3 := hcf.genZykovSymm_three hXc_coe hX
  have hdeg_le : ∀ b ∈ ({c} : Finset V), G.degree b ≤ #X := fun b hb ↦ by
    rw [Finset.mem_singleton.mp hb, hX_card]; exact hdeg.le
  have hstrict : ∃ b ∈ ({c} : Finset V), G.degree b < #X :=
    ⟨c, Finset.mem_singleton_self c, hX_card ▸ hdeg⟩
  have hlt_edges : #G.edgeFinset < #G'.edgeFinset :=
    card_edgeFinset_lt_genZykovSymm hXc_disj hdeg_le (Or.inl hstrict)
  have hind_gt : s < G'.indepNum := by
    by_contra! hle
    have hle_rt : #G'.edgeFinset ≤ ramseyTuranNumber 3 (Fintype.card V) s :=
      card_edgeFinset_le_ramseyTuranNumber hcf' hle
    omega
  obtain ⟨I₀, hI₀, hI₀_card⟩ := G'.exists_isNIndepSet_indepNum
  have hα1 : G.indepNum + 1 ≤ #I₀ := by omega
  obtain ⟨I, hI_sub, hI_card⟩ := Finset.exists_subset_card_eq hα1
  have hI : G'.IsIndepSet (I : Set V) := hI₀.mono (Finset.coe_subset.mpr hI_sub)
  have hcI : c ∈ I := by
    by_contra hcI
    have hdisj_Ic : Disjoint (I : Set V) (({c} : Finset V) : Set V) := by
      rw [Finset.coe_singleton, Set.disjoint_singleton_right, Finset.mem_coe]; exact hcI
    have hI_G : G.IsIndepSet (I : Set V) := hI.of_genZykovSymm_of_disjoint_right hdisj_Ic
    have hle_α : #I ≤ G.indepNum := hI_G.card_le_indepNum
    omega
  let Z : Finset V := I.erase c
  have hZ_card : #Z = G.indepNum := by rw [Finset.card_erase_of_mem hcI, hI_card]; omega
  have hZ_G' : G'.IsIndepSet (Z : Set V) :=
    hI.mono (Finset.coe_subset.mpr (Finset.erase_subset c I))
  have hZ_disj_c : Disjoint (Z : Set V) (({c} : Finset V) : Set V) := by
    rw [Finset.coe_singleton, Set.disjoint_singleton_right, Finset.mem_coe]
    exact Finset.notMem_erase c I
  have hZ_G : G.IsIndepSet (Z : Set V) := hZ_G'.of_genZykovSymm_of_disjoint_right hZ_disj_c
  have hXZ : Disjoint X Z := by
    rw [Finset.disjoint_left]
    intro x hxX hxZ
    have hxc : x ≠ c := (Finset.mem_erase.mp hxZ).1
    have hxI : x ∈ I := (Finset.mem_erase.mp hxZ).2
    have hadj : G'.Adj x c :=
      (genZykovSymm_adj_of_disjoint hXc_coe).mpr
        (Or.inr (Or.inl ⟨hxX, Finset.mem_singleton_self c⟩))
    exact hI hxI hcI hxc hadj
  exact ⟨Z, hXZ, hZ_G, hZ_card⟩

/-- Whenever `2 * s ≤ Fintype.card V`, every extremal graph `G` in `ℰ_3(n, s)`
(`G.IsRamseyTuranExtremal 3 s`) contains two disjoint independent sets `A, B` of size `s`. -/
theorem IsRamseyTuranExtremal.exists_disjoint_isIndepSet_card_eq {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {s : ℕ} (hs : 2 * s ≤ Fintype.card V)
    (hG : G.IsRamseyTuranExtremal 3 s) :
    ∃ A B : Finset V, Disjoint A B ∧ G.IsIndepSet (A : Set V) ∧ G.IsIndepSet (B : Set V) ∧
      #A = s ∧ #B = s := by
  obtain ⟨hcf, hind_le, hedges₀⟩ := isRamseyTuranExtremal_iff.mp hG
  classical
  have hedges : #G.edgeFinset = ramseyTuranNumber 3 (Fintype.card V) s := by convert hedges₀
  rcases eq_or_ne s 0 with rfl | hs_ne
  · exact ⟨∅, ∅, Finset.disjoint_empty_left ∅, by simp, by simp, rfl, rfl⟩
  set α : ℕ := G.indepNum
  obtain ⟨X₀, hX₀, hX₀_card⟩ := G.exists_isNIndepSet_indepNum
  let K : Set ℕ := {k : ℕ | ∃ X Y : Finset V,
    Disjoint X Y ∧ G.IsIndepSet (X : Set V) ∧ G.IsIndepSet (Y : Set V) ∧ #X = α ∧ #Y = k}
  have hK_ne : K.Nonempty :=
    ⟨0, X₀, ∅, Finset.disjoint_empty_right X₀, hX₀, by simp, hX₀_card, rfl⟩
  have hK_bdd : BddAbove K := ⟨α, by rintro _ ⟨_, Y, -, -, hY, -, rfl⟩; exact hY.card_le_indepNum⟩
  obtain ⟨X, Y, hXY, hX, hY, hX_card, hY_card⟩ := Nat.sSup_mem hK_ne hK_bdd
  have hY_max : ∀ X' Y' : Finset V, Disjoint X' Y' → G.IsIndepSet (X' : Set V) →
      G.IsIndepSet (Y' : Set V) → #X' = α → #Y' ≤ #Y := fun X' Y' hd hX' hY' hcX' ↦ by
    rw [hY_card]; exact le_csSup hK_bdd ⟨X', Y', hd, hX', hY', hcX', rfl⟩
  have hY_le_α : #Y ≤ α := hY.card_le_indepNum
  have hY_eq_α : #Y = α := by
    by_contra hne
    have hY_lt : #Y < α := lt_of_le_of_ne hY_le_α hne
    have hXc_gt : #Y < #(Xᶜ : Finset V) := by
      rw [Finset.card_compl, hX_card]; omega
    have hnot_ind : ¬ G.IsIndepSet ((Xᶜ : Finset V) : Set V) := fun hXc ↦
      (hY_max X Xᶜ disjoint_compl_right hX hXc hX_card).not_gt hXc_gt
    rw [isIndepSet_iff, Set.Pairwise] at hnot_ind
    push Not at hnot_ind
    obtain ⟨a, ha, b, hb, _, hab⟩ := hnot_ind
    rw [Finset.mem_coe, Finset.mem_compl] at ha hb
    have hdeg_a_le : G.degree a ≤ α := hcf.degree_le_indepNum a
    have hdeg_b_le : G.degree b ≤ α := hcf.degree_le_indepNum b
    have hdeg_lt : G.degree a < α ∨ G.degree b < α := by
      by_contra! hboth
      have hda : #(G.neighborFinset a) = α := by
        rw [card_neighborFinset_eq_degree]; exact le_antisymm hdeg_a_le hboth.1
      have hdb : #(G.neighborFinset b) = α := by
        rw [card_neighborFinset_eq_degree]; exact le_antisymm hdeg_b_le hboth.2
      have hle := hY_max (G.neighborFinset a) (G.neighborFinset b)
        (disjoint_neighborFinset_of_adj_of_cliqueFree_three hcf hab)
        (isIndepSet_neighborFinset_of_cliqueFree_three hcf a)
        (isIndepSet_neighborFinset_of_cliqueFree_three hcf b) hda
      omega
    rcases hdeg_lt with hda | hdb
    · obtain ⟨Z, hXZ, hZ, hZ_card⟩ :=
        symm_single_exists_disjoint_indep hcf hind_le hedges hX hX_card ha hda
      have hle := hY_max X Z hXZ hX hZ hX_card
      omega
    · obtain ⟨Z, hXZ, hZ, hZ_card⟩ :=
        symm_single_exists_disjoint_indep hcf hind_le hedges hX hX_card hb hdb
      have hle := hY_max X Z hXZ hX hZ hX_card
      omega
  have hα_eq_s : α = s := by
    by_contra hne
    have hα_lt : α < s := lt_of_le_of_ne hind_le hne
    have hcard_compl : 1 < #((X ∪ Y)ᶜ : Finset V) := by
      rw [Finset.card_compl, Finset.card_union_of_disjoint hXY, hX_card, hY_eq_α]; omega
    obtain ⟨a, ha, b, hb, hab_ne⟩ := Finset.one_lt_card.mp hcard_compl
    rw [Finset.mem_compl, Finset.mem_union] at ha hb
    push Not at ha hb
    obtain ⟨haX, haY⟩ := ha
    obtain ⟨hbX, hbY⟩ := hb
    let G₀ : SimpleGraph V :=
      G.genZykovSymm ((∅ : Finset V) : Set V) (({b} : Finset V) : Set V)
    have hG₀_eq : G₀ = G.isolateSet (({b} : Finset V) : Set V) := by
      dsimp [G₀]; rw [Finset.coe_empty, G.genZykovSymm_empty_left]
    have hG₀_le : G₀ ≤ G := hG₀_eq ▸ G.isolateSet_le _
    have hcf₀ : G₀.CliqueFree 3 := fun t ht ↦ hcf t ⟨ht.isClique.mono hG₀_le, ht.card_eq⟩
    have hYb_ind : G₀.IsIndepSet ((insert b Y : Finset V) : Set V) := by
      intro u hu v hv huv hadj
      rw [hG₀_eq, isolateSet_adj, Finset.coe_singleton, Set.mem_singleton_iff] at hadj
      rw [Finset.mem_coe, Finset.mem_insert] at hu hv
      rcases hu with rfl | huY
      · exact hadj.1 rfl
      · rcases hv with rfl | hvY
        · exact hadj.2.1 rfl
        · exact hY huY hvY huv hadj.2.2
    have hdisj_Yb_a : Disjoint (insert b Y) ({a} : Finset V) := by
      rw [Finset.disjoint_singleton_right, Finset.mem_insert]
      exact not_or.mpr ⟨hab_ne, haY⟩
    let G₁ : SimpleGraph V :=
      G₀.genZykovSymm ((insert b Y : Finset V) : Set V) (({a} : Finset V) : Set V)
    have hcf₁ : G₁.CliqueFree 3 :=
      hcf₀.genZykovSymm_three (Finset.disjoint_coe.mpr hdisj_Yb_a) hYb_ind
    have hXa_ind : G₁.IsIndepSet ((insert a X : Finset V) : Set V) := by
      intro u hu v hv huv hadj
      rw [genZykovSymm_adj_of_disjoint (Finset.disjoint_coe.mpr hdisj_Yb_a)] at hadj
      rw [Finset.mem_coe, Finset.mem_insert] at hu hv
      rcases hadj with ⟨hu_na, hv_na, hadj₀⟩ | ⟨hu_Yb, hv_a⟩ | ⟨hu_a, hv_Yb⟩
      · rcases hu with rfl | huX
        · exact hu_na (Finset.mem_singleton_self u)
        · rcases hv with rfl | hvX
          · exact hv_na (Finset.mem_singleton_self v)
          · exact hX huX hvX huv (hG₀_le hadj₀)
      · rw [Finset.mem_coe, Finset.mem_singleton] at hv_a
        rw [Finset.mem_coe, Finset.mem_insert] at hu_Yb
        rcases hu with rfl | huX
        · exact huv hv_a.symm
        · rcases hu_Yb with rfl | huY
          · exact hbX huX
          · exact Finset.disjoint_left.mp hXY huX huY
      · rw [Finset.mem_coe, Finset.mem_singleton] at hu_a
        rw [Finset.mem_coe, Finset.mem_insert] at hv_Yb
        rcases hv with rfl | hvX
        · exact huv hu_a
        · rcases hv_Yb with rfl | hvY
          · exact hbX hvX
          · exact Finset.disjoint_left.mp hXY hvX hvY
    have hdisj_Xa_b : Disjoint (insert a X) ({b} : Finset V) := by
      rw [Finset.disjoint_singleton_right, Finset.mem_insert]
      exact not_or.mpr ⟨hab_ne.symm, hbX⟩
    let G' : SimpleGraph V :=
      G₁.genZykovSymm ((insert a X : Finset V) : Set V) (({b} : Finset V) : Set V)
    have hcf' : G'.CliqueFree 3 :=
      hcf₁.genZykovSymm_three (Finset.disjoint_coe.mpr hdisj_Xa_b) hXa_ind
    have hind_singleton : ∀ (H : SimpleGraph V) [DecidableRel H.Adj] (x : V),
        #(H.induce (({x} : Finset V) : Set V)).edgeFinset = 0 := fun H _ x ↦ by
      rw [Finset.card_eq_zero, edgeFinset_eq_empty]
      ext ⟨u, hu⟩ ⟨v, hv⟩
      rw [Finset.mem_coe, Finset.mem_singleton] at hu hv
      subst hu; subst hv; simp
    have hid₀ := card_edgeFinset_genZykovSymm_add_sum_degree
      (G := G) (Finset.disjoint_empty_left ({b} : Finset V))
    simp only [Finset.sum_singleton, Finset.card_singleton, Finset.card_empty,
      mul_zero, add_zero, hind_singleton] at hid₀
    have hid₁ := card_edgeFinset_genZykovSymm_add_sum_degree (G := G₀) hdisj_Yb_a
    simp only [Finset.sum_singleton, Finset.card_singleton, one_mul, hind_singleton,
      add_zero, Finset.card_insert_of_notMem hbY, hY_eq_α] at hid₁
    have hid₂ := card_edgeFinset_genZykovSymm_add_sum_degree (G := G₁) hdisj_Xa_b
    simp only [Finset.sum_singleton, Finset.card_singleton, one_mul, hind_singleton,
      add_zero, Finset.card_insert_of_notMem haX, hX_card] at hid₂
    have hdeg_b_G : G.degree b ≤ α := hcf.degree_le_indepNum b
    have hdeg_a_G₀ : G₀.degree a ≤ α :=
      (degree_le_of_le hG₀_le).trans (hcf.degree_le_indepNum a)
    have hdeg_b_G₁ : G₁.degree b = 1 := by
      rw [← G₁.card_neighborFinset_eq_degree b]
      have hnb : G₁.neighborFinset b = {a} := by
        ext v
        rw [mem_neighborFinset, Finset.mem_singleton,
          genZykovSymm_adj_of_disjoint (Finset.disjoint_coe.mpr hdisj_Yb_a), hG₀_eq, isolateSet_adj]
        simp only [Finset.mem_coe, Finset.mem_singleton, Finset.mem_insert]
        refine ⟨?_, fun rfl ↦ Or.inr (Or.inl ⟨Or.inl trivial, rfl⟩)⟩
        rintro (⟨_, _, hb_b, _, _⟩ | ⟨_, rfl⟩ | ⟨hb_a, _⟩)
        · exact (hb_b trivial).elim
        · rfl
        · exact (hab_ne hb_a.symm).elim
      rw [hnb, Finset.card_singleton]
    have hlt_edges : #G.edgeFinset < #G'.edgeFinset := by
      change #G₀.edgeFinset + G.degree b = #G.edgeFinset at hid₀
      change #G₁.edgeFinset + G₀.degree a = #G₀.edgeFinset + (α + 1) at hid₁
      change #G'.edgeFinset + G₁.degree b = #G₁.edgeFinset + (α + 1) at hid₂
      omega
    have hind'_le : G'.indepNum ≤ s := by
      obtain ⟨I, hI, hI_card⟩ := G'.exists_isNIndepSet_indepNum
      rw [← hI_card]
      have hab_adj' : G'.Adj a b :=
        (genZykovSymm_adj_of_disjoint (Finset.disjoint_coe.mpr hdisj_Xa_b)).mpr
          (Or.inr (Or.inl ⟨Finset.mem_insert_self a X, Finset.mem_singleton_self b⟩))
      let J : Finset V := (I.erase a).erase b
      have hJ_disj_b : Disjoint (J : Set V) (({b} : Finset V) : Set V) := by
        rw [Finset.coe_singleton, Set.disjoint_singleton_right, Finset.mem_coe]
        exact Finset.notMem_erase b _
      have hJ_disj_a : Disjoint (J : Set V) (({a} : Finset V) : Set V) := by
        rw [Finset.coe_singleton, Set.disjoint_singleton_right, Finset.mem_coe]
        intro haJ
        exact Finset.notMem_erase a I (Finset.mem_of_mem_erase haJ)
      have hJ_sub_I : J ⊆ I := (Finset.erase_subset b _).trans (Finset.erase_subset a I)
      have hJ_G' : G'.IsIndepSet (J : Set V) := hI.mono (Finset.coe_subset.mpr hJ_sub_I)
      have hJ_G₁ : G₁.IsIndepSet (J : Set V) :=
        hJ_G'.of_genZykovSymm_of_disjoint_right hJ_disj_b
      have hJ_G₀ : G₀.IsIndepSet (J : Set V) :=
        hJ_G₁.of_genZykovSymm_of_disjoint_right hJ_disj_a
      have hJ_G : G.IsIndepSet (J : Set V) :=
        hJ_G₀.of_genZykovSymm_of_disjoint_right hJ_disj_b
      have hJ_le : #J ≤ α := hJ_G.card_le_indepNum
      have hnot_both : ¬ (a ∈ I ∧ b ∈ I) := fun ⟨haI, hbI⟩ ↦ hI haI hbI hab_ne hab_adj'
      by_cases haI : a ∈ I
      · have hbI : b ∉ I := fun hbI ↦ hnot_both ⟨haI, hbI⟩
        have hbI' : b ∉ I.erase a := fun h ↦ hbI (Finset.mem_of_mem_erase h)
        have hJ_card : #J = #I - 1 := by
          dsimp [J]; rw [Finset.erase_eq_of_notMem hbI', Finset.card_erase_of_mem haI]
        omega
      · by_cases hbI : b ∈ I
        · have hbI' : b ∈ I.erase a := Finset.mem_erase.mpr ⟨hab_ne.symm, hbI⟩
          have hJ_card : #J = #I - 1 := by
            dsimp [J]; rw [Finset.card_erase_of_mem hbI', Finset.erase_eq_of_notMem haI]
          omega
        · have hbI' : b ∉ I.erase a := fun h ↦ hbI (Finset.mem_of_mem_erase h)
          have hJ_card : #J = #I := by
            dsimp [J]; rw [Finset.erase_eq_of_notMem hbI', Finset.erase_eq_of_notMem haI]
          omega
    have hle_rt : #G'.edgeFinset ≤ ramseyTuranNumber 3 (Fintype.card V) s :=
      card_edgeFinset_le_ramseyTuranNumber hcf' hind'_le
    omega
  exact ⟨X, Y, hXY, hX, hY, hX_card.trans hα_eq_s, hY_eq_α.trans hα_eq_s⟩

/-- Whenever `2 * s ≤ Fintype.card V`, every extremal graph `G` in `ℰ_3(n, s)` attains
`G.indepNum = s`. -/
theorem IsRamseyTuranExtremal.indepNum_eq {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {s : ℕ} (hs : 2 * s ≤ Fintype.card V)
    (hG : G.IsRamseyTuranExtremal 3 s) :
    G.indepNum = s := by
  obtain ⟨_, hind_le, _⟩ := isRamseyTuranExtremal_iff.mp hG
  obtain ⟨A, _, -, hA, -, hA_card, -⟩ := hG.exists_disjoint_isIndepSet_card_eq hs
  exact le_antisymm hind_le (hA_card ▸ hA.card_le_indepNum)

end TwoDisjointIndep

/-! ### 2. Symmetrised Extremal Representatives with Complete Bipartite Cores -/

section SymmetrizedExtremal

/-- Nonemptiness of the Ramsey–Turán extremal family `ℰ_3(n, s)` whenever `Fintype.card V < 3 * s`
or `Fintype.card V = 0`. -/
theorem exists_isRamseyTuranExtremal_three_of_lt_three_mul {V : Type*} [Fintype V] {s : ℕ}
    (h : Fintype.card V < 3 * s ∨ Fintype.card V = 0) :
    ∃ G : SimpleGraph V, ∃ _ : DecidableRel G.Adj, G.IsRamseyTuranExtremal 3 s :=
  exists_isRamseyTuranExtremal_iff_exists.mpr
    (exists_cliqueFree_three_indepNum_le_of_lt_three_mul h)

/-- Emptiness of the Ramsey–Turán extremal family `ℰ_3(3, 1)` at the boundary `s = n / 3`
(`R(3, 2) = 3`). -/
theorem not_exists_isRamseyTuranExtremal_three_fin_three_one :
    ¬ ∃ G : SimpleGraph (Fin 3), ∃ _ : DecidableRel G.Adj, G.IsRamseyTuranExtremal 3 1 := by
  rw [exists_isRamseyTuranExtremal_iff_exists]
  exact not_exists_cliqueFree_three_indepNum_le_one_fin_three

private lemma symmetrize_extremal_one_side {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {s : ℕ}
    (h3s : Fintype.card V ≤ 3 * s) (h2s : 2 * s ≤ Fintype.card V)
    (hH : H.IsRamseyTuranExtremal 3 s)
    {A B : Finset V} (hAB : Disjoint A B)
    (hA : H.IsIndepSet (A : Set V)) (hB : H.IsIndepSet (B : Set V))
    (hcardA : #A = s) (hcardB : #B = s) :
    ∃ A' : Finset V, A' ⊆ B ∧ #A' = 3 * s - Fintype.card V ∧
      let H' := H.genZykovSymm (A : Set V) (A' : Set V)
      H'.IsRamseyTuranExtremal 3 s ∧
        H'.IsIndepSet (A : Set V) ∧
        H'.IsIndepSet (B : Set V) ∧
        ∀ a' ∈ A', ∀ a ∈ A, H'.Adj a' a := by
  obtain ⟨hH_cf, _, hH_edges⟩ := isRamseyTuranExtremal_iff.mp hH
  have hH_ind : H.indepNum = s := hH.indepNum_eq h2s
  let X_set : Set V := (((A ∪ B : Finset V) : Set V)ᶜ)
  have hdisj_XB : Disjoint X_set (B : Set V) := by
    rw [Set.disjoint_left]
    intro x hxX hxB
    exact hxX (Finset.mem_coe.mpr (Finset.mem_union_right A hxB))
  obtain ⟨M, hM⟩ := exists_isMaxBipartiteMatchingBetween H hdisj_XB
  have hMB := hM.isBipartiteMatchingBetween
  have hX_ncard : X_set.ncard = Fintype.card V - 2 * s := by
    have hcoe : X_set = (((A ∪ B)ᶜ : Finset V) : Set V) := by simp [X_set]
    rw [hcoe, Set.ncard_coe_finset, Finset.card_compl, Finset.card_union_of_disjoint hAB,
      hcardA, hcardB]
    omega
  have hM_le : (M.verts ∩ (B : Set V)).ncard ≤ Fintype.card V - 2 * s := by
    rw [hMB.ncard_verts_inter_right]
    exact hMB.ncard_edgeSet_le_left.trans_eq hX_ncard
  classical
  let B_unm : Finset V := B.filter fun b ↦ b ∉ M.verts
  let B_mat : Finset V := B.filter fun b ↦ b ∈ M.verts
  have hB_part : #B_mat + #B_unm = s := by
    simpa [B_mat, B_unm, hcardB] using Finset.card_filter_add_card_filter_not (s := B) (· ∈ M.verts)
  have hB_mat_card : #B_mat = (M.verts ∩ (B : Set V)).ncard := by
    rw [← Set.ncard_coe_finset B_mat]
    congr 1; ext b; simp [B_mat, and_comm]
  have hB_unm_ge : 3 * s - Fintype.card V ≤ #B_unm := by omega
  obtain ⟨A', hA'_sub, hA'_card⟩ := Finset.exists_subset_card_eq hB_unm_ge
  have hA'B : A' ⊆ B := hA'_sub.trans (Finset.filter_subset _ B)
  have hA'_sdiff : (A' : Set V) ⊆ (B : Set V) \ M.verts := fun b hb ↦ by
    have hb' := Finset.mem_filter.mp (hA'_sub hb)
    exact ⟨hb'.1, hb'.2⟩
  have hAA' : Disjoint A A' := hAB.mono_right hA'B
  have hAA'_coe : Disjoint (A : Set V) (A' : Set V) := Finset.disjoint_coe.mpr hAA'
  refine ⟨A', hA'B, hA'_card, ?_⟩
  dsimp only
  set H' : SimpleGraph V := H.genZykovSymm (A : Set V) (A' : Set V)
  have hH'_cf : H'.CliqueFree 3 := hH_cf.genZykovSymm_three hAA'_coe hA
  have hH'_ind : H'.indepNum = s := by
    rw [indepNum_genZykovSymm_eq hAB hA hB (hcardA.trans hH_ind.symm) (hcardB.trans hH_ind.symm)
      hM hA'_sdiff, hH_ind]
  have hdeg_A' : ∀ b ∈ A', H.degree b ≤ #A := fun b _ ↦ by
    rw [hcardA, ← hH_ind]; exact hH_cf.degree_le_indepNum b
  have hle_edges : #H.edgeFinset ≤ #H'.edgeFinset := by
    convert card_edgeFinset_le_genZykovSymm hAA' hdeg_A'
  have hge_edges : #H'.edgeFinset ≤ ramseyTuranNumber 3 (Fintype.card V) s :=
    card_edgeFinset_le_ramseyTuranNumber hH'_cf hH'_ind.le
  have hH_edges' : #H.edgeFinset = ramseyTuranNumber 3 (Fintype.card V) s := by convert hH_edges
  have hH'_ext : H'.IsRamseyTuranExtremal 3 s :=
    isRamseyTuranExtremal_iff.mpr ⟨hH'_cf, hH'_ind.le, by omega⟩
  have hH'_A : H'.IsIndepSet (A : Set V) := hA.genZykovSymm_left hAA'_coe
  have hH'_B : H'.IsIndepSet (B : Set V) := by
    intro u huB v hvB huv hadj
    rw [genZykovSymm_adj_of_disjoint hAA'_coe] at hadj
    rcases hadj with ⟨_, _, hadjH⟩ | ⟨huA, _⟩ | ⟨_, hvA⟩
    · exact hB huB hvB huv hadjH
    · exact Finset.disjoint_left.mp hAB huA huB
    · exact Finset.disjoint_left.mp hAB hvA hvB
  have hH'_core : ∀ a' ∈ A', ∀ a ∈ A, H'.Adj a' a := fun a' ha' a ha ↦
    (genZykovSymm_adj_of_disjoint hAA'_coe).mpr (Or.inr (Or.inr ⟨ha', ha⟩))
  exact ⟨hH'_ext, hH'_A, hH'_B, hH'_core⟩

/-- Double-symmetrised extremal representative on `[(1 / 3) * n, (1 / 2) * n]`: whenever a
triangle-free graph on `V` with `indepNum ≤ s` exists, there exists an extremal graph
`G ∈ ℰ_3(n, s)` containing disjoint independent `s`-sets `A, B` and subsets `A' ⊆ B`, `B' ⊆ A` of
size `3 * s - Fintype.card V` such that `K(A', A) ∪ K(B', B) ⊆ E(G)`. -/
theorem exists_isRamseyTuranExtremal_three_symmetrized {V : Type*} [Fintype V] {s : ℕ}
    (h3s : Fintype.card V ≤ 3 * s) (h2s : 2 * s ≤ Fintype.card V)
    (hne : ∃ G₀ : SimpleGraph V, G₀.CliqueFree 3 ∧ G₀.indepNum ≤ s) :
    ∃ (G : SimpleGraph V) (_ : DecidableRel G.Adj) (A B A' B' : Finset V),
      G.IsRamseyTuranExtremal 3 s ∧
      Disjoint A B ∧
      G.IsIndepSet (A : Set V) ∧
      G.IsIndepSet (B : Set V) ∧
      #A = s ∧ #B = s ∧
      A' ⊆ B ∧ B' ⊆ A ∧
      #A' = 3 * s - Fintype.card V ∧
      #B' = 3 * s - Fintype.card V ∧
      (∀ a' ∈ A', ∀ a ∈ A, G.Adj a' a) ∧
      (∀ b' ∈ B', ∀ b ∈ B, G.Adj b' b) := by
  classical
  obtain ⟨G₀, _, hG₀⟩ := exists_isRamseyTuranExtremal_iff_exists.mpr hne
  obtain ⟨A, B, hAB, hA₀, hB₀, hcardA, hcardB⟩ := hG₀.exists_disjoint_isIndepSet_card_eq h2s
  obtain ⟨A', hA'B, hA'_card, hG₁, hA₁, hB₁, hcore₁⟩ :=
    symmetrize_extremal_one_side h3s h2s hG₀ hAB hA₀ hB₀ hcardA hcardB
  set G₁ : SimpleGraph V := G₀.genZykovSymm (A : Set V) (A' : Set V)
  obtain ⟨B', hB'A, hB'_card, hG₂, hB₂, hA₂, hcore₂⟩ :=
    symmetrize_extremal_one_side h3s h2s hG₁ hAB.symm hB₁ hA₁ hcardB hcardA
  set G : SimpleGraph V := G₁.genZykovSymm (B : Set V) (B' : Set V)
  have hBB'_coe : Disjoint (B : Set V) (B' : Set V) :=
    Finset.disjoint_coe.mpr (hAB.symm.mono_right hB'A)
  have hcore₁_G : ∀ a' ∈ A', ∀ a ∈ A, G.Adj a' a := fun a' ha' a ha ↦ by
    rw [genZykovSymm_adj_of_disjoint hBB'_coe]
    by_cases haB' : a ∈ B'
    · exact Or.inr (Or.inl ⟨hA'B ha', haB'⟩)
    · have ha'B' : a' ∉ B' := fun h ↦ Finset.disjoint_left.mp hAB (hB'A h) (hA'B ha')
      exact Or.inl ⟨ha'B', haB', hcore₁ a' ha' a ha⟩
  exact ⟨G, inferInstance, A, B, A', B', hG₂, hAB, hA₂, hB₂, hcardA, hcardB, hA'B, hB'A,
    hA'_card, hB'_card, hcore₁_G, hcore₂⟩

/-- Unconditional double-symmetrised extremal representative whenever `2 * s ≤ Fintype.card V` and
either `Fintype.card V < 3 * s` or `Fintype.card V = 0`. -/
theorem exists_isRamseyTuranExtremal_three_symmetrized_of_lt_three_mul
    {V : Type*} [Fintype V] {s : ℕ}
    (h3s : Fintype.card V ≤ 3 * s) (h2s : 2 * s ≤ Fintype.card V)
    (hlt : Fintype.card V < 3 * s ∨ Fintype.card V = 0) :
    ∃ (G : SimpleGraph V) (_ : DecidableRel G.Adj) (A B A' B' : Finset V),
      G.IsRamseyTuranExtremal 3 s ∧
      Disjoint A B ∧
      G.IsIndepSet (A : Set V) ∧
      G.IsIndepSet (B : Set V) ∧
      #A = s ∧ #B = s ∧
      A' ⊆ B ∧ B' ⊆ A ∧
      #A' = 3 * s - Fintype.card V ∧
      #B' = 3 * s - Fintype.card V ∧
      (∀ a' ∈ A', ∀ a ∈ A, G.Adj a' a) ∧
      (∀ b' ∈ B', ∀ b ∈ B, G.Adj b' b) :=
  exists_isRamseyTuranExtremal_three_symmetrized h3s h2s
    (exists_cliqueFree_three_indepNum_le_of_lt_three_mul hlt)

end SymmetrizedExtremal

/-! ### 3. Pentagon Core Edge-Count Bound -/

section PentagonEdgeBound

/-- If `A` and `A'` are disjoint and every `a' ∈ A'` has `G.neighborFinset a' ⊆ A`, then `A'` is an
independent set in `G`. -/
theorem isIndepSet_of_disjoint_of_neighborFinset_subset {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {A A' : Finset V} (hAA' : Disjoint A A')
    (hN : ∀ a' ∈ A', G.neighborFinset a' ⊆ A) :
    G.IsIndepSet (A' : Set V) := by
  intro u hu v hv _ hadj
  exact Finset.disjoint_left.mp hAA' (hN u hu ((G.mem_neighborFinset u v).mpr hadj)) hv

/-- Exact edge-count decomposition when `A` is independent in `G` and every `a' ∈ A'` has
`G.neighborFinset a' ⊆ A`: `#G.edgeFinset` equals `∑ a ∈ A, G.degree a` plus the number of edges
induced on `(A ∪ A')ᶜ`. -/
theorem card_edgeFinset_eq_sum_degree_add_induce {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {A A' : Finset V}
    (hA_ind : G.IsIndepSet (A : Set V)) (hN : ∀ a' ∈ A', G.neighborFinset a' ⊆ A) :
    #G.edgeFinset =
      (∑ a ∈ A, G.degree a) + #(G.induce (((A ∪ A')ᶜ : Finset V) : Set V)).edgeFinset := by
  let R : Finset V := (A ∪ A')ᶜ
  let E_A : Finset (Sym2 V) := (A.sigma fun a ↦ G.neighborFinset a).image fun p ↦ s(p.1, p.2)
  let embR : Sym2 ↥(R : Set V) ↪ Sym2 V :=
    ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩
  let E_R : Finset (Sym2 V) := (G.induce (R : Set V)).edgeFinset.map embR
  have hmem_EA : ∀ u v : V, s(u, v) ∈ E_A ↔ G.Adj u v ∧ (u ∈ A ∨ v ∈ A) := fun u v ↦ by
    simp only [E_A, Finset.mem_image, Finset.mem_sigma, mem_neighborFinset, Sigma.exists,
      Sym2.eq_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨a, w, ⟨ha, haw⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      exacts [⟨haw, Or.inl ha⟩, ⟨haw.symm, Or.inr ha⟩]
    · rintro ⟨huv, huA | hvA⟩
      exacts [⟨u, v, ⟨huA, huv⟩, Or.inl ⟨rfl, rfl⟩⟩, ⟨v, u, ⟨hvA, huv.symm⟩, Or.inr ⟨rfl, rfl⟩⟩]
  have hmem_ER : ∀ u v : V, s(u, v) ∈ E_R ↔ u ∈ R ∧ v ∈ R ∧ G.Adj u v := fun u v ↦ by
    simp only [E_R, embR, Finset.mem_map, Function.Embedding.coeFn_mk, mem_edgeFinset]
    refine ⟨?_, fun ⟨huR, hvR, huv⟩ ↦ ⟨s(⟨u, huR⟩, ⟨v, hvR⟩), huv, rfl⟩⟩
    rintro ⟨e, he, heq⟩
    induction e using Sym2.ind with | _ x y =>
      rw [Sym2.map_mk] at heq
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [⟨x.property, y.property, he⟩, ⟨y.property, x.property, he.symm⟩]
  have hpart : G.edgeFinset = E_A ∪ E_R := by
    ext e
    induction e using Sym2.ind with | _ u v =>
      rw [Finset.mem_union, mem_edgeFinset, mem_edgeSet, hmem_EA, hmem_ER]
      refine ⟨fun huv ↦ ?_, fun h ↦ h.elim And.left fun h' ↦ h'.2.2⟩
      by_cases hA_uv : u ∈ A ∨ v ∈ A
      · exact Or.inl ⟨huv, hA_uv⟩
      · push Not at hA_uv
        have huA' : u ∉ A' := fun hu ↦ hA_uv.2 (hN u hu ((G.mem_neighborFinset u v).mpr huv))
        have hvA' : v ∉ A' := fun hv ↦ hA_uv.1 (hN v hv ((G.mem_neighborFinset v u).mpr huv.symm))
        have huR : u ∈ R := by simp [R, hA_uv.1, huA']
        have hvR : v ∈ R := by simp [R, hA_uv.2, hvA']
        exact Or.inr ⟨huR, hvR, huv⟩
  have hdisj : Disjoint E_A E_R := by
    rw [Finset.disjoint_left]
    intro e heA heR
    induction e using Sym2.ind with | _ u v =>
      rw [hmem_EA] at heA
      rw [hmem_ER] at heR
      rcases heA.2 with huA | hvA
      · exact (Finset.mem_compl.mp heR.1) (Finset.mem_union_left A' huA)
      · exact (Finset.mem_compl.mp heR.2.1) (Finset.mem_union_left A' hvA)
  have hcard_EA : #E_A = ∑ a ∈ A, G.degree a := by
    dsimp [E_A]
    rw [Finset.card_image_of_injOn, Finset.card_sigma]
    · refine Finset.sum_congr rfl fun a _ ↦ G.card_neighborFinset_eq_degree a
    · rintro ⟨a₁, w₁⟩ h₁ ⟨a₂, w₂⟩ h₂ heq
      rw [Finset.mem_coe, Finset.mem_sigma, mem_neighborFinset] at h₁ h₂
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact (hA_ind h₁.1 h₂.1 h₁.2.ne h₁.2).elim
  rw [hpart, Finset.card_union_of_disjoint hdisj, hcard_EA, Finset.card_map]

/-- Pentagon core edge-count bound: if `Fintype.card V ≤ 3 * s`, `2 * s ≤ Fintype.card V`, `G` is
triangle-free, `A` and `A'` are disjoint finsets with `#A = s`, `3 * s - Fintype.card V ≤ #A'`,
`∀ a ∈ A, G.degree a ≤ s`, and `∀ a' ∈ A', G.neighborFinset a' ⊆ A`, then
`(#G.edgeFinset : ℤ) ≤ andrasfaiQuad 2 (Fintype.card V) s`. -/
theorem card_edgeFinset_le_andrasfaiQuad_two {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {s : ℕ} {A A' : Finset V}
    (h3s : Fintype.card V ≤ 3 * s) (h2s : 2 * s ≤ Fintype.card V)
    (hcf : G.CliqueFree 3) (hAA' : Disjoint A A')
    (hA_card : #A = s) (hA'_card : 3 * s - Fintype.card V ≤ #A')
    (hdeg : ∀ a ∈ A, G.degree a ≤ s) (hN : ∀ a' ∈ A', G.neighborFinset a' ⊆ A) :
    (#G.edgeFinset : ℤ) ≤ andrasfaiQuad 2 (Fintype.card V) s := by
  classical
  set n : ℕ := Fintype.card V
  obtain ⟨A'', hA''_sub, hA''_card⟩ := Finset.exists_subset_card_eq hA'_card
  have hAA'' : Disjoint A A'' := hAA'.mono_right hA''_sub
  let R : Finset V := (A ∪ A'')ᶜ
  have hR_card : #R = 2 * (n - 2 * s) := by
    dsimp [R, n]
    rw [Finset.card_compl, Finset.card_union_of_disjoint hAA'', hA_card, hA''_card]
    omega
  let E_A : Finset (Sym2 V) := A.biUnion fun a ↦ (G.neighborFinset a).image fun w ↦ s(a, w)
  let embR : Sym2 ↥(R : Set V) ↪ Sym2 V :=
    ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩
  let E_R : Finset (Sym2 V) := (G.induce (R : Set V)).edgeFinset.map embR
  have hsub_edges : G.edgeFinset ⊆ E_A ∪ E_R := by
    intro e he
    induction e using Sym2.ind with | _ u v =>
      have huv : G.Adj u v := mem_edgeFinset.mp he
      rw [Finset.mem_union]
      by_cases huA : u ∈ A
      · left
        exact Finset.mem_biUnion.mpr ⟨u, huA,
          Finset.mem_image.mpr ⟨v, (G.mem_neighborFinset u v).mpr huv, rfl⟩⟩
      · by_cases hvA : v ∈ A
        · left
          exact Finset.mem_biUnion.mpr ⟨v, hvA,
            Finset.mem_image.mpr ⟨u, (G.mem_neighborFinset v u).mpr huv.symm, Sym2.eq_swap⟩⟩
        · right
          have huA'' : u ∉ A'' :=
            fun hu ↦ hvA (hN u (hA''_sub hu) ((G.mem_neighborFinset u v).mpr huv))
          have hvA'' : v ∉ A'' :=
            fun hv ↦ huA (hN v (hA''_sub hv) ((G.mem_neighborFinset v u).mpr huv.symm))
          have huR : u ∈ R := by simp [R, huA, huA'']
          have hvR : v ∈ R := by simp [R, hvA, hvA'']
          exact Finset.mem_map.mpr ⟨s(⟨u, huR⟩, ⟨v, hvR⟩), mem_edgeFinset.mpr huv, rfl⟩
  have hEA_le : #E_A ≤ s ^ 2 := by
    calc #E_A
        ≤ ∑ a ∈ A, #((G.neighborFinset a).image fun w ↦ s(a, w)) := Finset.card_biUnion_le
      _ ≤ ∑ a ∈ A, #(G.neighborFinset a) := Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le
      _ = ∑ a ∈ A, G.degree a := Finset.sum_congr rfl fun a _ ↦ G.card_neighborFinset_eq_degree a
      _ ≤ ∑ _a ∈ A, s := Finset.sum_le_sum hdeg
      _ = s ^ 2 := by rw [Finset.sum_const, hA_card, smul_eq_mul, sq]
  have hcf_R : (G.induce (R : Set V)).CliqueFree 3 := cliqueFree_comap _ hcf
  have hind_R : (G.induce (R : Set V)).indepNum ≤ Fintype.card ↥(R : Set V) := by
    obtain ⟨I, -, hI⟩ := (G.induce (R : Set V)).exists_isNIndepSet_indepNum
    rw [← hI]; exact Finset.card_le_univ I
  have hcard_R_coe : Fintype.card ↥(R : Set V) = 2 * (n - 2 * s) := by
    simpa using hR_card
  have hER_le : #E_R ≤ (n - 2 * s) ^ 2 := by
    dsimp [E_R]
    rw [Finset.card_map]
    calc #(G.induce (R : Set V)).edgeFinset
        ≤ ramseyTuranNumber 3 (Fintype.card ↥(R : Set V)) (Fintype.card ↥(R : Set V)) :=
          card_edgeFinset_le_ramseyTuranNumber hcf_R hind_R
      _ = (Fintype.card ↥(R : Set V)) ^ 2 / 4 :=
          ramseyTuranNumber_three_eq_of_le_two_mul (by omega)
      _ = (n - 2 * s) ^ 2 := by
          rw [hcard_R_coe, mul_pow]
          exact Nat.mul_div_right ((n - 2 * s) ^ 2) (by norm_num)
  have hnat_le : #G.edgeFinset ≤ s ^ 2 + (n - 2 * s) ^ 2 :=
    (Finset.card_le_card hsub_edges).trans ((Finset.card_union_le E_A E_R).trans
      (Nat.add_le_add hEA_le hER_le))
  have hint_le : (#G.edgeFinset : ℤ) ≤ ((s ^ 2 + (n - 2 * s) ^ 2 : ℕ) : ℤ) := by
    exact_mod_cast hnat_le
  rw [andrasfaiQuad_two]
  push_cast [Nat.cast_sub h2s] at hint_le
  linarith

/-- Explicit polynomial form of the pentagon core edge-count bound when `G.neighborFinset a' = A`
for all `a' ∈ A'`: `(#G.edgeFinset : ℤ) ≤ n ^ 2 - 4 * n * s + 5 * s ^ 2`. -/
theorem card_edgeFinset_le_pentagon_of_neighborFinset_eq {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {s : ℕ} {A A' : Finset V}
    (h3s : Fintype.card V ≤ 3 * s) (h2s : 2 * s ≤ Fintype.card V)
    (hcf : G.CliqueFree 3) (hAA' : Disjoint A A')
    (hA_card : #A = s) (hA'_card : 3 * s - Fintype.card V ≤ #A')
    (hdeg : ∀ a ∈ A, G.degree a ≤ s) (hN : ∀ a' ∈ A', G.neighborFinset a' = A) :
    (#G.edgeFinset : ℤ) ≤
      (Fintype.card V : ℤ) ^ 2 - 4 * (Fintype.card V : ℤ) * s + 5 * (s : ℤ) ^ 2 := by
  rw [← andrasfaiQuad_two]
  exact card_edgeFinset_le_andrasfaiQuad_two h3s h2s hcf hAA' hA_card hA'_card hdeg
    fun a' ha' ↦ (hN a' ha').le

end PentagonEdgeBound

/-! ### 4. Andrásfai's Pentagon Ramsey–Turán Theorem (1962) and Witnesses -/

section AndrasfaiPentagonTheorem

/-- **Andrásfai's Pentagon Ramsey–Turán Theorem (1962)**, integer-bound `andrasfaiQuad 2` form:
for all natural numbers `n, s` with `2 * n ≤ 5 * s` and `2 * s ≤ n`,
`(ramseyTuranNumber 3 n s : ℤ) = andrasfaiQuad 2 n s`. -/
theorem ramseyTuranNumber_three_eq_andrasfaiQuad_two {n s : ℕ}
    (hlo : 2 * n ≤ 5 * s) (hhi : 2 * s ≤ n) :
    (ramseyTuranNumber 3 n s : ℤ) = andrasfaiQuad 2 n s := by
  rcases n.eq_zero_or_pos with rfl | hn_pos
  · obtain rfl : s = 0 := by omega
    simp
  · have h3s : n < 3 * s := by omega
    have hlo_R : (2 : ℝ) / (3 * 2 - 1 : ℝ) * n ≤ s := by
      have hZ : 2 * (n : ℝ) ≤ 5 * s := mod_cast hlo
      linarith
    have hhi_R : (s : ℝ) ≤ ((2 : ℝ) - 1) / (3 * 2 - 4 : ℝ) * n := by
      have hZ : 2 * (s : ℝ) ≤ n := mod_cast hhi
      linarith
    refine le_antisymm ?_ (andrasfaiQuad_le_ramseyTuranNumber_three le_rfl hlo_R hhi_R)
    have hcard_3s : Fintype.card (Fin n) ≤ 3 * s := by rw [Fintype.card_fin]; omega
    have hcard_2s : 2 * s ≤ Fintype.card (Fin n) := by rw [Fintype.card_fin]; exact hhi
    have hcard_lt : Fintype.card (Fin n) < 3 * s ∨ Fintype.card (Fin n) = 0 :=
      Or.inl (by rw [Fintype.card_fin]; exact h3s)
    obtain ⟨G, _, A, B, A', _, hG_ext, hAB, -, -, hA_card, -, hA'B, -, hA'_card, -, hcore, -⟩ :=
      exists_isRamseyTuranExtremal_three_symmetrized_of_lt_three_mul hcard_3s hcard_2s hcard_lt
    obtain ⟨hcf, hind_le, hedges⟩ := isRamseyTuranExtremal_iff.mp hG_ext
    rw [Fintype.card_fin] at hedges hA'_card
    have hAA' : Disjoint A A' := hAB.mono_right hA'B
    have hdeg_all : ∀ v : Fin n, G.degree v ≤ s :=
      fun v ↦ (hcf.degree_le_indepNum v).trans hind_le
    have hN : ∀ a' ∈ A', G.neighborFinset a' ⊆ A := fun a' ha' ↦ by
      have hsub : A ⊆ G.neighborFinset a' :=
        fun a ha ↦ (G.mem_neighborFinset a' a).mpr (hcore a' ha' a ha)
      have hle_card : #(G.neighborFinset a') ≤ #A := by
        rw [G.card_neighborFinset_eq_degree a', hA_card]; exact hdeg_all a'
      exact (Finset.eq_of_subset_of_card_le hsub hle_card).symm.le
    have hbound := card_edgeFinset_le_andrasfaiQuad_two hcard_3s hcard_2s hcf hAA' hA_card
      (by rw [Fintype.card_fin]; omega) (fun a _ ↦ hdeg_all a) hN
    rwa [Fintype.card_fin, hedges] at hbound

/-- **Andrásfai's Pentagon Ramsey–Turán Theorem (1962)**, part (1): for every `n, s : ℕ`
satisfying `(2 / 5) * n ≤ s ≤ (1 / 2) * n`,
`(ramseyTuranNumber 3 n s : ℤ) = n ^ 2 - 4 * n * s + 5 * s ^ 2`. -/
theorem ramseyTuranNumber_three_eq_of_mem_pentagon {n s : ℕ}
    (hlo : (2 / 5 : ℝ) * n ≤ s) (hhi : (s : ℝ) ≤ (1 / 2 : ℝ) * n) :
    (ramseyTuranNumber 3 n s : ℤ) = (n : ℤ) ^ 2 - 4 * n * s + 5 * (s : ℤ) ^ 2 := by
  have hlo' : 2 * n ≤ 5 * s := by exact_mod_cast (by linarith : 2 * (n : ℝ) ≤ 5 * s)
  have hhi' : 2 * s ≤ n := by exact_mod_cast (by linarith : 2 * (s : ℝ) ≤ n)
  rw [ramseyTuranNumber_three_eq_andrasfaiQuad_two hlo' hhi', andrasfaiQuad_two]

/-- Unconditional verification of `andrasfaiExtremalBound` across the entire regime
`(2 / 5) * n ≤ s`: `(ramseyTuranNumber 3 n s : ℝ) = andrasfaiExtremalBound n s`. -/
theorem ramseyTuranNumber_three_eq_andrasfaiExtremalBound_of_two_fifths_le {n s : ℕ}
    (hlo : (2 / 5 : ℝ) * n ≤ s) :
    (ramseyTuranNumber 3 n s : ℝ) = andrasfaiExtremalBound n s := by
  rcases lt_or_ge (s : ℝ) ((1 / 2 : ℝ) * n) with hlt | hge
  · have hlo_k2 : (2 : ℝ) / (3 * 2 - 1 : ℝ) * n ≤ s := by linarith
    have hhi_k2 : (s : ℝ) < ((2 : ℝ) - 1) / (3 * 2 - 4 : ℝ) * n := by linarith
    rw [andrasfaiExtremalBound_of_mem_Ico le_rfl hlo_k2 hhi_k2]
    have hlo' : 2 * n ≤ 5 * s := by exact_mod_cast (by linarith : 2 * (n : ℝ) ≤ 5 * s)
    have hhi' : 2 * s ≤ n := by exact_mod_cast (by linarith : 2 * (s : ℝ) ≤ n)
    exact_mod_cast ramseyTuranNumber_three_eq_andrasfaiQuad_two hlo' hhi'
  · rw [andrasfaiExtremalBound_of_half_le hge]
    have h2s : n ≤ 2 * s := by exact_mod_cast (by linarith : (n : ℝ) ≤ 2 * s)
    exact_mod_cast ramseyTuranNumber_three_eq_of_le_two_mul h2s

/-- **Andrásfai's Pentagon Ramsey–Turán Theorem (1962)**, part (2): for every real
`α ∈ [2 / 5, 1 / 2]`, `ramseyTuranDensity 3 α = 2 - 8 * α + 10 * α ^ 2`. -/
theorem ramseyTuranDensity_three_eq_of_mem_pentagon {α : ℝ}
    (hα : α ∈ Set.Icc (2 / 5 : ℝ) (1 / 2)) :
    ramseyTuranDensity 3 α = 2 - 8 * α + 10 * α ^ 2 := by
  rcases hα with ⟨hlo, hhi⟩
  rcases eq_or_lt_of_le hlo with rfl | hlo_strict
  · have hcrit := ramseyTuranDensity_three_critical (k := 2) (by omega)
    norm_num at hcrit ⊢
    exact hcrit
  · rcases eq_or_lt_of_le hhi with rfl | hhi_strict
    · rw [ramseyTuranDensity_three_eq_half_of_half_le le_rfl]
      norm_num
    · have hlo_k2 : (2 : ℝ) / (3 * 2 - 1 : ℝ) ≤ α := by linarith
      have hhi_k2 : α ≤ ((2 : ℝ) - 1) / (3 * 2 - 4 : ℝ) := by linarith
      rw [← andrasfaiDensityPiece_two α]
      refine ramseyTuranDensity_three_eq_andrasfaiDensityPiece_of_le le_rfl hlo_k2 hhi_k2 ?_
      obtain ⟨N₀, hN₀⟩ := exists_nat_gt (1 / (α - 2 / 5))
      filter_upwards [eventually_ge_atTop (max N₀ 1)] with n hn
      have hε_pos : 0 < α - 2 / 5 := by linarith
      have hN₀_le : (N₀ : ℝ) ≤ n := mod_cast (le_max_left N₀ 1).trans hn
      have h1_lt : 1 < (α - 2 / 5) * n := by
        have h1 : 1 < (N₀ : ℝ) * (α - 2 / 5) := (div_lt_iff₀ hε_pos).mp hN₀
        nlinarith
      have hfl_lo : (2 / 5 : ℝ) * n ≤ (⌊α * n⌋₊ : ℝ) := by
        linarith [Nat.lt_floor_add_one (α * n)]
      have hfl_hi : (⌊α * n⌋₊ : ℝ) ≤ (1 / 2 : ℝ) * n :=
        (Nat.floor_le (by positivity)).trans (by nlinarith)
      have heq_Z : (ramseyTuranNumber 3 n ⌊α * n⌋₊ : ℤ) = andrasfaiQuad 2 n ⌊α * n⌋₊ := by
        rw [ramseyTuranNumber_three_eq_of_mem_pentagon hfl_lo hfl_hi, andrasfaiQuad_two]
      exact le_of_eq (by exact_mod_cast heq_Z)

/-- Unconditional verification of `andrasfaiDensity` across `[2 / 5, 1]`: for every
`α ∈ [2 / 5, 1]`, `ramseyTuranDensity 3 α = andrasfaiDensity α`. -/
theorem ramseyTuranDensity_three_eq_andrasfaiDensity_of_two_fifths_le {α : ℝ}
    (hα : α ∈ Set.Icc (2 / 5 : ℝ) 1) :
    ramseyTuranDensity 3 α = andrasfaiDensity α := by
  rcases hα with ⟨hlo, _⟩
  rcases lt_or_ge α (1 / 2) with hlt | hge
  · have hlo_k2 : (2 : ℝ) / (3 * 2 - 1 : ℝ) ≤ α := by linarith
    have hhi_k2 : α < ((2 : ℝ) - 1) / (3 * 2 - 4 : ℝ) := by linarith
    rw [andrasfaiDensity_of_mem_Ico le_rfl hlo_k2 hhi_k2, andrasfaiDensityPiece_two,
      ramseyTuranDensity_three_eq_of_mem_pentagon ⟨hlo, hlt.le⟩]
  · rw [andrasfaiDensity_of_half_le hge, ramseyTuranDensity_three_eq_half_of_half_le hge]

/-- Exact finite interior non-vacuity witness at `(n, s) = (7, 3)` (`s / n = 3 / 7 ∈ (2/5, 1/2)`),
attained by the unbalanced `(1, 1, 1, 2, 2)` blow-up of `C_5`:
`ex_3(7, 3) = 7^2 - 4 * 7 * 3 + 5 * 3^2 = 10`. -/
theorem ramseyTuranNumber_three_seven_three : ramseyTuranNumber 3 7 3 = 10 := by
  have h := ramseyTuranNumber_three_eq_of_mem_pentagon (n := 7) (s := 3) (by norm_num) (by norm_num)
  omega

end AndrasfaiPentagonTheorem

end SimpleGraph
