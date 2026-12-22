module

public import PaperLib.Combinatorics.Ramsey.DiagonalBounds

import PaperLib.Combinatorics.Ramsey.ExactValues
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# The Upper Bound $R(3, 6) \le 18$ for Triangle-Versus-Six-Clique Ramsey Numbers

This module proves `SimpleGraph.cliqueRamsey 3 6 ≤ 18` and `SimpleGraph.cliqueRamsey 6 3 ≤ 18`
(Kéry 1964; Graver–Yackel 1968) under standard Lean axioms via general clique-free and
triangle-free Ramsey degree and common-neighbor bounds, `5`-regularity on `18` vertices,
canonical `C_4` trace profiles on `Fin 12`, and neighborhood mask elimination.

## Main declarations

- `SimpleGraph.exists_isNIndepSet_subset_of_cliqueFree`,
  `SimpleGraph.exists_isNIndepSet_subset_of_cliqueFree_three`,
  `SimpleGraph.degree_lt_of_cliqueFree_three`,
  `SimpleGraph.card_lt_degree_add_cliqueRamsey_of_cliqueFree`,
  `SimpleGraph.card_lt_degree_add_cliqueRamsey_of_cliqueFree_three`,
  `SimpleGraph.card_add_inter_neighborFinset_lt_of_cliqueFree`,
  `SimpleGraph.card_add_inter_neighborFinset_lt_of_cliqueFree_three`,
  `SimpleGraph.cliqueRamsey_three_six_le`, `SimpleGraph.cliqueRamsey_six_three_le`.

## References

* Luis Boza, *New Upper Bounds for the Classical Ramsey Numbers $R(4,4,4)$, $R(3,4,5)$ and
  $R(3,3,6)$*, arXiv:2603.10851 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

/-! ### 1. Degree and Common-Neighbor Bounds in Clique-Free and Triangle-Free Ramsey Graphs -/

private lemma isIndepSet_insert_set {V : Type*} {G : SimpleGraph V} {v : V} {s : Set V}
    (hs : G.IsIndepSet s) (hv : ∀ x ∈ s, ¬ G.Adj v x) : G.IsIndepSet (insert v s) := by
  intro a ha b hb hab
  rcases Set.mem_insert_iff.mp ha with rfl | ha' <;> rcases Set.mem_insert_iff.mp hb with rfl | hb'
  exacts [(hab rfl).elim, hv b hb', fun h ↦ hv a ha' h.symm, hs ha' hb' hab]

private lemma card_lt_of_isIndepSet {V : Type*} {G : SimpleGraph V} {t : ℕ}
    (hGt : Gᶜ.CliqueFree t) {I : Finset V} (hI : G.IsIndepSet (I : Set V)) : I.card < t := by
  by_contra! hge; obtain ⟨J, hJI, hJcard⟩ := Finset.exists_subset_card_eq hge
  exact hGt J ⟨G.isClique_compl.mpr (hI.mono (Finset.coe_subset.mpr hJI)), hJcard⟩

private lemma card_insert_indep_lt {V : Type*} {G : SimpleGraph V} {t : ℕ}
    (hGt : Gᶜ.CliqueFree t) {v : V} {I : Finset V} (hvI : v ∉ I) (hI : G.IsIndepSet (I : Set V))
    (hv : ∀ x ∈ I, ¬ G.Adj v x) : I.card + 1 < t := by
  classical
  simpa [Finset.card_insert_of_notMem hvI] using card_lt_of_isIndepSet hGt (I := insert v I)
    (by rw [Finset.coe_insert]; exact isIndepSet_insert_set hI fun x hx ↦ hv x hx)

private lemma card_insert₂_indep_lt {V : Type*} {G : SimpleGraph V} {t : ℕ}
    (hGt : Gᶜ.CliqueFree t) {u v : V} {I : Finset V} (huv : u ≠ v) (hnadj : ¬ G.Adj u v)
    (huI : u ∉ I) (hvI : v ∉ I) (hI : G.IsIndepSet (I : Set V)) (hu : ∀ x ∈ I, ¬ G.Adj u x)
    (hv : ∀ x ∈ I, ¬ G.Adj v x) : I.card + 2 < t := by
  classical
  have hind1 : G.IsIndepSet (↑(insert v I) : Set V) := by
    rw [Finset.coe_insert]; exact isIndepSet_insert_set hI fun x hx ↦ hv x hx
  simpa [Finset.card_insert_of_notMem hvI] using card_insert_indep_lt hGt
    (by simp [huv, huI] : u ∉ insert v I) hind1 fun x hx ↦
      (Finset.mem_insert.mp hx).elim (· ▸ hnadj) (hu x)

private lemma isIndepSet_nbrFinset {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG3 : G.CliqueFree 3) (v : V) : G.IsIndepSet (G.neighborFinset v : Set V) := by
  simpa [coe_neighborFinset] using G.isIndepSet_neighborSet_of_triangleFree hG3 v

private lemma mem_compl_nbr {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel Gᶜ.Adj]
    {z x : V} (hx : x ∈ Gᶜ.neighborFinset z) : z ≠ x ∧ ¬ G.Adj z x :=
  (compl_adj G z x).mp ((Gᶜ.mem_neighborFinset z x).mp hx)

/-- In any `K_s`-free graph `G`, every finite vertex subset `W` of cardinality at least
`cliqueRamsey s t` contains an independent set `I ⊆ W` of cardinality `t`. -/
theorem exists_isNIndepSet_subset_of_cliqueFree {V : Type*} {G : SimpleGraph V} {s : ℕ}
    (hGs : G.CliqueFree s) {W : Finset V} {t : ℕ} (hW : cliqueRamsey s t ≤ W.card) :
    ∃ I ⊆ W, G.IsNIndepSet t I := by
  classical
  obtain ⟨emb⟩ : Nonempty (Fin (cliqueRamsey s t) ↪ W) :=
    Function.Embedding.nonempty_of_card_le (by rwa [Fintype.card_fin, Fintype.card_coe])
  let embV := emb.trans (Function.Embedding.subtype _); let H := G.comap embV
  have hHs : H.CliqueFree s := hGs.comap ⟨⟨embV, fun h ↦ h⟩, embV.injective⟩
  rcases isEdgeRamsey₂_iff.mp (isEdgeRamsey₂_top_cliqueRamsey s t) Hᶜ.toTopEdgeLabeling with h0 | h1
  · rw [Hᶜ.toTopEdgeLabeling_labelGraph_compl, compl_compl,
      ← not_cliqueFree_iff_top_isContained] at h0; exact (h0 hHs).elim
  · rw [Hᶜ.toTopEdgeLabeling_labelGraph] at h1; obtain ⟨f⟩ := h1; let g := f.toEmbedding.trans embV
    refine ⟨Finset.univ.map g, fun x hx ↦ ?_, fun a ha b hb hab ↦ ?_, by simp⟩
    · obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hx; exact (emb (f i)).property
    · obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp ha)
      obtain ⟨j, -, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hb)
      exact ((compl_adj H (f i) (f j)).mp (f.toHom.map_adj fun h ↦ hab (congrArg g h))).2

/-- In any triangle-free graph `G`, every finite vertex subset `W` of cardinality at least
`cliqueRamsey 3 t` contains an independent set `I ⊆ W` of cardinality `t`. -/
theorem exists_isNIndepSet_subset_of_cliqueFree_three {V : Type*} {G : SimpleGraph V}
    (hG3 : G.CliqueFree 3) {W : Finset V} {t : ℕ} (hW : cliqueRamsey 3 t ≤ W.card) :
    ∃ I ⊆ W, G.IsNIndepSet t I :=
  exists_isNIndepSet_subset_of_cliqueFree hG3 hW

/-- In a finite triangle-free graph `G` with `Gᶜ.CliqueFree t`, every `v` has `G.degree v < t`. -/
theorem degree_lt_of_cliqueFree_three {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {t : ℕ} (hG3 : G.CliqueFree 3) (hGt : Gᶜ.CliqueFree t) (v : V) :
    G.degree v < t := by
  rw [← card_neighborFinset_eq_degree]; exact card_lt_of_isIndepSet hGt (isIndepSet_nbrFinset hG3 v)

/-- Lower degree inequality: if `1 ≤ t`, `G.CliqueFree s`, and `Gᶜ.CliqueFree t`, then
`Fintype.card V < G.degree v + 1 + cliqueRamsey s (t - 1)` for every vertex `v`. -/
theorem card_lt_degree_add_cliqueRamsey_of_cliqueFree {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {s t : ℕ} (ht : 1 ≤ t) (hGs : G.CliqueFree s)
    (hGt : Gᶜ.CliqueFree t) (v : V) :
    Fintype.card V < G.degree v + 1 + cliqueRamsey s (t - 1) := by
  classical
  have hlt_card := G.degree_lt_card_verts v
  have hcompl : (Gᶜ.neighborFinset v).card = Fintype.card V - 1 - G.degree v := by
    rw [card_neighborFinset_eq_degree, G.degree_compl]
  by_contra! hge; obtain ⟨I, hIB, hIind, hIcard⟩ := exists_isNIndepSet_subset_of_cliqueFree
    hGs (by omega : cliqueRamsey s (t - 1) ≤ (Gᶜ.neighborFinset v).card)
  have := card_insert_indep_lt hGt (fun hv ↦ (mem_compl_nbr (hIB hv)).1 rfl) hIind
    fun x hx ↦ (mem_compl_nbr (hIB hx)).2; omega

/-- Lower degree inequality: if `1 ≤ t`, `G` is triangle-free, and `Gᶜ.CliqueFree t`, then
`Fintype.card V < G.degree v + 1 + cliqueRamsey 3 (t - 1)` for every vertex `v`. -/
theorem card_lt_degree_add_cliqueRamsey_of_cliqueFree_three {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {t : ℕ} (ht : 1 ≤ t) (hG3 : G.CliqueFree 3)
    (hGt : Gᶜ.CliqueFree t) (v : V) :
    Fintype.card V < G.degree v + 1 + cliqueRamsey 3 (t - 1) :=
  card_lt_degree_add_cliqueRamsey_of_cliqueFree ht hG3 hGt v

/-- **Graver–Yackel common-neighbor inequality.** If `2 ≤ t`, `G.CliqueFree s`, and
`Gᶜ.CliqueFree t`, any distinct non-adjacent `u, v : V` satisfy
`Fintype.card V + (G.neighborFinset u ∩ G.neighborFinset v).card <
G.degree u + G.degree v + 2 + cliqueRamsey s (t - 2)`. -/
theorem card_add_inter_neighborFinset_lt_of_cliqueFree {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {s t : ℕ} (ht : 2 ≤ t)
    (hGs : G.CliqueFree s) (hGt : Gᶜ.CliqueFree t) {u v : V} (huv : u ≠ v) (hnadj : ¬ G.Adj u v) :
    Fintype.card V + (G.neighborFinset u ∩ G.neighborFinset v).card <
      G.degree u + G.degree v + 2 + cliqueRamsey s (t - 2) := by
  let U := G.neighborFinset u ∪ G.neighborFinset v
  let W := Finset.univ.filter fun x ↦ x ≠ u ∧ x ≠ v ∧ ¬ G.Adj u x ∧ ¬ G.Adj v x
  have hdisj : Disjoint ({u, v} : Finset V) U := Finset.disjoint_left.mpr fun x hx hU ↦ by
    simp only [U, Finset.mem_insert, Finset.mem_singleton, Finset.mem_union,
      mem_neighborFinset] at hx hU
    rcases hx with rfl | rfl; exacts [hU.elim (fun h ↦ h.ne rfl) fun h ↦ hnadj h.symm,
      hU.elim hnadj fun h ↦ h.ne rfl]
  have hW_compl : W = Finset.univ \ ({u, v} ∪ U) := by
    ext x; simp only [W, U, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and,
      Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, mem_neighborFinset]; tauto
  have hcard_W : W.card + (2 + U.card) = Fintype.card V := by
    rw [hW_compl, ← Finset.card_pair huv, ← Finset.card_union_of_disjoint hdisj,
      Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _), Finset.card_univ]
  have hU_inter : U.card + (G.neighborFinset u ∩ G.neighborFinset v).card =
      G.degree u + G.degree v := by
    simp only [U, Finset.card_union_add_card_inter, card_neighborFinset_eq_degree]
  by_contra! hge; obtain ⟨I, hIW, hIind, hIcard⟩ :=
    exists_isNIndepSet_subset_of_cliqueFree hGs (by omega : cliqueRamsey s (t - 2) ≤ W.card)
  have := card_insert₂_indep_lt hGt huv hnadj (fun h ↦ (Finset.mem_filter.mp (hIW h)).2.1 rfl)
    (fun h ↦ (Finset.mem_filter.mp (hIW h)).2.2.1 rfl) hIind
    (fun x hx ↦ (Finset.mem_filter.mp (hIW hx)).2.2.2.1)
    fun x hx ↦ (Finset.mem_filter.mp (hIW hx)).2.2.2.2; omega

/-- **Graver–Yackel common-neighbor inequality** specialized to triangle-free graphs (`s = 3`).
If `2 ≤ t`, `G` is triangle-free, and `Gᶜ.CliqueFree t`, any distinct non-adjacent `u, v : V`
satisfy `Fintype.card V + (G.neighborFinset u ∩ G.neighborFinset v).card <
G.degree u + G.degree v + 2 + cliqueRamsey 3 (t - 2)`. -/
theorem card_add_inter_neighborFinset_lt_of_cliqueFree_three {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {t : ℕ} (ht : 2 ≤ t)
    (hG3 : G.CliqueFree 3) (hGt : Gᶜ.CliqueFree t) {u v : V} (huv : u ≠ v) (hnadj : ¬ G.Adj u v) :
    Fintype.card V + (G.neighborFinset u ∩ G.neighborFinset v).card <
      G.degree u + G.degree v + 2 + cliqueRamsey 3 (t - 2) :=
  card_add_inter_neighborFinset_lt_of_cliqueFree ht hG3 hGt huv hnadj

/-! ### 2. Step A: Five-Regularity on `18` Vertices -/

private lemma degree_four_or_five_of_ramsey18 {G : SimpleGraph (Fin 18)} [DecidableRel G.Adj]
    (hG3 : G.CliqueFree 3) (hGc6 : Gᶜ.CliqueFree 6) (v : Fin 18) :
    G.degree v = 4 ∨ G.degree v = 5 := by
  have hlt := degree_lt_of_cliqueFree_three hG3 hGc6 v
  have hgt := card_lt_degree_add_cliqueRamsey_of_cliqueFree_three (by decide : 1 ≤ 6) hG3 hGc6 v
  rw [Fintype.card_fin, cliqueRamsey_three_five] at hgt; omega

private lemma neighborFinset_partition_at {G : SimpleGraph (Fin 18)} [DecidableRel G.Adj]
    {z x : Fin 18} (hnadj : ¬ G.Adj z x) :
    (G.neighborFinset x ∩ G.neighborFinset z).card +
        (G.neighborFinset x ∩ Gᶜ.neighborFinset z).card = G.degree x := by
  rw [← card_neighborFinset_eq_degree, ← Finset.card_union_of_disjoint]
  · congr 1; ext y; simp only [Finset.mem_union, Finset.mem_inter, mem_neighborFinset, compl_adj]
    exact ⟨fun h ↦ h.elim And.left And.left, fun hxy ↦ if hzy : G.Adj z y then Or.inl ⟨hxy, hzy⟩
      else Or.inr ⟨hxy, fun h ↦ hnadj (h ▸ hxy.symm), hzy⟩⟩
  · exact Finset.disjoint_left.mpr fun y hy1 hy2 ↦ (mem_compl_nbr (Finset.mem_inter.mp hy2).2).2
      ((G.mem_neighborFinset z y).mp (Finset.mem_inter.mp hy1).2)

private lemma neighborFinset_inter_compl_eq_erase {G : SimpleGraph (Fin 18)} [DecidableRel G.Adj]
    (hG3 : G.CliqueFree 3) {z a : Fin 18} (ha : a ∈ G.neighborFinset z) :
    G.neighborFinset a ∩ Gᶜ.neighborFinset z = (G.neighborFinset a).erase z := by
  ext y; simp only [Finset.mem_inter, mem_neighborFinset, compl_adj, Finset.mem_erase]
  exact ⟨fun ⟨hay, hzy, _⟩ ↦ ⟨hzy.symm, hay⟩, fun ⟨hyz, hay⟩ ↦ ⟨hay, hyz.symm, fun hzy ↦
    isIndepSet_nbrFinset hG3 z ha ((G.mem_neighborFinset z y).mpr hzy) hay.ne hay⟩⟩

private lemma card_nbr_inter_compl_le_four {G : SimpleGraph (Fin 18)} [DecidableRel G.Adj]
    (hG3 : G.CliqueFree 3) (hGc6 : Gᶜ.CliqueFree 6) (z x : Fin 18) :
    (G.neighborFinset x ∩ Gᶜ.neighborFinset z).card ≤ 4 := by
  have h : (G.neighborFinset x ∩ Gᶜ.neighborFinset z).card + 1 < 6 := card_insert_indep_lt hGc6
    (fun h ↦ (mem_compl_nbr (Finset.mem_inter.mp h).2).1 rfl)
    ((isIndepSet_nbrFinset hG3 x).mono (Finset.coe_subset.mpr Finset.inter_subset_left))
    fun y hy ↦ (mem_compl_nbr (Finset.mem_inter.mp hy).2).2; omega

private lemma degree_eq_five_of_ramsey18 {G : SimpleGraph (Fin 18)} [DecidableRel G.Adj]
    (hG3 : G.CliqueFree 3) (hGc6 : Gᶜ.CliqueFree 6) (v : Fin 18) : G.degree v = 5 := by
  let D4 : Finset (Fin 18) := Finset.univ.filter fun u ↦ G.degree u = 4
  suffices hD4_empty : D4 = ∅ from (degree_four_or_five_of_ramsey18 hG3 hGc6 v).resolve_left
    fun h4 ↦ Finset.notMem_empty v (hD4_empty ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ v, h4⟩)
  by_contra hne; obtain ⟨z₀, hz₀⟩ := Finset.ne_empty_iff_nonempty.mp hne
  have hdeg_add (u : Fin 18) : G.degree u + (if u ∈ D4 then 1 else 0) = 5 := by
    rcases degree_four_or_five_of_ramsey18 hG3 hGc6 u with h4 | h5
    · simp [show u ∈ D4 from Finset.mem_filter.mpr ⟨Finset.mem_univ u, h4⟩, h4]
    · simp [show u ∉ D4 from fun h ↦ by have := (Finset.mem_filter.mp h).2; omega, h5]
  have hD4_ident (z : Fin 18) (hz : z ∈ D4) :
      2 * ((G.neighborFinset z).filter (· ∈ D4)).card = D4.card + 2 ∧
        3 ≤ ((G.neighborFinset z).filter (· ∈ D4)).card := by
    have hdegz : G.degree z = 4 := (Finset.mem_filter.mp hz).2
    let A := G.neighborFinset z; let B := Gᶜ.neighborFinset z
    have hAcard : A.card = 4 := by rw [card_neighborFinset_eq_degree, hdegz]
    have hBcard : B.card = 13 := by simp [B, card_neighborFinset_eq_degree, G.degree_compl, hdegz]
    have hdB_eq (x : Fin 18) (hx : x ∈ B) : (G.neighborFinset x ∩ B).card = 4 := by
      obtain ⟨hzx, hnadj⟩ := mem_compl_nbr hx
      have hle4 : (G.neighborFinset x ∩ B).card ≤ 4 := card_nbr_inter_compl_le_four hG3 hGc6 z x
      have hp : (G.neighborFinset x ∩ A).card + (G.neighborFinset x ∩ B).card = G.degree x :=
        neighborFinset_partition_at hnadj
      have hcn := card_add_inter_neighborFinset_lt_of_cliqueFree_three (by decide : 2 ≤ 6)
        hG3 hGc6 hzx.symm fun h ↦ hnadj h.symm
      rw [Fintype.card_fin, hdegz, cliqueRamsey_three_four] at hcn
      change 18 + (G.neighborFinset x ∩ A).card < G.degree x + 4 + 2 + 9 at hcn; omega
    have hcross : ∑ a ∈ A, (G.neighborFinset a ∩ B).card =
        ∑ x ∈ B, (G.neighborFinset x ∩ A).card := by
      have hl (a) (_ : a ∈ A) : (G.neighborFinset a ∩ B).card =
          ∑ x ∈ B, if G.Adj a x then 1 else 0 := by
        rw [← Finset.card_filter]; congr 1; ext; simp [mem_neighborFinset, and_comm]
      have hr (x) (_ : x ∈ B) : (G.neighborFinset x ∩ A).card =
          ∑ a ∈ A, if G.Adj a x then 1 else 0 := by
        rw [← Finset.card_filter]; congr 1; ext; simp [mem_neighborFinset, adj_comm G, and_comm]
      rw [Finset.sum_congr rfl hl, Finset.sum_comm, Finset.sum_congr rfl hr]
    have hsumA : ∑ a ∈ A, (G.neighborFinset a ∩ B).card + (A.filter (· ∈ D4)).card = 16 := by
      rw [Finset.card_filter, ← Finset.sum_add_distrib]
      refine (Finset.sum_congr (g := fun _ ↦ 4) rfl fun a ha ↦ ?_).trans (by simp [hAcard])
      have her := Finset.card_erase_add_one
        ((G.mem_neighborFinset a z).mpr ((G.mem_neighborFinset z a).mp ha).symm)
      rw [← neighborFinset_inter_compl_eq_erase hG3 ha, card_neighborFinset_eq_degree] at her
      have hd := hdeg_add a; change (G.neighborFinset a ∩ B).card + 1 = G.degree a at her; omega
    have hsumB : ∑ x ∈ B, (G.neighborFinset x ∩ A).card + (B.filter (· ∈ D4)).card = 13 := by
      rw [Finset.card_filter, ← Finset.sum_add_distrib]
      refine (Finset.sum_congr (g := fun _ ↦ 1) rfl fun x hx ↦ ?_).trans (by simp [hBcard])
      have : (G.neighborFinset x ∩ A).card + (G.neighborFinset x ∩ B).card = G.degree x :=
        neighborFinset_partition_at (mem_compl_nbr hx).2
      have := hdB_eq x hx; have := hdeg_add x; omega
    have hcov : Finset.univ = insert z (A ∪ B) := by
      ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, A, B,
        mem_neighborFinset, compl_adj, true_iff]
      exact if hxz : x = z then Or.inl hxz else if hzx : G.Adj z x then Or.inr (Or.inl hzx)
        else Or.inr (Or.inr ⟨Ne.symm hxz, hzx⟩)
    have hdisj : Disjoint (A.filter (· ∈ D4)) (B.filter (· ∈ D4)) := Finset.disjoint_left.mpr
      fun x hA hB ↦ (mem_compl_nbr (Finset.mem_filter.mp hB).1).2
        ((G.mem_neighborFinset z x).mp (Finset.mem_filter.mp hA).1)
    have hc : D4.card = 1 + (A.filter (· ∈ D4)).card + (B.filter (· ∈ D4)).card := by
      have h := congrArg (fun S : Finset (Fin 18) ↦ (S.filter (· ∈ D4)).card) hcov
      simp only [show Finset.univ.filter (· ∈ D4) = D4 by ext; simp, Finset.filter_insert, hz,
        ↓reduceIte, Finset.filter_union] at h
      rw [Finset.card_insert_of_notMem (by simp [A, B, mem_neighborFinset]),
        Finset.card_union_of_disjoint hdisj] at h; omega
    change 2 * (A.filter (· ∈ D4)).card = D4.card + 2 ∧ 3 ≤ (A.filter (· ∈ D4)).card; omega
  let Nz := (G.neighborFinset z₀).filter (· ∈ D4)
  have hid_z₀ : 2 * Nz.card = D4.card + 2 := (hD4_ident z₀ hz₀).1
  have hge3 : 3 ≤ Nz.card := (hD4_ident z₀ hz₀).2
  obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < Nz.card)
  obtain ⟨hzw, hwD4⟩ := Finset.mem_filter.mp hw; let Nw := (G.neighborFinset w).filter (· ∈ D4)
  have hid_w : 2 * Nw.card = D4.card + 2 := (hD4_ident w hwD4).1
  have hunion : (Nz ∪ Nw).card ≤ D4.card := Finset.card_le_card (Finset.union_subset
    (fun _ h ↦ (Finset.mem_filter.mp h).2) fun _ h ↦ (Finset.mem_filter.mp h).2)
  have hinter := Finset.card_union_add_card_inter Nz Nw
  obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < (Nz ∩ Nw).card)
  have huw := (G.mem_neighborFinset w u).mp (Finset.mem_filter.mp (Finset.mem_inter.mp hu).2).1
  exact isIndepSet_nbrFinset hG3 z₀ hzw (Finset.mem_filter.mp (Finset.mem_inter.mp hu).1).1
    huw.ne huw

/-! ### 3. Steps B and C: Non-Neighborhood Traces and Canonical `C_4` Labeling -/

private def inSBool : Fin 5 → Fin 12 → Bool
  | 0, 0 | 0, 4 | 0, 8 | 0, 11 => true | 1, 1 | 1, 5 | 1, 8 | 1, 9 => true
  | 2, 2 | 2, 6 | 2, 9 | 2, 10 => true | 3, 3 | 3, 7 | 3, 10 | 3, 11 => true
  | 4, 4 | 4, 5 | 4, 6 | 4, 7 => true | _, _ => false

private def isDiag5 : Fin 5 → Fin 5 → Bool | 0, 2 | 2, 0 | 1, 3 | 3, 1 => true | _, _ => false

private def edge5 : Fin 10 → Fin 5 × Fin 5
  | 0 => (0, 1) | 1 => (0, 2) | 2 => (0, 3) | 3 => (0, 4) | 4 => (1, 2)
  | 5 => (1, 3) | 6 => (1, 4) | 7 => (2, 3) | 8 => (2, 4) | 9 => (3, 4)

private def edge5Disj (e₁ e₂ : Fin 10) : Bool :=
  let p := edge5 e₁; let q := edge5 e₂; p.1 != q.1 && p.1 != q.2 && p.2 != q.1 && p.2 != q.2

private def permFun (e₁ e₂ : Fin 10) : Fin 5 → Fin 5
  | 0 => (edge5 e₁).1 | 2 => (edge5 e₁).2 | 1 => (edge5 e₂).1 | 3 => (edge5 e₂).2
  | 4 => ⟨(10 - ((edge5 e₁).1.val + (edge5 e₁).2.val +
      (edge5 e₂).1.val + (edge5 e₂).2.val)) % 5, by omega⟩

private def matchEdge (e₁ e₂ : Fin 10) (a b : Fin 5) (e : Fin 10) : Bool :=
  (permFun e₁ e₂ a == (edge5 e).1 && permFun e₁ e₂ b == (edge5 e).2) ||
  (permFun e₁ e₂ a == (edge5 e).2 && permFun e₁ e₂ b == (edge5 e).1)

private lemma edge5_ne (e : Fin 10) : (edge5 e).1 ≠ (edge5 e).2 := by revert e; decide

private lemma sum_edges_fin5 (F : Finset (Fin 5)) (h1 : 1 ≤ F.card) (h2 : F.card ≤ 2) :
    (∑ e : Fin 10, if (edge5 e).1 ∈ F ∧ (edge5 e).2 ∈ F then 1 else 0) + 1 = F.card := by
  revert F h1 h2; decide

private lemma edge5_not_disj (e₁ e₂ : Fin 10) (hne : e₁ ≠ e₂) (hf : edge5Disj e₁ e₂ = false) :
    ∃ i₀ j₁ j₂ : Fin 5, j₁ ≠ i₀ ∧ j₂ ≠ i₀ ∧ j₁ ≠ j₂ ∧
      ((i₀ = (edge5 e₁).1 ∧ j₁ = (edge5 e₁).2) ∨ (i₀ = (edge5 e₁).2 ∧ j₁ = (edge5 e₁).1)) ∧
      ((i₀ = (edge5 e₂).1 ∧ j₂ = (edge5 e₂).2) ∨ (i₀ = (edge5 e₂).2 ∧ j₂ = (edge5 e₂).1)) := by
  revert e₁ e₂ hne hf; decide

private lemma permFun_inj (e₁ e₂ : Fin 10) (h : edge5Disj e₁ e₂ = true) :
    ∀ x y : Fin 5, permFun e₁ e₂ x = permFun e₁ e₂ y → x = y := by revert e₁ e₂ h; decide

private lemma permFun_inter (e₁ e₂ : Fin 10) (h : edge5Disj e₁ e₂ = true) :
    ∀ a b : Fin 5, a ≠ b → isDiag5 a b = false →
      ∃ e : Fin 10, e ≠ e₁ ∧ e ≠ e₂ ∧ matchEdge e₁ e₂ a b e = true := by revert e₁ e₂ h; decide

private lemma permFun_diag (e₁ e₂ : Fin 10) (h : edge5Disj e₁ e₂ = true) :
    ∀ a b : Fin 5, isDiag5 a b = true →
      ∃ e : Fin 10, (e = e₁ ∨ e = e₂) ∧ matchEdge e₁ e₂ a b e = true := by revert e₁ e₂ h; decide

private lemma inSBool_profile_cases (v : Fin 12) :
    (∃ k d : Fin 5, d ≠ k ∧ isDiag5 k d = true ∧ ∀ j : Fin 5, inSBool j v = decide (j = k)) ∨
    (∃ a b : Fin 5, a ≠ b ∧ isDiag5 a b = false ∧
      ∀ j : Fin 5, inSBool j v = decide (j = a ∨ j = b)) := by revert v; decide

private lemma inSBool_sep :
    ∀ v₁ v₂ : Fin 12, v₁ ≠ v₂ → ∃ j : Fin 5, inSBool j v₁ ≠ inSBool j v₂ := by decide

private lemma inSBool_card_u : ∀ u : Fin 4,
    (Finset.univ.filter fun j : Fin 5 ↦ inSBool j ⟨u.val, by omega⟩ = true).card = 1 := by decide

private lemma inSBool_card_y : ∀ y : Fin 8,
    (Finset.univ.filter fun j : Fin 5 ↦ inSBool j ⟨y.val + 4, by omega⟩ = true).card = 2 := by
  decide

private lemma card_erase₂_fin5 (k d : Fin 5) (h : d ≠ k) :
    ((Finset.univ.erase k).erase d).card = 3 := by revert k d h; decide

private lemma cn_le_two_of_ramsey18 {G : SimpleGraph (Fin 18)} [DecidableRel G.Adj]
    (hG3 : G.CliqueFree 3) (hGc6 : Gᶜ.CliqueFree 6) {p q : Fin 18} (hpq : p ≠ q)
    (hnadj : ¬ G.Adj p q) : (G.neighborFinset p ∩ G.neighborFinset q).card ≤ 2 := by
  have h := card_add_inter_neighborFinset_lt_of_cliqueFree_three (by decide) hG3 hGc6 hpq hnadj
  rw [Fintype.card_fin, degree_eq_five_of_ramsey18 hG3 hGc6 p,
    degree_eq_five_of_ramsey18 hG3 hGc6 q, cliqueRamsey_three_four] at h; omega

private lemma card_filter_traces_eq {G : SimpleGraph (Fin 18)} [DecidableRel G.Adj]
    (w : Fin 5 ≃ G.neighborFinset 0) {x : Fin 18} (hx : x ∈ Gᶜ.neighborFinset 0) :
    (Finset.univ.filter fun j : Fin 5 ↦ x ∈ G.neighborFinset (w j).val ∩ Gᶜ.neighborFinset 0).card =
      (G.neighborFinset x ∩ G.neighborFinset 0).card := by
  let f (u : G.neighborFinset 0) :=
    if x ∈ G.neighborFinset u.val ∩ Gᶜ.neighborFinset 0 then 1 else 0
  rw [Finset.card_filter, w.sum_comp f, Finset.inter_comm, ← Finset.filter_mem_eq_inter,
    Finset.card_filter, ← Finset.sum_coe_sort (G.neighborFinset 0)]
  exact Finset.sum_congr rfl fun u _ ↦ by simp [f, hx, mem_neighborFinset, adj_comm G]

private lemma exists_c4_traces {G : SimpleGraph (Fin 18)} [DecidableRel G.Adj]
    (hG3 : G.CliqueFree 3) (hGc6 : Gᶜ.CliqueFree 6) :
    ∃ w : Fin 5 ≃ G.neighborFinset 0, let B := Gᶜ.neighborFinset 0
      let S : Fin 5 → Finset (Fin 18) := fun j ↦ G.neighborFinset (w j).val ∩ B
      (∀ j, (S j).card = 4) ∧ (∀ {i j}, i ≠ j → (S i ∩ S j).card ≤ 1) ∧
      (∀ k d, isDiag5 k d = true → S k ∩ S d = ∅) ∧
      (∀ a b, a ≠ b → isDiag5 a b = false → (S a ∩ S b).Nonempty) ∧
      (∀ x ∈ B, 1 ≤ (G.neighborFinset x ∩ G.neighborFinset 0).card ∧
        (G.neighborFinset x ∩ G.neighborFinset 0).card ≤ 2) := by
  have hreg := degree_eq_five_of_ramsey18 hG3 hGc6
  let z : Fin 18 := 0; let A := G.neighborFinset z; let B := Gᶜ.neighborFinset z
  have hAcard : A.card = 5 := by rw [card_neighborFinset_eq_degree, hreg z]
  have hBcard : B.card = 12 := by simp [B, card_neighborFinset_eq_degree, G.degree_compl, hreg z]
  have ha_bounds (x : Fin 18) (hx : x ∈ B) :
      1 ≤ (G.neighborFinset x ∩ A).card ∧ (G.neighborFinset x ∩ A).card ≤ 2 := by
    obtain ⟨hzx, hnadj⟩ := mem_compl_nbr hx
    have hle4 : (G.neighborFinset x ∩ B).card ≤ 4 := card_nbr_inter_compl_le_four hG3 hGc6 z x
    have hp : (G.neighborFinset x ∩ A).card + (G.neighborFinset x ∩ B).card = 5 := by
      simpa [hreg x] using neighborFinset_partition_at hnadj
    exact ⟨by omega, by simpa [Finset.inter_comm] using
      cn_le_two_of_ramsey18 hG3 hGc6 hzx.symm fun h ↦ hnadj h.symm⟩
  let w₀ : Fin 5 ≃ A := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hAcard])).symm
  let S₀ : Fin 5 → Finset (Fin 18) := fun j ↦ G.neighborFinset (w₀ j).val ∩ B
  have hS₀_card (j : Fin 5) : (S₀ j).card = 4 := by
    have h := Finset.card_erase_add_one
      ((G.mem_neighborFinset (w₀ j).val z).mpr ((G.mem_neighborFinset z _).mp (w₀ j).property).symm)
    rw [← neighborFinset_inter_compl_eq_erase hG3 (w₀ j).property, card_neighborFinset_eq_degree,
      hreg (w₀ j).val] at h; change (S₀ j).card + 1 = 5 at h; omega
  have hS₀_le1 {i j : Fin 5} (hij : i ≠ j) : (S₀ i ∩ S₀ j).card ≤ 1 := by
    have hw_ne : (w₀ i).val ≠ (w₀ j).val := fun h ↦ hij (w₀.injective (Subtype.ext h))
    have hle2 := cn_le_two_of_ramsey18 hG3 hGc6 hw_ne
      (isIndepSet_nbrFinset hG3 z (w₀ i).property (w₀ j).property hw_ne)
    have hsub : insert z (S₀ i ∩ S₀ j) ⊆
        G.neighborFinset (w₀ i).val ∩ G.neighborFinset (w₀ j).val :=
      Finset.insert_subset (Finset.mem_inter.mpr
        ⟨(G.mem_neighborFinset _ z).mpr ((G.mem_neighborFinset z _).mp (w₀ i).property).symm,
         (G.mem_neighborFinset _ z).mpr ((G.mem_neighborFinset z _).mp (w₀ j).property).symm⟩)
        fun y hy ↦ Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (Finset.mem_inter.mp hy).1).1,
          (Finset.mem_inter.mp (Finset.mem_inter.mp hy).2).1⟩
    have hcard := (Finset.card_le_card hsub).trans hle2
    have hz_not : z ∉ S₀ i ∩ S₀ j := fun h ↦
      (mem_compl_nbr (Finset.mem_inter.mp (Finset.mem_inter.mp h).1).2).1 rfl
    rw [Finset.card_insert_of_notMem hz_not] at hcard; omega
  have hno_two_disj {i₀ j₁ j₂ : Fin 5} (_ : j₁ ≠ i₀) (_ : j₂ ≠ i₀) (hj12 : j₁ ≠ j₂)
      (hemp1 : S₀ i₀ ∩ S₀ j₁ = ∅) (hemp2 : S₀ i₀ ∩ S₀ j₂ = ∅) : False := by
    have hne12 : (w₀ j₁).val ≠ (w₀ j₂).val := fun h ↦ hj12 (w₀.injective (Subtype.ext h))
    have hn_mem {j : Fin 5} : (w₀ j).val ∉ S₀ i₀ := fun h ↦
      (mem_compl_nbr (Finset.mem_inter.mp h).2).2 ((G.mem_neighborFinset z _).mp (w₀ j).property)
    have hn_adj {j : Fin 5} (he : S₀ i₀ ∩ S₀ j = ∅) : ∀ y ∈ S₀ i₀, ¬ G.Adj (w₀ j).val y :=
      fun y hy hadj ↦ Finset.notMem_empty y (he ▸ Finset.mem_inter.mpr ⟨hy,
        Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ y).mpr hadj, (Finset.mem_inter.mp hy).2⟩⟩)
    have hlt := card_insert₂_indep_lt hGc6 hne12
      (isIndepSet_nbrFinset hG3 z (w₀ j₁).property (w₀ j₂).property hne12)
      hn_mem hn_mem ((isIndepSet_nbrFinset hG3 (w₀ i₀).val).mono
      (Finset.coe_subset.mpr Finset.inter_subset_left)) (hn_adj hemp1) (hn_adj hemp2)
    rw [hS₀_card i₀] at hlt; omega
  let E : Finset (Fin 10) := Finset.univ.filter fun e ↦ S₀ (edge5 e).1 ∩ S₀ (edge5 e).2 = ∅
  have hE_card : E.card = 2 := by
    let F : Fin 18 → Finset (Fin 5) := fun x ↦ Finset.univ.filter fun j ↦ x ∈ S₀ j
    have hsum_F : ∑ x ∈ B, (F x).card = 20 := by
      have hr (j : Fin 5) : (S₀ j).card = ∑ x ∈ B, if x ∈ S₀ j then 1 else 0 := by
        rw [← Finset.card_filter]; congr 1; ext x; simp only [Finset.mem_filter]
        exact ⟨fun h ↦ ⟨(Finset.mem_inter.mp h).2, h⟩, fun h ↦ h.2⟩
      rw [Finset.sum_congr rfl fun x _ ↦ Finset.card_filter _ _, Finset.sum_comm,
        Finset.sum_congr rfl fun j _ ↦ (hr j).symm, Finset.sum_congr rfl fun j _ ↦ hS₀_card j]; rfl
    have hsum_e : ∑ e : Fin 10, (S₀ (edge5 e).1 ∩ S₀ (edge5 e).2).card = 8 := by
      have ht (e : Fin 10) : (S₀ (edge5 e).1 ∩ S₀ (edge5 e).2).card =
          ∑ x ∈ B, if (edge5 e).1 ∈ F x ∧ (edge5 e).2 ∈ F x then 1 else 0 := by
        rw [← Finset.card_filter]; congr 1; ext x
        simp only [Finset.mem_inter, Finset.mem_filter, F, Finset.mem_univ, true_and]
        exact ⟨fun h ↦ ⟨(Finset.mem_inter.mp h.1).2, h⟩, fun h ↦ h.2⟩
      have hsw : ∑ x ∈ B, ((∑ e : Fin 10,
          if (edge5 e).1 ∈ F x ∧ (edge5 e).2 ∈ F x then 1 else 0) + 1) = 20 := by
        rw [← hsum_F]; exact Finset.sum_congr rfl fun x hx ↦
          sum_edges_fin5 (F x) ((card_filter_traces_eq w₀ hx).symm ▸ (ha_bounds x hx).1)
            ((card_filter_traces_eq w₀ hx).symm ▸ (ha_bounds x hx).2)
      rw [Finset.sum_add_distrib, Finset.sum_const, hBcard, smul_eq_mul, ← Finset.sum_comm,
        ← Finset.sum_congr rfl fun e _ ↦ ht e] at hsw; omega
    have h10 : ∑ e : Fin 10, (S₀ (edge5 e).1 ∩ S₀ (edge5 e).2).card + E.card = 10 := by
      rw [Finset.card_filter, ← Finset.sum_add_distrib]
      refine (Finset.sum_congr (g := fun _ ↦ 1) rfl fun e _ ↦ ?_).trans (by simp)
      have := hS₀_le1 (edge5_ne e)
      rcases (S₀ (edge5 e).1 ∩ S₀ (edge5 e).2).eq_empty_or_nonempty with h | h
      · simp [h]
      · simp only [h.ne_empty, ↓reduceIte]; have := Finset.card_pos.mpr h; omega
    omega
  obtain ⟨e₁, e₂, he12, hE_eq⟩ := Finset.card_eq_two.mp hE_card
  have he_emp {e} (h : e ∈ E) : S₀ (edge5 e).1 ∩ S₀ (edge5 e).2 = ∅ := (Finset.mem_filter.mp h).2
  have he1 := he_emp (by simp [hE_eq] : e₁ ∈ E); have he2 := he_emp (by simp [hE_eq] : e₂ ∈ E)
  have he_disj : edge5Disj e₁ e₂ = true := by_contra fun hf ↦
    let ⟨i₀, j₁, j₂, hj10, hj20, hj12, hp1, hp2⟩ :=
      edge5_not_disj e₁ e₂ he12 (Bool.eq_false_iff.mpr hf)
    hno_two_disj hj10 hj20 hj12
      (by rcases hp1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact he1; rwa [Finset.inter_comm]])
      (by rcases hp2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact he2; rwa [Finset.inter_comm]])
  let σ : Fin 5 ≃ Fin 5 := Equiv.ofBijective (permFun e₁ e₂)
    (Finite.injective_iff_bijective.mp (permFun_inj e₁ e₂ he_disj))
  refine ⟨σ.trans w₀, fun j ↦ hS₀_card (σ j),
    fun hij ↦ hS₀_le1 (σ.injective.ne hij), fun k d hkd ↦ ?_, fun a b hab hnd ↦ ?_, ha_bounds⟩
  · obtain ⟨e, he_or, hme⟩ := permFun_diag e₁ e₂ he_disj k d hkd
    have he0 : S₀ (edge5 e).1 ∩ S₀ (edge5 e).2 = ∅ := he_or.elim (· ▸ he1) (· ▸ he2)
    simp only [matchEdge, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hme
    change S₀ (permFun e₁ e₂ k) ∩ S₀ (permFun e₁ e₂ d) = ∅
    rcases hme with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [rw [h1, h2, he0]; rw [h1, h2, Finset.inter_comm, he0]]
  · obtain ⟨e, he1', he2', hme⟩ := permFun_inter e₁ e₂ he_disj a b hab hnd
    have hemp : S₀ (edge5 e).1 ∩ S₀ (edge5 e).2 ≠ ∅ := fun h ↦
      (by simp [hE_eq, he1', he2'] : e ∉ E) (Finset.mem_filter.mpr ⟨Finset.mem_univ e, h⟩)
    simp only [matchEdge, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hme
    change (S₀ (permFun e₁ e₂ a) ∩ S₀ (permFun e₁ e₂ b)).Nonempty
    rcases hme with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      [rw [h1, h2]; rw [h1, h2, Finset.inter_comm]] <;> exact Finset.ne_empty_iff_nonempty.mp hemp

private lemma exists_induced_nonNbr_graph {G : SimpleGraph (Fin 18)}
    (hG3 : G.CliqueFree 3) (hGc6 : Gᶜ.CliqueFree 6) :
    ∃ H : SimpleGraph (Fin 12),
      H.CliqueFree 3 ∧ (∀ u : Fin 4, ∀ [DecidableRel H.Adj], H.degree ⟨u.val, by omega⟩ = 4) ∧
      (∀ y : Fin 8, ∀ [DecidableRel H.Adj], H.degree ⟨y.val + 4, by omega⟩ = 3) ∧
      (∀ j v₁ v₂, inSBool j v₁ = true → inSBool j v₂ = true → ¬ H.Adj v₁ v₂) ∧
      (∀ v j, ∀ [DecidableRel H.Adj], inSBool j v = false →
        1 ≤ (Finset.univ.filter fun w ↦ H.Adj v w ∧ inSBool j w = true).card ∧
          (Finset.univ.filter fun w ↦ H.Adj v w ∧ inSBool j w = true).card ≤ 2) := by
  classical
  have hreg := degree_eq_five_of_ramsey18 hG3 hGc6
  let z : Fin 18 := 0; let A := G.neighborFinset z; let B := Gᶜ.neighborFinset z
  have hBcard : B.card = 12 := by simp [B, card_neighborFinset_eq_degree, G.degree_compl, hreg z]
  obtain ⟨w, hS_card, hS_le1, hS_diag, hS_inter, ha_bounds⟩ := exists_c4_traces hG3 hGc6
  let S : Fin 5 → Finset (Fin 18) := fun j ↦ G.neighborFinset (w j).val ∩ B
  have hS_indep (j : Fin 5) : G.IsIndepSet (S j : Set (Fin 18)) :=
    (isIndepSet_nbrFinset hG3 (w j).val).mono (Finset.coe_subset.mpr Finset.inter_subset_left)
  have hex_x (v : Fin 12) : ∃ x ∈ B, ∀ j : Fin 5, (x ∈ S j) ↔ inSBool j v = true := by
    rcases inSBool_profile_cases v with ⟨k, d, hdk, hkd_diag, hprof⟩ | ⟨a, b, hab, hab_nd, hprof⟩
    · have hle3 : ∑ j ∈ Finset.univ.erase k, (S k ∩ S j).card ≤ 3 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hdk, Finset.mem_univ d⟩),
          hS_diag k d hkd_diag, Finset.card_empty, zero_add]
        exact (Finset.sum_le_sum fun j hj ↦ hS_le1
          (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)).symm).trans_eq
          (by simp [card_erase₂_fin5 k d hdk])
      obtain ⟨x, hxSk, hx_notU⟩ := Finset.exists_mem_notMem_of_card_lt_card
        (lt_of_le_of_lt (Finset.card_biUnion_le.trans hle3) (by rw [hS_card k]; omega))
      refine ⟨x, (Finset.mem_inter.mp hxSk).2, fun j ↦ ?_⟩; rw [hprof j, decide_eq_true_eq]
      exact ⟨fun hxj ↦ by_contra fun hjk ↦ hx_notU (Finset.mem_biUnion.mpr
        ⟨j, Finset.mem_erase.mpr ⟨hjk, Finset.mem_univ j⟩, Finset.mem_inter.mpr ⟨hxSk, hxj⟩⟩),
        fun h ↦ h ▸ hxSk⟩
    · obtain ⟨x, hx_ab⟩ := hS_inter a b hab hab_nd; obtain ⟨hxa, hxb⟩ := Finset.mem_inter.mp hx_ab
      have hyB : x ∈ B := (Finset.mem_inter.mp hxa).2; let Fx := Finset.univ.filter (x ∈ S ·)
      have hsub : ({a, b} : Finset (Fin 5)) ⊆ Fx := Finset.insert_subset
        (Finset.mem_filter.mpr ⟨Finset.mem_univ a, hxa⟩)
        (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hxb⟩))
      have hFx_eq : Fx = {a, b} := (Finset.eq_of_subset_of_card_le hsub
        (by rw [Finset.card_pair hab, card_filter_traces_eq w hyB]; exact (ha_bounds x hyB).2)).symm
      refine ⟨x, hyB, fun j ↦ ?_⟩; rw [hprof j, decide_eq_true_eq]
      simpa [Fx] using (by rw [hFx_eq] : j ∈ Fx ↔ j ∈ ({a, b} : Finset (Fin 5)))
  let φ (v : Fin 12) : Fin 18 := (hex_x v).choose
  have hφ_in_B (v) : φ v ∈ B := (hex_x v).choose_spec.1
  have hφ_S (v j) : φ v ∈ S j ↔ inSBool j v = true := (hex_x v).choose_spec.2 j
  have hφ_inj : Function.Injective φ := fun v₁ v₂ h ↦ by_contra fun hne ↦ by
    obtain ⟨j, hj⟩ := inSBool_sep v₁ v₂ hne
    exact hj (Bool.eq_iff_iff.mpr ((hφ_S v₁ j).symm.trans (h ▸ hφ_S v₂ j)))
  have hB_eq_map : Finset.univ.map ⟨φ, hφ_inj⟩ = B := Finset.eq_of_subset_of_card_le
    (fun _ hx ↦ let ⟨v, _, hv⟩ := Finset.mem_map.mp hx; hv ▸ hφ_in_B v)
    (by rw [Finset.card_map, Finset.card_univ, Fintype.card_fin, hBcard])
  have hB_filter (p : Fin 18 → Prop) [DecidablePred p] :
      (B.filter p).card = (Finset.univ.filter fun u : Fin 12 ↦ p (φ u)).card := by
    rw [← hB_eq_map, Finset.filter_map, Finset.card_map]; rfl
  let H : SimpleGraph (Fin 12) := G.comap φ
  have hH_deg (v : Fin 12) [DecidableRel H.Adj] :
      H.degree v + (Finset.univ.filter fun j : Fin 5 ↦ inSBool j v = true).card = 5 := by
    have hp : (G.neighborFinset (φ v) ∩ A).card + (G.neighborFinset (φ v) ∩ B).card = 5 := by
      simpa [hreg (φ v)] using neighborFinset_partition_at (mem_compl_nbr (hφ_in_B v)).2
    have hdB : (G.neighborFinset (φ v) ∩ B).card = H.degree v := by
      rw [Finset.inter_comm, ← Finset.filter_mem_eq_inter, hB_filter,
        ← card_neighborFinset_eq_degree]; congr 1; ext u; simp [mem_neighborFinset, H]
    have ha_v : (G.neighborFinset (φ v) ∩ A).card =
        (Finset.univ.filter fun j : Fin 5 ↦ inSBool j v = true).card := by
      rw [← card_filter_traces_eq w (hφ_in_B v)]; congr 1; ext j
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hφ_S v j
    omega
  refine ⟨H, hG3.comap ⟨⟨φ, fun h ↦ h⟩, hφ_inj⟩,
    fun u _ ↦ by have := hH_deg ⟨u.val, by omega⟩; have := inSBool_card_u u; omega,
    fun y _ ↦ by have := hH_deg ⟨y.val + 4, by omega⟩; have := inSBool_card_y y; omega,
    fun j v₁ v₂ h₁ h₂ ha ↦ hS_indep j ((hφ_S v₁ j).mpr h₁) ((hφ_S v₂ j).mpr h₂) (G.ne_of_adj ha) ha,
    ?_⟩
  intro v j _ hv_false; have hv_notS : φ v ∉ S j := fun h ↦
    Bool.false_ne_true (hv_false ▸ (hφ_S v j).mp h)
  have hvw_ne : φ v ≠ (w j).val := fun h ↦
    (mem_compl_nbr (hφ_in_B v)).2 (h ▸ (G.mem_neighborFinset z _).mp (w j).property)
  have hvw_nadj : ¬ G.Adj (φ v) (w j).val := fun h ↦
    hv_notS (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr h.symm, hφ_in_B v⟩)
  have hcard_inter : (Finset.univ.filter fun u : Fin 12 ↦ H.Adj v u ∧ inSBool j u = true).card =
      (G.neighborFinset (φ v) ∩ S j).card := by
    have heqB : G.neighborFinset (φ v) ∩ S j = B.filter fun x ↦ G.Adj (φ v) x ∧ x ∈ S j := by
      ext x; simp only [Finset.mem_inter, mem_neighborFinset, Finset.mem_filter]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨(Finset.mem_inter.mp h2).2, h1, h2⟩, fun ⟨_, h1, h2⟩ ↦ ⟨h1, h2⟩⟩
    rw [heqB, hB_filter]; congr 1; ext u; simp [H, hφ_S u j]
  rw [hcard_inter]; refine ⟨?_, (Finset.card_le_card fun x hx ↦ Finset.mem_inter.mpr
    ⟨(Finset.mem_inter.mp hx).1, (Finset.mem_inter.mp (Finset.mem_inter.mp hx).2).1⟩).trans
    (cn_le_two_of_ramsey18 hG3 hGc6 hvw_ne hvw_nadj)⟩
  by_contra! h0; have hemp : G.neighborFinset (φ v) ∩ S j = ∅ := Finset.card_eq_zero.mp (by omega)
  obtain ⟨hzv, hnadj_zv⟩ := mem_compl_nbr (hφ_in_B v)
  have hlt := card_insert₂_indep_lt hGc6 hzv hnadj_zv
    (fun h ↦ (mem_compl_nbr (Finset.mem_inter.mp h).2).1 rfl) hv_notS (hS_indep j)
    (fun y hy ↦ (mem_compl_nbr (Finset.mem_inter.mp hy).2).2)
    fun y hy hadj ↦ Finset.notMem_empty y (hemp ▸ Finset.mem_inter.mpr
      ⟨(G.mem_neighborFinset _ y).mpr hadj, hy⟩)
  rw [hS_card j] at hlt; omega

/-! ### 4. Step D: Finite Obstruction on `Fin 12` and Proof of `R(3, 6) ≤ 18` -/

private def yCand : Fin 4 → Fin 5 → Fin 12
  | 0, 0 => 5 | 0, 1 => 6 | 0, 2 => 7 | 0, 3 => 9 | 0, 4 => 10 | 1, 0 => 4 | 1, 1 => 6
  | 1, 2 => 7 | 1, 3 => 10 | 1, 4 => 11 | 2, 0 => 4 | 2, 1 => 5 | 2, 2 => 7 | 2, 3 => 8
  | 2, 4 => 11 | 3, 0 => 4 | 3, 1 => 5 | 3, 2 => 6 | 3, 3 => 8 | 3, 4 => 9

private def bit6 (adjU : Fin 64) (i : Fin 6) : Bool := (adjU.val / 2 ^ i.val) % 2 == 1

private def bit5 (m : Fin 32) (i : Fin 5) : Bool := (m.val / 2 ^ i.val) % 2 == 1

private def uAdjU (adjU : Fin 64) : Fin 4 → Fin 4 → Bool
  | 0, 1 | 1, 0 => bit6 adjU 0 | 0, 2 | 2, 0 => bit6 adjU 1 | 0, 3 | 3, 0 => bit6 adjU 2
  | 1, 2 | 2, 1 => bit6 adjU 3 | 1, 3 | 3, 1 => bit6 adjU 4 | 2, 3 | 3, 2 => bit6 adjU 5
  | _, _ => false

private def uAdjY (u : Fin 4) (m : Fin 32) (y : Fin 8) : Bool :=
  let v : Fin 12 := ⟨y.val + 4, by omega⟩; (bit5 m 0 && yCand u 0 == v) ||
  (bit5 m 1 && yCand u 1 == v) || (bit5 m 2 && yCand u 2 == v) ||
  (bit5 m 3 && yCand u 3 == v) || (bit5 m 4 && yCand u 4 == v)

private def uAdjV (adjU : Fin 64) (u : Fin 4) (m : Fin 32) (v : Fin 12) : Bool :=
  if h : v.val < 4 then uAdjU adjU u ⟨v.val, h⟩ else uAdjY u m ⟨v.val - 4, by omega⟩

private def uDeg (adjU : Fin 64) (u : Fin 4) (m : Fin 32) : ℕ :=
  ((List.finRange 12).filter (uAdjV adjU u m)).length

private def uDegInS (adjU : Fin 64) (u : Fin 4) (m : Fin 32) (j : Fin 5) : ℕ :=
  ((List.finRange 12).filter fun v ↦ uAdjV adjU u m v && inSBool j v).length

private def validMask (adjU : Fin 64) (u : Fin 4) (m : Fin 32) : Bool :=
  (uDeg adjU u m == 4) && (List.finRange 5).all fun j ↦
    (j.val == u.val) || (let d := uDegInS adjU u m j; 1 ≤ d && d ≤ 2)

private def uTriangleFree (adjU : Fin 64) : Bool :=
  !((uAdjU adjU 0 1 && uAdjU adjU 0 2 && uAdjU adjU 1 2) ||
    (uAdjU adjU 0 1 && uAdjU adjU 0 3 && uAdjU adjU 1 3) ||
    (uAdjU adjU 0 2 && uAdjU adjU 0 3 && uAdjU adjU 2 3) ||
    (uAdjU adjU 1 2 && uAdjU adjU 1 3 && uAdjU adjU 2 3))

private def shareY (u1 u2 : Fin 4) (m1 m2 : Fin 32) :=
  (List.finRange 8).any fun y ↦ uAdjY u1 m1 y && uAdjY u2 m2 y

private def shareS (v1 v2 : Fin 12) := (List.finRange 5).any fun j ↦ inSBool j v1 && inSBool j v2

private def yHasU (m0 m1 m2 m3 : Fin 32) (y : Fin 8) : Fin 4 → Bool
  | 0 => uAdjY 0 m0 y | 1 => uAdjY 1 m1 y | 2 => uAdjY 2 m2 y | 3 => uAdjY 3 m3 y

private def allowedPred (m0 m1 m2 m3 : Fin 32) (y y2 : Fin 8) : Bool :=
  (y != y2) && (!shareS ⟨y.val + 4, by omega⟩ ⟨y2.val + 4, by omega⟩) &&
  !((List.finRange 4).any fun u ↦ yHasU m0 m1 m2 m3 y u && yHasU m0 m1 m2 m3 y2 u)

private def checkYVert (m0 m1 m2 m3 : Fin 32) (y : Fin 8) : Bool :=
  let degU := ((List.finRange 4).filter (yHasU m0 m1 m2 m3 y)).length
  let need := 3 - degU; let allowed := (List.finRange 8).filter (allowedPred m0 m1 m2 m3 y)
  (degU ≤ 3) && (need ≤ allowed.length) && (List.finRange 5).all fun j ↦
    inSBool j ⟨y.val + 4, by omega⟩ ||
    let uCnt := ((List.finRange 4).filter fun u ↦
      yHasU m0 m1 m2 m3 y u && inSBool j ⟨u.val, by omega⟩).length
    let yCnt := (allowed.filter fun y2 ↦ inSBool j ⟨y2.val + 4, by omega⟩).length
    (uCnt ≤ 2) && (1 ≤ uCnt + yCnt) && (allowed.length != need || uCnt + yCnt ≤ 2)

private def checkYVerts (m0 m1 m2 m3 : Fin 32) := (List.finRange 8).all (checkYVert m0 m1 m2 m3)

private def cands (adjU : Fin 64) (u : Fin 4) := (List.finRange 32).filter (validMask adjU u)

private def checkStepD : Bool :=
  (List.finRange 64).any fun adjU ↦ uTriangleFree adjU &&
    (cands adjU 0).any fun m0 ↦ (cands adjU 1).any fun m1 ↦
      (!(uAdjU adjU 0 1 && shareY 0 1 m0 m1)) && (cands adjU 2).any fun m2 ↦
        (!(uAdjU adjU 0 2 && shareY 0 2 m0 m2)) && (!(uAdjU adjU 1 2 && shareY 1 2 m1 m2)) &&
        (cands adjU 3).any fun m3 ↦
          (!(uAdjU adjU 0 3 && shareY 0 3 m0 m3)) && (!(uAdjU adjU 1 3 && shareY 1 3 m1 m3)) &&
          (!(uAdjU adjU 2 3 && shareY 2 3 m2 m3)) && checkYVerts m0 m1 m2 m3

private theorem checkStepD_eq_false : checkStepD = false := by decide

private def pack6 (b0 b1 b2 b3 b4 b5 : Bool) : Fin 64 :=
  ⟨b0.toNat + 2 * b1.toNat + 4 * b2.toNat + 8 * b3.toNat + 16 * b4.toNat + 32 * b5.toNat, by
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> decide⟩

private lemma bit6_pack6 (b0 b1 b2 b3 b4 b5 : Bool) : let p := pack6 b0 b1 b2 b3 b4 b5
    bit6 p 0 = b0 ∧ bit6 p 1 = b1 ∧ bit6 p 2 = b2 ∧ bit6 p 3 = b3 ∧ bit6 p 4 = b4 ∧
      bit6 p 5 = b5 := by revert b0 b1 b2 b3 b4 b5; decide

private def pack5 (c0 c1 c2 c3 c4 : Bool) : Fin 32 :=
  ⟨c0.toNat + 2 * c1.toNat + 4 * c2.toNat + 8 * c3.toNat + 16 * c4.toNat, by
    cases c0 <;> cases c1 <;> cases c2 <;> cases c3 <;> cases c4 <;> decide⟩

private lemma bit5_pack5 (c0 c1 c2 c3 c4 : Bool) : let p := pack5 c0 c1 c2 c3 c4
    bit5 p 0 = c0 ∧ bit5 p 1 = c1 ∧ bit5 p 2 = c2 ∧ bit5 p 3 = c3 ∧ bit5 p 4 = c4 := by
  revert c0 c1 c2 c3 c4; decide

private lemma yCand_cases (u : Fin 4) (y : Fin 8) :
    (inSBool ⟨u.val, by omega⟩ ⟨u.val, by omega⟩ = true ∧
      inSBool ⟨u.val, by omega⟩ ⟨y.val + 4, by omega⟩ = true ∧
      ∀ i, (yCand u i == (⟨y.val + 4, by omega⟩ : Fin 12)) = false) ∨
    ∃ i, yCand u i = ⟨y.val + 4, by omega⟩ ∧
      ∀ i', (yCand u i' == (⟨y.val + 4, by omega⟩ : Fin 12)) = (i' == i) := by revert u y; decide

private lemma inSBool_u_false (u : Fin 4) (j : Fin 5) (h : j.val ≠ u.val) :
    inSBool j ⟨u.val, by omega⟩ = false := by revert u j h; decide

private lemma sum_fin12 (g : Fin 12 → ℕ) : ∑ v : Fin 12, g v =
    (g 0 + g 1 + g 2 + g 3) + (g 4 + g 5 + g 6 + g 7 + g 8 + g 9 + g 10 + g 11) := by
  rw [(by decide : (Finset.univ : Finset (Fin 12)) = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11})]
  (repeat rw [Finset.sum_insert (by decide)]); rw [Finset.sum_singleton]; omega

private lemma length_filter_finRange {n : ℕ} (p : Fin n → Bool) :
    ((List.finRange n).filter p).length = (Finset.univ.filter fun x : Fin n ↦ p x = true).card := by
  rw [← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter p)]; congr 1; ext; simp

private lemma card_fin12_split (S : Finset (Fin 12)) :
    S.card = (Finset.univ.filter fun u : Fin 4 ↦ (⟨u.val, by omega⟩ : Fin 12) ∈ S).card +
      (Finset.univ.filter fun y : Fin 8 ↦ (⟨y.val + 4, by omega⟩ : Fin 12) ∈ S).card := by
  rw [show S.card = ∑ v, if v ∈ S then 1 else 0 by rw [← Finset.card_filter]; congr 1; ext; simp,
    Finset.card_filter, Finset.card_filter, sum_fin12, Fin.sum_univ_four, Fin.sum_univ_eight]; rfl

private lemma checkYVerts_of_induced {H : SimpleGraph (Fin 12)} [DecidableRel H.Adj]
    (hH3 : H.CliqueFree 3) (hHdegY : ∀ y : Fin 8, H.degree ⟨y.val + 4, by omega⟩ = 3)
    (hHindS : ∀ j v₁ v₂, inSBool j v₁ = true → inSBool j v₂ = true → ¬ H.Adj v₁ v₂)
    (hHinterS : ∀ v j, inSBool j v = false →
      1 ≤ (Finset.univ.filter fun w ↦ H.Adj v w ∧ inSBool j w = true).card ∧
        (Finset.univ.filter fun w ↦ H.Adj v w ∧ inSBool j w = true).card ≤ 2)
    (m : Fin 4 → Fin 32) (huAdjY_eq : ∀ u y,
      uAdjY u (m u) y = decide (H.Adj ⟨u.val, by omega⟩ ⟨y.val + 4, by omega⟩)) :
    checkYVerts (m 0) (m 1) (m 2) (m 3) = true := by
  have hno_tri {a b c : Fin 12} (hab : H.Adj a b) (hac : H.Adj a c) : ¬ H.Adj b c :=
    fun hbc ↦ H.isIndepSet_neighborSet_of_triangleFree hH3 a hab hac hbc.ne hbc
  have hyHasU_eq (y' u) : yHasU (m 0) (m 1) (m 2) (m 3) y' u =
      decide (H.Adj ⟨y'.val + 4, by omega⟩ ⟨u.val, by omega⟩) := by
    fin_cases u <;> simp only [yHasU, huAdjY_eq, decide_eq_decide] <;> exact H.adj_comm _ _
  rw [checkYVerts, List.all_eq_true]; intro y _; let yv : Fin 12 := ⟨y.val + 4, by omega⟩
  let NU : Finset (Fin 4) := Finset.univ.filter fun u ↦ H.Adj yv ⟨u.val, by omega⟩
  let NY : Finset (Fin 8) := Finset.univ.filter fun y2 ↦ H.Adj yv ⟨y2.val + 4, by omega⟩
  have hdeg_split : NU.card + NY.card = 3 := by
    have h3 := hHdegY y; rw [← card_neighborFinset_eq_degree, card_fin12_split] at h3
    simpa [NU, NY, yv, mem_neighborFinset] using h3
  have hdegU_eq : ((List.finRange 4).filter (yHasU (m 0) (m 1) (m 2) (m 3) y)).length =
      NU.card := by rw [length_filter_finRange]; congr 1; ext u; simp [NU, yv, hyHasU_eq]
  let predA := allowedPred (m 0) (m 1) (m 2) (m 3) y; let AF := Finset.univ.filter (predA · = true)
  have hNY_sub_AF : NY ⊆ AF := fun y2 hy2 ↦ by
    have hadj : H.Adj yv ⟨y2.val + 4, by omega⟩ := (Finset.mem_filter.mp hy2).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ y2, ?_⟩
    have hne : (y != y2) = true := bne_iff_ne.mpr fun h ↦ hadj.ne (by subst h; rfl)
    have hnS : (!shareS yv ⟨y2.val + 4, by omega⟩) = true := by
      rw [Bool.not_eq_true', shareS, List.any_eq_false]; intro j _
      rw [Bool.not_eq_true, Bool.and_eq_false_iff]
      exact if h1 : inSBool j yv = true then Or.inr (Bool.eq_false_iff.mpr
        fun h2 ↦ hHindS j _ _ h1 h2 hadj) else Or.inl (Bool.eq_false_iff.mpr h1)
    have hnU : (!((List.finRange 4).any fun u ↦
        yHasU (m 0) (m 1) (m 2) (m 3) y u && yHasU (m 0) (m 1) (m 2) (m 3) y2 u)) = true := by
      rw [Bool.not_eq_true', List.any_eq_false]; intro u _
      rw [Bool.not_eq_true, hyHasU_eq, hyHasU_eq, Bool.and_eq_false_iff,
        decide_eq_false_iff_not, decide_eq_false_iff_not]
      exact if hyu : H.Adj yv ⟨u.val, by omega⟩ then Or.inr (hno_tri hadj hyu) else Or.inl hyu
    dsimp only [predA, allowedPred]; rw [hne, hnS, hnU]; rfl
  have hall_len : ((List.finRange 8).filter predA).length = AF.card := length_filter_finRange predA
  have hNY_le_AF := Finset.card_le_card hNY_sub_AF; rw [checkYVert]; dsimp only
  rw [Bool.and_eq_true, Bool.and_eq_true, List.all_eq_true, hdegU_eq, hall_len]
  refine ⟨⟨decide_eq_true (by omega), decide_eq_true (by omega)⟩, fun j _ ↦ ?_⟩
  by_cases hjyv : inSBool j yv = true
  · simp [hjyv, yv]
  · simp only [show inSBool j ⟨y.val + 4, by omega⟩ = false from Bool.eq_false_iff.mpr hjyv,
      Bool.false_or]
    obtain ⟨h1, h2⟩ := hHinterS yv j (Bool.eq_false_iff.mpr hjyv)
    let NUj := NU.filter fun u ↦ inSBool j ⟨u.val, by omega⟩ = true
    let NYj := NY.filter fun y2 ↦ inSBool j ⟨y2.val + 4, by omega⟩ = true
    let AFj := AF.filter fun y2 ↦ inSBool j ⟨y2.val + 4, by omega⟩ = true
    have hinter_split : (Finset.univ.filter fun w ↦ H.Adj yv w ∧ inSBool j w = true).card =
        NUj.card + NYj.card := by
      rw [card_fin12_split]; congr 1 <;> { congr 1; ext; simp [NUj, NYj, NU, NY, yv] }
    have huCnt_eq : ((List.finRange 4).filter fun u ↦
        yHasU (m 0) (m 1) (m 2) (m 3) y u && inSBool j ⟨u.val, by omega⟩).length = NUj.card := by
      rw [length_filter_finRange]; congr 1; ext u; simp [NUj, NU, yv, hyHasU_eq]
    have hyCnt_eq : (((List.finRange 8).filter predA).filter fun y2 ↦
        inSBool j ⟨y2.val + 4, by omega⟩).length = AFj.card := by
      rw [List.filter_filter, length_filter_finRange]; congr 1; ext y2
      simp only [Finset.mem_filter, AFj, AF, Finset.mem_univ, true_and, Bool.and_eq_true, and_comm]
    have hNYj_le : NYj.card ≤ AFj.card := Finset.card_le_card fun x hx ↦
      Finset.mem_filter.mpr ⟨hNY_sub_AF (Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2⟩
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, huCnt_eq, hyCnt_eq,
      show 3 - NU.card = NY.card by omega]
    refine ⟨⟨decide_eq_true (by omega), decide_eq_true (by omega)⟩, ?_⟩
    by_cases heq_af : AF.card = NY.card
    · have hNY_eq : NY = AF := Finset.eq_of_subset_of_card_le hNY_sub_AF (by omega)
      have hAFj_eq : AFj.card = NYj.card := by simp only [AFj, NYj, hNY_eq]
      exact Or.inr (decide_eq_true (by omega))
    · exact Or.inl heq_af

/-- **Kéry–Graver–Yackel upper bound `R(3, 6) ≤ 18`.** Every two-coloring of the edges of `K_{18}`
contains either a monochromatic triangle in the first color or a monochromatic `6`-clique in the
second color. -/
theorem cliqueRamsey_three_six_le : cliqueRamsey 3 6 ≤ 18 := by
  classical
  rw [cliqueRamsey_le_iff, isEdgeRamsey₂_iff]; intro C; by_contra hnot; rw [not_or] at hnot
  rcases hnot with ⟨hG3, hGc6⟩; rw [TopEdgeLabeling.labelGraph_one_eq_compl] at hGc6
  rw [← not_cliqueFree_iff_top_isContained, not_not] at hG3 hGc6
  obtain ⟨H, hH3, hHdegU, hHdegY, hHindS, hHinterS⟩ := exists_induced_nonNbr_graph hG3 hGc6
  have hno_tri {a b c : Fin 12} (hab : H.Adj a b) (hac : H.Adj a c) : ¬ H.Adj b c :=
    fun hbc ↦ H.isIndepSet_neighborSet_of_triangleFree hH3 a hab hac hbc.ne hbc
  let adjU : Fin 64 := pack6 (decide (H.Adj 0 1)) (decide (H.Adj 0 2)) (decide (H.Adj 0 3))
    (decide (H.Adj 1 2)) (decide (H.Adj 1 3)) (decide (H.Adj 2 3))
  obtain ⟨hb0, hb1, hb2, hb3, hb4, hb5⟩ := bit6_pack6 (decide (H.Adj 0 1)) (decide (H.Adj 0 2))
    (decide (H.Adj 0 3)) (decide (H.Adj 1 2)) (decide (H.Adj 1 3)) (decide (H.Adj 2 3))
  have huAdjU_eq (a b : Fin 4) :
      uAdjU adjU a b = decide (H.Adj ⟨a.val, by omega⟩ ⟨b.val, by omega⟩) := by
    fin_cases a <;> fin_cases b <;> simp [uAdjU, adjU, hb0, hb1, hb2, hb3, hb4, hb5,
      H.adj_comm 1 0, H.adj_comm 2 0, H.adj_comm 3 0, H.adj_comm 2 1, H.adj_comm 3 1,
      H.adj_comm 3 2]
  let m : Fin 4 → Fin 32 := fun u ↦ pack5 (decide (H.Adj ⟨u.val, by omega⟩ (yCand u 0)))
    (decide (H.Adj ⟨u.val, by omega⟩ (yCand u 1))) (decide (H.Adj ⟨u.val, by omega⟩ (yCand u 2)))
    (decide (H.Adj ⟨u.val, by omega⟩ (yCand u 3))) (decide (H.Adj ⟨u.val, by omega⟩ (yCand u 4)))
  have hbit5_m (u i) : bit5 (m u) i = decide (H.Adj ⟨u.val, by omega⟩ (yCand u i)) := by
    obtain ⟨hc0, hc1, hc2, hc3, hc4⟩ := bit5_pack5 (decide (H.Adj ⟨u.val, by omega⟩ (yCand u 0)))
      (decide (H.Adj ⟨u.val, by omega⟩ (yCand u 1))) (decide (H.Adj ⟨u.val, by omega⟩ (yCand u 2)))
      (decide (H.Adj ⟨u.val, by omega⟩ (yCand u 3))) (decide (H.Adj ⟨u.val, by omega⟩ (yCand u 4)))
    fin_cases i <;> assumption
  have huAdjY_eq (u : Fin 4) (y : Fin 8) :
      uAdjY u (m u) y = decide (H.Adj ⟨u.val, by omega⟩ ⟨y.val + 4, by omega⟩) := by
    rcases yCand_cases u y with ⟨huS, hyS, hall_false⟩ | ⟨i, hi_eq, hi_uniq⟩
    · simp [uAdjY, hall_false, hHindS _ _ _ huS hyS]
    · simp only [uAdjY, hi_uniq]; rw [← hi_eq]; fin_cases i <;> simp [hbit5_m]
  have huAdjV_eq (u : Fin 4) (v : Fin 12) :
      uAdjV adjU u (m u) v = decide (H.Adj ⟨u.val, by omega⟩ v) := by
    simp only [uAdjV]; split_ifs with hv; exacts [huAdjU_eq u ⟨v.val, hv⟩,
      by simpa [Nat.sub_add_cancel (Nat.le_of_not_lt hv)] using huAdjY_eq u ⟨v.val - 4, by omega⟩]
  have huTF : uTriangleFree adjU = true := by
    have ht (a b c : Fin 4) : (uAdjU adjU a b && uAdjU adjU a c && uAdjU adjU b c) = false :=
      Bool.eq_false_iff.mpr fun h ↦ by
        simp only [huAdjU_eq, Bool.and_eq_true, decide_eq_true_eq] at h
        exact hno_tri h.1.1 h.1.2 h.2
    simp [uTriangleFree, ht]
  have hm_mem (u : Fin 4) : m u ∈ cands adjU u := by
    refine List.mem_filter.mpr ⟨List.mem_finRange (m u), ?_⟩
    have huDeg_eq : uDeg adjU u (m u) = H.degree ⟨u.val, by omega⟩ := by
      rw [uDeg, length_filter_finRange, ← card_neighborFinset_eq_degree, neighborFinset_eq_filter]
      congr 1; ext v; simp [huAdjV_eq]
    have huDegInS_eq (j : Fin 5) : uDegInS adjU u (m u) j =
        (Finset.univ.filter fun w ↦ H.Adj ⟨u.val, by omega⟩ w ∧ inSBool j w = true).card := by
      rw [uDegInS, length_filter_finRange]; congr 1; ext v; simp [huAdjV_eq]
    rw [validMask, huDeg_eq, hHdegU u, beq_self_eq_true, Bool.true_and, List.all_eq_true]
    intro j _; by_cases hju : j.val = u.val <;> [simp [hju]; skip]
    obtain ⟨h1, h2⟩ := hHinterS ⟨u.val, by omega⟩ j (inSBool_u_false u j hju)
    simp [beq_false_of_ne hju, huDegInS_eq j, h1, h2]
  have hno_shareY (u₁ u₂ : Fin 4) :
      (!(uAdjU adjU u₁ u₂ && shareY u₁ u₂ (m u₁) (m u₂))) = true := by
    rw [Bool.not_eq_true', Bool.and_eq_false_iff]
    by_cases hadj : H.Adj ⟨u₁.val, by omega⟩ ⟨u₂.val, by omega⟩
    · refine Or.inr (List.any_eq_false.mpr fun y _ ↦ ?_)
      rw [Bool.not_eq_true, Bool.and_eq_false_iff, huAdjY_eq, huAdjY_eq,
        decide_eq_false_iff_not, decide_eq_false_iff_not]
      exact if hy1 : H.Adj ⟨u₁.val, by omega⟩ ⟨y.val + 4, by omega⟩
        then Or.inr (hno_tri hadj hy1) else Or.inl hy1
    · exact Or.inl (by rw [huAdjU_eq, decide_eq_false hadj])
  have hcheckY := checkYVerts_of_induced hH3 (fun y ↦ hHdegY y) hHindS (fun v j ↦ hHinterS v j)
    m huAdjY_eq
  have htrue : checkStepD = true := by
    rw [checkStepD, List.any_eq_true]; refine ⟨adjU, List.mem_finRange adjU, ?_⟩
    simp only [huTF, Bool.true_and, List.any_eq_true]; refine ⟨m 0, hm_mem 0, m 1, hm_mem 1, ?_⟩
    simp only [hno_shareY 0 1, Bool.true_and, List.any_eq_true]; refine ⟨m 2, hm_mem 2, ?_⟩
    simp only [hno_shareY 0 2, hno_shareY 1 2, Bool.true_and, List.any_eq_true]
    exact ⟨m 3, hm_mem 3, by simp [hno_shareY 0 3, hno_shareY 1 3, hno_shareY 2 3, hcheckY]⟩
  exact Bool.false_ne_true (checkStepD_eq_false.symm.trans htrue)

/-- Color-symmetry companion of `cliqueRamsey_three_six_le`: `cliqueRamsey 6 3 ≤ 18`. -/
theorem cliqueRamsey_six_three_le : cliqueRamsey 6 3 ≤ 18 := by
  rw [cliqueRamsey_comm]; exact cliqueRamsey_three_six_le

end SimpleGraph
