module

public import PaperLib.Combinatorics.TotalDomination.Basic

import PaperLib.Combinatorics.TotalDomination.CyclePath

/-!
# Cockayne–Dawes–Hedetniemi Upper Bounds for Total Domination

Reusable Layer-3 proofs of the classical upper bounds of Cockayne, Dawes, and Hedetniemi (1980)
for the total domination number $\gamma_t(G)$ in terms of vertex count $n = |V(G)|$ and maximum
degree $\Delta(G)$, together with the connected regular rigidity corollary and nontrivial sharpness
and counterexample witnesses:

- $\gamma_t(G) \le n - \Delta(G) + 1$ for every finite graph $G$ with no isolated vertices;
- $\gamma_t(G) \le n - \Delta(G)$ for every connected graph $G$ with $\Delta(G) < n - 1$;
- if $G$ is connected, $k$-regular, and $\gamma_t(G) = n - k + 1$, then $G = \top$.

## Main declarations

- `SimpleGraph.HasNoIsolatedVertices.totalDominationNumber_le_card_sub_maxDegree_add_one`:
  Cockayne–Dawes–Hedetniemi bound $\gamma_t(G) \le n - \Delta(G) + 1$ without isolated vertices.
- `SimpleGraph.Connected.totalDominationNumber_le_card_sub_maxDegree`:
  strengthened bound $\gamma_t(G) \le n - \Delta(G)$ for connected graphs with $\Delta(G) < n - 1$.
- `SimpleGraph.Connected.card_sub_one_le_maxDegree_of_totalDominationNumber_eq`:
  every connected isolate-free graph attaining $\gamma_t(G) = n - \Delta(G) + 1$ satisfies
  $\Delta(G) \ge n - 1$.
- `SimpleGraph.IsRegularOfDegree.eq_top_of_totalDominationNumber_eq`:
  connected regular rigidity characterization ($G = \top$).
- `SimpleGraph.starGraph_fin_four_attains_theorem_A`,
  `SimpleGraph.cycleGraph_five_attains_theorem_B`,
  `SimpleGraph.not_card_sub_one_le_maxDegree_of_disconnected`: sharpness and hypothesis-necessity
  witnesses.

## References

* Maryam Atapour, Nasrin Soltankhah, *On total dominating sets in graphs*, arXiv:0810.4667
  (2008) (source licensed under CC-PDDC).
-/

@[expose] public section

namespace SimpleGraph

open PaperLib.SimpleGraph

section CockayneBounds

variable {V : Type*} [Fintype V]

private lemma cdh_subset_of_nonempty_isolated {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.HasNoIsolatedVertices) (x : V) (A : Finset V)
    (hmemA : ∀ {z : V}, z ∈ A ↔
      z ≠ x ∧ ¬ G.Adj x z ∧ G.neighborFinset z ⊆ G.neighborFinset x)
    (hAne : A.Nonempty) :
    ∃ S : Finset V,
      IsTotalDominatingSet G (S : Set V) ∧ S.card ≤ Fintype.card V - G.degree x := by
  classical
  let nbr : V → V := fun z ↦ Classical.choose (hG z)
  have hnbr_adj : ∀ z, G.Adj z (nbr z) := fun z ↦ Classical.choose_spec (hG z)
  let W : Finset V := A.image nbr
  have hW_sub : W ⊆ G.neighborFinset x := by
    intro w hw
    obtain ⟨z, hzA, rfl⟩ := Finset.mem_image.mp hw
    exact (hmemA.mp hzA).2.2 ((mem_neighborFinset G z _).mpr (hnbr_adj z))
  have hWne : W.Nonempty := hAne.image nbr
  let S : Finset V := (Finset.univ \ (G.neighborFinset x ∪ A)) ∪ W
  have hdisj : Disjoint (G.neighborFinset x) A := by
    rw [Finset.disjoint_left]
    intro z hzx hzA
    exact (hmemA.mp hzA).2.1 ((mem_neighborFinset G x z).mp hzx)
  have hx_not_union : x ∉ G.neighborFinset x ∪ A := by
    simp only [Finset.mem_union, mem_neighborFinset, hmemA, ne_eq, not_true_eq_false, false_and,
      or_false]
    exact G.irrefl
  have hxS : x ∈ S :=
    Finset.mem_union_left W (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx_not_union⟩)
  have hS_dom : IsTotalDominatingSet G (S : Set V) := by
    intro v
    by_cases hvx : v = x
    · subst hvx
      obtain ⟨w, hwW⟩ := hWne
      exact ⟨w, Finset.mem_coe.mpr (Finset.mem_union_right _ hwW),
        (mem_neighborFinset G v w).mp (hW_sub hwW)⟩
    · by_cases hvN : v ∈ G.neighborFinset x
      · exact ⟨x, Finset.mem_coe.mpr hxS, ((mem_neighborFinset G x v).mp hvN).symm⟩
      · by_cases hvA : v ∈ A
        · exact ⟨nbr v, Finset.mem_coe.mpr (Finset.mem_union_right _
            (Finset.mem_image_of_mem nbr hvA)), hnbr_adj v⟩
        · have hnot_sub : ¬ (G.neighborFinset v ⊆ G.neighborFinset x) := by
            intro hsub
            exact hvA (hmemA.mpr ⟨hvx, fun hadj ↦ hvN ((mem_neighborFinset G x v).mpr hadj), hsub⟩)
          obtain ⟨w, hwv, hwx⟩ := Finset.not_subset.mp hnot_sub
          have hwA : w ∉ A := fun hwA ↦
            hvN ((hmemA.mp hwA).2.2 ((mem_neighborFinset G w v).mpr
              ((mem_neighborFinset G v w).mp hwv).symm))
          have hwS : w ∈ S := Finset.mem_union_left W
            (Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, by simp [hwx, hwA]⟩)
          exact ⟨w, Finset.mem_coe.mpr hwS, (mem_neighborFinset G v w).mp hwv⟩
  have hcard : S.card ≤ Fintype.card V - G.degree x := by
    have hcard_union : (G.neighborFinset x ∪ A).card = G.degree x + A.card := by
      rw [Finset.card_union_of_disjoint hdisj, card_neighborFinset_eq_degree]
    have hcard_sdiff :
        (Finset.univ \ (G.neighborFinset x ∪ A)).card = Fintype.card V - (G.degree x + A.card) := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hcard_union]
    have hW_card : W.card ≤ A.card := Finset.card_image_le
    calc S.card
        ≤ (Finset.univ \ (G.neighborFinset x ∪ A)).card + W.card := Finset.card_union_le _ _
      _ = Fintype.card V - (G.degree x + A.card) + W.card := by rw [hcard_sdiff]
      _ ≤ Fintype.card V - G.degree x := by
          have hle : G.degree x + A.card ≤ Fintype.card V := by
            rw [← hcard_union]; exact Finset.card_le_univ _
          omega
  exact ⟨S, hS_dom, hcard⟩

/-- **Cockayne–Dawes–Hedetniemi isolate-free upper bound**: every finite simple graph with no
isolated vertices satisfies $\gamma_t(G) \le |V(G)| - \Delta(G) + 1$. -/
theorem HasNoIsolatedVertices.totalDominationNumber_le_card_sub_maxDegree_add_one
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.HasNoIsolatedVertices) :
    totalDominationNumber G ≤ Fintype.card V - G.maxDegree + 1 := by
  classical
  cases isEmpty_or_nonempty V
  · simp
  obtain ⟨x, hx⟩ := G.exists_maximal_degree_vertex
  let A : Finset V := Finset.univ.filter fun z ↦
    z ≠ x ∧ ¬ G.Adj x z ∧ G.neighborFinset z ⊆ G.neighborFinset x
  by_cases hAne : A.Nonempty
  · obtain ⟨S, hS, hcard⟩ := cdh_subset_of_nonempty_isolated hG x A
      (fun {z} ↦ by simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]) hAne
    exact (totalDominationNumber_le_of_isTotalDominatingSet hS).trans (by rw [hx]; omega)
  · rw [Finset.not_nonempty_iff_eq_empty] at hAne
    obtain ⟨u, hu⟩ := hG x
    let S : Finset V := insert u (Finset.univ \ G.neighborFinset x)
    have hS_dom : IsTotalDominatingSet G (S : Set V) := by
      intro v
      by_cases hvx : v = x
      · subst hvx; exact ⟨u, Finset.mem_coe.mpr (Finset.mem_insert_self u _), hu⟩
      · by_cases hvN : v ∈ G.neighborFinset x
        · have hxS : x ∈ S := Finset.mem_insert_of_mem
            (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, by simp⟩)
          exact ⟨x, Finset.mem_coe.mpr hxS, ((mem_neighborFinset G x v).mp hvN).symm⟩
        · have hvA : v ∉ A := by rw [hAne]; exact Finset.notMem_empty v
          have hnot_sub : ¬ (G.neighborFinset v ⊆ G.neighborFinset x) := fun hsub ↦
            hvA (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hvx,
              fun hadj ↦ hvN ((mem_neighborFinset G x v).mpr hadj), hsub⟩)
          obtain ⟨w, hwv, hwx⟩ := Finset.not_subset.mp hnot_sub
          have hwS : w ∈ S := Finset.mem_insert_of_mem
            (Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hwx⟩)
          exact ⟨w, Finset.mem_coe.mpr hwS, (mem_neighborFinset G v w).mp hwv⟩
    have hcard : S.card ≤ Fintype.card V - G.maxDegree + 1 := by
      have hle : S.card ≤ (Finset.univ \ G.neighborFinset x).card + 1 := Finset.card_insert_le _ _
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        card_neighborFinset_eq_degree, ← hx] at hle
      exact hle
    exact (totalDominationNumber_le_of_isTotalDominatingSet hS_dom).trans hcard

private lemma cdh_connected_of_exists_disjoint {G : SimpleGraph V} [DecidableEq V]
    [DecidableRel G.Adj] {x u v z : V} {B : Finset V}
    (hB : ∀ {w : V}, w ∈ B ↔ w ≠ x ∧ w ∉ G.neighborFinset x)
    (hnotA : ∀ w : V, w ≠ x → ¬ G.Adj x w →
      ∃ y ∈ G.neighborFinset w, y ∉ G.neighborFinset x)
    (huN : u ∈ G.neighborFinset x) (huv : G.Adj u v) (hvB : v ∈ B)
    (hzB : z ∈ B) (hzv : z ≠ v) (hz_sub : G.neighborFinset z ∩ B ⊆ {v})
    (hz_disj : G.neighborFinset z ∩ G.neighborFinset x = ∅) :
    ∃ S : Finset V,
      IsTotalDominatingSet G (S : Set V) ∧ S.card ≤ Fintype.card V - G.degree x := by
  have hv_not_Nx : v ∉ G.neighborFinset x := (hB.mp hvB).2
  have hzx : z ≠ x := (hB.mp hzB).1
  have hz_not_Nx : z ∉ G.neighborFinset x := (hB.mp hzB).2
  have hxz : ¬ G.Adj x z := fun h ↦ hz_not_Nx ((mem_neighborFinset G x z).mpr h)
  have hz_nbr : ∀ w : V, G.Adj z w → w = v := fun w hzw ↦ by
    have hw_not_x : w ≠ x := fun h ↦ hxz (h ▸ hzw.symm)
    have hw_not_Nx : w ∉ G.neighborFinset x := fun hwN ↦
      (Finset.eq_empty_iff_forall_notMem.mp hz_disj w)
        (Finset.mem_inter.mpr ⟨(mem_neighborFinset G z w).mpr hzw, hwN⟩)
    exact Finset.mem_singleton.mp
      (hz_sub (Finset.mem_inter.mpr ⟨(mem_neighborFinset G z w).mpr hzw,
        hB.mpr ⟨hw_not_x, hw_not_Nx⟩⟩))
  let S : Finset V := insert u (Finset.univ \ insert z (G.neighborFinset x))
  have hS_dom : IsTotalDominatingSet G (S : Set V) := by
    intro y
    by_cases hyx : y = x
    · subst hyx
      exact ⟨u, Finset.mem_coe.mpr (Finset.mem_insert_self u _), (mem_neighborFinset G y u).mp huN⟩
    · by_cases hyN : y ∈ G.neighborFinset x
      · have hxS : x ∈ S := Finset.mem_insert_of_mem
          (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, by simp [hzx.symm]⟩)
        exact ⟨x, Finset.mem_coe.mpr hxS, ((mem_neighborFinset G x y).mp hyN).symm⟩
      · by_cases hyz : y = z
        · subst hyz
          have hvS : v ∈ S := Finset.mem_insert_of_mem
            (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, by simp [hzv.symm, hv_not_Nx]⟩)
          obtain ⟨w, hwz, _⟩ := hnotA y hzx hxz
          have hwv : w = v := hz_nbr w ((mem_neighborFinset G y w).mp hwz)
          exact ⟨v, Finset.mem_coe.mpr hvS, hwv ▸ (mem_neighborFinset G y w).mp hwz⟩
        · by_cases hyv : y = v
          · subst hyv
            exact ⟨u, Finset.mem_coe.mpr (Finset.mem_insert_self u _), huv.symm⟩
          · obtain ⟨w, hyw, hwNx⟩ := hnotA y hyx fun h ↦ hyN ((mem_neighborFinset G x y).mpr h)
            have hadj_yw : G.Adj y w := (mem_neighborFinset G y w).mp hyw
            have hwz : w ≠ z := fun h ↦ hyv (hz_nbr y (h ▸ hadj_yw.symm))
            have hwS : w ∈ S := Finset.mem_insert_of_mem
              (Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, by simp [hwz, hwNx]⟩)
            exact ⟨w, Finset.mem_coe.mpr hwS, hadj_yw⟩
  have hcard : S.card ≤ Fintype.card V - G.degree x := by
    have hle : S.card ≤ (Finset.univ \ insert z (G.neighborFinset x)).card + 1 :=
      Finset.card_insert_le _ _
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Finset.card_insert_of_notMem hz_not_Nx, card_neighborFinset_eq_degree] at hle
    have hlt_deg : G.degree x + 1 ≤ Fintype.card V := G.degree_lt_card_verts x
    omega
  exact ⟨S, hS_dom, hcard⟩

private lemma cdh_connected_of_forall_inter_nonempty {G : SimpleGraph V} [DecidableEq V]
    [DecidableRel G.Adj] {x u v : V} {B Z : Finset V}
    (hB : ∀ {w : V}, w ∈ B ↔ w ≠ x ∧ w ∉ G.neighborFinset x)
    (hZ : ∀ {w : V}, w ∈ Z ↔ w ∈ B ∧ w ≠ v ∧ G.neighborFinset w ∩ B ⊆ {v})
    (huN : u ∈ G.neighborFinset x) (huv : G.Adj u v) (hvB : v ∈ B)
    (hex : ∀ z ∈ Z, (G.neighborFinset z ∩ G.neighborFinset x).Nonempty) :
    ∃ S : Finset V,
      IsTotalDominatingSet G (S : Set V) ∧ S.card ≤ Fintype.card V - G.degree x := by
  classical
  have hv_ne_x : v ≠ x := (hB.mp hvB).1
  let W : Finset V :=
    insert u (Z.image fun z ↦ if hz : z ∈ Z then Classical.choose (hex z hz) else u)
  have hZ_sub_B : Z ⊆ B := fun w hw ↦ (hZ.mp hw).1
  have hivZ_sub_B : insert v Z ⊆ B := Finset.insert_subset_iff.mpr ⟨hvB, hZ_sub_B⟩
  have hdisj : Disjoint (G.neighborFinset x) (insert v Z) := by
    rw [Finset.disjoint_left]
    intro w hwN hwZ
    exact (hB.mp (hivZ_sub_B hwZ)).2 hwN
  let S : Finset V := (Finset.univ \ (G.neighborFinset x ∪ insert v Z)) ∪ W
  have hS_dom : IsTotalDominatingSet G (S : Set V) := by
    intro y
    by_cases hyx : y = x
    · subst hyx
      exact ⟨u, Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_insert_self u _)),
        (mem_neighborFinset G y u).mp huN⟩
    · by_cases hyN : y ∈ G.neighborFinset x
      · have hx_not : x ∉ G.neighborFinset x ∪ insert v Z := by
          simp only [Finset.mem_union, Finset.mem_insert, not_or]
          exact ⟨G.notMem_neighborFinset_self x, hv_ne_x.symm,
            fun hxZ ↦ (hB.mp (hZ_sub_B hxZ)).1 rfl⟩
        have hxS : x ∈ S :=
          Finset.mem_union_left W (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx_not⟩)
        exact ⟨x, Finset.mem_coe.mpr hxS, ((mem_neighborFinset G x y).mp hyN).symm⟩
      · by_cases hyv : y = v
        · subst hyv
          exact ⟨u, Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_insert_self u _)),
            huv.symm⟩
        · by_cases hyZ : y ∈ Z
          · let w := Classical.choose (hex y hyZ)
            have hw_spec := Finset.mem_inter.mp (Classical.choose_spec (hex y hyZ))
            have hwW : w ∈ W := Finset.mem_insert_of_mem
              (Finset.mem_image.mpr ⟨y, hyZ, by simp [w, hyZ]⟩)
            exact ⟨w, Finset.mem_coe.mpr (Finset.mem_union_right _ hwW),
              (mem_neighborFinset G y w).mp hw_spec.1⟩
          · have hyB : y ∈ B := hB.mpr ⟨hyx, hyN⟩
            have hnot_sub : ¬ (G.neighborFinset y ∩ B ⊆ {v}) := fun hsub ↦
              hyZ (hZ.mpr ⟨hyB, hyv, hsub⟩)
            obtain ⟨w, hw_inter, hwv⟩ := Finset.not_subset.mp hnot_sub
            rw [Finset.mem_inter] at hw_inter
            rw [Finset.mem_singleton] at hwv
            have hw_not_Nx : w ∉ G.neighborFinset x := (hB.mp hw_inter.2).2
            have hw_not_Z : w ∉ Z := fun hwZ ↦ by
              have hsub := (hZ.mp hwZ).2.2
              have hy_in : y ∈ G.neighborFinset w ∩ B :=
                Finset.mem_inter.mpr
                  ⟨(mem_neighborFinset G w y).mpr
                    ((mem_neighborFinset G y w).mp hw_inter.1).symm, hyB⟩
              exact hyv (Finset.mem_singleton.mp (hsub hy_in))
            have hwS : w ∈ S := Finset.mem_union_left W
              (Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, by simp [hw_not_Nx, hwv, hw_not_Z]⟩)
            exact ⟨w, Finset.mem_coe.mpr hwS, (mem_neighborFinset G y w).mp hw_inter.1⟩
  have hcard : S.card ≤ Fintype.card V - G.degree x := by
    have hv_not_Z : v ∉ Z := fun h ↦ (hZ.mp h).2.1 rfl
    have hW_card : W.card ≤ 1 + Z.card := by
      have h1 : W.card ≤ (Z.image _).card + 1 := Finset.card_insert_le _ _
      have h2 : (Z.image fun z ↦ if hz : z ∈ Z then Classical.choose (hex z hz) else u).card ≤
          Z.card := Finset.card_image_le
      omega
    have h_union_card : (G.neighborFinset x ∪ insert v Z).card = G.degree x + (1 + Z.card) := by
      rw [Finset.card_union_of_disjoint hdisj, card_neighborFinset_eq_degree,
        Finset.card_insert_of_notMem hv_not_Z]
      omega
    have h_sdiff :
        (Finset.univ \ (G.neighborFinset x ∪ insert v Z)).card =
          Fintype.card V - (G.degree x + (1 + Z.card)) := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, h_union_card]
    calc S.card
        ≤ (Finset.univ \ (G.neighborFinset x ∪ insert v Z)).card + W.card :=
          Finset.card_union_le _ _
      _ ≤ (Fintype.card V - (G.degree x + (1 + Z.card))) + (1 + Z.card) := by
          rw [h_sdiff]; exact Nat.add_le_add_left hW_card _
      _ = Fintype.card V - G.degree x := by
          have h_union_le : G.degree x + (1 + Z.card) ≤ Fintype.card V := by
            rw [← h_union_card]; exact Finset.card_le_univ _
          omega
  exact ⟨S, hS_dom, hcard⟩

/-- **Cockayne–Dawes–Hedetniemi strengthened bound**: every finite connected simple
graph with $\Delta(G) < |V(G)| - 1$ satisfies $\gamma_t(G) \le |V(G)| - \Delta(G)$. -/
theorem Connected.totalDominationNumber_le_card_sub_maxDegree
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    (hlt : G.maxDegree < Fintype.card V - 1) :
    totalDominationNumber G ≤ Fintype.card V - G.maxDegree := by
  classical
  have : Nonempty V := hconn.nonempty
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hG : G.HasNoIsolatedVertices :=
    PaperLib.SimpleGraph.HasNoIsolatedVertices.connected hconn
  obtain ⟨x, hx⟩ := G.exists_maximal_degree_vertex
  let A : Finset V := Finset.univ.filter fun z ↦
    z ≠ x ∧ ¬ G.Adj x z ∧ G.neighborFinset z ⊆ G.neighborFinset x
  by_cases hAne : A.Nonempty
  · obtain ⟨S, hS, hcard⟩ := cdh_subset_of_nonempty_isolated hG x A
      (fun {z} ↦ by simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]) hAne
    exact (totalDominationNumber_le_of_isTotalDominatingSet hS).trans (by rw [hx]; omega)
  · rw [Finset.not_nonempty_iff_eq_empty] at hAne
    have hnotA : ∀ z : V, z ≠ x → ¬ G.Adj x z →
        ∃ w ∈ G.neighborFinset z, w ∉ G.neighborFinset x := fun z hzx hadj ↦ by
      have hzA : z ∉ A := by rw [hAne]; exact Finset.notMem_empty z
      have hnsub : ¬ (G.neighborFinset z ⊆ G.neighborFinset x) := fun hsub ↦
        hzA (Finset.mem_filter.mpr ⟨Finset.mem_univ z, hzx, hadj, hsub⟩)
      exact Finset.not_subset.mp hnsub
    let B : Finset V := Finset.univ \ insert x (G.neighborFinset x)
    have hB : ∀ {w : V}, w ∈ B ↔ w ≠ x ∧ w ∉ G.neighborFinset x := fun {w} ↦ by
      simp [B]
    have hBne : B.Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        Finset.card_insert_of_notMem (G.notMem_neighborFinset_self x),
        card_neighborFinset_eq_degree, ← hx]
      omega
    obtain ⟨b₀, hb₀⟩ := hBne
    obtain ⟨p⟩ := hconn x b₀
    obtain ⟨d, -, hdu, hdv⟩ := p.exists_boundary_dart (insert x (G.neighborFinset x) : Set V)
      (by simp) (by simpa [B] using hb₀)
    set u : V := d.fst
    set v : V := d.snd
    have huv : G.Adj u v := d.adj
    have huN : u ∈ G.neighborFinset x := by
      rcases (by simpa using hdu : u = x ∨ u ∈ G.neighborFinset x) with rfl | huN
      · exfalso
        exact hdv (Set.mem_insert_of_mem _
          (Finset.mem_coe.mpr ((mem_neighborFinset G u v).mpr huv)))
      · exact huN
    have hvB : v ∈ B := by simpa [B] using hdv
    let Z : Finset V := B.filter fun z ↦ z ≠ v ∧ G.neighborFinset z ∩ B ⊆ {v}
    have hZ : ∀ {w : V}, w ∈ Z ↔ w ∈ B ∧ w ≠ v ∧ G.neighborFinset w ∩ B ⊆ {v} := fun {w} ↦ by
      simp only [Z, Finset.mem_filter]
    by_cases hex : ∃ z ∈ Z, G.neighborFinset z ∩ G.neighborFinset x = ∅
    · obtain ⟨z, hzZ, hz_disj⟩ := hex
      obtain ⟨hzB, hzv, hz_sub⟩ := hZ.mp hzZ
      obtain ⟨S, hS, hcard⟩ :=
        cdh_connected_of_exists_disjoint hB hnotA huN huv hvB hzB hzv hz_sub hz_disj
      exact (totalDominationNumber_le_of_isTotalDominatingSet hS).trans (by rw [hx]; exact hcard)
    · push Not at hex
      obtain ⟨S, hS, hcard⟩ :=
        cdh_connected_of_forall_inter_nonempty hB hZ huN huv hvB hex
      exact (totalDominationNumber_le_of_isTotalDominatingSet hS).trans (by rw [hx]; exact hcard)

/-- Every connected isolate-free graph attaining $\gamma_t(G) = n - \Delta(G) + 1$ has
$\Delta(G) \ge n - 1$. -/
theorem Connected.card_sub_one_le_maxDegree_of_totalDominationNumber_eq
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    (heq : totalDominationNumber G = Fintype.card V - G.maxDegree + 1) :
    Fintype.card V - 1 ≤ G.maxDegree := by
  by_contra! hlt
  have hle := hconn.totalDominationNumber_le_card_sub_maxDegree hlt
  omega

/-- Every connected $k$-regular graph with $\gamma_t(G) = n - k + 1$ is complete. -/
theorem IsRegularOfDegree.eq_top_of_totalDominationNumber_eq
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hconn : G.Connected)
    (hreg : G.IsRegularOfDegree k) (heq : totalDominationNumber G = Fintype.card V - k + 1) :
    G = ⊤ := by
  have : Nonempty V := hconn.nonempty
  have hmax : G.maxDegree = k := hreg.maxDegree_eq
  have hge := hconn.card_sub_one_le_maxDegree_of_totalDominationNumber_eq (hmax.symm ▸ heq)
  have hle := G.maxDegree_lt_card_verts
  rw [hmax] at hge hle
  have hk_eq : k = Fintype.card V - 1 := by omega
  ext u v
  refine ⟨Adj.ne, fun huv ↦ ?_⟩
  have hdeg : G.degree u = Fintype.card V - 1 := (hreg u).trans hk_eq
  exact (G.degree_eq_card_sub_one u).mp hdeg huv

end CockayneBounds

/-! ### 2. Sharpness and Connectedness Witnesses -/

section Witnesses

/-- $K_{1,3}$ attains equality in the isolate-free upper bound:
$\gamma_t(K_{1,3}) = 4 - \Delta(K_{1,3}) + 1 = 2$. -/
theorem starGraph_fin_four_attains_theorem_A :
    let G : SimpleGraph (Fin 4) := starGraph 0
    G.HasNoIsolatedVertices ∧ totalDominationNumber G = Fintype.card (Fin 4) - G.maxDegree + 1 := by
  intro G
  have hiso : G.HasNoIsolatedVertices := PaperLib.SimpleGraph.HasNoIsolatedVertices.starGraph 0
  have htd : totalDominationNumber G = 2 := totalDominationNumber_starGraph 0
  have hmax : G.maxDegree = 3 := by
    refine le_antisymm (maxDegree_le_of_forall_degree_le _ _ fun v ↦ ?_)
      (by simpa [G, degree_starGraph_center] using G.degree_le_maxDegree 0)
    by_cases hv : v = 0
    · subst hv; simp [G, degree_starGraph_center]
    · simp [G, degree_starGraph_of_ne_center hv]
  exact ⟨hiso, by simp [htd, hmax]⟩

/-- $C_5$ attains equality in the connected upper bound:
$\gamma_t(C_5) = 5 - \Delta(C_5) = 3$. -/
theorem cycleGraph_five_attains_theorem_B :
    (cycleGraph 5).Connected ∧ (cycleGraph 5).maxDegree < Fintype.card (Fin 5) - 1 ∧
      totalDominationNumber (cycleGraph 5) = Fintype.card (Fin 5) - (cycleGraph 5).maxDegree := by
  have hmax : (cycleGraph 5).maxDegree = 2 := by
    have hreg : (cycleGraph 5).IsRegularOfDegree 2 := fun _ ↦ cycleGraph_degree_three_le
    exact hreg.maxDegree_eq
  exact ⟨connected_cycleGraph_add_one, by simp [hmax],
    by simp [totalDominationNumber_cycleGraph_five, hmax]⟩

private lemma degree_eq_card_filter {W : Type*} [Fintype W] (G : SimpleGraph W)
    [DecidableRel G.Adj] (v : W) [Fintype (G.neighborSet v)] :
    G.degree v = (Finset.univ.filter fun w ↦ G.Adj v w).card := by
  rw [← card_neighborSet_eq_degree]
  refine (Fintype.card_congr (Equiv.subtypeEquivRight fun w ↦ ?_)).trans
    (Fintype.card_coe (Finset.univ.filter fun w ↦ G.Adj v w))
  simp [mem_neighborSet]

/-- Disconnected witness showing connectedness is necessary for
$\gamma_t(G) = n - \Delta(G) + 1 \implies \Delta(G) \ge n - 1$: $K_{1,2} \oplus K_2$ has $n = 5$,
$\Delta = 2 < 4$, and $\gamma_t = 4 = 5 - 2 + 1$. -/
theorem not_card_sub_one_le_maxDegree_of_disconnected :
    let G := starGraph (0 : Fin 3) ⊕g (⊤ : SimpleGraph (Fin 2))
    G.HasNoIsolatedVertices ∧
      totalDominationNumber G = Fintype.card (Fin 3 ⊕ Fin 2) - G.maxDegree + 1 ∧
      G.maxDegree < Fintype.card (Fin 3 ⊕ Fin 2) - 1 := by
  intro G
  have hiso : G.HasNoIsolatedVertices :=
    PaperLib.SimpleGraph.HasNoIsolatedVertices.sum
      (PaperLib.SimpleGraph.HasNoIsolatedVertices.starGraph 0)
      PaperLib.SimpleGraph.HasNoIsolatedVertices.top
  have htd : totalDominationNumber G = 4 := by
    rw [totalDominationNumber_sum (PaperLib.SimpleGraph.HasNoIsolatedVertices.starGraph 0)
      PaperLib.SimpleGraph.HasNoIsolatedVertices.top,
      totalDominationNumber_starGraph, totalDominationNumber_top]
  have hdeg0 : (Finset.univ.filter fun w ↦ G.Adj (.inl 0) w).card = 2 := by
    have hset : (Finset.univ.filter fun w ↦ G.Adj (.inl 0) w) = {.inl 1, .inl 2} := by
      ext (c | c)
      · fin_cases c <;> simp [G]
      · simp [G]
    rw [hset, Finset.card_pair (by decide)]
  have hmax_ge : 2 ≤ G.maxDegree := by
    have hle := G.degree_le_maxDegree (.inl 0)
    rwa [degree_eq_card_filter, hdeg0] at hle
  have hmax_le : G.maxDegree ≤ 2 := by
    refine maxDegree_le_of_forall_degree_le _ _ fun v ↦ ?_
    rw [degree_eq_card_filter]
    rcases v with a | b
    · have himg : (Finset.univ.filter fun w ↦ G.Adj (.inl a) w) =
          (Finset.univ.filter fun b ↦ (starGraph (0 : Fin 3)).Adj a b).image Sum.inl := by
        ext (c | c) <;> simp [G]
      rw [himg, Finset.card_image_of_injective _ Sum.inl_injective, ← degree_eq_card_filter]
      by_cases ha : a = 0
      · subst ha; simp [degree_starGraph_center]
      · simp [degree_starGraph_of_ne_center ha]
    · have himg : (Finset.univ.filter fun w ↦ G.Adj (.inr b) w) =
          (Finset.univ.filter fun c ↦ (⊤ : SimpleGraph (Fin 2)).Adj b c).image Sum.inr := by
        ext (c | c) <;> simp [G]
      rw [himg, Finset.card_image_of_injective _ Sum.inr_injective, ← degree_eq_card_filter]
      simp [IsRegularOfDegree.top b]
  have hmax : G.maxDegree = 2 := le_antisymm hmax_le hmax_ge
  exact ⟨hiso, by simp [htd, hmax], by simp [hmax]⟩

end Witnesses

end SimpleGraph
