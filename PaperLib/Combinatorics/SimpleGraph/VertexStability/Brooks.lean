module

public import PaperLib.Combinatorics.SimpleGraph.VertexStability.CriticalBlock

import PaperLib.Combinatorics.SimpleGraph.Brooks

/-!
# The Akbari–Beikmohammadi–Klavžar–Movarraei Theorem and Sharpness Tree

This module completes under standard Lean axioms the Brooks-regime theory of chromatic vertex
stability on finite simple graphs, proving equality between chromatic vertex stability and
independent chromatic vertex stability whenever `(G.maxDegree : ℕ∞) ≤ G.chromaticNumber`, together
with the `8`-vertex tree witnessing sharpness at `Δ(G) = 3` and `χ(G) = 2`:
1. **Akbari–Beikmohammadi–Klavžar–Movarraei theorem (2022)**: for every finite simple graph with
   `(G.maxDegree : ℕ∞) ≤ G.chromaticNumber`,
   `G.chromaticVertexStability = G.indepChromaticVertexStability` (and the integer-threshold
   corollary for `G.maxDegree ≤ k` and `(k : ℕ∞) ≤ G.chromaticNumber`).
2. **Sharpness witness at $\Delta = 3, \chi = 2$**: `akbariSharpTree` on `Fin 8` satisfies
   `akbariSharpTree.IsTree`, `akbariSharpTree.maxDegree = 3`,
   `akbariSharpTree.chromaticNumber = 2`, `akbariSharpTree.cliqueNum = 2`, and
   `vs_χ = vs_ω = 3 < 4 = ivs_ω = ivs_χ`.

## Main declarations

- `SimpleGraph.chromaticVertexStability_eq_indepChromaticVertexStability_of_maxDegree_le`
- `SimpleGraph.chromaticVertexStability_eq_indepChromaticVertexStability_of_maxDegree_le_nat`
- `SimpleGraph.akbariSharpTree`, `SimpleGraph.instDecidableRelAkbariSharpTree`,
  `SimpleGraph.akbariSharpTree_def`, `SimpleGraph.isTree_akbariSharpTree`,
  `SimpleGraph.maxDegree_akbariSharpTree`, `SimpleGraph.chromaticNumber_akbariSharpTree`,
  `SimpleGraph.cliqueNum_akbariSharpTree`, `SimpleGraph.chromaticVertexStability_akbariSharpTree`,
  `SimpleGraph.cliqueVertexStability_akbariSharpTree`,
  `SimpleGraph.indepChromaticVertexStability_akbariSharpTree`,
  `SimpleGraph.indepCliqueVertexStability_akbariSharpTree`,
  `SimpleGraph.akbariSharpTree_witness`

## References

* Stijn Cambie, John Haslegrave, Ross J. Kang, *When removing an independent set is optimal for
  reducing the chromatic number*, arXiv:2203.13833 (2022) (source licensed under CC BY 4.0).
-/

public section

open scoped Finset

namespace SimpleGraph


section Akbari

variable {V : Type*}

private lemma chromaticNumber_le_maxDegree_add_one [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : G.chromaticNumber ≤ (G.maxDegree + 1 : ℕ) :=
  G.isSubgraphDegenerate_maxDegree.colorable_of_finite.chromaticNumber_le

private lemma degree_induce_le [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Set V} [Fintype S] (v : S) : (G.induce S).degree v ≤ G.degree v.val := by
  classical
  exact Finset.card_le_card_of_injOn Subtype.val (fun w hw ↦ Finset.mem_coe.mpr
    ((mem_neighborFinset G v.val w.val).mpr ((mem_neighborFinset (G.induce S) v w).mp hw)))
    (fun _ _ _ _ h ↦ Subtype.ext h)

private lemma colorable_induce_mono {G : SimpleGraph V} {S T : Set V} {k : ℕ} (hST : S ⊆ T)
    (hT : (G.induce T).Colorable k) : (G.induce S).Colorable k :=
  hT.of_hom { toFun := fun v ↦ ⟨v.val, hST v.property⟩, map_rel' := id }

private lemma exists_adj_mem_notMem_of_walk {G : SimpleGraph V} {S : Set V} {a b : V}
    (p : G.Walk a b) (ha : a ∈ S) (hb : b ∉ S) : ∃ x ∈ S, ∃ y ∉ S, G.Adj x y := by
  induction p with
  | nil => exact (hb ha).elim
  | @cons u v _ hadj _ ih =>
    by_cases hv : v ∈ S
    · exact ih hv hb
    · exact ⟨u, ha, v, hv, hadj⟩

private lemma colorable_induce_compl_singleton_of_maxDegree_le [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {Δ : ℕ} (hdeg : ∀ v : V, G.degree v ≤ Δ)
    (hconn : G.Connected) (v₀ : V) : (G.induce ({v₀}ᶜ : Set V)).Colorable Δ := by
  classical
  set K := G.induce ({v₀}ᶜ : Set V)
  rw [colorable_iff_forall_connectedComponent]; intro D
  change (K.induce D.supp).Colorable Δ
  have hDconn : (K.induce D.supp).Connected := D.connected_toSimpleGraph
  have hDdeg : ∀ x : D.supp, (K.induce D.supp).degree x ≤ Δ := fun x ↦
    (degree_induce_le x).trans ((degree_induce_le x.val).trans (hdeg x.val.val))
  obtain ⟨d₀, hd₀D⟩ := D.nonempty_supp
  obtain ⟨p⟩ := hconn d₀.val v₀
  let S_D : Set V := {u : V | ∃ hu : u ∈ ({v₀}ᶜ : Set V), (⟨u, hu⟩ : ({v₀}ᶜ : Set V)) ∈ D.supp}
  obtain ⟨x, ⟨hx_ne, hxD⟩, y, hy_not_SD, hxy⟩ :=
    exists_adj_mem_notMem_of_walk (S := S_D) p ⟨d₀.property, hd₀D⟩ (fun ⟨h, _⟩ ↦ h rfl)
  have hy_v₀ : y = v₀ := by
    by_contra hy_ne
    have hadjK : K.Adj ⟨x, hx_ne⟩ ⟨y, hy_ne⟩ := hxy
    exact hy_not_SD ⟨hy_ne, (D.mem_supp_congr_adj hadjK).mp hxD⟩
  subst hy_v₀
  have hss : Finset.image (fun w : D.supp ↦ w.val.val)
      ((K.induce D.supp).neighborFinset ⟨⟨x, hx_ne⟩, hxD⟩) ⊂ G.neighborFinset x := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨fun w hw ↦ ?_, fun heq ↦ ?_⟩
    · obtain ⟨w', hw', rfl⟩ := Finset.mem_image.mp hw
      exact (mem_neighborFinset G x w'.val.val).mpr
        ((mem_neighborFinset (K.induce D.supp) _ w').mp hw')
    · have hmem : y ∈ G.neighborFinset x := (mem_neighborFinset G x y).mpr hxy
      rw [← heq] at hmem; obtain ⟨w', _, hw'eq⟩ := Finset.mem_image.mp hmem
      exact w'.val.property (by simpa using hw'eq)
  have hlt : (K.induce D.supp).degree ⟨⟨x, hx_ne⟩, hxD⟩ < Δ := by
    have hcard : (K.induce D.supp).degree ⟨⟨x, hx_ne⟩, hxD⟩ < G.degree x := by
      rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree,
        ← Finset.card_image_of_injective _ (fun _ _ h ↦ Subtype.ext (Subtype.ext h))]
      exact Finset.card_lt_card hss
    exact hcard.trans_le (hdeg x)
  exact colorable_of_connected_of_exists_degree_lt hDconn hDdeg ⟨⟨⟨x, hx_ne⟩, hxD⟩, hlt⟩

private lemma colorable_induce_compl_of_forall_component_deg [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {Δ : ℕ} (hdeg : G.maxDegree ≤ Δ) (I : Finset V)
    (hcomp : ∀ C : G.ConnectedComponent,
      C.toSimpleGraph.Colorable Δ ∨ (∃ v₀ ∈ C.supp, v₀ ∈ I)) :
    (G.induce (I : Set V)ᶜ).Colorable Δ := by
  classical
  rw [colorable_iff_forall_connectedComponent]; intro D
  change ((G.induce (I : Set V)ᶜ).induce D.supp).Colorable Δ
  obtain ⟨⟨d₀, hd₀I⟩, hd₀D⟩ := D.nonempty_supp
  set C : G.ConnectedComponent := G.connectedComponentMk d₀
  have hD_sub : ∀ w : D.supp, w.val.val ∈ C.supp := fun w ↦ by
    obtain ⟨p⟩ := D.connected_toSimpleGraph ⟨⟨d₀, hd₀I⟩, hd₀D⟩ w
    exact (ConnectedComponent.eq.mpr
      ⟨p.map { toFun := fun z ↦ z.val.val, map_rel' := id }⟩).symm.trans
      ConnectedComponent.connectedComponentMk_mem
  rcases hcomp C with hcol | ⟨v₀, hv₀C', hv₀I⟩
  · exact hcol.of_hom { toFun := fun w ↦ ⟨w.val.val, hD_sub w⟩, map_rel' := id }
  · refine (colorable_induce_compl_singleton_of_maxDegree_le
      (fun x ↦ (degree_induce_le x).trans ((G.degree_le_maxDegree x.val).trans hdeg))
      C.connected_toSimpleGraph ⟨v₀, hv₀C'⟩).of_hom
      { toFun := fun w ↦ ⟨⟨w.val.val, hD_sub w⟩,
          fun heq ↦ w.val.property ((congrArg Subtype.val heq : w.val.val = v₀) ▸ hv₀I)⟩
        map_rel' := id }

private lemma akbari_chi_eq_maxDegree_succ [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {Δ : ℕ} (hdeg : G.maxDegree ≤ Δ) (hchi : G.chromaticNumber = (Δ + 1 : ℕ)) :
    G.indepChromaticVertexStability ≤ G.chromaticVertexStability := by
  classical
  let bad : Finset G.ConnectedComponent := Finset.univ.filter fun C ↦ ¬ C.toSimpleGraph.Colorable Δ
  have hchoose : ∀ C : G.ConnectedComponent, ∃ v : V, v ∈ C.supp := fun C ↦ C.nonempty_supp
  let pick : G.ConnectedComponent → V := fun C ↦ Classical.choose (hchoose C)
  have hpick_mem : ∀ C, pick C ∈ C.supp := fun C ↦ Classical.choose_spec (hchoose C)
  have hpick_inj : Function.Injective pick := fun C₁ C₂ heq ↦
    C₁.eq_of_common_vertex (hpick_mem C₁) (heq ▸ hpick_mem C₂)
  let I : Finset V := bad.image pick
  have hI_card : I.card = bad.card := Finset.card_image_of_injective bad hpick_inj
  have hI_ind : G.IsIndepSet (I : Set V) := by
    intro u hu v hv huv hadj
    obtain ⟨Cu, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hu)
    obtain ⟨Cv, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hv)
    have hCeq : Cu = Cv :=
      Cu.eq_of_common_vertex (hpick_mem Cu) ((Cv.mem_supp_congr_adj hadj.symm).mp (hpick_mem Cv))
    exact huv (congrArg pick hCeq)
  have hI_col : (G.induce (I : Set V)ᶜ).Colorable Δ := by
    refine colorable_induce_compl_of_forall_component_deg hdeg I fun C ↦ ?_
    by_cases hC : C.toSimpleGraph.Colorable Δ
    · exact Or.inl hC
    · exact Or.inr ⟨pick C, hpick_mem C,
        Finset.mem_image_of_mem pick (Finset.mem_filter.mpr ⟨Finset.mem_univ C, hC⟩)⟩
  have hI_lt : (G.induce (I : Set V)ᶜ).chromaticNumber < G.chromaticNumber := by
    exact (chromaticNumber_induce_compl_lt_iff_colorable hchi (by omega)).mpr
      (by simpa using hI_col)
  have hle_I : G.indepChromaticVertexStability ≤ bad.card :=
    (G.indepChromaticVertexStability_le_card_of_lt hI_ind hI_lt).trans_eq (by rw [hI_card])
  refine hle_I.trans (natCast_le_chromaticVertexStability_iff.mpr fun S hSlt ↦ ?_)
  have hSΔ : (G.induce (S : Set V)ᶜ).Colorable Δ := by
    simpa using (chromaticNumber_induce_compl_lt_iff_colorable hchi (by omega)).mp hSlt
  have hhit : ∀ C ∈ bad, ∃ v ∈ S, v ∈ C.supp := by
    intro C hC
    by_contra! hdisj
    exact (Finset.mem_filter.mp hC).2 (hSΔ.of_hom
      { toFun := fun v ↦ ⟨v.val, fun hvS ↦ hdisj v.val hvS v.property⟩, map_rel' := id })
  let fHit : bad → S := fun C ↦
    ⟨Classical.choose (hhit C.val C.property), (Classical.choose_spec (hhit C.val C.property)).1⟩
  have hfHit_mem : ∀ C : bad, (fHit C).val ∈ C.val.supp :=
    fun C ↦ (Classical.choose_spec (hhit C.val C.property)).2
  have hfHit_inj : Function.Injective fHit := fun C₁ C₂ heq ↦
    Subtype.ext (C₁.val.eq_of_common_vertex (hfHit_mem C₁)
      (congrArg Subtype.val heq ▸ hfHit_mem C₂))
  have hle_card := Fintype.card_le_of_injective fHit hfHit_inj
  simpa [Fintype.card_coe] using hle_card

private structure AkbariStep {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (Δ r m : ℕ) where
  T : Finset V
  u : V
  v : V
  T_card : T.card = r
  T_col : (G.induce (T : Set V)ᶜ).Colorable (Δ - 1)
  T_edge : finsetEdgeCount G T = m
  u_mem : u ∈ T
  v_mem : v ∈ T
  adj : G.Adj u v
  blk : AkbariBlock G Δ T u v
  x : V
  x_mem : x ∈ blk.B
  x_ne_u : x ≠ u
  z : V
  hz_eq : z = blk.extNbr ⟨x, x_mem⟩
  z_ne_v : z ≠ v

private lemma akbari_case_eq_absurd [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {Δ r m : ℕ} (hΔ : 3 ≤ Δ) (hdeg : G.maxDegree ≤ Δ)
    (hchi : G.chromaticNumber = (Δ : ℕ)) (hm0 : m ≠ 0)
    (hmin_all : ∀ T' : Finset V, T'.card = r → (G.induce (T' : Set V)ᶜ).Colorable (Δ - 1) →
      m ≤ finsetEdgeCount G T')
    (hr : G.chromaticVertexStability = r)
    (st₀ st₁ : AkbariStep G Δ r m)
    (hT₁ : st₁.T = insert st₀.x (st₀.T.erase st₀.u))
    (hu₁ : st₁.u = st₀.z)
    (hnbr_xj : ∀ w ∈ (G.induce (st₀.blk.B : Set V)).neighborFinset ⟨st₀.x, st₀.x_mem⟩,
      st₀.blk.extNbr ⟨w.val, w.property⟩ = st₀.z) : False := by
  classical
  have hnbr_adj_z : ∀ w ∈ (G.induce (st₀.blk.B : Set V)).neighborFinset ⟨st₀.x, st₀.x_mem⟩,
      G.Adj st₀.z w.val := fun w hw ↦
    hnbr_xj w hw ▸ (st₀.blk.extNbr_adj w.val w.property).symm
  by_cases hsmall : Δ ≥ 4 ∨ st₀.blk.B.card = 3
  · have hB_eq_Δ : st₀.blk.B.card = Δ := by
      rcases hsmall with hΔ4 | hcard3
      · have hdeg_ge3 : 3 ≤ Δ - 1 := by omega
        have hnot_cf : ¬ (G.induce (st₀.blk.B : Set V)).CliqueFree Δ := fun hcf ↦
          st₀.blk.not_col (colorable_of_forall_degree_le_of_cliqueFree hdeg_ge3
            (fun w ↦ (st₀.blk.reg w).le)
            (by simpa [Nat.sub_add_cancel (by omega : 1 ≤ Δ)] using hcf))
        rw [CliqueFree] at hnot_cf; push Not at hnot_cf
        obtain ⟨K, hK⟩ := hnot_cf
        have hKne : K.Nonempty := Finset.card_pos.mp (by rw [hK.card_eq]; omega)
        obtain ⟨k₀, hk₀⟩ := hKne
        have hcomp_eq : K = Finset.univ := by
          by_contra hne_u
          have hnot_all : ¬ ∀ w : (st₀.blk.B : Set V), w ∈ K := fun hall ↦
            hne_u (Finset.eq_univ_iff_forall.mpr hall)
          push Not at hnot_all
          obtain ⟨w₀, hw₀⟩ := hnot_all
          obtain ⟨p⟩ := st₀.blk.comp_conn k₀ w₀
          obtain ⟨a, haK, b, hbK, hab⟩ :=
            exists_adj_mem_notMem_of_walk (S := (K : Set (st₀.blk.B : Set V))) p hk₀ hw₀
          have hsub_a : K.erase a ⊆ (G.induce (st₀.blk.B : Set V)).neighborFinset a := fun z hz ↦
            (mem_neighborFinset (G.induce (st₀.blk.B : Set V)) a z).mpr
              (hK.isClique haK (Finset.mem_of_mem_erase hz) (Finset.mem_erase.mp hz).1.symm)
          have heq_a : (G.induce (st₀.blk.B : Set V)).neighborFinset a = K.erase a :=
            (Finset.eq_of_subset_of_card_le hsub_a (by
              rw [card_neighborFinset_eq_degree, st₀.blk.reg a,
                Finset.card_erase_of_mem haK, hK.card_eq])).symm
          have hb_mem : b ∈ (G.induce (st₀.blk.B : Set V)).neighborFinset a :=
            (mem_neighborFinset (G.induce (st₀.blk.B : Set V)) a b).mpr hab
          rw [heq_a] at hb_mem
          exact hbK (Finset.mem_of_mem_erase hb_mem)
        rw [← Fintype.card_coe st₀.blk.B, ← Finset.card_univ, ← hcomp_eq, hK.card_eq]
      · have := st₀.blk.card_ge; omega
    have hnbr_all : ∀ w ∈ st₀.blk.B, w ≠ st₀.x →
        ∃ hw : w ∈ st₀.blk.B, (⟨w, hw⟩ : (st₀.blk.B : Set V)) ∈
          (G.induce (st₀.blk.B : Set V)).neighborFinset ⟨st₀.x, st₀.x_mem⟩ := by
      intro w hwB hwx
      have hsub_x : ((G.induce (st₀.blk.B : Set V)).neighborFinset
          ⟨st₀.x, st₀.x_mem⟩).image Subtype.val ⊆ st₀.blk.B.erase st₀.x := by
        intro a ha
        obtain ⟨a', ha', rfl⟩ := Finset.mem_image.mp ha
        exact Finset.mem_erase.mpr
          ⟨fun h ↦ ((mem_neighborFinset (G.induce (st₀.blk.B : Set V)) _ _).mp ha').ne'
            (Subtype.ext h), a'.property⟩
      have heq_x : ((G.induce (st₀.blk.B : Set V)).neighborFinset
          ⟨st₀.x, st₀.x_mem⟩).image Subtype.val = st₀.blk.B.erase st₀.x :=
        Finset.eq_of_subset_of_card_le hsub_x (by
          rw [Finset.card_image_of_injective _ Subtype.val_injective,
            card_neighborFinset_eq_degree, st₀.blk.reg ⟨st₀.x, st₀.x_mem⟩,
            Finset.card_erase_of_mem st₀.x_mem, hB_eq_Δ])
      have hw_mem_img : w ∈ ((G.induce (st₀.blk.B : Set V)).neighborFinset
          ⟨st₀.x, st₀.x_mem⟩).image Subtype.val := by
        rw [heq_x]; exact Finset.mem_erase.mpr ⟨hwx, hwB⟩
      obtain ⟨w', hw', hweq⟩ := Finset.mem_image.mp hw_mem_img
      exact ⟨hwB, by convert hw' using 1; exact Subtype.ext hweq.symm⟩
    have hcl : G.IsClique ((insert st₀.z st₀.blk.B : Finset V) : Set V) := by
      intro a ha b hb hab
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp ha) with rfl | haB <;>
        rcases Finset.mem_insert.mp (Finset.mem_coe.mp hb) with rfl | hbB
      · exact (hab rfl).elim
      · by_cases hbx : b = st₀.x
        · exact hbx ▸ (st₀.hz_eq ▸ st₀.blk.extNbr_adj st₀.x st₀.x_mem).symm
        · exact hnbr_adj_z ⟨b, hbB⟩ (hnbr_all b hbB hbx).2
      · by_cases hax : a = st₀.x
        · exact hax ▸ (st₀.hz_eq ▸ st₀.blk.extNbr_adj st₀.x st₀.x_mem)
        · exact (hnbr_adj_z ⟨a, haB⟩ (hnbr_all a haB hax).2).symm
      · have hsub_a : ((G.induce (st₀.blk.B : Set V)).neighborFinset
            ⟨a, haB⟩).image Subtype.val ⊆ st₀.blk.B.erase a := by
          intro c hc
          obtain ⟨c', hc', rfl⟩ := Finset.mem_image.mp hc
          exact Finset.mem_erase.mpr
            ⟨fun h ↦ ((mem_neighborFinset (G.induce (st₀.blk.B : Set V)) _ _).mp hc').ne'
              (Subtype.ext h), c'.property⟩
        have heq_a : ((G.induce (st₀.blk.B : Set V)).neighborFinset
            ⟨a, haB⟩).image Subtype.val = st₀.blk.B.erase a :=
          Finset.eq_of_subset_of_card_le hsub_a (by
            rw [Finset.card_image_of_injective _ Subtype.val_injective,
              card_neighborFinset_eq_degree, st₀.blk.reg ⟨a, haB⟩,
              Finset.card_erase_of_mem haB, hB_eq_Δ])
        have hb_er : b ∈ ((G.induce (st₀.blk.B : Set V)).neighborFinset
            ⟨a, haB⟩).image Subtype.val := by
          rw [heq_a]; exact Finset.mem_erase.mpr ⟨hab.symm, hbB⟩
        obtain ⟨b', hb', hbeq⟩ := Finset.mem_image.mp hb_er
        exact hbeq ▸ ((mem_neighborFinset (G.induce (st₀.blk.B : Set V)) _ _).mp hb')
    have hz_not_Bj : st₀.z ∉ st₀.blk.B := fun h ↦
      st₀.blk.disj _ h (st₀.hz_eq ▸ st₀.blk.extNbr_mem_erase _ st₀.x_mem)
    have hcard_ins : (insert st₀.z st₀.blk.B).card = Δ + 1 := by
      rw [Finset.card_insert_of_notMem hz_not_Bj, hB_eq_Δ]
    have hle_chi : (Δ + 1 : ℕ∞) ≤ G.chromaticNumber := by
      simpa [hcard_ins] using hcl.card_le_chromaticNumber
    rw [hchi] at hle_chi
    have hnat : Δ + 1 ≤ Δ := Nat.cast_le.mp hle_chi
    omega
  · push Not at hsmall
    have hΔ3 : Δ = 3 := by omega
    subst hΔ3
    have hB_ge5 : 5 ≤ st₀.blk.B.card := by
      have := st₀.blk.card_ge
      have hne4 : st₀.blk.B.card ≠ 4 := by
        intro hcard4
        have hreg2 : ∀ w : (st₀.blk.B : Set V), (G.induce (st₀.blk.B : Set V)).degree w = 2 :=
          fun w ↦ by rw [st₀.blk.reg w]
        have hcol2 : (G.induce (st₀.blk.B : Set V)).Colorable 2 := by
          refine colorable_two_of_forall_degree_le_two_of_even_twoRegular
            (fun w ↦ (hreg2 w).le) fun C _ ↦ ?_
          have huniv : C.supp = Set.univ := by
            ext w
            simp only [ConnectedComponent.mem_supp_iff, Set.mem_univ, iff_true]
            obtain ⟨w', hw'⟩ := C.nonempty_supp
            exact (ConnectedComponent.eq.mpr (st₀.blk.comp_conn w w')).trans hw'
          have hcard_C : Fintype.card C.supp = 4 := by
            have heq_sub : Fintype.card C.supp = st₀.blk.B.card := by
              have e1 : C.supp ≃ (st₀.blk.B : Set V) :=
                { toFun := fun v ↦ v.val
                  invFun := fun v ↦ ⟨v, huniv ▸ Set.mem_univ v⟩
                  left_inv := fun _ ↦ rfl
                  right_inv := fun _ ↦ rfl }
              exact (Fintype.card_congr e1).trans (Fintype.card_coe st₀.blk.B)
            rw [heq_sub, hcard4]
          rw [hcard_C]; exact ⟨2, rfl⟩
        exact st₀.blk.not_col (by simpa using hcol2)
      omega
    have hdeg_x2 : ((G.induce (st₀.blk.B : Set V)).neighborFinset ⟨st₀.x, st₀.x_mem⟩).card = 2 := by
      rw [card_neighborFinset_eq_degree, st₀.blk.reg ⟨st₀.x, st₀.x_mem⟩]
    obtain ⟨w₁, w₂, hw₁₂_ne, hw₁₂_eq⟩ := Finset.card_eq_two.mp hdeg_x2
    have hw₁_mem : w₁ ∈ (G.induce (st₀.blk.B : Set V)).neighborFinset ⟨st₀.x, st₀.x_mem⟩ :=
      hw₁₂_eq ▸ Finset.mem_insert_self w₁ {w₂}
    have hw₂_mem : w₂ ∈ (G.induce (st₀.blk.B : Set V)).neighborFinset ⟨st₀.x, st₀.x_mem⟩ :=
      hw₁₂_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w₂)
    have hxw₁ : G.Adj st₀.x w₁.val :=
      (mem_neighborFinset (G.induce (st₀.blk.B : Set V)) _ _).mp hw₁_mem
    have hxw₂ : G.Adj st₀.x w₂.val :=
      (mem_neighborFinset (G.induce (st₀.blk.B : Set V)) _ _).mp hw₂_mem
    have hw₁₂_nadj : ¬ G.Adj w₁.val w₂.val := by
      intro hadj12
      let T3 : Finset (st₀.blk.B : Set V) := {⟨st₀.x, st₀.x_mem⟩, w₁, w₂}
      have hsub_cl : ∀ p q r' : (st₀.blk.B : Set V), q ∈ T3 → r' ∈ T3 → q ≠ r' →
          (G.induce (st₀.blk.B : Set V)).Adj p q → (G.induce (st₀.blk.B : Set V)).Adj p r' →
          (G.induce (st₀.blk.B : Set V)).neighborFinset p ⊆ T3 := by
        intro p q r' hqT hrT hqr hpq hpr z hz
        have hsub' : ({q, r'} : Finset (st₀.blk.B : Set V)) ⊆
            (G.induce (st₀.blk.B : Set V)).neighborFinset p := fun u hu ↦ by
          rcases Finset.mem_insert.mp hu with rfl | hu'
          · exact (mem_neighborFinset (G.induce (st₀.blk.B : Set V)) _ _).mpr hpq
          · rw [Finset.mem_singleton.mp hu']
            exact (mem_neighborFinset (G.induce (st₀.blk.B : Set V)) _ _).mpr hpr
        have heq' := Finset.eq_of_subset_of_card_le hsub' (by
          rw [card_neighborFinset_eq_degree, st₀.blk.reg p, Finset.card_pair hqr])
        rw [← heq'] at hz
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact hqT
        · rw [Finset.mem_singleton.mp hz']; exact hrT
      have hcl3 : ∀ a ∈ T3, (G.induce (st₀.blk.B : Set V)).neighborFinset a ⊆ T3 := by
        intro a ha
        rcases Finset.mem_insert.mp ha with ha1 | ha'
        · rw [ha1]
          exact hsub_cl ⟨st₀.x, st₀.x_mem⟩ w₁ w₂
            (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
            (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
            hw₁₂_ne hxw₁ hxw₂
        · rcases Finset.mem_insert.mp ha' with ha2 | ha''
          · rw [ha2]
            exact hsub_cl w₁ ⟨st₀.x, st₀.x_mem⟩ w₂ (Finset.mem_insert_self _ _)
              (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
              (fun h ↦ hxw₂.ne (congrArg Subtype.val h)) hxw₁.symm hadj12
          · rw [Finset.mem_singleton.mp ha'']
            exact hsub_cl w₂ ⟨st₀.x, st₀.x_mem⟩ w₁ (Finset.mem_insert_self _ _)
              (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
              (fun h ↦ hxw₁.ne (congrArg Subtype.val h)) hxw₂.symm hadj12.symm
      have hex_out : ¬ ∀ z : (st₀.blk.B : Set V), z ∈ T3 := fun hall ↦ by
        have hc_u : (Finset.univ : Finset (st₀.blk.B : Set V)).card ≤ T3.card :=
          Finset.card_le_card fun z _ ↦ hall z
        have hT3_le : T3.card ≤ 3 := Finset.card_le_three
        have hcu : (Finset.univ : Finset (st₀.blk.B : Set V)).card = st₀.blk.B.card :=
          Finset.card_univ.trans (Fintype.card_coe st₀.blk.B)
        omega
      push Not at hex_out
      obtain ⟨z₀, hz₀⟩ := hex_out
      obtain ⟨p⟩ := st₀.blk.comp_conn ⟨st₀.x, st₀.x_mem⟩ z₀
      obtain ⟨a, haS, b, hbS, hab⟩ :=
        exists_adj_mem_notMem_of_walk (S := (T3 : Set (st₀.blk.B : Set V))) p
          (Finset.mem_coe.mpr (Finset.mem_insert_self _ _)) hz₀
      exact hbS (hcl3 a haS ((mem_neighborFinset (G.induce (st₀.blk.B : Set V)) _ _).mpr hab))
    have hx_S₁ : st₀.x ∈ st₁.T := hT₁ ▸ Finset.mem_insert_self _ _
    have hz_S₁ : st₀.z ∈ st₁.T := hu₁ ▸ st₁.u_mem
    have hxz_ne : st₀.x ≠ st₀.z :=
      (st₀.hz_eq ▸ st₀.blk.extNbr_adj st₀.x st₀.x_mem).ne
    have hw₁_not_S₁ : w₁.val ∉ st₁.T := fun h ↦ by
      rw [hT₁, Finset.mem_insert] at h
      rcases h with h1 | h2
      · exact hxw₁.ne' h1
      · exact st₀.blk.disj w₁.val w₁.property h2
    have hw₂_not_S₁ : w₂.val ∉ st₁.T := fun h ↦ by
      rw [hT₁, Finset.mem_insert] at h
      rcases h with h1 | h2
      · exact hxw₂.ne' h1
      · exact st₀.blk.disj w₂.val w₂.property h2
    let S_mid := (st₁.T.erase st₀.z).erase st₀.x
    have hw₁_not_mid : w₁.val ∉ S_mid := fun h ↦
      hw₁_not_S₁ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))
    have hw₂_not_mid : w₂.val ∉ S_mid := fun h ↦
      hw₂_not_S₁ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))
    have hw₁₂_val_ne : w₁.val ≠ w₂.val := fun h ↦ hw₁₂_ne (Subtype.ext h)
    let T_star := insert w₁.val (insert w₂.val S_mid)
    have hT_star_card : T_star.card = r := by
      have h2 : st₀.x ∈ st₁.T.erase st₀.z := Finset.mem_erase.mpr ⟨hxz_ne, hx_S₁⟩
      rw [Finset.card_insert_of_notMem (by simp [hw₁₂_val_ne, hw₁_not_mid]),
        Finset.card_insert_of_notMem hw₂_not_mid,
        Finset.card_erase_of_mem h2, Finset.card_erase_of_mem hz_S₁, st₁.T_card]
      have h2_le := Finset.card_le_card (show ({st₀.x, st₀.z} : Finset V) ⊆ st₁.T from
        fun a ha ↦ by
          rcases Finset.mem_insert.mp ha with rfl | ha'
          · exact hx_S₁
          · rw [Finset.mem_singleton.mp ha']; exact hz_S₁)
      rw [Finset.card_pair hxz_ne, st₁.T_card] at h2_le
      omega
    have hw_nbrs : ∀ w ∈ (G.induce (st₀.blk.B : Set V)).neighborFinset ⟨st₀.x, st₀.x_mem⟩,
        G.neighborFinset w.val ⊆ insert st₀.z st₀.blk.B := fun w hw a ha ↦ by
      have hwa := (mem_neighborFinset G w.val a).mp ha
      by_cases haB : a ∈ st₀.blk.B
      · exact Finset.mem_insert_of_mem haB
      · exact Finset.mem_insert.mpr
          (Or.inl ((st₀.blk.extNbr_unique w.val w.property a hwa haB).trans (hnbr_xj w hw)))
    have hz_nbr_eq : G.neighborFinset st₀.z = {st₀.x, w₁.val, w₂.val} := by
      have hsub : {st₀.x, w₁.val, w₂.val} ⊆ G.neighborFinset st₀.z := fun a ha ↦ by
        rw [mem_neighborFinset]
        rcases Finset.mem_insert.mp ha with rfl | ha'
        · exact (st₀.hz_eq ▸ st₀.blk.extNbr_adj st₀.x st₀.x_mem).symm
        · rcases Finset.mem_insert.mp ha' with rfl | ha''
          · exact hnbr_adj_z w₁ hw₁_mem
          · rw [Finset.mem_singleton.mp ha'']; exact hnbr_adj_z w₂ hw₂_mem
      have hcard3 : ({st₀.x, w₁.val, w₂.val} : Finset V).card = 3 := by
        rw [Finset.card_insert_of_notMem (by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨hxw₁.ne, hxw₂.ne⟩), Finset.card_pair hw₁₂_val_ne]
      exact (Finset.eq_of_subset_of_card_le hsub (by
        rw [card_neighborFinset_eq_degree, hcard3]
        exact (G.degree_le_maxDegree st₀.z).trans hdeg)).symm
    have hT_star_col : (G.induce (T_star : Set V)ᶜ).Colorable (3 - 1) := by
      change (G.induce (T_star : Set V)ᶜ).Colorable 2
      have hB_er_x := st₀.blk.erase_col st₀.x st₀.x_mem
      obtain ⟨cB⟩ := hB_er_x
      obtain ⟨cOut⟩ := st₁.T_col
      have h_no_cross_xz : ∀ v ∈ (T_star : Set V)ᶜ, v = st₀.x ∨ v = st₀.z →
          ∀ y ∈ (T_star : Set V)ᶜ, G.Adj v y → y = st₀.x ∨ y = st₀.z := by
        intro v hv hvxz y hy hvy
        rcases hvxz with rfl | rfl
        · by_cases hyB : y ∈ st₀.blk.B
          · exfalso; apply hy
            have hy_mem : (⟨y, hyB⟩ : (st₀.blk.B : Set V)) ∈
                (G.induce (st₀.blk.B : Set V)).neighborFinset ⟨st₀.x, st₀.x_mem⟩ :=
              (mem_neighborFinset (G.induce (st₀.blk.B : Set V)) _ _).mpr hvy
            rw [hw₁₂_eq] at hy_mem
            rcases Finset.mem_insert.mp hy_mem with h | h
            · have hyw₁ : y = w₁.val := congrArg Subtype.val h
              exact hyw₁ ▸ Finset.mem_coe.mpr (Finset.mem_insert_self _ _)
            · have hyw₂ : y = w₂.val := congrArg Subtype.val (Finset.mem_singleton.mp h)
              exact hyw₂ ▸ Finset.mem_coe.mpr
                (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
          · exact Or.inr ((st₀.blk.extNbr_unique st₀.x st₀.x_mem y hvy hyB).trans st₀.hz_eq.symm)
        · have hyN : y ∈ G.neighborFinset st₀.z := (mem_neighborFinset G _ _).mpr hvy
          rw [hz_nbr_eq] at hyN
          rcases Finset.mem_insert.mp hyN with rfl | hyN'
          · exact Or.inl rfl
          · exfalso; apply hy
            rcases Finset.mem_insert.mp hyN' with rfl | hyN''
            · exact Finset.mem_coe.mpr (Finset.mem_insert_self _ _)
            · rw [Finset.mem_singleton.mp hyN'']
              exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      have h_no_cross_B : ∀ v ∈ (T_star : Set V)ᶜ, v ∈ st₀.blk.B → v ≠ st₀.x →
          ∀ y ∈ (T_star : Set V)ᶜ, G.Adj v y → y ∈ st₀.blk.B ∧ y ≠ st₀.x := by
        intro v hv hvB hvx y hy hvy
        have hyx : y ≠ st₀.x := fun heq ↦ by
          rcases h_no_cross_xz y hy (Or.inl heq) v hv hvy.symm with hvx' | hvz'
          · exact hvx hvx'
          · exact st₀.blk.disj v hvB (hvz' ▸ st₀.hz_eq ▸ st₀.blk.extNbr_mem_erase _ st₀.x_mem)
        refine ⟨?_, hyx⟩
        by_contra hyB
        have hy_in_S₁ : y ∈ st₁.T := hT₁ ▸ Finset.mem_insert_of_mem
          (st₀.blk.extNbr_unique v hvB y hvy hyB ▸ st₀.blk.extNbr_mem_erase v hvB)
        have hyz : y ≠ st₀.z := fun heq ↦ by
          rcases h_no_cross_xz y hy (Or.inr heq) v hv hvy.symm with hvx' | hvz'
          · exact hvx hvx'
          · exact st₀.blk.disj v hvB (hvz' ▸ st₀.hz_eq ▸ st₀.blk.extNbr_mem_erase _ st₀.x_mem)
        exact hy (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_erase.mpr ⟨hyx, Finset.mem_erase.mpr ⟨hyz, hy_in_S₁⟩⟩))))
      have h_out_nmem_S₁ : ∀ v ∈ (T_star : Set V)ᶜ, v ∉ st₀.blk.B → v ≠ st₀.z → v ∉ st₁.T :=
        fun v hv hvB hvz hvS₁ ↦ hv (Finset.mem_coe.mpr (Finset.mem_insert_of_mem
          (Finset.mem_insert_of_mem (Finset.mem_erase.mpr
            ⟨fun h ↦ hvB (h ▸ st₀.x_mem), Finset.mem_erase.mpr ⟨hvz, hvS₁⟩⟩))))
      let fCol : ↑(T_star : Set V)ᶜ → Fin 2 := fun v ↦
        if hvx : v.val = st₀.x then 0 else if hvz : v.val = st₀.z then 1
        else if hvB : v.val ∈ st₀.blk.B then cB ⟨v.val, Finset.mem_erase.mpr ⟨hvx, hvB⟩⟩
        else cOut ⟨v.val, h_out_nmem_S₁ v.val v.property hvB hvz⟩
      refine ⟨Coloring.mk fCol ?_⟩
      intro ⟨a, ha⟩ ⟨b, hb⟩ hab
      have hab' : G.Adj a b := hab
      dsimp only [fCol]
      by_cases hax : a = st₀.x <;> by_cases hbx : b = st₀.x
      · exact (hab'.ne (hax.trans hbx.symm)).elim
      · by_cases hbz : b = st₀.z
        · simp only [hax, hbz, hxz_ne.symm, ↓reduceDIte]; decide
        · exfalso
          rcases h_no_cross_xz a ha (Or.inl hax) b hb hab' with rfl | rfl
          · exact hbx rfl
          · exact hbz rfl
      · by_cases haz : a = st₀.z
        · simp only [haz, hbx, hxz_ne.symm, ↓reduceDIte]; decide
        · exfalso
          rcases h_no_cross_xz b hb (Or.inl hbx) a ha hab'.symm with rfl | rfl
          · exact hax rfl
          · exact haz rfl
      · by_cases haz : a = st₀.z <;> by_cases hbz : b = st₀.z
        · exact (hab'.ne (haz.trans hbz.symm)).elim
        · exfalso
          rcases h_no_cross_xz a ha (Or.inr haz) b hb hab' with rfl | rfl
          · exact hbx rfl
          · exact hbz rfl
        · exfalso
          rcases h_no_cross_xz b hb (Or.inr hbz) a ha hab'.symm with rfl | rfl
          · exact hax rfl
          · exact haz rfl
        · by_cases haB : a ∈ st₀.blk.B <;> by_cases hbB : b ∈ st₀.blk.B
          · simp only [hax, haz, haB, hbx, hbz, hbB, ↓reduceDIte]
            exact cB.valid hab'
          · exact (hbB (h_no_cross_B a ha haB hax b hb hab').1).elim
          · exact (haB (h_no_cross_B b hb hbB hbx a ha hab'.symm).1).elim
          · simp only [hax, haz, haB, hbx, hbz, hbB, ↓reduceDIte]
            exact cOut.valid hab'
    have hT_star_edge : finsetEdgeCount G T_star < m := by
      have h1 := finsetEdgeCount_insert_erase G hz_S₁ hw₁_not_S₁
      let S' := insert w₁.val (st₁.T.erase st₀.z)
      have hxS' : st₀.x ∈ S' := Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hxz_ne, hx_S₁⟩)
      have hw₂_not_S' : w₂.val ∉ S' := fun h ↦ by
        rcases Finset.mem_insert.mp h with h1' | h2'
        · exact hw₁₂_val_ne h1'.symm
        · exact hw₂_not_S₁ (Finset.mem_of_mem_erase h2')
      have h2 := finsetEdgeCount_insert_erase G hxS' hw₂_not_S'
      have hS'_eq : insert w₂.val (S'.erase st₀.x) = T_star := by
        ext q
        simp only [T_star, S', S_mid, Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro (rfl | ⟨hqx, rfl | ⟨hqz, hqS⟩⟩)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr ⟨hqx, hqz, hqS⟩)
        · rintro (rfl | rfl | ⟨hqx, hqz, hqS⟩)
          · exact Or.inr ⟨hxw₁.ne', Or.inl rfl⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hqx, Or.inr ⟨hqz, hqS⟩⟩
      have hnz_eq1 : (G.neighborFinset st₀.z ∩ st₁.T).card = 1 := by
        have hle := neighborFinset_inter_card_le_one_of_opt hdeg hchi hΔ hr st₁.T_card st₁.T_col
          hz_S₁
        have hge : 1 ≤ (G.neighborFinset st₀.z ∩ st₁.T).card :=
          Finset.card_pos.mpr ⟨st₀.x, Finset.mem_inter.mpr
            ⟨(mem_neighborFinset G _ _).mpr
              (st₀.hz_eq ▸ st₀.blk.extNbr_adj st₀.x st₀.x_mem).symm, hx_S₁⟩⟩
        omega
      have hnw₁_eq1 : (G.neighborFinset w₁.val ∩ (st₁.T.erase st₀.z)).card = 1 := by
        have hsub : G.neighborFinset w₁.val ∩ (st₁.T.erase st₀.z) ⊆ {st₀.x} := fun q hq ↦ by
          rw [Finset.mem_singleton]
          obtain ⟨hqN, hqS⟩ := Finset.mem_inter.mp hq
          rcases Finset.mem_insert.mp (hw_nbrs w₁ hw₁_mem hqN) with rfl | hqB
          · exact ((Finset.mem_erase.mp hqS).1 rfl).elim
          · have hqS₁ := Finset.mem_of_mem_erase hqS
            rw [hT₁, Finset.mem_insert] at hqS₁
            rcases hqS₁ with rfl | hqTj₀
            · rfl
            · exact (st₀.blk.disj q hqB hqTj₀).elim
        have hge : 1 ≤ (G.neighborFinset w₁.val ∩ (st₁.T.erase st₀.z)).card :=
          Finset.card_pos.mpr ⟨st₀.x, Finset.mem_inter.mpr
            ⟨(mem_neighborFinset G _ _).mpr hxw₁.symm, Finset.mem_erase.mpr ⟨hxz_ne, hx_S₁⟩⟩⟩
        have hle := (Finset.card_le_card hsub).trans_eq (Finset.card_singleton _)
        omega
      have hnx_eq1 : (G.neighborFinset st₀.x ∩ S').card = 1 := by
        have hsub : G.neighborFinset st₀.x ∩ S' ⊆ {w₁.val} := fun q hq ↦ by
          rw [Finset.mem_singleton]
          obtain ⟨hqN, hqS'⟩ := Finset.mem_inter.mp hq
          rcases Finset.mem_insert.mp hqS' with rfl | hqS₁
          · rfl
          · have hqN' := (mem_neighborFinset G _ _).mp hqN
            by_cases hqB : q ∈ st₀.blk.B
            · have hqS₁' := Finset.mem_of_mem_erase hqS₁
              rw [hT₁, Finset.mem_insert] at hqS₁'
              rcases hqS₁' with rfl | hqTj₀
              · exact (hqN'.ne rfl).elim
              · exact (st₀.blk.disj q hqB hqTj₀).elim
            · have hqz : q = st₀.z :=
                (st₀.blk.extNbr_unique st₀.x st₀.x_mem q hqN' hqB).trans st₀.hz_eq.symm
              exact ((Finset.mem_erase.mp hqS₁).1 hqz).elim
        have hge : 1 ≤ (G.neighborFinset st₀.x ∩ S').card :=
          Finset.card_pos.mpr ⟨w₁.val, Finset.mem_inter.mpr
            ⟨(mem_neighborFinset G _ _).mpr hxw₁, Finset.mem_insert_self _ _⟩⟩
        have hle := (Finset.card_le_card hsub).trans_eq (Finset.card_singleton _)
        omega
      have hnw₂_eq0 : (G.neighborFinset w₂.val ∩ (S'.erase st₀.x)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro q hq
        obtain ⟨hqN, hqS'⟩ := Finset.mem_inter.mp hq
        obtain ⟨hqx, hqS'm⟩ := Finset.mem_erase.mp hqS'
        rcases Finset.mem_insert.mp hqS'm with rfl | hqS₁
        · exact hw₁₂_nadj ((mem_neighborFinset G _ _).mp hqN).symm
        · obtain ⟨hqz, hqS₁'⟩ := Finset.mem_erase.mp hqS₁
          rcases Finset.mem_insert.mp (hw_nbrs w₂ hw₂_mem hqN) with rfl | hqB
          · exact hqz rfl
          · rw [hT₁, Finset.mem_insert] at hqS₁'
            rcases hqS₁' with rfl | hqTj₀
            · exact hqx rfl
            · exact st₀.blk.disj q hqB hqTj₀
      have h1' : finsetEdgeCount G S' + 2 * 1 = m + 2 * 1 := by
        simpa [S', st₁.T_edge, hnz_eq1, hnw₁_eq1] using h1
      have h2' : finsetEdgeCount G T_star + 2 * 1 = finsetEdgeCount G S' + 2 * 0 := by
        simpa [hS'_eq, hnx_eq1, hnw₂_eq0] using h2
      have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
      omega
    have hle_m := hmin_all T_star hT_star_card hT_star_col
    omega

private lemma akbari_case_lt_absurd [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {Δ r m : ℕ} (hΔ : 3 ≤ Δ) (hdeg : G.maxDegree ≤ Δ)
    (hchi : G.chromaticNumber = (Δ : ℕ)) (hr : G.chromaticVertexStability = r)
    (seq : ℕ → AkbariStep G Δ r m) (j k' : ℕ) (hjk' : j < k')
    (hdisj_lt : ∀ a < k' + 1, ∀ b < k' + 1, a < b → Disjoint (seq a).blk.B (seq b).blk.B)
    (hstep_u : ∀ a, (seq (a + 1)).u = (seq a).z)
    (hstep_v : ∀ a, (seq (a + 1)).v = (seq a).x)
    (hstep_T : ∀ a, (seq (a + 1)).T = insert (seq a).x ((seq a).T.erase (seq a).u))
    (hxk : (seq j).x ∈ (seq (k' + 1)).T) (huk_ne : (seq (k' + 1)).u ≠ (seq j).x)
    (hmem_k : ∀ w ∈ (seq j).blk.B, w ∈ (seq (k' + 1)).T ↔ w = (seq j).x)
    (hnbr_xj : ∀ w ∈ (G.induce ((seq j).blk.B : Set V)).neighborFinset ⟨(seq j).x, (seq j).x_mem⟩,
      (seq j).blk.extNbr ⟨w.val, w.property⟩ = (seq (k' + 1)).u) : False := by
  classical
  set z_last := (seq (k' + 1)).u
  set x_prev := (seq (k' + 1)).v
  have hx_prev_not_Bj : x_prev ∉ (seq j).blk.B := fun h ↦ by
    have hx_prev_eq : x_prev = (seq k').x := hstep_v k'
    rw [hx_prev_eq] at h
    exact Finset.disjoint_left.mp (hdisj_lt j (by omega) k' (by omega) hjk') h (seq k').x_mem
  have hz_adj_xprev : G.Adj z_last x_prev := (seq (k' + 1)).adj
  have hz_adj_w : ∀ w ∈ (G.induce ((seq j).blk.B : Set V)).neighborFinset
      ⟨(seq j).x, (seq j).x_mem⟩, G.Adj z_last w.val := fun w hw ↦
    hnbr_xj w hw ▸ ((seq j).blk.extNbr_adj w.val w.property).symm
  have hdeg_xj : ((G.induce ((seq j).blk.B : Set V)).neighborFinset
      ⟨(seq j).x, (seq j).x_mem⟩).card = Δ - 1 := by
    rw [card_neighborFinset_eq_degree, (seq j).blk.reg]
  have hnbr_z_eq : G.neighborFinset z_last =
      insert x_prev (((G.induce ((seq j).blk.B : Set V)).neighborFinset
        ⟨(seq j).x, (seq j).x_mem⟩).image Subtype.val) := by
    have hsub : insert x_prev (((G.induce ((seq j).blk.B : Set V)).neighborFinset
        ⟨(seq j).x, (seq j).x_mem⟩).image Subtype.val) ⊆ G.neighborFinset z_last := fun a ha ↦ by
      rw [mem_neighborFinset]
      rcases Finset.mem_insert.mp ha with rfl | ha'
      · exact hz_adj_xprev
      · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp ha'
        exact hz_adj_w w hw
    have hx_not_img : x_prev ∉ ((G.induce ((seq j).blk.B : Set V)).neighborFinset
        ⟨(seq j).x, (seq j).x_mem⟩).image Subtype.val := fun h ↦ by
      obtain ⟨w, _, hweq⟩ := Finset.mem_image.mp h
      exact hx_prev_not_Bj (hweq ▸ w.property)
    have hcard_lhs : (insert x_prev (((G.induce ((seq j).blk.B : Set V)).neighborFinset
        ⟨(seq j).x, (seq j).x_mem⟩).image Subtype.val)).card = Δ := by
      rw [Finset.card_insert_of_notMem hx_not_img,
        Finset.card_image_of_injective _ Subtype.val_injective, hdeg_xj]
      omega
    exact (Finset.eq_of_subset_of_card_le hsub (by
      rw [card_neighborFinset_eq_degree, hcard_lhs]
      exact (G.degree_le_maxDegree z_last).trans hdeg)).symm
  obtain ⟨w₁, hw₁⟩ := Finset.card_pos.mp (by rw [hdeg_xj]; omega :
    0 < ((G.induce ((seq j).blk.B : Set V)).neighborFinset ⟨(seq j).x, (seq j).x_mem⟩).card)
  have hw₁_not_Tk : w₁.val ∉ (seq (k' + 1)).T := fun h ↦
    ((mem_neighborFinset (G.induce ((seq j).blk.B : Set V)) _ _).mp hw₁).ne'
      (Subtype.ext ((hmem_k w₁.val w₁.property).mp h))
  let S_k := (seq (k' + 1)).T
  have hxz_k_ne : (seq j).x ≠ z_last := huk_ne.symm
  let T_small := insert w₁.val ((S_k.erase z_last).erase (seq j).x)
  have hT_small_card : T_small.card = r - 1 := by
    have h2 : (seq j).x ∈ S_k.erase z_last := Finset.mem_erase.mpr ⟨hxz_k_ne, hxk⟩
    have hw₁_not_er : w₁.val ∉ (S_k.erase z_last).erase (seq j).x := fun h ↦
      hw₁_not_Tk (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))
    rw [Finset.card_insert_of_notMem hw₁_not_er, Finset.card_erase_of_mem h2,
      Finset.card_erase_of_mem (seq (k' + 1)).u_mem, (seq (k' + 1)).T_card]
    have h2_le := Finset.card_le_card (show ({(seq j).x, z_last} : Finset V) ⊆ S_k from
      fun a ha ↦ by
        rcases Finset.mem_insert.mp ha with rfl | ha'
        · exact hxk
        · rw [Finset.mem_singleton.mp ha']; exact (seq (k' + 1)).u_mem)
    rw [Finset.card_pair hxz_k_ne, (seq (k' + 1)).T_card] at h2_le
    omega
  have hxj_nadj_zlast : ¬ G.Adj (seq j).x z_last := fun hadj ↦ by
    have hmem : (seq j).x ∈ G.neighborFinset z_last := (mem_neighborFinset G _ _).mpr hadj.symm
    rw [hnbr_z_eq, Finset.mem_insert] at hmem
    rcases hmem with h1 | h2
    · exact hx_prev_not_Bj (h1 ▸ (seq j).x_mem)
    · obtain ⟨w, hw, hweq⟩ := Finset.mem_image.mp h2
      exact ((mem_neighborFinset (G.induce ((seq j).blk.B : Set V)) _ _).mp hw).ne'
        (Subtype.ext hweq)
  have hT_small_col : (G.induce (T_small : Set V)ᶜ).Colorable (Δ - 1) := by
    obtain ⟨cOut⟩ := (seq (k' + 1)).T_col
    obtain ⟨cB₀⟩ := (seq j).blk.erase_col w₁.val w₁.property
    have hcol_avail : ∃ β : Fin (Δ - 1),
        ∀ hz : (seq j).z ∈ (S_k : Set V)ᶜ, cOut ⟨(seq j).z, hz⟩ ≠ β := by
      by_cases hzSk : (seq j).z ∈ (S_k : Set V)ᶜ
      · let c_bad := cOut ⟨(seq j).z, hzSk⟩
        let c_good : Fin (Δ - 1) :=
          if c_bad = ⟨0, by omega⟩ then ⟨1, by omega⟩ else ⟨0, by omega⟩
        refine ⟨c_good, fun hz ↦ ?_⟩
        dsimp only [c_good]
        split_ifs with h0
        · intro heq
          have hc : c_bad = cOut ⟨(seq j).z, hz⟩ := rfl
          rw [hc, heq] at h0
          have h0' : (1 : ℕ) = 0 := congrArg Fin.val h0
          omega
        · intro heq
          apply h0
          have hc : c_bad = cOut ⟨(seq j).z, hz⟩ := rfl
          rw [hc]
          exact heq
      · exact ⟨⟨0, by omega⟩, fun hz ↦ (hzSk hz).elim⟩
    obtain ⟨β, hβ⟩ := hcol_avail
    have hx_er_w₁ : (seq j).x ∈ (seq j).blk.B.erase w₁.val :=
      Finset.mem_erase.mpr ⟨fun heq ↦ ((mem_neighborFinset (G.induce ((seq j).blk.B : Set V))
        _ _).mp hw₁).ne' (Subtype.ext heq.symm), (seq j).x_mem⟩
    let σ : Fin (Δ - 1) ≃ Fin (Δ - 1) := Equiv.swap (cB₀ ⟨(seq j).x, hx_er_w₁⟩) β
    let cB : (G.induce (((seq j).blk.B.erase w₁.val : Finset V) : Set V)).Coloring (Fin (Δ - 1)) :=
      Coloring.mk (fun q ↦ σ (cB₀ q)) (fun h ↦ σ.injective.ne (cB₀.valid h))
    have hcB_x : cB ⟨(seq j).x, hx_er_w₁⟩ = β := Equiv.swap_apply_left _ _
    have h_ext_mem : ∀ q (hqB : q ∈ (seq j).blk.B), q ≠ (seq j).x →
        (seq j).blk.extNbr ⟨q, hqB⟩ ∈ S_k ∨ (seq j).blk.extNbr ⟨q, hqB⟩ = z_last := by
      intro q hqB hqx
      let e := (seq j).blk.extNbr ⟨q, hqB⟩
      by_cases heSk : e ∈ S_k
      · exact Or.inl heSk
      · have heTj : e ∈ (seq j).T :=
          Finset.mem_of_mem_erase ((seq j).blk.extNbr_mem_erase q hqB)
        have hex_er : ∀ s, j ≤ s → s ≤ k' + 1 →
            ∀ t, t ∈ (seq j).T → t ∉ (seq s).T →
            ∃ a, j ≤ a ∧ a < s ∧ (t = (seq a).u ∨ t = (seq a).z) := by
          intro s hjs' hsk' t htTj ht_not
          induction s with
          | zero =>
            have hj0 : j = 0 := by omega
            subst hj0; exact (ht_not htTj).elim
          | succ m' ih_er =>
            by_cases hjm : j = m' + 1
            · subst hjm; exact (ht_not htTj).elim
            · have ht_not_m_er : t ∉ (seq m').T.erase (seq m').u := fun h ↦
                ht_not (hstep_T m' ▸ Finset.mem_insert_of_mem h)
              by_cases htm : t ∈ (seq m').T
              · exact ⟨m', by omega, Nat.lt_succ_self m', Or.inl (by
                  by_contra hne; exact ht_not_m_er (Finset.mem_erase.mpr ⟨hne, htm⟩))⟩
              · obtain ⟨a, ha1, ha2, haeq⟩ := ih_er (by omega) (by omega) htm
                exact ⟨a, ha1, Nat.lt_succ_of_lt ha2, haeq⟩
        obtain ⟨a, ha1, ha2, haeq⟩ := hex_er (k' + 1) (by omega) le_rfl e heTj heSk
        have he_eq_z : ∃ b, j ≤ b ∧ b ≤ k' ∧ e = (seq b).z := by
          rcases haeq with hea | hea
          · by_cases haj : a = j
            · exfalso
              have he_er := (seq j).blk.extNbr_mem_erase q hqB
              have he_eq_uj : e = (seq j).u := hea.trans (congrArg (fun n ↦ (seq n).u) haj)
              change e ∈ (seq j).T.erase (seq j).u at he_er
              rw [he_eq_uj] at he_er
              exact Finset.notMem_erase _ _ he_er
            · obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
              exact ⟨b, by omega, by omega, hea.trans (hstep_u b)⟩
          · exact ⟨a, ha1, by omega, hea⟩
        obtain ⟨b, hb1, hb2, heb⟩ := he_eq_z
        by_cases hbk' : b = k'
        · exact Or.inr (heb.trans (by rw [hbk', ← hstep_u k']))
        · exfalso
          have hq_not_B : q ∉ (seq (b + 1)).blk.B := fun hqB' ↦
            Finset.disjoint_left.mp (hdisj_lt j (by omega) (b + 1) (by omega) (by omega))
              hqB hqB'
          have hadj_uq : G.Adj (seq (b + 1)).u q :=
            (hstep_u b ▸ heb) ▸ ((seq j).blk.extNbr_adj q hqB).symm
          have hq_eq_v : q = (seq (b + 1)).v :=
            ((seq (b + 1)).blk.extNbr_unique (seq (b + 1)).u (seq (b + 1)).blk.u_mem
              q hadj_uq hq_not_B).trans (seq (b + 1)).blk.extNbr_u
          by_cases hbj : b = j
          · exact hqx (hq_eq_v.trans (by rw [hbj, hstep_v j]))
          · have hq_in_Bb : q ∈ (seq b).blk.B := (hstep_v b ▸ hq_eq_v) ▸ (seq b).x_mem
            exact Finset.disjoint_left.mp (hdisj_lt j (by omega) b (by omega) (by omega))
              hqB hq_in_Bb
    have h_out_not_Sk : ∀ v ∈ (T_small : Set V)ᶜ, v ≠ z_last →
        v ∉ (seq j).blk.B.erase w₁.val → v ∉ S_k := fun v hv hvz hvB hvS ↦ hv (by
      by_cases hvx : v = (seq j).x
      · exact (hvB (hvx ▸ hx_er_w₁)).elim
      · exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem
          (Finset.mem_erase.mpr ⟨hvx, Finset.mem_erase.mpr ⟨hvz, hvS⟩⟩)))
    have h_no_cross_R_out : ∀ a ∈ (T_small : Set V)ᶜ, ∀ b ∈ (T_small : Set V)ᶜ,
        G.Adj a b → a = z_last ∨ a ∈ (seq j).blk.B.erase w₁.val →
        b ≠ z_last → b ∉ (seq j).blk.B.erase w₁.val →
        a = (seq j).x ∧ b = (seq j).z := by
      intro a ha b hb hab haR hbz hbB
      rcases haR with rfl | haB
      · exfalso
        have hbN : b ∈ G.neighborFinset z_last := (mem_neighborFinset G _ _).mpr hab
        rw [hnbr_z_eq, Finset.mem_insert] at hbN
        rcases hbN with rfl | hbN'
        · exact hb (Finset.mem_coe.mpr (Finset.mem_insert_of_mem
            (Finset.mem_erase.mpr ⟨fun h ↦ hx_prev_not_Bj (h ▸ (seq j).x_mem),
              Finset.mem_erase.mpr ⟨(seq (k' + 1)).adj.ne', (seq (k' + 1)).v_mem⟩⟩)))
        · obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hbN'
          by_cases hww₁ : w.val = w₁.val
          · exact hb (hww₁ ▸ Finset.mem_coe.mpr (Finset.mem_insert_self _ _))
          · exact hbB (Finset.mem_erase.mpr ⟨hww₁, w.property⟩)
      · have haB' := Finset.mem_of_mem_erase haB
        by_cases hax : a = (seq j).x
        · subst hax
          by_cases hbBj : b ∈ (seq j).blk.B
          · exfalso
            have hbw₁ : b = w₁.val := by
              by_contra hne; exact hbB (Finset.mem_erase.mpr ⟨hne, hbBj⟩)
            exact hb (hbw₁ ▸ Finset.mem_coe.mpr (Finset.mem_insert_self _ _))
          · exact ⟨rfl, ((seq j).blk.extNbr_unique (seq j).x haB' b hab hbBj).trans
              (seq j).hz_eq.symm⟩
        · exfalso
          by_cases hbBj : b ∈ (seq j).blk.B
          · have hbw₁ : b = w₁.val := by
              by_contra hne; exact hbB (Finset.mem_erase.mpr ⟨hne, hbBj⟩)
            exact hb (hbw₁ ▸ Finset.mem_coe.mpr (Finset.mem_insert_self _ _))
          · have hext := (seq j).blk.extNbr_unique a haB' b hab hbBj
            rcases h_ext_mem a haB' hax with hbSk | hbz'
            · exact h_out_not_Sk b hb hbz hbB (hext ▸ hbSk)
            · exact hbz (hext.trans hbz')
    refine ⟨Coloring.mk (fun v ↦
      if hvz : v.val = z_last then β
      else if hvB : v.val ∈ (seq j).blk.B.erase w₁.val then cB ⟨v.val, hvB⟩
      else cOut ⟨v.val, h_out_not_Sk v.val v.property hvz hvB⟩) ?_⟩
    intro ⟨a, ha⟩ ⟨b, hb⟩ hab
    have hab' : G.Adj a b := hab
    by_cases haz : a = z_last <;> by_cases hbz : b = z_last
    · exact (hab'.ne (haz.trans hbz.symm)).elim
    · by_cases hbB : b ∈ (seq j).blk.B.erase w₁.val
      · simp only [haz, hbz, hbB, ↓reduceDIte]
        have hbBj : b ∈ (seq j).blk.B := Finset.mem_of_mem_erase hbB
        have hbw : (⟨b, hbBj⟩ : ((seq j).blk.B : Set V)) ∈
            (G.induce ((seq j).blk.B : Set V)).neighborFinset ⟨(seq j).x, (seq j).x_mem⟩ := by
          have hbN : b ∈ G.neighborFinset z_last := (mem_neighborFinset G _ _).mpr (haz ▸ hab')
          rw [hnbr_z_eq, Finset.mem_insert] at hbN
          rcases hbN with rfl | hbN'
          · exact (hx_prev_not_Bj hbBj).elim
          · obtain ⟨w, hw, hweq⟩ := Finset.mem_image.mp hbN'
            have hweq' : w = ⟨b, hbBj⟩ := Subtype.ext hweq
            exact hweq' ▸ hw
        have hadj_er : (G.induce (((seq j).blk.B.erase w₁.val : Finset V) : Set V)).Adj
            ⟨(seq j).x, hx_er_w₁⟩ ⟨b, hbB⟩ := by
          have : G.Adj (seq j).x b :=
            (mem_neighborFinset (G.induce ((seq j).blk.B : Set V)) _ _).mp hbw
          exact this
        rw [← hcB_x]; exact cB.valid hadj_er
      · obtain ⟨hax, _⟩ := h_no_cross_R_out a ha b hb hab' (Or.inl haz) hbz hbB
        exact (hxz_k_ne (hax.symm.trans haz)).elim
    · by_cases haB : a ∈ (seq j).blk.B.erase w₁.val
      · simp only [haz, hbz, haB, ↓reduceDIte]
        have haBj : a ∈ (seq j).blk.B := Finset.mem_of_mem_erase haB
        have haw : (⟨a, haBj⟩ : ((seq j).blk.B : Set V)) ∈
            (G.induce ((seq j).blk.B : Set V)).neighborFinset ⟨(seq j).x, (seq j).x_mem⟩ := by
          have haN : a ∈ G.neighborFinset z_last :=
            (mem_neighborFinset G _ _).mpr (hbz ▸ hab'.symm)
          rw [hnbr_z_eq, Finset.mem_insert] at haN
          rcases haN with rfl | haN'
          · exact (hx_prev_not_Bj haBj).elim
          · obtain ⟨w, hw, hweq⟩ := Finset.mem_image.mp haN'
            have hweq' : w = ⟨a, haBj⟩ := Subtype.ext hweq
            exact hweq' ▸ hw
        have hadj_er : (G.induce (((seq j).blk.B.erase w₁.val : Finset V) : Set V)).Adj
            ⟨a, haB⟩ ⟨(seq j).x, hx_er_w₁⟩ := by
          have : G.Adj (seq j).x a :=
            (mem_neighborFinset (G.induce ((seq j).blk.B : Set V)) _ _).mp haw
          exact this.symm
        rw [← hcB_x]; exact cB.valid hadj_er
      · obtain ⟨hbx, _⟩ := h_no_cross_R_out b hb a ha hab'.symm (Or.inl hbz) haz haB
        exact (hxz_k_ne (hbx.symm.trans hbz)).elim
    · by_cases haB : a ∈ (seq j).blk.B.erase w₁.val <;>
        by_cases hbB : b ∈ (seq j).blk.B.erase w₁.val
      · simp only [haz, hbz, haB, hbB, ↓reduceDIte]; exact cB.valid hab'
      · simp only [haz, hbz, haB, hbB, ↓reduceDIte]
        obtain ⟨rfl, rfl⟩ := h_no_cross_R_out a ha b hb hab' (Or.inr haB) hbz hbB
        rw [hcB_x]; exact (hβ (h_out_not_Sk (seq j).z hb hbz hbB)).symm
      · simp only [haz, hbz, haB, hbB, ↓reduceDIte]
        obtain ⟨rfl, rfl⟩ := h_no_cross_R_out b hb a ha hab'.symm (Or.inr hbB) haz haB
        rw [hcB_x]; exact hβ (h_out_not_Sk (seq j).z ha haz haB)
      · simp only [haz, hbz, haB, hbB, ↓reduceDIte]; exact cOut.valid hab'
  have hlt_chi : (G.induce (T_small : Set V)ᶜ).chromaticNumber < G.chromaticNumber :=
    (chromaticNumber_induce_compl_lt_iff_colorable hchi (by omega)).mpr hT_small_col
  have hle_r : (r : ℕ∞) ≤ T_small.card := hr ▸ G.chromaticVertexStability_le_card_of_lt hlt_chi
  have hle_nat : r ≤ r - 1 := hT_small_card ▸ Nat.cast_le.mp hle_r
  have hr_pos : 1 ≤ r := by
    have := hr ▸ G.one_le_chromaticVertexStability
    exact_mod_cast this
  omega

private lemma akbari_chi_eq_maxDegree [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {Δ : ℕ} (hΔ : 3 ≤ Δ) (hdeg : G.maxDegree ≤ Δ) (hchi : G.chromaticNumber = (Δ : ℕ)) :
    G.indepChromaticVertexStability ≤ G.chromaticVertexStability := by
  classical
  by_cases hV : IsEmpty V
  · rw [chromaticVertexStability_of_isEmpty, indepChromaticVertexStability_of_isEmpty]
  have : Nonempty V := not_isEmpty_iff.mp hV
  have hvs_ne : G.chromaticVertexStability ≠ ⊤ := G.chromaticVertexStability_ne_top
  set r := G.chromaticVertexStability.toNat
  have hr : G.chromaticVertexStability = (r : ℕ∞) := (ENat.natCast_toNat hvs_ne).symm
  have hex_opt : ∃ n : ℕ, ∃ T : Finset V,
      T.card = r ∧ (G.induce (T : Set V)ᶜ).Colorable (Δ - 1) ∧ finsetEdgeCount G T = n := by
    obtain ⟨T, hTlt, hTcard⟩ := G.exists_finset_chromaticVertexStability_eq hvs_ne
    have hTcol : (G.induce (T : Set V)ᶜ).Colorable (Δ - 1) :=
      (chromaticNumber_induce_compl_lt_iff_colorable hchi (by omega)).mp hTlt
    exact ⟨finsetEdgeCount G T, T, Nat.cast_injective (hTcard.trans hr), hTcol, rfl⟩
  let m := Nat.find hex_opt
  obtain ⟨T₀, hT₀_card, hT₀_col, hT₀_edge⟩ := Nat.find_spec hex_opt
  have hmin_all : ∀ T' : Finset V, T'.card = r → (G.induce (T' : Set V)ᶜ).Colorable (Δ - 1) →
      m ≤ finsetEdgeCount G T' := fun T' hT'c hT'col ↦
    Nat.find_min' hex_opt ⟨T', hT'c, hT'col, rfl⟩
  by_cases hm0 : m = 0
  · have hT₀_ind : G.IsIndepSet (T₀ : Set V) :=
      (finsetEdgeCount_eq_zero_iff G T₀).mp (hT₀_edge.trans hm0)
    have hT₀_lt : (G.induce (T₀ : Set V)ᶜ).chromaticNumber < G.chromaticNumber :=
      (chromaticNumber_induce_compl_lt_iff_colorable hchi (by omega)).mpr hT₀_col
    exact (G.indepChromaticVertexStability_le_card_of_lt hT₀_ind hT₀_lt).trans_eq
      (by rw [hr, hT₀_card])
  · exfalso
    have hex_edge0 : ∃ u₀ ∈ T₀, ∃ v₀ ∈ T₀, G.Adj u₀ v₀ := by
      by_contra! hno
      have h0 : finsetEdgeCount G T₀ = 0 := (finsetEdgeCount_eq_zero_iff G T₀).mpr
        (fun a ha b hb _ hab ↦ hno a ha b hb hab)
      omega
    obtain ⟨u₀, hu₀, v₀, hv₀, huv₀⟩ := hex_edge0
    have hT₀_min : ∀ T' : Finset V, T'.card = r → (G.induce (T' : Set V)ᶜ).Colorable (Δ - 1) →
        finsetEdgeCount G T₀ ≤ finsetEdgeCount G T' := fun T' h1 h2 ↦
      hT₀_edge ▸ hmin_all T' h1 h2
    let step0 : AkbariStep G Δ r m :=
      let blk := akbariBlockOfMinimal hdeg hchi hΔ hr hT₀_card hT₀_col hT₀_min hu₀ hv₀ huv₀
      let x := Classical.choose blk.exists_diff_partner
      have hx := Classical.choose_spec blk.exists_diff_partner
      { T := T₀, u := u₀, v := v₀, T_card := hT₀_card, T_col := hT₀_col,
        T_edge := hT₀_edge, u_mem := hu₀, v_mem := hv₀, adj := huv₀, blk := blk,
        x := x.val, x_mem := x.property, x_ne_u := hx.1,
        z := blk.extNbr x, hz_eq := rfl, z_ne_v := hx.2 }
    let nextStep : AkbariStep G Δ r m → AkbariStep G Δ r m := fun st ↦
      let T' := insert st.x (st.T.erase st.u)
      have hxT₀ : st.x ∉ st.T.erase st.u := st.blk.disj st.x st.x_mem
      have hxT : st.x ∉ st.T := fun h ↦ hxT₀ (Finset.mem_erase.mpr ⟨st.x_ne_u, h⟩)
      have hT'_card : T'.card = r := by
        rw [Finset.card_insert_of_notMem hxT₀, Finset.card_erase_of_mem st.u_mem, st.T_card]
        have hr_pos : 1 ≤ r := by
          have := hr ▸ G.one_le_chromaticVertexStability
          exact_mod_cast this
        omega
      have hT'_col : (G.induce (T' : Set V)ᶜ).Colorable (Δ - 1) := by
        have hother : (G.induce {w : V | w ∉ st.T.erase st.u ∧ w ∉ st.blk.B}).Colorable (Δ - 1) :=
          colorable_induce_mono (S := {w : V | w ∉ st.T.erase st.u ∧ w ∉ st.blk.B})
            (T := (st.T : Set V)ᶜ) (fun w ⟨hw0, hwB⟩ hwT ↦ by
              by_cases hwu : w = st.u
              · exact hwB (hwu ▸ st.blk.u_mem)
              · exact hw0 (Finset.mem_erase.mpr ⟨hwu, hwT⟩)) st.T_col
        obtain ⟨c₁⟩ := hother
        obtain ⟨c₂⟩ := st.blk.erase_col st.x st.x_mem
        refine ⟨Coloring.mk (fun v ↦ if hv : v.val ∈ st.blk.B then
          c₂ ⟨v.val, Finset.mem_erase.mpr ⟨fun heq ↦ v.property (Finset.mem_coe.mpr
            (heq ▸ Finset.mem_insert_self st.x _)), hv⟩⟩
          else c₁ ⟨v.val, fun hv0 ↦ v.property
            (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hv0)), hv⟩) ?_⟩
        intro ⟨a, ha⟩ ⟨b, hb⟩ hab
        have hab' : G.Adj a b := hab
        have haT₀ : a ∉ st.T.erase st.u :=
          fun h ↦ ha (Finset.mem_coe.mpr (Finset.mem_insert_of_mem h))
        have hbT₀ : b ∉ st.T.erase st.u :=
          fun h ↦ hb (Finset.mem_coe.mpr (Finset.mem_insert_of_mem h))
        by_cases haB : a ∈ st.blk.B <;> by_cases hbB : b ∈ st.blk.B
        · simp only [haB, hbB, ↓reduceDIte]; exact c₂.valid hab'
        · exact (hbB (st.blk.boundary a haB b hbT₀ hab')).elim
        · exact (haB (st.blk.boundary b hbB a haT₀ hab'.symm)).elim
        · simp only [haB, hbB, ↓reduceDIte]; exact c₁.valid hab'
      have hT'_edge : finsetEdgeCount G T' = m := by
        have heq := finsetEdgeCount_insert_erase G st.u_mem hxT
        have hu_le1 := neighborFinset_inter_card_le_one_of_opt hdeg hchi hΔ hr st.T_card st.T_col
          st.u_mem
        have hu_ge1 : 1 ≤ (G.neighborFinset st.u ∩ st.T).card :=
          Finset.card_pos.mpr ⟨st.v, Finset.mem_inter.mpr
            ⟨(mem_neighborFinset G _ _).mpr st.adj, st.v_mem⟩⟩
        have hu_eq1 : (G.neighborFinset st.u ∩ st.T).card = 1 := le_antisymm hu_le1 hu_ge1
        have hx_ge1 : 1 ≤ (G.neighborFinset st.x ∩ (st.T.erase st.u)).card :=
          Finset.card_pos.mpr ⟨st.z, Finset.mem_inter.mpr ⟨(mem_neighborFinset G _ _).mpr
            (st.hz_eq ▸ st.blk.extNbr_adj st.x st.x_mem),
            st.hz_eq ▸ st.blk.extNbr_mem_erase st.x st.x_mem⟩⟩
        have hx_le1 : (G.neighborFinset st.x ∩ (st.T.erase st.u)).card ≤ 1 := by
          have hsub : G.neighborFinset st.x ∩ (st.T.erase st.u) ⊆ {st.z} := fun w hw ↦ by
            rw [Finset.mem_singleton]
            obtain ⟨hwN, hwT₀⟩ := Finset.mem_inter.mp hw
            exact st.hz_eq ▸ st.blk.extNbr_unique st.x st.x_mem w
              ((mem_neighborFinset G _ _).mp hwN) (fun hwB ↦ st.blk.disj w hwB hwT₀)
          exact (Finset.card_le_card hsub).trans_eq (Finset.card_singleton st.z)
        have hx_eq1 : (G.neighborFinset st.x ∩ (st.T.erase st.u)).card = 1 :=
          le_antisymm hx_le1 hx_ge1
        have heq' : finsetEdgeCount G T' + 2 * 1 = finsetEdgeCount G st.T + 2 * 1 := by
          simpa [T', hu_eq1, hx_eq1] using heq
        have := st.T_edge
        omega
      have hT'_min : ∀ T'' : Finset V, T''.card = r → (G.induce (T'' : Set V)ᶜ).Colorable (Δ - 1) →
          finsetEdgeCount G T' ≤ finsetEdgeCount G T'' := fun T'' h1 h2 ↦
        hT'_edge ▸ hmin_all T'' h1 h2
      have hzT' : st.z ∈ T' :=
        Finset.mem_insert_of_mem (st.hz_eq ▸ st.blk.extNbr_mem_erase st.x st.x_mem)
      have hxT' : st.x ∈ T' := Finset.mem_insert_self _ _
      have hzx_adj : G.Adj st.z st.x := (st.hz_eq ▸ st.blk.extNbr_adj st.x st.x_mem).symm
      let blk' := akbariBlockOfMinimal hdeg hchi hΔ hr hT'_card hT'_col hT'_min hzT' hxT' hzx_adj
      let x' := Classical.choose blk'.exists_diff_partner
      have hx' := Classical.choose_spec blk'.exists_diff_partner
      { T := T', u := st.z, v := st.x, T_card := hT'_card, T_col := hT'_col,
        T_edge := hT'_edge, u_mem := hzT', v_mem := hxT', adj := hzx_adj, blk := blk',
        x := x'.val, x_mem := x'.property, x_ne_u := hx'.1,
        z := blk'.extNbr x', hz_eq := rfl, z_ne_v := hx'.2 }
    let seq : ℕ → AkbariStep G Δ r m := Nat.rec step0 (fun _ st ↦ nextStep st)
    have hdisj : ∀ k : ℕ, ∀ j < k, Disjoint (seq j).blk.B (seq k).blk.B := by
      intro k
      induction k using Nat.strong_induction_on with
      | ind k ih =>
        intro j hjk
        have hdisj_lt : ∀ a < k, ∀ b < k, a < b → Disjoint (seq a).blk.B (seq b).blk.B :=
          fun a _ b hbk hab ↦ ih b hbk a hab
        obtain ⟨d, hd⟩ : ∃ d, k - 1 - j = d := ⟨k - 1 - j, rfl⟩
        induction d using Nat.strong_induction_on generalizing j with
        | ind d ih_j =>
        have hdisj_gt_j : ∀ m, j < m → m < k → Disjoint (seq m).blk.B (seq k).blk.B :=
          fun m hjm hmk ↦ ih_j (k - 1 - m) (by omega) m hmk rfl
        have hstep_inv : ∀ s, j < s → s ≤ k →
            (seq j).x ∈ (seq s).T ∧ (seq s).u ≠ (seq j).x ∧
            (∀ w ∈ (seq j).blk.B, w ∈ (seq s).T ↔ w = (seq j).x) := by
          intro s hjs hsk
          induction s with
          | zero => omega
          | succ m ih_s =>
            have hT_succ : (seq (m + 1)).T = insert (seq m).x ((seq m).T.erase (seq m).u) := rfl
            have hu_succ : (seq (m + 1)).u = (seq m).z := rfl
            by_cases hjm : j = m
            · subst hjm
              refine ⟨Finset.mem_insert_self _ _, ?_, ?_⟩
              · rw [hu_succ]
                intro heq
                exact (seq j).blk.disj (seq j).x (seq j).x_mem
                  (heq ▸ (seq j).hz_eq ▸ (seq j).blk.extNbr_mem_erase _ (seq j).x_mem)
              · intro w hwB
                rw [hT_succ, Finset.mem_insert]
                constructor
                · rintro (rfl | hw_er)
                  · rfl
                  · exact ((seq j).blk.disj w hwB hw_er).elim
                · rintro rfl; exact Or.inl rfl
            · have hjm' : j < m := by omega
              obtain ⟨hx_m, hu_ne_m, hmem_m⟩ := ih_s hjm' (by omega)
              have hx_succ : (seq j).x ∈ (seq (m + 1)).T := by
                rw [hT_succ]
                exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hu_ne_m.symm, hx_m⟩)
              have hxm_not : (seq m).x ∉ (seq j).blk.B := fun hmem ↦
                Finset.disjoint_left.mp (hdisj_lt j (by omega) m (by omega) hjm') hmem (seq m).x_mem
              have hu_ne_succ : (seq (m + 1)).u ≠ (seq j).x := by
                rw [hu_succ]
                intro heq
                have hadj_x : G.Adj (seq j).x (seq m).x :=
                  heq ▸ ((seq m).hz_eq ▸ (seq m).blk.extNbr_adj (seq m).x (seq m).x_mem).symm
                have hxm_eq_zj : (seq m).x = (seq j).z :=
                  (seq j).hz_eq ▸ (seq j).blk.extNbr_unique (seq j).x (seq j).x_mem (seq m).x
                    hadj_x hxm_not
                have hzj_in : (seq j).z ∈ (seq (j + 1)).blk.B := (seq (j + 1)).blk.u_mem
                have hxm_in : (seq m).x ∈ (seq m).blk.B := (seq m).x_mem
                rw [← hxm_eq_zj] at hzj_in
                by_cases hjm1 : j + 1 = m
                · exact (seq m).x_ne_u (hjm1 ▸ hxm_eq_zj)
                · exact Finset.disjoint_left.mp
                    (hdisj_lt (j + 1) (by omega) m (by omega) (by omega))
                    hzj_in hxm_in
              refine ⟨hx_succ, hu_ne_succ, fun w hwB ↦ ?_⟩
              rw [hT_succ, Finset.mem_insert]
              constructor
              · rintro (rfl | hw_er)
                · exact (hxm_not hwB).elim
                · exact (hmem_m w hwB).mp (Finset.mem_of_mem_erase hw_er)
              · rintro rfl; exact Or.inr (Finset.mem_erase.mpr ⟨hu_ne_m.symm, hx_m⟩)
        obtain ⟨hxk, huk_ne, hmem_k⟩ := hstep_inv k hjk le_rfl
        have hxk_not_B : (seq j).x ∉ (seq k).blk.B := fun h ↦
          (seq k).blk.disj _ h (Finset.mem_erase.mpr ⟨huk_ne.symm, hxk⟩)
        by_contra hnot_disj
        rw [Finset.not_disjoint_iff] at hnot_disj
        obtain ⟨y₀, hy₀j, hy₀k⟩ := hnot_disj
        have hBj_er_sub : (seq j).blk.B.erase (seq j).x ⊆ (seq k).blk.B := by
          intro w hw
          obtain ⟨hw_ne, hwBj⟩ := Finset.mem_erase.mp hw
          have hconn_er := (seq j).blk.erase_conn (seq j).x (seq j).x_mem
          have hy₀_er : y₀ ∈ (seq j).blk.B.erase (seq j).x :=
            Finset.mem_erase.mpr ⟨fun h ↦ hxk_not_B (h ▸ hy₀k), hy₀j⟩
          obtain ⟨p⟩ := hconn_er ⟨y₀, hy₀_er⟩ ⟨w, hw⟩
          have hwalk : ∀ {a b : (((seq j).blk.B.erase (seq j).x : Finset V) : Set V)},
              (G.induce (((seq j).blk.B.erase (seq j).x : Finset V) : Set V)).Walk a b →
              a.val ∈ (seq k).blk.B → b.val ∈ (seq k).blk.B := by
            intro a b q
            induction q with
            | nil => exact id
            | @cons a₁ a₂ _ ha₁₂ _ ih_w =>
              intro ha₁k
              have hbT₀ : a₂.val ∉ (seq k).T.erase (seq k).u := fun hmem ↦
                (Finset.mem_erase.mp a₂.property).1
                  ((hmem_k a₂.val (Finset.mem_of_mem_erase a₂.property)).mp
                    (Finset.mem_of_mem_erase hmem))
              exact ih_w ((seq k).blk.boundary a₁.val ha₁k a₂.val hbT₀ ha₁₂)
          exact hwalk p hy₀k
        have hnbr_xj : ∀ w ∈ (G.induce ((seq j).blk.B : Set V)).neighborFinset
            ⟨(seq j).x, (seq j).x_mem⟩, (seq j).blk.extNbr ⟨w.val, w.property⟩ = (seq k).u := by
          intro w hw
          have hwadj : (G.induce ((seq j).blk.B : Set V)).Adj ⟨(seq j).x, (seq j).x_mem⟩ w :=
            (mem_neighborFinset (G.induce ((seq j).blk.B : Set V)) _ _).mp hw
          have hw_er : w.val ∈ (seq j).blk.B.erase (seq j).x :=
            Finset.mem_erase.mpr ⟨fun h ↦ hwadj.ne (Subtype.ext h.symm), w.property⟩
          have hw_Bk : w.val ∈ (seq k).blk.B := hBj_er_sub hw_er
          have hxj_adj_w : G.Adj (seq j).x w.val := hwadj
          have hadj_w_ext : G.Adj w.val ((seq j).blk.extNbr ⟨w.val, w.property⟩) :=
            (seq j).blk.extNbr_adj w.val w.property
          have hext_in_Bk : (seq j).blk.extNbr ⟨w.val, w.property⟩ ∈ (seq k).blk.B := by
            by_contra hext_not_Bk
            have h1 := (seq k).blk.extNbr_unique w.val hw_Bk (seq j).x hxj_adj_w.symm hxk_not_B
            have h2 := (seq k).blk.extNbr_unique w.val hw_Bk _ hadj_w_ext hext_not_Bk
            have hxeq : (seq j).x = (seq j).blk.extNbr ⟨w.val, w.property⟩ := h1.trans h2.symm
            exact (seq j).blk.disj (seq j).x (seq j).x_mem
              (hxeq ▸ (seq j).blk.extNbr_mem_erase w.val w.property)
          have hext_not_Tk₀ : (seq j).blk.extNbr ⟨w.val, w.property⟩ ∉ (seq k).T.erase (seq k).u :=
            (seq k).blk.disj _ hext_in_Bk
          have hext_in_Tj : (seq j).blk.extNbr ⟨w.val, w.property⟩ ∈ (seq j).T :=
            Finset.mem_of_mem_erase ((seq j).blk.extNbr_mem_erase w.val w.property)
          have hex_erased : ∀ s, j ≤ s → s ≤ k →
              ∀ q, q ∈ (seq j).T → q ∉ (seq s).T.erase (seq s).u →
              q = (seq s).u ∨ ∃ a, j ≤ a ∧ a < s ∧ (q = (seq a).u ∨ q = (seq a).z) := by
            intro s hjs' hsk' q hqTj hq_not
            induction s with
            | zero =>
              have hj0 : j = 0 := by omega
              subst hj0
              by_cases hqu : q = (seq 0).u
              · exact Or.inl hqu
              · exact (hq_not (Finset.mem_erase.mpr ⟨hqu, hqTj⟩)).elim
            | succ m' ih_er =>
              by_cases hjm : j = m' + 1
              · subst hjm
                by_cases hqu : q = (seq (m' + 1)).u
                · exact Or.inl hqu
                · exact (hq_not (Finset.mem_erase.mpr ⟨hqu, hqTj⟩)).elim
              · have hjm' : j ≤ m' := by omega
                by_cases hqu_succ : q = (seq (m' + 1)).u
                · exact Or.inl hqu_succ
                · have hq_not_Tsucc : q ∉ (seq (m' + 1)).T := fun h ↦
                    hq_not (Finset.mem_erase.mpr ⟨hqu_succ, h⟩)
                  have hT_succ :
                      (seq (m' + 1)).T = insert (seq m').x ((seq m').T.erase (seq m').u) := rfl
                  have hq_not_er_m : q ∉ (seq m').T.erase (seq m').u := fun h ↦
                    hq_not_Tsucc (hT_succ ▸ Finset.mem_insert_of_mem h)
                  rcases ih_er hjm' (by omega) hq_not_er_m with hqu_m | ⟨a, ha1, ha2, haeq⟩
                  · exact Or.inr ⟨m', hjm', Nat.lt_succ_self m', Or.inl hqu_m⟩
                  · exact Or.inr ⟨a, ha1, Nat.lt_succ_of_lt ha2, haeq⟩
          rcases hex_erased k (by omega) le_rfl _ hext_in_Tj hext_not_Tk₀ with
              h_eq_uk | ⟨a, ha1, ha2, haeq⟩
          · exact h_eq_uk
          · have h_eq_za : ∃ b, j ≤ b ∧ b < k ∧
                (seq j).blk.extNbr ⟨w.val, w.property⟩ = (seq b).z := by
              rcases haeq with h_ua | h_za
              · by_cases haj : a = j
                · exfalso
                  have he_er := (seq j).blk.extNbr_mem_erase w.val w.property
                  have he_eq_uj : (seq j).blk.extNbr ⟨w.val, w.property⟩ = (seq j).u :=
                    h_ua.trans (congrArg (fun n ↦ (seq n).u) haj)
                  rw [he_eq_uj] at he_er
                  exact Finset.notMem_erase _ _ he_er
                · obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
                  exact ⟨b, by omega, by omega, h_ua⟩
              · exact ⟨a, ha1, ha2, h_za⟩
            obtain ⟨b, hb1, hb2, h_eq_zb⟩ := h_eq_za
            by_cases hb1_k : b + 1 = k
            · exact h_eq_zb.trans (by rw [← hb1_k])
            · have hzb_in : (seq b).z ∈ (seq (b + 1)).blk.B := (seq (b + 1)).blk.u_mem
              rw [← h_eq_zb] at hzb_in
              exact (Finset.disjoint_left.mp (hdisj_gt_j (b + 1) (by omega) (by omega))
                hzb_in hext_in_Bk).elim
        have hk_pos : 0 < k := by omega
        obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk_pos.ne'
        by_cases hjk' : j = k'
        · subst hjk'
          exact akbari_case_eq_absurd hΔ hdeg hchi hm0 hmin_all hr (seq j) (seq (j + 1)) rfl rfl
            hnbr_xj
        · exact akbari_case_lt_absurd hΔ hdeg hchi hr seq j k' (by omega) hdisj_lt
            (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) hxk huk_ne hmem_k hnbr_xj
    have hsum_card : ∑ i : Fin (Fintype.card V + 1), (seq i.val).blk.B.card ≤ Fintype.card V := by
      rw [← Finset.card_biUnion (fun i _ j _ hij ↦ by
        change Disjoint (seq i.val).blk.B (seq j.val).blk.B
        rcases lt_or_gt_of_ne (Fin.val_injective.ne hij) with hlt | hlt
        · exact hdisj j.val i.val hlt
        · exact (hdisj i.val j.val hlt).symm)]
      exact Finset.card_le_univ _
    have hge_card : Fintype.card V + 1 ≤ ∑ i : Fin (Fintype.card V + 1), (seq i.val).blk.B.card :=
      calc Fintype.card V + 1
          = ∑ _i : Fin (Fintype.card V + 1), 1 := by simp
        _ ≤ ∑ i : Fin (Fintype.card V + 1), (seq i.val).blk.B.card :=
            Finset.sum_le_sum fun i _ ↦ Finset.card_pos.mpr ⟨(seq i.val).u, (seq i.val).blk.u_mem⟩
    omega

/-- **Theorem of Akbari, Beikmohammadi, Klavžar, and Movarraei (2022)**: every finite simple graph
satisfying `(G.maxDegree : ℕ∞) ≤ G.chromaticNumber` has
`G.chromaticVertexStability = G.indepChromaticVertexStability`. -/
theorem chromaticVertexStability_eq_indepChromaticVertexStability_of_maxDegree_le
    [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (h : (G.maxDegree : ℕ∞) ≤ G.chromaticNumber) :
    G.chromaticVertexStability = G.indepChromaticVertexStability := by
  by_cases h2 : G.maxDegree ≤ 2
  · exact chromaticVertexStability_eq_indepChromaticVertexStability_of_maxDegree_le_two h2
  · have hΔ : 3 ≤ G.maxDegree := by omega
    refine le_antisymm G.chromaticVertexStability_le_indepChromaticVertexStability ?_
    have hle_succ : G.chromaticNumber ≤ (G.maxDegree + 1 : ℕ) :=
      chromaticNumber_le_maxDegree_add_one G
    have hne_top : G.chromaticNumber ≠ ⊤ :=
      (hle_succ.trans_lt (ENat.natCast_lt_top (G.maxDegree + 1))).ne
    set k := G.chromaticNumber.toNat
    have hk_eq : G.chromaticNumber = (k : ℕ∞) := (ENat.natCast_toNat hne_top).symm
    have hge_Δ : G.maxDegree ≤ k := by exact_mod_cast (hk_eq ▸ h)
    have hle_Δ1 : k ≤ G.maxDegree + 1 := by exact_mod_cast (hk_eq ▸ hle_succ)
    rcases (by omega : k = G.maxDegree ∨ k = G.maxDegree + 1) with hk | hk
    · exact akbari_chi_eq_maxDegree hΔ le_rfl (hk_eq.trans (by rw [hk]))
    · exact akbari_chi_eq_maxDegree_succ le_rfl (hk_eq.trans (by rw [hk, Nat.cast_add_one]))

/-- Integer-threshold corollary of Akbari–Beikmohammadi–Klavžar–Movarraei: if `G.maxDegree ≤ k`
and `(k : ℕ∞) ≤ G.chromaticNumber`, then
`G.chromaticVertexStability = G.indepChromaticVertexStability`. -/
theorem chromaticVertexStability_eq_indepChromaticVertexStability_of_maxDegree_le_nat
    [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hdeg : G.maxDegree ≤ k)
    (hchi : (k : ℕ∞) ≤ G.chromaticNumber) :
    G.chromaticVertexStability = G.indepChromaticVertexStability :=
  chromaticVertexStability_eq_indepChromaticVertexStability_of_maxDegree_le
    ((Nat.cast_le.mpr hdeg).trans hchi)

end Akbari

/-! ### 4. Sharpness Witness at $\Delta(G) = 3, \chi(G) = 2$ -/

section AkbariSharp

/-- The `8`-vertex tree witnessing sharpness of both $\Delta(G) \le 2$ and $\chi(G) \ge \Delta(G)$:
two paths `0 - 1 - 2` and `5 - 6 - 7` joined by the central path `1 - 3 - 4 - 6` (equivalently
`{a₁c₁, b₁c₁, c₁u₁, u₁u₂, u₂c₂, c₂a₂, c₂b₂}`). -/
@[expose]
def akbariSharpTree : SimpleGraph (Fin 8) :=
  SimpleGraph.fromRel fun x y : Fin 8 ↦
    (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 2) ∨ (x = 1 ∧ y = 3) ∨
    (x = 3 ∧ y = 4) ∨ (x = 4 ∧ y = 6) ∨ (x = 5 ∧ y = 6) ∨ (x = 6 ∧ y = 7)

/-- Computable `DecidableRel` instance for `SimpleGraph.akbariSharpTree`. -/
instance instDecidableRelAkbariSharpTree : DecidableRel akbariSharpTree.Adj :=
  fun x y ↦ inferInstanceAs (Decidable (x ≠ y ∧ (
    ((x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 2) ∨ (x = 1 ∧ y = 3) ∨
     (x = 3 ∧ y = 4) ∨ (x = 4 ∧ y = 6) ∨ (x = 5 ∧ y = 6) ∨ (x = 6 ∧ y = 7)) ∨
    ((y = 0 ∧ x = 1) ∨ (y = 1 ∧ x = 2) ∨ (y = 1 ∧ x = 3) ∨
     (y = 3 ∧ x = 4) ∨ (y = 4 ∧ x = 6) ∨ (y = 5 ∧ x = 6) ∨ (y = 6 ∧ x = 7)))))

/-- Definitional expansion of `SimpleGraph.akbariSharpTree`. -/
lemma akbariSharpTree_def :
    akbariSharpTree = SimpleGraph.fromRel (fun x y : Fin 8 ↦
      (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 2) ∨ (x = 1 ∧ y = 3) ∨
      (x = 3 ∧ y = 4) ∨ (x = 4 ∧ y = 6) ∨ (x = 5 ∧ y = 6) ∨ (x = 6 ∧ y = 7)) := by rfl

/-- Explicit adjacency characterization of `SimpleGraph.akbariSharpTree`. -/
@[simp, grind =]
lemma akbariSharpTree_adj_iff (x y : Fin 8) :
    akbariSharpTree.Adj x y ↔ x ≠ y ∧ (
      ((x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 2) ∨ (x = 1 ∧ y = 3) ∨
       (x = 3 ∧ y = 4) ∨ (x = 4 ∧ y = 6) ∨ (x = 5 ∧ y = 6) ∨ (x = 6 ∧ y = 7)) ∨
      ((y = 0 ∧ x = 1) ∨ (y = 1 ∧ x = 2) ∨ (y = 1 ∧ x = 3) ∨
       (y = 3 ∧ x = 4) ∨ (y = 4 ∧ x = 6) ∨ (y = 5 ∧ x = 6) ∨ (y = 6 ∧ x = 7))) := by rfl

private lemma connected_akbariSharpTree : akbariSharpTree.Connected := by
  have h10 : akbariSharpTree.Reachable 0 1 := Adj.reachable (by decide)
  have h12 : akbariSharpTree.Reachable 1 2 := Adj.reachable (by decide)
  have h13 : akbariSharpTree.Reachable 1 3 := Adj.reachable (by decide)
  have h34 : akbariSharpTree.Reachable 3 4 := Adj.reachable (by decide)
  have h46 : akbariSharpTree.Reachable 4 6 := Adj.reachable (by decide)
  have h65 : akbariSharpTree.Reachable 6 5 := Adj.reachable (by decide)
  have h67 : akbariSharpTree.Reachable 6 7 := Adj.reachable (by decide)
  have h0 : ∀ v : Fin 8, akbariSharpTree.Reachable 1 v := fun v ↦ by
    fin_cases v
    exacts [h10.symm, Reachable.refl 1, h12, h13, h13.trans h34,
      h13.trans (h34.trans (h46.trans h65)), h13.trans (h34.trans h46),
      h13.trans (h34.trans (h46.trans h67))]
  exact Connected.mk fun u v ↦ (h0 u).symm.trans (h0 v)

/-- `akbariSharpTree` is a tree on `Fin 8`. -/
theorem isTree_akbariSharpTree : akbariSharpTree.IsTree := by
  rw [isTree_iff_connected_and_card]
  refine ⟨connected_akbariSharpTree, ?_⟩
  rw [Nat.card_eq_fintype_card, ← edgeFinset_card, Nat.card_eq_fintype_card]
  decide

/-- `akbariSharpTree` has maximum degree `3`. -/
theorem maxDegree_akbariSharpTree : akbariSharpTree.maxDegree = 3 := by decide

/-- `akbariSharpTree` has chromatic number `2`. -/
theorem chromaticNumber_akbariSharpTree : akbariSharpTree.chromaticNumber = 2 := by
  have h2 : akbariSharpTree.Colorable 2 := by
    refine ⟨Coloring.mk (fun v ↦
      if v = 0 ∨ v = 2 ∨ v = 3 ∨ v = 6 then 0 else 1) ?_⟩
    decide
  have hge : (2 : ℕ∞) ≤ akbariSharpTree.chromaticNumber :=
    two_le_chromaticNumber_of_adj (show akbariSharpTree.Adj 0 1 by decide)
  exact le_antisymm h2.chromaticNumber_le hge

/-- `akbariSharpTree` has clique number `2`. -/
theorem cliqueNum_akbariSharpTree : akbariSharpTree.cliqueNum = 2 := by
  have hle : akbariSharpTree.cliqueNum ≤ 2 := by
    exact_mod_cast (chromaticNumber_akbariSharpTree ▸
      akbariSharpTree.cliqueNum_le_chromaticNumber :
      (akbariSharpTree.cliqueNum : ℕ∞) ≤ 2)
  have h2 : akbariSharpTree.IsClique (({0, 1} : Finset (Fin 8)) : Set (Fin 8)) := by decide
  have hge : 2 ≤ akbariSharpTree.cliqueNum := by simpa using h2.card_le_cliqueNum
  omega

/-- `akbariSharpTree` has clique vertex stability `3`. -/
theorem cliqueVertexStability_akbariSharpTree :
    akbariSharpTree.cliqueVertexStability = 3 := by
  have hle : akbariSharpTree.cliqueVertexStability ≤ 3 := by
    refine (akbariSharpTree.cliqueVertexStability_le_card_of_forall_isNClique_inter_nonempty
        (S := {1, 3, 6}) ?_).trans_eq (by decide)
    intro K hK
    rw [cliqueNum_akbariSharpTree] at hK
    have hK2 : K.card = 2 := hK.card_eq
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < K.card)
    have hadj : akbariSharpTree.Adj u v := hK.isClique hu hv huv
    have hcov : ∀ a b : Fin 8, akbariSharpTree.Adj a b →
        a ∈ ({1, 3, 6} : Finset (Fin 8)) ∨ b ∈ ({1, 3, 6} : Finset (Fin 8)) := by decide
    rcases hcov u v hadj with hu3 | hv3
    · exact ⟨u, Finset.mem_inter.mpr ⟨hu3, hu⟩⟩
    · exact ⟨v, Finset.mem_inter.mpr ⟨hv3, hv⟩⟩
  have hge : (3 : ℕ∞) ≤ akbariSharpTree.cliqueVertexStability := by
    let K : Fin 3 → Finset (Fin 8)
      | 0 => {0, 1}
      | 1 => {3, 4}
      | 2 => {6, 7}
    have hcl : ∀ i : Fin 3, akbariSharpTree.IsNClique akbariSharpTree.cliqueNum (K i) := by
      rw [cliqueNum_akbariSharpTree]
      intro i; fin_cases i <;> decide
    have hdisj : Pairwise fun i j : Fin 3 ↦ Disjoint (K i) (K j) := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [K]
    simpa using card_le_cliqueVertexStability_of_pairwise_disjoint_isNClique hcl hdisj
  exact le_antisymm hle hge

/-- `akbariSharpTree` has chromatic vertex stability `3`. -/
theorem chromaticVertexStability_akbariSharpTree :
    akbariSharpTree.chromaticVertexStability = 3 := by
  have hbridge : (akbariSharpTree.cliqueNum : ℕ∞) = akbariSharpTree.chromaticNumber := by
    rw [cliqueNum_akbariSharpTree, chromaticNumber_akbariSharpTree]; rfl
  have hle : akbariSharpTree.chromaticVertexStability ≤ 3 := by
    have h1 :
        (akbariSharpTree.induce (({1, 3, 6} : Finset (Fin 8)) : Set (Fin 8))ᶜ).Colorable 1 := by
      rw [colorable_one_iff]
      ext ⟨a, ha⟩ ⟨b, hb⟩
      simp only [induce_adj, bot_adj, iff_false]
      have hbot : ∀ u v : Fin 8, u ∉ ({1, 3, 6} : Finset (Fin 8)) →
          v ∉ ({1, 3, 6} : Finset (Fin 8)) → ¬ akbariSharpTree.Adj u v := by decide
      exact hbot a b ha hb
    have hlt := (chromaticNumber_induce_compl_lt_iff_colorable
      chromaticNumber_akbariSharpTree (by decide)).mpr h1
    exact (akbariSharpTree.chromaticVertexStability_le_card_of_lt hlt).trans_eq (by decide)
  exact le_antisymm hle
    (cliqueVertexStability_akbariSharpTree ▸
      cliqueVertexStability_le_chromaticVertexStability_of_cliqueNum_eq hbridge)

private lemma four_le_card_of_isIndepSet_of_vertexCover_akbariSharpTree {S : Finset (Fin 8)}
    (hI : akbariSharpTree.IsIndepSet (S : Set (Fin 8)))
    (hcov : ∀ u v : Fin 8, akbariSharpTree.Adj u v → u ∈ S ∨ v ∈ S) : 4 ≤ #S := by
  have h01 : 0 ∈ S ∨ 1 ∈ S := hcov 0 1 (by decide)
  have h21 : 2 ∈ S ∨ 1 ∈ S := hcov 2 1 (by decide)
  have h34 : 3 ∈ S ∨ 4 ∈ S := hcov 3 4 (by decide)
  have h56 : 5 ∈ S ∨ 6 ∈ S := hcov 5 6 (by decide)
  have h76 : 7 ∈ S ∨ 6 ∈ S := hcov 7 6 (by decide)
  have h13 : 1 ∈ S → 3 ∉ S := fun h1 h3 ↦ hI h1 h3 (by decide) (by decide)
  have h46 : 6 ∈ S → 4 ∉ S := fun h6 h4 ↦ hI h6 h4 (by decide) (by decide)
  by_cases h1 : (1 : Fin 8) ∈ S <;> by_cases h6 : (6 : Fin 8) ∈ S
  · exact absurd h34 (not_or.mpr ⟨h13 h1, h46 h6⟩)
  · have h5 : (5 : Fin 8) ∈ S := h56.resolve_right h6
    have h7 : (7 : Fin 8) ∈ S := h76.resolve_right h6
    have h4 : (4 : Fin 8) ∈ S := h34.resolve_left (h13 h1)
    have hsub : ({1, 4, 5, 7} : Finset (Fin 8)) ⊆ S := fun x hx ↦ by fin_cases hx <;> assumption
    exact (by decide : ({1, 4, 5, 7} : Finset (Fin 8)).card = 4) ▸ Finset.card_le_card hsub
  · have h0 : (0 : Fin 8) ∈ S := h01.resolve_right h1
    have h2 : (2 : Fin 8) ∈ S := h21.resolve_right h1
    have h3 : (3 : Fin 8) ∈ S := h34.resolve_right (h46 h6)
    have hsub : ({0, 2, 3, 6} : Finset (Fin 8)) ⊆ S := fun x hx ↦ by fin_cases hx <;> assumption
    exact (by decide : ({0, 2, 3, 6} : Finset (Fin 8)).card = 4) ▸ Finset.card_le_card hsub
  · have h0 : (0 : Fin 8) ∈ S := h01.resolve_right h1
    have h2 : (2 : Fin 8) ∈ S := h21.resolve_right h1
    have h5 : (5 : Fin 8) ∈ S := h56.resolve_right h6
    have h7 : (7 : Fin 8) ∈ S := h76.resolve_right h6
    have hsub : ({0, 2, 5, 7} : Finset (Fin 8)) ⊆ S := fun x hx ↦ by fin_cases hx <;> assumption
    exact (by decide : ({0, 2, 5, 7} : Finset (Fin 8)).card = 4) ▸ Finset.card_le_card hsub

/-- `akbariSharpTree` has independent chromatic vertex stability `4`. -/
theorem indepChromaticVertexStability_akbariSharpTree :
    akbariSharpTree.indepChromaticVertexStability = 4 := by
  have hle : akbariSharpTree.indepChromaticVertexStability ≤ 4 := by
    simpa using indepChromaticVertexStability_le_card_div chromaticNumber_akbariSharpTree
      (by decide)
  have hge : (4 : ℕ∞) ≤ akbariSharpTree.indepChromaticVertexStability := by
    rw [show (4 : ℕ∞) = ((4 : ℕ) : ℕ∞) from rfl, natCast_le_indepChromaticVertexStability_iff]
    intro S hI hlt
    have hS1 := (chromaticNumber_induce_compl_lt_iff_colorable
      chromaticNumber_akbariSharpTree (by decide)).mp hlt
    rw [colorable_one_iff] at hS1
    refine four_le_card_of_isIndepSet_of_vertexCover_akbariSharpTree hI fun u v huv ↦ ?_
    by_contra! hnot
    have hadj : (akbariSharpTree.induce (S : Set (Fin 8))ᶜ).Adj
        ⟨u, hnot.1⟩ ⟨v, hnot.2⟩ := huv
    rw [hS1] at hadj
    exact hadj
  exact le_antisymm hle hge

/-- `akbariSharpTree` has independent clique vertex stability `4`. -/
theorem indepCliqueVertexStability_akbariSharpTree :
    akbariSharpTree.indepCliqueVertexStability = 4 := by
  have hbridge : (akbariSharpTree.cliqueNum : ℕ∞) = akbariSharpTree.chromaticNumber := by
    rw [cliqueNum_akbariSharpTree, chromaticNumber_akbariSharpTree]; rfl
  refine le_antisymm
    ((indepCliqueVertexStability_le_indepChromaticVertexStability_of_cliqueNum_eq
      hbridge).trans_eq indepChromaticVertexStability_akbariSharpTree) ?_
  rw [show (4 : ℕ∞) = ((4 : ℕ) : ℕ∞) from rfl, natCast_le_indepCliqueVertexStability_iff]
  intro S hI hlt
  rw [cliqueNum_induce_compl_lt_iff, cliqueNum_akbariSharpTree] at hlt
  refine four_le_card_of_isIndepSet_of_vertexCover_akbariSharpTree hI fun u v huv ↦ ?_
  have hK : akbariSharpTree.IsNClique 2 ({u, v} : Finset (Fin 8)) :=
    ⟨by simpa using isClique_pair.mpr fun _ ↦ huv, Finset.card_pair huv.ne⟩
  obtain ⟨w, hw⟩ := hlt {u, v} hK
  obtain ⟨hwS, hwuv⟩ := Finset.mem_inter.mp hw
  rcases Finset.mem_insert.mp hwuv with rfl | hw'
  · exact Or.inl hwS
  · exact Or.inr (Finset.mem_singleton.mp hw' ▸ hwS)

/-- **Sharpness witness at $\Delta(G) = 3, \chi(G) = 2$**: `akbariSharpTree` is an `8`-vertex
tree satisfying `maxDegree = 3`, `chromaticNumber = 2`, `cliqueNum = 2`, and
`vs_χ = vs_ω = 3 < 4 = ivs_ω = ivs_χ`. -/
theorem akbariSharpTree_witness :
    akbariSharpTree.IsTree ∧
    akbariSharpTree.maxDegree = 3 ∧
    akbariSharpTree.chromaticNumber = 2 ∧
    akbariSharpTree.cliqueNum = 2 ∧
    akbariSharpTree.chromaticVertexStability = 3 ∧
    akbariSharpTree.cliqueVertexStability = 3 ∧
    akbariSharpTree.indepCliqueVertexStability = 4 ∧
    akbariSharpTree.indepChromaticVertexStability = 4 :=
  ⟨isTree_akbariSharpTree, maxDegree_akbariSharpTree, chromaticNumber_akbariSharpTree,
   cliqueNum_akbariSharpTree, chromaticVertexStability_akbariSharpTree,
   cliqueVertexStability_akbariSharpTree, indepCliqueVertexStability_akbariSharpTree,
   indepChromaticVertexStability_akbariSharpTree⟩

end AkbariSharp

end SimpleGraph
