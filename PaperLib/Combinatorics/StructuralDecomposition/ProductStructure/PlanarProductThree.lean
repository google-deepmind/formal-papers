module

public import PaperLib.Combinatorics.StructuralDecomposition.ProductStructure.DiskInduction

/-!
# Three-Arc Oriented Sperner Ear-Peeling Induction (`tw = 3, c = 3`)

This module proves `exists_diskInv_three`, the 3-arc oriented Sperner ear-peeling induction for the
planar graph product structure theorem of Dujmović–Joret–Micek–Morin–Ueckerdt–Wood (2020),
Theorem 15 (`tw(H) ≤ 3`, `G ⊑ (H ⊠ P_n) ⊠ K_3`).

## References

* Sergey Pupyrev, *A Gap in the 42-Queue Layout Algorithm for Planar Graphs*, arXiv:2608.05508
  (2026) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.ProductStructure

open _root_.SimpleGraph Equiv Equiv.Perm

universe u

section ThreeArcInduction

variable {V : Type u} [Finite V] {T : SimpleGraph V}

/-- Compresses an ear `ArcDecomp` whose bags are `[B_a, B_b]` plus at most 2 `Y`-subsets (possibly
with one `Y`-subset at the front) into an `ArcDecomp` of length `≤ 3` with all bags in
`{B_a, B_b} ∪ optBagList Y`. -/
private theorem compressEarBags {M : PlanarMap T} {D_ear : Disk M} (AD_ear : ArcDecomp D_ear)
    (B_a B_b Y : Finset V) (hdisj_a : _root_.Disjoint B_a Y) (hdisj_b : _root_.Disjoint B_b Y)
    (hY_disj_int : ∀ v ∈ Y, v ∉ intVerts M D_ear.faces)
    (hform : (∃ tail : List (Finset V), tail.length ≤ 2 ∧ (∀ Z ∈ tail, Z ⊆ Y) ∧
        AD_ear.bags = [B_a, B_b] ++ tail) ∨
      (∃ (Z₀ : Finset V) (tail : List (Finset V)), tail.length ≤ 1 ∧ Z₀ ⊆ Y ∧
        (∀ Z ∈ tail, Z ⊆ Y) ∧ AD_ear.bags = [Z₀, B_a, B_b] ++ tail)) :
    ∃ AD' : ArcDecomp D_ear, AD'.arcs.length ≤ 3 ∧
      ∀ B ∈ AD'.bags, B = B_a ∨ B = B_b ∨ (Y.Nonempty ∧ B = Y) := by
  classical
  have hba_disj : ∀ B ∈ ([B_a, B_b] : List (Finset V)), _root_.Disjoint B Y := by
    intro B hB; simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
    rcases hB with rfl | rfl <;> assumption
  rcases hform with ⟨tail, ht_le, ht_sub, hbags⟩ | ⟨Z₀, tail, ht_le, hZ0, ht_sub, hbags⟩
  · obtain ⟨AD', hAD'_b⟩ := compressTail AD_ear [B_a, B_b] tail hbags ht_le Y ht_sub hba_disj
      hY_disj_int
    refine ⟨AD', by rw [AD'.len_eq, hAD'_b]; split_ifs <;> simp, fun B hB ↦ ?_⟩
    rw [hAD'_b] at hB
    rcases List.mem_append.mp hB with hp | ht
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    · split_ifs at ht with hnil
      · simp at ht
      · simp only [List.mem_singleton] at ht; subst ht
        obtain ⟨Z, hZ⟩ := List.exists_mem_of_ne_nil tail hnil
        have hZne : Z.Nonempty :=
          AD_ear.bags_nonempty Z (by rw [hbags]; exact List.mem_append_right _ hZ)
        exact Or.inr (Or.inr ⟨hZne.mono (ht_sub Z hZ), rfl⟩)
  · -- Rotate by 1 so `[Z₀, B_a, B_b] ++ tail` becomes `[B_a, B_b] ++ (tail ++ [Z₀])`.
    set AD_r := AD_ear.rotate 1
    have hlen_ge : 2 ≤ AD_ear.arcs.length := by rw [AD_ear.len_eq, hbags]; simp
    have hmod1 : 1 % AD_ear.arcs.length = 1 := Nat.mod_eq_of_lt (by omega)
    have hr_bags : AD_r.bags = [B_a, B_b] ++ (tail ++ [Z₀]) := by
      rw [AD_ear.rotate_bags 1, hmod1, hbags]
      simp
    have htail'_le : (tail ++ [Z₀]).length ≤ 2 := by simp; omega
    have htail'_sub : ∀ Z ∈ tail ++ [Z₀], Z ⊆ Y := by
      intro Z hZ; rcases List.mem_append.mp hZ with h1 | h2
      · exact ht_sub Z h1
      · rw [List.mem_singleton.mp h2]; exact hZ0
    obtain ⟨AD', hAD'_b⟩ := compressTail AD_r [B_a, B_b] (tail ++ [Z₀]) hr_bags htail'_le Y
      htail'_sub hba_disj hY_disj_int
    refine ⟨AD', by rw [AD'.len_eq, hAD'_b]; split_ifs <;> simp, fun B hB ↦ ?_⟩
    rw [hAD'_b] at hB
    rcases List.mem_append.mp hB with hp | ht
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    · split_ifs at ht with hnil
      · simp at ht
      · simp only [List.mem_singleton] at ht; subst ht
        have hZ0ne : Z₀.Nonempty := AD_ear.bags_nonempty Z₀ (by rw [hbags]; simp)
        exact Or.inr (Or.inr ⟨hZ0ne.mono hZ0, rfl⟩)

/-- Every triangulated disk with at most `3` boundary arcs admits a `DiskInv` of width `≤ 3` and
layered width `≤ 3`. -/
theorem exists_diskInv_three {M : PlanarMap T} (h2 : T.IsVertexConnected 2)
    (htri : ∀ d : T.Dart, (M.facePerm ^ 3) d = d) (hconn : T.Connected) (root : V) :
    ∀ (n : ℕ) (D : Disk M) (AD : ArcDecomp D),
      D.faces.card ≤ n → root ∉ intVerts M D.faces → AD.arcs.length ≤ 3 →
      Nonempty (DiskInv root 3 3 AD) := by
  classical
  intro n
  induction n with
  | zero =>
    intro D AD hn _ _
    have hpos := D.nonempty.card_pos
    omega
  | succ n ih =>
    intro D AD hn hroot hlen
    let ih' : ∀ (D' : Disk M) (AD' : ArcDecomp D'),
        D'.faces ⊆ D.faces → D'.faces.card < D.faces.card → AD'.arcs.length ≤ 3 →
          DiskInv root 3 3 AD' := fun D' AD' hsub hc hl ↦
      Classical.choice (ih D' AD' (by omega) (fun h ↦ hroot (intVerts_mono hsub h)) hl)
    by_cases hlt : AD.arcs.length < 3
    · exact DiskInv.stepLt h2 htri hconn hroot AD hlt (by omega) (by omega)
        (fun D' AD' hsub hc hl ↦ ⟨ih' D' AD' hsub hc hl⟩)
    · have hm3 : AD.arcs.length = 3 := by omega
      have hlenB : AD.bags.length = 3 := AD.len_eq ▸ hm3
      obtain ⟨d₀, hfD, hc0, hc1, hc2⟩ :=
        exists_pos_rainbow_face_three h2 htri hconn root hroot AD hm3
      set d₁ := M.facePerm d₀
      set d₂ := (M.facePerm ^ 2) d₀
      have hs0 : d₀.snd = d₁.fst := (M.facePerm_fst d₀).symm
      have hs1 : d₁.snd = d₂.fst := by
        change (M.facePerm d₀).snd = ((M.facePerm ^ 2) d₀).fst
        rw [pow_two, Perm.mul_apply, M.facePerm_fst]
      have hs2 : d₂.snd = d₀.fst := by
        have hper : M.facePerm d₂ = d₀ := by
          change (M.facePerm * M.facePerm ^ 2) d₀ = d₀; rw [← pow_succ', htri]
        rw [← M.facePerm_fst d₂, hper]
      have hf1 : faceOf M d₁ ∈ D.faces := by rw [faceOf_facePerm]; exact hfD
      have hf2 : faceOf M d₂ ∈ D.faces := by rw [faceOf_facePerm_pow]; exact hfD
      set u := d₀.fst; set v := d₁.fst; set w := d₂.fst
      set B₀ := AD.bags[0]'(by omega)
      set B₁ := AD.bags[1]'(by omega)
      set B₂ := AD.bags[2]'(by omega)
      have hAD_bags : AD.bags = [B₀, B₁, B₂] := by
        rw [← List.drop_zero (l := AD.bags),
          List.drop_eq_getElem_cons (by omega : 0 < AD.bags.length),
          show (0 : ℕ) + 1 = 1 by rfl,
          List.drop_eq_getElem_cons (by omega : 1 < AD.bags.length),
          show (1 : ℕ) + 1 = 2 by rfl,
          List.drop_eq_getElem_cons (by omega : 2 < AD.bags.length),
          List.drop_eq_nil_of_le (by omega)]
      have huV : u ∈ vertsOf M D.faces := (mem_vertsOf_iff M D.faces u).mpr ⟨d₀, hfD, rfl⟩
      have hvV : v ∈ vertsOf M D.faces := (mem_vertsOf_iff M D.faces v).mpr ⟨d₁, hf1, rfl⟩
      have hwV : w ∈ vertsOf M D.faces := (mem_vertsOf_iff M D.faces w).mpr ⟨d₂, hf2, rfl⟩
      have hu_bag : hitBdy hconn root D hroot u ∈ B₀ :=
        mem_bag_of_bdyColor_val AD (hitBdy_mem_bdyVerts hconn root hroot huV) (by omega)
          (by simpa using congrArg Fin.val hc0)
      have hv_bag : hitBdy hconn root D hroot v ∈ B₁ :=
        mem_bag_of_bdyColor_val AD (hitBdy_mem_bdyVerts hconn root hroot hvV) (by omega)
          (by simpa using congrArg Fin.val hc1)
      have hw_bag : hitBdy hconn root D hroot w ∈ B₂ :=
        mem_bag_of_bdyColor_val AD (hitBdy_mem_bdyVerts hconn root hroot hwV) (by omega)
          (by simpa using congrArg Fin.val hc2)
      set Y_u := vPathIntVerts hconn root D hroot u
      set Y_v := vPathIntVerts hconn root D hroot v
      set Y_w := vPathIntVerts hconn root D hroot w
      set Y := Y_u ∪ Y_v ∪ Y_w
      have hne_uv : hitBdy hconn root D hroot u ≠ hitBdy hconn root D hroot v := fun h ↦
        Finset.disjoint_left.mp (AD.bags_disjoint_of_ne (by omega : 0 < AD.bags.length)
          (by omega : 1 < AD.bags.length) (by omega)) hu_bag (h ▸ hv_bag)
      have hne_vw : hitBdy hconn root D hroot v ≠ hitBdy hconn root D hroot w := fun h ↦
        Finset.disjoint_left.mp (AD.bags_disjoint_of_ne (by omega : 1 < AD.bags.length)
          (by omega : 2 < AD.bags.length) (by omega)) hv_bag (h ▸ hw_bag)
      have hne_uw : hitBdy hconn root D hroot u ≠ hitBdy hconn root D hroot w := fun h ↦
        Finset.disjoint_left.mp (AD.bags_disjoint_of_ne (by omega : 0 < AD.bags.length)
          (by omega : 2 < AD.bags.length) (by omega)) hu_bag (h ▸ hw_bag)
      have hdisj_uv : _root_.Disjoint Y_u Y_v := vPathIntVerts_disjoint hconn root D hroot hne_uv
      have hdisj_vw : _root_.Disjoint Y_v Y_w := vPathIntVerts_disjoint hconn root D hroot hne_vw
      have hdisj_uw : _root_.Disjoint Y_u Y_w := vPathIntVerts_disjoint hconn root D hroot hne_uw
      have hY_sub_int : ∀ x ∈ Y, x ∈ intVerts M D.faces := by
        intro x hx
        rcases Finset.mem_union.mp hx with h12 | h3
        · rcases Finset.mem_union.mp h12 with h1 | h2'
          · exact (vPathIntVerts_subset_intVerts hconn root D hroot u x h1).1
          · exact (vPathIntVerts_subset_intVerts hconn root D hroot v x h2').1
        · exact (vPathIntVerts_subset_intVerts hconn root D hroot w x h3).1
      have hY_disj_old : ∀ B ∈ AD.bags, _root_.Disjoint B Y := by
        intro B hB; rw [Finset.disjoint_left]; intro x hxB hxY
        exact AD.bags_disj_int B hB x hxB (hY_sub_int x hxY)
      have hY_disj_B0 : _root_.Disjoint B₀ Y := hY_disj_old B₀ (List.getElem_mem _)
      have hY_disj_B1 : _root_.Disjoint B₁ Y := hY_disj_old B₁ (List.getElem_mem _)
      have hY_disj_B2 : _root_.Disjoint B₂ Y := hY_disj_old B₂ (List.getElem_mem _)
      let S : Finset (Finset V) := AD.bags.toFinset ∪ (optBagList Y).toFinset
      have hmemS : ∀ B, B ∈ S ↔ B ∈ AD.bags ∨ (Y.Nonempty ∧ B = Y) := by
        intro B; simp only [S, Finset.mem_union, List.mem_toFinset, mem_optBagList_iff]
      have hS_card : S.card ≤ 3 + 1 := by
        have h1 : S.card ≤ AD.bags.toFinset.card + (optBagList Y).toFinset.card :=
          Finset.card_union_le AD.bags.toFinset (optBagList Y).toFinset
        have h2' := List.toFinset_card_le AD.bags
        have h3' := List.toFinset_card_le (optBagList Y)
        have h4' := optBagList_length_le Y
        omega
      -- Helper to build a `ChildInv` from a compressed ear.
      let mkEarChild : ∀ (D_ear : Disk M) (AD_ear : ArcDecomp D_ear),
          D_ear.faces ⊆ D.faces → D_ear.faces.card < D.faces.card →
          AD_ear.arcs.length ≤ 3 →
          (∀ B ∈ AD_ear.bags, B ∈ S) →
          (∀ x ∈ Y, x ∉ intVerts M D_ear.faces) →
          ChildInv root 3 3 D S := fun D_ear AD_ear hsub hc hl hbags hYn ↦
        { disk := D_ear, ad := AD_ear, inv := ih' D_ear AD_ear hsub hc hl
          faces_sub := hsub, bags_sub := hbags
          S_disj_int := fun B hB x hx hint ↦ by
            rcases (hmemS B).mp hB with h1 | ⟨_, rfl⟩
            · exact AD.bags_disj_int B h1 x hx (intVerts_mono hsub hint)
            · exact hYn x hx hint }
      -- **Step 1**: Peel across `d₂` (from `w ∈ B₂` to `u ∈ B₀`), obtaining remainder `D₁` with
      -- `f ∈ D₁.faces`, `d₂ ∈ bdyDarts D₁`, `AD₁.bags = [B₀, B₁, B₂] ++ Y_w? ++ Y_u?`, and
      -- ear list `ears₁` (length 0 or 1).
      have hstep1 : ∃ (D₁ : Disk M) (AD₁ : ArcDecomp D₁) (ears₁ : List (ChildInv root 3 3 D S)),
          D₁.faces ⊆ D.faces ∧ faceOf M d₀ ∈ D₁.faces ∧ d₂ ∈ bdyDarts M D₁.faces ∧
          AD₁.bags = [B₀, B₁, B₂] ++ optBagList Y_w ++ optBagList Y_u ∧
          ears₁.Pairwise (fun c₁ c₂ ↦ _root_.Disjoint c₁.disk.faces c₂.disk.faces) ∧
          (∀ ch ∈ ears₁, _root_.Disjoint D₁.faces ch.disk.faces) ∧
          (∀ x ∈ Y_u, x ∉ intVerts M D₁.faces) ∧
          (∀ x ∈ Y_w, x ∉ intVerts M D₁.faces) ∧
          (∀ x ∈ intVerts M D.faces,
            x ∈ intVerts M D₁.faces ∨ x ∈ Y ∨
              ∃ ch ∈ ears₁, x ∈ intVerts M ch.disk.faces) := by
        by_cases hd₂_int : d₂ ∈ intDarts M D.faces
        · set ADr2 := AD.rotate 2
          have hmod2 : 2 % AD.arcs.length = 2 := Nat.mod_eq_of_lt (by omega)
          have hADr2_b : ADr2.bags = [B₂, B₀, B₁] := by
            rw [AD.rotate_bags 2, hmod2, hAD_bags]; simp
          have hADr2_len : ADr2.arcs.length = 3 := (AD.rotate_size 2).trans hm3
          have h0_b : hitBdy hconn root D hroot d₂.fst ∈
              ADr2.bags[0]'(ADr2.len_eq ▸ ADr2.size_pos) := by
            simp only [hADr2_b, List.getElem_cons_zero]; exact hw_bag
          have h1_b : hitBdy hconn root D hroot d₂.snd ∈
              ADr2.bags[1]'(ADr2.len_eq ▸ (by omega)) := by
            simp only [hADr2_b, List.getElem_cons_succ, List.getElem_cons_zero, hs2]; exact hu_bag
          obtain ⟨D₁, D_wu, AD₁, AD_wu, hdisj1, hunion1, _, hc_wu, hd2_bdy1, _, hf_D1, _, _,
            hAD1_b, hADwu_b, hint1, hint_wu, hdisj_int1, hpart1, hYw_n, hYu_n⟩ :=
            ADr2.split_vPath_join h2 hconn root hroot hd₂_int (by omega : 0 < 1) (by omega)
              h0_b h1_b
          have hsub1 : D₁.faces ⊆ D.faces := fun f hf ↦ (hunion1 f).mp (Or.inl hf)
          have hsub_wu : D_wu.faces ⊆ D.faces := fun f hf ↦ (hunion1 f).mp (Or.inr hf)
          have hf0_D1 : faceOf M d₀ ∈ D₁.faces := by
            rw [faceOf_facePerm_pow] at hf_D1; exact hf_D1
          have hAD1_eq : AD₁.bags = [B₀, B₁, B₂] ++ optBagList Y_w ++ optBagList Y_u := by
            simpa [hADr2_b, hs2, Y_u, Y_w, List.append_assoc] using hAD1_b
          have hADwu_eq : AD_wu.bags = [B₂, B₀] ++ (optBagList Y_u ++ optBagList Y_w) := by
            simpa [hADr2_b, hs2, Y_u, Y_w, List.append_assoc] using hADwu_b
          -- Show `Y_v ⊆ intVerts D₁`, hence `Y_v` is disjoint from `intVerts D_wu`!
          have hroot1 : root ∉ intVerts M D₁.faces := fun h ↦ hroot (intVerts_mono hsub1 h)
          have hv_D1 : v ∈ vertsOf M D₁.faces :=
            (mem_vertsOf_iff M D₁.faces v).mpr ⟨d₁, by rw [faceOf_facePerm]; exact hf0_D1, rfl⟩
          have hYv_not_bdy1 : ∀ x ∈ Y_v, x ∉ bdyVerts M D₁.faces := by
            intro x hx hxb
            obtain ⟨i, hi, hxi⟩ := AD₁.exists_bag_of_mem_bdyVerts hxb
            have hmem : AD₁.bags[i]'(AD₁.len_eq ▸ hi) ∈
                [B₀, B₁, B₂] ++ optBagList Y_w ++ optBagList Y_u :=
              hAD1_eq ▸ List.getElem_mem _
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
              mem_optBagList_iff] at hmem
            have hxint : x ∈ intVerts M D.faces :=
              (vPathIntVerts_subset_intVerts hconn root D hroot v x hx).1
            rcases hmem with ((hB | ⟨_, hB⟩) | ⟨_, hB⟩)
            · rcases hB with hB | hB | hB <;>
                exact AD.bags_disj_int _ (by rw [hAD_bags]; simp) x (hB ▸ hxi) hxint
            · exact Finset.disjoint_left.mp hdisj_vw hx (hB ▸ hxi)
            · exact Finset.disjoint_right.mp hdisj_uv hx (hB ▸ hxi)
          have hYv_in_D1 := (vPathToBdy_eq_of_subdisk hconn root hsub1 hroot hroot1 hv_D1
            hYv_not_bdy1).2.2.2
          have hY_not_wu : ∀ x ∈ Y, x ∉ intVerts M D_wu.faces := by
            intro x hx
            rcases Finset.mem_union.mp hx with h12 | h3
            · rcases Finset.mem_union.mp h12 with h1 | h2'
              · exact (hYu_n x (by simpa [hs2] using h1)).2
              · exact Set.disjoint_left.mp hdisj_int1 (hYv_in_D1 x h2')
            · exact (hYw_n x h3).2
          obtain ⟨AD_wu', hwu_le, hwu_bags⟩ := compressEarBags AD_wu B₂ B₀ Y hY_disj_B2 hY_disj_B0
            hY_not_wu (Or.inl ⟨optBagList Y_u ++ optBagList Y_w, by
              simp only [List.length_append]
              have := optBagList_length_le Y_u; have := optBagList_length_le Y_w; omega,
              fun Z hZ ↦ by
                simp only [List.mem_append, mem_optBagList_iff] at hZ
                rcases hZ with ⟨_, rfl⟩ | ⟨_, rfl⟩
                · exact Finset.subset_union_left.trans Finset.subset_union_left
                · exact Finset.subset_union_right,
              hADwu_eq⟩)
          let ch_wu := mkEarChild D_wu AD_wu' hsub_wu hc_wu hwu_le (fun B hB ↦ by
            rw [hmemS]; rcases hwu_bags B hB with rfl | rfl | h
            · exact Or.inl (List.getElem_mem _)
            · exact Or.inl (List.getElem_mem _)
            · exact Or.inr h) hY_not_wu
          refine ⟨D₁, AD₁, [ch_wu], hsub1, hf0_D1, hd2_bdy1, hAD1_eq, by simp,
            fun ch hch ↦ by simp only [List.mem_singleton] at hch; subst hch; exact hdisj1,
            fun x hx ↦ (hYu_n x (by simpa [hs2] using hx)).1,
            fun x hx ↦ (hYw_n x hx).1,
            fun x hx ↦ by
              rcases hpart1 x hx with h1 | h2' | h3 | h4
              · exact Or.inl h1
              · exact Or.inr (Or.inr ⟨ch_wu, by simp, h2'⟩)
              · exact Or.inr (Or.inl (Finset.mem_union_right _ h3))
              · simp only [hs2] at h4
                exact Or.inr (Or.inl (Finset.mem_union_left _ (Finset.mem_union_left _ h4)))⟩
        · -- `d₂` is already a boundary dart of `D`, so `w, u ∉ intVerts D` (`Y_w = Y_u = ∅`).
          have hd2_bdy : d₂ ∈ bdyDarts M D.faces := by
            rw [mem_bdyDarts_iff]
            exact ⟨hf2, fun hs ↦ hd₂_int ((mem_intDarts_iff M D.faces d₂).mpr ⟨hf2, hs⟩)⟩
          have hw_ni : w ∉ intVerts M D.faces := fun h ↦
            ((mem_intVerts_iff M D.faces w).mp h).2
              ((mem_bdyVerts_iff M D.faces w).mpr ⟨d₂, hd2_bdy, rfl⟩)
          have hu_ni : u ∉ intVerts M D.faces := fun h ↦
            hd₂_int (intDarts_symm (mem_intDarts_of_fst_intVerts (d := d₂.symm)
              (by change d₂.snd ∈ _; rw [hs2]; exact h)))
          have hYw0 : Y_w = ∅ := vPathIntVerts_eq_empty_of_not_int hconn root D hroot hw_ni
          have hYu0 : Y_u = ∅ := vPathIntVerts_eq_empty_of_not_int hconn root D hroot hu_ni
          have hoptw : optBagList Y_w = [] := by rw [hYw0]; exact optBagList_empty
          have hoptu : optBagList Y_u = [] := by rw [hYu0]; exact optBagList_empty
          refine ⟨D, AD, [], Finset.Subset.rfl, hfD, hd2_bdy,
            by rw [hAD_bags, hoptw, hoptu]; simp, by simp, by simp,
            fun x hx ↦ by rw [hYu0] at hx; exact (Finset.notMem_empty x hx).elim,
            fun x hx ↦ by rw [hYw0] at hx; exact (Finset.notMem_empty x hx).elim,
            fun x hx ↦ Or.inl hx⟩
      obtain ⟨D₁, AD₁, ears₁, hsub1, hf0_D1, hd2_bdy1, hAD1_b, hears1_disj, hD1_disj_e1,
        hYu_ni1, hYw_ni1, hcov1⟩ := hstep1
      have hroot1 : root ∉ intVerts M D₁.faces := fun h ↦ hroot (intVerts_mono hsub1 h)
      -- Stability of `v` in `D₁`: `hitBdy D₁ v = hitBdy D v ∈ B₁` and `vPathIntVerts D₁ v = Y_v`.
      have hv_D1 : v ∈ vertsOf M D₁.faces :=
        (mem_vertsOf_iff M D₁.faces v).mpr ⟨d₁, by rw [faceOf_facePerm]; exact hf0_D1, rfl⟩
      have hYv_not_bdy1 : ∀ x ∈ Y_v, x ∉ bdyVerts M D₁.faces := by
        intro x hx hxb
        obtain ⟨i, hi, hxi⟩ := AD₁.exists_bag_of_mem_bdyVerts hxb
        have hmem : AD₁.bags[i]'(AD₁.len_eq ▸ hi) ∈
            [B₀, B₁, B₂] ++ optBagList Y_w ++ optBagList Y_u :=
          hAD1_b ▸ List.getElem_mem _
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
          mem_optBagList_iff] at hmem
        have hxint : x ∈ intVerts M D.faces :=
          (vPathIntVerts_subset_intVerts hconn root D hroot v x hx).1
        rcases hmem with ((hB | ⟨_, hB⟩) | ⟨_, hB⟩)
        · rcases hB with hB | hB | hB <;>
            exact AD.bags_disj_int _ (by rw [hAD_bags]; simp) x (hB ▸ hxi) hxint
        · exact Finset.disjoint_left.mp hdisj_vw hx (hB ▸ hxi)
        · exact Finset.disjoint_right.mp hdisj_uv hx (hB ▸ hxi)
      obtain ⟨_, hhit_v1, hYv_eq1, _⟩ :=
        vPathToBdy_eq_of_subdisk hconn root hsub1 hroot hroot1 hv_D1 hYv_not_bdy1
      -- In `D₁`, `w` lies on `bdyVerts D₁` (since `d₂ ∈ bdyDarts D₁`), so `hitBdy D₁ w = w` and
      -- `vPathIntVerts D₁ w = ∅`.
      have hw_bdy1 : w ∈ bdyVerts M D₁.faces :=
        (mem_bdyVerts_iff M D₁.faces w).mpr ⟨d₂, hd2_bdy1, rfl⟩
      have hw_ni1 : w ∉ intVerts M D₁.faces := fun h ↦
        ((mem_intVerts_iff M D₁.faces w).mp h).2 hw_bdy1
      have hhit_w1 : hitBdy hconn root D₁ hroot1 w = w :=
        hitBdy_of_not_int hconn root D₁ hroot1 hw_ni1
      have hYw_eq1 : vPathIntVerts hconn root D₁ hroot1 w = ∅ :=
        vPathIntVerts_eq_empty_of_not_int hconn root D₁ hroot1 hw_ni1
      -- **Step 2**: Peel across `d₁` (from `v` to `w`), obtaining `D₂ ⊆ D₁` with `f ∈ D₂.faces`,
      -- `d₁, d₂ ∈ bdyDarts D₂`, and ear list `ears₂` (extending `ears₁`).
      have hstep2 : ∃ (D₂ : Disk M) (AD₂ : ArcDecomp D₂) (ears₂ : List (ChildInv root 3 3 D S)),
          D₂.faces ⊆ D₁.faces ∧ faceOf M d₀ ∈ D₂.faces ∧
          d₁ ∈ bdyDarts M D₂.faces ∧ d₂ ∈ bdyDarts M D₂.faces ∧
          (∃ (B_w' : Finset V), (B_w' = B₂ ∨ (Y_w.Nonempty ∧ B_w' = Y_w)) ∧
            (AD₂.bags = [B₀, B₁, B₂] ++ optBagList Y_w ++ optBagList Y_u ∨
              AD₂.bags = [B_w'] ++ optBagList Y_u ++ [B₀, B₁] ++ optBagList Y_v)) ∧
          ears₂.Pairwise (fun c₁ c₂ ↦ _root_.Disjoint c₁.disk.faces c₂.disk.faces) ∧
          (∀ ch ∈ ears₂, _root_.Disjoint D₂.faces ch.disk.faces) ∧
          (∀ x ∈ Y, x ∉ intVerts M D₂.faces) ∧
          (∀ x ∈ intVerts M D₁.faces,
            x ∈ intVerts M D₂.faces ∨ x ∈ Y ∨ ∃ ch ∈ ears₂, x ∈ intVerts M ch.disk.faces) ∧
          (∀ ch ∈ ears₁, ch ∈ ears₂) := by
        by_cases hd₁_int : d₁ ∈ intDarts M D₁.faces
        · set AD₁' := AD₁.rotate 1
          have hlen1_ge : 3 ≤ AD₁.arcs.length := by rw [AD₁.len_eq, hAD1_b]; simp
          have hmod1 : 1 % AD₁.arcs.length = 1 := Nat.mod_eq_of_lt (by omega)
          have hAD1'_b : AD₁'.bags = [B₁, B₂] ++ optBagList Y_w ++ optBagList Y_u ++ [B₀] := by
            rw [AD₁.rotate_bags 1, hmod1, hAD1_b]; simp [List.append_assoc]
          set iv₁ : ℕ := if Y_w.Nonempty then 2 else 1
          have hiv₁_lt : iv₁ < AD₁'.arcs.length := by
            rw [AD₁'.len_eq, hAD1'_b]
            by_cases hwne : Y_w.Nonempty <;> simp [iv₁, hwne, optBagList_eq_if]
          have h0_b : hitBdy hconn root D₁ hroot1 d₁.fst ∈
              AD₁'.bags[0]'(AD₁'.len_eq ▸ AD₁'.size_pos) := by
            simp only [hAD1'_b, List.append_assoc, List.cons_append, List.nil_append,
              List.getElem_cons_zero]
            exact hhit_v1.symm ▸ hv_bag
          have hiv_bag : hitBdy hconn root D₁ hroot1 d₁.snd ∈
              AD₁'.bags[iv₁]'(AD₁'.len_eq ▸ hiv₁_lt) := by
            rw [hs1, hhit_w1]
            by_cases hwne : Y_w.Nonempty
            · have hwi : w ∈ intVerts M D.faces := by
                by_contra hni
                have h0 : Y_w = ∅ := vPathIntVerts_eq_empty_of_not_int hconn root D hroot hni
                rw [h0] at hwne; exact Finset.not_nonempty_empty hwne
              have hwYw : w ∈ Y_w := self_mem_vPathIntVerts_of_int hconn root D hroot hwi
              have hget : AD₁'.bags[iv₁]'(AD₁'.len_eq ▸ hiv₁_lt) = Y_w := by
                simp only [hAD1'_b, iv₁, hwne, ↓reduceIte, optBagList_eq_if, List.cons_append,
                  List.nil_append, List.getElem_cons_succ, List.getElem_cons_zero]
              rw [hget]; exact hwYw
            · have hwni : w ∉ intVerts M D.faces := fun hwi ↦
                hwne ⟨w, self_mem_vPathIntVerts_of_int hconn root D hroot hwi⟩
              have hwB2 : w ∈ B₂ := by
                rwa [hitBdy_of_not_int hconn root D hroot hwni] at hw_bag
              have hget : AD₁'.bags[iv₁]'(AD₁'.len_eq ▸ hiv₁_lt) = B₂ := by
                simp only [hAD1'_b, iv₁, hwne, ↓reduceIte, List.append_assoc, List.cons_append,
                  List.nil_append, List.getElem_cons_succ, List.getElem_cons_zero]
              rw [hget]; exact hwB2
          obtain ⟨D₂, D_vw, AD₂, AD_vw, hdisj2, hunion2, _, hc_vw, hd1_bdy2, _, hf_D2, _, _,
            hAD2_b, hADvw_b, hint2, hint_vw, _, hpart2, hYv_n2, _⟩ :=
            AD₁'.split_vPath_join h2 hconn root hroot1 hd₁_int
              (by by_cases h : Y_w.Nonempty <;> simp [iv₁, h]) hiv₁_lt h0_b hiv_bag
          have hsub21 : D₂.faces ⊆ D₁.faces := fun f hf ↦ (hunion2 f).mp (Or.inl hf)
          have hsub_vw1 : D_vw.faces ⊆ D₁.faces := fun f hf ↦ (hunion2 f).mp (Or.inr hf)
          have hsub_vw : D_vw.faces ⊆ D.faces := hsub_vw1.trans hsub1
          have hc_vw_D : D_vw.faces.card < D.faces.card :=
            lt_of_lt_of_le hc_vw (Finset.card_le_card hsub1)
          have hf0_D2 : faceOf M d₀ ∈ D₂.faces := by rw [faceOf_facePerm] at hf_D2; exact hf_D2
          have hd2_bdy2 : d₂ ∈ bdyDarts M D₂.faces :=
            mem_bdyDarts_of_subdisk hsub21 hd2_bdy1 (by rw [faceOf_facePerm_pow]; exact hf0_D2)
          have hopt_w1 : optBagList (vPathIntVerts hconn root D₁ hroot1 d₁.snd) = [] := by
            rw [hs1, hYw_eq1]; exact optBagList_empty
          have hYv_eq1' : vPathIntVerts hconn root D₁ hroot1 d₁.fst = Y_v := hYv_eq1
          have hY_not_D2 : ∀ x ∈ Y, x ∉ intVerts M D₂.faces := by
            intro x hx
            rcases Finset.mem_union.mp hx with h12 | h3
            · rcases Finset.mem_union.mp h12 with h1 | h2'
              · exact fun h ↦ hYu_ni1 x h1 (hint2 h)
              · exact (hYv_n2 x (hYv_eq1'.symm ▸ h2')).1
            · exact fun h ↦ hYw_ni1 x h3 (hint2 h)
          have hY_not_vw : ∀ x ∈ Y, x ∉ intVerts M D_vw.faces := by
            intro x hx
            rcases Finset.mem_union.mp hx with h12 | h3
            · rcases Finset.mem_union.mp h12 with h1 | h2'
              · exact fun h ↦ hYu_ni1 x h1 (hint_vw h)
              · exact (hYv_n2 x (hYv_eq1'.symm ▸ h2')).2
            · exact fun h ↦ hYw_ni1 x h3 (hint_vw h)
          -- Compute exact bags of `AD₂` and `AD_vw`.
          have hAD2_form : ∃ B_w', (B_w' = B₂ ∨ (Y_w.Nonempty ∧ B_w' = Y_w)) ∧
              AD₂.bags = [B_w'] ++ optBagList Y_u ++ [B₀, B₁] ++ optBagList Y_v := by
            by_cases hwne : Y_w.Nonempty
            · refine ⟨Y_w, Or.inr ⟨hwne, rfl⟩, ?_⟩
              rw [hAD2_b, hopt_w1, List.append_nil, hYv_eq1']
              simp only [hAD1'_b, iv₁, hwne, ↓reduceIte, optBagList_eq_if, List.append_assoc,
                List.cons_append, List.nil_append, List.getElem_cons_succ, List.getElem_cons_zero,
                List.drop_succ_cons, List.drop_zero]
            · refine ⟨B₂, Or.inl rfl, ?_⟩
              rw [hAD2_b, hopt_w1, List.append_nil, hYv_eq1']
              simp only [hAD1'_b, iv₁, hwne, ↓reduceIte, optBagList_eq_if, List.append_assoc,
                List.cons_append, List.nil_append, List.getElem_cons_succ, List.getElem_cons_zero,
                List.drop_succ_cons, List.drop_zero]
          have hADvw_eq : AD_vw.bags = [B₁, B₂] ++ (optBagList Y_w ++ optBagList Y_v) := by
            rw [hADvw_b, hopt_w1, List.append_nil, hYv_eq1']
            by_cases hwne : Y_w.Nonempty
            · simp only [hAD1'_b, iv₁, hwne, ↓reduceIte, optBagList_eq_if, List.cons_append,
                List.nil_append, List.getElem_cons_succ, List.getElem_cons_zero,
                List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero]
            · simp [hAD1'_b, iv₁, hwne, optBagList_eq_if]
          obtain ⟨AD_vw', hvw_le, hvw_bags⟩ := compressEarBags AD_vw B₁ B₂ Y hY_disj_B1 hY_disj_B2
            hY_not_vw (Or.inl ⟨optBagList Y_w ++ optBagList Y_v, by
              simp only [List.length_append]
              have := optBagList_length_le Y_w; have := optBagList_length_le Y_v; omega,
              fun Z hZ ↦ by
                simp only [List.mem_append, mem_optBagList_iff] at hZ
                rcases hZ with ⟨_, rfl⟩ | ⟨_, rfl⟩
                · exact Finset.subset_union_right
                · exact Finset.subset_union_right.trans Finset.subset_union_left,
              hADvw_eq⟩)
          let ch_vw := mkEarChild D_vw AD_vw' hsub_vw hc_vw_D hvw_le (fun B hB ↦ by
            rw [hmemS]; rcases hvw_bags B hB with rfl | rfl | h
            · exact Or.inl (List.getElem_mem _)
            · exact Or.inl (List.getElem_mem _)
            · exact Or.inr h) hY_not_vw
          obtain ⟨B_w', hBw'_spec, hAD2_eq⟩ := hAD2_form
          refine ⟨D₂, AD₂, ch_vw :: ears₁, hsub21, hf0_D2, hd1_bdy2, hd2_bdy2,
            ⟨B_w', hBw'_spec, Or.inr hAD2_eq⟩,
            List.pairwise_cons.mpr ⟨fun ch hch ↦
              Disjoint.mono_left hsub_vw1 (hD1_disj_e1 ch hch), hears1_disj⟩,
            fun ch hch ↦ by
              rcases List.mem_cons.mp hch with rfl | h1
              · exact hdisj2
              · exact Disjoint.mono_left hsub21 (hD1_disj_e1 ch h1),
            hY_not_D2,
            fun x hx ↦ by
              rcases hpart2 x hx with h1 | h2' | h3 | h4
              · exact Or.inl h1
              · exact Or.inr (Or.inr ⟨ch_vw, by simp, h2'⟩)
              · rw [hYv_eq1'] at h3
                exact Or.inr (Or.inl (Finset.mem_union_left _ (Finset.mem_union_right _ h3)))
              · rw [hs1, hYw_eq1] at h4; exact (Finset.notMem_empty x h4).elim,
            fun ch hch ↦ List.mem_cons_of_mem _ hch⟩
        · -- `d₁` is already a boundary dart of `D₁`, so `v ∉ intVerts D₁`, hence `Y_v = ∅`.
          have hd1_bdy1 : d₁ ∈ bdyDarts M D₁.faces := by
            rw [mem_bdyDarts_iff]
            exact ⟨by rw [faceOf_facePerm]; exact hf0_D1, fun hs ↦
              hd₁_int ((mem_intDarts_iff M D₁.faces d₁).mpr
                ⟨by rw [faceOf_facePerm]; exact hf0_D1, hs⟩)⟩
          have hv_ni1 : v ∉ intVerts M D₁.faces := fun h ↦
            ((mem_intVerts_iff M D₁.faces v).mp h).2
              ((mem_bdyVerts_iff M D₁.faces v).mpr ⟨d₁, hd1_bdy1, rfl⟩)
          have hYv0 : Y_v = ∅ := by
            change vPathIntVerts hconn root D hroot v = ∅
            rw [← hYv_eq1]
            exact vPathIntVerts_eq_empty_of_not_int hconn root D₁ hroot1 hv_ni1
          have hY_not_D1 : ∀ x ∈ Y, x ∉ intVerts M D₁.faces := by
            intro x hx
            rcases Finset.mem_union.mp hx with h12 | h3
            · rcases Finset.mem_union.mp h12 with h1 | h2'
              · exact hYu_ni1 x h1
              · rw [hYv0] at h2'; exact (Finset.notMem_empty x h2').elim
            · exact hYw_ni1 x h3
          refine ⟨D₁, AD₁, ears₁, Finset.Subset.rfl, hf0_D1, hd1_bdy1, hd2_bdy1,
            ⟨B₂, Or.inl rfl, Or.inl hAD1_b⟩, hears1_disj, hD1_disj_e1, hY_not_D1,
            fun x hx ↦ Or.inl hx, fun ch hch ↦ hch⟩
      obtain ⟨D₂, AD₂, ears₂, hsub21, hf0_D2, hd1_bdy2, hd2_bdy2, ⟨B_w', hBw'_spec, hAD2_cases⟩,
        hears2_disj, hD2_disj_e2, hY_ni2, hcov2, hears1_sub⟩ := hstep2
      have hsub2 : D₂.faces ⊆ D.faces := hsub21.trans hsub1
      have hroot2 : root ∉ intVerts M D₂.faces := fun h ↦ hroot (intVerts_mono hsub2 h)
      -- **Step 3**: Peel across `d₀` (from `u` to `v`) off `D₂`; the remainder contains only `{f}`
      -- and hence has `intVerts = ∅`!
      have hstep3 : ∃ ears₃ : List (ChildInv root 3 3 D S),
          ears₃.Pairwise (fun c₁ c₂ ↦ _root_.Disjoint c₁.disk.faces c₂.disk.faces) ∧
          (∀ x ∈ intVerts M D₂.faces,
            x ∈ Y ∨ ∃ ch ∈ ears₃, x ∈ intVerts M ch.disk.faces) ∧
          (∀ ch ∈ ears₂, ch ∈ ears₃) := by
        by_cases hd₀_int : d₀ ∈ intDarts M D₂.faces
        · -- Both `u, v ∈ bdyVerts D₂` (since `d₂, d₁ ∈ bdyDarts D₂`).
          have hv_bdy2 : v ∈ bdyVerts M D₂.faces :=
            (mem_bdyVerts_iff M D₂.faces v).mpr ⟨d₁, hd1_bdy2, rfl⟩
          have hu_bdy2 : u ∈ bdyVerts M D₂.faces := by
            have hL_pos : 0 < AD₂.arcs.flatten.length :=
              List.length_pos_of_ne_nil AD₂.bdy_cycle.1
            obtain ⟨k, hk, hkd⟩ := List.getElem_of_mem ((AD₂.bdy_cycle.2.2.1 d₂).mpr hd2_bdy2)
            have hch := AD₂.bdy_cycle.2.2.2 k hk
            rw [hkd, hs2] at hch
            exact (mem_bdyVerts_iff M D₂.faces u).mpr
              ⟨AD₂.arcs.flatten[(k + 1) % AD₂.arcs.flatten.length]'(Nat.mod_lt _ hL_pos),
                (AD₂.bdy_cycle.2.2.1 _).mp (List.getElem_mem _), hch.symm⟩
          have hu_ni2 : u ∉ intVerts M D₂.faces := fun h ↦
            ((mem_intVerts_iff M D₂.faces u).mp h).2 hu_bdy2
          have hv_ni2 : v ∉ intVerts M D₂.faces := fun h ↦
            ((mem_intVerts_iff M D₂.faces v).mp h).2 hv_bdy2
          have hhit_u2 : hitBdy hconn root D₂ hroot2 u = u :=
            hitBdy_of_not_int hconn root D₂ hroot2 hu_ni2
          have hhit_v2 : hitBdy hconn root D₂ hroot2 v = v :=
            hitBdy_of_not_int hconn root D₂ hroot2 hv_ni2
          have hYu_eq2 : vPathIntVerts hconn root D₂ hroot2 u = ∅ :=
            vPathIntVerts_eq_empty_of_not_int hconn root D₂ hroot2 hu_ni2
          have hYv_eq2 : vPathIntVerts hconn root D₂ hroot2 v = ∅ :=
            vPathIntVerts_eq_empty_of_not_int hconn root D₂ hroot2 hv_ni2
          have hopt_u2 : optBagList (vPathIntVerts hconn root D₂ hroot2 u) = [] := by
            rw [hYu_eq2]; exact optBagList_empty
          have hopt_v2 : optBagList (vPathIntVerts hconn root D₂ hroot2 v) = [] := by
            rw [hYv_eq2]; exact optBagList_empty
          -- Locate `u` and `v` in `AD₂.bags`, rotate `AD₂` so `u`'s bag is at index `0`, and split.
          obtain ⟨iu, hiu, hu_in_iu⟩ := AD₂.exists_bag_of_mem_bdyVerts hu_bdy2
          obtain ⟨iv, hiv, hv_in_iv⟩ := AD₂.exists_bag_of_mem_bdyVerts hv_bdy2
          have hu_in_Bu : u ∈ B₀ ∨ (Y_u.Nonempty ∧ u ∈ Y_u) := by
            by_cases hui : u ∈ intVerts M D.faces
            · have h := self_mem_vPathIntVerts_of_int hconn root D hroot hui
              exact Or.inr ⟨⟨u, h⟩, h⟩
            · exact Or.inl (by rwa [hitBdy_of_not_int hconn root D hroot hui] at hu_bag)
          have hv_in_Bv : v ∈ B₁ ∨ (Y_v.Nonempty ∧ v ∈ Y_v) := by
            by_cases hvi : v ∈ intVerts M D.faces
            · have h := self_mem_vPathIntVerts_of_int hconn root D hroot hvi
              exact Or.inr ⟨⟨v, h⟩, h⟩
            · exact Or.inl (by rwa [hitBdy_of_not_int hconn root D hroot hvi] at hv_bag)
          -- Rotate `AD₂` so that `AD₂_rot.bags` starts with `u`'s bag (`Y_u` if nonempty, else
          -- `B₀`) and reaches `v`'s bag (`Y_v` if nonempty, else `B₁`) in ≤ 4 bags of the exact
          -- form `[B₀, B₁] ++ optBagList Y_v` or `[Y_u, B₀, B₁] ++ optBagList Y_v`!
          have hrot_split : ∃ (k iv' : ℕ) (_ : 0 < iv') (hiv' : iv' < (AD₂.rotate k).arcs.length),
              u ∈ (AD₂.rotate k).bags[0]'((AD₂.rotate k).len_eq ▸ (AD₂.rotate k).size_pos) ∧
              v ∈ (AD₂.rotate k).bags[iv']'((AD₂.rotate k).len_eq ▸ hiv') ∧
              let seg :=
                [(AD₂.rotate k).bags[0]'((AD₂.rotate k).len_eq ▸ (AD₂.rotate k).size_pos)] ++
                (((AD₂.rotate k).bags.drop 1).take (iv' - 1)) ++
                [(AD₂.rotate k).bags[iv']'((AD₂.rotate k).len_eq ▸ hiv')]
              (∃ tail : List (Finset V), tail.length ≤ 2 ∧ (∀ Z ∈ tail, Z ⊆ Y) ∧
                seg = [B₀, B₁] ++ tail) ∨
              (∃ (Z₀ : Finset V) (tail : List (Finset V)), tail.length ≤ 1 ∧ Z₀ ⊆ Y ∧
                (∀ Z ∈ tail, Z ⊆ Y) ∧ seg = [Z₀, B₀, B₁] ++ tail) := by
            have huYu_of_ne : Y_u.Nonempty → u ∈ Y_u := fun hune ↦ by
              rcases hu_in_Bu with h1 | ⟨_, h2'⟩
              · exfalso
                have hui : u ∈ intVerts M D.faces := by
                  by_contra hn
                  have h0 : Y_u = ∅ := vPathIntVerts_eq_empty_of_not_int hconn root D hroot hn
                  rw [h0] at hune; exact Finset.not_nonempty_empty hune
                exact AD.bags_disj_int B₀ (List.getElem_mem _) u h1 hui
              · exact h2'
            have hvYv_of_ne : Y_v.Nonempty → v ∈ Y_v := fun hvne ↦ by
              rcases hv_in_Bv with h1 | ⟨_, h2'⟩
              · exfalso
                have hvi : v ∈ intVerts M D.faces := by
                  by_contra hn
                  have h0 : Y_v = ∅ := vPathIntVerts_eq_empty_of_not_int hconn root D hroot hn
                  rw [h0] at hvne; exact Finset.not_nonempty_empty hvne
                exact AD.bags_disj_int B₁ (List.getElem_mem _) v h1 hvi
              · exact h2'
            rcases hAD2_cases with hcase1 | hcase2
            · -- Case 1: `AD₂.bags = [B₀, B₁, B₂] ++ optBagList Y_w ++ optBagList Y_u`, `Y_v = ∅`.
              have hB1_v : v ∈ B₁ := by
                rcases hv_in_Bv with h1 | ⟨⟨x, hx⟩, _⟩
                · exact h1
                · have hmem : AD₂.bags[iv]'(AD₂.len_eq ▸ hiv) ∈
                      [B₀, B₁, B₂] ++ optBagList Y_w ++ optBagList Y_u :=
                    hcase1 ▸ List.getElem_mem _
                  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
                    mem_optBagList_iff] at hmem
                  have hvi : v ∈ intVerts M D.faces :=
                    (vPathIntVerts_subset_intVerts hconn root D hroot v v (by
                      by_contra hn; exact Finset.notMem_empty x
                        (vPathIntVerts_eq_empty_of_not_int hconn root D hroot
                          (fun h ↦ hn (self_mem_vPathIntVerts_of_int hconn root D hroot h)) ▸
                          hx))).1
                  have hvYv : v ∈ Y_v := self_mem_vPathIntVerts_of_int hconn root D hroot hvi
                  rcases hmem with ((hB | ⟨_, hB⟩) | ⟨_, hB⟩)
                  · rcases hB with hB | hB | hB <;>
                      exact (AD.bags_disj_int _ (by rw [hAD_bags]; simp) v (hB ▸ hv_in_iv) hvi).elim
                  · exact (Finset.disjoint_left.mp hdisj_vw hvYv (hB ▸ hv_in_iv)).elim
                  · exact (Finset.disjoint_right.mp hdisj_uv hvYv (hB ▸ hv_in_iv)).elim
              by_cases hune : Y_u.Nonempty
              · have huYu : u ∈ Y_u := huYu_of_ne hune
                set k := AD₂.arcs.length - 1
                have hk_lt : k < AD₂.arcs.length := by
                  have hpos := AD₂.size_pos; omega
                have hrot_b : (AD₂.rotate k).bags = [Y_u, B₀, B₁, B₂] ++ optBagList Y_w := by
                  rw [AD₂.rotate_bags k, Nat.mod_eq_of_lt hk_lt, hcase1]
                  have hkl : k = 3 + (optBagList Y_w).length := by
                    simp only [k, AD₂.len_eq, hcase1, List.length_append, List.length_cons,
                      List.length_nil, optBagList_eq_if, hune, ↓reduceIte]
                    omega
                  rw [hkl]
                  by_cases hwne : Y_w.Nonempty <;> simp [optBagList_eq_if, hune, hwne]
                refine ⟨k, 2, by omega, by rw [(AD₂.rotate k).len_eq, hrot_b]; simp,
                  by simp only [hrot_b, List.cons_append, List.getElem_cons_zero]; exact huYu,
                  by simp only [hrot_b, List.cons_append, List.getElem_cons_succ,
                      List.getElem_cons_zero]; exact hB1_v,
                  Or.inr ⟨Y_u, [], by simp, Finset.subset_union_left.trans Finset.subset_union_left,
                    by simp, by simp [hrot_b]⟩⟩
              · have huB0 : u ∈ B₀ := hu_in_Bu.elim id (fun h ↦ (hune h.1).elim)
                refine ⟨0, 1, by omega,
                  by rw [(AD₂.rotate 0).len_eq, AD₂.rotate_bags 0]; simp [hcase1],
                  by simp only [AD₂.rotate_bags 0, Nat.zero_mod, List.drop_zero, List.take_zero,
                      List.append_nil, hcase1, List.append_assoc, List.cons_append,
                      List.getElem_cons_zero]; exact huB0,
                  by simp only [AD₂.rotate_bags 0, Nat.zero_mod, List.drop_zero, List.take_zero,
                      List.append_nil, hcase1, List.append_assoc, List.cons_append,
                      List.getElem_cons_succ, List.getElem_cons_zero]; exact hB1_v,
                  Or.inl ⟨[], by simp, by simp, by simp [AD₂.rotate_bags 0, hcase1]⟩⟩
            · -- Case 2: `AD₂.bags = [B_w'] ++ optBagList Y_u ++ [B₀, B₁] ++ optBagList Y_v`.
              have hlen2_ge : 3 ≤ AD₂.arcs.length := by rw [AD₂.len_eq, hcase2]; simp; omega
              have hmod1 : 1 % AD₂.arcs.length = 1 := Nat.mod_eq_of_lt (by omega)
              have hrot1 : (AD₂.rotate 1).bags =
                  optBagList Y_u ++ [B₀, B₁] ++ optBagList Y_v ++ [B_w'] := by
                rw [AD₂.rotate_bags 1, hmod1, hcase2]; simp [List.append_assoc]
              by_cases hune : Y_u.Nonempty <;> by_cases hvne : Y_v.Nonempty
              · have huYu : u ∈ Y_u := huYu_of_ne hune
                have hvYv : v ∈ Y_v := hvYv_of_ne hvne
                have hrb : (AD₂.rotate 1).bags = [Y_u, B₀, B₁, Y_v, B_w'] := by
                  simpa [optBagList_eq_if, hune, hvne] using hrot1
                refine ⟨1, 3, by omega, by rw [(AD₂.rotate 1).len_eq, hrb]; simp,
                  by simp [hrb, huYu], by simp [hrb, hvYv],
                  Or.inr ⟨Y_u, [Y_v], by simp,
                    Finset.subset_union_left.trans Finset.subset_union_left,
                    fun Z hZ ↦ by rw [List.mem_singleton.mp hZ]
                                  exact Finset.subset_union_right.trans Finset.subset_union_left,
                    by simp [hrb]⟩⟩
              · have huYu : u ∈ Y_u := huYu_of_ne hune
                have hvB1 : v ∈ B₁ := hv_in_Bv.elim id (fun h ↦ (hvne h.1).elim)
                have hrb : (AD₂.rotate 1).bags = [Y_u, B₀, B₁, B_w'] := by
                  simpa [optBagList_eq_if, hune, hvne] using hrot1
                refine ⟨1, 2, by omega, by rw [(AD₂.rotate 1).len_eq, hrb]; simp,
                  by simp [hrb, huYu], by simp [hrb, hvB1],
                  Or.inr ⟨Y_u, [], by simp,
                    Finset.subset_union_left.trans Finset.subset_union_left,
                    by simp, by simp [hrb]⟩⟩
              · have huB0 : u ∈ B₀ := hu_in_Bu.elim id (fun h ↦ (hune h.1).elim)
                have hvYv : v ∈ Y_v := hvYv_of_ne hvne
                have hrb : (AD₂.rotate 1).bags = [B₀, B₁, Y_v, B_w'] := by
                  simpa [optBagList_eq_if, hune, hvne] using hrot1
                refine ⟨1, 2, by omega, by rw [(AD₂.rotate 1).len_eq, hrb]; simp,
                  by simp [hrb, huB0], by simp [hrb, hvYv],
                  Or.inl ⟨[Y_v], by simp,
                    fun Z hZ ↦ by rw [List.mem_singleton.mp hZ]
                                  exact Finset.subset_union_right.trans Finset.subset_union_left,
                    by simp [hrb]⟩⟩
              · have huB0 : u ∈ B₀ := hu_in_Bu.elim id (fun h ↦ (hune h.1).elim)
                have hvB1 : v ∈ B₁ := hv_in_Bv.elim id (fun h ↦ (hvne h.1).elim)
                have hrb : (AD₂.rotate 1).bags = [B₀, B₁, B_w'] := by
                  simpa [optBagList_eq_if, hune, hvne] using hrot1
                refine ⟨1, 1, by omega, by rw [(AD₂.rotate 1).len_eq, hrb]; simp,
                  by simp [hrb, huB0], by simp [hrb, hvB1],
                  Or.inl ⟨[], by simp, by simp, by simp [hrb]⟩⟩
          obtain ⟨k, iv', hiv'0, hiv'_lt, hu_rot, hv_rot, hseg⟩ := hrot_split
          set AD₂r := AD₂.rotate k
          obtain ⟨D_rem, D_uv, _, AD_uv, hdisj3, hunion3, _, hc_uv, hd0_bdy_rem, _, hf_rem, _, _,
            _, hADuv_b, _, hint_uv, _, hpart3, _, _⟩ :=
            AD₂r.split_vPath_join h2 hconn root hroot2 hd₀_int hiv'0 hiv'_lt
              (by rwa [hhit_u2]) (by rw [hs0, hhit_v2]; exact hv_rot)
          have hsub_rem : D_rem.faces ⊆ D₂.faces := fun f hf ↦ (hunion3 f).mp (Or.inl hf)
          have hsub_uv2 : D_uv.faces ⊆ D₂.faces := fun f hf ↦ (hunion3 f).mp (Or.inr hf)
          have hsub_uv : D_uv.faces ⊆ D.faces := hsub_uv2.trans hsub2
          have hc_uv_D : D_uv.faces.card < D.faces.card :=
            lt_of_lt_of_le hc_uv (Finset.card_le_card hsub2)
          -- `D_rem` has all three darts `d₀, d₁, d₂` on its boundary, so `intVerts D_rem = ∅`!
          have hd1_rem : d₁ ∈ bdyDarts M D_rem.faces :=
            mem_bdyDarts_of_subdisk hsub_rem hd1_bdy2 (by rw [faceOf_facePerm]; exact hf_rem)
          have hd2_rem : d₂ ∈ bdyDarts M D_rem.faces :=
            mem_bdyDarts_of_subdisk hsub_rem hd2_bdy2 (by rw [faceOf_facePerm_pow]; exact hf_rem)
          have hrem_empty : intVerts M D_rem.faces = ∅ :=
            intVerts_eq_empty_of_triangle_bdy h2 htri hd0_bdy_rem hd1_rem hd2_rem
          have hADuv_eq : AD_uv.bags =
              [AD₂r.bags[0]'(AD₂r.len_eq ▸ AD₂r.size_pos)] ++
                ((AD₂r.bags.drop 1).take (iv' - 1)) ++
                [AD₂r.bags[iv']'(AD₂r.len_eq ▸ hiv'_lt)] := by
            rw [hADuv_b, hs0, hopt_v2, hopt_u2, List.append_nil, List.append_nil]
          have hY_not_uv : ∀ x ∈ Y, x ∉ intVerts M D_uv.faces :=
            fun x hx h ↦ hY_ni2 x hx (hint_uv h)
          obtain ⟨AD_uv', huv_le, huv_bags⟩ := compressEarBags AD_uv B₀ B₁ Y hY_disj_B0 hY_disj_B1
            hY_not_uv (by rw [hADuv_eq]; exact hseg)
          let ch_uv := mkEarChild D_uv AD_uv' hsub_uv hc_uv_D huv_le (fun B hB ↦ by
            rw [hmemS]; rcases huv_bags B hB with rfl | rfl | h
            · exact Or.inl (List.getElem_mem _)
            · exact Or.inl (List.getElem_mem _)
            · exact Or.inr h) hY_not_uv
          refine ⟨ch_uv :: ears₂,
            List.pairwise_cons.mpr ⟨fun ch hch ↦
              Disjoint.mono_left hsub_uv2 (hD2_disj_e2 ch hch), hears2_disj⟩,
            fun x hx ↦ by
              rcases hpart3 x hx with h1 | h2' | h3 | h4
              · rw [hrem_empty] at h1; exact h1.elim
              · exact Or.inr ⟨ch_uv, by simp, h2'⟩
              · rw [hYu_eq2] at h3; exact (Finset.notMem_empty x h3).elim
              · rw [hs0, hYv_eq2] at h4; exact (Finset.notMem_empty x h4).elim,
            fun ch hch ↦ List.mem_cons_of_mem _ hch⟩
        · -- `d₀` is already on `bdyDarts D₂`, so `D₂.faces = {f}` and `intVerts D₂ = ∅`!
          have hd0_bdy2 : d₀ ∈ bdyDarts M D₂.faces := by
            rw [mem_bdyDarts_iff]
            exact ⟨hf0_D2, fun hs ↦ hd₀_int ((mem_intDarts_iff M D₂.faces d₀).mpr ⟨hf0_D2, hs⟩)⟩
          have hD2_empty : intVerts M D₂.faces = ∅ :=
            intVerts_eq_empty_of_triangle_bdy h2 htri hd0_bdy2 hd1_bdy2 hd2_bdy2
          refine ⟨ears₂, hears2_disj,
            fun x hx ↦ by rw [hD2_empty] at hx; exact hx.elim,
            fun ch hch ↦ hch⟩
      obtain ⟨ears₃, hears3_disj, hcov3, hears2_sub⟩ := hstep3
      refine ⟨DiskInv.combine AD S ears₃
        (fun B hB ↦ (hmemS B).mpr (Or.inl hB)) hS_card
        (fun B hB ↦ by
          rcases (hmemS B).mp hB with h1 | ⟨hYne, rfl⟩
          · exact Or.inl h1
          · exact Or.inr ⟨hYne, hY_sub_int⟩)
        (fun B₁ h1 B₂ h2' hne ↦ by
          rcases (hmemS B₁).mp h1 with h1a | ⟨_, rfl⟩ <;>
            rcases (hmemS B₂).mp h2' with h2a | ⟨_, rfl⟩
          · exact bdy_bags_disjoint AD h1a h2a hne
          · exact hY_disj_old B₁ h1a
          · exact (hY_disj_old B₂ h2a).symm
          · exact (hne rfl).elim)
        (fun B hB hnot dd ↦ by
          rcases (hmemS B).mp hB with h1 | ⟨_, rfl⟩
          · exact (hnot h1).elim
          · exact layered_union_two root (Y_u ∪ Y_v) Y_w
              (layered_union_two root Y_u Y_v
                (vPathIntVerts_layeredWidth_one hconn root D hroot u)
                (vPathIntVerts_layeredWidth_one hconn root D hroot v))
              (vPathIntVerts_layeredWidth_one hconn root D hroot w) dd)
        hears3_disj
        (fun x hx ↦ by
          rcases hcov1 x hx with h1 | hxY | ⟨ch, hch, hxch⟩
          · rcases hcov2 x h1 with h2' | hxY | ⟨ch, hch, hxch⟩
            · rcases hcov3 x h2' with hxY | ⟨ch, hch, hxch⟩
              · exact Or.inl ⟨Y, (hmemS Y).mpr (Or.inr ⟨⟨x, hxY⟩, rfl⟩), hxY⟩
              · exact Or.inr ⟨ch, hch, hxch⟩
            · exact Or.inl ⟨Y, (hmemS Y).mpr (Or.inr ⟨⟨x, hxY⟩, rfl⟩), hxY⟩
            · exact Or.inr ⟨ch, hears2_sub ch hch, hxch⟩
          · exact Or.inl ⟨Y, (hmemS Y).mpr (Or.inr ⟨⟨x, hxY⟩, rfl⟩), hxY⟩
          · exact Or.inr ⟨ch, hears2_sub ch (hears1_sub ch hch), hxch⟩)⟩

end ThreeArcInduction

end PaperLib.ProductStructure
