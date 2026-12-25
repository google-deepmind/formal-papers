module

public import PaperLib.Combinatorics.GraphMinor.Treewidth
public import PaperLib.Combinatorics.GrundyDomination.Basic
public import PaperLib.Topology.JordanCurve.PlanarGraph.Basic

import PaperLib.Combinatorics.StructuralDecomposition.ProductStructure.DiskInduction
import PaperLib.Combinatorics.StructuralDecomposition.ProductStructure.DiskSperner
import PaperLib.Combinatorics.StructuralDecomposition.ProductStructure.PlanarProductBridge
import PaperLib.Combinatorics.StructuralDecomposition.ProductStructure.PlanarProductThree

/-!
# Direct Proofs of the Planar Graph Product Structure Theorems

This module proves the three planar graph product structure theorems under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) using the coherent disk-induction engine
(`DiskInduction`), the oriented Sperner lemmas (`DiskSperner`), and the 3-arc ear-peeling
induction (`PlanarProductThree`):

1. **Treewidth 6 (`exists_strongProd_pathGraph_treewidth_le_six_proved`)** — Ueckerdt–Wood–Yi
   (2022), Theorem 1: 5-arc pentagram Sperner induction (`tw = 6, c = 1`).
2. **Treewidth 4 times `K_2`**
   (`exists_strongProd_pathGraph_completeGraph_two_treewidth_le_four_proved`) — Dujmović in
   Ueckerdt–Wood–Yi (2022), Theorem 3: 4-arc opposite-color induction (`tw = 4, c = 2`).
3. **Treewidth 3 times `K_3`**
   (`exists_strongProd_pathGraph_completeGraph_three_treewidth_le_three_proved`) — DJMMUW (2020),
   Theorem 15: 3-arc oriented Sperner ear-peeling induction (`tw = 3, c = 3`).

## References

* Sergey Pupyrev, *A Gap in the 42-Queue Layout Algorithm for Planar Graphs*, arXiv:2608.05508
  (2026) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.ProductStructure

open _root_.SimpleGraph Equiv Equiv.Perm

universe u

/-! ### 1. Theorem 3 (`tw = 4, c = 2`): 4-Arc Opposite-Color Induction -/

section FourArcInduction

variable {V : Type u} [Finite V] {T : SimpleGraph V}

/-- Every triangulated disk with at most `4` boundary arcs admits a `DiskInv` of width `≤ 4` and
layered width `≤ 2`. -/
private theorem exists_diskInv_four {M : PlanarMap T} (h2 : T.IsVertexConnected 2)
    (htri : ∀ d : T.Dart, (M.facePerm ^ 3) d = d) (hconn : T.Connected) (root : V) :
    ∀ (n : ℕ) (D : Disk M) (AD : ArcDecomp D),
      D.faces.card ≤ n → root ∉ intVerts M D.faces → AD.arcs.length ≤ 4 →
      Nonempty (DiskInv root 4 2 AD) := by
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
        D'.faces ⊆ D.faces → D'.faces.card < D.faces.card → AD'.arcs.length ≤ 4 →
          DiskInv root 4 2 AD' := fun D' AD' hsub hc hl ↦
      Classical.choice (ih D' AD' (by omega) (fun h ↦ hroot (intVerts_mono hsub h)) hl)
    by_cases hlt : AD.arcs.length < 4
    · exact DiskInv.stepLt h2 htri hconn hroot AD hlt (by omega) (by omega)
        (fun D' AD' hsub hc hl ↦ ⟨ih' D' AD' hsub hc hl⟩)
    · have hm4 : AD.arcs.length = 4 := by omega
      obtain ⟨r, e, he, hce_fst, hce_snd⟩ :=
        exists_opp_intDart_four h2 htri hconn root hroot AD hm4
      set AD' := AD.rotate r.val
      have hm4' : AD'.arcs.length = 4 := (AD.rotate_size r.val).trans hm4
      have hlenB' : AD'.bags.length = 4 := AD'.len_eq ▸ hm4'
      have he_fD : faceOf M e ∈ D.faces := ((mem_intDarts_iff M D.faces e).mp he).1
      have he_sD : faceOf M e.symm ∈ D.faces := ((mem_intDarts_iff M D.faces e).mp he).2
      have huV : e.fst ∈ vertsOf M D.faces := (mem_vertsOf_iff M D.faces _).mpr ⟨e, he_fD, rfl⟩
      have hvV : e.snd ∈ vertsOf M D.faces :=
        (mem_vertsOf_iff M D.faces _).mpr ⟨e.symm, he_sD, rfl⟩
      have hu_bag : hitBdy hconn root D hroot e.fst ∈ AD'.bags[0]'(AD'.len_eq ▸ AD'.size_pos) :=
        mem_rot_bag_of_bdyColor_eq AD hm4 (hitBdy_mem_bdyVerts hconn root hroot huV) r
          (k := 0) (by omega) (by simpa using hce_fst)
      have hv_bag : hitBdy hconn root D hroot e.snd ∈ AD'.bags[2]'(AD'.len_eq ▸ (by omega)) :=
        mem_rot_bag_of_bdyColor_eq AD hm4 (hitBdy_mem_bdyVerts hconn root hroot hvV) r
          (k := 2) (by omega) (by simpa using hce_snd)
      set Y_x := vPathIntVerts hconn root D hroot e.fst
      set Y_y := vPathIntVerts hconn root D hroot e.snd
      set Y := Y_x ∪ Y_y
      obtain ⟨D₁, D₂, AD₁, AD₂, hdisjF, hunionF, hc₁, hc₂, _, _, _, _, _,
        hAD₁_b, hAD₂_b, hint₁, hint₂, _, hpart, hYx_not, hYy_not⟩ :=
        AD'.split_vPath_join h2 hconn root hroot he (by omega : 0 < 2) (by omega) hu_bag hv_bag
      have hsub₁ : D₁.faces ⊆ D.faces := fun f hf ↦ (hunionF f).mp (Or.inl hf)
      have hsub₂ : D₂.faces ⊆ D.faces := fun f hf ↦ (hunionF f).mp (Or.inr hf)
      have hY_sub_int : ∀ v ∈ Y, v ∈ intVerts M D.faces := by
        intro v hv
        rcases Finset.mem_union.mp hv with h1 | h2'
        · exact (vPathIntVerts_subset_intVerts hconn root D hroot e.fst v h1).1
        · exact (vPathIntVerts_subset_intVerts hconn root D hroot e.snd v h2').1
      have hY_not_int : ∀ v ∈ Y, v ∉ intVerts M D₁.faces ∧ v ∉ intVerts M D₂.faces := by
        intro v hv
        rcases Finset.mem_union.mp hv with h1 | h2'
        · exact hYx_not v h1
        · exact hYy_not v h2'
      have hY_disj_old : ∀ B ∈ AD'.bags, _root_.Disjoint B Y := by
        intro B hB; rw [Finset.disjoint_left]; intro v hvB hvY
        exact AD'.bags_disj_int B hB v hvB (hY_sub_int v hvY)
      set pref₁ := [AD'.bags[2]'(AD'.len_eq ▸ (by omega))] ++ AD'.bags.drop 3 ++
        [AD'.bags[0]'(AD'.len_eq ▸ AD'.size_pos)]
      set tail₁ := optBagList Y_x ++ optBagList Y_y
      have hpref₁_len : pref₁.length = 3 := by simp [pref₁, hlenB']
      have hpref₁_mem : ∀ B ∈ pref₁, B ∈ AD'.bags := by
        intro B hB; simp only [pref₁, List.mem_append, List.mem_singleton] at hB
        rcases hB with (rfl | h2') | rfl
        · exact List.getElem_mem _
        · exact List.mem_of_mem_drop h2'
        · exact List.getElem_mem _
      have htail₁_le : tail₁.length ≤ 2 := by
        simp only [tail₁, List.length_append]
        have := optBagList_length_le Y_x; have := optBagList_length_le Y_y; omega
      have htail₁_sub : ∀ Z ∈ tail₁, Z ⊆ Y := by
        intro Z hZ; simp only [tail₁, List.mem_append, mem_optBagList_iff] at hZ
        rcases hZ with ⟨_, rfl⟩ | ⟨_, rfl⟩
        · exact Finset.subset_union_left
        · exact Finset.subset_union_right
      obtain ⟨AD₁', hAD₁'_b⟩ := compressTail AD₁ pref₁ tail₁
        (by simpa [pref₁, tail₁, List.append_assoc] using hAD₁_b) htail₁_le Y htail₁_sub
        (fun B hB ↦ hY_disj_old B (hpref₁_mem B hB)) (fun v hv ↦ (hY_not_int v hv).1)
      set pref₂ := [AD'.bags[0]'(AD'.len_eq ▸ AD'.size_pos)] ++ ((AD'.bags.drop 1).take 1) ++
        [AD'.bags[2]'(AD'.len_eq ▸ (by omega))]
      set tail₂ := optBagList Y_y ++ optBagList Y_x
      have hpref₂_len : pref₂.length = 3 := by simp [pref₂, hlenB']
      have hpref₂_mem : ∀ B ∈ pref₂, B ∈ AD'.bags := by
        intro B hB; simp only [pref₂, List.mem_append, List.mem_singleton] at hB
        rcases hB with (rfl | h2') | rfl
        · exact List.getElem_mem _
        · exact List.mem_of_mem_drop (List.mem_of_mem_take h2')
        · exact List.getElem_mem _
      have htail₂_le : tail₂.length ≤ 2 := by
        simp only [tail₂, List.length_append]
        have := optBagList_length_le Y_x; have := optBagList_length_le Y_y; omega
      have htail₂_sub : ∀ Z ∈ tail₂, Z ⊆ Y := by
        intro Z hZ; simp only [tail₂, List.mem_append, mem_optBagList_iff] at hZ
        rcases hZ with ⟨_, rfl⟩ | ⟨_, rfl⟩
        · exact Finset.subset_union_right
        · exact Finset.subset_union_left
      obtain ⟨AD₂', hAD₂'_b⟩ := compressTail AD₂ pref₂ tail₂
        (by simpa [pref₂, tail₂, List.append_assoc] using hAD₂_b) htail₂_le Y htail₂_sub
        (fun B hB ↦ hY_disj_old B (hpref₂_mem B hB)) (fun v hv ↦ (hY_not_int v hv).2)
      have hlen₁' : AD₁'.arcs.length ≤ 4 := by
        rw [AD₁'.len_eq, hAD₁'_b]; split_ifs <;> simp [hpref₁_len]
      have hlen₂' : AD₂'.arcs.length ≤ 4 := by
        rw [AD₂'.len_eq, hAD₂'_b]; split_ifs <;> simp [hpref₂_len]
      let I₁ := ih' D₁ AD₁' hsub₁ hc₁ hlen₁'
      let I₂ := ih' D₂ AD₂' hsub₂ hc₂ hlen₂'
      let S : Finset (Finset V) := AD'.bags.toFinset ∪ (optBagList Y).toFinset
      have hmemS : ∀ B, B ∈ S ↔ B ∈ AD'.bags ∨ (Y.Nonempty ∧ B = Y) := by
        intro B; simp only [S, Finset.mem_union, List.mem_toFinset, mem_optBagList_iff]
      have hS_card : S.card ≤ 4 + 1 := by
        have h1 : S.card ≤ AD'.bags.toFinset.card + (optBagList Y).toFinset.card :=
          Finset.card_union_le AD'.bags.toFinset (optBagList Y).toFinset
        have h2' := List.toFinset_card_le AD'.bags
        have h3' := List.toFinset_card_le (optBagList Y)
        have h4' := optBagList_length_le Y
        omega
      let ch₁ : ChildInv root 4 2 D S :=
        { disk := D₁, ad := AD₁', inv := I₁
          faces_sub := hsub₁
          bags_sub := fun B hB ↦ by
            rw [hAD₁'_b] at hB
            rcases List.mem_append.mp hB with hp | ht
            · exact (hmemS B).mpr (Or.inl (hpref₁_mem B hp))
            · split_ifs at ht with hnil
              · simp at ht
              · simp only [List.mem_singleton] at ht; subst ht
                obtain ⟨Z, hZ⟩ := List.exists_mem_of_ne_nil tail₁ hnil
                have hZne : Z.Nonempty := by
                  simp only [tail₁, List.mem_append, mem_optBagList_iff] at hZ
                  rcases hZ with ⟨h, rfl⟩ | ⟨h, rfl⟩ <;> exact h
                exact (hmemS Y).mpr (Or.inr ⟨hZne.mono (htail₁_sub Z hZ), rfl⟩)
          S_disj_int := fun B hB v hv hint ↦ by
            rcases (hmemS B).mp hB with h1 | ⟨_, rfl⟩
            · exact AD'.bags_disj_int B h1 v hv (hint₁ hint)
            · exact (hY_not_int v hv).1 hint }
      let ch₂ : ChildInv root 4 2 D S :=
        { disk := D₂, ad := AD₂', inv := I₂
          faces_sub := hsub₂
          bags_sub := fun B hB ↦ by
            rw [hAD₂'_b] at hB
            rcases List.mem_append.mp hB with hp | ht
            · exact (hmemS B).mpr (Or.inl (hpref₂_mem B hp))
            · split_ifs at ht with hnil
              · simp at ht
              · simp only [List.mem_singleton] at ht; subst ht
                obtain ⟨Z, hZ⟩ := List.exists_mem_of_ne_nil tail₂ hnil
                have hZne : Z.Nonempty := by
                  simp only [tail₂, List.mem_append, mem_optBagList_iff] at hZ
                  rcases hZ with ⟨h, rfl⟩ | ⟨h, rfl⟩ <;> exact h
                exact (hmemS Y).mpr (Or.inr ⟨hZne.mono (htail₂_sub Z hZ), rfl⟩)
          S_disj_int := fun B hB v hv hint ↦ by
            rcases (hmemS B).mp hB with h1 | ⟨_, rfl⟩
            · exact AD'.bags_disj_int B h1 v hv (hint₂ hint)
            · exact (hY_not_int v hv).2 hint }
      refine ⟨DiskInv.ofRotate (k := r.val) (DiskInv.combine AD' S [ch₁, ch₂]
        (fun B hB ↦ (hmemS B).mpr (Or.inl hB)) hS_card
        (fun B hB ↦ by
          rcases (hmemS B).mp hB with h1 | ⟨hYne, rfl⟩
          · exact Or.inl h1
          · exact Or.inr ⟨hYne, hY_sub_int⟩)
        (fun B₁ h1 B₂ h2' hne ↦ by
          rcases (hmemS B₁).mp h1 with h1a | ⟨_, rfl⟩ <;>
            rcases (hmemS B₂).mp h2' with h2a | ⟨_, rfl⟩
          · exact bdy_bags_disjoint AD' h1a h2a hne
          · exact hY_disj_old B₁ h1a
          · exact (hY_disj_old B₂ h2a).symm
          · exact (hne rfl).elim)
        (fun B hB hnot dd ↦ by
          rcases (hmemS B).mp hB with h1 | ⟨_, rfl⟩
          · exact (hnot h1).elim
          · exact layered_union_two root Y_x Y_y
              (vPathIntVerts_layeredWidth_one hconn root D hroot e.fst)
              (vPathIntVerts_layeredWidth_one hconn root D hroot e.snd) dd)
        (by simp [ch₁, ch₂, hdisjF])
        (fun v hv ↦ by
          rcases hpart v hv with h1 | h2' | h3 | h4
          · exact Or.inr ⟨ch₁, by simp, h1⟩
          · exact Or.inr ⟨ch₂, by simp, h2'⟩
          · have hvY : v ∈ Y := Finset.mem_union_left _ h3
            exact Or.inl ⟨Y, (hmemS Y).mpr (Or.inr ⟨⟨v, hvY⟩, rfl⟩), hvY⟩
          · have hvY : v ∈ Y := Finset.mem_union_right _ h4
            exact Or.inl ⟨Y, (hmemS Y).mpr (Or.inr ⟨⟨v, hvY⟩, rfl⟩), hvY⟩))⟩

end FourArcInduction

/-! ### 2. Theorem 1 (`tw = 6, c = 1`): 5-Arc Pentagram Sperner Induction -/

section FiveArcInduction

variable {V : Type u} [Finite V] {T : SimpleGraph V}

/-- Every triangulated disk with at most `5` boundary arcs admits a `DiskInv` of width `≤ 6` and
layered width `≤ 1`. -/
private theorem exists_diskInv_five {M : PlanarMap T} (h2 : T.IsVertexConnected 2)
    (htri : ∀ d : T.Dart, (M.facePerm ^ 3) d = d) (hconn : T.Connected) (root : V) :
    ∀ (n : ℕ) (D : Disk M) (AD : ArcDecomp D),
      D.faces.card ≤ n → root ∉ intVerts M D.faces → AD.arcs.length ≤ 5 →
      Nonempty (DiskInv root 6 1 AD) := by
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
        D'.faces ⊆ D.faces → D'.faces.card < D.faces.card → AD'.arcs.length ≤ 5 →
          DiskInv root 6 1 AD' := fun D' AD' hsub hc hl ↦
      Classical.choice (ih D' AD' (by omega) (fun h ↦ hroot (intVerts_mono hsub h)) hl)
    by_cases hlt : AD.arcs.length < 5
    · exact DiskInv.stepLt h2 htri hconn hroot AD hlt (by omega) (by omega)
        (fun D' AD' hsub hc hl ↦ ⟨ih' D' AD' hsub hc hl⟩)
    · have hm5 : AD.arcs.length = 5 := by omega
      obtain ⟨r, d₀, hfD, hc0, hc1, hc2⟩ :=
        exists_pos_nonconsec_rainbow_face_five h2 htri hconn root hroot AD hm5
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
      set AD' := AD.rotate r.val
      have hm5' : AD'.arcs.length = 5 := (AD.rotate_size r.val).trans hm5
      have hlenB' : AD'.bags.length = 5 := AD'.len_eq ▸ hm5'
      set B₀ := AD'.bags[0]'(by omega); set B₁ := AD'.bags[1]'(by omega)
      set B₂ := AD'.bags[2]'(by omega); set B₃ := AD'.bags[3]'(by omega)
      set B₄ := AD'.bags[4]'(by omega)
      have hAD'_bags : AD'.bags = [B₀, B₁, B₂, B₃, B₄] := by
        rw [← List.drop_zero (l := AD'.bags),
          List.drop_eq_getElem_cons (by omega : 0 < AD'.bags.length),
          show (0 : ℕ) + 1 = 1 by rfl,
          List.drop_eq_getElem_cons (by omega : 1 < AD'.bags.length),
          show (1 : ℕ) + 1 = 2 by rfl,
          List.drop_eq_getElem_cons (by omega : 2 < AD'.bags.length),
          show (2 : ℕ) + 1 = 3 by rfl,
          List.drop_eq_getElem_cons (by omega : 3 < AD'.bags.length),
          show (3 : ℕ) + 1 = 4 by rfl,
          List.drop_eq_getElem_cons (by omega : 4 < AD'.bags.length),
          List.drop_eq_nil_of_le (by omega)]
      have huV : u ∈ vertsOf M D.faces := (mem_vertsOf_iff M D.faces u).mpr ⟨d₀, hfD, rfl⟩
      have hvV : v ∈ vertsOf M D.faces := (mem_vertsOf_iff M D.faces v).mpr ⟨d₁, hf1, rfl⟩
      have hwV : w ∈ vertsOf M D.faces := (mem_vertsOf_iff M D.faces w).mpr ⟨d₂, hf2, rfl⟩
      have hu_bdy := hitBdy_mem_bdyVerts hconn root hroot huV
      have hv_bdy := hitBdy_mem_bdyVerts hconn root hroot hvV
      have hw_bdy := hitBdy_mem_bdyVerts hconn root hroot hwV
      have hu_bag : hitBdy hconn root D hroot u ∈ B₀ :=
        mem_rot_bag_of_bdyColor_eq AD hm5 hu_bdy r (k := 0) (by omega) (by simpa using hc0)
      have hv_bag : hitBdy hconn root D hroot v ∈ B₁ :=
        mem_rot_bag_of_bdyColor_eq AD hm5 hv_bdy r (k := 1) (by omega) (by simpa using hc1)
      have hw_bag : hitBdy hconn root D hroot w ∈ B₃ :=
        mem_rot_bag_of_bdyColor_eq AD hm5 hw_bdy r (k := 3) (by omega) (by simpa using hc2)
      set Y_u := vPathIntVerts hconn root D hroot u
      set Y_v := vPathIntVerts hconn root D hroot v
      set Y_w := vPathIntVerts hconn root D hroot w
      have hne_uv : hitBdy hconn root D hroot u ≠ hitBdy hconn root D hroot v := fun h ↦
        Finset.disjoint_left.mp (AD'.bags_disjoint_of_ne (by omega : 0 < AD'.bags.length)
          (by omega : 1 < AD'.bags.length) (by omega)) hu_bag (h ▸ hv_bag)
      have hne_vw : hitBdy hconn root D hroot v ≠ hitBdy hconn root D hroot w := fun h ↦
        Finset.disjoint_left.mp (AD'.bags_disjoint_of_ne (by omega : 1 < AD'.bags.length)
          (by omega : 3 < AD'.bags.length) (by omega)) hv_bag (h ▸ hw_bag)
      have hne_uw : hitBdy hconn root D hroot u ≠ hitBdy hconn root D hroot w := fun h ↦
        Finset.disjoint_left.mp (AD'.bags_disjoint_of_ne (by omega : 0 < AD'.bags.length)
          (by omega : 3 < AD'.bags.length) (by omega)) hu_bag (h ▸ hw_bag)
      have hdisj_uv : _root_.Disjoint Y_u Y_v := vPathIntVerts_disjoint hconn root D hroot hne_uv
      have hdisj_vw : _root_.Disjoint Y_v Y_w := vPathIntVerts_disjoint hconn root D hroot hne_vw
      have hdisj_uw : _root_.Disjoint Y_u Y_w := vPathIntVerts_disjoint hconn root D hroot hne_uw
      -- **Split 1**: `d₂.symm ∈ intDarts M D.faces` (endpoints have non-consecutive colors 3 & 0).
      have hd2_int : d₂ ∈ intDarts M D.faces := by
        have hc_w : (AD'.bdyColor (hitBdy hconn root D hroot d₂.fst)).val = 3 :=
          congrArg Fin.val (AD'.bdyColor_eq_of_mem_bag hw_bdy (by omega : 3 < AD'.arcs.length)
            hw_bag)
        have hc_u : (AD'.bdyColor (hitBdy hconn root D hroot d₂.snd)).val = 0 := by
          rw [hs2]
          exact congrArg Fin.val (AD'.bdyColor_eq_of_mem_bag hu_bdy
            (by omega : 0 < AD'.arcs.length) hu_bag)
        refine AD'.mem_intDarts_of_nonconsec_bdyColor hconn root hroot hf2 ?_ ?_
        · rw [hc_w, hc_u]; omega
        · rw [hc_w, hc_u, hm5']; omega
      obtain ⟨D₁, D₂, AD₁, AD₂, hdisj12, hunion12, hc₁, hc₂, _, hd2_bdy2, _, hf2_D2, _,
        hAD1_b, hAD2_b, hint1, hint2, _, hpart12, hYu_n, hYw_n⟩ :=
        AD'.split_vPath_join h2 hconn root hroot (intDarts_symm hd2_int) (by omega : 0 < 3)
          (by omega) (by change hitBdy hconn root D hroot d₂.snd ∈ _; rw [hs2]; exact hu_bag)
          (by change hitBdy hconn root D hroot w ∈ _; exact hw_bag)
      have hsub1 : D₁.faces ⊆ D.faces := fun f hf ↦ (hunion12 f).mp (Or.inl hf)
      have hsub2 : D₂.faces ⊆ D.faces := fun f hf ↦ (hunion12 f).mp (Or.inr hf)
      have hroot2 : root ∉ intVerts M D₂.faces := fun h ↦ hroot (intVerts_mono hsub2 h)
      have hf0_D2 : faceOf M d₀ ∈ D₂.faces := by
        rw [Dart.symm_symm, faceOf_facePerm_pow] at hf2_D2; exact hf2_D2
      have hd2_bdy2' : d₂ ∈ bdyDarts M D₂.faces := by simpa using hd2_bdy2
      have hAD1_eq : AD₁.bags = [B₃, B₄, B₀] ++ optBagList Y_u ++ optBagList Y_w := by
        simpa [hAD'_bags, hs2, Y_u, Y_w, List.append_assoc] using hAD1_b
      have hAD2_eq : AD₂.bags = [B₀, B₁, B₂, B₃] ++ optBagList Y_w ++ optBagList Y_u := by
        simpa [hAD'_bags, hs2, Y_u, Y_w, List.append_assoc] using hAD2_b
      -- `AD₁` already has `≤ 5` bags: recurse directly!
      have hlen1 : AD₁.arcs.length ≤ 5 := by
        rw [AD₁.len_eq, hAD1_eq]
        simp only [List.length_append, List.length_cons, List.length_nil]
        have := optBagList_length_le Y_u; have := optBagList_length_le Y_w; omega
      let I₁ := ih' D₁ AD₁ hsub1 hc₁ hlen1
      -- Subdisk stability for `v` in `D₂`.
      have hv_D2 : v ∈ vertsOf M D₂.faces :=
        (mem_vertsOf_iff M D₂.faces v).mpr ⟨d₁, by rw [faceOf_facePerm]; exact hf0_D2, rfl⟩
      have hYv_not_bdy2 : ∀ x ∈ Y_v, x ∉ bdyVerts M D₂.faces := by
        intro x hx hxb
        obtain ⟨i, hi, hxi⟩ := AD₂.exists_bag_of_mem_bdyVerts hxb
        have hmem : AD₂.bags[i]'(AD₂.len_eq ▸ hi) ∈
            [B₀, B₁, B₂, B₃] ++ optBagList Y_w ++ optBagList Y_u :=
          hAD2_eq ▸ List.getElem_mem _
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
          mem_optBagList_iff] at hmem
        have hxint : x ∈ intVerts M D.faces :=
          (vPathIntVerts_subset_intVerts hconn root D hroot v x hx).1
        rcases hmem with ((hB | ⟨_, hB⟩) | ⟨_, hB⟩)
        · rcases hB with hB | hB | hB | hB <;>
            exact AD'.bags_disj_int _ (by rw [hAD'_bags]; simp) x (hB ▸ hxi) hxint
        · exact Finset.disjoint_left.mp hdisj_vw hx (hB ▸ hxi)
        · exact Finset.disjoint_right.mp hdisj_uv hx (hB ▸ hxi)
      obtain ⟨_, hhit_v2, hYv_eq2, _⟩ :=
        vPathToBdy_eq_of_subdisk hconn root hsub2 hroot hroot2 hv_D2 hYv_not_bdy2
      have hYv_eq2' : vPathIntVerts hconn root D₂ hroot2 d₁.fst = Y_v := hYv_eq2
      -- `w ∈ bdyVerts D₂`, so `hitBdy D₂ w = w` and `vPathIntVerts D₂ w = ∅`.
      have hw_bdy2 : w ∈ bdyVerts M D₂.faces :=
        (mem_bdyVerts_iff M D₂.faces w).mpr ⟨d₂, hd2_bdy2', rfl⟩
      have hw_ni2 : w ∉ intVerts M D₂.faces := fun h ↦
        ((mem_intVerts_iff M D₂.faces w).mp h).2 hw_bdy2
      have hhit_w2 : hitBdy hconn root D₂ hroot2 w = w :=
        hitBdy_of_not_int hconn root D₂ hroot2 hw_ni2
      have hYw_eq2 : vPathIntVerts hconn root D₂ hroot2 w = ∅ :=
        vPathIntVerts_eq_empty_of_not_int hconn root D₂ hroot2 hw_ni2
      have hopt_w2 : optBagList (vPathIntVerts hconn root D₂ hroot2 w) = [] := by
        rw [hYw_eq2]; exact optBagList_empty
      -- **Split 2**: Rotate `AD₂` by 1 so `B₁` is at index `0` and `w`'s bag is at `iv₁ ∈ {2, 3}`.
      set AD₂' := AD₂.rotate 1
      have hlen2_ge : 4 ≤ AD₂.arcs.length := by rw [AD₂.len_eq, hAD2_eq]; simp
      have hmod1 : 1 % AD₂.arcs.length = 1 := Nat.mod_eq_of_lt (by omega)
      have hAD2'_b : AD₂'.bags = [B₁, B₂, B₃] ++ optBagList Y_w ++ optBagList Y_u ++ [B₀] := by
        rw [AD₂.rotate_bags 1, hmod1, hAD2_eq]; simp [List.append_assoc]
      set iv₁ : ℕ := if Y_w.Nonempty then 3 else 2
      have hiv₁_lt : iv₁ < AD₂'.arcs.length := by
        rw [AD₂'.len_eq, hAD2'_b]
        by_cases hwne : Y_w.Nonempty <;> simp [iv₁, hwne, optBagList_eq_if]
      have h0_v2 : hitBdy hconn root D₂ hroot2 d₁.fst ∈
          AD₂'.bags[0]'(AD₂'.len_eq ▸ AD₂'.size_pos) := by
        simp only [hAD2'_b, List.append_assoc, List.cons_append, List.nil_append,
          List.getElem_cons_zero]
        exact hhit_v2.symm ▸ hv_bag
      have hiv_w2 : hitBdy hconn root D₂ hroot2 d₁.snd ∈
          AD₂'.bags[iv₁]'(AD₂'.len_eq ▸ hiv₁_lt) := by
        rw [hs1, hhit_w2]
        by_cases hwne : Y_w.Nonempty
        · have hwi : w ∈ intVerts M D.faces := by
            by_contra hni
            have h0 : Y_w = ∅ := vPathIntVerts_eq_empty_of_not_int hconn root D hroot hni
            rw [h0] at hwne; exact Finset.not_nonempty_empty hwne
          have hget : AD₂'.bags[iv₁]'(AD₂'.len_eq ▸ hiv₁_lt) = Y_w := by
            simp only [hAD2'_b, iv₁, hwne, ↓reduceIte, optBagList_eq_if, List.cons_append,
              List.nil_append, List.getElem_cons_succ, List.getElem_cons_zero]
          rw [hget]; exact self_mem_vPathIntVerts_of_int hconn root D hroot hwi
        · have hwni : w ∉ intVerts M D.faces := fun hwi ↦
            hwne ⟨w, self_mem_vPathIntVerts_of_int hconn root D hroot hwi⟩
          have hget : AD₂'.bags[iv₁]'(AD₂'.len_eq ▸ hiv₁_lt) = B₃ := by
            simp only [hAD2'_b, iv₁, hwne, ↓reduceIte, List.append_assoc, List.cons_append,
              List.nil_append, List.getElem_cons_succ, List.getElem_cons_zero]
          rw [hget]; rwa [hitBdy_of_not_int hconn root D hroot hwni] at hw_bag
      have hd1_int2 : d₁ ∈ intDarts M D₂.faces := by
        have hfv2 : faceOf M d₁ ∈ D₂.faces := by rw [faceOf_facePerm]; exact hf0_D2
        have hvb2 := hitBdy_mem_bdyVerts hconn root hroot2 hv_D2
        have hwb2 := hitBdy_mem_bdyVerts hconn root hroot2
          ((mem_vertsOf_iff M D₂.faces w).mpr ⟨d₂, by rw [faceOf_facePerm_pow]; exact hf0_D2, rfl⟩)
        have hc_v := congrArg Fin.val (AD₂'.bdyColor_eq_of_mem_bag hvb2 AD₂'.size_pos h0_v2)
        have hc_w := congrArg Fin.val (AD₂'.bdyColor_eq_of_mem_bag (hs1 ▸ hwb2) hiv₁_lt hiv_w2)
        refine AD₂'.mem_intDarts_of_nonconsec_bdyColor hconn root hroot2 hfv2 ?_ ?_
        · rw [hc_v, hc_w]; by_cases h : Y_w.Nonempty <;> simp [iv₁, h]
        · rw [hc_v, hc_w]
          have hge4 : 4 ≤ AD₂'.arcs.length := by rw [AD₂'.len_eq, hAD2'_b]; simp; omega
          rw [Nat.mod_eq_of_lt (by omega : 0 + 1 < AD₂'.arcs.length)]
          by_cases h : Y_w.Nonempty <;> simp [iv₁, h]
      obtain ⟨D₂₁, D₂₂, AD₂₁, AD₂₂, hdisj2122, hunion2122, hc21, hc22, _, _, _, _, _,
        hAD21_b, hAD22_b, hint21, hint22, _, hpart2122, hYv_n2, _⟩ :=
        AD₂'.split_vPath_join h2 hconn root hroot2 hd1_int2
          (by by_cases h : Y_w.Nonempty <;> simp [iv₁, h]) hiv₁_lt h0_v2 hiv_w2
      have hsub21 : D₂₁.faces ⊆ D₂.faces := fun f hf ↦ (hunion2122 f).mp (Or.inl hf)
      have hsub22 : D₂₂.faces ⊆ D₂.faces := fun f hf ↦ (hunion2122 f).mp (Or.inr hf)
      have hlen21 : AD₂₁.arcs.length ≤ 5 := by
        rw [AD₂₁.len_eq, hAD21_b, hs1, hopt_w2, List.append_nil, hYv_eq2']
        by_cases hwne : Y_w.Nonempty <;> by_cases hune : Y_u.Nonempty <;>
          by_cases hvne : Y_v.Nonempty <;>
          simp [hAD2'_b, iv₁, hwne, hune, hvne, optBagList_eq_if]
      have hlen22 : AD₂₂.arcs.length ≤ 5 := by
        rw [AD₂₂.len_eq, hAD22_b, hs1, hopt_w2, List.append_nil, hYv_eq2']
        have hv_l := optBagList_length_le Y_v
        simp only [List.length_append, List.length_singleton, List.length_take, List.length_drop]
        by_cases hwne : Y_w.Nonempty <;> simp [iv₁, hwne] <;> omega
      let I₂₁ := ih' D₂₁ AD₂₁ (hsub21.trans hsub2) (lt_trans hc21 hc₂) hlen21
      let I₂₂ := ih' D₂₂ AD₂₂ (hsub22.trans hsub2) (lt_trans hc22 hc₂) hlen22
      -- Combine `[I₂₁, I₂₂]` into `I₂' : DiskInv root 6 1 AD₂'`, then rotate to `I₂`.
      let S₂ : Finset (Finset V) := AD₂'.bags.toFinset ∪ (optBagList Y_v).toFinset
      have hmemS₂ : ∀ B, B ∈ S₂ ↔ B ∈ AD₂'.bags ∨ (Y_v.Nonempty ∧ B = Y_v) := by
        intro B; simp only [S₂, Finset.mem_union, List.mem_toFinset, mem_optBagList_iff]
      have hS₂_card : S₂.card ≤ 6 + 1 := by
        have h1 : S₂.card ≤ AD₂'.bags.toFinset.card + (optBagList Y_v).toFinset.card :=
          Finset.card_union_le AD₂'.bags.toFinset (optBagList Y_v).toFinset
        have h2' := List.toFinset_card_le AD₂'.bags
        have h3' := List.toFinset_card_le (optBagList Y_v)
        have hAD2'_len : AD₂'.bags.length ≤ 6 := by
          rw [hAD2'_b]; simp only [List.length_append, List.length_cons, List.length_nil]
          have := optBagList_length_le Y_w; have := optBagList_length_le Y_u; omega
        have hv_l := optBagList_length_le Y_v
        omega
      have hYv_sub_int2 : ∀ x ∈ Y_v, x ∈ intVerts M D₂.faces := fun x hx ↦
        (vPathIntVerts_subset_intVerts hconn root D₂ hroot2 v x (hYv_eq2.symm ▸ hx)).1
      let ch₂₁ : ChildInv root 6 1 D₂ S₂ :=
        { disk := D₂₁, ad := AD₂₁, inv := I₂₁
          faces_sub := hsub21
          bags_sub := fun B hB ↦ by
            rw [hAD21_b, hs1, hopt_w2, List.append_nil, hYv_eq2'] at hB
            simp only [List.mem_append, List.mem_singleton] at hB
            rw [hmemS₂]
            rcases hB with ((rfl | h2') | rfl) | h4
            · exact Or.inl (List.getElem_mem _)
            · exact Or.inl (List.mem_of_mem_drop h2')
            · exact Or.inl (List.getElem_mem _)
            · exact Or.inr ((mem_optBagList_iff Y_v B).mp h4)
          S_disj_int := fun B hB x hx hint ↦ by
            rcases (hmemS₂ B).mp hB with h1 | ⟨_, rfl⟩
            · exact AD₂'.bags_disj_int B h1 x hx (hint21 hint)
            · exact (hYv_n2 x (hYv_eq2'.symm ▸ hx)).1 hint }
      let ch₂₂ : ChildInv root 6 1 D₂ S₂ :=
        { disk := D₂₂, ad := AD₂₂, inv := I₂₂
          faces_sub := hsub22
          bags_sub := fun B hB ↦ by
            rw [hAD22_b, hs1, hopt_w2, List.append_nil, hYv_eq2'] at hB
            simp only [List.mem_append, List.mem_singleton] at hB
            rw [hmemS₂]
            rcases hB with ((rfl | h2') | rfl) | h4
            · exact Or.inl (List.getElem_mem _)
            · exact Or.inl (List.mem_of_mem_drop (List.mem_of_mem_take h2'))
            · exact Or.inl (List.getElem_mem _)
            · exact Or.inr ((mem_optBagList_iff Y_v B).mp h4)
          S_disj_int := fun B hB x hx hint ↦ by
            rcases (hmemS₂ B).mp hB with h1 | ⟨_, rfl⟩
            · exact AD₂'.bags_disj_int B h1 x hx (hint22 hint)
            · exact (hYv_n2 x (hYv_eq2'.symm ▸ hx)).2 hint }
      let I₂ : DiskInv root 6 1 AD₂ :=
        DiskInv.ofRotate (k := 1) (DiskInv.combine AD₂' S₂ [ch₂₁, ch₂₂]
          (fun B hB ↦ (hmemS₂ B).mpr (Or.inl hB)) hS₂_card
          (fun B hB ↦ by
            rcases (hmemS₂ B).mp hB with h1 | ⟨hne, rfl⟩
            · exact Or.inl h1
            · exact Or.inr ⟨hne, hYv_sub_int2⟩)
          (fun B₁ h1 B₂ h2' hne ↦ by
            rcases (hmemS₂ B₁).mp h1 with h1a | ⟨_, rfl⟩ <;>
              rcases (hmemS₂ B₂).mp h2' with h2a | ⟨_, rfl⟩
            · exact bdy_bags_disjoint AD₂' h1a h2a hne
            · rw [Finset.disjoint_left]; intro x hx1 hx2
              exact AD₂'.bags_disj_int B₁ h1a x hx1 (hYv_sub_int2 x hx2)
            · rw [Finset.disjoint_right]; intro x hx2 hx1
              exact AD₂'.bags_disj_int B₂ h2a x hx2 (hYv_sub_int2 x hx1)
            · exact (hne rfl).elim)
          (fun B hB hnot dd ↦ by
            rcases (hmemS₂ B).mp hB with h1 | ⟨_, rfl⟩
            · exact (hnot h1).elim
            · exact vPathIntVerts_layeredWidth_one hconn root D hroot v dd)
          (by simp [ch₂₁, ch₂₂, hdisj2122])
          (fun x hx ↦ by
            rcases hpart2122 x hx with h1 | h2' | h3 | h4
            · exact Or.inr ⟨ch₂₁, by simp, h1⟩
            · exact Or.inr ⟨ch₂₂, by simp, h2'⟩
            · rw [hYv_eq2'] at h3
              exact Or.inl ⟨Y_v, (hmemS₂ Y_v).mpr (Or.inr ⟨⟨x, h3⟩, rfl⟩), h3⟩
            · rw [hs1, hYw_eq2] at h4; exact (Finset.notMem_empty x h4).elim))
      -- Combine `[I₁, I₂]` into `I' : DiskInv root 6 1 AD'`, then rotate to `I`.
      let S₁ : Finset (Finset V) :=
        AD'.bags.toFinset ∪ (optBagList Y_u).toFinset ∪ (optBagList Y_w).toFinset
      have hmemS₁ : ∀ B, B ∈ S₁ ↔
          B ∈ AD'.bags ∨ (Y_u.Nonempty ∧ B = Y_u) ∨ (Y_w.Nonempty ∧ B = Y_w) := by
        intro B
        simp only [S₁, Finset.mem_union, List.mem_toFinset, mem_optBagList_iff, or_assoc]
      have hS₁_card : S₁.card ≤ 6 + 1 := by
        have h1 : S₁.card ≤
            (AD'.bags.toFinset ∪ (optBagList Y_u).toFinset).card + (optBagList Y_w).toFinset.card :=
          Finset.card_union_le (AD'.bags.toFinset ∪ (optBagList Y_u).toFinset)
            (optBagList Y_w).toFinset
        have h2' := Finset.card_union_le AD'.bags.toFinset (optBagList Y_u).toFinset
        have h3' := List.toFinset_card_le AD'.bags
        have h4' := List.toFinset_card_le (optBagList Y_u)
        have h5' := List.toFinset_card_le (optBagList Y_w)
        have hu_l := optBagList_length_le Y_u; have hw_l := optBagList_length_le Y_w
        omega
      have hYu_sub : ∀ x ∈ Y_u, x ∈ intVerts M D.faces :=
        fun x hx ↦ (vPathIntVerts_subset_intVerts hconn root D hroot u x hx).1
      have hYw_sub : ∀ x ∈ Y_w, x ∈ intVerts M D.faces :=
        fun x hx ↦ (vPathIntVerts_subset_intVerts hconn root D hroot w x hx).1
      let ch₁ : ChildInv root 6 1 D S₁ :=
        { disk := D₁, ad := AD₁, inv := I₁
          faces_sub := hsub1
          bags_sub := fun B hB ↦ by
            rw [hAD1_eq] at hB
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
              mem_optBagList_iff] at hB
            rw [hmemS₁]
            rcases hB with ((hB | hB) | hB)
            · exact Or.inl (by rw [hAD'_bags]; rcases hB with rfl | rfl | rfl <;> simp)
            · exact Or.inr (Or.inl hB)
            · exact Or.inr (Or.inr hB)
          S_disj_int := fun B hB x hx hint ↦ by
            rcases (hmemS₁ B).mp hB with h1 | ⟨_, rfl⟩ | ⟨_, rfl⟩
            · exact AD'.bags_disj_int B h1 x hx (hint1 hint)
            · exact (hYu_n x (by simpa [hs2] using hx)).1 hint
            · exact (hYw_n x hx).1 hint }
      let ch₂ : ChildInv root 6 1 D S₁ :=
        { disk := D₂, ad := AD₂, inv := I₂
          faces_sub := hsub2
          bags_sub := fun B hB ↦ by
            rw [hAD2_eq] at hB
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
              mem_optBagList_iff] at hB
            rw [hmemS₁]
            rcases hB with ((hB | hB) | hB)
            · exact Or.inl (by rw [hAD'_bags]; rcases hB with rfl | rfl | rfl | rfl <;> simp)
            · exact Or.inr (Or.inr hB)
            · exact Or.inr (Or.inl hB)
          S_disj_int := fun B hB x hx hint ↦ by
            rcases (hmemS₁ B).mp hB with h1 | ⟨_, rfl⟩ | ⟨_, rfl⟩
            · exact AD'.bags_disj_int B h1 x hx (hint2 hint)
            · exact (hYu_n x (by simpa [hs2] using hx)).2 hint
            · exact (hYw_n x hx).2 hint }
      refine ⟨DiskInv.ofRotate (k := r.val) (DiskInv.combine AD' S₁ [ch₁, ch₂]
        (fun B hB ↦ (hmemS₁ B).mpr (Or.inl hB)) hS₁_card
        (fun B hB ↦ by
          rcases (hmemS₁ B).mp hB with h1 | ⟨hne, rfl⟩ | ⟨hne, rfl⟩
          · exact Or.inl h1
          · exact Or.inr ⟨hne, hYu_sub⟩
          · exact Or.inr ⟨hne, hYw_sub⟩)
        (fun B₁ h1 B₂ h2' hne ↦ by
          rcases (hmemS₁ B₁).mp h1 with h1a | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
            rcases (hmemS₁ B₂).mp h2' with h2a | ⟨_, rfl⟩ | ⟨_, rfl⟩
          · exact bdy_bags_disjoint AD' h1a h2a hne
          · rw [Finset.disjoint_left]; intro x hx1 hx2
            exact AD'.bags_disj_int B₁ h1a x hx1 (hYu_sub x hx2)
          · rw [Finset.disjoint_left]; intro x hx1 hx2
            exact AD'.bags_disj_int B₁ h1a x hx1 (hYw_sub x hx2)
          · rw [Finset.disjoint_right]; intro x hx2 hx1
            exact AD'.bags_disj_int B₂ h2a x hx2 (hYu_sub x hx1)
          · exact (hne rfl).elim
          · exact hdisj_uw
          · rw [Finset.disjoint_right]; intro x hx2 hx1
            exact AD'.bags_disj_int B₂ h2a x hx2 (hYw_sub x hx1)
          · exact hdisj_uw.symm
          · exact (hne rfl).elim)
        (fun B hB hnot dd ↦ by
          rcases (hmemS₁ B).mp hB with h1 | ⟨_, rfl⟩ | ⟨_, rfl⟩
          · exact (hnot h1).elim
          · exact vPathIntVerts_layeredWidth_one hconn root D hroot u dd
          · exact vPathIntVerts_layeredWidth_one hconn root D hroot w dd)
        (by simp [ch₁, ch₂, hdisj12])
        (fun x hx ↦ by
          rcases hpart12 x hx with h1 | h2' | h3 | h4
          · exact Or.inr ⟨ch₁, by simp, h1⟩
          · exact Or.inr ⟨ch₂, by simp, h2'⟩
          · change x ∈ vPathIntVerts hconn root D hroot d₂.snd at h3
            rw [hs2] at h3
            exact Or.inl ⟨Y_u, (hmemS₁ Y_u).mpr (Or.inr (Or.inl ⟨⟨x, h3⟩, rfl⟩)), h3⟩
          · exact Or.inl ⟨Y_w, (hmemS₁ Y_w).mpr (Or.inr (Or.inr ⟨⟨x, h4⟩, rfl⟩)), h4⟩))⟩

end FiveArcInduction

/-! ### 3. Public Planar Graph Product Structure Theorems -/

section PublicTheorems

private lemma root_not_mem_intVerts_init {V : Type u} [Finite V] {T : SimpleGraph V}
    {M : PlanarMap T} (h2 : T.IsVertexConnected 2)
    (htri : ∀ d : T.Dart, (M.facePerm ^ 3) d = d) (d₀ : T.Dart) :
    d₀.fst ∉ intVerts M (Disk.init h2 htri d₀).faces := by
  classical
  intro hint
  have h2b : ((M.facePerm ^ 2) d₀).symm ∈ bdyDarts M (Disk.init h2 htri d₀).faces := by
    rw [Disk.init_bdyDarts]; simp
  have hfst : ((M.facePerm ^ 2) d₀).symm.fst = d₀.fst := by
    change ((M.facePerm ^ 2) d₀).snd = d₀.fst
    have hper : M.facePerm ((M.facePerm ^ 2) d₀) = d₀ := by
      change (M.facePerm * M.facePerm ^ 2) d₀ = d₀; rw [← pow_succ', htri]
    rw [← M.facePerm_fst, hper]
  exact ((mem_intVerts_iff M _ d₀.fst).mp hint).2
    ((mem_bdyVerts_iff M _ d₀.fst).mpr ⟨((M.facePerm ^ 2) d₀).symm, h2b, hfst⟩)

private lemma exists_dart_of_isVertexConnected_two {V : Type u} [Finite V] {T : SimpleGraph V}
    (h2 : T.IsVertexConnected 2) : Nonempty T.Dart := by
  classical
  let _ := Fintype.ofFinite V
  obtain ⟨v₀⟩ := (h2.connected (by decide)).nonempty
  have hdeg : 2 ≤ T.degree v₀ := h2.two_le_degree_of_two v₀
  obtain ⟨w₀, hw₀⟩ := (T.degree_pos_iff_exists_adj v₀).mp (by omega)
  exact ⟨⟨(v₀, w₀), hw₀⟩⟩

private lemma exists_strongProd_of_diskInv_exists {V : Type u} [Finite V] {G : SimpleGraph V}
    (hG : G.IsWagnerPlanar) (tw c s : ℕ) (htw : 2 ≤ tw) (hc : 1 ≤ c) (hs : 3 ≤ s)
    (hinv : ∀ (T : SimpleGraph V) (M : PlanarMap T) (_ : T.IsVertexConnected 2)
      (_ : ∀ d : T.Dart, (M.facePerm ^ 3) d = d) (_ : T.Connected) (root : V)
      (n : ℕ) (D : Disk M) (AD : ArcDecomp D),
        D.faces.card ≤ n → root ∉ intVerts M D.faces → AD.arcs.length ≤ s →
        Nonempty (DiskInv root tw c AD)) :
    ∃ (W : Type u) (_ : Finite W) (H : SimpleGraph W) (n : ℕ),
      1 ≤ n ∧ H.treewidth ≤ tw ∧
        (c = 1 → (G ⊑ H ⊠ pathGraph n)) ∧
        (G ⊑ (H ⊠ pathGraph n) ⊠ completeGraph (Fin c)) := by
  by_cases h4 : 4 ≤ Nat.card V
  · obtain ⟨T, MT, hGT, h2, htri⟩ := exists_triangulated_planarMap_of_isWagnerPlanar hG h4
    obtain ⟨d₀⟩ := exists_dart_of_isVertexConnected_two h2
    have hconn : T.Connected := h2.connected (by decide)
    have hroot := root_not_mem_intVerts_init h2 htri d₀
    set D := Disk.init h2 htri d₀
    set AD := ArcDecomp.init h2 htri d₀
    have hlen : AD.arcs.length ≤ s := by rw [AD.len_eq, ArcDecomp.init_bags]; simp; omega
    obtain ⟨I⟩ := hinv T MT h2 htri hconn d₀.fst D.faces.card D AD le_rfl hroot hlen
    exact exists_strongProd_of_diskInv hGT h2 htri d₀ d₀.fst hc I
  · obtain ⟨W, hW, H, n, hn, htw', h1, h2'⟩ :=
      exists_strongProd_of_card_le_three (G := G) (by omega) htw hc
    exact ⟨W, hW, H, n, hn, htw', fun _ ↦ h1, h2'⟩

/-- **Planar Graph Product Structure Theorem — Treewidth `6` Bound** (Ueckerdt–Wood–Yi 2022,
Theorem 1), proved under standard Lean axioms. -/
theorem exists_strongProd_pathGraph_treewidth_le_six_proved
    {V : Type u} [Finite V] {G : SimpleGraph V} (hG : G.IsWagnerPlanar) :
    ∃ (W : Type u) (_ : Finite W) (H : SimpleGraph W) (n : ℕ),
      1 ≤ n ∧ H.treewidth ≤ 6 ∧ (G ⊑ H ⊠ pathGraph n) := by
  obtain ⟨W, hW, H, n, hn, htw, h1, _⟩ :=
    exists_strongProd_of_diskInv_exists hG 6 1 5 (by omega) le_rfl (by omega)
      (fun _ _ h2 htri hconn root ↦ exists_diskInv_five h2 htri hconn root)
  exact ⟨W, hW, H, n, hn, htw, h1 rfl⟩

/-- **Planar Graph Product Structure Theorem — Treewidth `4` Times `K_2` Bound** (Dujmović in
Ueckerdt–Wood–Yi 2022, Theorem 3), proved under standard Lean axioms. -/
theorem exists_strongProd_pathGraph_completeGraph_two_treewidth_le_four_proved
    {V : Type u} [Finite V] {G : SimpleGraph V} (hG : G.IsWagnerPlanar) :
    ∃ (W : Type u) (_ : Finite W) (H : SimpleGraph W) (n : ℕ),
      1 ≤ n ∧ H.treewidth ≤ 4 ∧ (G ⊑ (H ⊠ pathGraph n) ⊠ completeGraph (Fin 2)) := by
  obtain ⟨W, hW, H, n, hn, htw, _, h2'⟩ :=
    exists_strongProd_of_diskInv_exists hG 4 2 4 (by omega) (by omega) (by omega)
      (fun _ _ h2 htri hconn root ↦ exists_diskInv_four h2 htri hconn root)
  exact ⟨W, hW, H, n, hn, htw, h2'⟩

/-- **Planar Graph Product Structure Theorem — Treewidth `3` Times `K_3` Bound** (DJMMUW 2020,
Theorem 15), proved under standard Lean axioms. -/
theorem exists_strongProd_pathGraph_completeGraph_three_treewidth_le_three_proved
    {V : Type u} [Finite V] {G : SimpleGraph V} (hG : G.IsWagnerPlanar) :
    ∃ (W : Type u) (_ : Finite W) (H : SimpleGraph W) (n : ℕ),
      1 ≤ n ∧ H.treewidth ≤ 3 ∧ (G ⊑ (H ⊠ pathGraph n) ⊠ completeGraph (Fin 3)) := by
  obtain ⟨W, hW, H, n, hn, htw, _, h3'⟩ :=
    exists_strongProd_of_diskInv_exists hG 3 3 3 (by omega) (by omega) le_rfl
      (fun _ _ h2 htri hconn root ↦ exists_diskInv_three h2 htri hconn root)
  exact ⟨W, hW, H, n, hn, htw, h3'⟩

end PublicTheorems

end PaperLib.ProductStructure
