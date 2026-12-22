module

public import PaperLib.Combinatorics.StructuralDecomposition.NearTriangulation

/-!
# Thomassen's 5-Choosability Theorem for Wagner-Planar Graphs

Proves Thomassen's (1994) celebrated `5`-choosability theorem for finite Wagner-planar simple
graphs (`SimpleGraph.exists_listColoring_five_of_isWagnerPlanar`) under standard Lean axioms,
using:

1. **Thomassen's list-coloring induction (`SimpleGraph.thomassen_listColoring`)**: every
   `2`-connected near-triangulation with a precolored outer edge, lists of size `≥ 3` on remaining
   outer vertices, and lists of size `≥ 5` on interior vertices admits a proper list coloring
   extending the precoloring (splitting along an outer chord or deleting an outer neighbor of the
   precolored edge and removing two colors from its interior neighbors).
2. **Decomposition into `3`-connected minors (`SimpleGraph.exists_listColoring_precolored_edge`)**:
   reduces arbitrary finite Wagner-planar graphs with a precolored edge (via `0`-, `1`-, and
   `2`-separators, adding the virtual edge across `2`-cuts as a minor) to `3`-connected
   Wagner-planar graphs, where `IsWagnerPlanar.exists_planarMap_of_isVertexConnected_three` and
   `exists_nearTriangulation` supply a near-triangulation.
-/

@[expose] public section

namespace SimpleGraph

open Equiv Equiv.Perm

/-! ### 1. Thomassen's Near-Triangulation List-Coloring Theorem -/

section ThomassenInduction

/-- **Thomassen's Induction on Near-Triangulations**: every `2`-connected near-triangulation with
a precolored outer edge `(d_out.fst, d_out.snd)`, lists of size `≥ 3` on remaining outer-face
vertices, and lists of size `≥ 5` on interior vertices admits a proper list coloring extending
the precoloring. -/
private lemma thomassen_listColoring.{u} :
    ∀ (n : ℕ) (V : Type u) [Finite V] (G : SimpleGraph V),
      Nat.card V = n → G.IsVertexConnected 2 →
      ∀ (M : PlanarMap G) (d_out : G.Dart),
      (∀ d : G.Dart, ¬ M.SameFace d d_out → (M.facePerm ^ 3) d = d) →
      ∀ (L : V → Finset ℕ) (c₁ c₂ : ℕ),
      c₁ ≠ c₂ → c₁ ∈ L d_out.fst → c₂ ∈ L d_out.snd →
      (∀ v : V, onOuter M d_out v → v ≠ d_out.fst → v ≠ d_out.snd →
        3 ≤ (L v).card) →
      (∀ v : V, ¬ onOuter M d_out v → 5 ≤ (L v).card) →
      ∃ f : V → ℕ, f d_out.fst = c₁ ∧ f d_out.snd = c₂ ∧
        (∀ v : V, f v ∈ L v) ∧ (∀ ⦃a b : V⦄, G.Adj a b → f a ≠ f b) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ G hcard h2 M d_out htri L c₁ c₂ hc₁₂ hc₁ hc₂ hL_out hL_in
    classical
    let _ := Fintype.ofFinite V
    have hcard_ge3 : 3 ≤ n := by
      have h3 := ((isVertexConnected_two_iff_card G).mp h2).1
      rw [← Nat.card_eq_fintype_card, hcard] at h3; exact h3
    -- Base case: n = 3
    by_cases hn3 : n = 3
    · obtain ⟨m, hm3, _, _, hc_inj, _, _⟩ := M.exists_faceCycle_enum h2 d_out
      let v₁ := d_out.fst
      let v₂ := d_out.snd
      let v₃ := ((M.facePerm ^ 2) d_out).fst
      have hv₁_eq : ((M.facePerm ^ 0) d_out).fst = v₁ := rfl
      have hv₂_eq : ((M.facePerm ^ 1) d_out).fst = v₂ := by
        simpa [v₂] using M.facePerm_fst d_out
      have hv₁₂ : v₁ ≠ v₂ := d_out.adj.ne
      have hv₃₁ : v₃ ≠ v₁ := fun h ↦ by
        have hEq : (⟨2, by omega⟩ : Fin m) = ⟨0, by omega⟩ :=
          hc_inj (by simpa [v₃, hv₁_eq] using h)
        have : (2 : ℕ) = 0 := congrArg Fin.val hEq
        omega
      have hv₃₂ : v₃ ≠ v₂ := fun h ↦ by
        have hEq : (⟨2, by omega⟩ : Fin m) = ⟨1, by omega⟩ :=
          hc_inj (by dsimp only; rw [hv₂_eq]; exact h)
        have : (2 : ℕ) = 1 := congrArg Fin.val hEq
        omega
      have hv₃_out : onOuter M d_out v₃ :=
        (onOuter_iff M d_out v₃).mpr ⟨(M.facePerm ^ 2) d_out, ⟨2, rfl⟩, rfl⟩
      have hL₃ : 3 ≤ (L v₃).card := hL_out v₃ hv₃_out hv₃₁ hv₃₂
      have hpos₃ : 0 < (((L v₃).erase c₁).erase c₂).card := by
        have h1 : (L v₃).card - 1 ≤ ((L v₃).erase c₁).card := Finset.pred_card_le_card_erase
        have h2' : ((L v₃).erase c₁).card - 1 ≤ (((L v₃).erase c₁).erase c₂).card :=
          Finset.pred_card_le_card_erase
        omega
      obtain ⟨c₃, hc₃⟩ := Finset.card_pos.mp hpos₃
      simp only [Finset.mem_erase] at hc₃
      have hall : ∀ w : V, w = v₁ ∨ w = v₂ ∨ w = v₃ := by
        intro w
        by_contra hnone
        push Not at hnone
        have hcard4 : 4 ≤ Fintype.card V := by
          have hsub : ({v₁, v₂, v₃, w} : Finset V) ⊆ Finset.univ := Finset.subset_univ _
          have hc4 : ({v₁, v₂, v₃, w} : Finset V).card = 4 := by
            rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
              Finset.card_insert_of_notMem, Finset.card_singleton]
            · simp [Ne.symm hnone.2.2]
            · simp [hv₃₂.symm, Ne.symm hnone.2.1]
            · simp [hv₁₂, hv₃₁.symm, Ne.symm hnone.1]
          exact hc4 ▸ (Finset.card_le_card hsub).trans (by rw [Finset.card_univ])
        rw [← Nat.card_eq_fintype_card, hcard] at hcard4; omega
      let f : V → ℕ := fun w ↦ if w = v₁ then c₁ else if w = v₂ then c₂ else c₃
      refine ⟨f, by simp [f, v₁], by simp [f, v₁, v₂, hv₁₂.symm], ?_, ?_⟩
      · intro w
        rcases hall w with rfl | rfl | rfl
        · simpa [f] using hc₁
        · simpa [f, hv₁₂.symm] using hc₂
        · simp [f, hv₃₁, hv₃₂, hc₃.2.2]
      · intro a b hab
        rcases hall a with rfl | rfl | rfl <;> rcases hall b with rfl | rfl | rfl
        · exact (hab.ne rfl).elim
        · simp [f, hv₁₂.symm, hc₁₂]
        · simp [f, hv₃₁, hv₃₂, Ne.symm hc₃.2.1]
        · simp [f, hv₁₂.symm, Ne.symm hc₁₂]
        · exact (hab.ne rfl).elim
        · simp [f, hv₁₂.symm, hv₃₁, hv₃₂, Ne.symm hc₃.1]
        · simp [f, hv₃₁, hv₃₂, hc₃.2.1]
        · simp [f, hv₁₂.symm, hv₃₁, hv₃₂, hc₃.1]
        · exact (hab.ne rfl).elim
    -- Inductive case: 4 ≤ n
    have hcard4 : 4 ≤ n := by omega
    by_cases hnochord : ∀ a b : G.Dart, M.SameFace d_out a → M.SameFace d_out b →
        ∀ e : G.Dart, e.fst = a.fst → e.snd = b.fst →
          M.SameFace d_out e ∨ M.SameFace d_out e.symm
    · -- Case 2: No outer chord -> delete v₂ := (M.facePerm⁻¹ d_out).fst
      let d_prev := M.facePerm⁻¹ d_out
      let v₂ := d_prev.fst
      have hfp_prev : M.facePerm d_prev = d_out := Equiv.apply_symm_apply M.facePerm d_out
      have hsf_prev : M.SameFace d_out d_prev :=
        M.sameFace_symm ⟨1, by rw [zpow_one]; exact hfp_prev⟩
      have hv₂_out : onOuter M d_out v₂ :=
        (onOuter_iff M d_out v₂).mpr ⟨d_prev, hsf_prev, rfl⟩
      have hv₂_ne1 : v₂ ≠ d_out.fst := by
        have h : d_prev.fst ≠ d_prev.snd := d_prev.adj.ne
        rwa [← M.facePerm_fst d_prev, hfp_prev] at h
      have hv₂_ne2 : v₂ ≠ d_out.snd := by
        obtain ⟨m, hm3, hper, _, hc_inj, _, _⟩ := M.exists_faceCycle_enum h2 d_out
        have hd_eq : (M.facePerm ^ (m - 1)) d_out = d_prev := by
          apply M.facePerm.injective
          rw [hfp_prev, ← Perm.mul_apply, ← pow_succ', show m - 1 + 1 = m by omega]
          exact hper
        intro heq
        have hEq : (⟨m - 1, by omega⟩ : Fin m) = ⟨1, by omega⟩ := hc_inj (by
          change ((M.facePerm ^ (m - 1)) d_out).fst = ((M.facePerm ^ 1) d_out).fst
          rw [hd_eq, pow_one, M.facePerm_fst]; exact heq)
        have : m - 1 = 1 := congrArg Fin.val hEq
        omega
      let d_prev2 := M.facePerm⁻¹ d_prev
      let v₃ := d_prev2.fst
      have hfp_prev2 : M.facePerm d_prev2 = d_prev := Equiv.apply_symm_apply M.facePerm d_prev
      have hv₃_ne_v₂ : v₃ ≠ v₂ := by
        have h : d_prev2.fst ≠ d_prev2.snd := d_prev2.adj.ne
        rwa [← M.facePerm_fst d_prev2, hfp_prev2] at h
      have h2' : (G.induce ({v₂}ᶜ : Set V)).IsVertexConnected 2 :=
        deleteVertex_outer_isVertexConnected_two h2 (hcard.symm ▸ hcard4) M d_out htri hnochord
      let M' := M.deleteVertex h2 v₂
      let hdisj := M.facePerm_disjoint_of_fst_eq h2 (e := d_prev) rfl
      let d_out' := dartLiftCompl v₂ (M.facePerm d_prev) hdisj.1 hdisj.2
      obtain ⟨hd'_fst, hd'_snd, houter', htri'⟩ := deleteVertex_outer_char h2 M d_out htri
      -- Choose two distinct colors a, b ∈ (L v₂).erase c₁
      have hL₂ : 3 ≤ (L v₂).card := hL_out v₂ hv₂_out hv₂_ne1 hv₂_ne2
      have hcard_er1 : 2 ≤ ((L v₂).erase c₁).card := by
        have := Finset.pred_card_le_card_erase (s := L v₂) (a := c₁); omega
      obtain ⟨a, ha_er⟩ := Finset.card_pos.mp (by omega : 0 < ((L v₂).erase c₁).card)
      have hcard_er2 : 1 ≤ (((L v₂).erase c₁).erase a).card := by
        rw [Finset.card_erase_of_mem ha_er]; omega
      obtain ⟨b, hb_er⟩ :=
        Finset.card_pos.mp (by omega : 0 < (((L v₂).erase c₁).erase a).card)
      simp only [Finset.mem_erase] at ha_er hb_er
      -- Modified lists on G - v₂
      let L' : ({v₂}ᶜ : Set V) → Finset ℕ := fun u ↦
        if G.Adj v₂ u.val ∧ ¬ onOuter M d_out u.val then ((L u.val).erase a).erase b else L u.val
      have hL'_outer_eq : ∀ u : ({v₂}ᶜ : Set V), onOuter M d_out u.val → L' u = L u.val := by
        intro u hu; simp [L', hu]
      have hc₁' : c₁ ∈ L' d_out'.fst := by
        rw [hL'_outer_eq d_out'.fst (hd'_fst.symm ▸ onOuter_fst M d_out), hd'_fst]; exact hc₁
      have hc₂' : c₂ ∈ L' d_out'.snd := by
        rw [hL'_outer_eq d_out'.snd (hd'_snd.symm ▸ onOuter_snd M d_out), hd'_snd]; exact hc₂
      have hL'_out : ∀ u : ({v₂}ᶜ : Set V),
          onOuter M' d_out' u → u ≠ d_out'.fst → u ≠ d_out'.snd → 3 ≤ (L' u).card := by
        intro u hu hne1 hne2
        by_cases hout : onOuter M d_out u.val
        · rw [hL'_outer_eq u hout]
          exact hL_out u.val hout (fun h ↦ hne1 (Subtype.ext (h.trans hd'_fst.symm)))
            (fun h ↦ hne2 (Subtype.ext (h.trans hd'_snd.symm)))
        · have hadj : G.Adj v₂ u.val := ((houter' u).mp hu).resolve_left hout
          have h5 : 5 ≤ (L u.val).card := hL_in u.val hout
          simp only [L', hadj, hout, not_false_eq_true, and_self, ↓reduceIte]
          have h1 := Finset.pred_card_le_card_erase (s := L u.val) (a := a)
          have h2_ := Finset.pred_card_le_card_erase (s := (L u.val).erase a) (a := b)
          omega
      have hL'_in : ∀ u : ({v₂}ᶜ : Set V), ¬ onOuter M' d_out' u → 5 ≤ (L' u).card := by
        intro u hnot
        have hboth := (houter' u).not.mp hnot
        push Not at hboth
        have hnadj : ¬ G.Adj v₂ u.val := hboth.2
        simp only [L', hnadj, false_and, ↓reduceIte]
        exact hL_in u.val hboth.1
      have hcard' : Nat.card ({v₂}ᶜ : Set V) < n := by
        rw [← hcard, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
          Fintype.card_of_subtype (Finset.univ.erase v₂) (by simp),
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
        have : 1 ≤ Fintype.card V := by
          rw [← Nat.card_eq_fintype_card, hcard]; omega
        omega
      obtain ⟨f', hf'1, hf'2, hf'_mem, hf'_adj⟩ :=
        ih (Nat.card ({v₂}ᶜ : Set V)) hcard' ({v₂}ᶜ : Set V) (G.induce ({v₂}ᶜ : Set V))
          rfl h2' M' d_out' htri' L' c₁ c₂ hc₁₂ hc₁' hc₂' hL'_out hL'_in
      -- Extend f' to v₂
      let c_v₂ : ℕ := if f' ⟨v₃, hv₃_ne_v₂⟩ = a then b else a
      let f : V → ℕ := fun w ↦ if hw : w = v₂ then c_v₂ else f' ⟨w, hw⟩
      refine ⟨f, ?_, ?_, ?_, ?_⟩
      · simp only [f, hv₂_ne1.symm, ↓reduceDIte]
        rw [← hf'1]; congr 1; exact Subtype.ext hd'_fst.symm
      · simp only [f, hv₂_ne2.symm, ↓reduceDIte]
        rw [← hf'2]; congr 1; exact Subtype.ext hd'_snd.symm
      · intro w
        by_cases hw : w = v₂
        · subst hw
          simp only [f, ↓reduceDIte, c_v₂]
          split_ifs
          · exact hb_er.2.2
          · exact ha_er.2
        · simp only [f, hw, ↓reduceDIte]
          have hm := hf'_mem ⟨w, hw⟩
          dsimp only [L'] at hm
          split_ifs at hm with hc
          · exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm)
          · exact hm
      · -- Check properness of f on all edges of G
        have hcheck_v₂ : ∀ w : V, (hadj : G.Adj v₂ w) →
            c_v₂ ≠ f' ⟨w, hadj.ne'⟩ := by
          intro w hadj
          have hwne : w ≠ v₂ := hadj.ne'
          by_cases hout : onOuter M d_out w
          · obtain ⟨bw, hbw_sf, hbw_fst⟩ := (onOuter_iff M d_out w).mp hout
            let e : G.Dart := ⟨(v₂, w), hadj⟩
            rcases hnochord d_prev bw hsf_prev hbw_sf e rfl hbw_fst.symm with hs1 | hs2
            · have heq : e = d_prev :=
                M.eq_of_sameFace_of_fst_eq h2 (hs1.symm.trans hsf_prev) rfl
              have hw1 : w = d_out.fst := by
                calc w = e.snd := rfl
                  _ = d_prev.snd := congrArg (fun d : G.Dart ↦ d.snd) heq
                  _ = d_out.fst := by rw [← M.facePerm_fst d_prev, hfp_prev]
              have hval : f' ⟨w, hwne⟩ = c₁ := by
                have hsub : (⟨w, hwne⟩ : ({v₂}ᶜ : Set V)) = d_out'.fst :=
                  Subtype.ext (hw1.trans hd'_fst.symm)
                rw [hsub, hf'1]
              rw [hval]
              dsimp only [c_v₂]; split_ifs
              · exact hb_er.2.1
              · exact ha_er.1
            · have hfp_sf : M.SameFace d_out (M.facePerm e.symm) := hs2.trans ⟨1, by simp⟩
              have hfp_fst : (M.facePerm e.symm).fst = d_prev.fst := by
                rw [M.facePerm_fst]; rfl
              have hfp_eq : M.facePerm e.symm = d_prev :=
                M.eq_of_sameFace_of_fst_eq h2 (hfp_sf.symm.trans hsf_prev) hfp_fst
              have he_symm : e.symm = d_prev2 :=
                M.facePerm.injective (hfp_eq.trans hfp_prev2.symm)
              have hw3 : w = v₃ := by
                calc w = e.symm.fst := rfl
                  _ = d_prev2.fst := congrArg (fun d : G.Dart ↦ d.fst) he_symm
              have hsub : (⟨w, hwne⟩ : ({v₂}ᶜ : Set V)) = ⟨v₃, hv₃_ne_v₂⟩ :=
                Subtype.ext hw3
              rw [hsub]
              dsimp only [c_v₂]; split_ifs with hfa
              · rw [hfa]; exact hb_er.1
              · exact Ne.symm hfa
          · have hmem := hf'_mem ⟨w, hwne⟩
            simp only [L', hadj, hout, not_false_eq_true, and_self, ↓reduceIte,
              Finset.mem_erase] at hmem
            dsimp only [c_v₂]; split_ifs
            · exact Ne.symm hmem.1
            · exact Ne.symm hmem.2.1
        intro x y hxy
        by_cases hx : x = v₂
        · subst hx
          have hy : y ≠ v₂ := hxy.ne'
          simp only [f, ↓reduceDIte, hy]
          exact hcheck_v₂ y hxy
        · by_cases hy : y = v₂
          · subst hy
            simp only [f, ↓reduceDIte, hx]
            exact (hcheck_v₂ x hxy.symm).symm
          · simp only [f, hx, hy, ↓reduceDIte]
            exact hf'_adj (show (G.induce ({v₂}ᶜ : Set V)).Adj ⟨x, hx⟩ ⟨y, hy⟩ from hxy)
    · -- Case 1: Outer face has a chord -> splitAlongChord and apply IH twice
      push Not at hnochord
      obtain ⟨b_u, b_w, hbu_sf, hbw_sf, e, he_fst, he_snd, hnot_e, hnot_es⟩ := hnochord
      have hbu_bw : M.SameFace b_u b_w := hbu_sf.symm.trans hbw_sf
      have hnot_bu_e : ¬ M.SameFace b_u e := fun h ↦ hnot_e (hbu_sf.trans h)
      have hnot_bu_es : ¬ M.SameFace b_u e.symm := fun h ↦ hnot_es (hbu_sf.trans h)
      obtain ⟨cs⟩ := M.splitAlongChord h2 hbu_bw he_fst.symm he_snd.symm hnot_bu_e hnot_bu_es
      let e₁ : (G.induce cs.V₁).Dart :=
        ⟨(⟨e.snd, cs.e_snd_mem₁⟩, ⟨e.fst, cs.e_fst_mem₁⟩), e.adj.symm⟩
      let e₂ : (G.induce cs.V₂).Dart :=
        ⟨(⟨e.fst, cs.e_fst_mem₂⟩, ⟨e.snd, cs.e_snd_mem₂⟩), e.adj⟩
      have hcard₁ : Nat.card cs.V₁ < n := by
        rw [← hcard, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
        have hss : (Finset.univ.filter (· ∈ cs.V₁)) ⊂ Finset.univ := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨Finset.subset_univ _, fun h ↦ cs.bw_snd_mem.2 ?_⟩
          have hmem : b_w.snd ∈ Finset.univ.filter (· ∈ cs.V₁) := by
            rw [h]; exact Finset.mem_univ _
          simpa using hmem
        simpa [Fintype.card_subtype] using Finset.card_lt_card hss
      have hcard₂ : Nat.card cs.V₂ < n := by
        rw [← hcard, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
        have hss : (Finset.univ.filter (· ∈ cs.V₂)) ⊂ Finset.univ := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨Finset.subset_univ _, fun h ↦ cs.bu_snd_mem.2 ?_⟩
          have hmem : b_u.snd ∈ Finset.univ.filter (· ∈ cs.V₂) := by
            rw [h]; exact Finset.mem_univ _
          simpa using hmem
        simpa [Fintype.card_subtype] using Finset.card_lt_card hss
      have hout₁ : ∀ v : cs.V₁, onOuter cs.M₁ e₁ v ↔ onOuter M d_out v.val := fun v ↦
        (chordSplit_onOuter_iff₁ hbu_bw he_fst.symm he_snd.symm cs v).trans
          (onOuter_congr_sameFace hbu_sf.symm v.val)
      have hout₂ : ∀ v : cs.V₂, onOuter cs.M₂ e₂ v ↔ onOuter M d_out v.val := fun v ↦
        (chordSplit_onOuter_iff₂ hbu_bw he_fst.symm he_snd.symm cs v).trans
          (onOuter_congr_sameFace hbu_sf.symm v.val)
      have htri₁ : ∀ d : (G.induce cs.V₁).Dart,
          ¬ cs.M₁.SameFace d e₁ → (cs.M₁.facePerm ^ 3) d = d := by
        intro d hnot
        obtain ⟨hnotM, hpow⟩ := cs.inner₁_pow_eq d hnot
        apply dartIncl_injective G cs.V₁
        rw [hpow 3]
        exact htri (dartIncl G cs.V₁ d) (fun hs ↦ hnotM (hs.trans hbu_sf))
      have htri₂ : ∀ d : (G.induce cs.V₂).Dart,
          ¬ cs.M₂.SameFace d e₂ → (cs.M₂.facePerm ^ 3) d = d := by
        intro d hnot
        obtain ⟨hnotM, hpow⟩ := cs.inner₂_pow_eq d hnot
        apply dartIncl_injective G cs.V₂
        rw [hpow 3]
        exact htri (dartIncl G cs.V₂ d) (fun hs ↦ hnotM (hs.trans hbu_sf))
      -- Symmetric helper: color side A (containing d_out), then side B (on chord), and glue
      have hglue : ∀ {Va Vb : Set V}
          (Ma : PlanarMap (G.induce Va)) (Mb : PlanarMap (G.induce Vb))
          (ha_conn : (G.induce Va).IsVertexConnected 2)
          (hb_conn : (G.induce Vb).IsVertexConnected 2)
          (ha_card : Nat.card Va < n) (hb_card : Nat.card Vb < n)
          (hcov : Va ∪ Vb = Set.univ)
          (hadj_sub : ∀ ⦃x y : V⦄, G.Adj x y →
            (x ∈ Va ∧ y ∈ Va) ∨ (x ∈ Vb ∧ y ∈ Vb))
          (da_out : (G.induce Va).Dart) (ea : (G.induce Va).Dart) (eb : (G.induce Vb).Dart),
          dartIncl G Va da_out = d_out → Ma.SameFace da_out ea →
          (∀ v : Va, onOuter Ma ea v ↔ onOuter M d_out v.val) →
          (∀ v : Vb, onOuter Mb eb v ↔ onOuter M d_out v.val) →
          (∀ d : (G.induce Va).Dart, ¬ Ma.SameFace d ea → (Ma.facePerm ^ 3) d = d) →
          (∀ d : (G.induce Vb).Dart, ¬ Mb.SameFace d eb → (Mb.facePerm ^ 3) d = d) →
          (∀ x : V, x ∈ Va ∩ Vb ↔ x = eb.fst.val ∨ x = eb.snd.val) →
          eb.fst.val ∈ Va → eb.snd.val ∈ Va →
          ∃ f : V → ℕ, f d_out.fst = c₁ ∧ f d_out.snd = c₂ ∧
            (∀ v : V, f v ∈ L v) ∧ (∀ ⦃x y : V⦄, G.Adj x y → f x ≠ f y) := by
        intro Va Vb Ma Mb ha_conn hb_conn ha_card hb_card hcov hadj_sub
          da_out ea eb hda_eq hda_sf houta houtb htria htrib hinter heb1_a heb2_a
        have hda_fst : da_out.fst.val = d_out.fst := congrArg (fun d : G.Dart ↦ d.fst) hda_eq
        have hda_snd : da_out.snd.val = d_out.snd := congrArg (fun d : G.Dart ↦ d.snd) hda_eq
        have houta' : ∀ v : Va, onOuter Ma da_out v ↔ onOuter M d_out v.val := fun v ↦
          (onOuter_congr_sameFace hda_sf v).trans (houta v)
        obtain ⟨fa, hfa1, hfa2, hfa_mem, hfa_adj⟩ :=
          ih (Nat.card Va) ha_card Va (G.induce Va) rfl ha_conn Ma da_out
            (fun d hn ↦ htria d (fun hs ↦ hn (hs.trans hda_sf.symm)))
            (fun v ↦ L v.val) c₁ c₂ hc₁₂ (hda_fst.symm ▸ hc₁) (hda_snd.symm ▸ hc₂)
            (fun v hv h1 h2_ ↦ hL_out v.val ((houta' v).mp hv)
              (fun h ↦ h1 (Subtype.ext (h.trans hda_fst.symm)))
              (fun h ↦ h2_ (Subtype.ext (h.trans hda_snd.symm))))
            (fun v hv ↦ hL_in v.val (mt (houta' v).mpr hv))
        let u_a : Va := ⟨eb.fst.val, heb1_a⟩
        let w_a : Va := ⟨eb.snd.val, heb2_a⟩
        have hne_ab : fa u_a ≠ fa w_a :=
          hfa_adj (show (G.induce Va).Adj u_a w_a from eb.adj)
        obtain ⟨fb, hfb1, hfb2, hfb_mem, hfb_adj⟩ :=
          ih (Nat.card Vb) hb_card Vb (G.induce Vb) rfl hb_conn Mb eb htrib
            (fun v ↦ L v.val) (fa u_a) (fa w_a) hne_ab (hfa_mem u_a) (hfa_mem w_a)
            (fun v hv h1 h2_ ↦ by
              have hv_not_Va : v.val ∉ Va := fun hv_a ↦ by
                rcases (hinter v.val).mp ⟨hv_a, v.property⟩ with h | h
                · exact h1 (Subtype.ext h)
                · exact h2_ (Subtype.ext h)
              exact hL_out v.val ((houtb v).mp hv)
                (fun h ↦ hv_not_Va (h ▸ hda_fst ▸ da_out.fst.property))
                (fun h ↦ hv_not_Va (h ▸ hda_snd ▸ da_out.snd.property)))
            (fun v hv ↦ hL_in v.val (mt (houtb v).mpr hv))
        let f : V → ℕ := fun x ↦
          if hx : x ∈ Va then fa ⟨x, hx⟩
          else fb ⟨x, (Set.mem_union _ _ _ |>.mp (hcov ▸ Set.mem_univ x)).resolve_left hx⟩
        have hf_Va : ∀ x (hx : x ∈ Va), f x = fa ⟨x, hx⟩ := fun x hx ↦ by
          simp only [f, hx, ↓reduceDIte]
        have hf_Vb : ∀ x (hx : x ∈ Vb), f x = fb ⟨x, hx⟩ := fun x hx ↦ by
          by_cases hxa : x ∈ Va
          · rw [hf_Va x hxa]
            rcases (hinter x).mp ⟨hxa, hx⟩ with hx1 | hx2
            · have ha_eq : (⟨x, hxa⟩ : Va) = u_a := Subtype.ext hx1
              have hb_eq : (⟨x, hx⟩ : Vb) = eb.fst := Subtype.ext hx1
              rw [ha_eq, hb_eq, hfb1]
            · have ha_eq : (⟨x, hxa⟩ : Va) = w_a := Subtype.ext hx2
              have hb_eq : (⟨x, hx⟩ : Vb) = eb.snd := Subtype.ext hx2
              rw [ha_eq, hb_eq, hfb2]
          · simp only [f, hxa, ↓reduceDIte]
        refine ⟨f, ?_, ?_, ?_, ?_⟩
        · rw [hf_Va d_out.fst (hda_fst ▸ da_out.fst.property)]
          rw [← hfa1]; congr 1; exact Subtype.ext hda_fst.symm
        · rw [hf_Va d_out.snd (hda_snd ▸ da_out.snd.property)]
          rw [← hfa2]; congr 1; exact Subtype.ext hda_snd.symm
        · intro x
          by_cases hxa : x ∈ Va
          · rw [hf_Va x hxa]; exact hfa_mem ⟨x, hxa⟩
          · have hxb : x ∈ Vb :=
              (Set.mem_union _ _ _ |>.mp (hcov ▸ Set.mem_univ x)).resolve_left hxa
            rw [hf_Vb x hxb]; exact hfb_mem ⟨x, hxb⟩
        · intro x y hxy
          rcases hadj_sub hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩
          · rw [hf_Va x hx, hf_Va y hy]
            exact hfa_adj (show (G.induce Va).Adj ⟨x, hx⟩ ⟨y, hy⟩ from hxy)
          · rw [hf_Vb x hx, hf_Vb y hy]
            exact hfb_adj (show (G.induce Vb).Adj ⟨x, hx⟩ ⟨y, hy⟩ from hxy)
      rcases cs.outer_mem_or d_out hbu_sf with
          ⟨d₁, hd₁_eq, hd₁_sf⟩ | ⟨d₂, hd₂_eq, hd₂_sf⟩
      · exact hglue cs.M₁ cs.M₂ cs.conn₁ cs.conn₂ hcard₁ hcard₂
          cs.union_eq cs.adj_subset d₁ e₁ e₂ hd₁_eq hd₁_sf hout₁ hout₂ htri₁ htri₂
          (fun x ↦ by rw [cs.inter_eq]; simp [e₂]) cs.e_fst_mem₁ cs.e_snd_mem₁
      · exact hglue cs.M₂ cs.M₁ cs.conn₂ cs.conn₁ hcard₂ hcard₁
          (by rw [Set.union_comm, cs.union_eq])
          (fun x y h ↦ (cs.adj_subset h).symm)
          d₂ e₂ e₁ hd₂_eq hd₂_sf hout₂ hout₁ htri₂ htri₁
          (fun x ↦ by rw [Set.inter_comm, cs.inter_eq]; simp [e₁, or_comm])
          cs.e_snd_mem₂ cs.e_fst_mem₂

end ThomassenInduction

/-! ### 2. Reduction from General Wagner-Planar Graphs to `3`-Connected Minors -/

section GeneralWagnerPlanar

/-- Any finite graph on at most `5` vertices with a precolored edge `(u, v)` and lists of size
`≥ 5` admits an injective proper list coloring extending `(u ↦ cu, v ↦ cv)`. -/
private lemma exists_listColoring_precolored_of_card_le_five {V : Type*} [Finite V]
    {G : SimpleGraph V} (hcard : Nat.card V ≤ 5) (L : V → Finset ℕ)
    (hL : ∀ v : V, 5 ≤ (L v).card) {u v : V} (huv : G.Adj u v)
    {cu cv : ℕ} (hcuv : cu ≠ cv) (hcu : cu ∈ L u) (hcv : cv ∈ L v) :
    ∃ f : V → ℕ, f u = cu ∧ f v = cv ∧
      (∀ w : V, f w ∈ L w) ∧ (∀ ⦃a b : V⦄, G.Adj a b → f a ≠ f b) := by
  classical
  let _ := Fintype.ofFinite V
  have hfc : Fintype.card V ≤ 5 := by rwa [← Nat.card_eq_fintype_card]
  suffices h : ∀ (k : ℕ) (S : Finset V) (f : V → ℕ),
      (Finset.univ \ S).card = k → u ∈ S → v ∈ S →
      f u = cu → f v = cv →
      (∀ w ∈ S, f w ∈ L w) →
      (∀ a ∈ S, ∀ b ∈ S, a ≠ b → f a ≠ f b) →
      ∃ g : V → ℕ, g u = cu ∧ g v = cv ∧
        (∀ w : V, g w ∈ L w) ∧ (∀ a b : V, a ≠ b → g a ≠ g b) by
    let f₀ : V → ℕ := fun w ↦ if w = u then cu else cv
    obtain ⟨g, hgu, hgv, hgL, hginj⟩ :=
      h (Finset.univ \ ({u, v} : Finset V)).card {u, v} f₀ rfl
        (by simp) (by simp) (by simp [f₀]) (by simp [f₀, huv.ne'])
        (fun w hw ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl
          · simp [f₀, hcu]
          · simp [f₀, huv.ne', hcv])
        (fun a ha b hb hab ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
          · exact (hab rfl).elim
          · simp [f₀, huv.ne', hcuv]
          · simp [f₀, huv.ne', hcuv.symm]
          · exact (hab rfl).elim)
    exact ⟨g, hgu, hgv, hgL, fun _ _ hab ↦ hginj _ _ hab.ne⟩
  intro k
  induction k with
  | zero =>
    intro S f hk _ _ hfu hfv hfL hfinj
    have hSuniv : S = Finset.univ := by
      have hempty : Finset.univ \ S = ∅ := Finset.card_eq_zero.mp hk
      ext x; simp only [Finset.mem_univ, iff_true]
      by_contra hx
      have : x ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩
      rw [hempty] at this; exact Finset.notMem_empty x this
    exact ⟨f, hfu, hfv, fun w ↦ hfL w (hSuniv ▸ Finset.mem_univ w),
      fun a b hab ↦ hfinj a (hSuniv ▸ Finset.mem_univ a) b (hSuniv ▸ Finset.mem_univ b) hab⟩
  | succ k ih =>
    intro S f hk huS hvS hfu hfv hfL hfinj
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ \ S).card)
    rw [Finset.mem_sdiff] at hw
    have hwS : w ∉ S := hw.2
    have hSlt : S.card < Fintype.card V := by
      have hss : S ⊂ Finset.univ := Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.subset_univ S, fun h ↦ hwS (h ▸ Finset.mem_univ w)⟩
      simpa using Finset.card_lt_card hss
    have hpos : 0 < (L w \ S.image f).card := by
      have hle : (S.image f).card ≤ S.card := Finset.card_image_le
      have hsd : (L w).card - (S.image f).card ≤ (L w \ S.image f).card := by
        rw [Finset.card_sdiff]
        have hinter : (S.image f ∩ L w).card ≤ (S.image f).card :=
          Finset.card_le_card Finset.inter_subset_left
        omega
      have h5 := hL w
      omega
    obtain ⟨cw, hcw⟩ := Finset.card_pos.mp hpos
    rw [Finset.mem_sdiff] at hcw
    let S' := insert w S
    let f' : V → ℕ := fun x ↦ if x = w then cw else f x
    have hk' : (Finset.univ \ S').card = k := by
      have hEq : Finset.univ \ S' = (Finset.univ \ S).erase w := by
        ext x; simp [S']
      rw [hEq, Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hwS⟩), hk]
      omega
    refine ih S' f' hk' (Finset.mem_insert_of_mem huS) (Finset.mem_insert_of_mem hvS)
      (by simp [f', show u ≠ w from fun h ↦ hwS (h ▸ huS), hfu])
      (by simp [f', show v ≠ w from fun h ↦ hwS (h ▸ hvS), hfv])
      (fun x hx ↦ by
        rcases Finset.mem_insert.mp hx with rfl | hxS
        · simp [f', hcw.1]
        · simp [f', show x ≠ w from fun h ↦ hwS (h ▸ hxS), hfL x hxS])
      (fun a ha b hb hab ↦ by
        rcases Finset.mem_insert.mp ha with rfl | haS <;>
          rcases Finset.mem_insert.mp hb with rfl | hbS
        · exact (hab rfl).elim
        · simp only [f', ↓reduceIte, show b ≠ a from hab.symm]
          exact fun h ↦ hcw.2 (Finset.mem_image.mpr ⟨b, hbS, h.symm⟩)
        · simp only [f', ↓reduceIte, show a ≠ b from hab]
          exact fun h ↦ hcw.2 (Finset.mem_image.mpr ⟨a, haS, h⟩)
        · simp only [f', show a ≠ w from fun h ↦ hwS (h ▸ haS),
            show b ≠ w from fun h ↦ hwS (h ▸ hbS), ↓reduceIte]
          exact hfinj a haS b hbS hab)

/-- Adding the virtual edge `s(a, b)` to an induced subgraph `G.induce V₁` produces a minor of `G`
whenever there is a nonempty connected set `C` disjoint from `V₁` with neighbors of both `a` and
`b`. -/
private lemma isMinor_addEdge_of_two_cut {V : Type*} {G : SimpleGraph V}
    {V₁ C : Set V} {a b : V} (ha : a ∈ V₁) (hb : b ∈ V₁)
    (hC_conn : (G.induce C).Connected) (hC_disj : Disjoint C V₁)
    (hCa : ∃ x ∈ C, G.Adj x a) (hCb : ∃ y ∈ C, G.Adj y b) :
    IsMinor (addEdgeGraph (G.induce V₁) ⟨a, ha⟩ ⟨b, hb⟩) G := by
  classical
  let B : V₁ → Set V := fun w ↦ if w = ⟨a, ha⟩ then insert a C else {w.val}
  have hmem_self : ∀ w : V₁, w.val ∈ B w := fun w ↦ by
    dsimp only [B]; split_ifs with h
    · rw [h]; exact Set.mem_insert a C
    · exact rfl
  refine ⟨B, ?_, ?_, ?_, ?_⟩
  · exact fun w ↦ ⟨w.val, hmem_self w⟩
  · intro w
    by_cases hw : w = ⟨a, ha⟩
    · have hBw : B w = insert a C := by simp [B, hw]
      rw [hBw]
      obtain ⟨x₀, hx₀C, hx₀a⟩ := hCa
      rw [connected_iff]
      refine ⟨fun u v ↦ ?_, ⟨⟨a, Set.mem_insert a C⟩⟩⟩
      have hto_a : ∀ z : (insert a C : Set V),
          (G.induce (insert a C)).Reachable z ⟨a, Set.mem_insert a C⟩ := by
        intro z
        rcases z.property with hz | hzC
        · have heq : z = ⟨a, Set.mem_insert a C⟩ := Subtype.ext hz
          rw [heq]
        · obtain ⟨p⟩ := hC_conn.preconnected ⟨z.val, hzC⟩ ⟨x₀, hx₀C⟩
          have hmap : ∀ {r s : C}, (G.induce C).Walk r s →
              (G.induce (insert a C)).Reachable
                ⟨r.val, Set.mem_insert_of_mem a r.property⟩ ⟨s.val, Set.mem_insert_of_mem a
                    s.property⟩ := by
            intro r s q
            induction q with
            | nil => exact .refl _
            | @cons r₁ r₂ _ h12 _ ih =>
              have hadj : (G.induce (insert a C)).Adj
                  ⟨r₁.val, Set.mem_insert_of_mem a r₁.property⟩
                  ⟨r₂.val, Set.mem_insert_of_mem a r₂.property⟩ := h12
              exact hadj.reachable.trans ih
          have hstep : (G.induce (insert a C)).Adj
              ⟨x₀, Set.mem_insert_of_mem a hx₀C⟩ ⟨a, Set.mem_insert a C⟩ := hx₀a
          exact (hmap p).trans hstep.reachable
      exact (hto_a u).trans (hto_a v).symm
    · have hBw : B w = {w.val} := by simp [B, hw]
      rw [hBw, connected_iff]
      refine ⟨fun u v ↦ ?_, ⟨⟨w.val, rfl⟩⟩⟩
      have heq : u = v := Subtype.ext (u.property.trans v.property.symm)
      rw [heq]
  · intro u v huv
    rw [Set.disjoint_left]
    intro x hxu hxv
    dsimp only [B] at hxu hxv
    split_ifs at hxu hxv with hu hv
    · exact huv (hu.trans hv.symm)
    · rw [Set.mem_singleton_iff] at hxv
      rcases hxu with rfl | hxC
      · exact hv (Subtype.ext hxv.symm)
      · exact Set.disjoint_left.mp hC_disj hxC (hxv ▸ v.property)
    · rw [Set.mem_singleton_iff] at hxu
      rcases hxv with rfl | hxC
      · exact hu (Subtype.ext hxu.symm)
      · exact Set.disjoint_left.mp hC_disj hxC (hxu ▸ u.property)
    · rw [Set.mem_singleton_iff] at hxu hxv
      exact huv (Subtype.ext (hxu.symm.trans hxv))
  · intro u v hadj
    rw [addEdgeGraph_adj] at hadj
    rcases hadj with hG | ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact ⟨u.val, hmem_self u, v.val, hmem_self v, hG⟩
    · obtain ⟨y₀, hy₀C, hy₀b⟩ := hCb
      refine ⟨y₀, ?_, b, hmem_self ⟨b, hb⟩, hy₀b⟩
      simp only [B, ↓reduceIte]; exact Set.mem_insert_of_mem a hy₀C
    · obtain ⟨y₀, hy₀C, hy₀b⟩ := hCb
      refine ⟨b, hmem_self ⟨b, hb⟩, y₀, ?_, hy₀b.symm⟩
      simp only [B, ↓reduceIte]; exact Set.mem_insert_of_mem a hy₀C

/-- In a `2`-vertex-connected graph, any connected component `C` of `G - {a, b}` (`a ≠ b`) has a
neighbor of `a` and a neighbor of `b`. -/
private lemma exists_adj_of_two_cut_component {V : Type*} [Finite V] {G : SimpleGraph V}
    (h2 : G.IsVertexConnected 2) {a b : V} (hab : a ≠ b)
    (x₀ : ({a, b}ᶜ : Set V)) :
    let C : Set V :=
      {x : V | ∃ hx : x ∈ ({a, b}ᶜ : Set V),
        (G.induce ({a, b}ᶜ : Set V)).Reachable x₀ ⟨x, hx⟩}
    (∃ x ∈ C, G.Adj x a) ∧ (∃ y ∈ C, G.Adj y b) := by
  let _ := Fintype.ofFinite V
  intro C
  have hone : ∀ {p q : V} (hpq : p ≠ q),
      (∀ w : V, w ∈ ({a, b}ᶜ : Set V) ↔ w ≠ p ∧ w ≠ q) →
      ∃ x ∈ C, G.Adj x p := by
    intro p q hpq hmem
    have hconn := ((isVertexConnected_two_iff_card G).mp h2).2 q
    have hx₀_q : x₀.val ∈ ({q}ᶜ : Set V) := ((hmem x₀.val).mp x₀.property).2
    have hp_q : p ∈ ({q}ᶜ : Set V) := hpq
    obtain ⟨wlk⟩ := hconn.preconnected ⟨x₀.val, hx₀_q⟩ ⟨p, hp_q⟩
    have hwalk : ∀ {r s : ({q}ᶜ : Set V)}, (G.induce ({q}ᶜ : Set V)).Walk r s →
        r.val ∈ C → s.val = p → ∃ x ∈ C, G.Adj x p := by
      intro r s wr hr hs
      induction wr with
      | nil =>
        obtain ⟨hr_mem, _⟩ := hr
        exact (((hmem _).mp hr_mem).1 hs).elim
      | @cons r₁ r₂ _ h12 wr' ih =>
        by_cases hr₂p : r₂.val = p
        · exact ⟨r₁.val, hr, hr₂p ▸ h12⟩
        · have hr₂_ab : r₂.val ∈ ({a, b}ᶜ : Set V) := (hmem r₂.val).mpr ⟨hr₂p, r₂.property⟩
          obtain ⟨hr₁_ab, hr₁_r⟩ := hr
          have hstep : (G.induce ({a, b}ᶜ : Set V)).Adj
              ⟨r₁.val, hr₁_ab⟩ ⟨r₂.val, hr₂_ab⟩ := h12
          exact ih ⟨hr₂_ab, hr₁_r.trans hstep.reachable⟩ hs
    exact hwalk wlk ⟨x₀.property, .refl _⟩ rfl
  refine ⟨hone hab (fun w ↦ by simp [not_or]),
    hone hab.symm (fun w ↦ by simp [not_or, and_comm])⟩

/-- Every finite Wagner-planar simple graph with a precolored edge `(u, v)` and lists of size
`≥ 5` admits a proper list coloring extending `(u ↦ cu, v ↦ cv)`. -/
private lemma exists_listColoring_precolored_edge.{u} :
    ∀ (n : ℕ) (V : Type u) [Finite V] (G : SimpleGraph V),
      Nat.card V = n → G.IsWagnerPlanar →
      ∀ (L : V → Finset ℕ), (∀ v : V, 5 ≤ (L v).card) →
      ∀ (x y : V), G.Adj x y →
      ∀ (cx cy : ℕ), cx ≠ cy → cx ∈ L x → cy ∈ L y →
      ∃ f : V → ℕ, f x = cx ∧ f y = cy ∧
        (∀ w : V, f w ∈ L w) ∧ (∀ ⦃a b : V⦄, G.Adj a b → f a ≠ f b) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ G hcard hW L hL x y hxy cx cy hcxy hcx hcy
    classical
    let _ := Fintype.ofFinite V
    -- Unprecolored coloring for strictly smaller Wagner-planar graphs
    have ih0 : ∀ (W : Type u) [Finite W] (H : SimpleGraph W),
        Nat.card W < n → H.IsWagnerPlanar →
        ∀ (LH : W → Finset ℕ), (∀ w : W, 5 ≤ (LH w).card) →
        ∃ f : W → ℕ, (∀ w : W, f w ∈ LH w) ∧
          (∀ ⦃a b : W⦄, H.Adj a b → f a ≠ f b) := by
      intro W _ H hlt hWH LH hLH
      by_cases hedge : ∃ u' v' : W, H.Adj u' v'
      · obtain ⟨u', v', huv'⟩ := hedge
        obtain ⟨cu', hcu'⟩ := Finset.card_pos.mp (by have := hLH u'; omega : 0 < (LH u').card)
        have hposv : 0 < ((LH v').erase cu').card := by
          have := Finset.pred_card_le_card_erase (s := LH v') (a := cu')
          have := hLH v'; omega
        obtain ⟨cv', hcv'⟩ := Finset.card_pos.mp hposv
        rw [Finset.mem_erase] at hcv'
        obtain ⟨f, _, _, hfL, hfadj⟩ :=
          ih (Nat.card W) hlt W H rfl hWH LH hLH u' v' huv' cu' cv' hcv'.1.symm hcu' hcv'.2
        exact ⟨f, hfL, hfadj⟩
      · push Not at hedge
        have hpick : ∀ w : W, ∃ c : ℕ, c ∈ LH w := fun w ↦
          Finset.card_pos.mp (by have := hLH w; omega)
        choose f hf using hpick
        exact ⟨f, hf, fun a b hab ↦ (hedge a b hab).elim⟩
    -- Helper: strict cardinality bound for proper subsets
    have hcard_lt_of_notMem : ∀ (S : Set V) (z : V), z ∉ S → Nat.card S < n := by
      intro S z hz
      rw [← hcard, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      have hss : Finset.univ.filter (· ∈ S) ⊂ Finset.univ := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨Finset.subset_univ _, fun h ↦ hz ?_⟩
        have hm : z ∈ Finset.univ.filter (· ∈ S) := by rw [h]; exact Finset.mem_univ z
        simpa using hm
      simpa [Fintype.card_subtype] using Finset.card_lt_card hss
    -- Case 1: n ≤ 5
    by_cases hn5 : n ≤ 5
    · exact exists_listColoring_precolored_of_card_le_five
        (hcard.symm ▸ hn5) L hL hxy hcxy hcx hcy
    have hn6 : 6 ≤ n := by omega
    -- Case 2: G is disconnected
    by_cases hconn : G.Connected
    · -- Case 3: G is connected, not 2-connected
      by_cases h2 : G.IsVertexConnected 2
      · -- Case 4: G is 2-connected, not 3-connected
        by_cases h3 : G.IsVertexConnected 3
        · -- Case 5: G is 3-connected -> PlanarMap -> near-triangulation -> Thomassen!
          obtain ⟨M⟩ := hW.exists_planarMap_of_isVertexConnected_three h3
          let d_out : G.Dart := ⟨(x, y), hxy⟩
          obtain ⟨H, MH, d_outH, hGH, h2H, hfstH, hsndH, _, htriH⟩ :=
            exists_nearTriangulation (h3.anti (by norm_num)) M d_out
          obtain ⟨f, hf1, hf2, hfL, hfadj⟩ :=
            thomassen_listColoring (Nat.card V) V H rfl h2H MH d_outH htriH L cx cy hcxy
              (hfstH.symm ▸ hcx) (hsndH.symm ▸ hcy)
              (fun v _ _ _ ↦ by have := hL v; omega) (fun v _ ↦ hL v)
          exact ⟨f, show f d_out.fst = cx by rw [← hfstH]; exact hf1,
            show f d_out.snd = cy by rw [← hsndH]; exact hf2, hfL,
            fun a b hab ↦ hfadj (hGH hab)⟩
        · -- 2-cut {a, b}
          have hcard4 : 4 ≤ Fintype.card V := by
            rw [← Nat.card_eq_fintype_card, hcard]; omega
          rw [isVertexConnected_three_iff_pair] at h3
          push Not at h3
          obtain ⟨a, b, hdis⟩ := h3 hcard4
          have hab : a ≠ b := by
            rintro rfl
            have hc2 := ((isVertexConnected_two_iff_card G).mp h2).2 a
            have hset : ({a, a}ᶜ : Set V) = ({a}ᶜ : Set V) := by simp
            rw [hset] at hdis; exact hdis hc2
          have hex_w₀ : ∃ w₀ : ({a, b}ᶜ : Set V),
              (x ∈ ({a, b}ᶜ : Set V) → w₀.val = x) ∧
              (x ∉ ({a, b}ᶜ : Set V) → y ∈ ({a, b}ᶜ : Set V) → w₀.val = y) := by
            by_cases hx_ab : x ∈ ({a, b}ᶜ : Set V)
            · exact ⟨⟨x, hx_ab⟩, fun _ ↦ rfl, fun h _ ↦ (h hx_ab).elim⟩
            · by_cases hy_ab : y ∈ ({a, b}ᶜ : Set V)
              · exact ⟨⟨y, hy_ab⟩, fun h ↦ (hx_ab h).elim, fun _ _ ↦ rfl⟩
              · have hcard_ab : 0 < (Finset.univ \ ({a, b} : Finset V)).card := by
                  rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Finset.card_pair hab]
                  omega
                obtain ⟨w, hw⟩ := Finset.card_pos.mp hcard_ab
                rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hw
                exact ⟨⟨w, hw.2⟩, fun h ↦ (hx_ab h).elim, fun _ h ↦ (hy_ab h).elim⟩
          obtain ⟨w₀, hw₀_x, hw₀_y⟩ := hex_w₀
          let K : Set V :=
            {w : V | ∃ hw : w ∈ ({a, b}ᶜ : Set V),
              (G.induce ({a, b}ᶜ : Set V)).Reachable w₀ ⟨w, hw⟩}
          have hy₀_ex : ∃ y₀ : ({a, b}ᶜ : Set V), y₀.val ∉ K := by
            by_contra hall
            push Not at hall
            refine hdis (@Connected.mk _ _ (fun r s ↦ ?_) ⟨w₀⟩)
            obtain ⟨_, hr⟩ := hall r
            obtain ⟨_, hs⟩ := hall s
            exact hr.symm.trans hs
          obtain ⟨y₀, hy₀_notK⟩ := hy₀_ex
          let K' : Set V :=
            {w : V | ∃ hw : w ∈ ({a, b}ᶜ : Set V),
              (G.induce ({a, b}ᶜ : Set V)).Reachable y₀ ⟨w, hw⟩}
          let V₁ : Set V := K ∪ {a, b}
          let V₂ : Set V := Kᶜ
          have hK_disj_ab : ∀ w ∈ K, w ≠ a ∧ w ≠ b := fun w ⟨hw, _⟩ ↦ by
            simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hw
            exact hw
          have hK'_disj_V₁ : Disjoint K' V₁ := by
            rw [Set.disjoint_left]
            intro w ⟨hw_ab, hw_r⟩ hw₁
            rcases hw₁ with ⟨_, hw_r0⟩ | hw_pair
            · exact hy₀_notK ⟨y₀.property, hw_r0.trans hw_r.symm⟩
            · exact hw_ab hw_pair
          have hK_disj_V₂ : Disjoint K V₂ := disjoint_compl_right
          have hcomp_conn : ∀ (base : ({a, b}ᶜ : Set V)),
              (G.induce {w : V | ∃ hw : w ∈ ({a, b}ᶜ : Set V),
                (G.induce ({a, b}ᶜ : Set V)).Reachable base ⟨w, hw⟩}).Connected := by
            intro base
            let C : Set V := {w : V | ∃ hw : w ∈ ({a, b}ᶜ : Set V),
              (G.induce ({a, b}ᶜ : Set V)).Reachable base ⟨w, hw⟩}
            rw [connected_iff]
            refine ⟨fun r s ↦ ?_, ⟨⟨base.val, base.property, .refl _⟩⟩⟩
            have hwalk : ∀ {t₁ t₂ : ({a, b}ᶜ : Set V)},
                (G.induce ({a, b}ᶜ : Set V)).Walk t₁ t₂ →
                ∀ (h1 : t₁.val ∈ C) (h2' : t₂.val ∈ C),
                (G.induce C).Reachable ⟨t₁.val, h1⟩ ⟨t₂.val, h2'⟩ := by
              intro t₁ t₂ q h1 h2'
              induction q with
              | nil => exact .refl _
              | @cons r₁ r₂ _ h12 _ ih =>
                obtain ⟨hr₁_ab, hr₁_r⟩ := h1
                have hr₂C : r₂.val ∈ C :=
                  ⟨r₂.property, hr₁_r.trans (SimpleGraph.Adj.reachable h12)⟩
                have hstep : (G.induce C).Adj
                    ⟨r₁.val, hr₁_ab, hr₁_r⟩ ⟨r₂.val, hr₂C⟩ := h12
                exact hstep.reachable.trans (ih hr₂C h2')
            obtain ⟨_, ⟨pr⟩⟩ := r.property
            obtain ⟨_, ⟨ps⟩⟩ := s.property
            exact (hwalk pr ⟨base.property, .refl _⟩ r.property).symm.trans
              (hwalk ps ⟨base.property, .refl _⟩ s.property)
          have hK'_conn : (G.induce K').Connected := hcomp_conn y₀
          have hK_conn' : (G.induce K).Connected := hcomp_conn w₀
          have ha₁ : a ∈ V₁ := Or.inr (Or.inl rfl)
          have hb₁ : b ∈ V₁ := Or.inr (Or.inr rfl)
          have ha₂ : a ∈ V₂ := fun h ↦ (hK_disj_ab a h).1 rfl
          have hb₂ : b ∈ V₂ := fun h ↦ (hK_disj_ab b h).2 rfl
          obtain ⟨hK'_a, hK'_b⟩ := exists_adj_of_two_cut_component h2 hab y₀
          obtain ⟨hK_a, hK_b⟩ := exists_adj_of_two_cut_component h2 hab w₀
          let G₁ := addEdgeGraph (G.induce V₁) ⟨a, ha₁⟩ ⟨b, hb₁⟩
          let G₂ := addEdgeGraph (G.induce V₂) ⟨a, ha₂⟩ ⟨b, hb₂⟩
          have hW₁ : G₁.IsWagnerPlanar := hW.of_isMinor
            (isMinor_addEdge_of_two_cut ha₁ hb₁ hK'_conn hK'_disj_V₁ hK'_a hK'_b)
          have hW₂ : G₂.IsWagnerPlanar := hW.of_isMinor
            (isMinor_addEdge_of_two_cut ha₂ hb₂ hK_conn' hK_disj_V₂ hK_a hK_b)
          have hx₁ : x ∈ V₁ := by
            by_cases hx_ab : x ∈ ({a, b}ᶜ : Set V)
            · left
              have hwx : w₀ = ⟨x, hx_ab⟩ := Subtype.ext (hw₀_x hx_ab)
              exact ⟨hx_ab, hwx ▸ .refl _⟩
            · right
              simp only [Set.mem_compl_iff, not_not] at hx_ab
              exact hx_ab
          have hy₁ : y ∈ V₁ := by
            by_cases hy_ab : y ∈ ({a, b}ᶜ : Set V)
            · by_cases hx_ab : x ∈ ({a, b}ᶜ : Set V)
              · left
                have hstep : (G.induce ({a, b}ᶜ : Set V)).Adj ⟨x, hx_ab⟩ ⟨y, hy_ab⟩ := hxy
                refine ⟨hy_ab, ?_⟩
                have hwx : w₀ = ⟨x, hx_ab⟩ := Subtype.ext (hw₀_x hx_ab)
                rw [hwx]; exact hstep.reachable
              · left
                have hwy : w₀ = ⟨y, hy_ab⟩ := Subtype.ext (hw₀_y hx_ab hy_ab)
                exact ⟨hy_ab, hwy ▸ .refl _⟩
            · right
              simp only [Set.mem_compl_iff, not_not] at hy_ab
              exact hy_ab
          have hcard₁ : Nat.card V₁ < n := hcard_lt_of_notMem V₁ y₀.val (fun hy₁' ↦ by
            rcases hy₁' with hK | hpair
            · exact hy₀_notK hK
            · exact y₀.property hpair)
          have hcard₂ : Nat.card V₂ < n :=
            hcard_lt_of_notMem V₂ w₀.val (fun hw₂ ↦ hw₂ ⟨w₀.property, .refl _⟩)
          have hxy₁ : G₁.Adj ⟨x, hx₁⟩ ⟨y, hy₁⟩ := le_addEdgeGraph _ _ _ hxy
          obtain ⟨f₁, hf₁x, hf₁y, hf₁L, hf₁adj⟩ :=
            ih (Nat.card V₁) hcard₁ V₁ G₁ rfl hW₁ (fun w ↦ L w.val) (fun w ↦ hL w.val)
              ⟨x, hx₁⟩ ⟨y, hy₁⟩ hxy₁ cx cy hcxy hcx hcy
          have hab₁ : G₁.Adj ⟨a, ha₁⟩ ⟨b, hb₁⟩ :=
            addEdgeGraph_adj_of_ne _ (fun h ↦ hab (congrArg Subtype.val h))
          have hab₂ : G₂.Adj ⟨a, ha₂⟩ ⟨b, hb₂⟩ :=
            addEdgeGraph_adj_of_ne _ (fun h ↦ hab (congrArg Subtype.val h))
          obtain ⟨f₂, hf₂a, hf₂b, hf₂L, hf₂adj⟩ :=
            ih (Nat.card V₂) hcard₂ V₂ G₂ rfl hW₂ (fun w ↦ L w.val) (fun w ↦ hL w.val)
              ⟨a, ha₂⟩ ⟨b, hb₂⟩ hab₂ (f₁ ⟨a, ha₁⟩) (f₁ ⟨b, hb₁⟩)
              (hf₁adj hab₁) (hf₁L ⟨a, ha₁⟩) (hf₁L ⟨b, hb₁⟩)
          let f : V → ℕ := fun w ↦
            if hw : w ∈ V₁ then f₁ ⟨w, hw⟩ else f₂ ⟨w, fun h ↦ hw (Or.inl h)⟩
          have hf_V₁ : ∀ w (hw : w ∈ V₁), f w = f₁ ⟨w, hw⟩ := fun w hw ↦ by
            simp only [f, hw, ↓reduceDIte]
          have hf_V₂ : ∀ w (hw : w ∈ V₂), f w = f₂ ⟨w, hw⟩ := fun w hw ↦ by
            by_cases hw₁ : w ∈ V₁
            · rw [hf_V₁ w hw₁]
              rcases hw₁ with hK | hpair
              · exact (hw hK).elim
              · rcases hpair with rfl | rfl
                · exact hf₂a.symm
                · exact hf₂b.symm
            · simp only [f, hw₁, ↓reduceDIte]
          refine ⟨f, hf_V₁ x hx₁ ▸ hf₁x, hf_V₁ y hy₁ ▸ hf₁y, ?_, ?_⟩
          · intro w
            by_cases hw₁ : w ∈ V₁
            · rw [hf_V₁ w hw₁]; exact hf₁L ⟨w, hw₁⟩
            · have hw₂ : w ∈ V₂ := fun hK ↦ hw₁ (Or.inl hK)
              rw [hf_V₂ w hw₂]; exact hf₂L ⟨w, hw₂⟩
          · intro r s hrs
            by_cases hr₁ : r ∈ V₁
            · by_cases hs₁ : s ∈ V₁
              · rw [hf_V₁ r hr₁, hf_V₁ s hs₁]
                exact hf₁adj (le_addEdgeGraph _ _ _
                  (show (G.induce V₁).Adj ⟨r, hr₁⟩ ⟨s, hs₁⟩ from hrs))
              · rcases hr₁ with ⟨hr_ab, hr_r⟩ | hr_pair
                · have hs_ab : s ∈ ({a, b}ᶜ : Set V) := fun h ↦ hs₁ (Or.inr h)
                  have hstep : (G.induce ({a, b}ᶜ : Set V)).Adj
                      ⟨r, hr_ab⟩ ⟨s, hs_ab⟩ := hrs
                  exact (hs₁ (Or.inl ⟨hs_ab, hr_r.trans hstep.reachable⟩)).elim
                · have hr₂ : r ∈ V₂ := fun hK ↦ by
                    rcases hr_pair with rfl | rfl
                    · exact (hK_disj_ab r hK).1 rfl
                    · exact (hK_disj_ab r hK).2 rfl
                  have hs₂ : s ∈ V₂ := fun hK ↦ hs₁ (Or.inl hK)
                  rw [hf_V₂ r hr₂, hf_V₂ s hs₂]
                  exact hf₂adj (le_addEdgeGraph _ _ _
                    (show (G.induce V₂).Adj ⟨r, hr₂⟩ ⟨s, hs₂⟩ from hrs))
            · by_cases hs₁ : s ∈ V₁
              · rcases hs₁ with ⟨hs_ab, hs_r⟩ | hs_pair
                · have hr_ab : r ∈ ({a, b}ᶜ : Set V) := fun h ↦ hr₁ (Or.inr h)
                  have hstep : (G.induce ({a, b}ᶜ : Set V)).Adj
                      ⟨s, hs_ab⟩ ⟨r, hr_ab⟩ := hrs.symm
                  exact (hr₁ (Or.inl ⟨hr_ab, hs_r.trans hstep.reachable⟩)).elim
                · have hs₂ : s ∈ V₂ := fun hK ↦ by
                    rcases hs_pair with rfl | rfl
                    · exact (hK_disj_ab s hK).1 rfl
                    · exact (hK_disj_ab s hK).2 rfl
                  have hr₂ : r ∈ V₂ := fun hK ↦ hr₁ (Or.inl hK)
                  rw [hf_V₂ r hr₂, hf_V₂ s hs₂]
                  exact hf₂adj (le_addEdgeGraph _ _ _
                    (show (G.induce V₂).Adj ⟨r, hr₂⟩ ⟨s, hs₂⟩ from hrs))
              · have hr₂ : r ∈ V₂ := fun hK ↦ hr₁ (Or.inl hK)
                have hs₂ : s ∈ V₂ := fun hK ↦ hs₁ (Or.inl hK)
                rw [hf_V₂ r hr₂, hf_V₂ s hs₂]
                exact hf₂adj (le_addEdgeGraph _ _ _
                  (show (G.induce V₂).Adj ⟨r, hr₂⟩ ⟨s, hs₂⟩ from hrs))
      · -- Cut vertex z
        have hcard3 : 3 ≤ Fintype.card V := by
          rw [← Nat.card_eq_fintype_card, hcard]; omega
        rw [isVertexConnected_two_iff_card] at h2
        push Not at h2
        obtain ⟨z, hdis⟩ := h2 hcard3
        have hex_w₀ : ∃ w₀ : ({z}ᶜ : Set V),
            (x ≠ z → w₀.val = x) ∧ (x = z → w₀.val = y) := by
          by_cases hxz : x = z
          · exact ⟨⟨y, fun h ↦ hxy.ne (hxz.trans h.symm)⟩,
              fun hn ↦ (hn hxz).elim, fun _ ↦ rfl⟩
          · exact ⟨⟨x, hxz⟩, fun _ ↦ rfl, fun h ↦ (hxz h).elim⟩
        obtain ⟨w₀, hw₀_x, hw₀_y⟩ := hex_w₀
        let K : Set V :=
          {w : V | ∃ hw : w ∈ ({z}ᶜ : Set V),
            (G.induce ({z}ᶜ : Set V)).Reachable w₀ ⟨w, hw⟩}
        have hy₀_ex : ∃ y₀ : ({z}ᶜ : Set V), y₀.val ∉ K := by
          by_contra hall; push Not at hall
          refine hdis (@Connected.mk _ _ (fun r s ↦ ?_) ⟨w₀⟩)
          obtain ⟨_, hr⟩ := hall r; obtain ⟨_, hs⟩ := hall s
          exact hr.symm.trans hs
        obtain ⟨y₀, hy₀_notK⟩ := hy₀_ex
        let V₁ : Set V := K ∪ {z}
        let V₂ : Set V := Kᶜ
        have hz₁ : z ∈ V₁ := Or.inr rfl
        have hz₂ : z ∈ V₂ := fun ⟨hz, _⟩ ↦ hz rfl
        have hx₁ : x ∈ V₁ := by
          by_cases hxz : x = z
          · right; exact hxz
          · left
            have hwx : w₀ = ⟨x, hxz⟩ := Subtype.ext (hw₀_x hxz)
            exact ⟨hxz, hwx ▸ .refl _⟩
        have hy₁ : y ∈ V₁ := by
          by_cases hyz : y = z
          · right; exact hyz
          · by_cases hxz : x = z
            · left
              have hwy : w₀ = ⟨y, hyz⟩ := Subtype.ext (hw₀_y hxz)
              exact ⟨hyz, hwy ▸ .refl _⟩
            · left
              have hstep : (G.induce ({z}ᶜ : Set V)).Adj ⟨x, hxz⟩ ⟨y, hyz⟩ := hxy
              refine ⟨hyz, ?_⟩
              have hwx : w₀ = ⟨x, hxz⟩ := Subtype.ext (hw₀_x hxz)
              rw [hwx]; exact hstep.reachable
        have hcard₁ : Nat.card V₁ < n := hcard_lt_of_notMem V₁ y₀.val (fun hy₁' ↦ by
          rcases hy₁' with hK | hEq
          · exact hy₀_notK hK
          · exact y₀.property hEq)
        have hcard₂ : Nat.card V₂ < n :=
          hcard_lt_of_notMem V₂ w₀.val (fun hw₂ ↦ hw₂ ⟨w₀.property, .refl _⟩)
        have hW₁ : (G.induce V₁).IsWagnerPlanar :=
          hW.of_isMinor (IsMinor.of_injective_of_adj Subtype.val_injective (fun _ _ h ↦ h))
        have hW₂ : (G.induce V₂).IsWagnerPlanar :=
          hW.of_isMinor (IsMinor.of_injective_of_adj Subtype.val_injective (fun _ _ h ↦ h))
        obtain ⟨f₁, hf₁x, hf₁y, hf₁L, hf₁adj⟩ :=
          ih (Nat.card V₁) hcard₁ V₁ (G.induce V₁) rfl hW₁
            (fun w ↦ L w.val) (fun w ↦ hL w.val)
            ⟨x, hx₁⟩ ⟨y, hy₁⟩ hxy cx cy hcxy hcx hcy
        let cz := f₁ ⟨z, hz₁⟩
        have hf₂_ex : ∃ f₂ : V₂ → ℕ, f₂ ⟨z, hz₂⟩ = cz ∧
            (∀ w : V₂, f₂ w ∈ L w.val) ∧
            (∀ ⦃r s : V₂⦄, (G.induce V₂).Adj r s → f₂ r ≠ f₂ s) := by
          by_cases hznbr : ∃ u₂ : V₂, (G.induce V₂).Adj ⟨z, hz₂⟩ u₂
          · obtain ⟨u₂, hu₂⟩ := hznbr
            have hposu : 0 < ((L u₂.val).erase cz).card := by
              have := Finset.pred_card_le_card_erase (s := L u₂.val) (a := cz)
              have := hL u₂.val; omega
            obtain ⟨cu₂, hcu₂⟩ := Finset.card_pos.mp hposu
            rw [Finset.mem_erase] at hcu₂
            obtain ⟨f₂, hf₂z, _, hf₂L, hf₂adj⟩ :=
              ih (Nat.card V₂) hcard₂ V₂ (G.induce V₂) rfl hW₂
                (fun w ↦ L w.val) (fun w ↦ hL w.val)
                ⟨z, hz₂⟩ u₂ hu₂ cz cu₂ hcu₂.1.symm (hf₁L ⟨z, hz₁⟩) hcu₂.2
            exact ⟨f₂, hf₂z, hf₂L, hf₂adj⟩
          · push Not at hznbr
            obtain ⟨f₂', hf₂'L, hf₂'adj⟩ :=
              ih0 V₂ (G.induce V₂) hcard₂ hW₂ (fun w ↦ L w.val) (fun w ↦ hL w.val)
            refine ⟨fun w ↦ if w = ⟨z, hz₂⟩ then cz else f₂' w, by simp, ?_, ?_⟩
            · intro w; dsimp only; split_ifs with hw
              · rw [hw]; exact hf₁L ⟨z, hz₁⟩
              · exact hf₂'L w
            · intro r s hrs
              have hrz : r ≠ ⟨z, hz₂⟩ := fun h ↦ hznbr s (h ▸ hrs)
              have hsz : s ≠ ⟨z, hz₂⟩ := fun h ↦ hznbr r (h ▸ hrs.symm)
              simp only [hrz, hsz, ↓reduceIte]
              exact hf₂'adj hrs
        obtain ⟨f₂, hf₂z, hf₂L, hf₂adj⟩ := hf₂_ex
        let f : V → ℕ := fun w ↦
          if hw : w ∈ V₁ then f₁ ⟨w, hw⟩ else f₂ ⟨w, fun h ↦ hw (Or.inl h)⟩
        have hf_V₁ : ∀ w (hw : w ∈ V₁), f w = f₁ ⟨w, hw⟩ := fun w hw ↦ by
          simp only [f, hw, ↓reduceDIte]
        have hf_V₂ : ∀ w (hw : w ∈ V₂), f w = f₂ ⟨w, hw⟩ := fun w hw ↦ by
          by_cases hw₁ : w ∈ V₁
          · rw [hf_V₁ w hw₁]
            rcases hw₁ with hK | rfl
            · exact (hw hK).elim
            · exact hf₂z.symm
          · simp only [f, hw₁, ↓reduceDIte]
        refine ⟨f, hf_V₁ x hx₁ ▸ hf₁x, hf_V₁ y hy₁ ▸ hf₁y, ?_, ?_⟩
        · intro w
          by_cases hw₁ : w ∈ V₁
          · rw [hf_V₁ w hw₁]; exact hf₁L ⟨w, hw₁⟩
          · have hw₂ : w ∈ V₂ := fun hK ↦ hw₁ (Or.inl hK)
            rw [hf_V₂ w hw₂]; exact hf₂L ⟨w, hw₂⟩
        · intro r s hrs
          by_cases hr₁ : r ∈ V₁
          · by_cases hs₁ : s ∈ V₁
            · rw [hf_V₁ r hr₁, hf_V₁ s hs₁]
              exact hf₁adj (show (G.induce V₁).Adj ⟨r, hr₁⟩ ⟨s, hs₁⟩ from hrs)
            · rcases hr₁ with ⟨hr_z, hr_r⟩ | rfl
              · have hs_z : s ∈ ({z}ᶜ : Set V) := fun h ↦ hs₁ (Or.inr h)
                have hstep : (G.induce ({z}ᶜ : Set V)).Adj ⟨r, hr_z⟩ ⟨s, hs_z⟩ := hrs
                exact (hs₁ (Or.inl ⟨hs_z, hr_r.trans hstep.reachable⟩)).elim
              · have hs₂ : s ∈ V₂ := fun hK ↦ hs₁ (Or.inl hK)
                rw [hf_V₂ r hz₂, hf_V₂ s hs₂]
                exact hf₂adj (show (G.induce V₂).Adj ⟨r, hz₂⟩ ⟨s, hs₂⟩ from hrs)
          · by_cases hs₁ : s ∈ V₁
            · rcases hs₁ with ⟨hs_z, hs_r⟩ | rfl
              · have hr_z : r ∈ ({z}ᶜ : Set V) := fun h ↦ hr₁ (Or.inr h)
                have hstep : (G.induce ({z}ᶜ : Set V)).Adj ⟨s, hs_z⟩ ⟨r, hr_z⟩ := hrs.symm
                exact (hr₁ (Or.inl ⟨hr_z, hs_r.trans hstep.reachable⟩)).elim
              · have hr₂ : r ∈ V₂ := fun hK ↦ hr₁ (Or.inl hK)
                rw [hf_V₂ r hr₂, hf_V₂ s hz₂]
                exact hf₂adj (show (G.induce V₂).Adj ⟨r, hr₂⟩ ⟨s, hz₂⟩ from hrs)
            · have hr₂ : r ∈ V₂ := fun hK ↦ hr₁ (Or.inl hK)
              have hs₂ : s ∈ V₂ := fun hK ↦ hs₁ (Or.inl hK)
              rw [hf_V₂ r hr₂, hf_V₂ s hs₂]
              exact hf₂adj (show (G.induce V₂).Adj ⟨r, hr₂⟩ ⟨s, hs₂⟩ from hrs)
    · -- Disconnected G: split off component of x
      let V₁ : Set V := {w : V | G.Reachable x w}
      let V₂ : Set V := V₁ᶜ
      have hx₁ : x ∈ V₁ := .refl x
      have hy₁ : y ∈ V₁ := hxy.reachable
      have hz_ex : ∃ z : V, z ∉ V₁ := by
        by_contra hall; push Not at hall
        exact hconn (@Connected.mk _ _ (fun r s ↦ (hall r).symm.trans (hall s)) ⟨x⟩)
      obtain ⟨z, hz⟩ := hz_ex
      have hcard₁ : Nat.card V₁ < n := hcard_lt_of_notMem V₁ z hz
      have hcard₂ : Nat.card V₂ < n := hcard_lt_of_notMem V₂ x (fun h ↦ h hx₁)
      have hW₁ : (G.induce V₁).IsWagnerPlanar :=
        hW.of_isMinor (IsMinor.of_injective_of_adj Subtype.val_injective (fun _ _ h ↦ h))
      have hW₂ : (G.induce V₂).IsWagnerPlanar :=
        hW.of_isMinor (IsMinor.of_injective_of_adj Subtype.val_injective (fun _ _ h ↦ h))
      obtain ⟨f₁, hf₁x, hf₁y, hf₁L, hf₁adj⟩ :=
        ih (Nat.card V₁) hcard₁ V₁ (G.induce V₁) rfl hW₁
          (fun w ↦ L w.val) (fun w ↦ hL w.val)
          ⟨x, hx₁⟩ ⟨y, hy₁⟩ hxy cx cy hcxy hcx hcy
      obtain ⟨f₂, hf₂L, hf₂adj⟩ :=
        ih0 V₂ (G.induce V₂) hcard₂ hW₂ (fun w ↦ L w.val) (fun w ↦ hL w.val)
      let f : V → ℕ := fun w ↦ if hw : w ∈ V₁ then f₁ ⟨w, hw⟩ else f₂ ⟨w, hw⟩
      refine ⟨f, by simp [f, hx₁, hf₁x], by simp [f, hy₁, hf₁y], ?_, ?_⟩
      · intro w; by_cases hw : w ∈ V₁
        · simp [f, hw, hf₁L ⟨w, hw⟩]
        · simp [f, hw, hf₂L ⟨w, hw⟩]
      · intro r s hrs
        by_cases hr : r ∈ V₁
        · have hs : s ∈ V₁ := hr.trans hrs.reachable
          simp only [f, hr, hs, ↓reduceDIte]
          exact hf₁adj (show (G.induce V₁).Adj ⟨r, hr⟩ ⟨s, hs⟩ from hrs)
        · have hs : s ∉ V₁ := fun hs' ↦ hr (hs'.trans hrs.symm.reachable)
          simp only [f, hr, hs, ↓reduceDIte]
          exact hf₂adj (show (G.induce V₂).Adj ⟨r, hr⟩ ⟨s, hs⟩ from hrs)

/-- **Thomassen's Five-Choosability Theorem** (raw list-coloring form): every finite Wagner-planar
simple graph admits a proper `L`-list coloring for every list assignment `L` with
`5 ≤ (L v).card` for all `v`. -/
theorem exists_listColoring_five_of_isWagnerPlanar {V : Type*} [Finite V] {G : SimpleGraph V}
    (hW : G.IsWagnerPlanar) (L : V → Finset ℕ) (hL : ∀ v : V, 5 ≤ (L v).card) :
    ∃ f : V → ℕ, (∀ v : V, f v ∈ L v) ∧
      ∀ ⦃u v : V⦄, G.Adj u v → f u ≠ f v := by
  classical
  by_cases hedge : ∃ u v : V, G.Adj u v
  · obtain ⟨u, v, huv⟩ := hedge
    obtain ⟨cu, hcu⟩ := Finset.card_pos.mp (by have := hL u; omega : 0 < (L u).card)
    have hposv : 0 < ((L v).erase cu).card := by
      have := Finset.pred_card_le_card_erase (s := L v) (a := cu)
      have := hL v; omega
    obtain ⟨cv, hcv⟩ := Finset.card_pos.mp hposv
    rw [Finset.mem_erase] at hcv
    obtain ⟨f, _, _, hfL, hfadj⟩ :=
      exists_listColoring_precolored_edge (Nat.card V) _ G rfl hW L hL u v huv cu cv
        hcv.1.symm hcu hcv.2
    exact ⟨f, hfL, hfadj⟩
  · push Not at hedge
    have hpick : ∀ v : V, ∃ c : ℕ, c ∈ L v := fun v ↦
      Finset.card_pos.mp (by have := hL v; omega)
    choose f hf using hpick
    exact ⟨f, hf, fun u v huv ↦ (hedge u v huv).elim⟩

end GeneralWagnerPlanar

end SimpleGraph
