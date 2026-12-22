module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.Regularity.Uniform

import PaperLib.Combinatorics.HypergraphRegularity.BlowUpBuffer
import PaperLib.Combinatorics.HypergraphRegularity.BlowUpQueue
import PaperLib.Combinatorics.HypergraphRegularity.BlowUpState
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Blow-Up Lemma: Phase 3 Hall Matching and Full Assembly

This module completes the proof of the Komlós–Sárközy–Szemerédi Blow-Up Lemma by:
1. Finishing the buffer vertices `B_i` of every large cluster via Hall's Marriage Theorem in three
   regimes (small subsets via reservoir candidates, medium subsets via `Φ₁₂`, large subsets via
   `Φ₁₃`), and combining the large-cluster embedding with direct injections on small clusters.
2. Constructing `BlowUpEnv` from equal-fiber padded data via the scale-tower gap, distance-4
   buffer, and deterministic reservoir, proving `SimpleGraph.blow_up_lemma_proof`.
-/

public section

open Finset

namespace SimpleGraph

/-! ### Section 1: Phase 3 Hall Matching and Full Assembly -/

private theorem blowUp_of_env {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] {r Δ : ℕ} {δ : ℝ}
    {R : SimpleGraph (Fin r)} [DecidableRel R.Adj]
    {G : SimpleGraph α} [DecidableRel G.Adj]
    {H : SimpleGraph β} [DecidableRel H.Adj]
    (E : BlowUpEnv R G H Δ δ) :
    ∃ φ : H.Copy G, ∀ u : β, φ u ∈ E.V (E.c u) := by
  obtain ⟨st, hemb, hB, hR1, hR2, hR3⟩ := blowUp_embed_main E
  let Vrem : Fin r → Finset α := fun i ↦ E.V i \ E.used st i
  have hused_sub : ∀ i : Fin r, E.used st i ⊆ E.V i := by
    intro i a ha
    rcases E.mem_used_iff.1 ha with ⟨u, huemb, hcu, rfl⟩
    exact hcu ▸ (mem_sdiff.1 (hB.mem_V u huemb)).1
  have hRes_sub_Vrem : ∀ i : Fin r, E.Res i ⊆ Vrem i := by
    intro i a ha
    refine mem_sdiff.2 ⟨E.hResSub i ha, fun haU ↦ ?_⟩
    rcases E.mem_used_iff.1 haU with ⟨u, huemb, hcu, rfl⟩
    exact (mem_sdiff.1 (hB.mem_V u huemb)).2 (hcu.symm ▸ ha)
  have hB_sub_X : ∀ i ∈ E.Large, E.B i ⊆ E.X i := by
    intro i hiL b hb
    have hBi := (E.hBin i (by rw [← E.n_eq]; exact E.mem_Large_iff.1 hiL)).1 hb
    exact E.mem_X_iff.2 (mem_filter.1 hBi).2
  have hcard_Vrem : ∀ i ∈ E.Large, #(Vrem i) = #(E.B i) := by
    intro i hiL
    have hused_eq : E.used st i = (st.emb ∩ E.X i).image st.φ := by
      ext a
      simp only [E.mem_used_iff, mem_image, mem_inter, E.mem_X_iff]
      exact ⟨fun ⟨u, hu, hc, hφ⟩ ↦ ⟨u, ⟨hu, hc⟩, hφ⟩,
        fun ⟨u, ⟨hu, hc⟩, hφ⟩ ↦ ⟨u, hu, hc, hφ⟩⟩
    have hinjOn : Set.InjOn st.φ ↑(st.emb ∩ E.X i) := by
      intro u hu v hv heq
      exact hB.inj u (mem_inter.1 (Finset.mem_coe.1 hu)).1
        v (mem_inter.1 (Finset.mem_coe.1 hv)).1 heq
    have hinter_eq : st.emb ∩ E.X i = E.X i \ E.B i := by
      ext u
      simp only [mem_inter, mem_sdiff, hemb, E.mem_H_main_iff, E.mem_H_large_iff,
        E.mem_B_all_iff, E.mem_X_iff]
      constructor
      · rintro ⟨⟨_, hnotB⟩, hcu⟩
        exact ⟨hcu, fun huB ↦ hnotB ⟨hcu.symm ▸ hiL, hcu.symm ▸ huB⟩⟩
      · rintro ⟨hcu, hnotB⟩
        refine ⟨⟨hcu.symm ▸ hiL, fun ⟨_, huB⟩ ↦ hnotB ?_⟩, hcu⟩
        simpa [hcu] using huB
    have hcard_used : #(E.used st i) = #(E.X i \ E.B i) := by
      rw [hused_eq, card_image_of_injOn hinjOn, hinter_eq]
    have hsum1 : #(Vrem i) + #(E.used st i) = #(E.V i) :=
      card_sdiff_add_card_eq_card (hused_sub i)
    have hsum2 : #(E.X i \ E.B i) + #(E.B i) = #(E.V i) := by
      rw [card_sdiff_add_card_eq_card (hB_sub_X i hiL), E.card_X_eq i, E.n_eq i]
    omega
  have hfB_ex : ∀ i ∈ E.Large,
      ∃ f : ↥(E.B i) → α, Function.Injective f ∧
        ∀ b : ↥(E.B i), f b ∈ E.candFull st b.val ∩ Vrem i := by
    intro i hiL
    let t : ↥(E.B i) → Finset α := fun b ↦ E.candFull st b.val ∩ Vrem i
    refine (Finset.all_card_le_biUnion_card_iff_exists_injective t).1 fun S ↦ ?_
    let S₀ : Finset β := S.map (Function.Embedding.subtype (· ∈ E.B i))
    have hS₀_sub : S₀ ⊆ E.B i := by
      intro b hb
      rcases mem_map.1 hb with ⟨⟨b', hb'⟩, _, rfl⟩
      exact hb'
    have hS₀_card : #S₀ = #S := card_map _
    let U_S : Finset α := S.biUnion t
    have hUS_sub : U_S ⊆ Vrem i := by
      intro v hv
      rcases mem_biUnion.1 hv with ⟨b, _, hbv⟩
      exact (mem_inter.1 hbv).2
    have hsub_US : ∀ b ∈ S₀, E.candFull st b ∩ Vrem i ⊆ U_S := by
      intro b hb v hv
      rcases mem_map.1 hb with ⟨⟨b', hb'⟩, hbS, hEq⟩
      dsimp at hEq
      subst hEq
      exact mem_biUnion.2 ⟨⟨b', hb'⟩, hbS, hv⟩
    by_cases hR1_case : (#S₀ : ℝ) ≤ E.P.c₁ * (#(E.B i) : ℝ)
    · rcases S₀.eq_empty_or_nonempty with hS₀_emp | ⟨b, hbS₀⟩
      · have hzero : #S = 0 := by rw [← hS₀_card, hS₀_emp, card_empty]
        omega
      · have hbBi : b ∈ E.B i := hS₀_sub hbS₀
        have hcb : E.c b = i := E.mem_X_iff.1 (hB_sub_X i hiL hbBi)
        have hbBall : b ∈ E.BAll :=
          E.mem_B_all_iff.2 ⟨hcb.symm ▸ hiL, hcb.symm ▸ hbBi⟩
        have hcandR_ge : E.P.c₁ * (#(E.B i) : ℝ) ≤ (#(E.candR st b) : ℝ) := by
          simpa [hcb] using hR1 b hbBall
        have hcandR_sub : E.candR st b ⊆ U_S := by
          intro v hv
          rw [E.candR_eq, hcb] at hv
          exact hsub_US b hbS₀ (mem_inter.2 ⟨(mem_inter.1 hv).1,
            hRes_sub_Vrem i (mem_inter.1 hv).2⟩)
        have hle_real : (#S₀ : ℝ) ≤ (#U_S : ℝ) :=
          hR1_case.trans (hcandR_ge.trans (by exact_mod_cast card_le_card hcandR_sub))
        have hle_nat : #S₀ ≤ #U_S := by exact_mod_cast hle_real
        exact hS₀_card ▸ hle_nat
    · push Not at hR1_case
      by_cases hR2_case : (#S₀ : ℝ) ≤ (1 - E.P.c₃) * (#(E.B i) : ℝ)
      · let T : Finset α := Vrem i \ U_S
        have hT_sub : T ⊆ E.V i := sdiff_subset.trans sdiff_subset
        have hdisjT : ∀ b ∈ S₀, Disjoint (E.candFull st b) T := by
          intro b hb
          rw [Finset.disjoint_left]
          intro v hvC hvT
          rcases mem_sdiff.1 hvT with ⟨hvVr, hvnotU⟩
          exact hvnotU (hsub_US b hb (mem_inter.2 ⟨hvC, hvVr⟩))
        have hT_lt : (#T : ℝ) < E.P.c₃ * (#(E.B i) : ℝ) :=
          hR2 i hiL S₀ hS₀_sub hR1_case.le T hT_sub hdisjT
        have hsum_nat : #T + #U_S = #(E.B i) := by
          rw [card_sdiff_add_card_eq_card hUS_sub, hcard_Vrem i hiL]
        have hsum_real : (#T : ℝ) + (#U_S : ℝ) = (#(E.B i) : ℝ) := by exact_mod_cast hsum_nat
        have hle_real : (#S₀ : ℝ) ≤ (#U_S : ℝ) := by linarith
        have hle_nat : #S₀ ≤ #U_S := by exact_mod_cast hle_real
        exact hS₀_card ▸ hle_nat
      · push Not at hR2_case
        have hVrem_sub : Vrem i ⊆ U_S := by
          intro v hv
          have hvV : v ∈ E.V i := (mem_sdiff.1 hv).1
          let Gv : Finset β := (E.B i).filter fun b ↦ v ∈ E.candFull st b
          have hGv_gt : E.P.c₃ * (#(E.B i) : ℝ) < (#Gv : ℝ) := hR3 i hiL v hvV
          have hunion_sub : S₀ ∪ Gv ⊆ E.B i := union_subset hS₀_sub (filter_subset _ _)
          have hcard_un : (#(S₀ ∪ Gv) : ℝ) ≤ (#(E.B i) : ℝ) := by
            exact_mod_cast card_le_card hunion_sub
          have hadd : (#S₀ : ℝ) + (#Gv : ℝ) =
              (#(S₀ ∪ Gv) : ℝ) + (#(S₀ ∩ Gv) : ℝ) := by
            exact_mod_cast (card_union_add_card_inter S₀ Gv).symm
          have hinter_pos : (0 : ℝ) < (#(S₀ ∩ Gv) : ℝ) := by linarith
          have hinter_ne : (S₀ ∩ Gv).Nonempty := card_pos.1 (by exact_mod_cast hinter_pos)
          obtain ⟨b, hb⟩ := hinter_ne
          rcases mem_inter.1 hb with ⟨hbS₀, hbGv⟩
          exact hsub_US b hbS₀ (mem_inter.2 ⟨(mem_filter.1 hbGv).2, hv⟩)
        have hle_nat : #S₀ ≤ #U_S :=
          (card_le_card hS₀_sub).trans ((hcard_Vrem i hiL).symm.le.trans (card_le_card hVrem_sub))
        exact hS₀_card ▸ hle_nat
  let fB : ∀ i ∈ E.Large, ↥(E.B i) → α := fun i hiL ↦ (hfB_ex i hiL).choose
  have hfB_inj : ∀ i (hiL : i ∈ E.Large), Function.Injective (fB i hiL) :=
    fun i hiL ↦ (hfB_ex i hiL).choose_spec.1
  have hfB_mem : ∀ i (hiL : i ∈ E.Large) (b : ↥(E.B i)),
      fB i hiL b ∈ E.candFull st b.val ∩ Vrem i :=
    fun i hiL ↦ (hfB_ex i hiL).choose_spec.2
  have hfS_ex : ∀ i : Fin r, Nonempty (↥(E.X i) ↪ ↥(E.V i)) := fun i ↦ by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_coe, Fintype.card_coe, E.card_X_eq i, E.n_eq i]
  let fS : ∀ i : Fin r, ↥(E.X i) ↪ ↥(E.V i) := fun i ↦ Classical.choice (hfS_ex i)
  let g : β → α := fun u ↦
    if hiL : E.c u ∈ E.Large then
      if huB : u ∈ E.B (E.c u) then fB (E.c u) hiL ⟨u, huB⟩ else st.φ u
    else
      (fS (E.c u) ⟨u, E.mem_X_iff.2 rfl⟩).val
  have hu_mem_emb : ∀ u : β, E.c u ∈ E.Large → u ∉ E.B (E.c u) → u ∈ st.emb := by
    intro u hiL huB
    rw [hemb, E.mem_H_main_iff, E.mem_H_large_iff, E.mem_B_all_iff]
    exact ⟨hiL, fun h ↦ huB h.2⟩
  have hg_mem : ∀ u : β, g u ∈ E.V (E.c u) := by
    intro u
    by_cases hiL : E.c u ∈ E.Large
    · by_cases huB : u ∈ E.B (E.c u)
      · simp only [g, dite_eq_left hiL, dite_eq_left huB]
        exact E.candFull_sub_V st u (mem_inter.1 (hfB_mem (E.c u) hiL ⟨u, huB⟩)).1
      · simp only [g, dite_eq_left hiL, dite_eq_right huB]
        exact (mem_sdiff.1 (hB.mem_V u (hu_mem_emb u hiL huB))).1
    · simp only [g, dite_eq_right hiL]
      exact (fS (E.c u) ⟨u, E.mem_X_iff.2 rfl⟩).property
  have hg_inj : Function.Injective g := by
    intro u v huv
    have hce : E.c u = E.c v := by
      by_contra hne
      exact Finset.disjoint_left.1 (E.hdisjV (E.c u) (E.c v) hne)
        (hg_mem u) (huv ▸ hg_mem v)
    generalize hi : E.c u = i
    have hvi : E.c v = i := hce.symm.trans hi
    by_cases hiL : i ∈ E.Large
    · have huL : E.c u ∈ E.Large := hi.symm ▸ hiL
      have hvL : E.c v ∈ E.Large := hvi.symm ▸ hiL
      by_cases huB : u ∈ E.B i <;> by_cases hvB : v ∈ E.B i
      · have hgu : g u = fB i hiL ⟨u, huB⟩ := by
          cases hi; simp only [g, dite_eq_left hiL, dite_eq_left huB]
        have hgv : g v = fB i hiL ⟨v, hvB⟩ := by
          cases hvi; simp only [g, dite_eq_left hiL, dite_eq_left hvB]
        rw [hgu, hgv] at huv
        exact congrArg Subtype.val (hfB_inj i hiL huv)
      · exfalso
        have hgu : g u = fB i hiL ⟨u, huB⟩ := by
          cases hi; simp only [g, dite_eq_left hiL, dite_eq_left huB]
        have hvnot : v ∉ E.B (E.c v) := hvi.symm ▸ hvB
        have hgv : g v = st.φ v := by simp only [g, dite_eq_left hvL, dite_eq_right hvnot]
        have hnotU : g u ∉ E.used st i := by
          rw [hgu]; exact (mem_sdiff.1 (mem_inter.1 (hfB_mem i hiL ⟨u, huB⟩)).2).2
        have hinU : g v ∈ E.used st i := by
          rw [hgv]; exact E.mem_used_iff.2 ⟨v, hu_mem_emb v hvL hvnot, hvi, rfl⟩
        exact hnotU (huv ▸ hinU)
      · exfalso
        have hunot : u ∉ E.B (E.c u) := hi.symm ▸ huB
        have hgu : g u = st.φ u := by simp only [g, dite_eq_left huL, dite_eq_right hunot]
        have hgv : g v = fB i hiL ⟨v, hvB⟩ := by
          cases hvi; simp only [g, dite_eq_left hiL, dite_eq_left hvB]
        have hnotU : g v ∉ E.used st i := by
          rw [hgv]; exact (mem_sdiff.1 (mem_inter.1 (hfB_mem i hiL ⟨v, hvB⟩)).2).2
        have hinU : g u ∈ E.used st i := by
          rw [hgu]; exact E.mem_used_iff.2 ⟨u, hu_mem_emb u huL hunot, hi, rfl⟩
        exact hnotU (huv.symm ▸ hinU)
      · have hunot : u ∉ E.B (E.c u) := hi.symm ▸ huB
        have hvnot : v ∉ E.B (E.c v) := hvi.symm ▸ hvB
        have hgu : g u = st.φ u := by simp only [g, dite_eq_left huL, dite_eq_right hunot]
        have hgv : g v = st.φ v := by simp only [g, dite_eq_left hvL, dite_eq_right hvnot]
        rw [hgu, hgv] at huv
        exact hB.inj u (hu_mem_emb u huL hunot) v (hu_mem_emb v hvL hvnot) huv
    · have hgu : g u = (fS i ⟨u, E.mem_X_iff.2 hi⟩).val := by
        cases hi; simp only [g, dite_eq_right hiL]
      have hgv : g v = (fS i ⟨v, E.mem_X_iff.2 hvi⟩).val := by
        cases hvi; simp only [g, dite_eq_right hiL]
      rw [hgu, hgv] at huv
      exact congrArg Subtype.val ((fS i).injective (Subtype.ext huv))
  have hadj_large_small : ∀ {u v : β}, H.Adj u v → E.c u ∈ E.Large → E.c v ∉ E.Large →
      G.Adj (g u) (g v) := by
    intro u v huv huL hvL
    have hvM : E.n (E.c v) < E.M := E.not_mem_Large_iff.1 hvL
    have huTouch : u ∈ E.Touch (E.c u) := E.mem_Touch_iff.2 ⟨rfl, v, huv, hvM⟩
    have hunotB : u ∉ E.B (E.c u) := by
      intro huB
      have hdisjT := (E.hBin (E.c u) (by rw [← E.n_eq]; exact E.mem_Large_iff.1 huL)).2.1
      have hvM' : #(E.V (E.c v)) < E.P.Cstep ^ E.kScale * E.P.N₀ := by
        rwa [← E.n_eq, ← E.M_eq]
      exact Finset.disjoint_left.1 hdisjT huB (mem_filter.2 ⟨mem_univ u, rfl, v, huv, hvM'⟩)
    have huemb : u ∈ st.emb := hu_mem_emb u huL hunotB
    have hgu : g u = st.φ u := by simp only [g, dite_eq_left huL, dite_eq_right hunotB]
    have hU : st.φ u ∈ E.U (E.c u) := hB.touch u huemb huTouch
    have hR : R.Adj (E.c v) (E.c u) := (E.c.map_rel huv).symm
    rw [hgu]
    exact ((E.mem_U_iff.1 hU).2 (E.c v) hvM hR (g v) (hg_mem v)).symm
  have hg_hom : ∀ {u v : β}, H.Adj u v → G.Adj (g u) (g v) := by
    intro u v huv
    by_cases huL : E.c u ∈ E.Large <;> by_cases hvL : E.c v ∈ E.Large
    · by_cases huB : u ∈ E.B (E.c u) <;> by_cases hvB : v ∈ E.B (E.c v)
      · exact False.elim
          ((E.hBind (E.c u) (E.c v) u huB v hvB (H.ne_of_adj huv)).1 huv)
      · have hvemb : v ∈ st.emb := hu_mem_emb v hvL hvB
        have hgu : g u = fB (E.c u) huL ⟨u, huB⟩ := by
          simp only [g, dite_eq_left huL, dite_eq_left huB]
        have hgv : g v = st.φ v := by simp only [g, dite_eq_left hvL, dite_eq_right hvB]
        have hcf := (mem_inter.1 (hfB_mem (E.c u) huL ⟨u, huB⟩)).1
        rw [hgu, hgv]
        exact ((E.mem_candFull_iff.1 hcf).2 v
          (mem_inter.2 ⟨(mem_neighborFinset H u v).2 huv, hvemb⟩)).symm
      · have huemb : u ∈ st.emb := hu_mem_emb u huL huB
        have hgu : g u = st.φ u := by simp only [g, dite_eq_left huL, dite_eq_right huB]
        have hgv : g v = fB (E.c v) hvL ⟨v, hvB⟩ := by
          simp only [g, dite_eq_left hvL, dite_eq_left hvB]
        have hcf := (mem_inter.1 (hfB_mem (E.c v) hvL ⟨v, hvB⟩)).1
        rw [hgu, hgv]
        exact (E.mem_candFull_iff.1 hcf).2 u
          (mem_inter.2 ⟨(mem_neighborFinset H v u).2 huv.symm, huemb⟩)
      · have hgu : g u = st.φ u := by simp only [g, dite_eq_left huL, dite_eq_right huB]
        have hgv : g v = st.φ v := by simp only [g, dite_eq_left hvL, dite_eq_right hvB]
        rw [hgu, hgv]
        exact hB.adj u (hu_mem_emb u huL huB) v (hu_mem_emb v hvL hvB) huv
    · exact hadj_large_small huv huL hvL
    · exact (hadj_large_small huv.symm hvL huL).symm
    · have huM : E.n (E.c u) < E.M := E.not_mem_Large_iff.1 huL
      have hvM : E.n (E.c v) < E.M := E.not_mem_Large_iff.1 hvL
      have hR : R.Adj (E.c u) (E.c v) := E.c.map_rel huv
      have hdens : δ ≤ (G.edgeDensity (E.V (E.c u)) (E.V (E.c v)) : ℝ) :=
        blowUp_le_edgeDensity ⟨g u, hg_mem u⟩ ⟨g v, hg_mem v⟩ (E.hdegL _ _ hR)
      have hεδ : E.P.ε < δ := by linarith [E.P.hε_half_δ, E.hδ0]
      have hMε : (E.M : ℝ) * E.P.ε ≤ 1 := by
        have hle : (E.M : ℝ) ≤ ((E.P.Cstep ^ r * E.P.N₀ : ℕ) : ℝ) := by
          exact_mod_cast E.M_le_Mr
        nlinarith [E.P.hε_Mr, E.P.hε_pos]
      have huε : (#(E.V (E.c u)) : ℝ) * E.P.ε ≤ 1 := by
        have hle : (#(E.V (E.c u)) : ℝ) ≤ (E.M : ℝ) := by
          rw [← E.n_eq]; exact_mod_cast huM.le
        nlinarith [E.P.hε_pos]
      have hvε : (#(E.V (E.c v)) : ℝ) * E.P.ε ≤ 1 := by
        have hle : (#(E.V (E.c v)) : ℝ) ≤ (E.M : ℝ) := by
          rw [← E.n_eq]; exact_mod_cast hvM.le
        nlinarith [E.P.hε_pos]
      exact blowUp_isCompleteBetween_of_small (E.hunif _ _ hR) hdens hεδ huε hvε
        (g u) (hg_mem u) (g v) (hg_mem v)
  exact ⟨⟨⟨g, hg_hom⟩, hg_inj⟩, hg_mem⟩

/-! ### Section 2: Full Proof of the Komlós–Sárközy–Szemerédi Blow-Up Lemma -/

/-- Complete proof under standard Lean axioms of the Komlós–Sárközy–Szemerédi Blow-Up Lemma,
stated directly
in terms of `G.IsUniform ε (V i) (V j)` and minimum relative degree `δ`. -/
public theorem blow_up_lemma_proof.{u, v} (r Δ : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ {α : Type u} [Fintype α] [DecidableEq α]
        {β : Type v} [Fintype β]
        (R : SimpleGraph (Fin r))
        (G : SimpleGraph α) [DecidableRel G.Adj]
        (H : SimpleGraph β) [DecidableRel H.Adj]
        (V : Fin r → Finset α)
        (c : H →g R),
        (∀ u : β, H.degree u ≤ Δ) →
        (∀ i j : Fin r, i ≠ j → Disjoint (V i) (V j)) →
        (∀ i : Fin r, #{u : β | c u = i} ≤ #(V i)) →
        (∀ i j : Fin r, R.Adj i j → G.IsUniform ε (V i) (V j)) →
        (∀ i j : Fin r, R.Adj i j → ∀ a ∈ V i,
          δ * (#(V j) : ℝ) ≤ (#(G.neighborFinset a ∩ V j) : ℝ)) →
        ∃ φ : H.Copy G, ∀ u : β, φ u ∈ V (c u) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · refine ⟨1, zero_lt_one, fun {_} _ _ {_} _ _ _ _ _ _ _ c _ _ _ _ _ ↦ ?_⟩
    exact ⟨⟨⟨fun u ↦ Fin.elim0 (c u), fun {u _} _ ↦ Fin.elim0 (c u)⟩,
      fun u _ _ ↦ Fin.elim0 (c u)⟩, fun u ↦ Fin.elim0 (c u)⟩
  rcases Nat.eq_zero_or_pos Δ with rfl | hΔ
  · refine ⟨1, zero_lt_one, fun {α} _ _ {β} _ R G _ H _ V c hΔH hdisj hcard _ _ ↦ ?_⟩
    let S : Fin r → Finset β := fun i ↦ {u : β | c u = i}
    have hex : ∀ i : Fin r, Nonempty (S i ↪ V i) := fun i ↦ by
      apply Function.Embedding.nonempty_of_card_le
      rw [Fintype.card_coe, Fintype.card_coe]
      exact hcard i
    let f : ∀ i : Fin r, S i ↪ V i := fun i ↦ Classical.choice (hex i)
    let g : β → α := fun u ↦ (f (c u) ⟨u, by simp [S]⟩).val
    have hg_mem : ∀ u : β, g u ∈ V (c u) := fun u ↦ (f (c u) ⟨u, by simp [S]⟩).property
    have hg_inj : Function.Injective g := by
      intro u v huv
      have hcu : c u = c v := by
        by_contra hne
        exact Finset.disjoint_left.1 (hdisj (c u) (c v) hne) (hg_mem u) (huv ▸ hg_mem v)
      generalize hi : c u = i
      have hj : c v = i := hcu.symm.trans hi
      have hsub : (⟨u, by simp [S, hi]⟩ : S i) = ⟨v, by simp [S, hj]⟩ := by
        apply (f i).injective
        apply Subtype.ext
        have hgu : g u = (f i ⟨u, by simp [S, hi]⟩).val := by cases hi; rfl
        have hgv : g v = (f i ⟨v, by simp [S, hj]⟩).val := by cases hj; rfl
        rw [← hgu, ← hgv, huv]
      exact congrArg Subtype.val hsub
    have hg_hom : ∀ {u v : β}, H.Adj u v → G.Adj (g u) (g v) := fun {u v} huv ↦ by
      have hpos : 0 < H.degree u := card_pos.2 ⟨v, (mem_neighborFinset H u v).2 huv⟩
      have hle := hΔH u
      omega
    exact ⟨⟨⟨g, hg_hom⟩, hg_inj⟩, hg_mem⟩
  let δ' : ℝ := min δ 1
  have hδ'0 : 0 < δ' := lt_min hδ zero_lt_one
  have hδ'1 : δ' ≤ 1 := min_le_right δ 1
  have hδ'le : δ' ≤ δ := min_le_left δ 1
  obtain ⟨P⟩ := blowUp_exists_params hr hΔ hδ'0 hδ'1
  refine ⟨P.ε, P.hε_pos, ?_⟩
  intro α _ _ β _ R G _ H _ V c hΔH hdisj hcard hunif hdegL
  classical
  apply blowUp_pad_equal_fibers R G H V c hΔH hcard
  intro γ _ _ H' _ c' hΔH' hcard'
  have hC1 : 1 ≤ P.Cstep := by
    rw [P.hCstep_eq]
    nlinarith
  obtain ⟨kScale, hkScale, hgap⟩ :=
    blowUp_exists_scale_gap r P.N₀ P.Cstep hC1 (fun i ↦ #(V i))
  let M : ℕ := P.Cstep ^ kScale * P.N₀
  let Large : Finset (Fin r) :=
    Finset.univ.filter fun i ↦ P.Cstep ^ (kScale + 1) * P.N₀ ≤ #(V i)
  let Touch : Fin r → Finset γ := fun i ↦
    {x : γ | c' x = i ∧ ∃ u : γ, H'.Adj x u ∧ #(V (c' u)) < M}
  have hTouch : ∀ i ∈ Large, (#(Touch i) : ℝ) ≤ (1 / 8 : ℝ) * (#(V i) : ℝ) := by
    intro i hiL
    have hle1 : #(Touch i) ≤ r * Δ * M :=
      blowUp_card_touch_le H' c' hΔH' (fun j ↦ #(V j)) hcard' i
    have hiGe : P.Cstep ^ (kScale + 1) * P.N₀ ≤ #(V i) := (mem_filter.1 hiL).2
    have hmul8 : 8 * (r * Δ * M) = P.Cstep ^ (kScale + 1) * P.N₀ := by
      dsimp [M]
      rw [pow_succ', P.hCstep_eq]
      ring
    have hle8 : 8 * #(Touch i) ≤ #(V i) := by
      calc 8 * #(Touch i) ≤ 8 * (r * Δ * M) := Nat.mul_le_mul_left 8 hle1
        _ = P.Cstep ^ (kScale + 1) * P.N₀ := hmul8
        _ ≤ #(V i) := hiGe
    have hle8R : (8 : ℝ) * (#(Touch i) : ℝ) ≤ (#(V i) : ℝ) := by exact_mod_cast hle8
    linarith
  obtain ⟨B, hBout', hBin', hBind, hBload⟩ :=
    blowUp_exists_buffer hr H' c' hΔH' (fun i ↦ #(V i)) hcard' Large Touch hTouch
      P.hα_pos P.hα_buf
  have hBout : ∀ i : Fin r, #(V i) < M → B i = ∅ := by
    intro i hiM
    apply hBout' i
    intro hiL
    have hiGe : P.Cstep ^ (kScale + 1) * P.N₀ ≤ #(V i) := (mem_filter.1 hiL).2
    have hMle : M ≤ P.Cstep ^ (kScale + 1) * P.N₀ :=
      Nat.mul_le_mul_right P.N₀ (Nat.pow_le_pow_right hC1 (Nat.le_succ _))
    omega
  have hResEx : ∀ i : Fin r, P.Cstep ^ (kScale + 1) * P.N₀ ≤ #(V i) →
      ∃ R_i ⊆ V i, #R_i = Nat.floor ((P.α / 2) * (#(V i) : ℝ)) := by
    intro i _
    apply Finset.exists_subset_card_eq
    have hleR : (Nat.floor ((P.α / 2) * (#(V i) : ℝ)) : ℝ) ≤ (#(V i) : ℝ) := by
      have h1 : (Nat.floor ((P.α / 2) * (#(V i) : ℝ)) : ℝ) ≤ (P.α / 2) * (#(V i) : ℝ) :=
        Nat.floor_le (by have := P.hα_pos; positivity)
      have h2 : (P.α / 2) * (#(V i) : ℝ) ≤ (#(V i) : ℝ) := by
        nlinarith [P.hα_le_half, Nat.cast_nonneg (α := ℝ) #(V i)]
      linarith
    exact_mod_cast hleR
  let Res : Fin r → Finset α := fun i ↦
    if hL : P.Cstep ^ (kScale + 1) * P.N₀ ≤ #(V i) then (hResEx i hL).choose else ∅
  have hResSub : ∀ i : Fin r, Res i ⊆ V i := by
    intro i
    by_cases hL : P.Cstep ^ (kScale + 1) * P.N₀ ≤ #(V i)
    · simp only [Res, dite_eq_left hL]; exact (hResEx i hL).choose_spec.1
    · simp only [Res, dite_eq_right hL]; exact empty_subset _
  have hResCard : ∀ i : Fin r, P.Cstep ^ (kScale + 1) * P.N₀ ≤ #(V i) →
      #(Res i) = Nat.floor ((P.α / 2) * (#(V i) : ℝ)) := by
    intro i hL
    simp only [Res, dite_eq_left hL]
    exact (hResEx i hL).choose_spec.2
  have hdegL' : ∀ i j : Fin r, R.Adj i j → ∀ a ∈ V i,
      δ' * (#(V j) : ℝ) ≤ (#(G.neighborFinset a ∩ V j) : ℝ) := by
    intro i j hR a ha
    exact (mul_le_mul_of_nonneg_right hδ'le (Nat.cast_nonneg _)).trans (hdegL i j hR a ha)
  let E : BlowUpEnv R G H' Δ δ' :=
    { hr := hr
      hΔ := hΔ
      hδ0 := hδ'0
      hδ1 := hδ'1
      P := P
      V := V
      c := c'
      hΔH := hΔH'
      hdisjV := hdisj
      hcard := hcard'
      hunif := hunif
      hdegL := hdegL'
      kScale := kScale
      hkScale := hkScale
      hgap := hgap
      B := B
      hBout := hBout
      hBin := fun i hL ↦ hBin' i (mem_filter.2 ⟨mem_univ i, hL⟩)
      hBind := hBind
      hBload := hBload
      Res := Res
      hResSub := hResSub
      hResCard := hResCard }
  exact blowUp_of_env E

end SimpleGraph
