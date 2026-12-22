/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.SignedMinor

/-!
# Blocking-Vertex Characterization of Graphic Signed Coextensions

This module proves that for a finite loopless `3`-vertex-connected multigraph `G` and any edge
signature `sig : Set β`, the signed binary coextension `signedCoext G sig` is graphic if and only
if there exists a blocking vertex `v ∈ V(G)` hitting every `sig`-odd cycle of `G` (equivalently,
`IsBalanced (G.deleteVerts {v}) sig`).
-/

@[expose] public section

open Set Function Submodule
open scoped Graph Matroid symmDiff

namespace Matroid

/-! ### Blocking-Vertex Characterization of Graphicness -/

section BlockingVertex

variable {α β : Type*}

private lemma isBalanced_deleteVerts_of_isBalanced {G : Graph α β} [Finite E(G)]
    {sig : Set β} (hbal : IsBalanced G sig) (v : α) :
    IsBalanced (G.deleteVerts {v}) sig := by
  classical
  let _ : Fintype G.cycleMatroid.E := Fintype.ofFinite _
  let _ : Fintype (G.deleteVerts {v}).cycleMatroid.E := Fintype.ofFinite _
  rw [isBalanced_iff] at hbal ⊢
  intro z hz
  have hz_deg := (mem_cycleMatroid_binaryCycleSpace_iff (G.deleteVerts {v})).mp hz
  let w : G.cycleMatroid.E → ZMod 2 := fun e ↦
    if h : e.val ∈ (G.deleteVerts {v}).cycleMatroid.E then z ⟨e.val, h⟩ else 0
  have hw : w ∈ G.cycleMatroid.binaryCycleSpace := by
    rw [mem_cycleMatroid_binaryCycleSpace_iff G]
    intro x
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun e : G.cycleMatroid.E ↦ e.val ∈ (G.deleteVerts {v}).cycleMatroid.E)]
    have h0 : ∑ e ∈ Finset.univ.filter
        (fun e : G.cycleMatroid.E ↦ ¬ e.val ∈ (G.deleteVerts {v}).cycleMatroid.E),
        w e * graphIncVec G e.val x = 0 :=
      Finset.sum_eq_zero fun e he ↦ by
        have hnot := (Finset.mem_filter.mp he).2
        simp only [w, hnot, ↓reduceDIte, zero_mul]
    rw [h0, add_zero, ← hz_deg x]
    refine Finset.sum_bij (fun e he ↦ ⟨e.val, (Finset.mem_filter.mp he).2⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
      (fun e _ ↦ ⟨⟨e.val, by
        rw [Graph.cycleMatroid_ground]
        exact G.deleteVerts_le.edgeSet_mono
            (by rw [← Graph.cycleMatroid_ground]; exact e.property)⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.property⟩, Subtype.ext rfl⟩)
      fun e he ↦ by
        have heD : e.val ∈ (G.deleteVerts {v}).cycleMatroid.E := (Finset.mem_filter.mp he).2
        simp only [w, heD, ↓reduceDIte]
        have heE : e.val ∈ E(G.deleteVerts {v}) := by rw [← Graph.cycleMatroid_ground]; exact heD
        obtain ⟨a, b, hab⟩ := (G.deleteVerts {v}).exists_isLink_of_mem_edgeSet heE
        rw [graphIncVec_of_isLink hab x,
          graphIncVec_of_isLink ((G.deleteVerts_isLink {v}).mp hab).1 x]
  have hw0 := hbal w hw
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun e : G.cycleMatroid.E ↦ e.val ∈ (G.deleteVerts {v}).cycleMatroid.E)] at hw0
  have h0 : ∑ e ∈ Finset.univ.filter
      (fun e : G.cycleMatroid.E ↦ ¬ e.val ∈ (G.deleteVerts {v}).cycleMatroid.E),
      (if e.val ∈ sig then w e else 0) = 0 :=
    Finset.sum_eq_zero fun e he ↦ by
      have hnot := (Finset.mem_filter.mp he).2
      simp only [w, hnot, ↓reduceDIte, ite_self]
  rw [h0, add_zero] at hw0
  refine Eq.trans ?_ hw0
  symm
  refine Finset.sum_bij (fun e he ↦ ⟨e.val, (Finset.mem_filter.mp he).2⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
    (fun e _ ↦ ⟨⟨e.val, by
      rw [Graph.cycleMatroid_ground]
      exact G.deleteVerts_le.edgeSet_mono (by rw [← Graph.cycleMatroid_ground]; exact e.property)⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.property⟩, Subtype.ext rfl⟩)
    fun e he ↦ by
      have heD := (Finset.mem_filter.mp he).2
      simp only [w, heD, ↓reduceDIte]

private lemma signedCoext_isGraphic_of_inc_sig {G : Graph α β} [Finite E(G)] [G.Loopless]
    {sig : Set β} {v : α} (hv : v ∈ V(G)) (hsig : ∀ e ∈ E(G), e ∈ sig → G.Inc e v) :
    (signedCoext G sig).IsGraphic := by
  classical
  let _ : Fintype G.cycleMatroid.E := Fintype.ofFinite _
  let H : Graph (Option α) (Option β) :=
    { vertexSet := insert none (some '' V(G))
      edgeSet := signedCoextGround G
      IsLink := fun f x y ↦ match f with
        | none => (x = none ∧ y = some v) ∨ (x = some v ∧ y = none)
        | some e => ∃ a b, G.IsLink e a b ∧
            x = (if e ∈ sig ∧ a = v then none else some a) ∧
            y = (if e ∈ sig ∧ b = v then none else some b)
      isLink_symm := fun f _ ↦ ⟨fun x y h ↦ by
        cases f with
        | none => exact h.elim (fun ⟨hx, hy⟩ ↦ Or.inr ⟨hy, hx⟩) (fun ⟨hx, hy⟩ ↦ Or.inl ⟨hy, hx⟩)
        | some e => obtain ⟨a, b, hab, rfl, rfl⟩ := h; exact ⟨b, a, hab.symm, rfl, rfl⟩⟩
      eq_or_eq_of_isLink_of_isLink := fun f x y z w h1 h2 ↦ by
        cases f with
        | none => rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
        | some e =>
          obtain ⟨a, b, hab, rfl, rfl⟩ := h1; obtain ⟨c, d, hcd, rfl, rfl⟩ := h2
          rcases hab.eq_and_eq_or_eq_and_eq hcd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
      edge_mem_iff_exists_isLink := fun f ↦ by
        cases f with
        | none =>
          simp only [signedCoextGround_def, mem_insert_iff, true_or, true_iff]
          exact ⟨none, some v, Or.inl ⟨rfl, rfl⟩⟩
        | some e =>
          simp only [signedCoextGround_def, mem_insert_iff, Option.some_ne_none, false_or,
            mem_image, Option.some.injEq, exists_eq_right]
          exact ⟨fun he ↦ let ⟨a, b, hab⟩ := G.exists_isLink_of_mem_edgeSet he
              ⟨_, _, a, b, hab, rfl, rfl⟩,
            fun ⟨_, _, a, b, hab, _, _⟩ ↦ hab.edge_mem⟩
      left_mem_of_isLink := fun f x y h ↦ by
        cases f with
        | none =>
          rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact mem_insert _ _
          · exact mem_insert_of_mem none ⟨v, hv, rfl⟩
        | some e =>
          obtain ⟨a, b, hab, rfl, _⟩ := h
          split_ifs
          · exact mem_insert _ _
          · exact mem_insert_of_mem none ⟨a, hab.left_mem, rfl⟩ }
  have hH_cm : H.cycleMatroid = signedCoext G sig := by
    have : Finite E(H) := ((Set.toFinite E(G)).image some).insert none |>.to_subtype
    have hHE : H.cycleMatroid.E = signedCoextGround G := Graph.cycleMatroid_ground H
    rw [← ofBinaryCycleSpace_binaryCycleSpace_eq (cycleMatroid_isBinary H)]
    refine ofBinaryCycleSpace_congr hHE _ _ fun z ↦ ?_
    let _ : Fintype H.cycleMatroid.E := Fintype.ofFinite _
    rw [mem_cycleMatroid_binaryCycleSpace_iff H, mem_signedCoextSpace_iff,
      mem_cycleMatroid_binaryCycleSpace_iff G]
    have hnoneH : none ∈ H.cycleMatroid.E := hHE ▸ mem_insert _ _
    have hsum_H : ∀ x : Option α,
        (∑ f : H.cycleMatroid.E, z f * graphIncVec H f.val x) =
          z ⟨none, hnoneH⟩ * graphIncVec H none x +
          ∑ e : G.cycleMatroid.E,
            z ⟨some e.val, hHE ▸ mem_signedCoextGround_some e⟩ * graphIncVec H (some e.val) x := by
      intro x
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨none, hnoneH⟩ : H.cycleMatroid.E))]
      congr 1
      refine Finset.sum_bij (fun f hf ↦ by
          have hf' : f.val ∈ some '' E(G) :=
            ((Set.ext_iff.mp hHE f.val).mp f.property).resolve_left fun h ↦
              (Finset.mem_erase.mp hf).1 (Subtype.ext h)
          exact ⟨Option.get f.val (by obtain ⟨e, -, hEq⟩ := hf'; rw [← hEq]; rfl), by
            obtain ⟨e, he, hEq⟩ := hf'; rw [Graph.cycleMatroid_ground]; simpa [← hEq] using he⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun f₁ hf₁ f₂ hf₂ hEq ↦ by
          obtain ⟨e₁, -, h1'⟩ := ((Set.ext_iff.mp hHE f₁.val).mp f₁.property).resolve_left fun h ↦
            (Finset.mem_erase.mp hf₁).1 (Subtype.ext h)
          obtain ⟨e₂, -, h2'⟩ := ((Set.ext_iff.mp hHE f₂.val).mp f₂.property).resolve_left fun h ↦
            (Finset.mem_erase.mp hf₂).1 (Subtype.ext h)
          apply Subtype.ext; rw [← h1', ← h2']
          simpa [← h1', ← h2'] using Subtype.mk.inj hEq)
        (fun e _ ↦ ⟨⟨some e.val, hHE ▸ mem_signedCoextGround_some e⟩,
          Finset.mem_erase.mpr ⟨fun h ↦ Option.some_ne_none e.val (Subtype.mk.inj h),
            Finset.mem_univ _⟩, Subtype.ext rfl⟩)
        fun f hf ↦ by
          obtain ⟨e, -, h1'⟩ := ((Set.ext_iff.mp hHE f.val).mp f.property).resolve_left fun h ↦
            (Finset.mem_erase.mp hf).1 (Subtype.ext h)
          have hfe : f = ⟨some e, by rw [h1']; exact f.property⟩ := Subtype.ext h1'.symm
          conv_lhs => rw [hfe]
          simp only [← h1', Option.get_some]
    have hinc_none : ∀ x : Option α, graphIncVec H none x =
        if x = none then 1 else if x = some v then 1 else 0 := fun x ↦ by
      have hln : H.IsLink none none (some v) := Or.inl ⟨rfl, rfl⟩
      rw [graphIncVec_of_isLink hln x]
      cases x with
      | none => simp
      | some u => by_cases huv : u = v <;> simp [huv]
    have hinc_some : ∀ (e : G.cycleMatroid.E) (x : Option α),
        graphIncVec H (some e.val) x =
          match x with
          | none => if e.val ∈ sig then 1 else 0
          | some u =>
            if u = v then graphIncVec G e.val v + (if e.val ∈ sig then 1 else 0)
            else graphIncVec G e.val u := by
      intro e x
      have heG : e.val ∈ E(G) := by rw [← Graph.cycleMatroid_ground]; exact e.property
      obtain ⟨a, b, hab⟩ := G.exists_isLink_of_mem_edgeSet heG
      have hab_ne : a ≠ b := fun h ↦ ‹G.Loopless›.not_isLoopAt e.val a (h ▸ hab)
      have hlinkH : H.IsLink (some e.val) (if e.val ∈ sig ∧ a = v then none else some a)
          (if e.val ∈ sig ∧ b = v then none else some b) := ⟨a, b, hab, rfl, rfl⟩
      rw [graphIncVec_of_isLink hlinkH x]
      cases x with
      | none =>
        by_cases heS : e.val ∈ sig
        · rcases (hsig e.val heG heS).eq_or_eq_of_isLink hab with rfl | rfl
          · simp [heS, hab_ne.symm]
          · simp [heS, hab_ne]
        · simp [heS]
      | some u =>
        simp only
        by_cases huv : u = v
        · subst u
          simp only [↓reduceIte, graphIncVec_of_isLink hab v]
          by_cases heS : e.val ∈ sig
          · rcases (hsig e.val heG heS).eq_or_eq_of_isLink hab with rfl | rfl
            · simp only [heS, hab_ne.symm, hab_ne, and_true, and_false, ↓reduceIte,
                Option.some_ne_none, Option.some.injEq, add_zero]; decide
            · simp only [heS, hab_ne, hab_ne.symm, and_true, and_false, ↓reduceIte,
                Option.some_ne_none, Option.some.injEq, zero_add]; decide
          · simp [heS]
        · simp only [huv, ↓reduceIte, graphIncVec_of_isLink hab u]
          have hpt : ∀ y : α,
              (some u = (if e.val ∈ sig ∧ y = v then none else some y) ↔ u = y) := fun y ↦ by
            split_ifs with h
            · simp only [false_iff]
              exact fun hu ↦ huv (hu.trans h.2)
            · simp
          simp [hpt]
    have hnone_eq : (∑ f : H.cycleMatroid.E, z f * graphIncVec H f.val none) = 0 ↔
        z ⟨none, hnoneH⟩ = ∑ e : G.cycleMatroid.E, if e.val ∈ sig then
          z ⟨some e.val, hHE ▸ mem_signedCoextGround_some e⟩ else 0 := by
      rw [hsum_H none, hinc_none none]; simp only [↓reduceIte, mul_one]
      have hEq : (∑ e : G.cycleMatroid.E,
          z ⟨some e.val, hHE ▸ mem_signedCoextGround_some e⟩ * graphIncVec H (some e.val) none) =
          ∑ e : G.cycleMatroid.E, if e.val ∈ sig then
            z ⟨some e.val, hHE ▸ mem_signedCoextGround_some e⟩ else 0 :=
        Finset.sum_congr rfl fun e _ ↦ by rw [hinc_some e none, zmod2_mul_ite]
      rw [hEq]
      generalize z ⟨none, hnoneH⟩ = a
      generalize (∑ e : G.cycleMatroid.E, if e.val ∈ sig then
        z ⟨some e.val, hHE ▸ mem_signedCoextGround_some e⟩ else 0) = b
      revert a b; decide
    have hsplit_v : (∑ e : G.cycleMatroid.E,
        z ⟨some e.val, hHE ▸ mem_signedCoextGround_some e⟩ * graphIncVec H (some e.val) (some v)) =
        (∑ e : G.cycleMatroid.E,
          z ⟨some e.val, hHE ▸ mem_signedCoextGround_some e⟩ * graphIncVec G e.val v) +
        (∑ e : G.cycleMatroid.E, if e.val ∈ sig then
          z ⟨some e.val, hHE ▸ mem_signedCoextGround_some e⟩ else 0) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun e _ ↦ by
        rw [hinc_some e (some v)]; simp only [↓reduceIte, mul_add, zmod2_mul_ite]
    have hEq_other : ∀ u : α, u ≠ v → (∑ e : G.cycleMatroid.E,
        z ⟨some e.val, hHE ▸ mem_signedCoextGround_some e⟩ * graphIncVec H (some e.val) (some u)) =
        ∑ e : G.cycleMatroid.E,
          z ⟨some e.val, hHE ▸ mem_signedCoextGround_some e⟩ * graphIncVec G e.val u :=
      fun u huv ↦ Finset.sum_congr rfl fun e _ ↦ by rw [hinc_some e (some u)]; simp [huv]
    constructor
    · intro hH
      have hnone' := hnone_eq.mp (hH none)
      refine ⟨fun u ↦ ?_, hnone'⟩
      have hsu := hH (some u)
      rw [hsum_H (some u), hinc_none (some u)] at hsu
      simp only [Option.some_ne_none, ↓reduceIte] at hsu
      by_cases huv : u = v
      · subst u; simp only [↓reduceIte, mul_one, hsplit_v, ← hnone'] at hsu
        generalize z ⟨none, hnoneH⟩ = a at hsu
        generalize (∑ e : G.cycleMatroid.E,
          z ⟨some e.val, hHE ▸ mem_signedCoextGround_some e⟩ * graphIncVec G e.val v) = b at hsu ⊢
        revert a b hsu; decide
      · simp only [huv, Option.some.injEq, ↓reduceIte, mul_zero, zero_add] at hsu
        rw [← hEq_other u huv]; exact hsu
    · rintro ⟨hGdeg, hnone'⟩ x
      cases x with
      | none => exact hnone_eq.mpr hnone'
      | some u =>
        rw [hsum_H (some u), hinc_none (some u)]
        simp only [Option.some_ne_none, ↓reduceIte]
        by_cases huv : u = v
        · subst u; simp only [↓reduceIte, mul_one, hsplit_v, hGdeg v, zero_add, ← hnone']
          generalize z ⟨none, hnoneH⟩ = a; revert a; decide
        · simp only [huv, Option.some.injEq, ↓reduceIte, mul_zero, zero_add, hEq_other u huv]
          exact hGdeg u
  rw [← hH_cm]; exact IsGraphic.of_cycleMatroid H

/-- **Blocking-vertex characterization of graphicness**: for a finite loopless `3`-vertex-connected
multigraph `G`, the signed binary coextension `signedCoext G sig` is graphic if and only if some
vertex `v ∈ V(G)` hits every `sig`-odd cycle of `G`. -/
theorem isGraphic_signedCoext_iff_exists_blocking_vertex {G : Graph α β} [Finite V(G)] [Finite E(G)]
    (hG : G.IsLooplessThreeConn) (sig : Set β) :
    (signedCoext G sig).IsGraphic ↔ ∃ v ∈ V(G), IsBalanced (G.deleteVerts {v}) sig := by
  classical
  have hloopless : G.Loopless := hG.loopless
  let _ : Fintype G.cycleMatroid.E := Fintype.ofFinite _
  constructor
  · intro hgr
    by_cases hbal : IsBalanced G sig
    · have hne : V(G).Nonempty := by
        by_contra h; rw [Set.not_nonempty_iff_eq_empty] at h
        have h4 := hG.four_le_ncard_vertexSet; rw [h, ncard_empty] at h4; omega
      obtain ⟨v, hv⟩ := hne
      exact ⟨v, hv, isBalanced_deleteVerts_of_isBalanced hbal v⟩
    · rw [isGraphic_def] at hgr
      obtain ⟨H₀, hH₀⟩ := hgr
      have hH₀E : E(H₀) = signedCoextGround G := by
        rw [← Graph.cycleMatroid_ground, ← hH₀, signedCoext_ground]
      have : Finite E(H₀) := by
        rw [hH₀E]; exact (((Set.toFinite E(G)).image some).insert none).to_subtype
      let _ : Fintype H₀.cycleMatroid.E := Fintype.ofFinite _
      have hnone_mem : none ∈ E(H₀) := hH₀E ▸ mem_insert _ _
      obtain ⟨a, b, hab⟩ := H₀.exists_isLink_of_mem_edgeSet hnone_mem
      have hab_ne : a ≠ b := fun hEq ↦ by
        subst hEq
        have hnoneM : none ∈ H₀.cycleMatroid.E := by rw [Graph.cycleMatroid_ground]; exact hnone_mem
        have hsing : Pi.single (⟨none, hnoneM⟩ : H₀.cycleMatroid.E) (1 : ZMod 2) ∈
            H₀.cycleMatroid.binaryCycleSpace := by
          rw [mem_cycleMatroid_binaryCycleSpace_iff H₀]
          intro x
          rw [Finset.sum_eq_single ⟨none, hnoneM⟩
            (fun f _ hne ↦ by simp [Pi.single_eq_of_ne hne]) (fun h ↦ (h (Finset.mem_univ _)).elim)]
          rw [Pi.single_eq_same, one_mul, graphIncVec_of_isLink hab x]
          by_cases hxa : x = a
          · simp only [hxa, ↓reduceIte]; decide
          · simp [hxa]
        have hmem_sc : Pi.single (⟨none, mem_insert _ _⟩ : signedCoextGround G) (1 : ZMod 2) ∈
            signedCoextSpace G sig := by
          have hgen : ∀ (M : Matroid (Option β)) (hM : M = signedCoext G sig)
              (hmem : none ∈ M.E),
              Pi.single (⟨none, hmem⟩ : M.E) (1 : ZMod 2) ∈ M.binaryCycleSpace →
              Pi.single (⟨none, mem_insert _ _⟩ : signedCoextGround G) (1 : ZMod 2) ∈
                signedCoextSpace G sig := by
            rintro _ rfl _ h; rwa [signedCoext_binaryCycleSpace] at h
          exact hgen H₀.cycleMatroid hH₀.symm hnoneM hsing
        have h2 := ((mem_signedCoextSpace_iff G sig).mp hmem_sc).2
        simp only [Pi.single_eq_same] at h2
        have hsum0 : (∑ e : G.cycleMatroid.E, if e.val ∈ sig then
            Pi.single (M := fun _ : signedCoextGround G ↦ ZMod 2)
              ⟨none, mem_insert _ _⟩ (1 : ZMod 2)
              ⟨some e.val, mem_signedCoextGround_some e⟩ else (0 : ZMod 2)) = 0 :=
          Finset.sum_eq_zero fun e _ ↦ by
            have hne : (⟨some e.val, mem_signedCoextGround_some e⟩ : signedCoextGround G) ≠
                ⟨none, mem_insert _ _⟩ := fun h ↦ Option.some_ne_none e.val (Subtype.mk.inj h)
            simp only [Pi.single_eq_of_ne hne, ite_self]
        rw [hsum0] at h2; exact (by decide : (1 : ZMod 2) ≠ 0) h2
      let H₁ := contractEdge H₀ none a b
      have hH₁_cm : H₁.cycleMatroid = (signedCoext G sig) ／ {none} := by
        rw [contractEdge_cycleMatroid H₀ hab hab_ne, ← hH₀]
      have hH₁E : E(H₁) = some '' E(G) := by
        rw [contractEdge_edgeSet, hH₀E, signedCoextGround_def]
        ext x; simp only [mem_sdiff, mem_insert_iff, mem_image, mem_singleton_iff]
        exact ⟨fun ⟨h, hne⟩ ↦ h.resolve_left hne,
          fun ⟨e, he, hEq⟩ ↦ ⟨Or.inr ⟨e, he, hEq⟩, by simp [← hEq]⟩⟩
      let H₂ : Graph ((Option β) × Bool) β :=
        { vertexSet := {x ∈ V(H₁) | ∃ e ∈ E(G), H₁.Inc (some e) x}
          edgeSet := E(G)
          IsLink := fun e x y ↦ H₁.IsLink (some e) x y
          isLink_symm := fun e _ ↦ ⟨fun _ _ h ↦ h.symm⟩
          eq_or_eq_of_isLink_of_isLink := fun e _ _ _ _ h1 h2 ↦ h1.left_eq_or_eq h2
          edge_mem_iff_exists_isLink := fun e ↦ by
            have : e ∈ E(G) ↔ some e ∈ E(H₁) := by rw [hH₁E]; simp
            rw [this, Graph.edge_mem_iff_exists_isLink]
          left_mem_of_isLink := fun e x y h ↦
            ⟨h.left_mem, e, by
              have hm : some e ∈ E(H₁) := h.edge_mem
              rw [hH₁E] at hm; simpa using hm, h.inc_left⟩ }
      have hH₂V_fin : Finite V(H₂) := by
        choose u w huw using fun e : E(G) ↦
          H₂.exists_isLink_of_mem_edgeSet (show e.val ∈ E(H₂) from e.property)
        refine ((finite_iUnion fun e : E(G) ↦
          (finite_singleton (w e)).insert (u e)).subset ?_).to_subtype
        rintro x ⟨_, e, he, hi⟩
        exact mem_iUnion.mpr ⟨⟨e, he⟩, by simpa using hi.eq_or_eq_of_isLink (huw ⟨e, he⟩)⟩
      have hH₂_noiso : ∀ x ∈ V(H₂), (H₂.incidenceSet x).Nonempty := fun x ⟨_, e, _, hi⟩ ↦ ⟨e, hi⟩
      have hH₂_cm : G.cycleMatroid = H₂.cycleMatroid := by
        have hEeq : G.cycleMatroid.E = H₂.cycleMatroid.E := by
          rw [Graph.cycleMatroid_ground, Graph.cycleMatroid_ground]
        rw [← ofBinaryCycleSpace_binaryCycleSpace_eq (cycleMatroid_isBinary G),
          ← ofBinaryCycleSpace_binaryCycleSpace_eq (cycleMatroid_isBinary H₂)]
        refine ofBinaryCycleSpace_congr hEeq _ _ fun z ↦ ?_
        let _ : Fintype H₂.cycleMatroid.E := Fintype.ofFinite _
        let _ : Fintype H₁.cycleMatroid.E := Fintype.ofFinite _
        have h12 : (fun x : H₂.cycleMatroid.E ↦ z ⟨x.val, hEeq.symm ▸ x.property⟩) ∈
            H₂.cycleMatroid.binaryCycleSpace ↔
            (fun y : H₁.cycleMatroid.E ↦
              z ⟨Option.get y.val (by
                have hm : y.val ∈ some '' E(G) := by
                  rw [← hH₁E, ← Graph.cycleMatroid_ground]; exact y.property
                obtain ⟨e, -, hEq⟩ := hm; rw [← hEq]; rfl), by
                have hm : y.val ∈ some '' E(G) := by
                  rw [← hH₁E, ← Graph.cycleMatroid_ground]; exact y.property
                obtain ⟨e, he, hEq⟩ := hm
                rw [Graph.cycleMatroid_ground]; simpa [← hEq] using he⟩) ∈
              H₁.cycleMatroid.binaryCycleSpace := by
          rw [mem_cycleMatroid_binaryCycleSpace_iff H₂, mem_cycleMatroid_binaryCycleSpace_iff H₁]
          refine forall_congr' fun x ↦ iff_of_eq (congr_arg (· = 0) ?_)
          refine Finset.sum_bij (fun e _ ↦ ⟨some e.val, by
              rw [Graph.cycleMatroid_ground, hH₁E]
              exact ⟨e.val, (Set.ext_iff.mp
                  (Graph.cycleMatroid_ground H₂) e.val).mp e.property, rfl⟩⟩)
            (fun _ _ ↦ Finset.mem_univ _)
            (fun _ _ _ _ h ↦ Subtype.ext (Option.some.inj (Subtype.mk.inj h)))
            (fun y _ ↦ by
              have hm : y.val ∈ some '' E(G) := by
                rw [← hH₁E, ← Graph.cycleMatroid_ground]; exact y.property
              obtain ⟨e, he, hEq⟩ := hm
              exact ⟨⟨e, by rw [Graph.cycleMatroid_ground]; exact he⟩,
                Finset.mem_univ _, Subtype.ext hEq⟩)
            fun e _ ↦ by
              have heE : e.val ∈ E(H₂) := by rw [← Graph.cycleMatroid_ground]; exact e.property
              obtain ⟨u, w, huw⟩ := H₂.exists_isLink_of_mem_edgeSet heE
              rw [graphIncVec_of_isLink huw x, graphIncVec_of_isLink (G := H₁) huw x]; rfl
        rw [h12]
        have hH₁_iff : ∀ u : H₁.cycleMatroid.E → ZMod 2,
            u ∈ H₁.cycleMatroid.binaryCycleSpace ↔
            ∃ w ∈ signedCoextSpace G sig, ∀ y : H₁.cycleMatroid.E,
              w ⟨y.val, mem_insert_of_mem none (by
                rw [← hH₁E, ← Graph.cycleMatroid_ground]; exact y.property)⟩ = u y := by
          intro u
          have hgen : ∀ (N : Matroid (Option β)) (hN : N = (signedCoext G sig) ／ {none})
              (hsub : N.E ⊆ signedCoextGround G) (u' : N.E → ZMod 2),
              u' ∈ N.binaryCycleSpace ↔
              ∃ w ∈ signedCoextSpace G sig, ∀ y : N.E, w ⟨y.val, hsub y.property⟩ = u' y := by
            rintro _ rfl _ u'
            rw [mem_contract_binaryCycleSpace_iff (signedCoext_isBinary G sig) {none},
              signedCoext_binaryCycleSpace]; rfl
          exact hgen _ hH₁_cm (fun _ hx ↦ by
            rw [Graph.cycleMatroid_ground, hH₁E] at hx; exact mem_insert_of_mem none hx) u
        rw [hH₁_iff]
        constructor
        · intro hz
          let w : signedCoextGround G → ZMod 2 := fun ⟨x, hx⟩ ↦
            match x, hx with
            | none, _ => ∑ e : G.cycleMatroid.E, if e.val ∈ sig then z e else 0
            | some e, hx => z ⟨e, by
                rw [signedCoextGround_def] at hx
                obtain ⟨e', he', hEq⟩ := hx.resolve_left (Option.some_ne_none e)
                rw [Graph.cycleMatroid_ground]; exact Option.some.inj hEq ▸ he'⟩
          refine ⟨w, (mem_signedCoextSpace_iff G sig).mpr ⟨hz, rfl⟩, fun ⟨y, hy⟩ ↦ ?_⟩
          have hm : y ∈ some '' E(G) := by rw [← hH₁E, ← Graph.cycleMatroid_ground]; exact hy
          obtain ⟨e, -, rfl⟩ := hm; rfl
        · rintro ⟨w, hw, hweq⟩
          have hw1 := ((mem_signedCoextSpace_iff G sig).mp hw).1
          have hfun : (fun e : G.cycleMatroid.E ↦ w ⟨some e.val, mem_signedCoextGround_some e⟩) =
              z :=
            funext fun e ↦ hweq ⟨some e.val, by
              rw [Graph.cycleMatroid_ground, hH₁E]
              exact ⟨e.val, by rw [← Graph.cycleMatroid_ground]; exact e.property, rfl⟩⟩
          exact hfun ▸ hw1
      have hH₂_loopless : H₂.Loopless := ⟨fun e x hx ↦ by
        have hl : H₂.cycleMatroid.IsLoop e := by
          rw [H₂.cycleMatroid_isLoop_iff]; exact ⟨x, hx.vertex_mem, hx⟩
        rw [← hH₂_cm, G.cycleMatroid_isLoop_iff] at hl
        obtain ⟨y, -, hy⟩ := hl; exact hloopless.not_isLoopAt e y hy⟩
      obtain ⟨φ, hφ⟩ := hG.graph_iso_of_cycleMatroid_eq hH₂_loopless hH₂_noiso hH₂_cm
      have hinc_H₁ : ∀ e ∈ E(G), ¬ H₁.Inc (some e) a →
          ¬ H₀.Inc (some e) a ∧ ¬ H₀.Inc (some e) b := fun e _ hnot1 ↦
        ⟨fun hi ↦ hnot1 (contractEdge_inc_left_of_inc_left H₀ hab_ne (Option.some_ne_none e) hi),
          fun hi ↦ hnot1 (contractEdge_inc_left_of_inc_right H₀ (Option.some_ne_none e) hi)⟩
      have ha_mem : a ∈ V(H₂) := by
        by_contra ha_not
        apply hbal; rw [isBalanced_iff]; intro z hz
        let w : signedCoextGround G → ZMod 2 := fun ⟨x, hx⟩ ↦
          match x, hx with
          | none, _ => ∑ e : G.cycleMatroid.E, if e.val ∈ sig then z e else 0
          | some e, hx => z ⟨e, by
              rw [signedCoextGround_def] at hx
              obtain ⟨e', he', hEq⟩ := hx.resolve_left (Option.some_ne_none e)
              rw [Graph.cycleMatroid_ground]; exact Option.some.inj hEq ▸ he'⟩
        have hw_sc : w ∈ signedCoextSpace G sig := (mem_signedCoextSpace_iff G sig).mpr ⟨hz, rfl⟩
        have hw_H₀ : (fun f : H₀.cycleMatroid.E ↦
            w ⟨f.val, by rw [← hH₀E, ← Graph.cycleMatroid_ground]; exact f.property⟩) ∈
            H₀.cycleMatroid.binaryCycleSpace := by
          have hgen : ∀ (M : Matroid (Option β)) (hM : M = signedCoext G sig)
              (hs : M.E ⊆ signedCoextGround G),
              (fun f : M.E ↦ w ⟨f.val, hs f.property⟩) ∈ M.binaryCycleSpace := by
            rintro _ rfl _; rwa [signedCoext_binaryCycleSpace]
          exact hgen H₀.cycleMatroid hH₀.symm (fun _ hx ↦ by
            rw [Graph.cycleMatroid_ground, hH₀E] at hx; exact hx)
        have ha_deg := (mem_cycleMatroid_binaryCycleSpace_iff H₀).mp hw_H₀ a
        have hnoneM : none ∈ H₀.cycleMatroid.E := by rw [Graph.cycleMatroid_ground]; exact hnone_mem
        rw [Finset.sum_eq_single ⟨none, hnoneM⟩
          (fun f _ hne ↦ by
            obtain ⟨fx, hfx⟩ := f
            have hf : fx ∈ signedCoextGround G := by
              rw [← hH₀E, ← Graph.cycleMatroid_ground]; exact hfx
            cases fx with
            | none => exact (hne rfl).elim
            | some e =>
              rw [signedCoextGround_def] at hf
              obtain ⟨e', he', hEq⟩ := hf.resolve_left (Option.some_ne_none e)
              have heG : e ∈ E(G) := Option.some.inj hEq ▸ he'
              have h0 : graphIncVec H₀ (some e) a = 0 := by
                by_contra hn
                exact (hinc_H₁ e heG fun hi ↦ ha_not ⟨hi.vertex_mem, e, heG, hi⟩).1
                  (graphIncVec_eq_one_iff.mp (zmod2_ne_zero_iff.mp hn)).1
              rw [h0, mul_zero])
          (fun h ↦ (h (Finset.mem_univ _)).elim)] at ha_deg
        rw [graphIncVec_of_isLink hab a] at ha_deg
        simp only [hab_ne, ↓reduceIte, add_zero, mul_one] at ha_deg
        exact ha_deg
      let v : V(G) := φ.symm ⟨a, ha_mem⟩
      refine ⟨v.val, v.property, ?_⟩
      let _ : Fintype (G.deleteVerts {v.val}).cycleMatroid.E := Fintype.ofFinite _
      rw [isBalanced_iff]; intro z hz
      have hz_deg := (mem_cycleMatroid_binaryCycleSpace_iff (G.deleteVerts {v.val})).mp hz
      let w : H₀.cycleMatroid.E → ZMod 2 := fun f ↦
        match f.val with
        | none => 0
        | some e => if h : e ∈ (G.deleteVerts {v.val}).cycleMatroid.E then z ⟨e, h⟩ else 0
      have hw_H₀ : w ∈ H₀.cycleMatroid.binaryCycleSpace := by
        rw [mem_cycleMatroid_binaryCycleSpace_iff H₀]
        intro x
        have hnot_ab : ∀ (e : β) (he : e ∈ (G.deleteVerts {v.val}).cycleMatroid.E),
            ¬ H₀.Inc (some e) a ∧ ¬ H₀.Inc (some e) b := fun e he ↦ by
          have heD : e ∈ E(G.deleteVerts {v.val}) := by rw [← Graph.cycleMatroid_ground]; exact he
          obtain ⟨p, q, hpq⟩ := (G.deleteVerts {v.val}).exists_isLink_of_mem_edgeSet heD
          have ⟨hpqG, hpv, hqv⟩ := (G.deleteVerts_isLink {v.val}).mp hpq
          refine hinc_H₁ e hpqG.edge_mem fun ⟨u, hu⟩ ↦ ?_
          have hφv : (φ v).val = a := congr_arg Subtype.val (φ.apply_symm_apply ⟨a, ha_mem⟩)
          have huV : u ∈ V(H₂) := ⟨hu.symm.left_mem, e, hpqG.edge_mem, hu.symm.inc_left⟩
          have hlink := (hφ e v (φ.symm ⟨u, huV⟩)).mpr (by
            rw [hφv, congr_arg Subtype.val (φ.apply_symm_apply ⟨u, huV⟩)]; exact hu)
          exact (hlink.inc_left.eq_or_eq_of_isLink hpqG).elim
            (fun h ↦ hpv h.symm) (fun h ↦ hqv h.symm)
        by_cases hxab : x = a ∨ x = b
        · refine Finset.sum_eq_zero fun ⟨fx, _⟩ _ ↦ ?_
          cases fx with
          | none => simp [w]
          | some e =>
            by_cases he : e ∈ (G.deleteVerts {v.val}).cycleMatroid.E
            · have h0 : graphIncVec H₀ (some e) x = 0 := by
                by_contra hn
                have hi := (graphIncVec_eq_one_iff.mp (zmod2_ne_zero_iff.mp hn)).1
                exact hxab.elim (fun h ↦ (hnot_ab e he).1 (h ▸ hi))
                  (fun h ↦ (hnot_ab e he).2 (h ▸ hi))
              rw [h0, mul_zero]
            · simp only [w, he, ↓reduceDIte, zero_mul]
        · push Not at hxab; obtain ⟨hxa, hxb⟩ := hxab
          by_cases hxV : x ∈ V(H₂)
          · let u : V(G) := φ.symm ⟨x, hxV⟩
            rw [← hz_deg u.val, ← Finset.sum_filter_add_sum_filter_not Finset.univ
              (fun f : H₀.cycleMatroid.E ↦ ∃ e ∈ (G.deleteVerts {v.val}).cycleMatroid.E,
                f.val = some e)]
            have h0 : ∑ f ∈ Finset.univ.filter (fun f : H₀.cycleMatroid.E ↦
                ¬ ∃ e ∈ (G.deleteVerts {v.val}).cycleMatroid.E, f.val = some e),
                w f * graphIncVec H₀ f.val x = 0 :=
              Finset.sum_eq_zero fun ⟨fx, hfx⟩ hf ↦ by
                have hnot := (Finset.mem_filter.mp hf).2
                cases fx with
                | none => simp [w]
                | some e =>
                  have he : e ∉ (G.deleteVerts {v.val}).cycleMatroid.E := fun h ↦ hnot ⟨e, h, rfl⟩
                  simp only [w, he, ↓reduceDIte, zero_mul]
            rw [h0, add_zero]
            refine Finset.sum_bij (fun f hf ↦ by
                have h := (Finset.mem_filter.mp hf).2
                exact ⟨Option.get f.val (by obtain ⟨e, -, hEq⟩ := h; rw [hEq]; rfl),
                  by obtain ⟨e, he, hEq⟩ := h; simpa [hEq] using he⟩)
              (fun _ _ ↦ Finset.mem_univ _)
              (fun f₁ hf₁ f₂ hf₂ hEq ↦ by
                obtain ⟨e₁, -, h1⟩ := (Finset.mem_filter.mp hf₁).2
                obtain ⟨e₂, -, h2⟩ := (Finset.mem_filter.mp hf₂).2
                apply Subtype.ext; rw [h1, h2]; simpa [h1, h2] using Subtype.mk.inj hEq)
              (fun e _ ↦ ⟨⟨some e.val, by
                  rw [Graph.cycleMatroid_ground, hH₀E]
                  exact mem_insert_of_mem none ⟨e.val,
                    G.deleteVerts_le.edgeSet_mono
                        (by rw [← Graph.cycleMatroid_ground]; exact e.property),
                    rfl⟩⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.val, e.property, rfl⟩, Subtype.ext rfl⟩)
              fun f hf ↦ by
                obtain ⟨e, he, hf1⟩ := (Finset.mem_filter.mp hf).2
                have hwf : w f = z ⟨e, he⟩ := by
                  dsimp only [w]; rw [hf1]; simp only [he, ↓reduceDIte]
                have hget : (⟨Option.get f.val (by
                    obtain ⟨e', -, hEq⟩ := (Finset.mem_filter.mp hf).2; rw [hEq]; rfl),
                    by obtain ⟨e', he', hEq⟩ := (Finset.mem_filter.mp hf).2
                       simpa [hEq] using he'⟩ :
                    (G.deleteVerts {v.val}).cycleMatroid.E) = ⟨e, he⟩ := by
                  apply Subtype.ext; simp [hf1]
                rw [hwf, hget, hf1]; congr 1
                have heH₁ : some e ∈ E(H₀) \ {none} := ⟨by
                  rw [hH₀E]; exact mem_insert_of_mem none
                    ⟨e, G.deleteVerts_le.edgeSet_mono
                      (by rw [← Graph.cycleMatroid_ground]; exact he), rfl⟩,
                  Option.some_ne_none e⟩
                have hinc1 : graphIncVec H₁ (some e) x = graphIncVec H₀ (some e) x :=
                  graphIncVec_contractEdge_of_ne H₀ heH₁ hxa hxb
                rw [← hinc1]
                have heD : e ∈ E(G.deleteVerts {v.val}) := by
                  rw [← Graph.cycleMatroid_ground]; exact he
                obtain ⟨p, q, hpq⟩ := (G.deleteVerts {v.val}).exists_isLink_of_mem_edgeSet heD
                have hpqG := ((G.deleteVerts_isLink {v.val}).mp hpq).1
                have hlink2 : H₂.IsLink e (φ ⟨p, hpqG.left_mem⟩).val (φ ⟨q, hpqG.right_mem⟩).val :=
                  (hφ e ⟨p, hpqG.left_mem⟩ ⟨q, hpqG.right_mem⟩).mp hpqG
                rw [graphIncVec_of_isLink (G := H₁) hlink2 x, graphIncVec_of_isLink hpq u.val]
                have hφu : (φ u).val = x := congr_arg Subtype.val (φ.apply_symm_apply ⟨x, hxV⟩)
                have heq_p : x = (φ ⟨p, hpqG.left_mem⟩).val ↔ u.val = p := by
                  rw [← hφu]
                  exact ⟨fun h ↦ congr_arg Subtype.val (φ.injective (Subtype.ext h)),
                    fun h ↦ congr_arg (fun t : V(G) ↦ (φ t).val) (Subtype.ext h)⟩
                have heq_q : x = (φ ⟨q, hpqG.right_mem⟩).val ↔ u.val = q := by
                  rw [← hφu]
                  exact ⟨fun h ↦ congr_arg Subtype.val (φ.injective (Subtype.ext h)),
                    fun h ↦ congr_arg (fun t : V(G) ↦ (φ t).val) (Subtype.ext h)⟩
                simp [heq_p, heq_q]
          · refine Finset.sum_eq_zero fun ⟨fx, _⟩ _ ↦ ?_
            cases fx with
            | none => simp [w]
            | some e =>
              by_cases he : e ∈ (G.deleteVerts {v.val}).cycleMatroid.E
              · have heH₁ : some e ∈ E(H₀) \ {none} := ⟨by
                  rw [hH₀E]; exact mem_insert_of_mem none
                    ⟨e, G.deleteVerts_le.edgeSet_mono
                      (by rw [← Graph.cycleMatroid_ground]; exact he), rfl⟩,
                  Option.some_ne_none e⟩
                have hinc1 : graphIncVec H₁ (some e) x = graphIncVec H₀ (some e) x :=
                  graphIncVec_contractEdge_of_ne H₀ heH₁ hxa hxb
                have h0 : graphIncVec H₁ (some e) x = 0 := by
                  by_contra hn
                  have hi := (graphIncVec_eq_one_iff.mp (zmod2_ne_zero_iff.mp hn)).1
                  exact hxV ⟨hi.vertex_mem, e,
                    G.deleteVerts_le.edgeSet_mono (by rw [← Graph.cycleMatroid_ground]; exact he),
                    hi⟩
                rw [← hinc1, h0, mul_zero]
              · simp only [w, he, ↓reduceDIte, zero_mul]
      have hw_sc : (fun f : signedCoextGround G ↦
          w ⟨f.val, by rw [Graph.cycleMatroid_ground, hH₀E]; exact f.property⟩) ∈
          signedCoextSpace G sig := by
        have hgen : ∀ (M : Matroid (Option β)) (hM : M = signedCoext G sig)
            (hs : signedCoextGround G ⊆ M.E) (w' : M.E → ZMod 2),
            w' ∈ M.binaryCycleSpace →
            (fun f : signedCoextGround G ↦ w' ⟨f.val, hs f.property⟩) ∈ signedCoextSpace G sig := by
          rintro _ rfl _ w' hw'; rwa [signedCoext_binaryCycleSpace] at hw'
        exact hgen H₀.cycleMatroid hH₀.symm (fun _ hx ↦ by
          rw [Graph.cycleMatroid_ground, hH₀E]; exact hx) w hw_H₀
      have h2 := ((mem_signedCoextSpace_iff G sig).mp hw_sc).2
      have hnone0 : w ⟨none, by rw [Graph.cycleMatroid_ground]; exact hnone_mem⟩ = 0 := rfl
      rw [hnone0, ← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun e : G.cycleMatroid.E ↦ e.val ∈ (G.deleteVerts {v.val}).cycleMatroid.E)] at h2
      have h0 : ∑ e ∈ Finset.univ.filter
          (fun e : G.cycleMatroid.E ↦ ¬ e.val ∈ (G.deleteVerts {v.val}).cycleMatroid.E),
          (if e.val ∈ sig then w ⟨some e.val, by
            rw [Graph.cycleMatroid_ground, hH₀E]; exact mem_signedCoextGround_some e⟩ else 0) = 0 :=
        Finset.sum_eq_zero fun e he ↦ by
          have hnot := (Finset.mem_filter.mp he).2
          simp only [w, hnot, ↓reduceDIte, ite_self]
      rw [h0, add_zero] at h2
      refine Eq.trans ?_ h2.symm
      symm
      refine Finset.sum_bij (fun e he ↦ ⟨e.val, (Finset.mem_filter.mp he).2⟩)
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
        (fun e _ ↦ ⟨⟨e.val, by
            rw [Graph.cycleMatroid_ground]
            exact G.deleteVerts_le.edgeSet_mono
                (by rw [← Graph.cycleMatroid_ground]; exact e.property)⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.property⟩, Subtype.ext rfl⟩)
        fun e he ↦ by
          have heD := (Finset.mem_filter.mp he).2
          simp only [w, heD, ↓reduceDIte]
  · rintro ⟨v, hv, hbal⟩
    have : Finite V(G.deleteVerts {v}) :=
      ((Set.toFinite V(G)).subset
        (by rw [Graph.vertexSet_deleteVerts]; exact sdiff_subset)).to_subtype
    obtain ⟨U, hUV, hEq⟩ := (isBalanced_iff_exists_edgeCut (G.deleteVerts {v}) sig).mp hbal
    rw [Graph.vertexSet_deleteVerts] at hUV
    rw [← signedCoext_switchSet G sig U]
    refine signedCoext_isGraphic_of_inc_sig hv fun e he heS ↦ ?_
    by_contra hnot
    obtain ⟨a, b, hab⟩ := G.exists_isLink_of_mem_edgeSet he
    have hav : a ≠ v := fun h ↦ hnot (h ▸ hab.inc_left)
    have hbv : b ≠ v := fun h ↦ hnot (h ▸ hab.inc_right)
    have habD : (G.deleteVerts {v}).IsLink e a b := (G.deleteVerts_isLink {v}).mpr ⟨hab, hav, hbv⟩
    have hcut_iff : e ∈ G.edgeCut U ↔ e ∈ (G.deleteVerts {v}).edgeCut U := by
      simp only [Graph.mem_edgeCut_iff]
      refine ⟨fun ⟨x, y, hxy, hxU, hyU⟩ ↦ ?_,
        fun ⟨x, y, hxy, hxU, hyU⟩ ↦ ⟨x, y, ((G.deleteVerts_isLink {v}).mp hxy).1, hxU, hyU⟩⟩
      rcases hxy.eq_and_eq_or_eq_and_eq hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨x, y, habD, hxU, hyU⟩
      · exact ⟨x, y, habD.symm, hxU, hyU⟩
    have hmem_iff : e ∈ sig ↔ e ∈ G.edgeCut U := by
      rw [hcut_iff, ← hEq]; exact ⟨fun h ↦ ⟨h, habD.edge_mem⟩, And.left⟩
    rw [mem_switchSet_iff] at heS
    simp only [mem_symmDiff, hmem_iff] at heS
    tauto

end BlockingVertex

end Matroid
