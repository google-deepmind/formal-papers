/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.BinaryWheels
public import PaperLib.Combinatorics.StructuralDecomposition.GraftMinor
public import PaperLib.Combinatorics.StructuralDecomposition.OddK4Minor
public import PaperLib.Combinatorics.StructuralDecomposition.SignedCycleMinor
public import PaperLib.Combinatorics.StructuralDecomposition.TwoSumSplit

/-!
# Proof of Tutte's Excluded-Minor Theorem for Graphic Matroids

This module assembles Gerards's (1989) proof of Tutte's excluded-minor theorem for graphic
matroids from the five structural pillars proved in this directory:

1. **Reduction to `3`-connectivity (`TwoSumSplit`)**: every minor-minimal non-graphic finite
   binary matroid `M` is `3`-connected with `4 ≤ M.E.ncard` (in fact `5 ≤ M.E.ncard`, since the
   unique `3`-connected `4`-element matroid is `U_{2,4}`, which is not binary).
2. **Binary Wheels (`BinaryWheels`)**: every finite `3`-connected non-graphic binary matroid `M`
   with `4 ≤ M.E.ncard` has an element `e₀ ∈ M.E` such that `M ＼ {e₀}` or `M ／ {e₀}` is
   `3`-connected.
3. **Case A (`GraftMinor`)**: if `(M ＼ {e₀}).ThreeConnected` and `(M ＼ {e₀}).IsGraphic`, then
   `M` contains an isomorphic minor `F₇` or `M*(K_{3,3})`.
4. **Case B (`OddK4Minor` & `SignedCycleMinor`)**: if `(M ／ {e₀}).ThreeConnected` and every
   proper minor of `M` is graphic, then `M` is a signed coextension of a `3`-connected simple
   graph `G` on at least `4` vertices, yielding an isomorphic minor `F₇*` or `M*(K₅)`.

## Main declarations

- `Matroid.exists_fanoDual_or_bondK5_of_contract_threeConnected_graphic`: Case B assembly.
- `Matroid.isGraphic_of_not_hasIsoMinor_excluded_binary`: every finite binary matroid avoiding
  `F₇`, `F₇*`, `M*(K₅)`, and `M*(K_{3,3})` as isomorphic minors is graphic.
-/

@[expose] public section

open Set
open scoped Graph Matroid

namespace Matroid

section TutteGraphicAssembly

universe u

private lemma iso_exists_isMinor_isIso {α β : Type*} {M : Matroid α} {N : Matroid β}
    (e : M.Iso N) {M' : Matroid α} (hM' : M' ≤m M) :
    ∃ N' : Matroid β, N' ≤m N ∧ M'.IsIso N' := by
  obtain ⟨C, D, hC, hD, hCD, rfl⟩ := hM'.exists_eq_contract_delete_disjoint
  let eC := e.contract hC
  have hD' : D ⊆ (M ／ C).E := by
    rw [contract_ground]; exact subset_sdiff.mpr ⟨hD, hCD.symm⟩
  exact ⟨N ／ e.image C ＼ eC.image D, contract_delete_isMinor _ _ _, ⟨eC.delete hD'⟩⟩

private lemma exists_isMinor_isIso_of_isIso {α β γ : Type*} {M : Matroid α} {N : Matroid β}
    {P : Matroid γ} (hMN : M.IsIso N) (hNP : ∃ N' : Matroid β, N' ≤m N ∧ N'.IsIso P) :
    ∃ M' : Matroid α, M' ≤m M ∧ M'.IsIso P := by
  obtain ⟨e⟩ := hMN
  obtain ⟨N', hN', hIso⟩ := hNP
  obtain ⟨M', hM', hN'M'⟩ := iso_exists_isMinor_isIso e.symm hN'
  exact ⟨M', hM', hN'M'.symm.trans hIso⟩

private lemma exists_isMinor_isIso_of_isMinor {α γ : Type*} {M₁ M₂ : Matroid α}
    {P : Matroid γ} (h12 : M₁ ≤m M₂) (h1P : ∃ N : Matroid α, N ≤m M₁ ∧ N.IsIso P) :
    ∃ N : Matroid α, N ≤m M₂ ∧ N.IsIso P :=
  let ⟨N, hN, hIso⟩ := h1P
  ⟨N, hN.trans h12, hIso⟩

private lemma five_le_ncard_of_threeConnected_isBinary {α : Type*} {M : Matroid α} [M.Finite]
    (hbin : M.IsBinary) (h3 : M.ThreeConnected) (h4 : 4 ≤ M.E.ncard) : 5 ≤ M.E.ncard := by
  classical
  by_contra hlt
  have hcard : M.E.ncard = 4 := by omega
  have hind_le2 : ∀ I ⊆ M.E, I.ncard ≤ 2 → M.Indep I := fun I hIE hI2 ↦ by
    by_contra hni
    obtain ⟨C, hCI, hC⟩ := (dep_iff.mpr ⟨hni, hIE⟩).exists_isCircuit_subset
    have hC3 : 3 ≤ C.ncard := h3.three_le_ncard_isCircuit h4 hC
    have hCle : C.ncard ≤ I.ncard := Set.ncard_le_ncard hCI (M.ground_finite.subset hIE)
    omega
  have hcoind_le2 : ∀ I ⊆ M.E, I.ncard ≤ 2 → M✶.Indep I := fun I hIE hI2 ↦ by
    by_contra hni
    obtain ⟨D, hDI, hD⟩ :=
      (dep_iff.mpr ⟨hni, by rwa [dual_ground]⟩ : M✶.Dep I).exists_isCircuit_subset
    have hD3 : 3 ≤ D.ncard := h3.three_le_ncard_isCocircuit h4 hD
    have hDle : D.ncard ≤ I.ncard := Set.ncard_le_ncard hDI (M.ground_finite.subset hIE)
    omega
  obtain ⟨a, ha⟩ := (Set.ncard_pos M.ground_finite).mp (by omega : 0 < M.E.ncard)
  have hc1 : (M.E \ {a}).ncard = 3 := by
    have := Set.ncard_sdiff_singleton_add_one ha M.ground_finite
    omega
  obtain ⟨b, hb⟩ := (Set.ncard_pos M.ground_finite.sdiff).mp (by omega : 0 < (M.E \ {a}).ncard)
  let J : Set α := {a, b}
  have hJE : J ⊆ M.E := insert_subset ha (singleton_subset_iff.mpr hb.1)
  have hJ2 : J.ncard = 2 := Set.ncard_pair (Ne.symm hb.2)
  have hJ_ind : M.Indep J := hind_le2 J hJE (by omega)
  have hJ_coind : M✶.Indep (M.E \ J) := hcoind_le2 (M.E \ J) Set.sdiff_subset (by
    have hsum := Set.ncard_sdiff_add_ncard_of_subset hJE M.ground_finite
    omega)
  obtain ⟨B₀, hB₀, hdisj⟩ := (dual_indep_iff_exists Set.sdiff_subset).mp hJ_coind
  have hB₀J : B₀ ⊆ J := fun x hx ↦ by
    by_contra hxJ
    exact disjoint_left.mp hdisj ⟨hB₀.subset_ground hx, hxJ⟩ hx
  obtain ⟨B₁, hB₁, hJB₁⟩ := hJ_ind.exists_isBase_superset
  have hB₀B₁ : B₀ = B₁ := hB₀.eq_of_subset_indep hB₁.indep (hB₀J.trans hJB₁)
  have hJ_base : M.IsBase J := by
    have hEq : J = B₀ := Subset.antisymm (hB₀B₁ ▸ hJB₁) hB₀J
    rwa [hEq]
  have hJ_encard : J.encard = 2 := by
    rw [← Nat.cast_ofNat, ← hJ2, Set.ncard_def,
      ENat.natCast_toNat (M.ground_finite.subset hJE).encard_lt_top.ne]
  have hind_iff : ∀ I ⊆ M.E, M.Indep I ↔ I.encard ≤ 2 := fun I hIE ↦ by
    constructor
    · intro hI
      obtain ⟨B, hB, hIB⟩ := hI.exists_isBase_superset
      calc I.encard ≤ B.encard := encard_le_encard hIB
        _ = M.eRank := hB.encard_eq_eRank
        _ = J.encard := hJ_base.encard_eq_eRank.symm
        _ = 2 := hJ_encard
    · intro hle
      exact hind_le2 I hIE (by rw [Set.ncard_def]; exact ENat.toNat_le_of_le_natCast hle)
  have : Finite M.E := M.ground_finite.to_subtype
  let eFin : M.E ≃ Fin 4 := Finite.equivFinOfCardEq (by rwa [Nat.card_coe_set_eq])
  let e : M.E ≃ (unif 2 4).E := eFin.trans (Equiv.Set.univ (Fin 4)).symm
  have hiso : M.IsIso (unif 2 4) := ⟨Iso.ofForallIndep e fun I ↦ by
    rw [hind_iff _ (Subtype.coe_image_subset M.E I), unif_indep_iff]
    have hcard_eq : ((↑) '' I : Set α).encard = ((↑) '' (e '' I) : Set (Fin 4)).encard := by
      rw [Subtype.val_injective.encard_image, Subtype.val_injective.encard_image,
        e.injective.encard_image]
    simp [hcard_eq]⟩
  exact not_isBinary_unif_two_four (hiso.isRepresentableOver_iff.mp hbin)

/-- **Case B of Gerards's Excluded-Minor Proof**: every minor-minimal non-graphic `3`-connected
finite binary matroid `M` on at least `5` elements admitting an element `e₀ ∈ M.E` whose
contraction `M ／ {e₀}` is `3`-connected contains an isomorphic minor `M*(K₅)` or `F₇*`. -/
theorem exists_fanoDual_or_bondK5_of_contract_threeConnected_graphic {α : Type u}
    {M : Matroid α} [M.Finite] (hbin : M.IsBinary) (h3 : M.ThreeConnected)
    (h5 : 5 ≤ M.E.ncard) (hng : ¬ M.IsGraphic)
    (hmin : ∀ N : Matroid α, N ≤m M → N.E.ncard < M.E.ncard → N.IsGraphic)
    {e₀ : α} (he₀ : e₀ ∈ M.E) (h3c : (M ／ {e₀}).ThreeConnected) :
    (∃ M' : Matroid α, M' ≤m M ∧
      M'.IsIso (Graph.ofSimpleGraph (SimpleGraph.completeGraph (Fin 5))).cycleMatroid✶) ∨
      (∃ M' : Matroid α, M' ≤m M ∧ M'.IsIso fanoMatroid✶) := by
  have hcard_c : (M ／ {e₀}).E.ncard + 1 = M.E.ncard := by
    rw [contract_ground]
    exact Set.ncard_sdiff_singleton_add_one he₀ M.ground_finite
  have h4c : 4 ≤ (M ／ {e₀}).E.ncard := by omega
  have hgr : (M ／ {e₀}).IsGraphic :=
    hmin (M ／ {e₀}) (by simpa using contract_delete_isMinor M {e₀} ∅) (by omega)
  obtain ⟨G, hVfin, hEfin, hG3, hEqG⟩ :=
    exists_isThreeConnSimple_of_threeConnected_isGraphic h3c hgr h4c
  have hnl : ¬ M.IsLoop e₀ := h3.not_isLoop (by omega)
  obtain ⟨sig, hMiso⟩ := exists_signedCoext_iso_of_contract_eq_cycleMatroid hbin he₀ hnl hEqG
  have hngS : ¬ (signedCoext G sig).IsGraphic := fun h ↦ hng (hMiso.isGraphic_iff.mpr h)
  have hV4_le : 4 ≤ V(G).ncard := hG3.four_le_ncard_vertexSet
  by_cases hV4 : V(G).ncard = 4
  · exact Or.inr (exists_isMinor_isIso_of_isIso hMiso (exists_fanoDual_of_four_verts hG3 hV4 hngS))
  · have hV5 : 5 ≤ V(G).ncard := by omega
    have hminS : ∀ f ∈ E(G), ((signedCoext G sig) ／ {some f}).IsGraphic := fun f hf ↦ by
      obtain ⟨eIso⟩ := hMiso
      have hsf : some f ∈ (signedCoext G sig).E := by
        rw [signedCoext_ground, signedCoextGround_def]
        exact mem_insert_of_mem _ ⟨f, hf, rfl⟩
      let x : M.E := eIso.symm.toEquiv ⟨some f, hsf⟩
      have hsub : ({some f} : Set (Option α)) ⊆ (signedCoext G sig).E :=
        singleton_subset_iff.mpr hsf
      have himg : eIso.symm.image {some f} = {x.val} := by
        ext y
        simp only [Iso.image_def, mem_image, mem_preimage, mem_singleton_iff, Subtype.exists]
        constructor
        · rintro ⟨a, ha, ⟨b, hb, rfl, hEq⟩, rfl⟩
          exact congr_arg Subtype.val hEq.symm
        · rintro rfl
          exact ⟨x.val, x.property, ⟨some f, hsf, rfl, rfl⟩, rfl⟩
      have hisoC : ((signedCoext G sig) ／ {some f}).IsIso (M ／ {x.val}) := by
        rw [← himg]; exact ⟨eIso.symm.contract hsub⟩
      have hlt : (M ／ {x.val}).E.ncard < M.E.ncard := by
        rw [contract_ground]
        have := Set.ncard_sdiff_singleton_add_one x.property M.ground_finite
        omega
      have hgrC : (M ／ {x.val}).IsGraphic :=
        hmin (M ／ {x.val}) (by simpa using contract_delete_isMinor M {x.val} ∅) hlt
      exact hisoC.isGraphic_iff.mpr hgrC
    rcases exists_fanoDual_or_oddCyclePair_of_five_le_verts hG3 hV5 hngS hminS with
      hF7d | ⟨sig', hEqS, ⟨P⟩⟩
    · exact Or.inr (exists_isMinor_isIso_of_isIso hMiso hF7d)
    · rcases P.hasIsoMinor_bondK5_or_fanoDual hG3 with hK5 | hF7d
      · rw [hEqS] at hK5
        exact Or.inl (exists_isMinor_isIso_of_isIso hMiso hK5)
      · rw [hEqS] at hF7d
        exact Or.inr (exists_isMinor_isIso_of_isIso hMiso hF7d)

/-- **Tutte's Excluded-Minor Theorem for Binary Graphic Matroids**: every finite binary matroid
avoiding `F₇`, `F₇*`, `M*(K₅)`, and `M*(K_{3,3})` as isomorphic minors is graphic. -/
theorem isGraphic_of_not_hasIsoMinor_excluded_binary {α : Type u} {M : Matroid α} [M.Finite]
    (hbin : M.IsBinary)
    (hf : ¬ ∃ M' : Matroid α, M' ≤m M ∧ M'.IsIso fanoMatroid)
    (hfd : ¬ ∃ M' : Matroid α, M' ≤m M ∧ M'.IsIso fanoMatroid✶)
    (hk5 : ¬ ∃ M' : Matroid α, M' ≤m M ∧
      M'.IsIso (Graph.ofSimpleGraph (SimpleGraph.completeGraph (Fin 5))).cycleMatroid✶)
    (hk33 : ¬ ∃ M' : Matroid α, M' ≤m M ∧
      M'.IsIso (Graph.ofSimpleGraph (completeBipartiteGraph (Fin 3) (Fin 3))).cycleMatroid✶) :
    M.IsGraphic := by
  generalize hn : M.E.ncard = n
  induction n using Nat.strong_induction_on generalizing M with
  | _ n ih =>
    by_contra hng
    have hmin : ∀ N : Matroid α, N ≤m M → N.E.ncard < M.E.ncard → N.IsGraphic :=
      fun N hNM hlt ↦ by
        let _ : N.Finite := ⟨M.ground_finite.subset hNM.subset⟩
        exact ih N.E.ncard (hn ▸ hlt) (hbin.minor hNM)
          (fun h ↦ hf (exists_isMinor_isIso_of_isMinor hNM h))
          (fun h ↦ hfd (exists_isMinor_isIso_of_isMinor hNM h))
          (fun h ↦ hk5 (exists_isMinor_isIso_of_isMinor hNM h))
          (fun h ↦ hk33 (exists_isMinor_isIso_of_isMinor hNM h)) rfl
    obtain ⟨h3, h4⟩ := threeConnected_of_minimal_not_isGraphic hbin hng hmin
    have h5 := five_le_ncard_of_threeConnected_isBinary hbin h3 h4
    obtain ⟨e₀, he₀, hdel | hcon⟩ :=
      h3.exists_delete_or_contract_threeConnected_of_not_isGraphic hbin h4 hng
    · have hlt : (M ＼ {e₀}).E.ncard < M.E.ncard := by
        rw [delete_ground]
        have := Set.ncard_sdiff_singleton_add_one he₀ M.ground_finite
        omega
      have hgr := hmin (M ＼ {e₀}) (by simpa using contract_delete_isMinor M ∅ {e₀}) hlt
      rcases exists_fano_or_bondK33_of_delete_threeConnected_graphic hbin h3 hng he₀ hdel hgr
        with h | h
      · exact hf h
      · exact hk33 h
    · rcases exists_fanoDual_or_bondK5_of_contract_threeConnected_graphic
          hbin h3 h5 hng hmin he₀ hcon with h | h
      · exact hk5 h
      · exact hfd h

end TutteGraphicAssembly

end Matroid
