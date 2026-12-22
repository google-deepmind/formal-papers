/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.SimplicialComplex.Pseudomanifold
public import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Basic

import TauCeti.Order.Chain

/-!
# Barycentric Subdivision of Combinatorial Pseudomanifolds

Purity, weak and closed weak pseudomanifold structure, and strong ridge-gallery connectivity of
first barycentric subdivisions of combinatorial $d$-pseudomanifolds
(`PreAbstractSimplicialComplex` and `AbstractSimplicialComplex`), proved unconditionally under
standard Lean axioms for all $d \in \mathbb{N}$.

## Main results

* `PreAbstractSimplicialComplex.IsPure.barycentricSubdivision`: purity of dimension $d$ is
  preserved under first barycentric subdivision.
* `PreAbstractSimplicialComplex.IsWeakPseudomanifold.barycentricSubdivision`: weak
  $d$-pseudomanifold structure is preserved under first barycentric subdivision.
* `PreAbstractSimplicialComplex.IsClosedWeakPseudomanifold.barycentricSubdivision`: closed weak
  $d$-pseudomanifold structure is preserved under first barycentric subdivision.
* `PreAbstractSimplicialComplex.IsPseudomanifold.barycentricSubdivision`: strong
  $d$-pseudomanifold structure (ridge-gallery connectivity) is preserved under first barycentric
  subdivision.
* `AbstractSimplicialComplex.IsWeakPseudomanifold.barycentricSubdivision`,
  `AbstractSimplicialComplex.IsClosedWeakPseudomanifold.barycentricSubdivision`,
  `AbstractSimplicialComplex.IsPseudomanifold.barycentricSubdivision`: lifts to
  `AbstractSimplicialComplex`.

## References

* J. R. Munkres, *Elements of Algebraic Topology*, CRC Press, 2018,
  `doi:10.1201/9780429493911`.
* C. P. Rourke and B. J. Sanderson, *Introduction to Piecewise-Linear Topology*, Springer-Verlag,
  Berlin, 1972, `doi:10.1007/978-3-642-81735-9`.
* E. H. Spanier, *Algebraic Topology*, Springer-Verlag, New York, 1981,
  `doi:10.1007/978-1-4684-9322-1`.
* Sajal Mukherjee, Pritam Chandra Pramanik, *Combinatorial degree version of a generalized
  $\mathbb{Z}_p$-Tucker's lemma with a combinatorial proof*, arXiv:2511.10319 (2025) (source
  licensed under CC BY 4.0).

## Tags

simplicial complex, barycentric subdivision, pseudomanifold, flag complex, ridge gallery
-/

public section

open Finset Set

namespace PreAbstractSimplicialComplex

section PseudomanifoldSubdivision

variable {ι : Type*}

private lemma card_subtype_eq {α : Type*} (F : Finset α) (p : α → Prop) [DecidablePred p]
    (hp : ∀ s ∈ F, p s) : (F.subtype p).card = F.card :=
  Finset.card_bij (fun ω _ ↦ ω.val) (fun _ hω ↦ Finset.mem_subtype.mp hω)
    (fun _ _ _ _ h ↦ Subtype.ext h) (fun s hs ↦ ⟨⟨s, hp s hs⟩, Finset.mem_subtype.mpr hs, rfl⟩)

private lemma injOn_card_of_isChain_subset {C : Finset (Finset ι)}
    (hC : IsChain (· ⊆ ·) (↑C : Set (Finset ι))) :
    Set.InjOn Finset.card (C : Set (Finset ι)) := fun _ ha _ hb hab ↦ by
  rcases hC.total ha hb with h | h
  · exact Finset.eq_of_subset_of_card_le h hab.ge
  · exact (Finset.eq_of_subset_of_card_le h hab.le).symm

private lemma card_le_of_isChain_subset {τ : Finset ι} {d : ℕ} (hτ : τ.card = d + 1)
    {C : Finset (Finset ι)} (hCchain : IsChain (· ⊆ ·) (↑C : Set (Finset ι)))
    (hCsub : ∀ σ ∈ C, σ.Nonempty ∧ σ ⊆ τ) :
    C.image Finset.card ⊆ Finset.Icc 1 (d + 1) ∧ C.card ≤ d + 1 := by
  classical
  have hmaps : C.image Finset.card ⊆ Finset.Icc 1 (d + 1) := fun k hk ↦ by
    obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hk
    exact Finset.mem_Icc.mpr
      ⟨Finset.card_pos.mpr (hCsub σ hσ).1, hτ ▸ Finset.card_le_card (hCsub σ hσ).2⟩
  have hle : C.card ≤ d + 1 := by
    calc C.card = (C.image Finset.card).card :=
        (Finset.card_image_of_injOn (injOn_card_of_isChain_subset hCchain)).symm
      _ ≤ (Finset.Icc 1 (d + 1)).card := Finset.card_le_card hmaps
      _ = d + 1 := by simp
  exact ⟨hmaps, hle⟩

private lemma face_subset_of_chain_card_le {K : _root_.PreAbstractSimplicialComplex ι}
    {ρ : Finset (TauCeti.SetLike.Face K)}
    (hρ : IsChain (· ≤ ·) (↑ρ : Set (TauCeti.SetLike.Face K)))
    {σ₁ σ₂ : TauCeti.SetLike.Face K} (h1 : σ₁ ∈ ρ) (h2 : σ₂ ∈ ρ)
    (hcard : σ₁.val.card ≤ σ₂.val.card) : σ₁.val ⊆ σ₂.val := by
  rcases hρ.total h1 h2 with h | h
  · exact h
  · exact (Finset.eq_of_subset_of_card_le h hcard).symm.subset

private lemma barycentric_ridge_missing_card {K : _root_.PreAbstractSimplicialComplex ι}
    {d : ℕ} (hK_pure : K.IsPure d) {ρ : Finset (TauCeti.SetLike.Face K)}
    (hρ : (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
      K).toPreAbstractSimplicialComplex.IsRidge d ρ) :
    ∃ m ∈ Finset.Icc 1 (d + 1),
      (∀ σ ∈ ρ, (σ : Finset ι).card ≠ m) ∧
      (∀ k ∈ Finset.Icc 1 (d + 1), k ≠ m → ∃ σ ∈ ρ, (σ : Finset ι).card = k) := by
  classical
  rw [isRidge_iff] at hρ
  have hρB := hρ.1
  rw [_root_.AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
    TauCeti.PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff] at hρB
  have hinj_card : Set.InjOn (fun σ : TauCeti.SetLike.Face K ↦ σ.val.card) ρ := by
    intro a ha b hb hab
    exact Subtype.ext <| by
      rcases hρB.2.total ha hb with h | h
      · exact Finset.eq_of_subset_of_card_le h hab.ge
      · exact (Finset.eq_of_subset_of_card_le h hab.le).symm
  let cards := ρ.image (fun σ : TauCeti.SetLike.Face K ↦ σ.val.card)
  have hcards_sub : cards ⊆ Finset.Icc 1 (d + 1) := fun k hk ↦ by
    obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hk
    exact Finset.mem_Icc.mpr
      ⟨Finset.card_pos.mpr (K.isRelLowerSet_faces σ.property).1, hK_pure.card_le σ.property⟩
  have hcards_card : cards.card = d := (Finset.card_image_of_injOn hinj_card).trans hρ.2
  have hsdiff_card : (Finset.Icc 1 (d + 1) \ cards).card = 1 := by
    rw [Finset.card_sdiff_of_subset hcards_sub, Nat.card_Icc, hcards_card]
    omega
  obtain ⟨m, hm_eq⟩ := Finset.card_eq_one.mp hsdiff_card
  obtain ⟨hmIcc, hm_not_cards⟩ := Finset.mem_sdiff.mp (hm_eq ▸ Finset.mem_singleton_self m)
  refine ⟨m, hmIcc, fun σ hσ hc ↦ hm_not_cards (Finset.mem_image.mpr ⟨σ, hσ, hc⟩),
    fun k hkIcc hkm ↦ ?_⟩
  have hk_in : k ∈ cards := by
    by_contra hnot
    have hmem : k ∈ Finset.Icc 1 (d + 1) \ cards := Finset.mem_sdiff.mpr ⟨hkIcc, hnot⟩
    rw [hm_eq, Finset.mem_singleton] at hmem
    exact hkm hmem
  exact Finset.mem_image.mp hk_in

private theorem exists_full_chain_of_subset {τ : Finset ι} {d : ℕ} (hτ : τ.card = d + 1) :
    ∀ (m : ℕ) (C : Finset (Finset ι)),
      C.Nonempty → IsChain (· ⊆ ·) (↑C : Set (Finset ι)) →
      (∀ σ ∈ C, σ.Nonempty ∧ σ ⊆ τ) → d + 1 - C.card ≤ m →
      ∃ F : Finset (Finset ι), C ⊆ F ∧ F.card = d + 1 ∧
        IsChain (· ⊆ ·) (↑F : Set (Finset ι)) ∧ ∀ σ ∈ F, σ.Nonempty ∧ σ ⊆ τ := by
  classical
  intro m
  induction m with
  | zero =>
    intro C _hCne hCchain hCsub hm
    obtain ⟨_, hle⟩ := card_le_of_isChain_subset hτ hCchain hCsub
    exact ⟨C, Finset.Subset.rfl, by omega, hCchain, hCsub⟩
  | succ m ih =>
    intro C hCne hCchain hCsub hm
    obtain ⟨hmaps, hle⟩ := card_le_of_isChain_subset hτ hCchain hCsub
    rcases eq_or_lt_of_le hle with hcard_eq | hcard_lt
    · exact ⟨C, Finset.Subset.rfl, hcard_eq, hCchain, hCsub⟩
    · -- Step 1: Pick a missing cardinality `k ∈ [1, d + 1]` and partition `C` around `k`.
      have hssub : C.image Finset.card ⊂ Finset.Icc 1 (d + 1) :=
        Finset.ssubset_iff_subset_ne.mpr ⟨hmaps, fun h ↦ by
          have := congrArg Finset.card h
          rw [Finset.card_image_of_injOn (injOn_card_of_isChain_subset hCchain),
            Nat.card_Icc] at this
          omega⟩
      obtain ⟨k, hkIcc, hk_not⟩ := Finset.exists_of_ssubset hssub
      obtain ⟨hk1, hkd⟩ := Finset.mem_Icc.mp hkIcc
      let C_lo := C.filter fun σ ↦ σ.card < k
      let C_hi := C.filter fun σ ↦ k < σ.card
      have hsplit : ∀ σ ∈ C, σ ∈ C_lo ∨ σ ∈ C_hi := fun σ hσ ↦ by
        have hne : σ.card ≠ k := fun h ↦ hk_not (Finset.mem_image.mpr ⟨σ, hσ, h⟩)
        rcases lt_or_gt_of_ne hne with h | h
        · exact Or.inl (Finset.mem_filter.mpr ⟨hσ, h⟩)
        · exact Or.inr (Finset.mem_filter.mpr ⟨hσ, h⟩)
      -- Step 2: Construct an intermediate face `η ⊆ τ` of cardinality `k` comparable to `C`.
      have hbuild : ∃ η : Finset ι, η.Nonempty ∧ η ⊆ τ ∧ η.card = k ∧
          ∀ σ ∈ C, σ ⊆ η ∨ η ⊆ σ := by
        by_cases hhi : C_hi.Nonempty
        · obtain ⟨σ_hi, hσ_hi, hmin⟩ :=
            (hCchain.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _))).exists_isLeast
              C_hi.finite_toSet hhi
          have hσ_hi_C : σ_hi ∈ C := (Finset.mem_filter.mp hσ_hi).1
          have hk_lt_hi : k < σ_hi.card := (Finset.mem_filter.mp hσ_hi).2
          by_cases hlo : C_lo.Nonempty
          · obtain ⟨σ_lo, hσ_lo, hmax⟩ :=
              (hCchain.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _))).exists_isGreatest
                C_lo.finite_toSet hlo
            have hσ_lo_C : σ_lo ∈ C := (Finset.mem_filter.mp hσ_lo).1
            have hlo_lt_k : σ_lo.card < k := (Finset.mem_filter.mp hσ_lo).2
            have hsub_lohi : σ_lo ⊆ σ_hi := by
              rcases hCchain.total hσ_lo_C hσ_hi_C with h | h
              · exact h
              · have := Finset.card_le_card h; omega
            obtain ⟨η, hloη, hηhi, hηcard⟩ :=
              Finset.exists_subsuperset_card_eq hsub_lohi hlo_lt_k.le hk_lt_hi.le
            refine ⟨η, Finset.card_pos.mp (by omega), hηhi.trans (hCsub σ_hi hσ_hi_C).2,
              hηcard, fun ω hω ↦ ?_⟩
            rcases hsplit ω hω with hω_lo | hω_hi
            · exact Or.inl ((hmax hω_lo).trans hloη)
            · exact Or.inr (hηhi.trans (hmin hω_hi))
          · obtain ⟨η, hηhi, hηcard⟩ := Finset.exists_subset_card_eq (n := k) hk_lt_hi.le
            refine ⟨η, Finset.card_pos.mp (by omega), hηhi.trans (hCsub σ_hi hσ_hi_C).2,
              hηcard, fun ω hω ↦ ?_⟩
            rcases hsplit ω hω with hω_lo | hω_hi
            · exact absurd ⟨ω, hω_lo⟩ hlo
            · exact Or.inr (hηhi.trans (hmin hω_hi))
        · obtain ⟨σ_lo, hσ_lo, hmax⟩ := hCchain.exists_isGreatest C.finite_toSet hCne
          have hlo_lt_k : σ_lo.card < k := by
            rcases hsplit σ_lo hσ_lo with h | h
            · exact (Finset.mem_filter.mp h).2
            · exact absurd ⟨σ_lo, h⟩ hhi
          obtain ⟨η, hloη, hητ, hηcard⟩ := Finset.exists_subsuperset_card_eq
            (hCsub σ_lo hσ_lo).2 hlo_lt_k.le (hτ ▸ hkd)
          exact ⟨η, Finset.card_pos.mp (by omega), hητ, hηcard,
            fun ω hω ↦ Or.inl ((hmax hω).trans hloη)⟩
      -- Step 3: Insert `η` into `C` and recurse with strictly smaller missing-cardinality deficit.
      obtain ⟨η, hηne, hητ, hηcard, hηcmp⟩ := hbuild
      have hη_not_C : η ∉ C := fun h ↦ hk_not (Finset.mem_image.mpr ⟨η, h, hηcard⟩)
      have hchain' : IsChain (· ⊆ ·) (↑(insert η C) : Set (Finset ι)) := by
        intro a ha b hb _
        simp only [Finset.mem_coe, Finset.mem_insert] at ha hb
        rcases ha with rfl | ha <;> rcases hb with rfl | hb
        · exact Or.inl Finset.Subset.rfl
        · exact (hηcmp b hb).symm
        · exact hηcmp a ha
        · exact hCchain.total ha hb
      have hsub' : ∀ σ ∈ insert η C, σ.Nonempty ∧ σ ⊆ τ := fun σ hσ ↦ by
        rcases Finset.mem_insert.mp hσ with rfl | hσ
        · exact ⟨hηne, hητ⟩
        · exact hCsub σ hσ
      have hcard' : (insert η C).card = C.card + 1 := Finset.card_insert_of_notMem hη_not_C
      obtain ⟨F, hCF, hFcard, hFchain, hFsub⟩ :=
        ih (insert η C) (Finset.insert_nonempty η C) hchain' hsub' (by omega)
      exact ⟨F, (Finset.subset_insert η C).trans hCF, hFcard, hFchain, hFsub⟩

/-- The first barycentric subdivision of a pure $d$-complex is pure of dimension $d$. -/
theorem IsPure.barycentricSubdivision {K : _root_.PreAbstractSimplicialComplex ι} {d : ℕ}
    (hK : K.IsPure d) :
    (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
      K).toPreAbstractSimplicialComplex.IsPure d := by
  classical
  refine isPure_iff.mpr fun ρ hρ ↦ ?_
  rw [_root_.AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
    TauCeti.PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff] at hρ
  obtain ⟨σmax, _, hmax⟩ := hρ.2.exists_isGreatest ρ.finite_toSet hρ.1
  obtain ⟨τ, hτK, hστ, hτcard⟩ := hK.exists_coface σmax.property
  let C : Finset (Finset ι) := ρ.image Subtype.val
  have hCne : C.Nonempty := hρ.1.image _
  have hCchain : IsChain (· ⊆ ·) (↑C : Set (Finset ι)) := by
    intro a ha b hb _
    obtain ⟨a', ha', rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨b', hb', rfl⟩ := Finset.mem_image.mp hb
    exact hρ.2.total ha' hb'
  have hCsub : ∀ s ∈ C, s.Nonempty ∧ s ⊆ τ := fun s hs ↦ by
    obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hs
    exact ⟨(K.isRelLowerSet_faces σ.property).1,
      (TauCeti.SetLike.face_le_iff.mp (hmax hσ)).trans hστ⟩
  obtain ⟨F, hCF, hFcard, hFchain, hFsub⟩ :=
    exists_full_chain_of_subset hτcard (d + 1) C hCne hCchain hCsub (Nat.sub_le _ _)
  let facet : Finset (TauCeti.SetLike.Face K) := F.subtype (· ∈ K)
  have hF_in_K : ∀ s ∈ F, s ∈ K := fun s hs ↦
    (K.isRelLowerSet_faces hτK).2 (hFsub s hs).2 (hFsub s hs).1
  have hfacet_mem : facet ∈
      (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
        K).toPreAbstractSimplicialComplex := by
    rw [_root_.AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
      TauCeti.PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff']
    refine ⟨?_, fun ω₁ hω₁ ω₂ hω₂ ↦ ?_⟩
    · obtain ⟨s, hs⟩ := hCne
      exact ⟨⟨s, hF_in_K s (hCF hs)⟩, Finset.mem_subtype.mpr (hCF hs)⟩
    · exact hFchain.total (Finset.mem_subtype.mp hω₁) (Finset.mem_subtype.mp hω₂)
  have hρfacet : ρ ⊆ facet := fun ω hω ↦
    Finset.mem_subtype.mpr (hCF (Finset.mem_image.mpr ⟨ω, hω, rfl⟩))
  have hfacet_card : facet.card = d + 1 := (card_subtype_eq F (· ∈ K) hF_in_K).trans hFcard
  exact ⟨facet, hfacet_mem, hρfacet, hfacet_card⟩

/-- The first barycentric subdivision of a weak $d$-pseudomanifold is a weak $d$-pseudomanifold. -/
theorem IsWeakPseudomanifold.barycentricSubdivision
    {K : _root_.PreAbstractSimplicialComplex ι} {d : ℕ}
    (hK : K.IsWeakPseudomanifold d) :
    (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
      K).toPreAbstractSimplicialComplex.IsWeakPseudomanifold d := by
  classical
  let B :=
    (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
      K).toPreAbstractSimplicialComplex
  refine isWeakPseudomanifold_iff.mpr ⟨hK.isPure.barycentricSubdivision, fun ρ hρ ↦ ?_⟩
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact absurd hρ (not_isRidge_zero B ρ)
  · -- Step 1: Identify the unique cardinality `m ∈ [1, d + 1]` missing from the `d`-ridge `ρ`.
    obtain ⟨m, hmIcc, hm_not, hex_card⟩ := barycentric_ridge_missing_card hK.isPure hρ
    obtain ⟨hm1, hmd⟩ := Finset.mem_Icc.mp hmIcc
    rw [isRidge_iff] at hρ
    have hρB := hρ.1
    have hρcard : ρ.card = d := hρ.2
    rw [_root_.AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
      TauCeti.PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff] at hρB
    -- Step 2: Every incident `d`-facet inserts a unique face `η` of cardinality `m`.
    have hstep_uniq : ∀ {facet : Finset (TauCeti.SetLike.Face K)},
        facet ∈ B.incidentFacets d ρ →
        ∃ η : TauCeti.SetLike.Face K, facet \ ρ = {η} ∧ η ∉ ρ ∧ facet = insert η ρ ∧
          (η : Finset ι).card = m := by
      intro facet hfacet
      rw [mem_incidentFacets_iff] at hfacet
      have hdiff1 : (facet \ ρ).card = 1 := by
        rw [Finset.card_sdiff_of_subset hfacet.2.1, hfacet.2.2, hρcard]; omega
      obtain ⟨η, hη_eq⟩ := Finset.card_eq_one.mp hdiff1
      obtain ⟨hηF, hηρ⟩ := Finset.mem_sdiff.mp (hη_eq ▸ Finset.mem_singleton_self η)
      have hF_eq : facet = insert η ρ := by
        ext ω
        rw [Finset.mem_insert]
        constructor
        · intro hωF
          by_cases hωρ : ω ∈ ρ
          · exact Or.inr hωρ
          · have hmem : ω ∈ facet \ ρ := Finset.mem_sdiff.mpr ⟨hωF, hωρ⟩
            rw [hη_eq, Finset.mem_singleton] at hmem
            exact Or.inl hmem
        · rintro (rfl | hωρ)
          · exact hηF
          · exact hfacet.2.1 hωρ
      have hηcard : (η : Finset ι).card = m := by
        have h1 : (η : Finset ι).card ∈ Finset.Icc 1 (d + 1) :=
          Finset.mem_Icc.mpr ⟨Finset.card_pos.mpr (K.isRelLowerSet_faces η.property).1,
            hK.isPure.card_le η.property⟩
        by_contra hne
        obtain ⟨ω, hωρ, hωcard⟩ := hex_card _ h1 hne
        have hFB := hfacet.1
        rw [_root_.AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
          TauCeti.PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff] at hFB
        have heq : ω = η := Subtype.ext <| by
          rcases hFB.2.total (hfacet.2.1 hωρ) hηF with h | h
          · exact Finset.eq_of_subset_of_card_le h hωcard.ge
          · exact (Finset.eq_of_subset_of_card_le h hωcard.le).symm
        exact hηρ (heq ▸ hωρ)
      exact ⟨η, hη_eq, hηρ, hF_eq, hηcard⟩
    let topFace (facet : Finset (TauCeti.SetLike.Face K)) : Finset ι :=
      (facet \ ρ).biUnion Subtype.val
    have htop_eq : ∀ {facet : Finset (TauCeti.SetLike.Face K)} {η : TauCeti.SetLike.Face K},
        facet \ ρ = {η} → topFace facet = η.val := fun h ↦ by simp [topFace, h]
    have hinj_top : Set.InjOn topFace (B.incidentFacets d ρ) := by
      intro F₁ hF₁ F₂ hF₂ heq
      obtain ⟨η₁, h1, _, hF₁_eq, _⟩ := hstep_uniq hF₁
      obtain ⟨η₂, h2, _, hF₂_eq, _⟩ := hstep_uniq hF₂
      rw [htop_eq h1, htop_eq h2] at heq
      rw [hF₁_eq, hF₂_eq, Subtype.ext heq]
    -- Step 3: Bound `(B.incidentFacets d ρ).encard ≤ 2` across `m = d + 1`, `m = 1`, and
    -- interior `m`.
    by_cases hm_top : m = d + 1
    · obtain ⟨σd, hσd_ρ, hσd_card⟩ :=
        hex_card d (Finset.mem_Icc.mpr ⟨hd, by omega⟩) (by omega)
      have hmaps : Set.MapsTo topFace (B.incidentFacets d ρ) (K.incidentFacets d σd.val) := by
        intro facet hfacet
        obtain ⟨η, hη_eq, _, _, hηcard⟩ := hstep_uniq hfacet
        rw [htop_eq hη_eq, mem_incidentFacets_iff]
        have hFB := (mem_incidentFacets_iff.mp hfacet).1
        have hFρ := (mem_incidentFacets_iff.mp hfacet).2.1
        rw [_root_.AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
          TauCeti.PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff] at hFB
        have hηF : η ∈ facet := (Finset.mem_sdiff.mp (hη_eq ▸ Finset.mem_singleton_self η)).1
        have hsub : σd.val ⊆ η.val :=
          face_subset_of_chain_card_le hFB.2 (hFρ hσd_ρ) hηF (by omega)
        exact ⟨η.property, hsub, hm_top ▸ hηcard⟩
      exact (Set.encard_le_encard_of_injOn hmaps hinj_top).trans
        (((isWeakPseudomanifold_def K d).mp hK).2 (isRidge_iff.mpr ⟨σd.property, hσd_card⟩))
    · by_cases hm_one : m = 1
      · obtain ⟨σ2, hσ2_ρ, hσ2_card⟩ :=
          hex_card 2 (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (by omega)
        have hmaps : Set.MapsTo topFace (B.incidentFacets d ρ) ↑(σ2.val.powersetCard 1) := by
          intro facet hfacet
          obtain ⟨η, hη_eq, _, _, hηcard⟩ := hstep_uniq hfacet
          rw [Finset.mem_coe, Finset.mem_powersetCard, htop_eq hη_eq]
          have hFB := (mem_incidentFacets_iff.mp hfacet).1
          have hFρ := (mem_incidentFacets_iff.mp hfacet).2.1
          rw [_root_.AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
            TauCeti.PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff] at hFB
          have hηF : η ∈ facet := (Finset.mem_sdiff.mp (hη_eq ▸ Finset.mem_singleton_self η)).1
          have hsub : η.val ⊆ σ2.val :=
            face_subset_of_chain_card_le hFB.2 hηF (hFρ hσ2_ρ) (by omega)
          exact ⟨hsub, hm_one ▸ hηcard⟩
        have henc : (↑(σ2.val.powersetCard 1) : Set (Finset ι)).encard = 2 := by
          rw [← (σ2.val.powersetCard 1).finite_toSet.cast_ncard_eq,
            Set.ncard_coe_finset, Finset.card_powersetCard, hσ2_card]
          decide
        exact (Set.encard_le_encard_of_injOn hmaps hinj_top).trans henc.le
      · obtain ⟨σlo, hσlo_ρ, hσlo_card⟩ :=
          hex_card (m - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (by omega)
        obtain ⟨σhi, hσhi_ρ, hσhi_card⟩ :=
          hex_card (m + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (by omega)
        have hlohi : σlo.val ⊆ σhi.val :=
          face_subset_of_chain_card_le hρB.2 hσlo_ρ hσhi_ρ (by omega)
        let gapFace (facet : Finset (TauCeti.SetLike.Face K)) : Finset ι :=
          topFace facet \ σlo.val
        have hinj_gap : Set.InjOn gapFace (B.incidentFacets d ρ) := by
          intro F₁ hF₁ F₂ hF₂ heq
          obtain ⟨η₁, h1, _, hF₁_eq, hη₁card⟩ := hstep_uniq hF₁
          obtain ⟨η₂, h2, _, hF₂_eq, hη₂card⟩ := hstep_uniq hF₂
          have hF₁B := (mem_incidentFacets_iff.mp hF₁).1
          have hF₁ρ := (mem_incidentFacets_iff.mp hF₁).2.1
          have hF₂B := (mem_incidentFacets_iff.mp hF₂).1
          have hF₂ρ := (mem_incidentFacets_iff.mp hF₂).2.1
          rw [_root_.AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
            TauCeti.PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff] at hF₁B hF₂B
          have hη₁F : η₁ ∈ F₁ := (Finset.mem_sdiff.mp (h1 ▸ Finset.mem_singleton_self η₁)).1
          have hη₂F : η₂ ∈ F₂ := (Finset.mem_sdiff.mp (h2 ▸ Finset.mem_singleton_self η₂)).1
          have hlo1 : σlo.val ⊆ η₁.val :=
            face_subset_of_chain_card_le hF₁B.2 (hF₁ρ hσlo_ρ) hη₁F (by omega)
          have hlo2 : σlo.val ⊆ η₂.val :=
            face_subset_of_chain_card_le hF₂B.2 (hF₂ρ hσlo_ρ) hη₂F (by omega)
          have heq1 : η₁.val = η₂.val := by
            have hgap : η₁.val \ σlo.val = η₂.val \ σlo.val := by
              simpa [gapFace, htop_eq h1, htop_eq h2] using heq
            calc η₁.val = (η₁.val \ σlo.val) ∪ σlo.val := (Finset.sdiff_union_of_subset hlo1).symm
              _ = (η₂.val \ σlo.val) ∪ σlo.val := by rw [hgap]
              _ = η₂.val := Finset.sdiff_union_of_subset hlo2
          rw [hF₁_eq, hF₂_eq, Subtype.ext heq1]
        have hmaps : Set.MapsTo gapFace (B.incidentFacets d ρ)
            ↑((σhi.val \ σlo.val).powersetCard 1) := by
          intro facet hfacet
          obtain ⟨η, hη_eq, _, _, hηcard⟩ := hstep_uniq hfacet
          have hFB := (mem_incidentFacets_iff.mp hfacet).1
          have hFρ := (mem_incidentFacets_iff.mp hfacet).2.1
          rw [_root_.AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
            TauCeti.PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff] at hFB
          have hηF : η ∈ facet := (Finset.mem_sdiff.mp (hη_eq ▸ Finset.mem_singleton_self η)).1
          have hloη : σlo.val ⊆ η.val :=
            face_subset_of_chain_card_le hFB.2 (hFρ hσlo_ρ) hηF (by omega)
          have hηhi : η.val ⊆ σhi.val :=
            face_subset_of_chain_card_le hFB.2 hηF (hFρ hσhi_ρ) (by omega)
          rw [Finset.mem_coe, Finset.mem_powersetCard]
          refine ⟨Finset.sdiff_subset_sdiff
            (by rw [htop_eq hη_eq]; exact hηhi) Finset.Subset.rfl, ?_⟩
          simp only [gapFace, htop_eq hη_eq, Finset.card_sdiff_of_subset hloη, hηcard, hσlo_card]
          omega
        have henc : (↑((σhi.val \ σlo.val).powersetCard 1) : Set (Finset ι)).encard = 2 := by
          rw [← ((σhi.val \ σlo.val).powersetCard 1).finite_toSet.cast_ncard_eq,
            Set.ncard_coe_finset, Finset.card_powersetCard,
            Finset.card_sdiff_of_subset hlohi, hσhi_card, hσlo_card]
          have h2 : m + 1 - (m - 1) = 2 := by omega
          rw [h2]; decide
        exact (Set.encard_le_encard_of_injOn hmaps hinj_gap).trans henc.le

/-- The first barycentric subdivision of a closed weak $d$-pseudomanifold is a closed weak
$d$-pseudomanifold. -/
theorem IsClosedWeakPseudomanifold.barycentricSubdivision
    {K : _root_.PreAbstractSimplicialComplex ι} {d : ℕ}
    (hK : K.IsClosedWeakPseudomanifold d) :
    (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
      K).toPreAbstractSimplicialComplex.IsClosedWeakPseudomanifold d := by
  classical
  let B :=
    (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
      K).toPreAbstractSimplicialComplex
  obtain ⟨hK_weak, hK_bdry⟩ := (isClosedWeakPseudomanifold_def K d).mp hK
  refine isClosedWeakPseudomanifold_iff.mpr
    ⟨hK_weak.barycentricSubdivision, pseudomanifoldBoundary_eq_bot_iff.mpr fun ρ hρb ↦ ?_⟩
  obtain ⟨hρ, hρ_encard⟩ := (isBoundaryRidge_def B d ρ).mp hρb
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact absurd hρ (not_isRidge_zero B ρ)
  · -- Step 1: Extract the unique missing cardinality `m ∈ [1, d + 1]` of the `d`-ridge `ρ`.
    obtain ⟨m, hmIcc, hm_not, hex_card⟩ := barycentric_ridge_missing_card hK_weak.isPure hρ
    obtain ⟨hm1, hmd⟩ := Finset.mem_Icc.mp hmIcc
    rw [isRidge_iff] at hρ
    have hρB := hρ.1
    have hρcard : ρ.card = d := hρ.2
    rw [_root_.AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
      TauCeti.PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff] at hρB
    have hmem_insert : ∀ η : TauCeti.SetLike.Face K,
        (η : Finset ι).card = m →
        (∀ σ ∈ ρ, (σ : Finset ι) ⊆ η.val ∨ η.val ⊆ σ.val) →
        insert η ρ ∈ B.incidentFacets d ρ := fun η hηcard hcmp ↦ by
      have hη_not_ρ : η ∉ ρ := fun h ↦ hm_not η h hηcard
      refine mem_incidentFacets_iff.mpr ⟨?_, Finset.subset_insert η ρ, ?_⟩
      · rw [_root_.AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
          TauCeti.PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff']
        refine ⟨Finset.insert_nonempty η ρ, fun a ha b hb ↦ ?_⟩
        rcases Finset.mem_insert.mp ha with rfl | ha' <;>
          rcases Finset.mem_insert.mp hb with rfl | hb'
        · exact Or.inl Finset.Subset.rfl
        · exact (hcmp b hb').symm
        · exact hcmp a ha'
        · exact hρB.2.total ha' hb'
      · rw [Finset.card_insert_of_notMem hη_not_ρ, hρcard]
    have htwo_of : ∀ η₁ η₂ : TauCeti.SetLike.Face K,
        η₁.val ≠ η₂.val → (η₁ : Finset ι).card = m → (η₂ : Finset ι).card = m →
        (∀ σ ∈ ρ, (σ : Finset ι) ⊆ η₁.val ∨ η₁.val ⊆ σ.val) →
        (∀ σ ∈ ρ, (σ : Finset ι) ⊆ η₂.val ∨ η₂.val ⊆ σ.val) →
        2 ≤ (B.incidentFacets d ρ).encard := fun η₁ η₂ hne hc1 hc2 hcmp1 hcmp2 ↦ by
      have hne_ins : insert η₁ ρ ≠ insert η₂ ρ := fun h ↦ by
        rcases Finset.mem_insert.mp (h ▸ Finset.mem_insert_self η₁ ρ) with heq | hmem
        · exact hne (congrArg Subtype.val heq)
        · exact hm_not η₁ hmem hc1
      have hsub : ({insert η₁ ρ, insert η₂ ρ} : Set _) ⊆ B.incidentFacets d ρ := by
        rintro x (rfl | rfl)
        · exact hmem_insert η₁ hc1 hcmp1
        · exact hmem_insert η₂ hc2 hcmp2
      simpa [Set.encard_pair hne_ins] using Set.encard_mono hsub
    -- Step 2: Produce two distinct extensions of `ρ` (`m = d + 1`, `m = 1`, and interior `m`).
    have htwo : 2 ≤ (B.incidentFacets d ρ).encard := by
      by_cases hm_top : m = d + 1
      · obtain ⟨σd, hσd_ρ, hσd_card⟩ :=
          hex_card d (Finset.mem_Icc.mpr ⟨hd, by omega⟩) (by omega)
        have hσd_int : K.IsInteriorRidge d σd.val :=
          hK_weak.isInteriorRidge_iff_not_isBoundaryRidge.mpr
            ⟨isRidge_iff.mpr ⟨σd.property, hσd_card⟩,
              pseudomanifoldBoundary_eq_bot_iff.mp hK_bdry σd.val⟩
        obtain ⟨-, τ₁, τ₂, hτ_ne, hinc_eq⟩ := isInteriorRidge_iff_exists_pair.mp hσd_int
        have hτ₁ := mem_incidentFacets_iff.mp
          (hinc_eq ▸ Set.mem_insert τ₁ {τ₂})
        have hτ₂ := mem_incidentFacets_iff.mp
          (hinc_eq ▸ Set.mem_insert_of_mem τ₁ (Set.mem_singleton τ₂))
        have hcmp_of : ∀ τ : Finset ι, σd.val ⊆ τ →
            ∀ σ ∈ ρ, (σ : Finset ι) ⊆ τ ∨ τ ⊆ σ.val := fun τ hsub σ hσ ↦ by
          have hcard_ne : (σ : Finset ι).card ≠ d + 1 := fun hc ↦ hm_not σ hσ (hc.trans hm_top.symm)
          have hcard_le : (σ : Finset ι).card ≤ d := by
            have := hK_weak.isPure.card_le σ.property; omega
          exact Or.inl ((face_subset_of_chain_card_le hρB.2 hσ hσd_ρ (by omega)).trans hsub)
        exact htwo_of ⟨τ₁, hτ₁.1⟩ ⟨τ₂, hτ₂.1⟩ hτ_ne
          (hτ₁.2.2.trans hm_top.symm) (hτ₂.2.2.trans hm_top.symm)
          (hcmp_of τ₁ hτ₁.2.1) (hcmp_of τ₂ hτ₂.2.1)
      · by_cases hm_one : m = 1
        · obtain ⟨σ2, hσ2_ρ, hσ2_card⟩ :=
            hex_card 2 (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (by omega)
          obtain ⟨u, v, huv, hσ2_eq⟩ := Finset.card_eq_two.mp hσ2_card
          have hu_sub : ({u} : Finset ι) ⊆ σ2.val :=
            hσ2_eq ▸ Finset.singleton_subset_iff.mpr (Finset.mem_insert_self u {v})
          have hv_sub : ({v} : Finset ι) ⊆ σ2.val :=
            hσ2_eq ▸ Finset.singleton_subset_iff.mpr
              (Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
          have huK : ({u} : Finset ι) ∈ K :=
            (K.isRelLowerSet_faces σ2.property).2 hu_sub (Finset.singleton_nonempty u)
          have hvK : ({v} : Finset ι) ∈ K :=
            (K.isRelLowerSet_faces σ2.property).2 hv_sub (Finset.singleton_nonempty v)
          have hcmp_of : ∀ s : Finset ι, s ⊆ σ2.val →
              ∀ σ ∈ ρ, (σ : Finset ι) ⊆ s ∨ s ⊆ σ.val := fun s hs σ hσ ↦ by
            have hcard_ne : (σ : Finset ι).card ≠ 1 := fun hc ↦ hm_not σ hσ (hc.trans hm_one.symm)
            have hcard_ge : 2 ≤ (σ : Finset ι).card := by
              have := Finset.card_pos.mpr (K.isRelLowerSet_faces σ.property).1; omega
            exact Or.inr (hs.trans (face_subset_of_chain_card_le hρB.2 hσ2_ρ hσ (by omega)))
          have huv_set : ({u} : Finset ι) ≠ {v} := fun h ↦
            huv (Finset.mem_singleton.mp (h ▸ Finset.mem_singleton_self u))
          exact htwo_of ⟨{u}, huK⟩ ⟨{v}, hvK⟩ huv_set
            (by rw [Finset.card_singleton, hm_one])
            (by rw [Finset.card_singleton, hm_one])
            (hcmp_of {u} hu_sub) (hcmp_of {v} hv_sub)
        · obtain ⟨σlo, hσlo_ρ, hσlo_card⟩ :=
            hex_card (m - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (by omega)
          obtain ⟨σhi, hσhi_ρ, hσhi_card⟩ :=
            hex_card (m + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (by omega)
          have hlohi : σlo.val ⊆ σhi.val :=
            face_subset_of_chain_card_le hρB.2 hσlo_ρ hσhi_ρ (by omega)
          have hdiff2 : (σhi.val \ σlo.val).card = 2 := by
            rw [Finset.card_sdiff_of_subset hlohi, hσhi_card, hσlo_card]; omega
          obtain ⟨u, v, huv, hdiff_eq⟩ := Finset.card_eq_two.mp hdiff2
          obtain ⟨hu_hi, hu_lo⟩ := Finset.mem_sdiff.mp
            (hdiff_eq ▸ Finset.mem_insert_self u {v})
          obtain ⟨hv_hi, hv_lo⟩ := Finset.mem_sdiff.mp
            (hdiff_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
          have huK : insert u σlo.val ∈ K :=
            (K.isRelLowerSet_faces σhi.property).2 (Finset.insert_subset_iff.mpr ⟨hu_hi, hlohi⟩)
              (Finset.insert_nonempty u σlo.val)
          have hvK : insert v σlo.val ∈ K :=
            (K.isRelLowerSet_faces σhi.property).2 (Finset.insert_subset_iff.mpr ⟨hv_hi, hlohi⟩)
              (Finset.insert_nonempty v σlo.val)
          have huv_ins : insert u σlo.val ≠ insert v σlo.val := fun h ↦ by
            rcases Finset.mem_insert.mp (h ▸ Finset.mem_insert_self u σlo.val) with rfl | hu
            · exact huv rfl
            · exact hu_lo hu
          have hcmp_of : ∀ s : Finset ι, σlo.val ⊆ s → s ⊆ σhi.val →
              ∀ σ ∈ ρ, (σ : Finset ι) ⊆ s ∨ s ⊆ σ.val := fun s hlos hshi σ hσ ↦ by
            rcases lt_or_gt_of_ne (hm_not σ hσ) with hlt | hgt
            · exact Or.inl ((face_subset_of_chain_card_le hρB.2 hσ hσlo_ρ (by omega)).trans hlos)
            · exact Or.inr (hshi.trans (face_subset_of_chain_card_le hρB.2 hσhi_ρ hσ (by omega)))
          exact htwo_of ⟨insert u σlo.val, huK⟩ ⟨insert v σlo.val, hvK⟩ huv_ins
            (by rw [Finset.card_insert_of_notMem hu_lo, hσlo_card]; omega)
            (by rw [Finset.card_insert_of_notMem hv_lo, hσlo_card]; omega)
            (hcmp_of _ (Finset.subset_insert u σlo.val)
              (Finset.insert_subset_iff.mpr ⟨hu_hi, hlohi⟩))
            (hcmp_of _ (Finset.subset_insert v σlo.val)
              (Finset.insert_subset_iff.mpr ⟨hv_hi, hlohi⟩))
    exact absurd (htwo.trans_eq hρ_encard) (by decide)

/-- A full flag inside a `d`-simplex `τ` (`τ.card = d + 1`) is a chain of `d + 1` nonempty
subsets of `τ`. -/
private def IsFullFlag (τ : Finset ι) (d : ℕ) (F : Finset (Finset ι)) : Prop :=
  F.Nonempty ∧ IsChain (· ⊆ ·) (↑F : Set (Finset ι)) ∧ (∀ σ ∈ F, σ.Nonempty ∧ σ ⊆ τ) ∧
    F.card = d + 1

private theorem IsFullFlag.exists_unique_card {τ : Finset ι} {d : ℕ}
    {F : Finset (Finset ι)} (hF : IsFullFlag τ d F) (hτ : τ.card = d + 1)
    {k : ℕ} (hk1 : 1 ≤ k) (hkd : k ≤ d + 1) :
    ∃! σ, σ ∈ F ∧ σ.card = k := by
  classical
  have hinj := injOn_card_of_isChain_subset hF.2.1
  have ⟨hmaps, _⟩ := card_le_of_isChain_subset hτ hF.2.1 hF.2.2.1
  have heq_img : F.image Finset.card = Finset.Icc 1 (d + 1) :=
    Finset.eq_of_subset_of_card_le hmaps (by
      rw [Finset.card_image_of_injOn hinj, hF.2.2.2, Nat.card_Icc]; omega)
  obtain ⟨σ, hσF, hσcard⟩ := Finset.mem_image.mp (heq_img ▸ Finset.mem_Icc.mpr ⟨hk1, hkd⟩)
  exact ⟨σ, ⟨hσF, hσcard⟩, fun ω ⟨hωF, hωcard⟩ ↦ hinj hωF hσF (hωcard.trans hσcard.symm)⟩

private theorem IsFullFlag.subset_of_card_le {τ : Finset ι} {d : ℕ}
    {F : Finset (Finset ι)} (hF : IsFullFlag τ d F) {σ₁ σ₂ : Finset ι}
    (h1 : σ₁ ∈ F) (h2 : σ₂ ∈ F) (hcard : σ₁.card ≤ σ₂.card) : σ₁ ⊆ σ₂ := by
  rcases hF.2.1.total h1 h2 with h | h
  · exact h
  · exact (Finset.eq_of_subset_of_card_le h hcard).symm.subset

private theorem IsFullFlag.swap [DecidableEq ι] {τ : Finset ι} {d : ℕ}
    {F : Finset (Finset ι)} (hF : IsFullFlag τ d F)
    {σ₀ σ₁ σ₂ η : Finset ι} (hσ₁ : σ₁ ∈ F) (hσ₂ : σ₂ ∈ F)
    (_h01 : σ₀ ⊆ σ₁) (_h12 : σ₁ ⊆ σ₂) (h0η : σ₀ ⊆ η) (hη2 : η ⊆ σ₂)
    (hcard01 : σ₀.card + 1 = σ₁.card) (hcard12 : σ₁.card + 1 = σ₂.card)
    (hηcard : η.card = σ₁.card) (hηne : η ≠ σ₁)
    (hσ₀_mem : σ₀ = ∅ ∨ σ₀ ∈ F) :
    let F' := insert η (F.erase σ₁)
    IsFullFlag τ d F' ∧ RidgeAdjacent d F F' ∧
      ∀ ω, ω.card ≠ σ₁.card → (ω ∈ F' ↔ ω ∈ F) := by
  intro F'
  have hη_not_F : η ∉ F := fun hηF ↦ by
    rcases hF.2.1.total hηF hσ₁ with h | h
    · exact hηne (Finset.eq_of_subset_of_card_le h hηcard.ge)
    · exact hηne (Finset.eq_of_subset_of_card_le h hηcard.le).symm
  have hη_not_erase : η ∉ F.erase σ₁ := fun h ↦ hη_not_F (Finset.mem_of_mem_erase h)
  have hηne_nonempty : η.Nonempty := Finset.card_pos.mp (by omega)
  have hη_sub_τ : η ⊆ τ := hη2.trans (hF.2.2.1 σ₂ hσ₂).2
  have hF'chain : IsChain (· ⊆ ·) (↑F' : Set (Finset ι)) := by
    intro a ha b hb _
    simp only [F', Finset.mem_coe, Finset.mem_insert, Finset.mem_erase] at ha hb
    have hcmp : ∀ ω ∈ F, ω ≠ σ₁ → ω ⊆ η ∨ η ⊆ ω := fun ω hω hωne ↦ by
      rcases lt_or_gt_of_ne (fun hcard_eq ↦ hωne (by
          rcases hF.2.1.total hω hσ₁ with h | h
          · exact Finset.eq_of_subset_of_card_le h hcard_eq.ge
          · exact (Finset.eq_of_subset_of_card_le h hcard_eq.le).symm)) with hlt | hgt
      · have hle0 : ω.card ≤ σ₀.card := by omega
        rcases hσ₀_mem with rfl | hσ₀F
        · have : ω.card = 0 := by simpa using hle0
          exact absurd (Finset.card_pos.mpr (hF.2.2.1 ω hω).1) (by omega)
        · exact Or.inl ((hF.subset_of_card_le hω hσ₀F hle0).trans h0η)
      · exact Or.inr (hη2.trans (hF.subset_of_card_le hσ₂ hω (by omega)))
    rcases ha with rfl | ⟨ha_ne, haF⟩ <;> rcases hb with rfl | ⟨hb_ne, hbF⟩
    · exact Or.inl Finset.Subset.rfl
    · exact (hcmp b hbF hb_ne).symm
    · exact hcmp a haF ha_ne
    · exact hF.2.1.total haF hbF
  have hF'card : F'.card = d + 1 := by
    rw [Finset.card_insert_of_notMem hη_not_erase, Finset.card_erase_of_mem hσ₁, hF.2.2.2]; omega
  have hF'full : IsFullFlag τ d F' := by
    refine ⟨Finset.insert_nonempty η _, hF'chain, fun ω hω ↦ ?_, hF'card⟩
    rcases Finset.mem_insert.mp hω with rfl | hω
    · exact ⟨hηne_nonempty, hη_sub_τ⟩
    · exact hF.2.2.1 ω (Finset.mem_of_mem_erase hω)
  have hne : F ≠ F' := fun h ↦ hη_not_F (h ▸ Finset.mem_insert_self η _)
  have hinter : (F ∩ F').card = d := by
    have heq : F ∩ F' = F.erase σ₁ := by
      ext ω
      simp only [F', Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]
      refine ⟨fun ⟨hωF, h⟩ ↦ ?_, fun h ↦ ⟨h.2, Or.inr h⟩⟩
      rcases h with rfl | h
      · exact (hη_not_F hωF).elim
      · exact h
    rw [heq, Finset.card_erase_of_mem hσ₁, hF.2.2.2]; omega
  refine ⟨hF'full, ridgeAdjacent_iff_card_inter.mpr ⟨hne, hinter⟩, fun ω hω ↦ ?_⟩
  simp only [F', Finset.mem_insert, Finset.mem_erase]
  refine ⟨fun h ↦ ?_, fun h ↦ Or.inr ⟨fun h1 ↦ hω (h1 ▸ rfl), h⟩⟩
  rcases h with rfl | h
  · exact absurd hηcard hω
  · exact h.2

private theorem IsFullFlag.bubble [DecidableEq ι] {τ : Finset ι} {d : ℕ}
    (hτ : τ.card = d + 1) :
    ∀ (m : ℕ), 1 ≤ m → m ≤ d →
      ∀ (F : {F : Finset (Finset ι) // IsFullFlag τ d F}),
        ∀ ⦃σ_hi : Finset ι⦄, σ_hi ∈ F.val → σ_hi.card = m + 1 →
        ∀ ⦃b : ι⦄, b ∈ σ_hi →
        ∃ F' : {F : Finset (Finset ι) // IsFullFlag τ d F},
          Relation.ReflTransGen
            (fun a b : {F : Finset (Finset ι) // IsFullFlag τ d F} ↦ RidgeAdjacent d a.val b.val)
            F F' ∧
          (∀ ω, m < ω.card → (ω ∈ F'.val ↔ ω ∈ F.val)) ∧
          σ_hi.erase b ∈ F'.val := by
  intro m
  induction m with
  | zero => intro hm; exact absurd hm (by decide)
  | succ m ih =>
    intro _ hmd F σ_hi hσhi hσhi_card b hb
    obtain ⟨σ_m, ⟨hσm, hσm_card⟩, _⟩ := F.property.exists_unique_card hτ (by omega) (by omega)
    have hσm_hi : σ_m ⊆ σ_hi := F.property.subset_of_card_le hσm hσhi (by omega)
    by_cases hbm : b ∈ σ_m
    · rcases eq_or_lt_of_le (Nat.succ_le_succ_iff.mp (by omega : 1 ≤ m + 1)) with hm0 | hmpos
      · have hm_eq : m = 0 := hm0.symm
        subst hm_eq
        have hηcard : (σ_hi.erase b).card = 1 := by
          rw [Finset.card_erase_of_mem hb, hσhi_card]
        have hηne : σ_hi.erase b ≠ σ_m := fun h ↦ Finset.notMem_erase b σ_hi (h ▸ hbm)
        obtain ⟨hF'full, hF'adj, hF'agree⟩ :=
            F.property.swap hσm hσhi (Finset.empty_subset _) hσm_hi
          (Finset.empty_subset _) (Finset.erase_subset b σ_hi) (by simpa using hσm_card.symm)
          (by omega) (hηcard.trans hσm_card.symm) hηne (Or.inl rfl)
        exact ⟨⟨_, hF'full⟩, Relation.ReflTransGen.single hF'adj,
          fun ω hω ↦ hF'agree ω (by omega), Finset.mem_insert_self _ _⟩
      · obtain ⟨F₁, hFF₁, hagree₁, herase_m⟩ := ih hmpos (by omega) F hσm hσm_card hbm
        have hσhi₁ : σ_hi ∈ F₁.val := (hagree₁ σ_hi (by omega)).mpr hσhi
        have hσm₁ : σ_m ∈ F₁.val := (hagree₁ σ_m (by omega)).mpr hσm
        have hcard0 : (σ_m.erase b).card + 1 = σ_m.card := by
          rw [Finset.card_erase_of_mem hbm, hσm_card]; omega
        have hηcard : (σ_hi.erase b).card = σ_m.card := by
          rw [Finset.card_erase_of_mem hb, hσhi_card, hσm_card]; omega
        have hηne : σ_hi.erase b ≠ σ_m := fun h ↦ Finset.notMem_erase b σ_hi (h ▸ hbm)
        obtain ⟨hF₂full, hF₂adj, hF₂agree⟩ :=
            F₁.property.swap hσm₁ hσhi₁ (Finset.erase_subset b σ_m)
          hσm_hi (Finset.erase_subset_erase b hσm_hi) (Finset.erase_subset b σ_hi) hcard0
          (by omega) hηcard hηne (Or.inr herase_m)
        refine ⟨⟨_, hF₂full⟩, hFF₁.tail hF₂adj, fun ω hω ↦ ?_, Finset.mem_insert_self _ _⟩
        exact (hF₂agree ω (by omega)).trans (hagree₁ ω (by omega))
    · have heq : σ_m = σ_hi.erase b := Finset.eq_of_subset_of_card_le
        (Finset.subset_erase.mpr ⟨hσm_hi, hbm⟩)
        (by rw [Finset.card_erase_of_mem hb, hσhi_card, hσm_card]; omega)
      exact ⟨F, Relation.ReflTransGen.refl, fun _ _ ↦ Iff.rfl, heq ▸ hσm⟩

private theorem IsFullFlag.connected {τ : Finset ι} {d : ℕ} (hτ : τ.card = d + 1) :
    ∀ (m : ℕ), m ≤ d → ∀ (F₁ F₂ : {F : Finset (Finset ι) // IsFullFlag τ d F}),
      (∀ ω, m < ω.card → (ω ∈ F₁.val ↔ ω ∈ F₂.val)) →
      Relation.ReflTransGen
        (fun a b : {F : Finset (Finset ι) // IsFullFlag τ d F} ↦ RidgeAdjacent d a.val b.val)
        F₁ F₂ := by
  classical
  intro m
  induction m with
  | zero =>
    intro _ F₁ F₂ hagree
    have heq : F₁ = F₂ := Subtype.ext <| by
      ext ω
      exact ⟨fun h1 ↦ (hagree ω (Finset.card_pos.mpr (F₁.property.2.2.1 ω h1).1)).mp h1,
        fun h2 ↦ (hagree ω (Finset.card_pos.mpr (F₂.property.2.2.1 ω h2).1)).mpr h2⟩
    exact heq ▸ Relation.ReflTransGen.refl
  | succ m ih =>
    intro hmd F₁ F₂ hagree
    -- Step 1: Match the `(m + 1)`-element member of `F₂` by bubbling its missing vertex down.
    obtain ⟨σ_hi, ⟨hσhi₂, hσhi_card⟩, _⟩ :=
      F₂.property.exists_unique_card hτ (k := m + 2) (by omega) (by omega)
    have hσhi₁ : σ_hi ∈ F₁.val := (hagree σ_hi (by omega)).mpr hσhi₂
    obtain ⟨σ₂_m, ⟨hσ₂m, hσ₂m_card⟩, _⟩ :=
      F₂.property.exists_unique_card hτ (k := m + 1) (by omega) (by omega)
    have hsub : σ₂_m ⊂ σ_hi := Finset.ssubset_iff_subset_ne.mpr
      ⟨F₂.property.subset_of_card_le hσ₂m hσhi₂ (by omega), fun h ↦ by
        have := congrArg Finset.card h; omega⟩
    obtain ⟨b, hb_hi, hb_not⟩ := Finset.exists_of_ssubset hsub
    have hσ₂m_eq : σ₂_m = σ_hi.erase b := Finset.eq_of_subset_of_card_le
      (Finset.subset_erase.mpr ⟨hsub.subset, hb_not⟩)
      (by rw [Finset.card_erase_of_mem hb_hi, hσhi_card, hσ₂m_card]; omega)
    obtain ⟨F₁', hFF₁', hagree', hmem'⟩ :=
      IsFullFlag.bubble hτ (m + 1) (by omega) hmd F₁ hσhi₁ hσhi_card hb_hi
    -- Step 2: `F₁'` now agrees with `F₂` on all cardinalities `> m`; apply the IH.
    have hmem'' : σ₂_m ∈ F₁'.val := hσ₂m_eq ▸ hmem'
    have hagree'' : ∀ ω, m < ω.card → (ω ∈ F₁'.val ↔ ω ∈ F₂.val) := fun ω hω ↦ by
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hω) with hωeq | hωgt
      · constructor
        · intro hωF₁'
          obtain ⟨η, _, hηuniq⟩ := F₁'.property.exists_unique_card hτ (k :=
              m + 1) (by omega) (by omega)
          exact ((hηuniq ω ⟨hωF₁', hωeq.symm⟩).trans (hηuniq σ₂_m ⟨hmem'', hσ₂m_card⟩).symm) ▸
            hσ₂m
        · intro hωF₂
          obtain ⟨η, _, hηuniq⟩ := F₂.property.exists_unique_card hτ (k :=
              m + 1) (by omega) (by omega)
          exact ((hηuniq ω ⟨hωF₂, hωeq.symm⟩).trans (hηuniq σ₂_m ⟨hσ₂m, hσ₂m_card⟩).symm) ▸
            hmem''
      · exact (hagree' ω hωgt).trans (hagree ω hωgt)
    exact hFF₁'.trans (ih (by omega) F₁' F₂ hagree'')

private theorem IsFullFlag.connected_all {τ : Finset ι} {d : ℕ}
    (hτ : τ.card = d + 1) (F₁ F₂ : {F : Finset (Finset ι) // IsFullFlag τ d F}) :
    Relation.ReflTransGen
      (fun a b : {F : Finset (Finset ι) // IsFullFlag τ d F} ↦ RidgeAdjacent d a.val b.val)
      F₁ F₂ :=
  IsFullFlag.connected hτ d le_rfl F₁ F₂ fun ω hω ↦ by
    obtain ⟨σ₁, ⟨hσ₁F, hσ₁c⟩, _⟩ := F₁.property.exists_unique_card hτ (k := d + 1) (by omega) le_rfl
    obtain ⟨σ₂, ⟨hσ₂F, hσ₂c⟩, _⟩ := F₂.property.exists_unique_card hτ (k := d + 1) (by omega) le_rfl
    have hσ₁τ : σ₁ = τ :=
      Finset.eq_of_subset_of_card_le (F₁.property.2.2.1 σ₁ hσ₁F).2 (by rw [hσ₁c, hτ])
    have hσ₂τ : σ₂ = τ :=
      Finset.eq_of_subset_of_card_le (F₂.property.2.2.1 σ₂ hσ₂F).2 (by rw [hσ₂c, hτ])
    constructor <;> intro h
    · have hωτ : ω = τ :=
        Finset.eq_of_subset_of_card_le (F₁.property.2.2.1 ω h).2 (by rw [hτ]; omega)
      exact (hωτ.trans hσ₂τ.symm) ▸ hσ₂F
    · have hωτ : ω = τ :=
        Finset.eq_of_subset_of_card_le (F₂.property.2.2.1 ω h).2 (by rw [hτ]; omega)
      exact (hωτ.trans hσ₁τ.symm) ▸ hσ₁F

private lemma isFullFlag_insert_top [DecidableEq ι] {τ ρ₀ : Finset ι} {d : ℕ}
    (hτ : τ.card = d + 1) (hρ₀ : ρ₀.card = d) (hρ₀τ : ρ₀ ⊆ τ)
    {Φ : Finset (Finset ι)} (hΦ_card : Φ.card = d)
    (hΦ_chain : IsChain (· ⊆ ·) (↑Φ : Set (Finset ι)))
    (hΦ_mem : ∀ s ∈ Φ, s.Nonempty ∧ s ⊆ ρ₀) :
    τ ∉ Φ ∧ IsFullFlag τ d (insert τ Φ) := by
  have hτ_not_Φ : τ ∉ Φ := fun h ↦ by
    have := Finset.card_le_card (hΦ_mem τ h).2
    omega
  refine ⟨hτ_not_Φ, Finset.insert_nonempty _ _, ?_, fun s hs ↦ ?_, ?_⟩
  · intro x hx y hy _
    simp only [Finset.mem_coe, Finset.mem_insert] at hx hy
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · exact Or.inl Finset.Subset.rfl
    · exact Or.inr ((hΦ_mem y hy).2.trans hρ₀τ)
    · exact Or.inl ((hΦ_mem x hx).2.trans hρ₀τ)
    · exact hΦ_chain.total hx hy
  · rcases Finset.mem_insert.mp hs with rfl | hs
    · exact ⟨Finset.card_pos.mp (by omega), Finset.Subset.rfl⟩
    · exact ⟨(hΦ_mem s hs).1, (hΦ_mem s hs).2.trans hρ₀τ⟩
  · rw [Finset.card_insert_of_notMem hτ_not_Φ, hΦ_card]

private theorem lift_isFullFlag {K : _root_.PreAbstractSimplicialComplex ι}
    {d : ℕ} {τ : Finset ι} (hτK : τ ∈ K) (_hτcard : τ.card = d + 1)
    {F : Finset (Finset ι)} (hF : IsFullFlag τ d F) :
    let _ := Classical.decPred (· ∈ K)
    F.subtype (· ∈ K) ∈
      (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
        K).toPreAbstractSimplicialComplex ∧
      (F.subtype (· ∈ K)).card = d + 1 := by
  classical
  have hFK : ∀ s ∈ F, s ∈ K := fun s hs ↦
    (K.isRelLowerSet_faces hτK).2 (hF.2.2.1 s hs).2 (hF.2.2.1 s hs).1
  refine ⟨?_, (card_subtype_eq F (· ∈ K) hFK).trans hF.2.2.2⟩
  rw [_root_.AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
    TauCeti.PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff']
  refine ⟨?_, fun ω₁ hω₁ ω₂ hω₂ ↦ ?_⟩
  · obtain ⟨s, hs⟩ := hF.1
    exact ⟨⟨s, hFK s hs⟩, Finset.mem_subtype.mpr hs⟩
  · exact hF.2.1.total (Finset.mem_subtype.mp hω₁) (Finset.mem_subtype.mp hω₂)

private theorem lift_ridgeAdjacent_gallery
    {K : _root_.PreAbstractSimplicialComplex ι} {d : ℕ} {τ : Finset ι}
    (hτK : τ ∈ K) (hτcard : τ.card = d + 1)
    {F₁ F₂ : {F : Finset (Finset ι) // IsFullFlag τ d F}}
    (hrel : Relation.ReflTransGen
      (fun a b : {F : Finset (Finset ι) // IsFullFlag τ d F} ↦ RidgeAdjacent d a.val b.val)
      F₁ F₂) :
    let _ := Classical.decPred (· ∈ K)
    Relation.ReflTransGen
      (fun σ₁ σ₂ : {σ : Finset (TauCeti.SetLike.Face K) //
          σ ∈ (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
            K).toPreAbstractSimplicialComplex ∧ σ.card = d + 1} ↦
        RidgeAdjacent d σ₁.val σ₂.val)
      ⟨F₁.val.subtype (· ∈ K), lift_isFullFlag hτK hτcard F₁.property⟩
      ⟨F₂.val.subtype (· ∈ K), lift_isFullFlag hτK hτcard F₂.property⟩ := by
  classical
  induction hrel using Relation.ReflTransGen.rec with
  | refl => exact Relation.ReflTransGen.refl
  | @tail A B _ hAB ih =>
    obtain ⟨hne, hinter⟩ := ridgeAdjacent_iff_card_inter.mp hAB
    have hA_K : ∀ s ∈ A.val, s ∈ K := fun s hs ↦
      (K.isRelLowerSet_faces hτK).2 (A.property.2.2.1 s hs).2 (A.property.2.2.1 s hs).1
    have hB_K : ∀ s ∈ B.val, s ∈ K := fun s hs ↦
      (K.isRelLowerSet_faces hτK).2 (B.property.2.2.1 s hs).2 (B.property.2.2.1 s hs).1
    refine ih.tail (ridgeAdjacent_iff_card_inter.mpr ⟨fun heq ↦ hne ?_, ?_⟩)
    · ext s
      constructor <;> intro hs
      · exact Finset.mem_subtype.mp
          ((Finset.ext_iff.mp heq ⟨s, hA_K s hs⟩).mp (Finset.mem_subtype.mpr hs))
      · exact Finset.mem_subtype.mp
          ((Finset.ext_iff.mp heq ⟨s, hB_K s hs⟩).mpr (Finset.mem_subtype.mpr hs))
    · have hinter_card : (A.val.subtype (· ∈ K) ∩ B.val.subtype (· ∈ K)).card =
        (A.val ∩ B.val).card :=
        Finset.card_bij (fun ω _ ↦ ω.val)
          (fun _ hω ↦ Finset.mem_inter.mpr
            ⟨Finset.mem_subtype.mp (Finset.mem_inter.mp hω).1,
              Finset.mem_subtype.mp (Finset.mem_inter.mp hω).2⟩)
          (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun s hs ↦ ⟨⟨s, hA_K s (Finset.mem_inter.mp hs).1⟩,
            Finset.mem_inter.mpr ⟨Finset.mem_subtype.mpr (Finset.mem_inter.mp hs).1,
              Finset.mem_subtype.mpr (Finset.mem_inter.mp hs).2⟩, rfl⟩)
      exact hinter_card.trans hinter

/-- **Barycentric subdivision of a strong pseudomanifold**: if `K` is a (strong)
$d$-pseudomanifold, then its first barycentric subdivision is a (strong) $d$-pseudomanifold. -/
theorem IsPseudomanifold.barycentricSubdivision
    {K : _root_.PreAbstractSimplicialComplex ι} {d : ℕ}
    (hK : K.IsPseudomanifold d) :
    (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
      K).toPreAbstractSimplicialComplex.IsPseudomanifold d := by
  classical
  let B :=
    (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
      K).toPreAbstractSimplicialComplex
  refine isPseudomanifold_iff.mpr ⟨hK.isWeakPseudomanifold.barycentricSubdivision, fun S₁ S₂ ↦ ?_⟩
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · by_cases heq : S₁ = S₂
    · exact heq ▸ Relation.ReflTransGen.refl
    · refine Relation.ReflTransGen.single (ridgeAdjacent_iff_card_inter.mpr ⟨?_, ?_⟩)
      · exact fun h ↦ heq (Subtype.ext h)
      · rw [Finset.card_eq_zero, ← Finset.disjoint_iff_inter_eq_empty, Finset.disjoint_left]
        intro x hx₁ hx₂
        obtain ⟨u, hu⟩ := Finset.card_eq_one.mp S₁.property.2
        obtain ⟨v, hv⟩ := Finset.card_eq_one.mp S₂.property.2
        have h1 : x = u := Finset.mem_singleton.mp (hu ▸ hx₁)
        have h2 : x = v := Finset.mem_singleton.mp (hv ▸ hx₂)
        exact heq (Subtype.ext (by rw [hu, hv, ← h1, ← h2]))
  · -- Step 1: Extract the top `d`-simplex `τᵢ` and full flag inside `τᵢ` for each `d`-simplex `Sᵢ`.
    have getTop : ∀ Sf : {σ : Finset (TauCeti.SetLike.Face K) // σ ∈ B ∧ σ.card = d + 1},
        ∃ τ : {σ : Finset ι // σ ∈ K ∧ σ.card = d + 1},
          IsFullFlag τ.val d (Sf.val.image Subtype.val) ∧
          (Sf.val.image Subtype.val).subtype (· ∈ K) = Sf.val := by
      intro Sf
      have hSB := Sf.property.1
      rw [_root_.AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
        TauCeti.PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff] at hSB
      obtain ⟨τf, _, hτf_max⟩ := hSB.2.exists_isGreatest Sf.val.finite_toSet hSB.1
      let F := Sf.val.image Subtype.val
      have hinj : Set.InjOn Subtype.val (Sf.val : Set (TauCeti.SetLike.Face K)) :=
        Subtype.val_injective.injOn
      have hFcard : F.card = d + 1 := (Finset.card_image_of_injOn hinj).trans Sf.property.2
      have hFchain : IsChain (· ⊆ ·) (↑F : Set (Finset ι)) := by
        intro a ha b hb _
        obtain ⟨a', ha', rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨b', hb', rfl⟩ := Finset.mem_image.mp hb
        exact hSB.2.total ha' hb'
      have hFsub_τ : ∀ s ∈ F, s.Nonempty ∧ s ⊆ τf.val := fun s hs ↦ by
        obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.mp hs
        exact ⟨(K.isRelLowerSet_faces ω.property).1, hτf_max hω⟩
      have hmaps : F.image Finset.card ⊆ Finset.Icc 1 τf.val.card := fun k hk ↦ by
        obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hk
        exact Finset.mem_Icc.mpr ⟨Finset.card_pos.mpr (hFsub_τ s hs).1,
          Finset.card_le_card (hFsub_τ s hs).2⟩
      have hτf_card : τf.val.card = d + 1 := by
        have hle1 : d + 1 ≤ τf.val.card := by
          calc d + 1 = F.card := hFcard.symm
            _ = (F.image Finset.card).card :=
                (Finset.card_image_of_injOn (injOn_card_of_isChain_subset hFchain)).symm
            _ ≤ (Finset.Icc 1 τf.val.card).card := Finset.card_le_card hmaps
            _ = τf.val.card := by simp
        exact le_antisymm (hK.isWeakPseudomanifold.isPure.card_le τf.property) hle1
      have hFfull : IsFullFlag τf.val d F := ⟨hSB.1.image _, hFchain, hFsub_τ, hFcard⟩
      have hsub_eq : F.subtype (· ∈ K) = Sf.val := by
        ext ω
        simp only [F, Finset.mem_subtype, Finset.mem_image]
        exact ⟨fun ⟨ω', hω', heq⟩ ↦ Subtype.ext heq ▸ hω', fun hω ↦ ⟨ω, hω, rfl⟩⟩
      exact ⟨⟨τf.val, τf.property, hτf_card⟩, hFfull, hsub_eq⟩
    obtain ⟨τ₁, hF₁, heq₁⟩ := getTop S₁
    obtain ⟨τ₂, hF₂, heq₂⟩ := getTop S₂
    -- Step 2: Lift a ridge-adjacent gallery in `K` from `τ₁` to `τ₂` using flag connectivity.
    have hreach : ∀ {τ : {σ : Finset ι // σ ∈ K ∧ σ.card = d + 1}},
        Relation.ReflTransGen (fun a b : {σ : Finset ι // σ ∈ K ∧ σ.card = d + 1} ↦
          RidgeAdjacent d a.val b.val) τ₁ τ →
        ∃ F : Finset (Finset ι), ∃ hF : IsFullFlag τ.val d F,
          Relation.ReflTransGen
            (fun σ₁ σ₂ : {σ : Finset (TauCeti.SetLike.Face K) // σ ∈ B ∧ σ.card = d + 1} ↦
              RidgeAdjacent d σ₁.val σ₂.val)
            S₁ ⟨F.subtype (· ∈ K), lift_isFullFlag τ.property.1 τ.property.2 hF⟩ := by
      intro τ hgal
      induction hgal using Relation.ReflTransGen.rec with
      | refl =>
        refine ⟨S₁.val.image Subtype.val, hF₁, ?_⟩
        have hsub : (⟨(S₁.val.image Subtype.val).subtype (· ∈ K),
            lift_isFullFlag τ₁.property.1 τ₁.property.2 hF₁⟩ :
            {σ : Finset (TauCeti.SetLike.Face K) // σ ∈ B ∧ σ.card = d + 1}) = S₁ :=
          Subtype.ext heq₁
        simpa only [hsub] using Relation.ReflTransGen.refl
      | @tail τ_a τ_b _ hstep ih =>
        obtain ⟨Fa, hFa, hreach_a⟩ := ih
        obtain ⟨hne_ab, hinter_ab⟩ := ridgeAdjacent_iff_card_inter.mp hstep
        let ρ₀ := τ_a.val ∩ τ_b.val
        have hρ₀_card : ρ₀.card = d := hinter_ab
        have hρ₀_ne : ρ₀.Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨Φ, _, hΦ_card, hΦ_chain, hΦ_mem⟩ :=
          exists_full_chain_of_subset (d := d - 1) (by rw [hρ₀_card]; omega) d {ρ₀}
            (Finset.singleton_nonempty ρ₀) (by simp) (fun s hs ↦ by
              rw [Finset.mem_singleton.mp hs]
              exact ⟨hρ₀_ne, Finset.Subset.rfl⟩) (by simp)
        let Fa' := insert τ_a.val Φ
        let Fb' := insert τ_b.val Φ
        have hΦ_card_d : Φ.card = d := by omega
        obtain ⟨hτa_not_Φ, hFa'⟩ := isFullFlag_insert_top τ_a.property.2 hρ₀_card
          Finset.inter_subset_left hΦ_card_d hΦ_chain hΦ_mem
        obtain ⟨_hτb_not_Φ, hFb'⟩ := isFullFlag_insert_top τ_b.property.2 hρ₀_card
          Finset.inter_subset_right hΦ_card_d hΦ_chain hΦ_mem
        have hadj_ab : RidgeAdjacent d (Fa'.subtype (· ∈ K)) (Fb'.subtype (· ∈ K)) := by
          refine ridgeAdjacent_iff_card_inter.mpr ⟨?_, ?_⟩
          · intro heq
            have hτa_mem : (⟨τ_a.val, τ_a.property.1⟩ : TauCeti.SetLike.Face K) ∈
                Fb'.subtype (· ∈ K) := by
              rw [← heq]
              exact Finset.mem_subtype.mpr (Finset.mem_insert_self _ _)
            rw [Finset.mem_subtype] at hτa_mem
            rcases Finset.mem_insert.mp hτa_mem with heq' | hτaΦ
            · exact hne_ab heq'
            · exact hτa_not_Φ hτaΦ
          · have hinter_eq : Fa'.subtype (· ∈ K) ∩ Fb'.subtype (· ∈ K) =
                Φ.subtype (· ∈ K) := by
              ext ω
              simp only [Fa', Fb', Finset.mem_inter, Finset.mem_subtype, Finset.mem_insert]
              constructor
              · rintro ⟨h1, h2⟩
                rcases h1 with h1 | h1
                · rcases h2 with h2 | h2
                  · exact absurd (h1.symm.trans h2) hne_ab
                  · exact absurd (h1 ▸ h2) hτa_not_Φ
                · exact h1
              · intro h
                exact ⟨Or.inr h, Or.inr h⟩
            rw [hinter_eq]
            have hΦK : ∀ s ∈ Φ, s ∈ K := fun s hs ↦
              (K.isRelLowerSet_faces τ_a.property.1).2
                ((hΦ_mem s hs).2.trans Finset.inter_subset_left) (hΦ_mem s hs).1
            exact (card_subtype_eq Φ (· ∈ K) hΦK).trans hΦ_card_d
        have hconn_a := lift_ridgeAdjacent_gallery τ_a.property.1 τ_a.property.2
          (IsFullFlag.connected_all τ_a.property.2 ⟨Fa, hFa⟩ ⟨Fa', hFa'⟩)
        exact ⟨Fb', hFb', (hreach_a.trans hconn_a).tail hadj_ab⟩
    -- Step 3: Connect the arrived full flag on `τ₂` to `S₂`.
    obtain ⟨F₂', hF₂', hreach₂⟩ := hreach (((isPseudomanifold_def K d).mp hK).2 τ₁ τ₂)
    have hconn₂ := lift_ridgeAdjacent_gallery τ₂.property.1 τ₂.property.2
      (IsFullFlag.connected_all τ₂.property.2 ⟨F₂', hF₂'⟩ ⟨S₂.val.image Subtype.val, hF₂⟩)
    have heq₂' : (⟨(S₂.val.image Subtype.val).subtype (· ∈ K),
        lift_isFullFlag τ₂.property.1 τ₂.property.2 hF₂⟩ :
        {σ : Finset (TauCeti.SetLike.Face K) // σ ∈ B ∧ σ.card = d + 1}) = S₂ :=
      Subtype.ext heq₂
    exact heq₂' ▸ hreach₂.trans hconn₂

end PseudomanifoldSubdivision

end PreAbstractSimplicialComplex

namespace AbstractSimplicialComplex

variable {ι : Type*}

/-- The first barycentric subdivision of a weak $d$-pseudomanifold abstract simplicial complex is
a weak $d$-pseudomanifold. -/
theorem IsWeakPseudomanifold.barycentricSubdivision
    {K : AbstractSimplicialComplex ι} {d : ℕ}
    (hK : K.IsWeakPseudomanifold d) :
    (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
      K.toPreAbstractSimplicialComplex).IsWeakPseudomanifold d := by
  rw [isWeakPseudomanifold_def]
  exact PreAbstractSimplicialComplex.IsWeakPseudomanifold.barycentricSubdivision
    ((isWeakPseudomanifold_def K d).mp hK)

/-- The first barycentric subdivision of a closed weak $d$-pseudomanifold abstract simplicial
complex is a closed weak $d$-pseudomanifold. -/
theorem IsClosedWeakPseudomanifold.barycentricSubdivision
    {K : AbstractSimplicialComplex ι} {d : ℕ}
    (hK : K.IsClosedWeakPseudomanifold d) :
    (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
      K.toPreAbstractSimplicialComplex).IsClosedWeakPseudomanifold d := by
  rw [isClosedWeakPseudomanifold_def]
  exact PreAbstractSimplicialComplex.IsClosedWeakPseudomanifold.barycentricSubdivision
    ((isClosedWeakPseudomanifold_def K d).mp hK)

/-- The first barycentric subdivision of a (strong) $d$-pseudomanifold abstract simplicial
complex is a (strong) $d$-pseudomanifold. -/
theorem IsPseudomanifold.barycentricSubdivision
    {K : AbstractSimplicialComplex ι} {d : ℕ}
    (hK : K.IsPseudomanifold d) :
    (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
      K.toPreAbstractSimplicialComplex).IsPseudomanifold d := by
  rw [isPseudomanifold_def]
  exact PreAbstractSimplicialComplex.IsPseudomanifold.barycentricSubdivision
    ((isPseudomanifold_def K d).mp hK)

end AbstractSimplicialComplex
