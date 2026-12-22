/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.SimplicialComplex.DiscreteMorseMatching
public import TauCeti.AlgebraicTopology.SimplicialComplex.Collapse.Sequence

import Mathlib.Data.Finset.Grade

/-!
# Kozlov's Discrete Morse Collapsibility Theorem and Contractibility

This module proves Kozlov's combinatorial discrete Morse characterization of simplicial
collapsibility, together with its decidability-free ideal-theoretic form, geometric contractibility
and Euler characteristic corollaries, and concrete positive and negative examples on small finite
vertex types, under standard Lean axioms.

## Main results

- `PaperLib.PreAbstractSimplicialComplex.isMorseCollapsible_augFaces_of_elementaryCollapsesTo`,
  `PaperLib.PreAbstractSimplicialComplex.isMorseCollapsible_augFaces_of_collapsesTo`: backwards
  preservation of Morse collapsibility of augmented face finsets under elementary and finite
  simplicial collapses.
- `PaperLib.PreAbstractSimplicialComplex.collapsible_iff_isMorseCollapsible`: Kozlov's discrete
  Morse collapsibility theorem for finite nonempty simplicial precomplexes via `K.augFaces`.
- `PaperLib.PreAbstractSimplicialComplex.coe_faceIdeal_eq_image_augFaces`,
  `PaperLib.PreAbstractSimplicialComplex.isMorseCollapsible_augFaces_iff_faceIdeal`,
  `PaperLib.PreAbstractSimplicialComplex.collapsible_iff_setIsMorseCollapsible`: identification of
  `K.faceIdeal` with the set-coercion image of `K.augFaces` and the decidability-free ideal form
  of Kozlov's theorem.
- `PaperLib.PreAbstractSimplicialComplex.contractibleSpace_of_isMorseCollapsible`,
  `PaperLib.PreAbstractSimplicialComplex.contractibleSpace_realization_of_isMorseCollapsible`,
  `PaperLib.PreAbstractSimplicialComplex.contractibleSpace_of_setIsMorseCollapsible`,
  `PaperLib.PreAbstractSimplicialComplex.contractibleSpace_realization_of_setIsMorseCollapsible`,
  `PaperLib.PreAbstractSimplicialComplex.reducedEulerChar_eq_zero_of_setIsMorseCollapsible`,
  `PaperLib.PreAbstractSimplicialComplex.eulerChar_eq_one_of_setIsMorseCollapsible`:
  contractibility of subcomplex polyhedra and full geometric realizations and Euler characteristic
  corollaries.
- `PaperLib.PreAbstractSimplicialComplex.isMorseCollapsible_simplex_pair_fin_two`,
  `PaperLib.PreAbstractSimplicialComplex.collapsible_simplex_pair_fin_two`,
  `PaperLib.PreAbstractSimplicialComplex.not_isMorseCollapsible_simplexBoundary_fin_three`,
  `PaperLib.PreAbstractSimplicialComplex.not_collapsible_simplexBoundary_fin_three`: concrete
  collapsible and non-collapsible examples on `Fin 2` and `Fin 3`.

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Algorithms and Computation in Mathematics 21,
  Springer-Verlag, Berlin, 2007, doi:10.1007/978-3-540-71962-5.
* R. Forman, *Morse Theory for Cell Complexes*, Advances in Mathematics 134 (1998), no. 1,
  90–145, doi:10.1006/aima.1997.1650.
* J. Jonsson, *Simplicial Complexes of Graphs*, Lecture Notes in Mathematics 1928,
  Springer-Verlag, Berlin, 2007, doi:10.1007/978-3-540-75859-4.
* M. M. Cohen, *A Course in Simple-Homotopy Theory*, Graduate Texts in Mathematics 10,
  Springer-Verlag, New York, 1973, doi:10.1007/978-1-4684-9372-6.
* Darij Grinberg, *The Elser nuclei sum revisited*, arXiv:2009.11527 (2020) (source licensed
  under CC0 1.0).

## Tags

simplicial complex, discrete Morse theory, collapsibility, Kozlov theorem, contractible space
-/

public section

open _root_.PreAbstractSimplicialComplex

namespace PaperLib.PreAbstractSimplicialComplex

section Kozlov

variable {ι : Type*}

private theorem mem_augFaces_iff_of_mem_iff_ne [DecidableEq ι]
    {K L : PreAbstractSimplicialComplex ι} (hK : K.faces.Finite) (hL : L.faces.Finite)
    {σ τ : Finset ι} (hσK : σ ∈ K) (hτK : τ ∈ K)
    (hmemL : ∀ ω : Finset ι, ω ∈ L ↔ ω ∈ K ∧ ω ≠ σ ∧ ω ≠ τ) (ω : Finset ι) :
    ω ∈ L.augFaces hL ↔ ω ∈ K.augFaces hK ∧ ω ≠ σ ∧ ω ≠ τ := by
  rw [mem_augFaces_iff, mem_augFaces_iff, hmemL]
  have hσ_ne : σ ≠ ∅ := (K.isRelLowerSet_faces hσK).1.ne_empty
  have hτ_ne : τ ≠ ∅ := (K.isRelLowerSet_faces hτK).1.ne_empty
  exact ⟨fun h ↦ h.elim (fun h0 ↦ ⟨Or.inl h0, h0 ▸ hσ_ne.symm, h0 ▸ hτ_ne.symm⟩)
      fun ⟨hKω, hs, ht⟩ ↦ ⟨Or.inr hKω, hs, ht⟩,
    fun ⟨h, hs, ht⟩ ↦ h.elim Or.inl fun hKω ↦ Or.inr ⟨hKω, hs, ht⟩⟩

private theorem covBy_of_card_eq_max [DecidableEq ι]
    {K : PreAbstractSimplicialComplex ι} (hK : K.faces.Finite) {d : ℕ}
    (hmax : ∀ ω ∈ K, ω.card ≤ d) {μ : K.augFaces hK → K.augFaces hK}
    (hμ_cov : ∀ x : K.augFaces hK, (μ x : Finset ι) ⋖ x.val ∨ x.val ⋖ (μ x : Finset ι))
    {τ : Finset ι} (hτK : τ ∈ K) (hτd : τ.card = d) :
    (μ ⟨τ, mem_augFaces_of_mem hK hτK⟩ : Finset ι) ⋖ τ := by
  rcases hμ_cov ⟨τ, mem_augFaces_of_mem hK hτK⟩ with hcov | hcov
  · exact hcov
  · exfalso
    have hcov_card := Nat.covBy_iff_add_one_eq.mp hcov.card_finset
    dsimp only at hcov_card
    rcases mem_augFaces_iff.mp (μ ⟨τ, mem_augFaces_of_mem hK hτK⟩).property with h0 | hmemK
    · rw [h0, Finset.card_empty] at hcov_card; omega
    · have hmem_le := hmax _ hmemK; omega

private theorem exists_sink_of_isAcyclicMatching [DecidableEq ι]
    {K : PreAbstractSimplicialComplex ι} (hK : K.faces.Finite)
    {μ : K.augFaces hK → K.augFaces hK} (hμ : Finset.IsAcyclicMatching (K.augFaces hK) μ)
    {U : Set (Finset ι)} (hU_fin : U.Finite) (hU_ne : U.Nonempty) (hUK : ∀ τ ∈ U, τ ∈ K)
    (hU_up : ∀ τ (hτ : τ ∈ U), (μ ⟨τ, mem_augFaces_of_mem hK (hUK τ hτ)⟩ : Finset ι) ⋖ τ) :
    ∃ (τ : Finset ι) (hτ : τ ∈ U),
      ∀ ω ∈ U, ω ≠ τ → ¬ ((μ ⟨τ, mem_augFaces_of_mem hK (hUK τ hτ)⟩ : Finset ι) ⋖ ω) := by
  classical
  have hμ_cyc := (Finset.isAcyclicMatching_iff.mp hμ).2
  by_contra hno
  push Not at hno
  -- Step 1: Build an infinite orbit inside the finite set `U` by iterating a strict step map.
  have hstep : ∀ x : U, ∃ y : U, y.val ≠ x.val ∧
      (μ ⟨x.val, mem_augFaces_of_mem hK (hUK x.val x.property)⟩ : Finset ι) ⋖ y.val := fun x ↦
    let ⟨ω, hωU, hne, hcov⟩ := hno x.val x.property; ⟨⟨ω, hωU⟩, hne, hcov⟩
  let step (x : U) : U := (hstep x).choose
  obtain ⟨τ₀, hτ₀⟩ := hU_ne
  let seq (k : ℕ) : U := step^[k] ⟨τ₀, hτ₀⟩
  have hU_type_fin : Finite U := hU_fin
  -- Step 2: Extract a minimal positive period `n ≥ 2` by pigeonhole.
  obtain ⟨a₀, b₀, hab_ne, heq₀⟩ := Finite.exists_ne_map_eq_of_infinite seq
  have hex_pos : ∃ m : ℕ, 0 < m ∧ ∃ a : ℕ, seq (a + m) = seq a := by
    rcases lt_or_gt_of_ne hab_ne with hlt | hgt
    · exact ⟨b₀ - a₀, Nat.sub_pos_of_lt hlt, a₀, by rw [Nat.add_sub_of_le hlt.le, heq₀.symm]⟩
    · exact ⟨a₀ - b₀, Nat.sub_pos_of_lt hgt, b₀, by rw [Nat.add_sub_of_le hgt.le, heq₀]⟩
  let n : ℕ := Nat.find hex_pos
  obtain ⟨hn_pos, a, ha_eq⟩ := Nat.find_spec hex_pos
  have hn_ge : 2 ≤ n := by
    by_contra hlt
    have hn1 : Nat.find hex_pos = 1 := by omega
    dsimp only [seq] at ha_eq
    rw [hn1, Function.iterate_succ_apply' step] at ha_eq
    exact (hstep (seq a)).choose_spec.1 (congrArg Subtype.val ha_eq)
  -- Step 3: Turn the minimal period into an injective alternating cycle contradicting acyclicity.
  let B : Fin n → K.augFaces hK := fun i ↦
    ⟨(seq (a + i.val)).val, mem_augFaces_of_mem hK (hUK _ (seq (a + i.val)).property)⟩
  have hB_inj : Function.Injective B := fun i j hij ↦ by
    dsimp only [B] at hij
    have heq_sub : seq (a + i.val) = seq (a + j.val) :=
      Subtype.ext (congrArg (fun z : K.augFaces hK ↦ z.val) hij)
    by_contra hne_fin
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne_fin) with hlt | hgt
    · exact Nat.find_min hex_pos (m := j.val - i.val) (by omega)
        ⟨by omega, a + i.val,
          by rw [show a + i.val + (j.val - i.val) = a + j.val by omega, ← heq_sub]⟩
    · exact Nat.find_min hex_pos (m := i.val - j.val) (by omega)
        ⟨by omega, a + j.val,
          by rw [show a + j.val + (i.val - j.val) = a + i.val by omega, heq_sub]⟩
  refine hμ_cyc n hn_ge B hB_inj (fun i ↦ hU_up _ (seq (a + i.val)).property) (fun i ↦ ?_)
  have hcov_succ : (μ (B i) : Finset ι) ⋖ (seq (a + i.val + 1)).val := by
    dsimp only [seq]
    rw [show a + i.val + 1 = (a + i.val).succ from rfl, Function.iterate_succ_apply' step]
    exact (hstep (seq (a + i.val))).choose_spec.2
  have hi_lt : i.val < n := i.isLt
  by_cases hi : i.val + 1 < n
  · have hidx : (⟨(i.val + 1) % n, Nat.mod_lt _ hn_pos⟩ : Fin n) = ⟨i.val + 1, hi⟩ :=
      Fin.ext (Nat.mod_eq_of_lt hi)
    rw [hidx]; exact hcov_succ
  · have hi_eq : i.val + 1 = n := by omega
    have hidx : (⟨(i.val + 1) % n, Nat.mod_lt _ hn_pos⟩ : Fin n) = ⟨0, hn_pos⟩ :=
      Fin.ext (by dsimp; rw [hi_eq, Nat.mod_self])
    have hadd : a + i.val + 1 = a + n := by omega
    rw [hidx]; change (μ (B i) : Finset ι) ⋖ (seq (a + 0)).val
    rw [add_zero, ← ha_eq, ← hadd]; exact hcov_succ

private theorem isFreePair_of_top_sink [DecidableEq ι]
    {K : PreAbstractSimplicialComplex ι} (hK : K.faces.Finite) {d : ℕ}
    (hmax : ∀ ω ∈ K, ω.card ≤ d) {τ : Finset ι} (hτK : τ ∈ K) (hτd : τ.card = d)
    {μ : K.augFaces hK → K.augFaces hK}
    (hcov : (μ ⟨τ, mem_augFaces_of_mem hK hτK⟩ : Finset ι) ⋖ τ)
    (hsink : ∀ ω ∈ K, ω.card = d → ω ≠ τ →
      ¬ ((μ ⟨τ, mem_augFaces_of_mem hK hτK⟩ : Finset ι) ⋖ ω))
    (hd : 2 ≤ d) : IsFreePair K (μ ⟨τ, mem_augFaces_of_mem hK hτK⟩ : Finset ι) τ := by
  set σ : Finset ι := (μ ⟨τ, mem_augFaces_of_mem hK hτK⟩ : Finset ι)
  have hcardσ : σ.card + 1 = d := hτd ▸ Nat.covBy_iff_add_one_eq.mp hcov.card_finset
  have hσne : σ.Nonempty := Finset.card_pos.mp (by omega)
  have hσK : σ ∈ K :=
    (mem_augFaces_iff.mp (μ ⟨τ, mem_augFaces_of_mem hK hτK⟩).property).resolve_left hσne.ne_empty
  refine ⟨hσK, hτK, hcov.lt, fun ω hωK hσω ↦ ?_⟩
  have hle_ω : σ.card ≤ ω.card := Finset.card_le_card hσω
  have hω_le : ω.card ≤ d := hmax ω hωK
  rcases (by omega : ω.card = σ.card ∨ ω.card = d) with hcard_eq | hcard_top
  · exact Or.inl (Finset.eq_of_subset_of_card_le hσω (by omega)).symm
  · refine Or.inr ?_; by_contra hne_τ
    have hadd := Finset.card_sdiff_add_card_eq_card hσω
    exact hsink ω hωK hcard_top hne_τ (Finset.covBy_iff_card_sdiff_eq_one.mpr ⟨hσω, by omega⟩)

private theorem isMorseCollapsible_augFaces_deletion_of_matched_freePair [DecidableEq ι]
    {K : PreAbstractSimplicialComplex ι} (hK : K.faces.Finite)
    {μ : K.augFaces hK → K.augFaces hK} (hμ : Finset.IsAcyclicMatching (K.augFaces hK) μ)
    {σ τ : Finset ι} (hfree : IsFreePair K σ τ)
    (hμ_τ : (μ ⟨τ, mem_augFaces_of_mem hK hfree.upper_mem⟩ : Finset ι) = σ)
    (hK' : (deletion K σ).faces.Finite) :
    Finset.IsMorseCollapsible ((deletion K σ).augFaces hK') := by
  obtain ⟨hμ_comp, hμ_cyc⟩ := Finset.isAcyclicMatching_iff.mp hμ
  obtain ⟨hμ_inv, hμ_cov⟩ := Finset.isCompleteMatching_iff.mp hμ_comp
  have hmem_K'_aug : ∀ ω : Finset ι,
      ω ∈ (deletion K σ).augFaces hK' ↔ ω ∈ K.augFaces hK ∧ ω ≠ σ ∧ ω ≠ τ :=
    mem_augFaces_iff_of_mem_iff_ne hK hK' hfree.lower_mem hfree.upper_mem fun ω ↦ by
      rw [mem_deletion, mem_deletion_of_isFreePair K hfree]
  have hμ_σ :
      μ ⟨σ, mem_augFaces_of_mem hK hfree.lower_mem⟩ =
        ⟨τ, mem_augFaces_of_mem hK hfree.upper_mem⟩ := by
    have h1 : μ ⟨τ, mem_augFaces_of_mem hK hfree.upper_mem⟩ =
        ⟨σ, mem_augFaces_of_mem hK hfree.lower_mem⟩ := Subtype.ext hμ_τ
    rw [← h1, hμ_inv]
  let μ' : (deletion K σ).augFaces hK' → (deletion K σ).augFaces hK' := fun x ↦ by
    have hxK : x.val ∈ K.augFaces hK := ((hmem_K'_aug x.val).mp x.property).1
    refine ⟨(μ ⟨x.val, hxK⟩).val, (hmem_K'_aug _).mpr ⟨(μ ⟨x.val, hxK⟩).property, ?_, ?_⟩⟩
    · intro hEq
      have hx_eq := congrArg μ
        (Subtype.ext hEq : μ ⟨x.val, hxK⟩ = ⟨σ, mem_augFaces_of_mem hK hfree.lower_mem⟩)
      rw [hμ_inv, hμ_σ] at hx_eq
      exact ((hmem_K'_aug x.val).mp x.property).2.2 (congrArg Subtype.val hx_eq)
    · intro hEq
      have hx_eq := congrArg μ
        (Subtype.ext hEq : μ ⟨x.val, hxK⟩ = ⟨τ, mem_augFaces_of_mem hK hfree.upper_mem⟩)
      rw [hμ_inv] at hx_eq
      exact ((hmem_K'_aug x.val).mp x.property).2.1 ((congrArg Subtype.val hx_eq).trans hμ_τ)
  refine (isMorseCollapsible_augFaces_iff hK').mpr ⟨μ', Finset.isAcyclicMatching_iff.mpr
    ⟨Finset.isCompleteMatching_iff.mpr ⟨fun x ↦ Subtype.ext (by
        dsimp only [μ']; exact congrArg Subtype.val (hμ_inv ⟨x.val, _⟩)),
      fun x ↦ hμ_cov ⟨x.val, _⟩⟩, fun m hm B' hB'_inj hB'_up hB'_cyc ↦ ?_⟩⟩
  exact hμ_cyc m hm (fun i ↦ ⟨(B' i).val, ((hmem_K'_aug _).mp (B' i).property).1⟩)
    (fun i j hij ↦ hB'_inj (Subtype.ext (congrArg (fun z : K.augFaces hK ↦ z.val) hij)))
    hB'_up hB'_cyc

private theorem collapsible_of_isMorseCollapsible_aux [DecidableEq ι] :
    ∀ (n : ℕ) (K : PreAbstractSimplicialComplex ι) (hK : K.faces.Finite),
      K.faces.ncard ≤ n → K ≠ ⊥ → Finset.IsMorseCollapsible (K.augFaces hK) → K.Collapsible := by
  intro n
  induction n using Nat.strong_induction_on with | ind n ih =>
  intro K hK hcard hne hM
  obtain ⟨μ, hμ⟩ := (isMorseCollapsible_augFaces_iff hK).mp hM
  obtain ⟨hμ_comp, -⟩ := Finset.isAcyclicMatching_iff.mp hμ
  obtain ⟨hμ_inv, hμ_cov⟩ := Finset.isCompleteMatching_iff.mp hμ_comp
  -- Step 1: Compute the maximum face cardinality `d ≥ 1` of the finite nonempty complex `K`.
  have hto_ne : hK.toFinset.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    exact hne (SetLike.ext fun σ ↦ ⟨fun hσ ↦ by
      have hm : σ ∈ hK.toFinset := hK.mem_toFinset.mpr hσ
      rw [hemp] at hm; exact (Finset.notMem_empty _ hm).elim, False.elim⟩)
  let d : ℕ := hK.toFinset.sup Finset.card
  have hmax : ∀ ω ∈ K, ω.card ≤ d := fun ω hω ↦
    Finset.le_sup (f := Finset.card) (hK.mem_toFinset.mpr hω)
  obtain ⟨τ₀, hτ₀_mem, hτ₀_card⟩ := Finset.exists_mem_eq_sup hK.toFinset hto_ne Finset.card
  have hτ₀K : τ₀ ∈ K := hK.mem_toFinset.mp hτ₀_mem
  have hd_pos : 1 ≤ d := by
    have hpos := Finset.card_pos.mpr (K.isRelLowerSet_faces hτ₀K).1; omega
  -- Step 2: Base case `d ≤ 1`, where `K` must be the single-vertex complex `point v`.
  by_cases hd_le : d ≤ 1
  · have hd_eq : d = 1 := by omega
    have hμ0_cov : (∅ : Finset ι) ⋖ (μ ⟨∅, empty_mem_augFaces hK⟩ : Finset ι) :=
      (hμ_cov ⟨∅, empty_mem_augFaces hK⟩).elim
        (fun hcov ↦ absurd hcov.lt not_lt_bot) id
    obtain ⟨v, _, hv_eq⟩ := Finset.covBy_iff_exists_insert.mp hμ0_cov
    have hv_eq' : ({v} : Finset ι) = (μ ⟨∅, empty_mem_augFaces hK⟩ : Finset ι) := by
      simpa using hv_eq
    have hvK : ({v} : Finset ι) ∈ K :=
      (mem_augFaces_iff.mp (hv_eq' ▸ (μ ⟨∅, empty_mem_augFaces hK⟩).property)).resolve_left
        (Finset.singleton_nonempty v).ne_empty
    have hK_eq : K = point v := by
      refine le_antisymm (fun σ hσK ↦ ?_) (point_le_iff.mpr hvK)
      have hσ_pos : 0 < σ.card := Finset.card_pos.mpr (K.isRelLowerSet_faces hσK).1
      have hσ_le : σ.card ≤ 1 := (hmax σ hσK).trans hd_le
      obtain ⟨w, rfl⟩ := Finset.card_eq_one.mp (by omega : σ.card = 1)
      have hμw_cov : (μ ⟨{w}, mem_augFaces_of_mem hK hσK⟩ : Finset ι) ⋖ ({w} : Finset ι) :=
        covBy_of_card_eq_max hK hmax hμ_cov hσK (by rw [Finset.card_singleton, hd_eq])
      have hμw_card0 : (μ ⟨{w}, mem_augFaces_of_mem hK hσK⟩ : Finset ι).card = 0 := by
        have hcov_card := Nat.covBy_iff_add_one_eq.mp hμw_cov.card_finset
        simp only [Finset.card_singleton] at hcov_card; omega
      have h_eq_v := congrArg μ (Subtype.ext (Finset.card_eq_zero.mp hμw_card0) :
        μ ⟨{w}, mem_augFaces_of_mem hK hσK⟩ = ⟨∅, empty_mem_augFaces hK⟩)
      rw [hμ_inv] at h_eq_v
      exact mem_point.mpr ((congrArg Subtype.val h_eq_v).trans hv_eq'.symm)
    exact hK_eq ▸ Collapsible.point v
  -- Step 3: Inductive step `2 ≤ d`; locate a top-dimensional sink, collapse it, and recurse.
  · have hd_ge : 2 ≤ d := by omega
    let U : Set (Finset ι) := {τ ∈ K | τ.card = d}
    have hU_up : ∀ τ (hτ : τ ∈ U),
        (μ ⟨τ, mem_augFaces_of_mem hK hτ.1⟩ : Finset ι) ⋖ τ := fun τ hτ ↦
      covBy_of_card_eq_max hK hmax hμ_cov hτ.1 hτ.2
    obtain ⟨τ, hτU, hsink⟩ := exists_sink_of_isAcyclicMatching hK (U := U) hμ
      (hK.subset fun _ h ↦ h.1) ⟨τ₀, hτ₀K, hτ₀_card.symm⟩ (fun _ h ↦ h.1) hU_up
    have hfree : IsFreePair K (μ ⟨τ, mem_augFaces_of_mem hK hτU.1⟩ : Finset ι) τ :=
      isFreePair_of_top_sink hK hmax hτU.1 hτU.2 (hU_up τ hτU)
        (fun ω hωK hωd hne_τ ↦ hsink ω ⟨hωK, hωd⟩ hne_τ) hd_ge
    let σ : Finset ι := (μ ⟨τ, mem_augFaces_of_mem hK hτU.1⟩ : Finset ι)
    let K' : PreAbstractSimplicialComplex ι := deletion K σ
    have hcoll_step : ElementaryCollapsesTo K K' := ElementaryCollapsesTo.of_isFreePair hfree rfl
    have hK' : K'.faces.Finite := hK.subset hcoll_step.le
    have hK'_ne : K' ≠ ⊥ := by
      obtain ⟨y, hyτ, hyσ⟩ := Finset.exists_of_ssubset hfree.lower_ssubset_upper
      have hnot_sub : ¬ σ ⊆ {y} := fun hsub ↦
        hyσ ((K.isRelLowerSet_faces hfree.lower_mem).1.subset_singleton_iff.mp hsub ▸
          Finset.mem_singleton_self y)
      exact fun hbot ↦ (hbot ▸ mem_deletion.mpr ⟨singleton_mem_of_mem hτU.1 hyτ, hnot_sub⟩ :
        ({y} : Finset ι) ∈ (⊥ : PreAbstractSimplicialComplex ι))
    have hM' : Finset.IsMorseCollapsible (K'.augFaces hK') :=
      isMorseCollapsible_augFaces_deletion_of_matched_freePair hK hμ hfree rfl hK'
    exact Collapsible.of_elementaryCollapsesTo hcoll_step
      (ih K'.faces.ncard (lt_of_lt_of_le (hcoll_step.ncard_faces_lt hK) hcard) K' hK'
        le_rfl hK'_ne hM')

/-- An elementary simplicial collapse `K ↘ L` preserves Morse collapsibility backwards:
if `L.augFaces hL` is Morse-collapsible, then `K.augFaces hK` is Morse-collapsible. -/
theorem isMorseCollapsible_augFaces_of_elementaryCollapsesTo [DecidableEq ι]
    {K L : PreAbstractSimplicialComplex ι} (hK : K.faces.Finite) (hL : L.faces.Finite)
    (hKL : ElementaryCollapsesTo K L) (hM : Finset.IsMorseCollapsible (L.augFaces hL)) :
    Finset.IsMorseCollapsible (K.augFaces hK) := by
  obtain ⟨σ, τ, hfree, hστ, hmemL⟩ := hKL.exists_pair
  obtain ⟨μL, hμL⟩ := (isMorseCollapsible_augFaces_iff hL).mp hM
  obtain ⟨hμL_comp, hμL_cyc⟩ := Finset.isAcyclicMatching_iff.mp hμL
  obtain ⟨hμL_inv, hμL_cov⟩ := Finset.isCompleteMatching_iff.mp hμL_comp
  have hmem_aug : ∀ ω : Finset ι, ω ∈ L.augFaces hL ↔ ω ∈ K.augFaces hK ∧ ω ≠ σ ∧ ω ≠ τ :=
    mem_augFaces_iff_of_mem_iff_ne hK hL hfree.lower_mem hfree.upper_mem hmemL
  let μK : K.augFaces hK → K.augFaces hK := fun x ↦
    if hxσ : x.val = σ then ⟨τ, mem_augFaces_of_mem hK hfree.upper_mem⟩
    else if hxτ : x.val = τ then ⟨σ, mem_augFaces_of_mem hK hfree.lower_mem⟩
    else let hxL : x.val ∈ L.augFaces hL := (hmem_aug x.val).mpr ⟨x.property, hxσ, hxτ⟩
      ⟨(μL ⟨x.val, hxL⟩).val, ((hmem_aug _).mp (μL ⟨x.val, hxL⟩).property).1⟩
  have hτσ : τ ≠ σ := hστ.ne.symm
  refine (isMorseCollapsible_augFaces_iff hK).mpr ⟨μK, Finset.isAcyclicMatching_iff.mpr
    ⟨Finset.isCompleteMatching_iff.mpr ⟨?_, ?_⟩, ?_⟩⟩
  -- Step 1: Verify `μK` is involutive.
  · intro x
    by_cases hxσ : x.val = σ
    · have h1 : μK x = ⟨τ, mem_augFaces_of_mem hK hfree.upper_mem⟩ := by simp [μK, hxσ]
      rw [h1]; exact Subtype.ext (by simp [μK, hτσ, hxσ])
    · by_cases hxτ : x.val = τ
      · have h1 : μK x = ⟨σ, mem_augFaces_of_mem hK hfree.lower_mem⟩ := by simp [μK, hxτ, hτσ]
        rw [h1]; exact Subtype.ext (by simp [μK, hxτ])
      · have hxL : x.val ∈ L.augFaces hL := (hmem_aug x.val).mpr ⟨x.property, hxσ, hxτ⟩
        have h1 : μK x =
            ⟨(μL ⟨x.val, hxL⟩).val, ((hmem_aug _).mp (μL ⟨x.val, hxL⟩).property).1⟩ := by
          simp [μK, hxσ, hxτ]
        have hy_not := ((hmem_aug _).mp (μL ⟨x.val, hxL⟩).property).2
        rw [h1]; apply Subtype.ext
        simp only [μK, dite_eq_right hy_not.1, dite_eq_right hy_not.2]
        exact congrArg Subtype.val (hμL_inv ⟨x.val, hxL⟩)
  -- Step 2: Verify `μK` pairs each face with a covering neighbor.
  · intro x
    by_cases hxσ : x.val = σ
    · exact Or.inr (by simp [μK, hxσ, hστ])
    · by_cases hxτ : x.val = τ
      · exact Or.inl (by simp [μK, hxτ, hτσ, hστ])
      · have hxL : x.val ∈ L.augFaces hL := (hmem_aug x.val).mpr ⟨x.property, hxσ, hxτ⟩
        simpa [μK, hxσ, hxτ] using hμL_cov ⟨x.val, hxL⟩
  -- Step 3: Verify acyclicity by showing no alternating cycle can visit `σ` or `τ`.
  · intro n hn B hB_inj hB_up hB_cyc
    have hnot_σ : ∀ i : Fin n, (B i).val ≠ σ := fun i hi ↦ by
      have hcov_i := hB_up i; have hμ_eq : (μK (B i)).val = τ := by simp [μK, hi]
      rw [hμ_eq, hi] at hcov_i; exact hστ.lt.asymm hcov_i.lt
    have hnot_τ : ∀ i : Fin n, (B i).val ≠ τ := fun i hi ↦ by
      let j : Fin n := ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩
      have hcov_j := hB_cyc i; have hμ_eq : (μK (B i)).val = σ := by simp [μK, hi, hτσ]
      rw [hμ_eq] at hcov_j
      have hj_ne : (B j).val ≠ ∅ := fun hj0 ↦ by rw [hj0] at hcov_j; exact not_lt_bot hcov_j.lt
      have hjK : (B j).val ∈ K := (mem_augFaces_iff.mp (B j).property).resolve_left hj_ne
      rcases hfree.eq_lower_or_eq_upper hjK hcov_j.le with hjσ | hjτ
      · exact hnot_σ j hjσ
      · have hmod : (i.val + 1) % n = i.val :=
          congrArg Fin.val (hB_inj (Subtype.ext (hjτ.trans hi.symm)))
        by_cases hlt : i.val + 1 < n
        · rw [Nat.mod_eq_of_lt hlt] at hmod; omega
        · have hi_last : i.val + 1 = n := by omega
          rw [hi_last, Nat.mod_self] at hmod; omega
    let BL : Fin n → L.augFaces hL :=
      fun i ↦ ⟨(B i).val, (hmem_aug _).mpr ⟨(B i).property, hnot_σ i, hnot_τ i⟩⟩
    refine hμL_cyc n hn BL
      (fun i j hij ↦ hB_inj (Subtype.ext (congrArg (fun z : L.augFaces hL ↦ z.val) hij)))
      (fun i ↦ ?_) (fun i ↦ ?_)
    · have hμ_eq : (μK (B i)).val = (μL (BL i)).val := by simp [μK, hnot_σ i, hnot_τ i, BL]
      simpa only [hμ_eq] using hB_up i
    · have hμ_eq : (μK (B i)).val = (μL (BL i)).val := by simp [μK, hnot_σ i, hnot_τ i, BL]
      simpa only [hμ_eq] using hB_cyc i

/-- Finite simplicial collapses preserve Morse collapsibility backwards: if `CollapsesTo K L`
and `L.augFaces hL` is Morse-collapsible, then `K.augFaces hK` is Morse-collapsible. -/
theorem isMorseCollapsible_augFaces_of_collapsesTo [DecidableEq ι]
    {K L : PreAbstractSimplicialComplex ι} (hK : K.faces.Finite) (hL : L.faces.Finite)
    (hKL : CollapsesTo K L) (hM : Finset.IsMorseCollapsible (L.augFaces hL)) :
    Finset.IsMorseCollapsible (K.augFaces hK) := by
  revert hK hL hM
  induction hKL using CollapsesTo.trans_induction_on with
  | refl => intro _ _ hM; exact hM
  | single h =>
    intro hK hL hM; exact isMorseCollapsible_augFaces_of_elementaryCollapsesTo hK hL h hM
  | @trans A B C hAB _ ihAB ihBC =>
    intro hA hC hM
    have hB : B.faces.Finite := hA.subset hAB.le
    exact ihAB hA hB (ihBC hB hC hM)

/-- **Kozlov's discrete Morse collapsibility theorem**: a finite nonempty simplicial precomplex
`K` is collapsible iff its augmented face finset `K.augFaces hK` is Morse-collapsible. -/
theorem collapsible_iff_isMorseCollapsible [DecidableEq ι] {K : PreAbstractSimplicialComplex ι}
    (hK : K.faces.Finite) (hne : K ≠ ⊥) :
    K.Collapsible ↔ Finset.IsMorseCollapsible (K.augFaces hK) :=
  ⟨fun hcoll ↦ let ⟨v, hv⟩ := collapsible_iff.mp hcoll
    isMorseCollapsible_augFaces_of_collapsesTo hK (faces_finite_point v) hv
      (isMorseCollapsible_augFaces_point v),
   fun hM ↦ collapsible_of_isMorseCollapsible_aux K.faces.ncard K hK le_rfl hne hM⟩

/-- For a finite-face precomplex `K`, the carrier `(K.faceIdeal : Set (Set ι))` coincides with the
set-coercion image of the finite family `K.augFaces hK`. -/
theorem coe_faceIdeal_eq_image_augFaces [DecidableEq ι] {K : PreAbstractSimplicialComplex ι}
    (hK : K.faces.Finite) :
    (K.faceIdeal : Set (Set ι)) =
      (((↑) : Finset ι → Set ι) '' ((K.augFaces hK : Finset (Finset ι)) : Set (Finset ι))) := by
  ext S
  simp only [SetLike.mem_coe, Set.mem_image]
  refine ⟨fun hS ↦ ?_, ?_⟩
  · have hVfin : ({x : ι | ({x} : Finset ι) ∈ K} : Set ι).Finite := by
      have himg : ((fun x : ι ↦ ({x} : Finset ι)) '' {x : ι | ({x} : Finset ι) ∈ K}).Finite :=
        hK.subset fun _ ⟨_, hx, hσ⟩ ↦ hσ ▸ hx
      exact himg.of_finite_image Finset.singleton_injective.injOn
    have hSsub : S ⊆ {x : ι | ({x} : Finset ι) ∈ K} := fun x hx ↦
      mem_faceIdeal_iff.mp hS (Finset.singleton_nonempty x)
        (Finset.coe_singleton x ▸ Set.singleton_subset_iff.mpr hx)
    have hSfin : S.Finite := hVfin.subset hSsub
    refine ⟨hSfin.toFinset, mem_augFaces_iff_coe_mem_faceIdeal.mpr ?_, hSfin.coe_toFinset⟩
    simpa only [Set.Finite.coe_toFinset] using hS
  · rintro ⟨σ, hσ, rfl⟩
    exact mem_augFaces_iff_coe_mem_faceIdeal.mp hσ

/-- For any finite-face precomplex `K`, `K.augFaces hK` is Morse-collapsible iff
`(K.faceIdeal : Set (Set ι))` is Morse-collapsible. -/
theorem isMorseCollapsible_augFaces_iff_faceIdeal [DecidableEq ι]
    {K : PreAbstractSimplicialComplex ι} (hK : K.faces.Finite) :
    Finset.IsMorseCollapsible (K.augFaces hK) ↔
      Set.IsMorseCollapsible (K.faceIdeal : Set (Set ι)) := by
  rw [Finset.isMorseCollapsible_iff_set, coe_faceIdeal_eq_image_augFaces hK]

/-- **Kozlov's discrete Morse collapsibility theorem** (ideal form): a finite nonempty simplicial
precomplex `K` is collapsible iff `(K.faceIdeal : Set (Set ι))` is Morse-collapsible, without
requiring decidable equality on `ι`. -/
theorem collapsible_iff_setIsMorseCollapsible {K : PreAbstractSimplicialComplex ι}
    (hK : K.faces.Finite) (hne : K ≠ ⊥) :
    K.Collapsible ↔ Set.IsMorseCollapsible (K.faceIdeal : Set (Set ι)) := by
  classical
  exact (collapsible_iff_isMorseCollapsible hK hne).trans
    (isMorseCollapsible_augFaces_iff_faceIdeal hK)

end Kozlov

section TopologyAndEuler

variable {ι : Type*}

/-- The polyhedron of a finite nonempty precomplex with Morse-collapsible augmented face finset is
contractible inside any containing weak realization. -/
theorem contractibleSpace_of_isMorseCollapsible [DecidableEq ι]
    {K : PreAbstractSimplicialComplex ι} {A : AbstractSimplicialComplex ι}
    (hKA : K ≤ A.toPreAbstractSimplicialComplex) (hne : K ≠ ⊥) (hK : K.faces.Finite)
    (hM : Finset.IsMorseCollapsible (K.augFaces hK)) :
    ContractibleSpace {x : AbstractSimplicialComplex.Realization A // x.val.support ∈ K} :=
  ((collapsible_iff_isMorseCollapsible hK hne).mpr hM).contractibleSpace hKA

/-- The geometric realization of an abstract simplicial complex `A` whose underlying precomplex is
finite, nonempty, and has Morse-collapsible augmented face finset is contractible. -/
theorem contractibleSpace_realization_of_isMorseCollapsible [DecidableEq ι]
    {K : PreAbstractSimplicialComplex ι} {A : AbstractSimplicialComplex ι}
    (hKA : K = A.toPreAbstractSimplicialComplex) (hne : K ≠ ⊥) (hK : K.faces.Finite)
    (hM : Finset.IsMorseCollapsible (K.augFaces hK)) :
    ContractibleSpace (AbstractSimplicialComplex.Realization A) :=
  (hKA ▸ ((collapsible_iff_isMorseCollapsible hK hne).mpr hM)).contractibleSpace_realization

/-- The polyhedron of a finite nonempty precomplex whose face ideal is Morse-collapsible is
contractible inside any containing weak realization, without requiring decidable equality. -/
theorem contractibleSpace_of_setIsMorseCollapsible
    {K : PreAbstractSimplicialComplex ι} {A : AbstractSimplicialComplex ι}
    (hKA : K ≤ A.toPreAbstractSimplicialComplex) (hne : K ≠ ⊥) (hK : K.faces.Finite)
    (hM : Set.IsMorseCollapsible (K.faceIdeal : Set (Set ι))) :
    ContractibleSpace {x : AbstractSimplicialComplex.Realization A // x.val.support ∈ K} :=
  ((collapsible_iff_setIsMorseCollapsible hK hne).mpr hM).contractibleSpace hKA

/-- The geometric realization of an abstract simplicial complex `A` whose underlying precomplex is
finite, nonempty, and has Morse-collapsible face ideal is contractible. -/
theorem contractibleSpace_realization_of_setIsMorseCollapsible
    {K : PreAbstractSimplicialComplex ι} {A : AbstractSimplicialComplex ι}
    (hKA : K = A.toPreAbstractSimplicialComplex) (hne : K ≠ ⊥) (hK : K.faces.Finite)
    (hM : Set.IsMorseCollapsible (K.faceIdeal : Set (Set ι))) :
    ContractibleSpace (AbstractSimplicialComplex.Realization A) :=
  (hKA ▸ ((collapsible_iff_setIsMorseCollapsible hK hne).mpr hM)).contractibleSpace_realization

/-- A finite-face precomplex whose face ideal is Morse-collapsible has reduced Euler
characteristic `0`. -/
theorem reducedEulerChar_eq_zero_of_setIsMorseCollapsible
    {K : PreAbstractSimplicialComplex ι} (hK : K.faces.Finite)
    (hM : Set.IsMorseCollapsible (K.faceIdeal : Set (Set ι))) : K.reducedEulerChar = 0 := by
  classical
  exact reducedEulerChar_eq_zero_of_isMorseCollapsible hK
    ((isMorseCollapsible_augFaces_iff_faceIdeal hK).mpr hM)

/-- A finite-face precomplex whose face ideal is Morse-collapsible has Euler characteristic `1`. -/
theorem eulerChar_eq_one_of_setIsMorseCollapsible
    {K : PreAbstractSimplicialComplex ι} (hK : K.faces.Finite)
    (hM : Set.IsMorseCollapsible (K.faceIdeal : Set (Set ι))) : K.eulerChar = 1 := by
  classical
  exact eulerChar_eq_one_of_isMorseCollapsible hK
    ((isMorseCollapsible_augFaces_iff_faceIdeal hK).mpr hM)

end TopologyAndEuler

section Examples

/-- The `1`-simplex `simplex {0, 1}` on `Fin 2` has a Morse-collapsible augmented face finset via
the explicit involution toggling `0`. -/
theorem isMorseCollapsible_simplex_pair_fin_two
    (hfin : (simplex ({0, 1} : Finset (Fin 2))).faces.Finite :=
      finite_faces_simplex ({0, 1} : Finset (Fin 2))) :
    Finset.IsMorseCollapsible ((simplex ({0, 1} : Finset (Fin 2))).augFaces hfin) := by
  let K : PreAbstractSimplicialComplex (Fin 2) := simplex {0, 1}
  let μ : K.augFaces hfin → K.augFaces hfin := fun x ↦
    if h0 : (0 : Fin 2) ∈ x.val then
      ⟨x.val.erase 0, (x.val.erase 0).eq_empty_or_nonempty.elim
        (fun h0e ↦ h0e ▸ empty_mem_augFaces hfin)
        fun hne ↦ mem_augFaces_of_mem hfin (mem_simplex.mpr ⟨hne, (Finset.erase_subset 0 _).trans
          ((mem_augFaces_iff.mp x.property).elim (fun hx0 ↦ absurd (hx0 ▸ h0)
              (Finset.notMem_empty 0))
            fun hxK ↦ (mem_simplex.mp hxK).2)⟩)⟩
    else
      ⟨insert 0 x.val, mem_augFaces_of_mem hfin (mem_simplex.mpr ⟨Finset.insert_nonempty 0 x.val,
        Finset.insert_subset (Finset.mem_insert_self 0 {1})
          ((mem_augFaces_iff.mp x.property).elim (fun hx0 ↦ hx0 ▸ Finset.empty_subset _)
            fun hxK ↦ (mem_simplex.mp hxK).2)⟩)⟩
  refine (isMorseCollapsible_augFaces_iff hfin).mpr ⟨μ, Finset.isAcyclicMatching_iff.mpr
    ⟨Finset.isCompleteMatching_iff.mpr ⟨?_, ?_⟩, ?_⟩⟩
  · intro x; by_cases h0 : (0 : Fin 2) ∈ x.val
    · exact Subtype.ext (by simp [μ, h0, Finset.insert_erase h0])
    · exact Subtype.ext (by simp [μ, h0, Finset.erase_insert h0])
  · intro x; by_cases h0 : (0 : Fin 2) ∈ x.val
    · refine Or.inl ?_; simp only [μ, dite_eq_left h0]; exact Finset.erase_covBy h0
    · refine Or.inr ?_; simp only [μ, dite_eq_right h0]; exact Finset.covBy_insert h0
  · intro n hn B hB_inj hB_up hB_cyc
    have h0_in : ∀ i : Fin n, (0 : Fin 2) ∈ (B i).val := fun i ↦ by
      by_contra hnot
      have hcov := hB_up i
      have hμ_eq : (μ (B i) : Finset (Fin 2)) = insert 0 (B i).val := by simp [μ, hnot]
      rw [hμ_eq] at hcov; exact (Finset.ssubset_insert hnot).not_gt hcov.lt
    have hB01 : B ⟨0, by omega⟩ = B ⟨1, by omega⟩ := by
      have hcov := hB_cyc ⟨0, by omega⟩
      have hμ_eq : (μ (B ⟨0, by omega⟩) : Finset (Fin 2)) = (B ⟨0, by omega⟩).val.erase 0 := by
        simp [μ, h0_in ⟨0, by omega⟩]
      have hj_eq : (⟨(0 + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = ⟨1, by omega⟩ :=
        Fin.ext (Nat.mod_eq_of_lt (by omega))
      rw [hμ_eq, hj_eq] at hcov
      exact Subtype.ext (Finset.eq_of_mem_of_erase_covBy (h0_in ⟨0, by omega⟩) (h0_in ⟨1, by omega⟩)
        hcov)
    exact (by simp [Fin.ext_iff] : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩) (hB_inj hB01)

/-- The `1`-simplex `simplex {0, 1}` on `Fin 2` is collapsible via Kozlov's theorem. -/
theorem collapsible_simplex_pair_fin_two : (simplex ({0, 1} : Finset (Fin 2))).Collapsible := by
  have hne : simplex ({0, 1} : Finset (Fin 2)) ≠ ⊥ := fun hbot ↦
    (hbot ▸ mem_simplex.mpr ⟨Finset.singleton_nonempty 0, by decide⟩ :
      ({0} : Finset (Fin 2)) ∈ (⊥ : PreAbstractSimplicialComplex (Fin 2)))
  exact (collapsible_iff_isMorseCollapsible (finite_faces_simplex _) hne).mpr
    (isMorseCollapsible_simplex_pair_fin_two (finite_faces_simplex _))

/-- The simplex boundary `simplexBoundary {0, 1, 2}` on `Fin 3` has `7` augmented faces (odd
cardinality) and hence is not Morse-collapsible. -/
theorem not_isMorseCollapsible_simplexBoundary_fin_three
    (hfin : (simplexBoundary ({0, 1, 2} : Finset (Fin 3))).faces.Finite :=
      finite_faces_simplexBoundary ({0, 1, 2} : Finset (Fin 3))) :
    ¬ Finset.IsMorseCollapsible ((simplexBoundary ({0, 1, 2} : Finset (Fin 3))).augFaces hfin) := by
  intro hM
  obtain ⟨_, hμ⟩ := (isMorseCollapsible_augFaces_iff hfin).mp hM
  have heven := Finset.even_card_of_isCompleteMatching (Finset.isAcyclicMatching_iff.mp hμ).1
  have heq : (simplexBoundary ({0, 1, 2} : Finset (Fin 3))).augFaces hfin =
      (Finset.univ : Finset (Fin 3)).powerset.filter fun σ ↦ σ ≠ {0, 1, 2} := by
    ext σ
    have huniv : ({0, 1, 2} : Finset (Fin 3)) = Finset.univ := by decide
    rw [mem_augFaces_iff, mem_simplexBoundary, Finset.mem_filter, Finset.mem_powerset,
      Finset.ssubset_iff_subset_ne]
    refine ⟨fun h ↦ h.elim (fun h0 ↦ ⟨Finset.subset_univ _, h0 ▸ by decide⟩)
        fun ⟨_, _, hne⟩ ↦ ⟨Finset.subset_univ _, hne⟩,
      fun ⟨hsub, hne⟩ ↦ σ.eq_empty_or_nonempty.elim Or.inl
        fun hσne ↦ Or.inr ⟨hσne, huniv ▸ hsub, hne⟩⟩
  have hcard : ((simplexBoundary ({0, 1, 2} : Finset (Fin 3))).augFaces hfin).card = 7 := by
    rw [heq]; decide
  rw [hcard] at heven; exact (by decide : ¬ Even 7) heven

/-- By Kozlov's theorem, `simplexBoundary {0, 1, 2}` on `Fin 3` is not collapsible. -/
theorem not_collapsible_simplexBoundary_fin_three :
    ¬ (simplexBoundary ({0, 1, 2} : Finset (Fin 3))).Collapsible := by
  intro hcoll
  have hne : simplexBoundary ({0, 1, 2} : Finset (Fin 3)) ≠ ⊥ := fun hbot ↦
    (hbot ▸ mem_simplexBoundary.mpr ⟨Finset.singleton_nonempty 0, by decide⟩ :
      ({0} : Finset (Fin 3)) ∈ (⊥ : PreAbstractSimplicialComplex (Fin 3)))
  exact not_isMorseCollapsible_simplexBoundary_fin_three (finite_faces_simplexBoundary _)
    ((collapsible_iff_isMorseCollapsible (finite_faces_simplexBoundary _) hne).mp hcoll)

end Examples

end PaperLib.PreAbstractSimplicialComplex
