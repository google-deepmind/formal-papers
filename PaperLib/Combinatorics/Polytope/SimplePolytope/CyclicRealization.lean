/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Polytope.SimplePolytope.CyclicDual
public import PaperLib.Combinatorics.SimplePolytope.FaceVector
public import PaperLib.Combinatorics.SimplePolytope.Homeomorph

import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-!
# Slice-and-Cap Geometric Realization of Macaulay $M$-Sequences

This module completes the core geometric step of the Billera--Lee (1981) sufficiency construction:
for every $k \ge 1$ and every Macaulay sequence $g : \mathbb{N} \to \mathbb{N}$ up to degree $k$
with $m = g_1 \ge 1$ (`PaperLib.SimplePolytope.IsMacaulaySeq`), slicing and capping the centered
polar dual cyclic polytope `mcDual t` along the separating hyperplane $z' \cdot y = 1$
simultaneously constructs:
- a compact simple $2k$-dimensional slice polytope $P_{\mathrm{even}} \subset \mathbb{R}^{2k}$ on
  $n = m + 2k + 1$ facets, and
- a compact simple $(2k + 1)$-dimensional cap polytope
  $P_{\mathrm{odd}} \subset \mathbb{R}^{2k + 1}$ on $n + 1$ facets,
both having lower-half $h$-vector $h_i = \sum_{r = 0}^i g_r$ for all $0 \le i \le k$.

## Main results

- `PaperLib.SimplePolytope.exists_slice_and_cap_of_isMacaulaySeq`: simultaneous even-dimensional
  slice and odd-dimensional cap realization of any `IsMacaulaySeq k g` with `1 ≤ k` and `1 ≤ g 1`.

## References

* L. J. Billera and C. W. Lee, *A proof of the sufficiency of McMullen's conditions for
  $f$-vectors of simplicial convex polytopes*, J. Combin. Theory Ser. A **31** (1981), 237--255.
* David Allen, José J. La Luz, Guarionex Salivia, Jonathan Hardwick, *Non-detectable patterns
  hidden within sequences of bits*, arXiv:2405.03587 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.SimplePolytope

open Finset _root_.CombPolytope _root_.GeomHPolytope
open scoped Matrix

private lemma exists_mem_blFacet_even {k : ℕ} (hk : 1 ≤ k) {g : ℕ → ℕ}
    (hg : IsMacaulaySeq k g) (_hm : 1 ≤ g 1) :
    let m := g 1
    let n := m + 2 * k + 1
    ∀ i : Fin n, ∃ e ∈ macaulayOrderIdeal k g, i ∈ blFacet (2 * k) m e := by
  intro m n i
  by_cases him : m ≤ i.val
  · refine ⟨0, zero_mem_macaulayOrderIdeal hg, ?_⟩
    rw [mem_blFacet_iff]
    by_cases hlast : i.val = m + 2 * k
    · exact Or.inr (Or.inl hlast)
    · have hj_lt : (i.val - m) / 2 < (2 * k) / 2 := by have := i.isLt; omega
      refine Or.inl ⟨⟨(i.val - m) / 2, hj_lt⟩, ?_⟩
      have hrk : blRank (0 : Fin m →₀ ℕ) ((i.val - m) / 2) = m :=
        (blRank_eq_m_iff 0 _).mpr (by simp)
      dsimp only; rw [blPairLeft_eq, hrk]
      have hmod : (2 * k) % 2 = 0 := by omega
      rw [hmod]; omega
  · let a : Fin m := ⟨i.val, by omega⟩
    let e : Fin m →₀ ℕ := Finsupp.single a 1
    have he_mem : e ∈ macaulayOrderIdeal k g := by
      let U : Finset (Fin m →₀ ℕ) := Finset.univ.image fun b : Fin m ↦ Finsupp.single b 1
      have hsub : (macaulayOrderIdeal k g).filter (fun u ↦ u.degree = 1) ⊆ U := by
        intro u hu
        have hdeg1 : u.degree = 1 := (mem_filter.mp hu).2
        have hdeg_eq : u.degree = ∑ b : Fin m, u b := by
          rw [Finsupp.degree_apply]
          exact Finset.sum_subset (subset_univ _) fun _ _ hb ↦ by simpa using hb
        have hsum : ∑ b : Fin m, u b = 1 := by omega
        have hex : ∃ b : Fin m, 1 ≤ u b := by
          by_contra h; push Not at h
          have h0 : ∑ b : Fin m, u b = 0 := Finset.sum_eq_zero fun b _ ↦ by have := h b; omega
          omega
        obtain ⟨b, hb⟩ := hex
        have hu_eq : u = Finsupp.single b 1 := by
          have hsplit := Finset.add_sum_erase Finset.univ (fun c : Fin m ↦ u c) (mem_univ b)
          have hrest : ∑ c ∈ Finset.univ.erase b, u c = 0 := by omega
          ext c
          rw [Finsupp.single_apply]
          split_ifs with hcb
          · subst hcb; omega
          · exact Finset.sum_eq_zero_iff.mp hrest c (mem_erase.mpr ⟨hcb, mem_univ c⟩)
        exact mem_image.mpr ⟨b, mem_univ b, hu_eq.symm⟩
      have hUcard : U.card = m := by
        rw [Finset.card_image_of_injective _ (fun b₁ b₂ h ↦ by
          by_contra hne
          have h1 := congrArg (fun u : Fin m →₀ ℕ ↦ u b₁) h
          simp [hne] at h1), Finset.card_fin]
      have hFcard : ((macaulayOrderIdeal k g).filter fun u ↦ u.degree = 1).card = m :=
        card_filter_degree_macaulayOrderIdeal hg hk
      have heq : (macaulayOrderIdeal k g).filter (fun u ↦ u.degree = 1) = U :=
        Finset.eq_of_subset_of_card_le hsub (by rw [hUcard, hFcard])
      have heU : e ∈ U := mem_image.mpr ⟨a, mem_univ a, rfl⟩
      exact (mem_filter.mp (heq.symm ▸ heU)).1
    refine ⟨e, he_mem, ?_⟩
    rw [mem_blFacet_iff]
    refine Or.inl ⟨⟨0, by omega⟩, Or.inl ?_⟩
    have hrk : blRank e 0 = a.val := by
      have hpref : ∀ b : Fin m, blPrefixSum e b ≤ 0 ↔ b.val < a.val := fun b ↦ by
        rw [blPrefixSum_eq]
        by_cases hab : a ≤ b
        · have hge : 1 ≤ ∑ c ∈ Finset.univ.filter (· ≤ b), e c := by
            have ha_mem : a ∈ Finset.univ.filter (· ≤ b) := mem_filter.mpr ⟨mem_univ a, hab⟩
            have := Finset.single_le_sum (f := fun c : Fin m ↦ e c) (fun _ _ ↦ Nat.zero_le _) ha_mem
            simpa [e] using this
          have : a.val ≤ b.val := hab
          constructor <;> intro <;> omega
        · have h0 : ∑ c ∈ Finset.univ.filter (· ≤ b), e c = 0 :=
            Finset.sum_eq_zero fun c hc ↦ by
              have hcb : c ≤ b := (mem_filter.mp hc).2
              have hne : a ≠ c := fun h ↦ hab (h ▸ hcb)
              simp [e, hne]
          have : b.val < a.val := not_le.mp hab
          constructor <;> intro <;> omega
      have hiff : ∀ b : Fin m, b.val < blRank e 0 ↔ b.val < a.val := fun b ↦
        (blPrefixSum_le_iff_lt_blRank e b 0).symm.trans (hpref b)
      have hle := blRank_le e 0
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact lt_irrefl _ ((hiff ⟨blRank e 0, lt_of_lt_of_le hlt a.isLt.le⟩).mpr hlt)
      · exact lt_irrefl _ ((hiff a).mp hgt)
    dsimp only; rw [blPairLeft_eq, hrk]
    have hmod : (2 * k) % 2 = 0 := by omega
    dsimp only [a]; omega

private lemma exists_lower_galeEven_mem {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m)
    (i : Fin (m + 2 * k + 1)) :
    ∃ F : Finset (Fin (m + 2 * k + 1)),
      F.card = 2 * k + 1 ∧ IsGaleEvenSubset F ∧ ¬ IsUpperGaleEven F ∧ i ∈ F := by
  let n := m + 2 * k + 1
  by_cases hi : i.val ≤ 2 * k
  · let F : Finset (Fin n) := Finset.univ.filter fun j ↦ j.val ≤ 2 * k
    have hcard : F.card = 2 * k + 1 := by
      have hmap : F.map ⟨Fin.val, Fin.val_injective⟩ = Finset.range (2 * k + 1) := by
        ext x; simp only [F, mem_map, mem_filter, mem_univ, true_and,
          Function.Embedding.coeFn_mk, mem_range]
        exact ⟨fun ⟨j, hj, h⟩ ↦ by omega,
          fun hx ↦ ⟨⟨x, by dsimp only [n]; omega⟩, by dsimp; omega, rfl⟩⟩
      rw [← Finset.card_map ⟨Fin.val, Fin.val_injective⟩, hmap, card_range]
    have hev_gt : ∀ u ∉ F, Even ((F.filter fun j ↦ u < j).card) := fun u hu ↦ by
      have hu_gt : 2 * k < u.val := by
        by_contra hle; exact hu (mem_filter.mpr ⟨mem_univ u, not_lt.mp hle⟩)
      have hemp : F.filter (u < ·) = ∅ := by
        ext j; simp only [F, mem_filter, mem_univ, true_and, notMem_empty, iff_false, not_and]
        intro hj hlt; have : u.val < j.val := hlt; omega
      rw [hemp, card_empty]; exact Even.zero
    have hgale : IsGaleEvenSubset F := by
      rw [isGaleEvenSubset_iff]; intro u hu v hv huv
      have hu_gt : 2 * k < u.val := by
        by_contra hle; exact (mem_compl.mp hu) (mem_filter.mpr ⟨mem_univ u, not_lt.mp hle⟩)
      have hemp : F.filter (fun j ↦ u < j ∧ j < v) = ∅ := by
        ext j; simp only [F, mem_filter, mem_univ, true_and, notMem_empty, iff_false, not_and]
        intro hj hlt _; have : u.val < j.val := hlt; omega
      rw [hemp, card_empty]; exact Even.zero
    have hnotU : ¬ IsUpperGaleEven F := fun hU ↦ by
      let u : Fin n := Fin.last (m + 2 * k)
      have hu : u ∉ F := by simp [F, u]; omega
      exact (Nat.not_odd_iff_even.mpr (hev_gt u hu)) ((isUpperGaleEven_iff.mp hU).2 u hu)
    exact ⟨F, hcard, hgale, hnotU, mem_filter.mpr ⟨mem_univ i, hi⟩⟩
  · let lo := i.val - (2 * k - 1)
    let B : Finset (Fin n) := Finset.univ.filter fun j ↦ lo ≤ j.val ∧ j.val ≤ i.val
    let F : Finset (Fin n) := insert 0 B
    have h0B : (0 : Fin n) ∉ B := by
      simp only [B, mem_filter, mem_univ, true_and, Fin.val_zero, lo]; omega
    have hBcard : B.card = 2 * k := by
      have hmap : B.map ⟨Fin.val, Fin.val_injective⟩ = Finset.Icc lo i.val := by
        ext x; simp only [B, mem_map, mem_filter, mem_univ, true_and,
          Function.Embedding.coeFn_mk, Finset.mem_Icc]
        exact ⟨fun ⟨j, hj, h⟩ ↦ h ▸ hj, fun hx ↦ ⟨⟨x, lt_of_le_of_lt hx.2 i.isLt⟩, hx, rfl⟩⟩
      rw [← Finset.card_map ⟨Fin.val, Fin.val_injective⟩, hmap,
        Nat.card_Icc]; dsimp only [lo]; omega
    have hcard : F.card = 2 * k + 1 := by rw [Finset.card_insert_of_notMem h0B, hBcard]
    have hev_gt : ∀ u ∉ F, Even ((F.filter fun j ↦ u < j).card) := fun u hu ↦ by
      have hu0 : u ≠ 0 := fun h ↦ hu (h ▸ mem_insert_self 0 B)
      have huB : u ∉ B := fun h ↦ hu (mem_insert_of_mem h)
      have hu_cases : u.val < lo ∨ i.val < u.val := by
        by_contra h; push Not at h
        exact huB (mem_filter.mpr ⟨mem_univ u, h.1, h.2⟩)
      rcases hu_cases with hlt | hgt
      · have heq : F.filter (u < ·) = B := by
          ext j; simp only [F, mem_filter, mem_insert, B, mem_univ, true_and]
          constructor
          · rintro ⟨rfl | hj, huj⟩
            · have : u.val < 0 := huj; omega
            · exact hj
          · intro hj; exact ⟨Or.inr hj, Fin.lt_def.mpr (by omega)⟩
        rw [heq, hBcard]; exact ⟨k, by ring⟩
      · have hemp : F.filter (u < ·) = ∅ := by
          ext j; simp only [F, mem_filter, mem_insert, B, mem_univ, true_and,
            notMem_empty, iff_false, not_and]
          rintro (rfl | hj) huj
          · have : u.val < 0 := huj; omega
          · have : u.val < j.val := huj; omega
        rw [hemp, card_empty]; exact Even.zero
    have hgale : IsGaleEvenSubset F := by
      rw [isGaleEvenSubset_iff]; intro u hu v hv huv
      have hsplit : F.filter (u < ·) = (F.filter fun j ↦ u < j ∧ j < v) ∪ F.filter (v < ·) := by
        ext j; simp only [mem_filter, mem_union]
        constructor
        · rintro ⟨hjF, huj⟩
          rcases lt_trichotomy j v with hjv | rfl | hvj
          · exact Or.inl ⟨hjF, huj, hjv⟩
          · exact absurd hjF (mem_compl.mp hv)
          · exact Or.inr ⟨hjF, hvj⟩
        · rintro (⟨hjF, huj, _⟩ | ⟨hjF, hvj⟩)
          · exact ⟨hjF, huj⟩
          · exact ⟨hjF, huv.trans hvj⟩
      have hdisj : Disjoint (F.filter fun j ↦ u < j ∧ j < v) (F.filter (v < ·)) :=
        Finset.disjoint_left.mpr fun _ h1 h2 ↦ lt_asymm (mem_filter.mp h1).2.2 (mem_filter.mp h2).2
      have hsum := congrArg Finset.card hsplit
      rw [Finset.card_union_of_disjoint hdisj] at hsum
      obtain ⟨r, hr⟩ := hev_gt u (mem_compl.mp hu)
      obtain ⟨s, hs⟩ := hev_gt v (mem_compl.mp hv)
      exact Nat.even_iff.mpr (by omega)
    have hnotU : ¬ IsUpperGaleEven F := fun hU ↦ by
      let u : Fin n := ⟨1, by dsimp only [n]; omega⟩
      have hu : u ∉ F := by
        simp only [F, mem_insert, B, mem_filter, mem_univ, true_and, Fin.ext_iff, Fin.val_zero,
          u, lo]
        omega
      exact (Nat.not_odd_iff_even.mpr (hev_gt u hu)) ((isUpperGaleEven_iff.mp hU).2 u hu)
    exact ⟨F, hcard, hgale, hnotU, mem_insert_of_mem (mem_filter.mpr ⟨mem_univ i, by omega,
      le_rfl⟩)⟩

private lemma exists_min_blLt {m : ℕ} {T : Finset (Fin m →₀ ℕ)} (hT : T.Nonempty) :
    ∃ e ∈ T, ∀ e' ∈ T, e' ≠ e → blLt e e' := by
  induction T using Finset.induction_on with
  | empty => exact absurd rfl hT.ne_empty
  | insert a s ha ih =>
    rcases s.eq_empty_or_nonempty with rfl | hsne
    · exact ⟨a, mem_singleton_self a, fun e' he' hne ↦ absurd (mem_singleton.mp he') hne⟩
    · obtain ⟨b, hb, hmin⟩ := ih hsne
      rcases blLt_trichotomous a b with hab | rfl | hba
      · refine ⟨a, mem_insert_self a s, fun e' he' hne ↦ ?_⟩
        rcases mem_insert.mp he' with rfl | he's
        · exact absurd rfl hne
        · rcases eq_or_ne e' b with rfl | hneb
          · exact hab
          · exact blLt_trans hab (hmin e' he's hneb)
      · exact absurd hb ha
      · refine ⟨b, mem_insert_of_mem hb, fun e' he' hne ↦ ?_⟩
        rcases mem_insert.mp he' with rfl | he's
        · exact hba
        · exact hmin e' he's hne

private lemma hPoly_blBall_even {k : ℕ} {g : ℕ → ℕ} (hg : IsMacaulaySeq k g) :
    let D := 2 * k + 1
    let m := g 1
    let B_ball := ((macaulayOrderIdeal k g).image (blFacet (2 * k) m)).biUnion Finset.powerset
    ∑ σ ∈ B_ball, (Polynomial.X - 1 : Polynomial ℤ) ^ (D - σ.card) =
      ∑ r ∈ range (k + 1), Polynomial.C (g r : ℤ) * Polynomial.X ^ (D - r) := by
  classical
  intro D m B_ball
  let M := macaulayOrderIdeal k g
  let I : (Fin m →₀ ℕ) → Finset (Finset (Fin (m + 2 * k + 1))) := fun e ↦
    (blFacet (2 * k) m e).powerset.filter (blRestriction (2 * k) m e ⊆ ·)
  have hpart : B_ball = M.biUnion I := by
    ext σ
    simp only [B_ball, mem_biUnion, mem_image, mem_powerset, I, mem_filter]
    constructor
    · rintro ⟨_, ⟨e₀, he₀M, rfl⟩, hσF₀⟩
      let T := M.filter fun e ↦ σ ⊆ blFacet (2 * k) m e
      have hTne : T.Nonempty := ⟨e₀, mem_filter.mpr ⟨he₀M, hσF₀⟩⟩
      obtain ⟨e, heT, hmin⟩ := exists_min_blLt hTne
      obtain ⟨heM, hσF⟩ := mem_filter.mp heT
      refine ⟨e, heM, hσF, fun v hvR ↦ ?_⟩
      by_contra hvσ
      obtain ⟨e', he'M, he'lt, hsub⟩ := bl_shelling_ridge_even hg heM hvR
      have hσF' : σ ⊆ blFacet (2 * k) m e' := fun x hx ↦
        hsub (mem_sdiff.mpr ⟨hσF hx, fun h ↦ hvσ (mem_singleton.mp h ▸ hx)⟩)
      have he'T : e' ∈ T := mem_filter.mpr ⟨he'M, hσF'⟩
      have hne : e' ≠ e := fun h ↦ blLt_irrefl e (h ▸ he'lt)
      exact blLt_irrefl e (blLt_trans (hmin e' he'T hne) he'lt)
    · rintro ⟨e, heM, hσF, _⟩
      exact ⟨blFacet (2 * k) m e, ⟨e, heM, rfl⟩, hσF⟩
  have hdisj : (M : Set (Fin m →₀ ℕ)).PairwiseDisjoint I := by
    intro e₁ he₁ e₂ he₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro σ hσ₁ hσ₂
    obtain ⟨hσF₁, hR₁σ⟩ := mem_filter.mp hσ₁
    obtain ⟨hσF₂, hR₂σ⟩ := mem_filter.mp hσ₂
    have hd1 : e₁.degree ≤ (2 * k) / 2 := by
      have := degree_le_of_mem_macaulayOrderIdeal hg he₁; omega
    have hd2 : e₂.degree ≤ (2 * k) / 2 := by
      have := degree_le_of_mem_macaulayOrderIdeal hg he₂; omega
    rcases blLt_trichotomous e₁ e₂ with h12 | rfl | h21
    · obtain ⟨v, hvR, hvF⟩ := bl_shelling_inter (d := 2 * k) hd2 h12
      exact hvF ((mem_powerset.mp hσF₁) (hR₂σ hvR))
    · exact hne rfl
    · obtain ⟨v, hvR, hvF⟩ := bl_shelling_inter (d := 2 * k) hd1 h21
      exact hvF ((mem_powerset.mp hσF₂) (hR₁σ hvR))
  have hI_sum : ∀ e ∈ M,
      ∑ σ ∈ I e, (Polynomial.X - 1 : Polynomial ℤ) ^ (D - σ.card) =
        (Polynomial.X : Polynomial ℤ) ^ (D - e.degree) := by
    intro e heM
    let F := blFacet (2 * k) m e
    let R := blRestriction (2 * k) m e
    let S := F \ R
    have hRF : R ⊆ F := blRestriction_subset_facet (2 * k) m e
    have hFcard : F.card = D := card_blFacet (2 * k) m e
    have hdeg_le : e.degree ≤ (2 * k) / 2 := by
      have hdeg := degree_le_of_mem_macaulayOrderIdeal hg heM
      omega
    have hRcard : R.card = e.degree := card_blRestriction (d := 2 * k) hdeg_le
    have hScard : S.card = D - e.degree := by
      rw [Finset.card_sdiff_of_subset hRF, hFcard, hRcard]
    have hbij : ∑ σ ∈ I e, (Polynomial.X - 1 : Polynomial ℤ) ^ (D - σ.card) =
        ∑ τ ∈ S.powerset, (Polynomial.X - 1 : Polynomial ℤ) ^ (S.card - τ.card) := by
      refine Finset.sum_bij (fun σ _ ↦ σ \ R) ?_ ?_ ?_ ?_
      · intro σ hσ; obtain ⟨hσF, _⟩ := mem_filter.mp hσ
        exact mem_powerset.mpr (Finset.sdiff_subset_sdiff (mem_powerset.mp hσF) Subset.rfl)
      · intro σ₁ hσ₁ σ₂ hσ₂ heq
        rw [← Finset.sdiff_union_of_subset (mem_filter.mp hσ₁).2, heq,
          Finset.sdiff_union_of_subset (mem_filter.mp hσ₂).2]
      · intro τ hτ; have hτS := mem_powerset.mp hτ
        have hdisj' : Disjoint τ R := Disjoint.mono_left hτS Finset.sdiff_disjoint
        exact ⟨τ ∪ R, mem_filter.mpr ⟨mem_powerset.mpr (union_subset (hτS.trans sdiff_subset) hRF),
          subset_union_right⟩, Finset.union_sdiff_cancel_right hdisj'⟩
      · intro σ hσ; obtain ⟨hσF, hRσ⟩ := mem_filter.mp hσ
        have h1 := Finset.card_le_card (mem_powerset.mp hσF)
        have h2 := Finset.card_sdiff_of_subset hRσ
        have h3 := Finset.card_le_card hRσ
        congr 1; rw [hScard, h2, ← hRcard]; dsimp only [R] at *; omega
    rw [hbij, ← hScard]
    have hgrp := Finset.sum_fiberwise_of_maps_to (s := S.powerset) (t := range (S.card + 1))
      (g := Finset.card) (f := fun τ ↦ (Polynomial.X - 1 : Polynomial ℤ) ^ (S.card - τ.card))
      fun τ hτ ↦ mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_card (mem_powerset.mp hτ)))
    rw [← hgrp]
    have hbin := (Commute.all (1 : Polynomial ℤ) (Polynomial.X - 1)).add_pow S.card
    simp only [one_pow, one_mul, add_sub_cancel] at hbin
    rw [hbin]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hc : (S.powerset.filter fun τ ↦ τ.card = j).card = S.card.choose j := by
      rw [← Finset.powersetCard_eq_filter, Finset.card_powersetCard]
    trans ∑ _τ ∈ S.powerset.filter (fun τ ↦ τ.card = j),
        (Polynomial.X - 1 : Polynomial ℤ) ^ (S.card - j)
    · exact Finset.sum_congr rfl fun τ hτ ↦ by rw [(mem_filter.mp hτ).2]
    · rw [Finset.sum_const, hc, nsmul_eq_mul]; ring
  rw [hpart, Finset.sum_biUnion hdisj, Finset.sum_congr rfl hI_sum]
  have hgrp := Finset.sum_fiberwise_of_maps_to (s := M) (t := range (k + 1))
    (g := Finsupp.degree) (f := fun e ↦ (Polynomial.X : Polynomial ℤ) ^ (D - e.degree))
    fun e he ↦ mem_range.mpr (Nat.lt_succ_of_le (degree_le_of_mem_macaulayOrderIdeal hg he))
  rw [← hgrp]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hr_le : r ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hr)
  trans ∑ _e ∈ M.filter (fun e ↦ e.degree = r), (Polynomial.X : Polynomial ℤ) ^ (D - r)
  · exact Finset.sum_congr rfl fun e he ↦ by rw [(mem_filter.mp he).2]
  · rw [Finset.sum_const, card_filter_degree_macaulayOrderIdeal hg hr_le, nsmul_eq_mul,
      Polynomial.C_eq_natCast]

private lemma exists_dotProduct_ne_zero {d : ℕ} (S : Finset (Fin d → ℝ))
    (hS : ∀ w ∈ S, w ≠ 0) : ∃ c : Fin d → ℝ, ∀ w ∈ S, c ⬝ᵥ w ≠ 0 := by
  classical
  let pw : (Fin d → ℝ) → Polynomial ℝ := fun w ↦
    ∑ j : Fin d, Polynomial.C (w j) * Polynomial.X ^ (j : ℕ)
  have hpw_eval : ∀ (w : Fin d → ℝ) (t : ℝ),
      (pw w).eval t = (fun j : Fin d ↦ t ^ (j : ℕ)) ⬝ᵥ w := fun w t ↦ by
    change Polynomial.evalRingHom t (∑ j : Fin d, Polynomial.C (w j) * Polynomial.X ^ (j : ℕ)) = _
    rw [map_sum]
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, dotProduct]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have hpw_ne : ∀ w ∈ S, pw w ≠ 0 := fun w hw h0 ↦ by
    have hne : w ≠ 0 := hS w hw
    have hex : ∃ j : Fin d, w j ≠ 0 := by
      by_contra h; push Not at h; exact hne (funext h)
    obtain ⟨j, hj⟩ := hex
    have hcoeff := congrArg (fun p : Polynomial ℝ ↦ p.coeff (j : ℕ)) h0
    simp only [pw, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_zero] at hcoeff
    have hsum : (∑ x : Fin d, if (j : ℕ) = (x : ℕ) then w x else 0) = w j := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hkj
        exact ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h.symm) hkj
      · intro h; exact absurd (mem_univ j) h
    exact hj (hsum ▸ hcoeff)
  let Ppoly : Polynomial ℝ := ∏ w ∈ S, pw w
  have hPne : Ppoly ≠ 0 := Finset.prod_ne_zero_iff.mpr hpw_ne
  obtain ⟨t, ht⟩ := Set.Infinite.exists_notMem_finset Set.infinite_univ Ppoly.roots.toFinset
  have hPeval : Ppoly.eval t ≠ 0 := fun h0 ↦
    ht.2 (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hPne).mpr h0))
  refine ⟨fun j : Fin d ↦ t ^ (j : ℕ), fun w hw hdot ↦ hPeval ?_⟩
  change Polynomial.evalRingHom t (∏ u ∈ S, pw u) = 0
  rw [map_prod]
  exact Finset.prod_eq_zero hw (by simp only [Polynomial.coe_evalRingHom, hpw_eval, hdot])

private lemma hPoly_eq_sum_posSet {F : Type*} [Fintype F] [DecidableEq F]
    {d : ℕ} {P : GeomHPolytope F d} (hP : P.IsCompactSimpleHPolytope)
    (u : (Fin d → ℝ) → F → (Fin d → ℝ))
    (hu_dual : ∀ v ∈ P.vertices, ∀ f ∈ P.activeFacets v, ∀ g ∈ P.activeFacets v,
      P.normal g ⬝ᵥ u v f = if g = f then 1 else 0)
    (c : Fin d → ℝ)
    (hc_inj : ∀ v₁ ∈ P.vertices, ∀ v₂ ∈ P.vertices, v₁ ≠ v₂ → c ⬝ᵥ v₁ ≠ c ⬝ᵥ v₂)
    (hc_dual : ∀ v ∈ P.vertices, ∀ f ∈ P.activeFacets v, c ⬝ᵥ u v f ≠ 0) :
    let V := hP.finite_vertices.toFinset
    let negSet (v : Fin d → ℝ) := (P.activeFacets v).filter fun f ↦ c ⬝ᵥ u v f < 0
    let posSet (v : Fin d → ℝ) := (P.activeFacets v).filter fun f ↦ 0 < c ⬝ᵥ u v f
    (CombPolytope.mk d P.geomNerve).hPoly =
      ∑ v ∈ V, (Polynomial.X : Polynomial ℤ) ^ (posSet v).card ∧
      (∃! v ∈ V, negSet v = ∅) := by
  classical
  intro V negSet posSet
  let I : (Fin d → ℝ) → Finset (Finset F) := fun v ↦
    (P.activeFacets v).powerset.filter (negSet v ⊆ ·)
  have hc_expand : ∀ v ∈ V,
      c = ∑ f ∈ P.activeFacets v, (c ⬝ᵥ u v f) • P.normal f := fun v hv ↦ by
    have hvV : v ∈ P.vertices := hP.finite_vertices.mem_toFinset.mp hv
    obtain ⟨hvC, hv_card⟩ := mem_vertices_iff.mp hvV
    have hli := hP.geomSimple (P.activeFacets v)
      ⟨v, (subset_activeFacets_iff_mem_faceSet hvC).mp Subset.rfl⟩
    let L : (P.activeFacets v → ℝ) →ₗ[ℝ] (Fin d → ℝ) :=
      { toFun := fun α ↦ ∑ f : P.activeFacets v, α f • P.normal f.val
        map_add' := fun a b ↦ by simp [add_smul, Finset.sum_add_distrib]
        map_smul' := fun r a ↦ by simp [Finset.smul_sum, mul_smul] }
    have hL_inj : Function.Injective L := by
      rw [injective_iff_map_eq_zero]; intro α hα; ext f
      exact Fintype.linearIndependent_iff.mp hli α hα f
    have hfr : Module.finrank ℝ (P.activeFacets v → ℝ) = Module.finrank ℝ (Fin d → ℝ) := by
      rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fin_fun, Fintype.card_coe, hv_card]
    obtain ⟨α, hα⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfr).mp hL_inj c
    have hα_eq : ∀ f : P.activeFacets v, α f = c ⬝ᵥ u v f.val := fun f ↦ by
      have hdot : (∑ g : P.activeFacets v, α g • P.normal g.val) ⬝ᵥ u v f.val =
          c ⬝ᵥ u v f.val := by rw [← hα]; rfl
      rw [← hdot]
      calc α f
          = ∑ g : P.activeFacets v, α g * (if g.val = f.val then 1 else 0) := by
            rw [Finset.sum_eq_single f]
            · simp
            · intro g _ hgf
              exact mul_eq_zero_of_right _ (ite_eq_right_iff.mpr fun h ↦ absurd (Subtype.ext h) hgf)
            · intro h; exact absurd (mem_univ f) h
        _ = ∑ g : P.activeFacets v, α g * (P.normal g.val ⬝ᵥ u v f.val) :=
            Finset.sum_congr rfl fun g _ ↦ by rw [hu_dual v hvV f.val f.property g.val g.property]
        _ = (∑ g : P.activeFacets v, α g • P.normal g.val) ⬝ᵥ u v f.val := by
            simp only [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
              Finset.sum_mul, Finset.mul_sum, mul_assoc]
            rw [Finset.sum_comm]
    conv_lhs => rw [← hα]
    change ∑ f : P.activeFacets v, α f • P.normal f.val =
      ∑ f ∈ P.activeFacets v, (c ⬝ᵥ u v f) • P.normal f
    rw [← Finset.sum_coe_sort (P.activeFacets v)]
    exact Finset.sum_congr rfl fun f _ ↦ by rw [hα_eq f]
  have hI_iff : ∀ v ∈ V, ∀ σ : Finset F,
      σ ∈ I v ↔ v ∈ P.faceSet σ ∧ ∀ x ∈ P.faceSet σ, c ⬝ᵥ x ≤ c ⬝ᵥ v := fun v hv σ ↦ by
    have hvV : v ∈ P.vertices := hP.finite_vertices.mem_toFinset.mp hv
    obtain ⟨hvC, _⟩ := mem_vertices_iff.mp hvV
    constructor
    · intro hσI
      obtain ⟨hσsub, hneg⟩ := mem_filter.mp hσI
      have hσF : σ ⊆ P.activeFacets v := mem_powerset.mp hσsub
      refine ⟨(subset_activeFacets_iff_mem_faceSet hvC).mp hσF, fun x hx ↦ ?_⟩
      obtain ⟨hxC, hxσ⟩ := mem_faceSet_iff.mp hx
      have hdiff : c ⬝ᵥ x - c ⬝ᵥ v =
          ∑ f ∈ P.activeFacets v, (c ⬝ᵥ u v f) * (P.normal f ⬝ᵥ x - P.normal f ⬝ᵥ v) := by
        rw [← dotProduct_sub]
        conv_lhs => rw [hc_expand v hv]
        calc (∑ f ∈ P.activeFacets v, (c ⬝ᵥ u v f) • P.normal f) ⬝ᵥ (x - v)
            = ∑ f ∈ P.activeFacets v, (c ⬝ᵥ u v f) * (P.normal f ⬝ᵥ (x - v)) := by
              simp only [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
                Finset.sum_mul, Finset.mul_sum, mul_assoc]
              rw [Finset.sum_comm]
          _ = ∑ f ∈ P.activeFacets v, (c ⬝ᵥ u v f) * (P.normal f ⬝ᵥ x - P.normal f ⬝ᵥ v) :=
              Finset.sum_congr rfl fun f _ ↦ by rw [dotProduct_sub]
      have hnonpos : c ⬝ᵥ x - c ⬝ᵥ v ≤ 0 := by
        rw [hdiff]
        refine Finset.sum_nonpos fun f hf ↦ ?_
        have hfv : P.normal f ⬝ᵥ v = P.bound f := mem_activeFacets_iff.mp hf
        by_cases hfσ : f ∈ σ
        · rw [hxσ f hfσ, hfv, sub_self, mul_zero]
        · have hfnotneg : f ∉ negSet v := fun h ↦ hfσ (hneg h)
          have hpos : 0 ≤ c ⬝ᵥ u v f := not_lt.mp fun hlt ↦
            hfnotneg (mem_filter.mpr ⟨hf, hlt⟩)
          have hle : P.normal f ⬝ᵥ x ≤ P.bound f := mem_carrier_iff.mp hxC f
          exact mul_nonpos_of_nonneg_of_nonpos hpos (by linarith)
      linarith
    · rintro ⟨hvσ, hmax⟩
      have hσF : σ ⊆ P.activeFacets v := (subset_activeFacets_iff_mem_faceSet hvC).mpr hvσ
      refine mem_filter.mpr ⟨mem_powerset.mpr hσF, fun f hfneg ↦ ?_⟩
      obtain ⟨hfA, hflt⟩ := mem_filter.mp hfneg
      by_contra hfσ
      let U : Finset F := Finset.univ.filter (· ∉ P.activeFacets v)
      let Spos : Finset ℝ := insert 1 (U.image fun g ↦
        (P.bound g - P.normal g ⬝ᵥ v) / (|P.normal g ⬝ᵥ u v f| + 1))
      let ε : ℝ := Spos.min' (Finset.insert_nonempty _ _)
      have hε_pos : 0 < ε := by
        rw [Finset.lt_min'_iff]
        intro r hr
        rcases mem_insert.mp hr with rfl | hrimg
        · exact zero_lt_one
        · obtain ⟨g, hgU, rfl⟩ := mem_image.mp hrimg
          have hgnotA : g ∉ P.activeFacets v := (mem_filter.mp hgU).2
          have hgle : P.normal g ⬝ᵥ v ≤ P.bound g := mem_carrier_iff.mp hvC g
          have hgne : P.normal g ⬝ᵥ v ≠ P.bound g := fun h ↦ hgnotA (mem_activeFacets_iff.mpr h)
          have hnum : 0 < P.bound g - P.normal g ⬝ᵥ v := sub_pos.mpr (lt_of_le_of_ne hgle hgne)
          have hden : 0 < |P.normal g ⬝ᵥ u v f| + 1 := by positivity
          exact div_pos hnum hden
      let xε : Fin d → ℝ := v - ε • u v f
      have hxε_C : xε ∈ P.carrier := by
        rw [mem_carrier_iff]; intro g
        dsimp only [xε]
        rw [dotProduct_sub, dotProduct_smul, smul_eq_mul]
        by_cases hgA : g ∈ P.activeFacets v
        · rw [mem_activeFacets_iff.mp hgA, hu_dual v hvV f hfA g hgA]
          split_ifs <;> linarith
        · have hgU : g ∈ U := mem_filter.mpr ⟨mem_univ g, hgA⟩
          have hε_le : ε ≤ (P.bound g - P.normal g ⬝ᵥ v) / (|P.normal g ⬝ᵥ u v f| + 1) :=
            Finset.min'_le _ _ (mem_insert_of_mem (mem_image.mpr ⟨g, hgU, rfl⟩))
          have hden : 0 < |P.normal g ⬝ᵥ u v f| + 1 := by positivity
          have hmul : ε * (|P.normal g ⬝ᵥ u v f| + 1) ≤ P.bound g - P.normal g ⬝ᵥ v :=
            (le_div_iff₀ hden).mp hε_le
          have habs : -(P.normal g ⬝ᵥ u v f) ≤ |P.normal g ⬝ᵥ u v f| + 1 := by
            linarith [neg_le_abs (P.normal g ⬝ᵥ u v f)]
          have hstep : ε * (-(P.normal g ⬝ᵥ u v f)) ≤ ε * (|P.normal g ⬝ᵥ u v f| + 1) :=
            mul_le_mul_of_nonneg_left habs hε_pos.le
          linarith
      have hxε_face : xε ∈ P.faceSet σ := by
        refine mem_faceSet_iff.mpr ⟨hxε_C, fun g hgσ ↦ ?_⟩
        have hgA : g ∈ P.activeFacets v := hσF hgσ
        have hgf : g ≠ f := fun h ↦ hfσ (h ▸ hgσ)
        dsimp only [xε]
        rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, mem_activeFacets_iff.mp hgA,
          hu_dual v hvV f hfA g hgA, ite_eq_right_iff.mpr (fun h ↦ absurd h hgf),
          mul_zero, sub_zero]
      have hle := hmax xε hxε_face
      dsimp only [xε] at hle
      rw [dotProduct_sub, dotProduct_smul, smul_eq_mul] at hle
      have hneg_mul : ε * (c ⬝ᵥ u v f) < 0 := mul_neg_of_pos_of_neg hε_pos hflt
      linarith
  have hpart : P.geomNerve = V.biUnion I := by
    ext σ
    rw [mem_geomNerve_iff, mem_biUnion]
    constructor
    · intro hne
      let Vσ := V.filter (· ∈ P.faceSet σ)
      have hVσ_ne : Vσ.Nonempty := by
        obtain ⟨w, hwV, hwσ, _⟩ := hP.exists_vertex_superset hne
        exact ⟨w, mem_filter.mpr ⟨hP.finite_vertices.mem_toFinset.mpr hwV, hwσ⟩⟩
      obtain ⟨v, hvσ, hvmax⟩ := Finset.exists_max_image Vσ (fun w ↦ c ⬝ᵥ w) hVσ_ne
      obtain ⟨hv, hv_face⟩ := mem_filter.mp hvσ
      refine ⟨v, hv, (hI_iff v hv σ).mpr ⟨hv_face, fun x hx ↦ ?_⟩⟩
      rw [hP.faceSet_eq_convexHull_vertices hne] at hx
      have hconv : Convex ℝ {y : Fin d → ℝ | c ⬝ᵥ y ≤ c ⬝ᵥ v} := by
        intro y₁ hy₁ y₂ hy₂ a b ha hb hab
        change c ⬝ᵥ (a • y₁ + b • y₂) ≤ c ⬝ᵥ v
        rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
        have h1 : a * (c ⬝ᵥ y₁) ≤ a * (c ⬝ᵥ v) :=
          mul_le_mul_of_nonneg_left (show c ⬝ᵥ y₁ ≤ c ⬝ᵥ v from hy₁) ha
        have h2 : b * (c ⬝ᵥ y₂) ≤ b * (c ⬝ᵥ v) :=
          mul_le_mul_of_nonneg_left (show c ⬝ᵥ y₂ ≤ c ⬝ᵥ v from hy₂) hb
        have h3 : a * (c ⬝ᵥ v) + b * (c ⬝ᵥ v) = c ⬝ᵥ v := by rw [← add_mul, hab, one_mul]
        linarith
      have hsub : P.vertices ∩ P.faceSet σ ⊆ {y : Fin d → ℝ | c ⬝ᵥ y ≤ c ⬝ᵥ v} := by
        intro w ⟨hwV, hw_face⟩
        exact hvmax w (mem_filter.mpr ⟨hP.finite_vertices.mem_toFinset.mpr hwV, hw_face⟩)
      exact convexHull_min hsub hconv hx
    · rintro ⟨v, hv, hσI⟩
      exact ⟨v, ((hI_iff v hv σ).mp hσI).1⟩
  have hdisj : (V : Set (Fin d → ℝ)).PairwiseDisjoint I := by
    intro v₁ hv₁ v₂ hv₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro σ hσ₁ hσ₂
    obtain ⟨hv₁σ, hmax₁⟩ := (hI_iff v₁ hv₁ σ).mp hσ₁
    obtain ⟨hv₂σ, hmax₂⟩ := (hI_iff v₂ hv₂ σ).mp hσ₂
    have heq : c ⬝ᵥ v₁ = c ⬝ᵥ v₂ := le_antisymm (hmax₂ v₁ hv₁σ) (hmax₁ v₂ hv₂σ)
    exact hc_inj v₁ (hP.finite_vertices.mem_toFinset.mp hv₁)
      v₂ (hP.finite_vertices.mem_toFinset.mp hv₂) hne heq
  have hI_sum : ∀ v ∈ V,
      ∑ σ ∈ I v, (Polynomial.X - 1 : Polynomial ℤ) ^ (d - σ.card) =
        (Polynomial.X : Polynomial ℤ) ^ (posSet v).card := fun v hv ↦ by
    have hvV : v ∈ P.vertices := hP.finite_vertices.mem_toFinset.mp hv
    obtain ⟨_, hv_card⟩ := mem_vertices_iff.mp hvV
    let A := P.activeFacets v
    let R := negSet v
    let S := A \ R
    have hRA : R ⊆ A := Finset.filter_subset _ A
    have hS_eq : S = posSet v := by
      ext f
      simp only [S, A, R, negSet, posSet, mem_sdiff, mem_filter]
      constructor
      · rintro ⟨hfA, hfnot⟩
        have hne : c ⬝ᵥ u v f ≠ 0 := hc_dual v hvV f hfA
        have hnlt : ¬ c ⬝ᵥ u v f < 0 := fun hlt ↦ hfnot ⟨hfA, hlt⟩
        exact ⟨hfA, lt_of_le_of_ne (not_lt.mp hnlt) hne.symm⟩
      · rintro ⟨hfA, hfpos⟩
        exact ⟨hfA, fun h ↦ not_lt.mpr hfpos.le h.2⟩
    have hScard : S.card = d - R.card := by
      rw [Finset.card_sdiff_of_subset hRA, hv_card]
    have hbij : ∑ σ ∈ I v, (Polynomial.X - 1 : Polynomial ℤ) ^ (d - σ.card) =
        ∑ τ ∈ S.powerset, (Polynomial.X - 1 : Polynomial ℤ) ^ (S.card - τ.card) := by
      refine Finset.sum_bij (fun σ _ ↦ σ \ R) ?_ ?_ ?_ ?_
      · intro σ hσ
        obtain ⟨hσA, _⟩ := mem_filter.mp hσ
        exact mem_powerset.mpr (Finset.sdiff_subset_sdiff (mem_powerset.mp hσA) Subset.rfl)
      · intro σ₁ hσ₁ σ₂ hσ₂ heq
        rw [← Finset.sdiff_union_of_subset (mem_filter.mp hσ₁).2, heq,
          Finset.sdiff_union_of_subset (mem_filter.mp hσ₂).2]
      · intro τ hτ
        have hτS := mem_powerset.mp hτ
        have hdisj' : Disjoint τ R := Disjoint.mono_left hτS Finset.sdiff_disjoint
        exact ⟨τ ∪ R, mem_filter.mpr ⟨mem_powerset.mpr (union_subset (hτS.trans sdiff_subset) hRA),
          subset_union_right⟩, Finset.union_sdiff_cancel_right hdisj'⟩
      · intro σ hσ
        obtain ⟨hσA, hRσ⟩ := mem_filter.mp hσ
        have h1 := Finset.card_le_card (mem_powerset.mp hσA)
        have h2 := Finset.card_sdiff_of_subset hRσ
        have h3 := Finset.card_le_card hRσ
        congr 1; rw [hScard, h2]; dsimp only [A, R] at *; omega
    rw [hbij, ← hS_eq]
    have hgrp := Finset.sum_fiberwise_of_maps_to (s := S.powerset) (t := range (S.card + 1))
      (g := Finset.card) (f := fun τ ↦ (Polynomial.X - 1 : Polynomial ℤ) ^ (S.card - τ.card))
      fun τ hτ ↦ mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_card (mem_powerset.mp hτ)))
    rw [← hgrp]
    have hbin := (Commute.all (1 : Polynomial ℤ) (Polynomial.X - 1)).add_pow S.card
    simp only [one_pow, one_mul, add_sub_cancel] at hbin
    rw [hbin]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hc' : (S.powerset.filter fun τ ↦ τ.card = j).card = S.card.choose j := by
      rw [← Finset.powersetCard_eq_filter, Finset.card_powersetCard]
    trans ∑ _τ ∈ S.powerset.filter (fun τ ↦ τ.card = j),
        (Polynomial.X - 1 : Polynomial ℤ) ^ (S.card - j)
    · exact Finset.sum_congr rfl fun τ hτ ↦ by rw [(mem_filter.mp hτ).2]
    · rw [Finset.sum_const, hc', nsmul_eq_mul]; ring
  have hhPoly : (CombPolytope.mk d P.geomNerve).hPoly =
      ∑ v ∈ V, (Polynomial.X : Polynomial ℤ) ^ (posSet v).card := by
    rw [CombPolytope.hPoly_eq_sum_nerve (fun σ hσ ↦ hP.card_le_of_nonempty_faceSet
      (mem_geomNerve_iff.mp hσ))]
    dsimp only
    rw [hpart, Finset.sum_biUnion hdisj, Finset.sum_congr rfl hI_sum]
  have huniq : ∃! v ∈ V, negSet v = ∅ := by
    have hemp_mem : (∅ : Finset F) ∈ P.geomNerve := by
      rw [mem_geomNerve_iff, faceSet_empty]
      exact hP.nonempty
    rw [hpart, mem_biUnion] at hemp_mem
    obtain ⟨v₀, hv₀V, hv₀I⟩ := hemp_mem
    have hv₀_neg : negSet v₀ = ∅ := Finset.subset_empty.mp (mem_filter.mp hv₀I).2
    refine ⟨v₀, ⟨hv₀V, hv₀_neg⟩, fun v ⟨hvV, hv_neg⟩ ↦ ?_⟩
    by_contra hne
    have hvI : (∅ : Finset F) ∈ I v :=
      mem_filter.mpr ⟨mem_powerset.mpr (Finset.empty_subset _), hv_neg ▸ Subset.rfl⟩
    exact Finset.disjoint_left.mp (hdisj hvV hv₀V hne) hvI hv₀I
  exact ⟨hhPoly, huniq⟩

private lemma hVector_dehnSommerville_of_isCompactSimpleHPolytope {F : Type*} [Fintype F]
    {d : ℕ} {P : GeomHPolytope F d} (hP : P.IsCompactSimpleHPolytope) :
    (CombPolytope.mk d P.geomNerve).hVector 0 = 1 ∧
      ∀ i ≤ d, (CombPolytope.mk d P.geomNerve).hVector (d - i) =
        (CombPolytope.mk d P.geomNerve).hVector i := by
  classical
  let V := hP.finite_vertices.toFinset
  have hex_u : ∀ v : Fin d → ℝ, ∃ u_v : F → (Fin d → ℝ),
      v ∈ P.vertices → ∀ f ∈ P.activeFacets v, ∀ g ∈ P.activeFacets v,
        P.normal g ⬝ᵥ u_v f = if g = f then 1 else 0 := fun v ↦ by
    by_cases hv : v ∈ P.vertices
    · obtain ⟨hvC, hv_card⟩ := mem_vertices_iff.mp hv
      obtain ⟨u_sub, hu_sub⟩ := hP.exists_dual_vectors_of_card_eq
        ⟨v, (subset_activeFacets_iff_mem_faceSet hvC).mp Subset.rfl⟩ hv_card
      refine ⟨fun f ↦ if hf : f ∈ P.activeFacets v then u_sub ⟨f, hf⟩ else 0, fun _ f hf g hg ↦ ?_⟩
      have hdite : (if hf' : f ∈ P.activeFacets v then u_sub ⟨f, hf'⟩ else 0) = u_sub ⟨f, hf⟩ := by
        simp only [hf, ↓reduceDIte]
      dsimp only
      rw [hdite]
      simpa only [Subtype.mk.injEq] using hu_sub ⟨f, hf⟩ ⟨g, hg⟩
    · exact ⟨fun _ ↦ 0, fun h ↦ absurd h hv⟩
  choose u hu_dual using hex_u
  let S₁ : Finset (Fin d → ℝ) :=
    ((V ×ˢ V).filter fun p ↦ p.1 ≠ p.2).image fun p ↦ p.1 - p.2
  let S₂ : Finset (Fin d → ℝ) :=
    V.biUnion fun v ↦ (P.activeFacets v).image (u v)
  have hS_ne : ∀ w ∈ S₁ ∪ S₂, w ≠ 0 := by
    intro w hw
    rcases mem_union.mp hw with hw₁ | hw₂
    · obtain ⟨p, hp, rfl⟩ := mem_image.mp hw₁
      exact sub_ne_zero.mpr (mem_filter.mp hp).2
    · obtain ⟨v, hv, hwv⟩ := mem_biUnion.mp hw₂
      obtain ⟨f, hf, rfl⟩ := mem_image.mp hwv
      intro h0
      have hvV := hP.finite_vertices.mem_toFinset.mp hv
      have h1 := hu_dual v hvV f hf f hf
      rw [h0, dotProduct_zero, ite_eq_left_iff.mpr fun h ↦ absurd rfl h] at h1
      exact zero_ne_one h1
  obtain ⟨c, hc⟩ := exists_dotProduct_ne_zero (S₁ ∪ S₂) hS_ne
  have hc_inj : ∀ v₁ ∈ P.vertices, ∀ v₂ ∈ P.vertices, v₁ ≠ v₂ → c ⬝ᵥ v₁ ≠ c ⬝ᵥ v₂ :=
    fun v₁ hv₁ v₂ hv₂ hne hEq ↦
      hc (v₁ - v₂) (mem_union_left _ (mem_image.mpr ⟨(v₁, v₂), mem_filter.mpr
        ⟨mem_product.mpr ⟨hP.finite_vertices.mem_toFinset.mpr hv₁,
          hP.finite_vertices.mem_toFinset.mpr hv₂⟩, hne⟩, rfl⟩))
        (by rw [dotProduct_sub, hEq, sub_self])
  have hc_dual : ∀ v ∈ P.vertices, ∀ f ∈ P.activeFacets v, c ⬝ᵥ u v f ≠ 0 :=
    fun v hv f hf ↦ hc (u v f) (mem_union_right _ (mem_biUnion.mpr
      ⟨v, hP.finite_vertices.mem_toFinset.mpr hv, mem_image.mpr ⟨f, hf, rfl⟩⟩))
  have hnc_inj : ∀ v₁ ∈ P.vertices, ∀ v₂ ∈ P.vertices, v₁ ≠ v₂ → (-c) ⬝ᵥ v₁ ≠ (-c) ⬝ᵥ v₂ :=
    fun v₁ hv₁ v₂ hv₂ hne hEq ↦ hc_inj v₁ hv₁ v₂ hv₂ hne (by
      rw [neg_dotProduct, neg_dotProduct] at hEq; linarith)
  have hnc_dual : ∀ v ∈ P.vertices, ∀ f ∈ P.activeFacets v, (-c) ⬝ᵥ u v f ≠ 0 :=
    fun v hv f hf h0 ↦ hc_dual v hv f hf (by rw [neg_dotProduct] at h0; linarith)
  obtain ⟨hhPoly_c, _⟩ := hPoly_eq_sum_posSet hP u hu_dual c hc_inj hc_dual
  obtain ⟨hhPoly_nc, huniq_nc⟩ := hPoly_eq_sum_posSet hP u hu_dual (-c) hnc_inj hnc_dual
  let posC (v : Fin d → ℝ) := (P.activeFacets v).filter fun f ↦ 0 < c ⬝ᵥ u v f
  let negC (v : Fin d → ℝ) := (P.activeFacets v).filter fun f ↦ c ⬝ᵥ u v f < 0
  let posNC (v : Fin d → ℝ) := (P.activeFacets v).filter fun f ↦ 0 < (-c) ⬝ᵥ u v f
  let negNC (v : Fin d → ℝ) := (P.activeFacets v).filter fun f ↦ (-c) ⬝ᵥ u v f < 0
  have hposNC_eq : ∀ v, posNC v = negC v := fun v ↦ by
    ext f; simp only [posNC, negC, mem_filter, neg_dotProduct]; constructor <;> rintro ⟨h1, h2⟩ <;>
      exact ⟨h1, by linarith⟩
  have hnegNC_eq : ∀ v, negNC v = posC v := fun v ↦ by
    ext f; simp only [negNC, posC, mem_filter, neg_dotProduct]; constructor <;> rintro ⟨h1, h2⟩ <;>
      exact ⟨h1, by linarith⟩
  have hsum_card : ∀ v ∈ V, (posC v).card + (negC v).card = d := fun v hv ↦ by
    have hvV := hP.finite_vertices.mem_toFinset.mp hv
    have hdisj_pn : Disjoint (posC v) (negC v) :=
      Finset.disjoint_left.mpr fun _ h1 h2 ↦ lt_asymm (mem_filter.mp h1).2 (mem_filter.mp h2).2
    have hunion : posC v ∪ negC v = P.activeFacets v := by
      ext f; simp only [posC, negC, mem_union, mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hf
        rcases lt_or_gt_of_ne (hc_dual v hvV f hf) with hlt | hgt
        · exact Or.inr ⟨hf, hlt⟩
        · exact Or.inl ⟨hf, hgt⟩
    rw [← Finset.card_union_of_disjoint hdisj_pn, hunion, (mem_vertices_iff.mp hvV).2]
  constructor
  · rw [CombPolytope.hVector_def, hhPoly_c, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_X_pow]
    obtain ⟨v₀, ⟨hv₀V, hv₀_negNC⟩, hv₀_uniq⟩ := huniq_nc
    have hv₀_posC : posC v₀ = ∅ := (hnegNC_eq v₀).symm.trans hv₀_negNC
    rw [Finset.sum_eq_single v₀]
    · simp [posC, hv₀_posC]
    · intro v hvV hne
      exact ite_eq_right_iff.mpr fun h0 ↦ absurd
        (hv₀_uniq v ⟨hvV, (hnegNC_eq v).trans (Finset.card_eq_zero.mp h0.symm)⟩) hne
    · intro h; exact absurd hv₀V h
  · intro i hi
    rw [CombPolytope.hVector_def, hhPoly_c, Polynomial.finsetSum_coeff,
      CombPolytope.hVector_def, hhPoly_nc, Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    simp only [Polynomial.coeff_X_pow]
    have hcard_nc : (posNC v).card = d - (posC v).card := by
      rw [hposNC_eq v]; have := hsum_card v hv; omega
    have hcard_le : (posC v).card ≤ d := by have := hsum_card v hv; omega
    change (if d - i = (posC v).card then (1 : ℤ) else 0) =
      if i = (posNC v).card then 1 else 0
    rw [hcard_nc]
    by_cases h : d - i = (posC v).card
    · rw [ite_eq_left_iff.mpr fun hc' ↦ absurd h hc',
        ite_eq_left_iff.mpr fun hc' ↦ absurd (by omega) hc']
    · rw [ite_eq_right_iff.mpr fun hc' ↦ absurd hc' h,
        ite_eq_right_iff.mpr fun hc' ↦ absurd (by omega) h]

/-- **Simultaneous slice-and-cap realization of a Macaulay $M$-sequence**: for every `k ≥ 1` and
every `g : ℕ → ℕ` satisfying `IsMacaulaySeq k g` with `1 ≤ g 1`, setting `D = 2 * k + 1`,
`m = g 1`, and `n = m + 2 * k + 1`, there exist a compact simple $H$-polytope
`P_even : GeomHPolytope (Fin n) (2 * k)` and a compact simple $H$-polytope
`P_odd : GeomHPolytope (Fin (n + 1)) D` whose $h$-vectors agree with the partial sums
`∑ r ∈ range (i + 1), (g r : ℤ)` for all `i ≤ k`. -/
theorem exists_slice_and_cap_of_isMacaulaySeq {k : ℕ} (hk : 1 ≤ k) {g : ℕ → ℕ}
    (hg : IsMacaulaySeq k g) (hm : 1 ≤ g 1) :
    let D := 2 * k + 1
    let m := g 1
    let n := m + 2 * k + 1
    ∃ (P_even : GeomHPolytope (Fin n) (2 * k)) (P_odd : GeomHPolytope (Fin (n + 1)) D),
      P_even.IsCompactSimpleHPolytope ∧
      P_odd.IsCompactSimpleHPolytope ∧
      (∀ i ≤ k, (CombPolytope.mk (2 * k) P_even.geomNerve).hVector i =
        ∑ r ∈ range (i + 1), (g r : ℤ)) ∧
      (∀ i ≤ k, (CombPolytope.mk D P_odd.geomNerve).hVector i =
        ∑ r ∈ range (i + 1), (g r : ℤ)) := by
  classical
  intro D m n
  let B_even := (macaulayOrderIdeal k g).image (blFacet (2 * k) m)
  let B_ball := B_even.biUnion Finset.powerset
  have hn : D + 1 ≤ n := by omega
  obtain ⟨t, z', ht, hvert⟩ := mcDual_z_dot_vertex hg hm
  have hF0_mem : blFacet (2 * k) m 0 ∈ B_even :=
    mem_image.mpr ⟨0, zero_mem_macaulayOrderIdeal hg, rfl⟩
  obtain ⟨w₀, hw₀P, _, hw₀_gt, _⟩ := hvert (blFacet (2 * k) m 0)
    (card_blFacet (2 * k) m 0) (isGaleEvenSubset_blFacet (2 * k) m 0)
  have hz'w₀ : 1 < z' ⬝ᵥ w₀ := hw₀_gt hF0_mem
  have hz'_ne : z' ≠ 0 := fun h ↦ by rw [h, zero_dotProduct] at hz'w₀; linarith
  let y₀ : Fin D → ℝ := (z' ⬝ᵥ w₀)⁻¹ • w₀
  have hy₀_z : z' ⬝ᵥ y₀ = 1 := by
    dsimp only [y₀]; rw [dotProduct_smul, smul_eq_mul, inv_mul_cancel₀ (by linarith)]
  have hy₀_int : ∀ i : Fin n, (mcDual (D := D) t).normal i ⬝ᵥ y₀ < 1 := fun i ↦ by
    dsimp only [y₀]; rw [dotProduct_smul, smul_eq_mul]
    have h1 : (mcDual (D := D) t).normal i ⬝ᵥ w₀ ≤ 1 := by
      simpa using mem_carrier_iff.mp hw₀P i
    have hpos : 0 < (z' ⬝ᵥ w₀)⁻¹ := inv_pos.mpr (by linarith)
    have hlt1 : (z' ⬝ᵥ w₀)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hz'w₀
    nlinarith
  let zLin : (Fin D → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun u ↦ z' ⬝ᵥ u
      map_add' := fun x y ↦ dotProduct_add z' x y
      map_smul' := fun r x ↦ by simp [dotProduct_smul] }
  have hker_rank : Module.finrank ℝ (LinearMap.ker zLin) = 2 * k := by
    have hrk := LinearMap.finrank_range_add_finrank_ker zLin
    have hsurj : LinearMap.range zLin = ⊤ := by
      rw [eq_top_iff]; intro r _
      have hzz : z' ⬝ᵥ z' ≠ 0 := fun h ↦ hz'_ne ((dotProduct_self_eq_zero_iff z').mp h)
      refine ⟨(r / (z' ⬝ᵥ z')) • z', ?_⟩
      change z' ⬝ᵥ ((r / (z' ⬝ᵥ z')) • z') = r
      rw [dotProduct_smul, smul_eq_mul, div_mul_cancel₀ _ hzz]
    rw [hsurj, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at hrk
    omega
  let φ : (Fin (2 * k) → ℝ) ≃ₗ[ℝ] LinearMap.ker zLin :=
    LinearEquiv.ofFinrankEq _ _ (by rw [Module.finrank_fin_fun, hker_rank])
  let P_even : GeomHPolytope (Fin n) (2 * k) :=
    { normal := fun i a ↦ (mcDual (D := D) t).normal i ⬝ᵥ (φ (Pi.single a 1)).val
      bound := fun i ↦ 1 - (mcDual (D := D) t).normal i ⬝ᵥ y₀ }
  let P_odd : GeomHPolytope (Fin (n + 1)) D :=
    { normal := Fin.cases (-z') (mcDual (D := D) t).normal
      bound := Fin.cases (-1) (fun _ ↦ 1) }
  have hPe_dot : ∀ (i : Fin n) (x : Fin (2 * k) → ℝ),
      P_even.normal i ⬝ᵥ x = (mcDual (D := D) t).normal i ⬝ᵥ (φ x).val := fun i x ↦ by
    have hx_eq : x = ∑ a : Fin (2 * k), x a • Pi.single a (1 : ℝ) := by
      ext b; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hx_eq, map_sum]
    simp only [P_even, dotProduct, Submodule.coe_sum, Submodule.coe_smul_of_tower,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_smul, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hψ_z : ∀ x : Fin (2 * k) → ℝ, z' ⬝ᵥ (y₀ + (φ x).val) = 1 := fun x ↦ by
    have h0 : z' ⬝ᵥ (φ x).val = 0 := LinearMap.mem_ker.mp (φ x).property
    rw [dotProduct_add, hy₀_z, h0, add_zero]
  have hψ_carrier : ∀ x : Fin (2 * k) → ℝ,
      x ∈ P_even.carrier ↔ y₀ + (φ x).val ∈ (mcDual (D := D) t).carrier := fun x ↦ by
    simp only [mem_carrier_iff, mcDual_bound]
    refine forall_congr' fun i ↦ ?_
    rw [hPe_dot i x, dotProduct_add]; dsimp only [P_even]
    constructor <;> intro h <;> linarith
  have hψ_faceSet : ∀ (σ : Finset (Fin n)) (x : Fin (2 * k) → ℝ),
      x ∈ P_even.faceSet σ ↔ y₀ + (φ x).val ∈ (mcDual (D := D) t).faceSet σ := fun σ x ↦ by
    simp only [mem_faceSet_iff, hψ_carrier, mcDual_bound]
    refine and_congr_right fun _ ↦ forall₂_congr fun i _ ↦ ?_
    rw [hPe_dot i x, dotProduct_add]; dsimp only [P_even]
    constructor <;> intro h <;> linarith
  have hψ_surj : ∀ y : Fin D → ℝ, z' ⬝ᵥ y = 1 → ∃ x : Fin (2 * k) → ℝ, y₀ + (φ x).val = y := by
    intro y hyz
    have hmem : y - y₀ ∈ LinearMap.ker zLin := by
      rw [LinearMap.mem_ker]; change z' ⬝ᵥ (y - y₀) = 0
      rw [dotProduct_sub, hyz, hy₀_z, sub_self]
    refine ⟨φ.symm ⟨y - y₀, hmem⟩, ?_⟩
    have h2 : (φ (φ.symm ⟨y - y₀, hmem⟩)).val = y - y₀ :=
      congrArg Subtype.val (φ.apply_symm_apply ⟨y - y₀, hmem⟩)
    rw [h2]; abel
  have hPo_carrier : ∀ y : Fin D → ℝ,
      y ∈ P_odd.carrier ↔ y ∈ (mcDual (D := D) t).carrier ∧ 1 ≤ z' ⬝ᵥ y := fun y ↦ by
    simp only [mem_carrier_iff, P_odd, mcDual_bound]
    constructor
    · intro h
      refine ⟨fun i ↦ by simpa using h i.succ, ?_⟩
      have h0 := h 0; simp only [Fin.cases_zero] at h0; rw [neg_dotProduct] at h0; linarith
    · rintro ⟨hyC, hyz⟩ j
      refine Fin.cases ?_ (fun i ↦ by simpa using hyC i) j
      simp only [Fin.cases_zero]; rw [neg_dotProduct]; linarith
  have hPo_act0 : ∀ y : Fin D → ℝ, (0 : Fin (n + 1)) ∈ P_odd.activeFacets y ↔ z' ⬝ᵥ y = 1 := by
    intro y; simp only [mem_activeFacets_iff, P_odd, Fin.cases_zero]; rw [neg_dotProduct]
    constructor <;> intro h <;> linarith
  have hPo_actS : ∀ (y : Fin D → ℝ) (i : Fin n),
      i.succ ∈ P_odd.activeFacets y ↔ i ∈ (mcDual (D := D) t).activeFacets y := fun y i ↦ by
    simp [mem_activeFacets_iff, P_odd]
  let succPart (τ : Finset (Fin (n + 1))) : Finset (Fin n) :=
    Finset.univ.filter fun i ↦ i.succ ∈ τ
  have hτ_not0 : ∀ {τ : Finset (Fin (n + 1))}, (0 : Fin (n + 1)) ∉ τ →
      τ = (succPart τ).map (Fin.succEmb n) := fun {τ} h0 ↦ by
    ext j; simp only [mem_map, succPart, mem_filter, mem_univ, true_and, Fin.succEmb]
    refine Fin.cases ⟨fun h ↦ absurd h h0, fun ⟨i, _, hi⟩ ↦ absurd hi (Fin.succ_ne_zero i)⟩
       (fun i ↦ ⟨fun h ↦ ⟨i, h, rfl⟩, fun ⟨a, ha, h⟩ ↦ Fin.succ_injective _ h ▸ ha⟩) j
  have hτ_in0 : ∀ {τ : Finset (Fin (n + 1))}, (0 : Fin (n + 1)) ∈ τ →
      τ = insert 0 ((succPart τ).map (Fin.succEmb n)) := fun {τ} h0 ↦ by
    ext j; simp only [mem_insert, mem_map, succPart, mem_filter, mem_univ, true_and, Fin.succEmb]
    refine Fin.cases ⟨fun _ ↦ Or.inl rfl, fun _ ↦ h0⟩
      (fun i ↦ ⟨fun h ↦ Or.inr ⟨i, h, rfl⟩,
        fun h ↦ h.elim (fun h' ↦ absurd h' (Fin.succ_ne_zero i))
          (fun ⟨a, ha, h'⟩ ↦ Fin.succ_injective _ h' ▸ ha)⟩) j
  have halpha_zero : ∀ {S : Finset (Fin n)} {y : Fin D → ℝ} {c : S → ℝ} {α : ℝ},
      y ∈ (mcDual (D := D) t).faceSet S → z' ⬝ᵥ y = 1 →
      (∑ i : S, c i • (mcDual (D := D) t).normal i.val) = α • z' → α = 0 := by
    intro S y c α hyS hyz hw_eq
    have hdot_S : ∀ x ∈ (mcDual (D := D) t).faceSet S,
        (∑ i : S, c i • (mcDual (D := D) t).normal i.val) ⬝ᵥ x = ∑ i : S, c i := fun x hx ↦ by
      calc (∑ i : S, c i • (mcDual (D := D) t).normal i.val) ⬝ᵥ x
          = ∑ i : S, c i * ((mcDual (D := D) t).normal i.val ⬝ᵥ x) := by
            simp only [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
              Finset.sum_mul, Finset.mul_sum, mul_assoc]
            rw [Finset.sum_comm]
        _ = ∑ i : S, c i := Finset.sum_congr rfl fun i _ ↦ by
            rw [(mem_faceSet_iff.mp hx).2 i.val i.property, mcDual_bound, mul_one]
    have hsum_y : ∑ i : S, c i = α := by
      have h1 := hdot_S y hyS; rw [hw_eq, smul_dotProduct, hyz, smul_eq_mul,
        mul_one] at h1; exact h1.symm
    obtain ⟨v_vert, hv_face, hv_card⟩ :=
      exists_max_active_vertex_of_card_le (isBounded_mcDual hn ht)
        (fun x _ ↦ card_activeFacets_mcDual_le ht) ⟨y, hyS⟩
    let F := (mcDual (D := D) t).activeFacets v_vert
    have hFgale := isGaleEvenSubset_of_mcDual_vertex hn ht (mem_faceSet_iff.mp hv_face).1 hv_card
    obtain ⟨wF, hwFP, hwFA, hwF_gt, hwF_lt⟩ := hvert F hv_card hFgale
    have hv_eq : v_vert = wF :=
      mcDual_vertex_unique ht hv_card
        ((subset_activeFacets_iff_mem_faceSet (mem_faceSet_iff.mp hv_face).1).mp Subset.rfl)
        ((subset_activeFacets_iff_mem_faceSet hwFP).mp (hwFA ▸ Subset.rfl))
    have hzwF_ne : z' ⬝ᵥ wF ≠ 1 :=
      (Classical.em (F ∈ B_even)).elim (fun h ↦ (hwF_gt h).ne') (fun h ↦ (hwF_lt h).ne)
    have hsum_v : ∑ i : S, c i = α * (z' ⬝ᵥ wF) := by
      have h1 := hdot_S v_vert hv_face; rw [hw_eq, smul_dotProduct, hv_eq, smul_eq_mul] at h1
      exact h1.symm
    have hmul : α * (z' ⬝ᵥ wF - 1) = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hzwF_ne)
  -- 1. P_even properties
  have hPe_bd : Bornology.IsBounded P_even.carrier := by
    let φ_inv : LinearMap.ker zLin →L[ℝ] (Fin (2 * k) → ℝ) :=
      φ.symm.toLinearMap.toContinuousLinearMap
    obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Fin D → ℝ)).mp
      (isBounded_mcDual hn ht)
    rw [Metric.isBounded_iff_subset_closedBall (0 : Fin (2 * k) → ℝ)]
    refine ⟨‖φ_inv‖ * (R + ‖y₀‖), fun x hx ↦ ?_⟩
    have hy_norm : ‖y₀ + (φ x).val‖ ≤ R := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hR ((hψ_carrier x).mp hx)
    have hφ_norm : ‖φ x‖ ≤ R + ‖y₀‖ := by
      have h1 : ‖(φ x).val‖ ≤ ‖y₀ + (φ x).val‖ + ‖y₀‖ := by
        simpa using norm_sub_le (y₀ + (φ x).val) y₀
      change ‖(φ x).val‖ ≤ R + ‖y₀‖
      linarith
    rw [Metric.mem_closedBall, dist_zero_right]
    have hx_eq : x = φ_inv (φ x) := by simp [φ_inv]
    rw [hx_eq]
    exact (φ_inv.le_opNorm (φ x)).trans (mul_le_mul_of_nonneg_left hφ_norm (norm_nonneg _))
  have hPe_int : P_even.strictInterior.Nonempty :=
    ⟨0, mem_strictInterior_iff.mpr fun i ↦ by
      rw [hPe_dot i 0, map_zero]; simp only [ZeroMemClass.coe_zero, dotProduct_zero, P_even]
      linarith [hy₀_int i]⟩
  have hPe_simple : ∀ σ : Finset (Fin n), (P_even.faceSet σ).Nonempty →
      LinearIndependent ℝ (fun i : σ ↦ P_even.normal i.val) := by
    intro σ ⟨x, hx⟩
    have hy_face := (hψ_faceSet σ x).mp hx
    have hli_mc := linearIndependent_mcDual_of_faceSet ht ⟨_, hy_face⟩
    rw [Fintype.linearIndependent_iff]; intro c hc
    let w : Fin D → ℝ := ∑ i : σ, c i • (mcDual (D := D) t).normal i.val
    have hw_ker : ∀ u : Fin D → ℝ, z' ⬝ᵥ u = 0 → w ⬝ᵥ u = 0 := by
      intro u huz
      let x' := φ.symm ⟨u, huz⟩
      have hx' : (φ x').val = u := congrArg Subtype.val (φ.apply_symm_apply ⟨u, huz⟩)
      have hdot : (∑ i : σ, c i • P_even.normal i.val) ⬝ᵥ x' = 0 := by rw [hc]; simp
      calc w ⬝ᵥ u = (∑ i : σ, c i • (mcDual (D := D) t).normal i.val) ⬝ᵥ (φ x').val := by rw [hx']
        _ = ∑ i : σ, c i * ((mcDual (D := D) t).normal i.val ⬝ᵥ (φ x').val) := by
            simp only [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
              Finset.sum_mul, Finset.mul_sum, mul_assoc]
            rw [Finset.sum_comm]
        _ = ∑ i : σ, c i * (P_even.normal i.val ⬝ᵥ x') :=
            Finset.sum_congr rfl fun i _ ↦ by rw [hPe_dot i.val x']
        _ = (∑ i : σ, c i • P_even.normal i.val) ⬝ᵥ x' := by
            simp only [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
              Finset.sum_mul, Finset.mul_sum, mul_assoc]
            rw [Finset.sum_comm]
        _ = 0 := hdot
    obtain ⟨α, hα⟩ := eq_smul_of_dotProduct_ker hz'_ne hw_ker
    have hα0 : α = 0 := halpha_zero hy_face (hψ_z x) hα
    rw [hα0, zero_smul] at hα
    exact Fintype.linearIndependent_iff.mp hli_mc c hα
  have hPe_irred : ∀ i : Fin n, ∃ x ∈ P_even.carrier, P_even.activeFacets x = {i} := by
    intro i
    obtain ⟨e₁, he₁M, hiF₁⟩ := exists_mem_blFacet_even hk hg hm i
    let F₁ := blFacet (2 * k) m e₁
    have hF₁B : F₁ ∈ B_even := mem_image.mpr ⟨e₁, he₁M, rfl⟩
    obtain ⟨w₁, hw₁P, hw₁A, hw₁_gt, _⟩ := hvert F₁ (card_blFacet (2 * k) m e₁)
      (isGaleEvenSubset_blFacet (2 * k) m e₁)
    obtain ⟨F₂, hF₂card, hF₂gale, hF₂notU, hiF₂⟩ := exists_lower_galeEven_mem hk hm i
    have hF₂notB : F₂ ∉ B_even := fun h ↦ by
      obtain ⟨e₂, _, rfl⟩ := mem_image.mp h
      exact hF₂notU (isUpperGaleEven_blFacet_even k m e₂)
    obtain ⟨w₂, hw₂P, hw₂A, _, hw₂_lt⟩ := hvert F₂ hF₂card hF₂gale
    have hzw₁ : 1 < z' ⬝ᵥ w₁ := hw₁_gt hF₁B
    have hzw₂ : z' ⬝ᵥ w₂ < 1 := hw₂_lt hF₂notB
    let α : ℝ := (1 - z' ⬝ᵥ w₂) / (z' ⬝ᵥ w₁ - z' ⬝ᵥ w₂)
    have hα0 : 0 ≤ α := div_nonneg (by linarith) (by linarith)
    have hα1 : 0 ≤ 1 - α := by
      have : α ≤ 1 := (div_le_one (by linarith)).mpr (by linarith); linarith
    let y_i : Fin D → ℝ := α • w₁ + (1 - α) • w₂
    have hy_iz : z' ⬝ᵥ y_i = 1 := by
      simp only [y_i, dotProduct_add, dotProduct_smul, smul_eq_mul, α]
      have hne : z' ⬝ᵥ w₁ - z' ⬝ᵥ w₂ ≠ 0 := by linarith
      field_simp; ring
    have hy_iface : y_i ∈ (mcDual (D := D) t).faceSet {i} :=
      (mcDual (D := D) t).convex_faceSet {i}
        ((subset_activeFacets_iff_mem_faceSet hw₁P).mp
          (hw₁A ▸ Finset.singleton_subset_iff.mpr hiF₁))
        ((subset_activeFacets_iff_mem_faceSet hw₂P).mp
          (hw₂A ▸ Finset.singleton_subset_iff.mpr hiF₂))
        hα0 hα1 (by ring)
    obtain ⟨x_i, hx_i⟩ := hψ_surj y_i hy_iz
    exact exists_activeFacets_eq_singleton_of_geomSimple hPe_simple
      ⟨x_i, (hψ_faceSet {i} x_i).mpr (hx_i.symm ▸ hy_iface)⟩
  have hP_even : P_even.IsCompactSimpleHPolytope := ⟨hPe_bd, hPe_int, hPe_irred, hPe_simple⟩
  -- 2. P_odd properties
  have hPo_bd : Bornology.IsBounded P_odd.carrier :=
    (isBounded_mcDual hn ht).subset fun y hy ↦ ((hPo_carrier y).mp hy).1
  have hPo_int : P_odd.strictInterior.Nonempty := by
    let θ : ℝ := (1 + (z' ⬝ᵥ w₀)⁻¹) / 2
    have hinv_lt : (z' ⬝ᵥ w₀)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hz'w₀
    have hθ_lt1 : θ < 1 := by dsimp only [θ]; linarith
    have hθ_gt : (z' ⬝ᵥ w₀)⁻¹ < θ := by dsimp only [θ]; linarith
    have hθ_pos : 0 < θ := lt_trans (inv_pos.mpr (by linarith)) hθ_gt
    refine ⟨θ • w₀, mem_strictInterior_iff.mpr fun j ↦ ?_⟩
    refine Fin.cases ?_ (fun i ↦ ?_) j
    · simp only [P_odd, Fin.cases_zero]; rw [neg_dotProduct, dotProduct_smul, smul_eq_mul]
      have h1 : 1 < θ * (z' ⬝ᵥ w₀) := by
        have := mul_lt_mul_of_pos_right hθ_gt (by linarith : 0 < z' ⬝ᵥ w₀)
        rwa [inv_mul_cancel₀ (by linarith)] at this
      linarith
    · simp only [P_odd, Fin.cases_succ]; rw [dotProduct_smul, smul_eq_mul]
      have h1 : (mcDual (D := D) t).normal i ⬝ᵥ w₀ ≤ 1 := by
        simpa using mem_carrier_iff.mp hw₀P i
      nlinarith
  have hPo_simple : ∀ τ : Finset (Fin (n + 1)), (P_odd.faceSet τ).Nonempty →
      LinearIndependent ℝ (fun j : τ ↦ P_odd.normal j.val) := by
    intro τ ⟨y, hy⟩
    obtain ⟨hyP, hyτ⟩ := mem_faceSet_iff.mp hy
    have hyC : y ∈ (mcDual (D := D) t).carrier := ((hPo_carrier y).mp hyP).1
    let S := succPart τ
    have hi_mem : ∀ i : S, i.val.succ ∈ τ := fun i ↦ (mem_filter.mp i.property).2
    have hyS : y ∈ (mcDual (D := D) t).faceSet S :=
      mem_faceSet_iff.mpr ⟨hyC, fun i hi ↦ by
        have h := hyτ i.succ (mem_filter.mp hi).2; simpa [P_odd] using h⟩
    have hli_S := linearIndependent_mcDual_of_faceSet ht ⟨y, hyS⟩
    rw [Fintype.linearIndependent_iff]; intro c hc
    by_cases h0 : (0 : Fin (n + 1)) ∈ τ
    · have hyz : z' ⬝ᵥ y = 1 := (hPo_act0 y).mp (mem_activeFacets_iff.mpr (hyτ 0 h0))
      let c₀ : ℝ := c ⟨0, h0⟩
      let cS : S → ℝ := fun i ↦ c ⟨i.val.succ, hi_mem i⟩
      have hsplit_sum : ∑ j : τ, c j • P_odd.normal j.val =
          c₀ • (-z') + ∑ i : S, cS i • (mcDual (D := D) t).normal i.val := by
        rw [← Finset.add_sum_erase _ _ (mem_univ (⟨0, h0⟩ : τ))]
        congr 1
        refine (Finset.sum_bij (fun i _ ↦ (⟨i.val.succ, hi_mem i⟩ : τ))
          (fun i _ ↦ mem_erase.mpr ⟨fun h ↦ Fin.succ_ne_zero i.val (congrArg Subtype.val h),
            mem_univ _⟩)
          (fun _ _ _ _ h ↦ Subtype.ext (Fin.succ_injective _ (congrArg Subtype.val h)))
          (fun j hj ↦ by
            have hj0 : j.val ≠ 0 := fun h ↦ (mem_erase.mp hj).1 (Subtype.ext h)
            obtain ⟨i, hi⟩ := Fin.exists_succ_eq.mpr hj0
            exact ⟨⟨i, mem_filter.mpr ⟨mem_univ i, hi ▸ j.property⟩⟩, mem_univ _, Subtype.ext hi⟩)
          (fun i _ ↦ by simp [P_odd, cS])).symm
      have hw_eq : (∑ i : S, cS i • (mcDual (D := D) t).normal i.val) = c₀ • z' := by
        rw [hsplit_sum, smul_neg] at hc
        exact eq_of_sub_eq_zero (by rw [sub_eq_add_neg, add_comm]; exact hc)
      have hc₀0 : c₀ = 0 := halpha_zero hyS hyz hw_eq
      rw [hc₀0, zero_smul] at hw_eq
      have hcS0 := Fintype.linearIndependent_iff.mp hli_S cS hw_eq
      intro j
      by_cases hj0 : j.val = 0
      · have hj_eq : j = ⟨0, h0⟩ := Subtype.ext hj0; rw [hj_eq]; exact hc₀0
      · obtain ⟨i, hi⟩ := Fin.exists_succ_eq.mpr hj0
        have hj_eq : j = ⟨i.succ, hi ▸ j.property⟩ := Subtype.ext hi.symm
        rw [hj_eq]; exact hcS0 ⟨i, mem_filter.mpr ⟨mem_univ i, hi ▸ j.property⟩⟩
    · have hsum_eq : ∑ i : S, c ⟨i.val.succ, hi_mem i⟩ •
          (mcDual (D := D) t).normal i.val = 0 := by
        rw [← hc]
        refine Finset.sum_bij (fun i _ ↦ (⟨i.val.succ, hi_mem i⟩ : τ))
          (fun _ _ ↦ mem_univ _)
          (fun _ _ _ _ h ↦ Subtype.ext (Fin.succ_injective _ (congrArg Subtype.val h)))
          (fun j _ ↦ by
            have hj0 : j.val ≠ 0 := fun h ↦ h0 (h ▸ j.property)
            obtain ⟨i, hi⟩ := Fin.exists_succ_eq.mpr hj0
            exact ⟨⟨i, mem_filter.mpr ⟨mem_univ i, hi ▸ j.property⟩⟩, mem_univ _, Subtype.ext hi⟩)
          (fun i _ ↦ by simp [P_odd])
      have hcS0 := Fintype.linearIndependent_iff.mp hli_S
        (fun i : S ↦ c ⟨i.val.succ, hi_mem i⟩) hsum_eq
      intro j
      have hj0 : j.val ≠ 0 := fun h ↦ h0 (h ▸ j.property)
      obtain ⟨i, hi⟩ := Fin.exists_succ_eq.mpr hj0
      have hj_eq : j = ⟨i.succ, hi ▸ j.property⟩ := Subtype.ext hi.symm
      rw [hj_eq]; exact hcS0 ⟨i, mem_filter.mpr ⟨mem_univ i, hi ▸ j.property⟩⟩
  have hPo_irred : ∀ j : Fin (n + 1), ∃ y ∈ P_odd.carrier, P_odd.activeFacets y = {j} := by
    intro j
    refine exists_activeFacets_eq_singleton_of_geomSimple hPo_simple ?_
    refine Fin.cases ?_ (fun i ↦ ?_) j
    · refine ⟨y₀, mem_faceSet_iff.mpr ⟨(hPo_carrier y₀).mpr
        ⟨mem_carrier_iff.mpr fun i ↦ by simpa using (hy₀_int i).le, hy₀_z.ge⟩, fun a ha ↦ ?_⟩⟩
      rw [mem_singleton.mp ha]; exact mem_activeFacets_iff.mp ((hPo_act0 y₀).mpr hy₀_z)
    · obtain ⟨e₁, he₁M, hiF₁⟩ := exists_mem_blFacet_even hk hg hm i
      let F₁ := blFacet (2 * k) m e₁
      obtain ⟨w₁, hw₁P, hw₁A, hw₁_gt, _⟩ := hvert F₁ (card_blFacet (2 * k) m e₁)
        (isGaleEvenSubset_blFacet (2 * k) m e₁)
      refine ⟨w₁, mem_faceSet_iff.mpr ⟨(hPo_carrier w₁).mpr
        ⟨hw₁P, (hw₁_gt (mem_image.mpr ⟨e₁, he₁M, rfl⟩)).le⟩, fun a ha ↦ ?_⟩⟩
      rw [mem_singleton.mp ha]; exact mem_activeFacets_iff.mp ((hPo_actS w₁ i).mpr (hw₁A ▸ hiF₁))
  have hP_odd : P_odd.IsCompactSimpleHPolytope := ⟨hPo_bd, hPo_int, hPo_irred, hPo_simple⟩
  -- 3. Nerve decomposition of P_odd into B_ball (0 ∉ τ) and P_even.geomNerve (0 ∈ τ)
  have hPo_not0_iff : ∀ σ : Finset (Fin n),
      σ.map (Fin.succEmb n) ∈ P_odd.geomNerve ↔ σ ∈ B_ball := by
    intro σ
    rw [mem_geomNerve_iff]
    constructor
    · intro hne
      obtain ⟨y_v, hy_v, hyv_card⟩ :=
        exists_max_active_vertex_of_card_le hPo_bd
          (fun y hy ↦ by
            have hli := hPo_simple (P_odd.activeFacets y)
              ⟨y, (subset_activeFacets_iff_mem_faceSet hy).mp Subset.rfl⟩
            have h1 := hli.fintype_card_le_finrank
            rw [Fintype.card_coe, Module.finrank_fin_fun] at h1
            exact h1)
          hne
      let G := P_odd.activeFacets y_v
      have hy_vP : y_v ∈ P_odd.carrier := (mem_faceSet_iff.mp hy_v).1
      have hσG : σ.map (Fin.succEmb n) ⊆ G := (subset_activeFacets_iff_mem_faceSet hy_vP).mpr hy_v
      have hy_vC : y_v ∈ (mcDual (D := D) t).carrier := ((hPo_carrier y_v).mp hy_vP).1
      have hy_vz : 1 ≤ z' ⬝ᵥ y_v := ((hPo_carrier y_v).mp hy_vP).2
      have hσ_succ : σ ⊆ succPart G := fun i hi ↦
        mem_filter.mpr ⟨mem_univ i, hσG (mem_map.mpr ⟨i, hi, rfl⟩)⟩
      by_cases h0G : (0 : Fin (n + 1)) ∈ G
      · let G₀ := succPart G
        have hG_eq : G = insert 0 (G₀.map (Fin.succEmb n)) := hτ_in0 h0G
        have hG₀_card : G₀.card = 2 * k := by
          have h1 := congrArg Finset.card hG_eq
          rw [Finset.card_insert_of_notMem (by simp [Fin.succEmb]), Finset.card_map, hyv_card] at h1
          omega
        have hy_vz1 : z' ⬝ᵥ y_v = 1 := (hPo_act0 y_v).mp h0G
        have hy_vactC : (mcDual (D := D) t).activeFacets y_v = G₀ := by
          ext i; simp only [G₀, succPart, mem_filter, mem_univ, true_and, G, hPo_actS]
        let L_G : (Fin D → ℝ) →ₗ[ℝ] (G₀ → ℝ) :=
          { toFun := fun u i ↦ (mcDual (D := D) t).normal i.val ⬝ᵥ u
            map_add' := fun u₁ u₂ ↦ by ext i; exact dotProduct_add _ u₁ u₂
            map_smul' := fun r u ↦ by ext i; simp [dotProduct_smul] }
        have hker_ne : LinearMap.ker L_G ≠ ⊥ := by
          intro hbot
          have hrank := LinearMap.finrank_range_add_finrank_ker L_G
          rw [hbot, finrank_bot, add_zero, Module.finrank_fin_fun] at hrank
          have hrange_le : Module.finrank ℝ (LinearMap.range L_G) ≤ G₀.card := by
            have h1 := Submodule.finrank_le (LinearMap.range L_G)
            simpa [Module.finrank_fintype_fun_eq_card] using h1
          omega
        obtain ⟨u₀, hu₀_ker, hu₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
        have hu₀_G : ∀ i ∈ G₀, (mcDual (D := D) t).normal i ⬝ᵥ u₀ = 0 := fun i hi ↦ by
          have h0 := congrFun (LinearMap.mem_ker.mp hu₀_ker) ⟨i, hi⟩; simpa [L_G] using h0
        have hzu₀_ne : z' ⬝ᵥ u₀ ≠ 0 := by
          intro h0
          have hli := hPo_simple G ⟨y_v, (subset_activeFacets_iff_mem_faceSet hy_vP).mp Subset.rfl⟩
          let M' : (G → ℝ) →ₗ[ℝ] (Fin D → ℝ) :=
            { toFun := fun c ↦ ∑ j : G, c j • P_odd.normal j.val
              map_add' := fun c₁ c₂ ↦ by simp [add_smul, Finset.sum_add_distrib]
              map_smul' := fun r c ↦ by simp [Finset.smul_sum, mul_smul] }
          have hM'_inj : Function.Injective M' := by
            rw [injective_iff_map_eq_zero]; intro c hc; ext j
            exact Fintype.linearIndependent_iff.mp hli c hc j
          have hfr : Module.finrank ℝ (G → ℝ) = Module.finrank ℝ (Fin D → ℝ) := by
            rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fin_fun, Fintype.card_coe,
              hyv_card]
          obtain ⟨c, hc⟩ :=
            (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfr).mp hM'_inj u₀
          have hu0_sq : u₀ ⬝ᵥ u₀ = 0 := by
            calc u₀ ⬝ᵥ u₀ = (∑ j : G, c j • P_odd.normal j.val) ⬝ᵥ u₀ := by rw [← hc]; rfl
              _ = ∑ j : G, c j * (P_odd.normal j.val ⬝ᵥ u₀) := by
                  simp only [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
                    Finset.sum_mul, Finset.mul_sum, mul_assoc]
                  rw [Finset.sum_comm]
              _ = 0 := Finset.sum_eq_zero fun j _ ↦ by
                  rcases j with ⟨j, hjG⟩
                  refine Fin.cases ?_ (fun i hi ↦ ?_) j hjG
                  · intro _
                    simp only [P_odd, Fin.cases_zero]; rw [neg_dotProduct, h0]; ring
                  · simp only [P_odd, Fin.cases_succ, hu₀_G i (mem_filter.mpr ⟨mem_univ i, hi⟩),
                      mul_zero]
          exact hu₀_ne ((dotProduct_self_eq_zero_iff u₀).mp hu0_sq)
        let u : Fin D → ℝ := if 0 < z' ⬝ᵥ u₀ then u₀ else -u₀
        have hzu_pos : 0 < z' ⬝ᵥ u := by
          dsimp only [u]; split_ifs with h
          · exact h
          · rw [dotProduct_neg]; linarith [lt_of_le_of_ne (not_lt.mp h) hzu₀_ne]
        have hu_ne : u ≠ 0 :=
          fun h ↦ by rw [h, dotProduct_zero] at hzu_pos; exact lt_irrefl 0 hzu_pos
        have hu_G : ∀ i ∈ G₀, (mcDual (D := D) t).normal i ⬝ᵥ u = 0 := fun i hi ↦ by
          dsimp only [u]; split_ifs
          · exact hu₀_G i hi
          · rw [dotProduct_neg, hu₀_G i hi, neg_zero]
        obtain ⟨s₁, hs₁_pos, j₁, hj₁A, hy₁P, hG₁, hj₁A'⟩ :=
          ray_push_preserve_set (isBounded_mcDual hn ht) hy_vC (hy_vactC ▸ Subset.rfl)
            hu_ne hu_G (fun i hi ↦ (hu_G i (hy_vactC ▸ hi)).le)
        let F₁ := (mcDual (D := D) t).activeFacets (y_v + s₁ • u)
        have hF₁card : F₁.card = D := by
          have h1 := Finset.card_le_card (Finset.insert_subset_iff.mpr ⟨hj₁A', hG₁⟩)
          rw [Finset.card_insert_of_notMem (hy_vactC ▸ hj₁A), hG₀_card] at h1
          have h2 : F₁.card ≤ D := card_activeFacets_mcDual_le ht
          dsimp only [F₁, D] at h1 h2 ⊢; omega
        have hF₁gale := isGaleEvenSubset_of_mcDual_vertex hn ht hy₁P hF₁card
        obtain ⟨w₁, hw₁P, hw₁A, _, hw₁_lt⟩ := hvert F₁ hF₁card hF₁gale
        have hy₁_eq : y_v + s₁ • u = w₁ :=
          mcDual_vertex_unique ht hF₁card
            ((subset_activeFacets_iff_mem_faceSet hy₁P).mp Subset.rfl)
            ((subset_activeFacets_iff_mem_faceSet hw₁P).mp (hw₁A ▸ Subset.rfl))
        have hF₁_in : F₁ ∈ B_even := by
          by_contra hnot
          have hgt : 1 < z' ⬝ᵥ w₁ := by
            rw [← hy₁_eq, dotProduct_add, hy_vz1, dotProduct_smul, smul_eq_mul]
            linarith [mul_pos hs₁_pos hzu_pos]
          linarith [hw₁_lt hnot]
        exact mem_biUnion.mpr ⟨F₁, hF₁_in, mem_powerset.mpr (hσ_succ.trans hG₁)⟩
      · let F := succPart G
        have hG_eq : G = F.map (Fin.succEmb n) := hτ_not0 h0G
        have hFcard : F.card = D := by
          have h1 := congrArg Finset.card hG_eq; rw [Finset.card_map, hyv_card] at h1; exact h1.symm
        have hy_vactC : (mcDual (D := D) t).activeFacets y_v = F := by
          ext i; simp only [F, succPart, mem_filter, mem_univ, true_and, G, hPo_actS]
        have hFgale := isGaleEvenSubset_of_mcDual_vertex hn ht hy_vC (hy_vactC ▸ hFcard)
        rw [hy_vactC] at hFgale
        obtain ⟨wF, hwFP, hwFA, _, hwF_lt⟩ := hvert F hFcard hFgale
        have hy_eq : y_v = wF :=
          mcDual_vertex_unique ht hFcard
            ((subset_activeFacets_iff_mem_faceSet hy_vC).mp (hy_vactC ▸ Subset.rfl))
            ((subset_activeFacets_iff_mem_faceSet hwFP).mp (hwFA ▸ Subset.rfl))
        have hF_in : F ∈ B_even := by
          by_contra hnot; have hlt := hwF_lt hnot; rw [← hy_eq] at hlt; linarith
        exact mem_biUnion.mpr ⟨F, hF_in, mem_powerset.mpr hσ_succ⟩
    · intro hσB
      obtain ⟨F, hFB, hσF⟩ := mem_biUnion.mp hσB
      obtain ⟨e, _, rfl⟩ := mem_image.mp hFB
      obtain ⟨wF, hwFP, hwFA, hwF_gt, _⟩ := hvert (blFacet (2 * k) m e)
        (card_blFacet (2 * k) m e) (isGaleEvenSubset_blFacet (2 * k) m e)
      refine ⟨wF, mem_faceSet_iff.mpr ⟨(hPo_carrier wF).mpr ⟨hwFP, (hwF_gt hFB).le⟩, fun j hj ↦ ?_⟩⟩
      obtain ⟨i, hiσ, rfl⟩ := mem_map.mp hj
      exact mem_activeFacets_iff.mp ((hPo_actS wF i).mpr (hwFA ▸ (mem_powerset.mp hσF) hiσ))
  have hPo_in0_iff : ∀ σ : Finset (Fin n),
      insert (0 : Fin (n + 1)) (σ.map (Fin.succEmb n)) ∈ P_odd.geomNerve ↔
        σ ∈ P_even.geomNerve := by
    intro σ
    rw [mem_geomNerve_iff, mem_geomNerve_iff]
    constructor
    · rintro ⟨y, hy⟩
      obtain ⟨hyP, hyτ⟩ := mem_faceSet_iff.mp hy
      have hyz : z' ⬝ᵥ y = 1 :=
        (hPo_act0 y).mp (mem_activeFacets_iff.mpr (hyτ 0 (mem_insert_self 0 _)))
      have hyS : y ∈ (mcDual (D := D) t).faceSet σ :=
        mem_faceSet_iff.mpr ⟨((hPo_carrier y).mp hyP).1, fun i hi ↦
          mem_activeFacets_iff.mp ((hPo_actS y i).mp (mem_activeFacets_iff.mpr
            (hyτ i.succ (mem_insert_of_mem (mem_map.mpr ⟨i, hi, rfl⟩)))))⟩
      obtain ⟨x, hx⟩ := hψ_surj y hyz
      exact ⟨x, (hψ_faceSet σ x).mpr (hx.symm ▸ hyS)⟩
    · rintro ⟨x, hx⟩
      have hyS := (hψ_faceSet σ x).mp hx
      refine ⟨y₀ + (φ x).val, mem_faceSet_iff.mpr
        ⟨(hPo_carrier _).mpr ⟨(mem_faceSet_iff.mp hyS).1, (hψ_z x).ge⟩, fun j hj ↦ ?_⟩⟩
      rcases mem_insert.mp hj with rfl | hmap
      · exact mem_activeFacets_iff.mp ((hPo_act0 _).mpr (hψ_z x))
      · obtain ⟨i, hiσ, rfl⟩ := mem_map.mp hmap
        exact mem_activeFacets_iff.mp ((hPo_actS _ i).mpr
          (mem_activeFacets_iff.mpr ((mem_faceSet_iff.mp hyS).2 i hiσ)))
  -- 4. h-polynomial splitting: hPoly(P_odd) = h_B(X) + hPoly(P_even)
  let C_even : CombPolytope (Fin n) := ⟨2 * k, P_even.geomNerve⟩
  let C_odd : CombPolytope (Fin (n + 1)) := ⟨D, P_odd.geomNerve⟩
  have hhPoly_split : C_odd.hPoly =
      (∑ r ∈ range (k + 1), Polynomial.C (g r : ℤ) * Polynomial.X ^ (D - r)) + C_even.hPoly := by
    rw [CombPolytope.hPoly_eq_sum_nerve (fun τ hτ ↦ hP_odd.card_le_of_nonempty_faceSet
        (mem_geomNerve_iff.mp hτ)),
      CombPolytope.hPoly_eq_sum_nerve (fun σ hσ ↦ hP_even.card_le_of_nonempty_faceSet
        (mem_geomNerve_iff.mp hσ))]
    dsimp only [C_odd, C_even]
    have hsplit : P_odd.geomNerve =
        (P_odd.geomNerve.filter fun τ ↦ (0 : Fin (n + 1)) ∉ τ) ∪
        (P_odd.geomNerve.filter fun τ ↦ (0 : Fin (n + 1)) ∈ τ) := by
      ext τ; simp only [mem_union, mem_filter]
      exact ⟨fun h ↦ (Classical.em ((0 : Fin (n + 1)) ∈ τ)).elim (fun h0 ↦ Or.inr ⟨h, h0⟩)
        (fun h0 ↦ Or.inl ⟨h, h0⟩), fun h ↦ h.elim And.left And.left⟩
    have hdisj : Disjoint (P_odd.geomNerve.filter fun τ ↦ (0 : Fin (n + 1)) ∉ τ)
        (P_odd.geomNerve.filter fun τ ↦ (0 : Fin (n + 1)) ∈ τ) :=
      Finset.disjoint_left.mpr fun _ h1 h2 ↦ (mem_filter.mp h1).2 (mem_filter.mp h2).2
    conv_lhs => rw [hsplit]
    rw [Finset.sum_union hdisj, ← hPoly_blBall_even hg]
    congr 1
    · refine (Finset.sum_bij (fun σ _ ↦ σ.map (Fin.succEmb n))
        (fun σ hσ ↦ mem_filter.mpr ⟨(hPo_not0_iff σ).mpr hσ, by simp [Fin.succEmb]⟩)
        (fun _ _ _ _ h ↦ Finset.map_injective _ h)
        (fun τ hτ ↦ by
          obtain ⟨hτN, h0⟩ := mem_filter.mp hτ
          have hτeq := hτ_not0 h0
          exact ⟨succPart τ, (hPo_not0_iff (succPart τ)).mp (hτeq ▸ hτN), hτeq.symm⟩)
        (fun σ _ ↦ by rw [Finset.card_map])).symm
    · refine (Finset.sum_bij (fun σ _ ↦ insert (0 : Fin (n + 1)) (σ.map (Fin.succEmb n)))
        (fun σ hσ ↦ mem_filter.mpr ⟨(hPo_in0_iff σ).mpr hσ, mem_insert_self 0 _⟩)
        (fun σ₁ _ σ₂ _ h ↦ by
          ext i
          have hi : i.succ ∈ insert (0 : Fin (n + 1)) (σ₁.map (Fin.succEmb n)) ↔
              i.succ ∈ insert (0 : Fin (n + 1)) (σ₂.map (Fin.succEmb n)) := by rw [h]
          simpa [Fin.succEmb] using hi)
        (fun τ hτ ↦ by
          obtain ⟨hτN, h0⟩ := mem_filter.mp hτ
          have hτeq := hτ_in0 h0
          exact ⟨succPart τ, (hPo_in0_iff (succPart τ)).mp (hτeq ▸ hτN), hτeq.symm⟩)
        (fun σ _ ↦ by
          rw [Finset.card_insert_of_notMem (by simp [Fin.succEmb]), Finset.card_map]
          congr 1; dsimp only [D]; omega)).symm
  -- 5. Extract h-vectors via Dehn--Sommerville on P_even and P_odd
  have hh_coeff : ∀ t : ℕ, C_odd.hVector t =
      (∑ r ∈ range (k + 1), if t = D - r then (g r : ℤ) else 0) + C_even.hVector t := fun t ↦ by
    rw [CombPolytope.hVector_def, hhPoly_split, Polynomial.coeff_add, Polynomial.finsetSum_coeff,
      ← CombPolytope.hVector_def]
    simp only [Polynomial.coeff_C_mul_X_pow]
  have hh_eq_low : ∀ i ≤ k, C_odd.hVector i = C_even.hVector i := fun i hi ↦ by
    rw [hh_coeff i]
    have h0 : ∑ r ∈ range (k + 1), (if i = D - r then (g r : ℤ) else 0) = 0 :=
      Finset.sum_eq_zero fun r hr ↦ ite_eq_right_iff.mpr fun h ↦ by
        have := mem_range.mp hr; dsimp only [D] at h; omega
    rw [h0, zero_add]
  have hh_even_eq : ∀ i ≤ k, C_even.hVector i = ∑ r ∈ range (i + 1), (g r : ℤ) := by
    intro i hi
    induction i with
    | zero =>
      rw [(hVector_dehnSommerville_of_isCompactSimpleHPolytope hP_even).1,
        Finset.sum_range_one, hg.zero_eq]
      simp
    | succ j ih =>
      have hj_lt : j < k := by omega
      have hds_odd : C_odd.hVector (D - (j + 1)) = C_odd.hVector (j + 1) :=
        (hVector_dehnSommerville_of_isCompactSimpleHPolytope hP_odd).2 (j + 1)
          (by dsimp only [D]; omega)
      have hds_even : C_even.hVector (D - (j + 1)) = C_even.hVector j := by
        rw [show D - (j + 1) = 2 * k - j by dsimp only [D]; omega]
        exact (hVector_dehnSommerville_of_isCompactSimpleHPolytope hP_even).2 j (by omega)
      have hstep := hh_coeff (D - (j + 1))
      have hsum_single :
          (∑ r ∈ range (k + 1), if D - (j + 1) = D - r then (g r : ℤ) else 0) =
            (g (j + 1) : ℤ) := by
        rw [Finset.sum_eq_single (j + 1)]
        · simp
        · intro r hr hrj
          have := mem_range.mp hr
          exact ite_eq_right_iff.mpr fun h ↦ by dsimp only [D] at h; omega
        · intro h; exact absurd (mem_range.mpr (by omega)) h
      rw [hds_odd, hds_even, hsum_single, hh_eq_low (j + 1) hi, ih (by omega)] at hstep
      rw [Finset.sum_range_succ]
      linarith
  refine ⟨P_even, P_odd, hP_even, hP_odd, hh_even_eq,
    fun i hi ↦ (hh_eq_low i hi).trans (hh_even_eq i hi)⟩

end PaperLib.SimplePolytope
