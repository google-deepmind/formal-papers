/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Polytope.SimplePolytope.MacaulayShelling
public import PaperLib.Combinatorics.SimplePolytope.Basic

/-!
# Moment-Curve Separation of Billera--Lee Gale-Even Facets

This module establishes the cyclic-polytope geometric separation theorem underlying the
Billera--Lee (1981) realization of simple convex polytopes for arbitrary finite $M$-sequences
(`PaperLib.SimplePolytope.IsMacaulaySeq`).

1. **Upper Gale-even classification**: A `(2 * k + 1)`-element Gale-even subset `F` of
   `Fin (m + 2 * k + 1)` is *upper* (`PaperLib.SimplePolytope.IsUpperGaleEven F`) if every outside
   index has oddly many elements of `F` strictly above it; upper Gale-even `(2 * k + 1)`-subsets
   biject with Billera--Lee facets `blFacet (2 * k) m e` of degree `≤ k`.
2. **Facet polynomial sign law**: For strictly monotone `t : Fin n → ℝ`, the monic polynomial
   `facetPoly t F = ∏ j ∈ F, (X - C (t j))` is negative at `t i` (`i ∉ F`) for upper Gale-even `F`
   and positive at `t i` (`i ∉ F`) for lower Gale-even `F`.
3. **Binary-exponent separation point**: Given `IsMacaulaySeq k g` and `1 ≤ g 1`, choosing
   exponentially separated negative parameters on the `(2 * k + 1)`-dimensional moment curve and
   explicit positive convex weights yields a point `z` strictly beyond all facets in
   `(macaulayOrderIdeal k g).image (blFacet (2 * k) (g 1))` and strictly beneath all other
   Gale-even `(2 * k + 1)`-subsets.

## Main definitions

- `PaperLib.SimplePolytope.IsUpperGaleEven`: upper Gale-even subset predicate.
- `PaperLib.SimplePolytope.facetPoly`: monic root polynomial `∏ j ∈ F, (X - C (t j))`.

## Main results

- `PaperLib.SimplePolytope.isUpperGaleEven_iff_exists_blFacet`: bijection between upper Gale-even
  `(2 * k + 1)`-subsets and `blFacet (2 * k) m e` with `e.degree ≤ k`.
- `PaperLib.SimplePolytope.eval_facetPoly_neg_of_isUpperGaleEven`,
  `PaperLib.SimplePolytope.eval_facetPoly_pos_of_not_isUpperGaleEven`: sign law off `F`.
- `PaperLib.SimplePolytope.exists_momentCurve_separating_blFacets`: explicit moment-curve
  separation theorem for `IsMacaulaySeq k g`.

## References

* L. J. Billera and C. W. Lee, *A proof of the sufficiency of McMullen's conditions for
  $f$-vectors of simplicial convex polytopes*, J. Combin. Theory Ser. A **31** (1981), 237--255.
* David Allen, José J. La Luz, Guarionex Salivia, Jonathan Hardwick, *Non-detectable patterns
  hidden within sequences of bits*, arXiv:2405.03587 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.SimplePolytope

open Finset

/-! ### 1. Upper Gale-even subsets and bijection with Billera--Lee facets -/

section UpperGaleEven

/-- A subset `F ⊆ Fin n` is *upper Gale-even* if it satisfies Gale's evenness condition and every
element outside `F` has an odd number of elements of `F` strictly above it. -/
def IsUpperGaleEven {n : ℕ} (F : Finset (Fin n)) : Prop :=
  IsGaleEvenSubset F ∧ ∀ i ∉ F, Odd ((F.filter fun j ↦ i < j).card)

/-- Characterization of `PaperLib.SimplePolytope.IsUpperGaleEven`. -/
theorem isUpperGaleEven_iff {n : ℕ} {F : Finset (Fin n)} :
    IsUpperGaleEven F ↔
      IsGaleEvenSubset F ∧ ∀ i ∉ F, Odd ((F.filter fun j ↦ i < j).card) :=
  Iff.rfl

private lemma filter_gt_parity_eq_of_isGaleEven {n : ℕ} {F : Finset (Fin n)}
    (hgale : IsGaleEvenSubset F) {u v : Fin n} (hu : u ∉ F) (hv : v ∉ F) :
    (F.filter (u < ·)).card % 2 = (F.filter (v < ·)).card % 2 := by
  have hlt : ∀ {a b : Fin n}, a ∉ F → b ∉ F → a < b →
      (F.filter (a < ·)).card % 2 = (F.filter (b < ·)).card % 2 := by
    intro a b ha hb hab
    have hsplit : F.filter (a < ·) =
        (F.filter fun k ↦ a < k ∧ k < b) ∪ F.filter (b < ·) := by
      ext k; simp only [mem_filter, mem_union]
      constructor
      · rintro ⟨hkF, hak⟩
        rcases lt_trichotomy k b with hkb | rfl | hbk
        · exact Or.inl ⟨hkF, hak, hkb⟩
        · exact absurd hkF hb
        · exact Or.inr ⟨hkF, hbk⟩
      · rintro (⟨hkF, hak, _⟩ | ⟨hkF, hbk⟩)
        · exact ⟨hkF, hak⟩
        · exact ⟨hkF, hab.trans hbk⟩
    have hdisj : Disjoint (F.filter fun k ↦ a < k ∧ k < b) (F.filter (b < ·)) :=
      Finset.disjoint_left.mpr fun _ h1 h2 ↦
        lt_asymm (mem_filter.mp h1).2.2 (mem_filter.mp h2).2
    rw [hsplit, Finset.card_union_of_disjoint hdisj]
    obtain ⟨r, hr⟩ := (isGaleEvenSubset_iff.mp hgale) a (mem_compl.mpr ha) b (mem_compl.mpr hb) hab
    omega
  rcases lt_trichotomy u v with huv | rfl | hvu
  · exact hlt hu hv huv
  · rfl
  · exact (hlt hv hu hvu).symm

/-- A Gale-even subset that is not upper Gale-even is lower Gale-even: every outside index has
evenly many elements of `F` strictly above it. -/
theorem even_card_filter_gt_of_not_isUpperGaleEven {n : ℕ} {F : Finset (Fin n)}
    (hgale : IsGaleEvenSubset F) (hnot : ¬ IsUpperGaleEven F) {i : Fin n} (hi : i ∉ F) :
    Even ((F.filter fun j ↦ i < j).card) := by
  have hex : ∃ u ∉ F, ¬ Odd ((F.filter fun j ↦ u < j).card) := by
    by_contra h; push Not at h; exact hnot (isUpperGaleEven_iff.mpr ⟨hgale, h⟩)
  obtain ⟨u, hu, hu_not⟩ := hex
  rw [Nat.not_odd_iff_even] at hu_not
  have hmod := filter_gt_parity_eq_of_isGaleEven hgale hu hi
  obtain ⟨r, hr⟩ := hu_not
  exact Nat.even_iff.mpr (by omega)

/-- Every even-dimensional Billera--Lee facet `blFacet (2 * k) m e` is upper Gale-even. -/
theorem isUpperGaleEven_blFacet_even (k m : ℕ) (e : Fin m →₀ ℕ) :
    IsUpperGaleEven (blFacet (2 * k) m e) := by
  rw [isUpperGaleEven_iff]
  refine ⟨isGaleEvenSubset_blFacet (2 * k) m e, fun i hi ↦ ?_⟩
  have h2k : (2 * k) / 2 = k := by omega
  have hmod : (2 * k) % 2 = 0 := by omega
  let J : Finset (Fin k) :=
    Finset.univ.filter fun j ↦ i.val < blPairLeft (2 * k) m e j.val
  let pairFn : Fin k → Finset (Fin (m + 2 * k + 1)) := fun j ↦
    {⟨blPairLeft (2 * k) m e j.val,
        Nat.lt_trans (Nat.lt_succ_self _)
          (Nat.lt_succ_of_lt (blPairLeft_succ_lt (2 * k) m e ⟨j.val, by omega⟩))⟩,
     ⟨blPairLeft (2 * k) m e j.val + 1,
        Nat.lt_succ_of_lt (blPairLeft_succ_lt (2 * k) m e ⟨j.val, by omega⟩)⟩}
  have hi_ne_last : i ≠ Fin.last (m + 2 * k) := fun h ↦
    hi (mem_blFacet_iff.mpr (Or.inr (Or.inl (by simp [h]))))
  have hi_lt_last : i < Fin.last (m + 2 * k) := lt_of_le_of_ne (Fin.le_last i) hi_ne_last
  have hpart : (blFacet (2 * k) m e).filter (i < ·) =
      insert (Fin.last (m + 2 * k)) (J.biUnion pairFn) := by
    ext x
    simp only [mem_filter, mem_insert, mem_biUnion, mem_univ, true_and, pairFn, mem_singleton,
      Fin.ext_iff, Fin.lt_def, Fin.val_last, J]
    constructor
    · rintro ⟨hxF, hix⟩
      rcases mem_blFacet_iff.mp hxF with ⟨j, hxj⟩ | hlast | ⟨hodd, _⟩
      · refine Or.inr ⟨⟨j.val, by omega⟩, ?_, hxj⟩
        by_contra hle
        have hlt : blPairLeft (2 * k) m e j.val < i.val := by
          rcases lt_or_eq_of_le (not_lt.mp hle) with h | h
          · exact h
          · exact absurd (mem_blFacet_iff.mpr (Or.inl ⟨j, Or.inl h.symm⟩)) hi
        have hright : x.val = blPairLeft (2 * k) m e j.val + 1 := by omega
        omega
      · exact Or.inl hlast
      · omega
    · rintro (hlast | ⟨j, hij, hxj⟩)
      · exact ⟨mem_blFacet_iff.mpr (Or.inr (Or.inl hlast)), by
          have : i.val < (Fin.last (m + 2 * k)).val := hi_lt_last
          simp only [Fin.val_last] at this; omega⟩
      · exact ⟨mem_blFacet_iff.mpr (Or.inl ⟨⟨j.val, by omega⟩, hxj⟩), by omega⟩
  have hnotmem : Fin.last (m + 2 * k) ∉ J.biUnion pairFn := by
    simp only [mem_biUnion, pairFn, mem_insert, mem_singleton, Fin.ext_iff, Fin.val_last,
      not_exists, not_and]
    intro j _ h
    have hlt := blPairLeft_succ_lt (2 * k) m e ⟨j.val, by omega⟩
    dsimp only at hlt
    omega
  have hdisj : (J : Set (Fin k)).PairwiseDisjoint pairFn := by
    intro j₁ _ j₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]; intro x hx₁ hx₂
    simp only [pairFn, mem_insert, mem_singleton, Fin.ext_iff, blPairLeft_eq] at hx₁ hx₂
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have := monotone_blRank e hlt.le; omega
    · have := monotone_blRank e hgt.le; omega
  have hcard_pair : ∀ j : Fin k, (pairFn j).card = 2 := fun j ↦
    Finset.card_pair fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
  rw [hpart, Finset.card_insert_of_notMem hnotmem, Finset.card_biUnion hdisj]
  simp only [hcard_pair, Finset.sum_const, smul_eq_mul]
  exact ⟨J.card, by omega⟩

/-- Exact bijection between upper Gale-even `(2 * k + 1)`-subsets of `Fin (m + 2 * k + 1)` and
Billera--Lee facets `blFacet (2 * k) m e` with `e.degree ≤ k`. -/
theorem isUpperGaleEven_iff_exists_blFacet {k m : ℕ}
    {F : Finset (Fin (m + 2 * k + 1))} (hcard : F.card = 2 * k + 1) :
    IsUpperGaleEven F ↔ ∃ e : Fin m →₀ ℕ, e.degree ≤ k ∧ F = blFacet (2 * k) m e := by
  constructor
  · intro hU
    have hU2 := (isUpperGaleEven_iff.mp hU).2
    have hlast_mem : Fin.last (m + 2 * k) ∈ F := by
      by_contra hnot
      have hodd := hU2 (Fin.last (m + 2 * k)) hnot
      have hempty : F.filter (Fin.last (m + 2 * k) < ·) = ∅ := by
        ext j; simp only [mem_filter, notMem_empty, iff_false, not_and]
        intro _; exact not_lt.mpr (Fin.le_last j)
      rw [hempty, card_empty] at hodd
      exact Nat.not_odd_zero hodd
    let F' := F.erase (Fin.last (m + 2 * k))
    have hF'card : F'.card = 2 * k := by
      rw [Finset.card_erase_of_mem hlast_mem, hcard]; omega
    let s : Fin (2 * k) ↪o Fin (m + 2 * k + 1) := F'.orderEmbOfFin hF'card
    have hs_mem : ∀ r : Fin (2 * k), s r ∈ F' := fun r ↦ F'.orderEmbOfFin_mem hF'card r
    have hs_lt_last : ∀ r : Fin (2 * k), (s r).val < m + 2 * k := fun r ↦ by
      have hne := (mem_erase.mp (hs_mem r)).1
      have hlt : (s r).val < m + 2 * k + 1 := (s r).isLt
      have hne' : (s r).val ≠ m + 2 * k := fun h ↦ hne (Fin.ext (by simp [h]))
      omega
    have hpair : ∀ j : Fin k,
        (s ⟨2 * j.val + 1, by omega⟩).val = (s ⟨2 * j.val, by omega⟩).val + 1 := by
      intro j
      set a := s ⟨2 * j.val, by omega⟩
      set b := s ⟨2 * j.val + 1, by omega⟩
      have hab : a < b := s.strictMono (Fin.lt_def.mpr (by dsimp only; omega))
      by_contra hne
      have ha1_lt : a.val + 1 < b.val := by have : a.val < b.val := hab; omega
      let i : Fin (m + 2 * k + 1) := ⟨a.val + 1, by omega⟩
      have hi_notF : i ∉ F := by
        intro hiF
        have hiF' : i ∈ F' := mem_erase.mpr ⟨fun h ↦ by
          have := congrArg Fin.val h; simp only [Fin.val_last, i] at this
          have := hs_lt_last ⟨2 * j.val + 1, by omega⟩; omega, hiF⟩
        have hirange : i ∈ Set.range s := by
          rw [Finset.range_orderEmbOfFin]; exact hiF'
        obtain ⟨r, hr⟩ := hirange
        have hgt : (⟨2 * j.val, by omega⟩ : Fin (2 * k)) < r :=
          s.strictMono.lt_iff_lt.mp (by rw [hr]; exact Fin.lt_def.mpr (by dsimp only [i]; omega))
        have hlt : r < ⟨2 * j.val + 1, by omega⟩ :=
          s.strictMono.lt_iff_lt.mp (by rw [hr]; exact ha1_lt)
        have : 2 * j.val < r.val := hgt
        have : r.val < 2 * j.val + 1 := hlt
        omega
      have hfilt : F.filter (i < ·) =
          insert (Fin.last (m + 2 * k))
            ((Finset.univ.filter fun r : Fin (2 * k) ↦ 2 * j.val + 1 ≤ r.val).image s) := by
        ext x
        simp only [mem_filter, mem_insert, mem_image, mem_univ, true_and]
        constructor
        · rintro ⟨hxF, hix⟩
          by_cases hxlast : x = Fin.last (m + 2 * k)
          · exact Or.inl hxlast
          · refine Or.inr ?_
            have hxF' : x ∈ F' := mem_erase.mpr ⟨hxlast, hxF⟩
            have hxrange : x ∈ Set.range s := by
              rw [Finset.range_orderEmbOfFin]; exact hxF'
            obtain ⟨r, hr⟩ := hxrange
            refine ⟨r, ?_, hr⟩
            by_contra hle
            have hrle : r ≤ ⟨2 * j.val, by omega⟩ := Fin.le_def.mpr (by dsimp only; omega)
            have hsle : s r ≤ a := s.monotone hrle
            have : x.val ≤ a.val := by rw [← hr]; exact hsle
            have : a.val + 1 < x.val := hix
            omega
        · rintro (rfl | ⟨r, hr, rfl⟩)
          · refine ⟨hlast_mem, Fin.lt_def.mpr ?_⟩
            have := hs_lt_last ⟨2 * j.val + 1, by omega⟩
            dsimp only [i]; simp only [Fin.val_last]; omega
          · refine ⟨(mem_erase.mp (hs_mem r)).2, Fin.lt_def.mpr ?_⟩
            have hbr : b ≤ s r := s.monotone (Fin.le_def.mpr hr)
            have : b.val ≤ (s r).val := hbr
            dsimp only [i]; omega
      have hlast_notin : Fin.last (m + 2 * k) ∉
          (Finset.univ.filter fun r : Fin (2 * k) ↦ 2 * j.val + 1 ≤ r.val).image s := by
        simp only [mem_image, mem_filter, mem_univ, true_and, not_exists, not_and]
        intro r _ hr
        have := hs_lt_last r; rw [hr, Fin.val_last] at this; omega
      have hodd := hU2 i hi_notF
      rw [hfilt, Finset.card_insert_of_notMem hlast_notin,
        Finset.card_image_of_injective _ s.injective] at hodd
      have hcnt : (Finset.univ.filter fun r : Fin (2 * k) ↦ 2 * j.val + 1 ≤ r.val).card =
          2 * k - (2 * j.val + 1) := by
        have hcompl : (Finset.univ.filter fun r : Fin (2 * k) ↦ 2 * j.val + 1 ≤ r.val).card +
            (Finset.univ.filter fun r : Fin (2 * k) ↦ r.val < 2 * j.val + 1).card = 2 * k := by
          rw [← Finset.card_union_of_disjoint]
          · convert Finset.card_fin (2 * k)
            ext r; simp only [mem_union, mem_filter, mem_univ, true_and, iff_true]; omega
          · exact Finset.disjoint_left.mpr fun r h1 h2 ↦ by
              have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
        have hlt_cnt : (Finset.univ.filter fun r : Fin (2 * k) ↦ r.val < 2 * j.val + 1).card =
            2 * j.val + 1 := by
          have hmap : (Finset.univ.filter fun r : Fin (2 * k) ↦ r.val < 2 * j.val + 1).map
              ⟨Fin.val, Fin.val_injective⟩ = Finset.range (2 * j.val + 1) := by
            ext x; simp only [mem_map, mem_filter, mem_univ, true_and,
              Function.Embedding.coeFn_mk, mem_range]
            exact ⟨fun ⟨r, hr, h⟩ ↦ h ▸ hr, fun hx ↦ ⟨⟨x, by omega⟩, hx, rfl⟩⟩
          rw [← Finset.card_map ⟨Fin.val, Fin.val_injective⟩, hmap, card_range]
        omega
      rw [hcnt] at hodd
      obtain ⟨t, ht⟩ := hodd; omega
    have hs_ge : ∀ r : Fin (2 * k), r.val ≤ (s r).val := by
      intro r
      induction hr : r.val generalizing r with
      | zero => exact Nat.zero_le _
      | succ t ih =>
        have hlt : s ⟨t, by omega⟩ < s r := s.strictMono (Fin.lt_def.mpr (by dsimp only; omega))
        have hih := ih ⟨t, by omega⟩ rfl
        have : (s ⟨t, by omega⟩).val < (s r).val := hlt
        omega
    have hstep : ∀ (a b : ℕ) (hab : a ≤ b) (hb : b < 2 * k),
        (s ⟨a, lt_of_le_of_lt hab hb⟩).val + (b - a) ≤ (s ⟨b, hb⟩).val := by
      intro a b hab hb
      induction b, hab using Nat.le_induction with
      | base => omega
      | succ t hat ih =>
        have hih := ih (by omega)
        have hlt' : s ⟨t, by omega⟩ < s ⟨t + 1, hb⟩ :=
          s.strictMono (Fin.lt_def.mpr (by dsimp only; omega))
        have : (s ⟨t, by omega⟩).val < (s ⟨t + 1, hb⟩).val := hlt'
        omega
    let q : Fin k → ℕ := fun j ↦ (s ⟨2 * j.val, by omega⟩).val - 2 * j.val
    have hq_mono : Monotone q := by
      intro j₁ j₂ h12
      dsimp only [q]
      have hge1 : 2 * j₁.val ≤ (s ⟨2 * j₁.val, by omega⟩).val := hs_ge ⟨2 * j₁.val, by omega⟩
      have hge2 : 2 * j₂.val ≤ (s ⟨2 * j₂.val, by omega⟩).val := hs_ge ⟨2 * j₂.val, by omega⟩
      rcases eq_or_lt_of_le (Fin.le_def.mp h12) with heq | hlt
      · have hEq : j₁ = j₂ := Fin.ext heq; subst hEq; exact le_rfl
      · have hs' := hstep (2 * j₁.val) (2 * j₂.val) (by omega) (by have := j₂.isLt; omega)
        omega
    have hq_le : ∀ j : Fin k, q j ≤ m := by
      intro j
      dsimp only [q]
      have hj := j.isLt
      have hs_top := hstep (2 * j.val) (2 * k - 1) (by omega) (by omega)
      have hlast_lt := hs_lt_last ⟨2 * k - 1, by omega⟩
      omega
    let e : Fin m →₀ ℕ := blRankToExp (m := m) q
    refine ⟨e, degree_blRankToExp_le q, ?_⟩
    have hrk : ∀ j : Fin k, blPairLeft (2 * k) m e j.val =
        (s ⟨2 * j.val, by omega⟩).val := fun j ↦ by
      rw [blPairLeft_eq, blRank_blRankToExp hq_mono hq_le j]
      have hge : 2 * j.val ≤ (s ⟨2 * j.val, by omega⟩).val := hs_ge ⟨2 * j.val, by omega⟩
      have hmod : (2 * k) % 2 = 0 := by omega
      rw [hmod]; dsimp only [q]; omega
    ext x
    rw [mem_blFacet_iff]
    constructor
    · intro hxF
      by_cases hxlast : x = Fin.last (m + 2 * k)
      · exact Or.inr (Or.inl (by simp [hxlast]))
      · have hxF' : x ∈ F' := mem_erase.mpr ⟨hxlast, hxF⟩
        have hxrange : x ∈ Set.range s := by
          rw [Finset.range_orderEmbOfFin]; exact hxF'
        obtain ⟨r, hr⟩ := hxrange
        let j : Fin k := ⟨r.val / 2, by omega⟩
        refine Or.inl ⟨⟨j.val, by omega⟩, ?_⟩
        rcases Nat.even_or_odd r.val with ⟨t, ht⟩ | ⟨t, ht⟩
        · left
          have hreq : r = ⟨2 * j.val, by omega⟩ := Fin.ext (by dsimp [j]; omega)
          rw [hrk j, ← hreq, hr]
        · right
          have hreq : r = ⟨2 * j.val + 1, by omega⟩ := Fin.ext (by dsimp [j]; omega)
          rw [hrk j, ← hpair j, ← hreq, hr]
    · rintro (⟨j, hxj⟩ | hlast | ⟨hodd, _⟩)
      · let j' : Fin k := ⟨j.val, by omega⟩
        rcases hxj with hl | hr
        · have hx_eq : x = s ⟨2 * j'.val, by omega⟩ := Fin.ext (by rw [hl, hrk j'])
          exact hx_eq ▸ (mem_erase.mp (hs_mem ⟨2 * j'.val, by omega⟩)).2
        · have hx_eq : x = s ⟨2 * j'.val + 1, by omega⟩ :=
            Fin.ext (by rw [hr, hrk j', hpair j'])
          exact hx_eq ▸ (mem_erase.mp (hs_mem ⟨2 * j'.val + 1, by omega⟩)).2
      · have : x = Fin.last (m + 2 * k) := Fin.ext (by simpa using hlast)
        exact this ▸ hlast_mem
      · omega
  · rintro ⟨e, _, rfl⟩
    exact isUpperGaleEven_blFacet_even k m e

end UpperGaleEven

/-! ### 2. Monic facet polynomial and sign law on the moment curve -/

section FacetPoly

/-- The monic polynomial `∏ j ∈ F, (X - C (t j))` vanishing on `{t j | j ∈ F}`. -/
noncomputable def facetPoly {n : ℕ} (t : Fin n → ℝ) (F : Finset (Fin n)) : Polynomial ℝ :=
  ∏ j ∈ F, (Polynomial.X - Polynomial.C (t j))

/-- Product formula for `PaperLib.SimplePolytope.facetPoly`. -/
theorem facetPoly_eq {n : ℕ} (t : Fin n → ℝ) (F : Finset (Fin n)) :
    facetPoly t F = ∏ j ∈ F, (Polynomial.X - Polynomial.C (t j)) := by
  rfl

/-- `facetPoly t F` is monic. -/
theorem monic_facetPoly {n : ℕ} (t : Fin n → ℝ) (F : Finset (Fin n)) :
    (facetPoly t F).Monic :=
  Polynomial.monic_prod_of_monic F _ fun j _ ↦ Polynomial.monic_X_sub_C (t j)

/-- The degree of `facetPoly t F` equals `F.card`. -/
@[simp]
theorem natDegree_facetPoly {n : ℕ} (t : Fin n → ℝ) (F : Finset (Fin n)) :
    (facetPoly t F).natDegree = F.card := by
  rw [facetPoly_eq,
    Polynomial.natDegree_prod_of_monic _ _ fun j _ ↦ Polynomial.monic_X_sub_C (t j)]
  simp

/-- Evaluation of `facetPoly t F` at `x : ℝ`. -/
@[simp]
theorem eval_facetPoly {n : ℕ} (t : Fin n → ℝ) (F : Finset (Fin n)) (x : ℝ) :
    (facetPoly t F).eval x = ∏ j ∈ F, (x - t j) := by
  simp [facetPoly_eq, Polynomial.eval_prod]

/-- `facetPoly t F` vanishes at `t i` for every `i ∈ F`. -/
theorem eval_facetPoly_eq_zero_of_mem {n : ℕ} (t : Fin n → ℝ) {F : Finset (Fin n)}
    {i : Fin n} (hi : i ∈ F) : (facetPoly t F).eval (t i) = 0 := by
  rw [eval_facetPoly]; exact Finset.prod_eq_zero hi (sub_self _)

private lemma sign_eval_facetPoly_pos {n : ℕ} {t : Fin n → ℝ} (ht : StrictMono t)
    {F : Finset (Fin n)} {i : Fin n} (hi : i ∉ F) :
    0 < (-1 : ℝ) ^ (F.filter (i < ·)).card * (facetPoly t F).eval (t i) := by
  rw [eval_facetPoly]
  have hsplit : F = F.filter (· < i) ∪ F.filter (i < ·) := by
    ext k; simp only [mem_union, mem_filter]
    constructor
    · intro hk
      rcases lt_trichotomy k i with hki | rfl | hik
      · exact Or.inl ⟨hk, hki⟩
      · exact absurd hk hi
      · exact Or.inr ⟨hk, hik⟩
    · rintro (⟨hk, _⟩ | ⟨hk, _⟩) <;> exact hk
  have hdisj : Disjoint (F.filter (· < i)) (F.filter (i < ·)) :=
    Finset.disjoint_left.mpr fun _ h1 h2 ↦ lt_asymm (mem_filter.mp h1).2 (mem_filter.mp h2).2
  have hprod : ∏ k ∈ F, (t i - t k) =
      (∏ k ∈ F.filter (· < i), (t i - t k)) * ∏ k ∈ F.filter (i < ·), (t i - t k) := by
    rw [← Finset.prod_union hdisj, ← hsplit]
  rw [hprod]
  have hneg : (-1 : ℝ) ^ (F.filter (i < ·)).card * ∏ k ∈ F.filter (i < ·), (t i - t k) =
      ∏ k ∈ F.filter (i < ·), (t k - t i) := by
    rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun _ _ ↦ by ring
  rw [← mul_assoc, mul_comm ((-1 : ℝ) ^ (F.filter (i < ·)).card), mul_assoc, hneg]
  exact mul_pos
    (Finset.prod_pos fun k hk ↦ sub_pos.mpr (ht (mem_filter.mp hk).2))
    (Finset.prod_pos fun k hk ↦ sub_pos.mpr (ht (mem_filter.mp hk).2))

/-- For strictly monotone `t` and upper Gale-even `F`, `(facetPoly t F).eval (t i) < 0` for all
`i ∉ F`. -/
theorem eval_facetPoly_neg_of_isUpperGaleEven {n : ℕ} {t : Fin n → ℝ} (ht : StrictMono t)
    {F : Finset (Fin n)} (hU : IsUpperGaleEven F) {i : Fin n} (hi : i ∉ F) :
    (facetPoly t F).eval (t i) < 0 := by
  have hpos := sign_eval_facetPoly_pos ht hi
  rw [((isUpperGaleEven_iff.mp hU).2 i hi).neg_one_pow] at hpos
  linarith

/-- For strictly monotone `t` and lower Gale-even `F`, `0 < (facetPoly t F).eval (t i)` for all
`i ∉ F`. -/
theorem eval_facetPoly_pos_of_not_isUpperGaleEven {n : ℕ} {t : Fin n → ℝ} (ht : StrictMono t)
    {F : Finset (Fin n)} (hgale : IsGaleEvenSubset F) (hnot : ¬ IsUpperGaleEven F)
    {i : Fin n} (hi : i ∉ F) :
    0 < (facetPoly t F).eval (t i) := by
  have hpos := sign_eval_facetPoly_pos ht hi
  rw [(even_card_filter_gt_of_not_isUpperGaleEven hgale hnot hi).neg_one_pow] at hpos
  linarith

end FacetPoly

/-! ### 3. Binary-exponent separation point for Billera--Lee facets -/

section BinarySeparation

private def binExp {n : ℕ} (F : Finset (Fin n)) (i : Fin n) : ℕ :=
  ∑ j ∈ F, 2 ^ (n - min i.val j.val)

private lemma sum_two_pow_sub_lt (n u v : ℕ) (huv : u < v) (hvn : v ≤ n) :
    ∑ a ∈ Finset.Ico (u + 1) v, 2 ^ (n - a) < 2 ^ (n - u) := by
  have hclosed : ∀ c : ℕ, u + c ≤ n →
      ∑ a ∈ Finset.Ico (u + 1) (u + 1 + c), 2 ^ (n - a) + 2 ^ (n - (u + c)) = 2 ^ (n - u) := by
    intro c
    induction c with
    | zero => intro _; simp
    | succ c ih =>
      intro hc
      have h1 : u + 1 ≤ u + 1 + c := by omega
      rw [show u + 1 + (c + 1) = (u + 1 + c) + 1 by omega, Finset.sum_Ico_succ_top h1]
      have hpow : 2 ^ (n - (u + 1 + c)) + 2 ^ (n - (u + (c + 1))) = 2 ^ (n - (u + c)) := by
        have heq : n - (u + c) = (n - (u + (c + 1))) + 1 := by omega
        rw [heq, pow_succ, show n - (u + 1 + c) = n - (u + (c + 1)) by omega]; ring
      have hih := ih (by omega)
      omega
  have hc := hclosed (v - (u + 1)) (by omega)
  rw [show u + 1 + (v - (u + 1)) = v by omega] at hc
  have hpos : 0 < 2 ^ (n - (u + (v - (u + 1)))) := Nat.pos_of_ne_zero (by positivity)
  omega

private lemma first_rank_diff_of_toLex_lt {m r : ℕ} {e₁ e₂ : Fin m →₀ ℕ}
    (hdeg₂ : e₂.degree = r) (hlex : toLex e₁ < toLex e₂) :
    ∃ s₀ < r,
      (∀ s < s₀, blRank e₁ s = blRank e₂ s) ∧
      blRank e₂ s₀ < blRank e₁ s₀ := by
  rw [Finsupp.Lex.lt_iff] at hlex
  obtain ⟨a, ha_eq, ha_lt⟩ := hlex
  simp only [ofLex_toLex] at ha_eq ha_lt
  have hpref_lt : ∀ b : Fin m, b < a → blPrefixSum e₁ b = blPrefixSum e₂ b := by
    intro b hb
    rw [blPrefixSum_eq, blPrefixSum_eq]
    exact Finset.sum_congr rfl fun c hc ↦ ha_eq c (lt_of_le_of_lt (mem_filter.mp hc).2 hb)
  have hpart : Finset.univ.filter (· ≤ a) = insert a (Finset.univ.filter (· < a)) := by
    ext b; simp [le_iff_eq_or_lt]
  let c_prev := ∑ b ∈ Finset.univ.filter (· < a), e₁ b
  have hc_eq : ∑ b ∈ Finset.univ.filter (· < a), e₂ b = c_prev :=
    Finset.sum_congr rfl fun b hb ↦ (ha_eq b (mem_filter.mp hb).2).symm
  have hpa₁ : blPrefixSum e₁ a = c_prev + e₁ a := by
    rw [blPrefixSum_eq, hpart, Finset.sum_insert (by simp), add_comm]
  have hpa₂ : blPrefixSum e₂ a = c_prev + e₂ a := by
    rw [blPrefixSum_eq, hpart, Finset.sum_insert (by simp), hc_eq, add_comm]
  let s₀ := c_prev + e₁ a
  have hs₀_lt : s₀ < r := by
    have hle := blPrefixSum_le_degree e₂ a
    omega
  refine ⟨s₀, hs₀_lt, fun s hs ↦ ?_, ?_⟩
  · have hiff : ∀ b : Fin m, b.val < blRank e₁ s ↔ b.val < blRank e₂ s := by
      intro b
      rw [← blPrefixSum_le_iff_lt_blRank, ← blPrefixSum_le_iff_lt_blRank]
      rcases lt_or_ge b a with hba | hab
      · rw [hpref_lt b hba]
      · have h1 : blPrefixSum e₁ a ≤ blPrefixSum e₁ b := monotone_blPrefixSum e₁ hab
        have h2 : blPrefixSum e₂ a ≤ blPrefixSum e₂ b := monotone_blPrefixSum e₂ hab
        constructor <;> intro h <;> omega
    have h1 := blRank_le e₁ s
    have h2 := blRank_le e₂ s
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact lt_irrefl _ ((hiff ⟨blRank e₁ s, lt_of_lt_of_le hlt h2⟩).mpr hlt)
    · exact lt_irrefl _ ((hiff ⟨blRank e₂ s, lt_of_lt_of_le hgt h1⟩).mp hgt)
  · have h1 := (blPrefixSum_le_iff_lt_blRank e₁ a s₀).mp (by omega)
    have h2 : ¬(a.val < blRank e₂ s₀) := by
      rw [← blPrefixSum_le_iff_lt_blRank]; omega
    omega

private lemma facet_even_mem_of_deg_lt {k m r : ℕ} (hr1 : 1 ≤ r) (hrk : r ≤ k)
    {e : Fin m →₀ ℕ} (hdeg : e.degree < r) :
    (⟨m + 2 * r - 1, by omega⟩ : Fin (m + 2 * k + 1)) ∈ blFacet (2 * k) m e := by
  rw [mem_blFacet_iff]
  refine Or.inl ⟨⟨r - 1, by omega⟩, Or.inr ?_⟩
  have hrk_eq : blRank e (r - 1) = m := (blRank_eq_m_iff e (r - 1)).mpr (by omega)
  dsimp only
  rw [blPairLeft_eq, hrk_eq]
  omega

private lemma facet_even_notMem_of_deg_eq {k m r : ℕ} (hr1 : 1 ≤ r) (hrk : r ≤ k)
    {e : Fin m →₀ ℕ} (hdeg : e.degree = r) :
    (⟨m + 2 * r - 1, by omega⟩ : Fin (m + 2 * k + 1)) ∉ blFacet (2 * k) m e := by
  rw [mem_blFacet_iff]
  rintro (⟨j, hj⟩ | hlast | ⟨hodd, _⟩)
  · dsimp only at hj
    rw [blPairLeft_eq] at hj
    rcases lt_or_ge j.val r with hjr | hrj
    · have hlt := (blRank_lt_m_iff e j.val).mpr (by omega)
      omega
    · have hge := (blRank_eq_m_iff e j.val).mpr (by omega)
      omega
  · dsimp only at hlast; omega
  · omega

private lemma binExp_split {n : ℕ} (F : Finset (Fin n)) (i : Fin n) :
    binExp F i = (∑ j ∈ F.filter (· < i), 2 ^ (n - j.val)) +
      (F.filter (i ≤ ·)).card * 2 ^ (n - i.val) := by
  rw [binExp]
  have hpart : F = F.filter (· < i) ∪ F.filter (i ≤ ·) := by
    ext j; simp only [mem_union, mem_filter]
    exact ⟨fun hj ↦ (lt_or_ge j i).elim (fun h ↦ Or.inl ⟨hj, h⟩) (fun h ↦ Or.inr ⟨hj, h⟩),
      fun h ↦ h.elim And.left And.left⟩
  have hdisj : Disjoint (F.filter (· < i)) (F.filter (i ≤ ·)) :=
    Finset.disjoint_left.mpr fun _ h1 h2 ↦ not_lt.mpr (mem_filter.mp h2).2 (mem_filter.mp h1).2
  conv_lhs => rw [hpart]
  rw [Finset.sum_union hdisj]
  congr 1
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hji : j.val < i.val := (mem_filter.mp hj).2
    rw [Nat.min_eq_right hji.le]
  · calc ∑ j ∈ F.filter (i ≤ ·), 2 ^ (n - min i.val j.val)
        = ∑ _j ∈ F.filter (i ≤ ·), 2 ^ (n - i.val) :=
          Finset.sum_congr rfl fun j hj ↦ by
            have hij : i.val ≤ j.val := (mem_filter.mp hj).2
            rw [Nat.min_eq_left hij]
      _ = (F.filter (i ≤ ·)).card * 2 ^ (n - i.val) := by simp

private lemma binExp_lt_of_first_rank_gt {k m r : ℕ} (_hr1 : 1 ≤ r) (hrk : r ≤ k)
    {e₁ e₂ : Fin m →₀ ℕ} (hdeg₁ : r ≤ e₁.degree) (hdeg₂ : e₂.degree = r)
    {s₀ : ℕ} (hs₀ : s₀ < r)
    (heq : ∀ s < s₀, blRank e₁ s = blRank e₂ s)
    (hgt : blRank e₂ s₀ < blRank e₁ s₀) :
    let i_r : Fin (m + 2 * k + 1) := ⟨m + 2 * r - 1, by omega⟩
    binExp (blFacet (2 * k) m e₁) i_r < binExp (blFacet (2 * k) m e₂) i_r := by
  intro i_r
  let n := m + 2 * k + 1
  let F₁ := blFacet (2 * k) m e₁
  let F₂ := blFacet (2 * k) m e₂
  have hcard₁ : F₁.card = 2 * k + 1 := card_blFacet (2 * k) m e₁
  have hcard₂ : F₂.card = 2 * k + 1 := card_blFacet (2 * k) m e₂
  have hp_lt_ir : ∀ (e : Fin m →₀ ℕ), r ≤ e.degree → ∀ s < r,
      blPairLeft (2 * k) m e s + 1 < i_r.val := fun e he s hs ↦ by
    have hlt := (blRank_lt_m_iff e s).mpr (by omega)
    rw [blPairLeft_eq]; dsimp only [i_r]; omega
  have hp₂_ge_ir : ∀ s : ℕ, r ≤ s → i_r.val < blPairLeft (2 * k) m e₂ s := fun s hs ↦ by
    have heq' := (blRank_eq_m_iff e₂ s).mpr (by omega)
    rw [blPairLeft_eq, heq']; dsimp only [i_r]; omega
  have hfilt₂_lt : F₂.filter (· < i_r) =
      (Finset.univ.filter fun s : Fin k ↦ s.val < r).biUnion fun s ↦
        ({⟨blPairLeft (2 * k) m e₂ s.val,
            Nat.lt_trans (Nat.lt_succ_self _)
              (Nat.lt_succ_of_lt (blPairLeft_succ_lt (2 * k) m e₂ ⟨s.val, by omega⟩))⟩,
          ⟨blPairLeft (2 * k) m e₂ s.val + 1,
            Nat.lt_succ_of_lt (blPairLeft_succ_lt (2 * k) m e₂ ⟨s.val, by omega⟩)⟩} :
          Finset (Fin n)) := by
    ext x
    simp only [mem_filter, mem_biUnion, mem_univ, true_and, mem_insert, mem_singleton, Fin.ext_iff,
      Fin.lt_def, F₂, mem_blFacet_iff]
    constructor
    · rintro ⟨⟨j, hj⟩ | hlast | ⟨hodd, _⟩, hxi⟩
      · refine ⟨⟨j.val, by omega⟩, ?_, hj⟩
        by_contra hge
        have := hp₂_ge_ir j.val (not_lt.mp hge)
        omega
      · dsimp only [i_r] at hxi; omega
      · omega
    · rintro ⟨s, hsr, hsx⟩
      have hlt := hp_lt_ir e₂ (by omega) s.val hsr
      exact ⟨Or.inl ⟨⟨s.val, by omega⟩, hsx⟩, by omega⟩
  have hcard_lt₂ : (F₂.filter (· < i_r)).card = 2 * r := by
    rw [hfilt₂_lt, Finset.card_biUnion]
    · have hpair_c : ∀ s : Fin k,
          ({⟨blPairLeft (2 * k) m e₂ s.val,
              Nat.lt_trans (Nat.lt_succ_self _)
                (Nat.lt_succ_of_lt (blPairLeft_succ_lt (2 * k) m e₂ ⟨s.val, by omega⟩))⟩,
            ⟨blPairLeft (2 * k) m e₂ s.val + 1,
              Nat.lt_succ_of_lt (blPairLeft_succ_lt (2 * k) m e₂ ⟨s.val, by omega⟩)⟩} :
            Finset (Fin n)).card = 2 := fun s ↦
        Finset.card_pair fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
      simp only [hpair_c, Finset.sum_const, smul_eq_mul]
      have hcnt : (Finset.univ.filter fun s : Fin k ↦ s.val < r).card = r := by
        have hmap : (Finset.univ.filter fun s : Fin k ↦ s.val < r).map
            ⟨Fin.val, Fin.val_injective⟩ = Finset.range r := by
          ext x; simp only [mem_map, mem_filter, mem_univ, true_and,
            Function.Embedding.coeFn_mk, mem_range]
          exact ⟨fun ⟨s, hs, h⟩ ↦ h ▸ hs, fun hx ↦ ⟨⟨x, by omega⟩, hx, rfl⟩⟩
        rw [← Finset.card_map ⟨Fin.val, Fin.val_injective⟩, hmap, card_range]
      rw [hcnt]; ring
    · intro s₁ _ s₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]; intro x hx₁ hx₂
      simp only [mem_insert, mem_singleton, Fin.ext_iff, blPairLeft_eq] at hx₁ hx₂
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt'
      · have := monotone_blRank e₂ hlt.le; omega
      · have := monotone_blRank e₂ hgt'.le; omega
  have hcard_lt₁_ge : 2 * r ≤ (F₁.filter (· < i_r)).card := by
    let S₁ : Finset (Fin n) :=
      (Finset.univ.filter fun s : Fin k ↦ s.val < r).biUnion fun s ↦
        {⟨blPairLeft (2 * k) m e₁ s.val,
            Nat.lt_trans (Nat.lt_succ_self _)
              (Nat.lt_succ_of_lt (blPairLeft_succ_lt (2 * k) m e₁ ⟨s.val, by omega⟩))⟩,
         ⟨blPairLeft (2 * k) m e₁ s.val + 1,
            Nat.lt_succ_of_lt (blPairLeft_succ_lt (2 * k) m e₁ ⟨s.val, by omega⟩)⟩}
    have hsub : S₁ ⊆ F₁.filter (· < i_r) := by
      intro x hx
      simp only [S₁, mem_biUnion, mem_filter, mem_univ, true_and, mem_insert, mem_singleton,
        Fin.ext_iff] at hx
      obtain ⟨s, hsr, hsx⟩ := hx
      have hlt := hp_lt_ir e₁ hdeg₁ s.val hsr
      exact mem_filter.mpr
        ⟨mem_blFacet_iff.mpr (Or.inl ⟨⟨s.val, by omega⟩, hsx⟩), Fin.lt_def.mpr (by omega)⟩
    have hcardS₁ : S₁.card = 2 * r := by
      rw [Finset.card_biUnion]
      · have hpair_c : ∀ s : Fin k,
            ({⟨blPairLeft (2 * k) m e₁ s.val,
                Nat.lt_trans (Nat.lt_succ_self _)
                  (Nat.lt_succ_of_lt (blPairLeft_succ_lt (2 * k) m e₁ ⟨s.val, by omega⟩))⟩,
              ⟨blPairLeft (2 * k) m e₁ s.val + 1,
                Nat.lt_succ_of_lt (blPairLeft_succ_lt (2 * k) m e₁ ⟨s.val, by omega⟩)⟩} :
              Finset (Fin n)).card = 2 := fun s ↦
          Finset.card_pair fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
        simp only [hpair_c, Finset.sum_const, smul_eq_mul]
        have hcnt : (Finset.univ.filter fun s : Fin k ↦ s.val < r).card = r := by
          have hmap : (Finset.univ.filter fun s : Fin k ↦ s.val < r).map
              ⟨Fin.val, Fin.val_injective⟩ = Finset.range r := by
            ext x; simp only [mem_map, mem_filter, mem_univ, true_and,
              Function.Embedding.coeFn_mk, mem_range]
            exact ⟨fun ⟨s, hs, h⟩ ↦ h ▸ hs, fun hx ↦ ⟨⟨x, by omega⟩, hx, rfl⟩⟩
          rw [← Finset.card_map ⟨Fin.val, Fin.val_injective⟩, hmap, card_range]
        rw [hcnt]; ring
      · intro s₁ _ s₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]; intro x hx₁ hx₂
        simp only [mem_insert, mem_singleton, Fin.ext_iff, blPairLeft_eq] at hx₁ hx₂
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt'
        · have := monotone_blRank e₁ hlt.le; omega
        · have := monotone_blRank e₁ hgt'.le; omega
    exact hcardS₁ ▸ Finset.card_le_card hsub
  have hge_le : (F₁.filter (i_r ≤ ·)).card ≤ (F₂.filter (i_r ≤ ·)).card := by
    have hs1 : (F₁.filter (· < i_r)).card + (F₁.filter (i_r ≤ ·)).card = F₁.card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext x; simp only [mem_union, mem_filter]
        exact ⟨fun h ↦ h.elim And.left And.left,
          fun hx ↦ (lt_or_ge x i_r).elim (fun h ↦ Or.inl ⟨hx, h⟩) (fun h ↦ Or.inr ⟨hx, h⟩)⟩
      · exact Finset.disjoint_left.mpr fun _ h1 h2 ↦
          not_lt.mpr (mem_filter.mp h2).2 (mem_filter.mp h1).2
    have hs2 : (F₂.filter (· < i_r)).card + (F₂.filter (i_r ≤ ·)).card = F₂.card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext x; simp only [mem_union, mem_filter]
        exact ⟨fun h ↦ h.elim And.left And.left,
          fun hx ↦ (lt_or_ge x i_r).elim (fun h ↦ Or.inl ⟨hx, h⟩) (fun h ↦ Or.inr ⟨hx, h⟩)⟩
      · exact Finset.disjoint_left.mpr fun _ h1 h2 ↦
          not_lt.mpr (mem_filter.mp h2).2 (mem_filter.mp h1).2
    omega
  let p₀ := blPairLeft (2 * k) m e₂ s₀
  have hp₀_lt : p₀ + 1 < i_r.val := hp_lt_ir e₂ (by omega) s₀ hs₀
  have hpref_eq : (F₁.filter (· < i_r)).filter (fun x ↦ x.val < p₀) =
      (F₂.filter (· < i_r)).filter (fun x ↦ x.val < p₀) := by
    ext x
    simp only [mem_filter, F₁, F₂, mem_blFacet_iff]
    constructor
    · rintro ⟨⟨⟨j, hj⟩ | hlast | ⟨hodd, _⟩, hxi⟩, hxp⟩
      · have hjs₀ : j.val < s₀ := by
          by_contra hge
          have h1 := monotone_blRank e₁ (not_lt.mp hge)
          have h2 : blPairLeft (2 * k) m e₁ j.val ≥ p₀ + 1 := by
            rw [blPairLeft_eq]; dsimp only [p₀]; rw [blPairLeft_eq]; omega
          omega
        refine ⟨⟨Or.inl ⟨j, ?_⟩, hxi⟩, hxp⟩
        rwa [blPairLeft_eq, heq j.val hjs₀, ← blPairLeft_eq] at hj
      · dsimp only [i_r] at hxi; omega
      · omega
    · rintro ⟨⟨⟨j, hj⟩ | hlast | ⟨hodd, _⟩, hxi⟩, hxp⟩
      · have hjs₀ : j.val < s₀ := by
          by_contra hge
          have h1 := monotone_blRank e₂ (not_lt.mp hge)
          have h2 : blPairLeft (2 * k) m e₂ j.val ≥ p₀ := by
            rw [blPairLeft_eq]; dsimp only [p₀]; rw [blPairLeft_eq]; omega
          omega
        refine ⟨⟨Or.inl ⟨j, ?_⟩, hxi⟩, hxp⟩
        rwa [blPairLeft_eq, ← heq j.val hjs₀, ← blPairLeft_eq] at hj
      · dsimp only [i_r] at hxi; omega
      · omega
  have hp₀_notF₁ : (⟨p₀, by omega⟩ : Fin n) ∉ F₁ := by
    rw [mem_blFacet_iff]
    rintro (⟨j, hj⟩ | hlast | ⟨hodd, _⟩)
    · dsimp only [p₀] at hj
      rcases lt_or_ge j.val s₀ with hlt | hge
      · have h1 := heq j.val hlt
        have h2 := monotone_blRank e₂ hlt.le
        rw [blPairLeft_eq, blPairLeft_eq] at hj; omega
      · have h1 := monotone_blRank e₁ hge
        rw [blPairLeft_eq, blPairLeft_eq] at hj; omega
    · dsimp only at hlast; omega
    · omega
  have hp₀_inF₂ : (⟨p₀, by omega⟩ : Fin n) ∈ (F₂.filter (· < i_r)).filter (fun x ↦ p₀ ≤ x.val) := by
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨?_, Fin.lt_def.mpr (by dsimp only; omega)⟩, le_rfl⟩
    exact mem_blFacet_iff.mpr (Or.inl ⟨⟨s₀, by omega⟩, Or.inl rfl⟩)
  have htail₁_lt :
      ∑ j ∈ (F₁.filter (· < i_r)).filter (fun x ↦ p₀ ≤ x.val), 2 ^ (n - j.val) <
        2 ^ (n - p₀) := by
    have hmap_sub : ((F₁.filter (· < i_r)).filter (fun x ↦ p₀ ≤ x.val)).map
        ⟨Fin.val, Fin.val_injective⟩ ⊆ Finset.Ico (p₀ + 1) i_r.val := by
      intro a ha
      obtain ⟨x, hx, rfl⟩ := mem_map.mp ha
      obtain ⟨hx1, hx2⟩ := mem_filter.mp hx
      obtain ⟨hxF₁, hxi⟩ := mem_filter.mp hx1
      have hxne : x.val ≠ p₀ := fun h ↦ by
        have hxeq : (⟨p₀, by omega⟩ : Fin n) = x := Fin.ext h.symm
        exact hp₀_notF₁ (hxeq ▸ hxF₁)
      have hxi' : x.val < i_r.val := hxi
      change x.val ∈ Finset.Ico (p₀ + 1) i_r.val
      exact Finset.mem_Ico.mpr ⟨by omega, hxi'⟩
    calc ∑ j ∈ (F₁.filter (· < i_r)).filter (fun x ↦ p₀ ≤ x.val), 2 ^ (n - j.val)
        = ∑ a ∈ ((F₁.filter (· < i_r)).filter (fun x ↦ p₀ ≤ x.val)).map
            ⟨Fin.val, Fin.val_injective⟩, 2 ^ (n - a) := by
          rw [Finset.sum_map]; rfl
      _ ≤ ∑ a ∈ Finset.Ico (p₀ + 1) i_r.val, 2 ^ (n - a) := Finset.sum_le_sum_of_subset hmap_sub
      _ < 2 ^ (n - p₀) := sum_two_pow_sub_lt n p₀ i_r.val (by omega) i_r.isLt.le
  have htail₂_ge :
      2 ^ (n - p₀) ≤ ∑ j ∈ (F₂.filter (· < i_r)).filter (fun x ↦ p₀ ≤ x.val), 2 ^ (n - j.val) :=
    Finset.single_le_sum (f := fun j : Fin n ↦ 2 ^ (n - j.val)) (fun _ _ ↦ Nat.zero_le _) hp₀_inF₂
  have hsum_split : ∀ S : Finset (Fin n),
      ∑ j ∈ S, 2 ^ (n - j.val) =
        (∑ j ∈ S.filter (fun x ↦ x.val < p₀), 2 ^ (n - j.val)) +
        (∑ j ∈ S.filter (fun x ↦ p₀ ≤ x.val), 2 ^ (n - j.val)) := by
    intro S
    rw [← Finset.sum_union]
    · congr 1; ext x; simp only [mem_union, mem_filter]
      exact ⟨fun hx ↦ (lt_or_ge x.val p₀).elim (fun h ↦ Or.inl ⟨hx, h⟩) (fun h ↦ Or.inr ⟨hx, h⟩),
        fun h ↦ h.elim And.left And.left⟩
    · exact Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
        have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
  rw [binExp_split F₁ i_r, binExp_split F₂ i_r, hsum_split (F₁.filter (· < i_r)),
    hsum_split (F₂.filter (· < i_r)), hpref_eq]
  have hge_mul : (F₁.filter (i_r ≤ ·)).card * 2 ^ (n - i_r.val) ≤
      (F₂.filter (i_r ≤ ·)).card * 2 ^ (n - i_r.val) :=
    Nat.mul_le_mul_right _ hge_le
  exact Nat.add_lt_add_of_lt_of_le (Nat.add_lt_add_left (lt_of_lt_of_le htail₁_lt htail₂_ge) _)
    hge_mul

private lemma binExp_le_of_notMem_ideal_and_min_outside {k m r : ℕ}
    (hr1 : 1 ≤ r) (hrk : r ≤ k)
    {e_star e : Fin m →₀ ℕ} (_hstar_deg : e_star.degree = r) (he_deg : e.degree = r)
    (hlex : toLex e_star ≤ toLex e) :
    let i_r : Fin (m + 2 * k + 1) := ⟨m + 2 * r - 1, by omega⟩
    binExp (blFacet (2 * k) m e_star) i_r ≤ binExp (blFacet (2 * k) m e) i_r := by
  rcases eq_or_lt_of_le hlex with heq | hlt
  · have hEq : e_star = e := toLex.injective heq
    subst hEq; exact le_rfl
  · obtain ⟨s₀, hs₀, heq, hgt⟩ := first_rank_diff_of_toLex_lt he_deg hlt
    exact (binExp_lt_of_first_rank_gt hr1 hrk (by omega) he_deg hs₀ heq hgt).le

private lemma abs_sub_t_bounds {n : ℕ} {M : ℝ} (hM : 4 ≤ M) {a b : Fin n} (hab : a ≠ b) :
    let t : Fin n → ℝ := fun x ↦ -((M ^ 2) ^ (2 ^ (n - x.val)))
    (1 / 2 : ℝ) * (M ^ 2) ^ (2 ^ (n - min a.val b.val)) ≤ |t a - t b| ∧
      |t a - t b| ≤ (M ^ 2) ^ (2 ^ (n - min a.val b.val)) := by
  intro t
  have hM2 : (2 : ℝ) ≤ M ^ 2 := by nlinarith
  have hM2_pos : (0 : ℝ) < M ^ 2 := by positivity
  have hordered : ∀ u v : Fin n, u < v →
      (1 / 2 : ℝ) * (M ^ 2) ^ (2 ^ (n - u.val)) ≤ t v - t u ∧
        t v - t u ≤ (M ^ 2) ^ (2 ^ (n - u.val)) := by
    intro u v huv
    have huv' : u.val < v.val := huv
    have hvn : v.val < n := v.isLt
    have hexp_ge : 2 ^ (n - v.val) + 1 ≤ 2 ^ (n - u.val) := by
      have h1 : n - v.val + 1 ≤ n - u.val := by omega
      have h2 : 2 ^ (n - v.val + 1) ≤ 2 ^ (n - u.val) := Nat.pow_le_pow_right (by omega) h1
      have h3 : 1 ≤ 2 ^ (n - v.val) := Nat.one_le_pow _ _ (by omega)
      rw [pow_succ] at h2; omega
    have hpow_le : (M ^ 2) ^ (2 ^ (n - v.val)) * 2 ≤ (M ^ 2) ^ (2 ^ (n - u.val)) := by
      calc (M ^ 2) ^ (2 ^ (n - v.val)) * 2
          ≤ (M ^ 2) ^ (2 ^ (n - v.val)) * (M ^ 2) :=
            mul_le_mul_of_nonneg_left hM2 (pow_nonneg hM2_pos.le _)
        _ = (M ^ 2) ^ (2 ^ (n - v.val) + 1) := (pow_succ _ _).symm
        _ ≤ (M ^ 2) ^ (2 ^ (n - u.val)) := pow_le_pow_right₀ (by linarith) hexp_ge
    have htv_pos : 0 ≤ (M ^ 2) ^ (2 ^ (n - v.val)) := pow_nonneg hM2_pos.le _
    dsimp only [t]
    constructor <;> linarith
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · have hmin : min a.val b.val = a.val := Nat.min_eq_left hlt.le
    obtain ⟨h1, h2⟩ := hordered a b hlt
    have hpos : 0 ≤ t b - t a := by
      have : 0 ≤ (1 / 2 : ℝ) * (M ^ 2) ^ (2 ^ (n - a.val)) := by positivity
      linarith
    rw [hmin, abs_sub_comm, abs_of_nonneg hpos]
    exact ⟨h1, h2⟩
  · have hmin : min a.val b.val = b.val := Nat.min_eq_right hgt.le
    obtain ⟨h1, h2⟩ := hordered b a hgt
    have hpos : 0 ≤ t a - t b := by
      have : 0 ≤ (1 / 2 : ℝ) * (M ^ 2) ^ (2 ^ (n - b.val)) := by positivity
      linarith
    rw [hmin, abs_of_nonneg hpos]
    exact ⟨h1, h2⟩

private lemma abs_eval_facetPoly_bounds {n D : ℕ} {M : ℝ} (hM : 4 ≤ M)
    {F : Finset (Fin n)} (hcard : F.card = D) {i : Fin n} (hi : i ∉ F) :
    let t : Fin n → ℝ := fun x ↦ -((M ^ 2) ^ (2 ^ (n - x.val)))
    ((2 : ℝ) ^ D)⁻¹ * (M : ℝ) ^ (2 * binExp F i) ≤ |(facetPoly t F).eval (t i)| ∧
      |(facetPoly t F).eval (t i)| ≤ (M : ℝ) ^ (2 * binExp F i) := by
  intro t
  rw [eval_facetPoly, Finset.abs_prod]
  have hprod_pow : (∏ j ∈ F, (M ^ 2) ^ (2 ^ (n - min i.val j.val))) =
      (M : ℝ) ^ (2 * binExp F i) := by
    rw [Finset.prod_pow_eq_pow_sum, ← pow_mul]; rfl
  constructor
  · have hlb : ∀ j ∈ F, (1 / 2 : ℝ) * (M ^ 2) ^ (2 ^ (n - min i.val j.val)) ≤ |t i - t j| :=
      fun j hj ↦ (abs_sub_t_bounds (a := i) (b := j) hM (fun h ↦ hi (h ▸ hj))).1
    have hprod_le : (∏ j ∈ F, (1 / 2 : ℝ) * (M ^ 2) ^ (2 ^ (n - min i.val j.val))) ≤
        ∏ j ∈ F, |t i - t j| :=
      Finset.prod_le_prod₀ (fun j _ ↦ by positivity) hlb
    rw [Finset.prod_mul_distrib, Finset.prod_const, hcard, hprod_pow] at hprod_le
    simpa [one_div, inv_pow] using hprod_le
  · have hub : ∀ j ∈ F, |t i - t j| ≤ (M ^ 2) ^ (2 ^ (n - min i.val j.val)) :=
      fun j hj ↦ (abs_sub_t_bounds (a := i) (b := j) hM (fun h ↦ hi (h ▸ hj))).2
    have hprod_le : (∏ j ∈ F, |t i - t j|) ≤ ∏ j ∈ F, (M ^ 2) ^ (2 ^ (n - min i.val j.val)) :=
      Finset.prod_le_prod₀ (fun j _ ↦ abs_nonneg _) hub
    rwa [hprod_pow] at hprod_le

/-- **Billera--Lee moment-curve separation theorem**: for any `k : ℕ` and `g : ℕ → ℕ` satisfying
`IsMacaulaySeq k g` with `1 ≤ g 1`, setting `D = 2 * k + 1`, `m = g 1`, and `n = m + 2 * k + 1`,
there exist a strictly monotone parameter sequence `t : Fin n → ℝ` and a point `z : Fin D → ℝ`
such that for every Gale-even `D`-subset `F ⊆ Fin n`, letting `P = facetPoly t F`, the affine
evaluation `val = (∑ j, P.coeff (j + 1) * z j) + P.coeff 0` satisfies:
- `0 < val` if `F ∈ (macaulayOrderIdeal k g).image (blFacet (2 * k) m)`,
- `val < 0` if `IsUpperGaleEven F` and `F ∉ (macaulayOrderIdeal k g).image (blFacet (2 * k) m)`,
- `0 < val` if `¬ IsUpperGaleEven F`. -/
theorem exists_momentCurve_separating_blFacets {k : ℕ} {g : ℕ → ℕ}
    (hg : IsMacaulaySeq k g) (hm : 1 ≤ g 1) :
    let D := 2 * k + 1
    let m := g 1
    let n := m + 2 * k + 1
    ∃ (t : Fin n → ℝ) (z : Fin D → ℝ),
      StrictMono t ∧
      ∀ F : Finset (Fin n), F.card = D → IsGaleEvenSubset F →
        let P := facetPoly t F
        let val := (∑ j : Fin D, P.coeff (j.val + 1) * z j) + P.coeff 0
        (F ∈ (macaulayOrderIdeal k g).image (blFacet (2 * k) m) → 0 < val) ∧
        (IsUpperGaleEven F →
          F ∉ (macaulayOrderIdeal k g).image (blFacet (2 * k) m) → val < 0) ∧
        (¬ IsUpperGaleEven F → 0 < val) := by
  intro D m n
  let M : ℝ := 4 * (n : ℝ) * (2 : ℝ) ^ D + 4
  have hM4 : 4 ≤ M := by
    have : (0 : ℝ) ≤ 4 * (n : ℝ) * (2 : ℝ) ^ D := by positivity
    dsimp only [M]; linarith
  have hM_pos : 0 < M := by linarith
  have hM_ge_one : 1 ≤ M := by linarith
  let t : Fin n → ℝ := fun a ↦ -((M ^ 2) ^ (2 ^ (n - a.val)))
  have ht : StrictMono t := by
    intro a b hab
    have hlt_pow : 2 ^ (n - b.val) < 2 ^ (n - a.val) :=
      Nat.pow_lt_pow_right (by omega) (by have : a.val < b.val := hab; have := b.isLt; omega)
    have hM2_gt1 : (1 : ℝ) < M ^ 2 := by nlinarith
    have hpow := pow_lt_pow_right₀ hM2_gt1 hlt_pow
    dsimp only [t]; linarith
  let active (r : ℕ) : Prop :=
    1 ≤ r ∧ r ≤ k ∧ ∃ e : Fin m →₀ ℕ, e.degree = r ∧ e ∉ macaulayOrderIdeal k g
  have hex_min : ∀ r : ℕ, active r →
      ∃ e_star : Fin m →₀ ℕ,
        e_star.degree = r ∧ e_star ∉ macaulayOrderIdeal k g ∧
        ∀ e' : Fin m →₀ ℕ, e'.degree = r → e' ∉ macaulayOrderIdeal k g →
          toLex e_star ≤ toLex e' := by
    intro r ⟨_, _, e₀, he₀_deg, he₀_not⟩
    obtain ⟨m', hm'⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    let castE : (Fin (m' + 1) →₀ ℕ) ≃ (Fin m →₀ ℕ) :=
      Finsupp.equivFunOnFinite.trans
        ((Equiv.arrowCongr (finCongr hm'.symm) (Equiv.refl ℕ)).trans Finsupp.equivFunOnFinite.symm)
    have hcast_deg : ∀ u : Fin (m' + 1) →₀ ℕ, (castE u).degree = u.degree := fun u ↦ by
      have hd1 : (castE u).degree = ∑ a : Fin m, castE u a := by
        rw [Finsupp.degree_apply]
        exact Finset.sum_subset (subset_univ _) fun _ _ ha ↦ by simpa using ha
      have hd2 : u.degree = ∑ b : Fin (m' + 1), u b := by
        rw [Finsupp.degree_apply]
        exact Finset.sum_subset (subset_univ _) fun _ _ ha ↦ by simpa using ha
      rw [hd1, hd2]
      exact Equiv.sum_comp (finCongr hm') (fun b : Fin (m' + 1) ↦ u b)
    let S : Finset (Fin m →₀ ℕ) :=
      ((MvPolynomial.monomialExpFinset m' r).map castE.toEmbedding).filter
        (· ∉ macaulayOrderIdeal k g)
    have hS_mem : ∀ e : Fin m →₀ ℕ, e ∈ S ↔ e.degree = r ∧ e ∉ macaulayOrderIdeal k g := by
      intro e
      simp only [S, mem_filter, mem_map, Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨⟨u, hu, rfl⟩, hnot⟩
        exact ⟨(hcast_deg u).trans (MvPolynomial.mem_monomialExpFinset.mp hu), hnot⟩
      · rintro ⟨hdeg, hnot⟩
        refine ⟨⟨castE.symm e, MvPolynomial.mem_monomialExpFinset.mpr ?_, castE.apply_symm_apply e⟩,
          hnot⟩
        rw [← hcast_deg (castE.symm e), castE.apply_symm_apply, hdeg]
    have hSne : (S.image toLex).Nonempty :=
      ⟨toLex e₀, mem_image.mpr ⟨e₀, (hS_mem e₀).mpr ⟨he₀_deg, he₀_not⟩, rfl⟩⟩
    obtain ⟨e_star, he_star_S, he_star_eq⟩ := mem_image.mp (Finset.min'_mem (S.image toLex) hSne)
    obtain ⟨hdeg_s, hnot_s⟩ := (hS_mem e_star).mp he_star_S
    refine ⟨e_star, hdeg_s, hnot_s, fun e' he'_deg he'_not ↦ ?_⟩
    rw [he_star_eq]
    exact Finset.min'_le (S.image toLex) (toLex e')
      (mem_image.mpr ⟨e', (hS_mem e').mpr ⟨he'_deg, he'_not⟩, rfl⟩)
  classical
  let E_star : Fin n → ℕ := fun i ↦
    if h : ∃ r : ℕ, active r ∧ i.val = m + 2 * r - 1 then
      let r := Classical.choose h
      let hr := (Classical.choose_spec h).1
      let e_star := Classical.choose (hex_min r hr)
      binExp (blFacet (2 * k) m e_star) i
    else 0
  let lam : Fin n → ℝ := fun i ↦
    if ∃ r : ℕ, active r ∧ i.val = m + 2 * r - 1 then
      M ^ (-(2 * (E_star i : ℤ)) + 1)
    else
      M ^ (-(2 * ((D + 1) * 2 ^ n : ℤ)) - 1)
  have hlam_pos : ∀ i : Fin n, 0 < lam i := fun i ↦ by
    dsimp only [lam]; split_ifs <;> exact zpow_pos hM_pos _
  have hbinExp_lt_bound : ∀ (F : Finset (Fin n)), F.card = D → ∀ i : Fin n,
      binExp F i ≤ D * 2 ^ n := fun F hF i ↦ by
    calc binExp F i
        = ∑ j ∈ F, 2 ^ (n - min i.val j.val) := rfl
      _ ≤ ∑ _j ∈ F, 2 ^ n :=
          Finset.sum_le_sum fun j _ ↦ Nat.pow_le_pow_right (by omega) (Nat.sub_le _ _)
      _ = D * 2 ^ n := by simp [hF]
  let Λ : ℝ := ∑ i : Fin n, lam i
  have hΛ_pos : 0 < Λ := Finset.sum_pos (fun i _ ↦ hlam_pos i) ⟨⟨0, by omega⟩, mem_univ _⟩
  let μ : Fin n → ℝ := fun i ↦ lam i / Λ
  have hμ_sum : ∑ i : Fin n, μ i = 1 := by
    simp only [μ, ← Finset.sum_div]
    exact div_self hΛ_pos.ne'
  let z : Fin D → ℝ := fun j ↦
    (∑ i : Fin n, μ i * (t i) ^ (j.val + 1)) + if j.val + 1 = D then Λ⁻¹ else 0
  refine ⟨t, z, ht, fun F hFcard hFgale ↦ ?_⟩
  let P := facetPoly t F
  let val := (∑ j : Fin D, P.coeff (j.val + 1) * z j) + P.coeff 0
  have hP_deg : P.natDegree = D := by rw [natDegree_facetPoly, hFcard]
  have hP_lead : P.coeff D = 1 := by
    have := (monic_facetPoly t F).coeff_natDegree; rwa [hP_deg] at this
  have hval_eq : val = Λ⁻¹ * (1 + ∑ i ∈ Fᶜ, lam i * P.eval (t i)) := by
    have hcoeff_sum : ∀ x : ℝ,
        (∑ j : Fin D, P.coeff (j.val + 1) * x ^ (j.val + 1)) + P.coeff 0 = P.eval x := by
      intro x
      have hev := Polynomial.eval_eq_sum_range' (p := P) (n := D + 1) (by omega) x
      rw [hev, Finset.sum_range_succ', pow_zero, mul_one]
      congr 1
      rw [Fin.sum_univ_eq_sum_range (fun r ↦ P.coeff (r + 1) * x ^ (r + 1))]
    have hlast_term :
        ∑ j : Fin D, P.coeff (j.val + 1) * (if j.val + 1 = D then Λ⁻¹ else 0) = Λ⁻¹ := by
      rw [Finset.sum_eq_single (Fin.last (2 * k))]
      · have hD : (Fin.last (2 * k)).val + 1 = D := by simp [D]
        rw [hD, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), hP_lead, one_mul]
      · intro j _ hne
        have hne' : j.val + 1 ≠ D := by
          intro heq; apply hne; ext; simp only [Fin.val_last]; omega
        simp [hne']
      · intro h; exact absurd (mem_univ _) h
    have hz_expand :
        (∑ j : Fin D, P.coeff (j.val + 1) * z j) =
          (∑ i : Fin n, μ i * ∑ j : Fin D, P.coeff (j.val + 1) * (t i) ^ (j.val + 1)) + Λ⁻¹ := by
      simp only [z, mul_add, Finset.sum_add_distrib, hlast_term]
      congr 1
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    have hsum_eval :
        (∑ i : Fin n, μ i * P.eval (t i)) = Λ⁻¹ * ∑ i ∈ Fᶜ, lam i * P.eval (t i) := by
      have hpart : (∑ i : Fin n, lam i * P.eval (t i)) = ∑ i ∈ Fᶜ, lam i * P.eval (t i) := by
        rw [← Finset.sum_subset (subset_univ Fᶜ)]
        intro i _ hi
        have hiF : i ∈ F := by simpa using hi
        rw [eval_facetPoly_eq_zero_of_mem t hiF, mul_zero]
      rw [← hpart, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by dsimp only [μ]; ring
    dsimp only [val]
    rw [hz_expand]
    have hc0 : P.coeff 0 = ∑ i : Fin n, μ i * P.coeff 0 := by
      rw [← Finset.sum_mul, hμ_sum, one_mul]
    calc (∑ i : Fin n, μ i * ∑ j : Fin D, P.coeff (j.val + 1) * (t i) ^ (j.val + 1)) + Λ⁻¹ +
          P.coeff 0
        = (∑ i : Fin n, μ i * ((∑ j : Fin D, P.coeff (j.val + 1) * (t i) ^ (j.val + 1)) +
            P.coeff 0)) + Λ⁻¹ := by
          conv_lhs => rw [hc0]
          rw [add_right_comm, ← Finset.sum_add_distrib]
          congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ = (∑ i : Fin n, μ i * P.eval (t i)) + Λ⁻¹ := by simp_rw [hcoeff_sum]
      _ = Λ⁻¹ * (1 + ∑ i ∈ Fᶜ, lam i * P.eval (t i)) := by rw [hsum_eval]; ring
  refine ⟨?_, ?_, ?_⟩
  · -- Case 1: F ∈ B_even
    intro hFB
    obtain ⟨e, he_mem, rfl⟩ := mem_image.mp hFB
    have hU : IsUpperGaleEven (blFacet (2 * k) m e) := isUpperGaleEven_blFacet_even k m e
    change 0 < val
    rw [hval_eq]
    refine mul_pos (inv_pos.mpr hΛ_pos) ?_
    have hterm_bound : ∀ i ∈ (blFacet (2 * k) m e)ᶜ, lam i * |P.eval (t i)| ≤ M⁻¹ := by
      intro i hi
      have hi_not : i ∉ blFacet (2 * k) m e := mem_compl.mp hi
      have hub := (abs_eval_facetPoly_bounds hM4 hFcard hi_not).2
      dsimp only [lam]
      split_ifs with hact
      · let r := Classical.choose hact
        have hr_spec := Classical.choose_spec hact
        have hr_act : active r := hr_spec.1
        have hi_eq : i.val = m + 2 * r - 1 := hr_spec.2
        have hE_eq : E_star i =
            binExp (blFacet (2 * k) m (Classical.choose (hex_min r hr_act))) i := by
          dsimp only [E_star]; split_ifs; rfl
        let e_star := Classical.choose (hex_min r hr_act)
        have he_star_spec := Classical.choose_spec (hex_min r hr_act)
        have hi_fin : i = ⟨m + 2 * r - 1, by omega⟩ := Fin.ext hi_eq
        have hbin_lt : binExp (blFacet (2 * k) m e) i < E_star i := by
          rw [hE_eq, hi_fin]
          have hnot_in' : (⟨m + 2 * r - 1, by omega⟩ : Fin n) ∉ blFacet (2 * k) m e :=
            hi_fin ▸ hi_not
          have hdeg_ge : r ≤ e.degree := by
            by_contra hlt
            exact hnot_in' (facet_even_mem_of_deg_lt hr_act.1 hr_act.2.1 (not_le.mp hlt))
          let q_top : Fin r → ℕ := fun j ↦ blRank e j.val
          let e_top : Fin m →₀ ℕ := blRankToExp (m := m) q_top
          have hq_mono : Monotone q_top := fun _ _ h ↦ monotone_blRank e (Fin.le_def.mp h)
          have hq_le : ∀ j : Fin r, q_top j ≤ m := fun j ↦ blRank_le e j.val
          have he_top_deg : e_top.degree = r := by
            rw [degree_blRankToExp]
            have hall : (Finset.univ.filter fun j : Fin r ↦ q_top j < m) = Finset.univ := by
              ext j; simp only [mem_filter, mem_univ, true_and, iff_true, q_top]
              exact (blRank_lt_m_iff e j.val).mpr (lt_of_lt_of_le j.isLt hdeg_ge)
            rw [hall, card_fin]
          have he_top_le : e_top ≤ e := fun a ↦ by
            have he_deg := degree_le_of_mem_macaulayOrderIdeal hg he_mem
            conv_rhs => rw [← blRankToExp_blRank (k := k) he_deg]
            rw [blRankToExp_apply, blRankToExp_apply]
            let emb : Fin r ↪ Fin k := ⟨fun j ↦ ⟨j.val, lt_of_lt_of_le j.isLt hr_act.2.1⟩,
              fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
            have hsub : (Finset.univ.filter fun j : Fin r ↦ q_top j = a.val).map emb ⊆
                Finset.univ.filter fun j : Fin k ↦ blRank e j.val = a.val := by
              intro x hx
              obtain ⟨j, hj, rfl⟩ := mem_map.mp hx
              exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2⟩
            exact (Finset.card_map emb).symm ▸ Finset.card_le_card hsub
          have he_top_mem : e_top ∈ macaulayOrderIdeal k g :=
            macaulayOrderIdeal_of_le hg he_top_le he_mem
          have hlex_lt : toLex e_top < toLex e_star := by
            by_contra hge
            exact he_star_spec.2.1
              (macaulayOrderIdeal_lex_downward hg (he_star_spec.1.trans he_top_deg.symm)
                he_top_mem (not_lt.mp hge))
          obtain ⟨s₀, hs₀, heq, hgt⟩ := first_rank_diff_of_toLex_lt he_star_spec.1 hlex_lt
          have hrank_top : ∀ s < r, blRank e_top s = blRank e s := fun s hs ↦
            blRank_blRankToExp hq_mono hq_le ⟨s, hs⟩
          exact binExp_lt_of_first_rank_gt hr_act.1 hr_act.2.1 hdeg_ge he_star_spec.1 hs₀
            (fun s hs ↦ (hrank_top s (hs.trans hs₀)).symm.trans (heq s hs))
            (hrank_top s₀ hs₀ ▸ hgt)
        have hexp_le : (-(2 * (E_star i : ℤ)) + 1) +
            (2 * (binExp (blFacet (2 * k) m e) i : ℤ)) ≤ -1 := by
          omega
        calc M ^ (-(2 * (E_star i : ℤ)) + 1) * |P.eval (t i)|
            ≤ M ^ (-(2 * (E_star i : ℤ)) + 1) * M ^ (2 * binExp (blFacet (2 * k) m e) i) :=
              mul_le_mul_of_nonneg_left hub (zpow_nonneg hM_pos.le _)
          _ = M ^ ((-(2 * (E_star i : ℤ)) + 1) +
                (2 * (binExp (blFacet (2 * k) m e) i : ℤ))) := by
              rw [← zpow_natCast M (2 * binExp _ i), ← zpow_add₀ hM_pos.ne']; push_cast; rfl
          _ ≤ M ^ (-1 : ℤ) := zpow_le_zpow_right₀ hM_ge_one hexp_le
          _ = M⁻¹ := zpow_neg_one M
      · have hbin_le := hbinExp_lt_bound (blFacet (2 * k) m e) hFcard i
        have hexp_le :
            (-(2 * ((D + 1) * 2 ^ n : ℤ)) - 1) +
              (2 * (binExp (blFacet (2 * k) m e) i : ℤ)) ≤ -1 := by
          have : (binExp (blFacet (2 * k) m e) i : ℤ) ≤ (D : ℤ) * (2 ^ n : ℤ) := by
            exact_mod_cast hbin_le
          have h2n : (0 : ℤ) ≤ 2 ^ n := by positivity
          linarith
        calc M ^ (-(2 * ((D + 1) * 2 ^ n : ℤ)) - 1) * |P.eval (t i)|
            ≤ M ^ (-(2 * ((D + 1) * 2 ^ n : ℤ)) - 1) *
                M ^ (2 * binExp (blFacet (2 * k) m e) i) :=
              mul_le_mul_of_nonneg_left hub (zpow_nonneg hM_pos.le _)
          _ = M ^ ((-(2 * ((D + 1) * 2 ^ n : ℤ)) - 1) +
                (2 * (binExp (blFacet (2 * k) m e) i : ℤ))) := by
              rw [← zpow_natCast M (2 * binExp _ i), ← zpow_add₀ hM_pos.ne']; push_cast; rfl
          _ ≤ M ^ (-1 : ℤ) := zpow_le_zpow_right₀ hM_ge_one hexp_le
          _ = M⁻¹ := zpow_neg_one M
    have hsum_neg : -(∑ i ∈ (blFacet (2 * k) m e)ᶜ, lam i * P.eval (t i)) ≤
        (n : ℝ) * M⁻¹ := by
      calc -(∑ i ∈ (blFacet (2 * k) m e)ᶜ, lam i * P.eval (t i))
          = ∑ i ∈ (blFacet (2 * k) m e)ᶜ, lam i * |P.eval (t i)| := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            have hneg := eval_facetPoly_neg_of_isUpperGaleEven ht hU (mem_compl.mp hi)
            rw [abs_of_neg hneg]; ring
        _ ≤ ∑ _i ∈ (blFacet (2 * k) m e)ᶜ, M⁻¹ := Finset.sum_le_sum hterm_bound
        _ = (((blFacet (2 * k) m e)ᶜ).card : ℝ) * M⁻¹ := by simp
        _ ≤ (n : ℝ) * M⁻¹ := by
            refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr hM_pos.le)
            exact_mod_cast (Finset.card_le_univ _).trans (by rw [Fintype.card_fin])
    have hnM : (n : ℝ) * M⁻¹ < 1 := by
      rw [mul_inv_lt_iff₀ hM_pos, one_mul]
      have h2D : (1 : ℝ) ≤ (2 : ℝ) ^ D := one_le_pow₀ (by norm_num)
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      dsimp only [M]; nlinarith
    linarith
  · -- Case 2a: Upper Gale-even F ∉ B_even
    intro hU hnotFB
    change val < 0
    rw [hval_eq]
    obtain ⟨e, he_deg, rfl⟩ := (isUpperGaleEven_iff_exists_blFacet hFcard).mp hU
    have he_not : e ∉ macaulayOrderIdeal k g := fun h ↦ hnotFB (mem_image.mpr ⟨e, h, rfl⟩)
    have hr1 : 1 ≤ e.degree := by
      by_contra h0
      have he0 : e = 0 := by
        ext a
        have hsum : ∑ b : Fin m, e b = 0 := by
          have hsub : e.degree = ∑ b : Fin m, e b := by
            rw [Finsupp.degree_apply]
            exact Finset.sum_subset (subset_univ _) fun _ _ ha ↦ by simpa using ha
          omega
        exact Finset.sum_eq_zero_iff.mp hsum a (mem_univ a)
      exact he_not (he0 ▸ zero_mem_macaulayOrderIdeal hg)
    set r := e.degree
    have hr_act : active r := ⟨hr1, he_deg, e, rfl, he_not⟩
    let i_r : Fin n := ⟨m + 2 * r - 1, by omega⟩
    have hi_not : i_r ∉ blFacet (2 * k) m e := facet_even_notMem_of_deg_eq hr1 he_deg rfl
    have hact_ex : ∃ r' : ℕ, active r' ∧ i_r.val = m + 2 * r' - 1 := ⟨r, hr_act, rfl⟩
    have hr_uniq : Classical.choose hact_ex = r := by
      have hspec := Classical.choose_spec hact_ex
      have h1 : 1 ≤ Classical.choose hact_ex := hspec.1.1
      have h2 : i_r.val = m + 2 * Classical.choose hact_ex - 1 := hspec.2
      dsimp only [i_r] at h2; omega
    have hE_le : E_star i_r ≤ binExp (blFacet (2 * k) m e) i_r := by
      dsimp only [E_star]
      split_ifs
      set r' := Classical.choose hact_ex
      have hr'_eq : r' = r := hr_uniq
      let e_star := Classical.choose (hex_min r' (Classical.choose_spec hact_ex).1)
      have he_star_spec := Classical.choose_spec (hex_min r' (Classical.choose_spec hact_ex).1)
      have hlex := he_star_spec.2.2 e hr'_eq.symm he_not
      have hi_eq' : i_r = ⟨m + 2 * r' - 1, by omega⟩ := Fin.ext (by dsimp [i_r]; omega)
      have hle := binExp_le_of_notMem_ideal_and_min_outside (hr'_eq ▸ hr1) (hr'_eq ▸ he_deg)
        he_star_spec.1 hr'_eq.symm hlex
      rwa [← hi_eq'] at hle
    have hterm_ge : ((2 : ℝ) ^ D)⁻¹ * M ≤ lam i_r * |P.eval (t i_r)| := by
      have hlb := (abs_eval_facetPoly_bounds hM4 hFcard hi_not).1
      have hlam_ir : lam i_r = M ^ (-(2 * (E_star i_r : ℤ)) + 1) := by
        dsimp only [lam]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hact_ex h]
      rw [hlam_ir]
      have hexp_ge : (1 : ℤ) ≤ (-(2 * (E_star i_r : ℤ)) + 1) +
          (2 * (binExp (blFacet (2 * k) m e) i_r : ℤ)) := by omega
      calc ((2 : ℝ) ^ D)⁻¹ * M
          = ((2 : ℝ) ^ D)⁻¹ * M ^ (1 : ℤ) := by rw [zpow_one]
        _ ≤ ((2 : ℝ) ^ D)⁻¹ * M ^ ((-(2 * (E_star i_r : ℤ)) + 1) +
              (2 * (binExp (blFacet (2 * k) m e) i_r : ℤ))) :=
            mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ hM_ge_one hexp_ge) (by positivity)
        _ = M ^ (-(2 * (E_star i_r : ℤ)) + 1) *
              (((2 : ℝ) ^ D)⁻¹ * M ^ (2 * binExp (blFacet (2 * k) m e) i_r)) := by
            rw [zpow_add₀ hM_pos.ne', show (2 * (binExp _ i_r : ℤ)) =
              ((2 * binExp _ i_r : ℕ) : ℤ) by push_cast; rfl, zpow_natCast]; ring
        _ ≤ M ^ (-(2 * (E_star i_r : ℤ)) + 1) * |P.eval (t i_r)| :=
            mul_le_mul_of_nonneg_left hlb (zpow_nonneg hM_pos.le _)
    have hsum_ge : ((2 : ℝ) ^ D)⁻¹ * M ≤
        -(∑ i ∈ (blFacet (2 * k) m e)ᶜ, lam i * P.eval (t i)) := by
      rw [← Finset.sum_neg_distrib]
      have hsingle := Finset.single_le_sum
        (f := fun i ↦ -(lam i * P.eval (t i)))
        (fun i hi ↦ by
          have hneg := eval_facetPoly_neg_of_isUpperGaleEven ht hU (mem_compl.mp hi)
          have hlp := hlam_pos i; nlinarith)
        (mem_compl.mpr hi_not)
      have hneg_ir := eval_facetPoly_neg_of_isUpperGaleEven ht hU hi_not
      have heq_abs : -(lam i_r * P.eval (t i_r)) = lam i_r * |P.eval (t i_r)| := by
        rw [abs_of_neg hneg_ir]; ring
      linarith
    have hgt1 : 1 < ((2 : ℝ) ^ D)⁻¹ * M := by
      rw [lt_inv_mul_iff₀ (by positivity), mul_one]
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
      have h2D_pos : (0 : ℝ) < (2 : ℝ) ^ D := by positivity
      dsimp only [M]; nlinarith
    exact mul_neg_of_pos_of_neg (inv_pos.mpr hΛ_pos) (by linarith)
  · -- Case 2b: Lower Gale-even F
    intro hnotU
    change 0 < val
    rw [hval_eq]
    refine mul_pos (inv_pos.mpr hΛ_pos) ?_
    have hsum_nonneg : 0 ≤ ∑ i ∈ Fᶜ, lam i * P.eval (t i) :=
      Finset.sum_nonneg fun i hi ↦
        mul_nonneg (hlam_pos i).le
          (eval_facetPoly_pos_of_not_isUpperGaleEven ht hFgale hnotU (mem_compl.mp hi)).le
    linarith

end BinarySeparation

end PaperLib.SimplePolytope
