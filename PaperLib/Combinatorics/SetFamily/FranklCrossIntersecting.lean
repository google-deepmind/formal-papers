module

public import PaperLib.Combinatorics.SetFamily.UpwardShift
public import Mathlib.Data.Set.Card

import PaperLib.Combinatorics.SetFamily.NontrivialIntersection
import Mathlib.Combinatorics.SetFamily.LYM

/-!
# Frankl's Cross-Intersecting Sum Bounds and Shifted Trace Infrastructure

This module develops simultaneous pair left-compression with shift-invariant predicates, prefix and
initial-segment clique invariance under coordinate shifting and last-element trace projections, the
initial-segment clique property of left-compressed non-star uniform families, Frankl's 1987
unequal-uniformity cross-intersecting sum theorem, and Frankl's 2016 `t`-intersecting
cross-intersecting sum theorem:

1. **Simultaneous pair left-compression and prefix-clique invariance**:
   `Finset.exists_pair_isLeftCompressed_of_invariant` compresses any pair `(ℱ, 𝒢)` on `Fin n` to a
   left-compressed pair preserving cardinalities and any simultaneous shift-invariant relation `P`,
   accompanied by `Finset.le_card_inter_finInitialSegment_of_mem_coordShift`,
   `Finset.powersetCard_finInitialSegment_subset_coordShift`,
   `Finset.isLeftCompressed_powersetCard_finInitialSegment`,
   `Finset.isLeftCompressed_filter_zero_mem_powersetCard`, and
   `Finset.finInitialSegment_mem_of_isLeftCompressed_sized`.
2. **Trace projections of left-compressed uniform families**: preservation of
   `Set.CrossIntersecting`, `Set.IsTIntersecting`, monotonicity, prefix-intersection lower bounds,
   and initial-segment cliques under `Finset.finTraceNotMemLast` and `Finset.finTraceMemLast`.
3. **Shifted non-star clique structure**: every left-compressed non-star `ℓ`-uniform family on
   `Fin n` (`1 ≤ ℓ`, `ℓ + 1 ≤ n`) contains `{x : Fin n | 1 ≤ x.val ∧ x.val < ℓ + 1}` and all
   `ℓ`-subsets of `finInitialSegment n (ℓ + 1)`; conversely, every `1`-uniform intersecting family
   on a nonempty type is a star family.
4. **Frankl's 1987 unequal-uniformity cross-intersecting sum bound**: for `ℓ ≤ k` and `k + ℓ ≤ n`,
   cross-intersecting `k`-uniform `ℱ` and `ℓ`-uniform `𝒢` satisfy `#ℱ + #𝒢 ≤ n.choose k`.
5. **Frankl's 2016 `t`-intersecting cross-intersecting sum bound**: for `1 ≤ k` and
   `2 * k + t ≤ n`, if `ℱ` is `(k + t)`-uniform and `t`-intersecting, `𝒢` is `k`-uniform, and `ℱ`
   and `𝒢` are cross-intersecting, then `#ℱ + #𝒢 ≤ n.choose k`.

## Main declarations

- `Finset.exists_pair_isLeftCompressed_of_invariant`,
  `Finset.le_card_inter_finInitialSegment_of_mem_coordShift`,
  `Finset.powersetCard_finInitialSegment_subset_coordShift`,
  `Finset.isLeftCompressed_powersetCard_finInitialSegment`,
  `Finset.isLeftCompressed_filter_zero_mem_powersetCard`,
  `Finset.finInitialSegment_mem_of_isLeftCompressed_sized`: simultaneous pair left-compression and
  prefix/clique shift invariance.
- `Finset.crossIntersecting_finTraceNotMemLast`, `Finset.isTIntersecting_finTraceNotMemLast`,
  `Finset.crossIntersecting_finTraceMemLast_of_isLeftCompressed`,
  `Finset.isTIntersecting_finTraceMemLast_of_isLeftCompressed`,
  `Finset.isTIntersecting_finTraceMemLast_of_sized_add`,
  `Finset.map_castSuccEmb_finInitialSegment`, `Finset.finTraceNotMemLast_mono`,
  `Finset.finTraceMemLast_mono`, `Finset.card_add_card_le_of_finTrace_le`,
  `Finset.le_card_inter_finInitialSegment_of_mem_finTraceNotMemLast`,
  `Finset.le_card_inter_finInitialSegment_of_mem_finTraceMemLast`,
  `Finset.powersetCard_finInitialSegment_subset_finTraceNotMemLast`: trace preservation lemmas for
  left-compressed uniform families.
- `Finset.powersetCard_finInitialSegment_succ_subset_of_isLeftCompressed_not_isStarFamily`,
  `Finset.isStarFamily_of_sized_one_intersecting`: shifted non-star initial-segment clique lemma and
  singleton intersecting stardom.
- `Finset.card_add_card_le_choose_of_sized_crossIntersecting_fin`,
  `Finset.card_add_card_le_choose_of_sized_crossIntersecting`,
  `Finset.card_add_card_le_choose_of_sized_of_crossIntersecting_coe`: Frankl's 1987
  unequal-uniformity cross-intersecting sum theorem.
- `Finset.card_biUnion_and_subset_of_sized_one_crossIntersecting`,
  `Finset.card_add_card_le_choose_of_sized_isTIntersecting_crossIntersecting_fin`,
  `Finset.card_add_card_le_choose_of_sized_isTIntersecting_crossIntersecting`,
  `Finset.card_add_card_le_choose_of_sized_isTIntersecting_of_crossIntersecting_coe`: `1`-uniform
  cross-intersection union containment and Frankl's 2016 `t`-intersecting cross-intersecting sum
  theorem.
- `Finset.exists_frankl_cross_sum_attainment`,
  `Finset.exists_frankl_cross_counterexample_fin_four`,
  `Finset.exists_shifted_nonstar_clique_and_star_fin_five`: extremal attainment, threshold
  sharpness counterexample, and non-star clique witnesses.

## References

* Yongjiang Wu, Lihua Feng, Yongtao Li, *Proof of Frankl's conjecture on cross-intersecting
  families*, arXiv:2411.09490 (2024) (source licensed under CC BY 4.0).
-/

public section

open scoped FinsetFamily

namespace Finset

/-! ### 1. Simultaneous pair left-compression and prefix-clique shift invariance -/

section PairShiftInvariance

/-- **Invariant-preserving simultaneous left-compression**: any pair `(ℱ, 𝒢)` of finite set
families on `Fin n` satisfying a simultaneous shift-invariant binary relation `P` can be
transformed into a pair `(ℱ', 𝒢')` of left-compressed families of the same cardinalities still
satisfying `P`. -/
theorem exists_pair_isLeftCompressed_of_invariant {n : ℕ}
    {P : Finset (Finset (Fin n)) → Finset (Finset (Fin n)) → Prop}
    {ℱ 𝒢 : Finset (Finset (Fin n))} (hP : P ℱ 𝒢)
    (hshift : ∀ ⦃𝒜 ℬ : Finset (Finset (Fin n))⦄,
      ∀ i j : Fin n, i < j → P 𝒜 ℬ → P (coordShift i j 𝒜) (coordShift i j ℬ)) :
    ∃ ℱ' 𝒢' : Finset (Finset (Fin n)),
      IsLeftCompressed ℱ' ∧ IsLeftCompressed 𝒢' ∧ #ℱ' = #ℱ ∧ #𝒢' = #𝒢 ∧ P ℱ' 𝒢' := by
  let w := familyCoordSum ℱ + familyCoordSum 𝒢
  have hw : familyCoordSum ℱ + familyCoordSum 𝒢 = w := rfl
  clear_value w
  induction w using Nat.strong_induction_on generalizing ℱ 𝒢 with
  | ind w ih =>
    by_cases hlc : IsLeftCompressed ℱ ∧ IsLeftCompressed 𝒢
    · exact ⟨ℱ, 𝒢, hlc.1, hlc.2, rfl, rfl, hP⟩
    · have hex : ∃ i j : Fin n, i < j ∧
          (coordShift i j ℱ ≠ ℱ ∨ coordShift i j 𝒢 ≠ 𝒢) := by
        by_cases hF : IsLeftCompressed ℱ
        · have hG : ¬ IsLeftCompressed 𝒢 := fun h ↦ hlc ⟨hF, h⟩
          rw [isLeftCompressed_iff] at hG; push Not at hG
          obtain ⟨i, j, hij, hne⟩ := hG; exact ⟨i, j, hij, Or.inr hne⟩
        · rw [isLeftCompressed_iff] at hF; push Not at hF
          obtain ⟨i, j, hij, hne⟩ := hF; exact ⟨i, j, hij, Or.inl hne⟩
      obtain ⟨i, j, hij, hne⟩ := hex
      have hlt : familyCoordSum (coordShift i j ℱ) + familyCoordSum (coordShift i j 𝒢) < w := by
        rw [← hw]
        have hleF := familyCoordSum_coordShift_le hij ℱ
        have hleG := familyCoordSum_coordShift_le hij 𝒢
        rcases hne with hneF | hneG
        · have := (familyCoordSum_coordShift_lt_iff hij).mpr hneF; omega
        · have := (familyCoordSum_coordShift_lt_iff hij).mpr hneG; omega
      obtain ⟨ℱ', 𝒢', hlcF, hlcG, hcardF, hcardG, hP'⟩ :=
        ih _ hlt (hshift i j hij hP) rfl
      exact ⟨ℱ', 𝒢', hlcF, hlcG, hcardF.trans (card_coordShift i j ℱ),
        hcardG.trans (card_coordShift i j 𝒢), hP'⟩

/-- Elementary left-shifting (`i < j` in `Fin n`) preserves lower bounds on intersection sizes with
any initial segment `finInitialSegment n m`. -/
theorem le_card_inter_finInitialSegment_of_mem_coordShift {n m r : ℕ} {i j : Fin n} (hij : i < j)
    {ℱ : Finset (Finset (Fin n))} (hℱ : ∀ A ∈ ℱ, r ≤ #(A ∩ finInitialSegment n m)) :
    ∀ A ∈ coordShift i j ℱ, r ≤ #(A ∩ finInitialSegment n m) := by
  intro A hA
  rcases mem_coordShift.mp hA with ⟨hAℱ, -⟩ | ⟨-, hiA, hjA, hBℱ⟩
  · exact hℱ A hAℱ
  · refine (hℱ _ hBℱ).trans ?_
    by_cases hjm : j ∈ finInitialSegment n m
    · have him : i ∈ finInitialSegment n m :=
        mem_finInitialSegment.mpr (lt_trans hij (mem_finInitialSegment.mp hjm))
      have hj_not : j ∉ A.erase i ∩ finInitialSegment n m :=
        fun h ↦ hjA (mem_of_mem_erase (mem_inter.mp h).1)
      have hi_not : i ∉ A.erase i ∩ finInitialSegment n m :=
        fun h ↦ notMem_erase i A (mem_inter.mp h).1
      have h1 : #(insert j (A.erase i) ∩ finInitialSegment n m) =
          #(A.erase i ∩ finInitialSegment n m) + 1 := by
        rw [insert_inter_of_mem hjm, card_insert_of_notMem hj_not]
      have h2 : #(A ∩ finInitialSegment n m) = #(A.erase i ∩ finInitialSegment n m) + 1 := by
        conv_lhs => rw [← insert_erase hiA]
        rw [insert_inter_of_mem him, card_insert_of_notMem hi_not]
      omega
    · rw [insert_inter_of_notMem hjm]
      exact card_le_card (inter_subset_inter_right (erase_subset i A))

/-- Elementary left-shifting (`i < j` in `Fin n`) preserves containment of the initial-segment
clique `(finInitialSegment n m).powersetCard r`. -/
theorem powersetCard_finInitialSegment_subset_coordShift {n m r : ℕ} {i j : Fin n} (hij : i < j)
    {ℱ : Finset (Finset (Fin n))} (hsub : (finInitialSegment n m).powersetCard r ⊆ ℱ) :
    (finInitialSegment n m).powersetCard r ⊆ coordShift i j ℱ := by
  intro A hA
  obtain ⟨hAI, hAr⟩ := mem_powersetCard.mp hA
  refine mem_coordShift.mpr (Or.inl ⟨hsub hA, fun hiA hjA ↦ hsub (mem_powersetCard.mpr ⟨?_, ?_⟩)⟩)
  · have him : i ∈ finInitialSegment n m :=
      mem_finInitialSegment.mpr (lt_trans hij (mem_finInitialSegment.mp (hAI hjA)))
    exact insert_subset him ((erase_subset j A).trans hAI)
  · rw [card_insert_of_notMem (mt mem_of_mem_erase hiA), card_erase_of_mem hjA,
      Nat.sub_add_cancel (card_pos.mpr ⟨j, hjA⟩), hAr]

/-- Every initial-segment clique `(finInitialSegment n m).powersetCard r` on `Fin n` is
left-compressed. -/
theorem isLeftCompressed_powersetCard_finInitialSegment (n m r : ℕ) :
    IsLeftCompressed ((finInitialSegment n m).powersetCard r) :=
  isLeftCompressed_iff.mpr fun i j hij ↦
    (eq_of_subset_of_card_le (powersetCard_finInitialSegment_subset_coordShift hij Subset.rfl)
      (card_coordShift i j _).le).symm

/-- Every uniform principal star at `0` on `Fin n` (`[NeZero n]`) is left-compressed. -/
theorem isLeftCompressed_filter_zero_mem_powersetCard {n : ℕ} [NeZero n] (r : ℕ) :
    IsLeftCompressed (((univ : Finset (Fin n)).powersetCard r).filter fun A ↦ (0 : Fin n) ∈ A) := by
  rw [isLeftCompressed_iff_forall_mem_insert_erase]
  intro i j hij A hA hjA hiA
  obtain ⟨hAp, h0A⟩ := mem_filter.mp hA
  refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩, ?_⟩
  · rw [card_insert_of_notMem (mt mem_of_mem_erase hiA), card_erase_of_mem hjA,
      Nat.sub_add_cancel (card_pos.mpr ⟨j, hjA⟩), (mem_powersetCard.mp hAp).2]
  · by_cases hj0 : j = 0
    · exact (Fin.not_lt_zero i (hj0 ▸ hij)).elim
    · exact mem_insert_of_mem (mem_erase.mpr ⟨Ne.symm hj0, h0A⟩)

private lemma strictMono_val_ge_index {n k : ℕ} {A : Finset (Fin n)} (hA : #A = k)
    (r : Fin k) : r.val ≤ (A.orderEmbOfFin hA r).val := by
  obtain ⟨idx, hlt⟩ := r
  induction idx with
  | zero => exact Nat.zero_le _
  | succ idx ih =>
    have hlt_prev : idx < k := Nat.lt_of_succ_lt hlt
    have hstep : (A.orderEmbOfFin hA ⟨idx, hlt_prev⟩).val <
        (A.orderEmbOfFin hA ⟨idx + 1, hlt⟩).val :=
      (A.orderEmbOfFin hA).strictMono (Nat.lt_succ_self idx)
    exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih hlt_prev) hstep)

/-- Every nonempty left-compressed `r`-uniform family on `Fin n` contains the initial segment
`finInitialSegment n r`. -/
theorem finInitialSegment_mem_of_isLeftCompressed_sized {n r : ℕ} {ℱ : Finset (Finset (Fin n))}
    (hlc : IsLeftCompressed ℱ) (hne : ℱ.Nonempty) (hsz : (ℱ : Set (Finset (Fin n))).Sized r) :
    finInitialSegment n r ∈ ℱ := by
  obtain ⟨A, hA⟩ := hne
  have hAr : #A = r := hsz hA
  have hrn : r ≤ n := by rw [← hAr]; simpa using A.card_le_univ
  have hIr : #(finInitialSegment n r) = r := card_finInitialSegment_of_le hrn
  let f : Fin r → Fin n := fun i ↦ ⟨i.val, lt_of_lt_of_le i.isLt hrn⟩
  have hf_mem : ∀ i : Fin r, f i ∈ finInitialSegment n r :=
    fun i ↦ mem_finInitialSegment.mpr i.isLt
  have hf_mono : StrictMono f := fun a b hab ↦ hab
  have hf_eq : (finInitialSegment n r).orderEmbOfFin hIr = f :=
    (orderEmbOfFin_unique hIr hf_mem hf_mono).symm
  have hle : IsCoordLe (finInitialSegment n r) A := by
    rw [isCoordLe_iff_orderEmbOfFin hIr hAr]
    intro i; rw [congrFun hf_eq i]
    exact Fin.le_def.mpr (strictMono_val_ge_index hAr i)
  exact isCoordShifted_iff_isLeftCompressed.mpr hlc hA hle

end PairShiftInvariance

/-! ### 2. Trace projections of left-compressed uniform families -/

section TracePreservation

/-- `finTraceNotMemLast` preserves `Set.CrossIntersecting`. -/
theorem crossIntersecting_finTraceNotMemLast {n : ℕ} {ℱ 𝒢 : Finset (Finset (Fin (n + 1)))}
    (hcross : Set.CrossIntersecting (ℱ : Set (Finset (Fin (n + 1))))
      (𝒢 : Set (Finset (Fin (n + 1))))) :
    Set.CrossIntersecting (finTraceNotMemLast ℱ : Set (Finset (Fin n)))
      (finTraceNotMemLast 𝒢 : Set (Finset (Fin n))) := fun A hA B hB hdisj ↦ by
  refine hcross (mem_finTraceNotMemLast.mp hA) (mem_finTraceNotMemLast.mp hB) ?_
  rwa [disjoint_map]

/-- `finTraceNotMemLast` preserves `Set.IsTIntersecting t`. -/
theorem isTIntersecting_finTraceNotMemLast {n t : ℕ} {ℱ : Finset (Finset (Fin (n + 1)))}
    (htint : (ℱ : Set (Finset (Fin (n + 1)))).IsTIntersecting t) :
    (finTraceNotMemLast ℱ : Set (Finset (Fin n))).IsTIntersecting t := fun A hA B hB ↦ by
  have hinter := htint (mem_finTraceNotMemLast.mp hA) (mem_finTraceNotMemLast.mp hB)
  rwa [← map_inter, card_map] at hinter

/-- For cross-intersecting families `ℱ` (`a`-uniform, left-compressed) and `𝒢` (`b`-uniform) on
`Fin (n + 1)` with `a + b ≤ n + 1`, the last-element traces `finTraceMemLast ℱ` and
`finTraceMemLast 𝒢` remain cross-intersecting. -/
theorem crossIntersecting_finTraceMemLast_of_isLeftCompressed {n a b : ℕ} (hab : a + b ≤ n + 1)
    {ℱ 𝒢 : Finset (Finset (Fin (n + 1)))} (hlc : IsLeftCompressed ℱ)
    (hℱ : (ℱ : Set (Finset (Fin (n + 1)))).Sized a)
    (h𝒢 : (𝒢 : Set (Finset (Fin (n + 1)))).Sized b)
    (hcross : Set.CrossIntersecting (ℱ : Set (Finset (Fin (n + 1))))
      (𝒢 : Set (Finset (Fin (n + 1))))) :
    Set.CrossIntersecting (finTraceMemLast ℱ : Set (Finset (Fin n)))
      (finTraceMemLast 𝒢 : Set (Finset (Fin n))) := by
  intro A hA B hB hdisj
  have hA' : insert (Fin.last n) (A.map Fin.castSuccEmb) ∈ ℱ := mem_finTraceMemLast.mp hA
  have hB' : insert (Fin.last n) (B.map Fin.castSuccEmb) ∈ 𝒢 := mem_finTraceMemLast.mp hB
  have ha1 : 1 ≤ a := by rw [← hℱ hA']; exact card_pos.mpr ⟨Fin.last n, mem_insert_self _ _⟩
  have hb1 : 1 ≤ b := by rw [← h𝒢 hB']; exact card_pos.mpr ⟨Fin.last n, mem_insert_self _ _⟩
  have hAcard : #A = a - 1 := sized_finTraceMemLast hℱ hA
  have hBcard : #B = b - 1 := sized_finTraceMemLast h𝒢 hB
  have hcompl_pos : 0 < #(A ∪ B)ᶜ := by
    rw [card_compl, Fintype.card_fin, card_union_of_disjoint hdisj, hAcard, hBcard]; omega
  obtain ⟨x, hx⟩ := card_pos.mp hcompl_pos
  have hxA : x ∉ A := fun h ↦ (mem_compl.mp hx) (mem_union_left B h)
  have hxB : x ∉ B := fun h ↦ (mem_compl.mp hx) (mem_union_right A h)
  have hx_not : x.castSucc ∉ insert (Fin.last n) (A.map Fin.castSuccEmb) := by
    rw [mem_insert]; rintro (heq | hmap)
    · exact (Fin.castSucc_lt_last x).ne heq
    · obtain ⟨y, hyA, hyx⟩ := mem_map.mp hmap
      exact hxA (Fin.castSucc_injective n hyx ▸ hyA)
  have hsh := hlc.insert_erase_mem (Fin.castSucc_lt_last x) hA' (mem_insert_self _ _) hx_not
  rw [erase_insert (by simp : Fin.last n ∉ A.map Fin.castSuccEmb)] at hsh
  refine hcross hsh hB' (disjoint_left.mpr fun z hz1 hz2 ↦ ?_)
  rcases mem_insert.mp hz1 with rfl | hzA
  · rcases mem_insert.mp hz2 with hlast | hzB
    · exact Fin.castSucc_ne_last x hlast
    · obtain ⟨y, hyB, hyx⟩ := mem_map.mp hzB
      exact hxB (Fin.castSucc_injective n hyx ▸ hyB)
  · rcases mem_insert.mp hz2 with rfl | hzB
    · exact (by simp : Fin.last n ∉ A.map Fin.castSuccEmb) hzA
    · obtain ⟨u, huA, rfl⟩ := mem_map.mp hzA
      obtain ⟨v, hvB, huv⟩ := mem_map.mp hzB
      exact disjoint_left.mp hdisj huA (Fin.castSucc_injective n huv.symm ▸ hvB)

/-- For an `r`-uniform left-compressed `ℓ`-intersecting family `ℱ` on `Fin (n + 1)` satisfying
`2 * r < n + 1 + ℓ`, the last-element trace `finTraceMemLast ℱ` remains `ℓ`-intersecting. -/
theorem isTIntersecting_finTraceMemLast_of_isLeftCompressed {n r ℓ : ℕ} (hr : 2 * r < n + 1 + ℓ)
    {ℱ : Finset (Finset (Fin (n + 1)))} (hlc : IsLeftCompressed ℱ)
    (hℱ : (ℱ : Set (Finset (Fin (n + 1)))).Sized r)
    (htint : (ℱ : Set (Finset (Fin (n + 1)))).IsTIntersecting ℓ) :
    (finTraceMemLast ℱ : Set (Finset (Fin n))).IsTIntersecting ℓ := by
  intro E₁ hE₁ E₂ hE₂
  have h1 : insert (Fin.last n) (E₁.map Fin.castSuccEmb) ∈ ℱ := mem_finTraceMemLast.mp hE₁
  have h2 : insert (Fin.last n) (E₂.map Fin.castSuccEmb) ∈ ℱ := mem_finTraceMemLast.mp hE₂
  have hr1 : 1 ≤ r := by rw [← hℱ h1]; exact card_pos.mpr ⟨Fin.last n, mem_insert_self _ _⟩
  have hE₁_card : #E₁ = r - 1 := sized_finTraceMemLast hℱ hE₁
  have hE₂_card : #E₂ = r - 1 := sized_finTraceMemLast hℱ hE₂
  have hinter_ge : ℓ - 1 ≤ #(E₁ ∩ E₂) := by
    have h := htint h1 h2
    rw [← insert_inter_distrib, ← map_inter,
      card_insert_of_notMem (by simp : Fin.last n ∉ (E₁ ∩ E₂).map Fin.castSuccEmb), card_map] at h
    omega
  by_contra! hlt
  have hcu := card_union_add_card_inter E₁ E₂
  rw [hE₁_card, hE₂_card] at hcu
  have hcompl_pos : 0 < #(E₁ ∪ E₂)ᶜ := by
    rw [card_compl, Fintype.card_fin]; omega
  obtain ⟨x, hx⟩ := card_pos.mp hcompl_pos
  have hx₁ : x ∉ E₁ := fun h ↦ (mem_compl.mp hx) (mem_union_left E₂ h)
  have hx₂ : x ∉ E₂ := fun h ↦ (mem_compl.mp hx) (mem_union_right E₁ h)
  have hx_not : x.castSucc ∉ insert (Fin.last n) (E₁.map Fin.castSuccEmb) := by
    rw [mem_insert]; rintro (heq | hmap)
    · exact (Fin.castSucc_lt_last x).ne heq
    · obtain ⟨y, hy, hyx⟩ := mem_map.mp hmap
      exact hx₁ (Fin.castSucc_injective n hyx ▸ hy)
  have hsh := hlc.insert_erase_mem (Fin.castSucc_lt_last x) h1 (mem_insert_self _ _) hx_not
  rw [erase_insert (by simp : Fin.last n ∉ E₁.map Fin.castSuccEmb)] at hsh
  have hinter2 := htint hsh h2
  have heq : insert x.castSucc (E₁.map Fin.castSuccEmb) ∩
      insert (Fin.last n) (E₂.map Fin.castSuccEmb) = (E₁ ∩ E₂).map Fin.castSuccEmb := by
    ext z; simp only [mem_inter, mem_insert, mem_map, Fin.castSuccEmb_apply]
    refine ⟨?_, fun ⟨a, ⟨ha₁, ha₂⟩, hza⟩ ↦ ⟨Or.inr ⟨a, ha₁, hza⟩, Or.inr ⟨a, ha₂, hza⟩⟩⟩
    rintro ⟨rfl | ⟨a, ha₁, rfl⟩, hlast | ⟨b, hb₂, hbz⟩⟩
    · exact (Fin.castSucc_ne_last x hlast).elim
    · exact (hx₂ (Fin.castSucc_injective n hbz ▸ hb₂)).elim
    · exact (Fin.castSucc_ne_last a hlast).elim
    · exact ⟨a, ⟨ha₁, Fin.castSucc_injective n hbz ▸ hb₂⟩, rfl⟩
  rw [heq, card_map] at hinter2
  omega

/-- Specialization of `isTIntersecting_finTraceMemLast_of_isLeftCompressed` to `(k + t)`-uniform
families when `t ≤ ℓ` and `2 * k + t < n + 1`. -/
theorem isTIntersecting_finTraceMemLast_of_sized_add {n k t ℓ : ℕ} (htℓ : t ≤ ℓ)
    (h2k : 2 * k + t < n + 1) {ℱ : Finset (Finset (Fin (n + 1)))} (hlc : IsLeftCompressed ℱ)
    (hℱ : (ℱ : Set (Finset (Fin (n + 1)))).Sized (k + t))
    (htint : (ℱ : Set (Finset (Fin (n + 1)))).IsTIntersecting ℓ) :
    (finTraceMemLast ℱ : Set (Finset (Fin n))).IsTIntersecting ℓ :=
  isTIntersecting_finTraceMemLast_of_isLeftCompressed (by omega) hlc hℱ htint

/-- Embedding `finInitialSegment n m` along `Fin.castSuccEmb` yields `finInitialSegment (n + 1) m`
whenever `m ≤ n`. -/
theorem map_castSuccEmb_finInitialSegment {n m : ℕ} (hm : m ≤ n) :
    (finInitialSegment n m).map Fin.castSuccEmb = finInitialSegment (n + 1) m := by
  ext z; simp only [mem_map, mem_finInitialSegment, Fin.castSuccEmb_apply]
  refine ⟨fun ⟨x, hx, hxz⟩ ↦ ?_, fun hz ↦ ?_⟩
  · rw [← hxz, Fin.val_castSucc]; exact hx
  · have hne : z ≠ Fin.last n := fun h ↦ by rw [h, Fin.val_last] at hz; omega
    exact ⟨z.castPred hne, by simpa [Fin.castSucc_castPred z hne] using hz,
      Fin.castSucc_castPred z hne⟩

/-- Monotonicity of `finTraceNotMemLast` with respect to family inclusion. -/
theorem finTraceNotMemLast_mono {n : ℕ} {ℱ 𝒢 : Finset (Finset (Fin (n + 1)))} (h : ℱ ⊆ 𝒢) :
    finTraceNotMemLast ℱ ⊆ finTraceNotMemLast 𝒢 :=
  fun _B hB ↦ mem_finTraceNotMemLast.mpr (h (mem_finTraceNotMemLast.mp hB))

/-- Monotonicity of `finTraceMemLast` with respect to family inclusion. -/
theorem finTraceMemLast_mono {n : ℕ} {ℱ 𝒢 : Finset (Finset (Fin (n + 1)))} (h : ℱ ⊆ 𝒢) :
    finTraceMemLast ℱ ⊆ finTraceMemLast 𝒢 :=
  fun _B hB ↦ mem_finTraceMemLast.mpr (h (mem_finTraceMemLast.mp hB))

/-- Combining sum upper bounds on `finTraceNotMemLast` and `finTraceMemLast` yields an upper bound
on `#ℱ + #𝒢`. -/
theorem card_add_card_le_of_finTrace_le {n a b : ℕ} {ℱ 𝒢 : Finset (Finset (Fin (n + 1)))}
    (h0 : #(finTraceNotMemLast ℱ) + #(finTraceNotMemLast 𝒢) ≤ a)
    (h1 : #(finTraceMemLast ℱ) + #(finTraceMemLast 𝒢) ≤ b) :
    #ℱ + #𝒢 ≤ a + b := by
  have hF := card_eq_card_finTraceNotMemLast_add_card_finTraceMemLast ℱ
  have hG := card_eq_card_finTraceNotMemLast_add_card_finTraceMemLast 𝒢
  omega

/-- Prefix-intersection preservation under `finTraceNotMemLast` when `m ≤ n`. -/
theorem le_card_inter_finInitialSegment_of_mem_finTraceNotMemLast {n m s : ℕ} (hm : m ≤ n)
    {ℱ : Finset (Finset (Fin (n + 1)))}
    (hℱ : ∀ A ∈ ℱ, s ≤ #(A ∩ finInitialSegment (n + 1) m)) :
    ∀ B ∈ finTraceNotMemLast ℱ, s ≤ #(B ∩ finInitialSegment n m) := by
  intro B hB
  have h := hℱ (B.map Fin.castSuccEmb) (mem_finTraceNotMemLast.mp hB)
  rwa [← map_castSuccEmb_finInitialSegment hm, ← map_inter, card_map] at h

/-- Prefix-intersection preservation under `finTraceMemLast` when `m ≤ n`. -/
theorem le_card_inter_finInitialSegment_of_mem_finTraceMemLast {n m s : ℕ} (hm : m ≤ n)
    {ℱ : Finset (Finset (Fin (n + 1)))}
    (hℱ : ∀ A ∈ ℱ, s ≤ #(A ∩ finInitialSegment (n + 1) m)) :
    ∀ B ∈ finTraceMemLast ℱ, s ≤ #(B ∩ finInitialSegment n m) := by
  intro B hB
  have h := hℱ (insert (Fin.last n) (B.map Fin.castSuccEmb)) (mem_finTraceMemLast.mp hB)
  have hlast_not : Fin.last n ∉ finInitialSegment (n + 1) m := by
    rw [mem_finInitialSegment, Fin.val_last]; omega
  rwa [insert_inter_of_notMem hlast_not, ← map_castSuccEmb_finInitialSegment hm, ← map_inter,
    card_map] at h

/-- Initial-segment clique preservation under `finTraceNotMemLast` when `m ≤ n`. -/
theorem powersetCard_finInitialSegment_subset_finTraceNotMemLast {n m r : ℕ} (hm : m ≤ n)
    {ℱ : Finset (Finset (Fin (n + 1)))}
    (hsub : (finInitialSegment (n + 1) m).powersetCard r ⊆ ℱ) :
    (finInitialSegment n m).powersetCard r ⊆ finTraceNotMemLast ℱ := by
  intro B hB
  obtain ⟨hBI, hBr⟩ := mem_powersetCard.mp hB
  rw [mem_finTraceNotMemLast]
  refine hsub (mem_powersetCard.mpr ⟨?_, by rw [card_map, hBr]⟩)
  rw [← map_castSuccEmb_finInitialSegment hm]
  exact map_subset_map.mpr hBI

end TracePreservation

/-! ### 3. Initial-segment cliques in shifted non-star uniform families -/

section NonStarClique

/-- **Shifted non-star clique lemma**: every left-compressed `ℓ`-uniform family `𝒢` on `Fin n`
(`1 ≤ ℓ`, `ℓ + 1 ≤ n`) that is not a star family contains `{x : Fin n | 1 ≤ x.val ∧ x.val < ℓ + 1}`
and contains the entire initial-segment clique `(finInitialSegment n (ℓ + 1)).powersetCard ℓ`. -/
theorem powersetCard_finInitialSegment_succ_subset_of_isLeftCompressed_not_isStarFamily {n ℓ : ℕ}
    (hℓ : 1 ≤ ℓ) (hℓn : ℓ + 1 ≤ n) {𝒢 : Finset (Finset (Fin n))} (hlc : IsLeftCompressed 𝒢)
    (hsz : (𝒢 : Set (Finset (Fin n))).Sized ℓ)
    (hnot : ¬ Set.IsStarFamily (𝒢 : Set (Finset (Fin n)))) :
    ({x : Fin n | 1 ≤ x.val ∧ x.val < ℓ + 1} : Finset (Fin n)) ∈ 𝒢 ∧
      (finInitialSegment n (ℓ + 1)).powersetCard ℓ ⊆ 𝒢 := by
  let zeroFin : Fin n := ⟨0, by omega⟩
  have hnot0 : ¬ ∀ G ∈ 𝒢, zeroFin ∈ G := fun hall ↦ hnot ⟨zeroFin, fun _G hG ↦ hall _ hG⟩
  push Not at hnot0
  obtain ⟨G₀, hG₀, h0G₀⟩ := hnot0
  have hG₀_card : #G₀ = ℓ := hsz hG₀
  let E : Finset (Fin n) := {x : Fin n | 1 ≤ x.val ∧ x.val < ℓ + 1}
  have hE_eq : E = (finInitialSegment n (ℓ + 1)).erase zeroFin := by
    ext x
    simp only [E, mem_filter, mem_univ, true_and, mem_erase, mem_finInitialSegment, zeroFin]
    constructor
    · rintro ⟨hx1, hx2⟩
      exact ⟨fun h ↦ by have hv := congrArg Fin.val h; dsimp at hv; omega, hx2⟩
    · rintro ⟨hne, hx2⟩
      have hv : x.val ≠ 0 := fun h ↦ hne (Fin.ext h)
      exact ⟨by omega, hx2⟩
  have h0_mem : zeroFin ∈ finInitialSegment n (ℓ + 1) :=
    mem_finInitialSegment.mpr (by change 0 < ℓ + 1; omega)
  have hE_card : #E = ℓ := by
    rw [hE_eq, card_erase_of_mem h0_mem, card_finInitialSegment_of_le hℓn, Nat.add_sub_cancel]
  let f : Fin ℓ → Fin n := fun r ↦ ⟨r.val + 1, by omega⟩
  have hf_mem : ∀ r : Fin ℓ, f r ∈ E := fun r ↦ by
    simp only [E, mem_filter, mem_univ, true_and, f]; omega
  have hf_mono : StrictMono f := fun a b hab ↦ by
    change a.val + 1 < b.val + 1; exact Nat.add_lt_add_right hab 1
  have hf_eq : E.orderEmbOfFin hE_card = f :=
    (orderEmbOfFin_unique hE_card hf_mem hf_mono).symm
  have hpos_val : ∀ r : Fin ℓ, r.val + 1 ≤ (G₀.orderEmbOfFin hG₀_card r).val := by
    intro ⟨idx, hlt⟩
    induction idx with
    | zero =>
      have hmem := orderEmbOfFin_mem G₀ hG₀_card ⟨0, hlt⟩
      have hne : (G₀.orderEmbOfFin hG₀_card ⟨0, hlt⟩).val ≠ 0 := fun hv ↦
        h0G₀ (by convert hmem; exact Fin.ext hv.symm)
      exact Nat.pos_of_ne_zero hne
    | succ idx ih =>
      have hlt_prev : idx < ℓ := Nat.lt_of_succ_lt hlt
      have hstep : (G₀.orderEmbOfFin hG₀_card ⟨idx, hlt_prev⟩).val <
          (G₀.orderEmbOfFin hG₀_card ⟨idx + 1, hlt⟩).val :=
        (G₀.orderEmbOfFin hG₀_card).strictMono (Nat.lt_succ_self idx)
      exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih hlt_prev) hstep)
  have hEG₀ : IsCoordLe E G₀ := by
    rw [isCoordLe_iff_orderEmbOfFin hE_card hG₀_card]
    intro r; rw [congrFun hf_eq r]
    exact Fin.le_def.mpr (hpos_val r)
  have hE_mem : E ∈ 𝒢 := isCoordShifted_iff_isLeftCompressed.mpr hlc hG₀ hEG₀
  refine ⟨hE_mem, fun H hH ↦ ?_⟩
  obtain ⟨hHI, hHℓ⟩ := mem_powersetCard.mp hH
  have hsd_card : #(finInitialSegment n (ℓ + 1) \ H) = 1 := by
    rw [card_sdiff_of_subset hHI, card_finInitialSegment_of_le hℓn, hHℓ, Nat.add_sub_cancel_left]
  obtain ⟨y, hy_eq⟩ := card_eq_one.mp hsd_card
  have hy_mem : y ∈ finInitialSegment n (ℓ + 1) \ H := hy_eq ▸ mem_singleton_self y
  have hyI : y ∈ finInitialSegment n (ℓ + 1) := (mem_sdiff.mp hy_mem).1
  have hH_eq : H = (finInitialSegment n (ℓ + 1)).erase y := by
    ext z; simp only [mem_erase]
    refine ⟨fun hz ↦ ⟨fun hzy ↦ (mem_sdiff.mp hy_mem).2 (hzy ▸ hz), hHI hz⟩,
      fun ⟨hzy, hzI⟩ ↦ by_contra fun hzH ↦
        hzy (mem_singleton.mp (hy_eq ▸ mem_sdiff.mpr ⟨hzI, hzH⟩))⟩
  by_cases hy0 : y = zeroFin
  · rw [hH_eq, hy0, ← hE_eq]; exact hE_mem
  · have h0lt : zeroFin < y := Fin.lt_def.mpr (Nat.pos_of_ne_zero fun hv ↦ hy0 (Fin.ext hv))
    have hyE : y ∈ E := by rw [hE_eq]; exact mem_erase.mpr ⟨hy0, hyI⟩
    have h0E : zeroFin ∉ E := by rw [hE_eq]; exact notMem_erase zeroFin _
    have hsh := hlc.insert_erase_mem h0lt hE_mem hyE h0E
    have hswap : insert zeroFin (E.erase y) = (finInitialSegment n (ℓ + 1)).erase y := by
      rw [hE_eq]; ext z; simp only [mem_insert, mem_erase]
      exact ⟨fun hz ↦ hz.elim (fun hz0 ↦ ⟨hz0 ▸ Ne.symm hy0, hz0 ▸ h0_mem⟩)
          fun ⟨hzy, _, hzI⟩ ↦ ⟨hzy, hzI⟩,
        fun ⟨hzy, hzI⟩ ↦ if hz0 : z = zeroFin then Or.inl hz0 else Or.inr ⟨hzy, hz0, hzI⟩⟩
    rwa [hH_eq, ← hswap]

/-- Every `1`-uniform intersecting family on a nonempty ground type `α` is a star family. -/
theorem isStarFamily_of_sized_one_intersecting {α : Type*} [DecidableEq α] [Nonempty α]
    {𝒢 : Finset (Finset α)} (hsz : (𝒢 : Set (Finset α)).Sized 1)
    (hint : (𝒢 : Set (Finset α)).Intersecting) :
    Set.IsStarFamily (𝒢 : Set (Finset α)) := by
  rcases eq_empty_or_nonempty 𝒢 with rfl | ⟨G₀, hG₀⟩
  · obtain ⟨x₀⟩ := ‹Nonempty α›
    exact ⟨x₀, fun _ h ↦ (notMem_empty _ h).elim⟩
  · obtain ⟨x₀, rfl⟩ := card_eq_one.mp (hsz hG₀)
    refine ⟨x₀, fun G hG ↦ ?_⟩
    obtain ⟨z, hzG, hzx⟩ := not_disjoint_iff.mp (hint hG hG₀)
    exact mem_singleton.mp hzx ▸ hzG

end NonStarClique

/-! ### 4. Frankl's 1987 unequal-uniformity cross-intersecting sum theorem -/

section UnequalUniformitySum

private lemma choose_le_choose_of_le_half {n ℓ k : ℕ} (hℓk : ℓ ≤ k) (hk : k ≤ n / 2) :
    n.choose ℓ ≤ n.choose k := by
  induction hℓk using Nat.decreasingInduction with
  | self => exact le_rfl
  | of_succ j hj ih => exact (Nat.choose_le_succ_of_lt_half_left (hj.trans_le hk)).trans ih

private lemma choose_le_choose_of_le_of_add_le {n ℓ k : ℕ} (hℓk : ℓ ≤ k) (hsum : k + ℓ ≤ n) :
    n.choose ℓ ≤ n.choose k := by
  by_cases hk : k ≤ n / 2
  · exact choose_le_choose_of_le_half hℓk hk
  · have hle := choose_le_choose_of_le_half (show ℓ ≤ n - k by omega) (show n - k ≤ n / 2 by omega)
    rwa [Nat.choose_symm (by omega : k ≤ n)] at hle

private lemma card_mul_choose_le_card_shadow_iterate_mul_choose {α : Type*} [DecidableEq α]
    [Fintype α] {r : ℕ} (hrn : r ≤ Fintype.card α) {𝒜 : Finset (Finset α)}
    (h𝒜 : (𝒜 : Set (Finset α)).Sized r) :
    ∀ d < r, #𝒜 * (Fintype.card α).choose (r - d) ≤ #(∂^[d] 𝒜) * (Fintype.card α).choose r
  | 0, _ => by simp
  | d + 1, hd => by
    set n := Fintype.card α
    have ih := card_mul_choose_le_card_shadow_iterate_mul_choose hrn h𝒜 d (Nat.lt_of_succ_lt hd)
    have hlym := local_lubell_yamamoto_meshalkin_inequality_mul (h𝒜.shadow_iterate (k := d))
    have hch : n.choose (r - d) * (r - d) = n.choose (r - (d + 1)) * (n - (r - d) + 1) := by
      have heq := Nat.choose_succ_right_eq n (r - (d + 1))
      rw [show r - (d + 1) + 1 = r - d by omega,
        show n - (r - (d + 1)) = n - (r - d) + 1 by omega] at heq
      exact heq
    have hstep1 : #(∂^[d] 𝒜) * n.choose (r - (d + 1)) * (r - d) ≤
        #(∂^[d + 1] 𝒜) * n.choose (r - d) * (r - d) := by
      rw [Function.iterate_succ_apply']
      calc #(∂^[d] 𝒜) * n.choose (r - (d + 1)) * (r - d)
          = (#(∂^[d] 𝒜) * (r - d)) * n.choose (r - (d + 1)) := by ring
        _ ≤ (#(∂ (∂^[d] 𝒜)) * (n - (r - d) + 1)) * n.choose (r - (d + 1)) :=
          Nat.mul_le_mul_right _ hlym
        _ = #(∂ (∂^[d] 𝒜)) * (n.choose (r - (d + 1)) * (n - (r - d) + 1)) := by ring
        _ = #(∂ (∂^[d] 𝒜)) * (n.choose (r - d) * (r - d)) := by rw [← hch]
        _ = #(∂ (∂^[d] 𝒜)) * n.choose (r - d) * (r - d) := by ring
    have hstep : #(∂^[d] 𝒜) * n.choose (r - (d + 1)) ≤ #(∂^[d + 1] 𝒜) * n.choose (r - d) :=
      Nat.le_of_mul_le_mul_right hstep1 (by omega)
    refine Nat.le_of_mul_le_mul_right ?_ (Nat.choose_pos (by omega : r - d ≤ n))
    calc #𝒜 * n.choose (r - (d + 1)) * n.choose (r - d)
        = (#𝒜 * n.choose (r - d)) * n.choose (r - (d + 1)) := by ring
      _ ≤ (#(∂^[d] 𝒜) * n.choose r) * n.choose (r - (d + 1)) := Nat.mul_le_mul_right _ ih
      _ = (#(∂^[d] 𝒜) * n.choose (r - (d + 1))) * n.choose r := by ring
      _ ≤ (#(∂^[d + 1] 𝒜) * n.choose (r - d)) * n.choose r := Nat.mul_le_mul_right _ hstep
      _ = #(∂^[d + 1] 𝒜) * n.choose r * n.choose (r - d) := by ring

/-- **Frankl's 1987 unequal-uniformity cross-intersecting sum theorem**: on a finite ground type
`α`, if `ℓ ≤ k`, `k + ℓ ≤ Fintype.card α`, `ℱ` is `k`-uniform, `𝒢` is `ℓ`-uniform, and `ℱ` and `𝒢`
are cross-intersecting, then `#ℱ + #𝒢 ≤ (Fintype.card α).choose k`. -/
theorem card_add_card_le_choose_of_sized_crossIntersecting {α : Type*} [DecidableEq α] [Fintype α]
    {k ℓ : ℕ} (hℓk : ℓ ≤ k) (hsum : k + ℓ ≤ Fintype.card α) {ℱ 𝒢 : Finset (Finset α)}
    (hℱ : (ℱ : Set (Finset α)).Sized k) (h𝒢 : (𝒢 : Set (Finset α)).Sized ℓ)
    (hcross : Set.CrossIntersecting (ℱ : Set (Finset α)) (𝒢 : Set (Finset α))) :
    #ℱ + #𝒢 ≤ (Fintype.card α).choose k := by
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ_pos
  · rcases eq_empty_or_nonempty 𝒢 with rfl | ⟨G, hG⟩
    · simp only [card_empty, add_zero]; exact hℱ.card_le
    · have hG_emp : G = ∅ := card_eq_zero.mp (h𝒢 hG)
      have hℱ_emp : ℱ = ∅ := eq_empty_iff_forall_notMem.mpr fun F hF ↦
        hcross hF hG (hG_emp ▸ disjoint_empty_right F)
      rw [hℱ_emp, card_empty, zero_add]
      exact h𝒢.card_le.trans (by rw [Nat.choose_zero_right]; exact Nat.choose_pos (by omega))
  · have htot := card_add_card_shadow_iterate_compls_le_choose
      (by omega : ℓ + k ≤ Fintype.card α) h𝒢 hℱ hcross.symm
    have h𝒢c_sz : (𝒢ᶜˢ : Set (Finset α)).Sized (Fintype.card α - ℓ) := h𝒢.compls
    have hlym := card_mul_choose_le_card_shadow_iterate_mul_choose
      (by omega : Fintype.card α - ℓ ≤ Fintype.card α) h𝒢c_sz
      (Fintype.card α - ℓ - k) (by omega)
    rw [show Fintype.card α - ℓ - (Fintype.card α - ℓ - k) = k by omega, card_compls,
      Nat.choose_symm (by omega : ℓ ≤ Fintype.card α)] at hlym
    have hch : (Fintype.card α).choose ℓ ≤ (Fintype.card α).choose k :=
      choose_le_choose_of_le_of_add_le hℓk hsum
    have h𝒢_le : #𝒢 ≤ #(∂^[Fintype.card α - ℓ - k] 𝒢ᶜˢ) :=
      Nat.le_of_mul_le_mul_right (hlym.trans (Nat.mul_le_mul_left _ hch))
        (Nat.choose_pos (by omega : k ≤ Fintype.card α))
    omega

/-- `[DecidableEq α]`-free version of `card_add_card_le_choose_of_sized_crossIntersecting` via
coerced `Set α` images. -/
theorem card_add_card_le_choose_of_sized_of_crossIntersecting_coe {α : Type*} [Fintype α]
    {k ℓ : ℕ} (hℓk : ℓ ≤ k) (hsum : k + ℓ ≤ Fintype.card α) {ℱ 𝒢 : Finset (Finset α)}
    (hℱ : (ℱ : Set (Finset α)).Sized k) (h𝒢 : (𝒢 : Set (Finset α)).Sized ℓ)
    (hcross : Set.CrossIntersecting (((↑) : Finset α → Set α) '' (ℱ : Set (Finset α)))
      (((↑) : Finset α → Set α) '' (𝒢 : Set (Finset α)))) :
    #ℱ + #𝒢 ≤ (Fintype.card α).choose k := by
  classical
  exact card_add_card_le_choose_of_sized_crossIntersecting hℓk hsum hℱ h𝒢
    (crossIntersecting_image_coe.mp hcross)

/-- Specialization of `card_add_card_le_choose_of_sized_crossIntersecting` to `Fin n`. -/
theorem card_add_card_le_choose_of_sized_crossIntersecting_fin {n k ℓ : ℕ} (hℓk : ℓ ≤ k)
    (hsum : k + ℓ ≤ n) {ℱ 𝒢 : Finset (Finset (Fin n))}
    (hℱ : (ℱ : Set (Finset (Fin n))).Sized k) (h𝒢 : (𝒢 : Set (Finset (Fin n))).Sized ℓ)
    (hcross : Set.CrossIntersecting (ℱ : Set (Finset (Fin n))) (𝒢 : Set (Finset (Fin n)))) :
    #ℱ + #𝒢 ≤ n.choose k := by
  simpa [Fintype.card_fin] using
    card_add_card_le_choose_of_sized_crossIntersecting hℓk (by simpa using hsum) hℱ h𝒢 hcross

end UnequalUniformitySum

/-! ### 5. Frankl's 2016 `t`-intersecting cross-intersecting sum theorem -/

section TIntersectingCrossSum

/-- For any `1`-uniform family `𝒢` cross-intersecting `ℱ`, the union `𝒢.biUnion id` has cardinality
`#𝒢` and is contained in every member of `ℱ`. -/
theorem card_biUnion_and_subset_of_sized_one_crossIntersecting {α : Type*} [DecidableEq α]
    {ℱ 𝒢 : Finset (Finset α)} (h𝒢 : (𝒢 : Set (Finset α)).Sized 1)
    (hcross : Set.CrossIntersecting (ℱ : Set (Finset α)) (𝒢 : Set (Finset α))) :
    #(𝒢.biUnion id) = #𝒢 ∧ ∀ F ∈ ℱ, 𝒢.biUnion id ⊆ F := by
  have himg : (𝒢.biUnion id).image (fun x ↦ ({x} : Finset α)) = 𝒢 := by
    ext G; simp only [mem_image, mem_biUnion, id_eq]
    refine ⟨fun ⟨x, ⟨H, hH, hxH⟩, hGx⟩ ↦ ?_, fun hG ↦ ?_⟩
    · obtain ⟨y, rfl⟩ := card_eq_one.mp (h𝒢 hH)
      exact hGx ▸ mem_singleton.mp hxH ▸ hH
    · obtain ⟨y, rfl⟩ := card_eq_one.mp (h𝒢 hG)
      exact ⟨y, ⟨{y}, hG, mem_singleton_self y⟩, rfl⟩
  refine ⟨by (conv_rhs => rw [← himg]); rw [card_image_of_injective _ singleton_injective],
    fun F hF x hxU ↦ ?_⟩
  obtain ⟨G, hG, hxG⟩ := mem_biUnion.mp hxU
  obtain ⟨y, rfl⟩ := card_eq_one.mp (h𝒢 hG)
  obtain ⟨z, hzF, hzy⟩ := not_disjoint_iff.mp (hcross hF hG)
  exact (mem_singleton.mp hxG).trans (mem_singleton.mp hzy).symm ▸ hzF

private lemma card_le_max_sub_or_add_two_of_pred_intersecting {α : Type*} [DecidableEq α]
    {s : ℕ} (hs : 1 ≤ s) {ℋ : Finset (Finset α)} (hne : ℋ.Nonempty)
    (hsz : (ℋ : Set (Finset α)).Sized s) (hint : (ℋ : Set (Finset α)).IsTIntersecting (s - 1))
    {M : Finset α} (hsubM : ∀ H ∈ ℋ, H ⊆ M) :
    #ℋ ≤ max (#M - (s - 1)) (s + 1) := by
  rcases exists_isTriviallyTIntersecting_or_subset_card_add_one hs hne hsz hint with
    htriv | ⟨W, hW, hsubW⟩
  · obtain ⟨Q, hQcard, hQsub⟩ := Set.isTriviallyTIntersecting_iff.mp htriv
    obtain ⟨H₀, hH₀⟩ := hne
    have hQM : Q ⊆ M := (hQsub hH₀).trans (hsubM H₀ hH₀)
    let f : Finset α → Finset α := fun H ↦ H \ Q
    have hinj : Set.InjOn f (ℋ : Set (Finset α)) := fun H₁ hH₁ H₂ hH₂ heq ↦ by
      dsimp only [f] at heq
      rw [← union_sdiff_of_subset (hQsub hH₁), ← union_sdiff_of_subset (hQsub hH₂), heq]
    have himg : ℋ.image f ⊆ (M \ Q).powersetCard 1 := fun X hX ↦ by
      obtain ⟨H, hH, rfl⟩ := mem_image.mp hX
      refine mem_powersetCard.mpr ⟨sdiff_subset_sdiff (hsubM H hH) Subset.rfl, ?_⟩
      rw [card_sdiff_of_subset (hQsub hH), hsz hH, hQcard]; omega
    have hle : #ℋ ≤ #M - (s - 1) := by
      calc #ℋ = #(ℋ.image f) := (card_image_of_injOn hinj).symm
        _ ≤ #((M \ Q).powersetCard 1) := card_le_card himg
        _ = #M - (s - 1) := by rw [card_powersetCard, Nat.choose_one_right,
            card_sdiff_of_subset hQM, hQcard]
    exact hle.trans (le_max_left _ _)
  · have himg : ℋ ⊆ W.powersetCard s := fun H hH ↦ mem_powersetCard.mpr ⟨hsubW H hH, hsz hH⟩
    have hle : #ℋ ≤ s + 1 := by
      calc #ℋ ≤ #(W.powersetCard s) := card_le_card himg
        _ = (s + 1).choose s := by rw [card_powersetCard, hW]
        _ = s + 1 := by rw [← Nat.choose_symm (Nat.le_succ s), show s + 1 - s = 1 by omega]; simp
    exact hle.trans (le_max_right _ _)

private lemma frankl_cross_sum_k_one {n t : ℕ} (hn : t + 2 ≤ n)
    {ℱ 𝒢 : Finset (Finset (Fin n))}
    (hℱ : (ℱ : Set (Finset (Fin n))).Sized (t + 1))
    (h𝒢 : (𝒢 : Set (Finset (Fin n))).Sized 1)
    (htint : (ℱ : Set (Finset (Fin n))).IsTIntersecting t)
    (hcross : Set.CrossIntersecting (ℱ : Set (Finset (Fin n))) (𝒢 : Set (Finset (Fin n)))) :
    #ℱ + #𝒢 ≤ n := by
  rcases eq_empty_or_nonempty ℱ with rfl | hℱne
  · simp only [card_empty, zero_add]
    exact h𝒢.card_le.trans_eq (by rw [Fintype.card_fin, Nat.choose_one_right])
  · obtain ⟨hU_card, hU_sub⟩ := card_biUnion_and_subset_of_sized_one_crossIntersecting h𝒢 hcross
    set U := 𝒢.biUnion id
    obtain ⟨F₀, hF₀⟩ := hℱne
    have hU_le : #U ≤ t + 1 := (card_le_card (hU_sub F₀ hF₀)).trans_eq (hℱ hF₀)
    rcases eq_or_lt_of_le hU_le with hU_top | hU_lt
    · have hℱ_le1 : #ℱ ≤ 1 := card_le_one.mpr fun F₁ hF₁ F₂ hF₂ ↦ by
        have h1 := eq_of_subset_of_card_le (hU_sub F₁ hF₁) (by rw [hℱ hF₁, hU_top])
        have h2 := eq_of_subset_of_card_le (hU_sub F₂ hF₂) (by rw [hℱ hF₂, hU_top])
        exact h1.symm.trans h2
      omega
    · set s := t + 1 - #U
      let f : Finset (Fin n) → Finset (Fin n) := fun F ↦ F \ U
      let ℋ := ℱ.image f
      have hinj : Set.InjOn f (ℱ : Set (Finset (Fin n))) := fun F₁ hF₁ F₂ hF₂ heq ↦ by
        dsimp only [f] at heq
        rw [← union_sdiff_of_subset (hU_sub F₁ hF₁), ← union_sdiff_of_subset (hU_sub F₂ hF₂), heq]
      have hℋ_card : #ℋ = #ℱ := card_image_of_injOn hinj
      have hℋ_ne : ℋ.Nonempty := ⟨f F₀, mem_image_of_mem f hF₀⟩
      have hℋ_sz : (ℋ : Set (Finset (Fin n))).Sized s := fun H hH ↦ by
        obtain ⟨F, hF, rfl⟩ := mem_image.mp hH
        rw [card_sdiff_of_subset (hU_sub F hF), hℱ hF]
      have hℋ_int : (ℋ : Set (Finset (Fin n))).IsTIntersecting (s - 1) := fun H₁ hH₁ H₂ hH₂ ↦ by
        obtain ⟨F₁, hF₁, rfl⟩ := mem_image.mp hH₁
        obtain ⟨F₂, hF₂, rfl⟩ := mem_image.mp hH₂
        have hsubU : U ⊆ F₁ ∩ F₂ := subset_inter (hU_sub F₁ hF₁) (hU_sub F₂ hF₂)
        have heq_inter : (F₁ \ U) ∩ (F₂ \ U) = (F₁ ∩ F₂) \ U := by
          ext x; simp only [mem_inter, mem_sdiff]; tauto
        have hF12 := htint hF₁ hF₂
        rw [heq_inter, card_sdiff_of_subset hsubU]; omega
      have hℋ_sub : ∀ H ∈ ℋ, H ⊆ (univ : Finset (Fin n)) \ U := fun H hH ↦ by
        obtain ⟨F, -, rfl⟩ := mem_image.mp hH
        exact sdiff_subset_sdiff (subset_univ F) Subset.rfl
      have hbound := card_le_max_sub_or_add_two_of_pred_intersecting (by omega : 1 ≤ s)
        hℋ_ne hℋ_sz hℋ_int hℋ_sub
      rw [card_sdiff_of_subset (subset_univ U), card_univ, Fintype.card_fin] at hbound
      omega

/-- **Frankl's 2016 `t`-intersecting cross-intersecting sum theorem** on `Fin n`: for `1 ≤ k` and
`2 * k + t ≤ n`, if `ℱ` is `(k + t)`-uniform and `t`-intersecting, `𝒢` is `k`-uniform, and `ℱ`
and `𝒢` are cross-intersecting, then `#ℱ + #𝒢 ≤ n.choose k`. -/
theorem card_add_card_le_choose_of_sized_isTIntersecting_crossIntersecting_fin :
    ∀ {n k t : ℕ}, 1 ≤ k → 2 * k + t ≤ n →
      ∀ {ℱ 𝒢 : Finset (Finset (Fin n))},
        (ℱ : Set (Finset (Fin n))).Sized (k + t) →
        (𝒢 : Set (Finset (Fin n))).Sized k →
        (ℱ : Set (Finset (Fin n))).IsTIntersecting t →
        Set.CrossIntersecting (ℱ : Set (Finset (Fin n))) (𝒢 : Set (Finset (Fin n))) →
        #ℱ + #𝒢 ≤ n.choose k := by
  intro n
  induction n with
  | zero => intro k t hk h2k; omega
  | succ m ih =>
    intro k t hk h2k ℱ 𝒢 hℱ h𝒢 htint hcross
    let P : Finset (Finset (Fin (m + 1))) → Finset (Finset (Fin (m + 1))) → Prop := fun 𝒜 ℬ ↦
      (𝒜 : Set (Finset (Fin (m + 1)))).Sized (k + t) ∧
      (ℬ : Set (Finset (Fin (m + 1)))).Sized k ∧
      (𝒜 : Set (Finset (Fin (m + 1)))).IsTIntersecting t ∧
      Set.CrossIntersecting (𝒜 : Set (Finset (Fin (m + 1)))) (ℬ : Set (Finset (Fin (m + 1))))
    obtain ⟨ℱ', 𝒢', hlcF, -, hcardF, hcardG, hℱ', h𝒢', htint', hcross'⟩ :=
      exists_pair_isLeftCompressed_of_invariant (P := P) ⟨hℱ, h𝒢, htint, hcross⟩
        fun 𝒜 ℬ i j hij ⟨h1, h2, h3, h4⟩ ↦
          ⟨h1.coordShift, h2.coordShift, h3.coordShift hij.ne, h4.coordShift hij.ne⟩
    rw [← hcardF, ← hcardG]
    rcases eq_or_lt_of_le h2k with hbase | hgt
    · have htot := card_add_card_shadow_iterate_compls_le_choose_fin
        (by omega : (k + t) + k ≤ m + 1) hℱ' h𝒢' hcross'
      rw [show m + 1 - (k + t) - k = 0 by omega, Function.iterate_zero_apply, card_compls] at htot
      omega
    · rcases eq_or_lt_of_le hk with rfl | hk2
      · simpa only [Nat.choose_one_right] using
          frankl_cross_sum_k_one (by omega)
            (by simpa only [Nat.add_comm 1 t] using hℱ') h𝒢' htint' hcross'
      · have ih0 := ih hk (by omega : 2 * k + t ≤ m)
          (sized_finTraceNotMemLast hℱ') (sized_finTraceNotMemLast h𝒢')
          (isTIntersecting_finTraceNotMemLast htint')
          (crossIntersecting_finTraceNotMemLast hcross')
        have hℱ1_sz : (finTraceMemLast ℱ' : Set (Finset (Fin m))).Sized ((k - 1) + t) := by
          simpa [show k + t - 1 = (k - 1) + t by omega] using sized_finTraceMemLast hℱ'
        have ih1 := ih (by omega : 1 ≤ k - 1) (by omega : 2 * (k - 1) + t ≤ m)
          hℱ1_sz (sized_finTraceMemLast h𝒢')
          (isTIntersecting_finTraceMemLast_of_sized_add le_rfl (by omega) hlcF hℱ' htint')
          (crossIntersecting_finTraceMemLast_of_isLeftCompressed (by omega) hlcF hℱ' h𝒢' hcross')
        have htot := card_add_card_le_of_finTrace_le ih0 ih1
        have hpasc : (m + 1).choose k = m.choose (k - 1) + m.choose k := by
          conv_lhs => rw [show k = (k - 1) + 1 by omega, Nat.choose_succ_succ m (k - 1)]
          rw [Nat.succ_eq_add_one, show k - 1 + 1 = k by omega]
        omega

/-- **Frankl's 2016 `t`-intersecting cross-intersecting sum theorem**: on any finite ground type
`α`, if `1 ≤ k`, `2 * k + t ≤ Fintype.card α`, `ℱ` is `(k + t)`-uniform and `t`-intersecting, `𝒢`
is `k`-uniform, and `ℱ` and `𝒢` are cross-intersecting, then
`#ℱ + #𝒢 ≤ (Fintype.card α).choose k`. -/
theorem card_add_card_le_choose_of_sized_isTIntersecting_crossIntersecting {α : Type*}
    [Fintype α] [DecidableEq α] {k t : ℕ} (hk : 1 ≤ k) (h2k : 2 * k + t ≤ Fintype.card α)
    {ℱ 𝒢 : Finset (Finset α)} (hℱ : (ℱ : Set (Finset α)).Sized (k + t))
    (h𝒢 : (𝒢 : Set (Finset α)).Sized k) (htint : (ℱ : Set (Finset α)).IsTIntersecting t)
    (hcross : Set.CrossIntersecting (ℱ : Set (Finset α)) (𝒢 : Set (Finset α))) :
    #ℱ + #𝒢 ≤ (Fintype.card α).choose k := by
  set n := Fintype.card α
  let e : α ≃ Fin n := Fintype.equivFin α
  set ℱ' : Finset (Finset (Fin n)) := ℱ.map e.finsetCongr.toEmbedding
  set 𝒢' : Finset (Finset (Fin n)) := 𝒢.map e.finsetCongr.toEmbedding
  have hℱ' : (ℱ' : Set (Finset (Fin n))).Sized (k + t) := fun F' hF' ↦ by
    obtain ⟨F, hF, rfl⟩ := mem_map.mp hF'; simpa [Equiv.finsetCongr_apply] using hℱ hF
  have h𝒢' : (𝒢' : Set (Finset (Fin n))).Sized k := fun G' hG' ↦ by
    obtain ⟨G, hG, rfl⟩ := mem_map.mp hG'; simpa [Equiv.finsetCongr_apply] using h𝒢 hG
  have htint' : (ℱ' : Set (Finset (Fin n))).IsTIntersecting t := fun F₁ hF₁ F₂ hF₂ ↦ by
    obtain ⟨A, hA, rfl⟩ := mem_map.mp hF₁; obtain ⟨B, hB, rfl⟩ := mem_map.mp hF₂
    simpa [Equiv.finsetCongr_apply, ← map_inter] using htint hA hB
  have hcross' : Set.CrossIntersecting (ℱ' : Set (Finset (Fin n))) (𝒢' : Set (Finset (Fin n))) :=
    fun F' hF' G' hG' hdisj ↦ by
      obtain ⟨F, hF, rfl⟩ := mem_map.mp hF'; obtain ⟨G, hG, rfl⟩ := mem_map.mp hG'
      simp only [Equiv.coe_toEmbedding, Equiv.finsetCongr_apply, disjoint_map] at hdisj
      exact hcross hF hG hdisj
  have hbound := card_add_card_le_choose_of_sized_isTIntersecting_crossIntersecting_fin hk h2k
    hℱ' h𝒢' htint' hcross'
  rwa [card_map, card_map] at hbound

/-- `[DecidableEq α]`-free version of
`card_add_card_le_choose_of_sized_isTIntersecting_crossIntersecting` via `Set α` intersections. -/
theorem card_add_card_le_choose_of_sized_isTIntersecting_of_crossIntersecting_coe {α : Type*}
    [Fintype α] {k t : ℕ} (hk : 1 ≤ k) (h2k : 2 * k + t ≤ Fintype.card α)
    {ℱ 𝒢 : Finset (Finset α)} (hℱ : (ℱ : Set (Finset α)).Sized (k + t))
    (h𝒢 : (𝒢 : Set (Finset α)).Sized k)
    (htint : ∀ ⦃A⦄, A ∈ ℱ → ∀ ⦃B⦄, B ∈ ℱ → t ≤ Set.ncard ((A : Set α) ∩ (B : Set α)))
    (hcross : Set.CrossIntersecting (((↑) : Finset α → Set α) '' (ℱ : Set (Finset α)))
      (((↑) : Finset α → Set α) '' (𝒢 : Set (Finset α)))) :
    #ℱ + #𝒢 ≤ (Fintype.card α).choose k := by
  classical
  refine card_add_card_le_choose_of_sized_isTIntersecting_crossIntersecting hk h2k hℱ h𝒢
    (fun A hA B hB ↦ ?_) (crossIntersecting_image_coe.mp hcross)
  have h := htint hA hB
  rwa [← coe_inter, Set.ncard_coe_finset] at h

end TIntersectingCrossSum

/-! ### 6. Attainment and `[Nontrivial]` boundary sharpness witnesses -/

section SharpnessWitnesses

/-- Attainment of the binomial upper bound `(Fintype.card α).choose k`: taking `ℱ = ∅` and
`𝒢 = univ.powersetCard k` yields a `(k + t)`-uniform `t`-intersecting family `ℱ` and a `k`-uniform
family `𝒢` that are cross-intersecting and satisfy `#ℱ + #𝒢 = (Fintype.card α).choose k`. -/
theorem exists_frankl_cross_sum_attainment {α : Type*} [Fintype α] [DecidableEq α] (k t : ℕ) :
    ∃ ℱ 𝒢 : Finset (Finset α),
      (ℱ : Set (Finset α)).Sized (k + t) ∧ (𝒢 : Set (Finset α)).Sized k ∧
      (ℱ : Set (Finset α)).IsTIntersecting t ∧
      Set.CrossIntersecting (ℱ : Set (Finset α)) (𝒢 : Set (Finset α)) ∧
      #ℱ + #𝒢 = (Fintype.card α).choose k :=
  ⟨∅, univ.powersetCard k, by simp [Set.Sized], Set.sized_powersetCard univ k,
    by simp, by simp, by rw [card_empty, zero_add, card_powersetCard, card_univ]⟩

/-- `[Nontrivial]` threshold-sharpness counterexample to Frankl's `t`-intersecting
cross-intersecting sum bound when `n < 2 * k + t` on `Fin 4` (`k = 2`, `t = 1`, `2 * k + t = 5`):
`ℱ = univ.powersetCard 3` and `𝒢 = univ.powersetCard 2` satisfy all uniformity, `1`-intersection,
and cross-intersection hypotheses, yet `#ℱ + #𝒢 = 10 > (4).choose 2 = 6`. -/
theorem exists_frankl_cross_counterexample_fin_four :
    let ℱ : Finset (Finset (Fin 4)) := (univ : Finset (Fin 4)).powersetCard 3
    let 𝒢 : Finset (Finset (Fin 4)) := (univ : Finset (Fin 4)).powersetCard 2
    Nontrivial (Fin 4) ∧ (ℱ : Set (Finset (Fin 4))).Sized (2 + 1) ∧
      (𝒢 : Set (Finset (Fin 4))).Sized 2 ∧ (ℱ : Set (Finset (Fin 4))).IsTIntersecting 1 ∧
      Set.CrossIntersecting (ℱ : Set (Finset (Fin 4))) (𝒢 : Set (Finset (Fin 4))) ∧
      (4 : ℕ).choose 2 < #ℱ + #𝒢 := by
  dsimp only
  refine ⟨inferInstance, Set.sized_powersetCard univ 3, Set.sized_powersetCard univ 2,
    fun A hA B hB ↦ ?_, fun A hA B hB hdisj ↦ ?_, by decide⟩
  · have hAB : #(A ∪ B) ≤ 4 := (card_le_univ (A ∪ B)).trans_eq (Fintype.card_fin 4)
    have hcu := card_union_add_card_inter A B
    rw [(mem_powersetCard.mp hA).2, (mem_powersetCard.mp hB).2] at hcu
    omega
  · have hAB : #(A ∪ B) ≤ 4 := (card_le_univ (A ∪ B)).trans_eq (Fintype.card_fin 4)
    rw [card_union_of_disjoint hdisj, (mem_powersetCard.mp hA).2,
      (mem_powersetCard.mp hB).2] at hAB
    omega

/-- `[Nontrivial]` positive and negative witnesses on `Fin 5` (`ℓ = 2`) for the shifted non-star
clique lemma: `𝒢 = (finInitialSegment 5 3).powersetCard 2` is left-compressed, `2`-uniform,
intersecting, and non-star (hence contains `{1, 2}`), whereas the left-compressed `2`-uniform
intersecting star `{G ∈ univ.powersetCard 2 | 0 ∈ G}` is a star family and avoids `{1, 2}`. -/
theorem exists_shifted_nonstar_clique_and_star_fin_five :
    let 𝒢 : Finset (Finset (Fin 5)) := (finInitialSegment 5 3).powersetCard 2
    let 𝒮 : Finset (Finset (Fin 5)) :=
      ((univ : Finset (Fin 5)).powersetCard 2).filter (fun G ↦ (0 : Fin 5) ∈ G)
    let E : Finset (Fin 5) := {x : Fin 5 | 1 ≤ x.val ∧ x.val < 3}
    Nontrivial (Fin 5) ∧
      (IsLeftCompressed 𝒢 ∧ (𝒢 : Set (Finset (Fin 5))).Sized 2 ∧
        (𝒢 : Set (Finset (Fin 5))).Intersecting ∧
        ¬ Set.IsStarFamily (𝒢 : Set (Finset (Fin 5))) ∧ E ∈ 𝒢) ∧
      (IsLeftCompressed 𝒮 ∧ (𝒮 : Set (Finset (Fin 5))).Sized 2 ∧
        (𝒮 : Set (Finset (Fin 5))).Intersecting ∧
        Set.IsStarFamily (𝒮 : Set (Finset (Fin 5))) ∧ E ∉ 𝒮) := by
  dsimp only
  let 𝒢 : Finset (Finset (Fin 5)) := (finInitialSegment 5 3).powersetCard 2
  let 𝒮 : Finset (Finset (Fin 5)) :=
    ((univ : Finset (Fin 5)).powersetCard 2).filter (fun G ↦ (0 : Fin 5) ∈ G)
  let E : Finset (Fin 5) := {x : Fin 5 | 1 ≤ x.val ∧ x.val < 3}
  have h𝒢_lc : IsLeftCompressed 𝒢 := isLeftCompressed_powersetCard_finInitialSegment 5 3 2
  have h𝒢_sz : (𝒢 : Set (Finset (Fin 5))).Sized 2 := fun A hA ↦ (mem_powersetCard.mp hA).2
  have h𝒢_int : (𝒢 : Set (Finset (Fin 5))).Intersecting := fun A hA B hB hdisj ↦ by
    have hsub : A ∪ B ⊆ finInitialSegment 5 3 :=
      union_subset (mem_powersetCard.mp hA).1 (mem_powersetCard.mp hB).1
    have hle : #(A ∪ B) ≤ 3 :=
      (card_le_card hsub).trans_eq (card_finInitialSegment_of_le (by decide))
    rw [card_union_of_disjoint hdisj, h𝒢_sz hA, h𝒢_sz hB] at hle
    omega
  have h𝒢_nstar : ¬ Set.IsStarFamily (𝒢 : Set (Finset (Fin 5))) := by
    rintro ⟨x₀, hx₀⟩
    fin_cases x₀
    · exact absurd (hx₀ (show ({1, 2} : Finset (Fin 5)) ∈ 𝒢 by decide)) (by decide)
    · exact absurd (hx₀ (show ({0, 2} : Finset (Fin 5)) ∈ 𝒢 by decide)) (by decide)
    · exact absurd (hx₀ (show ({0, 1} : Finset (Fin 5)) ∈ 𝒢 by decide)) (by decide)
    · exact absurd (hx₀ (show ({0, 1} : Finset (Fin 5)) ∈ 𝒢 by decide)) (by decide)
    · exact absurd (hx₀ (show ({0, 1} : Finset (Fin 5)) ∈ 𝒢 by decide)) (by decide)
  have hE_mem : E ∈ 𝒢 :=
    (powersetCard_finInitialSegment_succ_subset_of_isLeftCompressed_not_isStarFamily
      (by decide) (by decide) h𝒢_lc h𝒢_sz h𝒢_nstar).1
  have h𝒮_sz : (𝒮 : Set (Finset (Fin 5))).Sized 2 :=
    fun A hA ↦ (mem_powersetCard.mp (mem_filter.mp hA).1).2
  have h𝒮_star : Set.IsStarFamily (𝒮 : Set (Finset (Fin 5))) :=
    ⟨0, fun _A hA ↦ (mem_filter.mp hA).2⟩
  exact ⟨inferInstance, ⟨h𝒢_lc, h𝒢_sz, h𝒢_int, h𝒢_nstar, hE_mem⟩,
    ⟨isLeftCompressed_filter_zero_mem_powersetCard 2, h𝒮_sz, h𝒮_star.intersecting_finset, h𝒮_star,
      by decide⟩⟩

end SharpnessWitnesses

end Finset

end
