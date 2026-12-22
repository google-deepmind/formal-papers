module

public import PaperLib.Combinatorics.SetFamily.Katona
public import PaperLib.Combinatorics.SetFamily.UpwardShift

import Mathlib.Combinatorics.SetFamily.LYM
import Mathlib.Tactic.Ring

/-!
# Katona's Full-Iterate Shadow Bound, Frankl's Shifting Lemma, and $(k - 2)$-Intersecting Families

This module extends the shifting and shadow infrastructure of
`PaperLib.Combinatorics.SetFamily.Katona` and `PaperLib.Combinatorics.SetFamily.UpwardShift`
with three foundational results on uniform $t$-intersecting set families:

1. **Katona's full-iterate shadow bound**: for any type `α` with `[DecidableEq α]`, any
   `s ≤ t ≤ k`, and any `k`-sized `t`-intersecting finite set family `𝒜 : Finset (Finset α)`,
   `#𝒜 ≤ #(∂^[s] 𝒜)` (and in particular `#𝒜 ≤ #(∂^[t] 𝒜)` at full depth `s = t`). The proof
   reduces to `Fin n` on the finite union of `𝒜`, settles `k = t` directly and `n ≤ 2 * k - t`
   via iterated downward local LYM, and for `n > 2 * k - t` passes to a left-compressed family via
   `Finset.exists_leftCompressed_card_shadow_iterate_le` and inducts along `Fin.last (n - 1)`.
2. **Frankl's left-compressed intersection lemma**: for every member `A` of a left-compressed
   `t`-intersecting family `ℒ : Finset (Finset (Fin n))`, there exists `r ≤ #A - t` such that
   `t + r ≤ #{x ∈ A | x.val < t + 2 * r}`. The proof exploits
   `Finset.isCoordShifted_iff_isLeftCompressed` to construct a coordinatewise smaller member
   `B ∈ ℒ` meeting `A` in `t - 1` elements whenever the inequality fails for every `r ≤ #A - t`.
3. **Ahlswede–Khachatrian `(k - 2)`-intersecting bound**: on any finite type `α` with `3 ≤ k` and
   `2 * k ≤ Fintype.card α`, every `k`-sized `(k - 2)`-intersecting family `𝒜 : Finset (Finset α)`
   satisfies
   `#𝒜 ≤ max ((n - k + 2).choose 2) (max (1 + k * (n - k)) ((k + 2).choose 2))`
   (where `n = Fintype.card α`), and in particular `#𝒜 ≤ n.choose 2 - 2`.

## Main declarations

- `Finset.card_le_card_shadow_iterate_of_le_of_isTIntersecting`,
  `Finset.card_le_card_shadow_iterate_of_isTIntersecting`,
  `Finset.card_le_card_shadow_iterate_of_isTIntersecting_fin`: Katona's shadow cardinality lower
  bound `#𝒜 ≤ #(∂^[s] 𝒜)` for `s ≤ t ≤ k` and its full-iterate specialization `s = t` over
  arbitrary `[DecidableEq α]` and on `Fin n`.
- `Finset.exists_card_filter_lt_ge_of_isLeftCompressed_isTIntersecting`: Frankl's prefix-density
  characterization for members of left-compressed `t`-intersecting families on `Fin n`.
- `Finset.card_le_max_of_sized_isTIntersecting_sub_two`,
  `Finset.card_le_max_of_sized_isTIntersecting_sub_two_fin`,
  `Finset.card_le_choose_two_sub_two_of_sized_isTIntersecting_sub_two`: the exact
  Ahlswede–Khachatrian maximum and quadratic upper bound for `k`-sized `(k - 2)`-intersecting
  families on finite ground sets.
- `Finset.exists_shadow_iterate_sharpness_witness_fin_four`,
  `Finset.exists_sub_two_isTIntersecting_witness_fin_ten`: concrete `[Nontrivial]` non-vacuity and
  sharpness witnesses.
-/

@[expose] public section

open Finset Nat
open scoped FinsetFamily

namespace Finset

/-! ### 1. Katona's full-iterate shadow bound -/

section FullIterateShadow

private lemma choose_le_choose_of_le_half' {n r a : ℕ} (hra : r ≤ a) (ha : a ≤ n / 2) :
    n.choose r ≤ n.choose a := by
  induction hra using Nat.decreasingInduction with
  | self => exact le_rfl
  | of_succ j hj ih => exact (Nat.choose_le_succ_of_lt_half_left (hj.trans_le ha)).trans ih

private lemma choose_le_choose_of_le_of_add_le' {n r a : ℕ} (hra : r ≤ a) (han : a + r ≤ n) :
    n.choose r ≤ n.choose a := by
  by_cases ha : a ≤ n / 2
  · exact choose_le_choose_of_le_half' hra ha
  · have hle :=
      choose_le_choose_of_le_half' (show r ≤ n - a by omega) (show n - a ≤ n / 2 by omega)
    rwa [Nat.choose_symm (by omega : a ≤ n)] at hle

private lemma card_mul_choose_le_card_shadow_iterate_mul_choose' {n k : ℕ} (hkn : k ≤ n)
    {𝒜 : Finset (Finset (Fin n))} (h𝒜 : (𝒜 : Set (Finset (Fin n))).Sized k) :
    ∀ j < k, #𝒜 * n.choose (k - j) ≤ #(∂^[j] 𝒜) * n.choose k
  | 0, _ => by simp
  | j + 1, hj => by
    have ih := card_mul_choose_le_card_shadow_iterate_mul_choose' hkn h𝒜 j (Nat.lt_of_succ_lt hj)
    have hlym := local_lubell_yamamoto_meshalkin_inequality_mul (h𝒜.shadow_iterate (k := j))
    rw [Fintype.card_fin] at hlym
    have hch : n.choose (k - j) * (k - j) =
        n.choose (k - (j + 1)) * (n - (k - j) + 1) := by
      have heq := Nat.choose_succ_right_eq n (k - (j + 1))
      rw [show k - (j + 1) + 1 = k - j by omega,
        show n - (k - (j + 1)) = n - (k - j) + 1 by omega] at heq
      exact heq
    have hstep1 : #(∂^[j] 𝒜) * n.choose (k - (j + 1)) * (k - j) ≤
        #(∂^[j + 1] 𝒜) * n.choose (k - j) * (k - j) := by
      rw [Function.iterate_succ_apply']
      calc #(∂^[j] 𝒜) * n.choose (k - (j + 1)) * (k - j)
          = (#(∂^[j] 𝒜) * (k - j)) * n.choose (k - (j + 1)) := by ring
        _ ≤ (#(∂ (∂^[j] 𝒜)) * (n - (k - j) + 1)) * n.choose (k - (j + 1)) :=
          Nat.mul_le_mul_right _ hlym
        _ = #(∂ (∂^[j] 𝒜)) * (n.choose (k - (j + 1)) * (n - (k - j) + 1)) := by ring
        _ = #(∂ (∂^[j] 𝒜)) * (n.choose (k - j) * (k - j)) := by rw [← hch]
        _ = #(∂ (∂^[j] 𝒜)) * n.choose (k - j) * (k - j) := by ring
    have hstep : #(∂^[j] 𝒜) * n.choose (k - (j + 1)) ≤
        #(∂^[j + 1] 𝒜) * n.choose (k - j) :=
      Nat.le_of_mul_le_mul_right hstep1 (by omega)
    refine Nat.le_of_mul_le_mul_right ?_ (Nat.choose_pos (by omega : k - j ≤ n))
    calc #𝒜 * n.choose (k - (j + 1)) * n.choose (k - j)
        = (#𝒜 * n.choose (k - j)) * n.choose (k - (j + 1)) := by ring
      _ ≤ (#(∂^[j] 𝒜) * n.choose k) * n.choose (k - (j + 1)) := Nat.mul_le_mul_right _ ih
      _ = (#(∂^[j] 𝒜) * n.choose (k - (j + 1))) * n.choose k := by ring
      _ ≤ (#(∂^[j + 1] 𝒜) * n.choose (k - j)) * n.choose k := Nat.mul_le_mul_right _ hstep
      _ = #(∂^[j + 1] 𝒜) * n.choose k * n.choose (k - j) := by ring

private lemma card_le_card_shadow_iterate_of_le_fin :
    ∀ (n k t s : ℕ) (𝒜 : Finset (Finset (Fin n))),
      s ≤ t → t ≤ k → (𝒜 : Set (Finset (Fin n))).Sized k →
      (𝒜 : Set (Finset (Fin n))).IsTIntersecting t →
      #𝒜 ≤ #(∂^[s] 𝒜)
  | n, k, t, s, 𝒜, hst, htk, h𝒜, h𝒜t => by
    by_cases hne : 𝒜 = ∅
    · subst hne; simp
    obtain ⟨A₀, hA₀⟩ := ne_empty_iff_nonempty.mp hne
    have hkn : k ≤ n := by rw [← h𝒜 hA₀]; simpa using A₀.card_le_univ
    rcases eq_or_lt_of_le htk with rfl | htk_lt
    · have hle1 : #𝒜 ≤ 1 := by
        refine card_le_one.mpr fun A hA B hB ↦ ?_
        have hA' : #(A ∩ B) = #A :=
          le_antisymm (card_le_card inter_subset_left) ((h𝒜 hA).symm ▸ h𝒜t hA hB)
        have hB' : #(A ∩ B) = #B :=
          le_antisymm (card_le_card inter_subset_right) ((h𝒜 hB).symm ▸ h𝒜t hA hB)
        exact (eq_of_subset_of_card_le inter_subset_left hA'.ge).symm.trans
          (eq_of_subset_of_card_le inter_subset_right hB'.ge)
      obtain ⟨B, hBA₀, hBcard⟩ := exists_subset_card_eq (show t - s ≤ #A₀ by rw [h𝒜 hA₀]; omega)
      have hBmem : B ∈ ∂^[s] 𝒜 := by
        refine mem_shadow_iterate_iff_exists_sdiff.mpr ⟨A₀, hA₀, hBA₀, ?_⟩
        rw [card_sdiff_of_subset hBA₀, h𝒜 hA₀, hBcard]; omega
      exact hle1.trans (card_pos.mpr ⟨B, hBmem⟩)
    · by_cases hs0 : s = 0
      · subst hs0; simp
      by_cases hsmall : n ≤ 2 * k - t
      · have hlym := card_mul_choose_le_card_shadow_iterate_mul_choose' hkn h𝒜 s (by omega)
        have hch : n.choose k ≤ n.choose (k - s) := by
          rw [← Nat.choose_symm hkn]
          exact choose_le_choose_of_le_of_add_le' (by omega : n - k ≤ k - s) (by omega)
        refine Nat.le_of_mul_le_mul_right ?_ (Nat.choose_pos (by omega : k - s ≤ n))
        exact hlym.trans (Nat.mul_le_mul_left _ hch)
      · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        obtain ⟨ℒ, hℒcomp, hℒcard, hℒsz, hℒtint, hℒshad⟩ :=
          exists_leftCompressed_card_shadow_iterate_le s 𝒜
        have hℒk := hℒsz k h𝒜
        have hℒt := hℒtint t h𝒜t
        let x : Fin (m + 1) := Fin.last m
        let f : Fin m ↪ Fin (m + 1) := Fin.castSuccEmb
        let 𝒜₀ : Finset (Finset (Fin m)) := finTraceNotMemLast ℒ
        let 𝒜₁ : Finset (Finset (Fin m)) := finTraceMemLast ℒ
        have h𝒜₀_sz : (𝒜₀ : Set (Finset (Fin m))).Sized k := sized_finTraceNotMemLast hℒk
        have h𝒜₁_sz : (𝒜₁ : Set (Finset (Fin m))).Sized (k - 1) := sized_finTraceMemLast hℒk
        have h𝒜₀_tint : (𝒜₀ : Set (Finset (Fin m))).IsTIntersecting t := fun A hA B hB ↦ by
          have hinter :=
            hℒt (mem_finTraceNotMemLast.mp (mem_coe.mp hA))
              (mem_finTraceNotMemLast.mp (mem_coe.mp hB))
          rwa [← map_inter, card_map] at hinter
        have hx_not_map (A : Finset (Fin m)) : x ∉ A.map f := fun hx ↦ by
          obtain ⟨y, -, hy⟩ := mem_map.mp hx; exact (Fin.castSucc_lt_last y).ne hy
        have h𝒜₁_tint : (𝒜₁ : Set (Finset (Fin m))).IsTIntersecting t := by
          intro A hA B hB
          have hmemA : insert x (A.map f) ∈ ℒ := mem_finTraceMemLast.mp (mem_coe.mp hA)
          have hmemB : insert x (B.map f) ∈ ℒ := mem_finTraceMemLast.mp (mem_coe.mp hB)
          have hinter1 : t - 1 ≤ #(A ∩ B) := by
            have h1 := hℒt hmemA hmemB
            rw [← insert_inter_distrib, ← map_inter,
              card_insert_of_notMem (hx_not_map (A ∩ B)), card_map] at h1
            omega
          by_contra! hlt
          have hcu := card_union_add_card_inter A B
          rw [h𝒜₁_sz hA, h𝒜₁_sz hB] at hcu
          obtain ⟨y, hy⟩ := card_pos.mp
            (by rw [card_compl, Fintype.card_fin]; omega : 0 < #(A ∪ B)ᶜ)
          have hyA : y ∉ A := fun h ↦ (mem_compl.mp hy) (mem_union_left B h)
          have hyB : y ∉ B := fun h ↦ (mem_compl.mp hy) (mem_union_right A h)
          have hfy_lt : f y < x := Fin.castSucc_lt_last y
          have hfy_notA : f y ∉ insert x (A.map f) := by
            rw [mem_insert]
            rintro (heq | hmap)
            · exact hfy_lt.ne heq
            · obtain ⟨z, hzA, hz⟩ := mem_map.mp hmap
              exact hyA (f.injective hz ▸ hzA)
          have hlc : IsLeftCompressed ℒ := hℒcomp
          have hmem_shift : insert (f y) (A.map f) ∈ ℒ := by
            have hres := hlc.insert_erase_mem hfy_lt hmemA (mem_insert_self x _) hfy_notA
            rwa [erase_insert (hx_not_map A)] at hres
          have hinter2 := hℒt hmem_shift hmemB
          have heq2 : insert (f y) (A.map f) ∩ insert x (B.map f) = (A ∩ B).map f := by
            ext z; simp only [mem_inter, mem_insert, mem_map]
            refine ⟨?_, fun ⟨a, ha, h⟩ ↦ ⟨Or.inr ⟨a, ha.1, h⟩, Or.inr ⟨a, ha.2, h⟩⟩⟩
            rintro ⟨hz1 | ⟨a, ha, rfl⟩, hz2 | ⟨b, hb, hfb⟩⟩
            · exact (hfy_lt.ne (hz1.symm.trans hz2)).elim
            · exact (hyB (f.injective (hfb.trans hz1) ▸ hb)).elim
            · exact ((Fin.castSucc_lt_last a).ne hz2).elim
            · exact ⟨a, ⟨ha, f.injective hfb ▸ hb⟩, rfl⟩
          rw [heq2, card_map] at hinter2
          omega
        have ih₀ := card_le_card_shadow_iterate_of_le_fin m k t s 𝒜₀ hst htk h𝒜₀_sz h𝒜₀_tint
        have ih₁ :=
          card_le_card_shadow_iterate_of_le_fin m (k - 1) t s 𝒜₁ hst (by omega) h𝒜₁_sz h𝒜₁_tint
        let 𝒮₀ : Finset (Finset (Fin (m + 1))) := (∂^[s] 𝒜₀).image (fun S ↦ S.map f)
        let 𝒮₁ : Finset (Finset (Fin (m + 1))) := (∂^[s] 𝒜₁).image (fun S ↦ insert x (S.map f))
        have h𝒮₀_sub : 𝒮₀ ⊆ ∂^[s] ℒ := by
          intro T hT
          obtain ⟨S, hS, rfl⟩ := mem_image.mp hT
          obtain ⟨A, hA, hSA, hcard⟩ := mem_shadow_iterate_iff_exists_sdiff.mp hS
          refine mem_shadow_iterate_iff_exists_sdiff.mpr
            ⟨A.map f, mem_finTraceNotMemLast.mp hA, map_subset_map.mpr hSA, ?_⟩
          rw [← map_sdiff, card_map, hcard]
        have h𝒮₁_sub : 𝒮₁ ⊆ ∂^[s] ℒ := by
          intro T hT
          obtain ⟨S, hS, rfl⟩ := mem_image.mp hT
          obtain ⟨A, hA, hSA, hcard⟩ := mem_shadow_iterate_iff_exists_sdiff.mp hS
          refine mem_shadow_iterate_iff_exists_sdiff.mpr
            ⟨insert x (A.map f), mem_finTraceMemLast.mp hA,
              insert_subset_insert x (map_subset_map.mpr hSA), ?_⟩
          have hsd : insert x (A.map f) \ insert x (S.map f) = (A \ S).map f := by
            ext z; simp only [mem_sdiff, mem_insert, mem_map]
            constructor
            · rintro ⟨hz | ⟨a, ha, rfl⟩, hnot⟩
              · exact (hnot (Or.inl hz)).elim
              · exact ⟨a, ⟨ha, fun haS ↦ hnot (Or.inr ⟨a, haS, rfl⟩)⟩, rfl⟩
            · rintro ⟨a, ⟨haA, haS⟩, rfl⟩
              refine ⟨Or.inr ⟨a, haA, rfl⟩, ?_⟩
              rintro (heq | ⟨b, hb, hbf⟩)
              · exact (Fin.castSucc_lt_last a).ne heq
              · exact haS (f.injective hbf ▸ hb)
          rw [hsd, card_map, hcard]
        have hdisj : Disjoint 𝒮₀ 𝒮₁ := by
          rw [disjoint_left]; intro T hT₀ hT₁
          obtain ⟨S₀, -, rfl⟩ := mem_image.mp hT₀
          obtain ⟨S₁, -, heq⟩ := mem_image.mp hT₁
          exact hx_not_map S₀ (heq ▸ mem_insert_self x (S₁.map f))
        have hcard_𝒮₀ : #𝒮₀ = #(∂^[s] 𝒜₀) :=
          card_image_of_injective _ fun _ _ h ↦ map_injective f h
        have hcard_𝒮₁ : #𝒮₁ = #(∂^[s] 𝒜₁) := by
          refine card_image_of_injective _ fun S₁ S₂ h ↦ ?_
          have h' := congrArg (fun S : Finset (Fin (m + 1)) ↦ S.erase x) h
          rw [erase_insert (hx_not_map S₁), erase_insert (hx_not_map S₂)] at h'
          exact map_injective f h'
        have hcard_sum : #𝒜 = #𝒜₀ + #𝒜₁ :=
          hℒcard.symm.trans (card_eq_card_finTraceNotMemLast_add_card_finTraceMemLast ℒ)
        calc #𝒜 = #𝒜₀ + #𝒜₁ := hcard_sum
          _ ≤ #(∂^[s] 𝒜₀) + #(∂^[s] 𝒜₁) := Nat.add_le_add ih₀ ih₁
          _ = #𝒮₀ + #𝒮₁ := by rw [hcard_𝒮₀, hcard_𝒮₁]
          _ = #(𝒮₀ ∪ 𝒮₁) := (card_union_of_disjoint hdisj).symm
          _ ≤ #(∂^[s] ℒ) := card_le_card (union_subset h𝒮₀_sub h𝒮₁_sub)
          _ ≤ #(∂^[s] 𝒜) := hℒshad

/-- **Katona's iterated shadow lower bound for uniform `t`-intersecting families**: for any type
`α` with `[DecidableEq α]`, `s ≤ t ≤ k`, and any `k`-sized `t`-intersecting family
`𝒜 : Finset (Finset α)`, `#𝒜 ≤ #(∂^[s] 𝒜)`. -/
theorem card_le_card_shadow_iterate_of_le_of_isTIntersecting
    {α : Type*} [DecidableEq α] {s t k : ℕ} (hst : s ≤ t) (htk : t ≤ k)
    {𝒜 : Finset (Finset α)} (h𝒜 : (𝒜 : Set (Finset α)).Sized k)
    (h𝒜t : (𝒜 : Set (Finset α)).IsTIntersecting t) :
    #𝒜 ≤ #(∂^[s] 𝒜) := by
  let U : Finset α := 𝒜.sup id
  have hsubU : ∀ ⦃A : Finset α⦄, A ∈ 𝒜 → A ⊆ U := fun A hA ↦ le_sup (f := id) hA
  let e : {x // x ∈ U} ≃ Fin #U := Fintype.equivFinOfCardEq (Fintype.card_coe U)
  let emb : Fin #U ↪ α :=
    ⟨fun i ↦ (e.symm i).val, fun _ _ h ↦ e.symm.injective (Subtype.ext h)⟩
  let toFin (S : Finset α) : Finset (Fin #U) := univ.filter fun i : Fin #U ↦ emb i ∈ S
  have hmap_toFin {S : Finset α} (hSU : S ⊆ U) : (toFin S).map emb = S := by
    ext a; rw [mem_map]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact (mem_filter.mp hi).2
    · intro ha
      have hemb : emb (e ⟨a, hSU ha⟩) = a := by
        change (e.symm (e ⟨a, hSU ha⟩)).val = a; simp
      exact ⟨e ⟨a, hSU ha⟩, mem_filter.mpr ⟨mem_univ _, hemb.symm ▸ ha⟩, hemb⟩
  have hcard_toFin {S : Finset α} (hSU : S ⊆ U) : #(toFin S) = #S := by
    rw [← card_map emb, hmap_toFin hSU]
  have htoFin_inter (S₁ S₂ : Finset α) :
      toFin (S₁ ∩ S₂) = toFin S₁ ∩ toFin S₂ := by
    ext i; simp [toFin, mem_filter, mem_inter]
  have htoFin_inj : Set.InjOn toFin (𝒜 : Set (Finset α)) := fun A hA B hB hab ↦ by
    rw [← hmap_toFin (hsubU (mem_coe.mp hA)), ← hmap_toFin (hsubU (mem_coe.mp hB)), hab]
  let 𝒜' : Finset (Finset (Fin #U)) := 𝒜.image toFin
  have h𝒜'_sz : (𝒜' : Set (Finset (Fin #U))).Sized k := fun A' hA' ↦ by
    obtain ⟨A, hA, rfl⟩ := mem_image.mp (mem_coe.mp hA')
    rw [hcard_toFin (hsubU hA)]; exact h𝒜 hA
  have h𝒜'_t : (𝒜' : Set (Finset (Fin #U))).IsTIntersecting t := fun A' hA' B' hB' ↦ by
    obtain ⟨A, hA, rfl⟩ := mem_image.mp (mem_coe.mp hA')
    obtain ⟨B, hB, rfl⟩ := mem_image.mp (mem_coe.mp hB')
    rw [← htoFin_inter, hcard_toFin (inter_subset_left.trans (hsubU hA))]
    exact h𝒜t hA hB
  have hshad_sub : (∂^[s] 𝒜').image (fun T ↦ T.map emb) ⊆ ∂^[s] 𝒜 := by
    intro S hS
    obtain ⟨T, hT, rfl⟩ := mem_image.mp hS
    obtain ⟨A', hA', hTA', hcard⟩ := mem_shadow_iterate_iff_exists_sdiff.mp hT
    obtain ⟨A, hA, rfl⟩ := mem_image.mp hA'
    refine mem_shadow_iterate_iff_exists_sdiff.mpr ⟨A, hA, ?_, ?_⟩
    · rw [← hmap_toFin (hsubU hA)]; exact map_subset_map.mpr hTA'
    · rw [← hmap_toFin (hsubU hA), ← map_sdiff, card_map, hcard]
  have hshad_le : #(∂^[s] 𝒜') ≤ #(∂^[s] 𝒜) := by
    rw [← card_image_of_injective (∂^[s] 𝒜') (fun _ _ h ↦ map_injective emb h)]
    exact card_le_card hshad_sub
  have hres := card_le_card_shadow_iterate_of_le_fin #U k t s 𝒜' hst htk h𝒜'_sz h𝒜'_t
  rw [card_image_of_injOn htoFin_inj] at hres
  exact hres.trans hshad_le

/-- **Katona's full-iterate shadow theorem**: for any type `α` with `[DecidableEq α]`, `t ≤ k`,
and any `k`-sized `t`-intersecting family `𝒜 : Finset (Finset α)`, `#𝒜 ≤ #(∂^[t] 𝒜)`. -/
theorem card_le_card_shadow_iterate_of_isTIntersecting
    {α : Type*} [DecidableEq α] {t k : ℕ} (htk : t ≤ k)
    {𝒜 : Finset (Finset α)} (h𝒜 : (𝒜 : Set (Finset α)).Sized k)
    (h𝒜t : (𝒜 : Set (Finset α)).IsTIntersecting t) :
    #𝒜 ≤ #(∂^[t] 𝒜) :=
  card_le_card_shadow_iterate_of_le_of_isTIntersecting le_rfl htk h𝒜 h𝒜t

/-- `Fin n` specialization of Katona's full-iterate shadow theorem: for `t ≤ k` and any `k`-sized
`t`-intersecting family `𝒜 : Finset (Finset (Fin n))`, `#𝒜 ≤ #(∂^[t] 𝒜)`. -/
theorem card_le_card_shadow_iterate_of_isTIntersecting_fin
    {n k t : ℕ} (htk : t ≤ k) {𝒜 : Finset (Finset (Fin n))}
    (h𝒜 : (𝒜 : Set (Finset (Fin n))).Sized k)
    (h𝒜t : (𝒜 : Set (Finset (Fin n))).IsTIntersecting t) :
    #𝒜 ≤ #(∂^[t] 𝒜) :=
  card_le_card_shadow_iterate_of_le_fin n k t t 𝒜 le_rfl htk h𝒜 h𝒜t

end FullIterateShadow

/-! ### 2. Frankl's left-compressed intersection lemma -/

section FranklLeftCompressed

private lemma card_filter_lt_fin (n m : ℕ) (hm : m ≤ n) :
    #{x : Fin n | x.val < m} = m := by
  conv_rhs => rw [← card_range m]
  refine card_nbij (fun x : Fin n ↦ x.val) (fun x hx ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext h) ?_
  · rw [mem_coe, mem_filter] at hx; exact mem_coe.mpr (mem_range.mpr hx.2)
  · intro r hr; rw [mem_coe, mem_range] at hr
    exact ⟨⟨r, by omega⟩, mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, hr⟩), rfl⟩

private lemma card_filter_lt_fin_val {k m : ℕ} (hm : m ≤ k) :
    #{r : Fin k | r.val < m} = m := card_filter_lt_fin k m hm

private lemma card_filter_le_orderEmbOfFin {α : Type*} [LinearOrder α] (S : Finset α)
    (idx : Fin #S) :
    #{x ∈ S | x ≤ S.orderEmbOfFin rfl idx} = idx.val + 1 := by
  have heq_img : {x ∈ S | x ≤ S.orderEmbOfFin rfl idx} =
      ((univ : Finset (Fin #S)).filter fun r ↦ r.val < idx.val + 1).image
        (S.orderEmbOfFin rfl) := by
    ext x
    simp only [mem_filter, mem_image, mem_univ, true_and]
    constructor
    · intro ⟨hxS, hxm⟩
      have hmem : x ∈ univ.image (S.orderEmbOfFin rfl) := by
        rw [image_orderEmbOfFin_univ]; exact hxS
      obtain ⟨r, -, rfl⟩ := mem_image.mp hmem
      have hle : r ≤ idx := (S.orderEmbOfFin rfl).le_iff_le.mp hxm
      exact ⟨r, by have : r.val ≤ idx.val := hle; omega, rfl⟩
    · rintro ⟨r, hr, rfl⟩
      refine ⟨orderEmbOfFin_mem S rfl r, (S.orderEmbOfFin rfl).monotone ?_⟩
      change r.val ≤ idx.val; omega
  rw [heq_img, card_image_of_injective _ (S.orderEmbOfFin rfl).injective,
    card_filter_lt_fin_val (by omega)]

/-- **Frankl's left-compressed intersection lemma**: for every member `A` of a left-compressed
`t`-intersecting family `ℒ : Finset (Finset (Fin n))`, there exists `r ≤ #A - t` such that
`t + r ≤ #{x ∈ A | x.val < t + 2 * r}`. -/
theorem exists_card_filter_lt_ge_of_isLeftCompressed_isTIntersecting {n t : ℕ}
    {ℒ : Finset (Finset (Fin n))} (hlc : IsLeftCompressed ℒ)
    (ht : (ℒ : Set (Finset (Fin n))).IsTIntersecting t) {A : Finset (Fin n)} (hA : A ∈ ℒ) :
    ∃ r ≤ #A - t, t + r ≤ #{x ∈ A | x.val < t + 2 * r} := by
  have htk : t ≤ #A := by simpa [inter_self] using ht hA hA
  rcases Nat.eq_zero_or_pos t with rfl | ht_pos
  · exact ⟨0, Nat.zero_le _, Nat.zero_le _⟩
  by_contra! hall
  have hA_compl_card : #A - t + 1 ≤ #Aᶜ := by
    have hlast := hall (#A - t) le_rfl
    have hlt_card : #{x ∈ A | x.val < t + 2 * (#A - t)} < #A := by omega
    have hsum := card_filter_add_card_filter_not (s := A) (fun x : Fin n ↦ x.val < t + 2 * (#A - t))
    obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < #{x ∈ A | ¬ x.val < t + 2 * (#A - t)})
    have hxn : t + 2 * (#A - t) < n := lt_of_le_of_lt (not_lt.mp (mem_filter.mp hx).2) x.isLt
    rw [card_compl, Fintype.card_fin]; omega
  let a : Fin #A ↪o Fin n := A.orderEmbOfFin rfl
  let c : Fin #Aᶜ ↪o Fin n := Aᶜ.orderEmbOfFin rfl
  let f₁ : Fin (t - 1) → Fin n := fun i ↦ a ⟨i.val, by omega⟩
  let f₂ : Fin (#A - t + 1) → Fin n := fun j ↦ c ⟨j.val, by omega⟩
  have hf₁_inj : Function.Injective f₁ := fun i₁ i₂ h ↦ by
    have := a.injective h; exact Fin.ext (by simpa using congrArg Fin.val this)
  have hf₂_inj : Function.Injective f₂ := fun j₁ j₂ h ↦ by
    have := c.injective h; exact Fin.ext (by simpa using congrArg Fin.val this)
  let B₁ : Finset (Fin n) := univ.image f₁
  let B₂ : Finset (Fin n) := univ.image f₂
  let B : Finset (Fin n) := B₁ ∪ B₂
  have hB₁_sub : B₁ ⊆ A := fun x hx ↦ by
    obtain ⟨i, -, rfl⟩ := mem_image.mp hx; exact orderEmbOfFin_mem A rfl _
  have hB₂_sub : B₂ ⊆ Aᶜ := fun x hx ↦ by
    obtain ⟨j, -, rfl⟩ := mem_image.mp hx; exact orderEmbOfFin_mem Aᶜ rfl _
  have hdisj_B₂_A : Disjoint B₂ A := disjoint_compl_left.mono_left hB₂_sub
  have hdisj_B₁₂ : Disjoint B₁ B₂ := hdisj_B₂_A.symm.mono_left hB₁_sub
  have hB₁_card : #B₁ = t - 1 := by
    rw [card_image_of_injective _ hf₁_inj, card_univ, Fintype.card_fin]
  have hB₂_card : #B₂ = #A - t + 1 := by
    rw [card_image_of_injective _ hf₂_inj, card_univ, Fintype.card_fin]
  have hB_card : #B = #A := by rw [card_union_of_disjoint hdisj_B₁₂, hB₁_card, hB₂_card]; omega
  have hBA : IsCoordLe B A := by
    rw [isCoordLe_iff_forall_mem_card_filter_le]
    refine ⟨hB_card, fun m hm ↦ ?_⟩
    obtain ⟨idx, hidx⟩ : ∃ idx : Fin #A, a idx = m := by
      have hmem : m ∈ univ.image a := by rw [image_orderEmbOfFin_univ]; exact hm
      obtain ⟨idx, -, h⟩ := mem_image.mp hmem; exact ⟨idx, h⟩
    subst hidx
    rw [card_filter_le_orderEmbOfFin A idx]
    by_cases hlt_t : idx.val < t - 1
    · have hsub : (univ.filter fun i : Fin (t - 1) ↦ i.val < idx.val + 1).image f₁ ⊆
          {x ∈ B | x ≤ a idx} := fun x hx ↦ by
        obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
        refine mem_filter.mpr ⟨mem_union_left B₂ (mem_image_of_mem f₁ (mem_univ i)), ?_⟩
        exact a.monotone (Fin.mk_le_mk.mpr (by have := (mem_filter.mp hi).2; omega))
      calc idx.val + 1 = #{i : Fin (t - 1) | i.val < idx.val + 1} :=
            (card_filter_lt_fin_val (by omega)).symm
        _ = #((univ.filter fun i : Fin (t - 1) ↦ i.val < idx.val + 1).image f₁) :=
            (card_image_of_injective _ hf₁_inj).symm
        _ ≤ #{x ∈ B | x ≤ a idx} := card_le_card hsub
    · set j : ℕ := idx.val - (t - 1)
      have hj_le : j ≤ #A - t := by omega
      have ha_ge : t + 2 * j ≤ (a idx).val := by
        by_contra! hlt_val
        have hsub_lt : {x ∈ A | x ≤ a idx} ⊆ {x ∈ A | x.val < t + 2 * j} := fun x hx ↦ by
          obtain ⟨hxA, hxm⟩ := mem_filter.mp hx
          exact mem_filter.mpr ⟨hxA, lt_of_le_of_lt hxm hlt_val⟩
        have hle := card_le_card hsub_lt
        rw [card_filter_le_orderEmbOfFin A idx] at hle
        have hfail := hall j hj_le
        omega
      have htotal : #{x : Fin n | x ≤ a idx} = (a idx).val + 1 := by
        have heq_f :
            (univ.filter fun x : Fin n ↦ x ≤ a idx) =
              univ.filter fun x : Fin n ↦ x.val < (a idx).val + 1 := by
          ext x; simp only [mem_filter, mem_univ, true_and, Fin.le_def, Nat.lt_succ_iff]
        exact (congrArg card heq_f).trans (card_filter_lt_fin n ((a idx).val + 1) (by omega))
      have hsplit : #{x ∈ A | x ≤ a idx} + #{x ∈ Aᶜ | x ≤ a idx} = #{x : Fin n | x ≤ a idx} := by
        have hdisj_f : Disjoint {x ∈ A | x ≤ a idx} {x ∈ Aᶜ | x ≤ a idx} :=
          disjoint_compl_right.mono (filter_subset _ _) (filter_subset _ _)
        rw [← card_union_of_disjoint hdisj_f]
        congr 1; ext x; simp only [mem_union, mem_filter, mem_compl, mem_univ, true_and]; tauto
      have hcompl_ge : j + 1 ≤ #{x ∈ Aᶜ | x ≤ a idx} := by
        rw [card_filter_le_orderEmbOfFin A idx, htotal] at hsplit; omega
      have hB₁_le : B₁ ⊆ {x ∈ B | x ≤ a idx} := fun x hx ↦ by
        obtain ⟨i, -, rfl⟩ := mem_image.mp hx
        refine mem_filter.mpr ⟨mem_union_left B₂ (mem_image_of_mem f₁ (mem_univ i)), ?_⟩
        exact a.monotone (Fin.mk_le_mk.mpr (by omega))
      have hc_le : ∀ r : Fin (#A - t + 1), r.val ≤ j → f₂ r ≤ a idx := by
        intro r hr
        by_contra! hgt
        have hsub_c : {x ∈ Aᶜ | x ≤ a idx} ⊆
            (univ.filter fun u : Fin #Aᶜ ↦ u.val < r.val).image c := by
          intro x hx
          obtain ⟨hxAc, hxm⟩ := mem_filter.mp hx
          have hmem : x ∈ univ.image c := by rw [image_orderEmbOfFin_univ]; exact hxAc
          obtain ⟨u, -, rfl⟩ := mem_image.mp hmem
          refine mem_image.mpr ⟨u, mem_filter.mpr ⟨mem_univ u, ?_⟩, rfl⟩
          exact c.lt_iff_lt.mp (lt_of_le_of_lt hxm hgt)
        have hle_c := (card_le_card hsub_c).trans
          (card_image_le.trans_eq (card_filter_lt_fin_val (by omega)))
        omega
      let S₂ : Finset (Fin n) :=
        (univ.filter fun r : Fin (#A - t + 1) ↦ r.val < j + 1).image f₂
      have hS₂_sub_B₂ : S₂ ⊆ B₂ := image_subset_image (filter_subset _ _)
      have hS₂_le : S₂ ⊆ {x ∈ B | x ≤ a idx} := fun x hx ↦ by
        obtain ⟨r, hr, rfl⟩ := mem_image.mp hx
        exact mem_filter.mpr ⟨mem_union_right B₁ (mem_image_of_mem f₂ (mem_univ r)),
          hc_le r (by have := (mem_filter.mp hr).2; omega)⟩
      have hS₂_card : #S₂ = j + 1 := by
        rw [card_image_of_injective _ hf₂_inj, card_filter_lt_fin_val (by omega)]
      have hdisj_S : Disjoint B₁ S₂ := hdisj_B₁₂.mono_right hS₂_sub_B₂
      calc idx.val + 1 = #B₁ + #S₂ := by rw [hB₁_card, hS₂_card]; omega
        _ = #(B₁ ∪ S₂) := (card_union_of_disjoint hdisj_S).symm
        _ ≤ #{x ∈ B | x ≤ a idx} := card_le_card (union_subset hB₁_le hS₂_le)
  have hB_mem : B ∈ ℒ := (isCoordShifted_iff_isLeftCompressed.mpr hlc) hA hBA
  have hAB : A ∩ B = B₁ := by
    rw [inter_union_distrib_left, inter_eq_right.mpr hB₁_sub,
      disjoint_iff_inter_eq_empty.mp hdisj_B₂_A.symm, union_empty]
  have hinter := ht hA hB_mem
  rw [hAB, hB₁_card] at hinter
  omega

end FranklLeftCompressed

/-! ### 3. Ahlswede–Khachatrian `(k - 2)`-intersecting theorem -/

section AhlswedeKhachatrianSubTwo

private def akS (n k : ℕ) : Finset (Fin n) := univ.filter fun x : Fin n ↦ x.val < k - 2

private def akM (n k : ℕ) : Finset (Fin n) :=
  univ.filter fun x : Fin n ↦ k - 2 ≤ x.val ∧ x.val < k

private def akP (n k : ℕ) : Finset (Fin n) :=
  univ.filter fun x : Fin n ↦ k ≤ x.val ∧ x.val < k + 2

private def akQ (n k : ℕ) : Finset (Fin n) := univ.filter fun x : Fin n ↦ k + 2 ≤ x.val

private def akBlock (n k : ℕ) (ℒ : Finset (Finset (Fin n))) (s m p z : ℕ) :
    Finset (Finset (Fin n)) :=
  ℒ.filter fun A ↦
    #(A ∩ akS n k) = s ∧ #(A ∩ akM n k) = m ∧ #(A ∩ akP n k) = p ∧ #(A ∩ akQ n k) = z

private lemma card_filter_Ico_fin {n a b : ℕ} (hbn : b ≤ n) :
    #{x : Fin n | a ≤ x.val ∧ x.val < b} = b - a := by
  rw [← Nat.card_Ico a b]
  refine card_nbij (fun x : Fin n ↦ x.val) (fun x hx ↦ ?_) (fun _ _ _ _ heq ↦ Fin.ext heq) ?_
  · rw [mem_coe, mem_filter] at hx; exact mem_coe.mpr (mem_Ico.mpr hx.2)
  · intro r hr; rw [mem_coe, mem_Ico] at hr
    exact ⟨⟨r, by omega⟩, mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, hr⟩), rfl⟩

private lemma card_akS {n k : ℕ} (h2k : 2 * k ≤ n) : #(akS n k) = k - 2 := by
  have h : akS n k = univ.filter fun x : Fin n ↦ 0 ≤ x.val ∧ x.val < k - 2 := by
    ext x; simp [akS]
  rw [h, card_filter_Ico_fin (by omega), Nat.sub_zero]

private lemma card_akM {n k : ℕ} (hk : 3 ≤ k) (h2k : 2 * k ≤ n) : #(akM n k) = 2 := by
  rw [akM, card_filter_Ico_fin (by omega)]; omega

private lemma card_akP {n k : ℕ} (hk : 3 ≤ k) (h2k : 2 * k ≤ n) : #(akP n k) = 2 := by
  rw [akP, card_filter_Ico_fin (by omega)]; omega

private lemma card_akQ {n k : ℕ} : #(akQ n k) = n - (k + 2) := by
  have h : akQ n k = univ.filter fun x : Fin n ↦ k + 2 ≤ x.val ∧ x.val < n := by
    ext x; simp only [akQ, mem_filter, mem_univ, true_and, iff_self_and]; exact fun _ ↦ x.isLt
  rw [h, card_filter_Ico_fin le_rfl]

private lemma ak_union_four {n k : ℕ} (A : Finset (Fin n)) :
    ((A ∩ akS n k ∪ A ∩ akM n k) ∪ A ∩ akP n k) ∪ A ∩ akQ n k = A := by
  ext x; simp only [mem_union, mem_inter, akS, akM, akP, akQ, mem_filter, mem_univ, true_and]
  constructor
  · rintro (((⟨hx, _⟩ | ⟨hx, _⟩) | ⟨hx, _⟩) | ⟨hx, _⟩) <;> exact hx
  · intro hx
    by_cases h1 : x.val < k - 2
    · exact Or.inl (Or.inl (Or.inl ⟨hx, h1⟩))
    · by_cases h2 : x.val < k
      · exact Or.inl (Or.inl (Or.inr ⟨hx, by omega, h2⟩))
      · by_cases h3 : x.val < k + 2
        · exact Or.inl (Or.inr ⟨hx, by omega, h3⟩)
        · exact Or.inr ⟨hx, by omega⟩

private lemma ak_card_eq_sum_four {n k : ℕ} (A : Finset (Fin n)) :
    #A = #(A ∩ akS n k) + #(A ∩ akM n k) + #(A ∩ akP n k) + #(A ∩ akQ n k) := by
  have hd1 : Disjoint (A ∩ akS n k) (A ∩ akM n k) := by
    rw [disjoint_left]; intro x h1 h2
    simp only [mem_inter, akS, akM, mem_filter, mem_univ, true_and] at h1 h2; omega
  have hd2 : Disjoint (A ∩ akS n k ∪ A ∩ akM n k) (A ∩ akP n k) := by
    rw [disjoint_left]; intro x h1 h2
    simp only [mem_union, mem_inter, akS, akM, akP, mem_filter, mem_univ, true_and] at h1 h2
    rcases h1 with h1 | h1 <;> omega
  have hd3 : Disjoint ((A ∩ akS n k ∪ A ∩ akM n k) ∪ A ∩ akP n k) (A ∩ akQ n k) := by
    rw [disjoint_left]; intro x h1 h2
    simp only [mem_union, mem_inter, akS, akM, akP, akQ, mem_filter, mem_univ, true_and] at h1 h2
    rcases h1 with (h1 | h1) | h1 <;> omega
  conv_lhs => rw [← ak_union_four (n := n) (k := k) A]
  rw [card_union_of_disjoint hd3, card_union_of_disjoint hd2, card_union_of_disjoint hd1]

private lemma ak_card_inter_eq_sum_four {n k : ℕ} (A B : Finset (Fin n)) :
    #(A ∩ B) = #((A ∩ akS n k) ∩ (B ∩ akS n k)) + #((A ∩ akM n k) ∩ (B ∩ akM n k)) +
      #((A ∩ akP n k) ∩ (B ∩ akP n k)) + #((A ∩ akQ n k) ∩ (B ∩ akQ n k)) := by
  have h := ak_card_eq_sum_four (n := n) (k := k) (A ∩ B)
  have e (X : Finset (Fin n)) : (A ∩ B) ∩ X = (A ∩ X) ∩ (B ∩ X) := by
    ext x; simp only [mem_inter]; tauto
  rw [e (akS n k), e (akM n k), e (akP n k), e (akQ n k)] at h
  exact h

private lemma card_le_prod_of_parts {n k : ℕ} {ℱ : Finset (Finset (Fin n))}
    {ℱS ℱM ℱP ℱQ : Finset (Finset (Fin n))}
    (hS : ∀ A ∈ ℱ, A ∩ akS n k ∈ ℱS) (hM : ∀ A ∈ ℱ, A ∩ akM n k ∈ ℱM)
    (hP : ∀ A ∈ ℱ, A ∩ akP n k ∈ ℱP) (hQ : ∀ A ∈ ℱ, A ∩ akQ n k ∈ ℱQ) :
    #ℱ ≤ #ℱS * #ℱM * #ℱP * #ℱQ := by
  let g : Finset (Fin n) →
      ((Finset (Fin n) × Finset (Fin n)) × Finset (Fin n)) × Finset (Fin n) :=
    fun A ↦ (((A ∩ akS n k, A ∩ akM n k), A ∩ akP n k), A ∩ akQ n k)
  have hginj : Function.Injective g := fun A B h ↦ by
    have h1 : A ∩ akS n k = B ∩ akS n k := congrArg (fun t ↦ t.1.1.1) h
    have h2 : A ∩ akM n k = B ∩ akM n k := congrArg (fun t ↦ t.1.1.2) h
    have h3 : A ∩ akP n k = B ∩ akP n k := congrArg (fun t ↦ t.1.2) h
    have h4 : A ∩ akQ n k = B ∩ akQ n k := congrArg (fun t ↦ t.2) h
    rw [← ak_union_four (n := n) (k := k) A, ← ak_union_four (n := n) (k := k) B, h1, h2, h3, h4]
  have hsub : ℱ.image g ⊆ ((ℱS ×ˢ ℱM) ×ˢ ℱP) ×ˢ ℱQ := fun t ht ↦ by
    obtain ⟨A, hA, rfl⟩ := mem_image.mp ht
    exact mem_product.mpr ⟨mem_product.mpr ⟨mem_product.mpr ⟨hS A hA, hM A hA⟩, hP A hA⟩, hQ A hA⟩
  calc #ℱ = #(ℱ.image g) := (card_image_of_injective ℱ hginj).symm
    _ ≤ #(((ℱS ×ˢ ℱM) ×ˢ ℱP) ×ˢ ℱQ) := card_le_card hsub
    _ = #ℱS * #ℱM * #ℱP * #ℱQ := by simp [card_product]

private lemma card_akBlock_le {n k : ℕ} (hk : 3 ≤ k) (h2k : 2 * k ≤ n)
    (ℒ : Finset (Finset (Fin n))) (s m p z : ℕ) :
    #(akBlock n k ℒ s m p z) ≤
      (k - 2).choose s * (2 : ℕ).choose m * (2 : ℕ).choose p * (n - (k + 2)).choose z := by
  have h := card_le_prod_of_parts (n := n) (k := k) (ℱ := akBlock n k ℒ s m p z)
    (ℱS := (akS n k).powersetCard s) (ℱM := (akM n k).powersetCard m)
    (ℱP := (akP n k).powersetCard p) (ℱQ := (akQ n k).powersetCard z)
    (fun A hA ↦ mem_powersetCard.mpr ⟨inter_subset_right, (mem_filter.mp hA).2.1⟩)
    (fun A hA ↦ mem_powersetCard.mpr ⟨inter_subset_right, (mem_filter.mp hA).2.2.1⟩)
    (fun A hA ↦ mem_powersetCard.mpr ⟨inter_subset_right, (mem_filter.mp hA).2.2.2.1⟩)
    (fun A hA ↦ mem_powersetCard.mpr ⟨inter_subset_right, (mem_filter.mp hA).2.2.2.2⟩)
  simpa only [card_powersetCard, card_akS h2k, card_akM hk h2k, card_akP hk h2k, card_akQ]
    using h

private lemma inter_eq_self_of_card {α : Type*} [DecidableEq α] {A X : Finset α}
    (h : #(A ∩ X) = #X) : A ∩ X = X :=
  eq_of_subset_of_card_le inter_subset_right h.ge

private lemma card_eq_zero_of_inter_eq_zero {α : Type*} [DecidableEq α] {A X : Finset α}
    (h : #(A ∩ X) = 0) : A ∩ X = ∅ :=
  card_eq_zero.mp h

private lemma exists_unique_erase_of_card_sub_one {α : Type*} [DecidableEq α] {A X : Finset α}
    (h : #(A ∩ X) = #X - 1) (hX : 1 ≤ #X) :
    ∃ i ∈ X, A ∩ X = X.erase i := by
  have hsd : #(X \ (A ∩ X)) = 1 := by
    rw [card_sdiff_of_subset inter_subset_right, h]; omega
  obtain ⟨i, hi⟩ := card_eq_one.mp hsd
  have hiX : i ∈ X := (mem_sdiff.mp (hi ▸ mem_singleton_self i)).1
  refine ⟨i, hiX, ?_⟩
  ext x
  simp only [mem_erase]
  constructor
  · intro hx
    refine ⟨fun hxi ↦ ?_, (mem_inter.mp hx).2⟩
    have := hi ▸ mem_singleton_self i
    exact (mem_sdiff.mp this).2 (hxi ▸ hx)
  · rintro ⟨hxi, hxX⟩
    by_contra hnot
    have hmem : x ∈ X \ (A ∩ X) := mem_sdiff.mpr ⟨hxX, hnot⟩
    rw [hi, mem_singleton] at hmem
    exact hxi hmem

private def akTuple (k : ℕ) : ℕ → ℕ × ℕ × ℕ × ℕ
  | 0 => (k - 2, 2, 0, 0)
  | 1 => (k - 2, 1, 1, 0)
  | 2 => (k - 2, 1, 0, 1)
  | 3 => (k - 2, 0, 2, 0)
  | 4 => (k - 2, 0, 1, 1)
  | 5 => (k - 2, 0, 0, 2)
  | 6 => (k - 3, 2, 1, 0)
  | 7 => (k - 3, 2, 0, 1)
  | 8 => (k - 3, 1, 2, 0)
  | _ => (k - 4, 2, 2, 0)

private lemma ak_profile_exists_range10 {k s m p z : ℕ} (hk : 3 ≤ k) (hsum : k = s + m + p + z)
    (hs : s ≤ k - 2) (hm : m ≤ 2) (hp : p ≤ 2)
    (hcond : s = k - 2 ∨ k - 1 ≤ s + m ∨ z = 0) :
    ∃ i ∈ range 10, (s, m, p, z) = akTuple k i := by
  by_cases h1 : s = k - 2
  · by_cases h2 : m = 2
    · exact ⟨0, by decide, by simp [akTuple]; omega⟩
    · by_cases h3 : m = 1
      · by_cases h4 : p = 1
        · exact ⟨1, by decide, by simp [akTuple]; omega⟩
        · exact ⟨2, by decide, by simp [akTuple]; omega⟩
      · by_cases h4 : p = 2
        · exact ⟨3, by decide, by simp [akTuple]; omega⟩
        · by_cases h5 : p = 1
          · exact ⟨4, by decide, by simp [akTuple]; omega⟩
          · exact ⟨5, by decide, by simp [akTuple]; omega⟩
  · by_cases h2 : s = k - 3
    · by_cases h3 : m = 2
      · by_cases h4 : p = 1
        · exact ⟨6, by decide, by simp [akTuple]; omega⟩
        · exact ⟨7, by decide, by simp [akTuple]; omega⟩
      · exact ⟨8, by decide, by simp [akTuple]; omega⟩
    · exact ⟨9, by decide, by simp [akTuple]; omega⟩

private lemma akTuple_injOn {k : ℕ} (hk : 3 ≤ k) :
    Set.InjOn (akTuple k) (range 10 : Finset ℕ) := by
  intro i hi j hj h
  have h32 : k - 3 ≠ k - 2 := by omega
  have h42 : k - 4 ≠ k - 2 := by omega
  rw [mem_coe, mem_range] at hi hj
  have h10 : ∀ x, x < 10 →
      x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 8 ∨ x = 9 := by omega
  rcases h10 i hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases h10 j hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [akTuple, Prod.mk.injEq] at h <;> omega

private lemma ak_blocks_sum_eq {n k : ℕ} (hk : 3 ≤ k) (h2k : 2 * k ≤ n)
    {ℒ : Finset (Finset (Fin n))} (hlc : IsLeftCompressed ℒ)
    (hsz : (ℒ : Set (Finset (Fin n))).Sized k)
    (ht : (ℒ : Set (Finset (Fin n))).IsTIntersecting (k - 2)) :
    #ℒ = #(akBlock n k ℒ (k - 2) 2 0 0) + #(akBlock n k ℒ (k - 2) 1 1 0) +
      #(akBlock n k ℒ (k - 2) 1 0 1) + #(akBlock n k ℒ (k - 2) 0 2 0) +
      #(akBlock n k ℒ (k - 2) 0 1 1) + #(akBlock n k ℒ (k - 2) 0 0 2) +
      #(akBlock n k ℒ (k - 3) 2 1 0) + #(akBlock n k ℒ (k - 3) 2 0 1) +
      #(akBlock n k ℒ (k - 3) 1 2 0) + #(akBlock n k ℒ (k - 4) 2 2 0) := by
  let prof : Finset (Fin n) → ℕ × ℕ × ℕ × ℕ :=
    fun A ↦ (#(A ∩ akS n k), #(A ∩ akM n k), #(A ∩ akP n k), #(A ∩ akQ n k))
  have hmaps : ∀ A ∈ ℒ, prof A ∈ (range 10).image (akTuple k) := by
    intro A hA
    have hAsz : #A = k := hsz hA
    have hsum := ak_card_eq_sum_four (n := n) (k := k) A
    have hs_le : #(A ∩ akS n k) ≤ k - 2 := (card_le_card inter_subset_right).trans_eq (card_akS h2k)
    have hm_le : #(A ∩ akM n k) ≤ 2 := (card_le_card inter_subset_right).trans_eq (card_akM hk h2k)
    have hp_le : #(A ∩ akP n k) ≤ 2 := (card_le_card inter_subset_right).trans_eq (card_akP hk h2k)
    obtain ⟨r, hr_le, hfr⟩ :=
      exists_card_filter_lt_ge_of_isLeftCompressed_isTIntersecting hlc ht hA
    rw [hAsz] at hr_le
    have hcond : #(A ∩ akS n k) = k - 2 ∨
        k - 1 ≤ #(A ∩ akS n k) + #(A ∩ akM n k) ∨ #(A ∩ akQ n k) = 0 := by
      have hr_cases : r = 0 ∨ r = 1 ∨ r = 2 := by omega
      rcases hr_cases with rfl | rfl | rfl
      · left
        have heq : {x ∈ A | x.val < k - 2 + 2 * 0} = A ∩ akS n k := by
          ext x; simp [akS, mem_filter, mem_inter]
        rw [heq] at hfr; omega
      · right; left
        have heq : {x ∈ A | x.val < k - 2 + 2 * 1} = (A ∩ akS n k) ∪ (A ∩ akM n k) := by
          ext x; simp only [mem_filter, mem_union, mem_inter, akS, akM, mem_univ, true_and]
          constructor
          · intro ⟨hxA, hlt⟩
            by_cases h1 : x.val < k - 2
            · exact Or.inl ⟨hxA, h1⟩
            · exact Or.inr ⟨hxA, by omega, by omega⟩
          · rintro (⟨hxA, h1⟩ | ⟨hxA, _, h2⟩) <;> exact ⟨hxA, by omega⟩
        have hd : Disjoint (A ∩ akS n k) (A ∩ akM n k) := by
          rw [disjoint_left]; intro x h1 h2
          simp only [mem_inter, akS, akM, mem_filter, mem_univ, true_and] at h1 h2; omega
        rw [heq, card_union_of_disjoint hd] at hfr; omega
      · right; right
        have heq : {x ∈ A | x.val < k - 2 + 2 * 2} =
            ((A ∩ akS n k) ∪ (A ∩ akM n k)) ∪ (A ∩ akP n k) := by
          ext x; simp only [mem_filter, mem_union, mem_inter, akS, akM, akP, mem_univ, true_and]
          constructor
          · intro ⟨hxA, hlt⟩
            by_cases h1 : x.val < k - 2
            · exact Or.inl (Or.inl ⟨hxA, h1⟩)
            · by_cases h2 : x.val < k
              · exact Or.inl (Or.inr ⟨hxA, by omega, h2⟩)
              · exact Or.inr ⟨hxA, by omega, by omega⟩
          · rintro ((⟨hxA, h1⟩ | ⟨hxA, _, h2⟩) | ⟨hxA, _, h3⟩) <;> exact ⟨hxA, by omega⟩
        have hd1 : Disjoint (A ∩ akS n k) (A ∩ akM n k) := by
          rw [disjoint_left]; intro x h1 h2
          simp only [mem_inter, akS, akM, mem_filter, mem_univ, true_and] at h1 h2; omega
        have hd2 : Disjoint (A ∩ akS n k ∪ A ∩ akM n k) (A ∩ akP n k) := by
          rw [disjoint_left]; intro x h1 h2
          simp only [mem_union, mem_inter, akS, akM, akP, mem_filter, mem_univ, true_and] at h1 h2
          rcases h1 with h1 | h1 <;> omega
        rw [heq, card_union_of_disjoint hd2, card_union_of_disjoint hd1] at hfr; omega
    obtain ⟨i, hi, heq⟩ :=
      ak_profile_exists_range10 hk (hAsz.symm.trans hsum) hs_le hm_le hp_le hcond
    exact mem_image.mpr ⟨i, hi, heq.symm⟩
  have hfib := card_eq_sum_card_fiberwise (f := prof) (s := ℒ)
    (t := (range 10).image (akTuple k)) hmaps
  rw [sum_image (akTuple_injOn hk)] at hfib
  have hcard_f (s m p z : ℕ) : #{A ∈ ℒ | prof A = (s, m, p, z)} = #(akBlock n k ℒ s m p z) :=
    congrArg card (filter_congr fun A _ ↦ by simp only [prof, Prod.mk.injEq])
  simpa only [sum_range_succ, sum_range_zero, zero_add, akTuple, hcard_f] using hfib

private lemma inter_insert_erase_of_notMem {α : Type*} [DecidableEq α]
    {A X : Finset α} {p z : α} (hpX : p ∉ X) (hzX : z ∉ X) :
    insert p (A.erase z) ∩ X = A ∩ X := by
  ext x; simp only [mem_inter, mem_insert, mem_erase]
  refine ⟨?_, fun ⟨hxA, hxX⟩ ↦ ⟨Or.inr ⟨fun h ↦ hzX (h ▸ hxX), hxA⟩, hxX⟩⟩
  rintro ⟨rfl | ⟨_, hxA⟩, hxX⟩
  · exact (hpX hxX).elim
  · exact ⟨hxA, hxX⟩

private lemma ak_b2_b3_empty_of_b1_empty {n k : ℕ} (hk : 3 ≤ k) (h2k : 2 * k ≤ n)
    {ℒ : Finset (Finset (Fin n))} (hlc : IsLeftCompressed ℒ)
    (hb1 : akBlock n k ℒ (k - 2) 0 2 0 = ∅) :
    akBlock n k ℒ (k - 2) 0 1 1 = ∅ ∧ akBlock n k ℒ (k - 2) 0 0 2 = ∅ := by
  have hshift_step : ∀ {A : Finset (Fin n)} {p z : ℕ},
      A ∈ akBlock n k ℒ (k - 2) 0 p z → 1 ≤ z → p < 2 →
      ∃ B ∈ akBlock n k ℒ (k - 2) 0 (p + 1) (z - 1), True := by
    intro A p z hA hz1 hp2
    obtain ⟨hAℒ, hS, hM, hP, hQ⟩ := mem_filter.mp hA
    have hsdP : 0 < #(akP n k \ (A ∩ akP n k)) := by
      rw [card_sdiff_of_subset inter_subset_right, card_akP hk h2k, hP]; omega
    obtain ⟨elP, helP⟩ := card_pos.mp hsdP
    obtain ⟨elQ, helQ⟩ := card_pos.mp (by omega : 0 < #(A ∩ akQ n k))
    have helPP : elP ∈ akP n k := (mem_sdiff.mp helP).1
    have helPA : elP ∉ A := fun h ↦ (mem_sdiff.mp helP).2 (mem_inter.mpr ⟨h, helPP⟩)
    have helQA : elQ ∈ A := (mem_inter.mp helQ).1
    have helQQ : elQ ∈ akQ n k := (mem_inter.mp helQ).2
    have hvalPQ : k ≤ elP.val ∧ elP.val < k + 2 ∧ k + 2 ≤ elQ.val := by
      simp only [akP, akQ, mem_filter, mem_univ, true_and] at helPP helQQ
      exact ⟨helPP.1, helPP.2, helQQ⟩
    have hltPQ : elP < elQ := Fin.lt_def.mpr (by omega)
    have hmem : insert elP (A.erase elQ) ∈ ℒ := hlc.insert_erase_mem hltPQ hAℒ helQA helPA
    have hnsP : elP ∉ akS n k := by simp only [akS, mem_filter, mem_univ, true_and]; omega
    have hnmP : elP ∉ akM n k := by simp only [akM, mem_filter, mem_univ, true_and]; omega
    have hnsQ : elQ ∉ akS n k := by simp only [akS, mem_filter, mem_univ, true_and]; omega
    have hnmQ : elQ ∉ akM n k := by simp only [akM, mem_filter, mem_univ, true_and]; omega
    have hnpQ : elQ ∉ akP n k := by simp only [akP, mem_filter, mem_univ, true_and]; omega
    have hnqP : elP ∉ akQ n k := by simp only [akQ, mem_filter, mem_univ, true_and]; omega
    have hP' : insert elP (A.erase elQ) ∩ akP n k = insert elP (A ∩ akP n k) := by
      ext x; simp only [mem_inter, mem_insert, mem_erase]
      constructor
      · rintro ⟨rfl | ⟨_, hxA⟩, hxP⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hxA, hxP⟩
      · rintro (rfl | ⟨hxA, hxP⟩)
        · exact ⟨Or.inl rfl, helPP⟩
        · exact ⟨Or.inr ⟨fun h ↦ hnpQ (h ▸ hxP), hxA⟩, hxP⟩
    have hQ' : insert elP (A.erase elQ) ∩ akQ n k = (A ∩ akQ n k).erase elQ := by
      ext x; simp only [mem_inter, mem_insert, mem_erase]
      constructor
      · rintro ⟨rfl | ⟨hxq, hxA⟩, hxQ⟩
        · exact (hnqP hxQ).elim
        · exact ⟨hxq, hxA, hxQ⟩
      · rintro ⟨hxq, hxA, hxQ⟩
        exact ⟨Or.inr ⟨hxq, hxA⟩, hxQ⟩
    refine ⟨insert elP (A.erase elQ), mem_filter.mpr ⟨hmem, ?_, ?_, ?_, ?_⟩, trivial⟩
    · rw [inter_insert_erase_of_notMem hnsP hnsQ, hS]
    · rw [inter_insert_erase_of_notMem hnmP hnmQ, hM]
    · rw [hP', card_insert_of_notMem (fun h ↦ helPA (mem_inter.mp h).1), hP]
    · rw [hQ', card_erase_of_mem helQ, hQ]
  have hb2 : akBlock n k ℒ (k - 2) 0 1 1 = ∅ := eq_empty_iff_forall_notMem.mpr fun A hA ↦ by
    obtain ⟨B, hB, -⟩ := hshift_step hA (by omega) (by omega)
    rw [hb1] at hB; exact notMem_empty _ hB
  refine ⟨hb2, eq_empty_iff_forall_notMem.mpr fun A hA ↦ ?_⟩
  obtain ⟨B, hB, -⟩ := hshift_step hA (by omega) (by omega)
  rw [hb2] at hB; exact notMem_empty _ hB

private lemma ak_cross_empty {n k : ℕ} {ℒ : Finset (Finset (Fin n))}
    (ht : (ℒ : Set (Finset (Fin n))).IsTIntersecting (k - 2))
    {s₁ m₁ p₁ z₁ s₂ m₂ p₂ z₂ : ℕ}
    (hlt : min s₁ s₂ + min m₁ m₂ + min p₁ p₂ + min z₁ z₂ < k - 2)
    (hne : (akBlock n k ℒ s₁ m₁ p₁ z₁).Nonempty) :
    akBlock n k ℒ s₂ m₂ p₂ z₂ = ∅ := by
  obtain ⟨A, hA⟩ := hne
  obtain ⟨hAℒ, hS₁, hM₁, hP₁, hQ₁⟩ := mem_filter.mp hA
  refine eq_empty_iff_forall_notMem.mpr fun B hB ↦ ?_
  obtain ⟨hBℒ, hS₂, hM₂, hP₂, hQ₂⟩ := mem_filter.mp hB
  have hinter := ht hAℒ hBℒ
  rw [ak_card_inter_eq_sum_four (n := n) (k := k) A B] at hinter
  have cS : #((A ∩ akS n k) ∩ (B ∩ akS n k)) ≤ min s₁ s₂ :=
    le_min ((card_le_card inter_subset_left).trans_eq hS₁)
      ((card_le_card inter_subset_right).trans_eq hS₂)
  have cM : #((A ∩ akM n k) ∩ (B ∩ akM n k)) ≤ min m₁ m₂ :=
    le_min ((card_le_card inter_subset_left).trans_eq hM₁)
      ((card_le_card inter_subset_right).trans_eq hM₂)
  have cP : #((A ∩ akP n k) ∩ (B ∩ akP n k)) ≤ min p₁ p₂ :=
    le_min ((card_le_card inter_subset_left).trans_eq hP₁)
      ((card_le_card inter_subset_right).trans_eq hP₂)
  have cQ : #((A ∩ akQ n k) ∩ (B ∩ akQ n k)) ≤ min z₁ z₂ :=
    le_min ((card_le_card inter_subset_left).trans_eq hQ₁)
      ((card_le_card inter_subset_right).trans_eq hQ₂)
  omega

private lemma ak_same_m_of_a2_d1 {n k : ℕ} (hk : 3 ≤ k) {ℒ : Finset (Finset (Fin n))}
    (ht : (ℒ : Set (Finset (Fin n))).IsTIntersecting (k - 2))
    {A B : Finset (Fin n)} (hA : A ∈ akBlock n k ℒ (k - 2) 1 0 1)
    (hB : B ∈ akBlock n k ℒ (k - 3) 1 2 0) :
    A ∩ akM n k = B ∩ akM n k := by
  obtain ⟨hAℒ, _, hM₁, hP₁, _⟩ := mem_filter.mp hA
  obtain ⟨hBℒ, hS₂, hM₂, _, hQ₂⟩ := mem_filter.mp hB
  have hinter := ht hAℒ hBℒ
  rw [ak_card_inter_eq_sum_four (n := n) (k := k) A B] at hinter
  have cS : #((A ∩ akS n k) ∩ (B ∩ akS n k)) ≤ k - 3 :=
    (card_le_card inter_subset_right).trans_eq hS₂
  have cP : #((A ∩ akP n k) ∩ (B ∩ akP n k)) = 0 :=
    Nat.eq_zero_of_le_zero ((card_le_card inter_subset_left).trans_eq hP₁)
  have cQ : #((A ∩ akQ n k) ∩ (B ∩ akQ n k)) = 0 :=
    Nat.eq_zero_of_le_zero ((card_le_card inter_subset_right).trans_eq hQ₂)
  have cM : 1 ≤ #((A ∩ akM n k) ∩ (B ∩ akM n k)) := by omega
  have h1 : (A ∩ akM n k) ∩ (B ∩ akM n k) = A ∩ akM n k :=
    eq_of_subset_of_card_le inter_subset_left (by omega)
  have h2 : (A ∩ akM n k) ∩ (B ∩ akM n k) = B ∩ akM n k :=
    eq_of_subset_of_card_le inter_subset_right (by omega)
  exact h1.symm.trans h2

private lemma ak_same_p_of_b2_c1 {n k : ℕ} (hk : 3 ≤ k) {ℒ : Finset (Finset (Fin n))}
    (ht : (ℒ : Set (Finset (Fin n))).IsTIntersecting (k - 2))
    {A B : Finset (Fin n)} (hA : A ∈ akBlock n k ℒ (k - 2) 0 1 1)
    (hB : B ∈ akBlock n k ℒ (k - 3) 2 1 0) :
    A ∩ akP n k = B ∩ akP n k := by
  obtain ⟨hAℒ, _, hM₁, hP₁, _⟩ := mem_filter.mp hA
  obtain ⟨hBℒ, hS₂, _, hP₂, hQ₂⟩ := mem_filter.mp hB
  have hinter := ht hAℒ hBℒ
  rw [ak_card_inter_eq_sum_four (n := n) (k := k) A B] at hinter
  have cS : #((A ∩ akS n k) ∩ (B ∩ akS n k)) ≤ k - 3 :=
    (card_le_card inter_subset_right).trans_eq hS₂
  have cM : #((A ∩ akM n k) ∩ (B ∩ akM n k)) = 0 :=
    Nat.eq_zero_of_le_zero ((card_le_card inter_subset_left).trans_eq hM₁)
  have cQ : #((A ∩ akQ n k) ∩ (B ∩ akQ n k)) = 0 :=
    Nat.eq_zero_of_le_zero ((card_le_card inter_subset_right).trans_eq hQ₂)
  have cP : 1 ≤ #((A ∩ akP n k) ∩ (B ∩ akP n k)) := by omega
  have h1 : (A ∩ akP n k) ∩ (B ∩ akP n k) = A ∩ akP n k :=
    eq_of_subset_of_card_le inter_subset_left (by omega)
  have h2 : (A ∩ akP n k) ∩ (B ∩ akP n k) = B ∩ akP n k :=
    eq_of_subset_of_card_le inter_subset_right (by omega)
  exact h1.symm.trans h2

private lemma ak_same_s_of_c2_d1 {n k : ℕ} (hk : 3 ≤ k) {ℒ : Finset (Finset (Fin n))}
    (ht : (ℒ : Set (Finset (Fin n))).IsTIntersecting (k - 2))
    {A B : Finset (Fin n)} (hA : A ∈ akBlock n k ℒ (k - 3) 2 0 1)
    (hB : B ∈ akBlock n k ℒ (k - 3) 1 2 0) :
    A ∩ akS n k = B ∩ akS n k := by
  obtain ⟨hAℒ, hS₁, _, hP₁, _⟩ := mem_filter.mp hA
  obtain ⟨hBℒ, hS₂, hM₂, _, hQ₂⟩ := mem_filter.mp hB
  have hinter := ht hAℒ hBℒ
  rw [ak_card_inter_eq_sum_four (n := n) (k := k) A B] at hinter
  have cM : #((A ∩ akM n k) ∩ (B ∩ akM n k)) ≤ 1 :=
    (card_le_card inter_subset_right).trans_eq hM₂
  have cP : #((A ∩ akP n k) ∩ (B ∩ akP n k)) = 0 :=
    Nat.eq_zero_of_le_zero ((card_le_card inter_subset_left).trans_eq hP₁)
  have cQ : #((A ∩ akQ n k) ∩ (B ∩ akQ n k)) = 0 :=
    Nat.eq_zero_of_le_zero ((card_le_card inter_subset_right).trans_eq hQ₂)
  have cS : k - 3 ≤ #((A ∩ akS n k) ∩ (B ∩ akS n k)) := by omega
  have h1 : (A ∩ akS n k) ∩ (B ∩ akS n k) = A ∩ akS n k :=
    eq_of_subset_of_card_le inter_subset_left (by omega)
  have h2 : (A ∩ akS n k) ∩ (B ∩ akS n k) = B ∩ akS n k :=
    eq_of_subset_of_card_le inter_subset_right (by omega)
  exact h1.symm.trans h2

private lemma ak_card_a2_le_q_of_d1 {n k : ℕ} (hk : 3 ≤ k) (h2k : 2 * k ≤ n)
    {ℒ : Finset (Finset (Fin n))} (ht : (ℒ : Set (Finset (Fin n))).IsTIntersecting (k - 2))
    {B₀ : Finset (Fin n)} (hB₀ : B₀ ∈ akBlock n k ℒ (k - 3) 1 2 0) :
    #(akBlock n k ℒ (k - 2) 1 0 1) ≤ n - (k + 2) := by
  have h := card_le_prod_of_parts (n := n) (k := k) (ℱ := akBlock n k ℒ (k - 2) 1 0 1)
    (ℱS := {akS n k}) (ℱM := {B₀ ∩ akM n k}) (ℱP := {∅}) (ℱQ := (akQ n k).powersetCard 1)
    (fun A hA ↦ mem_singleton.mpr (inter_eq_self_of_card
      ((mem_filter.mp hA).2.1.trans (card_akS h2k).symm)))
    (fun A hA ↦ mem_singleton.mpr (ak_same_m_of_a2_d1 hk ht hA hB₀))
    (fun A hA ↦ mem_singleton.mpr (card_eq_zero_of_inter_eq_zero (mem_filter.mp hA).2.2.2.1))
    (fun A hA ↦ mem_powersetCard.mpr ⟨inter_subset_right, (mem_filter.mp hA).2.2.2.2⟩)
  simpa only [card_singleton, card_powersetCard, card_akQ, Nat.choose_one_right,
    one_mul] using h

private lemma ak_card_d1_le_a_of_a2 {n k : ℕ} (hk : 3 ≤ k) (h2k : 2 * k ≤ n)
    {ℒ : Finset (Finset (Fin n))} (ht : (ℒ : Set (Finset (Fin n))).IsTIntersecting (k - 2))
    {A₀ : Finset (Fin n)} (hA₀ : A₀ ∈ akBlock n k ℒ (k - 2) 1 0 1) :
    #(akBlock n k ℒ (k - 3) 1 2 0) ≤ k - 2 := by
  have h := card_le_prod_of_parts (n := n) (k := k) (ℱ := akBlock n k ℒ (k - 3) 1 2 0)
    (ℱS := (akS n k).powersetCard (k - 3)) (ℱM := {A₀ ∩ akM n k}) (ℱP := {akP n k}) (ℱQ := {∅})
    (fun B hB ↦ mem_powersetCard.mpr ⟨inter_subset_right, (mem_filter.mp hB).2.1⟩)
    (fun B hB ↦ mem_singleton.mpr (ak_same_m_of_a2_d1 hk ht hA₀ hB).symm)
    (fun B hB ↦ mem_singleton.mpr (inter_eq_self_of_card
      ((mem_filter.mp hB).2.2.2.1.trans (card_akP hk h2k).symm)))
    (fun B hB ↦ mem_singleton.mpr (card_eq_zero_of_inter_eq_zero (mem_filter.mp hB).2.2.2.2))
  rw [card_powersetCard, card_akS h2k, ← Nat.choose_symm (by omega : k - 3 ≤ k - 2),
    show k - 2 - (k - 3) = 1 by omega, Nat.choose_one_right] at h
  simpa only [card_singleton, mul_one] using h

private lemma ak_card_c2_le_q_of_same_s {n k : ℕ} (hk : 3 ≤ k) (h2k : 2 * k ≤ n)
    {ℒ : Finset (Finset (Fin n))} {S₀ : Finset (Fin n)}
    (hsame : ∀ Y ∈ akBlock n k ℒ (k - 3) 2 0 1, Y ∩ akS n k = S₀) :
    #(akBlock n k ℒ (k - 3) 2 0 1) ≤ n - (k + 2) := by
  have h := card_le_prod_of_parts (n := n) (k := k) (ℱ := akBlock n k ℒ (k - 3) 2 0 1)
    (ℱS := {S₀}) (ℱM := {akM n k}) (ℱP := {∅}) (ℱQ := (akQ n k).powersetCard 1)
    (fun Y hY ↦ mem_singleton.mpr (hsame Y hY))
    (fun Y hY ↦ mem_singleton.mpr (inter_eq_self_of_card
      ((mem_filter.mp hY).2.2.1.trans (card_akM hk h2k).symm)))
    (fun Y hY ↦ mem_singleton.mpr (card_eq_zero_of_inter_eq_zero (mem_filter.mp hY).2.2.2.1))
    (fun Y hY ↦ mem_powersetCard.mpr ⟨inter_subset_right, (mem_filter.mp hY).2.2.2.2⟩)
  simpa only [card_singleton, card_powersetCard, card_akQ, Nat.choose_one_right,
    one_mul] using h

private lemma ak_card_a2_add_d1_le {n k : ℕ} (hk : 3 ≤ k) (h2k : 2 * k ≤ n)
    {ℒ : Finset (Finset (Fin n))}
    (ht : (ℒ : Set (Finset (Fin n))).IsTIntersecting (k - 2)) :
    #(akBlock n k ℒ (k - 2) 1 0 1) + #(akBlock n k ℒ (k - 3) 1 2 0) ≤ 2 * (n - (k + 2)) := by
  by_cases hd1 : akBlock n k ℒ (k - 3) 1 2 0 = ∅
  · rw [hd1, card_empty, add_zero]
    simpa [Nat.choose_self, Nat.choose_one_right, Nat.choose_zero_right] using
      card_akBlock_le hk h2k ℒ (k - 2) 1 0 1
  by_cases ha2 : akBlock n k ℒ (k - 2) 1 0 1 = ∅
  · rw [ha2, card_empty, zero_add]
    have h := card_akBlock_le hk h2k ℒ (k - 3) 1 2 0
    rw [← Nat.choose_symm (by omega : k - 3 ≤ k - 2), show k - 2 - (k - 3) = 1 by omega,
      Nat.choose_one_right] at h
    simp only [Nat.choose_one_right, Nat.choose_self, Nat.choose_zero_right, mul_one] at h; omega
  obtain ⟨A₀, hA₀⟩ := ne_empty_iff_nonempty.mp ha2
  obtain ⟨B₀, hB₀⟩ := ne_empty_iff_nonempty.mp hd1
  have h1 := ak_card_a2_le_q_of_d1 hk h2k ht hB₀
  have h2 := ak_card_d1_le_a_of_a2 hk h2k ht hA₀
  omega

private lemma ak_card_b2_add_c1_le {n k : ℕ} (hk : 3 ≤ k) (h2k : 2 * k ≤ n)
    {ℒ : Finset (Finset (Fin n))}
    (ht : (ℒ : Set (Finset (Fin n))).IsTIntersecting (k - 2)) :
    #(akBlock n k ℒ (k - 2) 0 1 1) + #(akBlock n k ℒ (k - 3) 2 1 0) ≤ 2 * (n - (k + 2)) := by
  set a := k - 2
  set q := n - (k + 2)
  have haq : a ≤ q := by omega
  by_cases hc1 : akBlock n k ℒ (k - 3) 2 1 0 = ∅
  · rw [hc1, card_empty, add_zero]
    simpa [Nat.choose_self, Nat.choose_one_right, Nat.choose_zero_right] using
      card_akBlock_le hk h2k ℒ (k - 2) 0 1 1
  by_cases hb2 : akBlock n k ℒ (k - 2) 0 1 1 = ∅
  · rw [hb2, card_empty, zero_add]
    have h := card_akBlock_le hk h2k ℒ (k - 3) 2 1 0
    rw [← Nat.choose_symm (by omega : k - 3 ≤ k - 2), show k - 2 - (k - 3) = 1 by omega,
      Nat.choose_one_right] at h
    simp only [Nat.choose_one_right, Nat.choose_self, Nat.choose_zero_right, mul_one] at h; omega
  obtain ⟨A₀, hA₀⟩ := ne_empty_iff_nonempty.mp hb2
  obtain ⟨B₀, hB₀⟩ := ne_empty_iff_nonempty.mp hc1
  have hle_b2 : #(akBlock n k ℒ (k - 2) 0 1 1) ≤ q := by
    have h := card_le_prod_of_parts (n := n) (k := k) (ℱ := akBlock n k ℒ (k - 2) 0 1 1)
      (ℱS := {akS n k}) (ℱM := {∅}) (ℱP := {B₀ ∩ akP n k}) (ℱQ := (akQ n k).powersetCard 1)
      (fun A hA ↦ mem_singleton.mpr (inter_eq_self_of_card
        ((mem_filter.mp hA).2.1.trans (card_akS h2k).symm)))
      (fun A hA ↦ mem_singleton.mpr (card_eq_zero_of_inter_eq_zero (mem_filter.mp hA).2.2.1))
      (fun A hA ↦ mem_singleton.mpr (ak_same_p_of_b2_c1 hk ht hA hB₀))
      (fun A hA ↦ mem_powersetCard.mpr ⟨inter_subset_right, (mem_filter.mp hA).2.2.2.2⟩)
    simpa only [card_singleton, card_powersetCard, card_akQ, Nat.choose_one_right,
      one_mul] using h
  have hle_c1 : #(akBlock n k ℒ (k - 3) 2 1 0) ≤ a := by
    have h := card_le_prod_of_parts (n := n) (k := k) (ℱ := akBlock n k ℒ (k - 3) 2 1 0)
      (ℱS := (akS n k).powersetCard (k - 3)) (ℱM := {akM n k}) (ℱP := {A₀ ∩ akP n k}) (ℱQ := {∅})
      (fun B hB ↦ mem_powersetCard.mpr ⟨inter_subset_right, (mem_filter.mp hB).2.1⟩)
      (fun B hB ↦ mem_singleton.mpr (inter_eq_self_of_card
        ((mem_filter.mp hB).2.2.1.trans (card_akM hk h2k).symm)))
      (fun B hB ↦ mem_singleton.mpr (ak_same_p_of_b2_c1 hk ht hA₀ hB).symm)
      (fun B hB ↦ mem_singleton.mpr (card_eq_zero_of_inter_eq_zero (mem_filter.mp hB).2.2.2.2))
    rw [card_powersetCard, card_akS h2k, ← Nat.choose_symm (by omega : k - 3 ≤ k - 2),
      show k - 2 - (k - 3) = 1 by omega, Nat.choose_one_right] at h
    simpa only [card_singleton, mul_one] using h
  exact (Nat.add_le_add hle_b2 hle_c1).trans (by omega)

private lemma choose_two_mul_two (m : ℕ) : m.choose 2 * 2 = m * (m - 1) := by
  rw [Nat.choose_two_right, Nat.div_mul_cancel]
  exact Nat.even_mul_pred_self m |>.two_dvd

private lemma choose_two_add_four (m : ℕ) : (m + 4).choose 2 = 6 + 4 * m + m.choose 2 := by
  have h1 : (m + 4).choose 2 * 2 = (m + 4) * (m + 3) := by
    rw [choose_two_mul_two (m + 4), show m + 4 - 1 = m + 3 by omega]
  have h2 := choose_two_mul_two m
  cases m with
  | zero => decide
  | succ m =>
    have : (m + 1 + 4).choose 2 * 2 = (6 + 4 * (m + 1) + (m + 1).choose 2) * 2 := by
      rw [h1, Nat.add_mul]
      calc (m + 1) * (m + 1 + 3) + 4 * (m + 1 + 3)
          = (m + 1) * m + (m + 1) * 4 + 4 * (m + 1) + 12 := by ring
        _ = (m + 1).choose 2 * 2 + (m + 1) * 4 + 4 * (m + 1) + 12 := by
          rw [h2]; simp only [Nat.add_sub_cancel]
        _ = (6 + 4 * (m + 1) + (m + 1).choose 2) * 2 := by ring
    omega

private lemma card_akBlock_a0_le {n k : ℕ} (hk : 3 ≤ k) (h2k : 2 * k ≤ n)
    (ℒ : Finset (Finset (Fin n))) : #(akBlock n k ℒ (k - 2) 2 0 0) ≤ 1 := by
  simpa [Nat.choose_self, Nat.choose_zero_right] using card_akBlock_le hk h2k ℒ (k - 2) 2 0 0

private lemma card_akBlock_a1_le {n k : ℕ} (hk : 3 ≤ k) (h2k : 2 * k ≤ n)
    (ℒ : Finset (Finset (Fin n))) : #(akBlock n k ℒ (k - 2) 1 1 0) ≤ 4 := by
  simpa [Nat.choose_self, Nat.choose_one_right, Nat.choose_zero_right] using
    card_akBlock_le hk h2k ℒ (k - 2) 1 1 0

private lemma card_akBlock_a2_le {n k : ℕ} (hk : 3 ≤ k) (h2k : 2 * k ≤ n)
    (ℒ : Finset (Finset (Fin n))) : #(akBlock n k ℒ (k - 2) 1 0 1) ≤ 2 * (n - (k + 2)) := by
  simpa [Nat.choose_self, Nat.choose_one_right, Nat.choose_zero_right] using
    card_akBlock_le hk h2k ℒ (k - 2) 1 0 1

private lemma card_akBlock_b1_le {n k : ℕ} (hk : 3 ≤ k) (h2k : 2 * k ≤ n)
    (ℒ : Finset (Finset (Fin n))) : #(akBlock n k ℒ (k - 2) 0 2 0) ≤ 1 := by
  simpa [Nat.choose_self, Nat.choose_zero_right] using card_akBlock_le hk h2k ℒ (k - 2) 0 2 0

private lemma card_akBlock_b2_le {n k : ℕ} (hk : 3 ≤ k) (h2k : 2 * k ≤ n)
    (ℒ : Finset (Finset (Fin n))) : #(akBlock n k ℒ (k - 2) 0 1 1) ≤ 2 * (n - (k + 2)) := by
  simpa [Nat.choose_self, Nat.choose_one_right, Nat.choose_zero_right] using
    card_akBlock_le hk h2k ℒ (k - 2) 0 1 1

private lemma card_akBlock_b3_le {n k : ℕ} (hk : 3 ≤ k) (h2k : 2 * k ≤ n)
    (ℒ : Finset (Finset (Fin n))) : #(akBlock n k ℒ (k - 2) 0 0 2) ≤ (n - (k + 2)).choose 2 := by
  simpa [Nat.choose_self, Nat.choose_zero_right] using card_akBlock_le hk h2k ℒ (k - 2) 0 0 2

private lemma choose_sub_two_sub_three {k : ℕ} (hk : 3 ≤ k) : (k - 2).choose (k - 3) = k - 2 := by
  rw [← Nat.choose_symm (by omega : k - 3 ≤ k - 2), show k - 2 - (k - 3) = 1 by omega,
    Nat.choose_one_right]

private lemma card_akBlock_c1_le {n k : ℕ} (hk : 3 ≤ k) (h2k : 2 * k ≤ n)
    (ℒ : Finset (Finset (Fin n))) : #(akBlock n k ℒ (k - 3) 2 1 0) ≤ 2 * (k - 2) := by
  have h := card_akBlock_le hk h2k ℒ (k - 3) 2 1 0
  rw [choose_sub_two_sub_three hk] at h
  simp only [Nat.choose_self, Nat.choose_one_right, Nat.choose_zero_right, mul_one] at h; omega

private lemma card_akBlock_c2_le {n k : ℕ} (hk : 3 ≤ k) (h2k : 2 * k ≤ n)
    (ℒ : Finset (Finset (Fin n))) : #(akBlock n k ℒ (k - 3) 2 0 1) ≤ (k - 2) * (n - (k + 2)) := by
  have h := card_akBlock_le hk h2k ℒ (k - 3) 2 0 1
  rw [choose_sub_two_sub_three hk] at h
  simpa only [Nat.choose_self, Nat.choose_one_right, Nat.choose_zero_right, mul_one] using h

private lemma card_akBlock_d1_le {n k : ℕ} (hk : 3 ≤ k) (h2k : 2 * k ≤ n)
    (ℒ : Finset (Finset (Fin n))) : #(akBlock n k ℒ (k - 3) 1 2 0) ≤ 2 * (k - 2) := by
  have h := card_akBlock_le hk h2k ℒ (k - 3) 1 2 0
  rw [choose_sub_two_sub_three hk] at h
  simp only [Nat.choose_self, Nat.choose_one_right, Nat.choose_zero_right, mul_one] at h; omega

private lemma card_akBlock_d2_le {n k : ℕ} (hk : 4 ≤ k) (h2k : 2 * k ≤ n)
    (ℒ : Finset (Finset (Fin n))) : #(akBlock n k ℒ (k - 4) 2 2 0) ≤ (k - 2).choose 2 := by
  have h := card_akBlock_le (by omega) h2k ℒ (k - 4) 2 2 0
  rw [← Nat.choose_symm (by omega : k - 4 ≤ k - 2), show k - 2 - (k - 4) = 2 by omega] at h
  simpa only [Nat.choose_self, Nat.choose_zero_right, mul_one] using h

private lemma ak_four_le_of_d2_nonempty {n k : ℕ} {ℒ : Finset (Finset (Fin n))}
    (hsz : (ℒ : Set (Finset (Fin n))).Sized k) {X : Finset (Fin n)}
    (hX : X ∈ akBlock n k ℒ (k - 4) 2 2 0) : 4 ≤ k := by
  have hX_sz : #X = k := hsz (mem_filter.mp hX).1
  obtain ⟨-, hS, hM, hP, hQ⟩ := mem_filter.mp hX
  have hX_sum := ak_card_eq_sum_four (n := n) (k := k) X
  omega

private lemma ak_case_b1_empty {n k : ℕ} (hk : 3 ≤ k) (h2k : 2 * k ≤ n)
    {ℒ : Finset (Finset (Fin n))} (hlc : IsLeftCompressed ℒ)
    (hsz : (ℒ : Set (Finset (Fin n))).Sized k)
    (ht : (ℒ : Set (Finset (Fin n))).IsTIntersecting (k - 2))
    (hb1 : akBlock n k ℒ (k - 2) 0 2 0 = ∅) :
    #ℒ ≤ max (1 + k * (n - k)) ((k + 2).choose 2) := by
  set a := k - 2
  set q := n - (k + 2)
  have ha_pos : 1 ≤ a := by omega
  have haq : a ≤ q := by omega
  have hsum := ak_blocks_sum_eq hk h2k hlc hsz ht
  obtain ⟨hb2, hb3⟩ := ak_b2_b3_empty_of_b1_empty hk h2k hlc hb1
  rw [hb1, hb2, hb3, card_empty] at hsum
  have hA0 := card_akBlock_a0_le hk h2k ℒ
  have hA1 := card_akBlock_a1_le hk h2k ℒ
  have hA2 : #(akBlock n k ℒ (k - 2) 1 0 1) ≤ 2 * q := card_akBlock_a2_le hk h2k ℒ
  have hC1 : #(akBlock n k ℒ (k - 3) 2 1 0) ≤ 2 * a := card_akBlock_c1_le hk h2k ℒ
  have hC2 : #(akBlock n k ℒ (k - 3) 2 0 1) ≤ a * q := card_akBlock_c2_le hk h2k ℒ
  have hD1 : #(akBlock n k ℒ (k - 3) 1 2 0) ≤ 2 * a := card_akBlock_d1_le hk h2k ℒ
  have hF1 : 1 + k * (n - k) = 5 + 2 * q + 2 * a + a * q := by
    have hk_eq : k = a + 2 := by omega
    have hnk_eq : n - k = q + 2 := by omega
    rw [hnk_eq, hk_eq]; ring
  have hF2 : (k + 2).choose 2 = 6 + 4 * a + a.choose 2 := by
    rw [show k + 2 = a + 4 by omega, choose_two_add_four]
  by_cases hd2 : (akBlock n k ℒ (k - 4) 2 2 0).Nonempty
  · obtain ⟨X, hX⟩ := hd2
    have hk4 : 4 ≤ k := ak_four_le_of_d2_nonempty hsz hX
    have ha2_ge : 2 ≤ a := by omega
    have hD2 : #(akBlock n k ℒ (k - 4) 2 2 0) ≤ a.choose 2 := card_akBlock_d2_le hk4 h2k ℒ
    have hA2_e : akBlock n k ℒ (k - 2) 1 0 1 = ∅ := ak_cross_empty ht (by omega) ⟨X, hX⟩
    rw [hA2_e, card_empty] at hsum
    by_cases hc2 : akBlock n k ℒ (k - 3) 2 0 1 = ∅
    · rw [hc2, card_empty] at hsum
      refine le_trans ?_ (le_max_right _ _)
      rw [hF2]; omega
    · obtain ⟨Y₀, hY₀⟩ := ne_empty_iff_nonempty.mp hc2
      have hC2_sub : #(akBlock n k ℒ (k - 3) 2 0 1) ≤ 2 * q := by
        by_cases ha_eq2 : a = 2
        · rw [ha_eq2] at hC2; exact hC2
        have ha3 : 3 ≤ a := by omega
        have hsdX : #(akS n k \ (X ∩ akS n k)) = 2 := by
          rw [card_sdiff_of_subset inter_subset_right, card_akS h2k, (mem_filter.mp hX).2.1]; omega
        let ℱS : Finset (Finset (Fin n)) := (akS n k \ (X ∩ akS n k)).image (akS n k).erase
        have hℱS_le : #ℱS ≤ 2 := card_image_le.trans_eq hsdX
        have h := card_le_prod_of_parts (n := n) (k := k) (ℱ := akBlock n k ℒ (k - 3) 2 0 1)
          (ℱS := ℱS) (ℱM := {akM n k}) (ℱP := {∅}) (ℱQ := (akQ n k).powersetCard 1)
          (fun Y hY ↦ by
            obtain ⟨i, hiS, hi_eq⟩ := exists_unique_erase_of_card_sub_one
              (by rw [card_akS h2k]; exact (mem_filter.mp hY).2.1) (by rw [card_akS h2k]; omega)
            have hi_notX : i ∉ X ∩ akS n k := by
              intro hiX
              have hinter := ht (mem_filter.mp hX).1 (mem_filter.mp hY).1
              rw [ak_card_inter_eq_sum_four (n := n) (k := k) X Y] at hinter
              have hsub_s : (X ∩ akS n k) ∩ (Y ∩ akS n k) ⊆ (X ∩ akS n k).erase i := fun w hw ↦
                mem_erase.mpr ⟨fun hwi ↦ by
                  have := (mem_inter.mp hw).2; rw [hi_eq, hwi] at this
                  exact notMem_erase i _ this, (mem_inter.mp hw).1⟩
              have cS : #((X ∩ akS n k) ∩ (Y ∩ akS n k)) ≤ k - 5 := by
                have := (card_le_card hsub_s).trans_eq (card_erase_of_mem hiX)
                rw [(mem_filter.mp hX).2.1] at this; omega
              have cM : #((X ∩ akM n k) ∩ (Y ∩ akM n k)) ≤ 2 :=
                (card_le_card inter_subset_left).trans_eq (mem_filter.mp hX).2.2.1
              have cP : #((X ∩ akP n k) ∩ (Y ∩ akP n k)) = 0 :=
                Nat.eq_zero_of_le_zero
                  ((card_le_card inter_subset_right).trans_eq (mem_filter.mp hY).2.2.2.1)
              have cQ : #((X ∩ akQ n k) ∩ (Y ∩ akQ n k)) = 0 :=
                Nat.eq_zero_of_le_zero
                  ((card_le_card inter_subset_left).trans_eq (mem_filter.mp hX).2.2.2.2)
              omega
            exact mem_image.mpr ⟨i, mem_sdiff.mpr ⟨hiS, hi_notX⟩, hi_eq.symm⟩)
          (fun Y hY ↦ mem_singleton.mpr (inter_eq_self_of_card
            ((mem_filter.mp hY).2.2.1.trans (card_akM hk h2k).symm)))
          (fun Y hY ↦ mem_singleton.mpr (card_eq_zero_of_inter_eq_zero (mem_filter.mp hY).2.2.2.1))
          (fun Y hY ↦ mem_powersetCard.mpr ⟨inter_subset_right, (mem_filter.mp hY).2.2.2.2⟩)
        simp only [card_singleton, card_powersetCard, card_akQ, Nat.choose_one_right,
          mul_one] at h
        exact h.trans (Nat.mul_le_mul_right q hℱS_le)
      have hch_le_aq : a.choose 2 ≤ a * q := by
        have h1 := choose_two_mul_two a
        have h2 : a * (a - 1) ≤ a * q := Nat.mul_le_mul_left a (by omega)
        omega
      by_cases hsame : ∀ Y ∈ akBlock n k ℒ (k - 3) 2 0 1, Y ∩ akS n k = Y₀ ∩ akS n k
      · have hC2_q : #(akBlock n k ℒ (k - 3) 2 0 1) ≤ q :=
          ak_card_c2_le_q_of_same_s hk h2k hsame
        have hD1_2 : #(akBlock n k ℒ (k - 3) 1 2 0) ≤ 2 := by
          have h := card_le_prod_of_parts (n := n) (k := k) (ℱ := akBlock n k ℒ (k - 3) 1 2 0)
            (ℱS := {Y₀ ∩ akS n k}) (ℱM := (akM n k).powersetCard 1) (ℱP := {akP n k}) (ℱQ := {∅})
            (fun B hB ↦ mem_singleton.mpr (ak_same_s_of_c2_d1 hk ht hY₀ hB).symm)
            (fun B hB ↦ mem_powersetCard.mpr ⟨inter_subset_right, (mem_filter.mp hB).2.2.1⟩)
            (fun B hB ↦ mem_singleton.mpr (inter_eq_self_of_card
              ((mem_filter.mp hB).2.2.2.1.trans (card_akP hk h2k).symm)))
            (fun B hB ↦ mem_singleton.mpr
              (card_eq_zero_of_inter_eq_zero (mem_filter.mp hB).2.2.2.2))
          simpa only [card_singleton, card_powersetCard, card_akM hk h2k, Nat.choose_one_right,
            one_mul, mul_one] using h
        have hch_tight : 2 + a.choose 2 ≤ q + a * q := by
          have h4 : 4 ≤ a * q :=
            Nat.le_trans (by decide : 4 ≤ 2 * 2) (Nat.mul_le_mul ha2_ge (by omega))
          omega
        refine le_trans ?_ (le_max_left _ _)
        rw [hF1]; omega
      · push Not at hsame
        obtain ⟨Y₁, hY₁, hneS⟩ := hsame
        have hD1_e : akBlock n k ℒ (k - 3) 1 2 0 = ∅ :=
          eq_empty_iff_forall_notMem.mpr fun B hB ↦
            hneS ((ak_same_s_of_c2_d1 hk ht hY₁ hB).trans (ak_same_s_of_c2_d1 hk ht hY₀ hB).symm)
        rw [hD1_e, card_empty] at hsum
        refine le_trans ?_ (le_max_left _ _)
        rw [hF1]; omega
  · rw [not_nonempty_iff_eq_empty] at hd2
    rw [hd2, card_empty] at hsum
    by_cases hd1 : akBlock n k ℒ (k - 3) 1 2 0 = ∅
    · rw [hd1, card_empty] at hsum
      refine le_trans ?_ (le_max_left _ _)
      rw [hF1]; omega
    · obtain ⟨B₀, hB₀⟩ := ne_empty_iff_nonempty.mp hd1
      have hC2_q : #(akBlock n k ℒ (k - 3) 2 0 1) ≤ q :=
        ak_card_c2_le_q_of_same_s hk h2k (fun Y hY ↦ ak_same_s_of_c2_d1 hk ht hY hB₀)
      by_cases ha2 : akBlock n k ℒ (k - 2) 1 0 1 = ∅
      · rw [ha2, card_empty] at hsum
        have ha_aq : a ≤ a * q := Nat.le_mul_of_pos_right a (by omega)
        refine le_trans ?_ (le_max_left _ _)
        rw [hF1]; omega
      · obtain ⟨A₀, hA₀⟩ := ne_empty_iff_nonempty.mp ha2
        have hA2_q : #(akBlock n k ℒ (k - 2) 1 0 1) ≤ q := ak_card_a2_le_q_of_d1 hk h2k ht hB₀
        by_cases hc2 : akBlock n k ℒ (k - 3) 2 0 1 = ∅
        · rw [hc2, card_empty] at hsum
          have hD1_a : #(akBlock n k ℒ (k - 3) 1 2 0) ≤ a := ak_card_d1_le_a_of_a2 hk h2k ht hA₀
          refine le_trans ?_ (le_max_left _ _)
          rw [hF1]; omega
        · obtain ⟨Y₀, hY₀⟩ := ne_empty_iff_nonempty.mp hc2
          have hD1_1 : #(akBlock n k ℒ (k - 3) 1 2 0) ≤ 1 := by
            have h := card_le_prod_of_parts (n := n) (k := k) (ℱ := akBlock n k ℒ (k - 3) 1 2 0)
              (ℱS := {Y₀ ∩ akS n k}) (ℱM := {A₀ ∩ akM n k}) (ℱP := {akP n k}) (ℱQ := {∅})
              (fun B hB ↦ mem_singleton.mpr (ak_same_s_of_c2_d1 hk ht hY₀ hB).symm)
              (fun B hB ↦ mem_singleton.mpr (ak_same_m_of_a2_d1 hk ht hA₀ hB).symm)
              (fun B hB ↦ mem_singleton.mpr (inter_eq_self_of_card
                ((mem_filter.mp hB).2.2.2.1.trans (card_akP hk h2k).symm)))
              (fun B hB ↦ mem_singleton.mpr
                (card_eq_zero_of_inter_eq_zero (mem_filter.mp hB).2.2.2.2))
            simpa only [card_singleton, mul_one] using h
          have haq_pos : 1 ≤ a * q := Nat.mul_pos (by omega) (by omega)
          refine le_trans ?_ (le_max_left _ _)
          rw [hF1]; omega

private lemma ak_case_b1_nonempty {n k : ℕ} (hk : 3 ≤ k) (h2k : 2 * k ≤ n)
    {ℒ : Finset (Finset (Fin n))} (hlc : IsLeftCompressed ℒ)
    (hsz : (ℒ : Set (Finset (Fin n))).Sized k)
    (ht : (ℒ : Set (Finset (Fin n))).IsTIntersecting (k - 2))
    (hb1 : (akBlock n k ℒ (k - 2) 0 2 0).Nonempty) :
    #ℒ ≤ max ((n - k + 2).choose 2) ((k + 2).choose 2) := by
  set a := k - 2
  set q := n - (k + 2)
  have hsum := ak_blocks_sum_eq hk h2k hlc hsz ht
  have hC2_e : akBlock n k ℒ (k - 3) 2 0 1 = ∅ := ak_cross_empty ht (by omega) hb1
  rw [hC2_e, card_empty] at hsum
  have hA0 := card_akBlock_a0_le hk h2k ℒ
  have hA1 := card_akBlock_a1_le hk h2k ℒ
  have hB1 := card_akBlock_b1_le hk h2k ℒ
  have hF0 : (n - k + 2).choose 2 = 6 + 4 * q + q.choose 2 := by
    rw [show n - k + 2 = q + 4 by omega, choose_two_add_four]
  have hF2 : (k + 2).choose 2 = 6 + 4 * a + a.choose 2 := by
    rw [show k + 2 = a + 4 by omega, choose_two_add_four]
  by_cases hb3 : (akBlock n k ℒ (k - 2) 0 0 2).Nonempty
  · have hC1_e : akBlock n k ℒ (k - 3) 2 1 0 = ∅ := ak_cross_empty ht (by omega) hb3
    have hD1_e : akBlock n k ℒ (k - 3) 1 2 0 = ∅ := ak_cross_empty ht (by omega) hb3
    have hD2_e : akBlock n k ℒ (k - 4) 2 2 0 = ∅ := ak_cross_empty ht (by omega) hb3
    rw [hC1_e, hD1_e, hD2_e, card_empty] at hsum
    have hA2 : #(akBlock n k ℒ (k - 2) 1 0 1) ≤ 2 * q := card_akBlock_a2_le hk h2k ℒ
    have hB2 : #(akBlock n k ℒ (k - 2) 0 1 1) ≤ 2 * q := card_akBlock_b2_le hk h2k ℒ
    have hB3 : #(akBlock n k ℒ (k - 2) 0 0 2) ≤ q.choose 2 := card_akBlock_b3_le hk h2k ℒ
    refine le_trans ?_ (le_max_left _ _)
    rw [hF0]; omega
  · rw [not_nonempty_iff_eq_empty] at hb3
    rw [hb3, card_empty] at hsum
    by_cases hd2 : (akBlock n k ℒ (k - 4) 2 2 0).Nonempty
    · obtain ⟨X, hX⟩ := hd2
      have hk4 : 4 ≤ k := ak_four_le_of_d2_nonempty hsz hX
      have hA2_e : akBlock n k ℒ (k - 2) 1 0 1 = ∅ := ak_cross_empty ht (by omega) ⟨X, hX⟩
      have hB2_e : akBlock n k ℒ (k - 2) 0 1 1 = ∅ := ak_cross_empty ht (by omega) ⟨X, hX⟩
      rw [hA2_e, hB2_e, card_empty] at hsum
      have hC1 : #(akBlock n k ℒ (k - 3) 2 1 0) ≤ 2 * a := card_akBlock_c1_le hk h2k ℒ
      have hD1 : #(akBlock n k ℒ (k - 3) 1 2 0) ≤ 2 * a := card_akBlock_d1_le hk h2k ℒ
      have hD2 : #(akBlock n k ℒ (k - 4) 2 2 0) ≤ a.choose 2 := card_akBlock_d2_le hk4 h2k ℒ
      refine le_trans ?_ (le_max_right _ _)
      rw [hF2]; omega
    · rw [not_nonempty_iff_eq_empty] at hd2
      rw [hd2, card_empty] at hsum
      have h1 := ak_card_a2_add_d1_le hk h2k ht
      have h2 := ak_card_b2_add_c1_le hk h2k ht
      refine le_trans ?_ (le_max_left _ _)
      rw [hF0]; omega

/-- `Fin n` specialization of the Ahlswede–Khachatrian `(k - 2)`-intersecting theorem: for `3 ≤ k`
and `2 * k ≤ n`, every `k`-sized `(k - 2)`-intersecting family `𝒜 : Finset (Finset (Fin n))`
satisfies `#𝒜 ≤ max ((n - k + 2).choose 2) (max (1 + k * (n - k)) ((k + 2).choose 2))`. -/
theorem card_le_max_of_sized_isTIntersecting_sub_two_fin {n k : ℕ} (hk : 3 ≤ k)
    (h2k : 2 * k ≤ n) {𝒜 : Finset (Finset (Fin n))} (h𝒜 : (𝒜 : Set (Finset (Fin n))).Sized k)
    (h𝒜t : (𝒜 : Set (Finset (Fin n))).IsTIntersecting (k - 2)) :
    #𝒜 ≤ max ((n - k + 2).choose 2) (max (1 + k * (n - k)) ((k + 2).choose 2)) := by
  obtain ⟨ℒ, hℒcomp, hℒcard, hℒsz, hℒtint, -⟩ := exists_leftCompressed 𝒜
  have hlc : IsLeftCompressed ℒ := hℒcomp
  have hsz := hℒsz k h𝒜
  have ht := hℒtint (k - 2) h𝒜t
  rw [← hℒcard]
  by_cases hb1 : (akBlock n k ℒ (k - 2) 0 2 0).Nonempty
  · exact (ak_case_b1_nonempty hk h2k hlc hsz ht hb1).trans
      (max_le (le_max_left _ _) ((le_max_right _ _).trans (le_max_right _ _)))
  · rw [not_nonempty_iff_eq_empty] at hb1
    exact (ak_case_b1_empty hk h2k hlc hsz ht hb1).trans (le_max_right _ _)

/-- **Ahlswede–Khachatrian `(k - 2)`-intersecting theorem**: on any finite ground type `α` with
`3 ≤ k` and `2 * k ≤ Fintype.card α`, every `k`-sized `(k - 2)`-intersecting family
`𝒜 : Finset (Finset α)` satisfies
`#𝒜 ≤ max ((n - k + 2).choose 2) (max (1 + k * (n - k)) ((k + 2).choose 2))`,
where `n = Fintype.card α`. -/
theorem card_le_max_of_sized_isTIntersecting_sub_two
    {α : Type*} [Fintype α] [DecidableEq α] {k : ℕ} (hk : 3 ≤ k)
    (h2k : 2 * k ≤ Fintype.card α) {𝒜 : Finset (Finset α)}
    (h𝒜 : (𝒜 : Set (Finset α)).Sized k)
    (h𝒜t : (𝒜 : Set (Finset α)).IsTIntersecting (k - 2)) :
    #𝒜 ≤ max ((Fintype.card α - k + 2).choose 2)
      (max (1 + k * (Fintype.card α - k)) ((k + 2).choose 2)) := by
  set n := Fintype.card α
  let e : α ≃ Fin n := Fintype.equivFin α
  let 𝒜' : Finset (Finset (Fin n)) := 𝒜.image (fun A ↦ A.map e.toEmbedding)
  have hinj : Function.Injective (fun A : Finset α ↦ A.map e.toEmbedding) :=
    fun _ _ h ↦ map_injective e.toEmbedding h
  have h𝒜'_sz : (𝒜' : Set (Finset (Fin n))).Sized k := fun A' hA' ↦ by
    obtain ⟨A, hA, rfl⟩ := mem_image.mp (mem_coe.mp hA')
    rw [card_map]; exact h𝒜 hA
  have h𝒜'_t : (𝒜' : Set (Finset (Fin n))).IsTIntersecting (k - 2) := fun A' hA' B' hB' ↦ by
    obtain ⟨A, hA, rfl⟩ := mem_image.mp (mem_coe.mp hA')
    obtain ⟨B, hB, rfl⟩ := mem_image.mp (mem_coe.mp hB')
    rw [← map_inter, card_map]; exact h𝒜t hA hB
  rw [← card_image_of_injective 𝒜 hinj]
  exact card_le_max_of_sized_isTIntersecting_sub_two_fin hk h2k h𝒜'_sz h𝒜'_t

/-- Quadratic bound corollary of the Ahlswede–Khachatrian `(k - 2)`-intersecting theorem: on any
finite ground type `α` with `3 ≤ k` and `2 * k ≤ Fintype.card α`, every `k`-sized
`(k - 2)`-intersecting family `𝒜 : Finset (Finset α)` satisfies
`#𝒜 ≤ (Fintype.card α).choose 2 - 2`. -/
theorem card_le_choose_two_sub_two_of_sized_isTIntersecting_sub_two
    {α : Type*} [Fintype α] [DecidableEq α] {k : ℕ} (hk : 3 ≤ k)
    (h2k : 2 * k ≤ Fintype.card α) {𝒜 : Finset (Finset α)}
    (h𝒜 : (𝒜 : Set (Finset α)).Sized k)
    (h𝒜t : (𝒜 : Set (Finset α)).IsTIntersecting (k - 2)) :
    #𝒜 ≤ (Fintype.card α).choose 2 - 2 := by
  set n := Fintype.card α
  have hmax := card_le_max_of_sized_isTIntersecting_sub_two hk h2k h𝒜 h𝒜t
  have hpred : (n - 1).choose 2 + 2 ≤ n.choose 2 := by
    have hpas := Nat.choose_succ_succ (n - 1) 1
    simp only [Nat.succ_eq_add_one, Nat.choose_one_right] at hpas
    rw [show (1 + 1 : ℕ) = 2 by rfl, show n - 1 + 1 = n by omega] at hpas
    omega
  have h1 : (n - k + 2).choose 2 ≤ n.choose 2 - 2 := by
    have hle : (n - k + 2).choose 2 ≤ (n - 1).choose 2 := Nat.choose_le_choose 2 (by omega)
    omega
  have h3 : (k + 2).choose 2 ≤ n.choose 2 - 2 := by
    have hle : (k + 2).choose 2 ≤ (n - 1).choose 2 := Nat.choose_le_choose 2 (by omega)
    omega
  have h2 : 1 + k * (n - k) ≤ n.choose 2 - 2 := by
    have hch2 := choose_two_mul_two n
    have hamgm : 4 * (k * (n - k)) ≤ n * n := by
      obtain ⟨m, hm⟩ : ∃ m, n = m + 2 * k := ⟨n - 2 * k, by omega⟩
      have hid : 4 * (k * (m + k)) + m * m = (m + 2 * k) * (m + 2 * k) := by ring
      rw [hm, show m + 2 * k - k = m + k by omega]
      omega
    have hquad : 12 + n * n ≤ 2 * (n * (n - 1)) := by
      obtain ⟨r, hr⟩ : ∃ r, n = r + 6 := ⟨n - 6, by omega⟩
      have hid :
          2 * ((r + 6) * (r + 5)) = 12 + (r + 6) * (r + 6) + (r * r + 10 * r + 12) := by ring
      rw [hr, show r + 6 - 1 = r + 5 by omega, hid]
      exact Nat.le_add_right _ _
    omega
  exact hmax.trans (max_le h1 (max_le h2 h3))

end AhlswedeKhachatrianSubTwo

/-! ### 4. Concrete `[Nontrivial]` non-vacuity and sharpness witnesses -/

section Witnesses

/-- Concrete `[Nontrivial]` non-vacuity and sharpness witness for Katona's full-iterate shadow
theorem (`Fin 4`, `k = 3`, `t = 2`): `powersetCard 3 (univ : Finset (Fin 4))` is `3`-sized and
`2`-intersecting (but not `3`-intersecting), and attains `#𝒜 = #(∂^[2] 𝒜) = 4`. -/
theorem exists_shadow_iterate_sharpness_witness_fin_four :
    let 𝒜 : Finset (Finset (Fin 4)) := powersetCard 3 univ
    Nontrivial (Fin 4) ∧ (𝒜 : Set (Finset (Fin 4))).Sized 3 ∧
      (𝒜 : Set (Finset (Fin 4))).IsTIntersecting 2 ∧
      ¬ (𝒜 : Set (Finset (Fin 4))).IsTIntersecting 3 ∧
      #𝒜 = #(∂^[2] 𝒜) ∧ #𝒜 = 4 := by
  dsimp only
  let 𝒜 : Finset (Finset (Fin 4)) := powersetCard 3 univ
  have hsz : (𝒜 : Set (Finset (Fin 4))).Sized 3 := fun A hA ↦ (mem_powersetCard.mp hA).2
  have ht2 : (𝒜 : Set (Finset (Fin 4))).IsTIntersecting 2 := fun A hA B hB ↦ by
    have hA3 : #A = 3 := hsz hA
    have hB3 : #B = 3 := hsz hB
    have hu : #(A ∪ B) ≤ 4 := by simpa using (A ∪ B).card_le_univ
    have hcu := card_union_add_card_inter A B
    omega
  have hnot3 : ¬ (𝒜 : Set (Finset (Fin 4))).IsTIntersecting 3 := by
    intro h3
    have hle := h3
      (mem_coe.mpr (mem_powersetCard_univ.mpr (by decide : #({0, 1, 2} : Finset (Fin 4)) = 3)))
      (mem_coe.mpr (mem_powersetCard_univ.mpr (by decide : #({0, 1, 3} : Finset (Fin 4)) = 3)))
    revert hle; decide
  have hcard : #𝒜 = 4 := by rw [card_powersetCard, card_univ, Fintype.card_fin]; decide
  have hshad : #(∂^[2] 𝒜) = 4 := by
    have hge := card_le_card_shadow_iterate_of_isTIntersecting (by decide : 2 ≤ 3) hsz ht2
    have hle : #(∂^[2] 𝒜) ≤ 4 := by
      have h := (hsz.shadow_iterate (k := 2)).card_le
      simpa [Fintype.card_fin] using h
    omega
  exact ⟨inferInstance, hsz, ht2, hnot3, hcard.trans hshad.symm, hcard⟩

/-- Concrete `[Nontrivial]` non-vacuity and sharpness witness for the Ahlswede–Khachatrian
`(k - 2)`-intersecting theorem (`Fin 10`, `k = 3`): the `3`-uniform principal star
`𝒜 = {A ∈ powersetCard 3 univ | (0 : Fin 10) ∈ A}` is `3`-sized and `1`-intersecting (but not
`2`-intersecting), and achieves
`#𝒜 = 36 = max ((10 - 3 + 2).choose 2) (max (1 + 3 * 7) (5.choose 2))` with
`36 ≤ 10.choose 2 - 2 = 43`. -/
theorem exists_sub_two_isTIntersecting_witness_fin_ten :
    let 𝒜 : Finset (Finset (Fin 10)) := (powersetCard 3 univ).filter fun A ↦ (0 : Fin 10) ∈ A
    Nontrivial (Fin 10) ∧ (𝒜 : Set (Finset (Fin 10))).Sized 3 ∧
      (𝒜 : Set (Finset (Fin 10))).IsTIntersecting (3 - 2) ∧
      ¬ (𝒜 : Set (Finset (Fin 10))).IsTIntersecting 2 ∧
      #𝒜 = max ((Fintype.card (Fin 10) - 3 + 2).choose 2)
        (max (1 + 3 * (Fintype.card (Fin 10) - 3)) ((3 + 2).choose 2)) ∧
      #𝒜 = 36 ∧ #𝒜 ≤ (Fintype.card (Fin 10)).choose 2 - 2 := by
  dsimp only
  let 𝒜 : Finset (Finset (Fin 10)) := (powersetCard 3 univ).filter fun A ↦ (0 : Fin 10) ∈ A
  have hsz : (𝒜 : Set (Finset (Fin 10))).Sized 3 := fun A hA ↦
    (mem_powersetCard.mp (mem_filter.mp (mem_coe.mp hA)).1).2
  have ht1 : (𝒜 : Set (Finset (Fin 10))).IsTIntersecting (3 - 2) := fun A hA B hB ↦
    card_pos.mpr ⟨0, mem_inter.mpr
      ⟨(mem_filter.mp (mem_coe.mp hA)).2, (mem_filter.mp (mem_coe.mp hB)).2⟩⟩
  have hnot2 : ¬ (𝒜 : Set (Finset (Fin 10))).IsTIntersecting 2 := by
    intro h2
    have hle := h2
      (mem_coe.mpr (mem_filter.mpr
        ⟨mem_powersetCard_univ.mpr (by decide : #({0, 1, 2} : Finset (Fin 10)) = 3), by decide⟩))
      (mem_coe.mpr (mem_filter.mpr
        ⟨mem_powersetCard_univ.mpr (by decide : #({0, 3, 4} : Finset (Fin 10)) = 3), by decide⟩))
    revert hle; decide
  have hcard : #𝒜 = 36 := by
    have hbij : #𝒜 = #(powersetCard 2 ((univ : Finset (Fin 10)).erase 0)) := by
      refine card_nbij' (fun A ↦ A.erase 0) (fun B ↦ insert 0 B) ?_ ?_ ?_ ?_
      · intro A hA
        obtain ⟨hA3, h0A⟩ := mem_filter.mp (mem_coe.mp hA)
        rw [mem_coe, mem_powersetCard]
        exact ⟨erase_subset_erase 0 (subset_univ A),
          by rw [card_erase_of_mem h0A, (mem_powersetCard.mp hA3).2]⟩
      · intro B hB
        obtain ⟨hBsub, hB2⟩ := mem_powersetCard.mp (mem_coe.mp hB)
        have h0B : (0 : Fin 10) ∉ B := fun h ↦ notMem_erase 0 univ (hBsub h)
        rw [mem_coe, mem_filter, mem_powersetCard_univ]
        exact ⟨by rw [card_insert_of_notMem h0B, hB2], mem_insert_self 0 B⟩
      · intro A hA; exact insert_erase (mem_filter.mp (mem_coe.mp hA)).2
      · intro B hB
        have h0B : (0 : Fin 10) ∉ B :=
          fun h ↦ notMem_erase 0 univ ((mem_powersetCard.mp (mem_coe.mp hB)).1 h)
        exact erase_insert h0B
    rw [hbij, card_powersetCard, card_erase_of_mem (mem_univ 0), card_univ, Fintype.card_fin]
    decide
  have hmax : max ((Fintype.card (Fin 10) - 3 + 2).choose 2)
      (max (1 + 3 * (Fintype.card (Fin 10) - 3)) ((3 + 2).choose 2)) = 36 := by
    rw [Fintype.card_fin]; decide
  have hquad : 36 ≤ (Fintype.card (Fin 10)).choose 2 - 2 := by
    rw [Fintype.card_fin]; decide
  exact ⟨inferInstance, hsz, ht1, hnot2, hcard.trans hmax.symm, hcard, hcard ▸ hquad⟩

end Witnesses

end Finset
