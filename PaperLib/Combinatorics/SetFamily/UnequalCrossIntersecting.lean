module

public import PaperLib.Combinatorics.SetFamily.ErdosKoRado
public import PaperLib.Combinatorics.SetFamily.LexInitialSegment
public import Mathlib.Combinatorics.SetFamily.Shadow

import PaperLib.Combinatorics.SetFamily.LovaszShadow
import Mathlib.Combinatorics.SetFamily.KruskalKatona

/-!
# Unequal Cross-Intersecting Initial Segments and Star Uniqueness

This module generalizes Hilton's lemma on lexicographic initial segments to cross-intersecting
families of unequal uniformities `k₁` and `k₂`, establishes concentric star rigidity for maximum
cross-intersecting families when `r + s < n`, and deduces the Erdős–Ko–Rado star uniqueness
theorem when `2 * k < n`.

Specifically:
1. **Unequal-uniformity Hilton's lemma**: for `n k₁ k₂ : ℕ` and cross-intersecting families
   `ℱ` (`k₁`-uniform) and `ℱ'` (`k₂`-uniform) on `Fin n`, the lexicographic initial segments
   `lexInitSeg n k₁ #ℱ` and `lexInitSeg n k₂ #ℱ'` remain cross-intersecting, with full
   generalization `Finset.IsLexInitSeg.crossIntersecting_of_ne` and
   `Finset.exists_isLexInitSeg_crossIntersecting_of_ne` to arbitrary finite linearly ordered ground
   types `α`.
2. **Iterated shadow equality reduction and concentric star rigidity**: if a `k`-uniform family
   of size `t.choose k` (`1 ≤ d < k ≤ t`) has `d`-fold shadow at most `t.choose (k - d)`, then its
   single-step shadow equals `t.choose (k - 1)`; consequently, for `2 ≤ r`, `2 ≤ s`, and
   `r + s < n`, any cross-intersecting `r`-uniform family `𝒜` and `s`-uniform family `ℬ` on `Fin n`
   attaining `#𝒜 = (n - 1).choose (r - 1)` and `#ℬ = (n - 1).choose (s - 1)` satisfy
   `𝒜 = starFamily x r` and `ℬ = starFamily x s` for a common center `x : Fin n`.
3. **Erdős–Ko–Rado star uniqueness**: for `1 ≤ k` and `2 * k < n`, a `k`-uniform intersecting
   family `ℱ` on `Fin n` attains `#ℱ = (n - 1).choose (k - 1)` if and only if
   `ℱ = starFamily x k` for some `x : Fin n`.
4. **Concrete `[Nontrivial]` attainment and boundary counterexamples**: attainment witnesses on
   `Fin 5` and `Fin 6`, an unequal-uniformity non-star cross-intersecting pair at `r + s = n` on
   `Fin 5` (`r = 2, s = 3`), and middle-slice non-star extremal families at `n = 2 * k` on `Fin 4`
   (`k = 2`) and `Fin 6` (`k = 3`).

## Main declarations

- `Finset.lexInitSeg_crossIntersecting_of_ne`, `Finset.IsLexInitSeg.crossIntersecting_of_ne`,
  `Finset.exists_isLexInitSeg_crossIntersecting_of_ne`: unequal-uniformity Hilton's lemma on
  `Fin n` and arbitrary finite linearly ordered types.
- `Finset.card_shadow_eq_of_card_shadow_iterate_le`: iterated shadow equality reduction from depth
  `d` (`1 ≤ d < k ≤ t`) to single-step shadow equality.
- `Finset.exists_eq_starFamily_of_crossIntersecting_of_add_lt`,
  `Finset.exists_eq_starFamily_of_crossIntersecting_of_add_lt_univ`: concentric star rigidity for
  cross-intersecting `r`-uniform and `s`-uniform families when `r + s < n`.
- `Finset.erdosKoRado_star_unique`, `Finset.erdosKoRado_star_unique_univ`: characterization of
  equality in the Erdős–Ko–Rado theorem for `2 * k < n`.
- `Finset.exists_crossIntersecting_star_attainment_fin_six`,
  `Finset.exists_erdosKoRado_star_unique_attainment_fin_five`,
  `Finset.exists_non_star_crossIntersecting_add_eq_fin_five`,
  `Finset.exists_non_star_intersecting_middle_slice_fin_six`,
  `Finset.exists_non_star_triangle_middle_slice_fin_four`: attainment and boundary sharpness
  witnesses.

## References

* Zhen Jia, Qing Xiang, Jimeng Xiao, Huajun Zhang, *Non-uniform Cross-intersecting Families*,
  arXiv:2411.18426 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped FinsetFamily

namespace Finset

open PaperLib.Finset

/-! ### 1. Unequal-uniformity Hilton's lemma -/

section UnequalHiltonLemma

private lemma mem_image_revCompl' {n : ℕ} {𝒜 : Finset (Finset (Fin n))} {A : Finset (Fin n)} :
    A ∈ 𝒜.image revCompl ↔ revCompl A ∈ 𝒜 :=
  mem_image.trans ⟨fun ⟨_, hB, hBA⟩ ↦ by rwa [← hBA, revCompl_revCompl],
    fun h ↦ ⟨revCompl A, h, revCompl_revCompl A⟩⟩

private lemma mem_image_revSet' {n : ℕ} {𝒜 : Finset (Finset (Fin n))} {A : Finset (Fin n)} :
    A ∈ 𝒜.image revSet ↔ revSet A ∈ 𝒜 :=
  mem_image.trans ⟨fun ⟨_, hB, hBA⟩ ↦ by rwa [← hBA, revSet_revSet],
    fun h ↦ ⟨revSet A, h, revSet_revSet A⟩⟩

private lemma image_revCompl_eq_compls_image_revSet' {n : ℕ} (𝒜 : Finset (Finset (Fin n))) :
    𝒜.image revCompl = (𝒜.image revSet)ᶜˢ := by
  ext A
  rw [mem_image_revCompl', mem_compls, mem_image_revSet', revCompl_eq_compl_revSet, revSet_compl]

private lemma crossIntersecting_image_revSet' {n : ℕ} {𝒜 ℬ : Finset (Finset (Fin n))}
    (h : Set.CrossIntersecting (𝒜 : Set (Finset (Fin n))) (ℬ : Set (Finset (Fin n)))) :
    Set.CrossIntersecting ((𝒜.image revSet : Finset (Finset (Fin n))) : Set (Finset (Fin n)))
      ((ℬ.image revSet : Finset (Finset (Fin n))) : Set (Finset (Fin n))) := fun A hA B hB ↦ by
  rw [mem_coe, mem_image_revSet'] at hA hB
  rw [← revSet_disjoint_iff]
  exact h hA hB

private lemma isInitSeg_shadow_iterate' {n d r : ℕ} {𝒜 : Finset (Finset (Fin n))}
    (h : Colex.IsInitSeg 𝒜 r) : Colex.IsInitSeg (∂^[d] 𝒜) (r - d) := by
  induction d generalizing r 𝒜 with
  | zero => simpa using h
  | succ d ih =>
    rw [Function.iterate_succ_apply, show r - (d + 1) = r - 1 - d by omega]
    exact ih h.shadow

private lemma isInitSeg_powersetCard_sdiff_image_revSet' {n k : ℕ}
    {𝒜 : Finset (Finset (Fin n))} (h𝒜 : IsLexInitSeg 𝒜 k) :
    Colex.IsInitSeg (((univ : Finset (Fin n)).powersetCard k) \ 𝒜.image revSet) k := by
  refine ⟨fun B hB ↦ mem_powersetCard_univ.mp (mem_sdiff.mp hB).1, fun B C hB ⟨hlt, hCcard⟩ ↦ ?_⟩
  rcases mem_sdiff.mp hB with ⟨hBk, hBnot⟩
  refine mem_sdiff.mpr ⟨mem_powersetCard_univ.mpr hCcard, fun hCmem ↦ hBnot ?_⟩
  rw [mem_image_revSet'] at hCmem ⊢
  exact h𝒜.mem_of_lexLt hCmem (by rw [card_revSet, mem_powersetCard_univ.mp hBk])
    (by rwa [lexLt_iff_toColex_revSet, revSet_revSet, revSet_revSet])

/-- **Unequal-Uniformity Hilton's Lemma** on `Fin n`: if `ℱ` is `k₁`-uniform, `ℱ'` is
`k₂`-uniform, and `ℱ` and `ℱ'` are cross-intersecting on `Fin n`, then the lexicographic initial
segments `lexInitSeg n k₁ #ℱ` and `lexInitSeg n k₂ #ℱ'` of the same cardinalities are also
cross-intersecting. -/
theorem lexInitSeg_crossIntersecting_of_ne {n k₁ k₂ : ℕ} {ℱ ℱ' : Finset (Finset (Fin n))}
    (hℱ : (ℱ : Set (Finset (Fin n))).Sized k₁)
    (hℱ' : (ℱ' : Set (Finset (Fin n))).Sized k₂)
    (hcross : Set.CrossIntersecting (ℱ : Set (Finset (Fin n))) (ℱ' : Set (Finset (Fin n)))) :
    Set.CrossIntersecting (lexInitSeg n k₁ #ℱ : Set (Finset (Fin n)))
      (lexInitSeg n k₂ #ℱ' : Set (Finset (Fin n))) := by
  rcases eq_empty_or_nonempty ℱ with rfl | ⟨F₀, hF₀⟩
  · simp
  rcases eq_empty_or_nonempty ℱ' with rfl | ⟨F₀', hF₀'⟩
  · simp
  have hk₁n : k₁ ≤ n := by simpa [hℱ hF₀, Fintype.card_fin] using card_le_univ F₀
  by_cases hk : k₁ + k₂ ≤ n
  · set ℒ := lexInitSeg n k₁ #ℱ
    set ℒ' := lexInitSeg n k₂ #ℱ'
    have hℒ_card : #ℒ = #ℱ :=
      card_lexInitSeg_of_le (by simpa [Fintype.card_fin] using hℱ.card_le)
    have hℒ'_card : #ℒ' = #ℱ' :=
      card_lexInitSeg_of_le (by simpa [Fintype.card_fin] using hℱ'.card_le)
    have h𝒞 : Colex.IsInitSeg (ℒ.image revCompl) (n - k₁) :=
      (isLexInitSeg_iff_colex_image_revCompl hk₁n).mp (isLexInitSeg_lexInitSeg n k₁ #ℱ)
    have hℱ_rev :
        ((ℱ.image revCompl : Finset (Finset (Fin n))) : Set (Finset (Fin n))).Sized (n - k₁) :=
      fun C hC ↦ by
        rcases mem_image.mp (mem_coe.mp hC) with ⟨A, hA, rfl⟩
        rw [card_revCompl, hℱ hA]
    have hcard_eq : #(ℒ.image revCompl) = #(ℱ.image revCompl) := by
      rw [card_image_of_injective _ revCompl_injective,
        card_image_of_injective _ revCompl_injective, hℒ_card]
    have hkk :
        #(∂^[n - k₁ - k₂] (ℒ.image revCompl)) ≤ #(∂^[n - k₁ - k₂] (ℱ.image revCompl)) :=
      iterated_kk hℱ_rev hcard_eq.le h𝒞
    have hsum_ℱ : #ℱ' + #(∂^[n - k₁ - k₂] (ℱ.image revCompl)) ≤ n.choose k₂ := by
      have hsz₁ :
          ((ℱ.image revSet : Finset (Finset (Fin n))) : Set (Finset (Fin n))).Sized k₁ :=
        fun C hC ↦ by
          rcases mem_image.mp (mem_coe.mp hC) with ⟨A, hA, rfl⟩
          rw [card_revSet, hℱ hA]
      have hsz₂ :
          ((ℱ'.image revSet : Finset (Finset (Fin n))) : Set (Finset (Fin n))).Sized k₂ :=
        fun C hC ↦ by
          rcases mem_image.mp (mem_coe.mp hC) with ⟨A, hA, rfl⟩
          rw [card_revSet, hℱ' hA]
      have htot := card_add_card_shadow_iterate_compls_le_choose_fin hk
        hsz₁ hsz₂ (crossIntersecting_image_revSet' hcross)
      rwa [← image_revCompl_eq_compls_image_revSet',
        card_image_of_injective _ revSet_injective] at htot
    set 𝒮 := ∂^[n - k₁ - k₂] (ℒ.image revCompl)
    set 𝒟 := ((univ : Finset (Fin n)).powersetCard k₂) \ ℒ'.image revSet
    have h𝒮_init : Colex.IsInitSeg 𝒮 k₂ := by
      simpa [𝒮, show n - k₁ - (n - k₁ - k₂) = k₂ by omega] using
        isInitSeg_shadow_iterate' (d := n - k₁ - k₂) h𝒞
    have h𝒟_init : Colex.IsInitSeg 𝒟 k₂ :=
      isInitSeg_powersetCard_sdiff_image_revSet' (isLexInitSeg_lexInitSeg n k₂ #ℱ')
    have hℒ'_sub : ℒ'.image revSet ⊆ (univ : Finset (Fin n)).powersetCard k₂ := fun C hC ↦ by
      rcases mem_image.mp hC with ⟨B, hB, rfl⟩
      exact mem_powersetCard_univ.mpr ((card_revSet B).trans (sized_lexInitSeg n k₂ #ℱ' hB))
    have h𝒟_card : #𝒟 = n.choose k₂ - #ℱ' := by
      rw [card_sdiff_of_subset hℒ'_sub, card_powersetCard, card_univ, Fintype.card_fin,
        card_image_of_injective _ revSet_injective, hℒ'_card]
    have hsub : 𝒮 ⊆ 𝒟 := (h𝒮_init.total h𝒟_init).elim id fun h2 ↦
      (eq_of_subset_of_card_le h2 (by omega : #𝒮 ≤ #𝒟)).symm.subset
    intro A hA B hB hdisj
    have hBrev_sub : revSet B ⊆ revCompl A := fun x hx ↦
      mem_revCompl.mpr (disjoint_right.mp hdisj (mem_revSet.mp hx))
    have hB_shad : revSet B ∈ 𝒮 := mem_shadow_iterate_iff_exists_sdiff.mpr
      ⟨revCompl A, mem_image_of_mem revCompl hA, hBrev_sub, by
        rw [card_sdiff_of_subset hBrev_sub, card_revCompl, card_revSet,
          sized_lexInitSeg n k₁ #ℱ hA, sized_lexInitSeg n k₂ #ℱ' hB]⟩
    exact (mem_sdiff.mp (hsub hB_shad)).2 (mem_image_of_mem revSet hB)
  · intro A hA B hB hdisj
    have hAB : #(A ∪ B) ≤ n := (card_le_univ (A ∪ B)).trans_eq (Fintype.card_fin n)
    rw [card_union_of_disjoint hdisj, sized_lexInitSeg n k₁ #ℱ hA,
      sized_lexInitSeg n k₂ #ℱ' hB] at hAB
    omega

private lemma lexLt_image_orderIso' {α β : Type*} [LinearOrder α] [LinearOrder β] (e : α ≃o β)
    {A B : Finset α} : lexLt (A.image e) (B.image e) ↔ lexLt A B := by
  rw [lexLt_iff_exists_mem_notMem_forall_lt, lexLt_iff_exists_mem_notMem_forall_lt]
  constructor
  · rintro ⟨y, hyA, hyB, hpre⟩
    rcases mem_image.mp hyA with ⟨a, haA, rfl⟩
    refine ⟨a, haA, fun haB ↦ hyB (mem_image_of_mem e haB), fun b hba ↦ ?_⟩
    simpa [e.injective.eq_iff] using hpre (e b) (e.lt_iff_lt.mpr hba)
  · rintro ⟨a, haA, haB, hpre⟩
    refine ⟨e a, mem_image_of_mem e haA, ?_, fun y hya ↦ ?_⟩
    · rintro hyB
      rcases mem_image.mp hyB with ⟨a', ha'B, heq⟩
      exact haB (e.injective heq ▸ ha'B)
    · obtain ⟨b, rfl⟩ : ∃ b, e b = y := ⟨e.symm y, e.apply_symm_apply y⟩
      simpa [e.injective.eq_iff] using hpre b (e.lt_iff_lt.mp hya)

private lemma isLexInitSeg_image_orderIso' {α β : Type*} [LinearOrder α] [LinearOrder β]
    (e : α ≃o β) {k : ℕ} {𝒜 : Finset (Finset α)} (h𝒜 : IsLexInitSeg 𝒜 k) :
    IsLexInitSeg (𝒜.image fun A ↦ A.image e) k := by
  refine ⟨fun C hC ↦ ?_, fun C D hC hDk hlt ↦ ?_⟩
  · rcases mem_image.mp (mem_coe.mp hC) with ⟨A, hA, rfl⟩
    rw [card_image_of_injective A e.injective, h𝒜.sized hA]
  · rcases mem_image.mp hC with ⟨A, hA, rfl⟩
    let B : Finset α := D.image e.symm
    have hBD : B.image e = D := by ext y; simp [B]
    have hBk : #B = k := by rw [← hDk, ← hBD, card_image_of_injective B e.injective]
    rw [← hBD] at hlt ⊢
    exact mem_image_of_mem (fun S ↦ S.image e)
      (h𝒜.mem_of_lexLt hA hBk ((lexLt_image_orderIso' e).mp hlt))

/-- `IsLexInitSeg` formulation of **Unequal-Uniformity Hilton's Lemma** on any finite linearly
ordered ground type `α`: if `ℱ` is `k₁`-uniform, `ℱ'` is `k₂`-uniform, `ℱ` and `ℱ'` are
cross-intersecting, and `ℒ, ℒ'` are `k₁`-uniform and `k₂`-uniform lexicographic initial segments on
`α` with `#ℒ ≤ #ℱ` and `#ℒ' ≤ #ℱ'`, then `ℒ` and `ℒ'` are cross-intersecting. -/
theorem IsLexInitSeg.crossIntersecting_of_ne {α : Type*} [LinearOrder α] [Finite α]
    {k₁ k₂ : ℕ} {ℱ ℱ' ℒ ℒ' : Finset (Finset α)}
    (hℱ : (ℱ : Set (Finset α)).Sized k₁) (hℱ' : (ℱ' : Set (Finset α)).Sized k₂)
    (hcross : Set.CrossIntersecting (ℱ : Set (Finset α)) (ℱ' : Set (Finset α)))
    (hℒ : IsLexInitSeg ℒ k₁) (hℒ' : IsLexInitSeg ℒ' k₂)
    (hle : #ℒ ≤ #ℱ) (hle' : #ℒ' ≤ #ℱ') :
    Set.CrossIntersecting (ℒ : Set (Finset α)) (ℒ' : Set (Finset α)) := by
  cases nonempty_fintype α
  set n := Fintype.card α
  let e : α ≃o Fin n := (Fintype.orderIsoFinOfCardEq (α := α) rfl).symm
  let mapSet : Finset α → Finset (Fin n) := fun A ↦ A.image e
  have hmap_inj : Function.Injective mapSet := fun A B h ↦ by
    ext x
    simpa [mapSet, e.injective.eq_iff] using Finset.ext_iff.mp h (e x)
  set ℱ₁ := ℱ.image mapSet
  set ℱ₁' := ℱ'.image mapSet
  have hℱ₁_sz : (ℱ₁ : Set (Finset (Fin n))).Sized k₁ := fun C hC ↦ by
    rcases mem_image.mp (mem_coe.mp hC) with ⟨A, hA, rfl⟩
    rw [card_image_of_injective A e.injective, hℱ hA]
  have hℱ₁'_sz : (ℱ₁' : Set (Finset (Fin n))).Sized k₂ := fun C hC ↦ by
    rcases mem_image.mp (mem_coe.mp hC) with ⟨A, hA, rfl⟩
    rw [card_image_of_injective A e.injective, hℱ' hA]
  have hcross₁ :
      Set.CrossIntersecting (ℱ₁ : Set (Finset (Fin n))) (ℱ₁' : Set (Finset (Fin n))) := by
    intro C hC D hD hdisj
    rcases mem_image.mp (mem_coe.mp hC) with ⟨A, hA, rfl⟩
    rcases mem_image.mp (mem_coe.mp hD) with ⟨B, hB, rfl⟩
    exact hcross hA hB (disjoint_left.mpr fun x hxA hxB ↦
      disjoint_left.mp hdisj (mem_image_of_mem e hxA) (mem_image_of_mem e hxB))
  have hhilton := lexInitSeg_crossIntersecting_of_ne hℱ₁_sz hℱ₁'_sz hcross₁
  have hsub₁ : ℒ.image mapSet ⊆ lexInitSeg n k₁ #ℱ₁ := by
    rw [isLexInitSeg_iff_eq_lexInitSeg.mp (isLexInitSeg_image_orderIso' e hℒ)]
    refine lexInitSeg_mono ?_
    rwa [card_image_of_injective _ hmap_inj, card_image_of_injective _ hmap_inj]
  have hsub₁' : ℒ'.image mapSet ⊆ lexInitSeg n k₂ #ℱ₁' := by
    rw [isLexInitSeg_iff_eq_lexInitSeg.mp (isLexInitSeg_image_orderIso' e hℒ')]
    refine lexInitSeg_mono ?_
    rwa [card_image_of_injective _ hmap_inj, card_image_of_injective _ hmap_inj]
  intro A hA B hB hdisj
  refine hhilton (hsub₁ (mem_image_of_mem mapSet hA)) (hsub₁' (mem_image_of_mem mapSet hB)) ?_
  rw [disjoint_left]
  rintro y hyA hyB
  rcases mem_image.mp hyA with ⟨a, haA, rfl⟩
  rcases mem_image.mp hyB with ⟨b, hbB, heq⟩
  exact disjoint_left.mp hdisj haA (e.injective heq ▸ hbB)

/-- Existence of cross-intersecting lexicographic initial segments of the same cardinalities for
unequal uniformities `k₁` and `k₂` on any finite linearly ordered ground type `α`. -/
theorem exists_isLexInitSeg_crossIntersecting_of_ne {α : Type*} [LinearOrder α] [Finite α]
    {k₁ k₂ : ℕ} {ℱ ℱ' : Finset (Finset α)}
    (hℱ : (ℱ : Set (Finset α)).Sized k₁) (hℱ' : (ℱ' : Set (Finset α)).Sized k₂)
    (hcross : Set.CrossIntersecting (ℱ : Set (Finset α)) (ℱ' : Set (Finset α))) :
    ∃ ℒ ℒ' : Finset (Finset α),
      IsLexInitSeg ℒ k₁ ∧ IsLexInitSeg ℒ' k₂ ∧ #ℒ = #ℱ ∧ #ℒ' = #ℱ' ∧
        Set.CrossIntersecting (ℒ : Set (Finset α)) (ℒ' : Set (Finset α)) := by
  cases nonempty_fintype α
  set n := Fintype.card α
  let e : α ≃o Fin n := (Fintype.orderIsoFinOfCardEq (α := α) rfl).symm
  have hunmap_inj : Function.Injective (fun C : Finset (Fin n) ↦ C.image e.symm) := fun C D h ↦ by
    ext x
    simpa [e.symm.injective.eq_iff] using Finset.ext_iff.mp h (e.symm x)
  set ℒ := (lexInitSeg n k₁ #ℱ).image fun C ↦ C.image e.symm
  set ℒ' := (lexInitSeg n k₂ #ℱ').image fun C ↦ C.image e.symm
  have hℒ_card : #ℒ = #ℱ :=
    (card_image_of_injective _ hunmap_inj).trans (card_lexInitSeg_of_le hℱ.card_le)
  have hℒ'_card : #ℒ' = #ℱ' :=
    (card_image_of_injective _ hunmap_inj).trans (card_lexInitSeg_of_le hℱ'.card_le)
  have hℒ_init : IsLexInitSeg ℒ k₁ :=
    isLexInitSeg_image_orderIso' e.symm (isLexInitSeg_lexInitSeg n k₁ #ℱ)
  have hℒ'_init : IsLexInitSeg ℒ' k₂ :=
    isLexInitSeg_image_orderIso' e.symm (isLexInitSeg_lexInitSeg n k₂ #ℱ')
  exact ⟨ℒ, ℒ', hℒ_init, hℒ'_init, hℒ_card, hℒ'_card,
    hℒ_init.crossIntersecting_of_ne hℱ hℱ' hcross hℒ'_init hℒ_card.le hℒ'_card.le⟩

end UnequalHiltonLemma

/-! ### 2. Concentric star rigidity for unequal cross-intersecting families -/

section CrossIntersectingStarRigidity

/-- **Iterated Shadow Equality Reduction**: if `1 ≤ d`, `d < k`, `k ≤ t`, and `ℱ` is a finite
`k`-uniform set family over a decidable-equality type `α` with `#ℱ = t.choose k` and
`#(∂^[d] ℱ) ≤ t.choose (k - d)`, then its single-step shadow satisfies
`#(∂ ℱ) = t.choose (k - 1)`. -/
theorem card_shadow_eq_of_card_shadow_iterate_le {α : Type*} [DecidableEq α]
    {d k t : ℕ} (hd : 1 ≤ d) (hdk : d < k) (hkt : k ≤ t)
    {ℱ : Finset (Finset α)} (hℱ : (ℱ : Set (Finset α)).Sized k)
    (hcard : #ℱ = t.choose k) (hshad_d : #(∂^[d] ℱ) ≤ t.choose (k - d)) :
    #(∂ ℱ) = t.choose (k - 1) := by
  have hk1 : 1 ≤ k := by omega
  have hlow : t.choose (k - 1) ≤ #(∂ ℱ) := by
    have hlov := choose_pred_le_card_shadow hk1 (by exact_mod_cast hkt : (k : ℝ) ≤ (t : ℝ)) hℱ
      (by rw [Ring.choose_natCast, hcard])
    rw [Ring.choose_natCast] at hlov
    exact_mod_cast hlov
  refine le_antisymm ?_ hlow
  by_contra! hgt
  have hk_sub : 1 ≤ k - 1 := by omega
  obtain ⟨u, hu_lo, hu_eq⟩ := Ring.exists_choose_real_eq hk_sub (Nat.cast_nonneg #(∂ ℱ))
  have htu : (t : ℝ) < u := by
    by_contra! hut
    have hle := (Ring.strictMonoOn_choose_real hk_sub).monotoneOn
      (Set.mem_Ici.mpr hu_lo) (Set.mem_Ici.mpr (by exact_mod_cast (by omega : k - 1 - 1 ≤ t))) hut
    rw [hu_eq, Ring.choose_natCast] at hle
    exact hgt.not_ge (by exact_mod_cast hle)
  have hku : ((k - 1 : ℕ) : ℝ) ≤ u :=
    (by exact_mod_cast (by omega : k - 1 ≤ t) : ((k - 1 : ℕ) : ℝ) ≤ (t : ℝ)).trans htu.le
  have hiter := choose_sub_le_card_shadow_iterate (by omega : d - 1 ≤ k - 1) hku hℱ.shadow
    hu_eq.le
  rw [show (k - 1) - (d - 1) = k - d by omega, ← Function.iterate_succ_apply shadow (d - 1) ℱ,
    show (d - 1).succ = d by omega] at hiter
  have hkd1 : 1 ≤ k - d := by omega
  have hstrict := Ring.strictMonoOn_choose_real hkd1
    (Set.mem_Ici.mpr (by exact_mod_cast (by omega : k - d - 1 ≤ t)))
    (Set.mem_Ici.mpr ((by exact_mod_cast (by omega : k - d - 1 ≤ t) :
      ((k - d - 1 : ℕ) : ℝ) ≤ (t : ℝ)).trans htu.le))
    htu
  dsimp only at hstrict
  rw [Ring.choose_natCast] at hstrict
  have hle_d : (#(∂^[d] ℱ) : ℝ) ≤ (t.choose (k - d) : ℝ) := by exact_mod_cast hshad_d
  linarith

private lemma eq_starFamily_of_crossIntersecting_of_add_lt {n r s : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s)
    (hrsn : r + s < n) {𝒜 ℬ : Finset (Finset (Fin n))}
    (h𝒜 : (𝒜 : Set (Finset (Fin n))).Sized r)
    (hℬ : (ℬ : Set (Finset (Fin n))).Sized s)
    (hcross : Set.CrossIntersecting (𝒜 : Set (Finset (Fin n))) (ℬ : Set (Finset (Fin n))))
    (h𝒜_card : #𝒜 = (n - 1).choose (r - 1))
    (hℬ_card : #ℬ = (n - 1).choose (s - 1)) :
    ∃ x : Fin n, 𝒜 = starFamily x r := by
  have h𝒜c_sz : (𝒜ᶜˢ : Set (Finset (Fin n))).Sized (n - r) := by
    simpa [Fintype.card_fin] using h𝒜.compls
  have h𝒜c_card : #(𝒜ᶜˢ) = (n - 1).choose (n - r) := by
    rw [card_compls, h𝒜_card, ← Nat.choose_symm (by omega : r - 1 ≤ n - 1),
      show n - 1 - (r - 1) = n - r by omega]
  have htot : #ℬ + #(∂^[n - r - s] 𝒜ᶜˢ) ≤ n.choose s :=
    card_add_card_shadow_iterate_compls_le_choose_fin (by omega) h𝒜 hℬ hcross
  have hpascal : n.choose s = (n - 1).choose (s - 1) + (n - 1).choose s := by
    simpa [Nat.succ_eq_add_one, show n - 1 + 1 = n by omega, show s - 1 + 1 = s by omega] using
      Nat.choose_succ_succ (n - 1) (s - 1)
  have hshad_d : #(∂^[n - r - s] 𝒜ᶜˢ) ≤ (n - 1).choose ((n - r) - (n - r - s)) := by
    rw [show (n - r) - (n - r - s) = s by omega]
    omega
  have hshad1 : #(∂ (𝒜ᶜˢ)) = (n - 1).choose (n - r - 1) :=
    card_shadow_eq_of_card_shadow_iterate_le (by omega) (by omega) (by omega) h𝒜c_sz h𝒜c_card
      hshad_d
  obtain ⟨M, hM_card, h𝒜c_pow⟩ :=
    exists_eq_powersetCard_of_card_shadow_eq (by omega) (by omega) h𝒜c_sz h𝒜c_card hshad1
  have hMc_card : #(Mᶜ) = 1 := by
    rw [card_compl, Fintype.card_fin, hM_card]
    omega
  obtain ⟨x, hx_eq⟩ := card_eq_one.mp hMc_card
  refine ⟨x, ?_⟩
  ext A
  have hmem_c : A ∈ 𝒜 ↔ Aᶜ ∈ 𝒜ᶜˢ := (by simp [mem_compls] : Aᶜ ∈ 𝒜ᶜˢ ↔ A ∈ 𝒜).symm
  rw [hmem_c, h𝒜c_pow, mem_powersetCard, mem_starFamily]
  have hsub_iff : Aᶜ ⊆ M ↔ x ∈ A := by
    constructor
    · intro hsub
      by_contra hxA
      have hxM : x ∈ M := hsub (mem_compl.mpr hxA)
      have hxMc : x ∈ Mᶜ := hx_eq ▸ mem_singleton_self x
      exact (mem_compl.mp hxMc) hxM
    · intro hxA y hyAc
      by_contra hyM
      have hyMc : y ∈ Mᶜ := mem_compl.mpr hyM
      rw [hx_eq, mem_singleton] at hyMc
      exact (mem_compl.mp hyAc) (hyMc ▸ hxA)
  have hAle : #A ≤ n := (card_le_univ A).trans_eq (Fintype.card_fin n)
  have hcard_iff : #(Aᶜ) = n - r ↔ #A = r := by
    rw [card_compl, Fintype.card_fin]
    omega
  exact ⟨fun ⟨hsub, hcard⟩ ↦ ⟨hcard_iff.mp hcard, hsub_iff.mp hsub⟩,
    fun ⟨hcard, hxA⟩ ↦ ⟨hsub_iff.mpr hxA, hcard_iff.mpr hcard⟩⟩

/-- **Concentric Star Rigidity for Unequal Cross-Intersecting Families**: if `2 ≤ r`, `2 ≤ s`,
`r + s < n`, and `𝒜, ℬ : Finset (Finset (Fin n))` are cross-intersecting `r`-uniform and
`s`-uniform families of cardinalities `#𝒜 = (n - 1).choose (r - 1)` and
`#ℬ = (n - 1).choose (s - 1)`, then `𝒜 = starFamily x r` and `ℬ = starFamily x s` for a
common center `x : Fin n`. -/
theorem exists_eq_starFamily_of_crossIntersecting_of_add_lt {n r s : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s)
    (hrsn : r + s < n) {𝒜 ℬ : Finset (Finset (Fin n))}
    (h𝒜 : (𝒜 : Set (Finset (Fin n))).Sized r)
    (hℬ : (ℬ : Set (Finset (Fin n))).Sized s)
    (hcross : Set.CrossIntersecting (𝒜 : Set (Finset (Fin n))) (ℬ : Set (Finset (Fin n))))
    (h𝒜_card : #𝒜 = (n - 1).choose (r - 1))
    (hℬ_card : #ℬ = (n - 1).choose (s - 1)) :
    ∃ x : Fin n, 𝒜 = starFamily x r ∧ ℬ = starFamily x s := by
  obtain ⟨x, rfl⟩ :=
    eq_starFamily_of_crossIntersecting_of_add_lt hr hs hrsn h𝒜 hℬ hcross h𝒜_card hℬ_card
  obtain ⟨y, rfl⟩ :=
    eq_starFamily_of_crossIntersecting_of_add_lt hs hr (add_comm s r ▸ hrsn) hℬ h𝒜 hcross.symm
      hℬ_card h𝒜_card
  by_cases hxy : x = y
  · exact ⟨x, rfl, hxy ▸ rfl⟩
  · exfalso
    let U : Finset (Fin n) := (univ : Finset (Fin n)) \ {x, y}
    have hU_card : #U = n - 2 := by
      rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, card_pair hxy]
    obtain ⟨A₀, hA₀_sub, hA₀_card⟩ :=
      exists_subset_card_eq (s := U) (n := r - 1) (by rw [hU_card]; omega)
    have hUA₀_card : #(U \ A₀) = n - 2 - (r - 1) := by
      rw [card_sdiff_of_subset hA₀_sub, hU_card, hA₀_card]
    obtain ⟨B₀, hB₀_sub, hB₀_card⟩ :=
      exists_subset_card_eq (s := U \ A₀) (n := s - 1) (by rw [hUA₀_card]; omega)
    have hxA₀ : x ∉ A₀ := fun hx ↦ (mem_sdiff.mp (hA₀_sub hx)).2 (mem_insert_self x {y})
    have hyA₀ : y ∉ A₀ :=
      fun hy ↦ (mem_sdiff.mp (hA₀_sub hy)).2 (mem_insert_of_mem (mem_singleton_self y))
    have hxB₀ : x ∉ B₀ :=
      fun hx ↦ (mem_sdiff.mp (sdiff_subset (hB₀_sub hx))).2 (mem_insert_self x {y})
    have hyB₀ : y ∉ B₀ := fun hy ↦
      (mem_sdiff.mp (sdiff_subset (hB₀_sub hy))).2 (mem_insert_of_mem (mem_singleton_self y))
    have hA_mem : insert x A₀ ∈ starFamily x r :=
      mem_starFamily.mpr ⟨by rw [card_insert_of_notMem hxA₀, hA₀_card]; omega, mem_insert_self _ _⟩
    have hB_mem : insert y B₀ ∈ starFamily y s :=
      mem_starFamily.mpr ⟨by rw [card_insert_of_notMem hyB₀, hB₀_card]; omega, mem_insert_self _ _⟩
    have hdisj : Disjoint (insert x A₀) (insert y B₀) := by
      rw [disjoint_left]
      intro z hzA hzB
      rcases mem_insert.mp hzA with rfl | hzA₀ <;> rcases mem_insert.mp hzB with rfl | hzB₀
      · exact hxy rfl
      · exact hxB₀ hzB₀
      · exact hyA₀ hzA₀
      · exact (mem_sdiff.mp (hB₀_sub hzB₀)).2 hzA₀
    exact hcross hA_mem hB_mem hdisj

/-- General `[Fintype X] [DecidableEq X]` concentric star rigidity for unequal cross-intersecting
families when `r + s < Fintype.card X`. -/
theorem exists_eq_starFamily_of_crossIntersecting_of_add_lt_univ
    {X : Type*} [Fintype X] [DecidableEq X] {r s : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s)
    (hrsn : r + s < Fintype.card X) {𝒜 ℬ : Finset (Finset X)}
    (h𝒜 : (𝒜 : Set (Finset X)).Sized r)
    (hℬ : (ℬ : Set (Finset X)).Sized s)
    (hcross : Set.CrossIntersecting (𝒜 : Set (Finset X)) (ℬ : Set (Finset X)))
    (h𝒜_card : #𝒜 = (Fintype.card X - 1).choose (r - 1))
    (hℬ_card : #ℬ = (Fintype.card X - 1).choose (s - 1)) :
    ∃ x : X, 𝒜 = starFamily x r ∧ ℬ = starFamily x s := by
  set n := Fintype.card X
  let e : X ≃ Fin n := Fintype.equivFin X
  set 𝒜' : Finset (Finset (Fin n)) := 𝒜.map e.finsetCongr.toEmbedding
  set ℬ' : Finset (Finset (Fin n)) := ℬ.map e.finsetCongr.toEmbedding
  have h𝒜' : (𝒜' : Set (Finset (Fin n))).Sized r := fun A' hA' ↦ by
    obtain ⟨A, hA, rfl⟩ := mem_map.mp hA'
    simpa [Equiv.finsetCongr_apply] using h𝒜 hA
  have hℬ' : (ℬ' : Set (Finset (Fin n))).Sized s := fun B' hB' ↦ by
    obtain ⟨B, hB, rfl⟩ := mem_map.mp hB'
    simpa [Equiv.finsetCongr_apply] using hℬ hB
  have hcross' :
      Set.CrossIntersecting (𝒜' : Set (Finset (Fin n))) (ℬ' : Set (Finset (Fin n))) := by
    intro A' hA' B' hB' hdisj
    obtain ⟨A, hA, rfl⟩ := mem_map.mp hA'
    obtain ⟨B, hB, rfl⟩ := mem_map.mp hB'
    simp only [Equiv.coe_toEmbedding, Equiv.finsetCongr_apply, disjoint_map] at hdisj
    exact hcross hA hB hdisj
  obtain ⟨y, h𝒜'_eq, hℬ'_eq⟩ := exists_eq_starFamily_of_crossIntersecting_of_add_lt
    hr hs hrsn h𝒜' hℬ' hcross' (by simpa [𝒜'] using h𝒜_card) (by simpa [ℬ'] using hℬ_card)
  refine ⟨e.symm y, ?_, ?_⟩
  · ext A
    have hmem : A ∈ 𝒜 ↔ A.map e.toEmbedding ∈ 𝒜' := by
      rw [mem_map]
      exact ⟨fun hA ↦ ⟨A, hA, rfl⟩,
        fun ⟨A₀, hA₀, hEq⟩ ↦ (map_injective e.toEmbedding hEq) ▸ hA₀⟩
    rw [hmem, h𝒜'_eq, mem_starFamily, mem_starFamily, card_map]
    simp only [Equiv.coe_toEmbedding, mem_map]
    exact and_congr_right fun _ ↦
      ⟨fun ⟨z, hzA, hzy⟩ ↦ by rwa [← hzy, e.symm_apply_apply],
        fun hyA ↦ ⟨e.symm y, hyA, e.apply_symm_apply y⟩⟩
  · ext B
    have hmem : B ∈ ℬ ↔ B.map e.toEmbedding ∈ ℬ' := by
      rw [mem_map]
      exact ⟨fun hB ↦ ⟨B, hB, rfl⟩,
        fun ⟨B₀, hB₀, hEq⟩ ↦ (map_injective e.toEmbedding hEq) ▸ hB₀⟩
    rw [hmem, hℬ'_eq, mem_starFamily, mem_starFamily, card_map]
    simp only [Equiv.coe_toEmbedding, mem_map]
    exact and_congr_right fun _ ↦
      ⟨fun ⟨z, hzB, hzy⟩ ↦ by rwa [← hzy, e.symm_apply_apply],
        fun hyB ↦ ⟨e.symm y, hyB, e.apply_symm_apply y⟩⟩

end CrossIntersectingStarRigidity

/-! ### 3. Erdős–Ko–Rado star uniqueness -/

section ErdosKoRadoStarUniqueness

/-- **Erdős–Ko–Rado Star Uniqueness**: for `1 ≤ k` and `2 * k < n`, a `k`-uniform intersecting
family `ℱ : Finset (Finset (Fin n))` attains `#ℱ = (n - 1).choose (k - 1)` if and only if
`ℱ = starFamily x k` for some `x : Fin n`. -/
theorem erdosKoRado_star_unique {n k : ℕ} (hk : 1 ≤ k) (h2k : 2 * k < n)
    {ℱ : Finset (Finset (Fin n))}
    (hℱ : (ℱ : Set (Finset (Fin n))).Sized k)
    (hint : (ℱ : Set (Finset (Fin n))).Intersecting) :
    #ℱ = (n - 1).choose (k - 1) ↔ ∃ x : Fin n, ℱ = starFamily x k := by
  refine ⟨fun hcard ↦ ?_, ?_⟩
  · rcases eq_or_lt_of_le hk with rfl | hk2
    · simp only [Nat.sub_self, Nat.choose_zero_right] at hcard
      obtain ⟨A, rfl⟩ := card_eq_one.mp hcard
      obtain ⟨x, rfl⟩ := card_eq_one.mp (hℱ (mem_singleton_self A))
      refine ⟨x, ?_⟩
      ext B
      rw [mem_singleton, mem_starFamily]
      refine ⟨?_, fun ⟨hB1, hxB⟩ ↦ ?_⟩
      · rintro rfl
        exact ⟨card_singleton x, mem_singleton_self x⟩
      · obtain ⟨y, rfl⟩ := card_eq_one.mp hB1
        rw [mem_singleton.mp hxB]
    · exact (exists_eq_starFamily_of_crossIntersecting_of_add_lt hk2 hk2 (by omega) hℱ hℱ
        (Set.crossIntersecting_self_iff.mpr hint) hcard hcard).imp fun _ hx ↦ hx.1
  · rintro ⟨x, rfl⟩
    simpa [Fintype.card_fin] using card_starFamily x hk

/-- General `[Fintype X] [DecidableEq X]` **Erdős–Ko–Rado Star Uniqueness** theorem for
`1 ≤ k` and `2 * k < Fintype.card X`. -/
theorem erdosKoRado_star_unique_univ {X : Type*} [Fintype X] [DecidableEq X] {k : ℕ}
    (hk : 1 ≤ k) (h2k : 2 * k < Fintype.card X) {ℱ : Finset (Finset X)}
    (hℱ : (ℱ : Set (Finset X)).Sized k)
    (hint : (ℱ : Set (Finset X)).Intersecting) :
    #ℱ = (Fintype.card X - 1).choose (k - 1) ↔ ∃ x : X, ℱ = starFamily x k := by
  refine ⟨fun hcard ↦ ?_, ?_⟩
  · rcases eq_or_lt_of_le hk with rfl | hk2
    · simp only [Nat.sub_self, Nat.choose_zero_right] at hcard
      obtain ⟨A, rfl⟩ := card_eq_one.mp hcard
      obtain ⟨x, rfl⟩ := card_eq_one.mp (hℱ (mem_singleton_self A))
      refine ⟨x, ?_⟩
      ext B
      rw [mem_singleton, mem_starFamily]
      refine ⟨?_, fun ⟨hB1, hxB⟩ ↦ ?_⟩
      · rintro rfl
        exact ⟨card_singleton x, mem_singleton_self x⟩
      · obtain ⟨y, rfl⟩ := card_eq_one.mp hB1
        rw [mem_singleton.mp hxB]
    · exact (exists_eq_starFamily_of_crossIntersecting_of_add_lt_univ hk2 hk2 (by omega) hℱ hℱ
        (Set.crossIntersecting_self_iff.mpr hint) hcard hcard).imp fun _ hx ↦ hx.1
  · rintro ⟨x, rfl⟩
    exact card_starFamily x hk

end ErdosKoRadoStarUniqueness

/-! ### 4. Concrete `[Nontrivial]` attainment and boundary counterexamples -/

section WitnessesAndCounterexamples

/-- Concrete `[Nontrivial]` attainment witness on `Fin 6` for unequal-uniformity concentric star
rigidity (`r = 2`, `s = 3`, `2 + 3 = 5 < 6`): `starFamily 0 2` and `starFamily 0 3` are
cross-intersecting of sizes `(6 - 1).choose (2 - 1) = 5` and `(6 - 1).choose (3 - 1) = 10` with
unique common center `0`. -/
theorem exists_crossIntersecting_star_attainment_fin_six :
    let 𝒜 : Finset (Finset (Fin 6)) := starFamily 0 2
    let ℬ : Finset (Finset (Fin 6)) := starFamily 0 3
    Nontrivial (Fin 6) ∧
      (𝒜 : Set (Finset (Fin 6))).Sized 2 ∧
      (ℬ : Set (Finset (Fin 6))).Sized 3 ∧
      Set.CrossIntersecting (𝒜 : Set (Finset (Fin 6))) (ℬ : Set (Finset (Fin 6))) ∧
      #𝒜 = (6 - 1).choose (2 - 1) ∧
      #ℬ = (6 - 1).choose (3 - 1) ∧
      (∀ x : Fin 6, 𝒜 = starFamily x 2 ∧ ℬ = starFamily x 3 → x = 0) := by
  dsimp only
  refine ⟨inferInstance, sized_starFamily 0 2, sized_starFamily 0 3, ?_, ?_, ?_, ?_⟩
  · intro A hA B hB
    exact not_disjoint_iff.mpr ⟨0, (mem_starFamily.mp hA).2, (mem_starFamily.mp hB).2⟩
  · simpa using card_starFamily (0 : Fin 6) (by decide : 1 ≤ 2)
  · simpa using card_starFamily (0 : Fin 6) (by decide : 1 ≤ 3)
  · rintro x ⟨h𝒜, -⟩
    by_contra hx0
    have hy : ∃ y : Fin 6, y ≠ 0 ∧ y ≠ x := by
      have hsub : ((univ : Finset (Fin 6)) \ {0, x}).Nonempty :=
        card_pos.mp (by
          rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
            card_pair (Ne.symm hx0)]
          decide)
      obtain ⟨y, hy⟩ := hsub
      exact ⟨y, fun h ↦ (mem_sdiff.mp hy).2 (h ▸ mem_insert_self 0 {x}),
        fun h ↦ (mem_sdiff.mp hy).2 (mem_insert_of_mem (mem_singleton.mpr h))⟩
    obtain ⟨y, hy0, hyx⟩ := hy
    have h0y : ({0, y} : Finset (Fin 6)) ∈ starFamily (0 : Fin 6) 2 :=
      mem_starFamily.mpr ⟨card_pair hy0.symm, mem_insert_self 0 {y}⟩
    have hxy_mem := (mem_starFamily.mp (h𝒜 ▸ h0y)).2
    rcases mem_insert.mp hxy_mem with rfl | hxy'
    · exact hx0 rfl
    · exact hyx (mem_singleton.mp hxy').symm

/-- Concrete `[Nontrivial]` attainment witness on `Fin 5` for Erdős–Ko–Rado star uniqueness
(`k = 2`, `2 * 2 = 4 < 5`): `starFamily 0 2` is `2`-uniform, intersecting, has cardinality
`(5 - 1).choose (2 - 1) = 4`, and uniquely determines center `0`. -/
theorem exists_erdosKoRado_star_unique_attainment_fin_five :
    let ℱ : Finset (Finset (Fin 5)) := starFamily 0 2
    Nontrivial (Fin 5) ∧
      (ℱ : Set (Finset (Fin 5))).Sized 2 ∧
      (ℱ : Set (Finset (Fin 5))).Intersecting ∧
      #ℱ = (5 - 1).choose (2 - 1) ∧
      (∀ x : Fin 5, ℱ = starFamily x 2 → x = 0) := by
  dsimp only
  refine ⟨inferInstance, sized_starFamily 0 2, intersecting_starFamily 0 2, ?_, ?_⟩
  · simpa using card_starFamily (0 : Fin 5) (by decide : 1 ≤ 2)
  · intro x hℱ
    by_contra hx0
    have hy : ∃ y : Fin 5, y ≠ 0 ∧ y ≠ x := by
      have hsub : ((univ : Finset (Fin 5)) \ {0, x}).Nonempty :=
        card_pos.mp (by
          rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
            card_pair (Ne.symm hx0)]
          decide)
      obtain ⟨y, hy⟩ := hsub
      exact ⟨y, fun h ↦ (mem_sdiff.mp hy).2 (h ▸ mem_insert_self 0 {x}),
        fun h ↦ (mem_sdiff.mp hy).2 (mem_insert_of_mem (mem_singleton.mpr h))⟩
    obtain ⟨y, hy0, hyx⟩ := hy
    have h0y : ({0, y} : Finset (Fin 5)) ∈ starFamily (0 : Fin 5) 2 :=
      mem_starFamily.mpr ⟨card_pair hy0.symm, mem_insert_self 0 {y}⟩
    have hxy_mem := (mem_starFamily.mp (hℱ ▸ h0y)).2
    rcases mem_insert.mp hxy_mem with rfl | hxy'
    · exact hx0 rfl
    · exact hyx (mem_singleton.mp hxy').symm

/-- **Boundary Counterexample at `r + s = n` on `Fin 5`** (`r = 2`, `s = 3`, `2 + 3 = 5`):
the `4`-cycle `𝒜 = {{0, 1}, {1, 2}, {2, 3}, {3, 0}}` and the complement-avoiding `3`-uniform family
`ℬ = {{0, 1, 2}, {1, 2, 3}, {2, 3, 0}, {3, 0, 1}, {0, 2, 4}, {1, 3, 4}}` are cross-intersecting of
cardinalities `(5 - 1).choose (2 - 1) = 4` and `(5 - 1).choose (3 - 1) = 6`, yet neither `𝒜` nor
`ℬ` is a star family. -/
theorem exists_non_star_crossIntersecting_add_eq_fin_five :
    let 𝒜 : Finset (Finset (Fin 5)) := {{0, 1}, {1, 2}, {2, 3}, {3, 0}}
    let ℬ : Finset (Finset (Fin 5)) :=
      {{0, 1, 2}, {1, 2, 3}, {2, 3, 0}, {3, 0, 1}, {0, 2, 4}, {1, 3, 4}}
    Nontrivial (Fin 5) ∧
      (𝒜 : Set (Finset (Fin 5))).Sized 2 ∧
      (ℬ : Set (Finset (Fin 5))).Sized 3 ∧
      Set.CrossIntersecting (𝒜 : Set (Finset (Fin 5))) (ℬ : Set (Finset (Fin 5))) ∧
      #𝒜 = (5 - 1).choose (2 - 1) ∧
      #ℬ = (5 - 1).choose (3 - 1) ∧
      (∀ x : Fin 5, 𝒜 ≠ starFamily x 2) ∧
      (∀ x : Fin 5, ℬ ≠ starFamily x 3) := by
  dsimp only
  set 𝒜 : Finset (Finset (Fin 5)) := {{0, 1}, {1, 2}, {2, 3}, {3, 0}}
  set ℬ : Finset (Finset (Fin 5)) :=
    {{0, 1, 2}, {1, 2, 3}, {2, 3, 0}, {3, 0, 1}, {0, 2, 4}, {1, 3, 4}}
  have h𝒜_sz : ∀ A ∈ 𝒜, #A = 2 := by decide
  have hℬ_sz : ∀ B ∈ ℬ, #B = 3 := by decide
  have hcross : ∀ A ∈ 𝒜, ∀ B ∈ ℬ, ¬ Disjoint A B := by decide
  have hno_𝒜 : ∀ x : Fin 5, ∃ A ∈ 𝒜, x ∉ A := by decide
  have hno_ℬ : ∀ x : Fin 5, ∃ B ∈ ℬ, x ∉ B := by decide
  refine ⟨inferInstance, h𝒜_sz, hℬ_sz, hcross, by decide, by decide, ?_, ?_⟩
  · intro x hEq
    obtain ⟨A, hA, hxA⟩ := hno_𝒜 x
    rw [hEq] at hA
    exact hxA (mem_starFamily.mp hA).2
  · intro x hEq
    obtain ⟨B, hB, hxB⟩ := hno_ℬ x
    rw [hEq] at hB
    exact hxB (mem_starFamily.mp hB).2

/-- **Middle-Slice Non-Star Extremal Counterexample on `Fin 6`** (`n = 2 * k = 6`, `k = 3`, and
`r + s = 6` at `r = s = 3`): the `10`-triple family of `3`-subsets of `Fin 6` meeting `{0, 1, 2}`
in at least `2` elements is `3`-uniform and intersecting of maximum cardinality
`(6 - 1).choose (3 - 1) = 10`, yet is not a star family. -/
theorem exists_non_star_intersecting_middle_slice_fin_six :
    let ℱ : Finset (Finset (Fin 6)) :=
      {{0, 1, 2}, {0, 1, 3}, {0, 1, 4}, {0, 1, 5}, {0, 2, 3},
       {0, 2, 4}, {0, 2, 5}, {1, 2, 3}, {1, 2, 4}, {1, 2, 5}}
    Nontrivial (Fin 6) ∧
      (ℱ : Set (Finset (Fin 6))).Sized 3 ∧
      (ℱ : Set (Finset (Fin 6))).Intersecting ∧
      #ℱ = (6 - 1).choose (3 - 1) ∧
      (∀ x : Fin 6, ℱ ≠ starFamily x 3) := by
  dsimp only
  set ℱ : Finset (Finset (Fin 6)) :=
    {{0, 1, 2}, {0, 1, 3}, {0, 1, 4}, {0, 1, 5}, {0, 2, 3},
     {0, 2, 4}, {0, 2, 5}, {1, 2, 3}, {1, 2, 4}, {1, 2, 5}}
  have hsz : ∀ A ∈ ℱ, #A = 3 := by decide
  have hint : ∀ A ∈ ℱ, ∀ B ∈ ℱ, ¬ Disjoint A B := by decide
  have hno : ∀ x : Fin 6, ∃ A ∈ ℱ, x ∉ A := by decide
  refine ⟨inferInstance, hsz, hint, by decide, ?_⟩
  intro x hEq
  obtain ⟨A, hA, hxA⟩ := hno x
  rw [hEq] at hA
  exact hxA (mem_starFamily.mp hA).2

/-- **Middle-Slice Triangle Counterexample on `Fin 4`** (`n = 2 * k = 4`, `k = 2`):
the triangle `ℱ = {{0, 1}, {1, 2}, {0, 2}}` is `2`-uniform and intersecting of maximum cardinality
`(4 - 1).choose (2 - 1) = 3`, yet differs from `starFamily x 2` for every `x : Fin 4`. -/
theorem exists_non_star_triangle_middle_slice_fin_four :
    let ℱ : Finset (Finset (Fin 4)) := {{0, 1}, {1, 2}, {0, 2}}
    Nontrivial (Fin 4) ∧
      (ℱ : Set (Finset (Fin 4))).Sized 2 ∧
      (ℱ : Set (Finset (Fin 4))).Intersecting ∧
      #ℱ = (4 - 1).choose (2 - 1) ∧
      (∀ x : Fin 4, ℱ ≠ starFamily x 2) := by
  dsimp only
  obtain ⟨hnt, hsz, hint, hcard, -, hnot_star⟩ :=
    exists_nontrivial_non_star_sized_intersecting_fin_four
  exact ⟨hnt, hsz, hint, by simpa using hcard, hnot_star⟩

end WitnessesAndCounterexamples

end Finset

end
