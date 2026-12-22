module

public import PaperLib.Combinatorics.SetFamily.Wilson

import PaperLib.Combinatorics.SetFamily.UpwardShift

/-!
# Structure of $(k - 1)$-Intersecting Families and Nontrivial $2$-Intersecting $4$-Uniform Bounds

This module proves the structural dichotomy for $(k - 1)$-intersecting $k$-uniform set families
(every nonempty $(k - 1)$-intersecting $k$-uniform family is either trivially $(k - 1)$-intersecting
or supported inside a $(k + 1)$-element set), establishes the Ahlswede–Khachatrian upper bound
$| \mathcal{H} | \le 4 n - 15$ for all nontrivially $2$-intersecting $4$-uniform families on a
finite ground set of size $n \ge 8$ via elementary coordinate shifting, and records sharpness and
boundary witnesses at $n = 6, 7, 8$ and all $n \ge 5$.

## Main declarations

- `Finset.exists_isTriviallyTIntersecting_or_subset_card_add_one`: general structural dichotomy for
  nonempty $(k - 1)$-intersecting $k$-uniform families (`1 ≤ k`).
- `Finset.exists_common_three_or_subset_five`: the `k = 4` specialization for nonempty
  `3`-intersecting `4`-uniform families.
- `Finset.card_le_add_one_of_not_isTriviallyTIntersecting_pred`: cardinality bound `#ℋ ≤ k + 1`
  for non-trivially `(k - 1)`-intersecting `k`-uniform families.
- `Finset.card_le_four_mul_sub_fifteen_of_not_isTriviallyTIntersecting`,
  `Finset.card_le_four_mul_sub_fifteen_of_isNontriviallyTIntersecting_four`: Ahlswede–Khachatrian
  bound `#ℋ ≤ 4 * Fintype.card α - 15` for nontrivially `2`-intersecting `4`-uniform families on
  finite types of cardinality at least `8`.
- `Finset.card_akFirstFamily_two_four`, `Finset.exists_akFirstFamily_two_four_attains_bound`,
  `Finset.exists_nontrivial_two_intersecting_four_fin_eight`,
  `Finset.exists_counterexample_two_intersecting_four_fin_six`,
  `Finset.exists_counterexample_two_intersecting_four_fin_seven`,
  `Finset.exists_pred_intersecting_dichotomy_fin_five`: exact formula for the attaining
  Ahlswede–Khachatrian family and boundary/non-vacuity witnesses.
-/

@[expose] public section

namespace Finset

/-! ### 1. Structure of $(k - 1)$-intersecting $k$-uniform families -/

section PredIntersectingStructure

variable {α : Type*} [DecidableEq α]

private lemma subset_union_and_card_inter_eq_of_not_subset_inter
    {k : ℕ} {A B X : Finset α} (hA : #A = k) (hB : #B = k) (hX : #X = k)
    (hQcard : #(A ∩ B) = k - 1) (hAX : k - 1 ≤ #(A ∩ X)) (hBX : k - 1 ≤ #(B ∩ X))
    (hnot : ¬ A ∩ B ⊆ X) :
    #(A ∩ B ∩ X) = k - 2 ∧ X ⊆ A ∪ B := by
  set Q := A ∩ B
  have hQne : Q.Nonempty := by
    by_contra hemp
    exact hnot (by rw [not_nonempty_iff_eq_empty.mp hemp]; exact empty_subset X)
  have hk2 : 2 ≤ k := by have := card_pos.mpr hQne; omega
  have hQX_lt : #(Q ∩ X) < #Q :=
    card_lt_card (ssubset_iff_subset_ne.mpr ⟨inter_subset_left, fun heq ↦
      hnot (heq ▸ inter_subset_right)⟩)
  have hAQ_card : #(A \ Q) = 1 := by
    rw [card_sdiff_of_subset inter_subset_left, hA, hQcard]; omega
  have hBQ_card : #(B \ Q) = 1 := by
    rw [card_sdiff_of_subset inter_subset_right, hB, hQcard]; omega
  have hsplit : ∀ S : Finset α, #(S ∩ X) ≤ #(Q ∩ X) + #((S \ Q) ∩ X) := fun S ↦
    (card_le_card fun x hx ↦ by
      rcases mem_inter.mp hx with ⟨hxS, hxX⟩
      exact if hxQ : x ∈ Q then mem_union_left _ (mem_inter.mpr ⟨hxQ, hxX⟩)
        else mem_union_right _ (mem_inter.mpr ⟨mem_sdiff.mpr ⟨hxS, hxQ⟩, hxX⟩)).trans
      (card_union_le _ _)
  have hAX_le := hsplit A
  have hBX_le := hsplit B
  have hAQX_le : #((A \ Q) ∩ X) ≤ 1 := (card_le_card inter_subset_left).trans_eq hAQ_card
  have hBQX_le : #((B \ Q) ∩ X) ≤ 1 := (card_le_card inter_subset_left).trans_eq hBQ_card
  have hQX_eq : #(Q ∩ X) = k - 2 := by omega
  have hAQ_sub : A \ Q ⊆ X :=
    (eq_of_subset_of_card_le (s := (A \ Q) ∩ X) (t := A \ Q) inter_subset_left
      (by omega)).symm ▸ inter_subset_right
  have hBQ_sub : B \ Q ⊆ X :=
    (eq_of_subset_of_card_le (s := (B \ Q) ∩ X) (t := B \ Q) inter_subset_left
      (by omega)).symm ▸ inter_subset_right
  have hd1 : Disjoint (Q ∩ X) (A \ Q) := disjoint_sdiff_self_right.mono_left inter_subset_left
  have hd2 : Disjoint ((Q ∩ X) ∪ (A \ Q)) (B \ Q) := by
    refine disjoint_union_left.mpr ⟨disjoint_sdiff_self_right.mono_left inter_subset_left, ?_⟩
    rw [disjoint_left]; intro x hxA hxB
    exact (mem_sdiff.mp hxA).2 (mem_inter.mpr ⟨(mem_sdiff.mp hxA).1, (mem_sdiff.mp hxB).1⟩)
  have hsub_X : (Q ∩ X) ∪ (A \ Q) ∪ (B \ Q) ⊆ X :=
    union_subset (union_subset inter_subset_right hAQ_sub) hBQ_sub
  have hsub_W : (Q ∩ X) ∪ (A \ Q) ∪ (B \ Q) ⊆ A ∪ B :=
    union_subset
      (union_subset (inter_subset_left.trans (inter_subset_left.trans subset_union_left))
        (sdiff_subset.trans subset_union_left))
      (sdiff_subset.trans subset_union_right)
  have hcard_u : #((Q ∩ X) ∪ (A \ Q) ∪ (B \ Q)) = k := by
    rw [card_union_of_disjoint hd2, card_union_of_disjoint hd1, hQX_eq, hAQ_card, hBQ_card]; omega
  exact ⟨hQX_eq, (eq_of_subset_of_card_le hsub_X (by omega)) ▸ hsub_W⟩

/-- **Structure of $(k - 1)$-intersecting $k$-uniform families**: every nonempty `k`-sized
`(k - 1)`-intersecting finite family (`1 ≤ k`) is either trivially `(k - 1)`-intersecting or
contained in the power set of a `(k + 1)`-element set. -/
theorem exists_isTriviallyTIntersecting_or_subset_card_add_one
    {k : ℕ} (hk : 1 ≤ k) {ℋ : Finset (Finset α)} (hne : ℋ.Nonempty)
    (hsized : (ℋ : Set (Finset α)).Sized k)
    (hint : (ℋ : Set (Finset α)).IsTIntersecting (k - 1)) :
    (ℋ : Set (Finset α)).IsTriviallyTIntersecting (k - 1) ∨
      ∃ W : Finset α, #W = k + 1 ∧ ∀ F ∈ ℋ, F ⊆ W := by
  obtain ⟨A, hA⟩ := hne
  have hAk : #A = k := hsized hA
  by_cases hsing : ∀ B ∈ ℋ, B = A
  · obtain ⟨Q, hQA, hQcard⟩ := exists_subset_card_eq (s := A) (by omega : k - 1 ≤ #A)
    exact Or.inl ⟨Q, hQcard, fun F hF ↦ (hsing F hF) ▸ hQA⟩
  · push Not at hsing
    obtain ⟨B, hB, hBA⟩ := hsing
    have hBk : #B = k := hsized hB
    set Q := A ∩ B; set W := A ∪ B
    have hQ_lt : #Q < k := by
      rw [← hAk]
      exact card_lt_card (ssubset_iff_subset_ne.mpr ⟨inter_subset_left, fun heq ↦
        hBA (eq_of_subset_of_card_le (heq ▸ inter_subset_right) (by omega)).symm⟩)
    have hQ_ge : k - 1 ≤ #Q := hint hA hB
    have hQcard : #Q = k - 1 := by omega
    have hWcard : #W = k + 1 := by
      have hcard := card_union_add_card_inter A B; change #W + #Q = #A + #B at hcard; omega
    by_cases hallQ : ∀ F ∈ ℋ, Q ⊆ F
    · exact Or.inl ⟨Q, hQcard, fun _F hF ↦ hallQ _ hF⟩
    · right; push Not at hallQ
      obtain ⟨C, hC, hCnot⟩ := hallQ
      obtain ⟨hQC_eq, hCW⟩ := subset_union_and_card_inter_eq_of_not_subset_inter
        hAk hBk (hsized hC) hQcard (hint hA hC) (hint hB hC) hCnot
      refine ⟨W, hWcard, fun F hF ↦ ?_⟩
      by_cases hQF : Q ⊆ F
      · by_contra hFW; rw [subset_iff] at hFW; push Not at hFW
        obtain ⟨x, hxF, hxW⟩ := hFW
        have hxQ : x ∉ Q := fun hx ↦ hxW (mem_union_left B (mem_inter.mp hx).1)
        have hF_eq : insert x Q = F := eq_of_subset_of_card_le (insert_subset_iff.mpr ⟨hxF, hQF⟩)
          (by rw [card_insert_of_notMem hxQ, hQcard, hsized hF]; omega)
        have hFC : F ∩ C = Q ∩ C := by
          rw [← hF_eq, insert_inter_of_notMem (fun hx ↦ hxW (hCW hx))]
        have hFC_ge : k - 1 ≤ #(F ∩ C) := hint hF hC
        have hQne : Q.Nonempty := by
          by_contra hemp
          exact hCnot (by rw [not_nonempty_iff_eq_empty.mp hemp]; exact empty_subset C)
        have hk2 : 2 ≤ k := by have := card_pos.mpr hQne; omega
        rw [hFC, hQC_eq] at hFC_ge; omega
      · exact (subset_union_and_card_inter_eq_of_not_subset_inter
          hAk hBk (hsized hF) hQcard (hint hA hF) (hint hB hF) hQF).2

/-- Specialization of `exists_isTriviallyTIntersecting_or_subset_card_add_one` to `k = 4`: every
nonempty `4`-sized `3`-intersecting family either shares a common `3`-element subset or lies
inside a `5`-element set. -/
theorem exists_common_three_or_subset_five {ℋ : Finset (Finset α)} (hne : ℋ.Nonempty)
    (hsized : (ℋ : Set (Finset α)).Sized 4)
    (hint : (ℋ : Set (Finset α)).IsTIntersecting 3) :
    (∃ Q : Finset α, #Q = 3 ∧ ∀ F ∈ ℋ, Q ⊆ F) ∨
      (∃ W : Finset α, #W = 5 ∧ ∀ F ∈ ℋ, F ⊆ W) :=
  (exists_isTriviallyTIntersecting_or_subset_card_add_one (by omega : 1 ≤ 4) hne hsized hint).imp
    (fun h ↦ let ⟨Q, hQ, hQF⟩ := Set.isTriviallyTIntersecting_iff.mp h
      ⟨Q, hQ, fun F hF ↦ hQF hF⟩) id

/-- Every `k`-sized `(k - 1)`-intersecting family (`1 ≤ k`) that is not trivially
`(k - 1)`-intersecting has cardinality at most `k + 1`. -/
theorem card_le_add_one_of_not_isTriviallyTIntersecting_pred
    {k : ℕ} (hk : 1 ≤ k) {ℋ : Finset (Finset α)}
    (hsized : (ℋ : Set (Finset α)).Sized k)
    (hint : (ℋ : Set (Finset α)).IsTIntersecting (k - 1))
    (hnt : ¬ (ℋ : Set (Finset α)).IsTriviallyTIntersecting (k - 1)) :
    #ℋ ≤ k + 1 := by
  by_cases hne : ℋ.Nonempty
  · rcases exists_isTriviallyTIntersecting_or_subset_card_add_one hk hne hsized hint with
      htriv | ⟨W, hW, hsub⟩
    · exact (hnt htriv).elim
    · have hsub' : ℋ ⊆ W.powersetCard k := fun F hF ↦ mem_powersetCard.mpr ⟨hsub F hF, hsized hF⟩
      calc #ℋ ≤ #(W.powersetCard k) := card_le_card hsub'
        _ = (k + 1).choose k := by rw [card_powersetCard, hW]
        _ = k + 1 := by rw [← Nat.choose_symm (Nat.le_succ k), show k + 1 - k = 1 by omega]; simp
  · rw [not_nonempty_iff_eq_empty.mp hne, card_empty]; omega

end PredIntersectingStructure

/-! ### 2. Auxiliary graph bounds for 2-uniform cross-intersecting families -/

section TwoUniformHelpers

private lemma exists_pair_of_mem_card_two {α : Type*} [DecidableEq α] {e : Finset α} {x : α}
    (hx : x ∈ e) (he : #e = 2) : ∃ y, x ≠ y ∧ e = {x, y} := by
  obtain ⟨y, hy⟩ := card_eq_one.mp (by rw [card_erase_of_mem hx, he] : #(e.erase x) = 1)
  have h := insert_erase hx; rw [hy] at h
  exact ⟨y, (ne_of_mem_erase (hy ▸ mem_singleton_self y)).symm, h.symm⟩

private lemma card_filter_mem_pair_le {α : Type*} {U : Finset α} {x : α}
    (hx : x ∈ U) {𝒞 : Finset (Finset α)} (hsub : 𝒞 ⊆ U.powersetCard 2)
    (hmem : ∀ e ∈ 𝒞, x ∈ e) :
    #𝒞 ≤ #U - 1 := by
  classical
  have himg : 𝒞 ⊆ (U.erase x).image (fun y ↦ ({x, y} : Finset α)) := fun e he ↦ by
    obtain ⟨heU, he2⟩ := mem_powersetCard.mp (hsub he)
    obtain ⟨y, hxy, rfl⟩ := exists_pair_of_mem_card_two (hmem e he) he2
    exact mem_image.mpr ⟨y, mem_erase.mpr
      ⟨hxy.symm, heU (mem_insert_of_mem (mem_singleton_self y))⟩, rfl⟩
  exact ((card_le_card himg).trans card_image_le).trans_eq (card_erase_of_mem hx)

private lemma card_le_two_mul_sub_three_of_meets_edge {α : Type*}
    {U f : Finset α} (hfU : f ⊆ U) (hf2 : #f = 2) {𝒞 : Finset (Finset α)}
    (hsub : 𝒞 ⊆ U.powersetCard 2) (hmeet : ∀ e ∈ 𝒞, ¬ Disjoint e f) :
    #𝒞 ≤ 2 * #U - 3 := by
  classical
  obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp hf2
  have hxU : x ∈ U := hfU (mem_insert_self x {y})
  have hyU : y ∈ U := hfU (mem_insert_of_mem (mem_singleton_self y))
  have h2U : 2 ≤ #U := by have := card_le_card hfU; rwa [card_pair hxy] at this
  have hpart := card_filter_add_card_filter_not (s := 𝒞) (fun e ↦ x ∈ e)
  have h1 := card_filter_mem_pair_le hxU ((filter_subset _ _).trans hsub)
    (fun _ he ↦ (mem_filter.mp he).2)
  have h2 : #{e ∈ 𝒞 | x ∉ e} ≤ #U - 2 := by
    have hsub2 : {e ∈ 𝒞 | x ∉ e} ⊆ (U.erase x).powersetCard 2 := fun e he ↦ by
      obtain ⟨he𝒞, hxe⟩ := mem_filter.mp he
      obtain ⟨heU, he2⟩ := mem_powersetCard.mp (hsub he𝒞)
      exact mem_powersetCard.mpr ⟨subset_erase.mpr ⟨heU, hxe⟩, he2⟩
    have hmem2 : ∀ e ∈ {e ∈ 𝒞 | x ∉ e}, y ∈ e := fun e he ↦ by
      obtain ⟨he𝒞, hxe⟩ := mem_filter.mp he
      obtain ⟨z, hze, hzf⟩ := not_disjoint_iff.mp (hmeet e he𝒞)
      exact (mem_insert.mp hzf).elim (fun h ↦ (hxe (h ▸ hze)).elim)
        (fun h ↦ mem_singleton.mp h ▸ hze)
    have hle := card_filter_mem_pair_le (mem_erase.mpr ⟨hxy.symm, hyU⟩) hsub2 hmem2
    rwa [card_erase_of_mem hxU] at hle
  omega

private lemma card_le_max_pred_three_of_three_intersecting {α : Type*}
    {U : Finset α} {C₁ C₂ : Finset (Finset α)} (hsub₁ : C₁ ⊆ U.powersetCard 2)
    (hsub₂ : C₂ ⊆ U.powersetCard 2) (hcross : ∀ e ∈ C₁, ∀ f ∈ C₂, ¬ Disjoint e f)
    (hC₂_int : ∀ f₁ ∈ C₂, ∀ f₂ ∈ C₂, ¬ Disjoint f₁ f₂) (hC₂_ge : 3 ≤ #C₂) :
    #C₁ ≤ max (#U - 1) 3 := by
  classical
  obtain ⟨f₁, hf₁⟩ := card_pos.mp (by omega : 0 < #C₂)
  obtain ⟨f₂, hf₂⟩ := card_pos.mp (by rw [card_erase_of_mem hf₁]; omega : 0 < #(C₂.erase f₁))
  obtain ⟨f₃, hf₃⟩ := card_pos.mp
    (by rw [card_erase_of_mem hf₂, card_erase_of_mem hf₁]; omega : 0 < #((C₂.erase f₁).erase f₂))
  have hf₂C : f₂ ∈ C₂ := mem_of_mem_erase hf₂
  have hf₃C : f₃ ∈ C₂ := mem_of_mem_erase (mem_of_mem_erase hf₃)
  obtain ⟨x, hxf₁, hxf₂⟩ := not_disjoint_iff.mp (hC₂_int f₁ hf₁ f₂ hf₂C)
  have hxU : x ∈ U := (mem_powersetCard.mp (hsub₂ hf₁)).1 hxf₁
  obtain ⟨y, hxy, hf₁_eq⟩ := exists_pair_of_mem_card_two hxf₁ (mem_powersetCard.mp (hsub₂ hf₁)).2
  obtain ⟨z, hxz, hf₂_eq⟩ := exists_pair_of_mem_card_two hxf₂ (mem_powersetCard.mp (hsub₂ hf₂C)).2
  have hyz : y ≠ z := fun h ↦ ne_of_mem_erase hf₂ (by rw [hf₁_eq, hf₂_eq, h])
  by_cases hxf₃ : x ∈ f₃
  · obtain ⟨w, _, hf₃_eq⟩ := exists_pair_of_mem_card_two hxf₃ (mem_powersetCard.mp (hsub₂ hf₃C)).2
    have hwy : w ≠ y := fun h ↦ ne_of_mem_erase (mem_of_mem_erase hf₃) (by rw [hf₁_eq, hf₃_eq, h])
    have hwz : w ≠ z := fun h ↦ ne_of_mem_erase hf₃ (by rw [hf₂_eq, hf₃_eq, h])
    have hallx : ∀ e ∈ C₁, x ∈ e := fun e he ↦ by
      by_contra hxe
      have hother : ∀ {v : α} {f : Finset α}, f ∈ C₂ → f = {x, v} → v ∈ e := fun {v f} hf hfeq ↦ by
        obtain ⟨u, hue, huf⟩ := not_disjoint_iff.mp (hcross e he f hf)
        rw [hfeq, mem_insert, mem_singleton] at huf
        exact huf.elim (fun h ↦ (hxe (h ▸ hue)).elim) (fun h ↦ h ▸ hue)
      have h3 : #({y, z, w} : Finset α) ≤ #e := card_le_card
        (insert_subset_iff.mpr ⟨hother hf₁ hf₁_eq,
          insert_subset_iff.mpr ⟨hother hf₂C hf₂_eq,
            singleton_subset_iff.mpr (hother hf₃C hf₃_eq)⟩⟩)
      have hc3 : #({y, z, w} : Finset α) = 3 := by
        rw [card_insert_of_notMem (by simp [hyz, hwy.symm]), card_pair hwz.symm]
      have he2 : #e = 2 := (mem_powersetCard.mp (hsub₁ he)).2
      omega
    exact (card_filter_mem_pair_le hxU hsub₁ hallx).trans (le_max_left _ _)
  · have hmiss : ∀ {v : α} {f : Finset α}, f ∈ C₂ → f = {x, v} → v ∈ f₃ := fun {v f} hf hfeq ↦ by
      obtain ⟨u, huf₃, huf⟩ := not_disjoint_iff.mp (hC₂_int f₃ hf₃C f hf)
      rw [hfeq, mem_insert, mem_singleton] at huf
      exact huf.elim (fun h ↦ (hxf₃ (h ▸ huf₃)).elim) (fun h ↦ h ▸ huf₃)
    have hf₃_eq : f₃ = {y, z} := (eq_of_subset_of_card_le
      (insert_subset_iff.mpr ⟨hmiss hf₁ hf₁_eq, singleton_subset_iff.mpr (hmiss hf₂C hf₂_eq)⟩)
      (by rw [card_pair hyz, (mem_powersetCard.mp (hsub₂ hf₃C)).2])).symm
    have hsubT : C₁ ⊆ ({x, y, z} : Finset α).powersetCard 2 := fun e he ↦ by
      have he2 : #e = 2 := (mem_powersetCard.mp (hsub₁ he)).2
      refine mem_powersetCard.mpr ⟨?_, he2⟩
      by_contra hnot; rw [subset_iff] at hnot; push Not at hnot
      obtain ⟨a, hae, haT⟩ := hnot
      simp only [mem_insert, mem_singleton, not_or] at haT
      obtain ⟨b, _, he_eq⟩ := exists_pair_of_mem_card_two hae he2
      have hb_in : ∀ {f : Finset α}, f ∈ C₂ → f ⊆ {x, y, z} → b ∈ f := fun {f} hf hfT ↦ by
        obtain ⟨u, hue, huf⟩ := not_disjoint_iff.mp (hcross e he f hf)
        rcases mem_insert.mp (he_eq ▸ hue) with rfl | h
        · have hu := hfT huf; simp only [mem_insert, mem_singleton] at hu
          rcases hu with h | h | h
          · exact (haT.1 h).elim
          · exact (haT.2.1 h).elim
          · exact (haT.2.2 h).elim
        · exact mem_singleton.mp h ▸ huf
      have hb1 : b ∈ f₁ := hb_in hf₁ (hf₁_eq ▸ insert_subset (mem_insert_self x _)
        (singleton_subset_iff.mpr (mem_insert_of_mem (mem_insert_self y _))))
      have hb2 : b ∈ f₂ := hb_in hf₂C (hf₂_eq ▸ insert_subset (mem_insert_self x _)
        (singleton_subset_iff.mpr (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self z)))))
      have hb3 : b ∈ f₃ := hb_in hf₃C (by rw [hf₃_eq]; exact subset_insert x {y, z})
      rw [hf₁_eq, mem_insert, mem_singleton] at hb1
      rw [hf₂_eq, mem_insert, mem_singleton] at hb2
      rw [hf₃_eq, mem_insert, mem_singleton] at hb3
      rcases hb1 with rfl | rfl <;> rcases hb2 with h2 | h2 <;> rcases hb3 with h3 | h3 <;>
        first | exact hxy h3 | exact hxz h3 | exact hxy h2.symm | exact hyz h2
    have hc3 : #({x, y, z} : Finset α) = 3 := by
      rw [card_insert_of_notMem (by simp [hxy, hxz]), card_pair hyz]
    calc #C₁ ≤ #(powersetCard 2 ({x, y, z} : Finset α)) := card_le_card hsubT
      _ = 3 := by rw [card_powersetCard, hc3]; rfl
      _ ≤ max (#U - 1) 3 := le_max_right _ _

private lemma card_add_card_le_of_nonempty_crossIntersecting_two {α : Type*}
    {U : Finset α} (hU : 4 ≤ #U) {𝒜 ℬ : Finset (Finset α)} (h𝒜sub : 𝒜 ⊆ U.powersetCard 2)
    (hℬsub : ℬ ⊆ U.powersetCard 2) (h𝒜ne : 𝒜.Nonempty) (hℬne : ℬ.Nonempty)
    (hcross : ∀ e ∈ 𝒜, ∀ f ∈ ℬ, ¬ Disjoint e f) :
    #𝒜 + #ℬ ≤ 2 * #U + 1 := by
  classical
  have hdisj_bound : ∀ {𝒳 𝒴 : Finset (Finset α)},
      𝒳 ⊆ U.powersetCard 2 → 𝒴 ⊆ U.powersetCard 2 → 𝒴.Nonempty →
      (∀ e ∈ 𝒳, ∀ f ∈ 𝒴, ¬ Disjoint e f) →
      (∃ e₁ ∈ 𝒳, ∃ e₂ ∈ 𝒳, Disjoint e₁ e₂) → #𝒳 + #𝒴 ≤ 2 * #U + 1 := by
    intro 𝒳 𝒴 h𝒳sub h𝒴sub h𝒴ne hcr ⟨e₁, he₁, e₂, he₂, hdisj⟩
    have h𝒴_le4 : #𝒴 ≤ 4 := by
      have himg : 𝒴 ⊆ (e₁ ×ˢ e₂).image (fun p ↦ ({p.1, p.2} : Finset α)) := fun f hf ↦ by
        obtain ⟨x, hxe₁, hxf⟩ := not_disjoint_iff.mp (hcr e₁ he₁ f hf)
        obtain ⟨y, hye₂, hyf⟩ := not_disjoint_iff.mp (hcr e₂ he₂ f hf)
        have hxy : x ≠ y := fun h ↦ (disjoint_left.mp hdisj hxe₁) (h ▸ hye₂)
        exact mem_image.mpr ⟨(x, y), mem_product.mpr ⟨hxe₁, hye₂⟩,
          eq_of_subset_of_card_le (insert_subset_iff.mpr ⟨hxf, singleton_subset_iff.mpr hyf⟩)
            (by rw [card_pair hxy, (mem_powersetCard.mp (h𝒴sub hf)).2])⟩
      calc #𝒴 ≤ #((e₁ ×ˢ e₂).image (fun p ↦ ({p.1, p.2} : Finset α))) := card_le_card himg
        _ ≤ #(e₁ ×ˢ e₂) := card_image_le
        _ = 4 := by rw [card_product, (mem_powersetCard.mp (h𝒳sub he₁)).2,
            (mem_powersetCard.mp (h𝒳sub he₂)).2]
    obtain ⟨f₀, hf₀⟩ := h𝒴ne
    obtain ⟨hf₀U, hf₀2⟩ := mem_powersetCard.mp (h𝒴sub hf₀)
    have h𝒳_le := card_le_two_mul_sub_three_of_meets_edge hf₀U hf₀2 h𝒳sub
      (fun e he ↦ hcr e he f₀ hf₀)
    omega
  have hint_le : ∀ {𝒳 : Finset (Finset α)}, 𝒳 ⊆ U.powersetCard 2 →
      (∀ e₁ ∈ 𝒳, ∀ e₂ ∈ 𝒳, ¬ Disjoint e₁ e₂) → #𝒳 ≤ #U - 1 := fun {𝒳} h𝒳sub h𝒳int ↦ by
    by_cases h3 : 3 ≤ #𝒳
    · have := card_le_max_pred_three_of_three_intersecting h𝒳sub h𝒳sub h𝒳int h𝒳int h3; omega
    · omega
  by_cases h𝒜disj : ∃ e₁ ∈ 𝒜, ∃ e₂ ∈ 𝒜, Disjoint e₁ e₂
  · exact hdisj_bound h𝒜sub hℬsub hℬne hcross h𝒜disj
  · by_cases hℬdisj : ∃ f₁ ∈ ℬ, ∃ f₂ ∈ ℬ, Disjoint f₁ f₂
    · rw [add_comm]
      exact hdisj_bound hℬsub h𝒜sub h𝒜ne (fun f hf e he hd ↦ hcross e he f hf hd.symm) hℬdisj
    · push Not at h𝒜disj hℬdisj
      have := hint_le h𝒜sub h𝒜disj; have := hint_le hℬsub hℬdisj; omega

private lemma card_crossIntersecting_five_bound {α : Type*} {S : Finset α}
    (hS : #S = 5) {C₁ C₂ : Finset (Finset α)} (hsub₁ : C₁ ⊆ S.powersetCard 2)
    (hC₂₁ : C₂ ⊆ C₁) (hcross : ∀ e ∈ C₁, ∀ f ∈ C₂, ¬ Disjoint e f) {n : ℕ} (hn : 8 ≤ n) :
    5 + #C₁ + (n - 6) * #C₂ ≤ 4 * n - 15 := by
  classical
  have hsub₂ : C₂ ⊆ S.powersetCard 2 := hC₂₁.trans hsub₁
  have hC₂_int : ∀ f₁ ∈ C₂, ∀ f₂ ∈ C₂, ¬ Disjoint f₁ f₂ :=
    fun f₁ hf₁ f₂ hf₂ ↦ hcross f₁ (hC₂₁ hf₁) f₂ hf₂
  by_cases h0 : #C₂ = 0
  · have hC₁_le : #C₁ ≤ 10 :=
      (card_le_card hsub₁).trans (by rw [card_powersetCard, hS]; decide)
    rw [h0]; omega
  · by_cases h1 : #C₂ = 1
    · obtain ⟨f, hf⟩ := card_pos.mp (by omega : 0 < #C₂)
      obtain ⟨hfS, hf2⟩ := mem_powersetCard.mp (hsub₂ hf)
      have := card_le_two_mul_sub_three_of_meets_edge hfS hf2 hsub₁ (fun e he ↦ hcross e he f hf)
      rw [h1]; omega
    · by_cases h2 : #C₂ = 2
      · obtain ⟨f₁, f₂, hf₁₂, hC₂eq⟩ := card_eq_two.mp h2
        have hf₁ : f₁ ∈ C₂ := hC₂eq ▸ mem_insert_self f₁ {f₂}
        have hf₂ : f₂ ∈ C₂ := hC₂eq ▸ mem_insert_of_mem (mem_singleton_self f₂)
        obtain ⟨x, hxf₁, hxf₂⟩ := not_disjoint_iff.mp (hC₂_int f₁ hf₁ f₂ hf₂)
        have hxS : x ∈ S := (mem_powersetCard.mp (hsub₂ hf₁)).1 hxf₁
        obtain ⟨y, _, hf₁_eq⟩ :=
          exists_pair_of_mem_card_two hxf₁ (mem_powersetCard.mp (hsub₂ hf₁)).2
        obtain ⟨z, _, hf₂_eq⟩ :=
          exists_pair_of_mem_card_two hxf₂ (mem_powersetCard.mp (hsub₂ hf₂)).2
        have hyz : y ≠ z := fun h ↦ hf₁₂ (by rw [hf₁_eq, hf₂_eq, h])
        have hpart := card_filter_add_card_filter_not (s := C₁) (fun e ↦ x ∈ e)
        have h_in := card_filter_mem_pair_le hxS ((filter_subset _ _).trans hsub₁)
          (fun _ he ↦ (mem_filter.mp he).2)
        have h_out : #{e ∈ C₁ | x ∉ e} ≤ 1 := by
          have hsub_s : {e ∈ C₁ | x ∉ e} ⊆ ({{y, z}} : Finset (Finset α)) := fun e he ↦ by
            obtain ⟨heC₁, hxe⟩ := mem_filter.mp he
            have hother : ∀ {v : α} {f : Finset α}, f ∈ C₂ → f = {x, v} → v ∈ e :=
              fun {v f} hf hfeq ↦ by
                obtain ⟨u, hue, huf⟩ := not_disjoint_iff.mp (hcross e heC₁ f hf)
                rw [hfeq, mem_insert, mem_singleton] at huf
                exact huf.elim (fun h ↦ (hxe (h ▸ hue)).elim) (fun h ↦ h ▸ hue)
            exact mem_singleton.mpr (eq_of_subset_of_card_le
              (insert_subset_iff.mpr
                ⟨hother hf₁ hf₁_eq, singleton_subset_iff.mpr (hother hf₂ hf₂_eq)⟩)
              (by rw [card_pair hyz, (mem_powersetCard.mp (hsub₁ heC₁)).2])).symm
          exact (card_le_card hsub_s).trans_eq (card_singleton _)
        rw [h2]; omega
      · have hC₁_le : #C₁ ≤ 4 := by
          have := card_le_max_pred_three_of_three_intersecting hsub₁ hsub₂ hcross hC₂_int (by omega)
          omega
        have hmul := Nat.mul_le_mul_left (n - 6) ((card_le_card hC₂₁).trans hC₁_le)
        omega

end TwoUniformHelpers

/-! ### 3. Ahlswede–Khachatrian bound for nontrivially $2$-intersecting $4$-uniform families -/

section NontrivialTwoIntersectingFour

private lemma isCoordLe_zero_two_three_four {n : ℕ} (hn : 8 ≤ n) {A : Finset (Fin n)}
    (hA4 : #A = 4) (hAnot : ¬ ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin n)) ⊆ A) :
    IsCoordLe ({⟨0, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩} : Finset (Fin n))
      A := by
  let v0 : Fin n := ⟨0, by omega⟩; let v1 : Fin n := ⟨1, by omega⟩
  let v2 : Fin n := ⟨2, by omega⟩; let v3 : Fin n := ⟨3, by omega⟩
  let v4 : Fin n := ⟨4, by omega⟩; let A0 : Finset (Fin n) := {v0, v2, v3, v4}
  have hA0_card : #A0 = 4 := by
    rw [card_insert_of_notMem (by simp [Fin.ext_iff, v0, v2, v3, v4]),
      card_insert_of_notMem (by simp [Fin.ext_iff, v2, v3, v4]),
      card_pair (by simp [Fin.ext_iff, v3, v4])]
  rw [isCoordLe_iff_card_filter_le]
  refine ⟨hA0_card.trans hA4.symm, fun m ↦ ?_⟩
  by_cases hm4 : 4 ≤ m.val
  · have hA0_all : {x ∈ A0 | x ≤ m} = A0 := filter_eq_self.mpr fun x hx ↦ by
      simp only [A0, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;>
        exact Fin.le_iff_val_le_val.mpr (by dsimp [v0, v2, v3, v4]; omega)
    rw [hA0_all, hA0_card, ← hA4]; exact card_le_card (filter_subset _ _)
  · by_cases hm0 : m.val = 0
    · have hm_eq : m = v0 := Fin.ext hm0; subst hm_eq
      have hsub0 : {x ∈ A | x ≤ v0} ⊆ {v0} := fun x hx ↦ mem_singleton.mpr (Fin.ext (by
        have := Fin.le_iff_val_le_val.mp (mem_filter.mp hx).2; change x.val ≤ 0 at this; omega))
      exact ((card_le_card hsub0).trans_eq (card_singleton _)).trans (Nat.one_le_iff_ne_zero.mpr
        (card_ne_zero.mpr ⟨v0, mem_filter.mpr ⟨mem_insert_self v0 _, le_rfl⟩⟩))
    · obtain ⟨u, hu01, huA⟩ : ∃ u ∈ ({v0, v1} : Finset (Fin n)), u ∉ A := by
        rw [subset_iff] at hAnot; push Not at hAnot; exact hAnot
      have hum : u ≤ m := by
        simp only [mem_insert, mem_singleton] at hu01
        rcases hu01 with rfl | rfl <;> exact Fin.le_iff_val_le_val.mpr (by dsimp [v0, v1]; omega)
      let prefixM : Finset (Fin n) := {x : Fin n | x ≤ m}
      have hfin_le : #prefixM = m.val + 1 := by
        have hbij : prefixM = (range (m.val + 1)).attach.image
            (fun k ↦ (⟨k.val, by have := mem_range.mp k.property; omega⟩ : Fin n)) := by
          ext x; simp only [prefixM, mem_filter, mem_univ, true_and, mem_image, mem_attach,
            Subtype.exists, mem_range, Fin.le_iff_val_le_val]
          exact ⟨fun hx ↦ ⟨x.val, by omega, rfl⟩, fun ⟨k, hk, hkx⟩ ↦ by subst hkx; dsimp; omega⟩
        rw [hbij, card_image_of_injective _ (fun a b h ↦ Subtype.ext (congrArg Fin.val h)),
          card_attach, card_range]
      have hcard_le_val : #{x ∈ A | x ≤ m} ≤ m.val := by
        have hsub_u : {x ∈ A | x ≤ m} ⊆ prefixM.erase u := fun x hx ↦ by
          obtain ⟨hxA, hxm⟩ := mem_filter.mp hx
          exact mem_erase.mpr ⟨fun h ↦ huA (h ▸ hxA), mem_filter.mpr ⟨mem_univ x, hxm⟩⟩
        exact (card_le_card hsub_u).trans (by
          rw [card_erase_of_mem (mem_filter.mpr ⟨mem_univ u, hum⟩), hfin_le]; omega)
      have hA0_ge : m.val ≤ #{x ∈ A0 | x ≤ m} := by
        have hm123 : m.val = 1 ∨ m.val = 2 ∨ m.val = 3 := by omega
        rcases hm123 with h1 | h2 | h3
        · have hv0m : v0 ∈ {x ∈ A0 | x ≤ m} :=
            mem_filter.mpr ⟨mem_insert_self v0 _, Fin.le_iff_val_le_val.mpr (by dsimp [v0]; omega)⟩
          have := card_pos.mpr ⟨v0, hv0m⟩; omega
        · have hsub2 : ({v0, v2} : Finset (Fin n)) ⊆ {x ∈ A0 | x ≤ m} := fun x hx ↦ by
            simp only [mem_insert, mem_singleton] at hx
            rcases hx with rfl | rfl <;> exact mem_filter.mpr ⟨by simp [A0],
              Fin.le_iff_val_le_val.mpr (by dsimp [v0, v2]; omega)⟩
          have := card_le_card hsub2; rw [card_pair (by simp [Fin.ext_iff, v0, v2])] at this; omega
        · have hsub3 : ({v0, v2, v3} : Finset (Fin n)) ⊆ {x ∈ A0 | x ≤ m} := fun x hx ↦ by
            simp only [mem_insert, mem_singleton] at hx
            rcases hx with rfl | rfl | rfl <;> exact mem_filter.mpr ⟨by simp [A0],
              Fin.le_iff_val_le_val.mpr (by dsimp [v0, v2, v3]; omega)⟩
          have := card_le_card hsub3
          rw [card_insert_of_notMem (by simp [Fin.ext_iff, v0, v2, v3]),
            card_pair (by simp [Fin.ext_iff, v2, v3])] at this; omega
      exact hcard_le_val.trans hA0_ge

private lemma card_filter_not_subset_le_of_leftCompressed {n : ℕ} (hn : 8 ≤ n)
    {ℋ : Finset (Finset (Fin n))} (hsized : (ℋ : Set (Finset (Fin n))).Sized 4)
    (hlc : IsLeftCompressed ℋ) {S5 : Finset (Fin n)} (hS5_mem : ∀ x : Fin n, x ∈ S5 ↔ x.val < 5)
    (hmeet3 : ∀ F ∈ ℋ, 3 ≤ #(F ∩ S5)) :
    #{F ∈ ℋ | ¬ F ⊆ S5} ≤ #{T ∈ S5.powersetCard 3 | insert ⟨5, by omega⟩ T ∈ ℋ} +
      (n - 6) * #{T ∈ S5.powersetCard 3 | insert ⟨6, by omega⟩ T ∈ ℋ} := by
  let v5 : Fin n := ⟨5, by omega⟩; let v6 : Fin n := ⟨6, by omega⟩
  set ℋ_out := {F ∈ ℋ | ¬ F ⊆ S5}
  set 𝒯₁ := {T ∈ S5.powersetCard 3 | insert v5 T ∈ ℋ}
  set 𝒯₂ := {T ∈ S5.powersetCard 3 | insert v6 T ∈ ℋ}
  have hℋ_out_form :
      ∀ F ∈ ℋ_out, ∃ x : Fin n, 5 ≤ x.val ∧ #(F ∩ S5) = 3 ∧ F = insert x (F ∩ S5) := by
    intro F hF; obtain ⟨hFℋ, hFnot⟩ := mem_filter.mp hF
    have hF4 : #F = 4 := hsized hFℋ
    have hge3 : 3 ≤ #(F ∩ S5) := hmeet3 F hFℋ
    have hlt4 : #(F ∩ S5) < 4 := by
      by_contra hge4
      have hEq : F ∩ S5 = F := eq_of_subset_of_card_le inter_subset_left (by omega)
      exact hFnot (hEq ▸ inter_subset_right)
    obtain ⟨x, hx⟩ := card_eq_one.mp
      (by have := card_sdiff_add_card_inter F S5; omega : #(F \ S5) = 1)
    have hx_mem : x ∈ F \ S5 := hx ▸ mem_singleton_self x
    have hx5 : 5 ≤ x.val := by have := (mem_sdiff.mp hx_mem).2; rw [hS5_mem] at this; omega
    refine ⟨x, hx5, by omega, ?_⟩
    ext y; simp only [mem_insert, mem_inter]
    refine ⟨fun hyF ↦ if hyS : y ∈ S5 then Or.inr ⟨hyF, hyS⟩ else
      Or.inl (mem_singleton.mp (hx ▸ mem_sdiff.mpr ⟨hyF, hyS⟩)), ?_⟩
    rintro (rfl | ⟨hyF, _⟩)
    · exact (mem_sdiff.mp hx_mem).1
    · exact hyF
  have hpart := card_filter_add_card_filter_not (s := ℋ_out) (fun F ↦ v5 ∈ F)
  have hv5_le : #{F ∈ ℋ_out | v5 ∈ F} ≤ #𝒯₁ := by
    have himg : {F ∈ ℋ_out | v5 ∈ F} ⊆ 𝒯₁.image (insert v5) := fun F hF ↦ by
      obtain ⟨hFout, hv5F⟩ := mem_filter.mp hF
      obtain ⟨x, _, hT3, hFeq⟩ := hℋ_out_form F hFout
      have hxv5 : x = v5 := by
        have hv5_notS : v5 ∉ S5 := by simp [hS5_mem, v5]
        exact (mem_insert.mp (hFeq ▸ hv5F)).elim Eq.symm
          (fun h ↦ (hv5_notS (mem_inter.mp h).2).elim)
      subst hxv5
      exact mem_image.mpr ⟨F ∩ S5, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨inter_subset_right, hT3⟩,
        hFeq ▸ (mem_filter.mp hFout).1⟩, hFeq.symm⟩
    exact (card_le_card himg).trans card_image_le
  let X6 : Finset (Fin n) := {x : Fin n | 6 ≤ x.val}
  have hX6_card : #X6 = n - 6 := by
    have hbij : X6 = (Ico 6 n).attach.image
        (fun k ↦ (⟨k.val, (mem_Ico.mp k.property).2⟩ : Fin n)) := by
      ext x; simp only [X6, mem_filter, mem_univ, true_and, mem_image, mem_attach,
        Subtype.exists, mem_Ico]
      exact ⟨fun hx ↦ ⟨x.val, ⟨hx, x.isLt⟩, rfl⟩, fun ⟨k, hk, hkx⟩ ↦ by subst hkx; exact hk.1⟩
    rw [hbij, card_image_of_injective _ (fun a b h ↦ Subtype.ext (congrArg Fin.val h)),
      card_attach, Nat.card_Ico]
  have hv6_le : #{F ∈ ℋ_out | v5 ∉ F} ≤ (n - 6) * #𝒯₂ := by
    have himg : {F ∈ ℋ_out | v5 ∉ F} ⊆ (X6 ×ˢ 𝒯₂).image (fun p ↦ insert p.1 p.2) := fun F hF ↦ by
      obtain ⟨hFout, hv5not⟩ := mem_filter.mp hF
      obtain ⟨x, hx5, hT3, hFeq⟩ := hℋ_out_form F hFout
      have hxv5 : x ≠ v5 := fun h ↦ hv5not (hFeq ▸ h ▸ mem_insert_self _ _)
      have hx6 : 6 ≤ x.val := by have : x.val ≠ 5 := fun h ↦ hxv5 (Fin.ext h); omega
      have hT2 : F ∩ S5 ∈ 𝒯₂ := by
        refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨inter_subset_right, hT3⟩, ?_⟩
        by_cases hxv6 : x = v6
        · exact hxv6 ▸ hFeq ▸ (mem_filter.mp hFout).1
        · have hv6_lt : v6 < x := Fin.lt_def.mpr
            (by have : x.val ≠ 6 := fun h ↦ hxv6 (Fin.ext h); simp [v6]; omega)
          have hx_notT : x ∉ F ∩ S5 := fun h ↦ by
            have := (hS5_mem x).mp (mem_inter.mp h).2; omega
          have hv6_notF : v6 ∉ F := by
            rw [hFeq, mem_insert]; rintro (h | h)
            · exact hxv6 h.symm
            · have := (hS5_mem v6).mp (mem_inter.mp h).2; simp [v6] at this
          have hsh := hlc.insert_erase_mem hv6_lt (mem_filter.mp hFout).1
            (hFeq ▸ mem_insert_self x _) hv6_notF
          rwa [hFeq, erase_insert hx_notT] at hsh
      exact mem_image.mpr ⟨(x, F ∩ S5),
        mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ x, hx6⟩, hT2⟩, hFeq.symm⟩
    calc #{F ∈ ℋ_out | v5 ∉ F} ≤ #((X6 ×ˢ 𝒯₂).image (fun p ↦ insert p.1 p.2)) := card_le_card himg
      _ ≤ #(X6 ×ˢ 𝒯₂) := card_image_le
      _ = (n - 6) * #𝒯₂ := by rw [card_product, hX6_card]
  omega

private lemma card_le_four_mul_sub_fifteen_leftCompressed {n : ℕ} (hn : 8 ≤ n)
    {ℋ : Finset (Finset (Fin n))} (hsized : (ℋ : Set (Finset (Fin n))).Sized 4)
    (hint : (ℋ : Set (Finset (Fin n))).IsTIntersecting 2)
    (hnt : ¬ (ℋ : Set (Finset (Fin n))).IsTriviallyTIntersecting 2)
    (hlc : IsLeftCompressed ℋ) :
    #ℋ ≤ 4 * n - 15 := by
  let v0 : Fin n := ⟨0, by omega⟩; let v1 : Fin n := ⟨1, by omega⟩
  let v2 : Fin n := ⟨2, by omega⟩; let v3 : Fin n := ⟨3, by omega⟩
  let v4 : Fin n := ⟨4, by omega⟩; let v5 : Fin n := ⟨5, by omega⟩
  let v6 : Fin n := ⟨6, by omega⟩
  let S5 : Finset (Fin n) := {v0, v1, v2, v3, v4}
  let A0 : Finset (Fin n) := {v0, v2, v3, v4}
  have hS5_mem : ∀ x : Fin n, x ∈ S5 ↔ x.val < 5 := fun x ↦ by
    simp only [S5, mem_insert, mem_singleton, Fin.ext_iff, v0, v1, v2, v3, v4]; omega
  have hS5_card : #S5 = 5 := by
    rw [card_insert_of_notMem (by simp [Fin.ext_iff, v0, v1, v2, v3, v4]),
      card_insert_of_notMem (by simp [Fin.ext_iff, v1, v2, v3, v4]),
      card_insert_of_notMem (by simp [Fin.ext_iff, v2, v3, v4]),
      card_pair (by simp [Fin.ext_iff, v3, v4])]
  have hA0_sub : A0 ⊆ S5 := fun x hx ↦ by
    simp only [A0, S5, mem_insert, mem_singleton] at hx ⊢
    rcases hx with rfl | rfl | rfl | rfl <;> simp
  have hv1_notA0 : v1 ∉ A0 := by simp [A0, Fin.ext_iff, v0, v1, v2, v3, v4]
  have hA0_mem : A0 ∈ ℋ := by
    obtain ⟨A, hA, hAnot⟩ : ∃ A ∈ ℋ, ¬ ({v0, v1} ⊆ A) := by
      by_contra! hall
      exact hnt ⟨{v0, v1}, card_pair (by simp [Fin.ext_iff, v0, v1]), fun F hF ↦ hall F hF⟩
    exact (isCoordShifted_iff_isLeftCompressed.mpr hlc) hA
      (isCoordLe_zero_two_three_four hn (hsized hA) hAnot)
  have hmeet3 : ∀ F ∈ ℋ, 3 ≤ #(F ∩ S5) := fun F hF ↦ by
    by_contra hlt; push Not at hlt
    have h2 : 2 ≤ #(F ∩ A0) := hint hF hA0_mem
    have hsub_inter : F ∩ A0 ⊆ F ∩ S5 := inter_subset_inter_left hA0_sub
    have hle : #(F ∩ A0) ≤ #(F ∩ S5) := card_le_card hsub_inter
    have hEq : F ∩ A0 = F ∩ S5 := eq_of_subset_of_card_le hsub_inter (by omega)
    have hv1_notF : v1 ∉ F := fun hv1F ↦ hv1_notA0 (mem_inter.mp (hEq.symm ▸ mem_inter.mpr
      ⟨hv1F, (hS5_mem v1).mpr (by dsimp [v1]; omega)⟩)).2
    obtain ⟨b, hbFA, hbv0⟩ : ∃ b ∈ F ∩ A0, b ≠ v0 := by
      by_contra! hall0
      have hsub0 : F ∩ A0 ⊆ {v0} := fun b hb ↦ mem_singleton.mpr (hall0 b hb)
      have := (card_le_card hsub0).trans_eq (card_singleton v0); omega
    obtain ⟨hbF, hbA0⟩ := mem_inter.mp hbFA
    have hv1_lt_b : v1 < b := by
      simp only [A0, mem_insert, mem_singleton] at hbA0; rw [Fin.lt_def]
      rcases hbA0 with rfl | rfl | rfl | rfl
      · exact (hbv0 rfl).elim
      · exact by simp [v1, v2]
      · exact by simp [v1, v3]
      · exact by simp [v1, v4]
    have hbad := hint (hlc.insert_erase_mem hv1_lt_b hF hbF hv1_notF) hA0_mem
    rw [insert_inter_of_notMem hv1_notA0, erase_inter, card_erase_of_mem hbFA] at hbad; omega
  have hℋ_split := card_filter_add_card_filter_not (s := ℋ) (· ⊆ S5)
  have hℋ_in_le : #{F ∈ ℋ | F ⊆ S5} ≤ 5 := by
    have hsub : {F ∈ ℋ | F ⊆ S5} ⊆ S5.powersetCard 4 := fun F hF ↦
      mem_powersetCard.mpr ⟨(mem_filter.mp hF).2, hsized (mem_filter.mp hF).1⟩
    exact (card_le_card hsub).trans (by rw [card_powersetCard, hS5_card]; decide)
  set 𝒯₁ : Finset (Finset (Fin n)) := {T ∈ S5.powersetCard 3 | insert v5 T ∈ ℋ}
  set 𝒯₂ : Finset (Finset (Fin n)) := {T ∈ S5.powersetCard 3 | insert v6 T ∈ ℋ}
  have hℋ_out_le : #{F ∈ ℋ | ¬ F ⊆ S5} ≤ #𝒯₁ + (n - 6) * #𝒯₂ :=
    card_filter_not_subset_le_of_leftCompressed hn hsized hlc hS5_mem hmeet3
  have h𝒯₂₁ : 𝒯₂ ⊆ 𝒯₁ := fun T hT ↦ by
    obtain ⟨hTS, hT6⟩ := mem_filter.mp hT
    have hv5_notT : v5 ∉ T := fun h ↦ by
      have := (hS5_mem v5).mp ((mem_powersetCard.mp hTS).1 h); simp [v5] at this
    have hv6_notT : v6 ∉ T := fun h ↦ by
      have := (hS5_mem v6).mp ((mem_powersetCard.mp hTS).1 h); simp [v6] at this
    have hv56 : v5 < v6 := Fin.lt_def.mpr (by dsimp [v5, v6]; omega)
    have hmem5 := hlc.insert_erase_mem hv56 hT6 (mem_insert_self v6 T)
      (fun h ↦ (mem_insert.mp h).elim (fun heq ↦ hv56.ne heq) hv5_notT)
    rw [erase_insert hv6_notT] at hmem5; exact mem_filter.mpr ⟨hTS, hmem5⟩
  let C₁ := 𝒯₁.image (S5 \ ·); let C₂ := 𝒯₂.image (S5 \ ·)
  have hcomp_inj : ∀ {𝒯 : Finset (Finset (Fin n))}, 𝒯 ⊆ S5.powersetCard 3 →
      #(𝒯.image (S5 \ ·)) = #𝒯 := fun h𝒯 ↦ card_image_of_injOn fun T₁ hT₁ T₂ hT₂ heq ↦ by
    have := congrArg (S5 \ ·) heq
    rwa [sdiff_sdiff_eq_self (mem_powersetCard.mp (h𝒯 hT₁)).1,
      sdiff_sdiff_eq_self (mem_powersetCard.mp (h𝒯 hT₂)).1] at this
  have hC₁_sub : C₁ ⊆ S5.powersetCard 2 := fun e he ↦ by
    obtain ⟨T, hT, rfl⟩ := mem_image.mp he
    obtain ⟨hTS, hT3⟩ := mem_powersetCard.mp (mem_filter.mp hT).1
    exact mem_powersetCard.mpr ⟨sdiff_subset, by rw [card_sdiff_of_subset hTS, hS5_card, hT3]⟩
  have hcross : ∀ e ∈ C₁, ∀ f ∈ C₂, ¬ Disjoint e f := fun e he f hf ↦ by
    obtain ⟨T₁, hT₁, rfl⟩ := mem_image.mp he; obtain ⟨T₂, hT₂, rfl⟩ := mem_image.mp hf
    obtain ⟨hT₁S, hT₁3⟩ := mem_powersetCard.mp (mem_filter.mp hT₁).1
    obtain ⟨hT₂S, hT₂3⟩ := mem_powersetCard.mp (mem_filter.mp hT₂).1
    have h2 : 2 ≤ #(insert v5 T₁ ∩ insert v6 T₂) :=
      hint (mem_filter.mp hT₁).2 (mem_filter.mp hT₂).2
    have hv5_not : v5 ∉ insert v6 T₂ := fun h ↦ (mem_insert.mp h).elim
      (fun heq ↦ absurd (congrArg Fin.val heq) (by simp [v5, v6]))
      (fun hT ↦ by have := (hS5_mem v5).mp (hT₂S hT); simp [v5] at this)
    have hv6_not : v6 ∉ T₁ := fun h ↦ by
      have := (hS5_mem v6).mp (hT₁S h); simp [v6] at this
    rw [insert_inter_of_notMem hv5_not, inter_comm,
      insert_inter_of_notMem hv6_not, inter_comm] at h2
    have hu : (S5 \ T₁) ∪ (S5 \ T₂) ⊆ S5 \ (T₁ ∩ T₂) := fun x hx ↦
      (mem_union.mp hx).elim
        (fun h ↦ let ⟨h1, h2⟩ := mem_sdiff.mp h; mem_sdiff.mpr ⟨h1, fun m ↦ h2 (mem_inter.mp m).1⟩)
        (fun h ↦ let ⟨h1, h2⟩ := mem_sdiff.mp h; mem_sdiff.mpr ⟨h1, fun m ↦ h2 (mem_inter.mp m).2⟩)
    have hcard_u : #((S5 \ T₁) ∪ (S5 \ T₂)) ≤ 3 := (card_le_card hu).trans
      (by rw [card_sdiff_of_subset (inter_subset_left.trans hT₁S), hS5_card]; omega)
    have hsum := card_union_add_card_inter (S5 \ T₁) (S5 \ T₂)
    have hc1 : #(S5 \ T₁) = 2 := by rw [card_sdiff_of_subset hT₁S, hS5_card, hT₁3]
    have hc2 : #(S5 \ T₂) = 2 := by rw [card_sdiff_of_subset hT₂S, hS5_card, hT₂3]
    exact not_disjoint_iff_nonempty_inter.mpr (card_pos.mp (by omega))
  have hfinal : 5 + #𝒯₁ + (n - 6) * #𝒯₂ ≤ 4 * n - 15 := by
    have h := card_crossIntersecting_five_bound hS5_card hC₁_sub (image_subset_image h𝒯₂₁) hcross hn
    rwa [show #C₁ = #𝒯₁ from hcomp_inj (filter_subset _ _),
      show #C₂ = #𝒯₂ from hcomp_inj (filter_subset _ _)] at h
  omega

private lemma card_le_four_mul_sub_fifteen_of_coordShift_trivial {n : ℕ} (hn : 8 ≤ n)
    {i j : Fin n} (hij : i < j) {ℋ : Finset (Finset (Fin n))}
    (hsized : (ℋ : Set (Finset (Fin n))).Sized 4)
    (hint : (ℋ : Set (Finset (Fin n))).IsTIntersecting 2)
    (hnt : ¬ (ℋ : Set (Finset (Fin n))).IsTriviallyTIntersecting 2)
    (hne : coordShift i j ℋ ≠ ℋ)
    (htriv' : (coordShift i j ℋ : Set (Finset (Fin n))).IsTriviallyTIntersecting 2) :
    #ℋ ≤ 4 * n - 15 := by
  let ℋ' := coordShift i j ℋ
  have hcard' : #ℋ' = #ℋ := card_coordShift i j ℋ
  obtain ⟨P, hP2, hPsub⟩ := Set.isTriviallyTIntersecting_iff.mp htriv'
  have hstep : ∀ F ∈ ℋ, F ∉ ℋ' → i ∉ F ∧ j ∈ F ∧ insert i (F.erase j) ∈ ℋ' := fun F hF hFnot ↦ by
    have hcond : i ∉ F ∧ j ∈ F ∧ insert i (F.erase j) ∉ ℋ := by
      by_contra hnot; apply hFnot
      refine mem_coordShift.mpr (Or.inl ⟨hF, fun hi hj ↦ ?_⟩)
      by_contra hins; exact hnot ⟨hi, hj, hins⟩
    refine ⟨hcond.1, hcond.2.1, mem_coordShift.mpr (Or.inr ⟨hcond.2.2, mem_insert_self i _,
      by simp [hij.ne'], ?_⟩)⟩
    rwa [erase_insert (mt mem_of_mem_erase hcond.1), insert_erase hcond.2.1]
  have hiP : i ∈ P := by
    by_contra hiP; apply hnt; refine ⟨P, hP2, fun F hF ↦ ?_⟩
    by_cases hF' : F ∈ ℋ'
    · exact hPsub hF'
    · exact fun x hx ↦ mem_of_mem_erase ((mem_insert.mp
        (hPsub (hstep F hF hF').2.2 hx)).resolve_left (fun h ↦ hiP (h ▸ hx)))
  obtain ⟨F₀, hF₀, hF₀not⟩ : ∃ F₀ ∈ ℋ, F₀ ∉ ℋ' := by
    by_contra! hsub; exact hne (eq_of_subset_of_card_le hsub (by omega)).symm
  have hjP : j ∉ P := fun hjP ↦
    (mem_insert.mp (hPsub (hstep F₀ hF₀ hF₀not).2.2 hjP)).elim
      (fun h ↦ hij.ne h.symm) (notMem_erase j F₀)
  obtain ⟨a, ha⟩ := card_eq_one.mp (by rw [card_erase_of_mem hiP, hP2] : #(P.erase i) = 1)
  have hP_eq : P = {i, a} := by have h := insert_erase hiP; rw [ha] at h; exact h.symm
  have hai : a ≠ i := ne_of_mem_erase (ha ▸ mem_singleton_self a)
  have haj : a ≠ j := fun h ↦ hjP (hP_eq ▸ h ▸ mem_insert_of_mem (mem_singleton_self a))
  have hall_a : ∀ F ∈ ℋ, a ∈ F ∧ (i ∈ F ∨ j ∈ F) := fun F hF ↦ by
    by_cases hF' : F ∈ ℋ'
    · have hsub := hP_eq ▸ hPsub hF'
      exact ⟨hsub (mem_insert_of_mem (mem_singleton_self a)), Or.inl (hsub (mem_insert_self i {a}))⟩
    · obtain ⟨_, hjF, hmem'⟩ := hstep F hF hF'
      have ha' := mem_insert.mp ((hP_eq ▸ hPsub hmem') (mem_insert_of_mem (mem_singleton_self a)))
      exact ⟨mem_of_mem_erase (ha'.resolve_left hai), Or.inr hjF⟩
  let ℋ_ij := {F ∈ ℋ | i ∈ F ∧ j ∈ F}
  let ℋ_i := {F ∈ ℋ | i ∈ F ∧ j ∉ F}
  let ℋ_j := {F ∈ ℋ | i ∉ F ∧ j ∈ F}
  have hcard_part : #ℋ = #ℋ_ij + #ℋ_i + #ℋ_j := by
    have h1 := card_filter_add_card_filter_not (s := ℋ) (fun F ↦ i ∈ F)
    have h2 := card_filter_add_card_filter_not (s := {F ∈ ℋ | i ∈ F}) (fun F ↦ j ∈ F)
    have heq_ij : {F ∈ {F ∈ ℋ | i ∈ F} | j ∈ F} = ℋ_ij := by ext F; simp [ℋ_ij, and_assoc]
    have heq_i : {F ∈ {F ∈ ℋ | i ∈ F} | j ∉ F} = ℋ_i := by ext F; simp [ℋ_i, and_assoc]
    have heq_j : {F ∈ ℋ | i ∉ F} = ℋ_j := by
      ext F; simp only [ℋ_j, mem_filter]
      exact ⟨fun ⟨hF, hiF⟩ ↦ ⟨hF, hiF, (hall_a F hF).2.resolve_left hiF⟩,
        fun ⟨hF, hiF, _⟩ ↦ ⟨hF, hiF⟩⟩
    rw [heq_ij, heq_i] at h2; rw [heq_j] at h1; omega
  let U : Finset (Fin n) := (((univ : Finset (Fin n)).erase a).erase i).erase j
  have hU_card : #U = n - 3 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hij.ne', mem_erase.mpr ⟨haj.symm, mem_univ j⟩⟩),
      card_erase_of_mem (mem_erase.mpr ⟨hai.symm, mem_univ i⟩),
      card_erase_of_mem (mem_univ a), card_univ, Fintype.card_fin]; omega
  have hℋ_ij_le : #ℋ_ij ≤ n - 3 := by
    have himg : ℋ_ij ⊆ U.image (fun x ↦ insert x ({a, i, j} : Finset (Fin n))) := fun F hF ↦ by
      obtain ⟨hFℋ, hiF, hjF⟩ := mem_filter.mp hF
      have h3_sub : ({a, i, j} : Finset (Fin n)) ⊆ F := insert_subset_iff.mpr
        ⟨(hall_a F hFℋ).1, insert_subset_iff.mpr ⟨hiF, singleton_subset_iff.mpr hjF⟩⟩
      have h3_card : #({a, i, j} : Finset (Fin n)) = 3 := by
        rw [card_insert_of_notMem (by simp [hai, haj]), card_pair hij.ne]
      obtain ⟨x, hx⟩ := card_eq_one.mp
        (by rw [card_sdiff_of_subset h3_sub, hsized hFℋ, h3_card] : #(F \ {a, i, j}) = 1)
      obtain ⟨hxF, hxnot⟩ := mem_sdiff.mp (hx ▸ mem_singleton_self x)
      have hxU : x ∈ U := by
        simp only [U, mem_erase, mem_univ, and_true]
        simp only [mem_insert, mem_singleton, not_or] at hxnot
        exact ⟨hxnot.2.2, hxnot.2.1, hxnot.1⟩
      exact mem_image.mpr ⟨x, hxU, eq_of_subset_of_card_le (insert_subset_iff.mpr ⟨hxF, h3_sub⟩)
        (by rw [card_insert_of_notMem hxnot, h3_card, hsized hFℋ])⟩
    exact ((card_le_card himg).trans card_image_le).trans_eq hU_card
  have hℋ_i_ne : ℋ_i.Nonempty := by
    by_contra hemp; rw [not_nonempty_iff_eq_empty, filter_eq_empty_iff] at hemp
    exact hnt ⟨{a, j}, card_pair haj, fun F hF ↦ insert_subset_iff.mpr ⟨(hall_a F hF).1,
      singleton_subset_iff.mpr
        (by by_contra hjF; exact hemp hF ⟨(hall_a F hF).2.resolve_right hjF, hjF⟩)⟩⟩
  have hℋ_j_ne : ℋ_j.Nonempty := by
    by_contra hemp; rw [not_nonempty_iff_eq_empty, filter_eq_empty_iff] at hemp
    exact hnt ⟨{a, i}, card_pair hai, fun F hF ↦ insert_subset_iff.mpr ⟨(hall_a F hF).1,
      singleton_subset_iff.mpr
        (by by_contra hiF; exact hemp hF ⟨hiF, (hall_a F hF).2.resolve_left hiF⟩)⟩⟩
  let 𝒜 : Finset (Finset (Fin n)) := ℋ_i.image (fun F ↦ F \ {a, i})
  let ℬ : Finset (Finset (Fin n)) := ℋ_j.image (fun F ↦ F \ {a, j})
  have hdiff_card : ∀ {𝒦 : Finset (Finset (Fin n))} {u : Fin n},
      (∀ F ∈ 𝒦, ({a, u} : Finset (Fin n)) ⊆ F) → #(𝒦.image (fun F ↦ F \ {a, u})) = #𝒦 :=
    fun {𝒦 u} hsub ↦ card_image_of_injOn fun F₁ hF₁ F₂ hF₂ heq ↦ by
      have h := congrArg (· ∪ {a, u}) heq
      rwa [sdiff_union_of_subset (hsub F₁ hF₁), sdiff_union_of_subset (hsub F₂ hF₂)] at h
  have h𝒜_card : #𝒜 = #ℋ_i := hdiff_card fun F hF ↦ insert_subset_iff.mpr
    ⟨(hall_a F (mem_filter.mp hF).1).1, singleton_subset_iff.mpr (mem_filter.mp hF).2.1⟩
  have hℬ_card : #ℬ = #ℋ_j := hdiff_card fun F hF ↦ insert_subset_iff.mpr
    ⟨(hall_a F (mem_filter.mp hF).1).1, singleton_subset_iff.mpr (mem_filter.mp hF).2.2⟩
  have hdiff_sub : ∀ {𝒦 : Finset (Finset (Fin n))} {u v : Fin n}, a ≠ u →
      (∀ F ∈ 𝒦, F ∈ ℋ ∧ u ∈ F ∧ v ∉ F) → (u = i ∧ v = j ∨ u = j ∧ v = i) →
      𝒦.image (fun F ↦ F \ {a, u}) ⊆ U.powersetCard 2 :=
    fun {𝒦 u v} hau h𝒦 huv e he ↦ by
      obtain ⟨F, hF, rfl⟩ := mem_image.mp he
      obtain ⟨hFℋ, huF, hvF⟩ := h𝒦 F hF
      have hsub : ({a, u} : Finset (Fin n)) ⊆ F :=
        insert_subset_iff.mpr ⟨(hall_a F hFℋ).1, singleton_subset_iff.mpr huF⟩
      refine mem_powersetCard.mpr ⟨fun x hx ↦ ?_, by
        rw [card_sdiff_of_subset hsub, hsized hFℋ, card_pair hau]⟩
      obtain ⟨hxF, hxnot⟩ := mem_sdiff.mp hx
      simp only [mem_insert, mem_singleton, not_or] at hxnot
      have hxv : x ≠ v := fun h ↦ hvF (h ▸ hxF)
      rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact mem_erase.mpr ⟨hxv, mem_erase.mpr ⟨hxnot.2, mem_erase.mpr ⟨hxnot.1, mem_univ x⟩⟩⟩
      · exact mem_erase.mpr ⟨hxnot.2, mem_erase.mpr ⟨hxv, mem_erase.mpr ⟨hxnot.1, mem_univ x⟩⟩⟩
  have h𝒜_sub : 𝒜 ⊆ U.powersetCard 2 :=
    hdiff_sub hai (fun F hF ↦ by obtain ⟨h1, h2, h3⟩ := mem_filter.mp hF; exact ⟨h1, h2, h3⟩)
      (Or.inl ⟨rfl, rfl⟩)
  have hℬ_sub : ℬ ⊆ U.powersetCard 2 :=
    hdiff_sub haj (fun G hG ↦ by obtain ⟨h1, h2, h3⟩ := mem_filter.mp hG; exact ⟨h1, h3, h2⟩)
      (Or.inr ⟨rfl, rfl⟩)
  have hcross : ∀ e ∈ 𝒜, ∀ f ∈ ℬ, ¬ Disjoint e f := fun e he f hf ↦ by
    obtain ⟨F, hF, rfl⟩ := mem_image.mp he; obtain ⟨G, hG, rfl⟩ := mem_image.mp hf
    obtain ⟨hFℋ, _, hjF⟩ := mem_filter.mp hF; obtain ⟨hGℋ, hiG, _⟩ := mem_filter.mp hG
    have h2 : 2 ≤ #(F ∩ G) := hint hFℋ hGℋ
    have hsub : F ∩ G ⊆ insert a ((F \ {a, i}) ∩ (G \ {a, j})) := fun x hx ↦ by
      obtain ⟨hxF, hxG⟩ := mem_inter.mp hx
      by_cases hxa : x = a
      · rw [hxa]; exact mem_insert_self a _
      · refine mem_insert_of_mem (mem_inter.mpr ⟨mem_sdiff.mpr ⟨hxF, ?_⟩, mem_sdiff.mpr ⟨hxG, ?_⟩⟩)
        · exact fun h ↦ (mem_insert.mp h).elim hxa (fun hi ↦ hiG (mem_singleton.mp hi ▸ hxG))
        · exact fun h ↦ (mem_insert.mp h).elim hxa (fun hj ↦ hjF (mem_singleton.mp hj ▸ hxF))
    have hle := (card_le_card hsub).trans (card_insert_le _ _)
    exact not_disjoint_iff_nonempty_inter.mpr (card_pos.mp (by omega))
  have h𝒜ℬ := card_add_card_le_of_nonempty_crossIntersecting_two (by omega : 4 ≤ #U)
    h𝒜_sub hℬ_sub (hℋ_i_ne.image _) (hℋ_j_ne.image _) hcross
  rw [h𝒜_card, hℬ_card, hU_card] at h𝒜ℬ; omega

private lemma card_le_four_mul_sub_fifteen_fin {n : ℕ} (hn : 8 ≤ n)
    {ℋ : Finset (Finset (Fin n))} (hsized : (ℋ : Set (Finset (Fin n))).Sized 4)
    (hint : (ℋ : Set (Finset (Fin n))).IsTIntersecting 2)
    (hnt : ¬ (ℋ : Set (Finset (Fin n))).IsTriviallyTIntersecting 2) :
    #ℋ ≤ 4 * n - 15 := by
  let w := familyCoordSum ℋ
  have hw : familyCoordSum ℋ = w := rfl
  clear_value w
  induction w using Nat.strong_induction_on generalizing ℋ with
  | ind w ih =>
    by_cases hlc : IsLeftCompressed ℋ
    · exact card_le_four_mul_sub_fifteen_leftCompressed hn hsized hint hnt hlc
    · rw [isLeftCompressed_iff] at hlc; push Not at hlc
      obtain ⟨i, j, hij, hne⟩ := hlc
      by_cases htriv' : (coordShift i j ℋ : Set (Finset (Fin n))).IsTriviallyTIntersecting 2
      · exact card_le_four_mul_sub_fifteen_of_coordShift_trivial hn hij hsized hint hnt hne htriv'
      · have hlt : familyCoordSum (coordShift i j ℋ) < w :=
          hw ▸ (familyCoordSum_coordShift_lt_iff hij).mpr hne
        rw [← card_coordShift i j ℋ]
        exact ih _ hlt hsized.coordShift (hint.coordShift hij.ne) htriv' rfl

/-- **Ahlswede–Khachatrian Nontrivial $2$-Intersecting $4$-Uniform Bound**: on any finite ground
type `α` of cardinality at least `8`, every `4`-sized `2`-intersecting family that is not trivially
`2`-intersecting has cardinality at most `4 * Fintype.card α - 15`. -/
theorem card_le_four_mul_sub_fifteen_of_not_isTriviallyTIntersecting
    {α : Type*} [Fintype α] [DecidableEq α] {ℋ : Finset (Finset α)}
    (hn : 8 ≤ Fintype.card α) (hsized : (ℋ : Set (Finset α)).Sized 4)
    (hint : (ℋ : Set (Finset α)).IsTIntersecting 2)
    (hnt : ¬ (ℋ : Set (Finset α)).IsTriviallyTIntersecting 2) :
    #ℋ ≤ 4 * Fintype.card α - 15 := by
  set n := Fintype.card α
  let e : α ≃ Fin n := Fintype.equivFin α
  let emb : Finset α ↪ Finset (Fin n) := Finset.mapEmbedding e.toEmbedding |>.toEmbedding
  let ℋ' : Finset (Finset (Fin n)) := ℋ.map emb
  have hsz' : (ℋ' : Set (Finset (Fin n))).Sized 4 := fun F' hF' ↦ by
    obtain ⟨F, hF, rfl⟩ := mem_map.mp hF'
    simpa [emb, Finset.mapEmbedding_apply] using hsized hF
  have hint' : (ℋ' : Set (Finset (Fin n))).IsTIntersecting 2 := fun A' hA' B' hB' ↦ by
    obtain ⟨A, hA, rfl⟩ := mem_map.mp hA'
    obtain ⟨B, hB, rfl⟩ := mem_map.mp hB'
    have hmap : A.map e.toEmbedding ∩ B.map e.toEmbedding = (A ∩ B).map e.toEmbedding := by
      ext x; simp
    simpa [emb, Finset.mapEmbedding_apply, hmap] using hint hA hB
  have hnt' : ¬ (ℋ' : Set (Finset (Fin n))).IsTriviallyTIntersecting 2 := fun htriv' ↦ by
    obtain ⟨T', hT'2, hT'sub⟩ := Set.isTriviallyTIntersecting_iff.mp htriv'
    refine hnt ⟨T'.map e.symm.toEmbedding, by simpa using hT'2, fun F hF x hx ↦ ?_⟩
    obtain ⟨y, hyT', rfl⟩ := mem_map.mp hx
    obtain ⟨z, hzF, hzy⟩ := mem_map.mp (hT'sub (mem_map.mpr ⟨F, hF, rfl⟩) hyT')
    exact (by rw [← hzy]; simp : z = e.symm y) ▸ hzF
  rw [← card_map emb]
  exact card_le_four_mul_sub_fifteen_fin hn hsz' hint' hnt'

/-- **Ahlswede–Khachatrian Nontrivial $2$-Intersecting $4$-Uniform Bound**: on any finite ground
type `α` of cardinality at least `8`, every `4`-sized nontrivially `2`-intersecting family
(`Finset.IsNontriviallyTIntersecting 2`) has cardinality at most `4 * Fintype.card α - 15`. -/
theorem card_le_four_mul_sub_fifteen_of_isNontriviallyTIntersecting_four
    {α : Type*} [Fintype α] [DecidableEq α] {ℋ : Finset (Finset α)}
    (hn : 8 ≤ Fintype.card α) (hsized : (ℋ : Set (Finset α)).Sized 4)
    (hnt : ℋ.IsNontriviallyTIntersecting 2) :
    #ℋ ≤ 4 * Fintype.card α - 15 :=
  card_le_four_mul_sub_fifteen_of_not_isTriviallyTIntersecting hn hsized hnt.isTIntersecting
    hnt.not_isTriviallyTIntersecting

end NontrivialTwoIntersectingFour

/-! ### 4. Sharpness, boundary failures, and non-vacuity witnesses -/

section SharpnessWitnesses

/-- Exact cardinality `#(akFirstFamily X 2 4) = 4 * Fintype.card α - 15` whenever `#X = 4`. -/
theorem card_akFirstFamily_two_four {α : Type*} [Fintype α] [DecidableEq α]
    {X : Finset α} (hX : #X = 4) :
    #(akFirstFamily X 2 4) = 4 * Fintype.card α - 15 := by
  have hn : 4 ≤ Fintype.card α := hX ▸ X.card_le_univ
  have hid := card_akFirstFamily_add_choose_eq (X := X) (t := 2) (k := 4) (by omega) hX
  set m := Fintype.card α - 4
  rw [show Fintype.card α - 2 - 2 = m by omega,
    show Fintype.card α - 2 = m + 2 by omega] at hid
  have hp1 : (m + 2).choose 2 = (m + 1).choose 1 + (m + 1).choose 2 :=
    Nat.choose_succ_succ (m + 1) 1
  have hp2 : (m + 1).choose 2 = m.choose 1 + m.choose 2 := Nat.choose_succ_succ m 1
  rw [show (4 - 2 : ℕ) = 2 by rfl, show (4 - 2 - 1 : ℕ) = 1 by rfl, hp1, hp2,
    Nat.choose_one_right, Nat.choose_one_right] at hid
  omega

/-- On any finite ground type `α` of cardinality at least `5`, there exists a `4`-sized
nontrivially `2`-intersecting family of exact cardinality `4 * Fintype.card α - 15`. -/
theorem exists_akFirstFamily_two_four_attains_bound {α : Type*} [Fintype α] [DecidableEq α]
    (hn : 5 ≤ Fintype.card α) :
    ∃ ℋ : Finset (Finset α), (ℋ : Set (Finset α)).Sized 4 ∧
      ℋ.IsNontriviallyTIntersecting 2 ∧ #ℋ = 4 * Fintype.card α - 15 := by
  obtain ⟨X, -, hX⟩ := exists_subset_card_eq (s := (univ : Finset α))
    (by simpa using (by omega : 4 ≤ Fintype.card α))
  exact ⟨akFirstFamily X 2 4, sized_akFirstFamily X 2 4,
    isNontriviallyTIntersecting_akFirstFamily (by omega) (by omega) (by omega) hX,
    card_akFirstFamily_two_four hX⟩

/-- Concrete `[Nontrivial]` sharpness witness on `Fin 8`: `akFirstFamily {0, 1, 2, 3} 2 4` is
`4`-sized, nontrivially `2`-intersecting, and attains `17 = 4 * 8 - 15`. -/
theorem exists_nontrivial_two_intersecting_four_fin_eight :
    let ℋ := akFirstFamily ({0, 1, 2, 3} : Finset (Fin 8)) 2 4
    Nontrivial (Fin 8) ∧ (ℋ : Set (Finset (Fin 8))).Sized 4 ∧
      ℋ.IsNontriviallyTIntersecting 2 ∧ #ℋ = 17 ∧ #ℋ = 4 * Fintype.card (Fin 8) - 15 := by
  dsimp only
  have hX : #({0, 1, 2, 3} : Finset (Fin 8)) = 4 := by decide
  have hcard : #(akFirstFamily ({0, 1, 2, 3} : Finset (Fin 8)) 2 4) = 17 := by
    rw [card_akFirstFamily_two_four hX, Fintype.card_fin]
  exact ⟨inferInstance, sized_akFirstFamily _ 2 4,
    isNontriviallyTIntersecting_akFirstFamily (by decide) (by decide) (by decide) hX,
    hcard, by rw [hcard, Fintype.card_fin]⟩

private lemma isNontriviallyTIntersecting_powersetCard_four_of_card_six {α : Type*}
    [Fintype α] [DecidableEq α] {S : Finset α} (hS6 : #S = 6) :
    (S.powersetCard 4).IsNontriviallyTIntersecting 2 ∧ #(S.powersetCard 4) = 15 := by
  have hint : ((S.powersetCard 4 : Finset (Finset α)) : Set (Finset α)).IsTIntersecting 2 :=
    fun A hA B hB ↦ by
      obtain ⟨hAS, hA4⟩ := mem_powersetCard.mp hA; obtain ⟨hBS, hB4⟩ := mem_powersetCard.mp hB
      have hu : #(A ∪ B) ≤ 6 := (card_le_card (union_subset hAS hBS)).trans_eq hS6
      have := card_union_add_card_inter A B; omega
  refine ⟨isNontriviallyTIntersecting_iff_not_isTriviallyTIntersecting.mpr ⟨hint, fun htriv ↦ ?_⟩,
    by rw [card_powersetCard, hS6]; rfl⟩
  obtain ⟨T, hT2, hTsub⟩ := Set.isTriviallyTIntersecting_iff.mp htriv
  obtain ⟨A, hAS, hA4⟩ := exists_subset_card_eq (s := S) (by omega : 4 ≤ #S)
  have hTS : T ⊆ S := (hTsub (mem_powersetCard.mpr ⟨hAS, hA4⟩)).trans hAS
  have hmem : S \ T ∈ S.powersetCard 4 :=
    mem_powersetCard.mpr ⟨sdiff_subset, by rw [card_sdiff_of_subset hTS, hS6, hT2]⟩
  obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < #T)
  exact (mem_sdiff.mp (hTsub hmem hx)).2 hx

/-- Boundary counterexample on `Fin 6`: `(univ : Finset (Fin 6)).powersetCard 4` is `4`-sized and
nontrivially `2`-intersecting with cardinality `15 > 9 = 4 * 6 - 15`. -/
theorem exists_counterexample_two_intersecting_four_fin_six :
    let ℋ := (univ : Finset (Fin 6)).powersetCard 4
    Nontrivial (Fin 6) ∧ (ℋ : Set (Finset (Fin 6))).Sized 4 ∧
      ℋ.IsNontriviallyTIntersecting 2 ∧ #ℋ = 15 ∧ 4 * Fintype.card (Fin 6) - 15 < #ℋ := by
  dsimp only
  obtain ⟨hnt, hcard⟩ := isNontriviallyTIntersecting_powersetCard_four_of_card_six
    (S := (univ : Finset (Fin 6))) (by rw [card_univ, Fintype.card_fin])
  exact ⟨inferInstance, Set.sized_powersetCard univ 4, hnt, hcard,
    by rw [hcard, Fintype.card_fin]; omega⟩

/-- Sharp boundary counterexample on `Fin 7`: `({0, 1, 2, 3, 4, 5} : Finset (Fin 7)).powersetCard 4`
is `4`-sized and nontrivially `2`-intersecting with cardinality `15 > 13 = 4 * 7 - 15`, showing
that `8 ≤ Fintype.card α` cannot be lowered to `7`. -/
theorem exists_counterexample_two_intersecting_four_fin_seven :
    let ℋ := ({0, 1, 2, 3, 4, 5} : Finset (Fin 7)).powersetCard 4
    Nontrivial (Fin 7) ∧ (ℋ : Set (Finset (Fin 7))).Sized 4 ∧
      ℋ.IsNontriviallyTIntersecting 2 ∧ #ℋ = 15 ∧ 4 * Fintype.card (Fin 7) - 15 < #ℋ := by
  dsimp only
  obtain ⟨hnt, hcard⟩ := isNontriviallyTIntersecting_powersetCard_four_of_card_six
    (S := ({0, 1, 2, 3, 4, 5} : Finset (Fin 7))) (by decide)
  exact ⟨inferInstance, Set.sized_powersetCard _ 4, hnt, hcard,
    by rw [hcard, Fintype.card_fin]; omega⟩

/-- Concrete `[Nontrivial]` witnesses on `Fin 5` realizing both branches of the
`(k - 1)`-intersecting structure theorem for `k = 4`: a trivially `3`-intersecting star and the
full `4`-subset family on `Fin 5` (which is nontrivially `3`-intersecting of cardinality `5`). -/
theorem exists_pred_intersecting_dichotomy_fin_five :
    let 𝒮 := trivialIntersectingStar ({0, 1, 2} : Finset (Fin 5)) 4
    let ℋ := (univ : Finset (Fin 5)).powersetCard 4
    Nontrivial (Fin 5) ∧ (𝒮 : Set (Finset (Fin 5))).Sized 4 ∧
      (𝒮 : Set (Finset (Fin 5))).IsTriviallyTIntersecting 3 ∧
      (ℋ : Set (Finset (Fin 5))).Sized 4 ∧ (ℋ : Set (Finset (Fin 5))).IsTIntersecting 3 ∧
      ¬ (ℋ : Set (Finset (Fin 5))).IsTriviallyTIntersecting 3 ∧ #ℋ = 5 := by
  dsimp only
  have hint : (((univ : Finset (Fin 5)).powersetCard 4 : Finset (Finset (Fin 5))) :
      Set (Finset (Fin 5))).IsTIntersecting 3 := fun A hA B hB ↦ by
    have hA4 : #A = 4 := (mem_powersetCard.mp hA).2; have hB4 : #B = 4 := (mem_powersetCard.mp hB).2
    have hu : #(A ∪ B) ≤ 5 := (A ∪ B).card_le_univ.trans_eq (Fintype.card_fin 5)
    have := card_union_add_card_inter A B; omega
  have hnt : ¬ (((univ : Finset (Fin 5)).powersetCard 4 : Finset (Finset (Fin 5))) :
      Set (Finset (Fin 5))).IsTriviallyTIntersecting 3 := fun htriv ↦ by
    obtain ⟨T, hT, hTsub⟩ := Set.isTriviallyTIntersecting_iff.mp htriv
    obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < #T)
    exact notMem_erase x univ (hTsub (mem_powersetCard.mpr ⟨subset_univ _,
      by rw [card_erase_of_mem (mem_univ x), card_univ, Fintype.card_fin]⟩) hx)
  exact ⟨inferInstance, sized_trivialIntersectingStar _ 4,
    isTriviallyTIntersecting_trivialIntersectingStar (by decide) 4,
    Set.sized_powersetCard univ 4, hint, hnt,
    by rw [card_powersetCard, card_univ, Fintype.card_fin]; rfl⟩

end SharpnessWitnesses

end Finset
end
