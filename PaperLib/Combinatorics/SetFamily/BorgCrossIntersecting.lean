module

public import PaperLib.Combinatorics.SetFamily.Trace
public import PaperLib.Combinatorics.SetFamily.UpwardShift

import Mathlib.Data.Nat.Choose.Sum

/-!
# Borg's Cross-Intersecting Theorem and Antitone-Weighted Corollaries

This module establishes Peter Borg's (2015) sharp product bound for cross-intersecting families of
bounded-size subsets, together with its Abel-summation corollary for antitone size-weighted
cross-intersecting families.

Specifically, for any finite set `X` of cardinality `n = #X`, any radii `r, s : ℕ`, and any
cross-intersecting families `𝒜 ⊆ powersetCardLe r X` and `ℬ ⊆ powersetCardLe s X`,
`#𝒜 * #ℬ ≤ (∑ i ∈ range r, (n - 1).choose i) * (∑ j ∈ range s, (n - 1).choose j)`,
with equality attained by the bounded principal star families `boundedStarFamily x r X` and
`boundedStarFamily x s X` for any `x ∈ X`. By summation by parts in `ℕ`, for any antitone
size-weights `w₁, w₂ : ℕ → ℕ` on `Set.Icc 1 #X`, cross-intersecting families `𝒜, ℬ ⊆ X.powerset`
satisfy `(∑ A ∈ 𝒜, w₁ #A) * (∑ B ∈ ℬ, w₂ #B) ≤ W₁ * W₂` where
`Wₖ = ∑ i ∈ range #X, (#X - 1).choose i * wₖ (i + 1)`, attained by the principal star
`{A ∈ X.powerset | x ∈ A}` for any `x ∈ X`.

## Main declarations

- `Finset.boundedStarFamily`, `Finset.boundedStarFamily_def`, `Finset.mem_boundedStarFamily`,
  `Finset.boundedStarFamily_zero`, `Finset.boundedStarFamily_subset_powersetCardLe`,
  `Finset.card_boundedStarFamily`, `Finset.sum_Icc_choose_sub_one_eq_sum_range`,
  `Finset.crossIntersecting_boundedStarFamily`: bounded principal star families, exact binomial
  cardinality, and cross-intersection.
- `Finset.exists_pair_isLeftCompressed_of_crossIntersecting`: simultaneous left-compression of a
  cross-intersecting pair `(𝒜, ℬ)` on `Fin n` preserving cardinalities, size bounds, and
  cross-intersection.
- `Finset.card_mul_card_le_of_crossIntersecting_powersetCardLe_fin`,
  `Finset.card_mul_card_le_of_crossIntersecting_powersetCardLe`,
  `Finset.card_mul_card_le_of_crossIntersecting_powersetCardLe_univ`: Borg's cross-intersecting
  product theorem on `Fin n`, on arbitrary finite subsets `X : Finset α`, and on finite ground
  types `[Fintype α]`.
- `Finset.sum_weight_mul_sum_weight_le_of_crossIntersecting_antitone`,
  `Finset.sum_weight_mul_sum_weight_le_sq_of_crossIntersecting_antitone`,
  `Finset.crossIntersecting_principalStar`, `Finset.sum_weight_principalStar`,
  `Finset.sum_weight_mul_sum_weight_principalStar`: antitone size-weighted cross-intersecting
  bounds via Abel summation and principal-star attainment.
- `Finset.exists_borg_sharpness_fin_four`, `Finset.exists_not_crossIntersecting_gt_borg_fin_four`:
  concrete sharpness and hypothesis-necessity witnesses on `Fin 4`.
-/

@[expose] public section

namespace Finset

/-! ### 1. Bounded principal star families -/

section BoundedStarFamily

variable {α : Type*} [DecidableEq α]

/-- The bounded principal star family `{A ∈ powersetCardLe r X | x ∈ A}` of all subsets of `X`
containing `x` with cardinality at most `r`. -/
def boundedStarFamily (x : α) (r : ℕ) (X : Finset α) : Finset (Finset α) :=
  {A ∈ powersetCardLe r X | x ∈ A}

/-- Definitional unfolding of `Finset.boundedStarFamily`. -/
theorem boundedStarFamily_def (x : α) (r : ℕ) (X : Finset α) :
    boundedStarFamily x r X = {A ∈ powersetCardLe r X | x ∈ A} :=
  rfl

/-- Membership characterization for `Finset.boundedStarFamily`. -/
@[simp, grind =]
theorem mem_boundedStarFamily {x : α} {r : ℕ} {X A : Finset α} :
    A ∈ boundedStarFamily x r X ↔ A ⊆ X ∧ #A ≤ r ∧ x ∈ A := by
  rw [boundedStarFamily_def, mem_filter, mem_powersetCardLe, and_assoc]

/-- The bounded principal star of radius `0` is empty. -/
@[simp]
theorem boundedStarFamily_zero (x : α) (X : Finset α) : boundedStarFamily x 0 X = ∅ := by
  ext A; simp only [mem_boundedStarFamily, Nat.le_zero, card_eq_zero, notMem_empty, iff_false]
  rintro ⟨_, rfl, hx⟩; exact notMem_empty x hx

/-- Every bounded principal star of radius `r` on `X` is contained in `powersetCardLe r X`. -/
theorem boundedStarFamily_subset_powersetCardLe (x : α) (r : ℕ) (X : Finset α) :
    boundedStarFamily x r X ⊆ powersetCardLe r X :=
  filter_subset _ _

/-- Exact cardinality of `boundedStarFamily x r X` when `x ∈ X`:
`#(boundedStarFamily x r X) = ∑ i ∈ range r, (#X - 1).choose i`. -/
theorem card_boundedStarFamily {x : α} {X : Finset α} (hx : x ∈ X) (r : ℕ) :
    #(boundedStarFamily x r X) = ∑ i ∈ Finset.range r, (#X - 1).choose i := by
  cases r with
  | zero => simp
  | succ k =>
    have hbij : #(boundedStarFamily x (k + 1) X) = #(powersetCardLe k (X.erase x)) := by
      refine card_nbij' (fun A ↦ A.erase x) (fun B ↦ insert x B) ?_ ?_ ?_ ?_
      · intro A hA
        rw [mem_coe, mem_boundedStarFamily] at hA; rw [mem_coe, mem_powersetCardLe]
        refine ⟨erase_subset_erase x hA.1, ?_⟩; rw [card_erase_of_mem hA.2.2]; omega
      · intro B hB
        rw [mem_coe, mem_powersetCardLe] at hB; rw [mem_coe, mem_boundedStarFamily]
        have hxB : x ∉ B := fun h ↦ notMem_erase x X (hB.1 h)
        refine ⟨insert_subset hx (hB.1.trans (erase_subset x X)), ?_, mem_insert_self x B⟩
        rw [card_insert_of_notMem hxB]; omega
      · intro A hA; exact insert_erase (mem_boundedStarFamily.mp hA).2.2
      · intro B hB; exact erase_insert fun h ↦ notMem_erase x X ((mem_powersetCardLe.mp hB).1 h)
    rw [hbij, card_powersetCardLe, card_erase_of_mem hx]

/-- Index shift relating `∑ i ∈ Icc 1 r, (n - 1).choose (i - 1)` to
`∑ i ∈ range r, (n - 1).choose i`. -/
theorem sum_Icc_choose_sub_one_eq_sum_range (n r : ℕ) :
    ∑ i ∈ Finset.Icc 1 r, (n - 1).choose (i - 1) = ∑ i ∈ Finset.range r, (n - 1).choose i := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hIcc : Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) := by
      ext i; simp only [mem_Icc, mem_insert]; omega
    rw [hIcc, sum_insert (by simp), sum_range_succ, ih, Nat.add_sub_cancel, add_comm]

/-- Any two bounded principal stars centered at the same element `x` are cross-intersecting. -/
theorem crossIntersecting_boundedStarFamily {x : α} (r s : ℕ) (X : Finset α) :
    Set.CrossIntersecting (boundedStarFamily x r X : Set (Finset α))
      (boundedStarFamily x s X : Set (Finset α)) := fun _A hA _B hB ↦
  not_disjoint_iff.mpr ⟨x, (mem_boundedStarFamily.mp hA).2.2, (mem_boundedStarFamily.mp hB).2.2⟩

end BoundedStarFamily

/-! ### 2. Simultaneous left-compression for cross-intersecting pairs -/

section SimultaneousLeftCompression

private lemma coordShift_subset_powersetCardLe_univ {n r : ℕ} {i j : Fin n}
    {𝒜 : Finset (Finset (Fin n))} (h𝒜 : 𝒜 ⊆ powersetCardLe r univ) :
    coordShift i j 𝒜 ⊆ powersetCardLe r univ := fun A hA ↦ by
  rw [mem_powersetCardLe]; refine ⟨subset_univ A, ?_⟩
  rcases mem_coordShift.mp hA with ⟨hA𝒜, _⟩ | ⟨_, hiA, hjA, hB𝒜⟩
  · exact (mem_powersetCardLe.mp (h𝒜 hA𝒜)).2
  · have hB := (mem_powersetCardLe.mp (h𝒜 hB𝒜)).2
    have hcard : #(insert j (A.erase i)) = #A := by
      rw [card_insert_of_notMem (mt mem_of_mem_erase hjA), card_erase_of_mem hiA,
        Nat.sub_add_cancel (card_pos.mpr ⟨i, hiA⟩)]
    omega

/-- **Simultaneous left-compression for cross-intersecting pairs**: any cross-intersecting pair
`(𝒜, ℬ)` on `Fin n` with `𝒜 ⊆ powersetCardLe r univ` and `ℬ ⊆ powersetCardLe s univ` can be
transformed into a simultaneously left-compressed cross-intersecting pair `(𝒜', ℬ')` preserving
cardinalities and size bounds. -/
theorem exists_pair_isLeftCompressed_of_crossIntersecting {n r s : ℕ}
    {𝒜 ℬ : Finset (Finset (Fin n))}
    (h𝒜 : 𝒜 ⊆ powersetCardLe r univ) (hℬ : ℬ ⊆ powersetCardLe s univ)
    (hcross : Set.CrossIntersecting (𝒜 : Set (Finset (Fin n))) (ℬ : Set (Finset (Fin n)))) :
    ∃ 𝒜' ℬ' : Finset (Finset (Fin n)),
      IsLeftCompressed 𝒜' ∧ IsLeftCompressed ℬ' ∧ #𝒜' = #𝒜 ∧ #ℬ' = #ℬ ∧
      𝒜' ⊆ powersetCardLe r univ ∧ ℬ' ⊆ powersetCardLe s univ ∧
      Set.CrossIntersecting (𝒜' : Set (Finset (Fin n))) (ℬ' : Set (Finset (Fin n))) := by
  let w := familyCoordSum 𝒜 + familyCoordSum ℬ
  have hw : familyCoordSum 𝒜 + familyCoordSum ℬ = w := rfl
  clear_value w
  induction w using Nat.strong_induction_on generalizing 𝒜 ℬ with
  | ind w ih =>
    by_cases hlc : IsLeftCompressed 𝒜 ∧ IsLeftCompressed ℬ
    · exact ⟨𝒜, ℬ, hlc.1, hlc.2, rfl, rfl, h𝒜, hℬ, hcross⟩
    · have hex : ∃ i j : Fin n, i < j ∧
          (coordShift i j 𝒜 ≠ 𝒜 ∨ coordShift i j ℬ ≠ ℬ) := by
        by_cases hA : IsLeftCompressed 𝒜
        · have hB : ¬ IsLeftCompressed ℬ := fun h ↦ hlc ⟨hA, h⟩
          rw [isLeftCompressed_iff] at hB; push Not at hB
          obtain ⟨i, j, hij, hne⟩ := hB; exact ⟨i, j, hij, Or.inr hne⟩
        · rw [isLeftCompressed_iff] at hA; push Not at hA
          obtain ⟨i, j, hij, hne⟩ := hA; exact ⟨i, j, hij, Or.inl hne⟩
      obtain ⟨i, j, hij, hne⟩ := hex
      have hlt : familyCoordSum (coordShift i j 𝒜) + familyCoordSum (coordShift i j ℬ) < w := by
        rw [← hw]; have hleA := familyCoordSum_coordShift_le hij 𝒜
        have hleB := familyCoordSum_coordShift_le hij ℬ
        rcases hne with hneA | hneB
        · have := (familyCoordSum_coordShift_lt_iff hij).mpr hneA; omega
        · have := (familyCoordSum_coordShift_lt_iff hij).mpr hneB; omega
      obtain ⟨𝒜', ℬ', hlcA, hlcB, hcardA, hcardB, hsubA, hsubB, hcr⟩ :=
        ih _ hlt (coordShift_subset_powersetCardLe_univ h𝒜)
          (coordShift_subset_powersetCardLe_univ hℬ) (hcross.coordShift hij.ne) rfl
      exact ⟨𝒜', ℬ', hlcA, hlcB, hcardA.trans (card_coordShift i j 𝒜),
        hcardB.trans (card_coordShift i j ℬ), hsubA, hsubB, hcr⟩

end SimultaneousLeftCompression

/-! ### 3. Borg's Cross-Intersecting Theorem -/

section BorgTheorem

private def borgBound (n r : ℕ) : ℕ :=
  ∑ i ∈ Finset.range r, (n - 1).choose i

private lemma borgBound_one {r : ℕ} (hr : 1 ≤ r) : borgBound 1 r = 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hr
  rw [borgBound, add_comm, sum_range_succ']; simp

private lemma borgBound_pos {m r : ℕ} (hr : 1 ≤ r) : 1 ≤ borgBound m r := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hr
  rw [borgBound, add_comm, sum_range_succ', Nat.choose_zero_right]
  exact Nat.le_add_left 1 _

private lemma borgBound_succ {m r : ℕ} (hm : 1 ≤ m) (hr : 1 ≤ r) :
    borgBound (m + 1) r = borgBound m r + borgBound m (r - 1) := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hm
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hr
  simp only [borgBound]
  rw [show 1 + l + 1 - 1 = l + 1 by omega, show 1 + l - 1 = l by omega,
    show 1 + k - 1 = k by omega, show 1 + k = k + 1 by omega,
    sum_range_succ', sum_range_succ', Nat.choose_zero_right, Nat.choose_zero_right]
  simp_rw [Nat.choose_succ_succ]
  rw [sum_add_distrib]; simp only [Nat.succ_eq_add_one]; omega

private lemma borgBound_eq_two_pow_of_eq_pred {m r : ℕ} (hm : 1 ≤ m) (hr : 1 ≤ r)
    (heq : borgBound m r = borgBound m (r - 1)) : borgBound m r = 2 ^ (m - 1) := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hm
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hr
  have hstep : borgBound (1 + l) (1 + k) = borgBound (1 + l) k + l.choose k := by
    rw [borgBound, borgBound, show 1 + k = k + 1 by omega, sum_range_succ, Nat.add_sub_cancel_left]
  have hzero : l.choose k = 0 := by rw [Nat.add_sub_cancel_left] at heq; omega
  have hlt : l < k := Nat.choose_eq_zero_iff.mp hzero
  rw [heq, Nat.add_sub_cancel_left, borgBound, Nat.add_sub_cancel_left,
    ← sum_subset (range_mono (Nat.succ_le_of_lt hlt))]
  · exact Nat.sum_range_choose l
  · intro i _ hi; exact Nat.choose_eq_zero_of_lt (by rw [mem_range] at hi; omega)

private lemma card_mul_card_eq_zero_of_zero_radius {n : ℕ} {𝒜 ℬ : Finset (Finset (Fin n))}
    (h𝒜 : 𝒜 ⊆ powersetCardLe 0 univ)
    (hcross : Set.CrossIntersecting (𝒜 : Set (Finset (Fin n))) (ℬ : Set (Finset (Fin n)))) :
    #𝒜 * #ℬ = 0 := by
  by_cases hA : 𝒜.Nonempty
  · obtain ⟨A, hA𝒜⟩ := hA
    have hAempty : A = ∅ := card_eq_zero.mp (Nat.le_zero.mp (mem_powersetCardLe.mp (h𝒜 hA𝒜)).2)
    have hB : ℬ = ∅ := eq_empty_iff_forall_notMem.mpr fun B hBℬ ↦
      hcross hA𝒜 hBℬ (hAempty ▸ disjoint_empty_left B)
    simp [hB]
  · rw [not_nonempty_iff_eq_empty] at hA; simp [hA]

private lemma finTraceNotMemLast_subset_powersetCardLe {m r : ℕ}
    {𝒜 : Finset (Finset (Fin (m + 1)))} (h𝒜 : 𝒜 ⊆ powersetCardLe r univ) :
    finTraceNotMemLast 𝒜 ⊆ powersetCardLe r univ := fun A hA ↦ by
  rw [mem_powersetCardLe]
  refine ⟨subset_univ A, ?_⟩
  have hmap := (mem_powersetCardLe.mp (h𝒜 (mem_finTraceNotMemLast.mp hA))).2
  rwa [card_map] at hmap

private lemma finTraceMemLast_subset_powersetCardLe {m r : ℕ}
    {𝒜 : Finset (Finset (Fin (m + 1)))} (h𝒜 : 𝒜 ⊆ powersetCardLe r univ) :
    finTraceMemLast 𝒜 ⊆ powersetCardLe (r - 1) univ := fun A hA ↦ by
  rw [mem_powersetCardLe]
  refine ⟨subset_univ A, ?_⟩
  have hmem := (mem_powersetCardLe.mp (h𝒜 (mem_finTraceMemLast.mp hA))).2
  have hlast : Fin.last m ∉ A.map Fin.castSuccEmb := by
    simp only [mem_map, Fin.castSuccEmb_apply, not_exists, not_and]
    exact fun x _ ↦ Fin.castSucc_ne_last x
  rw [card_insert_of_notMem hlast, card_map] at hmem; omega

private lemma crossIntersecting_finTraceNotMemLast {m : ℕ}
    {𝒜 ℬ : Finset (Finset (Fin (m + 1)))}
    (hcross : Set.CrossIntersecting (𝒜 : Set (Finset (Fin (m + 1))))
      (ℬ : Set (Finset (Fin (m + 1))))) :
    Set.CrossIntersecting (finTraceNotMemLast 𝒜 : Set (Finset (Fin m)))
      (finTraceNotMemLast ℬ : Set (Finset (Fin m))) := fun A hA B hB hdisj ↦ by
  refine hcross (mem_finTraceNotMemLast.mp hA) (mem_finTraceNotMemLast.mp hB) ?_
  rw [disjoint_left]; intro z hzA hzB
  obtain ⟨x, hxA, rfl⟩ := mem_map.mp hzA
  obtain ⟨y, hyB, hxy⟩ := mem_map.mp hzB
  exact disjoint_left.mp hdisj hxA (Fin.castSuccEmb.injective hxy ▸ hyB)

private lemma crossIntersecting_finTraceNotMemLast_finTraceMemLast {m : ℕ}
    {𝒜 ℬ : Finset (Finset (Fin (m + 1)))}
    (hcross : Set.CrossIntersecting (𝒜 : Set (Finset (Fin (m + 1))))
      (ℬ : Set (Finset (Fin (m + 1))))) :
    Set.CrossIntersecting (finTraceNotMemLast 𝒜 : Set (Finset (Fin m)))
      (finTraceMemLast ℬ : Set (Finset (Fin m))) := fun A hA B hB hdisj ↦ by
  refine hcross (mem_finTraceNotMemLast.mp hA) (mem_finTraceMemLast.mp hB) ?_
  rw [disjoint_left]; intro z hzA hzB
  obtain ⟨x, hxA, rfl⟩ := mem_map.mp hzA
  rcases mem_insert.mp hzB with hlast | hzB'
  · exact Fin.castSucc_ne_last x hlast
  · obtain ⟨y, hyB, hxy⟩ := mem_map.mp hzB'
    exact disjoint_left.mp hdisj hxA (Fin.castSuccEmb.injective hxy ▸ hyB)

private lemma eq_compl_of_disjoint_finTraceMemLast {m : ℕ}
    {𝒜 ℬ : Finset (Finset (Fin (m + 1)))} (hlc𝒜 : IsLeftCompressed 𝒜)
    (hcross : Set.CrossIntersecting (𝒜 : Set (Finset (Fin (m + 1))))
      (ℬ : Set (Finset (Fin (m + 1)))))
    {A B : Finset (Fin m)} (hA : A ∈ finTraceMemLast 𝒜) (hB : B ∈ finTraceMemLast ℬ)
    (hdisj : Disjoint A B) : B = Aᶜ := by
  ext x; rw [mem_compl]
  refine ⟨fun hxB hxA ↦ disjoint_left.mp hdisj hxA hxB, fun hxA ↦ ?_⟩
  by_contra hxB
  have hA' : insert (Fin.last m) (A.map Fin.castSuccEmb) ∈ 𝒜 := mem_finTraceMemLast.mp hA
  have hB' : insert (Fin.last m) (B.map Fin.castSuccEmb) ∈ ℬ := mem_finTraceMemLast.mp hB
  have hxnot : x.castSucc ∉ insert (Fin.last m) (A.map Fin.castSuccEmb) := by
    simp only [mem_insert, mem_map, Fin.castSuccEmb_apply, not_or, not_exists, not_and]
    exact ⟨Fin.castSucc_ne_last x, fun y hyA hyx ↦ hxA (Fin.castSucc_injective m hyx ▸ hyA)⟩
  have hshift := hlc𝒜.insert_erase_mem (Fin.castSucc_lt_last x) hA' (mem_insert_self _ _) hxnot
  have hlast_not : Fin.last m ∉ A.map Fin.castSuccEmb := by
    simp only [mem_map, Fin.castSuccEmb_apply, not_exists, not_and]
    exact fun y _ ↦ Fin.castSucc_ne_last y
  rw [erase_insert hlast_not] at hshift
  refine hcross hshift hB' ?_
  rw [disjoint_left]; intro z hzA hzB
  rcases mem_insert.mp hzB with rfl | hzB'
  · rcases mem_insert.mp hzA with h1 | h2
    · exact Fin.castSucc_ne_last x h1.symm
    · exact hlast_not h2
  · obtain ⟨y, hyB, rfl⟩ := mem_map.mp hzB'
    rcases mem_insert.mp hzA with h1 | h2
    · exact hxB (Fin.castSucc_injective m h1 ▸ hyB)
    · obtain ⟨w, hwA, hwy⟩ := mem_map.mp h2
      exact disjoint_left.mp hdisj hwA (Fin.castSuccEmb.injective hwy ▸ hyB)

private lemma borg_four_term_bound {m r s : ℕ}
    (ih : ∀ {r' s' : ℕ} {𝒜' ℬ' : Finset (Finset (Fin m))},
      𝒜' ⊆ powersetCardLe r' univ → ℬ' ⊆ powersetCardLe s' univ →
      Set.CrossIntersecting (𝒜' : Set (Finset (Fin m))) (ℬ' : Set (Finset (Fin m))) →
      #𝒜' * #ℬ' ≤ borgBound m r' * borgBound m s')
    {𝒜 ℬ : Finset (Finset (Fin (m + 1)))}
    (hlc𝒜 : IsLeftCompressed 𝒜)
    (h𝒜 : 𝒜 ⊆ powersetCardLe r univ) (hℬ : ℬ ⊆ powersetCardLe s univ)
    (hcross : Set.CrossIntersecting (𝒜 : Set (Finset (Fin (m + 1))))
      (ℬ : Set (Finset (Fin (m + 1)))))
    (t : ℕ) (ht : t ≤ #{A ∈ finTraceMemLast 𝒜 | Aᶜ ∈ finTraceMemLast ℬ}) :
    let a₀ := #(finTraceNotMemLast 𝒜)
    let a₁ := #(finTraceMemLast 𝒜)
    let b₀ := #(finTraceNotMemLast ℬ)
    let b₁ := #(finTraceMemLast ℬ)
    let p := #{A ∈ finTraceMemLast 𝒜 | Aᶜ ∈ finTraceMemLast ℬ}
    (a₀ + t) * (b₀ + (p - t)) ≤ borgBound m r * borgBound m s ∧
    (a₀ + t) * (b₁ - t) ≤ borgBound m r * borgBound m (s - 1) ∧
    (a₁ - (p - t)) * (b₀ + (p - t)) ≤ borgBound m (r - 1) * borgBound m s ∧
    (a₁ - (p - t)) * (b₁ - t) ≤ borgBound m (r - 1) * borgBound m (s - 1) := by
  set 𝒜₀ := finTraceNotMemLast 𝒜; set 𝒜₁ := finTraceMemLast 𝒜
  set ℬ₀ := finTraceNotMemLast ℬ; set ℬ₁ := finTraceMemLast ℬ
  set P := {A ∈ 𝒜₁ | Aᶜ ∈ ℬ₁}; set Pbar := P.image compl
  have hcr00 := crossIntersecting_finTraceNotMemLast hcross
  have hcr01 := crossIntersecting_finTraceNotMemLast_finTraceMemLast hcross
  have hcr10 := (crossIntersecting_finTraceNotMemLast_finTraceMemLast hcross.symm).symm
  have hPsub : P ⊆ 𝒜₁ := filter_subset _ _
  have hPbarsub : Pbar ⊆ ℬ₁ := fun B hB ↦ by
    obtain ⟨A, hA, rfl⟩ := mem_image.mp hB; exact (mem_filter.mp hA).2
  have hdisjP𝒜₀ : Disjoint 𝒜₀ P := disjoint_left.mpr fun A hA₀ hAP ↦
    hcr01 hA₀ (mem_filter.mp hAP).2 disjoint_compl_right
  have hdisjPbarℬ₀ : Disjoint ℬ₀ Pbar := disjoint_left.mpr fun B hB₀ hBbar ↦ by
    obtain ⟨A, hAP, rfl⟩ := mem_image.mp hBbar
    exact hcr10 (hPsub hAP) hB₀ disjoint_compl_right
  obtain ⟨P₁, hP₁sub, hP₁card⟩ := exists_subset_card_eq ht
  set P₂ := P \ P₁; set Pbar₁ := P₁.image compl; set Pbar₂ := P₂.image compl
  have hP₂sub : P₂ ⊆ P := sdiff_subset
  have hP₂card : #P₂ = #P - t := by rw [card_sdiff_of_subset hP₁sub, hP₁card]
  have hPbar₁sub : Pbar₁ ⊆ ℬ₁ := (image_subset_image hP₁sub).trans hPbarsub
  have hPbar₂sub : Pbar₂ ⊆ ℬ₁ := (image_subset_image hP₂sub).trans hPbarsub
  have hPbar₁card : #Pbar₁ = t := by rw [card_image_of_injective _ compl_injective, hP₁card]
  have hPbar₂card : #Pbar₂ = #P - t := by rw [card_image_of_injective _ compl_injective, hP₂card]
  set U₀ := 𝒜₀ ∪ P₁; set U₁ := 𝒜₁ \ P₂; set V₀ := ℬ₀ ∪ Pbar₂; set V₁ := ℬ₁ \ Pbar₁
  have hU₀card : #U₀ = #𝒜₀ + t := by
    rw [card_union_of_disjoint (hdisjP𝒜₀.mono_right hP₁sub), hP₁card]
  have hU₁card : #U₁ = #𝒜₁ - (#P - t) := by
    rw [card_sdiff_of_subset (hP₂sub.trans hPsub), hP₂card]
  have hV₀card : #V₀ = #ℬ₀ + (#P - t) := by
    rw [card_union_of_disjoint (hdisjPbarℬ₀.mono_right (image_subset_image hP₂sub)), hPbar₂card]
  have hV₁card : #V₁ = #ℬ₁ - t := by rw [card_sdiff_of_subset hPbar₁sub, hPbar₁card]
  have hsub𝒜₁ := finTraceMemLast_subset_powersetCardLe h𝒜
  have hsubℬ₁ := finTraceMemLast_subset_powersetCardLe hℬ
  have hsubU₀ : U₀ ⊆ powersetCardLe r univ :=
    union_subset (finTraceNotMemLast_subset_powersetCardLe h𝒜)
      ((hP₁sub.trans hPsub).trans (hsub𝒜₁.trans (powersetCardLe_mono_left (Nat.sub_le r 1) univ)))
  have hsubU₁ : U₁ ⊆ powersetCardLe (r - 1) univ := sdiff_subset.trans hsub𝒜₁
  have hsubV₀ : V₀ ⊆ powersetCardLe s univ :=
    union_subset (finTraceNotMemLast_subset_powersetCardLe hℬ)
      (hPbar₂sub.trans (hsubℬ₁.trans (powersetCardLe_mono_left (Nat.sub_le s 1) univ)))
  have hsubV₁ : V₁ ⊆ powersetCardLe (s - 1) univ := sdiff_subset.trans hsubℬ₁
  have hcrU₀V₀ : Set.CrossIntersecting (U₀ : Set (Finset (Fin m))) (V₀ : Set (Finset (Fin m))) := by
    intro A hA B hB hdisj; rw [mem_coe, mem_union] at hA hB
    rcases hA with hA₀ | hA₁ <;> rcases hB with hB₀ | hB₂
    · exact hcr00 hA₀ hB₀ hdisj
    · exact hcr01 hA₀ (hPbar₂sub hB₂) hdisj
    · exact hcr10 (hPsub (hP₁sub hA₁)) hB₀ hdisj
    · have hBA := eq_compl_of_disjoint_finTraceMemLast hlc𝒜 hcross
        (hPsub (hP₁sub hA₁)) (hPbar₂sub hB₂) hdisj
      obtain ⟨C, hC, hCB⟩ := mem_image.mp hB₂
      exact (mem_sdiff.mp hC).2 (compl_injective (hCB.trans hBA) ▸ hA₁)
  have hcrU₀V₁ : Set.CrossIntersecting (U₀ : Set (Finset (Fin m))) (V₁ : Set (Finset (Fin m))) := by
    intro A hA B hB hdisj; rw [mem_coe, mem_union] at hA; rw [mem_coe, mem_sdiff] at hB
    rcases hA with hA₀ | hA₁
    · exact hcr01 hA₀ hB.1 hdisj
    · have hBA := eq_compl_of_disjoint_finTraceMemLast hlc𝒜 hcross
        (hPsub (hP₁sub hA₁)) hB.1 hdisj
      exact hB.2 (hBA ▸ mem_image_of_mem compl hA₁)
  have hcrU₁V₀ : Set.CrossIntersecting (U₁ : Set (Finset (Fin m))) (V₀ : Set (Finset (Fin m))) := by
    intro A hA B hB hdisj; rw [mem_coe, mem_sdiff] at hA; rw [mem_coe, mem_union] at hB
    rcases hB with hB₀ | hB₂
    · exact hcr10 hA.1 hB₀ hdisj
    · have hBA := eq_compl_of_disjoint_finTraceMemLast hlc𝒜 hcross hA.1 (hPbar₂sub hB₂) hdisj
      obtain ⟨C, hC, hCB⟩ := mem_image.mp hB₂
      exact hA.2 (compl_injective (hCB.trans hBA) ▸ hC)
  have hcrU₁V₁ : Set.CrossIntersecting (U₁ : Set (Finset (Fin m))) (V₁ : Set (Finset (Fin m))) := by
    intro A hA B hB hdisj; rw [mem_coe, mem_sdiff] at hA hB
    have hBA := eq_compl_of_disjoint_finTraceMemLast hlc𝒜 hcross hA.1 hB.1 hdisj
    have hAP₁ : A ∈ P₁ := by_contra fun hnot ↦
      hA.2 (mem_sdiff.mpr ⟨mem_filter.mpr ⟨hA.1, hBA ▸ hB.1⟩, hnot⟩)
    exact hB.2 (hBA ▸ mem_image_of_mem compl hAP₁)
  exact ⟨by simpa only [hU₀card, hV₀card] using ih hsubU₀ hsubV₀ hcrU₀V₀,
    by simpa only [hU₀card, hV₁card] using ih hsubU₀ hsubV₁ hcrU₀V₁,
    by simpa only [hU₁card, hV₀card] using ih hsubU₁ hsubV₀ hcrU₁V₀,
    by simpa only [hU₁card, hV₁card] using ih hsubU₁ hsubV₁ hcrU₁V₁⟩

private lemma add_mul_add_eq (a b c d : ℕ) :
    (a + b) * (c + d) = a * c + a * d + b * c + b * d := by
  rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega

private lemma mul_succ_pred_eq_sq_sub_one {A : ℕ} (hA : 1 ≤ A) :
    (A + 1) * (A - 1) = A * A - 1 := by
  obtain ⟨A', rfl⟩ := Nat.exists_eq_add_of_le hA
  have h : (1 + A' + 1) * A' + 1 = (1 + A') * (1 + A') := by
    simp only [Nat.add_mul, Nat.mul_add, one_mul, mul_one]; omega
  rw [Nat.add_sub_cancel_left]; omega

private lemma mul_le_succ_mul_pred {a b : ℕ} (h : a < b) : a * b ≤ (a + 1) * (b - 1) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt h)
  rw [show a.succ + d - 1 = a + d by omega, Nat.succ_eq_add_one]
  simp only [Nat.add_mul, Nat.mul_add, one_mul, mul_one]; omega

private lemma mul_pred_ne_sq {x K : ℕ} (hx : 2 ≤ x) : x * (x - 1) ≠ K * K := by
  intro heq
  rcases le_or_gt x K with h | h
  · have h1 : x * (x - 1) < x * x := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    have h2 : x * x ≤ K * K := Nat.mul_le_mul h h
    omega
  · have h1 : K * K ≤ (x - 1) * (x - 1) := Nat.mul_le_mul (by omega) (by omega)
    have h2 : (x - 1) * (x - 1) < x * (x - 1) := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
    omega

private lemma eq_of_mul_pred_eq_pred_mul {x y : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y)
    (h : x * (y - 1) = (x - 1) * y) : x = y := by
  obtain ⟨x', rfl⟩ := Nat.exists_eq_add_of_le hx
  obtain ⟨y', rfl⟩ := Nat.exists_eq_add_of_le hy
  simp only [Nat.add_sub_cancel_left, Nat.add_mul, Nat.mul_add, one_mul, mul_one] at h; omega

private lemma borg_odd_equal_step {m r s a₀ a₁ b₀ b₁ p : ℕ}
    (hm : 1 ≤ m) (hr : 1 ≤ r) (hs : 1 ≤ s)
    (hpodd : p % 2 = 1) (hpA : p ≤ a₁) (hpB : p ≤ b₁) (hAB : a₀ + a₁ = b₀ + b₁)
    (hbound : ∀ t ≤ p,
      (a₀ + t) * (b₀ + (p - t)) ≤ borgBound m r * borgBound m s ∧
      (a₀ + t) * (b₁ - t) ≤ borgBound m r * borgBound m (s - 1) ∧
      (a₁ - (p - t)) * (b₀ + (p - t)) ≤ borgBound m (r - 1) * borgBound m s ∧
      (a₁ - (p - t)) * (b₁ - t) ≤ borgBound m (r - 1) * borgBound m (s - 1)) :
    (a₀ + a₁) * (b₀ + b₁) ≤ borgBound (m + 1) r * borgBound (m + 1) s := by
  rw [← hAB, borgBound_succ hm hr, borgBound_succ hm hs]
  set R₀ := borgBound m r; set R₁ := borgBound m (r - 1)
  set S₀ := borgBound m s; set S₁ := borgBound m (s - 1)
  set A := a₀ + a₁
  by_contra hgt; push Not at hgt
  set t := (p + 1) / 2
  have hpt : p - t = t - 1 := by omega
  have hpt' : p - (t - 1) = t := by omega
  obtain ⟨e1, e2, e3, e4⟩ := hbound t (by omega)
  obtain ⟨f1, f2, f3, f4⟩ := hbound (t - 1) (by omega)
  rw [hpt] at e1 e3 e4; rw [hpt'] at f1 f3 f4
  have hprod_e : ((a₀ + t) + (a₁ - (t - 1))) * ((b₀ + (t - 1)) + (b₁ - t)) = A * A - 1 := by
    rw [show (a₀ + t) + (a₁ - (t - 1)) = A + 1 by omega,
      show (b₀ + (t - 1)) + (b₁ - t) = A - 1 by omega]
    exact mul_succ_pred_eq_sq_sub_one (by omega)
  have hprod_f : ((a₀ + (t - 1)) + (a₁ - t)) * ((b₀ + t) + (b₁ - (t - 1))) = A * A - 1 := by
    rw [show (a₀ + (t - 1)) + (a₁ - t) = A - 1 by omega,
      show (b₀ + t) + (b₁ - (t - 1)) = A + 1 by omega, mul_comm]
    exact mul_succ_pred_eq_sq_sub_one (by omega)
  rw [add_mul_add_eq] at hgt hprod_e hprod_f
  have hE1 : (a₀ + t) * (b₀ + (t - 1)) = R₀ * S₀ := by omega
  have hE2 : (a₀ + t) * (b₁ - t) = R₀ * S₁ := by omega
  have hE3 : (a₁ - (t - 1)) * (b₀ + (t - 1)) = R₁ * S₀ := by omega
  have hF1 : (a₀ + (t - 1)) * (b₀ + t) = R₀ * S₀ := by omega
  have hF2 : (a₀ + (t - 1)) * (b₁ - (t - 1)) = R₀ * S₁ := by omega
  have hR₀pos : 1 ≤ R₀ := borgBound_pos hr
  have hS₀pos : 1 ≤ S₀ := borgBound_pos hs
  have hRSpos : 1 ≤ R₀ * S₀ := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  set x := a₀ + t; set y := b₀ + t; set v := b₁ - (t - 1)
  have hx2 : 2 ≤ x := by
    have : 0 < a₀ + (t - 1) := by_contra fun h0 ↦ by
      rw [show a₀ + (t - 1) = 0 by omega, zero_mul] at hF1; omega
    omega
  have hxy : x = y := eq_of_mul_pred_eq_pred_mul (by omega) (by omega) (by
    rw [show y - 1 = b₀ + (t - 1) by omega, show x - 1 = a₀ + (t - 1) by omega, hE1, hF1])
  have hxv : x = v := eq_of_mul_pred_eq_pred_mul (by omega) (by omega) (by
    rw [show v - 1 = b₁ - t by omega, show x - 1 = a₀ + (t - 1) by omega, hE2, hF2])
  have hR₀S₀ : R₀ * S₀ = x * (x - 1) := by rw [← hE1, show b₀ + (t - 1) = x - 1 by omega]
  have hR₀S₁ : R₀ * S₁ = x * (x - 1) := by rw [← hE2, show b₁ - t = x - 1 by omega]
  have hR₁S₀ : R₁ * S₀ = x * (x - 1) := by
    rw [← hE3, show a₁ - (t - 1) = x by omega, show b₀ + (t - 1) = x - 1 by omega]
  have hS_eq : S₀ = S₁ := Nat.eq_of_mul_eq_mul_left (by omega : 0 < R₀) (hR₀S₀.trans hR₀S₁.symm)
  have hR_eq : R₀ = R₁ := Nat.eq_of_mul_eq_mul_right (by omega : 0 < S₀) (hR₀S₀.trans hR₁S₀.symm)
  have hR₀_pow : R₀ = 2 ^ (m - 1) := borgBound_eq_two_pow_of_eq_pred hm hr hR_eq
  have hS₀_pow : S₀ = 2 ^ (m - 1) := borgBound_eq_two_pow_of_eq_pred hm hs hS_eq
  exact mul_pred_ne_sq hx2 (by rw [← hR₀S₀, hR₀_pow, hS₀_pow])

/-- **Borg's Cross-Intersecting Theorem on `Fin n`**: if `𝒜 ⊆ powersetCardLe r univ` and
`ℬ ⊆ powersetCardLe s univ` are cross-intersecting families on `Fin n`, then
`#𝒜 * #ℬ ≤ (∑ i ∈ range r, (n - 1).choose i) * (∑ j ∈ range s, (n - 1).choose j)`. -/
theorem card_mul_card_le_of_crossIntersecting_powersetCardLe_fin {n r s : ℕ}
    {𝒜 ℬ : Finset (Finset (Fin n))}
    (h𝒜 : 𝒜 ⊆ powersetCardLe r univ) (hℬ : ℬ ⊆ powersetCardLe s univ)
    (hcross : Set.CrossIntersecting (𝒜 : Set (Finset (Fin n))) (ℬ : Set (Finset (Fin n)))) :
    #𝒜 * #ℬ ≤
      (∑ i ∈ Finset.range r, (n - 1).choose i) * (∑ j ∈ Finset.range s, (n - 1).choose j) := by
  change #𝒜 * #ℬ ≤ borgBound n r * borgBound n s
  induction n generalizing r s with
  | zero =>
    by_cases hA : 𝒜.Nonempty
    · obtain ⟨A, hA𝒜⟩ := hA
      have hB : ℬ = ∅ := eq_empty_iff_forall_notMem.mpr fun B hBℬ ↦
        hcross hA𝒜 hBℬ (Subsingleton.elim A ∅ ▸ disjoint_empty_left B)
      simp [hB]
    · rw [not_nonempty_iff_eq_empty] at hA; simp [hA]
  | succ m ih =>
    rcases m with _ | m'
    · rcases eq_or_ne r 0 with rfl | hr0
      · rw [card_mul_card_eq_zero_of_zero_radius h𝒜 hcross]; exact Nat.zero_le _
      rcases eq_or_ne s 0 with rfl | hs0
      · rw [mul_comm, card_mul_card_eq_zero_of_zero_radius hℬ hcross.symm]; exact Nat.zero_le _
      rw [borgBound_one (Nat.one_le_iff_ne_zero.mpr hr0),
        borgBound_one (Nat.one_le_iff_ne_zero.mpr hs0), one_mul]
      by_cases hA : 𝒜.Nonempty
      · by_cases hB : ℬ.Nonempty
        · have hsub1 : ∀ {ℱ 𝒢 : Finset (Finset (Fin 1))}, 𝒢.Nonempty →
              Set.CrossIntersecting (ℱ : Set (Finset (Fin 1))) (𝒢 : Set (Finset (Fin 1))) →
              #ℱ ≤ 1 := fun {ℱ 𝒢} ⟨G, hG⟩ hcr ↦ by
            have hsub : ℱ ⊆ {{0}} := fun F hF ↦ by
              rw [mem_singleton]
              have hFne : F.Nonempty := by_contra fun hF0 ↦
                hcr hF hG (not_nonempty_iff_eq_empty.mp hF0 ▸ disjoint_empty_left G)
              obtain ⟨x, hx⟩ := hFne
              ext y; simp only [mem_singleton]
              exact ⟨fun _ ↦ Fin.eq_zero y, fun hy ↦ hy ▸ (Fin.eq_zero x ▸ hx)⟩
            exact (card_le_card hsub).trans_eq (card_singleton _)
          exact Nat.mul_le_mul (hsub1 hB hcross) (hsub1 hA hcross.symm)
        · rw [not_nonempty_iff_eq_empty] at hB; simp [hB]
      · rw [not_nonempty_iff_eq_empty] at hA; simp [hA]
    · set m := m' + 1
      have hm : 1 ≤ m := Nat.succ_pos m'
      rcases eq_or_ne r 0 with rfl | hr0
      · rw [card_mul_card_eq_zero_of_zero_radius h𝒜 hcross]; exact Nat.zero_le _
      rcases eq_or_ne s 0 with rfl | hs0
      · rw [mul_comm, card_mul_card_eq_zero_of_zero_radius hℬ hcross.symm]; exact Nat.zero_le _
      have hr : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr hr0
      have hs : 1 ≤ s := Nat.one_le_iff_ne_zero.mpr hs0
      obtain ⟨𝒜', ℬ', hlc𝒜, _, hcard𝒜, hcardℬ, hsub𝒜', hsubℬ', hcross'⟩ :=
        exists_pair_isLeftCompressed_of_crossIntersecting h𝒜 hℬ hcross
      rw [← hcard𝒜, ← hcardℬ]
      set a₀ := #(finTraceNotMemLast 𝒜'); set a₁ := #(finTraceMemLast 𝒜')
      set b₀ := #(finTraceNotMemLast ℬ'); set b₁ := #(finTraceMemLast ℬ')
      set P := {A ∈ finTraceMemLast 𝒜' | Aᶜ ∈ finTraceMemLast ℬ'}; set p := #P
      have hAeq : #𝒜' = a₀ + a₁ := card_eq_card_finTraceNotMemLast_add_card_finTraceMemLast 𝒜'
      have hBeq : #ℬ' = b₀ + b₁ := card_eq_card_finTraceNotMemLast_add_card_finTraceMemLast ℬ'
      have hpA : p ≤ a₁ := card_le_card (filter_subset _ _)
      have hpB : p ≤ b₁ := by
        have hsub : P.image compl ⊆ finTraceMemLast ℬ' := fun B hB ↦ by
          obtain ⟨A, hA, rfl⟩ := mem_image.mp hB; exact (mem_filter.mp hA).2
        simpa only [card_image_of_injective _ compl_injective] using card_le_card hsub
      have hfour : ∀ t ≤ p,
          (a₀ + t) * (b₀ + (p - t)) ≤ borgBound m r * borgBound m s ∧
          (a₀ + t) * (b₁ - t) ≤ borgBound m r * borgBound m (s - 1) ∧
          (a₁ - (p - t)) * (b₀ + (p - t)) ≤ borgBound m (r - 1) * borgBound m s ∧
          (a₁ - (p - t)) * (b₁ - t) ≤ borgBound m (r - 1) * borgBound m (s - 1) :=
        fun t ht ↦ borg_four_term_bound ih hlc𝒜 hsub𝒜' hsubℬ' hcross' t ht
      have hsum : ∀ t ≤ p,
          ((a₀ + t) + (a₁ - (p - t))) * ((b₀ + (p - t)) + (b₁ - t)) ≤
            borgBound (m + 1) r * borgBound (m + 1) s := fun t ht ↦ by
        obtain ⟨h1, h2, h3, h4⟩ := hfour t ht
        rw [borgBound_succ hm hr, borgBound_succ hm hs,
          add_mul_add_eq (a₀ + t), add_mul_add_eq (borgBound m r)]
        omega
      rw [hAeq, hBeq]
      rcases Nat.even_or_odd' p with ⟨k, hp | hp⟩
      · have h := hsum k (by omega)
        rwa [show (a₀ + k) + (a₁ - (p - k)) = a₀ + a₁ by omega,
          show (b₀ + (p - k)) + (b₁ - k) = b₀ + b₁ by omega] at h
      · rcases lt_trichotomy (a₀ + a₁) (b₀ + b₁) with hlt | heq | hgt
        · have h := hsum (k + 1) (by omega)
          rw [show (a₀ + (k + 1)) + (a₁ - (p - (k + 1))) = a₀ + a₁ + 1 by omega,
            show (b₀ + (p - (k + 1))) + (b₁ - (k + 1)) = b₀ + b₁ - 1 by omega] at h
          exact (mul_le_succ_mul_pred hlt).trans h
        · exact borg_odd_equal_step hm hr hs (by omega) hpA hpB heq hfour
        · have h := hsum k (by omega)
          rw [show (a₀ + k) + (a₁ - (p - k)) = a₀ + a₁ - 1 by omega,
            show (b₀ + (p - k)) + (b₁ - k) = b₀ + b₁ + 1 by omega] at h
          have hle : (a₀ + a₁) * (b₀ + b₁) ≤ (a₀ + a₁ - 1) * (b₀ + b₁ + 1) := by
            simpa only [mul_comm] using mul_le_succ_mul_pred hgt
          exact hle.trans h

/-- **Borg's Cross-Intersecting Theorem on an arbitrary finite subset `X`**: if
`𝒜 ⊆ powersetCardLe r X` and `ℬ ⊆ powersetCardLe s X` are cross-intersecting families, then
`#𝒜 * #ℬ ≤ (∑ i ∈ range r, (#X - 1).choose i) * (∑ j ∈ range s, (#X - 1).choose j)`. -/
theorem card_mul_card_le_of_crossIntersecting_powersetCardLe {α : Type*} [DecidableEq α]
    {X : Finset α} {r s : ℕ} {𝒜 ℬ : Finset (Finset α)}
    (h𝒜 : 𝒜 ⊆ powersetCardLe r X) (hℬ : ℬ ⊆ powersetCardLe s X)
    (hcross : Set.CrossIntersecting (𝒜 : Set (Finset α)) (ℬ : Set (Finset α))) :
    #𝒜 * #ℬ ≤
      (∑ i ∈ Finset.range r, (#X - 1).choose i) * (∑ j ∈ Finset.range s, (#X - 1).choose j) := by
  let e : {x // x ∈ X} ≃ Fin #X := Fintype.equivFinOfCardEq (Fintype.card_coe X)
  let f : Finset α → Finset (Fin #X) := fun A ↦ (A.subtype (· ∈ X)).map e.toEmbedding
  have hf_card : ∀ {A : Finset α}, A ⊆ X → #(f A) = #A := fun {A} hAX ↦ by
    rw [card_map, card_subtype, filter_true_of_mem fun x hx ↦ hAX hx]
  have hf_mem : ∀ {A : Finset α} {x : α} (hx : x ∈ X), e ⟨x, hx⟩ ∈ f A ↔ x ∈ A :=
    fun {A x} hx ↦ by
      simp only [f, mem_map, mem_subtype, Equiv.coe_toEmbedding]
      refine ⟨fun ⟨y, hy, hyx⟩ ↦ ?_, fun hxA ↦ ⟨⟨x, hx⟩, hxA, rfl⟩⟩
      have hyeq : y.val = x := congrArg Subtype.val (e.injective hyx)
      exact hyeq ▸ hy
  have hf_inj : Set.InjOn f (X.powerset : Set (Finset α)) := fun A hA B hB hAB ↦ by
    rw [mem_coe, mem_powerset] at hA hB
    ext x
    by_cases hx : x ∈ X
    · rw [← hf_mem hx, ← hf_mem hx, hAB]
    · exact iff_of_false (fun h ↦ hx (hA h)) (fun h ↦ hx (hB h))
  have h𝒜pow : (𝒜 : Set (Finset α)) ⊆ (X.powerset : Set (Finset α)) := fun A hA ↦
    mem_powerset.mpr (mem_powersetCardLe.mp (h𝒜 hA)).1
  have hℬpow : (ℬ : Set (Finset α)) ⊆ (X.powerset : Set (Finset α)) := fun B hB ↦
    mem_powerset.mpr (mem_powersetCardLe.mp (hℬ hB)).1
  have hsub𝒜' : 𝒜.image f ⊆ powersetCardLe r univ := fun C hC ↦ by
    obtain ⟨A, hA, rfl⟩ := mem_image.mp hC
    have hAmem := mem_powersetCardLe.mp (h𝒜 hA)
    exact mem_powersetCardLe.mpr ⟨subset_univ _, (hf_card hAmem.1).trans_le hAmem.2⟩
  have hsubℬ' : ℬ.image f ⊆ powersetCardLe s univ := fun C hC ↦ by
    obtain ⟨B, hB, rfl⟩ := mem_image.mp hC
    have hBmem := mem_powersetCardLe.mp (hℬ hB)
    exact mem_powersetCardLe.mpr ⟨subset_univ _, (hf_card hBmem.1).trans_le hBmem.2⟩
  have hcross' : Set.CrossIntersecting (𝒜.image f : Set (Finset (Fin #X)))
      (ℬ.image f : Set (Finset (Fin #X))) := fun C hC D hD hdisj ↦ by
    obtain ⟨A, hA, rfl⟩ := mem_image.mp hC; obtain ⟨B, hB, rfl⟩ := mem_image.mp hD
    obtain ⟨x, hxA, hxB⟩ := not_disjoint_iff.mp (hcross hA hB)
    have hxX : x ∈ X := (mem_powersetCardLe.mp (h𝒜 hA)).1 hxA
    exact disjoint_left.mp hdisj ((hf_mem hxX).mpr hxA) ((hf_mem hxX).mpr hxB)
  rw [← card_image_of_injOn (hf_inj.mono h𝒜pow), ← card_image_of_injOn (hf_inj.mono hℬpow)]
  exact card_mul_card_le_of_crossIntersecting_powersetCardLe_fin hsub𝒜' hsubℬ' hcross'

/-- **Borg's Cross-Intersecting Theorem on a finite ground type `α`**: if
`𝒜 ⊆ powersetCardLe r univ` and `ℬ ⊆ powersetCardLe s univ` are cross-intersecting families on a
`Fintype α`, then `#𝒜 * #ℬ` is bounded by the product of the truncated binomial sums for
`Fintype.card α - 1` up to `r` and `s`. -/
theorem card_mul_card_le_of_crossIntersecting_powersetCardLe_univ {α : Type*} [DecidableEq α]
    [Fintype α] {r s : ℕ} {𝒜 ℬ : Finset (Finset α)}
    (h𝒜 : 𝒜 ⊆ powersetCardLe r univ) (hℬ : ℬ ⊆ powersetCardLe s univ)
    (hcross : Set.CrossIntersecting (𝒜 : Set (Finset α)) (ℬ : Set (Finset α))) :
    #𝒜 * #ℬ ≤
      (∑ i ∈ Finset.range r, (Fintype.card α - 1).choose i) *
        (∑ j ∈ Finset.range s, (Fintype.card α - 1).choose j) := by
  simpa only [card_univ] using card_mul_card_le_of_crossIntersecting_powersetCardLe h𝒜 hℬ hcross

end BorgTheorem

/-! ### 4. Antitone-weighted cross-intersecting theorem via Abel summation -/

section AntitoneWeighted

private def abelDiff (n : ℕ) (w : ℕ → ℕ) (r : ℕ) : ℕ :=
  if r = n then w n else w r - w (r + 1)

private lemma sum_Icc_abelDiff {n : ℕ} {w : ℕ → ℕ} (hw : AntitoneOn w (Set.Icc 1 n))
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    ∑ r ∈ Finset.Icc k n, abelDiff n w r = w k := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hkn
  induction d generalizing k with
  | zero =>
    have hk : k = n := by omega
    subst hk; simp [abelDiff]
  | succ d ih =>
    have hlt : k < n := by omega
    have hIcc : Finset.Icc k n = insert k (Finset.Icc (k + 1) n) := by
      ext r; simp only [mem_Icc, mem_insert]; omega
    rw [hIcc, sum_insert (by simp), ih (by omega) (by omega) (by omega),
      abelDiff, ite_eq_right hlt.ne]
    have hle : w (k + 1) ≤ w k := hw ⟨hk1, hkn⟩ ⟨by omega, by omega⟩ (Nat.le_succ k)
    omega

private lemma sum_weight_eq_sum_abelDiff {α : Type*} [DecidableEq α] {X : Finset α}
    {𝒜 : Finset (Finset α)} {w : ℕ → ℕ}
    (h𝒜 : ∀ A ∈ 𝒜, A ⊆ X) (h𝒜ne : ∀ A ∈ 𝒜, 1 ≤ #A)
    (hw : AntitoneOn w (Set.Icc 1 #X)) :
    ∑ A ∈ 𝒜, w #A =
      ∑ r ∈ Finset.Icc 1 #X, abelDiff #X w r * #(𝒜 ∩ powersetCardLe r X) := by
  calc
    ∑ A ∈ 𝒜, w #A
      = ∑ A ∈ 𝒜, ∑ r ∈ Finset.Icc #A #X, abelDiff #X w r :=
        sum_congr rfl fun A hA ↦ (sum_Icc_abelDiff hw (h𝒜ne A hA) (card_le_card (h𝒜 A hA))).symm
    _ = ∑ A ∈ 𝒜, ∑ r ∈ Finset.Icc 1 #X, if #A ≤ r then abelDiff #X w r else 0 := by
        refine sum_congr rfl fun A hA ↦ ?_
        rw [← sum_filter]; refine sum_congr ?_ fun _ _ ↦ rfl
        ext r; simp only [mem_Icc, mem_filter]; have := h𝒜ne A hA; omega
    _ = ∑ r ∈ Finset.Icc 1 #X, ∑ A ∈ 𝒜, if #A ≤ r then abelDiff #X w r else 0 := sum_comm
    _ = ∑ r ∈ Finset.Icc 1 #X, abelDiff #X w r * #(𝒜 ∩ powersetCardLe r X) := by
        refine sum_congr rfl fun r _ ↦ ?_
        rw [← sum_filter, sum_const, Nat.nsmul_eq_mul, mul_comm]
        have hfilt : {A ∈ 𝒜 | #A ≤ r} = 𝒜 ∩ powersetCardLe r X := by
          ext A; simp only [mem_filter, mem_inter, mem_powersetCardLe]
          exact ⟨fun ⟨hA, hcard⟩ ↦ ⟨hA, h𝒜 A hA, hcard⟩, fun ⟨hA, _, hcard⟩ ↦ ⟨hA, hcard⟩⟩
        rw [hfilt]

private lemma sum_choose_weight_eq_sum_abelDiff {n : ℕ} {w : ℕ → ℕ}
    (hw : AntitoneOn w (Set.Icc 1 n)) :
    ∑ i ∈ Finset.range n, (n - 1).choose i * w (i + 1) =
      ∑ r ∈ Finset.Icc 1 n, abelDiff n w r * ∑ i ∈ Finset.range r, (n - 1).choose i := by
  calc
    ∑ i ∈ Finset.range n, (n - 1).choose i * w (i + 1)
      = ∑ i ∈ Finset.range n, (n - 1).choose i * ∑ r ∈ Finset.Icc (i + 1) n, abelDiff n w r :=
        sum_congr rfl fun i hi ↦ by
          rw [sum_Icc_abelDiff hw (Nat.succ_pos i) (mem_range.mp hi)]
    _ = ∑ i ∈ Finset.range n, ∑ r ∈ Finset.Icc 1 n,
          if i < r then (n - 1).choose i * abelDiff n w r else 0 := by
        refine sum_congr rfl fun i hi ↦ ?_
        rw [mul_sum, ← sum_filter]; refine sum_congr ?_ fun _ _ ↦ rfl
        ext r; simp only [mem_Icc, mem_filter]; omega
    _ = ∑ r ∈ Finset.Icc 1 n, ∑ i ∈ Finset.range n,
          if i < r then (n - 1).choose i * abelDiff n w r else 0 := sum_comm
    _ = ∑ r ∈ Finset.Icc 1 n, abelDiff n w r * ∑ i ∈ Finset.range r, (n - 1).choose i := by
        refine sum_congr rfl fun r hr ↦ ?_
        rw [← sum_filter, mul_sum]
        have hfilt : {i ∈ Finset.range n | i < r} = Finset.range r := by
          ext i; simp only [mem_filter, mem_range]; have := (mem_Icc.mp hr).2; omega
        rw [hfilt]
        exact sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- **Antitone-Weighted Cross-Intersecting Theorem**: if `𝒜, ℬ ⊆ X.powerset` are cross-intersecting
and `w₁, w₂ : ℕ → ℕ` are antitone on `Set.Icc 1 #X`, then `(∑ A ∈ 𝒜, w₁ #A) * (∑ B ∈ ℬ, w₂ #B)`
is bounded above by the product of the principal-star weighted sums. -/
theorem sum_weight_mul_sum_weight_le_of_crossIntersecting_antitone {α : Type*} [DecidableEq α]
    {X : Finset α} {𝒜 ℬ : Finset (Finset α)} {w₁ w₂ : ℕ → ℕ}
    (h𝒜 : ∀ A ∈ 𝒜, A ⊆ X) (hℬ : ∀ B ∈ ℬ, B ⊆ X)
    (hcross : Set.CrossIntersecting (𝒜 : Set (Finset α)) (ℬ : Set (Finset α)))
    (hw₁ : AntitoneOn w₁ (Set.Icc 1 #X)) (hw₂ : AntitoneOn w₂ (Set.Icc 1 #X)) :
    (∑ A ∈ 𝒜, w₁ #A) * (∑ B ∈ ℬ, w₂ #B) ≤
      (∑ i ∈ Finset.range #X, (#X - 1).choose i * w₁ (i + 1)) *
        (∑ j ∈ Finset.range #X, (#X - 1).choose j * w₂ (j + 1)) := by
  by_cases hAne : 𝒜.Nonempty
  · by_cases hBne : ℬ.Nonempty
    · have h𝒜pos : ∀ A ∈ 𝒜, 1 ≤ #A := fun A hA ↦ by
        obtain ⟨B, hB⟩ := hBne
        by_contra h0
        have hAe : A = ∅ := card_eq_zero.mp (by omega)
        exact hcross hA hB (hAe ▸ disjoint_empty_left B)
      have hℬpos : ∀ B ∈ ℬ, 1 ≤ #B := fun B hB ↦ by
        obtain ⟨A, hA⟩ := hAne
        by_contra h0
        have hBe : B = ∅ := card_eq_zero.mp (by omega)
        exact hcross hA hB (hBe ▸ disjoint_empty_right A)
      rw [sum_weight_eq_sum_abelDiff h𝒜 h𝒜pos hw₁, sum_weight_eq_sum_abelDiff hℬ hℬpos hw₂,
        sum_choose_weight_eq_sum_abelDiff hw₁, sum_choose_weight_eq_sum_abelDiff hw₂,
        sum_mul_sum, sum_mul_sum]
      refine sum_le_sum fun r _ ↦ sum_le_sum fun s _ ↦ ?_
      have hborg := card_mul_card_le_of_crossIntersecting_powersetCardLe
        (𝒜 := 𝒜 ∩ powersetCardLe r X) (ℬ := ℬ ∩ powersetCardLe s X)
        inter_subset_right inter_subset_right
        (hcross.mono (coe_subset.mpr inter_subset_left) (coe_subset.mpr inter_subset_left))
      calc
        abelDiff #X w₁ r * #(𝒜 ∩ powersetCardLe r X) *
            (abelDiff #X w₂ s * #(ℬ ∩ powersetCardLe s X))
          = abelDiff #X w₁ r * abelDiff #X w₂ s *
              (#(𝒜 ∩ powersetCardLe r X) * #(ℬ ∩ powersetCardLe s X)) := by
            simp only [mul_assoc, mul_left_comm]
        _ ≤ abelDiff #X w₁ r * abelDiff #X w₂ s *
              ((∑ i ∈ Finset.range r, (#X - 1).choose i) *
                (∑ j ∈ Finset.range s, (#X - 1).choose j)) := Nat.mul_le_mul_left _ hborg
        _ = abelDiff #X w₁ r * (∑ i ∈ Finset.range r, (#X - 1).choose i) *
              (abelDiff #X w₂ s * ∑ j ∈ Finset.range s, (#X - 1).choose j) := by
            simp only [mul_assoc, mul_left_comm]
    · rw [not_nonempty_iff_eq_empty] at hBne; simp [hBne]
  · rw [not_nonempty_iff_eq_empty] at hAne; simp [hAne]

/-- Symmetric specialization of `sum_weight_mul_sum_weight_le_of_crossIntersecting_antitone` for a
single antitone weight `w : ℕ → ℕ` on `Set.Icc 1 #X`. -/
theorem sum_weight_mul_sum_weight_le_sq_of_crossIntersecting_antitone {α : Type*} [DecidableEq α]
    {X : Finset α} {𝒜 ℬ : Finset (Finset α)} {w : ℕ → ℕ}
    (h𝒜 : ∀ A ∈ 𝒜, A ⊆ X) (hℬ : ∀ B ∈ ℬ, B ⊆ X)
    (hcross : Set.CrossIntersecting (𝒜 : Set (Finset α)) (ℬ : Set (Finset α)))
    (hw : AntitoneOn w (Set.Icc 1 #X)) :
    (∑ A ∈ 𝒜, w #A) * (∑ B ∈ ℬ, w #B) ≤
      (∑ i ∈ Finset.range #X, (#X - 1).choose i * w (i + 1)) ^ 2 := by
  rw [sq]; exact sum_weight_mul_sum_weight_le_of_crossIntersecting_antitone h𝒜 hℬ hcross hw hw

/-- The principal star `{A ∈ X.powerset | x ∈ A}` is self-cross-intersecting. -/
theorem crossIntersecting_principalStar {α : Type*} [DecidableEq α] (x : α) (X : Finset α) :
    Set.CrossIntersecting (({A ∈ X.powerset | x ∈ A} : Finset (Finset α)) : Set (Finset α))
      (({A ∈ X.powerset | x ∈ A} : Finset (Finset α)) : Set (Finset α)) := fun _A hA _B hB ↦
  not_disjoint_iff.mpr ⟨x, (mem_filter.mp hA).2, (mem_filter.mp hB).2⟩

/-- Exact size-weighted sum of the principal star `{A ∈ X.powerset | x ∈ A}` for `x ∈ X`. -/
theorem sum_weight_principalStar {α : Type*} [DecidableEq α] {X : Finset α} {x : α}
    (hx : x ∈ X) (w : ℕ → ℕ) :
    ∑ A ∈ {A ∈ X.powerset | x ∈ A}, w #A =
      ∑ i ∈ Finset.range #X, (#X - 1).choose i * w (i + 1) := by
  have hbij : ∑ A ∈ {A ∈ X.powerset | x ∈ A}, w #A = ∑ B ∈ (X.erase x).powerset, w (#B + 1) := by
    refine sum_nbij' (fun A ↦ A.erase x) (fun B ↦ insert x B) ?_ ?_ ?_ ?_ ?_
    · intro A hA
      exact mem_powerset.mpr (erase_subset_erase x (mem_powerset.mp (mem_filter.mp hA).1))
    · intro B hB
      exact mem_filter.mpr ⟨mem_powerset.mpr
        (insert_subset hx ((mem_powerset.mp hB).trans (erase_subset x X))), mem_insert_self x B⟩
    · intro A hA; exact insert_erase (mem_filter.mp hA).2
    · intro B hB; exact erase_insert fun h ↦ notMem_erase x X (mem_powerset.mp hB h)
    · intro A hA
      rw [card_erase_of_mem (mem_filter.mp hA).2,
        Nat.sub_add_cancel (card_pos.mpr ⟨x, (mem_filter.mp hA).2⟩)]
  have hpow : (X.erase x).powerset =
      (Finset.range #X).biUnion fun i ↦ powersetCard i (X.erase x) := by
    ext B; simp only [mem_powerset, mem_biUnion, mem_range, mem_powersetCard]
    refine ⟨fun hB ↦ ⟨#B, ?_, hB, rfl⟩, fun ⟨_, _, hB, _⟩ ↦ hB⟩
    have hcard := card_le_card hB; rw [card_erase_of_mem hx] at hcard
    have hpos : 1 ≤ #X := card_pos.mpr ⟨x, hx⟩; omega
  rw [hbij, hpow, sum_biUnion]
  · refine sum_congr rfl fun i _ ↦ ?_
    calc
      ∑ B ∈ powersetCard i (X.erase x), w (#B + 1)
        = ∑ _B ∈ powersetCard i (X.erase x), w (i + 1) :=
          sum_congr rfl fun B hB ↦ by rw [(mem_powersetCard.mp hB).2]
      _ = #(powersetCard i (X.erase x)) * w (i + 1) := by rw [sum_const, Nat.nsmul_eq_mul]
      _ = (#X - 1).choose i * w (i + 1) := by rw [card_powersetCard, card_erase_of_mem hx]
  · intro i _ j _ hij
    exact disjoint_left.mpr fun B hBi hBj ↦
      hij ((mem_powersetCard.mp hBi).2.symm.trans (mem_powersetCard.mp hBj).2)

/-- Equality attainment in `sum_weight_mul_sum_weight_le_of_crossIntersecting_antitone` by the
principal star `{A ∈ X.powerset | x ∈ A}` for any `x ∈ X`. -/
theorem sum_weight_mul_sum_weight_principalStar {α : Type*} [DecidableEq α] {X : Finset α}
    {x : α} (hx : x ∈ X) (w₁ w₂ : ℕ → ℕ) :
    (∑ A ∈ {A ∈ X.powerset | x ∈ A}, w₁ #A) * (∑ B ∈ {B ∈ X.powerset | x ∈ B}, w₂ #B) =
      (∑ i ∈ Finset.range #X, (#X - 1).choose i * w₁ (i + 1)) *
        (∑ j ∈ Finset.range #X, (#X - 1).choose j * w₂ (j + 1)) := by
  rw [sum_weight_principalStar hx w₁, sum_weight_principalStar hx w₂]

end AntitoneWeighted

/-! ### 5. Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Concrete sharpness witness for Borg's cross-intersecting bound on `Fin 4` with `r = 2`, `s = 3`:
the bounded principal stars centered at `0` are cross-intersecting and attain `4 * 7 = 28`. -/
theorem exists_borg_sharpness_fin_four :
    Nontrivial (Fin 4) ∧
      ∃ 𝒜 ℬ : Finset (Finset (Fin 4)),
        𝒜 ⊆ powersetCardLe 2 univ ∧ ℬ ⊆ powersetCardLe 3 univ ∧
        Set.CrossIntersecting (𝒜 : Set (Finset (Fin 4))) (ℬ : Set (Finset (Fin 4))) ∧
        #𝒜 * #ℬ =
          (∑ i ∈ Finset.range 2, (4 - 1).choose i) * (∑ j ∈ Finset.range 3, (4 - 1).choose j) := by
  refine ⟨inferInstance, boundedStarFamily 0 2 univ, boundedStarFamily 0 3 univ,
    boundedStarFamily_subset_powersetCardLe 0 2 univ,
    boundedStarFamily_subset_powersetCardLe 0 3 univ,
    crossIntersecting_boundedStarFamily 2 3 univ, ?_⟩
  rw [card_boundedStarFamily (mem_univ (0 : Fin 4)) 2,
    card_boundedStarFamily (mem_univ (0 : Fin 4)) 3]; simp

/-- Concrete necessity witness for cross-intersection in Borg's bound on `Fin 4` with `r = 2`,
`s = 3`: the full Hamming balls `powersetCardLe 2 univ` and `powersetCardLe 3 univ` fail to be
cross-intersecting and strictly exceed Borg's bound (`28 < 165`). -/
theorem exists_not_crossIntersecting_gt_borg_fin_four :
    Nontrivial (Fin 4) ∧
      ∃ 𝒜 ℬ : Finset (Finset (Fin 4)),
        𝒜 ⊆ powersetCardLe 2 univ ∧ ℬ ⊆ powersetCardLe 3 univ ∧
        ¬ Set.CrossIntersecting (𝒜 : Set (Finset (Fin 4))) (ℬ : Set (Finset (Fin 4))) ∧
        (∑ i ∈ Finset.range 2, (4 - 1).choose i) * (∑ j ∈ Finset.range 3, (4 - 1).choose j) <
          #𝒜 * #ℬ := by
  refine ⟨inferInstance, powersetCardLe 2 univ, powersetCardLe 3 univ, Subset.rfl, Subset.rfl,
    fun hcr ↦ hcr (empty_mem_powersetCardLe 2 univ) (empty_mem_powersetCardLe 3 univ)
      (disjoint_empty_left ∅), ?_⟩
  rw [card_powersetCardLe, card_powersetCardLe, card_univ, Fintype.card_fin]; decide

end Witnesses

end Finset
