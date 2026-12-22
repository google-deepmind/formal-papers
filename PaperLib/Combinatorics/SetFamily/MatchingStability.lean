module

public import PaperLib.Combinatorics.SetFamily.ErdosMatching
public import PaperLib.Combinatorics.SetFamily.MatchingSaturation

import PaperLib.Combinatorics.SetFamily.HiltonMilner
import PaperLib.Combinatorics.SetFamily.UpwardShift
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring

/-!
# Matching Stability, Generalized Frankl Families, and Bollobás–Daykin–Erdős Theorem

This module develops generalized Frankl matching families, the Hilton–Milner matching stability
family, the Bollobás–Daykin–Erdős stability theorem (1976), and the canonical open conjectures of
Frankl–Kupavskii (2019) and Frankl (2020) on matching stability and non-trivial matching bounds,
entirely under standard Lean axioms:

1. **Generalized Frankl families and Hilton–Milner matching stability family**:
   `Finset.finMatchingGeneralized` (`𝒜_i(n, k, s)`) recovering `finMatchingStar` at `i = 1` and
   `finMatchingClique` at `i = k`, and `Finset.finMatchingHiltonMilner` (`ℬ(n, k, s)`) with exact
   cardinality, matching number `s`, and transversal number `s + 1`.
2. **Bollobás–Daykin–Erdős stability theorem (1976)**: under standard Lean axioms induction on `s`
   anchored
   at Hilton–Milner (`s = 1`), proving
   `#ℱ ≤ n.choose k - (n - s).choose k - (n - s - k).choose (k - 1) + 1` whenever `2 ≤ k`,
   `1 ≤ s`, `2 * k ^ 3 * s < Fintype.card α`, `(ℱ : Set (Finset α)).Sized k`,
   `setMatchingNum ℱ ≤ s`, and `s < setVertexCoverNum ℱ`.
3. **Canonical open conjectures and non-vacuity witnesses**:
   `Finset.FranklKupavskiiStabilityConjecture`, unconditional verifications in the regimes
   `2 * k ^ 3 * s < n` and `n < k * (s + 1)`, `Finset.FranklNonTrivialMatchingConjecture`, and
   concrete `[Nontrivial]` positive and negative witnesses.

## Main declarations

- `Finset.finMatchingGeneralized`, `Finset.finMatchingGeneralized_def`,
  `Finset.mem_finMatchingGeneralized`, `Finset.sized_finMatchingGeneralized`,
  `Finset.finMatchingGeneralized_one`, `Finset.finMatchingGeneralized_self`,
  `Finset.setMatchingNum_finMatchingGeneralized_le`, `Finset.finMatchingHiltonMilner`,
  `Finset.finMatchingHiltonMilner_def`, `Finset.mem_finMatchingHiltonMilner`,
  `Finset.sized_finMatchingHiltonMilner`, `Finset.card_finMatchingHiltonMilner`,
  `Finset.setMatchingNum_finMatchingHiltonMilner_le`,
  `Finset.setMatchingNum_finMatchingHiltonMilner`,
  `Finset.setVertexCoverNum_finMatchingHiltonMilner`.
- `Finset.card_le_bollobas_daykin_erdos_stability`.
- `Finset.FranklKupavskiiStabilityConjecture`, `Finset.franklKupavskiiStabilityConjecture_def`,
  `Finset.franklKupavskiiStabilityConjecture_iff`,
  `Finset.card_le_franklKupavskiiStability_of_lt_mul_succ`,
  `Finset.card_le_franklKupavskiiStability_of_two_mul_cube_lt`,
  `Finset.FranklNonTrivialMatchingConjecture`, `Finset.franklNonTrivialMatchingConjecture_def`,
  `Finset.franklNonTrivialMatchingConjecture_iff`,
  `Finset.exists_nontrivial_matchingStability_witnesses`.

## References

* Mingyang Guo, Hongliang Lu, *A stability result for almost perfect matchings*,
  arXiv:2404.09720 (2024) (source licensed under CC0 1.0).
-/

public section

open scoped Nat

namespace Finset

/-! ### 1. Generalized Frankl families and Hilton–Milner matching stability family -/

section ExtremalMatchingFamilies

/-- The generalized Frankl matching family `𝒜_i(n, k, s)`: all `k`-subsets `A` of `Fin n` having
at least `i` elements in the initial segment `{x : Fin n | x.val < (s + 1) * i - 1}`. -/
def finMatchingGeneralized (n k s i : ℕ) : Finset (Finset (Fin n)) :=
  ((univ : Finset (Fin n)).powersetCard k).filter
    (fun A ↦ i ≤ #(A.filter (fun x : Fin n ↦ x.val < (s + 1) * i - 1)))

/-- Definitional unfolding of `Finset.finMatchingGeneralized`. -/
theorem finMatchingGeneralized_def (n k s i : ℕ) :
    finMatchingGeneralized n k s i =
      ((univ : Finset (Fin n)).powersetCard k).filter
        (fun A ↦ i ≤ #(A.filter (fun x : Fin n ↦ x.val < (s + 1) * i - 1))) := by
  unfold finMatchingGeneralized; rfl

/-- Membership characterization for `Finset.finMatchingGeneralized`. -/
@[simp, grind =]
theorem mem_finMatchingGeneralized {n k s i : ℕ} {A : Finset (Fin n)} :
    A ∈ finMatchingGeneralized n k s i ↔
      #A = k ∧ i ≤ #(A.filter (fun x : Fin n ↦ x.val < (s + 1) * i - 1)) := by
  simp [finMatchingGeneralized_def]

/-- Every member of `finMatchingGeneralized n k s i` has cardinality `k`. -/
theorem sized_finMatchingGeneralized (n k s i : ℕ) :
    (finMatchingGeneralized n k s i : Set (Finset (Fin n))).Sized k :=
  fun _ hA ↦ (mem_finMatchingGeneralized.mp hA).1

/-- At `i = 1`, `finMatchingGeneralized n k s 1` coincides with the star/hitting family
`finMatchingStar n k s`. -/
@[simp]
theorem finMatchingGeneralized_one (n k s : ℕ) :
    finMatchingGeneralized n k s 1 = finMatchingStar n k s := by
  ext A
  simp only [mem_finMatchingGeneralized, mem_finMatchingStar, Nat.mul_one, Nat.add_sub_cancel,
    Nat.one_le_iff_ne_zero, card_ne_zero, Finset.Nonempty, mem_filter]
  exact and_congr_right fun _ ↦ ⟨fun ⟨x, hxA, hxs⟩ ↦ ⟨x, hxs, hxA⟩,
    fun ⟨x, hxs, hxA⟩ ↦ ⟨x, hxA, hxs⟩⟩

/-- At `i = k`, `finMatchingGeneralized n k s k` coincides with the clique family
`finMatchingClique n k s`. -/
theorem finMatchingGeneralized_self (n k s : ℕ) :
    finMatchingGeneralized n k s k = finMatchingClique n k s := by
  ext A
  simp only [mem_finMatchingGeneralized, mem_finMatchingClique, Nat.mul_comm (s + 1) k]
  refine and_congr_right fun hAk ↦ ⟨fun hge x hxA ↦ ?_, fun hall ↦ by
    rw [filter_true_of_mem hall, hAk]⟩
  have hEq : A.filter (fun y : Fin n ↦ y.val < k * (s + 1) - 1) = A :=
    eq_of_subset_of_card_le (filter_subset _ A) (by omega)
  have hxF : x ∈ A.filter (fun y : Fin n ↦ y.val < k * (s + 1) - 1) := hEq.symm ▸ hxA
  exact (mem_filter.mp hxF).2

/-- For `1 ≤ i`, the generalized Frankl family `finMatchingGeneralized n k s i` has matching
number at most `s`. -/
theorem setMatchingNum_finMatchingGeneralized_le {n k s i : ℕ} (hi : 1 ≤ i) :
    setMatchingNum (finMatchingGeneralized n k s i) ≤ s := by
  rw [setMatchingNum_le_iff]
  intro M hM
  let S : Finset (Fin n) := finInitialSegment n ((s + 1) * i - 1)
  have hle_sum : #M * i ≤ ∑ A ∈ M, #(A ∩ S) := by
    calc #M * i = ∑ _A ∈ M, i := by simp
      _ ≤ ∑ A ∈ M, #(A ∩ S) := Finset.sum_le_sum fun A hAM ↦ by
          have hmem := (mem_finMatchingGeneralized.mp (hM.1 hAM)).2
          have hEq : A ∩ S = A.filter (fun x : Fin n ↦ x.val < (s + 1) * i - 1) := by
            ext x; simp [S, mem_finInitialSegment]
          rwa [hEq]
  have hdisj : (M : Set (Finset (Fin n))).PairwiseDisjoint (fun A ↦ A ∩ S) :=
    fun A hA B hB hAB ↦ (hM.2 hA hB hAB).mono inter_subset_left inter_subset_left
  have hcard : #M * i ≤ (s + 1) * i - 1 := calc
    #M * i ≤ ∑ A ∈ M, #(A ∩ S) := hle_sum
    _ = #(M.biUnion (fun A ↦ A ∩ S)) := (card_biUnion hdisj).symm
    _ ≤ #S := card_le_card fun x hx ↦ by
        obtain ⟨A, _, hxAS⟩ := mem_biUnion.mp hx; exact (mem_inter.mp hxAS).2
    _ ≤ (s + 1) * i - 1 := by rw [card_finInitialSegment]; exact Nat.min_le_right _ _
  have hlt : #M * i < (s + 1) * i := by
    have hpos : 0 < (s + 1) * i := Nat.mul_pos (Nat.succ_pos s) (by omega)
    omega
  exact Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_right hlt)

/-- The Hilton–Milner matching stability family `ℬ(n, k, s)` on `Fin n`: all `k`-subsets meeting
`{0, ..., s - 2}`, together with the block `E = {s, ..., s + k - 1}` and all `k`-subsets
containing `s - 1` and meeting `E`. -/
def finMatchingHiltonMilner (n k s : ℕ) : Finset (Finset (Fin n)) :=
  ((univ : Finset (Fin n)).powersetCard k).filter fun B ↦
    (∃ x ∈ B, x.val < s - 1) ∨
      B = univ.filter (fun x : Fin n ↦ s ≤ x.val ∧ x.val < s + k) ∨
      ((∃ x ∈ B, x.val = s - 1) ∧ ∃ y ∈ B, s ≤ y.val ∧ y.val < s + k)

/-- Definitional unfolding of `Finset.finMatchingHiltonMilner`. -/
theorem finMatchingHiltonMilner_def (n k s : ℕ) :
    finMatchingHiltonMilner n k s =
      ((univ : Finset (Fin n)).powersetCard k).filter fun B ↦
        (∃ x ∈ B, x.val < s - 1) ∨
          B = univ.filter (fun x : Fin n ↦ s ≤ x.val ∧ x.val < s + k) ∨
          ((∃ x ∈ B, x.val = s - 1) ∧ ∃ y ∈ B, s ≤ y.val ∧ y.val < s + k) := by
  unfold finMatchingHiltonMilner; rfl

/-- Membership characterization for `Finset.finMatchingHiltonMilner`. -/
@[simp, grind =]
theorem mem_finMatchingHiltonMilner {n k s : ℕ} {B : Finset (Fin n)} :
    B ∈ finMatchingHiltonMilner n k s ↔
      #B = k ∧
        ((∃ x ∈ B, x.val < s - 1) ∨
          B = univ.filter (fun x : Fin n ↦ s ≤ x.val ∧ x.val < s + k) ∨
          ((∃ x ∈ B, x.val = s - 1) ∧ ∃ y ∈ B, s ≤ y.val ∧ y.val < s + k)) := by
  simp [finMatchingHiltonMilner_def]

/-- Every member of `finMatchingHiltonMilner n k s` has cardinality `k`. -/
theorem sized_finMatchingHiltonMilner (n k s : ℕ) :
    (finMatchingHiltonMilner n k s : Set (Finset (Fin n))).Sized k :=
  fun _ hB ↦ (mem_finMatchingHiltonMilner.mp hB).1

private lemma card_filter_val_ge_lt {n a b : ℕ} (hbn : b ≤ n) :
    #(univ.filter fun x : Fin n ↦ a ≤ x.val ∧ x.val < b) = b - a := by
  have him : (univ.filter fun x : Fin n ↦ a ≤ x.val ∧ x.val < b).image Fin.val =
      Finset.Ico a b := by
    ext m
    simp only [mem_image, mem_filter, mem_univ, true_and, mem_Ico]
    exact ⟨fun ⟨x, hx, hxm⟩ ↦ hxm ▸ hx, fun hm ↦ ⟨⟨m, by omega⟩, hm, rfl⟩⟩
  rw [← card_image_of_injective _ Fin.val_injective, him, Nat.card_Ico]

/-- Exact cardinality of `finMatchingHiltonMilner n k s`: for `1 ≤ s`, `1 ≤ k`, and `s + k ≤ n`,
equals `n.choose k - (n - s).choose k - (n - s - k).choose (k - 1) + 1`. -/
theorem card_finMatchingHiltonMilner {n k s : ℕ} (hs : 1 ≤ s) (hk : 1 ≤ k) (hsk : s + k ≤ n) :
    #(finMatchingHiltonMilner n k s) =
      n.choose k - (n - s).choose k - (n - s - k).choose (k - 1) + 1 := by
  let E : Finset (Fin n) := univ.filter (fun x : Fin n ↦ s ≤ x.val ∧ x.val < s + k)
  let x₀ : Fin n := ⟨s - 1, by omega⟩
  have hEcard : #E = k := by simpa using card_filter_val_ge_lt (n := n) (a := s) (b := s + k) hsk
  let bad : Finset (Finset (Fin n)) :=
    ((univ : Finset (Fin n)).powersetCard k).filter fun B ↦
      (∀ x ∈ B, s - 1 ≤ x.val) ∧ x₀ ∈ B ∧ ∀ y ∈ B, ¬ (s ≤ y.val ∧ y.val < s + k)
  have hbad_sub : bad ⊆ finMatchingStar n k s := fun B hB ↦ by
    obtain ⟨hBk, _, hx₀B, _⟩ := mem_filter.mp hB
    exact mem_finMatchingStar.mpr ⟨(mem_powersetCard.mp hBk).2, x₀, by simp [x₀]; omega, hx₀B⟩
  have hE_not_star : E ∉ finMatchingStar n k s := by
    rw [mem_finMatchingStar]; rintro ⟨_, x, hxs, hxE⟩; have := (mem_filter.mp hxE).2; omega
  have hHM_eq : finMatchingHiltonMilner n k s = insert E (finMatchingStar n k s \ bad) := by
    ext B
    simp only [mem_finMatchingHiltonMilner, mem_insert, mem_sdiff, mem_finMatchingStar, bad,
      mem_filter, mem_powersetCard, subset_univ, true_and]
    constructor
    · rintro ⟨hBk, ⟨x, hxB, hxs⟩ | rfl | ⟨⟨x, hxB, hxs⟩, y, hyB, hyE⟩⟩
      · exact Or.inr ⟨⟨hBk, x, by omega, hxB⟩, fun ⟨_, hge, _, _⟩ ↦ by have := hge x hxB; omega⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨⟨hBk, x, by omega, hxB⟩, fun ⟨_, _, _, hno⟩ ↦ hno y hyB hyE⟩
    · rintro (rfl | ⟨⟨hBk, x, hxs, hxB⟩, hnotbad⟩)
      · exact ⟨hEcard, Or.inr (Or.inl rfl)⟩
      · refine ⟨hBk, ?_⟩
        by_cases hlt : ∃ z ∈ B, z.val < s - 1
        · exact Or.inl hlt
        · push Not at hlt
          have hx₀B : x₀ ∈ B := (Fin.ext (by have := hlt x hxB; simp [x₀]; omega) : x = x₀) ▸ hxB
          have hy : ∃ y ∈ B, s ≤ y.val ∧ y.val < s + k := by
            by_contra hno
            exact hnotbad ⟨hBk, hlt, hx₀B, fun y hyB h ↦ hno ⟨y, hyB, h⟩⟩
          exact Or.inr (Or.inr ⟨⟨x₀, hx₀B, by simp [x₀]⟩, hy⟩)
  let R : Finset (Fin n) := univ.filter (fun z : Fin n ↦ s + k ≤ z.val)
  have hRcard : #R = n - s - k := by
    have hEq : R = univ.filter (fun z : Fin n ↦ s + k ≤ z.val ∧ z.val < n) := by
      ext z; simp [R]
    rw [hEq, card_filter_val_ge_lt le_rfl]; omega
  have hbad_eq : bad = (R.powersetCard (k - 1)).image (insert x₀) := by
    ext B
    simp only [bad, mem_filter, mem_powersetCard, subset_univ, true_and, mem_image]
    constructor
    · rintro ⟨hBk, hge, hx₀B, hnoE⟩
      refine ⟨B.erase x₀, ⟨fun z hz ↦ ?_, by rw [card_erase_of_mem hx₀B, hBk]⟩, insert_erase hx₀B⟩
      obtain ⟨hzx, hzB⟩ := mem_erase.mp hz
      have h1 := hge z hzB; have h2 := hnoE z hzB
      have hne : z.val ≠ s - 1 := fun h ↦ hzx (Fin.ext (by simp [x₀, h]))
      exact mem_filter.mpr ⟨mem_univ z, by omega⟩
    · rintro ⟨Q, ⟨hQR, hQk⟩, rfl⟩
      have hx₀notQ : x₀ ∉ Q := fun h ↦ by
        have := (mem_filter.mp (hQR h)).2; simp [x₀] at this; omega
      refine ⟨by rw [card_insert_of_notMem hx₀notQ, hQk]; omega, fun z hz ↦ ?_, mem_insert_self _ _,
        fun z hz ⟨hlo, hhi⟩ ↦ ?_⟩
      · rcases mem_insert.mp hz with rfl | hzQ
        · simp [x₀]
        · have := (mem_filter.mp (hQR hzQ)).2; omega
      · rcases mem_insert.mp hz with rfl | hzQ
        · simp [x₀] at hlo; omega
        · have := (mem_filter.mp (hQR hzQ)).2; omega
  have hinj : Set.InjOn (insert x₀) (R.powersetCard (k - 1) : Set (Finset (Fin n))) := by
    intro Q₁ hQ₁ Q₂ hQ₂ hEq
    have hx₁ : x₀ ∉ Q₁ := fun h ↦ by
      have := (mem_filter.mp ((mem_powersetCard.mp hQ₁).1 h)).2; simp [x₀] at this; omega
    have hx₂ : x₀ ∉ Q₂ := fun h ↦ by
      have := (mem_filter.mp ((mem_powersetCard.mp hQ₂).1 h)).2; simp [x₀] at this; omega
    have := congrArg (fun S ↦ S.erase x₀) hEq
    rwa [erase_insert hx₁, erase_insert hx₂] at this
  have hE_not_sdiff : E ∉ finMatchingStar n k s \ bad := fun h ↦ hE_not_star (mem_sdiff.mp h).1
  rw [hHM_eq, card_insert_of_notMem hE_not_sdiff, card_sdiff_of_subset hbad_sub,
    card_finMatchingStar, hbad_eq, card_image_of_injOn hinj, card_powersetCard, hRcard]

/-- The matching number of `finMatchingHiltonMilner n k s` is at most `s` whenever `1 ≤ s`. -/
theorem setMatchingNum_finMatchingHiltonMilner_le {n k s : ℕ} (hs : 1 ≤ s) :
    setMatchingNum (finMatchingHiltonMilner n k s) ≤ s := by
  rw [setMatchingNum_le_iff]
  intro M hM
  let S : Finset (Fin n) := finInitialSegment n (s - 1)
  let M₁ : Finset (Finset (Fin n)) := M.filter (fun B ↦ ¬ Disjoint B S)
  let M₂ : Finset (Finset (Fin n)) := M.filter (fun B ↦ Disjoint B S)
  have hM₁_le : #M₁ ≤ s - 1 := by
    have hdisj : (M₁ : Set (Finset (Fin n))).PairwiseDisjoint (fun B ↦ B ∩ S) :=
      fun A hA B hB hAB ↦
        (hM.2 (mem_filter.mp hA).1 (mem_filter.mp hB).1 hAB).mono inter_subset_left
          inter_subset_left
    calc #M₁ = ∑ _B ∈ M₁, 1 := by simp
      _ ≤ ∑ B ∈ M₁, #(B ∩ S) := Finset.sum_le_sum fun B hB ↦
          card_pos.mpr (not_disjoint_iff_nonempty_inter.mp (mem_filter.mp hB).2)
      _ = #(M₁.biUnion (fun B ↦ B ∩ S)) := (card_biUnion hdisj).symm
      _ ≤ #S := card_le_card fun x hx ↦ by
          obtain ⟨B, _, hxBS⟩ := mem_biUnion.mp hx; exact (mem_inter.mp hxBS).2
      _ ≤ s - 1 := by rw [card_finInitialSegment]; exact Nat.min_le_right _ _
  have hM₂_le : #M₂ ≤ 1 := by
    by_contra hgt
    obtain ⟨A, hA, B, hB, hAB⟩ := one_lt_card.mp (by omega : 1 < #M₂)
    have hAM : A ∈ M := (mem_filter.mp hA).1
    have hBM : B ∈ M := (mem_filter.mp hB).1
    have hA_no : ¬ ∃ x ∈ A, x.val < s - 1 := fun ⟨x, hxA, hxs⟩ ↦
      Finset.disjoint_left.mp (mem_filter.mp hA).2 hxA (mem_finInitialSegment.mpr hxs)
    have hB_no : ¬ ∃ x ∈ B, x.val < s - 1 := fun ⟨x, hxB, hxs⟩ ↦
      Finset.disjoint_left.mp (mem_filter.mp hB).2 hxB (mem_finInitialSegment.mpr hxs)
    have hA_rest := (mem_finMatchingHiltonMilner.mp (hM.1 hAM)).2.resolve_left hA_no
    have hB_rest := (mem_finMatchingHiltonMilner.mp (hM.1 hBM)).2.resolve_left hB_no
    have hdisjAB := hM.2 hAM hBM hAB
    rcases hA_rest with rfl | ⟨⟨xA, hxA, hxAval⟩, yA, hyA, hyAE⟩
    · rcases hB_rest with rfl | ⟨_, yB, hyB, hyBE⟩
      · exact hAB rfl
      · exact Finset.disjoint_left.mp hdisjAB (mem_filter.mpr ⟨mem_univ yB, hyBE⟩) hyB
    · rcases hB_rest with rfl | ⟨⟨xB, hxB, hxBval⟩, _⟩
      · exact Finset.disjoint_left.mp hdisjAB hyA (mem_filter.mpr ⟨mem_univ yA, hyAE⟩)
      · exact Finset.disjoint_left.mp hdisjAB hxA
          ((Fin.ext (hxAval.trans hxBval.symm) : xA = xB) ▸ hxB)
  have hsum : #M = #M₁ + #M₂ := by
    simpa [M₁, M₂] using (card_filter_add_card_filter_not (s := M) (fun B ↦ ¬ Disjoint B S)).symm
  omega

/-- Exact matching number of `finMatchingHiltonMilner n k s`: equals `s` whenever `1 ≤ s`,
`1 ≤ k`, `s + k ≤ n`, and `k * s ≤ n`. -/
theorem setMatchingNum_finMatchingHiltonMilner {n k s : ℕ} (hs : 1 ≤ s) (hk : 1 ≤ k)
    (hsk : s + k ≤ n) (hks : k * s ≤ n) :
    setMatchingNum (finMatchingHiltonMilner n k s) = s := by
  refine le_antisymm (setMatchingNum_finMatchingHiltonMilner_le hs) ?_
  let E : Finset (Fin n) := univ.filter (fun x : Fin n ↦ s ≤ x.val ∧ x.val < s + k)
  let R : Finset (Fin n) := univ.filter (fun x : Fin n ↦ x.val = s - 1 ∨ s + k ≤ x.val)
  have hE_mem : E ∈ finMatchingHiltonMilner n k s := mem_finMatchingHiltonMilner.mpr
    ⟨by simpa [E] using card_filter_val_ge_lt (n := n) (a := s) (b := s + k) hsk,
      Or.inr (Or.inl rfl)⟩
  have hR_card : (s - 1) * (k - 1) ≤ #R := by
    have hdisj : Disjoint (univ.filter fun x : Fin n ↦ x.val = s - 1)
        (univ.filter fun x : Fin n ↦ s + k ≤ x.val) :=
      disjoint_left.mpr fun x hx1 hx2 ↦ by
        have := (mem_filter.mp hx1).2; have := (mem_filter.mp hx2).2; omega
    have hunion : R = (univ.filter fun x : Fin n ↦ x.val = s - 1) ∪
        (univ.filter fun x : Fin n ↦ s + k ≤ x.val) := by ext x; simp [R]
    have h1 : #(univ.filter fun x : Fin n ↦ x.val = s - 1) = 1 := by
      rw [show (univ.filter fun x : Fin n ↦ x.val = s - 1) = {⟨s - 1, by omega⟩} by
        ext x; simp [Fin.ext_iff], card_singleton]
    have h2 : #(univ.filter fun x : Fin n ↦ s + k ≤ x.val) = n - s - k := by
      rw [show (univ.filter fun x : Fin n ↦ s + k ≤ x.val) =
        univ.filter (fun x : Fin n ↦ s + k ≤ x.val ∧ x.val < n) by ext x; simp,
        card_filter_val_ge_lt le_rfl]; omega
    have hR_eq : #R = n - s - k + 1 := by
      rw [hunion, card_union_of_disjoint hdisj, h1, h2]; omega
    have hprod : (s - 1) * (k - 1) + (s + k - 1) = k * s := by
      obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      rw [Nat.add_sub_cancel, Nat.add_sub_cancel,
        show s' + 1 + (k' + 1) - 1 = s' + k' + 1 by omega]; ring
    omega
  let enumR : Fin #R ≃ R := (Fintype.equivFinOfCardEq (Fintype.card_coe R)).symm
  have hidx_lt : ∀ (j : Fin (s - 1)) (t : Fin (k - 1)), j.val * (k - 1) + t.val < #R :=
    fun j t ↦ by
      have h1 : (j.val + 1) * (k - 1) ≤ (s - 1) * (k - 1) := Nat.mul_le_mul_right _ (by omega)
      have h2 : j.val * (k - 1) + t.val < (j.val + 1) * (k - 1) := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      omega
  let elemR : Fin (s - 1) → Fin (k - 1) → Fin n :=
    fun j t ↦ (enumR ⟨j.val * (k - 1) + t.val, hidx_lt j t⟩).val
  have helemR_mem : ∀ j t, (elemR j t).val = s - 1 ∨ s + k ≤ (elemR j t).val := fun j t ↦
    (mem_filter.mp (enumR ⟨j.val * (k - 1) + t.val, hidx_lt j t⟩).property).2
  let block : Fin (s - 1) → Finset (Fin n) := fun j ↦
    insert ⟨j.val, by omega⟩ ((univ : Finset (Fin (k - 1))).image (elemR j))
  have hblock_card : ∀ j : Fin (s - 1), #(block j) = k := fun j ↦ by
    have hnot : (⟨j.val, by omega⟩ : Fin n) ∉ (univ : Finset (Fin (k - 1))).image (elemR j) :=
      fun hmem ↦ by
        obtain ⟨t, _, hEq⟩ := mem_image.mp hmem
        have hval : (elemR j t).val = j.val := congrArg Fin.val hEq
        have hRmem := helemR_mem j t; omega
    have hinj : Function.Injective (elemR j) := fun t₁ t₂ hEq ↦ by
      have h2 := congrArg Fin.val (enumR.injective (Subtype.ext hEq))
      dsimp at h2; exact Fin.ext (by omega)
    rw [card_insert_of_notMem hnot, card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
    omega
  have hblock_mem : ∀ j : Fin (s - 1), block j ∈ finMatchingHiltonMilner n k s := fun j ↦
    mem_finMatchingHiltonMilner.mpr
      ⟨hblock_card j, Or.inl ⟨⟨j.val, by omega⟩, mem_insert_self _ _, j.isLt⟩⟩
  have hblock_disj_E : ∀ j : Fin (s - 1), Disjoint (block j) E := fun j ↦
    disjoint_left.mpr fun x hx hxE ↦ by
      have hxEval := (mem_filter.mp hxE).2
      rcases mem_insert.mp hx with rfl | hx'
      · dsimp at hxEval; omega
      · obtain ⟨t, _, rfl⟩ := mem_image.mp hx'
        have := helemR_mem j t; omega
  have hblock_disj : ∀ j₁ j₂ : Fin (s - 1), j₁ ≠ j₂ → Disjoint (block j₁) (block j₂) :=
    fun j₁ j₂ hne ↦ disjoint_left.mpr fun x hx₁ hx₂ ↦ by
      rcases mem_insert.mp hx₁ with rfl | hx₁'
      · rcases mem_insert.mp hx₂ with hEq | hx₂'
        · exact hne (Fin.ext (by simpa using congrArg Fin.val hEq))
        · obtain ⟨t, _, hEq⟩ := mem_image.mp hx₂'
          have hRmem := helemR_mem j₂ t
          have hval : (elemR j₂ t).val = j₁.val := congrArg Fin.val hEq; omega
      · obtain ⟨t₁, _, rfl⟩ := mem_image.mp hx₁'
        rcases mem_insert.mp hx₂ with hEq | hx₂'
        · have hRmem := helemR_mem j₁ t₁
          have hval : (elemR j₁ t₁).val = j₂.val := congrArg Fin.val hEq; omega
        · obtain ⟨t₂, _, hEq⟩ := mem_image.mp hx₂'
          have h2 := congrArg Fin.val (enumR.injective (Subtype.ext hEq))
          dsimp at h2
          rcases lt_or_gt_of_ne (fun h ↦ hne (Fin.ext h)) with hlt | hgt
          · have : (j₁.val + 1) * (k - 1) ≤ j₂.val * (k - 1) := Nat.mul_le_mul_right _ (by omega)
            rw [Nat.add_mul, Nat.one_mul] at this; omega
          · have : (j₂.val + 1) * (k - 1) ≤ j₁.val * (k - 1) := Nat.mul_le_mul_right _ (by omega)
            rw [Nat.add_mul, Nat.one_mul] at this; omega
  let M : Finset (Finset (Fin n)) := insert E ((univ : Finset (Fin (s - 1))).image block)
  have hblock_inj : Function.Injective block := fun j₁ j₂ hEq ↦ by
    by_contra hne
    have hdisj := hblock_disj j₁ j₂ hne
    rw [hEq, disjoint_self, Finset.bot_eq_empty] at hdisj
    have hcard := hblock_card j₂; rw [hdisj, card_empty] at hcard; omega
  have hE_not : E ∉ (univ : Finset (Fin (s - 1))).image block := fun hmem ↦ by
    obtain ⟨j, _, hjE⟩ := mem_image.mp hmem
    have hdisj := hblock_disj_E j
    rw [hjE, disjoint_self, Finset.bot_eq_empty] at hdisj
    have hcard := hblock_card j; rw [hjE, hdisj, card_empty] at hcard; omega
  have hM : IsSetMatching M (finMatchingHiltonMilner n k s) := by
    rw [isSetMatching_iff]
    refine ⟨insert_subset hE_mem (fun B hB ↦ by
      obtain ⟨j, _, rfl⟩ := mem_image.mp hB; exact hblock_mem j), ?_⟩
    intro A hA B hB hAB
    rcases mem_insert.mp hA with rfl | hA'
    · rcases mem_insert.mp hB with rfl | hB'
      · exact (hAB rfl).elim
      · obtain ⟨j, _, rfl⟩ := mem_image.mp hB'; exact (hblock_disj_E j).symm
    · obtain ⟨j₁, _, rfl⟩ := mem_image.mp hA'
      rcases mem_insert.mp hB with rfl | hB'
      · exact hblock_disj_E j₁
      · obtain ⟨j₂, _, rfl⟩ := mem_image.mp hB'
        exact hblock_disj j₁ j₂ fun h ↦ hAB (congrArg block h)
  have hMcard : #M = s := by
    rw [card_insert_of_notMem hE_not, card_image_of_injective _ hblock_inj, card_univ,
      Fintype.card_fin]; omega
  calc s = #M := hMcard.symm
    _ ≤ setMatchingNum (finMatchingHiltonMilner n k s) := le_setMatchingNum_of_isSetMatching hM

/-- Exact transversal number of `finMatchingHiltonMilner n k s`: equals `s + 1` whenever `1 ≤ s`,
`2 ≤ k`, and `s + k ≤ n`. -/
theorem setVertexCoverNum_finMatchingHiltonMilner {n k s : ℕ} (hs : 1 ≤ s) (hk : 2 ≤ k)
    (hsk : s + k ≤ n) : setVertexCoverNum (finMatchingHiltonMilner n k s) = s + 1 := by
  have h0 : (∅ : Finset (Fin n)) ∉ finMatchingHiltonMilner n k s := fun h ↦ by
    have := (mem_finMatchingHiltonMilner.mp h).1; rw [card_empty] at this; omega
  refine le_antisymm ?_ ?_
  · let T : Finset (Fin n) := finInitialSegment n (s + 1)
    have hT : IsSetVertexCover (finMatchingHiltonMilner n k s) T := isSetVertexCover_iff.mpr
      fun B hB hdisj ↦ by
        rcases (mem_finMatchingHiltonMilner.mp hB).2 with ⟨x, hxB, hxs⟩ | rfl | ⟨⟨x, hxB, hxs⟩, _⟩
        · exact Finset.disjoint_left.mp hdisj hxB (mem_finInitialSegment.mpr (by omega))
        · exact Finset.disjoint_left.mp hdisj
            (mem_filter.mpr ⟨mem_univ ⟨s, by omega⟩, by dsimp; omega⟩)
            (mem_finInitialSegment.mpr (by dsimp; omega))
        · exact Finset.disjoint_left.mp hdisj hxB (mem_finInitialSegment.mpr (by omega))
    calc setVertexCoverNum (finMatchingHiltonMilner n k s) ≤ #T :=
          setVertexCoverNum_le_card_of_isSetVertexCover hT
      _ = s + 1 := card_finInitialSegment_of_le (by omega)
  · rw [← Nat.lt_iff_add_one_le, lt_setVertexCoverNum_iff h0]
    intro T hTs hT
    let E : Finset (Fin n) := univ.filter (fun x : Fin n ↦ s ≤ x.val ∧ x.val < s + k)
    let x₀ : Fin n := ⟨s - 1, by omega⟩
    let S : Finset (Fin n) := finInitialSegment n (s - 1)
    have hEcard : #E = k := by
      simpa [E] using card_filter_val_ge_lt (n := n) (a := s) (b := s + k) hsk
    obtain ⟨y₀, hy₀E, hy₀T⟩ := not_disjoint_iff.mp (isSetVertexCover_iff.mp hT
      (mem_finMatchingHiltonMilner.mpr ⟨hEcard, Or.inr (Or.inl rfl)⟩))
    have hS_sub : S ⊆ T := fun z hzS ↦ by
      by_contra hzT
      have hcard_compl : k - 1 ≤ #(univ \ insert z T) := by
        rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
          card_insert_of_notMem hzT]; omega
      obtain ⟨Q, hQsub, hQcard⟩ := exists_subset_card_eq hcard_compl
      have hzQ : z ∉ Q := fun h ↦ (mem_sdiff.mp (hQsub h)).2 (mem_insert_self z T)
      have hBmem : insert z Q ∈ finMatchingHiltonMilner n k s := mem_finMatchingHiltonMilner.mpr
        ⟨by rw [card_insert_of_notMem hzQ, hQcard]; omega,
          Or.inl ⟨z, mem_insert_self z Q, mem_finInitialSegment.mp hzS⟩⟩
      refine isSetVertexCover_iff.mp hT hBmem (disjoint_left.mpr fun w hwB hwT ↦ ?_)
      rcases mem_insert.mp hwB with rfl | hwQ
      · exact hzT hwT
      · exact (mem_sdiff.mp (hQsub hwQ)).2 (mem_insert_of_mem hwT)
    have hy₀S : y₀ ∉ S := fun h ↦ by
      have := mem_finInitialSegment.mp h; have := (mem_filter.mp hy₀E).2; omega
    have hTeq : T = insert y₀ S := (eq_of_subset_of_card_le (insert_subset hy₀T hS_sub) (by
      rw [card_insert_of_notMem hy₀S, card_finInitialSegment_of_le (by omega)]; omega)).symm
    have hx₀T : x₀ ∉ T := by
      rw [hTeq, mem_insert]
      rintro (hEq | hx₀S)
      · have := (mem_filter.mp hy₀E).2; have := congrArg Fin.val hEq; simp [x₀] at this; omega
      · have := mem_finInitialSegment.mp hx₀S; simp [x₀] at this
    obtain ⟨y₁, hy₁E⟩ := card_pos.mp
      (by rw [card_erase_of_mem hy₀E, hEcard]; omega : 0 < #(E.erase y₀))
    obtain ⟨hy₁ne, hy₁inE⟩ := mem_erase.mp hy₁E
    have hy₁T : y₁ ∉ T := by
      rw [hTeq, mem_insert]
      rintro (rfl | hy₁S)
      · exact hy₁ne rfl
      · have := mem_finInitialSegment.mp hy₁S; have := (mem_filter.mp hy₁inE).2; omega
    have hx₀ne_y₁ : x₀ ≠ y₁ := fun h ↦ by
      have := (mem_filter.mp hy₁inE).2; have := congrArg Fin.val h; simp [x₀] at this; omega
    have hrem_card : k - 2 ≤ #(univ \ insert x₀ (insert y₁ T)) := by
      rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
      have h1 : #(insert x₀ (insert y₁ T)) ≤ #T + 2 :=
        (card_insert_le _ _).trans (Nat.add_le_add_right (card_insert_le _ _) 1)
      omega
    obtain ⟨Q, hQsub, hQcard⟩ := exists_subset_card_eq hrem_card
    have hx₀Q : x₀ ∉ Q := fun h ↦ (mem_sdiff.mp (hQsub h)).2 (mem_insert_self _ _)
    have hy₁Q : y₁ ∉ Q := fun h ↦
      (mem_sdiff.mp (hQsub h)).2 (mem_insert_of_mem (mem_insert_self _ _))
    have hBmem : insert x₀ (insert y₁ Q) ∈ finMatchingHiltonMilner n k s :=
      mem_finMatchingHiltonMilner.mpr
        ⟨by rw [card_insert_of_notMem (by simp [hx₀ne_y₁, hx₀Q]), card_insert_of_notMem hy₁Q,
            hQcard]; omega,
          Or.inr (Or.inr ⟨⟨x₀, mem_insert_self _ _, by simp [x₀]⟩,
            y₁, mem_insert_of_mem (mem_insert_self _ _), (mem_filter.mp hy₁inE).2⟩)⟩
    refine isSetVertexCover_iff.mp hT hBmem (disjoint_left.mpr fun w hwB hwT ↦ ?_)
    rcases mem_insert.mp hwB with rfl | hw'
    · exact hx₀T hwT
    · rcases mem_insert.mp hw' with rfl | hwQ
      · exact hy₁T hwT
      · exact (mem_sdiff.mp (hQsub hwQ)).2 (mem_insert_of_mem (mem_insert_of_mem hwT))

end ExtremalMatchingFamilies

/-! ### 2. Bollobás–Daykin–Erdős stability theorem under standard Lean axioms -/

section BollobasDaykinErdosStability

private lemma choose_sub_choose_eq_sum_range_aux (n k s : ℕ) (hk : 1 ≤ k) (hsn : s ≤ n) :
    n.choose k - (n - s).choose k = ∑ i ∈ Finset.range s, (n - 1 - i).choose (k - 1) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Finset.sum_range_succ, ← ih (by omega)]
    have hstep : (n - s).choose k = (n - 1 - s).choose k + (n - 1 - s).choose (k - 1) := by
      obtain ⟨m, hm⟩ : ∃ m, n - s = m + 1 := ⟨n - 1 - s, by omega⟩
      obtain ⟨k', hk'⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      rw [hm, hk', show n - 1 - s = m by omega, Nat.add_sub_cancel, Nat.choose_succ_succ',
        Nat.add_comm]
    have hle1 : (n - s).choose k ≤ n.choose k := Nat.choose_le_choose k (Nat.sub_le n s)
    have hle2 : (n - (s + 1)).choose k ≤ (n - s).choose k := Nat.choose_le_choose k (by omega)
    rw [show n - (s + 1) = n - 1 - s by omega]; omega

private lemma pow_mul_choose_le_pow_mul_choose_aux :
    ∀ (r b a : ℕ), b ≤ a → (b + 1 - r) ^ r * a.choose r ≤ a ^ r * b.choose r
  | 0, _, _, _ => by simp
  | r + 1, 0, _, _ => by simp
  | r + 1, _ + 1, 0, hba => by omega
  | r + 1, b' + 1, a' + 1, hba => by
    by_cases hbr : b' < r
    · simp [show b' + 1 + 1 - (r + 1) = 0 by omega]
    · have ih := pow_mul_choose_le_pow_mul_choose_aux r b' a' (by omega)
      rw [show b' + 1 + 1 - (r + 1) = b' - r + 1 by omega]
      rw [show b' + 1 - r = b' - r + 1 by omega] at ih
      have hcoef : (b' - r + 1) * a' ^ r ≤ (a' + 1) ^ r * (b' + 1) := by
        calc (b' - r + 1) * a' ^ r ≤ (b' + 1) * a' ^ r := Nat.mul_le_mul_right _ (by omega)
          _ ≤ (b' + 1) * (a' + 1) ^ r :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ a') r)
          _ = (a' + 1) ^ r * (b' + 1) := Nat.mul_comm _ _
      have hall : ((b' - r + 1) ^ (r + 1) * (a' + 1).choose (r + 1)) * (r + 1) ≤
          ((a' + 1) ^ (r + 1) * (b' + 1).choose (r + 1)) * (r + 1) := by
        calc ((b' - r + 1) ^ (r + 1) * (a' + 1).choose (r + 1)) * (r + 1)
            = (b' - r + 1) ^ (r + 1) * ((a' + 1).choose (r + 1) * (r + 1)) := Nat.mul_assoc _ _ _
          _ = (b' - r + 1) * (a' + 1) * ((b' - r + 1) ^ r * a'.choose r) := by
              rw [pow_succ, ← Nat.add_one_mul_choose_eq a' r]; ring
          _ ≤ (b' - r + 1) * (a' + 1) * (a' ^ r * b'.choose r) := Nat.mul_le_mul_left _ ih
          _ = (a' + 1) * ((b' - r + 1) * a' ^ r) * b'.choose r := by ring
          _ ≤ (a' + 1) * ((a' + 1) ^ r * (b' + 1)) * b'.choose r :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hcoef)
          _ = (a' + 1) ^ (r + 1) * ((b' + 1) * b'.choose r) := by rw [pow_succ']; ring
          _ = (a' + 1) ^ (r + 1) * ((b' + 1).choose (r + 1) * (r + 1)) := by
              rw [Nat.add_one_mul_choose_eq b' r]
          _ = ((a' + 1) ^ (r + 1) * (b' + 1).choose (r + 1)) * (r + 1) := (Nat.mul_assoc _ _ _).symm
      exact Nat.le_of_mul_le_mul_right hall (Nat.succ_pos r)

private lemma sq_mul_sq_mul_choose_sub_two_le_stability {n k s : ℕ} (hk : 2 ≤ k) (hs : 2 ≤ s)
    (hn : 2 * k ^ 3 * s < n) :
    k ^ 2 * s ^ 2 * (n - 2).choose (k - 2) ≤
      n.choose k - (n - s).choose k - (n - s - k).choose (k - 1) + 1 := by
  have hk3 : 8 ≤ k ^ 3 := Nat.pow_le_pow_left hk 3
  have hn16 : 16 * s < n := calc
    16 * s ≤ (2 * k ^ 3) * s := Nat.mul_le_mul_right s (by omega)
    _ < n := hn
  have hsum_ge : (s - 1) * (n - s).choose (k - 1) ≤
      n.choose k - (n - s).choose k - (n - s - k).choose (k - 1) := by
    rw [choose_sub_choose_eq_sum_range_aux n k s (by omega) (by omega)]
    have hsplit : ∑ i ∈ Finset.range s, (n - 1 - i).choose (k - 1) =
        (∑ i ∈ Finset.range (s - 1), (n - 1 - i).choose (k - 1)) + (n - s).choose (k - 1) := by
      have h1 := Finset.sum_range_succ (fun i ↦ (n - 1 - i).choose (k - 1)) (s - 1)
      rw [show s - 1 + 1 = s by omega, show n - 1 - (s - 1) = n - s by omega] at h1; exact h1
    rw [hsplit]
    have htail : (n - s - k).choose (k - 1) ≤ (n - s).choose (k - 1) :=
      Nat.choose_le_choose (k - 1) (Nat.sub_le _ _)
    have hfront : (s - 1) * (n - s).choose (k - 1) ≤
        ∑ i ∈ Finset.range (s - 1), (n - 1 - i).choose (k - 1) := by
      calc (s - 1) * (n - s).choose (k - 1)
          = ∑ _i ∈ Finset.range (s - 1), (n - s).choose (k - 1) := by simp
        _ ≤ ∑ i ∈ Finset.range (s - 1), (n - 1 - i).choose (k - 1) :=
            Finset.sum_le_sum fun i hi ↦
              Nat.choose_le_choose (k - 1) (by have := Finset.mem_range.mp hi; omega)
    omega
  suffices hmain : k ^ 2 * s ^ 2 * (n - 2).choose (k - 2) ≤ (s - 1) * (n - s).choose (k - 1) by
    omega
  have hks_le_n : k + s ≤ n := by
    have hk_le : k * s ≤ k ^ 3 * s := Nat.mul_le_mul_right s (Nat.le_self_pow (by decide) k)
    have hs_le : s ≤ k ^ 3 * s := Nat.le_mul_of_pos_left s (by omega)
    have hk_le1 : k ≤ k * s := Nat.le_mul_of_pos_right k (by omega)
    have : 2 * k ^ 3 * s = k ^ 3 * s + k ^ 3 * s := by ring
    omega
  have habs_ns : (n - s - (k - 2)) * (n - s).choose (k - 2) =
      (k - 1) * (n - s).choose (k - 1) := by
    obtain ⟨k'', rfl⟩ : ∃ k'', k = k'' + 2 := ⟨k - 2, by omega⟩
    rw [show k'' + 2 - 2 = k'' by omega, show k'' + 2 - 1 = k'' + 1 by omega]
    calc (n - s - k'') * (n - s).choose k''
        = (n - s).choose k'' * (n - s - k'') := Nat.mul_comm _ _
      _ = (n - s).choose (k'' + 1) * (k'' + 1) := (Nat.choose_succ_right_eq (n - s) k'').symm
      _ = (k'' + 1) * (n - s).choose (k'' + 1) := Nat.mul_comm _ _
  have hbernoulli : ∀ (r m u : ℕ), u ≤ m → m ^ r ≤ u ^ r + r * (m - u) * m ^ (r - 1) := by
    intro r m u hum
    induction r with
    | zero => simp
    | succ r ih =>
      rcases r with _ | r
      · simp [Nat.add_sub_of_le hum]
      · have h2 : u ^ (r + 2) = u * u ^ (r + 1) := pow_succ' u (r + 1)
        calc m ^ (r + 2)
            = u * m ^ (r + 1) + (m - u) * m ^ (r + 1) := by
              rw [← Nat.add_mul, Nat.add_sub_of_le hum, pow_succ']
          _ ≤ u * (u ^ (r + 1) + (r + 1) * (m - u) * m ^ r) + (m - u) * m ^ (r + 1) := by
              gcongr; simpa using ih
          _ = u ^ (r + 2) + (r + 1) * (m - u) * (u * m ^ r) + (m - u) * m ^ (r + 1) := by
              rw [h2]; ring
          _ ≤ u ^ (r + 2) + (r + 1) * (m - u) * (m * m ^ r) + (m - u) * m ^ (r + 1) := by gcongr
          _ = u ^ (r + 2) + (r + 2) * (m - u) * m ^ (r + 1) := by rw [← pow_succ']; ring
  rcases eq_or_lt_of_le hs with rfl | hs3
  · have hcoef2 : k ^ 2 * 2 ^ 2 * (k - 1) ≤ n - 2 - (k - 2) := by
      obtain ⟨k2, rfl⟩ : ∃ k2, k = k2 + 2 := ⟨k - 2, by omega⟩
      rw [show k2 + 2 - 1 = k2 + 1 by omega, show k2 + 2 - 2 = k2 by omega]
      have hid : 2 * (k2 + 2) ^ 3 * 2 =
          ((k2 + 2) ^ 2 * 2 ^ 2 * (k2 + 1) + 2 + k2) + (4 * k2 ^ 2 + 15 * k2 + 14) := by ring
      omega
    have hmul : (k - 1) * (k ^ 2 * 2 ^ 2 * (n - 2).choose (k - 2)) ≤
        (k - 1) * ((2 - 1) * (n - 2).choose (k - 1)) := by
      calc (k - 1) * (k ^ 2 * 2 ^ 2 * (n - 2).choose (k - 2))
          = (k ^ 2 * 2 ^ 2 * (k - 1)) * (n - 2).choose (k - 2) := by ring
        _ ≤ (n - 2 - (k - 2)) * (n - 2).choose (k - 2) := Nat.mul_le_mul_right _ hcoef2
        _ = (k - 1) * (n - 2).choose (k - 1) := habs_ns
        _ = (k - 1) * ((2 - 1) * (n - 2).choose (k - 1)) := by ring
    exact Nat.le_of_mul_le_mul_left hmul (by omega)
  · have hchoose8 : 7 * (n - 2).choose (k - 2) ≤ 8 * (n - s).choose (k - 2) := by
      rcases eq_or_lt_of_le hk with rfl | hk3'
      · simp
      · set u := n - s + 1 - (k - 2)
        have hum : u ≤ n - 2 := by omega
        have hdiff : n - 2 - u = s + k - 5 := by omega
        have hsmall : 8 * ((k - 2) * (n - 2 - u)) ≤ n - 2 := by
          rw [hdiff]
          obtain ⟨k'', rfl⟩ : ∃ k'', k = k'' + 3 := ⟨k - 3, by omega⟩
          obtain ⟨s'', rfl⟩ : ∃ s'', s = s'' + 3 := ⟨s - 3, by omega⟩
          rw [show k'' + 3 - 2 = k'' + 1 by omega,
            show s'' + 3 + (k'' + 3) - 5 = s'' + k'' + 1 by omega]
          have hid : 2 * (k'' + 3) ^ 3 * (s'' + 3) =
              8 * ((k'' + 1) * (s'' + k'' + 1)) + 2 +
                (2 * k'' ^ 3 * s'' + 6 * k'' ^ 3 + 18 * k'' ^ 2 * s'' + 46 * k'' ^ 2 +
                  46 * k'' * s'' + 146 * k'' + 46 * s'' + 152) := by ring
          omega
        have hr1 : 1 ≤ k - 2 := by omega
        have hb := hbernoulli (k - 2) (n - 2) u hum
        have hterm : 8 * ((k - 2) * (n - 2 - u) * (n - 2) ^ (k - 2 - 1)) ≤ (n - 2) ^ (k - 2) := by
          calc 8 * ((k - 2) * (n - 2 - u) * (n - 2) ^ (k - 2 - 1))
              = (8 * ((k - 2) * (n - 2 - u))) * (n - 2) ^ (k - 2 - 1) := by ring
            _ ≤ (n - 2) * (n - 2) ^ (k - 2 - 1) := Nat.mul_le_mul_right _ hsmall
            _ = (n - 2) ^ (k - 2) := by conv_rhs => rw [← Nat.sub_add_cancel hr1, pow_succ']
        have hpow8 : 7 * (n - 2) ^ (k - 2) ≤ 8 * u ^ (k - 2) := by omega
        have hu_pos : 0 < u ^ (k - 2) := Nat.pow_pos (by omega)
        have hpow_cmp := pow_mul_choose_le_pow_mul_choose_aux (k - 2) (n - s) (n - 2) (by omega)
        refine Nat.le_of_mul_le_mul_left ?_ hu_pos
        calc u ^ (k - 2) * (7 * (n - 2).choose (k - 2))
            = 7 * (u ^ (k - 2) * (n - 2).choose (k - 2)) := by ring
          _ ≤ 7 * ((n - 2) ^ (k - 2) * (n - s).choose (k - 2)) := Nat.mul_le_mul_left 7 hpow_cmp
          _ = (7 * (n - 2) ^ (k - 2)) * (n - s).choose (k - 2) := by ring
          _ ≤ (8 * u ^ (k - 2)) * (n - s).choose (k - 2) := Nat.mul_le_mul_right _ hpow8
          _ = u ^ (k - 2) * (8 * (n - s).choose (k - 2)) := by ring
    have hcoef : 8 * k ^ 2 * s ^ 2 * (k - 1) ≤ 7 * (s - 1) * (n - s - (k - 2)) := by
      have h1 : 8 * k ^ 2 * s ^ 2 * (k - 1) + 7 * (s - 1) * (s + (k - 2)) ≤
          7 * (s - 1) * (2 * k ^ 3 * s) := by
        obtain ⟨k2, rfl⟩ : ∃ k2, k = k2 + 2 := ⟨k - 2, by omega⟩
        obtain ⟨s3, rfl⟩ : ∃ s3, s = s3 + 3 := ⟨s - 3, by omega⟩
        rw [show k2 + 2 - 1 = k2 + 1 by omega, show k2 + 2 - 2 = k2 by omega,
          show s3 + 3 - 1 = s3 + 2 by omega]
        have hid : 7 * (s3 + 2) * (2 * (k2 + 2) ^ 3 * (s3 + 3)) =
            (8 * (k2 + 2) ^ 2 * (s3 + 3) ^ 2 * (k2 + 1) + 7 * (s3 + 2) * (s3 + 3 + k2)) +
              (6 * k2 ^ 3 * s3 ^ 2 + 22 * k2 ^ 3 * s3 + 12 * k2 ^ 3 +
                44 * k2 ^ 2 * s3 ^ 2 + 180 * k2 ^ 2 * s3 + 144 * k2 ^ 2 +
                104 * k2 * s3 ^ 2 + 449 * k2 * s3 + 418 * k2 +
                73 * s3 ^ 2 + 333 * s3 + 342) := by ring
        omega
      have h2 : 7 * (s - 1) * (2 * k ^ 3 * s) ≤ 7 * (s - 1) * n :=
        Nat.mul_le_mul_left _ (by omega)
      have h3 : 7 * (s - 1) * (n - s - (k - 2)) + 7 * (s - 1) * (s + (k - 2)) =
          7 * (s - 1) * n := by
        rw [← Nat.mul_add, show n - s - (k - 2) + (s + (k - 2)) = n by omega]
      omega
    have hmul_all : (7 * (k - 1)) * (k ^ 2 * s ^ 2 * (n - 2).choose (k - 2)) ≤
        (7 * (k - 1)) * ((s - 1) * (n - s).choose (k - 1)) := by
      calc (7 * (k - 1)) * (k ^ 2 * s ^ 2 * (n - 2).choose (k - 2))
          = (k - 1) * k ^ 2 * s ^ 2 * (7 * (n - 2).choose (k - 2)) := by ring
        _ ≤ (k - 1) * k ^ 2 * s ^ 2 * (8 * (n - s).choose (k - 2)) :=
            Nat.mul_le_mul_left _ hchoose8
        _ = (8 * k ^ 2 * s ^ 2 * (k - 1)) * (n - s).choose (k - 2) := by ring
        _ ≤ (7 * (s - 1) * (n - s - (k - 2))) * (n - s).choose (k - 2) :=
            Nat.mul_le_mul_right _ hcoef
        _ = 7 * (s - 1) * ((n - s - (k - 2)) * (n - s).choose (k - 2)) := by ring
        _ = 7 * (s - 1) * ((k - 1) * (n - s).choose (k - 1)) := by rw [habs_ns]
        _ = (7 * (k - 1)) * ((s - 1) * (n - s).choose (k - 1)) := by ring
    exact Nat.le_of_mul_le_mul_left hmul_all (by omega)

private lemma card_filter_mem_and_not_disjoint_le_aux {n k : ℕ} (x : Fin n)
    (U : Finset (Fin n)) (hxU : x ∉ U) {𝒢 : Finset (Finset (Fin n))}
    (hsz : (𝒢 : Set (Finset (Fin n))).Sized k)
    (hx : ∀ F ∈ 𝒢, x ∈ F) (hU : ∀ F ∈ 𝒢, ¬ Disjoint F U) :
    #𝒢 ≤ #U * (n - 2).choose (k - 2) := by
  have hsub : 𝒢 ⊆ U.biUnion (fun y ↦
      ((univ \ ({x, y} : Finset (Fin n))).powersetCard (k - 2)).image
        (fun Q ↦ insert x (insert y Q))) := fun F hF ↦ by
    obtain ⟨y, hyF, hyU⟩ := not_disjoint_iff.mp (hU F hF)
    have hxy : x ≠ y := fun h ↦ hxU (h ▸ hyU)
    have hpair : ({x, y} : Finset (Fin n)) ⊆ F :=
      insert_subset (hx F hF) (singleton_subset_iff.mpr hyF)
    refine mem_biUnion.mpr ⟨y, hyU, mem_image.mpr ⟨F \ {x, y}, mem_powersetCard.mpr
      ⟨fun z hz ↦ mem_sdiff.mpr ⟨mem_univ z, (mem_sdiff.mp hz).2⟩,
        by rw [card_sdiff_of_subset hpair, hsz hF, card_pair hxy]⟩, ?_⟩⟩
    ext z; simp only [mem_insert, mem_sdiff, mem_singleton]
    exact ⟨by rintro (rfl | rfl | ⟨hz, _⟩) <;> [exact hx F hF; exact hyF; exact hz], fun hz ↦ by
      by_cases hzx : z = x
      · exact Or.inl hzx
      · by_cases hzy : z = y
        · exact Or.inr (Or.inl hzy)
        · exact Or.inr (Or.inr ⟨hz, by simp [hzx, hzy]⟩)⟩
  calc #𝒢 ≤ #(U.biUnion (fun y ↦
        ((univ \ ({x, y} : Finset (Fin n))).powersetCard (k - 2)).image
          (fun Q ↦ insert x (insert y Q)))) := card_le_card hsub
    _ ≤ ∑ y ∈ U, #(((univ \ ({x, y} : Finset (Fin n))).powersetCard (k - 2)).image
          (fun Q ↦ insert x (insert y Q))) := card_biUnion_le
    _ ≤ ∑ _y ∈ U, (n - 2).choose (k - 2) := Finset.sum_le_sum fun y hyU ↦ by
        have hxy : x ≠ y := fun h ↦ hxU (h ▸ hyU)
        calc #(((univ \ ({x, y} : Finset (Fin n))).powersetCard (k - 2)).image
              (fun Q ↦ insert x (insert y Q)))
            ≤ #((univ \ ({x, y} : Finset (Fin n))).powersetCard (k - 2)) := card_image_le
          _ = (#(univ \ ({x, y} : Finset (Fin n)))).choose (k - 2) := card_powersetCard _ _
          _ = (n - 2).choose (k - 2) := by
              rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, card_pair hxy]
    _ = #U * (n - 2).choose (k - 2) := by simp

private theorem card_le_bde_stability_fin {k : ℕ} (hk : 2 ≤ k) :
    ∀ {s n : ℕ}, 1 ≤ s → 2 * k ^ 3 * s < n → ∀ {ℱ : Finset (Finset (Fin n))},
      (ℱ : Set (Finset (Fin n))).Sized k → setMatchingNum ℱ ≤ s → s < setVertexCoverNum ℱ →
      #ℱ ≤ n.choose k - (n - s).choose k - (n - s - k).choose (k - 1) + 1
  | 0, _, hs, _, _, _, _, _ => by omega
  | s' + 1, n, _, hn, ℱ, hsz, hm, hτ => by
    have h0ℱ : (∅ : Finset (Fin n)) ∉ ℱ := fun h ↦ by
      have := hsz h; rw [card_empty] at this; omega
    rcases Nat.eq_zero_or_pos s' with rfl | hs'
    · have h2k : 2 * k < n := by
        have hk3 : k ≤ k ^ 3 := Nat.le_self_pow (by decide) k; omega
      have hint : (ℱ : Set (Finset (Fin n))).Intersecting :=
        (setMatchingNum_le_one_iff_intersecting_of_sized (by omega) hsz).mp hm
      have hnotstar : ¬ Set.IsStarFamily (ℱ : Set (Finset (Fin n))) := by
        rw [isStarFamily_coe_iff_exists_singleton_isSetVertexCover]
        rintro ⟨x, hx⟩
        exact (lt_setVertexCoverNum_iff h0ℱ).mp hτ {x} (by simp) hx
      have hhm := card_le_hiltonMilner_of_sized_intersecting_not_isStarFamily_fin
        (by omega) h2k hsz hint hnotstar
      have hpascal : n.choose k - (n - 1).choose k = (n - 1).choose (k - 1) := by
        obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
        obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        rw [Nat.add_sub_cancel, Nat.add_sub_cancel, Nat.choose_succ_succ']; omega
      rwa [hpascal, show n - 1 - k = n - k - 1 by omega]
    · set s := s' + 1
      have hs2 : 2 ≤ s := by omega
      have hk3 : 8 ≤ k ^ 3 := Nat.pow_le_pow_left hk 3
      have hn16 : 16 * s < n := calc
        16 * s ≤ (2 * k ^ 3) * s := Nat.mul_le_mul_right s (by omega)
        _ < n := hn
      set D := k * s * (n - 2).choose (k - 2)
      by_cases hhigh : ∃ x : Fin n, D < #(ℱ.filter (fun F ↦ x ∈ F))
      · obtain ⟨x, hxD⟩ := hhigh
        let ℱ_in := ℱ.filter (fun F ↦ x ∈ F)
        let ℱ_out := ℱ.filter (fun F ↦ x ∉ F)
        have hpart : #ℱ = #ℱ_in + #ℱ_out := (card_filter_add_card_filter_not _).symm
        have hin_le : #ℱ_in ≤ (n - 1).choose (k - 1) := by
          have hsub_in : ℱ_in ⊆ ((univ.erase x).powersetCard (k - 1)).image (insert x) :=
            fun F hF ↦ by
              obtain ⟨hFℱ, hxF⟩ := mem_filter.mp hF
              exact mem_image.mpr ⟨F.erase x, mem_powersetCard.mpr
                ⟨fun y hy ↦ mem_erase.mpr ⟨(mem_erase.mp hy).1, mem_univ y⟩,
                  by rw [card_erase_of_mem hxF, hsz hFℱ]⟩, insert_erase hxF⟩
          calc #ℱ_in ≤ #(((univ.erase x).powersetCard (k - 1)).image (insert x)) :=
                card_le_card hsub_in
            _ ≤ #((univ.erase x).powersetCard (k - 1)) := card_image_le
            _ = (n - 1).choose (k - 1) := by
                rw [card_powersetCard, card_erase_of_mem (mem_univ x), card_univ, Fintype.card_fin]
        have hm_out : setMatchingNum ℱ_out ≤ s' := by
          by_contra hgt
          obtain ⟨M_full, hM_full, hcard_full⟩ :=
            exists_isSetMatching_card_eq_setMatchingNum ℱ_out
          obtain ⟨M', hM'sub, hM'card⟩ := exists_subset_card_eq (by omega : s ≤ #M_full)
          have hM' : IsSetMatching M' ℱ_out := hM_full.subset hM'sub
          let U := M'.biUnion id
          have hxU : x ∉ U := fun hxU ↦ by
            obtain ⟨F, hFM', hxF⟩ := mem_biUnion.mp hxU
            exact (mem_filter.mp (hM'.1 hFM')).2 hxF
          have hU_card : #U = k * s := by
            rw [card_biUnion (fun A hA B hB hne ↦ hM'.2 hA hB hne)]
            calc ∑ A ∈ M', #A = ∑ _A ∈ M', k :=
                  Finset.sum_congr rfl fun A hA ↦ hsz (mem_filter.mp (hM'.1 hA)).1
              _ = #M' * k := by simp
              _ = k * s := by rw [hM'card, Nat.mul_comm]
          have hinter : ∀ F ∈ ℱ_in, ¬ Disjoint F U := fun F hFin hdisj ↦ by
            obtain ⟨hFℱ, hxF⟩ := mem_filter.mp hFin
            have hFM' : F ∉ M' := fun hmem ↦ hxU (mem_biUnion.mpr ⟨F, hmem, hxF⟩)
            have hins : IsSetMatching (insert F M') ℱ := by
              rw [isSetMatching_def]
              refine ⟨insert_subset hFℱ (hM'.1.trans (filter_subset _ _)), ?_⟩
              rw [coe_insert]
              exact hM'.2.insert fun B hB _ ↦
                hdisj.mono_right fun z hz ↦ mem_biUnion.mpr ⟨B, hB, hz⟩
            have hle_num := (le_setMatchingNum_of_isSetMatching hins).trans hm
            rw [card_insert_of_notMem hFM', hM'card] at hle_num; omega
          have hle_D := card_filter_mem_and_not_disjoint_le_aux x U hxU
            (fun F hF ↦ hsz (mem_filter.mp hF).1)
            (fun F hF ↦ (mem_filter.mp hF).2) hinter
          rw [hU_card] at hle_D; exact not_lt_of_ge hle_D hxD
        let α' := {y : Fin n // y ≠ x}
        have hcard_α' : Fintype.card α' = n - 1 := by
          rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
        let e : α' ≃ Fin (n - 1) := Fintype.equivFinOfCardEq hcard_α'
        let 𝒢' : Finset (Finset α') := ℱ_out.image (fun F ↦ F.subtype (fun y : Fin n ↦ y ≠ x))
        let valEmb : α' ↪ Fin n := ⟨Subtype.val, Subtype.val_injective⟩
        have hsub_map : ∀ G : Finset (Fin n), x ∉ G →
            (G.subtype fun y : Fin n ↦ y ≠ x).map valEmb = G := fun G hGx ↦ by
          ext y
          simp only [mem_map, valEmb, Function.Embedding.coeFn_mk]
          constructor
          · rintro ⟨⟨z, hz⟩, hzG, rfl⟩; exact mem_subtype.mp hzG
          · intro hy; exact ⟨⟨y, fun h ↦ hGx (h ▸ hy)⟩, mem_subtype.mpr hy, rfl⟩
        have hmap_𝒢' : 𝒢'.image (Finset.map valEmb) = ℱ_out := by
          ext F; simp only [mem_image, 𝒢']
          exact ⟨fun ⟨_, ⟨G, hG, rfl⟩, hEq⟩ ↦ by rwa [← hEq, hsub_map G (mem_filter.mp hG).2],
            fun hF ↦ ⟨F.subtype (fun y : Fin n ↦ y ≠ x), ⟨F, hF, rfl⟩,
              hsub_map F (mem_filter.mp hF).2⟩⟩
        have hcard_𝒢' : #𝒢' = #ℱ_out := by
          rw [← hmap_𝒢', card_image_of_injective _ (Finset.map_injective valEmb)]
        have hsz_𝒢' : (𝒢' : Set (Finset α')).Sized k := fun A hA ↦ by
          obtain ⟨F, hF, rfl⟩ := mem_image.mp hA
          have hFx : x ∉ F := (mem_filter.mp hF).2
          have hflt : F.filter (fun y : Fin n ↦ y ≠ x) = F :=
            filter_true_of_mem fun y hy hyx ↦ hFx (hyx ▸ hy)
          rw [card_subtype, hflt]
          exact hsz (mem_filter.mp hF).1
        have hm_𝒢' : setMatchingNum 𝒢' ≤ s' := by
          rw [setMatchingNum_le_iff]; intro M hM
          let N := M.image (Finset.map valEmb)
          have hN : IsSetMatching N ℱ_out := by
            rw [isSetMatching_iff]
            refine ⟨fun B hB ↦ hmap_𝒢' ▸ image_subset_image hM.1 hB, fun A hA B hB hAB ↦ ?_⟩
            obtain ⟨A', hA'M, rfl⟩ := mem_image.mp hA
            obtain ⟨B', hB'M, rfl⟩ := mem_image.mp hB
            exact (disjoint_map valEmb).mpr (hM.2 hA'M hB'M fun h ↦ hAB (by rw [h]))
          calc #M = #N := (card_image_of_injective _ (Finset.map_injective valEmb)).symm
            _ ≤ setMatchingNum ℱ_out := le_setMatchingNum_of_isSetMatching hN
            _ ≤ s' := hm_out
        have h0_𝒢' : (∅ : Finset α') ∉ 𝒢' := fun h ↦ by
          have := hsz_𝒢' h; rw [card_empty] at this; omega
        have hτ_𝒢' : s' < setVertexCoverNum 𝒢' := by
          rw [lt_setVertexCoverNum_iff h0_𝒢']; intro T' hT's hT'cov
          let T : Finset (Fin n) := insert x (T'.map valEmb)
          have hTcard : #T ≤ s := by
            calc #T ≤ #(T'.map valEmb) + 1 := card_insert_le _ _
              _ = #T' + 1 := by rw [card_map]
              _ ≤ s := by omega
          have hTcov : IsSetVertexCover ℱ T := isSetVertexCover_iff.mpr fun F hF hdisj ↦ by
            by_cases hxF : x ∈ F
            · exact Finset.disjoint_left.mp hdisj hxF (mem_insert_self x _)
            · refine isSetVertexCover_iff.mp hT'cov
                (mem_image_of_mem _ (mem_filter.mpr ⟨hF, hxF⟩))
                (disjoint_left.mpr fun y hyF' hyT' ↦ ?_)
              exact Finset.disjoint_left.mp hdisj (mem_subtype.mp hyF')
                (mem_insert_of_mem (mem_map.mpr ⟨y, hyT', rfl⟩))
          exact (lt_setVertexCoverNum_iff h0ℱ).mp hτ T hTcard hTcov
        let ℋ : Finset (Finset (Fin (n - 1))) := 𝒢'.image (Finset.map e.toEmbedding)
        have hsz_ℋ : (ℋ : Set (Finset (Fin (n - 1)))).Sized k := fun B hB ↦ by
          obtain ⟨A, hA, rfl⟩ := mem_image.mp hB; rw [card_map]; exact hsz_𝒢' hA
        have hm_ℋ : setMatchingNum ℋ ≤ s' := by rwa [setMatchingNum_image_equiv]
        have hτ_ℋ : s' < setVertexCoverNum ℋ := by rwa [setVertexCoverNum_image_equiv]
        have hn' : 2 * k ^ 3 * s' < n - 1 := by
          have : 2 * k ^ 3 * s' + 1 < n := calc
            2 * k ^ 3 * s' + 1 ≤ 2 * k ^ 3 * s' + 2 * k ^ 3 := Nat.add_le_add_left (by omega) _
            _ = 2 * k ^ 3 * (s' + 1) := by ring
            _ < n := hn
          omega
        have hout_le : #ℱ_out ≤
            (n - 1).choose k - (n - s).choose k - (n - s - k).choose (k - 1) + 1 := by
          have hih := card_le_bde_stability_fin hk hs' hn' hsz_ℋ hm_ℋ hτ_ℋ
          rw [show n - 1 - s' = n - s by omega] at hih
          calc #ℱ_out = #𝒢' := hcard_𝒢'.symm
            _ = #ℋ := (card_image_of_injective _ (Finset.map_injective e.toEmbedding)).symm
            _ ≤ (n - 1).choose k - (n - s).choose k - (n - s - k).choose (k - 1) + 1 := hih
        have hpascal : (n - 1).choose (k - 1) + (n - 1).choose k = n.choose k := by
          obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
          obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
          rw [Nat.add_sub_cancel, Nat.add_sub_cancel, Nat.choose_succ_succ', Nat.add_comm]
        have hle_a : (n - s).choose k + (n - s - k).choose (k - 1) ≤ (n - 1).choose k := by
          have h1 : (n - 1).choose k - (n - s).choose k =
              ∑ i ∈ Finset.range s', (n - 1 - 1 - i).choose (k - 1) := by
            have := choose_sub_choose_eq_sum_range_aux (n - 1) k s' (by omega) (by omega)
            rwa [show n - 1 - s' = n - s by omega] at this
          have h2 : (n - s - k).choose (k - 1) ≤
              ∑ i ∈ Finset.range s', (n - 1 - 1 - i).choose (k - 1) := calc
            (n - s - k).choose (k - 1)
                ≤ (n - 1 - 1 - 0).choose (k - 1) := Nat.choose_le_choose (k - 1) (by omega)
            _ ≤ ∑ i ∈ Finset.range s', (n - 1 - 1 - i).choose (k - 1) :=
                Finset.single_le_sum (f := fun i ↦ (n - 1 - 1 - i).choose (k - 1))
                  (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr hs')
          have h3 : (n - s).choose k ≤ (n - 1).choose k := Nat.choose_le_choose k (by omega)
          omega
        omega
      · push Not at hhigh
        obtain ⟨M, hM, hMcard, hhit⟩ := exists_maximal_isSetMatching ℱ
        have hMle : #M ≤ s := hMcard ▸ hm
        let U := M.biUnion id
        have hU_card : #U ≤ k * s := by
          rw [card_biUnion (fun A hA B hB hne ↦ hM.2 hA hB hne)]
          calc ∑ A ∈ M, #A = ∑ _A ∈ M, k := Finset.sum_congr rfl fun A hA ↦ hsz (hM.1 hA)
            _ = #M * k := by simp
            _ ≤ s * k := Nat.mul_le_mul_right k hMle
            _ = k * s := Nat.mul_comm s k
        have hsub_U : ℱ ⊆ U.biUnion (fun x ↦ ℱ.filter (fun F ↦ x ∈ F)) := fun F hF ↦ by
          obtain ⟨B, hBM, hndisj⟩ := hhit F hF (fun h0 ↦ h0ℱ (h0 ▸ hF))
          obtain ⟨x, hxF, hxB⟩ := not_disjoint_iff.mp hndisj
          exact mem_biUnion.mpr ⟨x, mem_biUnion.mpr ⟨B, hBM, hxB⟩, mem_filter.mpr ⟨hF, hxF⟩⟩
        have hcard_le : #ℱ ≤ k ^ 2 * s ^ 2 * (n - 2).choose (k - 2) := by
          calc #ℱ ≤ #(U.biUnion (fun x ↦ ℱ.filter (fun F ↦ x ∈ F))) := card_le_card hsub_U
            _ ≤ ∑ x ∈ U, #(ℱ.filter (fun F ↦ x ∈ F)) := card_biUnion_le
            _ ≤ ∑ _x ∈ U, D := Finset.sum_le_sum fun x _ ↦ hhigh x
            _ = #U * D := by simp
            _ ≤ (k * s) * D := Nat.mul_le_mul_right D hU_card
            _ = k ^ 2 * s ^ 2 * (n - 2).choose (k - 2) := by ring
        exact hcard_le.trans (sq_mul_sq_mul_choose_sub_two_le_stability hk hs2 hn)

/-- **Bollobás–Daykin–Erdős Stability Theorem** (1976): for any finite type `α`, any `2 ≤ k` and
`1 ≤ s` with `2 * k ^ 3 * s < Fintype.card α`, and any `k`-uniform family `ℱ : Finset (Finset α)`
with `setMatchingNum ℱ ≤ s` and `s < setVertexCoverNum ℱ`,
`#ℱ ≤ (Fintype.card α).choose k - (Fintype.card α - s).choose k -
(Fintype.card α - s - k).choose (k - 1) + 1`. -/
theorem card_le_bollobas_daykin_erdos_stability {α : Type*} [Fintype α] {k s : ℕ}
    (hk : 2 ≤ k) (hs : 1 ≤ s) (hn : 2 * k ^ 3 * s < Fintype.card α)
    {ℱ : Finset (Finset α)} (hsz : (ℱ : Set (Finset α)).Sized k)
    (hm : setMatchingNum ℱ ≤ s) (hτ : s < setVertexCoverNum ℱ) :
    #ℱ ≤ (Fintype.card α).choose k - (Fintype.card α - s).choose k -
      (Fintype.card α - s - k).choose (k - 1) + 1 := by
  classical
  let e : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  let 𝒢 : Finset (Finset (Fin (Fintype.card α))) := ℱ.image (Finset.map e.toEmbedding)
  have hsz𝒢 : (𝒢 : Set (Finset (Fin (Fintype.card α)))).Sized k := fun B hB ↦ by
    obtain ⟨A, hA, rfl⟩ := mem_image.mp hB; rw [card_map]; exact hsz hA
  have hm𝒢 : setMatchingNum 𝒢 ≤ s := by rwa [setMatchingNum_image_equiv]
  have hτ𝒢 : s < setVertexCoverNum 𝒢 := by rwa [setVertexCoverNum_image_equiv]
  calc #ℱ = #𝒢 := (card_image_of_injective _ (Finset.map_injective e.toEmbedding)).symm
    _ ≤ (Fintype.card α).choose k - (Fintype.card α - s).choose k -
          (Fintype.card α - s - k).choose (k - 1) + 1 :=
        card_le_bde_stability_fin hk hs hn hsz𝒢 hm𝒢 hτ𝒢

end BollobasDaykinErdosStability

/-! ### 3. Canonical open conjectures and non-vacuity witnesses -/

section OpenConjecturesAndWitnesses

/-- **Frankl–Kupavskii Matching Stability Conjecture** (P. Frankl and A. Kupavskii, *J. Combin.
Theory Ser. B* 138 (2019), 286–313, Conjecture 1): for all `n, k, s` with `2 ≤ k`, every
`k`-uniform family `ℱ` on `Fin n` with `setMatchingNum ℱ = s` and `s < setVertexCoverNum ℱ` has
cardinality at most the maximum of `#(finMatchingHiltonMilner n k s)` and
`#(finMatchingGeneralized n k s i)` for `2 ≤ i ≤ k`. -/
def FranklKupavskiiStabilityConjecture : Prop :=
  ∀ ⦃n k s : ℕ⦄, 2 ≤ k →
    ∀ ⦃ℱ : Finset (Finset (Fin n))⦄,
      (ℱ : Set (Finset (Fin n))).Sized k →
      setMatchingNum ℱ = s →
      s < setVertexCoverNum ℱ →
      #ℱ ≤ max (#(finMatchingHiltonMilner n k s))
        ((Finset.Icc 2 k).sup fun i ↦ #(finMatchingGeneralized n k s i))

/-- Definitional unfolding of `Finset.FranklKupavskiiStabilityConjecture`. -/
theorem franklKupavskiiStabilityConjecture_def :
    FranklKupavskiiStabilityConjecture =
      (∀ ⦃n k s : ℕ⦄, 2 ≤ k →
        ∀ ⦃ℱ : Finset (Finset (Fin n))⦄,
          (ℱ : Set (Finset (Fin n))).Sized k →
          setMatchingNum ℱ = s →
          s < setVertexCoverNum ℱ →
          #ℱ ≤ max (#(finMatchingHiltonMilner n k s))
            ((Finset.Icc 2 k).sup fun i ↦ #(finMatchingGeneralized n k s i))) := by
  unfold FranklKupavskiiStabilityConjecture; rfl

/-- Characterization of `Finset.FranklKupavskiiStabilityConjecture`. -/
@[simp]
theorem franklKupavskiiStabilityConjecture_iff :
    FranklKupavskiiStabilityConjecture ↔
      ∀ ⦃n k s : ℕ⦄, 2 ≤ k →
        ∀ ⦃ℱ : Finset (Finset (Fin n))⦄,
          (ℱ : Set (Finset (Fin n))).Sized k →
          setMatchingNum ℱ = s →
          s < setVertexCoverNum ℱ →
          #ℱ ≤ max (#(finMatchingHiltonMilner n k s))
            ((Finset.Icc 2 k).sup fun i ↦ #(finMatchingGeneralized n k s i)) := by
  rw [franklKupavskiiStabilityConjecture_def]

/-- Unconditional verification of the Frankl–Kupavskii stability bound when `n < k * (s + 1)`:
in this range `finMatchingGeneralized n k s k` contains every `k`-subset of `Fin n`. -/
theorem card_le_franklKupavskiiStability_of_lt_mul_succ {n k s : ℕ}
    (hk : 2 ≤ k) (hn : n < k * (s + 1))
    {ℱ : Finset (Finset (Fin n))} (hsz : (ℱ : Set (Finset (Fin n))).Sized k) :
    #ℱ ≤ max (#(finMatchingHiltonMilner n k s))
      ((Finset.Icc 2 k).sup fun i ↦ #(finMatchingGeneralized n k s i)) := by
  have hsub : ℱ ⊆ finMatchingGeneralized n k s k := fun A hA ↦ by
    rw [finMatchingGeneralized_self, mem_finMatchingClique]
    exact ⟨hsz hA, fun x _ ↦ by have := x.isLt; omega⟩
  have hk_mem : k ∈ Finset.Icc 2 k := Finset.mem_Icc.mpr ⟨hk, le_rfl⟩
  exact (card_le_card hsub).trans
    ((Finset.le_sup (f := fun i ↦ #(finMatchingGeneralized n k s i)) hk_mem).trans
      (le_max_right _ _))

/-- Unconditional verification of the Frankl–Kupavskii stability bound in the
Bollobás–Daykin–Erdős regime `2 * k ^ 3 * s < n`. -/
theorem card_le_franklKupavskiiStability_of_two_mul_cube_lt {n k s : ℕ}
    (hk : 2 ≤ k) (hs : 1 ≤ s) (hn : 2 * k ^ 3 * s < n)
    {ℱ : Finset (Finset (Fin n))} (hsz : (ℱ : Set (Finset (Fin n))).Sized k)
    (hm : setMatchingNum ℱ ≤ s) (hτ : s < setVertexCoverNum ℱ) :
    #ℱ ≤ max (#(finMatchingHiltonMilner n k s))
      ((Finset.Icc 2 k).sup fun i ↦ #(finMatchingGeneralized n k s i)) := by
  have hsk : s + k ≤ n := by
    have hk3 : k ≤ k ^ 3 := Nat.le_self_pow (by decide) k
    have h1 : k ≤ k * s := Nat.le_mul_of_pos_right k hs
    have h2 : s ≤ k ^ 3 * s := Nat.le_mul_of_pos_left s (by omega)
    have h3 : k * s ≤ k ^ 3 * s := Nat.mul_le_mul_right s hk3
    have h4 : 2 * k ^ 3 * s = k ^ 3 * s + k ^ 3 * s := by ring
    omega
  have hcard := card_finMatchingHiltonMilner (n := n) (k := k) (s := s) hs (by omega) hsk
  have hbd := card_le_bollobas_daykin_erdos_stability hk hs (by simpa using hn) hsz hm hτ
  simp only [Fintype.card_fin] at hbd
  exact (hbd.trans_eq hcard.symm).trans (le_max_left _ _)

/-- **Frankl Non-Trivial Matching Conjecture** (P. Frankl, *European J. Combin.* 84 (2020),
103044): for every `ℓ ≥ 1`, there exists `k₀ > 0` such that for all `s ≥ 5`, `k > k₀`, and
`n = k * (s + 1) + ℓ`, every `k`-uniform family `ℱ` on `Fin n` with no isolated vertex and
`setMatchingNum ℱ ≤ s` has cardinality at most
`(k * s + k - 2).choose k + (k * s + k - 2).choose (k - 1) - (k * s - 1).choose (k - 1) + ℓ + 1`. -/
def FranklNonTrivialMatchingConjecture : Prop :=
  ∀ ℓ : ℕ, 1 ≤ ℓ → ∃ k₀ : ℕ, 0 < k₀ ∧
    ∀ ⦃n s k : ℕ⦄, 5 ≤ s → k₀ < k → n = k * (s + 1) + ℓ →
      ∀ ⦃ℱ : Finset (Finset (Fin n))⦄,
        (ℱ : Set (Finset (Fin n))).Sized k →
        HasNoIsolatedVertex ℱ →
        setMatchingNum ℱ ≤ s →
        #ℱ ≤ (k * s + k - 2).choose k + (k * s + k - 2).choose (k - 1) -
          (k * s - 1).choose (k - 1) + ℓ + 1

/-- Definitional unfolding of `Finset.FranklNonTrivialMatchingConjecture`. -/
theorem franklNonTrivialMatchingConjecture_def :
    FranklNonTrivialMatchingConjecture =
      (∀ ℓ : ℕ, 1 ≤ ℓ → ∃ k₀ : ℕ, 0 < k₀ ∧
        ∀ ⦃n s k : ℕ⦄, 5 ≤ s → k₀ < k → n = k * (s + 1) + ℓ →
          ∀ ⦃ℱ : Finset (Finset (Fin n))⦄,
            (ℱ : Set (Finset (Fin n))).Sized k →
            HasNoIsolatedVertex ℱ →
            setMatchingNum ℱ ≤ s →
            #ℱ ≤ (k * s + k - 2).choose k + (k * s + k - 2).choose (k - 1) -
              (k * s - 1).choose (k - 1) + ℓ + 1) := by
  unfold FranklNonTrivialMatchingConjecture; rfl

/-- Characterization of `Finset.FranklNonTrivialMatchingConjecture`. -/
@[simp]
theorem franklNonTrivialMatchingConjecture_iff :
    FranklNonTrivialMatchingConjecture ↔
      ∀ ℓ : ℕ, 1 ≤ ℓ → ∃ k₀ : ℕ, 0 < k₀ ∧
        ∀ ⦃n s k : ℕ⦄, 5 ≤ s → k₀ < k → n = k * (s + 1) + ℓ →
          ∀ ⦃ℱ : Finset (Finset (Fin n))⦄,
            (ℱ : Set (Finset (Fin n))).Sized k →
            HasNoIsolatedVertex ℱ →
            setMatchingNum ℱ ≤ s →
            #ℱ ≤ (k * s + k - 2).choose k + (k * s + k - 2).choose (k - 1) -
              (k * s - 1).choose (k - 1) + ℓ + 1 := by
  rw [franklNonTrivialMatchingConjecture_def]

/-- Concrete non-vacuity and sharpness witnesses on nontrivial ground sets:
1. On `Fin 5` with `k = 2, s = 1`, `finMatchingHiltonMilner 5 2 1` is `2`-uniform with cardinality
   `3`, matching number `1`, and transversal number `2`, while leaving vertex `3` isolated.
2. On `Fin 4` with `k = 2`, `univ.powersetCard 2` has no isolated vertex, `2`-clique number `4`,
   and matching number `2`.
3. On `Fin 6` with `k = 2, s = 2`, `finMatchingHiltonMilner 6 2 2` attains `#ℬ = 8`, matching
   number `2`, and transversal number `3`. -/
theorem exists_nontrivial_matchingStability_witnesses :
    ((finMatchingHiltonMilner 5 2 1 : Set (Finset (Fin 5))).Sized 2 ∧
      #(finMatchingHiltonMilner 5 2 1) = 3 ∧
      setMatchingNum (finMatchingHiltonMilner 5 2 1) = 1 ∧
      setVertexCoverNum (finMatchingHiltonMilner 5 2 1) = 2 ∧
      ¬ HasNoIsolatedVertex (finMatchingHiltonMilner 5 2 1)) ∧
    (HasNoIsolatedVertex ((univ : Finset (Fin 4)).powersetCard 2) ∧
      setCliqueNum 2 ((univ : Finset (Fin 4)).powersetCard 2) = 4 ∧
      setMatchingNum ((univ : Finset (Fin 4)).powersetCard 2) = 2) ∧
    (#(finMatchingHiltonMilner 6 2 2) = 8 ∧
      setMatchingNum (finMatchingHiltonMilner 6 2 2) = 2 ∧
      setVertexCoverNum (finMatchingHiltonMilner 6 2 2) = 3) := by
  refine ⟨⟨sized_finMatchingHiltonMilner 5 2 1, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · rw [card_finMatchingHiltonMilner (by decide) (by decide) (by decide)]; decide
  · exact setMatchingNum_finMatchingHiltonMilner (by decide) (by decide) (by decide) (by decide)
  · exact setVertexCoverNum_finMatchingHiltonMilner (by decide) (by decide) (by decide)
  · intro h
    obtain ⟨F, hF, h3F⟩ := hasNoIsolatedVertex_iff.mp h (3 : Fin 5)
    have hmem := mem_finMatchingHiltonMilner.mp hF
    rcases hmem.2 with ⟨x, _, hx⟩ | rfl | ⟨⟨x, hxF, hxv⟩, y, hyF, hyv⟩
    · omega
    · have := (mem_filter.mp h3F).2; change 1 ≤ 3 ∧ 3 < 1 + 2 at this; omega
    · have hne1 : x ≠ (3 : Fin 5) := fun h ↦ by
        have := congrArg Fin.val h; change x.val = 3 at this; omega
      have hne2 : y ≠ (3 : Fin 5) := fun h ↦ by
        have := congrArg Fin.val h; change y.val = 3 at this; omega
      have hne3 : x ≠ y := fun h ↦ by have := congrArg Fin.val h; omega
      have hsub : ({x, y, (3 : Fin 5)} : Finset (Fin 5)) ⊆ F :=
        insert_subset hxF (insert_subset hyF (singleton_subset_iff.mpr h3F))
      have hc : #({x, y, (3 : Fin 5)} : Finset (Fin 5)) = 3 := by
        rw [card_insert_of_notMem (by simp [hne3, hne1]),
          card_insert_of_notMem (by simp [hne2]), card_singleton]
      have := hc ▸ card_le_card hsub; omega
  · exact hasNoIsolatedVertex_iff.mpr fun x ↦ by
      obtain ⟨y, hy⟩ : ∃ y : Fin 4, y ≠ x :=
        if hx : x = 0 then ⟨1, by rw [hx]; decide⟩ else ⟨0, Ne.symm hx⟩
      exact ⟨{x, y}, mem_powersetCard.mpr ⟨subset_univ _, card_pair hy.symm⟩, mem_insert_self _ _⟩
  · refine le_antisymm (setCliqueNum_le_card_univ 2 _) ?_
    exact card_le_setCliqueNum_of_isSetClique (U := (univ : Finset (Fin 4)))
      (isSetClique_iff.mpr fun A _ hA ↦ mem_powersetCard.mpr ⟨subset_univ A, hA⟩)
  · refine le_antisymm ?_ ?_
    · rw [setMatchingNum_le_iff]; intro M hM
      have hle : #M * 2 ≤ 4 := calc
        #M * 2 = ∑ A ∈ M, #A := by
          rw [Finset.sum_congr rfl fun A hA ↦ (mem_powersetCard.mp (hM.1 hA)).2]; simp
        _ = #(M.biUnion id) := (card_biUnion fun A hA B hB hne ↦ hM.2 hA hB hne).symm
        _ ≤ 4 := card_le_univ _
      omega
    · let M : Finset (Finset (Fin 4)) := {{0, 1}, {2, 3}}
      have hM : IsSetMatching M ((univ : Finset (Fin 4)).powersetCard 2) := by
        rw [isSetMatching_iff]; refine ⟨by decide, fun A hA B hB hAB ↦ ?_⟩
        rcases mem_insert.mp hA with rfl | hA'
        · rcases mem_insert.mp hB with rfl | hB'
          · exact (hAB rfl).elim
          · rw [mem_singleton.mp hB']; decide
        · have hAeq := mem_singleton.mp hA'
          subst hAeq
          rcases mem_insert.mp hB with rfl | hB'
          · decide
          · exact (hAB (mem_singleton.mp hB').symm).elim
      calc 2 = #M := by decide
        _ ≤ setMatchingNum ((univ : Finset (Fin 4)).powersetCard 2) :=
          le_setMatchingNum_of_isSetMatching hM
  · rw [card_finMatchingHiltonMilner (by decide) (by decide) (by decide)]; decide
  · exact setMatchingNum_finMatchingHiltonMilner (by decide) (by decide) (by decide) (by decide)
  · exact setVertexCoverNum_finMatchingHiltonMilner (by decide) (by decide) (by decide)

end OpenConjecturesAndWitnesses

end Finset
