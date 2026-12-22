module

public import PaperLib.Combinatorics.SetFamily.CrossIntersectingSum
public import PaperLib.Combinatorics.SetFamily.SpreadApproximation

import PaperLib.Combinatorics.SetFamily.HiltonMilner
import PaperLib.Combinatorics.SetFamily.Katona
import PaperLib.Combinatorics.SetFamily.UpwardShift
import Mathlib.Tactic

/-!
# Diversity and the Frankl–Kupavskii–Zakharov Stability Theorem

This module develops the diversity API for finite set families and establishes the
Frankl–Kupavskii–Zakharov diversity theorem for $k$-uniform intersecting families with real
threshold parameter $u \in [3, k]$, building on the Kupavskii–Zakharov cross-intersecting sum
bounds in `PaperLib.Combinatorics.SetFamily.CrossIntersectingSum`.

## Main declarations

- **Diversity API**:
  `Finset.diversity`, `Finset.diversity_def`, `Finset.diversity_empty`,
  `Finset.maxDegreeAt_one_le_card`, `Finset.diversity_add_maxDegreeAt_one`,
  `Finset.diversity_le_card_filter_notMem`, `Finset.exists_card_filter_notMem_eq_diversity`,
  `Finset.diversity_eq_zero_of_isStarFamily`, `Finset.isStarFamily_of_diversity_eq_zero`,
  `Finset.diversity_eq_zero_iff`, and `Fin 4` `[Nontrivial]` witnesses
  `Finset.exists_diversity_eq_and_diversity_ne_fin_four`.
- **Frankl–Kupavskii–Zakharov diversity theorem**:
  `Finset.card_le_of_diversity_ge`, `Finset.card_le_of_diversity_ge_nat`, and `[Nontrivial]`
  witnesses `Finset.exists_diversity_extremal_fin_seven`,
  `Finset.exists_diversity_counterexample_fin_six`.

## References

* Andrey Kupavskii, *Intersecting families with covering number $3$*, arXiv:2405.02621 (2024)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped FinsetFamily

namespace Finset

/-! ### 1. Diversity API -/

section Diversity

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The *diversity* `γ(ℱ) = |ℱ| - Δ₁(ℱ)` of a finite set family `ℱ`, measuring its distance to
the closest star family. -/
def diversity (ℱ : Finset (Finset α)) : ℕ := #ℱ - ℱ.maxDegreeAt 1

/-- Definitional unfolding of `Finset.diversity`. -/
theorem diversity_def (ℱ : Finset (Finset α)) : ℱ.diversity = #ℱ - ℱ.maxDegreeAt 1 := rfl

/-- The diversity of the empty family is zero. -/
@[simp] theorem diversity_empty : (∅ : Finset (Finset α)).diversity = 0 := by
  simp [diversity_def]

/-- The maximum `1`-degree of `ℱ` never exceeds `#ℱ`. -/
theorem maxDegreeAt_one_le_card (ℱ : Finset (Finset α)) : ℱ.maxDegreeAt 1 ≤ #ℱ :=
  maxDegreeAt_le_iff.mpr fun X _ ↦ card_starAt_le_card ℱ X

/-- Partition identity `ℱ.diversity + ℱ.maxDegreeAt 1 = #ℱ`. -/
theorem diversity_add_maxDegreeAt_one (ℱ : Finset (Finset α)) :
    ℱ.diversity + ℱ.maxDegreeAt 1 = #ℱ :=
  Nat.sub_add_cancel (maxDegreeAt_one_le_card ℱ)

/-- For every ground element `x : α`, `ℱ.diversity ≤ #{A ∈ ℱ | x ∉ A}`. -/
theorem diversity_le_card_filter_notMem (ℱ : Finset (Finset α)) (x : α) :
    ℱ.diversity ≤ #{A ∈ ℱ | x ∉ A} := by
  have hstar : #{A ∈ ℱ | x ∈ A} ≤ ℱ.maxDegreeAt 1 := by
    simpa [starAt_def, singleton_subset_iff] using
      card_starAt_le_maxDegreeAt ℱ (X := {x}) (card_singleton x)
  have hpart := card_filter_add_card_filter_not (s := ℱ) (p := fun A : Finset α ↦ x ∈ A)
  have hdiv := diversity_add_maxDegreeAt_one ℱ
  omega

/-- When `α` is nonempty, there exists `x : α` attaining `#{A ∈ ℱ | x ∉ A} = ℱ.diversity`. -/
theorem exists_card_filter_notMem_eq_diversity [Nonempty α] (ℱ : Finset (Finset α)) :
    ∃ x : α, #{A ∈ ℱ | x ∉ A} = ℱ.diversity := by
  obtain ⟨X, hXcard, hXeq⟩ :=
    exists_card_starAt_eq_maxDegreeAt ℱ (Nat.succ_le_of_lt Fintype.card_pos)
  obtain ⟨x, rfl⟩ := card_eq_one.mp hXcard
  have hpart := card_filter_add_card_filter_not (s := ℱ) (p := fun A : Finset α ↦ x ∈ A)
  have hstar : #{A ∈ ℱ | x ∈ A} = ℱ.maxDegreeAt 1 := by
    simpa [starAt_def, singleton_subset_iff] using hXeq
  have hdiv := diversity_add_maxDegreeAt_one ℱ
  exact ⟨x, by omega⟩

/-- Every star family has diversity zero. -/
theorem diversity_eq_zero_of_isStarFamily {ℱ : Finset (Finset α)}
    (hstar : (ℱ : Set (Finset α)).IsStarFamily) : ℱ.diversity = 0 := by
  rcases ℱ.eq_empty_or_nonempty with rfl | hne
  · exact diversity_empty
  · obtain ⟨x, hx⟩ := Set.isStarFamily_iff.mp hstar
    have hle : #ℱ ≤ ℱ.maxDegreeAt 1 := by
      calc #ℱ = #(ℱ.starAt {x}) := by
            congr 1; ext A
            simp only [mem_starAt, singleton_subset_iff]
            exact ⟨fun hA ↦ ⟨hA, hx hA⟩, fun h ↦ h.1⟩
        _ ≤ ℱ.maxDegreeAt 1 := card_starAt_le_maxDegreeAt ℱ (card_singleton x)
    rw [diversity_def]; omega

/-- A family on a nonempty ground type with diversity zero is a star family. -/
theorem isStarFamily_of_diversity_eq_zero [Nonempty α] {ℱ : Finset (Finset α)}
    (hdiv : ℱ.diversity = 0) : (ℱ : Set (Finset α)).IsStarFamily := by
  obtain ⟨x, hx⟩ := exists_card_filter_notMem_eq_diversity ℱ
  rw [hdiv] at hx
  refine Set.isStarFamily_iff.mpr ⟨x, fun {A} hA ↦ ?_⟩
  by_contra hnot
  have hpos : 0 < #{A ∈ ℱ | x ∉ A} := card_pos.mpr ⟨A, mem_filter.mpr ⟨hA, hnot⟩⟩
  omega

/-- On a nonempty ground type, a family has diversity zero iff it is a star family. -/
theorem diversity_eq_zero_iff [Nonempty α] (ℱ : Finset (Finset α)) :
    ℱ.diversity = 0 ↔ (ℱ : Set (Finset α)).IsStarFamily :=
  ⟨isStarFamily_of_diversity_eq_zero, diversity_eq_zero_of_isStarFamily⟩

/-- `[Nontrivial]` witness on `Fin 4`: a star family of diversity `0` alongside a non-star
intersecting family of diversity `1` (the `3`-triangle on `{0, 1, 2}`). -/
theorem exists_diversity_eq_and_diversity_ne_fin_four :
    ∃ ℱ₁ ℱ₂ : Finset (Finset (Fin 4)),
      ℱ₁.Nonempty ∧ ℱ₂.Nonempty ∧ ℱ₁.diversity = 0 ∧ ℱ₂.diversity = 1 ∧
      (ℱ₂ : Set (Finset (Fin 4))).Intersecting := by
  refine ⟨{{0, 1}, {0, 2}}, {{0, 1}, {0, 2}, {1, 2}}, by simp, by simp, ?_, ?_, ?_⟩
  · exact diversity_eq_zero_of_isStarFamily ⟨0, by simp⟩
  · have hdeg : ({{0, 1}, {0, 2}, {1, 2}} : Finset (Finset (Fin 4))).maxDegreeAt 1 = 2 := by
      refine le_antisymm ?_ ?_
      · rw [maxDegreeAt_le_iff]; intro X hX
        obtain ⟨x, rfl⟩ := card_eq_one.mp hX; fin_cases x <;> decide
      · have h0 : #(({{0, 1}, {0, 2}, {1, 2}} : Finset (Finset (Fin 4))).starAt {0}) = 2 := by
          decide
        exact h0 ▸ card_starAt_le_maxDegreeAt _ (card_singleton (0 : Fin 4))
    rw [diversity_def, hdeg]; decide
  · intro A hA B hB
    simp only [mem_coe, mem_insert, mem_singleton] at hA hB
    rcases hA with rfl | rfl | rfl <;> rcases hB with rfl | rfl | rfl <;> decide

end Diversity

section DiversityHelpers

private lemma choose_le_choose_of_add_le {m a b : ℕ} (hab : a ≤ b) (hsum : a + b ≤ m) :
    m.choose a ≤ m.choose b := by
  have hhalf : ∀ x y : ℕ, x ≤ y → y ≤ m / 2 → m.choose x ≤ m.choose y := fun x y hxy hym ↦ by
    induction hxy using Nat.decreasingInduction with
    | self => exact le_rfl
    | of_succ j hj ih => exact (Nat.choose_le_succ_of_lt_half_left (hj.trans_le hym)).trans ih
  by_cases hb : b ≤ m / 2
  · exact hhalf a b hab hb
  · have hle := hhalf a (m - b) (by omega) (by omega)
    rwa [Nat.choose_symm (by omega : b ≤ m)] at hle

private def liftSub {α : Type*} [DecidableEq α] (Y A : Finset α) : Finset {x // x ∈ Y} :=
  A.subtype (· ∈ Y)

private lemma sized_liftSub_powersetCard {α : Type*} [DecidableEq α] {Y : Finset α} {r : ℕ}
    {𝒜 : Finset (Finset α)} (h𝒜 : 𝒜 ⊆ Y.powersetCard r) :
    ((𝒜.image (liftSub Y) : Finset (Finset {x // x ∈ Y})) : Set (Finset {x // x ∈ Y})).Sized
      r := by
  intro A' hA'
  rcases mem_image.mp hA' with ⟨A, hA, rfl⟩
  obtain ⟨hAY, hcard⟩ := mem_powersetCard.mp (h𝒜 hA)
  rw [liftSub, Finset.card_subtype, filter_eq_self.mpr fun _ hx ↦ hAY hx, hcard]

private lemma card_image_liftSub {α : Type*} [DecidableEq α] {Y : Finset α} {r : ℕ}
    {𝒜 : Finset (Finset α)} (h𝒜 : 𝒜 ⊆ Y.powersetCard r) :
    #(𝒜.image (liftSub Y)) = #𝒜 := by
  refine card_image_of_injOn fun A hA B hB hEq ↦ ?_
  have hAY : A ⊆ Y := (mem_powersetCard.mp (h𝒜 hA)).1
  have hBY : B ⊆ Y := (mem_powersetCard.mp (h𝒜 hB)).1
  ext x; constructor <;> intro hx
  · have hmem : (⟨x, hAY hx⟩ : {y // y ∈ Y}) ∈ liftSub Y A := by
      simpa [liftSub, mem_subtype] using hx
    rw [hEq, liftSub, mem_subtype] at hmem; exact hmem
  · have hmem : (⟨x, hBY hx⟩ : {y // y ∈ Y}) ∈ liftSub Y B := by
      simpa [liftSub, mem_subtype] using hx
    rw [← hEq, liftSub, mem_subtype] at hmem; exact hmem

private lemma crossIntersecting_image_liftSub {α : Type*} [DecidableEq α] {Y : Finset α}
    {r s : ℕ} {𝒜 ℬ : Finset (Finset α)} (h𝒜 : 𝒜 ⊆ Y.powersetCard r)
    (hℬ : ℬ ⊆ Y.powersetCard s)
    (hcross : Set.CrossIntersecting (𝒜 : Set (Finset α)) ℬ) :
    Set.CrossIntersecting ((𝒜.image (liftSub Y) : Finset (Finset {x // x ∈ Y})) :
      Set (Finset {x // x ∈ Y})) (ℬ.image (liftSub Y)) := by
  intro A' hA' B' hB' hdisj
  rcases mem_image.mp hA' with ⟨A, hA, rfl⟩
  rcases mem_image.mp hB' with ⟨B, hB, rfl⟩
  have hAY : A ⊆ Y := (mem_powersetCard.mp (h𝒜 hA)).1
  have hBY : B ⊆ Y := (mem_powersetCard.mp (hℬ hB)).1
  refine hcross hA hB (Finset.disjoint_left.mpr fun x hxA hxB ↦ ?_)
  exact Finset.disjoint_left.mp hdisj
    (by simpa [liftSub, mem_subtype] using hxA : (⟨x, hAY hxA⟩ : {y // y ∈ Y}) ∈ liftSub Y A)
    (by simpa [liftSub, mem_subtype] using hxB : (⟨x, hBY hxB⟩ : {y // y ∈ Y}) ∈ liftSub Y B)

end DiversityHelpers

/-! ### 2. Frankl–Kupavskii–Zakharov diversity theorem -/

section DiversityTheorem

private lemma fin_peel_zero {n : ℕ} (ℱ : Finset (Finset (Fin (n + 1)))) :
    let ℱ₀ : Finset (Finset (Fin n)) :=
      (ℱ.filter (0 ∉ ·)).image (fun A ↦ A.preimage Fin.succ (Fin.succ_injective n).injOn);
    let ℱ₁ : Finset (Finset (Fin n)) :=
      (ℱ.filter (0 ∈ ·)).image
        (fun A ↦ (A.erase 0).preimage Fin.succ (Fin.succ_injective n).injOn);
    #ℱ₀ = #{A ∈ ℱ | 0 ∉ A} ∧ #ℱ₁ = #{A ∈ ℱ | 0 ∈ A} ∧ #ℱ₀ + #ℱ₁ = #ℱ ∧
      (∀ {k : ℕ}, (ℱ : Set (Finset (Fin (n + 1)))).Sized k →
        (ℱ₀ : Set (Finset (Fin n))).Sized k ∧
          (1 ≤ k → (ℱ₁ : Set (Finset (Fin n))).Sized (k - 1))) ∧
      ((ℱ : Set (Finset (Fin (n + 1)))).Intersecting →
        Set.CrossIntersecting (ℱ₀ : Set (Finset (Fin n))) ℱ₁) ∧
      (IsLeftCompressed ℱ → (ℱ : Set (Finset (Fin (n + 1)))).Intersecting →
        (ℱ₀ : Set (Finset (Fin n))).IsTIntersecting 2) := by
  intro ℱ₀ ℱ₁
  have hcard0 : #ℱ₀ = #(ℱ.filter (0 ∉ ·)) := card_image_of_injOn fun A hA B hB hEq ↦ by
    ext x; rcases Fin.eq_zero_or_eq_succ x with rfl | ⟨y, rfl⟩
    · simp [(mem_filter.mp hA).2, (mem_filter.mp hB).2]
    · have := congrArg (y ∈ ·) hEq; simpa using this
  have hcard1 : #ℱ₁ = #(ℱ.filter (0 ∈ ·)) := card_image_of_injOn fun A hA B hB hEq ↦ by
    ext x; rcases Fin.eq_zero_or_eq_succ x with rfl | ⟨y, rfl⟩
    · simp [(mem_filter.mp hA).2, (mem_filter.mp hB).2]
    · have := congrArg (y ∈ ·) hEq; simpa [Fin.succ_ne_zero] using this
  have hpart := card_filter_add_card_filter_not (s := ℱ) (p := fun A : Finset (Fin (n + 1)) ↦ 0 ∈ A)
  refine ⟨hcard0, hcard1, by omega, ?_, ?_, ?_⟩
  · intro k hsz
    refine ⟨fun A' hA' ↦ ?_, fun hk A' hA' ↦ ?_⟩
    · rcases mem_image.mp hA' with ⟨A, hA, rfl⟩
      obtain ⟨hAℱ, hA0⟩ := mem_filter.mp hA
      have hsub : (A : Set (Fin (n + 1))) ⊆ Set.range Fin.succ := fun x hx ↦ by
        rcases Fin.eq_zero_or_eq_succ x with rfl | ⟨y, rfl⟩
        · exact absurd hx hA0
        · exact ⟨y, rfl⟩
      rw [card_preimage, filter_eq_self.mpr fun x hx ↦ hsub hx]; exact hsz hAℱ
    · rcases mem_image.mp hA' with ⟨A, hA, rfl⟩
      obtain ⟨hAℱ, hA0⟩ := mem_filter.mp hA
      have hsub : (A.erase 0 : Set (Fin (n + 1))) ⊆ Set.range Fin.succ := fun x hx ↦ by
        rcases Fin.eq_zero_or_eq_succ x with rfl | ⟨y, rfl⟩
        · exact absurd hx (notMem_erase 0 A)
        · exact ⟨y, rfl⟩
      rw [card_preimage, filter_eq_self.mpr fun x hx ↦ hsub hx, card_erase_of_mem hA0, hsz hAℱ]
  · intro hinter A' hA' B' hB' hdisj
    rcases mem_image.mp hA' with ⟨A, hA, rfl⟩
    rcases mem_image.mp hB' with ⟨B, hB, rfl⟩
    obtain ⟨hAℱ, hA0⟩ := mem_filter.mp hA
    obtain ⟨hBℱ, _⟩ := mem_filter.mp hB
    refine hinter hAℱ hBℱ (Finset.disjoint_left.mpr fun x hxA hxB ↦ ?_)
    rcases Fin.eq_zero_or_eq_succ x with rfl | ⟨y, rfl⟩
    · exact hA0 hxA
    · exact Finset.disjoint_left.mp hdisj (by simpa using hxA)
        (by simpa [Fin.succ_ne_zero] using hxB)
  · intro hlc hinter A' hA' B' hB'
    rcases mem_image.mp hA' with ⟨A, hA, rfl⟩
    rcases mem_image.mp hB' with ⟨B, hB, rfl⟩
    obtain ⟨hAℱ, hA0⟩ := mem_filter.mp hA
    obtain ⟨hBℱ, hB0⟩ := mem_filter.mp hB
    have hinter_AB : (A ∩ B).Nonempty := not_disjoint_iff_nonempty_inter.mp (hinter hAℱ hBℱ)
    by_contra hlt
    have hcard1 : #(A.preimage Fin.succ (Fin.succ_injective n).injOn ∩
        B.preimage Fin.succ (Fin.succ_injective n).injOn) ≤ 1 := by omega
    have hinter_pre : (A.preimage Fin.succ (Fin.succ_injective n).injOn ∩
        B.preimage Fin.succ (Fin.succ_injective n).injOn).Nonempty := by
      obtain ⟨x, hx⟩ := hinter_AB
      rcases Fin.eq_zero_or_eq_succ x with rfl | ⟨y, rfl⟩
      · exact absurd (mem_inter.mp hx).1 hA0
      · exact ⟨y, mem_inter.mpr ⟨by simpa using (mem_inter.mp hx).1,
          by simpa using (mem_inter.mp hx).2⟩⟩
    obtain ⟨y, hy⟩ := hinter_pre
    have hsing : A.preimage Fin.succ (Fin.succ_injective n).injOn ∩
        B.preimage Fin.succ (Fin.succ_injective n).injOn = {y} :=
      eq_singleton_iff_unique_mem.mpr ⟨hy, fun z hz ↦ by
        by_contra hne
        have h2 := one_lt_card.mpr ⟨y, hy, z, hz, Ne.symm hne⟩
        omega⟩
    have hyB : y.succ ∈ B := by simpa using (mem_inter.mp hy).2
    have hshift_mem : insert (0 : Fin (n + 1)) (B.erase y.succ) ∈ ℱ :=
      hlc.insert_erase_mem (Fin.succ_pos y) hBℱ hyB hB0
    have hdisj_AB : Disjoint A (insert (0 : Fin (n + 1)) (B.erase y.succ)) := by
      rw [Finset.disjoint_left]; intro x hxA hxsh
      rcases mem_insert.mp hxsh with rfl | hxB
      · exact hA0 hxA
      · obtain ⟨hx_ne, hxB'⟩ := mem_erase.mp hxB
        rcases Fin.eq_zero_or_eq_succ x with rfl | ⟨z, rfl⟩
        · exact hA0 hxA
        · have hz_mem : z ∈ A.preimage Fin.succ (Fin.succ_injective n).injOn ∩
              B.preimage Fin.succ (Fin.succ_injective n).injOn :=
            mem_inter.mpr ⟨by simpa using hxA, by simpa using hxB'⟩
          rw [hsing, mem_singleton] at hz_mem
          exact hx_ne (congrArg Fin.succ hz_mem)
    exact hinter hAℱ hshift_mem hdisj_AB

private lemma katona_choose_identity {n k : ℕ} (hk : 3 ≤ k) (h2k : 2 * k < n) :
    (n - 2 * k) * (n - 3).choose (k - 2) =
      (k - 1) * ((n - 4).choose (k - 1) - (n - 4).choose (k - 3)) := by
  have ha1 := Nat.choose_succ_right_eq (n - 4) (k - 3)
  rw [show k - 3 + 1 = k - 2 by omega, show n - 4 - (k - 3) = n - k - 1 by omega] at ha1
  have ha2 := Nat.choose_succ_right_eq (n - 4) (k - 2)
  rw [show k - 2 + 1 = k - 1 by omega, show n - 4 - (k - 2) = n - k - 2 by omega] at ha2
  have hpas := Nat.choose_succ_succ (n - 4) (k - 3)
  rw [Nat.succ_eq_add_one, Nat.succ_eq_add_one, show n - 4 + 1 = n - 3 by omega,
    show k - 3 + 1 = k - 2 by omega] at hpas
  have h1 : (n - 2 * k) * (n - 3).choose (k - 2) + (k - 1) * (n - 4).choose (k - 3) =
      (k - 1) * (n - 4).choose (k - 1) := by
    calc (n - 2 * k) * (n - 3).choose (k - 2) + (k - 1) * (n - 4).choose (k - 3)
        = (n - 2 * k) * ((n - 4).choose (k - 3) + (n - 4).choose (k - 2)) +
            (k - 1) * (n - 4).choose (k - 3) := by rw [hpas]
      _ = (n - k - 1) * (n - 4).choose (k - 3) + (n - 2 * k) * (n - 4).choose (k - 2) := by
            have : (n - 2 * k) + (k - 1) = n - k - 1 := by omega
            nlinarith
      _ = (k - 2) * (n - 4).choose (k - 2) + (n - 2 * k) * (n - 4).choose (k - 2) := by
            rw [Nat.mul_comm (n - k - 1), ← ha1, Nat.mul_comm]
      _ = (n - k - 2) * (n - 4).choose (k - 2) := by
            have : (k - 2) + (n - 2 * k) = n - k - 2 := by omega
            nlinarith
      _ = (k - 1) * (n - 4).choose (k - 1) := by rw [Nat.mul_comm, ← ha2, Nat.mul_comm]
  have hle : (n - 4).choose (k - 3) ≤ (n - 4).choose (k - 1) :=
    Nat.le_of_mul_le_mul_left (by omega : (k - 1) * (n - 4).choose (k - 3) ≤
      (k - 1) * (n - 4).choose (k - 1)) (by omega : 0 < k - 1)
  have hmul := Nat.mul_sub_left_distrib (k - 1) ((n - 4).choose (k - 1)) ((n - 4).choose (k - 3))
  omega

private lemma choose_four_symm {n k : ℕ} (hk : 3 ≤ k) (h2k : 2 * k < n) :
    (n - 4).choose (n - k - 1) = (n - 4).choose (k - 3) := by
  rw [← Nat.choose_symm (by omega : n - k - 1 ≤ n - 4)]; congr 1; omega

private lemma nat_sub_sub_cast {n k : ℕ} (hk : k + 1 ≤ n) :
    ((n - k - 1 : ℕ) : ℝ) = (n : ℝ) - k - 1 := by
  have : (n - k - 1) + k + 1 = n := by omega
  have hcast : ((n - k - 1 : ℕ) : ℝ) + (k : ℝ) + 1 = n := by exact_mod_cast this
  linarith

private lemma diversity_rhs_three_le {n k : ℕ} (hk : 3 ≤ k) (h2k : 2 * k < n)
    {u : ℝ} (hu3 : 3 ≤ u) (huk : u ≤ k) :
    ((n - 4).choose (n - k - 1) : ℝ) - ((n - 4).choose (k - 1) : ℝ) ≤
      Ring.choose ((n : ℝ) - u - 1) (n - k - 1) - Ring.choose ((n : ℝ) - u - 1) (k - 1) := by
  set K := n - k - 1
  set a := k - 1
  have ha2 : 2 ≤ a := by omega
  have haK : a < K := by omega
  have htop_eq : ((K + a - 2 : ℕ) : ℝ) = (n : ℝ) - 4 := by
    have : K + a - 2 = n - 4 := by omega
    rw [this, Nat.cast_sub (by omega : 4 ≤ n)]; norm_num
  have hK_eq : (K : ℝ) = (n : ℝ) - k - 1 := nat_sub_sub_cast (by omega)
  have hu_le : (n : ℝ) - u - 1 ≤ ((K + a - 2 : ℕ) : ℝ) := by rw [htop_eq]; linarith
  have hK_eq_four : ((n - 4 : ℕ) : ℝ) = (n : ℝ) - 4 := by
    rw [Nat.cast_sub (by omega : 4 ≤ n)]; norm_num
  rcases eq_or_lt_of_le hu_le with heq | hlt
  · rw [heq, htop_eq, ← hK_eq_four, Ring.choose_natCast, Ring.choose_natCast]
  · have hanti := strictAntiOn_choose_real_sub_choose_real ha2 haK ⟨by linarith, hu_le⟩
      ⟨by linarith, le_rfl⟩ hlt
    dsimp only at hanti
    rw [htop_eq, ← hK_eq_four, Ring.choose_natCast, Ring.choose_natCast] at hanti
    exact hanti.le

private lemma diversity_low_case {n k : ℕ} (hk : 3 ≤ k) (h2k : 2 * k < n) {u : ℝ}
    (hu3 : 3 ≤ u) (huk : u ≤ k) {ℱ : Finset (Finset (Fin n))}
    (hsz : (ℱ : Set (Finset (Fin n))).Sized k)
    (hinter : (ℱ : Set (Finset (Fin n))).Intersecting)
    (hdiv_lo : Ring.choose ((n : ℝ) - u - 1) (n - k - 1) ≤ (ℱ.diversity : ℝ))
    (hdiv_hi : ℱ.diversity ≤ (n - 3).choose (k - 2)) :
    (#ℱ : ℝ) ≤ ((n - 1).choose (k - 1) : ℝ) +
      Ring.choose ((n : ℝ) - u - 1) (n - k - 1) -
      Ring.choose ((n : ℝ) - u - 1) (k - 1) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega : 0 < n)
  obtain ⟨x₀, hx₀⟩ := exists_card_filter_notMem_eq_diversity ℱ
  let Y : Finset (Fin n) := Finset.univ.erase x₀
  have hYcard : #Y = n - 1 := by simp [Y]
  let ℱ₀ : Finset (Finset (Fin n)) := ℱ.filter (x₀ ∉ ·)
  let ℱ₁ : Finset (Finset (Fin n)) := (ℱ.filter (x₀ ∈ ·)).image (·.erase x₀)
  have hcard0_nat : #ℱ₀ = ℱ.diversity := hx₀
  have hcard0 : (#ℱ₀ : ℝ) = (ℱ.diversity : ℝ) := by exact_mod_cast hcard0_nat
  have hcard1 : #ℱ₁ = #(ℱ.filter (x₀ ∈ ·)) := card_image_of_injOn fun A hA B hB hEq ↦ by
    rw [← insert_erase (mem_filter.mp hA).2, ← insert_erase (mem_filter.mp hB).2, hEq]
  have hpart := card_filter_add_card_filter_not (s := ℱ) (p := fun A : Finset (Fin n) ↦ x₀ ∈ A)
  have hsum_card : #ℱ = #ℱ₁ + #ℱ₀ := by omega
  have hℱ₀_sub : ℱ₀ ⊆ Y.powersetCard k := fun A hA ↦ by
    obtain ⟨hAℱ, hx₀A⟩ := mem_filter.mp hA
    exact mem_powersetCard.mpr ⟨subset_erase.mpr ⟨subset_univ A, hx₀A⟩, hsz hAℱ⟩
  have hℱ₁_sub : ℱ₁ ⊆ Y.powersetCard (k - 1) := fun A' hA' ↦ by
    rcases mem_image.mp hA' with ⟨A, hA, rfl⟩
    obtain ⟨hAℱ, hx₀A⟩ := mem_filter.mp hA
    exact mem_powersetCard.mpr ⟨erase_subset_erase x₀ (subset_univ A),
      by rw [card_erase_of_mem hx₀A, hsz hAℱ]⟩
  have hcross : Set.CrossIntersecting (ℱ₀ : Set (Finset (Fin n))) ℱ₁ := fun A hA B' hB' hdisj ↦ by
    rcases mem_image.mp hB' with ⟨B, hB, rfl⟩
    obtain ⟨hAℱ, hx₀A⟩ := mem_filter.mp hA
    refine hinter hAℱ (mem_filter.mp hB).1 (Finset.disjoint_left.mpr fun x hxA hxB ↦ ?_)
    exact Finset.disjoint_left.mp hdisj hxA (mem_erase.mpr ⟨fun h ↦ hx₀A (h ▸ hxA), hxB⟩)
  set K := n - k - 1
  set a := k - 1
  have hK_eq : (K : ℝ) = (n : ℝ) - k - 1 := nat_sub_sub_cast (by omega)
  have hK_pos : 0 < Ring.choose ((n : ℝ) - u - 1) K :=
    Ring.choose_real_pos_of_sub_one_lt (by omega : 1 ≤ K) <| by
      have : ((K - 1 : ℕ) : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : K - 1 < K)
      linarith
  have hℱ₀_pos : (0 : ℝ) < (#ℱ₀ : ℝ) := by linarith
  obtain ⟨z, hz_ge, hz_eq⟩ := Ring.exists_choose_real_eq (r := K) (by omega : 1 ≤ K) hℱ₀_pos.le
  have hz_ge_u : (n : ℝ) - u - 1 ≤ z := by
    by_contra hlt
    have h1 := Ring.strictMonoOn_choose_real (by omega : 1 ≤ K) hz_ge
      (Set.mem_Ici.mpr (by
        have : ((K - 1 : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast (by omega : K - 1 ≤ K)
        linarith)) (lt_of_not_ge hlt)
    dsimp only at h1; rw [hz_eq, hcard0] at h1; linarith
  have hz_le_top : z ≤ ((n - 3 : ℕ) : ℝ) := by
    by_contra hlt
    have h1 := Ring.strictMonoOn_choose_real (by omega : 1 ≤ K)
      (Set.mem_Ici.mpr (by exact_mod_cast (by omega : K - 1 ≤ n - 3))) hz_ge (lt_of_not_ge hlt)
    dsimp only at h1
    rw [Ring.choose_natCast, ← Nat.choose_symm (by omega : K ≤ n - 3),
      show n - 3 - K = k - 2 by omega, hz_eq, hcard0] at h1
    have : (ℱ.diversity : ℝ) ≤ ((n - 3).choose (k - 2) : ℝ) := by exact_mod_cast hdiv_hi
    linarith
  have hz_ge_K : (K : ℝ) ≤ z := (by linarith : (K : ℝ) ≤ (n : ℝ) - u - 1).trans hz_ge_u
  have hYsub : #Y - k = K := by rw [hYcard]; omega
  have hlov := lovasz_crossIntersecting_of_le (a := a) (b := k) (x := z) (by omega)
    (by rw [hYcard]; omega) hℱ₁_sub hℱ₀_sub hcross.symm
    (by rw [hYsub]; exact hz_ge_K)
    (by rw [hYsub]; exact hz_eq)
  rw [hYcard, show n - 1 - k = K by omega] at hlov
  have hu_le_top : (n : ℝ) - u - 1 ≤ ((K + a - 2 : ℕ) : ℝ) := by
    rw [show K + a - 2 = n - 4 by omega, Nat.cast_sub (by omega : 4 ≤ n)]; norm_num; linarith
  have hdiff := choose_real_sub_choose_real_le_of_mem_Icc (a := a) (K := K) (by omega)
    (by omega) (by linarith) hu_le_top hz_ge_u
    (hz_le_top.trans (by exact_mod_cast (by omega : n - 3 ≤ K + a - 1)))
  have hcard_cast : (#ℱ : ℝ) = (#ℱ₁ : ℝ) + (#ℱ₀ : ℝ) := by exact_mod_cast hsum_card
  linarith

private lemma card_filter_mem_coordShift_le {n : ℕ} {i j x : Fin n} (hij : i ≠ j) (hxi : x ≠ i)
    (ℱ : Finset (Finset (Fin n))) :
    #{A ∈ coordShift i j ℱ | x ∈ A} ≤ #{A ∈ ℱ | x ∈ A} := by
  by_cases hxj : x = j
  · subst hxj
    refine card_le_card fun A hA ↦ ?_
    obtain ⟨hAsh, hjA⟩ := mem_filter.mp hA
    rcases mem_coordShift.mp hAsh with ⟨hAℱ, _⟩ | ⟨_, _, hjA_not, _⟩
    · exact mem_filter.mpr ⟨hAℱ, hjA⟩
    · exact absurd hjA hjA_not
  · let φ : Finset (Fin n) → Finset (Fin n) := fun A ↦
      if i ∈ A ∧ j ∉ A ∧ A ∉ ℱ then insert j (A.erase i) else A
    refine card_le_card_of_injOn φ ?_ ?_
    · intro A hA
      obtain ⟨hAsh, hxA⟩ := mem_filter.mp (mem_coe.mp hA)
      rcases mem_coordShift.mp hAsh with ⟨hAℱ, _⟩ | ⟨hAnot, hiA, hjA, hBℱ⟩
      · dsimp only [φ]
        rw [ite_eq_right (by simp [hAℱ])]
        exact mem_coe.mpr (mem_filter.mpr ⟨hAℱ, hxA⟩)
      · have hcond : i ∈ A ∧ j ∉ A ∧ A ∉ ℱ := ⟨hiA, hjA, hAnot⟩
        dsimp only [φ]
        rw [ite_eq_left hcond]
        exact mem_coe.mpr (mem_filter.mpr ⟨hBℱ, mem_insert_of_mem (mem_erase.mpr ⟨hxi, hxA⟩)⟩)
    · intro A₁ hA₁ A₂ hA₂ hEq
      obtain ⟨hA₁sh, _⟩ := mem_filter.mp (mem_coe.mp hA₁)
      obtain ⟨hA₂sh, _⟩ := mem_filter.mp (mem_coe.mp hA₂)
      dsimp only [φ] at hEq
      by_cases c₁ : i ∈ A₁ ∧ j ∉ A₁ ∧ A₁ ∉ ℱ <;> by_cases c₂ : i ∈ A₂ ∧ j ∉ A₂ ∧ A₂ ∉ ℱ
      · rw [ite_eq_left c₁, ite_eq_left c₂] at hEq
        have h1 := congrArg (·.erase j) hEq
        rw [erase_insert (mt mem_of_mem_erase c₁.2.1),
          erase_insert (mt mem_of_mem_erase c₂.2.1)] at h1
        have h2 := congrArg (insert i) h1
        rwa [insert_erase c₁.1, insert_erase c₂.1] at h2
      · exfalso
        rw [ite_eq_left c₁, ite_eq_right c₂] at hEq
        have hA₂ℱ : A₂ ∈ ℱ := by
          rcases mem_coordShift.mp hA₁sh with ⟨h, _⟩ | ⟨_, _, _, hB⟩
          · exact absurd h c₁.2.2
          · rwa [hEq] at hB
        have hi₂ : i ∉ A₂ := by
          rw [← hEq]; intro hm
          rcases mem_insert.mp hm with h | h
          · exact hij h
          · exact notMem_erase i _ h
        have hj₂ : j ∈ A₂ := by rw [← hEq]; exact mem_insert_self j _
        rcases mem_coordShift.mp hA₂sh with ⟨_, hfix⟩ | ⟨_, hiA₂, _, _⟩
        · have hins : insert i (A₂.erase j) ∈ ℱ := hfix hi₂ hj₂
          rw [← hEq, erase_insert (mt mem_of_mem_erase c₁.2.1), insert_erase c₁.1] at hins
          exact c₁.2.2 hins
        · exact hi₂ hiA₂
      · exfalso
        rw [ite_eq_right c₁, ite_eq_left c₂] at hEq
        have hA₁ℱ : A₁ ∈ ℱ := by
          rcases mem_coordShift.mp hA₂sh with ⟨h, _⟩ | ⟨_, _, _, hB⟩
          · exact absurd h c₂.2.2
          · rwa [← hEq] at hB
        have hi₁ : i ∉ A₁ := by
          rw [hEq]; intro hm
          rcases mem_insert.mp hm with h | h
          · exact hij h
          · exact notMem_erase i _ h
        have hj₁ : j ∈ A₁ := by rw [hEq]; exact mem_insert_self j _
        rcases mem_coordShift.mp hA₁sh with ⟨_, hfix⟩ | ⟨_, hiA₁, _, _⟩
        · have hins : insert i (A₁.erase j) ∈ ℱ := hfix hi₁ hj₁
          rw [hEq, erase_insert (mt mem_of_mem_erase c₂.2.1), insert_erase c₂.1] at hins
          exact c₂.2.2 hins
        · exact hi₁ hiA₁
      · rwa [ite_eq_right c₁, ite_eq_right c₂] at hEq

private lemma card_filter_mem_coordShift_fst_le {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    (ℱ : Finset (Finset (Fin n))) :
    #{A ∈ coordShift i j ℱ | i ∈ A} ≤
      #{A ∈ ℱ | i ∈ A ∧ j ∉ A} + #{A ∈ ℱ | i ∉ A ∧ j ∈ A} + #{A ∈ ℱ | i ∈ A ∧ j ∈ A} := by
  let S₁ := {A ∈ ℱ | i ∈ A ∧ j ∉ A}
  let S₂ := ({A ∈ ℱ | i ∉ A ∧ j ∈ A}).image (fun B ↦ insert i (B.erase j))
  let S₃ := {A ∈ ℱ | i ∈ A ∧ j ∈ A}
  have hsub : {A ∈ coordShift i j ℱ | i ∈ A} ⊆ S₁ ∪ S₂ ∪ S₃ := fun A hA ↦ by
    obtain ⟨hAsh, hiA⟩ := mem_filter.mp hA
    rcases mem_coordShift.mp hAsh with ⟨hAℱ, _⟩ | ⟨_, _, hjA, hBℱ⟩
    · by_cases hj : j ∈ A
      · exact mem_union_right _ (mem_filter.mpr ⟨hAℱ, hiA, hj⟩)
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hAℱ, hiA, hj⟩))
    · refine mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨insert j (A.erase i), ?_, ?_⟩))
      · refine mem_filter.mpr ⟨hBℱ, ?_, mem_insert_self j _⟩
        intro hm; rcases mem_insert.mp hm with h | h
        · exact hij h
        · exact notMem_erase i _ h
      · rw [erase_insert (mt mem_of_mem_erase hjA), insert_erase hiA]
  calc #{A ∈ coordShift i j ℱ | i ∈ A}
      ≤ #(S₁ ∪ S₂ ∪ S₃) := card_le_card hsub
    _ ≤ #(S₁ ∪ S₂) + #S₃ := card_union_le _ _
    _ ≤ #S₁ + #S₂ + #S₃ := Nat.add_le_add_right (card_union_le _ _) _
    _ ≤ #S₁ + #{A ∈ ℱ | i ∉ A ∧ j ∈ A} + #S₃ :=
        Nat.add_le_add_right (Nat.add_le_add_left card_image_le _) _

private lemma crossIntersecting_min_le_choose_pred {n r : ℕ} (hr : 1 ≤ r) (h2r : 2 * r < n)
    {𝒜 ℬ : Finset (Finset (Fin n))} (h𝒜 : (𝒜 : Set (Finset (Fin n))).Sized r)
    (hℬ : (ℬ : Set (Finset (Fin n))).Sized r)
    (hcross : Set.CrossIntersecting (𝒜 : Set (Finset (Fin n))) ℬ) :
    min #𝒜 #ℬ ≤ (n - 1).choose (r - 1) := by
  by_contra! hgt
  obtain ⟨h𝒜_gt, hℬ_gt⟩ := lt_min_iff.mp hgt
  set K := n - r
  have hℬ_pos : (0 : ℝ) < (#ℬ : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hℬ_gt
  obtain ⟨x, hx_ge, hx_eq⟩ := Ring.exists_choose_real_eq (r := K) (by omega : 1 ≤ K) hℬ_pos.le
  have hx_gt : ((n - 1 : ℕ) : ℝ) < x := by
    by_contra! hle
    have h1 := Ring.strictMonoOn_choose_real (by omega : 1 ≤ K) hx_ge
      (Set.mem_Ici.mpr (show ((K - 1 : ℕ) : ℝ) ≤ ((n - 1 : ℕ) : ℝ) by
        exact_mod_cast (by omega : K - 1 ≤ n - 1)))
    have hsymm : (n - 1).choose K = (n - 1).choose (r - 1) := by
      rw [← Nat.choose_symm (by omega : K ≤ n - 1)]; congr 1; omega
    rcases eq_or_lt_of_le hle with rfl | hlt
    · rw [Ring.choose_natCast, hsymm] at hx_eq
      have : ((n - 1).choose (r - 1) : ℝ) < #ℬ := by exact_mod_cast hℬ_gt
      linarith
    · have h2 := h1 hlt
      dsimp only at h2
      rw [Ring.choose_natCast, hsymm, hx_eq] at h2
      have : ((n - 1).choose (r - 1) : ℝ) < #ℬ := by exact_mod_cast hℬ_gt
      linarith
  have hℬcs_sz : (ℬᶜˢ : Set (Finset (Fin n))).Sized K := by
    simpa [Fintype.card_fin] using hℬ.compls
  have hshad := choose_sub_le_card_shadow_iterate (r := K) (k := n - 2 * r)
    (by omega) (hx_gt.le.trans' (by exact_mod_cast (by omega : K ≤ n - 1))) hℬcs_sz
    (by rw [card_compls]; exact hx_eq.le)
  rw [show K - (n - 2 * r) = r by omega] at hshad
  have hmono := Ring.strictMonoOn_choose_real (by omega : 1 ≤ r)
    (Set.mem_Ici.mpr (by exact_mod_cast (by omega : r - 1 ≤ n - 1)))
    (Set.mem_Ici.mpr ((by exact_mod_cast (by omega : r - 1 ≤ n - 1) :
      ((r - 1 : ℕ) : ℝ) ≤ ((n - 1 : ℕ) : ℝ)).trans hx_gt.le)) hx_gt
  dsimp only at hmono
  rw [Ring.choose_natCast] at hmono
  have hkk := card_add_card_shadow_iterate_compls_le_choose_fin (a := r) (b := r)
    (by omega) hℬ h𝒜 hcross.symm
  rw [show n - r - r = n - 2 * r by omega] at hkk
  have hpas : n.choose r = (n - 1).choose (r - 1) + (n - 1).choose r := by
    have hp := Nat.choose_succ_succ (n - 1) (r - 1)
    rwa [Nat.succ_eq_add_one, Nat.succ_eq_add_one,
      Nat.sub_add_cancel (by omega : 1 ≤ n), Nat.sub_add_cancel hr] at hp
  have hlt1 : ((n - 1).choose r : ℝ) < (#(∂^[n - 2 * r] (ℬᶜˢ)) : ℝ) := hmono.trans_le hshad
  have hlt2 : ((n - 1).choose (r - 1) : ℝ) < (#𝒜 : ℝ) := by exact_mod_cast h𝒜_gt
  have hsum : (#𝒜 : ℝ) + (#(∂^[n - 2 * r] (ℬᶜˢ)) : ℝ) ≤ (n.choose r : ℝ) := by
    exact_mod_cast (by omega : #𝒜 + #(∂^[n - 2 * r] (ℬᶜˢ)) ≤ n.choose r)
  have hpasR : (n.choose r : ℝ) = ((n - 1).choose (r - 1) : ℝ) + ((n - 1).choose r : ℝ) := by
    exact_mod_cast hpas
  linarith

private lemma card_ij_add_card_zero_le {n k : ℕ} (hk : 3 ≤ k) (h2k : 2 * k < n) {i j : Fin n}
    (hij : i ≠ j) {ℱ : Finset (Finset (Fin n))} (hsz : (ℱ : Set (Finset (Fin n))).Sized k)
    (hinter : (ℱ : Set (Finset (Fin n))).Intersecting)
    (h0_le : #{A ∈ ℱ | i ∉ A ∧ j ∉ A} ≤ (n - 4).choose (k - 3)) :
    #{A ∈ ℱ | i ∈ A ∧ j ∈ A} + #{A ∈ ℱ | i ∉ A ∧ j ∉ A} ≤ (n - 2).choose (k - 2) := by
  let Y : Finset (Fin n) := (Finset.univ.erase i).erase j
  have hYcard : #Y = n - 2 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hij.symm, mem_univ j⟩),
      card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
    omega
  let ℱ₀ : Finset (Finset (Fin n)) := ℱ.filter fun A ↦ i ∉ A ∧ j ∉ A
  let 𝒜 : Finset (Finset (Fin n)) :=
    (ℱ.filter fun A ↦ i ∈ A ∧ j ∈ A).image fun A ↦ (A.erase i).erase j
  have h𝒜_card : #𝒜 = #{A ∈ ℱ | i ∈ A ∧ j ∈ A} := card_image_of_injOn fun A₁ h₁ A₂ h₂ hEq ↦ by
    obtain ⟨_, hi₁, hj₁⟩ := mem_filter.mp (mem_coe.mp h₁)
    obtain ⟨_, hi₂, hj₂⟩ := mem_filter.mp (mem_coe.mp h₂)
    have h1 := congrArg (fun S ↦ insert i (insert j S)) hEq
    simpa only [insert_erase (mem_erase.mpr ⟨hij.symm, hj₁⟩), insert_erase hi₁,
      insert_erase (mem_erase.mpr ⟨hij.symm, hj₂⟩), insert_erase hi₂] using h1
  have h𝒜_sub : 𝒜 ⊆ Y.powersetCard (k - 2) := fun A' hA' ↦ by
    rcases mem_image.mp hA' with ⟨A, hA, rfl⟩
    obtain ⟨hAℱ, hiA, hjA⟩ := mem_filter.mp hA
    refine mem_powersetCard.mpr ⟨subset_erase.mpr ⟨subset_erase.mpr
      ⟨subset_univ _, mt mem_of_mem_erase (notMem_erase i A)⟩, notMem_erase j _⟩, ?_⟩
    rw [card_erase_of_mem (mem_erase.mpr ⟨hij.symm, hjA⟩), card_erase_of_mem hiA, hsz hAℱ]
    omega
  have hℱ₀_sub : ℱ₀ ⊆ Y.powersetCard k := fun A hA ↦ by
    obtain ⟨hAℱ, hiA, hjA⟩ := mem_filter.mp hA
    exact mem_powersetCard.mpr ⟨subset_erase.mpr ⟨subset_erase.mpr
      ⟨subset_univ _, hiA⟩, hjA⟩, hsz hAℱ⟩
  have hcross : Set.CrossIntersecting (𝒜 : Set (Finset (Fin n))) ℱ₀ := fun A' hA' B hB hdisj ↦ by
    rcases mem_image.mp (mem_coe.mp hA') with ⟨A, hA, rfl⟩
    obtain ⟨hAℱ, _, _⟩ := mem_filter.mp hA
    obtain ⟨hBℱ, hiB, hjB⟩ := mem_filter.mp (mem_coe.mp hB)
    refine hinter hAℱ hBℱ (Finset.disjoint_left.mpr fun x hxA hxB ↦ ?_)
    have hxi : x ≠ i := fun h ↦ hiB (h ▸ hxB)
    have hxj : x ≠ j := fun h ↦ hjB (h ▸ hxB)
    exact Finset.disjoint_left.mp hdisj (mem_erase.mpr ⟨hxj, mem_erase.mpr ⟨hxi, hxA⟩⟩) hxB
  rcases ℱ₀.eq_empty_or_nonempty with h0empty | h0ne
  · have h0zero : #ℱ₀ = 0 := card_eq_zero.mpr h0empty
    rw [← h𝒜_card, h0zero, add_zero]
    exact (card_le_card h𝒜_sub).trans_eq (by rw [card_powersetCard, hYcard])
  · set K := n - k - 2
    have hK_eq : #Y - k = K := by rw [hYcard]; omega
    have hℱ₀_pos : (0 : ℝ) < (#ℱ₀ : ℝ) := by exact_mod_cast h0ne.card_pos
    obtain ⟨x, hx_ge, hx_eq⟩ := Ring.exists_choose_real_eq (r := K) (by omega : 1 ≤ K) hℱ₀_pos.le
    have hx_ge_K : (K : ℝ) ≤ x := by
      by_contra hlt
      have h1 := Ring.strictMonoOn_choose_real (by omega : 1 ≤ K) hx_ge
        (Set.mem_Ici.mpr (by exact_mod_cast (by omega : K - 1 ≤ K))) (lt_of_not_ge hlt)
      dsimp only at h1; rw [Ring.choose_natCast, Nat.choose_self, Nat.cast_one, hx_eq] at h1
      have : (1 : ℝ) ≤ #ℱ₀ := by exact_mod_cast h0ne.card_pos
      linarith
    have hle_choose4 : #ℱ₀ ≤ (n - 4).choose K := by
      have h1 : (n - 4).choose (k - 3) ≤ (n - 4).choose (k - 2) :=
        choose_le_choose_of_add_le (by omega) (by omega)
      have h2 : (n - 4).choose (k - 2) = (n - 4).choose K := by
        rw [← Nat.choose_symm (by omega : k - 2 ≤ n - 4)]; congr 1; omega
      exact h0_le.trans (h1.trans_eq h2)
    have hx_le_4 : x ≤ ((n - 4 : ℕ) : ℝ) := by
      by_contra hlt
      have h1 := Ring.strictMonoOn_choose_real (by omega : 1 ≤ K)
        (Set.mem_Ici.mpr (by exact_mod_cast (by omega : K - 1 ≤ n - 4))) hx_ge (lt_of_not_ge hlt)
      dsimp only at h1; rw [Ring.choose_natCast, hx_eq] at h1
      have : (#ℱ₀ : ℝ) ≤ ((n - 4).choose K : ℝ) := by exact_mod_cast hle_choose4
      linarith
    have hlov := lovasz_crossIntersecting_of_le (a := k - 2) (b := k) (x := x) (by omega)
      (by rw [hYcard]; omega) h𝒜_sub hℱ₀_sub hcross (by rw [hK_eq]; exact hx_ge_K)
      (by rw [hK_eq]; exact hx_eq)
    have hdiff := choose_real_le_choose_real_of_top (a := k - 2) (K := K) (T := n - 4)
      (by omega) (by omega) hx_ge hx_le_4
    rw [hYcard, show n - 2 - k = K by omega] at hlov
    have hreal : (#𝒜 : ℝ) + (#ℱ₀ : ℝ) ≤ ((n - 2).choose (k - 2) : ℝ) := by linarith
    rw [← h𝒜_card]
    exact_mod_cast hreal

private lemma card_le_of_diversity_gt_leftCompressed {n k : ℕ} (hk : 3 ≤ k) (h2k : 2 * k < n)
    {ℱ : Finset (Finset (Fin n))} (hsz : (ℱ : Set (Finset (Fin n))).Sized k)
    (hinter : (ℱ : Set (Finset (Fin n))).Intersecting) (hlc : IsLeftCompressed ℱ)
    (hdiv_gt : (n - 3).choose (k - 2) < ℱ.diversity) :
    #ℱ ≤ (n - 1).choose (k - 1) + (n - 4).choose (n - k - 1) - (n - 4).choose (k - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨hcard0, hcard1, hsum, hsz', hcross', h2int'⟩ := fin_peel_zero ℱ
  let ℱ₀ := (ℱ.filter (0 ∉ ·)).image
    (fun A ↦ A.preimage Fin.succ (Fin.succ_injective m).injOn)
  let ℱ₁ := (ℱ.filter (0 ∈ ·)).image
    (fun A ↦ (A.erase 0).preimage Fin.succ (Fin.succ_injective m).injOn)
  have hℱ₀_sz : (ℱ₀ : Set (Finset (Fin m))).Sized k := (hsz' hsz).1
  have hℱ₁_sz : (ℱ₁ : Set (Finset (Fin m))).Sized (k - 1) := (hsz' hsz).2 (by omega)
  have hℱ₀_2int : (ℱ₀ : Set (Finset (Fin m))).IsTIntersecting 2 := h2int' hlc hinter
  have hℱ₀_ge : (m - 2).choose (k - 2) < #ℱ₀ := by
    have h0 := diversity_le_card_filter_notMem ℱ 0
    change #ℱ₀ = #{A ∈ ℱ | 0 ∉ A} at hcard0
    rw [show m + 1 - 3 = m - 2 by omega] at hdiv_gt
    omega
  have hcs_sz : (ℱ₀ᶜˢ : Set (Finset (Fin m))).Sized (m - k) := by
    simpa [Fintype.card_fin] using hℱ₀_sz.compls
  have hcs_tint : (ℱ₀ᶜˢ : Set (Finset (Fin m))).IsTIntersecting (m + 2 - 2 * k) := by
    intro C₁ hC₁ C₂ hC₂
    rw [mem_coe, mem_compls] at hC₁ hC₂
    have hc1 := hℱ₀_sz hC₁; have hc2 := hℱ₀_sz hC₂
    have h12 := hℱ₀_2int hC₁ hC₂
    have hcu := card_union_add_card_inter C₁ᶜ C₂ᶜ
    have hunion : #(C₁ᶜ ∪ C₂ᶜ) = m - #(C₁ ∩ C₂) := by
      rw [← compl_inter, card_compl, Fintype.card_fin]
    have hsub_le : #(C₁ ∩ C₂) ≤ m := (card_le_univ _).trans_eq (Fintype.card_fin _)
    omega
  have hkat := mul_card_le_mul_card_shadow_iterate_of_isTIntersecting
    (t := m + 2 - 2 * k) (k := m - k) (by omega) (by omega) hcs_sz hcs_tint
  rw [show m + 2 - 2 * k - 1 = m + 1 - 2 * k by omega,
    show m - k - (m + 2 - 2 * k) + 1 = k - 1 by omega, card_compls] at hkat
  have hkk := card_add_card_shadow_iterate_compls_le_choose_fin
    (a := k) (b := k - 1) (by omega) hℱ₀_sz hℱ₁_sz (hcross' hinter)
  rw [show m - k - (k - 1) = m + 1 - 2 * k by omega] at hkk
  have hle : #ℱ₀ ≤ #(∂^[m + 1 - 2 * k] (ℱ₀ᶜˢ)) := by
    by_contra! hlt
    have hk_lt : k - 1 < m - k := by omega
    have hℱ₀_pos : 0 < #ℱ₀ := by omega
    have h1 : (m - k) * #ℱ₀ ≤ (k - 1) * #(∂^[m + 1 - 2 * k] (ℱ₀ᶜˢ)) := hkat
    nlinarith
  have hkat_mul :
      (m + 1 - 2 * k) * #ℱ₀ ≤ (k - 1) * (#(∂^[m + 1 - 2 * k] (ℱ₀ᶜˢ)) - #ℱ₀) := by
    have hmul_split : (m - k) * #ℱ₀ = (k - 1) * #ℱ₀ + (m + 1 - 2 * k) * #ℱ₀ := by
      rw [← Nat.add_mul, show (k - 1) + (m + 1 - 2 * k) = m - k by omega]
    have hdistrib := Nat.mul_sub_left_distrib (k - 1) #(∂^[m + 1 - 2 * k] (ℱ₀ᶜˢ)) #ℱ₀
    omega
  have hk_id := katona_choose_identity (n := m + 1) hk (by omega)
  rw [show m + 1 - 3 = m - 2 by omega, show m + 1 - 4 = m - 3 by omega] at hk_id
  have hgap : (m - 3).choose (k - 1) - (m - 3).choose (k - 3) ≤
      #(∂^[m + 1 - 2 * k] (ℱ₀ᶜˢ)) - #ℱ₀ := by
    have h1 : (k - 1) * ((m - 3).choose (k - 1) - (m - 3).choose (k - 3)) =
        (m + 1 - 2 * k) * (m - 2).choose (k - 2) := hk_id.symm
    have h2 : (m + 1 - 2 * k) * (m - 2).choose (k - 2) ≤ (m + 1 - 2 * k) * #ℱ₀ :=
      Nat.mul_le_mul_left (m + 1 - 2 * k) hℱ₀_ge.le
    exact Nat.le_of_mul_le_mul_left (h1.trans_le (h2.trans hkat_mul)) (by omega : 0 < k - 1)
  have hcs_symm : (m - 3).choose (m + 1 - k - 1) = (m - 3).choose (k - 3) := by
    rw [← Nat.choose_symm (by omega : m + 1 - k - 1 ≤ m - 3)]; congr 1; omega
  have hle_choose : (m - 3).choose (k - 1) ≤ m.choose (k - 1) :=
    Nat.choose_le_choose (k - 1) (by omega)
  have hle_cs : (m - 3).choose (k - 3) ≤ (m - 3).choose (k - 1) :=
    choose_le_choose_of_add_le (by omega) (by omega)
  change #ℱ₀ + #ℱ₁ = #ℱ at hsum
  rw [show m + 1 - 1 = m by omega, show m + 1 - 4 = m - 3 by omega, hcs_symm]
  omega

private lemma card_only_fst_add_only_snd_le {n k : ℕ} (hk : 3 ≤ k) (h2k : 2 * k < n)
    {i j : Fin n} (hij : i ≠ j) {ℱ : Finset (Finset (Fin n))}
    (hsz : (ℱ : Set (Finset (Fin n))).Sized k)
    (hinter : (ℱ : Set (Finset (Fin n))).Intersecting)
    (hℱᵢ_ge : (n - 4).choose (k - 3) ≤ #{A ∈ ℱ | i ∈ A ∧ j ∉ A})
    (hℱⱼ_ge : (n - 4).choose (k - 3) ≤ #{A ∈ ℱ | i ∉ A ∧ j ∈ A}) :
    #{A ∈ ℱ | i ∈ A ∧ j ∉ A} + #{A ∈ ℱ | i ∉ A ∧ j ∈ A} ≤
      (n - 2).choose (k - 1) - (n - 4).choose (k - 1) + (n - 4).choose (k - 3) := by
  let ℱᵢ := ℱ.filter fun A ↦ i ∈ A ∧ j ∉ A
  let ℱⱼ := ℱ.filter fun A ↦ i ∉ A ∧ j ∈ A
  let Y : Finset (Fin n) := (Finset.univ.erase i).erase j
  have hYcard : #Y = n - 2 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hij.symm, mem_univ j⟩),
      card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
    omega
  let 𝒜 : Finset (Finset (Fin n)) := ℱᵢ.image (·.erase i)
  let ℬ : Finset (Finset (Fin n)) := ℱⱼ.image (·.erase j)
  have h𝒜_card : #𝒜 = #ℱᵢ := card_image_of_injOn fun A₁ h₁ A₂ h₂ hEq ↦ by
    rw [← insert_erase (mem_filter.mp (mem_coe.mp h₁)).2.1,
      ← insert_erase (mem_filter.mp (mem_coe.mp h₂)).2.1, hEq]
  have hℬ_card : #ℬ = #ℱⱼ := card_image_of_injOn fun B₁ h₁ B₂ h₂ hEq ↦ by
    rw [← insert_erase (mem_filter.mp (mem_coe.mp h₁)).2.2,
      ← insert_erase (mem_filter.mp (mem_coe.mp h₂)).2.2, hEq]
  have h𝒜_sub : 𝒜 ⊆ Y.powersetCard (k - 1) := fun A' hA' ↦ by
    rcases mem_image.mp hA' with ⟨A, hA, rfl⟩
    obtain ⟨hAℱ, hiA, hjA⟩ := mem_filter.mp hA
    exact mem_powersetCard.mpr ⟨subset_erase.mpr ⟨subset_erase.mpr
      ⟨subset_univ _, notMem_erase i A⟩, mt mem_of_mem_erase hjA⟩,
      by rw [card_erase_of_mem hiA, hsz hAℱ]⟩
  have hℬ_sub : ℬ ⊆ Y.powersetCard (k - 1) := fun B' hB' ↦ by
    rcases mem_image.mp hB' with ⟨B, hB, rfl⟩
    obtain ⟨hBℱ, hiB, hjB⟩ := mem_filter.mp hB
    exact mem_powersetCard.mpr ⟨subset_erase.mpr ⟨subset_erase.mpr
      ⟨subset_univ _, mt mem_of_mem_erase hiB⟩, notMem_erase j B⟩,
      by rw [card_erase_of_mem hjB, hsz hBℱ]⟩
  have hcross_ij : Set.CrossIntersecting (𝒜 : Set (Finset (Fin n))) ℬ :=
    fun A' hA' B' hB' hdisj ↦ by
      rcases mem_image.mp (mem_coe.mp hA') with ⟨A, hA, rfl⟩
      rcases mem_image.mp (mem_coe.mp hB') with ⟨B, hB, rfl⟩
      obtain ⟨hAℱ, _, hjA⟩ := mem_filter.mp hA
      obtain ⟨hBℱ, hiB, _⟩ := mem_filter.mp hB
      refine hinter hAℱ hBℱ (Finset.disjoint_left.mpr fun x hxA hxB ↦ ?_)
      have hxi : x ≠ i := fun h ↦ hiB (h ▸ hxB)
      have hxj : x ≠ j := fun h ↦ hjA (h ▸ hxA)
      exact Finset.disjoint_left.mp hdisj
        (mem_erase.mpr ⟨hxi, hxA⟩) (mem_erase.mpr ⟨hxj, hxB⟩)
  let embY : {x : Fin n // x ∈ Y} ≃ Fin (n - 2) :=
    Fintype.equivFinOfCardEq (by simp [hYcard])
  let 𝒜Y : Finset (Finset (Fin (n - 2))) :=
    (𝒜.image (liftSub Y)).map embY.finsetCongr.toEmbedding
  let ℬY : Finset (Finset (Fin (n - 2))) :=
    (ℬ.image (liftSub Y)).map embY.finsetCongr.toEmbedding
  have h𝒜Y_card : #𝒜Y = #𝒜 := by rw [card_map, card_image_liftSub h𝒜_sub]
  have hℬY_card : #ℬY = #ℬ := by rw [card_map, card_image_liftSub hℬ_sub]
  have h𝒜Y_sz : (𝒜Y : Set (Finset (Fin (n - 2)))).Sized (k - 1) := fun A' hA' ↦ by
    rcases mem_map.mp (mem_coe.mp hA') with ⟨A'', hA'', rfl⟩
    simpa [Equiv.finsetCongr_apply] using sized_liftSub_powersetCard h𝒜_sub hA''
  have hℬY_sz : (ℬY : Set (Finset (Fin (n - 2)))).Sized (k - 1) := fun B' hB' ↦ by
    rcases mem_map.mp (mem_coe.mp hB') with ⟨B'', hB'', rfl⟩
    simpa [Equiv.finsetCongr_apply] using sized_liftSub_powersetCard hℬ_sub hB''
  have hcrossY : Set.CrossIntersecting (𝒜Y : Set (Finset (Fin (n - 2)))) ℬY :=
    fun A' hA' B' hB' hdisj ↦ by
      rcases mem_map.mp (mem_coe.mp hA') with ⟨A'', hA'', rfl⟩
      rcases mem_map.mp (mem_coe.mp hB') with ⟨B'', hB'', rfl⟩
      simp only [Equiv.coe_toEmbedding, Equiv.finsetCongr_apply, disjoint_map] at hdisj
      exact crossIntersecting_image_liftSub h𝒜_sub hℬ_sub hcross_ij hA'' hB'' hdisj
  have hmin_le := crossIntersecting_min_le_choose_pred (by omega : 1 ≤ k - 1)
    (by omega : 2 * (k - 1) < n - 2) h𝒜Y_sz hℬY_sz hcrossY
  rw [h𝒜Y_card, hℬY_card, h𝒜_card, hℬ_card, show n - 2 - 1 = n - 3 by omega,
    show k - 1 - 1 = k - 2 by omega] at hmin_le
  have hstep : ∀ {𝒮 𝒯 : Finset (Finset (Fin n))},
      𝒮 ⊆ Y.powersetCard (k - 1) → 𝒯 ⊆ Y.powersetCard (k - 1) →
      Set.CrossIntersecting (𝒮 : Set (Finset (Fin n))) 𝒯 →
      (n - 4).choose (k - 3) ≤ #𝒯 → #𝒯 ≤ (n - 3).choose (k - 2) →
      #𝒮 + #𝒯 ≤ (n - 2).choose (k - 1) - (n - 4).choose (k - 1) + (n - 4).choose (k - 3) := by
    intro 𝒮 𝒯 h𝒮 h𝒯 hcr hlo hhi
    have hB_hi : #𝒯 ≤ (#Y - ((k - 1) + 1 - (k - 1))).choose (k - 1 - 1) := by
      rw [hYcard, show (k - 1) + 1 - (k - 1) = 1 by omega,
        show n - 2 - 1 = n - 3 by omega, show k - 1 - 1 = k - 2 by omega]
      exact hhi
    have hB_lo : (#Y - 2).choose (k - 1 - 2) ≤ #𝒯 := by
      rw [hYcard, show n - 2 - 2 = n - 4 by omega, show k - 1 - 2 = k - 3 by omega]
      exact hlo
    have hkz := (card_add_card_le_choose_sub_add_of_crossIntersecting (a := k - 1)
      (b := k - 1) (j := 2) (by omega) (by omega) (by rw [hYcard]; omega)
      (by omega) (by omega) h𝒮 h𝒯 hcr hB_lo fun _ ↦ hB_hi).1
    rw [hYcard, show n - 2 - 2 = n - 4 by omega, show k - 1 - 2 = k - 3 by omega] at hkz
    omega
  change #ℱᵢ + #ℱⱼ ≤ (n - 2).choose (k - 1) - (n - 4).choose (k - 1) + (n - 4).choose (k - 3)
  rcases le_total #ℱᵢ #ℱⱼ with hle_ij | hle_ji
  · have h := hstep hℬ_sub h𝒜_sub hcross_ij.symm (h𝒜_card ▸ hℱᵢ_ge)
      (h𝒜_card ▸ hmin_le.trans_eq' (min_eq_left hle_ij))
    rw [h𝒜_card, hℬ_card] at h; omega
  · have h := hstep h𝒜_sub hℬ_sub hcross_ij (hℬ_card ▸ hℱⱼ_ge)
      (hℬ_card ▸ hmin_le.trans_eq' (min_eq_right hle_ji))
    rw [h𝒜_card, hℬ_card] at h; omega

private lemma card_le_of_coordShift_diversity_lt {n k : ℕ} (hk : 3 ≤ k) (h2k : 2 * k < n)
    {i j : Fin n} (hij : i ≠ j) {ℱ : Finset (Finset (Fin n))}
    (hsz : (ℱ : Set (Finset (Fin n))).Sized k)
    (hinter : (ℱ : Set (Finset (Fin n))).Intersecting)
    (hdiv_gt : (n - 3).choose (k - 2) < ℱ.diversity)
    (hdiv_lt3 : (coordShift i j ℱ).diversity < (n - 4).choose (n - k - 1)) :
    #ℱ ≤ (n - 1).choose (k - 1) + (n - 4).choose (n - k - 1) - (n - 4).choose (k - 1) := by
  let ℱ' := coordShift i j ℱ
  have hsym4 : (n - 4).choose (n - k - 1) = (n - 4).choose (k - 3) := choose_four_symm hk h2k
  have hpas3 : (n - 3).choose (k - 2) = (n - 4).choose (k - 3) + (n - 4).choose (k - 2) := by
    have hp := Nat.choose_succ_succ (n - 4) (k - 3)
    rwa [Nat.succ_eq_add_one, Nat.succ_eq_add_one,
      show n - 4 + 1 = n - 3 by omega, show k - 3 + 1 = k - 2 by omega] at hp
  have hdiv_lt : ℱ'.diversity < ℱ.diversity := by
    change ℱ'.diversity < (n - 4).choose (n - k - 1) at hdiv_lt3
    omega
  have hdeg_i : ℱ'.maxDegreeAt 1 = #{A ∈ ℱ' | i ∈ A} := by
    obtain ⟨X, hXcard, hXeq⟩ := exists_card_starAt_eq_maxDegreeAt ℱ'
      (by rw [Fintype.card_fin]; omega : 1 ≤ Fintype.card (Fin n))
    obtain ⟨x, rfl⟩ := card_eq_one.mp hXcard
    have hx_eq : #{A ∈ ℱ' | x ∈ A} = ℱ'.maxDegreeAt 1 := by
      simpa [starAt_def, singleton_subset_iff] using hXeq
    by_cases hxi : x = i
    · subst hxi; exact hx_eq.symm
    · exfalso
      have hle1 : ℱ'.maxDegreeAt 1 ≤ #{A ∈ ℱ | x ∈ A} :=
        hx_eq ▸ card_filter_mem_coordShift_le hij hxi ℱ
      have hle2 : #{A ∈ ℱ | x ∈ A} ≤ ℱ.maxDegreeAt 1 := by
        simpa [starAt_def, singleton_subset_iff] using
          card_starAt_le_maxDegreeAt ℱ (X := {x}) (card_singleton x)
      have hdiv_ge : ℱ.diversity ≤ ℱ'.diversity := by
        rw [diversity_def, diversity_def, card_coordShift]; omega
      omega
  have hdiv'_eq : ℱ'.diversity = #{A ∈ ℱ' | i ∉ A} := by
    have hpart := card_filter_add_card_filter_not (s := ℱ')
      (p := fun A : Finset (Fin n) ↦ i ∈ A)
    have hda := diversity_add_maxDegreeAt_one ℱ'
    omega
  let ℱᵢ := ℱ.filter fun A ↦ i ∈ A ∧ j ∉ A
  let ℱⱼ := ℱ.filter fun A ↦ i ∉ A ∧ j ∈ A
  let ℱᵢⱼ := ℱ.filter fun A ↦ i ∈ A ∧ j ∈ A
  let ℱ₀ := ℱ.filter fun A ↦ i ∉ A ∧ j ∉ A
  have hpart_all : #ℱ = #ℱᵢ + #ℱⱼ + #ℱᵢⱼ + #ℱ₀ := by
    have h1 := card_filter_add_card_filter_not (s := ℱ) (fun A ↦ i ∈ A)
    have h2 := card_filter_add_card_filter_not (s := ℱ.filter (i ∈ ·)) (fun A ↦ j ∈ A)
    have h3 := card_filter_add_card_filter_not (s := ℱ.filter (i ∉ ·)) (fun A ↦ j ∈ A)
    have e1 : (ℱ.filter (i ∈ ·)).filter (j ∉ ·) = ℱᵢ := by ext; simp only [mem_filter, ℱᵢ]; tauto
    have e2 : (ℱ.filter (i ∈ ·)).filter (j ∈ ·) = ℱᵢⱼ := by ext; simp only [mem_filter, ℱᵢⱼ]; tauto
    have e3 : (ℱ.filter (i ∉ ·)).filter (j ∈ ·) = ℱⱼ := by ext; simp only [mem_filter, ℱⱼ]; tauto
    have e4 : (ℱ.filter (i ∉ ·)).filter (j ∉ ·) = ℱ₀ := by ext; simp only [mem_filter, ℱ₀]; tauto
    rw [e1, e2] at h2; rw [e3, e4] at h3; omega
  have hℱ₀_sub_sh : ℱ₀ ⊆ {A ∈ ℱ' | i ∉ A} := fun A hA ↦ by
    obtain ⟨hAℱ, hiA, hjA⟩ := mem_filter.mp hA
    exact mem_filter.mpr ⟨mem_coordShift.mpr (Or.inl ⟨hAℱ, fun _ h ↦ (hjA h).elim⟩), hiA⟩
  have h0_lt : #ℱ₀ < (n - 4).choose (k - 3) :=
    ((card_le_card hℱ₀_sub_sh).trans_eq hdiv'_eq.symm).trans_lt (hsym4 ▸ hdiv_lt3)
  have hij0_le := card_ij_add_card_zero_le hk h2k hij hsz hinter h0_lt.le
  have hdiv_j : ℱ.diversity ≤ #ℱᵢ + #ℱ₀ := by
    have h1 := diversity_le_card_filter_notMem ℱ j
    have hp := card_filter_add_card_filter_not (s := ℱ.filter (j ∉ ·)) (fun A ↦ i ∈ A)
    have e1 : (ℱ.filter (j ∉ ·)).filter (i ∈ ·) = ℱᵢ := by ext; simp only [mem_filter, ℱᵢ]; tauto
    have e2 : (ℱ.filter (j ∉ ·)).filter (i ∉ ·) = ℱ₀ := by ext; simp only [mem_filter, ℱ₀]; tauto
    rw [e1, e2] at hp; omega
  have hdiv_i : ℱ.diversity ≤ #ℱⱼ + #ℱ₀ := by
    have h1 := diversity_le_card_filter_notMem ℱ i
    have hp := card_filter_add_card_filter_not (s := ℱ.filter (i ∉ ·)) (fun A ↦ j ∈ A)
    have e1 : (ℱ.filter (i ∉ ·)).filter (j ∈ ·) = ℱⱼ := by ext; simp only [mem_filter, ℱⱼ]; tauto
    have e2 : (ℱ.filter (i ∉ ·)).filter (j ∉ ·) = ℱ₀ := by ext; simp only [mem_filter, ℱ₀]; tauto
    rw [e1, e2] at hp; omega
  have h4_le : (n - 4).choose (k - 3) ≤ (n - 4).choose (k - 2) :=
    choose_le_choose_of_add_le (by omega) (by omega)
  have hℱᵢ_ge : (n - 4).choose (k - 3) ≤ #ℱᵢ := by omega
  have hℱⱼ_ge : (n - 4).choose (k - 3) ≤ #ℱⱼ := by omega
  have hsum_ij := card_only_fst_add_only_snd_le hk h2k hij hsz hinter hℱᵢ_ge hℱⱼ_ge
  have hpas_n1 : (n - 1).choose (k - 1) = (n - 2).choose (k - 2) + (n - 2).choose (k - 1) := by
    have hp := Nat.choose_succ_succ (n - 2) (k - 2)
    rwa [Nat.succ_eq_add_one, Nat.succ_eq_add_one,
      show n - 2 + 1 = n - 1 by omega, show k - 2 + 1 = k - 1 by omega] at hp
  have h4le : (n - 4).choose (k - 1) ≤ (n - 2).choose (k - 1) :=
    Nat.choose_le_choose (k - 1) (by omega)
  dsimp only [ℱᵢ, ℱⱼ, ℱᵢⱼ, ℱ₀] at hpart_all
  rw [hsym4]; omega

private lemma card_le_of_diversity_gt_fin {n k : ℕ} (hk : 3 ≤ k) (h2k : 2 * k < n)
    {ℱ : Finset (Finset (Fin n))} (hsz : (ℱ : Set (Finset (Fin n))).Sized k)
    (hinter : (ℱ : Set (Finset (Fin n))).Intersecting)
    (hdiv_gt : (n - 3).choose (k - 2) < ℱ.diversity) :
    #ℱ ≤ (n - 1).choose (k - 1) + (n - 4).choose (n - k - 1) - (n - 4).choose (k - 1) := by
  set w := familyCoordSum ℱ
  have hw : familyCoordSum ℱ = w := rfl
  clear_value w
  induction w using Nat.strong_induction_on generalizing ℱ with
  | ind w ih =>
    by_cases hlc : IsLeftCompressed ℱ
    · exact card_le_of_diversity_gt_leftCompressed hk h2k hsz hinter hlc hdiv_gt
    · rw [not_isLeftCompressed_iff_exists_coordShift_lt] at hlc
      obtain ⟨i, j, hij, hlt_sum⟩ := hlc
      let ℱ' := coordShift i j ℱ
      by_cases hdiv' : (n - 3).choose (k - 2) < ℱ'.diversity
      · have hcard_sh := ih _ (hw ▸ hlt_sum) hsz.coordShift (hinter.coordShift hij.ne) hdiv' rfl
        rwa [card_coordShift] at hcard_sh
      · have hdiv_le' : ℱ'.diversity ≤ (n - 3).choose (k - 2) := Nat.le_of_not_gt hdiv'
        by_cases hlow3 : (n - 4).choose (n - k - 1) ≤ ℱ'.diversity
        · have hsub4 : (n : ℝ) - 3 - 1 = ((n - 4 : ℕ) : ℝ) := by
            rw [Nat.cast_sub (by omega : 4 ≤ n)]; norm_num; ring
          have hlow_real : Ring.choose ((n : ℝ) - 3 - 1) (n - k - 1) ≤ (ℱ'.diversity : ℝ) := by
            rw [hsub4, Ring.choose_natCast]
            exact_mod_cast hlow3
          have hbound3 := diversity_low_case hk h2k (u := 3) le_rfl (by exact_mod_cast hk)
            hsz.coordShift (hinter.coordShift hij.ne) hlow_real hdiv_le'
          rw [card_coordShift, hsub4, Ring.choose_natCast, Ring.choose_natCast] at hbound3
          have h4le : (n - 4).choose (k - 1) ≤
              (n - 1).choose (k - 1) + (n - 4).choose (n - k - 1) :=
            (Nat.choose_le_choose (k - 1) (by omega : n - 4 ≤ n - 1)).trans (Nat.le_add_right _ _)
          have hcast : (#ℱ : ℝ) ≤ (((n - 1).choose (k - 1) + (n - 4).choose (n - k - 1) -
              (n - 4).choose (k - 1) : ℕ) : ℝ) := by
            rw [Nat.cast_sub h4le, Nat.cast_add]; exact hbound3
          exact_mod_cast hcast
        · exact card_le_of_coordShift_diversity_lt hk h2k hij.ne hsz hinter hdiv_gt
            (Nat.lt_of_not_ge hlow3)

private lemma card_le_of_diversity_ge_fin :
    ∀ n k : ℕ, 3 ≤ k → 2 * k < n → ∀ u : ℝ, 3 ≤ u → u ≤ k →
      ∀ ℱ : Finset (Finset (Fin n)), (ℱ : Set (Finset (Fin n))).Sized k →
        (ℱ : Set (Finset (Fin n))).Intersecting →
        Ring.choose ((n : ℝ) - u - 1) (n - k - 1) ≤ (ℱ.diversity : ℝ) →
        (#ℱ : ℝ) ≤ ((n - 1).choose (k - 1) : ℝ) +
          Ring.choose ((n : ℝ) - u - 1) (n - k - 1) -
          Ring.choose ((n : ℝ) - u - 1) (k - 1) := by
  intro n k hk h2k u hu3 huk ℱ hsz hinter hdiv
  by_cases hlow : ℱ.diversity ≤ (n - 3).choose (k - 2)
  · exact diversity_low_case hk h2k hu3 huk hsz hinter hdiv hlow
  · have hcard_rhs : (((n - 1).choose (k - 1) + (n - 4).choose (n - k - 1) -
        (n - 4).choose (k - 1) : ℕ) : ℝ) ≤
        ((n - 1).choose (k - 1) : ℝ) + Ring.choose ((n : ℝ) - u - 1) (n - k - 1) -
          Ring.choose ((n : ℝ) - u - 1) (k - 1) := by
      have h4le : (n - 4).choose (k - 1) ≤ (n - 1).choose (k - 1) + (n - 4).choose (n - k - 1) :=
        (Nat.choose_le_choose (k - 1) (by omega : n - 4 ≤ n - 1)).trans (Nat.le_add_right _ _)
      rw [Nat.cast_sub h4le, Nat.cast_add]
      linarith [diversity_rhs_three_le hk h2k hu3 huk]
    exact (Nat.cast_le.mpr (card_le_of_diversity_gt_fin hk h2k hsz hinter
      (Nat.lt_of_not_ge hlow))).trans hcard_rhs

section DiversityPublic

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- **Frankl–Kupavskii–Zakharov diversity theorem**: for `2 * k < Fintype.card α` and
a real threshold `3 ≤ u ≤ k`, any `k`-uniform intersecting family `ℱ : Finset (Finset α)` with
`Ring.choose (Fintype.card α - u - 1) (Fintype.card α - k - 1) ≤ ℱ.diversity` satisfies
`#ℱ ≤ (Fintype.card α - 1).choose (k - 1) +`
`Ring.choose (Fintype.card α - u - 1) (Fintype.card α - k - 1) -`
`Ring.choose (Fintype.card α - u - 1) (k - 1)`. -/
theorem card_le_of_diversity_ge {k : ℕ} (h2k : 2 * k < Fintype.card α)
    {u : ℝ} (hu3 : 3 ≤ u) (huk : u ≤ k) {ℱ : Finset (Finset α)}
    (hsz : (ℱ : Set (Finset α)).Sized k) (hinter : (ℱ : Set (Finset α)).Intersecting)
    (hdiv : Ring.choose ((Fintype.card α : ℝ) - u - 1) (Fintype.card α - k - 1) ≤
      (ℱ.diversity : ℝ)) :
    (#ℱ : ℝ) ≤ ((Fintype.card α - 1).choose (k - 1) : ℝ) +
      Ring.choose ((Fintype.card α : ℝ) - u - 1) (Fintype.card α - k - 1) -
      Ring.choose ((Fintype.card α : ℝ) - u - 1) (k - 1) := by
  have hk3 : 3 ≤ k := by exact_mod_cast hu3.trans huk
  set n := Fintype.card α
  let e : α ≃ Fin n := Fintype.equivFin α
  set ℱ' : Finset (Finset (Fin n)) := ℱ.map e.finsetCongr.toEmbedding
  have hℱ'_sz : (ℱ' : Set (Finset (Fin n))).Sized k := fun F' hF' ↦ by
    obtain ⟨F, hF, rfl⟩ := mem_map.mp hF'; simpa [Equiv.finsetCongr_apply] using hsz hF
  have hℱ'_int : (ℱ' : Set (Finset (Fin n))).Intersecting := fun F₁ hF₁ F₂ hF₂ hdisj ↦ by
    obtain ⟨A, hA, rfl⟩ := mem_map.mp hF₁; obtain ⟨B, hB, rfl⟩ := mem_map.mp hF₂
    simp only [Equiv.coe_toEmbedding, Equiv.finsetCongr_apply, disjoint_map] at hdisj
    exact hinter hA hB hdisj
  have hmax_eq : ℱ'.maxDegreeAt 1 = ℱ.maxDegreeAt 1 := by
    refine le_antisymm ?_ ?_
    · rw [maxDegreeAt_le_iff]; intro X' hX'
      obtain ⟨x', rfl⟩ := card_eq_one.mp hX'
      have heq : #(ℱ'.starAt {x'}) = #(ℱ.starAt {e.symm x'}) := by
        simp only [starAt_def, singleton_subset_iff]
        refine card_bij (fun F' _ ↦ F'.map e.symm.toEmbedding)
          (fun F' hF' ↦ by
            obtain ⟨hF'mem, hx'⟩ := mem_filter.mp hF'
            obtain ⟨F, hF, rfl⟩ := mem_map.mp hF'mem
            have hF_eq : (e.finsetCongr.toEmbedding F).map e.symm.toEmbedding = F := by
              ext a; simp [Equiv.finsetCongr_apply]
            have hx_mem : e.symm x' ∈ (e.finsetCongr.toEmbedding F).map e.symm.toEmbedding :=
              mem_map_of_mem e.symm.toEmbedding hx'
            rw [hF_eq] at hx_mem ⊢
            exact mem_filter.mpr ⟨hF, hx_mem⟩)
          (fun A₁ _ A₂ _ h ↦ by
            ext x; have := congrArg (e.symm x ∈ ·) h
            simpa using this)
          (fun F hF ↦ by
            obtain ⟨hFmem, hx⟩ := mem_filter.mp hF
            refine ⟨e.finsetCongr.toEmbedding F, mem_filter.mpr
              ⟨mem_map_of_mem _ hFmem, ?_⟩, ?_⟩
            · simpa [Equiv.finsetCongr_apply] using hx
            · ext a; simp [Equiv.finsetCongr_apply])
      rw [heq]; exact card_starAt_le_maxDegreeAt ℱ (card_singleton _)
    · rw [maxDegreeAt_le_iff]; intro X hX
      obtain ⟨x, rfl⟩ := card_eq_one.mp hX
      have heq : #(ℱ.starAt {x}) = #(ℱ'.starAt {e x}) := by
        simp only [starAt_def, singleton_subset_iff]
        refine card_bij (fun F _ ↦ e.finsetCongr.toEmbedding F)
          (fun F hF ↦ by
            obtain ⟨hFmem, hx⟩ := mem_filter.mp hF
            refine mem_filter.mpr ⟨mem_map_of_mem _ hFmem, ?_⟩
            simpa [Equiv.finsetCongr_apply] using hx)
          (fun A₁ _ A₂ _ h ↦ by
            ext a; have := congrArg (e a ∈ ·) h; simpa [Equiv.finsetCongr_apply] using this)
          (fun F' hF' ↦ by
            obtain ⟨hF'mem, hx'⟩ := mem_filter.mp hF'
            obtain ⟨F, hF, rfl⟩ := mem_map.mp hF'mem
            refine ⟨F, mem_filter.mpr ⟨hF, ?_⟩, rfl⟩
            simpa [Equiv.finsetCongr_apply] using hx')
      rw [heq]; exact card_starAt_le_maxDegreeAt ℱ' (card_singleton _)
  have hdiv_eq : ℱ'.diversity = ℱ.diversity := by
    rw [diversity_def, diversity_def, card_map, hmax_eq]
  have hbound := card_le_of_diversity_ge_fin n k hk3 h2k u hu3 huk ℱ' hℱ'_sz hℱ'_int
    (hdiv_eq ▸ hdiv)
  rwa [card_map] at hbound

/-- Integer-threshold corollary of `Finset.card_le_of_diversity_ge` in `ℕ`. -/
theorem card_le_of_diversity_ge_nat {k u : ℕ} (hu : 3 ≤ u) (huk : u ≤ k)
    (h2k : 2 * k < Fintype.card α) {ℱ : Finset (Finset α)}
    (hsz : (ℱ : Set (Finset α)).Sized k) (hinter : (ℱ : Set (Finset α)).Intersecting)
    (hdiv : (Fintype.card α - u - 1).choose (Fintype.card α - k - 1) ≤ ℱ.diversity) :
    #ℱ ≤ (Fintype.card α - 1).choose (k - 1) +
      (Fintype.card α - u - 1).choose (Fintype.card α - k - 1) -
      (Fintype.card α - u - 1).choose (k - 1) := by
  have hcast_u : (Fintype.card α : ℝ) - (u : ℝ) - 1 =
      ((Fintype.card α - u - 1 : ℕ) : ℝ) := (nat_sub_sub_cast (by omega)).symm
  have hdivR : Ring.choose ((Fintype.card α : ℝ) - (u : ℝ) - 1) (Fintype.card α - k - 1) ≤
      (ℱ.diversity : ℝ) := by
    rw [hcast_u, Ring.choose_natCast]; exact_mod_cast hdiv
  have hR := card_le_of_diversity_ge h2k (by exact_mod_cast hu) (by exact_mod_cast huk)
    hsz hinter hdivR
  rw [hcast_u, Ring.choose_natCast, Ring.choose_natCast] at hR
  have hle : (Fintype.card α - u - 1).choose (k - 1) ≤
      (Fintype.card α - 1).choose (k - 1) +
        (Fintype.card α - u - 1).choose (Fintype.card α - k - 1) :=
    (Nat.choose_le_choose (k - 1) (by omega)).trans (Nat.le_add_right _ _)
  have hnat : (#ℱ : ℝ) ≤ (((Fintype.card α - 1).choose (k - 1) +
      (Fintype.card α - u - 1).choose (Fintype.card α - k - 1) -
      (Fintype.card α - u - 1).choose (k - 1) : ℕ) : ℝ) := by
    rw [Nat.cast_sub hle, Nat.cast_add]; exact hR
  exact_mod_cast hnat

/-- `[Nontrivial]` extremal attainment witness for the Frankl–Kupavskii–Zakharov bound on `Fin 7`
(`k = 3`, `u = 3`): `hiltonMilnerFamily 0 {1, 2, 3}` is `3`-uniform, intersecting, has diversity
`1 = (7 - 3 - 1).choose (7 - 3 - 1)`, and attains
`#ℱ = 13 = 6.choose 2 + 3.choose 3 - 3.choose 2`. -/
theorem exists_diversity_extremal_fin_seven :
    ∃ ℱ : Finset (Finset (Fin 7)),
      Nontrivial (Fin 7) ∧ (ℱ : Set (Finset (Fin 7))).Sized 3 ∧
      (ℱ : Set (Finset (Fin 7))).Intersecting ∧
      ℱ.diversity = (7 - 3 - 1).choose (7 - 3 - 1) ∧
      #ℱ = (7 - 1).choose (3 - 1) + (7 - 3 - 1).choose (7 - 3 - 1) -
        (7 - 3 - 1).choose (3 - 1) := by
  let E : Finset (Fin 7) := {1, 2, 3}
  let ℱ := hiltonMilnerFamily (0 : Fin 7) E
  have hx₀ : (0 : Fin 7) ∉ E := by decide
  have hE : #E = 3 := by decide
  have hc := card_hiltonMilnerFamily (x₀ := (0 : Fin 7)) (by omega : 1 ≤ #E) hx₀
  rw [hE, Fintype.card_fin] at hc
  have hc13 : #ℱ = 13 := by
    change #ℱ = Nat.choose 6 2 - Nat.choose 3 2 + 1 at hc
    have : Nat.choose 6 2 - Nat.choose 3 2 + 1 = 13 := by decide
    omega
  have hmax : ℱ.maxDegreeAt 1 = 12 := by
    refine le_antisymm ?_ ?_
    · rw [maxDegreeAt_le_iff]; intro X hX
      obtain ⟨x, rfl⟩ := card_eq_one.mp hX
      by_cases hx0 : x = 0
      · subst hx0
        have hsub : ℱ.starAt {0} ⊆ ℱ.erase E := fun A hA ↦ by
          rw [mem_starAt, singleton_subset_iff] at hA
          exact mem_erase.mpr ⟨fun h ↦ hx₀ (h ▸ hA.2), hA.1⟩
        have hnotE : E ∈ ℱ := self_mem_hiltonMilnerFamily 0 E
        have hle := (card_le_card hsub).trans_eq (card_erase_of_mem hnotE)
        omega
      · have hsub : ℱ.starAt {x} ⊆ {A ∈ (univ : Finset (Fin 7)).powersetCard 3 |
            (0 : Fin 7) ∈ A ∧ x ∈ A} ∪ {E} := by
          intro A hA
          rw [mem_starAt, singleton_subset_iff] at hA
          rcases mem_hiltonMilnerFamily.mp hA.1 with rfl | ⟨hcard, h0, _⟩
          · exact mem_union_right _ (mem_singleton_self E)
          · exact mem_union_left _
              (mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ A, hE ▸ hcard⟩, h0, hA.2⟩)
        have h11 : #{A ∈ (univ : Finset (Fin 7)).powersetCard 3 |
            (0 : Fin 7) ∈ A ∧ x ∈ A} ≤ 5 := by
          fin_cases x
          · exact absurd rfl hx0
          all_goals decide
        exact (card_le_card hsub).trans ((card_union_le _ _).trans (by rw [card_singleton]; omega))
    · have h12 : #((ℱ.filter fun A ↦ (0 : Fin 7) ∈ A)) = 12 := by
        have hpart :=
          card_filter_add_card_filter_not (s := ℱ) (fun A : Finset (Fin 7) ↦ (0 : Fin 7) ∈ A)
        have hnot0 : {A ∈ ℱ | (0 : Fin 7) ∉ A} = {E} := by
          ext A; simp only [mem_filter, mem_singleton, ℱ, mem_hiltonMilnerFamily]
          constructor
          · rintro ⟨rfl | ⟨_, h0, _⟩, hnot⟩
            · rfl
            · exact absurd h0 hnot
          · rintro rfl; exact ⟨Or.inl rfl, hx₀⟩
        rw [hnot0, card_singleton] at hpart; omega
      have hstar : ℱ.starAt {0} = ℱ.filter fun A ↦ (0 : Fin 7) ∈ A := by
        ext A; simp [starAt_def, singleton_subset_iff]
      rw [← hstar] at h12
      exact h12 ▸ card_starAt_le_maxDegreeAt ℱ (card_singleton 0)
  refine ⟨ℱ, inferInstance, hE ▸ sized_hiltonMilnerFamily 0 E,
    intersecting_hiltonMilnerFamily (by omega : 1 ≤ #E), ?_, ?_⟩
  · rw [diversity_def, hc13, hmax]; decide
  · rw [hc13]; decide

/-- `[Nontrivial]` hypothesis-sharpness counterexample on `Fin 6` (`k = 4`, `u = 3`, where
`2 * k < n` fails): `(univ : Finset (Fin 6)).powersetCard 4` is `4`-uniform, intersecting,
satisfies `diversity = 5 ≥ (6 - 3 - 1).choose (6 - 4 - 1) = 2`, yet has cardinality `15 > 12`. -/
theorem exists_diversity_counterexample_fin_six :
    let ℱ : Finset (Finset (Fin 6)) := (univ : Finset (Fin 6)).powersetCard 4
    Nontrivial (Fin 6) ∧ (ℱ : Set (Finset (Fin 6))).Sized 4 ∧
      (ℱ : Set (Finset (Fin 6))).Intersecting ∧
      (6 - 3 - 1).choose (6 - 4 - 1) ≤ ℱ.diversity ∧
      (6 - 1).choose (4 - 1) + (6 - 3 - 1).choose (6 - 4 - 1) -
        (6 - 3 - 1).choose (4 - 1) < #ℱ := by
  let ℱ : Finset (Finset (Fin 6)) := (univ : Finset (Fin 6)).powersetCard 4
  have hint : (ℱ : Set (Finset (Fin 6))).Intersecting := fun A hA B hB hdisj ↦ by
    have hAB : #(A ∪ B) ≤ 6 := (card_le_univ (A ∪ B)).trans_eq (Fintype.card_fin 6)
    rw [card_union_of_disjoint hdisj, (mem_powersetCard.mp (mem_coe.mp hA)).2,
      (mem_powersetCard.mp (mem_coe.mp hB)).2] at hAB
    omega
  have hmax : ℱ.maxDegreeAt 1 = 10 := by
    refine le_antisymm ?_ ?_
    · rw [maxDegreeAt_le_iff]; intro X hX
      obtain ⟨x, rfl⟩ := card_eq_one.mp hX; fin_cases x <;> decide
    · have h10 : #(ℱ.starAt {0}) = 10 := by decide
      exact h10 ▸ card_starAt_le_maxDegreeAt ℱ (card_singleton (0 : Fin 6))
  have hdiv : ℱ.diversity = 5 := by
    have hcard : #ℱ = 15 := by decide
    rw [diversity_def, hcard, hmax]
  refine ⟨inferInstance, Set.sized_powersetCard univ 4, hint, ?_, by decide⟩
  rw [hdiv]; decide

end DiversityPublic

end DiversityTheorem

end Finset

end
