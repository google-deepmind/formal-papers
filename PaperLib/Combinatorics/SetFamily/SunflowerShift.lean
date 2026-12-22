module

public import PaperLib.Combinatorics.SetFamily.Sunflower
public import PaperLib.Combinatorics.SetFamily.UpwardShift

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Coordinate Shifting on Matching and Sunflower Numbers, and Frankl's Lexicographic Sweep

This module studies elementary `(i, j)`-coordinate shifting (`Finset.coordShift`) on the matching
number (`Finset.setMatchingNum`) and proper sunflower number (`Finset.sunflowerNum`), together with
Frankl's single-pass lexicographic left-compression sweep (`Finset.lexShiftSweep`) on `Fin n`:

1. **Matching number monotonicity under `(i, j)`-coordinate shifting**:
   from any set matching `M' ⊆ coordShift i j ℱ`, unshifting the at-most-one member `B₁ ∈ M' \ ℱ`
   (and shifting the at-most-one member `B₂ ∈ M'.erase B₁` containing `j`) yields a matching
   `M ⊆ ℱ` with `#M = #M'`, proving `setMatchingNum (coordShift i j ℱ) ≤ setMatchingNum ℱ`.
2. **Sunflower number bound under `(i, j)`-coordinate shifting**:
   splitting a proper sunflower `𝒮 ⊆ coordShift i j ℱ` into `𝒮 ∩ ℱ` and `𝒮 \ ℱ` and unshifting
   `S ↦ insert j (S.erase i)` establishes `sunflowerNum (coordShift i j ℱ) ≤ 2 * sunflowerNum ℱ`.
3. **Frankl's lexicographic single-pass compression sweep (`Finset.lexShiftSweep`)**:
   folding `coordShift` once along `Finset.lexShiftPairs n` (length `n.choose 2`) produces a
   left-compressed and coordinatewise shifted family `(lexShiftSweep ℱ).IsLeftCompressed` (Frankl,
   1987), with `lexShiftSweep ℱ = ℱ ↔ ℱ.IsLeftCompressed` and idempotence.
4. **Concrete `[Nontrivial]` witnesses**:
   explicit families on `Fin 3`, `Fin 4`, and `Fin 6` demonstrating multi-step single-pass
   compression, strict decrease of `setMatchingNum` (`2 → 1`), strict increase of `sunflowerNum`
   (`2 → 3`), and exact sharpness `sunflowerNum (coordShift 0 1 𝒢) = 2 * sunflowerNum 𝒢`.

## Main declarations

- `Finset.exists_isSetMatching_card_eq_of_coordShift`, `Finset.setMatchingNum_coordShift_le`,
  `Finset.IsCoordShiftReachable.setMatchingNum_le`,
  `Finset.exists_isLeftCompressed_sized_setMatchingNum_le`.
- `Finset.sunflowerNum_coordShift_le`.
- `Finset.lexShiftPairs`, `Finset.lexShiftPairs_def`, `Finset.lexShiftPairs_zero`,
  `Finset.lexShiftPairs_one`, `Finset.mem_lexShiftPairs`, `Finset.lt_of_mem_lexShiftPairs`,
  `Finset.nodup_lexShiftPairs`, `Finset.length_lexShiftPairs`.
- `Finset.lexShiftSweep`, `Finset.lexShiftSweep_def`, `Finset.isCoordShiftReachable_lexShiftSweep`,
  `Finset.lexShiftSweep_empty`, `Finset.card_lexShiftSweep`, `Finset.sum_card_lexShiftSweep`,
  `Set.Sized.lexShiftSweep`, `Set.IsTIntersecting.lexShiftSweep`, `Set.Intersecting.lexShiftSweep`,
  `Finset.familyCoordSum_lexShiftSweep_le`, `Finset.setMatchingNum_lexShiftSweep_le`,
  `Finset.sunflowerNum_lexShiftSweep_le`, `Finset.isLeftCompressed_lexShiftSweep`,
  `Finset.isCoordShifted_lexShiftSweep`, `Finset.lexShiftSweep_eq_self_iff_isLeftCompressed`,
  `Finset.lexShiftSweep_idem`.
- `Finset.exists_nontrivial_lexShiftSweep_witness_fin_three`,
  `Finset.exists_nontrivial_matching_and_sunflower_shift_witness_fin_four`,
  `Finset.exists_nontrivial_sunflowerNum_coordShift_sharp_fin_six`.

## References

* Tapas Kumar Mishra, *Erdős Rado Sunflower Theorem for Shifted Families*, arXiv:2606.02667
  (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Finset

open PaperLib PaperLib.Finset

/-! ### 1. Matching Number Monotonicity Under Coordinate Shifting -/

section MatchingCoordShift
variable {α : Type*} [DecidableEq α]

private lemma isSetMatching_insert_of_disjoint {A : Finset α} {M ℱ : Finset (Finset α)}
    (hA : A ∈ ℱ) (hM : IsSetMatching M ℱ) (hdisj : ∀ B ∈ M, Disjoint A B) :
    IsSetMatching (insert A M) ℱ := by
  rw [isSetMatching_iff] at hM ⊢
  refine ⟨insert_subset hA hM.1, fun X hX Y hY hXY ↦ ?_⟩
  rcases mem_insert.mp hX with rfl | hXM
  · exact (mem_insert.mp hY).elim (fun h ↦ (hXY h.symm).elim) (hdisj Y)
  · exact (mem_insert.mp hY).elim (fun h ↦ h ▸ (hdisj X hXM).symm) (hM.2 X hXM Y · hXY)

/-- Every set matching `M'` in `coordShift i j ℱ` admits a set matching `M` in `ℱ` of equal
cardinality `#M = #M'`. -/
theorem exists_isSetMatching_card_eq_of_coordShift (i j : α) {M' ℱ : Finset (Finset α)}
    (hM' : IsSetMatching M' (coordShift i j ℱ)) :
    ∃ M : Finset (Finset α), IsSetMatching M ℱ ∧ #M = #M' := by
  by_cases hij : i = j
  · subst hij; rw [coordShift_self] at hM'; exact ⟨M', hM', rfl⟩
  · obtain ⟨hM'sub, hM'disj⟩ := isSetMatching_iff.mp hM'
    by_cases hall : ∀ B ∈ M', B ∈ ℱ
    · exact ⟨M', isSetMatching_iff.mpr ⟨hall, hM'disj⟩, rfl⟩
    · push Not at hall
      obtain ⟨B₁, hB₁M', hB₁not⟩ := hall
      rcases mem_coordShift.mp (hM'sub hB₁M') with ⟨hB₁in, _⟩ | ⟨_, hiB₁, _, hA₁ℱ⟩
      · exact (hB₁not hB₁in).elim
      let A₁ : Finset α := insert j (B₁.erase i)
      have hjA₁ : j ∈ A₁ := mem_insert_self j (B₁.erase i)
      have her₁ : ∀ B ∈ M'.erase B₁, i ∉ B ∧ B ∈ ℱ ∧ Disjoint B₁ B := fun B hB ↦ by
        obtain ⟨hBne₁, hBM'⟩ := mem_erase.mp hB
        have hdisj₁ : Disjoint B₁ B := hM'disj B₁ hB₁M' B hBM' hBne₁.symm
        have hiB : i ∉ B := disjoint_left.mp hdisj₁ hiB₁
        rcases mem_coordShift.mp (hM'sub hBM') with ⟨hBin, _⟩ | ⟨_, hiB', _⟩
        · exact ⟨hiB, hBin, hdisj₁⟩
        · exact (hiB hiB').elim
      by_cases hj_ex : ∃ B₂ ∈ M'.erase B₁, j ∈ B₂
      · obtain ⟨B₂, hB₂er, hjB₂⟩ := hj_ex
        obtain ⟨hiB₂, hB₂ℱ, hdisj₁₂⟩ := her₁ B₂ hB₂er
        have hB₂M' : B₂ ∈ M' := mem_of_mem_erase hB₂er
        have hC₂ℱ : insert i (B₂.erase j) ∈ ℱ := by
          rcases mem_coordShift.mp (hM'sub hB₂M') with ⟨_, hfix⟩ | ⟨hnot, _⟩
          · exact hfix hiB₂ hjB₂
          · exact (hnot hB₂ℱ).elim
        let C₂ : Finset α := insert i (B₂.erase j)
        have hiC₂ : i ∈ C₂ := mem_insert_self i (B₂.erase j)
        have hjC₂ : j ∉ C₂ := fun hm ↦ (mem_insert.mp hm).elim (Ne.symm hij) (notMem_erase j B₂)
        let R : Finset (Finset α) := (M'.erase B₁).erase B₂
        have hR_prop : ∀ B ∈ R, i ∉ B ∧ j ∉ B ∧ B ∈ ℱ ∧ Disjoint B₁ B ∧ Disjoint B₂ B := by
          intro B hB
          obtain ⟨hBne₂, hBer₁⟩ := mem_erase.mp hB
          obtain ⟨hiB, hBℱ, hdisj₁⟩ := her₁ B hBer₁
          have hdisj₂ : Disjoint B₂ B :=
            hM'disj B₂ hB₂M' B (mem_of_mem_erase hBer₁) hBne₂.symm
          exact ⟨hiB, disjoint_left.mp hdisj₂ hjB₂, hBℱ, hdisj₁, hdisj₂⟩
        have hR_match : IsSetMatching R ℱ := isSetMatching_iff.mpr
          ⟨fun B hB ↦ (hR_prop B hB).2.2.1, fun X hX Y hY hXY ↦
            hM'disj X (mem_of_mem_erase (mem_of_mem_erase hX))
              Y (mem_of_mem_erase (mem_of_mem_erase hY)) hXY⟩
        have hC₂_disj_R : ∀ B ∈ R, Disjoint C₂ B := fun B hB ↦
          disjoint_insert_left.mpr ⟨(hR_prop B hB).1, (hR_prop B hB).2.2.2.2.mono_left
            (erase_subset j B₂)⟩
        have hA₁_disj_C₂ : Disjoint A₁ C₂ := by
          refine disjoint_insert_left.mpr ⟨hjC₂, disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_⟩
          rcases mem_insert.mp hx₂ with hxi | hx₂'
          · exact notMem_erase i B₁ (hxi ▸ hx₁)
          · exact disjoint_left.mp hdisj₁₂ (mem_of_mem_erase hx₁) (mem_of_mem_erase hx₂')
        have hA₁_disj_ins : ∀ B ∈ insert C₂ R, Disjoint A₁ B := fun B hB ↦ by
          rcases mem_insert.mp hB with rfl | hBR
          · exact hA₁_disj_C₂
          · exact disjoint_insert_left.mpr
              ⟨(hR_prop B hBR).2.1, (hR_prop B hBR).2.2.2.1.mono_left (erase_subset i B₁)⟩
        have hC₂_notMem_R : C₂ ∉ R := fun hm ↦ (hR_prop C₂ hm).1 hiC₂
        have hA₁_notMem_ins : A₁ ∉ insert C₂ R := fun hm ↦
          (mem_insert.mp hm).elim (fun hEq ↦ hjC₂ (hEq ▸ hjA₁)) fun hAR ↦
            (hR_prop A₁ hAR).2.1 hjA₁
        refine ⟨insert A₁ (insert C₂ R), isSetMatching_insert_of_disjoint hA₁ℱ
          (isSetMatching_insert_of_disjoint hC₂ℱ hR_match hC₂_disj_R) hA₁_disj_ins, ?_⟩
        rw [card_insert_of_notMem hA₁_notMem_ins, card_insert_of_notMem hC₂_notMem_R]
        have hc₂ : #R + 1 = #(M'.erase B₁) := card_erase_add_one hB₂er
        have hc₁ : #(M'.erase B₁) + 1 = #M' := card_erase_add_one hB₁M'
        omega
      · push Not at hj_ex
        let R₁ : Finset (Finset α) := M'.erase B₁
        have hR₁_match : IsSetMatching R₁ ℱ := isSetMatching_iff.mpr
          ⟨fun B hB ↦ (her₁ B hB).2.1,
            fun X hX Y hY hXY ↦ hM'disj X (mem_of_mem_erase hX) Y (mem_of_mem_erase hY) hXY⟩
        have hA₁_disj : ∀ B ∈ R₁, Disjoint A₁ B := fun B hB ↦
          disjoint_insert_left.mpr ⟨hj_ex B hB, (her₁ B hB).2.2.mono_left (erase_subset i B₁)⟩
        have hA₁_notMem : A₁ ∉ R₁ := fun hm ↦ hj_ex A₁ hm hjA₁
        refine ⟨insert A₁ R₁, isSetMatching_insert_of_disjoint hA₁ℱ hR₁_match hA₁_disj, ?_⟩
        rw [card_insert_of_notMem hA₁_notMem, card_erase_add_one hB₁M']

/-- **Matching Number Monotonicity Under Coordinate Shifting**: for any ground type `α` with
decidable equality, any `i, j : α`, and any finite set family `ℱ : Finset (Finset α)`,
`setMatchingNum (coordShift i j ℱ) ≤ setMatchingNum ℱ`. -/
theorem setMatchingNum_coordShift_le (i j : α) (ℱ : Finset (Finset α)) :
    setMatchingNum (coordShift i j ℱ) ≤ setMatchingNum ℱ := by
  rw [setMatchingNum_le_iff]
  intro M' hM'
  obtain ⟨M, hM, hcard⟩ := exists_isSetMatching_card_eq_of_coordShift i j hM'
  exact hcard ▸ le_setMatchingNum_of_isSetMatching hM

end MatchingCoordShift

section MatchingReachable

/-- Any family reachable from `ℱ` via finitely many elementary left-shifts has matching number at
most `setMatchingNum ℱ`. -/
theorem IsCoordShiftReachable.setMatchingNum_le {α : Type*} [LinearOrder α]
    {ℱ ℱ' : Finset (Finset α)} (hreach : IsCoordShiftReachable ℱ ℱ') :
    setMatchingNum ℱ' ≤ setMatchingNum ℱ :=
  hreach.preserve (P := fun 𝒜 ↦ setMatchingNum 𝒜 ≤ setMatchingNum ℱ) le_rfl
    fun _ ih i j _ ↦ (setMatchingNum_coordShift_le i j _).trans ih

/-- On any finite linearly ordered ground type `α`, every `k`-uniform family `ℱ` admits a
left-compressed `k`-uniform family `ℱ'` of equal cardinality `#ℱ' = #ℱ` with
`setMatchingNum ℱ' ≤ setMatchingNum ℱ`. -/
theorem exists_isLeftCompressed_sized_setMatchingNum_le {α : Type*} [LinearOrder α] [Finite α]
    {k : ℕ} {ℱ : Finset (Finset α)} (hsz : (ℱ : Set (Finset α)).Sized k) :
    ∃ ℱ' : Finset (Finset α),
      ℱ'.IsLeftCompressed ∧ (ℱ' : Set (Finset α)).Sized k ∧ #ℱ' = #ℱ ∧
        setMatchingNum ℱ' ≤ setMatchingNum ℱ := by
  obtain ⟨ℱ', hreach, hlc, hcard, _, hsz'⟩ := exists_isCoordShiftReachable_isLeftCompressed ℱ
  exact ⟨ℱ', hlc, hsz' k hsz, hcard, hreach.setMatchingNum_le⟩

end MatchingReachable

/-! ### 2. Sunflower Number Bound Under Coordinate Shifting -/

section SunflowerCoordShift

variable {α : Type*} [DecidableEq α]

/-- **Sunflower Number Bound Under Coordinate Shifting**: for any ground type `α` with decidable
equality, any `i, j : α`, and any finite set family `ℱ : Finset (Finset α)`,
`sunflowerNum (coordShift i j ℱ) ≤ 2 * sunflowerNum ℱ`. -/
theorem sunflowerNum_coordShift_le (i j : α) (ℱ : Finset (Finset α)) :
    sunflowerNum (coordShift i j ℱ) ≤ 2 * sunflowerNum ℱ := by
  by_cases hij : i = j
  · subst hij; rw [coordShift_self]; omega
  · rw [sunflowerNum_le_iff]
    intro 𝒮 h𝒮sub h𝒮prop
    rw [Sunflower.isProperSunflower_def] at h𝒮prop
    obtain ⟨K, hK⟩ := h𝒮prop
    obtain ⟨hKsun, hKpet⟩ := isProperSunflowerWithCore_iff_sdiff_nonempty.mp hK
    let ℬ : Finset (Finset α) := {S ∈ 𝒮 | S ∈ ℱ}
    let 𝒜 : Finset (Finset α) := {S ∈ 𝒮 | S ∉ ℱ}
    have hcard_part : #ℬ + #𝒜 = #𝒮 := card_filter_add_card_filter_not (· ∈ ℱ)
    have hℬ_le : #ℬ ≤ sunflowerNum ℱ :=
      le_sunflowerNum_of_isProperSunflower (fun _ hS ↦ (mem_filter.mp hS).2)
        (by
          rw [Sunflower.isProperSunflower_def]
          exact ⟨K, hK.mono (coe_subset.mpr (filter_subset _ 𝒮))⟩)
    have h𝒜_mem : ∀ S ∈ 𝒜, i ∈ S ∧ j ∉ S ∧ insert j (S.erase i) ∈ ℱ := fun S hS ↦ by
      obtain ⟨hS𝒮, hSnot⟩ := mem_filter.mp hS
      rcases mem_coordShift.mp (h𝒮sub hS𝒮) with ⟨hSin, _⟩ | ⟨_, hiS, hjS, hswap⟩
      · exact (hSnot hSin).elim
      · exact ⟨hiS, hjS, hswap⟩
    have h𝒜_le : #𝒜 ≤ sunflowerNum ℱ := by
      rcases Nat.lt_trichotomy #𝒜 1 with h0 | h1 | h2
      · omega
      · obtain ⟨S₁, hS₁_eq⟩ := card_eq_one.mp h1
        obtain ⟨_, _, hA₁ℱ⟩ := h𝒜_mem S₁ (hS₁_eq ▸ mem_singleton_self S₁)
        have h1_eq : sunflowerNum ({insert j (S₁.erase i)} : Finset (Finset α)) = 1 :=
          sunflowerNum_singleton_of_nonempty ⟨j, mem_insert_self j (S₁.erase i)⟩
        have hmono := sunflowerNum_mono (singleton_subset_iff.mpr hA₁ℱ)
        omega
      · obtain ⟨S₁, hS₁𝒜, S₂, hS₂𝒜, h12⟩ := one_lt_card.mp h2
        have hcap₁₂ : S₁ ∩ S₂ = K :=
          Sunflower.isSunflowerWithCore_iff.mp hKsun (mem_filter.mp hS₁𝒜).1
            (mem_filter.mp hS₂𝒜).1 h12
        have hiK : i ∈ K := hcap₁₂ ▸ mem_inter.mpr ⟨(h𝒜_mem S₁ hS₁𝒜).1, (h𝒜_mem S₂ hS₂𝒜).1⟩
        let φ : Finset α → Finset α := fun S ↦ insert j (S.erase i)
        have hφ_inv : ∀ A ∈ 𝒜, insert i ((φ A).erase j) = A := fun A hA ↦ by
          obtain ⟨hiA, hjA, _⟩ := h𝒜_mem A hA
          dsimp only [φ]
          rw [erase_insert (mt mem_of_mem_erase hjA), insert_erase hiA]
        have hφ_inj : Set.InjOn φ (𝒜 : Set (Finset α)) := fun A₁ hA₁ A₂ hA₂ hEq ↦ by
          rw [← hφ_inv A₁ hA₁, ← hφ_inv A₂ hA₂, hEq]
        have hφ_sub : 𝒜.image φ ⊆ ℱ := image_subset_iff.mpr fun S hS ↦ (h𝒜_mem S hS).2.2
        have hφ_prop : Sunflower.IsProperSunflowerWithCore (insert j (K.erase i))
            ((𝒜.image φ : Finset (Finset α)) : Set (Finset α)) := by
          rw [isProperSunflowerWithCore_iff_sdiff_nonempty]
          refine ⟨Sunflower.isSunflowerWithCore_iff.mpr ?_, fun T hT ↦ ?_⟩
          · rw [coe_image]
            rintro _ ⟨A₁, hA₁, rfl⟩ _ ⟨A₂, hA₂, rfl⟩ hne
            have hcapA : A₁ ∩ A₂ = K := Sunflower.isSunflowerWithCore_iff.mp hKsun
              (mem_filter.mp hA₁).1 (mem_filter.mp hA₂).1 fun h ↦ hne (congrArg φ h)
            change insert j (A₁.erase i) ∩ insert j (A₂.erase i) = insert j (K.erase i)
            rw [← insert_inter_distrib, erase_inter, inter_erase, erase_idem, hcapA]
          · obtain ⟨A, hA𝒜, rfl⟩ := mem_image.mp hT
            obtain ⟨x, hx⟩ := hKpet A (mem_filter.mp hA𝒜).1
            obtain ⟨hxA, hxK⟩ := mem_sdiff.mp hx
            have hxi : x ≠ i := fun h ↦ hxK (h ▸ hiK)
            have hxj : x ≠ j := fun h ↦ (h𝒜_mem A hA𝒜).2.1 (h ▸ hxA)
            refine ⟨x, mem_sdiff.mpr ⟨mem_insert_of_mem (mem_erase.mpr ⟨hxi, hxA⟩), fun hm ↦ ?_⟩⟩
            exact (mem_insert.mp hm).elim hxj fun h ↦ hxK (mem_of_mem_erase h)
        calc #𝒜 = #(𝒜.image φ) := (card_image_of_injOn hφ_inj).symm
          _ ≤ sunflowerNum ℱ :=
              le_sunflowerNum_of_isProperSunflower hφ_sub
                (by rw [Sunflower.isProperSunflower_def]; exact ⟨_, hφ_prop⟩)
    omega

end SunflowerCoordShift

/-! ### 3. Frankl's Lexicographic Single-Pass Compression Sweep -/

section LexShiftSweep

/-- The upper-triangular coordinate pairs `(i, j)` (`i < j`) on `Fin n`, enumerated in strict
lexicographic order. -/
def lexShiftPairs (n : ℕ) : List (Fin n × Fin n) :=
  (List.finRange n).flatMap fun i ↦
    ((List.finRange n).filter fun j ↦ i < j).map fun j ↦ (i, j)

/-- Definitional equality unfolding `Finset.lexShiftPairs`. -/
theorem lexShiftPairs_def (n : ℕ) :
    lexShiftPairs n = (List.finRange n).flatMap fun i ↦
      ((List.finRange n).filter fun j ↦ i < j).map fun j ↦ (i, j) := rfl

@[simp] theorem lexShiftPairs_zero : lexShiftPairs 0 = [] := rfl

@[simp] theorem lexShiftPairs_one : lexShiftPairs 1 = [] := rfl

/-- Membership in `Finset.lexShiftPairs n`: `p ∈ lexShiftPairs n` holds iff `p.1 < p.2`. -/
@[simp, grind =]
theorem mem_lexShiftPairs {n : ℕ} {p : Fin n × Fin n} : p ∈ lexShiftPairs n ↔ p.1 < p.2 := by
  rcases p with ⟨i, j⟩; simp [lexShiftPairs_def, List.mem_finRange]

/-- Every pair in `Finset.lexShiftPairs n` satisfies `p.1 < p.2`. -/
theorem lt_of_mem_lexShiftPairs {n : ℕ} {p : Fin n × Fin n} (hp : p ∈ lexShiftPairs n) :
    p.1 < p.2 := mem_lexShiftPairs.mp hp

private def lexPairLt {n : ℕ} (p q : Fin n × Fin n) : Prop :=
  p.1 < q.1 ∨ p.1 = q.1 ∧ p.2 < q.2

private lemma lexPairLt_irrefl {n : ℕ} (p : Fin n × Fin n) : ¬ lexPairLt p p := by
  rintro (h | ⟨_, h⟩) <;> exact lt_irrefl _ h

private lemma lexPairLt_trans {n : ℕ} {p q r : Fin n × Fin n} (hpq : lexPairLt p q)
    (hqr : lexPairLt q r) : lexPairLt p r := by
  rcases hpq with hpq | ⟨heq₁, hpq⟩ <;> rcases hqr with hqr | ⟨heq₂, hqr⟩
  · exact Or.inl (hpq.trans hqr)
  · exact Or.inl (heq₂ ▸ hpq)
  · exact Or.inl (heq₁.symm ▸ hqr)
  · exact Or.inr ⟨heq₁.trans heq₂, hpq.trans hqr⟩

private lemma lexPairLt_trichotomy {n : ℕ} (p q : Fin n × Fin n) :
    lexPairLt p q ∨ p = q ∨ lexPairLt q p := by
  rcases lt_trichotomy p.1 q.1 with h₁ | heq₁ | h₁
  · exact Or.inl (Or.inl h₁)
  · rcases lt_trichotomy p.2 q.2 with h₂ | heq₂ | h₂
    · exact Or.inl (Or.inr ⟨heq₁, h₂⟩)
    · exact Or.inr (Or.inl (Prod.ext heq₁ heq₂))
    · exact Or.inr (Or.inr (Or.inr ⟨heq₁.symm, h₂⟩))
  · exact Or.inr (Or.inr (Or.inl h₁))

private lemma pairwise_lexPairLt_lexShiftPairs (n : ℕ) : (lexShiftPairs n).Pairwise lexPairLt := by
  rw [lexShiftPairs_def, List.pairwise_flatMap]
  refine ⟨fun i _ ↦ List.pairwise_map.mpr (((List.pairwise_lt_finRange n).filter _).imp
    fun hlt ↦ Or.inr ⟨rfl, hlt⟩), (List.pairwise_lt_finRange n).imp fun hi _ hx _ hy ↦ ?_⟩
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy
  exact Or.inl hi

/-- The schedule `Finset.lexShiftPairs n` contains no duplicate coordinate pairs. -/
theorem nodup_lexShiftPairs (n : ℕ) : (lexShiftPairs n).Nodup :=
  List.Pairwise.imp (R := lexPairLt) (S := (· ≠ ·))
    (fun {p _} h hEq ↦ lexPairLt_irrefl p (hEq ▸ h)) (pairwise_lexPairLt_lexShiftPairs n)

/-- The schedule `Finset.lexShiftPairs n` has length `n.choose 2`. -/
@[simp]
theorem length_lexShiftPairs (n : ℕ) : (lexShiftPairs n).length = n.choose 2 := by
  let U : Finset (Fin n × Fin n) := univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2
  let D : Finset (Fin n × Fin n) := univ.filter fun p : Fin n × Fin n ↦ p.1 = p.2
  let L : Finset (Fin n × Fin n) := univ.filter fun p : Fin n × Fin n ↦ p.2 < p.1
  have hlen : (lexShiftPairs n).length = #U := by
    rw [← List.toFinset_card_of_nodup (nodup_lexShiftPairs n)]
    congr 1; ext p; simp [U]
  have hD : #D = n := by
    have heq : D = (univ : Finset (Fin n)).image fun i ↦ (i, i) := by
      ext ⟨a, b⟩; simp [D, eq_comm]
    rw [heq, card_image_of_injective _ fun a b h ↦ (Prod.mk.inj h).1, card_univ, Fintype.card_fin]
  have hUL : #L = #U := card_nbij' Prod.swap Prod.swap
    (fun p hp ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hp).2⟩)
    (fun p hp ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hp).2⟩)
    (fun _ _ ↦ Prod.swap_swap _) (fun _ _ ↦ Prod.swap_swap _)
  have hdisjUD : Disjoint U D := disjoint_left.mpr fun p hU hD' ↦
    (mem_filter.mp hU).2.ne (mem_filter.mp hD').2
  have hdisjUDL : Disjoint (U ∪ D) L := disjoint_left.mpr fun p hUD hL ↦
    (mem_union.mp hUD).elim (fun hU ↦ lt_asymm (mem_filter.mp hU).2 (mem_filter.mp hL).2)
      fun hD' ↦ (mem_filter.mp hL).2.ne' (mem_filter.mp hD').2
  have huniv : (U ∪ D) ∪ L = (univ : Finset (Fin n × Fin n)) := by
    ext p; simp only [U, D, L, mem_union, mem_filter, mem_univ, true_and, iff_true]
    rcases lt_trichotomy p.1 p.2 with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  have hsum : (#U + #D) + #L = n * n := by
    rw [← card_union_of_disjoint hdisjUD, ← card_union_of_disjoint hdisjUDL, huniv, card_univ,
      Fintype.card_prod, Fintype.card_fin]
  rw [hD, hUL] at hsum
  have hc2 : n.choose 2 = n * (n - 1) / 2 := Nat.choose_two_right n
  have hmul_even : 2 * (n * (n - 1) / 2) = n * (n - 1) := by
    rcases n with _ | m
    · simp
    · simpa [Nat.mul_comm] using Nat.two_mul_div_two_of_even (Nat.even_mul_pred_self (m + 1))
  rw [hlen, hc2]
  rcases n with _ | m
  · omega
  · have hprod : (m + 1) * (m + 1 - 1) + (m + 1) = (m + 1) * (m + 1) := by simp [Nat.mul_add]
    omega

/-- **Frankl's Lexicographic Compression Sweep**: single-pass left-to-right fold of elementary
coordinate shifts `coordShift p.1 p.2` along `Finset.lexShiftPairs n`. -/
def lexShiftSweep {n : ℕ} (ℱ : Finset (Finset (Fin n))) : Finset (Finset (Fin n)) :=
  (lexShiftPairs n).foldl (fun 𝒜 p ↦ coordShift p.1 p.2 𝒜) ℱ

/-- Definitional equality unfolding `Finset.lexShiftSweep`. -/
theorem lexShiftSweep_def {n : ℕ} (ℱ : Finset (Finset (Fin n))) :
    lexShiftSweep ℱ = (lexShiftPairs n).foldl (fun 𝒜 p ↦ coordShift p.1 p.2 𝒜) ℱ := rfl

private lemma isCoordShiftReachable_foldl {n : ℕ} (L : List (Fin n × Fin n))
    (hL : ∀ p ∈ L, p.1 < p.2) (𝒜 : Finset (Finset (Fin n))) :
    IsCoordShiftReachable 𝒜 (L.foldl (fun ℬ p ↦ coordShift p.1 p.2 ℬ) 𝒜) := by
  induction L generalizing 𝒜 with
  | nil => exact isCoordShiftReachable_refl 𝒜
  | cons p tl ih =>
    exact (isCoordShiftReachable_step (hL p List.mem_cons_self) 𝒜).trans
      (ih (fun q hq ↦ hL q (List.mem_cons_of_mem p hq)) _)

/-- For every family `ℱ` on `Fin n`, `lexShiftSweep ℱ` is reachable from `ℱ` via finitely many
elementary left-shifts. -/
theorem isCoordShiftReachable_lexShiftSweep {n : ℕ} (ℱ : Finset (Finset (Fin n))) :
    IsCoordShiftReachable ℱ (lexShiftSweep ℱ) :=
  lexShiftSweep_def ℱ ▸
    isCoordShiftReachable_foldl (lexShiftPairs n) (fun _ ↦ lt_of_mem_lexShiftPairs) ℱ

@[simp] theorem lexShiftSweep_empty (n : ℕ) : lexShiftSweep (∅ : Finset (Finset (Fin n))) = ∅ := by
  rw [← card_eq_zero, (isCoordShiftReachable_lexShiftSweep ∅).card_eq, card_empty]

@[simp] theorem card_lexShiftSweep {n : ℕ} (ℱ : Finset (Finset (Fin n))) :
    #(lexShiftSweep ℱ) = #ℱ := (isCoordShiftReachable_lexShiftSweep ℱ).card_eq

@[simp] theorem sum_card_lexShiftSweep {n : ℕ} (ℱ : Finset (Finset (Fin n))) :
    ∑ A ∈ lexShiftSweep ℱ, #A = ∑ A ∈ ℱ, #A := (isCoordShiftReachable_lexShiftSweep ℱ).sum_card_eq

/-- Frankl's lexicographic sweep preserves `Set.Sized r`. -/
theorem _root_.Set.Sized.lexShiftSweep {n r : ℕ} {ℱ : Finset (Finset (Fin n))}
    (hsz : (ℱ : Set (Finset (Fin n))).Sized r) :
    (Finset.lexShiftSweep ℱ : Set (Finset (Fin n))).Sized r :=
  (isCoordShiftReachable_lexShiftSweep ℱ).sized hsz

/-- Frankl's lexicographic sweep preserves `Set.IsTIntersecting t`. -/
theorem _root_.Set.IsTIntersecting.lexShiftSweep {n t : ℕ} {ℱ : Finset (Finset (Fin n))}
    (ht : (ℱ : Set (Finset (Fin n))).IsTIntersecting t) :
    (Finset.lexShiftSweep ℱ : Set (Finset (Fin n))).IsTIntersecting t :=
  (isCoordShiftReachable_lexShiftSweep ℱ).preserve
    (P := fun 𝒜 ↦ (𝒜 : Set (Finset (Fin n))).IsTIntersecting t) ht
    fun _ ih _ _ hij ↦ Set.IsTIntersecting.coordShift hij.ne ih

/-- Frankl's lexicographic sweep preserves `Set.Intersecting`. -/
theorem _root_.Set.Intersecting.lexShiftSweep {n : ℕ} {ℱ : Finset (Finset (Fin n))}
    (hint : (ℱ : Set (Finset (Fin n))).Intersecting) :
    (Finset.lexShiftSweep ℱ : Set (Finset (Fin n))).Intersecting :=
  (isCoordShiftReachable_lexShiftSweep ℱ).preserve
    (P := fun 𝒜 ↦ (𝒜 : Set (Finset (Fin n))).Intersecting) hint
    fun _ ih _ _ hij ↦ Set.Intersecting.coordShift hij.ne ih

/-- Frankl's lexicographic sweep does not increase total coordinate sum `familyCoordSum`. -/
theorem familyCoordSum_lexShiftSweep_le {n : ℕ} (ℱ : Finset (Finset (Fin n))) :
    familyCoordSum (lexShiftSweep ℱ) ≤ familyCoordSum ℱ :=
  (isCoordShiftReachable_lexShiftSweep ℱ).preserve
    (P := fun 𝒜 ↦ familyCoordSum 𝒜 ≤ familyCoordSum ℱ) le_rfl
    fun _ ih _ _ hij ↦ (familyCoordSum_coordShift_le hij _).trans ih

/-- Frankl's lexicographic sweep does not increase the matching number `setMatchingNum`. -/
theorem setMatchingNum_lexShiftSweep_le {n : ℕ} (ℱ : Finset (Finset (Fin n))) :
    setMatchingNum (lexShiftSweep ℱ) ≤ setMatchingNum ℱ :=
  (isCoordShiftReachable_lexShiftSweep ℱ).setMatchingNum_le

/-- Iterated sunflower bound across Frankl's lexicographic sweep:
`sunflowerNum (lexShiftSweep ℱ) ≤ 2 ^ n.choose 2 * sunflowerNum ℱ`. -/
theorem sunflowerNum_lexShiftSweep_le {n : ℕ} (ℱ : Finset (Finset (Fin n))) :
    sunflowerNum (lexShiftSweep ℱ) ≤ 2 ^ n.choose 2 * sunflowerNum ℱ := by
  suffices hfold : ∀ (L : List (Fin n × Fin n)) (𝒜 : Finset (Finset (Fin n))),
      sunflowerNum (L.foldl (fun ℬ p ↦ coordShift p.1 p.2 ℬ) 𝒜) ≤ 2 ^ L.length * sunflowerNum 𝒜 by
    rw [lexShiftSweep_def, ← length_lexShiftPairs n]
    exact hfold (lexShiftPairs n) ℱ
  intro L
  induction L with
  | nil => intro 𝒜; simp
  | cons p tl ih =>
    intro 𝒜
    calc sunflowerNum ((p :: tl).foldl (fun ℬ q ↦ coordShift q.1 q.2 ℬ) 𝒜)
        ≤ 2 ^ tl.length * sunflowerNum (coordShift p.1 p.2 𝒜) := ih (coordShift p.1 p.2 𝒜)
      _ ≤ 2 ^ tl.length * (2 * sunflowerNum 𝒜) :=
          Nat.mul_le_mul_left _ (sunflowerNum_coordShift_le p.1 p.2 𝒜)
      _ = 2 ^ (p :: tl).length * sunflowerNum 𝒜 := by
          rw [List.length_cons, Nat.pow_succ, Nat.mul_assoc]

/-! #### Prefix-compression preservation for Frankl's sweep -/

private lemma insert_erase_mem_of_coordShift_eq {α : Type*} [DecidableEq α] {a b : α}
    {𝒜 : Finset (Finset α)} (heq : coordShift a b 𝒜 = 𝒜) {A : Finset α} (hA : A ∈ 𝒜)
    (hb : b ∈ A) (ha : a ∉ A) : insert a (A.erase b) ∈ 𝒜 := by
  rcases mem_coordShift.mp (heq.symm ▸ hA) with ⟨_, hfix⟩ | ⟨hnot, _⟩
  · exact hfix ha hb
  · exact (hnot hA).elim

private lemma coordShift_eq_of_forall_insert_erase {α : Type*} [DecidableEq α] {a b : α}
    {𝒜 : Finset (Finset α)} (h : ∀ A ∈ 𝒜, b ∈ A → a ∉ A → insert a (A.erase b) ∈ 𝒜) :
    coordShift a b 𝒜 = 𝒜 := by
  ext A; rw [mem_coordShift]
  refine ⟨?_, fun hA ↦ Or.inl ⟨hA, fun ha hb ↦ h A hA hb ha⟩⟩
  rintro (⟨hA, _⟩ | ⟨hAnot, ha, hb, hins⟩)
  · exact hA
  · have hback : insert a ((insert b (A.erase a)).erase b) ∈ 𝒜 :=
      h _ hins (mem_insert_self _ _) (fun hm ↦
        (mem_insert.mp hm).elim (fun hab ↦ hb (hab ▸ ha)) (notMem_erase a A))
    rw [erase_insert (mt mem_of_mem_erase hb), insert_erase ha] at hback
    exact (hAnot hback).elim

private lemma mem_coordShift_of_mem_of_imp {α : Type*} [DecidableEq α] {i j : α}
    {𝒜 : Finset (Finset α)} {X : Finset α} (hX : X ∈ 𝒜)
    (himp : i ∉ X → j ∈ X → insert i (X.erase j) ∈ 𝒜) : X ∈ coordShift i j 𝒜 :=
  mem_coordShift.mpr (Or.inl ⟨hX, himp⟩)

private lemma mem_coordShift_of_swap_mem {α : Type*} [DecidableEq α] {i j : α}
    {𝒜 : Finset (Finset α)} {X : Finset α} (hi : i ∈ X) (hj : j ∉ X)
    (hswap : insert j (X.erase i) ∈ 𝒜) : X ∈ coordShift i j 𝒜 := by
  by_cases hX : X ∈ 𝒜
  · exact mem_coordShift.mpr (Or.inl ⟨hX, fun hnot _ ↦ (hnot hi).elim⟩)
  · exact mem_coordShift.mpr (Or.inr ⟨hX, hi, hj, hswap⟩)

private lemma insert_erase_comm_of_disjoint {α : Type*} [DecidableEq α] {a b u v : α}
    (hav : a ≠ v) (hbu : b ≠ u) (S : Finset α) :
    insert a ((insert u (S.erase v)).erase b) = insert u ((insert a (S.erase b)).erase v) := by
  ext x; simp only [mem_insert, mem_erase]
  constructor
  · rintro (rfl | ⟨hxb, rfl | ⟨hxv, hxS⟩⟩)
    · exact Or.inr ⟨hav, Or.inl rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨hxv, Or.inr ⟨hxb, hxS⟩⟩
  · rintro (rfl | ⟨hxv, rfl | ⟨hxb, hxS⟩⟩)
    · exact Or.inr ⟨hbu.symm, Or.inl rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨hxb, Or.inr ⟨hxv, hxS⟩⟩

private lemma coordShift_eq_of_forall_lexPairLt {n : ℕ} {i j : Fin n} (hij : i < j)
    {𝒜 : Finset (Finset (Fin n))}
    (hprev : ∀ u v : Fin n, u < v → lexPairLt (u, v) (i, j) → coordShift u v 𝒜 = 𝒜)
    {a b : Fin n} (hab : a < b) (hlex : lexPairLt (a, b) (i, j)) :
    coordShift a b (coordShift i j 𝒜) = coordShift i j 𝒜 := by
  refine coordShift_eq_of_forall_insert_erase fun B hB hbB haB ↦ ?_
  rcases hlex with hai | ⟨rfl, hbj⟩
  · have hai_comp : ∀ A ∈ 𝒜, i ∈ A → a ∉ A → insert a (A.erase i) ∈ 𝒜 := fun A hA hi ha ↦
      insert_erase_mem_of_coordShift_eq (hprev a i hai (Or.inl hai)) hA hi ha
    have haj_comp : ∀ A ∈ 𝒜, j ∈ A → a ∉ A → insert a (A.erase j) ∈ 𝒜 := fun A hA hj ha ↦
      insert_erase_mem_of_coordShift_eq (hprev a j (hai.trans hij) (Or.inl hai)) hA hj ha
    have hab_comp : ∀ A ∈ 𝒜, b ∈ A → a ∉ A → insert a (A.erase b) ∈ 𝒜 := fun A hA hb ha ↦
      insert_erase_mem_of_coordShift_eq (hprev a b hab (Or.inl hai)) hA hb ha
    have hai_ne : a ≠ i := hai.ne
    have haj_ne : a ≠ j := (hai.trans hij).ne
    by_cases hbi : b = i
    · subst hbi
      rcases mem_coordShift.mp hB with ⟨hB𝒜, _⟩ | ⟨_, _, hjB, hS𝒜⟩
      · have hX𝒜 : insert a (B.erase b) ∈ 𝒜 := hai_comp B hB𝒜 hbB haB
        refine mem_coordShift_of_mem_of_imp hX𝒜 fun _ hjX ↦ ?_
        have hjB : j ∈ B := mem_of_mem_erase ((mem_insert.mp hjX).resolve_left haj_ne.symm)
        have hswap_eq : insert b ((insert a (B.erase b)).erase j) = insert a (B.erase j) := by
          ext x; simp only [mem_insert, mem_erase]
          refine ⟨?_, ?_⟩
          · rintro (rfl | ⟨hxj, rfl | ⟨_, hxB⟩⟩)
            · exact Or.inr ⟨hij.ne, hbB⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨hxj, hxB⟩
          · rintro (rfl | ⟨hxj, hxB⟩)
            · exact Or.inr ⟨haj_ne, Or.inl rfl⟩
            · exact if hxb : x = b then Or.inl hxb else Or.inr ⟨hxj, Or.inr ⟨hxb, hxB⟩⟩
        exact hswap_eq ▸ haj_comp B hB𝒜 hjB haB
      · have haS : a ∉ insert j (B.erase b) := fun hm ↦
          (mem_insert.mp hm).elim haj_ne fun h ↦ haB (mem_of_mem_erase h)
        have hX𝒜 : insert a ((insert j (B.erase b)).erase j) ∈ 𝒜 :=
          haj_comp _ hS𝒜 (mem_insert_self _ _) haS
        rw [erase_insert (mt mem_of_mem_erase hjB)] at hX𝒜
        exact mem_coordShift_of_mem_of_imp hX𝒜 fun _ hjX ↦
          (hjB (mem_of_mem_erase ((mem_insert.mp hjX).resolve_left haj_ne.symm))).elim
    · by_cases hbj : b = j
      · subst hbj
        rcases mem_coordShift.mp hB with ⟨hB𝒜, _⟩ | ⟨_, _, hjB, _⟩
        · exact mem_coordShift_of_mem_of_imp (haj_comp B hB𝒜 hbB haB) fun _ hjX ↦
            ((mem_insert.mp hjX).elim haj_ne.symm (notMem_erase b B)).elim
        · exact (hjB hbB).elim
      · rcases mem_coordShift.mp hB with ⟨hB𝒜, hfix⟩ | ⟨_, hiB, hjB, hS𝒜⟩
        · have hX𝒜 : insert a (B.erase b) ∈ 𝒜 := hab_comp B hB𝒜 hbB haB
          refine mem_coordShift_of_mem_of_imp hX𝒜 fun hiX hjX ↦ ?_
          have hiB : i ∉ B := fun hi ↦
            hiX (mem_insert_of_mem (mem_erase.mpr ⟨Ne.symm hbi, hi⟩))
          have hjB : j ∈ B := mem_of_mem_erase ((mem_insert.mp hjX).resolve_left haj_ne.symm)
          have hC𝒜 : insert i (B.erase j) ∈ 𝒜 := hfix hiB hjB
          have hbC : b ∈ insert i (B.erase j) := mem_insert_of_mem (mem_erase.mpr ⟨hbj, hbB⟩)
          have haC : a ∉ insert i (B.erase j) := fun hm ↦
            (mem_insert.mp hm).elim hai_ne fun h ↦ haB (mem_of_mem_erase h)
          exact insert_erase_comm_of_disjoint haj_ne hbi B ▸ hab_comp _ hC𝒜 hbC haC
        · have hiX : i ∈ insert a (B.erase b) :=
            mem_insert_of_mem (mem_erase.mpr ⟨Ne.symm hbi, hiB⟩)
          have hjX : j ∉ insert a (B.erase b) := fun hm ↦
            (mem_insert.mp hm).elim haj_ne.symm fun h ↦ hjB (mem_of_mem_erase h)
          have hbS : b ∈ insert j (B.erase i) := mem_insert_of_mem (mem_erase.mpr ⟨hbi, hbB⟩)
          have haS : a ∉ insert j (B.erase i) := fun hm ↦
            (mem_insert.mp hm).elim haj_ne fun h ↦ haB (mem_of_mem_erase h)
          exact mem_coordShift_of_swap_mem hiX hjX
            (insert_erase_comm_of_disjoint hai_ne hbj B ▸ hab_comp _ hS𝒜 hbS haS)
  · rcases mem_coordShift.mp hB with ⟨hB𝒜, _⟩ | ⟨_, hiB, _⟩
    · exact mem_coordShift_of_mem_of_imp
        (insert_erase_mem_of_coordShift_eq (hprev a b hab (Or.inr ⟨rfl, hbj⟩)) hB𝒜 hbB haB)
        fun hiX _ ↦ (hiX (mem_insert_self a _)).elim
    · exact (haB hiB).elim

private lemma isLeftCompressed_foldl_of_upper {n : ℕ} (L : List (Fin n × Fin n))
    (hvalid : ∀ p ∈ L, p.1 < p.2) (hpw : L.Pairwise lexPairLt)
    (hupper : ∀ p ∈ L, ∀ q : Fin n × Fin n, q.1 < q.2 → lexPairLt p q → q ∈ L)
    {𝒜 : Finset (Finset (Fin n))}
    (hinit : ∀ u : Fin n × Fin n, u.1 < u.2 → u ∉ L → coordShift u.1 u.2 𝒜 = 𝒜) :
    (L.foldl (fun ℬ p ↦ coordShift p.1 p.2 ℬ) 𝒜).IsLeftCompressed := by
  induction L generalizing 𝒜 with
  | nil =>
    rw [isLeftCompressed_iff]
    exact fun i j hij ↦ hinit (i, j) hij List.not_mem_nil
  | cons p tl ih =>
    obtain ⟨hp_tl, htl_pw⟩ := List.pairwise_cons.mp hpw
    have hp_lt : p.1 < p.2 := hvalid p List.mem_cons_self
    refine ih (fun q hq ↦ hvalid q (List.mem_cons_of_mem p hq)) htl_pw ?_ ?_
    · intro p' hp' q hq_lt hp'q
      have hpq : lexPairLt p q := lexPairLt_trans (hp_tl p' hp') hp'q
      rcases List.mem_cons.mp (hupper p List.mem_cons_self q hq_lt hpq) with hEq | hq_tl
      · exact (lexPairLt_irrefl p (hEq ▸ hpq)).elim
      · exact hq_tl
    · intro u hu_lt hu_not_tl
      by_cases hup : u = p
      · subst hup; exact coordShift_idem u.1 u.2 𝒜
      · have hu_not_L : u ∉ p :: tl := fun hm ↦ (List.mem_cons.mp hm).elim hup hu_not_tl
        have hlex_up : lexPairLt u p := by
          rcases lexPairLt_trichotomy u p with hlt | rfl | hgt
          · exact hlt
          · exact (hup rfl).elim
          · exact (hu_not_L (hupper p List.mem_cons_self u hu_lt hgt)).elim
        have hprev : ∀ x y : Fin n, x < y → lexPairLt (x, y) p → coordShift x y 𝒜 = 𝒜 := by
          intro x y hxy hxyp
          refine hinit (x, y) hxy fun hmem ↦ ?_
          rcases List.mem_cons.mp hmem with hEq | hmem_tl
          · exact lexPairLt_irrefl p (hEq ▸ hxyp)
          · exact lexPairLt_irrefl p (lexPairLt_trans (hp_tl (x, y) hmem_tl) hxyp)
        exact coordShift_eq_of_forall_lexPairLt hp_lt hprev hu_lt hlex_up

/-- **Frankl's Single-Pass Lexicographic Compression Theorem** (Frankl, 1987): for every `n : ℕ`
and every finite set family `ℱ : Finset (Finset (Fin n))`, a single pass of coordinate shifts in
lexicographic order yields a left-compressed family `(lexShiftSweep ℱ).IsLeftCompressed`. -/
theorem isLeftCompressed_lexShiftSweep {n : ℕ} (ℱ : Finset (Finset (Fin n))) :
    (lexShiftSweep ℱ).IsLeftCompressed := by
  rw [lexShiftSweep_def]
  exact isLeftCompressed_foldl_of_upper (lexShiftPairs n)
    (fun _ hp ↦ lt_of_mem_lexShiftPairs hp) (pairwise_lexPairLt_lexShiftPairs n)
    (fun _ _ _ hq _ ↦ mem_lexShiftPairs.mpr hq)
    fun _ hu hnot ↦ (hnot (mem_lexShiftPairs.mpr hu)).elim

/-- Frankl's lexicographic sweep produces a coordinatewise shifted family. -/
theorem isCoordShifted_lexShiftSweep {n : ℕ} (ℱ : Finset (Finset (Fin n))) :
    (lexShiftSweep ℱ).IsCoordShifted :=
  isCoordShifted_iff_isLeftCompressed.mpr (isLeftCompressed_lexShiftSweep ℱ)

private lemma foldl_eq_self_of_forall_mem {α β : Type*} {L : List β} {f : α → β → α} {x : α}
    (h : ∀ b ∈ L, f x b = x) : L.foldl f x = x := by
  induction L with
  | nil => rfl
  | cons b tl ih =>
    rw [List.foldl_cons, h b List.mem_cons_self]
    exact ih fun q hq ↦ h q (List.mem_cons_of_mem b hq)

/-- Fixed-point characterization of `Finset.lexShiftSweep`: `lexShiftSweep ℱ = ℱ` holds if and only
if `ℱ` is left-compressed. -/
theorem lexShiftSweep_eq_self_iff_isLeftCompressed {n : ℕ} {ℱ : Finset (Finset (Fin n))} :
    lexShiftSweep ℱ = ℱ ↔ ℱ.IsLeftCompressed := by
  refine ⟨fun heq ↦ heq ▸ isLeftCompressed_lexShiftSweep ℱ, fun hlc ↦ ?_⟩
  rw [lexShiftSweep_def]
  exact foldl_eq_self_of_forall_mem fun p hp ↦
    isLeftCompressed_iff.mp hlc p.1 p.2 (lt_of_mem_lexShiftPairs hp)

/-- Idempotence of `Finset.lexShiftSweep`. -/
@[simp]
theorem lexShiftSweep_idem {n : ℕ} (ℱ : Finset (Finset (Fin n))) :
    lexShiftSweep (lexShiftSweep ℱ) = lexShiftSweep ℱ :=
  lexShiftSweep_eq_self_iff_isLeftCompressed.mpr (isLeftCompressed_lexShiftSweep ℱ)

end LexShiftSweep

/-! ### 4. Concrete `[Nontrivial]` Positive, Negative, and Sharpness Witnesses -/

section Witnesses

private lemma sunflowerNum_le_of_sized_two {α : Type*} [DecidableEq α] {ℱ : Finset (Finset α)}
    (hsz : (ℱ : Set (Finset α)).Sized 2) {m : ℕ} (hm : 1 ≤ m)
    (hmatch : setMatchingNum ℱ ≤ m) (hdeg : ∀ x : α, #{A ∈ ℱ | x ∈ A} ≤ m) :
    sunflowerNum ℱ ≤ m := by
  rw [sunflowerNum_le_iff]
  intro 𝒮 h𝒮ℱ h𝒮prop
  rw [Sunflower.isProperSunflower_def] at h𝒮prop
  obtain ⟨C, hC⟩ := h𝒮prop
  by_cases h1 : #𝒮 ≤ 1
  · omega
  · obtain ⟨A, hA, B, hB, hAB⟩ := one_lt_card.mp (by omega : 1 < #𝒮)
    have hcap : A ∩ B = C :=
      Sunflower.isSunflowerWithCore_iff.mp hC.isSunflowerWithCore hA hB hAB
    obtain ⟨x, hx⟩ := (isProperSunflowerWithCore_iff_sdiff_nonempty.mp hC).2 A hA
    obtain ⟨hxA, hxC⟩ := mem_sdiff.mp hx
    have hC_lt : #C < 2 := (card_lt_card (ssubset_iff_subset_ne.mpr
      ⟨hcap ▸ inter_subset_left, fun heq : C = A ↦ hxC (heq.symm ▸ hxA)⟩)).trans_eq (hsz (h𝒮ℱ hA))
    rcases (by omega : #C = 0 ∨ #C = 1) with hC0 | hC1
    · have hCemp : C = ∅ := card_eq_zero.mp hC0
      have hM : IsSetMatching 𝒮 ℱ := isSetMatching_iff.mpr ⟨h𝒮ℱ, fun X hX Y hY hXY ↦
        disjoint_iff_inter_eq_empty.mpr
          ((Sunflower.isSunflowerWithCore_iff.mp hC.isSunflowerWithCore hX hY hXY).trans hCemp)⟩
      exact (le_setMatchingNum_of_isSetMatching hM).trans hmatch
    · obtain ⟨x₀, rfl⟩ := card_eq_one.mp hC1
      have hsub : 𝒮 ⊆ {X ∈ ℱ | x₀ ∈ X} := fun X hX ↦ mem_filter.mpr ⟨h𝒮ℱ hX,
        hC.isSunflowerWithCore.core_le_of_nontrivial ⟨A, hA, B, hB, hAB⟩ hX (mem_singleton_self x₀)⟩
      exact (card_le_card hsub).trans (hdeg x₀)

private lemma isProperSunflower_of_core {α : Type*} [DecidableEq α] (C : Finset α)
    {𝒮 : Finset (Finset α)} (hcap : ∀ X ∈ 𝒮, ∀ Y ∈ 𝒮, X ≠ Y → X ∩ Y = C)
    (hpet : ∀ X ∈ 𝒮, (X \ C).Nonempty) : Sunflower.IsProperSunflower (𝒮 : Set (Finset α)) := by
  rw [Sunflower.isProperSunflower_def]
  exact ⟨C, isProperSunflowerWithCore_iff_sdiff_nonempty.mpr
    ⟨Sunflower.isSunflowerWithCore_iff.mpr fun X hX Y hY hXY ↦ hcap X hX Y hY hXY, hpet⟩⟩

/-- Concrete `[Nontrivial]` witnesses on `Fin 3` for `Finset.lexShiftSweep`:
1. `ℱ₃ = {{1, 2}}` is not left-compressed, `coordShift 0 1 ℱ₃ = {{0, 2}}` is still not
   left-compressed, whereas a single pass of `lexShiftSweep` reaches `{{0, 1}}`, which is
   left-compressed.
2. `𝒢₃ = {{0, 1}, {1, 2}}` is not left-compressed and maps to `ℋ₃ = {{0, 1}, {0, 2}}`, which is
   left-compressed and fixed by `lexShiftSweep`. -/
theorem exists_nontrivial_lexShiftSweep_witness_fin_three :
    let ℱ₃ : Finset (Finset (Fin 3)) := {{1, 2}}
    let 𝒢₃ : Finset (Finset (Fin 3)) := {{0, 1}, {1, 2}}
    let ℋ₃ : Finset (Finset (Fin 3)) := {{0, 1}, {0, 2}}
    Nontrivial (Fin 3) ∧ ¬ ℱ₃.IsLeftCompressed ∧ coordShift 0 1 ℱ₃ = {{0, 2}} ∧
      ¬ (coordShift 0 1 ℱ₃).IsLeftCompressed ∧ lexShiftSweep ℱ₃ = {{0, 1}} ∧
      (lexShiftSweep ℱ₃).IsLeftCompressed ∧ ¬ 𝒢₃.IsLeftCompressed ∧
      lexShiftSweep 𝒢₃ = ℋ₃ ∧ ℋ₃.IsLeftCompressed ∧ lexShiftSweep ℋ₃ = ℋ₃ := by
  dsimp only
  let ℱ₃ : Finset (Finset (Fin 3)) := {{1, 2}}
  let 𝒢₃ : Finset (Finset (Fin 3)) := {{0, 1}, {1, 2}}
  let ℋ₃ : Finset (Finset (Fin 3)) := {{0, 1}, {0, 2}}
  have hℱ_not : ¬ ℱ₃.IsLeftCompressed := by
    rw [isLeftCompressed_iff_forall_mem_insert_erase]; decide
  have hℱ_s01 : coordShift 0 1 ℱ₃ = {{0, 2}} := by ext A; rw [mem_coordShift]; revert A; decide
  have hℱ_s01_not : ¬ (coordShift 0 1 ℱ₃).IsLeftCompressed := by
    rw [hℱ_s01, isLeftCompressed_iff_forall_mem_insert_erase]; decide
  have hpairs3 : lexShiftPairs 3 = [(0, 1), (0, 2), (1, 2)] := by decide
  have hℱ_sweep : lexShiftSweep ℱ₃ = {{0, 1}} := by
    rw [lexShiftSweep_def, hpairs3, List.foldl_cons, List.foldl_cons, List.foldl_cons,
      List.foldl_nil, hℱ_s01]
    have hs02 : coordShift (0 : Fin 3) 2 {{0, 2}} = {{0, 2}} := by
      ext A; rw [mem_coordShift]; revert A; decide
    rw [hs02]; ext A; rw [mem_coordShift]; revert A; decide
  have h𝒢_not : ¬ 𝒢₃.IsLeftCompressed := by
    rw [isLeftCompressed_iff_forall_mem_insert_erase]; decide
  have hℋ_lc : ℋ₃.IsLeftCompressed := by
    rw [isLeftCompressed_iff_forall_mem_insert_erase]; decide
  have h𝒢_sweep : lexShiftSweep 𝒢₃ = ℋ₃ := by
    rw [lexShiftSweep_def, hpairs3, List.foldl_cons]
    have hs01 : coordShift (0 : Fin 3) 1 𝒢₃ = ℋ₃ := by ext A; rw [mem_coordShift]; revert A; decide
    rw [hs01]
    exact foldl_eq_self_of_forall_mem fun p hp ↦
      isLeftCompressed_iff.mp hℋ_lc p.1 p.2 (by revert p hp; decide)
  exact ⟨inferInstance, hℱ_not, hℱ_s01, hℱ_s01_not, hℱ_sweep, isLeftCompressed_lexShiftSweep ℱ₃,
    h𝒢_not, h𝒢_sweep, hℋ_lc, lexShiftSweep_eq_self_iff_isLeftCompressed.mpr hℋ_lc⟩

/-- Concrete `[Nontrivial]` witness on `Fin 4`: for the `2`-uniform family
`ℱ₄ = {{0, 1}, {0, 2}, {1, 3}}`, applying `coordShift 0 1` (or `lexShiftSweep`) produces
`{{0, 1}, {0, 2}, {0, 3}}`, strictly decreasing `setMatchingNum` from `2` to `1` while strictly
increasing `sunflowerNum` from `2` to `3` (`≤ 2 * 2`). -/
theorem exists_nontrivial_matching_and_sunflower_shift_witness_fin_four :
    let ℱ₄ : Finset (Finset (Fin 4)) := {{0, 1}, {0, 2}, {1, 3}}
    let ℱ₄' : Finset (Finset (Fin 4)) := {{0, 1}, {0, 2}, {0, 3}}
    Nontrivial (Fin 4) ∧ (ℱ₄ : Set (Finset (Fin 4))).Sized 2 ∧ ¬ ℱ₄.IsLeftCompressed ∧
      coordShift 0 1 ℱ₄ = ℱ₄' ∧ lexShiftSweep ℱ₄ = ℱ₄' ∧ setMatchingNum ℱ₄ = 2 ∧
      setMatchingNum (coordShift 0 1 ℱ₄) = 1 ∧ sunflowerNum ℱ₄ = 2 ∧
      sunflowerNum (coordShift 0 1 ℱ₄) = 3 := by
  dsimp only
  let ℱ₄ : Finset (Finset (Fin 4)) := {{0, 1}, {0, 2}, {1, 3}}
  let ℱ₄' : Finset (Finset (Fin 4)) := {{0, 1}, {0, 2}, {0, 3}}
  have hsz : (ℱ₄ : Set (Finset (Fin 4))).Sized 2 := by
    intro A hA; rw [mem_coe] at hA; revert A hA; decide
  have hnot_lc : ¬ ℱ₄.IsLeftCompressed := by
    rw [isLeftCompressed_iff_forall_mem_insert_erase]; decide
  have hshift : coordShift 0 1 ℱ₄ = ℱ₄' := by ext A; rw [mem_coordShift]; revert A; decide
  have hℱ₄'_lc : ℱ₄'.IsLeftCompressed := by
    rw [isLeftCompressed_iff_forall_mem_insert_erase]; decide
  have hpairs4 : lexShiftPairs 4 = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)] := by decide
  have hsweep : lexShiftSweep ℱ₄ = ℱ₄' := by
    rw [lexShiftSweep_def, hpairs4, List.foldl_cons, hshift]
    exact foldl_eq_self_of_forall_mem fun p hp ↦
      isLeftCompressed_iff.mp hℱ₄'_lc p.1 p.2 (by revert p hp; decide)
  have hmatch_ℱ₄ : setMatchingNum ℱ₄ = 2 := by
    refine le_antisymm (setMatchingNum_le_iff.mpr fun M hM ↦ ?_) ?_
    · have hcard_u : #(M.biUnion id) = #M * 2 := by
        rw [card_biUnion hM.2]
        calc ∑ A ∈ M, #A = ∑ _A ∈ M, 2 := sum_congr rfl fun A hA ↦ hsz (hM.1 hA)
          _ = #M * 2 := by simp
      have hle4 : #(M.biUnion id) ≤ 4 := (card_le_univ _).trans_eq (Fintype.card_fin 4)
      omega
    · have hM₀ : IsSetMatching ({{0, 2}, {1, 3}} : Finset (Finset (Fin 4))) ℱ₄ := by
        rw [isSetMatching_iff]; exact ⟨by decide, by decide⟩
      exact (by decide : 2 ≤ #({{0, 2}, {1, 3}} : Finset (Finset (Fin 4)))).trans
        (le_setMatchingNum_of_isSetMatching hM₀)
  have hmatch_ℱ₄' : setMatchingNum ℱ₄' = 1 := by
    refine le_antisymm ?_ ((card_singleton ({0, 1} : Finset (Fin 4))).symm ▸
      le_setMatchingNum_of_isSetMatching (isSetMatching_singleton_iff.mpr (by decide)))
    rw [setMatchingNum_le_one_iff_intersecting_of_sized (by omega) (hshift ▸ hsz.coordShift)]
    intro X hX Y hY; rw [mem_coe] at hX hY; revert X Y hX hY; decide
  have hsun_ℱ₄ : sunflowerNum ℱ₄ = 2 :=
    le_antisymm (sunflowerNum_le_of_sized_two hsz (by omega) hmatch_ℱ₄.le (by decide))
      (hmatch_ℱ₄ ▸ setMatchingNum_le_sunflowerNum_of_sized (by omega) hsz)
  have hsun_ℱ₄' : sunflowerNum ℱ₄' = 3 :=
    le_antisymm ((sunflowerNum_le_card ℱ₄').trans_eq (by decide)) ((by decide : 3 ≤ #ℱ₄').trans
      (le_sunflowerNum_of_isProperSunflower Subset.rfl
        (isProperSunflower_of_core {0} (𝒮 := ℱ₄') (by decide) (by decide))))
  refine ⟨inferInstance, hsz, hnot_lc, hshift, hsweep, hmatch_ℱ₄, ?_, hsun_ℱ₄, ?_⟩ <;> rwa [hshift]

/-- Concrete `[Nontrivial]` factor-of-`2` sharpness witness on `Fin 6`: the `2`-uniform family
`𝒢₆ = {{0, 2}, {0, 3}, {1, 4}, {1, 5}}` satisfies `sunflowerNum 𝒢₆ = 2` and
`sunflowerNum (coordShift 0 1 𝒢₆) = 4 = 2 * sunflowerNum 𝒢₆`. -/
theorem exists_nontrivial_sunflowerNum_coordShift_sharp_fin_six :
    let 𝒢₆ : Finset (Finset (Fin 6)) := {{0, 2}, {0, 3}, {1, 4}, {1, 5}}
    Nontrivial (Fin 6) ∧ (𝒢₆ : Set (Finset (Fin 6))).Sized 2 ∧
      coordShift 0 1 𝒢₆ = {{0, 2}, {0, 3}, {0, 4}, {0, 5}} ∧ sunflowerNum 𝒢₆ = 2 ∧
      sunflowerNum (coordShift 0 1 𝒢₆) = 4 ∧
      sunflowerNum (coordShift 0 1 𝒢₆) = 2 * sunflowerNum 𝒢₆ := by
  dsimp only
  let 𝒢₆ : Finset (Finset (Fin 6)) := {{0, 2}, {0, 3}, {1, 4}, {1, 5}}
  let 𝒢₆' : Finset (Finset (Fin 6)) := {{0, 2}, {0, 3}, {0, 4}, {0, 5}}
  have hsz : (𝒢₆ : Set (Finset (Fin 6))).Sized 2 := by
    intro A hA; rw [mem_coe] at hA; revert A hA; decide
  have hshift : coordShift 0 1 𝒢₆ = 𝒢₆' := by ext A; rw [mem_coordShift]; revert A; decide
  have hmatch_le : setMatchingNum 𝒢₆ ≤ 2 := by
    rw [setMatchingNum_le_iff]; intro M hM
    have hhit𝒢 : ∀ A ∈ 𝒢₆, 1 ≤ #(A ∩ ({0, 1} : Finset (Fin 6))) := by decide
    have hdisj : (M : Set (Finset (Fin 6))).PairwiseDisjoint (· ∩ ({0, 1} : Finset (Fin 6))) :=
      fun A hA B hB hAB ↦ (hM.2 hA hB hAB).mono inter_subset_left inter_subset_left
    have hsub : M.biUnion (· ∩ ({0, 1} : Finset (Fin 6))) ⊆ {0, 1} := fun x hx ↦
      let ⟨_, _, hxAS⟩ := mem_biUnion.mp hx; (mem_inter.mp hxAS).2
    calc #M = ∑ _A ∈ M, 1 := by simp
      _ ≤ ∑ A ∈ M, #(A ∩ {0, 1}) := sum_le_sum fun A hA ↦ hhit𝒢 A (hM.1 hA)
      _ = #(M.biUnion (· ∩ {0, 1})) := (card_biUnion hdisj).symm
      _ ≤ #({0, 1} : Finset (Fin 6)) := card_le_card hsub
      _ = 2 := by decide
  have hsun_𝒢₆ : sunflowerNum 𝒢₆ = 2 :=
    le_antisymm (sunflowerNum_le_of_sized_two hsz (by omega) hmatch_le (by decide))
      ((by decide : 2 ≤ #({{0, 2}, {0, 3}} : Finset (Finset (Fin 6)))).trans
        (le_sunflowerNum_of_isProperSunflower (ℱ := 𝒢₆) (by decide)
          (isProperSunflower_of_core {0} (𝒮 := ({{0, 2}, {0, 3}} : Finset (Finset (Fin 6))))
            (by decide) (by decide))))
  have hsun_𝒢₆' : sunflowerNum 𝒢₆' = 4 :=
    le_antisymm ((sunflowerNum_le_card 𝒢₆').trans_eq (by decide)) ((by decide : 4 ≤ #𝒢₆').trans
      (le_sunflowerNum_of_isProperSunflower Subset.rfl
        (isProperSunflower_of_core {0} (𝒮 := 𝒢₆') (by decide) (by decide))))
  refine ⟨inferInstance, hsz, hshift, hsun_𝒢₆, hshift ▸ hsun_𝒢₆', ?_⟩
  rw [hshift, hsun_𝒢₆', hsun_𝒢₆]

end Witnesses

end Finset

end
