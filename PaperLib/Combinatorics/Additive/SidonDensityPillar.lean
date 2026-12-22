module

public import PaperLib.Combinatorics.Additive.SidonSubset
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Topology.Basic

import PaperLib.Combinatorics.Additive.RandomSidonLower
import PaperLib.Combinatorics.Additive.RandomSidonUpper
import PaperLib.Combinatorics.Additive.SidonRectification
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Komlós–Sulyok–Szemerédi and Kohayakawa–Lee–Rödl Sidon Subset Density Theorems

This module establishes the Komlós–Sulyok–Szemerédi–Raz lower bound for Sidon subsets of arbitrary
finite sets of real numbers (`Real.komlos_sulyok_szemeredi_addSidon`) and the subcritical and
supercritical Kohayakawa–Lee–Rödl threshold theorems for the largest Sidon subset of a uniformly
random subset of `{1, ..., n}` (`Nat.kohayakawa_lee_rodl_random_addSidon_subcritical` and
`Nat.kohayakawa_lee_rodl_random_addSidon_supercritical`) unconditionally under standard Lean axioms,
derives their multiplicative and combined corollaries, and proves unconditional interval base-case
and exponent-sharpness bounds.

## Main declarations

* `Real.komlos_sulyok_szemeredi_addSidon`: Komlós–Sulyok–Szemerédi–Raz lower bound
  `c * (#A : ℝ) ^ (1 / 2 : ℝ) ≤ (A.maxAddSidonCard : ℝ)` for every finite `A : Finset ℝ`.
* `Real.exists_const_mul_rpow_half_le_maxMulSidonCard`: multiplicative analogue
  `c * (#A : ℝ) ^ (1 / 2 : ℝ) ≤ (A.maxMulSidonCard : ℝ)` via logarithmic Freiman transfer.
* `Nat.kohayakawa_lee_rodl_random_addSidon_subcritical`,
  `Nat.kohayakawa_lee_rodl_random_addSidon_supercritical`: subcritical (`1 / 3 ≤ a ≤ 2 / 3`) and
  supercritical (`2 / 3 ≤ a ≤ 1`) Kohayakawa–Lee–Rödl random Sidon concentration theorems.
* `Nat.kohayakawa_lee_rodl_random_addSidon`: combined `[1 / 3, 1]` corollary bundling both
  regimes.
* `Nat.maxAddSidonCard_Icc_ge_base`: unconditional `(1 / 6 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ)` lower
  bound on `Finset.Icc 1 n` under standard Lean axioms.
* `Real.exists_finset_maxAddSidonCard_lt_rpow_half_add`: sharpness of the `1 / 2` exponent in
  `Real.komlos_sulyok_szemeredi_addSidon` under standard Lean axioms.

## References

* Oliver Roche-Newton, Audie Warren, *Additive and multiplicative Sidon sets*, arXiv:2103.13066
  (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter Finset Topology
open scoped Pointwise Combinatorics.Additive

namespace Real

/-! ### 1. The Komlós–Sulyok–Szemerédi–Raz Sidon Lower Bound -/

/-- **Komlós–Sulyok–Szemerédi–Raz Theorem** (Komlós–Sulyok–Szemerédi 1975, *Acta Math. Acad. Sci.
Hungar.* 26, 113–121; Raz 2020, *Combin. Probab. Comput.* 29(5), 650–663, Lemma 2.2): there exists
an absolute constant `c > 0` such that every finite subset `A ⊆ ℝ` contains an additive Sidon
subset of cardinality at least `c * |A| ^ (1 / 2)`. -/
theorem komlos_sulyok_szemeredi_addSidon :
    ∃ c : ℝ, 0 < c ∧ ∀ A : Finset ℝ, c * (#A : ℝ) ^ ((1 : ℝ) / 2) ≤ (A.maxAddSidonCard : ℝ) :=
  komlos_sulyok_szemeredi_addSidon_bound

private lemma card_image_log_maxAddSidonCard_le_maxMulSidonCard_of_pos
    {B : Finset ℝ} (hB : ∀ x ∈ B, 0 < x) :
    (B.image Real.log).maxAddSidonCard ≤ B.maxMulSidonCard := by
  obtain ⟨L, hLB, hLSidon, hLcard⟩ := Finset.exists_subset_isAddSidon_card_eq (B.image Real.log)
  let B' : Finset ℝ := B.filter fun x ↦ Real.log x ∈ L
  have hB'_sub : B' ⊆ B := filter_subset _ B
  have hB'_img : B'.image Real.log = L := by
    ext y
    simp only [B', mem_image, mem_filter]
    refine ⟨by rintro ⟨x, ⟨_, hy⟩, rfl⟩; exact hy, fun hy ↦ ?_⟩
    obtain ⟨x, hxB, rfl⟩ := mem_image.mp (hLB hy)
    exact ⟨x, ⟨hxB, hy⟩, rfl⟩
  have hinj : Set.InjOn Real.log (B' : Set ℝ) := by
    intro x hx y hy hxy
    exact Real.log_injOn_pos (hB x (hB'_sub hx)) (hB y (hB'_sub hy)) hxy
  have hB'_card : #B' = #L := by
    rw [← hB'_img, card_image_of_injOn hinj]
  have hB'_sidon : Set.IsMulSidon (B' : Set ℝ) := by
    intro a ha b hb c hc d hd habcd
    have ha' := mem_coe.mp ha
    have hb' := mem_coe.mp hb
    have hc' := mem_coe.mp hc
    have hd' := mem_coe.mp hd
    have hlog : Real.log a + Real.log b = Real.log c + Real.log d := by
      rw [← Real.log_mul (hB a (hB'_sub ha')).ne' (hB b (hB'_sub hb')).ne',
        ← Real.log_mul (hB c (hB'_sub hc')).ne' (hB d (hB'_sub hd')).ne', habcd]
    rcases hLSidon (mem_coe.mpr (hB'_img ▸ mem_image_of_mem Real.log ha'))
        (mem_coe.mpr (hB'_img ▸ mem_image_of_mem Real.log hb'))
        (mem_coe.mpr (hB'_img ▸ mem_image_of_mem Real.log hc'))
        (mem_coe.mpr (hB'_img ▸ mem_image_of_mem Real.log hd'))
        hlog with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨hinj ha hc h1, hinj hb hd h2⟩
    · exact Or.inr ⟨hinj ha hd h1, hinj hb hc h2⟩
  rw [← hLcard, ← hB'_card]
  exact Finset.card_le_maxMulSidonCard hB'_sub hB'_sidon

private lemma card_neg_image_maxMulSidonCard_eq (B : Finset ℝ) :
    (B.image Neg.neg).maxMulSidonCard = B.maxMulSidonCard := by
  have hle : ∀ S : Finset ℝ, (S.image Neg.neg).maxMulSidonCard ≤ S.maxMulSidonCard := by
    intro S
    obtain ⟨M, hMS, hMSidon, hMcard⟩ := Finset.exists_subset_isMulSidon_card_eq (S.image Neg.neg)
    let S' : Finset ℝ := S.filter fun x ↦ -x ∈ M
    have hS'_sub : S' ⊆ S := filter_subset _ S
    have hS'_img : S'.image Neg.neg = M := by
      ext y
      simp only [S', mem_image, mem_filter]
      refine ⟨by rintro ⟨x, ⟨_, hy⟩, rfl⟩; exact hy, fun hy ↦ ?_⟩
      obtain ⟨x, hxS, rfl⟩ := mem_image.mp (hMS hy)
      exact ⟨x, ⟨hxS, hy⟩, rfl⟩
    have hS'_card : #S' = #M := by
      rw [← hS'_img, card_image_of_injective _ neg_injective]
    have hS'_sidon : Set.IsMulSidon (S' : Set ℝ) := by
      intro a ha b hb c hc d hd habcd
      have ha' := mem_coe.mp ha
      have hb' := mem_coe.mp hb
      have hc' := mem_coe.mp hc
      have hd' := mem_coe.mp hd
      have hneg : (-a) * (-b) = (-c) * (-d) := by simpa [neg_mul_neg] using habcd
      rcases hMSidon (mem_coe.mpr (hS'_img ▸ mem_image_of_mem Neg.neg ha'))
          (mem_coe.mpr (hS'_img ▸ mem_image_of_mem Neg.neg hb'))
          (mem_coe.mpr (hS'_img ▸ mem_image_of_mem Neg.neg hc'))
          (mem_coe.mpr (hS'_img ▸ mem_image_of_mem Neg.neg hd')) hneg with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨neg_injective h1, neg_injective h2⟩
      · exact Or.inr ⟨neg_injective h1, neg_injective h2⟩
    rw [← hMcard, ← hS'_card]
    exact Finset.card_le_maxMulSidonCard hS'_sub hS'_sidon
  refine le_antisymm (hle B) ?_
  have hinv : (B.image Neg.neg).image Neg.neg = B := by ext x; simp
  simpa [hinv] using hle (B.image Neg.neg)

/-- Multiplicative Komlós–Sulyok–Szemerédi–Raz lower bound: there exists an absolute constant
`c > 0` such that every finite subset `A ⊆ ℝ` satisfies
`c * (#A : ℝ) ^ (1 / 2 : ℝ) ≤ (A.maxMulSidonCard : ℝ)`. -/
theorem exists_const_mul_rpow_half_le_maxMulSidonCard :
    ∃ c : ℝ, 0 < c ∧ ∀ A : Finset ℝ, c * (#A : ℝ) ^ ((1 : ℝ) / 2) ≤ (A.maxMulSidonCard : ℝ) := by
  obtain ⟨c₀, hc₀, hKSS⟩ := komlos_sulyok_szemeredi_addSidon
  refine ⟨min (1 / 2) (c₀ / 2), lt_min (by norm_num) (by linarith), fun A ↦ ?_⟩
  by_cases hA4 : #A < 4
  · by_cases hAne : A.Nonempty
    · have h1 : (1 : ℝ) ≤ (A.maxMulSidonCard : ℝ) := by
        exact_mod_cast Finset.one_le_maxMulSidonCard hAne
      have hrpow : (#A : ℝ) ^ ((1 : ℝ) / 2) ≤ 2 := by
        rw [← Real.sqrt_eq_rpow]
        have hle4 : (#A : ℝ) ≤ 4 := by exact_mod_cast (show #A ≤ 4 by omega)
        calc
          Real.sqrt (#A : ℝ) ≤ Real.sqrt 4 := Real.sqrt_le_sqrt hle4
          _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have hc_le : min (1 / 2) (c₀ / 2) ≤ 1 / 2 := min_le_left _ _
      nlinarith [Real.rpow_nonneg (Nat.cast_nonneg #A) ((1 : ℝ) / 2)]
    · rw [not_nonempty_iff_eq_empty.mp hAne]
      simp
  · push Not at hA4
    let Apos : Finset ℝ := A.filter fun x ↦ 0 < x
    let Aneg : Finset ℝ := A.filter fun x ↦ x < 0
    have hsplit : A.erase 0 = Apos ∪ Aneg := by
      ext x
      simp only [Apos, Aneg, mem_erase, mem_union, mem_filter]
      constructor
      · rintro ⟨hx0, hxA⟩
        rcases lt_trichotomy x 0 with hlt | rfl | hgt
        · exact Or.inr ⟨hxA, hlt⟩
        · exact (hx0 rfl).elim
        · exact Or.inl ⟨hxA, hgt⟩
      · rintro (⟨hxA, hgt⟩ | ⟨hxA, hlt⟩)
        · exact ⟨hgt.ne', hxA⟩
        · exact ⟨hlt.ne, hxA⟩
    have herase_card : #A ≤ #(A.erase 0) + 1 := by
      by_cases h0 : (0 : ℝ) ∈ A
      · have := card_erase_add_one h0; omega
      · rw [erase_eq_of_notMem h0]; omega
    have hsum_card : #A ≤ #Apos + #Aneg + 1 := by
      have hle : #(A.erase 0) ≤ #Apos + #Aneg := by
        rw [hsplit]; exact card_union_le _ _
      omega
    have hge_quarter : #A ≤ 4 * max #Apos #Aneg := by omega
    have hbranch : ∀ B : Finset ℝ, B ⊆ A → (∀ x ∈ B, 0 < x) → #A ≤ 4 * #B →
        min (1 / 2) (c₀ / 2) * (#A : ℝ) ^ ((1 : ℝ) / 2) ≤ (A.maxMulSidonCard : ℝ) := by
      intro B hBA hBpos hcardB
      have hlog_card : #(B.image Real.log) = #B :=
        card_image_of_injOn fun x hx y hy hxy ↦ Real.log_injOn_pos (hBpos x hx) (hBpos y hy) hxy
      have hKSS_B := hKSS (B.image Real.log)
      rw [hlog_card] at hKSS_B
      have hB_le_A : (B.image Real.log).maxAddSidonCard ≤ A.maxMulSidonCard :=
        (card_image_log_maxAddSidonCard_le_maxMulSidonCard_of_pos hBpos).trans
          (Finset.maxMulSidonCard_mono hBA)
      have hB_le_A' : ((B.image Real.log).maxAddSidonCard : ℝ) ≤ (A.maxMulSidonCard : ℝ) := by
        exact_mod_cast hB_le_A
      have hArpow : (#A : ℝ) ^ ((1 : ℝ) / 2) ≤ 2 * (#B : ℝ) ^ ((1 : ℝ) / 2) := by
        rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
        have hle : (#A : ℝ) ≤ 4 * (#B : ℝ) := by exact_mod_cast hcardB
        calc
          Real.sqrt (#A : ℝ) ≤ Real.sqrt (4 * (#B : ℝ)) := Real.sqrt_le_sqrt hle
          _ = Real.sqrt 4 * Real.sqrt (#B : ℝ) := Real.sqrt_mul (by norm_num) _
          _ = 2 * Real.sqrt (#B : ℝ) := by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have hc_le : min (1 / 2) (c₀ / 2) ≤ c₀ / 2 := min_le_right _ _
      nlinarith [Real.rpow_nonneg (Nat.cast_nonneg #A) ((1 : ℝ) / 2),
        Real.rpow_nonneg (Nat.cast_nonneg #B) ((1 : ℝ) / 2)]
    rcases le_total #Aneg #Apos with hle | hle
    · rw [max_eq_left hle] at hge_quarter
      exact hbranch Apos (filter_subset _ A) (fun _ hx ↦ (mem_filter.mp hx).2) hge_quarter
    · rw [max_eq_right hle] at hge_quarter
      let B : Finset ℝ := Aneg.image Neg.neg
      have hBpos : ∀ x ∈ B, 0 < x := by
        intro x hx
        obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
        linarith [(mem_filter.mp hy).2]
      have hBcard : #B = #Aneg := card_image_of_injective _ neg_injective
      have hlog_card : #(B.image Real.log) = #B :=
        card_image_of_injOn fun x hx y hy hxy ↦ Real.log_injOn_pos (hBpos x hx) (hBpos y hy) hxy
      have hKSS_B := hKSS (B.image Real.log)
      rw [hlog_card, hBcard] at hKSS_B
      have hB_le_A : (B.image Real.log).maxAddSidonCard ≤ A.maxMulSidonCard := by
        calc
          (B.image Real.log).maxAddSidonCard ≤ B.maxMulSidonCard :=
            card_image_log_maxAddSidonCard_le_maxMulSidonCard_of_pos hBpos
          _ = Aneg.maxMulSidonCard := card_neg_image_maxMulSidonCard_eq Aneg
          _ ≤ A.maxMulSidonCard := Finset.maxMulSidonCard_mono (filter_subset _ A)
      have hB_le_A' : ((B.image Real.log).maxAddSidonCard : ℝ) ≤ (A.maxMulSidonCard : ℝ) := by
        exact_mod_cast hB_le_A
      have hArpow : (#A : ℝ) ^ ((1 : ℝ) / 2) ≤ 2 * (#Aneg : ℝ) ^ ((1 : ℝ) / 2) := by
        rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
        have hle' : (#A : ℝ) ≤ 4 * (#Aneg : ℝ) := by exact_mod_cast hge_quarter
        calc
          Real.sqrt (#A : ℝ) ≤ Real.sqrt (4 * (#Aneg : ℝ)) := Real.sqrt_le_sqrt hle'
          _ = Real.sqrt 4 * Real.sqrt (#Aneg : ℝ) := Real.sqrt_mul (by norm_num) _
          _ = 2 * Real.sqrt (#Aneg : ℝ) := by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have hc_le : min (1 / 2) (c₀ / 2) ≤ c₀ / 2 := min_le_right _ _
      nlinarith [Real.rpow_nonneg (Nat.cast_nonneg #A) ((1 : ℝ) / 2),
        Real.rpow_nonneg (Nat.cast_nonneg #Aneg) ((1 : ℝ) / 2)]

end Real

/-! ### 2. The Kohayakawa–Lee–Rödl Random Sidon Subset Theorem -/

namespace Nat

private lemma tendsto_powersetCard_Icc_inter_of_compl_tendsto_zero
    {P Q : ℕ → Finset ℕ → Prop} [∀ n, DecidablePred (P n)] [∀ n, DecidablePred (Q n)]
    {m : ℕ → ℕ} (hm_le : ∀ n : ℕ, m n ≤ n)
    (hP_neg : Tendsto (fun n : ℕ ↦
      (((Finset.Icc 1 n).powersetCard (m n) |>.filter fun B ↦ ¬ P n B).card : ℝ) /
        (n.choose (m n) : ℝ)) atTop (𝓝 0))
    (hQ_neg : Tendsto (fun n : ℕ ↦
      (((Finset.Icc 1 n).powersetCard (m n) |>.filter fun B ↦ ¬ Q n B).card : ℝ) /
        (n.choose (m n) : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦
      (((Finset.Icc 1 n).powersetCard (m n) |>.filter fun B ↦ P n B ∧ Q n B).card : ℝ) /
        (n.choose (m n) : ℝ)) atTop (𝓝 1) := by
  have hlower : ∀ n : ℕ,
      1 - ((((Finset.Icc 1 n).powersetCard (m n) |>.filter fun B ↦ ¬ P n B).card : ℝ) /
          (n.choose (m n) : ℝ) +
        (((Finset.Icc 1 n).powersetCard (m n) |>.filter fun B ↦ ¬ Q n B).card : ℝ) /
          (n.choose (m n) : ℝ)) ≤
      (((Finset.Icc 1 n).powersetCard (m n) |>.filter fun B ↦ P n B ∧ Q n B).card : ℝ) /
        (n.choose (m n) : ℝ) := by
    intro n
    set U := (Finset.Icc 1 n).powersetCard (m n)
    have hU_card : #U = n.choose (m n) := by
      rw [Finset.card_powersetCard, Nat.card_Icc]
      simp
    have hcov : U ⊆ (U.filter fun B ↦ P n B ∧ Q n B) ∪
        ((U.filter fun B ↦ ¬ P n B) ∪ (U.filter fun B ↦ ¬ Q n B)) := by
      intro B hB
      by_cases hPB : P n B
      · by_cases hQB : Q n B
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hB, hPB, hQB⟩)
        · exact Finset.mem_union_right _
            (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hB, hQB⟩))
      · exact Finset.mem_union_right _
          (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hB, hPB⟩))
    have hnat : n.choose (m n) ≤
        #(U.filter fun B ↦ P n B ∧ Q n B) +
          #(U.filter fun B ↦ ¬ P n B) + #(U.filter fun B ↦ ¬ Q n B) := by
      have h1 := (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
      have h2 := Finset.card_union_le (U.filter fun B ↦ ¬ P n B) (U.filter fun B ↦ ¬ Q n B)
      rw [hU_card] at h1
      omega
    have hch_pos : (0 : ℝ) < (n.choose (m n) : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (hm_le n))
    have hreal : (n.choose (m n) : ℝ) ≤
        (#(U.filter fun B ↦ P n B ∧ Q n B) : ℝ) +
          (#(U.filter fun B ↦ ¬ P n B) : ℝ) + (#(U.filter fun B ↦ ¬ Q n B) : ℝ) := by
      exact_mod_cast hnat
    rw [sub_le_iff_le_add, ← add_div, ← add_div, le_div_iff₀ hch_pos]
    linarith
  have hupper : ∀ n : ℕ,
      (((Finset.Icc 1 n).powersetCard (m n) |>.filter fun B ↦ P n B ∧ Q n B).card : ℝ) /
        (n.choose (m n) : ℝ) ≤ 1 := by
    intro n
    set U := (Finset.Icc 1 n).powersetCard (m n)
    have hU_card : #U = n.choose (m n) := by
      rw [Finset.card_powersetCard, Nat.card_Icc]
      simp
    have hle : #(U.filter fun B ↦ P n B ∧ Q n B) ≤ n.choose (m n) :=
      (Finset.card_filter_le _ _).trans_eq hU_card
    have hch_pos : (0 : ℝ) < (n.choose (m n) : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (hm_le n))
    exact (div_le_one hch_pos).mpr (by exact_mod_cast hle)
  have hlim_lower : Tendsto (fun n : ℕ ↦
      1 - ((((Finset.Icc 1 n).powersetCard (m n) |>.filter fun B ↦ ¬ P n B).card : ℝ) /
          (n.choose (m n) : ℝ) +
        (((Finset.Icc 1 n).powersetCard (m n) |>.filter fun B ↦ ¬ Q n B).card : ℝ) /
          (n.choose (m n) : ℝ))) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (hP_neg.add hQ_neg)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim_lower tendsto_const_nhds
    (Eventually.of_forall hlower) (Eventually.of_forall hupper)

/-- **Subcritical Kohayakawa–Lee–Rödl Theorem** (Kohayakawa, Lee, and Rödl 2011, *Proc. 22nd Annual
ACM-SIAM Symp. Discrete Algorithms (SODA)*, 159–171, Theorems 1.1(1) and 2.2–2.3): for any exponent
`1 / 3 ≤ a ≤ 2 / 3`, any tolerance `ε > 0`, and any sequence `m : ℕ → ℕ` with `m n ≤ n` and
`(m n : ℝ) / (n : ℝ) ^ a → 1` as `n → ∞`, a uniformly random `m n`-element subset
`B ⊆ Finset.Icc 1 n` asymptotically almost surely satisfies
`n ^ (1 / 3 - ε) ≤ s_+(B) ≤ n ^ (1 / 3 + ε)`. -/
theorem kohayakawa_lee_rodl_random_addSidon_subcritical
    {a ε : ℝ} (ha₁ : (1 : ℝ) / 3 ≤ a) (ha₂ : a ≤ (2 : ℝ) / 3) (hε : 0 < ε)
    {m : ℕ → ℕ} (hm_le : ∀ n : ℕ, m n ≤ n)
    (hm_asymp : Tendsto (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ) ^ a) atTop (𝓝 1)) :
    Tendsto (fun n : ℕ ↦
      (((Finset.Icc 1 n).powersetCard (m n) |>.filter fun B ↦
          (n : ℝ) ^ ((1 : ℝ) / 3 - ε) ≤ (B.maxAddSidonCard : ℝ) ∧
            (B.maxAddSidonCard : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 3 + ε)).card : ℝ) /
        (n.choose (m n) : ℝ))
      atTop (𝓝 1) := by
  classical
  have hlow := tendsto_random_addSidon_lower_subcritical ha₁ hε hm_le hm_asymp
  have hupp := tendsto_random_addSidon_upper_subcritical ha₂ hε hm_le hm_asymp
  have hlow' : Tendsto (fun n : ℕ ↦
      (((Finset.Icc 1 n).powersetCard (m n) |>.filter fun B ↦
          ¬ ((n : ℝ) ^ ((1 : ℝ) / 3 - ε) ≤ (B.maxAddSidonCard : ℝ))).card : ℝ) /
        (n.choose (m n) : ℝ)) atTop (𝓝 0) := by
    simpa only [not_le] using hlow
  have hupp' : Tendsto (fun n : ℕ ↦
      (((Finset.Icc 1 n).powersetCard (m n) |>.filter fun B ↦
          ¬ ((B.maxAddSidonCard : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 3 + ε))).card : ℝ) /
        (n.choose (m n) : ℝ)) atTop (𝓝 0) := by
    simpa only [not_le] using hupp
  exact tendsto_powersetCard_Icc_inter_of_compl_tendsto_zero hm_le hlow' hupp'

/-- **Supercritical Kohayakawa–Lee–Rödl Theorem** (Kohayakawa, Lee, and Rödl 2011, *Proc. 22nd
Annual ACM-SIAM Symp. Discrete Algorithms (SODA)*, 159–171, Theorems 1.1(2) and 2.3–2.4): for any
exponent `2 / 3 ≤ a ≤ 1`, any tolerance `ε > 0`, and any sequence `m : ℕ → ℕ` with `m n ≤ n` and
`(m n : ℝ) / (n : ℝ) ^ a → 1` as `n → ∞`, a uniformly random `m n`-element subset
`B ⊆ Finset.Icc 1 n` asymptotically almost surely satisfies
`|B| ^ (1 / 2 - ε) ≤ s_+(B) ≤ |B| ^ (1 / 2 + ε)`. -/
theorem kohayakawa_lee_rodl_random_addSidon_supercritical
    {a ε : ℝ} (ha₁ : (2 : ℝ) / 3 ≤ a) (ha₂ : a ≤ 1) (hε : 0 < ε)
    {m : ℕ → ℕ} (hm_le : ∀ n : ℕ, m n ≤ n)
    (hm_asymp : Tendsto (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ) ^ a) atTop (𝓝 1)) :
    Tendsto (fun n : ℕ ↦
      (((Finset.Icc 1 n).powersetCard (m n) |>.filter fun B ↦
          (#B : ℝ) ^ ((1 : ℝ) / 2 - ε) ≤ (B.maxAddSidonCard : ℝ) ∧
            (B.maxAddSidonCard : ℝ) ≤ (#B : ℝ) ^ ((1 : ℝ) / 2 + ε)).card : ℝ) /
        (n.choose (m n) : ℝ))
      atTop (𝓝 1) := by
  classical
  have hm_atTop : Tendsto m atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro M
    have hna : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) * (n : ℝ) ^ a) atTop atTop :=
      ((tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop).const_mul_atTop
        (by norm_num : (0 : ℝ) < 1 / 2)
    have hlb := (hm_asymp.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))).and
      (hna.eventually_ge_atTop (M : ℝ))
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hlb.and (eventually_ge_atTop 1))
    refine ⟨N, fun n hn ↦ ?_⟩
    obtain ⟨⟨hm_half, hM_le⟩, hn1⟩ := hN n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hna_pos : (0 : ℝ) < (n : ℝ) ^ a := Real.rpow_pos_of_pos hn_pos a
    have hm_real : (M : ℝ) ≤ (m n : ℝ) :=
      hM_le.trans (by linarith [(lt_div_iff₀ hna_pos).mp hm_half])
    exact Nat.cast_le.mp hm_real
  have hdet_ev : ∀ᶠ n : ℕ in atTop, ∀ B : Finset ℕ, #B = m n →
      (#B : ℝ) ^ ((1 : ℝ) / 2 - ε) ≤ (B.maxAddSidonCard : ℝ) :=
    hm_atTop.eventually (eventually_rpow_half_sub_le_maxAddSidonCard hε)
  have hlow' : Tendsto (fun n : ℕ ↦
      (((Finset.Icc 1 n).powersetCard (m n) |>.filter fun B ↦
          ¬ ((#B : ℝ) ^ ((1 : ℝ) / 2 - ε) ≤ (B.maxAddSidonCard : ℝ))).card : ℝ) /
        (n.choose (m n) : ℝ)) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hdet_ev] with n hn
    have hemp : ((Finset.Icc 1 n).powersetCard (m n) |>.filter fun B ↦
        (B.maxAddSidonCard : ℝ) < (#B : ℝ) ^ ((1 : ℝ) / 2 - ε)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro B hB hlt
      exact absurd (hn B (Finset.mem_powersetCard.mp hB).2) (not_le_of_gt hlt)
    simp only [not_le]
    rw [hemp, Finset.card_empty, Nat.cast_zero, zero_div]
  have hupp := tendsto_random_addSidon_upper_supercritical ha₁ ha₂ hε hm_le hm_asymp
  have hupp' : Tendsto (fun n : ℕ ↦
      (((Finset.Icc 1 n).powersetCard (m n) |>.filter fun B ↦
          ¬ ((B.maxAddSidonCard : ℝ) ≤ (#B : ℝ) ^ ((1 : ℝ) / 2 + ε))).card : ℝ) /
        (n.choose (m n) : ℝ)) atTop (𝓝 0) := by
    simpa only [not_le] using hupp
  exact tendsto_powersetCard_Icc_inter_of_compl_tendsto_zero hm_le hlow' hupp'

/-- Combined subcritical and supercritical concentration across `1 / 3 ≤ a ≤ 1` from the
Kohayakawa–Lee–Rödl theorem. -/
theorem kohayakawa_lee_rodl_random_addSidon
    {a ε : ℝ} (ha₁ : (1 : ℝ) / 3 ≤ a) (ha₂ : a ≤ 1) (hε : 0 < ε)
    {m : ℕ → ℕ} (hm_le : ∀ n : ℕ, m n ≤ n)
    (hm_asymp : Tendsto (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ) ^ a) atTop (𝓝 1)) :
    (a ≤ (2 : ℝ) / 3 →
      Tendsto (fun n : ℕ ↦
        (((Finset.Icc 1 n).powersetCard (m n) |>.filter fun B ↦
            (n : ℝ) ^ ((1 : ℝ) / 3 - ε) ≤ (B.maxAddSidonCard : ℝ) ∧
              (B.maxAddSidonCard : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 3 + ε)).card : ℝ) /
          (n.choose (m n) : ℝ))
        atTop (𝓝 1)) ∧
    ((2 : ℝ) / 3 ≤ a →
      Tendsto (fun n : ℕ ↦
        (((Finset.Icc 1 n).powersetCard (m n) |>.filter fun B ↦
            (#B : ℝ) ^ ((1 : ℝ) / 2 - ε) ≤ (B.maxAddSidonCard : ℝ) ∧
              (B.maxAddSidonCard : ℝ) ≤ (#B : ℝ) ^ ((1 : ℝ) / 2 + ε)).card : ℝ) /
          (n.choose (m n) : ℝ))
        atTop (𝓝 1)) :=
  ⟨fun hle ↦ kohayakawa_lee_rodl_random_addSidon_subcritical ha₁ hle hε hm_le hm_asymp,
    fun hge ↦ kohayakawa_lee_rodl_random_addSidon_supercritical hge ha₂ hε hm_le hm_asymp⟩

/-! ### 3. Unconditional Interval Base Case and Exponent Sharpness -/

/-- Unconditional base case for `Real.komlos_sulyok_szemeredi_addSidon`: on discrete intervals
`Finset.Icc 1 n` (`n ≥ 1`), the `n ^ (1 / 2)` lower bound holds constructively with explicit
constant `1 / 6` under standard Lean axioms. -/
theorem maxAddSidonCard_Icc_ge_base {n : ℕ} (hn : 1 ≤ n) :
    (1 / 6 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 2) ≤ ((Finset.Icc 1 n).maxAddSidonCard : ℝ) := by
  rw [← Real.sqrt_eq_rpow]
  exact Finset.maxAddSidonCard_Icc_ge_sqrt hn

end Nat

namespace Real

/-- Sharpness of the exponent `1 / 2` in `Real.komlos_sulyok_szemeredi_addSidon`: for every
`ε > 0` and every `C > 0`, there exists a nonempty finite subset `A ⊆ ℝ` satisfying
`(A.maxAddSidonCard : ℝ) < C * (#A : ℝ) ^ ((1 : ℝ) / 2 + ε)`. -/
theorem exists_finset_maxAddSidonCard_lt_rpow_half_add {ε C : ℝ} (hε : 0 < ε) (hC : 0 < C) :
    ∃ A : Finset ℝ, A.Nonempty ∧ (A.maxAddSidonCard : ℝ) < C * (#A : ℝ) ^ ((1 : ℝ) / 2 + ε) := by
  have htend : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ε) atTop atTop :=
    (tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop
  obtain ⟨N, hN⟩ := eventually_atTop.mp (htend.eventually_gt_atTop (3 / C))
  let n : ℕ := max N 1
  have hn1 : 1 ≤ n := le_max_right N 1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hCn : 3 < C * (n : ℝ) ^ ε := by
    have hgt := hN n (le_max_left N 1)
    exact (div_lt_iff₀' hC).mp hgt
  let A : Finset ℝ := (Finset.range n).image Nat.cast
  have hAcard : #A = n := (card_image_of_injective _ Nat.cast_injective).trans (card_range n)
  have hAne : A.Nonempty := card_pos.mp (hAcard ▸ hn1)
  obtain ⟨B, hBA, hBSidon, hBcard⟩ := Finset.exists_subset_isAddSidon_card_eq A
  let B₀ : Finset ℕ := (Finset.range n).filter fun k ↦ (k : ℝ) ∈ B
  have hB₀_sub : B₀ ⊆ Finset.range n := filter_subset _ _
  have hB₀_img : B₀.image Nat.cast = B := by
    ext x
    simp only [B₀, mem_image, mem_filter]
    refine ⟨by rintro ⟨k, ⟨_, hk⟩, rfl⟩; exact hk, fun hx ↦ ?_⟩
    obtain ⟨k, hkr, rfl⟩ := mem_image.mp (hBA hx)
    exact ⟨k, ⟨hkr, hx⟩, rfl⟩
  have hB₀_card : #B₀ = #B := by
    rw [← hB₀_img, card_image_of_injective _ Nat.cast_injective]
  have hB₀_sidon : Set.IsAddSidon (B₀ : Set ℕ) := by
    intro a ha b hb c hc d hd habcd
    have habcd' : (a : ℝ) + (b : ℝ) = (c : ℝ) + (d : ℝ) := by exact_mod_cast habcd
    rcases hBSidon (mem_coe.mpr (hB₀_img ▸ mem_image_of_mem _ (mem_coe.mp ha)))
        (mem_coe.mpr (hB₀_img ▸ mem_image_of_mem _ (mem_coe.mp hb)))
        (mem_coe.mpr (hB₀_img ▸ mem_image_of_mem _ (mem_coe.mp hc)))
        (mem_coe.mpr (hB₀_img ▸ mem_image_of_mem _ (mem_coe.mp hd)))
        habcd' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨Nat.cast_injective h1, Nat.cast_injective h2⟩
    · exact Or.inr ⟨Nat.cast_injective h1, Nat.cast_injective h2⟩
  have hET := Finset.card_lt_sqrt_add_rpow_quarter_add_one hn1 hB₀_sub hB₀_sidon
  have hsqrt_le : Real.sqrt n ≤ (n : ℝ) ^ ((1 : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow]
  have hquarter_le : (n : ℝ) ^ ((1 : ℝ) / 4) ≤ (n : ℝ) ^ ((1 : ℝ) / 2) := by
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    exact Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)
  have hone_le : (1 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 2) := by
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    exact Real.one_le_rpow hn_ge1 (by norm_num)
  have hSidon_lt : (A.maxAddSidonCard : ℝ) < 3 * (n : ℝ) ^ ((1 : ℝ) / 2) := by
    rw [← hBcard, ← hB₀_card]
    linarith
  have hrpow_pos : 0 < (n : ℝ) ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos hn_pos _
  refine ⟨A, hAne, ?_⟩
  rw [hAcard, Real.rpow_add hn_pos]
  calc
    (A.maxAddSidonCard : ℝ) < 3 * (n : ℝ) ^ ((1 : ℝ) / 2) := hSidon_lt
    _ < (C * (n : ℝ) ^ ε) * (n : ℝ) ^ ((1 : ℝ) / 2) := by nlinarith
    _ = C * ((n : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ ε) := by ring

end Real
