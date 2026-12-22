module

public import PaperLib.Combinatorics.HypergraphRegularity.PolyadicPartition

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Color Energy Increment, Equitable Atom Refinement, and Graph Base Case

Core combinatorial engine for the Rödl–Skokan–Gowers hypergraph regularity lemma:

* `TauCeti.colorEnergy`, partial-refinement energy monotonicity and `L¹`-stability
  (`TauCeti.rawEnergy_sub_le_of_partial_refines`, `TauCeti.weighted_l1_of_partial_refines`),
  and irregular-block energy increment (`TauCeti.rawEnergy_boost_of_partial_refines_irregular`).
* Exact `j`-to-`k` bad-extension counting (`TauCeti.card_extensions_le_choose_mul`).
* Canonical parameter bounds, probability rounding (`TauCeti.exists_rounding_assignment`),
  and the inductive multi-colored regularity interface (`TauCeti.PolyadicColoredRegularity`).
-/

@[expose] public section

open Finset

namespace TauCeti

/-! ### `L²` Color Energy, Partial-Refinement Stability, and Energy Boost -/

section ColorEnergy

variable {α : Type*}

/-- Empirical density of color `b : Fin q` under `χ : α → Fin q` inside a finite block `B`. -/
noncomputable def colorDensity {q : ℕ} (χ : α → Fin q) (B : Finset α) (b : Fin q) : ℝ :=
  (#(B.filter fun x ↦ χ x = b) : ℝ) / (#B : ℝ)

@[simp]
lemma colorDensity_empty {q : ℕ} (χ : α → Fin q) (b : Fin q) :
    colorDensity χ (∅ : Finset α) b = 0 := by
  simp [colorDensity]

lemma colorDensity_nonneg {q : ℕ} (χ : α → Fin q) (B : Finset α) (b : Fin q) :
    0 ≤ colorDensity χ B b := by
  unfold colorDensity; positivity

lemma colorDensity_le_one {q : ℕ} (χ : α → Fin q) (B : Finset α) (b : Fin q) :
    colorDensity χ B b ≤ 1 := by
  unfold colorDensity
  by_cases hB : B = ∅
  · subst hB; simp
  · have hpos : (0 : ℝ) < (#B : ℝ) := Nat.cast_pos.mpr (card_pos.mpr (ne_empty_iff_nonempty.mp hB))
    have hle : (#(B.filter fun x ↦ χ x = b) : ℝ) ≤ (#B : ℝ) := by
      exact_mod_cast card_filter_le B _
    exact (div_le_one hpos).mpr hle

lemma sum_colorDensity {q : ℕ} (χ : α → Fin q) {B : Finset α} (hB : B.Nonempty) :
    (∑ b : Fin q, colorDensity χ B b) = 1 := by
  classical
  unfold colorDensity
  rw [← sum_div, ← Nat.cast_sum]
  have hpart : (∑ b : Fin q, #(B.filter fun x ↦ χ x = b)) = #B := by
    rw [← card_biUnion]
    · congr 1; ext x; simp
    · intro b₁ _ b₂ _ hne
      exact Finset.disjoint_left.mpr fun x h₁ h₂ ↦
        hne ((mem_filter.mp h₁).2.symm.trans (mem_filter.mp h₂).2)
  rw [hpart]
  exact div_self (Nat.cast_pos.mpr (card_pos.mpr hB)).ne'

lemma sum_colorDensity_le_one {q : ℕ} (χ : α → Fin q) (B : Finset α) :
    (∑ b : Fin q, colorDensity χ B b) ≤ 1 := by
  by_cases hB : B.Nonempty
  · exact (sum_colorDensity χ hB).le
  · rw [not_nonempty_iff_eq_empty.mp hB]
    simp only [colorDensity_empty, sum_const_zero]
    norm_num

/-- Unnormalized `L²` color energy of a single block `B`: `∑ b, |B_b|^2 / |B|`. -/
noncomputable def blockEnergy {q : ℕ} (χ : α → Fin q) (B : Finset α) : ℝ :=
  ∑ b : Fin q, (#(B.filter fun x ↦ χ x = b) : ℝ) ^ 2 / (#B : ℝ)

@[simp]
lemma blockEnergy_empty {q : ℕ} (χ : α → Fin q) : blockEnergy χ (∅ : Finset α) = 0 := by
  simp [blockEnergy]

lemma blockEnergy_nonneg {q : ℕ} (χ : α → Fin q) (B : Finset α) : 0 ≤ blockEnergy χ B :=
  sum_nonneg fun _ _ ↦ by positivity

lemma blockEnergy_le_card {q : ℕ} (χ : α → Fin q) (B : Finset α) :
    blockEnergy χ B ≤ (#B : ℝ) := by
  classical
  by_cases hB : B.Nonempty
  · have hpos : (0 : ℝ) < (#B : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hB)
    calc blockEnergy χ B
        ≤ ∑ b : Fin q, (#(B.filter fun x ↦ χ x = b) : ℝ) := by
          refine sum_le_sum fun b _ ↦ ?_
          rw [div_le_iff₀ hpos, sq]
          exact mul_le_mul_of_nonneg_left (by exact_mod_cast card_filter_le B _) (by positivity)
      _ = (#B : ℝ) := by
          rw [← Nat.cast_sum]
          have hpart : (∑ b : Fin q, #(B.filter fun x ↦ χ x = b)) = #B := by
            rw [← card_biUnion]
            · congr 1; ext x; simp
            · intro b₁ _ b₂ _ hne
              exact Finset.disjoint_left.mpr fun x h₁ h₂ ↦
                hne ((mem_filter.mp h₁).2.symm.trans (mem_filter.mp h₂).2)
          rw [hpart]
  · rw [not_nonempty_iff_eq_empty.mp hB, blockEnergy_empty, card_empty, Nat.cast_zero]

/-- Unnormalized `L²` color energy of a block collection `P`. -/
noncomputable def rawEnergy {q : ℕ} (χ : α → Fin q) (P : Finset (Finset α)) : ℝ :=
  ∑ B ∈ P, blockEnergy χ B

@[simp]
lemma rawEnergy_empty {q : ℕ} (χ : α → Fin q) : rawEnergy χ (∅ : Finset (Finset α)) = 0 := by
  simp [rawEnergy]

/-- Normalized `L²` color energy of a block collection `P` inside `Ω`: `rawEnergy χ P / #Ω`. -/
noncomputable def colorEnergy {q : ℕ} (Ω : Finset α) (χ : α → Fin q)
    (P : Finset (Finset α)) : ℝ :=
  rawEnergy χ P / (#Ω : ℝ)

lemma colorEnergy_def {q : ℕ} (Ω : Finset α) (χ : α → Fin q) (P : Finset (Finset α)) :
    colorEnergy Ω χ P = rawEnergy χ P / (#Ω : ℝ) :=
  rfl

@[simp]
lemma colorEnergy_empty {q : ℕ} (Ω : Finset α) (χ : α → Fin q) :
    colorEnergy Ω χ (∅ : Finset (Finset α)) = 0 := by
  simp [colorEnergy]

lemma rawEnergy_nonneg {q : ℕ} (χ : α → Fin q) (P : Finset (Finset α)) :
    0 ≤ rawEnergy χ P :=
  sum_nonneg fun _ _ ↦ blockEnergy_nonneg χ _

lemma colorEnergy_nonneg {q : ℕ} (Ω : Finset α) (χ : α → Fin q) (P : Finset (Finset α)) :
    0 ≤ colorEnergy Ω χ P :=
  div_nonneg (rawEnergy_nonneg χ P) (Nat.cast_nonneg _)

variable [DecidableEq α]

/-- Exact variance identity for a pairwise-disjoint indexed cover of `B`. -/
lemma sum_blockEnergy_sub_eq {ι : Type*} {q : ℕ} (χ : α → Fin q) {B : Finset α}
    {S : Finset ι} {f : ι → Finset α}
    (hdisj : (S : Set ι).PairwiseDisjoint f) (hcov : S.biUnion f = B) :
    (∑ i ∈ S, blockEnergy χ (f i)) - blockEnergy χ B =
      ∑ i ∈ S, (#(f i) : ℝ) * ∑ b : Fin q, (colorDensity χ (f i) b - colorDensity χ B b) ^ 2 := by
  by_cases hB : B.Nonempty
  · have hBpos : (0 : ℝ) < (#B : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hB)
    have hcard_sum : (∑ i ∈ S, (#(f i) : ℝ)) = (#B : ℝ) := by
      rw [← Nat.cast_sum, ← card_biUnion hdisj, hcov]
    have hcol_sum : ∀ b : Fin q,
        (∑ i ∈ S, (#((f i).filter fun x ↦ χ x = b) : ℝ)) =
          (#(B.filter fun x ↦ χ x = b) : ℝ) := fun b ↦ by
      rw [← Nat.cast_sum, ← card_biUnion]
      · congr 2; rw [← hcov]; ext x; simp only [mem_biUnion, mem_filter]
        exact ⟨fun ⟨a, ha, hx, hb⟩ ↦ ⟨⟨a, ha, hx⟩, hb⟩, fun ⟨⟨a, ha, hx⟩, hb⟩ ↦ ⟨a, ha, hx, hb⟩⟩
      · intro i hi j hj hne
        exact (hdisj hi hj hne).mono (filter_subset _ _) (filter_subset _ _)
    have hterm : ∀ b : Fin q,
        (∑ i ∈ S, (#(f i) : ℝ) * (colorDensity χ (f i) b - colorDensity χ B b) ^ 2) =
          (∑ i ∈ S, (#((f i).filter fun x ↦ χ x = b) : ℝ) ^ 2 / (#(f i) : ℝ)) -
            (#(B.filter fun x ↦ χ x = b) : ℝ) ^ 2 / (#B : ℝ) := fun b ↦ by
      have hexp : ∀ i ∈ S,
          (#(f i) : ℝ) * (colorDensity χ (f i) b - colorDensity χ B b) ^ 2 =
            (#((f i).filter fun x ↦ χ x = b) : ℝ) ^ 2 / (#(f i) : ℝ) -
              2 * colorDensity χ B b * (#((f i).filter fun x ↦ χ x = b) : ℝ) +
              (colorDensity χ B b) ^ 2 * (#(f i) : ℝ) := fun i _ ↦ by
        by_cases hfi : (f i).Nonempty
        · have hfpos : (0 : ℝ) < (#(f i) : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hfi)
          unfold colorDensity
          field_simp [hfpos.ne']
          ring
        · have hfe : f i = ∅ := not_nonempty_iff_eq_empty.mp hfi
          simp [hfe]
      rw [sum_congr rfl hexp, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum,
        hcol_sum b, hcard_sum]
      unfold colorDensity
      field_simp [hBpos.ne']
      ring
    calc (∑ i ∈ S, blockEnergy χ (f i)) - blockEnergy χ B
        = ∑ b : Fin q, ((∑ i ∈ S, (#((f i).filter fun x ↦ χ x = b) : ℝ) ^ 2 / (#(f i) : ℝ)) -
            (#(B.filter fun x ↦ χ x = b) : ℝ) ^ 2 / (#B : ℝ)) := by
          unfold blockEnergy
          rw [sum_comm, ← sum_sub_distrib]
      _ = ∑ b : Fin q, ∑ i ∈ S,
            (#(f i) : ℝ) * (colorDensity χ (f i) b - colorDensity χ B b) ^ 2 :=
          sum_congr rfl fun b _ ↦ (hterm b).symm
      _ = ∑ i ∈ S, (#(f i) : ℝ) *
            ∑ b : Fin q, (colorDensity χ (f i) b - colorDensity χ B b) ^ 2 := by
          rw [sum_comm]
          exact sum_congr rfl fun i _ ↦ (mul_sum _ _ _).symm
  · have hBe : B = ∅ := not_nonempty_iff_eq_empty.mp hB
    have hfe : ∀ i ∈ S, f i = ∅ := fun i hi ↦ by
      have hsub : f i ⊆ B := by rw [← hcov]; exact subset_biUnion_of_mem f hi
      exact subset_empty.mp (hBe ▸ hsub)
    rw [hBe, blockEnergy_empty, sub_zero]
    rw [sum_eq_zero (fun i hi ↦ by rw [hfe i hi, blockEnergy_empty]),
      sum_eq_zero (fun i hi ↦ by simp [hfe i hi])]

lemma blockEnergy_le_sum_of_disjoint_cover {ι : Type*} {q : ℕ} (χ : α → Fin q) {B : Finset α}
    {S : Finset ι} {f : ι → Finset α}
    (hdisj : (S : Set ι).PairwiseDisjoint f) (hcov : S.biUnion f = B) :
    blockEnergy χ B ≤ ∑ i ∈ S, blockEnergy χ (f i) := by
  have h := sum_blockEnergy_sub_eq χ hdisj hcov
  have hnn : 0 ≤ ∑ i ∈ S, (#(f i) : ℝ) *
      ∑ b : Fin q, (colorDensity χ (f i) b - colorDensity χ B b) ^ 2 :=
    sum_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun _ _ ↦ sq_nonneg _)
  linarith

/-- Perturbing a block `B` to a subset `A ⊆ B` changes `blockEnergy` by at most `#(B \ A)`. -/
lemma abs_blockEnergy_sub_le {q : ℕ} (χ : α → Fin q) {A B : Finset α} (hAB : A ⊆ B) :
    |blockEnergy χ B - blockEnergy χ A| ≤ (#(B \ A) : ℝ) := by
  rw [abs_le]
  constructor
  · by_cases hA : A.Nonempty
    · have hB : B.Nonempty := hA.mono hAB
      have hBpos : (0 : ℝ) < (#B : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hB)
      have hApos : (0 : ℝ) < (#A : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hA)
      have hcard : (#B : ℝ) = (#A : ℝ) + (#(B \ A) : ℝ) := by
        have hnat : #A + #(B \ A) = #B := by
          rw [← card_union_of_disjoint disjoint_sdiff, union_sdiff_of_subset hAB]
        exact_mod_cast hnat.symm
      have hge : ((#A : ℝ) / (#B : ℝ)) * blockEnergy χ A ≤ blockEnergy χ B := by
        unfold blockEnergy
        rw [mul_sum]
        refine sum_le_sum fun b _ ↦ ?_
        have hle : (#(A.filter fun x ↦ χ x = b) : ℝ) ≤ (#(B.filter fun x ↦ χ x = b) : ℝ) := by
          exact_mod_cast card_le_card (filter_subset_filter _ hAB)
        have hsq : (#(A.filter fun x ↦ χ x = b) : ℝ) ^ 2 ≤
            (#(B.filter fun x ↦ χ x = b) : ℝ) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hle 2
        have hrew : ((#A : ℝ) / (#B : ℝ)) *
            ((#(A.filter fun x ↦ χ x = b) : ℝ) ^ 2 / (#A : ℝ)) =
            (#(A.filter fun x ↦ χ x = b) : ℝ) ^ 2 / (#B : ℝ) := by
          field_simp [hApos.ne', hBpos.ne']
        rw [hrew]
        exact div_le_div_of_nonneg_right hsq hBpos.le
      have hE_le : blockEnergy χ A ≤ (#A : ℝ) := blockEnergy_le_card χ A
      have hdiff : blockEnergy χ A - blockEnergy χ B ≤
          ((#(B \ A) : ℝ) / (#B : ℝ)) * blockEnergy χ A := by
        have h1 : 1 - (#A : ℝ) / (#B : ℝ) = (#(B \ A) : ℝ) / (#B : ℝ) := by
          rw [hcard]; field_simp [hBpos.ne']; ring
        nlinarith
      have hmul : ((#(B \ A) : ℝ) / (#B : ℝ)) * blockEnergy χ A ≤ (#(B \ A) : ℝ) := by
        have hle1 : blockEnergy χ A / (#B : ℝ) ≤ 1 := by
          rw [div_le_one hBpos]
          exact hE_le.trans (by linarith [Nat.cast_nonneg (α := ℝ) #(B \ A)])
        calc ((#(B \ A) : ℝ) / (#B : ℝ)) * blockEnergy χ A
            = (#(B \ A) : ℝ) * (blockEnergy χ A / (#B : ℝ)) := by ring
          _ ≤ (#(B \ A) : ℝ) * 1 := mul_le_mul_of_nonneg_left hle1 (Nat.cast_nonneg _)
          _ = (#(B \ A) : ℝ) := mul_one _
      linarith
    · rw [not_nonempty_iff_eq_empty.mp hA, blockEnergy_empty]
      linarith [blockEnergy_nonneg χ B, Nat.cast_nonneg (α := ℝ) #(B \ ∅)]
  · let f : Fin 2 → Finset α := fun i ↦ if i.val = 0 then A else B \ A
    have hdisj : ((univ : Finset (Fin 2)) : Set (Fin 2)).PairwiseDisjoint f := by
      intro i _ j _ hne
      fin_cases i <;> fin_cases j
      · exact (hne rfl).elim
      · simp only [f]; exact disjoint_sdiff
      · simp only [f]; exact disjoint_sdiff.symm
      · exact (hne rfl).elim
    have hcov : (univ : Finset (Fin 2)).biUnion f = B := by
      ext x
      simp only [mem_biUnion, mem_univ, true_and, Fin.exists_fin_two, f, Fin.val_zero, ite_true,
        Fin.val_one, one_ne_zero, ite_false, mem_sdiff]
      by_cases hx : x ∈ A
      · simp [hx, hAB hx]
      · simp [hx]
    have hle := blockEnergy_le_sum_of_disjoint_cover χ hdisj hcov
    rw [Fin.sum_univ_two] at hle
    simp only [f, Fin.val_zero, ite_true, Fin.val_one, one_ne_zero, ite_false] at hle
    have hrest : blockEnergy χ (B \ A) ≤ (#(B \ A) : ℝ) := blockEnergy_le_card χ (B \ A)
    linarith

/-- Unconditional `L¹` density stability under taking a subset `A ⊆ B`. -/
lemma card_mul_sum_abs_colorDensity_sub_le {q : ℕ} (χ : α → Fin q) {A B : Finset α}
    (hAB : A ⊆ B) :
    (#B : ℝ) * ∑ b : Fin q, |colorDensity χ B b - colorDensity χ A b| ≤ 2 * (#(B \ A) : ℝ) := by
  by_cases hA : A.Nonempty
  · have hB : B.Nonempty := hA.mono hAB
    have hApos : (0 : ℝ) < (#A : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hA)
    have hBpos : (0 : ℝ) < (#B : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hB)
    have hcard : (#B : ℝ) = (#A : ℝ) + (#(B \ A) : ℝ) := by
      have hnat : #A + #(B \ A) = #B := by
        rw [← card_union_of_disjoint disjoint_sdiff, union_sdiff_of_subset hAB]
      exact_mod_cast hnat.symm
    have hterm : ∀ b : Fin q,
        (#B : ℝ) * |colorDensity χ B b - colorDensity χ A b| ≤
          (#((B \ A).filter fun x ↦ χ x = b) : ℝ) +
            ((#(B \ A) : ℝ) / (#A : ℝ)) * (#(A.filter fun x ↦ χ x = b) : ℝ) := fun b ↦ by
      have hsplit : (#(B.filter fun x ↦ χ x = b) : ℝ) =
          (#(A.filter fun x ↦ χ x = b) : ℝ) + (#((B \ A).filter fun x ↦ χ x = b) : ℝ) := by
        have hEq : B.filter (fun x ↦ χ x = b) =
            A.filter (fun x ↦ χ x = b) ∪ (B \ A).filter (fun x ↦ χ x = b) := by
          rw [← filter_union, union_sdiff_of_subset hAB]
        rw [hEq, card_union_of_disjoint (disjoint_sdiff.mono (filter_subset _ _)
          (filter_subset _ _)), Nat.cast_add]
      have hmul_eq : (#B : ℝ) * (colorDensity χ B b - colorDensity χ A b) =
          (#((B \ A).filter fun x ↦ χ x = b) : ℝ) -
            ((#(B \ A) : ℝ) / (#A : ℝ)) * (#(A.filter fun x ↦ χ x = b) : ℝ) := by
        unfold colorDensity
        rw [mul_sub, mul_div_cancel₀ _ hBpos.ne', hsplit, hcard]
        field_simp [hApos.ne']
        ring
      rw [← abs_of_pos hBpos, ← abs_mul, hmul_eq]
      exact (abs_sub _ _).trans (by
        rw [abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (by positivity)])
    rw [mul_sum]
    calc (∑ b : Fin q, (#B : ℝ) * |colorDensity χ B b - colorDensity χ A b|)
        ≤ ∑ b : Fin q, ((#((B \ A).filter fun x ↦ χ x = b) : ℝ) +
            ((#(B \ A) : ℝ) / (#A : ℝ)) * (#(A.filter fun x ↦ χ x = b) : ℝ)) :=
          sum_le_sum fun b _ ↦ hterm b
      _ = (∑ b : Fin q, (#((B \ A).filter fun x ↦ χ x = b) : ℝ)) +
            ((#(B \ A) : ℝ) / (#A : ℝ)) * ∑ b : Fin q, (#(A.filter fun x ↦ χ x = b) : ℝ) := by
          rw [sum_add_distrib, ← mul_sum]
      _ = (#(B \ A) : ℝ) + ((#(B \ A) : ℝ) / (#A : ℝ)) * (#A : ℝ) := by
          have hsum : ∀ S : Finset α, (∑ b : Fin q, (#(S.filter fun x ↦ χ x = b) : ℝ)) = (#S : ℝ) :=
            fun S ↦ by
              rw [← Nat.cast_sum, ← card_biUnion]
              · congr 2; ext x; simp
              · intro b₁ _ b₂ _ hne
                exact Finset.disjoint_left.mpr fun x h₁ h₂ ↦
                  hne ((mem_filter.mp h₁).2.symm.trans (mem_filter.mp h₂).2)
          rw [hsum (B \ A), hsum A]
      _ = 2 * (#(B \ A) : ℝ) := by rw [div_mul_cancel₀ _ hApos.ne']; ring
  · rw [not_nonempty_iff_eq_empty.mp hA, sdiff_empty]
    simp only [colorDensity, filter_empty, card_empty, Nat.cast_zero, div_zero, sub_zero]
    have hle1 : (∑ b : Fin q, |(#(B.filter fun x ↦ χ x = b) : ℝ) / (#B : ℝ)|) ≤ 1 := by
      have heq : (∑ b : Fin q, |(#(B.filter fun x ↦ χ x = b) : ℝ) / (#B : ℝ)|) =
          ∑ b : Fin q, colorDensity χ B b :=
        sum_congr rfl fun b _ ↦ abs_of_nonneg (colorDensity_nonneg χ B b)
      rw [heq]; exact sum_colorDensity_le_one χ B
    calc (#B : ℝ) * ∑ b : Fin q, |(#(B.filter fun x ↦ χ x = b) : ℝ) / (#B : ℝ)|
        ≤ (#B : ℝ) * 1 := mul_le_mul_of_nonneg_left hle1 (Nat.cast_nonneg _)
      _ ≤ 2 * (#B : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) #B]

/-- Weighted Cauchy–Schwarz inequality without `Real.sqrt`. -/
lemma sq_sum_mul_le_sum_mul_sum_mul_sq {ι : Type*} (s : Finset ι) (w x : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) :
    (∑ i ∈ s, w i * x i) ^ 2 ≤ (∑ i ∈ s, w i) * ∑ i ∈ s, w i * x i ^ 2 := by
  have hnn : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, w i * w j * (x i - x j) ^ 2 :=
    sum_nonneg fun i hi ↦ sum_nonneg fun j hj ↦
      mul_nonneg (mul_nonneg (hw i hi) (hw j hj)) (sq_nonneg _)
  have hexp : (∑ i ∈ s, ∑ j ∈ s, w i * w j * (x i - x j) ^ 2) =
      2 * ((∑ i ∈ s, w i) * (∑ i ∈ s, w i * x i ^ 2) - (∑ i ∈ s, w i * x i) ^ 2) := by
    have hterm : ∀ i j, w i * w j * (x i - x j) ^ 2 =
        (w i * x i ^ 2) * w j - 2 * ((w i * x i) * (w j * x j)) + w i * (w j * x j ^ 2) :=
      fun _ _ ↦ by ring
    simp_rw [hterm, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul]
    ring
  linarith

lemma colorEnergy_le_one {q : ℕ} {Ω : Finset α} (χ : α → Fin q) {P : Finset (Finset α)}
    (hdisj : (P : Set (Finset α)).PairwiseDisjoint id) (hsub : P.biUnion id ⊆ Ω) :
    colorEnergy Ω χ P ≤ 1 := by
  unfold colorEnergy
  by_cases hΩ : Ω.Nonempty
  · have hpos : (0 : ℝ) < (#Ω : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hΩ)
    rw [div_le_one hpos]
    have hcard_u : (∑ B ∈ P, #B) = #(P.biUnion id) := (card_biUnion hdisj).symm
    calc rawEnergy χ P ≤ ∑ B ∈ P, (#B : ℝ) := sum_le_sum fun B _ ↦ blockEnergy_le_card χ B
      _ = (#(P.biUnion id) : ℝ) := by rw [← Nat.cast_sum, hcard_u]
      _ ≤ (#Ω : ℝ) := by exact_mod_cast card_le_card hsub
  · rw [not_nonempty_iff_eq_empty.mp hΩ, card_empty, Nat.cast_zero, div_zero]; norm_num

private lemma sum_card_sdiff_le {Ω Ω_good : Finset α} {P : Finset (Finset α)}
    (hdisj : (P : Set (Finset α)).PairwiseDisjoint id) (hsub : P.biUnion id ⊆ Ω) :
    (∑ B ∈ P, (#(B \ (B ∩ Ω_good)) : ℝ)) ≤ (#(Ω \ Ω_good) : ℝ) := by
  rw [← Nat.cast_sum]
  have hEq : ∀ B ∈ P, B \ (B ∩ Ω_good) = B \ Ω_good := fun B _ ↦ by ext x; simp
  rw [sum_congr rfl fun B hB ↦ congrArg card (hEq B hB), ← card_biUnion]
  · exact_mod_cast card_le_card fun x hx ↦ by
      rcases mem_biUnion.mp hx with ⟨B, hB, hxB⟩
      rcases mem_sdiff.mp hxB with ⟨hx1, hx2⟩
      exact mem_sdiff.mpr ⟨hsub (mem_biUnion.mpr ⟨B, hB, hx1⟩), hx2⟩
  · intro B₁ hB₁ B₂ hB₂ hne
    exact (hdisj hB₁ hB₂ hne).mono sdiff_subset sdiff_subset

private lemma partial_refines_fibers {Ω_good : Finset α} {P₁ P₂ : Finset (Finset α)}
    (hdisj₁ : (P₁ : Set (Finset α)).PairwiseDisjoint id)
    (hdisj₂ : (P₂ : Set (Finset α)).PairwiseDisjoint id)
    (hcov₂ : Ω_good ⊆ P₂.biUnion id)
    (href : ∀ C ∈ P₂, (C ∩ Ω_good).Nonempty → ∃ B ∈ P₁, C ∩ Ω_good ⊆ B) :
    let S (B : Finset α) : Finset (Finset α) :=
      P₂.filter fun C ↦ (C ∩ Ω_good).Nonempty ∧ C ∩ Ω_good ⊆ B
    (P₁ : Set (Finset α)).PairwiseDisjoint S ∧
    P₁.biUnion S ⊆ P₂ ∧
    (∀ B ∈ P₁, (S B).biUnion (fun C ↦ C ∩ Ω_good) = B ∩ Ω_good) ∧
    (∀ B ∈ P₁, ((S B : Set (Finset α))).PairwiseDisjoint (fun C ↦ C ∩ Ω_good)) := by
  classical
  dsimp only
  let S (B : Finset α) : Finset (Finset α) :=
    P₂.filter fun C ↦ (C ∩ Ω_good).Nonempty ∧ C ∩ Ω_good ⊆ B
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro B₁ hB₁ B₂ hB₂ hne
    exact Finset.disjoint_left.mpr fun C h₁ h₂ ↦ by
      obtain ⟨x, hx⟩ := (mem_filter.mp h₁).2.1
      exact Finset.disjoint_left.mp (hdisj₁ hB₁ hB₂ hne)
        ((mem_filter.mp h₁).2.2 hx) ((mem_filter.mp h₂).2.2 hx)
  · intro C hC
    rcases mem_biUnion.mp hC with ⟨_, _, hCS⟩
    exact (mem_filter.mp hCS).1
  · intro B hB
    ext x; simp only [mem_biUnion, mem_inter, mem_filter]
    refine ⟨fun ⟨C, ⟨_, _, hCB⟩, hxC, hxG⟩ ↦ ⟨hCB (mem_inter.mpr ⟨hxC, hxG⟩), hxG⟩,
      fun ⟨hxB, hxG⟩ ↦ ?_⟩
    rcases mem_biUnion.mp (hcov₂ hxG) with ⟨C, hC, hxC⟩
    have hne : (C ∩ Ω_good).Nonempty := ⟨x, mem_inter.mpr ⟨hxC, hxG⟩⟩
    obtain ⟨B', hB', hCB'⟩ := href C hC hne
    have hEq : B' = B := by
      by_contra hneq
      exact Finset.disjoint_left.mp (hdisj₁ hB' hB hneq)
        (hCB' (mem_inter.mpr ⟨hxC, hxG⟩)) hxB
    exact ⟨C, ⟨hC, hne, hEq ▸ hCB'⟩, hxC, hxG⟩
  · intro _ _ C₁ hC₁ C₂ hC₂ hne
    exact (hdisj₂ (mem_filter.mp hC₁).1 (mem_filter.mp hC₂).1 hne).mono
      inter_subset_left inter_subset_left

private lemma rawEnergy_sub_inter_le {q : ℕ} {Ω Ω_good : Finset α}
    (χ : α → Fin q) {P : Finset (Finset α)}
    (hdisj : (P : Set (Finset α)).PairwiseDisjoint id) (hsub : P.biUnion id ⊆ Ω) :
    rawEnergy χ P - ∑ B ∈ P, blockEnergy χ (B ∩ Ω_good) ≤ (#(Ω \ Ω_good) : ℝ) := by
  unfold rawEnergy
  rw [← sum_sub_distrib]
  exact (sum_le_sum fun B _ ↦ (le_abs_self _).trans
    (abs_blockEnergy_sub_le χ inter_subset_left)).trans (sum_card_sdiff_le hdisj hsub)

private lemma inter_sub_rawEnergy_le {q : ℕ} {Ω Ω_good : Finset α}
    (χ : α → Fin q) {P : Finset (Finset α)}
    (hdisj : (P : Set (Finset α)).PairwiseDisjoint id) (hsub : P.biUnion id ⊆ Ω) :
    (∑ C ∈ P, blockEnergy χ (C ∩ Ω_good)) - rawEnergy χ P ≤ (#(Ω \ Ω_good) : ℝ) := by
  unfold rawEnergy
  rw [← sum_sub_distrib]
  refine (sum_le_sum fun C _ ↦ ?_).trans (sum_card_sdiff_le hdisj hsub)
  rw [← neg_sub]
  exact (le_abs_self _).trans (by rw [abs_neg]; exact abs_blockEnergy_sub_le χ inter_subset_left)

/-- Partial refinement cannot decrease `rawEnergy` by more than `2 * #(Ω \ Ω_good)`. -/
lemma rawEnergy_sub_le_of_partial_refines {q : ℕ} {Ω Ω_good : Finset α}
    (χ : α → Fin q) {P₁ P₂ : Finset (Finset α)}
    (hdisj₁ : (P₁ : Set (Finset α)).PairwiseDisjoint id)
    (hdisj₂ : (P₂ : Set (Finset α)).PairwiseDisjoint id)
    (hsub₁ : P₁.biUnion id ⊆ Ω) (hsub₂ : P₂.biUnion id ⊆ Ω)
    (hcov₂ : Ω_good ⊆ P₂.biUnion id)
    (href : ∀ C ∈ P₂, (C ∩ Ω_good).Nonempty → ∃ B ∈ P₁, C ∩ Ω_good ⊆ B) :
    rawEnergy χ P₁ - rawEnergy χ P₂ ≤ 2 * (#(Ω \ Ω_good) : ℝ) := by
  classical
  let S (B : Finset α) : Finset (Finset α) :=
    P₂.filter fun C ↦ (C ∩ Ω_good).Nonempty ∧ C ∩ Ω_good ⊆ B
  obtain ⟨hS_disj, hS_sub, hB_cov, hS_disj_inter⟩ :=
    partial_refines_fibers hdisj₁ hdisj₂ hcov₂ href
  have hstep1 := rawEnergy_sub_inter_le (Ω_good := Ω_good) χ hdisj₁ hsub₁
  have hstep2 : (∑ B ∈ P₁, blockEnergy χ (B ∩ Ω_good)) ≤
      ∑ C ∈ P₂, blockEnergy χ (C ∩ Ω_good) := by
    calc (∑ B ∈ P₁, blockEnergy χ (B ∩ Ω_good))
        ≤ ∑ B ∈ P₁, ∑ C ∈ S B, blockEnergy χ (C ∩ Ω_good) :=
          sum_le_sum fun B hB ↦
            blockEnergy_le_sum_of_disjoint_cover χ (hS_disj_inter B hB) (hB_cov B hB)
      _ = ∑ C ∈ P₁.biUnion S, blockEnergy χ (C ∩ Ω_good) := (sum_biUnion hS_disj).symm
      _ ≤ ∑ C ∈ P₂, blockEnergy χ (C ∩ Ω_good) :=
          sum_le_sum_of_subset_of_nonneg hS_sub fun _ _ _ ↦ blockEnergy_nonneg χ _
  have hstep3 := inter_sub_rawEnergy_le (Ω_good := Ω_good) χ hdisj₂ hsub₂
  linarith

/-- Weighted `L¹`-stability under partial refinement: small energy increase forces the fine
blocks' color densities to agree in weighted `L¹` with their parent coarse blocks. -/
theorem weighted_l1_of_partial_refines {q : ℕ} {Ω Ω_good : Finset α}
    (χ : α → Fin q) {P₁ P₂ : Finset (Finset α)}
    (hdisj₁ : (P₁ : Set (Finset α)).PairwiseDisjoint id)
    (hdisj₂ : (P₂ : Set (Finset α)).PairwiseDisjoint id)
    (hsub₁ : P₁.biUnion id ⊆ Ω) (hsub₂ : P₂.biUnion id ⊆ Ω)
    (hcov₂ : Ω_good ⊆ P₂.biUnion id)
    (href : ∀ C ∈ P₂, (C ∩ Ω_good).Nonempty → ∃ B ∈ P₁, C ∩ Ω_good ⊆ B) :
    let S (B : Finset α) : Finset (Finset α) :=
      P₂.filter fun C ↦ (C ∩ Ω_good).Nonempty ∧ C ∩ Ω_good ⊆ B
    ∃ W : ℝ, 0 ≤ W ∧
      W ^ 2 ≤ (q : ℝ) * (#Ω : ℝ) *
        (rawEnergy χ P₂ - rawEnergy χ P₁ + 2 * (#(Ω \ Ω_good) : ℝ)) ∧
      (∑ B ∈ P₁, ∑ C ∈ S B, (#C : ℝ) *
          ∑ b : Fin q, |colorDensity χ C b - colorDensity χ B b|) ≤
        8 * (#(Ω \ Ω_good) : ℝ) + W := by
  classical
  dsimp only
  let S (B : Finset α) : Finset (Finset α) :=
    P₂.filter fun C ↦ (C ∩ Ω_good).Nonempty ∧ C ∩ Ω_good ⊆ B
  obtain ⟨hS_disj, hS_sub, hB_cov, hS_disj_inter⟩ :=
    partial_refines_fibers hdisj₁ hdisj₂ hcov₂ href
  let W : ℝ := ∑ B ∈ P₁, ∑ C ∈ S B, (#(C ∩ Ω_good) : ℝ) *
    ∑ b : Fin q, |colorDensity χ (C ∩ Ω_good) b - colorDensity χ (B ∩ Ω_good) b|
  refine ⟨W, sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦
      mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun _ _ ↦ abs_nonneg _), ?_, ?_⟩
  · -- Bound `W ^ 2` via weighted Cauchy–Schwarz over `(B, C, b)`.
    let idx : Finset ((Σ _ : Finset α, Finset α) × Fin q) :=
      (P₁.sigma fun B ↦ S B) ×ˢ (univ : Finset (Fin q))
    let w : (Σ _ : Finset α, Finset α) × Fin q → ℝ := fun p ↦ (#(p.1.2 ∩ Ω_good) : ℝ)
    let x : (Σ _ : Finset α, Finset α) × Fin q → ℝ := fun p ↦
      |colorDensity χ (p.1.2 ∩ Ω_good) p.2 - colorDensity χ (p.1.1 ∩ Ω_good) p.2|
    have hW_eq : W = ∑ p ∈ idx, w p * x p := by
      simp only [idx, sum_product, sum_sigma, W, w, x]
      exact sum_congr rfl fun B _ ↦ sum_congr rfl fun C _ ↦ mul_sum _ _ _
    have hw_sum : (∑ p ∈ idx, w p) ≤ (q : ℝ) * (#Ω : ℝ) := by
      simp only [idx, sum_product, sum_sigma, w, sum_const, card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      have hcard_B : ∀ B ∈ P₁, (∑ C ∈ S B, (#(C ∩ Ω_good) : ℝ)) = (#(B ∩ Ω_good) : ℝ) :=
        fun B hB ↦ by
          rw [← Nat.cast_sum, ← card_biUnion (hS_disj_inter B hB), hB_cov B hB]
      rw [sum_congr rfl hcard_B, ← Nat.cast_sum, ← card_biUnion]
      · exact_mod_cast card_le_card fun y hy ↦ by
          rcases mem_biUnion.mp hy with ⟨B, hB, hyB⟩
          exact hsub₁ (mem_biUnion.mpr ⟨B, hB, (mem_inter.mp hyB).1⟩)
      · intro B₁ hB₁ B₂ hB₂ hne
        exact (hdisj₁ hB₁ hB₂ hne).mono inter_subset_left inter_subset_left
    have hwx2_sum : (∑ p ∈ idx, w p * x p ^ 2) ≤
        rawEnergy χ P₂ - rawEnergy χ P₁ + 2 * (#(Ω \ Ω_good) : ℝ) := by
      have hLHS : (∑ p ∈ idx, w p * x p ^ 2) =
          ∑ B ∈ P₁, ((∑ C ∈ S B, blockEnergy χ (C ∩ Ω_good)) - blockEnergy χ (B ∩ Ω_good)) := by
        simp only [idx, sum_product, sum_sigma, w, x]
        refine sum_congr rfl fun B hB ↦ ?_
        rw [sum_blockEnergy_sub_eq χ (hS_disj_inter B hB) (hB_cov B hB)]
        refine sum_congr rfl fun C _ ↦ ?_
        rw [mul_sum]
        exact sum_congr rfl fun b _ ↦ by rw [sq_abs]
      rw [hLHS, sum_sub_distrib, ← sum_biUnion hS_disj]
      have hle2 : (∑ C ∈ P₁.biUnion S, blockEnergy χ (C ∩ Ω_good)) ≤
          ∑ C ∈ P₂, blockEnergy χ (C ∩ Ω_good) :=
        sum_le_sum_of_subset_of_nonneg hS_sub fun _ _ _ ↦ blockEnergy_nonneg χ _
      have hpert1 := rawEnergy_sub_inter_le (Ω_good := Ω_good) χ hdisj₁ hsub₁
      have hpert2 := inter_sub_rawEnergy_le (Ω_good := Ω_good) χ hdisj₂ hsub₂
      linarith
    rw [hW_eq]
    have hcs := sq_sum_mul_le_sum_mul_sum_mul_sq idx w x fun _ _ ↦ Nat.cast_nonneg _
    have hnn_sum : 0 ≤ ∑ p ∈ idx, w p * x p ^ 2 :=
      sum_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
    calc (∑ p ∈ idx, w p * x p) ^ 2
        ≤ (∑ p ∈ idx, w p) * ∑ p ∈ idx, w p * x p ^ 2 := hcs
      _ ≤ ((q : ℝ) * (#Ω : ℝ)) * (rawEnergy χ P₂ - rawEnergy χ P₁ + 2 * (#(Ω \ Ω_good) : ℝ)) :=
          mul_le_mul hw_sum hwx2_sum hnn_sum (by positivity)
  · -- Triangle inequality splitting into 3 terms + `W`.
    have hsum_sdiff_C : (∑ B ∈ P₁, ∑ C ∈ S B, (#(C \ (C ∩ Ω_good)) : ℝ)) ≤
        (#(Ω \ Ω_good) : ℝ) := by
      rw [← sum_biUnion hS_disj]
      exact (sum_le_sum_of_subset_of_nonneg hS_sub fun _ _ _ ↦ Nat.cast_nonneg _).trans
        (sum_card_sdiff_le hdisj₂ hsub₂)
    have hsum_sdiff_B : (∑ B ∈ P₁, (#(B \ (B ∩ Ω_good)) : ℝ)) ≤ (#(Ω \ Ω_good) : ℝ) :=
      sum_card_sdiff_le hdisj₁ hsub₁
    have hpt : ∀ B ∈ P₁, ∀ C ∈ S B,
        (#C : ℝ) * (∑ b : Fin q, |colorDensity χ C b - colorDensity χ B b|) ≤
          6 * (#(C \ (C ∩ Ω_good)) : ℝ) +
          (#(C ∩ Ω_good) : ℝ) *
            (∑ b : Fin q, |colorDensity χ (C ∩ Ω_good) b - colorDensity χ (B ∩ Ω_good) b|) +
          (#(C ∩ Ω_good) : ℝ) *
            (∑ b : Fin q, |colorDensity χ B b - colorDensity χ (B ∩ Ω_good) b|) := fun B _ C _ ↦ by
      have hCsplit : (#C : ℝ) = (#(C ∩ Ω_good) : ℝ) + (#(C \ (C ∩ Ω_good)) : ℝ) := by
        have hnat : #(C ∩ Ω_good) + #(C \ (C ∩ Ω_good)) = #C := by
          rw [← card_union_of_disjoint disjoint_sdiff, union_sdiff_of_subset inter_subset_left]
        exact_mod_cast hnat.symm
      have htri : (∑ b : Fin q, |colorDensity χ C b - colorDensity χ B b|) ≤
          (∑ b : Fin q, |colorDensity χ C b - colorDensity χ (C ∩ Ω_good) b|) +
          (∑ b : Fin q, |colorDensity χ (C ∩ Ω_good) b - colorDensity χ (B ∩ Ω_good) b|) +
          (∑ b : Fin q, |colorDensity χ B b - colorDensity χ (B ∩ Ω_good) b|) := by
        rw [← sum_add_distrib, ← sum_add_distrib]
        refine sum_le_sum fun b _ ↦ ?_
        have h1 := abs_sub_le (colorDensity χ C b) (colorDensity χ (C ∩ Ω_good) b)
          (colorDensity χ B b)
        have h2 := abs_sub_le (colorDensity χ (C ∩ Ω_good) b) (colorDensity χ (B ∩ Ω_good) b)
          (colorDensity χ B b)
        rw [abs_sub_comm (colorDensity χ (B ∩ Ω_good) b)] at h2
        linarith
      have hL1_le2 : ∀ X Y : Finset α,
          (∑ b : Fin q, |colorDensity χ X b - colorDensity χ Y b|) ≤ 2 := fun X Y ↦ by
        calc (∑ b : Fin q, |colorDensity χ X b - colorDensity χ Y b|)
            ≤ ∑ b : Fin q, (colorDensity χ X b + colorDensity χ Y b) :=
              sum_le_sum fun b _ ↦ (abs_sub _ _).trans (by
                rw [abs_of_nonneg (colorDensity_nonneg χ X b),
                  abs_of_nonneg (colorDensity_nonneg χ Y b)])
          _ = (∑ b : Fin q, colorDensity χ X b) + ∑ b : Fin q, colorDensity χ Y b :=
              sum_add_distrib
          _ ≤ 1 + 1 := add_le_add (sum_colorDensity_le_one χ X) (sum_colorDensity_le_one χ Y)
          _ = 2 := by norm_num
      have ht1 :=
        card_mul_sum_abs_colorDensity_sub_le χ (inter_subset_left (s₁ := C) (s₂ := Ω_good))
      have ht2 := mul_le_mul_of_nonneg_left (hL1_le2 (C ∩ Ω_good) (B ∩ Ω_good))
        (Nat.cast_nonneg (α := ℝ) #(C \ (C ∩ Ω_good)))
      have ht3 := mul_le_mul_of_nonneg_left (hL1_le2 B (B ∩ Ω_good))
        (Nat.cast_nonneg (α := ℝ) #(C \ (C ∩ Ω_good)))
      have hmul := mul_le_mul_of_nonneg_left htri (Nat.cast_nonneg (α := ℝ) #C)
      rw [mul_add, mul_add] at hmul
      have hsp2 : (#C : ℝ) * (∑ b : Fin q,
            |colorDensity χ (C ∩ Ω_good) b - colorDensity χ (B ∩ Ω_good) b|) =
          (#(C ∩ Ω_good) : ℝ) * (∑ b : Fin q,
            |colorDensity χ (C ∩ Ω_good) b - colorDensity χ (B ∩ Ω_good) b|) +
          (#(C \ (C ∩ Ω_good)) : ℝ) * (∑ b : Fin q,
            |colorDensity χ (C ∩ Ω_good) b - colorDensity χ (B ∩ Ω_good) b|) := by
        rw [hCsplit, add_mul]
      have hsp3 : (#C : ℝ) * (∑ b : Fin q,
            |colorDensity χ B b - colorDensity χ (B ∩ Ω_good) b|) =
          (#(C ∩ Ω_good) : ℝ) * (∑ b : Fin q,
            |colorDensity χ B b - colorDensity χ (B ∩ Ω_good) b|) +
          (#(C \ (C ∩ Ω_good)) : ℝ) * (∑ b : Fin q,
            |colorDensity χ B b - colorDensity χ (B ∩ Ω_good) b|) := by
        rw [hCsplit, add_mul]
      linarith
    have ht3_sum : (∑ B ∈ P₁, ∑ C ∈ S B, (#(C ∩ Ω_good) : ℝ) *
          ∑ b : Fin q, |colorDensity χ B b - colorDensity χ (B ∩ Ω_good) b|) ≤
        2 * (#(Ω \ Ω_good) : ℝ) := by
      calc (∑ B ∈ P₁, ∑ C ∈ S B, (#(C ∩ Ω_good) : ℝ) *
              ∑ b : Fin q, |colorDensity χ B b - colorDensity χ (B ∩ Ω_good) b|)
          = ∑ B ∈ P₁, (∑ C ∈ S B, (#(C ∩ Ω_good) : ℝ)) *
              ∑ b : Fin q, |colorDensity χ B b - colorDensity χ (B ∩ Ω_good) b| :=
            sum_congr rfl fun _ _ ↦ (sum_mul _ _ _).symm
        _ ≤ ∑ B ∈ P₁, (#B : ℝ) *
              ∑ b : Fin q, |colorDensity χ B b - colorDensity χ (B ∩ Ω_good) b| := by
            refine sum_le_sum fun B hB ↦ mul_le_mul_of_nonneg_right ?_
              (sum_nonneg fun _ _ ↦ abs_nonneg _)
            rw [← Nat.cast_sum, ← card_biUnion (hS_disj_inter B hB), hB_cov B hB]
            exact_mod_cast card_le_card inter_subset_left
        _ ≤ ∑ B ∈ P₁, 2 * (#(B \ (B ∩ Ω_good)) : ℝ) :=
            sum_le_sum fun B _ ↦ card_mul_sum_abs_colorDensity_sub_le χ inter_subset_left
        _ = 2 * ∑ B ∈ P₁, (#(B \ (B ∩ Ω_good)) : ℝ) := (mul_sum _ _ _).symm
        _ ≤ 2 * (#(Ω \ Ω_good) : ℝ) := mul_le_mul_of_nonneg_left hsum_sdiff_B (by norm_num)
    calc (∑ B ∈ P₁, ∑ C ∈ S B, (#C : ℝ) *
            ∑ b : Fin q, |colorDensity χ C b - colorDensity χ B b|)
        ≤ ∑ B ∈ P₁, ∑ C ∈ S B, (6 * (#(C \ (C ∩ Ω_good)) : ℝ) +
            (#(C ∩ Ω_good) : ℝ) *
              (∑ b : Fin q, |colorDensity χ (C ∩ Ω_good) b - colorDensity χ (B ∩ Ω_good) b|) +
            (#(C ∩ Ω_good) : ℝ) *
              (∑ b : Fin q, |colorDensity χ B b - colorDensity χ (B ∩ Ω_good) b|)) :=
          sum_le_sum fun B hB ↦ sum_le_sum fun C hC ↦ hpt B hB C hC
      _ = 6 * (∑ B ∈ P₁, ∑ C ∈ S B, (#(C \ (C ∩ Ω_good)) : ℝ)) + W +
            (∑ B ∈ P₁, ∑ C ∈ S B, (#(C ∩ Ω_good) : ℝ) *
              ∑ b : Fin q, |colorDensity χ B b - colorDensity χ (B ∩ Ω_good) b|) := by
          simp_rw [sum_add_distrib, ← mul_sum]; rfl
      _ ≤ 6 * (#(Ω \ Ω_good) : ℝ) + W + 2 * (#(Ω \ Ω_good) : ℝ) := by linarith
      _ = 8 * (#(Ω \ Ω_good) : ℝ) + W := by ring

/-- Single-block energy increment: splitting `B` along an irregular subset `U ⊆ B` increases
`blockEnergy` by at least `δ ^ 3 * #B`. -/
lemma blockEnergy_boost_of_irregular {q : ℕ} (χ : α → Fin q) {B U : Finset α}
    (hUB : U ⊆ B) {δ : ℝ} (hδ : 0 ≤ δ)
    (hbig : δ * (#B : ℝ) ≤ (#U : ℝ))
    {b₀ : Fin q} (hdev : δ ≤ |colorDensity χ U b₀ - colorDensity χ B b₀|) :
    blockEnergy χ B + δ ^ 3 * (#B : ℝ) ≤ blockEnergy χ U + blockEnergy χ (B \ U) := by
  let f : Fin 2 → Finset α := fun i ↦ if i.val = 0 then U else B \ U
  have hdisj : ((univ : Finset (Fin 2)) : Set (Fin 2)).PairwiseDisjoint f := by
    intro i _ j _ hne
    fin_cases i <;> fin_cases j
    · exact (hne rfl).elim
    · simp only [f]; exact disjoint_sdiff
    · simp only [f]; exact disjoint_sdiff.symm
    · exact (hne rfl).elim
  have hcov : (univ : Finset (Fin 2)).biUnion f = B := by
    ext x
    simp only [mem_biUnion, mem_univ, true_and, Fin.exists_fin_two, f, Fin.val_zero, ite_true,
      Fin.val_one, one_ne_zero, ite_false, mem_sdiff]
    by_cases hx : x ∈ U
    · simp [hx, hUB hx]
    · simp [hx]
  have hvar := sum_blockEnergy_sub_eq χ hdisj hcov
  rw [Fin.sum_univ_two, Fin.sum_univ_two] at hvar
  simp only [f, Fin.val_zero, ite_true, Fin.val_one, one_ne_zero, ite_false] at hvar
  have hnn1 : 0 ≤ (#(B \ U) : ℝ) *
      ∑ b : Fin q, (colorDensity χ (B \ U) b - colorDensity χ B b) ^ 2 :=
    mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hterm : δ ^ 2 ≤ ∑ b : Fin q, (colorDensity χ U b - colorDensity χ B b) ^ 2 := by
    calc δ ^ 2 ≤ |colorDensity χ U b₀ - colorDensity χ B b₀| ^ 2 :=
          pow_le_pow_left₀ hδ hdev 2
      _ = (colorDensity χ U b₀ - colorDensity χ B b₀) ^ 2 := sq_abs _
      _ ≤ ∑ b : Fin q, (colorDensity χ U b - colorDensity χ B b) ^ 2 :=
          single_le_sum (f := fun b ↦ (colorDensity χ U b - colorDensity χ B b) ^ 2)
            (fun _ _ ↦ sq_nonneg _) (mem_univ b₀)
  have hmul : δ ^ 3 * (#B : ℝ) ≤
      (#U : ℝ) * ∑ b : Fin q, (colorDensity χ U b - colorDensity χ B b) ^ 2 := by
    calc δ ^ 3 * (#B : ℝ) = (δ * (#B : ℝ)) * δ ^ 2 := by ring
      _ ≤ (#U : ℝ) * ∑ b : Fin q, (colorDensity χ U b - colorDensity χ B b) ^ 2 :=
          mul_le_mul hbig hterm (sq_nonneg δ) (Nat.cast_nonneg _)
  linarith

/-- Partition-level energy increment under partial refinement when every irregular block `B ∈ P_bad`
has a witness subset `U ⊆ B` refined by `P₂` on `Ω_good`. -/
theorem rawEnergy_boost_of_partial_refines_irregular {q : ℕ} {Ω Ω_good : Finset α}
    (χ : α → Fin q) {P₁ P₂ P_bad : Finset (Finset α)}
    (hdisj₁ : (P₁ : Set (Finset α)).PairwiseDisjoint id)
    (hdisj₂ : (P₂ : Set (Finset α)).PairwiseDisjoint id)
    (hsub₁ : P₁.biUnion id ⊆ Ω) (hsub₂ : P₂.biUnion id ⊆ Ω)
    (hcov₂ : Ω_good ⊆ P₂.biUnion id) (hbad_sub : P_bad ⊆ P₁)
    (href : ∀ C ∈ P₂, (C ∩ Ω_good).Nonempty → ∃ B ∈ P₁, C ∩ Ω_good ⊆ B)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hwit : ∀ B ∈ P_bad, ∃ U ⊆ B, ∃ b₀ : Fin q,
      δ * (#B : ℝ) ≤ (#U : ℝ) ∧
      δ ≤ |colorDensity χ U b₀ - colorDensity χ B b₀| ∧
      ∀ C ∈ P₂, (C ∩ Ω_good).Nonempty → C ∩ Ω_good ⊆ B →
        (C ∩ Ω_good ⊆ U ∨ Disjoint (C ∩ Ω_good) U)) :
    rawEnergy χ P₁ + δ ^ 3 * (∑ B ∈ P_bad, (#B : ℝ)) ≤
      rawEnergy χ P₂ + 2 * (#(Ω \ Ω_good) : ℝ) := by
  classical
  let S (B : Finset α) : Finset (Finset α) :=
    P₂.filter fun C ↦ (C ∩ Ω_good).Nonempty ∧ C ∩ Ω_good ⊆ B
  obtain ⟨hS_disj, hS_sub, hB_cov, hS_disj_inter⟩ :=
    partial_refines_fibers hdisj₁ hdisj₂ hcov₂ href
  have hblock : ∀ B ∈ P₁,
      blockEnergy χ B + (if B ∈ P_bad then δ ^ 3 * (#B : ℝ) else 0) ≤
        (∑ C ∈ S B, blockEnergy χ (C ∩ Ω_good)) + (#(B \ (B ∩ Ω_good)) : ℝ) := fun B hB ↦ by
    by_cases hBbad : B ∈ P_bad
    · simp only [hBbad, ite_true]
      obtain ⟨U, hUB, b₀, hbig, hdev, hsplit⟩ := hwit B hBbad
      have hboost := blockEnergy_boost_of_irregular χ hUB hδ hbig hdev
      let SU := (S B).filter fun C ↦ C ∩ Ω_good ⊆ U
      let Sc := (S B).filter fun C ↦ ¬(C ∩ Ω_good ⊆ U)
      have hSU_cov : SU.biUnion (fun C ↦ C ∩ Ω_good) = U ∩ Ω_good := by
        ext x; simp only [mem_biUnion, mem_inter, SU, mem_filter]
        refine ⟨fun ⟨C, ⟨_, hCU⟩, hxC, hxG⟩ ↦ ⟨hCU (mem_inter.mpr ⟨hxC, hxG⟩), hxG⟩,
          fun ⟨hxU, hxG⟩ ↦ ?_⟩
        have hxBG : x ∈ B ∩ Ω_good := mem_inter.mpr ⟨hUB hxU, hxG⟩
        rw [← hB_cov B hB] at hxBG
        rcases mem_biUnion.mp hxBG with ⟨C, hCS, hxCG⟩
        rcases mem_filter.mp hCS with ⟨hC, hne, hCB⟩
        have hCU : C ∩ Ω_good ⊆ U := by
          rcases hsplit C hC hne hCB with h | hdisjU
          · exact h
          · exact (Finset.disjoint_left.mp hdisjU hxCG hxU).elim
        exact ⟨C, ⟨hCS, hCU⟩, (mem_inter.mp hxCG).1, hxG⟩
      have hSc_cov : Sc.biUnion (fun C ↦ C ∩ Ω_good) = (B \ U) ∩ Ω_good := by
        ext x; simp only [mem_biUnion, mem_inter, mem_sdiff, Sc, mem_filter]
        refine ⟨fun ⟨C, ⟨hCS, hnotU⟩, hxC, hxG⟩ ↦ ?_, fun ⟨⟨hxB, hxnotU⟩, hxG⟩ ↦ ?_⟩
        · rcases mem_filter.mp hCS with ⟨hC, hne, hCB⟩
          have hxCG : x ∈ C ∩ Ω_good := mem_inter.mpr ⟨hxC, hxG⟩
          have hdisjU : Disjoint (C ∩ Ω_good) U :=
            (hsplit C hC hne hCB).resolve_left hnotU
          exact ⟨⟨hCB hxCG, fun hxU ↦ Finset.disjoint_left.mp hdisjU hxCG hxU⟩, hxG⟩
        · have hxBG : x ∈ B ∩ Ω_good := mem_inter.mpr ⟨hxB, hxG⟩
          rw [← hB_cov B hB] at hxBG
          rcases mem_biUnion.mp hxBG with ⟨C, hCS, hxCG⟩
          have hnotU : ¬(C ∩ Ω_good ⊆ U) := fun h ↦ hxnotU (h hxCG)
          exact ⟨C, ⟨hCS, hnotU⟩, (mem_inter.mp hxCG).1, hxG⟩
      have hU_le : blockEnergy χ (U ∩ Ω_good) ≤ ∑ C ∈ SU, blockEnergy χ (C ∩ Ω_good) :=
        blockEnergy_le_sum_of_disjoint_cover χ
          ((hS_disj_inter B hB).subset (filter_subset _ _)) hSU_cov
      have hBU_le : blockEnergy χ ((B \ U) ∩ Ω_good) ≤ ∑ C ∈ Sc, blockEnergy χ (C ∩ Ω_good) :=
        blockEnergy_le_sum_of_disjoint_cover χ
          ((hS_disj_inter B hB).subset (filter_subset _ _)) hSc_cov
      have hpertU : blockEnergy χ U - blockEnergy χ (U ∩ Ω_good) ≤ (#(U \ (U ∩ Ω_good)) : ℝ) :=
        (le_abs_self _).trans (abs_blockEnergy_sub_le χ inter_subset_left)
      have hpertBU : blockEnergy χ (B \ U) - blockEnergy χ ((B \ U) ∩ Ω_good) ≤
          (#((B \ U) \ ((B \ U) ∩ Ω_good)) : ℝ) :=
        (le_abs_self _).trans (abs_blockEnergy_sub_le χ inter_subset_left)
      have hsumS : (∑ C ∈ SU, blockEnergy χ (C ∩ Ω_good)) +
          (∑ C ∈ Sc, blockEnergy χ (C ∩ Ω_good)) = ∑ C ∈ S B, blockEnergy χ (C ∩ Ω_good) :=
        sum_filter_add_sum_filter_not (S B) (fun C ↦ C ∩ Ω_good ⊆ U) _
      have hsdiff_eq : (#(U \ (U ∩ Ω_good)) : ℝ) + (#((B \ U) \ ((B \ U) ∩ Ω_good)) : ℝ) =
          (#(B \ (B ∩ Ω_good)) : ℝ) := by
        rw [← Nat.cast_add, ← card_union_of_disjoint]
        · congr 2; ext x; simp only [mem_union, mem_sdiff, mem_inter]
          by_cases hxU : x ∈ U
          · simp [hxU, hUB hxU]
          · simp [hxU]
        · exact disjoint_sdiff.mono sdiff_subset sdiff_subset
      linarith
    · simp only [hBbad, ite_false, add_zero]
      have hpert : blockEnergy χ B - blockEnergy χ (B ∩ Ω_good) ≤ (#(B \ (B ∩ Ω_good)) : ℝ) :=
        (le_abs_self _).trans (abs_blockEnergy_sub_le χ inter_subset_left)
      have hle : blockEnergy χ (B ∩ Ω_good) ≤ ∑ C ∈ S B, blockEnergy χ (C ∩ Ω_good) :=
        blockEnergy_le_sum_of_disjoint_cover χ (hS_disj_inter B hB) (hB_cov B hB)
      linarith
  have hsum_all := sum_le_sum hblock
  rw [sum_add_distrib, sum_add_distrib, ← sum_biUnion hS_disj] at hsum_all
  have hbad_eq : (∑ B ∈ P₁, if B ∈ P_bad then δ ^ 3 * (#B : ℝ) else 0) =
      δ ^ 3 * ∑ B ∈ P_bad, (#B : ℝ) := by
    rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hbad_sub, mul_sum]
  have hle_C : (∑ C ∈ P₁.biUnion S, blockEnergy χ (C ∩ Ω_good)) ≤
      ∑ C ∈ P₂, blockEnergy χ (C ∩ Ω_good) :=
    sum_le_sum_of_subset_of_nonneg hS_sub fun _ _ _ ↦ blockEnergy_nonneg χ _
  have hpert2 := inter_sub_rawEnergy_le (Ω_good := Ω_good) χ hdisj₂ hsub₂
  have hpert1 : (∑ B ∈ P₁, (#(B \ (B ∩ Ω_good)) : ℝ)) ≤ (#(Ω \ Ω_good) : ℝ) :=
    sum_card_sdiff_le hdisj₁ hsub₁
  unfold rawEnergy at hpert2 ⊢
  linarith

/-- Exact binomial extension bound: if at most an `η`-fraction of `j`-subsets of `V` lie in
`E_bad`, then at most an `η * k.choose j`-fraction of `k`-subsets of `V` contain a member of
`E_bad`. -/
lemma card_extensions_le_choose_mul {V : Type*} [Fintype V] [DecidableEq V]
    {j k : ℕ} (hjk : j ≤ k) {E_bad : Finset (Finset V)}
    (hE_sub : E_bad ⊆ (univ : Finset V).powersetCard j)
    {η : ℝ} (hη : 0 ≤ η)
    (hE_card : (#E_bad : ℝ) ≤ η * ((Fintype.card V).choose j : ℝ)) :
    (#(((univ : Finset V).powersetCard k).filter fun e ↦ ∃ f ∈ E_bad, f ⊆ e) : ℝ) ≤
      η * (k.choose j : ℝ) * ((Fintype.card V).choose k : ℝ) := by
  set n := Fintype.card V
  by_cases hkn : k ≤ n
  · have hsub : ((univ : Finset V).powersetCard k).filter (fun e ↦ ∃ f ∈ E_bad, f ⊆ e) ⊆
        E_bad.biUnion fun f ↦ ((univ : Finset V).powersetCard k).filter fun e ↦ f ⊆ e := by
      intro e he
      rcases mem_filter.mp he with ⟨heP, f, hf, hfe⟩
      exact mem_biUnion.mpr ⟨f, hf, mem_filter.mpr ⟨heP, hfe⟩⟩
    have hfiber : ∀ f ∈ E_bad,
        #(((univ : Finset V).powersetCard k).filter fun e ↦ f ⊆ e) = (n - j).choose (k - j) := by
      intro f hf
      have hfcard : #f = j := (mem_powersetCard.mp (hE_sub hf)).2
      have hbij : #(((univ : Finset V).powersetCard k).filter fun e ↦ f ⊆ e) =
          #((univ \ f).powersetCard (k - j)) := by
        refine card_bij (fun e _ ↦ e \ f) (fun e he ↦ ?_) (fun e₁ he₁ e₂ he₂ hEq ↦ ?_)
          (fun g hg ↦ ?_)
        · rcases mem_filter.mp he with ⟨heP, hfe⟩
          exact mem_powersetCard.mpr ⟨sdiff_subset_sdiff (subset_univ _) Subset.rfl,
            by rw [card_sdiff_of_subset hfe, (mem_powersetCard.mp heP).2, hfcard]⟩
        · have h1 := union_sdiff_of_subset (mem_filter.mp he₁).2
          have h2 := union_sdiff_of_subset (mem_filter.mp he₂).2
          rw [← h1, ← h2, hEq]
        · rcases mem_powersetCard.mp hg with ⟨hgsub, hgcard⟩
          have hdisj : Disjoint f g :=
            Finset.disjoint_left.mpr fun v hvf hvg ↦ (mem_sdiff.mp (hgsub hvg)).2 hvf
          refine ⟨f ∪ g, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩,
            subset_union_left⟩, ?_⟩
          · rw [card_union_of_disjoint hdisj, hfcard, hgcard]; omega
          · exact union_sdiff_cancel_left hdisj
      rw [hbij, card_powersetCard, card_sdiff_of_subset (subset_univ _), card_univ, hfcard]
    have hnat : #(((univ : Finset V).powersetCard k).filter fun e ↦ ∃ f ∈ E_bad, f ⊆ e) ≤
        #E_bad * (n - j).choose (k - j) := by
      calc #(((univ : Finset V).powersetCard k).filter fun e ↦ ∃ f ∈ E_bad, f ⊆ e)
          ≤ #(E_bad.biUnion fun f ↦ ((univ : Finset V).powersetCard k).filter fun e ↦ f ⊆ e) :=
            card_le_card hsub
        _ ≤ ∑ f ∈ E_bad, #(((univ : Finset V).powersetCard k).filter fun e ↦ f ⊆ e) :=
            card_biUnion_le
        _ = ∑ _f ∈ E_bad, (n - j).choose (k - j) := sum_congr rfl hfiber
        _ = #E_bad * (n - j).choose (k - j) := by rw [sum_const, smul_eq_mul]
    have hbinom : n.choose j * (n - j).choose (k - j) = k.choose j * n.choose k :=
      (Nat.choose_mul hjk).symm.trans (mul_comm _ _)
    calc (#(((univ : Finset V).powersetCard k).filter fun e ↦ ∃ f ∈ E_bad, f ⊆ e) : ℝ)
        ≤ (#E_bad : ℝ) * ((n - j).choose (k - j) : ℝ) := by exact_mod_cast hnat
      _ ≤ (η * (n.choose j : ℝ)) * ((n - j).choose (k - j) : ℝ) :=
          mul_le_mul_of_nonneg_right hE_card (Nat.cast_nonneg _)
      _ = η * ((n.choose j * (n - j).choose (k - j) : ℕ) : ℝ) := by rw [Nat.cast_mul]; ring
      _ = η * ((k.choose j * n.choose k : ℕ) : ℝ) := by rw [hbinom]
      _ = η * (k.choose j : ℝ) * (n.choose k : ℝ) := by rw [Nat.cast_mul]; ring
  · have hemp : ((univ : Finset V).powersetCard k).filter (fun e ↦ ∃ f ∈ E_bad, f ⊆ e) = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun e he ↦ ?_
      have hle := card_le_univ e
      have hcard := (mem_powersetCard.mp (mem_filter.mp he).1).2
      omega
    rw [hemp, card_empty, Nat.cast_zero]
    positivity

/-- Non-crossing `j`-sets as a fraction of `(Fintype.card V).choose j` for an equipartition. -/
lemma card_powersetCard_sdiff_crossEdges_le_choose {V : Type*} [Fintype V] [DecidableEq V]
    {P₁ : Finpartition (univ : Finset V)} (hEq : P₁.IsEquipartition) (hpos : 0 < #P₁.parts)
    {j : ℕ} (hj : 2 ≤ j) (hn : 2 * j ≤ Fintype.card V) :
    (#((univ : Finset V).powersetCard j \ crossEdges P₁ j) : ℝ) ≤
      ((2 : ℝ) ^ j * (j.factorial : ℝ) / (#P₁.parts : ℝ)) *
        ((Fintype.card V).choose j : ℝ) := by
  have h1 := card_powersetCard_sdiff_crossEdges_le hEq hpos hj
  have h2 := choose_ge_pow_div_factorial hn
  have hpow : (Fintype.card V : ℝ) ^ j ≤
      (2 : ℝ) ^ j * (j.factorial : ℝ) * ((Fintype.card V).choose j : ℝ) := by
    rw [div_pow] at h2
    have hfact_pos : (0 : ℝ) < (j.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos j)
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
    rw [div_le_iff₀ hfact_pos, div_le_iff₀ h2pos] at h2
    linarith
  have htpos : (0 : ℝ) < (#P₁.parts : ℝ) := Nat.cast_pos.mpr hpos
  calc (#((univ : Finset V).powersetCard j \ crossEdges P₁ j) : ℝ)
      ≤ (Fintype.card V : ℝ) ^ j / (#P₁.parts : ℝ) := h1
    _ ≤ ((2 : ℝ) ^ j * (j.factorial : ℝ) * ((Fintype.card V).choose j : ℝ)) / (#P₁.parts : ℝ) :=
        div_le_div_of_nonneg_right hpow htpos.le
    _ = ((2 : ℝ) ^ j * (j.factorial : ℝ) / (#P₁.parts : ℝ)) * ((Fintype.card V).choose j : ℝ) := by
        ring

end ColorEnergy

/-! ### Canonical Parameter Bounds, Probability Rounding, and Colored Regularity Interface -/

section CanonicalParamsAndRounding

/-- Normalized parameter vector `a : ℕ → ℕ` supported on `Icc 1 (k - 1)` with values in `[1, T]`. -/
def IsCanonVec (k T : ℕ) (a : ℕ → ℕ) : Prop :=
  (∀ i ∈ Icc 1 (k - 1), 1 ≤ a i ∧ a i ≤ T) ∧ (∀ i, i ∉ Icc 1 (k - 1) → a i = 1)

lemma IsCanonVec.mono {k T₁ T₂ : ℕ} {a : ℕ → ℕ} (h : IsCanonVec k T₁ a) (hle : T₁ ≤ T₂) :
    IsCanonVec k T₂ a :=
  ⟨fun i hi ↦ ⟨(h.1 i hi).1, (h.1 i hi).2.trans hle⟩, h.2⟩

lemma IsCanonVec.ge_one {k T : ℕ} {a : ℕ → ℕ} (h : IsCanonVec k T a) :
    ∀ i ∈ Icc 1 (k - 1), 1 ≤ a i :=
  fun i hi ↦ (h.1 i hi).1

lemma isCanonVec_update_top {k T L : ℕ} (hk : 2 ≤ k) (hL : 1 ≤ L) {a' : ℕ → ℕ}
    (ha' : IsCanonVec (k - 1) T a') :
    IsCanonVec k (max T L) (Function.update a' (k - 1) L) := by
  refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · by_cases hik : i = k - 1
    · subst hik; rw [Function.update_self]; exact ⟨hL, le_max_right T L⟩
    · rw [Function.update_of_ne hik]
      have hi' : i ∈ Icc 1 (k - 1 - 1) := by
        rcases mem_Icc.mp hi with ⟨h1, h2⟩; exact mem_Icc.mpr ⟨h1, by omega⟩
      exact ⟨(ha'.1 i hi').1, (ha'.1 i hi').2.trans (le_max_left T L)⟩
  · have hik : i ≠ k - 1 := fun h ↦ hi (h ▸ mem_Icc.mpr ⟨by omega, le_rfl⟩)
    rw [Function.update_of_ne hik]
    exact ha'.2 i fun h ↦ hi (mem_Icc.mpr ⟨(mem_Icc.mp h).1, by have := (mem_Icc.mp h).2; omega⟩)

/-- Canonical vector constructed from a `Fin (k - 1) → Fin T` tuple (shifted by `+ 1`). -/
def canonVecOfFin (k T : ℕ) (v : Fin (k - 1) → Fin T) : ℕ → ℕ :=
  fun i ↦ if h : 1 ≤ i ∧ i ≤ k - 1 then (v ⟨i - 1, by omega⟩).val + 1 else 1

lemma exists_fin_of_isCanonVec {k T : ℕ} {a : ℕ → ℕ} (ha : IsCanonVec k T a) :
    ∃ v : Fin (k - 1) → Fin T, canonVecOfFin k T v = a := by
  refine ⟨fun idx ↦ ⟨a (idx.val + 1) - 1, ?_⟩, funext fun i ↦ ?_⟩
  · have hi : idx.val + 1 ∈ Icc 1 (k - 1) := mem_Icc.mpr ⟨by omega, by omega⟩
    have := ha.1 _ hi; omega
  · simp only [canonVecOfFin]
    split_ifs with h
    · have hi : i ∈ Icc 1 (k - 1) := mem_Icc.mpr h
      have h1 := (ha.1 i hi).1
      have hEq : i - 1 + 1 = i := by omega
      rw [hEq]; omega
    · exact (ha.2 i fun hi ↦ h (mem_Icc.mp hi)).symm

lemma isCanonVec_canonVecOfFin {k T : ℕ} (v : Fin (k - 1) → Fin T) :
    IsCanonVec k T (canonVecOfFin k T v) := by
  refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · simp only [canonVecOfFin, mem_Icc.mp hi, and_self, dite_true]
    have hlt := (v ⟨i - 1, by have := (mem_Icc.mp hi).1; have := (mem_Icc.mp hi).2; omega⟩).isLt
    exact ⟨Nat.succ_pos _, hlt⟩
  · simp only [canonVecOfFin, show ¬(1 ≤ i ∧ i ≤ k - 1) from fun h ↦ hi (mem_Icc.mpr h),
      dite_false]

/-- Uniform strictly-positive lower bound for a positive function over all canonical vectors in
`[1, T]^(k - 1)`. -/
lemma exists_min_canonVec {k T : ℕ} (hT : 1 ≤ T) (f : (ℕ → ℕ) → ℝ)
    (hf : ∀ a : ℕ → ℕ, (∀ i ∈ Icc 1 (k - 1), 1 ≤ a i) → 0 < f a) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ a : ℕ → ℕ, IsCanonVec k T a → ε ≤ f a := by
  classical
  let vals : Finset ℝ := (univ : Finset (Fin (k - 1) → Fin T)).image fun v ↦
    f (canonVecOfFin k T v)
  have hne_u : (univ : Finset (Fin (k - 1) → Fin T)).Nonempty :=
    ⟨fun _ ↦ ⟨0, hT⟩, mem_univ _⟩
  have hne : vals.Nonempty := hne_u.image _
  let m := vals.min' hne
  have hm_pos : 0 < m := by
    rcases mem_image.mp (min'_mem vals hne) with ⟨v, _, hv⟩
    change 0 < vals.min' hne
    rw [← hv]
    exact hf _ (isCanonVec_canonVecOfFin v).ge_one
  refine ⟨min 1 m, lt_min zero_lt_one hm_pos, min_le_left _ _, fun a ha ↦ ?_⟩
  obtain ⟨v, rfl⟩ := exists_fin_of_isCanonVec ha
  exact (min_le_right 1 m).trans (min'_le vals _ (mem_image_of_mem _ (mem_univ v)))

/-- Uniform upper bound for a `ℕ`-valued function over all canonical vectors in `[1, T]^(k - 1)`. -/
lemma exists_max_canonVec {k T : ℕ} (r : (ℕ → ℕ) → ℕ) :
    ∃ R : ℕ, 1 ≤ R ∧ ∀ a : ℕ → ℕ, IsCanonVec k T a → r a ≤ R := by
  classical
  let R := max 1 ((univ : Finset (Fin (k - 1) → Fin T)).sup fun v ↦ r (canonVecOfFin k T v))
  refine ⟨R, le_max_left _ _, fun a ha ↦ ?_⟩
  obtain ⟨v, rfl⟩ := exists_fin_of_isCanonVec ha
  exact (le_sup (f := fun v ↦ r (canonVecOfFin k T v)) (mem_univ v)).trans (le_max_right _ _)

/-- Rounds any probability vector `p : Fin q → ℝ` to an assignment `π : Fin L → Fin q` with
total `L¹` rounding error at most `2 * q / L`. -/
lemma exists_rounding_assignment {q L : ℕ} (hq : 1 ≤ q) (hL : 1 ≤ L) (p : Fin q → ℝ)
    (hp0 : ∀ b, 0 ≤ p b) (hp1 : (∑ b : Fin q, p b) = 1) :
    ∃ π : Fin L → Fin q,
      (∑ b : Fin q, |(#(univ.filter fun c : Fin L ↦ π c = b) : ℝ) / (L : ℝ) - p b|) ≤
        2 * (q : ℝ) / (L : ℝ) := by
  classical
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  let m₀ (b : Fin q) : ℕ := Nat.floor ((L : ℝ) * p b)
  have hm₀_le : ∀ b, (m₀ b : ℝ) ≤ (L : ℝ) * p b := fun b ↦
    Nat.floor_le (mul_nonneg hLpos.le (hp0 b))
  have hm₀_lt : ∀ b, (L : ℝ) * p b < (m₀ b : ℝ) + 1 := fun b ↦
    Nat.lt_floor_add_one ((L : ℝ) * p b)
  have hsum_le : (∑ b : Fin q, m₀ b) ≤ L := by
    have hR : ((∑ b : Fin q, m₀ b : ℕ) : ℝ) ≤ (L : ℝ) := by
      rw [Nat.cast_sum]
      calc (∑ b : Fin q, (m₀ b : ℝ))
          ≤ ∑ b : Fin q, (L : ℝ) * p b := sum_le_sum fun b _ ↦ hm₀_le b
        _ = (L : ℝ) * ∑ b : Fin q, p b := (mul_sum _ _ _).symm
        _ = (L : ℝ) := by rw [hp1, mul_one]
    exact_mod_cast hR
  let rem : ℕ := L - ∑ b : Fin q, m₀ b
  have hrem_eq : (rem : ℝ) = ∑ b : Fin q, ((L : ℝ) * p b - (m₀ b : ℝ)) := by
    rw [Nat.cast_sub hsum_le, Nat.cast_sum, sum_sub_distrib, ← mul_sum, hp1, mul_one]
  have hrem_le_q : (rem : ℝ) ≤ (q : ℝ) := by
    rw [hrem_eq]
    calc (∑ b : Fin q, ((L : ℝ) * p b - (m₀ b : ℝ)))
        ≤ ∑ _b : Fin q, (1 : ℝ) := sum_le_sum fun b _ ↦ by linarith [hm₀_lt b]
      _ = (q : ℝ) := by simp
  let b₀ : Fin q := ⟨0, hq⟩
  let m (b : Fin q) : ℕ := if b = b₀ then m₀ b + rem else m₀ b
  have hm_sum : (∑ b : Fin q, m b) = L := by
    have hrew : (∑ b : Fin q, m b) = (∑ b : Fin q, m₀ b) + rem := by
      have hsum_er : ∑ b ∈ univ.erase b₀, m b = ∑ b ∈ univ.erase b₀, m₀ b :=
        sum_congr rfl fun b hb ↦ by simp only [m, (mem_erase.mp hb).1, ite_false]
      have hm_split := (add_sum_erase univ m (mem_univ b₀)).symm
      have hm0_split := (add_sum_erase univ m₀ (mem_univ b₀)).symm
      rw [hm_split, hsum_er, hm0_split]
      simp only [m, ite_true]
      omega
    rw [hrew]; exact Nat.add_sub_of_le hsum_le
  have hcard_sig : Fintype.card ((b : Fin q) × Fin (m b)) = L := by
    rw [Fintype.card_sigma]; simp only [Fintype.card_fin]; exact hm_sum
  let e : ((b : Fin q) × Fin (m b)) ≃ Fin L := Fintype.equivFinOfCardEq hcard_sig
  let π : Fin L → Fin q := fun c ↦ (e.symm c).1
  refine ⟨π, ?_⟩
  have hcount : ∀ b : Fin q, #(univ.filter fun c : Fin L ↦ π c = b) = m b := fun b ↦ by
    have hbij : #(univ.filter fun c : Fin L ↦ π c = b) = Fintype.card (Fin (m b)) := by
      refine card_bij (fun c hc ↦
          Fin.cast (congrArg m (mem_filter.mp hc).2) (e.symm c).2)
        (fun _ _ ↦ mem_univ _)
        (fun c₁ hc₁ c₂ hc₂ hEq ↦ ?_)
        (fun j _ ↦ ⟨e ⟨b, j⟩, mem_filter.mpr ⟨mem_univ _, by simp [π]⟩, by
          apply Fin.ext
          exact congrArg (fun p : (b : Fin q) × Fin (m b) ↦ (p.2 : ℕ))
            (e.symm_apply_apply ⟨b, j⟩)⟩)
      have h1 : (e.symm c₁).1 = b := (mem_filter.mp hc₁).2
      have h2 : (e.symm c₂).1 = b := (mem_filter.mp hc₂).2
      have hval : ((e.symm c₁).2 : ℕ) = ((e.symm c₂).2 : ℕ) := by
        simpa using congrArg Fin.val hEq
      have hsig : e.symm c₁ = e.symm c₂ := by
        cases h1' : e.symm c₁ with
        | mk b₁ j₁ =>
          cases h2' : e.symm c₂ with
          | mk b₂ j₂ =>
            rw [h1'] at h1 hval; rw [h2'] at h2 hval
            dsimp only at h1 h2 hval
            subst h1; subst h2
            congr 1; exact Fin.ext hval
      exact e.symm.injective hsig
    rw [hbij, Fintype.card_fin]
  have hsum_num : (∑ b : Fin q, |(m b : ℝ) - (L : ℝ) * p b|) ≤ 2 * (q : ℝ) := by
    have hterm : ∀ b : Fin q, |(m b : ℝ) - (L : ℝ) * p b| ≤
        (if b = b₀ then (rem : ℝ) else 0) + ((L : ℝ) * p b - (m₀ b : ℝ)) := fun b ↦ by
      by_cases hb : b = b₀
      · simp only [m, hb, ite_true, Nat.cast_add]
        have h1 : (m₀ b₀ : ℝ) + (rem : ℝ) - (L : ℝ) * p b₀ =
            (rem : ℝ) - ((L : ℝ) * p b₀ - (m₀ b₀ : ℝ)) := by ring
        rw [h1]
        exact (abs_sub _ _).trans (by
          rw [abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (by linarith [hm₀_le b₀])])
      · simp only [m, hb, ite_false, zero_add]
        rw [abs_sub_comm, abs_of_nonneg (by linarith [hm₀_le b])]
    calc (∑ b : Fin q, |(m b : ℝ) - (L : ℝ) * p b|)
        ≤ ∑ b : Fin q, ((if b = b₀ then (rem : ℝ) else 0) + ((L : ℝ) * p b - (m₀ b : ℝ))) :=
          sum_le_sum fun b _ ↦ hterm b
      _ = (rem : ℝ) + ∑ b : Fin q, ((L : ℝ) * p b - (m₀ b : ℝ)) := by
          rw [sum_add_distrib, sum_ite_eq' univ b₀]; simp
      _ = 2 * (rem : ℝ) := by rw [← hrem_eq]; ring
      _ ≤ 2 * (q : ℝ) := by linarith
  have hdiv_eq : (∑ b : Fin q, |(#(univ.filter fun c : Fin L ↦ π c = b) : ℝ) / (L : ℝ) - p b|) =
      (∑ b : Fin q, |(m b : ℝ) - (L : ℝ) * p b|) / (L : ℝ) := by
    rw [sum_div]
    refine sum_congr rfl fun b _ ↦ ?_
    rw [hcount b, ← abs_of_pos hLpos, ← abs_div, sub_div, abs_of_pos hLpos,
      mul_div_cancel_left₀ _ hLpos.ne']
  rw [hdiv_eq]
  exact div_le_div_of_nonneg_right hsum_num hLpos.le

/-- Vertices whose assigned part color `π₁ A` disagrees with `χ₁ {v}`. -/
def badVerts {V : Type*} [Fintype V] [DecidableEq V] {q₁ : ℕ}
    (P₁ : Finpartition (univ : Finset V)) (π₁ : Finset V → Fin q₁)
    (χ₁ : Finset V → Fin q₁) : Finset V :=
  P₁.parts.biUnion fun A ↦ A.filter fun v ↦ π₁ A ≠ χ₁ {v}

@[simp]
lemma mem_badVerts {V : Type*} [Fintype V] [DecidableEq V] {q₁ : ℕ}
    {P₁ : Finpartition (univ : Finset V)} {π₁ : Finset V → Fin q₁}
    {χ₁ : Finset V → Fin q₁} {v : V} :
    v ∈ badVerts P₁ π₁ χ₁ ↔ ∃ A ∈ P₁.parts, v ∈ A ∧ π₁ A ≠ χ₁ {v} := by
  simp [badVerts]

/-- Level-`j` crossing edges whose cell color `π j Phat c` agrees with `χ j e`. -/
def goodLevelEdges {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}
    (P₁ : Finpartition (univ : Finset V))
    (cell : ℕ → Finset (Finset V) → ℕ → Finset (Finset V))
    (a : ℕ → ℕ) (j : ℕ) (χj : Finset V → Fin q)
    (πj : Finset (Finset V) → ℕ → Fin q) : Finset (Finset V) :=
  (polyads P₁ cell a (j - 1)).biUnion fun Phat ↦
    (range (a j)).biUnion fun c ↦ (cell j Phat c).filter fun e ↦ πj Phat c = χj e

@[simp]
lemma mem_goodLevelEdges {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}
    {P₁ : Finpartition (univ : Finset V)}
    {cell : ℕ → Finset (Finset V) → ℕ → Finset (Finset V)}
    {a : ℕ → ℕ} {j : ℕ} {χj : Finset V → Fin q}
    {πj : Finset (Finset V) → ℕ → Fin q} {e : Finset V} :
    e ∈ goodLevelEdges P₁ cell a j χj πj ↔
      ∃ Phat ∈ polyads P₁ cell a (j - 1), ∃ c < a j,
        e ∈ cell j Phat c ∧ πj Phat c = χj e := by
  simp [goodLevelEdges]

/-- Union of `k`-cliques supported on `(k - 1)`-polyads where some color of `χk` fails
`(δk, r)`-self-regularity. -/
noncomputable def irregularColoredCliques {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}
    (P₁ : Finpartition (univ : Finset V))
    (cell : ℕ → Finset (Finset V) → ℕ → Finset (Finset V))
    (a : ℕ → ℕ) (k : ℕ) (δk : ℝ) (r : ℕ) (χk : Finset V → Fin q) : Finset (Finset V) := by
  classical
  exact (polyads P₁ cell a (k - 1)).biUnion fun Phat ↦
    if ∀ b : Fin q, IsPolyadSelfRegular P₁ k δk r
        ((polyadSupportedCliques P₁ k Phat).filter fun e ↦ χk e = b) Phat
    then ∅
    else polyadSupportedCliques P₁ k Phat

@[simp]
lemma mem_irregularColoredCliques {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}
    {P₁ : Finpartition (univ : Finset V)}
    {cell : ℕ → Finset (Finset V) → ℕ → Finset (Finset V)}
    {a : ℕ → ℕ} {k : ℕ} {δk : ℝ} {r : ℕ} {χk : Finset V → Fin q} {e : Finset V} :
    e ∈ irregularColoredCliques P₁ cell a k δk r χk ↔
      ∃ Phat ∈ polyads P₁ cell a (k - 1),
        (¬∀ b : Fin q, IsPolyadSelfRegular P₁ k δk r
          ((polyadSupportedCliques P₁ k Phat).filter fun e ↦ χk e = b) Phat) ∧
        e ∈ polyadSupportedCliques P₁ k Phat := by
  classical
  unfold irregularColoredCliques
  simp only [mem_biUnion]
  constructor
  · rintro ⟨Phat, hPhat, he⟩
    split_ifs at he with hall
    · exact (notMem_empty e he).elim
    · exact ⟨Phat, hPhat, hall, he⟩
  · rintro ⟨Phat, hPhat, hall, he⟩
    exact ⟨Phat, hPhat, by simp [hall, he]⟩

/-- Inductive multi-colored seeded polyadic regularity statement for arity `k`. -/
def PolyadicColoredRegularity.{u} (k : ℕ) : Prop :=
  ∀ {t_seed : ℕ} (_ : 1 ≤ t_seed) (q : ℕ → ℕ) (_ : ∀ j, 1 ≤ q j)
    {δk : ℝ} (_ : 0 < δk) (η : ℕ → ℝ) (_ : ∀ j ∈ Icc 1 (k - 1), 0 < η j)
    (δF : ℕ → (ℕ → ℕ) → ℝ)
    (_ : ∀ j ∈ Icc 2 (k - 1), ∀ a : ℕ → ℕ, (∀ i ∈ Icc 1 (k - 1), 1 ≤ a i) →
      0 < δF j a ∧ δF j a ≤ 1)
    (r : (ℕ → ℕ) → ℕ)
    (_ : ∀ a : ℕ → ℕ, (∀ i ∈ Icc 1 (k - 1), 1 ≤ a i) → 1 ≤ r a),
    ∃ T₀ N₀ : ℕ, t_seed ≤ T₀ ∧ k ≤ N₀ ∧
      ∀ (V : Type u) [Fintype V] [DecidableEq V]
        (P_seed : Finpartition (univ : Finset V)),
        P_seed.IsEquipartition → #P_seed.parts = t_seed → N₀ ≤ Fintype.card V →
        ∀ (χ : ∀ j : ℕ, Finset V → Fin (q j)),
          ∃ (a : ℕ → ℕ) (P₁ : Finpartition (univ : Finset V))
            (cell : ℕ → Finset (Finset V) → ℕ → Finset (Finset V))
            (π₁ : Finset V → Fin (q 1))
            (π : ∀ j : ℕ, Finset (Finset V) → ℕ → Fin (q j)),
            IsPolyadicPartitionFamily k a P₁ cell ∧
            IsCanonVec k T₀ a ∧
            t_seed ≤ a 1 ∧
            P₁ ≤ P_seed ∧
            (∀ j ∈ Icc 2 (k - 1), ∀ Phat ∈ polyads P₁ cell a (j - 1), ∀ c < a j,
              IsPolyadRegular P₁ j (δF j a) (1 / (a j : ℝ)) 1 (cell j Phat c) Phat) ∧
            (#(badVerts P₁ π₁ (χ 1)) : ℝ) ≤ η 1 * (Fintype.card V : ℝ) ∧
            (∀ j ∈ Icc 2 (k - 1),
              (#((univ : Finset V).powersetCard j \
                  goodLevelEdges P₁ cell a j (χ j) (π j)) : ℝ) ≤
                η j * ((Fintype.card V).choose j : ℝ)) ∧
            (#(irregularColoredCliques P₁ cell a k δk (r a) (χ k)) : ℝ) ≤
              δk * ((Fintype.card V).choose k : ℝ)

lemma exists_witness_of_not_selfRegular {V : Type*} [Fintype V] [DecidableEq V]
    {P₁ : Finpartition (univ : Finset V)} {j r q : ℕ} {δ : ℝ}
    {Phat : Finset (Finset V)} {χ : Finset V → Fin q}
    (hnot : ¬∀ b : Fin q, IsPolyadSelfRegular P₁ j δ r
      ((polyadSupportedCliques P₁ j Phat).filter fun e ↦ χ e = b) Phat) :
    ∃ (b₀ : Fin q) (Q : Fin r → Finset (Finset V)),
      (∀ i, Q i ⊆ Phat) ∧
      let B := polyadSupportedCliques P₁ j Phat
      let U := (univ : Finset (Fin r)).biUnion fun i ↦ polyadSupportedCliques P₁ j (Q i)
      U ⊆ B ∧ δ * (#B : ℝ) ≤ (#U : ℝ) ∧
        δ ≤ |colorDensity χ U b₀ - colorDensity χ B b₀| := by
  classical
  push Not at hnot
  obtain ⟨b₀, hb₀⟩ := hnot
  rw [isPolyadSelfRegular_iff, isPolyadRegular_iff] at hb₀
  push Not at hb₀
  obtain ⟨Q, hQ, _, hUbig, hdev⟩ := hb₀
  set B := polyadSupportedCliques P₁ j Phat
  set U := (univ : Finset (Fin r)).biUnion fun i ↦ polyadSupportedCliques P₁ j (Q i)
  have hUB : U ⊆ B := biUnion_subset.mpr fun i _ ↦ polyadSupportedCliques_mono (hQ i)
  have hHU : (B.filter fun e ↦ χ e = b₀) ∩ U = U.filter fun e ↦ χ e = b₀ := by
    ext e; simp only [mem_inter, mem_filter]
    exact ⟨fun ⟨⟨_, h⟩, he⟩ ↦ ⟨he, h⟩, fun ⟨he, h⟩ ↦ ⟨⟨hUB he, h⟩, he⟩⟩
  have hHB : (B.filter fun e ↦ χ e = b₀) ∩ B = B.filter fun e ↦ χ e = b₀ :=
    inter_eq_left.mpr (filter_subset _ _)
  rw [hHU, hHB] at hdev
  exact ⟨b₀, Q, hQ, hUB, hUbig, hdev.le⟩

end CanonicalParamsAndRounding

end TauCeti
