module

public import Mathlib.Algebra.Group.Action.Pointwise.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Additive.DoublingConst
public import Mathlib.Combinatorics.Additive.Energy

import PaperLib.Combinatorics.Additive.BalogSzemerediGowers
import Mathlib.Combinatorics.Additive.Convolution
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity.Finset

/-!
# Common Energy Ratios, Direct Ruzsa Covering, and Schoen's Energy-Covering Lemma

Foundational tools for density-increment and Balog–Szemerédi–Gowers arguments:
1. Direct-product Ruzsa covering (`Finset.ruzsa_covering_direct_mul`,
   `Finset.ruzsa_covering_direct_mul_le`) and direct-product / cancellative energy bounds
   (`Finset.mulEnergy_eq_card_mul_iff`, `Finset.mulEnergy_le_card_sq_mul`,
   `Finset.mulEnergy_le_card_mul_sq`, `Finset.mulEnergy_self_le_card_cube`).
2. Scale-`T` and disjoint common energy ratios (`Finset.mulCommonEnergyRatio`,
   `Finset.disjointMulCommonEnergyRatio`) with `@[simp]` evaluations, nonnegativity, upper/lower
   characterizations, monotonicity, doubling/difference bounds, and cancellative lower bounds.
3. Schoen's greedy energy-covering lemma (`Finset.card_mulEnergy_sub_le_of_inter_smul`,
   `Finset.exists_smul_card_inter_ge_of_le_mulEnergy`), `@[to_additive]` counterparts, and
   concrete witnesses on `ℤ` and `ZMod 9`.

## Main declarations

* `Finset.ruzsa_covering_direct_mul`, `Finset.ruzsa_covering_direct_add`,
  `Finset.ruzsa_covering_direct_mul_le`, `Finset.ruzsa_covering_direct_add_le`,
  `Finset.mulEnergy_eq_card_mul_iff`, `Finset.mulEnergy_le_card_sq_mul`,
  `Finset.mulEnergy_le_card_mul_sq`, `Finset.mulEnergy_self_le_card_cube`: covering & energy bounds.
* `Finset.mulCommonEnergyRatio`, `Finset.addCommonEnergyRatio`,
  `Finset.disjointMulCommonEnergyRatio`, `Finset.disjointAddCommonEnergyRatio`,
  `Finset.disjointMulCommonEnergyRatio_le_two`, `Finset.mulCommonEnergyRatio_le_mulConst`,
  `Finset.mulCommonEnergyRatio_le_divConst`, `Finset.one_le_mulCommonEnergyRatio`,
  `Finset.half_le_disjointMulCommonEnergyRatio`, `Finset.half_le_mulCommonEnergyRatio_two`:
  common energy ratios and bounds (with additive counterparts).
* `Finset.card_mulEnergy_sub_le_of_inter_smul`,
  `Finset.exists_smul_card_inter_ge_of_le_mulEnergy`, `Finset.exists_mulCommonEnergyRatio_lt_half`,
  and `ℤ` witnesses: Schoen greedy covering and witnesses.

## References

* Ilya D. Shkredov, *On common energies and sumsets II*, arXiv:2502.20702 (2025) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Pointwise Combinatorics.Additive

namespace Finset

/-! ### 1. Direct Ruzsa Covering and Product Energy Bounds -/

section DirectRuzsaCovering

variable {G : Type*} [Group G] [DecidableEq G]

/-- Direct-product Ruzsa covering: given `B.Nonempty`, produces `F ⊆ A` with pairwise disjoint
translates `(· • B)`, `#(F * B) = #F * #B`, and `A ⊆ F * (B / B)`. -/
@[to_additive /-- Direct-sum Ruzsa covering: given `B.Nonempty`, produces `F ⊆ A` with pairwise
disjoint translates `(· +ᵥ B)`, `#(F + B) = #F * #B`, and `A ⊆ F + (B - B)`. -/]
theorem ruzsa_covering_direct_mul {A B : Finset G} (hB : B.Nonempty) :
    ∃ F ⊆ A, (F : Set G).PairwiseDisjoint (· • B) ∧ #(F * B) = #F * #B ∧ A ⊆ F * (B / B) := by
  classical
  let C : Finset (Finset G) := A.powerset.filter fun F ↦ (F : Set G).PairwiseDisjoint (· • B)
  obtain ⟨F, hFmax⟩ := C.exists_maximal <| filter_nonempty_iff.2
    ⟨∅, empty_mem_powerset _, by simp [coe_empty]⟩
  simp only [C, mem_filter, mem_powerset] at hFmax
  obtain ⟨hFA, hF⟩ := hFmax.1
  refine ⟨F, hFA, hF, card_mul_iff.2 <| pairwiseDisjoint_smul_iff.1 hF, fun a ha ↦ ?_⟩
  by_cases haF : a ∈ F
  · exact subset_mul_left _ hB.one_mem_div haF
  by_cases! H : ∀ b ∈ F, Disjoint (a • B) (b • B)
  · refine (hFmax.not_gt ?_ <| ssubset_insert haF).elim
    rw [insert_subset_iff, coe_insert]; exact ⟨⟨ha, hFA⟩, hF.insert fun _ hb _ ↦ H _ hb⟩
  simp_rw [not_disjoint_iff, ← inv_smul_mem_iff] at H
  obtain ⟨b, hb, c, hc₁, hc₂⟩ := H
  exact mem_mul.2 ⟨b, hb, b⁻¹ * a, mem_div.2 ⟨_, hc₂, _, hc₁, by simp⟩, by simp⟩

/-- Bounded direct-product Ruzsa covering with `(#F : ℝ) ≤ K` when `(#(A * B) : ℝ) ≤ K * #B`. -/
@[to_additive
/-- Bounded direct-sum Ruzsa covering with `(#F : ℝ) ≤ K` when `(#(A + B) : ℝ) ≤ K * #B`. -/]
theorem ruzsa_covering_direct_mul_le {A B : Finset G} {K : ℝ} (hB : B.Nonempty)
    (hK : (#(A * B) : ℝ) ≤ K * #B) :
    ∃ F ⊆ A, (F : Set G).PairwiseDisjoint (· • B) ∧ #(F * B) = #F * #B ∧
      (#F : ℝ) ≤ K ∧ A ⊆ F * (B / B) := by
  obtain ⟨F, hFA, hFdisj, hFcard, hcov⟩ := ruzsa_covering_direct_mul hB
  refine ⟨F, hFA, hFdisj, hFcard, le_of_mul_le_mul_right ?_ (by positivity : (0 : ℝ) < #B), hcov⟩
  calc (#F : ℝ) * #B = #(F * B) := by exact_mod_cast hFcard.symm
    _ ≤ #(A * B) := by gcongr
    _ ≤ K * #B := hK

end DirectRuzsaCovering

section EnergyBounds

variable {α : Type*} [DecidableEq α]

section Mul

variable [Mul α]

/-- Two finite subsets `s, t` of a magma satisfy `Eₘ[s, t] = #s * #t ↔ #(s * t) = #s * #t`. -/
@[to_additive addEnergy_eq_card_mul_iff /-- Two finite subsets `s, t` of an additive magma
satisfy `E[s, t] = #s * #t ↔ #(s + t) = #s * #t`. -/]
theorem mulEnergy_eq_card_mul_iff {s t : Finset α} : Eₘ[s, t] = #s * #t ↔ #(s * t) = #s * #t := by
  have hsum : ∑ a ∈ s * t, #{xy ∈ s ×ˢ t | xy.1 * xy.2 = a} = #s * #t := by
    rw [sum_card_fiberwise_eq_card_filter, filter_eq_self.2, card_product]
    exact fun xy hxy ↦ mul_mem_mul (mem_product.1 hxy).1 (mem_product.1 hxy).2
  have hge : ∀ a ∈ s * t, 1 ≤ #{xy ∈ s ×ˢ t | xy.1 * xy.2 = a} := fun a ha ↦ by
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_mul.1 ha
    exact card_pos.2 ⟨(x, y), mem_filter.2 ⟨mem_product.2 ⟨hx, hy⟩, rfl⟩⟩
  constructor
  · intro hE
    have hsum_eq : ∑ a ∈ s * t, #{xy ∈ s ×ˢ t | xy.1 * xy.2 = a} =
        ∑ a ∈ s * t, #{xy ∈ s ×ˢ t | xy.1 * xy.2 = a} ^ 2 := by
      rw [hsum, ← mulEnergy_eq_sum_sq', hE]
    have hones : ∀ a ∈ s * t, #{xy ∈ s ×ˢ t | xy.1 * xy.2 = a} = 1 := fun a ha ↦ by
      have hsq := (sum_eq_sum_iff_of_le fun a _ ↦ Nat.le_self_pow two_ne_zero _).1 hsum_eq a ha
      have ha1 := hge a ha; nlinarith
    calc #(s * t) = ∑ _ ∈ s * t, 1 := by simp
      _ = ∑ a ∈ s * t, #{xy ∈ s ×ˢ t | xy.1 * xy.2 = a} :=
        sum_congr rfl fun a ha ↦ (hones a ha).symm
      _ = #s * #t := hsum
  · intro hcard
    have hsum1 : ∑ _ ∈ s * t, 1 = ∑ a ∈ s * t, #{xy ∈ s ×ˢ t | xy.1 * xy.2 = a} := by
      simp [hcard, hsum]
    have hones : ∀ a ∈ s * t, #{xy ∈ s ×ˢ t | xy.1 * xy.2 = a} = 1 := fun a ha ↦
      ((sum_eq_sum_iff_of_le hge).1 hsum1 a ha).symm
    rw [mulEnergy_eq_sum_sq', sum_congr rfl fun a ha ↦ by rw [hones a ha, one_pow],
      sum_const, smul_eq_mul, mul_one, hcard]

/-- If `#(s * t) = #s * #t` in a magma, then `Eₘ[s, t] = #s * #t`. -/
@[to_additive addEnergy_eq_card_mul_of_card_add_eq
/-- If `#(s + t) = #s * #t` in an additive magma, then `E[s, t] = #s * #t`. -/]
lemma mulEnergy_eq_card_mul_of_card_mul_eq {s t : Finset α} (h : #(s * t) = #s * #t) :
    Eₘ[s, t] = #s * #t := mulEnergy_eq_card_mul_iff.2 h

end Mul

section LeftCancel

variable [Mul α] [IsLeftCancelMul α]

/-- In any left-cancellative magma, `Eₘ[s, t] ≤ #s ^ 2 * #t`. -/
@[to_additive addEnergy_le_card_sq_mul
/-- In any left-cancellative additive magma, `E[s, t] ≤ #s ^ 2 * #t`. -/]
lemma mulEnergy_le_card_sq_mul (s t : Finset α) : Eₘ[s, t] ≤ #s ^ 2 * #t := by
  rw [mulEnergy]
  calc #{x ∈ (s ×ˢ s) ×ˢ (t ×ˢ t) | x.1.1 * x.2.1 = x.1.2 * x.2.2} ≤ #((s ×ˢ s) ×ˢ t) := by
        refine card_le_card_of_injOn (fun x ↦ (x.1, x.2.1))
          (fun ⟨⟨_, _⟩, _, _⟩ h ↦ by
            simp only [mem_coe, mem_filter, mem_product] at h ⊢
            exact ⟨⟨h.1.1.1, h.1.1.2⟩, h.1.2.1⟩) ?_
        rintro ⟨⟨a₁, a₂⟩, b₁, b₂⟩ hx ⟨⟨a₁', a₂'⟩, b₁', b₂'⟩ hy hxy
        simp only [Prod.mk.injEq] at hxy; obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hxy
        rw [mem_coe, mem_filter] at hx hy; dsimp only at hx hy
        rw [mul_left_cancel (hx.2.symm.trans hy.2)]
    _ = #s ^ 2 * #t := by rw [card_product, card_product, sq]

/-- In any left-cancellative magma, `Eₘ[s] ≤ #s ^ 3`. -/
@[to_additive /-- In any left-cancellative additive magma, `E[s] ≤ #s ^ 3`. -/]
lemma mulEnergy_self_le_card_cube (s : Finset α) : Eₘ[s] ≤ #s ^ 3 :=
  (mulEnergy_le_card_sq_mul s s).trans_eq (by ring)

end LeftCancel

section RightCancel

variable [Mul α] [IsRightCancelMul α]

/-- In any right-cancellative magma, `Eₘ[s, t] ≤ #s * #t ^ 2`. -/
@[to_additive addEnergy_le_card_mul_sq
/-- In any right-cancellative additive magma, `E[s, t] ≤ #s * #t ^ 2`. -/]
lemma mulEnergy_le_card_mul_sq (s t : Finset α) : Eₘ[s, t] ≤ #s * #t ^ 2 := by
  rw [mulEnergy]
  calc #{x ∈ (s ×ˢ s) ×ˢ (t ×ˢ t) | x.1.1 * x.2.1 = x.1.2 * x.2.2} ≤ #(s ×ˢ (t ×ˢ t)) := by
        refine card_le_card_of_injOn (fun x ↦ (x.1.2, x.2))
          (fun ⟨⟨_, _⟩, _, _⟩ h ↦ by
            simp only [mem_coe, mem_filter, mem_product] at h ⊢
            exact ⟨h.1.1.2, h.1.2.1, h.1.2.2⟩) ?_
        rintro ⟨⟨a₁, a₂⟩, b₁, b₂⟩ hx ⟨⟨a₁', a₂'⟩, b₁', b₂'⟩ hy hxy
        simp only [Prod.mk.injEq] at hxy; obtain ⟨rfl, rfl, rfl⟩ := hxy
        rw [mem_coe, mem_filter] at hx hy; dsimp only at hx hy
        rw [mul_right_cancel (hx.2.trans hy.2.symm)]
    _ = #s * #t ^ 2 := by rw [card_product, card_product, sq]

end RightCancel

end EnergyBounds

/-! ### 2. Common Energy Ratios -/

section CommonEnergyRatios

variable {α : Type*} [DecidableEq α]

section Defs

variable [Mul α]

/-- Scale-`T` multiplicative common energy ratio of `A`: supremum of
`#B ^ 2 * #C ^ 2 / (#A * Eₘ[B, C])` over `B, C ⊆ A` with `#A / T ≤ #B` (and `0` if empty). -/
@[to_additive /-- Scale-`T` additive common energy ratio of `A`: supremum of
`#B ^ 2 * #C ^ 2 / (#A * E[B, C])` over `B, C ⊆ A` with `#A / T ≤ #B` (and `0` if empty). -/]
noncomputable def mulCommonEnergyRatio (A : Finset α) (T : ℝ) : ℝ :=
  let P := (A.powerset ×ˢ A.powerset).filter fun p ↦ (#A : ℝ) / T ≤ (#p.1 : ℝ)
  if hP : P.Nonempty then
    P.sup' hP fun p ↦ (#p.1 : ℝ) ^ 2 * (#p.2 : ℝ) ^ 2 / ((#A : ℝ) * (Eₘ[p.1, p.2] : ℝ))
  else 0

/-- Definitional unfolding of `Finset.mulCommonEnergyRatio`. -/
@[to_additive /-- Definitional unfolding of `Finset.addCommonEnergyRatio`. -/]
lemma mulCommonEnergyRatio_def (A : Finset α) (T : ℝ) :
    mulCommonEnergyRatio A T =
      let P := (A.powerset ×ˢ A.powerset).filter fun p ↦ (#A : ℝ) / T ≤ (#p.1 : ℝ)
      if hP : P.Nonempty then
        P.sup' hP fun p ↦ (#p.1 : ℝ) ^ 2 * (#p.2 : ℝ) ^ 2 / ((#A : ℝ) * (Eₘ[p.1, p.2] : ℝ))
      else 0 := rfl

/-- Disjoint multiplicative common energy ratio of `A`: supremum of
`#X ^ 2 * #(A \ X) ^ 2 / (#A * Eₘ[X, A \ X])` over `X ⊆ A`. -/
@[to_additive /-- Disjoint additive common energy ratio of `A`: supremum of
`#X ^ 2 * #(A \ X) ^ 2 / (#A * E[X, A \ X])` over `X ⊆ A`. -/]
noncomputable def disjointMulCommonEnergyRatio (A : Finset α) : ℝ :=
  A.powerset.sup' ⟨∅, empty_mem_powerset A⟩ fun X ↦
    (#X : ℝ) ^ 2 * (#(A \ X) : ℝ) ^ 2 / ((#A : ℝ) * (Eₘ[X, A \ X] : ℝ))

/-- Definitional unfolding of `Finset.disjointMulCommonEnergyRatio`. -/
@[to_additive /-- Definitional unfolding of `Finset.disjointAddCommonEnergyRatio`. -/]
lemma disjointMulCommonEnergyRatio_def (A : Finset α) :
    disjointMulCommonEnergyRatio A =
      A.powerset.sup' ⟨∅, empty_mem_powerset A⟩ fun X ↦
        (#X : ℝ) ^ 2 * (#(A \ X) : ℝ) ^ 2 / ((#A : ℝ) * (Eₘ[X, A \ X] : ℝ)) := rfl

/-- The scale-`T` multiplicative common energy ratio is nonnegative. -/
@[to_additive /-- The scale-`T` additive common energy ratio is nonnegative. -/]
lemma mulCommonEnergyRatio_nonneg (A : Finset α) (T : ℝ) : 0 ≤ mulCommonEnergyRatio A T := by
  rw [mulCommonEnergyRatio_def]; dsimp only; split_ifs with hP
  · obtain ⟨p, hp⟩ := hP; exact le_trans (by positivity) (le_sup' _ hp)
  · exact le_rfl

/-- The scale-`T` multiplicative common energy ratio of `∅` is `0`. -/
@[to_additive (attr := simp) /-- The scale-`T` additive common energy ratio of `∅` is `0`. -/]
lemma mulCommonEnergyRatio_empty (T : ℝ) : mulCommonEnergyRatio (∅ : Finset α) T = 0 := by
  refine le_antisymm ?_ (mulCommonEnergyRatio_nonneg ∅ T)
  rw [mulCommonEnergyRatio_def]; dsimp only; split_ifs with hP
  · refine sup'_le hP _ fun p hp ↦ ?_
    simp only [powerset_empty, mem_filter, mem_product, mem_singleton] at hp; simp [hp.1.1, hp.1.2]
  · exact le_rfl

/-- Lower bound on `mulCommonEnergyRatio A T` from any `B, C ⊆ A` with `#A / T ≤ #B`. -/
@[to_additive div_le_addCommonEnergyRatio
/-- Lower bound on `addCommonEnergyRatio A T` from any `B, C ⊆ A` with `#A / T ≤ #B`. -/]
lemma div_le_mulCommonEnergyRatio {A B C : Finset α} {T : ℝ} (hB : B ⊆ A) (hC : C ⊆ A)
    (hBT : (#A : ℝ) / T ≤ (#B : ℝ)) :
    (#B : ℝ) ^ 2 * (#C : ℝ) ^ 2 / ((#A : ℝ) * (Eₘ[B, C] : ℝ)) ≤ mulCommonEnergyRatio A T := by
  rw [mulCommonEnergyRatio_def]; dsimp only
  have hmem : (B, C) ∈ (A.powerset ×ˢ A.powerset).filter fun p ↦ (#A : ℝ) / T ≤ (#p.1 : ℝ) :=
    mem_filter.2 ⟨mem_product.2 ⟨mem_powerset.2 hB, mem_powerset.2 hC⟩, hBT⟩
  split_ifs with hP
  · exact le_sup' (fun p ↦ (#p.1 : ℝ) ^ 2 * (#p.2 : ℝ) ^ 2 / ((#A : ℝ) * (Eₘ[p.1, p.2] : ℝ))) hmem
  · exact absurd ⟨(B, C), hmem⟩ hP

/-- Product form of `Finset.div_le_mulCommonEnergyRatio`. -/
@[to_additive card_pow_mul_le_addCommonEnergyRatio
/-- Product form of `Finset.div_le_addCommonEnergyRatio`. -/]
lemma card_pow_mul_le_mulCommonEnergyRatio {A B C : Finset α} {T : ℝ} (hB : B ⊆ A) (hC : C ⊆ A)
    (hBT : (#A : ℝ) / T ≤ (#B : ℝ)) :
    (#B : ℝ) ^ 2 * (#C : ℝ) ^ 2 ≤ mulCommonEnergyRatio A T * (#A : ℝ) * (Eₘ[B, C] : ℝ) := by
  by_cases hBne : B.Nonempty
  · by_cases hCne : C.Nonempty
    · have hApos : (0 : ℝ) < #A := by exact_mod_cast (hBne.mono hB).card_pos
      have hEpos : (0 : ℝ) < Eₘ[B, C] := by exact_mod_cast mulEnergy_pos hBne hCne
      linarith [(div_le_iff₀ (mul_pos hApos hEpos)).1 (div_le_mulCommonEnergyRatio hB hC hBT)]
    · simp [not_nonempty_iff_eq_empty.1 hCne]
  · simp [not_nonempty_iff_eq_empty.1 hBne]

/-- Upper-bound characterization of `mulCommonEnergyRatio A T` when `1 ≤ T`. -/
@[to_additive /-- Upper-bound characterization of `addCommonEnergyRatio A T` when `1 ≤ T`. -/]
lemma mulCommonEnergyRatio_le_iff {A : Finset α} {T r : ℝ} (hT : 1 ≤ T) :
    mulCommonEnergyRatio A T ≤ r ↔ ∀ B ⊆ A, ∀ C ⊆ A, (#A : ℝ) / T ≤ (#B : ℝ) →
      (#B : ℝ) ^ 2 * (#C : ℝ) ^ 2 / ((#A : ℝ) * (Eₘ[B, C] : ℝ)) ≤ r := by
  refine ⟨fun hr B hB C hC hBT ↦ (div_le_mulCommonEnergyRatio hB hC hBT).trans hr, fun h ↦ ?_⟩
  rw [mulCommonEnergyRatio_def]; dsimp only
  have hAA : (A, A) ∈ (A.powerset ×ˢ A.powerset).filter fun p ↦ (#A : ℝ) / T ≤ (#p.1 : ℝ) :=
    mem_filter.2 ⟨mem_product.2 ⟨mem_powerset.2 Subset.rfl, mem_powerset.2 Subset.rfl⟩,
      div_le_self (Nat.cast_nonneg _) hT⟩
  split_ifs with hP
  · refine sup'_le hP _ fun p hp ↦ ?_
    simp only [mem_filter, mem_product, mem_powerset] at hp; exact h p.1 hp.1.1 p.2 hp.1.2 hp.2
  · exact absurd ⟨(A, A), hAA⟩ hP

/-- Nonnegative upper-bound characterization of `mulCommonEnergyRatio A T`. -/
@[to_additive /-- Nonnegative upper-bound characterization of `addCommonEnergyRatio A T`. -/]
lemma mulCommonEnergyRatio_le_iff_of_nonneg {A : Finset α} {T r : ℝ} (hr : 0 ≤ r) :
    mulCommonEnergyRatio A T ≤ r ↔ ∀ B ⊆ A, ∀ C ⊆ A, (#A : ℝ) / T ≤ (#B : ℝ) →
      (#B : ℝ) ^ 2 * (#C : ℝ) ^ 2 / ((#A : ℝ) * (Eₘ[B, C] : ℝ)) ≤ r := by
  refine ⟨fun hle B hB C hC hBT ↦ (div_le_mulCommonEnergyRatio hB hC hBT).trans hle, fun h ↦ ?_⟩
  rw [mulCommonEnergyRatio_def]; dsimp only; split_ifs with hP
  · refine sup'_le hP _ fun p hp ↦ ?_
    simp only [mem_filter, mem_product, mem_powerset] at hp; exact h p.1 hp.1.1 p.2 hp.1.2 hp.2
  · exact hr

/-- For `0 < T₁ ≤ T₂`, `mulCommonEnergyRatio A T` is monotone increasing in `T`. -/
@[to_additive /-- For `0 < T₁ ≤ T₂`, `addCommonEnergyRatio A T` is monotone increasing in `T`. -/]
lemma mulCommonEnergyRatio_mono {A : Finset α} {T₁ T₂ : ℝ} (hT₁ : 0 < T₁) (hT : T₁ ≤ T₂) :
    mulCommonEnergyRatio A T₁ ≤ mulCommonEnergyRatio A T₂ := by
  rw [mulCommonEnergyRatio_le_iff_of_nonneg (mulCommonEnergyRatio_nonneg A T₂)]
  exact fun B hB C hC hBT₁ ↦ div_le_mulCommonEnergyRatio hB hC
    ((div_le_div_of_nonneg_left (Nat.cast_nonneg _) hT₁ hT).trans hBT₁)

/-- The disjoint multiplicative common energy ratio is nonnegative. -/
@[to_additive /-- The disjoint additive common energy ratio is nonnegative. -/]
lemma disjointMulCommonEnergyRatio_nonneg (A : Finset α) : 0 ≤ disjointMulCommonEnergyRatio A :=
  le_trans (by positivity) <|
    le_sup' (fun X ↦ (#X : ℝ) ^ 2 * (#(A \ X) : ℝ) ^ 2 / ((#A : ℝ) * (Eₘ[X, A \ X] : ℝ)))
      (empty_mem_powerset A)

/-- The disjoint multiplicative common energy ratio of `∅` is `0`. -/
@[to_additive (attr := simp) /-- The disjoint additive common energy ratio of `∅` is `0`. -/]
lemma disjointMulCommonEnergyRatio_empty : disjointMulCommonEnergyRatio (∅ : Finset α) = 0 := by
  simp [disjointMulCommonEnergyRatio_def]

/-- The disjoint multiplicative common energy ratio of a singleton is `0`. -/
@[to_additive (attr := simp)
/-- The disjoint additive common energy ratio of a singleton is `0`. -/]
lemma disjointMulCommonEnergyRatio_singleton (a : α) :
    disjointMulCommonEnergyRatio ({a} : Finset α) = 0 := by
  refine le_antisymm ?_ (disjointMulCommonEnergyRatio_nonneg {a})
  rw [disjointMulCommonEnergyRatio_def]
  refine sup'_le _ _ fun X hX ↦ ?_
  rw [mem_powerset, subset_singleton_iff] at hX; rcases hX with rfl | rfl <;> simp

/-- Lower bound on `disjointMulCommonEnergyRatio A` from any partition `X ∪ Y = A`. -/
@[to_additive div_le_disjointAddCommonEnergyRatio
/-- Lower bound on `disjointAddCommonEnergyRatio A` from any partition `X ∪ Y = A`. -/]
lemma div_le_disjointMulCommonEnergyRatio {A X Y : Finset α} (hXY : Disjoint X Y) (hU : X ∪ Y = A) :
    (#X : ℝ) ^ 2 * (#Y : ℝ) ^ 2 / ((#A : ℝ) * (Eₘ[X, Y] : ℝ)) ≤ disjointMulCommonEnergyRatio A := by
  have hYeq : A \ X = Y := by rw [← hU, union_sdiff_cancel_left hXY]
  rw [disjointMulCommonEnergyRatio_def, ← hYeq]
  exact le_sup' (fun X ↦ (#X : ℝ) ^ 2 * (#(A \ X) : ℝ) ^ 2 / ((#A : ℝ) * (Eₘ[X, A \ X] : ℝ)))
    (mem_powerset.2 (hU ▸ subset_union_left))

/-- Product form of `Finset.div_le_disjointMulCommonEnergyRatio`. -/
@[to_additive card_pow_mul_le_disjointAddCommonEnergyRatio
/-- Product form of `Finset.div_le_disjointAddCommonEnergyRatio`. -/]
lemma card_pow_mul_le_disjointMulCommonEnergyRatio {A X Y : Finset α} (hXY : Disjoint X Y)
    (hU : X ∪ Y = A) :
    (#X : ℝ) ^ 2 * (#Y : ℝ) ^ 2 ≤ disjointMulCommonEnergyRatio A * (#A : ℝ) * (Eₘ[X, Y] : ℝ) := by
  by_cases hXne : X.Nonempty
  · by_cases hYne : Y.Nonempty
    · have hApos : (0 : ℝ) < #A := by exact_mod_cast (hXne.mono (hU ▸ subset_union_left)).card_pos
      have hEpos : (0 : ℝ) < Eₘ[X, Y] := by exact_mod_cast mulEnergy_pos hXne hYne
      linarith [(div_le_iff₀ (mul_pos hApos hEpos)).1 (div_le_disjointMulCommonEnergyRatio hXY hU)]
    · simp [not_nonempty_iff_eq_empty.1 hYne]
  · simp [not_nonempty_iff_eq_empty.1 hXne]

/-- Universal upper-bound characterization of `disjointMulCommonEnergyRatio A`. -/
@[to_additive /-- Universal upper-bound characterization of `disjointAddCommonEnergyRatio A`. -/]
lemma disjointMulCommonEnergyRatio_le_iff {A : Finset α} {r : ℝ} :
    disjointMulCommonEnergyRatio A ≤ r ↔
      ∀ X Y : Finset α, Disjoint X Y → X ∪ Y = A →
        (#X : ℝ) ^ 2 * (#Y : ℝ) ^ 2 / ((#A : ℝ) * (Eₘ[X, Y] : ℝ)) ≤ r := by
  refine ⟨fun hr X Y hXY hU ↦ (div_le_disjointMulCommonEnergyRatio hXY hU).trans hr, fun h ↦ ?_⟩
  rw [disjointMulCommonEnergyRatio_def]
  exact sup'_le _ _ fun X hX ↦
    h X (A \ X) disjoint_sdiff_self_right (union_sdiff_of_subset (mem_powerset.1 hX))

end Defs

section CommMonoid

variable [CommMonoid α]

/-- In a commutative monoid, `disjointMulCommonEnergyRatio A ≤ mulCommonEnergyRatio A 2`. -/
@[to_additive /-- In an additive commutative monoid,
`disjointAddCommonEnergyRatio A ≤ addCommonEnergyRatio A 2`. -/]
theorem disjointMulCommonEnergyRatio_le_two (A : Finset α) :
    disjointMulCommonEnergyRatio A ≤ mulCommonEnergyRatio A 2 := by
  rw [disjointMulCommonEnergyRatio_le_iff]
  intro X Y hXY hU
  have hXA : X ⊆ A := hU ▸ subset_union_left
  have hYA : Y ⊆ A := hU ▸ subset_union_right
  have hcard : (#X : ℝ) + (#Y : ℝ) = (#A : ℝ) := by
    exact_mod_cast (card_union_of_disjoint hXY).symm.trans (congr_arg card hU)
  rcases le_total ((#A : ℝ) / 2) (#X : ℝ) with hX | hX
  · exact div_le_mulCommonEnergyRatio hXA hYA hX
  · rw [show (#X : ℝ) ^ 2 * (#Y : ℝ) ^ 2 / ((#A : ℝ) * (Eₘ[X, Y] : ℝ)) =
        (#Y : ℝ) ^ 2 * (#X : ℝ) ^ 2 / ((#A : ℝ) * (Eₘ[Y, X] : ℝ)) by
      rw [mulEnergy_comm X Y, mul_comm ((#X : ℝ) ^ 2)]]
    exact div_le_mulCommonEnergyRatio hYA hXA (by linarith)

end CommMonoid

section Group

variable [Group α]

/-- In any group, `mulCommonEnergyRatio A T ≤ (σₘ[A] : ℝ)`. -/
@[to_additive /-- In any additive group, `addCommonEnergyRatio A T ≤ (σ[A] : ℝ)`. -/]
theorem mulCommonEnergyRatio_le_mulConst (A : Finset α) (T : ℝ) :
    mulCommonEnergyRatio A T ≤ (σₘ[A] : ℝ) := by
  have hσ : (0 : ℝ) ≤ (σₘ[A] : ℝ) := by positivity
  rw [mulCommonEnergyRatio_le_iff_of_nonneg hσ]
  intro B hB C hC _
  by_cases hBne : B.Nonempty
  · by_cases hCne : C.Nonempty
    · have hApos : (0 : ℝ) < #A := by exact_mod_cast (hBne.mono hB).card_pos
      have hEpos : (0 : ℝ) < Eₘ[B, C] := by exact_mod_cast mulEnergy_pos hBne hCne
      rw [div_le_iff₀ (mul_pos hApos hEpos), cast_mulConst]
      calc (#B : ℝ) ^ 2 * (#C : ℝ) ^ 2 ≤ (#(B * C) : ℝ) * (Eₘ[B, C] : ℝ) := by
            exact_mod_cast le_card_mul_mul_mulEnergy B C
        _ ≤ (#(A * A) : ℝ) * (Eₘ[B, C] : ℝ) := by gcongr
        _ = (#(A * A) : ℝ) / (#A : ℝ) * ((#A : ℝ) * (Eₘ[B, C] : ℝ)) := by field_simp
    · simp [not_nonempty_iff_eq_empty.1 hCne, hσ]
  · simp [not_nonempty_iff_eq_empty.1 hBne, hσ]

end Group

section CommGroup

variable [CommGroup α]

/-- In any commutative group, `mulCommonEnergyRatio A T ≤ (δₘ[A] : ℝ)`. -/
@[to_additive /-- In any additive commutative group, `addCommonEnergyRatio A T ≤ (δ[A] : ℝ)`. -/]
theorem mulCommonEnergyRatio_le_divConst (A : Finset α) (T : ℝ) :
    mulCommonEnergyRatio A T ≤ (δₘ[A] : ℝ) := by
  have hδ : (0 : ℝ) ≤ (δₘ[A] : ℝ) := by positivity
  rw [mulCommonEnergyRatio_le_iff_of_nonneg hδ]
  intro B hB C hC _
  by_cases hBne : B.Nonempty
  · by_cases hCne : C.Nonempty
    · have hApos : (0 : ℝ) < #A := by exact_mod_cast (hBne.mono hB).card_pos
      have hEpos : (0 : ℝ) < Eₘ[B, C] := by exact_mod_cast mulEnergy_pos hBne hCne
      rw [div_le_iff₀ (mul_pos hApos hEpos), cast_divConst]
      calc (#B : ℝ) ^ 2 * (#C : ℝ) ^ 2 = (#B : ℝ) ^ 2 * (#C⁻¹ : ℝ) ^ 2 := by rw [card_inv]
        _ ≤ (#(B * C⁻¹) : ℝ) * (Eₘ[B, C⁻¹] : ℝ) := by
          exact_mod_cast le_card_mul_mul_mulEnergy B C⁻¹
        _ = (#(B / C) : ℝ) * (Eₘ[B, C] : ℝ) := by rw [← div_eq_mul_inv, mulEnergy_inv_right]
        _ ≤ (#(A / A) : ℝ) * (Eₘ[B, C] : ℝ) := by gcongr
        _ = (#(A / A) : ℝ) / (#A : ℝ) * ((#A : ℝ) * (Eₘ[B, C] : ℝ)) := by field_simp
    · simp [not_nonempty_iff_eq_empty.1 hCne, hδ]
  · simp [not_nonempty_iff_eq_empty.1 hBne, hδ]

end CommGroup

section LeftCancelBounds

variable [Mul α] [IsLeftCancelMul α]

/-- In a left-cancellative magma, `1 ≤ mulCommonEnergyRatio A T` when `A.Nonempty` and `1 ≤ T`. -/
@[to_additive one_le_addCommonEnergyRatio /-- In a left-cancellative additive magma,
`1 ≤ addCommonEnergyRatio A T` when `A.Nonempty` and `1 ≤ T`. -/]
theorem one_le_mulCommonEnergyRatio {A : Finset α} {T : ℝ} (hA : A.Nonempty) (hT : 1 ≤ T) :
    1 ≤ mulCommonEnergyRatio A T := by
  have hApos : (0 : ℝ) < #A := by exact_mod_cast hA.card_pos
  have hEpos : (0 : ℝ) < Eₘ[A, A] := by exact_mod_cast mulEnergy_pos hA hA
  have hEcube : (Eₘ[A, A] : ℝ) ≤ (#A : ℝ) ^ 3 := by exact_mod_cast mulEnergy_self_le_card_cube A
  have h1 : (1 : ℝ) ≤ (#A : ℝ) ^ 2 * (#A : ℝ) ^ 2 / ((#A : ℝ) * (Eₘ[A, A] : ℝ)) := by
    rw [le_div_iff₀ (mul_pos hApos hEpos)]; linarith [mul_le_mul_of_nonneg_left hEcube hApos.le]
  exact h1.trans <| div_le_mulCommonEnergyRatio Subset.rfl Subset.rfl (div_le_self hApos.le hT)

/-- In a left-cancellative magma, `(1 : ℝ) / 2 ≤ disjointMulCommonEnergyRatio A` when `2 ≤ #A`. -/
@[to_additive /-- In a left-cancellative additive magma,
`(1 : ℝ) / 2 ≤ disjointAddCommonEnergyRatio A` when `2 ≤ #A`. -/]
theorem half_le_disjointMulCommonEnergyRatio {A : Finset α} (hA : 2 ≤ #A) :
    (1 : ℝ) / 2 ≤ disjointMulCommonEnergyRatio A := by
  obtain ⟨X, hXA, hXcard⟩ := exists_subset_card_eq (Nat.div_le_self #A 2)
  have hYcard : #(A \ X) = #A - #X := card_sdiff_of_subset hXA
  have hApos : (0 : ℝ) < #A := by exact_mod_cast (by omega : 0 < #A)
  have hEpos : (0 : ℝ) < Eₘ[X, A \ X] := by
    exact_mod_cast mulEnergy_pos (card_pos.1 (by omega)) (card_pos.1 (by omega))
  have hEle : (Eₘ[X, A \ X] : ℝ) ≤ (#X : ℝ) ^ 2 * (#(A \ X) : ℝ) := by
    exact_mod_cast mulEnergy_le_card_sq_mul X (A \ X)
  have hhalf : (#A : ℝ) ≤ 2 * (#(A \ X) : ℝ) := by exact_mod_cast (by omega : #A ≤ 2 * #(A \ X))
  refine (le_trans ?_ <| div_le_disjointMulCommonEnergyRatio
    disjoint_sdiff_self_right (union_sdiff_of_subset hXA))
  rw [div_le_div_iff₀ (by norm_num) (mul_pos hApos hEpos)]
  calc 1 * ((#A : ℝ) * (Eₘ[X, A \ X] : ℝ)) ≤ (#A : ℝ) * ((#X : ℝ) ^ 2 * (#(A \ X) : ℝ)) := by
        rw [one_mul]; exact mul_le_mul_of_nonneg_left hEle hApos.le
    _ ≤ (2 * (#(A \ X) : ℝ)) * ((#X : ℝ) ^ 2 * (#(A \ X) : ℝ)) :=
      mul_le_mul_of_nonneg_right hhalf (by positivity)
    _ = (#X : ℝ) ^ 2 * (#(A \ X) : ℝ) ^ 2 * 2 := by ring

/-- In a left-cancellative magma, `(1 : ℝ) / 2 ≤ mulCommonEnergyRatio A 2` when `2 ≤ #A`. -/
@[to_additive /-- In a left-cancellative additive magma,
`(1 : ℝ) / 2 ≤ addCommonEnergyRatio A 2` when `2 ≤ #A`. -/]
theorem half_le_mulCommonEnergyRatio_two {A : Finset α} (hA : 2 ≤ #A) :
    (1 : ℝ) / 2 ≤ mulCommonEnergyRatio A 2 :=
  (by norm_num : (1 : ℝ) / 2 ≤ 1).trans <|
    one_le_mulCommonEnergyRatio (card_pos.1 (by omega : 0 < #A)) (by norm_num)

end LeftCancelBounds

end CommonEnergyRatios

/-! ### 3. Schoen's Greedy Energy-Covering Lemma -/

section SchoenCovering

variable {α : Type*} [DecidableEq α]

@[to_additive]
private lemma mulEnergy_le_mulEnergy_sdiff_add_two_mul_card_inter [Mul α] [IsRightCancelMul α]
    (A B S : Finset α) : Eₘ[A, B] ≤ Eₘ[A \ S, B] + 2 * #(A ∩ S) * #B ^ 2 := by
  let Q := ((A ×ˢ A) ×ˢ (B ×ˢ B)).filter fun q ↦ q.1.1 * q.2.1 = q.1.2 * q.2.2
  let Q₁ := Q.filter fun q ↦ q.1.1 ∈ A ∩ S
  let Q₂ := Q.filter fun q ↦ q.1.2 ∈ A ∩ S
  have hsub : Q ⊆ (((A \ S) ×ˢ (A \ S)) ×ˢ (B ×ˢ B)).filter
      (fun q ↦ q.1.1 * q.2.1 = q.1.2 * q.2.2) ∪ (Q₁ ∪ Q₂) := by
    intro q hq
    have hq' := mem_filter.1 hq; have hp := mem_product.1 hq'.1; have hp1 := mem_product.1 hp.1
    by_cases h1 : q.1.1 ∈ S
    · exact mem_union.2 <| Or.inr <| mem_union.2 <| Or.inl <|
        mem_filter.2 ⟨hq, mem_inter.2 ⟨hp1.1, h1⟩⟩
    · by_cases h2 : q.1.2 ∈ S
      · exact mem_union.2 <| Or.inr <| mem_union.2 <| Or.inr <|
          mem_filter.2 ⟨hq, mem_inter.2 ⟨hp1.2, h2⟩⟩
      · exact mem_union.2 <| Or.inl <| mem_filter.2 ⟨mem_product.2 ⟨mem_product.2
          ⟨mem_sdiff.2 ⟨hp1.1, h1⟩, mem_sdiff.2 ⟨hp1.2, h2⟩⟩, hp.2⟩, hq'.2⟩
  have hQ₁ : #Q₁ ≤ #(A ∩ S) * #B ^ 2 := by
    calc #Q₁ ≤ #((A ∩ S) ×ˢ (B ×ˢ B)) := by
          refine card_le_card_of_injOn (fun q ↦ (q.1.1, q.2)) (fun ⟨⟨_, _⟩, _, _⟩ h ↦ by
            simp only [Q₁, Q, mem_coe, mem_filter, mem_product] at h ⊢; exact ⟨h.2, h.1.1.2⟩) ?_
          rintro ⟨⟨a₁, a₂⟩, b₁, b₂⟩ hx ⟨⟨a₁', a₂'⟩, b₁', b₂'⟩ hy hxy
          simp only [Prod.mk.injEq] at hxy; obtain ⟨rfl, rfl, rfl⟩ := hxy
          simp only [Q₁, Q, mem_coe, mem_filter] at hx hy
          rw [mul_right_cancel (hx.1.2.symm.trans hy.1.2)]
      _ = #(A ∩ S) * #B ^ 2 := by rw [card_product, card_product, sq]
  have hQ₂ : #Q₂ ≤ #(A ∩ S) * #B ^ 2 := by
    calc #Q₂ ≤ #((A ∩ S) ×ˢ (B ×ˢ B)) := by
          refine card_le_card_of_injOn (fun q ↦ (q.1.2, q.2)) (fun ⟨⟨_, _⟩, _, _⟩ h ↦ by
            simp only [Q₂, Q, mem_coe, mem_filter, mem_product] at h ⊢; exact ⟨h.2, h.1.1.2⟩) ?_
          rintro ⟨⟨a₁, a₂⟩, b₁, b₂⟩ hx ⟨⟨a₁', a₂'⟩, b₁', b₂'⟩ hy hxy
          simp only [Prod.mk.injEq] at hxy; obtain ⟨rfl, rfl, rfl⟩ := hxy
          simp only [Q₂, Q, mem_coe, mem_filter] at hx hy
          rw [mul_right_cancel (hx.1.2.trans hy.1.2.symm)]
      _ = #(A ∩ S) * #B ^ 2 := by rw [card_product, card_product, sq]
  have hmain := (card_le_card hsub).trans (card_union_le _ _)
  have hunion := card_union_le Q₁ Q₂
  rw [mulEnergy, mulEnergy]; linarith

variable [CommGroup α]

/-- **Translate-removal energy inequality**: if every translate `x • B` meets `A \ (X * B)` in at
most `θ` elements, then `(Eₘ[A, B] : ℝ) - θ * #A * #B ≤ 2 * #(A ∩ (X * B)) * #B ^ 2`. -/
@[to_additive
/-- **Translate-removal energy inequality**: if every translate `x +ᵥ B` meets `A \ (X + B)` in at
most `θ` elements, then `(E[A, B] : ℝ) - θ * #A * #B ≤ 2 * #(A ∩ (X + B)) * #B ^ 2`. -/]
theorem card_mulEnergy_sub_le_of_inter_smul {A B X : Finset α} {θ : ℝ}
    (hθ : ∀ x : α, (#((A \ (X * B)) ∩ (x • B)) : ℝ) ≤ θ) :
    (Eₘ[A, B] : ℝ) - θ * (#A : ℝ) * (#B : ℝ) ≤ 2 * (#(A ∩ (X * B)) : ℝ) * (#B : ℝ) ^ 2 := by
  let R := A \ (X * B)
  have hθ_nonneg : 0 ≤ θ := le_trans (Nat.cast_nonneg _) (hθ 1)
  have hrem : Eₘ[R, B] = ∑ x ∈ R / B, #(R ∩ (x • B)) ^ 2 := by
    rw [mulEnergy_eq_sum_sq_convolution_inv]; exact sum_congr rfl fun x _ ↦ by rw [card_inter_smul]
  have hsum : ∑ x ∈ R / B, #(R ∩ (x • B)) = #R * #B := by
    simp_rw [card_inter_smul]; rw [div_eq_mul_inv, sum_convolution, card_inv]
  have hER : (Eₘ[R, B] : ℝ) ≤ θ * (#A : ℝ) * (#B : ℝ) := by
    calc (Eₘ[R, B] : ℝ) = ∑ x ∈ R / B, (#(R ∩ (x • B)) : ℝ) ^ 2 := by exact_mod_cast hrem
      _ ≤ ∑ x ∈ R / B, θ * (#(R ∩ (x • B)) : ℝ) := sum_le_sum fun x _ ↦ by
        rw [sq]; exact mul_le_mul_of_nonneg_right (hθ x) (Nat.cast_nonneg _)
      _ = θ * (#R : ℝ) * (#B : ℝ) := by
        rw [← mul_sum, show ∑ x ∈ R / B, (#(R ∩ (x • B)) : ℝ) = #R * #B by exact_mod_cast hsum,
          mul_assoc]
      _ ≤ θ * (#A : ℝ) * (#B : ℝ) := by gcongr; exact sdiff_subset
  have hcut : (Eₘ[A, B] : ℝ) ≤ (Eₘ[R, B] : ℝ) + 2 * (#(A ∩ (X * B)) : ℝ) * (#B : ℝ) ^ 2 := by
    exact_mod_cast mulEnergy_le_mulEnergy_sdiff_add_two_mul_card_inter A B (X * B)
  linarith

@[to_additive]
private lemma exists_greedy_mul_cover (A B : Finset α) {K : ℝ} (hB : B.Nonempty) (hK : 0 < K) :
    ∀ (n : ℕ) (X₀ : Finset α), #(A \ (X₀ * B)) ≤ n →
      (#X₀ : ℝ) * ((#B : ℝ) / (2 * K)) ≤ (#(A ∩ (X₀ * B)) : ℝ) →
      ∃ X : Finset α, (#X : ℝ) * ((#B : ℝ) / (2 * K)) ≤ (#(A ∩ (X * B)) : ℝ) ∧
        ∀ x : α, (#((A \ (X * B)) ∩ (x • B)) : ℝ) < (#B : ℝ) / (2 * K) := by
  intro n
  have hBpos : (0 : ℝ) < #B := by exact_mod_cast hB.card_pos
  have hθ_pos : 0 < (#B : ℝ) / (2 * K) := by positivity
  induction n with
  | zero =>
    intro X₀ hn hinv
    exact ⟨X₀, hinv, fun x ↦ by simpa [card_eq_zero.1 (Nat.eq_zero_of_le_zero hn)] using hθ_pos⟩
  | succ n ih =>
    intro X₀ hn hinv
    by_cases hex : ∃ x : α, (#B : ℝ) / (2 * K) ≤ (#((A \ (X₀ * B)) ∩ (x • B)) : ℝ)
    · obtain ⟨x, hx⟩ := hex
      have hinter_pos : 0 < #((A \ (X₀ * B)) ∩ (x • B)) := by
        rw [← @Nat.cast_pos ℝ]; exact hθ_pos.trans_le hx
      have hx_not : x ∉ X₀ := fun hxX₀ ↦ by
        obtain ⟨y, hy⟩ := card_pos.1 hinter_pos
        rw [mem_inter, mem_sdiff] at hy; exact hy.1.2 (smul_finset_subset_mul hxX₀ hy.2)
      have hins : insert x X₀ * B = x • B ∪ X₀ * B := by rw [insert_eq, union_mul, singleton_mul]
      have hsdiff_eq : A \ (insert x X₀ * B) = (A \ (X₀ * B)) \ (x • B) := by
        ext z; simp only [hins, mem_sdiff, mem_union]; tauto
      have hcard_rem : #(A \ (insert x X₀ * B)) ≤ n := by
        have hpart := card_sdiff_add_card_inter (A \ (X₀ * B)) (x • B); rw [hsdiff_eq]; omega
      have hinter_eq : A ∩ (insert x X₀ * B) = (A ∩ (X₀ * B)) ∪ ((A \ (X₀ * B)) ∩ (x • B)) := by
        ext z; simp only [hins, mem_inter, mem_union, mem_sdiff]; tauto
      have hdisj : Disjoint (A ∩ (X₀ * B)) ((A \ (X₀ * B)) ∩ (x • B)) := by
        rw [disjoint_left]; intro z hz1 hz2
        rw [mem_inter] at hz1 hz2; rw [mem_sdiff] at hz2; exact hz2.1.2 hz1.2
      refine ih (insert x X₀) hcard_rem ?_
      rw [card_insert_of_notMem hx_not, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      have hcr : (#(A ∩ (insert x X₀ * B)) : ℝ) =
          (#(A ∩ (X₀ * B)) : ℝ) + (#((A \ (X₀ * B)) ∩ (x • B)) : ℝ) := by
        exact_mod_cast (by rw [hinter_eq, card_union_of_disjoint hdisj])
      linarith
    · push Not at hex; exact ⟨X₀, hinv, hex⟩

/-- **Schoen's greedy energy-covering lemma**: if `B` is nonempty, `0 < K`, and
`#A * #B ^ 2 / K ≤ Eₘ[A, B]` in a commutative group, then there exists `X` with
`#A / (4 * K * #B) ≤ #X ≤ 2 * K * #A / #B` and `#A / (4 * K) ≤ #(A ∩ (X * B))`. -/
@[to_additive
/-- **Schoen's greedy energy-covering lemma**: if `B` is nonempty, `0 < K`, and
`#A * #B ^ 2 / K ≤ E[A, B]` in an additive commutative group, then there exists `X` with
`#A / (4 * K * #B) ≤ #X ≤ 2 * K * #A / #B` and `#A / (4 * K) ≤ #(A ∩ (X + B))`. -/]
theorem exists_smul_card_inter_ge_of_le_mulEnergy {A B : Finset α} {K : ℝ} (hB : B.Nonempty)
    (hK : 0 < K) (hE : (#A : ℝ) * (#B : ℝ) ^ 2 / K ≤ (Eₘ[A, B] : ℝ)) :
    ∃ X : Finset α, (#A : ℝ) / (4 * K * #B) ≤ #X ∧ (#X : ℝ) ≤ 2 * K * #A / #B ∧
      (#A : ℝ) / (4 * K) ≤ #(A ∩ (X * B)) := by
  have hBpos : (0 : ℝ) < #B := by exact_mod_cast hB.card_pos
  obtain ⟨X, hinv, hmax⟩ := exists_greedy_mul_cover A B hB hK #(A \ (∅ * B)) ∅ le_rfl (by simp)
  have hX_upper : (#X : ℝ) ≤ 2 * K * (#A : ℝ) / (#B : ℝ) := by
    have hsub : (#(A ∩ (X * B)) : ℝ) ≤ (#A : ℝ) := by exact_mod_cast card_le_card inter_subset_left
    refine (le_div_iff₀ hBpos).2 ?_
    calc (#X : ℝ) * (#B : ℝ) = (#X : ℝ) * ((#B : ℝ) / (2 * K)) * (2 * K) := by field_simp
      _ ≤ (#A : ℝ) * (2 * K) := mul_le_mul_of_nonneg_right (hinv.trans hsub) (by positivity)
      _ = 2 * K * (#A : ℝ) := by ring
  have hinter_lower : (#A : ℝ) / (4 * K) ≤ (#(A ∩ (X * B)) : ℝ) := by
    have hcut := card_mulEnergy_sub_le_of_inter_smul (fun x ↦ (hmax x).le)
    have hhalf : (#A : ℝ) * (#B : ℝ) ^ 2 / (2 * K) ≤ 2 * (#(A ∩ (X * B)) : ℝ) * (#B : ℝ) ^ 2 := by
      linarith [show (#A : ℝ) * (#B : ℝ) ^ 2 / (2 * K) =
        (#A : ℝ) * (#B : ℝ) ^ 2 / K - ((#B : ℝ) / (2 * K)) * (#A : ℝ) * (#B : ℝ) by
        field_simp; ring]
    calc (#A : ℝ) / (4 * K) = ((#A : ℝ) * (#B : ℝ) ^ 2 / (2 * K)) / (2 * (#B : ℝ) ^ 2) := by
          field_simp; ring
      _ ≤ (2 * (#(A ∩ (X * B)) : ℝ) * (#B : ℝ) ^ 2) / (2 * (#B : ℝ) ^ 2) := by gcongr
      _ = (#(A ∩ (X * B)) : ℝ) := by field_simp
  have hX_lower : (#A : ℝ) / (4 * K * (#B : ℝ)) ≤ (#X : ℝ) := by
    have hXB : (#(A ∩ (X * B)) : ℝ) ≤ (#X : ℝ) * (#B : ℝ) := by
      exact_mod_cast (card_le_card inter_subset_right).trans card_mul_le
    calc (#A : ℝ) / (4 * K * (#B : ℝ)) = ((#A : ℝ) / (4 * K)) / (#B : ℝ) := by field_simp
      _ ≤ (#(A ∩ (X * B)) : ℝ) / (#B : ℝ) := by gcongr
      _ ≤ ((#X : ℝ) * (#B : ℝ)) / (#B : ℝ) := by gcongr
      _ = (#X : ℝ) := by field_simp
  exact ⟨X, hX_lower, hX_upper, hinter_lower⟩

end SchoenCovering

/-! ### 4. Concrete Witnesses and Non-Cancellative Sharpness -/

section Witnesses

/-- Exact evaluation on `{0, 1} : Finset ℤ`, proving `1 / 2` in
`Finset.half_le_disjointAddCommonEnergyRatio` is sharp. -/
theorem disjointAddCommonEnergyRatio_zero_one_int :
    disjointAddCommonEnergyRatio ({0, 1} : Finset ℤ) = 1 / 2 := by
  refine le_antisymm ?_ ?_
  · rw [disjointAddCommonEnergyRatio_le_iff]
    intro X Y hXY hU
    have hcard : #X + #Y = 2 := by
      simpa using (card_union_of_disjoint hXY).symm.trans (congr_arg card hU)
    rcases (by omega : #X = 0 ∨ #Y = 0 ∨ (#X = 1 ∧ #Y = 1)) with h | h | ⟨hX1, hY1⟩
    · rw [card_eq_zero.1 h]; norm_num
    · rw [card_eq_zero.1 h]; norm_num
    · have hE1 : (1 : ℝ) ≤ E[X, Y] := by
        exact_mod_cast (by simpa [hX1, hY1] using (le_addEnergy : #X * #Y ≤ E[X, Y]))
      rw [div_le_iff₀ (by positivity),
        show (#({0, 1} : Finset ℤ) : ℝ) = 2 by norm_num, hX1, hY1]; nlinarith
  · have hbound := div_le_disjointAddCommonEnergyRatio (A := ({0, 1} : Finset ℤ))
      (X := {0}) (Y := {1}) (by decide) (by decide)
    simpa [show E[({0} : Finset ℤ), {1}] = 1 by decide] using hbound

/-- Exact evaluation on `{0} : Finset ℤ` at `T = 1`, proving `1` in
`Finset.one_le_addCommonEnergyRatio` is sharp. -/
theorem addCommonEnergyRatio_singleton_int : addCommonEnergyRatio ({0} : Finset ℤ) 1 = 1 := by
  refine le_antisymm ?_ ?_
  · rw [addCommonEnergyRatio_le_iff (by norm_num : (1 : ℝ) ≤ 1)]
    intro B hB C hC _
    rcases subset_singleton_iff.1 hC with rfl | rfl; · norm_num
    rcases subset_singleton_iff.1 hB with rfl | rfl; · norm_num
    norm_num [show E[({0} : Finset ℤ), {0}] = 1 by decide]
  · simpa using one_le_addCommonEnergyRatio (A := ({0} : Finset ℤ)) ⟨0, by decide⟩ (by norm_num)

/-- Exact evaluation of the disjoint common energy ratio on `{0, 1, 2} : Finset ℤ`. -/
theorem disjointAddCommonEnergyRatio_zero_one_two_int :
    disjointAddCommonEnergyRatio ({0, 1, 2} : Finset ℤ) = 2 / 3 := by
  refine le_antisymm ?_ ?_
  · rw [disjointAddCommonEnergyRatio_le_iff]
    intro X Y hXY hU
    have hcard : #X + #Y = 3 := by
      simpa using (card_union_of_disjoint hXY).symm.trans (congr_arg card hU)
    rcases (by omega : #X = 0 ∨ #Y = 0 ∨ (#X = 1 ∧ #Y = 2) ∨ (#X = 2 ∧ #Y = 1)) with
      h | h | ⟨hX, hY⟩ | ⟨hX, hY⟩
    · rw [card_eq_zero.1 h]; norm_num
    · rw [card_eq_zero.1 h]; norm_num
    all_goals
      have hE : (2 : ℝ) ≤ E[X, Y] := by
        exact_mod_cast (by simpa [hX, hY] using (le_addEnergy : #X * #Y ≤ E[X, Y]))
      rw [show (#({0, 1, 2} : Finset ℤ) : ℝ) = 3 by norm_num, hX, hY, div_le_iff₀ (by positivity)]
      nlinarith
  · have hbound := div_le_disjointAddCommonEnergyRatio (A := ({0, 1, 2} : Finset ℤ))
      (X := {0}) (Y := {1, 2}) (by decide) (by decide)
    rw [show E[({0} : Finset ℤ), {1, 2}] = 2 by decide,
      show (#({0, 1, 2} : Finset ℤ) : ℝ) = 3 by norm_num] at hbound
    norm_num at hbound; exact hbound

private lemma addEnergy_subset_pair_zero_one_two_ge (B : Finset ℤ) (hBA : B ⊆ {0, 1, 2})
    (hB2 : #B = 2) : 8 ≤ E[B, {0, 1, 2}] := by
  have hcases : B = {0, 1} ∨ B = {0, 2} ∨ B = {1, 2} := by revert B; decide
  rcases hcases with rfl | rfl | rfl <;> decide

/-- Exact evaluation `addCommonEnergyRatio ({0, 1, 2} : Finset ℤ) 2 = 3 / 2`, separating
`disjointAddCommonEnergyRatio` (`2 / 3`) and `σ[{0, 1, 2}]` (`5 / 3`). -/
theorem addCommonEnergyRatio_zero_one_two_int :
    addCommonEnergyRatio ({0, 1, 2} : Finset ℤ) 2 = 3 / 2 := by
  let A : Finset ℤ := {0, 1, 2}
  have hA3 : (#A : ℝ) = 3 := by norm_num [A]
  refine le_antisymm ?_ ?_
  · rw [addCommonEnergyRatio_le_iff (by norm_num : (1 : ℝ) ≤ 2)]
    intro B hBA C hCA hBT
    have hB_le : #B ≤ 3 := (card_le_card hBA).trans (by decide)
    have hC_le : #C ≤ 3 := (card_le_card hCA).trans (by decide)
    have hB2 : 2 ≤ #B := by
      have : 3 ≤ 2 * #B := by exact_mod_cast (by linarith [hA3 ▸ hBT] : (3 : ℝ) ≤ 2 * (#B : ℝ))
      omega
    have hEge : #B * #C ≤ E[B, C] := le_addEnergy
    rcases (by omega : #C = 0 ∨ #C = 1 ∨ (#B = 2 ∧ #C = 2) ∨
        (#B = 3 ∧ #C = 2) ∨ (#B = 2 ∧ #C = 3) ∨ (#B = 3 ∧ #C = 3)) with
      hC0 | hC1 | ⟨hB2', hC2⟩ | ⟨hB3', hC2⟩ | ⟨hB2', hC3⟩ | ⟨hB3', hC3⟩
    · rw [card_eq_zero.1 hC0]; norm_num
    · have hE : (#B : ℝ) ≤ E[B, C] := by exact_mod_cast (by simpa [hC1] using hEge)
      have hBpos : (0 : ℝ) < #B := by exact_mod_cast (by omega : 0 < #B)
      rw [hA3, hC1, div_le_iff₀ (mul_pos (by norm_num) (hBpos.trans_le hE))]
      nlinarith [show (#B : ℝ) ≤ 3 by exact_mod_cast hB_le]
    · have hE4 : (4 : ℝ) ≤ E[B, C] := by exact_mod_cast (by simpa [hB2', hC2] using hEge)
      rw [hA3, hB2', hC2, div_le_iff₀ (by positivity)]; nlinarith
    · have hBAeq : B = A := eq_of_subset_of_card_le hBA (by rw [hB3']; decide)
      have hE8 : (8 : ℝ) ≤ E[B, C] := by
        rw [hBAeq, addEnergy_comm]; exact_mod_cast addEnergy_subset_pair_zero_one_two_ge C hCA hC2
      rw [hA3, hB3', hC2, div_le_iff₀ (by positivity)]; nlinarith
    · have hCAeq : C = A := eq_of_subset_of_card_le hCA (by rw [hC3]; decide)
      have hE8 : (8 : ℝ) ≤ E[B, C] := by
        rw [hCAeq]; exact_mod_cast addEnergy_subset_pair_zero_one_two_ge B hBA hB2'
      rw [hA3, hB2', hC3, div_le_iff₀ (by positivity)]; nlinarith
    · rw [eq_of_subset_of_card_le hBA (by rw [hB3']; decide),
        eq_of_subset_of_card_le hCA (by rw [hC3]; decide),
        show E[A, A] = 19 by decide, hA3]; norm_num
  · have hbound := div_le_addCommonEnergyRatio (A := A) (B := {0, 2}) (C := A)
      (T := 2) (by decide) Subset.rfl (by norm_num [A])
    rw [show E[({0, 2} : Finset ℤ), A] = 8 by decide, hA3] at hbound
    norm_num [A] at hbound; exact hbound

/-- Non-vacuity witness on `ℤ` for `Finset.exists_vadd_card_inter_ge_of_le_addEnergy`. -/
theorem exists_vadd_card_inter_ge_of_le_addEnergy_witness_int :
    let A : Finset ℤ := {0, 1, 2, 3}
    let B : Finset ℤ := {0, 1}
    (#A : ℝ) * (#B : ℝ) ^ 2 / 2 ≤ (E[A, B] : ℝ) ∧
    ∃ X : Finset ℤ, (#A : ℝ) / (4 * 2 * #B) ≤ #X ∧ (#X : ℝ) ≤ 2 * 2 * #A / #B ∧
      (#A : ℝ) / (4 * 2) ≤ #(A ∩ (X + B)) := by
  let A : Finset ℤ := {0, 1, 2, 3}; let B : Finset ℤ := {0, 1}
  have hhyp : (#A : ℝ) * (#B : ℝ) ^ 2 / 2 ≤ (E[A, B] : ℝ) := by
    rw [show E[A, B] = 14 by decide]; norm_num [A, B]
  exact ⟨hhyp, exists_vadd_card_inter_ge_of_le_addEnergy ⟨0, by decide⟩ (by norm_num) hhyp⟩

/-- Non-vacuity witness on `ℤ` for `Finset.ruzsa_covering_direct_add_le`. -/
theorem ruzsa_covering_direct_add_witness_int :
    let A : Finset ℤ := {0, 1, 2, 3, 4}
    let B : Finset ℤ := {0, 1}
    ∃ F ⊆ A, (F : Set ℤ).PairwiseDisjoint (· +ᵥ B) ∧ #(F + B) = #F * #B ∧
      (#F : ℝ) ≤ 3 ∧ A ⊆ F + (B - B) := by
  let A : Finset ℤ := {0, 1, 2, 3, 4}; let B : Finset ℤ := {0, 1}
  exact ruzsa_covering_direct_add_le ⟨0, by decide⟩
    (by rw [show #(A + B) = 6 by decide]; norm_num [B])

/-- Cancellativity sharpness counterexample: in `(ZMod 9, *)`, `A = {0, 3, 6}` has `#A = 3 ≥ 2`,
yet `disjointMulCommonEnergyRatio A < 1 / 2` and `mulCommonEnergyRatio A 2 < 1 / 2`. -/
theorem exists_mulCommonEnergyRatio_lt_half :
    ∃ (α : Type) (_ : CommMonoid α) (_ : DecidableEq α) (A : Finset α),
      2 ≤ #A ∧ disjointMulCommonEnergyRatio A < 1 / 2 ∧ mulCommonEnergyRatio A 2 < 1 / 2 := by
  let A : Finset (ZMod 9) := {0, 3, 6}
  have hmul_zero : ∀ a ∈ A, ∀ b ∈ A, a * b = 0 := by decide
  have hE_eq : ∀ B ⊆ A, ∀ C ⊆ A, Eₘ[B, C] = #B ^ 2 * #C ^ 2 := fun B hBA C hCA ↦ by
    rw [mulEnergy, filter_eq_self.2]
    · rw [card_product, card_product, card_product, sq, sq]
    · intro q hq; rw [mem_product, mem_product, mem_product] at hq
      rw [hmul_zero q.1.1 (hBA hq.1.1) q.2.1 (hCA hq.2.1),
        hmul_zero q.1.2 (hBA hq.1.2) q.2.2 (hCA hq.2.2)]
  have hratio_le : mulCommonEnergyRatio A 2 ≤ 1 / 3 := by
    rw [mulCommonEnergyRatio_le_iff (by norm_num : (1 : ℝ) ≤ 2)]
    intro B hBA C hCA _; rw [hE_eq B hBA C hCA]
    by_cases hBC : (#B : ℝ) ^ 2 * (#C : ℝ) ^ 2 = 0
    · simp [hBC]
    · have hA3 : (#A : ℝ) = 3 := by exact_mod_cast (by decide : #A = 3)
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, hA3,
        mul_comm (3 : ℝ), div_mul_eq_div_div, div_self hBC]
  exact ⟨ZMod 9, inferInstance, inferInstance, A, by decide,
    (disjointMulCommonEnergyRatio_le_two A).trans_lt (hratio_le.trans_lt (by norm_num)),
    hratio_le.trans_lt (by norm_num)⟩

end Witnesses

end Finset
