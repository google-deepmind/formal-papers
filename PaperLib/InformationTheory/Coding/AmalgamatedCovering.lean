module

public import PaperLib.InformationTheory.Coding.SpherePacking

import TauCeti.InformationTheory.Hamming

/-!
# Complement-Closed Covering Codes, Amalgamated Direct Sums, and Generalized Covering Radius

This module formalizes covering-code constructions and generalized covering invariants on canonical
`Mathlib` and `TauCeti` carriers (`TauCeti.coveringRadius`, `TauCeti.hammingDistInf`,
`TauCeti.repetitionCode`, `Matrix.generatedBy`, `ℕ∞`, and `ZMod 2`):
1. **Complement-closed half-codes**: `IsComplementClosed`, `IsComplementFreeRep`, half-code count.
2. **Cartesian product codes**: `prodCode`, covering-radius additivity, and half-code scaling.
3. **Normality & amalgamated direct sum**: `coordCoveringNorm`, `IsNormalCode`,
   `amalgamatedDirectSum`, covering bound `≤ ρ(A) + ρ(B)`, and `amalgGeneratorMatrix`.
4. **Odd-length repetition codes**: `R_{2k+1}` covering radius `k`, normality, amalgamation.
5. **Piecewise-constant codes**: `blockWeightVec`, `manhattanDist`, Manhattan iff, binary count.
6. **Generalized covering radius**: `jointDiscrepancySupport`, `generalizedCoveringRadius`.
7. **Witnesses over `ZMod 2`**: `R_2(R_3) = 2`, length-`0` odd code, non-normal `{0}`.

## Main declarations

* `InformationTheory.IsComplementClosed`, `InformationTheory.IsComplementFreeRep`,
  `InformationTheory.complementFreeRep`, `InformationTheory.complementFreeCard`,
  `InformationTheory.isComplementClosed_iff_const_one_mem`,
  `InformationTheory.card_eq_two_mul_complementFreeCard`,
  `InformationTheory.complementFreeCard_univ`: complement-closed codes and half-code sizes.
* `InformationTheory.prodCode`, `InformationTheory.coveringRadius_prodCode`,
  `InformationTheory.complementFreeCard_prodCode_univ`: Cartesian product covering radii.
* `InformationTheory.coordSlice`, `InformationTheory.coordCoveringNorm`,
  `InformationTheory.IsAcceptableCoord`, `InformationTheory.IsNormalCode`,
  `InformationTheory.amalgamatedDirectSum`, `InformationTheory.amalgamatedDirectSumSubmodule`,
  `InformationTheory.coveringRadius_amalgamatedDirectSum_le`,
  `InformationTheory.amalgGeneratorMatrix`,
  `InformationTheory.isGeneratorMatrix_amalgGeneratorMatrix`: normality and amalgamated sums.
* `InformationTheory.coveringRadius_repetitionCode_odd`,
  `InformationTheory.isNormalCode_repetitionCode_odd`,
  `InformationTheory.amalgamatedRepProjLeftEquiv`,
  `InformationTheory.isComplementClosed_amalgamatedDirectSum_repetition_iff`,
  `InformationTheory.coveringRadius_amalgamatedDirectSum_repetition_le`: odd-repetition extensions.
* `InformationTheory.blockWeightVec`, `InformationTheory.IsPiecewiseConstant`,
  `InformationTheory.piecewiseConstantCode`, `InformationTheory.manhattanDist`,
  `InformationTheory.coveringRadius_piecewiseConstantCode_le_iff_manhattan`,
  `InformationTheory.card_piecewiseConstantCode_zmod_two`: piecewise-constant Manhattan codes.
* `InformationTheory.jointDiscrepancySupport`, `InformationTheory.generalizedCoveringRadius`,
  `InformationTheory.generalizedCoveringRadius_one`,
  `InformationTheory.generalizedCoveringRadius_le_mul_coveringRadius`,
  `InformationTheory.generalizedCoveringRadius_repetitionCode_fin_three_zmod_two`: generalized
  covering radius and sharpness witnesses.

## References

* Vinayak Ramkumar, Netanel Raviv, Itzhak Tamo, *Access-Redundancy Tradeoffs in Quantized Linear
  Computations*, arXiv:2305.06101 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset Function Matrix Set TauCeti

namespace InformationTheory

/-! ### 1. Complement-closed codes and complement-free half-codes -/

section ComplementClosed
variable {ι : Type*}

private lemma zmod_two_add_one_add_one (x : ι → ZMod 2) : x + 1 + 1 = x := by
  ext i; simp only [Pi.add_apply, Pi.one_apply, add_assoc]
  rw [show (1 : ZMod 2) + 1 = 0 from by decide, add_zero]

private lemma zmod_two_ne_zero_iff_eq_one (a : ZMod 2) : a ≠ 0 ↔ a = 1 :=
  (by decide : ∀ x : ZMod 2, x ≠ 0 ↔ x = 1) a

private lemma zmod_two_add_one_apply_eq_zero {x : ι → ZMod 2} {i : ι} (hx : x i ≠ 0) :
    (x + 1) i = 0 := by
  rw [Pi.add_apply, Pi.one_apply, (zmod_two_ne_zero_iff_eq_one (x i)).mp hx]; decide

private lemma zmod_two_add_one_apply_ne (x : ι → ZMod 2) (i : ι) : (x + 1) i ≠ x i := by
  rw [Pi.add_apply, Pi.one_apply]; exact fun h ↦ one_ne_zero (add_eq_left.mp h)

/-- A binary code `C ⊆ ι → ZMod 2` is complement-closed if `c + 1 ∈ C` for every `c ∈ C`. -/
def IsComplementClosed (C : Set (ι → ZMod 2)) : Prop := ∀ c ∈ C, c + 1 ∈ C

/-- Definitional expansion of `InformationTheory.IsComplementClosed`. -/
theorem isComplementClosed_def (C : Set (ι → ZMod 2)) :
    IsComplementClosed C = (∀ c ∈ C, c + 1 ∈ C) := by rfl

@[simp, grind =] theorem isComplementClosed_iff {C : Set (ι → ZMod 2)} :
    IsComplementClosed C ↔ ∀ c ∈ C, c + 1 ∈ C := by rfl

/-- A binary linear code `C : LinearCode (ZMod 2) ι` is complement-closed iff `1 ∈ C`. -/
theorem isComplementClosed_iff_const_one_mem (C : LinearCode (ZMod 2) ι) :
    IsComplementClosed (C : Set (ι → ZMod 2)) ↔ (1 : ι → ZMod 2) ∈ C :=
  ⟨fun h ↦ by simpa using h 0 C.zero_mem, fun h1 c hc ↦ C.add_mem hc h1⟩

/-- Every code of length zero (`IsEmpty ι`) is complement-closed since `1 = 0`. -/
theorem isComplementClosed_of_isEmpty [IsEmpty ι] (C : Set (ι → ZMod 2)) :
    IsComplementClosed C := fun c hc ↦ by
  simpa [show (1 : ι → ZMod 2) = 0 from Subsingleton.elim _ _] using hc

/-- `H` is a complement-free representative set for `C` if `H ⊆ C`, `c ∈ H ∨ c + 1 ∈ H` for all
`c ∈ C`, and `c ∈ H → c + 1 ∉ H`. -/
def IsComplementFreeRep (C H : Set (ι → ZMod 2)) : Prop :=
  H ⊆ C ∧ (∀ c ∈ C, c ∈ H ∨ c + 1 ∈ H) ∧ ∀ c ∈ H, c + 1 ∉ H

/-- Definitional expansion of `InformationTheory.IsComplementFreeRep`. -/
theorem isComplementFreeRep_def (C H : Set (ι → ZMod 2)) :
    IsComplementFreeRep C H = (H ⊆ C ∧ (∀ c ∈ C, c ∈ H ∨ c + 1 ∈ H) ∧ ∀ c ∈ H, c + 1 ∉ H) := by rfl

@[simp, grind =] theorem isComplementFreeRep_iff {C H : Set (ι → ZMod 2)} :
    IsComplementFreeRep C H ↔ H ⊆ C ∧ (∀ c ∈ C, c ∈ H ∨ c + 1 ∈ H) ∧ ∀ c ∈ H, c + 1 ∉ H := by rfl

/-- Any two complement-free representative sets for `C` have equal cardinality. -/
theorem natCard_eq_of_isComplementFreeRep {C H₁ H₂ : Set (ι → ZMod 2)}
    (h₁ : IsComplementFreeRep C H₁) (h₂ : IsComplementFreeRep C H₂) :
    Nat.card H₁ = Nat.card H₂ := by
  classical
  exact Nat.card_congr
    { toFun := fun x ↦ ⟨if x.val ∈ H₂ then x.val else x.val + 1, by
        split_ifs with hx2
        · exact hx2
        · exact (h₂.2.1 x.val (h₁.1 x.property)).resolve_left hx2⟩
      invFun := fun y ↦ ⟨if y.val ∈ H₁ then y.val else y.val + 1, by
        split_ifs with hy1
        · exact hy1
        · exact (h₁.2.1 y.val (h₂.1 y.property)).resolve_left hy1⟩
      left_inv := fun x ↦ Subtype.ext <| by
        by_cases hx2 : x.val ∈ H₂ <;> simp [hx2, x.property, h₁.2.2 x.val, zmod_two_add_one_add_one]
      right_inv := fun y ↦ Subtype.ext <| by
        by_cases hy1 : y.val ∈ H₁ <;> simp [hy1, y.property, h₂.2.2 y.val,
            zmod_two_add_one_add_one] }

/-- At length zero (`IsEmpty ι`), no nonempty binary code admits a complement-free rep. -/
theorem not_isComplementFreeRep_of_isEmpty [IsEmpty ι] {C H : Set (ι → ZMod 2)}
    (hC : C.Nonempty) : ¬ IsComplementFreeRep C H := by
  rintro ⟨_, hcov, hfree⟩; obtain ⟨c, hc⟩ := hC
  have hc1 : c + 1 = c := Subsingleton.elim _ _
  rcases hcov c hc with h | h <;> [exact hfree c h (hc1.symm ▸ h);
    exact hfree c (hc1 ▸ h) (hc1.symm ▸ hc1 ▸ h)]

/-- Canonical complement-free representative set `H(C)` anchored at `i₀`. -/
def complementFreeRep (C : Set (ι → ZMod 2)) (i₀ : ι) : Set (ι → ZMod 2) :=
  {c ∈ C | c i₀ = 0 ∨ c + 1 ∉ C}

/-- Definitional expansion of `InformationTheory.complementFreeRep`. -/
theorem complementFreeRep_def (C : Set (ι → ZMod 2)) (i₀ : ι) :
    complementFreeRep C i₀ = {c ∈ C | c i₀ = 0 ∨ c + 1 ∉ C} := by rfl

@[simp, grind =] theorem mem_complementFreeRep {C : Set (ι → ZMod 2)} {i₀ : ι} {c : ι → ZMod 2} :
    c ∈ complementFreeRep C i₀ ↔ c ∈ C ∧ (c i₀ = 0 ∨ c + 1 ∉ C) := by rfl

/-- `complementFreeRep C i₀` is a complement-free representative set for `C`. -/
theorem isComplementFreeRep_complementFreeRep (C : Set (ι → ZMod 2)) (i₀ : ι) :
    IsComplementFreeRep C (complementFreeRep C i₀) := by
  refine ⟨fun _ hc ↦ hc.1, fun c hc ↦ ?_, fun c hc hc1 ↦ ?_⟩
  · by_cases hmem : c ∈ complementFreeRep C i₀
    · exact Or.inl hmem
    · simp only [mem_complementFreeRep, not_and, not_or, not_not] at hmem
      exact Or.inr ⟨(hmem hc).2, Or.inl (zmod_two_add_one_apply_eq_zero (hmem hc).1)⟩
  · rw [mem_complementFreeRep] at hc hc1
    exact zmod_two_add_one_apply_ne c i₀
      ((hc1.2.resolve_right (not_not.mpr (by simpa [zmod_two_add_one_add_one] using hc.1))).trans
        (hc.2.resolve_right (not_not.mpr hc1.1)).symm)

/-- The half-code cardinality `c_hat(C)` of a binary code `C` of positive length. -/
noncomputable def complementFreeCard [Nonempty ι] (C : Set (ι → ZMod 2)) : ℕ :=
  Nat.card (complementFreeRep C (Classical.arbitrary ι))

/-- Definitional expansion of `InformationTheory.complementFreeCard`. -/
theorem complementFreeCard_def [Nonempty ι] (C : Set (ι → ZMod 2)) :
    complementFreeCard C = Nat.card (complementFreeRep C (Classical.arbitrary ι)) := by rfl

/-- Every complement-free representative set `H` for `C` has cardinality `complementFreeCard C`. -/
theorem natCard_eq_complementFreeCard_of_isComplementFreeRep [Nonempty ι]
    {C H : Set (ι → ZMod 2)} (hH : IsComplementFreeRep C H) :
    Nat.card H = complementFreeCard C :=
  natCard_eq_of_isComplementFreeRep hH (isComplementFreeRep_complementFreeRep C _)

/-- If `C ⊆ ι → ZMod 2` is complement-closed and `ι` is nonempty, then `|C| = 2 * c_hat(C)`. -/
theorem card_eq_two_mul_complementFreeCard [Nonempty ι] {C : Set (ι → ZMod 2)}
    (hC : IsComplementClosed C) : Nat.card C = 2 * complementFreeCard C := by
  classical
  let H := complementFreeRep C (Classical.arbitrary ι)
  have hH : IsComplementFreeRep C H := isComplementFreeRep_complementFreeRep C _
  have heq : (H × Bool) ≃ C :=
    { toFun := fun ⟨x, b⟩ ↦ ⟨if b then x.val else x.val + 1, by
        cases b <;> [exact hC x.val (hH.1 x.property); exact hH.1 x.property]⟩
      invFun := fun c ↦ if hc : c.val ∈ H then (⟨c.val, hc⟩, true)
        else (⟨c.val + 1, (hH.2.1 c.val c.property).resolve_left hc⟩, false)
      left_inv := fun ⟨x, b⟩ ↦ by
        cases b <;> simp [hH.2.2 x.val, x.property, zmod_two_add_one_add_one]
      right_inv := fun c ↦ by by_cases hc : c.val ∈ H <;> simp [hc, zmod_two_add_one_add_one] }
  rw [← Nat.card_congr heq, Nat.card_prod, Nat.card_eq_fintype_card (α := Bool),
    Fintype.card_bool, mul_comm, complementFreeCard_def]

/-- For nonempty finite `ι`, `complementFreeCard Set.univ = 2 ^ (|ι| - 1)`. -/
theorem complementFreeCard_univ [Fintype ι] [Nonempty ι] :
    complementFreeCard (Set.univ : Set (ι → ZMod 2)) = 2 ^ (Fintype.card ι - 1) := by
  classical
  have h2 := card_eq_two_mul_complementFreeCard (C := (Set.univ : Set (ι → ZMod 2))) fun _ _ ↦ ⟨⟩
  have hcard : Nat.card (Set.univ : Set (ι → ZMod 2)) = 2 ^ Fintype.card ι := by
    rw [Nat.card_congr (Equiv.Set.univ (ι → ZMod 2)), Nat.card_eq_fintype_card, Fintype.card_fun,
      ZMod.card]
  have hpow : 2 ^ Fintype.card ι = 2 * 2 ^ (Fintype.card ι - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel Fintype.card_pos, pow_succ']
  omega

end ComplementClosed

/-! ### 2. Cartesian product codes and covering radius scaling -/

section ProductCode
variable {ι₁ ι₂ α : Type*}

/-- Cartesian product code `C₁ × C₂` on the disjoint union `ι₁ ⊕ ι₂ → α`. -/
def prodCode (C₁ : Set (ι₁ → α)) (C₂ : Set (ι₂ → α)) : Set (ι₁ ⊕ ι₂ → α) :=
  {z | (fun i ↦ z (.inl i)) ∈ C₁ ∧ (fun j ↦ z (.inr j)) ∈ C₂}

/-- Definitional expansion of `InformationTheory.prodCode`. -/
theorem prodCode_def (C₁ : Set (ι₁ → α)) (C₂ : Set (ι₂ → α)) :
    prodCode C₁ C₂ = {z | (fun i ↦ z (.inl i)) ∈ C₁ ∧ (fun j ↦ z (.inr j)) ∈ C₂} := by rfl

@[simp, grind =] theorem mem_prodCode {C₁ : Set (ι₁ → α)} {C₂ : Set (ι₂ → α)} {z : ι₁ ⊕ ι₂ → α} :
    z ∈ prodCode C₁ C₂ ↔ (fun i ↦ z (.inl i)) ∈ C₁ ∧ (fun j ↦ z (.inr j)) ∈ C₂ := by rfl

theorem sumElim_mem_prodCode {C₁ : Set (ι₁ → α)} {C₂ : Set (ι₂ → α)}
    {x : ι₁ → α} {y : ι₂ → α} : Sum.elim x y ∈ prodCode C₁ C₂ ↔ x ∈ C₁ ∧ y ∈ C₂ := by rfl

/-- `prodCode C₁ C₂` is nonempty iff both `C₁` and `C₂` are nonempty. -/
theorem prodCode_nonempty_iff {C₁ : Set (ι₁ → α)} {C₂ : Set (ι₂ → α)} :
    (prodCode C₁ C₂).Nonempty ↔ C₁.Nonempty ∧ C₂.Nonempty :=
  ⟨fun ⟨_, hz⟩ ↦ ⟨⟨_, hz.1⟩, ⟨_, hz.2⟩⟩, fun ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ ↦ ⟨Sum.elim x y, hx, hy⟩⟩

/-- Cardinality of a Cartesian product code: `|C₁ × C₂| = |C₁| * |C₂|`. -/
theorem card_prodCode (C₁ : Set (ι₁ → α)) (C₂ : Set (ι₂ → α)) :
    Nat.card (prodCode C₁ C₂) = Nat.card C₁ * Nat.card C₂ := by
  have heq : prodCode C₁ C₂ ≃ C₁ × C₂ :=
    { toFun := fun z ↦
        (⟨fun i ↦ z.val (.inl i), z.property.1⟩, ⟨fun j ↦ z.val (.inr j), z.property.2⟩)
      invFun := fun ⟨x, y⟩ ↦ ⟨Sum.elim x.val y.val, x.property, y.property⟩
      left_inv := fun z ↦ Subtype.ext (funext fun k ↦ by cases k <;> rfl)
      right_inv := fun ⟨_, _⟩ ↦ Prod.ext (Subtype.ext rfl) (Subtype.ext rfl) }
  rw [Nat.card_congr heq, Nat.card_prod]

/-- Coordinate reindexing along `Equiv.piCongrLeft'` preserves covering radius. -/
theorem coveringRadius_image_piCongrLeft' [Fintype ι₁] [Fintype ι₂] [Fintype α] [DecidableEq α]
    (e : ι₁ ≃ ι₂) (C : Set (ι₁ → α)) :
    coveringRadius (Equiv.piCongrLeft' (fun _ ↦ α) e '' C) = coveringRadius C := by
  rcases C.eq_empty_or_nonempty with rfl | hC
  · simp
  · have hC' : (Equiv.piCongrLeft' (fun _ ↦ α) e '' C).Nonempty := hC.image _
    have heq : ∀ x : ι₁ → α, (Equiv.piCongrLeft' (fun _ ↦ α) e x) ∘ e = x := fun x ↦
      funext fun i ↦ by simp [Equiv.piCongrLeft']
    refine le_antisymm ((coveringRadius_le_iff hC').mpr fun z ↦ ?_)
      ((coveringRadius_le_iff hC).mpr fun y ↦ ?_)
    · obtain ⟨c, hc, hb⟩ := (coveringRadius_le_iff hC).mp le_rfl (z ∘ e)
      have h1 := mem_hammingBall.mp hb; rw [← heq c, Equiv.hammingDist_comp] at h1
      exact ⟨Equiv.piCongrLeft' (fun _ ↦ α) e c, ⟨c, hc, rfl⟩, mem_hammingBall.mpr h1⟩
    · obtain ⟨_, ⟨c, hc, rfl⟩, hb⟩ :=
        (coveringRadius_le_iff hC').mp le_rfl (Equiv.piCongrLeft' (fun _ ↦ α) e y)
      have h1 := mem_hammingBall.mp hb; rw [← Equiv.hammingDist_comp e, heq, heq] at h1
      exact ⟨c, hc, mem_hammingBall.mpr h1⟩

/-- Covering radius of a Cartesian product code is at most the sum of the covering radii. -/
theorem coveringRadius_prodCode_le [Fintype ι₁] [Fintype ι₂] [Fintype α] [DecidableEq α]
    (C₁ : Set (ι₁ → α)) (C₂ : Set (ι₂ → α)) :
    coveringRadius (prodCode C₁ C₂) ≤ coveringRadius C₁ + coveringRadius C₂ := by
  rcases C₁.eq_empty_or_nonempty with rfl | h₁
  · simp [show prodCode (∅ : Set (ι₁ → α)) C₂ = ∅ from by ext z; simp]
  rcases C₂.eq_empty_or_nonempty with rfl | h₂
  · simp [show prodCode C₁ (∅ : Set (ι₂ → α)) = ∅ from by ext z; simp]
  rw [coveringRadius_le_iff (prodCode_nonempty_iff.mpr ⟨h₁, h₂⟩)]; intro z
  obtain ⟨c₁, hc₁, hb₁⟩ := (coveringRadius_le_iff h₁).mp le_rfl (fun i ↦ z (.inl i))
  obtain ⟨c₂, hc₂, hb₂⟩ := (coveringRadius_le_iff h₂).mp le_rfl (fun j ↦ z (.inr j))
  refine ⟨Sum.elim c₁ c₂, ⟨hc₁, hc₂⟩, mem_hammingBall.mpr ?_⟩
  rw [← Sum.elim_comp_inl_inr z, hammingDist_sumElim]
  exact Nat.add_le_add (mem_hammingBall.mp hb₁) (mem_hammingBall.mp hb₂)

private lemma exists_coveringRadius_le_hammingDistInf {ι : Type*} [Fintype ι] [Fintype α]
    [DecidableEq α] {C : Set (ι → α)} (hC : C.Nonempty) :
    ∃ y : ι → α, coveringRadius C ≤ hammingDistInf y C := by
  by_contra hlt; push Not at hlt
  have hle : coveringRadius C ≤ coveringRadius C - 1 := (coveringRadius_le_iff hC).mpr fun y ↦
    let ⟨c, hc, hd⟩ := (hammingDistInf_le_iff hC).mp (Nat.le_pred_of_lt (hlt y))
    ⟨c, hc, mem_hammingBall.mpr ((hammingDist_comm c y).trans_le hd)⟩
  have hpos : 0 < coveringRadius C := lt_of_le_of_lt (Nat.zero_le _) (hlt hC.some)
  omega

/-- Covering radius of a nonempty Cartesian product code equals the sum of the covering radii. -/
theorem coveringRadius_prodCode [Fintype ι₁] [Fintype ι₂] [Fintype α] [DecidableEq α]
    {C₁ : Set (ι₁ → α)} {C₂ : Set (ι₂ → α)} (h₁ : C₁.Nonempty) (h₂ : C₂.Nonempty) :
    coveringRadius (prodCode C₁ C₂) = coveringRadius C₁ + coveringRadius C₂ := by
  refine le_antisymm (coveringRadius_prodCode_le C₁ C₂) ?_
  have hprod : (prodCode C₁ C₂).Nonempty := prodCode_nonempty_iff.mpr ⟨h₁, h₂⟩
  obtain ⟨y₁, hy₁⟩ := exists_coveringRadius_le_hammingDistInf h₁
  obtain ⟨y₂, hy₂⟩ := exists_coveringRadius_le_hammingDistInf h₂
  obtain ⟨c, hc, hdist⟩ := exists_mem_hammingDist_eq_hammingDistInf (Sum.elim y₁ y₂) hprod
  rw [mem_prodCode] at hc
  have hsum : hammingDist (Sum.elim y₁ y₂) c =
      hammingDist y₁ (fun i ↦ c (.inl i)) + hammingDist y₂ (fun j ↦ c (.inr j)) := by
    rw [← Sum.elim_comp_inl_inr c, hammingDist_sumElim]; rfl
  have h1 := hy₁.trans (hammingDistInf_le hc.1); have h2 := hy₂.trans (hammingDistInf_le hc.2)
  have hle_prod := hammingDistInf_le_coveringRadius hprod (Sum.elim y₁ y₂)
  omega

/-- Product of two complement-closed binary codes is complement-closed. -/
theorem IsComplementClosed.prodCode {C₁ : Set (ι₁ → ZMod 2)} {C₂ : Set (ι₂ → ZMod 2)}
    (h₁ : IsComplementClosed C₁) (h₂ : IsComplementClosed C₂) :
    IsComplementClosed (prodCode C₁ C₂) := fun z hz ↦
  ⟨h₁ (fun i ↦ z (.inl i)) hz.1, h₂ (fun j ↦ z (.inr j)) hz.2⟩

/-- Complement-closure characterization for nonempty Cartesian product codes. -/
theorem isComplementClosed_prodCode_iff {C₁ : Set (ι₁ → ZMod 2)} {C₂ : Set (ι₂ → ZMod 2)}
    (h₁ : C₁.Nonempty) (h₂ : C₂.Nonempty) :
    IsComplementClosed (prodCode C₁ C₂) ↔ IsComplementClosed C₁ ∧ IsComplementClosed C₂ :=
  ⟨fun h ↦ ⟨fun x hx ↦ (h (Sum.elim x h₂.some) ⟨hx, h₂.some_mem⟩).1,
      fun y hy ↦ (h (Sum.elim h₁.some y) ⟨h₁.some_mem, hy⟩).2⟩,
    fun ⟨hc₁, hc₂⟩ ↦ hc₁.prodCode hc₂⟩

/-- Half-code scaling when multiplying a positive-length binary code by `Set.univ`. -/
theorem complementFreeCard_prodCode_univ [Nonempty ι₁] [Fintype ι₂] (C₁ : Set (ι₁ → ZMod 2)) :
    complementFreeCard (prodCode C₁ (Set.univ : Set (ι₂ → ZMod 2))) =
      complementFreeCard C₁ * 2 ^ Fintype.card ι₂ := by
  classical
  let H₁ := complementFreeRep C₁ (Classical.arbitrary ι₁)
  have hH₁ : IsComplementFreeRep C₁ H₁ := isComplementFreeRep_complementFreeRep C₁ _
  let H := prodCode H₁ (Set.univ : Set (ι₂ → ZMod 2))
  have hH : IsComplementFreeRep (prodCode C₁ (Set.univ : Set (ι₂ → ZMod 2))) H := by
    refine ⟨fun z hz ↦ ⟨hH₁.1 hz.1, trivial⟩, fun z hz ↦ ?_, fun z hz hz1 ↦
      hH₁.2.2 (fun i ↦ z (.inl i)) hz.1 hz1.1⟩
    rcases hH₁.2.1 (fun i ↦ z (.inl i)) hz.1 with hm | hm
    · exact Or.inl ⟨hm, trivial⟩
    · exact Or.inr ⟨hm, trivial⟩
  rw [← natCard_eq_complementFreeCard_of_isComplementFreeRep hH, card_prodCode,
    complementFreeCard_def, Nat.card_congr (Equiv.Set.univ (ι₂ → ZMod 2)),
    Nat.card_eq_fintype_card (α := ι₂ → ZMod 2), Fintype.card_fun, ZMod.card]

end ProductCode

/-! ### 3. Coordinate covering norm, normality, and amalgamated direct sum -/

section Normality
variable {ι α : Type*}

/-- The coordinate slice `C_i^(a) = {c ∈ C | c i = a}`. -/
def coordSlice (C : Set (ι → α)) (i : ι) (a : α) : Set (ι → α) := {c ∈ C | c i = a}

/-- Definitional expansion of `InformationTheory.coordSlice`. -/
theorem coordSlice_def (C : Set (ι → α)) (i : ι) (a : α) :
    coordSlice C i a = {c ∈ C | c i = a} := by rfl

@[simp, grind =] theorem mem_coordSlice {C : Set (ι → α)} {i : ι} {a : α} {c : ι → α} :
    c ∈ coordSlice C i a ↔ c ∈ C ∧ c i = a := by rfl

section DistInfENat
variable [Fintype ι] [DecidableEq α]

/-- Extended natural-number Hamming distance `d_H^∞(y, S) = ⨅ c ∈ S, d_H(y, c)` in `ℕ∞`. -/
noncomputable def hammingDistInfENat (y : ι → α) (S : Set (ι → α)) : ℕ∞ :=
  ⨅ c ∈ S, (hammingDist y c : ℕ∞)

/-- Definitional expansion of `InformationTheory.hammingDistInfENat`. -/
theorem hammingDistInfENat_def (y : ι → α) (S : Set (ι → α)) :
    hammingDistInfENat y S = ⨅ c ∈ S, (hammingDist y c : ℕ∞) := by rfl

@[simp] theorem hammingDistInfENat_empty (y : ι → α) :
    hammingDistInfENat y (∅ : Set (ι → α)) = ⊤ := by simp [hammingDistInfENat_def]

theorem hammingDistInfENat_le {y c : ι → α} {S : Set (ι → α)} (hc : c ∈ S) :
    hammingDistInfENat y S ≤ hammingDist y c := iInf₂_le c hc

theorem hammingDistInfENat_of_nonempty (y : ι → α) {S : Set (ι → α)} (hS : S.Nonempty) :
    hammingDistInfENat y S = (hammingDistInf y S : ℕ∞) := by
  refine le_antisymm ?_ (le_iInf₂ fun c hc ↦ Nat.cast_le.mpr (hammingDistInf_le hc))
  obtain ⟨c, hc, heq⟩ := exists_mem_hammingDist_eq_hammingDistInf y hS
  exact heq ▸ hammingDistInfENat_le hc

@[simp] theorem hammingDistInfENat_eq_top_iff {y : ι → α} {S : Set (ι → α)} :
    hammingDistInfENat y S = ⊤ ↔ S = ∅ := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp
  · rw [hammingDistInfENat_of_nonempty y hS]; simp [hS.ne_empty]

variable [Fintype α]

/-- Coordinate covering norm `N^(i)(C) = ⨆ y, ∑ a, d_H^∞(y, C_i^(a))` in `ℕ∞`. -/
noncomputable def coordCoveringNorm (C : Set (ι → α)) (i : ι) : ℕ∞ :=
  ⨆ y : ι → α, ∑ a : α, hammingDistInfENat y (coordSlice C i a)

/-- Definitional expansion of `InformationTheory.coordCoveringNorm`. -/
theorem coordCoveringNorm_def (C : Set (ι → α)) (i : ι) :
    coordCoveringNorm C i = ⨆ y : ι → α, ∑ a : α, hammingDistInfENat y (coordSlice C i a) := by rfl

theorem coordCoveringNorm_eq_top_of_slice_empty [Nonempty (ι → α)] {C : Set (ι → α)} {i : ι}
    {a : α} (ha : coordSlice C i a = ∅) : coordCoveringNorm C i = ⊤ := by
  classical
  let y₀ : ι → α := Classical.arbitrary (ι → α)
  have ht : (∑ b : α, hammingDistInfENat y₀ (coordSlice C i b)) = ⊤ := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a), ha, hammingDistInfENat_empty,
      top_add]
  exact top_unique (ht.symm.le.trans (le_iSup (fun y ↦
    ∑ b : α, hammingDistInfENat y (coordSlice C i b)) y₀))

/-- Coordinate `i` is acceptable for `C` if all slices are nonempty and
`coordCoveringNorm C i ≤ (coveringRadius C + 1) * |α| - 1`. -/
def IsAcceptableCoord (C : Set (ι → α)) (i : ι) : Prop :=
  (∀ a : α, (coordSlice C i a).Nonempty) ∧
    coordCoveringNorm C i ≤ (((coveringRadius C + 1) * Fintype.card α - 1 : ℕ) : ℕ∞)

/-- Definitional expansion of `InformationTheory.IsAcceptableCoord`. -/
theorem isAcceptableCoord_def (C : Set (ι → α)) (i : ι) :
    IsAcceptableCoord C i = ((∀ a : α, (coordSlice C i a).Nonempty) ∧
      coordCoveringNorm C i ≤ (((coveringRadius C + 1) * Fintype.card α - 1 : ℕ) : ℕ∞)) := by rfl

@[simp, grind =] theorem isAcceptableCoord_iff {C : Set (ι → α)} {i : ι} :
    IsAcceptableCoord C i ↔ (∀ a : α, (coordSlice C i a).Nonempty) ∧
      coordCoveringNorm C i ≤ (((coveringRadius C + 1) * Fintype.card α - 1 : ℕ) : ℕ∞) := by rfl

theorem isAcceptableCoord_iff_sum_le {C : Set (ι → α)} {i : ι} :
    IsAcceptableCoord C i ↔ (∀ a : α, (coordSlice C i a).Nonempty) ∧
      ∀ y : ι → α, ∑ a : α, hammingDistInf y (coordSlice C i a) ≤
        (coveringRadius C + 1) * Fintype.card α - 1 := by
  rw [isAcceptableCoord_iff]; refine and_congr_right fun hs ↦ ?_
  rw [coordCoveringNorm_def, iSup_le_iff]; refine forall_congr' fun y ↦ ?_
  rw [Finset.sum_congr rfl fun a _ ↦ hammingDistInfENat_of_nonempty y (hs a), ← Nat.cast_sum,
    Nat.cast_le]

/-- A code `C` is normal if it has at least one acceptable coordinate. -/
def IsNormalCode (C : Set (ι → α)) : Prop := ∃ i : ι, IsAcceptableCoord C i

/-- Definitional expansion of `InformationTheory.IsNormalCode`. -/
theorem isNormalCode_def (C : Set (ι → α)) :
    IsNormalCode C = ∃ i : ι, IsAcceptableCoord C i := by rfl

@[simp, grind =] theorem isNormalCode_iff {C : Set (ι → α)} :
    IsNormalCode C ↔ ∃ i : ι, IsAcceptableCoord C i := by rfl

end DistInfENat
end Normality

section AmalgamatedDirectSum
variable {ι₁ ι₂ α : Type*}

/-- Amalgamated coordinate set joining `ι₁` and `ι₂` along a shared coordinate `*`. -/
abbrev AmalgamatedCoord (ι₁ ι₂ : Type*) (i₁ : ι₁) (i₂ : ι₂) : Type _ :=
  {x : ι₁ // x ≠ i₁} ⊕ Unit ⊕ {y : ι₂ // y ≠ i₂}

theorem card_amalgamatedCoord [Fintype ι₁] [Fintype ι₂] (i₁ : ι₁) (i₂ : ι₂)
    [DecidablePred (· ≠ i₁)] [DecidablePred (· ≠ i₂)] :
    Fintype.card (AmalgamatedCoord ι₁ ι₂ i₁ i₂) = Fintype.card ι₁ + Fintype.card ι₂ - 1 := by
  have hp1 : 0 < Fintype.card ι₁ := Fintype.card_pos_iff.mpr ⟨i₁⟩
  have hp2 : 0 < Fintype.card ι₂ := Fintype.card_pos_iff.mpr ⟨i₂⟩
  simp only [Fintype.card_sum, Fintype.card_subtype_compl, Fintype.card_unique]; omega

/-- Left projection from `AmalgamatedCoord ι₁ ι₂ i₁ i₂ → α` to `ι₁ → α`. -/
noncomputable def amalgProjLeft (i₁ : ι₁) (i₂ : ι₂)
    (z : AmalgamatedCoord ι₁ ι₂ i₁ i₂ → α) : ι₁ → α := by
  classical exact fun x ↦ if hx : x = i₁ then z (.inr (.inl ())) else z (.inl ⟨x, hx⟩)

/-- Right projection from `AmalgamatedCoord ι₁ ι₂ i₁ i₂ → α` to `ι₂ → α`. -/
noncomputable def amalgProjRight (i₁ : ι₁) (i₂ : ι₂)
    (z : AmalgamatedCoord ι₁ ι₂ i₁ i₂ → α) : ι₂ → α := by
  classical exact fun y ↦ if hy : y = i₂ then z (.inr (.inl ())) else z (.inr (.inr ⟨y, hy⟩))

/-- Definitional expansion of `InformationTheory.amalgProjLeft`. -/
theorem amalgProjLeft_def [DecidableEq ι₁] (i₁ : ι₁) (i₂ : ι₂)
    (z : AmalgamatedCoord ι₁ ι₂ i₁ i₂ → α) :
    amalgProjLeft i₁ i₂ z = fun x ↦
      if hx : x = i₁ then z (.inr (.inl ())) else z (.inl ⟨x, hx⟩) := by
  ext x; unfold amalgProjLeft; split_ifs <;> rfl

/-- Definitional expansion of `InformationTheory.amalgProjRight`. -/
theorem amalgProjRight_def [DecidableEq ι₂] (i₁ : ι₁) (i₂ : ι₂)
    (z : AmalgamatedCoord ι₁ ι₂ i₁ i₂ → α) :
    amalgProjRight i₁ i₂ z = fun y ↦
      if hy : y = i₂ then z (.inr (.inl ())) else z (.inr (.inr ⟨y, hy⟩)) := by
  ext y; unfold amalgProjRight; split_ifs <;> rfl

@[simp, grind =] theorem amalgProjLeft_self (i₁ : ι₁) (i₂ : ι₂)
    (z : AmalgamatedCoord ι₁ ι₂ i₁ i₂ → α) : amalgProjLeft i₁ i₂ z i₁ = z (.inr (.inl ())) := by
  classical rw [amalgProjLeft_def]; simp

@[simp, grind =] theorem amalgProjLeft_ne {i₁ : ι₁} (i₂ : ι₂)
    (z : AmalgamatedCoord ι₁ ι₂ i₁ i₂ → α) {x : ι₁} (hx : x ≠ i₁) :
    amalgProjLeft i₁ i₂ z x = z (.inl ⟨x, hx⟩) := by
  classical rw [amalgProjLeft_def]; simp [hx]

@[simp, grind =] theorem amalgProjRight_self (i₁ : ι₁) (i₂ : ι₂)
    (z : AmalgamatedCoord ι₁ ι₂ i₁ i₂ → α) : amalgProjRight i₁ i₂ z i₂ = z (.inr (.inl ())) := by
  classical rw [amalgProjRight_def]; simp

@[simp, grind =] theorem amalgProjRight_ne (i₁ : ι₁) {i₂ : ι₂}
    (z : AmalgamatedCoord ι₁ ι₂ i₁ i₂ → α) {y : ι₂} (hy : y ≠ i₂) :
    amalgProjRight i₁ i₂ z y = z (.inr (.inr ⟨y, hy⟩)) := by
  classical rw [amalgProjRight_def]; simp [hy]

@[simp] theorem amalgProjLeft_add [Add α] (i₁ : ι₁) (i₂ : ι₂)
    (z₁ z₂ : AmalgamatedCoord ι₁ ι₂ i₁ i₂ → α) :
    amalgProjLeft i₁ i₂ (z₁ + z₂) = amalgProjLeft i₁ i₂ z₁ + amalgProjLeft i₁ i₂ z₂ := by
  classical ext x; by_cases hx : x = i₁ <;> simp [hx]

@[simp] theorem amalgProjRight_add [Add α] (i₁ : ι₁) (i₂ : ι₂)
    (z₁ z₂ : AmalgamatedCoord ι₁ ι₂ i₁ i₂ → α) :
    amalgProjRight i₁ i₂ (z₁ + z₂) = amalgProjRight i₁ i₂ z₁ + amalgProjRight i₁ i₂ z₂ := by
  classical ext y; by_cases hy : y = i₂ <;> simp [hy]

@[simp] theorem amalgProjLeft_smul {R : Type*} [SMul R α] (i₁ : ι₁) (i₂ : ι₂) (r : R)
    (z : AmalgamatedCoord ι₁ ι₂ i₁ i₂ → α) :
    amalgProjLeft i₁ i₂ (r • z) = r • amalgProjLeft i₁ i₂ z := by
  classical ext x; by_cases hx : x = i₁ <;> simp [hx]

@[simp] theorem amalgProjRight_smul {R : Type*} [SMul R α] (i₁ : ι₁) (i₂ : ι₂) (r : R)
    (z : AmalgamatedCoord ι₁ ι₂ i₁ i₂ → α) :
    amalgProjRight i₁ i₂ (r • z) = r • amalgProjRight i₁ i₂ z := by
  classical ext y; by_cases hy : y = i₂ <;> simp [hy]

@[simp] theorem amalgProjLeft_zero [Zero α] (i₁ : ι₁) (i₂ : ι₂) :
    amalgProjLeft i₁ i₂ (0 : AmalgamatedCoord ι₁ ι₂ i₁ i₂ → α) = 0 := by
  classical ext x; by_cases hx : x = i₁ <;> simp [hx]

@[simp] theorem amalgProjRight_zero [Zero α] (i₁ : ι₁) (i₂ : ι₂) :
    amalgProjRight i₁ i₂ (0 : AmalgamatedCoord ι₁ ι₂ i₁ i₂ → α) = 0 := by
  classical ext y; by_cases hy : y = i₂ <;> simp [hy]

@[simp] theorem amalgProjLeft_one [One α] (i₁ : ι₁) (i₂ : ι₂) :
    amalgProjLeft i₁ i₂ (1 : AmalgamatedCoord ι₁ ι₂ i₁ i₂ → α) = 1 := by
  classical ext x; by_cases hx : x = i₁ <;> simp [hx]

@[simp] theorem amalgProjRight_one [One α] (i₁ : ι₁) (i₂ : ι₂) :
    amalgProjRight i₁ i₂ (1 : AmalgamatedCoord ι₁ ι₂ i₁ i₂ → α) = 1 := by
  classical ext y; by_cases hy : y = i₂ <;> simp [hy]

/-- Gluing two words `u : ι₁ → α` and `v : ι₂ → α` along `(i₁, i₂)`, setting `*` to `u i₁`. -/
def amalgGlue (i₁ : ι₁) (i₂ : ι₂) (u : ι₁ → α) (v : ι₂ → α) :
    AmalgamatedCoord ι₁ ι₂ i₁ i₂ → α
  | .inl x => u x.val | .inr (.inl ()) => u i₁ | .inr (.inr y) => v y.val

@[simp, grind =] theorem amalgGlue_inl (i₁ : ι₁) (i₂ : ι₂) (u : ι₁ → α) (v : ι₂ → α)
    (x : {x : ι₁ // x ≠ i₁}) : amalgGlue i₁ i₂ u v (.inl x) = u x.val := by rfl
@[simp, grind =] theorem amalgGlue_star (i₁ : ι₁) (i₂ : ι₂) (u : ι₁ → α) (v : ι₂ → α) :
    amalgGlue i₁ i₂ u v (.inr (.inl ())) = u i₁ := by rfl
@[simp, grind =] theorem amalgGlue_inr (i₁ : ι₁) (i₂ : ι₂) (u : ι₁ → α) (v : ι₂ → α)
    (y : {y : ι₂ // y ≠ i₂}) : amalgGlue i₁ i₂ u v (.inr (.inr y)) = v y.val := by rfl

@[simp] theorem amalgProjLeft_amalgGlue (i₁ : ι₁) (i₂ : ι₂) (u : ι₁ → α) (v : ι₂ → α) :
    amalgProjLeft i₁ i₂ (amalgGlue i₁ i₂ u v) = u := by
  classical ext x; by_cases hx : x = i₁ <;> simp [hx]

@[simp] theorem amalgProjRight_amalgGlue (i₁ : ι₁) (i₂ : ι₂) {u : ι₁ → α} {v : ι₂ → α}
    (h : u i₁ = v i₂) : amalgProjRight i₁ i₂ (amalgGlue i₁ i₂ u v) = v := by
  classical ext y; by_cases hy : y = i₂ <;> simp [hy, h]

@[simp] theorem amalgGlue_amalgProjLeft_amalgProjRight (i₁ : ι₁) (i₂ : ι₂)
    (z : AmalgamatedCoord ι₁ ι₂ i₁ i₂ → α) :
    amalgGlue i₁ i₂ (amalgProjLeft i₁ i₂ z) (amalgProjRight i₁ i₂ z) = z := by
  ext c; rcases c with ⟨x, hx⟩ | ⟨⟨⟩ | ⟨y, hy⟩⟩ <;> simp [amalgGlue, *]

/-- Amalgamated direct sum of codes `A ⊆ ι₁ → α` and `B ⊆ ι₂ → α` along `(i₁, i₂)`. -/
def amalgamatedDirectSum (A : Set (ι₁ → α)) (B : Set (ι₂ → α)) (i₁ : ι₁) (i₂ : ι₂) :
    Set (AmalgamatedCoord ι₁ ι₂ i₁ i₂ → α) :=
  {z | amalgProjLeft i₁ i₂ z ∈ A ∧ amalgProjRight i₁ i₂ z ∈ B}

/-- Definitional expansion of `InformationTheory.amalgamatedDirectSum`. -/
theorem amalgamatedDirectSum_def (A : Set (ι₁ → α)) (B : Set (ι₂ → α)) (i₁ : ι₁) (i₂ : ι₂) :
    amalgamatedDirectSum A B i₁ i₂ =
      {z | amalgProjLeft i₁ i₂ z ∈ A ∧ amalgProjRight i₁ i₂ z ∈ B} := by rfl

@[simp, grind =] theorem mem_amalgamatedDirectSum {A : Set (ι₁ → α)} {B : Set (ι₂ → α)}
    {i₁ : ι₁} {i₂ : ι₂} {z : AmalgamatedCoord ι₁ ι₂ i₁ i₂ → α} :
    z ∈ amalgamatedDirectSum A B i₁ i₂ ↔
      amalgProjLeft i₁ i₂ z ∈ A ∧ amalgProjRight i₁ i₂ z ∈ B := by rfl

/-- Left projection as an `F`-linear map. -/
noncomputable def amalgProjLeftLinearMap (F : Type*) [Semiring F] (i₁ : ι₁) (i₂ : ι₂) :
    (AmalgamatedCoord ι₁ ι₂ i₁ i₂ → F) →ₗ[F] (ι₁ → F) :=
  ⟨⟨amalgProjLeft i₁ i₂, amalgProjLeft_add i₁ i₂⟩, amalgProjLeft_smul i₁ i₂⟩

/-- Right projection as an `F`-linear map. -/
noncomputable def amalgProjRightLinearMap (F : Type*) [Semiring F] (i₁ : ι₁) (i₂ : ι₂) :
    (AmalgamatedCoord ι₁ ι₂ i₁ i₂ → F) →ₗ[F] (ι₂ → F) :=
  ⟨⟨amalgProjRight i₁ i₂, amalgProjRight_add i₁ i₂⟩, amalgProjRight_smul i₁ i₂⟩

@[simp] theorem amalgProjLeftLinearMap_apply (F : Type*) [Semiring F] (i₁ : ι₁) (i₂ : ι₂)
    (z : AmalgamatedCoord ι₁ ι₂ i₁ i₂ → F) :
    amalgProjLeftLinearMap F i₁ i₂ z = amalgProjLeft i₁ i₂ z := by rfl
@[simp] theorem amalgProjRightLinearMap_apply (F : Type*) [Semiring F] (i₁ : ι₁) (i₂ : ι₂)
    (z : AmalgamatedCoord ι₁ ι₂ i₁ i₂ → F) :
    amalgProjRightLinearMap F i₁ i₂ z = amalgProjRight i₁ i₂ z := by rfl

/-- Linear amalgamated direct sum of linear codes `A : LinearCode F ι₁` and
`B : LinearCode F ι₂` along `(i₁, i₂)`. -/
noncomputable def amalgamatedDirectSumSubmodule {F : Type*} [Semiring F]
    (A : LinearCode F ι₁) (B : LinearCode F ι₂) (i₁ : ι₁) (i₂ : ι₂) :
    LinearCode F (AmalgamatedCoord ι₁ ι₂ i₁ i₂) :=
  A.comap (amalgProjLeftLinearMap F i₁ i₂) ⊓ B.comap (amalgProjRightLinearMap F i₁ i₂)

/-- Definitional expansion of `InformationTheory.amalgamatedDirectSumSubmodule`. -/
theorem amalgamatedDirectSumSubmodule_def {F : Type*} [Semiring F]
    (A : LinearCode F ι₁) (B : LinearCode F ι₂) (i₁ : ι₁) (i₂ : ι₂) :
    amalgamatedDirectSumSubmodule A B i₁ i₂ =
      A.comap (amalgProjLeftLinearMap F i₁ i₂) ⊓
        B.comap (amalgProjRightLinearMap F i₁ i₂) := by rfl

@[simp, grind =] theorem mem_amalgamatedDirectSumSubmodule {F : Type*} [Semiring F]
    {A : LinearCode F ι₁} {B : LinearCode F ι₂} {i₁ : ι₁} {i₂ : ι₂}
    {z : AmalgamatedCoord ι₁ ι₂ i₁ i₂ → F} :
    z ∈ amalgamatedDirectSumSubmodule A B i₁ i₂ ↔
      amalgProjLeft i₁ i₂ z ∈ A ∧ amalgProjRight i₁ i₂ z ∈ B := by rfl

@[simp] theorem coe_amalgamatedDirectSumSubmodule {F : Type*} [Semiring F]
    (A : LinearCode F ι₁) (B : LinearCode F ι₂) (i₁ : ι₁) (i₂ : ι₂) :
    (amalgamatedDirectSumSubmodule A B i₁ i₂ : Set (AmalgamatedCoord ι₁ ι₂ i₁ i₂ → F)) =
      amalgamatedDirectSum (A : Set (ι₁ → F)) (B : Set (ι₂ → F)) i₁ i₂ := by rfl

private lemma hammingDist_eq_add_subtype_ne {ι : Type*} [Fintype ι] [DecidableEq α]
    [DecidableEq ι] (i₀ : ι) (x y : ι → α) :
    hammingDist x y = (if x i₀ ≠ y i₀ then 1 else 0) +
      ∑ j : {j : ι // j ≠ i₀}, if x j.val ≠ y j.val then 1 else 0 := by
  simp only [hammingDist, Finset.card_filter]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
  congr 1; exact Finset.sum_bij (fun j hj ↦ ⟨j, (Finset.mem_erase.mp hj).1⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
    (fun j _ ↦ ⟨j.val, Finset.mem_erase.mpr ⟨j.property, Finset.mem_univ _⟩, Subtype.ext rfl⟩)
    fun _ _ ↦ rfl

private lemma hammingDist_amalgGlue [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂]
    [DecidableEq α] {i₁ : ι₁} {i₂ : ι₂} (z : AmalgamatedCoord ι₁ ι₂ i₁ i₂ → α)
    {u : ι₁ → α} {v : ι₂ → α} {a : α} (hu : u i₁ = a) (hv : v i₂ = a) :
    hammingDist z (amalgGlue i₁ i₂ u v) + (if z (.inr (.inl ())) ≠ a then 1 else 0) =
      hammingDist (amalgProjLeft i₁ i₂ z) u + hammingDist (amalgProjRight i₁ i₂ z) v := by
  have hL := hammingDist_eq_add_subtype_ne i₁ (amalgProjLeft i₁ i₂ z) u
  have hR := hammingDist_eq_add_subtype_ne i₂ (amalgProjRight i₁ i₂ z) v
  simp only [amalgProjLeft_self, amalgProjRight_self, hu, hv] at hL hR
  have hLs : (∑ x : {x : ι₁ // x ≠ i₁}, if amalgProjLeft i₁ i₂ z x.val ≠ u x.val then 1 else 0) =
      ∑ x : {x : ι₁ // x ≠ i₁}, if z (.inl x) ≠ u x.val then 1 else 0 :=
    Finset.sum_congr rfl fun x _ ↦ by rw [amalgProjLeft_ne i₂ z x.property]
  have hRs : (∑ y : {y : ι₂ // y ≠ i₂}, if amalgProjRight i₁ i₂ z y.val ≠ v y.val then 1 else 0) =
      ∑ y : {y : ι₂ // y ≠ i₂}, if z (.inr (.inr y)) ≠ v y.val then 1 else 0 :=
    Finset.sum_congr rfl fun y _ ↦ by rw [amalgProjRight_ne i₁ z y.property]
  have hZ : hammingDist z (amalgGlue i₁ i₂ u v) =
      (∑ x : {x : ι₁ // x ≠ i₁}, if z (.inl x) ≠ u x.val then 1 else 0) +
        ((if z (.inr (.inl ())) ≠ a then 1 else 0) +
          ∑ y : {y : ι₂ // y ≠ i₂}, if z (.inr (.inr y)) ≠ v y.val then 1 else 0) := by
    simp only [hammingDist, Finset.card_filter, Fintype.sum_sum_type, Fintype.sum_unique]
    rw [show (default : Unit) = () from rfl, amalgGlue_star, hu]; rfl
  omega

/-- **Amalgamated direct sum covering radius bound**: if `i₁` is acceptable for `A` and `i₂` is
acceptable for `B`, then `coveringRadius (amalgamatedDirectSum A B i₁ i₂) ≤ coveringRadius A +
coveringRadius B`. -/
theorem coveringRadius_amalgamatedDirectSum_le [Fintype ι₁] [Fintype ι₂] [Fintype α]
    [DecidableEq ι₁] [DecidableEq ι₂] [DecidableEq α] {A : Set (ι₁ → α)} {B : Set (ι₂ → α)}
    {i₁ : ι₁} {i₂ : ι₂} (hA : IsAcceptableCoord A i₁) (hB : IsAcceptableCoord B i₂) :
    coveringRadius (amalgamatedDirectSum A B i₁ i₂) ≤ coveringRadius A + coveringRadius B := by
  rcases isEmpty_or_nonempty α with hα | _
  · rw [show amalgamatedDirectSum A B i₁ i₂ = ∅ from Set.eq_empty_of_isEmpty _,
      coveringRadius_empty]; exact Nat.zero_le _
  have hne : (amalgamatedDirectSum A B i₁ i₂).Nonempty := by
    obtain ⟨u₀, hu₀⟩ := hA.1 (Classical.arbitrary α)
    obtain ⟨v₀, hv₀⟩ := hB.1 (Classical.arbitrary α)
    exact ⟨amalgGlue i₁ i₂ u₀ v₀, by simp [hu₀.1],
      by simp [amalgProjRight_amalgGlue i₁ i₂ (hu₀.2.trans hv₀.2.symm), hv₀.1]⟩
  rw [coveringRadius_le_iff hne]; intro z
  let z₁ := amalgProjLeft i₁ i₂ z; let z₂ := amalgProjRight i₁ i₂ z
  choose u hu_mem hu_dist using fun a : α ↦ exists_mem_hammingDist_eq_hammingDistInf z₁ (hA.1 a)
  choose v hv_mem hv_dist using fun a : α ↦ exists_mem_hammingDist_eq_hammingDistInf z₂ (hB.1 a)
  let w : α → AmalgamatedCoord ι₁ ι₂ i₁ i₂ → α := fun a ↦ amalgGlue i₁ i₂ (u a) (v a)
  have hw_mem : ∀ a : α, w a ∈ amalgamatedDirectSum A B i₁ i₂ := fun a ↦
    ⟨by simp [w, (hu_mem a).1],
      by simp [w, amalgProjRight_amalgGlue i₁ i₂ ((hu_mem a).2.trans (hv_mem a).2.symm),
        (hv_mem a).1]⟩
  have hsum_eq : (∑ a : α, hammingDist z (w a)) +
      (∑ a : α, if z (.inr (.inl ())) ≠ a then 1 else 0) =
      (∑ a : α, hammingDistInf z₁ (coordSlice A i₁ a)) +
        (∑ a : α, hammingDistInf z₂ (coordSlice B i₂ a)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun a _ ↦
      by rw [hammingDist_amalgGlue z (hu_mem a).2 (hv_mem a).2, hu_dist a, hv_dist a]
  have hind : (∑ a : α, if z (.inr (.inl ())) ≠ a then 1 else 0) = Fintype.card α - 1 := by
    rw [← Finset.card_filter]; simp_rw [ne_comm (a := z (.inr (.inl ())))]
    rw [Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  have hA_le := (isAcceptableCoord_iff_sum_le.mp hA).2 z₁
  have hB_le := (isAcceptableCoord_iff_sum_le.mp hB).2 z₂
  have hq : 1 ≤ Fintype.card α := Fintype.card_pos
  simp only [Nat.add_mul, one_mul] at hA_le hB_le
  have hsum_lt : ∑ a : α, hammingDist z (w a) <
      (coveringRadius A + coveringRadius B + 1) * Fintype.card α := by
    rw [hind] at hsum_eq; simp only [Nat.add_mul, one_mul]; omega
  by_contra hnot; push Not at hnot
  have hge : ∑ _a : α, (coveringRadius A + coveringRadius B + 1) ≤
      ∑ a : α, hammingDist z (w a) := Finset.sum_le_sum fun a _ ↦ by
    have hnb := mt mem_hammingBall.mpr (hnot (w a) (hw_mem a)); rw [hammingDist_comm] at hnb; omega
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm] at hge; omega

end AmalgamatedDirectSum

section AmalgMatrix
variable {F ι₁ ι₂ : Type*}

/-- Overlapping block generator matrix `G` of size `(k₁ + 1 + k₂) × AmalgamatedCoord ι₁ ι₂ i₁ i₂`.
-/
def amalgGeneratorMatrix [Zero F] [One F] {k₁ k₂ : ℕ}
    (G₁ : Matrix (Fin (k₁ + 1)) ι₁ F) (G₂ : Matrix (Fin (k₂ + 1)) ι₂ F) (i₁ : ι₁) (i₂ : ι₂) :
    Matrix (Fin (k₁ + 1 + k₂)) (AmalgamatedCoord ι₁ ι₂ i₁ i₂) F :=
  Matrix.of fun r c ↦
    if hr : r.val < k₁ then match c with | .inl x => G₁ ⟨r.val, by omega⟩ x.val | _ => 0
    else if _hr' : r.val = k₁ then match c with
      | .inl x => G₁ (Fin.last k₁) x.val | .inr (.inl ()) => 1 | .inr (.inr y) => G₂ 0 y.val
    else match c with | .inr (.inr y) => G₂ ⟨r.val - k₁, by omega⟩ y.val | _ => 0

/-- Definitional expansion of `InformationTheory.amalgGeneratorMatrix`. -/
theorem amalgGeneratorMatrix_def [Zero F] [One F] {k₁ k₂ : ℕ}
    (G₁ : Matrix (Fin (k₁ + 1)) ι₁ F) (G₂ : Matrix (Fin (k₂ + 1)) ι₂ F) (i₁ : ι₁) (i₂ : ι₂) :
    amalgGeneratorMatrix G₁ G₂ i₁ i₂ = Matrix.of fun r c ↦
      if hr : r.val < k₁ then match c with | .inl x => G₁ ⟨r.val, by omega⟩ x.val | _ => 0
      else if _hr' : r.val = k₁ then match c with
        | .inl x => G₁ (Fin.last k₁) x.val | .inr (.inl ()) => 1 | .inr (.inr y) => G₂ 0 y.val
      else match c with | .inr (.inr y) => G₂ ⟨r.val - k₁, by omega⟩ y.val | _ => 0 := by rfl

private lemma vecMul_apply {m n : Type*} [Fintype m] [Semiring F]
    (c : m → F) (M : Matrix m n F) (j : n) : (c ᵥ* M) j = ∑ r : m, c r * M r j := by
  rw [Matrix.vecMul_eq_sum]; simp

private lemma sum_fin_split {M : Type*} [AddCommMonoid M] {k₁ k₂ : ℕ}
    (f : Fin (k₁ + 1 + k₂) → M) : (∑ r : Fin (k₁ + 1 + k₂), f r) =
      (∑ r : Fin k₁, f ⟨r.val, by omega⟩) + f ⟨k₁, by omega⟩ +
        ∑ s : Fin k₂, f ⟨k₁ + 1 + s.val, by omega⟩ := by
  rw [Fin.sum_univ_add, Fin.sum_univ_castSucc]; rfl

private lemma amalgGeneratorMatrix_lt [Zero F] [One F] {k₁ k₂ : ℕ}
    (G₁ : Matrix (Fin (k₁ + 1)) ι₁ F) (G₂ : Matrix (Fin (k₂ + 1)) ι₂ F) (i₁ : ι₁) (i₂ : ι₂)
    (r : Fin k₁) (c : AmalgamatedCoord ι₁ ι₂ i₁ i₂) :
    amalgGeneratorMatrix G₁ G₂ i₁ i₂ ⟨r.val, by omega⟩ c =
      match c with | .inl x => G₁ r.castSucc x.val | _ => 0 := by
  simp only [amalgGeneratorMatrix_def, Matrix.of_apply]
  split_ifs with h1 <;> [rfl; exact absurd r.isLt h1; exact absurd r.isLt h1]

private lemma amalgGeneratorMatrix_eq [Zero F] [One F] {k₁ k₂ : ℕ}
    (G₁ : Matrix (Fin (k₁ + 1)) ι₁ F) (G₂ : Matrix (Fin (k₂ + 1)) ι₂ F) (i₁ : ι₁) (i₂ : ι₂)
    (c : AmalgamatedCoord ι₁ ι₂ i₁ i₂) :
    amalgGeneratorMatrix G₁ G₂ i₁ i₂ ⟨k₁, by omega⟩ c =
      match c with
      | .inl x => G₁ (Fin.last k₁) x.val | .inr (.inl ()) => 1 | .inr (.inr y) => G₂ 0 y.val := by
  simp [amalgGeneratorMatrix_def]

private lemma amalgGeneratorMatrix_gt [Zero F] [One F] {k₁ k₂ : ℕ}
    (G₁ : Matrix (Fin (k₁ + 1)) ι₁ F) (G₂ : Matrix (Fin (k₂ + 1)) ι₂ F) (i₁ : ι₁) (i₂ : ι₂)
    (s : Fin k₂) (c : AmalgamatedCoord ι₁ ι₂ i₁ i₂) :
    amalgGeneratorMatrix G₁ G₂ i₁ i₂ ⟨k₁ + 1 + s.val, by omega⟩ c =
      match c with | .inr (.inr y) => G₂ s.succ y.val | _ => 0 := by
  simp only [amalgGeneratorMatrix_def, Matrix.of_apply]
  split_ifs with h1 h2 <;> [omega; omega;
    rcases c with _ | ⟨_ | y⟩ <;> [rfl; rfl;
      exact congrFun (congrArg G₂ (Fin.ext (by dsimp; omega))) y.val]]

private lemma amalgGeneratorMatrix_projLeft [Field F] {k₁ k₂ : ℕ}
    {G₁ : Matrix (Fin (k₁ + 1)) ι₁ F} (G₂ : Matrix (Fin (k₂ + 1)) ι₂ F) {i₁ : ι₁} (i₂ : ι₂)
    (hA_zero : ∀ r : Fin k₁, G₁ r.castSucc i₁ = 0) (hA_one : G₁ (Fin.last k₁) i₁ = 1)
    (c : Fin (k₁ + 1 + k₂) → F) :
    amalgProjLeft i₁ i₂ (c ᵥ* amalgGeneratorMatrix G₁ G₂ i₁ i₂) =
      (fun j : Fin (k₁ + 1) ↦ c ⟨j.val, by omega⟩) ᵥ* G₁ := by
  ext x; by_cases hx : x = i₁
  · subst x; simp [vecMul_apply, sum_fin_split, Fin.sum_univ_castSucc, amalgGeneratorMatrix_lt,
      amalgGeneratorMatrix_eq, amalgGeneratorMatrix_gt, hA_zero, hA_one]
  · simp [hx, vecMul_apply, sum_fin_split, Fin.sum_univ_castSucc, amalgGeneratorMatrix_lt,
      amalgGeneratorMatrix_eq, amalgGeneratorMatrix_gt]

private lemma amalgGeneratorMatrix_projRight [Field F] {k₁ k₂ : ℕ}
    (G₁ : Matrix (Fin (k₁ + 1)) ι₁ F) {G₂ : Matrix (Fin (k₂ + 1)) ι₂ F} (i₁ : ι₁) {i₂ : ι₂}
    (hB_one : G₂ 0 i₂ = 1) (hB_zero : ∀ s : Fin k₂, G₂ s.succ i₂ = 0)
    (c : Fin (k₁ + 1 + k₂) → F) :
    amalgProjRight i₁ i₂ (c ᵥ* amalgGeneratorMatrix G₁ G₂ i₁ i₂) =
      (fun j : Fin (k₂ + 1) ↦ c ⟨k₁ + j.val, by omega⟩) ᵥ* G₂ := by
  ext y; by_cases hy : y = i₂
  · subst y; simp [vecMul_apply, sum_fin_split, Fin.sum_univ_succ, amalgGeneratorMatrix_lt,
      amalgGeneratorMatrix_eq, amalgGeneratorMatrix_gt, hB_one, hB_zero]
  · rw [amalgProjRight_ne i₁ _ hy, vecMul_apply, vecMul_apply, sum_fin_split, Fin.sum_univ_succ]
    simp only [amalgGeneratorMatrix_lt, amalgGeneratorMatrix_eq, amalgGeneratorMatrix_gt,
      mul_zero, Finset.sum_const_zero, zero_add, Fin.val_zero, add_zero]
    exact congrArg (_ + ·) (Finset.sum_congr rfl fun s _ ↦
      congrArg (· * G₂ s.succ y) (congrArg c (Fin.ext (by dsimp; omega))))

/-- **Overlapping block generator matrix theorem**: `amalgGeneratorMatrix G₁ G₂ i₁ i₂` is a
generator matrix for `amalgamatedDirectSumSubmodule G₁.generatedBy G₂.generatedBy i₁ i₂`. -/
theorem isGeneratorMatrix_amalgGeneratorMatrix [Field F] {k₁ k₂ : ℕ}
    {G₁ : Matrix (Fin (k₁ + 1)) ι₁ F} {G₂ : Matrix (Fin (k₂ + 1)) ι₂ F} {i₁ : ι₁} {i₂ : ι₂}
    (hA_zero : ∀ r : Fin k₁, G₁ r.castSucc i₁ = 0) (hA_one : G₁ (Fin.last k₁) i₁ = 1)
    (hB_one : G₂ 0 i₂ = 1) (hB_zero : ∀ s : Fin k₂, G₂ s.succ i₂ = 0) :
    (amalgamatedDirectSumSubmodule G₁.generatedBy G₂.generatedBy i₁ i₂).IsGeneratorMatrix
      (amalgGeneratorMatrix G₁ G₂ i₁ i₂) := by
  rw [LinearCode.isGeneratorMatrix_iff_forall]; refine ⟨fun z hz ↦ ?_, fun c ↦ ?_⟩
  · rw [mem_amalgamatedDirectSumSubmodule, Matrix.mem_generatedBy_iff,
      Matrix.mem_generatedBy_iff] at hz
    obtain ⟨c₁, hc₁⟩ := hz.1; obtain ⟨c₂, hc₂⟩ := hz.2
    have hlam₁ : c₁ (Fin.last k₁) = z (.inr (.inl ())) := by
      simpa [vecMul_apply, Fin.sum_univ_castSucc, hA_zero, hA_one] using congrFun hc₁ i₁
    have hlam₂ : c₂ 0 = z (.inr (.inl ())) := by
      simpa [vecMul_apply, Fin.sum_univ_succ, hB_one, hB_zero] using congrFun hc₂ i₂
    let c : Fin (k₁ + 1 + k₂) → F := fun r ↦ if hr : r.val < k₁ then c₁ ⟨r.val, by omega⟩
      else if _hr' : r.val = k₁ then z (.inr (.inl ())) else c₂ ⟨r.val - k₁, by omega⟩
    have hcL : (fun j : Fin (k₁ + 1) ↦ c ⟨j.val, by omega⟩) = c₁ := by
      ext j; dsimp [c]; split_ifs with hj heq <;>
        [rfl; exact hlam₁ ▸ congrArg c₁ (Fin.ext heq.symm); omega]
    have hcR : (fun j : Fin (k₂ + 1) ↦ c ⟨k₁ + j.val, by omega⟩) = c₂ := by
      ext j; dsimp [c]; split_ifs with hj heq <;>
        [omega; exact hlam₂ ▸ congrArg c₂ (Fin.ext (by dsimp; omega));
          exact congrArg c₂ (Fin.ext (by dsimp; omega))]
    have hL := amalgGeneratorMatrix_projLeft G₂ i₂ hA_zero hA_one c
    have hR := amalgGeneratorMatrix_projRight G₁ i₁ hB_one hB_zero c
    rw [hcL, hc₁] at hL; rw [hcR, hc₂] at hR
    exact ⟨c, by rw [← amalgGlue_amalgProjLeft_amalgProjRight i₁ i₂
      (c ᵥ* amalgGeneratorMatrix G₁ G₂ i₁ i₂), hL, hR, amalgGlue_amalgProjLeft_amalgProjRight]⟩
  · rw [mem_amalgamatedDirectSumSubmodule, Matrix.mem_generatedBy_iff, Matrix.mem_generatedBy_iff]
    exact ⟨⟨_, (amalgGeneratorMatrix_projLeft G₂ i₂ hA_zero hA_one c).symm⟩,
      ⟨_, (amalgGeneratorMatrix_projRight G₁ i₁ hB_one hB_zero c).symm⟩⟩

/-- If `G₁` and `G₂` have linearly independent rows and satisfy the overlap pivot conditions,
then `amalgGeneratorMatrix G₁ G₂ i₁ i₂` has linearly independent rows. -/
theorem linearIndependent_row_amalgGeneratorMatrix [Field F] {k₁ k₂ : ℕ}
    {G₁ : Matrix (Fin (k₁ + 1)) ι₁ F} {G₂ : Matrix (Fin (k₂ + 1)) ι₂ F} {i₁ : ι₁} {i₂ : ι₂}
    (hA_zero : ∀ r : Fin k₁, G₁ r.castSucc i₁ = 0) (hA_one : G₁ (Fin.last k₁) i₁ = 1)
    (hB_one : G₂ 0 i₂ = 1) (hB_zero : ∀ s : Fin k₂, G₂ s.succ i₂ = 0)
    (hli₁ : LinearIndependent F G₁.row) (hli₂ : LinearIndependent F G₂.row) :
    LinearIndependent F (amalgGeneratorMatrix G₁ G₂ i₁ i₂).row := by
  rw [Fintype.linearIndependent_iff]; intro c hc r
  have hvec : c ᵥ* amalgGeneratorMatrix G₁ G₂ i₁ i₂ = 0 := by
    change ∑ i, c i • (amalgGeneratorMatrix G₁ G₂ i₁ i₂).row i = 0 at hc
    rw [Matrix.vecMul_eq_sum]; exact hc
  have hsum1 : ∑ i : Fin (k₁ + 1), c ⟨i.val, by omega⟩ • G₁.row i = 0 := by
    change ∑ i : Fin (k₁ + 1), c ⟨i.val, by omega⟩ • G₁ i = 0
    rw [← Matrix.vecMul_eq_sum, ← amalgGeneratorMatrix_projLeft G₂ i₂ hA_zero hA_one c, hvec,
      amalgProjLeft_zero]
  have hsum2 : ∑ i : Fin (k₂ + 1), c ⟨k₁ + i.val, by omega⟩ • G₂.row i = 0 := by
    change ∑ i : Fin (k₂ + 1), c ⟨k₁ + i.val, by omega⟩ • G₂ i = 0
    rw [← Matrix.vecMul_eq_sum, ← amalgGeneratorMatrix_projRight G₁ i₁ hB_one hB_zero c, hvec,
      amalgProjRight_zero]
  by_cases hr : r.val ≤ k₁
  · exact Fintype.linearIndependent_iff.mp hli₁ _ hsum1 ⟨r.val, Nat.lt_succ_of_le hr⟩
  · have hr' : (⟨k₁ + (r.val - k₁), by omega⟩ : Fin (k₁ + 1 + k₂)) = r := Fin.ext (by dsimp; omega)
    exact hr' ▸ Fintype.linearIndependent_iff.mp hli₂ _ hsum2 ⟨r.val - k₁, by omega⟩

/-- Dimension of `amalgamatedDirectSumSubmodule G₁.generatedBy G₂.generatedBy i₁ i₂` is
`k₁ + 1 + k₂` when both generator matrices have linearly independent rows. -/
theorem finrank_amalgamatedDirectSumSubmodule_generatedBy [Field F] {k₁ k₂ : ℕ}
    {G₁ : Matrix (Fin (k₁ + 1)) ι₁ F} {G₂ : Matrix (Fin (k₂ + 1)) ι₂ F} {i₁ : ι₁} {i₂ : ι₂}
    (hA_zero : ∀ r : Fin k₁, G₁ r.castSucc i₁ = 0) (hA_one : G₁ (Fin.last k₁) i₁ = 1)
    (hB_one : G₂ 0 i₂ = 1) (hB_zero : ∀ s : Fin k₂, G₂ s.succ i₂ = 0)
    (hli₁ : LinearIndependent F G₁.row) (hli₂ : LinearIndependent F G₂.row) :
    Module.finrank F (amalgamatedDirectSumSubmodule G₁.generatedBy G₂.generatedBy i₁ i₂) =
      k₁ + 1 + k₂ := by
  simpa [Fintype.card_fin] using
    (LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent
      (isGeneratorMatrix_amalgGeneratorMatrix hA_zero hA_one hB_one hB_zero)
      (linearIndependent_row_amalgGeneratorMatrix
        hA_zero hA_one hB_one hB_zero hli₁ hli₂)).symm

end AmalgMatrix

/-! ### 4. Odd-length binary repetition code and amalgamated repetition -/

section OddRepetition

/-- Every binary repetition code `repetitionCode (ZMod 2) ι` is complement-closed. -/
theorem isComplementClosed_repetitionCode (ι : Type*) :
    IsComplementClosed (repetitionCode (ZMod 2) ι : Set (ι → ZMod 2)) :=
  (isComplementClosed_iff_const_one_mem _).mpr ((mem_repetitionCode (ZMod 2) ι).mpr ⟨1, rfl⟩)

@[simp] theorem coordSlice_repetitionCode {R ι : Type*} [Semiring R] (i : ι) (a : R) :
    coordSlice (repetitionCode R ι : Set (ι → R)) i a = {Function.const ι a} := by
  ext c; rw [mem_coordSlice, SetLike.mem_coe, mem_repetitionCode, Set.mem_singleton_iff]
  refine ⟨fun ⟨⟨b, hb⟩, hci⟩ ↦ ?_, fun hc ↦ ⟨⟨a, hc.symm⟩, by simp [hc]⟩⟩
  subst hb; have hba : b = a := hci; subst hba; rfl

private lemma hammingDist_zero_add_hammingDist_one {ι : Type*} [Fintype ι] (y : ι → ZMod 2) :
    hammingDist y 0 + hammingDist y 1 = Fintype.card ι := by
  simp only [hammingDist, Pi.zero_apply, Pi.one_apply, Finset.card_filter,
    ← Finset.sum_add_distrib]
  refine (Finset.sum_congr rfl (g := fun _ ↦ 1) fun i _ ↦ ?_).trans (by simp)
  rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) (y i) with hy | hy <;> simp [hy]

/-- Covering radius of the odd-length binary repetition code `R_{2k+1}` is `k`. -/
theorem coveringRadius_repetitionCode_odd (k : ℕ) :
    coveringRadius (repetitionCode (ZMod 2) (Fin (2 * k + 1)) : Set (Fin (2 * k + 1) → ZMod 2)) =
      k := by
  have hne : (repetitionCode (ZMod 2) (Fin (2 * k + 1)) :
      Set (Fin (2 * k + 1) → ZMod 2)).Nonempty := ⟨0, (repetitionCode _ _).zero_mem⟩
  refine le_antisymm ((coveringRadius_le_iff hne).mpr fun y ↦ ?_) ?_
  · have hsum := hammingDist_zero_add_hammingDist_one y; rw [Fintype.card_fin] at hsum
    by_cases h0 : hammingDist 0 y ≤ k
    · exact ⟨0, (repetitionCode _ _).zero_mem, mem_hammingBall.mpr h0⟩
    · refine ⟨1, (mem_repetitionCode _ _).mpr ⟨1, rfl⟩, mem_hammingBall.mpr ?_⟩
      rw [hammingDist_comm] at h0 ⊢; omega
  · let y₀ : Fin (2 * k + 1) → ZMod 2 := fun i ↦ if i.val < k then 1 else 0
    have hdist0 : hammingDist y₀ 0 = k := by
      simp only [hammingDist, Pi.zero_apply, y₀, ne_eq, ite_eq_right_iff, one_ne_zero,
        imp_false, not_not]
      exact (Finset.card_bij (fun i hi ↦ ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
        (fun j _ ↦ ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩,
          Fin.ext rfl⟩)).trans (Finset.card_fin k)
    have hdist1 : hammingDist y₀ 1 = k + 1 := by
      have h := hammingDist_zero_add_hammingDist_one y₀; rw [Fintype.card_fin, hdist0] at h; omega
    obtain ⟨c, hc, hceq⟩ := exists_mem_hammingDist_eq_hammingDistInf y₀ hne
    obtain ⟨a, rfl⟩ := (mem_repetitionCode _ _).mp hc
    have hinf : k ≤ hammingDist y₀ (Function.const _ a) := by
      rcases eq_or_ne a 0 with rfl | ha
      · change k ≤ hammingDist y₀ 0; omega
      · rw [(zmod_two_ne_zero_iff_eq_one a).mp ha]; change k ≤ hammingDist y₀ 1; omega
    exact (hceq ▸ hinf).trans (hammingDistInf_le_coveringRadius hne y₀)

/-- Coordinate covering norm of `R_{2k+1}` at every coordinate `i` equals `2 * k + 1`. -/
theorem coordCoveringNorm_repetitionCode_odd (k : ℕ) (i : Fin (2 * k + 1)) :
    coordCoveringNorm
        (repetitionCode (ZMod 2) (Fin (2 * k + 1)) : Set (Fin (2 * k + 1) → ZMod 2)) i =
      ((2 * k + 1 : ℕ) : ℕ∞) := by
  rw [coordCoveringNorm_def]
  have hconst : ∀ y : Fin (2 * k + 1) → ZMod 2, (∑ a : ZMod 2, hammingDistInfENat y
      (coordSlice (repetitionCode (ZMod 2) (Fin (2 * k + 1)) : Set _) i a)) =
      ((2 * k + 1 : ℕ) : ℕ∞) := fun y ↦ by
    have hterm : ∀ a : ZMod 2, hammingDistInfENat y (coordSlice
        (repetitionCode (ZMod 2) (Fin (2 * k + 1)) : Set (Fin (2 * k + 1) → ZMod 2)) i a) =
        (hammingDist y (Function.const _ a) : ℕ∞) := fun a ↦ by
      rw [hammingDistInfENat_of_nonempty y (by simp), coordSlice_repetitionCode, hammingDistInf_def]
      simp
    simp_rw [hterm]; rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} from by decide,
      Finset.sum_pair (by decide), Function.const_zero, Function.const_one, ← Nat.cast_add,
      hammingDist_zero_add_hammingDist_one, Fintype.card_fin]
  simp_rw [hconst]; exact iSup_const

/-- Every coordinate `i` is acceptable for `R_{2k+1}`. -/
theorem isAcceptableCoord_repetitionCode_odd (k : ℕ) (i : Fin (2 * k + 1)) :
    IsAcceptableCoord
      (repetitionCode (ZMod 2) (Fin (2 * k + 1)) : Set (Fin (2 * k + 1) → ZMod 2)) i := by
  rw [isAcceptableCoord_iff, coordCoveringNorm_repetitionCode_odd,
    coveringRadius_repetitionCode_odd, ZMod.card]
  exact ⟨fun _ ↦ by simp, le_of_eq (congrArg Nat.cast (by omega))⟩

/-- Every odd-length binary repetition code `R_{2k+1}` is normal. -/
theorem isNormalCode_repetitionCode_odd (k : ℕ) :
    IsNormalCode (repetitionCode (ZMod 2) (Fin (2 * k + 1)) : Set (Fin (2 * k + 1) → ZMod 2)) :=
  ⟨0, isAcceptableCoord_repetitionCode_odd k 0⟩

/-- Left projection restricts to a bijection from `amalgamatedDirectSum A (repetitionCode) i₁ i₂`
onto `A`. -/
noncomputable def amalgamatedRepProjLeftEquiv {R ι₁ ι₂ : Type*} [Semiring R]
    (A : Set (ι₁ → R)) (i₁ : ι₁) (i₂ : ι₂) :
    amalgamatedDirectSum A (repetitionCode R ι₂ : Set (ι₂ → R)) i₁ i₂ ≃ A where
  toFun z := ⟨amalgProjLeft i₁ i₂ z.val, z.property.1⟩
  invFun u := ⟨amalgGlue i₁ i₂ u.val (Function.const ι₂ (u.val i₁)), by
    simp only [mem_amalgamatedDirectSum, amalgProjLeft_amalgGlue, u.property, true_and]
    rw [amalgProjRight_amalgGlue i₁ i₂ rfl, SetLike.mem_coe, mem_repetitionCode]
    exact ⟨u.val i₁, rfl⟩⟩
  left_inv z := Subtype.ext <| by
    obtain ⟨b, hb⟩ := (mem_repetitionCode R ι₂).mp z.property.2
    have hbi : b = z.val (.inr (.inl ())) := by simpa using congrFun hb i₂
    subst hbi
    have hR : amalgProjRight i₁ i₂ z.val = Function.const ι₂ (amalgProjLeft i₁ i₂ z.val i₁) := by
      rw [← hb]; simp
    simpa [hR] using amalgGlue_amalgProjLeft_amalgProjRight i₁ i₂ z.val
  right_inv u := Subtype.ext (amalgProjLeft_amalgGlue i₁ i₂ u.val (Function.const ι₂ (u.val i₁)))

@[simp] theorem amalgamatedRepProjLeftEquiv_apply {R ι₁ ι₂ : Type*}
    [Semiring R] (A : Set (ι₁ → R)) (i₁ : ι₁) (i₂ : ι₂)
    (z : amalgamatedDirectSum A (repetitionCode R ι₂ : Set (ι₂ → R)) i₁ i₂) :
    (amalgamatedRepProjLeftEquiv A i₁ i₂ z : ι₁ → R) =
      amalgProjLeft i₁ i₂ z.val := by rfl

@[simp] theorem amalgamatedRepProjLeftEquiv_symm_apply {R ι₁ ι₂ : Type*}
    [Semiring R] (A : Set (ι₁ → R)) (i₁ : ι₁) (i₂ : ι₂) (u : A) :
    ((amalgamatedRepProjLeftEquiv A i₁ i₂).symm u :
        AmalgamatedCoord ι₁ ι₂ i₁ i₂ → R) =
      amalgGlue i₁ i₂ u.val (Function.const ι₂ (u.val i₁)) := by rfl

/-- Linear isomorphism from `amalgamatedDirectSumSubmodule A (repetitionCode R ι₂) i₁ i₂`
onto `A`. -/
noncomputable def amalgamatedRepSubmoduleProjLeftLinearEquiv
    {R ι₁ ι₂ : Type*} [Semiring R] (A : LinearCode R ι₁) (i₁ : ι₁) (i₂ : ι₂) :
    amalgamatedDirectSumSubmodule A (repetitionCode R ι₂) i₁ i₂ ≃ₗ[R] A :=
  { (amalgamatedRepProjLeftEquiv (A : Set (ι₁ → R)) i₁ i₂) with
    map_add' := fun z₁ z₂ ↦ Subtype.ext (amalgProjLeft_add i₁ i₂ z₁.val z₂.val)
    map_smul' := fun r z ↦ Subtype.ext (amalgProjLeft_smul i₁ i₂ r z.val) }

/-- Cardinality of `amalgamatedDirectSum A (repetitionCode R ι₂) i₁ i₂` equals `|A|`. -/
theorem card_amalgamatedDirectSum_repetition {R ι₁ ι₂ : Type*} [Semiring R]
    (A : Set (ι₁ → R)) (i₁ : ι₁) (i₂ : ι₂) :
    Nat.card (amalgamatedDirectSum A (repetitionCode R ι₂ : Set (ι₂ → R)) i₁ i₂) = Nat.card A :=
  Nat.card_congr (amalgamatedRepProjLeftEquiv A i₁ i₂)

/-- `amalgamatedDirectSum A (repetitionCode (ZMod 2) ι₂) i₁ i₂` is complement-closed iff `A` is. -/
theorem isComplementClosed_amalgamatedDirectSum_repetition_iff {ι₁ ι₂ : Type*}
    (A : Set (ι₁ → ZMod 2)) (i₁ : ι₁) (i₂ : ι₂) :
    IsComplementClosed
        (amalgamatedDirectSum A (repetitionCode (ZMod 2) ι₂ : Set (ι₂ → ZMod 2)) i₁ i₂) ↔
      IsComplementClosed A := by
  refine ⟨fun h u hu ↦ ?_, fun h z hz ↦ ⟨by simpa using h (amalgProjLeft i₁ i₂ z) hz.1,
      by simpa using isComplementClosed_repetitionCode ι₂ (amalgProjRight i₁ i₂ z) hz.2⟩⟩
  let z := (amalgamatedRepProjLeftEquiv A i₁ i₂).symm ⟨u, hu⟩
  simpa [z] using (h z.val z.property).1

/-- Amalgamating an acceptable coordinate `i₁` of `A` with `R_{2k+1}` increases covering radius by
at most `k`. -/
theorem coveringRadius_amalgamatedDirectSum_repetition_le {ι₁ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    {A : Set (ι₁ → ZMod 2)} {i₁ : ι₁} (hA : IsAcceptableCoord A i₁) (k : ℕ)
    (i₂ : Fin (2 * k + 1) := 0) :
    coveringRadius
        (amalgamatedDirectSum A
          (repetitionCode (ZMod 2) (Fin (2 * k + 1)) : Set (Fin (2 * k + 1) → ZMod 2)) i₁ i₂) ≤
      coveringRadius A + k := by
  simpa [coveringRadius_repetitionCode_odd k] using
    coveringRadius_amalgamatedDirectSum_le hA (isAcceptableCoord_repetitionCode_odd k i₂)

end OddRepetition

/-! ### 5. Piecewise-constant codes and the Manhattan ball criterion -/

section PiecewiseConstant
variable {ι κ α : Type*}

/-- Hamming weight of `x : ι → α` restricted to a coordinate block `s : Finset ι`. -/
def blockWeight [Zero α] [DecidableEq α] (s : Finset ι) (x : ι → α) : ℕ :=
  (s.filter fun i ↦ x i ≠ 0).card

/-- Definitional expansion of `InformationTheory.blockWeight`. -/
theorem blockWeight_def [Zero α] [DecidableEq α] (s : Finset ι) (x : ι → α) :
    blockWeight s x = (s.filter fun i ↦ x i ≠ 0).card := by rfl

theorem blockWeight_le_card [Zero α] [DecidableEq α] (s : Finset ι) (x : ι → α) :
    blockWeight s x ≤ s.card := Finset.card_filter_le s _

@[simp] theorem blockWeight_univ [Fintype ι] [Zero α] [DecidableEq α] (x : ι → α) :
    blockWeight Finset.univ x = hammingNorm x := by rfl

/-- The block-weight vector `(wt_j(x))_j` of `x : ι → α` with respect to `B : κ → Finset ι`. -/
def blockWeightVec [Zero α] [DecidableEq α] (B : κ → Finset ι) (x : ι → α) : κ → ℕ :=
  fun j ↦ blockWeight (B j) x

/-- Definitional expansion of `InformationTheory.blockWeightVec`. -/
theorem blockWeightVec_def [Zero α] [DecidableEq α] (B : κ → Finset ι) (x : ι → α) :
    blockWeightVec B x = fun j ↦ blockWeight (B j) x := by rfl

@[simp, grind =] theorem blockWeightVec_apply [Zero α] [DecidableEq α] (B : κ → Finset ι)
    (x : ι → α) (j : κ) : blockWeightVec B x j = blockWeight (B j) x := by rfl

/-- `C ⊆ ι → α` is piecewise-constant wrt `B` if membership depends only on `blockWeightVec B`. -/
def IsPiecewiseConstant [Zero α] [DecidableEq α] (C : Set (ι → α)) (B : κ → Finset ι) : Prop :=
  ∀ x y : ι → α, blockWeightVec B x = blockWeightVec B y → (x ∈ C ↔ y ∈ C)

/-- Definitional expansion of `InformationTheory.IsPiecewiseConstant`. -/
theorem isPiecewiseConstant_def [Zero α] [DecidableEq α] (C : Set (ι → α)) (B : κ → Finset ι) :
    IsPiecewiseConstant C B =
      (∀ x y : ι → α, blockWeightVec B x = blockWeightVec B y → (x ∈ C ↔ y ∈ C)) := by rfl

@[simp, grind =] theorem isPiecewiseConstant_iff [Zero α] [DecidableEq α] {C : Set (ι → α)}
    {B : κ → Finset ι} :
    IsPiecewiseConstant C B ↔
      ∀ x y : ι → α, blockWeightVec B x = blockWeightVec B y → (x ∈ C ↔ y ∈ C) := by rfl

/-- Piecewise-constant code `C(W) = {x : ι → α | blockWeightVec B x ∈ W}`. -/
def piecewiseConstantCode (α : Type*) [Zero α] [DecidableEq α]
    (B : κ → Finset ι) (W : Set (κ → ℕ)) : Set (ι → α) :=
  {x : ι → α | blockWeightVec B x ∈ W}

/-- Definitional expansion of `InformationTheory.piecewiseConstantCode`. -/
theorem piecewiseConstantCode_def (α : Type*) [Zero α] [DecidableEq α]
    (B : κ → Finset ι) (W : Set (κ → ℕ)) :
    piecewiseConstantCode α B W = {x : ι → α | blockWeightVec B x ∈ W} := by rfl

@[simp, grind =] theorem mem_piecewiseConstantCode [Zero α] [DecidableEq α]
    {B : κ → Finset ι} {W : Set (κ → ℕ)} {x : ι → α} :
    x ∈ piecewiseConstantCode α B W ↔ blockWeightVec B x ∈ W := by rfl

theorem isPiecewiseConstant_piecewiseConstantCode [Zero α] [DecidableEq α]
    (B : κ → Finset ι) (W : Set (κ → ℕ)) :
    IsPiecewiseConstant (piecewiseConstantCode α B W) B := fun _ _ h ↦ by simp [h]

theorem isPiecewiseConstant_iff_exists_eq_piecewiseConstantCode [Zero α] [DecidableEq α]
    {C : Set (ι → α)} {B : κ → Finset ι} :
    IsPiecewiseConstant C B ↔ ∃ W : Set (κ → ℕ), C = piecewiseConstantCode α B W := by
  refine ⟨fun h ↦ ⟨blockWeightVec B '' C, ?_⟩, fun ⟨W, hW⟩ ↦ hW ▸
    isPiecewiseConstant_piecewiseConstantCode B W⟩
  ext x; exact ⟨fun hx ↦ ⟨x, hx, rfl⟩, fun ⟨y, hy, heq⟩ ↦ (h y x heq).mp hy⟩

/-- Manhattan (L1) distance `∑ j, |u j - v j|` on integer-valued profiles `κ → ℕ`. -/
def manhattanDist [Fintype κ] (u v : κ → ℕ) : ℕ :=
  ∑ j : κ, Int.natAbs ((u j : ℤ) - (v j : ℤ))

/-- Definitional expansion of `InformationTheory.manhattanDist`. -/
theorem manhattanDist_def [Fintype κ] (u v : κ → ℕ) :
    manhattanDist u v = ∑ j : κ, Int.natAbs ((u j : ℤ) - (v j : ℤ)) := by rfl

@[simp] theorem manhattanDist_self [Fintype κ] (u : κ → ℕ) : manhattanDist u u = 0 := by
  simp [manhattanDist_def]

theorem manhattanDist_comm [Fintype κ] (u v : κ → ℕ) : manhattanDist u v = manhattanDist v u :=
  Finset.sum_congr rfl fun j _ ↦ by rw [← Int.natAbs_neg, neg_sub]

/-- **Manhattan–Hamming inequality**: for pairwise disjoint blocks `B : κ → Finset ι`,
`manhattanDist (blockWeightVec B x) (blockWeightVec B y) ≤ hammingDist x y`. -/
theorem manhattanDist_blockWeightVec_le_hammingDist [Fintype ι] [Fintype κ] [Zero α] [DecidableEq α]
    {B : κ → Finset ι} (hdisj : Pairwise (Disjoint on B)) (x y : ι → α) :
    manhattanDist (blockWeightVec B x) (blockWeightVec B y) ≤ hammingDist x y := by
  classical
  have hsub : ∀ j (a b : ι → α), blockWeight (B j) a ≤
      blockWeight (B j) b + ((B j).filter fun i ↦ a i ≠ b i).card := fun j a b ↦
    (Finset.card_le_card fun i hi ↦ by
      rw [Finset.mem_filter] at hi
      by_cases hb : b i = 0
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hi.1, fun h ↦ hi.2 (h.trans hb)⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi.1, hb⟩)).trans
      (Finset.card_union_le _ _)
  have hterm : ∀ j : κ, Int.natAbs ((blockWeight (B j) x : ℤ) - (blockWeight (B j) y : ℤ)) ≤
      ((B j).filter fun i ↦ x i ≠ y i).card := fun j ↦ by
    have h1 := hsub j x y; have h2 := hsub j y x
    have h2' : ((B j).filter fun i ↦ y i ≠ x i) = ((B j).filter fun i ↦ x i ≠ y i) := by
      ext i; simp [ne_comm]
    rw [h2'] at h2; omega
  calc manhattanDist (blockWeightVec B x) (blockWeightVec B y)
      ≤ ∑ j : κ, ((B j).filter fun i ↦ x i ≠ y i).card := Finset.sum_le_sum fun j _ ↦ hterm j
    _ = (Finset.univ.biUnion fun j ↦ (B j).filter fun i ↦ x i ≠ y i).card :=
          (Finset.card_biUnion fun _ _ _ _ hne ↦ Finset.disjoint_filter_filter (hdisj hne)).symm
    _ ≤ hammingDist x y := Finset.card_le_card (Finset.biUnion_subset.mpr fun j _ i hi ↦
          Finset.mem_filter.mpr ⟨Finset.mem_univ i, (Finset.mem_filter.mp hi).2⟩)

private lemma exists_block_word [Zero α] [DecidableEq α] (B : Finset ι) (y : ι → α)
    {a₀ : α} (ha₀ : a₀ ≠ 0) {w : ℕ} (hw : w ≤ B.card) :
    ∃ cj : ι → α, (B.filter fun i ↦ cj i ≠ 0).card = w ∧
      (B.filter fun i ↦ y i ≠ cj i).card = Int.natAbs ((blockWeight B y : ℤ) - (w : ℤ)) := by
  classical
  let S := B.filter fun i ↦ y i ≠ 0; let Z := B.filter fun i ↦ y i = 0
  have hSZ_disj : Disjoint S Z := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h1 h2
  have hSZ_card : S.card + Z.card = B.card := by
    rw [← Finset.card_union_of_disjoint hSZ_disj]
    congr 1; ext i; simp only [S, Z, Finset.mem_union, Finset.mem_filter]; tauto
  by_cases hle : w ≤ S.card
  · obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq hle
    refine ⟨fun i ↦ if i ∈ T then y i else 0, ?_, ?_⟩
    · rw [show (B.filter fun i ↦ (if i ∈ T then y i else 0) ≠ 0) = T from Finset.ext fun i ↦ by
        simp only [Finset.mem_filter, ne_eq, ite_eq_right_iff, Classical.not_imp]
        exact ⟨fun ⟨_, h⟩ ↦ h.1, fun hT ↦ ⟨(Finset.mem_filter.mp (hTS hT)).1, hT,
          (Finset.mem_filter.mp (hTS hT)).2⟩⟩, hTcard]
    · rw [show (B.filter fun i ↦ y i ≠ (if i ∈ T then y i else 0)) = S \ T from Finset.ext
        fun i ↦ by by_cases hT : i ∈ T <;> simp [S, hT], Finset.card_sdiff_of_subset hTS, hTcard,
        blockWeight_def]
      change S.card - w = Int.natAbs ((S.card : ℤ) - (w : ℤ)); omega
  · obtain ⟨T, hTZ, hTcard⟩ := Finset.exists_subset_card_eq (show w - S.card ≤ Z.card by omega)
    let cj : ι → α := fun i ↦ if i ∈ S then y i else if i ∈ T then a₀ else 0
    refine ⟨cj, ?_, ?_⟩
    · rw [show (B.filter fun i ↦ cj i ≠ 0) = S ∪ T from Finset.ext fun i ↦ by
        by_cases hS : i ∈ S
        · simp [cj, hS, (Finset.mem_filter.mp hS).1, (Finset.mem_filter.mp hS).2]
        · by_cases hT : i ∈ T
          · simp [cj, hS, hT, (Finset.mem_filter.mp (hTZ hT)).1, ha₀]
          · simp [cj, hS, hT],
        Finset.card_union_of_disjoint (Disjoint.mono_right hTZ hSZ_disj), hTcard]; omega
    · rw [show (B.filter fun i ↦ y i ≠ cj i) = T from Finset.ext fun i ↦ by
        by_cases hS : i ∈ S
        · simp [cj, hS, show i ∉ T from fun hT ↦ Finset.disjoint_left.mp hSZ_disj hS (hTZ hT)]
        · by_cases hT : i ∈ T
          · simp [cj, hS, hT, (Finset.mem_filter.mp (hTZ hT)).1, (Finset.mem_filter.mp (hTZ hT)).2,
              ha₀.symm]
          · simp only [cj, hS, hT, ↓reduceIte, Finset.mem_filter, ne_eq, iff_false, not_and,
              not_not]; exact fun hB ↦ by_contra fun hne ↦ hS (Finset.mem_filter.mpr ⟨hB, hne⟩),
        hTcard, blockWeight_def]
      change w - S.card = Int.natAbs ((S.card : ℤ) - (w : ℤ)); omega

private lemma exists_word_blockWeightVec_eq_and_hammingDist_eq [Fintype ι] [Fintype κ] [Zero α]
    [Nontrivial α] [DecidableEq α] {B : κ → Finset ι} (hdisj : Pairwise (Disjoint on B))
    (hcov : ∀ i : ι, ∃ j : κ, i ∈ B j) (y : ι → α) {w : κ → ℕ}
    (hw : ∀ j : κ, w j ≤ (B j).card) :
    ∃ c : ι → α, blockWeightVec B c = w ∧
      hammingDist y c = manhattanDist (blockWeightVec B y) w := by
  classical
  obtain ⟨a₀, ha₀⟩ := exists_ne (0 : α)
  choose c_blk hc_wt hc_dist using fun j : κ ↦ exists_block_word (B j) y ha₀ (hw j)
  choose jOf hjOf using hcov
  let c : ι → α := fun i ↦ c_blk (jOf i) i
  have hagree : ∀ (j : κ) {i : ι}, i ∈ B j → c i = c_blk j i := fun j i hi ↦ by
    have hj : jOf i = j := by_contra fun hne ↦ Finset.disjoint_left.mp (hdisj hne) (hjOf i) hi
    simp [c, hj]
  refine ⟨c, funext fun j ↦ ?_, ?_⟩
  · rw [blockWeightVec_apply, blockWeight_def,
      Finset.filter_congr fun i hi ↦ by rw [hagree j hi], hc_wt j]
  · have hsplit : (Finset.univ.filter fun i : ι ↦ y i ≠ c i) =
        Finset.univ.biUnion fun j : κ ↦ (B j).filter fun i ↦ y i ≠ c_blk j i := Finset.ext fun i ↦
      ⟨fun h ↦ Finset.mem_biUnion.mpr ⟨jOf i, Finset.mem_univ _,
          Finset.mem_filter.mpr ⟨hjOf i, (Finset.mem_filter.mp h).2⟩⟩,
        fun h ↦ let ⟨j, _, hj⟩ := Finset.mem_biUnion.mp h; Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by rw [hagree j (Finset.mem_filter.mp hj).1]; exact (Finset.mem_filter.mp hj).2⟩⟩
    rw [hammingDist, hsplit, Finset.card_biUnion
      fun _ _ _ _ hne ↦ Finset.disjoint_filter_filter (hdisj hne), manhattanDist_def]
    exact Finset.sum_congr rfl fun j _ ↦ hc_dist j

private lemma piecewiseConstantCode_nonempty [Finite ι] [Finite κ] [Zero α] [Nontrivial α]
    [DecidableEq α] {B : κ → Finset ι} (hdisj : Pairwise (Disjoint on B))
    (hcov : ∀ i : ι, ∃ j : κ, i ∈ B j) {W : Set (κ → ℕ)}
    (hW : ∃ w ∈ W, ∀ j, w j ≤ (B j).card) : (piecewiseConstantCode α B W).Nonempty := by
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite κ
  obtain ⟨_, hwW, hw_le⟩ := hW
  obtain ⟨c, hcw, _⟩ :=
    exists_word_blockWeightVec_eq_and_hammingDist_eq hdisj hcov (0 : ι → α) hw_le
  exact ⟨c, mem_piecewiseConstantCode.mpr (hcw ▸ hwW)⟩

/-- **Manhattan covering sufficiency**: if every realizable weight profile `u ≤ |B|` lies within
Manhattan distance `r` of some realizable `w ∈ W`, then `coveringRadius (piecewiseConstantCode α B
W) ≤ r`. -/
theorem coveringRadius_piecewiseConstantCode_le_of_manhattan [Fintype ι] [Fintype κ] [Fintype α]
    [Zero α] [Nontrivial α] [DecidableEq α] {B : κ → Finset ι}
    (hdisj : Pairwise (Disjoint on B)) (hcov : ∀ i : ι, ∃ j : κ, i ∈ B j)
    {W : Set (κ → ℕ)} {r : ℕ}
    (hman : ∀ u : κ → ℕ, (∀ j, u j ≤ (B j).card) →
      ∃ w ∈ W, (∀ j, w j ≤ (B j).card) ∧ manhattanDist u w ≤ r) :
    coveringRadius (piecewiseConstantCode α B W) ≤ r := by
  have hW : ∃ w ∈ W, ∀ j, w j ≤ (B j).card :=
    let ⟨w, hwW, hw_le, _⟩ := hman 0 fun _ ↦ Nat.zero_le _; ⟨w, hwW, hw_le⟩
  rw [coveringRadius_le_iff (piecewiseConstantCode_nonempty (α := α) hdisj hcov hW)]; intro y
  obtain ⟨w, hwW, hw_le, hdist⟩ := hman (blockWeightVec B y) fun j ↦ blockWeight_le_card (B j) y
  obtain ⟨c, hcw, hdc⟩ := exists_word_blockWeightVec_eq_and_hammingDist_eq hdisj hcov y hw_le
  exact ⟨c, mem_piecewiseConstantCode.mpr (hcw ▸ hwW),
    mem_hammingBall.mpr (by rw [hammingDist_comm, hdc]; exact hdist)⟩

/-- **Manhattan ball covering criterion**: for a nonempty piecewise-constant code over a nontrivial
alphabet, `coveringRadius ≤ r` holds iff realizable profiles in `W` `r`-cover all realizable
profiles in Manhattan distance. -/
theorem coveringRadius_piecewiseConstantCode_le_iff_manhattan [Fintype ι] [Fintype κ] [Fintype α]
    [Zero α] [Nontrivial α] [DecidableEq α] {B : κ → Finset ι}
    (hdisj : Pairwise (Disjoint on B)) (hcov : ∀ i : ι, ∃ j : κ, i ∈ B j)
    {W : Set (κ → ℕ)} (hW : ∃ w ∈ W, ∀ j, w j ≤ (B j).card) {r : ℕ} :
    coveringRadius (piecewiseConstantCode α B W) ≤ r ↔
      ∀ u : κ → ℕ, (∀ j, u j ≤ (B j).card) →
        ∃ w ∈ W, (∀ j, w j ≤ (B j).card) ∧ manhattanDist u w ≤ r := by
  refine ⟨fun hcov_r u hu ↦ ?_, coveringRadius_piecewiseConstantCode_le_of_manhattan hdisj hcov⟩
  obtain ⟨y, hyw, _⟩ := exists_word_blockWeightVec_eq_and_hammingDist_eq hdisj hcov (0 : ι → α) hu
  obtain ⟨c, hcC, hball⟩ :=
    (coveringRadius_le_iff (piecewiseConstantCode_nonempty (α := α) hdisj hcov hW)).mp hcov_r y
  rw [mem_hammingBall, hammingDist_comm] at hball
  exact ⟨blockWeightVec B c, hcC, fun j ↦ blockWeight_le_card (B j) c,
    hyw ▸ (manhattanDist_blockWeightVec_le_hammingDist hdisj y c).trans hball⟩

/-- **Binary cardinality formula** for piecewise-constant codes over `ZMod 2`:
`|C(W)| = ∑ w ∈ W, ∏ j, |B j|.choose (w j)`. -/
theorem card_piecewiseConstantCode_zmod_two [Finite ι] [Fintype κ] {B : κ → Finset ι}
    (hdisj : Pairwise (Disjoint on B)) (hcov : ∀ i : ι, ∃ j : κ, i ∈ B j)
    (W : Finset (κ → ℕ)) :
    Nat.card (piecewiseConstantCode (ZMod 2) B (W : Set (κ → ℕ))) =
      ∑ w ∈ W, ∏ j : κ, (B j).card.choose (w j) := by
  have := Fintype.ofFinite ι
  classical
  let fiber : (κ → ℕ) → Finset (ι → ZMod 2) :=
    fun w ↦ Finset.univ.filter fun x ↦ blockWeightVec B x = w
  have hset : (piecewiseConstantCode (ZMod 2) B (W : Set (κ → ℕ))).toFinset = W.biUnion fiber := by
    ext x; simp [fiber]
  have hdisj_fib : (W : Set (κ → ℕ)).PairwiseDisjoint fiber := fun _ _ _ _ hne ↦
    Finset.disjoint_left.mpr fun _ h₁ h₂ ↦
      hne ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2)
  have hfilter_f : ∀ (f : ∀ j : κ, Finset ι), (∀ j, f j ⊆ B j) → ∀ j,
      ((B j).filter fun i ↦ (if ∃ k : κ, i ∈ f k then (1 : ZMod 2) else 0) ≠ 0) = f j :=
    fun f hfsub j ↦ Finset.ext fun i ↦ by
      simp only [Finset.mem_filter, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not]
      refine ⟨fun ⟨hiB, k, hik⟩ ↦ ?_, fun hij ↦ ⟨hfsub j hij, j, hij⟩⟩
      exact (by_contra fun hne ↦ Finset.disjoint_left.mp (hdisj hne) (hfsub k hik) hiB : k = j) ▸
        hik
  have hcard_fib : ∀ w : κ → ℕ, (fiber w).card = ∏ j : κ, (B j).card.choose (w j) := fun w ↦ by
    have heq : (fiber w) ≃ ∀ j : κ, (B j).powersetCard (w j) :=
      { toFun := fun x j ↦ ⟨(B j).filter fun i ↦ x.val i ≠ 0, Finset.mem_powersetCard.mpr
          ⟨Finset.filter_subset _ _, by
            rw [← blockWeight_def, ← blockWeightVec_apply]
            exact congrFun (Finset.mem_filter.mp x.property).2 j⟩⟩
        invFun := fun f ↦ ⟨fun i ↦ if ∃ j : κ, i ∈ (f j).val then 1 else 0,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, funext fun j ↦ by
            rw [blockWeightVec_apply, blockWeight_def, hfilter_f (fun k ↦ (f k).val)
              (fun k ↦ (Finset.mem_powersetCard.mp (f k).property).1) j]
            exact (Finset.mem_powersetCard.mp (f j).property).2⟩⟩
        left_inv := fun x ↦ Subtype.ext <| funext fun i ↦ by
          by_cases hxi : x.val i = 0
          · simp [hxi]
          · obtain ⟨j, hj⟩ := hcov i
            have hyes : ∃ j : κ, i ∈ (B j).filter fun i' ↦ x.val i' ≠ 0 :=
              ⟨j, Finset.mem_filter.mpr ⟨hj, hxi⟩⟩
            dsimp only; rw [ite_eq_left_iff.mpr fun h ↦ absurd hyes h,
              (zmod_two_ne_zero_iff_eq_one (x.val i)).mp hxi]
        right_inv := fun f ↦ funext fun j ↦ Subtype.ext <|
          hfilter_f (fun k ↦ (f k).val) (fun k ↦ (Finset.mem_powersetCard.mp (f k).property).1) j }
    rw [← Fintype.card_coe (fiber w), Fintype.card_congr heq, Fintype.card_pi]
    exact Finset.prod_congr rfl fun j _ ↦ by rw [Fintype.card_coe, Finset.card_powersetCard]
  rw [Nat.card_eq_fintype_card, ← Set.toFinset_card, hset, Finset.card_biUnion hdisj_fib]
  exact Finset.sum_congr rfl fun w _ ↦ hcard_fib w

end PiecewiseConstant

/-! ### 6. Generalized covering radius -/

section GeneralizedCovering
variable {ι α : Type*} [Fintype ι] [DecidableEq α]

/-- Joint discrepancy support `Δ(y, c) = {i ∈ ι | ∃ k, y k i ≠ c k i}` of two `θ`-tuples. -/
def jointDiscrepancySupport {θ : ℕ} (y c : Fin θ → ι → α) : Finset ι :=
  Finset.univ.filter fun i ↦ ∃ k : Fin θ, y k i ≠ c k i

/-- Definitional expansion of `InformationTheory.jointDiscrepancySupport`. -/
theorem jointDiscrepancySupport_def {θ : ℕ} (y c : Fin θ → ι → α) :
    jointDiscrepancySupport y c = Finset.univ.filter fun i ↦ ∃ k : Fin θ, y k i ≠ c k i := by rfl

@[simp, grind =] theorem mem_jointDiscrepancySupport {θ : ℕ} {y c : Fin θ → ι → α} {i : ι} :
    i ∈ jointDiscrepancySupport y c ↔ ∃ k : Fin θ, y k i ≠ c k i := by
  simp [jointDiscrepancySupport_def]

variable [Fintype α]

/-- The `θ`-th generalized covering radius `R_θ(C)` of `C ⊆ ι → α` (`0` when `C = ∅`). -/
noncomputable def generalizedCoveringRadius (C : Set (ι → α)) (θ : ℕ) : ℕ := by
  classical
  exact if C.Nonempty then Finset.univ.sup fun y : Fin θ → ι → α ↦
    sInf ((fun c : Fin θ → ι → α ↦ (jointDiscrepancySupport y c).card) ''
      {c : Fin θ → ι → α | ∀ k, c k ∈ C}) else 0

/-- Definitional expansion of `InformationTheory.generalizedCoveringRadius`. -/
theorem generalizedCoveringRadius_def (C : Set (ι → α)) (θ : ℕ) :
    generalizedCoveringRadius C θ = by
      classical
      exact if C.Nonempty then Finset.univ.sup fun y : Fin θ → ι → α ↦
        sInf ((fun c : Fin θ → ι → α ↦ (jointDiscrepancySupport y c).card) ''
          {c : Fin θ → ι → α | ∀ k, c k ∈ C}) else 0 := by rfl

@[simp] theorem generalizedCoveringRadius_empty (θ : ℕ) :
    generalizedCoveringRadius (∅ : Set (ι → α)) θ = 0 := by simp [generalizedCoveringRadius_def]

/-- Characterization of `generalizedCoveringRadius C θ ≤ r` for nonempty codes `C`. -/
theorem generalizedCoveringRadius_le_iff {C : Set (ι → α)} (hC : C.Nonempty) {θ r : ℕ} :
    generalizedCoveringRadius C θ ≤ r ↔
      ∀ y : Fin θ → ι → α, ∃ c : Fin θ → ι → α,
        (∀ k, c k ∈ C) ∧ (jointDiscrepancySupport y c).card ≤ r := by
  classical
  simp only [generalizedCoveringRadius_def, hC, ↓reduceIte, Finset.sup_le_iff]
  refine ⟨fun h y ↦ ?_, fun h y _ ↦ ?_⟩
  · obtain ⟨c, hc, hcard⟩ := Nat.sInf_mem (s := (fun c : Fin θ → ι → α ↦
        (jointDiscrepancySupport y c).card) '' {c | ∀ k, c k ∈ C})
      ⟨_, fun _ ↦ hC.some, fun _ ↦ hC.some_mem, rfl⟩
    exact ⟨c, hc, hcard.le.trans (h y (Finset.mem_univ y))⟩
  · obtain ⟨c, hc, hcard⟩ := h y
    exact (Nat.sInf_le (s := (fun c : Fin θ → ι → α ↦
      (jointDiscrepancySupport y c).card) '' {c | ∀ k, c k ∈ C}) ⟨c, hc, rfl⟩).trans hcard

/-- Subset-support characterization of `generalizedCoveringRadius C θ ≤ r` for nonempty `C`. -/
theorem generalizedCoveringRadius_le_iff_exists_subset {C : Set (ι → α)} (hC : C.Nonempty)
    {θ r : ℕ} :
    generalizedCoveringRadius C θ ≤ r ↔
      ∀ y : Fin θ → ι → α, ∃ S : Finset ι, S.card ≤ r ∧
        ∀ k, ∃ c ∈ C, ∀ i, i ∉ S → y k i = c i := by
  rw [generalizedCoveringRadius_le_iff hC]
  refine ⟨fun h y ↦ let ⟨c, hc, hcard⟩ := h y; ⟨jointDiscrepancySupport y c, hcard, fun k ↦
      ⟨c k, hc k, fun i hi ↦ by_contra fun hne ↦ hi (mem_jointDiscrepancySupport.mpr ⟨k, hne⟩)⟩⟩,
    fun h y ↦ ?_⟩
  obtain ⟨S, hS, hk⟩ := h y; choose c hc hagree using hk
  refine ⟨c, hc, (Finset.card_le_card fun i hi ↦ ?_).trans hS⟩
  by_contra hiS; obtain ⟨k, hne⟩ := mem_jointDiscrepancySupport.mp hi; exact hne (hagree k i hiS)

/-- `generalizedCoveringRadius C θ` never exceeds the block length `|ι|`. -/
theorem generalizedCoveringRadius_le_card (C : Set (ι → α)) (θ : ℕ) :
    generalizedCoveringRadius C θ ≤ Fintype.card ι := by
  rcases C.eq_empty_or_nonempty with rfl | hC
  · simp
  · exact (generalizedCoveringRadius_le_iff hC).mpr fun _ ↦
      ⟨fun _ ↦ hC.some, fun _ ↦ hC.some_mem, (Finset.card_le_univ _).trans_eq (by simp)⟩

@[simp] theorem generalizedCoveringRadius_zero (C : Set (ι → α)) :
    generalizedCoveringRadius C 0 = 0 := by
  rcases C.eq_empty_or_nonempty with rfl | hC
  · simp
  · rw [← Nat.le_zero, generalizedCoveringRadius_le_iff hC]
    exact fun y ↦ ⟨Fin.elim0, fun k ↦ Fin.elim0 k, by simp [jointDiscrepancySupport_def]⟩

@[simp] theorem generalizedCoveringRadius_one (C : Set (ι → α)) :
    generalizedCoveringRadius C 1 = coveringRadius C := by
  rcases C.eq_empty_or_nonempty with rfl | hC
  · simp
  · have hiff : ∀ r : ℕ, generalizedCoveringRadius C 1 ≤ r ↔ coveringRadius C ≤ r := fun r ↦ by
      rw [generalizedCoveringRadius_le_iff hC, coveringRadius_le_iff hC]
      refine ⟨fun h y₀ ↦ ?_, fun h y ↦ ?_⟩
      · obtain ⟨c, hc, hcard⟩ := h (fun _ ↦ y₀)
        refine ⟨c 0, hc 0, mem_hammingBall.mpr ?_⟩
        rw [hammingDist_comm]; simpa [jointDiscrepancySupport_def, hammingDist] using hcard
      · obtain ⟨c₀, hc₀, hball⟩ := h (y 0); rw [mem_hammingBall, hammingDist_comm] at hball
        exact ⟨fun _ ↦ c₀, fun _ ↦ hc₀, by simpa [jointDiscrepancySupport_def, hammingDist] using
          hball⟩
    exact le_antisymm ((hiff (coveringRadius C)).mpr le_rfl) ((hiff _).mp le_rfl)

/-- **Monotonicity in `θ`**: if `θ₁ ≤ θ₂`, then `R_{θ₁}(C) ≤ R_{θ₂}(C)`. -/
theorem generalizedCoveringRadius_mono_left (C : Set (ι → α)) {θ₁ θ₂ : ℕ} (hθ : θ₁ ≤ θ₂) :
    generalizedCoveringRadius C θ₁ ≤ generalizedCoveringRadius C θ₂ := by
  rcases C.eq_empty_or_nonempty with rfl | hC
  · simp
  · rw [generalizedCoveringRadius_le_iff hC]; intro y
    let y' : Fin θ₂ → ι → α := fun k ↦ if hk : k.val < θ₁ then y ⟨k.val, hk⟩ else hC.some
    obtain ⟨c', hc', hcard'⟩ := (generalizedCoveringRadius_le_iff hC).mp le_rfl y'
    refine ⟨fun k ↦ c' ⟨k.val, k.isLt.trans_le hθ⟩, fun k ↦ hc' _,
      (Finset.card_le_card fun i hi ↦ ?_).trans hcard'⟩
    obtain ⟨k, hne⟩ := mem_jointDiscrepancySupport.mp hi
    exact mem_jointDiscrepancySupport.mpr ⟨⟨k.val, k.isLt.trans_le hθ⟩, by simpa [y', k.isLt]
        using hne⟩

/-- **Antitonicity in `C`**: if `C₁ ⊆ C₂` and `C₁` is nonempty, then `R_θ(C₂) ≤ R_θ(C₁)`. -/
theorem generalizedCoveringRadius_anti_code {C₁ C₂ : Set (ι → α)} (hC₁ : C₁.Nonempty)
    (hsub : C₁ ⊆ C₂) (θ : ℕ) :
    generalizedCoveringRadius C₂ θ ≤ generalizedCoveringRadius C₁ θ := by
  rw [generalizedCoveringRadius_le_iff (hC₁.mono hsub)]; intro y
  obtain ⟨c, hc, hcard⟩ := (generalizedCoveringRadius_le_iff hC₁).mp le_rfl y
  exact ⟨c, fun k ↦ hsub (hc k), hcard⟩

/-- **Product covering-radius upper bound**: `R_θ(C) ≤ θ * coveringRadius C`. -/
theorem generalizedCoveringRadius_le_mul_coveringRadius (C : Set (ι → α)) (θ : ℕ) :
    generalizedCoveringRadius C θ ≤ θ * coveringRadius C := by
  classical
  rcases C.eq_empty_or_nonempty with rfl | hC
  · simp
  · rw [generalizedCoveringRadius_le_iff hC]; intro y
    have hk : ∀ k : Fin θ, ∃ c ∈ C, hammingDist (y k) c ≤ coveringRadius C := fun k ↦
      let ⟨c, hc, hb⟩ := (coveringRadius_le_iff hC).mp le_rfl (y k)
      ⟨c, hc, (hammingDist_comm (y k) c).trans_le (mem_hammingBall.mp hb)⟩
    choose c hc hdist using hk; refine ⟨c, hc, ?_⟩
    calc (jointDiscrepancySupport y c).card
        ≤ (Finset.univ.biUnion fun k : Fin θ ↦ Finset.univ.filter fun i ↦ y k i ≠ c k i).card :=
            Finset.card_le_card fun i hi ↦ let ⟨k, hne⟩ := mem_jointDiscrepancySupport.mp hi
              Finset.mem_biUnion.mpr
                ⟨k, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩⟩
      _ ≤ ∑ k : Fin θ, (Finset.univ.filter fun i ↦ y k i ≠ c k i).card := Finset.card_biUnion_le
      _ ≤ ∑ _k : Fin θ, coveringRadius C := Finset.sum_le_sum fun k _ ↦ hdist k
      _ = θ * coveringRadius C := by simp

@[simp] theorem generalizedCoveringRadius_univ (θ : ℕ) :
    generalizedCoveringRadius (Set.univ : Set (ι → α)) θ = 0 := by
  rcases isEmpty_or_nonempty (ι → α) with hemp | _
  · simp [Set.univ_eq_empty_iff.mpr hemp]
  · rw [← Nat.le_zero, generalizedCoveringRadius_le_iff Set.univ_nonempty]
    exact fun y ↦ ⟨y, fun _ ↦ trivial, by simp [jointDiscrepancySupport_def]⟩

end GeneralizedCovering

/-! ### 7. Concrete non-vacuity and sharpness witnesses over `ZMod 2` -/

section Witnesses

/-- **Sharpness witness for `R_θ(C) ≤ θ * coveringRadius C`**: on `R_3`, `R_2(R_3) = 2`. -/
theorem generalizedCoveringRadius_repetitionCode_fin_three_zmod_two :
    generalizedCoveringRadius
        (repetitionCode (ZMod 2) (Fin 3) : Set (Fin 3 → ZMod 2)) 2 = 2 := by
  have hle : generalizedCoveringRadius
      (repetitionCode (ZMod 2) (Fin 3) : Set (Fin 3 → ZMod 2)) 2 ≤ 2 := by
    simpa [coveringRadius_repetitionCode_odd 1] using
      generalizedCoveringRadius_le_mul_coveringRadius
        (repetitionCode (ZMod 2) (Fin 3) : Set (Fin 3 → ZMod 2)) 2
  refine le_antisymm hle ?_; by_contra hlt; push Not at hlt
  have hne : (repetitionCode (ZMod 2) (Fin 3) : Set (Fin 3 → ZMod 2)).Nonempty :=
    ⟨0, (repetitionCode _ _).zero_mem⟩
  let y : Fin 2 → Fin 3 → ZMod 2 := fun k ↦ if k = 0 then Pi.single 0 1 else Pi.single 1 1
  obtain ⟨c, hc, hcard⟩ := (generalizedCoveringRadius_le_iff hne).mp (Nat.lt_succ_iff.mp hlt) y
  obtain ⟨a, ha⟩ := (mem_repetitionCode _ _).mp (hc 0)
  obtain ⟨b, hb⟩ := (mem_repetitionCode _ _).mp (hc 1)
  have hce : c = fun k : Fin 2 ↦
      if k = 0 then Function.const (Fin 3) a else Function.const (Fin 3) b := by
    ext k i; fin_cases k <;> [simpa using congrFun ha.symm i; simpa using congrFun hb.symm i]
  rw [hce] at hcard; fin_cases a <;> fin_cases b <;> revert hcard <;> decide

/-- **Sharpness witness at length `0`**: `Set.univ : Set (Fin 0 → ZMod 2)` is complement-closed of
odd cardinality `1`, admits no complement-free representative set, and satisfies
`2 * m ≠ Nat.card C` for all `m : ℕ`. -/
theorem isComplementClosed_univ_fin_zero_witness :
    IsComplementClosed (Set.univ : Set (Fin 0 → ZMod 2)) ∧
      Nat.card (Set.univ : Set (Fin 0 → ZMod 2)) = 1 ∧
      (∀ H : Set (Fin 0 → ZMod 2),
        ¬ IsComplementFreeRep (Set.univ : Set (Fin 0 → ZMod 2)) H) ∧
      ∀ m : ℕ, 2 * m ≠ Nat.card (Set.univ : Set (Fin 0 → ZMod 2)) := by
  have hcard : Nat.card (Set.univ : Set (Fin 0 → ZMod 2)) = 1 := by
    rw [Nat.card_congr (Equiv.Set.univ (Fin 0 → ZMod 2)), Nat.card_eq_fintype_card,
      Fintype.card_pi]; simp
  exact ⟨isComplementClosed_of_isEmpty _, hcard, fun _ ↦
    not_isComplementFreeRep_of_isEmpty Set.univ_nonempty, fun _ ↦ by omega⟩

/-- **Empty-slice non-normality witness**: `{0} : Set (Fin 1 → ZMod 2)` has empty `1`-slice at
coordinate `0`, infinite covering norm `coordCoveringNorm {0} 0 = ⊤`, and is not normal. -/
theorem not_isNormalCode_singleton_zero_fin_one :
    coordSlice ({0} : Set (Fin 1 → ZMod 2)) 0 1 = ∅ ∧
      coordCoveringNorm ({0} : Set (Fin 1 → ZMod 2)) 0 = ⊤ ∧
      ¬ IsAcceptableCoord ({0} : Set (Fin 1 → ZMod 2)) 0 ∧
      ¬ IsNormalCode ({0} : Set (Fin 1 → ZMod 2)) := by
  have hslice : coordSlice ({0} : Set (Fin 1 → ZMod 2)) 0 1 = ∅ := by
    ext c; simp only [mem_coordSlice, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false,
      not_and]; rintro rfl; decide
  have hnot_acc : ¬ IsAcceptableCoord ({0} : Set (Fin 1 → ZMod 2)) 0 := fun hacc ↦ by
    obtain ⟨c, hc⟩ := hacc.1 1; rw [hslice] at hc; exact hc
  exact ⟨hslice, coordCoveringNorm_eq_top_of_slice_empty hslice, hnot_acc,
    fun ⟨i, hi⟩ ↦ hnot_acc (Subsingleton.elim i 0 ▸ hi)⟩

end Witnesses

end InformationTheory
