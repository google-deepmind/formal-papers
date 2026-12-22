module

public import PaperLib.InformationTheory.Coding.Bonisoli
public import PaperLib.InformationTheory.Coding.GeneralizedHamming
public import PaperLib.InformationTheory.Coding.ResidualGriesmer
public import PaperLib.InformationTheory.Cryptography.SecretSharing.MasseyScheme

import Mathlib.LinearAlgebra.Projectivization.Cardinality

/-!
# Maximum Nonzero Weight, Ashikhmin–Barg Criterion, and Distance Optimality

This module extends `PaperLib.InformationTheory.Cryptography.SecretSharing.MasseyScheme` with
maximum nonzero Hamming weight `Set.hammingMaxWeight` (bridged to
`PaperLib.InformationTheory.Cryptography.maxNonzeroWeight`), covering-based and binary
characterizations of `PaperLib.InformationTheory.Cryptography.IsMinimalCodeword` and
`1`-minimality, arbitrary-threshold and explicit-weight-bounds forms of the Ashikhmin–Barg (1998)
weight-ratio criterion over finite fields, and Griesmer / Bonisoli criteria for distance-optimal
linear codes.

## Main declarations

* `Set.hammingMaxWeight`, `Set.hammingNorm_le_hammingMaxWeight`, `Set.hammingMaxWeight_le_iff`,
  `Set.hammingMaxWeight_le_card`, `Set.exists_hammingNorm_eq_hammingMaxWeight`,
  `Set.hammingMaxWeight_pos_iff`, `Set.hammingMinDist_le_hammingMaxWeight`,
  `Set.hammingMaxWeight_addSubgroup_pos_iff`.
* `Submodule.coordSupport_span_singleton`, `Submodule.finsetCoordSupport_span_singleton`.
* `TauCeti.LinearCode.maxNonzeroWeight_eq_hammingMaxWeight`,
  `TauCeti.LinearCode.isMinimalCodeword_iff_coversWord`,
  `TauCeti.LinearCode.isMinimalCodeword_binary_iff`,
  `TauCeti.LinearCode.isMinimalCode_one_binary_iff`.
* `TauCeti.LinearCode.isMinimalCodeword_of_mul_hammingNorm_lt`,
  `TauCeti.LinearCode.isMinimalCode_one_of_weight_bounds`,
  `TauCeti.LinearCode.isMinimalCode_one_of_hammingMaxWeight_mul_lt`,
  `TauCeti.LinearCode.isMinimalCode_one_of_rat_div_gt`,
  `TauCeti.LinearCode.isMinimalCodeword_binary_of_lt_two_mul`,
  `TauCeti.LinearCode.isMinimalCode_one_binary_of_lt_two_mul`,
  `TauCeti.LinearCode.isMinimalCode_one_binary_of_hammingMaxWeight_lt_two_mul`,
  `TauCeti.LinearCode.isMinimalCode_one_binary_of_maxNonzeroWeight_lt_two_mul`.
* `TauCeti.LinearCode.IsDistanceOptimal`,
  `TauCeti.LinearCode.IsDistanceOptimal.of_lt_griesmerBound_succ`,
  `TauCeti.LinearCode.IsGriesmerCode.isDistanceOptimal`,
  `TauCeti.LinearCode.isGriesmerCode_of_isEquidistantCode`,
  `TauCeti.LinearCode.isDistanceOptimal_of_isEquidistantCode_of_card_sub_lt`,
  `TauCeti.LinearCode.isDistanceOptimal_of_isEquidistantCode`.
* `Coding.isMinimalCode_one_singleParityCheckCode_fin_three`,
  `Coding.ashikhminBargSharpnessCode`,
  `Coding.not_isMinimalCode_one_ashikhminBargSharpnessCode`,
  `Coding.distanceOptimalNonGriesmerCode`,
  `Coding.isDistanceOptimal_and_not_isGriesmerCode_fin_four`,
  `Coding.paddedEquidistantCodeFinThree`,
  `Coding.not_isDistanceOptimal_paddedEquidistantCodeFinThree`.

## Formalization Notes

None.

## References

* Vidya Sagar, Ritumoni Sarma, *Codes Over the Non-Unital Non-Commutative Ring E Using
  Simplicial Complexes*, arXiv:2304.06758 (2023) (source licensed under CC BY 4.0).
-/

public section

open Finset
open PaperLib.InformationTheory.Coding
  (CoversWord coversWord_iff mem_wordSupport wordSupport)
open PaperLib.InformationTheory.Cryptography (IsMinimalCodeword StrictlyCoversWord
  hammingNorm_le_maxNonzeroWeight isMinimalCodeword_def maxNonzeroWeight
  maxNonzeroWeight_le_iff strictlyCoversWord_iff)
open PaperLib.InformationTheory.Cryptography.LinearCode
  (isMinimalCode_one_iff_forall_isMinimalCodeword isMinimalCode_one_of_card_mul_minDist_gt)
open TauCeti (HasLinearCodeParams IsEquidistantCode IsMonomialEquivalent LinearCode
  griesmerBound griesmerBound_def griesmerBound_le_minLinearCodeLength
  griesmerBound_mono_right griesmerBound_succ griesmerBound_zero_middle
  hammingMinDist_repetitionCode hasLinearCodeParams_iff isEquidistantCode_iff
  isMonomialEquivalent_iff mem_replicatedSimplexCode mem_repetitionCode mem_singleParityCheckCode
  minLinearCodeLength_le_of_exists monomialEquiv monomialEquiv_apply
  replicatedSimplexCode replicatedSimplexEvalLinearMap replicatedSimplexEvalLinearMap_apply_inl
  replicatedSimplexEvalLinearMap_apply_inr repetitionCode singleParityCheckCode)

/-! ### Maximum nonzero Hamming weight -/

namespace Set

section HammingMaxWeight

variable {ι : Type*} {β : ι → Type*} [Fintype ι] [∀ i, Zero (β i)] [∀ i, DecidableEq (β i)]

/-- The greatest Hamming weight of a nonzero word in `C`, or `0` if `C` contains no nonzero
words. -/
noncomputable def hammingMaxWeight (C : Set (∀ i, β i)) : ℕ :=
  sSup {d | ∃ x ∈ C, x ≠ 0 ∧ hammingNorm x = d}

theorem hammingMaxWeight_def (C : Set (∀ i, β i)) :
    C.hammingMaxWeight = sSup {d | ∃ x ∈ C, x ≠ 0 ∧ hammingNorm x = d} := (rfl)

private lemma bddAbove_hammingNorm_set (C : Set (∀ i, β i)) :
    BddAbove {d | ∃ x ∈ C, x ≠ 0 ∧ hammingNorm x = d} :=
  ⟨Fintype.card ι, fun _ ⟨_, _, _, hd⟩ ↦ hd ▸ hammingNorm_le_card_fintype⟩

variable {C D : Set (∀ i, β i)}

/-- If every word in `C` is zero, then `C.hammingMaxWeight = 0`. -/
theorem hammingMaxWeight_eq_zero_of_forall_eq_zero (h : ∀ x ∈ C, x = 0) :
    C.hammingMaxWeight = 0 := by
  have hemp : {d | ∃ x ∈ C, x ≠ 0 ∧ hammingNorm x = d} = ∅ :=
    eq_empty_of_forall_notMem fun _ ⟨x, hx, hx0, _⟩ ↦ hx0 (h x hx)
  rw [hammingMaxWeight_def, hemp, sSup_empty]; rfl

@[simp] theorem hammingMaxWeight_empty : hammingMaxWeight (∅ : Set (∀ i, β i)) = 0 :=
  hammingMaxWeight_eq_zero_of_forall_eq_zero fun _ hx ↦ False.elim hx

@[simp] theorem hammingMaxWeight_singleton_zero : hammingMaxWeight ({0} : Set (∀ i, β i)) = 0 :=
  hammingMaxWeight_eq_zero_of_forall_eq_zero fun _ hx ↦ hx

/-- Every nonzero word in `C` has Hamming weight bounded above by `C.hammingMaxWeight`. -/
theorem hammingNorm_le_hammingMaxWeight {x : ∀ i, β i} (hx : x ∈ C) (hx0 : x ≠ 0) :
    hammingNorm x ≤ C.hammingMaxWeight :=
  le_csSup (bddAbove_hammingNorm_set C) ⟨x, hx, hx0, rfl⟩

/-- Every word in `C` (including `0`) has Hamming weight bounded above by `C.hammingMaxWeight`. -/
theorem hammingNorm_le_hammingMaxWeight_of_mem {x : ∀ i, β i} (hx : x ∈ C) :
    hammingNorm x ≤ C.hammingMaxWeight := by
  by_cases hx0 : x = 0; · simp [hx0]
  exact hammingNorm_le_hammingMaxWeight hx hx0

/-- `C.hammingMaxWeight ≤ M` iff every nonzero word in `C` has Hamming weight at most `M`. -/
theorem hammingMaxWeight_le_iff {M : ℕ} :
    C.hammingMaxWeight ≤ M ↔ ∀ x ∈ C, x ≠ 0 → hammingNorm x ≤ M := by
  refine ⟨fun h x hx hx0 ↦ (hammingNorm_le_hammingMaxWeight hx hx0).trans h, fun h ↦ ?_⟩
  rcases Set.eq_empty_or_nonempty {d | ∃ x ∈ C, x ≠ 0 ∧ hammingNorm x = d} with hemp | hne
  · rw [hammingMaxWeight_def, hemp, sSup_empty]; exact Nat.zero_le M
  · exact csSup_le hne fun _ ⟨x, hx, hx0, hd⟩ ↦ hd ▸ h x hx hx0

/-- `C.hammingMaxWeight` never exceeds the number of coordinates `Fintype.card ι`. -/
theorem hammingMaxWeight_le_card : C.hammingMaxWeight ≤ Fintype.card ι :=
  hammingMaxWeight_le_iff.mpr fun _ _ _ ↦ hammingNorm_le_card_fintype

/-- Monotonicity of `Set.hammingMaxWeight` under set inclusion. -/
theorem hammingMaxWeight_mono (hCD : C ⊆ D) : C.hammingMaxWeight ≤ D.hammingMaxWeight :=
  hammingMaxWeight_le_iff.mpr fun _ hx hx0 ↦ hammingNorm_le_hammingMaxWeight (hCD hx) hx0

/-- Every code containing at least one nonzero word attains its `hammingMaxWeight`. -/
theorem exists_hammingNorm_eq_hammingMaxWeight (hC : ∃ x ∈ C, x ≠ 0) :
    ∃ x ∈ C, x ≠ 0 ∧ hammingNorm x = C.hammingMaxWeight := by
  obtain ⟨x, hx, hx0⟩ := hC
  exact Nat.sSup_mem (s := {d | ∃ x ∈ C, x ≠ 0 ∧ hammingNorm x = d})
    ⟨hammingNorm x, x, hx, hx0, rfl⟩ (bddAbove_hammingNorm_set C)

/-- `C.hammingMaxWeight` is positive iff `C` contains a nonzero word. -/
@[simp] theorem hammingMaxWeight_pos_iff : 0 < C.hammingMaxWeight ↔ ∃ x ∈ C, x ≠ 0 := by
  refine ⟨fun h ↦ ?_, fun ⟨x, hx, hx0⟩ ↦
    (hammingNorm_pos_iff.mpr hx0).trans_le (hammingNorm_le_hammingMaxWeight hx hx0)⟩
  by_contra hnot; push Not at hnot
  exact h.ne' (hammingMaxWeight_eq_zero_of_forall_eq_zero hnot)

/-- `C.hammingMaxWeight = 0` iff every word in `C` is zero. -/
@[simp] theorem hammingMaxWeight_eq_zero_iff : C.hammingMaxWeight = 0 ↔ ∀ x ∈ C, x = 0 := by
  rw [← not_iff_not, ← ne_eq, ← Nat.pos_iff_ne_zero, hammingMaxWeight_pos_iff]; push Not; rfl

end HammingMaxWeight

section HammingMaxWeightAdditive

variable {ι : Type*} {β : ι → Type*} [Fintype ι] [∀ i, AddGroup (β i)] [∀ i, DecidableEq (β i)]

/-- On any additive subgroup `E`, `(E : Set _).hammingMinDist ≤ (E : Set _).hammingMaxWeight`. -/
theorem hammingMinDist_le_hammingMaxWeight (E : AddSubgroup (∀ i, β i)) :
    (E : Set (∀ i, β i)).hammingMinDist ≤ (E : Set (∀ i, β i)).hammingMaxWeight := by
  by_cases hE : E = ⊥
  · subst hE; simp
  · obtain ⟨x, hx, hx0, hmin⟩ := exists_hammingNorm_eq_hammingMinDist hE
    exact hmin ▸ hammingNorm_le_hammingMaxWeight hx hx0

/-- For an additive subgroup `E`, `(E : Set _).hammingMaxWeight` is positive iff `E ≠ ⊥`. -/
theorem hammingMaxWeight_addSubgroup_pos_iff {E : AddSubgroup (∀ i, β i)} :
    0 < (E : Set (∀ i, β i)).hammingMaxWeight ↔ E ≠ ⊥ := by
  rw [hammingMaxWeight_pos_iff]
  refine ⟨fun ⟨x, hx, hx0⟩ hbot ↦ ?_, fun hE ↦ E.bot_or_exists_ne_zero.resolve_left hE⟩
  simp only [hbot] at hx; exact hx0 hx

end HammingMaxWeightAdditive

end Set

/-! ### Singleton coordinate support -/

namespace Submodule

section SingletonCoordSupport

variable {R ι : Type*} [Semiring R]

/-- The coordinate support of `Submodule.span R {v}` is `{i | v i ≠ 0}`. -/
@[simp] theorem coordSupport_span_singleton (v : ι → R) :
    (Submodule.span R ({v} : Set (ι → R))).coordSupport = {i | v i ≠ 0} := by
  rw [coordSupport_span]; ext i; simp [Function.mem_support]

/-- On a finite coordinate set, `(Submodule.span R {v}).finsetCoordSupport = wordSupport v`. -/
@[simp] theorem finsetCoordSupport_span_singleton [Fintype ι] [DecidableEq R] (v : ι → R) :
    (Submodule.span R ({v} : Set (ι → R))).finsetCoordSupport = wordSupport v := by
  ext i
  rw [mem_finsetCoordSupport_iff, mem_wordSupport, ← mem_coordSupport_iff,
    coordSupport_span_singleton]
  rfl

end SingletonCoordSupport

end Submodule

/-! ### Minimal codewords and covering characterization -/

namespace TauCeti.LinearCode

section MinimalCodeword

variable {F ι : Type*} [Field F] [Fintype ι] [DecidableEq F]

/-- `PaperLib.InformationTheory.Cryptography.maxNonzeroWeight` agrees with `Set.hammingMaxWeight`
on any linear code over a finite field. -/
theorem maxNonzeroWeight_eq_hammingMaxWeight [Fintype F] (C : LinearCode F ι) :
    maxNonzeroWeight C = (C : Set (ι → F)).hammingMaxWeight := by
  refine le_antisymm ?_ ?_
  · rw [maxNonzeroWeight_le_iff]
    exact fun c hc hc0 ↦ Set.hammingNorm_le_hammingMaxWeight hc hc0
  · rw [Set.hammingMaxWeight_le_iff]
    exact fun c hc _ ↦ hammingNorm_le_maxNonzeroWeight hc

/-- **Covering characterization of minimal codewords**: over any field `F`, `IsMinimalCodeword C v`
holds iff `v ∈ C`, `v ≠ 0`, and every nonzero `w ∈ C` covered by `v` (`CoversWord v w`) is a
nonzero scalar multiple `w = a • v`. -/
theorem isMinimalCodeword_iff_coversWord {C : LinearCode F ι} {v : ι → F} :
    IsMinimalCodeword C v ↔
      v ∈ C ∧ v ≠ 0 ∧
        ∀ ⦃w : ι → F⦄, w ∈ C → w ≠ 0 → CoversWord v w → ∃ a : F, a ≠ 0 ∧ w = a • v := by
  rw [isMinimalCodeword_def]
  constructor
  · rintro ⟨hv, hv0, hmin⟩
    refine ⟨hv, hv0, fun w hw hw0 hcov ↦ ?_⟩
    have hsub : wordSupport w ⊆ wordSupport v := coversWord_iff.mp hcov
    have hsupp_eq : wordSupport w = wordSupport v := by
      by_contra hne
      exact hmin w hw hw0
        (strictlyCoversWord_iff.mpr (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩))
    obtain ⟨i₀, hi₀⟩ : (wordSupport v).Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      exact hv0 (funext fun i ↦ by_contra fun hi ↦
        absurd (h ▸ mem_wordSupport.mpr hi) (Finset.notMem_empty i))
    have hvi₀ : v i₀ ≠ 0 := mem_wordSupport.mp hi₀
    have hwi₀ : w i₀ ≠ 0 := mem_wordSupport.mp (hsupp_eq ▸ hi₀)
    let a : F := w i₀ * (v i₀)⁻¹
    have ha0 : a ≠ 0 := mul_ne_zero hwi₀ (inv_ne_zero hvi₀)
    have hz : w - a • v = 0 := by
      by_contra hz0
      refine hmin (w - a • v) (C.sub_mem hw (C.smul_mem a hv)) hz0 ?_
      rw [strictlyCoversWord_iff, ssubset_iff_subset_not_subset]
      refine ⟨fun j hj ↦ ?_, fun hvsub ↦ ?_⟩
      · have hjz : w j - a * v j ≠ 0 := by simpa [smul_eq_mul] using mem_wordSupport.mp hj
        by_contra hjv
        have hvj0 : v j = 0 := by simpa [mem_wordSupport] using hjv
        have hjw : j ∉ wordSupport w := hsupp_eq ▸ hjv
        have hwj0 : w j = 0 := by simpa [mem_wordSupport] using hjw
        simp [hvj0, hwj0] at hjz
      · have hi₀z := mem_wordSupport.mp (hvsub hi₀)
        simp [a, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, inv_mul_cancel_right₀ hvi₀] at hi₀z
    exact ⟨a, ha0, sub_eq_zero.mp hz⟩
  · rintro ⟨hv, hv0, hcov⟩
    refine ⟨hv, hv0, fun y hy hy0 hstrict ↦ ?_⟩
    rw [strictlyCoversWord_iff] at hstrict
    obtain ⟨a, ha0, rfl⟩ := hcov hy hy0 (coversWord_iff.mpr hstrict.1)
    have hsupp_smul : wordSupport (a • v) = wordSupport v := by
      ext i; simp [mem_wordSupport, ha0]
    exact hstrict.ne hsupp_smul

end MinimalCodeword

section BinaryMinimalCodeword

variable {ι : Type*} [Fintype ι]

private lemma zmod_two_eq_one_of_ne_zero {a : ZMod 2} (ha : a ≠ 0) : a = 1 := by
  fin_cases a; · exact absurd rfl ha
  rfl

/-- Over `ZMod 2`, `IsMinimalCodeword C v` holds iff `v ∈ C`, `v ≠ 0`, and every nonzero `w ∈ C`
covered by `v` satisfies `w = v`. -/
theorem isMinimalCodeword_binary_iff {C : LinearCode (ZMod 2) ι} {v : ι → ZMod 2} :
    IsMinimalCodeword C v ↔
      v ∈ C ∧ v ≠ 0 ∧ ∀ ⦃w : ι → ZMod 2⦄, w ∈ C → w ≠ 0 → CoversWord v w → w = v := by
  rw [isMinimalCodeword_iff_coversWord]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    forall₄_congr fun w _ _ _ ↦ ⟨?_, fun hwv ↦ ⟨1, one_ne_zero, by simp [hwv]⟩⟩
  rintro ⟨a, ha0, rfl⟩; rw [zmod_two_eq_one_of_ne_zero ha0, one_smul]

/-- Over `ZMod 2`, `C.IsMinimalCode 1` holds iff no nonzero codeword properly covers another. -/
theorem isMinimalCode_one_binary_iff {C : LinearCode (ZMod 2) ι} :
    C.IsMinimalCode 1 ↔
      ∀ ⦃v : ι → ZMod 2⦄, v ∈ C → v ≠ 0 →
        ∀ ⦃w : ι → ZMod 2⦄, w ∈ C → w ≠ 0 → CoversWord v w → w = v := by
  rw [isMinimalCode_one_iff_forall_isMinimalCodeword]
  exact ⟨fun h v hv hv0 w hw hw0 hcov ↦
      (isMinimalCodeword_binary_iff.mp (h v hv hv0)).2.2 hw hw0 hcov,
    fun h v hv hv0 ↦ isMinimalCodeword_binary_iff.mpr ⟨hv, hv0, h hv hv0⟩⟩

end BinaryMinimalCodeword

/-! ### The Ashikhmin–Barg weight-ratio criterion (1998) -/

section AshikhminBarg

variable {F ι : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype ι]

private lemma sum_sub_smul_coord_add_eq_card_mul {v w : ι → F} (hcov : CoversWord v w) (i : ι) :
    (∑ a : F, if v i - a * w i ≠ 0 then 1 else 0) + (if w i ≠ 0 then 1 else 0) =
      Fintype.card F * (if v i ≠ 0 then 1 else 0) := by
  by_cases hwi : w i = 0
  · by_cases hvi : v i = 0 <;> simp [hwi, hvi]
  · have hvi : v i ≠ 0 :=
      mem_wordSupport.mp (coversWord_iff.mp hcov (mem_wordSupport.mpr hwi))
    have hiff (a : F) : v i - a * w i = 0 ↔ a = v i * (w i)⁻¹ := by
      rw [sub_eq_zero]
      refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, mul_assoc, inv_mul_cancel₀ hwi, mul_one]⟩
      calc a = (a * w i) * (w i)⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ hwi, mul_one]
        _ = v i * (w i)⁻¹ := by rw [← h]
    have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset F))
      (fun a : F ↦ v i - a * w i = 0)
    have hflt : (Finset.univ.filter fun a : F ↦ v i - a * w i = 0) = {v i * (w i)⁻¹} := by
      ext a; simp [hiff]
    rw [Finset.card_univ, hflt, Finset.card_singleton] at hpart
    have hsum : (∑ a : F, if v i - a * w i ≠ 0 then 1 else 0) =
        (Finset.univ.filter fun a : F ↦ v i - a * w i ≠ 0).card := by rw [Finset.card_filter]
    rw [hsum]; simp only [hwi, hvi, ne_eq, not_false_eq_true, ↓reduceIte, mul_one]; omega

private lemma sum_hammingNorm_sub_smul_add_eq {v w : ι → F} (hcov : CoversWord v w) :
    (∑ a : F, hammingNorm (v - a • w)) + hammingNorm w = Fintype.card F * hammingNorm v := by
  have hnorm (u : ι → F) : hammingNorm u = ∑ i : ι, if u i ≠ 0 then 1 else 0 := by
    rw [hammingNorm, Finset.card_filter]
  simp_rw [hnorm]; rw [Finset.sum_comm, ← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    simpa only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] using
      sum_sub_smul_coord_add_eq_card_mul hcov i

/-- **Ashikhmin–Barg minimal-codeword criterion (1998)**: if every nonzero codeword of `C` has
Hamming weight `≥ w₀` and `v ∈ C \ {0}` satisfies `(q - 1) * hammingNorm v < q * w₀`, then `v` is
a minimal codeword of `C`. -/
theorem isMinimalCodeword_of_mul_hammingNorm_lt {C : LinearCode F ι} {w₀ : ℕ} {v : ι → F}
    (hmin : ∀ x ∈ C, x ≠ 0 → w₀ ≤ hammingNorm x) (hv : v ∈ C) (hv0 : v ≠ 0)
    (hlt : (Fintype.card F - 1) * hammingNorm v < Fintype.card F * w₀) :
    IsMinimalCodeword C v := by
  refine isMinimalCodeword_iff_coversWord.mpr ⟨hv, hv0, fun w hw hw0 hcov ↦ ?_⟩
  by_contra hnot
  have hne_sub : ∀ a : F, a ≠ 0 → v - a • w ≠ 0 := fun a ha0 hsub ↦
    hnot ⟨a⁻¹, inv_ne_zero ha0, by rw [sub_eq_zero.mp hsub, inv_smul_smul₀ ha0]⟩
  have hid := sum_hammingNorm_sub_smul_add_eq hcov
  have hsplit : ∑ a : F, hammingNorm (v - a • w) =
      hammingNorm v + ∑ a ∈ (Finset.univ : Finset F).erase 0, hammingNorm (v - a • w) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F)), zero_smul, sub_zero]
  have herase_ge : (Fintype.card F - 1) * w₀ ≤
      ∑ a ∈ (Finset.univ : Finset F).erase 0, hammingNorm (v - a • w) := by
    have hcard : ((Finset.univ : Finset F).erase 0).card = Fintype.card F - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ (0 : F)), Finset.card_univ]
    rw [← hcard, ← smul_eq_mul]
    exact Finset.card_nsmul_le_sum _ _ _ fun a ha ↦
      hmin _ (C.sub_mem hv (C.smul_mem a hw)) (hne_sub a (Finset.mem_erase.mp ha).1)
  have hw_ge : w₀ ≤ hammingNorm w := hmin w hw hw0
  have hq : 1 ≤ Fintype.card F := Fintype.card_pos
  have hqw : (Fintype.card F - 1) * w₀ + w₀ = Fintype.card F * w₀ := by
    rw [Nat.sub_one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left w₀ hq)]
  have hqv : (Fintype.card F - 1) * hammingNorm v + hammingNorm v =
      Fintype.card F * hammingNorm v := by
    rw [Nat.sub_one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left (hammingNorm v) hq)]
  omega

/-- **Ashikhmin–Barg criterion from two-sided weight bounds**: if every nonzero codeword of `C`
has weight in `[w₀, wMax]` and `(q - 1) * wMax < q * w₀`, then `C.IsMinimalCode 1`. -/
theorem isMinimalCode_one_of_weight_bounds {C : LinearCode F ι} {w₀ wMax : ℕ}
    (hbounds : ∀ x ∈ C, x ≠ 0 → w₀ ≤ hammingNorm x ∧ hammingNorm x ≤ wMax)
    (hlt : (Fintype.card F - 1) * wMax < Fintype.card F * w₀) : C.IsMinimalCode 1 := by
  rw [isMinimalCode_one_iff_forall_isMinimalCodeword]
  exact fun v hv hv0 ↦ isMinimalCodeword_of_mul_hammingNorm_lt
    (fun x hx hx0 ↦ (hbounds x hx hx0).1) hv hv0
    ((Nat.mul_le_mul_left _ (hbounds v hv hv0).2).trans_lt hlt)

/-- **Ashikhmin–Barg criterion in division-free `hammingMaxWeight` / `hammingMinDist` form**. -/
theorem isMinimalCode_one_of_hammingMaxWeight_mul_lt {C : LinearCode F ι}
    (hlt : (Fintype.card F - 1) * (C : Set (ι → F)).hammingMaxWeight <
      Fintype.card F * (C : Set (ι → F)).hammingMinDist) : C.IsMinimalCode 1 :=
  isMinimalCode_one_of_card_mul_minDist_gt (by rwa [maxNonzeroWeight_eq_hammingMaxWeight])

/-- **Ashikhmin–Barg weight-ratio criterion in `ℚ`**: for `C ≠ ⊥`, if
`((|F| - 1 : ℚ) / |F|) < (d(C) : ℚ) / w_max(C)`, then `C.IsMinimalCode 1`. -/
theorem isMinimalCode_one_of_rat_div_gt {C : LinearCode F ι} (hC : C ≠ ⊥)
    (hratio : ((Fintype.card F - 1 : ℚ) / Fintype.card F) <
      ((C : Set (ι → F)).hammingMinDist : ℚ) / (C : Set (ι → F)).hammingMaxWeight) :
    C.IsMinimalCode 1 := by
  have hadd : C.toAddSubgroup ≠ ⊥ := fun h ↦ hC (Submodule.toAddSubgroup_injective h)
  have hw_pos_nat : 0 < (C : Set (ι → F)).hammingMaxWeight := by
    simpa only [Submodule.coe_toAddSubgroup] using
      (Set.hammingMaxWeight_addSubgroup_pos_iff (E := C.toAddSubgroup)).mpr hadd
  rw [div_lt_div_iff₀ (Nat.cast_pos.mpr Fintype.card_pos) (Nat.cast_pos.mpr hw_pos_nat)] at hratio
  have hcast : (((Fintype.card F - 1) * (C : Set (ι → F)).hammingMaxWeight : ℕ) : ℚ) <
      ((Fintype.card F * (C : Set (ι → F)).hammingMinDist : ℕ) : ℚ) := by
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub Fintype.card_pos, Nat.cast_one,
      mul_comm (Fintype.card F : ℚ)]
    exact hratio
  exact isMinimalCode_one_of_hammingMaxWeight_mul_lt (Nat.cast_lt.mp hcast)

end AshikhminBarg

section BinaryAshikhminBarg

variable {ι : Type*} [Fintype ι]

/-- Binary Ashikhmin–Barg criterion for an individual codeword (`hammingNorm v < 2 * w₀`). -/
theorem isMinimalCodeword_binary_of_lt_two_mul {C : LinearCode (ZMod 2) ι} {w₀ : ℕ}
    {v : ι → ZMod 2} (hmin : ∀ x ∈ C, x ≠ 0 → w₀ ≤ hammingNorm x)
    (hv : v ∈ C) (hv0 : v ≠ 0) (hlt : hammingNorm v < 2 * w₀) : IsMinimalCodeword C v :=
  isMinimalCodeword_of_mul_hammingNorm_lt hmin hv hv0 (by simpa [ZMod.card] using hlt)

/-- Binary Ashikhmin–Barg criterion from two-sided weight bounds (`wMax < 2 * w₀`). -/
theorem isMinimalCode_one_binary_of_lt_two_mul {C : LinearCode (ZMod 2) ι} {w₀ wMax : ℕ}
    (hbounds : ∀ x ∈ C, x ≠ 0 → w₀ ≤ hammingNorm x ∧ hammingNorm x ≤ wMax)
    (hlt : wMax < 2 * w₀) : C.IsMinimalCode 1 :=
  isMinimalCode_one_of_weight_bounds hbounds (by simpa [ZMod.card] using hlt)

/-- Binary Ashikhmin–Barg criterion (`hammingMaxWeight < 2 * hammingMinDist`). -/
theorem isMinimalCode_one_binary_of_hammingMaxWeight_lt_two_mul {C : LinearCode (ZMod 2) ι}
    (hlt : (C : Set (ι → ZMod 2)).hammingMaxWeight <
      2 * (C : Set (ι → ZMod 2)).hammingMinDist) : C.IsMinimalCode 1 :=
  isMinimalCode_one_of_hammingMaxWeight_mul_lt (by simpa [ZMod.card] using hlt)

/-- Binary Ashikhmin–Barg criterion (`maxNonzeroWeight < 2 * hammingMinDist`). -/
theorem isMinimalCode_one_binary_of_maxNonzeroWeight_lt_two_mul {C : LinearCode (ZMod 2) ι}
    (hlt : maxNonzeroWeight C < 2 * (C : Set (ι → ZMod 2)).hammingMinDist) : C.IsMinimalCode 1 :=
  isMinimalCode_one_of_card_mul_minDist_gt (by simpa [ZMod.card] using hlt)

end BinaryAshikhminBarg

/-! ### Distance optimality, Griesmer codes, and equidistant codes -/

section DistanceOptimalDef

variable {F ι : Type*} [Field F] [DecidableEq F] [Fintype ι]

/-- A linear code `C : LinearCode F ι` is *distance-optimal* if no linear code of block length
`Fintype.card ι` and dimension `Module.finrank F C` over `F` has minimum nonzero weight at least
`(C : Set (ι → F)).hammingMinDist + 1`. -/
def IsDistanceOptimal (C : LinearCode F ι) : Prop :=
  ¬ HasLinearCodeParams F (Fintype.card ι) (Module.finrank F C)
      ((C : Set (ι → F)).hammingMinDist + 1)

theorem isDistanceOptimal_def (C : LinearCode F ι) :
    C.IsDistanceOptimal =
      ¬ HasLinearCodeParams F (Fintype.card ι) (Module.finrank F C)
          ((C : Set (ι → F)).hammingMinDist + 1) := (rfl)

@[simp, grind =] theorem isDistanceOptimal_iff {C : LinearCode F ι} :
    C.IsDistanceOptimal ↔
      ¬ HasLinearCodeParams F (Fintype.card ι) (Module.finrank F C)
          ((C : Set (ι → F)).hammingMinDist + 1) := by rfl

end DistanceOptimalDef

section GriesmerOptimality

variable {F ι : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype ι]

/-- **Griesmer criterion for distance optimality**: if
`Fintype.card ι < griesmerBound |F| (finrank F C) (d(C) + 1)`, then `C` is distance-optimal. -/
theorem IsDistanceOptimal.of_lt_griesmerBound_succ {C : LinearCode F ι}
    (hlt : Fintype.card ι <
      griesmerBound (Fintype.card F) (Module.finrank F C)
        ((C : Set (ι → F)).hammingMinDist + 1)) : C.IsDistanceOptimal := by
  rw [isDistanceOptimal_iff]; intro hparams
  have hk : 1 ≤ Module.finrank F C := by
    by_contra hk0; have hzero : Module.finrank F C = 0 := by omega
    rw [hzero, griesmerBound_zero_middle] at hlt; exact Nat.not_lt_zero _ hlt
  have hle1 := griesmerBound_le_minLinearCodeLength (F := F)
    (d := (C : Set (ι → F)).hammingMinDist + 1) hk
  have hle2 := minLinearCodeLength_le_of_exists hparams
  omega

/-- **Every Griesmer code is distance-optimal**. -/
theorem IsGriesmerCode.isDistanceOptimal {C : LinearCode F ι}
    (hG : C.IsGriesmerCode) : C.IsDistanceOptimal := by
  apply IsDistanceOptimal.of_lt_griesmerBound_succ; rw [hG.card_eq]
  have hk_pos : 1 ≤ Module.finrank F C := by
    by_contra hk0; exact hG.ne_bot (Submodule.finrank_eq_zero.mp (by omega))
  obtain ⟨k', hk'⟩ := Nat.exists_eq_add_of_le' hk_pos
  rw [hk', griesmerBound_succ Fintype.card_pos, griesmerBound_succ Fintype.card_pos]
  have hceil : ((C : Set (ι → F)).hammingMinDist + Fintype.card F - 1) / Fintype.card F ≤
      ((C : Set (ι → F)).hammingMinDist + 1 + Fintype.card F - 1) / Fintype.card F :=
    Nat.div_le_div_right (by omega)
  have hmono := griesmerBound_mono_right hceil (Fintype.card F) k'
  omega

end GriesmerOptimality

section EquidistantOptimality

private lemma card_finsetCoordSupport_replicatedSimplexCode {F : Type*} [Field F] {r m : ℕ}
    (z : ℕ) [Fintype (Projectivization F (Fin r → F))] :
    (replicatedSimplexCode F (Fin r → F) m z).finsetCoordSupport.card =
      Fintype.card (Projectivization F (Fin r → F)) * m := by
  classical
  have hsupp : (replicatedSimplexCode F (Fin r → F) m z).finsetCoordSupport =
      Finset.univ.image (fun p : Projectivization F (Fin r → F) × Fin m ↦ Sum.inl p) := by
    ext x; rw [Submodule.mem_finsetCoordSupport_iff, Finset.mem_image]
    rcases x with ⟨p, j⟩ | l
    · simp only [Finset.mem_univ, true_and, Sum.inl.injEq, exists_eq, iff_true]
      have hne_dual : ¬ ∀ φ : Module.Dual F (Fin r → F), φ p.rep = 0 := fun hall ↦
        p.rep_ne_zero ((Module.forall_dual_apply_eq_zero_iff F p.rep).mp hall)
      push Not at hne_dual; obtain ⟨φ, hφ⟩ := hne_dual
      exact ⟨replicatedSimplexEvalLinearMap F (Fin r → F) m z φ,
        (mem_replicatedSimplexCode F (Fin r → F)).mpr ⟨φ, rfl⟩,
        by simpa only [replicatedSimplexEvalLinearMap_apply_inl] using hφ⟩
    · simp only [Finset.mem_univ, true_and, reduceCtorEq, exists_false, iff_false]
      rintro ⟨w, hw, hwl⟩; obtain ⟨φ, rfl⟩ := (mem_replicatedSimplexCode F (Fin r → F)).mp hw
      exact hwl (replicatedSimplexEvalLinearMap_apply_inr F (Fin r → F) m z φ l)
  rw [hsupp, Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin]

private lemma card_finsetCoordSupport_eq_of_isMonomialEquivalent {F ι κ : Type*} [Field F]
    [Fintype ι] [Fintype κ] {C : LinearCode F ι} {D : LinearCode F κ}
    (h : IsMonomialEquivalent C D) :
    C.finsetCoordSupport.card = D.finsetCoordSupport.card := by
  obtain ⟨u, e, rfl⟩ := isMonomialEquivalent_iff.mp h
  refine Finset.card_bij (fun i _ ↦ e i) ?_ (fun _ _ _ _ he ↦ e.injective he) ?_
  · intro i hi; obtain ⟨x, hx, hxi⟩ := Submodule.mem_finsetCoordSupport_iff.mp hi
    refine Submodule.mem_finsetCoordSupport_iff.mpr ⟨monomialEquiv u e x,
      Submodule.mem_map_of_mem hx, ?_⟩
    rw [monomialEquiv_apply, Equiv.symm_apply_apply]; exact mul_ne_zero (u i).ne_zero hxi
  · intro j hj; obtain ⟨_, ⟨x, hx, rfl⟩, hyj⟩ := Submodule.mem_finsetCoordSupport_iff.mp hj
    rw [LinearEquiv.coe_toLinearMap, monomialEquiv_apply] at hyj
    exact ⟨e.symm j, Submodule.mem_finsetCoordSupport_iff.mpr
      ⟨x, hx, right_ne_zero_of_mul hyj⟩, e.apply_symm_apply j⟩

private lemma griesmerBound_mul_pow_eq_and_add_one {F : Type*} [Field F] [Fintype F] {r m : ℕ}
    (hr : 1 ≤ r) [Fintype (Projectivization F (Fin r → F))] :
    griesmerBound (Fintype.card F) r (m * Fintype.card F ^ (r - 1)) =
        Fintype.card (Projectivization F (Fin r → F)) * m ∧
      griesmerBound (Fintype.card F) r (m * Fintype.card F ^ (r - 1) + 1) =
        Fintype.card (Projectivization F (Fin r → F)) * m + r := by
  have hcard_P : Fintype.card (Projectivization F (Fin r → F)) =
      ∑ i ∈ Finset.range r, Fintype.card F ^ i := by
    rw [Fintype.card_eq_nat_card,
      Projectivization.card_of_finrank F (Fin r → F) (Module.finrank_fin_fun (R := F) (n := r)),
      Nat.card_eq_fintype_card]
  have hq : 0 < Fintype.card F := Fintype.card_pos
  have hpow_split (j : ℕ) (hj : j < r) :
      m * Fintype.card F ^ (r - 1) = Fintype.card F ^ j * (Fintype.card F ^ (r - 1 - j) * m) := by
    rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le (by omega), mul_comm]
  constructor
  · rw [hcard_P, Finset.sum_mul, griesmerBound_def]
    have hterm : ∀ j ∈ Finset.range r,
        (m * Fintype.card F ^ (r - 1) + Fintype.card F ^ j - 1) / Fintype.card F ^ j =
          Fintype.card F ^ (r - 1 - j) * m := fun j hj ↦ by
      have hpos_j : 0 < Fintype.card F ^ j := pow_pos hq j
      rw [hpow_split j (Finset.mem_range.mp hj), Nat.add_sub_assoc hpos_j, Nat.mul_add_div hpos_j,
        Nat.div_eq_of_lt (by omega : Fintype.card F ^ j - 1 < Fintype.card F ^ j), add_zero]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_range_reflect (fun i ↦ Fintype.card F ^ i * m) r]
  · rw [hcard_P, Finset.sum_mul, griesmerBound_def]
    have hterm : ∀ j ∈ Finset.range r,
        (m * Fintype.card F ^ (r - 1) + 1 + Fintype.card F ^ j - 1) / Fintype.card F ^ j =
          Fintype.card F ^ (r - 1 - j) * m + 1 := fun j hj ↦ by
      have hpos_j : 0 < Fintype.card F ^ j := pow_pos hq j
      have hnum : m * Fintype.card F ^ (r - 1) + 1 + Fintype.card F ^ j - 1 =
          Fintype.card F ^ j * (Fintype.card F ^ (r - 1 - j) * m + 1) := by
        have h1 := hpow_split j (Finset.mem_range.mp hj)
        have h2 : Fintype.card F ^ j * (Fintype.card F ^ (r - 1 - j) * m + 1) =
            Fintype.card F ^ j * (Fintype.card F ^ (r - 1 - j) * m) + Fintype.card F ^ j := by ring
        omega
      rw [hnum, Nat.mul_div_right _ hpos_j]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
      smul_eq_mul, mul_one, ← Finset.sum_range_reflect (fun i ↦ Fintype.card F ^ i * m) r]

private lemma bonisoli_coordSupport_params {F ι : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype ι] {C : LinearCode F ι} {d : ℕ} (hC : C ≠ ⊥) (heq : IsEquidistantCode C d) :
    1 ≤ Module.finrank F C ∧ (C : Set (ι → F)).hammingMinDist = d ∧
      griesmerBound (Fintype.card F) (Module.finrank F C) d = C.finsetCoordSupport.card ∧
      griesmerBound (Fintype.card F) (Module.finrank F C) (d + 1) =
        C.finsetCoordSupport.card + Module.finrank F C := by
  classical
  set r := Module.finrank F C
  have hr : 1 ≤ r := by by_contra hr0; exact hC (Submodule.finrank_eq_zero.mp (by omega))
  have hadd : C.toAddSubgroup ≠ ⊥ := fun h ↦ hC (Submodule.toAddSubgroup_injective h)
  obtain ⟨c, hc, hc0, _⟩ := Set.exists_hammingNorm_eq_hammingMinDist hadd
  have hd0 : d ≠ 0 := (isEquidistantCode_iff.mp heq c hc hc0) ▸ (hammingNorm_pos_iff.mpr hc0).ne'
  obtain ⟨m, _, z, hdw, hmon⟩ := heq.exists_isMonomialEquivalent_replicatedSimplexCode hr hd0
  let _ : Fintype (Projectivization F (Fin r → F)) := Fintype.ofFinite _
  have hsupp : C.finsetCoordSupport.card = Fintype.card (Projectivization F (Fin r → F)) * m := by
    rw [card_finsetCoordSupport_eq_of_isMonomialEquivalent hmon,
      card_finsetCoordSupport_replicatedSimplexCode z]
  obtain ⟨hg0, hg1⟩ := griesmerBound_mul_pow_eq_and_add_one (F := F) (m := m) hr
  exact ⟨hr, heq.hammingMinDist_eq hC, by rw [hdw, hg0, hsupp], by rw [hdw, hg1, hsupp]⟩

/-- **Every nonzero full-length equidistant linear code over a finite field is a Griesmer code**. -/
theorem isGriesmerCode_of_isEquidistantCode
    {F ι : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype ι]
    {C : LinearCode F ι} {d : ℕ} (hC : C ≠ ⊥) (heq : IsEquidistantCode C d)
    (hfull : C.IsFullLength) : C.IsGriesmerCode := by
  obtain ⟨_, hd_eq, hg0, _⟩ := bonisoli_coordSupport_params hC heq
  have hsupp_univ : C.finsetCoordSupport = Finset.univ := by
    ext i; simp only [Submodule.mem_finsetCoordSupport_iff, Finset.mem_univ, iff_true]
    exact isFullLength_iff.mp hfull i
  rw [isGriesmerCode_iff]
  exact ⟨hC, by rw [hd_eq, hg0, hsupp_univ, Finset.card_univ]⟩

/-- **Distance optimality of equidistant codes with fewer than `k` all-zero coordinates**:
if `C ≠ ⊥`, `IsEquidistantCode C d`, and `Fintype.card ι - C.finsetCoordSupport.card <
Module.finrank F C`, then `C` is distance-optimal. -/
theorem isDistanceOptimal_of_isEquidistantCode_of_card_sub_lt
    {F ι : Type*} [Field F] [Finite F] [DecidableEq F] [Fintype ι]
    {C : LinearCode F ι} {d : ℕ} (hC : C ≠ ⊥) (heq : IsEquidistantCode C d)
    (hz : Fintype.card ι - C.finsetCoordSupport.card < Module.finrank F C) :
    C.IsDistanceOptimal := by
  let _ : Fintype F := Fintype.ofFinite F
  obtain ⟨_, hd_eq, _, hg1⟩ := bonisoli_coordSupport_params hC heq
  have hle_univ : C.finsetCoordSupport.card ≤ Fintype.card ι := Finset.card_le_univ _
  apply IsDistanceOptimal.of_lt_griesmerBound_succ
  rw [hd_eq, hg1]; omega

/-- **Every nonzero full-length equidistant linear code over a finite field is distance-optimal**:
in particular, every nonzero full-length binary $1$-weight linear code (`F = ZMod 2`) is
distance-optimal. -/
theorem isDistanceOptimal_of_isEquidistantCode
    {F ι : Type*} [Field F] [Finite F] [DecidableEq F] [Fintype ι]
    {C : LinearCode F ι} {d : ℕ} (hC : C ≠ ⊥) (heq : IsEquidistantCode C d)
    (hfull : C.IsFullLength) : C.IsDistanceOptimal := by
  let _ : Fintype F := Fintype.ofFinite F
  exact (isGriesmerCode_of_isEquidistantCode hC heq hfull).isDistanceOptimal

end EquidistantOptimality

end TauCeti.LinearCode

/-! ### Non-vacuity and sharpness witnesses -/

namespace Coding

open TauCeti.LinearCode

private lemma zmod_two_eq_one_of_ne_zero {a : ZMod 2} (ha : a ≠ 0) : a = 1 := by
  fin_cases a; · exact absurd rfl ha
  rfl

private lemma mem_span_pair_zmod_two_iff {ι : Type*} (u v x : ι → ZMod 2) :
    x ∈ Submodule.span (ZMod 2) ({u, v} : Set (ι → ZMod 2)) ↔
      ∃ a b : ZMod 2, a • u + b • v = x := by
  rw [Set.insert_eq, Submodule.span_union, Submodule.mem_sup]
  simp only [Submodule.mem_span_singleton, exists_exists_eq_and]

private lemma span_pair_ne_bot_and_minDist {n w₀ : ℕ} {u v : Fin n → ZMod 2} (hu0 : u ≠ 0)
    (hu_wt : hammingNorm u = w₀)
    (hge : ∀ a b : ZMod 2, a • u + b • v ≠ 0 → w₀ ≤ hammingNorm (a • u + b • v)) :
    Submodule.span (ZMod 2) ({u, v} : Set (Fin n → ZMod 2)) ≠ ⊥ ∧
      (Submodule.span (ZMod 2) ({u, v} : Set (Fin n → ZMod 2)) :
        Set (Fin n → ZMod 2)).hammingMinDist = w₀ := by
  set S := Submodule.span (ZMod 2) ({u, v} : Set (Fin n → ZMod 2))
  have huS : u ∈ S := Submodule.subset_span (Set.mem_insert u {v})
  have hne : S ≠ ⊥ := fun hbot ↦ hu0 (by rw [hbot, Submodule.mem_bot] at huS; exact huS)
  have hadd : S.toAddSubgroup ≠ ⊥ := fun h ↦ hne (Submodule.toAddSubgroup_injective h)
  refine ⟨hne, le_antisymm ((Set.hammingMinDist_le_hammingNorm S.zero_mem huS hu0).trans_eq hu_wt)
    ?_⟩
  rw [← Submodule.coe_toAddSubgroup, Set.le_hammingMinDist_iff_hammingNorm hadd]
  intro x hx hx0
  rcases (mem_span_pair_zmod_two_iff u v x).mp hx with ⟨a, b, rfl⟩
  exact hge a b hx0

/-- **Positive Ashikhmin–Barg witness**: the `[3, 2, 2]_2` binary single-parity-check code on
`Fin 3 → ZMod 2` has `hammingMinDist = 2` and `hammingMaxWeight = 2 < 2 * 2`, hence is
$1$-minimal. -/
theorem isMinimalCode_one_singleParityCheckCode_fin_three :
    singleParityCheckCode (ZMod 2) (Fin 3) ≠ ⊥ ∧
      (singleParityCheckCode (ZMod 2) (Fin 3) : Set (Fin 3 → ZMod 2)).hammingMinDist = 2 ∧
      (singleParityCheckCode (ZMod 2) (Fin 3) : Set (Fin 3 → ZMod 2)).hammingMaxWeight = 2 ∧
      IsMinimalCode (singleParityCheckCode (ZMod 2) (Fin 3)) 1 := by
  let C : LinearCode (ZMod 2) (Fin 3) := singleParityCheckCode (ZMod 2) (Fin 3)
  have hc0 : (![1, 1, 0] : Fin 3 → ZMod 2) ∈ C := by rw [mem_singleParityCheckCode]; decide
  have hc0_ne : (![1, 1, 0] : Fin 3 → ZMod 2) ≠ 0 := by decide
  have hC_ne : C ≠ ⊥ := fun hbot ↦ hc0_ne (by rw [hbot, Submodule.mem_bot] at hc0; exact hc0)
  have hwt_all : ∀ x ∈ C, x ≠ 0 → hammingNorm x = 2 := by
    intro x hx hx0; rw [mem_singleParityCheckCode] at hx; revert hx hx0 x; decide
  have hadd : C.toAddSubgroup ≠ ⊥ := fun h ↦ hC_ne (Submodule.toAddSubgroup_injective h)
  have hd : (C : Set (Fin 3 → ZMod 2)).hammingMinDist = 2 := by
    obtain ⟨x, hx, hx0, hmin⟩ := Set.exists_hammingNorm_eq_hammingMinDist hadd
    rw [Submodule.coe_toAddSubgroup] at hmin; exact hmin.symm.trans (hwt_all x hx hx0)
  have hmax : (C : Set (Fin 3 → ZMod 2)).hammingMaxWeight = 2 := by
    obtain ⟨x, hx, hx0, hm⟩ := Set.exists_hammingNorm_eq_hammingMaxWeight ⟨_, hc0, hc0_ne⟩
    exact hm.symm.trans (hwt_all x hx hx0)
  refine ⟨hC_ne, hd, hmax, isMinimalCode_one_binary_of_hammingMaxWeight_lt_two_mul ?_⟩
  change (C : Set (Fin 3 → ZMod 2)).hammingMaxWeight < 2 * (C : Set (Fin 3 → ZMod 2)).hammingMinDist
  rw [hd, hmax]; omega

/-- The `[4, 2, 2]_2` binary linear code spanned by `![1, 1, 0, 0]` and `![1, 1, 1, 1]`, sitting
at the exact Ashikhmin–Barg boundary `hammingMinDist / hammingMaxWeight = 2 / 4 = 1 / 2`. -/
def ashikhminBargSharpnessCode : LinearCode (ZMod 2) (Fin 4) :=
  Submodule.span (ZMod 2) {![1, 1, 0, 0], ![1, 1, 1, 1]}

theorem ashikhminBargSharpnessCode_def :
    ashikhminBargSharpnessCode = Submodule.span (ZMod 2) {![1, 1, 0, 0], ![1, 1, 1, 1]} := (rfl)

/-- **Sharpness of the strict inequality in the Ashikhmin–Barg criterion**:
`ashikhminBargSharpnessCode` is nonzero with `hammingMinDist = 2` and `hammingMaxWeight = 4`
(`d / w_max = 1 / 2`), yet is NOT $1$-minimal because `![1, 1, 1, 1]` covers `![1, 1, 0, 0]`. -/
theorem not_isMinimalCode_one_ashikhminBargSharpnessCode :
    ashikhminBargSharpnessCode ≠ ⊥ ∧
      (ashikhminBargSharpnessCode : Set (Fin 4 → ZMod 2)).hammingMinDist = 2 ∧
      (ashikhminBargSharpnessCode : Set (Fin 4 → ZMod 2)).hammingMaxWeight = 4 ∧
      ¬ IsMinimalCode ashikhminBargSharpnessCode 1 := by
  let u : Fin 4 → ZMod 2 := ![1, 1, 0, 0]
  let v : Fin 4 → ZMod 2 := ![1, 1, 1, 1]
  obtain ⟨hC_ne, hd⟩ : ashikhminBargSharpnessCode ≠ ⊥ ∧
      (ashikhminBargSharpnessCode : Set (Fin 4 → ZMod 2)).hammingMinDist = 2 := by
    rw [ashikhminBargSharpnessCode_def]
    exact span_pair_ne_bot_and_minDist (by decide) (by decide) (by decide)
  have huC : u ∈ ashikhminBargSharpnessCode := by
    rw [ashikhminBargSharpnessCode_def]; exact Submodule.subset_span (Set.mem_insert u {v})
  have hvC : v ∈ ashikhminBargSharpnessCode := by
    rw [ashikhminBargSharpnessCode_def]; exact Submodule.subset_span (by simp [v])
  have hmax : (ashikhminBargSharpnessCode : Set (Fin 4 → ZMod 2)).hammingMaxWeight = 4 := by
    refine le_antisymm (Set.hammingMaxWeight_le_iff.mpr fun x hx hx0 ↦ ?_)
      ((by decide : 4 = hammingNorm v).trans_le
        (Set.hammingNorm_le_hammingMaxWeight hvC (by decide)))
    rw [ashikhminBargSharpnessCode_def] at hx
    rcases (mem_span_pair_zmod_two_iff u v x).mp hx with ⟨a, b, rfl⟩
    clear hx; revert hx0 a b; decide
  refine ⟨hC_ne, hd, hmax, fun hmin ↦ ?_⟩
  rw [isMinimalCode_one_binary_iff] at hmin
  have hcov : CoversWord v u := by
    rw [coversWord_iff]; intro i _; rw [mem_wordSupport]; fin_cases i <;> decide
  exact (by decide : u ≠ v) (hmin hvC (by decide) huC (by decide) hcov)

/-- The `[4, 2, 2]_2` binary linear code spanned by `![1, 1, 0, 0]` and `![0, 0, 1, 1]`. -/
def distanceOptimalNonGriesmerCode : LinearCode (ZMod 2) (Fin 4) :=
  Submodule.span (ZMod 2) {![1, 1, 0, 0], ![0, 0, 1, 1]}

theorem distanceOptimalNonGriesmerCode_def :
    distanceOptimalNonGriesmerCode = Submodule.span (ZMod 2) {![1, 1, 0, 0], ![0, 0, 1, 1]} := (rfl)

/-- **Distance-optimal codes need not be Griesmer codes**: `distanceOptimalNonGriesmerCode` is a
`[4, 2, 2]_2` code satisfying `griesmerBound 2 2 2 = 3 < 4 < 5 = griesmerBound 2 2 3`, hence is
distance-optimal yet not a Griesmer code. -/
theorem isDistanceOptimal_and_not_isGriesmerCode_fin_four :
    Module.finrank (ZMod 2) distanceOptimalNonGriesmerCode = 2 ∧
      (distanceOptimalNonGriesmerCode : Set (Fin 4 → ZMod 2)).hammingMinDist = 2 ∧
      IsDistanceOptimal distanceOptimalNonGriesmerCode ∧
      ¬ IsGriesmerCode distanceOptimalNonGriesmerCode := by
  let u : Fin 4 → ZMod 2 := ![1, 1, 0, 0]
  let v : Fin 4 → ZMod 2 := ![0, 0, 1, 1]
  have hd : (distanceOptimalNonGriesmerCode : Set (Fin 4 → ZMod 2)).hammingMinDist = 2 := by
    rw [distanceOptimalNonGriesmerCode_def]
    exact (span_pair_ne_bot_and_minDist (by decide) (by decide) (by decide)).2
  have hli : LinearIndependent (ZMod 2) ![u, v] := by
    rw [Fintype.linearIndependent_iff]; intro g hg i
    fin_cases i <;> [simpa [u, v, Fin.sum_univ_two] using congrFun hg 0;
      simpa [u, v, Fin.sum_univ_two] using congrFun hg 2]
  have hspan_range :
      distanceOptimalNonGriesmerCode = Submodule.span (ZMod 2) (Set.range ![u, v]) := by
    rw [distanceOptimalNonGriesmerCode_def]; congr 1; ext x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range, Fin.exists_fin_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    exact ⟨fun h ↦ h.elim (fun h1 ↦ Or.inl h1.symm) (fun h2 ↦ Or.inr h2.symm),
      fun h ↦ h.elim (fun h1 ↦ Or.inl h1.symm) (fun h2 ↦ Or.inr h2.symm)⟩
  have hdim : Module.finrank (ZMod 2) distanceOptimalNonGriesmerCode = 2 := by
    rw [hspan_range, finrank_span_eq_card hli, Fintype.card_fin]
  have hg2 : griesmerBound 2 2 2 = 3 := by simp [griesmerBound_def, Finset.sum_range_succ]
  have hg3 : griesmerBound 2 2 3 = 5 := by simp [griesmerBound_def, Finset.sum_range_succ]
  refine ⟨hdim, hd, IsDistanceOptimal.of_lt_griesmerBound_succ ?_, ?_⟩
  · rw [ZMod.card, hdim, hd, hg3, Fintype.card_fin]; omega
  · rw [isGriesmerCode_iff]; rintro ⟨_, hcard⟩
    rw [ZMod.card, hdim, hd, hg2, Fintype.card_fin] at hcard; omega

/-- The `[3, 1, 2]_2` zero-padded binary equidistant code `Submodule.span (ZMod 2) {![1, 1, 0]}`. -/
def paddedEquidistantCodeFinThree : LinearCode (ZMod 2) (Fin 3) :=
  Submodule.span (ZMod 2) {![1, 1, 0]}

theorem paddedEquidistantCodeFinThree_def :
    paddedEquidistantCodeFinThree = Submodule.span (ZMod 2) {![1, 1, 0]} := (rfl)

/-- **Sharpness of the zero-coordinate bound for equidistant codes**:
`paddedEquidistantCodeFinThree` is nonzero and equidistant of weight `2`, yet is neither
full-length nor distance-optimal (`repetitionCode (ZMod 2) (Fin 3)` has `[3, 1, 3]_2`). -/
theorem not_isDistanceOptimal_paddedEquidistantCodeFinThree :
    paddedEquidistantCodeFinThree ≠ ⊥ ∧
      IsEquidistantCode paddedEquidistantCodeFinThree 2 ∧
      ¬ IsFullLength paddedEquidistantCodeFinThree ∧
      ¬ IsDistanceOptimal paddedEquidistantCodeFinThree := by
  let u : Fin 3 → ZMod 2 := ![1, 1, 0]
  have huC : u ∈ paddedEquidistantCodeFinThree := by
    rw [paddedEquidistantCodeFinThree_def]; exact Submodule.subset_span (Set.mem_singleton u)
  have hu0 : u ≠ 0 := by decide
  have hC_ne : paddedEquidistantCodeFinThree ≠ ⊥ := fun hbot ↦
    hu0 (by rw [hbot, Submodule.mem_bot] at huC; exact huC)
  have heq : IsEquidistantCode paddedEquidistantCodeFinThree 2 := by
    rw [isEquidistantCode_iff]; intro c hc hc0; rw [paddedEquidistantCodeFinThree_def] at hc
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hc
    have ha0 : a ≠ 0 := fun h0 ↦ hc0 (by simp [h0])
    rw [zmod_two_eq_one_of_ne_zero ha0, one_smul]; decide
  have hnot_full : ¬ IsFullLength paddedEquidistantCodeFinThree := by
    rw [isFullLength_iff]; intro hfull; obtain ⟨c, hc, hc2⟩ := hfull 2
    rw [paddedEquidistantCodeFinThree_def] at hc
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hc; exact hc2 (by fin_cases a <;> decide)
  have hdim : Module.finrank (ZMod 2) paddedEquidistantCodeFinThree = 1 := by
    rw [paddedEquidistantCodeFinThree_def]; exact finrank_span_singleton hu0
  have hd : (paddedEquidistantCodeFinThree : Set (Fin 3 → ZMod 2)).hammingMinDist = 2 :=
    heq.hammingMinDist_eq hC_ne
  refine ⟨hC_ne, heq, hnot_full, ?_⟩
  rw [isDistanceOptimal_iff, not_not, Fintype.card_fin, hdim, hd, hasLinearCodeParams_iff]
  refine ⟨repetitionCode (ZMod 2) (Fin 3), ?_, fun c hc hc0 ↦ ?_⟩
  · have hrep_span : repetitionCode (ZMod 2) (Fin 3) =
        Submodule.span (ZMod 2) {Function.const (Fin 3) (1 : ZMod 2)} := by
      ext x; rw [mem_repetitionCode, Submodule.mem_span_singleton]
      exact ⟨fun ⟨a, ha⟩ ↦ ⟨a, by rw [← ha]; ext i; simp⟩,
        fun ⟨a, ha⟩ ↦ ⟨a, by rw [← ha]; ext i; simp⟩⟩
    rw [hrep_span, finrank_span_singleton (by decide : Function.const (Fin 3) (1 : ZMod 2) ≠ 0)]
  · have h1 := Set.hammingMinDist_le_hammingNorm (repetitionCode (ZMod 2) (Fin 3)).zero_mem hc hc0
    rwa [hammingMinDist_repetitionCode, Fintype.card_fin] at h1

end Coding
