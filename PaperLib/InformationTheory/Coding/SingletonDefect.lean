/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.Coding.SingletonBound
public import Mathlib.Algebra.Field.ZMod
public import TauCeti.InformationTheory.Coding.Weight.Enumerator

import TauCeti.InformationTheory.Coding.Duality

/-!
# Singleton Defect, Almost MDS and Near MDS Codes, and Weight Distributions

This module develops the Singleton defect of linear codes over arbitrary fields, the `A^s MDS`
(`HasSingletonDefect`), Almost MDS (`IsAlmostMDS`), and Near MDS (`IsNearMDS`) predicates, support
counting above dual minimum distance, the Faldum–Willems weight distribution formula, the
Dodunekov–Landgev near-MDS weight distribution formula, and concrete binary witnesses on `Fin 4`.
All results are proved under standard Lean axioms.

## Main definitions

* `InformationTheory.singletonDefect`: the Singleton defect
  `Fintype.card ι + 1 - Module.finrank F C - (C : Set (ι → F)).hammingMinDist`.
* `InformationTheory.HasSingletonDefect`: `A^s MDS` codes of defect `s` (`C ≠ ⊥` and
  `singletonDefect C = s`).
* `InformationTheory.IsAlmostMDS`: Almost MDS codes (Singleton defect `1`).
* `InformationTheory.IsNearMDS`: Near MDS codes (both `C` and `C.euclideanDual` are AMDS).
* `InformationTheory.binaryFourTwoTwoCode`: concrete `[4, 2, 2]_2` Euclidean self-dual Near MDS
  code on `Fin 4`.

## Main results

* `InformationTheory.singletonDefect_def`, `InformationTheory.hasSingletonDefect_def`,
  `InformationTheory.hasSingletonDefect_iff`, `InformationTheory.not_hasSingletonDefect_bot`,
  `InformationTheory.hasSingletonDefect_zero_iff_isMDS`: basic API for `A^s MDS` codes.
* `InformationTheory.isAlmostMDS_def`, `InformationTheory.isAlmostMDS_iff`,
  `InformationTheory.isAlmostMDS_iff_of_ne_bot`, `InformationTheory.not_isAlmostMDS_bot`,
  `InformationTheory.not_isAlmostMDS_top`, `InformationTheory.IsAlmostMDS.ne_bot`,
  `InformationTheory.IsAlmostMDS.ne_top`,
  `InformationTheory.IsAlmostMDS.finrank_add_hammingMinDist`,
  `InformationTheory.IsAlmostMDS.hammingMinDist_eq`, `InformationTheory.IsAlmostMDS.not_isMDS`:
  Almost MDS characterizations, distance formula, boundary rejections, and non-MDS property.
* `InformationTheory.isNearMDS_def`, `InformationTheory.IsNearMDS.isAlmostMDS`,
  `InformationTheory.IsNearMDS.isAlmostMDS_euclideanDual`,
  `InformationTheory.IsNearMDS.euclideanDual`, `InformationTheory.isNearMDS_euclideanDual_iff`,
  `InformationTheory.isNearMDS_iff`, `InformationTheory.IsNearMDS.finrank_pos`,
  `InformationTheory.IsNearMDS.finrank_lt_card`, `InformationTheory.IsNearMDS.hammingMinDist_eq`,
  `InformationTheory.IsNearMDS.hammingMinDist_euclideanDual_eq`: Near MDS characterizations and
  Euclidean duality symmetry.
* `InformationTheory.singletonDefect_eq_of_isMonomialEquivalent`,
  `InformationTheory.hasSingletonDefect_iff_of_isMonomialEquivalent`,
  `InformationTheory.isAlmostMDS_iff_of_isMonomialEquivalent`,
  `InformationTheory.isAlmostMDS_iff_of_isPermutationEquivalent`,
  `InformationTheory.isAlmostMDS_reindex_iff`,
  `InformationTheory.isNearMDS_iff_of_isMonomialEquivalent`,
  `InformationTheory.isNearMDS_iff_of_isPermutationEquivalent`: monomial and permutation invariance.
* `InformationTheory.surjective_restrict_of_card_lt_hammingMinDist_euclideanDual`,
  `InformationTheory.card_le_finrank_of_card_lt_hammingMinDist_euclideanDual`,
  `InformationTheory.finrank_inf_pi_bot_of_card_lt_hammingMinDist_euclideanDual`,
  `InformationTheory.finrank_shorten_compl_of_card_lt_hammingMinDist_euclideanDual`,
  `InformationTheory.natCard_zeroOn_of_card_lt_hammingMinDist_euclideanDual`: coordinate projection
  surjectivity and shortened subcode dimension and cardinality below dual minimum distance.
* `InformationTheory.hammingMinDist_euclideanDual_le_finrank_add_one`,
  `InformationTheory.hammingMinDist_euclideanDual_add_le_finrank_add`,
  `InformationTheory.finrank_add_sub_hammingMinDist_euclideanDual_add`,
  `InformationTheory.HasSingletonDefect.hammingMinDist_le_finrank_dual`,
  `InformationTheory.weightDistribution_card_sub_hammingMinDist_euclideanDual_add`,
  `InformationTheory.weightDistribution_eq_of_eq_on_Icc_of_card_eq`,
  `InformationTheory.weightDistribution_eq_of_eq_on_Icc`,
  `InformationTheory.weightDistribution_card_sub_dualMinDist_add_one`: Faldum–Willems weight
  distribution formula, exponent guards, uniqueness from middle weights, and `r = 1` specialization.
* `InformationTheory.IsNearMDS.weightDistribution_card_sub_finrank_add`,
  `InformationTheory.IsNearMDS.weightDistribution_card_sub_finrank_add_one`: Dodunekov–Landgev
  weight distribution formula for near-MDS codes and its `s = 1` specialization.
* `InformationTheory.binaryFourTwoTwoCode_def`, `InformationTheory.mem_binaryFourTwoTwoCode`,
  `InformationTheory.isSelfDual_binaryFourTwoTwoCode`,
  `InformationTheory.finrank_binaryFourTwoTwoCode`,
  `InformationTheory.hammingMinDist_binaryFourTwoTwoCode`,
  `InformationTheory.isNearMDS_binaryFourTwoTwoCode`,
  `InformationTheory.isAlmostMDS_binaryFourTwoTwoCode`,
  `InformationTheory.hasSingletonDefect_binaryFourTwoTwoCode`,
  `InformationTheory.not_isNearMDS_singleParityCheckCode_fin_four`: concrete `[4, 2, 2]_2` NMDS
  witness and `[4, 3, 2]_2` non-NMDS contrast.

## References

* A. Faldum and W. Willems, *Codes of small defect*, Des. Codes Cryptogr. 10 (1997), no. 3,
  341–350, `doi:10.1023/A:1008247720662`.
* M. A. de Boer, *Almost MDS codes*, Des. Codes Cryptogr. 9 (1996), 143–155,
  `doi:10.1007/BF00124590`.
* S. M. Dodunekov and I. N. Landgev, *On near-MDS codes*, J. Geom. 54 (1995), 30–43,
  `doi:10.1007/BF01222850`.
* W. C. Huffman and V. Pless, *Fundamentals of Error-Correcting Codes*, Cambridge University
  Press, 2003, `ISBN 978-0-521-78280-7`.
* F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*, North-Holland
  Mathematical Library, Vol. 16, 1977, `ISBN 0-444-85193-3`.
* Qianqian Yan, Junling Zhou, *Infinite Families of Linear Codes Supporting More t-Designs*,
  arXiv:2106.10903 (2021) (source licensed under CC BY 4.0).
-/

public section

open Finset TauCeti

namespace InformationTheory

/-! ### Singleton defect, `A^s MDS`, AMDS, and NMDS codes -/

section SingletonDefectDefs

variable {F ι : Type*} [Field F] [DecidableEq F] [Fintype ι]

/-- The **Singleton defect** of a linear code `C ≤ ι → F`: the gap
`Fintype.card ι + 1 - Module.finrank F C - (C : Set (ι → F)).hammingMinDist` in the linear
Singleton bound. -/
@[expose] noncomputable def singletonDefect (C : LinearCode F ι) : ℕ :=
  Fintype.card ι + 1 - Module.finrank F C - (C : Set (ι → F)).hammingMinDist

/-- Definitional expansion of `InformationTheory.singletonDefect`. -/
theorem singletonDefect_def (C : LinearCode F ι) :
    singletonDefect C =
      Fintype.card ι + 1 - Module.finrank F C - (C : Set (ι → F)).hammingMinDist := (rfl)

/-- A linear code `C ≤ ι → F` has **Singleton defect `s`** (is an `A^s \mathrm{MDS}` code) if it
is nonzero (`C ≠ ⊥`) and `singletonDefect C = s`. -/
@[expose] def HasSingletonDefect (C : LinearCode F ι) (s : ℕ) : Prop :=
  C ≠ ⊥ ∧ singletonDefect C = s

/-- Defining conjunction for `InformationTheory.HasSingletonDefect`. -/
theorem hasSingletonDefect_def (C : LinearCode F ι) (s : ℕ) :
    HasSingletonDefect C s ↔ C ≠ ⊥ ∧ singletonDefect C = s := Iff.rfl

/-- Characterization of `HasSingletonDefect C s` as `C ≠ ⊥` together with
`Module.finrank F C + (C : Set (ι → F)).hammingMinDist + s = Fintype.card ι + 1`. -/
@[grind =]
theorem hasSingletonDefect_iff {C : LinearCode F ι} {s : ℕ} :
    HasSingletonDefect C s ↔
      C ≠ ⊥ ∧
        Module.finrank F C + (C : Set (ι → F)).hammingMinDist + s = Fintype.card ι + 1 := by
  rw [hasSingletonDefect_def, singletonDefect_def]
  constructor
  · rintro ⟨hC, hs⟩
    have hub := finrank_add_hammingMinDist_le_card_add_one hC
    exact ⟨hC, by omega⟩
  · rintro ⟨hC, hs⟩
    exact ⟨hC, by omega⟩

/-- The zero code never has any Singleton defect. -/
theorem not_hasSingletonDefect_bot (s : ℕ) : ¬ HasSingletonDefect (⊥ : LinearCode F ι) s :=
  fun h ↦ h.1 rfl

/-- Having Singleton defect `0` is equivalent to being Maximum Distance Separable (`IsMDS`). -/
theorem hasSingletonDefect_zero_iff_isMDS (C : LinearCode F ι) :
    HasSingletonDefect C 0 ↔ IsMDS C := by
  rw [hasSingletonDefect_iff, isMDS_def]
  simp only [add_zero]

/-- A linear code `C ≤ ι → F` is **Almost Maximum Distance Separable** (`IsAlmostMDS`) if it has
Singleton defect `1`. -/
@[expose] def IsAlmostMDS (C : LinearCode F ι) : Prop :=
  HasSingletonDefect C 1

/-- Definitional expansion of `InformationTheory.IsAlmostMDS`. -/
theorem isAlmostMDS_def (C : LinearCode F ι) :
    IsAlmostMDS C ↔ HasSingletonDefect C 1 := Iff.rfl

/-- Characterization of `IsAlmostMDS C` as `C ≠ ⊥` together with
`Module.finrank F C + (C : Set (ι → F)).hammingMinDist = Fintype.card ι`. -/
@[grind =]
theorem isAlmostMDS_iff {C : LinearCode F ι} :
    IsAlmostMDS C ↔
      C ≠ ⊥ ∧ Module.finrank F C + (C : Set (ι → F)).hammingMinDist = Fintype.card ι := by
  rw [isAlmostMDS_def, hasSingletonDefect_iff]
  exact and_congr_right fun _ ↦ by omega

/-- For a nonzero linear code `C`, `IsAlmostMDS C` holds if and only if
`Module.finrank F C + (C : Set (ι → F)).hammingMinDist = Fintype.card ι`. -/
@[simp, grind =]
theorem isAlmostMDS_iff_of_ne_bot {C : LinearCode F ι} (hC : C ≠ ⊥) :
    IsAlmostMDS C ↔ Module.finrank F C + (C : Set (ι → F)).hammingMinDist = Fintype.card ι :=
  isAlmostMDS_iff.trans (and_iff_right hC)

/-- The zero code is never Almost MDS. -/
@[simp]
theorem not_isAlmostMDS_bot : ¬ IsAlmostMDS (⊥ : LinearCode F ι) :=
  not_hasSingletonDefect_bot 1

/-- The ambient word space is never Almost MDS. -/
@[simp]
theorem not_isAlmostMDS_top : ¬ IsAlmostMDS (⊤ : LinearCode F ι) := by
  intro h
  rcases isEmpty_or_nonempty ι with hι | hι
  · have hbot : (⊤ : LinearCode F ι) = ⊥ := Subsingleton.elim _ _
    exact not_isAlmostMDS_bot (hbot ▸ h)
  · have hsum := (isAlmostMDS_iff.mp h).2
    rw [finrank_top, Module.finrank_fintype_fun_eq_card, hammingMinDist_top] at hsum
    omega

/-- Every Almost MDS code is nonzero. -/
theorem IsAlmostMDS.ne_bot {C : LinearCode F ι} (h : IsAlmostMDS C) : C ≠ ⊥ :=
  (isAlmostMDS_iff.mp h).1

/-- Every Almost MDS code is a proper subcode of the ambient space. -/
theorem IsAlmostMDS.ne_top {C : LinearCode F ι} (h : IsAlmostMDS C) : C ≠ ⊤ := by
  rintro rfl
  exact not_isAlmostMDS_top h

/-- Every Almost MDS code satisfies `Module.finrank F C + d = Fintype.card ι`. -/
theorem IsAlmostMDS.finrank_add_hammingMinDist {C : LinearCode F ι} (h : IsAlmostMDS C) :
    Module.finrank F C + (C : Set (ι → F)).hammingMinDist = Fintype.card ι :=
  (isAlmostMDS_iff.mp h).2

/-- Exact minimum distance formula `Fintype.card ι - Module.finrank F C` for an Almost MDS code. -/
theorem IsAlmostMDS.hammingMinDist_eq {C : LinearCode F ι} (h : IsAlmostMDS C) :
    (C : Set (ι → F)).hammingMinDist = Fintype.card ι - Module.finrank F C := by
  have hle : Module.finrank F C ≤ Fintype.card ι := by
    simpa only [Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le C
  have hsum := h.finrank_add_hammingMinDist
  omega

/-- An Almost MDS code is never MDS. -/
theorem IsAlmostMDS.not_isMDS {C : LinearCode F ι} (h : IsAlmostMDS C) : ¬ IsMDS C := by
  intro hMDS
  have h1 := h.finrank_add_hammingMinDist
  have h2 := hMDS.finrank_add_hammingMinDist
  omega

/-- A linear code `C ≤ ι → F` is **Near Maximum Distance Separable** (`IsNearMDS`) if both `C` and
its Euclidean dual `C.euclideanDual` are Almost MDS. -/
@[expose] def IsNearMDS (C : LinearCode F ι) : Prop :=
  IsAlmostMDS C ∧ IsAlmostMDS C.euclideanDual

/-- Definitional expansion of `InformationTheory.IsNearMDS`. -/
theorem isNearMDS_def (C : LinearCode F ι) :
    IsNearMDS C ↔ IsAlmostMDS C ∧ IsAlmostMDS C.euclideanDual := Iff.rfl

/-- Every Near MDS code is Almost MDS. -/
theorem IsNearMDS.isAlmostMDS {C : LinearCode F ι} (h : IsNearMDS C) : IsAlmostMDS C := h.1

/-- The Euclidean dual of a Near MDS code is Almost MDS. -/
theorem IsNearMDS.isAlmostMDS_euclideanDual {C : LinearCode F ι} (h : IsNearMDS C) :
    IsAlmostMDS C.euclideanDual := h.2

/-- A linear code is Near MDS if and only if its Euclidean dual is Near MDS. -/
@[simp]
theorem isNearMDS_euclideanDual_iff (C : LinearCode F ι) :
    IsNearMDS C.euclideanDual ↔ IsNearMDS C := by
  rw [isNearMDS_def, isNearMDS_def, Submodule.euclideanDual_euclideanDual, and_comm]

/-- The Euclidean dual of a Near MDS code is Near MDS. -/
theorem IsNearMDS.euclideanDual {C : LinearCode F ι} (h : IsNearMDS C) :
    IsNearMDS C.euclideanDual :=
  (isNearMDS_euclideanDual_iff C).mpr h

/-- Equivalent parameter characterization of Near MDS codes: `0 < k < n`, `d = n - k`, and
`dDual = k`. -/
theorem isNearMDS_iff {C : LinearCode F ι} :
    IsNearMDS C ↔
      0 < Module.finrank F C ∧
        Module.finrank F C < Fintype.card ι ∧
        (C : Set (ι → F)).hammingMinDist = Fintype.card ι - Module.finrank F C ∧
        (C.euclideanDual : Set (ι → F)).hammingMinDist = Module.finrank F C := by
  have hle : Module.finrank F C ≤ Fintype.card ι := by
    simpa only [Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le C
  have hsum : Module.finrank F C + Module.finrank F C.euclideanDual = Fintype.card ι :=
    Submodule.finrank_add_finrank_euclideanDual C
  have hC_pos : C ≠ ⊥ ↔ 0 < Module.finrank F C :=
    (not_congr Submodule.finrank_eq_zero.symm).trans Nat.pos_iff_ne_zero.symm
  have hCp_pos : C.euclideanDual ≠ ⊥ ↔ 0 < Module.finrank F C.euclideanDual :=
    (not_congr Submodule.finrank_eq_zero.symm).trans Nat.pos_iff_ne_zero.symm
  rw [isNearMDS_def, isAlmostMDS_iff, isAlmostMDS_iff, hC_pos, hCp_pos]
  constructor
  · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
    exact ⟨h1, by omega, by omega, by omega⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨⟨h1, by omega⟩, ⟨by omega, by omega⟩⟩

/-- Every Near MDS code has positive dimension. -/
theorem IsNearMDS.finrank_pos {C : LinearCode F ι} (h : IsNearMDS C) :
    0 < Module.finrank F C :=
  (isNearMDS_iff.mp h).1

/-- Every Near MDS code has dimension strictly less than the block length. -/
theorem IsNearMDS.finrank_lt_card {C : LinearCode F ι} (h : IsNearMDS C) :
    Module.finrank F C < Fintype.card ι :=
  (isNearMDS_iff.mp h).2.1

/-- Exact minimum distance `Fintype.card ι - Module.finrank F C` for a Near MDS code. -/
theorem IsNearMDS.hammingMinDist_eq {C : LinearCode F ι} (h : IsNearMDS C) :
    (C : Set (ι → F)).hammingMinDist = Fintype.card ι - Module.finrank F C :=
  (isNearMDS_iff.mp h).2.2.1

/-- Exact dual minimum distance `Module.finrank F C` for a Near MDS code. -/
theorem IsNearMDS.hammingMinDist_euclideanDual_eq {C : LinearCode F ι} (h : IsNearMDS C) :
    (C.euclideanDual : Set (ι → F)).hammingMinDist = Module.finrank F C :=
  (isNearMDS_iff.mp h).2.2.2

end SingletonDefectDefs

section EquivalenceInvariance

variable {F ι κ : Type*} [Field F] [DecidableEq F] [Fintype ι] [Fintype κ]

/-- Monomial equivalence preserves the Singleton defect. -/
theorem singletonDefect_eq_of_isMonomialEquivalent
    {C : LinearCode F ι} {D : LinearCode F κ} (h : IsMonomialEquivalent C D) :
    singletonDefect C = singletonDefect D := by
  have hcard : Fintype.card ι = Fintype.card κ := by
    obtain ⟨_, e, _⟩ := isMonomialEquivalent_iff.mp h
    exact Fintype.card_congr e
  rw [singletonDefect_def, singletonDefect_def, h.finrank_eq, h.hammingMinDist_eq, hcard]

/-- Monomial equivalence preserves `HasSingletonDefect`. -/
theorem hasSingletonDefect_iff_of_isMonomialEquivalent
    {C : LinearCode F ι} {D : LinearCode F κ} (h : IsMonomialEquivalent C D) (s : ℕ) :
    HasSingletonDefect C s ↔ HasSingletonDefect D s := by
  have hne : C ≠ ⊥ ↔ D ≠ ⊥ := by
    obtain ⟨u, e, rfl⟩ := isMonomialEquivalent_iff.mp h
    simp [Submodule.map_eq_bot_iff]
  rw [hasSingletonDefect_def, hasSingletonDefect_def, hne,
    singletonDefect_eq_of_isMonomialEquivalent h]

/-- Monomial equivalence preserves `IsAlmostMDS`. -/
theorem isAlmostMDS_iff_of_isMonomialEquivalent
    {C : LinearCode F ι} {D : LinearCode F κ} (h : IsMonomialEquivalent C D) :
    IsAlmostMDS C ↔ IsAlmostMDS D :=
  hasSingletonDefect_iff_of_isMonomialEquivalent h 1

/-- Permutation equivalence preserves `IsAlmostMDS`. -/
theorem isAlmostMDS_iff_of_isPermutationEquivalent
    {C : LinearCode F ι} {D : LinearCode F κ} (h : IsPermutationEquivalent C D) :
    IsAlmostMDS C ↔ IsAlmostMDS D :=
  isAlmostMDS_iff_of_isMonomialEquivalent h.isMonomialEquivalent

/-- Reindexing coordinates preserves `IsAlmostMDS`. -/
@[simp]
theorem isAlmostMDS_reindex_iff (C : LinearCode F ι) (e : κ ≃ ι) :
    IsAlmostMDS (reindex C e) ↔ IsAlmostMDS C :=
  isAlmostMDS_iff_of_isPermutationEquivalent (isPermutationEquivalent_reindex C e)

/-- Monomial equivalence preserves `IsNearMDS`. -/
theorem isNearMDS_iff_of_isMonomialEquivalent
    {C : LinearCode F ι} {D : LinearCode F κ} (h : IsMonomialEquivalent C D) :
    IsNearMDS C ↔ IsNearMDS D :=
  and_congr (isAlmostMDS_iff_of_isMonomialEquivalent h)
    (isAlmostMDS_iff_of_isMonomialEquivalent h.euclideanDual)

/-- Permutation equivalence preserves `IsNearMDS`. -/
theorem isNearMDS_iff_of_isPermutationEquivalent
    {C : LinearCode F ι} {D : LinearCode F κ} (h : IsPermutationEquivalent C D) :
    IsNearMDS C ↔ IsNearMDS D :=
  isNearMDS_iff_of_isMonomialEquivalent h.isMonomialEquivalent

end EquivalenceInvariance

/-! ### Support containment and coordinate restriction above dual distance -/

section CoordinateRestriction

private noncomputable def finsetRestrictMap {F ι : Type*} [Field F]
    (C : LinearCode F ι) (S : Finset ι) : C →ₗ[F] (S → F) :=
  (LinearMap.funLeft F F (Subtype.val : S → ι)).domRestrict C

variable {F ι : Type*} [Field F] [DecidableEq F] [Fintype ι]

/-- For any coordinate subset `S` with `#S < (C.euclideanDual : Set (ι → F)).hammingMinDist` (when
`C.euclideanDual ≠ ⊥`), coordinate restriction `fun c : C ↦ fun i : S ↦ (c : ι → F) i` is
surjective onto `S → F`. -/
theorem surjective_restrict_of_card_lt_hammingMinDist_euclideanDual
    {C : LinearCode F ι} (hCperp : C.euclideanDual ≠ ⊥) {S : Finset ι}
    (hS : #S < (C.euclideanDual : Set (ι → F)).hammingMinDist) :
    Function.Surjective (fun c : C ↦ fun i : S ↦ (c : ι → F) i) := by
  classical
  let f : C →ₗ[F] (S → F) := finsetRestrictMap C S
  change Function.Surjective f
  rw [← LinearMap.range_eq_top]
  apply Submodule.euclideanDual_injective
  rw [Submodule.euclideanDual_top_eq_bot]
  refine (Submodule.eq_bot_iff _).mpr fun y hy ↦ ?_
  let yExt : ι → F := fun i ↦ if hi : i ∈ S then y ⟨i, hi⟩ else 0
  have hyExt_mem : yExt ∈ C.euclideanDual := by
    rw [Submodule.mem_euclideanDual]
    intro c hc
    have hdot : c ⬝ᵥ yExt = f ⟨c, hc⟩ ⬝ᵥ y := by
      simp only [dotProduct, yExt]
      rw [← sum_subset (subset_univ S) fun i _ hi ↦ by simp [hi], ← sum_coe_sort S]
      exact sum_congr rfl fun i _ ↦ by simp only [i.property, ↓reduceDIte]; rfl
    rw [hdot]
    exact Submodule.mem_euclideanDual.mp hy (f ⟨c, hc⟩) (LinearMap.mem_range_self f ⟨c, hc⟩)
  have hyExt_wt : hammingNorm yExt ≤ #S := by
    rw [hammingNorm]
    refine card_le_card fun i hi ↦ ?_
    simp only [mem_filter, mem_univ, true_and, yExt] at hi
    by_contra hiS
    simp [hiS] at hi
  have hyExt_zero : yExt = 0 := by
    by_contra hy0
    have hlb : (C.euclideanDual : Set (ι → F)).hammingMinDist ≤ hammingNorm yExt :=
      Set.hammingMinDist_le_hammingNorm C.euclideanDual.zero_mem hyExt_mem hy0
    have hpos : 0 < (C.euclideanDual : Set (ι → F)).hammingMinDist :=
      Set.hammingMinDist_pos_iff.mpr
        (Set.nontrivial_coe_sort.mp (Submodule.nontrivial_iff_ne_bot.mpr hCperp))
    omega
  ext i
  simpa [yExt, i.property] using congrFun hyExt_zero i.val

/-- Any coordinate subset `S` with `#S < (C.euclideanDual : Set (ι → F)).hammingMinDist` has
cardinality at most `Module.finrank F C`. -/
theorem card_le_finrank_of_card_lt_hammingMinDist_euclideanDual
    {C : LinearCode F ι} (hCperp : C.euclideanDual ≠ ⊥) {S : Finset ι}
    (hS : #S < (C.euclideanDual : Set (ι → F)).hammingMinDist) :
    #S ≤ Module.finrank F C := by
  have hsurj := surjective_restrict_of_card_lt_hammingMinDist_euclideanDual hCperp hS
  have hfin := LinearMap.finrank_le_finrank_of_surjective (f := finsetRestrictMap C S) hsurj
  simpa [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] using hfin

/-- When `#S < (C.euclideanDual : Set (ι → F)).hammingMinDist`, the subcode of codewords vanishing
on `S` has dimension `Module.finrank F C - #S`. -/
theorem finrank_inf_pi_bot_of_card_lt_hammingMinDist_euclideanDual
    {C : LinearCode F ι} (hCperp : C.euclideanDual ≠ ⊥) {S : Finset ι}
    (hS : #S < (C.euclideanDual : Set (ι → F)).hammingMinDist) :
    Module.finrank F ↥(C ⊓ Submodule.pi (S : Set ι) fun _ ↦ (⊥ : Submodule F F)) =
      Module.finrank F C - #S := by
  have hsurj := surjective_restrict_of_card_lt_hammingMinDist_euclideanDual hCperp hS
  let f : C →ₗ[F] (S → F) := finsetRestrictMap C S
  have hrn := f.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fintype_fun_eq_card,
    Fintype.card_coe] at hrn
  have hker : (LinearMap.ker f).map C.subtype =
      C ⊓ Submodule.pi (S : Set ι) fun _ ↦ (⊥ : Submodule F F) := by
    ext x
    simp only [Submodule.mem_map, LinearMap.mem_ker, Submodule.coe_subtype, Submodule.mem_inf,
      Submodule.mem_pi, mem_coe, Submodule.mem_bot, f]
    exact ⟨fun ⟨⟨y, hyC⟩, hyker, hxy⟩ ↦
        ⟨hxy ▸ hyC, fun i hi ↦ hxy ▸ congrFun hyker ⟨i, hi⟩⟩,
      fun ⟨hxC, hx0⟩ ↦ ⟨⟨x, hxC⟩, funext fun i ↦ hx0 i.val i.property, rfl⟩⟩
  rw [← hker, Submodule.finrank_map_subtype_eq]
  omega

/-- When `#S < (C.euclideanDual : Set (ι → F)).hammingMinDist`, shortening `C` to the complement
of `S` gives dimension `Module.finrank F C - #S`. -/
theorem finrank_shorten_compl_of_card_lt_hammingMinDist_euclideanDual
    {C : LinearCode F ι} (hCperp : C.euclideanDual ≠ ⊥) {S : Finset ι}
    (hS : #S < (C.euclideanDual : Set (ι → F)).hammingMinDist) :
    Module.finrank F (shorten C (S : Set ι)ᶜ) = Module.finrank F C - #S := by
  rw [finrank_shorten_eq, compl_compl]
  exact finrank_inf_pi_bot_of_card_lt_hammingMinDist_euclideanDual hCperp hS

/-- Over a finite field `F`, when `#S < (C.euclideanDual : Set (ι → F)).hammingMinDist`, the
number of codewords in `C` vanishing on `S` equals `Fintype.card F ^ (Module.finrank F C - #S)`. -/
theorem natCard_zeroOn_of_card_lt_hammingMinDist_euclideanDual
    [Fintype F] {C : LinearCode F ι} (hCperp : C.euclideanDual ≠ ⊥) {S : Finset ι}
    (hS : #S < (C.euclideanDual : Set (ι → F)).hammingMinDist) :
    Nat.card {x : ι → F // x ∈ C ∧ ∀ i ∈ S, x i = 0} =
      Fintype.card F ^ (Module.finrank F C - #S) := by
  let K : Submodule F (ι → F) := C ⊓ Submodule.pi (S : Set ι) fun _ ↦ (⊥ : Submodule F F)
  have heq : {x : ι → F // x ∈ C ∧ ∀ i ∈ S, x i = 0} ≃ K :=
    Equiv.subtypeEquivRight fun x ↦ by simp [K, Submodule.mem_inf, Submodule.mem_pi]
  rw [Nat.card_congr heq, Module.natCard_eq_pow_finrank (K := F) (V := K),
    Nat.card_eq_fintype_card, finrank_inf_pi_bot_of_card_lt_hammingMinDist_euclideanDual hCperp hS]

end CoordinateRestriction

/-! ### Faldum–Willems weight distribution formula -/

section FaldumWillems

section ExponentGuards

variable {F ι : Type*} [Field F] [DecidableEq F] [Fintype ι]

/-- For any code `C` with `C.euclideanDual ≠ ⊥`, the dual minimum distance satisfies
`dDual ≤ Module.finrank F C + 1`. -/
theorem hammingMinDist_euclideanDual_le_finrank_add_one
    {C : LinearCode F ι} (hCperp : C.euclideanDual ≠ ⊥) :
    (C.euclideanDual : Set (ι → F)).hammingMinDist ≤ Module.finrank F C + 1 := by
  have hsb := finrank_add_hammingMinDist_le_card_add_one hCperp
  have hsum := Submodule.finrank_add_finrank_euclideanDual C
  omega

/-- Exponent guard for the Faldum–Willems formula: whenever `C.euclideanDual ≠ ⊥` and `i < r`,
`(C.euclideanDual : Set (ι → F)).hammingMinDist + i ≤ Module.finrank F C + r`. -/
theorem hammingMinDist_euclideanDual_add_le_finrank_add
    {C : LinearCode F ι} (hCperp : C.euclideanDual ≠ ⊥) {r i : ℕ} (hi : i < r) :
    (C.euclideanDual : Set (ι → F)).hammingMinDist + i ≤ Module.finrank F C + r := by
  have hle := hammingMinDist_euclideanDual_le_finrank_add_one hCperp
  omega

/-- When `(C.euclideanDual : Set (ι → F)).hammingMinDist ≤ Module.finrank F C` and `i ≤ r`, the
Faldum–Willems exponent `(k + r) - (dDual + i)` simplifies to `k - dDual + r - i`. -/
theorem finrank_add_sub_hammingMinDist_euclideanDual_add
    {C : LinearCode F ι}
    (hle : (C.euclideanDual : Set (ι → F)).hammingMinDist ≤ Module.finrank F C)
    {r i : ℕ} (hi : i ≤ r) :
    (Module.finrank F C + r) - ((C.euclideanDual : Set (ι → F)).hammingMinDist + i) =
      Module.finrank F C - (C.euclideanDual : Set (ι → F)).hammingMinDist + r - i := by
  omega

/-- If `C.euclideanDual` has Singleton defect `sDual ≥ 1`, then
`(C.euclideanDual : Set (ι → F)).hammingMinDist ≤ Module.finrank F C`. -/
theorem HasSingletonDefect.hammingMinDist_le_finrank_dual
    {C : LinearCode F ι} {sDual : ℕ} (hdef : HasSingletonDefect C.euclideanDual sDual)
    (hs : 1 ≤ sDual) :
    (C.euclideanDual : Set (ι → F)).hammingMinDist ≤ Module.finrank F C := by
  have hsum := Submodule.finrank_add_finrank_euclideanDual C
  have heq := (hasSingletonDefect_iff.mp hdef).2
  omega

end ExponentGuards

private theorem sum_Icc_sum_Icc_comm (a b : ℕ) (g : ℕ → ℕ → ℤ) :
    ∑ u ∈ Icc a b, ∑ j ∈ Icc u b, g u j = ∑ j ∈ Icc a b, ∑ u ∈ Icc a j, g u j := by
  have h1 : ∑ u ∈ Icc a b, ∑ j ∈ Icc u b, g u j =
      ∑ u ∈ Icc a b, ∑ j ∈ Icc a b, if u ≤ j then g u j else 0 := sum_congr rfl fun u hu ↦ by
    have hau := (mem_Icc.mp hu).1; rw [← sum_filter]
    exact sum_congr (by ext j; simp only [mem_Icc, mem_filter]; omega) fun _ _ ↦ rfl
  have h2 : ∑ j ∈ Icc a b, ∑ u ∈ Icc a j, g u j =
      ∑ j ∈ Icc a b, ∑ u ∈ Icc a b, if u ≤ j then g u j else 0 := sum_congr rfl fun j hj ↦ by
    have hjb := (mem_Icc.mp hj).2; rw [← sum_filter]
    exact sum_congr (by ext u; simp only [mem_Icc, mem_filter]; omega) fun _ _ ↦ rfl
  rw [h1, h2, sum_comm]

private theorem binomial_inversion_upper {m B : ℕ} (hm : m ≤ B) (f : ℕ → ℤ) :
    ∑ u ∈ Icc m B, (-1 : ℤ) ^ (u - m) * (u.choose m : ℤ) *
        (∑ j ∈ Icc u B, (j.choose u : ℤ) * f j) =
      f m := by
  have hpull :
      ∑ u ∈ Icc m B, (-1 : ℤ) ^ (u - m) * (u.choose m : ℤ) *
          (∑ j ∈ Icc u B, (j.choose u : ℤ) * f j) =
        ∑ j ∈ Icc m B,
          (∑ u ∈ Icc m j, (-1 : ℤ) ^ (u - m) * (u.choose m : ℤ) * (j.choose u : ℤ)) * f j := by
    calc _ = ∑ u ∈ Icc m B, ∑ j ∈ Icc u B,
              (-1 : ℤ) ^ (u - m) * (u.choose m : ℤ) * (j.choose u : ℤ) * f j :=
            sum_congr rfl fun u _ ↦ by rw [mul_sum]; exact sum_congr rfl fun j _ ↦ by ring
      _ = ∑ j ∈ Icc m B, ∑ u ∈ Icc m j,
            (-1 : ℤ) ^ (u - m) * (u.choose m : ℤ) * (j.choose u : ℤ) * f j :=
          sum_Icc_sum_Icc_comm m B _
      _ = _ := sum_congr rfl fun j _ ↦ by rw [sum_mul]
  rw [hpull]
  have hcol : ∀ j ∈ Icc m B,
      (∑ u ∈ Icc m j, (-1 : ℤ) ^ (u - m) * (u.choose m : ℤ) * (j.choose u : ℤ)) * f j =
        (if j = m then (1 : ℤ) else 0) * f j := fun j hj ↦ by
    have hmj : m ≤ j := (mem_Icc.mp hj).1
    have hinner :
        (∑ u ∈ Icc m j, (-1 : ℤ) ^ (u - m) * (u.choose m : ℤ) * (j.choose u : ℤ)) =
          (j.choose m : ℤ) *
            ∑ v ∈ range (j - m + 1), (-1 : ℤ) ^ v * ((j - m).choose v : ℤ) := by
      rw [mul_sum]
      refine sum_bij (fun u _ ↦ u - m)
        (fun u hu ↦ mem_range.mpr (by rw [mem_Icc] at hu; omega))
        (fun u₁ hu₁ u₂ hu₂ h ↦ by rw [mem_Icc] at hu₁ hu₂; omega)
        (fun v hv ↦ ⟨m + v, mem_Icc.mpr ⟨by omega, by rw [mem_range] at hv; omega⟩, by omega⟩)
        fun u hu ↦ ?_
      have hmulz : (j.choose u : ℤ) * (u.choose m : ℤ) =
          (j.choose m : ℤ) * ((j - m).choose (u - m) : ℤ) := by
        exact_mod_cast Nat.choose_mul (n := j) (k := u) (s := m) (mem_Icc.mp hu).1
      calc (-1 : ℤ) ^ (u - m) * (u.choose m : ℤ) * (j.choose u : ℤ)
          = (-1 : ℤ) ^ (u - m) * ((j.choose u : ℤ) * (u.choose m : ℤ)) := by ring
        _ = (j.choose m : ℤ) * ((-1 : ℤ) ^ (u - m) * ((j - m).choose (u - m) : ℤ)) := by
            rw [hmulz]; ring
    rw [hinner, Int.alternating_sum_range_choose]
    by_cases hjm : j = m
    · subst hjm; simp
    · simp [hjm, show j - m ≠ 0 by omega]
  rw [sum_congr rfl hcol, sum_eq_single m (fun j _ hjm ↦ by simp [hjm])
    fun hm_mem ↦ absurd (mem_Icc.mpr ⟨le_rfl, hm⟩) hm_mem]
  simp

section WeightZeroBelowMinDist

variable {F ι : Type*} [Field F] [DecidableEq F] [Fintype ι]

private theorem weightDistribution_eq_zero_of_lt_hammingMinDist
    {C : LinearCode F ι} {w : ℕ} (hw1 : 1 ≤ w)
    (hwd : w < (C : Set (ι → F)).hammingMinDist) :
    (C : Set (ι → F)).weightDistribution w = 0 := by
  rw [Set.weightDistribution_def, Nat.card_eq_zero]
  refine .inl ⟨fun ⟨x, hxC, hxwt⟩ ↦ ?_⟩
  have hx0 : x ≠ 0 := fun h0 ↦ by subst h0; simp at hxwt; omega
  have hle := Set.hammingMinDist_le_hammingNorm C.zero_mem hxC hx0
  omega

end WeightZeroBelowMinDist

section FaldumWillemsProof

variable {F ι : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype ι]

private theorem weightDistribution_eq_card_filter_univ
    (C : LinearCode F ι) (w : ℕ) [DecidableEq ι] [DecidablePred (· ∈ C)] :
    (C : Set (ι → F)).weightDistribution w =
      (univ.filter fun x : ι → F ↦ x ∈ C ∧ hammingNorm x = w).card := by
  rw [Set.weightDistribution_eq_card_filter (Set.toFinite _)]
  congr 1; ext x; simp

private theorem card_nonzero_zeroOn_count_sum
    {C : LinearCode F ι} (hC : C ≠ ⊥) (u : ℕ) [DecidableEq ι] [DecidablePred (· ∈ C)] :
    (∑ S ∈ (univ : Finset ι).powersetCard u,
        ((univ.filter fun c : ι → F ↦ c ∈ C ∧ c ≠ 0).filter
          fun c ↦ ∀ i ∈ S, c i = 0).card : ℤ) =
      ∑ j ∈ Icc u (max (Fintype.card ι - (C : Set (ι → F)).hammingMinDist)
          ((C.euclideanDual : Set (ι → F)).hammingMinDist - 1)),
        (j.choose u : ℤ) * ((C : Set (ι → F)).weightDistribution (Fintype.card ι - j) : ℤ) := by
  let n := Fintype.card ι
  let d := (C : Set (ι → F)).hammingMinDist
  let dDual := (C.euclideanDual : Set (ι → F)).hammingMinDist
  let B := max (n - d) (dDual - 1)
  let C₀ : Finset (ι → F) := univ.filter fun c ↦ c ∈ C ∧ c ≠ 0
  have hd_pos : 0 < d := Set.hammingMinDist_pos_iff.mpr
    (Set.nontrivial_coe_sort.mp (Submodule.nontrivial_iff_ne_bot.mpr hC))
  have hd_le : d ≤ n := Set.hammingMinDist_le_card
  have hdperp_le : dDual ≤ n := Set.hammingMinDist_le_card
  have hB_le : B ≤ n - 1 := by omega
  have hswap :
      (∑ S ∈ (univ : Finset ι).powersetCard u, (C₀.filter fun c ↦ ∀ i ∈ S, c i = 0).card) =
        ∑ c ∈ C₀, (n - hammingNorm c).choose u := by
    calc _ = ∑ S ∈ (univ : Finset ι).powersetCard u,
              ∑ c ∈ C₀, (if ∀ i ∈ S, c i = 0 then 1 else 0) :=
            sum_congr rfl fun S _ ↦ by rw [card_filter]
      _ = ∑ c ∈ C₀, ∑ S ∈ (univ : Finset ι).powersetCard u,
            (if ∀ i ∈ S, c i = 0 then 1 else 0) := sum_comm
      _ = _ := sum_congr rfl fun c _ ↦ by
          let Z : Finset ι := univ.filter fun i ↦ c i = 0
          have hflt : ((univ : Finset ι).powersetCard u).filter
              (fun S ↦ ∀ i ∈ S, c i = 0) = Z.powersetCard u := by
            ext S; simp only [mem_filter, mem_powersetCard, subset_iff, Z]
            exact ⟨fun ⟨⟨_, hc⟩, hz⟩ ↦ ⟨fun i hi ↦ ⟨mem_univ i, hz i hi⟩, hc⟩,
              fun ⟨hs, hc⟩ ↦ ⟨⟨fun _ _ ↦ mem_univ _, hc⟩, fun i hi ↦ (hs hi).2⟩⟩
          have hpart := card_filter_add_card_filter_not (s := (univ : Finset ι)) (fun i ↦ c i = 0)
          rw [card_univ] at hpart
          have hnorm : hammingNorm c = (univ.filter fun i ↦ ¬ c i = 0).card := rfl
          change Z.card + hammingNorm c = n at hpart
          rw [← card_filter, hflt, card_powersetCard, show Z.card = n - hammingNorm c by omega]
  have hfiber :
      (∑ c ∈ C₀, (n - hammingNorm c).choose u) =
        ∑ j ∈ range (n - d + 1), j.choose u * (C : Set (ι → F)).weightDistribution (n - j) := by
    have hmap : ∀ c ∈ C₀, n - hammingNorm c ∈ range (n - d + 1) := fun c hc ↦ by
      rw [mem_filter] at hc
      have hlb := Set.hammingMinDist_le_hammingNorm C.zero_mem hc.2.1 hc.2.2
      rw [mem_range]; omega
    rw [← sum_fiberwise_of_maps_to hmap]
    refine sum_congr rfl fun j hj ↦ ?_
    rw [mem_range] at hj
    rw [sum_congr rfl (fun c hc ↦ by rw [(mem_filter.mp hc).2]), sum_const, smul_eq_mul,
      mul_comm, weightDistribution_eq_card_filter_univ C (n - j)]
    congr 2; ext c; simp only [mem_filter, mem_univ, true_and, C₀]
    exact ⟨fun ⟨⟨hcC, _⟩, hwt⟩ ↦
        ⟨hcC, by have : hammingNorm c ≤ n := hammingNorm_le_card_fintype; omega⟩,
      fun ⟨hcC, hwt⟩ ↦ ⟨⟨hcC, fun h0 ↦ by subst h0; simp at hwt; omega⟩, by omega⟩⟩
  have hext :
      (∑ j ∈ range (n - d + 1), j.choose u * (C : Set (ι → F)).weightDistribution (n - j)) =
        ∑ j ∈ Icc u B, j.choose u * (C : Set (ι → F)).weightDistribution (n - j) := by
    have hsub1 : range (n - d + 1) ⊆ Icc 0 B := fun j hj ↦
      mem_Icc.mpr ⟨Nat.zero_le _, by rw [mem_range] at hj; omega⟩
    rw [sum_subset hsub1 fun j hj1 hj2 ↦ by
      rw [mem_Icc] at hj1; rw [mem_range] at hj2
      simp [weightDistribution_eq_zero_of_lt_hammingMinDist (C := C) (w := n - j)
        (by omega) (by change n - j < d; omega)]]
    refine (sum_subset (fun j hj ↦ mem_Icc.mpr ⟨Nat.zero_le _, (mem_Icc.mp hj).2⟩)
      fun j hj1 hj2 ↦ ?_).symm
    rw [mem_Icc] at hj1 hj2
    simp [Nat.choose_eq_zero_of_lt (by omega : j < u)]
  exact_mod_cast hswap.trans (hfiber.trans hext)

/-- **Faldum–Willems weight distribution formula**: for a nonzero linear code `C ≤ ι → F` over a
finite field `F` with nonzero dual `C.euclideanDual ≠ ⊥`, each upper-tail weight count
`A_{n - dDual + r}(C)` (`1 ≤ r ≤ dDual`) is uniquely determined by the intermediate weights
`A_d(C), …, A_{n - dDual}(C)` via the stated double sum and alternating binomial-power term. -/
theorem weightDistribution_card_sub_hammingMinDist_euclideanDual_add
    {C : LinearCode F ι} (hC : C ≠ ⊥) (hCperp : C.euclideanDual ≠ ⊥)
    {r : ℕ} (hr1 : 1 ≤ r)
    (hr : r ≤ (C.euclideanDual : Set (ι → F)).hammingMinDist) :
    ((C : Set (ι → F)).weightDistribution
        (Fintype.card ι - (C.euclideanDual : Set (ι → F)).hammingMinDist + r) : ℤ) =
      (∑ j ∈ Finset.Icc (C.euclideanDual : Set (ι → F)).hammingMinDist
          (Fintype.card ι - (C : Set (ι → F)).hammingMinDist),
        (j.choose ((C.euclideanDual : Set (ι → F)).hammingMinDist - r) : ℤ) *
          (∑ i ∈ Finset.Icc (C.euclideanDual : Set (ι → F)).hammingMinDist j,
            (-1 : ℤ) ^ (i - (C.euclideanDual : Set (ι → F)).hammingMinDist + r) *
              ((j - (C.euclideanDual : Set (ι → F)).hammingMinDist + r).choose (j - i) : ℤ)) *
          ((C : Set (ι → F)).weightDistribution (Fintype.card ι - j) : ℤ)) +
      ((Fintype.card ι).choose ((C.euclideanDual : Set (ι → F)).hammingMinDist - r) : ℤ) *
        ∑ i ∈ Finset.range r, (-1 : ℤ) ^ i *
          ((Fintype.card ι - (C.euclideanDual : Set (ι → F)).hammingMinDist + r).choose i : ℤ) *
          ((Fintype.card F : ℤ) ^
            ((Module.finrank F C + r) -
              ((C.euclideanDual : Set (ι → F)).hammingMinDist + i)) - 1) := by
  classical
  let n := Fintype.card ι
  let k := Module.finrank F C
  let q := Fintype.card F
  let d := (C : Set (ι → F)).hammingMinDist
  let dDual := (C.euclideanDual : Set (ι → F)).hammingMinDist
  let m := dDual - r
  let B := max (n - d) (dDual - 1)
  let C₀ : Finset (ι → F) := univ.filter fun c ↦ c ∈ C ∧ c ≠ 0
  let M : ℕ → ℤ := fun u ↦ ∑ S ∈ (univ : Finset ι).powersetCard u,
    (C₀.filter fun c ↦ ∀ i ∈ S, c i = 0).card
  have hd_pos : 0 < d := Set.hammingMinDist_pos_iff.mpr
    (Set.nontrivial_coe_sort.mp (Submodule.nontrivial_iff_ne_bot.mpr hC))
  have hdperp_pos : 0 < dDual := Set.hammingMinDist_pos_iff.mpr
    (Set.nontrivial_coe_sort.mp (Submodule.nontrivial_iff_ne_bot.mpr hCperp))
  have hd_le : d ≤ n := Set.hammingMinDist_le_card
  have hdperp_le : dDual ≤ n := Set.hammingMinDist_le_card
  have hm_le_B : m ≤ B := by omega
  have hM_eq (u : ℕ) : M u = ∑ j ∈ Icc u B,
      (j.choose u : ℤ) * ((C : Set (ι → F)).weightDistribution (n - j) : ℤ) :=
    card_nonzero_zeroOn_count_sum hC u
  have hinv := binomial_inversion_upper hm_le_B
    (fun j ↦ ((C : Set (ι → F)).weightDistribution (n - j) : ℤ))
  simp_rw [← hM_eq] at hinv
  have hsplit :
      (∑ u ∈ Icc m B, (-1 : ℤ) ^ (u - m) * (u.choose m : ℤ) * M u) =
        (∑ u ∈ Icc m (dDual - 1), (-1 : ℤ) ^ (u - m) * (u.choose m : ℤ) * M u) +
        (∑ u ∈ Icc dDual B, (-1 : ℤ) ^ (u - m) * (u.choose m : ℤ) * M u) := by
    have hunion : Icc m (dDual - 1) ∪ Icc dDual B = Icc m B := by
      ext u; simp only [mem_union, mem_Icc]; omega
    have hdisj : Disjoint (Icc m (dDual - 1)) (Icc dDual B) :=
      disjoint_left.mpr fun u h1 h2 ↦ by rw [mem_Icc] at h1 h2; omega
    rw [← hunion, sum_union hdisj]
  have hM_small {u : ℕ} (hu : u < dDual) :
      M u = (n.choose u : ℤ) * ((q : ℤ) ^ (k - u) - 1) := by
    have hS_card : ∀ S ∈ (univ : Finset ι).powersetCard u,
        ((C₀.filter fun c ↦ ∀ i ∈ S, c i = 0).card : ℤ) = (q : ℤ) ^ (k - u) - 1 := by
      intro S hS
      have hcard := natCard_zeroOn_of_card_lt_hammingMinDist_euclideanDual hCperp
        (S := S) (by rw [(mem_powersetCard.mp hS).2]; exact hu)
      let Kfin := univ.filter fun c : ι → F ↦ c ∈ C ∧ ∀ i ∈ S, c i = 0
      have hK_eq : Kfin.card = q ^ (k - u) := by
        rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
        simpa [q, k, (mem_powersetCard.mp hS).2] using hcard
      have herase : Kfin.erase 0 = C₀.filter fun c ↦ ∀ i ∈ S, c i = 0 := by
        ext c; simp only [mem_erase, mem_filter, mem_univ, true_and, Kfin, C₀]; tauto
      have hcast : ((C₀.filter fun c ↦ ∀ i ∈ S, c i = 0).card : ℤ) + 1 = (q : ℤ) ^ (k - u) := by
        exact_mod_cast (by rw [← herase, card_erase_add_one (by simp [Kfin, C.zero_mem]), hK_eq])
      omega
    simp only [M]
    rw [sum_congr rfl hS_card, sum_const, card_powersetCard, card_univ, nsmul_eq_mul]
  have hterm2 :
      (∑ u ∈ Icc m (dDual - 1), (-1 : ℤ) ^ (u - m) * (u.choose m : ℤ) * M u) =
        (n.choose m : ℤ) * ∑ i ∈ range r, (-1 : ℤ) ^ i *
          ((n - dDual + r).choose i : ℤ) * ((q : ℤ) ^ ((k + r) - (dDual + i)) - 1) := by
    rw [mul_sum]
    refine sum_bij (fun u _ ↦ u - m)
      (fun u hu ↦ mem_range.mpr (by rw [mem_Icc] at hu; omega))
      (fun u₁ hu₁ u₂ hu₂ h ↦ by rw [mem_Icc] at hu₁ hu₂; omega)
      (fun i hi ↦ ⟨m + i, mem_Icc.mpr ⟨by omega, by rw [mem_range] at hi; omega⟩, by omega⟩)
      fun u hu ↦ ?_
    rw [mem_Icc] at hu
    rw [hM_small (by omega)]
    have hmulz : (n.choose u : ℤ) * (u.choose m : ℤ) =
        (n.choose m : ℤ) * ((n - m).choose (u - m) : ℤ) := by
      exact_mod_cast Nat.choose_mul (n := n) (k := u) (s := m) hu.1
    have hnm : n - m = n - dDual + r := by omega
    rw [show k - u = (k + r) - (dDual + (u - m)) by omega]
    calc (-1 : ℤ) ^ (u - m) * (u.choose m : ℤ) *
          ((n.choose u : ℤ) * ((q : ℤ) ^ ((k + r) - (dDual + (u - m))) - 1))
        = (-1 : ℤ) ^ (u - m) * ((n.choose u : ℤ) * (u.choose m : ℤ)) *
            ((q : ℤ) ^ ((k + r) - (dDual + (u - m))) - 1) := by ring
      _ = (n.choose m : ℤ) * ((-1 : ℤ) ^ (u - m) * ((n - dDual + r).choose (u - m) : ℤ) *
            ((q : ℤ) ^ ((k + r) - (dDual + (u - m))) - 1)) := by
          rw [hmulz, hnm]; ring
  have hterm1 :
      (∑ u ∈ Icc dDual B, (-1 : ℤ) ^ (u - m) * (u.choose m : ℤ) * M u) =
        ∑ j ∈ Icc dDual (n - d),
          (j.choose m : ℤ) *
            (∑ i ∈ Icc dDual j, (-1 : ℤ) ^ (i - dDual + r) *
              ((j - dDual + r).choose (j - i) : ℤ)) *
            ((C : Set (ι → F)).weightDistribution (n - j) : ℤ) := by
    trans ∑ j ∈ Icc dDual B, (j.choose m : ℤ) * (∑ i ∈ Icc dDual j,
        (-1 : ℤ) ^ (i - dDual + r) * ((j - dDual + r).choose (j - i) : ℤ)) *
        ((C : Set (ι → F)).weightDistribution (n - j) : ℤ)
    · calc _ = ∑ u ∈ Icc dDual B, ∑ j ∈ Icc u B,
                (-1 : ℤ) ^ (u - m) * (u.choose m : ℤ) * (j.choose u : ℤ) *
                  ((C : Set (ι → F)).weightDistribution (n - j) : ℤ) :=
              sum_congr rfl fun u _ ↦ by
                rw [hM_eq u, mul_sum]; exact sum_congr rfl fun j _ ↦ by ring
        _ = ∑ j ∈ Icc dDual B, ∑ i ∈ Icc dDual j,
              (-1 : ℤ) ^ (i - m) * (i.choose m : ℤ) * (j.choose i : ℤ) *
                ((C : Set (ι → F)).weightDistribution (n - j) : ℤ) :=
            sum_Icc_sum_Icc_comm dDual B _
        _ = _ := sum_congr rfl fun j hj ↦ by
            rw [← sum_mul, mul_sum]; congr 1
            refine sum_congr rfl fun i hi ↦ ?_
            rw [mem_Icc] at hj hi
            have hsymm : (j - m).choose (i - m) = (j - m).choose (j - i) := by
              rw [← Nat.choose_symm (by omega : i - m ≤ j - m),
                show (j - m) - (i - m) = j - i by omega]
            have hmulz : (j.choose i : ℤ) * (i.choose m : ℤ) =
                (j.choose m : ℤ) * ((j - m).choose (j - i) : ℤ) := by
              exact_mod_cast (Nat.choose_mul (n := j) (k := i) (s := m) (by omega)).trans
                (by rw [hsymm])
            calc (-1 : ℤ) ^ (i - m) * (i.choose m : ℤ) * (j.choose i : ℤ)
                = (-1 : ℤ) ^ (i - m) * ((j.choose i : ℤ) * (i.choose m : ℤ)) := by ring
              _ = (j.choose m : ℤ) * ((-1 : ℤ) ^ (i - dDual + r) *
                    ((j - dDual + r).choose (j - i) : ℤ)) := by
                  rw [hmulz, show i - m = i - dDual + r by omega,
                    show j - m = j - dDual + r by omega]; ring
    · refine (sum_subset (Icc_subset_Icc_right (le_max_left _ _)) fun j hj1 hj2 ↦ ?_).symm
      rw [mem_Icc] at hj1 hj2
      simp [weightDistribution_eq_zero_of_lt_hammingMinDist (C := C) (w := n - j)
        (by omega) (by change n - j < d; omega)]
  have hnm_eq : n - m = n - dDual + r := by omega
  rw [hnm_eq] at hinv
  rw [hsplit, hterm1, hterm2, add_comm] at hinv
  exact hinv.symm

/-- **Faldum–Willems uniqueness corollary (card-matched version)**: if two nonzero codes `C₁`,
`C₂` with nonzero duals have equal alphabet cardinality, block length, dimension, minimum distance,
and dual minimum distance, and agree on `weightDistribution w` for `d ≤ w ≤ n - dDual`, then
they have identical weight distributions for all `w : ℕ`. -/
theorem weightDistribution_eq_of_eq_on_Icc_of_card_eq
    {F₁ F₂ ι₁ ι₂ : Type*} [Field F₁] [Fintype F₁] [DecidableEq F₁] [Fintype ι₁]
    [Field F₂] [Fintype F₂] [DecidableEq F₂] [Fintype ι₂]
    {C₁ : LinearCode F₁ ι₁} {C₂ : LinearCode F₂ ι₂}
    (hC₁ : C₁ ≠ ⊥) (hC₁p : C₁.euclideanDual ≠ ⊥)
    (hC₂ : C₂ ≠ ⊥) (hC₂p : C₂.euclideanDual ≠ ⊥)
    (hq : Fintype.card F₁ = Fintype.card F₂)
    (hn : Fintype.card ι₁ = Fintype.card ι₂)
    (hk : Module.finrank F₁ C₁ = Module.finrank F₂ C₂)
    (hd : (C₁ : Set (ι₁ → F₁)).hammingMinDist = (C₂ : Set (ι₂ → F₂)).hammingMinDist)
    (hdperp : (C₁.euclideanDual : Set (ι₁ → F₁)).hammingMinDist =
      (C₂.euclideanDual : Set (ι₂ → F₂)).hammingMinDist)
    (hmid : ∀ w ∈ Finset.Icc (C₁ : Set (ι₁ → F₁)).hammingMinDist
        (Fintype.card ι₁ - (C₁.euclideanDual : Set (ι₁ → F₁)).hammingMinDist),
      (C₁ : Set (ι₁ → F₁)).weightDistribution w = (C₂ : Set (ι₂ → F₂)).weightDistribution w)
    (w : ℕ) :
    (C₁ : Set (ι₁ → F₁)).weightDistribution w = (C₂ : Set (ι₂ → F₂)).weightDistribution w := by
  by_cases hw0 : w = 0
  · subst hw0
    rw [Set.weightDistribution_zero C₁.zero_mem, Set.weightDistribution_zero C₂.zero_mem]
  · by_cases hwd : w < (C₁ : Set (ι₁ → F₁)).hammingMinDist
    · rw [weightDistribution_eq_zero_of_lt_hammingMinDist (by omega) hwd,
        weightDistribution_eq_zero_of_lt_hammingMinDist (by omega) (hd ▸ hwd)]
    · by_cases hwmid : w ≤ Fintype.card ι₁ - (C₁.euclideanDual : Set (ι₁ → F₁)).hammingMinDist
      · exact hmid w (mem_Icc.mpr ⟨by omega, hwmid⟩)
      · by_cases hwn : w ≤ Fintype.card ι₁
        · have hdperp_le : (C₁.euclideanDual : Set (ι₁ → F₁)).hammingMinDist ≤ Fintype.card ι₁ :=
            Set.hammingMinDist_le_card
          let r := w - (Fintype.card ι₁ - (C₁.euclideanDual : Set (ι₁ → F₁)).hammingMinDist)
          have hfw₁ := weightDistribution_card_sub_hammingMinDist_euclideanDual_add hC₁ hC₁p
            (r := r) (by omega) (by omega)
          have hfw₂ := weightDistribution_card_sub_hammingMinDist_euclideanDual_add hC₂ hC₂p
            (r := r) (by omega) (hdperp ▸ (by omega : r ≤ _))
          rw [show Fintype.card ι₁ - (C₁.euclideanDual : Set (ι₁ → F₁)).hammingMinDist + r =
            w by omega] at hfw₁
          rw [show Fintype.card ι₂ - (C₂.euclideanDual : Set (ι₂ → F₂)).hammingMinDist + r =
            w by omega] at hfw₂
          have hint : ((C₁ : Set (ι₁ → F₁)).weightDistribution w : ℤ) =
              ((C₂ : Set (ι₂ → F₂)).weightDistribution w : ℤ) := by
            rw [hfw₁, hfw₂, ← hq, ← hn, ← hk, ← hd, ← hdperp]
            congr 1
            refine sum_congr rfl fun j hj ↦ ?_
            rw [mem_Icc] at hj
            have hd_le : (C₁ : Set (ι₁ → F₁)).hammingMinDist ≤ Fintype.card ι₁ :=
              Set.hammingMinDist_le_card
            rw [hmid _ (mem_Icc.mpr ⟨by omega, by omega⟩)]
          exact_mod_cast hint
        · rw [Set.weightDistribution_eq_zero_of_card_lt (by omega),
            Set.weightDistribution_eq_zero_of_card_lt (by omega)]

/-- Specialization of the Faldum–Willems formula at `r = 1`:
`A_{n - dDual + 1}(C) = \binom{n}{dDual - 1} (q^{k + 1 - dDual} - 1) -`
`∑_{j = dDual}^{n - d} \binom{j}{dDual - 1} A_{n - j}(C)`. -/
theorem weightDistribution_card_sub_dualMinDist_add_one
    {C : LinearCode F ι} (hC : C ≠ ⊥) (hCperp : C.euclideanDual ≠ ⊥) :
    ((C : Set (ι → F)).weightDistribution
        (Fintype.card ι - (C.euclideanDual : Set (ι → F)).hammingMinDist + 1) : ℤ) =
      ((Fintype.card ι).choose
          ((C.euclideanDual : Set (ι → F)).hammingMinDist - 1) : ℤ) *
        ((Fintype.card F : ℤ) ^
          ((Module.finrank F C + 1) -
            (C.euclideanDual : Set (ι → F)).hammingMinDist) - 1) -
      ∑ j ∈ Finset.Icc (C.euclideanDual : Set (ι → F)).hammingMinDist
          (Fintype.card ι - (C : Set (ι → F)).hammingMinDist),
        (j.choose ((C.euclideanDual : Set (ι → F)).hammingMinDist - 1) : ℤ) *
          ((C : Set (ι → F)).weightDistribution (Fintype.card ι - j) : ℤ) := by
  have hdperp_pos : 1 ≤ (C.euclideanDual : Set (ι → F)).hammingMinDist :=
    Set.hammingMinDist_pos_iff.mpr
      (Set.nontrivial_coe_sort.mp (Submodule.nontrivial_iff_ne_bot.mpr hCperp))
  have hfw := weightDistribution_card_sub_hammingMinDist_euclideanDual_add hC hCperp
    (r := 1) le_rfl hdperp_pos
  have hinner (j : ℕ) (hj : (C.euclideanDual : Set (ι → F)).hammingMinDist ≤ j) :
      (∑ i ∈ Icc (C.euclideanDual : Set (ι → F)).hammingMinDist j,
        (-1 : ℤ) ^ (i - (C.euclideanDual : Set (ι → F)).hammingMinDist + 1) *
          ((j - (C.euclideanDual : Set (ι → F)).hammingMinDist + 1).choose (j - i) : ℤ)) =
        -1 := by
    let m := j - (C.euclideanDual : Set (ι → F)).hammingMinDist
    have hbij :
        (∑ i ∈ Icc (C.euclideanDual : Set (ι → F)).hammingMinDist j,
          (-1 : ℤ) ^ (i - (C.euclideanDual : Set (ι → F)).hammingMinDist + 1) *
            ((m + 1).choose (j - i) : ℤ)) =
          ∑ v ∈ range (m + 1), (-1 : ℤ) ^ (v + 1) * ((m + 1).choose (v + 1) : ℤ) := by
      refine sum_bij (fun i _ ↦ i - (C.euclideanDual : Set (ι → F)).hammingMinDist)
        (fun i hi ↦ mem_range.mpr (by rw [mem_Icc] at hi; omega))
        (fun i₁ hi₁ i₂ hi₂ h ↦ by rw [mem_Icc] at hi₁ hi₂; omega)
        (fun v hv ↦ ⟨(C.euclideanDual : Set (ι → F)).hammingMinDist + v,
          mem_Icc.mpr ⟨by omega, by rw [mem_range] at hv; omega⟩, by omega⟩)
        fun i hi ↦ ?_
      rw [mem_Icc] at hi
      rw [← Nat.choose_symm (by omega : j - i ≤ m + 1),
        show (m + 1) - (j - i) = i - (C.euclideanDual : Set (ι → F)).hammingMinDist + 1 by omega]
    rw [hbij]
    have halt := Int.alternating_sum_range_choose (n := m + 1)
    rw [ite_eq_right (Nat.succ_ne_zero m), sum_range_succ'] at halt
    simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one] at halt
    linarith
  rw [hfw]
  simp only [range_one, sum_singleton, pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul,
    add_zero]
  rw [show (∑ j ∈ Icc (C.euclideanDual : Set (ι → F)).hammingMinDist
        (Fintype.card ι - (C : Set (ι → F)).hammingMinDist),
      (j.choose ((C.euclideanDual : Set (ι → F)).hammingMinDist - 1) : ℤ) *
        (∑ i ∈ Icc (C.euclideanDual : Set (ι → F)).hammingMinDist j,
          (-1 : ℤ) ^ (i - (C.euclideanDual : Set (ι → F)).hammingMinDist + 1) *
            ((j - (C.euclideanDual : Set (ι → F)).hammingMinDist + 1).choose (j - i) : ℤ)) *
        ((C : Set (ι → F)).weightDistribution (Fintype.card ι - j) : ℤ)) =
      -∑ j ∈ Icc (C.euclideanDual : Set (ι → F)).hammingMinDist
        (Fintype.card ι - (C : Set (ι → F)).hammingMinDist),
      (j.choose ((C.euclideanDual : Set (ι → F)).hammingMinDist - 1) : ℤ) *
        ((C : Set (ι → F)).weightDistribution (Fintype.card ι - j) : ℤ) by
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun j hj ↦ by rw [hinner j (mem_Icc.mp hj).1]; ring]
  ring

end FaldumWillemsProof

section FaldumWillemsUniqueness

variable {F ι : Type*} [Field F] [Finite F] [DecidableEq F] [Fintype ι]

/-- **Faldum–Willems uniqueness corollary**: if two nonzero codes `C₁, C₂ : LinearCode F ι` with
nonzero duals have equal dimension, minimum distance, and dual minimum distance, and agree on
`weightDistribution w` for `d ≤ w ≤ n - dDual`, they have identical `weightDistribution w` for all
`w : ℕ`. -/
theorem weightDistribution_eq_of_eq_on_Icc
    {C₁ C₂ : LinearCode F ι}
    (hC₁ : C₁ ≠ ⊥) (hC₁p : C₁.euclideanDual ≠ ⊥)
    (hC₂ : C₂ ≠ ⊥) (hC₂p : C₂.euclideanDual ≠ ⊥)
    (hk : Module.finrank F C₁ = Module.finrank F C₂)
    (hd : (C₁ : Set (ι → F)).hammingMinDist = (C₂ : Set (ι → F)).hammingMinDist)
    (hdperp : (C₁.euclideanDual : Set (ι → F)).hammingMinDist =
      (C₂.euclideanDual : Set (ι → F)).hammingMinDist)
    (hmid : ∀ w ∈ Finset.Icc (C₁ : Set (ι → F)).hammingMinDist
        (Fintype.card ι - (C₁.euclideanDual : Set (ι → F)).hammingMinDist),
      (C₁ : Set (ι → F)).weightDistribution w = (C₂ : Set (ι → F)).weightDistribution w)
    (w : ℕ) :
    (C₁ : Set (ι → F)).weightDistribution w = (C₂ : Set (ι → F)).weightDistribution w := by
  let _ := Fintype.ofFinite F
  exact weightDistribution_eq_of_eq_on_Icc_of_card_eq hC₁ hC₁p hC₂ hC₂p rfl rfl hk hd hdperp hmid w

end FaldumWillemsUniqueness

end FaldumWillems

/-! ### Dodunekov–Landgev near-MDS weight distribution formula -/

section NearMDSWeightDistribution

variable {F ι : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype ι]

/-- **Dodunekov–Landgev near-MDS weight distribution formula**: for an `[n, k, n - k]` Near MDS
code `C` over a finite field `F` of cardinality `q`, every upper-tail weight count
`A_{n - k + s}(C)` (`1 ≤ s ≤ k`) is determined by `A_{n - k}(C)` via
`A_{n - k + s} = \binom{n}{k - s} ∑_{j = 0}^{s - 1} (-1)^j \binom{n - k + s}{j}`
`(q^{s - j} - 1) + (-1)^s \binom{k}{s} A_{n - k}`. -/
theorem IsNearMDS.weightDistribution_card_sub_finrank_add
    {C : LinearCode F ι} (hC : IsNearMDS C) {s : ℕ} (hs1 : 1 ≤ s) (hs : s ≤ Module.finrank F C) :
    ((C : Set (ι → F)).weightDistribution
        (Fintype.card ι - Module.finrank F C + s) : ℤ) =
      ((Fintype.card ι).choose (Module.finrank F C - s) : ℤ) *
        (∑ j ∈ Finset.range s, (-1 : ℤ) ^ j *
          ((Fintype.card ι - Module.finrank F C + s).choose j : ℤ) *
          ((Fintype.card F : ℤ) ^ (s - j) - 1)) +
      (-1 : ℤ) ^ s * ((Module.finrank F C).choose s : ℤ) *
        ((C : Set (ι → F)).weightDistribution (Fintype.card ι - Module.finrank F C) : ℤ) := by
  have hd : (C : Set (ι → F)).hammingMinDist = Fintype.card ι - Module.finrank F C :=
    hC.hammingMinDist_eq
  have hdperp : (C.euclideanDual : Set (ι → F)).hammingMinDist = Module.finrank F C :=
    hC.hammingMinDist_euclideanDual_eq
  have hk_lt : Module.finrank F C < Fintype.card ι := hC.finrank_lt_card
  have hfw := weightDistribution_card_sub_hammingMinDist_euclideanDual_add
    hC.isAlmostMDS.ne_bot hC.isAlmostMDS_euclideanDual.ne_bot hs1 (hdperp ▸ hs)
  have hnd : Fintype.card ι - (C : Set (ι → F)).hammingMinDist = Module.finrank F C := by
    rw [hd]; omega
  rw [← hdperp, hfw, hdperp, hnd]
  simp only [Icc_self, sum_singleton, Nat.sub_self, zero_add, Nat.choose_zero_right,
    Nat.cast_one, mul_one, Nat.choose_symm hs]
  have hsum2 :
      (∑ i ∈ range s, (-1 : ℤ) ^ i *
          ((Fintype.card ι - Module.finrank F C + s).choose i : ℤ) *
          ((Fintype.card F : ℤ) ^
            ((Module.finrank F C + s) - (Module.finrank F C + i)) - 1)) =
        ∑ j ∈ range s, (-1 : ℤ) ^ j *
          ((Fintype.card ι - Module.finrank F C + s).choose j : ℤ) *
          ((Fintype.card F : ℤ) ^ (s - j) - 1) :=
    sum_congr rfl fun j hj ↦ by
      rw [mem_range] at hj
      rw [show (Module.finrank F C + s) - (Module.finrank F C + j) = s - j by omega]
  rw [hsum2]; ring

/-- Specialization of the Dodunekov–Landgev formula at `s = 1`: for any Near MDS code `C` of
length `n` and dimension `k`, `A_{n - k + 1}(C) = \binom{n}{k - 1}(q - 1) - k A_{n - k}(C)`. -/
theorem IsNearMDS.weightDistribution_card_sub_finrank_add_one
    {C : LinearCode F ι} (hC : IsNearMDS C) :
    ((C : Set (ι → F)).weightDistribution
        (Fintype.card ι - Module.finrank F C + 1) : ℤ) =
      ((Fintype.card ι).choose (Module.finrank F C - 1) : ℤ) * ((Fintype.card F : ℤ) - 1) -
        (Module.finrank F C : ℤ) *
          ((C : Set (ι → F)).weightDistribution (Fintype.card ι - Module.finrank F C) : ℤ) := by
  have hdl := hC.weightDistribution_card_sub_finrank_add (s := 1) le_rfl hC.finrank_pos
  rw [hdl]
  simp [sub_eq_add_neg]

end NearMDSWeightDistribution

/-! ### Concrete Near MDS and non-Near MDS examples -/

section ConcreteWitnesses

/-- The self-dual `[4, 2, 2]_2` binary linear code spanned by `(1, 1, 0, 0)` and `(0, 0, 1, 1)`. -/
@[expose] def binaryFourTwoTwoCode : LinearCode (ZMod 2) (Fin 4) :=
  Submodule.span (ZMod 2) {![1, 1, 0, 0], ![0, 0, 1, 1]}

/-- Definitional expansion of `InformationTheory.binaryFourTwoTwoCode`. -/
theorem binaryFourTwoTwoCode_def :
    binaryFourTwoTwoCode = Submodule.span (ZMod 2) {![1, 1, 0, 0], ![0, 0, 1, 1]} := (rfl)

/-- Membership characterization for `InformationTheory.binaryFourTwoTwoCode`. -/
theorem mem_binaryFourTwoTwoCode {x : Fin 4 → ZMod 2} :
    x ∈ binaryFourTwoTwoCode ↔
      ∃ a b : ZMod 2, a • (![1, 1, 0, 0] : Fin 4 → ZMod 2) + b • ![0, 0, 1, 1] = x :=
  Submodule.mem_span_pair

/-- `InformationTheory.binaryFourTwoTwoCode` has dimension `2` over `ZMod 2`. -/
theorem finrank_binaryFourTwoTwoCode :
    Module.finrank (ZMod 2) binaryFourTwoTwoCode = 2 := by
  have hli : LinearIndependent (ZMod 2) ![ (![1, 1, 0, 0] : Fin 4 → ZMod 2), ![0, 0, 1, 1] ] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h0 := congrFun hg 0
    have h2 := congrFun hg 2
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0 h2
    fin_cases i
    · simpa using h0
    · simpa using h2
  have hspan :
      Submodule.span (ZMod 2) (Set.range ![ (![1, 1, 0, 0] : Fin 4 → ZMod 2), ![0, 0, 1, 1] ]) =
        binaryFourTwoTwoCode := by
    rw [binaryFourTwoTwoCode_def, Matrix.range_cons, Matrix.range_cons, Matrix.range_empty,
      Set.union_empty, Set.singleton_union]
  rw [← hspan, finrank_span_eq_card hli, Fintype.card_fin]

/-- `InformationTheory.binaryFourTwoTwoCode` is Euclidean self-dual. -/
theorem isSelfDual_binaryFourTwoTwoCode : binaryFourTwoTwoCode.IsSelfDual := by
  apply Submodule.IsSelfOrthogonal.isSelfDual_of_card_le_two_mul_finrank
  · rw [Submodule.isSelfOrthogonal_iff_le, binaryFourTwoTwoCode_def, Submodule.span_le]
    intro y hy
    rw [SetLike.mem_coe, Submodule.mem_euclideanDual_span]
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | hx <;>
      rcases Set.mem_insert_iff.mp hy with rfl | hy
    · decide
    · rw [Set.mem_singleton_iff] at hy; subst hy; decide
    · rw [Set.mem_singleton_iff] at hx; subst hx; decide
    · rw [Set.mem_singleton_iff] at hx hy; subst hx; subst hy; decide
  · rw [finrank_binaryFourTwoTwoCode, Fintype.card_fin]

/-- `InformationTheory.binaryFourTwoTwoCode` has minimum Hamming distance `2`. -/
theorem hammingMinDist_binaryFourTwoTwoCode :
    (binaryFourTwoTwoCode : Set (Fin 4 → ZMod 2)).hammingMinDist = 2 := by
  have hne : binaryFourTwoTwoCode ≠ ⊥ := fun h ↦ by
    have hdim := finrank_binaryFourTwoTwoCode
    rw [h, finrank_bot] at hdim
    omega
  have hu1 : (![1, 1, 0, 0] : Fin 4 → ZMod 2) ∈ binaryFourTwoTwoCode :=
    Submodule.subset_span (Set.mem_insert _ _)
  have hu1_ne : (![1, 1, 0, 0] : Fin 4 → ZMod 2) ≠ 0 := by decide
  have hwt1 : hammingNorm (![1, 1, 0, 0] : Fin 4 → ZMod 2) = 2 := by decide
  apply le_antisymm
  · exact (Set.hammingMinDist_le_hammingNorm binaryFourTwoTwoCode.zero_mem hu1 hu1_ne).trans
      hwt1.le
  · have hne' : binaryFourTwoTwoCode.toAddSubgroup ≠ ⊥ :=
      fun h ↦ hne (Submodule.toAddSubgroup_injective h)
    have hlb : 2 ≤ (binaryFourTwoTwoCode.toAddSubgroup : Set (Fin 4 → ZMod 2)).hammingMinDist := by
      rw [Set.le_hammingMinDist_iff_hammingNorm hne']
      intro x hx hx0
      obtain ⟨a, b, rfl⟩ := mem_binaryFourTwoTwoCode.mp hx
      fin_cases a <;> fin_cases b
      · exact absurd (by decide : (0 : ZMod 2) • (![1, 1, 0, 0] : Fin 4 → ZMod 2) +
          (0 : ZMod 2) • ![0, 0, 1, 1] = 0) hx0
      · decide
      · decide
      · decide
    simpa only [Submodule.coe_toAddSubgroup] using hlb

/-- `InformationTheory.binaryFourTwoTwoCode` is Almost MDS. -/
theorem isAlmostMDS_binaryFourTwoTwoCode : IsAlmostMDS binaryFourTwoTwoCode := by
  have hne : binaryFourTwoTwoCode ≠ ⊥ := fun h ↦ by
    have hdim := finrank_binaryFourTwoTwoCode
    rw [h, finrank_bot] at hdim
    omega
  rw [isAlmostMDS_iff]
  exact ⟨hne, by rw [finrank_binaryFourTwoTwoCode, hammingMinDist_binaryFourTwoTwoCode,
    Fintype.card_fin]⟩

/-- `InformationTheory.binaryFourTwoTwoCode` has Singleton defect `1`. -/
theorem hasSingletonDefect_binaryFourTwoTwoCode : HasSingletonDefect binaryFourTwoTwoCode 1 :=
  isAlmostMDS_binaryFourTwoTwoCode

/-- Positive `[Nontrivial]` witness: `InformationTheory.binaryFourTwoTwoCode` is Near MDS. -/
theorem isNearMDS_binaryFourTwoTwoCode : IsNearMDS binaryFourTwoTwoCode := by
  rw [isNearMDS_def, isSelfDual_binaryFourTwoTwoCode.euclideanDual_eq]
  exact ⟨isAlmostMDS_binaryFourTwoTwoCode, isAlmostMDS_binaryFourTwoTwoCode⟩

/-- Negative `[Nontrivial]` witness: the binary `[4, 3, 2]_2` single-parity-check code is MDS
(defect `0`), and hence is not Near MDS. -/
theorem not_isNearMDS_singleParityCheckCode_fin_four :
    ¬ IsNearMDS (singleParityCheckCode (ZMod 2) (Fin 4)) := by
  intro h
  have ham := (isAlmostMDS_iff.mp h.isAlmostMDS).2
  rw [finrank_singleParityCheckCode, hammingMinDist_singleParityCheckCode (by simp),
    Fintype.card_fin] at ham
  omega

end ConcreteWitnesses

end InformationTheory
