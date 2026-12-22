module

public import PaperLib.InformationTheory.Coding.SingletonBound
public import Mathlib.Algebra.CharP.Two

import TauCeti.InformationTheory.Coding.Duality
import TauCeti.InformationTheory.Coding.Elementary.MinimumDistance
import TauCeti.InformationTheory.Coding.GeneratorParityCheck

/-!
# The MDS Conjecture, Projective-Line Bound, and Bush Bound

This module formalizes Segre's open Maximum Distance Separable (MDS) conjecture for linear codes
over finite fields as a canonical `Prop` predicate (`InformationTheory.MDSConjectureFor` and
`InformationTheory.MDSConjecture`), derives its conditional block-length consequences, and proves
in Lean under standard Lean axioms the unconditional projective-line non-proportionality bound in
`Fin 2 → F`, the unconditional MDS block-length bound `Fintype.card ι ≤ Fintype.card F + 1` for
codimension `n - k = 2` and dimension `k = 2`, Bush's bound (`n ≥ k + 2 → k + 1 ≤ q` and its dual
`k ≥ 2 → n - k + 1 ≤ q`), and the unconditional special cases of
`InformationTheory.MDSConjectureFor`.

## Main declarations

* `InformationTheory.MDSConjectureFor`, `InformationTheory.mdsConjectureFor_def`,
  `InformationTheory.mdsConjectureFor_iff`: object-level MDS conjecture predicate for a linear code
  `C : LinearCode F ι` over a finite field `F` (Segre 1955; MacWilliams–Sloane 1977, Chapter 11).
* `InformationTheory.MDSConjecture`, `InformationTheory.mdsConjecture_def`,
  `InformationTheory.mdsConjecture_iff`: the global open MDS Conjecture across all finite fields and
  finite coordinate types.
* `InformationTheory.MDSConjectureFor.card_le_add_two`,
  `InformationTheory.MDSConjectureFor.sub_two_le_card`,
  `InformationTheory.MDSConjectureFor.finrank_le_card_of_add_two_le_card`,
  `InformationTheory.MDSConjectureFor.card_le_add_two_of_add_two_le_card`,
  `InformationTheory.MDSConjectureFor.sub_two_le_card_of_add_two_le_card`:
  conditional block-length bounds under `InformationTheory.MDSConjectureFor`.
* `InformationTheory.card_le_add_one_of_ne_zero_of_not_smul_fin_two`: unconditional projective-line
  bound `Fintype.card ι ≤ Fintype.card F + 1` for pairwise non-proportional nonzero vectors in
  `Fin 2 → F`.
* `InformationTheory.card_le_add_one_of_isMDS_of_sub_finrank_eq_two`,
  `InformationTheory.card_le_add_one_of_isMDS_of_finrank_eq_two`: unconditional MDS block-length
  bound `Fintype.card ι ≤ Fintype.card F + 1` when `Fintype.card ι - Module.finrank F C = 2` or
  `Module.finrank F C = 2`.
* `InformationTheory.finrank_add_one_le_card_of_isMDS_of_add_two_le_card`,
  `InformationTheory.card_le_finrank_add_one_of_isMDS_of_card_le_finrank`,
  `InformationTheory.sub_finrank_add_one_le_card_of_isMDS_of_two_le_finrank`,
  `InformationTheory.card_le_add_finrank_sub_one_of_isMDS_of_two_le_finrank`,
  `InformationTheory.card_le_add_two_of_isMDS_of_finrank_eq_three`: Bush's bound and its dual for
  MDS codes.
* `InformationTheory.mdsConjectureFor_of_finrank_le_one`,
  `InformationTheory.mdsConjectureFor_of_card_le_finrank_add_one`,
  `InformationTheory.mdsConjectureFor_of_finrank_eq_two`,
  `InformationTheory.mdsConjectureFor_of_sub_finrank_eq_two`,
  `InformationTheory.mdsConjectureFor_of_card_le_finrank`: unconditional special cases of
  `InformationTheory.MDSConjectureFor`.

## References

* Shobhit Bhatnagar, Biswadip Chakraborty, P. Vijay Kumar, *On Streaming Codes for
  Simultaneously Correcting Burst and Random Erasures*, arXiv:2405.06621 (2024) (source licensed
  under CC BY 4.0).
-/

open TauCeti
open scoped Matrix

namespace InformationTheory

/-! ### The canonical open MDS Conjecture and conditional consequences -/

section Conjecture

/-- Object-wise **MDS Conjecture** predicate (B. Segre 1955; F. J. MacWilliams and
N. J. A. Sloane 1977, Chapter 11) for a linear code `C : LinearCode F ι` of block length
`n = Fintype.card ι` and dimension `k = Module.finrank F C` over a finite field `F` of cardinality
`q = Fintype.card F`: if `C` is Maximum Distance Separable (`IsMDS C`), then
* for `2 ≤ k ≤ q`, one has `n ≤ q + 2` when `ringChar F = 2` and `k ∈ {3, q - 1}`, and
  `n ≤ q + 1` otherwise;
* for `q < k`, one has `n ≤ k + 1`. -/
@[expose] public def MDSConjectureFor (F : Type*) [Field F] [DecidableEq F] [Fintype F]
    (ι : Type*) [Fintype ι] (C : LinearCode F ι) : Prop :=
  IsMDS C →
    ((2 ≤ Module.finrank F C ∧ Module.finrank F C ≤ Fintype.card F →
        Fintype.card ι ≤
          if ringChar F = 2 ∧
              (Module.finrank F C = 3 ∨ Module.finrank F C = Fintype.card F - 1) then
            Fintype.card F + 2
          else
            Fintype.card F + 1) ∧
      (Fintype.card F < Module.finrank F C → Fintype.card ι ≤ Module.finrank F C + 1))

/-- Defining unfolding of `InformationTheory.MDSConjectureFor`. -/
public theorem mdsConjectureFor_def (F : Type*) [Field F] [DecidableEq F] [Fintype F]
    (ι : Type*) [Fintype ι] (C : LinearCode F ι) :
    MDSConjectureFor F ι C ↔
      (IsMDS C →
        ((2 ≤ Module.finrank F C ∧ Module.finrank F C ≤ Fintype.card F →
            Fintype.card ι ≤
              if ringChar F = 2 ∧
                  (Module.finrank F C = 3 ∨ Module.finrank F C = Fintype.card F - 1) then
                Fintype.card F + 2
              else
                Fintype.card F + 1) ∧
          (Fintype.card F < Module.finrank F C → Fintype.card ι ≤ Module.finrank F C + 1))) :=
  Iff.rfl

/-- Characterization of `InformationTheory.MDSConjectureFor`. -/
public theorem mdsConjectureFor_iff {F : Type*} [Field F] [DecidableEq F] [Fintype F]
    {ι : Type*} [Fintype ι] {C : LinearCode F ι} :
    MDSConjectureFor F ι C ↔
      (IsMDS C →
        ((2 ≤ Module.finrank F C ∧ Module.finrank F C ≤ Fintype.card F →
            Fintype.card ι ≤
              if ringChar F = 2 ∧
                  (Module.finrank F C = 3 ∨ Module.finrank F C = Fintype.card F - 1) then
                Fintype.card F + 2
              else
                Fintype.card F + 1) ∧
          (Fintype.card F < Module.finrank F C → Fintype.card ι ≤ Module.finrank F C + 1))) :=
  Iff.rfl

/-- **The MDS Conjecture** (B. Segre 1955; MacWilliams–Sloane 1977, Chapter 11): every linear code
`C : LinearCode F ι` over every finite field `F` and finite coordinate type `ι` satisfies
`MDSConjectureFor F ι C`. -/
@[expose] public def MDSConjecture : Prop :=
  ∀ (F : Type) [Field F] [DecidableEq F] [Fintype F]
    (ι : Type) [Fintype ι] (C : LinearCode F ι), MDSConjectureFor F ι C

/-- Defining unfolding of `InformationTheory.MDSConjecture`. -/
public theorem mdsConjecture_def :
    MDSConjecture ↔
      ∀ (F : Type) [Field F] [DecidableEq F] [Fintype F]
        (ι : Type) [Fintype ι] (C : LinearCode F ι), MDSConjectureFor F ι C :=
  Iff.rfl

/-- Characterization of `InformationTheory.MDSConjecture`. -/
public theorem mdsConjecture_iff :
    MDSConjecture ↔
      ∀ (F : Type) [Field F] [DecidableEq F] [Fintype F]
        (ι : Type) [Fintype ι] (C : LinearCode F ι), MDSConjectureFor F ι C :=
  Iff.rfl

end Conjecture

section ConditionalConsequences

variable {F ι : Type*} [Field F] [DecidableEq F] [Fintype F] [Fintype ι] {C : LinearCode F ι}

/-- Monomial equivalence preserves `MDSConjectureFor`. -/
public theorem mdsConjectureFor_iff_of_isMonomialEquivalent {κ : Type*} [Fintype κ]
    {D : LinearCode F κ} (h : IsMonomialEquivalent C D) :
    MDSConjectureFor F ι C ↔ MDSConjectureFor F κ D := by
  have hcard : Fintype.card ι = Fintype.card κ := by
    obtain ⟨_, e, _⟩ := isMonomialEquivalent_iff.mp h
    exact Fintype.card_congr e
  have hfin : Module.finrank F C = Module.finrank F D := h.finrank_eq
  rw [mdsConjectureFor_def, mdsConjectureFor_def, h.isMDS_iff, hfin, hcard]

/-- Reindexing coordinates preserves `MDSConjectureFor`. -/
public theorem mdsConjectureFor_reindex_iff {κ : Type*} [Fintype κ]
    (C : LinearCode F ι) (e : κ ≃ ι) :
    MDSConjectureFor F κ (reindex C e) ↔ MDSConjectureFor F ι C :=
  mdsConjectureFor_iff_of_isMonomialEquivalent
    (isPermutationEquivalent_reindex C e).isMonomialEquivalent

/-- Conditional on `MDSConjectureFor F ι C`, an MDS code `C` with `2 ≤ Module.finrank F C` and
`Module.finrank F C ≤ Fintype.card F` satisfies the exact Segre piecewise block-length bound. -/
public theorem MDSConjectureFor.card_le_of_two_le_finrank_of_finrank_le_card
    (h : MDSConjectureFor F ι C) (hmds : IsMDS C)
    (hk2 : 2 ≤ Module.finrank F C) (hkq : Module.finrank F C ≤ Fintype.card F) :
    Fintype.card ι ≤
      if ringChar F = 2 ∧
          (Module.finrank F C = 3 ∨ Module.finrank F C = Fintype.card F - 1) then
        Fintype.card F + 2
      else
        Fintype.card F + 1 :=
  (h hmds).1 ⟨hk2, hkq⟩

/-- Conditional on `MDSConjectureFor F ι C`, an MDS code `C` in characteristic `≠ 2` with
`2 ≤ Module.finrank F C ≤ Fintype.card F` satisfies `Fintype.card ι ≤ Fintype.card F + 1`. -/
public theorem MDSConjectureFor.card_le_add_one_of_ringChar_ne_two
    (h : MDSConjectureFor F ι C) (hmds : IsMDS C) (hchar : ringChar F ≠ 2)
    (hk2 : 2 ≤ Module.finrank F C) (hkq : Module.finrank F C ≤ Fintype.card F) :
    Fintype.card ι ≤ Fintype.card F + 1 := by
  have hle := h.card_le_of_two_le_finrank_of_finrank_le_card hmds hk2 hkq
  simpa [hchar] using hle

/-- Conditional on `MDSConjectureFor F ι C`, every MDS code `C` with `2 ≤ Module.finrank F C` and
`Module.finrank F C ≤ Fintype.card F` satisfies `Fintype.card ι ≤ Fintype.card F + 2`. -/
public theorem MDSConjectureFor.card_le_add_two
    (h : MDSConjectureFor F ι C) (hmds : IsMDS C)
    (hk2 : 2 ≤ Module.finrank F C) (hkq : Module.finrank F C ≤ Fintype.card F) :
    Fintype.card ι ≤ Fintype.card F + 2 := by
  have hle := h.card_le_of_two_le_finrank_of_finrank_le_card hmds hk2 hkq
  split_ifs at hle <;> omega

/-- Subtracted form of `MDSConjectureFor.card_le_add_two`: conditional on `MDSConjectureFor F ι C`,
if `IsMDS C`, `2 ≤ Module.finrank F C`, and `Module.finrank F C ≤ Fintype.card F`, then
`Fintype.card ι - 2 ≤ Fintype.card F`. -/
public theorem MDSConjectureFor.sub_two_le_card
    (h : MDSConjectureFor F ι C) (hmds : IsMDS C)
    (hk2 : 2 ≤ Module.finrank F C) (hkq : Module.finrank F C ≤ Fintype.card F) :
    Fintype.card ι - 2 ≤ Fintype.card F := by
  have hle := h.card_le_add_two hmds hk2 hkq
  omega

/-- Conditional on `MDSConjectureFor F ι C`, if `IsMDS C` and
`Module.finrank F C + 2 ≤ Fintype.card ι` (i.e., `n > k + 1`), then
`Module.finrank F C ≤ Fintype.card F`. -/
public theorem MDSConjectureFor.finrank_le_card_of_add_two_le_card
    (h : MDSConjectureFor F ι C) (hmds : IsMDS C)
    (hnk : Module.finrank F C + 2 ≤ Fintype.card ι) :
    Module.finrank F C ≤ Fintype.card F := by
  by_contra hlt
  have h2 := (h hmds).2 (Nat.lt_of_not_le hlt)
  omega

/-- Conditional on `MDSConjectureFor F ι C`, if `IsMDS C`, `2 ≤ Module.finrank F C`, and
`Module.finrank F C + 2 ≤ Fintype.card ι` (i.e., `n > k + 1`), then
`Fintype.card ι ≤ Fintype.card F + 2`. -/
public theorem MDSConjectureFor.card_le_add_two_of_add_two_le_card
    (h : MDSConjectureFor F ι C) (hmds : IsMDS C)
    (hk2 : 2 ≤ Module.finrank F C) (hnk : Module.finrank F C + 2 ≤ Fintype.card ι) :
    Fintype.card ι ≤ Fintype.card F + 2 :=
  h.card_le_add_two hmds hk2 (h.finrank_le_card_of_add_two_le_card hmds hnk)

/-- Subtracted form of `MDSConjectureFor.card_le_add_two_of_add_two_le_card`: conditional on
`MDSConjectureFor F ι C`, if `IsMDS C`, `2 ≤ Module.finrank F C`, and
`Module.finrank F C + 2 ≤ Fintype.card ι`, then `Fintype.card ι - 2 ≤ Fintype.card F`. -/
public theorem MDSConjectureFor.sub_two_le_card_of_add_two_le_card
    (h : MDSConjectureFor F ι C) (hmds : IsMDS C)
    (hk2 : 2 ≤ Module.finrank F C) (hnk : Module.finrank F C + 2 ≤ Fintype.card ι) :
    Fintype.card ι - 2 ≤ Fintype.card F := by
  have hle := h.card_le_add_two_of_add_two_le_card hmds hk2 hnk
  omega

/-- Combined conditional consequence of `MDSConjectureFor F ι C` when `IsMDS C`,
`2 ≤ Module.finrank F C`, and `Module.finrank F C + 2 ≤ Fintype.card ι`: both
`Module.finrank F C ≤ Fintype.card F` and `Fintype.card ι ≤ Fintype.card F + 2` hold. -/
public theorem MDSConjectureFor.finrank_le_card_and_card_le_add_two_of_add_two_le_card
    (h : MDSConjectureFor F ι C) (hmds : IsMDS C)
    (hk2 : 2 ≤ Module.finrank F C) (hnk : Module.finrank F C + 2 ≤ Fintype.card ι) :
    Module.finrank F C ≤ Fintype.card F ∧ Fintype.card ι ≤ Fintype.card F + 2 :=
  ⟨h.finrank_le_card_of_add_two_le_card hmds hnk,
    h.card_le_add_two_of_add_two_le_card hmds hk2 hnk⟩

end ConditionalConsequences

/-- Assuming the global `MDSConjecture`, every linear code `C : LinearCode F ι` over a finite field
`F : Type` and arbitrary finite coordinate type `ι : Type*` satisfies `MDSConjectureFor F ι C`. -/
public theorem MDSConjecture.mdsConjectureFor {F : Type} [Field F] [DecidableEq F] [Fintype F]
    {ι : Type*} [Fintype ι] (h : MDSConjecture) (C : LinearCode F ι) :
    MDSConjectureFor F ι C := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  exact (mdsConjectureFor_reindex_iff C e).mp (h F (Fin (Fintype.card ι)) (reindex C e))

/-! ### Unconditional projective-line bound, `n - k = 2` and `k = 2` MDS bounds, and Bush bound -/

section ProjectiveLineBound

variable {F ι : Type*} [Field F] [Fintype F] [Fintype ι]

/-- **Projective-line bound for pairwise non-proportional vectors in `Fin 2 → F`**: if a family
`v : ι → Fin 2 → F` of nonzero vectors over a finite field `F` has no two distinct vectors
proportional over `F` (`∀ i j, i ≠ j → ∀ a : F, a • v i ≠ v j`), then
`Fintype.card ι ≤ Fintype.card F + 1`. -/
public theorem card_le_add_one_of_ne_zero_of_not_smul_fin_two
    {v : ι → Fin 2 → F} (hnz : ∀ i : ι, v i ≠ 0)
    (hnp : ∀ i j : ι, i ≠ j → ∀ a : F, a • v i ≠ v j) :
    Fintype.card ι ≤ Fintype.card F + 1 := by
  classical
  let s₀ : Finset ι := Finset.univ.filter fun i ↦ v i 0 = 0
  let s₁ : Finset ι := Finset.univ.filter fun i ↦ ¬ v i 0 = 0
  have hpart : s₀.card + s₁.card = Fintype.card ι := by
    simpa [s₀, s₁] using
      Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset ι)) (fun i ↦ v i 0 = 0)
  have hs₀_ne : ∀ i ∈ s₀, v i 1 ≠ 0 := by
    intro i hi h1
    have h0 : v i 0 = 0 := (Finset.mem_filter.mp hi).2
    apply hnz i
    ext r
    fin_cases r
    · exact h0
    · exact h1
  have hs₀_le : s₀.card ≤ 1 := by
    refine Finset.card_le_one.mpr fun i hi j hj ↦ ?_
    by_contra hij
    have hi0 : v i 0 = 0 := (Finset.mem_filter.mp hi).2
    have hj0 : v j 0 = 0 := (Finset.mem_filter.mp hj).2
    have hi1 : v i 1 ≠ 0 := hs₀_ne i hi
    refine hnp i j hij (v j 1 * (v i 1)⁻¹) ?_
    ext r
    fin_cases r
    · simp [hi0, hj0]
    · change v j 1 * (v i 1)⁻¹ * v i 1 = v j 1
      exact inv_mul_cancel_right₀ hi1 (v j 1)
  have hs₁_le : s₁.card ≤ Fintype.card F := by
    let f : ι → F := fun i ↦ v i 1 * (v i 0)⁻¹
    have hinj : Set.InjOn f s₁ := by
      intro i hi j hj hfij
      by_contra hij
      have hi0 : v i 0 ≠ 0 := (Finset.mem_filter.mp hi).2
      have hj0 : v j 0 ≠ 0 := (Finset.mem_filter.mp hj).2
      have hslope : v i 1 * (v i 0)⁻¹ = v j 1 * (v j 0)⁻¹ := hfij
      refine hnp i j hij (v j 0 * (v i 0)⁻¹) ?_
      ext r
      fin_cases r
      · change v j 0 * (v i 0)⁻¹ * v i 0 = v j 0
        exact inv_mul_cancel_right₀ hi0 (v j 0)
      · change v j 0 * (v i 0)⁻¹ * v i 1 = v j 1
        calc v j 0 * (v i 0)⁻¹ * v i 1
            = v j 0 * (v i 1 * (v i 0)⁻¹) := by ring
          _ = v j 0 * (v j 1 * (v j 0)⁻¹) := by rw [hslope]
          _ = v j 1 * (v j 0)⁻¹ * v j 0 := by ring
          _ = v j 1 := inv_mul_cancel_right₀ hj0 (v j 1)
    simpa using Finset.card_le_card_of_injOn f (fun _ _ ↦ Finset.mem_univ _) hinj
  omega

end ProjectiveLineBound

section ZeroCoordinatesMDS

variable {F ι : Type*} [Field F] [DecidableEq F] [Fintype ι] {C : LinearCode F ι}

/-- In an MDS linear code `C`, any codeword `w ∈ C` that vanishes on at least `Module.finrank F C`
coordinates must be `0`. -/
public theorem eq_zero_of_isMDS_of_finrank_le_card_zero
    (hmds : IsMDS C) {w : ι → F} (hw : w ∈ C) {Z : Finset ι}
    (hZ : ∀ m ∈ Z, w m = 0) (hcard : Module.finrank F C ≤ Z.card) :
    w = 0 := by
  by_contra hw0
  classical
  have hd : (C : Set (ι → F)).hammingMinDist ≤ hammingNorm w :=
    Set.hammingMinDist_le_hammingNorm C.zero_mem hw hw0
  have hsub : Z ⊆ Finset.univ.filter (fun m : ι ↦ w m = 0) :=
    fun m hm ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ m, hZ m hm⟩
  have hZle : Z.card ≤ (Finset.univ.filter (fun m : ι ↦ w m = 0)).card :=
    Finset.card_le_card hsub
  have hpart :=
    Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset ι)) (fun m : ι ↦ w m = 0)
  rw [Finset.card_univ] at hpart
  have hwt : hammingNorm w = (Finset.univ.filter (fun m : ι ↦ ¬ w m = 0)).card := rfl
  have hsing := hmds.finrank_add_hammingMinDist
  omega

end ZeroCoordinatesMDS

section UnconditionalMDSBounds

variable {F ι : Type*} [Field F] [DecidableEq F] [Fintype F] [Fintype ι] {C : LinearCode F ι}

/-- **Unconditional MDS length bound for codimension `n - k = 2`**: every MDS linear code `C` over a
finite field `F` with `Fintype.card ι - Module.finrank F C = 2` (equivalently, minimum Hamming
distance `3`) satisfies `Fintype.card ι ≤ Fintype.card F + 1`. -/
public theorem card_le_add_one_of_isMDS_of_sub_finrank_eq_two
    (hmds : IsMDS C) (hcodim : Fintype.card ι - Module.finrank F C = 2) :
    Fintype.card ι ≤ Fintype.card F + 1 := by
  obtain ⟨H, hH, -⟩ := LinearCode.exists_isParityCheckMatrix C
  have hd3 : 3 ≤ (C : Set (ι → F)).hammingMinDist := by
    rw [hmds.hammingMinDist_eq, hcodim]
  obtain ⟨hcol, hnp⟩ :=
    (LinearCode.three_le_hammingMinDist_iff_col_ne_zero_and_not_smul hmds.ne_bot hH).mp hd3
  let e : Fin 2 ≃ Fin (Fintype.card ι - Module.finrank F C) := finCongr hcodim.symm
  let v : ι → Fin 2 → F := fun i r ↦ H.col i (e r)
  refine card_le_add_one_of_ne_zero_of_not_smul_fin_two (v := v) (fun i h0 ↦ hcol i ?_)
    (fun i j hij a ha ↦ hnp i j hij ⟨a, ?_⟩)
  · ext r
    simpa [v] using congrFun h0 (e.symm r)
  · ext r
    simpa [v] using congrFun ha (e.symm r)

/-- **Unconditional MDS length bound for dimension `k = 2`**: every `2`-dimensional MDS linear code
`C` over a finite field `F` satisfies `Fintype.card ι ≤ Fintype.card F + 1`. -/
public theorem card_le_add_one_of_isMDS_of_finrank_eq_two
    (hmds : IsMDS C) (hk : Module.finrank F C = 2) :
    Fintype.card ι ≤ Fintype.card F + 1 := by
  by_cases htop : C = ⊤
  · have hcard : Fintype.card ι = 2 := by
      rw [← Module.finrank_fintype_fun_eq_card F, ← finrank_top F (ι → F), ← htop, hk]
    have hq : 1 < Fintype.card F := Fintype.one_lt_card
    omega
  · have hdual : IsMDS C.euclideanDual := hmds.euclideanDual htop
    have hcodim : Fintype.card ι - Module.finrank F C.euclideanDual = 2 := by
      have hsum := Submodule.finrank_add_finrank_euclideanDual C
      omega
    exact card_le_add_one_of_isMDS_of_sub_finrank_eq_two hdual hcodim

/-- **Bush's bound (1952)**: if `C` is an MDS linear code over a finite field `F` with
`Module.finrank F C + 2 ≤ Fintype.card ι` (i.e., `n ≥ k + 2`, equivalently minimum distance
`d ≥ 3`), then `Module.finrank F C + 1 ≤ Fintype.card F`. -/
public theorem finrank_add_one_le_card_of_isMDS_of_add_two_le_card
    (hmds : IsMDS C) (hnk : Module.finrank F C + 2 ≤ Fintype.card ι) :
    Module.finrank F C + 1 ≤ Fintype.card F := by
  classical
  obtain ⟨s, -, hs⟩ := exists_isInformationSet C
  let _ := Fintype.ofFinite s
  have hs_card : s.toFinset.card = Module.finrank F C := by
    rw [← Set.ncard_eq_toFinset_card', hs.ncard_eq_finrank]
  have hsc_card : 1 < s.toFinsetᶜ.card := by
    have hcompl := Finset.card_compl s.toFinset
    omega
  obtain ⟨j₁, j₂, hj₁, hj₂, hj₁₂⟩ := Finset.one_lt_card_iff.mp hsc_card
  have hj₁s : j₁ ∉ s := by simpa using Finset.mem_compl.mp hj₁
  have hj₂s : j₂ ∉ s := by simpa using Finset.mem_compl.mp hj₂
  let x : s → C := fun i ↦ hs.equiv.symm (Pi.single i 1)
  have hx_on_s : ∀ (i p : s), (x i : ι → F) p.val = if p = i then 1 else 0 := by
    intro i p
    have hval := hs.equiv_symm_apply (Pi.single i (1 : F)) p
    rw [hval]
    simp [Pi.single_apply]
  have hx_ne_zero : ∀ (i : s) {j : ι}, j ∉ s → (x i : ι → F) j ≠ 0 := by
    intro i j hjs h0
    let Z : Finset ι := insert j (s.toFinset.erase i.val)
    have hi_mem : i.val ∈ s.toFinset := Set.mem_toFinset.mpr i.property
    have hj_notMem : j ∉ s.toFinset.erase i.val :=
      fun h ↦ hjs (Set.mem_toFinset.mp (Finset.mem_of_mem_erase h))
    have hZ_card : Z.card = Module.finrank F C := by
      rw [Finset.card_insert_of_notMem hj_notMem, Finset.card_erase_of_mem hi_mem, hs_card]
      have : 1 ≤ s.toFinset.card := hs_card ▸ Finset.card_pos.mpr ⟨i.val, hi_mem⟩
      omega
    have hZ_zero : ∀ m ∈ Z, (x i : ι → F) m = 0 := by
      intro m hm
      rcases Finset.mem_insert.mp hm with rfl | hm'
      · exact h0
      · obtain ⟨hmi, hms⟩ := Finset.mem_erase.mp hm'
        have hne : (⟨m, Set.mem_toFinset.mp hms⟩ : s) ≠ i := fun h ↦ hmi (congrArg Subtype.val h)
        simpa [hne] using hx_on_s i ⟨m, Set.mem_toFinset.mp hms⟩
    have hx0 := eq_zero_of_isMDS_of_finrank_le_card_zero hmds (x i).property hZ_zero hZ_card.ge
    have hx1 : (x i : ι → F) i.val = 1 := by simpa using hx_on_s i i
    rw [hx0, Pi.zero_apply] at hx1
    exact zero_ne_one hx1
  let ψ : s → {a : F // a ≠ 0} := fun i ↦
    ⟨(x i : ι → F) j₂ * ((x i : ι → F) j₁)⁻¹,
      mul_ne_zero (hx_ne_zero i hj₂s) (inv_ne_zero (hx_ne_zero i hj₁s))⟩
  have hψ_inj : Function.Injective ψ := by
    intro i₁ i₂ hψ
    by_contra hi₁₂
    have hslope :
        (x i₁ : ι → F) j₂ * ((x i₁ : ι → F) j₁)⁻¹ =
          (x i₂ : ι → F) j₂ * ((x i₂ : ι → F) j₁)⁻¹ :=
      congrArg Subtype.val hψ
    let a : F := (x i₁ : ι → F) j₁ * ((x i₂ : ι → F) j₁)⁻¹
    let z : ι → F := (x i₁ : ι → F) - a • (x i₂ : ι → F)
    have hz_mem : z ∈ C := C.sub_mem (x i₁).property (C.smul_mem a (x i₂).property)
    let S₀ : Finset ι := (s.toFinset.erase i₁.val).erase i₂.val
    let Z : Finset ι := insert j₁ (insert j₂ S₀)
    have hi₁_mem : i₁.val ∈ s.toFinset := Set.mem_toFinset.mpr i₁.property
    have hi₂_mem : i₂.val ∈ s.toFinset.erase i₁.val :=
      Finset.mem_erase.mpr ⟨fun h ↦ hi₁₂ (Subtype.ext h.symm), Set.mem_toFinset.mpr i₂.property⟩
    have hj₂_notMem : j₂ ∉ S₀ := fun h ↦
      hj₂s (Set.mem_toFinset.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h)))
    have hj₁_notMem : j₁ ∉ insert j₂ S₀ := by
      rw [Finset.mem_insert, not_or]
      exact ⟨hj₁₂, fun h ↦
        hj₁s (Set.mem_toFinset.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h)))⟩
    have hZ_card : Z.card = Module.finrank F C := by
      have h2le : 2 ≤ s.toFinset.card :=
        Finset.one_lt_card_iff.mpr ⟨i₁.val, i₂.val, hi₁_mem, Set.mem_toFinset.mpr i₂.property,
          fun h ↦ hi₁₂ (Subtype.ext h)⟩
      rw [Finset.card_insert_of_notMem hj₁_notMem, Finset.card_insert_of_notMem hj₂_notMem,
        Finset.card_erase_of_mem hi₂_mem, Finset.card_erase_of_mem hi₁_mem]
      omega
    have hZ_zero : ∀ m ∈ Z, z m = 0 := by
      intro m hm
      rcases Finset.mem_insert.mp hm with rfl | hm₁
      · change (x i₁ : ι → F) m - a * (x i₂ : ι → F) m = 0
        have hcancel : a * (x i₂ : ι → F) m = (x i₁ : ι → F) m :=
          inv_mul_cancel_right₀ (hx_ne_zero i₂ hj₁s) ((x i₁ : ι → F) m)
        rw [hcancel, sub_self]
      · rcases Finset.mem_insert.mp hm₁ with rfl | hm₂
        · change (x i₁ : ι → F) m - a * (x i₂ : ι → F) m = 0
          have hcancel : a * (x i₂ : ι → F) m = (x i₁ : ι → F) m := by
            calc a * (x i₂ : ι → F) m
                = (x i₁ : ι → F) j₁ * ((x i₂ : ι → F) m * ((x i₂ : ι → F) j₁)⁻¹) := by
                    dsimp [a]; ring
              _ = (x i₁ : ι → F) j₁ * ((x i₁ : ι → F) m * ((x i₁ : ι → F) j₁)⁻¹) := by
                    rw [← hslope]
              _ = (x i₁ : ι → F) m * ((x i₁ : ι → F) j₁)⁻¹ * (x i₁ : ι → F) j₁ := by ring
              _ = (x i₁ : ι → F) m :=
                    inv_mul_cancel_right₀ (hx_ne_zero i₁ hj₁s) ((x i₁ : ι → F) m)
          rw [hcancel, sub_self]
        · obtain ⟨hmi₂, hm'⟩ := Finset.mem_erase.mp hm₂
          obtain ⟨hmi₁, hms⟩ := Finset.mem_erase.mp hm'
          have hne₁ : (⟨m, Set.mem_toFinset.mp hms⟩ : s) ≠ i₁ :=
            fun h ↦ hmi₁ (congrArg Subtype.val h)
          have hne₂ : (⟨m, Set.mem_toFinset.mp hms⟩ : s) ≠ i₂ :=
            fun h ↦ hmi₂ (congrArg Subtype.val h)
          have hx₁m : (x i₁ : ι → F) m = 0 := by
            simpa [hne₁] using hx_on_s i₁ ⟨m, Set.mem_toFinset.mp hms⟩
          have hx₂m : (x i₂ : ι → F) m = 0 := by
            simpa [hne₂] using hx_on_s i₂ ⟨m, Set.mem_toFinset.mp hms⟩
          change (x i₁ : ι → F) m - a * (x i₂ : ι → F) m = 0
          simp [hx₁m, hx₂m]
    have hz0 := eq_zero_of_isMDS_of_finrank_le_card_zero hmds hz_mem hZ_zero hZ_card.ge
    have hz_i₁ : z i₁.val = 1 := by
      have hx₁ : (x i₁ : ι → F) i₁.val = 1 := by simpa using hx_on_s i₁ i₁
      have hx₂ : (x i₂ : ι → F) i₁.val = 0 := by simpa [hi₁₂] using hx_on_s i₂ i₁
      change (x i₁ : ι → F) i₁.val - a * (x i₂ : ι → F) i₁.val = 1
      simp [hx₁, hx₂]
    rw [hz0, Pi.zero_apply] at hz_i₁
    exact zero_ne_one hz_i₁
  have hcard_le : Fintype.card s ≤ Fintype.card {a : F // a ≠ 0} :=
    Fintype.card_le_of_injective ψ hψ_inj
  have hs_fintype : Fintype.card s = Module.finrank F C := by
    rw [Set.fintypeCard_eq_ncard, hs.ncard_eq_finrank]
  have hunit_card : Fintype.card {a : F // a ≠ 0} = Fintype.card F - 1 := by
    simp
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  omega

/-- Contrapositive form of **Bush's bound**: if `C` is an MDS linear code over a finite field `F`
with `Fintype.card F ≤ Module.finrank F C`, then `Fintype.card ι ≤ Module.finrank F C + 1`. -/
public theorem card_le_finrank_add_one_of_isMDS_of_card_le_finrank
    (hmds : IsMDS C) (hqk : Fintype.card F ≤ Module.finrank F C) :
    Fintype.card ι ≤ Module.finrank F C + 1 := by
  by_contra hlt
  have hbush := finrank_add_one_le_card_of_isMDS_of_add_two_le_card hmds (by omega)
  omega

/-- **Dual Bush bound**: if `C` is an MDS linear code over a finite field `F` with
`2 ≤ Module.finrank F C`, then `Fintype.card ι - Module.finrank F C + 1 ≤ Fintype.card F`
(equivalently, `(C : Set (ι → F)).hammingMinDist ≤ Fintype.card F`). -/
public theorem sub_finrank_add_one_le_card_of_isMDS_of_two_le_finrank
    (hmds : IsMDS C) (hk2 : 2 ≤ Module.finrank F C) :
    Fintype.card ι - Module.finrank F C + 1 ≤ Fintype.card F := by
  by_cases hnk : Module.finrank F C + 2 ≤ Fintype.card ι
  · have htop : C ≠ ⊤ := by
      intro h
      have hdim : Module.finrank F C = Fintype.card ι := by
        rw [h, finrank_top, Module.finrank_fintype_fun_eq_card]
      omega
    have hdual : IsMDS C.euclideanDual := hmds.euclideanDual htop
    have hdim_dual : Module.finrank F C.euclideanDual = Fintype.card ι - Module.finrank F C := by
      have hsum := Submodule.finrank_add_finrank_euclideanDual C
      omega
    have hbush_dual := finrank_add_one_le_card_of_isMDS_of_add_two_le_card hdual (by omega)
    omega
  · have hq : 1 < Fintype.card F := Fintype.one_lt_card
    omega

/-- Block-length form of the **dual Bush bound**: if `C` is an MDS linear code over a finite field
`F` with `2 ≤ Module.finrank F C`, then
`Fintype.card ι ≤ Fintype.card F + Module.finrank F C - 1`. -/
public theorem card_le_add_finrank_sub_one_of_isMDS_of_two_le_finrank
    (hmds : IsMDS C) (hk2 : 2 ≤ Module.finrank F C) :
    Fintype.card ι ≤ Fintype.card F + Module.finrank F C - 1 := by
  have hle : Module.finrank F C ≤ Fintype.card ι := by
    simpa only [Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le C
  have hbush := sub_finrank_add_one_le_card_of_isMDS_of_two_le_finrank hmds hk2
  omega

/-- Unconditional `k = 3` specialization of the dual Bush bound: every `3`-dimensional MDS linear
code `C` over a finite field `F` satisfies `Fintype.card ι ≤ Fintype.card F + 2`. -/
public theorem card_le_add_two_of_isMDS_of_finrank_eq_three
    (hmds : IsMDS C) (hk : Module.finrank F C = 3) :
    Fintype.card ι ≤ Fintype.card F + 2 := by
  have h := card_le_add_finrank_sub_one_of_isMDS_of_two_le_finrank hmds (by omega)
  omega

end UnconditionalMDSBounds

/-! ### Unconditional special cases of `MDSConjectureFor` -/

section UnconditionalSpecialCases

variable {F ι : Type*} [Field F] [DecidableEq F] [Fintype F] [Fintype ι] {C : LinearCode F ι}

/-- Any linear code `C` that is not MDS vacuously satisfies `MDSConjectureFor F ι C`. -/
theorem mdsConjectureFor_of_not_isMDS (h : ¬ IsMDS C) : MDSConjectureFor F ι C :=
  fun hmds ↦ (h hmds).elim

/-- Unconditional dimension `k ≤ 1` case: every linear code `C` with `Module.finrank F C ≤ 1`
satisfies `MDSConjectureFor F ι C`. -/
theorem mdsConjectureFor_of_finrank_le_one (hk : Module.finrank F C ≤ 1) :
    MDSConjectureFor F ι C := by
  intro _
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  exact ⟨fun ⟨hk2, _⟩ ↦ by omega, fun hlt ↦ by omega⟩

/-- Unconditional trivial-length `n ≤ k + 1` case: every linear code `C` with
`Fintype.card ι ≤ Module.finrank F C + 1` satisfies `MDSConjectureFor F ι C`. -/
theorem mdsConjectureFor_of_card_le_finrank_add_one
    (hn : Fintype.card ι ≤ Module.finrank F C + 1) :
    MDSConjectureFor F ι C := by
  intro _
  refine ⟨fun ⟨_, hkq⟩ ↦ ?_, fun _ ↦ hn⟩
  split_ifs <;> omega

/-- Unconditional dimension `k = 2` case: every `2`-dimensional linear code `C` over a finite field
`F` satisfies `MDSConjectureFor F ι C`. -/
theorem mdsConjectureFor_of_finrank_eq_two (hk : Module.finrank F C = 2) :
    MDSConjectureFor F ι C := by
  intro hmds
  have hle := card_le_add_one_of_isMDS_of_finrank_eq_two hmds hk
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  refine ⟨fun _ ↦ ?_, fun hlt ↦ by omega⟩
  split_ifs <;> omega

/-- Unconditional codimension `n - k = 2` case: every linear code `C` over a finite field `F` with
`Fintype.card ι - Module.finrank F C = 2` satisfies `MDSConjectureFor F ι C`. -/
theorem mdsConjectureFor_of_sub_finrank_eq_two
    (hcodim : Fintype.card ι - Module.finrank F C = 2) :
    MDSConjectureFor F ι C := by
  intro hmds
  have hle := card_le_add_one_of_isMDS_of_sub_finrank_eq_two hmds hcodim
  have hdim_le : Module.finrank F C ≤ Fintype.card ι := by
    simpa only [Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le C
  have hbush := finrank_add_one_le_card_of_isMDS_of_add_two_le_card hmds (by omega)
  refine ⟨fun _ ↦ ?_, fun hlt ↦ by omega⟩
  split_ifs <;> omega

/-- Unconditional high-dimension `q ≤ k` case (via Bush's bound): every linear code `C` over a
finite field `F` with `Fintype.card F ≤ Module.finrank F C` satisfies `MDSConjectureFor F ι C`. -/
theorem mdsConjectureFor_of_card_le_finrank (hqk : Fintype.card F ≤ Module.finrank F C) :
    MDSConjectureFor F ι C := by
  intro hmds
  exact mdsConjectureFor_of_card_le_finrank_add_one
    (card_le_finrank_add_one_of_isMDS_of_card_le_finrank hmds hqk) hmds

/-- The ambient full word space `⊤ : LinearCode F ι` unconditionally satisfies
`MDSConjectureFor F ι ⊤`. -/
theorem mdsConjectureFor_top : MDSConjectureFor F ι (⊤ : LinearCode F ι) := by
  refine mdsConjectureFor_of_card_le_finrank_add_one ?_
  rw [finrank_top, Module.finrank_fintype_fun_eq_card]
  omega

/-- The repetition code `repetitionCode F ι` unconditionally satisfies
`MDSConjectureFor F ι (repetitionCode F ι)`. -/
theorem mdsConjectureFor_repetitionCode :
    MDSConjectureFor F ι (repetitionCode F ι) := by
  by_cases hι : Nonempty ι
  · exact mdsConjectureFor_of_finrank_le_one (by rw [finrank_repetitionCode])
  · have : IsEmpty ι := not_nonempty_iff.mp hι
    refine mdsConjectureFor_of_card_le_finrank_add_one ?_
    simp [Fintype.card_eq_zero]

/-- The single-parity-check code `singleParityCheckCode F ι` unconditionally satisfies
`MDSConjectureFor F ι (singleParityCheckCode F ι)`. -/
theorem mdsConjectureFor_singleParityCheckCode :
    MDSConjectureFor F ι (singleParityCheckCode F ι) := by
  by_cases hι : Nonempty ι
  · refine mdsConjectureFor_of_card_le_finrank_add_one ?_
    rw [finrank_singleParityCheckCode]
    have : 1 ≤ Fintype.card ι := Fintype.card_pos
    omega
  · have : IsEmpty ι := not_nonempty_iff.mp hι
    refine mdsConjectureFor_of_card_le_finrank_add_one ?_
    simp [Fintype.card_eq_zero]

end UnconditionalSpecialCases

end InformationTheory
