/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Geometry.Euclidean.OrderType.Defs
public import Mathlib.Analysis.Convex.Independent

import Mathlib.Analysis.Convex.Between

/-!
# Finite Point Sets in Convex Position and Distance to Convexity

This module defines convex position (`EuclideanSpace.IsInConvexPositionSet`),
$\varepsilon$-closeness (`EuclideanSpace.IsEpsCloseToConvexPosition`), $\varepsilon$-farness
(`EuclideanSpace.IsEpsFarFromConvexPosition`), and maximum convex subset cardinality
(`EuclideanSpace.maxConvexSubsetCard`) for finite point configurations in
`EuclideanSpace ℝ (Fin d)`:

1. **Convex position of finite point sets**:
   `EuclideanSpace.IsInConvexPositionSet`, vertex characterization
   `EuclideanSpace.isInConvexPositionSet_iff_notMem_convexHull_erase`, subset heredity
   `EuclideanSpace.IsInConvexPositionSet.subset`, small-cardinality base cases
   `EuclideanSpace.isInConvexPositionSet_of_card_le_one`, and affine-equivalence invariance
   `EuclideanSpace.isInConvexPositionSet_map_affineEquiv_iff`.
2. **$\varepsilon$-closeness, $\varepsilon$-farness, and maximum convex subsets**:
   `EuclideanSpace.IsEpsCloseToConvexPosition`, `EuclideanSpace.IsEpsFarFromConvexPosition`,
   `EuclideanSpace.maxConvexSubsetCard`, attainment of the maximum convex subset size
   `EuclideanSpace.exists_subset_isInConvexPositionSet_card_eq`, and characterization via maximum
   convex subset size `EuclideanSpace.isEpsCloseToConvexPosition_iff_sub_le_maxConvexSubsetCard`.

## Main declarations

* `EuclideanSpace.IsInConvexPositionSet`, `EuclideanSpace.isInConvexPositionSet_def`,
  `EuclideanSpace.isInConvexPositionSet_iff_notMem_convexHull_erase`,
  `EuclideanSpace.IsInConvexPositionSet.subset`,
  `EuclideanSpace.isInConvexPositionSet_of_card_le_one`,
  `EuclideanSpace.isInConvexPositionSet_fin_zero`,
  `EuclideanSpace.isInConvexPositionSet_map_affineEquiv_iff`
* `EuclideanSpace.IsEpsCloseToConvexPosition`, `EuclideanSpace.isEpsCloseToConvexPosition_def`,
  `EuclideanSpace.isEpsCloseToConvexPosition_iff`,
  `EuclideanSpace.IsInConvexPositionSet.isEpsCloseToConvexPosition`
* `EuclideanSpace.IsEpsFarFromConvexPosition`, `EuclideanSpace.isEpsFarFromConvexPosition_def`,
  `EuclideanSpace.isEpsFarFromConvexPosition_iff`,
  `EuclideanSpace.isEpsFarFromConvexPosition_iff_not_isEpsCloseToConvexPosition`,
  `EuclideanSpace.IsEpsFarFromConvexPosition.not_isInConvexPositionSet`
* `EuclideanSpace.maxConvexSubsetCard`, `EuclideanSpace.maxConvexSubsetCard_def`,
  `EuclideanSpace.maxConvexSubsetCard_le`, `EuclideanSpace.le_maxConvexSubsetCard`,
  `EuclideanSpace.exists_subset_isInConvexPositionSet_card_eq`,
  `EuclideanSpace.isEpsCloseToConvexPosition_iff_sub_le_maxConvexSubsetCard`

## References

* Adrian Dumitrescu, *Two-sided convexity testing with certificates*, arXiv:2302.07423 (2023)
  (source licensed under CC BY 4.0).
-/

public section

namespace EuclideanSpace

open Set Finset PaperLib.EuclideanSpace

section ConvexPosition

variable {d : ℕ}

/-- A finite point set `P : Finset (EuclideanSpace ℝ (Fin d))` is in *convex position* if its
points are convexly independent over `ℝ`, i.e., no point of `P` lies in the convex hull of the
remaining points of `P`. -/
def IsInConvexPositionSet (P : Finset (EuclideanSpace ℝ (Fin d))) : Prop :=
  ConvexIndependent ℝ
    (fun x : (P : Set (EuclideanSpace ℝ (Fin d))) ↦ (x : EuclideanSpace ℝ (Fin d)))

/-- Definitional unfolding of `EuclideanSpace.IsInConvexPositionSet`. -/
lemma isInConvexPositionSet_def (P : Finset (EuclideanSpace ℝ (Fin d))) :
    IsInConvexPositionSet P =
      ConvexIndependent ℝ
        (fun x : (P : Set (EuclideanSpace ℝ (Fin d))) ↦ (x : EuclideanSpace ℝ (Fin d))) := by
  rfl

/-- A finite set `P` in `EuclideanSpace ℝ (Fin d)` is in convex position if and only if no point
`p ∈ P` lies in `convexHull ℝ (P.erase p)`. -/
@[simp, grind =]
theorem isInConvexPositionSet_iff_notMem_convexHull_erase
    (P : Finset (EuclideanSpace ℝ (Fin d))) :
    IsInConvexPositionSet P ↔
      ∀ p ∈ P,
        p ∉ convexHull ℝ
          ((P.erase p : Finset (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d))) := by
  classical
  rw [isInConvexPositionSet_def, convexIndependent_set_iff_notMem_convexHull_sdiff]
  refine forall₂_congr fun p _ ↦ ?_
  rw [Finset.coe_erase]

/-- Every subset of a finite set in convex position is in convex position. -/
theorem IsInConvexPositionSet.subset {P Q : Finset (EuclideanSpace ℝ (Fin d))}
    (hQ : IsInConvexPositionSet Q) (hPQ : P ⊆ Q) :
    IsInConvexPositionSet P := by
  rw [isInConvexPositionSet_def] at hQ ⊢
  let emb : (P : Set (EuclideanSpace ℝ (Fin d))) ↪ (Q : Set (EuclideanSpace ℝ (Fin d))) :=
    ⟨fun x ↦ ⟨x.val, hPQ x.property⟩, fun x y h ↦ Subtype.ext (Subtype.mk.inj h)⟩
  exact hQ.comp_embedding emb

/-- Every finite point set of cardinality at most `1` in `EuclideanSpace ℝ (Fin d)` is in convex
position. -/
theorem isInConvexPositionSet_of_card_le_one {P : Finset (EuclideanSpace ℝ (Fin d))}
    (hP : P.card ≤ 1) :
    IsInConvexPositionSet P := by
  rw [isInConvexPositionSet_iff_notMem_convexHull_erase]
  intro p hp
  have hempty : P.erase p = ∅ := by
    rw [← Finset.card_eq_zero, Finset.card_erase_of_mem hp]
    omega
  simp [hempty]

/-- Every finite point set in `EuclideanSpace ℝ (Fin 0)` is in convex position. -/
theorem isInConvexPositionSet_fin_zero (P : Finset (EuclideanSpace ℝ (Fin 0))) :
    IsInConvexPositionSet P := by
  refine isInConvexPositionSet_of_card_le_one ?_
  have hsub : Subsingleton (EuclideanSpace ℝ (Fin 0)) := ⟨fun x y ↦ by ext i; exact i.elim0⟩
  exact Finset.card_le_one.mpr fun x _ y _ ↦ Subsingleton.elim x y

private lemma coe_map_erase_eq [DecidableEq (EuclideanSpace ℝ (Fin d))]
    (T : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d))
    (P : Finset (EuclideanSpace ℝ (Fin d))) (p : EuclideanSpace ℝ (Fin d)) :
    (((P.map T.toEquiv.toEmbedding).erase (T p) :
      Finset (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d))) =
      T.toAffineMap '' ((P.erase p : Finset (EuclideanSpace ℝ (Fin d))) :
        Set (EuclideanSpace ℝ (Fin d))) := by
  ext x
  simp only [Finset.coe_erase, Finset.coe_map, Equiv.toEmbedding_apply,
    AffineEquiv.coe_toAffineMap, Set.mem_sdiff, Set.mem_image, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨y, hy, rfl⟩, hne⟩
    exact ⟨y, ⟨hy, fun hyp ↦ hne (hyp ▸ rfl)⟩, rfl⟩
  · rintro ⟨y, ⟨hy, hne⟩, rfl⟩
    exact ⟨⟨y, hy, rfl⟩, fun hT ↦ hne (T.injective hT)⟩

/-- Convex position of finite point sets in `EuclideanSpace ℝ (Fin d)` is invariant under any
affine equivalence `T`. -/
theorem isInConvexPositionSet_map_affineEquiv_iff
    (T : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d))
    (P : Finset (EuclideanSpace ℝ (Fin d))) :
    IsInConvexPositionSet (P.map T.toEquiv.toEmbedding) ↔ IsInConvexPositionSet P := by
  classical
  simp only [isInConvexPositionSet_iff_notMem_convexHull_erase]
  constructor
  · intro h p hp hmem
    have hmem' : T p ∈ convexHull ℝ
        (((P.map T.toEquiv.toEmbedding).erase (T p) :
          Finset (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d))) := by
      rw [coe_map_erase_eq, ← T.toAffineMap.image_convexHull]
      exact Set.mem_image_of_mem T.toAffineMap hmem
    exact h (T p) (Finset.mem_map.mpr ⟨p, hp, rfl⟩) hmem'
  · intro h q hq hmem
    rcases Finset.mem_map.mp hq with ⟨p, hp, rfl⟩
    change T p ∈ convexHull ℝ
        (((P.map T.toEquiv.toEmbedding).erase (T p) :
          Finset (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d))) at hmem
    rw [coe_map_erase_eq, ← T.toAffineMap.image_convexHull] at hmem
    rcases hmem with ⟨y, hy, hTy⟩
    exact h p hp (T.injective hTy ▸ hy)

end ConvexPosition

section DistanceToConvexity

variable {d : ℕ}

/-- A finite point set `P` of `n` points in `EuclideanSpace ℝ (Fin d)` is *`ε`-close* to convex
position if there exists `X ⊆ P` with `X.card ≤ ε * P.card` such that `P \ X` is in convex
position. -/
def IsEpsCloseToConvexPosition (P : Finset (EuclideanSpace ℝ (Fin d))) (ε : ℝ) : Prop :=
  ∃ X ⊆ P, (X.card : ℝ) ≤ ε * P.card ∧ IsInConvexPositionSet (P \ X)

/-- Definitional unfolding of `EuclideanSpace.IsEpsCloseToConvexPosition`. -/
lemma isEpsCloseToConvexPosition_def (P : Finset (EuclideanSpace ℝ (Fin d))) (ε : ℝ) :
    IsEpsCloseToConvexPosition P ε =
      (∃ X ⊆ P, (X.card : ℝ) ≤ ε * P.card ∧ IsInConvexPositionSet (P \ X)) := by
  rfl

/-- Characterization of `EuclideanSpace.IsEpsCloseToConvexPosition`. -/
@[simp, grind =]
theorem isEpsCloseToConvexPosition_iff (P : Finset (EuclideanSpace ℝ (Fin d))) (ε : ℝ) :
    IsEpsCloseToConvexPosition P ε ↔
      ∃ X ⊆ P, (X.card : ℝ) ≤ ε * P.card ∧ IsInConvexPositionSet (P \ X) :=
  Iff.rfl

/-- Every finite point set in convex position is `ε`-close to convex position for any `ε ≥ 0`. -/
theorem IsInConvexPositionSet.isEpsCloseToConvexPosition
    {P : Finset (EuclideanSpace ℝ (Fin d))} (hP : IsInConvexPositionSet P)
    {ε : ℝ} (hε : 0 ≤ ε) :
    IsEpsCloseToConvexPosition P ε := by
  refine ⟨∅, Finset.empty_subset P, ?_, by simpa using hP⟩
  simp only [Finset.card_empty, CharP.cast_eq_zero]
  positivity

/-- A finite point set `P` of `n` points in `EuclideanSpace ℝ (Fin d)` is *`ε`-far* from convex
position if there is no subset `X ⊆ P` of cardinality at most `ε * P.card` such that `P \ X` is
in convex position. -/
def IsEpsFarFromConvexPosition (P : Finset (EuclideanSpace ℝ (Fin d))) (ε : ℝ) : Prop :=
  ¬ ∃ X ⊆ P, (X.card : ℝ) ≤ ε * P.card ∧ IsInConvexPositionSet (P \ X)

/-- Definitional unfolding of `EuclideanSpace.IsEpsFarFromConvexPosition`. -/
lemma isEpsFarFromConvexPosition_def (P : Finset (EuclideanSpace ℝ (Fin d))) (ε : ℝ) :
    IsEpsFarFromConvexPosition P ε =
      (¬ ∃ X ⊆ P, (X.card : ℝ) ≤ ε * P.card ∧ IsInConvexPositionSet (P \ X)) := by
  rfl

/-- Characterization of `EuclideanSpace.IsEpsFarFromConvexPosition`. -/
@[simp, grind =]
theorem isEpsFarFromConvexPosition_iff (P : Finset (EuclideanSpace ℝ (Fin d))) (ε : ℝ) :
    IsEpsFarFromConvexPosition P ε ↔
      ¬ ∃ X ⊆ P, (X.card : ℝ) ≤ ε * P.card ∧ IsInConvexPositionSet (P \ X) :=
  Iff.rfl

/-- A finite point set `P` is `ε`-far from convex position if and only if it is not `ε`-close
to convex position. -/
theorem isEpsFarFromConvexPosition_iff_not_isEpsCloseToConvexPosition
    (P : Finset (EuclideanSpace ℝ (Fin d))) (ε : ℝ) :
    IsEpsFarFromConvexPosition P ε ↔ ¬ IsEpsCloseToConvexPosition P ε :=
  Iff.rfl

/-- If `P` is `ε`-far from convex position with `0 ≤ ε`, then `P` is not in convex position. -/
theorem IsEpsFarFromConvexPosition.not_isInConvexPositionSet
    {P : Finset (EuclideanSpace ℝ (Fin d))} {ε : ℝ}
    (hfar : IsEpsFarFromConvexPosition P ε) (hε : 0 ≤ ε) :
    ¬ IsInConvexPositionSet P :=
  fun hP ↦ hfar (hP.isEpsCloseToConvexPosition hε)

/-- Maximum cardinality of a subset of `P` in convex position. -/
noncomputable def maxConvexSubsetCard (P : Finset (EuclideanSpace ℝ (Fin d))) : ℕ :=
  sSup {k : ℕ | ∃ C ⊆ P, IsInConvexPositionSet C ∧ C.card = k}

/-- Definitional unfolding of `EuclideanSpace.maxConvexSubsetCard`. -/
lemma maxConvexSubsetCard_def (P : Finset (EuclideanSpace ℝ (Fin d))) :
    maxConvexSubsetCard P = sSup {k : ℕ | ∃ C ⊆ P, IsInConvexPositionSet C ∧ C.card = k} := by
  rfl

private lemma bddAbove_convexSubsetCards (P : Finset (EuclideanSpace ℝ (Fin d))) :
    BddAbove {k : ℕ | ∃ C ⊆ P, IsInConvexPositionSet C ∧ C.card = k} :=
  ⟨P.card, by rintro k ⟨C, hCP, -, rfl⟩; exact Finset.card_le_card hCP⟩

private lemma nonempty_convexSubsetCards (P : Finset (EuclideanSpace ℝ (Fin d))) :
    {k : ℕ | ∃ C ⊆ P, IsInConvexPositionSet C ∧ C.card = k}.Nonempty :=
  ⟨0, ∅, Finset.empty_subset P, isInConvexPositionSet_of_card_le_one (by simp), rfl⟩

/-- The maximum convex subset size of `P` is at most `P.card`. -/
theorem maxConvexSubsetCard_le (P : Finset (EuclideanSpace ℝ (Fin d))) :
    maxConvexSubsetCard P ≤ P.card := by
  rw [maxConvexSubsetCard_def]
  exact csSup_le (nonempty_convexSubsetCards P)
    (by rintro k ⟨C, hCP, -, rfl⟩; exact Finset.card_le_card hCP)

/-- Every convex subset `C ⊆ P` has cardinality at most `maxConvexSubsetCard P`. -/
theorem le_maxConvexSubsetCard {P C : Finset (EuclideanSpace ℝ (Fin d))}
    (hCP : C ⊆ P) (hC : IsInConvexPositionSet C) :
    C.card ≤ maxConvexSubsetCard P := by
  rw [maxConvexSubsetCard_def]
  exact le_csSup (bddAbove_convexSubsetCards P) ⟨C, hCP, hC, rfl⟩

/-- There exists a subset `C ⊆ P` in convex position attaining `maxConvexSubsetCard P`. -/
theorem exists_subset_isInConvexPositionSet_card_eq
    (P : Finset (EuclideanSpace ℝ (Fin d))) :
    ∃ C ⊆ P, IsInConvexPositionSet C ∧ C.card = maxConvexSubsetCard P := by
  rw [maxConvexSubsetCard_def]
  exact Nat.sSup_mem (nonempty_convexSubsetCards P) (bddAbove_convexSubsetCards P)

/-- `P` is `ε`-close to convex position if and only if
`(P.card : ℝ) - ε * P.card ≤ maxConvexSubsetCard P`. -/
theorem isEpsCloseToConvexPosition_iff_sub_le_maxConvexSubsetCard
    (P : Finset (EuclideanSpace ℝ (Fin d))) (ε : ℝ) :
    IsEpsCloseToConvexPosition P ε ↔
      (P.card : ℝ) - ε * P.card ≤ maxConvexSubsetCard P := by
  rw [isEpsCloseToConvexPosition_iff]
  constructor
  · rintro ⟨X, hXP, hXcard, hconv⟩
    have hle := le_maxConvexSubsetCard (Finset.sdiff_subset (s := P) (t := X)) hconv
    have hcard : (P \ X).card = P.card - X.card := Finset.card_sdiff_of_subset hXP
    have hXle : X.card ≤ P.card := Finset.card_le_card hXP
    have hleR : ((P.card - X.card : ℕ) : ℝ) ≤ maxConvexSubsetCard P := by
      rw [← hcard]
      exact_mod_cast hle
    rw [Nat.cast_sub hXle] at hleR
    linarith
  · intro hle
    obtain ⟨C, hCP, hCconv, hCcard⟩ := exists_subset_isInConvexPositionSet_card_eq P
    refine ⟨P \ C, Finset.sdiff_subset, ?_, ?_⟩
    · have hcard : (P \ C).card = P.card - C.card := Finset.card_sdiff_of_subset hCP
      have hCle : C.card ≤ P.card := Finset.card_le_card hCP
      rw [hcard, Nat.cast_sub hCle, hCcard]
      linarith
    · simpa [Finset.sdiff_sdiff_eq_self hCP] using hCconv

end DistanceToConvexity

end EuclideanSpace
