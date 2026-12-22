/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Geometry.Convex.Position.ErdosSzekeres

import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.Linarith

/-!
# Extremal Numbers and Equivalence of the Erdős–Szekeres and Erdős–Tuza–Valtr Conjectures

This module defines the Erdős–Szekeres and Erdős–Tuza–Valtr extremal numbers and the canonical open
conjecture predicates, and proves in Lean with standard axioms their finiteness, exact small values,
boundary cases, downward monotonicity, and conjecture equivalence:

1. **Extremal numbers and open-conjecture predicates**:
   * `EuclideanSpace.erdosSzekeresNumber n`: the Erdős–Szekeres extremal number `N(n)` (largest
     size of a convex-`n`-gon-free planar `x`-distinct general-position set).
   * `EuclideanSpace.IsETVTriplet n a b`: `2 ≤ a ∧ a ≤ n ∧ 2 ≤ b ∧ b ≤ n ∧ n ≤ a + b - 2`.
   * `EuclideanSpace.etvNumber n a b`: the Erdős–Tuza–Valtr extremal number `N(n, a, b)`.
   * `EuclideanSpace.etvStatement n a b`: `P(n, a, b)`, the equality
     `etvNumber n a b = ∑ i ∈ Finset.Icc (n - b) (a - 2), Nat.choose (n - 2) i`.
   * `EuclideanSpace.ErdosSzekeresConjecture`:
     `∀ n : ℕ, 3 ≤ n → erdosSzekeresNumber n = 2 ^ (n - 2)`.
   * `EuclideanSpace.ErdosTuzaValtrConjecture`:
     `∀ n a b : ℕ, IsETVTriplet n a b → etvStatement n a b`.
2. **Finiteness, bounds, shear invariance, and diagonal specialization**:
   * `EuclideanSpace.etvNumber_bounds`
   * `EuclideanSpace.etvNumber_diag` (`N(n, n, n) = N(n)`)
   * `EuclideanSpace.erdosSzekeresNumber_bounds`
   * `EuclideanSpace.erdosSzekeresNumber_eq_generalPosition` (without `x`-distinctness)
3. **Exact small values and unconditional boundary cases**:
   * `EuclideanSpace.erdosSzekeresNumber_three` (`N(3) = 2`)
   * `EuclideanSpace.erdosSzekeresNumber_four` (`N(4) = 4`)
   * `EuclideanSpace.etvStatement_add_sub_two` (`P(a + b - 2, a, b)`)
   * `EuclideanSpace.etvStatement_add_sub_three` (`P(a + b - 3, a, b)`)
4. **Downward monotonicity and conjecture equivalence**:
   * `EuclideanSpace.etvStatement_mono` (Erdős–Tuza–Valtr 1996)
   * `EuclideanSpace.erdosSzekeresConjecture_iff_erdosTuzaValtrConjecture`

## Main declarations

* `EuclideanSpace.erdosSzekeresNumber`, `EuclideanSpace.IsETVTriplet`,
  `EuclideanSpace.etvNumber`, `EuclideanSpace.etvStatement`
* `EuclideanSpace.ErdosSzekeresConjecture`, `EuclideanSpace.ErdosTuzaValtrConjecture`
* `EuclideanSpace.etvNumber_bounds`, `EuclideanSpace.etvNumber_diag`,
  `EuclideanSpace.erdosSzekeresNumber_bounds`,
  `EuclideanSpace.erdosSzekeresNumber_eq_generalPosition`
* `EuclideanSpace.erdosSzekeresNumber_three`, `EuclideanSpace.erdosSzekeresNumber_four`
* `EuclideanSpace.etvStatement_add_sub_two`, `EuclideanSpace.etvStatement_add_sub_three`
* `EuclideanSpace.etvStatement_mono`
* `EuclideanSpace.erdosSzekeresConjecture_iff_erdosTuzaValtrConjecture`

## References

* Jineon Baek, *On the Erd\H{o}s-Tuza-Valtr Conjecture*, arXiv:2206.04260 (2022) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace EuclideanSpace

open Finset PaperLib.EuclideanSpace

section Definitions

/-- Predicate characterizing an **Erdős–Tuza–Valtr triplet** `(n, a, b)`:
`2 ≤ a ≤ n`, `2 ≤ b ≤ n`, and `n ≤ a + b - 2`. -/
def IsETVTriplet (n a b : ℕ) : Prop :=
  2 ≤ a ∧ a ≤ n ∧ 2 ≤ b ∧ b ≤ n ∧ n ≤ a + b - 2

@[simp, grind =]
theorem isETVTriplet_def (n a b : ℕ) :
    IsETVTriplet n a b ↔ 2 ≤ a ∧ a ≤ n ∧ 2 ≤ b ∧ b ≤ n ∧ n ≤ a + b - 2 :=
  Iff.rfl

/-- The **Erdős–Szekeres extremal number** `N(n)`: the supremum (attained maximum) of `P.card`
over all finite planar `x`-distinct general-position sets `P` containing no convex `n`-gon. -/
noncomputable def erdosSzekeresNumber (n : ℕ) : ℕ :=
  sSup {m : ℕ | ∃ P : Finset (EuclideanSpace ℝ (Fin 2)),
    IsPlanarGeneralPosition P ∧ ¬ HasPlanarNGon n P ∧ P.card = m}

/-- The **Erdős–Tuza–Valtr extremal number** `N(n, a, b)`: the supremum (attained maximum) of
`P.card` over all finite planar `x`-distinct general-position sets `P` containing no convex
`n`-gon, no planar `a`-cap, and no planar `b`-cup. -/
noncomputable def etvNumber (n a b : ℕ) : ℕ :=
  sSup {m : ℕ | ∃ P : Finset (EuclideanSpace ℝ (Fin 2)),
    IsPlanarGeneralPosition P ∧
      ¬ HasPlanarNGon n P ∧ ¬ HasPlanarCap a P ∧ ¬ HasPlanarCup b P ∧ P.card = m}

/-- The **Erdős–Tuza–Valtr equality statement** `P(n, a, b)`:
`N(n, a, b) = ∑ i ∈ Finset.Icc (n - b) (a - 2), Nat.choose (n - 2) i`. -/
def etvStatement (n a b : ℕ) : Prop :=
  etvNumber n a b = ∑ i ∈ Finset.Icc (n - b) (a - 2), Nat.choose (n - 2) i

@[simp, grind =]
theorem etvStatement_def (n a b : ℕ) :
    etvStatement n a b ↔
      etvNumber n a b = ∑ i ∈ Finset.Icc (n - b) (a - 2), Nat.choose (n - 2) i :=
  Iff.rfl

/-- **Erdős–Szekeres Conjecture** (Erdős–Szekeres 1960/1961):
for every integer `n ≥ 3`, `N(n) = 2 ^ (n - 2)`. -/
def ErdosSzekeresConjecture : Prop :=
  ∀ n : ℕ, 3 ≤ n → erdosSzekeresNumber n = 2 ^ (n - 2)

@[simp, grind =]
theorem erdosSzekeresConjecture_def :
    ErdosSzekeresConjecture ↔ ∀ n : ℕ, 3 ≤ n → erdosSzekeresNumber n = 2 ^ (n - 2) :=
  Iff.rfl

/-- **Erdős–Tuza–Valtr Conjecture** (Erdős–Tuza–Valtr 1996):
for every Erdős–Tuza–Valtr triplet `(n, a, b)`, the equality `P(n, a, b)` holds. -/
def ErdosTuzaValtrConjecture : Prop :=
  ∀ n a b : ℕ, IsETVTriplet n a b → etvStatement n a b

@[simp, grind =]
theorem erdosTuzaValtrConjecture_def :
    ErdosTuzaValtrConjecture ↔ ∀ n a b : ℕ, IsETVTriplet n a b → etvStatement n a b :=
  Iff.rfl

end Definitions


section BoundsAndMonotonicity

private lemma empty_isPlanarGeneralPosition :
    IsPlanarGeneralPosition (∅ : Finset (EuclideanSpace ℝ (Fin 2))) := by
  refine ⟨?_, ?_⟩
  · rw [isInGeneralPositionSet_iff]
    intro s hs _
    have hs_eq : s = ∅ := Finset.subset_empty.mp hs
    subst hs_eq
    exact affineIndependent_empty_type ℝ _
  · intro p hp; simp at hp

private lemma empty_avoids (n a b : ℕ) (hn : 1 ≤ n) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ¬ HasPlanarNGon n (∅ : Finset (EuclideanSpace ℝ (Fin 2))) ∧
    ¬ HasPlanarCap a (∅ : Finset (EuclideanSpace ℝ (Fin 2))) ∧
    ¬ HasPlanarCup b (∅ : Finset (EuclideanSpace ℝ (Fin 2))) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨Q, hQ, hQc, -⟩
    have hq := Finset.subset_empty.mp hQ
    subst hq
    simp at hQc
    omega
  · rintro ⟨A, hA, hAc⟩
    have ha' := Finset.subset_empty.mp hA
    subst ha'
    have h0 := hAc.1
    simp at h0
    omega
  · rintro ⟨B, hB, hBc⟩
    have hb' := Finset.subset_empty.mp hB
    subst hb'
    have h0 := hBc.1
    simp at h0
    omega

/-- **Finiteness, attainment, and upper/lower bounds for `N(n, a, b)`**:
for any Erdős–Tuza–Valtr triplet `(n, a, b)`, the extremal set of cardinalities is nonempty and
bounded above by `Nat.choose (a + b - 4) (a - 2)`, the supremum `etvNumber n a b` is attained,
and `∑ i ∈ Finset.Icc (n - b) (a - 2), Nat.choose (n - 2) i ≤ etvNumber n a b` and
`etvNumber n a b ≤ Nat.choose (a + b - 4) (a - 2)`. -/
theorem etvNumber_bounds {n a b : ℕ} (ht : IsETVTriplet n a b) :
    let E := {m : ℕ | ∃ P : Finset (EuclideanSpace ℝ (Fin 2)),
      IsPlanarGeneralPosition P ∧
        ¬ HasPlanarNGon n P ∧ ¬ HasPlanarCap a P ∧ ¬ HasPlanarCup b P ∧ P.card = m}
    E.Nonempty ∧ BddAbove E ∧ etvNumber n a b ∈ E ∧
    ∑ i ∈ Finset.Icc (n - b) (a - 2), Nat.choose (n - 2) i ≤ etvNumber n a b ∧
    etvNumber n a b ≤ Nat.choose (a + b - 4) (a - 2) := by
  rcases ht with ⟨ha2, han, hb2, hbn, hsum⟩
  let E : Set ℕ := {m : ℕ | ∃ P : Finset (EuclideanSpace ℝ (Fin 2)),
    IsPlanarGeneralPosition P ∧
      ¬ HasPlanarNGon n P ∧ ¬ HasPlanarCap a P ∧ ¬ HasPlanarCup b P ∧ P.card = m}
  have hEne : E.Nonempty := by
    obtain ⟨hng, hca, hcu⟩ := empty_avoids n a b (by omega) (by omega) (by omega)
    exact ⟨0, ∅, empty_isPlanarGeneralPosition, hng, hca, hcu, rfl⟩
  have hEbdd : BddAbove E := by
    refine ⟨Nat.choose (a + b - 4) (a - 2), ?_⟩
    rintro m ⟨P, hPgp, -, hPcap, hPcup, rfl⟩
    by_contra hgt
    have hgt' : Nat.choose (a + b - 4) (a - 2) < P.card := Nat.lt_of_not_le hgt
    rcases erdos_szekeres_cups_caps ha2 hb2 hPgp hgt' with hcap | hcup
    · exact hPcap hcap
    · exact hPcup hcup
  have hmem : etvNumber n a b ∈ E := Nat.sSup_mem hEne hEbdd
  obtain ⟨S, hSgp, hScard, hSng, hScap, hScup⟩ :=
    exists_planar_no_nGon_cap_cup ha2 han hb2 hbn hsum
  have hSmem : S.card ∈ E := ⟨S, hSgp, hSng, hScap, hScup, rfl⟩
  have hlb : ∑ i ∈ Finset.Icc (n - b) (a - 2), Nat.choose (n - 2) i ≤ etvNumber n a b := by
    rw [← hScard]
    exact le_csSup hEbdd hSmem
  have hub : etvNumber n a b ≤ Nat.choose (a + b - 4) (a - 2) :=
    csSup_le hEne (by
      rintro m ⟨P, hPgp, -, hPcap, hPcup, rfl⟩
      by_contra hgt
      have hgt' : Nat.choose (a + b - 4) (a - 2) < P.card := Nat.lt_of_not_le hgt
      rcases erdos_szekeres_cups_caps ha2 hb2 hPgp hgt' with hcap | hcup
      · exact hPcap hcap
      · exact hPcup hcup)
  exact ⟨hEne, hEbdd, hmem, hlb, hub⟩

/-- **Diagonal specialization `N(n, n, n) = N(n)`**:
for every `n : ℕ`, `etvNumber n n n = erdosSzekeresNumber n`. -/
theorem etvNumber_diag (n : ℕ) :
    etvNumber n n n = erdosSzekeresNumber n := by
  have hset : {m : ℕ | ∃ P : Finset (EuclideanSpace ℝ (Fin 2)),
      IsPlanarGeneralPosition P ∧
        ¬ HasPlanarNGon n P ∧ ¬ HasPlanarCap n P ∧ ¬ HasPlanarCup n P ∧ P.card = m} =
      {m : ℕ | ∃ P : Finset (EuclideanSpace ℝ (Fin 2)),
        IsPlanarGeneralPosition P ∧ ¬ HasPlanarNGon n P ∧ P.card = m} := by
    ext m
    constructor
    · rintro ⟨P, hPgp, hPng, -, -, rfl⟩
      exact ⟨P, hPgp, hPng, rfl⟩
    · rintro ⟨P, hPgp, hPng, rfl⟩
      refine ⟨P, hPgp, hPng, ?_, ?_, rfl⟩
      · rintro ⟨A, hAP, hAcap⟩
        exact hPng ⟨A, hAP, hAcap.1, hAcap.isInConvexPositionSet⟩
      · rintro ⟨B, hBP, hBcup⟩
        exact hPng ⟨B, hBP, hBcup.1, hBcup.isInConvexPositionSet⟩
  simp only [etvNumber, erdosSzekeresNumber, hset]

/-- **Bounds and attainment for `N(n)`**:
for `n ≥ 3`, `erdosSzekeresNumber n` is attained and satisfies
`2 ^ (n - 2) ≤ erdosSzekeresNumber n ≤ Nat.choose (2 * n - 4) (n - 2)`. -/
theorem erdosSzekeresNumber_bounds {n : ℕ} (hn : 3 ≤ n) :
    let E := {m : ℕ | ∃ P : Finset (EuclideanSpace ℝ (Fin 2)),
      IsPlanarGeneralPosition P ∧ ¬ HasPlanarNGon n P ∧ P.card = m}
    E.Nonempty ∧ BddAbove E ∧ erdosSzekeresNumber n ∈ E ∧
    2 ^ (n - 2) ≤ erdosSzekeresNumber n ∧
    erdosSzekeresNumber n ≤ Nat.choose (2 * n - 4) (n - 2) := by
  have ht : IsETVTriplet n n n := ⟨by omega, le_rfl, by omega, le_rfl, by omega⟩
  obtain ⟨hEne, hEbdd, hmem, hlb, hub⟩ := etvNumber_bounds ht
  have hset : {m : ℕ | ∃ P : Finset (EuclideanSpace ℝ (Fin 2)),
      IsPlanarGeneralPosition P ∧
        ¬ HasPlanarNGon n P ∧ ¬ HasPlanarCap n P ∧ ¬ HasPlanarCup n P ∧ P.card = m} =
      {m : ℕ | ∃ P : Finset (EuclideanSpace ℝ (Fin 2)),
        IsPlanarGeneralPosition P ∧ ¬ HasPlanarNGon n P ∧ P.card = m} := by
    ext m
    constructor
    · rintro ⟨P, hPgp, hPng, -, -, rfl⟩; exact ⟨P, hPgp, hPng, rfl⟩
    · rintro ⟨P, hPgp, hPng, rfl⟩
      refine ⟨P, hPgp, hPng, ?_, ?_, rfl⟩
      · rintro ⟨A, hAP, hAcap⟩
        exact hPng ⟨A, hAP, hAcap.1, hAcap.isInConvexPositionSet⟩
      · rintro ⟨B, hBP, hBcup⟩
        exact hPng ⟨B, hBP, hBcup.1, hBcup.isInConvexPositionSet⟩
  rw [etvNumber_diag n] at hmem hlb hub
  rw [hset] at hEne hEbdd hmem
  have hsum_pow : ∑ i ∈ Finset.Icc (n - n) (n - 2), Nat.choose (n - 2) i = 2 ^ (n - 2) := by
    rw [Nat.sub_self]
    have hIcc : Finset.Icc 0 (n - 2) = Finset.range ((n - 2) + 1) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_range]; omega
    rw [hIcc, Nat.sum_range_choose]
  have h2n : n + n - 4 = 2 * n - 4 := by omega
  rw [hsum_pow] at hlb
  rw [h2n] at hub
  exact ⟨hEne, hEbdd, hmem, hlb, hub⟩

/-- **Shear invariance of `N(n)`**:
for every `n : ℕ`, `erdosSzekeresNumber n` also equals the supremum of `P.card` over all finite
planar general-position sets `P` (without requiring injective first coordinate) avoiding convex
`n`-gons. -/
theorem erdosSzekeresNumber_eq_generalPosition (n : ℕ) :
    erdosSzekeresNumber n =
      sSup {m : ℕ | ∃ P : Finset (EuclideanSpace ℝ (Fin 2)),
        IsInGeneralPositionSet P ∧ ¬ HasPlanarNGon n P ∧ P.card = m} := by
  let E₁ := {m : ℕ | ∃ P : Finset (EuclideanSpace ℝ (Fin 2)),
    IsPlanarGeneralPosition P ∧ ¬ HasPlanarNGon n P ∧ P.card = m}
  let E₂ := {m : ℕ | ∃ P : Finset (EuclideanSpace ℝ (Fin 2)),
    IsInGeneralPositionSet P ∧ ¬ HasPlanarNGon n P ∧ P.card = m}
  have hEq : E₁ = E₂ := by
    ext m
    constructor
    · rintro ⟨P, hPgp, hPng, rfl⟩
      exact ⟨P, hPgp.1, hPng, rfl⟩
    · rintro ⟨P, hPgp, hPng, rfl⟩
      obtain ⟨L, hL_gp, hL_card, hL_conv⟩ := exists_linearEquiv_isPlanarGeneralPosition hPgp
      let S := P.map L.toEquiv.toEmbedding
      refine ⟨S, hL_gp, ?_, hL_card⟩
      rintro ⟨Q', hQ'S, hQ'card, hQ'conv⟩
      let Q := Q'.map L.symm.toEquiv.toEmbedding
      have hQP : Q ⊆ P := by
        intro p hp
        rcases Finset.mem_map.mp hp with ⟨y, hy, rfl⟩
        rcases Finset.mem_map.mp (hQ'S hy) with ⟨x, hxP, rfl⟩
        simpa using hxP
      have hQ'_eq : Q.map L.toEquiv.toEmbedding = Q' := by
        ext y; simp [Q]
      have hQconv : IsInConvexPositionSet Q := (hL_conv Q).mp (hQ'_eq ▸ hQ'conv)
      have hQcard : Q.card = n := by simpa [Q] using hQ'card
      exact hPng ⟨Q, hQP, hQcard, hQconv⟩
  change sSup E₁ = sSup E₂
  rw [hEq]

/-- **Exact value `N(3) = 2`**. -/
theorem erdosSzekeresNumber_three : erdosSzekeresNumber 3 = 2 := by
  obtain ⟨hEne, hEbdd, -, hlb, -⟩ := erdosSzekeresNumber_bounds (by omega : 3 ≤ 3)
  have h2 : (2 : ℕ) ≤ erdosSzekeresNumber 3 := by simpa using hlb
  have hub : erdosSzekeresNumber 3 ≤ 2 := by
    refine csSup_le hEne ?_
    rintro m ⟨P, hPgp, hPng, rfl⟩
    by_contra hgt
    have hge3 : 3 ≤ P.card := by omega
    obtain ⟨Q, hQP, hQcard⟩ := Finset.exists_subset_card_eq hge3
    have hQgp : IsInGeneralPositionSet Q := hPgp.1.subset hQP
    exact hPng ⟨Q, hQP, hQcard,
      IsInGeneralPositionSet.isInConvexPositionSet_of_card_le_three hQgp (by omega)⟩
  omega

private lemma isInConvexPositionSet_four_of_same_side
    {V : Finset (EuclideanSpace ℝ (Fin 2))}
    (hV_ext : ∀ v ∈ V, v ∈ (convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin 2)))).extremePoints ℝ)
    {v₁ v₂ u w : EuclideanSpace ℝ (Fin 2)}
    (hv₁V : v₁ ∈ V) (hv₂V : v₂ ∈ V)
    (hu_hull : u ∈ convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin 2))))
    (hw_hull : w ∈ convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin 2))))
    (huw_ne : u ≠ w)
    (φ : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ) (c : ℝ)
    (hφu : φ u = c) (hφw : φ w = c)
    (hsigns : (c < φ v₁ ∧ c < φ v₂) ∨ (φ v₁ < c ∧ φ v₂ < c)) :
    IsInConvexPositionSet ({v₁, v₂, u, w} : Finset (EuclideanSpace ℝ (Fin 2))) := by
  let Q : Finset (EuclideanSpace ℝ (Fin 2)) := {v₁, v₂, u, w}
  have hQ_sub_K : (Q : Set (EuclideanSpace ℝ (Fin 2))) ⊆
      convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin 2))) := by
    intro z hz
    simp only [Q, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact subset_convexHull ℝ _ hv₁V
    · exact subset_convexHull ℝ _ hv₂V
    · exact hu_hull
    · exact hw_hull
  have hnot_v : ∀ v ∈ V, v ∉ convexHull ℝ ((Q.erase v : Finset _) : Set _) := by
    intro v hv hv_hull
    have hsub_K : ((Q.erase v : Finset _) : Set _) ⊆
        convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin 2))) \ {v} := by
      intro z hz
      have hz_ne : z ≠ v := (Finset.mem_erase.mp (Finset.mem_coe.mp hz)).1
      exact ⟨hQ_sub_K (Finset.erase_subset v Q hz), hz_ne⟩
    have hconv_sdiff : Convex ℝ (convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin 2))) \ {v}) :=
      ((convex_convexHull ℝ _).mem_extremePoints_iff_convex_sdiff.mp (hV_ext v hv)).2
    exact ((convexHull_min hsub_K hconv_sdiff) hv_hull).2 rfl
  have hnot_uw_pos : ∀ (ψ : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ) (d : ℝ),
      ψ u = d → ψ w = d → d < ψ v₁ → d < ψ v₂ →
      ∀ z₀ ∈ ({u, w} : Finset _), z₀ ∉ convexHull ℝ ((Q.erase z₀ : Finset _) : Set _) := by
    intro ψ d hψu hψw hψv₁ hψv₂ z₀ hz₀ hz₀_hull
    have hmem_other : ∃ z₁ ∈ ({u, w} : Finset _), z₁ ∈ Q.erase z₀ ∧ z₁ ≠ z₀ := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz₀
      rcases hz₀ with rfl | rfl
      · exact ⟨w, by simp, Finset.mem_erase.mpr ⟨huw_ne.symm, by simp [Q]⟩, huw_ne.symm⟩
      · exact ⟨u, by simp, Finset.mem_erase.mpr ⟨huw_ne, by simp [Q]⟩, huw_ne⟩
    rcases hmem_other with ⟨z₁, hz₁_uw, hz₁_mem, hz₁_ne⟩
    have hz₀_val : ψ z₀ = d := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz₀
      rcases hz₀ with rfl | rfl <;> [exact hψu; exact hψw]
    let S₁ := Q.erase z₀
    have hS₁_ge : ∀ x ∈ S₁, d ≤ ψ x := by
      intro x hx
      have hxQ := Finset.erase_subset z₀ Q hx
      simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hxQ
      rcases hxQ with rfl | rfl | rfl | rfl
      · exact hψv₁.le
      · exact hψv₂.le
      · exact hψu.symm.le
      · exact hψw.symm.le
    have hz₀_alt : z₀ ∈ convexHull ℝ (S₁ : Set (EuclideanSpace ℝ (Fin 2))) := hz₀_hull
    rw [Finset.convexHull_eq, Set.mem_ofPred_eq] at hz₀_alt
    rcases hz₀_alt with ⟨w_c, hw0, hwsum, hcombo⟩
    rw [Finset.centerMass_eq_of_sum_1 _ _ hwsum] at hcombo
    have hψ_sum : ∑ x ∈ S₁, w_c x * (ψ x - d) = 0 := by
      have hlin : ∑ x ∈ S₁, w_c x * ψ x = ψ z₀ := by
        rw [← hcombo, map_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [id_eq, map_smul, smul_eq_mul]
      have hsplit : ∑ x ∈ S₁, w_c x * (ψ x - d) =
          (∑ x ∈ S₁, w_c x * ψ x) - (∑ x ∈ S₁, w_c x) * d := by
        rw [Finset.sum_mul]
        simp only [mul_sub, Finset.sum_sub_distrib]
      rw [hsplit, hlin, hwsum, one_mul, hz₀_val, sub_self]
    have hterm : ∀ x ∈ S₁, w_c x * (ψ x - d) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun x hx ↦
        mul_nonneg (hw0 x hx) (sub_nonneg.mpr (hS₁_ge x hx))).mp hψ_sum
    have hsum_z₁ : ∑ x ∈ S₁, w_c x • x = ∑ x ∈ S₁, w_c x • z₁ := by
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      by_cases hwx : w_c x = 0
      · simp [hwx]
      · have hψx : ψ x = d := by
          rcases mul_eq_zero.mp (hterm x hx) with h0 | h0
          · exact False.elim (hwx h0)
          · exact sub_eq_zero.mp h0
        have hx_ne : x ≠ z₀ := (Finset.mem_erase.mp hx).1
        have hxQ := Finset.erase_subset z₀ Q hx
        simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hxQ
        rcases hxQ with rfl | rfl | rfl | rfl
        · exfalso; linarith
        · exfalso; linarith
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hz₀ hz₁_uw
          rcases hz₀ with rfl | rfl
          · exact False.elim (hx_ne rfl)
          · rcases hz₁_uw with rfl | rfl
            · rfl
            · exact False.elim ((Finset.mem_erase.mp hz₁_mem).1 rfl)
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hz₀ hz₁_uw
          rcases hz₀ with rfl | rfl
          · rcases hz₁_uw with rfl | rfl
            · exact False.elim ((Finset.mem_erase.mp hz₁_mem).1 rfl)
            · rfl
          · exact False.elim (hx_ne rfl)
    have hz₀_eq_z₁ : z₀ = z₁ := by
      rw [← hcombo]
      simpa [id_eq] using hsum_z₁.trans (by rw [← Finset.sum_smul, hwsum, one_smul])
    exact hz₁_ne.symm hz₀_eq_z₁
  rw [isInConvexPositionSet_iff_notMem_convexHull_erase]
  intro q hq hq_hull
  change q ∈ Q at hq
  simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with hq_eq | hq_eq | hq_eq | hq_eq
  · rw [hq_eq] at hq_hull
    exact hnot_v v₁ hv₁V hq_hull
  · rw [hq_eq] at hq_hull
    exact hnot_v v₂ hv₂V hq_hull
  · rw [hq_eq] at hq_hull
    rcases hsigns with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hnot_uw_pos φ c hφu hφw h1 h2 u (by simp) hq_hull
    · exact hnot_uw_pos (-φ) (-c) (by simp [hφu]) (by simp [hφw]) (by simp [h1])
        (by simp [h2]) u (by simp) hq_hull
  · rw [hq_eq] at hq_hull
    rcases hsigns with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hnot_uw_pos φ c hφu hφw h1 h2 w (by simp) hq_hull
    · exact hnot_uw_pos (-φ) (-c) (by simp [hφu]) (by simp [hφw]) (by simp [h1])
        (by simp [h2]) w (by simp) hq_hull

private lemma convex_gt_linearMap (φ : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ) (c : ℝ) :
    Convex ℝ {z : EuclideanSpace ℝ (Fin 2) | c < φ z} := by
  intro x hx y hy a b ha hb hab
  dsimp only [Set.mem_ofPred_eq] at hx hy ⊢
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have h1 : c = a * c + b * c := by rw [← add_mul, hab, one_mul]
  rcases lt_or_eq_of_le ha with ha_pos | rfl
  · have hax : a * c < a * φ x := mul_lt_mul_of_pos_left hx ha_pos
    have hby : b * c ≤ b * φ y := mul_le_mul_of_nonneg_left hy.le hb
    linarith
  · have hb1 : b = 1 := by linarith
    subst hb1
    linarith

private lemma convex_lt_linearMap (φ : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ) (c : ℝ) :
    Convex ℝ {z : EuclideanSpace ℝ (Fin 2) | φ z < c} := by
  intro x hx y hy a b ha hb hab
  dsimp only [Set.mem_ofPred_eq] at hx hy ⊢
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have h1 : c = a * c + b * c := by rw [← add_mul, hab, one_mul]
  rcases lt_or_eq_of_le ha with ha_pos | rfl
  · have hax : a * φ x < a * c := mul_lt_mul_of_pos_left hx ha_pos
    have hby : b * φ y ≤ b * c := mul_le_mul_of_nonneg_left hy.le hb
    linarith
  · have hb1 : b = 1 := by linarith
    subst hb1
    linarith

private lemma extremePoints_card_ge_three_of_five
    {P₅ V : Finset (EuclideanSpace ℝ (Fin 2))}
    (hP₅card : P₅.card = 5) (hP₅gp : IsInGeneralPositionSet P₅) (hVP : V ⊆ P₅)
    (hK_eq_V : convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin 2))) =
      convexHull ℝ (P₅ : Set (EuclideanSpace ℝ (Fin 2)))) :
    3 ≤ V.card := by
  classical
  by_contra hlt3
  have hP₅_sub_hull : (P₅ : Set (EuclideanSpace ℝ (Fin 2))) ⊆
      convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [hK_eq_V]
    exact subset_convexHull ℝ _
  rcases Nat.lt_trichotomy V.card 2 with hlt2 | heq2 | hgt2
  · rcases Nat.eq_zero_or_pos V.card with h0 | hpos
    · have hVe : V = ∅ := Finset.card_eq_zero.mp h0
      obtain ⟨p, hp⟩ := Finset.card_pos.mp (by omega : 0 < P₅.card)
      have hp_hull := hP₅_sub_hull hp
      rw [hVe, Finset.coe_empty, convexHull_empty] at hp_hull
      exact hp_hull
    · have hV1 : V.card = 1 := by omega
      obtain ⟨a, hV_eq⟩ := Finset.card_eq_one.mp hV1
      obtain ⟨P₃, hP₃sub, hP₃card⟩ := Finset.exists_subset_card_eq (by omega : 2 ≤ P₅.card)
      obtain ⟨x, y, hxy_ne, hP₃_eq⟩ := Finset.card_eq_two.mp hP₃card
      have hxP₃ : x ∈ P₃ := by rw [hP₃_eq]; simp
      have hyP₃ : y ∈ P₃ := by rw [hP₃_eq]; simp
      have hx_hull := hP₅_sub_hull (hP₃sub hxP₃)
      have hy_hull := hP₅_sub_hull (hP₃sub hyP₃)
      rw [hV_eq, Finset.coe_singleton, convexHull_singleton, Set.mem_singleton_iff]
        at hx_hull hy_hull
      exact hxy_ne (hx_hull.trans hy_hull.symm)
  · obtain ⟨a, b, hab_ne, hV_eq⟩ := Finset.card_eq_two.mp heq2
    have haP : a ∈ P₅ := hVP (hV_eq ▸ by simp)
    have hbP : b ∈ P₅ := hVP (hV_eq ▸ by simp)
    have hDne : (P₅ \ V).Nonempty := Finset.card_pos.mp (by
      have hcard := Finset.card_sdiff_add_card_eq_card hVP
      omega)
    rcases hDne with ⟨x, hxD⟩
    have hxP : x ∈ P₅ := (Finset.mem_sdiff.mp hxD).1
    have hx_notV : x ∉ V := (Finset.mem_sdiff.mp hxD).2
    have hxa_ne : x ≠ a := fun h ↦ hx_notV (hV_eq ▸ (h ▸ by simp))
    have hxb_ne : x ≠ b := fun h ↦ hx_notV (hV_eq ▸ (h ▸ by simp))
    have hx_hull : x ∈ convexHull ℝ ({a, b} : Set (EuclideanSpace ℝ (Fin 2))) := by
      have := hP₅_sub_hull hxP
      rwa [hV_eq, Finset.coe_insert, Finset.coe_singleton] at this
    have hx_seg : x ∈ segment ℝ a b := by
      rwa [convexHull_pair] at hx_hull
    obtain ⟨t₁, t₂, -, -, ht12, hcombo⟩ := hx_seg
    have hsP : ({a, b, x} : Finset _) ⊆ P₅ := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> assumption
    have haf := isInGeneralPositionSet_iff.mp hP₅gp ({a, b, x} : Finset _) hsP
      Finset.card_le_three
    let emb : Fin 3 ↪ ({a, b, x} : Finset _) :=
      ⟨![⟨a, by simp⟩, ⟨b, by simp⟩, ⟨x, by simp⟩], by
        intro i j hij
        fin_cases i <;> fin_cases j <;>
          simp_all [Subtype.ext_iff, hxa_ne.symm, hxb_ne.symm]⟩
    have haf3 : AffineIndependent ℝ ![a, b, x] := by
      have hcomp : ((↑) : ({a, b, x} : Finset _) → EuclideanSpace ℝ (Fin 2)) ∘ emb =
          ![a, b, x] := by ext i k; fin_cases i <;> rfl
      simpa [hcomp] using haf.comp_embedding emb
    rw [affineIndependent_iff_linearIndependent_vsub ℝ ![a, b, x] 0] at haf3
    have hv1 : (![a, b, x] : Fin 3 → EuclideanSpace ℝ (Fin 2)) ⟨1, by omega⟩ -ᵥ a = b - a := rfl
    have hv2 : (![a, b, x] : Fin 3 → EuclideanSpace ℝ (Fin 2)) ⟨2, by omega⟩ -ᵥ a = x - a := rfl
    have hx_sub : x - a = t₂ • (b - a) := by
      have heq_t₁ : t₁ = 1 - t₂ := by linarith
      rw [← hcombo, heq_t₁]
      module
    have hlin : t₂ • (b - a) - (1 : ℝ) • (x - a) = 0 := by rw [hx_sub, one_smul, sub_self]
    let g : {i : Fin 3 // i ≠ 0} →₀ ℝ :=
      Finsupp.single ⟨1, by decide⟩ t₂ - Finsupp.single ⟨2, by decide⟩ 1
    have hzero : (Finsupp.linearCombination ℝ
        (fun i : {i : Fin 3 // i ≠ 0} ↦ ![a, b, x] i.val -ᵥ a)) g = 0 := by
      simp only [g, map_sub, Finsupp.linearCombination_single]
      change t₂ • (![a, b, x] ⟨1, by omega⟩ -ᵥ a) -
        (1 : ℝ) • (![a, b, x] ⟨2, by omega⟩ -ᵥ a) = 0
      rw [hv1, hv2]
      exact hlin
    have hg := (linearIndependent_iff.mp haf3) g hzero
    have h2zero : g ⟨2, by decide⟩ = 0 := by rw [hg]; rfl
    simp [g] at h2zero
  · omega

private lemma linearMap_line_ne_of_isInGeneralPositionSet
    {P₅ : Finset (EuclideanSpace ℝ (Fin 2))} (hP₅gp : IsInGeneralPositionSet P₅)
    {u w v : EuclideanSpace ℝ (Fin 2)} (huP : u ∈ P₅) (hwP : w ∈ P₅) (hvP : v ∈ P₅)
    (huw_ne : u ≠ w) (hvu_ne : v ≠ u) (hvw_ne : v ≠ w) :
    (w 1 - u 1) * v 0 - (w 0 - u 0) * v 1 ≠ (w 1 - u 1) * u 0 - (w 0 - u 0) * u 1 := by
  classical
  intro heq
  have hSsub : ({u, w, v} : Finset _) ⊆ P₅ := by
    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> assumption
  have haf := isInGeneralPositionSet_iff.mp hP₅gp ({u, w, v} : Finset _) hSsub
    Finset.card_le_three
  let emb : Fin 3 ↪ ({u, w, v} : Finset _) :=
    ⟨![⟨u, by simp⟩, ⟨w, by simp⟩, ⟨v, by simp⟩], by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [Subtype.ext_iff]⟩
  have haf3 : AffineIndependent ℝ ![u, w, v] := by
    have hcomp : ((↑) : ({u, w, v} : Finset _) → EuclideanSpace ℝ (Fin 2)) ∘ emb =
        ![u, w, v] := by ext i k; fin_cases i <;> rfl
    simpa [hcomp] using haf.comp_embedding emb
  have hcol : ∃ t : ℝ, v = u + t • (w - u) := by
    have hzero : (w 1 - u 1) * (v 0 - u 0) - (w 0 - u 0) * (v 1 - u 1) = 0 := by linarith
    have hneq_uw : w 0 - u 0 ≠ 0 ∨ w 1 - u 1 ≠ 0 := by
      by_contra hboth
      push Not at hboth
      apply huw_ne
      ext i
      fin_cases i
      · change u 0 = w 0; linarith [hboth.1]
      · change u 1 = w 1; linarith [hboth.2]
    rcases hneq_uw with hx | hy
    · refine ⟨(v 0 - u 0) / (w 0 - u 0), ?_⟩
      ext i
      fin_cases i
      · change v 0 = u 0 + (v 0 - u 0) / (w 0 - u 0) * (w 0 - u 0)
        field_simp [hx]; ring
      · change v 1 = u 1 + (v 0 - u 0) / (w 0 - u 0) * (w 1 - u 1)
        field_simp [hx]; linarith
    · refine ⟨(v 1 - u 1) / (w 1 - u 1), ?_⟩
      ext i
      fin_cases i
      · change v 0 = u 0 + (v 1 - u 1) / (w 1 - u 1) * (w 0 - u 0)
        field_simp [hy]; linarith
      · change v 1 = u 1 + (v 1 - u 1) / (w 1 - u 1) * (w 1 - u 1)
        field_simp [hy]; ring
  rcases hcol with ⟨t, rfl⟩
  rw [affineIndependent_iff_linearIndependent_vsub ℝ ![u, w, u + t • (w - u)] 0] at haf3
  have hv1 : (![u, w, u + t • (w - u)] : Fin 3 → EuclideanSpace ℝ (Fin 2)) ⟨1, by omega⟩ -ᵥ u =
      w - u := rfl
  have hv2 : (![u, w, u + t • (w - u)] : Fin 3 → EuclideanSpace ℝ (Fin 2)) ⟨2, by omega⟩ -ᵥ u =
      t • (w - u) := by simp [vsub_eq_sub]
  let g : {i : Fin 3 // i ≠ 0} →₀ ℝ :=
    Finsupp.single ⟨1, by decide⟩ t - Finsupp.single ⟨2, by decide⟩ 1
  have hzero : (Finsupp.linearCombination ℝ
      (fun i : {i : Fin 3 // i ≠ 0} ↦ ![u, w, u + t • (w - u)] i.val -ᵥ u)) g = 0 := by
    simp only [g, map_sub, Finsupp.linearCombination_single]
    change t • (![u, w, u + t • (w - u)] ⟨1, by omega⟩ -ᵥ u) -
      (1 : ℝ) • (![u, w, u + t • (w - u)] ⟨2, by omega⟩ -ᵥ u) = 0
    rw [hv1, hv2, one_smul, sub_self]
  have hg := (linearIndependent_iff.mp haf3) g hzero
  have h2zero : g ⟨2, by decide⟩ = 0 := by rw [hg]; rfl
  simp [g] at h2zero

private lemma hasPlanarNGon_four_of_hull_three
    {P₅ V : Finset (EuclideanSpace ℝ (Fin 2))}
    (hP₅card : P₅.card = 5) (hP₅gp : IsInGeneralPositionSet P₅)
    (hVP : V ⊆ P₅) (hV3 : V.card = 3)
    (hK_eq_V : convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin 2))) =
      convexHull ℝ (P₅ : Set (EuclideanSpace ℝ (Fin 2))))
    (hVconv : IsInConvexPositionSet V) :
    HasPlanarNGon 4 P₅ := by
  classical
  let D := P₅ \ V
  have hDcard : D.card = 2 := by
    have hcard := Finset.card_sdiff_add_card_eq_card hVP
    change D.card + V.card = P₅.card at hcard
    omega
  obtain ⟨u, w, huw_ne, hD_eq⟩ := Finset.card_eq_two.mp hDcard
  have huD : u ∈ D := by rw [hD_eq]; simp
  have hwD : w ∈ D := by rw [hD_eq]; simp
  have huP : u ∈ P₅ := Finset.sdiff_subset huD
  have hwP : w ∈ P₅ := Finset.sdiff_subset hwD
  have hu_notV : u ∉ V := (Finset.mem_sdiff.mp huD).2
  have hw_notV : w ∉ V := (Finset.mem_sdiff.mp hwD).2
  let φ : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ :=
    { toFun := fun z ↦ (w 1 - u 1) * z 0 - (w 0 - u 0) * z 1
      map_add' := fun x y ↦ by simp only [PiLp.add_apply]; ring
      map_smul' := fun r x ↦ by simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  let c : ℝ := φ u
  have hφw : φ w = c := by
    dsimp only [c, φ, LinearMap.coe_mk, AddHom.coe_mk]
    ring
  have hφ_ne : ∀ v ∈ V, φ v ≠ c := fun v hv ↦
    linearMap_line_ne_of_isInGeneralPositionSet hP₅gp huP hwP (hVP hv) huw_ne
      (fun h ↦ hu_notV (h ▸ hv)) (fun h ↦ hw_notV (h ▸ hv))
  let Vpos := V.filter fun v ↦ c < φ v
  let Vneg := V.filter fun v ↦ φ v < c
  have hV_disj : Disjoint Vpos Vneg := Finset.disjoint_left.mpr fun v hv1 hv2 ↦
    ((Finset.mem_filter.mp hv1).2.trans (Finset.mem_filter.mp hv2).2).false
  have hV_union : Vpos ∪ Vneg = V := by
    ext v
    simp only [Vpos, Vneg, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (h | h) <;> exact h.1
    · intro hv
      rcases lt_or_gt_of_ne (hφ_ne v hv) with hlt | hgt
      · exact Or.inr ⟨hv, hlt⟩
      · exact Or.inl ⟨hv, hgt⟩
  have hcard_split : Vpos.card + Vneg.card = 3 := by
    rw [← Finset.card_union_of_disjoint hV_disj, hV_union, hV3]
  have hconv_gt : Convex ℝ {z : EuclideanSpace ℝ (Fin 2) | c < φ z} :=
    convex_gt_linearMap φ c
  have hconv_lt : Convex ℝ {z : EuclideanSpace ℝ (Fin 2) | φ z < c} :=
    convex_lt_linearMap φ c
  have hnot_all_pos : ¬ ∀ v ∈ V, c < φ v := by
    intro hall
    have hu_hull : u ∈ convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin 2))) := by
      rw [hK_eq_V]
      exact subset_convexHull ℝ _ huP
    have hsub_half : (V : Set (EuclideanSpace ℝ (Fin 2))) ⊆ {z | c < φ z} :=
      fun v hv ↦ hall v (Finset.mem_coe.mp hv)
    have hu_gt : c < φ u := (convexHull_min hsub_half hconv_gt) hu_hull
    exact hu_gt.ne rfl
  have hnot_all_neg : ¬ ∀ v ∈ V, φ v < c := by
    intro hall
    have hu_hull : u ∈ convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin 2))) := by
      rw [hK_eq_V]
      exact subset_convexHull ℝ _ huP
    have hsub_half : (V : Set (EuclideanSpace ℝ (Fin 2))) ⊆ {z | φ z < c} :=
      fun v hv ↦ hall v (Finset.mem_coe.mp hv)
    have hu_lt : φ u < c := (convexHull_min hsub_half hconv_lt) hu_hull
    exact hu_lt.ne rfl
  have hVpos_ge1 : 1 ≤ Vpos.card := by
    by_contra h0
    have he : Vpos = ∅ := Finset.card_eq_zero.mp (by omega)
    apply hnot_all_neg
    intro v hv
    have hv_union : v ∈ Vpos ∪ Vneg := hV_union ▸ hv
    rw [he, Finset.empty_union] at hv_union
    exact (Finset.mem_filter.mp hv_union).2
  have hVneg_ge1 : 1 ≤ Vneg.card := by
    by_contra h0
    have he : Vneg = ∅ := Finset.card_eq_zero.mp (by omega)
    apply hnot_all_pos
    intro v hv
    have hv_union : v ∈ Vpos ∪ Vneg := hV_union ▸ hv
    rw [he, Finset.union_empty] at hv_union
    exact (Finset.mem_filter.mp hv_union).2
  have htwo_side : (∃ v₁ v₂ : EuclideanSpace ℝ (Fin 2),
      v₁ ∈ V ∧ v₂ ∈ V ∧ v₁ ≠ v₂ ∧
        ((c < φ v₁ ∧ c < φ v₂) ∨ (φ v₁ < c ∧ φ v₂ < c))) := by
    by_cases hpos2 : 2 ≤ Vpos.card
    · obtain ⟨S, hS, hScard⟩ := Finset.exists_subset_card_eq hpos2
      obtain ⟨v₁, v₂, hne, hS_eq⟩ := Finset.card_eq_two.mp hScard
      have hv₁S : v₁ ∈ S := by rw [hS_eq]; simp
      have hv₂S : v₂ ∈ S := by rw [hS_eq]; simp
      have hv₁ := Finset.mem_filter.mp (hS hv₁S)
      have hv₂ := Finset.mem_filter.mp (hS hv₂S)
      exact ⟨v₁, v₂, hv₁.1, hv₂.1, hne, Or.inl ⟨hv₁.2, hv₂.2⟩⟩
    · have hneg2 : 2 ≤ Vneg.card := by omega
      obtain ⟨S, hS, hScard⟩ := Finset.exists_subset_card_eq hneg2
      obtain ⟨v₁, v₂, hne, hS_eq⟩ := Finset.card_eq_two.mp hScard
      have hv₁S : v₁ ∈ S := by rw [hS_eq]; simp
      have hv₂S : v₂ ∈ S := by rw [hS_eq]; simp
      have hv₁ := Finset.mem_filter.mp (hS hv₁S)
      have hv₂ := Finset.mem_filter.mp (hS hv₂S)
      exact ⟨v₁, v₂, hv₁.1, hv₂.1, hne, Or.inr ⟨hv₁.2, hv₂.2⟩⟩
  rcases htwo_side with ⟨v₁, v₂, hv₁V, hv₂V, hv₁₂, hsigns⟩
  let Q : Finset (EuclideanSpace ℝ (Fin 2)) := {v₁, v₂, u, w}
  have hv₁_notD : v₁ ≠ u ∧ v₁ ≠ w := ⟨fun h ↦ hu_notV (h ▸ hv₁V), fun h ↦ hw_notV (h ▸ hv₁V)⟩
  have hv₂_notD : v₂ ≠ u ∧ v₂ ≠ w := ⟨fun h ↦ hu_notV (h ▸ hv₂V), fun h ↦ hw_notV (h ▸ hv₂V)⟩
  have hQP₅ : Q ⊆ P₅ := by
    intro z hz
    simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact hVP hv₁V
    · exact hVP hv₂V
    · exact huP
    · exact hwP
  have hQcard : Q.card = 4 := by
    simp only [Q]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [huw_ne]
    · simp [hv₂_notD]
    · simp [hv₁₂, hv₁_notD]
  have hV_ext : ∀ v ∈ V,
      v ∈ (convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin 2)))).extremePoints ℝ :=
    fun v hv ↦ by rwa [isInConvexPositionSet_iff_extremePoints.mp hVconv]
  have hu_hull : u ∈ convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [hK_eq_V]; exact subset_convexHull ℝ _ huP
  have hw_hull : w ∈ convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [hK_eq_V]; exact subset_convexHull ℝ _ hwP
  have hQconv : IsInConvexPositionSet Q :=
    isInConvexPositionSet_four_of_same_side hV_ext hv₁V hv₂V hu_hull hw_hull huw_ne
      φ c rfl hφw hsigns
  exact ⟨Q, hQP₅, hQcard, hQconv⟩

/-- **Exact value `N(4) = 4`** (the "Happy Ending Problem" of Esther Klein, Erdős–Szekeres 1935). -/
theorem erdosSzekeresNumber_four : erdosSzekeresNumber 4 = 4 := by
  classical
  obtain ⟨hEne, hEbdd, -, hlb, -⟩ := erdosSzekeresNumber_bounds (by omega : 3 ≤ 4)
  have h4 : (4 : ℕ) ≤ erdosSzekeresNumber 4 := by simpa using hlb
  have hub : erdosSzekeresNumber 4 ≤ 4 := by
    refine csSup_le hEne ?_
    rintro m ⟨P, hPgp, hPng, rfl⟩
    by_contra hgt
    have hge5 : 5 ≤ P.card := by omega
    obtain ⟨P₅, hP₅P, hP₅card⟩ := Finset.exists_subset_card_eq hge5
    have hP₅gp : IsInGeneralPositionSet P₅ := hPgp.1.subset hP₅P
    have hno4 : ¬ HasPlanarNGon 4 P₅ := fun ⟨Q, hQP₅, hQcard, hQconv⟩ ↦
      hPng ⟨Q, hQP₅.trans hP₅P, hQcard, hQconv⟩
    have hcomp_K : IsCompact (convexHull ℝ (P₅ : Set (EuclideanSpace ℝ (Fin 2)))) :=
      P₅.finite_toSet.isCompact_convexHull ℝ
    have hconv_K : Convex ℝ (convexHull ℝ (P₅ : Set (EuclideanSpace ℝ (Fin 2)))) :=
      convex_convexHull ℝ _
    let VSet := (convexHull ℝ (P₅ : Set (EuclideanSpace ℝ (Fin 2)))).extremePoints ℝ
    have hVP₅ : VSet ⊆ (P₅ : Set (EuclideanSpace ℝ (Fin 2))) := extremePoints_convexHull_subset
    have hVfin : VSet.Finite := P₅.finite_toSet.subset hVP₅
    let V : Finset (EuclideanSpace ℝ (Fin 2)) := hVfin.toFinset
    have hV_coe : (V : Set (EuclideanSpace ℝ (Fin 2))) = VSet := hVfin.coe_toFinset
    have hVP : V ⊆ P₅ := fun x hx ↦ hVP₅ (hV_coe ▸ Finset.mem_coe.mp hx)
    have hK_eq_V : convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin 2))) =
        convexHull ℝ (P₅ : Set (EuclideanSpace ℝ (Fin 2))) := by
      refine le_antisymm (convexHull_mono (hV_coe ▸ hVP₅)) ?_
      rw [hV_coe]
      have hkm := closure_convexHull_extremePoints hcomp_K hconv_K
      have hclosed : IsClosed (convexHull ℝ VSet) := (hVfin.isCompact_convexHull ℝ).isClosed
      rw [hclosed.closure_eq] at hkm
      rw [← hkm]
    have hVconv : IsInConvexPositionSet V := by
      rw [isInConvexPositionSet_iff_extremePoints, hK_eq_V, hV_coe]
    by_cases hV4 : 4 ≤ V.card
    · obtain ⟨Q, hQV, hQcard⟩ := Finset.exists_subset_card_eq hV4
      exact hno4 ⟨Q, hQV.trans hVP, hQcard, hVconv.subset hQV⟩
    have hV_le3 : V.card ≤ 3 := by omega
    have hV_ge3 : 3 ≤ V.card :=
      extremePoints_card_ge_three_of_five hP₅card hP₅gp hVP hK_eq_V
    have hV3 : V.card = 3 := le_antisymm hV_le3 hV_ge3
    exact hno4 (hasPlanarNGon_four_of_hull_three hP₅card hP₅gp hVP hV3 hK_eq_V hVconv)
  omega

/-- **Unconditional boundary case `P(a + b - 2, a, b)`**:
for all `a, b ≥ 2`, `etvStatement (a + b - 2) a b` holds. -/
theorem etvStatement_add_sub_two {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    etvStatement (a + b - 2) a b := by
  have ht : IsETVTriplet (a + b - 2) a b := ⟨ha, by omega, hb, by omega, le_rfl⟩
  obtain ⟨-, -, -, hlb, hub⟩ := etvNumber_bounds ht
  have heq : (a + b - 2) - b = a - 2 := by omega
  rw [heq, Finset.Icc_self, Finset.sum_singleton] at hlb
  rw [etvStatement_def, heq, Finset.Icc_self, Finset.sum_singleton]
  exact le_antisymm hub hlb

/-- **Unconditional boundary case `P(a + b - 3, a, b)`**:
for all `a, b ≥ 3`, `etvStatement (a + b - 3) a b` holds. -/
theorem etvStatement_add_sub_three {a b : ℕ} (ha : 3 ≤ a) (hb : 3 ≤ b) :
    etvStatement (a + b - 3) a b := by
  have ht : IsETVTriplet (a + b - 3) a b := ⟨by omega, by omega, by omega, by omega, by omega⟩
  obtain ⟨-, -, -, hlb, hub⟩ := etvNumber_bounds ht
  have h1 : (a + b - 3) - b = a - 3 := by omega
  have h2 : (a + b - 3) - 2 = a + b - 5 := by omega
  have hpascal : Nat.choose (a + b - 4) (a - 2) =
      Nat.choose (a + b - 5) (a - 3) + Nat.choose (a + b - 5) (a - 2) := by
    have ha4 : a + b - 4 = (a + b - 5) + 1 := by omega
    have ha2 : a - 2 = (a - 3) + 1 := by omega
    rw [ha4, ha2, Nat.choose_succ_succ]
  have hsum : ∑ i ∈ Finset.Icc ((a + b - 3) - b) (a - 2), Nat.choose ((a + b - 3) - 2) i =
      Nat.choose (a + b - 4) (a - 2) := by
    rw [h1, h2]
    have hIcc : Finset.Icc (a - 3) (a - 2) = {a - 3, a - 2} := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega
    rw [hIcc, Finset.sum_pair (by omega), hpascal]
  rw [hsum] at hlb
  rw [etvStatement_def, hsum]
  exact le_antisymm hub hlb

private lemma etvStatement_step_a {n a b : ℕ}
    (ht : IsETVTriplet n a b) (ht' : IsETVTriplet n (a + 1) b)
    (hp' : etvStatement n (a + 1) b) :
    etvStatement n a b := by
  rcases ht with ⟨ha2, han, hb2, hbn, hsum⟩
  rcases ht' with ⟨-, han1, -, -, hsum1⟩
  have hn3 : 3 ≤ n := by omega
  obtain ⟨-, -, -, hlb, -⟩ := etvNumber_bounds ⟨ha2, han, hb2, hbn, hsum⟩
  have hub : etvNumber n a b ≤ ∑ i ∈ Finset.Icc (n - b) (a - 2), Nat.choose (n - 2) i := by
    by_contra hgt
    have hgt' : ∑ i ∈ Finset.Icc (n - b) (a - 2), Nat.choose (n - 2) i < etvNumber n a b :=
      Nat.lt_of_not_le hgt
    obtain ⟨-, -, ⟨P', hP'gp, hP'ng, hP'cap, hP'cup, hP'card⟩, -, -⟩ :=
      etvNumber_bounds ⟨ha2, han, hb2, hbn, hsum⟩
    have hP'_gt : ∑ i ∈ Finset.Icc (n - b) (a - 2), Nat.choose (n - 2) i < P'.card := by
      rw [hP'card]; exact hgt'
    obtain ⟨G, hGgp, hGcard, hGng, hGcap, hGcup⟩ :=
      exists_planar_no_nGon_cap_cup (by omega : 2 ≤ a + 1) (by omega : a + 1 ≤ n)
        (by omega : 2 ≤ n + 1 - a) (by omega : n + 1 - a ≤ n) (by omega)
    have hG_Icc : Finset.Icc (n - (n + 1 - a)) (a + 1 - 2) = {a - 1} := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_singleton]; omega
    rw [hG_Icc, Finset.sum_singleton] at hGcard
    obtain ⟨G', P'', _, _, _, hcard_union, hgp_union, hsep, h1eq, h2eq, hsl₁, hsl₂⟩ :=
      exists_planarJoin hGgp hP'gp
    have h1_ng : ¬ HasPlanarNGon n G' := fun h ↦ hGng ((h1eq n).2.2.mp h)
    have h1_cap : ¬ HasPlanarCap (a + 1) G' := fun h ↦ hGcap ((h1eq (a + 1)).1.mp h)
    have h1_cup : ¬ HasPlanarCup (n + 1 - a) G' := fun h ↦ hGcup ((h1eq (n + 1 - a)).2.1.mp h)
    have h2_ng : ¬ HasPlanarNGon n P'' := fun h ↦ hP'ng ((h2eq n).2.2.mp h)
    have h2_cap : ¬ HasPlanarCap a P'' := fun h ↦ hP'cap ((h2eq a).1.mp h)
    have h2_cup : ¬ HasPlanarCup b P'' := fun h ↦ hP'cup ((h2eq b).2.1.mp h)
    obtain ⟨hng, hcap, hcup⟩ := planarJoin_avoids_nGon_cap_cup
      hn3 (by omega : 2 ≤ a + 1) hb2
      (by omega : (n + 1 - a) + a - 1 = n)
      (by omega : a + 1 ≤ a + 1)
      (by omega : (n + 1 - a) + 1 ≤ b)
      hgp_union.2 hsep hsl₁ hsl₂ h1_ng h1_cap h1_cup h2_ng h2_cap h2_cup
    have hmem' : (G' ∪ P'').card ∈ {m : ℕ | ∃ P : Finset (EuclideanSpace ℝ (Fin 2)),
        IsPlanarGeneralPosition P ∧
          ¬ HasPlanarNGon n P ∧ ¬ HasPlanarCap (a + 1) P ∧ ¬ HasPlanarCup b P ∧ P.card = m} :=
      ⟨G' ∪ P'', hgp_union, hng, hcap, hcup, rfl⟩
    obtain ⟨-, hEbdd', -, -, -⟩ := etvNumber_bounds ⟨by omega, han1, hb2, hbn, hsum1⟩
    have hle_sup : (G' ∪ P'').card ≤ etvNumber n (a + 1) b := le_csSup hEbdd' hmem'
    rw [etvStatement] at hp'
    rw [hp'] at hle_sup
    have hIcc_split : Finset.Icc (n - b) ((a + 1) - 2) =
        insert (a - 1) (Finset.Icc (n - b) (a - 2)) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : a - 1 ∉ Finset.Icc (n - b) (a - 2) := by
      simp only [Finset.mem_Icc]; omega
    rw [hIcc_split, Finset.sum_insert hnotmem, hcard_union, hGcard] at hle_sup
    omega
  exact le_antisymm hub hlb

private lemma etvStatement_step_b {n a b : ℕ}
    (ht : IsETVTriplet n a b) (ht' : IsETVTriplet n a (b + 1))
    (hp' : etvStatement n a (b + 1)) :
    etvStatement n a b := by
  rcases ht with ⟨ha2, han, hb2, hbn, hsum⟩
  rcases ht' with ⟨-, -, -, hbn1, hsum1⟩
  have hn3 : 3 ≤ n := by omega
  obtain ⟨-, -, -, hlb, -⟩ := etvNumber_bounds ⟨ha2, han, hb2, hbn, hsum⟩
  have hub : etvNumber n a b ≤ ∑ i ∈ Finset.Icc (n - b) (a - 2), Nat.choose (n - 2) i := by
    by_contra hgt
    have hgt' : ∑ i ∈ Finset.Icc (n - b) (a - 2), Nat.choose (n - 2) i < etvNumber n a b :=
      Nat.lt_of_not_le hgt
    obtain ⟨-, -, ⟨P', hP'gp, hP'ng, hP'cap, hP'cup, hP'card⟩, -, -⟩ :=
      etvNumber_bounds ⟨ha2, han, hb2, hbn, hsum⟩
    have hP'_gt : ∑ i ∈ Finset.Icc (n - b) (a - 2), Nat.choose (n - 2) i < P'.card := by
      rw [hP'card]; exact hgt'
    obtain ⟨G, hGgp, hGcard, hGng, hGcap, hGcup⟩ :=
      exists_planar_no_nGon_cap_cup (by omega : 2 ≤ n + 1 - b) (by omega : n + 1 - b ≤ n)
        (by omega : 2 ≤ b + 1) (by omega : b + 1 ≤ n) (by omega)
    have hG_Icc : Finset.Icc (n - (b + 1)) ((n + 1 - b) - 2) = {n - b - 1} := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_singleton]; omega
    rw [hG_Icc, Finset.sum_singleton] at hGcard
    obtain ⟨P'', G', _, _, _, hcard_union, hgp_union, hsep, h1eq, h2eq, hsl₁, hsl₂⟩ :=
      exists_planarJoin hP'gp hGgp
    have h1_ng : ¬ HasPlanarNGon n P'' := fun h ↦ hP'ng ((h1eq n).2.2.mp h)
    have h1_cap : ¬ HasPlanarCap a P'' := fun h ↦ hP'cap ((h1eq a).1.mp h)
    have h1_cup : ¬ HasPlanarCup b P'' := fun h ↦ hP'cup ((h1eq b).2.1.mp h)
    have h2_ng : ¬ HasPlanarNGon n G' := fun h ↦ hGng ((h2eq n).2.2.mp h)
    have h2_cap : ¬ HasPlanarCap (n + 1 - b) G' := fun h ↦ hGcap ((h2eq (n + 1 - b)).1.mp h)
    have h2_cup : ¬ HasPlanarCup (b + 1) G' := fun h ↦ hGcup ((h2eq (b + 1)).2.1.mp h)
    obtain ⟨hng, hcap, hcup⟩ := planarJoin_avoids_nGon_cap_cup
      hn3 ha2 (by omega : 2 ≤ b + 1)
      (by omega : b + (n + 1 - b) - 1 = n)
      (by omega : (n + 1 - b) + 1 ≤ a)
      (by omega : b + 1 ≤ b + 1)
      hgp_union.2 hsep hsl₁ hsl₂ h1_ng h1_cap h1_cup h2_ng h2_cap h2_cup
    have hmem' : (P'' ∪ G').card ∈ {m : ℕ | ∃ P : Finset (EuclideanSpace ℝ (Fin 2)),
        IsPlanarGeneralPosition P ∧
          ¬ HasPlanarNGon n P ∧ ¬ HasPlanarCap a P ∧ ¬ HasPlanarCup (b + 1) P ∧ P.card = m} :=
      ⟨P'' ∪ G', hgp_union, hng, hcap, hcup, rfl⟩
    obtain ⟨-, hEbdd', -, -, -⟩ := etvNumber_bounds ⟨ha2, han, by omega, hbn1, hsum1⟩
    have hle_sup : (P'' ∪ G').card ≤ etvNumber n a (b + 1) := le_csSup hEbdd' hmem'
    rw [etvStatement] at hp'
    rw [hp'] at hle_sup
    have hIcc_split : Finset.Icc (n - (b + 1)) (a - 2) =
        insert (n - b - 1) (Finset.Icc (n - b) (a - 2)) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : n - b - 1 ∉ Finset.Icc (n - b) (a - 2) := by
      simp only [Finset.mem_Icc]; omega
    rw [hIcc_split, Finset.sum_insert hnotmem, hcard_union, hGcard] at hle_sup
    omega
  exact le_antisymm hub hlb

private lemma etvStatement_mono_a :
    ∀ k : ℕ, ∀ n a a' b : ℕ,
      IsETVTriplet n a' b → IsETVTriplet n a b → a' ≤ a → a - a' = k →
      etvStatement n a b → etvStatement n a' b := by
  intro k
  induction k with
  | zero =>
    intro n a a' b _ _ haa' hk0 hp
    have heq : a' = a := by omega
    rwa [heq]
  | succ k ih =>
    intro n a a' b ht' ht haa' hks hp
    have hlt : a' < a := by omega
    have hmid : IsETVTriplet n (a - 1) b := by
      rcases ht' with ⟨ha'2, ha'n, hb2, hbn, hsum'⟩
      rcases ht with ⟨ha2, han, -, -, hsum⟩
      exact ⟨by omega, by omega, hb2, hbn, by omega⟩
    have hp_mid : etvStatement n (a - 1) b := by
      have ha_eq : (a - 1) + 1 = a := by omega
      exact etvStatement_step_a hmid (ha_eq ▸ ht) (ha_eq ▸ hp)
    exact ih n (a - 1) a' b ht' hmid (by omega) (by omega) hp_mid

private lemma etvStatement_mono_b :
    ∀ k : ℕ, ∀ n a' b b' : ℕ,
      IsETVTriplet n a' b' → IsETVTriplet n a' b → b' ≤ b → b - b' = k →
      etvStatement n a' b → etvStatement n a' b' := by
  intro k
  induction k with
  | zero =>
    intro n a' b b' _ _ hbb' hk0 hp
    have heq : b' = b := by omega
    rwa [heq]
  | succ k ih =>
    intro n a' b b' ht' ht hbb' hks hp
    have hlt : b' < b := by omega
    have hmid : IsETVTriplet n a' (b - 1) := by
      rcases ht' with ⟨ha'2, ha'n, hb'2, hb'n, hsum'⟩
      rcases ht with ⟨-, -, hb2, hbn, hsum⟩
      exact ⟨ha'2, ha'n, by omega, by omega, by omega⟩
    have hp_mid : etvStatement n a' (b - 1) := by
      have hb_eq : (b - 1) + 1 = b := by omega
      exact etvStatement_step_b hmid (hb_eq ▸ ht) (hb_eq ▸ hp)
    exact ih n a' (b - 1) b' ht' hmid (by omega) (by omega) hp_mid

/-- **Downward monotonicity of Erdős–Tuza–Valtr (1996)**:
if `(n, a, b)` and `(n, a', b')` are Erdős–Tuza–Valtr triplets with `a' ≤ a` and `b' ≤ b`, then
`P(n, a, b) → P(n, a', b')`. -/
theorem etvStatement_mono {n a b a' b' : ℕ}
    (ht : IsETVTriplet n a b) (ht' : IsETVTriplet n a' b')
    (ha : a' ≤ a) (hb : b' ≤ b) (hp : etvStatement n a b) :
    etvStatement n a' b' := by
  have hmid : IsETVTriplet n a' b := by
    rcases ht with ⟨ha2, han, hb2, hbn, hsum⟩
    rcases ht' with ⟨ha'2, ha'n, hb'2, hb'n, hsum'⟩
    exact ⟨ha'2, ha'n, hb2, hbn, by omega⟩
  have hp1 : etvStatement n a' b :=
    etvStatement_mono_a (a - a') n a a' b hmid ht ha rfl hp
  exact etvStatement_mono_b (b - b') n a' b b' ht' hmid hb rfl hp1

/-- **Equivalence of the Erdős–Szekeres and Erdős–Tuza–Valtr Conjectures**
(Erdős–Tuza–Valtr 1996): `ErdosSzekeresConjecture ↔ ErdosTuzaValtrConjecture`. -/
theorem erdosSzekeresConjecture_iff_erdosTuzaValtrConjecture :
    ErdosSzekeresConjecture ↔ ErdosTuzaValtrConjecture := by
  constructor
  · intro hes n a b ht
    by_cases hn2 : n = 2
    · subst hn2
      rcases ht with ⟨ha2, han, hb2, hbn, -⟩
      have ha_eq : a = 2 := by omega
      have hb_eq : b = 2 := by omega
      subst ha_eq hb_eq
      exact etvStatement_add_sub_two le_rfl le_rfl
    · have hn3 : 3 ≤ n := by
        rcases ht with ⟨ha2, han, -, -, -⟩
        omega
      have ht_diag : IsETVTriplet n n n := ⟨by omega, le_rfl, by omega, le_rfl, by omega⟩
      have hp_diag : etvStatement n n n := by
        rw [etvStatement, etvNumber_diag n, hes n hn3, Nat.sub_self]
        have hIcc : Finset.Icc 0 (n - 2) = Finset.range ((n - 2) + 1) := by
          ext i; simp only [Finset.mem_Icc, Finset.mem_range]; omega
        rw [hIcc, Nat.sum_range_choose]
      rcases ht with ⟨ha2, han, hb2, hbn, hsum⟩
      exact etvStatement_mono ht_diag ⟨ha2, han, hb2, hbn, hsum⟩ han hbn hp_diag
  · intro hetv n hn
    have ht_diag : IsETVTriplet n n n := ⟨by omega, le_rfl, by omega, le_rfl, by omega⟩
    have hp_diag := hetv n n n ht_diag
    rw [etvStatement, etvNumber_diag n, Nat.sub_self] at hp_diag
    have hIcc : Finset.Icc 0 (n - 2) = Finset.range ((n - 2) + 1) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_range]; omega
    rw [hIcc, Nat.sum_range_choose] at hp_diag
    exact hp_diag

end BoundsAndMonotonicity

end EuclideanSpace
