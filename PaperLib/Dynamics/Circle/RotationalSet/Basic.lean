/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Dynamics.Circle.Lamination.Geodesic
public import PaperLib.Dynamics.Circle.RotationalSet.Orbit

import Mathlib.Tactic.IntervalCases
import PaperLib.Dynamics.Circle.Lamination.Promotion
import PaperLib.Topology.Constructions.Sym.Sym2

/-!
# Gap Structure, Principal Preimages, Goldberg's Bound, and Circle Laminations

Fundamental-domain gaps, principal preimages of `0`, Goldberg's orbit bound `k ≤ d - 1`, circular
complementary gap arcs and principal preimage subsets, convex-hull circle lamination bridges, and
concrete witnesses for rotational sets under the degree-`d` angle-multiplication map
`circleMulMap d` on `UnitAddCircle`. All results are proved unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `Dynamics.gapArc`: fundamental-domain open gap arcs of a finite subset `P : Finset UnitAddCircle`.
- `Dynamics.principalGapIndex`, `Dynamics.IsPrincipalPreimageZero`: principal gap index
  `(q - p % q) * k` and principal preimages of `0`.
- `Dynamics.complementaryGapArc`, `Dynamics.complementaryGapLength`: circular complementary open
  arcs and their lengths in `(0, 1]`.
- `Dynamics.IsPrincipalPreimageSubset`: principal preimage subsets `P' ⊂ U` supported in a
  complementary gap arc `U` of `P`.

## Main results

- `Dynamics.mem_gapArc_iff`, `Dynamics.mem_gapArc_iff_gapIndexOf`, `Dynamics.principalGapIndex_le`:
  membership and index bounds for fundamental-domain gap arcs.
- `Dynamics.exists_isPrincipalPreimageZero`, `Dynamics.IsRotationalSet.orbits_le_pred_degree`:
  existence of principal zero preimages and Goldberg's orbit bound `k ≤ d - 1`.
- `Dynamics.disjoint_complementaryGapArc`, `Dynamics.complementaryGapLength_pos`,
  `Dynamics.complementaryGapLength_le_one`, `Dynamics.sum_complementaryGapLength`: basic properties
  of complementary gap arcs and lengths.
- `Dynamics.IsPrincipalPreimageSubset.disjoint`, `Dynamics.IsPrincipalPreimageSubset.card_eq`,
  `Dynamics.exists_isPrincipalPreimageSubset_of_gap_gt`,
  `Dynamics.IsRotationalSet.exists_gap_length_gt_inv_degree`,
  `Dynamics.IsRotationalSet.exists_isPrincipalPreimageSubset`: existence, cardinality, and
  disjointness of principal preimage subsets via wrapping numbers.
- `Dynamics.isCircleLamination_convexHullBoundary_finset`,
  `Dynamics.isCircleLamination_convexHullBoundary_of_isRotationalSet`,
  `Dynamics.isCircleLamination_convexHullBoundary_union_of_isPrincipalPreimageSubset`: convex-hull
  circle laminations for finite sets, rotational sets, and unions with principal preimages.
- `Dynamics.isRotationalOrbit_five_div_twenty_six`, `Dynamics.not_isRotationalSet_too_many_orbits`:
  concrete rotational-orbit and Goldberg-bound obstruction witnesses.

## References

- L. R. Goldberg, "Fixed points of polynomial maps. I. Rotation subsets of the circles",
  *Ann. Sci. École Norm. Sup.* **25** (1992), no. 6, 679–685. `doi:10.24033/asens.1663`.
- M. Shub, "Endomorphisms of compact differentiable manifolds", *Amer. J. Math.* **91** (1969),
  175–199. `doi:10.2307/2373276`.
- W. de Melo and S. van Strien, *One-Dimensional Dynamics*, Springer, 1993,
  ISBN `978-3-642-78043-1`. `doi:10.1007/978-3-642-78043-1`.
- A. Katok and B. Hasselblatt, *Introduction to the Modern Theory of Dynamical Systems*,
  Cambridge University Press, 1995, ISBN `978-0-521-34187-5`. `doi:10.1017/cbo9780511809187`.
- J. Milnor, *Dynamics in One Complex Variable*, Vieweg, 2000, ISBN `978-3-663-08092-3`.
  `doi:10.1007/978-3-663-08092-3`.
* John C. Mayer, Michael J. Moorman, Gabriel B. Quijano, Matthew C. Williams, *Counting
  Rotational Sets for Laminations of the Unit Disk from First Principles*, arXiv:2309.11660
  (2023) (source licensed under CC BY 4.0).
-/

public section

namespace Dynamics
open Function Set
open scoped PaperLib.Sym2

section GapsAndGoldbergBound

private lemma mod_add_cancel {a N : ℕ} (ha : a < N) (c : ℕ) :
    (a + c + (N - c % N)) % N = a := by
  have hlt := Nat.mod_lt c (lt_of_le_of_lt (Nat.zero_le a) ha)
  have hz : (c + (N - c % N)) % N = 0 := by
    nth_rw 1 [← Nat.div_add_mod c N]
    rw [add_assoc, Nat.add_sub_cancel' hlt.le,
      show N * (c / N) + N = N * (c / N + 1) by ring, Nat.mul_mod_right]
  rw [Nat.add_assoc, Nat.add_mod, hz, add_zero, Nat.mod_mod, Nat.mod_eq_of_lt ha]

private lemma shift_fin_bijective {N : ℕ} (hN : 0 < N) (c : ℕ) :
    Function.Bijective (fun j : Fin N ↦ (⟨(j.val + c) % N, Nat.mod_lt _ hN⟩ : Fin N)) := by
  refine Finite.injective_iff_bijective.mp fun a b hab ↦ Fin.ext ?_
  have heq := congrArg Fin.val hab
  dsimp only at heq
  rw [← mod_add_cancel a.isLt c, ← mod_add_cancel b.isLt c]
  conv_lhs => rw [Nat.add_mod, heq, ← Nat.add_mod]

private lemma add_mul_mod_mul {i r p q k : ℕ} (hq : 0 < q) (hr : r < k) :
    (i * k + r + p * k) % (q * k) = ((i + p) % q) * k + r := by
  rw [show i * k + r + p * k = (i + p) * k + r by ring]
  conv_lhs => rw [← Nat.div_add_mod (i + p) q]
  rw [Nat.add_mul, mul_assoc q, Nat.add_assoc,
    show q * ((i + p) / q * k) = (q * k) * ((i + p) / q) by ring, Nat.mul_add_mod_self_left]
  exact Nat.mod_eq_of_lt (by nlinarith [Nat.mod_lt (i + p) hq])

/-- Fundamental-domain open gap arc in `[0, 1)` for `g ≤ P.card`. -/
@[expose] noncomputable def gapArc (P : Finset UnitAddCircle) (g : ℕ) : Set UnitAddCircle :=
  if hP : P.Nonempty then
    if g = 0 then circleIoo 0 (UnitAddCircle.coord (spatialPoint P ⟨0, hP.card_pos⟩))
    else if hlt : g < P.card then
      circleIoo
        (UnitAddCircle.coord (spatialPoint P ⟨g - 1, lt_of_le_of_lt (Nat.sub_le g 1) hlt⟩))
        (UnitAddCircle.coord (spatialPoint P ⟨g, hlt⟩))
    else if g = P.card then
      circleIoo (UnitAddCircle.coord
        (spatialPoint P ⟨P.card - 1, Nat.sub_lt hP.card_pos zero_lt_one⟩)) 1
    else ∅
  else if g = 0 then circleIoo 0 1 else ∅

/-- Definitional unfolding of `Dynamics.gapArc`. -/
lemma gapArc_def (P : Finset UnitAddCircle) (g : ℕ) :
    gapArc P g =
      if hP : P.Nonempty then
        if g = 0 then circleIoo 0 (UnitAddCircle.coord (spatialPoint P ⟨0, hP.card_pos⟩))
        else if hlt : g < P.card then
          circleIoo
            (UnitAddCircle.coord (spatialPoint P ⟨g - 1, lt_of_le_of_lt (Nat.sub_le g 1) hlt⟩))
            (UnitAddCircle.coord (spatialPoint P ⟨g, hlt⟩))
        else if g = P.card then
          circleIoo (UnitAddCircle.coord
            (spatialPoint P ⟨P.card - 1, Nat.sub_lt hP.card_pos zero_lt_one⟩)) 1
        else ∅
      else if g = 0 then circleIoo 0 1 else ∅ := rfl

private lemma mem_circleIoo_iff_coord {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (z : UnitAddCircle) :
    z ∈ circleIoo a b ↔ a < UnitAddCircle.coord z ∧ UnitAddCircle.coord z < b := by
  rw [mem_circleIoo_iff]
  refine ⟨fun ⟨x, ⟨hx1, hx2⟩, hxz⟩ ↦ ?_,
    fun ⟨h1, h2⟩ ↦ ⟨UnitAddCircle.coord z, ⟨h1, h2⟩, UnitAddCircle.coe_coord z⟩⟩
  rw [← hxz, UnitAddCircle.coord_coe_of_mem_Ico ⟨(ha.trans_lt hx1).le, hx2.trans_le hb⟩]
  exact ⟨hx1, hx2⟩

/-- Membership characterization of `gapArc P g` for arbitrary `P`, `g`, and `z`. -/
@[simp, grind =] theorem mem_gapArc_iff (P : Finset UnitAddCircle) (g : ℕ) (z : UnitAddCircle) :
    z ∈ gapArc P g ↔ g ≤ P.card ∧ z ≠ 0 ∧ z ∉ P ∧ gapIndexOf P z = g := by
  by_cases hP : P.Nonempty
  · by_cases hg0 : g = 0
    · subst hg0
      rw [gapArc_def, dite_eq_left hP, ite_eq_left rfl,
        mem_circleIoo_iff_coord le_rfl (UnitAddCircle.coord_lt_one _).le]
      simp only [Nat.zero_le, true_and, UnitAddCircle.coord_pos_iff]
      refine ⟨fun ⟨hz0, hlt⟩ ↦ ⟨hz0, fun hzP ↦ ?_, Nat.le_zero.mp
          ((gapIndexOf_le_iff P ⟨0, hP.card_pos⟩ z).mpr hlt.le)⟩,
        fun ⟨hz0, hnotP, hgap⟩ ↦ ⟨hz0, lt_of_le_of_ne
          ((gapIndexOf_le_iff P ⟨0, hP.card_pos⟩ z).mp hgap.le)
          fun h ↦ hnotP ((UnitAddCircle.coord_injective h) ▸ spatialPoint_mem P _)⟩⟩
      obtain ⟨i, rfl⟩ := exists_spatialPoint_eq hzP
      linarith [(coord_spatialPoint_le_iff P ⟨0, hP.card_pos⟩ i).mpr
        (Fin.mk_le_mk.mpr (Nat.zero_le i.val))]
    · by_cases hlt : g < P.card
      · rw [gapArc_def, dite_eq_left hP, ite_eq_right hg0, dite_eq_left hlt, mem_circleIoo_iff_coord
          (UnitAddCircle.coord_nonneg _) (UnitAddCircle.coord_lt_one _).le]
        have hg_pos : 0 < g := Nat.pos_of_ne_zero hg0
        refine ⟨fun ⟨h1, h2⟩ ↦ ⟨hlt.le, (UnitAddCircle.coord_pos_iff z).mp
            ((UnitAddCircle.coord_nonneg _).trans_lt h1), fun hzP ↦ ?_,
            le_antisymm ((gapIndexOf_le_iff P ⟨g, hlt⟩ z).mpr h2.le)
              ((le_gapIndexOf_iff hg_pos hlt.le z).mpr h1)⟩,
          fun ⟨_, _, hnotP, hgap⟩ ↦ ⟨(le_gapIndexOf_iff hg_pos hlt.le z).mp hgap.symm.le,
            lt_of_le_of_ne ((gapIndexOf_le_iff P ⟨g, hlt⟩ z).mp hgap.le)
              fun h ↦ hnotP ((UnitAddCircle.coord_injective h) ▸ spatialPoint_mem P _)⟩⟩
        obtain ⟨i, rfl⟩ := exists_spatialPoint_eq hzP
        rw [coord_spatialPoint_lt_iff, Fin.lt_def] at h1 h2; dsimp only at h1 h2; omega
      · by_cases heq : g = P.card
        · subst heq
          rw [gapArc_def, dite_eq_left hP, ite_eq_right hg0, dite_eq_right hlt, ite_eq_left rfl,
            mem_circleIoo_iff_coord (UnitAddCircle.coord_nonneg _) le_rfl]
          simp only [le_rfl, UnitAddCircle.coord_lt_one, and_true, true_and]
          refine ⟨fun h1 ↦ ⟨(UnitAddCircle.coord_pos_iff z).mp
              ((UnitAddCircle.coord_nonneg _).trans_lt h1), fun hzP ↦ ?_,
              le_antisymm (gapIndexOf_le_card P z)
                ((le_gapIndexOf_iff hP.card_pos le_rfl z).mpr h1)⟩,
            fun ⟨_, _, hgap⟩ ↦ (le_gapIndexOf_iff hP.card_pos le_rfl z).mp hgap.symm.le⟩
          obtain ⟨i, rfl⟩ := exists_spatialPoint_eq hzP
          rw [coord_spatialPoint_lt_iff, Fin.lt_def] at h1; dsimp only at h1; omega
        · rw [gapArc_def, dite_eq_left hP, ite_eq_right hg0, dite_eq_right hlt, ite_eq_right heq]
          simp only [Set.mem_empty_iff_false, false_iff, not_and]; intro hle; omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hP; subst hP
    by_cases hg0 : g = 0
    · subst hg0; rw [gapArc_def, dite_eq_right Finset.not_nonempty_empty, ite_eq_left rfl,
        mem_circleIoo_iff_coord le_rfl le_rfl]
      simp [UnitAddCircle.coord_pos_iff, UnitAddCircle.coord_lt_one, gapIndexOf_def]
    · rw [gapArc_def, dite_eq_right Finset.not_nonempty_empty, ite_eq_right hg0]
      simp only [Finset.card_empty, Nat.le_zero, Set.mem_empty_iff_false, false_iff, not_and]
      intro h0; exact absurd h0 hg0

/-- Characterization of `z ∈ gapArc P g` when `g ≤ P.card`. -/
theorem mem_gapArc_iff_gapIndexOf {P : Finset UnitAddCircle} {g : ℕ} (hg : g ≤ P.card)
    (z : UnitAddCircle) : z ∈ gapArc P g ↔ z ≠ 0 ∧ z ∉ P ∧ gapIndexOf P z = g := by
  rw [mem_gapArc_iff, and_iff_right hg]

/-- Principal gap index `(q - p % q) * k`. -/
@[expose] def principalGapIndex (p q k : ℕ) : ℕ := (q - p % q) * k

/-- Definitional unfolding of `Dynamics.principalGapIndex`. -/
lemma principalGapIndex_def (p q k : ℕ) : principalGapIndex p q k = (q - p % q) * k := rfl

/-- Upper bound `principalGapIndex p q k ≤ q * k`. -/
theorem principalGapIndex_le (p q k : ℕ) : principalGapIndex p q k ≤ q * k :=
  Nat.mul_le_mul_right k (Nat.sub_le q (p % q))

/-- Predicate expressing that `z` is a principal preimage of `0` in `gapArc P (principalGapIndex)`.
-/
@[expose] def IsPrincipalPreimageZero (d p q k : ℕ) (P : Finset UnitAddCircle)
    (z : UnitAddCircle) : Prop :=
  circleMulMap d z = 0 ∧ z ∈ gapArc P (principalGapIndex p q k)

/-- Definitional unfolding of `Dynamics.IsPrincipalPreimageZero`. -/
lemma isPrincipalPreimageZero_def (d p q k : ℕ) (P : Finset UnitAddCircle)
    (z : UnitAddCircle) :
    IsPrincipalPreimageZero d p q k P z =
      (circleMulMap d z = 0 ∧ z ∈ gapArc P (principalGapIndex p q k)) := rfl

/-- Characterization of `Dynamics.IsPrincipalPreimageZero`. -/
lemma isPrincipalPreimageZero_iff (d p q k : ℕ) (P : Finset UnitAddCircle)
    (z : UnitAddCircle) :
    IsPrincipalPreimageZero d p q k P z ↔
      circleMulMap d z = 0 ∧ z ∈ gapArc P (principalGapIndex p q k) := Iff.rfl

private lemma exists_zero_preimage_in_gap_of_baseDigit_lt {d p q k g : ℕ}
    {P : Finset UnitAddCircle} (hP : IsRotationalSet d p q k P) (hq : 1 < q)
    (hg0 : 0 < g) (hg : g < P.card)
    (hdig : baseDigit d (spatialPoint P ⟨g - 1, by omega⟩) <
      baseDigit d (spatialPoint P ⟨g, hg⟩)) :
    ∃ z : UnitAddCircle, circleMulMap d z = 0 ∧ z ∈ gapArc P g := by
  have hd_pos : 0 < d := zero_lt_one.trans hP.one_lt_degree
  let m := baseDigit d (spatialPoint P ⟨g, hg⟩)
  have hm0 : 0 < m := lt_of_le_of_lt (Nat.zero_le _) hdig
  have hmd : m < d := baseDigit_lt hd_pos _
  let z : UnitAddCircle := (((m : ℝ) / d : ℝ) : UnitAddCircle)
  have hmz : circleMulMap d z = 0 := (circleMulMap_eq_zero_iff hd_pos z).mpr ⟨⟨m, hmd⟩, rfl⟩
  have hz_coord : UnitAddCircle.coord z = (m : ℝ) / d := UnitAddCircle.coord_coe_of_mem_Ico
    ⟨by positivity, (div_lt_one (by positivity)).mpr (Nat.cast_lt.mpr hmd)⟩
  have hz0 : z ≠ 0 := (UnitAddCircle.coord_pos_iff z).mp (by rw [hz_coord]; positivity)
  have hz_notP : z ∉ P := fun hzP ↦
    hP.zero_notMem_of_one_lt hq (hmz ▸ hP.image_eq ▸ Finset.mem_image_of_mem _ hzP)
  have hd_r : (0 : ℝ) < d := Nat.cast_pos.mpr hd_pos
  have h1 : UnitAddCircle.coord (spatialPoint P ⟨g - 1, by omega⟩) < UnitAddCircle.coord z := by
    rw [hz_coord, lt_div_iff₀ hd_r, mul_comm]
    exact (Nat.floor_lt (mul_nonneg hd_r.le (UnitAddCircle.coord_nonneg _))).mp hdig
  have h2_le : UnitAddCircle.coord z ≤ UnitAddCircle.coord (spatialPoint P ⟨g, hg⟩) := by
    rw [hz_coord, div_le_iff₀ hd_r, mul_comm]
    exact Nat.floor_le (mul_nonneg hd_r.le (UnitAddCircle.coord_nonneg _))
  have h2 := lt_of_le_of_ne h2_le fun heq ↦
    hz_notP ((UnitAddCircle.coord_injective heq) ▸ spatialPoint_mem P ⟨g, hg⟩)
  exact ⟨z, hmz, (mem_gapArc_iff_gapIndexOf hg.le z).mpr ⟨hz0, hz_notP, le_antisymm
    ((gapIndexOf_le_iff P ⟨g, hg⟩ z).mpr h2.le) ((le_gapIndexOf_iff hg0 hg.le z).mpr h1)⟩⟩

/-- Every rotational set `P` admits a principal preimage of `0` inside
`gapArc P (principalGapIndex p q k)`. -/
theorem exists_isPrincipalPreimageZero {d p q k : ℕ} {P : Finset UnitAddCircle}
    (hP : IsRotationalSet d p q k P) :
    ∃ z : UnitAddCircle, IsPrincipalPreimageZero d p q k P z := by
  have hd := hP.one_lt_degree
  have hd_pos : 0 < d := zero_lt_one.trans hd
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hP.period_pos) with rfl | hq
  · -- Step 1: Fixed-point case `q = 1`, placing `z = (d - 1) / d` in the top gap.
    have hg : principalGapIndex p 1 k = P.card := by
      rw [principalGapIndex_def, Nat.mod_one, Nat.sub_zero, hP.card_eq]
    have hP_pos : 0 < P.card := by
      rw [hP.card_eq]
      exact Nat.mul_pos zero_lt_one hP.orbits_pos
    let z : UnitAddCircle := ((((d - 1 : ℕ) : ℝ) / d : ℝ) : UnitAddCircle)
    have hdz : circleMulMap d z = 0 :=
      (circleMulMap_eq_zero_iff hd_pos z).mpr ⟨⟨d - 1, by omega⟩, rfl⟩
    have hz_coord : UnitAddCircle.coord z = ((d - 1 : ℕ) : ℝ) / d :=
      UnitAddCircle.coord_coe_of_mem_Ico
        ⟨by positivity, (div_lt_one (by positivity)).mpr (Nat.cast_lt.mpr (by omega))⟩
    have hz0 : z ≠ 0 := (UnitAddCircle.coord_pos_iff z).mp
      (by rw [hz_coord]; exact div_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr hd_pos))
    let x := spatialPoint P ⟨P.card - 1, by omega⟩
    obtain ⟨m, hm⟩ := (iterate_circleMulMap_eq_self_iff hd zero_lt_one x).mp
      (hP.iterate_period_eq_self (spatialPoint_mem P _))
    have hm_lt : m.val < d - 1 := by simpa [Nat.pow_one] using m.isLt
    have hx_eq : x = (((m.val : ℝ) / ((d - 1 : ℕ) : ℝ)) : UnitAddCircle) := by
      simpa [Nat.pow_one] using hm
    have hx_coord : UnitAddCircle.coord x = (m.val : ℝ) / ((d - 1 : ℕ) : ℝ) := by
      rw [hx_eq]
      exact UnitAddCircle.coord_coe_of_mem_Ico
        ⟨by positivity, (div_lt_one (Nat.cast_pos.mpr (by omega))).mpr (Nat.cast_lt.mpr hm_lt)⟩
    have hlt_z : UnitAddCircle.coord x < UnitAddCircle.coord z := by
      rw [hx_coord, hz_coord,
        div_lt_div_iff₀ (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr hd_pos)]
      have hdm : (m.val : ℝ) ≤ ((d - 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_pred_of_lt hm_lt
      have hd1 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by exact_mod_cast Nat.cast_sub (by omega)
      have hd2 : ((d - 2 : ℕ) : ℝ) = (d : ℝ) - 2 := by exact_mod_cast Nat.cast_sub (by omega)
      nlinarith
    have hnotP : z ∉ P := fun hzP ↦ by
      obtain ⟨i, hi⟩ := exists_spatialPoint_eq hzP
      exact hlt_z.not_ge (hi ▸ (coord_spatialPoint_le_iff P i ⟨P.card - 1, by omega⟩).mpr
        (Fin.mk_le_mk.mpr (Nat.le_pred_of_lt i.isLt)))
    exact ⟨z, hdz, hg ▸ (mem_gapArc_iff_gapIndexOf le_rfl z).mpr ⟨hz0, hnotP,
      le_antisymm (gapIndexOf_le_card P z) ((le_gapIndexOf_iff hP_pos le_rfl z).mpr hlt_z)⟩⟩
  · -- Step 2: Case `1 < q`: endpoints of the principal gap swap order under `circleMulMap d`.
    have hmod_lt := Nat.mod_lt p hP.period_pos
    have hmod_pos : 0 < p % q := Nat.pos_of_ne_zero fun h0 ↦ by
      have hq1 := Nat.eq_one_of_dvd_one
        (hP.coprime.symm ▸ Nat.dvd_gcd dvd_rfl (Nat.dvd_of_mod_eq_zero h0))
      omega
    let g := principalGapIndex p q k
    have hg0 : 0 < g := Nat.mul_pos (Nat.sub_pos_of_lt hmod_lt) hP.orbits_pos
    have hg_lt : g < P.card := by
      rw [hP.card_eq]
      exact Nat.mul_lt_mul_of_pos_right (Nat.sub_lt hP.period_pos hmod_pos) hP.orbits_pos
    have hP_pos : 0 < P.card := by omega
    have h2_le : 2 ≤ P.card := by
      rw [hP.card_eq]
      nlinarith [hP.orbits_pos]
    let x_lo := spatialPoint P ⟨g - 1, by omega⟩
    let x_hi := spatialPoint P ⟨g, hg_lt⟩
    let t := p / q + 1
    have ht : (q - p % q) + p = q * t := by
      have hdiv := (Nat.div_add_mod p q).symm
      calc (q - p % q) + p = (q - p % q) + (q * (p / q) + p % q) := by rw [← hdiv]
        _ = q * (p / q) + (q - p % q + p % q) := by ring
        _ = q * (p / q) + q := by rw [Nat.sub_add_cancel hmod_lt.le]
        _ = q * t := by dsimp only [t]; ring
    have hmul_hi : circleMulMap d x_hi = spatialPoint P ⟨0, hP_pos⟩ := by
      dsimp only [x_hi]
      rw [hP.shift]
      refine congrArg (spatialPoint P) (Fin.ext ?_)
      dsimp only [g, principalGapIndex_def]
      rw [hP.card_eq, show (q - p % q) * k + p * k = ((q - p % q) + p) * k by ring, ht,
        mul_assoc, mul_comm t k, ← mul_assoc, Nat.mul_mod_right]
    have hmul_lo : circleMulMap d x_lo = spatialPoint P ⟨P.card - 1, by omega⟩ := by
      dsimp only [x_lo]
      rw [hP.shift]
      refine congrArg (spatialPoint P) (Fin.ext ?_)
      dsimp only [g, principalGapIndex_def]
      rw [hP.card_eq]
      have htot : (q - p % q) * k - 1 + p * k = (p / q) * (q * k) + (q * k - 1) := by
        have hsum : (q - p % q) * k + p * k = (p / q) * (q * k) + q * k := by
          rw [← Nat.add_mul, ht]
          dsimp only [t]
          ring
        have hg_pos' : 1 ≤ (q - p % q) * k := hg0
        have hqk_pos : 1 ≤ q * k := Nat.mul_pos hP.period_pos hP.orbits_pos
        omega
      rw [htot, Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt]
      rw [← hP.card_eq]
      omega
    -- Step 3: Deduce a strict base-`d` digit jump and extract the principal zero preimage.
    have hcoord_lt : UnitAddCircle.coord x_lo < UnitAddCircle.coord x_hi :=
      (coord_spatialPoint_lt_iff P ⟨g - 1, by omega⟩ ⟨g, hg_lt⟩).mpr (Fin.mk_lt_mk.mpr (by omega))
    have hcoord_img : UnitAddCircle.coord (circleMulMap d x_hi) <
        UnitAddCircle.coord (circleMulMap d x_lo) := by
      rw [hmul_hi, hmul_lo, coord_spatialPoint_lt_iff, Fin.lt_def]
      dsimp only
      omega
    have hd_r : (0 : ℝ) < d := Nat.cast_pos.mpr hd_pos
    have hmul_lt := mul_lt_mul_of_pos_left hcoord_lt hd_r
    have hstep_lo := coord_mul_eq_baseDigit_add d x_lo
    have hstep_hi := coord_mul_eq_baseDigit_add d x_hi
    have hdig_lt : baseDigit d x_lo < baseDigit d x_hi :=
      Nat.cast_lt.mp (by linarith : (baseDigit d x_lo : ℝ) < (baseDigit d x_hi : ℝ))
    exact exists_zero_preimage_in_gap_of_baseDigit_lt hP hq hg0 hg_lt hdig_lt

/-- **Goldberg's bound**: a rotational set for `circleMulMap d` ($d \ge 2$) has at most `d - 1`
distinct orbits (`k ≤ d - 1`). -/
theorem IsRotationalSet.orbits_le_pred_degree {d p q k : ℕ} {P : Finset UnitAddCircle}
    (hP : IsRotationalSet d p q k P) : k ≤ d - 1 := by
  have hd := hP.one_lt_degree
  have hd_pos : 0 < d := zero_lt_one.trans hd
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hP.period_pos) with rfl | hq
  · -- Step 1: Case `q = 1`: `P` embeds into the `d - 1` fixed points of `circleMulMap d`.
    have hsub : P ⊆ Finset.univ.image
        (fun m : Fin (d - 1) ↦ (((m : ℝ) / (d - 1 : ℕ) : ℝ) : UnitAddCircle)) := fun x hx ↦ by
      obtain ⟨m, hm⟩ := (iterate_circleMulMap_eq_self_iff hd zero_lt_one x).mp
        (hP.iterate_period_eq_self hx)
      exact Finset.mem_image.mpr ⟨⟨m.val, by simpa using m.isLt⟩, Finset.mem_univ _,
        by simpa [Nat.pow_one] using hm.symm⟩
    simpa [hP.card_eq] using (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
  · -- Step 2: Case `1 < q`: find a nonzero zero-preimage in each gap-index residue mod `k`.
    have hres : ∀ r : Fin k, ∃ z : UnitAddCircle,
        circleMulMap d z = 0 ∧ z ≠ 0 ∧ gapIndexOf P z % k = r.val := fun r ↦ by
      rcases eq_or_ne r.val 0 with hr0 | hr_pos
      · obtain ⟨z, hmz, hzgap⟩ := exists_isPrincipalPreimageZero hP
        have hg := principalGapIndex_le p q k
        rw [← hP.card_eq] at hg
        obtain ⟨hz0, _, hgap⟩ := (mem_gapArc_iff_gapIndexOf hg z).mp hzgap
        exact ⟨z, hmz, hz0, by rw [hgap, hr0, principalGapIndex_def, Nat.mul_mod_left]⟩
      · have hr_lt := r.isLt
        have hidx : ∀ i : Fin q, i.val * k + r.val < P.card := fun i ↦ by
          rw [hP.card_eq]
          nlinarith [i.isLt]
        let x_lo : Fin q → UnitAddCircle := fun i ↦
          spatialPoint P ⟨i.val * k + (r.val - 1), by have := hidx i; omega⟩
        let x_hi : Fin q → UnitAddCircle := fun i ↦ spatialPoint P ⟨i.val * k + r.val, hidx i⟩
        let len : Fin q → ℝ := fun i ↦ UnitAddCircle.coord (x_hi i) - UnitAddCircle.coord (x_lo i)
        have hlen_pos : ∀ i : Fin q, 0 < len i := fun i ↦ by
          dsimp only [len, x_lo, x_hi]
          rw [sub_pos, coord_spatialPoint_lt_iff, Fin.lt_def]
          dsimp only
          omega
        let σ : Fin q → Fin q := fun i ↦ ⟨(i.val + p) % q, Nat.mod_lt _ hP.period_pos⟩
        have hstep_len : ∀ i : Fin q,
            (baseDigit d (x_hi i) : ℝ) - (baseDigit d (x_lo i) : ℝ) =
              (d : ℝ) * len i - len (σ i) := fun i ↦ by
          have hm_lo : circleMulMap d (x_lo i) = x_lo (σ i) := by
            dsimp only [x_lo, σ]
            rw [hP.shift]
            exact congrArg (spatialPoint P) (Fin.ext (by
              dsimp only
              rw [hP.card_eq, add_mul_mod_mul hP.period_pos (by omega)]))
          have hm_hi : circleMulMap d (x_hi i) = x_hi (σ i) := by
            dsimp only [x_hi, σ]
            rw [hP.shift]
            exact congrArg (spatialPoint P) (Fin.ext (by
              dsimp only
              rw [hP.card_eq, add_mul_mod_mul hP.period_pos hr_lt]))
          have h1 := coord_mul_eq_baseDigit_add d (x_lo i)
          have h2 := coord_mul_eq_baseDigit_add d (x_hi i)
          rw [hm_lo] at h1
          rw [hm_hi] at h2
          dsimp only [len]
          linarith
        have hsum_len : ∑ i : Fin q, len (σ i) = ∑ i : Fin q, len i :=
          Fintype.sum_bijective σ (shift_fin_bijective hP.period_pos p) _ _ fun _ ↦ rfl
        have hsum_pos : 0 < ∑ i : Fin q,
            ((baseDigit d (x_hi i) : ℝ) - (baseDigit d (x_lo i) : ℝ)) := by
          simp_rw [hstep_len, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_len]
          have hs_pos : 0 < ∑ i : Fin q, len i := Finset.sum_pos (fun i _ ↦ hlen_pos i)
            (Finset.univ_nonempty_iff.mpr ⟨⟨0, hP.period_pos⟩⟩)
          have hd_gt : (1 : ℝ) < d := Nat.one_lt_cast.mpr hd
          nlinarith
        have hex_i : ∃ i : Fin q, baseDigit d (x_lo i) < baseDigit d (x_hi i) := by
          by_contra hnot
          push Not at hnot
          have hle0 : ∑ i : Fin q,
              ((baseDigit d (x_hi i) : ℝ) - (baseDigit d (x_lo i) : ℝ)) ≤ 0 :=
            Finset.sum_nonpos fun i _ ↦ sub_nonpos.mpr (Nat.cast_le.mpr (hnot i))
          linarith
        obtain ⟨i, hi_dig⟩ := hex_i
        have hi_lt := hidx i
        have hg0 : 0 < i.val * k + r.val := Nat.add_pos_right _ (Nat.pos_of_ne_zero hr_pos)
        have hidx_eq : (⟨i.val * k + r.val - 1, by omega⟩ : Fin P.card) =
            ⟨i.val * k + (r.val - 1), by omega⟩ :=
          Fin.ext (Nat.add_sub_assoc (Nat.pos_of_ne_zero hr_pos) _)
        obtain ⟨z, hmz, hzgap⟩ := exists_zero_preimage_in_gap_of_baseDigit_lt hP hq hg0 (hidx i)
          (by rw [hidx_eq]; exact hi_dig)
        obtain ⟨hz0, _, hgap⟩ := (mem_gapArc_iff_gapIndexOf (hidx i).le z).mp hzgap
        exact ⟨z, hmz, hz0, by rw [hgap, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr_lt]⟩
    -- Step 3: Inject `Fin k` into the `d - 1` nonzero preimages of `0`.
    choose z hz_mul hz0 hz_mod using hres
    have hz_inj : Function.Injective z :=
      fun r₁ r₂ heq ↦ Fin.ext (by rw [← hz_mod r₁, ← hz_mod r₂, heq])
    let preim : Finset UnitAddCircle := Finset.univ.image
      (fun m : Fin (d - 1) ↦ (((m.val + 1 : ℕ) : ℝ) / (d : ℝ) : UnitAddCircle))
    have hsub : Finset.univ.image z ⊆ preim := fun w hw ↦ by
      obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hw
      obtain ⟨m, hm⟩ := (circleMulMap_eq_zero_iff hd_pos (z r)).mp (hz_mul r)
      have hm0 : m.val ≠ 0 := fun h0 ↦ hz0 r (by rw [hm, h0]; simp)
      refine Finset.mem_image.mpr ⟨⟨m.val - 1, by omega⟩, Finset.mem_univ _, ?_⟩
      simp only [Nat.sub_add_cancel (Nat.pos_of_ne_zero hm0)]
      exact hm.symm
    simpa [Finset.card_image_of_injective _ hz_inj] using
      (Finset.card_le_card hsub).trans Finset.card_image_le

/-- The `j`-th complementary open arc $(x_j, x_{(j+1) \bmod N})_{\mathrm{cyc}}$ of `P`. -/
@[expose] noncomputable def complementaryGapArc (P : Finset UnitAddCircle) (j : Fin P.card) :
    Set UnitAddCircle :=
  circleIoo (UnitAddCircle.coord (spatialPoint P j))
    (if h : j.val + 1 < P.card then UnitAddCircle.coord (spatialPoint P ⟨j.val + 1, h⟩)
     else UnitAddCircle.coord (spatialPoint P ⟨0, Fin.pos j⟩) + 1)

/-- Definitional unfolding of `Dynamics.complementaryGapArc`. -/
lemma complementaryGapArc_def (P : Finset UnitAddCircle) (j : Fin P.card) :
    complementaryGapArc P j =
      circleIoo (UnitAddCircle.coord (spatialPoint P j))
        (if h : j.val + 1 < P.card then UnitAddCircle.coord (spatialPoint P ⟨j.val + 1, h⟩)
         else UnitAddCircle.coord (spatialPoint P ⟨0, Fin.pos j⟩) + 1) := rfl

/-- The arc length $\ell_j \in (0, 1]$ of the `j`-th complementary open arc of `P`. -/
@[expose] noncomputable def complementaryGapLength (P : Finset UnitAddCircle) (j : Fin P.card) :
    ℝ :=
  (if h : j.val + 1 < P.card then UnitAddCircle.coord (spatialPoint P ⟨j.val + 1, h⟩)
   else UnitAddCircle.coord (spatialPoint P ⟨0, Fin.pos j⟩) + 1) -
    UnitAddCircle.coord (spatialPoint P j)

/-- Definitional unfolding of `Dynamics.complementaryGapLength`. -/
lemma complementaryGapLength_def (P : Finset UnitAddCircle) (j : Fin P.card) :
    complementaryGapLength P j =
      (if h : j.val + 1 < P.card then UnitAddCircle.coord (spatialPoint P ⟨j.val + 1, h⟩)
       else UnitAddCircle.coord (spatialPoint P ⟨0, Fin.pos j⟩) + 1) -
        UnitAddCircle.coord (spatialPoint P j) := rfl

/-- Every complementary gap arc is disjoint from `P`. -/
theorem disjoint_complementaryGapArc (P : Finset UnitAddCircle) (j : Fin P.card) :
    Disjoint (complementaryGapArc P j) (P : Set UnitAddCircle) := by
  rw [Set.disjoint_left]
  intro z hz hzm
  obtain ⟨i, rfl⟩ := exists_spatialPoint_eq hzm
  obtain ⟨x, ⟨hx1, hx2⟩, hxz⟩ := (mem_circleIoo_iff _ _ _).mp hz
  obtain ⟨k, hk⟩ := (UnitAddCircle.coe_eq_coe_iff_exists_int_sub x
    (UnitAddCircle.coord (spatialPoint P i))).mp (by rw [hxz, UnitAddCircle.coe_coord])
  have hci_nn := UnitAddCircle.coord_nonneg (spatialPoint P i)
  have hci_lt := UnitAddCircle.coord_lt_one (spatialPoint P i)
  have hcj_nn := UnitAddCircle.coord_nonneg (spatialPoint P j)
  split_ifs at hx2 with hlt
  · have hcj1_lt := UnitAddCircle.coord_lt_one (spatialPoint P ⟨j.val + 1, hlt⟩)
    have hk_gt : (-1 : ℤ) < k := by exact_mod_cast (by linarith : (-1 : ℝ) < k)
    have hk_lt : k < (1 : ℤ) := by exact_mod_cast (by linarith : (k : ℝ) < 1)
    have hk0 : k = 0 := by omega
    rw [hk0, Int.cast_zero] at hk
    have hi1 := (coord_spatialPoint_lt_iff P j i).mp (by linarith)
    have hi2 := (coord_spatialPoint_lt_iff P i ⟨j.val + 1, hlt⟩).mp (by linarith)
    rw [Fin.lt_def] at hi1 hi2
    dsimp only at hi1 hi2
    omega
  · have hc0_lt := UnitAddCircle.coord_lt_one (spatialPoint P ⟨0, Fin.pos j⟩)
    have hk_gt : (-1 : ℤ) < k := by exact_mod_cast (by linarith : (-1 : ℝ) < k)
    have hk_lt : k < (2 : ℤ) := by exact_mod_cast (by linarith : (k : ℝ) < 2)
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · rw [Int.cast_zero] at hk
      have hij := (coord_spatialPoint_lt_iff P j i).mp (by linarith)
      rw [Fin.lt_def] at hij
      omega
    · rw [Int.cast_one] at hk
      have hi0 := (coord_spatialPoint_lt_iff P i ⟨0, Fin.pos j⟩).mp (by linarith)
      rw [Fin.lt_def] at hi0
      dsimp only at hi0
      omega

/-- Every complementary gap length is strictly positive. -/
theorem complementaryGapLength_pos (P : Finset UnitAddCircle) (j : Fin P.card) :
    0 < complementaryGapLength P j := by
  rw [complementaryGapLength_def]
  split_ifs
  · rw [sub_pos, coord_spatialPoint_lt_iff, Fin.lt_def]
    dsimp only
    omega
  · linarith [UnitAddCircle.coord_lt_one (spatialPoint P j),
      UnitAddCircle.coord_nonneg (spatialPoint P ⟨0, Fin.pos j⟩)]

/-- Every complementary gap length is at most `1`. -/
theorem complementaryGapLength_le_one (P : Finset UnitAddCircle) (j : Fin P.card) :
    complementaryGapLength P j ≤ 1 := by
  rw [complementaryGapLength_def]
  split_ifs with hlt
  · linarith [UnitAddCircle.coord_nonneg (spatialPoint P j),
      UnitAddCircle.coord_lt_one (spatialPoint P ⟨j.val + 1, hlt⟩)]
  · linarith [(coord_spatialPoint_le_iff P ⟨0, Fin.pos j⟩ j).mpr
      (Fin.mk_le_mk.mpr (Nat.zero_le j.val))]

/-- The complementary gap lengths of any nonempty `P : Finset UnitAddCircle` sum to `1`. -/
theorem sum_complementaryGapLength {P : Finset UnitAddCircle} (hP : P.Nonempty) :
    ∑ j : Fin P.card, complementaryGapLength P j = 1 := by
  have hsum : ∀ m, m < P.card →
      ∑ j ∈ (Finset.univ : Finset (Fin P.card)).filter (·.val ≤ m), complementaryGapLength P j =
        (if h : m + 1 < P.card then UnitAddCircle.coord (spatialPoint P ⟨m + 1, h⟩)
         else UnitAddCircle.coord (spatialPoint P ⟨0, hP.card_pos⟩) + 1) -
          UnitAddCircle.coord (spatialPoint P ⟨0, hP.card_pos⟩) := by
    intro m
    induction m with
    | zero =>
      intro _
      have hfilt : (Finset.univ : Finset (Fin P.card)).filter (·.val ≤ 0) =
          {⟨0, hP.card_pos⟩} := by
        ext j
        simp [Fin.ext_iff]
      rw [hfilt, Finset.sum_singleton, complementaryGapLength_def]
    | succ m ih =>
      intro hm
      have hsplit : (Finset.univ : Finset (Fin P.card)).filter (·.val ≤ m + 1) =
          insert ⟨m + 1, hm⟩ ((Finset.univ : Finset (Fin P.card)).filter (·.val ≤ m)) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      rw [hsplit, Finset.sum_insert (by simp), ih (by omega), dite_eq_left hm,
        complementaryGapLength_def]
      dsimp only
      ring
  have hall : (Finset.univ : Finset (Fin P.card)) =
      (Finset.univ : Finset (Fin P.card)).filter (·.val ≤ P.card - 1) := by
    ext j
    simp only [Finset.mem_univ, Finset.mem_filter, true_and, true_iff]
    exact Nat.le_pred_of_lt j.isLt
  rw [hall, hsum (P.card - 1) (Nat.sub_lt hP.card_pos zero_lt_one), dite_eq_right (by omega)]
  ring

/-- Principal preimage subset `P' ⊂ U` of `P` under `circleMulMap d`. -/
@[expose] def IsPrincipalPreimageSubset (d : ℕ) (P P' : Finset UnitAddCircle)
    (U : Set UnitAddCircle) : Prop :=
  (∃ j : Fin P.card, U = complementaryGapArc P j) ∧ (P' : Set UnitAddCircle) ⊆ U ∧
    (∃ u v : ℝ, u < v ∧ v - u < 1 / (d : ℝ) ∧
      circleIoo u v ⊆ U ∧ (P' : Set UnitAddCircle) ⊆ circleIoo u v) ∧
    Set.BijOn (circleMulMap d) (P' : Set UnitAddCircle) (P : Set UnitAddCircle)

/-- Definitional unfolding of `Dynamics.IsPrincipalPreimageSubset`. -/
lemma isPrincipalPreimageSubset_def (d : ℕ) (P P' : Finset UnitAddCircle)
    (U : Set UnitAddCircle) :
    IsPrincipalPreimageSubset d P P' U =
      ((∃ j : Fin P.card, U = complementaryGapArc P j) ∧ (P' : Set UnitAddCircle) ⊆ U ∧
        (∃ u v : ℝ, u < v ∧ v - u < 1 / (d : ℝ) ∧
          circleIoo u v ⊆ U ∧ (P' : Set UnitAddCircle) ⊆ circleIoo u v) ∧
        Set.BijOn (circleMulMap d) (P' : Set UnitAddCircle) (P : Set UnitAddCircle)) := rfl

/-- Characterization of `Dynamics.IsPrincipalPreimageSubset`. -/
lemma isPrincipalPreimageSubset_iff (d : ℕ) (P P' : Finset UnitAddCircle)
    (U : Set UnitAddCircle) :
    IsPrincipalPreimageSubset d P P' U ↔
      (∃ j : Fin P.card, U = complementaryGapArc P j) ∧ (P' : Set UnitAddCircle) ⊆ U ∧
        (∃ u v : ℝ, u < v ∧ v - u < 1 / (d : ℝ) ∧
          circleIoo u v ⊆ U ∧ (P' : Set UnitAddCircle) ⊆ circleIoo u v) ∧
        Set.BijOn (circleMulMap d) (P' : Set UnitAddCircle) (P : Set UnitAddCircle) := Iff.rfl

/-- Every principal preimage `P'` of `P` is disjoint from `P`. -/
theorem IsPrincipalPreimageSubset.disjoint {d : ℕ} {P P' : Finset UnitAddCircle}
    {U : Set UnitAddCircle} (h : IsPrincipalPreimageSubset d P P' U) : Disjoint P' P := by
  obtain ⟨j, rfl⟩ := h.1
  exact Finset.disjoint_iff_ne.mpr fun _ hx _ hy heq ↦
    Set.disjoint_left.mp (disjoint_complementaryGapArc P j) (h.2.1 hx) (heq ▸ hy)

/-- Every principal preimage `P'` of `P` has the same cardinality as `P`. -/
theorem IsPrincipalPreimageSubset.card_eq {d : ℕ} {P P' : Finset UnitAddCircle}
    {U : Set UnitAddCircle} (h : IsPrincipalPreimageSubset d P P' U) : P'.card = P.card := by
  rw [← Finset.card_image_of_injOn h.2.2.2.injOn]
  congr 1
  ext y
  simp only [← Finset.mem_coe]
  exact ⟨fun hy ↦ by obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy; exact h.2.2.2.mapsTo hx,
    fun hy ↦ let ⟨x, hx, hxy⟩ := h.2.2.2.surjOn hy; Finset.mem_image.mpr ⟨x, hx, hxy⟩⟩

/-- Every complementary gap arc of length `> 1 / d` ($d > 1$) supports a principal preimage `P'`. -/
theorem exists_isPrincipalPreimageSubset_of_gap_gt {d : ℕ} (hd : 1 < d)
    {P : Finset UnitAddCircle} (j : Fin P.card)
    (hlen : 1 / (d : ℝ) < complementaryGapLength P j) :
    ∃ P' : Finset UnitAddCircle, IsPrincipalPreimageSubset d P P' (complementaryGapArc P j) := by
  -- Step 1: Pigeonhole a basepoint `y ∈ (d * a, d * b - 1)` whose projection avoids `P`.
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (zero_lt_one.trans hd)
  let a := UnitAddCircle.coord (spatialPoint P j)
  let b := if h : j.val + 1 < P.card then UnitAddCircle.coord (spatialPoint P ⟨j.val + 1, h⟩)
    else UnitAddCircle.coord (spatialPoint P ⟨0, Fin.pos j⟩) + 1
  have hab : 1 / (d : ℝ) < b - a := by simpa [complementaryGapLength_def, a, b] using hlen
  let L : ℝ := min ((d : ℝ) * (b - a) - 1) (1 / 2)
  have hL_pos : 0 < L := lt_min (by
    have hgt := mul_lt_mul_of_pos_left hab hd_pos
    rw [mul_one_div_cancel hd_pos.ne'] at hgt
    linarith) (by norm_num)
  have hL_lt1 : L < 1 := (min_le_right _ _).trans_lt (by norm_num)
  let yFn : Fin (P.card + 1) → ℝ := fun t ↦
    (d : ℝ) * a + ((t.val + 1 : ℕ) : ℝ) / ((P.card + 2 : ℕ) : ℝ) * L
  have hy_mem : ∀ t, yFn t ∈ Set.Ico ((d : ℝ) * a) ((d : ℝ) * a + 1) := fun t ↦ by
    have hfp : 0 < ((t.val + 1 : ℕ) : ℝ) / ((P.card + 2 : ℕ) : ℝ) := by positivity
    have hflt : ((t.val + 1 : ℕ) : ℝ) / ((P.card + 2 : ℕ) : ℝ) < 1 :=
      (div_lt_one (by positivity)).mpr (Nat.cast_lt.mpr (by omega))
    exact ⟨by nlinarith, by nlinarith⟩
  have hy_inj : Function.Injective (fun t : Fin (P.card + 1) ↦ (yFn t : UnitAddCircle)) := by
    intro t₁ t₂ ht
    have heq := UnitAddCircle.injOn_coe_Ico ((d : ℝ) * a) (hy_mem t₁) (hy_mem t₂) ht
    have hfrac := mul_right_cancel₀ hL_pos.ne' ((add_right_inj ((d : ℝ) * a)).mp heq)
    have hnat := (div_left_inj₀ (by positivity : ((P.card + 2 : ℕ) : ℝ) ≠ 0)).mp hfrac
    exact Fin.ext (by exact_mod_cast Nat.succ.inj (Nat.cast_injective hnat))
  have hex_t : ∃ t : Fin (P.card + 1), (yFn t : UnitAddCircle) ∉ P := by
    classical
    by_contra hnot
    push Not at hnot
    let img := (Finset.univ : Finset (Fin (P.card + 1))).image (fun t ↦ (yFn t : UnitAddCircle))
    have hle := Finset.card_le_card (s := img) (t := P) (fun z hz ↦ by
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hz
      exact hnot t)
    rw [Finset.card_image_of_injective _ hy_inj, Finset.card_fin] at hle
    omega
  obtain ⟨t₀, ht₀⟩ := hex_t
  let y := yFn t₀
  have hda_lt_y : (d : ℝ) * a < y := by
    have : 0 < ((t₀.val + 1 : ℕ) : ℝ) / ((P.card + 2 : ℕ) : ℝ) * L := by positivity
    dsimp [y, yFn]
    linarith
  have hy_add_lt : y + 1 < (d : ℝ) * b := by
    have hflt : ((t₀.val + 1 : ℕ) : ℝ) / ((P.card + 2 : ℕ) : ℝ) < 1 :=
      (div_lt_one (by positivity)).mpr (Nat.cast_lt.mpr (by omega))
    have hL_le : L ≤ (d : ℝ) * (b - a) - 1 := min_le_left _ _
    dsimp [y, yFn]
    nlinarith
  -- Step 2: Lift `P` into `(y, y + 1)` and scale by `1 / d` to build the preimage `P'`.
  let lift : UnitAddCircle → UnitAddCircle := fun x ↦
    (((AddCircle.equivIco (1 : ℝ) y x : ℝ) / (d : ℝ)) : UnitAddCircle)
  let P' := P.image lift
  have hlift_coord : ∀ x ∈ P, y < (AddCircle.equivIco (1 : ℝ) y x : ℝ) ∧
      (AddCircle.equivIco (1 : ℝ) y x : ℝ) < y + 1 := fun x hxP ↦ by
    have hmem := (AddCircle.equivIco (1 : ℝ) y x).property
    have hne : (AddCircle.equivIco (1 : ℝ) y x : ℝ) ≠ y := fun heq ↦
      (show (y : UnitAddCircle) ∉ P from ht₀) (by rw [← heq, AddCircle.coe_equivIco]; exact hxP)
    exact ⟨lt_of_le_of_ne hmem.1 hne.symm, by simpa using hmem.2⟩
  have hlift_mul : ∀ x : UnitAddCircle, circleMulMap d (lift x) = x := fun x ↦ by
    change circleMulMap d (((AddCircle.equivIco (1 : ℝ) y x : ℝ) / (d : ℝ)) : UnitAddCircle) = x
    rw [circleMulMap_coe, mul_div_cancel₀ _ hd_pos.ne', AddCircle.coe_equivIco]
  -- Step 3: Enclose `P'` in a subarc `circleIoo u v ⊆ complementaryGapArc P j` of length `< 1 / d`.
  let coords := P.image (fun x ↦ (AddCircle.equivIco (1 : ℝ) y x : ℝ) / (d : ℝ))
  have hcoords_ne : coords.Nonempty := ⟨_, Finset.mem_image_of_mem _ (spatialPoint_mem P j)⟩
  let u₀ := coords.min' hcoords_ne
  let v₀ := coords.max' hcoords_ne
  have hu₀_gt : y / d < u₀ := by
    obtain ⟨x, hxP, hxu⟩ := Finset.mem_image.mp (Finset.min'_mem coords hcoords_ne)
    change _ = u₀ at hxu
    rw [← hxu]
    exact div_lt_div_of_pos_right (hlift_coord x hxP).1 hd_pos
  have hv₀_lt : v₀ < (y + 1) / d := by
    obtain ⟨x, hxP, hxv⟩ := Finset.mem_image.mp (Finset.max'_mem coords hcoords_ne)
    change _ = v₀ at hxv
    rw [← hxv]
    exact div_lt_div_of_pos_right (hlift_coord x hxP).2 hd_pos
  have huv₀ : u₀ ≤ v₀ := Finset.min'_le _ _ (Finset.max'_mem coords hcoords_ne)
  let u := (y / d + u₀) / 2
  let v := (v₀ + (y + 1) / d) / 2
  have huv : u < v := by
    dsimp [u, v]
    linarith
  have hsub_len : v - u < 1 / (d : ℝ) := by
    have : (y + 1) / (d : ℝ) - y / (d : ℝ) = 1 / (d : ℝ) := by ring
    dsimp [u, v]
    linarith
  have ha_lt_yd : a < y / d := (lt_div_iff₀ hd_pos).mpr (by linarith [mul_comm a (d : ℝ)])
  have hy1d_lt_b : (y + 1) / d < b := (div_lt_iff₀ hd_pos).mpr (by linarith [mul_comm b (d : ℝ)])
  have hau : a < u := by
    dsimp [u]
    linarith
  have hvb : v < b := by
    dsimp [v]
    linarith
  have hJ_sub : circleIoo u v ⊆ complementaryGapArc P j := fun z hz ↦ by
    obtain ⟨r, ⟨hr1, hr2⟩, rfl⟩ := (mem_circleIoo_iff u v z).mp hz
    exact (mem_circleIoo_iff a b _).mpr ⟨r, ⟨hau.trans hr1, hr2.trans hvb⟩, rfl⟩
  have hP'_J : (P' : Set UnitAddCircle) ⊆ circleIoo u v := fun z hz ↦ by
    obtain ⟨x, hxP, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hz)
    have hge : u₀ ≤ (AddCircle.equivIco (1 : ℝ) y x : ℝ) / d :=
      Finset.min'_le coords _ (Finset.mem_image_of_mem _ hxP)
    have hle : (AddCircle.equivIco (1 : ℝ) y x : ℝ) / d ≤ v₀ :=
      Finset.le_max' coords _ (Finset.mem_image_of_mem _ hxP)
    exact (mem_circleIoo_iff u v _).mpr ⟨(AddCircle.equivIco (1 : ℝ) y x : ℝ) / d,
      ⟨by dsimp [u]; linarith, by dsimp [v]; linarith⟩, rfl⟩
  refine ⟨P', ⟨j, rfl⟩, hP'_J.trans hJ_sub, ⟨u, v, huv, hsub_len, hJ_sub, hP'_J⟩,
    fun z hz ↦ ?_, fun z₁ hz₁ z₂ hz₂ hfeq ↦ ?_, fun x hxP ↦ ?_⟩
  · obtain ⟨x, hxP, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hz)
    rwa [hlift_mul]
  · obtain ⟨x₁, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hz₁)
    obtain ⟨x₂, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hz₂)
    rw [hlift_mul, hlift_mul] at hfeq
    rw [hfeq]
  · exact ⟨lift x, Finset.mem_coe.mpr (Finset.mem_image_of_mem lift hxP), hlift_mul x⟩

/-- Every rotational set `P` for `circleMulMap d` ($d \ge 2$) has a gap of length `> 1 / d`. -/
theorem IsRotationalSet.exists_gap_length_gt_inv_degree {d p q k : ℕ}
    {P : Finset UnitAddCircle} (hP : IsRotationalSet d p q k P) :
    ∃ j : Fin P.card, 1 / (d : ℝ) < complementaryGapLength P j := by
  -- Step 1: Express `d * ℓ_j - ℓ_{τ(j)}` as an integer wrapping number `wrapInt j`.
  have hd := hP.one_lt_degree
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (zero_lt_one.trans hd)
  have hP_pos : 0 < P.card := by
    rw [hP.card_eq]
    exact Nat.mul_pos hP.period_pos hP.orbits_pos
  let succIdx : Fin P.card → Fin P.card := fun j ↦ ⟨(j.val + p * k) % P.card, Nat.mod_lt _ hP_pos⟩
  let nextIdx : Fin P.card → Fin P.card := fun j ↦ ⟨(j.val + 1) % P.card, Nat.mod_lt _ hP_pos⟩
  have hnext_coord : ∀ j : Fin P.card,
      complementaryGapLength P j = UnitAddCircle.coord (spatialPoint P (nextIdx j)) -
        UnitAddCircle.coord (spatialPoint P j) + (if j.val + 1 < P.card then (0 : ℝ) else 1) := by
    intro j
    rw [complementaryGapLength_def]
    split_ifs with hlt
    · rw [show nextIdx j = ⟨j.val + 1, hlt⟩ from Fin.ext (Nat.mod_eq_of_lt hlt)]
      ring
    · have hlast : j.val + 1 = P.card := by omega
      rw [show nextIdx j = ⟨0, hP_pos⟩ from Fin.ext (by simp [nextIdx, hlast])]
      ring
  have hnext_succ : ∀ j : Fin P.card, nextIdx (succIdx j) = succIdx (nextIdx j) := fun j ↦
    Fin.ext (by
      dsimp only [nextIdx, succIdx, Fin.val_mk]
      rw [Nat.mod_add_mod, show (j.val + 1) % P.card + p * k = p * k + (j.val + 1) % P.card by ring,
        Nat.add_mod_mod]
      congr 1
      ring)
  let wrapInt : Fin P.card → ℤ := fun j ↦
    (baseDigit d (spatialPoint P (nextIdx j)) : ℤ) - (baseDigit d (spatialPoint P j) : ℤ) +
      (if j.val + 1 < P.card then (0 : ℤ) else (d : ℤ)) -
      (if (succIdx j).val + 1 < P.card then (0 : ℤ) else 1)
  have hwrap_eq : ∀ j : Fin P.card,
      (d : ℝ) * complementaryGapLength P j - complementaryGapLength P (succIdx j) =
        (wrapInt j : ℝ) := fun j ↦ by
    have hmul_j : circleMulMap d (spatialPoint P j) = spatialPoint P (succIdx j) := hP.shift j
    have hmul_j1 : circleMulMap d (spatialPoint P (nextIdx j)) =
        spatialPoint P (nextIdx (succIdx j)) := by
      rw [hnext_succ, hP.shift (nextIdx j)]
    have h1 := coord_mul_eq_baseDigit_add d (spatialPoint P j)
    have h2 := coord_mul_eq_baseDigit_add d (spatialPoint P (nextIdx j))
    rw [hmul_j] at h1
    rw [hmul_j1] at h2
    rw [hnext_coord j, hnext_coord (succIdx j)]
    dsimp only [wrapInt]
    split_ifs <;> push_cast <;> linarith
  -- Step 2: Each wrapping number is nonnegative and their sum equals `d - 1 > 0`.
  have hwrap_nonneg : ∀ j : Fin P.card, 0 ≤ wrapInt j := fun j ↦ by
    have hpos := mul_pos hd_pos (complementaryGapLength_pos P j)
    have hle1 := complementaryGapLength_le_one P (succIdx j)
    have hgt : (-1 : ℤ) < wrapInt j := by exact_mod_cast (by rw [← hwrap_eq j]; linarith :
      (-1 : ℝ) < (wrapInt j : ℝ))
    omega
  have hsum_wrap : ∑ j : Fin P.card, (wrapInt j : ℝ) = (d : ℝ) - 1 := by
    have h1 := sum_complementaryGapLength (Finset.card_pos.mp hP_pos)
    have h2 : ∑ j : Fin P.card, complementaryGapLength P (succIdx j) = 1 :=
      (Fintype.sum_bijective succIdx (shift_fin_bijective hP_pos (p * k)) _ _ fun _ ↦ rfl).trans h1
    simp_rw [← hwrap_eq, Finset.sum_sub_distrib, ← Finset.mul_sum]
    change (d : ℝ) * ∑ j : Fin P.card, complementaryGapLength P j -
      ∑ j : Fin P.card, complementaryGapLength P (succIdx j) = (d : ℝ) - 1
    rw [h1, h2]
    ring
  -- Step 3: Extract `j` with `wrapInt j ≥ 1`, yielding `ℓ_j > 1 / d`.
  have hex : ∃ j : Fin P.card, 1 ≤ wrapInt j := by
    by_contra hnot
    push Not at hnot
    have hsum0 : ∑ j : Fin P.card, (wrapInt j : ℝ) = 0 := Finset.sum_eq_zero fun j _ ↦ by
      have := hnot j
      have := hwrap_nonneg j
      exact_mod_cast (by omega : wrapInt j = 0)
    rw [hsum_wrap] at hsum0
    have hd_gt : (1 : ℝ) < d := Nat.one_lt_cast.mpr hd
    linarith
  obtain ⟨j, hj⟩ := hex
  have hgt1 : (1 : ℝ) ≤ (wrapInt j : ℝ) := by exact_mod_cast hj
  have hmul_gt : 1 < complementaryGapLength P j * (d : ℝ) := by
    linarith [hwrap_eq j, complementaryGapLength_pos P (succIdx j)]
  exact ⟨j, by rwa [one_div, inv_lt_iff_one_lt_mul₀ hd_pos]⟩

/-- Every rotational set `P` for `circleMulMap d` ($d \ge 2$) admits a principal preimage `P'`. -/
theorem IsRotationalSet.exists_isPrincipalPreimageSubset {d p q k : ℕ}
    {P : Finset UnitAddCircle} (hP : IsRotationalSet d p q k P) :
    ∃ (P' : Finset UnitAddCircle) (U : Set UnitAddCircle),
      IsPrincipalPreimageSubset d P P' U := by
  obtain ⟨j, hj⟩ := hP.exists_gap_length_gt_inv_degree
  obtain ⟨P', hP'⟩ := exists_isPrincipalPreimageSubset_of_gap_gt hP.one_lt_degree j hj
  exact ⟨P', complementaryGapArc P j, hP'⟩

end GapsAndGoldbergBound

section LaminationAndWitnesses

/-- The convex-hull boundary `Order.Circular.convexHullBoundary (P : Set UnitAddCircle)` of any
finite subset `P : Finset UnitAddCircle` is a circle lamination. -/
theorem isCircleLamination_convexHullBoundary_finset (P : Finset UnitAddCircle) :
    Order.Circular.IsCircleLamination
      (Order.Circular.convexHullBoundary (P : Set UnitAddCircle)) := by
  refine Order.Circular.isCircleLamination_convexHullBoundary_of_isClosed ?_
  have hcl := P.finite_toSet.isClosed.closure_eq
  have hsub : Order.Circular.convexHullBoundary (P : Set UnitAddCircle) ⊆
      Subtype.val ⁻¹' ((fun ab : UnitAddCircle × UnitAddCircle ↦ s(ab.1, ab.2)) ''
        ((P : Set UnitAddCircle) ×ˢ (P : Set UnitAddCircle))) := fun p hp ↦ by
    rcases (Order.Circular.mem_convexHullBoundary (P : Set UnitAddCircle) p).mp hp with ⟨G, hG, rfl⟩
    rcases Order.Circular.isComplementaryGap_iff.mp hG with ⟨hprop, hl, hr, _⟩
    rw [hcl] at hl hr
    exact ⟨⟨G.leftEndpoint, G.rightEndpoint⟩, ⟨hl, hr⟩,
      (Order.Circular.ClosedArc.coe_endpointPair hprop).symm⟩
  exact (((P.finite_toSet.prod P.finite_toSet).image _).preimage
    Subtype.val_injective.injOn).subset hsub |>.isClosed

/-- The convex-hull boundary of any rotational set `P` is a circle lamination. -/
theorem isCircleLamination_convexHullBoundary_of_isRotationalSet {d p q k : ℕ}
    {P : Finset UnitAddCircle} (hP : IsRotationalSet d p q k P) :
    Order.Circular.IsCircleLamination
      (Order.Circular.convexHullBoundary (P : Set UnitAddCircle)) := by
  cases hP
  exact isCircleLamination_convexHullBoundary_finset P

private lemma cIoo_unitAddCircle_eq_circleIoo {a b : UnitAddCircle} (hab : a ≠ b) :
    Set.cIoo a b = circleIoo (UnitAddCircle.coord a)
      (if UnitAddCircle.coord a < UnitAddCircle.coord b then UnitAddCircle.coord b
       else UnitAddCircle.coord b + 1) := by
  ext z
  rw [Set.mem_cIoo, ← isPositivelyOrientedTriple_iff_sbtw]
  constructor
  · rintro ⟨x, y, w, hx, hy, hw, hxy, hyw, hwx⟩
    let k : ℤ := ⌊x⌋
    have ha_k : x - k ∈ Set.Ico (0 : ℝ) 1 :=
      ⟨sub_nonneg.mpr (Int.floor_le x), sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one x)⟩
    have hax : x - k = UnitAddCircle.coord a := by
      have hc : (((x - k : ℝ)) : UnitAddCircle) = a := (UnitAddCircle.coe_sub_int x k).trans hx
      rw [← hc, UnitAddCircle.coord_coe_of_mem_Ico ha_k]
    have hwk1_coe : (((w - k - 1 : ℝ)) : UnitAddCircle) = b := by
      rw [show w - k - 1 = w - (k + 1 : ℤ) by push_cast; ring, UnitAddCircle.coe_sub_int, hw]
    have hwk_coe : (((w - k : ℝ)) : UnitAddCircle) = b := (UnitAddCircle.coe_sub_int w k).trans hw
    split_ifs with hlt
    · have hlt_w : w - k < 1 := by
        by_contra hge
        have hbw : w - k - 1 = UnitAddCircle.coord b := by
          rw [← hwk1_coe, UnitAddCircle.coord_coe_of_mem_Ico ⟨by linarith, by linarith [ha_k.2]⟩]
        linarith
      have hbw : w - k = UnitAddCircle.coord b := by
        rw [← hwk_coe, UnitAddCircle.coord_coe_of_mem_Ico ⟨by linarith [ha_k.1], hlt_w⟩]
      exact (mem_circleIoo_iff _ _ z).mpr ⟨y - k, ⟨by linarith, by linarith⟩,
        (UnitAddCircle.coe_sub_int y k).trans hy⟩
    · have hge_w : 1 ≤ w - k := by
        by_contra hlt1
        have hbw : w - k = UnitAddCircle.coord b := by
          rw [← hwk_coe, UnitAddCircle.coord_coe_of_mem_Ico ⟨by linarith [ha_k.1], not_le.mp hlt1⟩]
        exact hlt (by linarith)
      have hbw : w - k - 1 = UnitAddCircle.coord b := by
        rw [← hwk1_coe, UnitAddCircle.coord_coe_of_mem_Ico ⟨by linarith, by linarith [ha_k.2]⟩]
      exact (mem_circleIoo_iff _ _ z).mpr ⟨y - k, ⟨by linarith, by linarith⟩,
        (UnitAddCircle.coe_sub_int y k).trans hy⟩
  · intro hz
    obtain ⟨t, ⟨ht1, ht2⟩, rfl⟩ := (mem_circleIoo_iff _ _ z).mp hz
    refine ⟨UnitAddCircle.coord a, t,
      (if UnitAddCircle.coord a < UnitAddCircle.coord b then UnitAddCircle.coord b
       else UnitAddCircle.coord b + 1), UnitAddCircle.coe_coord a, rfl, ?_, ht1, ht2, ?_⟩
    · split_ifs
      · exact UnitAddCircle.coe_coord b
      · rw [AddCircle.coe_add_period, UnitAddCircle.coe_coord]
    · split_ifs with hlt
      · linarith [UnitAddCircle.coord_lt_one b, UnitAddCircle.coord_nonneg a]
      · have hgt : UnitAddCircle.coord b < UnitAddCircle.coord a :=
          lt_of_le_of_ne (not_lt.mp hlt) fun heq ↦ hab (UnitAddCircle.coord_injective heq.symm)
        linarith

private lemma isOpen_cIoo_unitAddCircle (a b : UnitAddCircle) : IsOpen (Set.cIoo a b) := by
  rcases eq_or_ne a b with rfl | hab
  · rw [Order.Circular.cIoo_self]
    exact isOpen_empty
  · rw [cIoo_unitAddCircle_eq_circleIoo hab]
    exact isOpen_circleIoo _ _

private lemma convexHullBoundary_eq_empty_of_card_le_one {A : Finset UnitAddCircle}
    (hA : A.card ≤ 1) : Order.Circular.convexHullBoundary (A : Set UnitAddCircle) = ∅ := by
  ext p
  simp only [Order.Circular.mem_convexHullBoundary, Set.mem_empty_iff_false, iff_false, not_exists]
  intro G hG _
  rcases Order.Circular.isComplementaryGap_iff.mp hG with ⟨hprop, hl, hr, _⟩
  rw [A.finite_toSet.isClosed.closure_eq, Finset.mem_coe] at hl hr
  obtain ⟨x, hx⟩ :=
    Finset.card_eq_one.mp (le_antisymm hA (Finset.card_pos.mpr ⟨G.leftEndpoint, hl⟩))
  rw [hx, Finset.mem_singleton] at hl hr
  exact (Order.Circular.ClosedArc.isProper_iff G).mp hprop (hl.trans hr.symm)

/-- If `P' ⊂ U` is a principal preimage of `P`, then
`convexHullBoundary P ∪ convexHullBoundary P'` is a circle lamination. -/
theorem isCircleLamination_convexHullBoundary_union_of_isPrincipalPreimageSubset {d : ℕ}
    {P P' : Finset UnitAddCircle} {U : Set UnitAddCircle}
    (h : IsPrincipalPreimageSubset d P P' U) :
    Order.Circular.IsCircleLamination
      (Order.Circular.convexHullBoundary (P : Set UnitAddCircle) ∪
        Order.Circular.convexHullBoundary (P' : Set UnitAddCircle)) := by
  refine Order.Circular.isCircleLamination_iff.mpr
    ⟨(isCircleLamination_convexHullBoundary_finset P).1.union
      (isCircleLamination_convexHullBoundary_finset P').1, ?_⟩
  by_cases hcard : P.card ≤ 1
  · -- Step 1: Degenerate case `P.card ≤ 1`: both convex-hull boundaries are empty.
    rw [convexHullBoundary_eq_empty_of_card_le_one hcard,
      convexHullBoundary_eq_empty_of_card_le_one (h.card_eq.symm ▸ hcard), Set.union_empty]
    exact Order.Circular.isPairwiseUnlinked_iff.mpr fun _ hp ↦ (Set.notMem_empty _ hp).elim
  · -- Step 2: Realize `U = complementaryGapArc P j` as the interior of a proper closed arc `G`.
    obtain ⟨j, rfl⟩ := h.1
    let j1 : Fin P.card := ⟨(j.val + 1) % P.card, Nat.mod_lt _ (Fin.pos j)⟩
    have hj_ne : spatialPoint P j ≠ spatialPoint P j1 := fun heq ↦ by
      have hj1 := congrArg Fin.val (spatialPoint_injective P heq)
      dsimp only [j1] at hj1
      by_cases hlt : j.val + 1 < P.card
      · rw [Nat.mod_eq_of_lt hlt] at hj1
        omega
      · have hlast : j.val + 1 = P.card := by omega
        rw [hlast, Nat.mod_self] at hj1
        omega
    let G : Order.Circular.ClosedArc UnitAddCircle := ⟨spatialPoint P j, spatialPoint P j1⟩
    have hG_prop : G.IsProper := (Order.Circular.ClosedArc.isProper_iff G).mpr hj_ne
    have hG_int : G.interiorSet = complementaryGapArc P j := by
      change Set.cIoo (spatialPoint P j) (spatialPoint P j1) = _
      rw [cIoo_unitAddCircle_eq_circleIoo hj_ne, complementaryGapArc_def]
      by_cases hlt : j.val + 1 < P.card
      · have hj1_eq : j1 = ⟨j.val + 1, hlt⟩ := Fin.ext (Nat.mod_eq_of_lt hlt)
        rw [ite_eq_left ((coord_spatialPoint_lt_iff P j j1).mpr
          (by rw [hj1_eq, Fin.lt_def]; dsimp only; omega)), dite_eq_left hlt, hj1_eq]
      · have hlast : j.val + 1 = P.card := by omega
        have hj1_eq : j1 = ⟨0, Fin.pos j⟩ := Fin.ext (by simp [j1, hlast])
        rw [ite_eq_right (by
            rw [not_lt, coord_spatialPoint_le_iff, hj1_eq, Fin.le_def]
            exact Nat.zero_le j.val), dite_eq_right hlt, hj1_eq]
    -- Step 3: Cross-chords between `P'` (in `G`) and `P` (outside `G.interiorSet`) are unlinked.
    have hcross : ∀ ⦃p q : Symm2 UnitAddCircle⦄,
        p ∈ Order.Circular.convexHullBoundary (P' : Set UnitAddCircle) →
        q ∈ Order.Circular.convexHullBoundary (P : Set UnitAddCircle) →
        Order.Circular.AreUnlinked p q :=
      fun _ _ hp hq ↦ Order.Circular.areUnlinked_of_mem_convexHullBoundary_of_subset_carrier
        isOpen_cIoo_unitAddCircle hG_prop (h.2.1.trans (hG_int ▸ G.interiorSet_subset_carrier))
        (hG_int ▸ disjoint_complementaryGapArc P j) hp hq
    refine Order.Circular.isPairwiseUnlinked_iff.mpr ?_
    rintro p (hp | hp) q (hq | hq)
    exacts [Order.Circular.isPairwiseUnlinked_convexHullBoundary _ hp hq, (hcross hq hp).symm,
      hcross hp hq, Order.Circular.isPairwiseUnlinked_convexHullBoundary _ hp hq]

/-- Positive witness: `{5/26, 15/26, 19/26}` is a rotational periodic orbit for `circleMulMap 3`
with rotation number `1 / 3`. -/
theorem isRotationalOrbit_five_div_twenty_six :
    IsRotationalOrbit 3 1 3
      ({((5 / 26 : ℝ) : UnitAddCircle), ((15 / 26 : ℝ) : UnitAddCircle),
        ((19 / 26 : ℝ) : UnitAddCircle)} : Finset UnitAddCircle) := by
  let O : Finset UnitAddCircle :=
    {((5 / 26 : ℝ) : UnitAddCircle), ((15 / 26 : ℝ) : UnitAddCircle),
      ((19 / 26 : ℝ) : UnitAddCircle)}
  have hc0 : UnitAddCircle.coord ((5 / 26 : ℝ) : UnitAddCircle) = 5 / 26 :=
    UnitAddCircle.coord_coe_of_mem_Ico ⟨by norm_num, by norm_num⟩
  have hc1 : UnitAddCircle.coord ((15 / 26 : ℝ) : UnitAddCircle) = 15 / 26 :=
    UnitAddCircle.coord_coe_of_mem_Ico ⟨by norm_num, by norm_num⟩
  have hc2 : UnitAddCircle.coord ((19 / 26 : ℝ) : UnitAddCircle) = 19 / 26 :=
    UnitAddCircle.coord_coe_of_mem_Ico ⟨by norm_num, by norm_num⟩
  have h01 : ((5 / 26 : ℝ) : UnitAddCircle) ≠ ((15 / 26 : ℝ) : UnitAddCircle) := fun h ↦ by
    have := congrArg UnitAddCircle.coord h
    rw [hc0, hc1] at this
    norm_num at this
  have h02 : ((5 / 26 : ℝ) : UnitAddCircle) ≠ ((19 / 26 : ℝ) : UnitAddCircle) := fun h ↦ by
    have := congrArg UnitAddCircle.coord h
    rw [hc0, hc2] at this
    norm_num at this
  have h12 : ((15 / 26 : ℝ) : UnitAddCircle) ≠ ((19 / 26 : ℝ) : UnitAddCircle) := fun h ↦ by
    have := congrArg UnitAddCircle.coord h
    rw [hc1, hc2] at this
    norm_num at this
  have hcard : O.card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · exact Finset.notMem_singleton.mpr h12
    · simp [h01, h02]
  let g : ℕ → UnitAddCircle := fun n ↦
    if n = 0 then ((5 / 26 : ℝ) : UnitAddCircle)
    else if n = 1 then ((15 / 26 : ℝ) : UnitAddCircle)
    else ((19 / 26 : ℝ) : UnitAddCircle)
  have hg0 : g 0 = ((5 / 26 : ℝ) : UnitAddCircle) := rfl
  have hg1 : g 1 = ((15 / 26 : ℝ) : UnitAddCircle) := rfl
  have hg2 : g 2 = ((19 / 26 : ℝ) : UnitAddCircle) := rfl
  let f : Fin O.card → UnitAddCircle := fun i ↦ g i.val
  have hf_mono : StrictMono (fun i ↦ UnitAddCircle.coord (f i)) := fun a b hab ↦ by
    have ha : a.val < 3 := lt_of_lt_of_eq a.isLt hcard
    have hb : b.val < 3 := lt_of_lt_of_eq b.isLt hcard
    have hab' : a.val < b.val := hab
    dsimp only [f]
    interval_cases a.val <;> interval_cases b.val <;>
      first | omega | (rw [hg0, hg1, hc0, hc1]; norm_num) |
        (rw [hg0, hg2, hc0, hc2]; norm_num) | (rw [hg1, hg2, hc1, hc2]; norm_num)
  have hf_range : Set.range f = (O : Set UnitAddCircle) := by
    ext x
    dsimp only [O]
    simp only [Set.mem_range, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    refine ⟨fun ⟨i, hi⟩ ↦ ?_, ?_⟩
    · have hlt : i.val < 3 := lt_of_lt_of_eq i.isLt hcard
      rw [← hi]
      dsimp only [f, g]
      interval_cases i.val <;> simp
    · rintro (rfl | rfl | rfl)
      · exact ⟨⟨0, by rw [hcard]; decide⟩, rfl⟩
      · exact ⟨⟨1, by rw [hcard]; decide⟩, rfl⟩
      · exact ⟨⟨2, by rw [hcard]; decide⟩, rfl⟩
  have hf_eq := eq_spatialPoint_of_strictMono_range hf_mono hf_range
  refine isRotationalOrbit_of_shift (by omega) (by omega) (by decide) hcard fun i ↦ ?_
  rw [← hf_eq]
  change circleMulMap 3 (g i.val) = g ((i.val + 1) % O.card)
  have hi : i.val < 3 := lt_of_lt_of_eq i.isLt hcard
  have hmod : (i.val + 1) % O.card = (i.val + 1) % 3 := congrArg ((i.val + 1) % ·) hcard
  rw [hmod]
  interval_cases i.val
  · change circleMulMap 3 (g 0) = g 1
    rw [hg0, hg1, circleMulMap_coe]
    congr 1
    norm_num
  · change circleMulMap 3 (g 1) = g 2
    rw [hg1, hg2, circleMulMap_coe,
      show ((3 : ℕ) : ℝ) * (15 / 26 : ℝ) = (19 / 26 : ℝ) + (1 : ℤ) by norm_num,
      UnitAddCircle.coe_add_int]
  · change circleMulMap 3 (g 2) = g 0
    rw [hg2, hg0, circleMulMap_coe,
      show ((3 : ℕ) : ℝ) * (19 / 26 : ℝ) = (5 / 26 : ℝ) + (2 : ℤ) by norm_num,
      UnitAddCircle.coe_add_int]

/-- Negative witness: for `d = 2`, no rotational set can have `k = 2` orbits. -/
theorem not_isRotationalSet_too_many_orbits (p q : ℕ) (P : Finset UnitAddCircle) :
    ¬ IsRotationalSet 2 p q 2 P := fun h ↦ by
  have hk := h.orbits_le_pred_degree
  omega

end LaminationAndWitnesses

end Dynamics
