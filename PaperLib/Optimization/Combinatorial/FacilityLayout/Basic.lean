module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Data.Int.Cast.Field
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Order.Interval.Finset.Fin

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.LocallyFinite
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Single-Row Facility Layout Foundations

Foundational algebraic and combinatorial framework for the single-row facility layout problem
(SRFLP) over a finite set of facilities `Fin n`, working directly on canonical facility lengths
`ℓ : Fin n → R`, pairwise flow weights `w : Fin n → Fin n → R`, and layout permutations
`π : Equiv.Perm (Fin n)`.

## Main definitions

- `PaperLib.FacilityLayout.centerCoord`, `PaperLib.FacilityLayout.posDist`,
  `PaperLib.FacilityLayout.facDist`: center coordinates and slot/facility center-to-center
  distances.
- `PaperLib.FacilityLayout.posObj`, `PaperLib.FacilityLayout.facObj`: position-indexed and
  facility-indexed SRFLP objective functionals.
- `PaperLib.FacilityLayout.reverseLayout`: layout-reversal involution built from `Fin.revPerm`.
- `PaperLib.FacilityLayout.twicePosDist`, `PaperLib.FacilityLayout.twicePosObj`: division-free
  twice-scaled slot distances and objectives over commutative semirings.

## Main results

- `PaperLib.FacilityLayout.centerCoord_sub_eq_posDist`,
  `PaperLib.FacilityLayout.abs_centerCoord_sub_eq_posDist`,
  `PaperLib.FacilityLayout.abs_centerCoord_symm_sub_eq_facDist`: telescoping center-distance
  identities.
- `PaperLib.FacilityLayout.posObj_eq_half_sum_all`,
  `PaperLib.FacilityLayout.facObj_eq_half_sum_all`,
  `PaperLib.FacilityLayout.posObj_eq_facObj`: full-sum symmetrization and equality of
  position-indexed and facility-indexed objectives for symmetric weights.
- `PaperLib.FacilityLayout.posDist_reverseLayout`, `PaperLib.FacilityLayout.facDist_reverseLayout`,
  `PaperLib.FacilityLayout.posObj_reverseLayout`, `PaperLib.FacilityLayout.facObj_reverseLayout`:
  reversal invariance of distances and objectives.
- `PaperLib.FacilityLayout.exists_optimal_layout`,
  `PaperLib.FacilityLayout.exists_restricted_optimal_layout`,
  `PaperLib.FacilityLayout.exists_optimal_facObj_layout`,
  `PaperLib.FacilityLayout.exists_restricted_optimal_facObj_layout`,
  `PaperLib.FacilityLayout.restricted_optimal_lt_iff_not_optimal`: finite attainment of global and
  restricted optima.
- `PaperLib.FacilityLayout.two_mul_posDist_eq_cast_twicePosDist`,
  `PaperLib.FacilityLayout.two_mul_posObj_eq_cast_twicePosObj`,
  `PaperLib.FacilityLayout.exists_int_two_mul_posObj`: integer-cast scaling and half-integrality.

## References

- Miguel F. Anjos, Andrew Kennings, and Anthony Vannelli, *A semidefinite optimization approach for
  the single-row layout problem with unequal dimensions*, Discrete Optimization 2 (2005), 113–122,
  DOI `10.1016/j.disopt.2005.03.001`.
- Miguel F. Anjos and Anthony Vannelli, *Computing globally optimal solutions for single-row layout
  problems using semidefinite programming and cutting planes*, INFORMS Journal on Computing 20
  (2008), 611–617, DOI `10.1287/ijoc.1080.0270`.
- Bernhard Korte and Jens Vygen, *Combinatorial Optimization*, Springer (2012),
  DOI `10.1007/978-3-642-24488-9`.
* Thomas Pammer, Markus Sinnl, *A matheuristic for solving the single row facility layout
  problem*, arXiv:2506.09793 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.FacilityLayout

open Finset

/-! ### 1. Center coordinates and pairwise distances -/

section Coordinates

variable {n : ℕ} {R : Type*} [Field R]

/-- Center coordinate of the facility at slot `i : Fin n` under layout `π` and lengths `ℓ`. -/
def centerCoord (ℓ : Fin n → R) (π : Equiv.Perm (Fin n)) (i : Fin n) : R :=
  (∑ k ∈ Finset.univ.filter (· < i), ℓ (π k)) + ℓ (π i) / 2

/-- Definitional expansion of `centerCoord`. -/
theorem centerCoord_def (ℓ : Fin n → R) (π : Equiv.Perm (Fin n)) (i : Fin n) :
    centerCoord ℓ π i = (∑ k ∈ Finset.univ.filter (· < i), ℓ (π k)) + ℓ (π i) / 2 := by rfl

/-- Center coordinate of the first slot `0 : Fin (n + 1)` equals half the length of `π 0`. -/
theorem centerCoord_zero (ℓ : Fin (n + 1) → R) (π : Equiv.Perm (Fin (n + 1))) :
    centerCoord ℓ π 0 = ℓ (π 0) / 2 := by
  simp [centerCoord_def]

/-- Center-to-center distance between slots `i` and `j` along the layout `π`. -/
def posDist (ℓ : Fin n → R) (π : Equiv.Perm (Fin n)) (i j : Fin n) : R :=
  if i < j then (ℓ (π i) + ℓ (π j)) / 2 + ∑ k ∈ Finset.Ioo i j, ℓ (π k)
  else if j < i then (ℓ (π j) + ℓ (π i)) / 2 + ∑ k ∈ Finset.Ioo j i, ℓ (π k)
  else 0

/-- Definitional expansion of `posDist`. -/
theorem posDist_def (ℓ : Fin n → R) (π : Equiv.Perm (Fin n)) (i j : Fin n) :
    posDist ℓ π i j =
      if i < j then (ℓ (π i) + ℓ (π j)) / 2 + ∑ k ∈ Finset.Ioo i j, ℓ (π k)
      else if j < i then (ℓ (π j) + ℓ (π i)) / 2 + ∑ k ∈ Finset.Ioo j i, ℓ (π k)
      else 0 := by rfl

/-- Self-distance between identical slots vanishes. -/
@[simp]
theorem posDist_self (ℓ : Fin n → R) (π : Equiv.Perm (Fin n)) (i : Fin n) :
    posDist ℓ π i i = 0 := by
  simp [posDist]

/-- Formula for `posDist ℓ π i j` when `i < j`. -/
theorem posDist_of_lt (ℓ : Fin n → R) (π : Equiv.Perm (Fin n)) {i j : Fin n} (h : i < j) :
    posDist ℓ π i j = (ℓ (π i) + ℓ (π j)) / 2 + ∑ k ∈ Finset.Ioo i j, ℓ (π k) := by
  simp [posDist, h]

/-- Formula for `posDist ℓ π i j` when `j < i`. -/
theorem posDist_of_gt (ℓ : Fin n → R) (π : Equiv.Perm (Fin n)) {i j : Fin n} (h : j < i) :
    posDist ℓ π i j = (ℓ (π j) + ℓ (π i)) / 2 + ∑ k ∈ Finset.Ioo j i, ℓ (π k) := by
  simp [posDist, h, not_lt_of_gt h]

/-- Position distance is symmetric in its slot arguments. -/
theorem posDist_symm (ℓ : Fin n → R) (π : Equiv.Perm (Fin n)) (i j : Fin n) :
    posDist ℓ π i j = posDist ℓ π j i := by
  rcases lt_trichotomy i j with h | rfl | h
  · rw [posDist_of_lt _ _ h, posDist_of_gt _ _ h]
  · simp
  · rw [posDist_of_gt _ _ h, posDist_of_lt _ _ h]

private lemma filter_lt_eq_insert_Ioo {i j : Fin n} (h : i < j) :
    Finset.univ.filter (· < j) =
      insert i (Finset.univ.filter (· < i) ∪ Finset.Ioo i j) := by
  ext k
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_union, Finset.mem_Ioo]
  constructor
  · intro hk
    rcases lt_trichotomy k i with hki | rfl | hik
    · exact Or.inr (Or.inl hki)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr ⟨hik, hk⟩)
  · rintro (rfl | hki | ⟨_, hkj⟩)
    · exact h
    · exact lt_trans hki h
    · exact hkj

private lemma sum_filter_lt_of_lt (f : Fin n → R) {i j : Fin n} (h : i < j) :
    ∑ k ∈ Finset.univ.filter (· < j), f k =
      (∑ k ∈ Finset.univ.filter (· < i), f k) + f i + ∑ k ∈ Finset.Ioo i j, f k := by
  have hi_not : i ∉ Finset.univ.filter (· < i) ∪ Finset.Ioo i j := by
    simp [Finset.mem_union, Finset.mem_filter, Finset.mem_Ioo]
  have hdisj : Disjoint (Finset.univ.filter (· < i)) (Finset.Ioo i j) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk1
    simp only [Finset.mem_Ioo] at hk2
    exact lt_asymm hk1 hk2.1
  rw [filter_lt_eq_insert_Ioo h, Finset.sum_insert hi_not, Finset.sum_union hdisj]
  ring

/-- Telescoping center-coordinate difference equals `posDist` when `i < j` and `2 ≠ 0` in `R`. -/
theorem centerCoord_sub_eq_posDist [CharZero R] (ℓ : Fin n → R) (π : Equiv.Perm (Fin n))
    {i j : Fin n} (h : i < j) :
    centerCoord ℓ π j - centerCoord ℓ π i = posDist ℓ π i j := by
  rw [centerCoord_def, centerCoord_def, posDist_of_lt _ _ h,
    sum_filter_lt_of_lt (fun k ↦ ℓ (π k)) h]
  have h2 : (2 : R) ≠ 0 := by norm_num
  have hhalf : ℓ (π i) - ℓ (π i) / 2 = ℓ (π i) / 2 := by
    apply eq_div_of_mul_eq h2
    rw [sub_mul, div_mul_cancel₀ _ h2]
    ring
  calc
    (∑ k ∈ Finset.univ.filter (· < i), ℓ (π k)) + ℓ (π i) + ∑ k ∈ Finset.Ioo i j, ℓ (π k) +
        ℓ (π j) / 2 -
        ((∑ k ∈ Finset.univ.filter (· < i), ℓ (π k)) + ℓ (π i) / 2)
      = (ℓ (π i) - ℓ (π i) / 2) + ℓ (π j) / 2 + ∑ k ∈ Finset.Ioo i j, ℓ (π k) := by ring
    _ = ℓ (π i) / 2 + ℓ (π j) / 2 + ∑ k ∈ Finset.Ioo i j, ℓ (π k) := by rw [hhalf]
    _ = (ℓ (π i) + ℓ (π j)) / 2 + ∑ k ∈ Finset.Ioo i j, ℓ (π k) := by rw [add_div]

section Ordered

variable [LinearOrder R] [IsStrictOrderedRing R]

/-- Position distance is nonnegative when all facility lengths are nonnegative. -/
theorem posDist_nonneg (ℓ : Fin n → R) (hℓ : ∀ u, 0 ≤ ℓ u) (π : Equiv.Perm (Fin n))
    (i j : Fin n) : 0 ≤ posDist ℓ π i j := by
  rcases lt_trichotomy i j with h | rfl | h
  · rw [posDist_of_lt _ _ h]
    have hsum : 0 ≤ ∑ k ∈ Finset.Ioo i j, ℓ (π k) := Finset.sum_nonneg fun k _ ↦ hℓ (π k)
    have havg : 0 ≤ (ℓ (π i) + ℓ (π j)) / 2 :=
      div_nonneg (add_nonneg (hℓ _) (hℓ _)) zero_le_two
    exact add_nonneg havg hsum
  · simp
  · rw [posDist_of_gt _ _ h]
    have hsum : 0 ≤ ∑ k ∈ Finset.Ioo j i, ℓ (π k) := Finset.sum_nonneg fun k _ ↦ hℓ (π k)
    have havg : 0 ≤ (ℓ (π j) + ℓ (π i)) / 2 :=
      div_nonneg (add_nonneg (hℓ _) (hℓ _)) zero_le_two
    exact add_nonneg havg hsum

/-- Position distance between distinct slots is strictly positive for positive lengths. -/
theorem posDist_pos_of_ne (ℓ : Fin n → R) (hℓ : ∀ u, 0 < ℓ u) (π : Equiv.Perm (Fin n))
    {i j : Fin n} (hij : i ≠ j) : 0 < posDist ℓ π i j := by
  rcases lt_or_gt_of_ne hij with h | h
  · rw [posDist_of_lt _ _ h]
    have hsum : 0 ≤ ∑ k ∈ Finset.Ioo i j, ℓ (π k) :=
      Finset.sum_nonneg fun k _ ↦ (hℓ (π k)).le
    have havg : 0 < (ℓ (π i) + ℓ (π j)) / 2 :=
      div_pos (add_pos (hℓ _) (hℓ _)) zero_lt_two
    exact add_pos_of_pos_of_nonneg havg hsum
  · rw [posDist_of_gt _ _ h]
    have hsum : 0 ≤ ∑ k ∈ Finset.Ioo j i, ℓ (π k) :=
      Finset.sum_nonneg fun k _ ↦ (hℓ (π k)).le
    have havg : 0 < (ℓ (π j) + ℓ (π i)) / 2 :=
      div_pos (add_pos (hℓ _) (hℓ _)) zero_lt_two
    exact add_pos_of_pos_of_nonneg havg hsum

/-- Center coordinates are monotone along slots when facility lengths are nonnegative. -/
theorem centerCoord_le_of_le (ℓ : Fin n → R) (hℓ : ∀ u, 0 ≤ ℓ u) (π : Equiv.Perm (Fin n))
    {i j : Fin n} (h : i ≤ j) : centerCoord ℓ π i ≤ centerCoord ℓ π j := by
  rcases eq_or_lt_of_le h with rfl | hlt
  · exact le_rfl
  · rw [← sub_nonneg, centerCoord_sub_eq_posDist ℓ π hlt]
    exact posDist_nonneg ℓ hℓ π i j

/-- Center coordinates are strictly increasing along slots when facility lengths are positive. -/
theorem centerCoord_lt_of_lt (ℓ : Fin n → R) (hℓ : ∀ u, 0 < ℓ u) (π : Equiv.Perm (Fin n))
    {i j : Fin n} (h : i < j) : centerCoord ℓ π i < centerCoord ℓ π j := by
  rw [← sub_pos, centerCoord_sub_eq_posDist ℓ π h]
  exact posDist_pos_of_ne ℓ hℓ π (ne_of_lt h)

/-- Absolute difference of center coordinates equals `posDist` for nonnegative lengths. -/
theorem abs_centerCoord_sub_eq_posDist (ℓ : Fin n → R) (hℓ : ∀ u, 0 ≤ ℓ u)
    (π : Equiv.Perm (Fin n)) (i j : Fin n) :
    |centerCoord ℓ π j - centerCoord ℓ π i| = posDist ℓ π i j := by
  rcases lt_trichotomy i j with h | rfl | h
  · rw [abs_of_nonneg (sub_nonneg.mpr (centerCoord_le_of_le ℓ hℓ π h.le)),
      centerCoord_sub_eq_posDist ℓ π h]
  · simp
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (centerCoord_le_of_le ℓ hℓ π h.le)),
      centerCoord_sub_eq_posDist ℓ π h, posDist_symm]

end Ordered

/-- Center-to-center distance between facilities `u` and `v` under layout `π`. -/
def facDist (ℓ : Fin n → R) (π : Equiv.Perm (Fin n)) (u v : Fin n) : R :=
  posDist ℓ π (π.symm u) (π.symm v)

/-- Definitional expansion of `facDist`. -/
theorem facDist_def (ℓ : Fin n → R) (π : Equiv.Perm (Fin n)) (u v : Fin n) :
    facDist ℓ π u v = posDist ℓ π (π.symm u) (π.symm v) := by rfl

/-- Self-distance between identical facilities vanishes. -/
@[simp]
theorem facDist_self (ℓ : Fin n → R) (π : Equiv.Perm (Fin n)) (u : Fin n) :
    facDist ℓ π u u = 0 :=
  posDist_self ℓ π (π.symm u)

/-- Facility distance is symmetric in its facility arguments. -/
theorem facDist_symm (ℓ : Fin n → R) (π : Equiv.Perm (Fin n)) (u v : Fin n) :
    facDist ℓ π u v = facDist ℓ π v u :=
  posDist_symm ℓ π (π.symm u) (π.symm v)

/-- Facility distance evaluated at permuted slots `π i` and `π j` reduces to `posDist`. -/
@[simp]
theorem facDist_perm_apply (ℓ : Fin n → R) (π : Equiv.Perm (Fin n)) (i j : Fin n) :
    facDist ℓ π (π i) (π j) = posDist ℓ π i j := by
  simp [facDist]

section FacOrdered

variable [LinearOrder R] [IsStrictOrderedRing R]

/-- Facility distance is nonnegative when all facility lengths are nonnegative. -/
theorem facDist_nonneg (ℓ : Fin n → R) (hℓ : ∀ u, 0 ≤ ℓ u) (π : Equiv.Perm (Fin n))
    (u v : Fin n) : 0 ≤ facDist ℓ π u v :=
  posDist_nonneg ℓ hℓ π (π.symm u) (π.symm v)

/-- Facility distance between distinct facilities is strictly positive for positive lengths. -/
theorem facDist_pos_of_ne (ℓ : Fin n → R) (hℓ : ∀ u, 0 < ℓ u) (π : Equiv.Perm (Fin n))
    {u v : Fin n} (huv : u ≠ v) : 0 < facDist ℓ π u v :=
  posDist_pos_of_ne ℓ hℓ π (π.symm.injective.ne huv)

/-- Absolute difference of facility center coordinates equals `facDist` for nonnegative lengths. -/
theorem abs_centerCoord_symm_sub_eq_facDist (ℓ : Fin n → R) (hℓ : ∀ u, 0 ≤ ℓ u)
    (π : Equiv.Perm (Fin n)) (u v : Fin n) :
    |centerCoord ℓ π (π.symm v) - centerCoord ℓ π (π.symm u)| = facDist ℓ π u v :=
  abs_centerCoord_sub_eq_posDist ℓ hℓ π (π.symm u) (π.symm v)

end FacOrdered

end Coordinates

/-! ### 2. Position-indexed and facility-indexed objectives -/

section Objectives

variable {n : ℕ} {R : Type*} [Field R]

/-- Position-indexed SRFLP objective: sum over ordered slot pairs `i < j`. -/
def posObj (ℓ : Fin n → R) (w : Fin n → Fin n → R) (π : Equiv.Perm (Fin n)) : R :=
  ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·), w (π i) (π j) * posDist ℓ π i j

/-- Definitional expansion of `posObj`. -/
theorem posObj_def (ℓ : Fin n → R) (w : Fin n → Fin n → R) (π : Equiv.Perm (Fin n)) :
    posObj ℓ w π =
      ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·), w (π i) (π j) * posDist ℓ π i j := by rfl

/-- Facility-indexed SRFLP objective: sum over ordered facility pairs `u < v`. -/
def facObj (ℓ : Fin n → R) (w : Fin n → Fin n → R) (π : Equiv.Perm (Fin n)) : R :=
  ∑ u : Fin n, ∑ v ∈ Finset.univ.filter (u < ·), w u v * facDist ℓ π u v

/-- Definitional expansion of `facObj`. -/
theorem facObj_def (ℓ : Fin n → R) (w : Fin n → Fin n → R) (π : Equiv.Perm (Fin n)) :
    facObj ℓ w π =
      ∑ u : Fin n, ∑ v ∈ Finset.univ.filter (u < ·), w u v * facDist ℓ π u v := by rfl

private lemma sum_upper_eq_half_sum_all [CharZero R] (f : Fin n → Fin n → R)
    (hf_symm : ∀ a b, f a b = f b a) (hf_diag : ∀ a, f a a = 0) :
    (∑ a : Fin n, ∑ b ∈ Finset.univ.filter (a < ·), f a b) =
      (∑ a : Fin n, ∑ b : Fin n, f a b) / 2 := by
  have hlt : ∀ a : Fin n, Finset.univ.filter (a < ·) = Finset.Ioi a := fun a ↦ by
    ext b; simp
  have h1 : (∑ a : Fin n, ∑ b ∈ Finset.univ.filter (a < ·), f a b) =
      ∑ a : Fin n, ∑ b ∈ Finset.Ioi a, f a b := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [hlt]
  have hswap : (∑ a : Fin n, ∑ b ∈ Finset.Ioi a, f a b) =
      ∑ b : Fin n, ∑ a ∈ Finset.Iio b, f b a := by
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_nbij' (fun p ↦ ⟨p.2, p.1⟩) (fun p ↦ ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Ioi, true_and] at hp
      simp [Finset.mem_Iio, hp]
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Iio, true_and] at hp
      simp [Finset.mem_Ioi, hp]
    · intro p _; rfl
    · intro p _; rfl
    · intro p _; exact hf_symm p.1 p.2
  have hboth : 2 * (∑ a : Fin n, ∑ b ∈ Finset.univ.filter (a < ·), f a b) =
      ∑ a : Fin n, ∑ b : Fin n, f a b := by
    calc
      2 * (∑ a : Fin n, ∑ b ∈ Finset.univ.filter (a < ·), f a b)
        = (∑ a : Fin n, ∑ b ∈ Finset.Ioi a, f a b) +
            ∑ b : Fin n, ∑ a ∈ Finset.Iio b, f b a := by
          rw [h1, hswap, two_mul]
      _ = ∑ a : Fin n, ((∑ b ∈ Finset.Ioi a, f a b) + ∑ b ∈ Finset.Iio a, f a b) := by
          rw [Finset.sum_add_distrib]
      _ = ∑ a : Fin n, ∑ b ∈ ({a}ᶜ : Finset (Fin n)), f a b := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [← Finset.Ioi_disjUnion_Iio, Finset.sum_disjUnion]
      _ = ∑ a : Fin n, ∑ b : Fin n, f a b := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [← Finset.add_sum_erase (Finset.univ : Finset (Fin n)) (f a) (Finset.mem_univ a),
            hf_diag a, zero_add, ← Finset.compl_singleton]
  have h2 : (2 : R) ≠ 0 := by norm_num
  exact eq_div_of_mul_eq h2 (by rw [mul_comm]; exact hboth)

/-- Position-indexed objective equals half the full matrix sum for symmetric weights. -/
theorem posObj_eq_half_sum_all [CharZero R] (ℓ : Fin n → R) (w : Fin n → Fin n → R)
    (hw : ∀ u v, w u v = w v u) (π : Equiv.Perm (Fin n)) :
    posObj ℓ w π = (∑ i : Fin n, ∑ j : Fin n, w (π i) (π j) * posDist ℓ π i j) / 2 := by
  refine sum_upper_eq_half_sum_all (fun i j ↦ w (π i) (π j) * posDist ℓ π i j) ?_ ?_
  · intro i j; rw [hw (π i) (π j), posDist_symm]
  · intro i; simp

/-- Facility-indexed objective equals half the full matrix sum for symmetric weights. -/
theorem facObj_eq_half_sum_all [CharZero R] (ℓ : Fin n → R) (w : Fin n → Fin n → R)
    (hw : ∀ u v, w u v = w v u) (π : Equiv.Perm (Fin n)) :
    facObj ℓ w π = (∑ u : Fin n, ∑ v : Fin n, w u v * facDist ℓ π u v) / 2 := by
  refine sum_upper_eq_half_sum_all (fun u v ↦ w u v * facDist ℓ π u v) ?_ ?_
  · intro u v; rw [hw u v, facDist_symm]
  · intro u; simp

/-- Position-indexed and facility-indexed SRFLP objectives coincide for symmetric weights. -/
theorem posObj_eq_facObj [CharZero R] (ℓ : Fin n → R) (w : Fin n → Fin n → R)
    (hw : ∀ u v, w u v = w v u) (π : Equiv.Perm (Fin n)) :
    posObj ℓ w π = facObj ℓ w π := by
  rw [posObj_eq_half_sum_all ℓ w hw π, facObj_eq_half_sum_all ℓ w hw π]
  congr 1
  rw [← Equiv.sum_comp π (fun u ↦ ∑ v : Fin n, w u v * facDist ℓ π u v)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Equiv.sum_comp π (fun v ↦ w (π i) v * facDist ℓ π (π i) v)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [facDist_perm_apply]

/-- `posObj` depends only on off-diagonal entries of `w`. -/
theorem posObj_congr_offDiag (ℓ : Fin n → R) {w₁ w₂ : Fin n → Fin n → R}
    (hw : ∀ u v, u ≠ v → w₁ u v = w₂ u v) (π : Equiv.Perm (Fin n)) :
    posObj ℓ w₁ π = posObj ℓ w₂ π := by
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j hj ↦ ?_
  have hij : i < j := by simpa using hj
  rw [hw (π i) (π j) (π.injective.ne (ne_of_lt hij))]

/-- `facObj` depends only on off-diagonal entries of `w`. -/
theorem facObj_congr_offDiag (ℓ : Fin n → R) {w₁ w₂ : Fin n → Fin n → R}
    (hw : ∀ u v, u ≠ v → w₁ u v = w₂ u v) (π : Equiv.Perm (Fin n)) :
    facObj ℓ w₁ π = facObj ℓ w₂ π := by
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v hv ↦ ?_
  have huv : u < v := by simpa using hv
  rw [hw u v (ne_of_lt huv)]

section ObjOrdered

variable [LinearOrder R] [IsStrictOrderedRing R]

/-- `posObj` is nonnegative when facility lengths and off-diagonal weights are nonnegative. -/
theorem posObj_nonneg (ℓ : Fin n → R) (hℓ : ∀ u, 0 ≤ ℓ u) (w : Fin n → Fin n → R)
    (hw : ∀ u v, u ≠ v → 0 ≤ w u v) (π : Equiv.Perm (Fin n)) :
    0 ≤ posObj ℓ w π := by
  refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j hj ↦ ?_
  have hij : i < j := by simpa using hj
  exact mul_nonneg (hw (π i) (π j) (π.injective.ne (ne_of_lt hij)))
    (posDist_nonneg ℓ hℓ π i j)

/-- `facObj` is nonnegative when facility lengths and off-diagonal weights are nonnegative. -/
theorem facObj_nonneg (ℓ : Fin n → R) (hℓ : ∀ u, 0 ≤ ℓ u) (w : Fin n → Fin n → R)
    (hw : ∀ u v, u ≠ v → 0 ≤ w u v) (π : Equiv.Perm (Fin n)) :
    0 ≤ facObj ℓ w π := by
  refine Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v hv ↦ ?_
  have huv : u < v := by simpa using hv
  exact mul_nonneg (hw u v (ne_of_lt huv)) (facDist_nonneg ℓ hℓ π u v)

end ObjOrdered

end Objectives

/-! ### 3. Reversal symmetry -/

section Reversal

variable {n : ℕ}

/-- Spatial reversal of a layout permutation `π`, reading slots from right to left
via `Fin.revPerm`. -/
def reverseLayout (π : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) :=
  Fin.revPerm.trans π

/-- Definitional expansion of `reverseLayout`. -/
theorem reverseLayout_def (π : Equiv.Perm (Fin n)) :
    reverseLayout π = Fin.revPerm.trans π := by rfl

/-- Applying `reverseLayout π` to slot `i` evaluates `π` at `Fin.rev i`. -/
@[simp]
theorem reverseLayout_apply (π : Equiv.Perm (Fin n)) (i : Fin n) :
    reverseLayout π i = π (Fin.rev i) := by rfl

/-- Applying `(reverseLayout π).symm` to facility `u` evaluates `Fin.rev (π.symm u)`. -/
@[simp]
theorem reverseLayout_symm_apply (π : Equiv.Perm (Fin n)) (u : Fin n) :
    (reverseLayout π).symm u = Fin.rev (π.symm u) := by rfl

/-- Reversing a layout twice recovers the original layout. -/
@[simp]
theorem reverseLayout_reverseLayout (π : Equiv.Perm (Fin n)) :
    reverseLayout (reverseLayout π) = π := by
  ext i
  simp

/-- Layout reversal is an involution on `Equiv.Perm (Fin n)`. -/
theorem reverseLayout_involutive : Function.Involutive (@reverseLayout n) :=
  reverseLayout_reverseLayout

/-- For `2 ≤ n`, reversing a layout always produces a distinct permutation. -/
theorem reverseLayout_ne_self (hn : 2 ≤ n) (π : Equiv.Perm (Fin n)) :
    reverseLayout π ≠ π := by
  intro h
  have h0 : reverseLayout π ⟨0, by omega⟩ = π ⟨0, by omega⟩ :=
    DFunLike.congr_fun h ⟨0, by omega⟩
  rw [reverseLayout_apply] at h0
  have heq : Fin.rev (⟨0, by omega⟩ : Fin n) = ⟨0, by omega⟩ := π.injective h0
  have hval := congrArg Fin.val heq
  simp only [Fin.val_rev] at hval
  omega

section ReversalDist

variable {R : Type*} [Field R]

/-- Reversing a layout reverses slot indices inside `posDist`. -/
theorem posDist_reverseLayout (ℓ : Fin n → R) (π : Equiv.Perm (Fin n)) (i j : Fin n) :
    posDist ℓ (reverseLayout π) i j = posDist ℓ π (Fin.rev i) (Fin.rev j) := by
  rcases lt_trichotomy i j with h | rfl | h
  · have hrev : Fin.rev j < Fin.rev i := Fin.rev_lt_rev.mpr h
    rw [posDist_of_lt _ _ h, posDist_of_gt _ _ hrev]
    simp only [reverseLayout_apply]
    have hsum : (∑ k ∈ Finset.Ioo i j, ℓ (π (Fin.rev k))) =
        ∑ k ∈ Finset.Ioo (Fin.rev j) (Fin.rev i), ℓ (π k) := by
      rw [← Fin.map_revPerm_Ioo i j, Finset.sum_map]
      simp
    rw [hsum, add_comm (ℓ (π (Fin.rev i))) (ℓ (π (Fin.rev j)))]
  · simp
  · have hrev : Fin.rev i < Fin.rev j := Fin.rev_lt_rev.mpr h
    rw [posDist_of_gt _ _ h, posDist_of_lt _ _ hrev]
    simp only [reverseLayout_apply]
    have hsum : (∑ k ∈ Finset.Ioo j i, ℓ (π (Fin.rev k))) =
        ∑ k ∈ Finset.Ioo (Fin.rev i) (Fin.rev j), ℓ (π k) := by
      rw [← Fin.map_revPerm_Ioo j i, Finset.sum_map]
      simp
    rw [hsum, add_comm (ℓ (π (Fin.rev j))) (ℓ (π (Fin.rev i)))]

/-- Reversing a layout preserves facility-to-facility distance `facDist`. -/
theorem facDist_reverseLayout (ℓ : Fin n → R) (π : Equiv.Perm (Fin n)) (u v : Fin n) :
    facDist ℓ (reverseLayout π) u v = facDist ℓ π u v := by
  rw [facDist, reverseLayout_symm_apply, reverseLayout_symm_apply, posDist_reverseLayout,
    Fin.rev_rev, Fin.rev_rev]
  rfl

/-- Reversing a layout preserves `facObj` for arbitrary weights `w`. -/
theorem facObj_reverseLayout (ℓ : Fin n → R) (w : Fin n → Fin n → R)
    (π : Equiv.Perm (Fin n)) :
    facObj ℓ w (reverseLayout π) = facObj ℓ w π := by
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
  rw [facDist_reverseLayout]

/-- Reversing a layout preserves `posObj` when weights are symmetric and `CharZero R`. -/
theorem posObj_reverseLayout [CharZero R] (ℓ : Fin n → R) (w : Fin n → Fin n → R)
    (hw : ∀ u v, w u v = w v u) (π : Equiv.Perm (Fin n)) :
    posObj ℓ w (reverseLayout π) = posObj ℓ w π := by
  rw [posObj_eq_facObj ℓ w hw (reverseLayout π), posObj_eq_facObj ℓ w hw π,
    facObj_reverseLayout]

end ReversalDist

end Reversal

/-! ### 4. Finite attainment of global and restricted optima -/

section Optimality

variable {n : ℕ} {R : Type*} [Field R] [LinearOrder R]

/-- Every SRFLP instance on `Fin n` attains its global minimum over all layouts. -/
theorem exists_optimal_layout (ℓ : Fin n → R) (w : Fin n → Fin n → R) :
    ∃ π₀ : Equiv.Perm (Fin n), ∀ π : Equiv.Perm (Fin n),
      posObj ℓ w π₀ ≤ posObj ℓ w π := by
  classical
  have hne : (Finset.univ : Finset (Equiv.Perm (Fin n))).Nonempty :=
    ⟨Equiv.refl _, Finset.mem_univ _⟩
  obtain ⟨π₀, _, hmin⟩ :=
    Finset.exists_min_image (Finset.univ : Finset (Equiv.Perm (Fin n))) (posObj ℓ w) hne
  exact ⟨π₀, fun π ↦ hmin π (Finset.mem_univ π)⟩

/-- Any nonempty subset `S` of layouts attains its minimum SRFLP objective on `S`. -/
theorem exists_restricted_optimal_layout (ℓ : Fin n → R) (w : Fin n → Fin n → R)
    (S : Set (Equiv.Perm (Fin n))) (hS : S.Nonempty) :
    ∃ π₀ ∈ S, ∀ π ∈ S, posObj ℓ w π₀ ≤ posObj ℓ w π := by
  classical
  let s : Finset (Equiv.Perm (Fin n)) := Finset.univ.filter (· ∈ S)
  obtain ⟨π₁, hπ₁⟩ := hS
  have hs : s.Nonempty := ⟨π₁, Finset.mem_filter.mpr ⟨Finset.mem_univ π₁, hπ₁⟩⟩
  obtain ⟨π₀, hπ₀, hmin⟩ := Finset.exists_min_image s (posObj ℓ w) hs
  have hπ₀S : π₀ ∈ S := (Finset.mem_filter.mp hπ₀).2
  refine ⟨π₀, hπ₀S, fun π hπ ↦ hmin π (Finset.mem_filter.mpr ⟨Finset.mem_univ π, hπ⟩)⟩

/-- Every SRFLP instance on `Fin n` attains its global minimum for `facObj` over all layouts. -/
theorem exists_optimal_facObj_layout (ℓ : Fin n → R) (w : Fin n → Fin n → R) :
    ∃ π₀ : Equiv.Perm (Fin n), ∀ π : Equiv.Perm (Fin n),
      facObj ℓ w π₀ ≤ facObj ℓ w π := by
  classical
  have hne : (Finset.univ : Finset (Equiv.Perm (Fin n))).Nonempty :=
    ⟨Equiv.refl _, Finset.mem_univ _⟩
  obtain ⟨π₀, _, hmin⟩ :=
    Finset.exists_min_image (Finset.univ : Finset (Equiv.Perm (Fin n))) (facObj ℓ w) hne
  exact ⟨π₀, fun π ↦ hmin π (Finset.mem_univ π)⟩

/-- Any nonempty subset `S` of layouts attains its minimum facility-indexed objective on `S`. -/
theorem exists_restricted_optimal_facObj_layout (ℓ : Fin n → R) (w : Fin n → Fin n → R)
    (S : Set (Equiv.Perm (Fin n))) (hS : S.Nonempty) :
    ∃ π₀ ∈ S, ∀ π ∈ S, facObj ℓ w π₀ ≤ facObj ℓ w π := by
  classical
  let s : Finset (Equiv.Perm (Fin n)) := Finset.univ.filter (· ∈ S)
  obtain ⟨π₁, hπ₁⟩ := hS
  have hs : s.Nonempty := ⟨π₁, Finset.mem_filter.mpr ⟨Finset.mem_univ π₁, hπ₁⟩⟩
  obtain ⟨π₀, hπ₀, hmin⟩ := Finset.exists_min_image s (facObj ℓ w) hs
  have hπ₀S : π₀ ∈ S := (Finset.mem_filter.mp hπ₀).2
  refine ⟨π₀, hπ₀S, fun π hπ ↦ hmin π (Finset.mem_filter.mpr ⟨Finset.mem_univ π, hπ⟩)⟩

/-- A restricted optimum `π₀ ∈ S` fails to be globally optimal iff some layout outside `S` is
strictly better. -/
theorem restricted_optimal_lt_iff_not_optimal (ℓ : Fin n → R) (w : Fin n → Fin n → R)
    (S : Set (Equiv.Perm (Fin n))) {π₀ : Equiv.Perm (Fin n)}
    (hopt : ∀ π ∈ S, posObj ℓ w π₀ ≤ posObj ℓ w π) :
    (∃ π, posObj ℓ w π < posObj ℓ w π₀) ↔
      ∃ π ∉ S, posObj ℓ w π < posObj ℓ w π₀ := by
  constructor
  · rintro ⟨π, hlt⟩
    by_cases hπ : π ∈ S
    · exact False.elim ((not_lt_of_ge (hopt π hπ)) hlt)
    · exact ⟨π, hπ, hlt⟩
  · rintro ⟨π, _, hlt⟩
    exact ⟨π, hlt⟩

end Optimality

/-! ### 5. Twice-scaled arithmetic and half-integrality -/

section HalfIntegrality

variable {n : ℕ}

/-- Twice the position distance, defined without division over any `AddCommMonoid`. -/
def twicePosDist {R : Type*} [AddCommMonoid R] (ℓ : Fin n → R) (π : Equiv.Perm (Fin n))
    (i j : Fin n) : R :=
  if i < j then ℓ (π i) + ℓ (π j) + 2 • ∑ k ∈ Finset.Ioo i j, ℓ (π k)
  else if j < i then ℓ (π j) + ℓ (π i) + 2 • ∑ k ∈ Finset.Ioo j i, ℓ (π k)
  else 0

/-- Definitional expansion of `twicePosDist`. -/
theorem twicePosDist_def {R : Type*} [AddCommMonoid R] (ℓ : Fin n → R) (π : Equiv.Perm (Fin n))
    (i j : Fin n) :
    twicePosDist ℓ π i j =
      if i < j then ℓ (π i) + ℓ (π j) + 2 • ∑ k ∈ Finset.Ioo i j, ℓ (π k)
      else if j < i then ℓ (π j) + ℓ (π i) + 2 • ∑ k ∈ Finset.Ioo j i, ℓ (π k)
      else 0 := by rfl

/-- Twice the position-indexed objective, defined without division over any `CommSemiring`. -/
def twicePosObj {R : Type*} [CommSemiring R] (ℓ : Fin n → R) (w : Fin n → Fin n → R)
    (π : Equiv.Perm (Fin n)) : R :=
  ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·), w (π i) (π j) * twicePosDist ℓ π i j

/-- Definitional expansion of `twicePosObj`. -/
theorem twicePosObj_def {R : Type*} [CommSemiring R] (ℓ : Fin n → R) (w : Fin n → Fin n → R)
    (π : Equiv.Perm (Fin n)) :
    twicePosObj ℓ w π =
      ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·), w (π i) (π j) * twicePosDist ℓ π i j := by rfl

/-- Twice-scaled self-distance between identical slots vanishes. -/
@[simp]
theorem twicePosDist_self {R : Type*} [AddCommMonoid R] (ℓ : Fin n → R)
    (π : Equiv.Perm (Fin n)) (i : Fin n) :
    twicePosDist ℓ π i i = 0 := by
  simp [twicePosDist]

/-- Twice-scaled position distance is symmetric in its slot arguments. -/
theorem twicePosDist_symm {R : Type*} [AddCommMonoid R] (ℓ : Fin n → R)
    (π : Equiv.Perm (Fin n)) (i j : Fin n) :
    twicePosDist ℓ π i j = twicePosDist ℓ π j i := by
  rcases lt_trichotomy i j with h | rfl | h
  · simp [twicePosDist, h, not_lt_of_gt h]
  · simp
  · simp [twicePosDist, h, not_lt_of_gt h]

/-- Formula for `twicePosDist ℓ π i j` when `i < j`. -/
theorem twicePosDist_of_lt {R : Type*} [AddCommMonoid R] (ℓ : Fin n → R)
    (π : Equiv.Perm (Fin n)) {i j : Fin n} (h : i < j) :
    twicePosDist ℓ π i j = ℓ (π i) + ℓ (π j) + 2 • ∑ k ∈ Finset.Ioo i j, ℓ (π k) := by
  simp [twicePosDist, h]

/-- Formula for `twicePosDist ℓ π i j` when `j < i`. -/
theorem twicePosDist_of_gt {R : Type*} [AddCommMonoid R] (ℓ : Fin n → R)
    (π : Equiv.Perm (Fin n)) {i j : Fin n} (h : j < i) :
    twicePosDist ℓ π i j = ℓ (π j) + ℓ (π i) + 2 • ∑ k ∈ Finset.Ioo j i, ℓ (π k) := by
  simp [twicePosDist, h, not_lt_of_gt h]

/-- Twice the field-valued `posDist` of integer lengths equals the cast of `twicePosDist`. -/
theorem two_mul_posDist_eq_cast_twicePosDist {R : Type*} [Field R] [CharZero R]
    (ℓ : Fin n → ℤ) (π : Equiv.Perm (Fin n)) (i j : Fin n) :
    2 * posDist (fun u ↦ (ℓ u : R)) π i j = ((twicePosDist ℓ π i j : ℤ) : R) := by
  have h2 : (2 : R) ≠ 0 := by norm_num
  rcases lt_trichotomy i j with h | rfl | h
  · rw [posDist_of_lt _ _ h, twicePosDist_of_lt _ _ h]
    rw [mul_add, mul_div_cancel₀ _ h2]
    push_cast
    rw [nsmul_eq_mul]
    norm_cast
  · simp
  · rw [posDist_of_gt _ _ h, twicePosDist_of_gt _ _ h]
    rw [mul_add, mul_div_cancel₀ _ h2]
    push_cast
    rw [nsmul_eq_mul]
    norm_cast

/-- Twice the field-valued `posObj` of integer lengths and weights equals the cast of
`twicePosObj`. -/
theorem two_mul_posObj_eq_cast_twicePosObj {R : Type*} [Field R] [CharZero R]
    (ℓ : Fin n → ℤ) (w : Fin n → Fin n → ℤ) (π : Equiv.Perm (Fin n)) :
    2 * posObj (fun u ↦ (ℓ u : R)) (fun u v ↦ (w u v : R)) π =
      ((twicePosObj ℓ w π : ℤ) : R) := by
  simp only [posObj, twicePosObj, Finset.mul_sum, Int.cast_sum, Int.cast_mul]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← two_mul_posDist_eq_cast_twicePosDist (R := R) ℓ π i j]
  ring

/-- Half-integrality of the SRFLP objective: for integer facility lengths and integer weights,
`2 * posObj` is the cast of an integer. -/
theorem exists_int_two_mul_posObj {R : Type*} [Field R] [CharZero R]
    (ℓ : Fin n → ℤ) (w : Fin n → Fin n → ℤ) (π : Equiv.Perm (Fin n)) :
    ∃ z : ℤ, 2 * posObj (fun u ↦ (ℓ u : R)) (fun u v ↦ (w u v : R)) π = (z : R) :=
  ⟨twicePosObj ℓ w π, two_mul_posObj_eq_cast_twicePosObj ℓ w π⟩

end HalfIntegrality

/-! ### 6. Concrete Fin 3 witness -/

section Witness

private lemma sum_Ioo_fin3_zero_one (f : Fin 3 → ℚ) :
    ∑ k ∈ Finset.Ioo (0 : Fin 3) 1, f k = 0 := by
  have h : Finset.Ioo (0 : Fin 3) 1 = ∅ := by
    ext k
    simp only [Finset.mem_Ioo, Finset.notMem_empty, iff_false, not_and]
    intro h0 h1
    omega
  rw [h, Finset.sum_empty]

private lemma sum_Ioo_fin3_one_two (f : Fin 3 → ℚ) :
    ∑ k ∈ Finset.Ioo (1 : Fin 3) 2, f k = 0 := by
  have h : Finset.Ioo (1 : Fin 3) 2 = ∅ := by
    ext k
    simp only [Finset.mem_Ioo, Finset.notMem_empty, iff_false, not_and]
    intro h0 h1
    omega
  rw [h, Finset.sum_empty]

private lemma sum_Ioo_fin3_zero_two (f : Fin 3 → ℚ) :
    ∑ k ∈ Finset.Ioo (0 : Fin 3) 2, f k = f 1 := by
  have h : Finset.Ioo (0 : Fin 3) 2 = {1} := by
    ext k
    simp only [Finset.mem_Ioo, Finset.mem_singleton]
    omega
  rw [h, Finset.sum_singleton]

/-- Non-degenerate `Fin 3` witness showing `posObj` is strictly positive and distinguishes two
distinct layouts (`1` vs `Equiv.swap 1 2`). -/
private theorem posObj_fin3_witness :
    let ℓ : Fin 3 → ℚ := ![1, 2, 3]
    let w : Fin 3 → Fin 3 → ℚ := ![
      ![0, 4, 1],
      ![4, 0, 2],
      ![1, 2, 0]
    ]
    let π₁ : Equiv.Perm (Fin 3) := 1
    let π₂ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
    0 < posObj ℓ w π₁ ∧ 0 < posObj ℓ w π₂ ∧ posObj ℓ w π₁ < posObj ℓ w π₂ := by
  intro ℓ w π₁ π₂
  have h1 : posObj ℓ w π₁ = 15 := by
    simp only [posObj, posDist, Fin.sum_univ_three, Finset.sum_filter,
      Fin.isValue, π₁]
    simp only [show ¬ ((0 : Fin 3) < 0) by decide, show (0 : Fin 3) < 1 by decide,
      show (0 : Fin 3) < 2 by decide, show ¬ ((1 : Fin 3) < 0) by decide,
      show ¬ ((1 : Fin 3) < 1) by decide, show (1 : Fin 3) < 2 by decide,
      show ¬ ((2 : Fin 3) < 0) by decide, show ¬ ((2 : Fin 3) < 1) by decide,
      show ¬ ((2 : Fin 3) < 2) by decide, ↓reduceIte, zero_add, add_zero,
      Equiv.Perm.one_apply, sum_Ioo_fin3_zero_one, sum_Ioo_fin3_one_two,
      sum_Ioo_fin3_zero_two]
    norm_num [ℓ, w]
  have h2 : posObj ℓ w π₂ = 25 := by
    have hs0 : π₂ 0 = 0 := by decide
    have hs1 : π₂ 1 = 2 := by decide
    have hs2 : π₂ 2 = 1 := by decide
    simp only [posObj, posDist, Fin.sum_univ_three, Finset.sum_filter, Fin.isValue,
      hs0, hs1, hs2, sum_Ioo_fin3_zero_one, sum_Ioo_fin3_one_two, sum_Ioo_fin3_zero_two]
    norm_num [ℓ, w]
  rw [h1, h2]
  norm_num

end Witness

end PaperLib.FacilityLayout
