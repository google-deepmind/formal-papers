/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Geometry.Convex.Zonotope
public import PaperLib.Geometry.Euclidean.TwoDistance.Basic
public import PaperLib.LinearAlgebra.AffineSpace.SimplexFace
public import PaperLib.Probability.StochasticGeometry.EuclideanTour.Basic

import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Convex.Measure

/-!
# Kuhn Triangulation of the Euclidean Unit Cube

This module develops the classical Kuhn (1960) triangulation of the `n`-dimensional unit cube
`[0, 1]^n` inside `EuclideanSpace ℝ (Fin n)` and its affine/linear pushforwards to arbitrary
real normed spaces:

- **Fundamental Kuhn simplex (`EuclideanSpace.kuhnVertex`, `EuclideanSpace.kuhnSimplex`,
  `EuclideanSpace.kuhnAffineSimplex`)**: the `n`-simplex spanned by the cumulative unit-vector
  sums `u_j = ∑_{i < j} e_i` (`0 ≤ j ≤ n`), characterized by decreasing coordinate chains
  `1 ≥ x₀ ≥ x₁ ≥ ⋯ ≥ x_{n-1} ≥ 0`.
- **Simplicial decomposition (`EuclideanSpace.unitCube_eq_iUnion_kuhnSimplex`,
  `EuclideanSpace.disjoint_interior_kuhnSimplex_perm`, `EuclideanSpace.aeDisjoint_kuhnSimplex_perm`,
  `EuclideanSpace.injective_perm_image_kuhnSimplex`,
  `EuclideanSpace.iInter_kuhnSimplex_perm_eq_segment`)**: the `n!` images of `kuhnSimplex n`
  under coordinate permutations `LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ π` are distinct, cover
  `EuclideanSpace.unitCube n`, have pairwise disjoint interiors (and are almost-everywhere
  disjoint for Lebesgue volume), are mutually congruent, and intersect globally along the main
  diagonal segment from `0` to `1`.
- **Measure and linear pushforwards (`EuclideanSpace.volume_kuhnSimplex`,
  `EuclideanSpace.image_linearEquiv_unitCube_eq_iUnion_kuhnSimplex`,
  `EuclideanSpace.kuhnSimplex_comm_perm_of_comm`)**: each Kuhn simplex has volume `1 / n !`, and
  every linear equivalence `T : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] E` into a real normed space `E`
  pushes the Kuhn triangulation forward onto the parallelepiped `T '' unitCube n`.

## Main declarations

- `EuclideanSpace.kuhnVertex`, `EuclideanSpace.kuhnSimplex`, `EuclideanSpace.kuhnAffineSimplex`:
  vertices, convex hull, and bundled `Affine.Simplex` of the fundamental Kuhn simplex.
- `EuclideanSpace.mem_image_perm_kuhnSimplex_iff`: coordinate inequality characterization of the
  `π`-permuted Kuhn simplex.
- `EuclideanSpace.unitCube_eq_iUnion_kuhnSimplex`,
  `EuclideanSpace.disjoint_interior_kuhnSimplex_perm`, `EuclideanSpace.aeDisjoint_kuhnSimplex_perm`,
  `EuclideanSpace.injective_perm_image_kuhnSimplex`,
  `EuclideanSpace.iInter_kuhnSimplex_perm_eq_segment`, `EuclideanSpace.volume_kuhnSimplex`:
  Kuhn triangulation of `EuclideanSpace.unitCube n`, disjointness, shared diagonal, and volume.
- `EuclideanSpace.image_linearEquiv_unitCube_eq_iUnion_kuhnSimplex`,
  `EuclideanSpace.kuhnSimplex_comm_perm_of_comm`: pushforward of the Kuhn triangulation along a
  linear equivalence `EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] E`.

## References

* Minho Kim, *Algebraic Characterization of the Voronoi Cell Structure of the $A_n$ Lattice*,
  arXiv:2304.10186 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter Finset Function MeasureTheory Set
open scoped BigOperators ENNReal Pointwise

namespace EuclideanSpace

/-! ### Fundamental Kuhn simplex and coordinate inequalities -/

section KuhnDefinitions

/-- The `j`-th vertex `u_j = ∑_{i < j} e_i` (`0 ≤ j ≤ n`) of the fundamental Kuhn simplex in
`EuclideanSpace ℝ (Fin n)`. -/
def kuhnVertex (n : ℕ) (j : Fin (n + 1)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i : Fin n ↦ if (i : ℕ) < (j : ℕ) then (1 : ℝ) else 0

/-- Definitional unfolding of `EuclideanSpace.kuhnVertex`. -/
theorem kuhnVertex_def (n : ℕ) (j : Fin (n + 1)) :
    kuhnVertex n j = WithLp.toLp 2 fun i : Fin n ↦ if (i : ℕ) < (j : ℕ) then (1 : ℝ) else 0 := by
  rfl

/-- Coordinate evaluation of `EuclideanSpace.kuhnVertex`. -/
@[simp, grind =]
theorem kuhnVertex_apply (n : ℕ) (j : Fin (n + 1)) (i : Fin n) :
    kuhnVertex n j i = if (i : ℕ) < (j : ℕ) then (1 : ℝ) else 0 := by rfl

/-- The `0`-th Kuhn vertex is the origin `0`. -/
@[simp]
theorem kuhnVertex_zero (n : ℕ) : kuhnVertex n 0 = 0 := by
  ext i; simp

/-- The `n`-th Kuhn vertex is the all-ones vector `(1, …, 1)`. -/
@[simp]
theorem kuhnVertex_last (n : ℕ) :
    kuhnVertex n (Fin.last n) = WithLp.toLp 2 (fun _ : Fin n ↦ (1 : ℝ)) := by
  ext i; simp [i.isLt]

/-- Successive differences of `kuhnVertex` recover the standard basis vectors `e_i`. -/
@[simp]
theorem kuhnVertex_succ_sub_castSucc (n : ℕ) (i : Fin n) :
    kuhnVertex n i.succ - kuhnVertex n i.castSucc = EuclideanSpace.single i (1 : ℝ) := by
  ext k
  rw [PiLp.sub_apply, kuhnVertex_apply, kuhnVertex_apply, PiLp.single_apply]
  simp only [Fin.val_succ, Fin.val_castSucc]
  by_cases hki : k = i
  · subst hki; simp
  · have hval : k.val ≠ i.val := Fin.val_ne_of_ne hki
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hki]
    by_cases hlt : k.val < i.val
    · have hlt' : k.val < i.val + 1 := Nat.lt_succ_of_lt hlt
      simp [hlt, hlt']
    · have hge : ¬ k.val < i.val + 1 := by omega
      simp [hlt, hge]

/-- Sum representation `kuhnVertex n j = ∑ i : Fin n, if (i : ℕ) < j then single i 1 else 0`. -/
theorem kuhnVertex_eq_sum (n : ℕ) (j : Fin (n + 1)) :
    kuhnVertex n j =
      ∑ i : Fin n, if (i : ℕ) < (j : ℕ) then EuclideanSpace.single i (1 : ℝ) else 0 := by
  ext k
  rw [kuhnVertex_apply]
  trans ∑ i : Fin n, (if (i : ℕ) < (j : ℕ) then EuclideanSpace.single i (1 : ℝ) else 0) k
  · rw [Finset.sum_eq_single k]
    · split_ifs <;> simp
    · intro i _ hik
      split_ifs <;> simp [hik.symm]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  · simp [WithLp.ofLp_sum]

/-- The `n + 1` vertices of the fundamental Kuhn simplex are affinely independent. -/
theorem affineIndependent_kuhnVertex (n : ℕ) : AffineIndependent ℝ (kuhnVertex n) := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ (kuhnVertex n) 0]
  have hbasis : LinearIndependent ℝ (fun i : Fin n ↦ kuhnVertex n i.succ - kuhnVertex n 0) := by
    have hsum : ∀ i : Fin n,
        kuhnVertex n i.succ - kuhnVertex n 0 =
          ∑ k : Fin n, if k ≤ i then EuclideanSpace.single k (1 : ℝ) else 0 := by
      intro i
      ext m
      rw [PiLp.sub_apply, kuhnVertex_apply, kuhnVertex_apply, Fin.val_zero]
      simp only [Nat.not_lt_zero, ↓reduceIte, sub_zero, Fin.val_succ]
      trans ∑ k : Fin n, (if k ≤ i then EuclideanSpace.single k (1 : ℝ) else 0) m
      · rw [Finset.sum_eq_single m]
        · by_cases hmi : m ≤ i
          · have hm : m.val < i.val + 1 := Nat.lt_succ_of_le hmi
            simp [hmi, hm]
          · have hm : ¬ m.val < i.val + 1 := by simp only [Fin.le_def] at hmi; omega
            simp [hmi, hm]
        · intro k _ hkm
          split_ifs with hki
          · simp [hkm.symm]
          · rfl
        · intro hm; exact absurd (Finset.mem_univ m) hm
      · simp [WithLp.ofLp_sum]
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hcoord_all : ∀ m : Fin n,
        (∑ j : Fin n, c j • (kuhnVertex n j.succ - kuhnVertex n 0)) m = ∑ j with m ≤ j, c j := by
      intro m
      trans ∑ j : Fin n, c j * (kuhnVertex n j.succ - kuhnVertex n 0) m
      · simp [WithLp.ofLp_sum]
      · simp only [hsum, WithLp.ofLp_sum, Finset.sum_apply]
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_eq_single m]
        · split_ifs <;> simp
        · intro k _ hkm
          split_ifs with hkj
          · simp [hkm.symm]
          · rfl
        · intro hm; exact absurd (Finset.mem_univ m) hm
    have hdiff : ∀ k : Fin n,
        (∑ j : Fin n, c j • (kuhnVertex n j.succ - kuhnVertex n 0)) k = 0 := by
      intro k; rw [hc]; rfl
    rcases n with _ | m
    · exact Fin.elim0 i
    · induction i using Fin.reverseInduction with
      | last =>
        have h0 := hdiff (Fin.last m)
        rw [hcoord_all] at h0
        have hsub : (Finset.univ.filter fun j : Fin (m + 1) ↦ Fin.last m ≤ j) = {Fin.last m} := by
          ext j; simp [Fin.le_def, Fin.ext_iff]; omega
        rw [hsub, Finset.sum_singleton] at h0
        exact h0
      | cast k ih =>
        have hk1 := hdiff k.castSucc
        have hk2 := hdiff k.succ
        rw [hcoord_all] at hk1 hk2
        have hset : (Finset.univ.filter fun j : Fin (m + 1) ↦ k.castSucc ≤ j) =
            insert k.castSucc (Finset.univ.filter fun j : Fin (m + 1) ↦ k.succ ≤ j) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.le_def, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
          omega
        have hnot : k.castSucc ∉ Finset.univ.filter fun j : Fin (m + 1) ↦ k.succ ≤ j := by
          simp [Fin.le_def]
        rw [hset, Finset.sum_insert hnot, hk2, add_zero] at hk1
        exact hk1
  have heq : (fun j : {x : Fin (n + 1) // x ≠ 0} ↦ kuhnVertex n j -ᵥ kuhnVertex n 0) =
      (fun i : Fin n ↦ kuhnVertex n i.succ - kuhnVertex n 0) ∘
        (fun j : {x : Fin (n + 1) // x ≠ 0} ↦
          ⟨j.val.val - 1, by have h1 := j.val.isLt; have h0 :=
              Fin.pos_iff_ne_zero.mpr j.property; omega⟩) := by
    ext ⟨j, hj⟩ m
    have hjpos : 0 < j.val := Fin.pos_iff_ne_zero.mpr hj
    have hsucc : (⟨j.val - 1, by have h1 := j.isLt; omega⟩ : Fin n).succ = j := by
      ext; simp; omega
    simp [vsub_eq_sub, hsucc]
  rw [heq]
  refine hbasis.comp _ fun a b hab ↦ Subtype.ext (Fin.ext ?_)
  have ha : 0 < a.val.val := Fin.pos_iff_ne_zero.mpr a.property
  have hb : 0 < b.val.val := Fin.pos_iff_ne_zero.mpr b.property
  have hval := congrArg Fin.val hab
  dsimp only at hval
  omega

/-- The fundamental Kuhn simplex as a bundled `Affine.Simplex` in `EuclideanSpace ℝ (Fin n)`. -/
def kuhnAffineSimplex (n : ℕ) : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n :=
  ⟨kuhnVertex n, affineIndependent_kuhnVertex n⟩

/-- The vertices of `EuclideanSpace.kuhnAffineSimplex n` are `EuclideanSpace.kuhnVertex n`. -/
@[simp]
theorem kuhnAffineSimplex_points (n : ℕ) : (kuhnAffineSimplex n).points = kuhnVertex n := by rfl

/-- The **fundamental Kuhn simplex** `τ₀ = convexHull ℝ {u_j | 0 ≤ j ≤ n}` in
`EuclideanSpace ℝ (Fin n)`. -/
def kuhnSimplex (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  convexHull ℝ (Set.range (kuhnVertex n))

/-- Definitional unfolding of `EuclideanSpace.kuhnSimplex`. -/
theorem kuhnSimplex_def (n : ℕ) :
    kuhnSimplex n = convexHull ℝ (Set.range (kuhnVertex n)) := by rfl

/-- `EuclideanSpace.kuhnSimplex n` agrees with `(kuhnAffineSimplex n).closedSimplex`. -/
theorem kuhnSimplex_eq_closedSimplex (n : ℕ) :
    kuhnSimplex n = (kuhnAffineSimplex n).closedSimplex := by
  rw [kuhnSimplex_def, Affine.Simplex.closedSimplex_def, kuhnAffineSimplex_points]

/-- `EuclideanSpace.kuhnSimplex n` is convex. -/
theorem convex_kuhnSimplex (n : ℕ) : Convex ℝ (kuhnSimplex n) :=
  convex_convexHull ℝ _

/-- `EuclideanSpace.kuhnSimplex n` is a convex polytope. -/
theorem isPolytope_kuhnSimplex (n : ℕ) : Convex.IsPolytope (kuhnSimplex n) := by
  classical
  refine ⟨Finset.univ.image (kuhnVertex n), ?_⟩
  simp [kuhnSimplex_def]

/-- `EuclideanSpace.kuhnSimplex n` is compact. -/
theorem isCompact_kuhnSimplex (n : ℕ) : IsCompact (kuhnSimplex n) :=
  (Set.finite_range (kuhnVertex n)).isCompact_convexHull ℝ

/-- `EuclideanSpace.kuhnSimplex n` is closed. -/
theorem isClosed_kuhnSimplex (n : ℕ) : IsClosed (kuhnSimplex n) :=
  (isCompact_kuhnSimplex n).isClosed

/-- `EuclideanSpace.kuhnSimplex n` is measurable. -/
theorem measurableSet_kuhnSimplex (n : ℕ) : MeasurableSet (kuhnSimplex n) :=
  (isClosed_kuhnSimplex n).measurableSet

/-- Every vertex `kuhnVertex n j` lies in `kuhnSimplex n`. -/
theorem kuhnVertex_mem_kuhnSimplex (n : ℕ) (j : Fin (n + 1)) :
    kuhnVertex n j ∈ kuhnSimplex n :=
  subset_convexHull ℝ _ ⟨j, rfl⟩

private noncomputable def permEquiv {n : ℕ} (π : Equiv.Perm (Fin n)) :
    EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ π

private lemma permEquiv_apply {n : ℕ} (π : Equiv.Perm (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    permEquiv π x i = x (π.symm i) := by
  simp [permEquiv, LinearIsometryEquiv.piLpCongrLeft_apply]

private lemma sum_ge_sub_eq {n : ℕ} (f : Fin (n + 2) → ℝ) (m : Fin (n + 1)) :
    (∑ j : Fin (n + 1), if (m : ℕ) ≤ (j : ℕ) then f j.castSucc - f j.succ else 0) =
      f m.castSucc - f (Fin.last (n + 1)) := by
  have hIci (k : Fin (n + 1)) :
      (∑ j : Fin (n + 1), if (k : ℕ) ≤ (j : ℕ) then f j.castSucc - f j.succ else 0) =
        ∑ j ∈ Finset.Ici k, (f j.castSucc - f j.succ) := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ici, Fin.le_def]
  rw [hIci m]
  induction m using Fin.reverseInduction with
  | last =>
    have hlast : Finset.Ici (Fin.last n) = {Fin.last n} := by
      ext j; simp [Fin.le_iff_val_le_val, Fin.ext_iff]; omega
    rw [hlast, Finset.sum_singleton]; rfl
  | cast r ih =>
    have hset : Finset.Ici r.castSucc = insert r.castSucc (Finset.Ici r.succ) := by
      ext j; simp [Fin.le_def, Fin.ext_iff]; omega
    have hnot : r.castSucc ∉ Finset.Ici r.succ := by simp [Fin.le_def]
    rw [hset, Finset.sum_insert hnot, ih]
    have hsucc : r.castSucc.succ = r.succ.castSucc := rfl
    rw [hsucc]
    ring

/-- Coordinate inequality characterization of the `π`-permuted Kuhn simplex: a point `x` lies in
`LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ π '' kuhnSimplex n` if and only if
`x ∈ unitCube n` and `Antitone (fun i ↦ x (π i))` (i.e. `1 ≥ x (π 0) ≥ ⋯ ≥ x (π (n - 1)) ≥ 0`). -/
theorem mem_image_perm_kuhnSimplex_iff {n : ℕ} (π : Equiv.Perm (Fin n))
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ π) '' kuhnSimplex n ↔
      x ∈ unitCube n ∧ Antitone (fun i : Fin n ↦ x (π i)) := by
  let f : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    (permEquiv π).toLinearEquiv.toLinearMap
  have hf_img : (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ π) '' kuhnSimplex n =
      f '' kuhnSimplex n := rfl
  rw [hf_img, kuhnSimplex_def, LinearMap.image_convexHull, ← Set.range_comp]
  constructor
  · intro hx
    refine convexHull_min (s := Set.range (⇑f ∘ kuhnVertex n))
      (t := {y : EuclideanSpace ℝ (Fin n) |
        y ∈ unitCube n ∧ Antitone (fun i : Fin n ↦ y (π i))}) ?_ ?_ hx
    · rintro _ ⟨j, rfl⟩
      refine ⟨mem_unitCube_iff.mpr fun i ↦ ?_, fun k₁ k₂ hk ↦ ?_⟩
      · change permEquiv π (kuhnVertex n j) i ∈ Icc (0 : ℝ) 1
        rw [permEquiv_apply, kuhnVertex_apply]
        split_ifs <;> simp
      · change permEquiv π (kuhnVertex n j) (π k₂) ≤ permEquiv π (kuhnVertex n j) (π k₁)
        rw [permEquiv_apply, Equiv.symm_apply_apply, permEquiv_apply, Equiv.symm_apply_apply,
          kuhnVertex_apply, kuhnVertex_apply]
        have hk' : (k₁ : ℕ) ≤ (k₂ : ℕ) := hk
        split_ifs with h2 h1 h1
        · exact le_rfl
        · exact absurd (Nat.lt_of_le_of_lt hk' h2) h1
        · exact zero_le_one
        · exact le_rfl
    · intro y hy z hz a b ha hb hab
      refine ⟨mem_unitCube_iff.mpr fun i ↦ ?_, fun k₁ k₂ hk ↦ ?_⟩
      · have hyi := mem_unitCube_iff.mp hy.1 i
        have hzi := mem_unitCube_iff.mp hz.1 i
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        exact ⟨by nlinarith [hyi.1, hzi.1], by nlinarith [hyi.2, hzi.2]⟩
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left (hy.2 hk) ha)
          (mul_le_mul_of_nonneg_left (hz.2 hk) hb)
  · rintro ⟨hxCube, hxAnti⟩
    rw [mem_unitCube_iff] at hxCube
    let extY : Fin (n + 2) → ℝ := fun j ↦
      if hj0 : j.val = 0 then 1
      else if h : j.val ≤ n then x (π ⟨j.val - 1, by omega⟩)
      else 0
    let w : Fin (n + 1) → ℝ := fun j ↦ extY j.castSucc - extY j.succ
    have hextAnti : Antitone extY := by
      refine Fin.antitone_iff_succ_le.mpr fun j ↦ ?_
      change extY j.succ ≤ extY j.castSucc
      have hs0 : j.succ.val ≠ 0 := Nat.succ_ne_zero _
      dsimp only [extY]
      rw [dite_eq_right hs0]
      by_cases hsn : j.succ.val ≤ n
      · rw [dite_eq_left hsn]
        by_cases hj0 : j.castSucc.val = 0
        · rw [dite_eq_left hj0]; exact (hxCube _).2
        · have hjle : j.castSucc.val ≤ n := by
            simp only [Fin.val_castSucc]; simp only [Fin.val_succ] at hsn; omega
          rw [dite_eq_right hj0, dite_eq_left hjle]
          exact hxAnti (Fin.mk_le_mk.mpr (by simp))
      · rw [dite_eq_right hsn]
        by_cases hj0 : j.castSucc.val = 0
        · rw [dite_eq_left hj0]; exact zero_le_one
        · by_cases hjle : j.castSucc.val ≤ n
          · rw [dite_eq_right hj0, dite_eq_left hjle]; exact (hxCube _).1
          · rw [dite_eq_right hj0, dite_eq_right hjle]
    refine mem_convexHull_of_exists_fintype w (⇑f ∘ kuhnVertex n)
      (fun j ↦ sub_nonneg.mpr (hextAnti j.castSucc_le_succ)) ?_ (fun j ↦ ⟨j, rfl⟩) ?_
    · have h0 := sum_ge_sub_eq extY 0
      simp only [Fin.val_zero, Nat.zero_le, ↓reduceIte, Fin.castSucc_zero] at h0
      have h0' : ∑ j : Fin (n + 1), w j = extY 0 - extY (Fin.last (n + 1)) := h0
      rw [h0']
      have he0 : extY 0 = 1 := by simp [extY]
      have hel : extY (Fin.last (n + 1)) = 0 := by
        dsimp only [extY]
        split_ifs with h1 h2
        · exfalso; simp at h1
        · exfalso; simp at h2
        · rfl
      rw [he0, hel, sub_zero]
    · ext i
      have hi : (∑ j : Fin (n + 1), w j • (⇑f ∘ kuhnVertex n) j) i =
          (∑ j : Fin (n + 1), w j • f (kuhnVertex n j)) (π (π.symm i)) := by
        simp [Equiv.apply_symm_apply]
      rw [hi]
      trans ∑ j : Fin (n + 1), w j * (f (kuhnVertex n j)) (π (π.symm i))
      · simp [WithLp.ofLp_sum]
      · have hfilt : (∑ j : Fin (n + 1), w j * (f (kuhnVertex n j)) (π (π.symm i))) =
            ∑ j : Fin (n + 1), if ((π.symm i : Fin n) : ℕ) < (j : ℕ) then w j else 0 := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          change w j * permEquiv π (kuhnVertex n j) (π (π.symm i)) = _
          rw [permEquiv_apply, Equiv.symm_apply_apply, kuhnVertex_apply]
          split_ifs <;> ring
        rw [hfilt]
        have hfilter_eq : (∑ j : Fin (n + 1),
            if ((π.symm i : Fin n) : ℕ) < (j : ℕ) then w j else 0) =
            ∑ j : Fin (n + 1), if ((π.symm i).succ : ℕ) ≤ (j : ℕ) then w j else 0 := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [Fin.val_succ, Nat.succ_le_iff]
        rw [hfilter_eq, sum_ge_sub_eq extY (π.symm i).succ]
        have hm1 : extY (π.symm i).succ.castSucc = x i := by
          dsimp only [extY]
          split_ifs with h1 h2
          · exfalso; simp at h1
          · have hidx : (⟨((π.symm i).succ.castSucc : Fin (n + 2)).val - 1, by omega⟩ : Fin n) =
                π.symm i := by ext; simp
            rw [hidx, Equiv.apply_symm_apply]
          · exfalso; exact h2 (by simp)
        have hel : extY (Fin.last (n + 1)) = 0 := by
          dsimp only [extY]
          split_ifs with h1 h2
          · exfalso; simp at h1
          · exfalso; simp at h2
          · rfl
        rw [hm1, hel, sub_zero]

/-- Membership characterization for `kuhnSimplex n` itself (`π = 1`). -/
@[simp, grind =]
theorem mem_kuhnSimplex_iff {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ kuhnSimplex n ↔ x ∈ unitCube n ∧ Antitone (fun i : Fin n ↦ x i) := by
  have h := mem_image_perm_kuhnSimplex_iff (1 : Equiv.Perm (Fin n)) (x := x)
  have h1 : ∀ y : EuclideanSpace ℝ (Fin n),
      LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (1 : Equiv.Perm (Fin n)) y = y := fun y ↦ by
    ext i; simp [LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.Perm.one_def]
  have hid : (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (1 : Equiv.Perm (Fin n))) ''
      kuhnSimplex n = kuhnSimplex n := by
    ext y
    simp only [Set.mem_image, h1, exists_eq_right]
  rwa [hid] at h

end KuhnDefinitions

/-! ### Kuhn triangulation of the unit cube, disjoint interiors, shared diagonal, and volume -/

section KuhnTriangulationTheorem

/-- **Covering of the unit cube**: `EuclideanSpace.unitCube n` is the union of the `n!`
permuted Kuhn simplices under `LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ π`. -/
theorem unitCube_eq_iUnion_kuhnSimplex (n : ℕ) :
    unitCube n =
      ⋃ π : Equiv.Perm (Fin n),
        (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ π) '' kuhnSimplex n := by
  ext x
  simp only [Set.mem_iUnion, mem_image_perm_kuhnSimplex_iff]
  refine ⟨fun hx ↦ ⟨Tuple.sortDesc x.ofLp, hx, Tuple.antitone_sortDesc x.ofLp⟩, ?_⟩
  rintro ⟨_, hx, _⟩
  exact hx

private lemma strictAnti_of_mem_interior_kuhnSimplex {n : ℕ} (π : Equiv.Perm (Fin n))
    {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ interior ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ π) '' kuhnSimplex n)) :
    StrictAnti (fun i : Fin n ↦ x (π i)) := by
  obtain ⟨_, hanti⟩ :=
    (mem_image_perm_kuhnSimplex_iff π).mp (interior_subset hx)
  rw [mem_interior] at hx
  obtain ⟨U, hUsub, hUopen, hxU⟩ := hx
  obtain ⟨r, hrpos, hrball⟩ := Metric.isOpen_iff.mp hUopen x hxU
  intro i j hij
  refine lt_of_le_of_ne (hanti hij.le) fun heq ↦ ?_
  let y : EuclideanSpace ℝ (Fin n) := x + (r / 2) • EuclideanSpace.single (π j) (1 : ℝ)
  have hyball : y ∈ Metric.ball x r := by
    have hnorm1 : ‖EuclideanSpace.single (π j) (1 : ℝ)‖ = 1 := by simp
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (by positivity), hnorm1, mul_one]
    exact half_lt_self hrpos
  have hyimg : y ∈ (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ π) '' kuhnSimplex n :=
    hUsub (hrball hyball)
  have hyanti := ((mem_image_perm_kuhnSimplex_iff π).mp hyimg).2
  have hle : y (π j) ≤ y (π i) := hyanti hij.le
  have hyi : y (π i) = x (π i) := by
    simp [y, PiLp.add_apply, PiLp.smul_apply, π.injective.ne hij.ne']
  have hyj : y (π j) = x (π j) + r / 2 := by
    simp [y, PiLp.add_apply, PiLp.smul_apply]
  linarith

private lemma interior_kuhnSimplex_nonempty (n : ℕ) :
    (interior (kuhnSimplex n)).Nonempty := by
  let U : Set (EuclideanSpace ℝ (Fin n)) :=
    {y : EuclideanSpace ℝ (Fin n) |
      (∀ i : Fin n, y i ∈ Ioo (0 : ℝ) 1) ∧ ∀ i j : Fin n, i < j → y j < y i}
  let x : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 fun i : Fin n ↦ ((n : ℝ) - (i : ℝ)) / ((n : ℝ) + 1)
  have hxU : x ∈ U := by
    refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · have hi : (i : ℝ) < (n : ℝ) := by exact_mod_cast i.isLt
      have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg _
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      exact ⟨div_pos (by linarith) hpos, (div_lt_one hpos).mpr (by linarith)⟩
    · have hij' : (i : ℝ) < (j : ℝ) := by exact_mod_cast hij
      change ((n : ℝ) - j) / (n + 1) < (n - i) / (n + 1)
      exact div_lt_div_of_pos_right (by linarith) (by positivity)
  have hUsub : U ⊆ kuhnSimplex n := by
    intro y hy
    rw [mem_kuhnSimplex_iff, mem_unitCube_iff]
    refine ⟨fun i ↦ Ioo_subset_Icc_self (hy.1 i), fun i j hij ↦ ?_⟩
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact (hy.2 i j hlt).le
  have hUopen : IsOpen U := by
    have h1 : IsOpen {y : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, y i ∈ Ioo (0 : ℝ) 1} := by
      rw [show {y : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, y i ∈ Ioo (0 : ℝ) 1} =
            ⋂ i : Fin n, {y : EuclideanSpace ℝ (Fin n) | y i ∈ Ioo (0 : ℝ) 1} by ext; simp]
      exact isOpen_iInter_of_finite fun i ↦ isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ i)
    have h2 : IsOpen {y : EuclideanSpace ℝ (Fin n) | ∀ i j : Fin n, i < j → y j < y i} := by
      rw [show {y : EuclideanSpace ℝ (Fin n) | ∀ i j : Fin n, i < j → y j < y i} =
            ⋂ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p ↦ p.1 < p.2),
              {y : EuclideanSpace ℝ (Fin n) | y p.2 < y p.1} by ext y; simp]
      exact isOpen_biInter_finset fun p _ ↦
        isOpen_lt (PiLp.continuous_apply 2 _ p.2) (PiLp.continuous_apply 2 _ p.1)
    exact h1.inter h2
  exact ⟨x, mem_interior.mpr ⟨U, hUsub, hUopen, hxU⟩⟩

/-- **Disjoint interiors of Kuhn simplices**: distinct permutations `π₁ ≠ π₂` produce Kuhn
simplices with disjoint interiors. -/
theorem disjoint_interior_kuhnSimplex_perm {n : ℕ} {π₁ π₂ : Equiv.Perm (Fin n)} (hne : π₁ ≠ π₂) :
    Disjoint
      (interior ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ π₁) '' kuhnSimplex n))
      (interior ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ π₂) '' kuhnSimplex n)) := by
  classical
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  have hs₁ := strictAnti_of_mem_interior_kuhnSimplex π₁ hx₁
  have hs₂ := strictAnti_of_mem_interior_kuhnSimplex π₂ hx₂
  let S : Finset (Fin n) := Finset.univ.filter fun i ↦ π₁ i ≠ π₂ i
  have hSne : S.Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]
    intro hS
    apply hne
    ext i
    by_contra hi
    have hmem : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, fun h ↦ hi (congrArg Fin.val h)⟩
    rw [hS] at hmem
    exact Finset.notMem_empty i hmem
  let i₀ : Fin n := S.min' hSne
  have hi₀_ne : π₁ i₀ ≠ π₂ i₀ := (Finset.mem_filter.mp (S.min'_mem hSne)).2
  have hlt_eq : ∀ j : Fin n, j < i₀ → π₁ j = π₂ j := by
    intro j hj
    by_contra hjne
    have hmem : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjne⟩
    exact (not_le_of_gt hj) (S.min'_le j hmem)
  let k₂ : Fin n := π₂.symm (π₁ i₀)
  have hk₂_gt : i₀ < k₂ := by
    by_contra hle
    rcases lt_or_eq_of_le (not_lt.mp hle) with hlt | heq
    · have h := hlt_eq k₂ hlt
      rw [Equiv.apply_symm_apply] at h
      exact hlt.ne (π₁.injective h)
    · apply hi₀_ne
      calc π₁ i₀ = π₂ k₂ := (Equiv.apply_symm_apply π₂ (π₁ i₀)).symm
        _ = π₂ i₀ := by rw [heq]
  let k₁ : Fin n := π₁.symm (π₂ i₀)
  have hk₁_gt : i₀ < k₁ := by
    by_contra hle
    rcases lt_or_eq_of_le (not_lt.mp hle) with hlt | heq
    · have h := (hlt_eq k₁ hlt).symm
      rw [Equiv.apply_symm_apply] at h
      exact hlt.ne (π₂.injective h)
    · apply hi₀_ne
      calc π₁ i₀ = π₁ k₁ := by rw [heq]
        _ = π₂ i₀ := Equiv.apply_symm_apply π₁ (π₂ i₀)
  have hlt1 : x (π₁ i₀) < x (π₂ i₀) := by
    have h := hs₂ hk₂_gt
    simpa [k₂] using h
  have hlt2 : x (π₂ i₀) < x (π₁ i₀) := by
    have h := hs₁ hk₁_gt
    simpa [k₁] using h
  linarith

/-- Distinct permutations give distinct images of `kuhnSimplex n`. -/
theorem injective_perm_image_kuhnSimplex (n : ℕ) :
    Function.Injective fun π : Equiv.Perm (Fin n) ↦
      (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ π) '' kuhnSimplex n := by
  intro π₁ π₂ heq
  dsimp only at heq
  by_contra hne
  have hdisj := disjoint_interior_kuhnSimplex_perm hne
  rw [← heq, disjoint_self] at hdisj
  obtain ⟨x, hx⟩ := interior_kuhnSimplex_nonempty n
  have hx' : (permEquiv π₁).toHomeomorph x ∈
      interior ((permEquiv π₁).toHomeomorph '' kuhnSimplex n) := by
    rw [← (permEquiv π₁).toHomeomorph.image_interior]
    exact ⟨x, hx, rfl⟩
  change permEquiv π₁ x ∈ interior ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ π₁) '' kuhnSimplex n)
    at hx'
  rw [hdisj] at hx'
  exact hx'

/-- **Almost-everywhere disjointness**: distinct permutations yield Lebesgue `AEDisjoint`
Kuhn simplices. -/
theorem aeDisjoint_kuhnSimplex_perm {n : ℕ} {π₁ π₂ : Equiv.Perm (Fin n)} (hne : π₁ ≠ π₂) :
    AEDisjoint volume
      ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ π₁) '' kuhnSimplex n)
      ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ π₂) '' kuhnSimplex n) := by
  have hc₁ : Convex ℝ ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ π₁) '' kuhnSimplex n) :=
    (convex_kuhnSimplex n).linear_image (permEquiv π₁).toLinearEquiv.toLinearMap
  have hc₂ : Convex ℝ ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ π₂) '' kuhnSimplex n) :=
    (convex_kuhnSimplex n).linear_image (permEquiv π₂).toLinearEquiv.toLinearMap
  exact hc₁.aedisjoint_of_disjoint_interior hc₂ (disjoint_interior_kuhnSimplex_perm hne)

/-- All `n!` permuted Kuhn simplices contain the main diagonal segment `[0, 𝟏]`. -/
theorem segment_subset_image_perm_kuhnSimplex (n : ℕ) (π : Equiv.Perm (Fin n)) :
    segment ℝ (0 : EuclideanSpace ℝ (Fin n)) (WithLp.toLp 2 (fun _ : Fin n ↦ (1 : ℝ))) ⊆
      (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ π) '' kuhnSimplex n := by
  intro x hx
  rw [segment_eq_image'] at hx
  obtain ⟨t, ht, rfl⟩ := hx
  rw [mem_image_perm_kuhnSimplex_iff, mem_unitCube_iff]
  refine ⟨fun i ↦ ?_, fun i j _ ↦ ?_⟩
  · simpa [PiLp.smul_apply] using ht
  · simp [PiLp.smul_apply]

/-- **Shared diagonal intersection**: the intersection of all `n!` permuted Kuhn simplices is
precisely the main diagonal segment `[0, 𝟏]`. -/
theorem iInter_kuhnSimplex_perm_eq_segment (n : ℕ) :
    (⋂ π : Equiv.Perm (Fin n),
      (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ π) '' kuhnSimplex n) =
      segment ℝ (0 : EuclideanSpace ℝ (Fin n)) (WithLp.toLp 2 (fun _ : Fin n ↦ (1 : ℝ))) := by
  refine Subset.antisymm (fun x hx ↦ ?_)
    (subset_iInter fun π ↦ segment_subset_image_perm_kuhnSimplex n π)
  rw [Set.mem_iInter] at hx
  have hx1 := (mem_image_perm_kuhnSimplex_iff (1 : Equiv.Perm (Fin n))).mp (hx 1)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [segment_eq_image']
    exact ⟨0, left_mem_Icc.mpr zero_le_one, by ext i; exact Fin.elim0 i⟩
  · let i₀ : Fin n := ⟨0, hn⟩
    have hconst : ∀ i : Fin n, x i = x i₀ := by
      intro i
      rcases lt_trichotomy i i₀ with hlt | rfl | hgt
      · exact absurd (hlt : (i : ℕ) < 0) (Nat.not_lt_zero _)
      · rfl
      · have hle1 : x i ≤ x i₀ := hx1.2 hgt.le
        have hxsw := ((mem_image_perm_kuhnSimplex_iff (Equiv.swap i₀ i)).mp
          (hx (Equiv.swap i₀ i))).2 hgt.le
        simp only [Equiv.swap_apply_left, Equiv.swap_apply_right] at hxsw
        exact le_antisymm hle1 hxsw
    rw [segment_eq_image']
    refine ⟨x i₀, (mem_unitCube_iff.mp hx1.1) i₀, ?_⟩
    ext i
    simp [hconst i]

/-- **Volume of the fundamental Kuhn simplex**:
`volume (kuhnSimplex n) = (Nat.factorial n : ℝ≥0∞)⁻¹`. -/
theorem volume_kuhnSimplex (n : ℕ) :
    (volume : Measure (EuclideanSpace ℝ (Fin n))) (kuhnSimplex n) =
      ((Nat.factorial n : ℕ) : ℝ≥0∞)⁻¹ := by
  have hcov := unitCube_eq_iUnion_kuhnSimplex n
  have hsum :
      (volume : Measure (EuclideanSpace ℝ (Fin n))) (unitCube n) =
        ∑ π : Equiv.Perm (Fin n),
          volume ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ π) '' kuhnSimplex n) := by
    conv_lhs => rw [hcov]
    have huni :
        (⋃ π : Equiv.Perm (Fin n),
          (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ π) '' kuhnSimplex n) =
        ⋃ π ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))),
          (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ π) '' kuhnSimplex n := by
      ext y; simp
    rw [huni]
    refine measure_biUnion_finset₀ (fun π₁ _ π₂ _ hne ↦ aeDisjoint_kuhnSimplex_perm hne) ?_
    intro π _
    exact ((isCompact_kuhnSimplex n).image
      (permEquiv π).toHomeomorph.continuous).isClosed.measurableSet.nullMeasurableSet
  have heq : ∀ π : Equiv.Perm (Fin n),
      (volume : Measure (EuclideanSpace ℝ (Fin n)))
        ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ π) '' kuhnSimplex n) =
        volume (kuhnSimplex n) := fun π ↦ by
    have himg : (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ π) '' kuhnSimplex n =
        (permEquiv π).symm ⁻¹' kuhnSimplex n :=
      (permEquiv π).toEquiv.image_eq_preimage_symm _
    rw [himg]
    exact (permEquiv π).symm.measurePreserving.measure_preimage
      (measurableSet_kuhnSimplex n).nullMeasurableSet
  rw [volume_unitCube n] at hsum
  simp_rw [heq, Finset.sum_const, Finset.card_univ, Fintype.card_perm, nsmul_eq_mul] at hsum
  have hne0 : ((Nat.factorial n : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hnetop : ((Nat.factorial n : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  exact ENNReal.eq_inv_of_mul_eq_one_left (by simpa [mul_comm] using hsum.symm)

end KuhnTriangulationTheorem

/-! ### Linear pushforwards of the Kuhn triangulation -/

section KuhnPushforward

/-- **Linear pushforward of the Kuhn triangulation**: any linear equivalence
`T : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] E` into a real normed vector space `E` sends `unitCube n`
to the union of the `n!` simplices `T '' (piLpCongrLeft 2 ℝ ℝ π '' kuhnSimplex n)` with pairwise
disjoint interiors and shared diagonal `[0, T(𝟏)]`. -/
theorem image_linearEquiv_unitCube_eq_iUnion_kuhnSimplex
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    (T : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] E) :
    let piece := fun π : Equiv.Perm (Fin n) ↦
      T '' ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ π) '' kuhnSimplex n)
    (T '' unitCube n = ⋃ π : Equiv.Perm (Fin n), piece π) ∧
      (Pairwise fun π₁ π₂ ↦ Disjoint (interior (piece π₁)) (interior (piece π₂))) ∧
      ((⋂ π : Equiv.Perm (Fin n), piece π) =
        segment ℝ (0 : E) (T (WithLp.toLp 2 (fun _ : Fin n ↦ (1 : ℝ))))) := by
  intro piece
  have : FiniteDimensional ℝ E := T.finiteDimensional
  let hT : EuclideanSpace ℝ (Fin n) ≃ₜ E := T.toContinuousLinearEquiv.toHomeomorph
  have hT_coe : ∀ s : Set (EuclideanSpace ℝ (Fin n)), T '' s = hT '' s := fun _ ↦ by
    ext y; simp [hT]
  refine ⟨?_, ?_, ?_⟩
  · rw [unitCube_eq_iUnion_kuhnSimplex n, Set.image_iUnion]
  · intro π₁ π₂ hne
    change Disjoint (interior (T '' (permEquiv π₁ '' kuhnSimplex n)))
      (interior (T '' (permEquiv π₂ '' kuhnSimplex n)))
    rw [hT_coe, hT_coe, ← hT.image_interior, ← hT.image_interior,
      Set.disjoint_image_iff hT.injective]
    exact disjoint_interior_kuhnSimplex_perm hne
  · have himg : (⋂ π, piece π) = hT '' ⋂ π,
        (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ π) '' kuhnSimplex n := by
      simp_rw [piece, hT_coe]
      exact (Set.image_iInter hT.bijective _).symm
    rw [himg, iInter_kuhnSimplex_perm_eq_segment n, ← hT_coe]
    simpa using (image_segment ℝ T.toLinearMap.toAffineMap
      (0 : EuclideanSpace ℝ (Fin n)) (WithLp.toLp 2 (fun _ : Fin n ↦ (1 : ℝ))))

/-- If a linear equivalence `T : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n)`
commutes with coordinate permutations, then the `n!` pushed-forward Kuhn simplices satisfy
`T '' (piLpCongrLeft π '' kuhnSimplex n) = piLpCongrLeft π '' (T '' kuhnSimplex n)` and are
pairwise congruent. -/
theorem kuhnSimplex_comm_perm_of_comm {n : ℕ}
    (T : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (hcomm : ∀ π : Equiv.Perm (Fin n), ∀ x,
      T (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ π x) =
        LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ π (T x))
    (π : Equiv.Perm (Fin n)) :
    T '' ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ π) '' kuhnSimplex n) =
      (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ π) '' (T '' kuhnSimplex n) ∧
      Set.AreCongruent (T '' kuhnSimplex n)
        (T '' ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ π) '' kuhnSimplex n)) := by
  have heq : T '' ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ π) '' kuhnSimplex n) =
      (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ π) '' (T '' kuhnSimplex n) := by
    ext y
    simp only [Set.mem_image]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨T x, ⟨x, hx, rfl⟩, (hcomm π x).symm⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨permEquiv π x, ⟨x, hx, rfl⟩, hcomm π x⟩
  refine ⟨heq, ?_⟩
  rw [heq]
  exact Set.AreCongruent.of_isometry (permEquiv π).isometry (permEquiv π).injective

end KuhnPushforward

end EuclideanSpace
