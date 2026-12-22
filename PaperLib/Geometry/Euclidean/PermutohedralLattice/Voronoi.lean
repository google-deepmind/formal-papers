/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Euclidean.PermutohedralLattice.Basic
public import PaperLib.NumberTheory.GeometryOfNumbers.VoronoiCovering

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.Fin.Tuple.Sort
import TauCeti.Data.Int.MulPred
import TauCeti.Topology.MetricSpace.DiscreteAddSubgroup

/-!
# Voronoi Cell, Nearest-Point Distance, and Covering Radius of $A^*_d$

Nearest-lattice-point distance, uniform distribution modulo $1$, the closed Voronoi cell of the
permutohedral lattice $A^*_d$ (`Euclidean.permutohedralLattice d`), and the exact covering radius
$\mu(A^*_d) = \sqrt{d(d + 2) / (12(d + 1))}$ together with the characterization of deep holes as
points uniformly distributed modulo $1$.

## Main declarations

- **Nearest-lattice-point distance on $A^*_d$**: `Euclidean.permutohedralLatticeDist`,
  `Euclidean.permutohedralLatticeDist_def`, `Euclidean.permutohedralLatticeDist_nonneg`,
  `Euclidean.permutohedralLatticeDist_le_norm_sub`, `Euclidean.permutohedralLatticeDist_le_norm`,
  `Euclidean.permutohedralLatticeDist_add_mem`, `Euclidean.permutohedralLatticeDist_sub_mem`,
  `Euclidean.exists_mem_permutohedralLattice_norm_sub_eq`,
  `Euclidean.mem_voronoiCell_permutohedralLattice_iff_norm_eq_dist`.
- **Sum-of-squares identity**: `Euclidean.sum_two_mul_sub_sq`.
- **Uniform distribution modulo $1$**: `Euclidean.IsUniformModOne`,
  `Euclidean.isUniformModOne_def`, `Euclidean.isUniformModOne_iff`,
  `Euclidean.IsUniformModOne.add_const`, `Euclidean.IsUniformModOne.sub_const`,
  `Euclidean.IsUniformModOne.comp_equiv`, `Euclidean.IsUniformModOne.neg`,
  `Euclidean.IsUniformModOne.add_intCast`, `Euclidean.isUniformModOne_zeroSumHyperplane_iff`.
- **Covering radius and deep-hole characterization**: `Euclidean.permutohedralLatticeDist_sq_le`,
  `Euclidean.permutohedralLatticeDist_le`, `Euclidean.permutohedralLatticeDist_sq_eq_iff`,
  `Euclidean.permutohedralLatticeDist_eq_iff`, `Euclidean.coveringRadius_permutohedralLattice`.

## References

* Jan Kristian Haugland, *A generalization of the hexastix arrangement to higher dimensions*,
  arXiv:2408.07112 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace Euclidean

open Finset Module Submodule
open scoped EuclideanSpace RealInnerProductSpace

/-! ### 1. Nearest-lattice-point distance on $A^*_d$ -/

section NearestLatticePoint

/-- The Euclidean distance from `x : zeroSumHyperplane d` to the nearest point of
`Euclidean.permutohedralLattice d`. -/
noncomputable def permutohedralLatticeDist (d : ℕ) (x : zeroSumHyperplane d) : ℝ :=
  sInf ((fun y : permutohedralLattice d ↦ ‖x - (y : zeroSumHyperplane d)‖) '' Set.univ)

/-- Definitional unfolding of `Euclidean.permutohedralLatticeDist`. -/
theorem permutohedralLatticeDist_def (d : ℕ) (x : zeroSumHyperplane d) :
    permutohedralLatticeDist d x =
      sInf ((fun y : permutohedralLattice d ↦ ‖x - (y : zeroSumHyperplane d)‖) '' Set.univ) := by
  rfl

/-- Nonnegativity of `Euclidean.permutohedralLatticeDist`. -/
theorem permutohedralLatticeDist_nonneg (d : ℕ) (x : zeroSumHyperplane d) :
    0 ≤ permutohedralLatticeDist d x :=
  Real.sInf_nonneg fun _ ⟨_, _, hy⟩ ↦ hy ▸ norm_nonneg _

/-- Every lattice point `y : permutohedralLattice d` bounds `Euclidean.permutohedralLatticeDist d x`
above by `‖x - (y : zeroSumHyperplane d)‖`. -/
theorem permutohedralLatticeDist_le_norm_sub (d : ℕ) (x : zeroSumHyperplane d)
    (y : permutohedralLattice d) :
    permutohedralLatticeDist d x ≤ ‖x - (y : zeroSumHyperplane d)‖ :=
  csInf_le ⟨0, fun _ ⟨_, _, hz⟩ ↦ hz ▸ norm_nonneg _⟩ ⟨y, Set.mem_univ y, rfl⟩

/-- `Euclidean.permutohedralLatticeDist d x` is at most `‖x‖`. -/
theorem permutohedralLatticeDist_le_norm (d : ℕ) (x : zeroSumHyperplane d) :
    permutohedralLatticeDist d x ≤ ‖x‖ := by
  simpa using permutohedralLatticeDist_le_norm_sub d x 0

/-- Lattice-translation invariance of `Euclidean.permutohedralLatticeDist` under addition. -/
theorem permutohedralLatticeDist_add_mem (d : ℕ) (x : zeroSumHyperplane d)
    {y : zeroSumHyperplane d} (hy : y ∈ permutohedralLattice d) :
    permutohedralLatticeDist d (x + y) = permutohedralLatticeDist d x := by
  rw [permutohedralLatticeDist_def, permutohedralLatticeDist_def]
  congr 1
  ext r
  simp only [Set.mem_image, Set.mem_univ, true_and]
  constructor
  · rintro ⟨z, rfl⟩
    refine ⟨⟨(z : zeroSumHyperplane d) - y, (permutohedralLattice d).sub_mem z.property hy⟩, ?_⟩
    congr 1
    module
  · rintro ⟨z, rfl⟩
    refine ⟨⟨(z : zeroSumHyperplane d) + y, (permutohedralLattice d).add_mem z.property hy⟩, ?_⟩
    congr 1
    module

/-- Lattice-translation invariance of `Euclidean.permutohedralLatticeDist` under subtraction. -/
theorem permutohedralLatticeDist_sub_mem (d : ℕ) (x : zeroSumHyperplane d)
    {y : zeroSumHyperplane d} (hy : y ∈ permutohedralLattice d) :
    permutohedralLatticeDist d (x - y) = permutohedralLatticeDist d x := by
  rw [sub_eq_add_neg]
  exact permutohedralLatticeDist_add_mem d x ((permutohedralLattice d).neg_mem hy)

/-- Closest-lattice-point attainment for `Euclidean.permutohedralLattice d`: every
`x : zeroSumHyperplane d` has a nearest point in `permutohedralLattice d`. -/
theorem exists_mem_permutohedralLattice_norm_sub_eq (d : ℕ) (x : zeroSumHyperplane d) :
    ∃ y : permutohedralLattice d,
      ‖x - (y : zeroSumHyperplane d)‖ = permutohedralLatticeDist d x := by
  have hdisc : DiscreteTopology (permutohedralLattice d).toAddSubgroup :=
    inferInstanceAs (DiscreteTopology (permutohedralLattice d))
  let S : Set (zeroSumHyperplane d) :=
    Metric.closedBall x (‖x‖ + 1) ∩ (permutohedralLattice d : Set (zeroSumHyperplane d))
  have hS_fin : S.Finite :=
    AddSubgroup.finite_inter (permutohedralLattice d).toAddSubgroup Metric.isBounded_closedBall
  have h0S : (0 : zeroSumHyperplane d) ∈ S := by
    refine ⟨?_, (permutohedralLattice d).zero_mem⟩
    rw [Metric.mem_closedBall, dist_zero_left]
    linarith
  obtain ⟨y₀, hy₀S, hy₀_min⟩ :=
    S.exists_min_image (fun y : zeroSumHyperplane d ↦ ‖x - y‖) hS_fin ⟨0, h0S⟩
  refine ⟨⟨y₀, hy₀S.2⟩, le_antisymm ?_ (permutohedralLatticeDist_le_norm_sub d x ⟨y₀, hy₀S.2⟩)⟩
  rw [permutohedralLatticeDist_def]
  refine le_csInf ⟨‖x - ((0 : permutohedralLattice d) : zeroSumHyperplane d)‖, 0,
    Set.mem_univ _, rfl⟩ ?_
  rintro _ ⟨y, -, rfl⟩
  by_cases hy_ball : (y : zeroSumHyperplane d) ∈ Metric.closedBall x (‖x‖ + 1)
  · exact hy₀_min (y : zeroSumHyperplane d) ⟨hy_ball, y.property⟩
  · rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev, not_le] at hy_ball
    have hy₀_le : ‖x - y₀‖ ≤ ‖x - 0‖ := hy₀_min 0 h0S
    rw [sub_zero] at hy₀_le
    linarith

/-- Membership in the closed Voronoi cell of `Euclidean.permutohedralLattice d`: `x` lies in
`ZLattice.voronoiCell (permutohedralLattice d)` if and only if `‖x‖` equals the nearest-point
distance `Euclidean.permutohedralLatticeDist d x`. -/
theorem mem_voronoiCell_permutohedralLattice_iff_norm_eq_dist (d : ℕ)
    (x : zeroSumHyperplane d) :
    x ∈ ZLattice.voronoiCell (permutohedralLattice d) ↔ ‖x‖ = permutohedralLatticeDist d x := by
  rw [ZLattice.mem_voronoiCell_iff]
  constructor
  · intro hx
    obtain ⟨y₀, hy₀⟩ := exists_mem_permutohedralLattice_norm_sub_eq d x
    exact le_antisymm (hy₀ ▸ hx (y₀ : zeroSumHyperplane d) y₀.property)
      (permutohedralLatticeDist_le_norm d x)
  · intro h y hy
    exact h.symm ▸ permutohedralLatticeDist_le_norm_sub d x ⟨y, hy⟩

end NearestLatticePoint

/-! ### 2. Sum-of-squares identity -/

section SumIdentities

private theorem sum_two_mul_sub_eq_zero (d : ℕ) :
    ∑ i : Fin (d + 1), (2 * (i : ℝ) - d) = 0 := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Fin.sum_univ_castSucc]
    have hsum :
        (∑ i : Fin (d + 1), (2 * ((i.castSucc : Fin (d + 2)) : ℝ) - ((d + 1 : ℕ) : ℝ))) =
          ∑ i : Fin (d + 1), ((2 * (i : ℝ) - d) - 1) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
      ring
    rw [hsum, Finset.sum_sub_distrib, ih, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, Fin.val_last, Nat.cast_add, Nat.cast_one]
    ring

/-- Sum-of-squares identity `∑_{i=0}^d (2i - d)² = d(d + 1)(d + 2) / 3`. -/
theorem sum_two_mul_sub_sq (d : ℕ) :
    ∑ i : Fin (d + 1), (2 * (i : ℝ) - d) ^ 2 = (d : ℝ) * (d + 1) * (d + 2) / 3 := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Fin.sum_univ_castSucc]
    have hsum :
        (∑ i : Fin (d + 1),
          (2 * ((i.castSucc : Fin (d + 2)) : ℝ) - ((d + 1 : ℕ) : ℝ)) ^ 2) =
          ∑ i : Fin (d + 1), ((2 * (i : ℝ) - d) ^ 2 - 2 * (2 * (i : ℝ) - d) + 1) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
      ring
    rw [hsum, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      sum_two_mul_sub_eq_zero, ih, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, Fin.val_last, Nat.cast_add, Nat.cast_one]
    ring

end SumIdentities

/-! ### 3. Uniform distribution modulo $1$ -/

section UniformModOne

/-- A finite family `x : ι → ℝ` of `n = Fintype.card ι` real numbers is uniformly distributed
modulo `1` if there exist `c : ℝ` and a bijection `σ : ι ≃ Fin n` such that
`x i ≡ c + σ i / n (mod 1)` for every `i : ι`. -/
def IsUniformModOne {ι : Type*} [Fintype ι] (x : ι → ℝ) : Prop :=
  ∃ (c : ℝ) (σ : ι ≃ Fin (Fintype.card ι)),
    ∀ i : ι, ∃ m : ℤ, x i - (c + ((σ i : ℕ) : ℝ) / Fintype.card ι) = m

/-- Definitional unfolding of `Euclidean.IsUniformModOne`. -/
theorem isUniformModOne_def {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    IsUniformModOne x =
      ∃ (c : ℝ) (σ : ι ≃ Fin (Fintype.card ι)),
        ∀ i : ι, ∃ m : ℤ, x i - (c + ((σ i : ℕ) : ℝ) / Fintype.card ι) = m := by
  rfl

/-- Unfolded characterization of `Euclidean.IsUniformModOne`. -/
@[simp, grind =]
theorem isUniformModOne_iff {ι : Type*} [Fintype ι] {x : ι → ℝ} :
    IsUniformModOne x ↔
      ∃ (c : ℝ) (σ : ι ≃ Fin (Fintype.card ι)),
        ∀ i : ι, ∃ m : ℤ, x i - (c + ((σ i : ℕ) : ℝ) / Fintype.card ι) = m :=
  Iff.rfl

/-- Adding a constant preserves `Euclidean.IsUniformModOne`. -/
theorem IsUniformModOne.add_const {ι : Type*} [Fintype ι] {x : ι → ℝ}
    (hx : IsUniformModOne x) (a : ℝ) :
    IsUniformModOne (fun i ↦ x i + a) := by
  rw [isUniformModOne_iff] at hx ⊢
  obtain ⟨c, σ, hm⟩ := hx
  refine ⟨c + a, σ, fun i ↦ ?_⟩
  obtain ⟨m, hm_i⟩ := hm i
  exact ⟨m, by linarith⟩

/-- Subtracting a constant preserves `Euclidean.IsUniformModOne`. -/
theorem IsUniformModOne.sub_const {ι : Type*} [Fintype ι] {x : ι → ℝ}
    (hx : IsUniformModOne x) (a : ℝ) :
    IsUniformModOne (fun i ↦ x i - a) := by
  simpa only [sub_eq_add_neg] using hx.add_const (-a)

/-- Reindexing along an equivalence preserves `Euclidean.IsUniformModOne`. -/
theorem IsUniformModOne.comp_equiv {ι κ : Type*} [Fintype ι] [Fintype κ] {x : ι → ℝ}
    (hx : IsUniformModOne x) (e : κ ≃ ι) :
    IsUniformModOne (x ∘ e) := by
  rw [isUniformModOne_iff] at hx ⊢
  obtain ⟨c, σ, hm⟩ := hx
  have hcard : Fintype.card κ = Fintype.card ι := Fintype.card_congr e
  refine ⟨c, (e.trans σ).trans (finCongr hcard.symm), fun k ↦ ?_⟩
  obtain ⟨m, hm_ek⟩ := hm (e k)
  refine ⟨m, ?_⟩
  simp only [Function.comp_apply, Equiv.trans_apply, finCongr_apply, Fin.val_cast, hcard]
  exact hm_ek

/-- Negating a family preserves `Euclidean.IsUniformModOne`. -/
theorem IsUniformModOne.neg {ι : Type*} [Fintype ι] {x : ι → ℝ}
    (hx : IsUniformModOne x) :
    IsUniformModOne (-x) := by
  rw [isUniformModOne_iff] at hx ⊢
  obtain ⟨c, σ, hm⟩ := hx
  let n : ℕ := Fintype.card ι
  let revEquiv : Fin n ≃ Fin n := ⟨Fin.rev, Fin.rev, Fin.rev_involutive, Fin.rev_involutive⟩
  refine ⟨-c - 1 + 1 / (n : ℝ), σ.trans revEquiv, fun i ↦ ?_⟩
  obtain ⟨m, hm_i⟩ := hm i
  refine ⟨-m, ?_⟩
  have hn : (Fintype.card ι : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨i⟩).ne'
  have hrev : (((σ.trans revEquiv) i : ℕ) : ℝ) =
      (Fintype.card ι : ℝ) - (((σ i : ℕ) : ℝ) + 1) := by
    change ((Fin.rev (σ i) : ℕ) : ℝ) = _
    rw [Fin.val_rev, Nat.cast_sub (Nat.succ_le_of_lt (σ i).isLt), Nat.cast_succ]
  simp only [Pi.neg_apply, Int.cast_neg]
  rw [hrev, ← hm_i]
  dsimp only [n]
  field_simp
  ring

/-- Adding integer shifts preserves `Euclidean.IsUniformModOne`. -/
theorem IsUniformModOne.add_intCast {ι : Type*} [Fintype ι] {x : ι → ℝ}
    (hx : IsUniformModOne x) (k : ι → ℤ) :
    IsUniformModOne (fun i ↦ x i + (k i : ℝ)) := by
  rw [isUniformModOne_iff] at hx ⊢
  obtain ⟨c, σ, hm⟩ := hx
  refine ⟨c, σ, fun i ↦ ?_⟩
  obtain ⟨m, hm_i⟩ := hm i
  exact ⟨m + k i, by push_cast; linarith⟩

/-- Characterization of `Euclidean.IsUniformModOne` on `Euclidean.zeroSumHyperplane d`: `x ∈ H_d`
is uniformly distributed modulo `1` if and only if `x` differs from a lattice point
`y ∈ Euclidean.permutohedralLattice d` by a permutation of `((2j - d) / (2(d + 1)))_{j=0}^d`. -/
theorem isUniformModOne_zeroSumHyperplane_iff {d : ℕ} (x : zeroSumHyperplane d) :
    IsUniformModOne (x : EuclideanSpace ℝ (Fin (d + 1))) ↔
      ∃ (y : permutohedralLattice d) (σ : Equiv.Perm (Fin (d + 1))),
        ∀ i : Fin (d + 1),
          (x : EuclideanSpace ℝ (Fin (d + 1))) i -
            (y : EuclideanSpace ℝ (Fin (d + 1))) i =
            (2 * ((σ i : ℕ) : ℝ) - d) / (2 * (d + 1)) := by
  have hd1 : (d : ℝ) + 1 ≠ 0 := by positivity
  rw [isUniformModOne_iff]
  constructor
  · rintro ⟨c, σ₀, hm⟩
    let σ : Equiv.Perm (Fin (d + 1)) := σ₀.trans (finCongr (Fintype.card_fin (d + 1)))
    have hσ : ∀ i : Fin (d + 1), ((σ i : ℕ) : ℝ) = ((σ₀ i : ℕ) : ℝ) := fun i ↦ rfl
    have hm' : ∀ i : Fin (d + 1),
        ∃ m : ℤ, (x : EuclideanSpace ℝ (Fin (d + 1))) i -
          (c + ((σ i : ℕ) : ℝ) / (d + 1)) = m := by
      intro i
      obtain ⟨m, hm_i⟩ := hm i
      refine ⟨m, ?_⟩
      simpa only [Fintype.card_fin, Nat.cast_add, Nat.cast_one, hσ i] using hm_i
    choose m hm_eq using hm'
    let c' : ℝ := c + (d : ℝ) / (2 * (d + 1))
    have hx_eq : ∀ i : Fin (d + 1),
        (x : EuclideanSpace ℝ (Fin (d + 1))) i =
          (m i : ℝ) + c' + (2 * ((σ i : ℕ) : ℝ) - d) / (2 * (d + 1)) := by
      intro i
      have hi := hm_eq i
      dsimp only [c']
      field_simp at hi ⊢
      linarith
    have hsum_perm : ∑ i : Fin (d + 1), (2 * ((σ i : ℕ) : ℝ) - d) = 0 := by
      rw [Equiv.sum_comp σ fun j : Fin (d + 1) ↦ (2 * (j : ℝ) - d), sum_two_mul_sub_eq_zero]
    have hc' : c' = -(∑ j : Fin (d + 1), (m j : ℝ)) / (d + 1) := by
      have hsum_x : ∑ i : Fin (d + 1), (x : EuclideanSpace ℝ (Fin (d + 1))) i = 0 :=
        sum_coe_zeroSumHyperplane x
      simp_rw [hx_eq, Finset.sum_add_distrib, ← Finset.sum_div, hsum_perm, zero_div, add_zero,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
        Nat.cast_one] at hsum_x
      field_simp
      linarith
    let y₀ : zeroSumHyperplane d := meanCenterProj d (WithLp.toLp 2 fun j ↦ (m j : ℝ))
    refine ⟨⟨y₀, meanCenterProj_intCast_mem_permutohedralLattice d m⟩, σ, fun i ↦ ?_⟩
    have hy_i : ((⟨y₀, meanCenterProj_intCast_mem_permutohedralLattice d m⟩ :
        permutohedralLattice d) : EuclideanSpace ℝ (Fin (d + 1))) i = (m i : ℝ) + c' := by
      change (meanCenterProj d (WithLp.toLp 2 fun j ↦ (m j : ℝ)) :
        EuclideanSpace ℝ (Fin (d + 1))) i = _
      rw [coe_meanCenterProj_apply, hc']
      ring
    rw [hx_eq i, hy_i]
    ring
  · rintro ⟨y, σ, hxy⟩
    have hy_mem : (y : zeroSumHyperplane d) ∈ permutohedralLattice d := y.property
    choose m hm using fun i : Fin (d + 1) ↦ mem_permutohedralLattice_iff.1 hy_mem i 0
    let c : ℝ := (y : EuclideanSpace ℝ (Fin (d + 1))) 0 - (d : ℝ) / (2 * (d + 1))
    let σ₀ : Fin (d + 1) ≃ Fin (Fintype.card (Fin (d + 1))) :=
      σ.trans (finCongr (Fintype.card_fin (d + 1)).symm)
    refine ⟨c, σ₀, fun i ↦ ⟨m i, ?_⟩⟩
    have hσ : ((σ₀ i : ℕ) : ℝ) = ((σ i : ℕ) : ℝ) := rfl
    simp only [Fintype.card_fin, Nat.cast_add, Nat.cast_one, hσ]
    rw [sub_eq_iff_eq_add]
    calc (x : EuclideanSpace ℝ (Fin (d + 1))) i
        = ((x : EuclideanSpace ℝ (Fin (d + 1))) i -
            (y : EuclideanSpace ℝ (Fin (d + 1))) i) +
          ((y : EuclideanSpace ℝ (Fin (d + 1))) i -
            (y : EuclideanSpace ℝ (Fin (d + 1))) 0) +
          (y : EuclideanSpace ℝ (Fin (d + 1))) 0 := by ring
      _ = (2 * ((σ i : ℕ) : ℝ) - d) / (2 * (d + 1)) + (m i : ℝ) +
          (y : EuclideanSpace ℝ (Fin (d + 1))) 0 := by rw [hxy i, hm i]
      _ = (m i : ℝ) + (c + ((σ i : ℕ) : ℝ) / (d + 1)) := by
          dsimp only [c]
          field_simp
          ring

end UniformModOne

/-! ### 4. Covering radius and deep-hole characterization of $A^*_d$ -/

section CoveringRadius

private noncomputable def canonicalPermutohedralVertex (d : ℕ) : zeroSumHyperplane d :=
  ⟨WithLp.toLp 2 fun j : Fin (d + 1) ↦ (2 * (j : ℝ) - d) / (2 * (d + 1)), by
    rw [mem_zeroSumHyperplane_iff]
    change ∑ j : Fin (d + 1), (2 * (j : ℝ) - d) / (2 * (d + 1)) = 0
    rw [← Finset.sum_div, sum_two_mul_sub_eq_zero, zero_div]⟩

private theorem coe_canonicalPermutohedralVertex_apply (d : ℕ) (j : Fin (d + 1)) :
    (canonicalPermutohedralVertex d : EuclideanSpace ℝ (Fin (d + 1))) j =
      (2 * (j : ℝ) - d) / (2 * (d + 1)) := by
  rfl

private theorem norm_sq_canonicalPermutohedralVertex (d : ℕ) :
    ‖canonicalPermutohedralVertex d‖ ^ 2 = (d : ℝ) * (d + 2) / (12 * (d + 1)) := by
  change ‖(canonicalPermutohedralVertex d : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ 2 = _
  rw [EuclideanSpace.real_norm_sq_eq]
  have hterm : ∀ j : Fin (d + 1),
      ((canonicalPermutohedralVertex d : EuclideanSpace ℝ (Fin (d + 1))) j) ^ 2 =
        (2 * (j : ℝ) - d) ^ 2 / (2 * ((d : ℝ) + 1)) ^ 2 := fun j ↦ by
    rw [coe_canonicalPermutohedralVertex_apply, div_pow]
  simp_rw [hterm, ← Finset.sum_div, sum_two_mul_sub_sq]
  have hd1 : (d : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  ring

private theorem sum_lt_sq_sub_eq (d : ℕ) (u : zeroSumHyperplane d) :
    ∑ i : Fin (d + 1), ∑ j : Fin (d + 1),
        (if i < j then
          ((u : EuclideanSpace ℝ (Fin (d + 1))) j -
            (u : EuclideanSpace ℝ (Fin (d + 1))) i) ^ 2
        else 0) =
      ((d : ℝ) + 1) * ‖u‖ ^ 2 := by
  let uF : Fin (d + 1) → ℝ := fun i ↦ (u : EuclideanSpace ℝ (Fin (d + 1))) i
  have hsplit : ∀ i j : Fin (d + 1),
      (uF j - uF i) ^ 2 =
        (if i < j then (uF j - uF i) ^ 2 else 0) +
        (if j < i then (uF i - uF j) ^ 2 else 0) := by
    intro i j
    rcases lt_trichotomy i j with hij | rfl | hij
    · rw [ite_eq_left hij, ite_eq_right (not_lt.mpr hij.le), add_zero]
    · simp
    · rw [ite_eq_right (not_lt.mpr hij.le), ite_eq_left hij, zero_add]
      ring
  have hdouble :
      ∑ i : Fin (d + 1), ∑ j : Fin (d + 1), (uF j - uF i) ^ 2 =
        2 * ∑ i : Fin (d + 1), ∑ j : Fin (d + 1),
          (if i < j then (uF j - uF i) ^ 2 else 0) := by
    have hsplit_sum :
        (∑ i : Fin (d + 1), ∑ j : Fin (d + 1), (uF j - uF i) ^ 2) =
          (∑ i : Fin (d + 1), ∑ j : Fin (d + 1),
            (if i < j then (uF j - uF i) ^ 2 else 0)) +
          (∑ i : Fin (d + 1), ∑ j : Fin (d + 1),
            (if j < i then (uF i - uF j) ^ 2 else 0)) := by
      simp_rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hsplit i j
    have hswap :
        (∑ i : Fin (d + 1), ∑ j : Fin (d + 1),
          (if j < i then (uF i - uF j) ^ 2 else 0)) =
        ∑ i : Fin (d + 1), ∑ j : Fin (d + 1),
          (if i < j then (uF j - uF i) ^ 2 else 0) := by
      rw [Finset.sum_comm]
    rw [hsplit_sum, hswap, two_mul]
  have hexpand :
      ∑ i : Fin (d + 1), ∑ j : Fin (d + 1), (uF j - uF i) ^ 2 =
        2 * ((d : ℝ) + 1) * ‖u‖ ^ 2 := by
    have hsum_u : ∑ i : Fin (d + 1), uF i = 0 := sum_coe_zeroSumHyperplane u
    have hnorm : ∑ i : Fin (d + 1), uF i ^ 2 = ‖u‖ ^ 2 := by
      change ∑ i : Fin (d + 1), (u : EuclideanSpace ℝ (Fin (d + 1))) i ^ 2 =
        ‖(u : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ 2
      rw [EuclideanSpace.real_norm_sq_eq]
    have hexp :
        (∑ i : Fin (d + 1), ∑ j : Fin (d + 1), (uF j - uF i) ^ 2) =
          (∑ i : Fin (d + 1), ∑ j : Fin (d + 1), uF j ^ 2) -
          2 * (∑ i : Fin (d + 1), ∑ j : Fin (d + 1), uF j * uF i) +
          (∑ i : Fin (d + 1), ∑ j : Fin (d + 1), uF i ^ 2) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    have h1 : (∑ i : Fin (d + 1), ∑ j : Fin (d + 1), uF j ^ 2) = ((d : ℝ) + 1) * ‖u‖ ^ 2 := by
      simp only [hnorm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_add, Nat.cast_one]
    have h2 : (∑ i : Fin (d + 1), ∑ j : Fin (d + 1), uF j * uF i) = 0 := by
      simp_rw [← Finset.sum_mul, hsum_u, zero_mul]
      rw [Finset.sum_const_zero]
    have h3 : (∑ i : Fin (d + 1), ∑ j : Fin (d + 1), uF i ^ 2) = ((d : ℝ) + 1) * ‖u‖ ^ 2 := by
      simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
        Nat.cast_one, ← Finset.mul_sum, hnorm]
    rw [hexp, h1, h2, h3]
    ring
  linarith

private theorem sum_lt_sub_eq (d : ℕ) (u : zeroSumHyperplane d) :
    ∑ i : Fin (d + 1), ∑ j : Fin (d + 1),
        (if i < j then
          (u : EuclideanSpace ℝ (Fin (d + 1))) j - (u : EuclideanSpace ℝ (Fin (d + 1))) i
        else 0) =
      2 * ((d : ℝ) + 1) * ⟪canonicalPermutohedralVertex d, u⟫ := by
  let uF : Fin (d + 1) → ℝ := fun i ↦ (u : EuclideanSpace ℝ (Fin (d + 1))) i
  have hsplit :
      (∑ i : Fin (d + 1), ∑ j : Fin (d + 1), (if i < j then uF j - uF i else 0)) =
        (∑ i : Fin (d + 1), ∑ j : Fin (d + 1), (if i < j then uF j else 0)) -
        (∑ i : Fin (d + 1), ∑ j : Fin (d + 1), (if i < j then uF i else 0)) := by
    simp_rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> ring
  rw [hsplit]
  have h1 :
      (∑ i : Fin (d + 1), ∑ j : Fin (d + 1), (if i < j then uF j else 0)) =
        ∑ j : Fin (d + 1), (j : ℝ) * uF j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hfilt : (Finset.univ.filter fun i : Fin (d + 1) ↦ i < j) =
        Finset.univ.filter fun i : Fin (d + 1) ↦ i.val < j.val := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hfilt, Fin.card_filter_val_lt,
      Nat.min_eq_right j.isLt.le]
  have h2 :
      (∑ i : Fin (d + 1), ∑ j : Fin (d + 1), (if i < j then uF i else 0)) =
        ∑ i : Fin (d + 1), ((d : ℝ) - (i : ℝ)) * uF i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hfilt : (Finset.univ.filter fun j : Fin (d + 1) ↦ i < j) = Finset.Ioi i := by
      ext j
      simp
    have hcard : (Finset.Ioi i).card = d - (i : ℕ) := by
      rw [Fin.card_Ioi]
      omega
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hfilt, hcard,
      Nat.cast_sub (Nat.lt_succ_iff.1 i.isLt)]
  have hinner :
      2 * ((d : ℝ) + 1) * ⟪canonicalPermutohedralVertex d, u⟫ =
        ∑ j : Fin (d + 1), (2 * (j : ℝ) - d) * uF j := by
    change 2 * ((d : ℝ) + 1) *
      ⟪(canonicalPermutohedralVertex d : EuclideanSpace ℝ (Fin (d + 1))),
        (u : EuclideanSpace ℝ (Fin (d + 1)))⟫ = _
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      coe_canonicalPermutohedralVertex_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hd1 : (d : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring
  rw [h1, h2, hinner, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

private theorem inner_canonicalPermutohedralVertex_le_half_norm_sq (d : ℕ)
    {u : zeroSumHyperplane d} (hu : u ∈ permutohedralLattice d) :
    ⟪canonicalPermutohedralVertex d, u⟫ ≤ ‖u‖ ^ 2 / 2 := by
  have hsq := sum_lt_sq_sub_eq d u
  have hlin := sum_lt_sub_eq d u
  have hdiff :
      2 * ((d : ℝ) + 1) * (‖u‖ ^ 2 / 2 - ⟪canonicalPermutohedralVertex d, u⟫) =
        ∑ i : Fin (d + 1), ∑ j : Fin (d + 1),
          (if i < j then
            ((u : EuclideanSpace ℝ (Fin (d + 1))) j -
              (u : EuclideanSpace ℝ (Fin (d + 1))) i) *
            (((u : EuclideanSpace ℝ (Fin (d + 1))) j -
              (u : EuclideanSpace ℝ (Fin (d + 1))) i) - 1)
          else 0) := by
    have h2 : 2 * ((d : ℝ) + 1) * (‖u‖ ^ 2 / 2 - ⟪canonicalPermutohedralVertex d, u⟫) =
        ((d : ℝ) + 1) * ‖u‖ ^ 2 - 2 * ((d : ℝ) + 1) * ⟪canonicalPermutohedralVertex d, u⟫ := by
      ring
    rw [h2, ← hsq, ← hlin, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> ring
  have hnonneg :
      0 ≤ 2 * ((d : ℝ) + 1) * (‖u‖ ^ 2 / 2 - ⟪canonicalPermutohedralVertex d, u⟫) := by
    rw [hdiff]
    refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
    split_ifs
    · obtain ⟨m, hm⟩ := mem_permutohedralLattice_iff.1 hu j i
      rw [hm]
      exact_mod_cast Int.zero_le_mul_sub_one m
    · exact le_rfl
  have hd_pos : (0 : ℝ) < 2 * ((d : ℝ) + 1) := by positivity
  linarith [nonneg_of_mul_nonneg_right hnonneg hd_pos]

private theorem permutedVertex_mem_voronoiCell (d : ℕ) (σ : Equiv.Perm (Fin (d + 1))) :
    ∃ v : zeroSumHyperplane d,
      v ∈ ZLattice.voronoiCell (permutohedralLattice d) ∧
      ∀ i : Fin (d + 1),
        (v : EuclideanSpace ℝ (Fin (d + 1))) i = (2 * ((σ i : ℕ) : ℝ) - d) / (2 * (d + 1)) := by
  let vVec : EuclideanSpace ℝ (Fin (d + 1)) :=
    WithLp.toLp 2 fun i : Fin (d + 1) ↦ (2 * ((σ i : ℕ) : ℝ) - d) / (2 * (d + 1))
  have hv_sum : vVec ∈ zeroSumHyperplane d := by
    rw [mem_zeroSumHyperplane_iff]
    change ∑ i : Fin (d + 1), (2 * ((σ i : ℕ) : ℝ) - d) / (2 * (d + 1)) = 0
    rw [← Finset.sum_div, Equiv.sum_comp σ fun j : Fin (d + 1) ↦ (2 * (j : ℝ) - d),
      sum_two_mul_sub_eq_zero, zero_div]
  let v : zeroSumHyperplane d := ⟨vVec, hv_sum⟩
  have hv_apply : ∀ i : Fin (d + 1),
      (v : EuclideanSpace ℝ (Fin (d + 1))) i = (2 * ((σ i : ℕ) : ℝ) - d) / (2 * (d + 1)) :=
    fun _ ↦ rfl
  refine ⟨v, ?_, hv_apply⟩
  rw [ZLattice.mem_voronoiCell_iff]
  intro u hu
  let u'Vec : EuclideanSpace ℝ (Fin (d + 1)) :=
    WithLp.toLp 2 fun j : Fin (d + 1) ↦ (u : EuclideanSpace ℝ (Fin (d + 1))) (σ.symm j)
  have hu'_sum : u'Vec ∈ zeroSumHyperplane d := by
    rw [mem_zeroSumHyperplane_iff]
    change ∑ j : Fin (d + 1), (u : EuclideanSpace ℝ (Fin (d + 1))) (σ.symm j) = 0
    rw [Equiv.sum_comp σ.symm fun i : Fin (d + 1) ↦ (u : EuclideanSpace ℝ (Fin (d + 1))) i,
      sum_coe_zeroSumHyperplane]
  let u' : zeroSumHyperplane d := ⟨u'Vec, hu'_sum⟩
  have hu'_apply : ∀ j : Fin (d + 1),
      (u' : EuclideanSpace ℝ (Fin (d + 1))) j = (u : EuclideanSpace ℝ (Fin (d + 1))) (σ.symm j) :=
    fun _ ↦ rfl
  have hu'_mem : u' ∈ permutohedralLattice d := by
    rw [mem_permutohedralLattice_iff]
    intro j₁ j₂
    exact mem_permutohedralLattice_iff.1 hu (σ.symm j₁) (σ.symm j₂)
  have hinner : ⟪v, u⟫ = ⟪canonicalPermutohedralVertex d, u'⟫ := by
    change ⟪(v : EuclideanSpace ℝ (Fin (d + 1))), (u : EuclideanSpace ℝ (Fin (d + 1)))⟫ =
      ⟪(canonicalPermutohedralVertex d : EuclideanSpace ℝ (Fin (d + 1))),
        (u' : EuclideanSpace ℝ (Fin (d + 1)))⟫
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      coe_canonicalPermutohedralVertex_apply, hv_apply, hu'_apply]
    refine (Equiv.sum_comp σ.symm fun i : Fin (d + 1) ↦
      (u : EuclideanSpace ℝ (Fin (d + 1))) i *
        ((2 * ((σ i : ℕ) : ℝ) - d) / (2 * (d + 1)))).symm.trans ?_
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp
  have hnorm_u : ‖u'‖ = ‖u‖ := by
    have hsq : ‖u'‖ ^ 2 = ‖u‖ ^ 2 := by
      change ‖(u' : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ 2 =
        ‖(u : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ 2
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
      simp_rw [hu'_apply]
      exact Equiv.sum_comp σ.symm fun i : Fin (d + 1) ↦
        (u : EuclideanSpace ℝ (Fin (d + 1))) i ^ 2
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq
  have hle : ⟪v, u⟫ ≤ ‖u‖ ^ 2 / 2 := by
    rw [hinner, ← hnorm_u]
    exact inner_canonicalPermutohedralVertex_le_half_norm_sq d hu'_mem
  have hsq : ‖v‖ ^ 2 ≤ ‖v - u‖ ^ 2 := by
    rw [norm_sub_sq_real]
    linarith
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq

private theorem sum_ge_two_mul_sub (d k : ℕ) (hk : k ≤ d + 1) :
    ∑ j : Fin (d + 1), (if k ≤ (j : ℕ) then (2 * (j : ℝ) - d) else 0) =
      (k : ℝ) * ((d : ℝ) + 1 - k) := by
  induction k with
  | zero =>
    simp only [zero_le, ite_true, CharP.cast_eq_zero, sub_zero, zero_mul]
    exact sum_two_mul_sub_eq_zero d
  | succ k ih =>
    have hk_le : k ≤ d := Nat.succ_le_succ_iff.1 hk
    have ihk := ih (hk_le.trans (Nat.le_succ d))
    let k₀ : Fin (d + 1) := ⟨k, Nat.lt_succ_of_le hk_le⟩
    have hsplit : ∀ j : Fin (d + 1),
        (if k ≤ (j : ℕ) then (2 * (j : ℝ) - d) else 0) =
          (if j = k₀ then (2 * (k : ℝ) - d) else 0) +
          (if k + 1 ≤ (j : ℕ) then (2 * (j : ℝ) - d) else 0) := by
      intro j
      rcases eq_or_ne j k₀ with rfl | hne
      · simp [k₀]
      · have hne' : (j : ℕ) ≠ k := fun h ↦ hne (Fin.ext h)
        by_cases hkj : k ≤ (j : ℕ)
        · have hkj1 : k + 1 ≤ (j : ℕ) := by omega
          simp [hne, hkj, hkj1]
        · have hkj1 : ¬ (k + 1 ≤ (j : ℕ)) := by omega
          simp [hne, hkj, hkj1]
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      at ihk
    rw [Nat.cast_add, Nat.cast_one]
    linarith

private theorem voronoiCell_tail_sum_nonpos (d : ℕ) {z : zeroSumHyperplane d}
    (hz : z ∈ ZLattice.voronoiCell (permutohedralLattice d))
    (σ : Equiv.Perm (Fin (d + 1))) (k : ℕ) (hk : k ≤ d + 1) :
    ∑ j : Fin (d + 1),
        (if k ≤ (j : ℕ) then
          (z : EuclideanSpace ℝ (Fin (d + 1))) (σ j) - (2 * (j : ℝ) - d) / (2 * (d + 1))
        else 0) ≤
      0 := by
  let y : Fin (d + 1) → ℝ := fun j ↦ (z : EuclideanSpace ℝ (Fin (d + 1))) (σ j)
  let m : Fin (d + 1) → ℤ := fun i ↦ if k ≤ (σ.symm i : ℕ) then 1 else 0
  let uVec : EuclideanSpace ℝ (Fin (d + 1)) := WithLp.toLp 2 fun i ↦ (m i : ℝ)
  have huVec_apply : ∀ i : Fin (d + 1), uVec i = (m i : ℝ) := fun _ ↦ rfl
  let u : zeroSumHyperplane d := meanCenterProj d uVec
  have hu_mem : u ∈ permutohedralLattice d :=
    meanCenterProj_intCast_mem_permutohedralLattice d m
  have hm_sum : ∑ i : Fin (d + 1), (m i : ℝ) = (d : ℝ) + 1 - k := by
    have hcomp_m : (∑ j : Fin (d + 1), (m (σ j) : ℝ)) = ∑ i : Fin (d + 1), (m i : ℝ) :=
      Equiv.sum_comp σ fun j : Fin (d + 1) ↦ (m j : ℝ)
    rw [← hcomp_m]
    have hperm : ∀ j : Fin (d + 1),
        (m (σ j) : ℝ) = if k ≤ (j : ℕ) then 1 else 0 := by
      intro j
      simp [m]
    simp_rw [hperm]
    have hcomp :
        (∑ j : Fin (d + 1), (if k ≤ (j : ℕ) then (1 : ℝ) else 0)) +
          (∑ j : Fin (d + 1), (if (j : ℕ) < k then (1 : ℝ) else 0)) =
        (d : ℝ) + 1 := by
      rw [← Finset.sum_add_distrib]
      have h1 : ∀ j : Fin (d + 1),
          (if k ≤ (j : ℕ) then (1 : ℝ) else 0) + (if (j : ℕ) < k then (1 : ℝ) else 0) = 1 := by
        intro j
        by_cases hkj : k ≤ (j : ℕ)
        · simp [hkj, not_lt.mpr hkj]
        · simp [hkj, not_le.mp hkj]
      simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
        Nat.cast_add, Nat.cast_one]
    have hlt_sum :
        (∑ j : Fin (d + 1), (if (j : ℕ) < k then (1 : ℝ) else 0)) = (k : ℝ) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Fin.card_filter_val_lt,
        Nat.min_eq_right hk, mul_one]
    linarith
  have hu_apply : ∀ j : Fin (d + 1),
      (u : EuclideanSpace ℝ (Fin (d + 1))) (σ j) =
        (if k ≤ (j : ℕ) then (1 : ℝ) else 0) - ((d : ℝ) + 1 - k) / (d + 1) := by
    intro j
    change (meanCenterProj d uVec : EuclideanSpace ℝ (Fin (d + 1))) (σ j) = _
    rw [coe_meanCenterProj_apply]
    simp_rw [huVec_apply, hm_sum]
    simp [m]
  have hinner :
      ⟪z, u⟫ = ∑ j : Fin (d + 1), (if k ≤ (j : ℕ) then y j else 0) := by
    change ⟪(z : EuclideanSpace ℝ (Fin (d + 1))), (u : EuclideanSpace ℝ (Fin (d + 1)))⟫ = _
    rw [PiLp.inner_apply]
    have hcomp_in :
        (∑ j : Fin (d + 1),
          inner ℝ ((z : EuclideanSpace ℝ (Fin (d + 1))) (σ j))
            ((u : EuclideanSpace ℝ (Fin (d + 1))) (σ j))) =
        ∑ i : Fin (d + 1),
          inner ℝ ((z : EuclideanSpace ℝ (Fin (d + 1))) i)
            ((u : EuclideanSpace ℝ (Fin (d + 1))) i) :=
      Equiv.sum_comp σ fun i : Fin (d + 1) ↦
        inner ℝ ((z : EuclideanSpace ℝ (Fin (d + 1))) i)
          ((u : EuclideanSpace ℝ (Fin (d + 1))) i)
    rw [← hcomp_in]
    have hy_def : ∀ j : Fin (d + 1),
        (z : EuclideanSpace ℝ (Fin (d + 1))) (σ j) = y j := fun _ ↦ rfl
    simp_rw [RCLike.inner_apply, conj_trivial, hu_apply, hy_def]
    have hterm : ∀ j : Fin (d + 1),
        ((if k ≤ (j : ℕ) then (1 : ℝ) else 0) - ((d : ℝ) + 1 - k) / (d + 1)) * y j =
          (if k ≤ (j : ℕ) then y j else 0) - (((d : ℝ) + 1 - k) / (d + 1)) * y j := by
      intro j
      split_ifs <;> ring
    have hsum_y : ∑ j : Fin (d + 1), y j = 0 := by
      rw [Equiv.sum_comp σ fun i : Fin (d + 1) ↦ (z : EuclideanSpace ℝ (Fin (d + 1))) i,
        sum_coe_zeroSumHyperplane]
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_y, mul_zero, sub_zero]
  have hnorm_sq :
      ‖u‖ ^ 2 = (k : ℝ) * ((d : ℝ) + 1 - k) / (d + 1) := by
    change ‖meanCenterProj d uVec‖ ^ 2 = _
    rw [norm_sq_meanCenterProj]
    have hnorm_uVec : ‖uVec‖ ^ 2 = (d : ℝ) + 1 - k := by
      rw [EuclideanSpace.real_norm_sq_eq]
      have hsq_m : ∀ i : Fin (d + 1), uVec i ^ 2 = (m i : ℝ) := by
        intro i
        rw [huVec_apply]
        dsimp only [m]
        split_ifs <;> norm_num
      simp_rw [hsq_m, hm_sum]
    have hsum_uVec : ∑ j : Fin (d + 1), uVec j = (d : ℝ) + 1 - k := by
      simp_rw [huVec_apply, hm_sum]
    rw [hnorm_uVec, hsum_uVec]
    have hd1 : (d : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring
  have hdist_le : ‖z‖ ≤ ‖z - u‖ := (ZLattice.mem_voronoiCell_iff.1 hz) u hu_mem
  have hinner_le : ⟪z, u⟫ ≤ ‖u‖ ^ 2 / 2 := by
    have hsq : ‖z‖ ^ 2 ≤ ‖z - u‖ ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 hdist_le
    rw [norm_sub_sq_real] at hsq
    linarith
  have htail :
      (∑ j : Fin (d + 1),
        (if k ≤ (j : ℕ) then y j - (2 * (j : ℝ) - d) / (2 * (d + 1)) else 0)) =
      ⟪z, u⟫ - ‖u‖ ^ 2 / 2 := by
    have hsplit : ∀ j : Fin (d + 1),
        (if k ≤ (j : ℕ) then y j - (2 * (j : ℝ) - d) / (2 * (d + 1)) else 0) =
          (if k ≤ (j : ℕ) then y j else 0) -
          (if k ≤ (j : ℕ) then (2 * (j : ℝ) - d) else 0) / (2 * (d + 1)) := by
      intro j
      split_ifs <;> ring
    simp_rw [hsplit, Finset.sum_sub_distrib, ← Finset.sum_div, sum_ge_two_mul_sub d k hk,
      hinner, hnorm_sq]
    have hd1 : (d : ℝ) + 1 ≠ 0 := by positivity
    field_simp
  linarith

private theorem voronoiCell_norm_sq_le_and_eq_iff (d : ℕ) {z : zeroSumHyperplane d}
    (hz : z ∈ ZLattice.voronoiCell (permutohedralLattice d)) :
    ‖z‖ ^ 2 ≤ (d : ℝ) * (d + 2) / (12 * (d + 1)) ∧
      (‖z‖ ^ 2 = (d : ℝ) * (d + 2) / (12 * (d + 1)) ↔
        ∃ σ : Equiv.Perm (Fin (d + 1)),
          ∀ i : Fin (d + 1),
            (z : EuclideanSpace ℝ (Fin (d + 1))) i =
              (2 * ((σ i : ℕ) : ℝ) - d) / (2 * (d + 1))) := by
  let zFun : Fin (d + 1) → ℝ := fun i ↦ (z : EuclideanSpace ℝ (Fin (d + 1))) i
  let σ : Equiv.Perm (Fin (d + 1)) := Tuple.sort zFun
  have hmono : Monotone (zFun ∘ σ) := Tuple.monotone_sort zFun
  let y : Fin (d + 1) → ℝ := fun j ↦ zFun (σ j)
  let v : Fin (d + 1) → ℝ := fun j ↦ (2 * (j : ℝ) - d) / (2 * (d + 1))
  let a : Fin (d + 1) → ℝ := fun j ↦ y j - v j
  let b : Fin (d + 1) → ℝ := fun j ↦ y j + v j
  let W : ℕ → ℝ := fun k ↦ ∑ j : Fin (d + 1), (if k ≤ (j : ℕ) then a j else 0)
  have hW0 : W 0 = 0 := by
    have hsum_y : ∑ j : Fin (d + 1), y j = 0 := by
      rw [Equiv.sum_comp σ zFun]
      exact sum_coe_zeroSumHyperplane z
    have hsum_v : ∑ j : Fin (d + 1), v j = 0 := by
      simp_rw [v, ← Finset.sum_div, sum_two_mul_sub_eq_zero, zero_div]
    simp only [W, zero_le, ite_true, a, Finset.sum_sub_distrib, hsum_y, hsum_v, sub_zero]
  have hWd1 : W (d + 1) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    exact ite_eq_right (Nat.not_le.mpr j.isLt)
  have hW_diff : ∀ j : Fin (d + 1), W (j : ℕ) - W ((j : ℕ) + 1) = a j := by
    intro j
    simp only [W, ← Finset.sum_sub_distrib]
    have hterm : ∀ r : Fin (d + 1),
        (if (j : ℕ) ≤ (r : ℕ) then a r else 0) -
          (if (j : ℕ) + 1 ≤ (r : ℕ) then a r else 0) =
        if r = j then a r else 0 := by
      intro r
      rcases eq_or_ne r j with rfl | hrj
      · simp
      · have hrj' : (r : ℕ) ≠ (j : ℕ) := fun h ↦ hrj (Fin.ext h)
        by_cases hjr : (j : ℕ) ≤ (r : ℕ)
        · have hjr1 : (j : ℕ) + 1 ≤ (r : ℕ) := by omega
          simp [hrj, hjr, hjr1]
        · have hjr1 : ¬ ((j : ℕ) + 1 ≤ (r : ℕ)) := by omega
          simp [hrj, hjr, hjr1]
    simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hnorm_z : ‖z‖ ^ 2 = ∑ j : Fin (d + 1), y j ^ 2 := by
    change ‖(z : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ 2 = _
    rw [EuclideanSpace.real_norm_sq_eq]
    exact (Equiv.sum_comp σ fun i : Fin (d + 1) ↦ zFun i ^ 2).symm
  have hnorm_v : (d : ℝ) * (d + 2) / (12 * (d + 1)) = ∑ j : Fin (d + 1), v j ^ 2 := by
    have hv_sq : ∀ j : Fin (d + 1), v j ^ 2 = (2 * (j : ℝ) - d) ^ 2 / (2 * ((d : ℝ) + 1)) ^ 2 :=
      fun j ↦ div_pow _ _ 2
    simp_rw [hv_sq, ← Finset.sum_div, sum_two_mul_sub_sq]
    have hd1 : (d : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring
  have habel :
      ‖z‖ ^ 2 - (d : ℝ) * (d + 2) / (12 * (d + 1)) =
        ∑ k : Fin d, W ((k : ℕ) + 1) * ((y k.succ - y k.castSucc) + 1 / ((d : ℝ) + 1)) := by
    rw [hnorm_z, hnorm_v, ← Finset.sum_sub_distrib]
    have hprod : ∀ j : Fin (d + 1), y j ^ 2 - v j ^ 2 = (W (j : ℕ) - W ((j : ℕ) + 1)) * b j := by
      intro j
      rw [hW_diff j]
      dsimp only [a, b]
      ring
    simp_rw [hprod, sub_mul, Finset.sum_sub_distrib]
    have hsum1 :
        (∑ j : Fin (d + 1), W (j : ℕ) * b j) =
          ∑ k : Fin d, W ((k : ℕ) + 1) * b k.succ := by
      rw [Fin.sum_univ_succ]
      simp [hW0]
    have hsum2 :
        (∑ j : Fin (d + 1), W ((j : ℕ) + 1) * b j) =
          ∑ k : Fin d, W ((k : ℕ) + 1) * b k.castSucc := by
      rw [Fin.sum_univ_castSucc]
      simp [hWd1]
    rw [hsum1, hsum2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hb_diff : b k.succ - b k.castSucc = (y k.succ - y k.castSucc) + 1 / ((d : ℝ) + 1) := by
      dsimp only [b, v]
      simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
      have hd1 : (d : ℝ) + 1 ≠ 0 := by positivity
      field_simp
      ring
    rw [← mul_sub, hb_diff]
  have hW_nonpos : ∀ k : Fin d, W ((k : ℕ) + 1) ≤ 0 := fun k ↦
    voronoiCell_tail_sum_nonpos d hz σ ((k : ℕ) + 1) (Nat.succ_le_succ k.isLt.le)
  have hgap_pos : ∀ k : Fin d, 0 < (y k.succ - y k.castSucc) + 1 / ((d : ℝ) + 1) := by
    intro k
    have hle : y k.castSucc ≤ y k.succ := hmono (Fin.castSucc_le_succ k)
    have hinv : (0 : ℝ) < 1 / ((d : ℝ) + 1) := by positivity
    linarith
  have hterm_nonpos : ∀ k : Fin d,
      W ((k : ℕ) + 1) * ((y k.succ - y k.castSucc) + 1 / ((d : ℝ) + 1)) ≤ 0 := fun k ↦
    mul_nonpos_of_nonpos_of_nonneg (hW_nonpos k) (hgap_pos k).le
  have hle_bound : ‖z‖ ^ 2 ≤ (d : ℝ) * (d + 2) / (12 * (d + 1)) := by
    have hsum_nonpos :
        ∑ k : Fin d, W ((k : ℕ) + 1) * ((y k.succ - y k.castSucc) + 1 / ((d : ℝ) + 1)) ≤ 0 :=
      Finset.sum_nonpos fun k _ ↦ hterm_nonpos k
    linarith
  refine ⟨hle_bound, ?_⟩
  constructor
  · intro heq
    have hsum_zero :
        ∑ k : Fin d, (-W ((k : ℕ) + 1)) * ((y k.succ - y k.castSucc) + 1 / ((d : ℝ) + 1)) = 0 := by
      have hneg :
          (∑ k : Fin d, (-W ((k : ℕ) + 1)) * ((y k.succ - y k.castSucc) + 1 / ((d : ℝ) + 1))) =
            -(∑ k : Fin d, W ((k : ℕ) + 1) * ((y k.succ - y k.castSucc) + 1 / ((d : ℝ) + 1))) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      linarith
    have hW_zero : ∀ k : Fin d, W ((k : ℕ) + 1) = 0 := by
      intro k
      have hk_prod := (Finset.sum_eq_zero_iff_of_nonneg fun r _ ↦
        mul_nonneg (neg_nonneg.mpr (hW_nonpos r)) (hgap_pos r).le).1 hsum_zero k
        (Finset.mem_univ k)
      rcases mul_eq_zero.1 hk_prod with hW | hgap
      · linarith
      · linarith [hgap_pos k]
    have hW_all : ∀ m : ℕ, m ≤ d + 1 → W m = 0 := by
      intro m hm
      rcases eq_or_lt_of_le hm with rfl | hm_lt
      · exact hWd1
      · cases m with
        | zero => exact hW0
        | succ k => exact hW_zero ⟨k, Nat.succ_lt_succ_iff.1 hm_lt⟩
    have ha_zero : ∀ j : Fin (d + 1), a j = 0 := by
      intro j
      rw [← hW_diff j, hW_all (j : ℕ) j.isLt.le, hW_all ((j : ℕ) + 1) j.isLt, sub_zero]
    refine ⟨σ.symm, fun i ↦ ?_⟩
    have ha_i := ha_zero (σ.symm i)
    have hsub : y (σ.symm i) - v (σ.symm i) = 0 := ha_i
    have hy_i : y (σ.symm i) = zFun i := by simp [y]
    rw [hy_i, sub_eq_zero] at hsub
    exact hsub
  · rintro ⟨τ, hτ⟩
    change ‖(z : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ 2 = _
    rw [EuclideanSpace.real_norm_sq_eq]
    have hterm : ∀ i : Fin (d + 1),
        ((z : EuclideanSpace ℝ (Fin (d + 1))) i) ^ 2 =
          (2 * ((τ i : ℕ) : ℝ) - d) ^ 2 / (2 * ((d : ℝ) + 1)) ^ 2 := fun i ↦ by
      rw [hτ i, div_pow]
    simp_rw [hterm, ← Finset.sum_div,
      Equiv.sum_comp τ fun j : Fin (d + 1) ↦ (2 * (j : ℝ) - d) ^ 2, sum_two_mul_sub_sq]
    have hd1 : (d : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring

/-- Upper bound on the squared distance from any `x : zeroSumHyperplane d` to
`Euclidean.permutohedralLattice d`: `permutohedralLatticeDist d x ^ 2 ≤ d(d + 2) / (12(d + 1))`. -/
theorem permutohedralLatticeDist_sq_le (d : ℕ) (x : zeroSumHyperplane d) :
    permutohedralLatticeDist d x ^ 2 ≤ (d : ℝ) * (d + 2) / (12 * (d + 1)) := by
  obtain ⟨y₀, hy₀⟩ := exists_mem_permutohedralLattice_norm_sub_eq d x
  let z : zeroSumHyperplane d := x - (y₀ : zeroSumHyperplane d)
  have hdist_z : permutohedralLatticeDist d z = ‖z‖ :=
    (permutohedralLatticeDist_sub_mem d x y₀.property).trans hy₀.symm
  have hz_vor : z ∈ ZLattice.voronoiCell (permutohedralLattice d) :=
    (mem_voronoiCell_permutohedralLattice_iff_norm_eq_dist d z).2 hdist_z.symm
  rw [← hy₀]
  exact (voronoiCell_norm_sq_le_and_eq_iff d hz_vor).1

/-- Upper bound on the distance from any `x : zeroSumHyperplane d` to
`Euclidean.permutohedralLattice d`:
`permutohedralLatticeDist d x ≤ √(d(d + 2) / (12(d + 1)))`. -/
theorem permutohedralLatticeDist_le (d : ℕ) (x : zeroSumHyperplane d) :
    permutohedralLatticeDist d x ≤ Real.sqrt ((d : ℝ) * (d + 2) / (12 * (d + 1))) := by
  calc permutohedralLatticeDist d x
      = Real.sqrt (permutohedralLatticeDist d x ^ 2) :=
        (Real.sqrt_sq (permutohedralLatticeDist_nonneg d x)).symm
    _ ≤ Real.sqrt ((d : ℝ) * (d + 2) / (12 * (d + 1))) :=
        Real.sqrt_le_sqrt (permutohedralLatticeDist_sq_le d x)

/-- Characterization of maximizers of squared nearest-point distance to
`Euclidean.permutohedralLattice d`: `permutohedralLatticeDist d x ^ 2 = d(d + 2) / (12(d + 1))`
if and only if `x` is uniformly distributed modulo `1`. -/
theorem permutohedralLatticeDist_sq_eq_iff (d : ℕ) (x : zeroSumHyperplane d) :
    permutohedralLatticeDist d x ^ 2 = (d : ℝ) * (d + 2) / (12 * (d + 1)) ↔
      IsUniformModOne (x : EuclideanSpace ℝ (Fin (d + 1))) := by
  constructor
  · intro heq
    obtain ⟨y₀, hy₀⟩ := exists_mem_permutohedralLattice_norm_sub_eq d x
    let z : zeroSumHyperplane d := x - (y₀ : zeroSumHyperplane d)
    have hdist_z : permutohedralLatticeDist d z = ‖z‖ :=
      (permutohedralLatticeDist_sub_mem d x y₀.property).trans hy₀.symm
    have hz_vor : z ∈ ZLattice.voronoiCell (permutohedralLattice d) :=
      (mem_voronoiCell_permutohedralLattice_iff_norm_eq_dist d z).2 hdist_z.symm
    have hz_sq : ‖z‖ ^ 2 = (d : ℝ) * (d + 2) / (12 * (d + 1)) := by
      simpa only [z, hy₀] using heq
    obtain ⟨σ, hσ⟩ := (voronoiCell_norm_sq_le_and_eq_iff d hz_vor).2.1 hz_sq
    exact (isUniformModOne_zeroSumHyperplane_iff x).2 ⟨y₀, σ, hσ⟩
  · intro hx
    obtain ⟨y, σ, hxy⟩ := (isUniformModOne_zeroSumHyperplane_iff x).1 hx
    obtain ⟨v, hv_vor, hv_eq⟩ := permutedVertex_mem_voronoiCell d σ
    have hzv : x - (y : zeroSumHyperplane d) = v := by
      ext i
      rw [Submodule.coe_sub, PiLp.sub_apply, hxy i, hv_eq i]
    have hdist_v : permutohedralLatticeDist d v = ‖v‖ :=
      ((mem_voronoiCell_permutohedralLattice_iff_norm_eq_dist d v).1 hv_vor).symm
    have hdist_x : permutohedralLatticeDist d x = ‖v‖ := by
      rw [← permutohedralLatticeDist_sub_mem d x y.property, hzv, hdist_v]
    rw [hdist_x, ← hzv]
    change ‖(x - (y : zeroSumHyperplane d) : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ 2 = _
    rw [EuclideanSpace.real_norm_sq_eq]
    have hterm : ∀ i : Fin (d + 1),
        ((x - (y : zeroSumHyperplane d) : EuclideanSpace ℝ (Fin (d + 1))) i) ^ 2 =
          (2 * ((σ i : ℕ) : ℝ) - d) ^ 2 / (2 * ((d : ℝ) + 1)) ^ 2 := fun i ↦ by
      rw [PiLp.sub_apply, hxy i, div_pow]
    simp_rw [hterm, ← Finset.sum_div,
      Equiv.sum_comp σ fun j : Fin (d + 1) ↦ (2 * (j : ℝ) - d) ^ 2, sum_two_mul_sub_sq]
    have hd1 : (d : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring

/-- Characterization of deep holes of `Euclidean.permutohedralLattice d`:
`permutohedralLatticeDist d x = √(d(d + 2) / (12(d + 1)))` if and only if `x` is uniformly
distributed modulo `1`. -/
theorem permutohedralLatticeDist_eq_iff (d : ℕ) (x : zeroSumHyperplane d) :
    permutohedralLatticeDist d x = Real.sqrt ((d : ℝ) * (d + 2) / (12 * (d + 1))) ↔
      IsUniformModOne (x : EuclideanSpace ℝ (Fin (d + 1))) := by
  have hR : (0 : ℝ) ≤ (d : ℝ) * (d + 2) / (12 * (d + 1)) := by positivity
  have hsq_iff :
      permutohedralLatticeDist d x = Real.sqrt ((d : ℝ) * (d + 2) / (12 * (d + 1))) ↔
        permutohedralLatticeDist d x ^ 2 = (d : ℝ) * (d + 2) / (12 * (d + 1)) := by
    constructor
    · intro h
      rw [h, Real.sq_sqrt hR]
    · intro h
      rw [← Real.sqrt_sq (permutohedralLatticeDist_nonneg d x), h]
  exact hsq_iff.trans (permutohedralLatticeDist_sq_eq_iff d x)

/-- Exact Euclidean covering radius of `Euclidean.permutohedralLattice d` (`A*_d`):
`ZLattice.coveringRadius (permutohedralLattice d) (ConvexBody.closedBall 0 zero_le_one)` equals
`√(d(d + 2) / (12(d + 1)))`. -/
theorem coveringRadius_permutohedralLattice (d : ℕ) :
    ZLattice.coveringRadius (permutohedralLattice d)
      (ConvexBody.closedBall 0 1 zero_le_one) =
      Real.sqrt ((d : ℝ) * (d + 2) / (12 * (d + 1))) := by
  let B₁ : ConvexBody (zeroSumHyperplane d) := ConvexBody.closedBall 0 1 zero_le_one
  refine le_antisymm ?_ ?_
  · obtain ⟨z, hz_vor, hz_norm⟩ :=
      ZLattice.exists_mem_voronoiCell_norm_eq_coveringRadius (permutohedralLattice d)
    have hdist : ‖z‖ = permutohedralLatticeDist d z :=
      (mem_voronoiCell_permutohedralLattice_iff_norm_eq_dist d z).1 hz_vor
    exact hz_norm.symm.trans_le (hdist.symm ▸ permutohedralLatticeDist_le d z)
  · obtain ⟨v, hv_vor, hv_eq⟩ := permutedVertex_mem_voronoiCell d (Equiv.refl (Fin (d + 1)))
    have hv_ball :
        v ∈ Metric.closedBall (0 : zeroSumHyperplane d)
          (ZLattice.coveringRadius (permutohedralLattice d) B₁) :=
      ZLattice.voronoiCell_subset_closedBall_coveringRadius (permutohedralLattice d) hv_vor
    rw [Metric.mem_closedBall, dist_zero_right] at hv_ball
    have hv_norm : ‖v‖ = Real.sqrt ((d : ℝ) * (d + 2) / (12 * (d + 1))) := by
      have hv_can : v = canonicalPermutohedralVertex d := by
        ext i
        rw [hv_eq i, coe_canonicalPermutohedralVertex_apply]
        rfl
      rw [hv_can, ← Real.sqrt_sq (norm_nonneg _), norm_sq_canonicalPermutohedralVertex]
    exact hv_norm.symm.trans_le hv_ball

end CoveringRadius

end Euclidean

end
