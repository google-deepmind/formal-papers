/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.MatrixTree.DirectedForest
public import PaperLib.LinearAlgebra.Matrix.GroupInverse
public import PaperLib.Probability.MarkovProcess.MatrixUniformization

import Mathlib.Topology.Order.Basic

/-!
# Group Invertibility and Chebotarev–Agaev Forest Representation of Directed Laplacians

Establishes group invertibility (`IsGroupInvertible`, `drazinIndex ≤ 1`), resolvent expansions and
large-parameter asymptotics, and the Chebotarev–Agaev graphical forest representation of the group
inverse (`drazinInverse`) of a weighted outgoing Laplacian `G.outLaplacianMatrix w` of a finite
directed multigraph under standard Lean axioms.

## Main declarations

- `Matrix.isDrazinInverseOf_neg_iff`, `Matrix.isGroupInvertible_neg_iff`,
  `Matrix.drazinIndex_neg`, `Matrix.drazinInverse_neg`: negation symmetries of Drazin and group
  inverses of square matrices over rings.
- `DirectedMultigraph.inForestWeightSumInt`, `DirectedMultigraph.rootedInForestWeightSumInt`:
  integer-indexed forest weight enumerators vanishing on negative indices.
- `DirectedMultigraph.isMarkovGenerator_neg_outLaplacianMatrix`,
  `DirectedMultigraph.isGroupInvertible_outLaplacianMatrix`,
  `DirectedMultigraph.drazinIndex_outLaplacianMatrix_le_one`: Markov generator bridge and universal
  group invertibility of nonnegative-weighted outgoing Laplacians.
- `DirectedMultigraph.inv_one_add_smul_outLaplacianMatrix_sub_proj`,
  `DirectedMultigraph.tendsto_inv_one_add_smul_outLaplacianMatrix_atTop`,
  `DirectedMultigraph.tendsto_smul_inv_one_add_smul_outLaplacianMatrix_sub_atTop`: exact resolvent
  decomposition and asymptotic limits as `α → +∞`.
- `DirectedMultigraph.one_sub_outLaplacianMatrix_mul_drazinInverse_apply`,
  `DirectedMultigraph.drazinInverse_outLaplacianMatrix_apply_int`,
  `DirectedMultigraph.drazinInverse_outLaplacianMatrix_apply`,
  `DirectedMultigraph.drazinInverse_outLaplacianMatrix_apply_of_inForestDim_eq_one`,
  `DirectedMultigraph.drazinInverse_outLaplacianMatrix_diag_sub_apply_of_inForestDim_eq_one`:
  Chebotarev–Agaev forest formulas for the spectral projector at zero and the group inverse.

## References

* Faezeh Khodabandehlou, Christian Maes, Karel Netočný, *On the Poisson equation for
  nonreversible Markov jump processes*, arXiv:2310.19219 (2023) (source licensed under CC BY
  4.0).
-/

public section

open scoped BigOperators Matrix

/-! ### Negation Symmetries of Matrix Drazin and Group Inverses -/

namespace Matrix

section NegDrazin

variable {n R : Type*} [Fintype n] [DecidableEq n] [Ring R]

private theorem isDrazinInverseOf_neg_ring {A : Type*} [Ring A] {a x : A} {k : ℕ}
    (h : IsDrazinInverseOf a x k) : IsDrazinInverseOf (-a) (-x) k := by
  rw [isDrazinInverseOf_iff_pow_succ_mul] at h ⊢
  rcases h with ⟨hc, hxax, hpow⟩
  refine ⟨hc.neg_left.neg_right, ?_, ?_⟩
  · rw [neg_mul_neg, mul_neg, hxax]
  · have hneg_pow : ∀ m : ℕ, (-a) ^ m = (-1 : A) ^ m * a ^ m := fun m ↦ by
      rw [neg_eq_neg_one_mul a, (Commute.neg_one_left a).mul_pow]
    rw [pow_succ (-a) k, mul_assoc, neg_mul_neg, hneg_pow k, mul_assoc, ← mul_assoc (a ^ k),
      ← pow_succ a k, hpow]

/-- Over any ring `R`, `-X` is a Drazin inverse of `-M` of index bound `k` if and only if `X` is a
Drazin inverse of `M` of index bound `k`. -/
theorem isDrazinInverseOf_neg_iff {M X : Matrix n n R} {k : ℕ} :
    IsDrazinInverseOf (-M) (-X) k ↔ IsDrazinInverseOf M X k :=
  ⟨fun h ↦ by simpa only [neg_neg] using isDrazinInverseOf_neg_ring h, isDrazinInverseOf_neg_ring⟩

/-- Negating a square matrix over a ring preserves Drazin invertibility. -/
@[simp, grind =]
theorem isDrazinInvertible_neg_iff {M : Matrix n n R} :
    IsDrazinInvertible (-M) ↔ IsDrazinInvertible M := by
  rw [isDrazinInvertible_iff, isDrazinInvertible_iff]
  exact ⟨fun ⟨X, k, h⟩ ↦ ⟨-X, k, isDrazinInverseOf_neg_iff.mp (by simpa only [neg_neg] using h)⟩,
    fun ⟨X, k, h⟩ ↦ ⟨-X, k, isDrazinInverseOf_neg_iff.mpr h⟩⟩

/-- Negating a square matrix over a ring preserves group invertibility. -/
@[simp, grind =]
theorem isGroupInvertible_neg_iff {M : Matrix n n R} :
    IsGroupInvertible (-M) ↔ IsGroupInvertible M := by
  rw [isGroupInvertible_iff, isGroupInvertible_iff]
  exact ⟨fun ⟨X, h⟩ ↦ ⟨-X, isDrazinInverseOf_neg_iff.mp (by simpa only [neg_neg] using h)⟩,
    fun ⟨X, h⟩ ↦ ⟨-X, isDrazinInverseOf_neg_iff.mpr h⟩⟩

/-- Negating a square matrix over a ring preserves its Drazin index. -/
@[simp, grind =]
theorem drazinIndex_neg (M : Matrix n n R) : drazinIndex (-M) = drazinIndex M := by
  by_cases hM : IsDrazinInvertible M
  · have hneg : IsDrazinInvertible (-M) := isDrazinInvertible_neg_iff.mpr hM
    refine le_antisymm ?_ ?_
    · obtain ⟨X, hX⟩ := hM.exists_isDrazinInverseOf_drazinIndex
      exact (isDrazinInverseOf_neg_iff.mpr hX).drazinIndex_le
    · obtain ⟨X, hX⟩ := hneg.exists_isDrazinInverseOf_drazinIndex
      have hX' : IsDrazinInverseOf M (-X) (drazinIndex (-M)) :=
        isDrazinInverseOf_neg_iff.mp (by simpa only [neg_neg] using hX)
      exact hX'.drazinIndex_le
  · have hneg : ¬ IsDrazinInvertible (-M) := mt isDrazinInvertible_neg_iff.mp hM
    rw [drazinIndex_eq_zero_of_not_isDrazinInvertible hM,
      drazinIndex_eq_zero_of_not_isDrazinInvertible hneg]

/-- Over any ring `R`, the Drazin inverse commutes with matrix negation:
`drazinInverse (-M) = -drazinInverse M`. -/
@[simp, grind =]
theorem drazinInverse_neg (M : Matrix n n R) : drazinInverse (-M) = -drazinInverse M := by
  by_cases hM : IsDrazinInvertible M
  · exact (isDrazinInverseOf_neg_iff.mpr hM.isDrazinInverseOf_drazinInverse).eq_drazinInverse.symm
  · have hneg : ¬ IsDrazinInvertible (-M) := mt isDrazinInvertible_neg_iff.mp hM
    rw [drazinInverse_eq_zero_of_not_isDrazinInvertible hM,
      drazinInverse_eq_zero_of_not_isDrazinInvertible hneg, neg_zero]

end NegDrazin

end Matrix

namespace DirectedMultigraph

/-! ### Integer-Indexed Spanning Converging Forest Weight Enumerators -/

section IntForestWeights

variable {V E R : Type*} [Fintype E] [CommRing R]

/-- Integer-indexed total spanning converging forest weight enumerator: equals
`G.inForestWeightSum w m.toNat` for `0 ≤ m` and `0` for `m < 0`. -/
noncomputable def inForestWeightSumInt (G : DirectedMultigraph V E) (w : E → R) (m : ℤ) : R :=
  if m < 0 then 0 else G.inForestWeightSum w m.toNat

theorem inForestWeightSumInt_def (G : DirectedMultigraph V E) (w : E → R) (m : ℤ) :
    G.inForestWeightSumInt w m = if m < 0 then 0 else G.inForestWeightSum w m.toNat := by rfl

@[simp, grind =]
theorem inForestWeightSumInt_natCast (G : DirectedMultigraph V E) (w : E → R) (m : ℕ) :
    G.inForestWeightSumInt w (m : ℤ) = G.inForestWeightSum w m := by
  rw [inForestWeightSumInt_def,
    ite_eq_right_iff.mpr fun h ↦ absurd h (Int.not_lt.mpr (Int.natCast_nonneg m)),
    Int.toNat_natCast]

@[simp, grind =]
theorem inForestWeightSumInt_zero (G : DirectedMultigraph V E) (w : E → R) :
    G.inForestWeightSumInt w 0 = 1 := by simpa using G.inForestWeightSumInt_natCast w 0

@[simp]
theorem inForestWeightSumInt_of_neg (G : DirectedMultigraph V E) (w : E → R) {m : ℤ}
    (hm : m < 0) : G.inForestWeightSumInt w m = 0 := by
  rw [inForestWeightSumInt_def, ite_eq_left_iff.mpr fun h ↦ absurd hm h]

theorem inForestWeightSumInt_of_nonneg (G : DirectedMultigraph V E) (w : E → R) {m : ℤ}
    (hm : 0 ≤ m) : G.inForestWeightSumInt w m = G.inForestWeightSum w m.toNat := by
  rw [inForestWeightSumInt_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hm)]

/-- Integer-indexed rooted spanning converging forest weight enumerator: equals
`G.rootedInForestWeightSum w m.toNat x y` for `0 ≤ m` and `0` for `m < 0`. -/
noncomputable def rootedInForestWeightSumInt (G : DirectedMultigraph V E) (w : E → R) (m : ℤ)
    (x y : V) : R :=
  if m < 0 then 0 else G.rootedInForestWeightSum w m.toNat x y

theorem rootedInForestWeightSumInt_def (G : DirectedMultigraph V E) (w : E → R) (m : ℤ)
    (x y : V) :
    G.rootedInForestWeightSumInt w m x y =
      if m < 0 then 0 else G.rootedInForestWeightSum w m.toNat x y := by rfl

@[simp, grind =]
theorem rootedInForestWeightSumInt_natCast (G : DirectedMultigraph V E) (w : E → R) (m : ℕ)
    (x y : V) :
    G.rootedInForestWeightSumInt w (m : ℤ) x y = G.rootedInForestWeightSum w m x y := by
  rw [rootedInForestWeightSumInt_def,
    ite_eq_right_iff.mpr fun h ↦ absurd h (Int.not_lt.mpr (Int.natCast_nonneg m)),
    Int.toNat_natCast]

@[simp, grind =]
theorem rootedInForestWeightSumInt_zero [DecidableEq V] (G : DirectedMultigraph V E) (w : E → R)
    (x y : V) :
    G.rootedInForestWeightSumInt w 0 x y = if x = y then 1 else 0 := by
  rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, G.rootedInForestWeightSumInt_natCast,
    G.rootedInForestWeightSum_zero]

@[simp]
theorem rootedInForestWeightSumInt_of_neg (G : DirectedMultigraph V E) (w : E → R) {m : ℤ}
    (hm : m < 0) (x y : V) : G.rootedInForestWeightSumInt w m x y = 0 := by
  rw [rootedInForestWeightSumInt_def, ite_eq_left_iff.mpr fun h ↦ absurd hm h]

theorem rootedInForestWeightSumInt_of_nonneg (G : DirectedMultigraph V E) (w : E → R) {m : ℤ}
    (hm : 0 ≤ m) (x y : V) :
    G.rootedInForestWeightSumInt w m x y = G.rootedInForestWeightSum w m.toNat x y := by
  rw [rootedInForestWeightSumInt_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hm)]

theorem sum_rootedInForestWeightSumInt [Fintype V] (G : DirectedMultigraph V E) (w : E → R)
    (m : ℤ) (x : V) :
    ∑ y : V, G.rootedInForestWeightSumInt w m x y = G.inForestWeightSumInt w m := by
  by_cases hm : m < 0
  · simp [hm]
  · have hnn : 0 ≤ m := not_lt.mp hm
    simp_rw [G.rootedInForestWeightSumInt_of_nonneg w hnn, G.inForestWeightSumInt_of_nonneg w hnn,
      G.sum_rootedInForestWeightSum]

end IntForestWeights

/-! ### Markov Generator Bridge and Group Invertibility of Directed Laplacians -/

section GroupInvertibility

variable {V E : Type*}

/-- For any finite directed multigraph `G` with nonnegative arc weights `w ≥ 0`, the negated
outgoing Laplacian `-G.outLaplacianMatrix w` is a continuous-time Markov generator (Metzler with
zero row sums). -/
theorem isMarkovGenerator_neg_outLaplacianMatrix [Fintype V] [Fintype E] [DecidableEq V]
    (G : DirectedMultigraph V E) {w : E → ℝ} (hw : ∀ e, 0 ≤ w e) :
    (-G.outLaplacianMatrix w).IsMarkovGenerator := by
  rw [Matrix.isMarkovGenerator_iff, Matrix.isMetzler_iff]
  refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · rw [Matrix.neg_apply, G.outLaplacianMatrix_apply,
      ite_eq_right_iff.mpr fun h ↦ absurd h hij, zero_sub, neg_neg]
    exact Finset.sum_nonneg fun e _ ↦ hw e
  · simp only [Matrix.neg_apply, Finset.sum_neg_distrib, G.sum_row_outLaplacianMatrix, neg_zero]

private theorem inv_one_add_smul_outLaplacianMatrix_le_one [Fintype V] [Fintype E] [DecidableEq V]
    (G : DirectedMultigraph V E) {w : E → ℝ} {α : ℝ} (hα : 0 ≤ α) (hw : ∀ e, 0 ≤ w e)
    (x y : V) :
    (1 + α • G.outLaplacianMatrix w)⁻¹ x y ≤ 1 := by
  rw [← G.sum_inv_one_add_smul_outLaplacianMatrix hα hw x]
  exact Finset.single_le_sum
    (fun z _ ↦ G.inv_one_add_smul_outLaplacianMatrix_nonneg hα hw x z) (Finset.mem_univ y)

private theorem abs_inv_one_add_smul_outLaplacianMatrix_le_one
    [Fintype V] [Fintype E] [DecidableEq V]
    (G : DirectedMultigraph V E) {w : E → ℝ} {α : ℝ} (hα : 0 ≤ α) (hw : ∀ e, 0 ≤ w e)
    (x y : V) :
    |(1 + α • G.outLaplacianMatrix w)⁻¹ x y| ≤ 1 := by
  rw [abs_of_nonneg (G.inv_one_add_smul_outLaplacianMatrix_nonneg hα hw x y)]
  exact G.inv_one_add_smul_outLaplacianMatrix_le_one hα hw x y

private theorem mulVec_eq_zero_of_sq_mulVec_eq_zero [Fintype V] [Fintype E] [DecidableEq V]
    (G : DirectedMultigraph V E) {w : E → ℝ} (hw : ∀ e, 0 ≤ w e) {u : V → ℝ}
    (hu : (G.outLaplacianMatrix w * G.outLaplacianMatrix w) *ᵥ u = 0) :
    G.outLaplacianMatrix w *ᵥ u = 0 := by
  let M := G.outLaplacianMatrix w
  let v := M *ᵥ u
  have hMv : M *ᵥ v = 0 := by
    dsimp only [v]
    rw [Matrix.mulVec_mulVec]
    exact hu
  have hres : ∀ {α : ℝ}, 0 ≤ α → (1 + α • M)⁻¹ *ᵥ u = u - α • v := fun {α} hα ↦ by
    have hmul : (1 + α • M) *ᵥ (u - α • v) = u := by
      rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.mulVec_sub,
        Matrix.mulVec_smul, hMv, smul_zero, sub_zero]
      dsimp only [v]
      abel
    have hdet : IsUnit (1 + α • M).det :=
      isUnit_iff_ne_zero.mpr (G.det_one_add_smul_outLaplacianMatrix_pos hα hw).ne'
    calc (1 + α • M)⁻¹ *ᵥ u
        = (1 + α • M)⁻¹ *ᵥ ((1 + α • M) *ᵥ (u - α • v)) := by rw [hmul]
      _ = ((1 + α • M)⁻¹ * (1 + α • M)) *ᵥ (u - α • v) := by rw [Matrix.mulVec_mulVec]
      _ = u - α • v := by rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  have hbound : ∀ {α : ℝ}, 0 ≤ α → ∀ i : V, |u i - α * v i| ≤ ∑ j : V, |u j| :=
      fun {α} hα i ↦ by
    have hi := congrFun (hres hα) i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi
    rw [← hi, Matrix.mulVec, dotProduct]
    calc |∑ j : V, (1 + α • M)⁻¹ i j * u j|
        ≤ ∑ j : V, |(1 + α • M)⁻¹ i j * u j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : V, |(1 + α • M)⁻¹ i j| * |u j| := by simp_rw [abs_mul]
      _ ≤ ∑ j : V, 1 * |u j| := Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_right
            (G.abs_inv_one_add_smul_outLaplacianMatrix_le_one hα hw i j) (abs_nonneg _)
      _ = ∑ j : V, |u j| := by simp only [one_mul]
  ext i
  change v i = 0
  by_contra hvi
  have hvpos : 0 < |v i| := abs_pos.mpr hvi
  let B : ℝ := |u i| + ∑ j : V, |u j|
  have hB : 0 ≤ B := add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  let α : ℝ := (B + 1) / |v i|
  have hα : 0 ≤ α := div_nonneg (by linarith) hvpos.le
  have h1 : |α * v i| - |u i| ≤ |u i - α * v i| := by
    rw [abs_sub_comm]
    exact abs_sub_abs_le_abs_sub (α * v i) (u i)
  have h2 : |α * v i| = B + 1 := by
    rw [abs_mul, abs_of_nonneg hα]
    exact div_mul_cancel₀ (B + 1) hvpos.ne'
  have h3 := hbound hα i
  linarith

/-- Every finite directed multigraph with nonnegative arc weights `w ≥ 0` has a group-invertible
outgoing Laplacian `G.outLaplacianMatrix w` (zero is a semisimple eigenvalue). -/
theorem isGroupInvertible_outLaplacianMatrix [Fintype V] [Fintype E] [DecidableEq V]
    (G : DirectedMultigraph V E) {w : E → ℝ} (hw : ∀ e, 0 ≤ w e) :
    IsGroupInvertible (G.outLaplacianMatrix w) := by
  let M := G.outLaplacianMatrix w
  rw [Matrix.isGroupInvertible_iff_rank_eq_rank_sq]
  have hker : LinearMap.ker (M * M).mulVecLin = LinearMap.ker M.mulVecLin := by
    ext u
    simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    refine ⟨G.mulVec_eq_zero_of_sq_mulVec_eq_zero hw, fun hu ↦ ?_⟩
    rw [← Matrix.mulVec_mulVec, hu, Matrix.mulVec_zero]
  have hrn1 := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  have hrn2 := LinearMap.finrank_range_add_finrank_ker (M * M).mulVecLin
  rw [hker] at hrn2
  rw [← Matrix.finrank_range_mulVecLin M, ← Matrix.finrank_range_mulVecLin (M * M)]
  omega

/-- The Drazin index of any nonnegative-weighted outgoing Laplacian is at most `1`. -/
theorem drazinIndex_outLaplacianMatrix_le_one [Fintype V] [Fintype E] [DecidableEq V]
    (G : DirectedMultigraph V E) {w : E → ℝ} (hw : ∀ e, 0 ≤ w e) :
    drazinIndex (G.outLaplacianMatrix w) ≤ 1 := by
  obtain ⟨X, hX⟩ := isGroupInvertible_iff.mp (G.isGroupInvertible_outLaplacianMatrix hw)
  exact hX.drazinIndex_le

/-- The negated outgoing Laplacian `-G.outLaplacianMatrix w` of any finite nonnegative-weighted
directed multigraph is group invertible. -/
theorem isGroupInvertible_neg_outLaplacianMatrix [Fintype V] [Fintype E] [DecidableEq V]
    (G : DirectedMultigraph V E) {w : E → ℝ} (hw : ∀ e, 0 ≤ w e) :
    IsGroupInvertible (-G.outLaplacianMatrix w) :=
  Matrix.isGroupInvertible_neg_iff.mpr (G.isGroupInvertible_outLaplacianMatrix hw)

/-- The Drazin index of `-G.outLaplacianMatrix w` is at most `1` whenever `w ≥ 0`. -/
theorem drazinIndex_neg_outLaplacianMatrix_le_one [Fintype V] [Fintype E] [DecidableEq V]
    (G : DirectedMultigraph V E) {w : E → ℝ} (hw : ∀ e, 0 ≤ w e) :
    drazinIndex (-G.outLaplacianMatrix w) ≤ 1 := by
  rw [Matrix.drazinIndex_neg]
  exact G.drazinIndex_outLaplacianMatrix_le_one hw

/-- Over any commutative ring `R`, the Drazin inverse of `-G.outLaplacianMatrix w` is the negation
of `drazinInverse (G.outLaplacianMatrix w)`. -/
theorem drazinInverse_neg_outLaplacianMatrix {R : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    [CommRing R] (G : DirectedMultigraph V E) (w : E → R) :
    drazinInverse (-G.outLaplacianMatrix w) = -drazinInverse (G.outLaplacianMatrix w) :=
  Matrix.drazinInverse_neg (G.outLaplacianMatrix w)

end GroupInvertibility

/-! ### Resolvent Expansion and Large-Parameter Asymptotics -/

private theorem tendsto_sum_finset {ι α : Type*} (s : Finset ι) {l : Filter α}
    {f : ι → α → ℝ} {g : ι → ℝ}
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) l (nhds (g i))) :
    Filter.Tendsto (fun a ↦ ∑ i ∈ s, f i a) l (nhds (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (tendsto_const_nhds (x := (0 : ℝ)))
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

section ResolventAsymptotics

variable {V E : Type*}

private theorem outLaplacianMatrix_mul_proj_eq_zero [Fintype V] [Fintype E] [DecidableEq V]
    (G : DirectedMultigraph V E) {w : E → ℝ} (hw : ∀ e, 0 ≤ w e) :
    G.outLaplacianMatrix w *
        (1 - G.outLaplacianMatrix w * drazinInverse (G.outLaplacianMatrix w)) = 0 := by
  have hD :=
    Matrix.IsGroupInvertible.isDrazinInverseOf_drazinInverse
      (G.isGroupInvertible_outLaplacianMatrix hw)
  rcases Matrix.isDrazinInverseOf_one_iff_mul_and_comm.mp hD with ⟨hLXL, _, hcomm⟩
  rw [mul_sub, Matrix.mul_one, hcomm, ← Matrix.mul_assoc, hLXL, sub_self]

private theorem proj_mul_drazinInverse_outLaplacianMatrix_eq_zero
    [Fintype V] [Fintype E] [DecidableEq V]
    (G : DirectedMultigraph V E) {w : E → ℝ} (hw : ∀ e, 0 ≤ w e) :
    (1 - G.outLaplacianMatrix w * drazinInverse (G.outLaplacianMatrix w)) *
        drazinInverse (G.outLaplacianMatrix w) = 0 := by
  have hD :=
    Matrix.IsGroupInvertible.isDrazinInverseOf_drazinInverse
      (G.isGroupInvertible_outLaplacianMatrix hw)
  rcases Matrix.isDrazinInverseOf_one_iff_mul_and_comm.mp hD with ⟨_, hXLX, hcomm⟩
  rw [sub_mul, Matrix.one_mul, hcomm, hXLX, sub_self]

/-- For `0 ≤ α` and `w ≥ 0`, the resolvent `(1 + α • L)⁻¹` fixes the spectral projector
`P₀ = 1 - L * drazinInverse L` onto the kernel of `L = G.outLaplacianMatrix w`. -/
theorem inv_one_add_smul_outLaplacianMatrix_mul_proj [Fintype V] [Fintype E] [DecidableEq V]
    (G : DirectedMultigraph V E) {w : E → ℝ} {α : ℝ} (hα : 0 ≤ α) (hw : ∀ e, 0 ≤ w e) :
    (1 + α • G.outLaplacianMatrix w)⁻¹ *
        (1 - G.outLaplacianMatrix w * drazinInverse (G.outLaplacianMatrix w)) =
      1 - G.outLaplacianMatrix w * drazinInverse (G.outLaplacianMatrix w) := by
  let L := G.outLaplacianMatrix w
  let P₀ := 1 - L * drazinInverse L
  have hfix : (1 + α • L) * P₀ = P₀ := by
    rw [add_mul, Matrix.one_mul, Matrix.smul_mul, G.outLaplacianMatrix_mul_proj_eq_zero hw,
      smul_zero, add_zero]
  have hdet : IsUnit (1 + α • L).det :=
    isUnit_iff_ne_zero.mpr (G.det_one_add_smul_outLaplacianMatrix_pos hα hw).ne'
  calc (1 + α • L)⁻¹ * P₀
      = (1 + α • L)⁻¹ * ((1 + α • L) * P₀) := by rw [hfix]
    _ = ((1 + α • L)⁻¹ * (1 + α • L)) * P₀ := by rw [Matrix.mul_assoc]
    _ = P₀ := by rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]

/-- Exact resolvent decomposition for `0 < α` and `w ≥ 0`:
`(1 + α • L)⁻¹ - (1 - L * drazinInverse L) =`
`α⁻¹ • drazinInverse L - α⁻¹ • ((1 + α • L)⁻¹ * drazinInverse L)`. -/
theorem inv_one_add_smul_outLaplacianMatrix_sub_proj [Fintype V] [Fintype E] [DecidableEq V]
    (G : DirectedMultigraph V E) {w : E → ℝ} {α : ℝ} (hα : 0 < α) (hw : ∀ e, 0 ≤ w e) :
    (1 + α • G.outLaplacianMatrix w)⁻¹ -
        (1 - G.outLaplacianMatrix w * drazinInverse (G.outLaplacianMatrix w)) =
      α⁻¹ • drazinInverse (G.outLaplacianMatrix w) -
        α⁻¹ • ((1 + α • G.outLaplacianMatrix w)⁻¹ *
          drazinInverse (G.outLaplacianMatrix w)) := by
  let L := G.outLaplacianMatrix w
  let X := drazinInverse L
  let P₀ := 1 - L * X
  let R := (1 + α • L)⁻¹
  have hdet : IsUnit (1 + α • L).det :=
    isUnit_iff_ne_zero.mpr (G.det_one_add_smul_outLaplacianMatrix_pos hα.le hw).ne'
  have hprod : (1 + α • L) * (P₀ + α⁻¹ • X - α⁻¹ • (R * X)) = 1 := by
    have h1 : (1 + α • L) * P₀ = P₀ := by
      rw [add_mul, Matrix.one_mul, Matrix.smul_mul, G.outLaplacianMatrix_mul_proj_eq_zero hw,
        smul_zero, add_zero]
    have h2 : (1 + α • L) * (α⁻¹ • X) = α⁻¹ • X + L * X := by
      rw [add_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
        inv_mul_cancel₀ hα.ne', one_smul]
    have h3 : (1 + α • L) * (α⁻¹ • (R * X)) = α⁻¹ • X := by
      rw [Matrix.mul_smul, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul]
    rw [mul_sub, mul_add, h1, h2, h3]
    dsimp only [P₀]
    abel
  have hR : R = P₀ + α⁻¹ • X - α⁻¹ • (R * X) := by
    calc R = R * 1 := (Matrix.mul_one R).symm
      _ = R * ((1 + α • L) * (P₀ + α⁻¹ • X - α⁻¹ • (R * X))) := by rw [hprod]
      _ = (R * (1 + α • L)) * (P₀ + α⁻¹ • X - α⁻¹ • (R * X)) := by rw [Matrix.mul_assoc]
      _ = P₀ + α⁻¹ • X - α⁻¹ • (R * X) := by rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]
  have hsub := congrArg (· - P₀) hR
  exact hsub.trans (by abel)

/-- Entrywise limit as `α → +∞`: `(1 + α • L)⁻¹ x y` converges to the `(x, y)` entry of the
spectral projector `1 - L * drazinInverse L`. -/
theorem tendsto_inv_one_add_smul_outLaplacianMatrix_atTop [Fintype V] [Fintype E] [DecidableEq V]
    (G : DirectedMultigraph V E) {w : E → ℝ} (hw : ∀ e, 0 ≤ w e) (x y : V) :
    Filter.Tendsto (fun α : ℝ ↦ (1 + α • G.outLaplacianMatrix w)⁻¹ x y) Filter.atTop
      (nhds ((1 - G.outLaplacianMatrix w * drazinInverse (G.outLaplacianMatrix w)) x y)) := by
  let C : ℝ := |drazinInverse (G.outLaplacianMatrix w) x y| +
    ∑ z : V, |drazinInverse (G.outLaplacianMatrix w) z y|
  have hinv : Filter.Tendsto (fun α : ℝ ↦ α⁻¹ * C) Filter.atTop (nhds 0) := by
    simpa using
      (tendsto_inv_atTop_zero : Filter.Tendsto (fun α : ℝ ↦ α⁻¹) Filter.atTop (nhds 0)).mul
        (tendsto_const_nhds (x := C))
  have hzero : Filter.Tendsto
      (fun α : ℝ ↦ (1 + α • G.outLaplacianMatrix w)⁻¹ x y -
        (1 - G.outLaplacianMatrix w * drazinInverse (G.outLaplacianMatrix w)) x y)
      Filter.atTop (nhds 0) := by
    refine squeeze_zero_norm' ?_ hinv
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with α hα
    have hsub := congrFun (congrFun (G.inv_one_add_smul_outLaplacianMatrix_sub_proj hα hw) x) y
    rw [Real.norm_eq_abs, ← Matrix.sub_apply, hsub]
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul]
    rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hα)]
    refine mul_le_mul_of_nonneg_left ?_ (inv_pos.mpr hα).le
    calc |drazinInverse (G.outLaplacianMatrix w) x y -
            ∑ z : V, (1 + α • G.outLaplacianMatrix w)⁻¹ x z *
              drazinInverse (G.outLaplacianMatrix w) z y|
        ≤ |drazinInverse (G.outLaplacianMatrix w) x y| +
            |∑ z : V, (1 + α • G.outLaplacianMatrix w)⁻¹ x z *
              drazinInverse (G.outLaplacianMatrix w) z y| := abs_sub _ _
      _ ≤ |drazinInverse (G.outLaplacianMatrix w) x y| +
            ∑ z : V, |(1 + α • G.outLaplacianMatrix w)⁻¹ x z *
              drazinInverse (G.outLaplacianMatrix w) z y| :=
          add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _)
      _ ≤ |drazinInverse (G.outLaplacianMatrix w) x y| +
            ∑ z : V, 1 * |drazinInverse (G.outLaplacianMatrix w) z y| := by
          refine add_le_add le_rfl (Finset.sum_le_sum fun z _ ↦ ?_)
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right
            (G.abs_inv_one_add_smul_outLaplacianMatrix_le_one hα.le hw x z) (abs_nonneg _)
      _ = C := by simp only [C, one_mul]
  simpa using hzero.add
    (tendsto_const_nhds
      (x := (1 - G.outLaplacianMatrix w * drazinInverse (G.outLaplacianMatrix w)) x y))

/-- Matrix-level limit as `α → +∞`: `(1 + α • L)⁻¹` converges to `1 - L * drazinInverse L`. -/
theorem tendsto_inv_one_add_smul_outLaplacianMatrix [Fintype V] [Fintype E] [DecidableEq V]
    (G : DirectedMultigraph V E) {w : E → ℝ} (hw : ∀ e, 0 ≤ w e) :
    Filter.Tendsto (fun α : ℝ ↦ (1 + α • G.outLaplacianMatrix w)⁻¹) Filter.atTop
      (nhds (1 - G.outLaplacianMatrix w * drazinInverse (G.outLaplacianMatrix w))) :=
  tendsto_pi_nhds.mpr fun x ↦ tendsto_pi_nhds.mpr fun y ↦
    G.tendsto_inv_one_add_smul_outLaplacianMatrix_atTop hw x y

/-- Entrywise first-order asymptotic limit as `α → +∞`:
`α * ((1 + α • L)⁻¹ x y - (1 - L * drazinInverse L) x y)` converges to
`drazinInverse L x y`. -/
theorem tendsto_smul_inv_one_add_smul_outLaplacianMatrix_sub_atTop
    [Fintype V] [Fintype E] [DecidableEq V]
    (G : DirectedMultigraph V E) {w : E → ℝ} (hw : ∀ e, 0 ≤ w e) (x y : V) :
    Filter.Tendsto
      (fun α : ℝ ↦ α * ((1 + α • G.outLaplacianMatrix w)⁻¹ x y -
        (1 - G.outLaplacianMatrix w * drazinInverse (G.outLaplacianMatrix w)) x y))
      Filter.atTop (nhds (drazinInverse (G.outLaplacianMatrix w) x y)) := by
  have hsum : Filter.Tendsto
      (fun α : ℝ ↦ drazinInverse (G.outLaplacianMatrix w) x y -
        ∑ z : V, (1 + α • G.outLaplacianMatrix w)⁻¹ x z *
          drazinInverse (G.outLaplacianMatrix w) z y)
      Filter.atTop (nhds (drazinInverse (G.outLaplacianMatrix w) x y)) := by
    have hP₀X : ∑ z : V,
        (1 - G.outLaplacianMatrix w * drazinInverse (G.outLaplacianMatrix w)) x z *
          drazinInverse (G.outLaplacianMatrix w) z y = 0 := by
      have h0 := congrFun (congrFun (G.proj_mul_drazinInverse_outLaplacianMatrix_eq_zero hw) x) y
      simpa only [Matrix.mul_apply, Matrix.zero_apply] using h0
    have hlim := (tendsto_const_nhds (x := drazinInverse (G.outLaplacianMatrix w) x y)).sub
      (tendsto_sum_finset (Finset.univ : Finset V) fun z _ ↦
        (G.tendsto_inv_one_add_smul_outLaplacianMatrix_atTop hw x z).mul
          (tendsto_const_nhds (x := drazinInverse (G.outLaplacianMatrix w) z y)))
    simpa only [hP₀X, sub_zero] using hlim
  refine hsum.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with α hα
  have hsub := congrFun (congrFun (G.inv_one_add_smul_outLaplacianMatrix_sub_proj hα hw) x) y
  rw [← Matrix.sub_apply, hsub]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul]
  rw [← mul_sub, ← mul_assoc, mul_inv_cancel₀ hα.ne', one_mul]

/-- Matrix-level first-order asymptotic limit as `α → +∞`:
`α • ((1 + α • L)⁻¹ - (1 - L * drazinInverse L))` converges to `drazinInverse L`. -/
theorem tendsto_smul_inv_one_add_smul_outLaplacianMatrix_sub
    [Fintype V] [Fintype E] [DecidableEq V]
    (G : DirectedMultigraph V E) {w : E → ℝ} (hw : ∀ e, 0 ≤ w e) :
    Filter.Tendsto
      (fun α : ℝ ↦ α • ((1 + α • G.outLaplacianMatrix w)⁻¹ -
        (1 - G.outLaplacianMatrix w * drazinInverse (G.outLaplacianMatrix w))))
      Filter.atTop (nhds (drazinInverse (G.outLaplacianMatrix w))) :=
  tendsto_pi_nhds.mpr fun x ↦ tendsto_pi_nhds.mpr fun y ↦
    G.tendsto_smul_inv_one_add_smul_outLaplacianMatrix_sub_atTop hw x y

end ResolventAsymptotics

/-! ### Chebotarev–Agaev Graphical Forest Representation of the Group Inverse -/

section ChebotarevAgaev

variable {V E : Type*}

private theorem tendsto_inv_pow_mul_sum_range (d : ℕ) (c : ℕ → ℝ) :
    Filter.Tendsto
      (fun α : ℝ ↦ (α ^ d)⁻¹ * ∑ m ∈ Finset.range (d + 1), α ^ m * c m)
      Filter.atTop (nhds (c d)) := by
  have hlow : Filter.Tendsto
      (fun α : ℝ ↦ ∑ m ∈ Finset.range d, (α⁻¹) ^ (d - m) * c m)
      Filter.atTop (nhds 0) := by
    have hterm : ∀ m ∈ Finset.range d,
        Filter.Tendsto (fun α : ℝ ↦ (α⁻¹) ^ (d - m) * c m) Filter.atTop (nhds 0) := by
      intro m hm
      have hne : d - m ≠ 0 := Nat.sub_ne_zero_of_lt (Finset.mem_range.mp hm)
      have hp :=
        (tendsto_inv_atTop_zero : Filter.Tendsto (fun α : ℝ ↦ α⁻¹) Filter.atTop (nhds 0)).pow
          (d - m)
      rw [zero_pow hne] at hp
      simpa using hp.mul_const (c m)
    simpa using tendsto_sum_finset (Finset.range d) hterm
  have hlim : Filter.Tendsto
      (fun α : ℝ ↦ (∑ m ∈ Finset.range d, (α⁻¹) ^ (d - m) * c m) + c d)
      Filter.atTop (nhds (c d)) := by
    simpa using hlow.add_const (c d)
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with α hα
  rw [Finset.sum_range_succ, mul_add, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hd_eq : d = (d - m) + m := (Nat.sub_add_cancel (Finset.mem_range.mp hm).le).symm
    have hpow : (α ^ d)⁻¹ * α ^ m = (α⁻¹) ^ (d - m) := by
      conv_lhs => rw [hd_eq]
      rw [← inv_pow, pow_add (α⁻¹), mul_assoc, ← mul_pow, inv_mul_cancel₀ hα.ne', one_pow, mul_one]
    rw [← mul_assoc, hpow]
  · rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero d hα.ne'), one_mul]

/-- **Chebotarev–Agaev Limiting Forest-Accessibility Formula**: on a finite directed multigraph
with strictly positive arc weights `w > 0`, the `(x, y)` entry of the spectral projector
`1 - L * drazinInverse L` onto `ker L` equals the ratio of maximum-cardinality rooted converging
forest weights to total maximum-cardinality converging forest weights. -/
theorem one_sub_outLaplacianMatrix_mul_drazinInverse_apply [Fintype V] [Fintype E] [DecidableEq V]
    (G : DirectedMultigraph V E) {w : E → ℝ} (hw : ∀ e, 0 < w e) (x y : V) :
    (1 - G.outLaplacianMatrix w * drazinInverse (G.outLaplacianMatrix w)) x y =
      G.rootedInForestWeightSum w (Fintype.card V - G.inForestDim) x y /
        G.inForestWeightSum w (Fintype.card V - G.inForestDim) := by
  let d := Fintype.card V - G.inForestDim
  have hwnn : ∀ e, 0 ≤ w e := fun e ↦ (hw e).le
  have hpos : 0 < G.inForestWeightSum w d := G.inForestWeightSum_pos_of_pos hw
  have hnum := tendsto_inv_pow_mul_sum_range d (fun m ↦ G.rootedInForestWeightSum w m x y)
  have hden := tendsto_inv_pow_mul_sum_range d (fun m ↦ G.inForestWeightSum w m)
  have hrat : Filter.Tendsto
      (fun α : ℝ ↦ (1 + α • G.outLaplacianMatrix w)⁻¹ x y) Filter.atTop
      (nhds (G.rootedInForestWeightSum w d x y / G.inForestWeightSum w d)) := by
    refine (hnum.div hden hpos.ne').congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with α hα
    rw [G.inv_one_add_smul_outLaplacianMatrix_apply hα.le hwnn x y]
    exact mul_div_mul_left _ _ (inv_ne_zero (pow_ne_zero d hα.ne'))
  exact tendsto_nhds_unique (G.tendsto_inv_one_add_smul_outLaplacianMatrix_atTop hwnn x y) hrat

/-- When `G.inForestDim = 1` on a finite directed multigraph with `w > 0`, every row of
`1 - L * drazinInverse L` equals the Kirchhoff spanning in-arborescence distribution
`y ↦ G.arborescenceWeightSum w y / ∑ r, G.arborescenceWeightSum w r`. -/
theorem one_sub_outLaplacianMatrix_mul_drazinInverse_apply_of_inForestDim_eq_one
    [Fintype V] [Fintype E] [DecidableEq V]
    (G : DirectedMultigraph V E) {w : E → ℝ} (hw : ∀ e, 0 < w e)
    (hdim : G.inForestDim = 1) (x y : V) :
    (1 - G.outLaplacianMatrix w * drazinInverse (G.outLaplacianMatrix w)) x y =
      G.arborescenceWeightSum w y / ∑ r : V, G.arborescenceWeightSum w r := by
  have : Nonempty V := ⟨x⟩
  rw [G.one_sub_outLaplacianMatrix_mul_drazinInverse_apply hw x y, hdim,
    G.rootedInForestWeightSum_sub_one_eq_arborescenceWeightSum,
    G.inForestWeightSum_sub_one_eq_sum_arborescenceWeightSum]

/-- **Chebotarev–Agaev Graphical Representation of the Laplacian Group Inverse (general
integer-indexed form)**: valid for every finite directed multigraph with strictly positive arc
weights `w > 0`, including the degenerate case `G.inForestDim = Fintype.card V` (where
`|V| - d(G) - 1 = -1` and `drazinInverse L = 0`). -/
theorem drazinInverse_outLaplacianMatrix_apply_int [Fintype V] [Fintype E] [DecidableEq V]
    (G : DirectedMultigraph V E) {w : E → ℝ} (hw : ∀ e, 0 < w e) (x y : V) :
    drazinInverse (G.outLaplacianMatrix w) x y =
      (1 / G.inForestWeightSum w (Fintype.card V - G.inForestDim)) *
        (G.rootedInForestWeightSumInt w ((Fintype.card V : ℤ) - G.inForestDim - 1) x y -
          G.inForestWeightSumInt w ((Fintype.card V : ℤ) - G.inForestDim - 1) *
            (G.rootedInForestWeightSum w (Fintype.card V - G.inForestDim) x y /
              G.inForestWeightSum w (Fintype.card V - G.inForestDim))) := by
  let d : ℕ := Fintype.card V - G.inForestDim
  have hwnn : ∀ e, 0 ≤ w e := fun e ↦ (hw e).le
  have hle : G.inForestDim ≤ Fintype.card V := G.inForestDim_le_card
  have hP₀ := G.one_sub_outLaplacianMatrix_mul_drazinInverse_apply hw x y
  have hb_pos : 0 < G.inForestWeightSum w d := G.inForestWeightSum_pos_of_pos hw
  rcases eq_or_lt_of_le (Nat.zero_le d) with hd0 | hd_pos
  · have hd0' : d = 0 := hd0.symm
    have hneg : (Fintype.card V : ℤ) - G.inForestDim - 1 < 0 := by omega
    rw [G.rootedInForestWeightSumInt_of_neg w hneg x y, G.inForestWeightSumInt_of_neg w hneg,
      zero_mul, sub_zero, mul_zero]
    have hzero : Filter.Tendsto
        (fun α : ℝ ↦ α * ((1 + α • G.outLaplacianMatrix w)⁻¹ x y -
          (1 - G.outLaplacianMatrix w * drazinInverse (G.outLaplacianMatrix w)) x y))
        Filter.atTop (nhds 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with α hα
      rw [G.inv_one_add_smul_outLaplacianMatrix_apply hα hwnn x y, hP₀]
      change 0 = α * ((∑ m ∈ Finset.range (d + 1), α ^ m * G.rootedInForestWeightSum w m x y) /
          (∑ m ∈ Finset.range (d + 1), α ^ m * G.inForestWeightSum w m) -
        G.rootedInForestWeightSum w d x y / G.inForestWeightSum w d)
      rw [hd0']; simp
    exact tendsto_nhds_unique
      (G.tendsto_smul_inv_one_add_smul_outLaplacianMatrix_sub_atTop hwnn x y) hzero
  · let k : ℕ := d - 1
    have hdk : d = k + 1 := (Nat.sub_add_cancel hd_pos).symm
    have hk_int : (Fintype.card V : ℤ) - G.inForestDim - 1 = (k : ℤ) := by omega
    rw [hk_int, G.rootedInForestWeightSumInt_natCast, G.inForestWeightSumInt_natCast]
    let a : ℕ → ℝ := fun m ↦ G.rootedInForestWeightSum w m x y
    let b : ℕ → ℝ := fun m ↦ G.inForestWeightSum w m
    let c : ℕ → ℝ := fun j ↦ if j = 0 then 0 else a (j - 1) * b d - b (j - 1) * a d
    have hcd : c d = a k * b d - b k * a d := by
      dsimp only [c]
      rw [hdk, ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero k), Nat.add_sub_cancel]
    have hnum := tendsto_inv_pow_mul_sum_range d c; rw [hcd] at hnum
    have hden := (tendsto_inv_pow_mul_sum_range d b).mul_const (b d)
    have hbd2 : b d * b d ≠ 0 := mul_ne_zero hb_pos.ne' hb_pos.ne'
    have hrat : Filter.Tendsto
        (fun α : ℝ ↦ α * ((1 + α • G.outLaplacianMatrix w)⁻¹ x y -
          (1 - G.outLaplacianMatrix w * drazinInverse (G.outLaplacianMatrix w)) x y))
        Filter.atTop (nhds ((a k * b d - b k * a d) / (b d * b d))) := by
      refine (hnum.div hden hbd2).congr' ?_
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with α hα
      rw [G.inv_one_add_smul_outLaplacianMatrix_apply hα.le hwnn x y, hP₀]
      change ((α ^ d)⁻¹ * ∑ j ∈ Finset.range (d + 1), α ^ j * c j) /
          (((α ^ d)⁻¹ * ∑ m ∈ Finset.range (d + 1), α ^ m * b m) * b d) =
        α * ((∑ m ∈ Finset.range (d + 1), α ^ m * a m) /
            (∑ m ∈ Finset.range (d + 1), α ^ m * b m) - a d / b d)
      have hD_pos : 0 < ∑ m ∈ Finset.range (d + 1), α ^ m * b m := by
        simpa only [d, b, ← G.det_one_add_smul_outLaplacianMatrix w α] using
          G.det_one_add_smul_outLaplacianMatrix_pos hα.le hwnn
      have hpoly : (∑ j ∈ Finset.range (d + 1), α ^ j * c j) =
          α * ((∑ m ∈ Finset.range (d + 1), α ^ m * a m) * b d -
            (∑ m ∈ Finset.range (d + 1), α ^ m * b m) * a d) := by
        have hA : ∑ m ∈ Finset.range (d + 1), α ^ m * a m =
            (∑ m ∈ Finset.range (k + 1), α ^ m * a m) + α ^ d * a d := by
          rw [Finset.sum_range_succ]; congr 1; rw [hdk]
        have hB : ∑ m ∈ Finset.range (d + 1), α ^ m * b m =
            (∑ m ∈ Finset.range (k + 1), α ^ m * b m) + α ^ d * b d := by
          rw [Finset.sum_range_succ]; congr 1; rw [hdk]
        conv_lhs => rw [hdk, Finset.sum_range_succ']
        simp only [c, ↓reduceIte, mul_zero, add_zero, Nat.succ_ne_zero, Nat.add_sub_cancel]
        rw [hA, hB]
        have hcancel :
            ((∑ m ∈ Finset.range (k + 1), α ^ m * a m + α ^ d * a d) * b d -
              (∑ m ∈ Finset.range (k + 1), α ^ m * b m + α ^ d * b d) * a d) =
            (∑ m ∈ Finset.range (k + 1), α ^ m * a m) * b d -
              (∑ m ∈ Finset.range (k + 1), α ^ m * b m) * a d := by ring
        rw [hcancel, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [pow_succ']; ring
      have hD_ne : (∑ m ∈ Finset.range (d + 1), α ^ m * b m) ≠ 0 := hD_pos.ne'
      have hbd_ne : b d ≠ 0 := hb_pos.ne'
      have hpow_ne : (α ^ d)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero d hα.ne')
      rw [hpoly]; field_simp [hD_ne, hbd_ne, hpow_ne]
    have hlim := tendsto_nhds_unique
      (G.tendsto_smul_inv_one_add_smul_outLaplacianMatrix_sub_atTop hwnn x y) hrat
    rw [hlim]
    have hbd_ne : b d ≠ 0 := hb_pos.ne'
    dsimp only [a, b, d, k] at hbd_ne ⊢
    field_simp [hbd_ne]

/-- **Chebotarev–Agaev Graphical Representation of the Laplacian Group Inverse (`ℕ`-indexed
form)**: for any finite directed multigraph with `w > 0` and `G.inForestDim < Fintype.card V`
(equivalently, containing at least one non-loop arc). -/
theorem drazinInverse_outLaplacianMatrix_apply [Fintype V] [Fintype E] [DecidableEq V]
    (G : DirectedMultigraph V E) {w : E → ℝ} (hw : ∀ e, 0 < w e)
    (hdim : G.inForestDim < Fintype.card V) (x y : V) :
    drazinInverse (G.outLaplacianMatrix w) x y =
      (1 / G.inForestWeightSum w (Fintype.card V - G.inForestDim)) *
        (G.rootedInForestWeightSum w (Fintype.card V - G.inForestDim - 1) x y -
          G.inForestWeightSum w (Fintype.card V - G.inForestDim - 1) *
            (G.rootedInForestWeightSum w (Fintype.card V - G.inForestDim) x y /
              G.inForestWeightSum w (Fintype.card V - G.inForestDim))) := by
  have hint : (Fintype.card V : ℤ) - G.inForestDim - 1 =
      ((Fintype.card V - G.inForestDim - 1 : ℕ) : ℤ) := by omega
  rw [G.drazinInverse_outLaplacianMatrix_apply_int hw x y, hint,
    G.rootedInForestWeightSumInt_natCast, G.inForestWeightSumInt_natCast]

/-- **Chebotarev–Agaev Group Inverse Formula for `inForestDim = 1`**: when `2 ≤ |V|` and `G`
admits a spanning in-arborescence (`G.inForestDim = 1`, e.g., when `G` is strongly connected), the
group inverse of `G.outLaplacianMatrix w` is expressed directly in terms of `(|V| - 2)`-arc
two-component spanning converging forests and spanning in-arborescence weights. -/
theorem drazinInverse_outLaplacianMatrix_apply_of_inForestDim_eq_one
    [Fintype V] [Fintype E] [DecidableEq V]
    (G : DirectedMultigraph V E) {w : E → ℝ} (hw : ∀ e, 0 < w e)
    (hV : 2 ≤ Fintype.card V) (hdim : G.inForestDim = 1) (x y : V) :
    drazinInverse (G.outLaplacianMatrix w) x y =
      (1 / ∑ r : V, G.arborescenceWeightSum w r) *
        (G.rootedInForestWeightSum w (Fintype.card V - 2) x y -
          G.inForestWeightSum w (Fintype.card V - 2) *
            (G.arborescenceWeightSum w y / ∑ r : V, G.arborescenceWeightSum w r)) := by
  have : Nonempty V := ⟨x⟩
  have hlt : G.inForestDim < Fintype.card V := by omega
  have hsub2 : Fintype.card V - 1 - 1 = Fintype.card V - 2 := by omega
  rw [G.drazinInverse_outLaplacianMatrix_apply hw hlt x y, hdim, hsub2,
    G.rootedInForestWeightSum_sub_one_eq_arborescenceWeightSum,
    G.inForestWeightSum_sub_one_eq_sum_arborescenceWeightSum]

/-- Column-difference identity when `G.inForestDim = 1` and `2 ≤ |V|`:
`drazinInverse L y y - drazinInverse L x y` equals the ratio of `(|V| - 2)`-arc `(x, y)`-separated
converging forest weights to total spanning in-arborescence weight. -/
theorem drazinInverse_outLaplacianMatrix_diag_sub_apply_of_inForestDim_eq_one
    [Fintype V] [Fintype E] [DecidableEq V] (G : DirectedMultigraph V E) {w : E → ℝ}
    (hw : ∀ e, 0 < w e) (hV : 2 ≤ Fintype.card V) (hdim : G.inForestDim = 1) (x y : V) :
    drazinInverse (G.outLaplacianMatrix w) y y - drazinInverse (G.outLaplacianMatrix w) x y =
      G.separatedInForestWeightSum w (Fintype.card V - 2) x y /
        ∑ r : V, G.arborescenceWeightSum w r := by
  rw [G.drazinInverse_outLaplacianMatrix_apply_of_inForestDim_eq_one hw hV hdim y y,
    G.drazinInverse_outLaplacianMatrix_apply_of_inForestDim_eq_one hw hV hdim x y,
    ← mul_sub, sub_sub_sub_cancel_right,
    G.rootedInForestWeightSum_self_sub_eq_separatedInForestWeightSum, one_div_mul_eq_div]

/-- Kemeny trace identity when `G.inForestDim = 1` and `2 ≤ |V|`: the trace of
`drazinInverse (G.outLaplacianMatrix w)` equals the ratio of `(|V| - 2)`-arc two-tree spanning
converging forest weight to total spanning in-arborescence weight. -/
theorem trace_drazinInverse_outLaplacianMatrix_of_inForestDim_eq_one
    [Fintype V] [Fintype E] [DecidableEq V] (G : DirectedMultigraph V E) {w : E → ℝ}
    (hw : ∀ e, 0 < w e) (hV : 2 ≤ Fintype.card V) (hdim : G.inForestDim = 1) :
    Matrix.trace (drazinInverse (G.outLaplacianMatrix w)) =
      G.inForestWeightSum w (Fintype.card V - 2) / ∑ r : V, G.arborescenceWeightSum w r := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨x⟩ := ‹Nonempty V›
  have hrow : ∑ y : V, drazinInverse (G.outLaplacianMatrix w) x y = 0 := by
    simp_rw [G.drazinInverse_outLaplacianMatrix_apply_of_inForestDim_eq_one hw hV hdim x]
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, G.sum_rootedInForestWeightSum]
    simp_rw [div_eq_mul_inv]; rw [← Finset.mul_sum, ← Finset.sum_mul]
    have hW_pos : 0 < ∑ r : V, G.arborescenceWeightSum w r := by
      rw [← G.inForestWeightSum_sub_one_eq_sum_arborescenceWeightSum, ← hdim]
      exact G.inForestWeightSum_pos_of_pos hw
    rw [mul_inv_cancel₀ hW_pos.ne', mul_one, sub_self, mul_zero]
  have hdiff := Finset.sum_congr (s₁ := Finset.univ) rfl fun y _ ↦
    G.drazinInverse_outLaplacianMatrix_diag_sub_apply_of_inForestDim_eq_one hw hV hdim x y
  rw [Finset.sum_sub_distrib, hrow, sub_zero] at hdiff
  simp_rw [div_eq_mul_inv] at hdiff ⊢
  rw [← Finset.sum_mul, G.sum_separatedInForestWeightSum_sub_two w hV x] at hdiff
  simpa [Matrix.trace] using hdiff

end ChebotarevAgaev

/-! ### Concrete Witnesses on `Fin 2` and `Fin 3` -/

section Witnesses

/-- Concrete witness on `Fin 2`: for the single directed arc `0 → 1` of weight `2`,
`G.outLaplacianMatrix w` is group invertible, `(1 - L * drazinInverse L) 0 = ![0, 1]`, and
`drazinInverse L 0 = ![1 / 2, -(1 / 2)]`. -/
theorem witness_drazinInverse_outLaplacianMatrix_fin_two :
    let G : DirectedMultigraph (Fin 2) Unit := ⟨fun _ ↦ 0, fun _ ↦ 1⟩
    let w : Unit → ℝ := fun _ ↦ 2
    IsGroupInvertible (G.outLaplacianMatrix w) ∧
      (1 - G.outLaplacianMatrix w * drazinInverse (G.outLaplacianMatrix w)) 0 1 = 1 ∧
      drazinInverse (G.outLaplacianMatrix w) 0 0 = 1 / 2 ∧
      drazinInverse (G.outLaplacianMatrix w) 0 1 = -(1 / 2) := by
  intro G w
  have hw : ∀ e : Unit, 0 < w e := fun _ ↦ by norm_num [w]
  have hwnn : ∀ e : Unit, 0 ≤ w e := fun e ↦ (hw e).le
  have harb : G.IsInArborescence 1 {()} := by
    rw [G.isInArborescence_iff_card_and_reaches 1 {()}]
    refine ⟨rfl, fun v ↦ ?_⟩
    fin_cases v
    · exact ReachesIn.single (G := G) (Finset.mem_singleton_self ())
    · exact ReachesIn.refl G {()} 1
  have hdim : G.inForestDim = 1 :=
    G.exists_isInArborescence_iff_inForestDim_eq_one.mp ⟨1, {()}, harb⟩
  have hFor1 : ∀ F : Finset Unit, (G.IsInForest F ∧ F.card = 1) ↔ F = {()} := fun F ↦
    ⟨fun ⟨_, hc⟩ ↦ by obtain ⟨e, rfl⟩ := Finset.card_eq_one.mp hc; cases e; rfl,
      fun h ↦ h ▸ ⟨harb.isInForest, rfl⟩⟩
  have hw1 : G.inForestWeightSum w 1 = 2 := by
    rw [inForestWeightSum_def]
    have hf : @Finset.filter _ (fun F : Finset Unit ↦ G.IsInForest F ∧ F.card = 1)
        (Classical.decPred _) Finset.univ = {{()}} := by ext F; simp [hFor1]
    rw [hf, Finset.sum_singleton, Finset.prod_singleton]
  have hr00_1 : G.rootedInForestWeightSum w 1 0 0 = 0 := by
    rw [rootedInForestWeightSum_def]
    refine Finset.sum_eq_zero fun F hF ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hF
    rcases hF with ⟨hroot, hcard⟩
    rw [G.isRootedInForestAt_def, G.isInForestRoot_def] at hroot
    cases (hFor1 F).mp ⟨hroot.1, hcard⟩
    exact absurd rfl (hroot.2.1 () (Finset.mem_singleton_self ()))
  have hr01_1 : G.rootedInForestWeightSum w 1 0 1 = 2 := by
    have hsum := G.sum_rootedInForestWeightSum w 1 0
    rw [Fin.sum_univ_two, hr00_1, zero_add, hw1] at hsum
    exact hsum
  have hlt : G.inForestDim < Fintype.card (Fin 2) := by rw [hdim]; decide
  refine ⟨G.isGroupInvertible_outLaplacianMatrix hwnn, ?_, ?_, ?_⟩
  · rw [G.one_sub_outLaplacianMatrix_mul_drazinInverse_apply hw 0 1, hdim]
    norm_num [hr01_1, hw1]
  · rw [G.drazinInverse_outLaplacianMatrix_apply hw hlt 0 0, hdim]
    norm_num [G.rootedInForestWeightSum_zero w 0 0, G.inForestWeightSum_zero w, hr00_1, hw1]
  · rw [G.drazinInverse_outLaplacianMatrix_apply hw hlt 0 1, hdim]
    norm_num [G.rootedInForestWeightSum_zero w 0 1, G.inForestWeightSum_zero w, hr01_1, hw1]

/-- Concrete witness on `Fin 3`: on the complete loopless digraph with unit weights, the group
inverse of the outgoing Laplacian has diagonal entries `2 / 9`, off-diagonal entries `-(1 / 9)`,
and trace `2 / 3`. -/
theorem witness_drazinInverse_completeLooplessDigraph_fin_three :
    let G := completeLooplessDigraph (Fin 3)
    let w : {p : Fin 3 × Fin 3 // p.1 ≠ p.2} → ℝ := fun _ ↦ 1
    drazinInverse (G.outLaplacianMatrix w) 0 0 = 2 / 9 ∧
      drazinInverse (G.outLaplacianMatrix w) 0 1 = -(1 / 9) ∧
      Matrix.trace (drazinInverse (G.outLaplacianMatrix w)) = 2 / 3 := by
  intro G w
  have hL : ∀ u v : Fin 3,
      G.outLaplacianMatrix w u v = if u = v then (2 : ℝ) else -1 := fun u v ↦ by
    have hmem : ∀ e, e ∈ G.outEdges u ↔ e.val.1 = u := fun e ↦ by
      simp [G, mem_outEdges]
    have hout : (G.outEdges u).card = 2 := by
      rw [Finset.card_bij (fun e _ ↦ e.val.2)
        (fun e he ↦ Finset.mem_erase.mpr ⟨(hmem e).mp he ▸ e.property.symm, Finset.mem_univ _⟩)
        (fun e₁ he₁ e₂ he₂ h ↦
          Subtype.ext (Prod.ext (((hmem e₁).mp he₁).trans ((hmem e₂).mp he₂).symm) h))
        (fun z hz ↦ ⟨⟨(u, z), (Finset.mem_erase.mp hz).1.symm⟩, (hmem _).mpr rfl, rfl⟩)]
      fin_cases u <;> decide
    rw [G.outLaplacianMatrix_apply]
    by_cases huv : u = v
    · subst huv
      have hf : (G.outEdges u).filter (fun e ↦ G.tgt e = u) = ∅ := by
        ext e
        simp only [Finset.mem_filter, hmem, G, completeLooplessDigraph_tgt, Finset.notMem_empty,
          iff_false, not_and]
        intro hs ht
        exact e.property (hs.trans ht.symm)
      simp [hf, w, hout]
    · have hf : (G.outEdges u).filter (fun e ↦ G.tgt e = v) = {⟨(u, v), huv⟩} := by
        ext ⟨⟨a, b⟩, _⟩
        simp [G, outEdges_def, Subtype.ext_iff]
      simp [huv, hf, w]
  have hLL :
      G.outLaplacianMatrix w * G.outLaplacianMatrix w = (3 : ℝ) • G.outLaplacianMatrix w := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_three, hL]
    fin_cases i <;> fin_cases j <;> norm_num
  let X : Matrix (Fin 3) (Fin 3) ℝ := (1 / 9 : ℝ) • G.outLaplacianMatrix w
  have hX : X = drazinInverse (G.outLaplacianMatrix w) := by
    refine Matrix.eq_drazinInverse_of_group_inverse ?_ ?_ ?_
    · simp only [X, Matrix.mul_smul, Matrix.smul_mul, hLL, smul_smul]
      norm_num
    · simp only [X, Matrix.mul_smul, Matrix.smul_mul, hLL, smul_smul]
      norm_num
    · simp only [X, Matrix.mul_smul, Matrix.smul_mul]
  rw [← hX]
  refine ⟨?_, ?_, ?_⟩
  · simp only [X, Matrix.smul_apply, smul_eq_mul, hL]; norm_num
  · simp only [X, Matrix.smul_apply, smul_eq_mul, hL]; norm_num
  · simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three, X, Matrix.smul_apply,
      smul_eq_mul, hL]; norm_num

end Witnesses

end DirectedMultigraph
